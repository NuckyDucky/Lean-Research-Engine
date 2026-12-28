module
public import Lean
import all Lean.Util.CollectAxioms

public section

/-!
Direct inspection of .private imported modules. The tags and de Bruijn
encoding match Research.lean. Process each module separately, and publish
its file only after a successful close. This never invokes an elaborator
to reconstruct a source declaration and does not replay imported proofs.
-/
open Lean
namespace Bulk

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def binderKind : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

def namesJson (s : NameSet) : Json :=
  toJson ((s.toArray.qsort Name.lt).map Name.toString)

def tag (k : String) (xs : List Json) : Json := .arr ((.str k :: xs).toArray)

-- Preserve de Bruijn indices, projections, level structure, argument order
-- and implicit-binder information. Omit binder names and source metadata.
partial def levelTree (params : List Name) : Level → Json
  | .zero => .num 0
  | .succ l => tag "succ" [levelTree params l]
  | .max a b => tag "max" [levelTree params a, levelTree params b]
  | .imax a b => tag "imax" [levelTree params a, levelTree params b]
  | .param n => tag "param" [toJson (params.idxOf n)]
  | .mvar m => tag "level_mvar" [toJson m.name.toString]

partial def tree (params : List Name) : Expr → Json
  | .bvar i => tag "bvar" [toJson i]
  | .sort l => tag "sort" [levelTree params l]
  | .const n ls => tag "const" [toJson n.toString, .arr (ls.map (levelTree params)).toArray]
  | .app f a => tag "app" [tree params f, tree params a]
  | .lam _ d b bi => tag "lam" [.str (binderKind bi), tree params d, tree params b]
  | .forallE _ d b bi => tag "forall" [.str (binderKind bi), tree params d, tree params b]
  | .letE _ t v b _ => tag "let" [tree params t, tree params v, tree params b]
  | .lit (.natVal n) => tag "nat" [toJson (toString n)]
  | .lit (.strVal s) => tag "str" [toJson s]
  | .mdata _ b => tree params b
  | .proj n i b => tag "proj" [.str n.toString, toJson i, tree params b]
  | .mvar m => tag "mvar" [toJson m.name.toString]
  | .fvar f => tag "fvar" [toJson f.name.toString]



def binders (ty : Expr) : Json × String := Id.run do
  let mut t := ty
  let mut bs := #[]
  repeat
    let .forallE n d b bi := t.consumeMData | break
    bs := bs.push (Json.mkObj [("name", .str n.toString), ("kind", .str (binderKind bi)),
        ("type", .str (toString d))])
    t := b
  return (.arr bs, toString t)

-- Stop expanding exceptionally large trees into repeated subterms.
-- These rows receive a lossless DAG with integer child references.
def fits (e : Expr) : Bool := Id.run do
  let mut todo := #[(e, 0)]
  let mut i := 0
  while !todo.isEmpty do
    let (x, d) := todo.back!
    todo := todo.pop
    i := i+1
    if i > 40000 || d > 650 then return false
    let h := d+1
    match x with
    | .app a b | .lam _ a b _ | .forallE _ a b _ =>
      todo := (todo.push (a,h)).push (b,h)
    | .mdata _ a | .proj _ _ a => todo := todo.push (a,h)
    | .letE _ a b c _ => todo := ((todo.push (a,h)).push (b,h)).push (c,h)
    | _ => pure ()
  return true

def dag (params : List Name) (expr : Expr) : Json := Id.run do
  let root := expr.consumeMData
  let mut ids : ExprStructMap Nat := {}
  ids := ids.insert ⟨root⟩ 0
  let mut pending := #[root]
  let mut nodes := #[]
  let mut i := 0
  while i < pending.size do
    let x := pending[i]!
    i := i+1
    let children := match x with
      | .app a b | .lam _ a b _ | .forallE _ a b _ => #[a,b]
      | .proj _ _ a => #[a]
      | .letE _ a b c _ => #[a,b,c]
      | _ => #[]
    let mut refs := #[]
    for c in children do
      let val := c.consumeMData
      if let some j := ids[ExprStructEq.mk val]? then
        refs := refs.push (toJson j)
      else
        refs := refs.push (toJson pending.size)
        ids := ids.insert ⟨val⟩ pending.size
        pending := pending.push val
    let node := match x with
      | .app .. => tag "app" refs.toList
      | .lam _ _ _ bi => tag "lam" (.str (binderKind bi) :: refs.toList)
      | .forallE _ _ _ bi => tag "forall" (.str (binderKind bi) :: refs.toList)
      | .proj n j _ => tag "proj" (.str n.toString :: toJson j :: refs.toList)
      | .letE .. => tag "let" refs.toList
      | _ => tree params x
    nodes := nodes.push node
  return .arr nodes

def row (env : Environment) (owner : Name) (ci : ConstantInfo)
    (axs : Array (Name × Array Name)) : Json := Id.run do
  let n := ci.name
  let ok := fits ci.type
  let loc := declRangeExt.find? (level := .server) env n
  let doc := (docStringExt.find? (level := .server) env n).getD ""
  let deps := ci.getUsedConstantsAsSet
  let (bs, conclusion) := if ok then binders ci.type else (Json.arr #[], "")
  let mut j := Json.mkObj [
    ("name", .str n.toString), ("kind", .str (kind ci)), ("module", .str owner.toString),
    ("status", .str "loaded"), ("universes", toJson (ci.levelParams.map Name.toString)),
    ("line", toJson ((loc.map (·.selectionRange.pos.line)).getD 0)),
    ("column", toJson ((loc.map (·.selectionRange.pos.column)).getD 0)),
    ("doc", .str doc), ("binders", bs), ("conclusion", .str conclusion),
    ("dependencies", namesJson deps), ("type_dependencies", namesJson ci.type.getUsedConstantsAsSet),
    ("statement", .str (if ok then toString ci.type else "")),
    ("tree", if ok then tree ci.levelParams ci.type else .null)]
  if !ok then
    j := j.setObjVal! "tree_omitted" (.str "stored_as_dag")
    j := j.setObjVal! "tree_dag" (dag ci.levelParams ci.type)
  if let some (_, vals) := axs.binSearch (n, #[]) (fun a b => Name.quickLt a.1 b.1) then
    j := j.setObjVal! "axioms" (toJson (vals.map Name.toString))
  return j

def lines (file : String) : IO (Array String) := do
  return ((← IO.FS.readFile file).splitOn "\n").toArray.map (·.trimAscii.toString)
    |>.filter (· != "")

def extract (env : Environment) (mod : String) : IO Json := do
  let name := mod.toName
  let some idx := env.getModuleIdx? name | throw (IO.userError s!"not imported: {mod}")
  let data := env.header.moduleData[idx.toNat]!
  let axs := exportedAxiomsExt.getModuleEntries env idx
  let file := mod ++ ".jsonl"
  let tmp := file ++ ".part"
  let (omitted,axCount,located,docs) ← IO.FS.withFile tmp .write fun out => do
    let mut o := 0
    let mut a := 0
    let mut l := 0
    let mut d := 0
    for ci in data.constants do
      let j := row env name ci axs
      if (j.getObjVal? "tree_omitted").isOk then o := o+1
      if (j.getObjVal? "axioms").isOk then a := a+1
      if j.getObjValD "line" != .num 0 then l := l+1
      if j.getObjValD "doc" != .str "" then d := d+1
      out.putStrLn j.compress
    out.flush
    return (o,a,l,d)
  IO.FS.rename tmp file
  let size := (← (System.FilePath.mk file).metadata).byteSize
  return Json.mkObj [("module", .str mod), ("file", .str file),
    ("count", toJson data.constants.size), ("bytes", toJson size),
    ("imports", toJson (data.imports.map (·.module.toString))),
    ("toolchain", .str Lean.versionString), ("compiler", .str Lean.githash),
    ("axioms", toJson axCount), ("located", toJson located), ("docs", toJson docs),
    ("tree_omitted", toJson omitted)]

def upstream (env : Environment) : IO Unit := do
  let count ← IO.FS.withFile "upstream.jsonl.part" .write fun out => do
    let mut count := 0
    for m in env.header.moduleNames, data in env.header.moduleData do
      if (`Mathlib).isPrefixOf m then continue
      for ci in data.constants do
        let item := Json.arr #[.str ci.name.toString, .str (kind ci), namesJson ci.getUsedConstantsAsSet]
        out.putStrLn item.compress
        count := count+1
    out.flush
    return count
  IO.FS.rename "upstream.jsonl.part" "upstream.jsonl"
  IO.println s!"upstream graph {count} entries"

end Bulk

def main : IO Unit := do
  let base ← IO.getEnv "BULK_SYSROOT"
  let some dir := base | throw (IO.userError "missing sysroot")
  initSearchPath (System.FilePath.mk dir)
  let roots ← Bulk.lines "roots.txt"
  let pending ← Bulk.lines "pending.txt"
  let started ← IO.monoMsNow
  let env ← importModules (roots.map fun s => ({module := s.toName} : Import)) {}
              (level := .private)
  let loaded ← IO.monoMsNow
  IO.FS.writeFile "loaded.txt" (String.intercalate "\n" (env.header.moduleNames.toList.map Name.toString))
  IO.println s!"loaded {env.header.moduleNames.size} modules in {loaded - started} ms"
  IO.FS.withFile "manifest.jsonl" .append fun manifest => do
    for moduleName in pending do
      let stats ← Bulk.extract env moduleName
      manifest.putStrLn stats.compress
      manifest.flush
  IO.println s!"finished {pending.size} modules in {(← IO.monoMsNow) - started} ms"
  if (← IO.getEnv "BULK_UPSTREAM") == some "1" then Bulk.upstream env
