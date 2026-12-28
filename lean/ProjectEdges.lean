import Lean

/-!
Export one compatible set of already compiled roots. A root module contributes
all its constants, including generated and private names. Resolve every name in
the imported kernel environment, so repeated declarations use its selected body.

Each row of edges.tsv is name, kind, module (possibly empty), then comma-separated
target indices. Indices are zero-based line numbers and can point forward.
The first stats.seeds lines are the distinct root constants. stats.json is
published last. No proof elaboration, proof replay or extension loading occurs.
-/
open Lean
namespace ProjectEdges

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def field (n : Name) : IO String := do
  let s := n.toString
  if s.isEmpty || s.any (fun (c : Char) => c == '\t' || c == '\n' || c == '\r') then
    throw (IO.userError s!"invalid TSV name: {n}")
  return s

def exportGraph (env : Environment) (roots : Array Name) (modules : Array String)
    (out : IO.FS.Handle) : IO Json := do
  let kernel := env.toKernelEnv
  let mut ids : Std.HashMap Name Nat := {}
  let mut todo : Array Name := #[]
  let mut occurrences := 0
  for m in roots do
    let some idx := env.getModuleIdx? m | throw (IO.userError s!"missing module: {m}")
    let data := env.header.moduleData[idx.toNat]!
    occurrences := occurrences + data.constants.size
    for c in data.constants do
      unless ids.contains c.name do
        ids := ids.insert c.name todo.size
        todo := todo.push c.name
  let seeds := todo.size
  let mut i := 0
  let mut edges := 0
  let mut axioms := 0
  let mut unowned := 0
  let mut buf := ""
  while i < todo.size do
    let name := todo[i]!
    i := i + 1
    let some ci := kernel.find? name | throw (IO.userError s!"missing declaration: {name}")
    let owner := match env.getModuleIdxFor? name with
      | some idx => modules[idx.toNat]!
      | none => ""
    if owner.isEmpty then unowned := unowned + 1
    let tag := kind ci
    if tag == "axiom" then axioms := axioms + 1
    let text ← field name
    buf := buf ++ text ++ "\t" ++ tag ++ "\t" ++ owner ++ "\t"
    let mut first := true
    for dep in ci.getUsedConstantsAsSet do
      let idx := ids[dep]?.getD todo.size
      if idx == todo.size then
        ids := ids.insert dep idx
        todo := todo.push dep
      unless first do buf := buf.push ','
      first := false
      buf := buf ++ toString idx
      edges := edges + 1
    buf := buf.push '\n'
    if buf.utf8ByteSize >= 65536 then
      out.putStr buf
      buf := ""
  out.putStr buf
  out.flush
  return Json.mkObj [
    ("compiler", .str Lean.githash), ("toolchain", .str Lean.versionString),
    ("roots", toJson roots.size), ("loaded_modules", toJson modules.size),
    ("seed_occurrences", toJson occurrences), ("seeds", toJson seeds),
    ("nodes", toJson i), ("edges", toJson edges),
    ("axioms", toJson axioms), ("unowned", toJson unowned)]

end ProjectEdges

def main : IO Unit := do
  let some base ← IO.getEnv "BULK_SYSROOT" | throw (IO.userError "missing sysroot")
  initSearchPath (System.FilePath.mk base)
  let lines := ((← IO.FS.readFile "roots.txt").splitOn "\n").toArray.map (·.trimAscii.toString)
  let roots := (lines.filter (· != "")).map String.toName
  if roots.isEmpty then throw (IO.userError "empty module list")
  let started ← IO.monoMsNow
  let env ← importModules (roots.map fun n => ({module := n} : Import)) {}
    (plugins := #[]) (loadExts := false) (level := .private)
  let loaded ← IO.monoMsNow
  let modules ← env.header.moduleNames.mapM ProjectEdges.field
  IO.FS.writeFile "loaded.txt" (String.intercalate "\n" modules.toList)
  let stats ← IO.FS.withFile "edges.tsv.part" .write (ProjectEdges.exportGraph env roots modules)
  IO.FS.rename "edges.tsv.part" "edges.tsv"
  let stats := stats.setObjVal! "load_ms" (toJson (loaded - started))
  let stats := stats.setObjVal! "elapsed_ms" (toJson ((← IO.monoMsNow) - started))
  IO.FS.writeFile "stats.json.part" (stats.compress ++ "\n")
  IO.FS.rename "stats.json.part" "stats.json"
  IO.println stats.compress
