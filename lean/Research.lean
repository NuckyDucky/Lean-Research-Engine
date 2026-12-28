import Lean
-- ENGINE_IMPORTS

/-!
The adapter inserts validated module names and supplies request.json.
The statement,
module, uses and axiom closure all come from the same environment.
-/
open Lean Meta Elab
namespace LeanResearchJob

set_option maxRecDepth 4096
set_option maxHeartbeats 0

structure Request where
  action : String
  names : Array String
  target : String
  targetDecl : String
  suppliers : Array String
  decide : Bool
  rounds : Nat
  deriving FromJson

structure Job where
  imports : Array String
  items : Array Request
  deriving FromJson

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

def render (e : Expr) : MetaM String := do
  withOptions (fun o => o.setBool `pp.fullNames true) do
    return (← ppExpr e).pretty 120

def telescope (t : Expr) : MetaM (Json × String) :=
  forallTelescope t fun xs body => do
    let binders ← xs.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return Json.mkObj [("name", toJson d.userName.toString),
        ("kind", toJson (binderKind d.binderInfo)),
        ("type", toJson (← render d.type)), ("prop", toJson (← isProp d.type))]
    return (.arr binders, ← render body)

def extract (ci : ConstantInfo) : MetaM Json := do
  let env ← getEnv
  let name := ci.name
  let some idx := env.getModuleIdxFor? name | throwError "not imported"
  let mod := env.header.moduleNames[idx.toNat]!
  let loc ← findDeclarationRanges? name
  let (binders, conclusion) ← telescope ci.type
  let doc ← findSimpleDocString? env name
  return Json.mkObj [("name", toJson name.toString), ("module", toJson mod.toString),
    ("kind", toJson (kind ci)), ("status", .str "loaded"),
    ("line", toJson ((loc.map (·.selectionRange.pos.line)).getD 0)),
    ("column", toJson ((loc.map (·.selectionRange.pos.column)).getD 0)),
    ("statement", toJson (← render ci.type)),
    ("tree", tree ci.levelParams ci.type),
    ("universes", toJson (ci.levelParams.map Name.toString)), ("binders", binders),
    ("conclusion", toJson conclusion), ("doc", toJson (doc.getD "")),
    ("dependencies", namesJson ci.getUsedConstantsAsSet),
    ("type_dependencies", namesJson ci.type.getUsedConstantsAsSet),
    ("axioms", toJson ((← collectAxioms name).map Name.toString))]

structure Target where
  type : Expr
  levels : List Name
  source : Option Name

def readTarget (r : Request) : TermElabM Target := do
  if !r.targetDecl.isEmpty then
    let c ← getConstInfo r.targetDecl.toName
    return ⟨c.type, c.levelParams, some c.name⟩
  let .ok stx := Parser.runParserCategory (← getEnv) `term r.target
    | throwError "invalid Lean target syntax"
  let t ← Term.withoutErrToSorry do
    let ty ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    Term.levelMVarToParam (← instantiateMVars ty)
  if t.hasMVar || t.hasFVar || t.hasSorry then throwError "target is not closed or contains sorry"
  return ⟨t, (collectLevelParams {} t).params.toList, none⟩

def answer (ci : ConstantInfo) (status relation : String)
    (proof := "") (obligations : Array String := #[]) (axioms : NameSet := {})
    (deps : NameSet := {}) (selfRef := false) (uses : Json := .null)
    (trace : Json := .null) : Json :=
  Json.mkObj [("name", toJson ci.name.toString), ("status", .str status),
    ("relation", .str relation), ("proof", .str proof), ("obligations", toJson obligations),
    ("axioms", namesJson axioms), ("dependencies", namesJson deps),
    ("uses_target_directly", toJson selfRef), ("uses_target", uses),
    ("target_trace", trace)]

def traceRecord (status : String) (visited : Nat) (path : List Name := []) : Json :=
  Json.mkObj [("status", .str status), ("visited", toJson visited),
    ("path", toJson (path.map Name.toString))]

-- Follow the actual proof and target-type dependencies, including the bodies
-- of intermediate definitions. An incomplete walk has an unknown result.
def traceTarget (env : Environment) (roots : NameSet) (target : Name) : Json × Json := Id.run do
  if roots.contains target then return (.bool true, traceRecord "found" 0 [target])
  let mut seen : NameSet := {}
  let mut todo : Array (Name × List Name) := #[]
  let mut incomplete := false
  for n in roots do
    seen := seen.insert n
    todo := todo.push (n, [])
  let mut i := 0
  while i < todo.size do
    let (n, path) := todo[i]!
    if n == target then return (.bool true, traceRecord "found" i (n :: path).reverse)
    if seen.size > 30000 then return (.null, traceRecord "budget" i)
    i := i + 1
    let some info := env.toKernelEnv.find? n | do
      incomplete := true
      continue
    let parent := n :: path
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then
        seen := seen.insert dep
        todo := todo.push (dep, parent)
  if incomplete then return (.null, traceRecord "missing" i)
  return (.bool false, traceRecord "complete" i)

-- A successful application in MetaM is insufficient. Ask the kernel to check
-- a closed new declaration, then discard the resulting environment.
def verify (t : Target) (ci : ConstantInfo) (proof : Expr) (relation : String) :
    MetaM Json := do
  let env ← getEnv
  if proof.hasMVar || proof.hasFVar || proof.hasSorry then
    throwError "candidate is not closed or contains sorry"
  let decl := Declaration.thmDecl {
    name := `LeanResearchJob.result, levelParams := t.levels, type := t.type, value := proof }
  let .ok _ := env.addDeclCore 100000000 4096 decl none (doCheck := true)
    | throwError "kernel rejected the proposed declaration"
  let deps := proof.getUsedConstantsAsSet
  let mut axs : NameSet := {}
  for n in deps.toList ++ t.type.getUsedConstants.toList do
    for a in ← collectAxioms n do axs := axs.insert a
  let (uses, trace) := match t.source with
    | none => (Json.null, Json.null)
    | some name => traceTarget env (deps ++ t.type.getUsedConstantsAsSet) name
  return answer ci "kernel_checked" relation (← render proof) #[] axs deps
    (t.source.any (fun n => deps.contains n)) uses trace

-- Project only a syntactically visible conjunction or equivalence. Each
-- projection remains subject to unification and the same kernel check.
def routes (ci : ConstantInfo) : MetaM (Array Expr) := do
  let c ← mkConstWithFreshMVarLevels ci.name
  forallTelescope (← inferType c) fun args body => do
    let ps := if body.isAppOf ``And then #[``And.left, ``And.right]
      else if body.isAppOf ``Iff then #[``Iff.mp, ``Iff.mpr] else #[]
    let mut out := #[c]
    for p in ps do
      let projected ← mkAppM p #[mkAppN c args]
      out := out.push (← mkLambdaFVars args projected)
    return out

-- Only retain steps whose terms the kernel accepts in this local context.
-- Failure rolls the state back to preserve the unresolved subgoal.
def supply (g : MVarId) (p : Expr) (name : Option Name) : MetaM Json := g.withContext do
  let via ← match name with
    | some n => do
      unless ((← getEnv).getModuleIdxFor? n).isSome do throwError "supplier not imported"
      let pending ← g.applyConst n {newGoals := .all}
      for h in pending do
        unless ← h.isAssigned do h.assumption
      pure n.toString
    | none => do
      if p.hasFVar then throwError "decide requires a closed proposition"
      g.assign (← mkDecideProof p)
      pure "decide"
  let term ← instantiateMVars (mkMVar g)
  if term.hasMVar || term.hasSorry then throwError "supplier expression is incomplete"
  let env ← getEnv
  let lctx ← getLCtx
  let .ok ty := Kernel.check env lctx term | throwError "failed subgoal kernel check"
  unless Kernel.isDefEqGuarded env lctx p ty do throwError "supplier does not close subgoal"
  let mut axs : NameSet := {}
  for dep in term.getUsedConstants ++ p.getUsedConstants do
    for a in ← collectAxioms dep do axs := axs.insert a
  return Json.mkObj [("goal", .str (← render p)), ("via", .str via),
    ("proof", .str (← render term)), ("axioms", namesJson axs)]

-- Only checked steps survive backtracking. Search costs persist across rollback.
partial def plan (r : Request) (g : MVarId) (fuel : Nat)
    (budget : IO.Ref Nat) (frontier : IO.Ref (Array String))
    (parents : List Expr := []) : MetaM Json := g.withContext do
  let p ← instantiateMVars (← g.getType)
  if p.hasMVar || !(← isProp p) || parents.contains p then
    throwError "not a concrete new proposition"
  if fuel == 0 then
    if (← frontier.get).size < 24 then
      let text ← render p
      frontier.modify fun pending => if pending.contains text then pending else pending.push text
    throwError "supplier depth exhausted"
  let mut choices := r.suppliers.map (fun s => some s.toName)
  if r.decide then choices := choices.push none
  for choice in choices do
    if (← budget.get) == 0 then throwError "supplier budget exhausted"
    budget.modify (· - 1)
    if let some step ← observing? (m := MetaM) (supply g p choice) then return step
  for s in r.suppliers do
    if (← budget.get) == 0 then throwError "supplier budget exhausted"
    budget.modify (· - 1)
    let saved ← saveState
    try
      let n := s.toName
      unless ((← getEnv).getModuleIdxFor? n).isSome do throwError "unknown supplier"
      let sub ← g.applyConst n {newGoals := .all}
      let mut children := #[]
      for h in sub do
        unless ← h.isAssigned do
          unless ← h.assumptionCore do
            children := children.push (← plan r h (fuel - 1) budget frontier (p :: parents))
      let term ← instantiateMVars (mkMVar g)
      if term.hasMVar || term.hasSorry then throwError "incomplete supplier"
      let env ← getEnv
      let lctx ← getLCtx
      let .ok ty := Kernel.check env lctx term | throwError "kernel rejected branch"
      unless Kernel.isDefEqGuarded env lctx p ty do throwError "wrong branch type"
      let mut axs : NameSet := {}
      for dep in term.getUsedConstants ++ p.getUsedConstants do
        for a in ← collectAxioms dep do axs := axs.insert a
      return Json.mkObj [("goal", .str (← render p)), ("via", .str s),
        ("proof", .str (← render term)), ("axioms", namesJson axs), ("children", .arr children)]
    catch _ =>
      saved.restore
  throwError "no closed branch"

def applySuppliers (r : Request) (goals : List MVarId) (frontier : IO.Ref (Array String))
    (budget : IO.Ref Nat) : MetaM (Array Json) := do
  if r.suppliers.isEmpty && !r.decide then return #[]
  let mut steps := #[]
  for g in goals do
    if ← g.isAssigned then continue
    if let some step ← observing? (m := MetaM) (plan r g r.rounds budget frontier) then
      steps := steps.push step
  return steps

-- Retain binders in order. Drop only unused propositions, then check the
-- complete reduced statement with a second kernel declaration.
def reduction (t : Target) (ci : ConstantInfo) (xs : Array Expr)
    (body term : Expr) : MetaM Json := do
  let mut kept := #[]
  let mut dropped := #[]
  let mut needed := #[body, term]
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    if (← isProp d.type) && !(needed.any (·.containsFVar x.fvarId!)) then
      dropped := dropped.push (Json.mkObj [("name", .str d.userName.toString),
        ("type", .str (← render d.type))])
    else
      kept := kept.push x
      needed := needed.push d.type
  if dropped.isEmpty then throwError "no reduction"
  let smaller ← mkForallFVars kept.reverse body
  let result ← verify {t with type := smaller} ci (← mkLambdaFVars kept.reverse term) "reduced"
  return (result.setObjVal! "statement" (.str (← render smaller))).setObjVal!
    "removed" (.arr dropped.reverse)

def withSteps (row : Json) (steps : Array Json) : Json :=
  if steps.isEmpty then row else row.setObjVal! "resolved" (.arr steps)

def resolve (t : Target) (ci : ConstantInfo) (r : Request) : MetaM Json := do
  let env ← getEnv
  unless ← isProp t.type do throwError "resolution requires a proposition"
  if ci.levelParams.length == t.levels.length then
    let lvls := t.levels.map Level.param
    let ty := ci.instantiateTypeLevelParams lvls
    if Kernel.isDefEqGuarded env {} ty t.type then
      let rel := if tree t.levels ty == tree t.levels t.type then "alpha" else "defeq"
      return ← verify t ci (mkConst ci.name lvls) rel
  forallTelescope t.type fun xs body => do
    let mut best : Option (Array String × Array Json) := none
    let frontier ← IO.mkRef (#[] : Array String)
    let budget ← IO.mkRef (512 : Nat)
    let (context, _) ← telescope t.type
    for candidate in ← routes ci do
      let s ← saveState
      let goal ← mkFreshExprMVar body
      let some subgoals ← observing? (m := MetaM) (goal.mvarId!.apply candidate
          {newGoals := .all, allowSynthFailures := true}) | do
        s.restore
        continue
      for g in subgoals do
        unless ← g.isAssigned do
          if ← isProp (← g.getType) then discard g.assumptionCore
      let steps ← applySuppliers r subgoals frontier budget
      let mut missing := #[]
      for g in subgoals do
        unless ← g.isAssigned do
          missing := missing.push (← render (← instantiateMVars (← g.getType)))
      if missing.isEmpty then
        let term ← instantiateMVars goal
        let proof ← mkLambdaFVars xs term
        let mut result := withSteps (← verify t ci proof "application") steps
        if let some reduced ← observing? (m := MetaM) (reduction t ci xs body term) then
          result := result.setObjVal! "reduced" reduced
        return result.setObjVal! "context" context
      if best.isNone || best.any (·.1.size > missing.size) then best := some (missing, steps)
      s.restore
    if let some (gs, steps) := best then
      let row := withSteps (answer ci "obligations" "application" "" gs) steps
      let row := (row.setObjVal! "context" context).setObjVal! "frontier" (toJson (← frontier.get))
      return row.setObjVal! "budget_exhausted" (toJson ((← budget.get) == 0))
    return answer ci "no_match" "none"

def errorRow (n : String) (status err : String) : Json :=
  Json.mkObj [("name", .str n), ("status", .str status), ("error", .str err)]

def process (imports : Array String) (r : Request) : TermElabM Json := do
  let env ← getEnv
  let t ← if r.action == "resolve" then some <$> readTarget r else pure none
  let mut names := r.names.map String.toName
  if names.isEmpty then
    for m in imports do
      let some idx := env.getModuleIdx? m.toName | throwError "module not found {m}"
      names := names ++ env.header.moduleData[idx.toNat]!.constNames
  let mut rows := #[]
  for n in names do
    let some ci := env.find? n | do
      rows := rows.push (errorRow n.toString "missing" "not present in this environment")
      continue
    let s ← saveState
    try
      let row ← match t with
        | none => extract ci
        | some target => resolve target ci r
      rows := rows.push row
    catch e =>
      rows := rows.push (errorRow n.toString "error" (← e.toMessageData.toString))
    finally s.restore
  return Json.mkObj [("rows", .arr rows), ("target", .str r.target),
    ("elaborated", .str (← match t with
      | some target => render target.type
      | none => pure ""))]

def execute : TermElabM Unit := do
  let data ← IO.FS.readFile "request.json"
  let .ok job := (Json.parse data >>= fromJson? (α := Job))
    | throwError "invalid research job"
  let results ← job.items.mapM (process job.imports)
  let mods := (← getEnv).header.moduleNames.map Name.toString
  IO.FS.writeFile "response.json"
    (Json.mkObj [("results", .arr results), ("modules", toJson mods)]).compress

end LeanResearchJob

set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftTermElabM LeanResearchJob.execute
