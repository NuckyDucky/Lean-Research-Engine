import Lean

/-!
Read the selected proof bodies from the imported kernel environment. Work
with Lean names throughout so quoted names and generated indices survive.
This exports evidence about existing objects without replaying proofs.
-/
open Lean
namespace Lookup

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

def item (mod : Name) (ci : ConstantInfo) : String :=
  let deps := ci.getUsedConstantsAsSet.toArray.qsort Name.lt
  (Json.arr #[.str ci.name.toString, .str (kind ci), toJson (deps.map Name.toString),
    .str mod.toString]).compress

def lines (file : String) : IO (Array String) := do
  return ((← IO.FS.readFile file).splitOn "\n").toArray.map (·.trimAscii.toString)
    |>.filter (· != "")

-- Scan the module headers once to identify duplicates before traversing
-- bodies. Most imported names are unique.
def repeated (env : Environment) : IO NameSet := do
  let mut seen : Std.HashSet Name := {}
  let mut found : NameSet := {}
  for data in env.header.moduleData do
    for ci in data.constants do
      if seen.contains ci.name then
        found := found.insert ci.name
      else
        seen := seen.insert ci.name
  IO.println s!"distinct {seen.size} repeated {found.size}"
  return found

def owner (env : Environment) (n : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? n | throw (IO.userError s!"missing owner of {n}")
  return env.header.moduleNames[idx.toNat]!

def selected (env : Environment) (n : Name) : IO ConstantInfo := do
  let some ci := env.toKernelEnv.find? n | throw (IO.userError s!"missing declaration {n}")
  return ci

def run (env : Environment) (extra : NameSet) : IO Unit := do
  let repeats ← repeated env
  if repeats.size > 4000 then throw (IO.userError "duplicate budget exceeded")
  IO.FS.withFile "variants.jsonl" .write fun out => do
    for m in env.header.moduleNames, data in env.header.moduleData do
      for ci in data.constants do
        if repeats.contains ci.name then out.putStrLn (item m ci)
  IO.FS.withFile "winners.jsonl" .write fun out => do
    for n in repeats.toArray.qsort Name.lt do
      out.putStrLn (item (← owner env n) (← selected env n))
  IO.FS.withFile "closure.jsonl" .write fun out => do
    let mut queue := (← lines "seeds.txt").map String.toName
    let mut seen : NameSet := {}
    let mut i := 0
    while i < queue.size do
      if queue.size > 40000 then throw (IO.userError "closure budget exceeded")
      let n := queue[i]!
      i := i+1
      if seen.contains n then continue
      seen := seen.insert n
      let m ← owner env n
      if !extra.contains m then continue
      let ci ← selected env n
      out.putStrLn (item m ci)
      for dep in ci.getUsedConstantsAsSet do
        if !seen.contains dep then queue := queue.push dep

end Lookup

def main : IO Unit := do
  let some base ← IO.getEnv "BULK_SYSROOT" | throw (IO.userError "missing sysroot")
  initSearchPath (System.FilePath.mk base)
  let roots ← Lookup.lines "roots.txt"
  let extra := (← Lookup.lines "extra.txt").foldl
    (fun (s : NameSet) n => s.insert n.toName) {}
  let env ← importModules (roots.map fun s => ({module := s.toName} : Import)) {}
              (level := .private)
  IO.FS.writeFile "loaded.txt" (String.intercalate "\n" (env.header.moduleNames.toList.map Name.toString))
  Lookup.run env extra
