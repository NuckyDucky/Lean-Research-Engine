module
public import Lean
import all Lean.Util.CollectAxioms
public section
open Lean

def lines (file : String) : IO (Array String) := do
  return ((← IO.FS.readFile file).splitOn "\n").toArray.map (·.trimAscii.toString)
    |>.filter (· != "")

-- A native import with loadExts=false does not run addImportedFn. Restore
-- this one extension from its own imported arrays without loading plugins.
-- Query the actual kernel-selected body and sample an exported control.
def fillAxioms (env : Environment) : IO Unit := do
  let mut imports : Array (Array (Name × Array Name)) := #[]
  for m in env.header.moduleNames do
    let some idx := env.getModuleIdx? m | throw (IO.userError "missing module")
    imports := imports.push (exportedAxiomsExt.getModuleEntries env idx)
  let axs : ExportedAxiomsState := { importedModuleEntries := imports }
  let env := exportedAxiomsExt.setState env axs
  let mut pending : Array (Name × Name × Option (Array Name)) := #[]
  for m in ← lines "locals.txt" do
    let some idx := env.getModuleIdx? m.toName | throw (IO.userError s!"module drift {m}")
    let mut sampled := false
    for ci in env.header.moduleData[idx.toNat]!.constants do
      let prior := imports[idx.toNat]!.binSearch (ci.name, #[]) (fun a b => Name.quickLt a.1 b.1)
      if prior.isSome && sampled then continue
      if env.toKernelEnv.find? ci.name == some ci then
        sampled := sampled || prior.isSome
        pending := pending.push (m.toName, ci.name, prior.map (·.2))
  let action : CoreM (Array (Array Name)) := pending.mapM fun (_, n, _) => collectAxioms n
  let results ← action.toIO' {fileName := "Live.lean", fileMap := default} {env}
  let mut controls := 0
  let out ← IO.FS.Handle.mk "computed.jsonl" .write
  for (m, n, old) in pending, found in results do
    if let some expected := old then
      unless found == expected do throw (IO.userError s!"precomputed control mismatch {n}")
      controls := controls + 1
    else
      out.putStrLn (Json.arr #[.str m.toString, .str n.toString, toJson (found.map Name.toString)]).compress
  out.flush
  IO.println s!"Lean.collectAxioms {pending.size-controls} computed, {controls} matching controls"

def main : IO Unit := do
  let some base ← IO.getEnv "BULK_SYSROOT" | throw (IO.userError "missing sysroot")
  initSearchPath (System.FilePath.mk base)
  let roots ← lines "roots.txt"
  let env ← importModules (roots.map fun s => ({module := s.toName} : Import)) {}
              (level := .private)
  IO.FS.writeFile "loaded.txt" (String.intercalate "\n" (env.header.moduleNames.toList.map Name.toString))
  fillAxioms env
