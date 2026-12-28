import Lean

/-!
Read direct import headers of trusted objects. Lean 4.37's mkModuleData
copies the same header into every part, so the base .olean is sufficient.
This worker never imports an input module into its environment.
-/
open Lean
namespace ObjectImports

structure Request where
  paths : Array String
  modules : Array (String × String)
  deriving FromJson

-- No reference into the mapped module may escape to the caller. In
-- particular a one-component Name.toString can share its original string.
@[noinline] def header (path : String) : IO (Array String × CompactedRegion) := do
  let (data, region) ← readModuleData (System.FilePath.mk path)
  let names ← Runtime.deepCopy (data.imports.map fun i => i.module.toString)
  return (names, region)

def run (job : Request) : IO Unit := do
  let index := job.modules.foldl
    (fun (s : Std.HashMap String String) e => s.insert e.1 e.2) {}
  IO.FS.withFile "imports.jsonl" .write fun out => do
    let mut queue := job.paths
    let mut seen : Std.HashSet String := {}
    let mut i := 0
    while i < queue.size do
      let path := queue[i]!
      i := i + 1
      if seen.contains path then continue
      seen := seen.insert path
      let (names, region) ← header path
      let _ ← unsafe CompactedRegion.free region
      out.putStrLn (toJson (path, names)).compress
      for name in names do
        if let some child := index[name]? then
          if !seen.contains child then queue := queue.push child

end ObjectImports

def main : IO Unit := do
  let raw ← IO.FS.readFile "request.json"
  let .ok job := (Json.parse raw >>= fromJson? (α := ObjectImports.Request))
    | throw (IO.userError "invalid object header request")
  ObjectImports.run job
