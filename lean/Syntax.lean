import Lean

/- This trusted driver treats the target as data. It never calls processHeader,
   a target elaborator, a macro expander, or an import loader. -/
open Lean
namespace SourceInspector

structure Source where
  path : String
  text : String
  deriving FromJson

def spanOf (ctx : Parser.InputContext) (stx : Syntax) : Json := Id.run do
  let some a := stx.getPos? | return .null
  let some b := stx.getTailPos? | return .null
  let p := ctx.fileMap.toPosition a
  let q := ctx.fileMap.toPosition b
  return Json.mkObj [("start", toJson a.byteIdx), ("end", toJson b.byteIdx),
    ("line", toJson p.line), ("column", toJson p.column),
    ("endLine", toJson q.line), ("endColumn", toJson q.column)]

def categoryOf (decl : Syntax) : String :=
  if decl.isOfKind ``Parser.Command.definition then "def"
  else if decl.isOfKind ``Parser.Command.«structure» && decl[0][0].getAtomVal == "class" then "class"
  else (decl.getKind.toString.splitOn ".").getLastD "unknown"

partial def decls (ctx : Parser.InputContext) (cmd : Syntax) : Array Json := Id.run do
  if cmd.isOfKind ``Parser.Command.«mutual» then
    return cmd[1].getArgs.flatMap (decls ctx)
  if !cmd.isOfKind ``Parser.Command.declaration then return #[]
  let d := cmd[1]
  let id := if d.isOfKind ``Parser.Command.«instance» then d[3][0][0] else d[1][0]
  let named := id.isIdent && !d.isOfKind ``Parser.Command.«example»
  return #[Json.mkObj [("category", toJson (categoryOf d)),
    ("name", if named then toJson id.getId.toString else .null),
    ("selection", if named then spanOf ctx id else .null), ("span", spanOf ctx cmd)]]

def diagnostics (phase : String) (messages : MessageLog) : IO (Array Json) := do
  let mut out := #[]
  for msg in messages.toList do
    out := out.push (Json.mkObj [("phase", toJson phase), ("line", toJson msg.pos.line),
      ("column", toJson msg.pos.column), ("message", toJson (← msg.data.toString))])
  return out

def inspectOne (env : Environment) (src : Source) : IO Json := do
  let ctx := Parser.mkInputContext src.text src.path
  let (header, initial, hmsgs) ← Parser.parseHeader ctx
  let mut imports := #[]
  for item in header.raw[2].getArgs do
    if let `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod) := item then
      imports := imports.push (Json.mkObj [("module", toJson mod.getId.toString),
        ("span", spanOf ctx item), ("loaded", toJson (env.header.moduleNames.contains mod.getId))])
  let mut state := initial
  let mut errors ← diagnostics "header" hmsgs
  let mut commands := #[]
  let mut stop := "eof"
  repeat
    let (cmd, next, messages) := Parser.parseCommand ctx { env := env, options := {} } state {}
    errors := errors ++ (← diagnostics "command" messages)
    if cmd.isOfKind ``Parser.Command.eoi then break
    commands := commands.push (Json.mkObj [("kind", toJson cmd.getKind.toString),
      ("span", spanOf ctx cmd), ("declarations", .arr (decls ctx cmd))])
    if Parser.isTerminalCommand cmd then
      stop := cmd.getKind.toString
      break
    if next.pos.byteIdx <= state.pos.byteIdx then
      stop := "no_progress"
      break
    state := next
  return Json.mkObj [("path", toJson src.path), ("imports", .arr imports),
    ("header", spanOf ctx header.raw), ("commands", .arr commands),
    ("diagnostics", .arr errors), ("stop", toJson stop)]

def run : Lean.Elab.Command.CommandElabM Unit := do
  let data ← IO.FS.readFile "request.json"
  let .ok files := (Json.parse data >>= fromJson? (α := Array Source))
    | throwError "invalid source request"
  let env ← getEnv
  let rows ← (files.mapM (inspectOne env) : IO (Array Json))
  IO.FS.writeFile "response.json" (Json.arr rows).compress

end SourceInspector

set_option maxHeartbeats 0 in
run_cmd SourceInspector.run
