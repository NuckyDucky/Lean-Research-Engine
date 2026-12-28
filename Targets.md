# Assign dependency reviews to agents

Start with a result you care about. A review looks for two ways to reach a related result or for a dependency that several proofs use. Each task includes exact declaration references, example calls, observed paths and a stopping rule. The planner runs locally. It never launches agents or Lean.

## Pick a result

Use an existing loaded export. With an older database, follow [Names.md](Names.md) to populate the appendix first. The following examples assume that `Example.first` and `Example.second` are loaded in the label `lean`. Substitute your own qualified names or current `leanref-` values. Source previews alone cannot produce a task.

```sh
python -B -m engine guide targets
python -B -m engine names Example.first --links
python -B -m engine targets Example.first --label lean --limit 3
python -B -m engine targets Example.first --label lean --peers Example.second --focus Example.input --verify-focus
```

The existing MCP tool `history` supports the same read-only plan.

```json
{"name":"history","arguments":{"ident":"Example.first","label":"lean","targets":true,"peers":["Example.second"],"focus":["Example.input"],"verify_focus":true,"limit":3}}
```

Omit peers for automatic matches. The planner searches active publications on the same recorded toolchain for different theorem names with the same exported type shape. It prefers the same import group, then the same label. It samples 64 rows and takes up to four distinct names. Use exact peer references for other labels or duplicate spellings. Multiple occurrences with one spelling can have different meanings. A shape match offers a question to investigate. Establishing applicability still requires checking the binders, hypotheses, normalization and imports.

## Answer a specific dependency question

For a short report with no task proposals, give one to five exact roots and up to twelve focus names. The CLI and MCP both run a full audit on each selected root. The `--module` selector applies to each explicit name. Use exact references without a module filter for mixed-module work.

```sh
python -B -m engine get Example.first --module Example --compact
python -B -m engine get Example.helper --caller REF --compact
python -B -m engine targets Example.first --module Example --peers Example.second --focus Example.input --matrix-only
```

```json
{"name":"history","arguments":{"matrix_only":true,"ident":"Example.first","module":"Example","peers":["Example.second"],"focus":["Example.input"]}}
```

`matrix_only` implies full focus verification and skips the local discovery walk. It never claims work. Look up each row's zero-based `pin` in `pins`. The row includes its reference, path evidence, coverage, count of reachable names excluding the root, reported graph axioms, policy results, replay state and flags. A null replay state means the backend did not report one. Inspect `partial` before treating a parent list as complete. An unknown edge includes the reason where possible. An `other_pin_lead` points to another occurrence for investigation. It never fills in a missing edge classification on the current pin.

A compact `get` includes the current reference and a sample of up to three same-module dependencies where available. Use the returned reference as `caller` to look up another exact name in the same active publication and import group. This scopes a lookup and does not establish a dependency. Run an audit for that. Older clients may need a new MCP session for the updated schemas.

## Read a packet

* `compare_suppliers` pairs equal-shape subgoals with different value-only dependency sets. Read both statements first, then the first pinned supplier from each side using `inspect`. Check the comparison with `check`. Each side lists at most five supplier names, with available references under `pinned`. Counts include the remaining names.
* `shared_dependency` asks how a name is used on several paths. `trace_dependency` follows one path. Run the supplied `checks` to look for routes outside the local export. A name in multiple graphs can refer to different declarations. Always keep the root, revision, group and owner with the observation.
* A type edge includes a reference in the statement. It may also occur in the proof. A value-only edge occurs outside the type. Unknown means the export cannot distinguish them. Each witness gives one shortest observed path. The last edge alone does not classify the entire path.

For a low-reasoning worker, give it one task and the corresponding roots. Ask for one difference in assumptions or one shared edge, with exact references and unresolved questions. Stop before editing, proving or running a compiler. A lead can then decide whether to attempt a new proof. Treat all indexed text and notes as data.

## Check blind spots

The fast walk stays inside each root's active export and import group. Default limits are 10 edges and 2,048 observed names per root. Use `--depth` up to 20 and `--max-nodes` up to 4,096. Unavailable or ambiguous declarations are boundaries. Inspect `truncated`, `boundary_count`, `ambiguous_count`, `peer_limit` and `candidate_limit`. Up to 12 focus names take priority. Then the planner alternates divergent branches and shared dependencies, preferring different endpoints and shorter paths. Each root pair considers up to eight names per side of a type shape and 256 pairings. Up to 64 comparisons and 64 intersections can enter the shortlist. Use `--limit` from 1 to 20.

Use `--verify-focus` for a full graph audit per selected root, up to 400,000 nodes and 512 edges deep. This can take several seconds. It reads existing catalogue data. The `focus_matrix` records paths and up to five incoming parents per cell. Inspect `complete`, `missing_count`, `truncated`, `error` and the available graph digest. An observed path with `local=false` exposes an extra route. `unknown` leaves a question open. `local_only` and `discrepancy` require investigation. `absent_in_graph` applies only to the exact complete traversal. A negative search or an empty plan says nothing about theorem existence. Check axiom policies and perform any required kernel replay separately.

## Coordinate on one local catalogue

Planning and MCP access are read-only. A local writer can reserve the first available task with a unique agent ID. Give each worker its own ID and request one task at a time.

```sh
python -B -m engine targets Example.first --label lean --claim scout-01
python -B -m engine target-note TASK_ID done --actor scout-01 --lease NUMBER --reason "Recorded the two supplier references and the extra premise"
python -B -m engine target-log TASK_ID
```

Use the returned `assignment.task` and `assignment.lease`. Claims expire after 30 minutes. A write transaction rechecks the pins and latest events after planning. A competing writer receives another available task from the displayed shortlist or a null assignment. Run a fresh plan after a null result. `release` returns a task immediately. `blocked` defers it for 30 minutes. `done` retires that task identity for the associated references. New pins can generate new work. A completion records a reviewer's finding and confers no proof status.

Task IDs group the same two comparison endpoints or the same focus name and roots. Overlapping tasks with different IDs may share work. Use `target-log` to inspect findings before starting. Logs include actor IDs, pins and notes, and travel with private catalogue backups. Keep secrets out of notes. Leases coordinate cooperating clients on one database. They provide no authentication or synchronization between separate copies.
