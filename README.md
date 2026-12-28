# Lean Research Engine

Use and adapt this engine for your own mathematical research. Retain the [MIT copyright and permission notice](LICENSE) when sharing copies or substantial portions of the software. Find declarations across Lean sources and revisions, inspect dependencies, and recover a local catalogue with its hardlinks intact. The CLI and the eleven MCP tools share the same index and built-in guide.

[Assignment guide](Targets.md) · [Names and reuse](Names.md) · [Shared work](Sharing.md) · [Backup and restore](Backup.md) · [Reproducible checks](Validation.md) · [MCP configuration](mcp.example.json) · [MIT license](LICENSE)

## Try it in a fresh checkout

Use Python 3.11 or newer with SQLite FTS5 and JSON support. Git is needed for history indexing. Source search, the CLI, MCP, and backups use the standard library. No API key or Lean installation is required for these steps.

```sh
python -B integration/install.py --apply
python -B -m engine guide
python -B -m engine index examples --label local
python -B -m engine search Demo.first --label local --exact
python -B -m engine context Demo.first --label local --budget 1200
python -B -m engine get Demo.first --label local --compact
```

Run from the repository root. In PowerShell you can also use `./research.ps1 guide`. Set `LEAN_RESEARCH_PYTHON` if the launcher should use a specific Python interpreter. Install with `python -m pip install .` for the `lean-research` entry point. For optional token budgeting, install the `tokens` extra and set `TIKTOKEN_CACHE_DIR` to an existing cache containing the `o200k_base` vocabulary. Byte budgets work offline without it.

## Try a dependency review in two projects

Version 0.7.1 can suggest small reviews from the overlap between proofs. Run this disposable example without Lean or an existing database.

```sh
python -B -m examples.target_demo
```

Two simulated exports share a bound and use different suppliers. The example shows the paths, gives each reviewer a different task and removes the temporary catalogue on exit. Use [Targets.md](Targets.md) to repeat the workflow on real loaded results. A review can reveal an assumption worth investigating. Checking a replacement needs a separate Lean run.

## Work with your own project

```sh
python -B -m engine index ../MyProject --label current
python -B -m engine git ../MyProject HEAD --label committed
python -B -m engine stats
python -B -m engine guide search
python -B -m engine guide audit
python -B -m engine guide tools
```

Use an explicit label for each revision you want to keep. Reusing a label updates that snapshot. Indexing a directory, a Git revision or a ZIP gives source evidence. For loaded Lean declarations, use a trusted Lean 4.37.0 executable and existing compiled libraries. For example, create a private `lean-config.json` with the executable and the ordered directories that hold the project's imports.

```json
{
  "lean": "/absolute/path/to/lean",
  "lib": ["/absolute/path/to/project/library"],
  "imports": ["MyProject"],
  "cache": ".data/lean-cache"
}
```

```sh
python -B -m engine --config lean-config.json extract MyProject.result --label loaded
python -B -m engine get MyProject.result --label loaded --compact
python -B -m engine audit MyProject.result --label loaded --scope full
```

A named extraction can leave dependencies outside the snapshot. Extract the full relevant module set before interpreting a graph audit. Check the exact imports, revision, hypotheses, universe levels and allowed axioms before relying on a checked application. This distribution uses operator-supplied import paths and a single indexed environment per audit. It does not build dependencies or bundle a project registry, research corpus, or compiler queue.

## Agent access

For Codex, review a dry run before applying the managed server and guidance entries.

```sh
python -B integration/install.py --codex
python -B integration/install.py --codex --apply
```

The installer preserves existing catalogues and backs up changed client files. It stops on a conflicting server entry. Restart the client and call `stats(guide="start")`. For other clients adapt [the stdio example](mcp.example.json) with absolute paths. The server opens the index read-only. Pass `--db PATH` to select a different database and `--config PATH` to enable trusted Lean operations. Configure only libraries you trust.

| Goal | MCP tools |
| --- | --- |
| Find the right revision and discover the API | `stats` |
| Search formulas, rank related declarations and inspect compact types | `search`, `tree`, `context`, `get` |
| Check earlier versions and possible equivalents | `history`, `equivalents` |
| Trace dependency paths and compare assumptions | `audit`, `compare` |
| Find dated names, collisions and cross-project links | `history(appendix=true, links=true)` |
| Suggest small comparisons and audit focus names | `history(targets=true, focus=[…], verify_focus=true)` |
| Review shared drafts, assignments and feedback | `stats(share="find")`, `stats(share="inbox")` |
| Propose suppliers and check applications with Lean | `gap`, `resolve` |

Start with `mode="type"` or a tree query. For connected results, use `mode="related"` with a fully qualified declaration and an exact loaded label. Verify paths with `audit`. Inspect incomplete edges before making an independence claim. Supplier cuts model hypothetical replacements. A consumer skeleton leaves proof obligations. A search can miss a theorem for many reasons, including limited index coverage.

## Reuse work across revisions

The index reuses unchanged declaration data during publication and keeps a [name appendix](Names.md) with occurrence references, dates and review decisions. Use `names --links` to explore suppliers and consumers. Compare the two exact pins with `compare` and inspect incoming edges with `audit`. See [Sharing.md](Sharing.md) for temporary drafts, hardlinked source views, independent checkouts, corrections and acceptance requirements. Local votes and naming decisions never certify a proof.

## Keep recoverable snapshots

```sh
python -B -m engine catalogue --vault ../private-vault enable
python -B -m engine catalogue status
python -B -m engine guide backup
```

Backups are opt-in and local. The worker reacts to published catalogue changes. It does not watch unindexed proof edits. Keep your private vault outside the checkout. See [Backup.md](Backup.md) for one-off backups, validation, safe restoration and reinstall instructions.

## Test the installation

```sh
python -B -m unittest discover -s tests
python -B integration/smoke.py
python -B integration/recovery_smoke.py
```

These tests use temporary data and require a filesystem that supports hardlinks. The second smoke test starts and stops a disposable worker. Neither smoke test invokes Lean.
