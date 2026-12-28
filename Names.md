# Names, revisions and reuse

Use the appendix to compare occurrences before choosing a theorem. A spelling can appear in different projects, import groups and revisions with different assumptions.

## Look up an occurrence

Run these commands in the environment where you installed the package. The examples use the default local catalogue. Add `--db PATH` before the subcommand for a different database.

```sh
lean-research names Example.step
lean-research names Example.step --links
lean-research names "*" --limit 20
lean-research names "?"
```

The first query shows loaded occurrences, source previews and the local review history. `*` lists repeated active theorem names. `?` lists names with proposals or decisions. A date describes when this catalogue recorded an entry. It establishes neither authorship nor priority.

Choose a row by its label, revision, module, group and statement. Use the returned `ref` or the exact `dated_name`. In these examples replace `REF`, `OTHER_REF` and `DATED_NAME` with those values.

```sh
lean-research get REF --compact
lean-research get dated:DATED_NAME --compact
lean-research names REF --links
lean-research names REF --joint OTHER_REF
lean-research audit REF --scope full --forbid sorryAx
```

- A `leanref-` value includes a local declaration locator bound to the publication. Use it with the catalogue that issued it. An inactive reference remains inspectable through `names`. Resolving it for a current application requires selecting a current occurrence.
- `--links` finds direct callers of the exact spelling in active exports. A caller in another profile may bind that spelling differently. A type shape match is a way to find candidates. Compare the statements, premises and imports and check the application in Lean.
- `--joint` checks selected output paths, case-folded collisions, overlapping exported names and available operator-pinned object mappings. It reads stored metadata. Coverage counts the selected modules with mappings. Other imports, sidecars and current file bytes need separate verification. Test the combined imports with your compiler before relying on them.
- A full audit covers the indexed closure. Check `graph_complete`, `missing_count`, both axiom policies and any required or forbidden paths. Missing dependency rows leave the audit incomplete. An extraction of just one name can have this limitation.

Read-only clients can request `history` with `appendix=true`, the same `ident`, and optional `links=true` or `joint=[OTHER_REF]`.

## Record a local decision

Read `review.head` before changing a name. Use `new` for its first event and the last observed head hash for each subsequent event. The command rejects a stale head. If another reviewer has appended an event, inspect that event before deciding again.

```sh
lean-research name-record Example.step propose --ref REF --actor reviewer --reason "Candidate for the current imports" --expected new
lean-research names Example.step
lean-research name-record Example.step preferred --ref REF --actor owner --reason "Reviewed the quantified statement and audit" --expected HEAD
lean-research get chosen:Example.step --compact
```

`draft` gives a proposed name a dated suffix. `propose` records a candidate. Both preserve the current decision. `preferred` and `alias` select an active occurrence for `chosen:`. `retired` marks an occurrence as retired. `reopen` clears the selection. Omit `--ref` for `draft` and `reopen`. A later publication that displaces the selected occurrence requires another review. The ledger leaves Lean files unchanged.

Actor labels identify the stated reviewer. The append-only event chain detects inconsistent edits relative to the saved head. Keep a trusted copy of the head or a backup elsewhere to detect replacement of the entire database.

## Bind a source file to a loaded module

A simple `sources` entry such as `{"Example":"/workspace/Example.lean"}` provides navigation only. To offer a source-backed occurrence for local review, configure an **operator-pinned pair**. Use a trusted build and independently establish that the specified object came from the specified source bytes. The example paths and hashes are placeholders. Replace them with absolute paths and lowercase SHA-256 digests of your files.

```json
{
  "lean": "/tools/lean/bin/lean",
  "lib": ["/workspace/build/lib/lean"],
  "imports": ["Example"],
  "cache": "/workspace/extraction-cache",
  "sources": {
    "Example": {
      "path": "/workspace/Example.lean",
      "source_sha256": "REPLACE_WITH_SOURCE_SHA256",
      "object": "/workspace/build/lib/lean/Example.olean",
      "object_sha256": "REPLACE_WITH_OBJECT_SHA256"
    }
  }
}
```

```sh
lean-research --config profile.json extract --label example
lean-research names Example.step
```

The cached extraction receipt must match the worker fingerprint, toolchain, imports and declaration rows. Its explicit object inventory must contain one unambiguous matching object for the module. The importer checks the two supplied file hashes. For paired publications, use the returned `revision` as the catalogue pin. It also covers the pair and receipt metadata, so it differs from the worker fingerprint.

The worker loads objects. **The operator supplies the source-to-object assertion.** A matching receipt provides no independent proof of compilation, authorship or transitive replay. Source-backed review rechecks the active module, original source, object and receipt hashes. Keep those files available at the pinned paths. If they change, verify the new build and publish again. Only load libraries and receipts from trusted sources.

## Upgrade and cache behavior

New environment imports record their names in the publication transaction. To index active environments from an older database, back it up first and run this command once from the source tree or installed Python environment.

```sh
python -m engine.name_index --db .data/research.db --apply
```

The upgrade records visible publications and cannot reconstruct earlier revisions that were never recorded. Subsequent publications preserve their predecessors in the appendix.

Source scans cache lexical features. Worker extractions can reuse text postings and subtree hashes, and streaming imports can reuse unchanged module bodies and local rankings. A cache hit carries no decision or audit approval. Every changed occurrence retains its own statement, location, dependencies and axiom evidence. Inspect `source_reuse` on source scans and `index_reuse` on worker imports to distinguish reused bodies from cached features.
