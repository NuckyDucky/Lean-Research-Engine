# Review Lean modules locally

Use a single trusted local catalogue with one or more reviewers. Nothing is sent to a server or to the named actors. Actor and author IDs record attribution. Restrict database and directory access to trusted collaborators, since the CLI does not authenticate identities or enforce an owner role.

## Share a draft

Start from the repository root with an existing catalogue. If necessary, create one with `python -m engine index Demo --label drafts` for your own source directory. The default database is `.data/research.db`. To select another one, insert `--db PATH` before the command.

```sh
python -m engine share init example
```

Keep editable Lean files in the returned `drafts` directory and local notes in `papers`. For this example, create `Example.lean` in `drafts`. The paper field holds a citation. Only the Lean file and supplied metadata enter the catalogue.

```sh
python -m engine share publish example .data/collaboration/example/drafts/Example.lean --author writer --title "Example result" --paper "Example notes, section 2"
python -m engine share find "Example result" --project example
python -m engine share show ITEM --include-code
python -m engine share assign ITEM --actor reviewer --task "Check the assumptions"
python -m engine share inbox reviewer
python -m engine share checkout ITEM example Revision.lean
```

Replace `ITEM` with the returned 64-digit item ID. The input must be a regular UTF-8 `.lean` file up to 2 MiB, without redirects or hardlinks. A draft can also come from an exact, unchanged file in an indexed local worktree. Without `--ref`, declarations remain text previews. A changed file requires a new publication. Use `--limit` and `--offset` to page through results. For more source, pass `--include-code --code-offset N` using `next_code_offset` in bytes.

Publication stores the exact bytes in SQLite. The view under `views/ITEM` links a separate snapshot to `source.lean`. **Never edit, execute or build into the view.** The original editable file has a separate identity. The CLI treats snapshots as immutable and verifies their bytes and link identity. Filesystem permissions still govern direct writes. If the volume refuses hardlinks, the item and assignments remain available in the catalogue. Inspect `link_error` and retry with `share link ITEM`. Checkout creates an independent file with a fresh filename. Review code and imports before any build.

## Give feedback

```sh
python -m engine share feedback ITEM up --actor reviewer
python -m engine share feedback ITEM correction --actor reviewer --message "Clarify the assumption" --target Example.result
python -m engine share inbox writer
python -m engine share thread ITEM
python -m engine share feedback ITEM resolved --actor writer --target EVENT --replacement NEW_ITEM
```

Each reviewer has one current vote per item. Use `up`, `down` or `clear`. Authors cannot vote on their own work. Use `comment` for a note and `bad_link` or `correction` for a blocking issue. Only the author may mark it resolved. Replace `EVENT` with its numeric event ID. Omit `--replacement NEW_ITEM` if there is no successor. Feedback and assignments are local records. Votes have no effect on proof evidence.

## Review an exact loaded theorem

A trusted operator must first match the intended source to its previously built object. Check the build provenance and imports. In the [Lean configuration](README.md) specify a cache directory, the library roots, imports and an entry in `sources` for the module. For example, merge these fields into the configuration, substituting absolute paths and lowercase SHA-256 values of the exact files.

```json
{
  "cache": "/example/cache",
  "lib": ["/example/lib"],
  "imports": ["Example"],
  "sources": {
    "Example": {
      "path": "/example/src/Example.lean",
      "source_sha256": "SOURCE_SHA256",
      "object": "/example/lib/Example.olean",
      "object_sha256": "OBJECT_SHA256"
    }
  }
}
```

A plain source path supports navigation only. A paired extraction needs a matching worker receipt with a unique module object. **The operator attests the source-to-object relationship.** The receipt records extraction from the imported environment. It cannot independently establish which source produced that object. Only the separate `extract` command below may invoke Lean. Review commands never do.

```sh
python -m engine --config lean-config.json extract Example.result Example.seed --label loaded
python -m engine names Example.result
python -m engine share publish example /example/src/Example.lean --author writer --title "Loaded result" --ref LEANREF
python -m engine share audit ITEM --require Example.seed --forbid sorryAx
```

Use the active `leanref-…` for the exact module, declaration and revision. Use the **new** item ID for the audit. The share lists all loaded declarations of that module present in the snapshot. The review covers only the selected theorem and its reachable dependencies. A named extraction might omit a dependency. Inspect `missing`, `missing_count`, `truncated`, the axiom report and the required and forbidden paths. If needed, extract the complete dependency set and publish the resulting reference. An ambiguous root, stale pin, changed evidence, incomplete walk, mismatched or disallowed axioms, failed path condition or unresolved report prevents acceptance. `eligible` describes audit evidence only. The owner must separately inspect hypotheses, attribution, build provenance and open reports.

## Record the decision

Only the owner should make this decision. Choose a catalogue name and check its current head with `python -m engine names Example.preferred`. Use `new` for a name with no history. Otherwise supply its exact current head. Repeat all required and forbidden paths at acceptance.

```sh
python -m engine share accept ITEM --name Example.preferred --actor owner --expected new --reason "Reviewed assumptions and dependencies" --require Example.seed --forbid sorryAx
python -m engine share show ITEM
python -m engine get chosen:Example.preferred
```

Acceptance repeats the audit and records the preferred name, exact reference and audit report together. The graph digest identifies the indexed walk at that decision. This leaves source files unchanged. A later rollover can make the choice historical. Review the new pin before reuse.

## Retention and read access

Shares remain under review indefinitely by default. On publication, `--ttl-hours N` sets a lifetime of 1–720 hours. Acceptance cancels expiry. An author can use `share withdraw ITEM --actor writer` for an unaccepted item. `share prune` removes expired or withdrawn payloads and declaration rows, retaining IDs, provenance and logs. It removes only recognized snapshot files. Check `inspect_manually` for unexpected contents. Back up drafts and papers separately. The database backup includes published material. After restore, `share link ITEM` can recreate a view.

Read-only MCP clients can use `stats(share="find", query="Example")`, `show`, `thread` and `audit` with the item ID as `query`, or `inbox` with the actor ID. Keep all writes in the local CLI. See `python -m engine guide share` and `python -m engine share --help`.
