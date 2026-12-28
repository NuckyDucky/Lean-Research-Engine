# Catalogue backup and recovery

Use a trusted private directory outside the project and outside the catalogue. The vault stores source text, paths, receipts and compiled artifacts. Its contents are compressed and **unencrypted**. Keep the whole vault private. For protection against device loss, keep a verified second copy on a different device. The utility sends nothing over the network.

Backups include the name ledger, published module bytes, feedback and task assignment log stored in SQLite. The working `collaboration` directory is excluded. Back up unpublished drafts, paper files, checkouts and original proof projects separately. After restore, use `share link ITEM` to recreate a published source view.

## First backup

Run from the checkout. The default catalogue is `.data` with `research.db` at its root. Use `--data DIRECTORY` before the action to select another catalogue.

```sh
python -B -m engine catalogue --vault ../private-vault backup
python -B -m engine catalogue --vault ../private-vault list
python -B -m engine catalogue --vault ../private-vault verify
```

Pass `--include PATH` after `backup` or `enable`, once for each additional evidence file. Use `catalogue --vault ../private-vault info --snapshot 1` to see the counts and byte sizes before restoring. Add `--evidence` only in a private terminal to see the numbered original paths. Each snapshot is complete in itself when read from the vault. Every invocation uses the evidence list given to that invocation.

## Automatic updates

```sh
python -B -m engine catalogue --vault ../private-vault enable
python -B -m engine catalogue status
python -B -m engine catalogue disable
```

Enabling persists settings under `backup-control` in the catalogue and starts a local worker. It checks for changes to indexed revisions, publication records and configuration every 60 seconds. After a successful snapshot, it batches changes for at least 900 seconds before the next one. A revision arriving mid-copy remains pending. The worker skips unchanged generations. Change the timing with `enable --interval 60 --minimum 900`. A worker that encounters an error records it under `last_poll` and retries. Inspect `status` for `running`, `state`, and `last_completed` in Unix seconds. The first large backup can take minutes.

A routine connection to this trusted `research.db` wakes the enabled worker again after a reboot. No login task or operating-system service is installed. You can supervise it with `catalogue watch` or run `catalogue run-once` if enabled and no worker owns the lock. Disabling allows a backup already in progress to finish. For a manual checkpoint use `backup` and any desired `--include` options. A second writer for the same vault is refused.

The trigger follows **committed catalogue updates**. Index new sources or extract declarations first. An unindexed edit, a standalone file change elsewhere on disk, or an unregistered build does not guarantee a trigger. Use one vault per catalogue.

## Recover a particular generation

Choose a **new** directory on a volume supporting hardlinks. Keep it away from monitored source roots. Omit `--snapshot` for the latest completed backup.

```sh
python -B -m engine catalogue --vault ../private-vault verify --snapshot 1
python -B -m engine catalogue --vault ../private-vault restore ../recovered --snapshot 1
python -B -m engine --db ../recovered/research.db stats
```

Restoration decompresses and verifies blocks, creates each distinct file in a sibling staging directory and links only its recorded aliases. It reopens the files, rechecks each block and every link identity and count, and runs SQLite `quick_check` on each root database. It moves the checked tree into place only on success. Existing destinations are refused. Byte-identical independent files stay independent. A hardlink outside the backed-up tree remains outside recovery. Recreate external working views only against verified compatible artifacts. Never write through a proof hardlink.

For a reinstall, use a clean checkout without a `.data` directory. Restore directly to `.data` before initializing the catalogue, then run `python -B integration/install.py --apply`. Review restored paths and trusted libraries before re-enabling updates. Extra evidence lands under `external-evidence` with numbered filenames. Relocate those files manually to a reviewed location if a separate workflow expects them. Configuration files may refer to the original machine. The restore never follows archived absolute paths to write external files.

## Storage and trust

- Root `*.db` SQLite databases use the online backup API to include committed WAL transactions. Treat all other files as stable artifacts. A nonempty WAL or journal detected for a nested database or separate evidence database aborts the backup. Checkpoint it first. The catalogue keeps immutable artifact generations. Temporary export, build and test directories, process controls, locks and SQLite journals are excluded. The snapshot does not start any monitors after restoration.
- Files are grouped by filesystem identity. SHA-256 addresses blocks of up to 2 MiB, compressed when smaller. Each published manifest has its own SHA-256 checksum. Interrupted attempts may leave reusable blocks. They do not create a completed snapshot. Regular incremental backups reuse metadata for unchanged files. Use `backup --full` to rehash every input and repair damaged blocks for which trusted originals still exist.
- `verify` checks every referenced block for the selected snapshot. Run it regularly and after transferring a vault. Checksums detect damage. Only use trusted backups. Do not use databases or code from unknown parties.
- To move a vault, disable the worker, wait for it to finish and close writers. Copy `catalogue.sqlite3`, then verify at the new location. Keep enough free space for the largest online database snapshots plus new blocks. Recovery needs space for the distinct file bytes. There is no automatic pruning. Monitor free space, especially during active research.
- Keep the original Lean projects, Git histories, toolchains, package libraries and independent proof evidence under their own backup plans. This is a catalogue recovery tool. It does not replay a proof or certify that referenced external artifacts are still installed.

Run `python -B integration/recovery_smoke.py` for a disposable two-revision drill. It starts a worker, changes the index, checks for duplicate snapshots, restores both revisions and queries each restored database.
