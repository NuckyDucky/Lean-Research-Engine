# Validation for 0.7.1

The 165 offline tests passed on Windows. New cases cover module-qualified and caller-relative lookup, compact supplier samples, the matrix without discovery, and explanations for unknown edges. A separate occurrence can suggest a follow-up without assigning evidence to the current edge. The disposable installer, eleven-tool MCP handshake and two-snapshot hardlink recovery checks also passed.

## Validation for 0.7.0

## Reproduce the small tests

Use Python 3.11 or newer with SQLite FTS5 and a local volume with hardlink support.

```sh
python -B -m unittest discover -s tests
python -B integration/smoke.py
python -B integration/recovery_smoke.py
```

All 161 offline tests passed on Windows in 10.35 seconds. The tests include concurrent claims, stale pins, hidden paths beyond the local walk, incomplete graphs, review history recovery, hardlink identity and checkout isolation. Run `python -B -m examples.target_demo` for a synthetic two-project review.

The disposable 0.7.0 install and reinstall test preserved existing client configuration and checked all eleven MCP schemas. Recovery verified two snapshots with one hardlink each, including a simulated restart. Recording the first revision took 0.53 seconds, the automatic update took 1.20 seconds and each restore took about 0.02 seconds. These are individual timings on a small fixture.

## Earlier 0.6.0 checks

The following results describe the earlier release. The full catalogue drill and the live Lean application were not repeated for 0.7.0.

All 70 tests passed in the release checkout on Windows. The disposable installer ran twice, retained an existing client entry and listed all 11 MCP schemas. A proof-free recovery drill indexed a second source revision, waited for the background worker, and verified both restored searches and hardlink identities. The test simulated a restart with settings intact. A routine search restarted the monitor without duplicating the snapshot.

The small drill took 0.61 s to record the first revision and 0.97 s to detect and save the second. It used a one-second interval with no minimum delay. The two recoveries each took about 0.02 s. Production defaults batch changes over longer periods.

The standalone Lean 4.37.0 worker also loaded `Nat.add_zero` and checked its application to `∀ n : Nat, n + 0 = n` with no remaining obligations. That batch took 8.98 s. A repeat using the same cached receipt took 0.06 s. This is a separate integration check. The offline suite does not start a compiler.

## Full catalogue drill

These are aggregate measurements from one active Windows workstation. No private database, path list, manifest, proof archive or log is included. The two snapshots used the same vault. The restore and automatic update overlapped, so these times reflect concurrent disk activity.

| Measurement | Result |
| --- | ---: |
| First completed snapshot | 316,184 paths |
| Distinct physical files | 45,911 |
| Additional hardlinked names | 270,273 |
| Logical bytes across all paths | 148.40 GiB |
| File bytes counted once per identity | 46.91 GiB |
| Vault after the first snapshot | 5.72 GiB |
| Successful backup retry | 727.41 s |
| Restore before readback | 568.93 s |
| Restore including readback and SQLite checks | 1,325.41 s |
| Additional catalogue audit | 292.42 s |
| Automatic second snapshot | 316,953 paths |
| Cached files reused | 45,909 |
| Vault growth | 496.86 MiB |
| Automatic backup duration | 447.91 s |
| Second snapshot block verification | 114.06 s |

The first attempt encountered a disappearing export staging file and published no snapshot. The retry excluded staging folders and reused 27,904 stored blocks. The retry time excludes that initial attempt. It is not a cold-start benchmark.

The full restore used a new directory. Every distinct file was reread and hashed, all aliases were checked against their group identity and link count, and both restored databases passed SQLite `quick_check`. A separate read-only audit checked 11,687 modules, 661,794 indexed declaration records, 71 graph bindings and five full-text searches. The snapshot contained 31 active compiled projects. Seven import groups still lacked a published graph when the snapshot was taken. They remain unavailable for a complete graph audit. A separate 50-query test of exact name lookup plus compact retrieval against five restored profiles returned the expected label and revision each time. Median latency in this release was 1.26 ms.

The automatic follow-up verified all referenced blocks. Only snapshot 1 underwent the full physical restore. The tests establish catalogue recovery. Proof validity, external build availability and mathematical independence require their own evidence.
