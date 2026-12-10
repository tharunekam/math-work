# Native verification of assigned-horizon concentration

The corrected module compiled with Lean 4.33.1 and warnings treated as errors. The separate named audit and stock kernel replay each exited successfully. All five public theorem reports use exactly `propext`, `Classical.choice`, and `Quot.sound`. This finite estimate assumes an endpoint mean bound. The registered H2 theorem remains open.

## Source and dependencies

The compiled source matches commit `b4a626edea3a9dde889f1ffa931a3d7462a4e47a` byte for byte. Its Git blob is `b52868d64da192d31393c219de6fb6fef1645bd4` and its SHA-256 is `9192f865f6e160b453c67914f327d889b79deb0667a5d68c316ee6628a2404cb`. The snapshot in `source.lean.txt` preserves the exact bytes. The module imports only `lemmas.AssignedHorizonMassCCA8`. The five original dependency sources at the candidate commit were compared against the prior compiled inputs. Every source matched. The existing object files and their additional compiler files were copied into the isolated stage and checked by hash. No prior module was recompiled or changed.

The stock compiler, package revisions, and the earlier dependency evidence are identified in `summary.json`. The earlier finite mass evidence is retained separately under the sibling `native/` directory.

## Original diagnostics and final run

The first staging probe stopped before elaboration because the new `lemmas/` directory shadowed the earlier object directory. Its raw output is retained in `attempts/initial-staging/`. After staging verified copies of the dependencies, the initial source compile identified an unknown rewrite lemma at line 44. The author replaced `smul_eq_mul` with `Nat.nsmul_eq_mul`. This was the only source change. The original draft and its actual diagnostic are preserved in `attempts/initial-source/`.

The final compile, audit and target-module replay are recorded in `compilation/`, `audit/`, and `kernel-replay/` with their command arguments, working directories, exit codes and exact stdout and stderr. The first three axiom arrays each occupy one line and the last two wrap across lines. The decoder joined whitespace after each line-ending comma for parsing and verified the exact declaration order and allowed axiom names. The original transcript is unchanged. The replay used the imported environment and checked only declarations in the new module.
