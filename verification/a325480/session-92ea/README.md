# A325480 dictionary receipts: reconciled

All nine artifacts from [run 48230367674](https://github.com/tharunekam/math-work/actions/runs/48230367674) match their published SHA-256 digests and original inputs. **No mismatches were found.**

- **316** original `allAuthentic` declarations have matching strict compiler exit 0, independent `leanchecker` exit 0, and exact-name axiom reports.
- **313** declarations use only `propext` and `Quot.sound`; **3** use only `propext`.
- Including repeated cofactor dependencies and audit modules, **379 compiler records and 379 kernel records** were checked.
- All **641 frozen source modules** match their source manifests: 316 dictionary modules, 316 Result modules, and nine assemblies. The sources describe **108,805 nodes and 639 offsets**.

This is receipt reconciliation. No archived source was executed and no compiler was run. The hosted jobs prove dictionary authenticity; they do not prove the offset Result modules or the registered full H2 target.

## Exact provenance

Repository: `tharunekam/math-work`. Original worker sources retain W9061626 authorship; adaptive packaging and hosted replay are d20f94 work. Reconciliation session: `sess-20261210-0026-92ea`, ownership commit `f06aadd5d27bdac781b38e1233bf58d75a47bc3a`.

| Input | Commit | Path |
|---|---|---|
| Driver and request | `a1ac11d41237a73038f109fad76b8dbad9b60475` | `verification/oeis-a325480/dictionary-nine-d20f94/` |
| Workflow | same | `.github/workflows/a325480-nine-native-d20f94.yml` |
| Original archives and manifests | `3bed1dbadc6ec468e6c40bdaed322240e51f0047` | `research/oeis-a325480/adaptive-width36-d20f94/seeds/seed-N/adaptive-seed-N.{tar.gz,json}` |
| Six cofactor sources | `09832ac96c2a434832747c8c992aa26eee8cfcbe` | `research/math-fleet/workers/w9061626/experiments/cofactor-oracle/oracle-family-checkpoint.tar.gz` |

Hosted toolchain: Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Tool binary and core `Init` hashes agree across all jobs; they remain hosted evidence, not a locally reconstructed toolchain.

## Evidence

`aggregate.json` gives totals, provenance, limits, and retained-file hashes. `checks/seed-N.json` preserves every ZIP-member digest, exact declaration names, source/object/import hashes, artifact IDs, and job links. `raw/seed-N/` retains unchanged artifact summaries, all compiler/kernel logs and records, plus exact audit source and axiom reports. `provenance/` preserves original driver/request/workflow/pins and all nine hosted job logs. `inputs/` retains the original per-seed manifests.

The checks bound every compiler input and imported object to its manifest, required the exact strict compiler and independent replay commands, verified both exit statuses and raw-log hashes, and matched regenerated audit text and parsed axiom reports. Full ZIP checks read every member and verified the GitHub upload digest. Original archives were checked against Git blob, gzip, tar-stream, and every source-module hash.

The compact bundle omits only ten original source archives, whose immutable Git identities and SHA-256 values remain recorded. Those originals remain in the local working packet. Hosted ZIPs and compiled objects were deleted only after all checks passed to conserve disk; their complete member digests remain. GitHub lists artifact expiration as January 8, 2027.

## Recheck

`reconcile.py` only parses and hashes data. To recheck an unpacked compact packet, restore the omitted inputs from a math-work checkout containing the pinned commits:

```sh
a325480_packet=/absolute/path/to/dictionary-reconciled
for seed in 26 27 28 29 30 31 32 33 34; do
  git show "3bed1dbadc6ec468e6c40bdaed322240e51f0047:research/oeis-a325480/adaptive-width36-d20f94/seeds/seed-$seed/adaptive-seed-$seed.tar.gz" > "$a325480_packet/inputs/adaptive-seed-$seed.tar.gz"
done
git show "09832ac96c2a434832747c8c992aa26eee8cfcbe:research/math-fleet/workers/w9061626/experiments/cofactor-oracle/oracle-family-checkpoint.tar.gz" > "$a325480_packet/inputs/oracle-family-checkpoint.tar.gz"
python3 "$a325480_packet/reconcile.py" --aggregate
```

For a fresh complete ZIP comparison, download each artifact using the ID in its `checks/seed-N.json` to `archives/seed-N.zip`, then run `python3 reconcile.py N --delete-zip-after-check` from the packet directory. For example, seed 26 uses artifact `16317123109`. All exact original proof commands remain in `provenance/replay.py` and `provenance/workflow.yml`; rebuilding proofs is separate from this receipt audit.
