# W35 bounded ECM batch 2

This is a read-only factor-discovery packet for the four remaining cofactor
inputs q7321-L, q7321-M, q9497-L and q9497-M. The first hosted packet remains
unchanged in `hosted-draft/factor_run.py`, `factor_manifest.json`, `factor_ecm.yml`
and `factor_inputs/`; its three principal hashes are recorded in
`first_run_packet.json` and in this manifest's `previous_packet` field.

## Repository mapping

| Local file | Destination on research/math-fleet/w35 |
| --- | --- |
| `hosted-draft/factor_v2/workflow.yml` | `.github/workflows/math-fleet-w35-factor-v2.yml` |
| `hosted-draft/factor_v2/manifest.json` | `research/math-fleet/workers/w35/factoring-v2/manifest.json` |
| `hosted-draft/factor_v2/run.py` | `research/math-fleet/workers/w35/factoring-v2/run.py` |
| `hosted-draft/factor_v2/inputs/*.txt` | `research/math-fleet/workers/w35/factoring-v2/inputs/*.txt` |
| `hosted-draft/factor_v2/first_run_packet.json` | `research/math-fleet/workers/w35/factoring-v2/first_run_packet.json` |

The separate v2 workflow and directory preserve the exact first-run packet while
its final jobs finish. Both workflows are restricted to the w35 branch of
`tharunekam/math-work` and have `contents: read`. The new workflow triggers only
when its workflow, manifest or runner changes. It has four matrix jobs, at most
four running together, and a 60-minute timeout per job.

## Search bounds

| Setting | Value |
| --- | --- |
| B1 | 1,000,000 |
| B2 | 100,000,000 |
| Sigma range | 2,000,000 through 2,000,015 per cofactor |
| Maximum curves per cofactor | 16 |
| Maximum time per curve | 300 seconds, reduced if the total budget is nearly exhausted |
| Runner budget, including source build | 3,000 seconds, reserving time to write receipts |
| Stage-2 memory cap | 128 MB |
| Stop condition | First independently verified proper factor, or exhausted bounds |

The sigma block is disjoint from the first hosted batch (1,000,000–1,000,015)
and the recorded local ranges. Some jobs may finish fewer than 16 curves because
a factor was found or the total time budget was reached. Such receipts explicitly
list planned, attempted and completed counts; attempted, completed, unattempted
and remaining sigmas; and whether every planned curve completed.

## Immediate factor delivery and retained work

After GMP-ECM reports a divisor, Python independently verifies that it is greater
than 1, divides the exact input, and satisfies `pow(2, 2*q, d) == d-1`. The receipt
also records its residues modulo 3 and 5. A proper factor immediately ends the
curve loop, writes all receipts and proceeds to artifact upload. A whole-input
GCD is recorded distinctly and does not trigger that stop condition. No primality
claim is made.

Every curve uses `-save` and `-chkpnt` to retain its completed stage-1 residue or
partial checkpoint. Existing files are checksummed. Nonempty files are classified
as carrying the original input or an independently verified divisor/cofactor of
that input; GMP-ECM can save the remaining cofactor after a successful discovery.
Reported factors are independently verified before saved files are inspected.
Empty, missing, truncated or unrelated residue records are retained and labeled
explicitly, so they cannot hide an already verified factor.
No optional stage-2 extension is added to this batch. The saved data can support
a later bounded extension without repeating stage 1.

`VERIFIED_FACTORS_FOUND` reports an independently checked factor and exits
successfully. `BOUNDED_SEARCH_COMPLETE_NO_FACTOR` requires every planned curve
to complete. `BUDGET_LIMIT_REACHED` is an explicitly partial search with no
negative mathematical implication. A final curve shortened by the overall budget
is labeled `BUDGET_TIMEOUT` if interrupted and remains in the uncompleted sigma
list. Runtime errors or full per-curve timeouts produce an incomplete-search
failure receipt. Any factor found remains recorded
even if earlier curves were incomplete. The formal-theorem flag always remains
false.

## Preserved provenance and checks

The official GMP-ECM 7.0.4 source URL and SHA256 are unchanged:

```text
https://members.loria.fr/pzimmermann/records/ecm/ecm-7.0.4.tar.gz
0cf7b3eee8462cc6f98b418b47630e1eb6b3f4f8c3fc1fb005b08e2a1811ba43
```

Each job downloads and verifies that archive, builds with the original flags,
records exact build commands, configuration and executable hash, and runs the
same q7841/470461 positive control. It independently verifies the exact
Aurifeuillean input formula, the removed known factors and all input hashes.
Action revisions and disabled persisted checkout credentials are unchanged.
Raw input, manifest, runner, commands, logs, source/binary hashes, per-curve
residues/checkpoints and verified factors are always checksummed and uploaded.

Preparation validation command:

```sh
python3 hosted-draft/factor_v2/run.py --validate-all \
  --manifest hosted-draft/factor_v2/manifest.json
```

All four exact input identities and hashes passed. Python syntax checks passed,
and the retained-residue parser successfully read actual saved q7321 ECM residues
and checkpoints. This is preparation evidence; the new batch has not yet run.
