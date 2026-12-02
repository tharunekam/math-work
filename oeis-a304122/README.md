# A304122 odd-branch continuation — start here

This is a runnable research handoff, not a completed prize solution. The dedicated private branch contains the latest consolidated implementations, regression tests, calibration data, historical source reviews, and execution instructions.

**Read [HANDOFF.md](HANDOFF.md) first.** Then inspect [CHECKLIST.md](CHECKLIST.md), [STATUS.json](STATUS.json), [BOUNDED.md](BOUNDED.md), [NEAR_COVER.md](NEAR_COVER.md), and [ARCHIVE_INDEX.md](ARCHIVE_INDEX.md). Historical coordination reviews describe old snapshots, not current authorization.

## Clone and reproduce

From an authenticated environment with Python 3.10+:

```sh
git clone --branch research/oeis-a304122-odd --single-branch https://github.com/tharunekam/math-work.git
cd math-work/oeis-a304122
(cd solver && python -m unittest discover -v)
(cd guard && python -m unittest discover -v)
python calibration/verify_published.py --output /tmp/a304122-calibration.json
python calibration/audit_table.py
(cd solver && python segmented_cover.py search synthetic-finite-config.json 197 197 --output /tmp/a304122-synthetic.json)
(cd solver && python segmented_cover.py verify /tmp/a304122-synthetic.json)
(cd guard && python independent_guard.py /tmp/a304122-synthetic.json --form 2 3 1 0 0 --low 197 --high 197 --modulus 2 --residue 1)
```

The synthetic case is not a counterexample to Sun's conjecture. The trusted odd-branch form is (2,5,2,1,0), with odd n > 8. The independent guard must reject a synthetic packet supplied under that form.

Transfer reruns: 37 solver tests and 14 guard tests passed. Published calibration counts are 1, 2 and 24; all 90 published small-table entries were reproduced. See evidence/TRANSFER_RERUN.md.

## Continue the actual research

1. Read the current coordinator state and scope file, independently check for a competing proof, and acquire and confirm the required worker/target ownership and external desk claim. Coordinate with the existing hourly task; do not create a second claimant. Follow the precise rules and source endpoints in HANDOFF.md.
2. Run an actual odd-target search once ownership is confirmed. Start with bounded segmented and CRT windows above the reported 20-billion verification boundary; profile the modular exclusions and use the near-cover approach. Independently validate candidate certificates against the actual target, not just the packet's embedded configuration. A finite-family negative is not a proof of the conjecture.
3. If a candidate is found, independently validate every exponent pair, then construct and compile the exact canonical Lean statement or disproof, without sorry or any unsound shortcut. Run the canonical checks, arrange independent review, submit through the authorized route, and verify acceptance. Prize eligibility, claim, and receipt remain distinct gates.

All prior gate evidence and uncompleted gates are documented. There is no target-specific new candidate, verified Lean proof, submission, acceptance, or prize at this checkpoint. Do not change STATUS.json to imply otherwise until evidence exists.

## Transfer scope

Latest operational source files and data are available directly as text. All seven original ZIP bundles, including earlier versions, manifests, raw timing logs, and historical coordination records, are also committed byte-for-byte in [archives/](archives/). Run `python archives/verify_archives.py` to verify their archive digests, ZIP integrity and embedded manifests. The archival copies are not active coordination state. No stale lease proposal should be applied. Keep working notes, new search manifests and certificates, and reproducible logs on this branch. Never force-push shared refs.

## Moving to a new device

Copy the exact instructions from [AGENT_PROMPT.md](AGENT_PROMPT.md) into the new agent. Everything needed for the operational continuation is committed in this branch; no prior chat, local ZIP download or local workspace is required. Original superseded archive bundles and unexecuted historical coordination proposals are preserved in archives/ for historical evidence only, not live inputs. The fresh agent must fetch current ownership and runtime information independently.
