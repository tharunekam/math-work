# Current successor checkpoint

**Switching devices? [COPY_PASTE_PROMPT.md](COPY_PASTE_PROMPT.md) contains the complete copy/paste prompt and fresh-device bootstrap.** All recovered source material, the full execution handoff, and the explicit missing-artifact inventory are in this branch. Clone `handoff/shallit-suranyi-20261202` rather than an older branch.

**Start with [HANDOFF_EXECUTION.md](HANDOFF_EXECUTION.md).** This isolated handoff branch preserves every file from the earlier private archive, adds fresh recovery reconciliation and a tested exact critical-border oracle. The full original later source trees remain unrecovered. All earlier documentation below is retained for provenance; use the new branch name in HANDOFF_EXECUTION.md for cloning.

# Math Work — Shallit and Suranyi research handoff

**Latest successor entrypoint: [NEXT_AGENT_PROMPT.md](NEXT_AGENT_PROMPT.md).** This is the complete copy/paste execution handoff. Read [FRONTIER_CHECKPOINT.md](FRONTIER_CHECKPOINT.md) for the detailed current research frontier and [COMPLETION_CHECKLIST.md](COMPLETION_CHECKLIST.md) / [COMPLETION_LEDGER.json](COMPLETION_LEDGER.json) for all 31 evidence gates. The new [original-tree exporter](tools/export_original_checkpoint.py) lets an agent with the original Git objects recover both immutable research trees and validate their contents; it was fixture-tested, not run against the unavailable originals. The existing 73-file recovery bundle remains unchanged. No new proof acceptance or prize award is claimed.

This is the private, durable research branch `research/shallit-suranyi` in `tharunekam/math-work`. It preserves the complete 73-file recovered checkpoint and makes the next-agent instructions and selected exact source files directly browsable. **This is an archival checkpoint, not a canonical mathematical submission, claim transfer, proof acceptance, or prize award.**

## Start here

1. Read [AGENTS.md](AGENTS.md), [HANDOFF.md](HANDOFF.md), [STATUS.json](STATUS.json), and [MISSING_ARTIFACTS.md](MISSING_ARTIFACTS.md). The original handoff was written before this private repository existed; **the destination in AGENTS.md supersedes its older proposed repository name.** Its mathematical details, historical receipts, ownership cautions and source hashes remain preserved.
2. Restore the complete [recovery bundle](recovery/open-math-handoff.bundle) directly from this Git clone. No human download is needed.
3. Recover the original full research workspace or explicitly coordinate an exclusive handoff. Keep Suranyi publication and Shallit's cash-prize mathematics moving in parallel without interfering with existing owners.

## Exact restore commands

From a persistent authenticated Git workspace:

```bash
git clone --single-branch --branch research/shallit-suranyi https://github.com/tharunekam/math-work.git
cd math-work
printf '%s  %s\n' '0f0bf19f52d331b9b51f6f986af98d0e2c6edd5f0721fbc796043e3076f96c15' recovery/open-math-handoff.bundle | sha256sum -c -
git bundle verify recovery/open-math-handoff.bundle
git clone --branch main "$(pwd)/recovery/open-math-handoff.bundle" ../math-work-recovered
cd ../math-work-recovered
test "$(git rev-parse HEAD)" = d61cdc92cb8591a052549f93dd85cf6d58b40f26
git fsck --full
sha256sum -c SHA256SUMS
```

The archived bundle contains all 73 files from the local recovery commit, including the 72-entry source manifest, two original Shallit archives, expanded earlier proof/review/receipt sources, exact supplementary Suranyi scripts, and the recovery exporter. The root handoff and selected source files in this branch duplicate exact verified blobs for convenience.

**Important limitation:** the bundle is the complete *recovered* package, not the original full research workspace. The original 19-file Suranyi formal proof packet and the later 1,208-file Shallit checkpoint are not available here. Their expected immutable hashes and locations are documented in the missing-artifact ledger. Do not claim they have been recovered, recompiled or accepted.

## Research priorities

| Lane | Mathematical status | Formal status | Canonical/prize status |
| --- | --- | --- | --- |
| Masoumi matrix Suranyi conjecture | Complete counterexample | Prior full Lean and local checker passed; original sources to recover | Canonical routing, CI, submission and merge unconfirmed; no verified prize |
| Shallit integer Hankel determinants | Open | Prior auxiliary Lean results only | Canonical completion pending; published GBP 50 offer, not awarded |

See [research/suranyi/COUNTEREXAMPLE.md](research/suranyi/COUNTEREXAMPLE.md) for the exact human disproof and [PRIZE_AND_ACCEPTANCE.md](PRIZE_AND_ACCEPTANCE.md) for the submission and prize gates. Always refresh external rules and ownership with the authorized coordinator before shared publication.

Continue durable branch checkpoints for each new mathematical result, receipt and authorized publication milestone. Never make a private archive merge stand in for official acceptance.

## Executable continuation and latest audit

Start with [EXECUTE_NEXT.md](EXECUTE_NEXT.md). Run `python3 tools/verify_recovery.py --restore ../math-work-recovered` in an authenticated clone to verify and restore the exact archive; run `python3 research/suranyi/verify_archived_witness.py` for the known full exact arithmetic disproof. Both tools were tested locally, with actual receipts in [audit/](audit/). [Source and routing audit](audit/source-and-routing-20261202.md) records the current public rules and prize limitations. A remote archive readback verified the actual bundle bytes against the recorded SHA-256. No new Lean, canonical or prize receipt is claimed.
