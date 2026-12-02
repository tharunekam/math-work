# MO264127 H1 — private research handoff

**Start here on another device:** copy [PROMPT.md](PROMPT.md) into the successor agent. Read the detailed [HANDOFF.md](HANDOFF.md) and [AGENTS.md](AGENTS.md). This branch is only the H1 acceptance lane; main and other research branches are unrelated.

Canonical H1 acceptance is established for contributor **i-kacba**, [upstream PR #110919](https://github.com/lefttosolve2/open-math-agents/pull/110919). The full original graph problem and H2 are not solved by this step. Documentary upstream checker/byte/registry reconciliation is not yet complete.

- [STATUS.json](STATUS.json): historical status at initial archive; later receipts supersede where verified.
- [MANIFEST.json](MANIFEST.json): hashes of original retained archive files.
- [RECOVERY_INVENTORY.json](RECOVERY_INVENTORY.json): exact immutable fork packet filenames, source blob hashes, sizes, copy status and remaining evidence.
- [h1/H1-read-only-reconciliation-kit.zip](h1/H1-read-only-reconciliation-kit.zip): original tested collector, tests, receipt files and hash manifest.
- [h1/evidence/](h1/evidence/): separate original evidence receipts.
- [h1/LOCAL_REPLAY.txt](h1/LOCAL_REPLAY.txt): local offline replay record.

Use the latest branch head. Verify retained hashes, read the runbook and current protocol, and append new evidence without changing original bytes. The agent should not ask the user to transfer files that are available in GitHub. No duplicates, no stale leases, no new schedules.
