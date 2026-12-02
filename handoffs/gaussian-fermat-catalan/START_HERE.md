# Start here — Gaussian Fermat–Catalan cross-device checkpoint

This is the dedicated private handoff branch, not the upstream proof submission. The mathematical construction is verified; canonical acceptance and historical/prize recognition remain unresolved.

## On the next device

```sh
git clone --branch handoff/gaussian-fermat-catalan-20261202 --single-branch https://github.com/tharunekam/math-work.git
cd math-work/handoffs/gaussian-fermat-catalan
shasum -a 256 -c CHECKPOINT.sha256
```

On Linux, `sha256sum -c CHECKPOINT.sha256` is equivalent. This manifest covers all eight project files at source handoff commit `edb1928be44166102e168def956294b8c7516034` plus this entrypoint. It checks byte integrity, not a new Lean build or official checker verdict. If later commits change the files, regenerate the manifest to match those changes, preserving the old checkpoint in Git history.

Open [AGENT_PROMPT.md](AGENT_PROMPT.md) and paste it into the next agent. Read [HANDOFF.md](HANDOFF.md) completely and [STATUS.json](STATUS.json). The proof, original routing issue and sponsor receipt are already committed. The initial sponsor email was sent; do not send it again. See [evidence/SPONSOR-SUBMISSION.md](evidence/SPONSOR-SUBMISSION.md).

## Important archive boundary

The complete original fourteen-file archive is preserved at:
https://github.com/tharunekam/open-math-agents/tree/af37edf38d1993992f8352f564ee260939e8edfd/research/gaussian-fermat-catalan-identity

The full standard Mathlib certificate is present here byte-for-byte. The other originals have NOT all been physically mirrored into this private branch; previous source reads returned HTTP 429/timeouts. The historical scratch directory was unavailable in the latest handoff environment. The immutable public archive and [recover_archive.py](recover_archive.py) preserve the exact recovery path. On a device with ordinary authenticated Git access, run `python3 recover_archive.py`, review its manifest and commit the recovered original files here. Do not substitute invented files, claim full mirroring before recovery, or repeat the proved mathematics.

Preserve the latest branch head, coordinate with other agents, and do not mutate the original shared coordination or upstream state without following the fresh ownership procedure in HANDOFF.md. The remaining gates are real external acceptance and recognition, not a missing mathematical construction.
