# Restore the checkpoint

Read [HANDOFF.md](HANDOFF.md) first. This directory is an archival private research snapshot, not a canonical proof submission.

The exact current Pell ZIP is stored in four ordered binary parts under `archives/pell-parts/`. The remaining 22 recovered original files are inside `other-originals.zip` with their original names under `archives/`. From this directory:

```sh
sha256sum -c PELL_PARTS.sha256
cat archives/pell-parts/part-00.bin archives/pell-parts/part-01.bin archives/pell-parts/part-02.bin archives/pell-parts/part-03.bin > archives/Sun-Pell-prize-research-642b65f9-v2.zip
unzip -o other-originals.zip
sha256sum -c ARCHIVES.sha256
```

The four-part reconstruction produces the exact 4,835,655-byte original ZIP, SHA256 095f26ffe711ddc30291a4082184a998b8cbdd13725b11a85ee7b5e222f1f577. Each part was independently verified by comparing its remote Git blob SHA with the locally computed Git blob SHA. The remaining archive bundle likewise matches its original computed Git blob SHA. This packaging avoids a connection-body limit on the single large upload; no research data was discarded.

Extract each original into a separate new directory. `sources/` is a searchable mirror of principal source files and moderate-sized metadata/logs, not a replacement for exact originals. Large search inputs are retained in the archives. Do not rebuild from incomplete mirrors; follow each original archive's README and build commands. Historical row147 exclusion artifacts are superseded by the positive v3 witness. Review licenses and source attributions before public reuse. The v1 Pell archive is omitted as superseded by the v2 packet; its original Library ID is libfile_1eb2eb5fa86c8191a302ef540c3c2023. Unarchived live-worktree files and Lean installation are not included.
