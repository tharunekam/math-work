# Native registered Erdős 1052 parent 7

Lake reported `⚠ [8994/8995] Built OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R2 (1786s)`. The source Git blob is `f1f9d270ba5f7a7d15e8fe51455875adc8038046`. The receipt records the actual source and artifact Lake content hashes, SHA-256 for all seven portable outputs, the original nonsynthetic trace, and the parent-chain run provenance.

Use the pinned Linux toolchain, project and package revisions in this manifest. Restore all earlier ancestors through parent 6. Its immediate predecessor is `OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1`, compressed archive SHA-256 `13c17a07d4b29313b28cd54c8d007471d8785b5a63e1b577568e1a40f365d1da`. The sixth-parent packet was published in the E1052 swarm branch at commit `e837b4081ffaf2ad9af23f7e8ee15796847db82b`. With the matching native release first on PATH, run the included copy of the original registered restorer.

```bash
python3 restore.py /absolute/path/to/pinned/formal /absolute/path/to/upstream-checkout
```

The restorer verifies the canonical source, project revisions, archive and member hashes, installs the seven original outputs and calls Lake with `--no-build`. `byte-roundtrip.json` reports independent comparisons with the build machine's original bytes, including a separate extraction to a temporary directory with the registered restorer. This packet covers the parent module. The registered leaf has its own stock-check requirement.
