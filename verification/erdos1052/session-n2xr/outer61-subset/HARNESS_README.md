# Outer61 subset exact-stock harness preparation

Session: `sess-20261211-2304-n2xr`. This package is LOCAL and INERT until the root session reviews and deliberately commits the dedicated manifest/workflow to the shared problem branch. No full Lean check or acceptance is claimed by preparation alone.

## Scope

The exact target is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2`. The candidate is `lemmas/E1052Outer61N2xr/Outer61Subset.lean`, 457496 bytes, SHA-256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978`, Git blob `89999144a3303ebbb0bb440a00663fa657407a03`. Its source repair inserts only the two spaces in `j<i` to produce `j < i`; the separate source audit records unchanged proof terms, all 2926 certificate rows, imports, exact theorem signature, options and attribution.

The canonical prerequisite is `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean`, Git blob `a85f570615805b4f734d39b1c2969d3d8f81d114`. The proof submits `OMA.solution` at exactly `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2`.

## Baseline and adaptation

The baseline is the immutable initial H3 workflow/driver at worker `01f61a3ec7760ca9c152e8256fcc4c68662c863b`, which produced accepted run `48907726964`. Exact baseline sources and connector readbacks are preserved in `harness-baseline/` and `harness-input-provenance.json`.

The new workflow is `.github/workflows/erdos1052-outer61-n2xr.yml`. Only target-specific path, name, job identifier, staging branch, artifact name and descriptive commit text change. Reversing the documented substitutions reproduces the accepted baseline workflow byte for byte. The driver `check.py` differs only in its manifest path; its root depth remains `parents[4]`. The driver and three embedded Python blocks parse, without executing workflow code. Patches and exact adaptation checks are recorded alongside this document.

The two trigger paths are the owned candidate manifest and dedicated workflow, limited to `swarm/problem-Erdos1052.erdos_1052`. The H3 and endpoint workflows are untouched. Permissions remain `contents: read`.

## Unchanged verification and evidence requirements

The workflow stages precisely one added proof from the pinned canonical base, verifies the prerequisite blob and original-source provenance, preserves source bytes, runs canonical lint, installs the exact official Lean 4.33.1 distribution with its published SHA-256 pin, and uses Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. It adds the existing 12 GiB swap allocation and uses the unchanged stock command `bash -x tools/check.sh <exact-proof-path> <verdict-path>`.

All source-size, checker timeout, statement guard, nonce, axiom, lint and verdict rules remain canonical. The outer job remains 160 minutes. Only the already reviewed canonical-import-fault fallback may prebuild the same imported module for at most 3600 seconds and retry unchanged stock checking; its original fault verdict is retained.

The driver captures complete command records and stdout/stderr, before/after trusted inputs, source, manifest, Lean/formal pins, verdict, receipt, tested commit/tree and proof blob. The always-run archive step hashes every result member and uploads all of them for 60 days. Any acceptance requires exit 0, official `accepted`/`proof` verdict, and exact target/file identity. Authentication after completion must bind those raw bytes, immutable worker inputs, exact guard/nonce/axioms and actual official verdict before marking PROVED.

This is an INITIAL verification workflow: its tested commit is a synthetic clean staging commit. An actual proof-only submission fork and a separate full unchanged-stock replay must be verified before upstream publication. No PR, merge or leaderboard credit is implied.
