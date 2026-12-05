# Reproduce the W140 eight-row certificate

The W140 certificate directory supplies `geometric_cnf.py`, `render_w140.py` and `seed13.lrat.gz`. This directory contains the Python 3 standard-library generator, its Lean decoder template and an independent replay program.

Use W93 from `tharunekam/math-work` at `76b66dfd258c8629c4673b3772450c8239c3bfbd` and `lefttosolve2/open-math-agents` at `277aaaba40beec606c278c82e0e07cebeccdcc6b`. Set `W93` to `research/math-fleet/workers/w93` in the first checkout, `OMA` to the second checkout, `CERT` to the W140 certificate directory and `REPLAY` to this directory. The upstream parent reduction is Git blob `fed3527ea7c3182327813dc1d80cbc78b6fcfbeb`. The original geometric rules are from W40 and the kernel-checked RUP replay and semantic bridge are from W93. W140 supplies the new seven-sign instance and independently certified trace.

Run the commands in a fresh working directory with a compiled `lrat-check` on PATH. The first two commands reconstruct the original clauses and explicit positive-RUP proof. The encoder preserves the registered theorem type and the W93 soundness proofs.

```bash
parent=Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1
python3 "$CERT/geometric_cnf.py" > source.cnf
python3 "$CERT/render_w140.py" "$CERT/seed13.lrat.gz" direct.lean \
  --w93 "$W93" --parent "$OMA/reductions/$parent.lean"
python3 "$REPLAY/build.py" direct.lean source.cnf "$CERT/seed13.lrat.gz" pooled.lean
python3 "$REPLAY/verify.py" pooled.lean source.cnf "$CERT/seed13.lrat.gz" \
  "$(command -v lrat-check)" > replay.json
```

The generator requires the pinned SHA-256 digests of all three inputs and the 521,486-byte output, `b3b073796322ef00f9318a100e95cfe28209018cee61a3c1894e25813b377dc7`. The audit decodes the emitted numeric arrays, reconstructs all 35,751 original geometric clauses, checks all 7,615 selected inputs and all 8,172 learned clauses, and emits its reconstructed LRAT to the C checker. This uses 334,854 antecedents. The recovered LRAT SHA-256 is `6ddcc2b82dd092cd7f38f3bc0bc8a562d714b178eaac771f078147dd15aad42b`. The production C verifier binary SHA-256 was `2e9386f0635b7cbf16d5395ffa2fcb10ff13a6d22305378274da3b78e733f849`.

The official Lean check requires the pinned Formal Conjectures checkout and cached Mathlib dependencies described in the upstream checker. In a clean checkout of the pinned OMA revision, use the upstream proof path and checker.

```bash
target="$parent.H1"
cp pooled.lean "$OMA/proofs/$target.lean"
(cd "$OMA" && bash tools/check.sh "proofs/$target.lean" "$PWD/verdict.json")
```
