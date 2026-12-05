# Rebuild the W140 exact-parent proof for Erdős 107

This certificate covers the registered child `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1`. Its definition is in the reduction by @paulogeyer at canonical commit `277aaaba40beec606c278c82e0e07cebeccdcc6b`, parent blob `fed3527ea7c3182327813dc1d80cbc78b6fcfbeb`. The proof uses the W93 geometric bridge and W134's corrected resolution calculus with a separately generated W140 LRAT trace.

From this directory in the worker checkout, set `W93` to the W93 worker directory at `76b66dfd258c8629c4673b3772450c8239c3bfbd` in `tharunekam/math-work`. Set `OMA` to the canonical checkout above, and `LRAT_CHECK` to the drat-trim C checker. The recorded checker binary has SHA-256 `2e9386f0635b7cbf16d5395ffa2fcb10ff13a6d22305378274da3b78e733f849`. Standard Python 3 is sufficient.

```bash
target=Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1
python rebuild.py --w93 "$W93" --parent "$OMA/reductions/${target%.*}.lean" \
  --lrat-check "$LRAT_CHECK" --output "$target.lean" --audit direct.json
```

The command regenerates all 35,751 physical clauses, checks the W134 calculus (Git blob `4ff0f8a2a4da9ae2bd5f886673f29c93c231a3a6`), and emits the 476,398-byte source with SHA-256 `e322753ddd468a7b8349e6031722a9769a06b7c26276e3758bee8d771c3c8116`. The comment credits all three workers. The earlier 476,367-byte working source has SHA-256 `81295dbe3a78f8a551e849fd1aaf1a03e3d633a2a325b054768a42aa014f99e0` and differs only in this attribution.

The verifier independently parses the actual emitted Lean constants, reconstructs the 5,438 geometric input clauses and all 8,339 learned clauses, and checks 184,774 binary resolutions. It emits a positive LRAT with 193,113 antecedent references and tests a satisfiable implication cycle as a negative control. Its reconstructed trace has SHA-256 `6c953ce4c34250355c5fa08722d06d1776c536517cb2d26632557e9709b26d19`. The canonical checker is a separate verification step.

```bash
cp "$target.lean" "$OMA/proofs/$target.lean"
(cd "$OMA" && python3 -I tools/lint.py "proofs/$target.lean" data/catalog.json && bash tools/check.sh "proofs/$target.lean" verdict.json)
```
