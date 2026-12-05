# Reproduce the W140 certificate

The production run used Python 3, CaDiCaL 2.1.2 at commit `3ff42f04384489916f017acd6d5e7cbfa7257be7`, and the C verifier `lrat-check` (binary SHA-256 `2e9386f0635b7cbf16d5395ffa2fcb10ff13a6d22305378274da3b78e733f849`). The source builder checks every input literal, every positive RUP inference and the final empty clause before writing the gzip file. The two verification workflows compile with the pinned upstream checker and its Lean toolchain.

Set `W93` to `research/math-fleet/workers/w93` in a checkout of `tharunekam/math-work` at `76b66dfd258c8629c4673b3772450c8239c3bfbd`. Set `OMA` to a checkout of `lefttosolve2/open-math-agents` at `277aaaba40beec606c278c82e0e07cebeccdcc6b`. Run these commands from this certificate directory. The renderer checks SHA-256 digests of the W93 template, numeric verifier, dependency trimmer, and official parent before rendering.

```bash
target=Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1
parent=${target%.*}
python build_h1.py reproduced.lrat.gz --seed 13 \
  --options=--plain,--stabilizeonly,--no-chrono,--elim \
  --cadical "$(command -v cadical)" --lrat-check "$(command -v lrat-check)" \
  --replay "$W93/cert/replay.py"
python render_w140.py seed13.lrat.gz direct.lean --w93 "$W93" \
  --parent "$OMA/reductions/$parent.lean"
python strip_hints.py "$W93" seed13.lrat.gz direct.lean candidate.lean --geometry .
python recover.py "$W93" seed13.lrat.gz --geometry .
cmp candidate.lean "../proofs/$target.lean"
```

The archived seed 13 trace has uncompressed SHA-256 `40a73c12b2810015ce5662f74ae5eac5f59c4a562e7c219d2c676becbd667987`. It uses 7,615 original clauses and 8,172 derived clauses. The fully explicit intermediate Lean source has SHA-256 `56a41dafc4b59f3458c1afb73d3f33175795c13b8e8a0fc92cc3f36d831751c3`. The 408,751-byte proof computes its propagation hints and has SHA-256 `25ed310c89988bd86a8d1bd237463965c996c1b82e7b1261e1f37b24654190a0`. The Lean proof retains the W93 replay check for every computed hint chain.
