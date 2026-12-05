# W126 ordered RUP proof

This source targets the H1 child of reduction PR 168678. W93 supplied the geometric bridge and its ordinary reverse unit propagation proof. W126's independently produced seed-13 trace contains 5,903 learned clauses and 115,042 ordered antecedents. The source stores 2,057 derived clauses using one level of signed parent reconstruction.

The selected 6,189 geometric rule numbers are packed into groups of 20 monotone offsets. Six finite geometric tables use fixed-width natural-number fields. The change preserves every geometric clause, learned literal set, antecedent order, and physical atom. The C checker accepted the byte-identical LRAT SHA-256 `e5b77036338e6ad6da0b6a22d9209cdf898d232fe8abe8703c1b0e284154cd19`.

Run from `research/math-fleet/workers/w126/erdos107-h1` with an independently built `lrat-check` on PATH.

```bash
out=$(mktemp -d)
gzip -dc w93-ordered/inputs/elim-13.lean.gz > "$out/elim-13.lean"
base64 -d cert/elim-13.lrat.gz.b64 > "$out/elim-13.lrat.gz"
python geometric_cnf.py > "$out/H1.cnf"
python resolution/reproduce/build_w93.py "$out/elim-13.lean" "$out/H1.cnf" "$out/elim-13.lrat.gz" "$out/previous.lean"
python resolution/reproduce/build_fast_base.py "$out/previous.lean" "$out/fast.lean"
cmp "$out/fast.lean" w93-ordered/proofs/*.lean
python resolution/reproduce/verify_base.py "$out/fast.lean" "$out/H1.cnf" "$out/elim-13.lrat.gz" "$(command -v lrat-check)" "$out/previous.lean"
```

The new 522,835-byte source has SHA-256 `355b8f254fc89e0a484efab81469e693b77cfd228a208b34101b0009e409266a`. Its predecessor is preserved at commit `44cd15d479b8c20c849254c7737cae9fb7195cb6`. Its source, receipts and original rebuild instructions are recoverable at that commit. The upstream checker accepted this exact source with exit 0 on Lean 4.33.1. Its complete type and axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. The proof passed independent LRAT replay and exact-source regeneration. [Official run](https://github.com/tharunekam/math-work/actions/runs/47508821671/job/145639155694)

The one-file submission has tree `663987552da0574bc4155fb3219e0cbd19d27cf5` and canonical parent `6c26315ddd4f7e13e9a937d7b649095133583290`. The live publication intake contains this proof. [Clean fork](https://github.com/tharunekam/open-math-agents/commit/08237e5f4c9aa370f8754c4ba883be11b562683c) · [Intake](https://github.com/tharunekam/math-work/pull/299) · [Clean-fork recheck](https://github.com/tharunekam/math-work/actions/runs/47516477222)
