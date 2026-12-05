Proves the registered step `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H3` in one Lean file.

For a coloring of triples of 16 ordered points, the seven fixed orientations and the packet condition give a finite system of clause constraints. A failure of both required joined chains would satisfy those constraints. The proof checks the geometric rules in Lean, then checks a reverse-unit-propagation refutation with 5,256 input clauses, 3,779 learned clauses and 99,810 hint references. The final theorem applies this contradiction to obtain `joined 4 4 ∨ joined 5 3`.

The submission builds on the registered reduction by @paulogeyer and the geometric-rule and certificate-checking code credited in the source and replay history. The root Erdős–Szekeres conjecture is a separate statement.

- Target file `proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H3.lean`
- Registered type `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H4_R1.H3`
- Upstream base `3b80c66f41da36eb05ef8ca7f164926edea08519`
- Source Git object `13fb1f27017fdb0483d4ddc011bd0aaa0f560641`
- Source SHA-256 `055b946d7683df21f39727fd8981c734e7470727df44a8aea4b8cd078373579e`
- [Stock checker and full run output](https://github.com/tharunekam/math-work/actions/runs/47519149784)
- [Independent clean-tree stock checker](https://github.com/tharunekam/math-work/actions/runs/47520018719)

Both stock runs accepted the exact registered type with exit status 0. Lean 4.33.1 audited `OMA.solution` with `propext`, `Classical.choice`, and `Quot.sound`. Both registered linters returned 0. The clean run checked the single added proof on tree `5a169af40fc6e0152703e866aa70d4214f3000c4`.

```sh
bash /repo/tools/check.sh proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H3.lean /out/verdict.json
```

[Source checker receipt](https://github.com/tharunekam/math-work/actions/runs/47519149784/artifacts/15934897670) · [Independent clean-tree receipt](https://github.com/tharunekam/math-work/actions/runs/47520018719/artifacts/15935452129)
