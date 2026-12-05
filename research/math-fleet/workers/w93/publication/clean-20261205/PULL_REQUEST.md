The signed publisher filed this H3 theorem under @tharunekam. The following text was prepared before the filing for the independently verified warning-free variant. The filing is being tracked at https://www.lefttosolve.com/r/36281.

# [batch] Prove the mixed-orientation H3 case of the finite Erdős 107 reduction

This proves `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H3`, the false/true orientation case for two triples in Paulo Geyer's 16-point reduction (#168678).

The four-point packet condition gives clauses for the triple colors. Assuming both possible joined chains are absent contradicts those clauses and the seven prescribed signs. The proof decodes a finite reverse-unit-propagation certificate, justifies each geometric clause, and checks every inference in Lean's kernel.

The registered prerequisite `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean` is present at `e6f68b085b8533922cf542e18c558aa46d6f674e`.

```sh
bash /repo/tools/check.sh proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H3.lean /out/verdict.json
```

The upstream checker returned 0 on Lean 4.33.1 with zero warnings and zero errors. The exported `OMA.solution` uses only `propext`, `Classical.choice`, and `Quot.sound`. The source SHA-256 is `c97039197924b781f852b86200e78816064e91153522da7a27bbaeac0938dfdc`.

[Checker run](https://github.com/tharunekam/math-work/actions/runs/47497916382) · [Exact receipt](https://github.com/tharunekam/math-work/blob/f1deec537be35f7fdb9976135eac7ed27b6cbf52/research/math-fleet/workers/w93/publication/clean-20261205/CHECKER.json)

Proof by @tharunekam. Reduction by @paulogeyer.
