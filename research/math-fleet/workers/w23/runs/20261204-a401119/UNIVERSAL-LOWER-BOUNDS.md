# Universal lower bounds for A401119

Status: IN_PROGRESS. The three lower inequalities now hold in Lean for every even n ≥ 12. No full proof or disproof is claimed or submitted.

| Dimension | Kernel-verified lower bound | Declaration | Diagnostic |
|---|---|---|---|
| n ≡ 2 mod 4 | 2 φ(n/2) + 1 | two_totient_add_one_le_a_of_mod_four | [run 30](https://github.com/tharunekam/math-work/actions/runs/47306703064) |
| n ≡ 4 mod 8 | 3 | three_le_a_of_mod_eight_four | [run 19](https://github.com/tharunekam/math-work/actions/runs/47301429100) |
| n ≡ 0 mod 8 | 1 | one_le_a (ordinary inversion) | [run 3](https://github.com/tharunekam/math-work/actions/runs/47292948318); exact inverse uniformity rechecked in run 30. |

In the first branch, the explicit set is the union of the Gold, inverse Gold, Kasami and inverse Kasami families, together with ordinary inversion. Every element belongs to the canonical admissible orbit set; the disjoint unions have exactly the asserted size. The theorem mod_four_count_iff_explicit_exhaustive proves equality iff every canonical admissible orbit lies in that explicit set. In the second branch, the witnesses are Bracken–Leander, its compositional inverse, and ordinary inversion. The third branch uses ordinary inversion alone.

Run 30: four modules compiled with exit 0 and no messages; all 229 declarations had successful kernel axiom reports. Toolchain Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; workflow head a9ccc00dd14aa4d6ed308a88fd1a57816f1ab890. The exact canonical problem statement was used. This receipt concerns the helper declarations only. The unrestricted upper inequalities still need a proof, and finite classifications at 26, 28, 32 are computational evidence rather than a universal proof.
