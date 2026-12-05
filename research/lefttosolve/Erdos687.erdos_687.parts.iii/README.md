# Erdős 687(iii)

The registered target asks for a uniform bound on Y(x), the longest interval that one residue class per prime ≤ x can cover. For every ε > 0 there must be a constant C(ε) with Y(x) ≤ C(ε)x^(1+ε) eventually. This bound remains open in this work. [Root.lean](Root.lean) holds the exact statement and contains one `sorry`.

## Verified result

[Fleet687.Exact23.Y_twenty_three](Progress.lean) proves **Erdos687.Y 23 = 39**. For the lower bound the proof supplies explicit residues covering sites 1 through 39. For the upper bound it considers the 30 profiles modulo 2, 3 and 5. It assigns integer weights to the uncovered sites and checks, for each profile, that the six remaining prime classes have insufficient total capacity to cover them. An independent [enumeration](verify_period_23.py) found exactly 12 length-39 runs across the 223,092,870 possible starting residues, with no length-40 run.

Lean 4.33.1 checked nine public results, including the finite value and an equivalence between the registered asymptotic target and a dyadic covering condition. The helper file contains no holes. The checker exited 0 with empty stderr. The [raw output](verification/47468425707/stdout.jsonl), [receipt](verification/47468425707/helper-receipt.json) and [independent review](verification/47468425707/independent-review.json) identify the source and its allowed axiom dependencies.

## Remaining mathematics

The dyadic equivalence still requires a hole for every choice of residues at every sufficiently large dyadic cutoff. Finite tests alone do not establish this estimate. The paper arguments below identify limitations of three approaches.

* [Divisor counts](divisor-moments.md) and [localized counts](bin-moments.md). A nonnegative reweighting matches the smooth-divisor counts through a quarter of the interval length and the totals in fixed bins, yet has zero survivor mass. A numerical certificate checks 23,204 divisor counts.
* [Overlap between residue classes](forest-capacity.md). Pairwise overlaps improve a finite covering certificate. At shallow cutoffs, even an assignment-dependent forest of overlaps gives too little correction to establish the uniform estimate.
* [Distribution of empty intervals](survivor-tail.md). Full-period variance controls the proportion of uncovered-point-free windows. The remaining uniform question concerns individual translations, including exceptional ones. In the Fourier expansion, the signed contribution of large composite moduli is the missing estimate.

The finite and asymptotic method analyses have different verification scope. Only the declarations in the Lean receipt have a kernel verdict. No candidate for `proofs/Erdos687.erdos_687.parts.iii.lean` has been submitted.

[Exact problem](https://www.lefttosolve.com/p/Erdos687.erdos_687.parts.iii) · [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/687.lean) · [Checker run](https://github.com/tharunekam/math-work/actions/runs/47468425707)
