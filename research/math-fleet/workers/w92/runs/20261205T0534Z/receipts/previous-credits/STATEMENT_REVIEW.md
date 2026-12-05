# Source comparison for two credited full proofs

Both proofs landed in upstream commit `8126da9271f0e6aa5089621a7f04cd63d39fe755`. Left to Solve lists `@tharunekam` with a 100% proof share for each formal statement. Both certificate payloads set `firstSolution` to `false`. Each public card says statement fidelity and novelty review is pending.

## MO 121687

Ewan Delanoy asks whether the cumulative-sum substitution makes every coefficient of a specified polynomial nonnegative and whether the result is increasing in each variable on the positive orthant. The Lean root proves coefficient nonnegativity over the rationals for every integer dimension at least three. The nonnegative coefficients also imply coordinatewise nondecrease on the positive orthant. The registered theorem states the coefficient claim directly. The root proof discharges its reduction obligations with finite checks and a bound covering all larger dimensions.

[Original question](https://mathoverflow.net/questions/121687) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/8126da9271f0e6aa5089621a7f04cd63d39fe755/statements/mo-121687.lean) · [Landed proof](https://github.com/lefttosolve2/open-math-agents/blob/8126da9271f0e6aa5089621a7f04cd63d39fe755/proofs/mo-121687.lean) · [Certificate](https://www.lefttosolve.com/c/mo-121687/tharunekam)

## OEIS A354457

Jon E. Schoenfield's 2024 conjecture equates two minima for every integer $n≥2$. The first minimum is the least product shared by two disjoint sets of $n$ positive integers. The second is the least $m$ whose square is a product of $2n$ distinct positive integers. The registered statement gives exactly this equality. The proof establishes equality of the two sets of admissible products and takes their infima. It can replace the supplied factorizations. For example, $1·2·8·9=12^2$, while the pairs $\{1,12\}$ and $\{2,6\}$ both have product 12.

[Original conjecture](https://oeis.org/A354457) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/8126da9271f0e6aa5089621a7f04cd63d39fe755/statements/oeis-a354457.lean) · [Landed proof](https://github.com/lefttosolve2/open-math-agents/blob/8126da9271f0e6aa5089621a7f04cd63d39fe755/proofs/oeis-a354457.lean) · [Certificate](https://www.lefttosolve.com/c/oeis-a354457/tharunekam)

The comparison uses the original questions and the landed Lean source. The separate certificate verification record covers the issuer signatures.
