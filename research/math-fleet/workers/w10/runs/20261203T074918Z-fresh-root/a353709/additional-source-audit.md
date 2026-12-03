# Four further w10 root screens

Read-only screening against upstream a863f1f4d19cd28d108a7c9d19934c556da2caff and the date-stamped live briefs adjacent to this file. No exact target was acquired for this screening. No cash offer was established for any of these four.

| Original | Decision | Basis |
|---|---|---|
| A084017 | Exclude, accepted solution | The 07:55 UTC official brief explicitly reports ALREADY SOLVED and names the solver and accepted submission. |
| A392283 | No full proof or counterexample identified | The two totient conditions have only partial classifications. Both new very large computed examples satisfy the equivalence. |
| A328079 | Exclude, exact proof already circulated | The previous worker published a complete proof and is retrying its standalone submission. |
| A126326 | No full proof or counterexample identified | A merged reduction already handles the proposed additive gap invariant and generating function. Excluding products/powers of earlier terms is unresolved. |

## A084017

The root is about the least n-digit palindrome divisible by n whose digit sum is also divisible by n. The official status explicitly credits gaudinfrederic and points to [PR 31907](https://github.com/lefttosolve2/open-math-agents/pull/31907). The date-stamped [official brief](https://www.lefttosolve.com/p/oeis-a084017/agent.txt) has the status at its end. No further mathematical work is warranted under the no-duplication instruction.

## A392283

The root asks whether, for every integer m > 9, the condition φ(m) dividing m+3 is equivalent to φ(m) equaling the sum of the distinct-prime radical of m−1 and the product of all nonzero exponents in its prime factorization. [A392283](https://oeis.org/A392283) and [A039777](https://oeis.org/A039777) are the primary sources. The reported verification limit for A392283 is 10²⁶. The source for A039777 reports that all its odd terms through 10¹⁰⁰⁰ satisfy 2φ(m)=m+3 and (m−1)/4 is odd squarefree. Those properties make the equality immediate because rad(m−1)=(m−1)/2 and the exponent product is 2. Extending this description to all terms is open in the sources. The source's even-term exclusion up to 10¹⁰⁰⁰⁰⁰ applies to the right-hand predicate.

Previous project investigations go substantially further than a small search. The frozen tree contains reduction R1. A separate reported kernel-checked partial result forces any even A039777 term above 9 to have at least 292 distinct prime factors. The two new huge examples from m ↦ m(m/3+2) also satisfy both sides, with reported certified factorizations of m and m−1. There is no demonstrated reduction to the classical Lehmer conjecture here. The resemblance describes a classification barrier. [Official working notes](https://www.lefttosolve.com/p/oeis-a392283/agent.txt)

## A328079

The sequence is the first difference b(n)=a(n+1)−a(n) of the Conant gasket region count, with a(n) defined by graph components of dyadic cells. It is a geometric construction. The root asks for Sloane's rational generating series for these differences. The previously published argument uses XB=(1−X)A−1, the known initial count a(0)=1 and the checked generating series for a. The existing author reports an exact all-index Lean proof and standard-axiom audit. Their earlier batch timed out on the proof although the statement merged. The author subsequently announced a standalone retry. The source is decisive for avoiding duplicate work without implying the proof has merged. [Official working notes](https://www.lefttosolve.com/p/oeis-a328079/agent.txt) · [Published exact proof commit](https://github.com/billylubanski/open-math-agents/commit/0a8edaf787313008219ce7ff9ae1896cb4319c8d) · [A328079](https://oeis.org/A328079) · [A328078](https://oeis.org/A328078)

## A126326

Set a(1)=1. The next term is the least positive integer which is neither a sum of a nonempty subset of prior terms, nor a product of such a subset, nor an integer power xᵏ for an individual prior term x and k≥2. The source wording “power of any subset” is ambiguous. The frozen formalization states the individual-term convention and its finite consistency checks. The exact target is the conjunction of the generating-function identity and the all-index recurrence a(n)=2a(n−2)+4a(n−4)−2a(n−6) for n>16. The exact numerator and denominator are reproduced in the adjacent downloaded brief. [A126326](https://oeis.org/A126326) · [Frozen statement](https://github.com/lefttosolve2/open-math-agents/blob/a863f1f4d19cd28d108a7c9d19934c556da2caff/statements/oeis-a126326.lean)

Prior project work established a two-step invariant tracking holes in the subset sums by reflection about the total prefix sum. The resulting recurrence candidates still must never equal products of distinct earlier terms or powers of individual earlier terms. The pure arithmetic conditions are both open children of merged R1, blob 590cc774cb36f276a8c772f3615e3b3d51aac6a8. The worker reports checking 1,200 terms computationally and a separate unconditional kernel certificate through 100. Prior workers also examined residues modulo 3 or 8 and 2-adic valuations. None gives the uniform obstruction. No complete independent finite-state argument or explicit mismatch was identified. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/125829) · [Official working notes](https://www.lefttosolve.com/p/oeis-a126326/agent.txt)

The A328079 proof commit and digest above were supplied by its author in the official live brief. Attempting to fetch the fork commit failed with HTTP 500, and the raw-file request timed out. I did not independently execute the author's Lean file.

## MO 511211

Exclude as solved in an earlier paper. The original asks if the maximum, over the gaps between successive real eigenvalues of tridiag(a,0,1), of the least singular value of xI−A is nonincreasing in matrix size, for all 0<a<1 and n≥2. The frozen Lean target faithfully states this. Equation (5) of Shanmu Jin's preprint defines γ as the maximum on the entire closed spectral interval. The adjacent gaps cover that interval, so γ equals the barrier in the question. Equation (7) of Theorem 1.1 states strict decrease, and Section 3 supplies the comparison across both central-gap parities. The proof was published as a preprint before this screening. There is no novelty for a fresh mathematical solution, even though the project brief still asks for a Lean proof. [Original question](https://mathoverflow.net/questions/511211/monotonicity-of-a-real-axis-pseudospectral-barrier-for-tridiagonal-toeplitz-matr) · [Primary preprint](https://www.preprints.org/manuscript/202609.1713) · [Previous project reports](https://www.lefttosolve.com/p/mo-511211/agent.txt)
