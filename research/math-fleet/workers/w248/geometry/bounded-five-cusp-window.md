# A two-sided logarithmic window for polynomially many actual signed translations

On a density-one set of levels n, at least n^0.67365 distinct square residues k=b² with b a unit modulo n have their true original signed distances in the window

    6.84628 log n < |±Tᵏ| ≤ 7.467 log n + O(1).

The b may simultaneously be chosen so that the least signed marked cost of a transporter A e₁=b e₁ modulo n lies strictly above 3.63280 log n and at most 3.7335 log n+O(1). The lower bounds concern the best possible physical words. The upper bounds come from explicit determinant-one positive matrices. The exceptional set also has relative density zero among primes.

One can take n^0.6736 of the translation exponents above with |k|ₙ≥n^0.6736. At some rank d in this window there are ≥n^0.6736 signed translations that are weak minima in their T-circle, with both left and both right rotation neighbours strictly closer. For even n the two translation neighbours are strictly farther. At d−1,d, and also d+1 on the even levels, the j-th moment of literal four-mark geodesic counts is at least n^(0.6736+0.8022j) for all fixed integers j≥0. These statements concern selected exponents; many other true translations are still beyond 6.94485 log n by the preceding density-one theorem.

## Bounded digits supply many numerator squares

Let δ₅ be the Hausdorff dimension of numbers with all regular continued-fraction digits in {1,2,3,4,5}. Huang's Theorem 1.6 proves that for any sufficiently small fixed ε>0, all but O(N exp(−c√log N)) admissible n∈[N,2N] have ≫N^(2δ₅−1−ε) coprime numerators b with b/n of this form. The bounded-five alphabet has no local obstruction. Pollicott and Vytnova, Theorems 4.11 and 4.12, give admissibility and the rigorous dimension bound δ₅>0.836829443678. References: Huang, *An Improvement to Zaremba's Conjecture*, GAFA 25 (2015), 860–914, https://arxiv.org/pdf/1310.3772 ; Pollicott and Vytnova, *Hausdorff dimension estimates applied to Lagrange and Markov spectra, Zaremba theory, and limit sets of Fuchsian groups*, Trans. Amer. Math. Soc. Ser. B (2022), §4.2.1, https://www.ams.org/btran/2022-09-35/S2330-0000-2022-00109-6/S2330-0000-2022-00109-6.pdf .

For a digit word (k₁,…,kₜ) let L=∑(kᵢ+1), and q its continuant. Its continued-fraction vector (b,q) is the second column of (JT^{k₁})⋯(JT^{kₜ}), where J interchanges coordinates. If t is even, right multiplication by S turns this into a determinant-one A with desired first column. If t is odd, use J on the right. Since JTᵏJ is the k-th power of [[1,0],[1,1]]=ST⁻¹S⁻¹, these explicit words have signed length ≤L+1. At q=n the identity

    A T A⁻¹ = I + [[−bn,b²],[−n²,bn]]

gives T^{b²} mod n in length ≤2L+3. Its negative costs at most two more, or can be obtained by changing one rotation sign.

As an elementary check independent of the entropy estimate, every digit word on this alphabet has L≤(2/logφ) log q+O(1). For Cₖ=[[k,1],[1,0]] apply the linear functional φa+b to positive (a,b) with x=b/a in the common invariant interval [1/(5+u),u], u=(3√5−5)/2. The growth ratio [φ(k+x)+1]/[φ+x] decreases in x for k>1. At x=u the ratio is linear in k and equals φ^((k+1)/2) for k=1 and 5, so it dominates that convex exponential throughout [1,5]. Starting at (1,u) and using that the first final continuant column dominates the second bounds the evolved functional by O(q). The exponent is sharp for repeated ones, and also for alternating 1 and 5.

## A rational certificate for excluding slow words

Set s=27/16,R=1.00371425. For the positive operator

    (Lf)(x)=∑_{k=1}⁵ R^(k+1)(k+x)^(−s) f(1/(k+x)),  0≤x≤1,

the attached certificate proves there exists an everywhere positive piecewise-linear f with Lf<f uniformly. It follows by iteration from x=0 that ∑_{all finite words} R^L q^(−s)<∞. Consequently bounded-five words with q≤2N and L>3.7335 log N are O(N^(s−3.7335 log R))=O(N^1.67365860). This exponent is strictly below 2δ₅. Reversing a digit sequence if needed preserves the continuant and total cost.

The supersolution is on 4,000 equal intervals, with values rounded to integers at scale 10^12. A floating-point iteration supplies only the candidate vector. The plain Node verifier checks positivity, decreasingness, discrete convexity and derivative magnitude ≤1 using integer inequalities. It bounds each (k+x)^(-27/16) at a mesh node by a scaled rational by verifying its sixteenth power against the twenty-seventh power of a rational. Interpolation of f within a cell is rational. The minimum computed node gap f−Lf is 439182/10^12. For the interior, on a smooth piece write f(y)=A+B y with B∈[−1,0] and A>0. The negative part of the second derivative of (k+x)^(-s)f(1/(k+x)) is bounded above by (s+1)(s+2) k^(−s−3). Since R^6<2 and ∑_{k=1}⁵ k^(−s−3)≤1+4/16, the sum of the five negative parts is <26. At breakpoints the slope of the composite has upward jumps by the convexity of f. Thus Lf lies at most 26/(8·4000²) above the linear interpolation of its nodal values, below the verified gap. The lower bound on log R uses the first two positive terms of its atanh series.

Take ε small enough in Huang's estimate, for example below 5·10^−8 and its allowed upper bound. Markov counting discards O(N^(1−ε′)) denominators with too many slow representations, for some fixed ε′>0. At other Huang-good n, at least n^0.6736587 numerators remain for large n. On units the square map has fibres bounded by 2^(ω(n)+1)=n^o(1), from the prime-power root counts and CRT. This proves the large upper-window population for actual distinct exponents.

## Removing all earlier transporters and shears

For a nonintegrally diagonal Borel hit with a signed witness A at cost ≤3.63280 log(2N), its lower-left entry c is a nonzero multiple of n unless its diagonal residue b is ±1. Thus ||A||≥N. Each integral A supports only N^o(1) possible n by the divisor bound on c. The degree-three matrix norm pressure in the attached certificate bounds the total of such hits across n by N^(3.63280β₃−3+o(1)), with exponent <1.673627. Outside O(N^(1−ε′)) levels there are ≤n^0.67364 possible early diagonal residues for any such A. This excludes every earlier physical transporter for the retained b.

For early shears use the complete argument of symmetric-line-midpoint-cusps.md with prefix degrees 14,13 and suffix degrees 29.0406,27.0733. Their moment budgets are B_x=4.41036811 and B_y=4.12042170, checked by Hölder interpolation of the six displayed integer degree certificates. The determinant power is positive and θ_x−θ_y=1 as before. At c=6.84628, the aggregate exponent

    (c/2)(B_x+B_y) − (14+13)/2 − (29.0406+27.0733)/4

is below 1.673614. Markov again gives ≤n^0.67364 early circle hits except on a power-saving set. Deleting these square values and all unit square roots of them, and the at most n^0.67364 early b above, leaves ≥n^0.67365 distinct squares. Taking an additional O(log n)-neighbourhood around each excluded small-distance exponent still costs only n^(0.67364+o(1)). Removing |k|ₙ≤n^0.6736 also leaves the stated population.

## Local minima and two or three consecutive moment ranks

Descend strictly by cyclic translation steps from each of the retained k until neither adjacent exponent is closer. This takes at most Dₙ=O(log n) steps. The deleted O(log n)-neighbourhood ensures its height stays above the lower cutoff, and the upper cutoff holds throughout. At most 2Dₙ+1 initial points can yield one weak minimum. Their exponents remain much larger than Dₙ. The argument in deep-parabolic-extrema-and-spellings.md gives strict predecessors for both left/right signed rotations at every such minimum. Even n makes both translation steps strictly increasing. Counting the O(log n) possible ranks preserves at least n^0.6736 minima on one common d.

At these minima the large-exponent integral marked lift has norm ≥n²/O(log n). Its actual signed distance is ≤7.46701 log n eventually, so the concavity estimate for r rotation marks now forces r≥1.15740 log n. The last exact arithmetic test uses 1.15740·asinh((7.46701−1.15740)/(2·1.15740))<2 and 1.15740 log 2>0.8022. Pairwise sign flips give ≥n^0.8022 shortest strings at that vertex and at each specified rotation predecessor. At even n, append the upward translation step to every shortest spelling to give the same lower bound at each specified translation successor. The sets of right predecessors gS and successors gT individually have injective indexing by g. This proves the moment assertion for actual adjacent ranks. This proof supplies neither the full rank ordering nor a counterexample.
