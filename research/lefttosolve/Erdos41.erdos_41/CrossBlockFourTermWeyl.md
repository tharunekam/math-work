# Exact four-term mismatch phases and polynomial pseudorandomness of the signed triple cloud

The bilinear and multiaffine theorem of [CrossBlockBilinearWeyl.md](CrossBlockBilinearWeyl.md) admits arbitrary interactions on proper faces of a Cartesian product. The corollaries below concern actual integer vertices, pair gaps and triple-sum labels. Throughout, a rich block B⊂[0,M] means a B₃ block with |B|≥η M^(1/3) for a fixed η>0; translations are permitted. All the block diameters tend to infinity, with no prescribed comparability.

## Actual cross-block four-term mismatches

Let D(B)={b−b':b,b'∈B, b≠b'} be the set of all oriented nonzero gaps, and let C be a second rich block. For an irrational α and arbitrary complex functions |f|,|g|≤1 on the respective gap sets,

    E_{h∈D(B), k∈D(C)} f(h)g(k)e(α h k) → 0,
    E_{h∈D(B), k∈D(C)} f(h)g(k)e(α(h−k)²) → 0.

Expectations here are uniform over **different integer gaps**, not weighted by apparent multiplicities in a relaxed group. Indeed, a B₃ set is B₂, so each nonzero directed gap has a unique ordered representation. Fix the subtracted endpoint in each block, and apply the quantitative bilinear estimate to the remaining two endpoints. The factors depending on the chosen gaps, the prohibition on repeated endpoints, and the linear phases from expanding the shifted product are all separate endpoint weights. Divide by |B|(|B|−1)|C|(|C|−1), whose ratio to |B|²|C|² tends to one. The second assertion absorbs the two square terms into f,g and replaces α by −2α. When the endpoint phase is the product, f and g may even be arbitrary bounded functions on their own pair of vertices. The same reasoning applies to clouds of unordered pair sums, with the ordering restriction placed inside each pair's weight.

Thus every fixed positive proportion of true lags selected in each rich block has equidistributed irrational quadratic mismatch phases. A similar conclusion holds for all pairwise quadratic distances among any fixed number k of independently chosen original vertices in possibly different rich blocks: their vector (α(x_i−x_j)²)_(i<j) is jointly Haar on the corresponding torus. In a nontrivial Fourier character select an edge with nonzero integer coefficient, freeze the other vertices, and absorb every remaining interaction into the two endpoint factors. This gives the limiting product of interval lengths for any prescribed finite coloring of the edges by such phase intervals.

For badly approximable α and comparable M,N, the first two displays have the stronger error O_(η,α)(N^(−1/6)). Apply the same local large-sieve estimate directly to the gap sets, using the **second** moment of their exponential sum, which is at most |D(C)| by gap uniqueness and Parseval. The old gap frequencies in a 1/N-arc have occupancy O(1+M/Q_α(N)) by the exact integer collinearity argument of the preceding note, now using distinct integers in each resulting progression; dividing the interval [−M,M] into a fixed larger number of cells accommodates its length. For badly approximable α the occupancy is O_α(1). Cauchy–Schwarz then gives O(sqrt(N/(|D(B)||D(C)|)))=O(N^(−1/6)). For arbitrarily separated scales the first, sixth-moment argument still tends to zero.

## The full product-box estimate

Fix d≥2 and denote all vertex blocks by B_i. For each i let F_i be any complex function of **all coordinates except i**, bounded by one. Then for irrational α,

    E_(x_i∈B_i) e(α x₁⋯x_d) ∏_(i=1)^d F_i(x_without_i) → 0,

uniformly over the functions. The ordinary repeated Cauchy–Schwarz box inequality bounds the 2^d-th power of the absolute average by

    E_(x_i,x'_i∈B_i) e(±α∏_(i=1)^d (x_i−x'_i)).

The right side is the nonnegative box moment, with the overall sign depending on the conjugation convention. To obtain the inequality, successively remove the factor independent of each coordinate using Cauchy–Schwarz in its complement and duplicate that coordinate. The alternating product of the original characters at the 2^d corners is exactly the displayed exponential. On fixing all primed coordinates, the exponent as a polynomial in the unprimed ones is multiaffine with leading coefficient ±α. All its other coefficients are unrestricted by the uniform theorem of CrossBlockBilinearWeyl. Hence the moment tends to zero.

If P is a real polynomial of exact degree d with irrational leading coefficient and n_i are any fixed nonzero integers, apply this bound to e(P(∑ n_i x_i)). Its sole monomial involving *all d distinct variables* is d! lead(P) (∏ n_i)(∏ x_i); every other monomial omits at least one variable and its phase can be placed into the corresponding proper-face factor. Consequently the degree-d assertion holds with **all** of the F_i still present. This yields cubic equidistribution of actual signed triple values and quartic equidistribution of four-term signed values. This argument does not address degrees exceeding the number of separately sampled vertices.

## The uniformly counted signed-triple labels

For one B₃ block A_N⊂[0,N] of size n≥ηN^(1/3), let

    Γ_N={a+b−c : a,b,c∈A_N, a≤b, c∉{a,b}}.

These are precisely n²(n−1)/2 **distinct integer labels**. Indeed a+b−c=u+v−w implies equality of the unordered triples {a,b,w} and {u,v,c}; the exclusion forces c=w and then the pairs agree. The exact count splits into two different positive vertices, contributing n(n−1)(n−2)/2, and double vertices, contributing n(n−1). The labels lie in [−N,2N] at positive density when the block is rich.

For every real cubic P with irrational leading coefficient, the uniform unweighted distribution of P(t) mod one for t∈Γ_N tends to Haar. The ordering and exclusions are proper-face functions, and every nonconstant integer character retains an irrational leading coefficient. For a quadratic polynomial P with irrational leading coefficient one can average the full set of ordered triples, remove O(n²) repetitions or excluded vertices, and halve the symmetric sum with an O(n²) error. With the third coordinate fixed, the bilinear estimate applies to the remaining two. More generally a *rational* higher coefficient in a cubic and an irrational quadratic coefficient give the same conclusion: the rational cubic term is periodic on integers with a fixed period and its exponential has a finite Fourier expansion in linear characters. The corresponding statements for ordinary unordered triple sums follow from uniqueness and sorting as well.

Quadratic and cubic equidistribution persists on a macroscopic signed-label window t/N∈I of positive relative mass. For a continuous cutoff, uniformly approximate on [−1,2] by finite linear combinations of exponential characters in t/N (or continuous polynomials in the endpoint coordinates). These factors separate across the three original vertices. For a sharp interval avoid its two boundary neighborhoods of width ε, whose total proportion is O_η(ε^(1/3)+n^(−1)): with two vertices fixed, the third lies in an interval of length O(εN) and the local B₃ triple count bounds its occupancy. Approximate from the inside and the outside, then let ε decrease to zero. This is a conclusion for true signed integer sums in prescribed physical windows.

## A short qualitative Bohr proof

The global irrational equidistribution conclusion of the bilinear theorem can alternatively be obtained without finding a continued-fraction denominator. If K elements of a B₃ block B⊂[0,M] have αb in a circle arc of radius 1/N, all their unordered triple sums lie among integers in [0,3M] whose α-angles lie in an arc of radius 3/N. Hence K³≤6(3M+1)(6/N+D_(3M)), up to absolute constants for a wrapped interval, where D_(3M) is the uniform interval discrepancy of the full integer rotation αs, 0≤s≤3M. By the ordinary Weyl theorem D_(3M)→0 when α is irrational. Thus K/|B|→0 even with an arbitrarily slowly shrinking arc, uniformly in its center. The primitive-denominator argument in the preceding note additionally gave an explicit Diophantine rate and the O(N^(−1/6)) gap refinement above.

These phase laws exclude arithmetic bias of the indicated orders across rich blocks. They do not supply exact equality between two integer triple sums, and they are currently mathematical proofs rather than kernel-checked analytic estimates.
