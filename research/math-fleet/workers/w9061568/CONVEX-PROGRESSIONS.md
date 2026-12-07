# A near-square-root exponent for prescribed affine ratios

Let S be n distinct points in a real affine space with at most four on a line. Let Tλ count ordered pairs (a,b) in S² for which (1−λ)a+λb belongs to S. For all sufficiently large n, uniformly in λ∈ℝ∖{0,1},

    Tλ ≤ C n² exp(−c √(log n)/log log n).

This deduction uses the convex-progression covering theorem in Raghavan's February 2026 arXiv preprint, version 2, Theorem 1.4. The midpoint argument below explains why its convex progressions need not be proper generalized arithmetic progressions. The estimate also bounds the number of four-point lines of any single affine shape. It does not imply the unrestricted H2 claim.

## Midpoints in a convex progression

Let Q be a convex body in ℝʳ, let φ:ℤʳ→V be a homomorphism to the additive group of a real vector space, and write P=φ(Q∩ℤʳ). Suppose B is a nonempty subset of x+P, has b points, and has at most four on each real line. Then, for

    m = ⌈4·2ʳ |P|/b⌉,

one has b≤2ʳ mʳ. The lemma allows singular φ and repeated representations.

Translate B by −x, then choose exactly one lattice representative in Q for each of its b distinct images. A largest class E modulo 2ℤʳ has e≥b/2ʳ representatives. If e>mʳ, choose distinct u,v∈E congruent modulo 2mℤʳ, since their fixed parity has only mʳ classes modulo 2m. Their images are distinct. For j=0,…,m set zⱼ=u+j(v−u)/m. Convexity places all zⱼ in Q; divisibility places them in ℤʳ with the same parity as E. The images φ(zⱼ) form an arithmetic progression with nonzero step because mφ((v−u)/m)=φ(v)−φ(u)≠0.

For every (s,j)∈E×{0,…,m}, the midpoint (s+zⱼ)/2 lies in Q∩ℤʳ. Fix its image y∈P. Then φ(s)=2y−φ(zⱼ). As j varies, the right-hand side runs through distinct points of one real line, at most four of which are in B−x. Each image determines at most one representative s. The fiber over y thus has at most four pairs, and (m+1)e≤4|P|. But m≥4·2ʳ|P|/b≥4|P|/e, a contradiction. Therefore e≤mʳ, giving b≤2ʳmʳ. For r=0 the same conclusion is immediate since P has at most one point.

## Application to doubling and energy

The covering and midpoint argument alone yields a sumset lower bound. If A is any five-free set of sufficiently large size a and L=|A+A|/a, the covering and fiber calculation below gives √(log a)≤C log(3L) log log(3L). Since L≤a, this implies L≥exp(c√(log a)/log log a) after adjusting c. This conclusion does not require BSG. All logarithms are natural. Estimates involving log log n without a positive shift are asserted only for sufficiently large n.

Write E(S)=#{a−b=c−d : a,b,c,d∈S} and K=n³/E(S). For n≥1 we have 1≤K≤n: equality of one ordered difference determines the fourth point from the first three, and there are at least n² solutions with a=c,b=d.

Theorem 1.2 of Reiher and Schoen gives A⊆S with a=|A|≥(3/4)n/√K and |A−A|≤C₀K⁴a. Applying Plünnecke–Ruzsa with base A and increment −A gives L=|A+A|/a≤C₁K⁸. By Raghavan's Theorem 1.4, after enlarging an absolute constant one may take F≥1 satisfying

    F ≤ C₂ log(3L) log log(3L),

so that A is covered by at most exp(F) translates of one convex coset progression P of dimension r≤F and cardinality |P|≤exp(F)a. Its finite subgroup is trivial in the real additive space. Choose a translate with b=|A∩(x+P)|≥a exp(−F). Then |P|/b≤exp(2F), so the integer m in the midpoint lemma satisfies log m≤C₃F. Hence log b≤r(log 2+log m)≤C₄F² and log a≤C₅F². The BSG size bound now gives, for n≥3, with adjusted absolute constants,

    √(log n) ≤ C₆ log(3K) log log(3K).

Since K≤n, the last logarithm is at most log log(3n). Thus K≥(1/3)exp(c₁√(log n)/log log(3n)). Finally Cauchy–Schwarz gives Tλ²≤n E(S)=n⁴/K, because the mixed energy of (1−λ)S and λS is at most E(S). Taking square roots gives the announced bound. All arguments transfer to arbitrary finite-dimensional real affine spaces after choosing an origin.

Each four-point line containing a triple with a ratio in a finite list Λ determines an admissible ordered pair for at least one λ in that list. A distinct ordered pair spans a unique line. Consequently positive four-line density would require at least c' exp(c √(log n)/log log n) distinct ratios if every line is to be captured by such a list. For fixed shape the coefficient in the exponential is not assessed here, and the lower constructions of Solymosi–Stojaković can reach the scale n² exp(−O(√log n)) on suitable sizes. The above upper bound still has the log log n loss in its exponent.

For each fixed 0<β<1/2 one has √(log n)/log log n ≥ (log n)^β for all sufficiently large n. Thus the ratio bound in particular gives a saving of exp(−c(log n)^β) for any such β, and lists of exp(o(√(log n)/log log n)) ratios capture o(n²) four-lines.

The midpoint lemma and the deductions here are mathematical arguments. No Lean verification of this convex-progression covering theorem or of the full energy deduction is asserted.

## Sources

- Rushil Raghavan, *Improved Bounds for the Freiman–Ruzsa Theorem*, arXiv:2512.11217v2 (February 26, 2026), Theorem 1.4 together with Question 1.2 and the definition of convex coset progression. https://arxiv.org/html/2512.11217v2
- Christian Reiher and Tomasz Schoen, *Note on the Theorem of Balog, Szemerédi, and Gowers*, Theorem 1.2. https://doi.org/10.1007/s00493-024-00092-5
- J. Solymosi and M. Stojaković, *Many collinear k-tuples with no k+1 collinear points*. https://doi.org/10.1007/s00454-013-9526-9
