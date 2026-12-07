# The linear height left by a typical positive fraction of the prime rows

Let x tend to infinity, fix 0<α<1, let u=⌊αx⌋, and put Q=∏_{p≤u}p, θ=φ(Q)/Q and r=π(x)−π(u). Choose the old CRT phase c uniformly modulo Q. Let F(c) be the height of the longest cover of the *fixed* interval [1,H] consistent with those early rows, maximizing over every choice at the remaining primes p≤x. Thus max_c F(c)=Y(x). The origin is fixed, and choosing c is equivalent to sampling each old residue class independently.

Write γ for Euler's constant and α*=e^γ/(2+e^γ). The following are deductions from the finite first-collision criterion and classical reduced-residue moment estimates. The registered Lean source targets the finite criterion. It does not formalize those moment estimates or the asymptotic conclusions.

* For every fixed α>0 the typical F(c) is of order x, with constants depending only on α. For each fixed ε>0 the lower bound (e^γ(1−α)−ε)x and a finite upper bound C_α x hold outside O_{α,ε,A}(x^(−A)) of the old phases, for every fixed A.
* If α≥α*, then F(c)/x converges in probability to e^γ(1−α). Each fixed relative margin again fails with probability O_{α,ε,A}(x^(−A)). The same limit holds for the mean and all positive fixed moments of F(c)/x, by any published polynomial upper bound for the full maximum Y(x).
* If α>α* there is a quantitative fluctuation bound about the arithmetic center r/θ: for each fixed real d≥1, E|F(c)−r/θ|^d ≪_{α,d} (√r/θ)^d. The center here uses the exact prime count and Euler product. No prime number theorem error term on the square-root fluctuation scale is being asserted. These statements say nothing about a Gaussian limit.

## The exact criterion at the first r+1 sites

Let T_j be the position of the j-th old survivor in 1,2,… . One fresh prime per survivor yields F(c)≥T_(r+1)−1 for every phase. At the next site there are exactly r+1 old survivors. They can all be covered if and only if two of them are congruent modulo some one of the r available primes. Necessity is the pigeonhole principle applied to any assignment of each of the r+1 sites to a prime hitting it. For sufficiency give that prime the common residue and inject the remaining r−1 sites into the remaining r−1 primes. There are no prescribed protected sites beyond T_(r+1), so extra hits are harmless. The same equivalence holds when r=0.

In particular any two old survivors have the same parity. Two different old survivors in a single late p-row are separated by at least 2p. On the event T_(r+1)≤2·nextprime(u), no pair can collide, including the equality endpoint since the span of [1,T] is T−1. Thus F(c)=T_(r+1)−1 on that event. This is the phase-specific criterion; the earlier universal rank-wheel comparison and the classical cycle-of-gaps literature are recorded in the sibling rank-lift project.

## Proof for a fixed fraction of old prime rows

For integer H, let X_H count old survivors on [1,H]. Its mean over c is Hθ. The Hausman–Shapiro variance bound Var X_H≤Hθ already suffices for convergence in probability below. For exceptional probabilities and high moments use the classical Montgomery–Vaughan estimate for each fixed positive integer d,

    E|X_H−Hθ|^(2d) ≪_d Hθ+(Hθ)^d.

The estimate is uniform in the squarefree modulus and interval length. It is unconditional; the errors for different H or different progressions need not be independent. The prime number theorem and Mertens' product theorem give r∼(1−α)x/log x and θ∼e^(−γ)/log x. At a fixed linear length H=⌊C x⌋ whose mean Hθ differs from r by a fixed fraction of r, the wrong side of r has probability O_d(r^(−d)). Taking a sufficiently large fixed d gives the stated polynomial rates.

For C<e^γ(1−α) the old count is typically less than r, and then every old survivor is patched individually. If α>α*, take C just above e^γ(1−α) and below 2α. At H there are typically more than r old survivors while each fresh prime hits at most one, proving the matching upper bound.

At α=α* instead take C=2α+δ with arbitrarily small fixed 0<δ<2α. No late prime can hit three sites because that needs span at least 4p. Only primes p with 2p<H can hit twice. By the prime number theorem there are at most (δ/2+o(1))x/log x such additional capacity units, including when the end of the band is truncated at x. The expected old count is (1−α+e^(−γ)δ+o(1))x/log x. The strictly positive margin e^(−γ)−1/2 proves the upper bound with the same moment argument.

For the general upper bound, let A(j) be the maximum number of elements of a globally admissible tuple contained in j consecutive integer positions. The classical elementary upper sieve gives A(j)≪j/log(2j), with an absolute constant. A row modulo p∈(u,x] inside [1,⌊Cx⌋] has at most ⌈Cx/p⌉ consecutive progression indices, up to a harmless ceiling at the integer endpoints. The old primes exclude one class at each early prime in the index because p is invertible there. With C,α fixed and x large, the O(C/α) sites constitute a fully admissible tuple since every remaining prime exceeds their cardinality. Thus the total capacity of every possible completion, divided by x/log x, has upper limit at most

    I_α(C)=∫_[α,1] A(⌈C/t⌉) dt.

The finite step integral follows from the PNT on the finitely many intervals separated by C/j; a bounded number of rounded prime endpoints has negligible cost. As C→∞, I_α(C)≪_α C/log C, so one can take a finite C with I_α(C)<e^(−γ)C. The moment bound for the single old stock at Cx then proves the result. This proof uses a uniform upper bound at every late row even if all late row choices see the entire old configuration.

For the fluctuation estimate above α*, pick a fixed δ>0 so that the linear interval of heights within δx of r/θ is strictly between 0 and 2u. In this interval, coverability is equivalent to X_H≤r. At heights r/θ±v√r/θ, 1≤v≤δxθ/√r, the 2s-th moment and rounding give tail probability ≪_s v^(−2s); rounding only changes the threshold in the count by O(1). At the ends of that interval the exceptional probability is O_A(x^(−A)). On that exceptional set F(c) is bounded by a fixed polynomial in x from the published Iwaniec or OpenAI bound. Integrating the two tails with any 2s>d, and using arbitrarily high s on the exceptional set, proves the stated centered moment bound.

## How this compares to the global maximum

The published superlinear lower bound for Y(x) implies that optimizing over *all* early phases yields a genuinely different scale. The previous W388 prescribed-phase transfer also shows that if a much smaller early product Q(v)≤x is fixed arbitrarily, some extension of that fixed vector still has height (1−o(1))Y(x). Yet the linear typical law above remains valid inside every such prescribed early vector: a single CRT cylinder has probability exactly 1/Q(v), so conditioning costs at most the factor x against an arbitrarily large inverse power of x. This provides a near-optimal and a typical completion in every such cylinder, with the same quantifier order. No asymptotic order of the unrestricted extremal function is deduced.

## Exact numerical and bibliographical evidence

The attached replayer checks F(c) by scanning every start of every full wheel through 19, then separately forms cyclic old survivor lists and searches every fresh prime for a pair collision at the first r+1 sites. For x=19,u=11, just 4 of the 2,310 phases admit improvement over T_(r+1)−1; the sufficient span condition certifies 2,270 and the exact collision criterion certifies 2,306. At old cutoffs 13 and 17 all 30,030 and all 510,510 phases respectively satisfy exact one-per-prime height. This is exhaustive evidence for the finite statement, independently of the analytic limit.

H. L. Montgomery and R. C. Vaughan, *On the distribution of reduced residues*, Annals of Mathematics 123 (1986), 311–333, https://doi.org/10.2307/1971274 . See also Bloom and Kuperberg, *Odd moments and adding fractions*, §1.1 for the precise normalization of the even moment bound. For the maximal admissible packing bound see Hensley and Richards, *Primes in intervals*, Acta Arithmetica 25 (1974), or the ordinary one-dimensional upper sieve. The global superlinear lower bound is Ford–Green–Konyagin–Maynard–Tao, https://doi.org/10.1090/jams/876 . The full uniform quadratic Jacobsthal bound is cited by the registered Formal Conjectures 970 source. No novelty claim about these inputs or about the elementary rank principle is made.
