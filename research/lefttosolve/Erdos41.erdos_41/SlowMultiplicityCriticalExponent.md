# Near-critical integer growth with arbitrarily slowly increasing triple multiplicities

Let F:[0,∞)→[0,∞) be nondecreasing, concave, unbounded, and F(u)=o(u). Put q(T)=exp(−F(log(1+T))). There is an infinite Sidon set B of positive integers satisfying, at every sufficiently large X,

    B(X) ≍ X^(1/3) q(X).

Every three-term equality on at most four of its sites is the trivial one. Let r(t) count unordered ordinary triples summing to t, and s(t) count the uncancelled signed rows ({a,b},c) with a+b−c=t, allowing a=b. The following conclusions hold simultaneously.

1. At every sufficiently large cutoff T, the fraction of actual ordinary rows with sum ≤T that have exactly one representation tends to one. The same holds for actual uncancelled signed rows with |t|≤T, counting competitors anywhere in B.
2. All r(t) and s(t) are finite. As |t|→∞, their maximum is at most

       (2/3+o(1)) log|t| / [log log|t| + 3F(log(1+|t|))].

3. B is a subset of the integer model in [NoDenseB3Extraction.md](NoDenseB3Extraction.md), so every genuine B₃ subset of B∩[1,X] has size at most X^(1/5+o(1)). Its inherited compact phase inequalities hold by domination. The cubic lower-density coefficient of B tends to zero.

Consequently, given *any* function G:ℕ→ℕ tending to infinity, there is one such B with B(X)=X^(1/3−o(1)) and r(t),s(t)≤G(|t|) at every integer t. In the other direction, given *any* real loss H(X)→∞, there is one such B with B(X)≫X^(1/3)/H(X) and both actual unique-row fractions tending to one. These two prescriptions on G and H are separate. For q(X) comparable to (log X)^(−b), any fixed b>0, the coefficient in front of log|t|/log log|t| is at most 2/[3(1+3b)].

## Thinning and shell estimates

Start with the fixed-power-jitter row A of [AlmostBoundedIntegerTripleFibres.md](AlmostBoundedIntegerTripleFibres.md) and [NearUniqueCriticalIntegerFibres.md](NearUniqueCriticalIntegerFibres.md). Its independent host C has shell scales R_j=4096^j, jitter R_j^(1−θ) with θ=1/100, and Fourier slack α=γ−1/3>0. The earlier deletions leave ≍R_j^(1/3) sites in every sufficiently large occupied shell and A(X)≍X^(1/3) everywhere. Thin all host sites with additional independent probabilities q(x), using the same coins on its subset A. Conditional on A there are ≍R_j^(1/3) q(R_j) retained sites per late shell almost surely by Bernoulli concentration. Indeed q is slowly varying: for every η>0 and all large u₂≥u₁ the secant slopes of F between u₁ and u₂ are at most η by concavity and F(u)=o(u). Consequently q(x)/q(y)≤C_η exp(η|log(1+x)−log(1+y)|). In particular q at constant multiples of X is comparable to q(X), and X^δ q(X)^a→∞ for every δ,a>0. Geometric shell summation gives the asserted counting rate for this thinned row prior to the final alterations.

In the independently thinned host the expected number of proper three-distinct candidate rows at each t, ordinary or signed, is at most

    C q(|t|)^3.                                                      (1)

For completeness, the original pre-thinning bound at fixed shell indices j≥k≥l and a fixed label t is at most C'·4096^(−α(j−l)). In obtaining this bound the three sites are distinct, so introducing their independent retention probabilities costs at most a product of the three shell suprema of q. Put b=j−l. In the separated-support case R_l/2≤|t|≤10R_j, each shell's q is at most C q(|t|)4096^(η(b+C)). For fixed t and b there are at most O((b+1)²) placements of the three indices. In the complementary case b≥θj−C and |t|≤10R_j. The q comparison costs at most C q(|t|)4096^(η(j+C)) per factor, while at fixed b there are again O_θ((b+1)²) placements irrespective of t, including t=0. Choose η with 3η/θ<α/2. Summing both geometric bounds gives (1).

## Maximum multiplicities

Let M≥1 be a constant adequate in (1). Write U=2+|t|, and choose k(t) as the least positive integer with

    [M q(|t|)^3]^k / k! ≤ U^(−2/3) q(|t|) (1+log U)^(−4).         (2)

The expected number of collections of k(t) proper rows at t with pairwise disjoint supports is at most the left side, for each of the two sign patterns. This follows by independence on disjoint supports, dropping the disjointness restriction in the resulting product of sums and dividing by k!. Mark the largest vertex of each such collection. If this vertex is in shell j then |t|≤10R_j. By (2) the expected number of marked vertices in that shell is at most a constant times

    Σ_(|t|≤10R_j) U^(−2/3) q(|t|) (1+log U)^(−4)
      ≪ R_j^(1/3) q(R_j) (1+log R_j)^(−4).

For the inequality, the small |t|≤sqrt(R_j) part is O(R_j^(1/6)), and the remaining dyadic sum uses the secant estimate with η<1/3. The normalized expectations are summable over j. Markov and Borel–Cantelli therefore give o(R_j^(1/3)q(R_j)) marked vertices almost surely. Delete those sites from the already thinned A. The retained growth persists.

Ordinary representatives in a Sidon row have disjoint supports after identifying identical multisets. In the original row A the proper uncancelled signed representatives at each t can be made disjoint by removing at most twenty of them, as proved in [the linked-pair argument](AlmostBoundedIntegerTripleFibres.md). Both properties pass to subsets. At most one additional row with a repeated positive site is possible at any ordinary or signed label by the four-site exclusion. The final multiplicities are accordingly at most k(t)+20, using a harmless extra unit if needed. Each entire original fibre is finite.

For the asymptotic evaluation in (2), put h=log U and z=(2/3)h/[log h+3F(h)]. Changing the argument of F from log(1+|t|) to h has a vanishing effect here. Since F(h)=o(h), z→∞. If F(h)=O(log h), then log z=log h+O(log log h). If F(h)/log h→∞, then both log z and log h are negligible compared with F(h). The same conclusion log z+3F(h)∼log h+3F(h) follows for arbitrary F by splitting the two ranges at any large constant multiple of log h. Stirling's logarithmic estimate for k! gives k(t)∼z, since the extra F(h)+O(log h) on the right logarithmic scale of (2) is o(h). The additive constant in the multiplicity bound is negligible.

## Unique labels at all sufficiently large endpoints

In the independently thinned host truncate all vertices at T^(11/10), and let M_t be the maximum size of a family of disjoint proper representatives. For either sign pattern the sum of (M_t−1)₊ over the appropriate output window has expected value O(Tq(T)^6) by (1), using (M_t−1)₊≤binom(M_t,2) and another geometric sum for the slowly varying factor. The variance bound O(T^(11/6)) in [NearUniqueCriticalIntegerFibres.md](NearUniqueCriticalIntegerFibres.md) remains valid: independent thinned-site probabilities are bounded by the original ones, the Lipschitz resampling bound on an individual coordinate is unchanged, and the bounds on moments of the other candidate vertices only decrease. Chebyshev along dyadic T makes the fluctuation o(Tq(T)^3) almost surely because q(T)=T^(−o(1)).

The original host bound for proper signed rows with a vertex larger than T^(11/10) and |t|≤T is O(T^(1−δ)) in expectation for some δ>0, allowing a smaller δ to absorb logs. It bounds their number in the thinned host too. Original linked-pair exceptional labels cost O(T^(2/3+3θ)) in expectation, and at most twenty supplementary proper rows per exceptional label in A. The ordinary and signed repeated-site contributions on A under the respective cutoff are O(T^(2/3)). These bounds from [the same proof](NearUniqueCriticalIntegerFibres.md) are likewise o(Tq(T)^3) almost surely along dyadic T, by Markov for the random terms. Thus the actual sum of positive excesses above one in the final B is o(Tq(T)^3), since q(T)^6=o(q(T)^3). Monotonicity and comparability of q at adjacent dyadic endpoints extend this to all T. Both true row-count denominators are ≫B(T/3)^3≫Tq(T)^3. At a multiply represented label, the number of participating rows is at most twice the excess above one, giving conclusion 1.

## Prescribing either the multiplicity envelope or the growth loss

For G(t)→∞ put G_*(u)=inf_(n≥floor(u)) G(n). Choose a positive, bounded nonincreasing function h(v) with h(v)→0, h(v)≥1/sqrt(1+v) and h(v)≥1/max(1,G_*(exp(v)/2)) for all v. For example take the maximum of the latter two functions. Its primitive F(v)=∫₀ᵛ h is increasing and concave, satisfies F(v)=o(v), and F(v)≥v h(v). Consequently the asymptotic multiplicity bound at t is eventually at most (2/9+o(1))G(|t|), with room to absorb constants. The remaining finitely many labels can all be emptied by deleting finitely many vertices, because every original ordinary and uncancelled signed fibre is finite. This yields the stated everywhere bound, including any small labels where G is zero.

For a prescribed density-loss function H(X)→∞, take a concave, increasing, unbounded F(v)=o(v) eventually below log H(exp(v)−1). To construct one, majorize the thresholds at which the running lower envelope exceeds n+2 by breakpoints v_n tending to infinity with increasing successive gaps tending to infinity, and interpolate the values F(v_n)=n linearly. Then q(X)≥H(X)^(−1) eventually, proving the growth claim.

These rows address diverging multiplicity envelopes and arbitrarily small relative density losses. The existence of an infinite genuine B₃ row with a positive cubic lower counting coefficient remains open.
