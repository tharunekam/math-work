# Stationary tangent laws: singularity without any periodicity assumption

This extends the exact-dilation arguments in [LogPeriodicLimits.md](LogPeriodicLimits.md) and [Multiscale.md](Multiscale.md). It requires no log-periodic profile, convergence of the counting quotient, or regular spacing. It is a necessary condition for a counterexample to the root, not a proof of the root.

## Statement

Suppose an infinite integer B3 set has positive lower cubic density. Let K be the set of all vague subsequential limits, as T tends to infinity through positive real values, of
\[
 \mu_T=T^{-1/3}\sum_{a\in A}\delta_{a/T}.
\]
Fix any b>1 and define the normalized dilation S by (Sμ)(E)=b^{-1/3}μ(bE). Then K is a nonempty compact metrizable space, S is a homeomorphism of K, and invariant Borel probability laws on K exist. For **every** such invariant law Π, for Π-almost every μ:

* μ is singular with respect to Lebesgue measure;
* μ is mutually singular with both μ*μ and μ*~μ, where ~μ is reflection about zero;
* on every compact interval J contained in (0,infinity), μ restricted to J has finite critical 2/3-energy.

The energy assertion is actually integrable over Π, for each fixed J. In particular, a positive lower cubic density counterexample has a recurrent, singular tangent with these properties, even if none of its tangents is exactly periodically scaled.

## Compactness and the common signed capacity

The lower-density hypothesis and the elementary triple count give constants c,C>0 such that cX^(1/3) ≤ # (A∩[0,X]) ≤ CX^(1/3) for all sufficiently large X. Inclusion of zero does not affect these estimates. Every sequence T tending to infinity has a vaguely convergent subsequence by the resulting uniform local mass bounds. For clarity, K is the intersection of the nested compact closures of {μ_T : T≥n} in the space of locally finite positive measures with its vague topology. These closures are compact by the same bounds (on any fixed compact interval the mass is bounded uniformly for T≥1). The topology on them is metrizable. Passing to a limit using continuous cutoffs supported in [0,2x] and equal to one on [0,x], and cutoffs supported in [0,x] equal to one on [0,x/2], gives constants c0,C0>0 independent of μ in K such that
\[
 c_0 x^{1/3}\le\mu([0,x])\le C_0 x^{1/3}\qquad(x>0).
\]
The upper bound implies zero mass at zero. In fact no atom is possible anywhere, by the signed capacity below applied to triples of the atom. The identity Sμ_T=μ_{bT}, and continuity of scaling and its inverse in the vague topology, give S(K)=K. A weak subsequential limit of the probability laws M^{-1}∑_{j=0}^{M-1}δ_{S^jμ} on compact K is S-invariant: the integrals of any continuous test function under its translate differ by at most twice the supremum norm divided by M.

For every μ in K and bounded open real interval U, the previously established signed counting argument gives
\[
 \mu^{\otimes3}\{x+y-z\in U\}\le 2|U|. \tag{1}
\]
Indeed, for z distinct from x,y, uniqueness of unordered triples in A implies at most two ordered signed representations of each integer. On any fixed scaled compact window the discarded diagonals are O(T^(2/3)) triples and vanish after division by T. Product vague convergence on compact windows and the open-set lower bound give (1), first on [0,R)^3 and then by monotone convergence as R increases. This proof of (1) uses the original integer B3 property, not a claimed uniqueness property of the tangent itself.

## The annealed critical cross-energy bound

Let I=[u,v] with 0<u≤v<bu, and R>0. For r>0 write
\[
 Q_r(\mu)=\mu^{\otimes3}
 \{0\le x,z\le R,\ y\in I,\ |x+y-z|<r\}.
\]
The y-ranges b^k I for k≥1 are pairwise disjoint. For each μ, dilation of the three coordinates gives, exactly,
\[
 \sum_{k=1}^{L} b^k Q_{b^{-k}}(S^k\mu)
 =\sum_{k=1}^{L}\mu^{\otimes3}
 \{x,z\in[0,b^kR],\ y\in b^kI,\ |x+y-z|<1\}
 \le4. \tag{2}
\]
The last bound is (1) on (-1,1). All displayed functionals are nonnegative Borel functions of μ (integrals of bounded Borel kernels on compact windows; approximate first with continuous functions and use the monotone class theorem). Integrate (2) against Π. Invariance gives
\[
 \int_K\sum_{k\ge1} b^k Q_{b^{-k}}(\mu)\,d\Pi(\mu)\le4. \tag{3}
\]
Tonelli and the geometric sum show that, almost surely, the integral of 1/|x+y-z| over the same compact restrictions and |x+y-z|<b^{-1} is finite. Indeed for 0<d<b^{-1}, the sum of b^k over k≥1 with d<b^{-k} is at least 1/(bd); at d=0 the sum is infinite. Thus its expected value is at most 4b. Countably many rational endpoints u,v and integer R suffice, since these intervals cover the positive half-line. This step is the difference from assuming exact homogeneity: invariance of the **law** cancels the dilation at each k, even though no individual measure need be fixed by S.

## Consequences of the cross-energy estimate

For a measure satisfying all the countable estimates, let α=μ restricted to [0,R], β=μ restricted to I, and γ=μ restricted to [0,R]. The estimate is the near-diagonal exponent-one cross-energy between α*β and γ. If these two finite measures both dominated a nonzero finite measure λ, their cross-energy would dominate the corresponding near-diagonal self-energy of λ. Such a finite self-energy is impossible: take a bounded interval containing positive λ-mass, divide it into O(1/r) intervals of length less than r, and apply Cauchy-Schwarz to their masses. This gives (λ⊗λ){|s-t|<r}≥cλ r at all small r. Each term b^k (λ⊗λ){|s-t|<b^-k} is bounded below away from zero; the same geometric-kernel comparison forces divergence. Two finite measures that are not mutually singular have a nonzero common dominated measure, by taking the minimum of their densities with respect to their sum. Therefore α*β and γ are mutually singular. By the same argument after rewriting x+y-z=x-(z-y), the reflected difference measure γ*~β is mutually singular with α. Countable decompositions, taking integer R arbitrarily large and rational I covering (0,infinity), now give both assertions for μ itself. The pair-sum convolution is locally finite since its factors are supported on the half-line. The pair-difference convolution is also locally finite: use x in [0,1] in (1) to bound all pairs y,z with |y-z|<H, dividing by μ([0,1])≥c0.

There cannot be an absolutely continuous component of μ. Otherwise on one rational I as above there is a nonzero bounded nonnegative density g, supported on I, with μ≥g(t)dt. Its autocorrelation h(s)=∫g(t)g(t+s)dt is continuous and h(0)>0 by L² translation continuity. Hence h≥η>0 on [-2ε,2ε] for some ε>0; choose ε<b^-1/2. For each x∈[0,ε], the signed expression x+y-z can approach zero while y,z are integrated against g. More explicitly,
\[
 \int_{|x+y-z|<\epsilon}\frac{g(y)g(z)}{|x+y-z|}\,dy\,dz
 =\int_{|s|<\epsilon}\frac{h(x-s)}{|s|}\,ds=\infty .
\]
Choose integer R containing I and [0,ε]. Since μ([0,ε])≥c0 ε^(1/3)>0, Tonelli contradicts the finite cross-energy. This argument excludes an AC component without requiring μ itself to have an AC component at arbitrarily small scales.

## Pair-energy bound

For the same I define P_r(μ)=(μ|_I)^{⊗2}{|y-z|<r}. This time scale only the y,z coordinates. By (1), with x∈[0,1] and |y-z|<1, the total available signed capacity is at most 8 (using (-2,2)). The disjoint y-ranges give
\[
 c_0\sum_{k=1}^{L}b^{2k/3}P_{b^{-k}}(S^k\mu)\le8.
\]
Integrating as above gives ∫∑_{k≥1} b^{2k/3}P_{b^-k}(μ)dΠ≤8/c0. Geometric comparison at exponent 2/3 and the uniform compact mass bound control the full energy on I, including distances at least b^-1. To extend to any fixed compact J⊂(0,infinity), cover J by finitely many interiors of rational intervals I of endpoint ratio less than b. A Lebesgue number for this finite cover ensures that each pair of sufficiently close points of J lies together in one such I; all remaining pairs have bounded energy kernel. This proves integrability for each J and almost-sure finiteness simultaneously by a countable exhaustion.

Poincaré recurrence for the invariant probability on compact metrizable K shows that almost every tangent returns arbitrarily close to itself along a sequence of positive iterates of S. Intersect that full-measure set with the proved restrictions. This gives the claimed recurrent tangent.

## Remaining obstacle

The stationary law may be concentrated on singular measures whose shell supports have dimension greater than 2/3 and are separated from their pair sums. The earlier explicit continuum countermodel (linked in Multiscale.md) is exactly log-periodic and hence itself produces a stationary point mass for its period; its existence prevents treating the above necessary conditions as a contradiction. The new argument removes the assumed periodicity for *typical invariant tangents*, not for every individual tangent. An additional discrete multiscale obstruction is needed to rule out these singular stationary laws as limits of exact integer B3 sets. No new Lean formalization of the measure-theoretic argument or root checker verdict is claimed here.
