# Rounded dilation orbits have full measure and are topologically exceptional

Fix r≥2 and h≥2. Among ordered real slopes (λ₁,…,λ_r)∈(1,∞)^r the following two assertions hold.

* For Lebesgue-almost every tuple there is an integer M such that the set of all ordinary integer floors of λ₁^(M+n₁)λ₂^n₂⋯λ_r^nᵣ, with n_i≥0, is Bₕ. The rounded orbit is generated from one seed by commuting maps, and each differs from multiplication by its slope by at most max(1,λ_i).
* For a Baire-residual set of tuples there is no infinite integer Sidon set admitting even the first two slopes as bounded-error total self-dilations. In particular the set of tuples that admit a bounded-error Bₕ orbit is meagre despite having full Lebesgue measure.

The almost-everywhere statement holds for all finite h simultaneously if the starting M can depend on h. It requires no algebraicity or S-unit theorem.

## A uniform estimate for a sparse exponential polynomial

Write t_i=log λ_i and restrict to a compact box in the positive orthant with every coordinate between fixed constants 0<a<b. The logarithm change preserves Lebesgue-null sets locally. Merge identical exponent vectors and cancel zero coefficients in a nontrivial signed sum of at most 2h monomials. It suffices to study

    F(t)=Σ_(j=1)^s c_j exp(n_j·t),     1≤s≤2h,

with distinct n_j∈Z_≥0^r, nonzero integer coefficients |c_j|≤2h, and N=max_(j,i) n_(j,i). There are only O_(r,h)((1+N)^(2hr)) such patterns of height at most N. We show that the measure of |F|≤2h in the box decays exponentially in N up to a polynomial factor, uniformly in the pattern.

Take B=2N+1 and v=(1,B,…,B^(r−1))/B^(r−1) for N≥1. Then the numbers d_j=n_j·v are distinct by base-B uniqueness, their separations are at least B^(1−r), they are O_r(N), and the norm of v is bounded above and below independently of N. The directional derivatives of orders k=0,…,s−1 satisfy

    D_v^k F=Σ_j d_j^k c_j exp(n_j·t).

The inverse of this Vandermonde system has entries bounded by a fixed polynomial in 1+N: in a Lagrange interpolation polynomial the coefficients of ∏_(l≠j)(z−d_l) have polynomial size, and its denominator has magnitude at least B^((1−r)(s−1)). At every point of the box some n_j·t≥aN and |c_j|≥1. Therefore at least one of those derivatives has absolute value at least L_N=exp(aN)/(C(1+N)^C). The constants may depend on the box,r,h. If s=1 the polynomial itself is already large and there are no bad points for large N.

Slice the box by lines parallel to v, with parameter u in t=t₀+uv. On each line subdivide at the zeros of D_v^k F ± L_N/2 for 0≤k<s. A combination of l distinct real exponentials which is not identically zero has at most l−1 distinct real zeros: divide by the lowest exponential and apply Rolle's theorem to the derivative, inductively. The constant in each threshold equation adds at most one term. Identically zero threshold equations can be omitted: the corresponding derivative is identically of magnitude L_N/2 and cannot be the derivative witnessing the stronger L_N bound. This produces O_h(1) intervals, on each of which some fixed derivative has magnitude at least L_N/2 throughout.

If the derivative order is zero the bad sublevel set is empty for large N. If its order is k≥1, the one-dimensional sublevel set on this interval has length at most C_h L_N^(−1/k). For an elementary justification, from a set of length m on which |F|≤2h choose k+1 points separated consecutively by at least m/(2k+2), using quantiles or deleting short neighborhoods successively. Their kth divided difference is bounded in magnitude by C_h m^(−k), but equals F^(k)(ξ)/k! at some intermediate point. This gives the bound. Integrating over the slices, whose transverse projection has uniformly bounded measure and whose parameter has uniformly bounded speed, yields a box measure at most C_h L_N^(−1/(2h−1)) for all large N.

## Integer rounding and the full-measure conclusion

The sum of these measure bounds over N and all the polynomially many patterns converges. The first Borel–Cantelli lemma shows that for almost every parameter t, every nontrivial pattern of sufficiently large height has |F(t)|>2h. A countable collection of positive compact boxes covers all the parameters. Fix a good tuple and choose M larger than its finite height threshold. In the indicated orbit all exponent vectors have first coordinate at least M.

Equality between h sums of floors would give a signed real sum of absolute value less than 2h. If the two multisets of exponent vectors differ, cancel every identical pair. The remaining nonzero formal pattern has height at least M, a contradiction. The same argument with two terms shows that distinct exponent vectors give distinct floors. The original h-lists therefore agree up to permutation. Multiplying the underlying real value by λ_i now defines a single-valued commuting map on the floors. For any y≥0, |floor(λ_i y)−λ_i floor(y)|≤max(1,λ_i), giving the stated error.

There are only countably many h, so one can choose a common full-measure set of parameters on which each h has a suitable tail orbit. For each good tuple these examples have growth of order (log X)^r, by counting exponent vectors in the positive logarithmic simplex.

## Baire-residual obstruction

In the positive log-parameter orthant, for each j≥1 the union over p,q≥j of the open conditions

    |exp(p t₁)−exp(q t₂)|<1/j

is dense. Every open box meets a hyperplane p t₁=q t₂ with arbitrarily large p,q by density of the positive rationals. Intersect these open dense sets over j, and also exclude the countable collection of exact multiplicative-dependence hyperplanes. The resulting set is residual. On it there are distinct members of the two power rays with differences tending to zero and sizes tending to infinity.

If the two slopes acted by total bounded-error self-dilations on an infinite Sidon set, the tail conjugacy in ApproximateHomothetyGeneration.md would embed the orbit of a positive tail point c into the reals at bounded distance from its corresponding integer elements. It includes both c exp(p t₁) and c exp(q t₂) for every p,q. The preceding near coincidences would therefore give infinitely many distinct integer Sidon pairs with bounded positive gaps. ShortGapEndpoints.lean and the elementary uniqueness argument in the same note show this is impossible. Thus the residual set consists entirely of inadmissible tuples.

The conclusions concern a fixed finite family of maps and its polylogarithmic orbits. Neither measure nor category here is a statement about the set of solutions to the unrestricted cubic-density problem.
