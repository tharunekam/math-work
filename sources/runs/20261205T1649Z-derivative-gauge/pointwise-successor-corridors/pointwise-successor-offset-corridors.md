# Pointwise exclusion of persistent bounded successor offsets

Let x be an interior real point where the ordinary totient-ratio distribution has finite positive derivative. For squarefree positive n with R_n=φ(n)/n>x, put e_n=φ(n)−xn, T_n=n/e_n, z_n=log T_n, r_n=log n/z_n, and U_n=(r_n+1/4)/(e_n z_n²). As in real-successor-prime-excess.md, write S_U(X) for the sum of U_n over T₀<T_n≤X and P⁺(n)≤T_n. In particular S_U(X) tends to infinity. All edges add a prime larger than every prime factor of the parent. Uniqueness of this ordered ancestry preserves every squarefree label.

The earlier worker note uniform-positive-chain-pruning.md (run 20261204T1832Z-resume/arithmetic, Git blob 136fab9a79a530bbcb22ce1cb7c142b1ac7912b8) proved compact-offset contraction for the raw weight 1/[e log²(2Q)] on [1/2,64] by parity, as well as exact unit-edge pruning. The first-return drift and real-centre addendum in the same run handle excursions for that raw potential. Here the state, eligibility cutoff and height weight are those of the later signed discrepancy S_U. The single-shell, separate upper-height and relative-defect results below use additional estimates.

Fix a compact interval I=[u,v] in (0,∞). Let M bound the sum of 1/(p−Q) over primes p with p−Q in I, uniformly for all sufficiently large real Q. Write S_{I,d}(X) for the original S_U sum restricted to terminal labels having at least d such successive final edges. Then, for every fixed positive integer d,

    limsup_(X→∞) S_{I,d}(X)/S_U(X) ≤ (M/4)^d.                         (1)

This controls arbitrary denominator heights. In particular if M<4 a proportion at least 1−M/4 of the original weight has its final offset outside I, and the proportion with d consecutive offsets inside I decreases exponentially. The estimate is pointwise in x. It bounds a portion of the actual discrete incoming weight. A signed excess of size S_U/200 can still be supplied by first entries or other components, even when long histories inside I have negligible weight.

## The one-generation bound and its iteration

On an edge A→Ap write T=T_A, Q=1+xT=φ(A)/e_A and δ=p−Q. The exact identities are

    e_Ap=e_A δ,             T_Ap=pT/δ=(x/δ)T²+[(1+δ)/δ]T.

For δ in I, z'=log T_Ap=2z+O_(x,I)(1) and log p=z+O_(x,I)(1). The parent-to-child quotient is

    U_Ap/U_A = (z/z')² δ⁻¹ [1/4+(r_A+log p/z)(z/z')]/[r_A+1/4].

Here T→∞. The finite-upper-density cylinder separation gives r_A≥1−o(1) whenever P⁺(A)≤T. For completeness, suppress all prime bits through T² according to the squarefree label A. The cylinder has mass V(T²)/φ(A)≫1/(A log T); a fixed fraction is within 1/T of R_A since the expected tail loss is O(T⁻²). Since R_A=x+1/T, upper density at x gives A≫T/log T. Hence r_A≥1−O(log log T/log T). On δ in I, P⁺(A)<p=1+xT+δ<T for large T because x<1. Uniformly in r_A≥1−o(1),

    [(r_A+1)/2+1/4]/[r_A+1/4] ≤ 1+o(1).

The bounded errors in log p/z and z/z' introduce a uniform o(1) even if r_A is unbounded, by division by r_A+1/4. Therefore the sum of U_Ap over all eligible children with δ in I is at most (M/4+o(1))U_A. Dropping ordering, any arithmetic lower cutoff and any upper terminal cutoff only enlarges this positive upper bound; one may keep them throughout.

For any ε>0 choose a common parent cutoff L beyond which this is ≤(M/4+ε)U_A and p<T. The relation T_Ap>T_A holds on all positive edges since R_Ap<R_A. Each starting label with T_A≥L is therefore in the original S_U(X) whenever it has a counted descendant below X. For each of the finitely many starting labels of accuracy T_A<L that can have a counted path, the first prime is bounded by 1+xL+v and its predecessors are all smaller. At fixed d the remaining compact-offset choices form a finite tree. Their total is O_(L,d)(1). Iterate the one-generation bound and sum each starting label once. Divide by S_U(X), take X→∞, then ε→0, to obtain (1). Terminals with fewer than d prime factors need no special redistribution in (1). For the one-step complementary assertion, n=1 is a fixed bounded exception.

## An exact finite prime bound

Take a squarefree wheel W. If an interval actually has an eligible prime p₀, take the least one. Every subsequent prime is p₀+t with 0≤t≤floor(v−u), and p₀−Q≥u. For p₀ above every prime divisor of W,

    sup_(large Q) Σ_(p−Q in I) 1/(p−Q) ≤ max_(gcd(r,W)=1) Σ_(0≤t≤v−u; gcd(r+t,W)=1) 1/(u+t),

where the displayed maximum itself is a permissible M. The attached checker uses integer upper rounding to millionths term by term. For long intervals it checks the first full period, then charges at most φ(W)/(lW) to period l≥1.

| I | W | Certified M at most | Output controlled |
|---|---:|---:|---|
| [1,63] | 30030 | 1.987800 | per-shell and cumulative |
| [3/4,11] | 30 | 1.959406 | per-shell and cumulative |
| [1/3,31] | 2310 | 3.962219 | cumulative |
| [1/2,1000] | 2310 | 3.645791 | cumulative |
| [1,524288] | 2310 | 3.971305 | cumulative |
| [1/4,524288] | 2310 | 7.125140 | cumulative upper-height sector |

The finite checks include 10,895 actual positive ordered Euler edges at four rational centres. They verify the defect identity and quadratic height recurrence by integer arithmetic. The analytic argument applies to irrational centres as well.

## Stronger transfer outside near-critical denominators

Write c=1/4 and W_A=1/(e_A z_A²), and let S_W(X) sum W_A over the same root-eligible labels as S_U. For fixed d and starts tending to infinite accuracy, uniformly over all terminal branches with offsets in I, write Δ=e_m/e_A. Iterating the quadratic recurrence gives z_m=2^d z_A+O_(x,I,d)(1), and log m=log A+z_m−z_A+log Δ, where |log Δ|=O_I(d). Therefore

    r_m=1+2^(−d)(r_A−1)+o_d(1+r_A).

The o_d is uniform in arbitrary r_A as the starting cutoff tends to infinity. Using Σ_desc1/Δ≤M^d and summing as before gives

    S_{I,d}(X) ≤ (M/8)^d S_U(X)
      +(1+c)[(M/4)^d−(M/8)^d] S_W(X)+o_d(S_U(X)).                   (3)

Indeed the leading factor before W_A/Δ is 4^(−d)[(1+c)(1−2^(−d))+2^(−d)(r_A+c)]. The fixed-d error vanishes after taking the cutoff to infinity following X→∞. The established raw total is S_W(X)∼x exp(γ)F′(x) log log X. Thus the improved threshold is 8 whenever S_W/S_U tends to zero along the horizons in question.

More directly, restrict the terminals to r_m≥1+ε for any fixed ε>0. Since z_m/z_A→2^d and log m−log A=z_m−z_A+O_I(d), the exact quantity (r_A−1)z_A equals (r_m−1)z_m−log Δ. It follows that

    limsup_(starting accuracy→∞) (r_m+c)/(r_A+c)
        ≤ 2^(−d)[1+(1+c)/ε].

This uniform inequality also handles sequences where r_m is unbounded. The resulting upper bound for the limsup fraction of the full S_U is [1+(1+c)/ε](M/8)^d, with the bracket independent of d. In particular [1/4,524288] has M≤7.125140, so a positive limiting fraction cannot be supported on increasingly long final runs in that range when the terminal denominator satisfies m≥T_m^(1+ε). The assertion is relative to the full S_U, not to a potentially much smaller high-denominator subtotal.

## Shell estimates and defect bands

The cumulative statement above uses the logarithm squared in the original U. One can also control an individual shell with a weaker numerical threshold. At H<T_m≤2H, consider the normalized sum Z=(log H)ΣU_m with m≤H^C. Put X₀=H^(1/2^d). On a compact-offset final run, all starts A satisfy T_A comparable to X₀ with constants independent of d whenever X₀ is sufficiently large. This follows by summing the bounded errors in z'=2z+O(1) with backwards coefficients 1/2,1/4,... . To justify applying that expansion throughout, the displayed quadratic recurrence bounds all d-step descendants of bounded T_A by exp(O(2^d)); hence such descendants cannot occur when X₀→∞. The first successor p is O(X₀), so P⁺(A)≤O(X₀). The disjoint squarefree cylinders with a common cutoff O(X₀²), the tail bound, and finite upper density at x give Σ_A 1/A≪log X₀/X₀. Thus Σ_A 1/e_A=Σ_AT_A/A≪log X₀. Since Σ_desc1/e_m≤M^d/e_A and Z≪_C(Σ1/e_m)/log H, this proves

    limsup_(H→∞) Z ≤ C_(x,I,C)(M/2)^d.                               (2)

The constant is independent of d. For the raw potential 1/(e_m log²T_m), (2) holds without a terminal height bound.

There is also a separate real pointwise bound if the d+1 consecutive defects, including the starting and ending ones, have ratio of largest to smallest ≤B for some B<7. Partition possible minima into geometric intervals [E,λE), choosing λ>1 with λB<7. Every such path lies in [E,λBE], and any starting defect belongs to only O_B(1) such bands. In a fixed band [a,b] with b<7a, the interval for successor primes has length (b−a)/e_A<6. Three primes beyond 3 span at least 6, so there are at most two children. A child that can itself branch must have defect ≤(b−a)/2, since different primes differ by at least 2. Two such children would have defects differing by at least 2e_A≥2a, while the available low interval has length (b−3a)/2<2a. Each branching node thus has at most one branching child. If N_d is the largest number of endpoints at depth d from any node, N_d≤N_(d−1)+N_(d−2), with N_0=1,N_1≤2. Thus N_d≪φ^d for φ=(1+√5)/2.

Here δ=e_child/e_parent lies in [1/(λB),λB], so the same uniform T estimates and simultaneous starting-cylinder bound hold. Within a fixed band 1/e_m≤λB/e_A. Finite overlap in E gives (2) with φ in place of M and a constant depending on B. This covers simultaneously all possible absolute defect magnitudes. At arbitrary height the corresponding cumulative limsup is at most C_B(φ/4)^d: for fixed d the uniform large-start comparisons give z_m/z_A→2^d and (r_m+1/4)/(r_A+1/4)≤1+o(1) along the d-step bounded-ratio path, while e_A/e_m≤λB. Apply the same finite-start truncation and overlap bound as before.

The growth estimate for b<7a is strict at the endpoint in its proof. At b=7a the three primes 11,13,17 already give diameter exactly 6. No conclusion for that endpoint is needed here.

## Parent-dependent thin ranges of growing offsets do not carry signed excess

A separate one-step observation applies even when δ grows with T. For each eligible parent choose any set J_A of positive integers and retain its genuine short edges having 2^i≤δ<2^(i+1) for i in J_A. No uniformity in the choice of J_A is required beyond

    lim_(L→∞) sup_(eligible A, T_A≥L) Σ_(i in J_A) 1/i = 0.          (4)

Only i meeting the actual short domain need be included. The retained discrete mass is o(S_U(X)) at the hypothetical positive derivative, with all denominator heights allowed. Indeed on δ≤T^(4/7) one has p comparable to T and z'=log(pT/δ)≥(10/7−o(1))z. Hence U_Ap/U_A≪_x1/δ uniformly in r_A≥0. In a fixed dyadic offset block the interval upper prime sieve gives O(2^i/i) primes uniformly in its location, so the row contributes O(U_A/i). For large T each contributing parent has P⁺(A)<p≤1+xT+T^(4/7)<T, and belongs to the original S_U(X). The bounded starting rows contribute O_L(1). Summation and (4) prove the claim. The continuous subintegral on the same edges is nonnegative. Removing these dyadic ranges from both sides of the discrete-minus-2.1-times-continuous signed discrepancy thus retains its (1/200−o(1))S_U lower bound.

For example, every parent may choose its own offset interval [D_A,D_A^(1+η_A)] with D_A→∞ and η_A→0 uniformly on eligible parent tails. The sum of 1/i over the intersecting dyads is O(η_A+1/log D_A). A uniformly bounded number of such arbitrarily located intervals per parent is also removable. This uses the same interval prime upper bound as w28-real-critical-short-parents.md. It sharpens its all-short harmonic row bound on thin chosen subsets. It leaves growing offsets whose dyadic indices have nonvanishing harmonic width, including extremely dispersed collections.

## Residual obstruction

The two tests measure different restrictions on the last d true prime factors. The first allows the defect to drift by factors exponential in d. The second allows occasional small edge ratios inside a fixed total defect range. Neither excludes substantial incoming weight with isolated extreme edges or rapidly changing defects. The original signed comparison also subtracts a continuous baseline; (1) and (2) compare positive discrete mass only. A positive finite derivative has not been ruled out.
