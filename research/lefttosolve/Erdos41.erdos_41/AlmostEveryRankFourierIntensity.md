# Diffuse Fourier intensity at almost every rank time

Let a_(n,1),…,a_(n,n) be distinct integers of any B₃ set, in any order. They may depend arbitrarily on n. Let θ and an auxiliary circular phase U be independent and uniform, with |U|=1. Define the partial sum process Z_n(t)=U n^(-1/2) Σ_(i≤nt)e(a_(n,i)θ), with linear interpolation. Multiplying by U leaves the entire intensity path unchanged. In every continuous weak path limit Z and for Lebesgue-almost every t in (0,1], **the probability law of Y_t=|Z(t)|²/t has no atoms**. The null set may depend on the path law.

There is a uniform finite consequence. Fix 0<a<b≤1. For every B₃ array as above, abbreviate F_k=Σ_(i≤k)e(a_(n,i)θ), and let Q_k(η)=sup_x P(| |F_k|²/k − x |≤η). Then

    lim_(η↓0) limsup_(n→∞) sup_(B₃ arrays) (1/n) Σ_(an≤k≤bn) Q_k(η)=0.

In particular a moving target value chosen separately at each rank cannot capture a fixed positive fraction of angles at a positive proportion of ranks in any fixed multiplicative window, as its intensity tolerance tends to zero. The statement is uniform over the physical heights and over the origins of consecutive rank blocks. A fixed small array already has an atomless trigonometric value distribution by analyticity; that elementary observation alone supplies no uniform conclusion as the array varies. Here even the conditional limiting angle distribution at almost every rank time is diffuse.

## Fourth moments, increments, and a Hilbert space

We use normalized uniform measure in θ,U. Pair-sum uniqueness gives E|Z(t)|²=t, E|Z(t)|⁴=2t², and E|Z(s)|²|Z(t)|²=st+s² for 0<s≤t. For a block increment X=Z(v)−Z(u), length δ=v−u, one has E|X|²=δ, E|X|⁴=2δ², E|X|⁶≤6δ³. For disjoint increments X_i,X_j of lengths δ_i,δ_j,

    E|X_i|²|X_j|²=δ_iδ_j,    E[X_i² conjugate(X_j²)]=0.

These statements follow first for the finite rows by expanding and integrating integer characters. In a fourth moment exactly the two diagonal pairings contribute, with repeated indices counted only once. Disjoint pair-square blocks in the last identity cannot have any equality between their pair sums. An h=3 unordered triple contributes at most six ordered representatives, giving the sixth bound also for arbitrary consecutive increments. The fourth bounds give tightness of the interpolated paths by the usual fourth-moment continuity criterion. For intervals shorter than a grid cell, piecewise linear interpolation gives the same fourth bound up to an absolute constant. Thus endpoints converge jointly along a subsequence, their fourth moments converge by uniform sixth bounds, and Fatou gives the limiting sixth estimate.

In the real Hilbert space of square-integrable angle-path functions the centered variables Y_s−1 and Y_t−1 have inner product s/t for s≤t, and norm one. For any increasing finite time list t₀,…,t_K in a fixed compact subinterval of (0,1], let r_i=t_(i−1)/t_i, δ_i=t_i−t_(i−1), and form the innovations

    V_i = [Y_(t_i)−1−r_i(Y_(t_(i−1))−1)]/sqrt(1−r_i²).

These real variables are exactly orthonormal: each numerator is perpendicular to all prior centered variables and has squared norm 1−r_i². Their L³ norms are bounded by an absolute constant. Indeed W_t=Z(t)/√t has L⁶ norm ≤6^(1/6). For q=1−s/t, ||W_t−W_s||₆≤6^(1/6)(√q+1−√(1−q))≤2·6^(1/6)√q. Hölder gives ||Y_t−Y_s||₃≤4·6^(1/3)√q. Adding q(Y_s−1) and dividing by √(1−r²) gives ||V_i||₃≤11.

## Conditional quadratic variation on a short time interval

For any event A in the common probability space, including one defined in terms of the first value of the path, and w=t_K−t₀, one has

    K⁻¹ Σ_i E[1_A V_i²] = E[1_A Y_(t₀)] + O_a(√w+K^(-1/2)),

when t₀≥a>0. There is no lower bound on individual δ_i. To prove the estimate put X_i=Z(t_i)−Z(t_(i−1)). Multiplying out the numerator shows

    V_i=[2 Re(conj Z(t_(i−1)) X_i)+|X_i|²−δ_i]/sqrt(δ_i(t_i+t_(i−1))).

In L² replace this by L_i=2 Re(conj Z(t₀) X_i)/sqrt(2t₀δ_i), at cost O_a(√w). For the first term use the fourth bounds and Hölder on [Z(t_(i−1))−Z(t₀)]X_i; the centered square costs O_a(√δ_i); the smooth scalar denominator changes by a relative O_a(w). Hence the error in the normalized average of the squares against any event is O_a(√w).

By the disjoint fourth identities, the L² norm of K⁻¹Σ_i(|X_i|²/δ_i−1) is 1/√K, and that of K⁻¹Σ_i X_i²/δ_i is √(2/K). Expanding L_i² and applying Cauchy–Schwarz to these two sums against 1_A|Z(t₀)|²/t₀ and 1_A conjugate(Z(t₀))²/t₀ gives the claim. The corresponding complex increments D_i=X_i/√δ_i also obey K⁻¹Σ E[1_A|D_i|²]=P(A)+O(K^(-1/2)), directly from the first of these squared-increment bounds.

## Positive atoms

Assume positive atoms occur on a positive Lebesgue measure set of times. By countable selection there are β,c>0 and a>0 such that on a positive-measure subset of [a,1] one of the atoms has mass ≥β and location ≥c. For any sufficiently small fixed ε>0, restrict to a positive-measure subset on which this atom lies in a fixed compact inner interval J⊂(0,∞), inside a larger interval I with dist(J,Iᶜ)>0, and the rest of the measure in I has mass ≤ε. To justify this selection, each atom has arbitrarily small such rational interval neighborhoods by continuity from above. A countable cover gives common rational intervals. The mass of the largest atom in a compact interval is a measurable function of the law (indeed upper semicontinuous for weak convergence). Taking ε<β/2 makes the selected atom in I unambiguous.

Choose K+1 distinct increasing times t₀,…,t_K in that subset in an interval of arbitrarily small width w, possible for every fixed K. At t_j denote the atom by y_j and put A={Y_(t₀)=y₀}. It has probability at least β. Uniformly for j, on A the chance of missing the selected atom at time t_j is at most ε+O_(a,I,J)(w): either Y_(t_j) is in I outside its atom, or it has traveled at least dist(J,Iᶜ) since t₀. The latter probability follows from ||Y_(t_j)−Y_(t₀)||²=2(1−t₀/t_j).

Consequently, on A except on a set of mass p≤2ε+O(w), each V_i is one deterministic number c_i determined by the two adjacent atom locations. As soon as p≤β/2 we have |c_i|³≤2·11³/β from the uniform L³ bound. It follows that

    E[1_A(V_i−c_i)²] ≤ 2·11² p^(1/3) + 2(2·11³/β)^(2/3) p.

Bessel's inequality for the orthonormal V_i gives Σ_i |E[1_A V_i]|²/P(A)≤1. The restricted variance about the best constant is no larger than the variance about c_i; hence K⁻¹Σ_i E[1_A V_i²] is bounded by 1/K plus the last error. Conversely the conditional quadratic variation formula bounds it below by cβ−O_a(√w+K^(-1/2)). First choose ε small in terms of β,c, then K sufficiently large, then w sufficiently small. These bounds contradict each other.

## Zero atoms

If zero has mass ≥β on a positive-measure set of times, for each ε>0 restrict to a common positive-measure subset with P(0<Y_t<g)≤ε for some fixed g>0. Put A={Y_(t₀)=0} with times in this subset. As above, each neighboring endpoint on A misses zero with probability at most ε+O_(a,g)(w). The complex increment D_i=X_i/√δ_i vanishes whenever both endpoints are zero. Since E|D_i|⁴=2, its restricted second moment is at most √(2p), with p the probability on A that one endpoint misses. The complex conditional quadratic variation average must approach P(A)≥β. Choosing ε small, K large and w small proves the contradiction.

## Returning to finite rank windows

If the uniform finite conclusion failed, choose arrays and η_n↓0 along a counterexample subsequence and take a continuous path limit. For every fixed t with an atomless limiting scalar law, |F_⌊nt⌋|²/⌊nt⌋ converges in law to Y_t. The concentration function at radii η_n then tends to zero: centers escaping to infinity lose mass by tightness; any bounded subsequence has a converging subsubsequence, and a positive retained mass would give its limit an atom. This applies at almost every t in [a,b]. Integrating the bounded concentration functions and comparing the floor-rank integral with the sum gives dominated convergence, contradicting the assumed positive average.

The conditional quadratic variation here uses neither a martingale filtration nor a stochastic differential equation. The result controls typical rank-time one-point laws. It does not rule out an exceptional individual time, does not establish an absolutely continuous density of the intensity, and does not settle the unrestricted cubic problem.

