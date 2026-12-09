# Jittered dilation: log-free metric moments and prescribed spectral-null avoidance

Written proof; not a pinned Lean result and not a solution of Erdős 41. This complements RoundedMixedMomentDistribution.md and MixedOrderTensorRecurrence.md. Independent, bounded per-site jitter removes the growing Fourier smoothing loss in the former, and gives a spectral normalization unavailable from pointwise modular equidistribution alone.

## One actual transformed row, with the original arbitrary cubic budget preserved up to 3+delta

Let A=(a_i) be any increasing nonnegative ordinary integer B3 row. Fix rational 0<delta<=1, put eta=delta/12, choose a single alpha uniformly in [3+delta/2,3+3delta/4], and independently choose U_i uniformly in [0,eta]. Set b_i=floor(alpha a_i+U_i). All choices, including endpoints, give a strictly increasing ordinary B3 row. Indeed b_i-alpha a_i lies in (-1,eta]; the difference of two sums of three such errors has absolute value <3(1+eta)<alpha. Equality of rounded triple sums forces equality of original integer triple sums, then equality of their multisets. Strict increase follows from the same error bound and alpha>3. For a_i>=1, b_i<=(3+delta)a_i; if a_i=0 then b_i=0. Thus a hypothetical counterexample at price D gives an actual transformed counterexample at price (3+delta)D. Unlike independent changes of the slope, the same alpha is used at all ranks and across all observations. Even rounded sums from different jitter realizations cannot coincide unless their underlying original triple multisets coincide, when alpha is held fixed.

Write e(x)=exp(2 pi i x), and take -1/2<=t<=1/2, t!=0. For a deterministic finite set I of s ranks, put S_I(t)=sum_{i in I} e(t b_i). There is a constant C_delta, independent of the row, I and t, such that

    ||S_I(t)||_{L^6(alpha,U)} <= C_delta sqrt(s) |t|^(-1/6).       (1)

This has no log s loss. The proof is as follows. For x real,

    E_U e(t floor(x+U)) = e(tx) h_t(x),
    h_t(x) = eta^(-1) integral_0^eta e(tu)e(-t {x+u}) du.

The continuous periodic h_t has absolutely summable Fourier coefficients
    c_k(t) = [integral_0^1 e(-(t+k)v) dv]
             [eta^(-1) integral_0^eta e((t+k)u) du].
In particular |c_k(t)| <= min(1,1/(pi |t+k|)) min(1,1/(pi eta |t+k|)).
For k!=0 their sum is bounded by O(1+log(1/eta)), independent of t and s; |c_0|<=1. These identities follow by changing variables on the circle, not by a truncated Fourier approximation depending on s.

The true B3 sixth moment of the unrounded s-site polynomial is at most 6s^3 on a full period. The slope interval has length ell=delta/4. For every nonzero real c, covering the interval of c alpha by full periods yields
    ||sum_{i in I} e(c alpha a_i)||_6^6 <= 6s^3 (1+1/(ell |c|)).
Apply Minkowski to the conditional mean of S_I using the Fourier expansion of h_t; all k!=0 have |t+k|>=1/2. The resulting norm is O_delta(sqrt(s)|t|^(-1/6)). Conditional on alpha, the centered summands are independent, bounded by 2, and have mean zero. On expanding the sixth absolute moment of their sum, any term with a singly occurring index vanishes. At most three distinct indices remain; at most 6^6 s^3 such terms, each of magnitude <=64, suffice as a uniform upper bound. Minkowski now proves (1). No assertion of independence of the original integer character phases is used.

For arbitrary intervals I inside the first N ranks there is also
    ||max_I |S_I(t)||_6 <= C'_delta sqrt(N)|t|^(-1/6).             (2)
Pad to the next dyadic length with zeros and decompose every prefix into at most one dyadic block per length. At the level of 2^j blocks, the L6 norm of their maximum is <=C_delta sqrt(N) 2^(-j/3)|t|^(-1/6), by (1) and sum of sixth powers. Sum the geometric series, then express an interval as the difference of two prefixes. The same argument works for deterministic nonconsecutive masks with size <=N. It does not give a bound for arbitrary subsets adaptively chosen after seeing the phases.

## Improved simultaneous modular mixed moments

Use the notation P, M, N and R(r) of RoundedMixedMomentDistribution.md. All signs and all moving rank intervals, with 1<=k<=6 and 1<=q<=N^3, can be handled on one probability-one event by (2), Holder and cyclic inversion. For frequency u/q, u!=0, the L^(6/k) norm of the maximum product of k sums is <=C_delta,k sqrt(P) (q/min(u,q-u))^(k/6). The q-average is bounded uniformly for k<6, and is O(log(2q)) for k=6. For cyclic Parseval (k<=3), apply Minkowski in L^(3/k) to the squared product average; the corresponding norm of the root mean square is <=C_delta,k sqrt(P) times 1 if k<=2 and sqrt(log(2q)) if k=3. Here the root mean square is the l2 norm over all q cells of R(r)-M/q, not divided by sqrt(q).

For completeness, at dyadic horizon 2^v bin all k endpoints and the modulus q into dyadic groups. For each choice of k endpoint bins and one modulus group Q<=q<2Q, Markov with exponent p=6/k and a union over at most Q moduli has failure probability O((v+1)^(-k-3)) at threshold sqrt(P) Q^(1/p) (v+1)^((k+3)/p), with the just-described endpoint log factors included. There are O((v+1)^(k+1)) groups; their total is summable in v. Borel-Cantelli and a finite adjustment of the random constant give, simultaneously,

    max_r |R(r)-M/q| << sqrt(P) q^(k/6) (log(2N))^B_k,
    B_k = k(k+3)/6 + 1_{k=6},
    (sum_r |R(r)-M/q|^2)^(1/2) << sqrt(P) q^(k/6) (log(2N))^C_k,
    C_k = k(k+3)/6 + (1/2) 1_{k=3},   k<=3.

The constants depend on the chosen realization and delta. The power ranges of the earlier deterministic-floor argument are unchanged; the logarithmic losses strictly improve. For example comparable three-slot blocks have pointwise discrepancy O(n^(3/2) q^(1/2) log^3 n), and l2 discrepancy O(n^(3/2) q^(1/2) log^(7/2) n). The latter gives relative rms error o(1) for q=o(n^(3/2)/log^(7/2)n). The actual labels of disjoint role pools remain injective for k<=3.

## Spectral-null avoidance on one infinite rounded row

Suppose now a_i<=D i^3. Fix in advance ANY countable collection of Lebesgue-null Borel sets in the circle away from zero. Split each set into countably many pieces separated from zero and enumerate these pieces as K_l. Also fix any countable family of sequences of deterministic three-role rank pools I_{j,r,n} contained in [1,n], pairwise disjoint for each j,n, with signs sigma_{j,r}=+/-1. Pool size may be arbitrary, although a fixed positive lower rank fraction gives nontrivial stationary recurrence. Define finite positive spectral measures

    mu_{j,n}(dt) = n^(-3) | product_{r=1}^3 S_{I_{j,r,n}}(sigma_{j,r} t) |^2 dt.

Also include the ordered ordinary sixth-moment measures n^(-3)|S_[1,n](t)|^6 dt. These have total mass <=6, by true B3 and disjoint-role injectivity. By the arithmetic-geometric mean inequality on the three sixth powers, (1) proves the uniform estimate
    E mu_{j,n}(U) <= C_delta^6 integral_U |t|^(-1) dt              (3)
for every Borel U off zero, independent of n and the deterministic pools. This is an averaged spectral measure statement, stronger than pointwise control of fixed residue characters.

For almost EVERY choice of alpha and ALL jitters (in particular there exists ONE such actual row), there is a common infinite subsequence n_v along which every one of these spectral measures converges weakly, with every limiting measure assigning zero mass to every K_l. Indeed, for each j,l,k>=1 choose a small open neighborhood U_{j,l,k} of K_l, separated from zero, whose integral in (3) is so small that E mu_{j,n}(U_{j,l,k}) <=2^(-j-l-2k-10) for every n. Outer regularity gives these neighborhoods even for nonclosed K_l. By Markov and a countable union bound, for each n the event that ALL the inequalities mu_{j,n}(U_{j,l,k}) <=2^(-k) hold has probability at least 3/4. The limsup of these events has probability at least 3/4, by continuity from above of probabilities of tail unions. Intersect it with the probability-one event for the modular bounds. On one such realization take the infinitely many good n, and diagonal weak compactness of the bounded measures on the circle gives a common subsequence. Portmanteau for the open neighborhoods shows that their limiting masses are <=2^(-k), hence mu_j(K_l)=0. No exchange of supremum over n with expectation is needed. To obtain the almost-everywhere assertion, repeat this construction with the expectation thresholds multiplied by 2^(-h) for h=1,2,...; each resulting measurable limsup event has probability at least 1-2^(-h), and every realization in their union admits a common subsequence with the claimed avoidance. The union has probability one.

In particular include every nonzero rational frequency as a singleton K_l. The resulting genuine B3 row has common limiting spectral measures with NO nonprincipal rational atoms, even when the original parent and the observations have arbitrary physical oscillation. Any predetermined null Borel set can replace these rational points. In particular, given any fixed singular finite measure on the circle, its null carrier off zero can be avoided; thus the new limit measures are mutually singular to its nonprincipal singular part on that carrier (the new measures assign it zero mass). There is no conclusion that each limit is atomless away from zero: the locations of remaining atoms can depend on the slope and realization. Nor is there a conclusion for all subsequences or adaptively chosen non-Cartesian record restrictions.

The same conclusion holds for the ordinary *unordered multiset* triple-label spectral measures, scaled by n^(-3). Indeed their polynomial is H_3=(S^3+3S S(2t)+2S(3t))/6. Distinct ordinary multiset sums are injective. The difference H_3-S^3/6 is supported on at most n^2+n distinct integer labels, with bounded coefficients: repeated triple labels are unique by B3. Its L2 norm is O(n), whereas ||S^3||_2=O(n^(3/2)). The total variation of the difference between n^(-3)|H_3|^2 dt and (36 n^3)^(-1)|S|^6 dt is O(n^(-1/2)) by Cauchy-Schwarz. Thus the limiting measures are just the corresponding fixed rescalings.

## Consequence for actual recurrence at every prescribed periodic class

For any such triple-label pool with all three role sizes >=c n, its label set L_n has |L_n|>=c^3 n^3 and diameter O_delta,D(n^3). The measure above is exactly the spectral measure with Fourier coefficient n^(-3)|L_n intersect (L_n+d)|. This remains true for the unordered label family. A fixed arc of radius gamma/n^3 around zero carries mass >=gamma c^6 for a sufficiently small gamma depending on D, delta: after removing the phase of one extreme label, all summands have real part >=1/2 there. Consequently every limiting measure has a strictly positive atom at zero. Denote its mass by m_j. The weak limit g_j(d) of actual normalized autocorrelations is its Fourier coefficient. For each FIXED integer modulus q>=1 and residue r,

    lim_{T->infty} T^(-1) sum_{k=1}^T g_j(qk+r) = m_j.

This follows by dominated convergence of finite geometric character averages; only q-torsion frequencies contribute, and all nonzero such atoms were excluded. Since 0<=g_j(d)<=1 for disjoint-role labels, a positive fraction of offsets in each fixed periodic class have g_j(d)>=m_j/2 (and hence large actual label comparisons eventually on the common subsequence for each fixed such offset). The same holds for unordered labels, with an appropriate constant. This eliminates a periodic obstruction in a common spectral model without requiring any rational residue phase colours. For external native shifts, the previously checked exact six-distinct cancellation in MixedOrderTensorRecurrence.md still applies, but the present recurrence does not force a good shift to be native. Irrational atomic components, growing-modulus tests at the critical physical scale, and the pair-label native zero-cell obstruction remain. No unrestricted contradiction or genuine infinite construction is obtained.

## Regression scope

The companion exact integer checker exercises the full jitter outcome support on small genuine rows, including distinct jitter realizations at one slope, exact rational noise probabilities, conditional independent role convolution and the ordinary repeated-label polynomial correction. It also bounds the centered sixth noise moment at the fourth-root character using Gaussian integer arithmetic. These finite checks do not verify the analytic limit arguments or a Lean kernel result.
