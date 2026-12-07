# Polynomial-size witness-free approximants, and a signed fixed-rank block from each true core

Let 0<x<1, let R_D=φ(D)/D for squarefree D, let T_D=1/(R_D−x) on the positive side, let e_D=D(R_D−x), and let Q_D=1+xT_D. For m=Brp the actual two-prime defect is Δ=e_m/e_B=rp−Q_B(r+p−1). Write l(u)=−log(1−1/u). This paper proves a covering estimate using a fixed number of large primes, a polynomial-size counterexample to witness forcing, and an injective lower and upper comparison of genuine terminal weights. All constants can depend on fixed parameters. No randomness assumption about primes is used.

## A local prime convolution down to every fixed negative power

Fix D>0. For every sufficiently large fixed integer s (depending only on D) partition [1,2] into s nonoverlapping adjacent intervals I_i of equal length (use half-open intervals to fix endpoints). Let Z→∞, take one prime p_i∈Z I_i per interval, and set w=Σ_i Z l(p_i). Each coordinate is assigned its normalized counting probability on these primes. The pushforward of uniform measure on I_i under z↦1/z has a bounded density with support [1/sup I_i,1/inf I_i]. Denote the s-fold convolution density by g_s. Its support has length exactly 1/2 by telescoping. It is continuous, and strictly positive in its interior (take each single-coordinate value at the same strictly interior fraction between its endpoints). For each fixed nonnegative smooth kernel Φ compactly supported on the real line, as Z→∞

    E [τ^(-1) Φ((u−w)/τ)] = g_s(u) ∫Φ + o(1)                        (1)

uniformly in u∈R and Z^(−D)≤τ≤o(1); equivalently the upper endpoint may be any quantity tending to zero. The result persists after deleting O(log² Z) designated primes from each interval. For a one-sided interval of width τ on any fixed compact interior subinterval there are consequently ≍_s τ Z^s/(log Z)^s tuples. Use a smooth bump supported strictly inside the unit interval for the lower bound and a smooth majorant of its closed interval for the upper. The products are squarefree and the ordering by intervals makes the tuples unique.

### Fourier bounds for one coordinate

Use e(u)=exp(2πiu) and F_Z(t)=Z l(t). For each one of the finitely many fixed intervals I⊂[1,2], let S_I(ξ) be the normalized sum of e(ξF_Z(p)) over its primes. Fix a=1/10. Uniformly for |ξ|≤Z^a,

    S_I(ξ)=|I|^(−1) ∫_I e(ξ/z) dz + o(1).                           (2)

To see this partition ZI into blocks starting at t≈Z of length t^(3/4) (discard the last incomplete block). The short-interval prime number theorem gives π(t+t^(3/4))−π(t)=(1+o(1))t^(3/4)/log Z uniformly in these t. It also bounds the discarded block by O(Z^(3/4)/log Z). The phase varies by O(|ξ|Z^(−1/4)) per block. Finally F_Z(Zz)=1/z+O(1/Z) uniformly, so the claimed uniform additive error follows. The continuous integral is O_I(1/(1+|ξ|)) by one integration by parts.

Also

    ∫_(−Z^a)^(Z^a) |S_I(ξ)|² dξ ≪_I 1.                              (3)

Indeed an interval of F_Z(p) values of length 1/R, R=Z^a, corresponds inside ZI to a p interval of length O(Z/R) by the derivative bounds. Covering by the above short intervals gives normalized prime mass O_I(1/R). Majorize the frequency indicator by a constant times (1−|ξ|/(2R))_+. Its inverse transform is bounded by O(R/(1+R²y²)). Summing successive 1/R-spaced shells about any support point proves (3). Deleting O(log² Z) primes preserves both bounds, either directly or by renormalizing the restricted measure.

For any M>a there exists c=c(M)>0 independent of the fixed I such that

    sup_(Z^a≤|ξ|≤Z^M) |S_I(ξ)| ≪_(M,I) Z^(−c).                       (4)

Here are the derivative and prime-sum details. The classical kth derivative estimate for a phase on a subinterval of length ≤U with λ≤|f^(k)|≤Aλ, k≥2, fixed A, is

    |Σ e(f)| ≪_(k,A) U λ^(1/(2^k−2))
                    + U^(1−2^(2−k)) λ^(−1/(2^k−2)).                 (5)

Changing sign and translating the interval are legitimate. If U≥Z^(1/5), U≪Z, Z^b≤F≤C Z^M for a fixed b>0, and |f^(k)|≈_k F/U^k for every fixed k, one obtains O(U Z^(−c')) for some c'=c'(M,b)>0. Write α=log F/log U and take k=max(2,ceil(α+1/2)). The first normalized term gains a fixed power of U since k−α≥1/2. For k=2 the second gains U^(−α/2); for k≥3, k−α≤3/2 and 2^(2−k)(2^k−2)≥3, so it too gains a fixed power. Both α and k range in a compact bounded set and α is bounded away from zero. Since the exponents of U in (5) are nonnegative, the same upper bound works for any truncated subinterval of a dyadic block on which derivative sizes are computed at U. Constants may be enlarged for bounded values of Z.

Apply Vaughan's identity to ΣΛ(n)e(ξF_Z(n)) on ZI, keeping the product interval cutoff, with the two splitting parameters ⌊Z^(1/4)⌋. The type I outer variable m is at most Z^(1/2), with standard coefficients bounded by τ(m)log(2Z), and the inner variable n has length scale U≈Z/m. Its unweighted phase f(n)=ξ F_Z(mn) has |f^(k)|≈_k |ξ|/U^k uniformly on a dyad, from the absolutely convergent series

    F_Z(y)= Z Σ_(h≥1) y^(−h)/h.

The h=1 term supplies a lower bound and the remaining differentiated series is bounded by a constant times that term for fixed k and Z→∞. Partial summation handles the inner logarithm when present. Formula (5) and Σ_(m≤Z)τ(m)/m≪log² Z give a power saving in the original Z sum.

In each type II dyad m≈U, n≈V, UV≈Z and U,V≫Z^(1/4), after adjusting endpoints by absolute factors; either variable may be used for Cauchy. The coefficients are O_η(Z^η) for every η>0, by the divisor bound. Cauchy in m, followed by squaring the inner n sum, leaves m intervals cut by both products mn_i∈ZI. For n_1≠n_2, the kth derivative with respect to m of ξ(F_Z(mn_1)−F_Z(mn_2)) has magnitude

    ≍_k (|ξ| |n_1−n_2|/V) U^(−k).

This holds by the same positive series: all differences n_1^(−h)−n_2^(−h) have the same sign; the h=1 difference is ≍|n_1−n_2|/V² and each higher difference is O(h |n_1−n_2| (min n_i)^(−h−1)). For |n_1−n_2|>VZ^(−a/2) the effective F meets (5) with b=a/2. The remaining O(V+V²Z^(−a/2)) pairs, including the diagonal, use the trivial bound O(U). Hence each bilinear block squared is

    ≪_η Z^(4η)(UV)² [V^(−1)+Z^(−a/2)+Z^(−c')].

Choose η small, sum O(log² Z) dyads and remove prime powers (cost O(Z^(1/2)log² Z)). Partial summation from log p to unweighted primes uses the same bounds on all truncated product intervals. Normalization by ≍_I Z/log Z proves (4), and O(log² Z) deletions change it by O_I(log³ Z/Z).

For reference (5) is equation (1) in D. R. Heath-Brown, A new kth derivative estimate for exponential sums via Vinogradov's mean value, Proc. Steklov Inst. Math. 296 (2017), 88–103, doi:10.1134/S0371968517010071. The classical Vaughan identity and the short-interval PNT for θ>7/12 are recorded with proofs in A. V. Kumchev, The distribution of prime numbers, §5 and Chapter 5, https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf . The short-interval statement is also formula (1.1) and its introductory attribution in D. Bazzanella, Arch. Math. 91 (2008), 131–135, doi:10.1007/s00013-008-2617-9.

### Completing the Fourier inversion

Choose M=D+2. Inverting against Φ gives integrand e(±uξ) times the product of the s coordinate transforms and the rapidly decreasing factor Φ-hat(τξ). On |ξ|>Z^M the integral tends to zero uniformly for τ≥Z^(−D) because Φ-hat is Schwartz; choose its decay exponent >D+3. On Z^a≤|ξ|≤Z^M, use (4) in every coordinate and take s>(M+1)/c(M). On T≤|ξ|≤Z^a, apply Cauchy to two factors with (3), bounding the rest by (C_s/T+o(1))^(s−2) by (2). For fixed s this tends to zero on sending T→∞ after taking the large-Z upper limit. The limiting product of the continuous transforms is integrable and has the same tail property. On compact frequencies (2) and τ→0 give convergence in L¹; the unit-modulus translation factor makes it uniform in u. This proves (1). The squarefree construction, interval endpoints and one-sided kernels require no boundary correction.

## Polynomial-size mesh at any fixed compact target

For any 0<a_0≤b_0<∞, any M_0>0 and all large Y, uniformly for v∈[a_0,b_0], there is a squarefree B with

    P⁺(B)≈Y,      log B ≪_(M_0,a_0,b_0) log Y,
    0≤v−Σ_(p|B) l(p) ≤Y^(−M_0).                                     (6)

Moreover one coarse factor C=Y^O(1) and one fixed rank s yield ≍τ Z^s/log^s Z fine completions in a window of width τ/Z, for Z=Y/1000 and Z^(−D)≤τ→0.

Choose D>M_0+1, s as above, and let u_0 be an interior point one quarter of the way across the support of g_s. Coarsely approximate v−u_0/Z from below using primes ≤Y. Here are details guaranteeing polynomial product size. Fix a sufficiently large constant N_0; pass through primes in increasing order, adding l(p) whenever it does not exceed the current nonnegative residual. Stop this preliminary stage at the first skipped prime ≥N_0, or earlier at exact equality. Such index is bounded uniformly in v because the sum of l(p) diverges while v≤b_0. If at equality the coarse phase is already complete. Otherwise the residual t is less than l(p) at this skipped prime, and no prime past p has yet been used. For t>16/Y take the least prime l(q)≤t, i.e. the first q≥(1−exp(−t))^(−1). The 3/4 short-interval PNT gives q=t^(−1)+O(t^(−3/4)), and the new residual is ≤C t^(5/4) by the mean value theorem. Once N_0 is large, the new inverse threshold exceeds q, so every added prime is new and the search remains increasing. Stop at equality or t≤16/Y; each q is <Y/4 for large Y. The positive values of log(1/t) before a step grow by a factor at least 6/5 once small t is reached. The last such logarithm is O(log Y), so Σ log q=O(log Y) and at most O(log log Y) adaptive primes are used. The finite initial factors only change the constant in C.

The residual from v after this coarse product is (u_0+e)/Z with 0≤e≤16/1000. This remains in a compact interior interval since the full support width is 1/2. Forbid all coarse primes in the fine prime sums and apply (1) with a one-sided bump at this residual. Take τ≤Z Y^(−M_0) tending to zero with τ≥Z^(−D) (one may always shrink below 1/log Y). Then the s fine primes produce (6). Every B has a prime ≍Y, and s is fixed. This proves bounded log B/log P⁺(B), independently of initial target placement.

Fix L>3 and 0<δ<1. For every sufficiently large preselected comparable prime pair κP≤r<p=P, put Y=P^δ and use target

    v=−log[(x+P^(−L))/((1−1/r)(1−1/p))].

It stays in a compact subinterval of (0,∞) for this fixed centre. Taking M_0>L/δ makes R_(Brp)=x+(1+o(1))P^(−L) and T_(Brp)=(1+o(1))P^L. As e_B=e_m/Δ, or from the inverse identity with y=rp/(r+p−1),

    Δ=rp(y−1)/(xT_m+y) ≍ P^(3−L).

All preceding factors are ≤P^δ and h=log B/log P⁺(B) is bounded. This works at every fixed real x, including rational centres; the prescribed pair can be chosen generic and arbitrarily close. It therefore reaches the bounded-relative-height part of the zero-witness residual left open by the absolute large-core estimate.

## Signed fixed-rank transfer from every eligible core

Fix κ>1 and L>3, j≥0 fixed. For each positive squarefree core C with t=T_C large and P⁺(C)≤t, put P=t^κ. Take r∈[P,5P/4], p∈[3P/2,7P/4] prime. Their ratio is bounded and r<p<2r, so r does not divide p−1 for large odd r. Select

    Z=u_0/log(R_C/x) ∼ u_0 x t.

Take s beyond the Fourier threshold for some D>κ L+2 and also large enough that u_0 x>3; indeed u_0≥s/2. Then Z>2t, each added fine prime in [Z,2Z] is new, and these s primes precede r,p for all large t. Choose the one-prime-per-interval tuples for which

    x+P^(−L) ≤ R_(C p_1...p_s r p) ≤ x+2 P^(−L).

These are exactly a w interval of length Z log[(x+2P^(−L))/(x+P^(−L))] ≍_x ZP^(−L), at centre u_0+O_x(Z/P+ZP^(−L)), in the interior uniformly over r,p. Formula (1) at this width gives ≍(ZP^(−L)) Z^s/(log Z)^s tuples per pair. All fine products are comparable with Z^s up to constants depending on s. Each terminal has T_m∈[P^L/2,P^L], Δ≍P^(3−L) and P⁺(m)≤T_m. All preceding primes are O_x(t)=O_x(P^(1/κ)). The prime number theorem gives ≍P²/log² P pairs. Since

    V_j(m)=T_m (log m/log T_m)^j / [m (log T_m)^2],

the total positive weight of these distinct terminals from C is bounded above and below by positive constant multiples of

    t (1+log C/log t)^j / [C (log t)^(s+4)].                         (7)

Indeed log m/log T_m is comparable with 1+log C/log t, uniformly also when C is exceptionally large. Every squarefree terminal determines C by deleting its s+2 largest prime factors. Its signed Möbius factor is (−1)^s μ(C); (7) applies equally to the magnitude of the sum from that one core. Across different cores no terminal is counted twice. Summing the positive estimate over C with t≤X^(1/(κ L)) gives a genuine, uniformly cut off lower bound for eligible m at horizon X. A selected terminal with T_m≤X has t≤(2X)^(1/(κ L)), giving the corresponding ambient upper horizon. For j=0 the gain relative to V_0(C) is exactly of order (log t)^(−s−2); this construction alone does not control cancellation between cores of opposite signs or obtain a fixed positive fraction of the full mass. The constants and the fixed, potentially large rank depend on the stated exponents, centre and j.
