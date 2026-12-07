# A positive proportion of bounded-height cores in unmarked, continuum-matched small-defect families

Fix 0<x<1. Put R_n=φ(n)/n, T_n=(R_n−x)^(-1)>0, Q_n=1+xT_n, h_n=log n/log T_n, V_j(n)=T_n h_n^j/[n(log T_n)^2], and U_n=V_1(n)+V_0(n)/4. All ordinary cores below are squarefree and eligible, P⁺(n)≤T_n. Write S_(0,H)(X) for the V_0 sum over these cores with h_n≤H, T_0<T_n≤X. The registered signed observable is the actual short-child weight D(X) minus 2.1 times its continuous last-prime model J(X), as in w28-net-signed-excess-after-smoothing.md. It has no Möbius sign. A distinct rank-parity identity is given at the end.

For every fixed height bound H, large-prime witness threshold η>0, polynomial terminal cutoff L>3, there is a single collection F of actual eligible terminals with the following properties.

* The last primes r<p are power-separated, r>sqrt(p) by a fixed power, and all preceding primes are <p^η. The true pair has 0<Δ=e_m/e_(m/(rp))≤p^(−c) and 0<v=p−Q_(m/p)≤1. The terminal time is ≤p^L, and its height h_m and the height log(m/rp)/log P⁺(m/rp) are bounded by fixed constants depending on the construction. These bounds can be much larger than H.
* Under bounded upper symmetric Euler density, if S_(0,H)(X)→∞, its actual U-weight D_F(X) and its matching unmarked continuous subintegral J_F(X) are each bounded above and below by fixed positive multiples of S_(0,H)(X). Moreover D_F(X)−J_F(X)=o(S_(0,H)(X)). Both use the same cutoff on the modeled or genuine terminal T≤X. Thus the sector has a definite negative contribution to D(X)−2.1J(X). At a candidate with finite positive derivative, deleting it strengthens the required net excess on the complement by at least c_(x,H,η,L) S_(0,H)(X)−o(S_(0,H)(X)). When the bounded-height pool has finite mass this assertion yields no growing lower bound.
* For comparable r,p, the same fixed-rank mechanism gives exactly one additional factor 1/log t at an anchor of time t. Integrating the unbalanced top primes independently removes that factor.
* The generated family is counted as a set of actual terminals. A bounded-to-one preliminary operation is taken only on the positive anchor mass, before cancellation. The matching prime/subintegral comparison takes place on disjoint families.

## One separated anchor and its multiscale product law

Let B be an eligible anchor with t=T_B→∞, h_B bounded and P⁺(B)≤t^(1−ε_0) with fixed ε_0>0. We first prove a uniform transfer at this anchor. Choose u_0=3/4 and

    Z=u_0/log(R_B/x) ∼ u_0 x t.

The first correcting prime q_0 lies in [Z,2Z]. There are s−1 further mandatory primes q_i in disjoint exponent intervals log q_i/log t∈G_i=(g_i,h_i), all in (1+d,1+b) for fixed 0<d<b<1/100. To avoid short boundary dyads, require each of these primes to lie in a complete dyadic interval contained in its stated band; the missing two endpoint dyads have harmonic mass O(1/log t). Optional primes, if used, consist of zero or precisely one in each fixed disjoint exponent interval above all G_i. Let α=log r/log t∈A, β=log p/log t∈B_p and λ=log T_m/log t∈Λ=(λ_0,λ_1), all positive open intervals. The parameters are chosen as follows.

Choose B_p=(β_0,β_1) far enough to the right that every mandatory and optional exponent is <ηβ_0. Take β_1/β_0 sufficiently close to 1 that some fixed θ has 1/β_0<θ<(1+d)/β_1, and 3β_1<Lβ_0. Put A=(α_0,α_1) with β_1/2<α_0<α_1<β_0, above all previous exponent bands. Pick 3β_1<λ_0<λ_1<Lβ_0. These choices precede selecting the fixed rank s; however many G_i are then needed can be put inside the given narrow positive-width band. Take s beyond the Fourier threshold below and also s>λ_1+2. The rank can be very large. All earlier primes except possibly those of the anchor have explicit ranks or distinct exponent bands. The anchor's largest prime is below q_0 by a fixed power for large t.

For an optional choice with occupied bands O, define Γ to be the list of exponent slots G_i and those occupied optional intervals. Each γ_i runs independently over its corresponding interval. Form m=B q_0 (∏ q_i)(∏ optional primes) r p. The per-anchor unsigned transfer has the asymptotic formula

    Σ_m V_j(m) / V_0(B)
       = ∫ [(h_B+1+Σγ_i+α+β)^j / λ^(j+2)]
             dλ (dα/α)(dβ/β) ∏(dγ_i/γ_i) + o(1).                    (1)

The integral ranges over the fixed intervals, and the error is uniform for bounded h_B and all eligible separated B. Formula (1) also holds with the last prime p replaced by its full real integral dp/log p and with R_(np)=R_n(1−1/p), product np, for the real candidate. Every integral has positive finite value for j=0,1. The formula holds for each fixed j; j=0,1 suffice for the registered observable. Endpoint conventions have the same limits.

### Local density used by the transfer

At fixed true dyads [Z_i,2Z_i) of the s−1 mandatory higher primes, use normalized harmonic weights 1/q and set Y=Σ_(i=0)^(s−1) Z l(q_i), l(q)=−log(1−1/q). For the first prime use the same normalized harmonic measure on [Z,2Z]. Uniformly over these dyads, over u=u_0+o(1), and over Z^(−D_0)≤τ≤o(1), every one-sided interval [u,u+τ] has probability

    τ [(u_0 log 2)^(−1) + o(1)]                                     (2)

for any preset D_0>λ_1+2, after taking s sufficiently large depending on D_0. Replacing the shift by any of the fixed optional and top prime losses changes u by o(1), uniformly, since those primes exceed t by a fixed power. The q_i occur on disjoint exponent ranges. No prime from the anchor occurs in any correcting interval.

Here are details for the lower as well as the upper estimate in (2). In the normalized Y variable cut the Fourier transform at R=Z^(a/2), a=1/10, by a smooth compact cutoff χ(ξ/R) equal to one on [−R,R], with χ(0)=1. For the first, harmonic-weighted prime measure ν_0 the convolution with R χ-check(R·) converges uniformly on compact interior subintervals of (1/2,1) to 1/(u log 2). In fact partition [Z,2Z] into blocks of length l_0^(3/4) starting at l_0≈Z. The unconditional short-interval PNT gives relative error o(1) uniformly for the count of each full block, and 1/p varies by relative O(Z^(−1/4)). The partial boundary block has mass O(Z^(−1/4)). Freeze the normalized phase coordinate Z l(p) at a block endpoint. Its variation is O(Z^(−1/4)); since the derivative of the convolution kernel is O(R²), the freezing error is O(R² Z^(−1/4))=o(1), including O(R Z^(−1/4)) from the boundary. The sum of absolute kernel values times normalized lengths is O(1), by the same freezing comparison with the bounded-density integral and the integrability of the Schwartz kernel. The block PNT relative errors therefore give o(1) after convolution. Replacing Z l(Zz) by 1/z costs O(R²/Z). Continuous harmonic probability dz/(z log 2) then gives the asserted interior limit by the approximate identity. The other mandatory coordinates have total normalized shifts O_s(t^(−d)), deterministically. Convolving also with a compactly supported smooth interval test at width τ retains the claimed low-frequency limit.

For R≤|ξ|≤Z^(D_0+2) the scaled frequency of q↦Z_i l(q) is |ξ|Z/Z_i. Since Z_i≤Z^(1+2b) for all large Z, this is at least a fixed positive power of Z_i (a/2−2b>0) and at most Z_i^(D_0+3); for the first coordinate use Z_i=Z. The large-frequency prime bound in polynomial-witness-free-prime-blocks.md gives O(Z^(−c)) for each transform, with fixed c>0. Partial summation from unity to 1/q uses the bounds on all partial dyadic intervals and the full-dyad normalization ≍1/log Z_i. Choose s c>D_0+3. The full intermediate integral, including the bounded multiplier 1−χ, is o(1). The remaining Fourier tail above Z^(D_0+2) is o(1) for every smooth test at widths τ≥Z^(−D_0), by rapid decay; choose its decay exponent >D_0+3. Thus the expected smooth test divided by τ tends uniformly to its integral times 1/(u_0 log 2). Fixed smooth compact majorants and minorants of the closed or open unit interval, with their integrals tending to one, prove (2). This is a local limit theorem on the required shrinking intervals. It invokes the unconditional prime exponential sum and short-interval theorems proved or cited in the companion polynomial paper.

### Summing all scales and removing the logarithmic loss

The unnormalized harmonic mass of the q_0 interval is (log 2+o(1))/log Z by the PNT. Condition on fixed optional primes, r,p and on dyads for the higher mandatory marks. For terminal distance v=R_m−x in an interval [a',b'] within [t^(−λ_1),t^(−λ_0)], the Y-window has exact width Z log((x+b')/(x+a')). Its location equals u_0+o(1), uniformly. For the real last candidate the same statement is exact. Consequently on bounded-ratio distance intervals with relative width bounded below by a fixed positive constant, (2) gives unnormalized harmonic mass in the q_0 coordinate and normalized mass in the other mandatory coordinates equal to

    (1+o(1)) [t/log t] (b'−a').

Indeed Z/(u_0 x)=1/[x log(R_B/x)]∼t. The errors are uniform across all complete inner dyads and all fixed external prime positions or continuous candidates. For such a hit q_0 derives from a normalized value u_0+o(1) and hence q_0∼xt. The other positions have log weights represented by their dyadic endpoints with normalized exponent error O(1/log t).

To insert V_j, partition the terminal-distance interval into bins of fixed ratio 1+ε (the last partial bin is covered by a full bin). Majorize and minorize the smooth polynomial factors at the bin endpoints; their relative error is O_j(ε)+o(1) for bounded h_B, uniformly since the height numerator is bounded away from zero. The endpoint bin contributes O_ε(1/log t) after normalization by V_0(B). The underlying integral is

    (t/[B log t]) ∫ (h_B+1+Σγ_i+α+β)^j
                 dv/[v (log(1/v))² λ^j],    λ=log(1/v)/log t.

The substitution |dv|/v=(log t)dλ gives the normalized integrand in (1). Relative errors from (2) remain o(1) when summing over the O(log t) bins, since they are uniform and applied to positive main masses. After t→∞ let ε→0. PNT/Mertens gives weak convergence of each harmonic measure Σ_(q:t^a<q<t^b) q^(−1)δ_(log q/log t) to dγ/γ on its exponent interval, including when full boundary dyads have been discarded. Summing the higher mandatory marks, optional marks and both top prime ranges now proves (1). For the real last prime the substitution dp/(p log p)=dβ/β yields exactly the same measure; all preceding estimates were uniform in real p. Bounded h_B enters only polynomially, so this argument also applies to a varying family of anchors without taking a subsequence.

For the comparable alternative, take p in its same exponent band and c p≤r≤c' p with fixed 0<c<c'<1. Uniform PNT gives Σ_(c p≤r≤c'p)1/r∼log(c'/c)/log p. In (1) replace the two independent top integrations by

    [log(c'/c)/log t] ∫_(β∈B_p) dβ/β²,     α=β in the integrand.

The preceding uniform positive local equivalence can be summed against this smaller positive top measure with relative o(1) accuracy. The same replacement works for real p. Thus the per-anchor mass of this comparable version is Θ(V_0(B)/log t). For the independent unbalanced ranges the per-anchor mass is Θ(V_0(B)).

### Exact relation to the short edges

For a positive true or modeled terminal m=A p with r=P⁺(A), R_m=x+1/T_m and T_m in its prescribed range imply T_A∼p/x. The offset is exactly p−Q_A=pT_A/T_m>0 and is O(p²/T_m)=o(1), hence in the short regime. The parent satisfies r≤T_A for all large t. With e_A=A/T_A the lower-cutoff product equals e_A(p−Q_A)=Ap/T_m≫t^c. Indeed the s mandatory primes alone contribute log product ≥(s−o(1))log t, while λ_1<s−2. Thus both the discrete and the continuous subfamilies satisfy the arithmetic bound a_x/[e_A log(4AT_A)] required at a derivative candidate. The pair identity Δ=rp(y−1)/(xT_m+y), y=rp/(r+p−1)≈r gives Δ≈r²p/T_m≪p^(−c), and r²/p grows by a fixed power. The same arguments show all earlier primes <p^η and give both terminal height bounds. If the exceptional congruence r|(p−1) is discarded in the unbalanced discrete case the leading constant is unchanged: at fixed r, bounding p in its residue class by all integers gives harmonic weight O((log t)/r+t^(−β_0)) throughout its exponent interval. The local density estimates are uniform in that choice. No integral mass lies on the corresponding discrete points.

The family from all separated anchors is disjoint and recognizable for both last-coordinate models. From the terminal, retain its largest candidate p and use the fixed threshold p^θ: it exceeds every prime of B and q_0, and is below all higher mandatory, optional and top primes. After deleting everything over that threshold, the largest remaining prime is precisely q_0 by the power gap in P⁺(B). Delete it to recover B uniquely. This also works when the designated last p is real, since the smaller-support factors stay integral. Recovered B determines t and thus all slot memberships. Different choices of optional occupied bands give disjoint actual terminals and disjoint model pieces.

## Getting separated anchors from the entire bounded-height pool

Let C be any original positive eligible core, t_0=T_C→∞ and h_C≤H, with no restriction on P⁺(C) apart from eligibility. Choose 1<u<v<5/4 fixed and form B=Cq with t_0^u<T_B<t_0^v. The exact change of variables

    T_B = t_0 q/(q−Q_C),     q = Q_C T_B/(T_B−t_0)

gives q∼xt_0 and q−Q_C≈t_0^(2−z) where z=log T_B/log t_0∈[u,v]. The admissible offset lengths range between positive multiples of t_0^(2−v) and t_0^(2−u), with 2−v>3/4. The short-interval PNT at exponent 3/4 and partial summation therefore give, uniformly in C,

    Σ_q V_0(Cq) = (1+o(1)) V_0(C) ∫_u^v dz/z².                       (3)

Explicitly V_0(Cq)=t_0/[C(q−Q_C)(log T_B)^2]. Partition the positive offsets into bins of ratio 1+ε, giving uniform prime count (1+o(1))length/log t_0 by concatenating intervals of length q^(3/4) (the relative leftover is o(1) since 2−v>3/4). Replacing each sum by its integral, discarding at most one endpoint bin at a normalized cost O_ε(1/log t_0) and sending ε→0 gives (3), since −d(q−Q_C)/(q−Q_C)=(1+o(1))dT_B/T_B. At most O_H(1) primes in the indicated range already divide C, by its height bound; excluding them costs o(V_0(C)) because every offset ≫t_0^(2−v). No ordering between q and P⁺(C) is needed at this preliminary stage.

Every such B is eligible with P⁺(B)≤O_x(t_0)≤T_B^(1−ε_0) for a fixed ε_0>0, and h_B≤(H+2)/u. Given B, any possible removed q is ≫_x T_B^(1/v), while log B≤(H+2)log T_B/u. Hence B has only O_(x,H,u,v)(1) possible predecessors. Take the set E of distinct B so produced. Upper and lower positivity in (3), with this bounded multiplicity, give

    c S_(0,H)(Y^(1/v))−O(1) ≤ Σ_(B∈E,T_B≤Y) V_0(B)
                          ≤ C [1+S_(0,H)(Y^(1/u))].                  (4)

This bounded multiplicity is used before the per-anchor signed comparison. That comparison uses the unique decoding above.

For every full anchor (1) gives D_F(B)−J_F(B)=o(V_0(B)), J_F(B)≈V_0(B), with U=V_1+V_0/4, and constants uniform in its bounded height. At horizon X every B with T_B≤X^(1/λ_1) contributes its full family; a clipped anchor must have X^(1/λ_1)<T_B≤X^(1/λ_0). The clipped actual and model weights are bounded by their full positive weights. Under bounded upper symmetric Euler density, on each Y≤T<2Y the reciprocal hit-mass bound Σ1/n≪log Y/Y for eligible cores implies ΣV_0(n)≪1/log Y. Consequently any fixed power interval [X^a,X^b], 0<a<b fixed, costs O(1) in zeroth moment; the same holds at bounded height for U. All clipped anchors together therefore cost O(1), and every fixed power replacement of the horizon in (4) costs O(1) in S_(0,H). If that pool diverges, summing the uniform per-anchor estimate establishes the claimed orientation of the actual signed discrepancy. Specifically for some k>0,

    D_rest(X)−2.1J_rest(X) ≥ (1/200−o(1))S_U(X)
                               + k S_(0,H)(X)−o(S_(0,H)(X))

at a hypothetical finite positive derivative. Here J_F uses only true matching subintervals of the originally untruncated J and all its selected terminal times are ≤X. The result quantifies a portion of the bounded-height residual and allows both the smallest pair offsets and zero earlier marks above the prescribed threshold. It does not give an upper bound on the discrepancy of the complementary terminals.

## Independent rank-parity calculation

If a Möbius sign μ(m) is separately inserted, each originally mandatory prime flips the sign of its anchor. Prescribe exactly two independent optional bands (a_i,b_i) with log(b_i/a_i)=1, suitably separated from the higher mandatory bands and the two top bands; the other parameters can always be placed around them as above. For each band permit zero or one prime. Its contribution to the limiting signed integral is the linear operator f(y)↦f(y)−∫_(a_i)^(b_i) f(y+γ)dγ/γ, where y=h_B+1+Σ_(mandatory)γ+α+β. It annihilates constants and lowers the degree of every polynomial by at least one. The two independent operators therefore annihilate 1 and y, even before integrating the remaining coordinates. Formula (1) gives Σ_(m from B) μ(m)V_j(m)=o(V_0(B)) for j=0,1. The unsigned sums retain positive multiples of V_0(B). More generally j+1 unit-mass optional bands cancel every polynomial moment through degree j. A single band cancels the zeroth term and leaves a nonzero signed first term, since ∫γ dγ/γ=b_i−a_i>0.

These are unmarked statements because the same deletion rule recovers B across all optional occupancies. They give a direct obstruction to imposing a constant rank-sign bias on these polynomial, bounded-height, witness-free examples. The registered D−2.1J conclusion above follows from replacing the last prime by its continuous measure, independently of this parity experiment.
