# A spatial prime sieve for the unsoftened critical successor sum

Write μ for the distribution of the ordinary totient ratio product with independent prime bits of means 1/p. For squarefree m put R_m=φ(m)/m. At a real centre x<R_m set T_m=(R_m−x)⁻¹ and

    U_m(x) = [log(m)/log(T_m)+1/4] T_m/[m(log T_m)²].

Fix a finite height exponent C>0. At H=2^j let Z_{j,η}(x) be log(H) times the sum of the genuine U_m(x) for all squarefree m≥2 satisfying

    H < T_m ≤ 2H,   m≤H^C,   H^(1/2−η)≤P⁺(m)≤H^(1/2+η).             (1)

Every parent is included with its true multiplicity. In particular for m=Ap, R_A>x and δ=p−R_A/(R_A−x) are positive, with T_m=pT_A/δ. The shell test absorbs the true 1/δ exactly. No lower cutoff on δ and no replacement of δ by δ^s are used.

Let E be the set of interior points of finite upper symmetric μ-density, i.e. sup_(0<r<r₀) μ([x−r,x+r])/r<∞ for some r₀. Suppose x∈E and

    inf_(η>0) limsup_(J→∞) [1/log J] Σ_(j≤J) Z_{j,η}(x)/j > 0.       (2)

For every fixed A≥0 the set of all such x has zero Hausdorff measure with gauge

    g_A(r)=r (log(1/r))^A.                                           (3)

The positive threshold, C, and the density constants can vary with x by countable unions (increase C to an integer). Condition (2) is necessary if the shrinking square-root exponent layer at bounded terminal height carries a positive share on the log-log scale, including a positive share of the net signed excess there. The theorem concerns that source of excess. It leaves open an individual centre in the exceptional set and other sources of excess.

There is also a strict dimension result when c√H≤P⁺(m)≤d√H for fixed 0<c<d. For each uniform finite-density class, fixed C,c,d, and fixed positive lower threshold for the limsup in (2) with this band, the corresponding set has Hausdorff dimension strictly below one. A countable union of these classes need not have a uniform dimension gap.

## Uniform density classes and the exact terminal weight

Restrict to x∈[a,1−a] satisfying μ([x−r,x+r])≤K r for every 0<r<1/K, with fixed 0<a<1/2 and K≥1; write E_K for this class. All constants below may depend on a,K,C. Use half-open dyadic cells, and allow closed endpoints when counting candidate ratios. On the terminal shell,

    (log H) U_m(x) ≤ C₁ H/(m log H).

The bound uses m≤H^C only in the logarithmic numerator. The cylinder with all prime bits through H² given by the squarefree pattern m has probability V(H²)/φ(m), V(y)=∏_(p≤y)(1−1/p)≍1/log y. Distinct m with P⁺(m)≤H² give disjoint cylinders. The independent loss in the remaining product is at most Σ_(q>H²) B_q/q, of expected value ≤Σ_(l>H²)l⁻²≪H⁻². A fraction ≥1/2 of each cylinder lies within 1/H of R_m for H large. Thus all terminal labels in (1) at x∈E_K satisfy Σ_m 1/m ≪ log H/H. In particular

    0 ≤ Z_{j,η}(x) ≤ M                                                (4)

with M uniform for η≤1/32 and all sufficiently large j. Finite initial j have no effect on (2).

For a fine cell I of length h=1/H define a measurable constant envelope on I by

    G_j(I) = C₁ H/(log H) · Σ 1/m,

where the sum uses the m height and prime conditions in (1) and R_m in the interval extending I by h to the left and 2h to the right. This dominates Z_{j,η} everywhere in I. Each fixed ratio is counted on at most six fine cells. For a threshold τ>0 mark a fine cell when it contains some E_K point with Z_{j,η}≥τ. Let A_j be the union of the marked cells. Then 1_(A_j)≤G_j/τ. The union is finite and needs no measurable-selection assumption.

## Uniform prime dilution on an interval containing a candidate

Take θ=1/8 and 0<η≤1/32. Let I₀ be a dyadic interval at level m_j=floor((1−θ)j), so its length L lies between H^(−1+θ) and 2H^(−1+θ). If I₀ misses E_K, it contains no marked fine cells. Otherwise fix any x₀∈I₀∩E_K. For each dyadic prime block [P,2P) intersecting [H^(1/2−η),H^(1/2+η)], every relevant m factors uniquely as m=A p with P⁺(A)<p. Its parent ordinate satisfies

    |R_A−x₀|≪ L+1/P ≪ 1/P,    R_A≥a/2.

Indeed R_A=R_m/(1−1/p) and R_m lies within 2h of I₀. With common cutoff (2P)², the disjoint parent cylinders have probabilities V((2P)²)/φ(A). Their independent tail loses at most 1/P with probability ≥1/2. Applying the upper-density bound at x₀ yields

    Σ_(distinct possible A) 1/A ≪ (log P)/P.                         (5)

This includes every parent, even if many parents give the same possible successor integer. The argument uses only the ordinary totient-ratio law and uniform upper density at the one point x₀.

For a fixed parent the real function p↦R_A(1−1/p) has derivative at least a/(8P²) on [P,2P]. The possible p lie within one interval of length O_a(P²L). Here P²L≫H^(θ−2η) and P²L≪P, uniformly in this range. The interval form of Brun–Titchmarsh therefore bounds the number of true primes by O_a(P²L/log(P²L)), after enlarging very short or clipped intervals. Ordering and coprimality can only decrease this count. Each pair (A,p) occupies at most 6h of the integral of the envelope. Consequently this one prime block contributes at most

    O( H/log H · h/L · (P²L)/(P log(P²L)) · (log P)/P )
        = O(1/[(θ−2η)log H])

to the spatial mean of G_j over I₀. There are O(1+η log H) blocks. Uniformly in all coarse cells,

    |A_j∩I₀|/|I₀| ≪ (η+1/log H)/[τ(θ−2η)].                          (6)

The implied constant is independent of η. The bounds (4) and (6) play different roles; both retain all original Euler factors in the terminal sum. The elementary prime estimate π(v+u)−π(v)≪u/log u for u growing, v comparable to P and u≪P, is the classical interval upper sieve. [Montgomery–Vaughan inequality](https://math.mit.edu/~drew/PrimeGapsOberwolfach3.pdf)

## A logarithmic-scale counting argument

Fix s>0 and restrict (2) to points whose left side is at least s. Choose τ=s/4. From (4), for every fixed sufficiently small η and every such point,

    limsup_(J→∞) [1/log J] Σ_(j≤J) 1_(A_j)(x)/j ≥ s/(2M).            (7)

Let ω_t=Σ_(2^t≤j<2^(t+1))1/j, so ω_t→log 2, and set

    Y_t=ω_t⁻¹ Σ_(2^t≤j<2^(t+1)) 1_(A_j)/j.

Then 0≤Y_t≤1 and it is measurable at dyadic level 2^(t+1). In Lebesgue probability on [0,1] write F_i for the level-i dyadic partition. Given any ε>0, first choose η small from (6), and then take t sufficiently large. Since m_j≥2^(t−1) for these j, (6) gives

    E(Y_t | F_(2^(t−1))) ≤ ε.                                        (8)

Discarding or completing a last partial block changes the harmonic sum by O(1). By (7), for each point under consideration, along an unbounded sequence of T at least one parity of t<T has average Y_t at least b, where b>0 depends only on s,M (e.g. b=s/(8M)). For a specified parity, the preceding block in that parity is measurable by the level in (8). The convex bound exp(λu)≤1+(exp(λ)−1)u on [0,1] therefore gives, for N consecutive blocks of that parity past the finite initial cutoff,

    E exp(λ Σ Y_t) ≤ [1+ε(exp(λ)−1)]^N.

At threshold bN use Markov's inequality. Taking λ=(1/2)log(1/ε), the exponent per block is at most −(b/2)log(1/ε)+√ε. This tends to −∞. Using a smaller b to allow the discarded initial blocks, one sees that for any prescribed D>0 the union of the two bad events at each large T has Lebesgue measure O(exp(−DT)), after making the fixed η sufficiently small. These events are unions of dyadic cells of length r_T=2^(−2^T). Their total g_A cover cost is O(exp((A log 2−D)T)). Choose D>A log 2 and sum the resulting geometric series. The limsup cover has zero g_A measure. Countably many compact interior bands, uniform density classes and positive thresholds give (3).

## Bounded multiplicative locations give a power dimension drop

For c√H≤p≤d√H there are only O_(c,d)(1) prime blocks. Replace I₀ by its analogue of length W/H with W=2^m a large fixed power of two and j>m. Now P²L is comparable to W, so the same proof gives |A_j∩I₀|/|I₀|≤C/(τ log W), uniformly for large j. Choose m so that this bound ε is sufficiently small relative to the active fraction in (7). Positive upper harmonic density of the marked j implies positive upper ordinary density. Indeed if partial counts were ≤bJ eventually, partial summation bounds the upper harmonic density by b. At least one residue class modulo m then has a fixed positive upper frequency of marked levels along a subsequence.

For a fixed residue class write j_u=j₀+um. The indicator at level j_u has conditional mean ≤ε given level j_(u−1) and is measured at level j_u. The same exponential bound gives area O(exp(−c₀N)) for cells with positive prescribed activity among the first N tests, for some c₀>0. They have length 2^(−j₀−mN), hence their total cost in dimension 1−d₀ is summable for 0<d₀<c₀/(m log 2). The limsup set for each residue has this strict dimension bound. Taking the finite union over residue classes completes the proof.

## Remaining obstruction

This sieve compares arithmetic activity at neighboring spatial cells using the exact parent-to-child ordinate and a single finite upper-density point per coarse cell. It gives a shrinking spatial density for each relevant logarithmic block. It does not turn this into a pointwise upper bound at the chosen centre. A single centre can remain on exceptional nested cells at every block. Bounding that occurrence for the actual φ(A)/A, or controlling excess outside the square-root exponent layer, is still necessary to rule out a positive finite derivative.
