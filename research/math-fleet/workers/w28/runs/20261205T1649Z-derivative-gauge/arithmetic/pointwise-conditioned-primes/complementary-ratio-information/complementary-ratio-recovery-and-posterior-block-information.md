# Recovering the first occupied prime band from the complementary ratio

Suppose the CDF of the ordinary Euler product R has a finite strictly positive derivative at x in (0,1). Independent ordinary prime bits have means 1/p. For fixed bounded interval I of positive length let Q be the law conditioned on R in x+hI, Y=1/h and H=log Y. Fix 30/43<a<b<1. Set A={Y^a<p<=Y^b}, N=sum_A B_p, theta_h=Q(N>0), w(p)=−log(1−1/p), y=−log x and

    V=sum_{p<=Y, p outside A} B_p w(p).

If N>0 let p_* be the smallest selected prime of A; write T_B=floor(B log p_*) for fixed integer B>=1. Give it one extra symbol when N=0. Shannon entropy, mutual information and relative entropy in this note use natural units. For the actual conditioned masks,

    H_Q(T_1)=theta_h log H+O(1),       H_Q(T_1|V)=O(1),
    I_Q(T_1;V)=theta_h log H+O(1),     theta_h -> 1−a/b.                         (1)

The complete pair of blocks has a stronger additive lower bound:

    I_Q((B_p)_{p in A};V) − theta_h log H -> +infinity.                         (2)

In particular the KL divergence from the actual joint law of the two complementary prefix blocks to every comparison law making those two blocks independent obeys (2) as a lower bound. The comparison may use arbitrary dependence between primes inside each of its two blocks. The coefficient is expressed using theta_h itself: the Poisson theorem does not give a rate for theta_h−(1−a/b), so a claim at bounded additive error with the limiting coefficient would need more input.

## The prior integral for a short prime band

The true hit has probability (d|I|+o(1))h and implies |−log R−y|<=C h. Let mu denote the unconditioned logarithmic Euler law. The Mertens odds identity after clearing an occupied bit bounds the expected number of true marks from [P,e^delta P] by

    (C/h) integral sum_{p in the subband, |u+w(p)−y|<=Ch} 1/(p−1) dmu(u).

Here 0<delta<=1 is fixed, the subband intersects A and P is comparable to a value in A. A subband clipped at the ends of A only decreases the bound. For any fixed u the condition restricts p to an interval of length O(hP²), since |w'(p)|=1/[p(p−1)] on this scale. Because a>1/2, hP² grows as a fixed positive power of Y. The prime upper sieve in an arbitrary interval of length O(hP²) gives at most O(hP²/H) primes after enlarging to that length if needed. The constants are independent of delta in (0,1]. This is the modulus-one Brun–Titchmarsh bound as used in the older W28 prime-tail sieve. The summed odds are O(hP/H).

The permitted u occupy an interval at distance O(1/P) from y with length O(delta/P+h). Finite differentiation at y gives its ordinary mass at most [C delta+o(1)]/P, uniformly for all these P, since hP<=Y^(b−1) times a constant and both endpoint affine errors are o(1/P). The implied constants are independent of fixed delta, and the o(1) comes from the derivative modulus and hY^b. Consequently

    sup_P E_Q(number of marks in A intersect [P,e^delta P]) <= (C delta+o(1))/H. (3)

Endpoint conventions are immaterial since upper bounding by a closed band is sufficient. The earlier conditional prime-process theorem (e342fdcc071b376ce7fb7de46fe0d52f93bb8415) gives theta_h->1−a/b and bounded mixed factorial moments on the compact exponent band; thus E_Q N²=O(1). Its log-coordinate statement applies to a ratio window by squeezing the O(h²) endpoint errors using differentiability. The moment bound for the squeezed windows follows by positivity and using a fixed endpoint enlargement.

## Entropy of the identified octave

There are O(H) nonempty integer symbols of T_1 and each has conditional probability at most C/H by (3). Their total probability is theta_h. The upper entropy bound follows by comparison to uniform conditional on being nonempty; the lower bound follows by summing q log(1/q) over the nonempty symbols. This proves the first estimate in (1). More generally with delta=1/B the same argument gives, for fixed B and all sufficiently small h depending on B,

    H_Q(T_B) >= theta_h(log H+log B−C_1),                                      (4)

with the same C_1 for every B. The atom at the extra symbol contributes nonnegative entropy.

Let W=sum_A B_p w(p). On true hits the omitted tail T=sum_{p>Y} B_p w(p) has E_Q T=O(h/H) from the ordinary single-bit deletion bound Q(B_p=1)<=C/p for p>Y, followed by the prime number theorem. Such deletion shifts the whole observed interval by at most O(h), where finite upper density suffices. Thus on an event of probability 1−O(1/H), T<=h and

    z=y−V=W+O(h).

If N=0 this makes |z|<=C h. If N>0 then W>=Y^(−b), so z>=Y^(−b)/2 for small h. The estimator from V declares the empty symbol below this latter threshold, and otherwise uses floor(B log(1/z)) clipped to the known integer range. Clipping can only reduce its error when the true symbol is nonempty. On the good event and N>0,

    |log p_* − log(1/z)| <= log(1+N)+O(1),

since w(p_*)<=W<=N w(p_*) and p_* w(p_*)=1+O(Y^(−a)). On the good event for B=1, the integer difference has bounded first absolute moment. A discrete integer variable with bounded first absolute moment has bounded entropy, by comparison with the two-sided geometric law proportional to exp(−|j|). When the truth and prediction are both empty use the code difference zero, with the empty flag indicated if necessary (one binary symbol suffices). The exceptional event contributes at most its binary entropy plus O(H^(−1) log H), because there are O(H) true symbols. This proves bounded conditional entropy in (1).

## Subdividing each octave and the independent-block obstruction

For each fixed B we claim limsup H_Q(T_B|V)<=log 3; any universal finite constant here also suffices. On N>0 with the good-tail event,

    log p_* − log(1/z) -> 0 in Q-probability,                                   (5)

understood as an unconditional assertion restricted to that sector. In fact the limiting process of exponents is finite, simple and diffuse. For every fixed eta>0, away from the event that two selected exponents are within eta of each other, all other terms of W total at most O(N Y^(−eta)) times w(p_*). The limiting probability of such a near pair tends to zero as eta goes down to zero. This follows by compact point-process convergence at null endpoints and fixed-distance thresholds, or by first using a finite grid and its factorial moments. The factor N is tight. The relative O(hY^b) tail/interval error vanishes. This proves (5), including the case of a single mark.

Therefore for fixed B the absolute integer error is at most one except on an event of probability tending to zero, with empty predicted correctly on the good event. On the good event its first absolute moment is bounded in h by C_B using the preceding rank bound. The entropy of an exceptional integer of probability r and unconditional first moment bounded by C_B contributes at most O(r log(1+C_B/r))+O(r log(1/r)), which tends to zero. For example compare its conditional magnitude distribution with a geometric variable of the same mean, and allow one sign bit. The bad-tail contribution with alphabet size O(BH) again tends to zero. Coding the empty symbol as its own sentinel and the good-event error as zero when both are empty permits reconstruction without an extra flag: on the good event the empty status is determined by V. Thus the limiting conditional entropy is at most log 3, uniformly as a bound applied after each fixed B limit.

Since T_B is a statistic of the band, information monotonicity and (4) give

    liminf_{h->0} [I_Q(bits_A;V)−theta_h log H] >= (1−a/b)log B−C_2.

Now take B to infinity, proving (2) with no use of a shrinking-mesh rate. Finally for finite masks U and W' the divergence from any product law P_U times P_W' is exactly I_Q(U;W')+D(Q_U||P_U)+D(Q_W'||P_W'), with infinity allowed. Here V is a measurable function of W', so the asserted universal divergence lower bound follows.

## Relation to previous W28 results

The complete W28 Markdown source index f8811a5fe39f210387ee98c94659d3e0986c9dab includes conditional-prefix-entropy.md (487e97b51f02a242342c9c002436c88295ab0a5d), its largest-prime refinements, and the early-pattern recovery result aca4bec3f420cfcfb842ea20386c8e8fabbafea3 for the stated restricted Palm observation. The Poisson and smoothing inputs to this proof precede this note. The statistic above measures dependence between a macroscopic band and the complementary ratio under the original one-point conditional law; the recovered octave is to bounded conditional entropy even though its marginal entropy diverges. The three finite-cutoff checks in replay.cjs actually use every prime through each of Y=31,43,47, compute all retained finite masks in the exact rational window, and verify the entropy identities and deterministic error enclosure for three resolutions. They do not assert convergence at these finite cutoffs. The conditional law of an Euler product in a spatial window can be dependent in precisely this way. No contradiction to a finite positive derivative follows without an incompatible upper bound on this dependence.
