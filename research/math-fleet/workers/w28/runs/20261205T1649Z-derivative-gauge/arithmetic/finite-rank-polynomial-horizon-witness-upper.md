# Finite-rank upper bound for positive-power witnesses at a polynomial horizon

Fix 0<x<1, 0<η<1, L≥2 and positive comparability constants. For each positive eligible squarefree m with last primes r<p=P, restrict cP≤r<p and c_0 P²≤T_m≤P^L. Let N_η count the earlier primes q|m with q≥P^η. There is a finite K=K(η,L) such that the total jth positive terminal mass with N_η≥K through horizon X is at most

    O_(x,η,L,j)(1 + Σ_C [V_0(C)+V_j(C)]/log(2T_C)),                 (1)

where C varies over positive squarefree cores with T_C≪_x X, P⁺(C)≤T_C^A for a fixed A=A(η). For every interior x the right side is o(1+S_0(X)+S_j(X)) when this last quantity diverges, by the polynomial-cutoff core comparison. Under bounded upper symmetric density one may use the single diverging normalizer S_j(X). The estimate also bounds the absolute signed mass. The threshold is fixed as P increases and permits η below 1/2. In particular any surviving portion of the comparable, polynomial-time sector can have only boundedly many earlier positive-power witnesses at each fixed η. Their positions among the earlier primes are unrestricted. The proof gives finiteness of the threshold; the required rank can be very large.

## An upper bound for unbalanced prime sums

We use the uniform exponential-sum estimate (4) in polynomial-witness-free-prime-blocks.md. Its proof works with every fixed lower exponent a>0, not only the convenient a=1/10 used there: the large-frequency argument invokes the lower bound Z^a only in the type II near-diagonal split. For the PNT-in-short-interval argument used here take a=1/10. Fix b=a/8. Suppose s independent prime coordinates q_i lie in dyads [Z_i,2 Z_i), with Z=min_i Z_i and Z_i≤Z^(1+b) for large Z. Normalize each counting measure by its prime count. For every fixed D>1 there is a finite s=s(D) for which

    Pr(Σ_i l(q_i) ∈ I) ≪_D Z |I|                                    (2)

for every interval I of length Z^(−D)≤|I|≪1/Z. Repeated choices of primes can be allowed in this upper bound. The constant can depend on the fixed rank. Thus (2) applies also when primes or overlaps are forbidden.

Here are full physical-frequency details. Take a fixed smooth nonnegative majorant Φ≥1 on [−1,1], compactly supported, δ=|I|. The averaged translated kernel δ^(−1)Φ((u−Σl(q_i))/δ) dominates Pr(I)/δ if u is the midpoint. Set R=Z^(1+a/2), and take a fixed real smooth cutoff χ supported in [−2,2] which equals one on [−1,1]. In the inverse Fourier integral first retain multiplier χ(ξ/R). The corresponding physical kernel is a convolution of δ^(−1)Φ(·/δ) with R χ-check(R·). For one coordinate at the smallest scale, every interval of length 1/R in l(q) has normalized probability O(Z/R). Indeed its preimage lies in an interval of length O(Z²/R); covering by t^(3/4)-blocks and the unconditional short-interval PNT gives the result. Consequently its convolution with R|χ-check(R·)| is uniformly O(Z), by rapid decay and summation in shells of length 1/R about every point. Convolving the remaining probability measures and δ^(−1)|Φ(·/δ)| preserves the O(Z) bound, uniformly in all shifts. This part uses only one minimum-scale coordinate.

On R≤|ξ|≤Z^(D+2), each Fourier factor is the normalized transform at scaled frequency ξ/Z_i of q↦Z_i l(q). Because Z_i≤Z^(1+b), this has magnitude parameter at least Z_i^((a/2−b)/(1+b))≥Z_i^(a/4) and at most Z_i^(D+2). The uniform power saving gives O(Z^(−c_D)) for each factor. Fix s large enough that s c_D>D+3. The contribution in this range is o(1); the bounded multiplier 1−χ introduces no difficulty. Beyond Z^(D+2), rapid decay of Φ-hat(δξ) uniformly for δ≥Z^(−D) makes the remaining integral o(1). This proves (2), with endpoint inclusion automatically covered by the majorant. For larger interval widths the same proof (or subdivision) gives the corresponding bound until it exceeds one. Replacing the normalized uniform measure by normalized reciprocal prime weights in these fixed dyads changes a nonnegative probability bound by at most 2^s.

## Charging genuine terminal moments

Partition [η,1] into a fixed finite number H of intervals for exponents log q/log P with each upper endpoint ≤(1+b/4) times its lower endpoint. For q≥P^η, the dyad containing q may use an endpoint differing by a factor at most two; for all large P this gives Z_max≤Z_min^(1+b). Choose D>L/η+3; throughout the sector, true time-shell widths for Σl(q) are ≫_(x,L)P^(−L)≥Z_min^(−D) for large P. Take K>H(s−1), ensuring some band has s marks. For an upper bound count all choices of one such s-element block without dividing by its multiplicity. Label one of its smallest dyads and allow all orderings, at most a fixed factor. Remove the s primes and the two largest primes r,p to obtain the positive core C. Write t=T_C. Since

    R_C = R_m exp(l(r)+l(p)+Σ_i l(q_i)),

with R_m=x+1/T_m, the positive loss sum is ≍_s 1/Z_min. Here 1/T_m=O(P^(−2)), every selected prime is ≤P, and Z_min≤P. Hence t≈_(x,s) Z_min. Since Z_min≥P^η/2 and P⁺(C)≤P, we have P⁺(C)≤t^A eventually for any fixed A>1/η. Moreover T_C≤T_m always because C divides m. Thus the original fixed horizon is respected, even before discarding any other condition.

At fixed C, for each choice of dyads for q_i, each comparable r,p in the top P dyad, and a terminal time dyad U≤T_m<2U, the condition on Σ l(q_i) is an interval of width

    log[(x+1/U)/(x+1/(2U))] ≍_x 1/U.

It may be shifted by C,r,p; (2) is uniform in that shift. For U in a dyad meeting the sector, cP²/2≤U≤P^L. Its number of admissible dyads is O(log(2t)) since Z_min≈t and P≪t^A. The comparable lower bound on T_m gives log T_m≈log t with constants depending on the cutoffs. Also log m=log C+O(log t) because only s+2 primes ≤P are added. Thus the total weighted contribution at this time dyad, for these prime dyadic restrictions and fixed r,p, is at most a constant times

    [t (1+log C/log t)^j]/[C (log t)^2] · (1/rp) ∏_i Σ_(q∈[Z_i,2Z_i)) 1/q.

Here U from V_j is canceled by the O(t/U) interval probability, using the reciprocal version of (2). This remains an upper bound when many marked primes are available, since the enumeration is over all choices at fixed C, and includes every eligible marked terminal.

There are O(1) possibilities for the minimum scale Z_min≈t. Its harmonic mass is O(1/log t). Each other selected mark ranges over t/O(1) to O(t^A); its summed harmonic mass over all dyads is O_A(1) by Mertens' reciprocal-prime bound. The top pair r,p are comparable and their dyads differ by O(1) ranks; each such P dyad costs O(1/log² P), and the full range P≈t to t^A has O(log t) dyads. Its sum costs O(1/log t). The O(log t) possible time dyads restore a single logarithm. Multiplying gives

    ≪ [V_0(C)+V_j(C)] / log t,

with finitely many bounded dyads handled directly. This proves (1). For large t the multiplier is uniformly o(1); the polynomial cutoff comparison in sharp-unrestricted-core-gauge-and-marked-pairs.md gives the claimed small order through X, after retaining the original T_C≤T_m≤X. At bounded t and polynomial P⁺ cutoff only finitely many squarefree supports occur. This proof neither needs a lower bound on Δ nor assumes a comparable earlier prime. Unbounded terminal times relative to P and the remaining subset with N_η<K are separate cases.

## Absolute consequences under bounded upper density

The zeroth moment in (1) is absolutely finite, with no divergence premise, under bounded upper symmetric Euler density at x. On Y≤t<2Y and P⁺(C)≤t^A, let z=(2Y)^(max(1,A)). In the ordinary Euler Bernoulli model the exact prefix C through z has probability ∏_(p≤z)(1−1/p) ∏_(p|C)1/(p−1) ≫1/(C log Y), by Mertens. Its Euler factor R_C is in [x+1/(2Y),x+1/Y]. The independent tail has expected logarithmic loss Σ_(p>z)l(p)/p≪1/Y. Markov's inequality gives a fixed positive conditional probability of remaining within O_x(1/Y) of x. The bounded-density estimate for the full law then gives Σ_C 1/C≪_A(log Y)/Y on this dyad. In particular every such C satisfies C≫Y/log Y. Thus V_0(C)≪_j V_j(C) on all sufficiently large true cores in this density regime; if the individual S_j diverges the relative upper bound can be written o(S_j(X)). Therefore Σ_C V_0(C)/log t≪_A(log Y)^(−2) on each dyad, summable over Y=2^h.

For the first moment, restrict the allowed time dyads at each P to O((log(2P))^β) for any fixed β<1, uniformly over all remaining data (the allowed dyads may depend on C, the prime-size dyads and the fixed r,p). Then its contribution is also absolutely finite under bounded upper density. Indeed the previous counting gives the stronger factor (log t)^(β−2) in place of (log t)^(−1). The dyadic bound

    Σ_(C hits) (1+log C/log Y)/C ≪_(A,x) (log Y)^2/[Y log log Y]

follows by splitting h=log C/log z at H=3 log Y/log log Y. The low part follows from the preceding reciprocal hit mass; the high part follows from the unrestricted reciprocal tail Pr(h≥u)≤exp(−u log(2+u)+O(1+u)) under weights ∏_(p≤z)(1+1/p)≪log Y, as proved in witness-free-smooth-euler-mesh-and-absolute-weight.md. Its first tail moment is O(Y^(−2)) after normalization for large Y. The resulting dyadic first-moment contribution is O((log Y)^(β−2)/log log Y), summable. This includes a prescribed power law T_m≈P^ℓ and arbitrary bounded-width moving log-time windows. At the unrestricted polynomial horizon the first-moment relative upper bound (1) continues to apply.
