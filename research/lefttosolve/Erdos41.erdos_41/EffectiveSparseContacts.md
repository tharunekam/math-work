# Finite positive-fraction contact bound without any lower-density assumption

Let f be the increasing enumeration of any positive integer B₃ set. On a dyadic scale N=2^k suppose a subset S_k of the **actual values** f(i), N/2≤i<N, has at least σN members, all at most D N³. Suppose that with normalized values y/N³ the histograms of S_k, normalized by 1/N, have heights at most B at all bin widths 2^(−j), 0≤j≤J. Call such an exponent a contact. There is an explicit finite upper bound ruling out a fixed positive proportion p of contacts in a sufficiently long band once J is sufficiently large depending on p,σ,B,D. No hypothesis on f at earlier scales is required. Only earlier **contacts in the same band** supply the small summands in the proof.

In particular any positive fraction of rank contacts with a cubic to o(N³) has upper Banach density zero in every B₃ enumeration, as in [UnconditionalStationaryTangents.md](UnconditionalStationaryTangents.md), here by a finite argument. For errors O(N^(3−ε)) the bound below gives an effective (generally very slow) rate for the proportion. The assertion also applies to contact targets with any fixed positive lower slope and bounded normalized inlier values.

## Nearby predecessors in a finite set of exponents

Let a band of K consecutive integers contain a set E of at least pK contacts, 0<p≤1. Given a positive integer R put

    d(t)=ceil(16 (t+1)^3/p),  1≤t≤R.

If R(R+1)/2≤pK/4, at least pK/2 contacts k have the following simultaneous property: for every 1≤t≤R there is k'∈E with

    t ≤ k−k' ≤ t+d(t).

For fixed t, at most t contacts lack any predecessor at or before k−t, since they must be among the first t integer positions starting from the first contact. Each other failure follows an internal gap of more than d(t) absent exponents containing k−t. There are at most K/d(t) such gaps, and k is within t integer positions after that gap ends. Thus at most t(1+K/d(t)) contacts fail the property at t. Summing and using Σ_(t≥1) t/(t+1)^3<2 gives at most pK/4+pK/8 failures. The stated weaker lower count follows.

## Explicit parameters

The universal B₃ triple count gives f(n)≥c n³ at all sufficiently large n for an absolute c>0: the binomial(n+2,3) unordered triple sums of the first n terms lie in [3,3f(n)]. In particular the normalized values in a contact shell lie above some absolute a₀>0 (take a₀=1/200, for example).

Set e=σ²/(D+2), τ=e²/(64B), M=2+ceil(B/τ). Choose positive integers c₁,c₂ with D·2^(−3c₁)≤1/4 and 2·2^(−c₂)<a₀. For a nonnegative integer l define

    t(l)=ceil(l/3)+c₁,    u(l)=t(l)+d(t(l)),    A(l)=3u(l)+c₂.

For q≥0 define an integer recursion b₀(q)=0 and

    b_(i+1)(q) = b_i(q)+A(b_i(q))+1+ceil(q·2^(u(b_i(q)))).

Let c_*=σ e/2. A band of K consecutive sufficiently late scales can have pK contacts only if, for every J≥1 satisfying the assumed histogram bounds, J≤K, J≤min k over the contact exponents, and R=t(J) with R(R+1)/2≤pK/4, one has

    J+1 ≤ b_M(50/(p c_*)).

The constants are deliberately loose. In particular for fixed p,σ,B,D the right side is a computable finite number independent of the scale and band.

## Applying the shared signed integer windows

Fix a contact k with all the predecessors above and put T=N³. The dyadic histogram energies E_j lie between e and B (mass ≥σ on [0,D+1]) and increase with j, with squared L² distance E_j−E_l from the coarser histogram. Start energy blocks consecutively at l=0 and whenever the energy has increased by more than τ since the beginning of the current block. There are at most M blocks. For every j in a block beginning at l, the normalized fine histogram autocorrelation at any translation 0≤s≤2^(−l)/4 is at least e/2. The self-overlap of each coarse bin contributes at least 3e/4 and Cauchy–Schwarz bounds the change under both fine replacements by 2√(Bτ). These are the calculations in [EffectiveRankFlattening.md](EffectiveRankFlattening.md).

Take a predecessor contact k' for t=t(l) and put v=k−k'∈[t,u(l)]. The earlier shell supplies at least σ N 2^(−v) actual integers x, all in

    [a₀ 2^(−3v) T, D 2^(−3v) T].

Their normalized shifts are at most 2^(−l)/4. All x precede the outer shell in rank. At each level j≥A(l) of this block the old x exceed 2H, where H=2^(−j)T is a positive integer. For each x the fine histogram overlap gives at least (e/2)N²·2^(−j) ordered outer points y,z∈S_k with |x+y−z|≤2H, by the elementary box expansion in the same note. As x>2H, y<z. We have obtained at least c_* H·2^(−u(l)) distinct ordered triples x<y<z. At the same H across all k the middle points y have disjoint rank shells and B₃ injects x+y−z into the common integer interval [−2H,2H].

For each contact with the predecessor property let Q_k be the sum of weights 2^(−u(l)) over its fine levels with j≥A(l). Summing the capacity divided by H over at most 3K+J+1 values of log₂H=3k−j yields

    c_* Σ Q_k ≤ 5(3K+J+1) ≤ 25K.

There are at least pK/2 such contacts, so some one has Q_k≤50/(p c_*). The length of a block starting at l is at most A(l)+Q_k 2^(u(l)). Iterating the displayed b-recursion over at most M blocks gives J+1≤b_M(Q_k), proving the assertion.

Given a fixed positive target contact proportion p, first take J larger than that finite recursion bound and then K large enough for the predecessor estimate. For an approximation error e_N→0, every sufficiently late contact satisfies the finite histogram bounds through that fixed J. Indeed a target of lower slope l₀ yields at most N(h+2e_N)/l₀+1 contact points in a normalized interval of length h, so for h≥max(e_N,1/N) the histogram bound can be fixed independently of N. Deleting finitely many early exponents from an arbitrarily long band does not affect its limiting upper Banach density. This proves the qualitative result. For e_N≤C N^(−ε), excluding exponents below ceil(√K) costs at most ceil(√K) entries; the minimum histogram depth available is then at least min(ε,1)√K−O_C(1). Combining it with the explicit bound R(R+1)/2≤pK/4 and the recursion gives the claimed finite frequency rate. This argument still permits the sparse near-cubic windows realized by the explicit B₃ construction.

## Arbitrarily heavy fixed deletion from flat cyclic clouds

The same finite criterion applies to flat cyclic clouds even if only an arbitrarily small fixed positive proportion survives, and even in an integer B₃ set with no lower density hypothesis. More precisely, fix θ>0, D₀<∞, C<∞ and ρ>1. Consider moduli M=q³−1 tending to infinity, geometrically separated by ratios at least ρ. For each occurrence suppose a finite cyclic set B⊂Z/MZ of size q has all nontrivial (unnormalized) Fourier coefficients bounded by C√q. Its least nonnegative representatives, translated by any 0≤T≤D₀ M, have at least θq members in A. Then the occurrence count per unit logarithmic scale has upper Banach density zero: the supremum over sufficiently late X of the number of such M in [X,2^K X], divided by K, tends to zero as K→∞. The finite recursion above supplies a rate. The stronger O(log log X) conclusion in [MesoscopicBins.md](MesoscopicBins.md) assumes a lower cubic density and retained fraction greater than one half.

For any interval of consecutive representatives of length W≤M, Fourier inversion and the interval geometric sum give

    |B∩I| ≤ q W/M + C'√q log(2M).

This is the interval estimate in [SparseFlatClouds.md](SparseFlatClouds.md). The estimate persists as an upper bound for every retained subset. By the universal B₃ count the ranks of all retained values are ≤C₀q, since their largest value is ≤(D₀+1)M. Discard the ranks <θq/4. At least θq/2 remain for large q, in only a bounded number of dyadic rank shells [N/2,N) with N comparable to q (constants depend on θ,D₀). Thus one such shell contains at least σN retained values for a fixed σ>0. Their normalized values y/N³ are bounded by a fixed D. Each normalized interval of width h lifts to an integer interval of length ≤hN³+2; after clipping to the translated representatives the Fourier bound above implies an occupancy ≤C₁Nh+C₂√N log(2N). This remains true if the unclipped interval is longer than M, using the trivial bound q. For h≥N^(−1/3) the normalized bin heights are uniformly bounded for large N. This gives the polynomial histogram range required above.

The correspondence has N comparable to M^(1/3), and at most a bounded number of these geometrically separated M can yield the same dyadic N. Therefore a positive logarithmic frequency of cloud occurrences would give a positive upper Banach density of contact exponents, contradicting the finite result. In particular a fixed retained fraction below one half can recur on sparse scales but cannot occupy a positive proportion of any arbitrarily long logarithmic bands.
