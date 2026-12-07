# The prime-modulus scale for separately placed rows

**Theorem.** There is an absolute C such that the rows

    S_d = {d(j_d+i) : 0 ≤ i < k},        d ∈ D ⊆ {1,…,n},

admit distinct representatives whenever k ≥ C (n/log(2n))^(1/3). The integers j_d are arbitrary and may be chosen separately for every row.

The statement also holds in the following more general setting. Fix 0≤ν<1/2 and C₀≥1. Choose a sufficiently small absolute κ>0 as in the sieve below. In each dyadic period band X/2<d≤X let p(d) be the largest prime divisor of d up to Y=X^κ when one exists. For each p, the starting sites of the rows designated by p may occupy at most C₀p^ν separate residues modulo p. Subject to this condition they may be arbitrary integers. A period with no prime factor up to Y may have any start. Then k ≥ C(ν,C₀) (n/log(2n))^(1/3) suffices. For blocks of actual multiples one takes ν=0 and C₀=1. The same applies to row families sharing one prescribed residue for each designated p, with arbitrary residues at the other factors of the period.

We use the interval sieve, moment and Fourier estimates proved in the [prime-scale manuscript](https://github.com/tharunekam/math-work/blob/e59f143d2297ca6eb696dc61a0527ed3cb264613/research/math-fleet/workers/w9061559/erdos711/unrestricted-upper/PrimeScaleForAllDivisors.md) and the absolute expansion estimate for [unbounded placements](https://github.com/tharunekam/math-work/blob/01f603782365361bb86d7b77031dd2e905c38313/research/math-fleet/workers/w9061559/erdos711/unrestricted-upper/UnboundedProgressionExpansion.md). The [preceding note](IndependentBlocksOfMultiples.md) proves the separate-fold injection and left-row decoding. The proof below gives the dependence on the original union size and the number of residue classes so that different period bands and prime bins can be summed on the same set of sites.

## Hall subfamilies and the dyadic scale

Let L be an even integer comparable to C (n/log(2n))^(1/3) and truncate each row to L terms. We choose C at the end. The finitely many bounded n are covered by L≥n after adjusting the constant. Suppose a Hall subfamily has more rows than sites, and put s equal to its original union size. The absolute unbounded-placement expansion inequality gives at most

    O(s [√x₀/L^(3/2) + x₀^(1/3)/L]) = o(s)

rows of period ≤x₀=n/(log n)^4. Retain the larger periods and use dyadic bands (X/2,X], with x₀≤X≤2n. For each such band X^(3/10)≤L≤X^(2/5) for sufficiently large n. All small-o estimates here allow n to grow after C has been fixed.

Use dyadic **prime** bins [P,2P) with P=2,4,8,…,P≤Y. A row assigned to this bin has no prime factor in (min(2P,Y),Y]. The rough group has no prime factor ≤Y. For the bin take its enveloping sieve set E to be all e≤X with no prime factor in that interval, and choose

    M ≍ X log(2P)/log(2X)

with a sufficiently large absolute implied constant. For the rough group take M ≍ X/log(2X), enveloping it by the sieve with V=2. Let D be the rows of the Hall subfamily in the bin, r=|D|>0, ρ=r/M≤1 and σ=max(1,s/r). Empty bins contribute zero. We shall show

    L ≪ σ [M P^(−δ)]^(1/3),             δ=(1−2ν)/6 > 0,           (1)

and L≪σ M^(1/3) for the rough group.

## Sparse rows in a sieve class

For positive integers e,f write S(e)=Σ_{g|e}1/g and B(e,f)≤S(e)τ(gcd(e,f)) for the complementary-divisor quantity in the unbounded-placement proof. The sieve gives uniformly

    A₀ = r^(−1) Σ_{e∈D} S(e) ≪ ρ^(−1/4),
    Σ_{e,f∈D} B(e,f) ≪ r² ρ^(−1/4).                               (2)

The first inequality is Hölder with the fourth moment of S on E. The second uses the eighth moment of B on E², bounded by the sixteenth moments of S(e) and τ(gcd(e,f)). For a brief verification, the sieve gives #{e∈E : g|e}≪M/g for g≤√X. The expansion of S(e)^t is majorized by squarefree divisor weights c_t(p)=(1−1/p)^(−t)−1 ≪ₜ1/p, with Σ_d c_t(d)/d finite. Their tail d>√X contributes Oₜ(X^(3/4)) by c_t(d)≪ₜd^(−1/2). The gcd moment is bounded by Σ_g τ(g)^t #{e∈E:g|e}². Its tail is Oₜ(X^(7/4)) by τ(g)^t≪ₜg^(1/2). Both tails fit their respective M and M² bounds.

In the ordinary unmarked fold the lifted union has s′≤2s members. Write α=r/s′. If αL is bounded then L≪σ. Otherwise the variable-degree midpoint estimate gives

    L³ ≪ A₀ [ r α^(−2) + α^(−3) Σ_{D²} B(e,f)/r ]
       ≪ σ³ M ρ^(1/2).                                             (3)

The common fold is used only for this unmarked estimate. It makes no phase assumption. Inequality (3), together with the bounded αL alternative, yields the rough bound. Put β=(1−2ν)/3, so δ=β/2. For ρ≤P^(−β) it also proves (1).

## A designated prime and its residue

Consider ρ>P^(−β). Write K_B=C₀(2P)^ν, enlarged to at least 1. Each designated prime p uses a fixed set C_p of at most K_B classes. For an original site u put Z(u)=#{p in the bin : u mod p belongs to C_p}. A prime contributes at most one class at a fixed site. The incidence sum satisfies

    Σ_{e∈D} Σ_{u∈S_e} Z(u) ≪ K_B M L.                             (4)

Indeed for p∤e and each allowed class modulo p a length-L row hits the class at most 1+L/p times. The whole bin has ≤Y primes and Σ_{P≤p<2P}1/p≪1, with Y≤L. For p|e charge the entire row at most L, irrespective of the number of allowed classes. The corresponding total is ≪ML by #{e∈E:p|e}≪M/p and the same reciprocal-prime sum. This argument works at every signed start.

A sufficiently large absolute constant K fixes the degree threshold H=L/(Kσ) in the original rows D. Low sites account for ≤sH≤rL/K incidences. By (4), choosing a sufficiently large absolute C₁ leaves a positive proportion of rL incidences at high sites u with Z(u)≤C₁K_B/ρ. At such a site of degree h, the h incident rows fall into at most C₁K_B/ρ classes indexed by their designated pair (p,u mod p). At least half the incidences have ≥hρ/(2C₁K_B) partners including themselves. If Hρ/K_B is below a sufficiently large absolute constant, then

    L ≪ σ K_B/ρ ≪ σ P^(ν+β) ≪ σ [M P^(−δ)]^(1/3).

The last bound holds uniformly because 3ν+3β+δ≤3/2 and P≤X^κ, M≫X/log X. Otherwise each eligible middle row e at u has ≫ρH/K_B choices of a different left row d with the same designated pair.

For every such e,u form the original triples (e,u,w) with w on e a different site of the same index parity. Let x=(u+w)/2. Requiring x,w to have degree ≥H costs at most 2rL²/K triples. Let R(u,w) count original rows containing u and w. Its second moment is ≪rL² A₀ by ordered intersections and lcm spacing, even with unbounded starts. Thus the additional restriction R(u,w)≤C₂A₀ costs O(rL²/C₂) triples. Fix sufficiently large absolute K,C₂. A fixed proportion of rL² triples survives before choosing d, yielding

    ≫ (ρ/K_B) r L³/σ

original labelled paths. Each marks the single pair (p,a) shared by its left and middle rows. Every site u,x,w of that middle row is congruent to a modulo p, including when p=2.

## Folded energy for each marked class

For each p choose T_p=p⌈(XL+1)/p⌉. Its value lies in (XL,2XL]. Translate each row by a multiple of T_p until its start belongs to [0,T_p). These primary copies lie in [0,2T_p). Move the middle row to its primary copy, translating u,x,w together. For outer and endpoint rows allow the three translates of their primary copy by −T_p,0,T_p. Each folded image of an original high site is incident with at least H such rows. Each required residue modulo p is preserved. Write V_p for the folded sites in [0,2T_p) of degree at least H in the three-copy arrangement.

For fixed p,d and pair of folded endpoints x′,w′, put u′=2x′−w′. The known original left row S_d has diameter <T_p, and so contains at most one site u congruent to u′ modulo T_p. Every original path in this fibre has that same u and w=u+w′−u′. Their original multiplicity was trimmed at C₂A₀. Thus each recorded output has ≤C₂A₀ possible middle rows. This recovery is valid even if folding creates new intersections.

Put m_d(b)=#{z∈V_p:z≡b mod d}. Define

    E_{p,a}=Σ_{d∈D, p|d} Σ_{b mod d, b≡a mod p} m_d(b)².

For fixed left copy with starting site a′ the endpoints satisfy w′≡2x′−a′ mod d, where a′≡a mod p. The map on residues preserves the class a modulo p and has at most two preimages. Cauchy–Schwarz then bounds the number of pairs by √2 times its residue energy. There are ≤3 left copies. Therefore

    (ρ/K_B) r L³/σ ≪ A₀ Σ_{p in bin} Σ_{a∈C_p} E_{p,a}.           (5)

Uniformly in the choice of a and the row translations, the sifted Fourier estimate gives

    E_{p,a} ≪ (Kσ)² M² [ 1/p² + log⁵(2L)/L ].                    (6)

Translate the three-copy arrangement by −a to reduce the residue test to zero. For distinct endpoints divide by H² after choosing incident rows at both. The sign and complementary quotient k=|z−v|/d determine the outer period. Now k≤8L, a constant change in the box proof. Each pair of choices among the three copies at both endpoints gives a separate instance of the same slope estimate, with arbitrary translations. The two slopes lie in E. For h equal to 1 or p the sieve bound for e/h in any residue class mod l, l|k, is ≪(M/(hl))(l/φ(l)). For clarity, this follows by the Selberg square of level z=X^(1/25) on the progression of length comparable to X/(hl). The permitted divisor weights have total at least a constant times (log Y/log(2P))(φ(l)/l), by truncating the Euler product at d≤z using its logarithmic first moment. The error O(z⁴) fits in the main bound since p≤Y, l≤8X^(2/5), and κ is sufficiently small to give X/(hl)≫X^(1/2). Thus the original sieve remains uniform with the present L-range. Averaging each interval Fourier coefficient over one slope costs a factor l/φ(l). Character orthogonality leaves the main weight Γ(k)=Σ_{l|k}1/φ(l) of bounded mean because Σ_l 1/(lφ(l)) converges. The other terms contribute O(M²L log⁵(2L)) before dividing by H², giving the indicated off-diagonal bound. For the diagonal, at most O(M/p) outer periods occur. The number of folded high sites in the chosen class is at most O(H⁻¹(M+ML/p)) because Σ_{e∈E}gcd(e,p)≪M. This is covered by (6).

Summing over the classes and primes, (6) gives O(σ² M² K_B/P). Indeed Σ_{p≥P}1/p²≪1/P and PY log⁵(2L)≪L for sufficiently small fixed κ. From (5) and A₀≪ρ^(−1/2) one obtains

    L³ ≪ σ³ M K_B² ρ^(−5/2)/P
       ≪ σ³ M P^(2ν+5β/2−1) = σ³ M P^(−δ).

This proves (1) for the dense case.

## Summing all subfamilies on their original sites

For each bin let W=(M P^(−δ))^(1/3) and for the rough group let W=M^(1/3). At scale X,

    Σ W ≪ (X/log(2X))^(1/3)
           [1+Σ_{P=2,4,8,…}(log(2P))^(1/3) P^(−δ/3)]
        ≪_ν,C₀ (X/log(2X))^(1/3).

This series converges geometrically in the dyadic index up to a polynomial in that index. The dyadic sum over the large X bands is O((n/log(2n))^(1/3)) since log X is comparable to log n on these bands. By (1) and the rough bound, L≤C₃σW in every nonempty bin. Choose the constant in L large enough that L>C₃W in every bin. Then σ>1, so σ=s/r and r≤C₃sW/L. Increase the fixed constant once more so that summing gives at most s/2 rows from the large X bands. The discarded small periods account for o(s). This contradicts the failed Hall condition and proves the theorem.

## A uniform bound for K possible residues

Suppose each designated prime uses at most K≥1 residues. Then there is an absolute C such that

    k ≥ C [n log(2 min(K,n))/log(2n)]^(1/3)

suffices. We can assume K≤n because a prime up to n has at most n residue classes. At each scale aggregate the rough rows and all whose largest prime factor up to Y is ≤min(Y,K⁴). They lie in the single sieve set with V=min(Y,max(2,K⁴)). Its M is O(X log(2K)/log(2X)), and the phase-independent estimate (3) bounds the contribution by O(M^(1/3)) to the sum of W. In the remaining bins every actual designated p exceeds K⁴, so K≤p^(1/4). The preceding proof with ν=1/4 bounds the total contribution of these bins by O((X/log(2X))^(1/3)), with an absolute constant. Use the same Hall summation and small-period cutoff. The proposed length stays between constant multiples of (n/log(2n))^(1/3) and n^(1/3), hence the previously used X^(3/10) to X^(2/5) range is available throughout the high bands. In particular K=n^{o(1)} gives a sufficient length o(n^(1/3)).

The estimates are written mathematics. The finite checks of original-site decoding for the zero-phase case are recorded beside the preceding note. The accompanying designated-residue verifier checks the same map and its energy charging on separately translated rows that use several phases per prime.
