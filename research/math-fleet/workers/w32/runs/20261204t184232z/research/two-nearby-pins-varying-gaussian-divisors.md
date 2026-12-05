# Two nearby pins for pair-dependent Gaussian divisibility

Let A,B⊂Z[i] have n points each, with 1≤N(a−b)≤X for all cross pairs. Let ℘ consist of r rational split primes in [P,cP] with c fixed and P sufficiently large in terms of c. Let 𝒥 be any nonempty family of k-element subsets of ℘. Suppose that for every cross pair there is J∈𝒥 such that every p∈J divides the Gaussian norm. Either conjugate orientation may vary independently with the pair and prime. Put

    d_J=∏_{p∈J}p,       E=Σ_{J∈𝒥}1/d_J,       H=2^k |𝒥|.

There are absolute constants in the following estimate for all sufficiently large P:

    n ≪ H² + X E · Σ_{l=0}^k binom(k,l)binom(r−k,l)(64/P)^l.

There is no upper bound on an individual d_J in terms of the box side √X. The sum is ≤exp(64k(r−k)/P) and also ≤exp(16√(k(r−k)/P)). The first estimate is more useful when k(r−k)/P is small.

## A close relative displacement

Take n≥2; otherwise the assertion follows from H≥1. Since B is in a disk of radius √X about any one A point, there exist distinct b₁,b₂ in B with g=N(b₁−b₂)≤50X/n. This follows by packing n disjoint disks of radius half the minimum separation in the concentric enlarged disk. We can assume n>50XE or the conclusion already holds. Then

    g < 1/E ≤ d_J    for every J∈𝒥.

Use the two split coordinates X_p,Y_p at each p, an invertible linear change from the integer-coordinate pair over F_p with N(z)=X_p(z)Y_p(z) mod p. Classify primes into D when both coordinates of b₁,b₂ differ, U when precisely one differs, S when both agree. Every p∈U divides g and every p∈S has p² dividing g. Hence, for each J∈𝒥,

    (∏_{J∩U}p)(∏_{J∩S}p²) ≤ g < (∏_{J∩U}p)(∏_{J∩S}p)(∏_{J∩D}p).

It follows that |J∩S|≤2|J∩D| as soon as P≥c. This is the step in which balanced size and a close same-color pair control the possible degeneracy of the second pin.

## Joint congruence count

For a∈A choose J,L∈𝒥 witnessing a−b₁ and a−b₂. At a prime in their symmetric difference there are two possible single-coordinate congruences (one line of either orientation). At a prime in their intersection the following covers for the allowed residues follow from the two coordinate matches:

* For D, a must be one of the two crossed corners of the two pin residues. These are two cosets modulo the rational ideal (p), of norm p².
* For U, a must lie on the single shared coordinate line, a coset of a Gaussian prime ideal of norm p.
* For S, a can lie on either of the two lines through the common pin residue. Each line again has ideal norm p.

Apply CRT to each compatible choice. The resulting boxes of congruences are cosets of Gaussian ideals. Altogether there are at most 4^k |𝒥|²=H² cosets counted with multiplicity. A coset of norm h contributes at most 2+8X/h points to the disk supporting A, by its √h separation. Summing gives an additive 2H² and a contribution bounded by 8X Σ_{J,L} M_{JL}, where M_{JL} is the product of local reciprocal-ideal counts. The factors are 2/p at primes in the symmetric difference; at a prime in the intersection the factors are 2/p², 1/p, 2/p for D,U,S respectively.

Define the symmetric nonnegative matrix K_{JL}=sqrt(d_J d_L)M_{JL}. Each symmetric-difference prime contributes 2/√p; the intersection factors become 2/p,1,2. Let l=|J minus L|=|L minus J| and t=|J∩D|. From |J∩S|≤2t we get

    K_{JL} ≤ (4/P)^l · 2^(2t) · (2/P)^max(0,t−l).

If t≤2l the final two factors are ≤16^l. If t>2l and P≥32 they are at most one, since 4 sqrt(2/P)≤1. Thus K_{JL}≤(64/P)^l. Given J there are at most binom(k,l)binom(r−k,l) choices of L at this distance, even when 𝒥 is a proper subfamily. This bounds every row sum by the displayed sum D₀. Symmetry and 2xy≤x²+y² imply

    Σ_{J,L} M_{JL}=Σ_{J,L}K_{JL}/sqrt(d_Jd_L)≤D₀ Σ_J 1/d_J = D₀ E.

The size estimate follows, including the earlier alternative n≤50XE. For the two exponential estimates, dominate the series by Σ_l u^l/(l!)² with u=64k(r−k)/P, then by exp(u) and by cosh(2√u).

## Consequences and remaining regime

At polynomial height X≤n^C, whenever k(r−k)=O(P) and H²=o(n), the result gives n≪XE. For generators d_J≤X the actual union of positive represented multiples up to X costs ≳XE/√log(2X), by the disjoint coprime-cofactor estimate in blob 161e73cf1b2811be679919da16e57d217e35bafd. Generators d_J>X can be deleted first; every actual pair still has a remaining witness. Thus orientation-varying scalar divisor covers cannot provide an o(n/√log n) certificate in this regime.

In particular, take ALL k-subsets with r=O(k), k(r−k)=O(P), P→∞. We have H≤2^(k+r), and existence of a witness implies X≥P^k. Hence X≤n^C implies H²=n^o(1). This covers in particular r=2k, P≥k², and every available scale, including feasible individual divisors comparable to X. More generally, log(2^k |𝒥|)=o(k log P) suffices for the same bound on the additive boundary term. The argument uses two distinct opposite-color witnesses for every a and the pair-count-dependent estimate g≤50X/n. It does not require a complete residue period or independent alphabets. A large H² at polynomial height, many close alternatives with k(r−k)≫P, or arithmetic restrictions beyond the union of the indicated divisibility leaves may evade this estimate.

This is an ordinary mathematical proof for the construction search.
