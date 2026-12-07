# Large cancellation moments in every signed Euler window

Let m=∏_{p≤H}p^{Bₚ}, R_H=φ(m)/m, G=gcd(m,φ(m)), and X=∏ₚ(1−1/p)^{Bₚ}, with independent prime marks of means 1/p. Fix x∈(0,1), a bounded interval I of positive length, and write E_H for the event that both R_H and X lie in x+I/H. With L=log log H,

    liminf  log(H E[G 1_{E_H}])/L² ≥ 1/2.                             (1)

For every fixed b>0 there is a finite D=D(b,x,I) such that, for all sufficiently large H,

    P(G≥H^b, E_H) ≫ H^(−1−b)/(log H)^D.                              (2)

Without the window the sharp polynomial tail exponent is

    lim log P(G≥H^b)/log H = −b   for every b>0.                        (3)

In particular E[G^α 1_{E_H}] grows faster than H^B for every fixed B if α>1: take b>(B+1)/(α−1) in (2), with a strict margin. At an ordinary positive finite derivative, the same constructions with E_H in the numerator apply under conditioning just on X∈x+I/H, whose probability is asymptotic to F'(x)|I|/H. Thus the conditional mean of G grows at least exp((1/2−o(1))L²). Small positive fractional moments of G under the unconditional law were established in 8037e7231552192f9e0f55b598b9259f2fca8fc4. The results here preclude bounding the conditional mean of G by a fixed power of log H, without deciding whether such a derivative exists.

## Reserving one residue class for the target window

Fix an odd prime M and reserve a single reduced class modulo M for correction. Its density among primes is λ=1/(M−1). Use the other reduced classes, of total density δ=1−λ, only for a finite witness set U of primes up to H. All applications below have R_U=∏_{q∈U}(1−1/q)=1−o(1) uniformly. With U fixed, the sum of the odds products of corrective patterns through H which place the combined ratio strictly inside x+I/H, with margin ≥c_I/H, is

    ≫_{x,I,M} 1/[H(log H)^K]                                         (4)

for a finite K and for all large H uniformly in U. Odds of a prime are 1/(p−1). Corrective primes carry no cyclicity constraint.

Here are the details of (4). Use target t=(x+mid(I)/H)/R_U, δ_h=|I|/(8H R_U), so t→x uniformly. Start with a fixed finite product of consecutive primes in the corrective progression above a threshold Q*, stopping just before the first prime that would take the product to or below x. This exists by divergence of prime harmonic sums in the fixed progression. Its ratio r is strictly above x and r/(r−x) is at least the unused crossing prime, hence exceeds every used prime and is at least Q*. At t close to x this remains so with strict slack over used primes; choose the fixed threshold with a factor of two margin over all analytic lower thresholds. The fixed seed odds are positive.

At each later node put g=r−t, Q=r/g. With a=.59,b₀=.995, if δ_h<g^(2−a) take all corrective primes B_I Q^a≤p−Q≤Q^b₀ for a fixed sufficiently large B_I. The new gap is g_p=g(p−Q)/p; it exceeds max(δ_h,2/H) by choosing B_I large, and the new target Q(p−1)/(p−Q) exceeds p and doubles for large Q. If δ_h≥g^(2−a), take one permissible terminal prime putting the gap in [δ_h/8,δ_h/4]. Its allowed interval has length ≍Q δ_h/g≥c_x Q^a at ordinate ≍Q; its prime odds are ≫δ_h/(g log H). The initial gap is fixed up to o(1), so Q≤H/2 eventually at all nodes. Thus all used primes lie below H; increasing sequences give distinct terminal supports.

The short-interval PNT for our fixed reduced progression applies since a>7/12 (Thorner–Zaman, https://doi.org/10.1007/s00209-023-03414-3). Partial summation of 1/(p−Q) against the branch prime count, uniformly in the previous support, gives a lower bound above 1 for

    Σ_{branch p} (g/g_p)(log(1/g_p)/log(1/g))^k/(p−1)

when k is a fixed integer so that λ∫_a^{b₀}(2−v)^k dv>1. In fact the sum tends to this integral times λ: g/(g_p(p−1))=(1+o(1))/(p−Q); the ratio of the logarithms is 2−log(p−Q)/log Q+o(1), uniformly. This is the partial summation in every-window-lower-bound.md with a constant prime density λ. All gaps at least halve during nonterminal branches, so backward induction from the terminal odds bound yields a continuation sum ≥c (δ_h/g)(log(1/g))^k/(log H)^(k+1). This proves (4) with K=k+1. All constants work for every t in a sufficiently small fixed neighbourhood of x, subject to R_U→1 as above.

For each combined pattern require no further marks through H³. The probability is its full odds product times V(H³)=∏_{p≤H³}(1−1/p)≍1/log H, uniformly. Beyond H³ the independent mean loss is O(H^(−3)), so the probability of keeping the indicated margin tends to one. Distinct witness sets U can never produce the same completed pattern because only primes in the reserved class are used for corrections. Adding marks never removes a prime from gcd(m,φ(m)) that was already cancelled. Thus the earlier G(U) is always a valid lower bound for the marked value.

## Averaging parent primes over child moduli

If child primes q outside the corrective class range over a log-log rectangle u₁ L≤log log q≤u₂ L and parents p outside it over v₁ L≤log log p≤v₂ L, with fixed 0<u₁<u₂<v₁<v₂≤1, then

    Σ_q Σ_{p in rectangle, p≡1 mod q}1/p
       = (δ²+o(1))(u₂−u₁)(v₂−v₁)L².                                 (5)

We may use adjacent or closed endpoints by separating or removing the boundaries. The outer harmonic sum Σ_q 1/(q−1) is (δ+o(1))(u₂−u₁)L by the PNT in the fixed classes. On the parent side p≡1 mod q and p in an allowed class modulo M gives one reduced class mod Mq, with main term reciprocal density 1/φ(Mq) for each class. The Bombieri–Vinogradov theorem applies uniformly at every t above the lower parent cutoff since Mq≤t^(1/2)/(log t)^A there for any fixed A and large H. Its sum of maximal errors over these distinct moduli is O_A(t/(log t)^A) for prime counting against the logarithmic integral, with arbitrarily large fixed A. Partial summation against 1/t at the two endpoints and across the parent interval has total error o(1). Summing the finitely many allowed classes gives (5). This argument uses no individual prime estimate for a growing q. The analogous calculation with q in one fixed-factor dyad [cQ,dQ], Q=H^η, and a parent band H^θ≤p≤H^θ′ with 2η<θ<θ′≤1, gives Σ_qΣ_p1/p≍1/log Q. Multiplying by 1/q on that dyad gives order 1/(Q log Q).

## Critical first moment inside a fine hit

Fix ε∈(0,1). Eligible witness primes exceed Q_min=exp((log H)^ε) and lie outside the corrective class. For every such possible child q≤H let a_q be the probability of at least one selected eligible parent p≤H with p≥q³ and p≡1 mod q. Put S_q equal to the sum of 1/p on its parent list, so a_q=1−∏(1−1/p). Brun–Titchmarsh and partial summation give S_q≪L/q, uniformly (on this list p≥q³). Hence a_q=(1+o(1))S_q and max a_q=o(1). Also Σ a_q≪L² by Mertens. By applying (5) on finitely many disjoint rectangles strictly inside the triangle ε<u<v<1, where p≥q³ eventually, we obtain

    liminf (Σ a_q)/L² ≥ δ²(1−ε)²/2.

To see the probability lower bound, take any child set S with |S|≤K₀=ceil(L³). Conditional on marking S, each child has a parent with probability at least its unconditional a_q. The parent-existence events are increasing in the other independent prime bits, so Harris's inequality gives joint probability ≥∏_{q∈S}a_q. If they all occur, there is an extra set P′ disjoint from S with |P′|≤|S| that witnesses this fact; some parents can already lie in S and several children can share one parent. A union bound over all such extra sets gives

    Σ_{P′ witnessing S} ∏_{p∈P′}1/(p−1) ≥ ∏_{q∈S}a_q.

Here actual mark probabilities 1/p could have been used on the left, and their odds are larger. For U=S∪P′ the exact expansion of G(U) is Σ_{T⊂cancelled(U)} ∏_{q∈T}(q−1), because U is squarefree. Multiplying by odds(U) makes its term T=S exactly odds(P′). Every pair (U,S) occurs at most once in the preceding sum, even when a witness has several possible parents, since P′=U\S. Thus summing over child sets cannot exceed the available G(U)-weighted budget:

    Σ_{U, |U|≤2K₀} odds(U) G(U) ≥ Σ_{|S|≤K₀}∏_{q∈S}a_q
            ≥ (1−o(1))∏_q(1+a_q).

For the last inequality normalize by the full product. The induced independent bits have means a_q/(1+a_q), with total O(L²), so the count exceeds L³ with probability o(1). The logarithm of the product is (1+o(1))Σ a_q. All resulting sets have R_U→1 uniformly since 2K₀/Q_min→0. Applying (4) and the global Mertens and tail factors proves a liminf ≥δ²(1−ε)²/2 in (1): those factors lose O_{x,I,M}(L) in the logarithm. Let ε↓0 and take the fixed prime M arbitrarily large to obtain 1/2. This is a liminf bound, not an assertion of a matching upper estimate.

## Polynomial tails and moments above one

Fix b>0 and an integer k>2b; put η=b/k. Choose k disjoint fixed-factor child dyads all above Q=H^η and below c_k Q, and k disjoint parent exponent bands strictly inside (2η,1). All labels avoid the corrective class and no child dyad meets a parent band for large H. In each pair of bands use precisely one child q and one parent p≡1 mod q. By the dyad form of (5), their summed odds are ≫1/(Q log Q). The k pools are disjoint, so tuples of chosen pairs have total odds ≫H^(−b)/(log H)^k, G(U)≥∏q≥H^b, and R_U→1. The corrective patterns of (4), the Mertens factor and the post-H³ tail give (2).

For the marginal lower side of (3) take these same pairs with no other selections through H, costing V(H) on top of their odds. Outside the bands may alternatively be left free. The marginal upper follows from the fractional moment theorem in 8037e7231552192f9e0f55b598b9259f2fca8fc4 by Markov and α↑1.