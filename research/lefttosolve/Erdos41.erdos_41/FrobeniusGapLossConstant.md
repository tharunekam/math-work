# Exact leading constant for finite Frobenius dilation loss

For an n-site ordinary integer B₃ row A of diameter at most Dn³ let D_A be its finite positive gap set. Write m_s(n,D) for the smallest value of |{d∈D_A:d/s∉D_A}|/n² over such rows. For every odd prime power s≥3, and also for even prime powers s≡1 modulo 3, the lower and upper limits in n satisfy

    lim_{D→∞} (log D) liminf_{n→∞} m_s(n,D)
      = lim_{D→∞} (log D) limsup_{n→∞} m_s(n,D) = log s.

Both bounds hold for the ordinary integer gap sets and for every sufficiently large n at the upper bound. The case s=3 strengthens the earlier interval averaging construction in *FrobeniusGapChains.md*: disjoint residue labels allow unreduced integer lifts in physical chains. At s=2 every gap misses, since D_A and 2D_A are disjoint for B₃.

## Unreduced lifts of modular affine cycles

Assume a cyclic group of order v∼Q³ holds a modular B₃ set C of size (1+o(1))Q, invariant under the permutation x↦s x+t. Representatives may be picked with 0≤t<v. For a fixed h partition each orbit, in forward order, into as many disjoint segments of length h+1 as possible, discarding its remainder. The number of fixed points of the j-th iterate in the entire group is at most gcd(s^j−1,v)≤s^j−1, since its affine fixed-point equation is one linear congruence. All orbits through length K therefore contain O_s(s^(K+1)) points in total. For each fixed K>h, the discarded fraction on longer orbits is at most h/K. First taking Q→∞ and then K→∞ proves that the segments retain (1−o(1))Q sites.

Lift each segment start to a positive integer c≤v, and use the actual iterates

    c, sc+t, …, s^h c + t(s^h−1)/(s−1).

The residue labels are all distinct and belong to C. An integer triple collision reduces to a modular collision, which recovers the same labels and therefore the same sites, even though some physical lifts exceed v. Every site is ≤(1+1/(s−1))s^h v. A gap between two non-starts divides by s to a gap between their two predecessors. Consequently the missing gap count is at most the number of starts times the row size.

## A quartic line carrying affine Frobenius for every odd prime power

Take a projective linear fractional transformation φ over F_s of order four. If 4 divides s−1 use a diagonal element of order four. If 4 divides s+1 use the cyclic subgroup F_(s²)^*/F_s^* of PGL₂(F_s) acting on the two-dimensional F_s-space F_(s²). These cases exhaust odd s. Write φ(x)=(ax+b)/(cx+d), with ad−bc nonzero.

There are s+1 distinct projective solutions of θ^s=φ(θ). For c≠0 the degree-(s+1) equation cθ^(s+1)+dθ^s−aθ−b=0 has derivative cθ^s−a, and any common root would imply ad=bc. Its roots never annul the denominator. For c=0 the polynomial of degree s is separable and the extra solution is infinity. Since φ² is a nonidentity Möbius map, at most two solutions are fixed by φ². Choose any other solution. The Frobenius iterates of θ are φ^j(θ), so θ has degree four over F_s. In particular it is finite.

Let Q=s^m with m odd. Then θ remains quartic over F_Q. In the degree-four extension take the logarithms of the projective line represented by 1 and θ+u for u∈F_Q, in the cyclic quotient F_(Q⁴)^*/F_Q^*. Its period is v=(Q⁴−1)/(Q−1) and its size is Q+1. If two triple products agree projectively, polynomials P,Q' obtained as monic products of the finite factors have degrees at most three, with missing factors represented by 1. The polynomial P−λQ' vanishes at θ, for a nonzero scalar λ. It vanishes identically, so P and Q' have the same degree, λ=1, and their factors agree. This proves ordinary modular B₃ including all repetitions.

Multiplication by cθ+d sends the s-th powers of the vectors 1 and θ to cθ+d and aθ+b. These span the original line since ad−bc≠0. The s-power automorphism permutes the base field too, so the entire projective line is preserved after this scalar multiplication. On its cyclic labels the induced action is x↦s x+t with t the class of cθ+d. This supplies the required affine permutation.

## The additional even prime powers

If s is an even prime power congruent to 1 modulo 3, choose λ∈F_s^* of order three, and a nonzero θ satisfying θ^(s−1)=λ. Its s-Frobenius orbit θ,λθ,λ²θ has length three. It stays of degree three over F_Q for Q=s^m with 3∤m. In the ordinary multiplicative group F_(Q³)^* the logarithms of the affine line θ+F_Q form a Q-site modular B₃ set of period Q³−1, by the monic cubic comparison of *FrobeniusGapChains.md*. After the s-power map multiply the line by λ^(−1) to recover it. The published arguments here make no claim for even prime powers congruent to 2 modulo 3 except the exact obstruction at 2.

## Passing to all ranks and the exact limit

For fixed h choose an admissible Q≥2n as small as possible. Consecutive admissible powers of s differ by a factor at most s², so Q≤2s²n for all sufficiently large n. The retained segments have capacity greater than n. Keep enough full segments and, if needed, a prefix of one further segment to obtain exactly n points. There are ceil(n/(h+1)) starts. Thus for a constant C_s independent of h there are n-site rows of diameter at most C_s s^h n³ and missing fraction at most 1/(h+1)+1/n for all sufficiently large n (the lower threshold on n may depend on h). Taking h=floor(log_s(D/C_s)) proves the upper asymptotic constant log s.

For the lower bound apply *FiniteAffineGapCycles.md* at height s. Set j=ceil(log_s(18D)+3log_s(log D)) at large D. Then (18D/s^j)^(1/3)≤1/log D, so the vertex deficit e(D,s) is at least (1−o(1))(log s)/(log D). The edge deficit bound u(1−u) there consequently has lower leading constant at least log s. This proves the asserted equal limits and sharp dependence on the cubic price.
