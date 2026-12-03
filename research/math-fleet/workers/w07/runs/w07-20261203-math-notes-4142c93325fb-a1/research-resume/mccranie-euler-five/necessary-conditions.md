# Euler exponent five in a hypothetical three-prime solution

The exponent-five case remains open in this audit. Throughout, k≥3 is odd and kσ(n)=(k+1)n+k−1. All prime divisors of n exceed k. Its Euler form is n=M qᵉ with M a square, q prime and q≡e≡1 modulo 4.

## Modulo three and two exact divisibilities

In fact q≡1 modulo 12 for every such solution, with any number of distinct prime factors. If q≡−1 modulo 3, then σ(qᵉ)≡0 since e is odd. Also M≡1 since 3 does not divide n, so n≡−1. The two sides of the original equation would be 0 and −(k+1)+k−1≡1 modulo 3. Hence q≡1 modulo 3, giving the assertion.

Now take e=5. Then σ(q⁵)≡6≡0 modulo 3, while n≡1. Thus 2k≡0 modulo 3. Write N=k+1, S=σ(M), D=NM−kS, g=NM−qD, and U(X)=1+X+⋯+X⁵. The exact identities are

    g q⁵ = kS + (k−1)(q−1),
    g U(q) = NM + (k−1)q.

The first follows by multiplying the original equation by q−1 and collecting. For the second, multiply the first by q, subtract g, and use g=qkS−(q−1)NM. In particular g is positive, odd, and divisible by 3. The identities imply

    k divides H_g(q) = gq⁵+q−1,
    N divides F_g(q) = gU(q)+2q.

For every admissible g neither polynomial has a rational root. H_g is strictly increasing, and any rational root must be 1/t with t a positive integer, forcing g=t⁴(t−1) even. F_g is positive on [0,∞) and negative on (−∞,−1], using U(X)=(X+1)(X⁴+X²+1). A root −m/n between −1 and 0 with m,n positive and coprime would give

    g(n−m)(n⁴+n²m²+m⁴)=2mn⁴.

The quartic factor is odd, greater than one, and coprime to mn, a contradiction.

Consequently the divisibilities give quantitative restrictions for every rational slope, including negative additive errors. If u≥1, t is any integer and h=uq−tN, then

    N ≤ |g Σ_(j=0)^5 hʲ u^(5−j) + 2h u⁴|
      ≤ (6g+2) max(u,|h|)⁵.

The first integer is obtained by multiplying F_g(q) by u⁵ and reducing modulo N, and is nonzero by rational rootlessness. Replacing N with k, h with uq−tk, and F with H gives

    k ≤ (g+2) max(u,|uq−tk|)⁵.

No inversion modulo k or N is needed.

## What comparable primes permit

Fix a real A≥1 and restrict all three primes to (k,Ak]. Write n=xᵃyᵇq⁵ where a,b are positive even. For every sufficiently large k, the only possible unordered ordinary exponent pairs in this range are {2,2} and {2,4}. Each forces a positive odd multiple of three of bounded size to be a particular integer gap.

To see this, for a nonempty set I of prime slots replace each factor σ(sᶜ)/sᶜ there by s/(s−1), and retain the exact factors in all other slots. Let L denote the resulting product and B the product of the displayed denominators. The positive integer G=B(kL−N) satisfies

    0 < G ≤ (k−1)B/n + 2k B Σ_(s∈I) 1/[sᶜ(s−1)].

Indeed the true abundance differs from N/k by (k−1)/(kn), and in each replacement the product of the other two factors is at most (5/4)²<2. Set d=|I|+Σ_(s∉I)c; then B≤(Ak)ᵈ and s−1≥k. The individual terms on the right are at most 2Aᵈk^(d−c), and the first is at most Aᵈ k^(1+d−Σc).

If a,b≥4 take I to consist of all three slots. Here d=3, each c≥4, and the upper bound tends to zero. If one ordinary exponent is 2 and the other at least 6, take I to be the larger ordinary exponent and the Euler exponent. Here d=4 and both saturated exponents are at least 5. This again contradicts G≥1 for large k. Both arguments are effective for fixed A.

For {2,2}, the integer g above is bounded. Directly, S≤(5/4)²M<2A⁴k⁴ and q>k, so g≤2A⁴+A for k≥3. In particular there are effectively finitely many comparable-prime {2,2} solutions for which uq−tN is bounded, for any fixed u≥1 and integer t; the first rational-slope bound gives an explicit cutoff. The second bound does the same for uq−tk. The conclusion follows for every member of these families without enumerating primes.

For {2,4}, label the primes x⁴,y²,q⁵. Taking I={x,q} gives the bounded integer

    G=kxq σ(y²)−N(x−1)(q−1)y².

It is odd and divisible by 3, by the mod-three restrictions above. The error bound gives G≤5A⁴ for all k≥3. The available argument supplies no contradiction for every bounded value in either case. It also leaves configurations with unbounded ratios to the smallest prime.

## Obstruction to a fixed congruence sieve

For every prescribed modulus m and every pair a,b of positive even exponents there are unit residues for the three prime slots and an odd multiplier satisfying the original equation modulo m. At all odd factors of m choose p≡r≡q≡1 and k≡0. Impose the same congruences modulo 3 if necessary. At the 2-part choose p≡r≡−1 and q≡5, enlarging the 2-part to a multiple of 8 when necessary. Then pᵃ=rᵇ=σ(pᵃ)=σ(rᵇ)=1 in the residue ring. At the integer test data p=r=−1, q=5, the rational multiplier is

    k=(5⁵−1)/(5+5²+5³+5⁴)=781/195.

Its odd numerator and denominator give an odd 2-adic unit modulo every power of two. Combine the prescriptions by the Chinese remainder theorem. Distinct primes in these classes, all greater than any chosen positive representative k, exist by Dirichlet's theorem. Thus fixed congruence tests and prime-unit requirements alone cannot eliminate e=5. The construction imposes no exact equality over the integers.
