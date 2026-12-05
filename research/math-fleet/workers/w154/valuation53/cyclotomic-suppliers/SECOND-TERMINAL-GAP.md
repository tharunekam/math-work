# A short interval for the second Mersenne terminal

Let a=v₂(n)=2ᵗm for an even unitary perfect n, with even a and odd m. Consider a free cyclotomic component at d>1 dividing m, with an odd number of distinct prime divisors. Put s=d/rad(d), L=2ᵗs and X=2ᴸ. The [component identities](GENERAL-DIVISOR-BUDGET.md) give W=1/H for its ordinary product, where H is the cyclotomic factor normalized by its leading power of X. They give the least terminal 2X−1 and the bound

    X(1−H) ≥ 1− X/(X²−1).

If s≥3, the second smallest terminal has prime exponent v satisfying

    L+3 ≤ v ≤ L+2^(t+1)−1.

For t=1 this forces the two Mersenne primes of exponents **2s+1 and 2s+3**, for a non-squarefree index d with any odd support and any repeated odd factors of n. Moreover, if t≥3 *no nontrivial squarefree index of odd support can be free*. These conclusions concern individual components even when every other component is charged.

## The first missing double on the path to the least terminal

Choose one child of every nonterminal. Since each ordinary prime has at most one supplier, the choices partition the vertices into paths, one per actual terminal. If cₖ=1+2ᵏ(X−1) is composite for some 2≤k≤L−1, then along the path up from c₁=2X−1 let j≤k be the first rank at which the contiguous sequence c₁,… fails. The last contiguous vertex c=cⱼ₋₁ is 1+2^(j−1)(X−1); the product along the prefix equals 2^(j−1)X/c. If its path continues, its next prime is ≥4c−1, since 2c−1 is absent and every multiplier is even. The remaining segment has product less than (4c)/(4c−2) by [the path bound](SINGLE-TERMINAL-PARTS.md), also an upper bound for the empty continuation. Thus the main path has product P with

    1−1/P < (1−2^(−j))/X ≤ (1−2^(−k))/X.

A component in this case has another terminal by the single-terminal classification, since the exceptional component with L=2 has no rank 2≤k≤L−1. For each of the other paths ending at a Mersenne prime 2ʷ−1, the same path bound gives 1−1/Pᵢ<2^(1−w). These are distinct odd exponents, starting at v. The product inequality 1−∏(1−yᵢ)≤∑yᵢ bounds the total gap, with

    1−H < (1−2^(−k))/X + (8/3)2^(−v).
    2^(v−L−k) < (8/3)/(1−2ᵏ X/(X²−1)).

When k≤L−1, the right side is at most 40/7<8 since X≥4. For k≤L−2 the improved bound is 40/11<4. Therefore v≤L+k+2 or v≤L+k+1, respectively.

For s≥3, take D=2ᵗ and k=2D−1≤L−2. Since X=(2ᴰ)ˢ≡−1 modulo 2ᴰ+1, cₖ has the proper factor 2ᴰ+1. The rank k is odd, L even, and v odd, so v≤L+k. The lower bound v≥L+3 follows from the first exponent L+1. At L=4 one can also take c₃=121, and v≤9 forces v=7.

## Squarefree odd-support indices when t≥3

In fact c₂=4X−3 is compulsory whenever X≥32. A free odd-support part omits 3, since W<X/(X−1)<4/3. If the path up from c₁ missed c₂, multiplier 4 would give 4c₁−1=8X−5 divisible by 3 (L is even); multiplier 6 supplies 3 inside the same free part, also impossible. The next vertex would be absent or at least 8c₁−1. Hence P<(2X/c₁)(8c₁/(8c₁−2))=8X/(8X−5). The main normalized gap is then less than 5/8. All other terminal exponents are at least L+3 and together add less than 1/3 to the normalized gap. But 1−X/(X²−1)>23/24 for X≥32.

For s=1 we have L=2ᵗ. The terminal 2^(L+1)−1 can only be prime if 2ᵗ+1 is prime. Thus t must be a power of two, by the usual factorization for odd powers. For t≥3, this would give 4 dividing t, L≡6 modulo 10 and X≡9 modulo 11. But 11 then properly divides the compulsory c₂. This rules out all such squarefree odd-support indices.

## The common congruence for t=1

Now take t=1 and s≥3, with no prime-power assumption on d or s. The twin Mersenne exponents imply s≡2 modulo 3. All vertices exceed X, and every vertex is 1 modulo 3 since a different residue would supply 3 in the same part. A step on a selected path of multiplier smaller than X can have no odd factor: every odd factor other than the selected child is another ordinary vertex exceeding X, while the selected prime occurs only once. Thus all such multipliers are powers of two with odd exponent.

Put u=1/X. The normalized Möbius product for (1+u)H begins with a *positive* factor 1+uˡ for the least prime l dividing d. Its logarithm is at least uˡ/(1+uˡ), strictly exceeding the absolute logarithmic contribution of all subsequent terms, bounded above by u^(l+2)/(1−u²). Thus W<1+u. Also (X−1)(1−H)≥(X−1−1/X)/(X+1)>1−3/X. These are exactly the two weight inequalities required by the [finite path certificate](FINITE-SUPPLIER-PATHS.md). It uses only these inequalities, the allowed path multipliers, the Mersenne terminal exponents and modular obstructions to the proposed vertices.

The exact Lucas–Lehmer test for the two exponents rules out every odd 3≤s<209. For s≥209, exhaust all odd residues r modulo 1260 for which both 2r+1 and 2r+3 are coprime to 1260. Search every selected forest through rank 34 without forbidding any vertex. The only class with an unresolved leaf is r=1259. A surviving leaf need not represent a prime forest. In every deleted class both path bounds and every proper factor test are exactly as in the earlier certificate; the absolute lower bound s≥209 makes the prime and horizon comparisons valid even when r is small.

For the residue 1259 we also exclude each of thirty individual omissions, including ranks 1 and 2 with offsets 1 and 3. All thirty searches through rank 34 together visit 1,489 states and have no unresolved leaf. This forces the ordinary primes 2X−1, 4X−3 and 1+2^(j−2)(4X−1), 3≤j≤30. The seven binary-valuation searches in the same certificate exclude each 2≤v₂(s+1)≤8. Therefore **161280 divides s+1 for every free component with a non-squarefree index of odd support at t=1**. In particular, letting D count divisors s>1 of m/rad(m) satisfying this congruence and having both 2s+1 and 2s+3 as Mersenne prime exponents, the disjointness of the least terminals gives

    τ(m) ≤ R + 2 + D.

Here R is the total multiplicity of repeated odd primes. At most one odd-support squarefree part can use terminal 7; d=1 and all even-support parts together allow at most one more free index by the existing divisor budget. For instance if no prime factor of m is 2 modulo 3, then D=0 and τ(m)≤R+2.

The interval proof and its finite arithmetic implications have been independently reviewed. These statements currently have written and integer-replay evidence. Run both scripts to check the modular class enumeration and the original 25 path exclusions.

```sh
python3 odd_support_class_search.py
python3 supplier_path_certificate.py
```
