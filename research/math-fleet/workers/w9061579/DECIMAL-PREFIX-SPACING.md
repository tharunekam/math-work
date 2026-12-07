# How often can triangular numbers occur as decimal prefixes?

Write T(n)=n(n+1)/2. Every prefix in this note is a positive integer in its ordinary decimal representation. A width-h extension of A is B=10^h A+b with 0≤b<10^h. The statements apply to all positive triangular numbers, and the upper bounds therefore apply to their subset S=A087597.

## Spacing on a single decimal ray

**Theorem.** For a decimal string of length L≥2 with a nonzero first digit, the number of triangular prefixes, counting the full string when appropriate, is at most

    1 + floor(log₂ L) + floor(log₂(L−1)).

The logarithmic order in L is attainable for triangular numbers. The construction below makes no assertion that the digit differences are triangular.

**Proof.** For even h, write q=10^(h/2). The exact interval criterion in [PREFIX_RESULTS.md](PREFIX_RESULTS.md) says that a triangular parent A=T(n) can have a triangular width-h extension precisely when 2(2n+1)<7q. In particular

    A = ((2n+1)²−1)/8 < (49/32) 10^h.

If the parent has ℓ decimal digits, then 10^(ℓ−1)≤A and 49/32<10, hence h≥ℓ−1. For even ℓ, the even h must satisfy h≥ℓ. Consecutive even-length triangular prefixes therefore at least double in length, starting at 2 or later. There are at most floor(log₂ L) of them. For odd lengths ℓ≥3, the next odd length ℓ' satisfies ℓ'−1≥2(ℓ−1). Since ℓ−1 starts at 2 or larger, there are at most floor(log₂(L−1)) such prefixes. The possible one-digit prefix accounts for the additional 1.

For the lower construction start with the triangle 10 of length 2. Whenever a triangular prefix A has even length L≥2, take h=L. Since A<10^L and 4(8A+1)<49·10^L, the exact criterion gives a triangular extension. Choosing the least triangular extension at each step defines one infinite decimal ray with triangular prefixes of lengths 2,4,8,16,… . The upper and lower bounds concern lengths of prefixes on a single ray, not the total number of triangles of a prescribed length.

## Bounded append widths eventually give a matching

Fix H≥1. Draw an edge from a positive triangular A to every triangular B obtained by appending 1 through H digits. On the vertices

    A ≥ (49/32) 10^(2H),

the resulting induced graph is a matching together with isolated vertices. In particular, every vertex has at most one neighbor, even when one allows all widths up to H at the same time. The same assertion holds after restricting the vertices to A087597.

**Proof.** Every retained edge has odd width, since the even-width bound above applies to its parent. A two-edge directed path would concatenate to an even extension of width at most 2H, contrary to the cutoff. If distinct parents point to the same child, their widths are distinct and odd. The longer of the two parents extends the shorter by an even width at most H. This is again impossible.

Suppose a parent A has two children of the same width u. At a triangle B=T(m)≥10^u A, the next gap is m+1>√(2B)>10^u at the stipulated cutoff. The two children cannot fit inside the interval of 10^u consecutive integers.

Finally, let B=T(m)=10^u A+b and C=T(l)=10^v A+c with u<v both odd. Set q=10^((v−u)/2), x=2m+1 and y=2l+1. The integer qx is positive and even, so the odd integer y gives |y²−q²x²|≥2qx−1. Since |C−q²B|=|c−q²b|<10^v, the triangle identities give

    2qx−1 ≤ |8(C−q²B)+1−q²| < 8·10^v+q²−1.
    
It follows that x<4·10^v/q+q/2. Substituting into 10^u A≤(x²−1)/8 yields

    A < (10^v/8)(4 + 1/(2·10^u))² ≤ (4.05²/8)10^H.

This is strictly below (49/32)10^(2H) for H≥1, finishing the proof.

## Consequence for an infinitude construction

If an infinite decimal ray has infinitely many prefixes in S, the digit lengths of those prefixes satisfy the bound above, and no fixed bound on the append width can connect them all. The unrestricted problem asks whether S is infinite, whether or not its terms share any prefixes.