# Complete bounded principal length spectrum by trace divisors

Let n≥2, s,t be the registered projective generators, and let Γ(n) denote the inverse image of {±I} under reduction of integral determinant-one matrices modulo n. Here the two global signs are identified. We compute *all* hyperbolic PSL₂(ℤ)-conjugacy classes in this kernel of cyclic word length at most an arbitrary prescribed bound E. The input need not be prime or squarefree. Both classes and their inverses are counted unless actually conjugate in PSL₂(ℤ).

## Positive normal forms and cyclic length

In the free product C₂*C₃, write L=su=T and P=su⁻¹=[[1,0],[1,1]]. Every hyperbolic class is conjugate to a cyclic positive word containing both symbols: cyclically reduce the free-product word and start at an s syllable. A single symbol gives a parabolic. Two resulting positive words give the same conjugacy class exactly when related by a cyclic rotation, by the cyclically reduced normal-form conjugacy criterion for a free product. Write its cyclic positive run lengths as a₁,…,a_j, starting at L, thus j is even. Its minimum word length over all integral conjugates is

    a₁+⋯+a_j + j.

Indeed an L-starting, P-ending representative has this length by the four-endpoint formula (96a6c76d892ddf5db67966e886270fde8032c8bb). Its powers repeat these runs without merging, so its stable translation length equals that same number. Stable length is invariant under conjugacy and bounded above by based word length, proving minimality. The cyclic tuple taken up to rotation by an even number of runs retains the complete oriented PSL₂(ℤ)-class.

## Divisor parametrization

A positive representative M of such a class has strictly positive entries and integer determinant one. Because Γ(n) is normal, M≡eI (mod n) for one of e=±1. Put

    M = [[e+nx, nq], [nr, e+ny]].

The determinant is one precisely when x+y=kn and qr=xy+ek for an integer k. Its positive trace is 2e+kn²>2, hence k≥1. Conversely every positive choice with these identities gives such a principal matrix. In an L-starting and P-ending chart the first row dominates the second and the first column dominates the second. Thus we can require

    e+nx ≥ max(nq,nr) ≥ min(nq,nr) ≥ e+ny > 0.

In particular x≥y. For each k and e, enumerate x in the resulting finite interval, y=kn−x, and enumerate the positive divisors q of xy+ek (and r the complementary divisor). Undo maximal integer column subtractions to recover the cyclic tuple and its exact length. Deduplication uses that tuple, preserving different PSL conjugacy classes that an orientation-reversing outer automorphism might exchange.

Put λ=(3+√13)/2, α=λ^{1/4}, and J=diag(1,−1) for norms. The sharp estimate for a cyclic syllable spelling gives spectral radius ≤αᴱ. It follows a hyperbolic trace τ must satisfy τ⁴−4τ²+2 ≤ floor(λᴱ+λ⁻ᴱ). This last floor is exactly tr([[3,1],[1,0]]ᴱ) for integer E≥1, by the conjugate eigenvalue −1/λ and 2λ⁻ᴱ<1. Thus the entire search in k stops at the first k with (kn²−2)⁴−4(kn²−2)²+2 larger than this integer. It uses integer arithmetic only. The estimate follows directly by grouping the rotations between the translation runs and using ||Tᵃ||≤α^{|a|+1}. The sign of an integral rotation does not affect the operator norm.

## Odd girth and the physical registers

For odd n the projective graph has an odd loop Tⁿ. Its shortest odd return has length equal to the least odd cyclic length of a kernel class. Conjugation and cyclic rotation preserve both parity and the principal condition. The kernel has no elliptics: s and u or u⁻¹ are not scalar modulo n, and neither are their conjugates. A parabolic conjugate to tʲ has minimum length |j| and lies in Γ(n) exactly when n divides j. A hyperbolic class is odd exactly when its reduction mod 2 is an odd permutation in SL₂(𝔽₂)≃S₃. These elements are precisely the nonidentity trace-zero matrices. Consequently only even k are relevant at an odd level. At even levels the same permutation character descends to the finite group and makes the graph bipartite. The signed and projective shortest odd lengths agree: a projective shortest word containing a rotation realizes both signs in SL₂(ℤ/n), and a pure translation relation already has positive sign.

We find the odd systole by bounding first with n and improving as classes appear. At each k we retain every class attaining the current minimum, including ties with the parabolic. The elementary exact arithmetic enumerator is commit 1d236c108f6da3536b94e29a0dfb4caeea4861fd. Its output at 35ee678debfe6dfbe9792f708fe48c97ff3c7b51 contains 105 odd levels, including all odd 3 through 199 and selected further levels through 357. A separate four-generator matrix BFS (82bb965bbac31d0985eced2e45bb7bd8e8a7dd6a) computes the first same-layer edge in both marked finite graphs. Its 68 physical results at 2 through 65 and four additional moduli reproduce the divisor method exactly.

At n=27 the two parabolic returns are joined by shortest hyperbolic classes at length 27. At n=31 the first odd length is 27. At 119 it is 39; at 257 it is 43; at 357 it is 47. The first equal-depth edge occurs at exactly half the preceding even integer. This finds its radius directly from integral divisors and avoids enumerating the full finite modular group.
