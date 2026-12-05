# Exact word lengths of two infinite families of strict local maxima

Let α=((3+√13)/2)^(1/4). For the registered S,T generators of SL₂(ℤ/n), consider the integral matrix

    B=T³ S T⁻³ S⁻¹ = [[10,3],[3,1]].

Its eigenvalues are β=(11+3√13)/2=α⁸ and β⁻¹. Thus the displayed eight-letter word attains the upper spectral-radius bound α⁸ from [the W03 cyclic shear estimate](https://github.com/tharunekam/math-work/blob/277cef904c4ba684cc930a297acf6683f4d8746f/research/math-fleet/workers/w03/runs/20261203T1025Z-mo515077/deep-theory/layers.md).

## The trace comparison

Suppose a word representing a mixed scalar z=uI modulo n has integral matrix C. If V is any other determinant-one lift of z, write C=uI+nX and V=uI+nY with the same integer representative u. Subtracting the determinant expansions gives

    u (tr X−tr Y) = −n(det X−det Y).

Since gcd(u,n)=1, the traces of C and V are congruent modulo n². A word reaching the projective image can lift either sign; changing C to −C preserves its trace magnitude.

If V=B^t is such a lift and 2 tr(B^t)≤n², every admissible C satisfies |tr C|≥tr(B^t)=α^(8t)+α^(−8t)>2. A shortest spelling for a mixed scalar contains both generator types. The W03 inequality bounds its spectral radius by α^length, after rotating the word into translation runs paired with rotations. The hyperbolic trace identity and strict increase of x+x⁻¹ for x≥1 imply length≥8t. The original eight-letter spelling repeated t times proves equality. This also applies in the projective quotient. The cyclic-permutation and inverse-word lemma in [scalar-local-maxima.md](scalar-local-maxima.md) then gives length exactly 8t−1 for every generator neighbour.

## Levels from an off-diagonal entry

Define U₀=0, U₁=1, Uₖ₊₁=11Uₖ−Uₖ₋₁. For each k≥2 put nₖ=3Uₖ, uₖ=Uₖ−Uₖ₋₁. Cayley–Hamilton gives B^k=UₖB−Uₖ₋₁I. Both off-diagonal entries are 3Uₖ and the diagonal difference is 9Uₖ, so B^k≡uₖI modulo nₖ. The sequence grows strictly from U₁; in fact Uₖ₊₁≥10Uₖ, and 1<uₖ<nₖ−1. Hence this is a mixed scalar involution, using determinant one. Its trace 11Uₖ−2Uₖ₋₁ is positive and strictly less than nₖ²/2 already for Uₖ≥11. The exact length is **8k**.

| k | nₖ | uₖ | word distance |
|---|---:|---:|---:|
| 2 | 33 | 10 | 16 |
| 3 | 360 | 109 | 24 |
| 4 | 3,927 | 1,189 | 32 |
| 5 | 42,837 | 12,970 | 40 |

## Levels from a trace

Define Lⱼ=tr(B^j)=βʲ+β⁻ʲ, so L₀=2, L₁=11, Lⱼ₊₁=11Lⱼ−Lⱼ₋₁. For every j≥1 set n=3Lⱼ and u=Lⱼ−1. Applied to B^j, Cayley–Hamilton now gives

    B^(2j)=Lⱼ B^j−I ≡ (Lⱼ−1) I  (mod 3Lⱼ),

because B≡I modulo 3. Again 1<u<n−1 and determinant one makes u an involution. The trace of this integral lift is Lⱼ²−2<n²/2. Thus **the exact word distance is 16j, and all its generator neighbours have distance 16j−1**, in both G and Q.

| j | n=3Lⱼ | u | word distance |
|---|---:|---:|---:|
| 1 | 33 | 10 | 16 |
| 2 | 357 | 118 | 32 |
| 3 | 3,894 | 1,297 | 48 |
| 4 | 42,477 | 14,158 | 64 |
| 5 | 463,353 | 154,450 | 80 |

This provides an explicit sequence of lower bounds on the registered diameters. With natural logarithms,

    limsup (diam SL₂(ℤ/n))/log n ≥ 2/log α = 6.69588742…

Indeed log(3Lⱼ)=8j log α+log 3+o(1). The construction holds for infinitely many even and odd levels since Lⱼ modulo two follows the period-three sequence 0,1,1. It identifies the actual distance of the displayed elements without presuming they attain the diameter or that their sphere is largest. At n=33, for example, the mixed scalar is at 16, the largest sphere is at 17, and the diameter is 22 in the independently checked full histogram.

These conclusions concern exact vertices and diameter bounds for the original MathOverflow question. The registered general theorem still requires one peak for the entire sphere sequence at every modulus.
