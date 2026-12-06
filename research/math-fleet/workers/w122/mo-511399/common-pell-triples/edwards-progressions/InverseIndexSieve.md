# Rational Edwards parameters with six positive integral abscissas

The three nonsingular Edwards curves in the table have exactly the listed integer abscissas k≥2 with rational ordinate. The last column gives the positive ordinate in the same order. The negative ordinate and sign symmetries follow from the equation.

| d | All k≥2 | Corresponding positive y |
|---|---|---|
| 67/4225 | 8, 10, 13, 17, 26, 65 | 65, 13, 10, 260/29, 25/3, 8 |
| 31/9075 | 18, 20, 26, 33, 55, 120 | 55, 33, 2475/109, 20, 18, 121/7 |
| 149/28749 | 14, 21, 27, 76, 111, 10934 | 111, 37/2, 259/16, 777/55, 14, 86913/6257 |

The same all-height computation on 67/3267 gives exactly 7,9,11,26,99. On 89/69312, independently found from three integer-coordinate pairs in the parallel search, it gives exactly 28,30,32,57,76,342. All ten parameters with five or six indices in the larger initial box are determined at all heights across 262 local or Pell classes. The sole new index on these ten curves is 10934, which gives the third six-index list. The independent 89/69312 control contributes 31 further square classes. Each uses the proven effective height bound and complete positive norm-one orbits of [RichEdwardsParameters.md](RichEdwardsParameters.md).

## Inverse enumeration

Write d=n/b in lowest positive terms, n,b≤H, n≠b. At k≥2 the Edwards condition is b(k²−1)(nk²−b) a positive square. For fixed b,k write b(k²−1)=f w² with f squarefree. All numerators, including those that were never visited explicitly, are determined by the finite progression search

    n=(b+f u²)/k²,    1≤u≤sqrt((Hk²−b)/f).

The integrality of n is equivalent to u²≡w² modulo L=k²/gcd(k²,f). Indeed f w²=b(k²−1). For a prime-power p^e exactly dividing L, let a be the valuation of w. If 2a≥e then u must be zero modulo p^ceil(e/2). Otherwise, at an odd prime one gets the two residues ±w modulo p^(e−a). At two the same residues work and one must also add 2^(e−a−1) when e−2a≥3. These are precisely all roots of unity after division by p^a; for the two smallest exponents repeated residues are deduplicated. The Chinese remainder theorem enumerates the resulting progressions. A partial nonnegative residue already exceeding the upper bound can be discarded. All retained n are integral, positive, distinct for the fixed b,k, and checked coprime to b. The implementation keeps exact small integer arithmetic in its finite domain.

| Parameter and index box | Distinct parameters | Positive square incidences | CRT progressions visited | Integers checked in those progressions |
|---|---:|---:|---:|---:|
| H=6000, k≤2048 | 21,886,326 | 55,482 | 12,369,597 | 12,550,418 |
| H=50000, k≤1536 | 1,519,848,526 | 517,410 | 77,614,654 | 80,049,537 |

In the second box the numbers of parameters with zero through six indices are 1,519,343,944, 492,733, 10,982, 767, 90, 8, 2. In particular only the first two tabulated parameters have six indices in this box. After identifying symmetric pairs with integral ordinates under (k,y)↔(y,k), the largest number of remaining labels is four. On the split quotient with t=1/k² the coordinate interchange gives t′=(t−d)/(t−1), the two-torsion translate at the root 1. Thus counting both halves of an integer pair does not supply independent generators.

Both boxes reproduce independently the full earlier H=3000,k≤128 census, with 23,820 incidences in that overlap. The first box contains 104 newly selected curves with ≥3 indices. The attached group calculation runs on each of them, testing exactly 70,164 words, 280,656 abscissas and 18 candidate origin quotients. It recovers no common positive chart with two marked inputs in these finite pools. The deeper pools on 67/4225 and 67/3267 use radii 20 and 32 respectively, again recovering no common chart with two marks. A further 636 new or enlarged source pools in the second box give 48,810 words, 195,240 abscissas and 160 origin quotients. They recover the positive primitive chart (3,4,5779) at inputs 1 and 481 with ordinates 340 and 2779700. For initial four-or-more labels these latter radii are 15,10 or 5 for at most two, three, or at least four retained generators; the three-label pools have radius 3. These are finite group searches on the split Legendre quotient. Separate whole-group work classifies individual destination classes.

Run `node verify-inverse-edwards.mjs`. The options `small`, `large`, `indices` and `groups` select independent portions. See D. Moody, [Arithmetic progressions on Edwards curves](https://csrc.nist.gov/pubs/journal/2011/02/arithmetic-progressions-on-edwards-curves/final), for the earlier progression construction and the distinction between coordinates and curve models.
