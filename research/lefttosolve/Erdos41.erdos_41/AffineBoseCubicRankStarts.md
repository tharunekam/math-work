# Exhaustive unit-cubic starts on affine Bose–Chowla cubic charts

For every prime q≤127, every normalized affine Bose–Chowla chart in F_(q³) which can supply even two ranks under a_i≤i³ was tested, over every primitive generator. The maximum chart-only length is **11**, attained only at q=11. Both distinct eleven-site rows have ordinary unrestricted integer extensions to depth 18 and neither has one to depth 19. The separate projective quartic chart search uses a different multiplicative group and is not part of these counts.

## Exact normalization and enumeration

Fix F=F_(q³), write M=q³−1 and Q=q²+q+1, and let g generate F*. The conventional chart consists of exponents of a line θ+F_q, with θ outside F_q. Its residues are an ordinary B₃ set modulo M: equality of two products of three factors (θ+t_i) makes two monic cubics at θ agree. Their difference has degree at most two; the minimal polynomial of θ has degree three. Thus the polynomials and their root multisets agree. Multiplication of the line by a nonzero field element and replacement of the primitive generator preserve the chart condition.

Subtract the first selected integer site from all sites. This preserves ordinary B₃ and weakens no cubic deadline. The normalized chart in F is a line through 1, of form 1+yF_q with y outside F_q, and its origin exponent 0 belongs to the row. For α=g^u, gcd(u,M)=1, the residue exponent k lies in the line if and only if α^k−1 is in F_q y. For nonzero α^k−1 its line identifier is log_g(α^k−1) mod Q. A second rank must have a positive exponent r≤8. Each such r with a nonscalar line identifier determines the entire chart: scan all k in increasing order against that identifier until the next rank deadline fails. Distinct repeated starting identifiers for the same u are counted once. The origin-to-second-rank test covers all translated ordinary representatives drawn from a single full residue chart; allowing gaps cannot improve the greedy increasing prefix. This chart-only test uses one copy of each residue in the normalized period [0,M); ordinary extensions outside the chart are addressed separately for the two eleven-site seeds.

The [replay](verify_affine_bose_cubic.js) constructs each prime field extension from a monic irreducible X³+aX+b certified to have no root, factors M, verifies a primitive element, checks the entire logarithm cycle without a repeated nonzero element, and tests the maximizing ordinary integer row by enumerating all three-multisets. The combined sweep used 4,447,566 primitive-generator choices and 35,568,138 generator/line choices consistent with the second deadline.

| q | Primitive generators | Candidate generator/lines | Maximum rank |
|---:|---:|---:|---:|
| 2 | 6 | 36 | 2 |
| 3 | 12 | 78 | 3 |
| 5 | 60 | 450 | 5 |
| 7 | 108 | 828 | 7 |
| 11 | 432 | 3420 | 11 |
| 13 | 720 | 5700 | 6 |
| 17 | 2448 | 19434 | 8 |
| 19 | 2268 | 18006 | 5 |
| 23 | 4680 | 37224 | 5 |
| 29 | 9504 | 75834 | 4 |
| 31 | 7920 | 63216 | 4 |
| 37 | 14256 | 113814 | 4 |
| 41 | 27552 | 220020 | 5 |
| 43 | 22680 | 181194 | 5 |
| 47 | 47520 | 379698 | 4 |
| 53 | 58752 | 469608 | 5 |
| 59 | 99120 | 792354 | 4 |
| 61 | 55296 | 442104 | 4 |
| 67 | 75600 | 604416 | 4 |
| 71 | 122688 | 981084 | 4 |
| 73 | 129600 | 1036296 | 4 |
| 79 | 127008 | 1015668 | 4 |
| 83 | 263520 | 2107422 | 4 |
| 89 | 320400 | 2562348 | 4 |
| 97 | 304128 | 2432376 | 5 |
| 101 | 412080 | 3295734 | 4 |
| 103 | 342720 | 2741076 | 4 |
| 107 | 471744 | 3773052 | 4 |
| 109 | 369360 | 2954214 | 4 |
| 113 | 570240 | 4561080 | 4 |
| 127 | 585144 | 4680354 | 4 |

## The two complete q=11 rows

The first seed is [0,3,15,28,35,93,169,228,577,631,1053]. Exhaustion of all increasing integer extensions under the unit cubic bound gives counts at ranks 12 through 19 of 30, 316, 1289, 2100, 1042, 140, 4 and 0. An 18th-rank row is [0,3,15,28,35,93,169,228,577,631,1053,1392,2029,2739,3324,4029,4895,5211].

The second seed is [0,1,25,52,61,196,217,311,324,680,890]. Its rank counts are 58, 910, 4658, 8571, 4531, 632, 14 and 0. An 18th-rank row is [0,1,25,52,61,196,217,311,324,680,890,1172,1871,2495,3248,3864,4525,5782].

In the continuation search, let P and T be the exact existing pair- and triple-sum sets of a true B₃ row A. A larger x is valid precisely when 3x is absent from T, 2x is absent from P, every 2x+a is absent from T, every x+a is absent from P, and x+p is absent from T for every p∈P. This compares each two of the four categories with 0,1,2,3 copies of x; within each category existing uniqueness applies. Every allowed integer up to the next rank deadline is tried, so the zero counts are exhaustive computational receipts for the two concrete prefixes. They do not restrict arbitrary unit-cubic rows to rank 18.

## All remaining prime powers through 128

The [prime-power replay](verify_affine_bose_prime_powers.js) covers q=4,8,9,16,25,27,32,49,64,81,121,125,128. It constructs F_(q³) as a single extension of the prime field, using a monic degree 3e polynomial when q=p^e. The class of X runs through a cycle of all q³−1 distinct nonzero elements. This verifies that every nonzero residue is a unit and hence the quotient is a field, independently of the primitive-polynomial prefilter. The subfield F_q is recognized by logarithms divisible by q²+q+1. The normalized affine line and deadline tests are identical to the prime case.

The additional 3,430,620 primitive presentations yield 27,437,652 eligible generator/line pairs. The respective maximum ranks are 4,8,9,6,4,8,4,4,5,5,4,4,5. With the prime sweep this covers **63,005,790** generator/line pairs across **every prime power through 128**. The overall maximum remains eleven and q=11 still supplies the only two complete maximizing rows. The [exact prime-power receipt](receipts/affine-bose-nonprime-fields.json) includes the defining polynomials and every normalized seed of length seven or more.
