# Three-section extension packing: weight at most 34

Conditional on the regular F_3^7 translation model of (v,k,m)=(2187,3,27) with 112 short directions and 109 hosts, as in ../CAP-SECTIONS.md, ../SECANT-MATCHING.md and ../HOST-SECTION-PACKING.md. Independent of all Bose search reservations. No unrestricted root solution or Lean acceptance is claimed.

## Theorem

Every vector three-space R satisfies W(R)<=34, improving the bound 35. Consequently the ternary [108,7] code has fourth generalized Hamming weight d_4>=74 (previously 73).

By HOST-SECTION-PACKING the result holds if R is a host, and in all other cases W(R)<=35. Suppose W(R)=35. Let n be the number of short directions in PG(R), and b,c,d the numbers of hosts meeting R in vector dimensions 2,1,0. Since individual short weights are at most 12 and the projective plane cap bound is 4, n is 3 or 4. From 3W=4b+c-13 and b+c+d=109, we get 105=96+3b-d, hence b>=3. The b projective lines have pairwise disjoint nonshort footprints of size at least two. For n=4 there are nine nonshorts, hence b<=4. For n=3 there are ten, but b=5 would require five secant lines despite only three short pairs; hence b<=4 here too.

There are 40 four-spaces U containing R, and every direction outside R belongs to exactly one. Therefore

    sum_U W(U)=40*35+(108-35)=1473.

If U contains a host, W(U)<=36 by HOST-SECTION-PACKING. Otherwise, let B,C,D count host intersections with U of dimensions 2,1,0. Then 3W(U)=4B+C-40 and B+C+D=109 give W(U)=23+B-D/3. W(U)>=37 requires B>=14, and W(U)>=38 requires B>=15.

If U contains no host, the b fixed intersection lines in R remain exactly those B intersection lines that lie in R. Indeed, any host meeting R in dimension two meets U in dimension exactly two (or it would be contained in U). Conversely, a host whose two-dimensional intersection with U is in R meets R in dimension two. All B line footprints are disjoint on nonshort directions. Thus every U of weight at least 37 would give an extension of the fixed b-line packing in PG(R) to at least 14 lines in PG(U).

## Exhaustive local extension test

Normalize the n shorts of R to ternary labels 1,3,9 for n=3 or 1,3,9,13 for n=4, using a linear change of basis. The three shorts are independent because S is a cap; a fourth quadrangle point has all three coordinates nonzero and can be normalized by rescaling basis vectors. In U identify R with x_4=0. If any exterior short exists, choose it as the fourth basis vector, label 27. This last transformation fixes R pointwise, so it does not change the b prescribed lines. Thus the cap enumeration is exhaustive up to this normalization, with 756 candidate caps for n=3 and 312 for n=4, including the case with no exterior short. Both enumerations use all 40 points, 13 lines in R and 117 not in R; the second asserts the upper cap size 10 after enumerating, rather than imposing a cap cutoff.

Enumerate all b-subsets of the 13 lines in R and retain precisely those with disjoint nonshort footprints. For each normalized cap extend using only the 117 exterior lines, deleting those conflicting with a fixed footprint. Test for a packing of 15-b or 14-b further footprints. Every larger packing contains a subset of the respective size keeping all b fixed lines.

| n | b | fixed line patterns | possible total B>=14 |
|---|---|---:|---|
| 3 | 3 | 13 | none |
| 3 | 4 | 3 | none |
| 4 | 3 | 20 | 14 only, and only with 10 shorts in U |
| 4 | 4 | 4 | none |

In particular no B>=15 is possible. All 20 patterns in the sole surviving row have a packing of size 14 for some cap of size 10; this does not assert geometric realizability.

The primary replay branches on a nonshort point of minimum available footprint frequency: either choose one footprint containing it, or skip the point. All pruning uses the count of remaining nonshort points (at least two per footprint) or the number of remaining footprints. The independent replay constructs lines by full coordinate spans rather than the sum/difference formula, tests cap extensions by direct triple incidence, and solves the disjoint-footprint clique problem by greedy coloring (a proper coloring bounds clique size). Both give identical complete stdout.

For n=3 or b=4 every U has weight at most 36, contradiction to 1473>1440. For n=4,b=3, every U of weight 37 has 10 shorts and therefore six shorts outside R. Distinct U have disjoint exterior directions, so at most floor((112-4)/6)=18 can have weight 37. All other U have weight at most 36. This gives sum_U W(U)<=40*36+18=1458<1473, again a contradiction. Thus W(R)<=34 in every case.

## Exact execution receipt

Sources: point-packing.cpp (6735383e1f6556fcd40a95daa334e2d4b11e8bcd, blob d371e9896ddcb3c7266551252fac1808b400d129), clique-replay.cpp (33c25c15f6cfcd76d46c0fc4a4a0a6047f295d3a, blob e72742c1d25a689c3cb87f7d24e14d8ad61c4995). Both remote contents were fetched at those immutable commits and matched the local executed Git blob identifiers.

    g++ -O3 -std=c++17 point-packing.cpp -o point-packing
    ./point-packing
    g++ -O3 -std=c++17 clique-replay.cpp -o clique-replay
    ./clique-replay

All four commands exited zero. Primary recursion visited 52,897,640 nodes; independent clique recursion visited 4,134,769 nodes. Local SHA256 source digests respectively cc773f715a4cccf7db6451d6bba70b1ae37dfb9bd9ef68831df284b98ed4325d and 31971061bc2f326bef68798515cc12dc11e13e9daf35a226685e623d6b3dd2e1. Identical stdout SHA256 cb82eaaa219569207b252cb5f1d21cac7a51855e3671c3283cdd5120ce3faf35. Here -1 denotes no 14-packing, not an exact lower packing maximum; columns correspond to cap sizes n through 10.

    n=3 b=3 patterns=13
    13: -1 -1 -1 -1 -1 -1 -1 -1
    n=3 b=4 patterns=3
    3: -1 -1 -1 -1 -1 -1 -1 -1
    n=4 b=3 patterns=20
    20: -1 -1 -1 -1 -1 -1 14
    n=4 b=4 patterns=4
    4: -1 -1 -1 -1 -1 -1 -1

This is a necessary obstruction only. The registered existential theorem remains open.
