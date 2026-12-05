# The exact maximum number of initial old gaps at every height

For every positive H and m, let F(H,m) be the maximum, over ordinary B₃ sets A of integers, of the number of d in {1,…,H} for which md∈A−A. Both finite and infinite A may be tested; finite rows attain the following maximum over all A.

| Height | F(H,m) |
|---|---:|
| H=4 | 3 |
| H=8 | 5 |
| Every other positive H | ⌈H/2⌉ |

The unique gap pattern exceeding ⌈H/2⌉ at height 4 is {1,3,4}, and at height 8 it is {2,5,6,7,8}. At m=1 witnesses are {0,1,4} and {0,6,8,13}. Scaling gives examples for every m. At every height all upper-half gaps form a sum-free set and are realized by the separated two-point construction of SharpModularOldGapCapacity.md. All comparisons below are exact. The proof combines elementary counting with a finite search over prescribed gap patterns and explicitly bounded binary prefixes. It does not impose any finite ambient cutoff on A.

## Padding with anchors

Fix an alleged violation, write G={d≤H:d≥1,md∈A−A}, L=|G|≥⌈H/2⌉+1, and g=min G. Write T for the maximum number of vertices of A in H+1 consecutive sites of one residue class modulo m. The Sidon property pins the endpoints of each nonzero gap. If u+v=w with u,v,w∈G, the positive arcs of lengths mu,mv must be the two successive arcs of a path whose outside arc has length mw. This is the Triangle Fact of Girão et al., *Induced subgraphs of induced subgraphs of large chromatic number*, Claim 1, §3.1. It follows by expanding the equality of differences as equal triple sums and balancing the directed endpoints. In particular 2d∉G for every d∈G.

Let R_w be the number of u with u,u+w∈G. Each old w∈G has at most 2(T−2) ordered decompositions w=u+v, since the intermediate vertex of its actual arc lies strictly between its endpoints. Also R_w≤2(T−2). For this count write mw=p−q. The third vertex of the corresponding path lies below q in [p−mH,q) or above p in (p,q+mH], with at most T−2 choices on each side.

Consider t anchors of one residue in a quotient interval of span K. Adding md to an anchor z, d∈G, gives a proper signed triple except when z is the negative endpoint of that gap. Proper signed triples have multiplicity at most two, with equality exactly when their positive vertices exchange roles while the negative vertex stays fixed. This follows from the B₃ equality of the associated ordinary triple sums. The coarse bound (t−1)L≤2(H+K) follows by discarding at most one anchor per gap. With t=T,K≤H, it gives T≤8 under a strict violation.

There are at most t(T−1) discarded (d,z) pairs, since each anchor then is the lower endpoint and the upper endpoint lies within the next H quotient steps. For each unordered pair of distinct anchors a,z, a duplicated padded value requires a lower vertex b<min(a,z) with b≥max(a,z)−mH, at most T−2 choices. All padded values occupy at most H+K−g+1 quotient sites because d≥g. Hence
$$
 tL\le H+K-g+1+t(T-1)+\binom t2(T-2).
$$
For the T anchors a₁<…<a_T in a segment of span K≤H there is a better duplicate count. For a_i<a_j the interval ending at a_j of quotient span H already contains the first j anchors. A possible lower b preceding a_i is one of its first i−1 anchors or one of at most T−j other points. Summing (i−1)+(T−j) over i<j gives 2 binom(T,3). Thus
$$
 TL\le 2H-g+1+T(T-1)+2\binom T3.
$$
For T=5,6,7,8, the ratio [T(T−1)+2 binom(T,3)]/(T/2−2) equals 80, 70, 224/3, and 84 respectively. Since L>H/2, this proves T≤4 for every H≥84.

A further bound used to reduce finite enumeration comes from the R_g third vertices and the two endpoints of mg. These t=R_g+2 distinct anchors lie in the progression of quotient span 2H−g from p−mH through q+mH. The coarse inequality gives (R_g+1)L≤2(3H−g), and the sharpened inequality gives (R_g+2)L≤3H−2g+1+(R_g+2)(T−1)+binom(R_g+2,2)(T−2). The same inequalities with w in place of g on the diameter side apply to every w∈G; since w≥g, the computed upper bound for R also bounds all R_w.

## Binary constraints and the infinite tail

If g>H/4, each old d≤H/2 excludes the distinct upper-half site 2d. This injects the low sites into the missing upper-half sites, contradicting a strict violation. So 4g≤H.

For the zero-extended indicator f of G, on [g,H+g] the number of double hits of f(x)+f(x−g) is R_g. The number of holes is H+1−2L+R_g. In particular if every R_w≤R, there are at most R−1 holes and R double hits on the entire interval. Prefix enumeration can reject a branch as soon as either global bound is exceeded.

For H≥84, T≤4 gives R≤4 and at most four ordered decompositions per old output. There are at most three holes and seven total failures of the rule f(x)+f(x−g)=1. The first g-block [g,2g−1] misses at most three values. The third g-block [3g,4g−1] misses at most seven, because failure at a residue requires at least one failure at one of its first three g-block positions. If g≥8, select an old w between 3g and 3g+7 inclusive. Its number of ordered decompositions using the first full g-block is at least g−8. The missing entries destroy at most six. Comparing g−14 to the upper bound four gives g≤18. Smaller g already satisfy this bound.

For any Y≥g, summing f(x)+f(x−g) over [g,Y] shows that at least (Y−g+1−(R−1))/2 sites through Y are old. If these are all odd, at most U=ceil((g+R−1)/2) odds in that interval are missing. An even w with Y<w≤min(H,2Y−2(2U+2(T−2)+1)) has at least (2Y−w)/2 ordered decompositions into positive odds ≤Y. After deleting at most 2U spoiled pairs, this exceeds 2(T−2), impossible. Therefore, as soon as an all-odd prefix has length Y>2(2U+2(T−2)+1), iterating this implication rules out all even sites through H. A strictly larger-than-half set cannot have such a prefix.

For the infinite tail the replay enumerates prefixes with each 1≤g≤18 through length 60, with R=T=4 as above. It rejects doubles d,2d, excessive ordered decompositions or translates at any old value, excessive holes or double hits, and all-odd prefixes satisfying the bootstrap. It uses no inverse gap oracle in this tail. No branch reaches length 60. Thus it excludes every H≥84, independently of the ambient row.

## Finitely many smaller heights

For 1≤H≤83 it suffices to test the possible smallest values g≤H/4. The exact local T upper bound for each (H,g) comes from enumerating all normalized ordinary B₃ rows in [0,83], incrementing them in ascending order and checking the new triple sums against the old ones and each other. Record the span and minimum adjacent gap of each row. Restriction to a single residue and division by m take any T-anchor cluster to one of these rows: if two sites had quotient spacing less than g, they would witness a smaller member of G.

The two padding bounds above give further upper bounds for T and for every R_w. The checker enumerates binary decisions for G in increasing order after fixing the minimum. In addition to the tail tests, it uses the stronger finite hole bound R−(2(⌈H/2⌉+1)−H−1), discards prefixes that cannot attain the required cardinality, and may reject a locally impossible exact gap pattern using decide_prescribed_old_gaps.js. In particular, all completed patterns are checked by that exact inverse decision. Its completeness proof is in InverseGapRealizability.md. The search returns exactly the two exceptional patterns listed above. Both are directly realizable, so every asserted maximum follows.

Replay with `node verify_all_height_gap_extremum.js` in this directory. The complete deterministic counts are shown below. This is a finite integer checker and mathematical theorem. Upstream Erdős 41 concerns the unrestricted growth of the original vertices and remains open here.

```json
{
  "finiteHeights": 83,
  "exceptional": [
    [
      4,
      [
        [
          1,
          3,
          4
        ]
      ]
    ],
    [
      8,
      [
        [
          2,
          5,
          6,
          7,
          8
        ]
      ]
    ]
  ],
  "localNormalizedRowCounts": [
    null,
    1,
    83,
    3308,
    74232,
    694722,
    628972,
    16
  ],
  "finiteBinaryNodes": 2643606,
  "finiteIdentificationNodes": 7253962,
  "tailDepth": [
    30,
    27,
    30,
    31,
    33,
    34,
    36,
    29,
    34,
    35,
    40,
    41,
    44,
    47,
    50,
    53,
    56,
    59
  ],
  "tailNodes": 206698
}
```
