# A sufficient bound of 1500m for every target

For every integer m≥3 and every integer c≥1500m, the countably infinite complete graph has an exact c-coloring in which every infinite induced complete subgraph avoids exactly m colors.

The earlier [5000m proof](quantitative-bound.md) gives the parity argument and an independent-draw construction. Here sampling repeated multisets without replacement lowers the required anchor order. Stacey and Weidl developed the locally sparse four-set method. Ranđelović used random four-sets with the paired opposite-edge coloring and parity argument. The quantitative changes here are the balanced four-role samples, the explicit local probability bounds and the resulting sufficient coefficient. [Stacey and Weidl, 1999](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, Section 3](https://arxiv.org/html/2512.04233v1#S3).

## Balanced four-role samples

Take S≥42, r=ceil(S/2) and q≥9S. In each of four disjoint roles place seven copies of each of q points in uniformly random order, independently across the roles. Use the first M=6q+floor(q/6) positions. The four role entries at one position form one four-point support. In each retained support we identify two pairs of opposite edges crossing between roles {1,2} and {3,4}. The two within-side edges keep their original, distinct colors. We need supports to share no cross-edge and any S points to contain fewer than r supports.

For two different positions the probability of an equal point within one role is p=6/(7q−1)≤43/(50q), since q≥43. The probability of a shared cross-edge is (2p−p²)²≤4p². Thus the expected number of conflicting pairs is at most 2(37/6)²(43/50)²<57.

Fix an S-set, with aᵢ points in role i, and r different sampled positions. The probability that all those positions lie inside the S-set is

```text
product over four roles of (7 aᵢ)ᵣ / (7q)ᵣ,
```

where the subscript denotes the falling factorial. If any 7aᵢ<r the probability vanishes. Otherwise the arithmetic-geometric mean inequality at each factor j=0,…,r−1 bounds it by ((7S/4)ᵣ/(7q)ᵣ)^4. Set t=q/S. Relative to (1/(4t))^(4r), this last bound gains a factor at most

```text
exp(−2 r(r−1) (4/S − 1/q) / 7).
```

Indeed log(1−x)−log(1−y)≤−(x−y) for 0≤y≤x<1. Apply this to each nonzero factor of the ratio and sum j; any zero factor already gives the result.

Count pairs consisting of an S-set and r sampled positions contained in it. There are C(4q,S)C(M,r) candidates. In the usual binomial estimate for C(4q,S), retaining the falling-factor correction gives

```text
C(4q,S) ≤ (4eq/S)^S exp(−S(S−1)/(8q)).
```

Bound C(M,r) by (eM/r)^r. With d=37/6, r≥S/2 and M≤dq, the factor (2edt)/(4t)^4 is less than one, so its r-th power is at most its (S/2)-th power. Combining the estimates, the expected number of dense events is at most B^(S/2), where

```text
B = [d e³/(8t)] exp(−(1−2/S)(4−1/t)/7 − (1−1/S)/(4t)).
```

For 9≤t≤10, the magnitude in the exponent is at least (40/42)(4−1/9)/7 + 41/1680 > 11/20. With x=11/20, the bound eˣ≥1+x+x²/2+x³/6 exceeds d(2.72)³/72. For t≥10, the first exponent term alone exceeds 1/2 and e^(1/2)≥13/8>d(2.72)³/80. Since e<2.72, we get B<1 throughout. The expected number of dense events is less than one.

The total expected obstructions are less than 58, so some sample has at most 57. Delete one position per obstruction as needed. At least M−57≥6q+5 positions remain because q≥378. Arbitrary deletion gives every lower cell count. The [finite balanced model](balanced-six.md) independently checks the small occupancy formula used for the individual-target results.

## Realizing the prescribed total

The cases 3≤m≤809 and the triangular-plus-one and triangular-plus-two families have the all-total proofs recorded in [the coverage index](../symbolic-coverage.json). Otherwise let k be the least order with T(k)=k(k−1)/2≥m. We have k≥41 and T(k−1)+3≤m≤T(k). Choose h∈{1,2} so x=m−h has parity opposite to T(k). Set S=k+1, r=ceil(S/2) and N=36S.

For every n≥N, take q=floor(n/4)≥9S. Pad with at most three unused anchors. The retained system has capacity E≥6q+5, hence 2E≥3n. Every selection of s anchors has internal palette T(s)−2F, where F counts its fully selected supports. At s≤k−1 its palette is at most T(k−1)<x. At s=k it has the wrong parity. At s=k+1 the palette is at least T(k+1)−2(r−1)≥T(k)>x, which also excludes x on every larger set.

Now T(N−1)+2≤648(k+1)²+2<1500(T(k−1)+3)≤1500m. For the strict inequality, the difference on its right and left is 31,426 at k=41, has positive first difference there and constant second difference 204. If c≥1500m, choose the least n with T(n)≥c−h and T(n)≡c−h modulo two. Then n≥N. Consecutive orders of a fixed triangular parity differ by at most three, so the even deficit T(n)−(c−h) is at most 3n−6. Select half that many supports, within capacity. Give the infinite tail the one-color or two-color extension for h described in the earlier proof. The full graph has exactly c colors and all infinite subsets avoid m.

[quantitative-1500.mjs](quantitative-1500.mjs) checks the rational inequalities and polynomial differences exactly, and tests the parameter selection through m=100,000. Run `node quantitative-1500.mjs` to reproduce [the arithmetic record](quantitative-1500-report.json). The construction and quantified argument are mathematical research. Native Lean verification remains pending.
