# All fifth-binomial coincidences for the seven five-term LCM ratios

Let B(n) denote the positive integer binomial(n,5) for n≥5. For each multiplier r that can arise from the ratio of products of two five-term blocks with equal LCM, the following table now lists **all** integer pairs 5≤N<M for which B(M)=r B(N). No overlap, disjointness, or LCM-compatibility condition is imposed.

| r | All (N,M) |
|---:|---|
| 4/3 | (19,20) |
| 3/2 | (14,15) |
| 2 | (9,10) |
| 3 | none |
| 4 | none |
| 6 | (5,6), (7,9) |
| 12 | (7,10) |

The [first paper](https://github.com/tharunekam/math-work/pull/132) established the five unrestricted ratio equations 3/2, 2, 4, 6 and 12, and excluded disjoint LCM-compatible candidates for 4/3 and 3. This supplement removes the LCM restriction from the latter two equations. The theorem lists seven specified ratios, not every rational ratio of two binomial coefficients. Writing F(x)=x(x²−1)(x²−4), the equation is aF(y)=bF(x), where r=b/a and x=N−2, y=M−2. LAST_TWO.md gives the proof and exact field models.

For the two new ratios, Magma computed the full rational divisor groups (both free of rank four). The four chosen arithmetic generators have index three at 4/3 and index one at 3; the proof keeps the former multiplier throughout. A signed integral to the chosen point at infinity, the explicit lower bound for nonzero abelian logarithms, and two integer lattices give x<10^13 with no assumptions on the LCMs. One terminal implementation uses a continued-fraction determinant strip; a second enumerates a Farey tree. The second found precisely (17,18) in 1,660 possible directions at 4/3 and none in 1,683 directions at 3. Both compare exact integer products.

Consequently exactly four repeated LCM pairs occur among **all** five-term blocks. In each case the second start is the first start plus one.

| Earlier block | Later block | Common LCM |
|---|---|---:|
| 1–5 | 2–6 | 60 |
| 5–9 | 6–10 | 2,520 |
| 10–14 | 11–15 | 60,060 |
| 15–19 | 16–20 | 232,560 |

All four overlap. To verify the table of actual LCMs, apply F(N−2)=120 B(N) and check the original blocks directly at each listed pair, with first terms N−4 and M−4. This is additional to the disjoint length-five result, and no part of it asserts an arbitrary-length solution.
