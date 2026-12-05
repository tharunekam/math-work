# Campbell cubics and common translations

## Result

On each of the seven split nondegenerate Campbell cubics in the attached source table, the six prescribed rational points cannot all become distinct positive integer inputs on a cubic $(1+ax)(1+bx)(1+cx)$ with distinct positive integer slopes. Two versions hold.

1. For any one real isomorphism of the genus-one curves, including an arbitrary translation, there is an elementary connected-component obstruction. A smooth split real cubic has two components. All positive target inputs belong to the component containing infinity, since all three roots are negative. Both signs above an abscissa lie in the same component. On the seven source curves the numbers of marked points in the identity component are respectively 4, 2, 2, 4, 4, 4 and 2. Each sextuple therefore meets both components. Any real isomorphism permutes the components.
2. Give each marked point its *own* sign and rational 2-torsion translate first. Then allow an arbitrary common rational translation, any choice of rational branch point at infinity, and any rational origin and scale yielding integral slopes. None of these operations produces six. The proof of the finite reduction and its exact exhaustion follow. There is no height cutoff on the translation or the target inputs in this assertion.

The prior archive already tested the four projective pole choices on the six original points and on a bounded generated pool. Item 2 permits any common rational translation before choosing the final affine model, even a point outside that pool. The seven inputs are derived from Campbell's construction applied to primitive sextuples of diameter at most 30. They do not exhaust the construction as the sextuple varies. The eighth row is an older signed-slope calibration.

## Reduction to an effective finite set

If the source has ordinate-square polynomial with leading coefficient C and rational roots r_i, the monic change X=Cx, Y=Cy has roots C r_i. Translate its middle root to zero and divide out a common integer-square factor in all root gaps to obtain

    E: Y²=(X+A)X(X−B), with A,B positive integers.

The conversion and each marked ordinate are verified by substitution. An input branch change on the same rational double cover is induced by translation by a rational 2-torsion point, followed by an affine change. On the abstract elliptic curve with one chosen origin, any rational isomorphism is a translation followed by an origin-preserving isomorphism. The latter between monic split cubics has positive square leading scale on the abscissa, and its ordinate may change sign. The common translation and sign choices therefore account for these choices of chart. In the resulting monic coordinates a positive target model has marks X=O+h t with O>B, h>0. Indeed the target's x=0, with ordinate 1, and every positive input lie on its unbounded component to the right of all branch points.

Write E(R)^0 as the real circle using the invariant differential dX/(2Y), measured from infinity. On its half-circle the distance decreases strictly with X from the half-period at B to zero at infinity. If S=P−Q is nonzero and P,Q have X>B, then the distance of at least one of them from infinity is at least half that of S. Its X is at most the largest abscissa of a real half of S. With s=X(S)≥B the largest abscissa is

    s + sqrt((s+A)s) + sqrt((s+A)(s−B)) + sqrt(s(s−B)) ≤ 4s+A−B.

The last inequality follows by three applications of the arithmetic-geometric mean. The half formula follows by squaring the three square roots of s+A, s and s−B with their common sign chosen to give the required ordinate product, and substituting the resulting abscissa in the doubling formula. A half exists with all three pair products nonnegative, and the remaining sign choices can only decrease the sum. This largest half is on the identity component nearest infinity. At s=B the conclusion also follows by continuity.

Fix two original labels i,j. Independently changing their signs and translating by 2-torsion allows their difference, up to a sign, to be one of $(P_i+P_j)+T$ or $(P_i-P_j)+T$ with T∈E[2](Q). The common translation cancels. Reject a label pair if any possible difference is infinity, and discard the differences outside E(R)^0. The maximum of the resulting 4s+A−B gives a rational upper bound H for at least one of the two eventual input abscissas. The program takes the least such bound among the fifteen label pairs separately on each source curve.

Write O=u/v in lowest terms. Since O is a rational point on a monic integral cubic, v=d²: for every prime dividing v the valuation of the cubic at O is −3v_p(v), an even integer. A positive rational h gives integral slopes precisely when

    h = m lcm(u+Av,u,u−Bv)/v,    m a positive integer.

It suffices to test m=1. Any positive integral inputs at some m are distinct positive integral inputs multiplied by m in the primitive model. Since gcd(u+Av,u) divides A, one has h≥u(u+Av)/(Av)>B(A+B)v/A. Existence of the small mark therefore requires

    v < A(H−B)/(B(A+B)),      Bv < u,      u² < A v H.

For each such u,v the program tests whether O is an abscissa of a rational point by the integer square test on (u+Av)u(u−Bv). For the smallest h it then checks every integer t≥1 with O+h t≤H. All arithmetic is integral or rational. Every successful test supplies a small image of i or j. Subtracting each possibility for that original source label recovers each possible common translation. It is enough to try the positive ordinate of the image since simultaneous inversion of every input reverses the common translation and preserves every abscissa. The permitted images of all six source labels are then tested for distinct positive integral target coordinates by injective matching.

## Results and checks

Rows have zero-based source indices in the adjacent curves.json prerequisite manifest. The data in common-translations.jsonl include every surviving origin and the exact pair differences. For the seven sources the denominator square root d is at most 17. Of 221,024 coprime origin candidates tested, 129 have a rational ordinate. Only seven marks across five distinct primitive target triples survive the small-mark bound. Testing the 112 resulting translations gives at most four labels with any integral image, even before imposing distinctness. The signed eighth control contributes zero additional small marks. The rank and generation of E(Q) play no role.

The positive control scrambles the five known points of (1,5,26) with independent signs, torsion shifts and a nonzero common group translation. The same algorithm recovers all five distinct inputs 1,4,24,97,17480760 and ordinates 18,105,1375,10962,833320674911. See positive-five.json. This existing model is included in Dujella's Problem 1.5 list, recorded earlier in ../published/table.json.

## Other points on the same curves

A separate test retains just one member of the archived radius-six rational point pool as an integral mark. In the chart above, write its abscissa X=N/D. At model origin O the three factor values at this mark must be integers

    d1=(X+A)/(O+A), d2=X/O, d3=(X−B)/(O−B).

They must all be at least two and have square product. Eliminating O from the first two gives

    (AD d1−N−AD)(AD d2+N) = −N(N+AD).

The program enumerates all positive divisors of N(N+AD) for N+AD−ADd1, then tests the third factor and square product. This gives every possible positive target scaling through that one rational abscissa by taking the input equal to gcd(d1−1,d2−1,d3−1) and dividing the three differences by that gcd for the primitive slopes. The earlier spacing inequality filters D≥A(X−B)/(B(A+B)), since X has denominator dividing v. The recovered group pool is already closed under rational 2-torsion by construction, so selecting any branch at infinity adds no new cases. Here the initial point pool is fixed; the other positive input points on the resulting models may be completely unrelated to it.

The 6,176 points counted per curve on the seven source models give 139 passing the spacing filter and 19 distinct primitive triples. Including the extra control gives 6,692 points, 152 passing and 21 distinct triples. The prior exact Pell projection tests all positive integer inputs through 10^120 for each of the 21 triples. The biggest count is five on the published (1,5,26) example, which had already been checked through 10^250. This separate finite calculation does not exclude larger inputs. The all-translation result in item 2 has no such restriction.

## Reproduction

Run from this directory using Python 3 with SymPy and Node.js.

```sh
python -B transport.py > common-translations.jsonl
python -B calibrate.py > positive-five.json
node point_pool.cjs 6 | python -B single_anchor.py > single-anchor.jsonl
python -B extend.py > extended-1e120.jsonl
sha256sum -c SHA256SUMS
```

The independent analytic audit checked the circle bound, all three arithmetic-geometric-mean terms, and the endpoint s=B. It did not independently reproduce the origin counts. The earlier fixed-isomorphism finiteness theorem uses Siegel and does not itself provide the effective H above. Its source is math-work commit 6a64d35e45d223d5ae2d51bc6f1d1d31f5cfaa42, research/math-fleet/workers/w10/runs/20261204T2007Z-mo511399-harmonic-squares/README.md.
