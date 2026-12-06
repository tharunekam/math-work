# Integral origins on the Cremona point tables

Across all 50 integral-point files in John Cremona's elliptic-curve tables, exactly one primitive positive coefficient triple supports five of the tested coordinates in a single integral chart. It is the known triple **\((1,5,26)\)**. Its inputs are **\(1,4,24,97,17480760\)**, with square roots **\(18,105,1375,10962,833320674911\)**. No chart retains six. The test allows every rational origin and positive rational scale that produce integer coefficients and inputs. The chart origin need not itself belong to the point pool. [Original problem and earlier five-input examples](https://mathoverflow.net/questions/511399)

The input is the published list at commit 6fedd3ab463a70e52061ebc0b04832ad19fd2e01. The census reads 3,064,705 curve records and identifies all 101,772 with full rational two-torsion. On these curves it uses the 392,698 listed integral abscissas, their doubles, sums and differences in every pair, and the translates by rational two-torsion of all those points. The two signs of an ordinate yield the same abscissa. Each point count below counts an abscissa only once per source curve. All computations use exact integers. [Cremona's data and computation notes](https://johncremona.github.io/ecdata/) · [Pinned input files](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/intpts)

| Point pool | Abscissas | Individually eligible | Compatible pairs | Triples | Fours | Fives | Sixes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Published inputs with two-torsion translates | 579,054 | 36,275 | 1,109 | 87 | 10 | 1 | 0 |
| Including doubles, sums and differences | 985,110 | 43,615 | 1,127 | 87 | 10 | 1 | 0 |


The earlier W10 census searched the listed integral abscissas. The W122 generator searches treated finite Mordell–Weil group balls and used the rational-gcd bound for pairs, including an independent recovery of the five inputs on \((1,5,26)\). The present census uses the full 101,772-curve split population, augments the integral-point lists by every signed pair and double, and applies the common-origin gcd bound to entire subsets through size six. [Earlier generator census](../cremona-generators/Cremona.md) · [Earlier two-point gcd sieve](../cremona-upper-rank-two/README.md)

## A common origin for several coordinates

Use the abscissa on a monic real cubic and normalize its rational branch roots to \(0<p<q\), with the first root at zero. In an increasing chart the origin is a rational \(u>q\). A positive target coordinate \(x\) corresponds to \(T>u\), and the three ratios \((T-e)/(u-e)\), \(e=0,p,q\), must be the integers \(1+a_ix\). In a decreasing affine chart all positive target points would lie below the least source root, where the monic cubic is negative. A different branch point at infinity is covered by translation by a rational point of order two. The pools are closed under all those translations.

For an individual candidate \(T=N/D\) in lowest terms, the previously established denominator inequalities are \(N>2qD\) and \(q(q-p)D^2<pN\). The first follows from \(T/u\ge2\). For the second write \(k=T/u,\ j=(T-p)/(u-p)\). Then \(j>k\) and \((j-k)(N-pDk)=pDk(k-1)\). Since \((D,N-pDk)=1\), the positive integer \(N-pDk\) divides \(pk(k-1)\). Now \((q-p)Dk<N-pDk<pk^2\) and \(qDk<N\) imply the result. [Earlier single-coordinate bound](../projective-grids/FixedIsogenyClass.md)

For several retained coordinates \(T_i\), let \(G_0\) be their rational gcd and \(G_1\) the rational gcd of the \(T_i-p\). A rational gcd of reduced positive fractions is the gcd of their numerators divided by the lcm of their denominators. The integers \(T_i/u\) imply \(G_0/u\) is a positive integer. Likewise \(G_1/(u-p)\) is integral. Thus \(G_0>q,\ G_1>q-p\) are both necessary. On adding a point either gcd can only decrease. The verifier enumerates all subsets of up to six points meeting these inequalities and prunes a subset as soon as either fails.

Only the record 21840f2 has a surviving five-element subset. Its normalized roots are \(0,104,125\). Its five points have \(G_0=130,\ G_1=26\); the sole possible origin is \(u=130\), since \(G_0/u\) is integral and \(u>125\). More generally write \(u=n/d\), take \(L=\operatorname{lcm}(n,n-pd,n-qd)\), and use the primitive scale \(L/d\). The three coefficients are \(L/n,L/(n-pd),L/(n-qd)\). Their gcd is one, so larger allowable scales can only remove integral inputs. Direct substitution gives the five-mark control above. Every model on these pools with five marks has the displayed primitive triple up to reordering and any scale retaining all five.

## Source curves and reproducibility

For generalized Weierstrass coefficients \(a_i\), use \(z=4x\) and \(Y=4(2y+a_1x+a_3)\). Then \(Y^2=z^3+b_2z^2+8b_4z+16b_6\), in the usual \(b_i\) notation. Full rational two-torsion is equivalent to three rational roots, which are integers by monicity. The primary search uses a listed integral torsion point as a root and solves the complementary quadratic. The independent search uses congruences and integer bisection on the left increasing branch to find the least integral cubic root, then solves its cofactor. If all three roots are integers, the floor of the first critical point lies between the first and second roots, inclusive. Thus the bisection test includes every split cubic. Both methods found exactly the same roots on all 50 files. Every listed abscissa on each split curve passed the exact square test in the second pass.

The doubles and signed sums use the usual chord and tangent abscissa formulas on the monic cubic. Two-torsion translation at a root \(r\), with remaining roots \(s,t\), sends \(z\) to \(r+(r-s)(r-t)/(z-r)\). Each pool includes all finite branch roots.

These conclusions concern the pinned tables and their stated point operations. Cremona records that Sage and Magma were cross-checked and that completeness of the integral-point lists is hoped for. No result about unknown rational points follows from this census. For a target triple whose natural monic equation \(V^2=(U+ab)(U+ac)(U+bc)\) is globally minimal and has a conductor in the tabulated range, an integral input gives an integral point on the minimal model via \(U=abcx,\ V=abcy\). Thus a six-input example with these properties would require at least one coordinate outside its catalogued pool.

From an existing checkout of the pinned ecdata repository, run the independent executable verifier. It checks every input file against its Git blob identifier and compares per-file results, including positive controls. [Verifier](cremona-origin-census.cjs) · [Gcd test](common-origin-gcd.cjs) · [All 50 receipts](cremona-origin-results.json)

~~~sh
node cremona-origin-census.cjs /path/to/ecdata
~~~
