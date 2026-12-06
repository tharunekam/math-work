# Exact maximum on 36 marked point pools

On each of 36 elliptic curves with four known positive inputs, the largest set of points in the specified group search that can give distinct positive integral inputs on one positive integral coefficient triple has size **four**. This holds over every rational choice of origin and positive scale and every choice of branch point at infinity. Among 258,815 rational abscissas counted per curve, the necessary common-origin tests leave exactly one subset of size four on each curve. The original marks realize that size.

| Sources | Curves | Rational abscissas | Largest compatible subset |
|---|---:|---:|---:|
| Earlier common-Pell and B6 curves | 23 | 163,928 | 4 on each |
| B18 and related specializations | 13 | 94,887 | 4 on each |
| All sources | 36 | 258,815 | 4 on each |

| Subset size | One | Two | Three | Four | Five | Six |
|---|---:|---:|---:|---:|---:|---:|
| Subsets passing the necessary bounds | 451 | 220 | 145 | 36 | 0 | 0 |

For each source, generate all signed combinations of the point at zero and the four marked points with sum of absolute coefficients at most eight. Include translates by all rational points of order two. Keep each distinct finite abscissa once. The [earlier 23-curve calculation](../b6-vieta/PositiveChartReplay.md) ruled out six and reported a maximum of four among the enumerated charts. Testing whole subsets also excludes five for every chart on these pools. The 13 further sources comprise the varying family at \(n=6\), two rational Pell specializations in primitive coordinates, eight integral linear B18 specializations, the fixed-input-40 example, and the quadratic Pell example with \(b=126341910121084791117461465062952339\). [Earlier sources](../b6-vieta/positive-chart-sources.json) · [Additional sources and exact ordinates](marked-additional-sources.json)

Normalize the three rational roots to \(0<p<q\). An admissible origin \(u>q\) must make \(z/u\) and \((z-p)/(u-p)\) integers for each retained coordinate \(z\). For a nonempty subset these conditions require \(\gcd_{\mathbb Q}(z)>q\) and \(\gcd_{\mathbb Q}(z-p)>q-p\). A coordinate \(z=N/D\) in reduced form must also satisfy \(N>2qD\) and \(q(q-p)D^2<pN\). Compute a rational gcd by taking the gcd of the numerators and the lcm of the denominators. Appending points can only decrease these gcds, so a failed subset has no surviving supersets. Moving a finite branch point to infinity is covered by the two-torsion translates. [Bounds and branch-point argument](CremonaOriginCensus.md) · [Earlier rational-denominator estimate](../projective-grids/FixedIsogenyClass.md)

The result concerns the finite signed group pools specified above. Integral points outside those pools are a separate question. The [per-source counts](marked-pool-results.json) preserve the necessary-test totals. Run the replay from this directory using Node.

~~~sh
node marked-pool-replay.mjs
~~~
