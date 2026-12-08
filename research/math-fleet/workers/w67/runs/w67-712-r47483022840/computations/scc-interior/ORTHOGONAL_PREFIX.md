# Orthogonal residual in the prefix inequality

Assume both parts of the finite weighted bipartite tournament have masses A,B at least one. At normalized threshold one, take the B-order prefix of mass one from VARIANCE_DUAL.md with its existing scalar price h>0. Extend its coordinate to all of B, and set \(f(x)=(1-x)/(2h)\) on [0,1], zero elsewhere. For an original B row of outgoing mass V write \(r=(1-V)_+\).

On the prefix the difference between the scalar expression \(h r^2+(1-x)V\) and its lower bound \((1-x)-(1-x)^2/(4h)\) is at least \(h(r-f(x))^2\). There is equality for V≤1. For V≥1 the additional term is nonnegative. The scalar line uses all \(hD_B\); its portion outside the prefix is exactly \(h\int_{1}^{B}r^2\). Thus the full scalar excess dominates \(h\int_0^B(r-f)^2\), using the original B row residuals after the deleted A weights have been accounted for by their weighted incidence cost in RETAINED_SOURCE_VARIANCE.md. The original B orientation remains constant on each vertex interval.

Split B at every vertex boundary and at the prefix endpoint. For a resulting interval J with length \(\ell\), average f on J and split the integral into the squared error of this average and the integral of the variation of f around that average. On a prefix piece the latter, after multiplication by h, is \(\ell^3/(48h)\). On outer pieces it vanishes. Cauchy applied to the first term over all intervals gives the simultaneous lower bound
\[
 \frac hB (Z_B-1/(4h))^2+
      \sum_{\text{prefix pieces }J}\frac{|J|^3}{48h}
 \ \ge \frac hB(Z_B-1/(4h))^2+\frac1{48h\,m^2}
\]
where m is the number of B vertices. The last inequality follows by convexity of the cube, as at most m prefix pieces have total length one. This is valid for any order, weights, retained set and cover; it adds to the A-row inversion surplus from PREFIX_SURPLUS.md, since the two estimates are for distinct inequalities.

Apply this estimate with multiplier a and its part reversal with price j and multiplier b. Writing \(Z=Z_A+Z_B\), the aggregate moment gain is at least
\[
  (Z-z_0)^2/C,\quad z_0=1/(4h)+1/(4j),\quad C=B/(ah)+A/(bj).
\]
This follows from weighted Cauchy. An upper bound on C may be substituted. Include the two positive finite-atom gains separately. For any normalized stationary strict violation \(0\le Z<1/2\). The scalar price estimate in THIRTEEN_PREFIX_SURPLUS.md already used \(Z\le1/2\) and therefore left the additional nonnegative term \(T(1/2-Z)\) unused, with \(T=a\lambda_A+b\lambda_B\). Add it to the moment square and minimize over \(0\le Z\le1/2\). The minimizing value is the projection of \(z_0+TC/2\) onto [0,1/2]. This gives an explicit rational lower correction. For reserved variances use \(h=(3-\eta_B-b/2)/a,\ j=(3-\eta_A-a/2)/b\); setting the reserves to zero suffices in the accompanying order-fourteen test.

## Three size patterns at fourteen vertices

As previously, the large-mass part exceeds 27/10, the small part exceeds one, the part masses satisfy \((A-1)(B-1)>1/2\), and all except the first weight of each side are at most 3/4. Nine sources of weight below 1/4 imply that at most five weights have weight at least 1/4. Iterate the counts on A and B subject to this bound. Water-fill the source penalties under each pair of mass bounds, add the two retained-prefix surplus gains, then add the preceding orthogonal correction. Only four count/size cases need subdivision into A,B mass rectangles of width 1/10. All other cases use one price or are infeasible.

| Large side | Small side | Empty cells | Price cells | Weakest strict lower bound |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 5 | 41 | 188 | 655502232704369/655335917424000 |
| 7 | 7 | 41 | 258 | 2510652576842958883/2510506998182204000 |
| 6 | 8 | 11 | 10 | 36358777912511880337/36336797738177384448 |

Run node verify_fourteen_orthogonal_prefix.mjs for a standalone exact rational replay. At fourteen positive vertices only the eight-large, six-small pattern remains after these exclusions and the earlier support reductions. No bound on larger supports follows from the finite table; the orthogonal estimate itself holds on arbitrary finite support.

At order fifteen the same verifier also excludes a six-vertex larger side with a nine-vertex smaller side. The 28 quartile pairs comprise 13 empty and 15 priced cells; the smallest lower score is 7568051263700076631/7566467526507859200. This calculation needs no mass subdivision.
