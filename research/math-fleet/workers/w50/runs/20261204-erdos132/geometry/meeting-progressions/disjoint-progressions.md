# Three-term progressions are vertex-disjoint at the eight-distance cutoff

Let a set in the Euclidean plane have at least seventeen sites, at most eight distinct distances, at most three sites per line, and at most four sites per circle. Every two distinct three-term arithmetic progressions contained in the set are vertex-disjoint. In particular their number is at most the integer part of $n/3$.

Two distinct progressions on the same line already require four sites. Two progressions on different lines can share only their intersection. If that site is the midpoint of both progressions, the earlier midpoint theorem applies. In the two other cases the five pins, translated and rescaled, take one of these forms.

| Position of the common site | Pins | Normalization |
| --- | --- | --- |
| Midpoint in one progression, endpoint in the other | $0,-u,u,v,2v$ | $u\cdot u=1$ and $c=u\cdot v\ge0$ after possibly reversing $u$ |
| Endpoint in both progressions | $0,u,2u,v,2v$ | $u\cdot u=1$ and $0<t=v\cdot v\le1$ after possibly swapping the two arms |

In both cases $t-c^2>0$. The two lines already contain three pins each. The complete squared pin distances are affine forms in $t,c$. Taking every equality among these forms and all their intersections gives the pin strata. Extra positive unused labels complete the distance palette to eight entries whenever necessary. A radius about $0$ holds at most four sites in all; the pins on each such circle reduce its exterior capacity accordingly.

For an exterior site $p$, write $r=|p|^2$, $A=|p-u|^2$, and $B=|p-v|^2$. The three labels uniquely recover its two projections $X=2p\cdot u=r+1-A$, $Y=2p\cdot v=r+t-B$. The second spoke on the $v$-line is $2B-r+2t$. On the $u$-line the second spoke is $2(r+1)-A$ for the midpoint case and $2A-r+2$ for the common-endpoint case. Each must belong to the same palette. These requirements are affine. The actual point must also satisfy
$$
 tX^2+Y^2-2cXY=4r(t-c^2).
$$
Applying the same form to differences tests every pair of selected sites. The stock Lean modules ProgressionRing and ProgressionIncidence verify the signed-distance identities, affine area determinant, circle lift, and the equal-arm circle equation. The complete cardinality census below is an ordinary exact-computation proof.

On an affine cell an admissible signed word can correspond to at most one site. If the radial capacity of words whose two spoke equations persist falls below twelve, the cell cannot supply seventeen points. All other cells are graded with the norm equation and the complete palette of allowed pair distances. At dimension two, affine sum equations give an arrangement of lines and rational vertices. Outside them, signed norm polynomials and new edge polynomials are checked along their components and at their isolated exceptional values. At a rational vertex the norm and distance calculations use exact integers. One-variable factors are processed by exact polynomial gcd and real-root isolation. A modular gcd or point filter only discards a candidate when a required exact equality is impossible.

The terminal clique test checks the actual projections and the circle capacities. A four-point collinearity is detected by planar determinants. A five-point concyclicity is detected by determinants after lifting a site to $(X,Y,r)$. When needed, the already established midpoint theorem also excludes repeated midpoint pairs within the seventeen-site graph. The normalized four end pins in the equal-arm common-endpoint case are concyclic, yielding an additional explicit circle restriction.

| Exact coverage | Common midpoint and endpoint | Two common endpoints |
| --- | ---: | ---: |
| Pin shape strata | 49 | 48 |
| Two-dimensional sections of three-parameter strata | 952 | 648 |
| Two-dimensional sections of higher-parameter strata | 2,291 | 10,765 |
| Rational arrangement vertices | 18,734,095 | 42,289,978 |
| Isolated one-variable root checks | 53,810 | 930,103 |
| Nontrivial open three-variable real decisions | 6 | 62 |
| Remaining twelve-site exterior cliques | 0 | 0 |

For the 68 open three-variable cells all the affine words, excluded sum-line equalities, signed norms, radial capacities, and allowed pair distances are encoded over the reals. The exact QF_NRA decision procedure returns unsatisfiable on every cell; the receipt carries the SHA256 of each generated input. The scalar root counts include arithmetic filters as used in each recorded batch. The two vertex counts and the chart boundaries also check independently on replay.

Use `node verify.js mixed` and `node verify.js end` in this directory to bind the full coverage to the checked-in receipts. Add `--recompute` to repeat each affine and physical graph calculation. The independent open-cell replay is `python replay-wide.py` with libz3.so.4 available. The earlier common-midpoint case is `../unequal-antipodal-frames/midpoint-theorem.md`.
