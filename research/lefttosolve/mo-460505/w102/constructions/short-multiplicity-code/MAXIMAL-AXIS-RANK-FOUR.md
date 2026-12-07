# A maximal short axis bounds every rank-four section by 36

Suppose an axis \(p\) has weight 12 in the [regular ternary host model](../WEIGHTED-CAP-SECTIONS.md). Then every four-dimensional vector subspace has short weight at most 36. In the associated length-108 code \(d_3\ge72\). This holds for all maximal-axis profiles, irrespective of their second moment.

Assume otherwise. By the [rank-four section theorem](RANK-FOUR-WEIGHT-38.md), a space \(K\) of weight \(W\ge37\) contains ten positive shorts forming a cap \(O\), and no other shorts. The possible \((W,a,b)\), where \(a\) counts full host planes and \(b\) crossing host lines, are \((37,0,14),(37,0,15),(37,1,10),(38,0,15)\). At least \(s=12,15,9,15\), respectively, of these crossing lines are secants; write \(s\) below for the actual number.

At most three ambient hosts miss all of \(O\). Indeed the \(10+3W\) host incidences on \(O\) exceed the number of hosts meeting it by exactly \(3a+s\): a contained host hits the cap four times, a secant line hits it twice, and all remaining hosts that meet \(O\) hit it once. Thus the number missing \(O\) is \(109-(10+3W)+3a+s\le3\) in the four rows. Any outside short is on at most ten hosts meeting \(O\), since these have disjoint neighborhoods inside \(O\). Its degree is at most 13, so its weight is at most four. In particular the weight-12 short lies in \(O\).

Fix any \(x\in O\) and let \(E_x\) be its unique tangent plane. The nine secants from \(x\) to the other points of \(O\) each have two nonshort points outside \(E_x\); a secant missing \(x\) has precisely one nonshort point outside \(E_x\) and one on \(E_x\). There are 18 nonshort points outside \(E_x\), since its complement contains 27 points, including nine cap points.

Call a secant hosted if it joins two cap points sharing a selected host. There are \(6a+s\) hosted secants, and let \(k_x\) be the number through \(x\). Count their ordinary nonshort point incidences outside the tangent. There are \(6a+s+k_x\). A nonshort point has exactly one ambient host, so it can be counted twice only at one of the three diagonal points of a quadrangle in a full contained host. Each such diagonal point is counted at most twice. Consequently
\[
                 6a+s+k_x\le18+3a,\qquad k_x\le18-3a-s .
\]
The four rows imply \(k_x\le6,3,6,3\), respectively. But the weight-12 short has degree 37 and three distinct short neighbors per host, hence all 111 other shorts are neighbors, including all nine other points of \(O\). This contradicts \(k_p\le6\) and proves the bound.
