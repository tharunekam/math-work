# Rank-four sections have weight at most 38

Consider the regular ternary 109-host completion described in [the original section bounds](../WEIGHTED-CAP-SECTIONS.md). Every four-dimensional vector subspace \(K\) has \(W(K)\le38\). If \(W(K)>36\), its support in \(\operatorname{PG}(K)\) consists of exactly ten points, all of positive weight. Each projective plane of \(K\) meets this ten-cap in one or four points. Equality \(W(K)=38\) forces a specific partition of the 30 other axes and constrains the weights in all 13 exterior fibres.

## A support of weight above 36 blocks every plane

Fix a nonzero form on \(K\) with kernel \(E\) and average the weights of all 27 ambient hyperplanes obtained by extending that form across a three-dimensional complement. Every point outside \(K\) is in one third of these extensions. The hyperplane identity \(W_H=24+3A_H\) therefore implies
\[
                  W(E)+(108-W(K))/3\ \ge\ 24 .
\]
If \(W(K)>36\), every plane \(E\) contains a positive short.

Let \(n\) count these positive shorts and \(a_i\) count the planes meeting them in \(i\) points. A ternary plane has at most four cap points. Hence \(a_0=0\) and \(1\le i\le4\) for occupied planes. The four binomial moments of order zero through three are \(40,13n,4\binom n2,\binom n3\), since no cap triple is collinear. The sum of \((i-1)(i-4)\) over the planes is \(4(n-4)(n-10)\le0\), so \(4\le n\le10\). Set
\[
 a_4=13n-4\binom n2+\binom n3-40,\quad
 a_3=\binom n3-4a_4,\quad a_2=4\binom n2-3a_3-6a_4 .
\]
For \(n=4,5,6,7,8,9,10\), the values of \(a_2\) are \(-36,-20,-12,-9,-8,-6,0\). Hence \(n=10\); exactly ten planes are tangents meeting the cap in a single point, and 30 meet it in four.

Every point \(z\) of \(K\) outside this ten-cap belongs to exactly three of its secants. Indeed each cap point belongs to four planes through \(z\), so nine of the thirteen planes through \(z\) contain four cap points. Counting pairs in these thirteen planes gives \(9\binom42=\binom{10}2+3s_z\), where \(s_z\) is the number of secants through \(z\). Thus \(s_z=3\), and no further zero-weight short can be added to the section.

## The host intersection counts

Let \(a,b,c,d\) count selected hosts with vector intersection dimension \(3,2,1,0\) with \(K\). Then \(a\le1\), since two planes contained in \(\operatorname{PG}(3,3)\) share a projective line. Two incidence counts give
\[
 a+b+c+d=109,\qquad 13a+4b+c=40+3W.
\]
At least \(t=\max(0,10+3W-4a-b-c)\) of the \(b\) lines must be secants of the ten-cap. Also \(t\le\min(b,45-6a)\), and \(10+3W\le4a+2b+c\). Substitution in these inequalities, using the prior upper bound 39, gives exactly the following necessary rows.

| \(W\) | \(a\) | \(b\) | \(c\) | \(d\) | Minimum secants |
|---:|---:|---:|---:|---:|---:|
| 37 | 0 | 14 | 95 | 0 | 12 |
| 37 | 0 | 15 | 91 | 3 | 15 |
| 37 | 1 | 10 | 98 | 0 | 9 |
| 38 | 0 | 15 | 94 | 0 | 15 |

One can generate the rows by substituting \(c=40+3W-13a-4b\) for \(W=37,38,39\), \(a=0,1\), \(0\le b\le109-a\). In particular weight 39 is impossible. A separate [geometry enumeration](verify-rank-four-weight.py) excludes the zero-contained-host possibilities for weight 39 by enumerating actual secants over basis-normalized caps of size six, seven and eight; the blocking argument above needs no such enumeration.

## Equality at 38

At \(W=38\) the 15 crossing host lines are secants, and their two nonshort points partition the 30 nonshort points of \(K\). The remaining 94 hosts meet \(K\) in single short points: their short incidences there must number \(10+3\cdot38-2\cdot15=94\). At each point \(p\) of the ten-cap the graph of the 15 selected secants has degree three. To see this choose a tangent plane at \(p\): the ten-cap gives one tangent per point since the four-secant planes through \(p\) count \(9\cdot4/3=12\), using the nine other cap points and the four planes through each joining line. Each selected secant missing \(p\) meets that tangent at one of its twelve nonshort points, which the 15 lines partition.

Every outside short \(x\) has weight at most three: its \(1+3w_x\) hosts meet pairwise disjoint subsets of the ten cap points in \(K\). If \(w_x=3\), exactly ten point-intersection hosts occur, pairing \(x\) with all ten cap points. In its quotient fibre each *other* short \(y\) has weight at most one. Indeed the difference of the two normalized lifts determines a noncap direction \(\delta\) of \(K\); otherwise \(x,y,\delta\) would be collinear shorts. Its three ten-cap secants give six distinct endpoints. For any such pair \(p,q\), write \(y-x=\alpha p+\beta q\) with both coefficients nonzero. The point \(x+\alpha p=y-\beta q\) is nonshort on the projective line through the shorts \(x,p\). Its unique host is the one through \(x,p\), meeting \(K\) only in \(p\). Therefore no host can pair \(y\) with \(q\); reversing \(p,q\) excludes \(p\) also. Only four of the ten points remain available to the hosts of \(y\), and \(1+3w_y\le4\). In particular the exterior contains at most thirteen weight-three shorts, with at most one per quotient direction.

The associated length-108 ternary code has generalized weights \(d_3\ge70,d_4\ge77,d_5\ge87\), using also [the plane and line bounds](PLANE-WEIGHT-31.md). For the abstract second-moment equality profile, every weight is divisible by three, so rank-four section weights there are at most 36 and plane weights at most 30. The incidence restrictions here apply conditionally to the regular ternary model.
