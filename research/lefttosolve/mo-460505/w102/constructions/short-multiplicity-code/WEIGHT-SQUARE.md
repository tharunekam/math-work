# A second-moment bound for the short multiplicities

Let \(w_p=(r_p-1)/3\) be the excess multiplicities on the 112-point projective short cap \(S\) in a regular elementary ternary 2,187-point candidate. Write \(T=\{p:w_p>0\}\), \(Q=\sum w_p^2\). Then
\[
Q\le608,\qquad \sum_p w_p(w_p-1)\le500.
\]
Of the \(\binom{109}{2}=5886\) unordered pairs of vector hosts, at least **2,988** are disjoint. These necessary conditions refer to a partial plane cover in \(\operatorname{PG}(6,3)\). The full registered existence question remains open.

## Threshold ranks

The [earlier geometric support theorem](../support31/SUPPORT-31.md) already gives support size at least 31. The numerical relaxation here intentionally uses the weaker support threshold 20 available from the sign-cube proof. The [flat-weight estimate](../WEIGHTED-CAP-SECTIONS.md) and [short basis estimate](SHORT-BASIS.md) give total weight 108, individual weight at most 12, at least 20 positive points, and basis weight at most 42. The permissible weight of a rank-\(r\) flat, for \(r=0,\ldots,7\), is bounded respectively by \(f_r=(0,12,24,36,39,51,75,108)\). The corresponding cap cardinalities are bounded by \(c_r=(0,1,2,4,10,30,100,112)\). For the entry 30, count points against all 121 hyperplanes of \(\operatorname{PG}(4,3)\). Each point is in 40 hyperplanes and a cap in each has at most 10 points. The same incidence count in rank six gives an upper bound of 90, so 100 is a valid relaxation.

Let \(n_j=|\{p:w_p\ge j\}|\), \(m=n_1\), and \(r_j\) be the vector rank of this threshold set. Then \(\sum n_j=108\) and \(Q=\sum (2j-1)n_j\). Greedily extending a basis of each threshold to a basis of the next gives \(\sum r_j\le42\). For each \(j\) with \(r=r_j\), define \(W=jn_j+\sum_{k>j}n_k\). Necessarily \(r\le n_j\le c_r\) and \(W\le f_r\). When \(r<7\), extend the span to a hyperplane with \(6-r\) further positive points, and then to rank seven using one more point. The hyperplane weight is at most 75 and the outside weight at least 33. Consequently
\[
 m-n_j\ge7-r,\qquad W+6-r\le75,\qquad (j-1)(m-n_j-6+r)\ge33.
\]

We also use the previously established [ternary weighted incidence identity](SHORT-MULTIPLICITY.md), \(\sum w_p x_px_p^\mathsf{T}=0\) in \(\mathbb F_3\), for arbitrary projective representatives. On the \(u\) points with \(w_p\not\equiv0\bmod3\), the row space of the coordinate matrix is totally isotropic for the diagonal form with those nonzero weights. If its rank is \(r\), then \(2r\le u\). When equality holds its determinant has square class \((-1)^r\). Equivalently the number of weights congruent to two is \(r\) modulo two. The code uses only a lower bound for this rank from the cap cardinality and total weight of the \(u\) points. If that lower bound already equals \(u/2\), the determinant condition is compulsory.

Enumerating all *nonincreasing* threshold sequences with these necessary conditions gives the following counts at the upper end.

| \(Q\) | 608 | 610 | 612 | 614 | 620 |
|---|---:|---:|---:|---:|---:|
| Remaining weight profiles | 5 | 1 | 3 | 1 | 1 |

No other \(Q\ge608\) occurs. Integer squares have the same parity as their arguments, so only even totals can occur.

## Geometric exclusion of all six profiles above 608

The six multisets, written with multiplicities, are
\[
(12,5^{19},1),\ (12,5^{18},4,2),\ (6^{16},3^4),\
(12,5^{18},3^2),\ (12,5^{18},4,1^2),\ (12,5^{17},4^2,3).
\]
For the third multiset put \(h=6\) and use seven weight-six points as the coordinate basis. For every other multiset put \(h=5\) and use the unique 12 together with six weight-five points. This choice is possible because the points of weight at least \(h\) have total weight above 75 and hence span. In every case the chosen basis has total weight 42, leaving 66.

The following finite argument uses only coordinate support cardinalities. Let \(W_i\) be the total weight on nonbasis points with exactly \(i\) nonzero coordinates, \(3\le i\le7\). Define
\[
 G=48-8W_3-4W_5-2W_6-3W_7.
\]
The [four-sign inequalities](SHORT-BASIS.md) give \(G\ge0\) and
\[
 24u_I\ \le\ G+12W_5(I)+6W_6(I)+3W_7(I)
\]
for each coordinate four-set \(I\). Here \(u_I\) is the total weight of points with support exactly \(I\), and \(W_i(I)\) counts the weight of \(i\)-supports containing \(I\). The program loops over all support sizes \(3,\ldots,7\) of every remaining exceptional weight and all five-part compositions of the number of nonbasis weight-\(h\) points. Summation over all 35 four-sets gives \(24W_4\le35G+60W_5+90W_6+105W_7\).

Write \(k\) for the number of weight-\(h\) four-support points in a size assignment. In each assignment remaining after the mean and summed bound, the largest possible \(u_I\) is less than \(2h\) whenever any such point is present. The \(k\) points therefore occupy \(k\) distinct four-sets. Summing over these \(k\) sets additionally gives
\[
 24hk\le kG+12\min(5,k)W_5+6\min(15,k)W_6+3kW_7.
\]

The six multisets retain respectively 5, 9, 8, 10, 39 and 22 support-size assignments. The receipt checks the following deductions for each retained assignment.

* If omitting a weight-\(h\) five-set from the right hand side of the individual four-set inequality leaves less than \(24h\), each heavy four-set must be contained in that five-set. This is impossible when \(k>5\).
* In all other retained assignments every nonbasis point of weight \(h\) has support four or six, at least one has support six and each heavy four-set must be contained in **every** heavy six-set by the same inequality. If all the six-sets coincide in \(J\), the only weight outside this rank-six hyperplane comes from its one omitted basis point and the exceptional nonbasis weights. Together they have weight less than 33.
* Two distinct coordinate six-sets intersect in a five-set. It could contain at most five heavy four-sets. The one assignment with \(k\le5\) has \(k=5\) and \(h=6\). The five basis points of the common five-set together with these five nonbasis points have weight 60, above the rank-five limit 51.

This excludes every \(Q>608\) profile. The existence of a completion with \(Q=608\) is undetermined.

## Counting intersecting hosts

Distinct vector hosts share at most one short point. A point \(p\) lies in \(1+3w_p\) hosts, and every nonshort has just one host. Hence the number of intersecting host pairs is exactly
\[
 \sum_p\binom{1+3w_p}{2}=(9Q+324)/2\le2898.
\]
Subtracting from 5,886 proves the disjoint-pair bound.

Run the dependency-free exact enumeration with `node verify-weight-square.mjs`. [Source](verify-weight-square.mjs) · [Complete numerical receipt](weight-square-receipt.json)
