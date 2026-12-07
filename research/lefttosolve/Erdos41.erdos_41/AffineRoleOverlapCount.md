# Exact modular and integer collisions for overlapping roles

Let \(J_1,J_2,J_3\) be finite subsets of an ordinary integral \(B_3\) set. Write \(s_i=|J_i|\), \(n_{ij}=|J_i\cap J_j|\), \(t=|J_1\cap J_2\cap J_3|\), and \(M=s_1s_2s_3\). Put \(b_x=\lfloor\alpha x+\beta\rfloor\) for a fixed \(\alpha\ge3\) and any common intercept \(\beta\). For each of two ordered triples choose one site in each numbered role. Use the same sign vector for both triples.

The number of ordered pairs with equal signed sums **as integers** is
\[
 M+\sum_{i<j}s_k n_{ij}(n_{ij}-1)
 +2n_{12}n_{13}n_{23}-2t(n_{12}+n_{13}+n_{23})+4t,
 \qquad \{k\}=\{1,2,3\}\setminus\{i,j\}.
\]
For two roles the count is \(s_1s_2+n_{12}(n_{12}-1)\). For one role it is \(s_1\). In particular, identical roles of size \(s\) have \(6s^3-9s^2+4s\) ordered three-term collisions. Pairwise disjoint roles have exactly \(M\). For \(k\le3\) roles with \(M\) admissible tuples, the count is at most \(k!M\).

## Counting proof

In each negative role interchange the primed and unprimed entries. This involution turns signed equality into all-positive equality. It works for integer equality and equality modulo every positive modulus. The role restrictions remain valid because the two tuples have the same numbered role sets. For positive tuples, equality of two rounded sums gives
\[
 \big|\alpha(\textstyle\sum x_i-\sum y_i)\big|< k.
\]
Each sum of \(k\) fractional parts lies in \([0,k)\). Thus the original integer sums agree. By \(B_3\), with padding when \(k<3\), the multisets agree. Conversely identical multisets have equal rounded sums.

Fix an original role tuple \(x\). Sum over the six permutations \(\sigma\) for which \(\sigma x\) lies in the Cartesian product. This counts each admissible permuted tuple \(|\operatorname{Stab}(x)|\) times. Correct the multiplicity by
\[
 |\operatorname{Stab}(x)|^{-1}
 =1-\tfrac12\sum_{i<j}\mathbf1_{x_i=x_j}
       +\tfrac23\mathbf1_{x_1=x_2=x_3}.
\]
The three possible inverse stabilizers are \(1,1/2,1/6\). Over all original tuples the unrestricted permutation sum is \(M+\sum_{i<j}s_kn_{ij}^2+2n_{12}n_{13}n_{23}\), from the identity, three transpositions and two cycles. With \(x_i=x_j\), the six-permutation sum is \(2[n_{ij}s_k+t(n_{ik}+n_{jk})]\). The remaining slot can stay in its original role or move to either of the two other roles. Each choice occurs in two permutations. When all entries agree the sum is \(6t\). Substitution gives the formula, including empty roles and arbitrary overlaps.

## The modular variance and its exact large-modulus value

Write \(R_r\) for the count of signed role tuples in residue \(r\bmod Q\), for \(Q\ge1\), and let \(E\) be the integer count above. Then
\[
 \sum_r(R_r-M/Q)^2=\sum_rR_r^2-M^2/Q
       = E+\#\{\text{ordered pairs with nonzero difference divisible by }Q\}-M^2/Q.
\]
Both the modular collision count and the number of additional congruent pairs are independent of the sign vector, by the swap involution. Individual residue counts can depend on the signs. For nonempty roles, \(Q>\sum_i(\max b(J_i)-\min b(J_i))\) gives exactly \(E-M^2/Q\) for the variance. Thus the coefficient in a uniform \(C M\) variance estimate for identical three-role sets must be at least six in the limit \(s\to\infty\), even after random affine rounding on a fixed range of slopes. Choose \(Q\) beyond the uniformly bounded span of the finite test row first.

The proof applies whenever the rounded map reflects all equal-length sum relations on the chosen input. The sharp universal slope classification for rational and irrational slopes with all common intercepts was already established in [UniversalFloorPreservation.md](UniversalFloorPreservation.md). The averaged estimates for every modulus are in [AffineResidueCollisionMoments.md](AffineResidueCollisionMoments.md).

## Reproduction

Run `node verify_affine_role_collisions.cjs` in this directory. The program counts every pair of subsets and every triple of subsets of the five-site radix row, all sign choices for two and three roles, and three moduli including one beyond the whole triple span. It tests both the original row and a nonintegrally rounded row at a nonzero intercept. [Native audit](receipts/affine-role-overlap-native.json)
