# The short multiplicity code

For a regular 2,187-point ternary translation geometry, the 112 short projective directions form a cap \(S\) in \(PG(6,3)\). The 109 vector hosts are projective planes. Each contains four shorts and nine nonshorts. Every nonshort is in one host, and two distinct hosts meet in at most one point. Write \(r_s=1+3w_s\) for the number of hosts through \(s\), with \(w_s\ge0\). Earlier incidence counting gives \(\sum w_s=108\) and \(W_H=\sum_{s\in H}w_s=24+3A_H\), where \(A_H\) counts the vector hosts contained in a hyperplane \(H\). These hypotheses apply throughout. The earlier [weighted cap sections](../WEIGHTED-CAP-SECTIONS.md) already established the 17-host bound, generalized distance bounds, and self-orthogonality. The moment identities and dual enumerator counts below extend that analysis. [Original incidence setup](../CAP-SECTIONS.md)

## At most 17 hosts in a hyperplane

Write \(a=A_H\), \(t=|S\cap H|\), and let \(h_i\) count the noncontained hosts whose section line has \(i\) shorts. The cap property gives \(h_0+h_1+h_2=109-a\). Counting short incidences in \(H\) yields
\[
  4a+h_1+2h_2=t+3W_H=t+72+9a.
\]
Subtracting gives \(h_2-h_0=t-37+6a\). Since \(h_2\le109-a\), we obtain \(t+7a\le146\). Each contained host uses six pairs of shorts in \(H\), and each two-short line section uses one. All those pairs are distinct. Thus
\[
  \binom t2\ge6a+h_2\ge12a+t-37 .
\]
If \(a\ge18\), the first bound forces \(t\le20\) while the second requires \(\binom t2-t\ge179\). The maximum of that expression on \(0,\ldots,20\) is 170. Consequently **every hyperplane contains at most 17 vector hosts**. At \(a=17\), the two inequalities restrict \(t\) to \(20,\ldots,27\). Each of those eight section sizes meets the two integer counting conditions for a nonnegative choice of \(h_0,h_1,h_2\).

## Length, dimension and weight range

Form a seven-row generator matrix by taking \(w_s\) representative columns over the ternary field for each \(s\). Its length is 108. A nonzero linear functional with projective kernel \(H\) gives a word of weight
\[
   108-W_H=84-3A_H.
\]
That weight is at least 33. The evaluation map therefore has rank seven. The code is 3-divisible and self-orthogonal. In characteristic three a word's self-dot-product equals its weight modulo three, and polarization gives the pairwise statement. There is a hyperplane with at least five vector hosts. Indeed the second-moment formula below and \(\sum_s w_s^2\ge108\) give \(\sum A_H^2\ge20020>17440=4\sum A_H\). Thus the minimum distance is a multiple of three between **33 and 69**. Each projective hyperplane gives a pair of opposite words of its indicated weight. [Projective column convention, Kohnert and Wassermann, section 2](https://mathe2.uni-bayreuth.de/axel/self07.pdf)

## Hyperplane moments

Write \(Q=\sum_s w_s^2\), \(R=\sum_s w_s^3\), \(T=\sum_s w_s^4\). Let \(E\) be the sum of \(w_iw_jw_kw_l\) over the distinct unordered coplanar four-subsets of \(S\). With \(M_j=\sum_H\binom{A_H}{j}\),
\[
\begin{aligned}
 M_0&=1093,& M_1&=4360,\\
 2M_2&=12744+27Q,&2M_3&=5472+81Q+R,\\
 24M_4&=-219456+945Q+2Q^2+30R-T+8E.
\end{aligned}
\]
In particular \(E\equiv 2Q-Q^2\pmod3\).

Put \(L=108\). There are 364, 121, 40 and 13 hyperplanes through independent tuples of respectively one, two, three and four short points. Every three distinct cap points are independent. A coplanar quadruple occurs in 40 hyperplanes. Expanding each ordered product by multiplicities gives
\[
\begin{aligned}
 \sum_H W_H &=364L,\\
 \sum_H W_H^2 &=121L^2+243Q,\\
 \sum_H W_H^3 &=40L^3+243LQ+81R,\\
 \sum_H W_H^4 &=13L^4+162L^2Q+162Q^2+108LR-81T+648E .
\end{aligned}
\]
The last extra term is \(24(40-13)E\). Substitute \(A_H=(W_H-24)/3\) into each falling factorial. The congruence follows from the fourth identity using \(w^4\equiv w^2\pmod3\).

## Low dual weights

Let \(B_j\) count dual words of weight \(j\), including both signs. Then \(B_0=1\), \(B_1=0\), and
\[
\begin{aligned}
 B_2&=Q-108,\\
 3B_3&=R-3Q+216,\\
 B_4&=6\sum_s\binom{w_s}{4}
      +4\sum_{s<t}\binom{w_s}{2}\binom{w_t}{2}+2E .
\end{aligned}
\]
Normalize the representatives within each group to the same sign. A dependent pair or triple with all coefficients nonzero must come from a single short point. There are two opposite coefficient assignments for each pair and two all-equal assignments for each triple. Four copies of one point allow six coefficient assignments. Two copies of each of two distinct points allow four. Four coplanar distinct cap points have a one-dimensional relation space with all four coefficients nonzero, giving two assignments. The cap property rules out every other type.

The independent numerical test enumerates all 1,093 hyperplanes on each synthetic weighted cap and separately computes the first five dual coefficients by the ternary MacWilliams transform. The counts above follow from the model hypotheses. Synthetic examples check the formulas and do not represent completed geometries. The Lean file formalizes the arithmetic cutoff from the two section inequalities. [Numerical replay](verify-short-code.py) · [Lean arithmetic](ShortMultiplicityCode.lean)
