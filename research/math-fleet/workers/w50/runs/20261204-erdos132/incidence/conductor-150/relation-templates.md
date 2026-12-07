# Eighteen one-parameter templates cover every five-power star

Every candidate minimum-degree-two star from symbolic-two-parameter.md has three unit spokes whose directions, up to multiplying by a common unit root and reordering, can be expressed as low root factors times \(1,x^i,x^{i+j}\), where \(i\le j\). The list of gap pairs is
\[
 (0,1);\quad (1,j)\ (1\le j\le8);\quad (2,3),(2,5),(2,7);
 \quad (3,4),(3,5),(3,7),(3,8);\quad (4,5),(4,7).
\]
The low root factors lie in \(\mu_{30}\) in the 17 cases \(i>0\), and in \(\mu_{150}\) in the case \(i=0\). This parameter \(x\) is a root of unity in the original conductor field. A low factor multiplying \(x\) may be absorbed into the other low factors. The three true physical spoke angles still have to fit in the original arc of length \(\pi/3\).

Here is the exact finite calculation behind the refinement. For a formal Laurent support \(S\subset\mathbf Z^2\), a new monomial equality after specialization or a translated reciprocal-support match that did not hold before requires
\[
 (r_1+r_2-r_3-r_4)\cdot(u,v)=0\bmod s
\]
for some \(r_i\in S\) with nonzero difference of sums. This also includes collisions of two monomials, by taking \(r_2=r_4\). Replacing \(S\) by a translate has no effect on these relations. In particular the superset of exponents visible before cancellation suffices.

relation-templates.mjs takes every such relation from the two individual offset polynomials and their product with conjugation, for each possible continuation exponent and for each choice of starting spoke. It includes the initial congruences which are independent of the continuation exponent, and it includes all pair differences and products of pair differences from each of the 64 seven-site tests of the preceding argument. Thus avoiding the resulting list makes the exact two-variable contradiction apply without alteration. Conjugating and translating the supports are represented by negation and vector difference. Coprime-to-five common factors may be divided out of every congruence. For each primitive slope the largest remaining common five-power gives a necessary disjunction containing all smaller ones.

There are exactly 102 alternatives after that compression, with largest coefficient magnitude 11. Three have common factor five, namely \(5u=0,5v=0,5(u-v)=0\); the other 99 have coprime coefficients. For a primitive relation \(k u+l v=0\pmod s\), put \(G=A^k C^l\in\mu_{30}\) and choose integers \(p,q\) with \(kp+lq=1\). Writing \(x=A^q C^{-p}\), one obtains \(A=G^p x^l,\ C=G^q x^{-k}\). When the relation carries the extra factor five the same formulas give \(G\in\mu_{150}\). Sort \(0,l,-k\), shift the smallest to zero, and use inversion of \(x\) to order the two consecutive gaps. These operations give exactly the announced eighteen pairs. This is a complete list of *necessary templates*, and not an assertion that any of them admits a 2-core. The adjacent JSON lists each congruence and its five-power factor.