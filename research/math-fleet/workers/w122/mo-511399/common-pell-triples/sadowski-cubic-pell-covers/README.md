# Cubic parameter covers of the Sadowski Pell family

Let \(C:u^2=33t^2+46t+17\), \(K=\mathbb Q(C)\), and \(E:y^2=(1+x)(1+(12t+7)x)(1+(12t^2+19t+8)x)\). Suppose a fixed separable cover \(B\to C\) of degree three has rational points above infinitely many positive integral Pell parameters. Then \(E(\mathbb Q(B))=E(K)\). The same equality holds after adjoining the square root of the divisor class of the two points at infinity on \(B\) selected by the Pell parameters. There is no additional full-2-torsion vertex in the rational isogeny class over \(\mathbb Q(B)\).

Consequently rational coefficient and input formulas on \(B\), including those whose ordinates are initially allowed to be quadratic, give exactly the recurring primitive positive models in [the all-origins theorem](../sadowski-all-recurring-origins/README.md). Writing \(b=12t+7,\ c=12t^2+19t+8,\ R=(3t+1)(4t+1)\), these are Sadowski's \((1,b,c)\) with his five inputs and \((R,c-1,c)\) with one input \(16c-8\). The functions in a model and its proposed inputs are on the same cover. Isolated integral fibers can still have additional inputs.

## The six covers

Use \(v=5+(u-2)/(t+1)\), \(D=8+10v-v^2\), \(z=v-5\). On the projective line with \(z=\pm\sqrt{33}\) removed, the group law and multiplication by three are
\[
 z\star w=\frac{zw+33}{z+w},\qquad [3]w=\frac{w^3+99w}{3w^2+33}.
\]
The identity is infinity. The multiplicative coordinate is \((z-\sqrt{33})/(z+\sqrt{33})\). The positive integral Pell points belong to the two orbits \(z=5,17/3\), with successive points obtained by multiplying by \(23/4\) under \(\star\), as proved in [the recurring-input packet](../sadowski-recurring-inputs/README.md).

To see that the list is exhaustive, normalize the cover to a smooth projective curve. Its affine part above the affine conic has infinitely many points integral outside a fixed finite set of primes: integral generators of its finite normalization satisfy monic equations over the affine conic after fixed denominators are inverted. Siegel's theorem gives genus zero and at most two missing geometric points. Every original infinity has a preimage, so both have exactly one preimage, of ramification index three. Riemann–Hurwitz leaves no other branch point. The source has a rational point and is a projective line. The two missing points each have residue field \(\mathbb Q(\sqrt{33})\), by total ramification. Choose a rational source point over a positive Pell parameter as the identity. Over that quadratic field the pullback of the multiplicative coordinate has one triple zero and one triple pole. It is a constant times the cube of the normalized source coordinate, which is taken to have value 1 at the chosen identity. Both normalized coordinates transform to their inverses under conjugation. A rational coordinate \(w\) thus identifies the source torus with the one above. The resulting covering is \(z=s\star[3]w\). The parameter \(s\) is the chosen Pell point. Within each of the two orbits its exponent modulo 3 gives the complete list up to rational translation of \(w\).

| \(s\) | \(w\) for the rank-three curve | \(w\) for the rank-zero twist |
|---|---|---|
| \(5\) | \(-3/2\) | \(3/2\) |
| \(247/43\) | \(0\) | \(0\) |
| \(11357/1977\) | \(2\) | \(0\) |
| \(17/3\) | \(3/5\) | \(4/3\) |
| \(787/137\) | \(0\) | \(-2\) |
| \(36185/6299\) | \(2\) | \(-2/3\) |

## Twelve injective specializations

Write \(s=a/b_0\) in lowest terms and \(j=w^3+99w,\ k=3(w^2+11)\). Set
\[
 B_0=a k+b_0j,\qquad A=5B_0+a j+33b_0 k,\qquad V=w^2-33 .
\]
Then \(v=A/B_0\). All six seeds satisfy \(a^2-33b_0^2=-8\). Consequently \(D(v)B_0^2=8V^3\) and \(2D(v)\) has square class \(V\). Define
\[
 M=A-4B_0,\quad L=A+2B_0,\quad F=A^4+76A^2B_0^2+64B_0^4,\quad
 G=5A^2-2AB_0-40B_0^2,\quad H=A^2-4AB_0-8B_0^2,
\]
and \(I=A-6B_0,\ J=3A+4B_0\). After square rescaling the two nonzero monic roots of \(E\) over this cover are \(P=48VMLF,\ Q=32VAB_0G^2\), with \(Q-P=128V^4HIJ\). For the twist the corresponding roots and difference are \(P/V,Q/V,(Q-P)/V\).

For the split-cubic specialization criterion of Gusić and Tadić, we check every irreducible factor of each product \((e_i-e_j)(e_i-e_k)\). Their integer contents have no prime divisors outside 2 and 3. For each of the three products the evaluations of its distinct primitive polynomial factors and the constants \(-1,2,3\) are independent in the rational square-class group. The certificate verifies full rank by Legendre characters. It retains separate witness primes for all 36 rows of the twelve specialization tests. The original six tests have row ranks \(10,10,10\) on the first three seeds, \(10,11,11\) on the fourth, \(11,11,10\) on the fifth and \(11,10,11\) on the sixth. The twist omits \(V\) from the zeroth leg alone.

Here are the factorization certificates. The base quadratic factors have nonsquare discriminants \(804,48\). The polynomial \(v^4+76v^2+64\) has no real roots. A rational quadratic factorization either makes its discriminant as a quadratic in \(v^2\), \(5520\), square or requires two equal constant terms \(\pm8\) and a rational square \(2(\pm8)-76\). Both are impossible. For each pulled-back base prime polynomial the verifier finds a prime and a simple residue root of that polynomial for which the degree-three cover has no preimage on the entire projective residue line. The simple root gives an embedding of the base root field into the local field by Hensel's lemma. Any reducible degree-three fiber would have a rational point over that root field, and therefore a projective residue point. The test at a base infinity uses its projective residue directly. The maps have no simultaneous numerator/denominator zero at the selected primes. This proves irreducibility of each full pullback for which the certificate supplies a prime. The only reducible fibers are \(J\) at the fourth seed, \(L\) at the fifth and \(A\) at the sixth. The verifier gives their rational linear factors and their irreducible quadratic complements. The remaining factor \(w^2-33\) is irreducible.

At the twelve rational specializations above, a full locally computed 2-Selmer bound is exactly 3 on every main curve and zero on every twist. We use the complete local Kummer dimension at the real place, 2 and all primes dividing the root differences. The local abscissae and rational torsion supply these dimensions before the global linear constraints are imposed, following [the generic-group certificate](../sadowski-generic-mordell-weil/README.md). All factors are proved by the existing prime-factor engine. Each cubic base change contains the three independent original sections. Injectivity therefore gives rank exactly three over its full function field and rank zero on its twist. At every listed fiber the good reduction point counts in the certificate have gcd 4. Reduction of rational torsion at odd good primes, and specialization of torsion in residue characteristic zero, give exactly the four rational 2-torsion points on every curve and twist used here.

## Descending all the points and the origins

Write \(L=\mathbb Q(B)\). For \(Q_0\in E(L)\) the equality of ranks gives an integer \(n>0\) such that \(nQ_0\in E(K)\). The trace lies in \(E(K)\), and the difference \(3Q_0-\operatorname{Tr}(Q_0)\) is killed by \(n\). The torsion just computed lies in \(E(K)\). Hence \(3Q_0=P_0\in E(K)\). If \(Q_0\) is new, it has three conjugates. With one as origin in the affine torsor of thirds, call the other two differences \(U_1,U_2\in E[3]\). The vector \(U_1+U_2=\operatorname{Tr}(Q_0)-P_0\) is rational over \(K\). If it is nonzero there is rational 3-torsion. If it is zero, the three conjugates form an affine line and its direction gives a rational cyclic 3-isogeny. Both possibilities were excluded in the [preceding isogeny calculation](../sadowski-all-recurring-origins/README.md). Thus \(E(L)=E(K)\).

Let \(L'=L(\sqrt V)=L K(\sqrt{2D})\). For \(Q_1\in E(L')\), its difference from its quadratic conjugate is anti-invariant, hence corresponds to an \(L\)-rational point on the twist. That twist has only 2-torsion, so \(2Q_1\in E(L)=E(K)\). Since all of \(E[2]\) is rational over \(K\), the Galois orbit of a half is a translate of a subgroup of \(E[2]\). Its degree is a power of two. The sextic field \(L'\) contains no second quadratic subfield (their biquadratic compositum would have degree four), so \(Q_1\) is defined over \(K(\sqrt{2D})\). The [quadratic no-growth theorem](../sadowski-recurring-inputs/README.md) gives \(E(K(\sqrt{2D}))=E(K)\).

For a rational abscissa producing rational ordinates at infinitely many of the Pell parameters, the normalization of its square-root cover has integral lifts of the original \(t,u\) outside fixed primes. The same genus-zero and puncture argument makes a genuinely quadratic cover ramify at precisely the two removed points. Its square class is \(\kappa V\) for a rational constant \(\kappa\). The Pell property \(2D(v)\) square forces \(V\) square at all these rational parameters, hence \(\kappa\) is square as well. A constant nonsquare twist cannot supply the recurring nonzero ordinates. The preceding paragraph therefore descends the abscissa and ordinate.

The Frobenius discriminants recorded at each of the six main specialization fibers exclude all odd prime isogenies in Mazur's list. A generic cyclic subgroup would specialize there. The three 2-neighbors already have only one rational nonzero 2-torsion point, since a nonsquare in \(K\) stays nonsquare in its cubic extension. Thus only the original vertex is fully split. Finally, the zero-input origin and a recurring destination both descend to \(E(K)\). The ratios \((X_{\rm dest}-e_i)/(X_{\rm origin}-e_i)\) then belong to \(K\). Regularity of their pullbacks outside the two missing points implies regularity downstairs. The seven-pair enumeration and its positivity calculation from the preceding packet give the stated primitive models.

Run `node verify.mjs` in this directory to reproduce all twelve specializations, the polynomial and irreducibility checks, the Legendre-rank certificates and the good reduction counts.
