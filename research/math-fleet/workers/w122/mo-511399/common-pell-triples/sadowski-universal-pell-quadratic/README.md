# Every constant multiple of the Pell quadratic cover preserves the full group

Let \(K=\mathbb Q(v)\), \(D=8+10v-v^2\), \(F=v^4+76v^2+64\), and \(G=5v^2-2v-40\). The original Sadowski curve \(E\) has split nonzero roots \(P=6D(v-4)(v+2)F,\ Q=4DvG^2\). For every \(\kappa\in\mathbb Q^\times\),
\[
 E\bigl(K(\sqrt{\kappa D})\bigr)=E(K).
\]
In particular every rational constant twist \(E_{\kappa D}\) has rank zero and just the four rational 2-torsion points. The reference group has rank three and the saturated basis in [the original group certificate](../sadowski-generic-mordell-weil/README.md).

This excludes the whole family of quadratic ordinates ramified at the two roots of \(D\), including rational parameters outside the original integral Pell sequence and arbitrary square classes of constants. In particular a reduced rational input \(x=A(v)/D(v)^k\), with \(A\in\mathbb Q[v]\), \(D\nmid A\), and \(k>0\) even, cannot be a recurring positive input on the original positive chart. At both roots of \(D\), the three factors \(1+x,1+Gx/D,1+Fx/D^2\) have orders \(-k,-k-1,-k-2\). Their sum is odd. Infinitely many positive integral ratio specializations would force a square-root cover of genus zero by the [two-branch theorem](../sadowski-two-branch-inputs/README.md). Its entire branch locus would then be the two roots of \(D\), and its square class \(\kappa D\). Such an ordinate would give a nontorsion anti-invariant point, excluded here. This leaves the other quadratic branch pairs as separate mathematical cases.

## Restricting the constant characters

Write \(E_D\) using the polynomial roots
\[
 P'=6(v-4)(v+2)F,\qquad Q'=4vG^2,\qquad
 Q'-P'=2D(v^2-4v-8)(v-6)(3v+4).
\]
Twisting by \(\kappa\) multiplies these roots by \(\kappa\). The finite singular places on the \(v\)-line are the roots of the primitive degree-15 radical
\[
 R=(v^2-10v-8)(v-4)(v+2)F\,v\,G(v^2-4v-8)(v-6)(3v+4).
\]
Exact fraction-free elimination on the Sylvester matrix gives
\[
 |\mathrm{Res}(R,R')|=2^{424}3^{54}5^5 11^3 23^2 67.
\]
The leading coefficient is 15. Thus away from these six rational primes, all fifteen finite places and infinity remain distinct geometrically. At a finite root of \(G\) the \(0,Q'\) difference has order two; every other colliding pair has difference of order one. At infinity scale the roots by \(v^{-6}\); the first is a unit and the second has order one with leading coefficient 100. This also stays a simple collision at every retained prime. The model has fourteen multiplicative \(I_2\) fibers and two \(I_4\) fibers.

Here good reduction means good reduction of the smooth projective elliptic **surface** over \(\mathbb Q_p\), allowing finite unramified extension. Indeed the finite radical splits into disjoint sections after an unramified extension; the infinity model just described supplies the remaining section. Away from the nodal loci the relative Weierstrass surface is smooth over its coefficient DVR by the Jacobian criterion. Near a colliding pair, the third root is distinct and gives an invertible factor. Extract its square root étale locally and center the first pair (the residue characteristic is odd). With the root separation \(t^e\) times a unit in a transverse coordinate, the nodal equation becomes
\[
 U V=t^{2e}\cdot\text{unit},\qquad e=1\text{ or }2.
\]
The unit can be absorbed into one coordinate. Blowing up the singular section (the ideal \((U,V,t)\)) gives two smooth outside charts and the middle chart \(U_1V_1=t^{2e-2}\). Repeat if needed; this desingularizes both fibers of the coefficient DVR simultaneously. These are proper blowups of the relative singular loci, which agree on the étale charts, and the minimal smooth elliptic surface thus has a smooth proper model. In particular inertia acts trivially on its second étale cohomology at every retained \(p\), using auxiliary coefficient prime different from \(p\).

The Kummer sequence injects Néron–Severi with rational \(\ell\)-adic coefficients into \(H^2_{\mathrm{et}}(1)\). The Shioda–Tate quotient by the zero section, fibers and fiber components agrees equivariantly with the geometric Mordell–Weil group tensored with \(\mathbb Q_\ell\). It is consequently unramified at these same \(p\). A nontorsion rational point on the \(\kappa\)-twist gives a nonzero vector of the quadratic character of \(\mathbb Q(\sqrt{\kappa})/\mathbb Q\) in this quotient. Indeed its twist isomorphism over the constant quadratic extension sends the conjugate to its negative. The squarefree representative of \(\kappa\) can therefore have no prime divisor outside \(2,3,5,11,23,67\). Including its sign gives precisely 128 candidates. For the background theorems see [Schütt and Shioda, §6](https://arxiv.org/abs/0907.0298) and [Kedlaya on proper smooth base change](https://kskedlaya.org/weil-cohom/chapter-9.html).

## The 128 exact specialization obstructions

For the Gusić–Tadić specialization criterion include constants \(-1,2,3,5,11,23,67\) in every leg. Put \(M=v-4,\ L=v+2,\ H=v^2-4v-8,\ I=v-6,\ J=3v+4\). The primitive irreducible polynomial factors of the three root-difference products are respectively
\[
 (M,L,F,v,G),\quad (M,L,F,H,I,J,D),\quad(v,G,H,I,J,D).
\]
These factors and irreducibilities were checked in the [cubic-cover certificate](../sadowski-cubic-pell-covers/README.md). The constants overestimate all possible contents for every one of the 128 candidates. The verifier finds 96 nondegenerate integer parameters of absolute value at most 250 where every list with its seven constants is independent in the rational square-class group. Each independence test is a row rank witnessed by quadratic characters at explicit primes under 1,000. Hence specialization is injective there on each candidate twist. This also follows directly by applying the split descent map to a point in the specialization kernel, obtaining a rational double, adjusting its half by rational two-torsion, and repeating; odd torsion specializes injectively at a characteristic-zero good place.

For each constant candidate one of eighteen such rational specializations has 2-Selmer rank bound zero. The certificate lists its parameter, translated sorted roots and the certified support of \(2pq(q-p)\). Both supplied implementations construct each full local Kummer image and derive the global rank bound. The first is the exact solver previously used for the original cubic-cover packet. The second replays the independent split-descent routine with arbitrary-width global masks, retaining its separate local abscissae, class coding and elimination. Its complete replay uses 3,888 local abscissa witnesses. The integer factor engine proves primality and product identities for each support. The 128 zero bounds exhaust the allowed characters.

Odd rational torsion on any of these generic twists is absent already over \(\mathbb C(v)\): the degree-six Legendre ratio has no invariant odd-prime line by the [geometric monodromy proof](../sadowski-all-odd-division-tower/README.md). Each of \(P',Q',Q'-P'\) has a simple geometric zero. Thus no nonzero rational 2-torsion point can be halved, since its two nonzero root differences would have to be squares. Constants are squares over \(\mathbb C\). It follows that all twists have exactly rational 2-torsion.

## Descent of the entire quadratic group

For \(Q_1\in E(K(\sqrt{\kappa D}))\) its difference from its quadratic conjugate corresponds to a point of \(E_{\kappa D}(K)\), hence is 2-torsion. Thus \(2Q_1\in E(K)\). For a point to be divisible by two over this extension its two root-difference Kummer coordinates must lie in the two classes \(1,\kappa D\) over \(K\).

Enumerate all 32 parity classes of \(E(K)/2E(K)\) using the three saturated generators and two 2-torsion generators. The torsion Kummer pairs are \((PQ,-P)\) and \((P,P(P-Q))\). For a nontorsion basis point with abscissa \(X\) use \((X,X-P)\); the three numerators for \(x=A/D\) are \(0,v^2+2v-56,3v^2-14v-24\) and \(X=GF(D+A)\). Reduce all five pairs modulo 29, take squarefree polynomial parts and remove all factors of \(D\), discarding constants. A characteristic-zero square class that is constant times \(1\) or \(D\) has trivial image in this operation after primitive normalization; all displayed basis entries have nonzero reductions and square contents can only remove factors of even multiplicity. Among the 32 masks the unique one giving trivial pairs is zero. Hence \(2Q_1=2R_1\) for some \(R_1\in E(K)\); then \(Q_1-R_1\) belongs to the original four rational 2-torsion points. This proves the full-group assertion.

Run `node verify.mjs` from this directory for the resultant, nonconstant Kummer classes, universal good specializations and both independent arithmetic rank bounds.
