# Every quadratic cover carrying infinitely many positive integral fibers

For n=a=4 the conclusion of RationalSections.md persists under every degree-two algebraic change of parameter that has infinitely many rational lifts of positive integral b. The possible section inputs positive and integral on infinitely many lifts remain exactly 2,3,6,36b²+36b+11.

A connected double cover with infinitely many such lifts, after normalizing and removing the preimages of the two points at b=infinity, has infinitely many S-integral points. Indeed it is a finite cover of the affine Pell conic, and integrality of an integral basis introduces only finitely many fixed denominators. Siegel gives genus zero and at most two points at infinity. Each of the two points downstairs therefore has exactly one preimage, and Riemann–Hurwitz permits no other branch points. In the rational coordinate t=(z−1)/(12b) the points at infinity are t=±1/√13. The function field of the cover is therefore Q(t)(√(d(1−13t²))) for a squarefree integer d.

For a positive integral b put T=12b+4 and take z with T²−13z²=3. Rational z is automatically integral. Let A=4T−13z and B=4z−T. Then A²−13B²=9 and A>3 except at b=0 on the positive branch. Directly, (T−4)²(1−13t²)=−2(A−3). The support of its square class divides 2·3·13 because (A−3)(A+3)=13B² and gcd(A−3,A+3) divides six. Every lift therefore has d in {−1,−2,−3,−6,−13,−26,−39,−78}.

## Generic two-descent on all eight twists

For the polynomial roots e_i in RationalSections.md use the twisted roots d(1−13t²)e_i. Over Q(t) the classes of the three factors X−e_i have square product. A primitive irreducible in Z[t], including an ordinary rational prime, can enter the i-th coordinate only if it divides a root difference incident to i. This follows from the valuation of the monic cubic at that prime: at a pole all three valuations are even, while at an integral value a sole difference with positive valuation must have even valuation. Thus each factor class lies in a finite explicit squareclass space over F₂, including the sign.

At any rational specialization f where the roots stay distinct and the possible class polynomials stay nonzero, evaluate every coordinate on that squareclass space. Its image at a finite prime must lie in the rational p-adic Kummer image on the specialized curve. The real place gives the analogous sign test. This follows from specialization compatibility, also when the specialized section is a root point or infinity. At a root point replace the vanishing difference by the product of the other two; at infinity take the identity. Kummer has kernel 2E.

chebyshev_function_descent.py computes the entire p-adic images by grouping full residue disks, imposing their annihilating linear equations in the coefficient space for the first two square classes. The third is their product. Values f=0,1,−1,2 already suffice for every twist. The resulting upper bound on the free rank is the candidate kernel dimension minus two for the two independent rational two-torsion points in the quotient by doubling (the total rational torsion group has two cyclic even factors). For each of the eight twists this upper bound is zero. For the original untwisted surface the same procedure gives upper bound four. The complete rank bounds, polynomial bases, places, increments and p-adic disk counts are recorded in cheby-function-descent.jsonl. Reproduction requires rank_bounds.py from the marked-curve-ranks packet and SymPy. Each twist was independently found to specialize injectively to a rational curve of rank zero by Gusić–Tadić and GP/PARI's two-descent and Cassels pairing.

| d | injective t | rational twist squareclass | PARI rank interval |
| ---: | ---: | ---: | ---: |
| −1 | 3/2 | 113 | [0,0] |
| −2 | −4 | 46 | [0,0] |
| −3 | −3/2 | 339 | [0,0] |
| −6 | −3 | 174 | [0,0] |
| −13 | −4 | 299 | [0,0] |
| −26 | 3/2 | 2938 | [0,0] |
| −39 | 3/2 | 4407 | [0,0] |
| −78 | 2 | 442 | [0,0] |

## Divisibility after pullback

The plus and minus eigenspaces of the quadratic involution on the rationalized Mordell–Weil group are the original group and its twist. The rank therefore remains four. At all finite b the change of base is unramified. At each of the two infinite places the I₂ fiber becomes I₄. Hence all component groups have orders dividing four. Odd-order torsion would meet identity components everywhere, making Shioda's height positive. No order-four point exists either: at each nonzero 2-torsion point (e_i,0) at least one difference from another root has a simple zero at a finite b (take c=b for i=1,2 and c=0 for i=3 in the ordered roots −ab,−ac,−bc). That odd valuation persists under pullback, violating its rational-halving criterion. Thus the torsion consists of the four original root and identity points.

For any section P in the quadratic extension the difference P−σP is torsion (the minus part has rank zero). Consequently 2P is an original rational section. If x(P) is nonconstant with infinitely many positive integral specializations, it has a pole above an infinity as in RationalSections.md. Twice P remains in the formal group there, so the argument with three independent multiplicative reductions places 2P=mP₀+T. At b=0 the I₄ component of P₀ is odd whereas those of T∈E[2] and 2P are even. The cover is unramified there, hence m is even. Then 2(P−(m/2)P₀)=T. The absence of order four implies T=0 and P−(m/2)P₀ lies in E[2]. The original unbounded height argument now leaves only the moving x=36b²+36b+11.

Finally a positive constant input integral on infinitely many lifts is an integer, and would provide a fourth fixed positive mark on infinitely many b if different from 2,3,6. PolynomialConverse.md rules that out. The proof studies single algebraic sections and still allows extra individual inputs on separate fibers.