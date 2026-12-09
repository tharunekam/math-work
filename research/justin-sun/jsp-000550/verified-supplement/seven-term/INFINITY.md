# The seven conjugates at infinity have nontorsion pair differences

Let C_r be the genus-six quotient of F(y)=rF(x) by simultaneous negation in the adjacent geometric-simplicity packet. Let O be the image of (0,0) and Pα the image of the infinity with y/x→α=r^(1/7)>0. For each of the 22 admissible ratios r and every Q∈J(C_r)(Q), the class [Pα−O]−Q has infinite order. This verifies the nontorsion part of the logarithm-theorem argument without knowing a rational Mordell–Weil basis.

The actual exterior solution with x=n+4, y=m+4 goes to this signed infinite point. A basis of the descended differentials, specified by pullback to the original plane curve, is x^i y^j dx/F′(y) for i,j≥0 and i+j∈{1,3}. These are the six invariant plane adjoint differentials of degrees at most four. On the real exterior arc (x≥10), F′(y)>6y⁶ and y>x. The logarithm from Pα to the given solution thus has six strictly negative components. Their absolute values are bounded by 1/(24x⁴) for i+j=1 and 1/(12x²) for i+j=3. The branch is defined on the whole ray since F is strictly increasing there. The estimates are in this declared basis of holomorphic differentials, before conversion to any polarization metric.

## Galois constraint on a torsion packet

The seven infinite points are distinct and are permuted exactly as the roots of z⁷−r. Its splitting field K has Galois group AGL₁(F₇)=C₇⋊C₆, acting doubly transitively. Indeed r is not a rational seventh power; taking the norm of α⁷=r shows 7 divides [Q(α):Q] by choosing a prime valuation of r not divisible by seven. The degree-seven field and Q(ζ₇) of degree six are linearly disjoint. Their compositum has degree 42, the full affine group order. The latter contains a cyclic normal subgroup C₇ acting regularly on the seven points.

If any one difference [P_i−P_j], i≠j, were torsion, all such differences would be torsion by double transitivity. They would then generate a finite Galois-stable abelian group D⊂J(K). For primes ell≠7, if C₇ acts nontrivially on its ell-primary part D_ell, it acts nontrivially on D_ell/ell D_ell. Indeed, the kernel of reduction of the automorphism group of a finite abelian ell-group to its Frattini quotient is an ell-group. One can see this directly: if u=1+T and T(D_ell)⊆ell D_ell, then T^j(D_ell)⊆ell^j D_ell, so a sufficiently large ell-power of 1+T is the identity by the binomial formula. Over the algebraic closure of F_ell the order-seven action is semisimple. The complement C₆ conjugates a generator to all six nontrivial powers. Thus any nontrivial eigencharacter forces all six to occur. This proves dim_Fell D_ell/ell D_ell≥6, and consequently ell⁶ divides #D.

## Finite reductions exclude every such module

At each chosen p∈{11,13,17}, p∤7ab and the plane and quotient curves have good reduction, by the exact critical-value test. The polynomial z⁷−r splits over the unramified extension of Q_p of degree e=ord₇(p) because gcd(7,p−1)=1 supplies a root in F_p and all seventh roots of unity appear over F_(p^e). The prime-to-p part of J(K)_tors always injects into J(F_(p^e)). The whole torsion injects here, since at p>2 the formal group over p times the ring of integers of an unramified extension is torsion-free by its convergent formal logarithm. Thus the entire order of D divides the greatest common divisor g of the finite Jacobian orders over the specified extensions.

If f_p is the degree-twelve characteristic polynomial, #J(F_(p^e))=|Res_X(f_p(X),X^e−1)|. The program computes these integers from the preceding exact counts. It factors g and verifies primality of all factors by trial division. No g is divisible by seven. For 21 of the 22 ratios, no sixth power of a prime divides g. At r=12 only the prime 2 could contribute to a rank of six. Use p=17, e=6, where the characteristic polynomial modulo two factors as

    (X+1)^4 (X⁴+X+1)(X⁴+X³+1).

The two quartics are relatively prime to X⁶−1 in F₂[X]. The generalized 1-eigenspace of the sixth power of Frobenius on J[2] can therefore have dimension at most four. Consequently J(F_(17^6))[2] has dimension at most four, whereas D₂ and D₂/2D₂ have the same number of cyclic factors. This also rules out that last nontrivial C₇ action.

It follows that C₇ acts trivially on every primary part and hence on D. For a generator σ and one point P put T=[σP−P]∈D. Telescoping the seven translates and using σT=T gives 7T=0. Since 7∤#D, T=0. Distinct degree-one points on a positive-genus curve represent distinct classes under the Abel map, giving the contradiction. If [Pα−O]−Q were torsion for rational Q, subtracting two conjugates would give precisely a torsion point difference of the excluded type.

The degree-seven trace can also be read without computing the Jacobian group. Put R_j equal to the quotient image of (0,j) for 1≤j≤3. The divisor of the invariant function x² on C_r has simple poles at the seven infinities and zero divisor O+2(R₁+R₂+R₃). Thus Tr[Pα−O]=2Σ_j[R_j−O]. The argument above does not require testing whether this rational trace belongs to 7J(Q).

## Replay and scope

Run python poles.py and compare its output with poles.json. It uses the frozen counts in ../length7-factors/factors.json. These results and geometric simplicity establish two required Gaudron transversality inputs. They do not provide an initial height bound or an effective basis for J(Q).
