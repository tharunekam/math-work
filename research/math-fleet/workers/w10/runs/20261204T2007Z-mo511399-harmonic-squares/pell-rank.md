# Harmonic Pell family and the generic rank

Put g=gcd(m+n,2), 0<m<n, gcd(m,n)=1. The primitive harmonic slopes are (m(m+n),2mn,n(m+n))/g. If m²+n²−14mn=d², the input x=8g/d² makes the three factors the squares of (3m−n)/d, (m+n)/d, and (m−3n)/d. The recurrence (m,n)→(n,14n−m) preserves gcd and this equation. The seeds (1,14) and (1,15) give infinite families with d=1,g=1,x=8 and d=4,g=2,x=1 respectively. These are explicit one-mark constructions.

## Constant sections on hyperbolic conics

More generally fix rational κ>2, nonzero d, and one value of g, and consider m²+n²−κmn=d². For a positive constant x let K=xd²/g, u=m/n and D=u²−κu+1. Over the conic's function field Q(u,√D), normalized factors are Q1/D,Q2/D,Q3/D, where

    Q1=D+Ku(u+1), Q2=D+2Ku, Q3=D+K(u+1).

Each Q is coprime to D. Distinct Q's can have a common zero only at u=1. The other possible difference roots, 0 and −1, fail by D(0)=1 and D(−1)=κ+2. Since D is squarefree, a product which is square over Q(u,√D) requires Q1 Q2 Q3 to be square up to a constant over the algebraic closure of Q(u)'s constant field, i.e. a square in Qbar[u] up to a nonzero constant. Indeed squaring in the quadratic field gives either a square in Q(u) or D times such a square, and the latter has odd orders at D's roots.

If κ=2+2K all three vanish at 1. Then Q2=(u−1)² and the respective second roots of Q1,Q3 are 1/(1+K) and 1+K. They are distinct and different from 1 for K>0; their odd orders exclude a square. Otherwise all three must have double roots individually. The discriminants impose 2K−κ=±2 and (K−κ)²=4(1+K). The positive solution is K=8, κ=14. The identities above verify the converse. This classifies positive constants giving function-field identities on these conics.

## Exact rank and boundedness of all rational sections on the κ=14 conic

Write q=(m+n)/d, s=2(n−m)/d, t=xd²/(8g). The base s²=3q²+1 has parameter u with q=2u/(1−3u²) and s=(1+3u²)/(1−3u²). On this base the target curve is

    y²=(1+(q²−1)t)(1+8q²t+4q²(q²−1)t²).

Two sections are P0=(0,1) and P1=(1,q(2q²+1)). If U=1+(q²−1)t, C=4q²(q²−1)², X=4q²(q²−1)U and Y=C y, the curve is Y²=X³−H²X with H=2q(q²−1)s. After adjoining √H it becomes E1 defined by Z²=T³−T. The quadratic extension is the function field of the smooth completion of

    C3: v²=−u(1+3u²)(u²−1)(9u²−1),

because H is the polynomial on the right times 4/(1−3u²)^4. Its polynomial is squarefree of degree seven and its genus is three. Every rational section supplies a rational morphism C3→E1 changing sign under v↦−v. A constant such morphism is 2-torsion. By choosing the rational point at infinity on C3, the nonconstant maps determine homomorphisms Jac(C3)→E1, with only constants in the kernel. Three sections independent modulo torsion would yield three linearly independent invariant differential pullbacks over Q. Indeed a rational linear dependence, after clearing denominators, makes the corresponding sum of morphisms constant in characteristic zero. The product homomorphism to E1³ would then have invertible differential, so Jac(C3) would be isogenous over Q to E1³.

At the good prime 5, the polynomial defining C3 stays squarefree (the factors remain disjoint and simple). The values of its right side at u=0,1,2,3,4 are all zero, giving five affine points and one point at infinity, trace 0. E1 has eight F5-points and trace −2. Isogenous abelian varieties have the same Frobenius trace at good primes, and the trace on the Jacobian is 5+1−#C3(F5). This excludes an isogeny to E1³. Thus the rational rank is at most two. The group is finitely generated via the Jacobian Hom description and the finite constant kernel.

At either place q=∞ the equation in coordinates (U,y) is

    (1−q^−2)y²=4U³−(3+q^−2)U.

This is good reduction in residue characteristic zero, with 1/q a uniformizer since 1−3u² has two simple roots. P0 reduces to (1,1), which is nontorsion: on the equivalent special fibre Y²=X³−12X its image is (4,4), and its double has abscissa 49/4, violating Nagell–Lutz for torsion on an integral short equation. P1 reduces to the identity, and the formal parameter U/y has order exactly one there by U=q², y=q(2q²+1). No nonzero integer multiple of P1 is torsion, since in characteristic zero multiplication in the formal group preserves this order. Hence the two sections are independent, proving rank exactly two.

For any section R specializing to the identity, some integer multiple is a combination of P0,P1, since they span the rational Mordell–Weil group modulo torsion. Multiply further to kill the torsion. Reduction then shows the P0 coefficient must be zero. For nontorsion R the P1 coefficient is nonzero, and the formal parameter of R consequently has order one, since integer multiplication preserves order. Thus U has a pole of order two, giving bounded t=(U−1)/(q²−1). A section not reducing to the identity has bounded U and t→0. This proves that all sections with finite t-coordinate have bounded t at both places at infinity.

For fixed d,g, a rational section giving positive integer x on infinitely many integral points of the conic must therefore be constant: the bounded integer values form a finite set, and a nonconstant rational function attains each value only finitely often. The constant calculation above leaves x=8g/d². Isolated specializations and rational functions whose ordinate lies on a separate double cover are outside this conclusion.

## Exhaustive finite harmonic census

For H=1,000,000 enumerate m²<H, m<n≤H/m, gcd(m,n)=1, b=2mn/g≤H, 1≤x≤floor(H/b). The other integer factors are 1+ax and 1+cx. The code discards only nonsquares modulo 64,63,65,187,437,899. Every survivor undergoes an exact BigInt square root. There are 3,038,501 primitive coefficient triples, 23,803,839 integer marks and 29,600 final square tests. Exactly eleven charts have a mark, each a singleton. All hits are in the JSON receipt. The unsieved control H=1000 checks 6,839 inputs against the modular implementation. This census covers all primitive triples with bx≤H. An imprimitive scaling can only shrink the corresponding primitive mark set.

The earlier historical 14,725-chart triangle/Mordell–Weil word search is preserved separately at 9d5189ed44b9f253aad8357b15bcaef7de1d9dfe in checkpoint-harmonic. The present census covers five witnesses with n>220, outside the historical chart cut-off. Its single height bound gives no result about arbitrary marks.

The question requesting six distinct positive integral inputs remains open.
