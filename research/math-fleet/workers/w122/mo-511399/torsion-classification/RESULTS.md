# All positive integral torsion inputs for the three-factor square problem

Let a<b<c be positive integers. Use the point at infinity as identity on the elliptic curve E given by y²=(1+ax)(1+bx)(1+cx). A rational torsion point has a positive integer abscissa in exactly the following cases, up to sign of its ordinate and permutations of the three coefficients.

| (a,b,c) | x | Positive y | Order of (x,y) |
| --- | ---: | ---: | ---: |
| (1,4,9) | 1 | 10 | 6 |
| (3,8,35) | 1 | 36 | 8 |

Both curves have rank zero. Consequently, if a single triple has two or more distinct positive square-producing inputs, **every** such input gives a point of infinite order. In particular this holds for every input of any possible six-input solution of MO511399.

## Torsion orders and a bound on the second coefficient

Put A=abc, B=ab+ac+bc, C=a+b+c and F(z)=Az³+Bz²+Cz+1. The change of coordinates U=Az, V=Ay takes E to the monic model V²=U³+BU²+ACU+A². All three finite branch points are rational, so E has full rational 2-torsion. Mazur's torsion theorem leaves orders 1,2,3,4,6,8. Positive integral inputs have nonzero ordinate and represent affine points. [Mazur's classification, MIT arithmetic geometry notes](https://math.mit.edu/classes/18.782/2023sp/LectureNotes24.pdf)

For any rational point of order three with positive abscissa z, the 3-division polynomial gives

    3A²z⁴+4ABz³+6ACz²+12Az+4B−C²=0.

Here C²−4B=c²+(a−b)²−2c(a+b)<c². If z²≥1/(ab), the single term 6ACz² is already at least 6c², which is impossible. For order four the point has the same abscissa as its translate by its nonzero double. At the root −1/i, with the other coefficients j,k, the equal-abscissa equation is A z²+2jk z+j+k−i=0. It follows again that z²<i/A≤1/(ab). These two bounds also imply z<1/√(ab) for nonpositive abscissas. Thus a positive integral input cannot have either order. If its order is six or eight, its double has abscissa z<1/√(ab).

Let α=1/a, β=1/b, γ=1/c. At an input x>0 set u=x+α, v=x+β, w=x+γ. The tangent formula and (uv+vw+wu)²≥3uvw(u+v+w) give

    z=(uv+vw+wu)²/(4uvw)−(2x+α+β+γ) ≥ (x−α−β−γ)/4.

The inequality follows by expanding the sum of the three squared pairwise differences of uv,vw,wu. Therefore x<1/a+1/b+1/c+4/√(ab). Distinctness gives x<11/6+4/√2<5. Since the same bound is strictly less than 7/a, also a≤6.

To bound b, suppose b≥100 and x≥1. Write r=α/x, s=β/x, t=γ/x, so r≤1 and s,t≤1/100. Let e₁=r+s+t, e₂=rs+rt+st and e₃=rst. Then

    z/x=(1−2e₂−8e₃+e₂²−4e₁e₃)/(4(1+r)(1+s)(1+t)).

Using e₁≤1.02, e₂≤.0201 and e₃≤.0001 bounds the numerator below by .958592 and the denominator above by 8.1608. In particular z>x/10≥1/10≥1/√(ab). This contradicts the bound on the double. Hence b≤99. Since 1/c<1/b, if x−1/a−2/b is positive its square times ab must be less than 16. These tests leave 187 triples (a,b,x), with no bound on c.

## Exact elimination of the last coefficient

Write z=N/D. The exact tangent formula gives

    N=A²x⁴−2ACx²−8Ax+C²−4B,     D=4AF(x)>0.

For each of the 187 cases substitute N/D into the 3-division polynomial and the three order-four equations, clearing denominators by D⁴ or D². This gives 748 nonzero polynomials in c. The standard-library script classify.py isolates every integer root greater than b. It shifts the variable by an integer K until every nonzero coefficient of the shifted polynomial has the same sign and its constant is nonzero. This excludes the entire infinite tail. Below K it bounds the individual Taylor terms on integer intervals and evaluates remaining integers directly. The largest K is 8,960. Exact multiplication on the monic group verifies the orders shown in the table.

Independently, replay.py specializes the standard division-polynomial recurrences on the monic model, removes the factors for lower orders analytically, and finds all degree-one factors over the rationals using polynomial arithmetic in SymPy. This second calculation gives the same two coefficient triples and ordinates. The first root isolation uses Python integers only. Both scripts and raw results are included.

## Rank of the two curves

After translating U, each exceptional model has equation V²=U(U+d)(U+e), with (d,e)=(5,32) and (81,256) respectively. In full 2-descent the square classes of U,U+d,U+e give an injection E(Q)/2E(Q) into triples of rational square classes. At a root replace its zero coordinate by the product of the other two differences. The point at infinity maps to (1,1,1). [Complete 2-descent, Lecture 27](https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2021/04/MATH-5020-Elliptic-Curves-Lecture-27.pdf)

A nonbranch rational input has U=u/v² with gcd(u,v)=1. This follows by taking valuations in the monic cubic whenever the abscissa has negative valuation. The squarefree representatives of u,u+dv²,u+ev² have signs (+,+,+) or (−,−,+), their product is a square, and their prime supports divide de, d(e−d), and e(e−d), respectively. Indeed a prime of odd valuation in one factor occurs in another, and is coprime to v. The same support and sign conditions hold at the three roots, whose special representatives are verified directly.

For each candidate class triple (d₁,d₂,d₃), descent.py tests the necessary equations u=d₁w₁², u+dv²=d₂w₂², u+ev²=d₃w₃² modulo the specified prime powers, including every u,v with gcd(u,v,M)=1. The 16 possible classes on (5,32) reduce to 4 modulo 64. On (81,256) the 32 possibilities reduce to 8 modulo 64 and the modulo 81 test leaves four of those eight. The branch-point classes satisfy these congruences by setting the corresponding wᵢ to zero. The identity class also passes. The output lists all four surviving classes in each case. By Mordell–Weil, |E(Q)/2E(Q)|=2^(rank+2) for full rational 2-torsion, so each curve has rank zero.

The computations, external classification and written argument establish a restriction on the full question. The present packet does not contain a formal proof of Mazur's theorem or a six-input witness.

Independent finite-group enumeration recovers all 12 and 16 rational torsion points respectively. The only positive integer abscissa in each group is 1. The same script replays the local class counts by intersecting square-residue sets. [Lean-verified analytic inequalities at W122](https://github.com/tharunekam/math-work/blob/fd9a9e93f0b05634709fd3c1f9bbc01560ecb710/research/math-fleet/workers/w122/runs/mo511399/elliptic-vieta-independent/TORSION-AND-DESCENT.md)
