# Rational 2-torsion forces an integral local obstruction at five

Let u,v be relatively prime positive odd integers, B=u+v, A=u³+v³, N=210768 and D=27(N/2)²−1=299856261311. The prior elementary order-two argument gives A=Dk³ and B=D h³ or 9D h³, with k>0, h>0 even. Here is the independent diagonal-curve step proving 5 divides B. Together with the integral local condition, it excludes every nonidentity rational torsion point on the Jacobian of a ratio with an integral solution, without bounding u,v.

The Fermat twist U³+V³=D has U=u/k, V=v/k. The usual Weierstrass map gives the short coordinates x_s=12D/(U+V), y_s=36D(U−V)/(U+V), satisfying y_s²=x_s³−432D². The integral minimal equation in use is
```
M: y²+y=x³−(27D²+1)/4 = x³−606917997770022329211367.
```
Here x_s=4x, y_s=8y+4. Thus x=3Dk/B and q=A/B³=x³/(27D²). All denominators in these rational identities are nonzero since D,k,B are positive. The given point G=(285979449,4773017430913) corresponds by U=(36D+y_s)/(6x_s), V=(36D−y_s)/(6x_s) to [u:v:k]=[49953:−27934:7] on the cube-sum model. These coordinates fix the model and the orientation of G; the source of the hypothetical point Q allows only positive u,v.

PARI's unconditional ellrank on M gives lower and upper bounds one. Its rational torsion is trivial. At good 2 the three points are O,(1,0),(1,1); G reduces to (1,1). Thus G is not a rational triple. Write E(Q)=Z·G₀; G=mG₀ for an integer m prime to 3. As the image at 2 has order three and G has nonzero image, any rational point reducing to O there belongs to 3M(Q). This implication is independent of all other prime factors of the index.

Since A=B(u²−uv+v²), the second factor is odd. From A=Dk³ write b=v₂(k)=v₂(B)/3≥1. The minimal abscissa x=3Dk/B has valuation −2b and Q reduces to O at 2, hence is a global triple. At good 5 the group has six points. In the completed-square short chart y'=y+1/2, the model reduces to y'²=x³+2. Its unique nonzero point of order two is (2,0), and the triple subgroup is O together with that point. If Q is affine at 5 it must have x≡2. Then q=x³/(27D²)≡4 modulo 5, since D≡1. The original order-two abscissa, divided by B², satisfies the monic equation
```
w³−3q w+q−Dq²=0.
```
If q is 5-integral, the monic equation forces w to be 5-integral regardless of the original B denominator. Reduction would give w³+3w+3=0, whose values for 0,1,2,3,4 are 3,2,2,4,4. This contradiction forces Q to reduce to O also at 5. Then v₅(x)<0, which in x=3Dk/B implies 5|B (indeed 5³|B by the exponent calculation).

Finally if 5|B then 5|A. The original integral ratio equation A X³−Y³−BX+Y−N=0 with affine integral X,Y would give Y³−Y+N≡0 modulo 5. But Y³−Y takes just 0,1,4 and −N≡2. Hence no such affine integral point exists. The proof does not assert rational insolubility of every order-two ratio, since negative valuations in a projective rational point can avoid that affine obstruction.

The good reductions, the exact seed, the cube-sum inverse and the two finite residue lists are independently checked by diagonal.gp. The reduction filtrations used here for smooth Weierstrass models are standard; the curve has discriminant prime to 10. See Silverman, *The Arithmetic of Elliptic Curves*, Chapters III and VII, and [PARI elliptic-curve documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html).
