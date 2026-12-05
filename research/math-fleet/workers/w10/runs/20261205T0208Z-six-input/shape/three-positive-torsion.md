# Three positive integral marked points cannot sum to nonzero two-torsion

Let A, B, C be distinct positive integers, and let E be the elliptic curve y²=(1+Ax)(1+Bx)(1+Cx), with its usual point at infinity as identity. There are no three distinct positive integers x,y,z with integral ordinates and choices of signs satisfying Pₓ+Pᵧ+P_z=T for a nonzero rational point T of order two. The earlier two-positive mixed-edge examples also use the distinguished input zero. This theorem permits arbitrary signs and requires that all three inputs be positive and distinct.

Assume B<C<A. Write δ=1/A, b=1/B−δ and c=1/C−δ, both positive. The real change of variables U=x+δ, Y=y/√(ABC) gives the monic cubic Y²=U(U+b)(U+c). Points at any positive input are on its unbounded real component. We show this component property directly, together with a quantitative bound.

At the first two inputs let U=x+δ, V=y+δ; they are distinct. Put t=bc, L=√[U(V+b)(V+c)] and M=√[V(U+b)(U+c)]. For the two choices of relative ordinate sign the U-coordinates of the sum are (L±M)²/(U−V)². This follows from the monic-cubic secant formula: L²+M²=Y(U)²+Y(V)²−(U+V+b+c)(U−V)² and L²M²=Y(U)²Y(V)². Since L²−M²=−(U−V)(UV−t), both coordinates are at least

    (UV−t)²/(L+M)² > 0.

Here UV>xy≥2 whereas t<1/(BC)≤1/2. For either smaller root e∈{−b,−c}, translating the positive U-point Z=z+δ by (e,0) gives the abscissa e+e(e−h)/(Z−e)=e(Z−h)/(Z−e)<0, with h the other negative root. Thus the involved two-torsion point can only be (0,0). Translation by (0,0) gives U=t/Z, so

    Z ≤ t [(1+b/V)^(1/2)(1+c/V)^(1/2)/√U
           +(1+b/U)^(1/2)(1+c/U)^(1/2)/√V]² / [1−t/(UV)]².

Using (l+m)²≤2(l²+m²), increasing b,c to 1/B,1/C, and decreasing U,V to x,y gives a simple bound. It is nonincreasing in all four positive integer lower bounds B,C,x,y:

    z < Z ≤ [2/(BC)] ·
      [(1+1/(By))(1+1/(Cy))/x + (1+1/(Bx))(1+1/(Cx))/y]
      / [1−1/(BCxy)]².

If B≥2 then C≥3; any two distinct positive marks after ordering satisfy x≥1,y≥2. Substitution gives z<118/121<1. Therefore B=1. Next, if C≥3, choose the two largest of the three distinct positive inputs, so x≥2 and y≥3. The bound becomes z<286/289<1. Thus C=2. On (1,2,A), the presence of two marks at least 3 would let us take x≥3, y≥4, giving z<494/529<1. The suggested triple must therefore contain both 1 and 2.

The two radicands at those inputs are 6(1+A) and 15(1+2A). Their squarehood implies respectively A≡2 and A≡1 modulo 3, a contradiction. The result follows without a height or rank assumption.

The exact rational-bound evaluations, the three chord identities and the last congruence replay are in three_positive_torsion.py. The theorem excludes a possible group relation among three marks; the original existence question for six marks does not impose this relation.
