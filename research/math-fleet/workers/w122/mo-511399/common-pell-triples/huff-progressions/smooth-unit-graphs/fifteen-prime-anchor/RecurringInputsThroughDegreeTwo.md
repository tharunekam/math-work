# Recurring inputs through degree two with two fixed marks

The earlier W122 [full two-mark classification](../../../../fixed-pair-sections/CompleteTwoMarkClassification.md) proves the coefficient-line result inside a stronger theorem on the Pell conic. It also treats two possible simple-pole sections in the radical field. The proof here is an independent argument for the rational subfield. The 705-family arithmetic census and its 2,942 explicit regular progressions determine which individual rectangles realize the moving input.

Let \(a<b\) and \(h<k\) be any distinct pairs of positive integers. A marked input on \((a,b,c)\) is a positive integer \(x\) for which \((1+ax)(1+bx)(1+cx)\) is a square.

**Theorem.** Suppose a fixed rational function \(H(c)\in\mathbb Q(c)\) of degree at most two gives a positive integral marked input for infinitely many positive integers \(c>b\) that also have both \(h\) and \(k\) marked. Then
\[
 H(c)=h,\qquad H(c)=k,\qquad\text{or}\qquad H(c)=\frac{c-a-b}{ab}.
\]
The last formula gives an integral marked input exactly when \(c\equiv a+b\pmod{ab}\) and \(c>a+b\). Its square identity is \((1+ax)(1+bx)=1+cx\). The theorem applies to arbitrary fixed positive coefficient and input pairs, with unrestricted prime support.

For the 4,516 degenerate 47-smooth rectangles classified in DegenerateSupportedRectangles.md, exactly **705** rectangles realize the third formula infinitely often. The calculation gives every such coefficient on 2,942 explicit exponent progressions. In 215 of those rectangles even the smallest coefficient carrying the two original marks is greater than \(10^{100}\). The other 730 individually admissible rectangles never yield an integral regular input. A further 3,081 rectangles have no proper coefficient carrying the two fixed marks.

## Branch points for the two fixed marks

Put \(d_z=\operatorname{sf}((1+az)(1+bz))\) for \(z=h,k\). The two fixed inputs impose \(d_h u^2=1+hc,\ d_k v^2=1+kc\). Their intersection parametrizes a smooth conic in \(u,v\), geometrically a degree-four cover of the \(c\)-line, unramified away from \(-1/h,-1/k,\infty\). Each finite unramified point of the \(c\)-line has four geometric preimages. Suppose a polynomial radicand \(F(c)\) for a proposed extra mark has an odd-order root outside the two finite branch values. The double cover obtained by adding \(\sqrt F\) is geometrically connected and ramifies over at least four points on the conic. Its smooth completion has genus at least one by Riemann–Hurwitz. Siegel's theorem implies finitely many integral parameters: clearing fixed denominators makes \(c,u,v,\sqrt F\) integral outside a fixed finite set of primes and the affine model omits points over infinity. Thus recurrence forces all finite odd roots of \(F\) to belong to \(\{-1/h,-1/k\}\).

If a rational function takes integral values at infinitely many positive integer parameters, polynomial division by its denominator gives a polynomial part and a remainder tending to zero. Clearing the fixed denominators of the polynomial part, the remainder at such parameters lies in a fixed discrete lattice. It therefore vanishes infinitely often, so the rational function is a polynomial. For a constant positive integer \(m\), the extra radicand has its sole odd root at \(-1/m\); this forces \(m=h\) or \(k\). It remains to consider \(H(c)=Ac+B\) with \(A>0\).

The linear factors \(1+aH,1+bH\) have distinct real roots \(r_a<r_b\). At their respective roots the quadratic \(G(c)=1+cH(c)\) has values \(1-r_a/a\) and \(1-r_b/b\). Thus a root of a linear factor outside the two negative branch values can only cancel at \(r_a=a\) or \(r_b=b\). If both cancel in this way, solving \(H(a)=-1/a,\ H(b)=-1/b\) gives the regular formula. If only one is outside the branch values, it must be a simple positive root of \(G\). The other root of \(G\) is also positive, as its root product is \(1/A>0\). That second simple root has no remaining linear factor with which to cancel. A repeated root of \(G\) cannot cancel the original simple linear root.

Finally suppose both linear roots equal the negative branch values, necessarily \(r_a=-1/h,\ r_b=-1/k\). The quadratic is nonzero at both. It must have a double root, so \(B^2=4A\). Direct substitution gives
\[
 A=\frac{hk(b-a)}{ab(k-h)},\qquad B=\frac{bh-ak}{ab(k-h)}.
\]
But \(bh-ak=h(b-a)-a(k-h)\), and both positive terms have square strictly smaller than \(abhk(b-a)(k-h)\), since \(h(b-a)<abk(k-h)\) and \(a(k-h)<bhk(b-a)\). Hence \(B^2<A\). This excludes the final affine candidate.

## Quadratic formulas

Write \(H(c)=A c^2+B c+C\) with \(A>0\). The quadratics \(1+aH\) and \(1+bH\) are coprime and have the same axis of symmetry. Their simple roots must lie in \(\{a,-1/h,-1/k\}\) and \(\{b,-1/h,-1/k\}\) respectively, since \(1+cH\) can cancel their odd roots only at \(a\) and \(b\). If both quadratics are separable their four distinct real roots therefore exhaust \(\{a,b,-1/h,-1/k\}\). They have respective roots \(a,-1/i\) and \(b,-1/j\) for distinct \(i,j\in\{h,k\}\). Equality of the two root sums is impossible because \(b-a\ge1>|1/i-1/j|\).

They cannot both have a double root because their shared vertex would have to satisfy \(H=-1/a=-1/b\). If \(1+bH\) has a double root, then its vertex is the minimum of \(H\) with value \(-1/b>-1/a\). The two simple roots of \(1+aH\) would be nonreal, contrary to the preceding support condition. Thus \(1+aH\) has the double root.

If the two simple roots of \(1+bH\) are both the negative branch values, then \(1+cH\) is nonzero at them, with values \(1-c/b>0\). This cubic must have an odd root. It cannot be canceled by the double root of the first quadratic, nor by either of the roots of the second, so it contradicts the branch condition. In the remaining case the second quadratic has roots \(b,r\) with \(r<0\). Now
\[
  H=A(c-b)(c-r)-1/b,\qquad
  1+cH=(c-b)\big(Ac(c-r)-1/b\big).
\]
The quadratic factor has two distinct real roots of opposite signs. Its positive root gives an unmatched odd root of the product: the two displayed factors \(c-b\) in \(1+bH\) and \(1+cH\) already occur with combined even multiplicity, including if their root equals this positive root. This contradiction finishes the universal theorem.

## Exact regular progressions

For each of the 1,611 canonical progressions from the rectangle certificate write
\[
 X_j+Y_j\sqrt D=\alpha_i\epsilon^{n_0+js},\qquad
 c_j=\frac{X_j^2-k^2d_h}{hk^2d_h}.
\]
Here \(D,r,d_h,\alpha_i\) and the fundamental positive norm-one unit \(\epsilon\) are precisely those of the earlier certificate, and \(r^2=k(k-h)d_h\). The quantity \(2X_j^2-r^2\) is half the sum of \((X_j+Y_j\sqrt D)^2\) and its conjugate square. Consequently
\[
 H_j=\frac{2X_j^2-r^2}{kd_h}=2hkc_j+h+k,\qquad
 H_{j+2}=2P H_{j+1}-H_j,\quad
 P=\frac{\epsilon^{2s}+\epsilon^{-2s}}2.
\]
Therefore
\[
 c_{j+2}=2P c_{j+1}-c_j+\frac{(P-1)(h+k)}{hk}.
\]
The affine constant is integral because \(c_0,c_1,c_2\) are integral. The verifier also checks this divisibility and its value directly. Each prime-power divisor \(q\parallel ab\) gives a finite permutation of pairs \((c_j,c_{j+1})\bmod q\). The determinant of the linear part is one, so the orbit from its initial pair is purely periodic. Traverse one full period, record every \(j\) with \(c_j\equiv a+b\bmod q\), and intersect all prescribed residue sets by generalized Chinese remaindering.

The independent second calculation traverses each claimed local period by multiplication in the original quadratic ring modulo \(qhk^2d_h\). At every step it obtains \(c_j\bmod q\) directly from \(X_j^2\), checks the earliest return of the coefficient pair and reconstructs the global classes with the CRT operands reversed. The two routes agree on every residue. They inspect 170,986 local states, with maximum single period 56,483. Exactly 741 of the 1,611 seed progressions have compatible residues and 870 do not. A compatible residue class supplies arbitrarily large coefficients, so its regular input eventually exceeds both fixed inputs.

Each row of regular-rectangle-classes.json contains a rectangle index followed by its seed records. For a listed residue \(v\) and its period \(L\), set \(j=v+Lt\) and use the earlier exponent \(n_0+sj\). Retain \(c_j>a+b\) and discard the at most two values where the regular input equals an original mark when three distinct inputs are required. The recorded residue systems determine all answers without expanding the largest coefficients.

The same packet checks the independent square-coefficient search's four-input example \((8,35,770883)\). Its eight admissible square classes give the complete positive list \((x,y)=(1,15804),(28,2182725),(118,18844245),(2753,2122240900)\) under the unchanged unrestricted fixed-fiber solver. The fixed-fiber receipt and its test run with the regular calculation but have separate mathematical scope.

Run `node verify-regular-rectangle-classes.mjs` to replay both recurrence methods, all 2,942 classes, and the independent eight-class fiber. The previous rectangle proof supplies the two-mark progressions, and the genus argument above supplies the uniform classification through degree two.
