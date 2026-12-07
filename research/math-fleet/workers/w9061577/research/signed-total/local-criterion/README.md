# Local solubility for a fixed total of three square-pyramidal indices

Let \(P(a)=a(a+1)(2a+1)/6\) for any integer \(a\). Fix an integer \(e=a+b+c+1\), write \(s=2e+1\), and put
\[
C=P(e)-8782,\qquad D=s^3-27C.
\]
The following criterion determines whether \(P(a)+P(b)+P(c)\equiv8782\pmod m\) has a solution with \(a+b+c=e-1\) for every positive integer \(m\). The witnesses may depend on \(m\).

| Prime | Necessary and sufficient condition |
| --- | --- |
| 2 | \(4\mid C\), or \(C\) is odd and either \(D=0\) or \(v_2(D)\) is positive and even |
| 3 | \(e\bmod27\in\{0,1,2,5,6,9,10,11,13,14,15,16,18,19,20,23,24\}\) |
| 5 | \(e\bmod5\in\{0,2,3\}\) |
| 7 | \(e\not\equiv3\pmod7\) |
| \(p\ge11\) | Every \(e\) qualifies |

All four small-prime conditions must hold. The natural density of qualifying totals \(e\) is exactly **\(17/126\)**. These results concern congruence solutions and leave the existence of an integer representation of 8782 open.

## The plane cubic

The three integers \(j=e-a,\ k=e-b,\ l=e-c\) satisfy \(j+k+l=s\). Expanding the square-pyramidal polynomial gives the integer identity
\[
P(e)-P(a)-P(b)-P(c)=jkl.
\]
Conversely \(a=e-j,\ b=e-k,\ c=e-l\) recover the specified total. Given a solution modulo \(m\), choose integer lifts of \(j,k\) and take \(l=s-j-k\) exactly. Thus the problem reduces to solving
\[
F(j,k)=jk(s-j-k)-C=0
\]
modulo prime powers and using the Chinese remainder theorem. A solution over \(\mathbb Z_p\) gives solutions at every power of \(p\); conversely solutions at every power give a point of the compact set \(\mathbb Z_p^2\) by the nested closed-set property. The real fiber always has a point, since \(j=k=t,\ l=s-2t\) makes the product a real cubic polynomial in \(t\) with nonzero leading coefficient.

## The dyadic condition

The following argument works for any odd \(s\) and any \(C\in\mathbb Z_2\). If \(C\) is even, two factors must be even, hence \(4\mid C\). Conversely, set \(j=2,\ k=2v,\ l=s-2-2v\). The equation becomes \(v(s-2-2v)=C/4\). Modulo 2 this maps \(v\) to \(v\) and its derivative \(s-2-4v\) is odd, so any \(C/4\in\mathbb Z_2\) lifts.

If \(C\) is odd all the factors are odd. Put \(r=s/3\in\mathbb Z_2^\times\), and translate the factors to \(r+x,r+y,r-x-y\), with \(x,y\in2\mathbb Z_2\). Their product gives
\[
r^3-C=r(x^2+xy+y^2)+xy(x+y).
\]
Unless \(x=y=0\), write \(x=2^hu,\ y=2^hv\) with \(h\ge1\) and at least one of \(u,v\) odd. Then \(u^2+uv+v^2\) is odd. The second summand has strictly greater 2-adic valuation, so \(v_2(D)=2h\), since \(D=27(r^3-C)\). Equality \(D=0\) is realized by three copies of \(r\). Conversely, for \(v_2(D)=2h\) with \(h\ge1\), fix \(x=2^h\) and set \(y=2^hv\). After division by \(2^{2h}\), the right-hand side is \(r(1+v+v^2)+2^hv(1+v)\). Modulo 2 this equals the odd target, and its derivative \((r+2^h)(1+2v)\) is odd. Hensel lifting gives a solution.

## The odd primes

For \(p=3,5,7\), the companion script enumerates the complete two-variable residue table of \(F\). It records a witness and the smaller valuation \(h\) of the two partial derivatives at each accepted residue. The derivatives are \(k(l-j)\) and \(j(l-k)\). A zero modulo \(p^q\) with \(q>2h\) lifts over \(\mathbb Z_p\) by varying the variable with derivative of valuation \(h\). Indeed, a correction by a multiple of \(p^{q-h}\) adjusts the next digit and its quadratic error is divisible by \(p^{q+1}\); the derivative keeps the same valuation. This argument can be iterated.

For \(p=3\), the script takes \(q=3\), testing \(e\bmod81\). These 81 classes determine \(s\bmod27\) and \(P(e)\bmod27\), since \(P(e+81)-P(e)\) is divisible by 27. There are 45 classes with a unit derivative, six with \(h=1\), and 30 with no zero modulo 27. The 51 qualifying classes project to exactly the 17 classes modulo 27 displayed above, with all three lifts present for each. At 5 and 7 a unit derivative exists in each qualifying class modulo \(p\); every excluded class has no solution even modulo \(p\).

For \(p\ge11\), homogenize to \(JK(sW-J-K)-CW^3=0\). The three points at infinity are \([1:0:0],[0:1:0],[1:-1:0]\). Each is nonsingular by differentiation. If \(C\ne0\), an affine singularity requires \(j=k=l=s/3\), by the partial derivatives above. Thus for \(C\ne0\) and \(s^3\ne27C\) over \(\mathbb F_p\), this is a smooth projective plane cubic with a rational point, so Hasse's bound gives at least \(p+1-2\sqrt p>3\) rational points. Some point is therefore affine and nonsingular and lifts. When \(C=0\), choose \(j=0\) and \(k\notin\{0,s\}\) to obtain a unit derivative. In the remaining case \(r=s/3\ne0\), \(C=r^3\); use the smooth affine solution \((-r/2,-r/2,4r)\). Hasse's bound is stated in [Andrew Sutherland, MIT 18.783, Lecture 7, Theorem 7.3](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec_full.pdf#page=83).

## Density

The cases with \(4\mid C\) are \(e\equiv3,4\pmod8\) and contribute \(1/4\). The odd-\(C\) cases have \(e\equiv1,2\pmod4\). On either such class \(D/2\) is uniformly distributed over the dyadic integers. Indeed \(D=(216\cdot8782+9s-s^3)/8\), and replacing \(e\) by \(e+4t\) changes \(D\) by \(t(9-3s^2-24st-64t^2)\), whose valuation is \(1+v_2(t)\) for \(t\ne0\). After division by 2, the induced map of residues is an isometry and hence a bijection at every finite level. The limiting probability of odd valuation for \(D/2\) is \(\sum_{j\ge0}2^{-(2j+2)}=1/3\); the zero case has density zero. The dyadic contribution is consequently \(1/4+(1/2)(1/3)=5/12\). Finite truncation and the Chinese remainder theorem give the joint density
\[
\frac5{12}\,\frac{17}{27}\,\frac35\,\frac67=\frac{17}{126}.
\]
The error from the unsorted high-valuation dyadic tail tends to zero, so this yields ordinary natural density in either direction on the integer line.

## Reproduction and verification scope

Run `node fixed-total-local.mjs` to reproduce the finite tables. The script also compares the dyadic criterion against every possible product for each odd sum residue at moduli \(4,8,16,32,64,128,256\). The proof above is a mathematical derivation using Hasse's theorem and elementary lifting. The checked numerical tables are in this directory; this particular fixed-total criterion has no Lean kernel receipt.
