# Uniform restrictions on the quartic four-input pencil

Let \(B=t^2+2\) and \(C=B^4-4B^3+5B^2-3B+1\) as in [the constructive family](QuarticFourInputs.md). The following two classifications apply for every integer parameter \(t\ge2\).

* The only polynomial \(H(B)\in\mathbb Q[B]\) of degree at most two that gives a positive integral input and a square product at infinitely many such \(t\) is \(B-1\).
* Suppose \(1+X(t)\) and \(1+BX(t)\) are squares in \(\mathbb Q[t]\). The only polynomial inputs in this class for which \(1+CX(t)\) is a polynomial square are zero and \(X_\pm=(t^2\pm t+1)^2-1\). Each other fixed polynomial in this class can succeed at only finitely many integer parameters. For the first 52 positive and negative Pell indices the two stated positive inputs are the entire list at every integer \(t\ge2\).

These are restrictions on indicated classes of formulas. The family also has the regular input \(B^3-4B^2+5B-4\). Each single fiber may have other inputs.

## Degree at most two in the coefficient \(B\)

Write \(F=(1+H)(1+BH)(1+CH)\). If \(F(t^2+2)\) takes rational square values at infinitely many integers \(t\), the squarefree part of that polynomial has degree at most two by Siegel's theorem. A finite root of odd order of \(F(B)\) gives two odd roots after substitution unless it is at \(B=2\), where it gives none. The constant case is already proved in the constructive paper.

For \(H\) linear, \(\deg F=8\). Hence \(F\) is a square up to a scalar, or has two distinct odd roots including \(B=2\). In the latter case \(H(2)=s\in\{-1,-1/2,1\}\), since \(C(2)=-1\). Write \(H=s+k(B-2)\) with \(k>0\). Either the quintic \(W=1+CH\) has a multiple root or it shares a root with \(1+H\) or \(1+BH\); otherwise \(F\) has at least five odd roots. The [coefficient verifier](verify-quartic-polynomials.mjs) computes the three exact resultants in \(k\) and tests all their positive rational roots. The only candidates at the three successive values of \(s\) are \(k=1,1/4,1\). The squarefree parts of the products after substitution, up to constants, have degrees \(6,8,0\), respectively. The last is \(H=B-1\).

In the square case, the rational root of \(1+H\) must also satisfy \(B=1\) or \(C=1\). Since
\[
 C-1=B(B^3-4B^2+5B-3)
\]
and the cubic has no rational root, the possibilities are 0 and 1. Write \(H=-1+k(B-a)\) for \(a=0,1\). A square also forces \(W\) to have a multiple root: its five distinct roots could not be covered by the other three roots counted with multiplicity. The discriminant gives only \(a=0,k=1\), again the known input.

For a genuine quadratic \(H\) the degree of \(F\) is eleven. The branch count forces \(F\) to have exactly one odd root in the variable \(B\). It is rational. At any odd root of \(1+BH\) other than this one, one must have \(B=1\) or \(B=C\). Here
\[
 C-B=(B^2-B+1)(B^2-3B+1).
\]
Both quadratics are irreducible. The odd support of \(1+BH\) has size one or three. In the first case \(1+BH=(1+dB)(1+eB)^2\). In the second, \(1+BH=(1+dB)(1-jB+B^2)\) for \(j=1\) or \(3\). These exhaust the possibilities: three distinct rational roots cannot be drawn from one possible shared rational value and one unmatched root. In both cases \(d>0\) by the positive leading coefficient, so \(-1/d<0\) is the unmatched root. Consequently \(1+H\) can have odd support only at \(B=1\) or \(C=1\). At 1 the cubic factor has even multiplicity or is nonzero, and \(C(1)=0\), so an odd root of \(1+H\) there is impossible. The irreducible cubic in \(C-1\) cannot divide \(1+H\). This leaves at most the single value \(B=0\); even degree excludes it on its own. Thus \(1+H\) is square up to a scalar.

In the single-root case the discriminant of \(1+H\) gives \(d=e^2/[4(e+1)]\), with \(e\ne0\). All remaining odd multiplicities must cancel, so \(1+CH\) is a square up to scalar. After clearing \(4(e+1)\) its leading coefficient is \(e^4\), and the polynomial would be the square of a cubic over \(\mathbb Q\). Matching the four highest coefficients determines this cubic. After clearing powers of \(e\), the three bottom coefficient errors have gcd one, as verified over \(\mathbb Z[e]\). For three distinct roots, the discriminant instead gives \((1-jd)^2=4d(1+d-j)\), leaving only \(j=1,d=1/3\). Here \(H=(-2+2B+B^2)/3\), and \(3(1+CH)/(1-B+B^2)=1+9B-7B^2-B^3+B^4\) is squarefree. This excludes the candidate.

## All polynomial Pell words

For \(1+X=Y^2,\ 1+BX=V^2\), write \(W^2=t^2+2\). The norm equation is \(V^2-BY^2=1-B\). In the Laurent ring \(\mathbb Q[t,W]=\mathbb Q[z,z^{-1}]\) with \(z=t+W\), conjugation sends \(z\) to \(-2/z\). The product of the two conjugate irreducibles \(z^2+2z+2\) and \(z^2-2z+2\) is \(z^4+4\), the numerator of \(t^2+1\) up to a Laurent unit. Each norm solution therefore consists of one of these irreducible factors times a Laurent unit. The particular choices \(1+W,1-W\) have the stated norm. Norm-one units are exactly \(\pm(z^2/2)^n,\ n\in\mathbb Z\). Conjugation and overall sign do not affect \(Y^2\).

It suffices to take the coefficient \(Y_n\) of \(W\) in \((1+W)(t^2+1+tW)^n\). It satisfies
\[
 Y_0=1,\quad Y_1=t^2+t+1,\quad
 Y_{n+2}=2(t^2+1)Y_{n+1}-Y_n,\qquad Y_{-n}(t)=Y_n(-t).
\]
The index zero gives \(X=0\), and indices \(\pm1\) give the constructive inputs. At \(t=1/2\), \(W=3/2,\ t^2+1+tW=2,\ C=-95/256\), and \(Y_n=(5\cdot2^n+2^{-n})/6\). For \(n\ge2\), the last factor \(G_n=1+C(Y_n^2-1)\) is negative there, so it cannot be a polynomial square. For \(n\ge4\) it is negative also at \(-1/2\), but positive at zero and near both infinities. It therefore has at least four distinct odd real roots. Its square-root curve has positive genus, and Siegel yields finitely many integral parameters for each fixed \(n\). The cases \(n=2,3\) are covered effectively below.

## All integer parameters through index 52

For each \(2\le n\le52\), expand \(\sqrt{G_n}\) from its positive leading coefficient at infinity. Clear the denominator of its polynomial part, writing it \(P/D\), and set \(R=D^2G_n-P^2\). At index two, the polynomials at both signs of \(t\) give \(0<|R|<2P-1\) for \(|t|\ge2\). Two distinct integer squares cannot differ by that amount when one is \(P^2\).

For the other indices \(q=-\operatorname{lc}(R)/(2\operatorname{lc}(P))\) is a positive integer and \(\deg R=\deg P-1\). Put \(m=|t|\). For both signs, above an explicitly verified small threshold,
\[
 \frac q{m+2}<\big|D\sqrt{G_n(t)}-P(t)\big|<\frac q{m-2}.
\]
The [Runge verifier](verify-quartic-pell-words.mjs) certifies the sign of \(R\), \(P(m-2)>q\), and both strict inequalities by expanding the corresponding polynomial differences about the threshold and checking their coefficient signs. In this display \(P,R\) are evaluated at the signed parameter. A square specialization produces a positive integer \(k=\big|D\sqrt{G_n}-P\big|\), hence \(q/k-2<m<q/k+2\). The checker splits at the larger of the threshold and \(\lfloor\sqrt q\rfloor+5\). It tests smaller parameters directly by quadratic residue filters. Above the split it visits each possible \(k\) and each integer in the enclosing interval, then tests \(R=(2sP+k)k\) modulo 1009 and 1013, with \(s=\operatorname{sign}(R)\), followed by exact arithmetic on every survivor. All floor divisions use integers small enough that the double-precision quotient cannot round past a nonintegral boundary: \(q<2^{50}\) and the gap to the nearest integer is at least \(1/k\).

There are 156,404,436 signed small-parameter cases and 625,614,422 enclosing-interval candidates. The first modular equality retains 629,329 large candidates and the second retains 656, all rejected by exact substitution. None of the small-parameter cases survives the full set of necessary square-residue tests. A separate direct Runge bound and ordinary square-residue scan for indices 2 through 32 also found no extra input over 685,107,663 signed parameter values.

~~~sh
node verify-quartic-polynomials.mjs
node verify-quartic-pell-words.mjs
~~~
