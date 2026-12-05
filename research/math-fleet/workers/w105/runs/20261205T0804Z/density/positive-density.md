# Exact Sun representations in an arithmetic progression

Let S consist of the natural numbers of the form
\[
  4^a9^b+4^c25^d+x^2+y^2,\qquad a,b,c,d,x,y\ge0.
\]
These are exactly the permitted four-square sums. For every positive integer m and every residue r modulo m, the following conditions are equivalent.

1. There is a Sun representation of r modulo m.
2. There is a constant C(m,r)>0 such that, for every sufficiently large X, at least C(m,r)X distinct integers in [1,X] belong to S and are congruent to r modulo m.

In particular the positive lower density is measured among **all** integers. The constant may depend on the fixed modulus and class. The conclusion also holds if one fixes the first restricted root and the exponent of two in the second root from any one local solution. For this fixed-witness statement the constant and threshold may depend on the witness. The earlier bounded-support congruence theorem therefore gives positive lower density in every class of every modulus with at most 85 distinct primes p>3, p equal to 3 modulo 4 and p squared dividing m. In particular this holds for every modulus below \(2.37\times10^{429}\).

## Preserving a local solution while varying one exponent

It suffices to prove the forward implication. Fix a local solution and write \(U=4^a9^b\) and \(m=5^e m'\) with \((m',5)=1\). Let h be the order of 25 modulo m', taking h=1 for m'=1. Choose \(d_*\equiv d\pmod h\) with \(d_*\ge d\) and \(2d_*\ge e\). Put \(V=4^c25^{d_*}\) and \(Q=25^h\). Every \(VQ^j\) with \(j\ge0\) equals the original second square modulo m' and vanishes modulo \(5^e\).

The original free roots give the required residues modulo m'. When e>0, lift a square root i of -1 from 5 to \(5^e\) by the simple-root lifting criterion. Every target t modulo \(5^e\) is the sum of the squares of \((t+1)/2\) and \((t-1)/(2i)\). Applying this to \(t=r-U\) and using CRT gives fixed congruences \(x\equiv x_0,y\equiv y_0\pmod m\) for which
\[
 U+VQ^j+x^2+y^2\equiv r\pmod m\quad(j\ge0).
\]

## An elementary bound for two pairs of squares

For integers \(0\le x,y,x',y'\le B\), let \(A_B(t)\) count solutions of \(x^2+y^2-x'^2-y'^2=t\). For \(B\ge2\) we have
\[
 A_B(t)\ll B^2\sigma_{-1}(|t|)\quad(t\ne0),\qquad A_B(0)\ll B^2\log(2B),
 \qquad \sigma_{-1}(s)=\sum_{g\mid s}1/g .
\]
Indeed set \((u,v)=(x-x',y-y')\) and \((s,z)=(x+x',y+y')\). This change is injective. Discarding the parity conditions only enlarges the count. The case \((u,v)=(0,0)\) contributes \((B+1)^2\) to t=0. Otherwise set \(g=\gcd(|u|,|v|)\). We need \(g\mid t\), with \(g\le B\). Write \((u,v)=g(u',v')\) and \(k=\max(|u'|,|v'|)\). There are at most 8k such primitive directions at height k. The solutions of \(u's+v'z=t/g\) lie along an integer line with step \((v',-u')\), giving at most \(1+2B/k\) points in the box \([0,2B]^2\). Summing for \(k\le B/g\) gives \(O(B^2/g)\) for each g. Summing the divisors of nonzero t, or all g up to B for t=0, proves the estimates.

## Averaging the geometric differences

For every fixed integer \(Q\ge2\),
\[
 \sum_{1\le l\le J}\sigma_{-1}(Q^l-1)\ll_Q J .
\]
For \((d,Q)=1\) write \(o(d)=\operatorname{ord}_d Q\), with \(o(1)=1\). All d with \(o(d)\le T\) divide \(M_T=\prod_{l=1}^T(Q^l-1)\). Consequently
\[
 \sum_{o(d)\le T}1/d\le \sigma_{-1}(M_T)\le M_T/\varphi(M_T)\ll_Q\log(2T)
\]
by the classical bound \(n/\varphi(n)\ll\log\log(3n)\) and \(\log M_T\ll_Q T^2\). The case \(M_T=1\) is immediate. Summing over dyadic order ranges yields \(\sum_{(d,Q)=1}1/(d\,o(d))<\infty\). Interchange the divisors and the exponents l and use \(\lfloor J/o(d)\rfloor\le J/o(d)\) to get the asserted average.

## Counting distinct integers

Let \(B=\lfloor\sqrt X/4\rfloor\), and take \(j=0,\ldots,J-1\) with \(VQ^j\le X/4\). Here \(J\asymp_{V,Q}\log X\). For sufficiently large X, each choice of j and roots in the two prescribed classes in [0,B] gives a positive integer at most X in the prescribed progression. Counting these triples with multiplicity R(n), we have \(\sum_n R(n)\gg_m XJ\). In the second moment, drop the coordinate congruences. Equal exponents contribute \(O(XJ\log X)\). For \(0\le i<j<J\), the difference is \(VQ^i(Q^{j-i}-1)\). The function \(\sigma_{-1}\) is submultiplicative, and \(\sigma_{-1}(VQ^i)\le\prod_{p\mid VQ}(1-1/p)^{-1}\). Thus the contribution of unequal exponents is
\[
 \ll_{V,Q} XJ\sum_{l\le J}\sigma_{-1}(Q^l-1)\ll_{V,Q}XJ^2 .
\]
The diagonal bound is also \(O_{V,Q}(XJ^2)\). Cauchy–Schwarz gives a lower bound of \((\sum R)^2/\sum R^2\gg_{m,V,Q} X\) distinct represented integers in the specified class. The reverse implication follows by reducing any exact representation in the class modulo m.

## Short intervals

With the same fixed local solution, for all sufficiently large X and all real H satisfying
\[
 6m\sqrt X\le H\le X,
\]
the interval \([X,X+H]\) contains \(\gg_{m,r} H^2/X\) distinct exact inputs in the specified class. In particular a positive proportion occurs in every sufficiently large interval \([X,2X]\).

To prove this, take all \(J\asymp\log X\) exponents with \(VQ^j\le X/4\) and assume \(U\le X/4\). For each admissible \(x\le\sqrt X/4\), the number \(T=X-U-VQ^j-x^2\) lies between \(7X/16\) and X. The interval from \(\sqrt T\) to \(\sqrt{T+H}\) has length \(H/(\sqrt{T+H}+\sqrt T)\ge H/(3\sqrt X)\). It therefore contains at least \(H/(6m\sqrt X)\) integers congruent to \(y_0\) modulo m. There are \(\gg_m\sqrt X\) choices of x. The first moment inside the interval is \(\gg_m HJ\). The unrestricted second-moment estimate above with \(B=\lceil\sqrt{2X}\rceil\) gives \(\ll_{V,Q}XJ^2\). Cauchy–Schwarz proves the claim.

W25 established positive density and stronger multiplicity estimates for the eight classes modulo 8. This result treats every fixed admissible modulus, fixes the first restricted root and the exponent of 2 in the second root, and gives a short-interval lower bound. [W25 source audit](https://github.com/tharunekam/math-work/blob/3edfc5fa0fd32a3a91737c693cbc435a32b6f35b/research/lefttosolve/OeisA308734.conjecture/analytic/density-source-audit.md)

The argument specializes a classical Romanoff-type second moment to a fixed admissible progression. Positive density of two squares and one fixed-base power without prescribed congruences is recorded by Roger Crocker in *On the sum of two squares and two powers of k*, Colloquium Mathematicum 112 (2008), [DOI](https://doi.org/10.4064/cm112-2-3). For the totient estimate see Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois Journal of Mathematics 6 (1962), Theorem 15, [DOI](https://doi.org/10.1215/ijm/1255631807).

This is a paper proof. The constant and the threshold for X depend on a chosen local solution, and no uniform lower bound for all individual inputs follows from the count.
