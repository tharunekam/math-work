# A sparse-exponent obstruction for decimal triangular families

Let \(D\) be the ordinary decimal adjacent absolute-difference map. The following is a finiteness result about one way of constructing solutions to A087597. It gives no bound for the largest exceptional exponent. The unrestricted root remains open.

## Squares at powers of a fixed integer

**Lemma.** Fix an integer \(B\ge2\) and a nonzero polynomial \(f\in\mathbb Q[X]\). If \(f(B^k)\) is a rational square for infinitely many nonnegative integers \(k\), then
\[
 f(X)=cX^e H(X)^2,\qquad H\in\mathbb Q[X],\quad
 c\in\mathbb Q^\times,\quad e\in\{0,1\}.
\]
Outside the finitely many zeros of \(H(B^k)\), this representation is also an exact test. The successful exponents are precisely the parity classes for which \(cB^{ek}\) is a rational square. In particular, if \(f(0)\ne0\), infinitely many successes force \(f\) to be a square in \(\mathbb Q[X]\).

*Proof.* By factoring over \(\mathbb Q\), write \(f=cX^e H^2 g\), where \(g\) is squarefree, \(g(0)\ne0\), and constants have been absorbed in \(c\). Suppose \(g\) is nonconstant. Remove the finitely many zeros of \(H(B^k)\). There is a fixed residue \(0\le r<4\) containing infinitely many remaining successful exponents. Put \(t=B^{(k-r)/4}\), so that \(B^k=B^r t^4\). From a rational square root \(v\) of \(f(B^k)\) one obtains
\[
 \left(\frac{v}{t^{2e}H(B^k)}\right)^2=cB^{re}g(B^r t^4).
\]
Choose a fixed positive integer \(L\) so that \(P(T)=L^2cB^{re}g(B^r T^4)\) has integer coefficients. The preceding equation yields a rational square root of the integer \(P(t)\), hence an integer square root. The pairs \((t,y)\) obtained this way are infinitely many integral points on \(y^2=P(t)\).

The polynomial \(P\) is squarefree over \(\overline{\mathbb Q}\). A common root of \(P,P'\) could neither be zero, since \(g(0)\ne0\), nor be nonzero, since then its fourth power times \(B^r\) would be a common root of \(g,g'\). Its degree is \(4\deg g\ge4\). The double cover of the projective line defined by \(y^2=P(t)\) is branched at its \(4\deg g\) distinct finite roots; its even degree gives two unramified geometric points above infinity. Riemann–Hurwitz gives genus \(2\deg g-1\ge1\). Siegel's theorem on integral points therefore implies that this affine curve has only finitely many integral points, a contradiction. Thus \(g=1\). If \(e=0\), any nonzero successful value forces \(c\) to be a rational square. If \(e=1\), the square class of \(cB^k\) depends only on \(k\bmod2\). This proves the claim. [Corvaja–Zannier, *A subspace theorem approach to integral points on curves*, C. R. Math. 334 (2002), 267–271](https://www.numdam.org/item/CRMATH_2002__334_4_267_0/)

## Decimal words with synchronized repetitions

Fix finitely many decimal words of the form
\[
 W_0 U_1^{a_1 k+b_1} W_1\cdots U_h^{a_h k+b_h}W_h,
\]
where \(U_j\) are nonempty, \(a_j\) are nonnegative integers, \(b_j\) are fixed integers, and the powers denote concatenation. Assume the displayed expression is an ordinary decimal representation for all sufficiently large \(k\) with a nonzero first digit. Fixed words may be empty. Let \(m(k)\) be the represented integer. For this family, either there are only finitely many \(k\) such that both \(m(k)\) and \(D(m(k))\) are triangular, or both are triangular for every sufficiently large \(k\).

*Proof.* Discard fixed empty runs. Shift \(k=k_0+\ell\) until each remaining growing run contributes at least one copy at \(\ell=0\). In concatenation, appending a length-\(w\) word of value \(A\), repeated \(r\) times, sends the previous value \(v\) to
\[
  10^{wr}v + A\frac{10^{wr}-1}{10^w-1}.
\]
When \(r=a\ell+b'\) with \(b'\ge0\), this operation takes polynomials in \(X=10^\ell\) to polynomials in \(X\), with coefficient denominators prime to 10. Thus \(m(k_0+\ell)=P(X)\) in this coefficient ring. For the difference word, treat the first copy of each run separately. Its internal difference digits and the difference with the previous piece are fixed. Each subsequent copy contributes exactly the same list of differences, starting with the difference between the last and first digits of the repeated word. Interfaces with subsequent pieces are fixed too. At the very first digit there is no incoming difference. The same formula therefore gives \(D(m(k_0+\ell))=Q(X)\) with denominators prime to 10, allowing any leading zeros in the difference word. This argument accommodates constant runs or words of length one.

In particular \(8P(0)+1\) and \(8Q(0)+1\) are both nonzero, since each is 1 modulo 8 in the localization of the integers at 2. Apply the lemma separately to the two discriminants. Infinitely many simultaneous successes force both to be rational polynomial squares. Conversely, those identities imply that each discriminant at \(X=10^\ell\) is a rational square and a positive integer congruent to 1 modulo 8. Its rational square root is therefore an odd integer. The identity \(8T_n+1=(2n+1)^2\) gives both triangularities at every \(\ell\ge0\).

Two consequences quantify the restriction.

- If the growing word has total length slope \(s=\sum_j |U_j|a_j>0\), then \(P\) has degree \(s\). This follows either from concatenation or from the decimal length, which is \(s\ell+O(1)\) with first digit nonzero. Odd \(s\) excludes infinitely many triangular inputs to this template, irrespective of \(D\).
- For a single growing run surrounded by fixed words, \(8P(X)+1=A X^s+C\) with \(A,C\ne0\) and \(s>0\). This polynomial has only simple roots, so it cannot be a square. Only finitely many such words can themselves be triangular, even along a sparse exponent subsequence.

## Relation to W07 and limitations

The W07 handoff distinguishes exclusion of polynomial-index solutions on a whole arithmetic progression from the possibility of sparse successful exponents. For any family in which W07's digit evaluation supplies an eventual rational output polynomial \(Q(10^k)\) on each of finitely many exponent classes, the lemma closes this particular sparse loophole whenever the previously proved exclusion applies to **every** infinite arithmetic progression of admissible exponents. Indeed an infinite successful class forces \(8Q(10^k)+1\) to be square along an entire eventual parity subclass. To apply this to a class \(k=r+h\ell\), substitute \(10^rX\) and take base \(10^h\). This implication uses the exact hypotheses of the prior classwise evaluation and progression exclusion. It does not supply them from the index file alone. The synchronized-word result above has its own direct proof and covers arbitrary fixed block widths. [W07's recorded scope](https://github.com/tharunekam/math-work/blob/783255999afc09868a0e687579502875fe27ae01/research/math-fleet/workers/w07/runs/20261203T0739Z-a087597-594793f51e18/READ_FIRST.md)

A family with independently varying run lengths, with a number of block changes that grows with the parameter, or with an unrelated non-decimal-base recurrence need not admit these polynomial evaluations. Even for synchronized words, the result allows polynomial square identities when the total length slope is even. Siegel finiteness is ineffective here. This note neither enumerates exceptional exponents nor establishes a full-root solution. The fourth-power specialization provides a direct integral-curve argument for the same obstruction as deleting the fibers over zero and infinity in an S-integral formulation. The concurrent certificate review independently proposed that specialization.
