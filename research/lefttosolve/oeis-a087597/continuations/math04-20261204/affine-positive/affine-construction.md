# Exact positive-slope construction for an affine rational input

Let \(n=(az+b)/d\), where \(a>0\), \(d>1\) is prime to ten, \((a,d)=1\), and \(z\) ranges over a fixed progression of powers of ten on which \(n\) is an integer. Write \(m=n(n+1)/2=A z^2+B z+C\) with
\[
   A=a^2/(2d^2),\quad B=a(2b+d)/(2d^2),\quad C=b(b+d)/(2d^2).
\]
The positive-slope case means that the leading limit \(\Gamma(A)=\lim D(m)/z^2\) is nonzero. The terminating case \(d=1\) and all slopes \(d\le509\) have already been studied in the pinned work; this note uses its necessary cyclic test and gives a complete middle/terminal reconstruction for a supplied slope. [W07 denominator theorem](../cyclic/pinned-w07/endpoints/endpoint-results.md) · [Earlier two large denominators](../cyclic/endpoint-review.md)

## Real endpoint and cyclic denominator

The leading input has its unique nonterminating decimal. Each fixed significant prefix of \(m/z^2\) eventually equals that prefix of \(A\), and the degree-scaled tail of the difference word is bounded by the first discarded place. Thus \(\Gamma(A)\) is the real number obtained by omitting the top input digit and reading each adjacent absolute difference at the place of the lower input digit.

For its explicit rational value, choose an even decimal shift \(M=10^{2j}\) such that \(MA\ge1\). Write \(I=\lfloor MA\rfloor\), let \(t\) be its tenths digit, and let \(w_0,\ldots,w_{L-1}\) be the repeating word after the tenths digit. Form \(N\) from the \(L\) differences \(|w_i-w_{i+1}|\), with indices cyclic and the leading zeroes retained in the length. Then
\[
 M\Gamma(A)=D(I)+\frac{|I\bmod10-t|}{10}
       +\frac{|t-w_0|+N/(10^L-1)}{100}.
\]
This is a direct placement of the digit crossing the decimal point, the next digit, and the infinite cyclic tail. With no preliminary shift, the post-tenths remainder for modulus \(d^2\) is \(5a^2\bmod d^2\); applying \(M\) only rotates it in the decimal cycle. An unbounded positive affine output requires \(8\Gamma(A)\) to be a rational square. Its reduced denominator away from two and five is
\[
     e^2=\frac{10^L-1}{\gcd(N,10^L-1)}
\]
if such a square is to exist. The right side is unchanged by rotation because ten is invertible modulo \(10^L-1\), and a longer repeated word reduces to the same fraction. If the right side is nonsquare, every numerator in this rotation orbit fails regardless of its magnitude or integer prefix. A square denominator alone does not prove the full real square or a family.

The program marks every distinct \(5a^2\pmod{d^2}\) for \((a,d)=1\), traverses the full multiplication-by-ten cycle from each remaining marked start, and clears every marked element reached. Each start is a unit, so each orbit has order \(\operatorname{ord}_{d^2}(10)\). It constructs the full unsigned cyclic numerator, including its wrap, computes the exact greatest common divisor, and uses the integer perfect-square predicate. It checks that every marked residue is covered. The checksum in the receipt supplements the counts; it is not a test for squareness. [GMP enumerator](cyclic_denominator.cpp) · [Range selector](run_cyclic.py)

The 37 new short-period denominators are precisely the remaining \(511\le d\le4000\) with \((d,10)=1\) and \(\operatorname{ord}_{d^2}(10)\le6006\), after deleting the previously computed \(759,1461\). The three separately chosen decimal patterns were \(9999,10001,11111\). The resulting 40 new denominators give 71,777,369 marked residue classes in 6,412 orbits. None has square reduced cyclic denominator. The known \(d=3,11,759,1461\) controls are separately listed and excluded from these totals. [Receipt](cyclic-denominators.json)

Three further cases use the prime 487, for which \(10^{486}\equiv1\pmod{487^2}\). The denominators \(4383,13149,5357\) have respective periods \(486,486,5346\). They give 13,149, 118,341 and 2,435 rotation orbits. None of the 38,460,825 marked residues across these three denominators has square cyclic denominator. [Receipt](wieferich-487-cycles.json)

## Full eventual polynomial from a supplied numerator and intercept

Pass to a phase where \(z=Q^k\) with \(Q=10^L\equiv1\pmod{d^2}\) and \(a+b\equiv0\pmod d\). An original progression with a different period splits into finitely many such phases; absorb its fixed initial decimal power into \(a\). Choose \(H_0\ge1\) so \(A'=AQ^{2H_0}\ge1\), and put \(B'=BQ^{H_0}\). Both new coefficients and \(C\) have denominator dividing \(d^2\). Write
\[
 H=\lfloor A'\rfloor,\quad \alpha=A'-H\in(0,1),\quad
 \beta=\{A'+B'\}\in[0,1),\quad m_0=\alpha+B'-\beta,\quad n_0=\beta+C.
\]
The last two are integers because \(A'+B'+C\) is the integer input triangular value in this phase. For \(q=Q^k\), the original triangular value after the shift is exactly
\[
  Hq^2+[\alpha(q-1)+m_0]q+[\beta(q-1)+n_0].
\]
Put \(u=\alpha(Q-1), v=\beta(Q-1)\), written as length-\(L\) decimal strings. Choose \(T\ge1\) such that both bracketed quantities at \(q=Q^T\) lie in \([0,Q^T)\); write them as zero-padded strings \(M_T,N_T\) of width \(LT\). This is possible because \(0<\alpha<1\) and \(0\le\beta<1\). When \(\beta=0\), \(n_0=C\) is an integer and \(C\ge-1/8\), hence \(C\ge0\). At \(k=T+j\) the exact decimal word is
\[
    \operatorname{digits}(H)\ u^j\ M_T\ v^j\ N_T.
\]
Both repeated words include all their zeroes. For \(j\ge1\), the interfaces are fixed and each additional copy contributes its cyclic differences at a fixed length. The concatenation formula gives an exact quadratic polynomial in \(Z=Q^{j-1}\) for the unsigned output. Evaluate it at \(j=1,2,3\) to interpolate all coefficients; a fourth evaluation and independently computed \(\Gamma(A)\) check the result. This procedure does not infer the degree from a finite fit.

For the positive quadratic \(F(Z)\), a rational square identity \(1+8F(Z)=(c_1Z+c_0)^2\) gives an infinite family: its values are integer squares of odd integers and the input index is unbounded. Testing \(c_1=\sqrt{8F_2}>0\), \(c_0=4F_1/c_1\), and \(c_0^2=1+8F_0\) is exact. Conversely, infinitely many successes force this identity by the [square-at-powers lemma](../pell/sparse-exponents.md); the constant \(1+8F(0)\) is nonzero since the concatenation polynomial has coefficients integral at two (the only possible geometric denominators are \(Q-1\)). The program explicitly distinguishes a true identity from a nonsquare real endpoint. No new cyclic survivor in these runs reached the middle/terminal stage. [Full endpoint and family generator](affine_identity.py)
