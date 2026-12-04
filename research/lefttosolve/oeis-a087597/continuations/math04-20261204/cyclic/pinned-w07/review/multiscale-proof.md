# A finite identity test for polynomial triangular-index families

This is a restricted result for OEIS A087597. Let \(D\) denote the decimal adjacent-difference map. Suppose \(P\in\mathbb Z[X]\) is nonconstant with positive leading coefficient and \(P(1)\equiv0\pmod3\). Put \(z=10^k\) and \(n=P(z)/3\). There is an explicitly computable \(Q\in\mathbb Q[X]\) such that

\[
D(n(n+1)/2)=Q(z)
\]

for every sufficiently large \(k\). All coefficients of \(Q\) are nonnegative, their denominators divide 100, and \(Q(0)\) is an integer. There is a full infinite arithmetic progression of exponents \(k\) on which the outputs are triangular **if and only if** \(1+8Q(X)\) is a square in \(\mathbb Q[X]\). In that case every sufficiently large exponent works. This does not characterize infinite sets of exponents with arbitrary gaps.

## Stable decimal blocks

Write \(F=P(P+3)=\sum_{i=0}^s f_i X^i\), so the triangular input is \(F(z)/18\). Let \(L\) be the number of decimal digits of \(18+\sum_i |f_i|\) and choose \(k\ge L+4\). For \(0\le i\le s\) set

\[
H_i=\sum_{\ell\ge i}f_\ell z^{\ell-i},\qquad
R_i=\sum_{\ell<i}f_\ell z^{\ell-i}.
\]

Here \(|R_i|<1\), and its sign agrees with the highest nonzero lower coefficient, or is zero if none exists. This follows by isolating that coefficient and bounding the remaining terms by \(\sum|f_\ell|/z<1\) relative to it. Let \(\delta_i\) be 1 for a negative remainder and 0 otherwise. Put \(\gamma_i=\delta_i+((H_i-\delta_i)\bmod18)\), with least nonnegative remainders. These integers are independent of \(k\) because \(10^h\equiv10\pmod{18}\) for \(h\ge1\). Then

\[
\left\lfloor \frac{F(z)}{18z^i}\right\rfloor=\frac{H_i-\gamma_i}{18}.
\]

Using \(\gamma_{s+1}=0\), the \(i\)-th base-\(z\) block is consequently

\[
B_i=\frac{\gamma_{i+1} z+f_i-\gamma_i}{18},\qquad 0\le B_i<z .
\]

This formula accounts for negative coefficients and borrows. Write \(\eta=f_i-\gamma_i\) and \(\gamma=\gamma_{i+1}\). Since \(|\eta|<10^L\), the low \(L\) digits of \(B_i\) are fixed: the numerator modulo \(18\cdot10^L\) is independent of \(k\). The remaining \(h=k-L\) high digits represent \(\lfloor(\gamma10^h-\mathbf1_{\eta<0})/18\rfloor\). Every decimal \(\gamma/18\), \(0\le\gamma\le18\), is constant after its first fractional digit. At a terminating endpoint, use trailing nines when approaching from below, and trailing zeroes otherwise. For \(\gamma=0\) the block lower bound forces \(\eta\ge0\); for \(\gamma=18\) its upper bound forces \(\eta<0\). Thus every fixed-width block has one fixed high digit, \(k-L-1\) repeats of another fixed digit, and a fixed low suffix of \(L\) digits.

The only nonzero adjacent differences in the block starting at decimal position \(ik\) occur at offsets \(0,\ldots,L-1\), \(k-2\), or \(k-1\). At the top of the whole number discard the edge to an artificial leading zero. The location of the highest nonzero digit is always at the same fixed location in its suffix, its high digit or its highest repeated digit. Hence removing this edge is stable as \(k\) changes. The terms at low offsets have weights \(10^t z^i\); the other two have weights \(z^{i+1}/100\) and \(z^{i+1}/10\). Adding the resulting nonnegative digit differences constructs \(Q\) with the claimed properties. The program `eventual_polynomial.py` extracts these coefficients from their stable positions at \(k=L+4\).

## Why a polynomial square is necessary

Write \(f=1+8Q\). Its constant term is positive. Suppose \(f(10^k)\) is an integer square for every sufficiently large \(k\) on an arithmetic progression. Restrict to \(k=r+2hj\) on a subprogression, with \(h\ge1\), and write \(w=(10^h)^j\), \(c=10^r\). Let \(d=\deg f\). Expanding the positive square root at infinity gives

\[
\sqrt{f(cw^2)}=S(w)+O(w^{-1}),
\]

where \(S\) is a real polynomial involving only powers \(d,d-2,\ldots\) down to 0 or 1. The constant-polynomial case follows directly. Otherwise set \(E(y)_j=y_{j+1}\). The operator \(\prod_{\ell=d,d-2,\ldots\ge0}(E-(10^h)^\ell)\) annihilates \(S(w)\); applied to the integer square roots it gives an integer tending to zero. The integer sequence therefore eventually satisfies that recurrence exactly. Its characteristic roots are distinct rational integers. Solving a finite Vandermonde system on consecutive integer values yields rational coefficients for a polynomial \(T(w)\) which agrees with the square roots for all large \(j\). Infinitely many equalities give the identity \(f(cw^2)=T(w)^2\). Since \(f(0)>0\), \(T(0)\ne0\). The identity \(T(w)^2=T(-w)^2\) forces \(T\) to be even. Substitute \(w^2=X/c\) to get a rational polynomial square root of \(f(X)\).

Conversely, a rational polynomial square root gives an integer root at every sufficiently large \(z=10^k\), because a rational number whose square is an integer is integral. It is odd since \(f(z)\equiv1\pmod8\), which gives a triangular output. A quick additional filter follows from \(25f\in\mathbb Z[X]\): if \(f\) is a square then five times its rational polynomial square root has integer coefficients, by Gauss's lemma.

## Consequences and bounded experiment

No nonconstant integer polynomial triangular index \(n=P_0(10^k)\) works on an entire infinite arithmetic progression. Apply the preceding result to \(P=3P_0\). Its leading input coefficient \(a^2/2\) terminates in decimal, where \(a\) is the leading coefficient of \(P_0\). The one-sided leading digit-difference value \(V\) is positive and \(8V\) has odd valuation at 2 or 5, as proved in the endpoint review. The sign of the first nonzero lower-order perturbation is eventually constant; if it vanishes identically use the terminating expansion itself. It follows that \(Q\) has full degree \(2\deg P_0\) and its leading coefficient is \(V\). An odd valuation contradicts a rational polynomial square. This also covers rational coefficients with denominators supported on 2 and 5 when the index is integral along the progression: passing to \(k\mapsto k+r\) clears nonconstant denominators, and integrality forces the constant term to be integral. For general \(P/3\), the only normalized leading coefficients that survive the endpoint check are \(1/3,2/3,4/3\) times powers of ten.

For \(P=aX^4+bX^2+dX+e\) with \(a=1,2,4\) and \(b\ne0\), the first nonzero differences occur near the \(X^6\) position. The next input coefficient there is \(ab/9\), following the repeating significant digit \(R=(5a^2\bmod9)\) at the top. Choose \(t\) sufficiently large relative to \(|ab|\) and write \((R10^t+ab)/9=I+s/9\), \(0\le s<9\). The stable leading output value \(V\) is one tenth of the integer read from the adjacent differences of the word consisting of digit \(R\), then \(I\) padded to \(t\) places, then digit \(s\). If \(s=0\) also test \(I-1\) followed by 9 to cover approach from below. This follows by cutting the input at position \(6k+t\). The higher part has trailing digit \(R\) and fractional remainder \(R/9\) at that cut, and terms below order \(X^6\) vanish upon scaling. With \(b\ne0\) the changed word cannot remain entirely \(R\), since the corresponding infinite decimal would equal the unperturbed value and force \(ab=0\). Requiring \(8V\) to be a rational square filters \(b\).

Two immediate analytical restrictions apply also to other degrees. Write the two highest terms \(aX^v+bX^u\), \(v>u>0\), with \(a=1,2,4\). The same cutoff gives \(\deg Q=v+u\), so \(v+u\) must be even. Further, \(8V\) can be a rational square only if the integer \(10V\) is five times an integer square. Its units digit is the difference between the final digit of \(I\) and \(s\). Since \(9I+s=R10^t+ab\), this difference is divisible by 5 precisely when \(5\mid ab\), also in the representation with \(I-1\) and \(s=9\). Thus \(5\mid b\). These conditions assume the three listed values of \(a\); the factor 5 conclusion for \(b\) does not apply when the leading coefficient already contains a factor of 10.

The low digits stabilize 10-adically to \(e(e+3)/18\); their differences have an eventually zero tail since its reduced denominator divides 9. Compute this limit modulo \(10^t\) using the inverse of 9 and including at least two terminal equal digits above the nonconstant part. This gives \(Q(0)\), so \(1+8Q(0)\) must be an integer square. The search used these two necessary filters plus the integrality congruence \(a+b+d+e\equiv0\pmod3\).

For \(|b|,|e|\le3000\), \(0<|b|\), and \(0<|d|\le4000\), 13,247,994 quadruples passed these preliminary filters. No survivor had triangular output at \(k=19\), checked using GMP integer arithmetic. The stability threshold is below 19 throughout the box: \(\sum|f_i|\le(\sum|P_i|)^2+3\sum|P_i|\), with \(\sum|P_i|\le10004\). Therefore no member of that box gives triangular outputs on all exponents of an infinite arithmetic progression. The computation supplies no conclusion outside that parameter box or about sparse sets of exponents.

To reproduce, compile `multiscale_scan.cpp` with `g++ -O3 -std=c++17 -lgmpxx -lgmp` (put library flags after the source), generate the parameter file with `python3 multiscale_parameters.py 3000 multiscale-parameters.txt`, and invoke the compiled program with `multiscale-parameters.txt 4000 19`. To compute the exact eventual polynomial for one family, pass the coefficients in increasing order to `eventual_polynomial.py`. For instance `0 3 20 0 1` gives \(Q(X)=2X^6+17X^5/10+81X^4/4+6X^3+351X^2/20+11X/20\) for \(k\ge7\). That polynomial fails the square test.

## Shifted leading coefficients and formal proof requirements

If the leading coefficient of \(P\) is \(a10^r\), replacing \(k\) by \(k+h\) changes \(r\) by \(\deg(P)h\). More generally \(P(10^{h k+t})\) has degree \(h\deg(P)\) as a polynomial in \(10^k\) and increases the leading exponent by \(t\deg(P)\). A rational change of variables that removes \(10^r\) at fixed degree \(v\) would send the coefficient at exponent \(j\) to a rational multiple of \(10^{-rj/v}\); this stays rational exactly when \(v\mid rj\) for each supported \(j\). If the positive support has gcd \(g>1\), one can first write \(P(X)=S(X^g)\) and use the arithmetic progression of exponents \(gk\), reducing the effective degree to \(v/g\). A nonzero linear term forces \(g=1\). Even a backwards integral shift can introduce powers of ten in the denominators of lower coefficients, so bounded integer search windows do not transfer without explicit coefficient checks. Decimal reversal does not preserve triangularity (15 reverses to 51), and the reciprocal polynomial of \(P+3\) is \(P^*+3X^v\). Neither gives a general identification of the shifted classes. The box above covers \(r=0\) only.

A positive square candidate would give the full infinitude assertion because \(P(10^k)/3\) is unbounded. For a canonical Lean submission, specialize the stable digit words to that candidate. Index the word by \(h=k-K\) and keep a fixed copy of the repeated digit at each end of a run, so the same boundary formula works at \(h=0\). Use the registered statement import and the credited `readEdges`, `read_append`, `read_digits`, `read_differences` and `decimal_digits` lemmas from H1, plus the single-digit repetition identity \(9\sum_{j<h}10^j=10^h-1\). Prove the input word's integer value and its digit differences by those concatenation identities, the two exact triangular formulas by polynomial arithmetic, and growth by positivity of the leading input term. The square root has the form \(S/5\) with \(S\in\mathbb Z[X]\) by Gauss's lemma. Since \(S(0)/5\) is an odd integer, \(S(10^k)/5\) is integral for \(k\ge1\); the discriminant identity gives oddness. Its sign is eventually positive after choosing the root with positive leading term. This route uses concrete word identities and does not require extending the two-block H2 criterion to a quartic. A successful official root Lean run and separate source-fidelity review would still be needed.
