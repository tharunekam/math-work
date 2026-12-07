# A restricted obstruction for the interpolation criterion in OEIS A087597

Let \(D\) send a decimal integer to the integer obtained by concatenating the absolute differences of its adjacent digits. For a one-digit input the value is zero.

The reduction in [PR 172849](https://github.com/lefttosolve2/open-math-agents/pull/172849) requires a finite block witness for simultaneous triangularity. Number decimal positions from zero at the units digit. Write \(h\) for the upper insertion position, \(H\) for the integer head above that position, and \(V\) for the upper block of width \(w\). With \(q=10^w\), the leading input and output coefficients in the polynomial parameter \(q^k\) are proportional to

\[
x=H+\frac{V}{q-1},\qquad y=D(H)+\frac{V'}{q-1}.
\]

Here \(V'\) is the length-\(w\) word of differences on the upper block, including the edge from the last digit of \(H\) to the first digit of \(V\) (both words are written in normal decimal order). The reduction requires the units digits of \(H\) and \(V\) to be the same. Its two strictly increasing affine index formulas require \(2\cdot10^h x\) and \(2\cdot10^h y\) to be nonzero squares in the rationals.

## Upper blocks with a single repeated digit

If every digit of \(V\) is \(a\), then \(x=H+a/9\) and \(V'=0\). Thus \(y=D(H)\). If all digits of \(H\) are \(a\), then \(y=0\), which violates strict increase of the output index. In the other case, let \(k\ge1\) be the number of trailing digits equal to \(a\) in \(H\). With \(b\) the final digit of \(B=\lfloor H/10^k\rfloor\), we have \(b\ne a\) and

\[
x=10^k(9B+a)/9,\qquad
y=10^{k-1}\bigl(10D(B)+|b-a|\bigr).
\]

There is a prime \(p\in\{2,5\}\) that does not divide \(b-a\), because \(b-a\) is nonzero with absolute value at most nine. Modulo \(p\), the two factors \(9B+a\) and \(10D(B)+|b-a|\) are nonzero. Hence \(v_p(x/y)=1\). This contradicts the necessary rational-square condition on \(x/y\). This excludes the entire constant-upper-block class, including repeated multi-digit blocks consisting of the same digit. Arbitrary periodic blocks and the original infinitude conjecture remain unresolved.

## Exact enumeration

For an input seed \(m=T_i\), lower insertion position \(l<h\), and normalized input slope \(\alpha=\Delta i/(q-1)\), the required fractions of the two inserted blocks are

\[
\frac{V}{q-1}=\frac{\alpha^2}{2\cdot10^h}-\left\lfloor\frac{m}{10^h}\right\rfloor,
\qquad
\frac{U}{q-1}=\frac{m\bmod 10^l-(i-\alpha)(i+1-\alpha)/2}{10^l}.
\]

The upper formula and the shared units digit imply \(\alpha^2/(2\cdot10^h)\equiv0\pmod{10}\) in rationals with denominator coprime to ten. This gives a divisibility constraint on the numerator of \(\alpha\). Both block fractions must lie in \([0,1]\), with denominators coprime to ten and admissible boundary digits. The script `rational-patterns.py` then brackets the two transformed repeating fractions using the first 24 digits, with integer endpoint arithmetic. In particular it tests an arbitrary period length for each rational slope in the finite search.

The seed enumeration exhausts triangular indices \(0\le i<2{,}100{,}000{,}000\). Entries from A087597, A087598, A087599 and A087600 add larger seeds. The union contains 124 triangular inputs with triangular output. For reduced slope denominator at most 1600, the search found 3,485,095 candidate upper slopes and 967,763 valid input placements. No placement passed the paired output-coefficient interval check.

For general heads the reduced denominator of the cyclic output fraction \(V'/(q-1)\) must be a square. Indeed, adding the integer \(D(H)\) preserves that denominator, and it is coprime to \(2\cdot10^h\). A separate computation used each parity of \(h\), reduced slope denominators \(t\le120\), and periods \(\operatorname{ord}_{t^2}(10)\le500\). Of 35,650 residue cases, only the eight cases with \(t=1\) or \(t=3\) passed the square-denominator filter. All have constant repeated digits and are covered by the argument above.

For the complete range \(t\le45\), the order bound \(\operatorname{ord}_{t^2}(10)\le2025\) is automatic. These 9,420 residue cases give the same eight survivors. This also excludes **every equal-width block witness with width 1 through 32**, independently of the seed. To see this, write \(\alpha=S/t\) in lowest terms. Since \(q=10^w\) and \(\alpha=\Delta i/(q-1)\), \(t\) is coprime to 10. Taking denominators in \(H+V/(q-1)=\alpha^2/(2\cdot10^h)\) gives \(t^2\mid q-1\). For \(w\le32\), the largest integer whose square divides \(10^w-1\) is 3, except at widths 9, 18 and 27, where it is 9, and width 22, where it is 33. The enumeration includes every eligible fractional numerator because, for the two parities of \(h\), the leading fraction is congruent modulo 1 to \(20c^2/t^2\) or \(50c^2/t^2\) for some \(c\) coprime to \(t\). This normalization follows by writing \(S\) as a multiple of \(2^{\lceil(h+2)/2\rceil}5^{\lceil(h+1)/2\rceil}\).

## Reproduction

```sh
g++ -O3 -march=native triangular-seeds.cpp -o triangular-seeds
./triangular-seeds 0 150000000 > small-seeds.txt
./triangular-seeds 150000000 2100000000 > extra-seeds.txt
python rational-patterns.py small-seeds.txt extra-seeds.txt seeds.txt --tmax 1600
python period-denominator.py --tmax 120 --max-width 500
python period-denominator.py --tmax 45 --max-width 2025
python -c 'from sympy import factorint; from math import prod; print([(w, prod(p**(e//2) for p,e in factorint(10**w-1).items())) for w in range(1,33)])'
```
