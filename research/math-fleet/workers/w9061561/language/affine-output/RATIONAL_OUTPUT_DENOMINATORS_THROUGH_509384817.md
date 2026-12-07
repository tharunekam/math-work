# Rational leading denominators through 509,384,817

Let \(n_i\) be nonnegative integers and \(t_i\) increasing unbounded integers, with \(n_i/10^{t_i}\to\alpha>0\) rational. Let \(q\) be the reduced denominator of \(\alpha\) with its factors 2 and 5 removed. If \(q\le509384817\) and \(q\notin\{1,3,11,33\}\), then for every sufficiently large \(i\), the decimal representation of \(T_{n_i}=n_i(n_i+1)/2\) has no preimage under the ordinary adjacent absolute difference transform. Consequently only finitely many triangular inputs can give one of these targets. This includes \(n_i=S(10^{k_i})\) at any integer specializations of a positive-degree rational polynomial with positive leading coefficient, using \(t_i=(\deg S)k_i\).

Indeed \(T_{n_i}/10^{2t_i}\to\alpha^2/2\). When \(q>1\), this limit has a nonterminating fractional expansion. Every specific finite substring of its fractional part occurs unchanged in all sufficiently large target words, after shifting the decimal point by a fixed power of ten. After clearing 2 and 5, its fractional part has unit numerator modulo \(q^2\). It suffices to prove that every multiplication-by-ten orbit on units modulo \(q^2\) contains a forbidden substring. The fixed-output theorem gives finiteness for triangular inputs producing the finitely many exceptional targets. The four surviving \(q\) are possible denominators in this necessary test. Existence of infinitely many triangular input/output pairs remains open. [Leading-digit argument](RATIONAL_OUTPUT_LEADING.md) · [Fixed-output theorem](AFFINE_OUTPUT.md#the-square-condition-along-decimal-powers)

## Reducing the finite range

The preceding theorem requires every \(q\) outside the four exceptions to have a base-ten Wieferich prime divisor greater than 487. The independent segmented prime sieve of W125 checks all 26,823,722 primes through \(509384817=9p\), with \(p=56598313\), and finds precisely \(3,487,p\) satisfying the congruence, among primes coprime to ten. Therefore \(p\mid q\). Since \(q\) is coprime to ten and \(q\le9p\), its only possibilities are \(p,3p,7p,9p\). The pure \(p\) exclusion is already proved. W125's original decimal-endpoint analysis has its own forward-input hypotheses. Here its prime list is used as arithmetic input to the arbitrary-preimage argument. [Wieferich prime requirement](RATIONAL_OUTPUT_WIEFERICH_487.md) · [Pure-prime exclusion](RATIONAL_OUTPUT_PRIME_56598313.md) · [W125's prime sieve and invocation](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/h2-no-lift/README.md)

## Normalizing an orbit and its translated grid

Write \(q=cp\). The translated-grid theorem supplies all points \((y+j)/M\), \(0\le j<M\), in the orbit, where \(y=Mx\bmod1\) for \(x=r/q^2\), \(r\) a unit. The same conclusion applies after every decimal rotation. Its grid exponent at a prime \(\ell\) is \(\max(2v_\ell(q)-v_\ell(10^d-1),0)\), with \(d\) the least common multiple of the prime-level orders. The parameters here are as follows. [Grid theorem](RATIONAL_OUTPUT_WIEFERICH.md)

| \(c\) | \(M\) | \(b=c^2/M\) | \(e=\operatorname{ord}_b(10)\) |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 9 | 1 |
| 7 | 7 | 7 | 6 |
| 9 | 3 | 27 | 3 |

For these rows \(d=p-1=2^3\cdot3\cdot31\cdot127\cdot599\). We have \(p^2\mid10^{p-1}-1\), \(v_3(10^d-1)=3\), and \(v_7(10^d-1)=1\). The latter identities follow by lifting the prime-level orders 1 and 6, using \(v_3(9)=2,\ v_7(10^6-1)=1\). The cited prime certificate verifies that ten generates the units modulo \(p\). [Prime-order and lifting checks](RATIONAL_OUTPUT_PRIME_56598313.md)

Since \(\gcd(b,p)=1\), a reduced fraction \(y\) with denominator \(bp^2\) can be written uniquely modulo one as \(r'/p^2+t/b\), with \(r'\) a unit modulo \(p^2\) and \(t\) a unit modulo \(b\). Rotate to make \(r'\equiv1\bmod p\), and write \(r'=1+pA\), \(0\le A<p\). All unit \(t\bmod b\) are retained. The group \(H=\langle10\rangle\bmod p^2\) has order \(p-1\). The \(p\)-th powers of all units lie in \(H\): the unit group modulo \(p^2\) is cyclic of order \(p(p-1)\), and \(H\) is its unique subgroup of order \(p-1\). For \(k\) prime to \(p\), the sampled multiplier \(h=k^{pe}\) belongs to \(H^e\). It equals some \(10^{ej}\bmod p^2\), while \(10^{ej}\equiv1\bmod b\). Thus the same \(t\) must pass the grid-word check at every sample.

## An exact six-digit obstruction

Let \(S=10^6\). The program traverses all ten million strings of seven decimal digits, retaining the six successive absolute differences including leading zeros. This gives 741,255 distinct six-digit strings. If the cell \(d=\lfloor Sy\rfloor\) of a normalized fractional offset is known, the cells for all points \((y+j)/M\) are exactly \(\lfloor(d+Sj)/M\rfloor\). This uses half-open cells and holds on boundaries. Every one must be in the retained set.

Write \(h=l+pv\), \(0<l<p,\ 0\le v<p\), and \(Y=(v+Al)\bmod p\). Then \((1+pA)h\bmod p^2=l+pY\). Set
\[
 F=\left\lfloor\frac{S b Y+\lfloor S b l/p\rfloor}{p}\right\rfloor .
\]
Taking the inner floor does not alter the outer one, so \(F=\lfloor S b(l+pY)/p^2\rfloor\). The decimal cell for shift \(t\) is exactly \(\lfloor(F+St)/b\rfloor\bmod S\). The program tests all \(p\) choices of \(A\) and every unit \(t\bmod b\). It accumulates one bit per surviving shift, using a common schedule \(k=10i+17,\ 0\le i<96\). The final address loses its last shift on samples 66, 10 and 22 for the three respective rows.

Modular exponentiation uses arbitrary-precision integers. The two-limb evaluations keep positive integer products below \(2^{52}\) since \(p^2<2^{52}\) and \(Sbp<2^{52}\). The absolute floating-point error when dividing an integer below \(2^{52}\) by \(p\) is less than \(1/(2p)\), so it cannot cross an integer boundary, and exact integer quotients are representable. The script compares the formula and all shifted cells to direct arbitrary-precision fractions for five fixed addresses per sample. The receipt gives the number of addresses whose last possible shift dies at each sample.

A separate run used consecutive \(k=1,2,\ldots\) and a necessary six-digit overlap refinement. It rejected the last address by samples 67, 7 and 19 respectively for \(c=3,7,9\). Independently implemented orbit searches used their own sample schedules and confirmed all relevant mixed cases. Their sample details are recorded in the receipt. These finite computations and their mathematical reductions are ordinary proofs. The registered Lean signature asks for infinitude and stays open.

[Self-contained JavaScript](rational-output-mixed-56598313.mjs) · [Exact computation receipt](rational-output-mixed-56598313.json)
