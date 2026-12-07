# A negative polynomial coefficient obstructs triangular preimages

Let \(Q\in\mathbb Z[X]\) have positive leading coefficient, degree \(d\ge1\), and at least one negative coefficient. Only finitely many triangular integers \(m\) satisfy \(D(m)=Q(10^k)\) for some \(k\ge0\), where \(D\) reads the absolute differences between adjacent decimal digits. This includes arbitrarily high degrees. It does not require \(Q(10^k)\) itself to be triangular. The finiteness bound is ineffective.

In particular, if \(P\in\mathbb Z[X]\) has positive degree and \(T_{P(10X)}\) has a negative coefficient, only finitely many triangular inputs have output \(T_{P(10^k)}\). Substitution of \(10X\) makes every coefficient of this triangular-output polynomial integral. The original A087597 question allows every triangular output and remains open. [Original sequence](https://oeis.org/A087597) · [Affine-output theorem](AFFINE_OUTPUT.md)

## Stable decimal representation

Write \(Q(X)=\sum_{i=0}^d q_iX^i\) and put \(X=10^K\) with \(K=k-1\). Thus the target is \(Q(10X)\). Process coefficients upward with \(\beta_{-1}=0\):
\[
 r_i=10^iq_i-\beta_{i-1},\qquad
 \beta_i=\mathbf1_{r_i<0}\quad(0\le i<d),\qquad
 r_d=10^dq_d-\beta_{d-1}>0.
\]
Take \(K\) larger than the decimal lengths of all \(|r_i|\), counting zero as one digit. The base-\(X\) digit in position \(i<d\) is \(r_i+\beta_iX\). Put \(L_i=\ell(|r_i|)\). Its \(K\)-digit decimal representation consists of one long gap followed by a fixed word of length \(L_i\).

* If \(r_i\ge0\), the gap contains \(K-L_i\) zeros and the word is \(\operatorname{str}(r_i)\).
* If \(r_i<0\), the gap contains \(K-L_i\) nines and the word is \(10^{L_i}+r_i\), padded on the left to width \(L_i\).

The high word is \(\operatorname{str}(r_d)\). These identities follow by carrying \(-1\) into the next coefficient whenever \(r_i<0\). A negative coefficient guarantees at least one nine-gap, and a borrow can propagate through several zero coefficients.

## Inverse paths and the 11-adic valuation

Start the input with a digit \(c\in\{1,\ldots,9\}\) repeated \(h\ge1\) times. The discarded leading differences are exactly \(h-1\) zeros. Walk through each digit of the prescribed output by choosing the next input digit at that absolute distance. The high word emits an integer \(H\) of prescribed width \(u=\ell(r_d)\). Let \(F_i\) be the emitted integer on the fixed word of block \(i\), with its width preserved. Fix \(K\bmod2\). Then finitely many choices of the high and fixed-word paths describe all possible inputs, since inverse walks on the long gaps are forced by the starting digit.

For the gap in block \(i\), let its starting and ending digits be \(p,p'\). In a zero-gap, \(p=p'\) and put \(\gamma_i=\gamma'_i=p/9\). A nine-gap can only start at 0 or 9 and alternates the two digits, so put
\[
 \gamma_i=\theta_p,\quad\gamma'_i=\theta_{p'},\qquad
 \theta_0=10/11,\quad \theta_9=1/11 .
\]
In both cases the emitted word of the gap has integer value \(\gamma_i10^{K-L_i}-\gamma'_i\). Consequently the \(K\)-digit emitted block contributes \((\gamma_iX+F_i-\gamma'_i10^{L_i})X^i\) to \(m\). Hence
\[
 9(8m+1)=A10^hX^d+B(X),\quad A=8c10^u ,
\]
\[
 B(X)=9+(72H-A)X^d+
 72\sum_{i=0}^{d-1}(\gamma_iX+F_i-\gamma'_i10^{L_i})X^i .
\]
In the 2-adic integers \(B(0)\equiv1\pmod8\), as the tail denominators 9 and 11 are odd. In particular \(B(0)\ne0\).

Let \(i\) be the highest position containing a nine-gap. All coefficients of \(B\) have 11-adic valuation at least \(-1\). At degree \(i+1\), the summand \(72\gamma_i\) has valuation exactly \(-1\). The remaining contribution comes either from the high word or from the next higher gap. In the latter case that gap is a zero-gap and its denominator divides 9. Thus the total coefficient of \(X^{i+1}\) has valuation exactly \(-1\).

If infinitely many \(K\) succeeded, select one phase and one path with infinitely many successes. The square-coset result for \(A10^hX^d+B(X)\) supplies \(j\in[d,2d]\), \(s\in\mathbb Z\) and \(R(X)\in\mathbb Q[X]\) with
\[
 R(X)^2=A10^sX^j+B(X).
\]
Its hypotheses were checked here: \(A>0\), \(\deg B\le d\), \(B(0)\ne0\), fixed rational coefficients on the selected path, and the square root \(3\sqrt{8m+1}\) is integral. The case of a fixed \(K\) has only finitely many triangular preimages by the same fixed-output argument. [Square-coset and fixed-output proofs](AFFINE_OUTPUT.md#the-square-condition-along-decimal-powers) · [Ridout](https://doi.org/10.1112/S0025579300001182) · [Corvaja–Zannier, Theorem 1](https://www.numdam.org/item/10.1016/j.ansens.2004.09.003.pdf)

The added coefficient \(A10^s\) is integral at 11 even if \(s<0\), so the minimum coefficient valuation on the right is exactly \(-1\). That minimum on a nonzero polynomial square is even. Indeed, if \(e\) is the minimum valuation among the coefficients of \(R\), then \(11^{-e}R\) is integral and nonzero modulo 11. Its square is also nonzero modulo 11 because \(\mathbb F_{11}[X]\) is an integral domain. The minimum on \(R^2\) is therefore \(2e\), a contradiction.

## Replay

The standalone script checks direct decimal expansion against normalized blocks and independently enumerates the complete inverse paths. It checks the coefficient obstruction and evaluates both the ordinary digit transform and the square-radicand identity on the reconstructed inputs. Its 95 polynomials include every monic degree-one through degree-four polynomial with lower coefficients in \(\{-1,0,1\}\) containing a negative coefficient, together with five further cases. Both gap parities were evaluated for each polynomial. Of the 206 inverse paths, 86 included a nine-gap directly after the high word, 82 a nine-gap in the lowest block, and four a complemented fixed word beginning with zero. All 618 radicand checks passed for initial lengths \(h=1,2,4\). These are finite source checks. The proof above supplies the universal finiteness statement. W870 independently reviewed the valuation argument and the edge cases. W125's earlier polynomial-input and sparse-exponent work is recorded in the affine-output note. [Standalone replay](borrowed-output-blocks.mjs)
