# Rational polynomial outputs with forced alternating decimal differences

Let \(N\in\mathbb Z[X]\) have positive degree and positive leading coefficient. Suppose \(9\mid N(1)\), so \(N(10^k)/9\) is integral at every exponent \(k\). The finite coefficient test below determines the long repeated decimal digits of this output. **If they all lie in \(\{0,5,6,7,8,9\}\), and at least one is nonzero, only finitely many triangular integers \(m\) have \(D(m)=N(10^k)/9\).** The conclusion concerns all triangular inputs without a polynomial formula for their indices. Here \(D\) takes adjacent absolute decimal differences.

In particular let \(P(X)\equiv aX^e+b\bmod9\) coefficientwise, where \(P\in\mathbb Z[X]\) has degree \(e\ge1\) and positive leading coefficient. If \((a,b)\bmod9\) is one of **\((1,5),(4,5),(5,1),(8,1)\)**, the nonterminating-coefficient polynomial \(P/3\) takes integer values at every \(10^k\), and there are only finitely many triangular inputs with \(D(m)=T_{P(10^k)/3}\). All intermediate coefficients of \(P\) may be arbitrary multiples of nine. Earlier rational-affine work studied prescribed input indices. This result prescribes output indices and leaves the triangular input unrestricted. [Historical affine-input analysis](https://github.com/tharunekam/math-work/commit/10b5fb0629fe4a7636c2babd38e7615c173e2239) · [Prior integer-output square-coset argument](AFFINE_OUTPUT.md)

## Computing the gap digits

Discard the first two exponents, which contribute finitely many triangular inputs by the fixed-output theorem. Put \(X=10^K,\ k=K+2,\ N(100X)=\sum_{i=0}^d n_i X^i\). Start with \(\rho_{d+1}=0\). For \(i=d,d-1,\ldots,0\) define \(\rho_i\) as the least nonnegative residue of \(n_i+\rho_{i+1}\) modulo nine and put \(v_i=(n_i+\rho_{i+1}-\rho_i)/9\). Since \(100\equiv1\bmod9\), one has \(\rho_0=0\). The formal identity
\[
 \frac{N(100X)}9
   =v_dX^d+\sum_{i=0}^{d-1}
      \left(\rho_{i+1}\frac{X-1}9+v_i\right)X^i
\]
follows by telescoping.

Normalize integer carries from bottom to top. Set \(\lambda_{-1}=0\). At position \(i<d\), let \(w_i=v_i-\lambda_{i-1}\). If \(\rho_{i+1}=0,\ w_i<0\), put \(\lambda_i=1,\ \delta_i=9,\ t_i=w_i+1\). Otherwise put \(\lambda_i=0,\ \delta_i=\rho_{i+1},\ t_i=w_i\). In either case the normalized block is \(\delta_i(X-1)/9+t_i\). The high block is \(H_*=v_d-\lambda_{d-1}>0\), since the top coefficient was multiplied by at least 100. These \(\delta_i\) are the promised gap digits.

Choose a fixed \(L_i\ge1\) such that \(f_i=\delta_i(10^{L_i}-1)/9+t_i\) lies in \([0,10^{L_i})\). This is possible for \(1\le\delta_i\le8\) by taking \(L_i\) large. At \(\delta_i=0\) one has \(t_i\ge0\), and at \(\delta_i=9\) one has \(t_i\le0\), giving the same conclusion in those cases. For \(K>\max_i L_i\), the output consists of the usual high word of \(H_*\), then blocks in decreasing \(i\), each comprising \(K-L_i\) copies of \(\delta_i\) followed by the \(L_i\)-digit representation of \(f_i\), padded on the left. In particular signed lower coefficients and a borrow into the high block are allowed.

## Inverse decimal words and the prime eleven

Fix \(K\bmod2\). An inverse walk starts with a nonzero digit \(c\) repeated \(h\ge1\) times. At gap digit zero, the input digit \(p\) repeats. For \(\delta\ge5\), at most one of \(p+\delta,p-\delta\) is in \(\{0,\ldots,9\}\). If neither is valid, this path is impossible. Otherwise write \(q\) for the unique neighbor. The gap forces the alternating input digits \(q,p,q,p,\ldots\); after \(g=K-L_i\) steps its last digit \(p'\) is fixed by the parity. Consequently the walks through the high and fixed words give only finitely many path choices. These choices cover every actual input, including leading differences that vanish during the initial run.

For zero gaps write \(\theta_p=p/9\). For an alternating pair write \(\theta_p=(10q+p)/99,\ \theta_q=(10p+q)/99\). The word emitted through \(g\) gap digits has integer value \(\theta_p10^g-\theta_{p'}\). This follows by concatenating periods of length two and by the identity \(10\theta_p-\theta_q=q\) for one extra step. For a fixed path let \(u\) be the high word's length, \(H\) the integer emitted through it at that width, and \(F_i\) the integer emitted through the fixed word of width \(L_i\). Writing \(p_i,p'_i\) for the input digits at either end of each gap gives
\[
\begin{split}
 9(8m+1)&=A10^hX^d+B(X),\qquad A=8c10^u,\\
 B(X)&=9+(72H-A)X^d+
 72\sum_{i=0}^{d-1}
   (\theta_{p_i}X+F_i-\theta_{p'_i}10^{L_i})X^i.
\end{split}
\]
All denominators divide 99. In the 2-adic integers \(B(0)\equiv1\bmod8\), so \(B(0)\ne0\).

In an alternating gap, \(10q+p\equiv p-q\not\equiv0\bmod11\), since \(5\le|p-q|\le9\). Let \(i\) be the highest position with a nonzero gap digit. The contribution \(72\theta_{p_i}\) at degree \(i+1\) has 11-adic valuation \(-1\). Other contributions at that degree are integral at eleven: they come from the higher zero gap and its fixed word, or from the high word itself when \(i=d-1\). All coefficients have valuation at least \(-1\).

If infinitely many triangular inputs existed, there would be infinitely many distinct \(K\), by finiteness for fixed outputs. Select one parity and path with infinitely many successes. The square-coset lemma supplies integers \(d\le j\le2d,\ s\in\mathbb Z\) and a rational polynomial \(R\) with \(R^2=A10^sX^j+B\). The lemma allows a fixed parity; its other hypotheses are \(A>0,\ \deg B\le d,\ B(0)\ne0\) and an integer square on the chosen points. Here triangularity gives the integer square \(9(8m+1)\). Since \(A10^s\) is integral at eleven even when \(s<0\), the minimum 11-adic coefficient valuation of the right-hand side is \(-1\). For any nonzero rational polynomial square this minimum is twice the corresponding minimum for its root, by reduction modulo eleven after scaling. This contradiction proves finiteness. [Square-coset and fixed-output proofs](AFFINE_OUTPUT.md#the-square-condition-along-decimal-powers) · [Earlier borrowed-nine case](BORROWED_POLYNOMIAL_OUTPUT.md)

## Polynomial output indices of denominator three

After first substituting \(10X\) the numerator \(N(X)=P(10X)(P(10X)+3)/2\) has integer coefficients and \(N(1)\equiv0\bmod9\), because \(3\mid P(10)\). Then \(T_{P(10X)/3}=N(X)/9\). Both scalings by 10 and 100 preserve every coefficient residue modulo nine. In the top \(e\) gaps the cumulative remainders are \(a^2/2\bmod9\). In the bottom \(e\) gaps they are \(-b(b+3)/2\bmod9\), by the total remainder zero. Division by two here uses its modular inverse. For the four displayed pairs the top remainders are \(5,8,8,5\) respectively and all bottom remainders are 7. In particular none is zero, so the signs and magnitudes of intermediate coefficients cannot introduce a carry changing a gap digit. The coefficients with \(a\) a unit at three ensure that the output-index polynomial \(P/3\) is genuinely nonintegral as a polynomial; \(10^k\equiv1\bmod3\) and \(a+b\equiv0\bmod3\) ensure every specialized index is integral.

For an explicit example take \(P(X)=X+5\) and \(K=k-2\ge3\). The output is the word
\[
 \underbrace{55\cdots5}_{K}\;627\;
 \underbrace{77\cdots7}_{K-2}\;80 .
\]
Indeed the two low base-\(10^K\) blocks after the high word 555 are \(5(X-1)/9+72\) and \(7(X-1)/9+3\), with respective suffixes 627 and 80. It has three ordinary inverse paths with initial run one at even \(K\), and four at odd \(K\). This follows by trying each initial digit \(1,\ldots,9\) and branching through the fixed digits. The alternating gaps add no further choices, and adding two repeated digits of either 5 or 7 preserves each viable path and its final digit. Thus ordinary decimal preimages exist at every sufficiently large exponent. Only finitely many are triangular.

The executable checks the predicted blocks against direct division on 105 signed test polynomials, covering all six allowed gap digits and 26 impossible parity profiles. It independently counts every ordinary inverse walk on the literal output, checks the pole on all 794 reconstructed paths, and checks 2,382 complete radicand and decimal identities at three initial run lengths. The explicit affine example is also checked across ten consecutive exponents. W870 independently checked the forced-edge and residue arguments, the highest-gap coefficient, the 2-adic constant and the four polynomial-index classes. This is an ordinary proof. [Standalone arithmetic replay](denominator-nine-output.mjs)
