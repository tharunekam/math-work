# Deciding infinitude for each prescribed polynomial output

Let \(Q\in\mathbb Z[X]\) be fixed. Write \(D(m)\) for the integer whose decimal digits are the absolute differences of consecutive decimal digits of \(m\), with initial zeros discarded; set \(D(m)=0\) on one-digit inputs. There is a terminating procedure which decides whether infinitely many distinct triangular integers \(m\) satisfy \(D(m)=Q(10^K)\) for some integer \(K\ge0\). In the infinite case at least one explicitly constructible triangular input works at **every sufficiently large exponent**. All but finitely many input–exponent pairs for a nonconstant \(Q\) lie on a finite computable list of such families. The method supplies no effective cutoff for the finite exceptional set. [Decision program](polynomial-decision.js)

The same decision applies to a fixed integer polynomial output index \(S\) with the requirement \(D(m)=T_{S(10^k)}\), \(S(10^k)\ge0\). For a positive-degree \(S\) with positive leading coefficient use \(Q(X)=S(10X)(S(10X)+1)/2\); its constant coefficient is integral, and every positive-degree coefficient before division is even. Here \(k=K+1\). Eventually \(S(10^{K+1})>0\). A constant index or one eventually negative gives only finitely many input values, by the fixed-output theorem. The algorithm decides one supplied target at a time. A087597 allows all triangular outputs simultaneously, and its infinitude question remains open. [Fixed-output theorem and square-coset lemma](AFFINE_OUTPUT.md#the-square-condition-along-decimal-powers)

## Exact decimal paths

A constant output has finitely many triangular preimages, including output zero. A polynomial with negative leading coefficient is eventually negative. For positive leading coefficient, the presence of any negative coefficient gives finiteness by the 11-adic borrowed-block theorem. We can now write \(Q=\sum_{i=0}^d q_i X^i\), with \(d\ge1,\ q_d>0,\ q_i\ge0\). [Borrowed-block theorem](BORROWED_POLYNOMIAL_OUTPUT.md)

Write \(w_i\) for the usual decimal word of \(q_i\), using the one-letter word 0 at zero, and \(L_i=|w_i|\). For \(K>\max_{i<d}L_i,\ X=10^K\), the output word starts with \(w_d\). For each \(i=d-1,\ldots,0\) it then appends \(K-L_i\) zeros and \(w_i\). Such a lower word keeps its width even when an emitted input word begins with zeros.

Choose an initial input digit \(c\in\{1,\ldots,9\}\). Its initial run consists of \(h\ge1\) copies of \(c\) before the first nonzero output difference. Starting at \(c\), walk through \(w_d\), appending the next input digit \(z'\in\{0,\ldots,9\}\) whenever \(|z-z'|\) equals the prescribed difference. At each lower block let \(p_i\) be the digit reached so far. The long zero gap forces \(K-L_i\) copies of \(p_i\), after which the walk through \(w_i\) continues from \(p_i\). Let \(H\) be the integer formed by the \(L_d\) digits emitted through the upper word, and \(F_i\) the integer formed by the \(L_i\) newly emitted digits through each lower word. The actual widths remain \(L_d,L_i\). All choices except \(h,K\) form a finite list, independent of both parameters. Every possible inverse input word is recovered this way because its initial repeated digit accounts for precisely its discarded zero differences. For nonnegative coefficients there is no parity condition on \(K\).

Put
\[
 A=8c10^{L_d},\qquad
 B(X)=9+(72H-A)X^d+
 \sum_{i=0}^{d-1}\left(8p_i X+72F_i-8p_i10^{L_i}\right)X^i.
\]
The integer \(m\) obtained by that word has
\[
                    9(8m+1)=A10^hX^d+B(X).
\]
This follows from the value \(c(10^h-1)/9\) of the initial run, the value \((p_i/9)(X-10^{L_i})+F_i\) of each emitted lower block, and decimal concatenation. Here \(A>0,\ \deg B\le d,\ B(0)\equiv1\bmod8\), hence \(B(0)\ne0\).

## Finite exact test

For every path and each integer \(j=d,\ldots,2d\) put \(t=\lfloor j/2\rfloor\). Test whether \(B(0)\) is the square of a strictly positive rational number \(r_0\). Since \(B(0)\) is integral, this is the ordinary positive perfect-square test. If it passes, recursively compute
\[
 r_i=\frac{[X^i]B-\sum_{\ell=1}^{i-1}r_\ell r_{i-\ell}}{2r_0}
 \quad(1\le i\le t),\qquad R_j=\sum_{i=0}^t r_i X^i .
\]
Accept this record precisely if \(R_j^2-B=CX^j\) for \(C>0\), \(C/A=10^s\) for an integer \(s\), and \(s\ge1\) when \(j=d\). Polynomial arithmetic and the power-of-ten test operate over exact rationals. A negative \(s\) is permitted when \(j>d\); factors of 2 and 5 in a denominator do not by themselves rule out a root. The stored algorithm tries all integer \(j\), so the test also covers a vanishing degree-\(d\) coefficient at the endpoint. There are finitely many choices.

**Necessity.** Each fixed \(K\) has only finitely many triangular preimages of its fixed output. Thus infinitely many input values for nonconstant \(Q\) give an unbounded set of exponents. After omitting the finitely many small \(K\) and passing to a single fixed path, the two-variable square-coset lemma gives \(j\in[d,2d]\), \(s\in\mathbb Z\), and \(R\in\mathbb Q[X]\) with
\[
 R^2=A10^sX^j+B,\qquad h=(j-d)K+s
\]
on an infinite subsequence. The lemma uses Ridout's theorem and the Corvaja–Zannier theorem on analytic hypersurfaces at the 5-adic place. Its hypotheses are exactly the degree bound and nonzero constant term above, \(A>0\), positive integral \(h\), and an integral square at the indicated powers of ten. Every triangular \(m\) meets the last condition. A coset can initially select a progression of exponents. It provides a rational polynomial identity and an **integer** intercept \(s\), obtained from \(h-(j-d)K\) at an actual integral point. Choosing the sign with \(R(0)>0\), its degree is at most \(t\). Since \(t<j\), all coefficients through \(t\) are uniquely recovered from \(B\) by the recurrence. If \(j=d\), the actual \(h=s\) is positive. Therefore the record passes. [Square-coset proof, with its height and rationality conditions](AFFINE_OUTPUT.md#the-square-condition-along-decimal-powers)

**Sufficiency.** Given an accepted record choose any \(K>\max_{i<d}L_i\) large enough that \(h=(j-d)K+s\ge1\). This allows every sufficiently large integer \(K\). Form the actual decimal word as above. Its radicand \(9(8m+1)=R_j(10^K)^2\) is an integer. A rational number with integral square is integral, by lowest terms. This integer square is divisible by nine, so \(3\mid R_j(10^K)\). The integer \(|R_j(10^K)|/3\) is odd and has square \(8m+1\). Hence \(m=T_n\) with \(n=(|R_j(10^K)|/3-1)/2\ge0\); the constructed digits give \(D(m)=Q(10^K)\). As \(Q(10^K)\) is unbounded, infinitely many distinct inputs result. The possible progression used in necessity imposes no further constraint here. Taking every passing record covers all but finitely many solutions, since an infinite remaining set would itself give a fixed path and a passing identity by the same necessity argument.

## Sources and exact controls

The December 4 inverse-output construction already gave finite walks, the low-degree square-root recurrence and converse on strict plateaus for triangular outputs and input indices \(P(10^k)/3\) with \(P\in\mathbb Z[X]\). The square-coset and borrowed-block arguments here connect **unrestricted triangular inputs** to an equivalent finite test, allow arbitrary fixed polynomial outputs, both endpoints and rational roots. [Earlier constructor and implementation](https://github.com/tharunekam/math-work/blob/895a955aa4b3eb5d9f5e12d6e213587f5022cda8/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/inverse-output-construction.md)

The program was independently checked at commit 01d79fc31d93484e09df9210a7d958ea6e17a9cb.

* For \(Q(X)=10^a X^d,\ 0\le a\le6,\ 1\le d\le9\), let \(N=a+dK+1\). The word with \(N\) twos then \(N\) ones represents \(T_{2(10^N-1)/3}\) and its difference is \(10^{N-1}\). The program recovered \(j=2d\) in all 63 cases.
* For \(1\le u\le40\), the triangular input \(m=T_{20uX}=M_2X^2+M_1X\) has \(M_2=200u^2,\ M_1=10u\). Both blocks end in zero. Its output polynomial is \(D(M_2)X^2+(f10^{\ell(M_1)-1}+D(M_1))X\), where \(f\) is the first digit of \(M_1\). The program recovered \(j=d\) in all 40 cases, and 160 literal decimal specializations agreed with these independently derived polynomials.
* A separate reduced-fraction implementation matched the homogeneous integer-numerator square test on 3,750 coefficient arrays, including 60 accepted records. The negative intercept and nonintegral root in \((5+X/2)^2=25+5X+25\cdot10^{-2}X^2\) were recovered.

These are ordinary proofs and exact executable checks for polynomial families, without a Lean kernel verdict for A087597. [Implementation at the reviewed commit](https://github.com/tharunekam/math-work/blob/01d79fc31d93484e09df9210a7d958ea6e17a9cb/research/math-fleet/workers/w9061561/language/affine-output/polynomial-decision.js)

## Reproducing a complete classification

Run the following in this directory.

```sh
node polynomial-decision.js output --all 0 1
node verify-polynomial-decision.js
node census-polynomial-indices.js 3 9 4,8,12
```

The first command checks **all 17 inverse paths** for $Q(X)=X$. Exactly one eventual family survives. Its initial digit is 2, its fixed emitted words are 1 and 1, and its prefix length is $h=K+1$. Its radicand is $(1-40X)^2$. Thus, apart from finitely many pairs, every triangular input with $D(m)=10^K$ is
$$
m=T_{\,2(10^{K+1}-1)/3}.
$$
Its decimal representation has $K+1$ twos followed by $K+1$ ones, and this expression gives a solution for every nonnegative $K$. This example prescribes the **output** as the power of ten. The earlier finiteness theorem prescribes the **triangular index** of the output as that power.

The second command checks 240 complete inverse-path sets against direct digit-by-digit enumeration, 2,946 literal radicands, 1,299 exact polynomial-square comparisons against independently reduced fractions, and 100 explicitly constructed triangular inputs. It also checks 84 finite index-polynomial instances of degrees one, two and four.

The third command decides each of the 3,000 cubics whose constant, linear and quadratic coefficients belong to $\{0,\ldots,9\}$ and whose leading coefficient belongs to $\{4,8,12\}$. It exhausts 108,160 inverse paths. For each cubic there are only finitely many triangular preimages over **all** exponents. The decision makes no assertion that an individual cubic has zero finite examples. [Census receipt](cubic-3000-decisions.json)

A second, disjoint census covers all degrees $1\le d\le8$, both leading coefficients 1 and 2, and every choice of lower coefficients in $\{0,1,2\}$. All 19,680 decisions returned finite after 15,938,997 inverse paths. Together the two censuses prove finiteness over all exponents for each of **22,680 distinct index polynomials**. An independent count propagating multiplicities across the ten possible decimal digits reproduced every per-degree and cubic-box total and maximum. [Degree-by-degree decisions](small-coefficient-decisions.json) · [Independent path counter](verify-census-path-counts.js)

```sh
node census-polynomial-indices.js 1-8 2 1,2
node verify-census-path-counts.js
```
