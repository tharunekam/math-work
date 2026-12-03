# A period-22 obstruction for polynomial indices in A087597

OEIS A087597 asks whether infinitely many triangular numbers $m$ have triangular $D(m)$, where $D$ concatenates the absolute differences between adjacent decimal digits. The result below concerns polynomial families evaluated at powers of ten. [OEIS A087597](https://oeis.org/A087597) · [registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/8ea6542e26d3a37d47231611654d4d6942d83b8b/statements%2Foeis-a087597.lean)

## Result

Let $P\in\mathbb Z[X]$ have positive leading coefficient, with some coefficient indivisible by 11. Set $n_k=P(10^k)/33$. On any infinite arithmetic progression of $k$ on which $n_k$ is integral, the outputs $D(T_{n_k})$ cannot all be triangular, even after deleting a finite initial segment. This also applies to denominator 11 by replacing the numerator with three times itself.

In particular, consider

$$
n_k=(a Z^5+e)/3+b(Z^3-Z)/11,\qquad Z=10^k,
$$

with $a>0$, $a+e\equiv0\pmod3$, and $11\nmid b$. This index is integral for every $k$ because $10^{2k}\equiv1\pmod{11}$. The new construction cannot give a family valid on an entire infinite arithmetic progression. The argument permits isolated successes and makes no claim about infinitely many exponents with arbitrary gaps.

## Exact transformed polynomial

Fix a residue $s$ modulo 22 and write $Z=10^sW$, where $W=10^K$ and $22\mid K$. Replace $P$ by $P(10^sX)$. This preserves its degree modulo 11. Integrality on the residue class is equivalent to $P(1)\equiv0\pmod{33}$. Write

$$
F=P(P+33)=\sum_{i=0}^d f_i X^i,\qquad T_{n_k}=F(W)/2178,\qquad 2178=2\cdot1089.
$$

Choose a positive multiple $L$ of 22 exceeding the number of decimal digits of $2178+\sum_i|f_i|$ by at least three. It suffices to take $K\ge 2L+44$. The decimal block at positions $iK$ through $(i+1)K-1$ of $F(W)/2178$, padded with leading zeroes, is

$$
B_i=\bigl(\gamma_{i+1}W+f_i-\gamma_i\bigr)/2178.
$$

To see this, let $H_i=\sum_{j\ge i}f_j W^{j-i}$, and $\delta_i=1$ if the highest nonzero coefficient of smaller degree is negative, with $\delta_i=0$ otherwise. The omitted sum $\sum_{j<i}f_j W^{j-i}$ has that sign and absolute value less than 1. Then $\gamma_i=\delta_i+((H_i-\delta_i)\bmod2178)$ and $\gamma_{d+1}=0$ give the block formula by subtraction of the two adjacent integer quotients. All $\gamma_i$ are constant on this residue class since $10^{22}\equiv1\pmod{1089}$ and $2\mid W$.

The low $L+1$ digits of $B_i$ are fixed since $W$ has fixed residue modulo $2178\cdot10^{L+1}$. After dropping the low $L$ digits, the remaining digits follow the decimal expansion of $\gamma_{i+1}/2178$, with nines for approach to a terminating value from below. Indeed, after scaling, the perturbation $(f_i-\gamma_i)/10^L$ has absolute value less than 1, so it can change the rounded integer only at zero remainder. Each expansion is periodic with period dividing 22 after at most one decimal digit. This includes the constant zero and nine words. The actual top of the input is a fixed number of positions from $dK$, since its limiting positive leading coefficient is $f_d/2178$. At an exact power of ten, use the eventual sign of the lower correction. Edges above the top, including the artificial edge from a leading zero, contribute zero.

Write $h_j$ for the absolute difference of the digits at positions $j$ and $j+1$ with this convention. In block $i$, the low $L$ differences $h_{iK+j}$ and the high $L$ differences $h_{(i+1)K-L+j}$ are fixed. The middle differences at offsets $L,\ldots,K-L-1$ repeat the same 22-digit word. In particular its phase at the low end is fixed because both $K$ and $L$ are multiples of 22. Define $J_i=\sum_{j=0}^{21}10^j h_{iK+L+j}$ and $B=10^{22}$. The middle contribution is exactly

$$
W^i\frac{J_i}{B-1}\bigl(10^{-L}W-10^L\bigr).
$$

Add the low differences with weights $10^jW^i$ and the high differences with weights $10^{j-L}W^{i+1}$, for $0\le j<L$. This gives the eventual rational polynomial $Q(W)=D(T_{n_k})$. The code in this directory implements this construction. Signed rational coefficients can occur even though $Q(W)$ is a nonnegative integer at these arguments.

## Prime denominator

Let $p=21649$. Trial division up to $\lfloor\sqrt p\rfloor$ proves primality. The integer $B-1$ is divisible by $p$ and indivisible by $p^2$. For every $r$ in $0,\ldots,1088$ with $11\nmid r$, form the 22 digits of $r/1089$ by the integer recurrence $(d,r')=\operatorname{divmod}(10r,1089)$. Read the 22 absolute differences cyclically, including the wrap-around edge. In all 990 cases the word read as a decimal integer is nonzero modulo $p$. Rotation gives the same nonvanishing because $B\equiv1\pmod p$.

There are five distinct reduced denominators for the cyclic difference value. Their multiplicities give a short computational receipt.

| Reduced denominator | Count |
| ---: | ---: |
| 33333333333 | 22 |
| 99999999999 | 88 |
| 1111111111111111111111 | 88 |
| 3333333333333333333333 | 308 |
| 9999999999999999999999 | 484 |

Because $P(1)\equiv0\pmod{33}$ and $P$ has a coefficient indivisible by 11, $t=\deg(P\bmod11)$ is at least 1. The polynomial $F\bmod11$ is $(P\bmod11)^2$. Thus $f_{2t}\not\equiv0\pmod{11}$ and all higher coefficients vanish modulo 11. The block immediately below $W^{2t}$ has repeating part from $\gamma_{2t}/2178$. Here $\gamma_{2t}\equiv H_{2t}\equiv f_{2t}\not\equiv0\pmod{11}$. After its first digit the remainder is $5\gamma_{2t}\bmod1089$, also nonzero modulo 11. Hence $J_{2t-1}\not\equiv0\pmod p$ by the finite calculation.

Every coefficient of $Q$ has $p$-valuation at least $-1$. Let $i$ be the greatest index with $J_i\not\equiv0\pmod p$. At degree $i+1$, the contribution $10^{-L}J_i/(B-1)$ has valuation $-1$, while the adjacent $J_{i+1}$ contribution and all high and low differences are $p$-integral. Thus a coefficient has valuation $-1$. The minimum coefficient valuation of $f=1+8Q$ is also $-1$. For a polynomial square in $\mathbb Q[X]$ that minimum must be even. Indeed, rescale its root by a power of $p$ so that all coefficients are $p$-integral and one is a unit. The reduction of its square is a nonzero polynomial over $\mathbb F_p$.

## Arithmetic progressions

Suppose the outputs were triangular on an entire infinite arithmetic progression. Pass to an infinite subprogression on which the exponent has fixed residue modulo 22, then pass to every other element. The discriminant at those points has the form $f(cw_j^2)$ with $c$ a power of ten, $w_j=q^j$, and $q>1$ an integer power of ten. Each discriminant is the square of a nonnegative integer $y_j$. The square root at positive infinity has an expansion $S(w)+O(1/w)$ where $S$ is a real polynomial of degree $\deg f$. Apply the integer-coefficient shift operator $\prod_{u=0}^{\deg f}(E-q^u)$ with $(Ey)_j=y_{j+1}$. It annihilates $S(w_j)$, so its value on $y_j$ is an integer tending to zero. It vanishes eventually. Since the characteristic roots are distinct integers, a finite Vandermonde system gives a rational polynomial $R$ with $y_j=R(w_j)$ for all large $j$. Infinitely many exact evaluations yield $f(cX^2)=R(X)^2$. Substitution of $cX^2$ preserves the minimum coefficient valuation at $p$ because $p\nmid c$. This contradicts the value $-1$.

## Reproduction

Run `python candidate-scout/mixed11.py` from the workspace root. It verifies the 990 cyclic states and all prime assertions, constructs five complete exact polynomials with positive and negative perturbations and different exponent residues, and compares each polynomial against the digit map directly at three separate scales. The machine-readable counts and full coefficient vectors are in `mixed11-receipt.json`. The standalone Lean file `A087597Period22.lean` kernel-checks the 990-state nonvanishing assertion, the primality of 21649, its divisibility of the period modulus to exact exponent 1, and the divisibility by 1089. The file uses the pinned Lean 4.33.1 compiler and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. See `mixed11-lean-receipt.json` for the source hash, command, exit status, and axioms. The other steps of the denominator obstruction remain a mathematical proof outside Lean.
