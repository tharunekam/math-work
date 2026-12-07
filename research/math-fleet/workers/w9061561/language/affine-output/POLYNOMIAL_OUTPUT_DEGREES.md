# Polynomial triangular output indices of degrees one, two and four

Let \(S\in\mathbb Z[X]\) have positive leading coefficient and degree \(1\), \(2\) or \(4\). For this fixed polynomial, only finitely many triangular numbers \(m\) satisfy \(D(m)=T_{S(10^k)}\) at an exponent \(k\ge0\) for which \(S(10^k)\ge0\).

The December 4 continuation in the math-work repository already excluded all genuine cubic input plateaus and all degree-four output indices on strict plateaus. The argument below proves that an arbitrary triangular preimage producing these polynomial outputs infinitely often would have to enter the precise polynomial plateau class treated there. It supplies no effective largest exponent and does not settle the original A087597 conjecture. [Earlier research frontier](../../../../../lefttosolve/oeis-a087597/continuations/math04-20261204/FRONTIER.md) · [Original sequence](https://oeis.org/A087597)

## From an unrestricted input to the earlier plateau hypotheses

Put \(K=k-1\), \(X=10^K\), \(e=\deg S\) and \(d=2e\). Then \(Q(X)=T_{S(10X)}\) has integer coefficients since its positive-degree coefficients before halving are multiples of 10. Its leading coefficient is \(U=a^2 10^{2e}/2\), where \(a\) is the leading coefficient of \(S\). If \(Q\) has a negative coefficient, the borrowed-block theorem gives finiteness. Hence assume all its coefficients are nonnegative. In this case \(S(0)\ge0\). Otherwise, continuity and the positive leading coefficient would give \(x>0\) with \(S(10x)=-1/2\) and \(Q(x)=-1/8\), contradicting nonnegativity. [Borrowed-block theorem](BORROWED_POLYNOMIAL_OUTPUT.md)

The decimal expansion of \(Q(X)\) consists of a fixed high block followed by \(d\) fixed-width blocks with zero padding. For a fixed inverse digit path,
\[
 9(8m+1)=A10^h X^d+B(X),\qquad B\in\mathbb Z[X],\
 B(0)\equiv1\bmod8,\quad A=8c10^{\ell(U)}>0,
\]
where \(c\) is the initial nonzero digit and \(h\ge1\) its initial run length. The coefficient \(B_i\) for \(1\le i<d\) is \(8(9F-p10^L+q)\), using the fixed block's initial and terminal input digits \(p,q\), emitted word \(F\) and width \(L\). It is nonzero precisely when the corresponding output coefficient \(Q_i\) is nonzero. For \(Q_i>0\) this is the nonzero middle coefficient lemma. For \(Q_i=0\), its single zero edge fixes the digit and makes the expression vanish.

Infinitude of inputs implies infinitely many \(K\), because each fixed output has finitely many triangular preimages. Finitely many paths suffice, so the square-coset argument on one path supplies an identity \(R^2=A10^sX^j+B(X)\) with \(R\in\mathbb Q[X]\), \(d\le j\le2d\), and \(h=(j-d)K+s\). Along that line, the same digit paths realize the identity at every sufficiently large \(K\). [Square-coset and digit-path lemmas](AFFINE_OUTPUT.md)

The endpoint \(j=d\) would give a fixed positive \(h\). Write \(N\) for the leading input run followed by the inverse walk through \(U\), and \(p=N\bmod10\). The leading coefficient of the square would then be \(8(9N+p)>0\), with \(D(N)=U\). The terminal-digit valuation argument applies because \(10U=5(a10^e)^2\) has even 2-adic and odd 5-adic valuation. It excludes a square leading coefficient. At \(j=2d\), degree comparison descending from \(2d-1\) to \(d+1\) gives \(R=\alpha X^d+\beta\). But the first nonconstant degree \(l\) of \(S\) gives \(Q_l\ne0\) since \(2S(0)+1\ne0\), and \(1\le l\le e<d\). Hence \(B_l\ne0\), a contradiction. This last endpoint is also covered by the earlier effective growth obstruction. Thus \(d<j<2d\), \(j\) is even and \(t=\deg R=j/2\). [Terminal-digit obstruction](AFFINE_OUTPUT.md#terminal-digits-exclude-every-nonnegative-offset)

The only possible denominator primes of any coefficient of \(R\) are 2 and 5: coefficients of \(R^2\) are integral outside those primes, and the minimum coefficient valuation doubles on squaring. The constant \(R(0)\) is an odd integer since \(B(0)\equiv1\bmod8\). Substitute \(X=10^C Z\) for one sufficiently large integer \(C\) to make every nonconstant coefficient of \(R(10^C Z)\) an even integer. Choose its sign \(\sigma\) to make the root positive for positive large \(Z\). Then
\[
 P(Z)=\frac{\sigma R(10^C Z)-3}{2}\in\mathbb Z[Z],\qquad
 m=T_{P(Z)/3}
\]
along the decimal powers in question. Integrality of an actual input index forces \(3\mid P(1)\) since \(10^n\equiv1\bmod3\). The output index is \(S(10^{C+1}Z)\) and the output value has degree \(d<2t\). The growing initial run and fixed inverse blocks give exactly the separated plateau of the earlier investigation. This step is what removes the prior assumption of a polynomial input index.

## Applying the existing exclusions

Degree one is the affine theorem. For degree two, \(d=4\) forces \(j=6\). The coefficient of \(X^5\) in \(R^2\) is zero, so \(R=r_0+r_1X+r_3X^3\). If the linear coefficient of the output index vanishes, the progression is affine on the subsequence of even exponents. Otherwise its linear and quadratic coefficients are positive: the constant is nonnegative and a negative linear coefficient would make \(Q_1<0\). Then \(B_1\ne0\) forces \(r_1r_3\ne0\). The constant of the centered numerator may be chosen positive by the sign in \(R=\pm(2P+3)\). The archived six-case valuation proof covers every such cubic, all decimal shifts and all terminal constants, including zero in the output index. [Complete cubic proof](../../../../../lefttosolve/oeis-a087597/continuations/math04-20261204/fresh-positive/cubic-complete-obstruction.md) · [Independent review](../../../../../lefttosolve/oeis-a087597/continuations/math04-20261204/independent/cubic-complete-review.md)

For degree four, \(d=8\) leaves input degrees \(t=5,6,7\). The complete strict-plateau exclusion on the December 4 branch covers exactly these cases. Degree five is the complete quintic-input obstruction. Degree six uses the published signed-sextic coefficient and valuation argument. Degree seven has second-highest exponent one and is excluded by the two-positive-exponent reduction. The independent second sextic review explicitly checks this full degree partition and all leading values. [Complete quintic proof](../../../../../lefttosolve/oeis-a087597/continuations/math04-20261204/fresh-positive/quintic-complete-obstruction.md) · [Complete sextic proof](../../../../../lefttosolve/oeis-a087597/continuations/math04-20261204/pell/sextic-complete-obstruction.md) · [Comprehensive independent review](../../../../../lefttosolve/oeis-a087597/continuations/math04-20261204/independent/sextic-complete-second-review.md)

These are ordinary proof records and their cited independent reviews. They have not been accepted by a Lean kernel as proofs of these new unrestricted-input statements.
