# Triangular preimages of decimal affine output indices

Fix integers \(a\ge1\) and \(b\). Let \(T_n=n(n+1)/2\), and let \(D(m)\) read the absolute differences of adjacent decimal digits of \(m\) as a natural number, discarding leading zero differences. Consider triangular \(m\) for which \(D(m)=T_{a10^k+b}\), with \(k\) varying and \(a10^k+b\ge0\).

**For every fixed pair of integers \(a\ge1,b\), there are only finitely many triangular inputs \(m\) with \(D(m)=T_{a10^k+b}\) for any \(k\).** The proof gives no largest exceptional \(k\). In particular every possible infinite family witnessing the original conjecture must leave each fixed affine output-index progression after finitely many input values.

The original infinitude conjecture permits arbitrary triangular output indices. It remains open. These are ordinary mathematical arguments. The executable checks finite identities and cases. No Lean acceptance is claimed. W125 studied rational affine input indices, inverse output polynomials with restricted input constructions, and one-parameter sparse-power obstructions. The argument here varies the triangular input without imposing an index model. [Prior research](../../../../../lefttosolve/oeis-a087597/continuations/math04-20261204/) · [Previously proved power-of-ten specialization](../POWER_OF_TEN_FINITENESS.md) · [Original sequence](https://oeis.org/A087597)

## The square condition along decimal powers

Suppose \(X=10^K\), \(Y=10^{h+dK}\), \(d\ge1\), \(h\ge1\), and an integer \(y\) satisfies
\[
 y^2=AY+B(X),\qquad A\in\mathbb Q_{>0},\quad B\in\mathbb Q[X],\quad
 \deg B\le d,\quad B(0)\ne0 .
\]
If this happens for infinitely many distinct \(K\), some integer \(j\in[d,2d]\), integer \(s\), and \(R\in\mathbb Q[X]\) satisfy
\[
 R^2-B=A\,10^sX^j,\qquad h=(j-d)K+s
\]
along an infinite subsequence. This statement holds on a prescribed infinite parity subsequence as well.

Indeed, write \(N=h+dK\), \(e=N\bmod2\), \(Q=10^{\lfloor N/2\rfloor}\), \(\alpha=\sqrt{A10^e}\). Along an infinite increasing-\(K\) subsequence, \(B(10^K)\ne0\), and
\[
 0<|\alpha-|y|/Q|\le C10^{dK}/Q^2.
\]
If \(\alpha\) is rational, the left-hand side is at least \(1/(\mathrm{den}(\alpha)Q)\). For irrational \(\alpha\), Ridout's theorem with primes 2 and 5 gives a lower bound \(Q^{-1-\epsilon}\) for all sufficiently large \(Q\), for each \(\epsilon>0\). The reduced denominator divides \(Q\), so it is still supported on 2 and 5. The finitely many exceptional rational approximants cause no difficulty: their positive distances are fixed. Taking logarithms, then letting \(\epsilon\) tend to zero, gives \(\limsup(h+dK)/K\le2d\). [Ridout, *Rational approximations to algebraic numbers*](https://doi.org/10.1112/S0025579300001182)

For the nonarchimedean argument take the number field \(\mathbb Q\), the 5-adic place, and \(S=\{2,5,\infty\}\). The two square-root germs of \(AY+B(X)\) at the origin have algebraic Taylor coefficients and converge in a neighborhood of zero in \(\mathbb C_5^2\), since \(B(0)\ne0\). At the points in question each germ evaluates to one of the rational integers \(\pm y\). Apply Corvaja–Zannier, Theorem 1. The coordinates \(X,Y\) and their inverses are \(S\)-units. They approach zero, their summed logarithmic heights are \((K+h+dK)\log 10=O(K)\), and \(-\log\max(|X|_5,|Y|_5)=K\log5\). The values are \(S\)-integral. Their heights are \(O(K)\); the projective height of the coordinates is \((h+(d-1)K)\log10\). For \(d\ge2\) this gives the fourth height hypothesis immediately. For \(d=1\), include an additional coordinate \(X^2\) and let the germ ignore it. The projective height of \((X:Y:X^2)\) is then at least \(K\log10\). The three-coordinate sequence lies on the subtorus \((X,Y,X^2)\); intersect the finitely many resulting cosets with this subtorus and project. The restricted polynomials remain in \(\mathbb Q[X,Y]\). Thus in every case one obtains an infinite subsequence on a coset where a single polynomial \(P(X,Y)\in\mathbb Q[X,Y]\) squares to \(AY+B(X)\) on the subsequence. Continuity at the 5-adic origin gives \(P(0,0)^2=B(0)\). [Corvaja and Zannier, *S-unit points on analytic hypersurfaces*, Theorem 1](https://www.numdam.org/item/10.1016/j.ansens.2004.09.003.pdf)

The theorem gives equality of the analytic germ and the restricted polynomial on the coset, so their squared polynomial identity holds there. In the extra-coordinate case it continues to hold on each component of the intersection with the subtorus. A two-dimensional projected coset would give an identity on the entire two-dimensional torus, contradicting degree one in \(Y\). A zero-dimensional coset cannot contain infinitely many points. A one-dimensional torus coset imposes one multiplicative character equation. On our powers of ten its exponents therefore lie on a fixed integer line. Parameterize \(X=\lambda t^u,\ Y=\mu t^v\) with \(\lambda,\mu\) powers of ten, \(t=10^n\), \(u>0\), \(du\le v\le2du\). The upper bound follows by taking the limit of the ratio of the exponents. The square root restricted to this line is a polynomial in \(t\) of degree at most \(v/2\). Its coefficients below \(t^v\) are forced recursively by the formal square root of \(B(\lambda t^u)\) since its constant is nonzero. Thus it lies in \(\mathbb Q[t^u]\). The square identity implies \(u\mid v\). Putting \(j=v/u\) gives \(Y=10^sX^j\) with integral \(s\), and substituting \(t^u=X/\lambda\) gives the stated rational polynomial \(R\). [Corvaja–Zannier, definitions and coset conclusion](https://www.numdam.org/item/10.1016/j.ansens.2004.09.003.pdf)

Each individual fixed decimal output also has finitely many triangular preimages. An input leading digit \(c\) can repeat \(h\ge1\) times, after which a fixed output word gives finitely many possible suffixes \(w\) of fixed length \(L\). For output zero take \(L=0,w=0\), covering repdigits. The square condition is \(9(8m+1)=8c10^{h+L}+9+72w-8c10^L\). The constant perturbation is 1 modulo 8. The preceding rational or Ridout approximation bound with this fixed nonzero perturbation excludes unbounded \(h\). Consequently discarding finitely many small \(K\) only discards finitely many triangular inputs.

## Exact inverse digit paths

Set \(K=k-1\), \(X=10^K\), \(U=50a^2\), \(V=5a|2b+1|>0\), \(W=b(b+1)/2\). Write \(\ell_V,\ell_W\) for the canonical decimal lengths, using one digit for zero. Take \(K>\max(\ell_V,\ell_W)\). For \(b\ge0\) the output digits are
\[
  \operatorname{str}(U)\ 0^{K-\ell_V}\ \operatorname{str}(V)\
  0^{K-\ell_W}\ \operatorname{str}(W).
\]
Indeed \(T_{a10^k+b}=UX^2+VX+W\). For \(b<0\) it is \(UX^2-VX+W\), giving
\[
  \operatorname{str}(U-1)\ 9^{K-\ell_V}\ 
  \operatorname{pad}_{\ell_V}(10^{\ell_V}-V)\
  0^{K-\ell_W}\ \operatorname{str}(W).
\]
The complemented middle block always has width \(\ell_V\), including leading zeros when necessary. The high block is positive in either case. A zero \(W\) is written as one final zero after its \(K-1\) zeros, giving exactly \(K\) zeros.

Let \(c\in\{1,\ldots,9\}\). An inverse walk emits one digit in \(0,\ldots,9\) per output digit; the absolute difference from the previous digit equals that output digit. The input starts with \(c\) repeated \(h\ge1\) times. These account for exactly \(h-1\) discarded zero differences. All walks on the three fixed blocks are finite. Denote their emitted integers by \(H,F,G\), preserving their respective word widths during concatenation. The high walk ends at \(p\), and the middle walk ends at \(q\). The low walk starts at \(q\), since the second gap repeats \(q\). Put \(u=\ell(U)\) for \(b\ge0\) and \(u=\ell(U-1)\) for \(b<0\). The radicand is
\[
 9(8m+1)=A10^hX^2+B_2X^2+B_1X+B_0,\qquad
 A=8c10^u,\quad B_0=9+72G-8q10^{\ell_W}.
\]
The constant \(B_0\) is 1 modulo 8. When \(W=0\), the last emitted digit is \(q\), so \(B_0=9-8q\).

For nonnegative \(b\) the middle walk starts at \(p\). Define
\[
 B_2=72H+8p-A,\qquad B_1=72F-8p10^{\ell_V}+8q .
\]
For negative \(b\), the first gap forces \(p=0\) or \(9\). Its alternating inverse walk ends at \(p'\), which equals \(p\) for even gap length and \(9-p\) for odd gap length. Its emitted integer for gap length \(L\) is \(\theta_p10^L-\theta_{p'}\), where \(\theta_0=10/11,\ \theta_9=1/11\). Now \(F\) comes from the complemented middle block, starting at \(p'\), and
\[
 B_2=72H+72\theta_p-A,\qquad
 B_1=72F-72\theta_{p'}10^{\ell_V}+8q .
\]
For example, the high and middle emitted portions and their intervening gap have integer value \((H+\theta_p)X+F-\theta_{p'}10^{\ell_V}\) in the negative case. The final gap and block append the term \(qX/9+G-q10^{\ell_W}/9\) after shifting the first portion by \(X\). The initial run itself contributes \(c(10^h-1)10^u X^2/9\) to \(m\). Multiplying by 72 and adding 9 gives the displayed expressions. For a zero gap of differences the repeated input digit \(p\) replaces both \(\theta\) values with \(p/9\). This also covers a one-digit middle block.

## Finite classification

An integer \(m\) is triangular exactly when \(9(8m+1)\) is a square. Applying the preceding square-coset argument with \(d=2\) gives \(j=2,3,4\). Cubic degree is impossible. For \(j=4\), a quadratic square root has nonzero leading coefficient, and the cubic coefficient of its square vanishes. Its linear coefficient must therefore vanish, forcing \(B_1=0\).

For \(b\ge0\), the equation \(B_1=0\) would imply \(9F+q=p10^{\ell_V}\), hence \(q\equiv p\pmod9\). The unequal pairs \((0,9)\), \((9,0)\) force respectively \(F<0\) and \(F\ge10^{\ell_V}\). For equal digits, \(F=p(10^{\ell_V}-1)/9\), the word consisting only of \(p\). Its walk from \(p\) could emit only zero differences, contrary to \(V>0\). For \(b<0\), both \(B_1\) and \(B_2\) have 11-adic valuation \(-1\), because the numerators of \(72\theta_{p'}10^{\ell_V}\) and \(72\theta_p\) are 11-adic units. Thus \(B_1\ne0\) in both cases.

Only \(j=2\) remains, with a constant positive \(h=s\). The criterion becomes
\[
 B_0=E^2>0,\qquad B_1^2=4B_0(B_2+A10^h).
\]
Here \(E\) is an integer since \(B_0\) is an integer. Given a path, the second identity determines at most one \(h\), tested by exact rational division and removing powers of 10 from numerator and denominator. For a negative offset the left side has 11-adic valuation \(-2\) and the right side has valuation at least \(-1\), excluding every path. For a nonnegative offset any passing path gives the identity
\[
 9(8m+1)=\bigl(E+B_1 X/(2E)\bigr)^2 .
\]
A rational square root of an integer is integral. It is divisible by 3 here; dividing by 3 gives the odd integer square root of \(8m+1\). The selected path and \(h\) therefore reconstruct a triangular \(m\) for every sufficiently large \(K\).

## Terminal digits exclude every nonnegative offset

W125 previously formalized the stronger constant-upper descent: if both \(9N+(N\bmod10)\) and \(D(N)\) belong to the same square class \(c\in\{2,5\}\), the digit-difference output is zero. In this application \(D(N)=50a^2=2(5a)^2>0\), so the \(c=2\) instance excludes a square leading coefficient. The unrestricted inverse-path and square-coset arguments are what connect that prior lemma to every possible triangular preimage of the affine output progression. [W125's Lean theorem A087597.W125.constant_upper_descent](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/h2-screen/ConstantUpper.lean) · [Binding to the registered a040115 definition](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/runs/a087597/canonical-binding/CanonicalDescent.lean) · [W125's earlier application to leading endpoints](https://github.com/tharunekam/math-work/blob/10c6121f255eb1c9949a64e682ded03cddce6b77/research/math-fleet/workers/w125/polynomial/PERIOD_OBSTRUCTION.md)

W870 independently rederived this specialization by terminal valuations. The following direct argument excludes the remaining discriminant identity for every \(a,b\ge0\) with \(a>0\). Let \(N\) be the positive integer whose decimal word is \(c^h\) followed by the \(\ell(U)\) digits emitted by the high path, including emitted leading zeros. Then \(D(N)=U=50a^2>0\). Its last digit is \(p\) and
\[
 A10^h+B_2=8(9N+p).
\]
The putative degree-two square identity, with nonzero linear root coefficient, forces this integer to be a positive rational square and hence an integer square. It follows that \(9N+p=2z^2\) for a positive integer \(z\): if \(w^2=8(9N+p)\), then \(4\mid w\) and \(z=w/4\).

Put \(S=9N+p\), and let \(t\ge1\) be the length of the exact trailing run of \(p\) in \(N\). There is a preceding digit \(v\ne p\), because \(D(N)>0\). Writing the prefix through \(v\) as \(r\) gives
\[
 N=r10^t+p(10^t-1)/9,\qquad S=10^t(9r+p).
\]
The units digit of \(9r+p\) is \(p-v\bmod10\). The output \(D(N)\) ends in the nonzero digit \(|p-v|\) followed by \(t-1\) zero digits. In particular \(10D(N)/10^t\equiv |p-v|\pmod{10}\). At least one of \(2,5\) does not divide \(p-v\), since \(0<|p-v|<10\). At such a prime \(\ell\) the valuations of \(S\) and \(10D(N)\) both equal \(t\).

But \(S=2z^2\) has odd valuation at 2 and even valuation at 5. Meanwhile \(10D(N)=500a^2=2^2 5^3a^2\) has even valuation at 2 and odd valuation at 5. Agreement at either prime is impossible. This rules out the only remaining slope and proves the stated finiteness theorem. The historical finite discriminant grid below is retained as a reproducible computational cross-check.

## Exact replay

Run the adjacent source with `node affine-output-blocks.mjs`. The small comparison independently enumerates all inverse paths through the complete literal output, then compares them as sets with the compressed block model. It also evaluates the ordinary digit-difference function and the square-radicand identity for every represented path using \(h=1,2,6\). [Standalone replay](affine-output-blocks.mjs)

| Check | Observed result |
| --- | ---: |
| Signed configurations, \(1\le a\le12,\ -12\le b\le12\), two gap parities | 600 |
| Nonnegative / negative inverse path models | 6,466 / 1,058 |
| Direct decimal and radicand tests | 22,572 |
| Positive-head valuation and nonsquare checks | 19,398 |
| Non-repdigits checked for the general valuation lemma among 1 through 100,000 | 99,955 |
| Models with \(W=0\) / zero-leading complemented middle block | 458 / 26 |
| Nonnegative slopes / offsets in the larger grid | 4,000 / 6,001 |
| Offsets passing the terminal-square test | 27 |
| Terminal inverse paths before choosing a slope | 30 |
| Complete path tuples tested after terminal filtering | 276,544 |
| Passing identities | 0 |

The source was executed using exact integer arithmetic in V8. Independent review separately compared 38,736 scaled coefficient identities over 2,480 configurations. The universal conclusion follows from the analytic and terminal-digit arguments. Individual sporadic triangular preimages can still occur on any progression.
