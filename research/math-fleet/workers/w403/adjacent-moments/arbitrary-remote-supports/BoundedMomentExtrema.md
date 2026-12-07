# Sharp moment bounds inside a finite exponent window

This is an exact comparison lemma for the narrow residual of the W403 target. It places no limit on either support cardinality. It extends [SharpMomentExtrema.md](SharpMomentExtrema.md) by imposing both exponent barriers, and gives a direct full-moment replacement for the leading-product comparison in the existing prefix budget.

It does **not** prove the remaining narrow residual or exclude every numerical collision. The registered problem and weighted-subset representation retain the credits of @kamijyojapan and @RoaringRagnar. The universal extremizer argument was independently reviewed by the descent agent.

## 1. The two sharp configurations

Let \(n\ge1\), let \(R,U,S\) be integers, and consider all strictly increasing integer tuples
\[
 R\le x_1<\cdots<x_n\le U,\qquad \sum_i x_i=S.
\]
Put
\[
 w=U-R-n+1,\qquad D=S-nR-\binom n2.
\]
This class is nonempty precisely when \(w\ge0\) and \(0\le D\le nw\).

Write \(D=nt+r\), \(0\le r<n\). The **balanced** configuration is
\[
 x_i^{\rm bal}=R+i-1+t+\mathbf1_{\,i>n-r}.
\]
If \(w>0\), write instead \(D=qw+s\), \(0\le s<w\). The **saturated** configuration has staircase excesses
\[
 (x_i^{\rm sat}-R-i+1)_i
 =
 \begin{cases}
 (0^{\,n-q},w^{\,q}),&s=0,\\
 (0^{\,n-q-1},s,w^{\,q}),&s>0.
 \end{cases}
\]
Here a superscript denotes repetition, not an exponent. If \(D=nw\), all excesses are \(w\). If \(w=0\), the only tuple is \(R,R+1,\ldots,U\).

For **every** elementary symmetric coefficient, simultaneously for ordinary and reciprocal dyadic weights,
\[
 e_j(2^{\pm x^{\rm bal}})
 \ \le\ e_j(2^{\pm x})\
 \le\ e_j(2^{\pm x^{\rm sat}}),\qquad 0\le j\le n.
\]
The end coefficients \(e_0,e_n\) are fixed. For \(0<j<n\), each inequality is strict unless the original tuple is the corresponding extremizer.

### Proof

Set \(y_i=x_i-(R+i-1)\). These are nondecreasing integers in \([0,w]\) with sum \(D\).

For the maximum, choose the first positive \(y_i\) and the last \(y_j<w\), provided \(i<j\), and replace them by \(y_i-1,y_j+1\). Their neighboring entries preserve both monotonicity and the barriers. The square sum increases by
\[
                    2(y_j-y_i)+2>0,
\]
and is bounded above by \(nw^2\). The process therefore stops. At termination there is at most one entry strictly between zero and \(w\), giving exactly the saturated tuple.

For either sign in the dyadic weights, this transfer preserves the product of the two selected weights and strictly increases their sum. With all other weights fixed,
\[
 \Delta e_j=\Delta(\text{selected pair sum})\,
              e_{j-1}(\text{other weights}).
\]
This proves all upper bounds, including strictness.

For the minimum, if the largest and smallest excess differ by at least two, decrease the first largest excess and increase the last smallest excess. This preserves their order and both barriers. The two actual exponents differ by at least three; the transfer preserves their pair product and strictly decreases their pair sum for either sign. The excess square sum strictly decreases. The endpoint has excesses \(t\) and \(t+1\), giving the balanced tuple and all the lower bounds. This is the bounded version of the transfer proof in the earlier sharp-extremum note.

The case \(n=0\) has only the empty tuple and sum zero. Infeasible values of \(D\) give an empty class.

## 2. Full moments and one-sided sums

Adjoining any fixed collection of positive weights preserves these bounds: expand each elementary symmetric coefficient by how many weights it uses from each collection. Hence the same configurations simultaneously minimize and maximize
\[
 W_d(P\sqcup F)=
 \sum_{j=0}^{|F|}(d)_j e_j(2^F)W_{d+j}(P)
\]
for every positive integer \(d\), with \(P\) fixed. All coefficients in this expansion are positive. The bounds also apply to every normalized reciprocal moment, whose elementary-symmetric coefficients have positive falling-factorial denominators.

For reciprocal weights, if only \(\sum x_i\ge S\) is known, the saturated configuration at \(S\) is still an upper bound. Decrease coordinates to sum \(S\), respecting their order and barriers, then apply the fixed-sum theorem. If only \(\sum x_i\le S\), the balanced configuration at \(S\) is a lower bound. The inequalities for ordinary weights reverse when the sum changes. The threshold \(S\) must lie in the feasible sum range; otherwise either the constraint is impossible or its redundant endpoint should be used.

The saturated tuple consists of a bottom consecutive block, a top consecutive block, and at most one intermediate mark. Thus its full moment is a finite exact expression. The geometric elementary-symmetric formula from the earlier note evaluates both consecutive blocks; convolution adds the optional middle mark and any fixed prefix. No Taylor remainder is needed.

## 3. An exact ordinary-tail envelope for the registered prefix

Use positive **exponents** \(S,T\), so a canonical index \(i\in s\) or \(i\in t\) is replaced by \(i+1\). Let
\[
 N=W_3(T),\quad c=|S|\ge1,\quad
 k=2R+2,\quad
 P=\operatorname{bits}(3\operatorname{mask}(T))\cap[0,k).
\]
Assume every exceptional exponent is at least \(R\). In a collision the already proved binary-prefix theorem identifies \(P\) exactly with the ordinary exponents below \(k\).

Every positive ordinary support satisfies
\[
 c!\,2^{\sum S}\le W_1(S)<2c!\,2^{\sum S}.
\]
Consequently a collision determines its **entire ordinary exponent sum**:
\[
 \sigma=\sum S
 =\left\lfloor\log_2\left\lfloor\frac{N}{c!}\right\rfloor\right\rfloor.
\]
The quotient is positive in a viable case. This uses the existing leading-moment bound with all weights at least two.

Put \(p=|P|\), \(h=c-p\), and \(E=\sigma-\sum P\). Necessarily \(p\le c\). If \(h=0\), it is necessary and sufficient for this fixed ordinary support that \(E=0\) and \(W_1(P)=N\). If \(h\ge1\), put
\[
 D=E-hk-\binom h2.
\]
A negative \(D\) is impossible. For \(D\ge0\), let \(F_{\rm bal}\) be the balanced \(h\)-tuple starting at \(k\) with excess \(D\), and let
\[
 F_{\rm cmp}=\{k,k+1,\ldots,k+h-2,k+h-1+D\}.
\]
The one-barrier extremum theorem gives the exact necessary interval
\[
 \boxed{\quad W_1(P\cup F_{\rm bal})\le N
                    \le W_1(P\cup F_{\rm cmp}) .\quad}
\]
For \(h=1\) the interval has a single value. For \(h\ge2\), equality at either endpoint determines the entire ordinary support. If an independent upper exponent bound is available, replace the compressed tuple by the saturated two-barrier tuple to strengthen the upper endpoint.

In the registered narrow residual the canonical indices lie in \([r,2r]\), \(r\ge1\). Therefore the exceptional **exponents** lie in
\([R,2R-1]\) with \(R=r+1\). Section 1 also gives exact exceptional-moment bounds for every fixed exceptional cardinality and exponent sum in this window. The cardinalities \(c,n\), the indices, and the exponents are distinct parameters throughout.

These enclosures can reject a whole unresolved ordinary tail at once. A surviving interval is only a necessary condition; it does not certify that an actual tail exists. Neither registered residual is claimed complete here.

## 4. Reproduction

Run:

    node verify_bounded_moment_extrema.cjs

The independent reference forms all elementary coefficients by direct multiplication, using exact BigInt arithmetic after a common dyadic scaling. It checks all nonempty subsets of \(1,\ldots,14\), every allowed lower and upper barrier, and both signs of the dyadic exponent. It also checks adjoined prefixes and one-sided sum constraints.

The resulting receipt records:

* 65,399 fixed-sum window fixtures;
* 917,266 simultaneous coefficient inequalities;
* 1,205,052 nontrivial strict comparisons;
* 1,015 endpoint or zero-width fixtures;
* 1,722 adjoined-prefix fixtures;
* 43,026 one-sided sum checks.

Separately, all nonempty subsets of \(1,\ldots,12\), at every prefix cut from 1 through 14, give 57,330 checks of the total-sum extraction and full ordinary-tail envelope. This includes 12,273 zero-tail and 8,178 one-tail cases. The universal proof is the transfer argument above; these finite tests verify the implementation and its endpoints.

[Verifier](verify_bounded_moment_extrema.cjs) · [Exact receipt](bounded-moment-extrema-check.json)
