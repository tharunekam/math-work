# A pole-collision-free formula on the entire saturated real parameter family

Fix an integer \(k\ge3\), write \(m=k+a\), and allow **every real surplus \(a\ge0\)**. This includes fractional surpluses \(0<a<1\), where the usual order of the second pole changes and several possible collisions prevent a direct use of the two-simple-pole proof. Let \(P(u)\) be the algebraic continuation of the cleared normalized numerator in \(u=z/m\), \(P(0)=1\). Write
\[
 u_1=1+\frac{a}{m(k-1)},\qquad L=1+\frac{a+1}{m(k-2)}.
\]
Then \(P(u_1)>0\), \(P(L)<0\), and the first positive real numerator zero lies strictly between these two endpoints. The stronger assertion about the identities of the first two residual poles applies when \(a\ge1\), as in [the integer-board theorem](SATURATED_FIRST_ZERO.md). For \(0<a<1\), this statement about the **cleared numerator** is valid even if other denominator poles intervene.

## Exact value at the right endpoint

For positive pending count put \(\lambda_{s,b}=1+s(a+b)/[m(k-s-b)]\), \(s\ge1,b\ge0,s+b<k\). Let
\[
Q_+(L)=\prod_{\substack{s,b\ge1,\ s+b<k\\(s,b)\ne(1,1)}}(1-L/\lambda_{s,b}).
\]
All these factors are strictly positive, also at \(a=0\). Define
\[
c=\frac{1+a(k-1)}{(k-1)(a+1)},\qquad
x=\frac{k(a+1)}{1+a(k-1)},\qquad \beta=2-x,\qquad
w_\ell=c^\ell\frac{(\beta)^{\overline\ell}}{\ell!}.
\]
Here the superscript denotes the rising factorial, with \(w_0=1\). The original normalized numerator has the exact evaluation
\[
\boxed{\displaystyle
P(L)=\left(1-\frac{L}{u_1}\right)
\frac{k!}{(mk)^{k-1}}(k-1)^{k-3}Q_+(L)
\sum_{\ell=0}^{k-2}(m-1-\ell)w_\ell .} \tag{1}
\]

First suppose \(a>1\). At \(u=L\), write \(g_s=cs(s-x)/(s-1)^2\) for the one-deficit ratio in (3)–(6) of [SATURATED_FIRST_ZERO.md](SATURATED_FIRST_ZERO.md). Then \(\prod_{j=2}^{s-1}g_j=(s-1)w_{s-2}\). To convert the normalized Laurent coefficient of the residual transform to \(P(L)\), multiply by the normalized remaining denominator factors. All factors with \(b\ge1\) give \(Q_+(L)\), and the \(s=1,b=0\) factor gives \(1-L/u_1\). Each of the other \(b=0\) factors cancels a corresponding divisor of the full-count path weight \(W\), since \(D_{s,k-s}=k(1-L/\lambda_{s,0})\) for \(2\le s\le k-1\) and \(D_{k,0}=k\). The surviving product equals
\[
\prod_{s=2}^k\frac{s(s-1)}{mk}\left(\frac{s-1}{s}\right)^{k-s}
  =\frac{k!}{(mk)^{k-1}} .
\]
Substitution gives (1). For fixed \(k\) both sides of (1) are rational functions of \(a\), and the displayed denominators are nonzero throughout \(a\ge0\). Equality on \(a>1\) proves the identity for all \(a\ge0\), including every pole collision, without dividing by a vanished spectral factor.

## The finite weighted sum is positive even at fractional surplus

For \(a>1\) each \(w_\ell\) is positive; at \(a=1\), \(\beta=0\) and only the constant survives. For \(0\le a<1\), put \(b=-\beta=x-2>0\). Here \(0<c<1\) and
\[
 bc=(1-a)(1-c)<1.
\]
The \(w_\ell\) are the Taylor coefficients evaluated at \(c\) of \((1-c)^b\). Every partial sum \(S_j=\sum_{\ell=0}^j w_\ell\) is positive: while the terms alternate their absolute sizes decrease, since for \(\ell<b\) the successive ratio is \(c(b-\ell)/(\ell+1)<1\). Initially \(1-bc>0\). Once the terms no longer alternate, they either vanish, are positive, or are all negative; in the last case the partial sums decrease to the *positive* binomial sum \((1-c)^b\). Partial summation with \(N=k-2\) now gives
\[
 \sum_{\ell=0}^N(m-1-\ell)w_\ell
 =(m-1-N)S_N+\sum_{j=0}^{N-1} S_j>0.
\]
Thus (1) is strictly negative everywhere stated.

For \(a>0\) the initial residual law is positive on the real line below its first pole \(u_1\), finite and positive at \(u=1\), and has a positive simple normalized leading coefficient at \(u_1\). The unique smallest residual pole and these properties follow from the same finite-state transition weights for real \(m>k\); identification with the parameterized recurrence follows by rational identity. So \(P\) has no earlier real positive zero and \(P(u_1)>0\). For \(a=0\), \(u_1=1\) and \(P(1)>0\) with no earlier real positive zero follows from the [square first-pole formula](../SQUARE_FIRST_ZERO.md). The intermediate value theorem applied directly to the polynomial proves the stated bound for all \(a\ge0\).

The [independent checker](check_cleared_endpoint.py) constructs the ordinary normalized recurrence polynomial over the rationals and compares its exact value at \(L\) with (1). It explicitly includes the interior collision surpluses \(a=(k-s)/(s(k-1)-k)\) at which \(x=s\), as well as the square and the surplus-one limit. See [the receipt](CLEARED_ENDPOINT_CHECK.json).
