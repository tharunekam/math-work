# Ordered three-point correlations in the two-fold sumset

Let \(A\) be a strong \(B_3\) set of size \(m\), with repetitions permitted in triple sums. Write \(S=A+A\), including doubles. Work in the integers or in a finite cyclic group where \(A\) is \(B_3\). Reducing an integer set of diameter \(d\) modulo \(M>3d\) preserves the \(B_3\) property.

For a set \(F\), let
\[
 C_F(t,u)=\sum_x 1_F(x)1_F(x+t)1_F(x+t+u),\qquad
 D_F(t,u)=C_F(t,u)-C_F(u,t).
\]

## Exact starts

For distinct \(a,b,c\in A\), put \(t=b-a,\ u=c-b\). The forward chains in \(S\) have precisely the starts \(a+A\). The reverse chains have the single start \(a+b\). In particular,
\[
 C_S(t,u)=m,\qquad C_S(u,t)=1.
\]

To see this, for distinct \(x,y\in A\), consider two pair sums \(s=p+q\) and \(s+y-x=r+w\). Then \(p+q+y=r+w+x\). Triple-sum uniqueness forces \(x\) to occur among \(p,q\). The first pair is therefore \(x+z\) and the next pair is \(y+z\) for some \(z\in A\). Every such \(z\) yields both pair sums. The first forward lag forces the start to be \(a+z\), and \(b+z,c+z\) give the remaining two terms. For the reverse order the start is \(b+z\) and the middle term \(c+z\) must be \(a+w\). Pair-sum uniqueness and \(a\ne c\) force \(z=a,\ w=c\). The terminal term is \(b+c\). Repeated vertices in any pair are allowed in this argument.

## Orthogonality and an exact finite Fourier identity

For \(m\ge 3\), any nonzero difference of members of \(A\) determines its ordered pair uniquely by the \(B_2\) consequence of \(B_3\). At the lags of the distinct triple above, \(C_A(t,u)=1\) and \(C_A(u,t)=0\). Indeed a reversed chain would have to traverse \(b\) to \(c\) followed by \(a\) to \(b\), forcing \(c=a\). Degenerate triples have \(t=0,\ u=0\), or \(t+u=0\). In all three cases \(D_F(t,u)=0\) for any indicator \(1_F\), by idempotence and translation. Thus \(D_A\) is \(+1\) or \(-1\) at precisely \(2m(m-1)(m-2)\) lag pairs. On that support \(D_S=(m-1)D_A\). This gives
\[
 \sum_{t,u}D_A D_S=2m(m-1)^2(m-2),\qquad
 \sum_{t,u}D_S^2\ge 2m(m-1)^3(m-2).
\]
The residual \(D_S-(m-1)D_A\) vanishes pointwise wherever \(D_A\ne0\).

In \(\mathbb Z/M\), use the unnormalized forward transform with kernel
\(\exp(-2\pi i kx/M)\), and set
\[
 B_F(k,l)=\widehat{1_F}(-k)\,\widehat{1_F}(k-l)\,\widehat{1_F}(l).
\]
Changing variables to \(x,y=x+t,z=x+t+u\) shows that \(B_F\) is the two-dimensional transform of \(C_F\). Swapping \(k,l\) conjugates \(B_F\). Applying Parseval to \(D_A,D_S\) gives the exact orientation identity
\[
 M^{-2}\sum_{k,l}\operatorname{Im}B_A(k,l)\operatorname{Im}B_S(k,l)
   =\tfrac12 m(m-1)^2(m-2).
\]
Here \(2\widehat{1_S}(k)=\widehat{1_A}(k)^2+\widehat{1_A}(2k)\) by unique representation of unordered pair sums.

Any set \(E\) of frequency pairs contributes at most
\[
 |E|M^{-2}m^3\bigl(m(m+1)/2\bigr)^3
\]
in absolute value to the normalized sum. For \(M\asymp m^3\) the complementary frequencies carry the leading term whenever \(|E|=o(m)\). Turning this forced correlation into an upper bound for \(m^3/M\) requires an additional estimate.

## Verification scope

The companion Lean file proves the individual ordered-chain identities over integer lags using the fleet's \(B_3\) predicate on finite sets of naturals. Its checker run records its formal verification status separately. The Fourier and energy formulas above have a direct finite-sum proof. Exhaustive integer checks over all 600 \(B_3\) subsets of \(\{0,\ldots,15\}\) with three through five points verified 6,588 oriented triples. Three independently recomputed discrete Fourier examples and their exact counts appear with the experiment.
