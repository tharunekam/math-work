# An exact double pole at the square board's second resonance

Use the square-board parameter \(t=k(k-2)(u-1)\) and the unregularized terminal sum \(S_k(t)=\sum_d p^{(k)}_{1,d}(t)\), with the array and normalization of SQUARE_LIMITING_ZERO.md. For every \(k\ge4\), set \(t_{2,k}=2(k-2)/(k-3)\). The two denominator factors associated to \((s,d)=(2,1),(1,2)\) produce a genuine pole of order two. Its leading Laurent coefficient is
\[
 \lim_{t\to t_{2,k}}(t_{2,k}-t)^2 S_k(t)
  =\frac{4(k-2)^3(k-1)^2}{k(k-3)^4}
   \left(\frac{(k-3)(k-2)}{(k-1)k}\right)^{k-3}>0.
\]
It tends to \(4e^{-4}\). The matching rational transform differs from \(S_k\) by a factor analytic and nonzero at this point. In the original normalized coordinate the pole is at \(u=1+2/[k(k-3)]\).

The limiting function \(H\) of the first-root theorem extends meromorphically to \(|t|<9/4\), with \((2-t)^2 H(t)\) analytic there and
\[
 \lim_{t\to2}(2-t)^2H(t)=-4e^{-4}.
\]
This is a statement about analytic continuation outside the original first-root disk. Both the finite and limiting double poles are proved directly.

## Finite sizes

A state can be singular only when \(t=ds(k-2)/(k-s-d)\) with \(s+d<k\). At \(t=t_{2,k}\) this forces \((s,d)=(2,1)\) or \((1,2)\): if \(sd\ge3\) and \(s+d\ge4\), the candidate is strictly larger; \((1,1)\) gives \(t=1\). Thus every state in rows \(s\ge3\) is regular there.

In column one put \(y_s=p^{(k)}_{s,1}(t_{2,k})\) for \(s\ge3\). Substitution into the recurrence gives
\[
 y_s=-\frac{2(k-s)}{(k-1)(s-2)}
       \left(y_{s+1}+\frac{k-s}{k}\right).
\]
Set \(x=-2/(k-1)\). Expanding this finite recurrence down to the boundary gives the input to the first singular state:
\[
 E=y_3+(k-2)/k
   =\frac1k\sum_{j=0}^{k-3}(k-2-j)\binom{k-3}{j}x^j
   =\left(\frac{k-3}{k-1}\right)^{k-3}.
\]
The last equality follows from the binomial theorem and its derivative. For \(\delta=t_{2,k}-t\), let \(\alpha\) denote the coefficient of \(1/\delta\) at \((2,1)\). Its denominator is \((k-3)\delta/(k-2)\), so \(\alpha=-2[(k-2)/(k-3)]^2 E\).

There are two incoming paths to the second singular state. The first-order coefficients at \((1,1)\) and \((2,2)\) are \(2\alpha\) and \(-(k-3)\alpha/k\), because their respective denominators at the pole are \(-t_{2,k}/2\) and \(t_{2,k}\). The incoming coefficient at \((1,2)\), including the last-row weight \((k-2)/k\), is \((k-1)\alpha/k\). Its denominator is \((k-3)\delta/(k-1)\), so its second-order coefficient is
\[
 \beta=-t_{2,k}\frac{(k-1)^2}{k(k-3)}\alpha.
\]
For \(d\ge3\) row two carries at most a simple pole. In row one the coefficient ratio from \(d-1\) to \(d\) for the double singularity is \(-2(k-d)/[k(d-2)]\). The total multiplier is \(\sum_{j=0}^{k-3}\binom{k-3}{j}(-2/k)^j=(1-2/k)^{k-3}\). Multiplying by \(\beta\) gives the displayed finite formula. Its limit follows from the two binomial factors converging to \(e^{-2}\) each.

## Meromorphic continuation of the limiting recurrence

For \(s\ge3\) and \(d\ge1\) the limiting equation is
\[
 (sd-t)p_{s,d}=-t(p_{s+1,d}+p_{s,d-1}),\qquad p_{s,0}=1.
\]
On \(|t|\le R=9/4\) its denominator is bounded below by \(sd-R\). The envelope \(q_{s,d}=(12/(s-11/4))^d/d!\) is inductive. Its predecessor ratios sum to
\[
  \left(\frac{s-11/4}{s+1-11/4}\right)^d+\frac{d(s-11/4)}{12}\le sd/R-1.
\]
For \(s=3,d=1\) the left side is \(1/5+1/48<1/3\). For \(s=4,d=1\) it is \(5/9+5/48<7/9\). In all other cases one can replace the first term by one, since \(d(4s/9-(s-11/4)/12)\ge2\) for \(s\ge5\) and for \(s\ge3,d\ge2\).

Construct first the solution truncated at row \(s=T\), with \(p_{T+1,d}=0\) for \(d>0\). These finite recursions are analytic on the closed disk and obey the stated bound. For fixed \(s,d\), each Taylor coefficient stabilizes once \(T>s+r\) because order \(r\) sees only a depth-\(r\) precursor set. Cauchy's bound gives uniform convergence on smaller disks. The resulting functions are analytic on \(|t|<9/4\) and coincide on the original disk with the previously constructed coefficients, with the removable singularities understood by continuation.

For row two set \(b_d=(2-t)p_{2,d}\). Then \(b_0=2-t\), \(b_1=-t(p_{3,1}+1)\), and
\[
 (2d-t)b_d=-t((2-t)p_{3,d}+b_{d-1})\quad(d\ge2).
\]
For row one set \(J_d=(1-t)(2-t)^2 p_{1,d}\). We have \(J_0=(1-t)(2-t)^2\),
\[
 J_1=-t(2-t)(b_1+2-t),\qquad
 J_2=-t((1-t)b_2+J_1/(2-t)),
\]
where the quotient is explicitly analytic by the displayed formula for \(J_1\). The later equations are
\[
 (d-t)J_d=-t((1-t)(2-t)b_d+J_{d-1})\quad(d\ge3).
\]
All denominators displayed in these regularized recursions stay nonzero in \(|t|<9/4\).

The sum \(J=\sum_{d\ge0}J_d\) converges locally uniformly there. Indeed on each smaller closed disk \(p_{3,d}\) is bounded by \(48^d/d!\), and both later recursions have multipliers \(O(1/d)\), uniformly in \(t\). More explicitly, a bound \(z_d\le (K/d)(A B^d/d!+z_{d-1})\) implies \(z_d=O(C^d/d!)\) for any \(C>\max(B,K)\). Multiply the inequality by \(d!/C^d\) and sum the resulting contracting geometric recurrence. Applying this observation first to the row-two norms and then to the final row proves the assertion. On the original disk the construction agrees with \((2-t)^2 H\) by the common Taylor recurrence at zero.

## Value at the resonant point

At \(t=2\), put \(y_s=p_{s,1}(2)\) for \(s\ge3\). The equation \((s-2)y_s=-2(1+y_{s+1})\) yields
\[
 1+y_3=\sum_{j\ge0}(-2)^j/j!=e^{-2}.
\]
The truncation remainder tends to zero by the envelope on row \(s\ge3\). Consequently \(b_1(2)=-2e^{-2}\), \(b_2(2)=-b_1(2)\), and \((J_1/(2-t))(2)=-2b_1(2)\). The displayed formula gives \(J_2(2)=-4e^{-2}\), while \(J_0(2)=J_1(2)=0\). For every \(d\ge3\), \((d-2)J_d(2)=-2J_{d-1}(2)\). Summing the absolutely convergent factorial series yields \(J(2)=-4e^{-4}\). In particular the limiting pole has order exactly two.

The companion rational program propagates Laurent orders on the original finite recurrence at its exact resonant point. It checks the closed coefficient formula on the square sizes 4 through 80, and independently rederives the same coefficients in the original matching array \(L_{ij}\) before queue normalization.
