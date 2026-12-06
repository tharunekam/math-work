# Exponential growth of the support of every moving collision profile

Let \(W_1=W_3\) be an exact Laurent polynomial identity of the [adjacent factorial-moment problem](ThreeMovingMarks.md). Its coefficients are the positive dyadic weights at an actual point with distinct positive exponents on each side. Let \(r>0\) be the rank of its lattice of velocities, and let \(m,n\) be the counts of moving ordinary and exceptional marks respectively. Fixed marks, either sign of every velocity, and all ambient dimensions are allowed. Then
\[
 \boxed{2^{r+1}\le\min(m+1,n+3).}
\]
In particular the dimension is at most \(\lfloor\log_2(n+3)\rfloor-1\), independently of the ordinary cardinality. The bound applies to every affine family obtained from the integer-cluster decomposition at an actual collision. An isolated numerical collision need not possess a positive-dimensional family.

### The smaller endpoint count is a power of two

Apply any rational linear functional to the velocities, and clear its denominator. Absorb every velocity evaluating to zero into the fixed ordinary and exceptional sets \(C,B\). Let \(k,j\) count ordinary and exceptional positive velocities, and \(l,h\) the negative ones. The highest Laurent coefficient gives, with \(o(a)=a/2^{v_2(a)}\),
\[
  o(k!)W_{k+1}(C)=o((j+2)!)W_{j+3}(B).
\]
Both moments are odd. If \(k<j+2\), any odd prime dividing \(k+1\) divides the right factorial more often than the left factorial, while \(W_{k+1}(C)\equiv1\) modulo that prime. Hence \(k+1\) is a power of two, including 1. If \(k>j+2\), the same reasoning with an odd divisor of \(j+3\) forces \(j+3\) to be a power of two.

It remains to rule out \(k=j+2\) even when velocities of both signs are present. The top equality would force \(W_{j+3}(C)=W_{j+3}(B)\), so \(C=B\) by [fixed-order injectivity](FourPositiveHeights.md). If all velocities are positive, this case is already excluded there using the bottom singleton and top reciprocal coefficients. If there is no positive exceptional velocity, there is no positive ordinary one either, by equality of the degree supports. Thus it suffices to treat \(j,h,k,l\ge1\).

The bottom endpoint gives \(o(l!)W_{l+1}(B)=o((h+2)!)W_{h+3}(B)\).
When \(B\ne\varnothing\), the function \(o(t!)W_{t+1}(B)\) increases strictly in \(t\), so \(l=h+2\). The top and bottom full coefficients then say that the total ordinary moving exponent sum is two below the exceptional one. At the original point, the ratio of the full ordinary leading monomial to the exceptional leading monomial is
\[
 (|B|+j+h+4)(|B|+j+h+3)/2>2.
\]
The exceptional normalized correction is strictly below 2 for distinct positive marks, and the ordinary correction is at least 1, contradicting equality.

When \(B=\varnothing\), equality of the two odd factorials at the bottom implies \(l\ge h+1\). Indeed \(l\le h\) would leave an odd factor greater than one between \(l+1\) and \(h+2\). Multiplying the original top and bottom equalities, with their actual powers of two retained, gives the ratio of the full leading monomials
\[
 \frac{(j+2+l)!(h+2)!}{2(j+h+2)!\,l!}
 \ \ge\ \frac{(j+h+3)(h+2)}2>2 .
\]
Here the expression increases with \(l\). This again contradicts the leading bounds. Consequently **every oriented face satisfies**
\[
 k+1\ne j+3,\qquad \min(k+1,j+3)\text{ is a power of two}.
\]
This holds even at a face where some or all marks become fixed.

### A sequence of faces with doubling counts

The Newton polytope on each side is the Minkowski sum of its segments \([0,v]\): every subset occurs with positive coefficient, including the empty subset. Thus the two zonotopes coincide. Each nonzero generator line is an edge direction. Expose the segment by choosing a functional annihilating precisely that line among the finitely many generator lines; in rank one take the zero functional. Conversely a one-dimensional exposed face is a translate of the sum of exactly the annihilated generator segments, so all its nonzero summands have the edge's direction. The two sides therefore have identical sets of unoriented generator lines.

Choose \(r\) independent such lines and lattice representatives \(v_1,\ldots,v_r\); take a rational dual basis \(\phi_1,\ldots,\phi_r\). Beginning at zero, obtain \(w_i=w_{i-1}\pm\epsilon_i\phi_i\) with \(\epsilon_i>0\) rational small enough to preserve every previously nonzero sign. The future basis lines are still annihilated, while the line of \(v_i\) becomes nonzero on both sides. Counts \(k,j\) of positive marks cannot decrease. At a given stage the smaller of \(k+1,j+3\) is unique. Choose the sign of the perturbation so that at least one new mark on the side giving this smaller number is positive. Its count strictly increases, and the other count was already strictly larger. The new minimum therefore strictly increases and, being a power of two, at least doubles.

The first nonzero projection gives a stronger start. In a one-sided projection, at least four exceptional marks move by the [one-, two- and three-mark exclusions](ThreeMovingMarks.md). Four or more positive marks give at least five distinct subset degrees, hence require at least three ordinary marks. Choose the positive orientation. In a mixed projection each exceptional sign contains at least two marks by the singleton-sign exclusion in the same reference. A positive ordinary count \(k=1\) cannot match \(j\ge2\). The smallest 2-adic valuation among all positive-degree coefficients on each side is the least actual exponent of a positive mark: its singleton is the unique term of that valuation, because every other positive-degree term includes a positive mark and all additional offsets are positive. At the top, the single ordinary mark would therefore have that same minimum valuation, but the exceptional top term includes all \(j\) positive weights and has strictly larger valuation. Also \(k=2\) is impossible since then \(k<j+2\) and \(k+1=3\). Thus either orientation of a mixed projection has \(k\ge3\) and \(j\ge1\). In all cases the first minimum is at least 4. After the remaining \(r-1\) perturbations it is at least \(2^{r+1}\), which proves the bound.

### Consequences for numerical supports

For fixed ordinary and exceptional cardinalities, the [integer cluster decomposition](FourPositiveHeights.md) puts all actual collisions into finitely many rational affine spaces. In each space the common kernel of the individual mark-coordinate functionals is zero, since these are the original coordinates. Thus its dimension is precisely the rank of the velocity vectors. When only exceptional positions are counted, fixing independent exceptional coordinates bounds all possibilities because ordinary and exceptional velocities span the same lattice. For \(n\) exceptional elements, the number of possible exceptional supports up to height \(X\) is \(O_{m,n}(X^{\max(0,\lfloor\log_2(n+3)\rfloor-1)})\). This count assumes a fixed ordinary cardinality but has no separation requirement.

The earlier [arbitrary ordinary-cardinality estimate for remote supports](EvenEndpoints.md) uses at most \(\exp(O_{B,K}(s2^{Ks}+s\log(s+2)))\) profiles for \(s\) exceptional positions in \([H,KH]\) above a fixed base \(B\), with \(K\ge2\) fixed. Its dimension factor can now be replaced by \(d_s=\max(0,\lfloor\log_2(s+3)\rfloor-1)\). The proportion of such supports which can match any finite ordinary support is bounded by
\[
 H^{-s+\min(s,d_s)}\exp(O_{B,K}(s2^{Ks}+s\log(s+2))).
\]
For a designated adjacent pair replace the ambient \(s\) outside the floor by \(s-1\). If \(s\le(1/K-\varepsilon)\log_2\log H\), the multiplicative factor is \(H^{o(1)}\) uniformly. These results constrain profiles and possible numerical exceptions; neither gives a proof of the entire registered H1.

The exact executable replays 86,488 endpoint prime obstructions, 3,240 mixed saturated-endpoint cases and 1,255 examples of equal zonotopes with different generators, including both choices of sign in the successive perturbations. The equal-zonotope examples test the conditional argument or exhibit its violated endpoint condition. They are not asserted to be moment collisions. [Source](verify-logarithmic-rank.cjs) · [Results](logarithmic-rank-check.json)
