# A connected interior tube through the pivot on every \(2k\)-by-\(2k\) board

There exists an absolute \(r>0\) such that the literal exponential matching transform on \(m=n=2k\) is nonzero whenever
\[
                         \operatorname{dist}(u,[1/2,3/4])<r. \tag{1}
\]
The same radius works for all ranks. In particular the neighborhood at \(u=3/4\) lies well inside the natural disk and does not rely on first-pole scaling. The proof uses the Dobrushin and scalar-saddle argument of DENSE_INTERIOR_FIXED_DISK.md (b8ca5c99336c64e607b9063956d2c9046c4c838f) and its convex-marginal prerequisite DENSE_INTERIOR_VARIANCE_TUBE.md (29e02fa19e552911984bffb5b3890419150c4ede). The new estimates keep the entire real segment in one subcritical conditional-interaction regime. The GEM pivot formula in the separate transport note is an independent identity.

## Uniform cutoff tails across the whole segment

Write \(v=2u\), and use the exact conditional integral \(Z(T,v)\) of the cited manuscripts. Its real pair/one-body reward satisfies
\[
             \tfrac12\sum_i \min(U_i,V_i)\le R\le\sum_i\min(U_i,V_i).
\]
For \(r_0=1/2\) or \(1\), put
\[
 \phi_{r_0,v}(s)=e^{(v-1)s}
      \left[1+r_0\int_0^s e^{(r_0-v)x}dx\right],\qquad
 M_{r_0,v}(T)=\int_0^T\phi_{r_0,v}(s)\,ds.
\]
Integrating each independent V coordinate exactly gives
\[
   v^{-k} M_{1/2,v}(T)^k\le Z(T,v)\le v^{-k}M_{1,v}(T)^k \qquad (v>0).
\]
Indeed \(v\int_0^\infty e^{-vV+r_0\min(s,V)}dV
=1+r_0\int_0^s e^{(r_0-v)x}dx\). Both \(\phi_{r_0,v}(s)\) and \(M_{r_0,v}(T)\) are increasing in real \(v\) since the integrand in the second summand has a nonnegative coefficient \(s-x\) multiplying \(v\).

Take \(a=1/5,\ H=9/5,\ A=39/10\). The strict ratios for the four bins in \(v\) are as follows; the last column is a uniform bound for every row.
\[
\begin{array}{c|c|c}
 [l,h] & e^{-A}M_{1,h}(A)/(e^{-H}M_{1/2,l}(H))
        & \phi_{1,h}(A)/M_{1,l}(A)\\ \hline
 [1,5/4] &<0.885 &<0.81\\
 [5/4,11/8]&<0.901&<0.81\\
 [11/8,23/16]&<0.910&<0.81\\
 [23/16,3/2]&<0.976&<0.81
\end{array}
\]
Also \(a\phi_{1,3/2}(a)<\tfrac34e^{-H}M_{1/2,1}(H)\). The companion check_interior_tube.py, Git blob 02b0245982bced64eb76d53362ddf9d4f3ef669a, verifies all these inequalities by exact fraction arithmetic. It integrates the two exponentials in \(\phi\) in closed form, treats coincident exponents by their exact limits, and bounds every scalar exponential by its order-60 Taylor sum with an absolute geometric remainder. All comparisons passed.

The last column controls the entire tail past \(A\). Write \(c=v-1\). Since \(\phi_{1,v}=1+v\int_0^T e^{c x}dx\),
\[
  \frac{\phi_{1,v}'(T)}{\phi_{1,v}(T)}
      \le \frac{c}{1-e^{-cT}}
      \le \frac{1/2}{1-e^{-A/2}}<0.59
\]
for \(T\ge A\), \(1\le v\le3/2\), interpreting \(c=0\) by continuity. The middle inequality follows since \(1/\int_0^T e^{-c x}dx\) is nondecreasing in \(c\) and nonincreasing in \(T\). At \(A\), \(0.9 M_{1,v}(A)-\phi_{1,v}(A)>0\); its derivative is positive thereafter by the displayed bound. Thus \(d\log(e^{-T}M_{1,v}(T))/dT\le-0.1\) on the full upper tail. On \(T\le a\), \(\phi_{1,v}\) is increasing in \(T\), so the separate small-\(T\) bound applies directly. A fixed neighborhood of \(H\) preserves a strict lower margin by compactness. There is consequently a uniform exponential loss on the two discarded tails relative to the maximum of the real middle integrand, including after a sufficiently small complex perturbation of \(v\). For the latter statement, \(|Z(T,v)|\le Z(T,\Re v)\); the strict compact endpoint margins extend to a slightly larger real interval and the upper-tail derivative inequality remains strict. Normalizing \(v^{-k}\) versus \((\Re v)^{-k}\) costs at most \(e^{O(k|\Delta v|)}\) relative to the chosen real reference, absorbed by the fixed margins.

## Conditional nonvanishing and saddle

On \(a\le T\le A\) the reference real conditional law at each \(1\le v\le3/2\) has the same pair interaction \(T[\min(s_i,l_j)+\min(l_i,s_j)]/(2k)\). Only the bounded one-site log weight varies with \(v\). Hence the complex single-site frozen-field induction of b8ca5c99 applies uniformly with contraction \(T/4\le39/40<1\); choose its fixed oscillation and then its perturbation radii for that strict constant. The cube Prékopa argument from 29e02fa1 likewise applies throughout the real interval: the exponent remains concave jointly in \((U,V)\), and its coordinate-log Lipschitz bound \(|v-1|+3/2\) stays bounded. Thus \(k^{-1}\log Z(T,v)-T\) has uniform real strict concavity in \(T\), and its fixed positive-order derivatives are uniformly bounded in a fixed complex neighborhood of this compact rectangle. The tail margins keep the maximizer a uniform distance from both endpoints. The same one-dimensional saddle, horizontal complex shift, endpoint connectors and Gaussian estimate as in b8ca5c99 now work with uniform constants along the whole segment. This gives (1) for all sufficiently large \(k\). For finitely many remaining ranks the real transform is positive throughout the compact segment, so a further uniform shrinkage supplies (1) at all ranks.

## Independent review of the two input manuscripts

I find no claim-breaking gap in the cited versions. The conditional-quantile proof of strict cube Prékopa uses a triangular Jacobian; the diagonal ratios are uniformly positive and bounded by the one-coordinate density comparisons. Conditional Cauchy–Schwarz for their difference from one gives the required order-\(k\) midpoint surplus. Iterated one-dimensional substitutions avoid an unproved smoothness assumption on off-diagonal quantile derivatives. The real total-variation influence in the variance argument has row and column sum at most \(4/5\) on its original interval, and the exponential V overshoot can be conditioned out before the covariance estimates.

In the complex argument it is essential that the frozen exterior fields may be arbitrary real probability averages. The interpolation between two boundary spin values remains within that class. Its reference observable is real, so projecting the complex likelihood to the covariance phase permits the sharp real oscillation product bound \(1/4\). The smaller-system log is consistently determined by continuation from its positive reference value; differentiating along the frozen-field interpolation introduces no branch jump. The perturbation of each pair contributes \(O(\delta/k)\) and the sum of its reference oscillations gives exactly \(T/4\), including both directed minima. The integrated new one-site factor is nonzero after subtracting a constant from its relative log. The two-site total-variation bound follows by a further conditional marginal, sufficient for the derivative estimates. The real curvature and complex neighborhood bounds yield a uniformly nonzero Gaussian leading term. This review checks the ordinary argument and (1), without a claim to the full complex disk.
