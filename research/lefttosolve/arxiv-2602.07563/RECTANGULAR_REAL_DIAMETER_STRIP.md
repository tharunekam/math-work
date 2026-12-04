# A uniform horizontal strip across the natural disk for all \(m,n\ge2k\)

There is an absolute \(r>0\) such that if \(m,n\ge2k,\ k\ge2\), the literal size-\(k\) matching transform has no zero in
\[
                     |u|<1,\qquad |\Im u|<r,\qquad u=kz/(mn). \tag{1}
\]
The width is independent of both aspect ratios and of rank. The strip runs along the whole real diameter; the theorem leaves complex points outside the strip unresolved.

By symmetry take \(M=m/k\ge N=n/k\ge2\). The uniformly nonsaturated linear theorem (25c854c185c92e8b68b18bece895e2db3ba475c0) covers the entire disk for \(M\ge C_1\). We may henceforth keep \(M,N\) in the fixed compact triangle \(2\le N\le M\le C_1\). The interval expansion b72de1774a7283a02d337137754112b9121e8161 gives one strictly positive origin radius on that triangle. The nonsaturated cutoff theorem 9992d3f9a76e89c8fded8b7506fc6c3201fcaf32 gives one strictly positive physical cap at \(u=1\). It suffices to give uniform complex neighborhoods of the remaining compact portions of the real segment.

## Negative real references

Use the exact positive interval and horizon expansion and its two-species conditional comparison in DENSE_NEGATIVE_REAL_TUBE.md (efbc5a810bd525ff846aa1b4184178cf853e0a4f). For \(u_0<0\), the real interval activities remain positive because \(w_l=MN/(N-1+l/k)\) decreases, including the terminal value zero. The real horizon rate in its proof is
\[
        q_l=\frac {k(M-x)}{1+|u_0|MN/(N-1+x)},\qquad x=l/k .
\]
At each fixed \(0\le x\le1\), \(1/q_l\) is nonincreasing in both \(M,N\) and nondecreasing in \(|u_0|\). Indeed the \(M\) derivative of \([1+c M]/(M-x)\) has numerator \(-1-cx\), and \(N/(N-1+x)\) decreases in \(N\). Hence \(\sum_l l/q_l^2\) at any \(u_0\in[-1,0)\) is bounded by its exact finite-\(k\) value at \(M=N=2,u_0=-1\). That value tends to \(41/9-(43/27)\log2<7/2\). The other bounds used in the induction, \(\sum_l q_l^{-1}\) and \(\max_l l/q_l\), are likewise uniform. On compact negative subintervals the relative log activity perturbation is bounded uniformly, since successive \(K\)-differences factor as \(u\) times the adjacent \(w\)-difference divided by the two nonzero denominators. The corresponding relative rate bound is uniform on the compact aspect triangle. Thus the exact same label oscillation and horizon Lipschitz induction applies with its strict feedback gain below one. The origin radius supplies the end of this argument at zero.

## Rescaled reverse integral for positive real references

Define
\[
 h=(N-1)^{-1}\in(0,1],\qquad \tau=1/M\le h/(1+h),\qquad
 p=(1+h)u-h,\qquad v=p+h=(1+h)u>0 .
\]
Scale the original real U and V coordinates of the exchangeable reverse integral by \(N-1\), and similarly scale the common cutoff to \(T\). Up to positive constants and a power of \(v\) regular at every positive reference, the transform is the integral of \(e^{-kT}Z(T)\), with
\[
 Z(T)=\int \exp\left[p\sum U_i-v\sum V_i+
           \tau\sum l_i+\frac{\tau h}{k}\sum_{ij}\min(U_i,l_j)\right]dU\,dV,
 \qquad 0\le U_i\le T,\quad V_i\ge0,\quad l_i=\min(U_i,V_i).
\]
This follows directly from the physical reverse reward \([(n-k)\sum l_i+\sum_{ij}\min(U_i,l_j)]/m\) before scaling, and from the cutoff weight \(e^{-(n-k)T_{\rm old}}\). The real reward lies between \(\tau\sum l_i\) and \(\tau(1+h)\sum l_i\), with \(\tau(1+h)\le h\).

For a constant one-label reward \(\rho\), define
\[
 \phi_{p,h,\rho}(s)=e^{ps}\left(1+\rho\int_0^s e^{-(p+h-\rho)x}dx\right),
 \qquad M_{p,h,\rho}(T)=\int_0^T\phi_{p,h,\rho}(s)\,ds .
\]
The corresponding normalized integral is \(M^k\) after multiplying \(Z\) by \(v^k\); this uses the unit-mass exponential V law. For all eligible parameters the upper one-label density is bounded by
\[
                  \Phi_p(s)= e^{ps}+\int_0^s e^{px}dx, \tag{2}
\]
using \(\rho=\tau(1+h)\le h\le1\). For the lower density we may always use \(e^{ps}\); when \(\tau\ge r_0\), we may use \(\phi_{p,1,r_0}\), since decreasing \(h\) and increasing \(\rho\) only improve that lower bound. Every comparison density here is increasing in \(p\), because \(p\) multiplies \(s-x\ge0\) in the second integral.

The conditional complex spin induction of b8ca5c99336c64e607b9063956d2c9046c4c838f has reference feedback at most \(\tau h T/2\). The fixed-exterior pair field is \((\tau h T/k)[\min(s_i,l_j')+\min(l_i',s_j)]\) in normalized coordinates. Its difference has oscillation at most \(2\tau h T/k\); the Grüss factor is \(1/4\). Thus any cutoff interval with upper endpoint \(A\) and \(\tau h A/2<1\) with fixed slack meets the induction criterion. The one-site perturbations are uniformly bounded on positive compact \(v,T\) ranges. The log-concave cube curvature lemma of 29e02fa19e552911984bffb5b3890419150c4ede applies: the real joint exponent is concave and \(\log\int e^{\text{exponent}}dV\) is uniformly Lipschitz in each \(U\) coordinate on these ranges.

## Cutoff ranges through \(p=1/2\)

When \(p\le0\), the upper density (2) is at most \(1+s\), and \(p\ge-h\ge-1\) puts the lower density above \(e^{-s}\). The upper tails of \(e^{-T}(T+T^2/2)\) outside \([1/10,399/100]\) lie strictly below \(e^{-1}(1-e^{-1})\), the lower reference at \(T=1\). The upper exponent is strictly decreasing with uniformly negative slope beyond the upper endpoint. This is the low-\(p\) argument of baf5c27facfa4687d0d216f77de4fe10b02ddcf4, now with dimension-independent comparison. The feedback is at most \(3.99/4<1\).

For \(0\le p\le1/2\), the following fixed cases cover every allowed \(\tau,h\). Here \(H\) is a lower comparison point and \(r_0\) the lower one-label reward in \(\phi_{p,1,r_0}\).
\[
\begin{array}{c|c|c|c|c}
 \text{range}& A&H&r_0&\tau h A/2\\ \hline
 \tau h\le39/100 &5&8/5&0&\le0.975\\
 \tau h\ge39/100 &39/10&9/5&39/100&\le0.975
\end{array}
\]
In the second line \(\tau\ge39/100\) since \(h\le1\). In both cases \(a=1/10\) is a lower cutoff. The independent exact scalar checker check_rectangular_diameter.py, Git blob 58082989962324cd39919399eaa63e743d9e21d9, verifies
\[
 \begin{split}
  e^{-A}\int_0^A\Phi_p(s)ds&<0.99e^{-H}M_{p,1,r_0}(H),\\
  \Phi_p(A)&<0.85\int_0^A\Phi_p(s)ds,\qquad
  a\Phi_p(a)<\tfrac12 e^{-H}M_{p,1,r_0}(H).
 \end{split}
\]
The computation covers 100 rational bins of width \(1/200\) in \(p\) in each row. It uses the upper endpoint for the upper density/mass and the lower endpoint for the lower density/mass, evaluates the integrals as elementary exponentials, and encloses the latter by exact rational Taylor intervals with geometric tails. For \(T\ge A\),
\(\Phi'_p/\Phi_p\le p/(1-e^{-pT})\le(1/2)/(1-e^{-A/2})<0.6\), using \(\Phi_p=1+(p+1)\int_0^T e^{px}dx\). Hence \(0.9\int_0^T\Phi_p-\Phi_p(T)\) stays positive, proving strict exponential decay of \(e^{-T}\int_0^T\Phi_p\) beyond the upper cutoff. The lower-tail bound holds for \(T\le a\) since \(\Phi_p\) is increasing there. In particular the real maximum is separated from both ends with a uniform margin. The exact checker passed all 200 bins and both tail bounds.

## Higher \(p\) and the disk strip

When \(p>1/2\), no upper cutoff constraint is needed in the conditional contraction. In the real system with any admissible frozen exterior fields, the marginal U density after division by \(e^{pU}\) is nondecreasing. The marginal V density multiplied by \(e^{(v-\tau(1+h))V}\) is nonincreasing because the total V slope of the reward is at most \(\tau(1+h)\). Thus \(\mathbb E(T-U)\le1/p\), \(\mathbb E l_i\le\mathbb E V_i\le1/(v-\tau(1+h))\le1/p\). As in baf5c27f, both \(T-U\) and \(l_i\) have log-concave survivals under these marginals; restricting by their threshold amounts to imposing affine inequalities on the full log-concave integral. The standard-deviation bound by the mean for a log-concave survival yields \(\operatorname{sd} U_i,\operatorname{sd} l_i\le1/p\). A frozen pair difference at another site now has standard deviation at most \(2\tau h/(kp)\) by the two 1-Lipschitz min differences. The sharpened complex covariance estimate with factor \(\operatorname{sd}(f)/2\) gives total feedback \(\tau h/p\le1/(2p)<1\), up to a factor tending to one with the log-likelihood perturbation. The normalized upper density (2) grows at most as \(C_p e^{pT}\), so \(p<1\) ensures strict large-\(T\) loss at a sufficiently large cutoff; the small-\(T\) loss is automatic. Compact neighborhoods of any such reference can use the same bounds.

In every case the exact conditional partition is nonzero in a fixed complex neighborhood of its real cutoff interval and spectral reference, via the indicated frozen-field induction. Strong cube concavity supplies a nondegenerate real saddle; the bounded analytic derivatives give the shifted complex saddle with nonzero Gaussian leading term as in b8ca5c99. The discarded tails are strictly smaller at the real reference and remain so for sufficiently small complex perturbations by \(|Z(T,p)|\le Z(T,\Re p)\); the normalizing powers of \(v\) cost only \(\exp(O(k|\Delta p|))\) near each positive reference. All estimates with strict slack hold on neighborhoods in the real aspect parameters. Thus compactness yields a finite cover of the remaining real aspect/spectral parameter set, including the boundary \(p=1/2\) from the preceding two cutoff cases. One may also enlarge the two split conditions slightly at their shared \(\tau h=0.39\) boundary, using the strict scalar and feedback margins. The first-pole physical cap and origin disk already handle fixed neighborhoods of \(u=1,0\), respectively.

For finitely many remaining small ranks there are only finitely many integer boards in the compact aspect triangle; their transforms are positive on the real interior. The existing first-pole cap handles the physical endpoint uniformly. A final shrinkage gives (1) for every rank. In particular the argument combines actual off-axis neighborhoods along both diameters, rather than relying on positivity for real parameters alone.
