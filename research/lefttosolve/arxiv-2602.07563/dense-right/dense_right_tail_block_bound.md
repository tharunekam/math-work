# Bounding moderate complex cutoff scales by bin counts

Use the exact ordered-label expression of the balanced physical half-disk proof. The spectral parameter is \(v\), the label contour has differential \(b(r)dr\), \(0\le r\le1\), and \(\tau(r)=\int_0^r b\), \(T=\tau(1)\). Define the signed ordered time difference \(d_\tau(r,s)=\Re\tau(\max(r,s))-\Re\tau(\min(r,s))\), allowing arbitrary sign of \(\Re b\). For independent uniform real labels the integrand in modulus is
\[
 e^{-k\Re T}\prod_i |b(r_i)\widehat J(r_i)|
 \exp\left[-{1\over2k}\sum_{i<j}d_\tau(r_i,r_j)\right].
\]
Here \(\widehat J'=b[\widehat X-(\widehat X-v)\widehat J]\), \(\widehat J(0)=1\), and \(\widehat X=(1+A_k)/2\) for the empirical survival \(A_k\).

Take any partition into \(m\) intervals \(I_j\), in spatial order. Fix real proportions \(p_j\ge0\) summing to one, and put \(P_j=\sum_{l<j}p_l\),
\[
 x_j^+=1-P_j/2,\qquad x_j^-=x_j^+-p_j/2,\qquad c_j=x_j^+-p_j/4.
\]
Define continuous profiles \(J_c(0)=1\), \(E(0)=0\), propagated independently of the labels by
\[
 J_c'=b[c_j-(c_j-v)J_c],\qquad E'=-\rho_j E+(p_j/4)|b(1-J_c)|,\qquad
 \rho_j(r)=\min_{x\in\{x_j^-,x_j^+\}}\Re[(x-v)b(r)].
\]
For any configuration with bin masses \(p_j\), \(\widehat X\in[x_j^-,x_j^+]\) almost everywhere in \(I_j\). Variation of constants for \(\widehat J-J_c\) gives \(|\widehat J-J_c|\le E\) on every successive bin, regardless of the sign of \(\rho_j\). On \(I_j\) put
\[
 g_j(r)=|b(r)|(|J_c(r)|+E(r))
              \exp[-(2P_j+p_j-1)\Re\tau(r)/2],
 \qquad
 D_j=\iint_{I_j^2}g_j(r)g_j(s)e^{-p_jd_\tau(r,s)/2}\,dr\,ds .
\]
Then the expected modulus is at most
\[
 \exp[d/4](k+1)^{m-1}\exp\bigl(k\sup_{p\in\Delta_{m-1}} U(p)\bigr),\qquad
 U(p)=-\Re T+\sum_{j:p_j>0}p_j\{\tfrac12\log D_j-\log p_j\},       \tag{1}
\]
where \(d=\max_j \operatorname{osc}_{I_j}\Re\tau\). All profile definitions in (1) depend on the chosen masses. Taking fewer than all feasible integer mass vectors is unnecessary; the single supremum over the closed continuous simplex suffices at every rank. For continuous nonzero \(b\), \(D_j\) stays uniformly positive over the compact simplex since the solution \(J_c\) cannot vanish identically on any interior interval. When \(p_j=0\) use the continuous limit of its summand.

**Proof.** Write \(n_j=kp_j\) for an integer count vector. Each cross-bin pair is already ordered. The time of its later label enters the difference with sign \(+1\), the time of its earlier label with sign \(-1\). Thus the combined cross-bin exponent is the sum of the one-site exponents in the definition of \(g_j\).

Within a bin containing an even \(n_j>0\), each pair occurs in a uniform perfect matching with probability \(1/(n_j-1)\). Jensen bounds the Boltzmann factor by the average over matchings with pair exponent \(-(n_j-1)d_\tau/(2k)\). Replacing this by \(-p_jd_\tau/2\) costs at most \(e^{p_jd/4}\) across its \(n_j/2\) pairs. The resulting within-bin integral is \(D_j^{n_j/2}\). For odd counts select a uniform monomer and uniformly match the rest. Edge probability is \(1/n_j\) when \(n_j>1\), so the pair exponent is already the desired one. The integrated monomer costs at most \(D_j^{1/2}e^{p_jd/4}\), since \(D_j\ge e^{-p_jd/2}(\int_{I_j}g_j)^2\); this inequality covers \(n_j=1\) directly. Empty bins cost one. The product of all correction factors is at most \(e^{d/4}\). Account for allocation of the original labelled samples by the multinomial coefficient \(k!/\prod n_j!\le e^{-k\sum p_j\log p_j}\), using the multinomial probability at its own parameter \(p\). At most \((k+1)^{m-1}\) choices specify the counts. This gives (1).

With \(m=1\) the bound reduces to the comparison against the constant \(X=3/4\) used on the left half disk. Multiple bins retain all cross-bin interactions and reduce the forcing magnitude \(p_j/4\). Indeed if their maximum width is \(\delta\), then \(\int_0^1 p_{j(r)}dr\le\delta\); on any uniformly bounded family of \(b,v\) this bounds \(\sup E\) by a constant times \(\delta\), regardless of the mass distribution. Thus the uncertainty in the pointwise age enclosure tends to zero uniformly with the mesh. The formula is intended for bounded scalar scales away from the saddle. It requires no global absence of empirical age zeros.

The companion floating-point exploration uses trapezoid integration and a local constrained maximizer, so its values are not certificates of the supremum in (1). For example at \(v=1.3+1.52i\), \(z=1.35\) on the continued saddle contour, four bins suggest a log separation of about \(0.0159\); the one-bin estimate has the wrong sign there. Certification requires enclosing all possible masses as well as the spatial, scalar and spectral inputs.

## Rotated component estimates for real empirical perturbations

Let the global reference transport be \(K(r)=\exp[-\int_0^r(c_{j(t)}-v)b(t)\,dt]\). Let \(\eta=\widehat X-c_j\), \(D=\widehat J-J_c\), and let \(S\) be its linearization:
\[
 S(r)=K(r)\int_0^r K(s)^{-1}b(s)(1-J_c(s))\eta(s)ds.
\]
Bound \(|S|\le E_0\) by the same scalar envelope as \(E\), replacing \(\rho_j\) by \(\Re[(c_j-v)b]\). Since
\((D-S)'=-(\widehat X-v)b(D-S)-b\eta S\), the envelope
\(E_2'=-\rho_j E_2+|b|(p_j/4)E_0\), initialized at zero, bounds \(|D-S|\).

Set \(g=K^{-1}b(1-J_c)\). For any fixed nonzero complex number \(q\), define
\[
 a_q(r)=\int_0^r{p_{j(s)}|\Re(\overline q g(s))|\over4|q|^2}\,ds,\qquad
 b_q(r)=\int_0^r{p_{j(s)}|\Im(\overline q g(s))|\over4|q|^2}\,ds.
\]
Since \(\eta\) is real and \(|\eta|\le p_j/4\), the integral in \(S/K\) lies in the rotated rectangle \(q([-a_q,a_q]+i[-b_q,b_q])\). With \(d_q=\overline{J_c}Kq\), it follows that
\[
 |\widehat J|\le\min\left\{|J_c|+E,\ 
 \sqrt{|J_c|^2+2\min_q(a_q|\Re d_q|+b_q|\Im d_q|)
                   +2|J_c|E_2+E^2}\right\}.
\]
This replaces the corresponding age upper bound in \(g_j\). The identity underlying the square root is \(|J_c+D|^2=|J_c|^2+2\Re(\overline{J_c}D)+|D|^2\). No reciprocal of \(J_c\) is used. Intersecting rotated rectangles sharpens the projection even at small numbers of bins.

## Directed two-bin checker

The header dense_right_tail_two_bin.hpp supplies the function right_two_bin_margin(profile,z) after the disk enclosures, elementary exponential/logarithm guards and spatial grid globals used by the physical verifier have been defined. The bins split at \(r=3/8\). Each subinterval of possible first-bin masses is a real interval with dyadic endpoints, initially \([0,1]\). The maximum entropy on it is at the closest point to \(1/2\). Other factors use enclosing disks for the entire interval of masses, including the real scalar endpoints of the stage-count range in every bin. The four directions \(q=1,12+5i,4+3i,5+12i\) have exact integer squared lengths. On a spatial cell of width \(h\), accumulated nonnegative envelopes advance with \(1/(1+\rho h)\ge e^{-\rho h}\) whenever its denominator is positive, and forcing within a cell uses the larger of this factor and one. Propagated on the fixed constant stage \(c_j\), the complex reference age is \(m+(J_{\rm start}-m)e^{-(c_j-v)(\tau-\tau_{\rm start})}\), \(m=c_j/(c_j-v)\). The current routine uses this formula where the denominator excludes zero. When a numerical disk for \(K\) contains zero the algorithm reverts to \(|J_c|+E\).

For the double pair integral, bound \(\int_{\text{cell }i}g_j\le u_i\) and let \(S_i\) bound the integral of \(g_j(t)\exp[-p_j(\Re\tau(r_i)-\Re\tau(t))/2]\) over all preceding cells, where \(r_i\) is the left endpoint of this cell. Set \(a_i=1/(1+h\inf(p_j\Re b/2))\), \(h_i=\max(1,a_i)\). The diagonal contribution is at most \(h_i u_i^2\) and both cross terms cost at most \(2h_i u_i S_i\). Update \(S_{i+1}\le a_i S_i+h_i u_i\). The extra partial-cell factor \(h_i\) handles a signed ordered time difference inside the current cell.

The scalar cutoff, each spatial cell, partial cell times and each mass interval are enclosed continuously. Unsuccessful mass cells are bisected. Failure at the subdivision depth limit never counts as a positive result. The companion dense_right_tail_point.cpp reuses the separately supplied dense_right_pressure_cert.cpp. It connects its pressure trial to the certified physical branch on the imaginary axis by a finite chain of overlapping parameter disks on a horizontal segment, checking containment of pointwise enclosures in the contraction uniqueness ball at each common endpoint. The saddle action and real coordinate conventions agree with dense_left_physical_half_disk.md. The checker encloses the action from below and all two-bin rates from above.
