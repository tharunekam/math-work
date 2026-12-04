# Actual terminal death-count cutoffs can create zeros throughout the matching disk

Write \(F_k(u)=\mathbf E e^{uY}\) for the normalized physical transform on a saturated \(m\)-by-\(k\) board, \(Y=mC\). Use the physical death queue, and let \(D\) count the deaths through its final stage of finite horizon (\(m>k\)). For every \(|u_0|<1\), there are integer boards \(k_j,m_j\), thresholds \(b_j\), and events \(A_j\) of the form \(D\le b_j\) or \(D>b_j\), for which
\[
 \Pr(A_j)\longrightarrow1,\qquad
 \mathbf E[e^{u_jY};A_j]=0,\qquad |u_j|<1,\quad u_j\longrightarrow u_0 .
\]
One can require \(k_j\to\infty\) and \(m_j/k_j^{3/2}\to\infty\). Thus the wide-board theorem puts the **unconditional** transform of these very boards in the proven zero-free class. Both upper and lower cutoffs use the actual path weights. Dividing by \(\Pr(A_j)>0\) gives the same zeros for the conditional law. This result concerns joint transforms of the queue, whose cost marginal is the physical matching law. It does not assert that \(D\) is an intrinsic statistic of the original matrix entries.

## The complex Poisson limit with the terminal count retained

For fixed \(\lambda>0\), let \(k\to\infty\) with \(m=\lceil k^2/\lambda\rceil>k\), and write \(w=1/(1-u)\). The actual joint transform at \(D=d\) divided by the no-death transform is \(Q_{k,d}\). From the saturated physical recurrence [queue-cayley.md](queue-cayley.md), with \(Q_{i,0}=1\) and missing entries zero,
\[
 D_{i,d}Q_{i,d}=Q_{i-1,d}+\frac{i-d+1}{m}wQ_{i,d-1},\qquad
 D_{i,d}=1+\frac{d(w-1)}i-\frac{dw}{m}.
\]
The no-death transform is \(H_k=w^k\prod_{i=1}^k(1-i/m)\). On compact subsets of \(\Re w>1/2\),
\[
 Q_{k,d}\longrightarrow \frac{v^d}{d!},\qquad v=\frac{\lambda w}{1+w}=\frac{\lambda}{2-u}.
 \tag{1}
\]
Here are details independent of a complex Poisson approximation for the unmarked sum. On a given compact set take \(W=\max|w|\), \(\sigma=\min\Re w>1/2\), and \(B=2W/\sigma\). Eventually \(k/m<1/2\). Induction gives
\[
 |Q_{i,d}|\le {i\choose d}(Bi/m)^d\le(Bi^2/m)^d/d!.
\]
Indeed the ratio of the preceding-row majorant to the current one is \((1-d/i)(1-1/i)^d\le1-d/i\), also valid at \(d=i\) by the exterior zero. The same-row source relative to the current majorant is at most \(dW/(Bi)\). Their sum is at most \(\Re D_{i,d}\ge1-d/i+\sigma d/(2i)\).

For fixed \(d\), let \(Z_{i,d}=m^dQ_{i,d}/i^{2d}\) for \(i\ge1\) and \(c_d=(w/(1+w))^d/d!\). For \(i>d\) the recurrence becomes
\[
 Z_{i,d}=a_i Z_{i-1,d}+h_i Z_{i,d-1},\qquad
 a_i=\frac{(1-1/i)^{2d}}{D_{i,d}},\quad
 h_i=\frac{w(i-d+1)}{i^2D_{i,d}}.
\]
Uniformly on the compact set, \(a_i=1-d(1+w)/i+O(i^{-2}+m^{-1})\), \(h_i=w/i+O(i^{-2}+1/(im))\). We claim \(Z_{i,d}\to c_d\) uniformly there as \(i\to\infty\), \(i/m\to0\). Degree zero is exact. For the induction, set \(e_{i,d}=\sup |Z_{i,d}-c_d|\). Since \(d(1+w)c_d=wc_{d-1}\), for sufficiently large \(i\) and sufficiently small \(i/m\),
\[
 e_{i,d}\le (1-\gamma/i)e_{i-1,d}+(C/i)e_{i,d-1}+C(i^{-2}+1/m)
\]
with fixed \(\gamma>0,C\) (depending on the compact set and \(d\)). This follows from the uniform positive lower bound \(d(1+\sigma)\) on the real part of the coefficient subtracted from 1 in \(a_i\), before division by \(i\). To make the joint-limit assertion explicit, given \(\epsilon>0\), choose \(I\) large and \(\eta>0\) small so the last two terms sum to at most \(C'\epsilon/t\) for every \(t\ge I\) with \(t/m\le\eta\), by the induction hypothesis. For \(I<t\le i\) with \(i/m\le\eta\), the iteration compares to the constant \(C'\epsilon/\gamma\) plus a bounded initial error times \(\prod_{t=I+1}^i(1-\gamma/t)\to0\). The initial error is bounded independently of \(m\) by the majorant. This proves the claim and (1). The factorial bound also permits summing over all \(d\) uniformly on compact sets, giving \(\sum_d Q_{k,d}\to e^v\).

In particular, writing \(s_b(v)=\sum_{d=0}^b v^d/d!\), the normalized transforms restricted to the two cutoffs tend locally uniformly to \(s_b(v)\) and \(e^v-s_b(v)\) for each fixed \(b,\lambda\). At \(u=0\), \(H_k(0)\to e^{-\lambda/2}\) by taking logarithms of its product, since \(\sum i/m\to\lambda/2\) and \(\sum(i/m)^2\to0\). The probabilities of these actual cutoffs therefore tend to the corresponding \(\operatorname{Poisson}(\lambda/2)\) probabilities.

## The inner and outer zero curves

Fix \(0<|\theta|<\pi/2\). There are exactly two positive numbers \(r_-<1<r_+\) satisfying
\[
 1+\log r=r\cos\theta.
\]
In fact the left side minus the right side is negative near zero and infinity, positive at one, and strictly concave. Write \(\xi_\pm=r_\pm e^{i\theta}\). For every neighborhood of \(\xi_-\), \(s_b(b\xi)\) has a zero in that neighborhood for every sufficiently large \(b\). For every neighborhood of \(\xi_+\) the same holds for \(e^{b\xi}-s_b(b\xi)\).

For a direct proof on compact subsets of \(0<|\xi|<1\), the exponential tail satisfies
\[
 \frac{e^{b\xi}-s_b(b\xi)}{(b\xi)^{b+1}/(b+1)!}\ \longrightarrow\ \frac1{1-\xi}.
\]
Expand the tail relative to its first term. Each fixed subsequent coefficient tends to one after removing \(\xi^j\), and all are bounded by one. The convergence is uniform by geometric domination. On compact subsets of \(|\xi|>1\), reversal of the finite sum gives, by the same argument,
\[
 \frac{s_b(b\xi)}{(b\xi)^b/b!}\ \longrightarrow\ \frac1{1-1/\xi}.
\]
These limit factors have no zeros. By Stirling's formula the normalized logarithmic modulus of the estimated part tends to \(1+\log|\xi|\). The corresponding modulus of \(e^{b\xi}\) is exactly \(\Re\xi\) on the same logarithmic scale \(1/b\). Therefore the remaining part (the difference) has normalized logarithmic modulus converging locally uniformly to the larger of these two functions wherever they differ. At \(\xi_-\) use the difference giving \(s_b\), and at \(\xi_+\) the difference giving the exponential tail.

Every sufficiently small disk around either \(\xi_\pm\) contains open sets on both sides of the equality: the harmonic function \(\Re\xi-1-\log|\xi|\) has nonzero gradient except at \(\xi=1\). If infinitely many of the relevant functions were zero-free on such a disk, their normalized logarithmic moduli would be harmonic and locally bounded above, since \(|s_b(b\xi)|\le e^{b|\xi|}\) and the tail modulus is at most \(2e^{b|\xi|}\). They are bounded below at a point on one of the two sides by the convergence just proved. By Harnack's inequality and harmonic compactness they have a subsequential harmonic limit on the disk. The limit equals \(\Re\xi\) on one side and \(1+\log|\xi|\) on the other, impossible by uniqueness of harmonic continuation. This proves both root assertions without requiring a fine asymptotic for individual zeros.

## Transport to actual boards with overwhelming event probability

For fixed nonreal \(u_0\) in the open unit disk, put \(a=|2-u_0|\) and \(\theta=\arg(1/(2-u_0))\), so \(0<|\theta|<\pi/2\). At least one of \(ar_-<2\), \(ar_+>2\) holds strictly since \(r_-<r_+\). In the first case use \(A=\{D\le b\}\) and \(r=r_-\); otherwise use \(A=\{D>b\}\) and \(r=r_+\). Take \(\lambda_b=b a r\). The analytic map \(\xi=ar/(2-u)\) sends \(u_0\) to \(r e^{i\theta}\) and has nonzero derivative there. The preceding section provides a sequence of zeros of the appropriate limiting cutoff transform tending to \(u_0\). For each \(b\) in a sufficiently large subsequence, choose a small closed disk around a corresponding zero, lying in the physical disk, avoiding other zeros on its boundary, and with diameter tending to zero. With this \(b,\lambda_b\) **fixed first**, take \(k\) sufficiently large that Rouché's theorem from (1) gives a zero of the actual restricted transform in this disk. The analytic factor \(H_k\) never vanishes there. Enlarging \(k\) makes the actual event probability as close as desired to the relevant Poisson probability and makes \(m/k^{3/2}\) arbitrarily large.

The Poisson variable has mean \(b a r/2\). When \(ar<2\) the lower cutoff event tends to probability one, and when \(ar>2\) the upper cutoff event tends to probability one (Chebyshev already suffices). This proves the assertion for nonreal targets. For any real \(u_0\in(-1,1)\), including zero and either sign, take a sequence of nonreal targets tending to \(u_0\) strictly inside the disk. On its \(j\)-th target demand zero distance \(<1/j\), event probability \(>1-1/j\), and \(m/k^{3/2}>j\). This diagonal choice proves the real case without an equality assumption at the meeting point of the two curves. For \(u_0\ne0\) real, positive \(u_0\) admits lower cutoffs along sufficiently close nonreal targets and negative \(u_0\) upper cutoffs.

## An explicit rational witness for the lower cutoff

One may fix \(b=40,\lambda=54\) and let \(k\to\infty\). For \(c=(136+72i)/5\), set \(\rho=1/10\). The companion arbitrary-precision integer checker verifies
\[
 |s_{40}(c)|_1+
 \sum_{j=2}^{40}\frac{\rho^j}{j!}|s_{40-j}(c)|_1
 <0.56\,\rho\,|\Re s_{39}(c)|,
\]
where \(|x+iy|_1=|x|+|y|\). The floor in millionths of the ratio to \(\rho|\Re s_{39}(c)|\) is 552972. The linear Taylor term dominates every other term on \(|v-c|=\rho\), so \(s_{40}\) has exactly one zero there in the open interior, counted with multiplicity. The whole closed disk satisfies \(|v-36|<18\) since \(4(44^2+72^2)<179^2\). This is equivalent to \(|2-54/v|<1\), as required. Uniform convergence on the image of the contour therefore gives exactly one simple zero of the actual event-restricted transform in its interior for every sufficiently large \(k\). This example uses only the lower cutoff; its physical probability tends to a fixed \(\Pr(\operatorname{Poisson}(27)\le40)\). The arbitrary-probability conclusion above uses moving cutoffs.

No finite-range search, simulation of costs, or alteration to the death process is used. The obstruction applies to a proof that requires all cumulative endpoint transforms to be stable, or one that preserves the disk solely by retaining a high-probability set of terminal death counts. It leaves the unconditioned all-rank disk open.
