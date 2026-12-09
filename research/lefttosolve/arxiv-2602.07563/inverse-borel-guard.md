# A guard on removing the independent exponential randomizer

The rank-one Gaussian determinant alone does not identify a disk-preserving inverse operation. Here is an explicit nonmatching model sharing the row-tilt and support identities. Take \(k=n=4\), \(U_s\) independent exponentials of rates \(s=1,2,3,4\), and \(T=\sum_s U_s\). Independently choose the profile \(b_s=s/4\) with probability \(72/667\) or \(b_s=1/4\) with probability \(595/667\). Put \(C=\sum_s b_sU_s\). Then \(e^{-T}\sim{\rm Beta}(1,4)\), \(T/4\le C\le T\), and tilting by \(e^{-aT}\) changes the rates to \(s+a\). Given the profile set \(X_s=b_sE_s\) using independent standard exponentials. The Gaussian identity holds exactly: condition on independent circular \(G_s\) of variances \(1/s\) and the profile, and choose independent circular Gaussians of conditional variances \(b_s\) for the second linear-form factors. Their squared moduli have the displayed conditional \(X_s\) laws, and phase invariance recovers the linear form \(\sum_s\sqrt{X_s}G_s\). Its conditional squared modulus is a fresh standard exponential times \(\sum_s b_s|G_s|^2\). Thus the randomized two-variable transform has the same rank-one determinant and upper-half-plane property as in the physical identity.

At \(a=0\) the normalized physical-scale variable for this model is \(4C\). The ratio of its high-profile and low-profile MGFs, with \(w=(1-u)^{-1}\), is
\[
 \prod_{s=2}^4\frac{1+(s-1)w}{s}.
\]
At \(w=1+i\sqrt{23/3}\) this ratio is \(-595/72\). The chosen mixing probabilities cancel the two transforms, and \(|u|^2=23/26<1\). Both profiles and their mixture have first positive pole one.

The countermodel **does not satisfy the actual unweighted occupation law or the full physical prefix laws**. In the true square queue, \(\sum_s X_s\) is the sum of four complete unit-rate particle lifetimes, hence has mean four and law \({\rm Gamma}(4,1)\). Here its conditional means are \(5/2\) and \(1\). It therefore says nothing against the original matching conjecture, and only rules out de-randomization based solely on the shared structural properties listed above.
