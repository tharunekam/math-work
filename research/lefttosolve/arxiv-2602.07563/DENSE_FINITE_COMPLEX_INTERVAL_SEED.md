# An explicit finite-rank complex disk from the interval/horizon recursion

On every physical 2k by 2k board the full transform is nonzero on the closed disk \(|u|\le1/20\). This direct complex estimate does not pass through a continuum pressure limit.

Use the exact interval/horizon representation of DENSE_NEGATIVE_REAL_TUBE.md, now continued from small negative real u to this disk. Its horizon rates are \(q_l=s_l/(1-u w_l),\ s_l=2k-l,\ w_l=4k/(k+l)\). Each birthplace chooses the empty state of weight one or \(I=[i,j)\) of weight \(z_{ij}=(K_j-K_{j-1})/K_i,\ K_l=(1-u w_l)^{-1},\ K_{k+1}=1,\ w_{k+1}=0\). The log pair field is \(-x_l\mathbf1_{l\in I}\) for the horizon \(x_l\ge0\). All horizon real parts stay positive and all formulas are analytic. As before include arbitrary subsets of active labels and horizons, and exterior fields from nonnegative finite frozen horizon values and real probability mixtures of frozen label states.

Write \(r=1/20,W=4\). For \(b\le a\le W\) and \(|u|\le r\), \(|1-ua|/|1-ub|\le(1+ra)/(1+rb)\). For fixed \(|u|\) this follows by differentiation of its square in \(\Re u\) (the sign is that of \((b-a)(1-|u|^2ab)\)); the right-hand side at \(u=-|u|\) increases with \(|u|\). Thus
\[
 |z_{ij}|\le\frac{r(w_{j-1}-w_j)}{1-rW}.
\]
Indeed apply the preceding ratio to \(a=w_i,b=w_{j-1}\), and bound the remaining inverse denominator by \(1/(1-r w_{j-1})\). The total label activity is at most \(\lambda_i=r w_i/(1-rW)\le1/4\), and the sum for choices covering a specified \(l\ge i\) is at most \(r w_l/(1-rW)\).

Induct on the number of active sites, proving all their partitions nonzero and the following two conclusions. First every complex marginal horizon mean has strictly positive real part. Second the modulus of a one-label probability of covering \(l\ge i\) is at most
\[
                        \frac{r w_l}{(1-rW)(1-\lambda_i)}.                 \tag{1}
\]
For a new active label, compare the smaller-system partition with the label frozen to I or to the empty state. Interpolate the two exterior fields linearly. Its logarithmic derivative is minus the sum of smaller-system horizon means at active covered sites. Its real part is nonpositive by induction, so the modulus of the partition ratio is at most one. Direct frozen-horizon fields also have modulus at most one. Relative to the empty state, the nonempty label weights have total absolute mass at most \(\lambda_i<1\), giving nonvanishing and (1).

For a new active horizon l, put \(Q=q_l+c\) with c its total nonnegative exterior occupation, and \(R=\Re Q\). At a fixed horizon value x, the relative smaller-system partition, normalized to one at zero, has logarithm \(H(x)\) with
\[
 |H'(x)|\le p_l:=\frac{l r w_l}{(1-rW)(1-1/4)}\le R/5 .
\]
The derivative is minus the sum of smaller-system expected occupation indicators, giving the first inequality by (1). For the second use \(\Re q_l\ge s_l/(1+r w_l)\), \(l w_l/s_l\le2\), and \(rW=1/5\). Also \(|Q|/R\le(1-(rW)^2)^{-1/2}=5/\sqrt{24}\). Taking the continuous logarithm along the nonzero smaller-system partitions defines H without ambiguity for these estimates.

The integrating factor \(w(x)=e^{-Qx+H(x)}\) has \(|w(x)|\le e^{-(R-p_l)x}\). Put \(I=\int w\), \(J=\int xw\). Two integrations by parts give
\[
 QI=1+\int H'w,\qquad QJ=I+\int xH'w .
\]
Hence \(|I|\ge(R-2p_l)/[|Q|(R-p_l)]>0\), and
\[
 \left|Q\frac JI-1\right|
 \le\frac{p_l|Q|}{(R-p_l)(R-2p_l)}
 \le \frac{25}{12\sqrt{24}}<\frac12 .
\]
Since \(\cos(\arg Q)\ge\sqrt{24}/5>1/2\), the complex horizon mean \(J/I\) has strictly positive real part. This closes the induction starting with the empty system. The factor \(\prod K_i\) restoring the physical transform is nonzero. The estimate covers complex parameters directly, uniformly in rank.

## Why independent finite-row error disks need an additional idea

Let \(\Phi_{i,d}\) be the physical forward conditional transform with d survivors, \(A=2k-i\). Its holding recursion is
\[
 [A+d(1-u w_i)]\Phi_{i,d}=A\Phi_{i+1,d+1}+d\Phi_{i,d-1}.
\]
Where ratios exist and \(u\ne0\), write \(\Phi_{i,d-1}/\Phi_{i,d}=1-u w_i P\). With \(t=-uw_i,\ s=P_{i,d-1},\ b=(w_{i+1}/w_i)P_{i+1,d+1}\), elimination of the previous holding yields
\[
 P=\frac{1+(d-1)s+(A+td)b}{A+d+t[d b+(d-1)(1-s)]}.
\]
The d=1 formula also follows directly from \(\Phi_{i,0}=\Phi_{i+1,1}\). For coherent smooth inputs \(b=s=P_0\), d and A proportional to k, the output tends to \(P_0\). But the two derivatives in these independent complex inputs approach
\[
 \frac{A+td(1-P_0)}{A+d+td},\qquad \frac{d(1+tP_0)}{A+d+td}
\]
with the ratios on the right taken at fixed normalized aspect. Their sum tends to one. Their absolute values add to strictly more than one unless the two numerators have the same argument. For example take \(t=i,\ A=3d,\ P_0=1/3\), matching the stage proportions \(i_{\rm stage}=d=k/2\) and \(u=-3i/8\). The two respective angles have tangents \(2/9\) and \(1/3\). Therefore a uniform strict sup-norm contraction of independent input error disks on domains containing this test point cannot follow simply from these row coefficients. This is a derivative obstruction to that particular proof strategy; it does not identify the test input with the physical row. Transport of analytic profiles or a genuinely correlated estimate could avoid it.
