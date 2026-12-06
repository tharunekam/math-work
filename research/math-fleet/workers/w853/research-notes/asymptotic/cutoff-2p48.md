# Whole-permanent comparison above \(2^{48}\)

For every \(n\ge2^{48}\) and every legal permutation of off-diagonal bands, \(\log(\operatorname{per} A/\operatorname{per} D)\ge L/(256n^2)\), in the notation of cutoff-2p90.md. This improvement uses the elementary finite ratio result in adjacent-deletion-ratios.md and keeps an explicit nonnegative term in the cofactor derivative.

The natural upper bound of natural-scaling-and-gaussian-bound.md deals with \(L\ge30n^2\). Otherwise set \(z=\sqrt L/n<\sqrt{30}\) and \(\tau=\sqrt{L/n}\). On the earlier interpolation \(S=U A_t U,\ M=U U_0^{-1}\), continue from \(t=0\) while every \(|\log(u_i/u_{0,i})|\le0.001\). The natural scaling bound implies \(0.7/n<u_i<2.7/n\). The largest absolute row sum of \(S-S_0\) is at most \(e^{0.002}-1+2(2.7)^2z/\sqrt n<0.0021\): split \(S=M S_0 M+tU(A-D)U\). The natural overlap lower bound \(9/128-9/(32n^2)\) from cutoff-2p160.md loses at most twice the row drift, and stays above \(1/16\). The scaling equation \((I+S)(\log u)'=-U(A-D)U\mathbf1\) and the \(33\) inverse bound give \(\|(\log u)'\|_\infty\le495z/\sqrt n<0.001\). Integration excludes a first crossing. The bounds persist throughout the segment, and symmetry gives column overlap too.

Every entry of \(S\) is at most \(8/n\) and all off-diagonal entries are at least \(0.49/n^2\). Let \(Q_{ij}=Z(\{i\},\{j\})/P\) and write \(M_{RC}=Z(R,C)/P\) for the two-row minors. The adjacent-deletion estimate gives \(|Q_{ij}-1|\le2602/n\), \(|M_{RC}-1|\le5520/n\). Put \(\delta_d=f(d)-d,\ a_d=d+t\delta_d\). The derivative of log permanent minus log capacity is \(\sum_d\delta_d q_d\) for \(q_d=2\sum_{i<n-d}u_i u_{i+d}(Q_{i,i+d}-1)\). Thus \(|q_d|<38000/n^2\) and the derivative error divided by \(L/n^2\) is at most \(38000/\tau\). This is below \(11/256\) for \(\tau\ge10^6\).

For smaller \(\tau\) put \(H=1+4\tau\le4000001\). The adjacent raw-column 1-norm is at most \(Hn\); the scale equation gives \(|u_{j+1}-u_j|\le (2.7)^3H/n^2<20H/n^2\). Hence the adjacent scaled-column 1-norm is at most \(62H/n\). Expanding the difference of two adjacent first minors along their differing columns gives
\[
 Q_{ij}-Q_{i,j+1}=\sum_{k\ne i}(S_{k,j+1}-S_{kj})M_{\{k,i\},\{j,j+1\}} .
\]
The constant part is exactly \(S_{ij}-S_{i,j+1}\) since the column sums coincide. Therefore the adjacent difference of \(Q_{ij}-S_{ij}\) has absolute value at most \(62\cdot5520H/n^2\). Define
\[
 r^*_{ij}=u_i u_j(Q_{ij}-1-S_{ij}),\qquad
 W_d=\sum_{i<n-d}(u_i u_{i+d})^2 .
\]
Then \(|r^*_{ij}|<19100/n^3\) and \(|r^*_{i,j+1}-r^*_{ij}|\le 2.65\cdot10^6H/n^4\); the two terms in the latter coefficient are bounded by \(2.7\cdot20\cdot2610\) and \(2.7^2\cdot62\cdot5520\).

The decomposition of the band error is exact:
\[
   \sum_d\delta_d q_d=
   \sum_d\delta_d\left(2\sum_{i<n-d}r^*_{i,i+d}+2dW_d\right)
      +2t\sum_d\delta_d^2 W_d .
\]
The last term is nonnegative. One has \(W_d<54/n^3,\ |\Delta W_d|\le(54+788H)/n^4\), by counting one boundary and at most \(n\) common sites, and using \(2(2.7)^3\cdot20<788\). Consequently \(|\Delta(dW_d)|\le(108+788H)/n^3\). The preceding finite permutation cancellation argument bounds the negative part of the entire derivative after division by \(L/n^2\) by
\[
    [19208+(2650000+788)H]/n<11/256 .
\]
Specifically, a band profile with adjacent increments bounded by \(K\) contributes a signed sum at least \(-KL/2\), by integrating its piecewise linear interpolant and summing the Taylor errors over the permutation. Applying this to both profiles in parentheses gives the displayed bound. Integrate the two ranges of \(\tau\) and use the log-capacity gain \(3L/(64n^2)\). The identity has equality directly. This argument proves the all-large range on paper; the finite interval below the cutoff and the original Lean theorem remain open.
