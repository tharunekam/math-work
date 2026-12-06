# A diagonal estimate and the cutoff \(2^{90}\)

For every \(n\ge2^{90}\), the conclusion of cutoff-2p160.md holds with the same positive gap \(L/(256n^2)\). We retain its notation and the independently checked finite centered-minor estimate. The new ingredient controls each diagonal of \(|J-S|\) by the actual size of each changing row. This avoids a square-root loss in the minor errors.

As before \(L\ge30n^2\) follows directly from the natural Gaussian comparison. Otherwise \(z=\sqrt L/n<\sqrt{30}\), \(\tau=\sqrt{L/n}\). The coarse finite scale derivative bound gives \(|\log(u_i/u_{0,i})|\le2^{29}z/\sqrt n<10^{-4}\). Hence \(\delta=\|M-I\|_{\rm op}<1/8000\). To get Frobenius closeness at this smaller dimension use the congruence directly:
\[
   \|S-S_0\|_F\le(2\delta+\delta^2)\|S_0\|_F+10.4z/\sqrt n<1/1000.
\]
Here \(\|S_0\|_F\le\|S_0\|_*=2\). Consequently all centered-minor inputs and the \(1/16\) row overlap in cutoff-2p160.md hold at the new threshold, including \({\rm tr}|B|\le1.01+10.4z<58\). Use the actual constant \(K=1224\) obtained by the proof of centered-omitted-minors.md. The preceding band-sum argument gives the relative derivative error at most
\[
  2(2.7)^2(132+2)K(1.01/\tau+10.4/\sqrt n)
 < 2.5\cdot10^6(1.01/\tau+10.4/\sqrt n).
\]
For \(\tau\ge2^{26}\) this is less than \(11/256\), sufficient since the capacity gain is \(3L/(64n^2)\).

Assume henceforth \(\tau\le2^{26}\), so \({\rm tr}|B|<2\). Put \(T=U(A-D)U\) and \(w=(\log u)'\). The largest absolute row sum of \(T\) is at most \(15\tau/n\); each row has Euclidean norm at most \(10.4\tau/n^{3/2}\). These assertions use at most two entries per distance in a row. Symmetry bounds \(\|T\|_{\rm op}\) by the first estimate, and \((I+S)w=-T\mathbf1\) gives \(\|w\|_\infty\le495\tau/n\). Using \(\|S\|_{\rm op}=1,\ \|S e_i\|_2\le\sqrt{8/n}\) in \(S'={\rm diag}(w)S+S{\rm diag}(w)+T\) and integrating yields
\[
 \|\Delta\|_{\rm op}\le2^{10}\tau/n,\qquad
 \|\Delta e_i\|_2\le2^{12}\tau/n^{3/2},\qquad\Delta=B-B_0=S_0-S .
\]

Let \(\Pi\) project onto the negative eigenspaces of \(B\). Because \(B_0\succeq0\) and \(\Pi B\Pi\preceq0\), we have \(\Pi B_0\Pi\preceq\|\Delta\|_{\rm op}I\). By Cauchy--Schwarz for the positive form of \(B_0\), and \((B_0)_{ii}=1/n\),
\[
 (B_-)_{ii}=-\langle\Pi e_i,B e_i\rangle
 \le \|\Delta e_i\|_2+\sqrt{\|\Delta\|_{\rm op}/n}.
\]
Since \(B_{ii}=1/n\), the refined estimate is
\[
 n\beta_i=1+2n(B_-)_{ii}
 \le1+64\sqrt{\tau}+8192\tau/\sqrt n<2^{20}.
\]

In the one-row equation \(\|y\|_1\le264K\), so the previous source estimates give
\[
 |Q_{ij}-1|\le(6\cdot2^{20}+2112)K/n<2^{33}/n.
\]
For the two-row equation the midpoint approximation error is at most \(4K2^{20}/n\), the normalized right-hand side at most \((32+8K2^{20})/n\), and the inverse infinity norm at most \(516.5\). All pair minor ratios thus differ from one by at most \(2^{43}/n\).

The raw adjacent column difference has 1-norm below \(2^{29}n\) and sup norm below \(2^{28}\sqrt n\). The pointwise scale difference is at most \((2.7)^3(1+4\tau)/n^2<2^{33}/n^2\). The scaled column difference therefore has 1-norm below \(2^{35}/n\) and sup norm below \(2^{32}/n^{3/2}\). Expansion along the differing column gives
\[
 |\Delta_j Q_{ij}|\le2^{32}/n^{3/2}+2^{78}/n^2 .
\]
The band summands \(r_{ij}=u_i u_j(Q_{ij}-1)\) are bounded by \(2^{36}/n^3\), and their consecutive differences by \(2^{35}/n^{7/2}+2^{82}/n^4\). Comparing common sites and the remaining endpoint in \(q_d=2\sum_i r_{i,i+d}\), the primitive cancellation bound on the derivative, divided by \(L/n^2\), is at most
\[
       2^{35}/\sqrt n+(2^{82}+2^{36})/n <1/64 .
\]
Integrate the three ranges as in the previous manuscript; \(L=0\) is immediate. Thus the optimizer is strictly unique in this large range. Intermediate orders and a kernel proof of the registered original remain outstanding.

