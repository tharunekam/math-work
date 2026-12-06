# Reflection-even resolvent for the raw scaling interpolation

Let \(a_i=nh_i\) be the symmetric natural scale and \(T=\operatorname{diag}(a/n)A\operatorname{diag}(a/n)\) its raw permuted matrix. Write \(T\mathbf1=r\). Interpolate targets \(r(u)=(1-u)r+u\mathbf1\), and let \(v(u)>0\) satisfy \(V(u)TV(u)\mathbf1=r(u)\). Set \(d=v(u)-1\); the earlier scaling argument gives common intervals \(r_-\le r_i,r_i(u)\le r_+\), \(v_-\le v_i(u)\le v_+\). All of these vectors are invariant under path reflection. The Jensen and Gaussian certificates use \(q=L/n^2\). Write \(m=\max a_i\) or its upper bound and \(C=m(\mathrm{TV}(a)+a_{\rm edge})\).

The matrix \(P_u=\operatorname{diag}(r(u))^{-1}VTV\) is reversible. In the Hilbert space with weights \(r_i(u)\), its self-adjoint representative is \(W T W\), \(W_{ii}=v_i(u)/\sqrt{r_i(u)}\). Write \(T=S_0+HEH\), where \(H=\operatorname{diag}(a/n)\) and \(E=A-D\). If \(\lambda_e\) bounds \(\|B_0|_{\mathrm{even}}\|\), \(B_0=J-S_0\), and \(A_4\ge\overline{a^4}\), then the smallest eigenvalue on the reflection-even sector is at least \(-\kappa\), with
\[
 \kappa=\frac{v_+^2}{r_-}\left(\lambda_e+\sqrt{2 A_4 q/n}\right).
\]
Use \(WJW\succeq0\) and the Frobenius bound for the signed \(HEH\) from cutoff-375.md. All restrictions commute with reflection. The logarithmic scale derivative obeys \((I+P_u)\partial_u\log v=(1-r)/r(u)\). Its right side lies in the even sector. Hence, for \(\kappa<1\),
\[
 \left\|\partial_u v\right\|_2
 \le \frac{v_+}{r_-(1-\kappa)}\|r-1\|_2 .
\]
Each conversion between weighted and ordinary norms costs \(r_-^{-1/2}\); the scale multiplication costs \(v_+\). Integration from initial \(v(0)=1\) gives the same bound for \(\|d\|_2\) at every \(u\).

The raw first moments satisfy \(\sum|r_i-1|\le Cq\) and \(0\le\sum(r_i-1)\le m^2q\). With \(p=r_+-1\) and \(h=1-r_-\), when \(p\ge h\ge0\),
\[
 \sum(r_i-1)^2\le \tfrac12 q[C(p+h)+m^2(p-h)].
\]
This follows by separating the positive and negative masses of \(r-1\). Denote the resulting upper bound on \(\sum d_i^2\) by \(D_2\).

For every raw row put \(H_* \ge n\sum_j(T_{ij}-r_i/n)^2\), uniformly in \(i\). The prefix proof in cutoff-315.md, evaluated with \(b=a,v=1\), gives one such value: start with the natural centered squared-row cap, add \(2mG\max(1,2s-1)q/n+4m e(s-1)_+(.656)(q/n)^{2/3}+2m^4q/n\), where \(G\ge n\max|\Delta a|\), \(s\ge n\max S_0\), \(e\ge a_{\rm edge}\). Centering at the actual raw row mean can only decrease its squared norm.

The identity \(2\sum d_i=-u\sum(r_i-1)-2\sum d_i(r_i-1)-d^T T d\) implies \(-s_-\le\sum d_i\le s_+\), with \(s_+=t Cq+r_+ D_2/2,\ s_-=s_++m^2q/2,\ t=\max(1-v_-,v_+-1)\). The equation \(v_i(u)= [r_i(u)/r_i]/[1+(Td)_i/r_i]\) and Cauchy–Schwarz give
\[
 -s_-/n-\epsilon\le (Td)_i/r_i\le s_+/n+\epsilon,\qquad
 \epsilon=\frac{\sqrt{H_*D_2/n}}{r_-}.
\]
Since \(r_i(u)/r_i\in[1/r_+,1/r_-]\), the new common bounds are
\[
 v_-'\ge [r_+(1+s_+/n+\epsilon)]^{-1},\qquad
 v_+'\le [r_-(1-s_-/n-\epsilon)]^{-1}
\]
whenever the last denominator is positive. The entire interpolation remains covered, so the operation can be repeated a finite number of times. The accompanying CommonJS function retains the minimum of every upper bound and maximum of every lower one. If no positive resolvent bound is available it retains the established input enclosure.

In a cell \(q\in[q_-,q_+]\) one may also use \(\gamma=\mathrm{Var}(v)\le D_2/n\) and \(\sum_i|d_i|\le\sqrt{nD_2}\). When replacing \(n\) in this *upper* square root by a common dimension, use the largest order in the finite window. On \([N,U]\), the density \(\sum|d_i|/q\) is bounded by \(\sqrt{UD_2}/q_-\). This gives tighter scale-moment and Fourier perturbation estimates without changing the nonnegative paired dimension factors.
