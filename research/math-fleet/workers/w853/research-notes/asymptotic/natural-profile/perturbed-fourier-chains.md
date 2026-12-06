# The intermediate-displacement permanent bound from order 1000

For all \(n\ge1000,\ .065\le q=L/n^2\le.20\), any permutation of the path distance bands satisfies \(\log(\operatorname{per}A/\operatorname{per}D)\ge q/256\). This strengthens perturbed-cycle-comparison.md (338f62c6dc83b3a51123c53dfcd64a84d58ffa1c). The proof below changes the covariance and diagram bounds of that packet and retains its other estimates, including its lower bound for \(\operatorname{tr}(J-S)^2\). A finite rational replay covers the whole interval.

Use its notation \(a_i,b_i,v_i=b_i/a_i\), \(S_0,S,B_0,B,U,V,P,X,Y,T,C\). In particular \(T\) is the restricted absolute Fourier multiplier of the \(2n\)-circulant embedding of \(A-D\), \(X=PV B_0 VP,\ C=X+Y+PUTUP\), \(Y=PVJVP\), and \(C\pm B\succeq0\). The profile checker now recalculates its moment bounds at 1000 and also proves the natural fourth moment \(n^{-1}\sum a_i^4<17.5\). The latter uses the exact fourth moment of the step array, the sup difference .00048 between the linear and step profiles, the Lipschitz bound \(4(2.55)^3 4\) for \(g^4\), midpoint error at most this bound divided by \(4n\), and the radial-profile log error .00013. Thus \(n^{-1}\sum b_i^4\le M_4:=17.5v_+^4\). Natural row distance from uniform is below .603962, natural mean scale-square below 3.647264 and natural Frobenius square above .307.

## Fourier-weighted covariance bound

Let \(z_i=B_0^{1/2}e_i\). Its column family has
\[
 \sum_i z_i=0,\quad \|z_i\|^2=1/n,\quad
 \|z_i-z_j\|^2=2a_i a_j|i-j|/n^2 .
\]
The last equality follows from \(B_0=J-S_0\), since \(S_0\) has zero diagonal. Put \(\bar z_v=\sum_i v_i z_i/n\). Then \(\|\bar z_v\|^2\le\lambda_0\gamma/n\), with \(\lambda_0=.562,\ \gamma=(v_+-v_-)^2/4\), by centering the vector \(v\) and using the operator bound on \(B_0\).

The Gram features of \(n^2 U X U\) are \(f_i=w_i z_i-b_i\bar z_v,\ w_i=b_i v_i\). Extend \(f_i\) by zero over the second half of the \(2n\)-cycle. Use unitary discrete Fourier transforms for feature vectors and ordinary circulant eigenvalues for its displacement kernel. If \(\theta=\pi j/n\), summation by parts in \(\sum_d\delta_d e^{id\theta}\) with \(P_d\ge0,\ \sum P_d=L/2\) gives an absolute eigenvalue at most \(L|1-e^{i\theta}|\) for the even displacement circulant. Consequently
\[
 \langle X,PUTUP\rangle_F
 \le q\sum_j |1-e^{i\theta_j}|\,\|\widehat f_j\|^2 .
\]
The Fourier expansion of \(2|\sin(\theta/2)|\), obtained by integrating its cosine coefficients, is \(\sum_{r\ge1}8(1-\cos r\theta)/[\pi(4r^2-1)]\). Parseval therefore expresses the spectral sum as \(\sum_{r\ge1}4\sum_i\|f_{i+r}-f_i\|^2/[\pi(4r^2-1)]\).

Here are explicit bounds on those increments. Let \(D_b\) bound \(n\max|\Delta b|\), \(W\) bound its interior total variation, \(e'\) its endpoints, and \(V_2\) its mean square as before. In addition to the preceding proof's \(W\), use
\[
 D_b=\frac{4.14v_+^3+2M^2e'\sqrt q}{1-\sqrt2 M^2\rho},\qquad \rho=\sqrt{q/n}.
\]
Indeed reflection bounds the natural-distance contribution by \(v_+^3\) times the natural first difference. Shifting the displacement to neighboring scales gives two endpoint terms bounded by \(e'\sqrt q\) and interior differences bounded with row absolute displacement sum \(\sqrt{2nL}\). Since \(w=b^2/a\), linear interpolation between adjacent pairs \((b_i,a_i)\) keeps the ratio in \([v_-,v_+]\). Hence \(w\) has maximum \(w_*=Mv_+\), endpoint cap \(e_w=e'v_+\), gradient bound \(D_w=2v_+D_b+4.14v_+^2\) in units \(1/n\), interior total variation \(W_w=2v_+W+2.97v_+^2\), and mean square at most \(V_w=v_+^2 V_2\).

Fix \(1\le r\le N=1000\) and \(z=r/N\), an upper bound for \(r/n\). For the zero-extended \(w_i z_i\), the sum of squared \(r\)-step increments is bounded by
\[
 I_w(r)=\min\left(4V_w,\ z\left[2\min(w_*,e_w+zD_w)^2+
             \min(w_*,zD_w)W_w+2M_4\right]\right).
\]
For two surviving sites the exact squared difference is \((w_i-w_j)^2/n+2b_i^2 b_j^2r/n^2\). The first term sums to at most \(z\min(w_*,zD_w)W_w\); the second uses Cauchy and the fourth-moment bound. The \(2r\) boundary crossings see only sites within \(r\) of an endpoint. A global bound \(4V_w\) follows from the squared triangle inequality. The same elementary difference estimate for \(b\) (without the covariance term) bounds \(n^{-1}\sum_i|b_{i+r}-b_i|^2\) by
\[
 I_b(r)=\min\left(4V_2,\ z\left[2\min(M,e'+zD_b)^2+\min(M,zD_b)W\right]\right).
\]
For \(r>N\) use the global bounds \(4V_w,4V_2\). Sum each bound with weights \(4/[\pi(4r^2-1)]\), denoting the two results by \(K_w,K_b\); the total weight above \(N\) is exactly \(2/[\pi(2N+1)]\). The replay uses \(1/\pi<8/25\). The triangle inequality in the summed square norm gives
\[
 \langle X,PUTUP\rangle_F\le J_*:=q(\sqrt{K_w}+\sqrt{\lambda_0\gamma K_b})^2 .
\]
We may now replace the crude high-tail Frobenius and spectral cap by
\[
 \Lambda=\sqrt{(\lambda_0 v_+^2)^2+(2M^2\rho)^2+2J_*}+\gamma.
\]
This follows by expanding \(\|X+PUTUP\|_F^2\) and using \(\|Y\|_F\le\gamma\). Also \(\|B\|_F\le\|C\|_F\), since \(\operatorname{tr}[(C+B)(C-B)]\ge0\). All the remaining covariance and absolute-tail estimates from the earlier proof apply with this smaller \(\Lambda\).

## Suppressing chains in the low-degree diagrams

Put \(K_{ij}=|B_{ij}|\) entrywise, \(D_*=\max\{1,1.78v_+^2+M^2\sqrt q-1\}\). The scaled row-square cap
\[
 n\max_i\sum_j B_{ij}^2\le
 \left[\sqrt{.78}+\sqrt{1.78}\max(1-v_-^2,v_+^2-1)+M^2\sqrt{2q/n}\right]^2
 \le D_* \Lambda
\]
is checked in every cell. The three terms bound the natural centered row, its change under \(V\) and the Toeplitz displacement in that row. The natural centered row bound uses \(n\sum_j(S_0)_{ij}^2\le1.78\) and the exact row sum. Every length-\(p\) path in the graph expansion, after summing its internal vertex labels, is bounded entrywise by \((D_*/n)\Lambda^{p-1}\): for \(p=1\) this is the entry cap, and for \(p\ge2\) it follows by Cauchy on the two outer rows and the operator bound \(\|K\|_{\rm op}\le\|K\|_F=\|B\|_F\le\Lambda\).

For a component of minimum degree two and positive excess (edges minus vertices), suppress its maximal chains of degree-two vertices. If at least two vertices remain in this connected core, choose a nonloop link between two distinct core vertices, and delete the corresponding path, with all its interior vertices. Both endpoints originally had degree at least three, so every remaining vertex still has degree at least two. If there is a single high-degree vertex, its degree is even and at least four; deleting one loop path leaves its degree at least two. In both cases excess decreases by precisely one. Repeat in every surviving component of positive excess, allowing disconnection. A union of cycles remains; a cycle of length \(s\) costs at most \(\Lambda^s\) by its trace and Frobenius bound. Thus a \(k\)-edge diagram of excess \(d\) costs at most \((D_*/n)^d\Lambda^{k-d}\). All internal labels are unrestricted after partition inclusion–exclusion, which permits summing each deleted path first.

The earlier low-degree Newton-style counting bound and its positive pure cycle terms therefore hold with \(h=\Lambda\), eliminating the earlier larger absolute row-sum bound. Retain the displayed positive terms in \(\operatorname{tr}B^2\) and \((\operatorname{tr}B^2)^2\), the prefix-weighted lower bound for this trace, all non-pair diagrams through degree 34, and the absolute tail from degree 35. The new checker verifies the full log gap in 135 rational cells, the worst capacity-adjusted lower being 1.2171372 versus \(H_n<1.210013\). Run `node perturbed-fourier-chains.js profile.json` for the exact replay.
