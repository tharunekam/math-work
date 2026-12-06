# Finite-order Schatten comparison for small displacement

For the path band permanent problem, write \(q=\sum_d(f(d)-d)^2/n^2\). For \(550\le n\le699,\ .011\le q\le.018\), and for \(600\le n\le699,\ .010\le q\le.015\), the full quantitative conclusion \(\log(\operatorname{per}A/\operatorname{per}D)\ge q/256\) holds. These ranges reach the medium shelves of reverse-holder-medium.md (e6dcef72e136565df501904abecba37f57fcf322). For orders above 699 the separate unrestricted cutoff applies.

## Exact finite natural moments

For every \(500\le n\le699\), the checker constructs a symmetric positive integer scale vector of unit \(10^9\). Each row target is verified to \(10^{-8}\) by exact prefix sums. Its true scale ratio is within a factor 1.000001 by the reversible-overlap stability bound of natural-newton-bound.md (182dd3f4ff02fd67fc0f0b55fc38a9b8699bb1db); the overlap lower .12 holds from the verified \(a_i\ge1\). Both raw and exact distance kernels scaled by \(n\) lie between 0 and 2 by the archived natural entry bound 1.78 and this scale enclosure.

The raw centered matrix is \(K_{ij}=(T-w_iw_j|i-j|)/(nT)\), \(T=n(10^9)^2\). Its second and fourth traces can both be checked in linear time per order. For the fourth, let \(r_i=w_i\sum_j w_j|i-j|\), and \(U_i,V_i,Z_i\) the prefixes with \(j<i\) of \(w_j^2,jw_j^2,j^2w_j^2\). Write \(U,V,Z\) for their full sums. For \(i\le k\), the numerator of \((K^2)_{ik}\), with denominator \(n^2T^2\), is the six-dimensional scalar product
\[
 \begin{split}
 L_i&=(1,r_i,w_i,iw_i,2w_i(Z_i-iV_i),2w_i(iU_i-V_i)),\\
 R_k&=(nT^2-Tr_k,-T,w_k(Z-kV-2Z_k+2kV_k),\\
 &\hspace{43mm}w_k(-V+kU+2V_k-2kU_k),w_k,kw_k).
 \end{split}
\]
This follows by splitting \(|i-j||k-j|\) at \(i,k\): the full quadratic sum minus twice the sum over \(i\le j<k\). Update the six-by-six prefix Gram matrix \(\sum_{i\le k} L_iL_i^T\) and sum twice the half-matrix squares, subtracting the diagonal once. All sums after proposing the scale vector use integer arithmetic. Replacing raw by true kernels in the cyclic \(p=2,4\) traces costs at most \(p[(1.000001)^2-1](1+10^{-8})\): telescope, bounding all remaining centered factors by one and averaging the raw distance factor. The replay gives
\[
 .31087\le \tau_2\le .31091,\qquad
 .06519\le \tau_4\le .06523,\qquad
 \lambda=\|B_0\|_{\rm op}<.506,
 \quad \tau_p=\mathrm{tr}(B_0^p).
\]
Using these sharper moments in the earlier paired Newton rules gives natural permanent bounds 1.194415108 at \(550\le n\le699\) and 1.194150422 at \(600\le n\le699\).

## Dual tests for every even trace

Keep \(H=\mathrm{diag}(a_i/n),\ V=\mathrm{diag}(b_i/a_i),\ B=J-S,\ B_0=J-S_0\) from reverse-holder-medium.md. For odd \(p=2j-1\ge3\) take \(T=V^{-1}B_0^p V^{-1}\). It is PSD, \(\langle J,T\rangle\ge0\), and the same cancellation as for \(p=1\) gives
\[
 \langle B,T\rangle\ge\tau_{2j}-\langle HEH,B_0^p\rangle .
\]
The signed remainder uses only natural column features. Put \(g_i=a_i B_0 e_i\). With \(V_2^0\le3.65,\ \mathrm{TV}_{\rm int}(a)\le2.97,\ M\le2.56,\ e\le1.10\), and natural centered row-square cap \(R\le.394\), one has
\[
 \sqrt n\max_i\|g_i\|\le M\sqrt R,\quad
 \sqrt n\,\|g_{n-1}\|\le e\sqrt R,\quad
 \sqrt n\sum_{i<n-1}\|g_{i+1}-g_i\|
 \le (\sqrt R+\sqrt{1+R})\mathrm{TV}_{\rm int}(a)+(V_2^0)^{3/2}.
\]
For the third inequality write the difference as \((a_{i+1}-a_i)B_0e_{i+1}+a_i B_0(e_{i+1}-e_i)\). In the latter term, the variation of the scale in \(S_0e_i\) costs \(|a_{i+1}-a_i|\sqrt{1+R}/\sqrt n\). The remaining distance difference costs \(a_i a_{i+1}\sqrt{V_2^0}/n^{3/2}\); sum with \(\sum a_i a_{i+1}/n\le V_2^0\).

Now \(G_i=B_0^{p/2-1}g_i\) has Gram matrix \(a_i a_k(B_0^p)_{ik}\). For \(C_d=\sum_{i=0}^{n-d-1}\langle G_i,G_{i+d}\rangle\), its adjacent differences are bounded by \(\max_i\|G_i\|(\sum_i\|\Delta G_i\|+\|G_{n-1}\|)\). The preceding constants give
\[
 |C_d-C_{d+1}|\le (21.2/n)\lambda^{p-2}.
\]
Indeed \(2.56\sqrt{.394}[(\sqrt{.394}+\sqrt{1.394})2.97+3.65^{3/2}+1.10\sqrt{.394}]<21.2\). Summing by parts against the nonnegative prefixes of \(\delta\) of sum \(L/2\) proves \(|\langle HEH,B_0^p\rangle|\le 21.2\lambda^{p-2}q/n\).

For the dual Schatten norm, \(\|T\|_{2j/(2j-1)}\le v_-^{-2}\tau_{2j}^{(2j-1)/(2j)}\). Hölder duality and \((1-x)_+^{2j}\ge 1-2jx\) yield
\[
 \mathrm{tr}(B^{2j})\ge v_-^{4j}
       [\tau_{2j}-2j(21.2)\lambda^{2j-3}q/n].
\]
The positive near-zero trace \(\tau_{2j}\) is bounded below by \(.06519(.06519/.31091)^{j-2}\) for \(j\ge2\), by log convexity of the even power sums. At each degree take the larger of this new deformed trace lower and the old odd-polynomial Rayleigh lower raised to \(2j\). Retain the natural Frobenius dual bound for \(j=1\). All other steps, including the reverse elimination moment rules, are unchanged. The exact cells have width .0001 and the perturbed degree cutoff is 30. Run node finite-schatten-medium.js profile.json.
