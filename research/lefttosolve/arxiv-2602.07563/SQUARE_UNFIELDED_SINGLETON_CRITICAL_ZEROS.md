# A square singleton deletion partition has zeros approaching the critical point \(-1\)

On the square \(n=k\), use the unfielded endpoint deletion family \(Z_S(\nu)\) of SATURATED_NEGATIVE_REAL_TUBE.md. Even at \(\nu=0\) the singleton \(S=\{1\}\) has zeros
\[
       u_k=-1+\frac{2\pi i+o(1)}{\log k}.                               \tag{1}
\]
Consequently no rank-uniform neighborhood of the closed segment \([-1,0]\) can be certified by proving nonvanishing of every one of these deletion partitions there. The physical transform corresponds to \(S=[k]\). This conclusion does not locate any physical zero or decide on which side of \(|u|=1\) the singleton zeros lie.

In the previous single-label notation from SQUARE_AUXILIARY_FIELD_OBSTRUCTION.md, take all fields identically one. Divide the partition by its nonzero empty-system factor, obtaining
\[
 P_k(u)=b_1(u)+\sum_{j=2}^k p_j(u) D_j(u),\qquad
 b_1(u)=\frac{1-u}{1-uk},\quad
 p_j(u)=\frac{(1-u)(-u)k}{(j-uk)(j-1-uk)} .
\]
Let \(u=-1+w/\log k\). For \(w\) in any fixed complex compact set we will prove locally uniformly
\[
      \frac{k}{\log k}P_k(-1+w/\log k)
          \longrightarrow 2\int_0^1 e^{ws}ds .                         \tag{2}
\]
The limit has a simple zero at \(w=2\pi i\), so the result follows by Rouché on arbitrarily small fixed circles there. Equivalently choose the unique zero in one fixed small circle for all large \(k\); its only possible limit point is the central zero. All site denominators remain nonzero near this compact rescaling.

## Uniform asymptotics at the logarithmic scale

Let \(\alpha\) be the bounded root of \(\alpha(k+1-\alpha)=uk\), so \(\alpha=u+O(k^{-1})\). Exact factorization gives
\[
 D_j=\Gamma(1-\alpha)\frac{\Gamma(j)}{\Gamma(j-\alpha)}
       \prod_{m=k-j+1}^{k-1}\frac{m}{m+1-\alpha}.
\]
The last product has modulus at most 1 as \(\Re(1-\alpha)>0\). For \(2\le j\le k/2\) it equals \(1+O(j/k)\) by summing the logarithms of \(1+(1-\alpha)/m\); the sum is \(O(j/k)\). Uniform bounded-shift Stirling estimates give \(\Gamma(j)/\Gamma(j-\alpha)=j^\alpha[1+O(1/j)]\), increasing the constant if \(j\) is bounded. Uniformly for \(j\le k\),
\[
 j^\alpha = j^{-1}e^{w\log j/\log k}\,[1+O(\log k/k)],\qquad
 \Gamma(1-\alpha)=1+O(1/\log k).
\]
Also \(kp_j=2+O(1/\log k+j/k)\) for \(2\le j\le k/2\), by its displayed rational expression, and \(|kp_j|\) is bounded for all \(j\le k\). All constants can depend on the compact \(w\)-set. These estimates give \(|kp_jD_j|\le C/j\) on the entire range, and on the lower half
\[
 kp_jD_j=\frac{2}{j}e^{w\log j/\log k}
       +O\!\left(\frac1j\left(\frac1{\log k}+\frac jk+\frac1j\right)\right).
\]
The lower-half errors sum to \(O(1)\), the upper half contributes \(O(1)\) to either sum, and \(kb_1=O(1)\). Consequently
\[
    kP_k(u)=2\sum_{j=1}^k j^{-1}e^{w\log j/\log k}+O(1).
\]
The sum differs from the integral on \([1,k]\) by \(O(1)\), since the derivative of \(x^{-1}e^{w\log x/\log k}\) is bounded by \(C/x^2\) there. The change of variables \(s=\log x/\log k\) gives (2). Thus (1) is an obstruction already with no external fields and no background shifts, within the auxiliary subset family.
