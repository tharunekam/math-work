# A three-halves dimension bound on the full zero-free matching disk

There is an absolute constant $C$ such that the exponential matching integral is nonzero on $|z|<mn/k$ for all integers $m,n\ge k\ge2$ with
\[
                         \max(m,n)\ge C k^{3/2}.
\]
This improves the [uniform logarithmic dimension bound](uniform-log-rectangle.md). The estimate comes from bounding every centered death-count moment by its factorial times a stage-dependent scale. That scale is $O(k^{-1/2})$ in the last row. The shorter dimension may equal $k$ and the spectral parameter may approach the boundary arbitrarily closely.

Transpose the ordinary board so $m\ge n\ge k$. Write $u=kz/(mn)$, $\theta=k/m$, $\lambda=k^2/m$, $\beta=(n-k)/n$. We may impose $\theta\le1/30$ by increasing $C$. Use the [binomially normalized queue](uniform-quadratic-rectangles.md), with death moments $v_{j,d}=Q_{j,d}/[\binom jd\theta^d]$, $v_{j,0}=1$, $r_j=v_{j,1}$, $r_0=0$. Recall that $|r_j|\le7$. Set
\[
 a_j=\frac{nj}{k(n-k+j)},\quad x_j=1-a_j u,\quad y=d/j,\quad
 T_d=\frac{x_j}{(1-y)x_j+y(1-j/m)},\quad A_d=(1-y)T_d
\]
within row $j$. The earlier pivot bounds give $|T_d|\le3$, $|A_d|\le1-y/3$.

## Degree-one energy

Write $s_j=r_j-r_{j-1}$, $h_j=(j/k)/(1-j/m)$ and $G_j=(j-1)x_j/(1-j/m)$. We prove
\[
             \sum_{j=1}^k \max(|s_j|,|r_j|/j)^2\le C_1/k .
 \tag{1}
\]
The [degree-one increment proof](uniform-log-rectangle.md) gives $|s_j|\le C_2/k$ for $\beta\le1/2$. In that case summation gives the same bound on $|r_j|/j$. For $\beta\ge1/2$, the proof gives
\[
 s_j=B_j s_{j-1}+\Delta h_j/(1+G_j),\qquad
 |B_j|\le B_j(-1)=G_{j-1}(-1)/(1+G_j(-1))
                  \le1-1/(3j),\quad j\ge2.
\]
The last inequality holds because $G_{j-1}(-1)\le G_j(-1)\le2(j-1)/(1-\theta)$. Also $\Re G_j\ge (j-1)(1-j/k)/2$ and $|\Delta h_j|\le 2/k$. Up to $j\le k/2$, the forcing has modulus at most $C_3/(kj)$. Starting at $s_1=h_1$, induction using the contraction gives $|s_j|\le C_4/k$. For $j>k/2$ use $|B_j|\le1$ and bound the forcing by $C_5/[k(1+k-j)]$. Harmonic summation gives
\[
 |s_j|\le(C_6/k)\big[1+\log(k/(1+k-j))\big].
\]
The sum of the squares of the brackets is $O(k)$ by comparison with $k\int_0^1(1+\log(1/x))^2\,dx$. At early stages $|r_j|/j\le C_4/k$ by summing increments; at late stages $|r_j|/j\le14/k$. This proves (1).

## Contraction and translation at the actual mean

Define centered moments $t_{j,d}=\sum_{l=0}^d\binom dl(-r_j)^{d-l}v_{j,l}$. Thus $t_{j,0}=1$, $t_{j,1}=0$. Set $\delta=r_{j-1}-r_j$ and $S_d=\sum_{h=0}^d\binom dh\delta^h t_{j-1,d-h}$. Terms above the old row may be set to zero; at $d=j$ the coefficient of $S_d$ vanishes. Define $D_d=t_{j,d}-S_d$. The exact row identity is
\[
 t_{j,d}=A_d S_d-d T_d(1-1/j)\delta\,t_{j,d-1}
                    + y T_d r_j D_{d-1}.
 \tag{2}
\]
For verification, translating the original row at $r_j$ gives
\[
 (1+d\gamma_j)t_{j,d}
 +d(\gamma_j r_j-1/(kx_j))t_{j,d-1}
   =(1-y)S_d-y r_j S_{d-1},\qquad
 \gamma_j=(a_ju/j-1/m)/x_j .
\]
At $d=1$ the zero centered first moment gives $\gamma_j r_j-1/(kx_j)=(1-1/j)\delta-r_j/j$. This proves (2), including $d=j$. The coordinator suggested this actual-first-moment form.

Write $g=1-|A_d|$. For $d\ge2$,
\[
 y\le3g,\qquad |1-A_{d-1}|\le |1-A_d|\le\sqrt{2g}.
 \tag{3}
\]
Indeed $A_d=Z/(1+Z)$ with $Z=((j-d)/d)x_j/(1-j/m)$ and $\Re x_j>0$. The norm of $1+v x_j$ is increasing for real $v\ge0$, proving the first comparison of the moduli. Also $|1-A_d|^2\le1-|A_d|^2$ by $\Re Z\ge0$. These estimates hold even if the spectral argument approaches the pole tangentially.

## A bound in every degree

Fix $M=10^6$, put $b_0=0$, $e_j=\max(|\delta|,|r_j|/j)$ and $b_j^2=b_{j-1}^2+M e_j^2$. Since $s_1=h_1>0$, $b_j>0$ at every nonempty stage. We show by induction first on $j$ and then on $d$ that
\[
                  |t_{j,d}| \le d!\, b_j^d,\qquad 0\le d\le j.
 \tag{4}
\]
This holds at degrees zero and one. Set $b=b_j$, $\eta=e_j/b\le10^{-3}$. The old row bounds with $b_{j-1}\le b$ imply $|S_l|/(l!b^l)\le e^\eta\le2$. A more precise consequence of the binomial coefficients is
\[
 S_d=t_{j-1,d}+d\delta S_{d-1}+R_d,
 \qquad |R_d|/(d!b^d)\le\sum_{h\ge2}(h-1)\eta^h/h!\le 2\eta^2.
\]
Only terms of degree at least two in the translation remain. Setting $A_0=1$, for $1\le l<d$ the row equation (2) and the induction hypothesis yield
\[
 \frac{|D_l|}{l!b^l}
 \le 2|1-A_l|+3\eta+9\eta
 =2|1-A_l|+12\eta .
\]
Here $D_l=(A_l-1)S_l-lT_l(1-1/j)\delta t_{j,l-1}+(l/j)T_l r_j D_{l-1}$, and $|D_{l-1}|/((l-1)!b^{l-1})\le3$ by the crude triangle bound.

Substitute the precise expansion of $S_d$ in (2), and use $t_{j,d-1}=S_{d-1}+D_{d-1}$. The coefficient of $S_{d-1}$ becomes $-d T_d ((d-1)/j)\delta$. The coefficient of $D_{d-1}$ is $T_d[y r_j-d(1-1/j)\delta]$. Relative to $d!b^d$, these terms are bounded by $6y\eta$ and $6\eta(2\sqrt{2g}+12\eta)$ respectively, by (3). The old $d$-th moment contributes at most $(1-g)(b_{j-1}/b)^d\le(1-g)(1-M\eta^2)$ since $d\ge2$. Thus it is sufficient to verify
\[
 (1-g)(1-M\eta^2)+74\eta^2+18g\eta+17\eta\sqrt{g}\le1 .
 \tag{5}
\]
If $g\ge1/2$, the last three terms total less than $0.04$, while the first term is at most $1/2$. If $g<1/2$, use $17\eta\sqrt g\le g/2+145\eta^2$ and $18\eta<1/4$; the available $M\eta^2/2$ dominates $219\eta^2$. This proves (5) and (4). At $d=j$, $A_d=0$ makes the convention on the old degree $d$ immaterial.

By (1), $b_k\le\sqrt{MC_1/k}$. The exact binomial reexpansion at the terminal mean is
\[
 \sum_{d=0}^k\binom kd\theta^d v_{k,d}
 = (1+\theta r_k)^k\sum_{d=0}^k\binom kd
   \left(\frac{\theta}{1+\theta r_k}\right)^d t_{k,d}.
\]
The leading factor has $|1+\theta r_k|\ge1-7/30>1/2$. The zeroth term in the sum is 1 and the first term is zero. By (4), the total modulus of the remaining terms is at most $\sum_{d\ge2}(2\lambda b_k)^d$, which is less than 1 if $2\lambda b_k\le1/2$. This holds throughout the disk for $m\ge 4\sqrt{MC_1}\,k^{3/2}$. The no-death contribution is also nonzero, completing the proof.
