# A logarithmic integral restriction on normalized gap tails

Let $a_1=0<a_2<\cdots$ be an infinite integer $B_3$ sequence with $a_i\le D i^3$, and write $g_i=a_{i+1}-a_i$. On good dyadic ranks $m$ satisfying $a_{2m}\ge2a_m$, define the normalized length carried by large gaps,
$$
 E(t)=\limsup_{\substack{m\to\infty\\m\ {\rm good\ dyadic}}}
       \frac{1}{m^3}\sum_{\substack{m/2\le i<2m\\g_i>t m^2}}g_i,\qquad t\ge1.
$$
This nonincreasing function is bounded above by $8D$. Let $D'=\max(1,D)$, $A=128(D')^{1/3}$, $c=1/(16A)$, and $Q=1+\lceil\log_4(18D')\rceil$. Then
$$
 \int_1^\infty\frac{\log^+(c/E(t))}{t^2}\,dt\ \le\ 129 Q\log 2. \tag{1}
$$
Here the integrand is infinite when $E(t)=0$. Consequently $E(t)>0$ for every $t$, and $\log^+(c/E(t))=o(t)$. Thus for every $\delta>0$ and all sufficiently large $t$, infinitely many good rank blocks have at least $(c/2)e^{-\delta t}m^3$ of their total gap length in gaps greater than $t m^2$.

The integral excludes, for example, an eventual bound $E(t)\le C\exp(-t/\log(2+t))$. It also excludes replacing the denominator in that exponent by a product of any fixed number of successively iterated positive logarithms (for all sufficiently large $t$). These tails decay more slowly than an exponential. The restriction concerns the sequence of dyadic blocks. It allows a fixed block to have only finitely many gaps.

## Discrete thresholds and a common signed interval

For an integer $r\ge1$ set
$$
 T_r=\inf\{t\ge1:E(t)<c\,2^{-Qr}\},
$$
with $T_r=\infty$ when the set is empty. We claim $\sum_{r\ge1}1/T_r\le128$. Fix $n$ and choose arbitrary finite thresholds $u_r$ with $E(u_r)<c\,2^{-Qr}$ for those $1\le r\le n$ having $T_r<\infty$. Discard the other indices. Use a prefix of length $H=2^{3s}$ and dyadic ranks $m_j=8\cdot 2^s2^j$ as in the finite weighted inequality (1) of [ExponentialGapMoments.md](ExponentialGapMoments.md). Take $s$ large compared with $n$ and the finite thresholds. All these ranks lie between $8H^{1/3}$ and $H^{5/12}/4$, and every $u_r m_j^2\le H/4$ for $0\le j<Qn$.

Each block of $Q$ consecutive dyadic ranks contains a good one by the cubic upper and lower growth inequalities. Choose one good rank with $(r-1)Q\le j<Qr$ for each retained $r$. The limsup hypothesis, applied at finitely many fixed $u_r$, gives uniformly at all these ranks for large $s$
$$
 m_j^{-3}S_{m_j}(u_r)\le c\,2^{-Qr}\le \frac{H^{1/3}}{A m_j}.
$$
The second bound follows from $m_j=8H^{1/3}2^j$. All chosen blocks therefore contribute their $1/u_r$ in the finite weighted bound. Equivalently apply its proof to just this subfamily. We obtain $\sum_{r\le n,\ T_r<\infty}1/u_r\le128$. Let each $u_r$ decrease to $T_r$, then increase $n$ to get the claim.

For fixed $t$, define $N(t)=\#\{r\ge1:E(t)<c2^{-Qr}\}$. Monotonicity of $E$ makes each threshold set a ray with endpoint $T_r$ (its endpoint has measure zero). Tonelli gives
$$
 \int_1^\infty N(t)\,\frac{dt}{t^2}=\sum_{r\ge1}\frac1{T_r}\le128.
$$
For any $t$ one has $\log^+(c/E(t))\le Q\log2\,(N(t)+1)$, including the cases $E(t)\ge c$ and $E(t)=0$. This proves (1). Since the logarithm in (1) is nonnegative and nondecreasing in $t$, its value divided by $t$ is at most the integral from $t$ to infinity, which tends to zero. The dyadic length conclusion follows from the definition of the limsup and the extra factor $1/2$.

The finite arithmetic underlying the argument is recorded as three standard-axiom Lean theorems in [GapCellCharge.lean](finite-packing/GapCellCharge.lean). They bound the long-gap length in a sparse cell and give the weighted cell inequality $H\,P\le4d\,C+2K\,S$, where $P$ is the total pair count, $C$ is the signed-crossing count, $K$ is the pair count allowed in one cell, and $S$ is its aggregated long-gap charge. The dyadic selection and integral estimate above are mathematical arguments.
