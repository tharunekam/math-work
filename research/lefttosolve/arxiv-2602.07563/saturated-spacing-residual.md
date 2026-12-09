# A positive spacing representation of the saturated matching residual

Let $1\le i<m$ and let $C$ denote the minimum full column matching cost for an $m$-by-$i$ matrix of independent unit-rate exponential entries. Write $F_i(z)=\mathbb E e^{zC}$. The following law involves no complex parameters.

Take independent spacings in increasing rank order, with rate $s(1-s/m)$ for each $s=i,i-1,\dots,1$. Let $H_1<\cdots<H_i$ be their successive partial sums. Put
$$
 s_r(t)=\#\{j:H_j>H_r+t\},\qquad A_r(t)=\int_0^t s_r(v)/m\,dv.
$$
Conditional on the spacings, take independent variables $T_r\ge0$ with survival probabilities
$$
 \Pr(T_r>t\mid H)=\frac{s_r(t)}m\,\exp[-t+A_r(t)]\quad(t\ge0).
$$
This is a decreasing, right-continuous survival function vanishing at and beyond $H_i-H_r$. In particular $T_i=0$. If $G$ has the Gamma law with shape $i$ and unit rate, independently of everything else, then
$$
                      mC\ \overset d=\ G+\sum_{r=1}^i T_r .
$$
Removing each column minimum gives a residual matching cost $D$ independent of those minima. Thus $mD\overset d=\sum_r T_r$. Its positive summands have mutually independent indicators with $\Pr(T_r>0)=(i-r)/m$. The times of the positive summands share the spacings.

## Threshold integrals for edge words

For real $0<u<1$, take independent $U_x\sim\mathrm{Exp}(1-u)$ and $V_x\sim\mathrm{Exp}(u)$, with all $2i$ variables independent. Set $L_x=\min(U_x,V_x)$ and define $W=\sum_{x,y}\min(U_x,L_y)$. We first show that the normalized transform $Z_i$ of the [edge-word expansion](saturated-polymers.md), evaluated at $w=(1-u)^{-1}$, equals $\mathbb E e^{W/m}$.

Expand the exponential, write each edge length as the integral of the indicator $t<\min(U_x,L_y)$, and order all times decreasingly. Relabeling edges cancels the factorial. For a particular ordered edge word with times $t_1>\cdots>t_h>t_{h+1}=0$, let $l_j,d_j$ count the used endpoint labels and the marked head labels through its first $j$ letters. On the gap $t_j-t_{j+1}$, exactly $l_j$ independent $U$ thresholds and $d_j$ independent $V$ thresholds must survive. Thus integration over all gaps gives exactly
$$
 \prod_{j=1}^h\frac1{m((1-u)l_j+u d_j)}.
$$
The empty word gives 1. Tonelli applies to all these nonnegative integrands. This proves the identity, including finiteness, by the known word bound $Z_i\le(1-i/m)^{-i}$.

## Conditioning and tilting

The $L_x$ are independent unit-rate exponentials. Given them, $U_x=L_x+J_x E_x$ where the $J_x$ are independent Bernoulli variables of parameter $u$, and $E_x$ are independent exponentials of rate $1-u$, independent of $L$ and $J$. Indeed the clock $V_x$ rings first with probability $u$ independently of the minimum, and on this event the excess of $U_x$ has its original exponential law.

First condition on the values of $L$ and order them. The contribution to $W/m$ when all $J$ are zero equals $B=m^{-1}\sum_{x,y}\min(L_x,L_y)$. If $J_x=1$ for the rank-$r$ label, its independent residual $E_x$ adds $A_r(E_x)$ to $W/m$, using $H_r$ temporarily for the ordered $L$. Integration by parts gives
$$
 \mathbb E e^{A_r(E_x)}=1+\int_0^\infty\frac{s_r(t)}m e^{A_r(t)}e^{-(1-u)t}\,dt.
$$
This uses absolute continuity of $A_r$ and its constancy beyond the last occupied time. Consequently the conditional row factor after averaging the extra clock is
$$
 1+u\int_0^\infty e^{ut}\frac{s_r(t)}m e^{-t+A_r(t)}\,dt
     =\mathbb E[e^{uT_r}\mid H].
$$
The equality on the right is the elementary survival-integral formula, including the atom at zero.

The ordered unit-rate clocks have independent spacings of rate $s$ when $s$ survive. The base exponent $B$ adds $s^2/m$ times each spacing. Tilting their joint law by $e^B$ multiplies its total mass by $P^{-1}=\prod_{s=1}^i(1-s/m)^{-1}$ and changes the spacings independently to rate $s(1-s/m)$. It follows that $Z_i=P^{-1}\mathbb E\exp(u\sum T_r)$. Multiplication by the original reference transform $P(1-u)^{-i}$ yields
$$
                 F_i(mu)=(1-u)^{-i}\mathbb E e^{u\sum T_r}
                 \qquad (0<u<1).
$$
Both sides are finite there. Uniqueness of Laplace transforms establishes the announced law, hence the identity throughout $\Re u<1$. The independent-column-minimum decomposition supplies its residual assertion by cancelling the Gamma factor. Finally, $s_r(0)=i-r$ almost surely. The conditional indicator probabilities are therefore deterministic, so the indicators remain independent after mixing over spacings. In particular $\Pr(\sum T_r=0)=\prod_{j=0}^{i-1}(1-j/m)$, the known probability of distinct minimizing row labels.

The condition $i<m$ is essential to this direct tilt. At $i=m$ the first spacing has zero tilted rate, and the baseline normalizer diverges. The square corner equation is available separately. Although the conditional factors are explicit, the shared random spacings continue to affect their product; this identity alone does not establish the full zero-free disk.
