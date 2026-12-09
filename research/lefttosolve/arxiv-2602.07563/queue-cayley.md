# Wästlund's full matching-cost transform: queue recurrence in disk coordinates

The target is Conjecture 11 of [Wästlund](https://arxiv.org/abs/2602.07563), for every $1\le k\le m,n$. The following finite recurrence is valid for $m>k$, including $n=k$. It supplies an exact obstruction to a pathwise proof and leaves the full zero-free assertion open. The predecessor derived the [death queue from Theorem 8](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/queue/derivation.md).

Let $u=kt/(mn)$, $a_i=ni/[k(n-k+i)]$, and $w_i=(1-a_i u)^{-1}$. The zero-death contribution through stage $i$ is
$$
 H_i=\prod_{j=1}^{i}\frac{m-j}{m}(1-a_j u)^{-1}.
$$
Normalize the joint transform through stage $i$, on the event of exactly $d$ total deaths, by $H_i$, and call the result $Q_{i,d}$. Then $Q_{i,0}=1$, with $Q_{i,d}=0$ outside $0\le d\le i$, and
$$
 \left(1-\frac d i+d\left(\frac1i-\frac1m\right)w_i\right)Q_{i,d}
 =Q_{i-1,d}+\frac{i-d+1}{m}w_i Q_{i,d-1}.
$$
In particular $F(t)=H_k\sum_{d=0}^{k}Q_{k,d}$. For the derivation substitute $j=i-d$ into the predecessor's endpoint recurrence. Divide by $m(1-a_i u)H_i$, using $H_i/H_{i-1}=(m-i)/[m(1-a_i u)]$. The expression multiplying $Q_{i,d}$ is $[(m-d)-(m/i)(i-d)a_i u]/[m(1-a_i u)]$. This simplifies to the displayed expression. Within the unit disk $\Re w_i>1/2$, so its real part is positive. At $m=k$ the final normalizing factor $H_k$ vanishes and a different normalization is required.

## One-death trajectory phases

Suppose $n=k\ge4$ and $m>k$, so all $w_i=w=(1-u)^{-1}$. For $r=1,\ldots,k$, use the trajectory with a single death at stage $r$, followed by no further deaths. Every such trajectory has positive probability. Before and at the first holding at stage $r$ its scale is 1. Thereafter its positive or zero holding scales are
$$
 b_i=\frac{m(i-1)}{i(m-1)},\qquad i=r,\ldots,k.
$$
Thus the trajectory's complex transform, up to its positive probability, is $T_r=(1-u)^{-r}\prod_{i=r}^k(1-b_i u)^{-1}$. In particular $T_{r+1}/T_r=b_r+(1-b_r)w$. All rays can be divided by a common nonzero factor $T_1$.

Choose $w=1+8\mathrm i$, so $u=(64+8\mathrm i)/65$ is strictly inside the disk. Put $c_i=1-b_i=(m-i)/(i(m-1))$. Then $T_3/T_1=(1+8\mathrm i)(1+8c_2\mathrm i)$ is in the second quadrant, since $c_2\ge3/8$. The product $T_4/T_1=(T_3/T_1)(1+8c_3\mathrm i)$ is in the third quadrant. Its real part is $1-64(c_2+c_3+c_2c_3)<0$, and its imaginary part is $8(1+c_2+c_3-64 c_2c_3)<0$. Indeed $c_2\ge3/8$, $c_3\ge1/6$, and $1+c_2+c_3\le1+1/2+1/3<4\le64c_2c_3$.

The three rays $T_1,T_3,T_4$ surround zero strictly. After division by $T_1$, positive multiples of the last two cancel their imaginary parts and have negative real sum; a positive multiple of 1 completes a zero sum. For $m=5,k=n=4$, the three representatives are $1,-23+11\mathrm i,(-113-59\mathrm i)/3$ and have the positive dependence with coefficients $2600,59,33$. This obstructs any common-rotation half-plane certificate based on the separate positive-probability paths, including in arbitrarily large rectangles. Their actual path probabilities are fixed by the model, so the positive dependence does not determine the full transform.

One remaining way to use the recurrence is to control the actual sum over death counts, retaining its exact coefficients. A proof for arbitrary independent complex choices of the $w_i$ would be stronger than needed. The matching specialization uses the single complex $u$ above. The independent open obligations include the uniform spectral bound from the predecessor's determinant formula and the Lean identification of the registered integral with the rational transform.
