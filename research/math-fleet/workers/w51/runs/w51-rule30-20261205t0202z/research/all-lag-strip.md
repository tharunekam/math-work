# A quantitative interior discrepancy at every lag

Let $P\ge1$, $H=2^k$, and assume $H\ge P+1$. Ages are nonnegative. The singleton row at age $t$ is supported on the **inclusive** interval $[-t,t]$. Write $d_k$ for the first positive depth at which the age-$H$ row has another black cell left of its right endpoint. Let $Y_s=F^{-s}(1)$ be the inverse moving-edge profiles, with bit zero at the right endpoint.

Define
$$
L=3\cdot2^{P-1},\qquad A=3\cdot2^P+2P.
$$
Consider any block of $L$ consecutive integers $y$ lying in $[A,\min(d_k,H)]$. Then at some $y$ in that block,
$$
x_{H-1}(H-y)\ne x_{H-1-P}(H-y).
$$
In particular this holds for every such block in $[A,k+1]$ for sufficiently large $k$, because $d_k\ge k+1$. The compared sites are nonnegative and strictly inside the two causal cones: $y>P+1$ places $H-y$ strictly below $H-1-P$, and the stated range gives $H-y\ge0$. In a nonempty admissible block the earlier age is positive.

## Inverse-tail bounds

The inverse scan recovers $a_j=y_j\mathbin{\mathrm{xor}}(a_{j-1}\lor a_{j-2})$ from the two memory bits $(a_{j-2},a_{j-1})$. Set $T_2=0$ and $L_2=3$, since $Y_1=1^\infty$ and $Y_2=(100)^\infty$. Suppose $Y_s$, $s\ge2$, is periodic of period $L_s$ from index $T_s$, with a nonconstant tail. A pair of consecutive input digits 01 occurs cyclically. Choose its first index in $[T_s,T_s+L_s-1]$. Immediately after that pair, at some index $b\le T_s+L_s+1$, there are at most two possible scan memories. Indeed an input 0 takes the four memories to 00, 01 or 11; the ensuing input 1 takes those three to 01 or 10.

At the same input phase $b$ on successive rounds the $L_s$-step transition is a self-map of this two-element memory set: its final two digits are 01. Each of its orbits lies on a cycle after at most one further round, of length one or two. From $b+L_s$ onwards the input and memory, and hence the recovered output, repeat after $2L_s$ symbols. One can take
$$
T_{s+1}\le T_s+2L_s+1,\qquad L_{s+1}=2L_s.
$$
The tail of $Y_{s+1}$ is nonconstant because either constant tail maps to an all-white tail, whereas $Y_s$ has a nonconstant tail. Induction yields $L_{P+1}=3\cdot2^{P-1}$ as a valid period. Summing the preperiod bound from $s=2$ through $P$ gives
$$
T_{P+1}\le 6(2^{P-1}-1)+(P-1)=3\cdot2^P+P-7.
$$
At $P=1$ this is the base value zero.

## Transferring to two actual rows

At times $H-s$ and physical positions $H-y$ the depth in the moving frame is $y-s$, provided $y\ge s$. If $y-s<d_k$, the full prefix through that depth has period dividing $H$, so the actual bit is $(Y_s)_{y-s}$. This uses the permutation of that finite prefix and permits the negative time $-s$. Both tests at $s=1$ and $s=P+1$ meet this strict depth bound when $y\le d_k$. The first observed value is always 1. For the second, $y\ge A$ implies $y-1-P\ge T_{P+1}$. In any $L$ consecutive such indices the nonconstant periodic tail of $Y_{P+1}$ contains a zero, proving the discrepancy claim. The lower endpoint $A$ can be reduced to $1+P+T_{P+1}$ whenever that particular preperiod is known.

The interval of tested physical sites lies near the moving right edge. Taking $k\to\infty$ proves an unbounded strip of interior discrepancies for every fixed lag. It does not force the tested interval to contain site zero. The fifteen-row calculation supplies a much denser exact law for lag eight. [Dyadic edge calibration](dyadic-edge-calibration.md) · [Sponsor right-edge prefix periods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean)
