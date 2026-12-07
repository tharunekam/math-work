# Cubic violations between ranks m and 126m

Let $a_1<a_2<\cdots$ be nonnegative integers with the ordinary B₃ property, allowing repeated summands. For every integer $m\ge16384$, the interval $[m,126m]$ contains at least $\lfloor m/301\rfloor+1$ **consecutive** ranks $i$ for which $a_i>i^3$. For $m\ge65536$ the guaranteed run length increases to $\lfloor m/151\rfloor+1$. A shorter window $[m,111m]$ already contains a run of length $\lfloor m/3001\rfloor+1$ for $m\ge16384$. In each case the run beginning at rank $j$ actually continues through $j+\lfloor j/b\rfloor$, where $b$ is the indicated divisor. The statements apply to finite rows long enough to contain the specified window.

The estimates hold at every starting rank in the stated range. In the original counting convention for a positive-integer set $A$, each violating rank $i$ satisfies $|A\cap[1,i^3]|<i$. These are fixed-price results for Erdős 41. The unrestricted root requires all cubic multipliers.

## A scaled integer certificate

Put $K=16$ and $H=4096$. Choose the row length $N$, price $p/q$, and minimum integer dilation $d_0$ from the table. Define $B(r)=\lceil(p/q)\max(K,r)^3\rceil$. We prove that, for every integer $d\ge d_0$, some $Kd\le i\le Nd$ satisfies $q a_i>p i^3$.

| $N$ | $p/q$ | $d_0$ | $m$ at least | Run length | Last rank at most | Excess over upper bound |
|---:|---:|---:|---:|---:|---:|---:|
| 1760 | 1001/1000 | 1024 | 16384 | $\lfloor m/3001\rfloor+1$ | $111m$ | 1934 ppm |
| 2000 | 101/100 | 1024 | 16384 | $\lfloor m/301\rfloor+1$ | $126m$ | 2974 ppm |
| 2000 | 51/50 | 4096 | 65536 | $\lfloor m/151\rfloor+1$ | $126m$ | 2262 ppm |

Suppose the price holds at all ranks in $[Kd,Nd]$. Monotonicity bounds all earlier entries by $a_{Kd}$. Group the base ranks $1,\ldots,N$ into blocks with right endpoints $r$. In the scaled row repeat each rank slot $d$ times, giving each site the charge of its slot and each ordered pair of sites the corresponding pair weight. Every site in a block ending at $rd$ is at most $d^3B(r)$. All of the first $Kd$ sites lie in $[0,d^3 B(K)]$, including when $K$ is internal to a rank block.

Use the uniform integer smoothing on $1,\ldots,d^3H$. Denote its pair-sum energy by $E$. At unit scale write $L=\sum_i\lambda_i$, $Z=\sum_{ij}v_{ij}^2$, $R=\max_i\sum_jv_{ij}^2$, and $X=(4R-2L)_+$. The scaled charges and row norms are $dL$ and $dR$, and the scaled total squared weight is $d^2Z$. The signed discrepancy bound of [the tapered certificate](TaperedUnitHorizon.md) therefore gives
$$
 \frac E d\le 2L+\frac{2Z}{d^2H}+XG_d,
$$
where $G_d$ is the total mass of the normalized triangular kernel on genuine nonzero site differences. We used $C_0\le2d^2 Z$ for the zero discrepancy.

## Old differences at every dilation

Each positive difference $u$ of size at most $d^3H$ has a unique representation $u=x-y$ by the B₂ consequence of B₃. For each of the first $Kd$ sites $z$, except $z=y$, form $s=x+z-y$. This is a positive integer at most $d^3(H+B(K))$. An equality $x+z-y=x'+z'-y'$ gives equality of the triples $(x,z,y')$ and $(x',z',y)$. As $y$ differs from $x,z$, it must equal $y'$. The unordered positive pair is then fixed, so at most two gap-anchor choices give the same $s$. Each positive gap supplies at least $Kd-1$ choices. Both orientations of a gap have kernel weight at most $1/(d^3H)$ per orientation. Hence
$$
 G_d\le\frac{4(H+B(K))}{H(Kd-1)}.
$$
Both correction terms in the upper bound decrease with $d$. It suffices to evaluate that bound at $d_0$.

## Scaling the lower test

At unit scale the native checker places the ordered pair mass of blocks ending at $r,s$ on $B(r)+B(s)+1,\ldots,B(r)+B(s)+H$ and pools adjacent buckets to give a decreasing test, as in [the integer smoothing proof](AdaptiveUnitHorizon.md). All rank, weight and physical endpoints are integers. Write $F=\sum_j\lfloor M_j^2/W_j\rfloor$ for the certified pooled lower numerator.

At dilation $d$, multiply every physical endpoint by $d^3$ and every ordered pair multiplicity by $d^2$. Each unnormalized bucket mass is then $d^5 M_j$ and its width is $d^3W_j$. The same pools have decreasing densities, scaled by $d^2$. Actual pair sums lie to the left of their model upper endpoints, so the same Cauchy–Schwarz argument gives $(d^3H)^2 E\ge d^7\sum_j M_j^2/W_j$. Thus $E/d\ge F/H^2$ for every integer dilation. Every row of the table has $F/H^2$ strictly greater than the upper bound at $d_0$.

## Moving the window to any starting rank

For a row of the table take $d=\lceil m/K\rceil$, and let $b$ denote its run divisor. The violating index $j$ satisfies $m\le Kd\le j\le Nd$. The checker verifies $q(b+1)^3\le p b^3$. Every integer $i$ from $j$ through $j+\lfloor j/b\rfloor$ therefore satisfies $a_i\ge a_j>(p/q)j^3\ge i^3$. Writing $C$ for the window factor and $m_0=Kd_0$, the checker verifies $N(m_0+K-1)(b+1)\le CKm_0b$. Since $(m+K-1)/m$ decreases with $m$, the entire run ends by $Cm$.

Consequently every complete window $[m,126m]$ with $m\ge65536$ has harmonic mass at least $1/152$ in violating ranks. The run contains at least $j/151$ terms and each is at most $152j/151$. Using disjoint windows $[127^t m,126\cdot127^t m]$ gives lower logarithmic Banach density at least $1/(152\log127)$ for the violating ranks. Indeed an arbitrary integer interval $[x,y)$ of large logarithmic length contains $\lfloor\log(y/x)/\log127\rfloor$ such windows when $x\ge65536$. Raising a smaller starting point to 65536 costs a uniformly bounded initial logarithmic length.

## Consecutive shortfalls for the original counting function

Let $A(T)=|A\cap[1,T]|$ for an infinite positive-integer B₃ set. Every integer interval $[X,2000000X]$ with $X\ge2^{48}$ contains at least $\lfloor X/100\rfloor$ consecutive integers $T$ satisfying
$
 101 A(T)^3<100T,\qquad
 \frac{A(T)}{T^{1/3}}<\left(\frac{100}{101}\right)^{1/3}.
$
Indeed choose $d=\lceil X^{1/3}/16\rceil$. Then $d\ge4096$ and $d\le(1+1/4096)X^{1/3}/16$. The third certificate supplies $16d\le j\le2000d$ with $50a_j>51j^3$. For every integer $T$ in $[101j^3/100,51j^3/50]$, the $j$th element exceeds $T$, so $A(T)<j$ and the displayed inequality follows. This physical interval has length $j^3/100\ge X/100$. Its lower endpoint is at least $X$, and its upper endpoint is at most $2000000X$ by the exact integer inequality
$
 51(2000\cdot4097)^3\le 50\cdot2000000(16\cdot4096)^3.
$

An independent audit visits all 11,097,600 ordered individual base-rank pairs for the three certificates. It accumulates changes of slope at the start and end of each smoothing interval, reconstructs cumulative mass from its slope and first moment, and checks the resulting pool counts, costs, masses and strict margins against the committed results. Run `node audit_clamped_cubic_windows.js` for this second calculation.

Run `node verify_clamped_cubic_windows.js`. The [integer results](receipts/clamped-cubic-windows.json) give each lower numerator, upper fraction, and full rank-pair normalization. The exact finite arithmetic and the mathematical scaling proof above establish these windows. Pinned Lean 4.33.1 now checks the four-block autocorrelation identity, all three moving-run deductions from their stated shell hypotheses, and the integer physical counting deduction from the 51/50 shell. The numerical energy estimates that supply those shell hypotheses still require a Lean proof.
