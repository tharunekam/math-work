# Many nearby pairs of oscillating ordered representation counts

Assume $A\subseteq\mathbb N_0$ solves Erdős 66 with coefficient $c>0$, in the sense that its ordered count $r_A(n)$ satisfies $r_A(n)/\log(n+1)\to c$. Put $L_n=\log(n+1)$, $e_n=r_A(n)-cL_n$, and $\eta=5\cdot10^{-13}$. All logarithms below are natural.

Fix $0\leq\kappa<\sqrt{c(1+\eta)}$. For each large integer $N$, write $\ell=\log N$ and set
$$
 I_N=[N/\ell^2,N\ell]\cap\mathbb N_0,\qquad
 M_N=\max_{n\in I_N}|e_n|,\qquad B_N=\lceil1+M_N\rceil .
$$
Let $P_N$ be the maximum number of vertex-disjoint pairs $m,n\in I_N$ satisfying
$$
 0<|n-m|\leq 2B_N,\qquad |e_n-e_m|>2\kappa\sqrt\ell .
$$
Then
$$
                 \frac{\ell}{N} P_N\longrightarrow\infty .                 \tag{1}
$$

In particular, throughout the stated window the allowed separation $2B_N$ is $o(\log n)$, since $L_n=\ell+O(\log\ell)$ uniformly there and $e_n=o(L_n)$. Also $|L_n-L_m|=o(1)$ for pairs at this separation. Thus the same assertion holds for $|r_A(n)-r_A(m)|$ in place of $|e_n-e_m|$, by applying (1) with a slightly larger admissible $\kappa$. Each pair gives an upward and a downward deviation from its own midpoint. The midpoint can vary with the pair. The conclusion about $e_n$ relative to zero is an absolute-deviation statement.

There are two frequency consequences:
 
* For every such $\kappa$, the number of $n\in I_N$ with $|e_n|>\kappa\sqrt{L_n}$, multiplied by $\ell/N$, tends to infinity. Apply (1) with $\kappa'>\kappa$ below the threshold. At least one member of each disjoint pair exceeds the stated absolute threshold.
* If $X(T)=\#\{n\leq T:|e_n|>\kappa\sqrt{L_n}\}$, then $\limsup_{T\to\infty}X(T)\log T/T=\infty$. Indeed, if $X(T)\leq C T/\log T$ eventually, then $e_n=o(L_n)$ bounds the squared-error contribution on that set by $o(T\log T)$. On its complement the contribution is at most $\kappa^2\sum_{n\leq T}L_n$. This contradicts the [strict mean-square lower bound](strict-square-root-obstruction.md), because $\kappa^2/c<1+\eta$.

## A smooth reference on overlapping short intervals

Suppose that (1) fails along a sequence $N\to\infty$ with $P_N=O(N/\ell)$. Delete the endpoints of a maximum collection of disjoint pairs, and denote the deleted set by $U$. Its cardinality is $2P_N$. Put $B=B_N$, so that $1\leq B=o(\ell)$. On every interval of $2B-1$ consecutive integers inside $I_N$, the remaining $e_n$ have range at most $2\kappa\sqrt\ell$. Otherwise another disjoint pair could be added.

Use the intervals $J_j=[jB,jB+2B-2]\cap\mathbb N_0$ with $j\geq0$ and $J_j\subseteq I_N$. For each such $j$, take $b_j$ to be the midpoint of the extreme $e_n$ on $J_j\setminus U$, or zero if the remainder is empty. Set all other $b_j$ to zero. In particular $|b_j|\leq M_N$. Define the polynomial
$$
 D_B(z)=1+z+\cdots+z^{B-1},\quad
 K_B(z)=D_B(z)^2/B,\quad
 P(z)=K_B(z)\sum_j b_j z^{jB}=\sum_{n\geq0}p_nz^n .
$$
Its support is contained in $I_N$, and $|p_n|\leq M_N$. Indeed, at $n=jB+k$ with $0\leq k<B$, the two possible coefficients of the midpoints $b_j,b_{j-1}$ are $(k+1)/B$ and $(B-k-1)/B$. They are nonnegative and sum to one, with a missing index interpreted as zero. For $n$ at least $2B$ entries from either endpoint of $I_N$ and $n\notin U$, every contributing midpoint approximates $e_n$ within $\kappa\sqrt\ell$. Consequently $|e_n-p_n|\leq\kappa\sqrt\ell$ on that interior remainder.

Fix $1/2\leq s\leq3/2$, put $r=e^{-s/N}$, $x=r^2$, $Z=(1-x)^{-1}$. The arc norm below is normalized by $dt/(2\pi)$. For fixed $\phi=Bt\bmod 2\pi$, the average of $|K_B(re^{it})|$ over the $B$ possible angles $t$ equals
$$
     B^{-1}\sum_{k=0}^{B-1} r^{2k}\leq1.
$$
This is root-of-unity orthogonality applied to $|D_B|^2/B$. The other factor of $P$ has the same modulus at all those angles. Integrating over $\phi$, then applying Cauchy–Schwarz and Parseval, gives
$$
 \|P_r\|_1\leq\left(\sum_j b_j^2r^{2jB}\right)^{1/2}
       \leq M_N(1-r^{2B})^{-1/2}
       \leq M_N\sqrt{1+N/B}=o(\sqrt{N\ell}).                              \tag{2}
$$
The last step uses $B\geq M_N$ and $M_N=o(\ell)$. This estimate controls the effect of the short varying midpoints on all circles at once.

## Weighted squared error and the holomorphic disk

Uniformly in $s$, the tails outside $I_N$ contribute $o(N\ell)$ to $\sum e_n^2x^n$. For the lower tail use $e_n=O(\log(n+2))$, giving $O(N)$. Above $N\ell$ use $x^n\leq e^{-\ell/2}e^{-n/(2N)}$ and $\sum_{n\geq0}\log^2(n+2)e^{-n/(2N)}=O(N\ell^2)$. The latter bound follows from $\log(n+2)\leq\ell+(n+2)/N$ and geometric first and second moments. Inside $I_N$, the deleted set and the endpoint strips have $O(N/\ell+B)$ elements and $|e_n-p_n|\leq2M_N=o(\ell)$. Their weighted squared error is $o(N\ell)$. All other coefficients in the window have squared error at most $\kappa^2\ell$. Hence
$$
            Q_P(x):=\sum_n(e_n-p_n)^2x^n\leq \kappa^2\ell Z+o(N\ell)       \tag{3}
$$
uniformly in $s$ along the chosen sequence.

Write $F(z)=\sum_{a\in A}z^a$, $G(z)=c\sum L_nz^n$, and $S=F(x)$. The radial estimates in the [strict-gap proof](strict-square-root-obstruction.md) give $S^2\sim c\ell Z$ and $\|G_r\|_1=O(\ell^2)$ uniformly for $1/2\leq s\leq3/2$. To see the first uniformity directly, the geometric mean of $L_n$ with weights $x^n/Z$ is $\ell+O(1)$ on this range, as proved in [the finite radial estimates](explicit-band-cutoff.md). The root hypothesis gives $\sum e_nx^n=o(\ell Z)$ by discarding a fixed initial segment before using $|e_n|\leq\epsilon L_n$. In particular $S\asymp\sqrt{N\ell}$.

Set $E=F^2-G-P$. Equations (2) and (3) give $\|G_r+P_r\|_1=o(S)$ and $\|E_r\|_2^2=Q_P(x)\leq(\kappa^2/c+o(1))S^2$. Since $\|F_r^2\|_1=S$, the reverse triangle inequality implies $\|E_r\|_1\geq(1-o(1))S$. This already contradicts $\kappa^2/c<1$. Otherwise expanding the square of $|E_r|/S-1$, applying Cauchy–Schwarz and then the pointwise reverse triangle inequality, yields
$$
 \mathbb E_t\left||F(re^{it})|^2/S-1\right|
       \leq\sqrt{\kappa^2/c-1}+o(1).                                      \tag{4}
$$
The error is again uniform in $s$.

On the disk $D=\{|z-1|<1/2\}$ with normalized area, let $w(z)=(\mathrm{Re}\,z)^{-1/2}$ and $C_N=\sqrt{cN\ell/2}$. Every $f_\theta(z)=F(e^{-z/N}e^{i\theta})/\sqrt{C_N}$ is holomorphic. At $s=\mathrm{Re}\,z$ we have $S/C_N=w(z)+o(1)$ uniformly. By rotation invariance, (4), and $w\leq\sqrt2$, the angle-averaged and area-averaged value of $\big||f_\theta|^2-w\big|$ is at most $\sqrt2\sqrt{\kappa^2/c-1}+o(1)$. The local analytic inequality in the strict-gap proof gives at least $10^{-6}$ for every $\theta$. This forces $\kappa^2/c\geq1+(10^{-6})^2/2=1+\eta$, contradicting the choice of $\kappa$. This proves (1).

The same proof permits any integer block size $1\leq B_N\leq2\ell$ with $M_N/\sqrt{B_N\ell}\to0$. If $e_n=O(\sqrt{L_n})$, every prescribed $B_N\to\infty$ with $B_N\leq2\ell$ qualifies. In fact a fixed separation suffices in that bounded case. If $|e_n|\leq C\sqrt{L_n}$ eventually for a constant $C>0$, there are integers $B=B(A,c,\kappa)$ and a number $\delta>0$ such that, for all sufficiently large $N$, at least $\delta N$ vertex-disjoint pairs in $I_N$ satisfy the two inequalities with separation at most $2B$. To prove this, repeat the preceding contradiction with $B$ fixed and assume the pair count is $o(N)$ on a subsequence. The deleted endpoints cost $o(N\ell)$ because $M_N\leq (C+o(1))\sqrt\ell$. For fixed $B$, the middle bound in (2), divided by $S$, gives a uniform limsup at most $g_B=C/\sqrt{cB}$, using $(1-r^2)/(1-r^{2B})\to 1/B$. If $\kappa^2/c<1-2g_B$, the expanded square would have negative limsup. Otherwise the upper bound in (4) becomes $g_B+\sqrt{\kappa^2/c-1+2g_B}$. As $B\to\infty$ this either gives the negative-square contradiction or gives a limiting disk upper bound strictly below $10^{-6}$. Thus an adequate finite $B$ exists. For it there is no subsequence with pair count $o(N)$, which gives the claimed $\delta$.

These deductions assume the all-integers logarithmic asymptotic. Its existence remains the open root question.
