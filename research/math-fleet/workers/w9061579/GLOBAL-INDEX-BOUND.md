# A uniform square-sum estimate from one fixed digital function

For a positive integer $m$ coprime to 10 put $w(m)=2+\lceil\log_{10}m\rceil$. Write $e(z)=\exp(2\pi iz)$, let $d_i(x)$ be digit $i$ of $\lfloor x/8\rfloor$ with zero padding, and put $E_i(x)=|d_i(x)-d_{i+1}(x)|$, $F(x)=\sum_{i\ge0}10^iE_i(x)$. The maps $E_i$ only use input decimal digits $i,\ldots,i+4$. The digital Fourier and carry properties below refer to Adamczewski–Drmota–Müllner (ADM), sections 7–8, https://adamczewski.perso.math.cnrs.fr/Density.pdf. The fixed-modulus starting point and four-phase witness are from [W125’s distribution theorem](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/distribution/DISTRIBUTION.md). The favorable-position argument for one fixed modulus is also recorded in [W125’s modulus-dependent exponent](https://github.com/tharunekam/math-work/blob/7a4d101173e61cdce0f4cb9c6813b743913f86b4/research/math-fleet/workers/w125/distribution/MODULUS_EXPONENT.md).

**Theorem.** There exist absolute $a,b>0$ and $N_0$ such that for all $N\ge N_0$, all $m\ge3$ coprime to 10 with $w(m)\le a\sqrt{\nu}$, every $0<h<m$ and all real $\theta$, where $\nu=\log_{10}N$,
$$\left|\sum_{1\le n\le N} e(hF(n^2)/m+n\theta)\right|\le N\,10^{-b\nu/w(m)}.$$
The constants $a,N_0$ obtained by the argument are ineffective. No uniformity in the function-dependent implicit constant of ADM is assumed.

The count obtained below gives an upper bound for the original integer indices. It implies convergence of their reciprocal sum. Infinitude remains open. This is a mathematical proof using ADM Theorem 8.5, without a Lean formalization.

## Fourier contraction with position-dependent coefficients

For arbitrary real numbers $c_i$ put $G(x)=e(\sum_i c_iE_i(x))$. The W125 carry proof works for every such $G$, since it compares windows individually, with exponent 1 and constant $10^4$. For a group of three consecutive free input digits starting at position $i$, conditional on the exterior, write $x=H10^{i+3}+V10^i+L$ with $0\le V<1000$. Choose $0\le t<100$ with $125H+t\equiv0\pmod {100}$ and take $V=8(t+j)$ for $j=0,1,10,11$. After division by 8 exactly the two digits at $i,i+1$ alternate among $00,01,10,11$. Every exterior edge cancels in the alternating sum of the four phases. Their common edge contributes $-2c_i$. A real linear Fourier twist also cancels. Whenever $\|2c_i\|\ge1/20$, the conditional normalized three-digit sum has modulus at most the absolute number $r=1-\sin^2(\pi/20)/2000<1$. Any groups separated by at least four fixed input digits have independent factors, since each edge window depends on at most five adjacent digits.

On a contiguous band of positions with $c_i=h10^i/m$, every $w(m)$ consecutive candidate starts include a position with $\|2c_i\|\ge1/20$. Indeed all distances are at least $1/m$; while the distance is below $1/20$ it multiplies by exactly 10 at the next digit. Partition a segment of free digits in this band into blocks of $w(m)+6$ digits and in the first $w(m)$ positions of each full block choose such a start. This gives a factor $r$ per block with the required separation. It works with all other input digits fixed and for all linear twists.

Suppose next that successively increasing cut positions $L_j$ double at least, that the denominators $m_j$ increase, and that band $[L_j,L_{j+1})$ uses $h_j10^i/m_j$. Before the first cut use $10^i/3$. Write $W(t)$ for the largest $w(m_j)$ present at positions $i\le19t+4$, including $w(3)$. If $0\le\alpha\le18\lambda$, the upper half of $[\alpha,\alpha+\lambda)$ meets at most one interior cut since its endpoint ratio is at most 2. At least $\lambda/4-O(1)$ consecutive digits belong to one band. The preceding estimate gives, uniformly in $\alpha$ and real $\theta$,
$$\left|10^{-\lambda}\sum_{u<10^\lambda}G(10^\alpha u)e(-\theta u)\right|\le 10^{-A\lambda/W(\lambda)+B}$$
for absolute $A>0,B>0$. This also gives the analogous inequality for a single constant-denominator phase. Thus the single-band ADM result, for each fixed $m$ separately, implies the claim's bound at all sufficiently large $N$ at that fixed $m$, provided $b$ is sufficiently small. The requisite $N$ may depend on $m$.

## Choice of bands and application of ADM

For sufficiently large $N$, the argument of $\gamma$ in ADM Theorem 8.5 is at least $\nu/25$. Set $d=A/(25\cdot56)$, decrease $A$ if necessary, and fix $b=d/10$. We prove that some $a,N_0$ work for this $b$. Suppose otherwise. Given *any* positive $a_j$ and any lower bound on $N$, there then exist bad parameters $(N_j,m_j,h_j,\theta_j)$ with $w_j=w(m_j)\le a_j\sqrt{\nu_j}$. For a finite set of moduli the preceding single-band estimate already implies our bound at sufficiently large $N$, so we may prescribe $m_j>m_{j-1}$.

Put $\nu_0=100$ and choose $a_j>0$ so small that $100(\nu_{j-1}+100)a_j^2\le b/8$. Choose the bad $N_j$ large enough that all rounding constants below can be absorbed and $\nu_j$ strictly increases. Define
$$L_j=\left\lceil100(\nu_{j-1}+100)w_j\right\rceil.$$
Then $L_jw_j/\nu_j\le b/4$ after rounding. By increasing $N_j$ within the counterexample choices, we can ensure $L_j<\nu_j$ (also immediate from the displayed inequality for small $b$). Hence $L_{j+1}>2\nu_j+10$ and $L_{j+1}>2L_j$. The bands therefore define one fixed function $G$.

Set $\gamma(t)=\max(0,\inf_{s\ge t}\{As/W(s)-B\})$ for $t\ge0$, extended constantly below zero. This is a nondecreasing Fourier bound by the preceding section, using also the trivial bound 1. To see that $\gamma(\nu_j/25)\ge A\nu_j/(25w_j)-B$, consider $s\ge\nu_j/25$. If $W(s)\le w_j$, the inequality is immediate. Otherwise, if the last visible band is $i>j$, then $s\ge(L_i-4)/19$ and consequently $s/W(s)\ge5\nu_{i-1}\ge5\nu_j$. This also proves $\gamma(t)\to\infty$, since $w_j\le a_j\sqrt{\nu_j}$ with bounded $a_j$ and $\nu_j\to\infty$. The carry and Fourier hypotheses of ADM for $c=18$ are now established for this one $G$.

For $1\le n\le N_j$, all $E_i(n^2)$ vanish above $2\nu_j+1<L_{j+1}$. Thus $e(h_jF(n^2)/m_j)/G(n^2)$ is a unit-modulus function of $n\pmod{Q_j}$ for $Q_j=10^{L_j+4}$, since all exceptional coefficients have positions $i<L_j$ and each $E_i$ uses digits through $i+4$. The normalized Fourier transform of any such periodic weight has $\ell^1$ norm at most $\sqrt{Q_j}$ by Cauchy–Schwarz and Parseval. Apply ADM's bound to $G$ at $N_j$ for each resulting linear twist. Its single constant $C_G$ is independent of $j$ and of the twist. We obtain
$$\left|\sum_{1\le n\le N_j}e(h_jF(n^2)/m_j+n\theta_j)\right|\le C_G' N_j(\log N_j)^4\,10^{(L_j+4)/2-d\nu_j/w_j}.$$
The periodic loss is at most $b\nu_j/(8w_j)+O(1)$ in base-10 exponent. The remaining logarithmic factors cost $o(\nu_j/w_j)$ because $w_j=O(\sqrt{\nu_j})$. For large $j$ this contradicts the defining lower bound $N_j10^{-b\nu_j/w_j}$, proving the claim.

## Consequence for actual triangular outputs

With $T(n)=n(n+1)/2$ and the canonical adjacent-digit transform $D$, there is an absolute $c>0$ with
$$\#\{0\le n<N:D(T(n))\text{ is triangular}\}\ll N\exp(-c\sqrt{\log N}).$$
To transfer the Fourier estimate, write $t=2n+1$ and partition by the leading digit and decimal length of $T(n)$. On the resulting $O(\log N)$ intervals the phase $e(h[D(T(n))-F(t^2)]/m)$ is constant. Detect odd $t$ by two linear twists. Prefix endpoints $t<\sqrt N$ cost at most $O(\sqrt N)$ apiece; at larger endpoints use the claim with $a$ reduced by a constant factor. Thus the canonical sums for $0<h<m$, $w(m)\le a'\sqrt\nu$, are $O(N(\log N)10^{-b'\nu/w(m)})$ with $b'>0$.

Choose primes $p\in[P,2P]$ for $P=10^{u\sqrt\nu}$ and sufficiently small fixed $u>0$. For distinct such primes $p,q$, the periodic function $z\mapsto(\frac{8z+1}{p})(\frac{8z+1}{q})$ has mean zero by CRT and Fourier $\ell^1$ norm at most $\sqrt{pq}$. Apply the canonical bound with $m=pq$ to obtain correlation $O(N10^{-c_1\sqrt\nu})$ for some $c_1>0$ after choosing $u$ small compared to $a',\sqrt{b'}$. There are $K\asymp P/\log P$ such primes. For a true triangular output, $8D+1$ is a positive square and is at most $O(N^2)$; at most $O(\log N/\log P)$ of these primes divide it. The sum of its Legendre symbols over the chosen primes is at least $K/2$ for large $N$. Expand the second moment. The diagonal contributes at most $NK$, and the $K(K-1)$ off-diagonal terms each satisfy the preceding correlation bound. Dividing by $K^2/4$ yields the claimed result.

## Uniformity for nearby triangles

The bound is uniform under every integer translation of the output of polynomial size. Fix A>0 and let |v|≤N^A. In the character argument replace 8D+1 by 8(D+v)+1. Translation permutes the residues modulo pq and changes each Fourier coefficient only by a unit phase. Its mean remains zero and its Fourier coefficient norm has the same bound. Whenever D+v is a triangular integer, the new discriminant is a positive square at most O(N²+N^A), so at most O_A(log N/log P) of the chosen primes divide it. The diagonal second-moment bound is unchanged. Thus the count of n<N such that D(T(n))+v is triangular is O_A(N exp(−c√log N)), with one bound for all these v.

In particular there are constants c₁,c₂>0 such that

    #{n<N : min_{j≥0} |D(T(n))−T(j)| ≤ exp(c₁√log N)}
         ≪ N exp(−c₂√log N).

Sum the uniform bound over the integers |v|≤exp(c₁√log N), choosing c₁<c and decreasing c₂ to absorb the fixed factor. The exceptional set includes every exact hit. This almost-everywhere assertion complements the pointwise [growing exclusions on specified rational bands](RATIONAL-MOVING-INTERVALS.md).
