# A residue-distribution reduction at polynomially growing moduli

Let $a_1<a_2<\cdots$ be any infinite Sidon sequence of natural numbers, with doubled summands included. Given any $\varepsilon>0$, for almost every $\alpha\in(2,2+\varepsilon)$ the integers $b_i=\lfloor\alpha a_i\rfloor$ form an increasing Sidon sequence and satisfy, for every $0<\gamma<2/5$,
$$
\max_{1\le m\le N^\gamma}\ \max_{0\le r<m}
\left|\frac{m}{N}\#\{i\le N:b_i\equiv r\pmod m\}-1\right|
\longrightarrow0.
$$
Writing $L(A)=\liminf_{x\to\infty}|A\cap[1,x]|\sqrt{\log x /x}$, one has exactly $L(B)=L(A)/\sqrt\alpha$. Thus proving the Erdős zero-liminf statement for sequences satisfying this single distribution condition would prove it for every Sidon sequence. The modulus bound is in terms of the number of marks through the cutoff. The argument is unconditional, including when the input has zero lower limit.

## Dilation and counting

For every real $\alpha\ge2$, an equality between two pair sums of the $b_i$ yields $|\alpha(a_i+a_j-a_k-a_l)|<2$ by writing each dilated number as the sum of its floor and fractional part. Thus the integer base sums agree, and the Sidon condition recovers their unordered pairs. Strict increase follows from the lower bound on $\alpha$.

For a natural cutoff $x$, the condition $b_i\le x$ is exactly $a_i<(x+1)/\alpha$. Positive marks stay positive, and zero maps to zero. Thus $B(x)=A(\lceil(x+1)/\alpha\rceil-1)$, where counts on either side exclude zero. The input cutoff equals $x/\alpha+O(1)$ and runs through every sufficiently large integer, since it tends to infinity in increments of zero or one. Writing $y=\lceil(x+1)/\alpha\rceil-1$, the factor converting $A(y)\sqrt{\log y/y}$ to $B(x)\sqrt{\log x/x}$ is $\sqrt{(y/x)(\log x/\log y)}\to1/\sqrt\alpha$. The same identity holds for upper limits.

## Fourth moment on a bounded multiplier interval

Fix a bounded interval $I\subset(2,\infty)$ of positive length and write $e(t)=\exp(2\pi it)$. For integers $N\ge2$, $m\ge1$, $h\ge1$ put
$$
S_h(\alpha)=\frac1N\sum_{i\le N} e(h\alpha a_i/m).
$$
An unordered base pair sum has a unique representation, so each ordered-pair multiplicity is at most two. Let $T$ be the set of pair sums of the first $N$ marks. Expanding the fourth power and integrating, the equal-sum terms contribute at most $2|I|N^2$ to $N^4\int_I |S_h|^4$. Every distinct pair of sums $s,t$ contributes in absolute value at most $4m/(\pi h|s-t|)$ by elementary integration. For a fixed $s$, ordering the distinct integers on either side of $s$ bounds $\sum_{t\ne s}1/|t-s|\le2(1+\log |T|)$. As $|T|\le N^2$, we obtain
$$
\|S_h\|_{L^4(I)}\ll_I N^{-1/2}\bigl(1+(m/h)\log(2N)\bigr)^{1/4}.\tag{1}
$$

## A short interval estimate uniform over residues

It suffices to consider $2\le m\le N$. The residue $b_i\bmod m$ is $r$ precisely when $\{\alpha a_i/m\}$ lies in the half-open arc $J_r=[r/m,(r+1)/m)$ of the unit circle. Put $\delta=1/(4N^2)$. Let $K_\delta$ be the convolution of two unit-mass interval densities supported on $[-\delta/2,\delta/2]$ in the circle. It has support in $[-\delta,\delta]$, total integral one, and Fourier coefficient at $h\ne0$ bounded in modulus by $\min(1,(\pi\delta|h|)^{-2})$, by direct integration of each interval density.

Enlarge or shrink $J_r$ by $\delta$ at each end and convolve the resulting indicator with $K_\delta$. The two resulting continuous functions bound the half-open interval indicator above and below, including at its endpoints. Their constant Fourier coefficients are $1/m\pm2\delta$. Their nonconstant Fourier coefficients are bounded, independently of $r$, by
$$
C\min(2/m,1/|h|)\min(1,(\delta |h|)^{-2}).
$$
Indeed an interval indicator of length $u$ has Fourier coefficient at most $\min(u,1/(\pi|h|))$, and the enlarged length here is at most $2/m$. Absolute convergence allows termwise averaging. Consequently the maximum over $r$ of the absolute difference between the empirical interval mass and $1/m$ is bounded by $2\delta$ plus twice the sum over $h\ge1$ of the displayed weights times $|S_h(\alpha)|$.

Apply the triangle inequality in $L^4(I)$ and (1). For $1\le h\le m$ use the coefficient bound $2/m$ and $\sum_{h\le m}(m/h)^{1/4}\ll m$. This part, after the common $N^{-1/2}$, costs $O_I(\log^{1/4}(2N))$. For $h>m$ the fourth root in (1) is $O(\log^{1/4}(2N))$, and $\sum_{h>m}h^{-1}\min(1,(\delta h)^{-2})\ll \log(2N)$. Thus, with $C_{N,m,r}=\#\{i\le N:b_i\equiv r\pmod m\}$,
$$
\left\|\max_{r<m}|C_{N,m,r}/N-1/m|\right\|_{L^4(I)}
\ll_I \frac{\log^{5/4}(2N)}{\sqrt N}.\tag{2}
$$
The modulus $m=1$ contributes zero discrepancy.

## From geometric subsequences to every rank

For $1\le M\le N$, bound the fourth power of the maximum by the sum of fourth powers. Equation (2) gives
$$
\int_I\max_{m\le M}\max_{r<m}|m C_{N,m,r}/N-1|^4\,d\alpha
\ll_I \frac{M^5\log^5(2N)}{N^2}.\tag{3}
$$
For fixed $\lambda>1$, $N_k=\lfloor\lambda^k\rfloor$, and $M_k=\lfloor N_k^\eta\rfloor$ with $0<\eta<2/5$, the right side is summable over $k$. Integration of the nonnegative series shows that the discrepancies tend to zero for almost every $\alpha$ along $N_k$. Intersect these full-measure sets over rational $0<\eta<2/5$ and over $\lambda=1+1/j$, $j\ge1$.

Now fix any $0<\gamma<2/5$ and choose rational $\gamma<\eta<2/5$. For $N_k\le N\le N_{k+1}$ and sufficiently large $k$, all $m\le N^\gamma$ are at most $N_k^\eta$. Monotonicity of $C_{N,m,r}$ in $N$ bounds $m C_{N,m,r}/N$ below by $(1-o(1))N_k/N_{k+1}$ and above by $(1+o(1))N_{k+1}/N_k$, uniformly over all such $m,r$. Sending $j$ to infinity proves the claim at every rank.

## Additional fixed frequencies

Given any prescribed countable set $\Gamma$ of noninteger real frequencies, the same dilation can also satisfy $N^{-1}\sum_{i\le N}e(\theta b_i)\to0$ for every $\theta\in\Gamma$. Rational noninteger $\theta$ are covered by residue equidistribution. For fixed irrational $\theta$, almost every $\alpha$ makes $(\{\alpha a_i\},\{\theta\alpha a_i\})$ uniformly distributed on the two-dimensional torus. Indeed each nontrivial integer character evaluates at $(u+v\theta)\alpha a_i$ with nonzero coefficient. Orthogonality on a full period of the multiplier gives second mean $1/N$, implying almost-everywhere convergence of the averages first on square ranks and then all ranks by interpolation. Rescaling the multiplier and intersecting the countably many full-measure events proves the assertion by the Fourier criterion. The function $(x,y)\mapsto e(y-\theta x)$ on the unit square is Riemann integrable, has integral zero, and takes the value $e(\theta b_i)$ along this sequence. A final countable intersection handles $\Gamma$.

## A perfect difference set with polynomial residue equidistribution

Combine the dilation with the [quarter-density perfect difference construction](PERFECT-DIFFERENCE-OVERLAP.md). Given an infinite Sidon sequence $a$, a prescribed finite Sidon prefix $F$, and $\varepsilon>0$, one obtains a perfect difference set $P$ beginning with $F$, with all the polynomial residue-equidistribution conclusions above, and
$$
L(P)=\frac{L(A)}{4\sqrt\alpha}\qquad\text{for some }2<\alpha<2+\varepsilon.
$$
Every positive gap occurs exactly once in $P$. In particular the original zero-liminf statement is equivalent to its restriction to this class, for any one prescribed finite Sidon prefix. This is a reduction to a subclass; proving the zero lower limit there remains necessary.

For the additional uniformity needed in the composition, let $B$ be the dilated set and let $I_0=(3/8,5/8)$ be the arc used in the perfect difference construction. Use a second multiplier $\beta$ to select marks $b_i$ with $\{\beta b_i\}\in I_0$. Write $K_{N,m,r}$ for the number of marks of $B$ of residue $r$ among its first $N$. If $m\le N^\eta$ with any fixed $\eta<2/5$, these numbers are uniformly $(1+o(1))N/m$.

For any collection of $K$ of these marks, $x_1,\ldots,x_K$, full-period integration gives
$$
\int_0^1\left|K^{-1}\sum_{i=1}^K e(h\beta x_i)\right|^4\,d\beta\le 2/K^2\qquad(h\in\mathbb Z\setminus\{0\}).
$$
Indeed the integral counts ordered pair-sum collisions and the group inherits the Sidon property. Fix an arbitrary tolerance $u>0$. Use the upper and lower smooth interval bounds from the preceding proof, now at a fixed sufficiently small smoothing width so their integrals differ from $1/4$ by less than $u/2$. Their absolute Fourier coefficient sums are bounded solely in terms of $u$. The $L^4$ triangle inequality and the fourth-moment bound show that the measure of $\beta$ for which the selected proportion in this group differs from $1/4$ by more than $u$ is at most $C_u/K^2$.

Summing over the groups for all $m\le M=N^\eta$ and $r<m$ bounds the measure of any failure by
$$
C'_u\sum_{m\le M} m(m/N)^2\ll_u M^4/N^2.
$$
This is summable on every geometric subsequence. Intersect the resulting full-measure events over positive rational tolerances, rational exponents $\eta<2/5$, and the geometric ratios from the preceding proof. Interpolation by monotonicity shows that almost every $\beta$ selects $(1+o(1))N/(4m)$ marks in each group, uniformly for $m\le N^\gamma$, $\gamma<2/5$, at every $N$. The full-measure set intersects the multiplier interval for the prescribed prefix and the other full-measure conditions needed in the perfect difference construction.

Choose its allowed edit bound with $\omega(x)=1+\sqrt{B(x)}$. At cutoff $x$ the resulting perfect difference set differs from the circle selection on $o(\sqrt{B(x)})$ marks. This is $o(B(x)/m)$ uniformly for $m\le B(x)^\gamma$, $\gamma<2/5$. Thus the residue counts through $x$ are $(1+o(1))B(x)/(4m)$ uniformly there, and $P(x)\sim B(x)/4$. Replacing $B(x)/4$ with $P(x)$ and evaluating at every mark of $P$ proves the advertised rank-cutoff distribution. A possible zero mark changes counts by at most one. The exact critical-lower-limit factor follows from $P(x)/B(x)\to1/4$ and the dilation identity.

## A finite obstruction to terminal-window arguments

Fix $D\ge1$. If $2^J=o(H)$, there are families of tuples of length $n=2^H+1$ satisfying all caps at $k=H-J,\ldots,H$, whose normalized log counts tend to infinity. They extend to infinite Sidon sequences with the preceding polynomial residue uniformity, with error thresholds independent of the tuple or $H$. Each tuple also has a polynomially uniform perfect difference set extension by the preceding theorem, using this tuple as prescribed prefix. Error thresholds for that second extension may depend on the tuple. The missing caps are unrestricted.

For the uniform thresholds, fix $0<\eta<2/5$, $0<s<(2-5\eta)/5$, and $s<1/u<\min(1,2-5\eta-4s)$. On $I=(2,3)$ use (3) at $N_j=\lfloor j^u\rfloor$, $M_j=\lceil2N_j^\eta\rceil$. The probability that relative discrepancy exceeds $N_j^{-s}$ is $O(N_j^{5\eta-2+4s}\log^5(2N_j))$, summable uniformly over inputs. Since $N_{j+1}/N_j=1+O(N_j^{-1/u})$, interpolation gives error $O_{u,s}(N^{-s})$ for all $N$ beyond a common threshold and $m\le N^\eta$ outside an exceptional set of arbitrarily small measure. Take $\eta_l\uparrow2/5$ and thresholds making the total exceptional measure less than $1/2$. For each infinite Sidon input at least half the multipliers then realize the same collection of bounds.

Put $t=\lfloor\sqrt{D(H-J+1)/(64\,2^J)}\rfloor\to\infty$. Choose an odd prime $nt<p<2nt$ by Bertrand's postulate and use the increasing Sidon marks $v_j=2pj+(j^2\bmod p)$, $0\le j<p$ (the [quadratic-root proof](UNIFORM-PREFIX.md) includes doubles). In each block $it,\ldots,(i+1)t-1$, $0\le i<n$, select one mark. Extend each of the $t^n$ prefixes to an infinite Sidon sequence by appending marks more than twice the current maximum. Averaging the preceding uniform measure estimate gives one $\alpha\in(2,3)$ good for at least $t^n/2$ choices. Floor dilation is injective on integers, so their images are distinct. At rank $i\ge1$ the source mark is at most $2p(i+1)t+p\le5nt^2(i+1)$, hence its image is at most $30nt^2i$. At $i=2^k$ with $k\ge H-J$, $n/i\le2^{J+1}$ and $k+1\ge H-J+1$, giving $30nt^2i\le D(k+1)i^2$. Finally $2^{-H}\log(t^n/2)\to\infty$. Thus short terminal windows admit many tuples, even with the full residue condition and uniform finite thresholds.
