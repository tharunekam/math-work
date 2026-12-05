# The microscopic first-pole profile for every pair of fixed integer surpluses

Fix nonnegative integers $a,b$, and put $m=k+a$, $n=k+b$, $u=1-t/k^2$. Let $F$ be the physical transform of the minimum matching cost at the argument $(mn/k)u$. Use the symmetric boundary-pivot product $J$ and atom $p_k=k!/k^k$ from [the all-board complement](ALL_BOARD_COMPLEMENT.md). Define by rational continuation
$$
 S_k^{a,b}(t)=F(u)/(p_k J(u)).
$$
On compact subsets of $\Re t>-1/8$ these functions are holomorphic for all sufficiently large $k$ and converge locally uniformly to a symmetric analytic profile $S^{a,b}=S^{b,a}$, with convergence of all fixed derivatives. At $t=0$ the profile equals one. Its real-positive values are given by the following single birth process. Start $I$ at one and increase from $i$ to $i+1$ at rate $t+b i$. Write
$$
 B=\int_0^\infty\exp\left[-\int_0^v (a+I(r))\,dr\right]dv .
$$
Then
$$
 S^{a,b}(t)=
 \begin{cases}
 \mathbb E(1-aB)^{-t/a},&a>0,\\
 \mathbb E\exp(tB),&a=0 .
 \end{cases}                                                     \tag{1}
$$
In particular either order of the two surpluses gives exactly the same expectation. At $a=b=0$ this is the [known square profile](SQUARE_SPACINGS_POISSON_PROFILE.md) after a time change. The limit is for the literal matching integral divided by its symmetric reference factors. Zeros of the limit in $\Re t>0$ would transfer to finite matching zeros inside the conjectured disk. A compact zero-free region of the limit on this half-plane transfers likewise.

## Exact finite reduction

Write $s$ for the number of births, $d$ for the number of preceding deaths and $q=s-d$. The row pivot of the original first-event recursion is
$$
 L_{s,d}=m-d-\frac{mn}{k}\frac{s-d}{b+s}u .
$$
For $s<k$, the branch to the next row has numerator $m-s$, and a death has numerator $s-d$. In the final row the horizon of rate $a$ exits. If the final row starts with $q$ live particles, its value $T(q)$ has $T(0)=1$ and
$$
 (a+qw)T(q)=a+qT(q-1),\qquad w=1-(m/k)u .
$$
Thus $T(q)=B_q D_q$ for $B_q=\prod_{j=1}^q j/(a+jw)$ and
$$
 D_q=1+\sum_{j=1}^q\frac{a\prod_{h=1}^{j-1}(a+hw)}{j!}.
$$
For $a=0$ use $D_q=1$. These are initially identities off the finitely many zero pivots.

For $s<k$ let $X_{s,d}$ be the transform weight leaving row $s$ with $d$ deaths, divided by the no-death prefix $\prod_{r=1}^s (m-r)/L_{r,0}$. Multiplying the incoming flux by the inverse pivot and then by the exit rate gives
$$
 L_{s,d}X_{s,d}=L_{s,0} X_{s-1,d}+(s-d+1)X_{s,d-1}.
$$
The boundary is $X_{s,0}=1$, with zero entries for $d>s$. The second term counts the histories whose previous event was a death in the same row. Define $Y_{s,d}=X_{s,d}B_{k-d}/B_k$. The exact edge recursion and final sum are
$$
 L_{s,d}Y_{s,d}=L_{s,0}Y_{s-1,d}
   +\frac{s-d+1}{k-d+1} L_{k,d-1}Y_{s,d-1},\qquad
 S_k^{a,b}=(k/m)^k\sum_{d=0}^{k-1}Y_{k-1,d}D_{k-d}.                 \tag{2}
$$
Indeed each admitted final population $k-d$ contributes its own $T(k-d)$. The no-death prefix times $B_k$, divided by $J$, is $k!/m^k$ by telescoping the branch and boundary pivot rates. Formula (2) extends across removed boundary poles.

## Convergence at the corner of the array

Set $i=k-s$. Direct multiplication gives
$$
 (b+s)L_{s,d}=\frac{m}{k}bi+d(an/k+i)+\frac{mn}{k^3}(s-d)t.
$$
For fixed $i,d$ the limit $y_{i,d}$ therefore satisfies
$$
 (bi+ad+id+t)y_{i,d}=(bi+t)y_{i+1,d}+(a(d-1)+t)y_{i,d-1},
 \qquad y_{i,0}=1.                                                  \tag{3}
$$
Here $i,d\ge1$. The terminal profile is $S^{a,b}=\sum_{d\ge0}y_{1,d}$.

The following estimates justify both passages to an infinite array. Fix a compact set in $\Re t>-1/8$ and take $k$ sufficiently large that $mn/k^2\le2$. Every interior scaled pivot has real part at least
$$
 (m/k)bi+d(an/k+i)-1/4.
$$
The two scaled coefficient numerators in (2) have respective moduli at most $(m/k)bi+C$ and $(an/k)(d-1)+C$, with $C$ depending only on the chosen compact set and the fixed surpluses. For the second bound use $L_{k,d-1}=a(d-1)/k+(m/k^3)(k-d+1)t$, $b+s\le n$, and $(s-d+1)/(k-d+1)\le1$.

Choose $\rho<1$ close enough to one that $(\rho^{-1}-1)an/k\le1/2$ for all large $k$. For $d\ge D$ with $D$ sufficiently large, the first numerator bound plus $\rho^{-1}$ times the second is at most the pivot lower bound, since $id\ge d$. For $1\le d<D$, at all $i\ge I$ large enough the ratio of the first numerator to the pivot is uniformly below one, by $d\ge1$ and $m/k\le2$. The second ratio is bounded everywhere. Thus at each of these finitely many small $d$ induction in $d$ gives a uniform bound at $i\ge I$ by a geometric series starting at the exterior boundary. There are only finitely many remaining $i<I,d<D$; decreasing $i$, increasing $d$ gives finite bounds there as well. Increase a constant $M$ so these first rows satisfy $|Y_{s,d}|\le M\rho^d$. The two-numerator estimate for $d\ge D$ now propagates the same bound by increasing $s$ and within each row increasing $d$. This gives uniform summability throughout the triangle.

Every subsequential limit on fixed entries is bounded, solves (3), and is unique among bounded arrays. Indeed after agreement at $d-1$ the difference at $d$ satisfies the homogeneous one-step recursion in $i$, whose propagation ratio tends to $b/(b+d)<1$ at infinity. Iteration forces the difference to vanish. Compact normal families and a diagonal subsequence give local uniform convergence of each entry. Here $|w|k$ remains bounded on the compact set, so every summand of $D_q$ is bounded by $C_1^j/j!$. At fixed $d$, $D_{k-d}\to e^a$ by dominated convergence, while $(k/m)^k\to e^{-a}$. The uniform geometric summability of (2) gives the asserted holomorphic limit and derivative convergence. Equation (3) at $t=0$ gives zero at every positive $d$. The finite symmetry follows from the original physical transform, the symmetry of $J$, and the board-independent atom.

## A real stochastic formula and zero transfer

Start the birth process instead at any $i\ge1$, and call the integral $B_i$. The rates grow at most linearly so the pure birth process is nonexplosive. Before the first jump at time $T$, the cost rate is $a+i$. Equivalently
$$
 B_i=\frac{1-V_i}{a+i}+V_i B_{i+1}',\qquad
 V_i=e^{-(a+i)T}\sim\operatorname{Beta}\left(\frac{t+bi}{a+i},1\right),
$$
where the primed variable is independent of $V_i$. The $d$th power has the elementary ordered-time integral for $d$ copies of this discounted reward. Conditioning initially for a time $h$ gives, upon differentiation at zero,
$$
 (t+bi+d(a+i))\,\mathbb E B_i^d=(t+bi)\,\mathbb E B_{i+1}^d+d\,\mathbb E B_i^{d-1}.
$$
The same identity follows by substituting the beta variable into the first-jump equation. Multiplication by $\prod_{r=0}^{d-1}(t+ar)/d!$ identifies the solution with (3) by boundedness and uniqueness at each fixed $d$. Since $0\le B_1\le1/(a+1)$, the binomial series converges absolutely and sums to (1). In particular for real $t>0$
$$
 1\le S^{a,b}(t)\le\exp\{t\min(L_a,L_b)\},\qquad
 L_c=\log(1+c)/c,\quad L_0=1 .
$$
For every finite interval $[0,T]$ there is thus a complex neighborhood on which the finite symmetric residuals are zero-free for all sufficiently large ranks, by compactness and local uniform convergence. In the physical half-plane away from $t=0$, all reference pivots are nonzero; compact subsets of $\Re t>0$ map inside $|u|<1$ at large rank. The stated zero-transfer conclusions follow from the argument principle on a small contour about an isolated zero, or a positive minimum on the compact zero-free set. The general profile's full right-half-plane zero-free property remains open.

The companion exact test compares (2) with the backward recursion at real and nonreal rational marks for all fixed surplus pairs in its stated range. Those checks test the physical normalization and the boundary handling; the convergence and stochastic representation follow from the arguments above.
