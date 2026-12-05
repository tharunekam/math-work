# A rational obstruction to using dense paths as signed windows

At the nonattained rational $x=1/10$, the necessary path bounds in the gauge argument admit squarefree prime patterns of probability at least $(\log Z)^{-C}$ whose final ratios stay a fixed distance above $x$. This persists with the rational lower gap $1/(10d)$, denominator threshold proportional to $Z$, no bad bins, and the requirement that every earlier ratio lie above $x$. It isolates the loss in replacing the signed window by a stopped path.

Use natural logarithms. Put $b_j=16^{(3/2)^j}$ for $j\ge0$, and let $J$ be the smallest integer for which
\[
  210\prod_{j<J}b_j=210\cdot16^{\,2((3/2)^J-1)}\ge Z .
\]
For all large $Z$, $b_J$ lies between constant multiples of $Z^{1/2}$ and $Z^{3/4}$ in the sense $cZ^{1/2}\le b_J\le CZ^{3/4}$. The lower bound follows directly from the crossing inequality and the upper one uses its failure at $J-1$. In particular $b_J<Z$ eventually, and $J=O(\log\log Z)$.

Require the selected primes up to 16 to be exactly $2,3,5,7$. In each band $(b_j,b_{j+1}]$, $0\le j<J$, require exactly one selected prime. Finally require no other selected primes through $Z$ (the convention at the single cutoff is immaterial). The probability of exactly one selection in the $j$th band is
\[
 \prod_{b_j<p\le b_{j+1}}(1-1/p)
 \sum_{b_j<p\le b_{j+1}}\frac1{p-1}
 \longrightarrow \frac23\log(3/2)>0.
\]
All initial bands contain a prime by Bertrand's postulate. The final avoidance probability is bounded below uniformly by Mertens' theorem and $\log b_J\asymp\log Z$. The prime coordinates are independent, proving the asserted polylogarithmic lower bound. The same terminal bound holds with $Z^3$ instead of $Z$.

These trajectories have $m\ge Z$. Every dyadic bin is good: only two selected primes occupy each of the first two bins, and after 16 a dyadic bin can meet at most two exponential bands since $b_{j+1}/b_j\ge4$. After the seed, the next selected prime is at most $b_{j+1}$ while the prior product is at least $210\cdot16^{2((3/2)^j-1)}\ge b_{j+1}$. The first prime and the three following seed primes already satisfy $p\le2d$ at the preceding product $d$.

The final ratio obeys
\[
  r_m\ge\frac{48}{210}\left(1-\sum_{j\ge0}b_j^{-1}\right)
       \ge \frac{48}{210}\left(1-\frac1{12}\right)>\frac15 .
\]
Here $b_{j+1}/b_j\ge4$ and $\prod(1-c_i)\ge1-\sum c_i$. Every intermediate $r_d$ is at least $r_m$. Before the first crossing of $Z$ there is a next selected prime $p\le2d$, and
\[
  r_d-r_m\ \ge r_d/p >1/(10d)\ge 1/(20d).
\]
Thus the rational-strengthened separation bound on each remaining loss and even the correct sign for all preceding ratios hold, while every final prefix lies outside the two actual half-windows of width $O(1/Z)$ around $1/10$. Nonattainment is immediate: if a squarefree integer has an odd prime divisor then its totient is even, so its reduced ratio has odd denominator; the remaining ratios are $1$ and $1/2$.

In particular no $o(1/Z)$ estimate for either signed window follows by bounding the probability of this relaxed path event. An additional calculation must distinguish the signed arithmetic defects $10\varphi(m)-m$ at the terminal position. This example concerns the size of the relaxation and implies no derivative statement at $1/10$.
