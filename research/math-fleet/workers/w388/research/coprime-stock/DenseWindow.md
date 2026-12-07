# A dense-window version of the full primorial growth question

For an integer cutoff x, write $r(x)=\pi(2x)-\pi(x)+1$. Let $D(x)$ be the least H for which every interval of H consecutive integers has at least $r(x)$ survivors after arbitrary assignment of the prime rows through x. Then
$$Y(x)+1\ \le\ D(x)\ \le\ Y(2x)+1.$$

For the lower inequality, a maximizing cover of length $Y(x)$ has no survivor. For the upper inequality, fix any assignment through x in a block of length $Y(2x)+1$. If fewer than r(x) sites survive, assign a distinct prime in $(x,2x]$ to each such site. This covers the entire block and contradicts the definition of Y(2x). The statement includes the case of an empty reserve band.

In particular for any eventually positive, unbounded, eventually nondecreasing F with $F(2x)\ll F(x)$, the original two-sided estimate $Y(x)=\Theta(F(x))$ is equivalent to $D(x)=\Theta(F(x))$. In the reverse lower direction use D at $\lfloor x/2\rfloor$ and monotonicity of Y, with $F(x)\ll F(\lfloor x/2\rfloor)$ from two applications of doubling for large x. Thus the two-sided root can equivalently be asked for the threshold guaranteeing about $x/\log x$ survivors rather than a single survivor.

There is a direct formula on the actual wheel. Write $Q=\prod_{p\le x}p$, and let $(a_j)_{j\in\mathbb Z}$ be the increasing doubly-infinite periodic sequence of integers coprime to Q, continued by $a_{j+\varphi(Q)}=a_j+Q$. Then
$$D(x)=\max_{0\le j<\varphi(Q)}(a_{j+r(x)}-a_j).$$
Every residue assignment through x is a translate of this wheel by CRT. A length-H window starting at $a_j+1$ contains r(x) units exactly when $H\ge a_{j+r(x)}-a_j$. For a window starting at some later integer before or at the next unit, the r(x)-th unit is no farther away. This proves both directions, including wraparound. For the ordinary maximum gap $Y(x)+1$ the same formula takes r=1. Thus a bound on the maximum moving sum of $r(x)$ consecutive wheel gaps, uniformly over starting units, suffices for any explicit doubling-order candidate. Average behavior alone does not control that maximum. This equivalence supplies no presently known explicit order on its own.

R. C. Vaughan used the minimum number of coprime sites over all translated intervals in equations (1) and (2) of his 1976–77 paper. The dense-window threshold here is the inverse of that count at the dyadic reserve rank. The independently verified finite phase tables and the exact fresh-prime comparison are in [the wheel census](wheels/RANK-LIFT.md). [Vaughan, *On the order of magnitude of Jacobsthal’s function*](https://doi.org/10.1017/S0013091500026560)
