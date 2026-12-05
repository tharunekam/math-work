# A wider zero-free tube after removing independent exponential costs

Let \(C\) be the minimum size-\(k\) matching cost on an independent unit-exponential \(m\)-by-\(n\) board, \(1\le k\le\min(m,n)\), and write \(F(z)=\mathbb E e^{zC}\). All rates and tilts in the theorem use the original cost variable. Set \(b=1+\max(m,n)-k\) and
\[
 M_0=\mathbb EC=\sum_{a+d<k,\ a,d\ge0}\frac1{(m-a)(n-d)}.
\]
For \(x<b\), put \(s=b-x\) and define
\[
 B(x)=\begin{cases}
 \min\{k/s^2,M_0/s\},&x\le0,\\
 \min\{k,bM_0\}/s^2,&0\le x<b .
 \end{cases}
\]
At zero the two expressions agree.

**Theorem.** For every board take the list \(Q=(q_1,\dots,q_k)\) with \(q_i=(m-i+1)(n-k+i)\). When \(\min(m,n)=k\), one may also take \(k\) copies of \(N=\max(m,n)\). For either choice,
\[
 V_Q(x)=B(x)-\sum_{q\in Q}\frac1{(q-x)^2}\ \ge0,\qquad
 |y|\sqrt{V_Q(x)}\le\frac{\pi}{2}\quad\Longrightarrow\quad F(x+iy)\ne0 .
\]
On a saturated board one may use the smaller of the two \(V_Q(x)\). On a \(k\)-by-\(N\) board the repeated-rate list is always at least as strong. For the orientation \(m=k,n=N\), \(q_i-N=(k-i)(N-k+i-1)\ge0\). Under transposition the original list is reversed. The comparison includes \(k=1\). If \(V_Q(x)=0\), the entire vertical line is zero-free.

**Square negative marks.** At \(m=n=k\) and \(x=-Ak\) with \(0<A<1\), using only \(k/s^2\) and the repeated rate gives a guaranteed half-width in \(u=z/k\) of
\[
 \left(\frac{\pi A(1+A)}{2\sqrt{1+2A}}+o(1)\right)k^{-1/2}.
\]
For \(A=1/2\) this coefficient is \(3\pi/(8\sqrt2)\), compared with \(1/\sqrt2\) in the earlier optimal-cone tube. Using \(M_0\to\pi^2/6\) in the displayed theorem improves the new coefficient at this mark to \(\pi/[2\sqrt{\pi^2/3-4/9}]\). These marks and their stated widths lie inside the conjectured disk for large \(k\). The width still tends to zero. On every fixed board as \(x=-T\to-\infty\), the elementary upper bound \(k/(T+b)^2-\sum_{q\in Q}(T+q)^{-2}=O(T^{-3})\) gives a tube of order at least \(T^{3/2}\) if the residual has positive variance.

## Variance available after factorization

Write \(M(x)=(\log F)'(x)\), and use \(\mathbb P_x\) for the probability tilted by \(e^{xC}\). The unused-column optimal-cone inequality gives \(M'(x)=\operatorname{Var}_x(C)\le M(x)/(b-x)\le k/(b-x)^2\). Monotonicity gives \(M(x)\le M_0\) when \(x\le0\). Moreover \(((b-x)M(x))'\le0\), hence \(M(x)\le bM_0/(b-x)\) for \(0\le x<b\). These prove the bound \(\operatorname{Var}_x(C)\le B(x)\). [Optimal-cone and unused-column proof](OPTIMAL_CONE_SPARE_COLUMNS_REFINEMENT.md). [Exact rectangular mean](https://arxiv.org/abs/math/0303214).

For the first list of rates, the antidiagonal factorization gives a distributional identity
\[
 C\ \overset{\rm law}=\ D + \sum_{q\in Q}E_q ,
 \qquad E_q\sim\operatorname{Exp}(q),
\]
where all summands are independent and \(D\) is a finite nonnegative mixture of sums of independent exponentials, allowing zero summands. Indeed the normalized variable is \(u=z/(mn/k)\). The formal minimum-scale formula gives \((mn/k)/[(m-i+1)(n-k+i)]\) at stage \(i\), and the holding transform is \(1/(1-au)\). This identifies the stated *raw* rates. The formal terminal factorization, admissibility and unit residual mass give the product identity in a neighborhood of zero. Uniqueness of the moment generating function gives equality in distribution, which allows negative tilts of arbitrary magnitude. Rank one follows immediately by the minimum-of-exponentials formula. [Minimum scale and residual mass at the checker input](https://github.com/tharunekam/math-work/blob/f9224e1a6674ef1a37beeb80358128cc65e08ce4/research/lefttosolve/arxiv-2602.07563/lean/QueueAntidiagonalWedge.lean). [Terminal factorization and admissibility](https://github.com/tharunekam/math-work/blob/f9224e1a6674ef1a37beeb80358128cc65e08ce4/research/lefttosolve/arxiv-2602.07563/lean/QueueAntidiagonalBounds.lean). [Physical matching integral and checker](PHYSICAL_STRONGER_WEDGE.md).

For the alternative factorization orient the smaller dimension as the \(k\) rows. Subtract each row minimum from its entire row. Each minimum is \(\operatorname{Exp}(N)\), independent of its minimizing column and of the residual row by memorylessness. Rows are independent. Every size-\(k\) matching uses each row once, so the original optimum is exactly the sum of the \(k\) row minima and the residual-board optimum \(D\).

Under a real tilt the independent summands stay independent. Each exponential changes to rate \(q-x\). These rates are positive for \(x<b\), since \(q_i\ge b\). To see the last fact, \(q_i\) is concave as a function of \(i\in[1,k]\), hence minimized at an endpoint. Both \(m(n-k+1)\) and \((m-k+1)n\) dominate \(b\). Equivalently the pinned holding bound yields \(q_i\ge mn/k\ge b\). For the saturated repeated-rate list \(N\ge b\) directly. Subtracting variances gives
\[
 0\le\operatorname{Var}_x(D)
 =\operatorname{Var}_x(C)-\sum_{q\in Q}(q-x)^{-2}\le V_Q(x).
\]
The exponential factors themselves have no zeros on this half-plane.

## Characteristic functions and the boundary

For \(t\in\mathbb R\), \(\cos t\ge\pi/4-t^2/\pi\), with equality precisely at \(t=\pm\pi/2\). Indeed the difference is even, and its derivative on the positive half-line is \(2t/\pi-\sin t\). Sine concavity makes this negative on \(0<t<\pi/2\), and \(\sin t\le1<2t/\pi\) makes it positive beyond \(\pi/2\). The minimum is zero. With \(\mu=\mathbb E_xD\),
\[
 \Re\mathbb E_x e^{iy(D-\mu)}
 \ \ge\ \pi/4-y^2\operatorname{Var}_x(D)/\pi.
\]
The classical variance bound for the first possible characteristic-function zero has coefficient \(\pi/2\). Equal masses at two distinct points attain it. [Fleming's 1973 bound](https://doi.org/10.1007/BF02819419). [Passage-time formulation](https://arxiv.org/abs/quant-ph/0103151).

For the matching residual the nonzero conclusion holds on the displayed closed boundary. In the antidiagonal factorization a positive active exponential in a component makes that component absolutely continuous. Only zero can be an atom of \(D\). For the repeated-rate factorization, condition on all row-minimizing columns. Every remaining nonzero entry is independent and continuous. Each of the finitely many matching costs is either zero or has an absolutely continuous distribution. Thus their minimum also has no positive atoms. Tilting preserves this property. A constant residual gives a nonzero characteristic function everywhere. If the residual is nonconstant, it cannot be concentrated on two distinct points. At a boundary with \(y\ne0\), equality in the pointwise cosine inequality almost surely would require \(D=\mu\pm\pi/(2y)\). This is impossible. Hence the centered real part is strictly positive there as well.

## Independent arithmetic checks

The replay evaluates Wästlund's original triangular recurrence and the independent birth/death event representation to second order at real rational prices. They agree for 200 boards of ranks one through eight at each of six tilts. The checks verify 900 scale conversions and 1,632 residual variance identities, including 432 repeated-rate checks on saturated boards. The exact inequalities include both the elementary cone bound and its rectangular-mean refinement. This establishes an explicit part of the physical zero-free region by ordinary mathematics. The unrestricted disk and a kernel verification of the tube argument remain open. [Exact arithmetic replay](check_residual_variance_tube.mjs). [Replay result](RESIDUAL_VARIANCE_TUBE_REPLAY.json).
