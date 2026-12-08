# An ambient finite-Fourier proof of simultaneous short square and cube returns

Let $d,Q\ge1$ be integers and fix real $\alpha_1,\ldots,\alpha_d$. For $s=2$ or $3$ there is an integer $1\le n\le N_0$ with $\max_i\|n^s\alpha_i\|\le1/Q$, where
$$L=8Q,\quad m=16d^2L,\quad W=mL,\quad D=(2^{100}(d+1)W)^{d+1},\quad N_0=D^{64(d+1)}.$$
Thus $\log_2 N_0\le64(d+1)^2[110+3\log_2(d+1)+2\log_2(Q+1)]$. The proof uses finite Fourier weights in the original coordinate torus. Its success event always asks for a point close to an arbitrary ambient integer vector. This permits the same finite weights and scale to be used at all ranks.

## A finite test in the ambient coordinates

Put $P(t)=L^{-1}\sum_{j=0}^{L-1}e(jt)$ and $F(x)=\prod_{i=1}^d |P(x_i)|^{2m}$. Write $P^m$ as a sum with nonnegative coefficients $\pi_j$. They sum to one and are supported on $0\le j\le m(L-1)$. Cauchy–Schwarz gives $\sum_j\pi_j^2\ge1/W$. Multiplying all $d$ factors yields a nonnegative Fourier weight system $w_k$ on the integer vectors with $|k_i|\le W$, with $\sum_k w_k=1$ and $w_0\ge W^{-d}$. If any coordinate has distance at least $1/(2Q)$ to the integers, the normalized geometric sum in that coordinate is at most $Q/L=1/8$. Hence $F\le8^{-2m}<W^{-d}/4$ there. Indeed $\log_2W=4+2\log_2d+2\log_2L\le8dL$ and $m=16d^2L$.

A rank state consists of independent previously selected integer rows, their common real kernel $V$, an arbitrary vector $u\in V$ and a horizon $N$. If some $1\le n\le N$ satisfies $\max_i\|n^su_i\|\le 1/(2Q)$, stop. Otherwise the mean of $F(n^su)$ is at most $W^{-d}/4$. Every $k$ which annihilates $V$ gives a constant phase equal to one, and these frequencies include zero. Therefore some integer vector $k$ in the support which does not annihilate $V$ has
$$\left|N^{-1}\sum_{n=1}^N e(n^s k\cdot u)\right|\ge W^{-d}/2\ge1/D.$$
Otherwise the real part of the mean is at least $w_0-W^{-d}/2$. No claim of equidistribution on $V$ is required.

## A bounded integral correction

Suppose there are $r<d$ independent old rows. Choose $r+1$ columns with nonzero minor for the old rows followed by $k$; this exists by the rank condition. The signed vector $v$ of the $r$-row cofactors on those columns, extended by zero to all other coordinates, is orthogonal to all old rows. Reverse its sign if necessary so that $g=k\cdot v>0$. By expansion along the last row, $g$ is the absolute value of the selected nonzero integer determinant. The elementary Leibniz bounds give $1\le g\le (r+1)!W^{r+1}\le D$ and $\max_i|v_i|\le r!W^r\le D$. The rank-zero row set uses the empty minor equal to one.

Use the sharp scalar inverse at amplitude $1/D$ on the actual interval $1,\ldots,N$. Shifting the polynomial argument down by one gives the zero-based input of the stock research lemmas, preserving its leading coefficient. Worker 0559653e supplies the quadratic estimate and 99d49a22 supplies the cubic estimate. With $N\ge D^{64}$, either instance gives integers $1\le q\le D^{11}$ and $a$ with
$$|q\,k\cdot u-a|\le D^{33}/N^s.$$
Neither inverse requires a zero choice of the lower polynomial terms. Set $b=qg$ and
$$u_{\rm raw}=b^s u-b^{s-1}a v,\qquad
 u'=u_{\rm raw}-b^{s-1}(q\,k\cdot u-a)v.$$
The change belongs to $V$ and direct evaluation gives $k\cdot u'=0$. Thus the new kernel loses one dimension. Each removed coordinate is at most $D^{58}/N^s$: use $b\le D^{12}$, $s\le3$, and $|v_i|\le D$.

Set $N'=\lfloor N/D^{32}\rfloor$. A child hit at $n'\le N'$ lifts to $n=bn'\le N$. The term $(n')^s b^{s-1}a v$ is an integer vector, so the child comparison integer can simply be translated by it. The additional error in each ambient coordinate is at most $D^{58-32s}\le D^{-6}\le1/(2dQ)$. The integer approximant to $u'$ need not lie in the new rational subspace, since only its ambient coordinates are used when lifting.

With $N_0=D^{64(d+1)}$, after $j\le d$ drops the horizon remains at least $D^{64(d+1)-33j}\ge D^{64}$; the extra factor $D$ covers flooring. At rank zero the current vector is zero and $n'=1$ suffices. Lifting back at most $d$ times adds at most $1/(2Q)$ to the initial physical tolerance $1/(2Q)$.

The finite coordinate filter and integer-cofactor substitution remove the dependencies on Gaussian Poisson summation over arbitrary real subspaces, dual-lattice covolume, and primitive vector completions in the earlier paper proof. This note is a mathematical derivation. The full theorem still requires a kernel check of the scalar roots and formal assembly of the finite Fourier alternative and the rank drop.
