# An arbitrary-cut inequality for degrees of global square-free cube extremizers

Fix $n\ge1$, put $N=2^n$, and let $H\subseteq Q_n$ have the maximum
possible number of edges subject to containing no four-cycle. Write
$\rho=2e(H)/(Nn)$, $r_e=\mathbf 1_{e\in E(H)}$, and
$F(x)=d_H(x)-\rho n$. Degree energy plays no role in this result. Fourier
coefficients use the uniform probability measure on vertices.

## Trial replacement on an arbitrary vertex set

For any vertex subset $U$, let $a=e_H(U)$ and $b=e_Q(U)$ count internal
edges, and let $c=e_H(U,U^c)$ and $h=e_Q(U,U^c)$ count crossing edges.
Keep the original subgraph on $U^c$, delete all crossing edges, and place
the restriction of a uniformly random cube-automorphic copy of $H$ on $U$.
The resulting graph is a disjoint union of square-free graphs. Each cube
edge belongs to the random copy with probability $\rho$, by edge
transitivity. Comparison of the expected edge count with the global maximum
gives $a+c\ge\rho b$. Apply the same argument to $U^c$ and use
$e(H)=\rho e(Q_n)$ to get $a\le\rho(b+h)$.

Now $\sum_{x\in U} F(x)=2(a-\rho b)+c-\rho h$, since
$n|U|=2b+h$. The preceding bounds prove the exact cut inequality

\[
\left|\sum_{x\in U}F(x)\right|\le c+\rho h
=\sum_{e\in\partial_Q U}(r_e+\rho).
\tag{1}
\]

## Fourier mass through a sublinear order

For every real function $f$ on the vertices, (1) implies

\[
\left|\sum_x f(x)F(x)\right|
\le\sum_{e=xy\in E(Q_n)}(r_e+\rho)|f(x)-f(y)|.
\tag{2}
\]

Indeed $\sum F=0$, so first subtract the minimum of $f$. Integrate the
cut inequality over the superlevel sets of the resulting nonnegative
function. Each edge crosses levels over an interval of length
$|f(x)-f(y)|$. Cauchy-Schwarz bounds the square of the right side by

\[
W\sum_{xy\in E(Q_n)}(f(x)-f(y))^2,\qquad
W=\sum_e(r_e+\rho)^2=\frac{Nn}{2}(\rho+3\rho^2).
\]

Take the mean-zero solution $f$ to $L_Q f=F$, with $L_Q$ the
unnormalized cube Laplacian. Each Walsh character indexed by $S$ has
eigenvalue $2|S|$. Therefore

\[
\sum_x f(x)F(x)=\sum_{xy\in E(Q_n)}(f(x)-f(y))^2
=N\sum_{S\ne\varnothing}\frac{\widehat d_H(S)^2}{2|S|}.
\]

Combining these displays and dividing by the common energy when it is
positive gives

\[
\boxed{\sum_{S\ne\varnothing}\frac{\widehat d_H(S)^2}{|S|}
\le n(\rho+3\rho^2).}
\tag{3}
\]

When the energy vanishes the same inequality holds. In particular, for
each $1\le r\le n$,

\[
\sum_{1\le|S|\le r}\widehat d_H(S)^2\le rn(\rho+3\rho^2).
\tag{4}
\]

Thus *all* orders through any $r_n=o(n)$ together contribute $o(n^2)$
degree variance in global maximizers. This estimate uses no rate of
convergence for the extremal densities. The incidence identity in
`facet-cloning-degree-fourier-gap.md`, equation (6), also bounds the orders
$|S|\ge n-t$ by $tn\rho(1-\rho)$ for $0\le t<n$. Combining the two
with $r=t=\lfloor\varepsilon n\rfloor$, for $0<\varepsilon<1/2$,
shows that the variance outside the middle band is at most
$2\varepsilon n^2\rho(1+\rho)$. Any surviving quadratic variance must
therefore place a positive fraction in orders between two positive linear
margins. Control of that band, of the extremal density, and of the aggregate
square defect remain open here.
