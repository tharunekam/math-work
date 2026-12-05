# One first-pole cap valid for every matching board

There is an absolute $c>0$ such that for every integer board of rank $k\ge1$, with $M=\max(m,n)$, the physical minimum-matching transform at normalized mark $u=kz/(mn)$ is nonzero on
\[
              |u|<1,\qquad |1-u|\le c\frac{1+M-k}{kM} .
\]
The assertion provides a single bound over both closing and macroscopic surpluses. At square boards the radius has order $k^{-2}$. At positive fixed longer-side surplus fraction it has order $k^{-1}$, although stronger bounds are available on some shape families.

Orient $m=M$. When $k<m\le2k$, apply [the log-free cap at closing surpluses](LOG_FREE_CLOSING_SURPLUS_FIRST_POLE_CAP.md) and use $1+m-k\le2(m-k)$. When $m>2k$ and $n<3k/2$, $1-n/m>1/4$. The [asymmetric reverse-count cap](REVERSE_COUNT_FIRST_POLE_CAP.md) therefore gives a radius at least $1/(480k)$. The requested $(1+m-k)/(km)$ is at most $1/k$. For $m>2k$ and $n\ge 3k/2$, the [uniformly nonsaturated first-pole theorem](UNIFORM_NONSATURATED_FIRST_POLE_CAP.md) at common surplus fraction $1/2$ gives a fixed absolute cap, which also contains the desired smaller radius after making $c$ absolutely small.

For $m=n=k\ge2$ the [finite square Poisson row](SQUARE_FINITE_POISSON_TUBE.md) for the pole-normalized transform is
\[
 [sdk/(nt)+1-d/n]p_{s,d}=p_{s+1,d}+(n-d+1)p_{s,d-1}/k,
 \qquad n=k-s,  t=k^2(1-u),
\]
for $1\le s<k$, $1\le d\le n$, with $p_{s,0}=1$ and exterior entries zero. The normalized transform is $S_k(t)=\sum_d p_{1,d}$. At $0<|t|\le1/8$ isolating the term $sdk/(nt)$ gives
\[
 |p_{s,d}|\le (7d)^{-1}(|p_{s+1,d}|+|p_{s,d-1}|),
\]
since $n/k\le1$, $s\ge1$, $0\le1-d/n\le1$, and $(n-d+1)/k\le1$. Writing $M_d=\sup_s |p_{s,d}|$ gives $M_d\le M_{d-1}/(7d-1)\le M_{d-1}/6$. In particular $|S_k(t)-1|\le1/5$ and $S_k$ has no zeros in the cap. The physical prefactor is nonzero whenever $|u|<1$. The zero value of $t$ concerns only the pole-normalized value $S_k(0)=1$ by continuity. Rank one is a normalized unit exponential transform.
