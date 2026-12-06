# A barrier for subtracting independently optimized single-prime capacities

Fix the interval of integers $I=[0,y]$. For a cutoff $u$ let $W(u)$ be the minimum size of its old survivors when one residue is forbidden per prime through $u$. For a later prime $q$, let $M_u(q)$ be the largest number of old survivors in a single class modulo $q$, maximizing over both that class and every old assignment. The inclusion bound for the number of survivors at $w$ is
$$
 B(u,w)=W(u)-\sum_{u<q\le w}M_u(q).
$$
These are the *exact* extremal inputs to the single-row sum. The extremizing old assignments for distinct $q$ can differ. The obstruction below is to this particular sum, independent of how accurately its individual capacities are computed.

## Finite monotonicity

For $u\le v\le w$ we have $B(u,w)\le B(v,w)$. Choose an assignment attaining $W(v)$ and restrict it to $u$. Its $u$-survivors include the $v$-survivors. Every further disappeared site belongs to one of the chosen rows for $u<q\le v$, containing at most $M_u(q)$ old sites. Hence $W(u)-\sum_{u<q\le v} M_u(q)\le W(v)$. Moreover $M_u(q)\ge M_v(q)$ for each $q>v$, since restricting an assignment preserves every previous survivor. Adding the inequalities proves monotonicity. Keeping $W(u)$ and $M_u(q)$ from the *same* old assignment would be a different method.

## A uniform supply of eligible sites on each separate progression

Set $z=\sqrt{y/\log y}$ and fix $1/2<\beta<1$. Uniformly over primes $z<q\le y^\beta$, put $L=\lfloor y/q\rfloor$ so $L\ge y^{1-\beta}-1\to\infty$. Take all primes $j$ in $[2L/\log L,L]$. Their number is $(1-o(1))L/\log L$ by the prime number theorem, uniformly as $L\to\infty$. It is also $<2L/\log L$ eventually. They form a fully admissible tuple. Each prime divisor below their minimum misses residue zero; every prime at least their minimum exceeds their number and therefore has a missing residue as well. For every old $p\le z$, choose an omitted index residue $b_p$, and forbid $qb_p\bmod p$ on $I$. The points $qj$ all survive because $q$ is invertible modulo $p$. They all lie in the single class zero modulo $q$. Therefore
$$
 M_z(q)\ge(1-o(1))\frac{y/q}{\log(y/q)}.
$$
Rechoosing the old phases separately for each $q$ is essential to this lower bound for the collection of maxima.

## The exponent obstruction

The Banks–Ford–Tao estimate (1.12) gives $W(z)\le(1+o(1))y/\log y$; the specific assignment choosing zero at all old primes already supplies it. Mertens or PNT partial summation for the preceding lower bound gives
$$
 \sum_{z<q\le y^\beta}M_z(q)
 \ge\left(\int_{1/2}^{\beta}\frac{dt}{t(1-t)}-o(1)\right)\frac{y}{\log y}
 =\left(\log\frac{\beta}{1-\beta}-o(1)\right)\frac{y}{\log y}.
$$
Consequently for every fixed $\beta>e/(1+e)$ and every sufficiently large $y$,
$$
 \sup_{u\le\sqrt{y/\log y}} B(u,y^\beta)<0.
$$
In this statement take $\beta<1$ as above; larger final cutoffs follow by monotonicity in $w$. A proof using positivity of this certificate cannot establish a cutoff Jacobsthal exponent below $1+1/e\approx1.367879$ by optimizing its cutoff through the usual critical scale. The conclusion concerns a family of lower certificates. In particular, it supplies no lower bound of that size for $Y(w)$. The actual survivor count can be positive when every one of these certificates is negative. A proof can use dependencies between the prime rows, conditional capacities indexed by the same old assignment, or survivor information at a larger starting cutoff.

Banks, Ford and Tao use one-dimensional capacity subtraction with the upper-sieve coefficient two in Section 2.3 of *Large prime gaps and probabilistic models*, https://www.ford126.web.illinois.edu/wwwpapers/gaps-model.pdf . The admissible prime-tuple construction is the elementary PNT construction underlying the classical first-order admissible diameter upper bound. The finite comparison and the displayed method obstruction are written deductions. No priority claim is made.
