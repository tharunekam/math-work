# Exact fixed-size zero-free certificates

For each of the matching sizes $k=4,5,6$, the transform in Wästlund's equation (41) has no zero in the **closed** disk $|t|\le mn/k$, for every pair of integers $m,n\ge k$. This is a finite computer-assisted proof over unbounded parameter sets. No conclusion for arbitrary $k$ follows from the finite calculations.

Write $u=kt/(mn)$, $h_i=n-k+i$, $T=k(k+1)/2$, $d=T-k$, and set

\[
D_{ij}=k(m-j)h_i-(i-j)mn u,\qquad
Q_* = \prod_{1\le i\le k,\ 0\le j<i}D_{ij},
\qquad
P_* = (mn)^{-k} Q_* F(mnu/k).
\]

**Parameter degree.** $P_*$ is in $\mathbb Q[m,n,u]$, has degree at most $d$ in each of $m,n$ and degree at most $d$ in $u$. For the first step work with integer $m>k,n\ge k$ and the death-process representation in `../queue/derivation.md`. In a stage $i$ with $i-j>0$ live particles, a stage transition has combined probability and transform $k(m-i)h_i/D_{ij}$, and a death transition has combined weight $k(i-j)h_i/D_{ij}$. At the end of stage $k$ the stage transition terminates the path. In states with no live particles the next stage transition contributes one. Along a discrete path each indexed factor occurs at most once. Multiplication by $Q_*$ leaves a product of $T$ polynomials of degree at most one in $m$ and at most one in $n$. Summation over all paths exhibits $Q_*F$ as a polynomial of bidegree at most $(T,T)$. The identity holds over rational functions by equality on the infinite integer parameter grid.

For divisibility, expand equation (41) as paths on the triangular array, allowing steps $(1,0),(0,1),(1,1)$. Every normalized diagonal denominator $1-(i-j)mnu/[k(m-j)h_i]$ is regular and generically nonzero at $m=0$ and at $n=0$, cancelling a common factor in the displayed quotient if $j=0$ or $i=k$. For the divisor $m=0$, every $(1,0)$ step can lose at most one power of $m$, each $(0,1)$ step supplies one power of $m$, and the two counts along a path to $(k,k)$ agree. For $n=0$ even the factor $mnu/(k h_i)$ on a horizontal step is regular. Consequently $F$ has nonnegative order at each divisor. Exactly $k$ factors indexed by $j=0$ in $Q_*$ are divisible by $m$, and the $k$ factors indexed by $i=k$ are divisible by $n$. This proves the required divisibility and parameter bounds. Wästlund's Proposition 9 gives the bound $d$ in $u$ at every positive integer parameter pair and hence identically. Equation (41) also specializes regularly to $m=k$, omitting off-triangle terms before division.

**Additional common factors.** The parameter bidegree can be reduced further, independently of the certificate. Fix an integer $q$ with $1\le q<k$ and formally set $m=q$, keeping $u,n$ indeterminate. Use equation (41) with its off-diagonal denominators cleared; the factors $D_{ij}$ are then nonzero in $\mathbb Q(u,n)$, including when $j=q<i$. At $j=q<i$ the equation reduces to $(i-q)tL_{i,q}/h_i=-L_{i-1,q}$. This cancels exactly the two possibly nonzero contributions from column $q$ to the adjoining column $q+1$. The initial diagonal $L_{q+1,q+1}$ vanishes, and then induction down column $q+1$ and along the successive columns gives $L_{ij}=0$ whenever $j>q$. In particular $L_{kk}=0$. Thus $m-q$ divides $P_*$; symmetry gives the same conclusion for $n-q$. After dividing by $\prod_{q=1}^{k-1}(m-q)(n-q)$, the parameter bidegree is at most $\binom{k-1}{2}$. This factor is strictly positive throughout the integer domain of the theorem. The saved scripts retain the larger bidegree and do not rely on this extra reduction.

**Disk-to-half-plane reduction.** Define

\[
H(z)=(1+z)^d P_*\!\left(\frac{z-1}{z+1}\right)
=a_0 z^d+a_1 z^{d-1}+\cdots+a_d.
\]

All $a_j$ have parameter bidegree at most $d$. The Cayley map sends the open right half-plane to the open unit disk and its imaginary axis to the unit circle minus $u=1$. The leading coefficient $a_0=P_*(1)$ handles that remaining point. For $1\le r\le d$ set $\Delta_r=\det(a_{2j-i})_{1\le i,j\le r}$, with indices outside $[0,d]$ taken as zero. Their bidegrees are at most $rd$. The Routh–Hurwitz criterion says that $a_0>0$ and all $\Delta_r>0$ imply that all zeros of $H$ have negative real part. Thus strict positivity proves the claimed closed-disk assertion for the numerator, and hence also for $F$ at all points where it is finite.

**Certificate.** For each of $a_0,\Delta_1,\ldots,\Delta_d$, write $b=d$ for $a_0$ and $b=rd$ for $\Delta_r$. Set $x=m-k, y=n-k$. The bivariate Newton identity writes the indicated polynomial $G$ exactly as

\[
G(k+x,k+y)=\sum_{i,j=0}^b
 (\delta_m^i\delta_n^jG)(k,k)\binom{x}{i}\binom{y}{j}.
\]

The script verifies that every one of these mixed differences is strictly positive. Since $x,y$ are nonnegative integers, every binomial factor is nonnegative and the constant term is positive. This proves the theorem for the entire integer lattice.

Run `python stability/fixed_size_hurwitz.py 4 5 6` from the project root. It uses Python's exact integers and rational numbers and the archived equation-(41) implementation in `queue/wastlund41.py`. First it computes the $a_j$ on the $(d+1)^2$ interpolation grid and extrapolates their respective polynomial values by exact forward differences. It independently recomputes three outlying grid entries with equation (41). At every point of the required larger grids, fraction-free Routh condensation gives the Hurwitz minors. Concretely, start with rows $A=(a_0,a_2,\ldots)$, $B=(a_1,a_3,\ldots)$. To obtain row $r\ge2$, form $(B_0 A_{j+1}-A_0 B_{j+1})/\Delta_{r-3}$, using denominator one for $r=2,3$. Shift the rows and continue. The first entries are $a_0,\Delta_1,\ldots,\Delta_d$, the determinantal form of Routh condensation. The verifier asserts each division has zero remainder. Symmetry $F_{k,m,n}=F_{k,n,m}$ and the invariant product $Q_*$ allow one triangle of the grid, and the script verifies the predicted symmetry of every polynomial coefficient before using it. The output gives the number and SHA-256 digest of every strictly positive mixed-difference table. Digests permit comparison between runs; the positivity assertions perform the actual verification.

Primary reference: Johan Wästlund, *Moment generating functions in combinatorial optimization: Bipartite matching*, arXiv:2602.07563, Theorem 8, Proposition 9, Conjecture 11 and equation (41).

**Independent check and attribution.** Run `python stability/check_queue_bareiss.py` for a second verification at $k=5$. It uses a backward holding-time recurrence and a degree-ten interpolation in the Cayley variable, with a twelfth point as a consistency check. It independently evaluates both parameter orders for all 10,201 grid points. Bareiss elimination on the explicit Hurwitz matrix yields the minors. All eleven mixed-difference SHA-256 digests agree with the first verifier. The earlier Open Math Arena desk notes 1117422 and 1118101 by IbnouT describe the fixed-size Cayley/Hurwitz/Newton approach and an all-rectangle size-five certificate, crediting prior size-four work. The scripts here independently reconstruct the certificates and verify size six. These are partial results for Conjecture 11.
