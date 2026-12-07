# A real Gaussian-quadrature criterion for a positive finite derivative

Use the full Euler-product moments and Hankel matrix from euler-moment-kernels-and-regularity.md. For a fixed interior x let …<ξ_(n,−1)<ξ_(n,0)≤x<ξ_(n,1)<ξ_(n,2)<… be the nearby zeroes of the degree-n monic orthogonal polynomial, and let ω_(n,j)=1/K_n(ξ_(n,j),ξ_(n,j)) be their Gaussian weights. Put s_n=ξ_(n,1)−ξ_(n,0).

For d>0, F′(x)=d if and only if all three conditions hold:

1. s_(n+1)/s_n→1.
2. For every fixed integer j, [ξ_(n,j+1)−ξ_(n,j)]/s_n→1.
3. For every fixed integer j, ω_(n,j)/s_n→d.

The unknown d may be replaced by requiring that ω_(n,0)/s_n converge to a finite positive number and that ω_(n,j)/ω_(n,0)→1 for every fixed integer j. The test uses positive real weights and neighboring real roots; no full complex-kernel calculation is needed.

## Nodes from Euler moments

The monic polynomial has determinant representation: divide by det G_n the (n+1)-row determinant whose first n rows are (a_i,…,a_(i+n)), 0≤i<n, and whose last row is (1,t,…,t^n). Its zeros are simple, real, and in (0,1). The probability quadrature ν_n=Σ_j ω_(n,j)δ_(ξ_(n,j)) integrates polynomials of degree ≤2n−1 exactly, hence converges weakly to μ by polynomial approximation on [0,1]. Since μ charges every open interval, arbitrarily many quadrature nodes ultimately lie in any given open subinterval: partition it into any fixed number of smaller intervals of positive μ-mass. In particular the indexing for each fixed j is eventually well-defined and s_n→0.

## A positive derivative implies the criteria

The discrete universality theorem cited in euler-moment-kernels-and-regularity.md yields the locally uniform sine-kernel limit at scale τ_n=dK_n(x,x) and K_(n+1)(x,x)/K_n(x,x)→1. Freud–Levin clock behavior then gives τ_n(ξ_(n,j+1)−ξ_(n,j))→1 for each fixed j, including j=0. This proves the first two limits. Because x lies between ξ_(n,0) and ξ_(n,1), τ_n(ξ_(n,j)−x) stays bounded for fixed j. The locally uniform *diagonal* kernel limit gives K_n(ξ_(n,j),ξ_(n,j))/K_n(x,x)→1. Its reciprocal and τ_n s_n→1 prove the weight limit. [Eichinger, Lukić and Woracek, introduction and Theorem 1.1](https://doi.org/10.1007/s00222-026-01460-2).

## Recovering the derivative

Writing full node indices in their ordinary increasing order for a moment, the Chebyshev–Markov–Stieltjes inequalities give

Σ_(j<i) ω_(n,j) ≤ F(ξ_(n,i)) ≤ Σ_(j≤i) ω_(n,j).

The endpoint convention agrees because μ is atomless. Thus the mass between arbitrary ordinates bracketed by nodes can be bounded using the sums over strictly interior nodes, up to a bounded number of additional endpoint weights. [Simon, The Christoffel–Darboux Kernel, section on Markov–Stieltjes inequalities](https://web.ma.utexas.edu/mp_arc/c/08/08-107.pdf).

Fix an integer M≥5. At each small h take the first sufficiently large n with s_n≤h/M. As h→0 this index tends to infinity, and s_(n−1)>h/M together with the ratio limit proves h/s_n→M. By the gap limits, every fixed finite string of nearby gaps is (1+o(1))s_n per gap. Thus either of the intervals (x,x+h], [x−h,x) contains M+O(1) nodes; all involved indices are bounded by M+4 in absolute value for all sufficiently small h at fixed M. The O(1) bound can be taken absolute for each M by making the summed relative errors over these fixed gaps smaller than one gap. Including the endpoint weights in the preceding inequalities changes the node count by at most another absolute constant. Every such weight is (d+o(1))s_n. Dividing by h gives upper and lower Dini slopes between (1−C/M)d and (1+C/M)d for an absolute C. Sending M→∞ gives F′(x)=d on both sides.

This provides an equivalent asymptotic condition at each point. A finite set of quadrature nodes or weight bounds does not decide its satisfaction.
