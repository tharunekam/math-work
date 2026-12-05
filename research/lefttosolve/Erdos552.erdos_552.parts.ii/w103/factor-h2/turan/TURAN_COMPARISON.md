# A finite comparison of the regular and unrestricted Turán numbers of C₄

Count every ordinary undirected edge twice, and write E(G) for that directed
edge count. Let n be the graph order and s the integer square root of n.
Every quadrilateral-free G satisfies E(G)²≤n(E(G)+n(n−1)), by counting
ordered pairs of neighbors and applying Cauchy–Schwarz. As n<(s+1)², this
implies E(G)≤n(s+2). If H is k-regular on that same vertex set, summing
its degrees gives E(H)=nk.

Fix an integer d≥1. If a regular graph H satisfies

    (2d+1)s ≤ (2d+2)(k+3)    and    s ≥ 10d+6,

then d(s+2)≤(d+1)k: multiplying the latter inequality by two, the
difference available to absorb the rounding error is s−10d−6. Therefore
dE(G)≤(d+1)E(H) for every quadrilateral-free G at that order.

The prime interval construction supplies such a regular graph eventually
at every order when primes satisfy the relative interval property: for
each integer D≥1, every sufficiently large s has a prime p with
s<p and Dp≤(D+1)s. This property is the explicit number-theoretic input
to the Lean comparison. It follows from the classical prime number
theorem. In particular the ratio of the unrestricted and regular
Turán numbers lies between 1 and 1+1/d at every sufficiently large
order. The ordinary edge counts have the same ratio since both directed
edge counts have been doubled.

Tait and Timmons state the limsup question as Problem 1.6 in *Regular
Turán numbers of complete bipartite graphs*.
https://arxiv.org/pdf/2005.02907
