# Cofinal absolute facet stability (new route)

Let M_n be the maximum number of edges of a square-free Q_n subgraph, rho_n=M_n/(n 2^(n-1)), and rho=lim rho_n (the canonical averaging argument). Write p_i for the directional edge density of any graph H with M_n edges.

For a set S of s frozen directions let D_S be the sum, over its 2^s facets, of the deficits from M_(n-s), divided by 2^(n-1). Direct edge counting gives the exact identity

    D_S = (n-s)(rho_(n-s)-rho_n) + sum_(i in S)(p_i-rho_n) >= 0.

In particular p_i >= rho_n - (n-1)(rho_(n-1)-rho_n) for every i, and the average of D_S over all s-subsets equals (n-s)(rho_(n-s)-rho_n). This is an absolute per-vertex deficit, not merely relative to the number of edges. A global optimizer of fixed positive limiting excess cannot have a linear fraction of half-density directions along the following subsequence.

For every fixed k and N>k, sum rho_(j-k)-rho_j over N <= j <= 2N. Telescoping bounds the sum by k(rho_(N-k)-rho_(2N)). Hence some n in that interval has n(rho_(n-k)-rho_n) <= 2k(rho_(N-k)-rho_(2N)). By convergence and a diagonal choice, one may select n_l increasing, k_l increasing, with n_l(rho_(n_l-k_l)-rho_(n_l)) tending to zero arbitrarily fast in k_l. This uses no assumed rate of convergence. The sharper uniform facet and conditional direction consequences will be developed in this execution.

This does not prove the density limit is one half; it identifies a global-optimality input stronger than the relative near-optimality of large facets.
