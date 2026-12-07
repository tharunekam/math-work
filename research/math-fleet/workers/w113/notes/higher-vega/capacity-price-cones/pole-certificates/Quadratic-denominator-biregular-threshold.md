# A graph-independent quadratic denominator bound for dense irregular templates

Split one unit of total mass into site capacities n_i/D, where n_i are positive integers of sum D. Let the selection quota be k/D, for an integer 0≤k≤D. Allow any finite simple graph on the sites, arbitrary nonnegative edge costs, independently chosen relative block densities p_ij, and any fine biregular graph or graphon realizing these densities.

**Theorem.** If every allowed density satisfies p_ij≥D²/(D²+1), the actual minimum weighted q-selector energy equals the minimum on the weighted complete quotient with edge coefficients c_ij p_ij. The bound depends only on the common capacity and quota denominator. It is valid for every support and every choice of edge costs simultaneously. Marginal defects obey the same additive bound as in Heterogeneous-biregular-block-exactness.md. The exact threshold for a given graph can be substantially smaller.

The proof gives a stronger statement about jointly rounding any fractional selector. Work in units of 1/D, replacing site i by n_i units with the same selected proportion a_i. In a list of D such proportions a_u∈[0,1] of integer sum k there exists a distribution over subsets of **exactly k units** such that

    E X_u = a_u,
    p E(X_u X_v) ≤ L_p(a_u,a_v)       (u≠v, p≥D²/(D²+1)).

Here X_u is the indicator of choosing unit u, and L_p(a,b)=max{0,a(b−1+p),b(a−1+p),p(a+b−1)} is the actual biregular block rectangle lower bound. This one distribution is independent of the graph, costs and individual densities. Summing the pair bounds over all original allowed pairs and all their unit clones shows that some integral selection in the weighted complete quotient has cost at most the given fine selector. The complete quotient minimum can in turn always be realized or improved in the actual graph by selecting a minimizing endpoint, having at most one partial original site. This proves equality. The integer rounding concerns a mathematical comparison on the quotient, so it imposes no regularity on any artificially chosen clone subblock of the fine realization.

## A first random matching

For m Bernoulli marginals u_i∈[0,1] of integral total, m≤D, there is fixed-total dependent rounding with

    −Cov(Y_i,Y_j) ≥ min(u_i u_j,(1−u_i)(1−u_j))/D     for all i≠j.

Choose a uniformly random perfect matching, adding one dummy zero when m is odd. Each pair of true sites is matched with probability 1/(m−1) when m is even and 1/m when m is odd, hence at least 1/D whenever a pair exists. On each pair independently, move opposite amounts to the ends of its quota-preserving segment with probabilities preserving each marginal. The attained minimum pair product is (u_i+u_j−1)_+. The expected reduction from the original product is therefore exactly min(u_i u_j,(1−u_i)(1−u_j)). Unmatched pairs have unchanged expected product, by independence of the two matching steps on their respective pairs. Continue by choosing any two nonintegral coordinates and applying the same quota-preserving procedure until the vector is binary. Conditional expectations fix each coordinate at each step and never increase a pair product: a product is unchanged in expectation unless its two coordinates form the chosen pair. Integral total precludes a lone fractional site at termination. The covariance estimate follows.

## Exclusive small sites and exclusive omissions

Set τ=1/(D+1). Group the original sites with a_i<τ into a single synthetic Bernoulli variable of marginal A=Σa_i. If selected, choose one of its sites with probabilities a_i/A. Group those with a_j>1−τ into a single synthetic variable of marginal 1−B, where B=Σ(1−a_j). If the synthetic variable is zero, omit just one original site, with probabilities (1−a_j)/B; otherwise fill this whole group. Choose the internal labels independently conditional on the synthetic indicators. Omit empty groups and treat A=0 or B=0 deterministically. Since both A and B are at most Dτ=1−τ, these are valid variables. The remaining middle variables have marginals in [τ,1−τ]. The compressed variables still have integral total, after subtracting the fixed surplus of the high group. The resulting original set therefore has exactly k members in every realization and the prescribed individual marginals.

For a middle pair of proportions u,v, put C=min(uv,(1−u)(1−v)), R=min(u(1−v),v(1−u)). One has C≥R/D. In fact if u+v≤1 the ratio is max(u,v)/(1−max(u,v)), and otherwise it is (1−min(u,v))/min(u,v). The matching bound gives a covariance improvement of at least R/D².

A low site with marginal a and a middle site of marginal u have covariance equal to a/A times the compressed covariance. Since

    min(Au,(1−A)(1−u)) ≥ A(1−u)/D,

by u/(1−u)≥1/D and (1−A)/A≥1/D, their achieved covariance improvement is at least a(1−u)/D². Complementing gives the symmetric high–middle claim. For a low site a and a high site with omitted probability d, the covariance is ad/(AB) times the compressed covariance of the two synthetic variables. This time min(A(1−B),(1−A)B)≥AB/D. Thus that pair gains at least ad/D². These three cases dominate R/D² for their respective original proportions; for low–middle and low–high the displayed products are exactly R. The intra-low product is identically zero; the intra-high product has mean a_i+a_j−1 because the two omissions are exclusive.

Finally a direct expansion of the four rectangle possibilities gives, for p>0,

    uv−L_p(u,v)/p
      = min{uv,(1−u)(1−v), ((1−p)/p)u(1−v), ((1−p)/p)v(1−u)}.

Whenever (1−p)/p≤1/D² the required covariance reduction is at most R/D². The within-group exceptional pairs already attain the smallest possible product for their marginals. This establishes the simultaneous unit rounding and the asserted uniform threshold.

## Scale of the universal question

Some dependence on D is necessary. For even D≥4 use the complete D-site graph, equal unit capacities, and k=D/2. Every integral endpoint selects k sites and hence has quotient cost p k(k−1)/2 in unnormalized units. On the other hand a selector taking one half in every site can attain L_p(1/2,1/2)=(2p−1)/4 in every pair of sites when p≥1/2. Its cost is lower than the quotient whenever p<(D−1)/D. All pairs can realize those rectangle extremizers on the same split of the D sites. Thus across all graphs the optimal common-density threshold is at least 1−1/D. The theorem proves it is at most 1−1/(D²+1). The precise universal exponent is not determined by this argument.

The companion exact checker executes the entire randomized construction on rational grids and on inputs with several nonempty extreme and middle groups; it verifies the resulting distribution, every marginal, total quota, and every actual rectangle bound with rational arithmetic. It also verifies the complete-graph obstruction algebraically for the listed even denominators.
