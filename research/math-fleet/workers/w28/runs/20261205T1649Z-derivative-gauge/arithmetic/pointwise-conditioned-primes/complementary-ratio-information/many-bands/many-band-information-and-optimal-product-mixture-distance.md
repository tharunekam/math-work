# Disjoint prime bands, posterior information, and the optimal independent-mixture approximation

Use the ordinary Euler product, actual conditioned prefix law Q, x,h,Y=1/h,H=log Y and y=−log x of the companion complementary-ratio paper 5ff3dc034a6e5ad688d61e328cb0175fe9b10a01. Assume a finite positive ordinary derivative at the fixed interior x. Take any fixed finite collection of separated exponent bands

    30/43<a_1<b_1<a_2<b_2<...<a_m<b_m<1.

Write A_j for the vector of prime bits in (Y^(a_j),Y^(b_j)], A_0 for all remaining prefix bits through Y, N_j for the selected count in A_j, and theta_j(h)=Q(N_j>0). For the relative entropy of Q to the product of these m+1 actual block marginals write TC_h. Then

    TC_h − (sum_j theta_j(h)) log H -> +infinity,       theta_j(h)->1−a_j/b_j.   (1)

For the product of all individual prime marginals this implies

    liminf [D(Q || product_{p<=Y} Q_p)/log H] >= log(43/30).                      (2)

The same lower bound in (2) applies to any comparison in which all individual prefix bits are independent. This follows by information projection, without an assumption on the comparison marginals.

There is a sharp total variation assertion. Let M_K consist of mixtures of at most K arbitrary probability products across A_0,A_1,...,A_m, allowing all dependence within each individual block. With total variation normalized to lie in [0,1], for any integers 1<=K(h)<=C H,

    inf_{P in M_K} TV(Q,P) -> 1−product_j (a_j/b_j).                             (3)

Indeed the difference between the left side and Q(some N_j>0) tends to zero. On the sector with some N_j>0, any such comparison has vanishing overlap with the restriction of Q to that sector, even without normalizing the restriction. Thus any fixed positive improvement over the error of the all-empty construction requires K(h)/H to diverge along the relevant scales. Sharpness here allows arbitrary laws inside the complementary block; (3) gives a lower bound for mixtures of fully independent individual-prime laws as well.

## Recovering each band from its history

Order the blocks A_0 first, then A_1,...,A_m. The history at step j is (A_0,...,A_{j−1}). From it one knows the scalar V_j=sum of w(p)=−log(1−1/p) over all selected primes in those history blocks. Set z_j=y−V_j and let p_j be the smallest selected prime of A_j, where present. For each fixed positive integer B let T_j=floor(B log p_j), using an extra empty symbol. As in the companion proof, the probability under Q of any specified nonempty T_j symbol is <=C_1/(B H) for sufficiently small h depending on B. This follows from (3) of that source with delta=1/B and uses ordinary differentiation at x. C_1 can depend on the fixed bands and x,I but is independent of fixed B. The outcomes per band number O(BH), and therefore H_Q(T_j)>=theta_j(h)(log H+log B−C_2).

The estimator from the history declares empty for z_j<Y^(−b_j)/2 and otherwise uses floor(B log(1/z_j)) clipped to the possible nonempty range. It satisfies

    Q(empty status misclassified or nonempty |T_j−estimate_j|>1) -> 0,
    limsup H_Q(T_j | A_0,...,A_{j−1}) <= log 3.                                 (4)

Here B is held fixed in the limit; the upper bound after that limit is independent of B. To see this, write W_i for the sum of w(p) on A_i. On the true hit,

    z_j=W_j+sum_{i>j} W_i+omitted tail+O(h).

The omitted tail exceeds h with probability O(1/H). For j<m, outside a set of probability O(Y^(−(a_{j+1}−b_j))) the total count in all later blocks is at most Y^((a_{j+1}−b_j)/2), by the bounded second moment from the earlier conditional prime process e342fdcc071b376ce7fb7de46fe0d52f93bb8415. Consequently all later contributions sum to O(Y^(−(a_{j+1}+b_j)/2))=o(Y^(−b_j)). If j=m they are zero. The discarded events cost o(1) entropy because their probability times log(O(BH)) tends to zero. On the good set the occupancy decision is exact. When occupied, the logarithmic error in the unrounded predictor is O(1+log(1+N_j)) and tends to zero in probability: the first mark is separated from the others by a positive exponent gap with limiting probability as close to one as desired, by simplicity of the finite diffuse Poisson process. On that event all other jumps in its own band are negligible relative to the first. The later-block and omitted-tail errors just bounded are negligible too. The discretized error thus lies in {-1,0,1} with probability tending to one. On the good event its first absolute moment is bounded for fixed B. If the residual exception has probability r, its entropy contribution is O(r log(1+C_B/r))+O(r log(1/r)) by the two-sided geometric comparison. This proves both assertions in (4).

The exact chain rule gives

    TC_h=sum_{j=1}^m I_Q(A_j; A_0,...,A_{j−1})
        >=sum_{j=1}^m [H_Q(T_j)−H_Q(T_j|A_0,...,A_{j−1})].

For fixed B the liminf after subtracting the displayed leading term in (1) is at least sum_j(1−a_j/b_j)log B−O_m(1). Taking B to infinity gives (1). The KL minimum over all product block laws is achieved by the actual block marginals, as the difference is a sum of marginal KL divergences. Refining to individual bits only increases this minimum. For any epsilon>0 choose a fixed partition of a compact subset of (30/43,1) into sufficiently narrow relative intervals with small positive intervening gaps. The sum of 1−a_j/b_j approaches integral_{30/43}^1 dt/t: write 1−e^(−v)=v+O(v²) for v=log(b_j/a_j). The omitted endpoint and separation losses can be arbitrarily small. This proves (2) without increasing the number of bands at the same time as h tends to zero.

## Diagonal overlap and the exact mixture distance

Fix B. For each occupied block j, project the true law and a comparison to the pair of codes (T_j,estimate_j). Under each comparison component these codes are independent because the second is a function of history. On the nonempty event the true pair, except for probability o_B(1), belongs to the three diagonals (t,t+d), |d|<=1, with both entries in the ordinary integer alphabet. Each true cell on one of those diagonals has mass <=C_1/(BH).

For a comparison with components of weights lambda_l and code marginal masses u_l(t),v_l(t'), its overlap with the true nonempty measure on a single diagonal is at most

    sum_{t,l} min(C_1/(BH), lambda_l u_l(t) v_l(t+d))
    <= sqrt(C_1/(BH)) sum_l sqrt(lambda_l) sum_t sqrt(u_l(t) v_l(t+d))
    <= sqrt(C_1 K/(BH)).

The first line follows from subadditivity of min(c,.) and the cell bound. Projection only enlarges overlap, so it upper bounds overlap in the original space on the specified event. Summing over the three diagonals and all m occupied-block events gives

    overlap on {some N_j>0} <= o_B(1)+3m sqrt(C_1 K/(BH)).

The error is under Q and independent of the comparison. For K<=C H take the h limit at fixed B, then B to infinity, to make this zero. The total overlap of two probability measures is 1−TV. The unoccupied sector contributes at most its Q probability. Conversely, take a single product with A_1,...,A_m identically empty and A_0 having its actual conditional distribution given all those empty events. This is exactly Q conditioned on all-empty, so TV is Q(some N_j>0). The joint Poisson theorem gives Q(all empty)->product_j(a_j/b_j)>0. This proves (3).

For completeness the corresponding KL mixture penalty for an arbitrary K is at most m log K in the lower bound: every such mixture P satisfies D(Q||P)>=TC_h−m log K. When the divergence is finite, lift Q with the posterior latent component supplied by P. The chain rule bounds its divergence to the lifted P by equality D(Q||P), and conditioning on the component bounds that divergence below by the conditional total correlation. The difference between unconditional and conditional total correlation is sum_{i=0}^m I_Q(A_i;component)−I_Q((A_i)_i;component), at most m log K. This inequality concerns comparison mixtures only and does not require a genuine latent description for Q.

The 466-source index f8811a5fe39f210387ee98c94659d3e0986c9dab includes the older exclusion of a fixed number of templates with C/p perturbations (c31f62ced3e4aa44f7e64c66a13255ee7d7060a1). The present approximants allow arbitrary dependence inside each block, arbitrary prime marginals, and a growing number of components. The conclusion is a sharp distance from that class, conditional on the hypothetical derivative. It leaves open the original assertion. The companion finite replay checks the block entropy chain and all-empty optimal candidate distance on actual Euler prefixes through 47, and the shifted-diagonal overlap estimate on a separate synthetic table. The finite computation does not certify the limiting theorem.
