# Scale-relative directional stationarity at the optimal vacancy ratio

Status: written mathematics and independent finite replay, not a Lean kernel certificate. This is a constraint on a hypothetical superhalf limiting density, not a proof of the unrestricted Erdős 86 assertion. It strengthens the centered directional price test by using an interior row-retention perturbation of the uncontracted graph and normalizing all errors by its own vacancy, which is allowed to vanish.

## Finite inequality

Let G be a square-free n-cube graph, n >= 2. Put p_i for its directional edge fractions, delta_i=p_i-1/2, delta=mean_i delta_i, and q_ij for the fraction of empty geometric ij-squares, with q_ii=0. Let r_i=mean_j q_ij, v0=mean_i r_i, beta=n/(n-1), and v=beta v0. Suppose delta>0 and v>0. Define

    R=delta^2/(4v), lambda=delta/v,
    P_n(lambda)=max_H (p(H)-lambda*v(H)),
    epsilon=lambda*(P_n(lambda)-1/2)-R,
    g_i=delta_i-delta*r_i/v0.

The maximum is over actual square-free n-cube graphs. All the following estimates also hold with P_n replaced by the maximum price of just the 2^n deterministic row replacements of G, using the fixed alternating-parity replacement in each discarded direction.

For every real mark b with |b_i|<=1, write Q(b)=mean_ij q_ij b_i b_j and L(b)=mean_i b_i g_i. Then for 0<a<=1/2,

    a*|L(b)| <= epsilon/lambda + lambda*a^2*beta*Q(b).       (1)

In particular epsilon>=0, and

    Q(b)/v0 >= 2*|L(b)|/delta - epsilon/R >= -epsilon/R.     (2)

If epsilon<=R, the directional misalignment satisfies

    mean_i |g_i|/delta <= sqrt(epsilon/R).                   (3)

For arbitrary marks |b_i|<=1, one also has the normalized rank-one residual bound

    Q(b)/v0 - (mean_i b_i r_i/v0)^2 >= -4*epsilon/R.         (4)

These estimates are dimension-free, including their normalization by the graph's own v0.

Proof. Independently retain row i with probability u_i and replace it otherwise by the parity row (as in signed_row_contraction.md). Every outcome is square-free, with row i replaced by a half-density row and all squares using a replaced direction nonempty. Thus the exact expected price is

    Phi(u)=1/2+mean_i u_i delta_i-lambda*beta*mean_ij q_ij u_i u_j.

At u_i=1/2 this equals 1/2+delta/4. For u_i=1/2 +/- a b_i the exact change is +/- a L(b)-lambda*a^2*beta*Q(b), since q is symmetric and lambda*beta*r_i=delta*r_i/v0. Both choices of sign are valid independent retention probabilities. Comparing to the maximum proves (1). Take a=1/2 and use lambda*delta=4R and lambda^2*v=4R to obtain (2). For (3) choose b_i=sign(g_i), use beta*Q(b)<=v, divide (1) by a delta, and obtain mean |g|/delta <= epsilon/(4Ra)+a. Choose a=(1/2)sqrt(epsilon/R) if epsilon>0, and let a decrease to zero otherwise. Finally set c=mean_i b_i r_i/v0. Since r_i>=0, |c|<=1, hence h=(b-c)/2 is an allowed mark. Symmetry gives Q(b-c)=Q(b)-c^2*v0; applying (2) to h proves (4). The maximum over the deterministic replacements is sufficient for the same proof because each independent replacement is a mixture of those outcomes.

## Consequence for a hypothetical superhalf limit

Let K be the nested compact limiting feasible set of (p,v) as in signed_row_contraction.md, using vacancy, not the signed vacancy-minus-opposite statistic. Its points are realizable by individual square-free graphs in every sufficiently large dimension by the layer-mixture argument of signed_square_prices.md, now applied to v. Set

    C=sup_{(p,v) in K, p>1/2} (p-1/2)^2/(4v).

If the unrestricted limiting density exceeds one half, then C>0 and C<=1/16, using v >= (2p-1)^2 in the limit. For each fixed positive price lambda, the limiting optimum P(lambda) satisfies lambda*(P(lambda)-1/2)<=C by completing the square. It is positive above one half by uniform row contraction.

Take points (p_k,v_k) in K with positive surplus and R_k approaching C. For each k use lambda_k=(p_k-1/2)/v_k. Choose an actual graph of sufficiently large dimension realizing that point with arbitrary relative precision in its surplus and vacancy, and take the dimension large enough that P_n(lambda) is close to P(lambda) at the fixed price lambda_k. One may use the actual graph's price lambda=delta/v: because P_n and P are 1-Lipschitz, making the approximation sufficiently accurate gives lambda(P_n(lambda)-1/2)-R -> 0 on a diagonal sequence. This remains valid when lambda_k is unbounded or v_k tends to zero: the finite-dimensional choice for each k is made after fixing lambda_k and the tolerances. Thus epsilon/R -> 0.

Define the probability measure on ordered distinct directions by

    mu(i,j)=q_ij/(n^2*v0),    mu_i=r_i/(n*v0).

Along these graphs, (3) gives

    sum_i |delta_i/(n*delta)-mu_i| -> 0.

In particular the sum of negative directional surplus, divided by n*delta, tends to zero. The signed surplus distribution is asymptotically a probability distribution identical to the marginal of the normalized vacancy measure. From (4), uniformly over every bounded sequence of direction marks b,

    E_mu[b_i b_j] >= (E_mu_i b_i)^2 - o(1).

This is a full, scale-relative positive-semidefinite constraint on the symmetric vacancy coupling after subtracting its product marginal. For a direction subset A, putting b=1_A gives mu(A,A)>=mu_i(A)^2-o(1). In particular a subset carrying a fixed positive fraction of the total signed edge surplus cannot have vanishing normalized internal vacancy, even when the absolute vacancy itself tends to zero. The same inequality for arbitrary b follows from (4), not merely from centered marks under uniform direction weights.

The conclusion does not show that such a coupling is impossible for actual cube graphs; constant and rank-one positive couplings satisfy it. It does not settle the unrestricted density or CofinalSparseWitnesses. No new 683-edge graph is asserted.

## Replay

The accompanying Python script independently constructs literal cube graphs and all deterministic parity-row replacements, verifies their exact expected price formula, computes the maximum among those replacements, and checks the normalized finite inequalities with exact rational arithmetic. This is a finite replay of the auxiliary argument, not a pinned Lean check or a claim about Q8.
