# Every single prescribed row is superpolynomially scarce

For k in {1,...,9}, let W_(k,H) consist of all length floor(H/k) nonconstant sign words for row k that occur in an integer-flat signing of the nine-factor product through unshifted degree H. Then for each 0<eta<1/6 and all sufficiently large H,

    |W_(k,H)| / 2^floor(H/k) <= exp(−eta (log H)^2/log log H).                   (1)

For d>=1 prescribed rows the fraction of jointly viable prescriptions in the uniform product of their word spaces satisfies the same bound with every eta<d/6. With arbitrary dependence between the nine infinite rows, even if all the others are adversarial functions of the chosen fair row, a single marginal having independent fair positive-position signs excludes an infinite solution almost surely. At such a marginal the single-row finite-horizon probability is bounded by (1). Each individual projection of the infinite solution set is compact, null and nowhere dense.

The earlier W845 conditional-scarcity.md (12385dbb79874167f00cd9e6719a6e0f8e28b3be) proves (1) for k=1. The earlier arbitrary-prescribed-rows.md (c7d878385b5f320b7b4b524c72c78f449b4009fb) obtains eta<(d−1)/6 for d>=2, and the almost-sure result from two individually fair marginals. The translated Rademacher logarithmic estimate below is taken from that earlier work. The improvement comes from a separate deterministic inequality for each single weight, so there is no weight that needs to be exempted.

## The budget of a single residue

Let C(X)=product_{w=1}^9 F_w(X^w) with F_w(0)=1 and every further coefficient ±1. For 0<=r<k, extracting residue classes gives C_(k,r)(t)=sum_m c_(km+r)t^m = F_k(t) G_(k,r)(t), where G_(k,r) is the same residue component of the other eight factors. This identity is also used in the independent complex-zero paper in tree 2620e2c6019f0b20be45cb9a4b8107fa0dacd612. Write s_n for the parity of the ordinary unsigned coefficient A_n. If C is flat to H, its low coefficients have absolute values s_n. Let f be the first index with s_(kf+r)=1. Once H>=kf+r, C_(k,r) has its first nonzero coefficient at f with value ±1. Since F_k(0)=1, the same applies to G_(k,r). Divide both sides by the leading sign and by t^f to obtain U=F_k V analytic on the disk with U(0)=V(0)=1.

Let rho=exp(−20k log H/H), a=1−rho², and M_k the normalized angular average of log|F_k(rho e^(it))|. Jensen's formula gives nonnegative logarithmic mean of V; zeros on the circle are accommodated by continuity of the logarithmic mean or the circle formula. The arithmetic-geometric mean inequality and Parseval give

    a exp(2M_k) <= a integral |U|²
       <= a sum_{m>=0} s_(k(f+m)+r) rho^(2m)
          + O_k(a sum_{m>H/k−O_k(1)} (1+m)^16 rho^(2m)).                       (2)

Indeed |c_n|<=A_n<=(1+n)^8 by the eight freely chosen multiplicities at weights 2 through 9. On the indicated tail rho^(2m)<=H^(−20+o(1))rho^m; the resulting polynomially weighted geometric sum is O((1−rho)^(-17)). The error tends to zero uniformly in all extensions beyond the viable finite signing.

Each k divides the period 10080 of s. The component densities average 4860/10080=27/56, and shifting by f preserves density. Choose r of minimal density delta_k. The Abel limit of the first term on the right of (2) equals delta_k. Every infinite continuation of the prescribed signs of row k must therefore satisfy

    M_k+(1/2)log a <= (1/2)log(27/56)+o(1),

when its finite word admits a completion flat to H. One may first choose any such finite completion and then continue the free rows arbitrarily. The bound is uniform in the prescribed and free signs. densities.cjs proves the parity polynomial identity and computes the following exact minima, in increasing order of weight:

    4860/10080, 2430/5040, 1572/3360, 1170/2520, 948/2016,
    786/1680, 660/1440, 540/1260, 524/1120.

## The conditional estimate and iteration

For Z_r(t)=sqrt(1−r²)sum_{j>=0}xi_j r^j e^(ijt) with independent Rademacher signs and a deterministic translation h_0 of circle L² norm at most one, the earlier conditional-scarcity.md proves, for 0<kappa<1/3,

    E[(integral log|Z_r+h_0|−m_(h_0))²] <= C_kappa (1−r²)^kappa,   m_(h_0)>=−gamma/2.

Its proof uses the log-integrability result of Nazarov, Nishry and Sodin, Corollary 1.2, DOI 10.1090/S1061-0022-2014-01300-3, and the W845 uniform translated Gaussian comparison. We use the latter quantitative result with all its stated hypotheses; that complete bound is not asserted by the cited corollary alone.

Fix the signs through weighted H_0<=H/(1000 log H), and put m=floor(H_0/k). After factoring out rho^(m+1) and an angular phase the normalized row has modulus rho^(m+1)|Z_rho+h_0|, where orthogonality gives ||h_0||²=rho^(−2(m+1))−1<1 for sufficiently large H. Also (m+1)log rho>=−0.021. Its conditional reference mean is at least −gamma/2−0.021, strictly exceeding (1/2)log(27/56). Chebyshev therefore bounds the conditional viability probability by O_kappa((log H/H)^kappa), uniformly over the fixed signs. No distributional condition on the eight free rows enters this argument.

Set H_(j+1)=ceil(2000 H_j log H_j), starting sufficiently large. The decreasing finite viability events are measurable in their finite prefix. Iterating conditional probabilities bounds their logarithms by −sum_{i<=j}(kappa log H_i−O_kappa(log log H_i)). For u_i=log H_i one has u_(i+1)−u_i=log u_i+O(1). Taking successive differences of u_i²/(2 log u_i) shows sum_{i<=j}u_i~u_j²/(2 log u_j). The summed errors are lower order. Monotonicity and u_(j+1)/u_j ->1 pass to every H. Taking kappa>2eta proves (1).

Jointly viable words are contained in the Cartesian product of the d individual viable sets. Multiplication of d instances of (1) gives every joint exponent eta<d/6. The single-marginal assertion under arbitrary couplings follows directly from (1). The total infinite solution set is compact by the coefficientwise finite closed conditions, so each single projection is compact; positive mass of every cylinder and null measure give empty interior. These conclusions still permit an exceptional full signing.

## Hamming distance of a fair sample from viable words

If the sample at a single weight k consists of independent fair signs, then almost surely

    liminf_{H->infinity} dist_H(sample,W_(k,H)) log log H/log H >= 1/6,

where distance counts changed signs through floor(H/k). The distance can be taken infinite when the viable set is empty. For any fixed 0<c<eta<1/6, the Hamming ball of radius floor(c log H/log log H) in that word space has size at most exp((c+o(1))(log H)^2/log log H), by the elementary binomial bound. The union bound and (1) thus give a summable probability over integer H that this ball meets W_(k,H). Borel–Cantelli and a countable choice of c tending to 1/6 prove the claim. This allows the changes to depend on the whole random sample. For d weights having individually fair marginals, even with arbitrary dependence across weights, the almost-sure lower bound for the sum of changes needed to reach a joint viable word is d/6 in this normalization. Intersect the d almost-sure single-row statements and note that a joint viable word must be individually viable at every chosen weight.

The proof dependencies from the pinned W845 snapshot are included under prior. The exact replay node densities.cjs checks the finite period and the density table. It does not substitute for the analytic argument above.
