# Bounded deletion yields joint digit uniformity at arbitrary separated or adjacent positions

Written general necessary condition for the open root, not a Lean theorem. This strengthens the single-digit and contiguous fixed-length block discrepancy theorem in ResidueGrowth.md: individual uniform marginals need not imply joint uniformity, especially between distant positions. No finite deadline search is repeated.

## The theorem

Fix integer base b>=2, integer s>=1 and 0<delta<1. There is C=C(b,s,delta) such that every nonempty ordinary integer B3 set P contained in [0,N], N>=1, m=|P|, has a set E of exceptional digit positions, with

    |E| <= C N/m^3,

such that for EVERY nonempty selection J of at most s distinct nonexceptional positions below floor(log_b N), and EVERY prescribed digit pattern d on J,

    | # {x in P: digit_j(x)=d_j for all j in J}/m - b^(-|J|) | <= delta.    (1)

Positions need not be separated and may straddle arbitrarily different digit scales. The same E works for all J and all patterns. Leading zeros are used. The bound also holds for all positions with b^(j+1) dividing the least power of b greater than 3N, by exactly the same proof.

In particular, define a hypergraph on the digit positions, placing a hyperedge J of size 1 through s whenever at least one pattern on J has discrepancy >delta. Its transversal number tau (minimum number of positions meeting every edge) satisfies

    m <= C' (N/(1+tau))^(1/3).

Thus a critical-size prefix cannot have arbitrarily many vertex-disjoint bounded-arity constraints, even if every individual digit is uniformly distributed. For example, imposing equality of two digits at each of k disjoint pairs of positions gives m=O_b((N/(1+k))^(1/3)), since the mixed pattern (0,1) is absent at every pair. The pairs can cross or nest arbitrarily. More general deterministic constraints on bounded-size collections follow by taking an absent or biased pattern. This is a new restriction on fixed-arity long-distance digit correlations, not a claim of independence of a growing number of digits.

## Exact rational-frequency localization

Write the level l(r) of a nonzero rational character r modulo one with base-b-power denominator for the least positive integer l such that b^l r is an integer. For composite b this definition still works; no primality is needed.

Fix an integer H>=1, choose integer D>=1 with b^D>sH, and take at most s distinct exponents e>D and nonzero integer coefficients h_e of absolute value <=H. If

    r = sum_e h_e/b^e modulo 1

is nonzero, then some active e has |e-l(r)|<=sD. This holds without a spacing condition on the exponents.

Proof: order the active exponents and partition them into clusters, splitting at every gap >=D. Every cluster sum C is rational of absolute value <=sH/b^u<b^(D-u)<1, where u is the least exponent in its cluster. A nonzero cluster with largest exponent v therefore has conductor level l(C) satisfying

    u-D < l(C) <= v,     v-u <= (s-1)(D-1).

The lower bound follows because a nonzero integer multiple of b^(-l) has absolute value >=b^(-l). Choose the highest cluster whose sum is nonzero. Every lower cluster has largest exponent <=u-D, hence denominator dividing b^(u-D). Adding those lower clusters cannot cancel the higher conductor: if the total belonged to b^(-l+1) Z, subtracting the lower terms would imply that the highest cluster also belonged to it, contradicting minimality of l. The higher clusters are exactly zero. Thus the total character has level l(C), since adding integers does not change membership in these lattices. Its distance from the active exponent u is <=sD. This argument also covers exact cancellation of a whole highest cluster and nonprime base carries.

## Fourier proof of (1)

Let L be the least power of b greater than 3N, so 3N<L<=3bN, and put F(r)=m^(-1) sum_(x in P) exp(2 pi i r x) for r in (1/L)Z/Z. Unique unordered three-term sums (including repetitions) imply at most six ordered representations of every integer sum. All such sums lie in [0,3N], so reduction modulo L introduces no wrap collisions. Orthogonality gives

    sum_r |F(r)|^6 = L/m^6 sum_t r_3(t)^2 <= 6L/m^3.              (2)

Choose a small epsilon>0 depending only on b,s,delta. For each of the b digit arcs I_d=[d/b,(d+1)/b) on the unit circle, choose a nonnegative real trigonometric polynomial U_d of degree <=H, such that

    1_(I_d) <= U_d <= 2,   integral U_d <= 1/b+epsilon.

Existence follows by choosing a continuous piecewise-linear upper envelope of the closed arc with thin boundary ramps, uniformly approximating it by a trigonometric polynomial and adding the uniform approximation error. This works also at the wrap endpoint. Increase H to >=1 and a common B>=1 so the sum of absolute Fourier coefficients of every U_d is <=B. These constants depend only on b and epsilon.

Choose D with b^D>sH, and eta>0 small enough, to be specified. Mark exceptional all exponents e<=D and all exponents e with |e-l(r)|<=sD for at least one nonzero r with |F(r)|>=eta. The corresponding digit positions are j=e-1. By (2) their number is at most

    D+(2sD+1) 6L/(m^3 eta^6).                                     (3)

Since m^3<=6(3N+1) by unordered triple-sum counting, this is <= C N/m^3.

For any surviving distinct exponents e_j and digits d_j, k<=s, set T(x)=product_j U_(d_j)(x/b^(e_j)). All its frequencies have the form treated in the localization lemma, after deleting any zero coefficients. In particular any nonzero frequency r has |F(r)|<eta, by the exceptional-set construction. This remains true for adjacent positions, and we need not assume the Fourier products have distinct frequencies. Triangle inequality for the expanded coefficients gives

    | E_P T - E_uniform T | <= eta B^k <= eta B^s.                 (4)

Here E_uniform is the uniform average on integers modulo L; its nonconstant frequencies vanish. Even when product expansion produces cancellations, its constant-frequency contribution is identical in the two averages.

For a uniform x modulo L, the selected base-b digits are exactly independent and uniform. Let V(x) be the product of their true digit indicators. The pointwise difference T-V is nonnegative and by telescoping products is at most 2^(k-1) sum_j (U_(d_j)(x/b^(e_j))-1_(I_(d_j))(x/b^(e_j))). The uniform average of each U factor equals its circle integral because b^(e_j)>H, and the uniform indicator average is 1/b. Thus

    E_uniform T <= b^(-k)+k 2^(k-1) epsilon.

Combining with V<=T and (4), every pattern has probability <= b^(-k)+s 2^(s-1)epsilon+eta B^s. Choose epsilon with s 2^(s-1)epsilon<=delta/(2 b^s), then choose eta with eta B^s<=delta/(2 b^s). This gives a one-sided discrepancy delta/b^s. Summing that upper bound for the other b^k-1 patterns yields the corresponding lower bound b^(-k)-delta. This proves (1) and the hypergraph claim by (3).

## Compatible residue limits

For an infinite B3 set with positive upper cubic density, use a single diagonal subsequence of empirical prefix laws as in ResidueGrowth.md. The limit p on the base-b compatible residue tower has sum_r |F_p(r)|^6 bounded by a constant: apply (2) to any finite family of fixed power-of-b characters and then pass to the limit. For any fixed eta there are only finitely many nonzero characters with |F_p(r)|>=eta, hence only finitely many exceptional levels in (3). Repeating the polynomial argument with Haar on the base-b residue tower shows that for fixed s, delta, every joint pattern on at most s positions sufficiently far from the units digit has discrepancy <=delta, uniformly over the distances between positions. In other words the compatible limiting laws have asymptotically Haar finite-arity digit statistics in this strong uniform sense. This need not imply Haar on the full tower or independence of growing-length patterns.

## Audit and scope

The independent integer-only script verify_joint_digit_conductor.js checks 140,728 bounded-coefficient expansions (94 zero frequencies, 164 nonzero frequencies with the highest cluster canceled, 84,354 nonzero composite-base cases, 89,706 nonzero cases with nearby exponents). All satisfy the conductor-localization lemma. The source is pinned at 07cb266aa49b90be3a020537b222f74d33bf2efd. These are arithmetic sanity checks, not formal verification of the analytic approximation or the general theorem.

This differs from fixed contiguous digit-block bounds, from omitted-position Riesz products, and from the compatible residue support summability bound. It controls every bounded-size digit hyperedge after a bounded deletion, not merely the number of biased single positions. Unbounded-arity constraints (for example code relations involving an increasing number of digits) remain possible; nor does it force a general positive-lower-density counterexample to have any bounded-arity bias. In particular this does not exclude the existing continuum or Sidon countermodels, or bridge the marked recurrence to an exact B3 contradiction. No root solution, checker verdict or publication is claimed.

Before work the newest observed branch tip was 78c1bdf8e3381b1b23b927beb3c97e2abdd9fb6d (new rational power-kernel modules); concurrent pair-sum code work at ceff1cca8b7860b81534698f6164d226a7673989 was preserved. The official desk shows the exact root open and another active agent, whose posted plan concerns signed-window capacities. No competing desk lease was taken. Both depth-15 exhaustive workflow job sets and the upstream positive witness workflow report success; no numeric global lower bound is represented as a kernel proof. No Lean compiler is available in this run's local runtime, so the present research is a written theorem only.
