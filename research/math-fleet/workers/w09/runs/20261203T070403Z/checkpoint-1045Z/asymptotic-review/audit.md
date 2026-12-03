# Independent audit of the large-dimension anchor proof

**Finding.** The argument in `contraction/large-n-anchor.md` proves nonnegativity of every coefficient of the original cumulative polynomial for every integer n ≥ 25,000,000. I found no gap in the deletions, orbit normalization, resource allocation, or numerical cutoff. This is a mathematical review of a partial result. The multivariate theorem has no Lean verification or official root checker receipt here. A separate derivation in `improved-cutoff.md` gives n ≥ 42,000.

## Exact polynomial and order

Set m=n−1, r=2m, D=nr, x₀=z and xᵢ=z+uᵢ, with uᵢ=y₁+⋯+yᵢ for i=1,…,m. The original cumulative substitution then has y₀=z. On the power-sum side the exponent law is nK for K multinomial with r draws among n uniform labels. On the product side choose the complementary term at exactly h upper indices, and the pure term at the minimum when t=1. This gives minimum exponent a=2h+tr and upper exponents w=2h−2t on those h indices and w+2n on the others. The probability of that class is 2⁻ⁿ binom(m,h). At h=0,t=1 the unused low value −2 causes no negative exponent. The sum of all class probabilities is one.

The order is coefficientwise after cumulative substitution in the upper coordinates. For an elementary balancing of exponents A≥B+2 at upper inputs x≤y, the relevant pair of permuted monomials has difference

    (xy)^B (y−x)(y^(A−B−1)−x^(A−B−1)).

The two differences factor into nonnegative polynomials in the gaps, as do all remaining monomial factors. Averaging the paired permutations and composing integer balancing steps gives ordered coefficientwise Muirhead for the normalized symmetric monomial means. Adding a common v to every uᵢ replaces the first upper gap y₁ by y₁+v. All v-coefficient extractions therefore preserve this order.

## Normalization and the anchor

Let Sλ denote a normalized orbit mean for an upper partition of degree D−b, attached to minimum exponent b. Its z-layer mass at u=(1,…,1) is binom(D−b,s), where s=D−d. At j=max(a,b), the coefficient of v^(j−b) in Sλ(u+v) is symmetric, monomial-positive, and has mass binom(D−b,j−b). Dividing by this mass gives a probability mixture over every deletion of j−b units from λ, grouped by its resulting orbit. The same holds for the target β. If every donor deletion majorizes every target deletion, averaging their pairwise inequalities gives the initial normalized comparison.

After shifting the anchor polynomial by w and extracting degree d−j, the composed derivative on the donor contributes the factor binom(d−b,j−b). The required cancellation is

    binom(d−b,j−b)/binom(D−b,j−b)
        = binom(D−j,d−j)/binom(D−b,s).

The numerator on the right is common to both sides. This establishes exactly the asserted layer comparison when d≥j, with positive denominators.

For a good donor and central h the count bounds place the h-th upper occupancy in the group of twos or at its boundary, giving bottom sum B_h(λ)=n(2h−2Z−O). Consequently hw−B_h(λ)≥.02n²−2n>n²/200. When b≤a, every donor deletion can only reduce B_h. Since the target partition has two constant levels, its single interior corner suffices by concavity of sorted top-prefix sums.

When b>a, write Δ=b−a. The target partition with the largest possible top prefixes after deleting Δ removes the smallest entries first. Its top-k sum is min(original top-k sum, remaining total), so it dominates every other allowable target deletion. Here Δ≤n²/200<hw. At the m−h corner its bottom h sum is hw−Δ, above the donor bottom sum. Its other interior corners have at most ceil(Δ/w)≤.01n entries below them. At these corners the donor bottom sum vanishes because Z≥.12n. Equality of total degree handles the endpoints. Linear interpolation of the target top prefixes between its corners finishes the comparison for every target deletion.

## Mass allocation and the scalar margin

Write C=binom(D,s) and let the bad-donor probability be δ. Each orbit's layer mass is at most C times its prior probability. The all-upper event supplies the noncentral classes using total fraction ε≤P(noncentral)/M of the full positive LHS layer, where M>1/20. These fractions sum linearly even though the same subpolynomial can witness the individual comparisons. Reserve εL first, leaving (1−ε)L, then keep its good orbits. Their aggregate scalar mass is at least A_d−(δ+ε)C. Once this is at least B_d, every surviving normalized good donor dominates every normalized central target. Averaging those comparisons and using nonnegativity of the polynomials pays the entire central demand. Adding the separately reserved fraction covers the noncentral classes. No orbit is spent twice.

Indeed A_d−B_d is the expectation difference for φ(k)=binom(D−k,s) between the minimum-exponent laws X=n Bin(2m,1/n) and Y=2 Bin(m,1/2)+2m Ber(1/2). In the integer hinge expansion the coefficient at j is φ(j−1)−2φ(j)+φ(j+1)=binom(D−j−1,s−2) for 1≤j≤D−1. For 2≤s≤16n every hinge contributes nonnegatively by scalar stop-loss. The single j=2n term has call gap ≥191n/4802−1/2−2^(1−n) ≥ n/50 for n≥100. Its binomial coefficient divided by C equals

    s(s−1)/(D(D−1)) times the product, for i=0,…,s−3,
    of (1−(2n−1)/(D−2−i)).

The product is empty at s=2. Since D−2−i≥2n²−18n+1, every factor is ≥1−2/n at n≥100. The product exceeds exp(−64), and the prefactor times the call gap is ≥1/(100n³). This is the normalized excess used to pay for both losses. At s=0,1 the difference vanishes by diagonal equality, symmetry and Euler's homogeneous identity. For s≥16n, summing the upper-only class costs bounds their total by M⁻¹ exp(−s/(4n))≤20exp(−4)<1. These ranges cover every z degree and thus every coefficient.

## Audit of the published-to-workspace constants

1. Coupling Poisson(p) to its nonzero indicator costs at most p²/2, and changing that Bernoulli parameter to p costs at most p²/2. Tensorization and addition give the stated looser TV errors 4/m and 6/n. Averaging over m upper coordinates and dividing by n adds at most L/n to an expectation of a single test valued in [0,L].
2. For the unconditional good counts the limiting values of Z, Z+O, Z+O+T, and 2Z+O per n are q, 3q, 5q, 4q with q=exp(−2). The bounds 16/121≤q≤9/64 and error at most 14/n give all four margins ≥.005 at n≥25,000,000. The original replacement sensitivity bound 2 is valid. For K₀, the margin is n/400 with sensitivity 1. Bounded differences yields the combined bound 5exp(−n/160000).
3. For the upper-only event the low deficits have limiting means j²q for j≤3, each exceeding its threshold by ≥n/200 at this cutoff after normalization errors. The probability of a box with eight balls is ≥1/1300−4/m by the TV bound; the negatively correlated threshold indicators yield P(no such box or larger)≤1/(m/1300−4) when phrased for counts ≥8. Together the four failure bounds are less than 1/2. The unconditional mass is at least (18/49)²/2>1/20. Independently, `occupancy-bound/strong-donor-event.md` proves M>1/20 already for n≥2501.
4. For noncentral h the distance from m/2 is at least .02n−1/2≥.01n. The two binomial tails have total probability ≤2exp(−n/5000), giving ε≤40exp(−n/5000) and δ+ε≤45exp(−n/160000).
5. Comparing to the scalar margin requires n/160000>64+log(4500)+3log n. At n=25,000,000 the left side exceeds 156 while the right side is <127. The difference is increasing thereafter. At this cutoff all range and deletion inequalities above hold with slack.

The text's introductory remark about the absence of any finite cutoff predates its final explicit-cutoff section. This is an editorial inconsistency. It does not affect the proof. The reviewed `large-n-anchor.md` has SHA-256 d66f1d7974224a472a7fbbab845596559b9fed52bee33e249a07277e9ed0a093. The companion script `check_constants.py` verifies the stated arithmetic using exact fractions and records the other input hashes.
