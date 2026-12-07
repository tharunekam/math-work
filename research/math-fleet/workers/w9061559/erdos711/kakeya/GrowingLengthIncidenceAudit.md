# Verification of the progression-union estimate

Let L=2 floor(k/2), P=π(n)−π(n/2), u be the union size after lifting the P prime progressions, and κ the maximum number of those primes dividing any integer from 1 through 2nk. For n≥2 and k≥4, the result has the explicit finite form

    K_k(n) ≥ (1/20) min{(P k³/κ)^(1/2), (P² k³/κ²)^(1/3)}.

The reduction modulo nk requires no restriction on the original integer anchors. Each lifted anchor is in [0,nk), and its last term is less than 2nk because its difference is at most n. The set with all representatives and all representatives plus nk has cardinality at most 2|A|. The prime family is nonempty by Bertrand's postulate. For n>2 the factor κ is at most log(2nk)/log(n/2), since the product of any distinct prime divisors divides the integer. The case n=2 in the finite inequality uses the definition of κ directly.

For the lower estimate, the exact path count of Chen and Korsky is (L/2−1) times the sum over u vertices x of deg(x)(deg(x)−1). The degrees sum to PL. If u≤PL/2 then, by Cauchy–Schwarz and L≥4, this count T is at least P²L³/(8u).

For the upper estimate, the two vertices v,w in the middle half-progression have the same index parity, so their midpoint x is a point of the full progression. From (d,x,w) one recovers v=2x−w and the parity branch of d. The middle direction divides the nonzero difference w−v and has at most κ choices. For each choice its parity is determined. For a fixed d, the residue of w modulo d is 2x−a_d. This affine map has at most two preimages, giving the factor √2 after Cauchy–Schwarz. The sum of squared residue counts over the P directions counts all pairs in U with a common residue. The diagonal contributes exactly Pu and each off-diagonal contributes at most κ. Consequently

    T ≤ √2 κ [Pu+κu(u−1)].

Only this initial bound in formula (7) is used. Its final published simplification assumes u≤P. Our finite result allows the larger range u≤PL/2.

Combining gives P²L³≤8√2(κPu²+κ²u³). One summand on the right is at least half the left side. Hence

    u ≥ min{(P L³/(16√2 κ))^(1/2), (P²L³/(16√2 κ²))^(1/3)}.

For u>PL/2 the same conclusion follows from its second term, using P,κ≥1. Since L≥4k/5 and |A|≥u/2, the common factor 1/20 in the finite conclusion rounds down valid constants in both branches.

If k≤n^C for fixed C, κ is bounded in terms of C. The threshold between the two displayed growth rates is k≈P^(1/3). For k=ceil(n^η) the exponent is min(1/2+3η/2,2/3+η). At η=1/3 the smaller expression yields n/(log n)^(2/3). For large η other estimates can be stronger. For example, Gilboa and Pinchasi prove n^(2−o(1)) at k=n for arbitrary pairwise distinct directions. No best-known or historical-priority claim is required.

The independent replay in audit_growing_incidence.js checks 420 finite examples, including arbitrary signed anchors, wraparound, odd and even k, dyadic primes, and mixed composite directions. Forty-three examples test the u≤PL/2 branch. On 200 cases the replay enumerates all 60,528 paths, reconstructs the midpoint encoding and verifies its fiber multiplicity. All 420 cases check the residue-energy and Cauchy–Schwarz bounds using exact integer comparisons. The composite examples test the general path inequalities with κ computed from the actual directions.

Sources: Chen and Korsky, Section 2, https://arxiv.org/html/2607.26450v2; Gilboa and Pinchasi, Theorem 1.1, https://doi.org/10.1137/130941122.
