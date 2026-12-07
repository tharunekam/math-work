# A density-one obstruction to every fixed Fibonacci index box on prime squares

Let M≥1, let r be a unit modulo M, let D be a fixed finite set of nonzero integers, and fix B and k. Relative to prime roots m≡r mod M, the set of roots with the following property has natural density one: for every d in D, the positive integer m²−d has at least k different prime factors greater than B that occur to exponent exactly one. The factors may be required to be different across distinct d. Every fixed finite menu for the input m²+h consequently fails to contain a prime for relative density one of the prime roots, even if several fixed h are considered at once. The center d=0 is always composite and is handled separately.

## Density for one signed displacement

Ignore finitely many primes, including those at most B and those dividing 2dM. Each prime q≡1 mod 4|d| has d as a nonzero square modulo q by quadratic reciprocity and its supplementary laws (including the factor 2: if 2 divides d, the chosen modulus is divisible by 8). There are two roots mod q. Among the q lifts of either root mod q² precisely one remains a root, since the linear coefficient 2x is a unit modulo q. Thus for a uniformly chosen unit mod q² the probability of q dividing m²−d with exact exponent one is 2(q−1)/φ(q²)=2/q.

For any fixed finite list of such q, Chinese remaindering and the prime number theorem in fixed arithmetic progressions give independent Bernoulli events with these probabilities in the limiting distribution of prime roots in the specified class mod M. Let Z count these events. Then E[2^(−Z)]=∏(1−1/q). Hence the relative upper natural density of roots with fewer than k such factors is at most 2^(k−1)∏(1−1/q), for k≥1. The product vanishes as the auxiliary list grows, by Mertens' theorem for the fixed progression 1 mod 4|d|. Every use of prime equidistribution keeps the auxiliary list fixed while the root bound tends to infinity. No uniform estimate for increasing moduli is required.

A finite union over d yields simultaneous relative density one. To obtain disjoint selected factors simply discard all q at most max{|d−e| : d≠e in D}. A prime dividing both shifted squares divides the difference. For a fixed finite list, large enough m also ensures every selected q is proper. The k=0 assertion is immediate.

## Consequences for the registered row

For any finite sets of admissible index pairs and original shifts h, use D={F_i+F_j²−h} with zero removed. For a relative density one set of prime roots, none of these finitely many candidate residuals is prime. In particular for any fixed S,T,H, almost all prime roots in any fixed reduced class have the property that, for every h≤H, every prime representation of m²+h requires i>S or j>T. Existence of a representation remains the original open problem. A standard diagonal selection also gives a slowly growing box size tending to infinity outside a relative density-zero exceptional set, with no effective growth rate claimed.

For the specially prepared mutually coprime menus in commit 13be2c64ee3697972b04532993df0a30986efb54, restrict to the single reduced subclass provided by the finite avoidance lemma. There the pairwise coprimality and small-prime exclusion hold on every sufficiently large prime root. The analytic result upgrades the existence of k large prime factors in each row to relative density one there, and supplies exact multiplicity one. This is an ordinary analytic proof. Its two distributional inputs have not been certified in this worker's pinned Lean toolchain.

## Sources

* [Kenneth S. Williams, Mertens' Theorem for Arithmetic Progressions, Journal of Number Theory 6 (1974), 353–359](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).
* [Kiran Kedlaya, Notes on analytic number theory, Section 4.4](https://kskedlaya.org/ant/chap-primes-in-ap.html), for prime equidistribution in fixed reduced classes.
