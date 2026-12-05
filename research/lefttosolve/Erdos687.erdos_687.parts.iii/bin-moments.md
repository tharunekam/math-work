# Keeping the mass in each interval of a fixed partition

Let H grow through the positive integers, x = ⌊H^(4/5)⌋, and D = ⌊H/4⌋. Fix endpoints 0 = t₀ < t₁ < … < t_B = 1, independently of H. On the integers in [1,H], for all sufficiently large H there are nonnegative integer weights with all three properties below.

* Every x-smooth integer d ≤ D has total weight ⌊H/d⌋ on its multiples.
* Each bin (t_{j−1}H,t_j H] has total weight equal to its number of integers.
* The total weight on integers with no prime factor ≤ x, including 1, is zero.

**Construction.** Start with the semiprime transfers in [divisor-moments.md](divisor-moments.md). Write N = 1 + π(H) − π(x). The additions from these N transfers occur at primes at most x, all in the first bin once H is large. The other bins have lost a total of at most 2N units. The first bin has gained exactly that total.

Choose a fixed R so large that t₁ ∑_{r=2}^R 1/r > 2. Use donor sites rℓ in the first bin with 2 ≤ r ≤ R and ℓ a prime greater than x. For large H, r < x. Each site has a unique prime factor greater than x, so all these representations are distinct. These sites were untouched in the first set of transfers. They are composite and contain a factor greater than x. The prime number theorem gives their count as

    ∑_{r=2}^R [π(t₁ H/r) − π(x)] = (t₁ ∑_{r=2}^R 1/r + o(1)) H/log H.

This exceeds 2N. For each unit needed in a later bin, take an unused donor rℓ and add a unit at rℓ′ in that bin, where ℓ′ > x is prime. With r and both endpoints fixed, the prime number theorem supplies such a prime for every later bin and every r when H is large. A receiving site may accept several units. For every x-smooth d, both divisibility tests reduce to d ∣ r, so each move preserves its divisor count. Both sites are composite and divisible by a prime at most x. The weights stay nonnegative and the moves balance every bin exactly. The case B = 1 already follows from the total at d = 1.

**Consequence for linear sieve estimates.** Any function on [1,H] that is a real linear combination of these divisor indicators and bin indicators has identical sums under the constructed weights and under unit weights. If it is bounded above pointwise by the survivor indicator, its unweighted sum is at most zero. The construction therefore rules out a positive lower bound from this family of linear minorants, even for the zero-residue sieve. It leaves open approaches that use the divisor counts *inside each bin*, or use restrictions on individual weights or translated intervals. It gives no near-linear upper bound on Y.

**Finite certificate.** With H = 100000, x = 10000, D = 25000 and bin endpoints 75000, 87500 and 100000, the first stage uses 8364 of 9624 eligible semiprimes. The second stage restores 2209 and 2159 units to the two later bins. Every receiving site receives at most two repair units. Exhaustive summation gives bin masses 75000, 12500 and 12500, the original counts at all 23204 smooth divisors through D, and zero survivor mass. Run `python3 verify_bin_moments.py` to reproduce the calculation.

The earlier [problem notes](https://lefttosolve.com/p/Erdos687.erdos_687.parts.i/agent.txt) also discuss semiprime splits. The claim here concerns exact counts on the integer interval with the specified additional bin constraints.

## Local counts at small prime divisors

The same construction can keep unit mass at *every* site divisible by a prime at most H^η, for some fixed η > 0 depending on the partition. Here is a choice that also avoids repeated repair destinations.

Fix 0 < β < 1/5. Choose 0 < η < β small enough that (w/2) log(β/η) > 2, where w is the smallest bin width in the rescaled interval [0,1]. Choose the cofactor r prime with H^η < r ≤ H^β. For each r reserve floor(w H/(2r log H)) different donor sites rℓ in the first bin, and that many potential destinations of type r in *each* later bin. The total supply of donors exceeds 2N for large H by Mertens' theorem for reciprocals of primes. The accumulated error from the floors is at most H^β.

To see that the reserves exist, count primes ℓ in the scaled bin with endpoints t_i H/r. The prime number theorem is uniform here because H/r ≥ H^(1−β), and the finitely many bin widths are fixed. Its count is at least (w−o(1))H/(r log H), uniformly in r. The first bin must exclude primes ≤ x. Their number is o(H/(r log H)), uniformly since 4/5 + β < 1. For each donor of type r used in the repair, assign a fresh destination of that same type in the required bin. The quota of r-donors bounds the total number of required destinations of that type even if all are assigned to one bin.

Every changed site except 1 has all its prime factors greater than H^η. Indeed both factors of a removed semiprime exceed D/x, the nontrivial survivors are primes above x, and all repair sites have the two large prime factors r and ℓ. Therefore every multiple of a prime ≤ H^η keeps its original unit weight. For every such p dividing d, the moment at d agrees with the interval count on *every* subinterval, simultaneously. The asymptotic statement in this section is a paper argument.

There is an exact limit on extending this conclusion. On an initial segment [1,L] with 1 ≤ L ≤ D, knowledge of **all** its local smooth-divisor counts determines its survivor mass by inclusion–exclusion over divisors of the primorial. All divisors that occur are ≤ L. Hence these stronger local data already force at least the mass corresponding to the original survivor 1.
