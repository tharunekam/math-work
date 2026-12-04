# The interval constant for periodic Cartesian sets

An earlier W07 calculation gives the fixed-pattern formula used below. For M≥1 and nonempty R⊆Z/M, form the positive integers at most X in the allowed residue classes. Put D=R+R, δ=|R|/M and λ(h)=min{m≥1:mh∈D mod M}. For h uniform among the units of Z/M, the limiting ratio of the number of prime divisors of distinct pair sums to the number of vertices divided by its logarithm equals 2 E(1/λ)/δ as X→∞. One way to obtain the formula is to observe that each residue of D gives all sums in that class between 3M and 2X−3M for sufficiently large X, with distinct vertices even if the two residues coincide. A large prime in class h can occur only up to 2X/λ(h) and all sufficiently large primes in that class up to (2X−3M)/λ(h) do occur. Apply the prime number theorem for the finitely many coprime residue classes. Primes dividing M contribute O_M(1).

Suppose R is a direct Cartesian product of arbitrary nonempty sets R_q in Z/q for the distinct prime powers q dividing M exactly. Then

    E(1/λ) ≥ δ.

Thus this class of periodic constructions cannot improve on the interval's leading constant 2, even if the local factors are sparse or nonconvex. The general W07 height estimate gives the weaker lower bound 1/3 for E(1/λ)/δ without the Cartesian hypothesis.

For the proof take one q=p^e. Let g be the divisor gcd(q, r+s for all r,s∈R_q), using integer representatives. Then all of R_q lies in a single class r0 mod g and 2r0 is divisible by g. If g=q then R_q is a singleton, all its sums are 0 mod q, and Pr(gh∈R_q+R_q)=1=g|R_q|/q. Otherwise set Q=q/g and write R_q=r0+gT. Its normalized pair-sum set in Z/Q is T+T+c for c=2r0/g. At least one of these sums is a unit, by maximality of g.

We claim that T+T+c contains at least (1−1/p)|T| units. Write I for the occupied residues of T modulo p and I_j for the residues containing at least j elements. If I is a singleton, every normalized sum is a unit. Translation by any fixed member of T gives at least |T| distinct sums. Otherwise fix j with I_j nonempty. Every residue in I_j+I+c supports at least j actual sums, by translating its fiber of T by a witness in the second residue. Cauchy–Davenport gives at least min(p−1,|I_j|+|I|−2) nonzero such residues. Since |I|≥2, this number is at least (1−1/p)|I_j|. Sum in j to prove the claim.

Reduction sends the units mod q uniformly to the units mod Q. Therefore Pr(gh∈R_q+R_q)≥|T|/Q=g|R_q|/q. This proof also covers p=2. Set m to the product of all local g. At each q, the factor m/g is a unit, so the same inequality holds with m in place of g. The events at distinct prime powers are independent. Hence Pr(mh∈D)≥mδ, which yields E(1/λ)≥Pr(mh∈D)/m≥δ.

The small diagnostic enumeration in periodic.cpp finds ratio 1 as the minimum over all patterns through modulus 21, up to rounding. It proves no statement about larger general correlated patterns and is unnecessary for the Cartesian theorem.
