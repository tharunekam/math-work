# Seven odd prime divisors are necessary and sufficient to exclude repeated prime witnesses

Among arithmetic progressions of **either specified input parity**, the minimum possible number of distinct odd prime divisors of the modulus for which every prime witness has a unique ordered pair of Fibonacci indices is exactly **seven**. The same minimum applies if the requirement is weakened to zero lower relative density of inputs with a repeated prime. In fact with at most six distinct odd factors there are infinitely many inputs in the progression with at least h distinct repeated primes, for every fixed h.

Two sharp examples, with r the least nonnegative representative, follow.

| Input parity | r | M | Odd primes dividing M | Fixed admissible shift with unit residual |
| --- | ---: | ---: | --- | --- |
| Even | 98,400,744 | 179,096,610 | 3, 5, 7, 11, 31, 41, 61 | U(2,3)=5 |
| Odd | 65,570,944,797 | 91,092,620,514 | 3, 7, 17, 23, 47, 107, 1103 | U(2,4)=10 |

Both progressions contain infinitely many actual represented inputs by Dirichlet's theorem. In particular, 635,690,574 has prime summand 635,690,569 on the even progression, and 521,034,047,367 has prime summand 521,034,047,357 on the odd progression. The minimum here concerns the number of different odd primes, with multiplicities of modulus factors unrestricted. No minimum numerical modulus is asserted. An additional odd example with eight odd primes has r=284,526,861 and M=4,119,222,030.

## Upper bound

By the unbounded collision classification in EXACT.md the duplicated shifts are the six small values 9,14,17,22,30,59 and the A and admissible B families. A_t=F_(2t−1)+F_t² for t≥6. B_t=F_(2t−3)+F_t² enters for t≥6 and t≡1 mod 3. For the first displayed modulus the Fibonacci pair returns after 240 indices, for the second after 288. Both periods are multiples of 3. For *every* entry d in each full residue table, gcd(r−d,M)>1 and (r−d) mod M is different from every odd prime divisor of M. Hence n−d cannot be an odd prime when n≡r mod M. The small shifts are checked separately. This proves pointwise uniqueness for every n, including those small enough that a prime could equal a modulus divisor. In the three examples the full tables have 326, 390, 326 entries.

## Lower bound for arbitrarily large prime factors

For even input take the A_t with 6≤t≤144 and t≠1 mod 3. For odd input take both A_t and B_t with 6≤t≤144 and t≡1 mod 3. The resulting samples have 93 and 92 distinct shifts respectively, all of parity opposite the input. We show that six odd primes, however large and with any assigned residues, cannot cover the sample. To cover a shift means that the shift is in an assigned residue class for at least one of the primes.

Enumerate all residue groups containing at least three sample entries for each odd prime p<160. Keep one label p for all its groups so only one of its residues may be selected. Any group meeting at most two remaining entries may be replaced by a free choice of any two entries. The latter allowance strengthens the covering player.

For the larger primes no integer factorization is needed. At each anchor i form every nonzero difference |d_i−d_j| and remove all powers of primes below 160, including 2. Call the results D_j; let D_i=0. Enumerate the gcds greater than one of all nonempty subsets of the nonzero D_j. This enumeration is finite: after incorporating z, adjoin z (when z>1) and gcd(z,g)>1 for each previously enumerated gcd g. For each resulting g, form the set of j with g dividing D_j. Retain distinct sets of size at least three. Give each resulting set its own label. Any actual prime q≥160 hitting at least three shifts has a group occurring in this list. Choose an anchor among its hits and take the gcd G of all stripped differences to the other hits. Then q divides G. Since G divides every such difference, the entire true group satisfies G|D_j. Conversely G|D_j implies q|D_j and therefore j was in the true group. Treating the enumerated larger-prime sets independently even allows separate residues of the same large prime, which can only help the covering player.

The resulting counts of explicitly retained options are 735 and 737. In the weakened covering problem, suppose U entries remain with k choices available. Allow success immediately if |U|≤2k. Otherwise sort the explicit groups by the number of entries they cover in U, retaining groups of size at least three. The sum of the largest k capacities from distinct labels, padded with generic pairs of capacity two, bounds coverage above. If it is smaller than |U|, the search branch fails. For each possible first chosen group in the sorted ordering, remove that group's entries, earlier groups and all other groups with the same label, then recurse with k−1. If the first group's size times k is smaller than |U|, that choice and every later first choice fail. This tests every feasible union because pairs can be chosen last and the first chosen nontrivial group in any putative cover has a definite position in the current ordering. The exhaustive computations both returned false at k=6. The JavaScript search visited 103 and 237 nodes, with 83 and 184 capacity cuts, respectively. Tie-order changes may alter these search counts.

For any modulus with at most six odd prime factors, assign each such prime the input residue r modulo it. At least one sampled d escapes them all. If the modulus is even, n−d is odd, so it escapes 2 as well. In an odd modulus one may first refine to either input parity modulo 2M, preserving the odd divisors. This gives gcd(r−d,M)=1 for a *tail* duplicate shift, and every index in that same Fibonacci residue phase stays compatible. The positive-density and arbitrary-multiplicity conclusions follow from AmbiguousPrimeInputs.md. In particular no such progression has pointwise uniqueness.

The scripts check the finite combinatorial statements. The lower bound and progression-wide conclusions use the mathematical arguments above; a Lean proof of the entire seven-factor optimality theorem has not been asserted. The universal existence problem for A154258 remains open. The standalone verifier requires Python 3.10 or newer:

```sh
python3 verify_sharp_odd_prime_count.py
```
