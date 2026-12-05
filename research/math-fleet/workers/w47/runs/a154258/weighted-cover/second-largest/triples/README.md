# Three promising Fibonacci indices exclude an arbitrary large prime

Suppose all odd prime factors of a covering step other than its largest Q are at most B. Give every odd prime p≤B one freely chosen residue, including primes that do not divide the step. A family of a given positive stride D consists of the three shifts

    F_s + F_t²,   F_(s+D) + F_t²,   F_(s+2D) + F_t².

For every admissible residue assignment and every stride in the certificate, the finite computation and lifting argument below provide an admissible family all three of whose shifts avoid the chosen small-prime residues. The starting indices may depend on the stride, the assignment, and the parity. If Q covered every shift remaining after those exclusions, its residue would contain all three members of every such family. Subtracting F_t² makes the three Fibonacci numbers equal modulo Q. Catalan's identity gives

    F_s F_(s+2D) − F_(s+D)² = (−1)^(s+1) F_D²,

so Q divides F_D. This holds for every stride. Strong divisibility of the Fibonacci sequence then forces Q to divide F_g for the gcd g of all the strides. At B=151 the gcd is 48, and F_48 = 4,807,526,976 = 2⁶·3²·7·23·47·1103. This excludes Q≥2203. The proven lower bound on the largest prime gives that hypothesis for any candidate progression.

The sign in Catalan's formula follows directly from the determinant of consecutive Fibonacci vectors at s and s+D; equivalently it follows from the addition formula and Cassini's identity. The divisibility argument only uses its absolute value.

## Choosing strides and preserving index admissibility

Let T_p denote the exact period of the pair (F_n,F_(n+1)) modulo p and let L be the least common multiple of 6 and every T_p for odd p≤B. For each prime power in L whose exponent exceeds that prime's exponent in 48, divide L by just that excess power. The resulting strides have gcd gcd(L,48). Each is divisible by 6, so all three indices have identical residue modulo 6. For B=151, L=9651747148243200 and there are eleven strides.

The finite generator chooses indices s,t≥2 so that at least one Fibonacci term is odd and the shift parity differs from the input parity. These facts continue to hold after translating either index by a multiple of 6. All calculations can therefore ignore the prime 2. A further optional restriction on sampled pairs merely takes a subset of admissible witnesses.

## Lifting a three-position family

At one removal step let R be the remaining primes and S the group being removed. Put H=lcm(6, T_p for p in R outside S). Given starting indices s,t whose family avoids all remaining primes outside S, translate them to s+Hu,t+Hv. This preserves every family residue already avoided. For p in S put g=gcd(T_p,H) and d=T_p/g. As u and v range independently through a common multiple of the finite orbit sizes, the translated indices modulo T_p range uniformly over the d² ordered pairs in their fixed congruence classes modulo g.

The checker enumerates all residue classes modulo g of the two starting indices and all d² pairs in each class. For each possible target residue mod p, it counts pairs where at least one of the three shifted values hits the target. Equal residues from a single pair count only once. The maximal such count divided by d² is an upper bound on the probability of failure at p, valid uniformly over the starting family. If the sum over S is strictly below one, some translation avoids all primes in S while preserving the others. Different primes' lift events can depend on each other. The union bound suffices. Reverse the recorded removals starting from the finite core.

After removal, a finite row is an admissible pair (s,t). At a core prime p, the row can be hit by any one of its up to three computed residues. The weighted search asks whether one residue per prime can hit every sampled row. A negative result gives a wholly safe triple for every assignment, since at least one row remains unhit. At B=151 all 22 parity/stride obligations close. The cores comprise 12 or 16 primes, with 8,192 witness pairs per parity. Many strides induce identical reduced instances and share a finite calculation.

## Reproduction

From the workspace root, run

```sh
python3 research/second-largest/triples/run.py 151 /tmp/triples-b151-replay.json
cmp /tmp/triples-b151-replay.json research/second-largest/triples/b151.json
```

The executable uses the slot weights and pivot threshold from research/weighted-core.cpp with each row's up to three distinct residues included once. Use --python-peaks to recompute every group cost via the reference Python orbit enumeration instead of the C implementation. The JSON contains all strides, complete prime-group removals and exact costs, reduced cores, finite-search outcomes, and the integer radical bound.
