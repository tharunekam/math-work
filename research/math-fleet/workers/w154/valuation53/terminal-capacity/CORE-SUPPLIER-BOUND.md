# A prime factor greater than 2²⁰⁴⁸ in the repeated-53 case

Let n be unitary perfect, let 53 be its unique repeated odd prime, and write a = v₂(n), e = v₅₃(n). If **4096 divides e and a ≡ 2 (mod 4)**, then **n has an odd prime factor P > 2²⁰⁴⁸**. This includes both surviving cases of H4.R3.H2. The largest prime therefore has at least 2,049 binary digits. The argument leaves the requested uniform upper bound on a open.

Assume P ≤ 2²⁰⁴⁸. Since P is odd, P+1 ≤ M = 2²⁰⁴⁸. The [terminal inequality](TERMINAL-CAPACITY.md) gives e ≤ 315203, with no contribution from the binary seed. The first six dyadic obstructions, at levels 12 through 17, give 262144 ∣ e. The obstruction proof and reduction both passed the stock Lean checker. Since e ≥ 2, it follows that **e = 262144**. Every ordinary prime contributes at most 357 copies of 53, and contributes at least one copy of 2. The valuation identities give e ≤ 357a, hence a ≥ 735. [Twenty-obstruction checker receipt](../official-h4r3/receipts/47522606176-verified.json)

## Why seven small primes are mandatory

The canonical frontier proof chooses the explicit bound 63 when the three listed prime sets are all absent. Every set contains 7, 13, 127, 211 and 421. Its side conditions on a hold here. If a ≡ 10 (mod 20), then 25 divides 2^a+1 since 25 divides 2¹⁰+1 and a/10 is odd. If a ≡ 14 (mod 28), the same argument gives 29 ∣ 2^a+1. Since 5 also divides the binary seed, the components 5+1 and 29+1 would supply two copies of 3. Both cases contradict the uniqueness of the repeated odd prime. Because a > 63, the five primes are forced. The factor 5 of the binary seed forces 5 and then 3. Thus the mandatory set is C = {3,5,7,13,127,211,421}. This use of the frontier proof, including its numerical bound and common core, is previous work. The proof credits @ChristFollower873461, @cristian-frunze, @aroth01 and @Kay0k1. [Canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R2.lean) · [Canonical proof choosing 63](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R2.H1.lean)

The binary seed supplies 5. The components 5+1, 13+1 and 421+1 supply 3, 7 and 211. Each of these simple primes occurs just once in the entire unitary product. A different ordinary component cannot consume any of these four primes. Also, the product W of (p+1)/p over C is 6946816/3475355. If x is another ordinary prime, then W(1+1/x) < 2. Consequently x > W/(2−W) = 3473408/1947.

## Enumerating large-prime suppliers

For the fourteen tested terminals t > M/2³⁶, every ordinary supplier y has the form k t−1 with k even, k ≤ 2³⁶. Every odd prime factor of k different from 53 occurs just once and is itself ordinary. It cannot be one of the four primes already consumed.

A complete superset of possible multipliers can be generated from the small possible primes. To find a small possible ordinary prime x in [L,2L), with L a power of 2, factor x+1. An ordinary odd prime q dividing x+1 is at most (x+1)/2 ≤ L, hence strictly below L. Therefore x+1 is a power of 2 times a power of 53 times a squarefree product of previously available ordinary primes. Apply the forced abundance and residue conditions to x outside C and reject any failed primality test. Retaining composites only enlarges the catalogue. The same generation then enumerates every possible k. This adapts the small-prime frontier construction to the coefficients of suppliers for very large terminals.

For each candidate ordinary x, test the primary and binary seeds and every possible larger supplier, recursively. The first implementation tests the binary order against an explicit common multiple. The replay solves for an admissible a directly using bounded discrete logarithms. The [supplier-chain proof](SUPPLIER-REACHABILITY.md) gives the chain charge and explains why the recursion terminates. All trial divisors are proper for the large parents here.

| Quantity | Result |
|---|---:|
| Terminal candidates after the base-3 test | 1,006 |
| Sum of their chain capacities before the supplier search | 264,578 |
| Terminals with no possible supplier | 14 |
| Capacity removed | 2,569 |
| Remaining upper bound on e | **262,009** |
| Required e | **262,144** |

The generator retains 13,029 possible multipliers and visits 39 distinct supplier nodes. The independent replay uses a priority queue to construct multipliers in increasing order, tests strong probable primality with bases 2 and 3, and retains 10,296 multipliers. It checks the same fourteen exclusions and the same total using 34 distinct nodes. For example 6601 = 7·23·41 survives both ordinary Fermat tests and fails the stronger screening. The more permissive catalogue also suffices. The resulting contradiction proves the stated prime-factor bound.

## Replay

```sh
python3 core_terminal_reach.py terminal-2048-pairs.txt --bits 2048 --radius 36 > generated.json
cmp generated.json terminal-2048-core.json
python3 verify_core_terminal_reach.py terminal-2048-pairs.txt terminal-2048-core.json
```

The checker receipt in the first paragraph concerns the dyadic obstruction theorem. The larger numerical bound uses the explicit finite computation here. The ordered base list has SHA-256 `71429558d4e40749e230d48c206a032dee54421355f7b98d8b23b415c2d38657`. GMP, OpenSSL, and a separate pure-Python computation independently reproduced all 1,283 initial coordinates. The supplier certificate has SHA-256 `38b03982a39f144d9a6e6023a31752297ce4c979a0d9022bda9fa08a2e1bc716`. The two supplier implementations use different primality filters and different algorithms to test binary-seed membership.
