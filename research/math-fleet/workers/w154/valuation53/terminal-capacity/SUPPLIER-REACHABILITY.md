# Supplier chains force a 2,040-bit lower bound on the largest prime

Let (n) be unitary perfect with 53 its unique repeated odd prime. Write a = v₂(n), e = v₅₃(n), and P for its largest odd prime divisor. In the two residual cases of H4.R3.H2 we have a ≡ 2 (mod 4) and either e ≡ 262144 (mod 524288) or 16777216 divides e. **Both cases imply P ≥ 2²⁰⁴⁰.** The following proof uses the complete 2,048-bit candidate list supplied with this directory.

## Reducing to one exponent

Assume P < 2²⁰⁴⁰, so P+1 ≤ M = 2²⁰⁴⁰. The earlier terminal inequality and the vanishing binary contribution give e ≤ 315203 even at M = 2²⁰⁴⁸. The second residual case is impossible because e ≥ 2. In the first case the unique admissible value is e = 262144. The binary potential inequality at the larger envelope also gives a ≤ 2115797 by summing over the original 1,283 candidate pairs. Details of both inequalities and the base candidate enumeration are in [TERMINAL-CAPACITY.md](TERMINAL-CAPACITY.md).

## A bound for each terminal chain

Let S comprise the odd prime divisors other than 53. Choose one ordinary child r dividing p+1 whenever p in S has such a child. Distinct parents have distinct children since every ordinary prime occurs simply in n. Every edge strictly decreases the prime, so the chosen edges form vertex-disjoint chains, including singletons. Define u(p) = v₂(p+1), w(p) = v₅₃(p+1). Each edge satisfies

    2^u(p) · 53^w(p) · (r−1) ≤ p−1.

Indeed 2^u(p) · 53^w(p) · r divides p+1 and the coefficient of r is at least two. For a terminal t = 2^u 53^v−1 the total weight of its chain is at most v plus the largest nonnegative d for which 2·53^d·(t−1) ≤ M−2, using zero extra whenever even d=0 fails the inequality. To see this, multiply the edge inequalities: a nonempty chain above t has at least one dyadic factor and its top p satisfies p−1 ≤ M−2. By the exact 53-adic balance the sum of the actual chain weights is e.

Since a ≡ 2 (mod 4), 5 divides 2^a+1, and 3 divides 5+1. These consume the sole copies of 5 and 3, respectively. No ordinary prime can supply 5, and only 5 can supply 3. The chain ending at 3 consists of 5→3 and contributes zero. Any other ordinary prime x greater than 5 satisfies x ≡ 1 (mod 3) and x ≢ 4 (mod 5).

## Excluding large terminals by following all possible suppliers

Every ordinary x divides one of the components of the unitary product. Its only possible sources are:

1. The primary seed 53^262144+1. Here the order of 53 modulo x is 524288, so x ≡ 1 (mod 524288). Test the defining modular power.
2. The binary seed 2^a+1 with a ≡ 2 (mod 4), a ≤ 2115797. For a = 2s, s odd, the order of 2 modulo x divides both x−1 and 4s. The generator tests the necessary condition obtained by replacing s with the least common multiple of all odd positive integers up to floor(2115797/2). The independent verifier instead solves 16^j = −1/4 modulo x over 0 ≤ j ≤ floor((2115797−2)/4) by baby steps and giant steps.
3. A larger ordinary prime y = kx−1 with k even and kx ≤ M. Enumerate all k compatible with the forced congruences. Discard a candidate only on a necessary condition such as a proper trial divisor or a failed Fermat congruence, and recursively test the survivors. The recursion terminates because y > x. All trial divisors are smaller than the tested parents.

Of the original pairs under M, 1,004 survive the additional base-3 Fermat test, including the exceptional prime 3. Their combined chain capacity is 262558. Six large terminals have no possible supplier. Their charges are 4, 149, 151, 155, 231, and 291. The remaining capacity is **261577 < 262144**, contradicting the only possible e. Composite numbers that pass the filters only increase the upper bound.

## Reproduction

Run from this directory using the archived candidate list.

```sh
python3 terminal_reachability.py terminal-2048-pairs.txt --bits 2040 --radius 14 > generated.json
cmp generated.json terminal-2040-reach.json
python3 verify_terminal_reachability.py terminal-2048-pairs.txt terminal-2040-reach.json
```

The second program recomputes all charges, verifies every listed exclusion with Python integer arithmetic, and prints the certificate digest for comparison with the replay record. The candidate list, original sieve, and second enumeration using OpenSSL are in this directory. These are reproducible mathematical bounds. A uniform bound on a, the conclusion requested by H4.R3.H2, remains open.
