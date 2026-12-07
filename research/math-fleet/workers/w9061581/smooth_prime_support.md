# The full registered implication on 163-smooth integers

Every odd number n>1 with all prime divisors at most 163 satisfies the registered A226014 implication. This includes all choices of allowed prime factors and multiplicities, both alternatives in the original statement, and every positive ratio exponent. The enumeration places no separate bound on n.

## Finite reduction from the decimal hypothesis

The decimal condition says that the order of 10 modulo n divides n−1. It excludes multiples of 5. For an odd prime p dividing n, put d=ord_p(10). Then d divides both n−1 and p−1, and neither n−1 nor p−1 is divisible by p. Odd-prime lifting of the exponent gives

    v_p(10^{n−1}−1) = v_p(10^d−1) = v_p(10^{p−1}−1).

Since n divides 10^{n−1}−1, the allowed exponent of p in n is at most the quantity on the right. The checker determines it by successive modular powers, which give bound 2 for p=3 and bound 1 for every other eligible p≤163. Thus every candidate is a product of finitely many explicitly listed prime powers.

For every chosen support prime p, d divides n−1, so no other chosen prime q can divide d. The checker enumerates exactly the supports obeying this pairwise compatibility condition and all possible exponents on those supports. It obtains the decimal order and binary order of n by taking least common multiples of the orders at its selected coprime prime powers. A direct modular check for each small prime power computes its two local orders. The compatibility pruning discards only n that fail the decimal hypothesis.

## Testing the disjunction

There are 863,198,207 compatible integers and 1,530 composite n that actually satisfy the decimal condition. None of those 1,530 has n+1 a power of two. For the binary branch, divide n−1 repeatedly by two to obtain every possible positive-exponent cycle count. The true count is strictly below the order of 2 modulo n and at most φ(n)/2. Fourteen composites retain a proposed count after these bounds.

In three cases, 2 raised to half its order equals −1 modulo n, so the true count equals half that order. For the other eleven the checker traverses the entire binary subgroup and counts its odd least representatives, checking that the first return occurs exactly at the computed order. Every proposed value differs from the actual count. The log records all fourteen comparisons.

## Reproduction

Build and run the independent C++ implementation with GMP using the following commands.

```sh
g++ -O3 -std=c++17 smooth_prime_support.cpp -lgmpxx -lgmp -o smooth
./smooth 163
```

The complete readout is in smooth_prime_support_163.log. A separate Python loop directly checked all 14 displayed orders and odd counts, including the balanced cases. As a second enumeration check, an independent JavaScript BigInt implementation reproduced the smaller 139-smooth run in smooth_prime_support_139.log, including its 77,704,703 compatible integers, 988 decimal composites and all 12 remaining binary comparisons. The proof depends only on exact integer arithmetic and the previously verified orbit-count identity. Numbers containing a larger prime factor remain outside this finite calculation.
