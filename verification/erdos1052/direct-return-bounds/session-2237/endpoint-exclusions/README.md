# Direct-return primes in the repeated-53 unitary-perfect case

Let n have prime-power factorization ∏p^e and satisfy the unitary-perfect equation ∏(p^e+1)=2n. Suppose 53 is the unique odd prime whose square divides n. At k=18 or k=24, write its exponent as 2^k·t with t odd. For a prime q dividing 53^(2^k·t)+1, impose the two return congruences q ≡ 1 (mod 3·2^(k+2)) and 53² ∣ q+1.

| Level | First arithmetic prime | All multipliers giving it | Lower bound on q in the unitary-perfect case | Odd multiplier attaining the new bound arithmetically |
|---:|---:|---|---:|---:|
| 18 | 210817253377 | 201051 mod 402102 | 308017102849 | 73437 |
| 24 | 3453757685761 | 17155 mod 34310 | 49261395836929 | 183513 |

Both first primes are impossible divisors of n. The last two columns give the exact minima among primes satisfying the two return congruences and the odd-seed condition after removing the respective first prime. Occurrence as a divisor of an actual unitary-perfect n remains open.

## Why the first two primes cannot occur

Every ordinary odd prime p other than 53 occurs in n to exponent one. The product equation implies p+1 ∣ 2n. Two distinct ordinary primes p and r supply their two distinct factors, so (p+1)(r+1) ∣ 2n. The uniqueness assumption implies 9 ∤ n.

* If 210817253377 ∣ n then 109 ∣ n, since 109 divides its successor. The successor of 109 is 110, forcing both 5 and 11. Their successors 6 and 12 give 72 ∣ 2n, implying 9 ∣ n.
* If 3453757685761 ∣ n then 614766409 ∣ n. Its successor is divisible by 17, so 17 ∣ n. The successor 18 gives 18 ∣ 2n, again implying 9 ∣ n. The certificate for the intermediate prime 614766409 checks every potential divisor through its integer square root.

The 53 prime-power component gives 53^(2^k·t)+1 ∣ 2n. An odd prime dividing this seed therefore divides n. The exact multiplier classifications in the neighboring odd-multiplier directory give 201051 ∤ t at level 18 and 17155 ∤ t at level 24. FactoredUnitary.lean formally derives the successor, paired-successor, and seed rules from the finite prime-power factorization and the product equation.

## Why these lower bounds are exact for the stated arithmetic search

All congruence solutions beyond the old endpoints have differences divisible by 8836349952 and 565526396928, respectively. Number rows starting with the first endpoint as row zero. At level 18 the next odd-seed prime is row 11. Nine earlier nonzero rows have explicit proper factors, and one fails the odd-seed test. At level 24 the next is row 81. Seventy-three earlier nonzero rows have explicit proper factors, and seven fail the seed test.

For the modular exclusions, set A = 53^(2^k) mod q. An even exponent e with A^e ≡ −1 prevents A^t ≡ −1 for odd t. Raising both residues to the opposite power would give incompatible values for A^(et). An odd exponent e with A^e ≡ 1 rules out A^t ≡ −1 for every t by the same argument. Both arguments assume only q > 2. The immediately following congruence primes 219653603329 and 15895338418177 illustrate the first and second obstructions, respectively.

At the final rows the proof checks primality, both congruences, oddness, and divisibility of the original power with the listed multiplier. NextSeedPrimes.least18 and least24 state arithmetic minimality. NextSeedPrimes.unitary18 and unitary24 give the corresponding lower bounds for any factored unitary-perfect number satisfying the hypotheses. They do not assert existence of such a number.

## Verification

The modules use Lean 4.33.1 at revision 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. From the research branch root, run:

```sh
D=verification/erdos1052/direct-return-bounds/session-2237/endpoint-exclusions
python "$D/replay-exclusions.py" --bin "$(lean --print-prefix)/bin" \
  --bounds lemmas/DirectReturnBounds.lean --receipt /tmp/exclusions-receipt.json
python "$D/next-seed-rows.py"
```

The first command builds the entire dependency chain in a new directory and replays it with leanchecker. The second reproduces the proper-factor and modular checks in Python's standard library. The separate application using the original Mathlib predicate Erdos1052.IsUnitaryPerfect is tracked in the sibling unitary directory and has a separate hosted checker.
