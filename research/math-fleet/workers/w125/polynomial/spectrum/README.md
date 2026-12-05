# Rational leading coefficients for A087597

Normalize the positive rational leading coefficient a/q into [1,10), with gcd(a,q)=1. For a nonterminating coefficient, let K be the decimal adjacent-difference transform of the infinite significant digit string of a²/(2q²). Put each difference in the place of the less significant of the two digits. Infinite hits within a fixed polynomial index family with positive K require 8K to be a rational square.

The certificate covers all 2,711,052 normalized slopes with denominator at most 1,000 having a factor other than 2 or 5. Exactly 2,711,049 carry finite-prime certificates proving 8K nonsquare. Three have K=0, namely 4/3, 10/3, and 20/3. Through denominator 200, a separate GMP implementation also constructs and tests the full rational numbers for all 105,444 slopes. Its results agree case by case with the modular certificate. This is an exhaustive result inside the stated range. It leaves slopes of higher denominator and the lower coefficients on the three zero-leading rays open to analysis.

## Independent replay

Generate the canonical witness bytes from the checked source, verify the expected hash, then run the independently implemented verifier.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic residue_certificate.cpp -o generate
./generate 1000 witness-1000.bin > regenerated.csv
cmp regenerated.csv witness-1000.csv
echo "a5064212aecd0a2ad12335c921409ddcaadb6656ebef5a31bd668f40f742cea7  witness-1000.bin" | sha256sum -c -
c++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o verify
./verify 1000 witness-1000.bin
```

The uncompressed certificate's SHA-256 is `a5064212aecd0a2ad12335c921409ddcaadb6656ebef5a31bd668f40f742cea7`. The byte stream follows denominator order and increasing reduced numerator from q to 10q−1. The writer skips denominators supported on 2 and 5. Each positive byte is a one-based index into the primes starting with 1009. A zero byte denotes one of the three explicit zero cases. Each numerator interval has exactly 9φ(q) reduced elements. The 971 eligible denominator rows and their subtotal counts appear in `witness-1000.csv`.

The generator tracks the fractional value W(r) of consecutive digit differences inside the purely periodic tail of r/d, with d coprime to 10. If the next remainder is r' and the first edge is z, then W(r')=10W(r)−z. For any prime p at which the period denominator is invertible, a quadratic nonresidue of 8K mod p rules out a rational square. For every nonzero case one of the first 22 primes in the table suffices.

The verifier independently reconstructs each rational input, strips the nonperiodic prefix by checking the remainder denominator, and incorporates the transition into the periodic word. It recovers the preceding periodic digit via the inverse of 10 modulo d. It computes the integer numerator of a full period, then rotates numerators in reverse order. With period length t, R=10^t−1 and period numerator C, a rotation backwards by the edge digit z gives (C+zR)/10 modulo p. It merges the exact numerator and denominator residues for 8K, then applies Euler's criterion to their product. A rational ratio A/B is a rational square exactly when AB is an integer square. A nonresidue of AB mod p disproves that equality directly. The verifier checks each certificate byte and rejects trailing and missing bytes.

The GMP program obtains the period independently as the multiplicative order of 10 modulo the coprime part of the denominator, confirms that both the preceding digit and remainder return after that period, and builds the entire rational numerator and denominator. The following replays its smaller full-integer audit from the same certificate.

```sh
head -c 105444 witness-1000.bin > witness-200.bin
c++ -std=c++17 -O3 -Wall -Wextra -pedantic exact.cpp -lgmpxx -lgmp -o exact
./exact 200 witness-200.bin > exact-replay.csv 2> exact-replay-hits.txt
cmp exact-replay.csv exact-200.csv
cmp exact-replay-hits.txt exact-200-hits.txt
```
