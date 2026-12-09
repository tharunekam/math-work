# Binary prime roots and the 305-entry physical catalogue

The original 305-entry catalogue of session `sess-20261208-2227-4763f2` contains exactly one prime dividing either of the binary components at indices 2657 and 2659. That prime is 5. The calculation checks all 610 index–entry pairs against the published Lean list. Its two catalogue declarations use only `propext` and `Quot.sound`. The other declarations below use the standard three Lean axioms.

## Physical support consequences

The physical statements assume the original repeated-41 supplier laws for the ordinary primes. A second predicate of occurring primes must satisfy the original `SuccessorLaw`, and every ordinary prime must occur. Under these hypotheses each of the two indices dividing the half-exponent forces four distinct ordinary prime factors greater than one trillion. When both divide, ten distinct ordinary prime factors of the mixed binary component exceed one trillion. The four-prime and ten-prime statements require no global size cap.

If every ordinary prime is at most one trillion, the indices 2657 and 2659 are each excluded. Under the earlier parity, residue and size hypotheses on the full exponent, each nontrivial divisor of its half is then at least 3001 and the full exponent is at least 6002. The physical successor hypothesis and the ordinary-to-occurring inclusion appear explicitly in these declarations.

## General prime indices

For every prime index greater than 5, exactly one factor of 5 divides its binary component. The proof reduces the exponent modulo 10 and calculates the four possible nonzero residues modulo 25. At prime indices at least 2657 each of the two odd Aurifeuillian factors exceeds 5. Each contributes a prime different from 5. Their difference is a power of two, so the two primes differ.

The index 369,541,363 is impossible under the repeated-41 supplier laws alone. A complete Lucas certificate proves primality of 14,781,654,521, and verified modular exponentiation gives a residue of −1 at that index. Its successor is divisible by 3, which already has the distinct supplier 5.

Prime factors different from 5 cannot be shared across two distinct prime indices. If a prime divides both binary components, it divides the gcd of the two numbers obtained by subtracting 1 from the corresponding powers of 16. For distinct prime indices that gcd is 15, and 3 never divides a binary component. Consequently any finite set of large prime indices admits a set of distinct non-5 prime roots with exactly twice its cardinality. The arithmetic statements on wing factors, root disjointness and cardinality do not assume any support model.

## Multiplicative order at every prime index

If a prime different from 5 divides the binary component at any prime index `d`, the multiplicative order of 2 modulo that prime is exactly `4*d`. Its predecessor is divisible by `4*d`. This includes the index 2. The proof first excludes 2 and 3 as roots. The order divides `4*d`, its half-power is −1, and an order dividing 4 would make the prime divide 15. These facts eliminate every proper divisor of `4*d` allowed by primality of the index.

For an ordinary prime greater than 15, the supplier laws strengthen the progression to 1 modulo `12*d`. The case `d=3` is covered explicitly by factoring 65. For any finite set of prime divisors of the half-exponent, each at least 2657, the original supplier laws alone give a set of ordinary prime witnesses of exactly twice the cardinality. Each witness is a non-5 divisor of the binary component at its assigned index, has exact order `4*d`, and lies in the `12*d` progression. The order forces the prime above every anchor, which allows the supplier seed law to apply.

## Replay

`python3 replay.py` checks the source hashes, both recorded exits and commands, the compiler and checker output hashes, and each named axiom audit in the six detailed JSON receipts. Each receipt includes the original compiled-object SHA-256, timings, and maximum resident memory. The [direct dependency inventory](direct-inputs.json) records the source and compiled-object hashes of the seven project modules imported from the two prior builds.

After building the existing [22 residual modules](../quantitative/replay.py) and the [original 15 catalogue modules](https://github.com/tharunekam/math-work/pull/754), use the pinned Mathlib Lake environment with Lean 4.33.1. Run `python3 replay.py --replay RESIDUAL CATALOGUE MATHLIB OUTPUT` from this directory with paths to both prior build outputs, the pinned Mathlib checkout and an empty output directory. The script strict-compiles the six sources, repeats their named audits and invokes the independent stock kernel checker separately on each object.

The original fifteen-source archive and its request are stored at commit `9322cd0f539cef7675fccc5ddea5eb2146c7438e`, under `verification/erdos1052/prime41-tail/finite-classification-4763/` in `native-inputs.zip` and `request.json`.
