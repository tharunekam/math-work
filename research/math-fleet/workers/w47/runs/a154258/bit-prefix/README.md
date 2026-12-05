# Bit-parallel finite-prefix proof

The target keeps the original odd-prime, Fibonacci-index and parity conditions. A Python generator encodes 6,541 odd primes up to 65,535 as bits. It chooses 61 admissible shifts whose translates cover every input from 5 through 65,535 and explicitly checks all 254 trial divisors from 2 through 255. The mask for each divisor consists of equally spaced one bits. The only jointly marked bit allowed is the divisor itself. A composite input has a prime factor less than 256, giving a contradiction if its bit is marked.

ShiftBits.lean proved the shift witness, full interval coverage and singleton factor intersection in pinned Lean 4.33.1 with only standard axioms. Its complete log is shift-kernel.log. BitSieve.lean transfers those predicates to the exact mathematical statement using a periodic mask from PeriodicMask.lean. Prefix65535.lean and its mathematical bridge await their own complete kernel check. The prior certified finite theorem through 10,180 remains the published kernel bound while these inputs are tested.

Reproduce the data with `python3 generate.py 65535 Prefix65535.lean`. An independently derived geometric sum checks every periodic division mask, and the final union is checked against the whole interval. No compilation to native code is trusted in the eventual Lean proof.
