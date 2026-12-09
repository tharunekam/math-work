# An odd modulus with pointwise uniqueness in both input parities

Take a = 2519391598452 and M = 23329213966905. Every odd prime that represents an input n ≡ a (mod M) as n = p + F_s + F_t² under the Sun admissibility conditions has a unique ordered pair (s,t). Since M is odd, the same progression contains infinitely many inputs of each parity.

The exact collision classification in ../EXACT.md puts each duplicate shift in one of six isolated values or the families A_t = F_t² + F_(2t−1), or B_t = F_t² + F_(2t−3) at t ≡ 1 (mod 3), starting at t = 6. For every one of the 646 entries in the displayed finite certificate, a minus the shift modulo M is a nonunit, and its least residue is different from each prime factor of M. Therefore an odd prime in such a residual class would divide M and be equal to one of its prime factors, an impossibility. The complete arithmetic is in mixed-parity-classes.json. All index-family residues repeat after 480 because the Fibonacci state there is (0,c), c² ≡ 1 modulo M. This calculation is also repeated on the succeeding full period. The result is a uniqueness statement conditional on a prime appearing. The all-input existence conjecture remains open.

Reproduce with `node verify-mixed-parity.cjs`. This is an explicit upper bound on the smallest odd modulus. Minimality for odd moduli has not been proved.
