# The exact arithmetic-progression period with the mask hypotheses removed

Take the 2,677 positive Type-I families in `../../finite-1e19/families-1e19.json` and write `p = 278460 k + 1`. Each family covers a single residue of `k` modulo a reduced period `q`. We seek a positive integer `M` and a residue `a` such that the entire progression `k = a + M t` avoids all the families. These statements concern family coverage on integers. Primality of individual progression values is a different question.

The smallest feasible period has **885 digits**. If the progression must start at zero the minimum has **891 digits**. Requiring every progression value to pass all 25 registered masks gives the **894-digit** minimum proved by the companion Lean source. The exact ratios are 684847 = 61 × 103 × 109 for the origin restriction and 4343 = 43 × 101 for the mask restriction. All three exact integers, a concrete starting residue, and every mode minimum are available in the JSON files.

## Why the finite optimization suffices

A progression misses `r mod q` exactly when `gcd(M,q)` does not divide `a-r`. Thus replacing `M` by its gcd with the lcm of the 2,677 periods preserves all incidences. Any family whose period is a pure prime power forces the underlying prime into `M`. This gives 296 distinct mandatory primes.

Suppose one such prime has a residue which is absent from every remaining family that involves it. We may set the `p`-coordinate to that residue, discharge all those families, and keep only one factor of `p`. All other constraints are independent of this coordinate by the Chinese remainder theorem. Repeating this leaves 162 families and two mandatory small primes, 2 and 5. Each remaining optional prime larger than 5 occurs to exponent one and has a residue which simultaneously discharges all its incident families.

The small-prime component is `S = 2^i 3^j 5^h`, with `1 ≤ i ≤ 6`, `0 ≤ j ≤ 2`, and `1 ≤ h ≤ 4`. The verifiers derive or check these bounds against the actual residual powers. They inspect all 1,277,640 start residues across the 72 choices for `S`. For fixed `S,a`, a surviving constraint is impossible, forces one optional prime, or requires one of two specified primes. There are four distinct two-prime clauses on four endpoints. Since optional primes have simultaneous safe residues, covering these clauses is both necessary and sufficient. The minimum extra product, beyond the 296 mandatory primes, is 909428328952337767228959865. There is one optimal small-residue and modulus pattern, with `S=50` and `a=0 mod 50`. This count concerns the pattern, and multiple full CRT start residues may work.

For the origin restriction, let `v_p(r)<v_p(q)`. A factor `p^(1+v_p(r))` in `M` is sufficient to miss the class at that coordinate. When only one prime can do so, its power is necessary. The product of all these forced prime powers passes the complete 2,677-family gcd test, proving optimality. The masked assertion follows from the independent arithmetic and Lean sources in this directory.

## Replay

Run from the directory containing this file.

```sh
node verify-unmasked.mjs ../../finite-1e19/families-1e19.json unmasked-minimum.json minimum.json
node verify-unmasked-independent.mjs ../../finite-1e19/families-1e19.json unmasked-minimum.json
```

The first verifier uses a recursive weighted vertex cover for the residual disjunctions. The second reconstructs every reduced congruence from the source triples, removes mandatory primes in reverse order, generates admissibility by strided marking, and exhausts all 16 subsets of the four binary-clause endpoints. It compares all 72 individual mode minima and checks the stated progression against every original congruence.
