# Six doubled digits per tile

At the first new distance grade above old diameter pairs in the stable F₂₅ case, every residue tile contains at most six doubled digits, hence at most 31 original sites. The scope and normalizations are those of TWELVE-HUES.md. That result bounds every norm bank by three abundant true squared lengths. Extend a shorter bank to three ordered slots and normalize the old unit directions just as in the eight-digit calculation. At a pin in a bank of three slots the two monotone spokes to each neighboring doubled digit force degree at most two (EIGHT-DOUBLES.md). The new checker mode uses this degree bound at all four norms.

The enumerator fixes one digit at zero. It takes support representatives under translations, norm-one rotations and conjugation, then enumerates unsigned old unit directions on every representative. For each norm it checks the necessary first differences, the shared physical four-label rectangles, ordering at each diameter, and the integer mixed-difference consistency test of TWELVE-HUES.md. A physical configuration with seven or more doubles restricts to a seven-digit input for this calculation.

| Doubled digits | Supports through zero | Support orbits | After first differences | After shared rectangle tests |
|---|---:|---:|---:|---:|
| 5 | 5,466 | 112 | 177 | 22 |
| 6 | 6,504 | 112 | 38 | 4 |
| 7 | 1,680 | 32 | 8 | 0 |

The four six-digit survivors are necessary-condition candidates. Their complete digit and axis lists are in six-double-screen.json. Reproduce the table with `node eight-double-second-differences.mjs all-three`. The original two designated-bank cases remain available through the zero-argument command. Both outputs were replayed byte-for-byte against their archived JSON text after trimming the trailing newline. This is an exact finite computation accompanying the mathematical derivation. Native Lean verification of this result is outstanding.
