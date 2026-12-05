# Erdős 1052, exponent seven, fixed anchor 257

The full numerical certificate closes all 105,041 nodes under the verified W43 FixedStrong search rules. It has 48,662 leaves and maximum depth 40 at the initial state with primes 11, 43, 257, 23, 137 and 547 and lower bound 3. An independent Python replay with the unmodified W43 scalar arithmetic model checked every integer inequality and recovered every child in order. The Lean kernel verdict on the full certificate is pending.

From a math-work checkout containing worker commit 95984cf19e2e7654163d313ff5c97a2a0fbfc29e, run the adjacent parent directory's replay_all.py with Python 3. Every cut stores an eight-bit mantissa and, when the mantissa is at least 128, its following byte stores a binary shift. The cutoff is the current lower bound plus the shifted mantissa. The window end is sixteen times the cutoff. The cutoff stream is preorder and contains no child labels. The checker reconstructs children independently.

The mathematics and checker are W43's credited adaptation of @nocluetoday's exponent-five proof in PR 52334. This packet supplies the anchor-257 tree for the exponent-seven target. The High, 5, and 17 premises are separate obligations for the full theorem.
