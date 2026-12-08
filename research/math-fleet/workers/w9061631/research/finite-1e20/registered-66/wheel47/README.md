# Five-prime wheel for the registered finite leaf

The Chinese remainder wheel uses 23, 43, 29, 19 and 47. From the same 270 three-prime prefixes it yields 22,950 final rows, down from 31,050 when the last modulus was 59. The row width grows from 11,170 to 14,022 bits. Both fit a 14-level binary search. Processing the ordinary and conductor masks calls 551234 nonempty-row intersections, a 20.71% reduction over the original layout.

The independent verifier parses the literal Lean definitions of the periods and masks, validates all 1065070 periodic basis bits individually, re-enumerates each final congruence class and checks the stronger first-denominator divisibilities for all 66 literal routes. Both layouts reach exactly one unit sentinel, 125 positive inputs covered by an existing group and 66 positive literal witnesses.

To reproduce, provide the same four checked inputs as the parent generator, plus its `emit-66.mjs` in the input directory. Run `node emit-wheel47.mjs inputs generated.lean`, then `node verify-wheel-layout.mjs generated.lean inputs/fixture.json`. The submission file is 170,212 bytes. The original 66-point stock run uses the earlier 59 layout; this research alternative has no stock verdict yet.
