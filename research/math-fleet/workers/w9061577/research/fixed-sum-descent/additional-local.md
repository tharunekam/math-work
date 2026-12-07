# Additional exclusions for fixed sums

For each row, set j=(x+y)/2 and X=-6jz. PARI supplied these square quartic covers in the native worker receipt `verification/fixed-sum-selmer-composition/`, commit ae7a31c225. On a primitive binary representative [s:t], the cover has F(s,t) a square and abscissa X=G(s,t)/(BF(s,t)). Thus G+6jzBF=0. Primitive representatives include t even, odd, and zero. The scripts use integer arithmetic.

## Local condition

Run `node additional-local.mjs`. It verifies the Kummer square and norm identities in each quartic, divides the abscissa identity by an explicit power of two, and tests all 48 primitive pairs modulo 8 and four odd values of z. For j=-27 it additionally requires F mod 8 to be a square. No combination gives the necessary zero in any row. For j=-64 and -27 each covers the unique nonzero Selmer class. In each case the neutral class is ruled out by the fixed-sum 3-adic nonhalving theorem in Universal.lean. These two entire fixed sums are excluded. For j=-54 the first of its three nonzero Selmer classes is excluded by this calculation.

## The composed class for j=-54

Run `node reduce-composed.mjs`. The input is the third binary quartic from the -54 native composition receipt. The script records the translations, reciprocals and p-adic rescalings. Together they are an invertible rational projective change M with a nonzero rational square scale S². Exact quartic identities are checked at five distinct values, sufficient in degree at most four, for both F and the elliptic abscissa numerator G/B. Thus rational points in this class admit the smaller displayed cover with its exact abscissa map. The native integral-denominator and square-target computation on that model reports zero admissible right-hand sides. See the separate native receipt for the elimination of this second class. The remaining -54 class has the quartic -20s^4+8s^3t+24s²t²+1292st³-127t^4 with one remaining possible square value, 1.

This note addressed the 14 original cases where the component method could not test a full group. The initial component run also retained eleven signed j with nonzero matches, listed separately in census-64.json. Later receipts settle the 14 original unavailable cases, including -54, 19 and 43. The count at that checkpoint is 117 of 128 nonzero signed values, with eleven remaining.
