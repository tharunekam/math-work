# The complete original-field degree-28 exclusion certificate

The earlier W104 numerical census found three four-uniform dyadic classes in dimension 28. This packet supplies a new list of original-field witnesses suitable for the canonical degree-28 Lean computation. Each of the 20,384 retained negative reciprocal classes has six explicit distinct inputs in the same polynomial-basis representation. The original canonical Lean reimport is pending.

The degree-14 half-field census has 743 rejected necklaces and 13 survivors. The verifier checks the field generator, all six-input exclusions, the exact maxima on the survivors, and the complete partition of all unit residues. The normalized ambient exponent therefore lies in one of 213,005 slots. Of 163,072 unit slots, 81,536 pass the GF(16) condition. An exponent whose residue modulo 15 is 1, 2, 4 or 8 is a Frobenius power on GF(16), so it takes the same derivative value on all 16 ground inputs. The remaining slots collapse to 40,768 dyadic classes and 20,386 classes under both Frobenius and inversion. Two reciprocal classes give the three canonical dyadics 16,513, 44,915,381 and 134,217,727. These are the Bracken–Leander exponent 2^14+2^7+1, its inverse, and the field inverse. All other retained classes are explicitly excluded in the CSV files.

The projected-output calculation uses the general quadratic-extension formula in the degree-26 companion packet at commit 27350023b74dcc7ad5176f51ac50f2639e4bef86. The small field has modulus X^14+X^5+1 and logarithm generator 7. Its basis root embeds as word 93,165,781 in the full primitive field X^28+X^3+1. Here a cube root of unity already lies in the small field, so the generator solves ω²+ω=η with η=512 of absolute trace one in the small-field representation. One corresponding full-field word is ω=78,925,364. The implementation checks ω^16384=ω+1. It obtains 20,376 sextuples with outputs in the half-field and eight with nonground outputs. No assumption that η=1 is used in degree 28.

From this directory, regenerate the independent exponent set, run the direct verifier, and reproduce the projected search as follows.

~~~sh
python3 -I candidates.py keys
cc -std=c11 -O2 -Wall -Wextra -Werror verify.c -o verify-degree28
./verify-degree28 keys/negative-keys.txt words
node generate.js keys/negative-keys.txt recomputed
~~~

The direct C replay checks the full primitive 268,435,455-step cycle and uses only original-field polynomial multiplication and exponentiation. It checks all 122,304 individual input words. The SHA-256 of the fully interleaved CSV with one shared header is 75c556a4f1c0f6cb34d0f3b9d896a4ded2b5c297da31a3bca3f054f6a1dc607c. The ordered exponent list has SHA-256 acbb6e8dbd0f20c206e78c4e7c658717d474c0fc0df9a41de7d426ace0da5830.
