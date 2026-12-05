# Exact finite construction through degree 119

All nine signed factors in the original question have constant coefficient one. Their unshifted product has every coefficient in {-1, 0, 1} through degree 119. Multiplying by the registered X^9 gives the required flat coefficients through degree 128. The infinite theorem remains open.

The construction starts from the projective signatures through degree 99 of @grigiq's public degree-112 seed. It enumerates compatible odd-row and output lifts, then solves simultaneously for the four original even factors. The new signs are in seed119-signs.json.

The root agent ran the standalone search and obtained the identical nine rows. It traversed 303 terminal projective states, considered 384 filtered lifts, retained 288 distinct even-multiplier vectors, and found the four-row lift after 528943 visits. A second check independently multiplied all nine factors using arbitrary-precision integers. The 120 coefficients comprise 28 positive ones, 66 zeros, and 26 negative ones.

Run from this directory.

```sh
node lift.js public-seed112.json
node exact-prefix.js seed119-verification.json
```

The first command reproduces the signed construction. The second independently replays the numeric signs stored in the verification receipt. The original public seed, attribution, and raw excerpt remain alongside these files.

The projective search groups all compatible raw histories by their odd logarithmic derivatives. The mathematical justification and modulus bound are in projected-search.md. The standalone projective search treats the even multiplier as arbitrary. The lifting driver checks all four required even factors and then independently multiplies the entire nine-row product.

The archived search driver imposes explicit leaf and lift limits for constructive exploration. Its successful witness is independently checked. Finite failure within those limits supplies no global nonexistence proof. At horizons where an odd-weight row ends at a positive even local index, the archived lift core selects one terminal even sign. Degree 119 has odd local indices in all five odd rows, and its reproducer includes the complete raw local histories used for this construction. Subsequent construction work is expanding both choices at such terminal even indices.

The auxiliary parity Lean file formalizes the sign-independent coefficient parity directly against the registered definitions. Its first build is queued by this checkpoint. The full Main.lean draft still contains one unresolved root proof.
