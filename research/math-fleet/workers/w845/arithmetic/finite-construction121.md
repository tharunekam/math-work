# Complete nine-row finite construction through degree 121

The nine sign rows in seed121-signs.json make the unshifted product flat through degree 121. After the registered X^9 shift, all coefficients through degree 130 are in {-1, 0, 1}. Independent arbitrary-precision multiplication found 29 positive ones, 66 zeros, and 27 negative ones among the unshifted coefficients. The infinite root remains open.

This construction uses the public @grigiq degree-112 projective guide through degree 99 and allows raw signs to change after degree 31. The search traversed 222 terminal projective states, considered 320128 raw lifts, retained 120200 distinct even-multiplier vectors, and found the actual four-even-row factorization after 685733 visits. Twenty-two terminal states reached the configured lift limit, so the traversal gives a constructive witness with explicit search limits.

Run from this directory.

```sh
node lift.js public-seed112.json 60 99 31 5000 4096
node exact-prefix.js seed121-verification.json
```

The lift core now enumerates both values of the final unconstrained even local sign whenever an odd-weight row ends at a positive even local index. Such a sign is invisible to the retained odd logarithmic derivatives. At horizon 121 this affects row three at local index 40 and row five at local index 24. The root identified this omitted choice, the researcher confirmed it, and the correction enabled the wider exact search. The stored degree-119 construction has odd terminal local indices in all five odd rows and is unchanged.

The fixed degree-119 signs cannot extend to degree 120. Their fixed coefficient contribution is 10, and seven new signs can reduce it only to 3. The degree-121 witness changes earlier signs. Its particular fixed prefix also fails the next degree-122 affine check, so further extension requires another choice of earlier signs.
