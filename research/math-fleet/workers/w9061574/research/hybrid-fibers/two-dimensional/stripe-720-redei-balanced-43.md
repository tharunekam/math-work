# A nonconcurrent 43-coordinate cover using at most three primes in each direction

The displayed 66 new primes give proper divisors of 1+m·2^k·3^l throughout the infinite cell k=9+68468400u, l=1+68468400v in a compatible CRT refinement of the stage-16 multiplier. Each new prime has joint order 43h with h dividing 68,468,400. The high-coordinate cover uses at most three parallel lines in any direction. Among the 1,849 points of F₄₃², 1,354 are covered once, 61 twice, 431 three times and three are covered 23 times. Thus **every center misses at least 43 active high lines**. The certificate avoids concurrently centered geometries and the need for a large parallel class.

The original finite-field arrangement is the dual graph-and-directions cover from `stripe-720-redei-41.md`, this time over F₄₃. The graph f(a)=aχ(a) determines 23 slopes. Begin with its 43 graph lines and 23 ordinate lines. Its projective completion also covers the points at infinity: the graph lines realize every finite normal direction and the ordinate lines realize the infinite normal direction.

Represent a projective line by its coefficient column (A,B,C) for AX+BY+CZ=0. Multiply the coefficient columns by the invertible matrix

```text
1  16  42
13 16  30
0   0   1
```

over F₄₃. The dual change of coordinates preserves the projective cover. None of the transformed rows equals the line at infinity. Its restriction to the actual high affine plane therefore remains a complete cover. The new line at infinity avoids the three high-concurrency points of the original projective arrangement. The enumerated transformed normals now use between one and three suppliers each, fitting the prime pool at period 68,468,400. The finite checker independently enumerates every actual high point to verify coverage and the multiplicities above.

For each transformed line the JSON identifies a distinct fresh prime, its low order h, normalized high slope and intercept, and its prescribed multiplier and root residues. Fix the low component at 2^9·3 and the high component at the required nonzero or zero intercept. The new power degree divides the previous centered degree by 43, so existing multiplier residues all retain compatible roots. The new CRT modulus and residues have 346 digits in the modulus. Arbitrarily large CRT representatives make the selected divisors proper.

```bash
python stripe_720_power_centers_export.py /tmp/w74-7735.json
node stripe_720_redei_41.mjs /tmp/w74-7735.json --balanced
```

The full infinite nonprimality claim for the new linear multiplier progression is encoded separately in `RedeiBalanced43Data.lean` and `RedeiBalanced43.lean`. The previous 166,289 rows are disjoint from the new prime pool, as the numeric checker verifies. The compatibility argument combines these CRT progressions.
