## Checkpoint 13: 119 exact eight-cube seeds, full elliptic bases, and an all-places test

The original nine-distinct-positive-cubes problem remains **unsolved**.
No faithful root solution or disproof, root checker pass, upstream PR or
landing is asserted. This is a research checkpoint, not a submission.

- CubeRowContent.lean shows that a common divisor of the three pair sums
  in an original row divides twice the cube of the row gcd. In primitive
  coordinates it must divide 2. CubeEightNear.lean checks an explicit
  positive globally distinct six-line square with eight cubic entries
  and proves the forced ninth value 10040941 is not a cube. Both passed
  Lean 4.33.1 with only propext and Quot.sound. The existing three
  auxiliary modules and their receipts are retained.
- The small-height sum atlas covers 4,863,601 primitive pairs and 5,146
  nontrivial classes. From 28,953,886 original-row orientations it found
  119 primitive unordered eight-root sets (327 presentations), each
  with one positive distinct noncube. All 119 exact line totals were
  independently verified. Boyer's historical near-square is recovered. No
  novelty claim for the examples. Replacing whole columns in both axes
  on the 119 representatives covered 18,922,666 bounded combinations.
- Of the 238 generated three-point subgroups, 124 have rank three and
  114 rank two, certified by reduction minors and exact relations. A
  second atlas covers both signs of 17,099,411 primitive pairs and
  improves the available rank on 74 axes. Their enlarged tests covered
  8,331,946 choices. Nine separate full Mordell-Weil bases are certified
  through saturation (seven rank four, two rank five). Their 58 axes
  were tested on 100,663,398 bounded vectors. None gives a full witness.
- From seventeen original-row pair-sum classes, exact local conditions
  rule out 834 of 969 unordered triples at all rational heights. Only one
  survives at total rank above 24: ranks 7,9,10. Its original-row
  surface has points over R and **every** Q_p: 97 exact local certificates
  and a uniform smooth genus-ten bound cover all primes. This does not
  imply a rational row. The independently audited 7/9/10 bases give three joins leaving each possible third group unrestricted; 71,727,973,140 bounded presentations were excluded.
- Retained producer packets include the all-genus-four rank restriction,
  the quartic/pure-sextic generic same-class product exclusion, exact
  dependent-gap height cutoffs, cyclic index congruences, direct
  transverse joins and isogeny searches. Their scope and audit status
  are described per packet. The finite searches and generic restrictions
  leave other heights, classes or exceptional parameters open.

A separate two-column search in the original coordinates covered 13,116,656 eligible choices on 476 marked rows in the new atlas and returned no full witness.


Manifest SHA-256: `5e01cf20526fef7df276619d7318d2c25417c89030bc4e3af6559920f5dbbcff`.
