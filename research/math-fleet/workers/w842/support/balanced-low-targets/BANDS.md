# Erickson avoidance from 1,678 through 2,750

For every target in this interval and every larger total, a coloring of the countably infinite complete graph attains the total and avoids that target on every infinite induced clique. Together with the [preceding proof](README.md) this covers the consecutive range from 3 through 2,750.

The calculation extends the balanced-support argument in the preceding proof. It reads the earlier explicit roster and the credited triangular families before testing the missing targets. Across these nine intervals 375 targets require new constructions. The verifier reconstructs the arithmetic exceptions, selects candidate certificates and tests the actual finite witnesses. The two-class argument includes an exact check of the saturation or prime-field bound. Each remaining three-class graph is painted by the original literal graph verifier, which counts the colors on every class-prefix occupancy.

The [replay records](bands.json) give the inclusive range, earlier targets, new targets, remaining pairs after balanced supports, counts by construction and a digest of the complete ordered witness stream. Run the following from this directory to reproduce them.

```sh
node verify-band.mjs 1678 1792
node verify-band.mjs 1793 1913
node verify-band.mjs 1914 2005
node verify-band.mjs 2006 2135
node verify-band.mjs 2136 2266
node verify-band.mjs 2267 2397
node verify-band.mjs 2398 2476
node verify-band.mjs 2477 2610
node verify-band.mjs 2611 2750
```

Existing graph constructions and their attribution are preserved in the [twenty-five ratio proof](../../paired/large-target-sieve/affine-strip/TWENTY-FIVE.md). These results have exact computational verification. The native Lean check of the preceding 116 specific graphs is tracked separately.

The [additional graph witnesses](extra-graphs.json) give individual colorings at targets 2,766, 2,841, 2,917 and 2,994. For these 18 pairs the 512-vertex search in each of the first two classes exhausted its templates. The larger explicit graphs in the table are checked by the same edge-color and prefix-count enumeration. Their 3,792,964 finite edges and 771,988 class-prefix occupancies verify the listed pairs directly.
