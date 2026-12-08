# Erickson avoidance from 1,678 through 3,530

For every target in this interval and every larger total, a coloring of the countably infinite complete graph attains the total and avoids that target on every infinite induced clique. Together with the [preceding proof](README.md) this covers the consecutive range from 3 through 3,530.

The calculation extends the balanced-support argument in the preceding proof. It reads the earlier explicit roster and the credited triangular families before testing the missing targets. Across these eighteen intervals 567 targets require new constructions. The verifier reconstructs the arithmetic exceptions, selects candidate certificates and tests the actual finite witnesses. The two-class argument includes an exact check of the saturation or prime-field bound. Each remaining three-class graph is painted by the original literal graph verifier, which counts the colors on every class-prefix occupancy.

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
node verify-band.mjs 2751 2820
node verify-band.mjs 2821 2880
node verify-band.mjs 2881 2950
node verify-band.mjs 2951 3020
node verify-band.mjs 3021 3064
node verify-band.mjs 3065 3070
node verify-band.mjs 3071 3072
node verify-band.mjs 3073 3387
node verify-band.mjs 3388 3530
```

Existing graph constructions and their attribution are preserved in the [twenty-five ratio proof](../../paired/large-target-sieve/affine-strip/TWENTY-FIVE.md). These results have exact computational verification. The native Lean check of the preceding 116 specific graphs is tracked separately.


The [larger graph table](extra-graphs.json) supplies 18 pairs at four targets outside the original class-size search. The verifier repaints each requested graph before running the bounded search. Together these 18 graphs have 3,792,964 finite edges and 771,988 class-prefix occupancies. The four new band records include these checks in their totals.

For the five intervals above 3,020, the [uniform triangular-interval theorem](TRIANGULAR-INTERVALS.md) and the previous explicit roster cover 450 targets. Sixty further targets require verification. The balanced sampler also tries one through five copies of each label, and a tail shift of one, in which all edges meeting the tail share the tail color. The support count and the expected-deletion argument remain valid for these sample sizes. When the shift is one it applies to every choice of anchors directly. The verifier reconstructs 43,293 remaining pairs across these five bands, checks 40,963 constant-role and 1,010 ordered witnesses, and repaints the [1,320 remaining graphs](continued-graphs.json). Their 61,850,806 class-prefix occupancies and 281,738,603 finite edges are checked both in the five replays and by an independent invocation over the entire graph table. All prior band receipts retain their original search parameters.
