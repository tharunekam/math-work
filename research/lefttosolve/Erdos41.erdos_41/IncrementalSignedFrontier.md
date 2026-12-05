# Incremental signed-sum frontier for the prescribed fourteen-term row

The seed is `[0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566]`. Each rank has a cubic coefficient (P/Q). The strict calculation bounds the entry at rank (i) by `floor((P*i^3-1)/Q)`. The inclusive calculation bounds it by `floor(P*i^3/Q)`.

## Stored coefficients

Fix the maximum deadline (C) for one search. In a table entry with positive degree (p) and negative degree (q), bit (s) records a sum of (p) entries of the row and (q) values of the form (C-a), with repetitions allowed. Bit (x+qC) therefore records a signed difference equal to (x). The table uses the twelve pairs (0≤p≤3), (0≤q≤2).

Inserting (a) adjoins the positive weight (a) and the reflected weight (C-a). In increasing degree order, each table entry keeps its previous bits and adds a left shift of each available predecessor. Thus the number of shifts per child is independent of the row length. The core Lean theorem `FrontierCoefficients.insertPair_iff` proves the exact multiplicity rule for adjoining a pair of weights. Its pinned kernel check reported only `propext` and `Quot.sound`.

The one-copy collision (x+a+b=c+d+e) reads the degree ((3,2)) coefficient at (x+2C). The two-copy collision (2x+a=c+d+e) reads the degree ((3,1)) coefficient at (2x+C). The separately checked theorem `FrontierInsertionIff.insert_iff` proves that these two tests suffice for a candidate above the entire nonempty B₃ row.

## Independent enumeration

Two implementations independently reproduced every level and every terminal row for all ten searches below. One implementation maintained all twelve signed coefficients. The previous implementation maintained the three ordinary sumsets and computed right-shift unions at each visited row. Counts include the initial fourteen-term row.

| Final rank | Coefficient | Strict states | Inclusive states | Inclusive extensions |
| --- | --- | ---: | ---: | ---: |
| 20 | 7330/6859 | 1,419 | 1,421 | 1 |
| 21 | 10704/9261 | 20,599 | 20,600 | 1 |
| 22 | 12861/10648 | 119,967 | 119,968 | 1 |
| 23 | 15325/12167 | 738,963 | 738,964 | 1 |
| 24 | 18107/13824 | 4,689,352 | 4,689,353 | 1 |

Each strict search has zero terminal rows. The independently reproduced complete profiles and equality tails are in `receipts/incremental-signed-frontiers.json`. The strict rank-24 frontier alone contains 4,689,352 visited rows. These computational results concern the prescribed seed and the displayed finite ranks. The full Erdős 41 assertion still requires obstruction at some finite rank for every cubic coefficient.

From the problem directory, run `node incremental_signed_frontier.mjs` for all ten searches or supply a single final rank.
