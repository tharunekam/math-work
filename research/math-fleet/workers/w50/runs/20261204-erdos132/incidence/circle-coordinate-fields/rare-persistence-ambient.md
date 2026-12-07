# New rare labels in field towers and loss after arbitrary insertions

Let B consist of h≥2 sites. Retain s further sites one at a time outside the quadratic extensions of the currently known field, which includes every preceding site and its conjugate. Write U for the resulting retained set. Add any further t sites to form A; n=h+s+t. Write G=D(U)−D(B) for the number of positive lengths new to B.

At every retained insertion each fixed radius has at most two spokes (ArbitraryFieldRows.row_two). There is at most one spoke in total whose squared value is in the old field (ArbitraryFieldRows.old_one). In particular every old realized length gains at most one occurrence, so every old rare length remains rare as the threshold increases by one. Every new label starts with at most two unordered pairs and is therefore rare. Hence

    R(U) ≥ R(B) + G.

Let P be the number of those G new labels that are frequent in the final A. In U they had altogether at most 2P+s unordered pairs: at most two for each label at its first appearance, and at most one old-valued spoke per retained insertion after a label's first appearance, summed across all such labels. This bound includes new lengths whose first squared value may already lie in the field but had never appeared as a pair. Appending t arbitrary sites introduces exactly t n−t(t+1)/2 pairs. Each selected frequent label requires n+1 pairs. Consequently

    (n−1)P ≤ s+t n−t(t+1)/2.

As (t+1)(n−1)−[s+t n−t(t+1)/2]=h−1+t(t+1)/2>0, one has P≤t. Thus

    R(A) ≥ G−t ≥ s h+binom(s,2)−b m(B)−t.

Here b counts retained nonfree rows and m(B) is the fixed base's maximum number of unordered pairs exchanged by a reflection. The last inequality is the sharp weighted result in exact-relative-minimum.md. The exact preceding bound can replace the simpler deduction P≤t when t is large. This argument controls the actual canonical rare count without a subtraction n/2. It preserves the base rare count as well when all ambient sites are retained. With unretained sites we only claim this count for labels genuinely new to B.

A second elementary estimate gives nP≤t n−t(t+1)/2+b m(B): the s h+binom(s,2) nonbase edges in U must devote at least one each to all G new labels, leaving at most b m(B) additional pairs. This improves the loss to at most t−1 whenever t>0 and all rows are free.

The canonical single-insertion and retained-tower source, the terminal arithmetic, and the conventional full ambient charge are tracked separately. The algebraic rank statement alone does not certify that every unretained site adds zero multiplicity.

## Consequence for the shape of a large base

Take one possible nonquadratic outsider, so t=n−h−1. Necessarily

    (n−1)(h−m(B)−R(A)) ≤ 1+tn−t(t+1)/2.

If a sequence has R(A)=o(n), h/n→δ>0, and m(B)/h→ρ, this forces δ²+2(1−ρ)δ≤1 whenever nonquadratic outsiders persist. The limiting threshold ranges from (√5−1)/2 in the completely paired case to √2−1 for bases with a sublinear number of pairs on every bisector. Compare W50’s earlier dyadic-bichromatic-diameters.md for the 1/φ subfield-density threshold.

Above the threshold every normalized actual coordinate is quadratic over the field of the base site coordinates and their conjugates. The initial normalization uses a pair of base anchors. Their distance scale is already in the base squared-distance field, over which all base coordinates and conjugates solve the two-anchor quadratics of intrinsic-relative-rank.md. Thus the entire normalized configuration, and in particular its real squared-distance field, lies in at most two successive composita of quadratic extensions. The first layer is over the actual base squared-distance field, the second over the conjugation-stable coordinate field of the base. Without a positive-density limit use the exact finite inequality above.

When selecting only fields (rather than counting all new labels), all but at most s new labels are outside the baseline field. By SubfieldCuts.external_circle_le_two, each arbitrary added site has at most two spokes into B at each such label. Counting only popular labels P from this external subfamily gives the independent bound (n−1−2t)P≤s+ts+binom(t,2) when n>2t+1.
