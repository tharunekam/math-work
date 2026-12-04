# Unconditional q2552 low-corner catalogue

The northwest 17-by-17 low core includes row and column 16 of the board. Those axes are occupied, and exactly two of the 16-by-16 corner cells are holes. A 14-by-14 open-square weighted transfer shows that both holes must lie in this smaller square, and that their row-major indices at stride 16 are exactly one of (0,2), (0,32), (3,50), (35,48).

The independent corner certificate contains 6,397 four-way nodes and 45 roots, three exact hole costs after each of 0 through 14 columns. Every footprint retains two rows and two columns of spill. The reader checks all 84 physical weighted-image inclusions and the initial zero state; neither zero nor one hole is possible. It enumerates every physical predecessor of the 5,444 accepting terminal boundaries in the two-hole layer, recovering the four hole pairs without a corner-mask assumption. A completed 17-by-17 corner restricts to the smaller chart by retaining tiles whose northwest anchor is in the 14-by-14 square. Discarded tiles occupy no measured cells.

For each derived pair the second reader scans all 17 columns. It chooses one of the four physical orientations or the empty choice at each anchor row. A horizontal arm at absolute row r+a or a vertical arm at absolute column c+b meets the northwest core exactly when r+a≤16 or c+b≤16. A tile meets the southeast low core exactly when r+2≥16, c+2≥16, and at least one of r+a≥16 or c+b≥16 holds. In that case its tile ID is recorded. The final two anchor rows make empty choices and preserve the full 19-bit states. This separate derivation uses no large pre-enumerated group table.

The physical paths per derived pair are 7,626, 8,010, 7,738 and 7,922. Their union contains 27,194 triples (east word, south word, 36-bit set of shared tile IDs) with 100 distinct shared sets. The sorted decimal lines have SHA-256 56f79a7f3609358a70ce2a249e58ba15f19e1d2010d9e6c93f58ef33c2fc8e54, matching the earlier corner-mask-dependent low-core computation. The QCL1 packet groups by shared tile IDs and encodes east and south two-bit digits from the central region outward. It uses 8,619 compressed bytes. The independent 14-square chart uses 9,648, for 18,267 total.

    python verify_low.py output/corner-14.pln.zlib output/corner-signatures.qcl.zlib output/checked-low.json

This native witness covers the low-core prerequisite and its labelled interfaces. The high-corner incompatibility, geometry joining opposite low cores and the final Lean declaration are separate results.

## An alternative using only negative transfer checks

For a fixed two-hole set to equal one of the four pairs, it is enough to meet every one of eight small transversals. Build each transversal by choosing either the singleton containing 0 or the pair containing 2 and 32, one of 3 and 50, and one of 35 and 48. If the actual holes contain none of the four pairs, at least one endpoint of each pair is occupied. Choose 0 if occupied; otherwise both 2 and 32 are occupied. Also choose an occupied endpoint from (3,50) and one from (35,48). The resulting transversal is completely occupied.

The eight weighted charts each assume that the selected three or four cells are occupied and allow at most two other holes anywhere in the open 14-by-14 square. All terminal frontiers are empty. Their shared packet is 8,286 compressed bytes, with 290 distinct one-column inclusions and 26,442 recursive physical checks. With the signature packet this alternative uses 16,905 bytes. It avoids reconstructing any positive hole history to establish the pair restriction.

    python forced_verify.py output/forced-corner.pln.zlib output/forced-corner-verified.json

