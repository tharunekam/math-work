# All 122,088 matching pairs in the enlarged box

Fix $1\le a\le12$, $1\le t\le16$, positive coprime $P,Q\le5$ defining the normalized marked family, and two distinct nonanchor inputs $u,v\le80$ for which $(1+au)(1+av)$ is a square. With $a,b,c$ distinct positive integers, every coefficient triple giving square ordinates at $t,u,v$ occurs in the nine-row ledger. This covers all positive $b,c$ without an imposed upper bound. Eleven parameter incidences give the nine distinct triples; their largest coefficient is 17,955.

The 3,648 normalization tuples generated 122,078 disjoint-root quartics, of which 90,998 were impossible by integrality. The remaining 31,080 quartics were solved by the square-gap cutoff and generalized Pell projection. The largest derived cutoff was $17195828005837428291722118640435200000002$. An additional ten pairs shared a branch root. Four were impossible by integrality; the six nonzero-discriminant cases yielded no model after signed divisor enumeration. Tests through $b\le1000$ agreed for the overlapping cases. The general proofs are in `Effective.md` and `../shared-root/FixedHeightPair.md`.

All nine triples were then independently projected through $x\le10^{120}$. Five had exactly three marks and four had exactly four. The nine-row ledger contains each actual ordinate. The classifications here concern the stated normalization and input range; the unrestricted six-mark conjecture remains open.

Run `python effective_quad.py 12 16 5 5 80 0 effective-optimized-seeds.jsonl`, `python ../shared-root/overlap_norm.py 12 16 5 5 80 1000 overlap-seeds.jsonl`, then `python ../rational-marks/project_regular.py effective-optimized-seeds.jsonl effective-optimized-projected.jsonl 120 150000` with the dependency paths described in `Effective.md` and `../split-normalization/SplitSearch.md`.

From this directory an explicit setting for the three commands is `export PYTHONPATH=.:../square-anchor-projection:../fixed-height`.
