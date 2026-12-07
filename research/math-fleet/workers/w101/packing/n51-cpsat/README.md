# Two-square CP-SAT search

This instance assigns exactly one copy of each integer oblong `k × (k + 1)`, for `1 ≤ k ≤ 51`, to squares of sides 126 and 176. The total area on each side of the packing equation is 46,852.

Run either profile under OR-Tools 9.14.6206.

```sh
python3 search.py --seed 51 --seconds 780 --output boundary.json
python3 search.py --seed 126176 --seconds 780 --stripes --output striped.json
```

Each alternative fixes the board and orientation. Both coordinate intervals share the alternative’s presence literal. The model enforces containment, exact area on each board, two-dimensional non-overlap, cumulative projection bounds and equality of total contact length with each board edge.

The square symmetries act independently. A rotation or reflection can put the largest-indexed corner tile at the origin, and reflection across the diagonal through the origin can then place its short side horizontally. The striped profile also balances alternating unit columns and alternating unit rows on each board.

Both jobs first rediscover the 16×16 tiling by oblongs 2, 3, 4, 5, 6, 7 and 9 from the original [MathOverflow question](https://mathoverflow.net/questions/314229). They also check two equal-area impossibilities. Oblongs 2 and 5 cannot tile a 6×6 square, and oblongs 1, 2 and 3 cannot tile squares of sides 2 and 4. A separate integer bit-grid checker verifies the entire multiset, dimensions, bounds, non-overlap and coverage for every witness.

A run ending in `UNKNOWN` leaves this tuple open. A validated witness has 51 placements and 46,852 occupied cells. An `INFEASIBLE` result concerns these two side lengths only.
