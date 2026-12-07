# Coupled integer profiles on six strips of height 134

For each complementary inventory choose the previously recorded global rotations. Every bank contains 134 integer rows and 134 integer columns. Each line spans 134, each label appears with exactly the prescribed multiplicity on both axes, and each entry in the Cartesian product of a tile's row and column sets is counted. A complete tiling would require exactly one common label at every cell.

The first 100, 94, 83, 91, 94 and 93 columns respectively have exactly one common label at **every** row of the board. To obtain these strips, choose four disjoint complete perpendicular patterns. The horizontal section assignment uses exactly one member of each, and saturates the exact global row multiplicities and per-row widths. Repeating those perpendicular patterns gives jointly correct columns. Balance the remaining perpendicular slots against the residual demand. The certificate also gives both dimensions for all tiles outside the guaranteed strip. Its direct cell-by-cell replay records the remaining empty and multiply covered cells. Row and column memberships may be disconnected.

Run `node verify.mjs` for the independent replay. Run `node generate.mjs` to reconstruct all six original row and column banks.
