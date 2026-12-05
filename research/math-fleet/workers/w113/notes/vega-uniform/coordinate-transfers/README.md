# Elementary transfers on the registered Vega graph

Let `u` assign mass 1/13 to each vertex. For every ordered pair of distinct vertices `i,j`, the elementary transfer moves a fraction `t ∈ [0,1]` of the mass on `j` to `i`. At `t=1` its L1 distance from `u` is 2/13.

Each of the 156 segments has one fixed selector from the eight rows in `SingleTransferKernel.lean`. Each row fills six coordinates and assigns the residual half mass to its pivot. Both endpoint selectors are feasible. At every pair, all four ordered pairings of the endpoint selectors have integer energy at most 24 in scale 26. The same original adjacency appears in `FourBallSelectors.exact_edges`.

Interpolate the two endpoint selectors linearly. Feasibility and mass follow by affine interpolation. The ordered energy is a quadratic with the endpoint pairings as Bernstein controls. Its upper bound 24/676 gives unordered energy at most 3/169 throughout every segment. The uniform point belongs to every segment. The arithmetic checks also cover 13 constant segments, where source and destination coincide.

For any other nonnegative mass-one vertex weighting, transporting that witness loses at most one quarter of the L1 distance in unordered energy. The closed tube of radius 38/4225 around each segment therefore admits an unordered half of energy at most 1/50. The real statement is defined on the original registered vertex type in `SingleTransferReal.lean`. This extends the whole uniform ball along particular directions even at the boundary of the simplex.

The integer replay reads the actual schedule and the exact directed original edge list. From this directory, run `node replay.mjs`; the output matches `exact-arithmetic.json`. The native workflow checks the declaration `VegaSingleTransfer.original_elementary_half` and the original-graph consequence `VegaSingleTransfer.original_elementary_tube`. An accepted run is identified by its original `accepted.json` and Lean output.
