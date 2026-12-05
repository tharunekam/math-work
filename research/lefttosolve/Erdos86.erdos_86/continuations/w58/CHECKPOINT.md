# W58 proof checkpoint for Erdős 86

The exact target is `type_of% @Erdos86.erdos_86`. The draft in `Root.lean` has one remaining proof placeholder. No official root checker verdict or upstream PR exists for this worker's submission.

## The canonical conditional proof

`research/math-fleet/workers/w58/bridges/EmptySquare.lean` proves the original eventual density statement with the additional hypothesis `emptyCount H = 0`, where a geometric coordinate square contributes eight rooted, ordered incidences. Its finite estimate also applies to arbitrary square-free subgraphs. Writing \(N=2^n\), \(d=2e(H)/N\), and \(E_0\) for the rooted, ordered empty-square count, the bound is
\[
4N(d-n/2)^2 \le nN+E_0 .
\]
Thus an unconditional proof would follow from exhibiting, in each sufficiently large dimension, an extremal graph with \(E_0=o(n^2 2^n)\). It would also follow from another bound forcing \(d/n\le 1/2+o(1)\). The square-count estimate uses the existing R2 reduction of @sanchan. The verified `reduce_to_many_empty_faces` has the exact target `type_of% @Erdos86.erdos_86`. It suffices to rule out a graph at density at least one half plus ε for which the rooted empty-square count is at least \(2\varepsilon^2 n^2 2^n\). This was the first remaining obligation isolated in the exact draft. The latest draft uses the cofinal equivalence below. See `receipts/47470208509.json` for the command and its zero exit status.

A second canonical bridge proves the one-half bound for graphs invariant under enough coordinate exchanges. The zero-exit full command logs, pins, source hashes and Lean axiom readback are in `receipts/47468534026.json`. The upstream main commit `d7c105dc7228f6f856b40d08f846b2e3b92690e4` still pins formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and its R2 blob is unchanged from the verified base.

## Finite evidence on the remaining structural question

The unrestricted maximum in dimension five is 56 edges. If a specified square is empty the exact maximum is 55. Therefore every dimension-five extremizer meets every square. The two transparent enumeration scripts, explicit witnesses and bounds in dimensions six and seven are documented in `empty_face_optima.md`. The known dimension-six and dimension-seven optima each have examples with zero empty faces. All 180 representatives in the inspected dimension-seven catalogue met every square. Full coverage of the set of dimension-seven optimizers is unknown.

A 51-edge dimension-five example blocks strict single-coordinate descent for eliminating empties, although a neutral move followed by an improving move succeeds. The min-cut criterion and replayable counterexample are in `empty_face_coordinate_obstruction.md`.

## Independent three-cube route

The nine integer tests in `three_cube/` prove a local score bound on all 4,096 labeled masks; 2,902 masks satisfy square-freeness. The proof in `three_cube/q3-soundness.md` gives \(\rho \le 31/50+5943/(5000(n-2))\) and the independent rescaling in `three_cube/rescale_q3.md` improves the constant to \(9939/16052\). The rescaling uses integer enumeration and a written double count. The Lean certificate uses the original coefficients. A proof of the original one-half threshold requires additional ideas at arbitrarily small positive excess.

The twelve standalone files passed together on commit `ac57eefd9c60876a5c80a6c7b67f76962929845a`. Their 34 declarations have axiom readbacks in `receipts/47469677540.json`. That run also verifies the original 4,096-mask local bound by kernel reduction, the Gram diagonal bound and finite-frame re-rooting.

Other verified components include the symmetric-coordinate rank bound, cut and layer counts, spectral pair energy, transverse edge disjointness and quantitative transposition estimates. Sources are under `research/math-fleet/workers/w58/helpers`. The two-edge-face classification and its finite checks are in `balanced_faces.md`. The Hamming construction in `odd_hamming.md` rules out uniform pointwise cancellation. These statements are research progress on the claimed problem.

The full 17-file Lean run `47471482322` binds the original local certificate to actual graph frames: `Q3Mask.sampled_score_bound` holds under the explicit coordinate no-square predicate. It also verifies the distinct-direction lower bound for the exact integer Gram matrix and the separate slot-counting identity. See `receipts/47471482322.json`. The written density inequality still requires composing the normalized frame averages and tying the coordinate predicate to the official cycle predicate in one Lean declaration. The rationally rescaled certificate is a separate exact Python/written result. Neither inequality reaches the unrestricted one-half threshold.

The Q4 exchange census in `q4_empty_direction_moves.md` shows that all 456 labeled 21-edge graphs with a specified empty square have a lossless one-coordinate replacement meeting every square. A strict edge-count improvement can require a neutral step. The 51-edge Q5 obstruction above shows the one-step property fails for general graphs.

The canonical proof in `receipts/47472316264.json` establishes that an edge loss of vanishing relative size is allowed. It suffices to find near-maximizers with a vanishing fraction of empty faces; exact edge maximization and zero empty faces are both stronger conditions. A sequence of coordinate replacements giving such a normalization is analyzed in `sequential_coverage.md`, with the actual possible loss bounded by a sum of bipartite matching penalties. A universal small-penalty theorem is still open.

At 55 edges all 1,736 labeled Q5 graphs with a prescribed empty face reach a covered 56-edge optimum in one or two whole-direction moves. Exact paths and independent integer replay are in `q5_empty55_direction_moves.md`. This monotonic route to a global optimum fails lower in the extremal range: 288 of the 456 prescribed-empty, 21-edge Q4 graphs cannot reach 24 edges without some temporary drop in edge count, even allowing empty intermediate faces. The exhaustive reverse search is in `q4_global_direction_plateau.md`.

## Equivalent structural target on unbounded dimensions

The pinned Lean run `47473199768` proves both directions of `root_iff_cofinal_sparse_witnesses`. For each positive precision η it suffices to find arbitrarily large dimensions containing a four-cycle-free graph within η times the ambient edge count of the maximum, and with fewer than \(2η^2 n^2 2^n\) rooted empty squares. If the original theorem holds, a half-density alternating-layer graph already supplies these witnesses. The construction itself is verified for every dimension, together with its absence of four-cycles and empty faces. The forward reduction uses the existing R1 finite-dimensional averaging theorem; the reverse comparison uses the elementary two-color partition and W33's previously verified characterization of coordinate squares. The exact root still requires proving the witness property. See `receipts/47473199768.json` for all source hashes, commands, output and exit codes.

The final canonical run `47473916226` also checks the partial-coverage inequality against the actual upstream graph. If both directions of each empty square lie in a set of k directions, then four times the squared mean-degree deviation from n/2 is at most n + k(k−1). In total, the 17 standalone and graph-frame modules and seven canonical bridge modules have clean recorded checks. A lexical audit found exactly one proof placeholder in the worker's 25 Lean sources, in the exact-root draft. The related upstream R1/R2 dependencies are byte-checked in CI.

## Sparse-empty matching-penalty amplification

The new Hamming-code family in repair_amplification.md has dimension n=m+2 with m=2^r-1, density 1/2+(3m-2)/(2(m+1)(m+2)), only c=2^m/(m+1) empty geometric squares, and covered frozen facets in direction i. Its crossing set in i is already maximum, yet covering i costs exactly (m-1)c edges, asymptotically half the crossing sites. The alternative direction j instead adds c edges and removes all empties, so these are not global maximizers. This rules out controlling arbitrary-direction matching penalties by the current mixed-empty count alone, even on sparse-empty, above-half, coordinate-optimal graphs. The same note gives an exact residual cut formula for the penalty using unmatched endpoints and reverse matching edges. The local integer replay in dimensions 5, 9, 17 succeeded; the branch-triggered replay passed on the pinned commit ad50e15f2a3d8956bf24e02c87eafd59f20c3097 (run 47477894207, exact output diff successful; see repair_amplification_receipt.json). No Lean source changed, and the canonical equivalence and remaining root obligation are unchanged.
