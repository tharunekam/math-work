# The fifteen-point boundary for W140

The registered Erdős 107 step `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1` fixes seven orientations on sixteen labels. After deleting a label, only the signed triples disjoint from the deletion survive. This directory studies how many fifteen-point integer configurations suffice to cover all sixteen deletions while avoiding the forbidden configurations.

Four explicit configurations cover the ranges 0–6, 4–8, 9–13 and 11–15. Every coordinate is between 0 and 9,737. The independent integer calculation checks all 455 determinants, 1,365 four-point packets and 5,005 six-point subsets in each deletion case. It also checks the absence of a positive five-chain, a negative six-chain, and either of the two pairs of joined chains. Each configuration has a negative homogeneous five-set. The displayed points have no convex hexagon.

Three configurations cannot suffice. Holes 0 and 7 jointly require a positive five-chain on labels 3, 4, 5, 6 and 7. Holes 9 and 14 jointly require a positive five-chain on 8, 10, 11, 12 and 13. A configuration covering hole 0 or 7 gives the triple (6,7,8) negative orientation. A configuration covering hole 9 or 14 gives the same triple positive orientation. Thus one configuration can cover at most one of these four holes.

The lower-bound theorem `W140Deletions.threeFamiliesCannotCover` compiled on Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The original JSON receipt records the kernel output, compile command, source hash and compiled module hash. The upper bound at this checkpoint has complete integer verification. The full sixteen-point submission has its own four-file official checks.

The projective seed and search reuse the W126 search through views of the Kalbfleisch–Stanton configuration. The integer verification adapts W126’s exhaustive subset checker. The pinned Lean definitions are from `tharunekam/math-work` commit `4bb3e610f155513a209840af074b6364e3b5491d` at `research/math-fleet/workers/w126/erdos107-h1/planar-deletions/lean/PlanarSupport.lean`. W140 supplies the seven signs, four point sets, lower bound and checks for its own canonical leaf. The coordinate and receipt SHA-256 values are respectively `6e3cf740f5396178d17a18f6c4dc2f8cd1ec1aafc17b1bd58780588f24cc4ce5` and `c01f9b1e8bb23488a71c27c6486576c27b79c4a8379d32fa188392047d9b416f`.

Run these commands from this directory to repeat the projective search and verify the integer coordinates.

```sh
python3 search_views.py
python3 integers.py
sha256sum four-families.json four-checked.json
```

The full sharpness proof has 238 Lean modules. The generator checks the hashes of all five pinned W126 inputs before constructing the bounded decisions for the four point sets. Each six-point subset is checked for a point strictly inside a triangle of three other points. The assembly theorem is `W140Deletions.exactlyFourFamilies`. Set `GENERIC` to the `lean` directory at the W126 revision above. The following command uses Lean 4.33.1 on PATH and retains each compiler process and its source and module hashes.

```sh
python3 project.py "$GENERIC" project --result result
```
