# Finite midpoint packing in Lean

`MidpointPacking.lean` proves the finite counting step used for sets inside a convex progression. Its main declaration is `Erdos101.MidpointPacking.convex_packing`. All imports are part of Lean's stock `Init`.

The theorem takes a list of distinct representatives, a finite carrier list P, dimension r and a natural number m satisfying 2ʳ·4|P| ≤ m·b. Here b is the number of representatives. The supplied list of parity labels has length 2ʳ and covers those representatives. Each parity has at most mʳ listed refinement labels. A representative's refinement label must occur in its parity's list. The bound holds for rank zero as well.

For each pair of distinct representatives in the same parity and refinement, the interface requires a segment witness. For a parity class E, this witness supplies its midpoint-image map E × {0,…,m} → P. Its hypotheses say that the values within each row are distinct, that the values belong to P, and that for each y ∈ P all representatives that produce y belong to one list of at most four representatives. In the geometric proof that last list consists of representatives whose images lie on the reflected segment line and belong to B.

The Lean proof finds a largest parity class, produces an actual colliding pair when its size exceeds mʳ, and applies the witness. It proves that the multiplicity of y among all |E|(m+1) images equals the number of distinct rows containing it. The four-entry list therefore bounds that multiplicity. Summing over P gives |E|(m+1) ≤ 4|P|. The chosen m and largest parity class imply 4|P| ≤ m|E|, yielding the desired contradiction and b ≤ 2ʳ mʳ.

The finite parity selection, refinement pigeonhole, row multiplicity identity, finite fiber count and final arithmetic are formal. The geometric construction of the parity and refinement lists from the integer lattice, the midpoint images by convexity, the line-fiber witness from the five-free hypothesis, and the convex-progression covering theorem are supplied outside this file. The separate research note gives those deductions.
