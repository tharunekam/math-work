# The tetrahedron case of Erdős 712

Jeong, Park, Im, Lee and Yang formalize the finite maximum `exTetra n` and its limit `tetraTuranDensity` in [tetrahedron-turan](https://github.com/taeyool/tetrahedron-turan/tree/28b83b6f215cb886d2abdc89b33fdae3f17a7e3f). The source project uses Lean 4.27.0. The Left to Solve pin uses Lean 4.33.1.

`FleetHelpers/TetraExtremalDefinitions.lean` collects the authors' original declarations as listed in `slices.json` and imports Mathlib. The graph structure, finite enumeration, forbidden configuration, supremum, and limiting expression retain their original Lean names and bodies. The authors license their source under Apache-2.0. A copy accompanies the selections.

`FleetHelpers/TetraExtremalTransfer.lean` compares those declarations with `Hypergraph.cliqueExtremalNumber n 3 4`. In one direction, an extremizer's edge family belongs to the registered finite powerset. In the other, every registered candidate supplies a `Sym3Graph` on the same vertex set. The identity is pointwise, including n < 3. In a checkout that builds both full libraries together, replace the first import with `LeanFlagAlgebras.Core.Examples.FullSevenConverged.TetrahedronExtremal`. The W67 checker uses the recorded source selections.

The authors' independent upper bound is 14993367693127837 / 26880000000000000. Their documented axiom audit for that bound includes `Lean.ofReduceBool` and `Lean.trustCompiler`. The W67 transfer does not import the certificate and does not identify the limiting value. Its own axiom audit is requested in the hosted check. The full Erdős 712 statement remains open.
