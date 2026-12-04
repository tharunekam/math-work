# Rainbow core after a tree split

RainbowCore.lean states that the ten columns in the prescribed four-row chart have four strictly increasing column indices whose integer submatrix determinant equals one or minus one. The fourth row has the signed coordinate bounds, nontrivial split of the middle column, and one of two exact tetrahedral relations. Arithmetic.lean isolates the integer argument for six fixed minors. COVER.md gives the corresponding hand proof.

Each minor is Mathlib's Matrix.det, expanded along its fourth row. The independent receipt covers 288 cases for each tetrahedron pattern. check_grounding.py matches the literal matrix to that receipt and compares each of the six symbolic determinant formulas to direct four-by-four permutation determinants on every recorded assignment. No even-axis column is used.

In the recorded workspace use bash replay.sh. In a Lake project at the recorded Lean and Mathlib revisions use bash replay.sh --project. The commands elaborate both proof modules, import the compiled theorem in a fresh process, and call the Lean distribution's replayFromImports routine on each module. The geometry identifying these ten columns and the unrestricted extension problem are separate from this finite theorem.
