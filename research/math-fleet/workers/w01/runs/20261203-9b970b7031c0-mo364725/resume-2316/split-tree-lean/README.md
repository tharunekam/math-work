# Unit determinant after splitting an ordinary tree

The Lean theorem W01MO364725.SplitTree.unit_minor takes four integers, each equal to zero or one. It returns four strictly increasing indices in Fin 8 such that the determinant of the corresponding four columns of the displayed 4-by-8 integer matrix is one or minus one. The proof uses Mathlib's Matrix.det, cofactor expansion, its order-three determinant identity, and kernel reduction of the resulting integer equalities.

The eight columns, in order, are G+, G−, A+, A−, H+, H−, B+, B− from the table in THREE-COMPONENTS-WITHOUT-RAINBOW.md. The four rows are the outside-source coordinate, the two sink coordinates, and the cut-side coordinate. check_grounding.py compares all 512 matrix entries evaluated at the 16 assignments and all 16 signed index witnesses with the independent permutation-determinant receipt preserved in input-receipt.json.

The geometric construction of the split, its lifting to the original boundary, and the unrestricted fixed-vertex extension problem are outside the formal statement. The full three-component theorem uses the geometric construction and its other prerequisites.

Run bash replay.sh from this directory in the recorded workspace. In an existing Lake environment using Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, and the dependencies of that revision, use bash replay.sh --project. Audit.lean imports the compiled theorem in a fresh Lean process and prints its type and axioms. KernelReplay.lean invokes the distribution's declaration replay routine on this module and its imported environment.
