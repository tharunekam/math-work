# Constructing compatible packed lanes from the split tree

`ConstructedPacking.lean` is an experimental proof source. The idea assigns each terminal decision path a consecutive lane. At a branch with left subtree width (w), the right-hand paths begin at lane (w). For any fixed coloring, recursively follow its observed colors to obtain a lane rank. The point masks are independently built by concatenating the two child ranges. The proposed soundness theorem says that the selected lane retains all required color implications whenever the initial scalar state did.

This route constructs the input planes internally and could remove the explicit large hexadecimal masks and the leaf-by-leaf compatibility scan. Kernel verification of this experimental module is pending. The previously accepted `LaneIteration.lean` and `BranchCover.lean` stages have separately recorded receipts.

`assemble_residual.py` concatenates the nine existing foundation, search and concrete-residual modules, drops internal imports and retains the single Mathlib import. It verifies the three immutable W04 input hashes on entry. The result can be compiled as one file to compare the cold-loading cost with modular replay. The generated proposition concerns residual 1146.

`size-and-probing.json` records separate native compression and probing experiments. The full raw trace exceeds the source cap in both tested zlib-9 encodings. On the 112-cube test case, direct generalization removed almost half of all branch literals. Shallow one-step gain selection increased the number of terminal cubes. A full failed-literal search substantially reduced the number of binary splits, while creating additional forced-color dependencies that require proof.
