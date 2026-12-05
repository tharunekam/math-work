# Kernel-checked affine mark and refutation rules

Pinned Lean 4.33.1 checked the four-map update against all red three-term progressions. The theorem affineRed_valid takes an arbitrary coloring and arbitrary valid maps. It proves the updated blue marks sound whenever a new in-range point is red. A second module proves that a certified row mask can close a branch, force one point red, or combine results from two opposite color assumptions. Its root theorem originalAffine applies the rules to the original list of stated pins. Both modules list only propext, Classical.choice and Quot.sound.

All board-size arithmetic bounds and the removal of the pivot bit are included in the proof. The finite 47,524-pair native comparison and sample traces are archived separately. A whole residual still requires its individual kernel receipt.
