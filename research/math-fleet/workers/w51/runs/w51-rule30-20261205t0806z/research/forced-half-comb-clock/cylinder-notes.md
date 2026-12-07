# Optimal uniform western collar

Let T = 7q + δ(q mod 1024) be the first canonical black-wall witness for the seven-spaced seed. All western rows agreeing with that seed strictly below T avoid the witness strictly before T. Whether a witness occurs at T is equivalent to the initial cell at depth T being white. This follows from left permutivity along the edge of the finite dependence cone and the unperturbed exact clock.

Consequently the first 7q+18 cells are enough to force the same first witness for every q and every arbitrary western continuation. This uniform length is sharp. Put q = 202 and add a single black cell at depth 1431. The first 7q+17 initial cells are unchanged and there is no witness through 1431. The Lean candidate also states the black-tick perturbation law for two arbitrary driven initial rows.

The independent direct audit drives 2,048 finite initial rows for 3,390,720 updates. Both the base clock and these new general proofs await the original Lean checker. The new module imports `W51CombExact` from `eedbeba0b47323dfe2dec48eefaabb8dab143fca`.
