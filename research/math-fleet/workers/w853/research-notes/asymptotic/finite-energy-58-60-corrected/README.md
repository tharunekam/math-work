# Corrected order 58, 59 and 60 comparison

For a permutation f of the positive distances write L=Σ_d(f(d)−d)². The attached interval certificates prove the original strict permanent comparison in each previously affected finite-energy shell at these three orders. The final check uses the actual order-specific normalized natural permanents.

The connected dumbbell carries coefficient one. The positive Fourier majorant uses its unconditional operator estimate. The conditional Frobenius estimate is retained where it bounds the signed perturbation. For each group of energies the finite-site overlap is re-evaluated at the upper endpoint rounded up to the next thousandth. This applies the same order-specific finite-site theorem and covers every smaller energy in that group.

Two cells at order 58 and the terminal part at order 59 use the signed fifth-degree error estimate already proved in the order 51 contraction certificate, plus the exponential shift for the centered joint lower. The underlying signed diagram algebra is valid in every dimension. The bindings read the eigenvalue, row and moment caps computed for the current order. At energies 78 and 82 of order 58 the pre-existing conditional weights certified on 4-percent variance boxes are retained on 1-percent subboxes. The extra degree-11 truncation uses the same certified formula as the other truncation degrees.

From the math-work W853 asymptotic directory, install this packet in its own subdirectory, and run `node run-cold.js` in that subdirectory. A single order can be selected, for example `node run-cold.js 58`. Alternatively set W853_ASYMPTOTIC_BASE to point at the worker's asymptotic directory. This executes the original cold CLI, original magnitude/physical-site calibration, small-energy and reflection checks, and the repaired finite lattice inside its normal workspace. It compares every complete lattice group to the recorded rational output. Node.js uses only built-in modules.

The normalized finite lattice runs cover L=78..164, 78..186 and 78..194 respectively, in steps of two. The original independently calibrated small lattice covers L=2..76, and the upper reflection/capacity covers q=L/n²≥.049 at n=58, q≥.054 at n=59,60. These ranges meet on every integer energy. Mathematical scope is the three stated dimensions.

For a pure JavaScript independent replay, load the packed tree into a mapping from filename to raw text. Evaluate packed-replay.js as a CommonJS module, then call its verify(mapping, order) for one order or verify(mapping) for all three. This regenerates the medium kernels, every conditional variance price, every small energy and direct lattice box, and the full geometric calibration and high-energy continuation. No module load uses the host filesystem.

The standalone Node command `node replay.js` uses only files in this packet and runs the entire pure JavaScript verifier; `node replay.js 60` selects one order.
