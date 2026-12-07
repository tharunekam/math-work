# Moving stripe at vertical period 1680

The common character table and CRT progression are in `stripe-1680-hierarchical.json`. Run `python3 stripe_1680_hierarchical.py` to verify the discrete logarithms, periods, exact CRT, strict factor bounds and every modular coverage claim. It uses the previously checked 31-factor coarse fixture. Every covered small cell lifts to all its nonnegative translates in both exponent coordinates.

The first coarse torus uses k modulo 5040 and the three vertical residues 0, 1680, 3360 modulo 5040. A refinement with scale H and period n splits an unresolved cell into n² children of scale Hn. Only characters invariant under both Hn coordinate shifts are allowed to certify a child. The residual list in the receipt records every fine cell still open under this verifier.

At this checkpoint the two sections with vertical residues 0 and 1680 are completely protected for every horizontal exponent. The third section has one unresolved refined cell, at (2623,3360) with common step 15120. This is a partial result for the Erdős 203 root.
