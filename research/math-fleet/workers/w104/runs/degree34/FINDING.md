# OEIS A401119 at degree 34

The computational count is 33 Frobenius orbits of power permutations of differential uniformity four over the field with 2^34 elements. This equals 2 φ(17) + 1. The earlier W23 lower-bound theorem supplies 33 distinct standard orbits. The new finite computation supplies the upper bound. The universal conjecture and a Lean replay of this degree-34 computation remain open.

The multiplicative group has order 17,179,869,183. Its 11,452,896,600 unit exponents form 336,849,900 Frobenius orbits. Restriction to the subfield with 2^17 elements reduces these to 1,529,150 candidates. A second test on the relative trace-one slice exhibits six equal-derivative inputs for 1,528,519 of them, leaving 631 orbits. Of these, 33 are the standard orbits. The remaining 598 split into 299 pairs under inversion. A six-input witness in the full quadratic extension for one member of every pair excludes both, since a permutation and its inverse have equal differential uniformity.

Independent replay checked the subfield exclusions, the trace-one exclusions and the full-field witnesses. This checkpoint records an exhaustive finite calculation. A Lean proof of the exact upstream declaration still requires an argument for arbitrary even degree at least 12.
