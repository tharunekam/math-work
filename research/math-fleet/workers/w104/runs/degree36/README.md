# GF(2³⁶) has exactly three admissible power orbits

The three surviving Frobenius orbits are those of the inverse and the Bracken–Leander exponent 2¹⁸+2⁹+1 and its compositional inverse. There are 26,121,388,032 unit exponents modulo 2³⁶−1 and 725,594,112 distinct unit orbits. A full orbit has length 36 because the multiplier 2 has that order and the exponent is invertible.

The restriction to GF(2¹⁸) leaves 13 base orbits. With the base exponent fixed at its least rotation, the two possible signs of its torus residue are identified by the relative Frobenius. This leaves 1,213,056 normalized candidates. The base and trace-one slice search tests 107,861,132 trace-one pairs and finds explicit six-input exclusions for 1,213,035 candidates. A separate program reconstructs and evaluates the three pairs in each case. Among the 21 survivors, 18 nonstandard orbits form nine reciprocal pairs. The last nine certificates give six actual inputs each; independent carryless binary arithmetic verifies all six values, the reciprocal pairing, and full coverage. The three standard powers have all-degree positive proofs in W23.

The exact finite upper bound here is computational. The 48 MB slice table is reproducible by the commands in run.sh; RESULT.json includes its SHA-256 and the other three output hashes. That script uses the previously published census and replay programs, including a distinct direct arithmetic implementation for the nine last witnesses.

[Output hashes and verification totals](RESULT.json) · [18 residual orbits](residual.tsv) · [Final power witnesses](final.csv) · [Reproduction](run.sh)
