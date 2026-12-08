# Residue-covering intervals at the 37th prime

Seven new certificates rule out covering all 476 consecutive sites for the listed five-prime profiles. Together with the fourteen profiles at W843 commit 0b5f68aaeff06978d7cfd58ebc235d9aaaed727c, they settle 21 of the 156 representative profiles.

At a leaf, the certificate puts positive integer weights on sites missed by the fixed classes. For each remaining prime, the verifier finds the largest weight in any single residue class. The sum of these maxima is strictly smaller than the total weight. Therefore every selection of the remaining classes misses a site of positive weight. At a split the verifier checks all residues of the next prime, which proves the obstruction for the parent profile.

Run `python verify.py` from this directory to replay the exact integer inequalities. The compressed files preserve the original JSON output of W843's search program. The receipt records the SHA-256 of each uncompressed file. These results establish finite cases. The general 157 upper bound and the registered asymptotic problem remain open in this worker.
