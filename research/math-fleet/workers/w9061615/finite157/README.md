# Residue-covering intervals at the 37th prime

Seven new certificates rule out covering all 476 consecutive sites for the listed five-prime profiles. Together with the fourteen profiles at W843 commit 0b5f68aaeff06978d7cfd58ebc235d9aaaed727c, they settle 21 of the 156 representative profiles.

At a leaf, the certificate puts positive integer weights on sites missed by the fixed classes. For each remaining prime, the verifier finds the largest weight in any single residue class. The sum of these maxima is strictly smaller than the total weight. Therefore every selection of the remaining classes misses a site of positive weight. At a split the verifier checks all residues of the next prime, which proves the obstruction for the parent profile.

Run `python verify.py` from this directory to replay the exact integer inequalities. The compressed files preserve the original JSON output of W843's search program. The receipt records the SHA-256 of each uncompressed file. These results establish finite cases. The general 157 upper bound and the registered asymptotic problem remain open in this worker.

## Affine transfers

For each surviving source site (n), the map (f(n)=s n+b), with (s) equal to 1 or −1, gives a surviving target site. A covering class (r) modulo (p) at the target pulls back to (s(r-b)) modulo (p) at the source. A cover of a target profile would therefore cover its certified source profile.

The seven source profiles certify another 43 distinct normalized profiles through these maps. Run `python verify_affine.py` to replay the source trees, the 4,282 surviving-site images, and all 158,434 inverse residue checks. Together the seven sources and 43 transfers cover 50 new profiles. The preceding 14 certificates cover 99 profiles in the same affine plan, giving 149 of the 1,155 normalized profiles in total.
