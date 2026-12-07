# One ascending-slope certificate for the registered four-slope bound

The four stages start at 1, 1,868,322, 5,439,831 and 13,035,617. They reach the four required terminals in 183, 158, 218 and 210 additional steps. The map increases with its slope. Each preceding stage is therefore also a lower bound on the orbit at every later slope. The four cumulative lengths are 183, 341, 559 and 769, each within the original 850 iterations.

The 769 one-sided strict-rank bounds use the two segmented sieves from original accepted stock run 47722870712. The first three stages use the 15,430 cutoff. The last uses the 24,299 cutoff. The 235 blocks that contain requested ranks provide their prefix queries and right endpoint together. A run of up to eight adjacent blocks with only right endpoints shares one bounded kernel computation. All 1,126 original block totals are retained.

Run `node generate.cjs` to reproduce the 294,838-byte Lean file from the accepted donor and the four terminal values. `node replay.cjs` separately extracts the literal rows and boundary counts from that Lean file, checks every stitch, and reconstructs 2,060 strict ranks with a segmented Eratosthenes sieve. The registered statement, original donors, two cutoff counts and current checker are pinned in `size-and-scope.json`.

This checks a private one-file implementation of the registered 16–19 child. The previously accepted 16–17 and 18–19 submissions retain their established publisher and attribution.
