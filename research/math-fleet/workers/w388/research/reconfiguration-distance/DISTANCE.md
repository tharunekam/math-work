# Changing residue classes in the 769,551-site cover

The residue vector at `../constructive-primorial-covers/ejection-search/gap-769552.json` sieves out every integer from 1 through 769,551 with the first 10,070 primes. Its file SHA-256 is 136a2e4116d0a49a0d265b1624d38d0bf8a95d5bb008df6c9f02fee96d3896da. An exhaustive integer search gives the following finite restriction. Among intervals contained in [−9,999, 779,551], no change of up to three of these assigned residue classes covers 769,552 consecutive integers. Every longer interval in that hull contains one of the tested intervals. Assignments are compared in the supplied integer coordinate system. The conclusion leaves the global maximum and changes on four or more primes open.

## Private observations

Suppose a site belonged to the old class of q and belonged to no other old row. If q changes class, covering that site requires another changed row. If the interval length does not exceed lcm(q,p), the class of p can hit at most one private site of q. The difference of two distinct hits would be a nonzero multiple of the lcm smaller than the interval length. The stock Lean 4.33.1 proofs in PrivateDistance.lean prove both this spacing statement and the resulting injection into the other changed rows.

ReassignmentCapacity.lean proves the general weighted inequality. For any list of private observations of q, its length is at most the sum, over the other changed rows, of the counts covered by their new classes. Repeating an observation permits a positive integer weight. Replacing each count by its largest possible count over a residue class gives a necessary condition computable before the changed classes are known. Each native Lean gate exited zero with warnings as errors. The receipts contain the exact sources' SHA-256 values, compiled object SHA-256 values, commands and axiom audits.

## Exact computation

The common core [10,001, 759,551] lies inside every tested interval. For two changes a necessary divisibility test keeps 337 candidate rows. The smallest candidate prime is 43,943. For three changes, repeatedly discard any row whose private count on the core exceeds the sum of its two largest possible capacities among other still-eligible primes. This leaves 2,263 rows, all with primes at least 21,221. Products of two distinct eligible primes exceed the entire hull width. Each candidate row also has at most one hit on either exterior flank, which has at most 10,000 positions.

For a window extending the old width by one, keep all starts with at most three old holes on each exterior flank. Exactly 140 starts remain. Designate a candidate for covering the first old hole, fixing its new residue. Update all site multiplicities exactly. Each of the two remaining rows may now have at most one private observation in the window. Such a row either had at most one originally or had a former private site hit by the first new row. After removing any such pair, the required sites consist of current holes, the sole private observations of the pair, and their former common sites that had total multiplicity two. Try each possible row to cover the first required site and check that all remaining required sites lie in one class of the other row. All 104,731,108 candidate triples fail. The separate smaller search checks the zero-, one- and two-change cases.

## Replay

Copy or symlink the original JSON vector into the working directory. Python 3 and NumPy suffice for the prefilters. Run `python eligible-pairs.py`, `python shifted-pairs.py`, `python peel-private.py`, and `python prepare-three.py` in that directory. Compile with `g++ -O3 -std=c++17 -Wall -Wextra -Wno-sign-compare -Werror three-row.cpp -o three-row`. Run `./three-row pairs-input.txt 769552 three-row-witness.txt`. An affirmative result would trigger a new full interval replay. The recorded negative result has separate optimized and assertion-enabled executions.

The search outcomes come from the supplied programs. Lean verifies the two underlying general mathematical estimates. Neither item gives the asymptotic order of the registered Erdős 687(i) target.
