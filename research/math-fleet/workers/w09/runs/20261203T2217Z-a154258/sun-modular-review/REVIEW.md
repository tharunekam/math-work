# Independent review of the A154258 modular results

**Verdict: pass for all three uniform small-prime obstructions.** For every odd integer n >= 1,000,000,001, at least two distinct residuals n - F_s - F_t², with both Fibonacci terms odd and s,t >= 2, are integers at least three with no prime divisor <=97. The statements for (30,000,001, 71, one residual) and (100,000,000,000,001, 101, three residuals) pass the same proof. A survivor can be a composite whose least prime factor exceeds the threshold. These results leave Sun's conjecture open.

## Source identity and inputs

The files reviewed have the following SHA-256 digests.

| File in sun-modular | SHA-256 |
| --- | --- |
| REPORT.md | 47cf90b427e9aa7dfa23cb892fdb9525719dbcbc2e6f71aa313a2fe78902a0e4 |
| cover.cpp | 7219d701f9580685e31cc96f5d4145cfacc426d37d89dba85b7bb1c59f9ce50e |
| evidence.json | 400c5494eb7762966336b08623f2199eba92c8e4db4b558e745dc765f12727ce |
| wheel.py | 35e33afcef94a7a8c0806656a4461f41676807c7fd8fd34265b4f528ea28cfda |
| search.cpp | d758ae9bc77f9920dd87f24334366e0b3eaedfd9b51aed3d1bb8a5a5185c238c |
| verify.py | cad2ca489489c95e056ea3196f7d2acad56434d04ee98a5d4f48abb8a5f3ada8 |

I generated the Fibonacci sequence independently from F_0=0,F_1=1. The parity cycle is 0,1,1 modulo 2, so I retained exactly the indices i>=2 with i nonzero modulo 3. For each threshold L I formed the set of all a+b²<=L-3 from these Fibonacci values. Its sorted values matched the submitted shift file byte for byte, hence each list contains distinct admissible sums. The full strength of using all shifts is unnecessary for this lower bound: distinctness, admissibility and the upper cutoff suffice.

## Proof audit

Let S be one of the fixed shift sets. All its members are even. For odd n, every n-a is odd. Every residue r=0,...,255254 modulo M=3·5·7·11·13·17=255255 is enumerated. The initial set K consists precisely of a in S with gcd(r-a,M)=1. For each prime q above 17 through B, fixing n modulo q can eliminate exactly one fiber {a in K: a mod q=v}. The code enumerates all such primes by trial division. Its residue and frequency arrays are large enough for the actual primes and its signed bounds exceed all actual cardinalities.

At each node with remaining primes Q and target k survivors, write d=|K|-k+1. A counterexample to the lower bound needs to eliminate at least d members. If |K|<k the node fails. Otherwise d>=1. The sum U of the largest single-fiber sizes for q in Q is an upper bound on all future eliminations, including overlaps. Thus U<d certifies the node, including the case Q is empty. After choosing q and v, the tighter upper bound U-maxfiber(q)+fiber(q,v) certifies every pruned occupied class. All remaining occupied classes are recursively checked on their actual surviving subsets, with q removed. An empty class removes nothing: any occupied class gives a subset of that survivor set; a certificate for the subset suffices by monotonicity under inclusion for the same remaining primes and any future choice of residues. There is an occupied class since the code has already checked |K|>=k>=1. This justifies all pruning operations, including empty fibers, and establishes the induction on |Q|. The heuristic chooses a branching order only. If the recursion budget is exhausted the program cannot report all base residues certified and exits unsuccessfully.

For each odd n>=L the residuals from surviving distinct shifts are distinct and at least three. The unchanged certificates yield a slightly sharper cutoff: it suffices that n>=max(S)+3. The three minimum odd inputs justified by this observation are 26,708,229, 986,803,793 and 95,756,320,183,951, respectively. No new search or stronger divisibility assumption is required.

## Replay and secondary checks

I compiled the reviewed `cover.cpp` in this separate directory with `g++ -O3 -std=c++17 -Wall -Wextra` and supplied the independently regenerated shift files. All three completed outputs matched the corresponding published checkpoint JSON byte for byte. The JSON files summarize executions; reproducing the complete search requires the source and shifts.

| B | Number of shifts | Maximum shift | Base residues certified | Recursive calls | Maximum depth |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 71 | 275 | 26,708,226 | 255,255 | 924,646 | 5 |
| 97 | 417 | 986,803,790 | 255,255 | 22,080,343 | 8 |
| 101 | 1,008 | 95,756,320,183,948 | 255,255 | 743,816 | 3 |

I also verified the distinct congruence classes, every retained class's original admissible shift list and the number of integers in each class over the stated five ranges. Their totals sum to 6,148,691. I checked the recorded capped histograms against the raw ledgers, and independently enumerated all admissible shifts for the nine below-seven screen results and the input 2,055,831,561 attaining exactly seven distinct prime residuals. These counts match `evidence.json`. The millions of individual primality classifications in the original sampled screens were not rerun. This source and ledger review is separate from a Lean or hosted-checker verdict.
