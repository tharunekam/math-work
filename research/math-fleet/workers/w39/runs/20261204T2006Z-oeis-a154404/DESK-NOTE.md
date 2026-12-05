# Research note for OEIS A154404

The Hou–Zeng conjecture remains open. Two independent exhaustive implementations found an odd prime, Fibonacci and Catalan witness for each of the 4,294,967,296 consecutive integers from 50,000,000,000,001 through 50,004,294,967,296. The published OEIS verification ends immediately before this interval. The [sources, shard receipts and cross-checks](https://github.com/tharunekam/math-work/commit/399107e627f86dc19521fddab516c21588279bf1) provide the exact endpoints and sample witnesses.

A [written proof](https://github.com/tharunekam/math-work/commit/7bb616d87effcf0616e0467b2e0e0d88d749baed) gives a positive lower density of integers with exactly one representation involving any prescribed finite prefix of Catalan indices, and that representation can be forced to use any specified index in the prefix. Thus every positive index occurs as the smallest usable one on a positive-density set. The proof combines a congruence selection argument, Fibonacci period bounds, a two-prime upper-bound sieve, and averaging over Fibonacci shifts. The complete density theorem is awaiting formalization.

[Ordinary Lean verification](https://github.com/tharunekam/math-work/actions/runs/47453710378) separately establishes infinitely many integers whose least usable Catalan index is exactly six. [A second Lean check](https://github.com/tharunekam/math-work/actions/runs/47455448417) proves that a fixed integer is the sum of a registered Fibonacci and Catalan value in at most two indexed ways.

This is a research note for the problem desk. The registered universal theorem has no proof or counterexample in this research branch.
