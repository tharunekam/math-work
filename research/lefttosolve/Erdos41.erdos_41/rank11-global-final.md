# Global eleven-point optimum

Among all strictly increasing eleven-term natural B₃ rows, the minimum of the largest score aᵢ/i³, with i starting at one, is 119/256. The unique optimizer is [0,1,7,29,38,55,144,238,311,451,607]. The eighth coordinate attains the critical score, since 238/512 = 119/256.

The strict search excludes every zero-rooted row below this score. The first-coordinate cap forces zero for every row below it. Its 23 exhaustive prefix branches contain 382,273 states, or 382,277 with the four ancestors. The finite search is kernel-reduced throughout. A separate anchored closed search rules out every other row that attains the score at rank eight. The equality of reduced fractions restricts attainment to that rank among the first eleven. The final checked theorems are `GlobalRank11.sharp`, `GlobalRank11.optimizer`, and `GlobalRank11.unique`.

Every twelve-term B₃ row must have at least one score ≥93/200. If its first eleven satisfy the 119/256 cap, its twelfth is ≥1090, and the previously verified extension attains that coordinate. These statements are finite. The infinite Erdős 41 theorem remains open in this branch.

The two JSON receipts contain all final strict branch results and the exact replay commands, source and output hashes, exit statuses and complete printed axiom lists for the terminating split, joins, sharp value, uniqueness and rank-twelve comparison. The source refinement changes only the subdivision of the final [0,1,4] proof for reliable local verification. To reproduce, use `check_frontier_modules.py` on GlobalUnique11 and GlobalRankTwelveGap using pinned Lean 4.33.1.
