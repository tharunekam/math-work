# Nine-repair parity completion and weighted recursive improvement

Scope: W67 restricted equal-fibre omitted-pair repair model; weighted blow-up gives a separate constructive unrestricted lower bound, not a global record.

Nine complement blocks on 12 labels (numbered 0 through 11), each of size five:
```json
[[2,3,4,5,8],[3,5,6,7,10],[0,1,3,5,11],[4,5,6,9,11],[0,1,2,6,8],[2,3,7,8,9],[0,1,2,4,7],[0,1,4,9,10],[2,7,8,10,11]]
```
Every unordered pair of labels belongs to a block (explicit exact replay), as does each individual label. Taking the seven-label complements as missing repairs yields the required covering of every ten-label parent. Repeated-label mixed parents have a missing mixed repeated-label seven-child; monochromatic parents recurse. Replacing each label by a copies, and each block by the union of its copies, preserves all pair coverage (including two copies of one label) and yields nine repairs at q=12a,r=7a for EVERY positive integer a. Together with the existing sharp equality-parity theorem c16a6c07160efa8aa19dd19a92a946edc2812958, this completes the entire boundary: t_min(12a,7a,2)=8 for even a and 9 for odd a, including the previously open a=1. Seven excluded by 4q>=7r.

Weighted recursive improvement: for arbitrary positive fibre masses x_i summing to one, the same missing repairs R yield
D(x)=r!*(e_r(x)-sum_{S in R} prod_{i in S} x_i)/(1-sum_i x_i^r).
At each recursion level the good mixed-label children are exactly the distinct-label children not in R; the probability of descending is sum_i x_i^r<1. Finite depth truncation (declare bottom monochromatic children missing) preserves the forbidden-parent condition, so the geometric series proves the lower bound by taking increasing depth. Rational weights can be realized by equal finite leaf sizes at each fixed depth. This reasoning uses only lower-construction feasibility, not any upper-bound strand.

General observation: if the repair incidence counts c_i=# {S in R:i in S} are unequal, equal fibre masses are not a local maximum of D. On the tangent direction e_i-e_j at uniform x, the derivative of the elementary symmetric numerator term and the denominator both vanish (symmetry); the remaining derivative is r!*q^{-(r-1)}*(c_j-c_i)/(1-q^{1-r}). Thus a small positive rational transfer from high repair incidence j to low repair incidence i strictly improves the equal-weight certificate. This holds for any q,r and feasible distinct-label repair family with mixed repeated-label children missing. Here label 2 is in five complement blocks, label 6 in three; transfer mass 1/2400 from label 6 to 2. Integer fibre masses [200,200,201,200,200,200,199,200,200,200,200,200] give d(10,7)>=6013468800000000000/54600831998399933333 > 46980/426569 (exact cross product). This is strictly better than the uniform nine-repair construction but no claim against the full catalogue.

Heuristic search discovered the blocks; exact replay checks all 78 unordered pairs including diagonals, block sizes/distinctness, and both rational values by integer elementary-symmetric recurrence. No Lean kernel credit for this proof yet.
