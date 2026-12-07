# Uniform recurrence with a smaller constant

Use the same hypotheses and quantities as in the preceding UNIFORM-ROW-RECURRENCE.md. Set r = floor(3s/8). With this choice the uniform bound improves to s F ≤ 61 M.

An early arrival can charge 1 + floor(r/9) = 1 + floor(s/24) distinct black sites. Every black site receives at most two such charges by the two-arrivals-per-block bound. Hence s times the early count is at most 48 M.

Each other arrival having a finite eastern neighbor has both initial distances at least h−r+1. The eastern distance exceeds h−r by definition. If the western distance is smaller, the first-arrival trichotomy makes it h; if equal or larger, the bound is immediate. Consequently the previous western endpoint c, when present, satisfies c ≤ d−2h+2r−2. The original and truncated row agree on all the first H moving-front positions from offset 2r−1 onward. At most 2r−1 of their guaranteed s black sites are lost, and s−(2r−1) ≥ s/4. These disjoint gap populations pay for at most three arrivals each, so this class costs at most 12 M/s. The final exterior site costs at most M/s.

The two source files and their exact compiler receipts in this directory verify the orbit-independent prefix-pair separation and the first-arrival trichotomy. The complete 61 M bound above is a mathematical deduction; its full numerical accounting remains to be formalized. The quantities count sites in an entire terminal spatial row.
