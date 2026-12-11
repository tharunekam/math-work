# Fixed-radius exceptional sign search

For each parity-block radial family, keep every rational prime in its original slot and flip the choice of its reference conjugate Gaussian factor independently. This preserves exactly the squared norm of every endpoint, the common raw maximum radius, the target-prime support of every mixed edge, disjointness, and the formal palette cardinality. Search 160 deterministic masks at n=64 and 24 at n=256; count every actual mixed norm. For the baseline and best primitive mask separately replay every edge via normalized Cartesian dot products, check distinct coordinates, and record actual support classes and cross-type-pair collision witnesses.

n=64: 160 complete mask trials, baseline K=4096, best primitive K=4096, 0 actual colliding labels involving distinct radial-type pairs. Identical maximum raw radius, gcd=1.
n=256: 24 complete mask trials, baseline K=65520, best primitive K=65520, 16 actual colliding labels involving distinct radial-type pairs. Identical maximum raw radius, gcd=1.

The fixed-type exact relative-product theorem in the previous RADIAL-ROOKS.md and formal decoding here show why all extra coincidences must cross type-pair boundaries when every column is covered: equal endpoint norms and equal mixed norm determine the relative Gaussian product up to conjugation. Gaussian prime exponents then recover the restriction used in FORMAL-PALETTE.md. The search asserts this by checking each colliding label. No asymptotic gain or optimality claim. Source fixed-radius-search.js, raw results fixed-radius-results.json. Same-worker independent Cartesian replay, not external review.

The formal-palette weighted-mass statement was corrected to distinguish arbitrary gaps and the extra fixed all-active weighted blocks from unbounded mass in the variable radial slots. The new asymptotic support theorem itself is unchanged.
