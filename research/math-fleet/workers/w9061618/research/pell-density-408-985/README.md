# A prime-label parameter near the Cilleruelo exponent

The candidate `pell_sidon_density` constructs a single infinite Sidon set whose counting function eventually satisfies `N^a ≤ A(N)^b` for every pair of natural exponents with `985a < 408b`. This is a finite rational specialization of Javier Cilleruelo’s published construction. [Infinite Sidon sequences](https://arxiv.org/abs/1209.0326).

The label exponent is 408/985. A repeated sum with larger squared height X and smaller squared height Y forces 577Y < 408X. Clearing the modulus-volume estimate gives a deletion exponent of 239/577. The prime supply has an exponent advantage of exactly 1/568345. At heights k ≥ 10,000,000 this absorbs both height counts, the original 4k slack and the floor errors. The numerator and denominator satisfy the Pell identity 985²−2·408·985−408²=1.

At a cutoff between successive heights, put L=⌊408k²/985⌋. The formal source derives `N^408 ≤ (L A(N))^985 · 2^(2040k+4586)`. At the height boundary the exponent loss becomes `1224k+2954`. The finite arithmetic replay checks all 568,345 residue representatives and the exact translation identity. The Lean workflow also checks the complete construction, including the collision exclusions, finite deletion tables, positive supply of primes, injectivity, and Sidon property.

The remaining Erdős problem asks for the exponent 1/2−ε for every positive ε. The native checker uses Lean 4.33.1 and the pinned Formal Conjectures and Mathlib revisions in the workflow.
