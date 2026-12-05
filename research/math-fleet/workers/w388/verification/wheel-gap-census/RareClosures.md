# Frequency of simultaneous deletions in one primorial step

Let P be an even squarefree product of primes below the odd prime q, and write m=φ(P). Let B count the old gaps divisible by q. The exact histogram rule in DERIVATION.md gives J=m−B joined gaps in the new wheel. There are exactly m deleted old units in one complete new period. If d₁,…,dⱼ are the numbers of old points deleted in the joined gaps, then each dⱼ ≥ 1 and their sum is m. The number K of joined gaps with at least two deletions therefore satisfies K ≤ ∑(dⱼ−1)=B. More exactly, K counts the cyclic runs of positive length formed by old q-divisible gaps. Each such run sits between two successive nondivisible boundary gaps.

Every old gap is positive and even. If q divides an old gap, its width is a positive even multiple of q and is at least 2q. The old gaps sum to P, whence 2qB ≤ P. To turn this into a frequency estimate, use the squarefree product identity P/φ(P)=2 ∏ p/(p−1) over the odd prime factors p of P. All factors exceed one. Including every odd integer t from 3 to q−2 in place of only the prime factors gives the upper bound

    (P / (2φ(P)))² ≤ ∏ (t/(t−1))² ≤ ∏ t/(t−2) = q−2,

because t(t−2)≤(t−1)² and the last product telescopes. This includes q=3 using the empty product. It follows that

    q²K² ≤ (q−2)m²,  and  B/m ≤ √(q−2)/q.

The new wheel has (q−1)m gaps in all. Thus the fraction with multiple old deletions is at most √(q−2)/(q(q−1)), of order q^(−3/2). Among only the joined gaps the exceptional fraction is at most β/(1−β), where β=√(q−2)/q. The joined fraction among all gaps differs from 1/(q−1) by exactly B/((q−1)m). These estimates quantify frequency. A sparse set may still contain the largest gap.

The Lean theorem multi_join_frequency_square proves the squared estimate using the input list of old gaps, the counts of deleted points per joined gap, their period/population identities and the exact join census. It proves the odd-product bound by induction for any selection of odd factors. The application to a specific wheel uses the standard product formula for its squarefree totient and the one-step census proved in DERIVATION.md. The formal theorem exposes those identities as assumptions.

Run `node frequency-census.mjs`. A direct traversal over each enlarged period independently counted 2,189 multiple-deletion gaps across 187 small squarefree transitions. All joins, multiple joins and removed points agreed with the cyclic formulas. Thirty-one of these small cases meet the stated prime-order assumptions, and all passed the squared bound. OrderedCollision.md provides an explicit positive example at q=71. The small cases do not estimate the asymptotic maximum in Erdős 687(i).
