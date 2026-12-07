# Exact widths for specified idempotent shifts

All lengths here count the integer slots m+1 through m+H, where m²≡m modulo Q_n=lcm(1,…,n). The companion note IdempotentMatching.md proves a superlinear lower bound and a near-linear upper bound for the worst width in this class.

At every n from 2 through 36, and separately at n=42 and n=48, exhaustive enumeration of all 2^π(n) idempotent residues gives worst width exactly 2n−2. The lower bound holds in general: select the residue 1 for every prime-power component belonging to n, and 0 for every component belonging to n−1. For n≥3, the rows n−1 and n both have just the position n−1 in the window 1,…,2n−3. The same count works for n=2 with its one-slot window. The CRT classes in the enumeration are all distinct. For n≤9 the program also compares their complete set against brute force modulo Q_n. The output records the attaining residue at every tested cutoff.

At n=252 the pattern fails. Let m be 1 on the maximal powers of primes 2,3,11,47 in Q_252 and 0 on every other maximal prime power. For this specific shift the first matching of all 252 rows occurs at exactly 525 slots, compared with 2n−2=502. In 524 slots the following 19 rows have only 18 available positions.

- Rows: 105, 120, 144, 168, 175, 176, 180, 200, 204, 208, 210, 216, 220, 225, 228, 235, 240, 250, 252
- Positions: 35, 95, 119, 125, 140, 143, 175, 215, 245, 287, 323, 335, 350, 351, 375, 395, 431, 455

The script constructs the least nonnegative m by CRT, confirms its idempotence by integer arithmetic, and recomputes every listed position by ordinary division. At 525 it constructs an explicit injective assignment and checks all 252 divisibility and range conditions. This establishes the width for the specified shift. The maximum over idempotents at 252 is at least 525.

Reproduce the small exhaustive table with `node idempotent_widths.js` and the order-252 certificate with `python3 check_idempotent_252.py`. Their complete outputs are idempotent-widths.json and idempotent-252.json, respectively. The true width for a single shift at n=252 and the complete maximum only at the explicitly enumerated cutoffs are computational results.
