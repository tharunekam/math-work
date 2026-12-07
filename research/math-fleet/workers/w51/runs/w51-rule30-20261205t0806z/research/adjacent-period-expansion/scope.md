# Counting finite western rows across all periodic drivers

Hee-San’s accepted reduction R2 uses a western half-row driven by a periodic binary word. At a black time its witness is equality between the western boundary bit and the following driver bit. This study counts distinct initial rows on which every nonzero driver of period p has a witness before age mp. It gives bounds and formulas for finite windows of the registered H1 and H2 conditions.

Write x = 2^m. The previous W51 isolated-word census counts exactly (x−1)^p rows that meet every isolated driver. Let G be the number meeting every nonzero driver, and let E = (x−1)^p−G. Each counted initial row has mp sites. The physical updates on this cone allow arbitrary initial bits beyond its endpoint.

## A single adjacent pair

Fix a rotated driver with exactly two consecutive black phases r and r+1 modulo p, with p≥3. Exactly (x−1)^(p−2) rows meet all isolated words while this driver survives. For the sole endpoint m=1 and r=p−1 the count is zero. The formula also covers m=0, when the displayed power is zero.

Until the first adjacent pair begins, all earlier isolated pulses are masked by a black western boundary on any surviving trajectory. At the first adjacent input the western bit must be white. That guarded input flips the next boundary observation relative to the zero wall. The adjacent driver next needs a black western bit, so the zero wall sees a second white bit. This works at a cyclic cut where the driver also sent an isolated pulse at time zero.

At each marked time the encoder runs the adjacent driver’s physical experiment. At every unmarked time it runs the autonomous zero-wall experiment from the very same initial row. Such mixed observations form a bijection by first-discrepancy propagation. The two marked columns of this table are fixed, and each unmarked m-bit column is arbitrary except for its all-black word. In the exceptional one-period cut, the only row clearing all isolated phases has white site zero. Its wrapping adjacent driver already witnesses at age zero.

## All nonzero drivers

Two distinct adjacent-pair drivers cover at least three phases. Their common surviving initial rows inject into at most p−3 free temporal columns, giving at most x^(p−3) choices. Summing the p single-word counts and charging any duplicate to two ordered drivers gives

    p(x−1)^(p−2) ≤ E + p(p−1)x^(p−3).

The earlier W51 adjacent-word ticket argument gives E ≤ p(x+1)^(p−2). The new two-sided bounds identify p as the leading coefficient of E. Uniformly for x≥2p,

    |G + p x^(p−2) − (x−1)^p| ≤ 2p² x^(p−3).

Thus the normalized first correction −p/x² has a quantitative error at most 2p²/x³, also when p grows. For every fixed p≥3, the first three powers of the full joint count have coefficients 1, −p and choose(p,2)−p. The Lean statement gives explicit natural-number inequalities for both signs of the error, avoiding signed or floating-point approximations.

## Executable checks

The rotated audit checks 12,552,001 width-bounded initial rows in 93,015,799 rotated tests, including all nine single-period wrapping endpoints and all empty horizons. A second executable independently evolves every nonzero driver in 16 parameter regimes up to period nine, using 819,233,380 packed physical cell updates over 2,062,144 rows. Every inequality and all tested overlaps pass. Both scripts retain period-specific counts and reproducible digests. W402 independently checked 17 scalar regimes through 15 input sites. Its later triangular enumerations are recorded separately.

The cardinalities describe finite sets, and the all-time R2 obligations and the full singleton-center conjecture remain open.
