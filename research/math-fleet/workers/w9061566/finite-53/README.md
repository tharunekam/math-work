# A finite certificate excluding a 53-point lower prefix

Let T be a subset of the integers from 0 through 328. Assume T+T covers that interval. If T has 53 members, some ordered sum of two members has at least eight representations. The checked 54-and-above certificate and this separate size-53 argument together give an upper bound of 52 under cap seven. This packet concerns the top cardinality in the registered 44–53 band.

The new size-53 calculation uses an exact integer dual certificate. A Python verifier reads the integer data and checks the strict contradiction. The pinned Lean kernel has separately checked the general inequality for the integer spectral rows. A full Lean proof of the size-53 calculation is still in development. The earlier 54–63 proof has its own accepted upstream checker receipt in PR #220832.

## The variables for an actual set

Write k=53, x_a=1 when a belongs to T, and let R_s count ordered representations of s. For every h from 1 to 328, let d_h count ordered pairs (a,a+h) in T. Let e_h=d_h². At each site s, the variable p_(s,r) equals 1 precisely when R_s=r, and is zero otherwise. The file lists only values compatible with cap seven, positivity for s≤328, the two edge bounds, and parity. Coverage forces 0 and 1 into T. Consequently R_0=1, R_1=2, and R_2 is odd. For an odd s the count R_s is even. For an even s it is odd exactly when s/2 belongs to T.

For actual indicators, the integer objective is

    −Σ_s Σ_r r² p_(s,r) + 2 Σ_h e_h  =  −k².

To see this, count a+b=c+d by the signed difference a−c=d−b. The zero difference has multiplicity k and each nonzero absolute difference has two signs.

## Valid rows

The cardinality equations sum the membership indicators to k, the site indicators to one at each site, and the odd indicators at 2a to x_a. Summing representations gives ΣR_s=k² and Σd_h=k(k−1)/2. An ordered pair has odd sum exactly when its difference is odd, giving Σ_(s odd)R_s=2Σ_(h odd)d_h.

Summing a+b over T² gives Σ_s s R_s=2kΣ_a a x_a. Summing (a+b)²+(a−b)²=2a²+2b² gives Σ_s s²R_s+2Σ_h h²d_h=4kΣ_a a² x_a.

A fixed-membership row counts all ordered pairs touching the compulsory members 0 or 1, with their actual order multiplicities. Other pair rows use the facts x_a x_b≥x_a+x_b−1 and x_a x_b≤x_a,x_b. A bit mask selects valid terms separately for each pair with a given sum or difference. A diagonal contributes x_a. For integral d_h, the tangent row e_h≥(2j+1)d_h−j(j+1) follows from (d_h−j)(d_h−j−1)≥0.

The original five-coordinate rows use the checked bound

    F_a·F_b ≤ W_|a−b|−t−L_(a+b)+δ.

Summing and completing a square against the integer vector stored with the row gives

    Σ_s L_s R_s − 2Σ_h W_h d_h + 2Σ_a (F_a·c)x_a
       ≤ W_0 k − (t−δ)k² + c·c.

Each new one-coordinate row stores integer tables A, C, V. The verifier computes the least nonnegative δ for which every pair satisfies 2A_a A_b ≤ C_(a+b)+V_|a−b|+δ. For each integer center y, summing and applying 2(Σ A_a x_a−y)²≥0 gives

    −Σ_s C_s R_s − 2Σ_h V_h d_h + 4yΣ_a A_a x_a
      ≤ V_0 k + 2y² + δ k².

The table keys record how the search selected trial vectors. Verification uses only the stored integers. It does not evaluate sine or cosine.

## Dual verification

Multiply equality rows by their signed integer multipliers. Multiply upper-bound rows by nonpositive integer multipliers to obtain lower bounds. Subtract the resulting linear form from the integer objective times Q=10²⁶. For each residual coefficient, take its least contribution on the variable's stated interval. The intervals are [0,1] for indicators, [0,min(k,329−h)] for d_h and the squared interval for e_h. The two forced membership indicators are fixed at 1.

This gives an objective lower bound strictly greater than −53². The numerator of the excess over −53² is 390956721238821837829422176, with denominator 10²⁶. All 24 new spectral tables and the original five-coordinate table are checked on each of the 54,285 unordered pairs.

## Replay

Run `python3 exact.py certificate53.json.gz` in this directory. Python's standard library suffices. For discovery, `relax.py` uses SciPy and NumPy. Use its `--output` option to emit a new certificate. The saved certificate is sufficient to reproduce the mathematical result.
