# Rescaling the three-cube certificate

The same nine tests yield a slightly smaller asymptotic constant when every Gram entry is multiplied by the positive rational `4000/4013`. Exhausting the 4,096 labeled masks gives the following maximum sums of the unscaled Gram values over the twelve ambient edges for each retained edge count.

| Edges | Largest Gram sum |
| --- | --- |
| 0 | 74400 |
| 1 | 50136 |
| 2 | 41694 |
| 3 | 41472 |
| 4 | 30888 |
| 5 | 24008 |
| 6 | 14326 |
| 7 | 4315 |
| 8 | -5840 |
| 9 | -15750 |

For a cube with `k` retained edges and Gram sum `g`, the reweighted local score is `k/12 + (4000/4013)g/120000`. At edge counts seven and nine the displayed maxima give the same score, `9939/16052`, and every other row gives a smaller value. The seven-edge row has positive slope as the multiplier increases and the nine-edge row has negative slope, so this is optimal over nonnegative multipliers for these fixed Gram matrices. Applying the without-replacement estimate and the frame double count in `q3-soundness.md` gives

\[
\rho(H) \le \frac{9939}{16052} + \frac{4000}{4013}\frac{5943}{5000(n-2)} \quad (n\ge3).
\]

Run `python3 rescale_q3.py` alongside `verify_q3.py` and `q3_certificate.json`. This rational rescaling is supported by the Python integer enumeration and the written argument. The original Lean local certificate uses the unscaled tests. The remaining asymptotic gap from one half is greater than 0.119.
