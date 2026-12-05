# Cyclic Sidon spacing at mean 250,000

Let a cyclic Sidon set have $k>9$ marks in `ZMod M`, with $M\le k^2$ and $M\ge250000k$. The ten-point transport argument yields a cyclic gap $d$ satisfying

$$
15001M<10000kd.
$$

The new hypothesis makes the smoothing half-width $k/(2M)\le H=1/500000$. Keep $c=7/12$, $\delta=1/10000$, and $e=\delta+H=51/500000$.

For $0\le\alpha\le e$, take $W_1\le2e$. For $2\le j\le9$, write $b_j=j+1/2-c$ and use the upper bound

$$
W_j\le 2\left(e+\sum_{s=2}^j\frac{cs\alpha}{s/2-H}
+b_j\left(\frac{e-\alpha}{c-1/2-e}-e+
\sum_{s=2}^j\frac{s\alpha}{s/2-H-c}\right)\right).
$$

Here $e<c-1/2$, $1-H>c$, and $9(3/2+\delta)+H<16$, so the original support and sign proofs apply. The common-parameter upper bound for the weighted sum is affine in $\alpha$. The existing nine rational square-root majorants give weighted endpoint values $15.208844099501\ldots$ and $15.213938806342\ldots$. Both are below $760697/50000$. With $t=8\pi/3\le176/21$, $\sqrt3\ge433/250$, and total autocorrelation weight 1699, the score is at most

$$
446-2\frac{433/250}{176/21}\,1699+2\frac{176}{21}\frac{760697}{50000}
=-\frac{2001413}{1650000}<0.
$$

This contradicts the nonnegative smoothed Gram score under the assumption that every normalized gap is at most $1.5001$.

The file `spacing-250000.patch` changes four Lean files relative to the exact Git blobs in `source-manifest.json`. It adjusts the one-gap assumption, the common support estimates, the terminal numerical cap, and the conversion to the integer threshold. Applying this overlay in a second proof-source directory preserves the existing ten-million argument. Both versions use the same module names and pinned imports. `SingerEffectiveArithmetic.lean` can be checked independently after `SingerLagExact.lean`.

Run `python3 verify_effective_spacing.py --baseline PATH`, where PATH contains the four baseline Lean sources in the manifest. The replay applies and reverse-checks the patch in a temporary Git repository, verifies each source hash, evaluates all nine square margins and both exact endpoint sums, and writes the exact signed score to standard output. `replay.json` records the successful native run. The Lean overlay and its arithmetic module await kernel verification.
