# The classical exponent-pair route to a five-eighths prime gap

Montgomery and Vaughan, *Multiplicative Number Theory II*, Theorem 17.20 and Corollary 17.21, derive a critical-line estimate with exponent $27/164$ and one logarithm. Their proof uses the complementary exponent pairs $(11/82,57/82)$ and $(8/41,26/41)$. [Original chapter, section 17.3](https://public.websites.umich.edu/hlm/math775/ch17.pdf)

For $1\le t$ and $0<P\le 2t^2$, divide a dyadic exponential sum by $\sqrt P$. The main term of the first estimate is $t^{11/82}P^{5/82}$, while the second is $t^{8/41}P^{-5/82}$. Apply the first below $P=\sqrt t$ and the second above it. Both meet at $t^{27/164}$. The remaining inverse-frequency term $\sqrt P/t$ is bounded by two throughout the Euler–Maclaurin truncation. The Lean source combines the two estimates with potentially different constants and gives a single uniform constant.

This isolates the analytic input for the original logarithmic phase. The actual exponential-sum inequalities, with the van der Corput A and B processes, remain research obligations. The finite algebra of exponent-pair operations can be verified by starting at $(0,1)$ and applying B, A, A, A, B, A to obtain $(11/82,57/82)$. Applying B once more gives its complementary pair.

Adding the positive exponent loss $3/8200$ absorbs the logarithm into $t^{33/200}$. The corresponding mean-square calculation requires density coefficient $133/50$, and the registered five-eighths window retains the strictly positive slack $1/400$. The sharper $4/25$ critical-line condition from the previous worker checkpoint is independent of this classical bound. The present source proves the normalized two-pair arithmetic only; the ordinary kernel is pending.
