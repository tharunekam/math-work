# Unrestricted minimum of the path distance-band permanent from order 1500

For every \(n\ge1500\), let \(A_{ij}=f(|i-j|)\), where \(f(0)=0\) and \(f\) permutes the \(n-1\) positive distances, and let \(D_{ij}=|i-j|\). Put \(q=n^{-2}\sum_{d=1}^{n-1}(f(d)-d)^2\). Then
\[
 \log(\operatorname{per} A/\operatorname{per}D)\ \ge\ q/256.
\]
Equality of the two matrices holds at \(q=0\). Every nonidentity permutation has strictly larger permanent.

Three results cover the range of \(q\). For \(0<q\le .065\), the second line of the rational integration ledger in cutoff-2000.md applies from order 1400, and cutoff-3000.md handles larger orders directly. For \(.065\le q\le .182\), natural-profile/perturbed-cycle-comparison.md applies from order 1500. For \(q\ge .176\), the order-1500 static scale ladder in capacity-displacement-018.js applies. The intervals overlap.

I repeated the perturbed comparison from the original profile array. Its 117 rational cells reproduced the archived receipt exactly. The least lower bound on the normalized comparison is 1.2183121 and the natural permanent factor is at most 1.210013. The middle case uses inclusion–exclusion for two index partitions, keeping the nonnegative cycle terms, and bounds the remaining degrees by a covariance that dominates the signed Toeplitz perturbation.

At this checkpoint the finite certificates cover every dimension through 20. The unrestricted comparison for the remaining dimensions 21 through 1499 and a kernel derivation of the complete registered Lean statement remain open.
