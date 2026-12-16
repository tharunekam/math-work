# Optimal prime volumes for the one-bit height bound

For a nonnegative binary volume sequence V, the cost of going from a completed height k to its next cutoff contributes V(k+1)−V(k)+k, up to logarithmic marker costs. Applying the existing two-bit height barrier to 2V shows that every coefficient smaller than 2√2 fails at arbitrarily late stages.

Choose one prime q_j in each Bertrand interval (2^(j+1), 2^(j+2)]. These primes are pairwise coprime. For V(k)=floor(log₂(product of the first k primes)), the increment is between k+1 and k+2. Summing yields k(k+1) ≤ 2V(k) ≤ k(k+3). In particular, at every nonnegative height the envelope lies within two bits of 2√2 times √V(k). This gives an explicit attainable optimal schedule for this cost.

The Sidon deletion and counting estimates for the earlier prime sequence use its larger coordinate intervals. Transferring those estimates to this sequence is a separate theorem. In particular the current all-cutoff candidate still has coefficient 3(√2−1).
