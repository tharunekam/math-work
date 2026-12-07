# The best unrestricted order from Spencer's condition

For k≥248 the nonempty set of integers satisfying Spencer's symmetric local-lemma inequality has a maximum M(k). The exact dyadic cutoff and the monotonicity of the binomial coefficient in its upper argument give
\[
k\,2^{\lfloor k/2\rfloor-1}\le M(k)<k\,2^{\lfloor k/2\rfloor}.
\]
Consequently \(M(k)^{1/k}\to\sqrt2\). Taking logarithms divides the discrepancy between \(\log M(k)\) and \(k\log(2)/2\) by k, leaving an error bounded in absolute value by \(2\log(2)/k+\log(k)/k\). This describes all initially feasible integer orders for the displayed Spencer test, including those outside the dyadic sample.

The general existence of a limiting value for the actual diagonal Ramsey numbers is a different statement: Spencer's theorem supplies the lower estimate \(M(k)<R(k,k)\), and an upper bound on feasible applications of the method gives no upper bound on \(R(k,k)\). The two Lean sources RamseySpencerOrders and RamseySpencerRootLimit implement the finite optimization and limit proof; their strict stock checks are pending.
