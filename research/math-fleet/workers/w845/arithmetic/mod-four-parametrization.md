# Exact parametrization of the nine-row solutions modulo four

Let \(p(n)\) be the parity of the number of partitions of \(n\) using parts one through nine. Fix all eight dense sign rows of weights two through nine, with constant terms one, and let \(Q\) be their product. For every \(n\) with \(p(n)=1\), choose an output sign \(c_n\). Set \(c_0=1\) and set \(c_n=0\) when \(p(n)=0\).

There is exactly one first row \(a_n\in\{-1,1\}\), with \(a_0=1\), for which the nine-row product has coefficient congruent to \(c_n\) modulo four at every degree. This applies to finite horizons and to infinite series.

Indeed, the coefficient of degree \(n\) is \(a_n+\sum_{i<n}a_i Q_{n-i}\). Every sign is odd, and \(Q\bmod2\) is the unsigned eight-row product. Therefore \(c_n-\sum_{i<n}a_i Q_{n-i}\) is odd. Its residue modulo four has exactly one representative in \(\{-1,1\}\). Choosing it determines the next sign, preserves every earlier coefficient, and proves uniqueness recursively. Conversely a signing whose output is flat modulo four determines one of the specified \(c_n\) at each degree. The residues \(0,1,-1\) are pairwise distinct modulo four.

With the symmetry \(a_1=1\), there are exactly
\[
2^{\sum_{k=2}^{9}\lfloor N/k\rfloor+\sum_{n=2}^{N}p(n)}
\]
normalized modular signings through every horizon \(N\ge1\). Degree one forces \(c_1=1\). Omitting that normalization doubles the count.

The executable inverse parameter map rechecks all finite outputs against the independent nine-factor integer product. Its complete degree-six enumeration recovers 4,096 distinct normalized modular signings, of which 634 are flat over the integers. At degree137 the exponent in the modular count is 313. These calculations and the full parametrization concern modulus four. The infinite integer-flatness question remains open.

The separate Lean candidate states the triangular convolution step for all degrees. Its source still awaits compiler validation. The existing finite131 and parity requests retain their positions in the hosted checker queue.
