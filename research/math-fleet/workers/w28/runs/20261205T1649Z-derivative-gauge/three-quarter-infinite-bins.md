# Enclosures for the full totient distribution near three quarters

Take integer \(H\ge8\), \(Q\ge H\), and \(I_j=[3/4+j/(16H),3/4+(j+1)/(16H))\), \(-4\le j<4\). This calculation bounds the probability that the infinite ordinary Euler product \(X\) belongs to \(I_j\). Both 2 and 3 must be absent. Conditional on this event of probability \(1/3\), the negative logarithm is \(Y_Q+T_Q\), the sum of the finite prefix and the independent tail over primes larger than \(Q\).

The finite prefix uses the integer CDF method in three-quarter-lattice-cdf.md. For each window in log coordinates \((a,b]\), when \(T_Q\) belongs to \([t_i,t_{i+1}]\), the full conditional bin mass is between the prefix masses of \((a-t_i,b-t_{i+1}]\) and \((a-t_{i+1},b-t_i]\). Take zero for an empty inner interval. The program subtracts the two correct directed endpoint CDF bounds and includes the mark-count and rounding allowances.

Set \(A=Q\sum_{p>Q}1/[p(p-1)]\). For integer \(Q\) one has \(0\le Q\log(p/(p-1))\le Q/(p-1)\le1\). The chord bound for the exponential and independence imply, for every \(s\ge0\),
\[
 \log\mathbb E e^{sQT_Q}\le A(e^s-1),\qquad
 \mathbb E(QT_Q)\le A .
\]
The upper enclosure for \(A\) sums the actual primes through \(128Q\), rounding upward, and adds \(1/128\) by summing \(Q/[k(k-1)]\) over all larger integers. The derivation applies equally when the prime tail is stopped at any later point.

Partition the possible tail into intervals of width \(1/(8Q)\) through \(10/Q\); for the last unbounded interval use mass bounds zero and one. At each left endpoint \(t_i>0\), upper-bound \(\Pr(T_Q\ge t_i)\) by the minimum of the first-moment bound and five exponential bounds, \(s=1,\ldots,5\). All are rounded upward using integer arithmetic. In particular \(e^s\le(2719/1000)^s\), and the positive 40-term Taylor sum for \(e^v\), evaluated with downward rounding, gives an upper bound for \(e^{-v}\) by its reciprocal.

Take the running minimum of the per-interval lower bounds and the running maximum of the upper bounds. Consecutive increments of the former are nonpositive and those of the latter nonnegative. Integrating the corresponding step functions expresses their averages as the initial bounds plus increments times survival probabilities. Using the computed upper survival bound gives the indicated lower and upper bounds in the correct directions. Finally multiply by \(1/3\) to return unconditional probabilities. Every returned pair is an integer over the common denominator \(3\cdot2^{44}\cdot2^{40}\). The reported slope normalizer is \(16H\).

The supplementary regression uses exact meet-in-the-middle masses at 36 combinations of window scale, prefix cutoff and extended finite tail, verifying all 288 inequalities. These finite checks supplement the tail argument. A finite set of enclosed slopes gives information about the corresponding scales; the limiting derivative in Erdős 50 is undetermined.

Run `node three-quarter-infinite-bins.js H Q RESOLUTION K` with both JS files in the same directory.
