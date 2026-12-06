# The first forced discrepancy for the eight geometric rows

Keep the signed geometric ratios of the height-two construction at weights 2 through 9, in order \(+,+,-,+,-,+,-,-\). Row 1 may be any normalized signing, including an aperiodic signing. A ternary product is possible through unshifted degree 43. It is impossible through degree 44. The original leading factor shifts these degrees to 52 and 53.

Let \(D(X)=\prod_{w=2}^9(1-s_wX^w)=\sum_{j=0}^{44}d_jX^j\), and write \(C_n\) for the output coefficient and \(a_n\) for the first row sign. The exact identity \(DC=A\) gives
\[
 C_n=a_n-\sum_{j=1}^{\min(n,44)}d_j C_{n-j}.
\]
Starting with \(a_0=C_0=1\), try both signs at each new index and retain every ternary prefix. Exactly one prefix survives degree 43. Its first-row signs including the constant are `++--++---++--+----++-++-++-+++++-+-+---+----`. The two extensions at degree 44 give output \(-4\) and \(-2\). The receipt contains the number surviving at every degree. The first checker independently expands each tried input prefix by eight geometric convolutions over BigInt.

There are also at least 19 coefficients of magnitude at least two in **every aligned interval of 10,080 consecutive degrees**, for these same eight rows and any normalized row 1. Specifically the intervals are \([10080j,10080j+10079]\) for all integers \(j\ge0\). Under a global height-two bound, each of the 19 has magnitude exactly two.

For the second assertion let \(p_n=C_n\bmod2\) in \(\{0,1\}\). It is the coefficient of \(\prod_{w=1}^9(1-X^w)^{-1}\) over \(\mathbf F_2\), independent of all signs. The checker computes the first two length-10,080 periods and verifies that they agree. The order-45 homogeneous recurrence from the denominator gives periodicity thereafter. If all coefficients on a proposed interval are ternary, the initial 44 values on that interval equal zero at the positions with \(p_n=0\) and have independently selectable signs at the positions with \(p_n=1\). The local verifier starts with every such sign pattern. It advances the displayed recurrence with both choices of \(a_n\), retaining the most recent 44 coefficients. It merges states only when those 44 coefficients agree. For the 19 disjoint intervals pinned in the checker, no state reaches the final coordinate. The same computation applies after translating by each full parity period. This gives a lower bound on the number of discrepancies, and leaves the optimal count an open finite optimization for periodic rows.
