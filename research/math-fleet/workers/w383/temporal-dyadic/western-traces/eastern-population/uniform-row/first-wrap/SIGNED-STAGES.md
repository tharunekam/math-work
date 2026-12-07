# Signed first-wrap correction on the genuine singleton

Let b_j(t) be the right-front singleton state at spatial coordinate t−j. A positive even circumference n=2m has an exceptional first-wrap equality precisely when all b_(2i+1)(m+i) are zero for 0≤i<m. The correction in the registered signed-sum formula is the actual marked sign on that event and zero otherwise. Positive sign means black.

For arbitrary m and a depth K, put G_K(m)=1 if the odd tests with 0≤i<K are all white, and zero otherwise. Define

    S_K(m) = G_K(m) · sign(b_(2K)(m+K)).

The genuine exceptional correction at an even circumference is exactly S_m(m). Its sign also has the even-column formula

    S_K(m) = G_K(m) · (−1)^(sum from i=1 to K of b_(2i)(m−1+i)).

For m=0 interpret m−1+i as i−1. To verify the identity one step at a time, write r_i=b_(2i)(m+i). If the next odd test is white, the right-front Rule 30 recurrence gives r_(i+1)=b_(2i+2)(m+i) XOR r_i. The initial r_0 is the always-black rightmost singleton cell. This proves the formula by induction. The indicator for every odd first-wrap circumference is zero. Hence the exact signed correction in the registered H2 is the sum of S_m(m) over positive half-circumferences m below the appropriate cutoff.

Suppose column 2K is a joint record with old period P. Then b_(2K)(t+P) complements b_(2K)(t), while every odd test in G_K is P-periodic. The two lifts m and m+P of every old phase have S_K(m+P)=−S_K(m). Their integer contributions cancel exactly, including the pair of zero contributions when the old phase fails. This cancellation holds on every fixed arithmetic class modulo a power of two dividing P.

There are unboundedly many records. Every finite prefix is pure dyadically periodic by the triangular recursion, starting from the singleton. If all prefix periods were bounded, a single positive P would return the whole right-front word to its initial state. But at time P the leftmost black cell is at moving-right coordinate 2P, while its initial value there was white. If there are infinitely many odd records, the older unsigned phase bound halves at each such record, so the mean absolute value of S_K tends to zero as K tends to infinity. Otherwise there are infinitely many even records; along those K the signed means on every fixed dyadic residue class are eventually exactly zero. Thus, unconditionally, there exists a sequence of depths whose signed periodic distributions tend to zero on each fixed dyadic residue class. Finite linear combinations and boundedness by one extend this to continuous test functions of a dyadic phase.

This statement takes a whole period for each fixed depth K. The physical signed correction uses the changing depth K=m, where the preceding mean argument supplies no interchange of limits. As an illustration of that gap, the periodic functions f_K(m)=(−1) to the Kth binary digit of m have vanishing means on every fixed dyadic class for large K, while f_m(m)=1 for every positive m. No convergence of the actual single-seed center or raw ring diagonal is inferred.

An executable check compares the two halves point-by-point at eight concrete even record depths. For K=27, P=2²¹, the 4,194,304 phases have two positive terms, two negative terms, and 4,194,300 zero terms. A separate test constructed 1,280 test instances by varying even coordinates of an arbitrary finite right-bounded starting row with a black rightmost site and then setting its odd coordinates to force the required ray white. The terminal signs agree in all cases (649 positive and 631 negative). These finite test rows validate the general recurrence and are separate from the singleton observations. The new Lean declarations in SignedStages.lean await the pinned kernel.

The prior source for right-front record dynamics is Eric Rowland, “Local Nested Structure in Rule 30”, https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf.
