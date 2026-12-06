# Short-edge sector of the 1–2 band exchange

Write \(p_n(a,b)\) for the permanent of the matrix having entries \(a\) at distances one, \(b\) at distance two, and zero elsewhere. Then \(p_n(2,1)\ge p_n(1,2)\) at every order, with equality precisely for \(n=0,1,4\).

Before matching row \(i\), retain the used columns in \(\{i-2,i-1,i,i+1\}\), always two bits. All earlier columns have been used. The initial and terminal masks are both 3, treating the two negative columns as used initially. An offset \(j=0,1,3,4\) in this window plus its immediate successor is allowed if its bit is free and the leftmost column gets used. Shift the updated mask right one bit. The weights are respectively \(b,a,a,b\). The complete list of (new mask, weight) transitions is
\[
\begin{array}{c|l}
3 &(5,a),(9,b)\\
5 &(3,a),(6,a),(10,b)\\
6 &(3,b)\\
9 &(5,a),(12,b)\\
10&(5,b)\\
12&(6,b).
\end{array}
\]
Starting and ending at 3 encodes exactly the bandwidth-two derangements. A first return either travels \(3,9,12,6,3\) or passes through 5. The entry to 5 is \(az(1+bz)\), loops through 10 have series \(b^2z^2\), and the exit by 3 or 6 is \(az(1+bz)\). Thus the first-return and unrestricted generating series are
\[
 I_{a,b}=b^4z^4+a^2z^2(1+bz)/(1-bz),\qquad
 \sum_{n\ge0}p_n(a,b)z^n=(1-I_{a,b})^{-1}.
\]

Take \(r=17/6\). The rational number \(I_{1,2}(1/r)\) is less than 1, so \(p_n(1,2)\le r^n\) follows by induction from the first-return recurrence. For the swapped case the sum of its terms of degrees 2 through 5 at \(z=1/r\) is greater than 1. After multiplication by \(17^5\) its excess is 47,503. Direct integer evaluation of the recurrence gives \(p_n(2,1)>r^n\) for \(53\le n\le57\). Induction using only the first five coefficients then gives this strict bound for every \(n\ge53\). For \(0\le n<53\) the same exact recurrence gives equality at 0, 1, 4 and strict inequality at all other indices. The verifier checks the rational comparisons, finite base and direct subset permanents through order 13.

In the original distance permanent this proves the comparison in the sector of derangements using zero edges longer than two. All sectors containing longer edges require further arguments.
