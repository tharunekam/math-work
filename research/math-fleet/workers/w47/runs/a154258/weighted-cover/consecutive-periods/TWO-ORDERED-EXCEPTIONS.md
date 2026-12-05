# Ordered choices in overlapping high-digit coordinates

For a finite Fibonacci-shift cover with exactly two exceptional normalized periods and an unrestricted regular background, the 5,154 candidate order pairs in TWO-EXCEPTION-CENSUS.md reduce to 3,096 by allocating regular surviving mass between coarse and fine digits. Thus
\[
 \min(d_1,d_2)\le1\,680,\qquad \max(d_1,d_2)\le2\,764\,800 .
\]
If 7 is present the respective maxima are 1,680 and 60,480 across 609 candidate pairs. Without 7 they are 1,440 and 2,764,800 across 2,487 pairs. These are necessary conditions; the list includes unverified candidate order pairs.

## A split between the two exceptionally forbidden values

Orient the candidates by calling the exception to be handled last \(A\), and the other \(B\). Let \(U\) be any nonempty subset of primary coordinates where \(A\) has more ordinary digits than \(B\), and let \(V\) be any nonempty subset of coordinates. Write \(s_q\) for the certified lower regular surviving fraction and \(\rho_J=\prod_{q\in J}s_q\). Work on a mod-six phase with dyadic survival at least the parity mean; all odd-coordinate lower bounds hold on every such phase.

At each \(q\in U\), fix the coarse digits required by \(B\) and allow higher digits to vary. For odd \(q\), fix both indices modulo the smaller \(q\)-power. For binary, if \(B\)'s ordinary binary size is \(2^b\), its squared-coordinate size is \(2^{\max(b-1,0)}\); fixing this shorter prefix in the squared index suffices. The ordinary Binet variables for \(A\) now have order \(H_A=\prod_{q\in U}q^{e_{A,q}-e_{B,q}}\). Its squared variables have the same order except when \(2\in U\) and \(B\) has binary ordinary exponent zero, in which case the squared order is half as large. The geometric cost \(c_A\) is the previously proved equal-order or order-ratio-two uniform upper bound, including the actual characteristic lower bound from the candidate normalized order. The other cost \(c_B\) uses all available \(B\)-digits at \(V\) before the final high-digit choice.

Temporarily erase the entire surviving portion of every coarse fiber at \(q\in U\) whose conditional surviving fraction is at most \(b_q\). Its absolute lost mass is at most \(b_q\). Outside \(V\) this retains some regular coarse choice whenever \(b_q<s_q\). Within \(V\), the trimmed regular coordinate has surviving mass at least \(s_q-b_q\). First choose regular coordinates to escape \(B\) on \(V\). After fixing this choice, vary \(A\)'s high digits on \(U\) within the retained coarse fibers; this cannot change \(B\)'s forbidden value. Since regular sets at independent primary coordinates form a product, these two choices succeed if
\[
 c_A<\prod_{q\in U}b_q,\qquad
 c_B<\prod_{q\in V\setminus U}s_q\prod_{q\in V\cap U}(s_q-b_q).
\]
On \(U\setminus V\) use \(b_q\) arbitrarily close to \(s_q\). On the \(m=|U\cap V|\) common coordinates take \(b_q=t s_q\) with \(0<t<1\). The sufficient conditions are \(c_A/\rho_U<t^m\) and \(c_B/\rho_V<(1-t)^m\). If \(m=0\), each cost simply has to be below its respective regular mass. The program tests \(t\) on a rational grid of denominator 65,536, locating its first possible value by binary search and comparing integer powers. Using a finite grid can only miss an exclusion.

There is a second choice: first use the true one-exception theorem for \(B\) on the trimmed regular family. The prior robustness theorem tolerates a loss in any one of the old \(2,3,5,7\) coordinate bounds. All newly gained margins in the other coordinates can simultaneously be spent without lowering their guaranteed fractions below their old proven values. The surviving coarse choices are independent. If \(c_A\) is less than the product of these available budgets on \(U\), the same high-digit step excludes coverage. The code tests each choice of the single robustness coordinate; every approximate conversion of a published numerator is made conservatively.

## Finite enumeration

The paired test is applied in both orientations to every candidate in the preceding complete inventory. The robust-trimming test excludes 453 pairs, and the split-probability test excludes another 1,605 in the stated code order. Their complete complement of 3,096 pairs is recorded in the companion receipt. Run `node two-ordered-exceptions.mjs two-exception-census.json at-least-two-exceptional.json exceptional-periods-refined.json doubled-prime-power-towers.json`. All upper capacities and overlap inequalities are checked by integer arithmetic.
