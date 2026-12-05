# The exact extremum for global unique sink orientations

Orient retained edges of \(Q_n\) from even to odd and missing edges from odd to even. Say that a graph is in the unique sink class if this orientation has exactly one sink on every face, including the full cube. All such graphs are square-free: a full square has both odd corners as sinks. Let \(p\) be the fraction of cube edges retained. For every \(n\ge1\),
\[
 \max p=\frac12+2^{-n}{n-1\choose\lfloor(n-1)/2\rfloor}.
\]
The maximum is over the unique sink class. It has signed mean degree asymptotic to \(\sqrt{2n/\pi}\). The unrestricted square-free extremum remains open asymptotically.

The upper bound in *local_sink_bounds.md* follows from uniformity of the outmap \(O(x)\) for uniform \(x\). If \(x\) is even, \(d(x)=|O(x)|\), and if \(x\) is odd, \(d(x)=n-|O(x)|\). Thus \(2\mathbb E d-n\le\mathbb E|2|O|-n|\), the absolute first moment of a fair binomial signed sum. Equality is equivalent to \(2d(x)\ge n\) at every vertex. We construct an orientation meeting this pointwise condition.

## A circular parenthesis map in odd dimension

Let \(n\) be odd. Number positions cyclically and regard \(y\in\{0,1\}^n\) as a circular word with 1 an opening and 0 a closing parenthesis. Set \(M_j(y)=1\) if the walk beginning at \(j\) takes an opening step and returns to its starting level before it completes the lap. A return occurs after an even number of steps, so at most \(n-1\) letters are used. Define
\[
 F_i(y)=y_i\mathbin{\mathrm{xor}} M_{i+1}(y).
\]
The mark after \(i\) is independent of the bit at \(i\).

Write \(w=|y|\). If \(w<n/2\), every opening returns before the lap ends, so \(M_j=y_j\). If \(w>n/2\), define \(c_i\) as the maximum of zero and all forward prefix sums of \(1-2y_j\) starting at \(i\) on the periodic word. The drift is negative, so the maximum is finite and achieved within one lap. Then
\[
 c_i=\max(0,c_{i+1}+1-2y_i),\qquad M_i=y_i\,\mathbf1_{\{c_{i+1}>0\}}.
\]
Indeed a starting opening returns precisely when some subsequent prefix gains one more closing than opening. Any first return in this case occurs within one lap: a full lap has negative closing surplus, so discarding full laps from the subsequent prefix only increases its surplus; a first return has even length. Equivalently, summing the recurrence \(c_i-c_{i+1}=1-y_i-M_i\) gives \(\sum M_i=n-w\). For either majority,
\[
 \sum_i M_i=\min(w,n-w),\qquad |F(y)|\pmod 2=\mathbf1_{\{w>n/2\}} .
\]

## Separation on every face

We prove that for any \(y\ne y'\), some differing coordinate \(i\) has \(F_i(y)\ne F_i(y')\). Suppose otherwise. At every differing coordinate prescribe their common output \(F_i\), and at every other coordinate freeze their common bit \(y_i\). We will show that these prescriptions have at most one solution.

For a majority-opening word, encode the state just before reading \(i\) backwards by \(z_{i+1}\), where \(z_j=c_j\) if \(M_j=0\) and \(z_j=-c_j-1\) if \(M_j=1\). Put \(T(z)=z+1\), \(R(z)=-z\). The update from \(z_{i+1}\) to \(z_i\) is completely determined by the prescription:
\[
\begin{array}{c|cccc}
\text{prescription} & F_i=0 & F_i=1 & y_i=0 & y_i=1\\
\hline
\text{update} & T & R & \max(T,R) & \min(T,R).
\end{array}
\]
For example a frozen zero increases \(c\) by one and produces a nonnegative state, while a frozen one produces state \(-c\), also when \(c=0\). For a prescribed output \(F_i\), the current sign gives \(M_{i+1}\), hence determines \(y_i\).

All four maps are nonexpansive on the integer line. If there were two different periodic finite trajectories, their distance would stay constant at every step. At either folded map, distinct inputs on opposite sides of the crossing \(-1/2\) have strictly smaller distance after folding. Thus at each step the same affine isometry, either \(T\) or \(R\), acts on both states. A full lap fixes two distinct integers, so its isometry must be the identity. This would require an even number of reflections. Since \(n\) is odd there would be an odd number of translations, and the final translation offset, a sum of an odd number of signs, would be odd. This is impossible. Coinciding state trajectories determine the same word under the prescriptions.

For a minority-opening solution, \(M_i=y_i\). Start with the sign representing its prescribed mark and queue length greater than \(n\). Reading the given word backwards never empties the queue during the first lap. The four update rules follow this very word: every opening is matched, and the sign marks the current bit. After a lap the queue gains \(n-2w>0\), with starting sign restored. Iteration gives an unbounded orbit of the same full-lap map. This excludes a concurrent finite periodic solution, since iterating a nonexpansive map with a fixed point keeps every orbit bounded. Finally two minority-opening solutions would satisfy \(F_i=y_i\mathbin{\mathrm{xor}}y_{i+1}\). A difference at any position then forces a difference at its successor by the common output there. They would be complementary words and could not both be minorities. This proves separation.

Separation implies that \(F\) is a bijection and gives the same separation property for \(F^{-1}\), by symmetry of the statement in inputs and outputs. For any fixed face, separation makes the restricted projected output injective, hence bijective. In particular the all-zero projected output occurs once. In dimension one it also ensures consistency across the endpoints of every edge. This is the standard outmap characterization of unique sink orientations. [Szabó and Welzl](https://page.mi.fu-berlin.de/szabo/PDF/uso.pdf)

Now define \(O(x)=F^{-1}(x\mathbin{\mathrm{xor}}e_1)\). Translating inputs preserves separation. If \(x\) is even then the parity of \(F(O(x))\) is odd, so \(|O(x)|>n/2\). For odd \(x\), \(|O(x)|<n/2\). In both cases \(d(x)>n/2\), proving equality.

## Even dimensions

From the odd-dimensional graph keep the same old edge set in each of the two facets and direct every new edge from the lower to the upper facet. The two old outmaps on these facets are \(O\) and its bitwise complement; each is a unique sink orientation. Any two vertices in different facets are separated by the new axis. A new rung is retained exactly above an even old vertex. The new signed degree differs from the old signed degree by one in absolute value, so it is nonnegative. This attains the bound in the next even dimension too. Equivalently the expected absolute independent-sign sum is the same in dimensions \(n\) and \(n+1\) for odd \(n\), by conditioning on its nonzero value before the final sign is added.
