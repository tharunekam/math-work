# Fractional prices for singleton residual capacities

Let A have \(k\ge2\) generic marked active rows, and let \(B\) be the mass of the opposite part at the stationary limiting minimum. Then
\[
 B\le {9k+2\over11}.
\]
If every B singleton signature weighs at most \(3/4\), the sharper bound \(B\le9k/11\) holds. The estimate applies independently in either part; it uses no bound on the number of opposite marked or unmarked vertices.

Write \(s_i\) for the weight of the B singleton on row i, taking zero if absent, and \(K=3Z_B/4<1/4\). Every nonsingleton signature T contains distinct indices i,j with \(s_i s_j\le K\). If any singleton in T is absent, pair that zero with another index. Otherwise the zero-signature direction \(\sum_{i\in T}e_{\{i\}}-e_T\) at a smooth perturbed minimum forces a selected pair among its singleton vertices, by positivity of the selected quadratic form on the incidence kernel. The product of that pair is at most K at the stationary limit. This argument sharpens the heavy-subset implication in ACTIVE_COUNT_CAPACITY.md to the two smallest weights in each individual T.

Choose any nonnegative row prices \(f_i\) satisfying \(f_i+f_j\ge1\) for every distinct pair with \(s_i s_j\le K\). Every nonsingleton is then charged at least once by its incident rows. Summing its weight against these prices, using the residual outgoing capacity \(1-s_i\) on each marked row, gives
\[
 B\le\sum_i\bigl[s_i+f_i(1-s_i)\bigr].
\]
It suffices to impose the pair constraints only on the rows under consideration after removing some rows: charge the singleton vertices and all nonsingleton weights incident to the removed rows against their entire capacities first. Overlaps only enlarge that charge.

At most one singleton exceeds \(3/4\) by the pair Hessian in ACTIVE_COUNT_CAPACITY.md. On every other row, set \(f(x)=1-2/[11(1-x)]\) for singleton weight \(x\in[0,3/4]\). This is nonnegative and \(x+f(x)(1-x)=9/11\). For \(x,y\le3/4\) with \(xy\le1/4\) we have
\[
 {1\over1-x}+{1\over1-y}\le {11\over2},
\]
equivalently \(9x+9y-11xy\le7\). To check, the polynomial on the left is increasing separately in both variables on this box. For \(x\le1/3\) it is bounded by the value at \((1/3,3/4)\). For \(1/3\le x\le3/4\), replace y by \(1/(4x)\). The assertion reduces to \((x-1/3)(x-3/4)\le0\). Thus \(f(x)+f(y)\ge1\), proving the claimed bounds after removing the exceptional row if it exists.

More generally after removing any m rows let t be the largest remaining singleton weight, with \(0<t<1\). Set \(q=\min(t^2,K)\), \(L=1/(1-t)+1/(1-q/t)\). Then \(B\le m+(k-m)(1-1/L)\). Use the same prices \(f(x)=1-1/[L(1-x)]\). The maximum reciprocal sum on \(0\le x,y\le t,\ xy\le q\) is L. On the product boundary its value is \((2-x-y)/(1-x-y+q)\), increasing in \(x+y\), whose maximum is \(t+q/t\). On either flat boundary the maximum is reached at the same pair or its swap. If t is zero all nonsingleton weights are bounded by half the total residual capacities. The special fixed prices above avoid case-specific optimization.
