# A single strictly inactive vertex requires opposite mass greater than four

Under the support-minimal stationary reduction, a counterexample with exactly one strictly inactive vertex \(v\) must have opposite full part mass \(A>4\). The earlier ONE_EXCESS.md proves the result through \(A=3\). This certificate treats \(3\le A\le4\), with arbitrarily many strictly active vertices and arbitrarily many vertices of outgoing mass exactly one.

The part containing \(v\) must therefore contain at least five strictly active vertices, since their outgoing masses are each less than one and their out-neighbourhoods cover the opposite side. Every six-active pattern in SIX_ACTIVE_CATALOGUE.md consequently needs at least two strictly inactive vertices.

## Retaining the second-side variance

Use \(w,e,s,Z,k,x\) from ONE_EXCESS.md and put \(y=D_B/Z\). In particular \(s=(A-1)u,\ e=A-1-s,\ Y=wes/A\); the exceptional vertex has weight \(w\), outgoing mass \(1+e\), and incoming mass \(s\). The side-cost inequalities give
\[
1/3\le k\le2/3,\quad 0\le x\le2k-2/3,\quad
0\le y\le4/3-2k,\quad x+y\le2/3.
\]
Exactly one second-side vertex has strictly positive excess, and its residual is zero. The edge-mass identity gives
\[
B-w=(A-Z-ws)/(A-1).
\]
Weighted Cauchy-Schwarz over the other second-side vertices therefore supplies
\[
y\ge\frac{Z(1-k)^2(A-1)}{A-Z-ws}.
\tag{1}
\]
The denominator is positive since \(B>w\).

Put \(c=1-[1+(A-2)k-y]/A\) and \(L(y)=1-cZ+Y\). The two row estimates in ONE_EXCESS.md now imply
\[
\frac4Z L(y)^2\le
2+(2A-3)x-3y-2k^2Z+
e\min\{6wk,\ 6w(1-w)s/Z,\ 2-3x-3y\}.
\tag{2}
\]
In detail, \(S_B/A=L(y)\) is exact, and \(8Q\le2Z-3Z(x+y)+6weI\). The three upper bounds on \(I\) are \(Zk\), \((1-w)s\), and \(Z(2-3x-3y)/(6w)\). The variance in the first part contributes \(-2A Zx+2(kZ)^2\) to the lower estimate for \(8Q\).

## Moving \(Z\) to a rational slice endpoint

At fixed \(A,k,w,u,x,y\), subtract one of the three right-side branches in (2) from its left side. The result is \(C/Z+\mathrm{constant}+(4c^2+2k^2)Z\). Here \(0\le c\le1\) by the bounds on \(k,y,A\). The coefficient \(C\) is \(4(1+Y)^2\) for the first and third branches, and \(4(1+Y)^2-6(1-w)AY\) for the middle branch.

For \(A\le4\) we have \(Y\le9w/16\). Hence in the middle branch
\[
C\ge4-(16-24w)Y\ge5/2,
\]
because \((16w-24w^2)_+\le8/3\). Thus every branch difference decreases as \(Z\) increases through \(0<Z\le1/2\); explicitly, for \(0<Z\le z\le1/2\), the difference is
\[
(z-Z)\bigl(C/(Zz)-4c^2-2k^2\bigr)\ge0.
\]
For the five rational slices with percentage endpoints \(0,40,45,48,49,50\), use the upper endpoint \(z\) in (2). Preserve (1) with the lower endpoint \(\ell\), because the right side of (1) increases with \(Z\).

## Exact bounds for a single parameter box

Split the four coordinates \(A,k,w,u\) by rational midpoints. Superscripts \(-,+\) denote coordinate endpoints. The following lower bound on \(y\) holds over each entire box:
\[
y_0=\frac{\ell(1-k^+)^2(A^--1)}
 {A^--\ell-w^-(A^--1)u^-}.
\]
Indeed the part of (1) depending on \(A,w,u\), after canceling \(A-1\), has denominator \((1-\ell)/(A-1)+1-wu\), which decreases in all three coordinates. Put \(y_{\rm hi}=4/3-2k^-\). A box with \(y_0>y_{\rm hi}\) is empty.

Evaluate \(L(y_0)\) at \(Z=z\). Its term
\[
[1+(A-2)k-y_0]/A=k+(1-2k-y_0)/A
\]
is increasing in \(k\), and for each \(k\) has extrema at the two \(A\)-endpoints. The term \(Y\) has lower and upper bounds from the corresponding endpoints of \(w\), the monotone function \((A-1)^2/A\), and the exact range of \(u(1-u)\). Denote the resulting positive lower and upper bounds on \(L(y_0)\) by \(L_-,L_+\). For \(y\ge y_0\),
\[
4L(y)^2/z\ge4L(y_0)^2/z-(8L(y_0)/A)(y-y_0).
\]
The term \(-3y\) on the right of (2) eliminates most or all of that possible loss. The verifier includes the nonnegative correction
\[
\bigl(8L_+/A^- -3\bigr)_+(y_{\rm hi}-y_0)
\]
on its upper bound for the right side evaluated at \(y_0\).

Set \(R=2-3y_0\), \(h=2A^+-3\), \(e^+=(A^+-1)(1-u^-)\) and
\[
K^+=\min\{R,\ 6w^+k^+,\ 
6\max_{w\in[w^-,w^+]}w(1-w)(A^+-1)u^+/z\}.
\]
The remaining \(x\)-dependent expression is bounded above by
\[
h x+e^+\min(K^+,R-3x),\qquad
0\le x\le \min(2k^+-2/3,R/3).
\]
All relevant quantities in the minimum are nonnegative on this restricted interval. Its exact maximum is attained at an endpoint or the clipped breakpoint \((R-K^+)/3\). The verifier compares \(4L_-^2/z\) to
\[
2-3y_0-2(k^-)^2z+
\max_x\{hx+e^+\min(K^+,R-3x)\}+
\bigl(8L_+/A^- -3\bigr)_+(y_{\rm hi}-y_0).
\]

| \(Z\) slice in percent | Subdivision nodes | Leaves | Empty leaves |
|---|---:|---:|---:|
| 0–40 | 323 | 162 | 0 |
| 40–45 | 1,135 | 568 | 0 |
| 45–48 | 2,821 | 1,411 | 4 |
| 48–49 | 5,273 | 2,637 | 7 |
| 49–50 | 55,717 | 27,859 | 52 |

Run \(\texttt{node verify_one_excess_four.mjs}\) beside the five preorder trees. A separate grid-rounded discovery implementation used denominator \(314,572,800\). The independent verifier recomputes every interval bound with reduced exact fractions and maximizes the two-piece affine function by checking endpoints and the breakpoint. It verifies all 65,269 subdivision nodes, with a strictly positive rational gap on every nonempty leaf. The preceding \(A\le3\) certificate is pinned at tree \(\texttt{8e8b6b13d3fcf6633058a18bfb03b76bc50ef369}\).
