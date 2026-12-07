# Both missing path types are necessary at every stationary counterexample

Consider a positive-support stationary counterexample to the coefficient-eight normalized block inequality. The two parts have full masses \(A,B>1\), and every vertex receives an arc from some strictly active vertex. Write \(I_b=\sum_{a\to b}p_ar_a>0,\ r_b=(1-U_b)_+\), and let \(M_b\) be the missing marginal at \(b\). Vertex stationarity gives \(8M_b=6I_b-3r_b^2\). Then
\[
 M_{AAB}>0,\qquad M_{ABB}>0
\]
for every support and every distribution of excess. The proof does not require the second-order inequalities.

## Maximum-outdegree proof

Suppose all selected path faces are of type ABB. Choose \(b\in B\) of maximum outgoing mass. For each \(j\in B\setminus\{b\}\), let \(x\) be the mass of paths \(j\to a\to b\) and \(y\) the mass of \(b\to a\to j\). The identity \(x-y=U_j-U_b\) gives \(x\le y\). Every pair of middles from the two opposite classes forms an alternating square on \(j,b\). With only ABB faces, covering that Cartesian product requires selection of all middles from at least one class. The missing marginal with both \(j,b\) is therefore at least \(x\), including when a class is empty. Summation gives
\[
 M_b\ge\sum_{j\ne b}p_j x
 =\sum_{a\to b}p_a (B-U_a)\ge B I_b .
\]
The last inequality follows from \(B-U_a\ge B(1-U_a)_+\) for \(0\le U_a\le B,\ B\ge1\). If \(U_a\le1\), their difference is \((B-1)U_a\). At other vertices the right side is zero. But stationarity requires \(M_b=(3/4)I_b-(3/8)r_b^2\) and \(I_b>0\). This contradiction proves \(M_{AAB}>0\). Swapping parts proves the other assertion.

In particular the side-cost estimates are both strict:
\[
 3D_A<4Z_A-2Z_B,\qquad 3D_B<4Z_B-2Z_A.
\]

## Quantitative bounds for every outgoing rank

For any \(b\in B\), let
\[
 \Delta_b=\sum_{j\in B}p_j(U_j-U_b)_+,\qquad
 L_b=\big[(B-3/4)I_b+(3/8)r_b^2-\Delta_b\big]_+.
\]
Let \(h_x,h_y\) denote the selected ABB middle masses for a pair \(j,b\), and \(h=h_x+h_y\). The rectangle still uncovered by those faces has mass \(R_{bj}=(x-h_x)(y-h_y)\). Since both factors are nonnegative and at least \((\min(x,y)-h)_+\),
\[
R_{bj}\ge(\min(x,y)-h)_+^2 .
\]
Using \(\min(x,y)=x-(U_j-U_b)_+\), \(\sum_{j\ne b}p_j h\le M_b\), and the preceding incidence sum gives
\[
 \sum_{j\ne b}p_j(\min(x,y)-h)_+\ge L_b .
\]
Weighted Cauchy now gives
\[
 \sum_{j\ne b}p_j R_{bj}\ge L_b^2/(B-p_b).
\]
The denominator is positive since each part has at least two strictly active vertices. Every surviving square requires an AAB face. A selected AAB face has at most \(B\) possible completion mass. For fixed \(b\), the weighted rectangles are a subset of all the surviving squares. Summing over all \(b\) instead counts each twice. Consequently
\[
 B M_{AAB}\ge p_b L_b^2/(B-p_b)\quad(b\in B),\qquad
 2B M_{AAB}\ge\sum_{b\in B}p_b L_b^2/(B-p_b).
\]
For maximum \(U_b\), \(\Delta_b=0\) and \(L_b>0\). All assertions admit their part-swapped counterparts. Tighter bounds can retain the actual AAB completion capacities instead of \(B\).

The integer diagnostic checks the two-path intersection identities, residual rectangles, all row bounds and their weighted sum on arbitrary weighted covers, using actual marginals in the pre-stationarity defect. The Lean companion gives the lower-capacity, rectangle, Cauchy and stationary-arithmetic steps. Its compiler status is recorded separately.
