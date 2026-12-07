# One full part has mass greater than two

In every support-minimal stationary counterexample to the normalized coefficient-eight inequality,
\[
\boxed{\max(A,B)>2.}
\]
This holds for arbitrary finite support and arbitrary positive excess on either or both sides.

Suppose \(A,B\le2\). Use \(P=2Z<1\), \(A,B>1\), \(D=D_A+D_B\) and \(T=T_A+T_B\) from FOURTH_MOMENT.md. The full edge count gives \((A-1)(B-1)=1-Z+T>1/2\), so both masses are greater than \(3/2\). Also \(T\le Z\).

Define
\[
L_A=1-Z+\frac{(A-1)Z_A+T_A+Z_B-D_B}{A},
\qquad L_B=1-Z+\frac{(B-1)Z_B+T_B+Z_A-D_A}{B}.
\]
Both quantities are at least \(1-Z>1/2\). In the \(A\)-row fourth-moment estimate the Cauchy term is \(4(L_A+W_B/A)^2\), and the variance subtraction equals \(2A(D_A+E_A)-2(T_A-Z_A)^2\). Here \(E_A=(B-1)T_A-W_A\). The square cover and stationarity imply \(8Q\le2Z-3D+6J_A+6J_B\). Dropping nonnegative squares after expanding gives
\[
\begin{aligned}
4L_A^2 \le{}& 2Z+(2A-3)D_A-3D_B+2A(B-1)T_A\\
&+(6J_A-2A W_A)+(6J_B-8L_A W_B/A).
\end{aligned}
\tag{1}
\]
The same estimate holds with the parts exchanged.

Apply the resource bound (2) of OVERFLOW_RESOURCE.md to both parenthesized terms. In the arithmetic mean of the two row bounds, the coefficient on \(D_A-D_A^2/Z_A\) is
\[
\frac12\left(\frac{9A(A-1)}{8L_A}+\frac{9(A-1)}{2B}\right)\le15/4.
\]
The same upper bound holds on \(D_B-D_B^2/Z_B\). Each of these differences is nonnegative. Also
\[
D_A^2/Z_A+D_B^2/Z_B\ge D^2/Z.
\]
The linear variance coefficient in the mean is at most \(-D\), since \(A,B\le2\). The two remaining excess terms have mean at most \(2T\).

On the other hand \(2L_A^2+2L_B^2\ge(L_A+L_B)^2\). The bounds \((A-1)/A,(B-1)/B\ge1/3\) and \(1/A,1/B\ge1/2\) yield
\[
L_A+L_B\ge 2-7Z/6-D/2+T/2>0.
\]
All the factors to which these bounds are applied are nonnegative, since \(D_A\le Z_A,D_B\le Z_B\). Thus a necessary inequality is
\[
(2-7Z/6-D/2+T/2)^2
\le 2Z+2T+11D/4-15D^2/(4Z).
\tag{2}
\]

Put \(d=D/Z\in[0,2/3]\) by the side-cost estimates, and \(t=T/Z\in[0,1]\). Let \(c=7/6+d/2-t/2\), so \(2/3\le c\le3/2\). After division by \(Z\), the left side of (2) is \(4/Z-4c+c^2Z\). This decreases for \(0<Z\le1/2\). Its replacement by its value at \(Z=1/2\) leaves a necessary inequality. Dividing the resulting inequality by two gives
\[
(17/12-d/4+t/4)^2\le1+t+11d/8-15d^2/8.
\]
The difference of the sides decreases in \(t\) on the unit interval. Indeed its derivative is \((17/12-d/4+t/4)/2-1\le-1/6\). At the endpoint \(t=1\) the difference equals
\[
\frac{31}{16}(d-53/93)^2+\frac{221}{1488}>0.
\]
This contradicts (2). The argument uses no finite template census or numerical subdivision.
