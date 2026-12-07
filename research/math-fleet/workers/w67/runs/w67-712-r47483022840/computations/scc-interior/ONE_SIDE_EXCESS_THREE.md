# Excess confined to one side forces opposite mass greater than three

For a support-minimal stationary counterexample, if every strictly inactive vertex lies on the same side, the other side has full mass greater than three. This extends ONE_SIDE_EXCESS.md from two to three, with no bound on the number of vertices. Each part in a three-by-three strictly active split must now contain a strictly inactive vertex. More generally, a side containing every strict excess must contain at least four strictly active vertices, by active domination.

Suppose all excess belongs to \(B\) and \(1<A\le3\). Put \(z=Z_A\), \(k=z/Z,\ x=D_A/Z,\ y=D_B/Z,\ s=J_B/Z,\ q=W_B/Z\). The first part has \(T_A=E_A=0\). The side-cost inequalities give \(1/3\le k\le2/3,\ 0\le x\le2k-2/3,\ 0\le y\le4/3-2k\). Define
\[
L=1-Z+Z[1+(A-2)k-y]/A.
\]
Then \(S_B/A=L+Zq/A\) in the row estimate of FOURTH_MOMENT.md. The missing-cover upper bound is \(8Q\le2Z-3D+6Zs\). After dropping the nonnegative \(q^2\) term, these bounds imply
\[
4L^2/Z\le 2+(2A-3)x-3y-2Zk^2+6s-(8L/A)q.
\]
The resource inequality of OVERFLOW_RESOURCE.md gives \(s^2\le q(A-1)(x-x^2/k)\), whence
\[
4L^2/Z+2Zk^2\le 2+(2A-3)x-3y+
\frac{9A(A-1)(x-x^2/k)}{8L}.
\tag{1}
\]
This result permits \(x=0\). The resource inequality then forces \(s=0\).

Write \(L=1-cZ\). The constraints imply \(0\le1+(A-2)k-y\le A\), so \(0\le c\le1\). At fixed \(A,k,x,y\), the left side of (1) equals \(4/Z-8c+(4c^2+2k^2)Z\) and decreases for \(0<Z\le1/2\). Its right side is nondecreasing because \(L\) decreases and \(x-x^2/k\ge0\). We may substitute \(Z=1/2\) in this necessary inequality.

Set \(V=A+1+(A-2)k-y>0\), so \(L=V/(2A)\) at the endpoint. Clearing positive denominators in (1) gives
\[
8kV^3-4A^2kV[2+(2A-3)x-3y-k^2]
-9A^4(A-1)x(k-x)\le0.
\tag{2}
\]

Use parameters \(a,b,c_0,d\in[0,1]\), with
\[
A=1+2a,\quad K=1+b,\quad X=2bc_0,\quad Y=2(1-b)d,\quad
k=K/3,\quad x=X/3,\quad y=Y/3.
\]
They cover the entire allowed parameter box. Put \(H=3A+3+(A-2)K-Y\). The polynomial obtained by multiplying the left side of (2) by 81 is
\[
8KH^3-4A^2KH[18+3(2A-3)X-9Y-K^2]-81A^4(A-1)X(K-X).
\]
Its degrees are bounded coordinatewise by \((5,4,2,3)\). Split the \(c_0\) coordinate at \(1/2\). On both closed charts every tensor Bernstein coefficient is positive, with common denominator 2,880 and minimum scaled coefficient 656,640. The polynomial is consequently at least 228 everywhere, contradicting (2).

Run \(\texttt{node verify_one_side_three.mjs}\) beside the JSON coefficient arrays. The discovery procedure expanded the polynomial, converted power coefficients to Bernstein coefficients, and subdivided the third coordinate by de Casteljau's formula. The independent verifier evaluates the original rational expression on the 360 tensor grid nodes of each half and directly reconstructs it from the claimed chart coefficients there. The interpolation identity at all 720 nodes determines the polynomial on both charts. The positive coefficients give the global conclusion without floating-point arithmetic.
