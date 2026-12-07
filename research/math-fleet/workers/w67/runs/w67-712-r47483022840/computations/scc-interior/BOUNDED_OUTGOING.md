# The full bounded-outgoing-mass case and a stronger stationary crossing

Let the finite mixed directed-path cover, weights, \(D_t,M,L\) and vertex outgoing masses be as in SQUARE_MOMENT_OVERFLOW.md. For arbitrary weights, if every outgoing mass is at most \(t\), then
\[
 t^3-(t-L)_+^3\le3D_t+8M .
\tag{1}
\]
There is no source-count restriction. At any interior stationary violation of the universal inequality, the maximum outgoing mass must in fact exceed \(5t/4\).

## Square moments at a general outgoing cap

Normalize \(t=1\). Choose sides with total masses \(A\le B\). Write \(x=Z_A,y=Z_B,d=D_A,e=D_B,\ u=E_A\), and use \(X_A\) for the squared overflow. Section (1) of SQUARE_MOMENT_OVERFLOW.md gives
\[
 8Q\ge4(W/A)^2-2A(d+X_A)+2(x-u)^2.
\tag{2}
\]
A more accurate bound for its first moment than the one previously used is
\[
 W\ \ge A-(A-1)y-x-e+u .
\tag{3}
\]
In fact the difference is \((A-1)E_B-X_B\), which is nonnegative since \(V_b\le A\) and only positive overflow contributes. In particular (3) is an equality when every outgoing mass is at most one. All quantities here are sums with the vertex weights included. If all outgoing masses are at most \(\kappa\), then \(Q\le\kappa M\) since the total completing mass of every selected path is at most the outgoing mass of its final vertex.

## Direct proof of (1)

The zero-threshold case is immediate. The cases \(L\le1\) and \(A,B\le1,\ L\ge1\) follow from the variance bound \(3D\ge3L(1-L/4)^2\), using \(\sum p_v U_v=AB\le L^2/4\); see SHARP_ONE_TYPE_BLOCK.md for its elementary scalar comparison. It suffices to consider \(L>1,B\ge1\), and \(d+e<1/3\). If all outgoing masses are at most one, \(x+y=A+B-AB\), \(u=X_A=0\), \(0\le d\le x,\ 0\le e\le y,\ d\ge x^2/A\). A zero part is immediate.

Use \(Q\le M\), (2), the exact (3), and \(4(W/A)^2\ge4W/A-1\). For \(S=3D+8M\) this gives
\[
 S-1\ge 2-4(A-1)y/A-4x/A+2x^2+(3-2A)d+(3-4/A)e .
\tag{4}
\]
If \(A\ge1\), then \(A\le2\) and \(x+y\le A(2-A)\) since \(A\le B\). Substituting the resulting upper bound on \(y\) in (4) gives
\[
 S-1\ge 2-4(A-1)(2-A)+2x^2-4(2-A)x/A+(3-2A)d+(3-4/A)e .
\tag{5}
\]
For \(4/3\le A\le2\), the first two terms together are at least one. The quadratic in \(x\) is at least \(-2(2-A)^2/A^2\ge-1/2\), the \(d\) term is at least \(-1/3\), and the \(e\) term is nonnegative. Thus (5) is positive. For \(1\le A\le4/3\), use \(d\ge x^2/A\) and \(e\le1/3\) in (5). The resulting quadratic in \(x\) has leading coefficient \(3/A\); completing its square yields
\[
 S-1\ge (12A^3-40A^2+49A-20)/(3A)>0 .
\]
The numerator is \(1+5s-4s^2+12s^3\) for \(s=A-1\in[0,1/3]\), and is at least one.

Finally suppose \(A<1\le B\). Then \(x+y=A+(1-A)B\ge1\), so \(d+e\ge(x+y)^2/L\) implies \(L>3\). Since \(x+y=(1-A)L+A^2\), Cauchy also gives \(d+e\ge4A^2(1-A)\). If \(A\le1/2\), then \(d+e\ge L/4>1/3\). On \([1/2,8/9]\) the minimum of \(4A^2(1-A)\) is \(256/729>1/3\), by the derivative or elementary factorization. Therefore \(A>8/9\). Drop the favorable \(y\) term from (4) and use \(d\ge x^2/A,\ e\le1/3\). Completing the resulting \(x\)-square gives \(S-1\ge3-8/(3A)>0\). This proves (1) at the given weights.

## A \(5/4\) threshold for stationary violations

Suppose a positive stationary violating minimum has every \(U_v\le\kappa=5/4\). Then \(1<A\le B,\ S=2Z<1,\ Z=x+y\). Because \(AB=\sum p_vU_v\le\kappa(A+B)\), one has \(A\le2\kappa=5/2\). Also \(X_A\le u/4\). From (3),
\[
 W/A\ge 1-Z+(1-1/A)x+(y-e+u)/A .
\]
The last two contributions are nonnegative. Using \(1-Z>1/2\), (2), and \(Q\le\kappa M\), obtain
\[
 \kappa S\ge4(1-Z)^2+
 4(1-1/A)x+(3\kappa-2A)d+3\kappa e+4(y-e)/A+
 (4/A-A/2)u+2(x-u)^2 .
\tag{6}
\]
The \(u\) coefficient is positive for \(A\le5/2\). For \(1\le A\le8/7\), \((3\kappa-2A)d\ge x^2\) because \(d\ge x^2/A\) and \(A\le\kappa\); the \(y,e\) terms sum to at least \(y\). Now \(x^2+y\ge(x+y)^2\) since \(2x+y\le1\). Thus \(\kappa S\ge4(1-Z)^2+Z^2\ge5/4\).

For \(8/7\le A\le5/2\), use \(d\le x\) if its coefficient is negative. The \(x,d\) terms in (6) sum to at least \(x/2\), since
\[
 4(1-1/A)-\max(2A-15/4,0)\ge1/2 .
\]
Up to \(A=15/8\) this follows from \(A\ge8/7\). After that the left side is decreasing, with endpoint \(23/20>1/2\). The \(y,e\) terms sum to at least \(y/2\). Thus \(\kappa S\ge4(1-Z)^2+Z/2\ge5/4\) here also, a contradiction to \(S<1\). Hence some outgoing mass exceeds \(5t/4\) at a stationary violation. The direct arbitrary-weight case above has cap \(t\); the strengthened cap \(5t/4\) uses stationarity.

The polynomial scalar comparisons are included in BoundedOutgoing.lean as source-only helper declarations. The BigInt rational replay verifies the interval factorizations, endpoint signs and the strengthened identity (3) on a small finite corpus, independent of the sizes in the proof.
