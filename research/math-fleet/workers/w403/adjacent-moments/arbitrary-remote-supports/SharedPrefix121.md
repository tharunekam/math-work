# Effective finite height at every odd exceptional order through 121

For every fixed odd ordinary cardinality \(m\) and every odd exceptional cardinality \(n\le121\), all possible numerical equalities \(W_1(S)=W_3(T)\) have a computable upper bound on every exponent. With \(D=m+n\), \(N=2^m+2^n\) and \(C_*=\sum_i\binom mi i!+\sum_i\binom ni(3)_i\), one such bound is \(D^{\lceil D/2\rceil}(N-1)\lceil\log_2 C_*\rceil\). Exponents remain positive and distinct on each side, with arbitrary gaps and no adjacency requirement. The conclusion reduces each fixed-cardinality problem to a finite calculation. It leaves the individual finite possibilities unresolved except where the earlier full all-height computations already exclude them.

The [integer cluster argument](FourPositiveHeights.md) gives this bound as soon as there is no unbounded positive-orthant collision cell through an actual solution. The [earlier base calculation](RecessionCardinality.md) established that for odd \(n\le39\). We now exclude the outstanding cells for \(41\le n\le121\), using a common low prefix between the original moment identity and its fixed base.

## Real constraints from the two different terminal orders

An unbounded cell gives strictly positive velocities on \(k\) ordinary and \(j\) exceptional marks, all other velocities zero. Write \(C,B\) for the fixed ordinary and exceptional sets of sizes \(c=m-k,\ b=n-j\). Their exact constant identity is \(W_1(C)=W_3(B)\). Let \(Q_p(U)=\sum_i e_i(2^{-U})/p^{\underline i}\) be the normalized reciprocal correction at terminal order \(p\). At the fixed base the terminal orders are \(c,b+2\). Translate all moving exponents by an arbitrarily large common parameter times their positive velocities. Full ordinary and exceptional exponent sums change by equal amounts because the highest degrees agree. All moving reciprocals tend to zero. Thus if \(F_0\) and \(F_1\) are respectively the ordinary-to-exceptional ratios of their largest monomials at the base and in the full identity, then
\[
 F_0 Q_c(C)=Q_{b+2}(B),\qquad F_1 Q_m(C)=Q_{n+2}(B).
\]
Taking binary valuations of the highest coefficient identifies the exponent-sum difference of the moving marks as \(v_2((j+2)!)-1-v_2(k!)\), since both fixed-base moments are odd. Therefore
\[
 Z:=\frac{2^{v_2((j+2)!)-1-v_2(k!)}m^{\underline k}}{(n+2)^{\underline j}}
 =\frac{F_1}{F_0}=\frac{Q_c(C)}{Q_m(C)}
                    \frac{Q_{n+2}(B)}{Q_{b+2}(B)}.
\]

For \(2\le u<v\) and the same nonempty positive-exponent set of size at most \(u\), let \(r\) be its sum of reciprocal weights; \(0<r<1\). Since \(i!\,u^{\underline i}\ge u^i\), we have \(1+r/u\le Q_u\le1+r/u+r^2/[u(u-r)]\). It follows that
\[
 1< Q_u/Q_v <1+A(u,v),\qquad
 A(u,v)=\frac{v-u}{uv}+\frac1{u(u-1)}.
\]
Use \(1/(1+A(b+2,n+2))<Z<1+A(c,m)\). These are rational inequalities: the left comparison is monotone in \(m\), as is the right since its left side increases and its right side decreases.

Begin with the [complete finite endpoint enumeration](RecessionCardinality.md). If \(k=7\) the [seven-moving theorem](SevenMoving.md) excludes \(j\ge23\). For \(k\not\equiv1\bmod3\), \(W_{k+1}(C)\equiv1\bmod3\) by the constant identity when \(k\equiv0\), and directly when \(k\equiv2\); discard any row with \(v_3((j+2)!)>v_3(k!)\). The [full 2,001-cardinality census](../leading-term/Cardinality2001.md) already excludes \(m\le2001\). The remaining 1,178 endpoint families extend at most to \(m=570474\). Binary search of the two strict comparisons leaves 116,431 integer positions including both parities. Apply odd \(m\) and the necessary \(m,c\not\equiv1\bmod3\). The candidate normalized mantissa of each \(F\) equals a power of two times \(p!/((q)!/2)\), at the respective terminal orders \(p,q\). Only two powers need consideration by the common least exponent and \(p>2q+2\), as in the [small-order argument](../small-exceptional-orders/SmallExceptionalOrders.md). Keeping every interval in \(1<F<q/(q-1)\) for both pairs leaves 271 rows in \((m,n,k,j,b,c)\).

## Identical low exponents in both comparisons

Let \(R\) be the common least exponent of \(C,B\). At every fixed depth \(H\), a remote enough translate leaves precisely the base's known ordinary and exceptional marks in the full prefix. In the limit, even the higher reciprocal correction for the full orders depends only on those same fixed sets. One may therefore impose both directed comparisons at every node of a single prefix tree. The remaining capacity on the two sides is \(c,b\) for both comparisons. For reference, \(F\) necessarily satisfies \(F\le q2^R/(q2^R-2)\) and \(F\ge(1+1/(q2^R))(1-2/(p2^R))\). These follow from the positive known minimum on the exceptional side and from the geometric upper bounds on either side. The independent checks intersect the two allowed minimum ranges instead of assuming the minimum over the original unshifted data is the same as that of the base.

The first verifier generates the binary prefix recursively. Given the existing pair, the next ordinary bit is the next bit of \(W_3(T)-W_1(S)\) plus the chosen exceptional bit modulo 2; adding an ordinary or exceptional mark changes that bit since both insertion multipliers are odd. It computes known reciprocal coefficients up to degree eight, exactly on a dyadic grid with at least \(8H\) fractional bits. Dividing by the falling factorial rounds each term downward, with at most one unit per term added back to the upper enclosure. If more terms are known, the discarded tail is at most \(1/[p^8(p-1)]\). If \(s\) known marks do not exhaust the capacity, allowing an unseen reciprocal mass less than \(2^{-h}\) increases the upper bound by a factor at most \((1-2^{-h}/(p-s))^{-1}\), by collecting known subsets and summing a geometric series for the others. On the base exceptional side at least one mark must exceed \(H=80\): \(c(c+1)/2>bH+\lceil\log_2((b+2)!)\rceil\) is verified for each row. All 104 common-minimum cases closed in 532 nodes, the last at exponent 10.

The second verifier computes factorial heads afresh using 256-bit outward mantissas and blocks of up to 128 factors. For all \(2^{11}\) masks it computes both moments modulo \(2^{12}\) and verifies that the ordinary inverse is a bijection. It exhausts all compatible eleven-bit pairs with the independently intersected minima and allowed base capacities, without the first implementation's distant-mark cut. It computes the full reciprocal polynomial of each fixed prefix as an exact rational, using its full falling denominator; only the geometric unseen tail is enlarged. Every one of 55,827 paired masks is ruled out. No node budget or time limit is used to discard a potential equality.

This applies to both accepted residual hypotheses of [@kamijyojapan's adjacent-support problem](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean), with earlier contributions by @RoaringRagnar, @YizhiJiao and @jknollm. [Both complete replays](verify-shared-prefix.cjs) · [All rows and checked counts](shared-prefix-check.json)
