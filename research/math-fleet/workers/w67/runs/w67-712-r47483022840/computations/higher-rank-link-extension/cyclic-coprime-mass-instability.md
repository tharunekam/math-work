# Coprime fibre-mass instability of the edited cyclic construction

W67 generation 7, independent lower strand. This extends cyclic-periodic-star-masses.md to an infinite family of coprime cases. It is a mathematical lower bound, not an exact root proof, Lean verification or a claim of literature priority.

Let m=r-1>=4 and q=k-1>m. Retain the admissible heavy-root simultaneous star edits of cyclic-heavy-root-star-edit.md, which were proved clique-free for arbitrary fibre sizes. Let P_q be the ordered missing-word polynomial of the original cyclic family, as defined and differentiated in cyclic-mass-hessian.md. For x_j>=0 and sum x_j=q, the edited missing polynomial is
    F(x)=P_q(x)-r A(x),
    A(x)=sum_j x_j^m (sum_{d=1}^{m-2} x_{j+d}-x_{j+m}).
All subscripts are modulo q. The limiting present density of this construction is 1-F(x)/q^r. The coefficient r is the number of locations of the singleton in the ordered word. In particular F(1)=q[m^m-r(m-3)]. Rational positive x are realized by scaled integer fibre sizes.

## Second variation and an explicit rational improvement

For any real direction v with sum v=0, put C_d=sum_j v_j v_{j+d} and W=sum_j (sum_{h=0}^{m-1} v_{j+h})^2. By the previously proved all-rank Gram formula, the directional second derivative of P at 1 is r*m*m^(m-2)*W. Direct differentiation of A gives
    A''(1;v)=m D,
    D=(m-1)(m-3) C_0+2(sum_{d=1}^{m-2} C_d-C_m).
Consequently F''(1;v)=r*m [m^(m-2) W-D]. The first variation vanishes because the polynomial is cyclic invariant and the direction has zero total. Thus D>m^(m-2)W is a strict local improvement criterion, even if gcd(q,m)=1. It differs from the unedited cyclic polynomial, whose Hessian is nonnegative.

For a zero-sum integer direction with |v_j|<=1 satisfying this criterion, set
    H=r*m*(D-m^(m-2)*W)/2>0,
    B=q*(m^m+r(m-1))*2^r,
    t=min(1/2,H/(2B)).
Both H and B are positive integers. Since the absolute coefficient sum of F is at most q[m^m+r(m-1)], expanding each degree-r monomial at 1+t v bounds the absolute sum of terms of degrees >=3 by B*t^3 for 0<=t<=1. Therefore F(1+t v)<=F(1)-H*t^2+B*t^3<=F(1)-H*t^2/2. This proves the explicit all-rank lower bound
    d(k,r)>=1-[m^m-r(m-3)]/q^m + H*t^2/(2*q^r).
The improvement is strictly positive, realized by rational positive masses. The remainder bound is deliberately conservative.

## Rank r>=6: adjacent signed pairs

Write q=a*m+b, a>=1, 1<=b<m. Place (+1,-1) at indices jm,jm+1 for 0<=j<a, and zeros elsewhere. With u the indicator of the a indices jm, v_j=u_j-u_{j-1}; the m-window sum is u_{j+m-1}-u_{j-1}. The support of u and its translate by m intersect in exactly a-1 indices, so W=2. The pair spacings give C_0=2a, C_1=-a, C_d=0 for 2<=d<=m-2, and C_m=2(a-1)-[b=1]. For the last identity, each ordinary gap of m contributes two same-sign products; the wrap gap of m+b contributes only the last negative to first positive at distance m when b=1. These descriptions count ordered forward index pairs even if q<2m.

Thus
    D=2a[(m-1)(m-3)-3]+4+2[b=1].
For every m>=5 the bracket is positive. The explicit improvement applies whenever
    a[(m-1)(m-3)-3]+2+[b=1]>m^(m-2).
In particular for every fixed r>=6 all sufficiently large q with q not divisible by m, including every sufficiently large coprime q, have a strict improvement over the balanced edited family. When q is divisible by m the earlier periodic improvement applies. No claim is made that this threshold is sharp or that the bound beats all previously optimized nonuniform profiles.

## Rank r=5: alternating direction

For odd q>=5 take v=(1,-1,1,-1,...,1,-1,0), with q-1 alternating nonzero entries. Exactly four m=4 windows meeting the zero have sums of absolute value one, all others zero; hence W=4. Directly C_0=q-1, C_1=-(q-2), C_2=q-4, C_4=q-8 (the last formula also holds at q=5). Therefore D=q+9, and the strict criterion is q>55. This covers all odd q>=57 (equivalently even k>=58), coprime with m=4. For even q the earlier periodic rank-five improvement is available.

A smaller exact coprime example is q=23, r=5. Take
    v=(22,-20,19,-18,17,-16,14,-12,9,-7,4,-1,-1,4,-7,9,-12,14,-16,17,-18,19,-20).
This vector sums to zero, W=362 and D=5838>16*362=5792. Use integer fibre masses N_j=200+v_j. The exact canonical word count and edit correction give
    d(24,5) >= 2057782401198034655 / 2059629760000000000.
The numerator exceeds the balanced edited construction at the same denominator by 1198034655. Here the direct exact count, not the |v|<=1 remainder estimate, proves the gain. It is a small but strict improvement over the balanced edited family; no global optimality or literature-best claim.

## Executed replay

The companion JS checks the signed-pair and alternating identities exactly; independently extracts the second derivative from canonical multiplicities in small ranks; evaluates the q=23 construction by exact integer arithmetic; and evaluates the universal rational step at (m,q)=(4,57),(5,126). The receipt records actual execution. The proof relies on the previously established arbitrary-mass admissibility and Gram identity, and has not been kernel-verified. Registered root IN_PROGRESS.
