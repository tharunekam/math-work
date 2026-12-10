# Heavy-neighborhood split ledger (G21 continuation)

This refines surplus_dichotomy.md (166129c6897d87ecbb51af2fed0a97b62d4a8f4a), using the established odd-neighborhood matching and paired_leave_bound.py baseline, not replaying excluded histograms. It concerns actual near-projective minimum-degree graphs, not universal forbidden orders at H2.

Let even q,t, t>=2, N=q^2+q+1-t, and let a simple C4-free graph have degrees q and q+1, with low-degree class C of size c=(t+1)(q-t)+s and complementary class O. Set z=A1_C-(t+1)1_O, S=sum z, T=sum_C z, and e_O the internal O leave-edge count. The previous exact identities are
    S=(q+t+1)c-(t+1)N,
    F=c(c-1)-(2t+1)S-t(t+1)(N-c)-t(N-2c),
    2e_O=F+2tT-sum z^2.
The z are nonnegative integers by the established matching argument.

For ANY vertex v with H=N_G(v) subset C, put I=1_C(v), H0=z_v=q-t(1-I), m=|H|=q+1-I, ell=|L(v) intersect O|, K=t^2+t(1-I)+1-s, R=S-H0, x=sum_{C\{v}} z, and R_O=R-x. The identity A^2=J+diag(g-1)-L gives
    Y=sum_H z=(Az)_v=c+(g_v-1)I-|L(v) intersect C|=t m-K+ell,
since v has no O neighbors and its leave degree is q I-t+m.

For any integer 0<=b<=t, u=t-b, define the nonnegative integer defect
    Delta=sum_H (z-t)(z-t-1)+sum_{C\({v} union H)}(z-b)(z-b-1)+sum_{O\{v}}z(z-1).
Using the two distinct integer supporting lines in the moment identity gives the exact ledger
    2e_O+Delta+2u(R_O+ell)=W'_I,
    W'_I=F+2t I H0-H0^2+(2u-1)(S-H0)+b(b+1)(c-I)-u(u-1)m+2uK.
In fact before substituting Y the right side of 2e_O is
    F+2t I H0-H0^2+(2t-2b)x-R+b(b+1)(c-I)-2uY+
        (t(t+1)-b(b+1))m-Delta.
This is an identity with no additional structural assumptions. Polynomial subtraction gives W'_0-W'_1=2tu>=0. Expansion yields
    W'_0(q)=W'_0(0)+Q(t,s,b)q,
    Q=t(t+1)+t u^2+(2(s-1)-2t^2-3t)u.
Equivalently Q is the previous coefficient at b minus u(u-1).

For even t>=2, odd 1<=s<=t^2+1, even q>=100(t+1)^5, the prior light/heavy proof guarantees a unique fully C-neighboring vertex; the finite conditions for that structural conclusion do not depend on the old coefficient's sign. The old ordinary-heavy constant term W_0(0)<=10(t+1)^4 for every 0<=b<=t, by the archived parameter bounds. Here W'_0(0)=W_0(0)-u(u-1)+2u(t^2+t+1-s)<=12(t+1)^4. Thus Q<0 implies W'_0(q)<0, contradiction. This excludes actual degree histograms, and for t>=4 the elementary degree cap makes the two-degree assumption automatic under min degree q.

Strict growing improvement: take even r>=2, t=r^2, A0=t^2+3t/2-(t+1)r (even). For any old line a with u=t-a>0, its coefficient is negative only when s-1<(t+1)(t+1/2-(u+t/u)/2)<=A0+1/2, by u+t/u>=2r. Equality in the threshold holds at u=r; u=0 gives a positive coefficient. Hence the best old test excludes only odd s<=A0+1. Now choose b=t-r and s=A0+2j+1. Direct expansion gives Q=r(4j-r). Every 1<=j<r/4 gives a strictly new excluded odd histogram, in the original allowed range, and there are floor((r-2)/4) such j. Since Q is nondecreasing in s this improves the contiguous conditional edge upper bound by floor((r-2)/4) edges; unbounded but not a root solution.

For r divisible by 4, the boundary j=r/4 has Q=0 and W'_0(q)=r(3r^3+6r^2-3r+2)/4, independent of q. Therefore R_O+ell <= (3r^3+6r^2-3r+2)/8, and the number of departures from the indicated integer supporting-line values is bounded independently of q. All but a bounded number of light O vertices have z=0, all but a bounded number of H vertices have z in {t,t+1}, and the other light C vertices have z in {b,b+1} except for a bounded number. This is a necessary structure at an unresolved boundary, not an exclusion there.

Local exact Python audit ran twice with byte-identical output: 23 actual graph controls (11 irregular), 171 ledgers (97 positive defects, 2 positive ell), 69 heavy-C and 6 heavy-O vertices; 676800 coefficient checks, 626779 uniform threshold checks, 210 additional excluded histograms for even shifts <=200, 15500 exact square-shift checks through r=500, 125 boundary constants. The audit source SHA256 is a36429f96aeda8819db019fe509e2b65e45c93a22fb3c3075f74c0ba7631feb6; result SHA256 003cf1d404bff076fcb4175e6fee19b604f842e0692b9b6426faa23de9a4e875. Complete local proof/audit/result preserved in conversation artifacts. Formal auxiliary source HeavyNeighborhood.lean and strict checker run 48489603725; no full graph-level kernel proof yet. No novelty claim relative to every published extremal theorem.
