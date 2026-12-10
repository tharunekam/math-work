# Optimized integer defect recycling (G22)

Continuation of defect_recycling.md (570c873649d786cd6325d3ae969503ccae0b5eb3), positive_fan_reciprocity.md and heavy_neighborhood.md. Actual graph result, not the Ramsey root; W103 attribution preserved.

Fix even t>=2, odd 1<=s<=t^2+1, integer 2<=u<=t, positive integer p. Put b=t-u, Q=t(t+1)+tu^2+(2(s-1)-2t^2-3t)u. For all sufficiently large even q, any C4-free graph on N=q^2+q+1-t vertices with degrees q,q+1, c=(t+1)(q-t)+s low-degree vertices requires
    Q >= 2p(t-2u-p+1).
For t>=4 the two-degree condition follows from minimum degree q. Optimizing p=(t-2u)/2+1 for t>=2u gives Q >= (t-2u)(t-2u+2)/2.

For integers f,p and eta in {0,1},
    2p(f^2-f eta) >= (2p-1)f(f-1)-p(p-1)(1-eta).
The difference is (f+p-1)(f+p) if eta=0 and f(f-1) if eta=1, nonnegative for consecutive integers.

Use all notation and finite assumptions in defect_recycling.md: v the unique heavy vertex, H=N(v) subset C, U=C minus (H union {v}), W=O minus {v}, I=1_C(v), m=q+1-I, a=2e_G(H), z=A1_C-(t+1)1_O, R=sum_W z, ell=|L(v) intersect O|, M=t+s+4s(t+1), K0=t^2+t(1-I)+1-s, U0=s-1-t(t+1), C0,E0,D the explicit constants there. Let Delta be split defect and w_I=W'_I(0). The split ledger is 2e_O+Delta+2u(R+ell)=Qq+w_I. Earlier concentration gives L_UO<=R+ell+E0 and e_O<=D(M+1)+ell. Set eta_y=d_H(y) on U, a_h=d_H(h) on H, both in {0,1}. The full weighted defect is
    Tdef=sum_U((z-b)^2-(z-b)eta)+sum_H((z-t)^2-(z-t)a_h)+sum_W z d_U-(t+1)R.
The W contribution is at least Delta_W=sum_W z(z-1)>=0. Applying the supporting line separately on H and U gives
    2p Tdef >= (2p-1)Delta-p(p-1)V,
    V=|U|-Htot+m-a=(1+I)q+V0-ell,
    V0=U0-(t-I-1)(1-I)+K0,
by the exact earlier formulas Htot=(t-I-1)m-K0+ell+(m-a), |U|=tq+U0.
The exact weighted inequality retaining Tdef is
    [t-(1+I)u-Q]q+2uR+(3u-I-1)ell+u(m-a)+Tdef<=E0-C0.
Multiply by 2p, substitute the split ledger and V, bound e_O by D(M+1)+ell:
    [2p(t-(1+I)u)-Q-p(p-1)(1+I)]q+2uR
      +[2u(p+1)+p(p-1)-2p(I+3)+2]ell+2pu(m-a)
      <= 2p(E0-C0)+2(2p-1)D(M+1)-(2p-1)w_I+p(p-1)V0.
The ell coefficient at u=2,I=1 equals (p-2)(p-3)>=0 for positive integer p, and is monotone as u increases or I decreases. All other extras nonnegative. If Q<2p(t-2u-p+1), leading coefficient >=1. Take even q>=max(100(t+1)^5,12,6(t+1+M)+3,1+max_{I=0,1} RHS). This is an explicit conservative threshold.

**Strict separation from ALL earlier half-defect coefficient choices:** r>=8 divisible by 4, t=r^2, u=r, b=t-r, s0=t+tb+b/2+1, s=s0+2j. Then Q(t,s,r)=4rj, and optimized bound excludes j<=J=r^3/8-r^2/2+3r/4-1, since (t-2r)(t-2r+2)/2=4rJ+2r. For j>=r/2-1 every old half-defect test passes: Q(t,s,w)-2(t-2w)=t(w-r)^2-t+(4j-r+4)w>=0 for integer w>=2; if w=r then (4j-r+4)r>=t, otherwise (w-r)^2>=1. Every old positive-fan test also passes, since Q(t,s,w)-t+2w=t(w-r)^2+(4j-r+2)w>=0 for w>=1. In fact Q>=0 for all w>=0 by the same identity. Thus J-r/2+2=r^3/8-r^2/2+r/4+1 genuinely additional odd histograms, last excluded s=t^2-3r^3/4+r^2/2+r-1 within s<=t^2+1.

**Optimize u:** for 2<=u<=t/2, exact cancellation yields Q-(t-2u)(t-2u+2)/2=t^2/2+(t-2)u^2+(2s-2t^2-t)u. Hence s>=t^2+t/2-t^2/(4u)-(t-2)u/2. Choose nearest integer to u0=t/sqrt(2(t-2)); with A=t^2/4, B=(t-2)/2, A/u+Bu-2sqrt(AB)=B(u-u0)^2/u=O(sqrt(t)). Therefore s>=t^2+t/2-t sqrt((t-2)/2)-O(sqrt(t))=t^2-(1/sqrt(2))t^(3/2)+O(t), for each fixed even t and sufficiently large even q uniformly over finitely many allowed s. No arbitrary growing t(q) claim without threshold; no universal H2 forbidden orders or regular witness exclusion.

**Exact audit:** 57 genuine graphs, 45 irregular, 236 base ledgers, 1888 generalized ledgers, 1763 strict supporting-defect controls; 200200 scalar supporting-line checks (400 equalities), 1000 coefficient checks, 1600 integer optimizer checks, 81184 finite certificates (both heavy types), 952 additional histograms over prior tests for even t<=80, 21398 optimized polynomial checks, 499 large square parameter certificates and 7485 separation checks. Two executions byte-identical. Complete executable and result archived; source SHA256 4055e4bb213fe9fe071a14e17e1b40e38a579cad0f4026624d20732cbb86c866; result SHA256 2f77d54e9a0da21071fe5e4823fcd79aab2737cb7f39fd6f0b903926ec9c7812. Eight auxiliary Lean candidates, strict checker to be inspected. Full graph proof mathematical; no claim of novelty relative to every published extremal theorem.
