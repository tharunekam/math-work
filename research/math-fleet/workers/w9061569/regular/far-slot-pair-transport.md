# G26 arbitrary-shift far-slot pair transport

Continuation of the G26 far-neighborhood shifted rounding and paired-slot debits. The following graph deductions are mathematical; the associated seven auxiliary integer/sum declarations have passed the strict pinned Lean checker. This is not a proof of the unrestricted Ramsey root.

## Finite theorem

Let A be the adjacency matrix of a simple C4-free graph, L the leave matrix (distinct pairs with no common neighbor), B=A entrywise-multiplied by L, C=A-B, and F=L-B. Write g_v for the degree, d for minimum degree, r_v=g_v-d, b_v=deg_B(v), f_v=deg_F(v), s_v=(Fr)_v, m_v=N-1-g_v, T_v=(L^3)_{vv}, and h_v=e_L(N_C(v),N_F(v)).
For any local integer shifts k_v put
  R_v(k)=f_v^2+(2k+1-2kd+2r_v)f_v-2(k+1)s_v+k(k+1)m_v,
  Z_uv=(AF)_uv-F_uv-k_v on retained pairs u!=v and A_uv=0.
The previous shifted-slot equality gives
  R_v(k_v)-T_v-2h_v = sum_{u retained} Z_uv(Z_uv-1).

Put p_v=r_v+k_v and D=BC. The identity A^2=J+diag(g-1)-L gives (AL-LA)_uv=(g_u-g_v)(1-A_uv). As AF-FA=AL-LA+BA-AB and BA-AB=BC-CB, on retained pairs
  Z_uv-Z_vu=p_u-p_v+D_uv-D_vu.
Here D is zero on diagonal/original edges and its retained entries are 0 or 1, never simultaneously nonzero in opposite directions: a mixed wedge has a unique common neighbor, and an original edge closing it would make both edges triangle-covered.

For integers x,y, 2[x(x-1)+y(y-1)]=(x-y)^2+(x+y-1)^2-1. Hence
  x(x-1)+y(y-1)>=floor((x-y)^2/2).
The bound is sharp for each difference (x,y)=(q,-q) at difference 2q and (q+1,-q) at difference 2q+1.

Summation over unordered retained pairs gives the new exact bound:
  sum_v(T_v+2h_v) + sum_{u<v, A_uv=0} floor((p_u-p_v+D_uv-D_vu)^2/2)
  <= sum_v R_v(k_v).
In particular the independently minimizing integer shifts in the earlier far-slot bound may be used without sacrificing their individual optimum. Any positive pair debit then strictly improves their summed bound. This is stronger than merely averaging two sets of local shifts.

## Binary shifts and transport

For an arbitrary partition S,T, choose k0_v=K-r_v and k_v=k0_v-1_T(v) for integer K. The pair debit is exactly 2W_ST where W_ST=sum_{u in S,v in T} D_uv=sum_w |N_B(w) intersect S| |N_C(w) intersect T|. Define c_v=(d-1)f_v+s_v-k0_v*m_v, the column sum of Z at baseline k0, and q_v its row sum. Then q_v=c_v+(D1-D^t1)_v and R_v(k0_v-1)-R_v(k0_v)=2c_v. Consequently
  sum_v(T_v+2h_v) <= sum_v R_v(k0_v)+2sum_T c_v-2W_ST
                      = sum_v R_v(k0_v)+2sum_T q_v-2W_TS.
This is exact without any mixing or regularity assumptions.

## Fixed-offset limits

At N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0, eta in {0,1}, use the previously derived bounded degree surplus, centered adjacency mixing and leave degree approximation. Let beta=2j+3/2, alpha=lim mean r, tau=lim mean b/d, kappa=lim tr(L^3)/(Nd^2), K=floor(beta-alpha), a=frac(beta-alpha), H=K-alpha, and t=clipped b/d, z=a-t. With averages interpreted along a convergent subsequence, f/d=K-r+z+o(1) in mean square. Then R(k0)/d^2=K-r+z^2+o(1), c/d^2=z+o(1), q/d^2=a-tau+o(1) in mean square for the latter two. Indeed (D1-D^t1)=Bg-Ab, with g=d1+r and centered adjacency mixing A(b-tau_d*d1)=o(d^2 sqrt(N)) in Euclidean norm, where tau_d=mean b/d.
For any sequence of partitions, lambda=lim |T|/N and omega_ST=lim W_ST/(Nd^2), omega_TS similarly, dropping h>=0 yields
  kappa <= H+E z^2+2E[z 1_T]-2omega_ST
         = H+E z^2+2(a-tau)lambda-2omega_TS.
In particular T={t>a} realizes the independent optimal adjacent slot bound with the additional directed debit 2omega_ST. At tau=a every partition gives kappa<=H+E z^2-2omega_TS. This does not by itself guarantee positive limiting directed transport for every admissible incidence distribution, and is not a universal forbidden-order proof.

## Executed exact computational controls

Local audit erdos552_far_slot_pair_transport_audit.py SHA256 bca2ffb2040d0a6e557247d82484242292c2382ab02523ddac14724527334e98; JSON SHA256 9e1df1d857be81d7e4dc166cf35140a86a4da437c0503cb3c8d6a5bfb501fcc9. Both executions byte-identical. Audit reuses graph generators in erdos552_far_neighborhood_rounding_audit.py. These are locally executed attachments, not remotely archived audit bytes.
168 actual graph executions (114 irregular; sample overlaps earlier audits), 840 arbitrary-shift ledgers, 329645 unordered pair checks, 91851 pair equalities, 321 positive shift debits, 3360 binary partition ledgers, 830 positive aligned wedges, 40401 integer pair checks, 2001 sharp difference checks. 38 actual strict improvements over independently optimal far-slot caps: 37 irregular and one regular.
Regular control: 42 vertices, degree 5, constructed by eight explicit degree-preserving switches on the GF(4) projective-plane incidence graph, checking C4-freeness after each switch. Triangle-free original incidence histogram b={1:5,3:26,5:11}, optimal shift histogram {1:37,2:5}. Old summed cap 10976; exact pair debit 4, new cap 10972; actual sum(T+2h)=8932. First irregular control atlas-30, N=5,d=1, old cap10,new8,target0. The JSON records switches and graph6 for reproduction. Regular control is not at the target Ramsey order; the finite comparison is with the previous far-slot bound, not every historical bound.

## Strict Lean receipt
Successful actual run 49281245444/job 151624347779, source commit b9c419d654a00360539f6e83b079eed980de419a, source blob a2b2c0a6a00e93402f43e54f6b2b04b89a66d2ba, SHA256 938582c587c31ff039103c7d90d28e990fdff4476c62505a0eca5d293b4c2185, seven declarations accepted at exit zero, exact immutable/current bytes matched. Receipt commit a4cb94507e0b57982c2437be601d24fc6489cac5. Graph extraction and limit transfer remain mathematical, not end-to-end formalized. No root filing.
