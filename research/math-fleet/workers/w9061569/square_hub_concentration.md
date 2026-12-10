# Hub concentration excludes the small-middle square histograms

G23, 2026-12-10. Builds on three_class_ledger.md and three_class_parity.md (and the earlier odd-neighborhood matching and leave commutator). The new step is a second centered propagation with concentration of the unique-leave partners. It concerns actual graphs, not a prescribed leave. No claim of external novelty or proof of the canonical Ramsey root.

**Theorem.** Let D be even, N=D^2, and G simple C4-free, with degrees in {D-1,D,D+1}, and mean >=D. Let C,M,H be the respective classes with sizes l,m,h, delta=h-l>=0. Then:
* If D>=600, m>2D.
* For every integer K>=0, if D>=100(K+10)^3, m>2D+K. In particular the excess over 2D is at least of order D^(1/3) at sufficiently large even square orders.

Proof. Use the previous exact ledger with A adjacency, L hollow zero-codegree leave, x=g-D1, y=Ax-(1-x), Q=4e_HM+2e_MM+8e_HH. Set
    S=sum_i y_i(y_i-1)-2h,
    B=S+Q=m(D+3)-2D^2-(3D+4)delta+delta^2.
Every pointwise term of S is nonnegative: for H, y=-ell<=-1 because D+1 is odd; for other vertices use integrality. Thus B>=0.

Call a high vertex clean if its leave degree is exactly one and its unique leave neighbor belongs to C. Write T for clean highs, h0=|T|, t=h-h0. Each high with y<=-2 costs at least 4 in S. Each high with sole leave in M costs 4 in Q, each with sole leave in H costs at most one of the two charges of 4 from its edge. Hence 4t<=B. By odd-neighborhood matching the unique leave neighbor c(i) of each i in T is also an ORIGINAL neighbor of i. Let P={c(i):i in T}, p=|P| (P subset C).

**No cross-hub edges.** From A²=J+diag(g-1)-L and AA²=A²A, we get (AL-LA)_ij=(g_i-g_j)(1-A_ij). For i,j in T this gives A_{i,c(j)}=A_{c(i),j}. If c(i) != c(j) and either entry is one, then both are one, and together with the owner edges i-c(i),j-c(j) they form a 4-cycle (all four vertices distinct). Thus each i in T has precisely one original neighbor in P. This argument allows arbitrarily many owners per hub.

**Concentration bound.** Put z=y+x. For i in T, Ax=-1 and g=D+1, so its C-neighbor count is (D+2-d_M(i))/2, where d_M(i)=|N_G(i) intersect M|. Summing and using the total original incidence capacity mD of M,
    2 e_G(T,C) >= (D+2)h0-mD.
For v in C, the H-neighbor count is (D+2+z_v-d_M(v))/2. For v in C, max(z_v,0)<=y_v(y_v-1)/2. Since each clean high has exactly one hub neighbor,
    2 e_G(T,C) <= 2h0+(D+2)(l-p)+S/2.
Subtract and use l-h0=t-delta<=t, giving
    (D+2)p <= (D+2)t+2h0+mD+S/2.       (A)
No upper bound on the maximum degree of L is assumed.

**Second centered propagation.** From the hollow Gram identity,
    Ax=(D-1)(1-x)-ell,
    (A-I)z=delta*1+x²-3x-L(1+x),         (B)
where x² is pointwise square. Indeed Ay=A²x-g+Ax; substitute A²x=delta*1+diag(g-1)x-Lx and ell=(D-2)(1-x)-y. Consequently on C, Az=delta+4+z-2 L1_H-L1_M. Every clean high contributes one incidence to L1_H on its hub, so
    W := - sum_{v in P}(Az)_v
       >= 2h0-(delta+4)p-S/2
       >= D²-m-B-(delta+4)p.             (C)
(The second bound drops +delta and uses 2t+S/2<=B.)
Moreover sum z=(D+2)delta-m. On H, z<=0 and z²=(y(y-1)-2)+3z; on C, z²=y(y-1)-z; on M, z²=y(y-1)+z. Thus
    ||z||²=S-sum z+4 sum_H z+2 sum_M z
           <= S+m+2(m+S/2) <=2B+3m,     (D)
using y<=1+y(y-1)/2 for all integers y (equivalent to (y-1)(y-2)>=0). By symmetry and Cauchy,
    W² <= ||z||² ||A1_P||²
       <= (2B+3m) p(D+p).                (E)
The last inequality uses C4-freeness (distinct codegree <=1) and degrees D-1 on P; the slightly stronger bound p(D+p-2) also holds. Equations (A)-(E) are finite necessary restrictions for every profile in the stated hypotheses. They keep the graph-level ownership map rather than treating the residual as an unconstrained vector.

For m<=2D the preceding parity result gives delta=0. Hence B<=6D, t<=3D/2, 2h0<=D². In (A) use mD<=2D² and S/2<=3D; obtain p<=5D (indeed <=4.5D). From (C), W>=D²-28D. From (E), W²<=18D*5D*6D=540D³. If D>=600, then (D²-28D)²-540D³=D²[D(D-596)+784]>0, contradiction. In particular the three remaining profiles m=2D-4,2D-2,2D are impossible for all even D>=600.

For the growing-middle statement put b=K+10>=10, D>=100b³, and suppose m<=2D+K<=3D. The preceding centered Cauchy inequality and D²-m>=D²/2 imply (D+1)delta <=2D²+3D, hence delta<=2D by integrality. Nonnegativity of B then implies D delta<=m(D+3)-2D² <= (K+9)D, so delta<=b and B<=bD. Also m>=D by the preceding general ledger, so 2h0<=D². Equation (A) gives
    p<= bD/4+(D²+3D²+bD/2)/(D+2)
      <= (b/4+4+1/2)D <= bD
using D>=b. Equation (D) gives ||z||²<=3bD. Equation (C) gives W>=D²-(3+b+(b+4)b)D >= D²-2b²D >= D²/2. Equation (E) gives W²<=3bD*bD*(D+bD)<=6b³D³. This contradicts D>24b³. Taking K=floor((D/100)^(1/3))-10 for sufficiently large D makes the stated growth consequence explicit.

Scope: for each fixed H2 offset c with D even and k=D-c-1 positive (and even if required), N=D² lies in the required band. These actual-graph obstructions address only profiles {D-1,D,D+1} with mean >=D. All regular profiles (m=D²), lower means and wider spreads remain. The canonical prize theorem remains open. Scalar auxiliary Lean verification is separate, not a formalization of the entire graph argument.
