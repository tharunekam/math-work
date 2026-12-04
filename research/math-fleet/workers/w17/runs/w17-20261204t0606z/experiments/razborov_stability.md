# Retaining the slack in the maximum-independent-set construction

Canonical source: `Erdos128.erdos_128.R2.H2.R2.H2.R1.H2.R1.lean`, blob 4c5c8c5c994e1c1a767c8e012a70e73ef8773292, theorem continuous_razborov_two_fifths. The bound below is a derived paper calculation. It is not a full H1 solution or a kernel receipt.

Choose a maximum-weight independent set I of mass a<2/5. Let r=1/2-a, R1 the outside vertices with I-degree>a/2, R0 the rest, m1=mass R1, s=1/2-m1, m=mass R0=r+s. R1 is independent; s>=r>0. Write beta for the maximum independent mass inside R0. Write e1=E(I,R0), e2=E(R1,R0) for one orientation of the cross edges, and d=Q(w restricted to R0) for the ordered internal energy. The two fractional halves are I with r/m of R0 and R1 with s/m of R0. Their ordered energies are C1=2r e1/m + r²d/m² and C2=2s e2/m+s²d/m².

As in the ancestor, F1=a*m-e1-e2-d>=0 since all weighted degrees are at most a. Also e1<=a*beta, because each neighbor set inside R0 is independent. In the beta<r branch F2=a*r-e1>=0. The same polynomial identity, keeping the nonnegative terms, gives for the positive weighted average of C1,C2 with weights A=s*(2r+s)/r and B=r (A+B=m²/r):

(A*C1+B*C2)/(A+B) = 4*a*r²*s/m² − 2*r²*s*F1/m³ − 2*r*s*F2/m².

Hence min(C1,C2)<=2*a*r*s*(r+beta)/m² when beta<r. If neither is at most 1/25, necessarily a*r*(s-r)² < (a*r−1/25)*m² and beta>2/(25*a)-r. Consequently, as a increases to 2/5 from below, m1 must approach a and beta must approach r if these candidates fail in this branch. The beta>=r branch admits an independent filler, but achieving the tighter 1/25 energy threshold still requires a cross-energy bound.

Numerical display is kept separate from exact comparisons: after de-duplicating the 140 fixed-union weights to 106, 88 satisfy at least one of the 94 polyhedral template cells or tested C5 criteria, including the analytical deletion-to-C5 theorem. On the 18 remaining benchmark points exact enumeration found a feasible sparse mask and some feasible paired obstruction <=2/25 for every point. The two R0 fractions or independent filling inside R0 also suffice on these 18 points. This empirical benchmark is not a proof for arbitrary weights and none of the 18 satisfies hobs.
