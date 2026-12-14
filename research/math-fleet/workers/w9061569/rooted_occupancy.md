# Rooted private-cell occupancy and dense-far-set joint budget (G26)

Actual finite graph theorem, not a solution of Erdos552(ii). The new proof retains the occupancy counts of the private cells around an original vertex, and extracts an additional leading-order mixed-moment debit from the far-set coordinates. W103's rounded-cut attribution and the previous far-slot theorem are unchanged.

Let A be the adjacency of a simple C4-free graph, L its leave (distinct pairs with no common original neighbor), and d its minimum degree. Fix v, U=N_A(v), B=U intersect N_L(v), C=U-B, F=N_L(v)-U, f=|F|, r=g_v-d, s=sum_{w in F}(g_w-d), m=N-1-g_v. Write T=2e_L(N_L(v)), h=e_L(C,F), z=2e_A(F). For i in U define P_i=N_A(i)-(U union {v}), p_i=|P_i|, h_i=e_L({i},F), t_i=f-h_i. The induced graph on U is a matching, so p_i=g_i-1-a_i where a_i=|N_A(i) intersect U| is 0 or 1.

The P_i partition the vertices outside U, v and F: two different parents of an outside vertex would create a C4 with v. Each w in F has at most one neighbor in P_i (two would create a C4 with i); moreover it has one exactly when it has a common neighbor with i, since w has no original neighbor in U or v. For x_u=|N_A(u) intersect F| this proves sum_{P_i} x_u=t_i and sum_F x_u=z.

Define Psi(p,t)=p*q*(q-1)/2+q*r0 where t=p*q+r0, 0<=r0<p; Psi(0,0)=0. For integer coordinates of length p and total t, sum binom(x,2)>=Psi(p,t), with equality at q and q+1. This follows by summing (x-q)(x-q-1)>=0. For every integer k the supporting plane is 2 Psi(p,t)>=2k*t-k(k+1)p. Equality at an optimal k=floor(t/p).

Let P=sum_i Psi(p_i,t_i)+Psi(f,z). Since every pair in F has at most one common neighbor, and all common neighbors are either in the P_i or F, the EXACT collision ledger is sum_u binom(x_u,2)=binom(f,2)-e_L(F). Consequently
  P <= binom(f,2)-e_L(F).
By the already established exact commutator ledger T+2h=2e_L(F)+2z+2fr-2s, the new bound is
  T+2h <= f(f-1)-2P+2z+2fr-2s.
This holds for regular and irregular graphs, including empty cells and F. Independent cell thresholds are never weaker than a pooled threshold: for any integer k subtract the previous shifted-slot RHS R(k)=f^2+(2k+1-2kd+2r)f-2(k+1)s+k(k+1)m. The improvement is the sum of the nonnegative support gaps 2Psi(p_i,t_i)-2k*t_i+k(k+1)p_i and 2Psi(f,z)-2(k+1)z+(k+1)(k+2)f. Use sum_i t_i=df+s-z and sum_i p_i=m-f to check the identity. It therefore improves even the best previous single shifted k bound; equality requires every cell individually balanced. No claim of dominance over all previous global transport optimizations.

In the nearest regular bands d>=8, f<=3d/2 and p_i>=d-2, so f<=2p_i. Thus Psi(p_i,t_i)=(f-h_i-p_i)_+ exactly. The additional debit over pooling all P_i is twice min(sum_i (f-h_i-p_i)_+, sum_i (p_i+h_i-f)_+). This identifies concentrated missing parent incidences that the pooled estimate loses.

## Leading-order joint obstruction (all fixed offsets, regular or irregular)

Do not discard the potentially large mean-square of the coordinates inside F. If f>0, Cauchy gives sum_{F}x_u^2>=z^2/f. Thus the F part of the shifted integer gap is at least z^2/f-(2k+3)z+(k+1)(k+2)f (and at least zero). Put z^2/f=0 for empty F. Even the older shifted-slot proof, when retaining this gap, yields
  T+2h+z^2/f <= R(k)+(2k+3)z-(k+1)(k+2)f.
The new cell refinement may be added independently.

Take actual graphs with d -> infinity, fixed j>=0, N=(d+j)^2+floor((d+j)/2)+eta, eta in {0,1}. Put beta=2j+3/2, alpha_d=mean(g-d), tau_d=mean(b/d), kappa_d=tr(L^3)/(N*d^2), zeta_d=sum_v z_v/(N*d^(3/2)). Let x_v=f_v/d, and phi(x)={x}(1-{x}). All r_v are bounded in terms of j by g_v(d-1)<=N-1, and f_v=O_j(d). Induced F is C4-free, so z_v^2/f_v-z_v<=f_v(f_v-1), whence z_v=O_j(d^(3/2)). Choose k=floor(x_v), a uniformly bounded integer. Then R(k)/d^2=x_v-phi(x_v)+O_j(1/d), as all r_v,s_v=O_j(1),O_j(d). After summing and using h>=0,
  kappa_d + (1/(N*d^2))*sum_v z_v^2/f_v <= E(x_v-phi(x_v))+O_j(d^(-1/2)).

For completeness, degree-surplus mixing: A^2=J+diag(g-1)-L, with max leave degree O_j(d). For zero-sum y, ||Ay||^2<=O_j(d)||y||^2 (use absolute row-sum bound on L). Apply to r-alpha_d*1 to obtain E[(sum_{w~v} r_w/d-alpha_d)^2]=O_j(1/d). Counting distinct distance-two endpoints gives f_v=N-1-g_v(d-1)-sum_{w~v}r_w-b_v. Hence x_v=beta-r_v-alpha_d-t_v+o_{L2}(1), t_v=b_v/d. By Lipschitz periodicity of phi and integer r_v, E phi(x_v)=E phi(beta-alpha_d-t_v)+o(1), and E x_v=beta-2alpha_d-tau_d+o(1). Weighted Cauchy on f_v (empty F contributes zero) yields (sum z_v)^2<=sum f_v * sum z_v^2/f_v.

Along any convergent subsequence, write alpha,tau,kappa,zeta for limits and t for the limiting degree law. The new joint necessary condition is
  zeta^2 <= H*(H-E phi(beta-alpha-t)-kappa), H=beta-2alpha-tau >=0,
with H-E phi(beta-alpha-t)-kappa >=0 even when H=0. Equivalently for H>0, kappa+zeta^2/H <= H-E phi(beta-alpha-t).
Here zeta is the actual mixed far incidence sum, equivalently tr(A(Fmat)^2)/(N*d^(3/2)), Fmat=L-Bmat the far adjacency. This is a new joint obstruction with the leave third moment; the previous scalar clustering caps and signed fifth-moment caps still apply. No positive lower bound on zeta asserted.

For a={beta-alpha}, the scalar inequality t+phi(a-t)>=phi(a)+a*t+(t-a)_+ holds for t in [0,1]; differences are t(a-t) below a and (t-a)(1-t) above. Thus
  kappa+zeta^2/H <= beta-2alpha-phi(a)-a*tau-(tau-a)_+
if H>0. For regular triangle-free nearest-band witnesses H=1/2, tau=1, a=1/2, hence kappa+2*zeta^2<=1/4. The scalar profile kappa=1/8,zeta=3/10 passes kappa<=1/4 and the previous standalone signed-far cap zeta<=1/(2 sqrt(2)), but fails the joint bound (61/200>1/4). This profile is not a graph and is not claimed to pass every historical necessary test. In particular local induced far density cannot approach its maximum while leave triangle clustering stays positive. For high zeta this is a leading-order debit, unlike a fixed small partition arithmetic correction. No universal exclusion is obtained.

## Exact audit

Local executable erdos552_rooted_occupancy_audit.py SHA256 73a90c47c3fc39d0f5b2e14f850813c7df6d036c30ac40ded02f93bcb2b871aa and output JSON SHA256 2e63e7d8fc0d33d20034bd7af4227540122e3c4345f309625dbe38038f9cb890. Two executions byte identical: 167 actual graph controls (53 regular), 2212 roots, 10310 private cells, 787 strict improvements over the best previous shifted slot (517 regular, 34 nearest band), 14 strict improvements over separate pooled far/other occupancy (6 regular), 2081 equality cases, 63420 support checks. Graph collections overlap previous audits. New regular nearest-band graph6 IAiAjQCKG (N=10,d=3), root 0: f=2,z=2, cell sizes 1,2,1 and totals 1,1,2 (order may vary). Old best cap 6, new cap 4, actual T+2h=4, cell refinement contributes 2. Exact graph control, not large-order witness. The Python files are local attachments; not asserted as archived complete remote bytes. Independent helpers unavailable.

Auxiliary Lean module RootedOccupancy.lean formalizes private-cell uniqueness under unique-codegree hypotheses, integer rounding/support identities, dense far debit, weighted product transfer and fractional envelope. Full graph extraction and limits remain mathematical. No checker acceptance is claimed until actual receipt read.
