# Closed-leave trade separation at high-class saturation (G27)

The graph-level argument below is mathematical. The companion module formalizes the pointwise integer trade inequality, sum, rectangular incidence bound, bad-column correction, robust dichotomy and transitivity. Do not count prior W103 rounded cuts, G16 isolate classification, or G27 commutator rank as new.

Let A be adjacency of any finite simple C4-free graph, L its zero-common-neighbor leave (off diagonal), g the degree vector, D0=diag(g-1), J all ones. A^2=J+D0-L. Consequently
  AL-LA=AJ-JA+AD0-D0 A,
  (AL-LA)_{zv}=(g_z-g_v)(1-A_{zv}).

Let H be any set of vertices of one degree D, and v,w of common degree D-r, integer r>=1. Put T_v=L(v)+r copies of v, a multiset (analogous T_w). For each z in H its A-incidence to T_v equals r+R_v(z), with R_v(z)=(LA)_{zv}>=0. Write t_x=|N_A(x) intersect H| and E_v=sum_z R_v(z). Cancel the common multiset of T_v,T_w to get disjoint-support differences X,Y with sizes a,b counting multiplicity. At z write alpha,beta,gamma for incidence to X,Y,common. Then alpha+gamma=r+R_v and beta+gamma=r+R_w. Pointwise alpha<=alpha*beta+R_v: if beta>=1, trivial; if beta=0 then gamma=r+R_w>=r so alpha<=R_v. Interchange v,w for beta.

Distinct columns x in X,y in Y have at most one common original neighbor, so sum_z alpha beta<=ab, including multiplicities by expanding the sums. Thus the new exact two-sided trade ledger is
  sum_{x in X} t_x <= ab+E_v,
  sum_{y in Y} t_y <= ab+E_w,
  sum_X t_x - sum_Y t_y = E_v-E_w.
In the clean case E_v=E_w=0 and r=1, the active columns on each closed leave row partition H into disjoint original-neighbor sets. After cancelling common columns, these two partitions of the remaining set have all intersections of size <=1. Every nonempty difference column on one side therefore requires at least t_x distinct columns on the other. More generally for r=1, t_x<=b+sum_{z in N_A(x) intersect H} R_v(z) for x in X: each z incident to x either has beta>=1 (then assign to one distinct opposite column; codegree<=1 prevents repeating it) or has R_v(z)>=1. Empty difference sets allowed.

If t_x>=s on all except B bad columns and the total bad multiplicity in T_v is at most h_v, then sa<=ab+E_v+s*h_v, and sb<=ab+E_w+s*h_w. For any delta>0 with s>=2delta and both error terms <=delta^2, either a,b<delta or both a,b>=s-delta. Indeed a>=delta implies s-b<=delta^2/a<=delta, so b>=s-delta>=delta and the symmetric inequality forces a>=s-delta. The alternative starting from b is identical.

## Fixed-offset structural theorem

Consider minimum-degree d graphs at N=d^2+O(d) (in particular every fixed Ramsey offset), d->infinity. Assume the maximum degree class H of degree D has positive limiting density z>0 and total leave incidence sum_H ell=o(Nd). Surpluses g-d are bounded by the pairwise codegree bound D(d-1)<=N-1, and ell_max=O(d). On the centered subspace, ||Ax||^2<=max(g-1+ell)||x||^2=O(d)||x||^2 by A^2=J+D0-L and 2|x_i x_j|<=x_i^2+x_j^2. Apply this to 1_H-|H|/N and g-mean(g). Thus all except o(N) vertices have t_x/d=z+o(1) uniformly and ell_v=[N-1-g_v(mean(g)-1)] +o(d) uniformly. The positive-density high class and its assumed small total leave incidence give N-1-D(mean(g)-1)=o(d). Hence a typical vertex of degree D-r has ell_v=r*d+o(d) (also for r=0).

Choose the thresholds tending to zero sufficiently slowly so the exceptional set B of columns with t_x<(z-o(1))d is o(N). Since each column is in O(d) closed-leave multisets, sum_v h_v=o(Nd); discard o(N) rows to make h_v=o(d) uniformly. Also sum_v E_v <=D sum_{z in H} ell_z=o(Nd^2), so discard o(N) further rows to make E_v=o(d^2) uniformly. The multiset diagonal weight r is bounded uniformly. Now s=(z-o(1))d and choose delta=o(d), positive, with all errors <=delta^2 and 3delta<s. For each common lower degree class, the two-sided trade dichotomy makes all pairs of typical closed leave rows either Hamming distance o(d), or distance >=(2z-o(1))d. Multiset vs ordinary L or L+I changes the distance by O(1). The small-distance relation using the multiset distance <2delta is transitive: the triangle inequality gives <4delta, while the alternative is >=2(s-delta)>4delta. Hence the typical vertices in each lower class partition into near-twin classes. All typical high vertices form one class (leave rows o(d)). Distinct original degree classes have row-size difference at least (1-o(1))d. Consequently there is a canonical-for-the-chosen-threshold partition of all but o(N) vertices with within-class Hamming diameter o(d) and between-class Hamming distance >=(min(1,2z)-o(1))d. This uses no lower bound on triangle-free incidence or clustering. The conclusion is conditional on high-class near-zero leave incidence, not universal for all profiles.

## Nearest-band saturation: a leading-order partition impurity debit

For N=d^2+floor(d/2)+eta, eta=0,1, all sufficiently large degrees are d,d+1 by D(d-1)<=N-1. If p=|H|/N->1/2 then sum_H ell=o(Nd) follows automatically: ell_h=N-d^2-t_h, and t_h/d->1/2 in mean square from the centered norm bound. Thus the partition above exists, typical low rows have size d+o(d), typical high rows o(d); distinct typical classes have distance >=(1-o(1))d and <=(2+o(1))d.

For ANY partition Pi of all vertices let P be its orthogonal indicator projection and I(Pi)=||L(I-P)||_F^2 (the prior within-cell impurity). For typical set V* and new classes C, define
  M(Pi)= (1/N) sum_{S in Pi} (|S|-max_C |S intersect C|),
  U(Pi)= (1/N) sum_{S in Pi} (|S intersect V*|^2-sum_C |S intersect C|^2)/|S|.
Take max=0 if no typical member. The exact row-pair variance identity for symmetric L is
  I(Pi)=sum_S [1/(2|S|)] sum_{v,w in S} |L(v) symmetric_difference L(w)|.
All pairs involving exceptional vertices contribute o(Nd) uniformly over Pi, since ell_max=O(d). Within-class typical distances are o(d) uniformly. Hence
  (1/2-o(1))*U(Pi) <= I(Pi)/(Nd) <= (1+o(1))*U(Pi)+o(1).
If t=|S intersect V*| and m=max_C |S intersect C|, then sum_C c_C^2<=tm, so (t^2-sum c_C^2)/|S| >= (t-m)-(|S|-t); also <=2(t-m). Summing gives M-2|V\V*|/N<=U<=2M. Thus
  (1/2-o(1))*M(Pi)-o(1) <= I(Pi)/(Nd) <= (2+o(1))*M(Pi)+o(1).
This is an Nd-scale stable obstruction for partitions mixing a positive fraction of inequivalent typical vertices, including at tau=0. It is NOT a universal Nd-scale error for every low-rank approximation: the near-twin partition itself (exceptions singleton) has I=o(Nd), but may have order N classes. Indeed the earlier G27 partition-residual inequality I/(Nd)>=6 tau^2-o(1) for partitions into o(N) cells implies, if tau>0, the new near-twin partition must have Omega(N) cells (otherwise pass to a subsequence). No new claim on that previous inequality's proof.

Neither a regular-case exclusion nor the root follows. In particular low-incidence witnesses whose low rows have many distinct classes are not ruled out, and the trade proof does not establish any positive universal lower bound on tau. The new result is the robust pairwise rigidity and its conditional leading-order partition impurity cost. No comprehensive external novelty claim.

## Large near-twin class mass (using the earlier G27 projector debit)

Continue at nearest-band saturation. Let m_d be ANY integer threshold tending to infinity. Select only the typical low-degree near-twin classes C with |C|>=m_d; let q_d be their total vertex fraction in the original N vertices. Project orthogonally onto their normalized indicators (and onto nothing else), calling this projection E. Its rank is at most N/m_d=o(N). For each such class,
  ||L 1_C||^2/|C| = sum_{v in C} ell_v - (1/(2|C|)) sum_{v,w in C} |L(v) symmetric_difference L(w)|
                   = |C|(d+o(d)).
The uniform typical row sizes and within-class diameter justify summing these estimates, even for a varying collection of classes. Consequently tr(E L^2)/(Nd)=q_d+o(1).
By (5),(6) of partition_residual_capture.md, applied to this arbitrary projection (using the global inequality (4) in that note at saturation, not requiring a full partition), every convergent subsequence obeys
  lim q_d + lim tr((I-E) C_L)/(Nd) + 6 tau^2 <= 1/2.
The cube term is nonnegative since C_L is positive semidefinite. In particular limsup q_d <= 1/2-6 tau^2 whenever tau converges. At least 6 tau^2 of the total vertex mass must therefore lie in typical low-degree near-twin classes of size <m_d, in the liminf sense. For example tau>=1/5 forces at least 24% of all vertices (48% of the limiting low-degree population) into such small classes. This strengthens the mere count of classes and remains a conditional result; tau=0 does not force positive small-class mass. No new spectral lemma is being asserted beyond the cited earlier G27 theorem.
