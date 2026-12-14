# Leave-neighborhood diagonal/zero-slot rounding (G26)

Research scope: Erdős 552(ii), actual simple C4-free minimum-degree graphs.
This is a new application/refinement of W103's rounded integer cut inequality, not a claim to discover that inequality. It uses the original adjacency of the vertex indexing a leave neighborhood and does not presume regularity. No prize solution.

## Exact identity

Let A be the adjacency matrix, L the simple leave graph (distinct pairs with no common A-neighbor), g_v the original degree, d=min g, ell_v=deg_L(v), and r_v=g_v-d. Write b_v=|N_A(v)∩N_L(v)|, the number of triangle-free original incidences at v. Put s_v=sum_{w∈N_L(v)} r_w, T_v=2 e_L(N_L(v)), m_v=N-1-g_v. All are integers. Define c_u=(AL)_{uv}=|N_A(u)∩N_L(v)|.

Then c_v=b_v and c_u=0 for every u∈N_A(v): if u is adjacent to v, any w∈N_A(u) distinct from v has the common neighbor u with v; w=v is not a leave neighbor of v. Thus, removing v and its original neighbors leaves exactly m_v coordinates. On these coordinates,
  sum c_u=d ell_v+s_v-b_v,
  sum c_u²=ell_v²+(d-1)ell_v+s_v-T_v-b_v².
The second identity follows from A²=J+diag(g-1)-L, applied to the indicator of N_L(v). It holds also for irregular graphs, and even when ell_v=0.

For every integer k, each c_u has (c_u-k)(c_u-k-1)>=0. Summing gives the **exact** identity
  ell_v²-(2kd+1)ell_v-2k s_v+k(k+1)m_v
      -T_v-b_v(b_v-2k-1)
    = sum_{u∉{v}∪N_A(v)} (c_u-k)(c_u-k-1) >=0.     (1)
Equality iff all retained coordinates lie in {k,k+1}.

The usual all-coordinate W103 cut gives T_v <= ell_v²-(2kd+1)ell_v-2k s_v+k(k+1)N. The new bound improves this RHS by
  k(k+1)(g_v+1)+b_v(b_v-2k-1)
  = k(k+1)g_v+(b_v-k)(b_v-k-1) >= k(k+1)g_v.
The d known zero coordinates can also be obtained for a square regular binary nonsymmetric Gram factor; the additional diagonal debit beyond those zeros uses the actual original incidence b_v. We do not claim separation from all prior binary Gram or signed tests.

For a d-regular triangle-free graph b_v=d, s_v=0 and N=ell+1+d(d-1); k=1 in (1) simplifies exactly to
  2 e_L(N_L(v)) <= (ell-d)(ell-d+1).
This includes Moore graph positive controls ell=d, and does not assume near-band order.

## Fixed-offset asymptotic law

Fix j>=0 and eta∈{0,1}; N=(d+j)^2+floor((d+j)/2)+eta, d→∞, beta=2j+3/2. Let alpha_d=mean r_v. Work on a convergent subsequence alpha_d→alpha. The degree bound g_v(d-1)<=N-1 shows all r_v bounded by a constant depending on j. The exact row ledger is
  ell_v+(d-1)r_v+sum_{w∈N_A(v)}r_w=N-1-d(d-1).
The centered norm bound from earlier W18 work follows from A² above and max leave degree O_j(d): for x perpendicular to 1, ||Ax||² <= (D-1+max ell)||x||²=O_j(d)||x||². With x=r-alpha_d*1, this implies
  mean (ell_v/d - (beta-r_v-alpha_d))²=O_j(1/d).
In particular mean ell_v/d=beta-2alpha_d+o(1).

Write phi(x)=frac(x)(1-frac(x)), continuous 1-periodic, Lipschitz. Select k=floor(ell_v/d) in (1). All k bounded; s_v=O_j(d), b_v<=D, m_v=d²+O_j(d). Divide by d²:
  T_v/d²+(b_v/d)²+phi(ell_v/d)<=ell_v/d+O_j(1/d).
Indeed x²-2kx+k(k+1)=x-phi(x) on [k,k+1]. Average the local inequalities, note sum_v T_v=tr(L³), and use the periodic Lipschitz property and the mean-square estimate. Defining kappa_d=tr(L³)/(N d²), we obtain the new unconditional joint cap
  kappa_d + mean (b_v/d)² + phi(beta-alpha_d)
       <= beta-2alpha_d+o(1).                            (2)
It is valid for every actual graph sequence, regular or irregular, at every fixed offset. W103 alone gives the same local rounding without the normalized b_v² term. The usual unrounded A L norm ledger charges b_v² but not the positive lattice correction. This couples them.

Nearest bands j=0: for d large g_v∈{d,d+1}; p_d=alpha_d is the high-degree mass, lim p∈[0,1/2]. The last fact follows from high-vertex ell_v>=0 and concentration ell_v/d≈1/2-p, when p>0. Here phi(3/2-p)=1/4-p², so
  kappa + mean-square triangle-free incidence <= 5/4-2p+p².
For triangle-free regular sequences kappa<=1/4. For regular graphs more generally kappa+(1-rho)²<=5/4, where rho=lim tr(A³)/(Nd) is triangle-edge incidence. If kappa→5/4 then rho→1. For irregular graphs with p>0, mean b_high/d<=1/2-p by b_v<=ell_v and concentration. Write tau=lim mean b_v/d and low/high class means a,b. Then
  (1-p)a²+p b²=tau²+p(1-p)(a-b)²
      >= tau²+p/(1-p)*(tau+p-1/2)_+².
Hence
  kappa+tau²+p/(1-p)*(tau+p-1/2)_+²<=5/4-2p+p².
The same statement at p=0 follows without conditional means. No division by zero as p<=1/2.

Scalar strict control (not an actual graph): regular nearest-band, b_v/d→2/5, kappa→23/20. It obeys the separate W103 rounded cap kappa<=5/4 and unrounded cap kappa+4/25<=3/2, as well as the asymptotic trivial complement-clique cap (3/2-2/5)²=121/100, but violates the joint cap kappa<=109/100. No claim all earlier necessary conditions pass.

## Verification scope

Exact local audit on actual graph atlas, cycles, Petersen, Hoffman–Singleton, a previously used near-band graph6 control, projective-plane incidence graphs and polarity graphs. 148 graph executions, 114 irregular, 1764 local ledgers, 8820 exact gap identities (1361 equalities), 8195 strict plain-cut improvements, 2878 positive diagonal debits, 793 regular triangle-free checks. Includes 12 nearest-band executions (some isomorphic/repeated). Python re-executed twice byte-identically. Source SHA256 94611b9e4c5c6dc810a6d94f099f8a6b3e2fc390127b3803cfebf97b12943d28; output SHA256 ace386ce3e2002443ca1423d3fe4301df3cca16193a909c437c69428c685d090. The source/result are attached to the research response; no unverified archive-byte claim.

Lean module LeaveNeighborhoodRounding checks the integer pointwise and finite-sum rounding, exact local scalar implication, improvement, triangle-free cap, class algebra and strict profile exclusion. The graph extraction, degree-class mixing and limiting arguments are mathematical. No universal forbidden-order contradiction follows; the root remains unresolved.
