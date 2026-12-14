# G26: fractional-label variance transport and strict central-incidence clustering bound

Continuation of the paired far slots (59a5df38), cross-extreme mixing (79f11d3c), and arbitrary-shift pair transport (657137c7). Preserve W103's rounded-cut attribution. This is a mathematical graph deduction, not a proof of the Ramsey root. Separate Lean modules formalize the finite scalar/sum inequalities and the exact rational optimization.

## 1. Exact finite weighted transport
Use A, L, B=A∘L, C=A-B, F=L-B and D=BC as in far-slot-pair-transport.md. In particular D has zero diagonal and consists of directed mixed original wedges; D_uv+D_vu<=1. Write g_v, d, r_v=g_v-d, b_v, f_v, s_v=(Fr)_v, m_v=N-1-g_v, T_v=(L^3)_vv, h_v=e_L(N_C(v),N_F(v)), and the earlier exact shifted-slot cap R_v(k).

Fix an integer K and baseline k_v=K-r_v. Put R=sum_v R_v(k_v), c_v=(d-1)f_v+s_v-k_v*m_v, and T=sum_v(T_v+2h_v). The preceding binary-shift theorem gives, for every subset U of vertices,
  T <= R + 2 sum_{v in U} c_v - 2 sum_{u notin U,v in U} D_uv.
Let q be any vector in [0,1]^N. Select each vertex independently into U with probability q_v. Taking expectations is valid even for the empty/full subsets, and the diagonal of D is zero, so
  T <= R + 2 c^T q - 2 (1-q)^T BC q.                      (1)

Set x=B(1-q), y=Cq. Then W=(1-q)^T BCq=x^T y and x-y=b-Aq. The exact Cauchy variance identity gives
  4W >= (sum(x+y))^2/N - sum(x-y)^2.                      (2)
This follows from the nonnegative sum of squares of x+y minus its mean. W is also nonnegative. Thus (1) has a fully explicit lower bound on the previously unspecified transport debit. There is no rounding or random graph assumption. These formulas apply to any simple C4-free graph, regular or irregular.

## 2. Limit at every fixed offset
Take any sequence at N=(d+j)^2+floor((d+j)/2)+eta for fixed j>=0, eta in {0,1}, d→infinity. Row counting gives d<=g_v<=d+O_j(1) from g_v(d-1)<=N-1. The leave degrees are O_j(d). Since A²=J+diag(g-1)-L, every vector perpendicular to 1 satisfies ||Az||²<=O_j(d)||z||². Thus A/d acts, uniformly on bounded vectors, as mean projection up to o(1) in normalized Euclidean norm. This also proves the bilinear mixing of all bounded nonnegative weights used below.

Write E for the uniform vertex average or its subsequential limit, t=min(b/d,1), tau=lim E t, alpha=lim E r, beta=2j+3/2, K=floor(beta-alpha), a=beta-alpha-K, H=K-alpha, kappa=lim tr(L³)/(Nd²). Use the prior established far-slot asymptotics E R_v(k_v)/d²=H+E(a-t)^2+o(1), c_v/d²=a-t+o(1) in normalized mean square. For q_v in [0,1] let lambda=E q, m=E(tq), along a subsequence with the required limits. Since x/d-y/d=t-lambda+o(1) in normalized L² and E(x+y)/d=tau+lambda-2m+o(1), (1),(2) imply
  kappa <= H+E(a-t)^2 +2(a*lambda-m)
           - (1/2)*max(0,(tau+lambda-2m)^2-E(t-lambda)^2).       (3)
The nonnegative h_v term was dropped. In particular this provides a positive directed mixed-wedge cut lower bound in expectation whenever the expression inside the maximum is positive. This is a graph deduction using A-mixing and symmetric B,C, not a free scalar assumption.

## 3. Strengthened cross-extreme capacity
Specialize to nearest bands j=0, alpha=0, tau=1/2, so a=1/2, H=1. This includes regular graphs and asymptotically vanishing mean surplus. Let z=t-1/2, M=E|z|, V=E z². Put u=2(-z)_+, v=2(z)_+. Both are in [0,1], E u=E v=M. For any s,t in [0,1],
  s*t+s(1-s)t(1-t)<=min(s,t).
For each directed original edge the min is at most u at its B-end or v at its C-end: precisely
  A_ij min(u_i,v_j)<=B_ij u_i+C_ij v_j.
Summation followed by centered adjacency mixing yields, with L0=E[u(1-u)], H0=E[v(1-v)],
  M²+L0 H0 <= E[u t]+E[v(1-t)] = M-2V.
Define S=M-M²-2V. Then S>=0, L0 H0<=S and L0+H0=2(M²+S). This sharpens the earlier cross-extreme inequality S>=0.

There is also a useful weighted tail bound. For arbitrary w in [0,1]^N, exact nonnegative edge split gives w^T C1 >= w^T A u-u^T B1. Normalizing and mixing,
  E[w(1-t)] >= M E w - E[u t] = M E w-L0/2.
Choose w supported where t>1-M, and conclude E[(t-(1-M))_+]<=L0/2. Hence
  E[v(1-M-t)] = S-L0/2,
  E[v(1-M-t)_+]<=S.
All these identities apply also with t reflected to 1-t (and B,C exchanged). If reflecting, labels q are reflected by 1-q, preserving the covariance at tau=1/2. Empirical distributions on [0,1] may be taken to converge weakly. All displayed bounds can equivalently be applied to continuous weights first and then extended by bounded approximation. In the tail estimate one may directly choose finite weights at each graph; there is no unjustified interchange of limit and optimization.

## 4. Explicit strict improvement at central incidence
The previous independently optimal far slots and paired mixed-wedge ledger give
  kappa<=1+V-M,     kappa<=3/4+2V.                       (4)
Together with S>=0 these yield the earlier sqrt(7)-7/4=0.89575131... bound. The following strictly strengthens it.

Assume for contradiction kappa>=2239/2500=0.8956. From (4) and 2V<=M-M² on 0<=M<=1/2 we obtain
  22/125<=M<=89/500,    V<=183/2500.
Indeed the first lower endpoint fails M-M²>=kappa-3/4 and the upper endpoint fails 1-(M+M²)/2>=kappa. The variance bound follows by monotonicity of M-M². Moreover
  S<=min(M-M²-91/625, 522/2500-M-M²)<=201/1000000.
The two bounding parabolas cross at M=443/2500; the first increases on [0,1/2], the second decreases there. From L0 H0<=S and L0+H0=2(M²+S), the smaller defect is at most S/M²<=13/2000. Reflect t if necessary so L0<=13/2000.

We now construct a balanced fractional label q. Let q0=min(1,2v), q1=min(1,2u); their supports are disjoint. Since E q0,E q1<=2M<1/2, there is a constant c in [0,1] such that q=q0+c(1-q0-q1) has E q=1/2. It equals 1 when v>=1/2, and 0 when u>=1/2. Define J=E(zq). The ideal threshold label 1_{z>0} has covariance M/2. Its loss under q is bounded by
  M/2-J <= E[u 1_{0<u<1/2}]/2 + E[v 1_{0<v<1/2}]/2
           <= L0 + S/[2(1/4-M)].
The low-side inequality uses u(1-u)>=u/2 on u<1/2. The high-side inequality uses t<3/4 when 0<v<1/2 and the weighted tail bound E[v(1-M-t)_+]<=S. Since M<=89/500, the second loss is at most 7/5000. Consequently
  J>=22/250-13/2000-7/5000>=2/25.

For this balanced label lambda=1/2, m=1/4+J. Formula (3) gives, even if its variance debit is negative before clipping,
  kappa <= 1+V-2J - ((1/2-2J)^2-V)/2
        = 7/8+3V/2-J-2J²
        <= 223/250 = 0.892.
This contradicts 2239/2500. Therefore any such limiting actual graph sequence satisfies kappa<2239/2500. In particular its limsup is <=2239/2500. The argument does not prove nonexistence of such graphs; it constrains their leave clustering.

## 5. Exact scalar and graph controls
For the three-atom distribution t=0,1/2,33/40 with masses 7/40,289/520,7/26, respectively, M=7/40, V=231/3200 and tau=1/2. Its balanced label is q=0,120/289,1 on the atoms. J=7/80 and W/(Nd²) is bounded below by 107/12800. The previous two caps and cross-extreme inequality allow kappa=89/100 (prior cap 1431/1600); (3) rules it out (new cap 1127/1280). This is a scalar distribution, not a graph realization or a claim that it passes all earlier conditions.

Local exact Python audit erdos552_balanced_transport_audit.py SHA256 beb634c9fbb4b4ff4e5ba4774d198e5eb80543f02c0a3c1906d29d0b1ba69c24 and output SHA256 4e7ba9aceb9300d67321b821dd717af3687c52a04c3ec1e0302faa2afda7e72d. Two final executions byte-identical. 168 actual C4-free graph controls, 115 irregular, 12 nearest-band executions with repeats; 2520 weighted transport ledgers, 474 positive variance debits with mixed incidence, 1014 variance equalities, 168 min-capacity and 504 weighted tail ledgers, 10201 exact rational min checks and 45 feasible scalar grid checks. The prior rounding audit helper supplies graph generators. Local attachments only; no claim of remote archived audit bytes. One additional positive product-capacity control joins four disjoint GF(5) polarity graphs by three bridges between vertices whose original incident edges are all triangle-covered. It is C4-free, N=124,d=5, and the extra product term is 120/625 in the unnormalized weighted edge sum. It is irregular and not a target-order witness. The exact analytic inequalities, not the grid, establish the universal real-scalar contradiction.

## 6. Scope
The original graph extraction and asymptotic transfers remain mathematical. The scalar lemmas are separately checked by the strict pinned workflow. This advances the latest pair-transport frontier without replaying historical private-pair or small leave-component classifications. The unrestricted infinitely-many-orders theorem for every positive c remains open.
