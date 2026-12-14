# G26 continuation: exact interval-constrained mixed-wedge transport

Continuation of arbitrary-shift pair transport (657137c7) and balanced far transport (be065a87). W103's rounded-cut attribution is preserved. This is a necessary-condition theorem, not the Ramsey root.

## 1. Finite graph theorem

Let A be the symmetric adjacency matrix of a simple C4-free graph, g=A1, B=A∘L the triangle-free original edges, C=A-B, b=B1, and q in [0,1]^N. Retain the earlier definitions of R,c_v,T and the exact fractional-label upper bound
    T <= R + 2 c^T q - 2 W,
    W=(1-q)^T BCq.
For avoidance of notation collision, write p=Aq, w=Bq, x=B(1-q)=b-w, y=Cq=p-w, h=x+y=b+p-2w, r=x-y=b-p. Symmetry gives W=x^T y.

Since 0<=w<=b, 0<=w<=p and 0<=p-w<=g-b, the actual original-edge row capacity gives
    l_v=|b_v-p_v| <= h_v <= u_v=g_v-|b_v+p_v-g_v|.
Indeed max(0,b+p-g)<=w<=min(b,p), exactly equivalent to this interval. This does not use regularity, spectral integrality or any restriction on leave degree. For a label range [a0,a1] one can further replace these endpoints by max(b+p-2a1*b,b-p+2a0*(g-b)) and min(b+p-2a0*b,b-p+2a1*(g-b)); the same proof below applies.

Let E denote uniform vertex average and S=E h. For every real center z, let
    delta(z)=E[(l-z)_+^2+(z-u)_+^2]-(z-S)^2.
The pointwise distance from z to [l,u] is a lower bound for |h-z|. Also E(h-z)^2=E(h-S)^2+(z-S)^2. Thus
    E(h-S)^2 >= delta(z).
Using 4xy=h^2-r^2 gives the new exact transport inequality
    4W/N >= S^2-E r^2+delta(z)   for every real z.
In particular delta(S)>=0, so this contains the earlier variance debit. Since W>=0, the strengthened fractional far-slot cap is
    T <= R+2 c^T q - (N/2) max(0,S^2-E r^2+delta(z)).
No probabilistic approximation was made after the established fractional-label averaging.

## 2. Sharp interval relaxation, including equality

Write clamp(z,l,u)=min(u,max(l,z)). Since E l<=S<=E u, the continuous nondecreasing function z↦E clamp(z,l,u) reaches S. For finite vertices one can take z between min l and max u; the same existence argument works for bounded limiting interval distributions. For any such z*, h*=clamp(z*,l,u) has the prescribed mean and
    E(h*-S)^2=delta(z*).
Consequently sup_z delta(z) is exactly the minimum variance over all h in the given intervals with mean S. This is not an assertion that a minimizing h is realizable by a graph or by the same q. For the actual h, equality in this interval bound holds iff h_v=clamp(z*,l_v,u_v) for every v: the interval distance minimizer is unique and the summed nonnegative differences must all vanish. The stronger bound thus has explicit equality restrictions on original-edge row capacities. The optimum for finite rational data is rational and obtained by sweeping the breakpoints l_v,u_v of the piecewise-linear clamp average. This supplies an exact computable non-disposable debit rather than merely a different numerical choice of a prior scalar bound.

## 3. Every fixed Ramsey offset

Use the same assumptions and proved mixing/slot asymptotics as balanced-far-transport.md. N=(d+j)^2+floor((d+j)/2)+eta, fixed j>=0, eta in {0,1}, d→infinity. Row counting gives g=d+O_j(1), and centered A/d acts as the mean projection with normalized L2 error o(1) uniformly on bounded vectors. For clipped t=b/d, tau=E t, lambda=E q, m=E(tq), alpha=E(g-d), beta=2j+3/2, K=floor(beta-alpha), a=beta-alpha-K, H=K-alpha, and kappa=lim tr(L^3)/(Nd^2), take subsequential limits. After normalization by d the intervals have endpoints
    L(t)=|t-lambda|, U(t)=1-|t+lambda-1|,
and S=tau+lambda-2m. This follows from the mixing estimate, the Lipschitz absolute value and boundedness; squared distance to a bounded interval also converges in mean for each fixed bounded center z. The old term E r^2/d^2 converges to E(t-lambda)^2. Thus for every fractional label q and real z,
    kappa <= H+E(a-t)^2+2(a*lambda-m)
             - (1/2) max(0,S^2-E(t-lambda)^2
                  + E[(L(t)-z)_+^2+(z-U(t))_+^2]-(z-S)^2).
A bounded limiting distribution and a center chosen by the clamp mean are allowed by taking subsequences, not interchanging an uncontrolled limit and optimization. With z=S this strengthens balanced transport for every distribution and q. It also works for irregular graphs with bounded degree surpluses and vertices of zero or arbitrary leave degree. The discarded h_v cross correction in T remains nonnegative as before.

## 4. Exact strict separation and controls

Use the inherited three-atom scalar law t=0,1/2,33/40 with masses 7/40,289/520,7/26 and balanced labels 0,120/289,1. It has S=13/40, lambda=tau=1/2, V=231/3200 and J=7/80. The old fixed-label cap is 1127/1280. The new center z*=78/289 makes the clamp mean S (the respective clamp values are 1/2,78/289,13/40). The new variance debit is
    (7/40)(1/2-78/289)^2+(7/26)(13/40-78/289)^2-(78/289-13/40)^2
      =6517/924800.
Therefore the new cap is 810999/924800≈0.8769452855, strictly below 879/1000, which was allowed by the previous cap at this label. This is a scalar separation at the same label, not a graph construction, not a claim it passes all earlier labels, and not a universal central-incidence improvement over the earlier optimized theorem.

Actual graph controls independently give strict finite improvements over the old bound at the same label. In an expanded Petersen graph (one vertex expanded to a triangle; N=12,d=3, regular, mixed triangle incidence), q_i=i/12 under the generator's vertex order and K=0 gives old cap 160, new cap 17221/108, actual T=66. An actual near-band order-six min-degree-two graph (networkx graph atlas 127, q constant 1/2,K=0) gives old cap 49/6, new cap 8, actual T=0. Neither is a large-order witness.

The exact local Python audit executed twice with byte-identical output after correcting a rational-zero coercion in the cap computation. It uses 166 genuine C4-free graph controls, 114 irregular, 830 weighted ledgers, 11010 interval coordinates, 2490 far-slot cap checks, 477 strict fixed-label cap improvements, 496 positive interval debits, 278 improvements of optimal center over the mean center, 764 projection equalities, and 2380 pointwise rational checks. Source SHA256 cb0e360bc6383d50ab2005addd96923c32975c5461a934cad1b9c8eddb49b981; result SHA256 257f95d8ba708ee4e623427b2cba57f89def4c81b9e6d320f6fa23222625c5cc. Attachments use earlier graph-generator helper; no remote audit bytes claimed here.

## 5. Formal scope and open target

IntervalFarTransport.lean contains five finite scalar/sum declarations (capacity, distance, pointwise, finite sum, rational separation) submitted to the existing pinned checker pattern. The clamp optimum, graph extraction and asymptotic transfers are mathematical, not claimed as Lean graph-level verification. This exact transport result strengthens previous far-slot inequalities but does not prove universal forbidden orders for every positive c. The unrestricted root remains open.
