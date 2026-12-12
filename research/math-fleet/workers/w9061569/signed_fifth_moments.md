# Signed fifth-moment obstruction at near-square orders (G25)

This note extends the independent signed-cubic-moments work. It concerns actual
simple C4-free graphs; no prescribed leaf is asserted realizable. W103's
regular-factor reduction and rounded indicator cuts retain their attribution.
The canonical Ramsey root remains open.

## 1. Exact graph identities, including irregular graphs

Let A be the adjacency matrix, n the order, g the degree vector, L the leave
adjacency (off-diagonal entries 1 exactly when a pair has no common original
neighbor), ell=L1, b_v=sum_u A_vu L_vu, tau=tr(A^3), and H=tr(AL^2).
All vectors and traces use ordered incidence conventions. Put D0=diag(g-1).
Then A^2=D0+J-L. In particular:
* tau=sum g-sum b;
* tr(A^4)=2 sum g^2-sum g;
* H=sum_v 2 e_G(N_L(v)) >= 0;
* tr(A^5)= n sum g + 2 sum g(g-1) - 2 sum g ell
  - 2 sum (g-1)b + H.

For the last identity expand tr(A(D0+J-L)^2). Cyclicity of trace pairs the
cross terms. tr(AD0^2)=0, tr(AJ^2)=n sum g, tr(AD0J)=sum g(g-1),
tr(AJL)=sum g ell, and tr(AD0L)=sum (g-1)b.
The fourth trace follows from the off-diagonal zero-one entries of A^2.

For any leave neighborhood of size k, let m be the sum of original degrees
in its induced original graph. Codegrees <=1 give sum t_i(t_i-1)<=k(k-1),
and Cauchy gives m^2<=k*m+k^2(k-1). This implies m<=k(1+sqrt(k))
(including k=0). Hence H<=n K(1+sqrt(K)) for K=max ell.
These are genuine graph bounds, not spectral template assumptions.

## 2. Exact regular centered ledger

Let G be d-regular, n=d^2+h, k=n-1-d(d-1), q0=4d+1, B=2A+I.
Remove the principal root 2d+1 from the odd moments, defining T_i=tr(B^i)-(2d+1)^i.
The exact formulas are
T1=n-2d-1,
T3-q0*T1=8*tau+4*d*(2*h-d),
T5-2*q0*T3+q0^2*T1=32*H-16*d*h*(2*h-d).

Indeed, the irregular formula specializes to
tr(A^5)=nd(n+2(d-1)-2k)-2(d-1)(nd-tau)+H.
The binomial expansion of B^5 has trace
n+40nd+80tau+80nd(2d-1)+32tr(A^5).
Substituting gives the displayed identities by polynomial algebra.
The regular ledger and cubic gap are kernel-checked in SignedFifthMoments.lean.

Consequently
T1*T5-T3^2 =
 T1*(32H-16dh(2h-d)) - (8tau+4d(2h-d))^2.

## 3. Negative net split trace mass for arbitrary minimum-degree witnesses

Consider any sequence of C4-free graphs with minimum degree d -> infinity,
n=d^2+a*d+O(1) for fixed a, in particular a=2j+1/2 for either band
n=(d+j)^2+floor((d+j)/2)+eta with fixed integer j>=0, eta=0 or 1.
Assume tau/(nd) -> rho in [0,1]. Write beta=a+1=2j+3/2 for those bands.

The maximum degree is d+O(1): a row of A^2 has sum
sum_{u in N(v)}g_u <= n-1+g_v, so (d-1)g_v<=n-1.
Also ell<=K=n-1-d(d-1)=beta*d+O(1).
Let alpha be the mean of g-d, bounded but not necessarily convergent.
For x perpendicular to 1, ||Ax||^2 <= (max g-1+K)||x||^2.
Therefore all except the principal eigenvalue lambda of A have absolute
value <= M_A=sqrt(max g-1+K), by the min-max principle for A^2.
The principal eigenvalue is at least the mean degree d+alpha. To obtain
lambda=d+alpha+O(1/d), decompose into span(1) and its orthogonal complement.
The centered compression has norm <=M_A, while the off-diagonal block
has squared norm equal to degree variance O(1). Schur complementation
at lambda gives 0<=lambda-(d+alpha)<=O(1)/(lambda-M_A).
No irreducibility assumption is needed; the principal root is simple for
large d by the singular-value bound.

The exact graph identities imply, uniformly in bounded alpha,
sum g ell = n[(a+1-2alpha)d^2+O(d)],
sum (g-1)b = n[(1-rho_d)d^2+O(d)], rho_d=tau/(nd),
H=O(nd^(3/2)).
Indeed sum ell=n(n-1)-sum g(g-1), and g=d+O(1).
It follows that tr(A^5)=d^5+(5alpha-2+2rho_d)d^4+O(d^(7/2)).
Since lambda^5=d^5+5alpha*d^4+O(d^3), the alpha terms cancel.
Also tr(A^4)=2d^4+O(d^3).

With T_i=tr(B^i)-(2lambda+1)^i, the resulting limits are
 T1/n -> 1,
 T3/(nd) -> 4+8rho,
 T5/(nd^2) -> 16+64rho.
Thus (T5-T3^2/T1)/(nd^2) -> -64rho^2.
This argument applies to irregular graphs without reducing them to regular
graphs, and does not assume any limit of alpha.

For each distinct nonprincipal squared eigenvalue q of B, let w_q be the
net trace weight sqrt(q)*(multiplicity(+sqrt(q))-multiplicity(-sqrt(q))).
Then T1=sum w_q, T3=sum q*w_q, T5=sum q^2*w_q. Zero squared eigenvalues
(if present) carry zero weight. A nonsplit rational sector (sqrt(q) not in
Q(q)) has w_q=0, by the conjugation that changes the sign of the root.
In particular a nonzero w_q requires a split sector, and nonzero opposite
sign weights at a fixed q have already been cancelled in this definition.

Define W_- = sum_q max(-w_q,0), and S_- = sum_q max(m_-(q)-m_+(q),0).
Let S be the nonprincipal split-sector dimension (or replace it by the smaller
total unmatched multiplicity sum |m_+-m_-|).
Put qbar=T3/T1; T1>0 for sufficiently large d.
All q lie in [0,M^2], M=2M_A+1. Hence
 T5-T3^2/T1 = sum_q w_q(q-qbar)^2
 >= -max(|qbar|,|M^2-qbar|)^2 W_-.
Also M*S_- >= W_- and M*S >= T1+2W_-.

Let C=max(4+8rho, |4(beta+1)-(4+8rho)|). C>0.
We conclude:
 liminf W_-/n >= 64rho^2/C^2,
 liminf S_-/d^(3/2) >= 64rho^2/(2sqrt(beta+1) C^2),
 liminf S/d^(3/2) >= (1+128rho^2/C^2)/(2sqrt(beta+1)).
For rho>0 there must be both positive and negative NET weights, on
distinct squared eigenvalues. This is stronger than merely requiring
negative eigenvalues, since all exact +/- pairs have already been removed.
In particular one distinct split squared eigenvalue with nonzero net weight
is impossible for any triangle-rich sequence at these orders.

At j=0, rho=1, C=12 and the first bound is 4/9; the last is 17/(9sqrt(10)).
At rho=1/2, C=8 and the first bound is 1/4; the last is 3/(2sqrt(10)).
These limits do not exclude arbitrary witnesses: general graphs may have
many split sectors, and rho can be zero.

## 4. Explicit finite theorem for regular witnesses

At even d>=144, n=d^2+d/2+eta (eta=0 or 1), suppose tau>=nd/2.
Then K=k<=3d/2, T1=n-2d-1 is positive and <=n, and H<=nd^2/4.
For the last bound, k+k^(3/2)<=d^2/4 for d>=144: after dividing by d,
3/2+(3/2)^(3/2)*sqrt(d)<=d/4, since sqrt(d)>=12 (or square directly).
The correction 16dh(2h-d)>=0 and T3-q0*T1>=4nd.
The exact centered ledger yields T1*T5-T3^2<=-8n^2d^2, hence
T5-T3^2/T1<=-8nd^2. This algebraic step is kernel-checked.

Also M^2<=(2sqrt(5d/2)+1)^2<=11d (use (d-1)^2>=40d).
The triangle bound tau<=nd and exact cubic gap show 0<qbar<=13d:
(4d+1)T1+8nd+8d*eta<=13d*T1.
For example T1/n>=1-2/d-1/d^2; direct substitution proves the bound
for both eta and all d>=144. Thus |q-qbar|<=13d for each nonprincipal q.
It follows W_->=8n/169 and S_->=8n/(169sqrt(11d)).
This is an explicit finite obstruction independent of any asymptotic limit.

## 5. Two-sector obstruction in the triangle-free lower band

At even d>=4, n=d^2+d/2, tau=0, T1>0. If there are exactly two distinct
squared eigenvalues a1,a2 carrying nonzero net weights, then the recurrence
T5=(a1+a2)T3-a1*a2*T1 gives
 32H=-(a1-q0)(a2-q0)T1.
Therefore a1<=q0<=a2 after ordering. Their product of distances from q0
is at most 32n*k(1+sqrt(k))/T1=O(d^(3/2)); at least one of the distances
is O(d^(3/4)). If one equals q0 then H=0. For a single squared value the
same conclusion H=0 holds. Geometrically H=0 means every leave neighborhood
is independent in the original graph. This is a new fifth-trace condition
in addition to the first/cubic trace restriction. It does not rule out the
degree-20 order-410 clique-distance candidate.

## 6. Verification and limitations

The seven scalar and finite-sum declarations in SignedFifthMoments.lean were
accepted by the pinned Lean 4.33.1 checker, run 49012172972, job 150753822288.
The full graph extraction and asymptotic argument above are mathematical,
not an end-to-end Lean proof. The exact audit checks atlas and polarity
graphs, Petersen, Hoffman--Singleton, binomial and trace ledgers, leave
neighborhood capacity, polynomial factor cancellation and finite thresholds.
No universal forbidden orders or new canonical prize solution are claimed.
