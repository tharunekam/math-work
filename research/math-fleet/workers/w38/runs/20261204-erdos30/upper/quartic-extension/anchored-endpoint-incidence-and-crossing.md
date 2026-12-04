# Endpoint incidence and a triple statistic for genuine Sidon sets

Let A={a_1<...<a_k} be a Sidon set of integers and let D be its positive ordinary differences. Each d in D labels one oriented edge i→j of the complete graph on its marks, with i<j and a_j-a_i=d. A missing label has no edge. The following identities retain the shared endpoints discarded by an optimization over difference occupancies alone.

## 1. The degree-six incidence relation

Let B have one row per mark and one column per possible positive difference. The column for an occupied d is minus the coordinate vector of its lower endpoint plus that of its upper endpoint; the other columns are zero. Put K=B^T B. Then

BB^T=kI-11^T,
K^2=kK,   diag(K)_d=2P_d,   rank(K)=k-1

for k>=1. The first equality is the Laplacian of the complete graph. Every off-diagonal entry of K is zero unless the distinct edges share a mark, when it is plus or minus one according to their orientations.

In site-indicator coordinates with zero extension beyond the interval, define

s_(i,d)=X_(i-d)-X_(i+d),
B_(i,d)=X_i s_(i,d).

Boolean reduction gives

K_de=sum_i X_i s_(i,d)s_(i,e),

a polynomial of degree at most three. Thus K^2=kK becomes a degree-at-most-six family of endpoint-coupled identities.

More explicitly, the (d,e) entry of K^2 is

sum_(i,j) s_(i,d)s_(j,e) [X_i X_j sum_h s_(i,h)s_(j,h)].

The bracket reduces to k 1_(i=j) X_i-X_i X_j. For equal sites this is the fixed-degree count of their incident edges, using the AP and cardinality equalities. For distinct selected sites, a common incident label can only be their mutual edge; otherwise the same positive difference would occur on two distinct edges. Each other monomial contains an AP or four-endpoint collision. Multiplying by the two exterior linear factors remains within total degree six. Finally sum_i X_i s_(i,d)=0 by a change of index, proving the claimed polynomial relation under the appropriate Boolean/Sidon equality multiples.

In particular

sum_(e!=d) K_de^2=2(k-2)P_d.

The left side records all edges incident to the two endpoints of d. Its information is absent from a matrix Q_de that records only whether labels d and e are both occupied.

## 2. Exact energy identity

For any real scalar function phi on positive labels, define

F_i=sum_(j>i)phi(a_j-a_i)-sum_(j<i)phi(a_i-a_j).

The complete-graph incidence and triangle decomposition gives

sum_i F_i^2
+sum_(a<b<c in A)[phi(b-a)+phi(c-b)-phi(c-a)]^2
=k sum_(d in D)phi(d)^2.                                    (1)

One direct proof expands the two square sums. Each squared edge value occurs twice in the vertex sum and k-2 times in the triangle sum. Every cross term from two incident edges appears once in each sum with opposite signs. Edges with no common endpoint produce no cross term. This proves (1) without a spectral theorem.

If phi(d)=d, all triangle defects vanish and (1) reduces to the usual variance identity for mark positions. If phi(d)=1/d, the cross terms in the vertex energy itself cancel on each triangle, since

[1/(u+v)](1/u+1/v)-1/(uv)=0.

It follows that sum_i F_i^2=2sum_(d in D)1/d^2. The reciprocal-weight endpoint calculation therefore also reduces to a scalar sum over occupied differences.

## 3. A signed short-window statistic

Fix an integer h>=1. Let R_i and L_i be the numbers of marks strictly within distance h on the right and left of a_i. Let E_h=|D intersect [1,h)|. Define T_short to count triples a<b<c with c-a<h. Let T_cross count triples whose two adjacent gaps are each less than h, with total span at least h.

The exact signed identity is

sum_i(R_i-L_i)^2=2E_h+2T_short-2T_cross.                     (2)

Indeed sum_i R_i^2=sum_i L_i^2=E_h+2T_short, whereas sum_iR_iL_i=T_short+T_cross. In particular

T_cross-T_short<=E_h<=h-1.                                 (3)

The one-sided anchor sum is

sum_i R_i^2=sum_(i<j, a_j-a_i<h)[2(j-i)-1].

It therefore records only rank weights on occupied differences. In contrast (2) retains the crossed-triple statistic, distinguishing two short adjacent gaps whose union is long from a triple lying wholly inside a short window.

One can multiply (2) by any nonnegative function of a missing label and sum over scales. The resulting inequality is valid, but improving the Erdős 30 upper bound requires a quantitative lower bound on the energy or another constraint on the crossed triples.

## 4. What the rank test supplies

By summation over oriented edges,

abs(sum_i[i-(k+1)/2](R_i-L_i))
 =W_h:=sum_(i<j, a_j-a_i<h)(j-i).

Cauchy-Schwarz gives

sum_i(R_i-L_i)^2 >=12 W_h^2/[k(k^2-1)]                    (4)

for k>=2. At the standard h on the scale k^(3/2), the elementary estimate W_h on the scale E_h^2/k supplies only order k from (4). The defect in (2) is naturally at the larger scale h. The rank projection alone does not provide the uniform fluctuation estimate sought here.

For a check on actual dense examples, verify_anchored_ruler_statistic.py uses primes from 17 through 1021. For a primitive root g modulo p, choose the p-1 residues a_i modulo p(p-1) satisfying

a_i=i modulo p-1,    a_i=g^i modulo p.

They form a cyclic Sidon set: equality of two nonzero differences fixes the same nonzero exponent step modulo p-1, and then cancellation of g^step-1 modulo p fixes the lower exponent. A zero exponent step would give equal endpoints. Translate the ruler across a largest cyclic gap to obtain its interval representative.

At h=floor(k^(3/2)), the exact calculations verify (2)-(4). The observed energy/h ranges from 53/32 to 21451/8144 at the reported endpoints, while the rank lower bound divided by h falls from 81/85 to about 0.1025. These examples illustrate the gap between the two quantities. They do not prove a new uniform asymptotic estimate.

The matrix relation (1), the two-sided identity (2), and the missing-label constraints are concrete inputs for a stronger endpoint-coupled calculation. The upper root remains open at the final required bound.
