# Positivity of every exact fixed-difference pair Gram block

Status: complete ordinary argument; not Lean checked. This strengthens the individual difference-count Schur test to arbitrary weights on all pairs having a fixed difference. No free off-diagonal Gram completion is used.

## Exact claim

Use the cubic model with K=65536, t>=64 divisible by4, r=Kt, B=tr(r-1/2), n=tB, k=tr, p=r/B. Fix an ordinary difference 1<=d<n and write m=n-d and w=w_d. Let e_i=X_iX_{i+d}, 0<=i<m.

The matrix indexed by 1, all X_z, and all e_i is positive semidefinite when:

- its constant/linear and X_z-versus-e_i entries are the actual prescribed cubic moments;
- each e_i diagonal is w;
- every entry between distinct e_i,e_j is zero.

The last entries are precisely the Sidon collision zeros: two different pairs with the same positive ordinary difference have either an AP triple union or a four-point repeated-difference union. Thus every entry of this principal matrix is fixed by the cubic data and valid Sidon zero constraints. All its uncentered entries are also nonnegative.

The statement is separate for each d. It does not assign the entries between pair monomials of different differences, establish one full pair Gram matrix, or prove an upper bound for actual Sidon sets.

## Inputs

Let C be the genuine block-law covariance. It is unchanged by the cubic repair, has kernel exactly the constant vectors, and has gap p/(256t^2) on zero-sum vectors. The repaired cubic moments are m_3+Delta with

Delta=-u+RLu,
||u||_infinity<=2p^3,
||RLu||_infinity<=36p^3/(n-4).

Here u is supported on ordinary AP triples, and Delta has zero pair margins. The pair moment satisfies w>=p^2/2. Its total capacity R_d=mw obeys 1-R_d>=q>=16p.

The exact genuine-baseline covariance formula and its hypergeometric derivation are in ../aggregate-gram/aggregate-quartic-gram-completion.md; the construction and all cubic constraints are in ../conditional-psd-third-moment-barrier.md. The right-inverse AP operator originates in the w03 note at commit cca9aa9d375a525ff328352cd354278e44b1c695, research/math-fleet/workers/w03/runs/20261203T1403Z-erdos30/upper/linear-third-moment-countermodel.md, blob1e06e4ad55f49f51d716210b5f437b4845235ac2.

## 1. Arbitrarily weighted genuine covariances

For c in R^m put q_c=sum_i c_i e_i. Let f_c be its weighted vertex-degree vector. For a particular partition P let h_{P,c} retain only within-block edges. Since the distance-d graph and every subgraph have maximum degree at most2,

||f_c||_2^2<=4||c||_2^2,
||h_{P,c}||_2^2<=4||c||_2^2.

These inequalities apply to arbitrary signed weights: use (x+y)^2<=2x^2+2y^2 at each vertex, then count every edge twice.

Let C_P be the covariance before averaging partition shifts, a=p(1-p)/(B-1), and delta=(2p-1)/(B-2). The hypergeometric identity, by linearity in edge weights, gives

b_c^0=Cov(X,q_c)=p C f_c+delta E_P[C_P h_{P,c}].

Since ||C_P||<=aB and
||E_P C_P h_P||_{C+}^2<=E_P h_P^T C_P h_P,
the same calculation as for the unweighted count gives

||b_c^0||_{C+}^2
<=4aB(p+|delta|)^2||c||_2^2
<=(289/60)p^3||c||_2^2
<=(289/30)p w||c||_2^2.

We used aB<=(16/15)p, |delta|<=p/16, and w>=p^2/2.

## 2. Operator norm of the weighted repair

Define a matrix U with rows z and columns distance-d edges i, with entry u_{z,i,i+d} when z is distinct from the endpoints and zero otherwise. Every column has at mostthree nonzero entries, since a pair has at mostthree AP completions. Every row also has at mostthree: a triple {z,i,i+d} can be an AP only for i=z+d, i=z-2d, or i=z-d/2 when integral.

Thus the absolute row and column sums of U are at most6p^3. Its Euclidean operator norm is at most6p^3.

The corresponding matrix T for RLu has n rows and m<=n columns, and every entry is bounded by36p^3/(n-4). Hence

||T||<=36 sqrt(nm) p^3/(n-4)<=40p^3

because n>=40. The repair covariance vector therefore satisfies

||b_c^Delta||_2=||(T-U)c||_2<=46p^3||c||_2.

It is zero-sum because Delta has zero pair margins. Using 46^2<=3600 and the covariance gap,

||b_c^Delta||_{C+}^2
<=921600 p^5t^2||c||_2^2
<=1843200p^3t^2 w||c||_2^2
<=p w||c||_2^2/16.

The final inequality uses p^2t^2=1/(r-1/2)^2<=1/29491200.

Consequently, for the repaired covariance b_c,

||b_c||_{C+}^2
<=(17/5+1/4)^2 p w||c||_2^2
=(5329/400)p w||c||_2^2.

## 3. The forced pair covariance has more than enough slack

The required within-class Gram has uncentered matrix w I: all distinct pair monomials are orthogonal. Their means are w, so its covariance is

A_d=w I-w^2 J.

For every c,

c^T A_d c=w||c||_2^2-w^2(sum_i c_i)^2
>=w(1-mw)||c||_2^2
>=16p w||c||_2^2.

Let Y_d be the cross-covariance matrix with columns Cov(X,e_i). Every column is zero-sum by the cubic fixed-cardinality identity with that pair. The preceding bound holds for all c, so

A_d-Y_d^T C+Y_d
>= (1071/400)p w I
>=0.

Since ker(C) is exactly the constants, the range condition is automatic and the Schur complement proves PSD of the full centered block. Adjoining means and the constant coordinate proves the exact claimed principal Gram matrix.

## Scope

This proof handles every weighted combination within one difference class, rather than only its constant-weight count P_d. It is compatible with all already-known cubic entries and every collision zero inside that class. There are no unspecified entries in the asserted principal matrix.

It does not settle joint compatibility across different difference classes, sum classes, AP-containing four-point supports, or all three pairings of an allowed four-point support. Those remain the genuinely coupled quartic problem.
