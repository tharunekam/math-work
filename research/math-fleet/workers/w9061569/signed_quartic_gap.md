# Signed quartic gap for regular graphs with up to 5% triangle edges (G25)

Extension of the finite triangle-free quartic obstruction. This is a
partial result for Erdős 552(ii); no assertion about the full root.

## Theorem

Let G be a d-regular simple C4-free graph with d>=10000 and
N=d^2+floor(d/2)+eta, eta=0 or 1. Suppose at most 1/20 of its
edges belong to triangles. Then its adjacency matrix has at least
six distinct eigenvalues.

The triangle-free theorem in quartic_affine_gap.md has the sharper
threshold d>=22 and applies to minimum-degree graphs directly because
they are automatically regular in that case. The present positive
triangle-density extension assumes original regularity.

## Signed matrices and integer affine equation

Write A for adjacency, L for the zero-common-neighbor off-diagonal
leave, T for the adjacency of original triangle edges, and P for
the adjacency of pairs at distance >=3 (possibly infinite).
The signed distance matrix F=L-A=P-T satisfies

    A^2+A=(d-1)I+J-F,  F1=s1,
    s=N-1-d^2=floor(d/2)+eta-1.

Let q_v be the row sum of T, q the mean q_v, rho=q/d<=1/20.
The row sums of P are p_v=s+q_v. We have 0<=q_v<=d and
499d/1000<=s<=d/2, hence p_v<=3d/2.

The graph is connected: each component has order at least
1+d(d-1) by the distinct length-two endpoints count, and two
such orders exceed N. Suppose there are at most five distinct
adjacency eigenvalues. As in the preceding proof the integral
nonprincipal polynomial pads to a monic quartic f with f(A)=gamma J,
gamma integral. With W(X)=X^2+X-(d-1), write
f=W^2+a X W+b W+c X+e. The integer matrix equation is

    F^2-a AF-bF+cA+eI=hJ.                            (1)

On the ordered pairs O outside diagonal, A and P, both A and F
vanish, so with X=AF and Y=F^2, the entries satisfy Y=h+aX.

The cardinality |O|=N(d^2-d-q) satisfies
(999/1000)Nd^2<=|O|<=Nd^2. In what follows all means and proportions
refer to O unless indicated.

## Robust affine rigidity

Set X0=AP. This is entrywise nonnegative integral. It vanishes
on diagonal and original edges. Write H_P=tr(AP^2), the total
of twice the original edges inside the P-neighborhoods. As in the
triangle-free proof, for each v the induced C4-free graph on p_v
vertices has average degree <=1+sqrt(p_v). Consequently

    H_P/N <= (s+q)(1+sqrt(3d/2)),
    sum_O X0 = N d(s+q)-H_P.

For d>=10000, sqrt(3d/2)<=d/80, so d-1-sqrt(3d/2)>=.98d.
The row bounds then give .48<=mean X0<=.551.

The second moment is bounded by
||AP||_F^2 = tr(P A^2 P)
           = (d-1) tr(P^2)+||P1||^2-tr(PLP)
           <= (d-1)N(s+q)+N mean_v (s+q_v)^2.
Here P,L are nonnegative and q_v^2<=d q_v. The right-hand side
is <=Nd^2(3/4+3rho)<=.9Nd^2. Thus mean_O X0^2<=1.
By Cauchy-Schwarz at least (.48)^2>.201 of O has X0>=1.
Since X0 is nonnegative integral, at least 1-.551=.449 of O has X0=0.

Call a pair bad when (AT)_uv>0 or (PT+TP)_uv>0.
All entries of these products are nonnegative integers, so the
number of bad ordered pairs is at most their sum over all pairs,
which is

    Ndq+2 sum_v p_v q_v <= 4Ndq <= .2Nd^2.

The bad fraction in O is <=.2/.999<.201. Hence a good pair exists
with X0=0 and another with X0>=1. On good pairs X=X0-AT=X0
and Y=P^2-PT-TP+T^2>=0. The affine equation forces h>=0
and h+a>=0 (the latter is automatic when a>=0; when a<0 use
the positive good X).

Let x=mean X, y=mean Y. Since sum AT=Ndq,

    mean X0-.051 <= x <= mean X0.
    y <= sum_all(P^2+T^2)/|O|
      = sum_v (p_v^2+q_v^2)/|O|
      <= (.25+3rho)/.999 < .401.

Thus x>=.429, x<=.551, y<x and x+y<1. Because 0<x<1 and
h,h+a>=0, y=h+ax=(1-x)h+x(h+a)>=0. The same integer affine lemma
as before gives a=h=0. All of these bounds are finite.

## Signed row ledger and distance-clique rigidity

The diagonal of F^2 is p_v+q_v=s+2q_v. With a=h=0,
(1) forces q_v=q constant, not merely small on average.
Put lambda=-c. Then

    F^2=(s+2q)I+bF+lambda A.                         (2)

Set H=tr(AL^2)/N. It is nonnegative and at most
(d+s)(1+sqrt(d+s))<=d^2/50: the same induced neighborhood
codegree bound applies to L, whose degree is d+s.
Using A^2L trace zero, tr(A^3)=Nq, and tr(AF)=-Nq,
taking the trace against A in (2) gives

    d lambda = H+q+qb.
    s^2 = s+2q+bs+d lambda.

Therefore (s+q)b=s^2-s-3q-H. These identities imply
41d/100<=b<=s and 0<=lambda<=46d/1000:
s^2-s-3q-H >= (.499)^2 d^2-.65d-.02d^2
             >= .228936 d^2 > (.41)(.55)d^2,
and s+q<=.55d. The upper b bound follows by dropping
nonnegative terms in the numerator; the lambda bound follows
from H/d<=.02d, q/d<=.05, qb/d<=.025d.

For P-adjacent vertices u,w, F^2_uw=b. Since T^2_uw<=q
and PT,TP are nonnegative, P^2_uw>=b-q.
For distinct vertices u,v sharing a P-neighbor w, the two
common-P-neighbor sets inside N_P(w), each of size at least
b-q, have intersection of size at least 2b-s-3q.
Consequently P^2_uv>=2b-s-3q. The two negative terms
(PT)_uv,(TP)_uv are each at most q, so

    F^2_uv >= 2b-s-5q >= .07d > lambda.

If u,v were not P-adjacent, (2) would give F^2_uv equal
to 0 (ordinary pair), lambda (nontriangle original edge),
or lambda-b (triangle original edge). All are <=lambda.
This contradiction shows that P is a disjoint union of cliques,
of size s+q+1.

On a pair inside a P-clique, P^2_uv=s+q-1, PT and TP vanish
because T has no edges within the clique, and T^2_uv vanishes
because u,v have no common original neighbor. Thus b=s+q-1.
Substitution in the signed row ledger gives

    2sq+q^2+2q+H=0.

All summands are nonnegative, so q=0. Now the triangle-free
quartic result applies, a contradiction. This proves the theorem.

## Limitations

The conclusion excludes all regular nearest-band witnesses having
at most five distinct adjacency eigenvalues and triangle-edge
proportion <=1/20. For positive triangle density the degree threshold
10000 is conservative. No irregular positive-density extension,
higher-offset exclusion, or universal nonexistence is claimed.
The signed matrix proof is mathematical; six new scalar Lean
auxiliaries are sent to the pinned checker. The earlier clique
classification and the original W103 dependency are preserved.
Comprehensive external novelty has not been established.
