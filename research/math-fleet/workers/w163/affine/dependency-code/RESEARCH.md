# Quadratic Plücker rank via arbitrary affine dependency codes

Research handoff from W163 generation 15, base 4e1e376edf7be1f93ca1b6eb52c07ccf3043d729. The mixed triple Ramsey endpoint remains open. All spaces are over F2.

## Exact formula for arbitrary numbers of dependent points

Translate an affine basis of X to 0,e_1,...,e_r. Let x_1,...,x_t be all remaining points. Let H be the vector space with basis E_ij=e_i wedge e_j for i<j, M=binom(r,2). Define

    p(x) = sum_(i<j) x_i x_j E_ij,
    P = span{p(x_a): 1<=a<=t}, h=dim P.

In the polar-coordinate row space W=exterior^2 H, put K equal to the span of the following disjoint-support vectors:
* for every triple i,j,k: E_ij wedge E_ik + E_ij wedge E_jk + E_ik wedge E_jk;
* for every quadruple i,j,k,l: E_ij wedge E_kl + E_ik wedge E_jl + E_il wedge E_jk.

The compatibility rank of X for uniform quadratic Plücker signs is exactly

    R(X) = binom(r,3) + h M - h(h+1)/2 - dim(K intersect (H wedge P)).    (A)

Here H wedge P means the span of u wedge v with u in H and v in P. This expression reduces the entire arbitrary-dependency regime to a linear-algebraic intersection involving a space K independent of X. In particular, adding points whose quadratic pair-incidence vectors are already in P does not change rank, even if they add many mixed tetrahedra. Uniform quadratic signs have compatibility probability 2^(-R(X)).

### Proof

The anchored parity row on 0,u,v,w is
T(u,v,w)=(u wedge v) wedge (u wedge w)+(u wedge v) wedge (v wedge w)+(u wedge w) wedge (v wedge w) in W. All unanchored rows follow by cancellation. Every alternating polar form on H is attainable. The binom(r,3) basis rows C_ijk on 0,e_i,e_j,e_k are independent, as they have disjoint supports. Let W0 be W modulo their span.

**Mixed rows add no rank, for arbitrary t.** If A,B are finite sets of vectors each summing to zero, then for every u

    sum_(a in A,b in B) T(u,a,b) = 0.                      (B)

In the first term of T sum separately over a and b; in the second fix a and use sum b=0; in the third fix b and use sum a=0. Repetition of a vector in T gives zero. Apply this with A={x_a} union {e_i:(x_a)_i=1}, B similarly for x_b. The summand T(u,x_a,x_b) occurs once. All remaining summands have at most one of x_a,x_b. If u is a basis vector, they have at most one extra point in total. If u is a third extra point, the remaining terms have at most two extra points, and the two-extra reduction just proved applies to them. Thus only the pure basis rows and T(e_i,e_j,x_a) are needed. This argument does not assume distinct support patterns, circuit minimality, or an injective sum map.

**Factor through the quadratic pair-incidence space.** In W0 use the one-extra expansion from single-circuit/RESEARCH.md. It says that T(e_i,e_j,x) is F(E_ij,p(x)), where the following rule defines a bilinear F:H x H -> W0:
* F(E,E)=0;
* F(E_ij,E_ik)=the class of E_ij wedge E_ik (two distinct pair edges with a shared index, using any relabeling);
* F(E_ij,E_kl)=the class of E_ik wedge E_jl + E_il wedge E_jk (disjoint pair edges).

Indeed terms of the form x_i x_a in the one-extra expansion yield the second rule; x_a x_b with a,b outside {i,j} yield the third rule. F is symmetric with zero diagonal, so factors through exterior^2 H. Its kernel is exactly K: the three shared-index coordinates on each triple are quotiented by their sum; on each four-set the three matchings map by the matrix with zeros on the diagonal and ones off diagonal, whose kernel is the all-ones vector and rank is two. These blocks have disjoint coordinate supports and exhaust the basis of exterior^2 H. (The quotient is by the triple relations only; the quadruple relations are the additional kernel of F.) Therefore the added rank is dim F(H wedge P). Extending a basis of P to H gives dim(H wedge P)=binom(h,2)+h(M-h). Rank-nullity proves (A).

One immediate interpretation: the remaining kernel is the subspace of K whose bivectors project to zero in exterior^2(H/P). Each such bivector has matrix rank at most 2h. This follows by using a basis adapted to P: its bottom-right (M-h) x (M-h) block vanishes; the off-diagonal blocks and the top rows give rank at most 2h. A dimension estimate for this intersection, using the special triangle/four-set generators, would directly control dense compatible sets. It is stronger than simply counting the original number of extra vertices.

## Exact two-extra theorem (finite local certificate + arbitrary-dimensional extension)

For two distinct extra points x,y, each has support of size >=2. Their pair-incidence vectors X=p(x), Y=p(y) are nonzero and distinct, hence independent. Set a=|supp x minus supp y|, b=|supp y minus supp x|, c=|supp x intersect supp y|. Then

    R(X_set) = binom(r,3) + 2 binom(r,2) - 3 - I,

where I is 1 precisely when a+c and b+c are each in {2,3} and a+b is in {1,2}; otherwise I=0. This is exactly the conjecture of the preceding checkpoint, now with a reduction to a small exhaustive rank certificate. Indeed the three nonzero affine dependencies have sizes
(a+c)+1+1_{a+c even}, (b+c)+1+1_{b+c even}, (a+b)+2+1_{a+b odd}; all three are four exactly in the exceptional case.

We give explicit local equations for a relation among the two blocks of one-extra rows modulo the pure basis rows. Assign each coordinate i a type t_i=(x_i,y_i) in F2^2. The unknowns are w_ij=(lambda_ij,mu_ij), the coefficients of the two rows indexed by ij. Write dot for the F2 scalar product and t_i*t_j for componentwise product. The equations for the shared-index quotient are, for each distinct triple i,j,k, the two equations obtained from

    (w_ik+w_jk) dot (t_i*t_j) + w_ij dot ((t_i+t_j)*t_k)=0       (C)

by choosing (i,j,k) and (i,k,j). The equation for a disjoint matching (ij,kl) is

    w_ik dot (t_j*t_l) + w_il dot (t_j*t_k)
      + w_jk dot (t_i*t_l) + w_jl dot (t_i*t_k)=0.              (D)

There are three matchings per four-set. Formula (C) equates two of the three shared-index coefficients using the single all-ones relation; (D) sets each unrestricted disjoint-index coordinate to zero. These formulas follow directly from F above and are equivalent to a relation. Every equation is supported on at most four indices, so restriction to ANY subset of coordinates preserves the equations.

The three independent solutions always present are (X,0), (0,Y), (Y,X) in H x H, by alternation and symmetry of F. Independence follows from X,Y independent. Call their span U.

**Nonexceptional case.** A valid pattern means a+c>=2, b+c>=2, a+b>=1. A nonexceptional valid pattern contains a valid nonexceptional four-index witness among the following seven multisets of nonzero types (a,b,c):
(0,1,3), (0,2,2), (1,0,3), (1,2,1), (2,0,2), (2,1,1), (2,2,0).
Proof: if c=0 take 2,2,0; if c=1 then a,b>=1 and at least one >=2; if c=2 and neither a nor b>=2, the pattern is exceptional; if c>=3, a+b>=1. These four cases exhaust valid nonexceptional patterns.

The finite certificate in audit.cjs verifies that every valid nonexceptional multiset of types on at most six indices has relation nullity exactly 3 using (C),(D). This suffices for every r: take any full relation, restrict to the witness, match its unique coefficients in U, and subtract this same full U relation. The remainder vanishes on the witness. For any pair of coordinates, enlarge the witness by the two endpoints (at most six indices). This enlarged pattern is valid nonexceptional, since validity and nonexceptionality are monotone. The local relation lies in U there and vanishes on the witness. Independence on the witness forces all three coefficients zero. Hence every pair coefficient of the remainder vanishes. The full relation nullity is exactly 3.

**Exceptional case.** The nonzero types are exactly one of (0,1,2), (1,0,2), (1,1,1), (1,1,2); all other indices have type 00. Thus the nonzero core has three or four indices. The certificate verifies local nullity 4 on the core with zero, one, or two zero-type indices appended. Every core solution extends by zero on all pairs touching zero-type indices: each term of (C),(D) involving a zero-type index either has a zero type factor or uses a zero pair coefficient. The resulting extension map is injective. Equality of local dimensions implies restriction to the core is injective on each such local enlargement. For any full solution, subtract the zero extension of its core restriction; then restrict to the core plus endpoints of each pair as above. The remainder is zero on every pair. Full nullity is exactly 4.

Finally the separate row count is 2M; the relation nullity is 3+I. Mixed rows add no rank by (B); the basis rows add binom(r,3). This proves the assertion for arbitrary r, conditional only on the explicit finite certificate, which is exhaustive over unordered types of length at most six. Relabeling indices preserves (C),(D), so sorting the types loses no cases. The certificate implements exact Gaussian elimination over F2 with integer bit rows; each insertion cancels existing pivots and adds a new independent row iff a nonzero remainder exists. No floating point or probabilistic test is used in that certificate.

The arbitrary-dependency formula (A) has a direct algebraic proof independent of the finite certificate. The two-extra rank theorem has an analytic local-to-global proof with a finite executable certificate. The finite certificate and general formula are not yet fully formalized in Lean. External novelty is unconfirmed and this is not a solution or a request for original upstream credit.

## Next step

Use (A) instead of raw tetrahedron enumeration. Classify or bound low-rank elements of K and their intersections with H wedge P when P is generated by the vectors p(x). The pair-incidence dimension h, rather than just the number of dependent points, determines the available rank; dense sets may have many dependent pair-incidence vectors. In particular examine whether K intersection has subquadratic codimension loss for sparse generators, and characterize low-dimensional P that contains many p(x). This is the unresolved cardinality regime; the two-extra theorem alone cannot decide Erdős 161(i).
