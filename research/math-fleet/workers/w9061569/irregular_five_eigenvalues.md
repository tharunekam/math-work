# Irregular five-eigenvalue obstruction by a rank-two integral lattice (G25)

Partial research, not a solution of the canonical Ramsey statement. Together with
the preceding regular quartic theorem, this proves that at both nearest-square
orders every sufficiently large actual C4-free minimum-degree witness (regular or
irregular) has at least six distinct adjacency eigenvalues. The new part is the
irregular case. We use the previously proved cubic annihilator gap and Perron
correction in cubic_annihilator_gap.md, and preserve W103's independent rounded
cut work. Comprehensive external novelty has not been checked.

## 1. Reduction to rank two

Argue by contradiction along an unbounded sequence d. Let
N=d^2+floor(d/2)+eta, eta=0 or 1, and A be the adjacency matrix. Set
u_v=g_v-d, alpha=mean(u), and let L be the zero-codegree leave. The exact
identity A^2=J+diag(g-1)-L gives
D(d-1)<=N-1; for d>=5 this forces D<=d+1. In the irregular case u is a
nonconstant zero-one vector. The graph is connected for large d, and its
simple Perron eigenvalue lambda satisfies d<lambda<d+1, hence is irrational.
All other eigenvalues are O(sqrt(d)). Uniformly v_i=1+O(1/d) for its mean-one
positive eigenvector, and lambda=d+alpha+O(1/d) (previous cubic proof).

With at most five distinct eigenvalues, the irreducible factor containing
lambda has degree >=2 and multiplicity one. If its degree is >=3, a monic
integer quadratic (pad with X if needed) kills all other factors and misses at
most four nonprincipal eigenvalues, impossible by the previous quadratic gap.
Thus its degree is exactly two, with conjugate lambda'. The previous quadratic
gap also excludes fewer than three distinct remaining roots. Their squarefree
product f=X^3+aX^2+bX+c is monic integral. M=f(A) has rank two, with eigenvalues
f(lambda)>0 and f(lambda')!=0, and all three roots of f have modulus O(sqrt(d)).
The cubic gap with r=1 gives alpha=1/2+O(d^(-1/2)), since 0<=alpha<=1.

By the previous Frobenius estimate and gamma expansion, with K=d+a-1 integral,
||M-(KJ+u1^T+1u^T)||_F=O(d^(3/2)).
Indeed gamma-2alpha=d+a-3/2+alpha+O(d^(-1/2)); the omitted eigenvalue contributes
only O(d^(3/2)). Because both matrices are integral, at most O(d^3) ordered
entries differ from the target.

## 2. Integral rank-two core and factorization

There are Theta(N) vertices of each degree. Select one row of each degree
with O(d) incorrect entries (averaging). Among columns correct in both rows,
choose one of each degree that also has O(d) incorrect entries (averaging
again). The resulting two-by-two cross minor is
H=[[K,K+1],[K+1,K+2]], determinant -1. Let C consist of vertices correct
against both selected rows and both selected columns. Then |V\C|=O(d).
By rank two, any matrix entry is its two selected-column entries times
H^{-1} times its two selected-row entries. Consequently M_ij=K+u_i+u_j
for every i,j in C, INCLUDING diagonals and original edges. Pick new
representatives c0,c1 in C of degrees d,d+1. Their principal minor is H.
For every v define x_v=M_{v,c0}, y_v=M_{v,c1}, S_v=y_v-x_v,
T_v=x_v-K S_v. They are integers. Rank two and symmetry give exactly
M=K SS^T+ST^T+TS^T; on C, S=1 and T=u. S,T are independent since both
types occur. The determinant of the two nonzero eigenvalues is
f(lambda)f(lambda')=-(||S||^2||T||^2-(S^T T)^2), since [[K,1],[1,0]]
has determinant -1 and acts on the column span via its product with
the Gram matrix. This is not an approximation.

## 3. The cubic is forced to (X+a)(X^2-d)

Write q_v=(A^3)_vv, the number of triangle edges at v. In a C4-free graph
the neighborhood induces a matching. For an original edge ij, exactly
g_i+g_j-1 walks of length three join its endpoints; the common-neighbor
count epsilon_ij is 0 or 1. Hence for every edge within C,
2d-1+a epsilon_ij+b=K=d+a-1.
A vertex of degree d+1 has q_v>=1+g_v+sum_{w~v}(g_w-1)-N>=d/2-O(1):
the radius-two count is exact after subtracting q_v repeated neighbors.
As alpha tends to 1/2 there are Omega(Nd) ordered triangle edges; only
O(d^2) edges have an endpoint outside C. In particular a triangle edge
within C exists, forcing b=-d. If a!=0, every edge within C is a triangle
edge. There are then only O(d^2) ordered nontriangle edges overall.

For v in C the diagonal identity is
q_v+a(d+u_v)+c=K+2u_v. Thus q_v is constant per degree class within C.
When a!=0 the nontriangle degree is O(1) in BOTH core classes (their sizes
are Theta(N), and the total nontriangle degree is O(d^2)). Their difference
is a-1, so a=O(1). When a=0 this is automatic. The diagonal identity gives
c=O(d). If a!=0, c/d=-a+o(1); if a=0, c/d lies between -o(1) and
3/4+o(1), using the lower bound on q_v for high vertices and alpha~1/2
(or its average over all vertices).

The scaled polynomial f(sqrt(d) X)/d^(3/2) tends to X(X^2-1), so its
three roots consist of two bulk roots ~ +/-sqrt(d) and one o(sqrt(d)).
The small root is actually bounded and equals c/d+O(1/d): its equation
r(d-r^2-ar)=c, with r=o(sqrt(d)), first gives r=O(1) and then the estimate.
The total trace A^2=Nd+N alpha forces total bulk multiplicity (1-o(1))N
(the Perron contributes only O(N), the conjugate O(d)); trace A=0 forces
each bulk multiplicity (1/2-o(1))N. The small-root multiplicity is o(N).
Conjugate roots of a rational characteristic polynomial have equal
multiplicity, so the small root, among the three distinct roots of f, is
rational and integral. Thus it is exactly -a for a!=0, or zero for a=0,
eventually. It follows that c=-ad and f=(X+a)(X^2-d).

## 4. Sparse exceptional lattice coordinates and the quotient

For any v, M_{vi}=x_v for i in core class 0, and y_v for i in core class 1.
Except O(d) columns i (diagonal, original neighbors, leave neighbors),
A^3_vi=g_i-(LA)_vi and A^2_vi=1, whence M_vi=g_i+a-(LA)_vi.
The nonnegative row sum of LA is O(d^2) uniformly, by the degree and leave
degree bounds. Averaging over each core class (Theta(d^2) ordinary columns)
therefore yields x_v=K+O(1) and y_v=K+1+O(1) uniformly. Thus S_v=O(1),
T_v=K(1-S_v)+O(1). Write z=S-1, with integral bounded coordinates, and E
for its support. Each v in E has |T_v|>=d/2 eventually.

The determinant of the Gram matrix is the sum over i<j of
(S_i T_j-S_j T_i)^2. Using core class 0 (S_i=1,T_i=0) against E gives
det Gram >= |C0| sum_{v in E}T_v^2 = Omega(N d^2 |E|).
Since f(lambda)=Theta(d^3) and |f(lambda')|=O(d^(3/2)),
the exact determinant identity implies |E|=O(sqrt(d)).

The range of M is invariant under A. Both S,T form an integral basis in
the following precise sense: any integral vector in the range has integral
coordinates, by evaluation at the two core representatives (1,0),(1,1).
Write AS=pS+qT and AT=rS+wT with p,q,r,w integral. At most
(d+1)|E|=o(N) vertices have a neighbor in E. Choose a vertex of each degree
in C without such a neighbor. AS then equals g there, yielding p=d,q=1.
Hence T=u+Az-dz, and the quotient matrix in the S,T basis is
Q=[[d,r],[1,w]]. Its trace is lambda+lambda', so w=O(sqrt(d)).
At a core low vertex with no neighbor in E,
AT=Au+A^2 z-dAz=Au+sum z-Lz (at that vertex), by the A^2 identity.
All terms are O(d), hence r=O(d).

Write G for the Gram matrix of S,T. On their span M acts as
[[K,1],[1,0]]G; also as f(Q)=Q^3+aQ^2-dQ-adI. Comparing lower-left entries,
d^2+d(w+a-1)+w^2+aw+r=||S||^2=N+O(sqrt(d)).
The bounds on a,r,w imply w=O(1). Since lambda'=w-alpha+O(1/d), it is bounded,
and consequently f(lambda')=O(d). Returning to the Gram determinant bound
improves |E| to O(1). This is the decisive strengthening: the exceptional
support is bounded independently of d, and z has bounded integral coordinates.

## 5. The impossible quarter-integer norm

With |E|=O(1) and bounded z, the identities S=1+z and T=u+Az-dz give
||S||^2=N+O(1), S^T T=N alpha+O(d), and
||T||^2=N alpha+d^2||z||^2+O(d).
For the last identity use ||Az||^2=O(d), since z has bounded support and
each column of A has squared norm <=d+1; also u^T Az=O(d) from the
bounded degree, u^T z=O(1), and z^T Az=O(1).
Therefore det(G)/N^2=alpha(1-alpha)+||z||^2+o(1), since d^2/N -> 1.
Since f(lambda)/d^3 ->1, the exact determinant ledger gives
-f(lambda')/d=alpha(1-alpha)+||z||^2+o(1).
But f=(X+a)(X^2-d) and lambda'=w-alpha+O(1/d) is bounded, so
-f(lambda')/d=w+a-alpha+o(1). Combining,
w+a-||z||^2=2alpha-alpha^2+o(1)=3/4+o(1).
The left side is an integer. Contradiction.

Thus all sufficiently large irregular nearest-band witnesses have at least
six distinct eigenvalues. Combined with quartic_spectral_multiplicity.md,
this holds for regular and irregular witnesses, regardless of triangle
density. No explicit common threshold is extracted. This proof uses
previous graph-level asymptotic lemmas and is not an end-to-end Lean
formalization. Unrestricted witnesses with six or more eigenvalues are
not excluded, and the full Ramsey target is still open. The scalar Lean
module verifies selected exact arithmetic steps, not the graph extraction.

## 6. Extension to every fixed offset for two consecutive degrees

The same proof excludes all sufficiently large irregular witnesses with
degrees confined to d and d+1 at every fixed offset j>=0, at
N=(d+j)^2+floor((d+j)/2)+eta. This does not claim that the degree cap is
automatic outside j=0.

In Section 1, d<lambda<d+1 still forces irrationality, and the previous
cubic and quadratic gaps hold at every fixed j. Alpha tends to 1/2 with
error O_j(d^(-1/2)). In Section 2 use K=d+a-1-2j, obtained by the
general-offset gamma expansion. The same rank-two lattice and core apply.
For an edge within the core, the exact relation becomes
b=-d-2j+a(1-epsilon_ij). There is at least one core edge, since only O(d^2)
ordered edges meet its complement. If a!=0, epsilon is constant on
all core edges. Either all but O(d^2) ordered edges are triangle edges
or all but O(d^2) are nontriangle edges. In both cases the two core
triangle degrees are either d+u-O(1) or O(1), and their difference
2-a forces a=O(1). If a=0 this is automatic. Therefore b=-d+B with
B=O_j(1), c=O_j(d), and c/d=1-a-rho+o(1), where
rho=tr(A^3)/(Nd) lies between 0 and 1+o(1).

As before, there are two bulk roots and a bounded small root, which
must be an integer by the Galois multiplicity separation. It equals
c/d+o(1); consequently it is either -a or 1-a for large d (pass to a
subsequence if needed). Write it as -t. The exact factorization is
f=(X+t)(X^2+(a-t)X-d+O_j(1)), with t=a or a-1 integral and bounded.
The two options permit triangle saturation or vanishing triangle
density, respectively; no triangle-free exclusion is needed.

Section 4 uses only the uniform bounds on a,b+d,c/d and the ordinary
entry M_vi=g_i+a-(LA)_vi, so all its lattice and support estimates
remain valid. The lower-left quotient identity now has an extra B:
d^2+d(w+a-1)+w^2+aw+r+B=||S||^2=N+O_j(sqrt(d)).
Since N=d^2+O_j(d), it again gives bounded w, then bounded lambda',
f(lambda')=O_j(d), and bounded support of the integer z. Section 5's
Gram calculation is unchanged, with f(lambda')/d=-(lambda'+t)+o(1).
It produces w+t-||z||^2=3/4+o(1), the same impossible quarter-integer
norm.

Thus the new irregular theorem is unconditional at j=0, and applies
to the two-consecutive-degree family at every fixed offset. At j>0,
wider degree spreads and general regular quartic spectra have not
been excluded here. The universal Ramsey root is still open.
