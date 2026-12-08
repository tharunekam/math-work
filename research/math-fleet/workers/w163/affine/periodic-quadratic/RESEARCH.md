# Exact periodic-cylinder rank and intrinsic radical for quadratic plane templates

W163 research handoff, based on worker head 9170e03c1623d7e280057737fd3d70969bf149de. Not a root proof or official submission. Prior W163 quadratic-Pluecker work established full-flat codimension and simplex rank. This result handles repeated-sum cylinders.

## Setup

V=F2^m, Q of Boolean degree <=2 on exterior^2 V, B its alternating polar form. Triangle {x,y,z} has sign Q((x+y) wedge (x+z)). Compatibility means all tetrahedron parities vanish; it is necessary for monochromaticity under any pair switches, including adaptive ones. For differences a,b,c from an anchor, let p=a wedge b, q=a wedge c, r=b wedge c. The fourth face wedge is p+q+r. Tetrahedron parity is B(p,q)+B(p,r)+B(q,r). Affine linear changes to Q do not affect parity. Pluecker relations have polar forms given by alternating four-forms, adding a common value to the three matchings of each four distinct basis indices. Effective polar dimension E(m)=3 C(m,3)+2 C(m,4): three coordinates for wedge pairs sharing an index in each triple, two independent matching contrasts per quadruple.

## Three-flat lemma

In a three-dimensional direction space W, for a noncoplanar tetrahedron with vertex sum s, the four face wedges are exactly the four vectors p in exterior^2 W with p wedge s equal to the unique nonzero volume. They are distinct because equal face directions imply coplanarity. Their Q-parity is B(u,v) for a basis u,v of the kernel of p -> p wedge s, by the quadratic second derivative identity. In coordinates d,a,b of W, with D_a=d wedge a, D_b=d wedge b, E=a wedge b, this parity is
s_d B(D_a,D_b)+s_a B(D_a,E)+s_b B(D_b,E).
For s=0 every face wedge is equal, so the formula still holds. Thus parity is a linear functional in vertex sum, identically zero iff the polar restriction is zero. If nonzero, a compatible subset of the affine three-flat has at most four points: for five distinct points with total sum t, deleting each point gives a tetrahedron, and parity zero puts all five points in the same four-point affine hyperplane. Four is achievable by an affine plane. In particular three full parallel pairs in one three-flat force its entire polar restriction zero.

## Intrinsic radical and descent

Define K_B(a,b,c,d)=B(a wedge b,c wedge d)+B(a wedge c,b wedge d). It is multilinear and invariant under adding a four-form. Define R_B={a: K_B(a,b,c,d)=0 for every b,c,d}, a linear subspace. For a subspace H, H<=R_B iff a four-form gauge makes B vanish whenever one argument lies in H wedge V. To see this, choose a basis starting with H. Shared-index coefficients involving an H basis vector h vanish by evaluating K with repeated arguments: K(h,x,h,y), K(h,x,y,x), K(h,x,x,y). For a disjoint quadruple containing h, permuting the other three arguments in K gives equality of all three matching coefficients. Subtract their common four-form coordinate, independently per quadruple containing H. Then all coefficients involving H vanish. The converse follows by inspection of K. This yields the intrinsic maximal effective quotient V/R_B. For fixed dim H=h, codimension of H<=R_B is E(m)-E(m-h), since the remaining effective coordinates are exactly those on a complement.

## Full-cylinder theorem

Let S=T+H, with T in a complement U of H affinely spanning U (translate to contain zero), dim U=r, dim H=h. Then

S compatible iff H<=R_B and T compatible.

For necessity, fix nonzero d in H. Choose an affine basis 0,e_1,...,e_(m-1) in the quotient S/<d>, using lifts with their d-translates present. Put D_i=d wedge e_i and E_ij=e_i wedge e_j. The three full pairs over 0,e_i,e_j force B(D_i,D_j)=B(D_i,E_ij)=B(D_j,E_ij)=0 by the three-flat lemma. The pairs over e_i,e_j,e_k force B(D_i+D_j,E_ij+E_ik+E_jk)=0 and B(D_i+D_k,E_ij+E_ik+E_jk)=0. Expansion and the shared-index zero coefficients yield equality of B(D_i,E_jk), B(D_j,E_ik), B(D_k,E_ij). These are precisely the matching equalities involving d. The intrinsic radical criterion implies d in R_B. Apply to a basis of H. T is compatible as a subset. Importantly, only a doubled affine basis is needed: the same implication holds for an arbitrary nonperiodic restriction if its occupied d-pairs affinely span V/<d>. In any smaller pair-fiber span, apply it to that span.

For sufficiency remove the four-form gauge. Since B descends to exterior^2 U, Q differs from the corresponding quotient quadratic polynomial only by an affine linear function, which never affects tetrahedron parity. Parity depends only on the projected vertices. Repeated projected vertices give zero parity by repeated-face cancellation (Q at zero is included); distinct projected vertices give zero by compatibility of T.

The conditions are linear and independent in the effective quotient: after imposing H<=R_B, the arbitrary residual effective polar class on U is uniform. If rho(T) denotes rank of the tetrahedron parity rows, then

rho(T+H)=E(r+h)-E(r)+rho(T).

For an affine simplex T={0,e_1,...,e_r}, rho(T)=C(r,3). Anchored tetrahedron rows use distinct triples of basis indices and hence disjoint coordinate supports, while any nonanchored tetrahedron parity is the sum of four anchored rows by the five-vertex coboundary identity. The exact rank for an h-periodic simplex cylinder is therefore E(r+h)-E(r)+C(r,3); for h=1 it is 3 C(r+1,3). Uniform random B gives compatibility probability exactly 2 to the negative of this rank.

## Consequences for high-rank random templates

The expected number of nonzero global radical directions is (2^m-1)2^(-(E(m)-E(m-1))), tending rapidly to zero. Consequently a random quadratic template typically has no nontrivial global effective quotient or spanning compatible periodic restriction.

There are at most 2^{m(h+r+1)} h-periodic simplex cylinders of quotient dimension r in ambient dimension m (choose h basis vectors and r+1 representatives). Restriction of uniform B to their span is uniform. A union bound gives probability at most
2^{m(h+r+1)-E(r+h)+E(r)-C(r,3)}
of any compatible cylinder. For fixed h and epsilon>0, take r=ceil((sqrt(6/(2h+1))+epsilon)*sqrt(m)). The exponent is negative of order m^{3/2}, since the cubic rank term is ((2h+1)/6)r^3+O_h(r^2).

In particular, simultaneously for every compatible S and direction d!=0, with probability tending to one its occupied d-pair representatives have affine dimension < r=ceil((sqrt(2)+epsilon)*sqrt(m)) in V/<d>. Otherwise select a doubled affine basis of dimension r. Thus m_d(S)<=2^{r-1}; double counting unordered pairs yields C(|S|,2)<=(2^m-1)2^{r-1}, hence |S|<=1+2^{(m+r)/2}. This is uniform under arbitrary adaptive switches, because compatibility is necessary for monochromaticity.

These are structural constraints on heavy repeated directions and full periods; the resulting cardinality bound is far above the sqrt(m) Ramsey scale. Sparse/Sidon-compatible configurations and general adaptive switching remain unresolved. External originality not established; no official stock root checker or new credit. Preserve W99 solved-elsewhere exclusions and W72 existing landing; do not claim or duplicate their work.
