# Exact quadratic shared-direction gluing via Gold-function shears

W163, Erdos161.erdos_161.parts.i. Research only, not a solution of the prize root. Continues the exact split theorem (22bedb058672aa97b68d3336f6d24745bdb1f6df) and the simplex gluing theorem (41f780f90624a1da3c1c4f4d991419f362da02a9). The previous linear bound genuinely fails for highly affinely dependent saturated slices, even when neither slice has any repeated pair direction.

Let F=GF(2^d), q=2^d, H=F x F over F2, lambda nonzero, B={(x,x^3):x in F}, C={(x,x^3+lambda*x):x in F}, and t an independent binary direction. Set A=B union (t+C). As before D is represented plane-to-direction incidence, W is tetrahedron row span, delta(X)=dim ker D_X-rank W_X.

**Theorem.** Both slices are saturated Sidon sets, their represented plane sets are disjoint, and
    |(B+B) intersect (C+C) minus {0}| = q(q-2)/4,
    delta(A) = q^2/4 - 5q/2 + 2 + 2d.
In particular, delta(A)=(1/4+o(1))q^2=(1/16+o(1))|A|^2, not O(q). Moreover the cut-space constraints on their shared directions have the exact kernel described below. The proof holds for every nonzero lambda; no probabilistic choice or finite rank extrapolation is needed.

## 1. Disjoint saturated slices and the shared-direction incidence matrix

For f(x)=x^3 the derivative in direction a is
    f(x+a)+f(x)=a^3+a^2*x+a*x^2.
For a != 0 the derivative has fibers precisely {x,x+a}: equality at x and x+s is equivalent to a*s*(a+s)=0. Adding lambda*x leaves this property unchanged, so both graphs are Sidon (each nonzero pair direction identifies its unordered pair). Each represented plane therefore identifies its unique triangle. Indeed its three directions identify its three edges. Thus D_X is the complete graph triangle-to-edge matrix and W_X its tetrahedral boundary space, exactly as for a simplex, although X need not be affinely independent. Anchored tetrahedra span ker D_X: cancel every non-anchor triangle by its anchored tetrahedron, and then each remaining anchor triangle has its own unique non-anchor edge. Consequently both slices are saturated.

If a plane is represented in both graphs, its projection to the first coordinate has three distinct nonzero directions a,b,a+b. Align the two triangles at the vertex where directions a,b meet. Their base first coordinates are x,x+s. Equality of the two lifted directions implies s^2+a*s=lambda=s^2+b*s, hence s=0 and lambda=0, a contradiction. So the common plane set I is empty.

By scaling x by the unique nonzero square root of lambda and the second coordinate by its cube, reduce to lambda=1. A shared direction a occurs precisely when there exist distinct u,v with u*v=1 and a=u+v, namely when the B edge at x,x+a matches the C edge at x+u,x+v. There are (q-2)/2 such unordered pairs (u,v), since u->1/u has only the fixed point 1; their a are distinct by the quadratic root bound. Each contributes q/2 distinct shared directions in H. Thus J has the asserted size. Equivalently a is good iff Tr(1/a^2)=0.

Let M be the binary matrix with one row for each shared direction, recording the two endpoints of its B edge and its C edge in disjoint q-element vertex coordinate sets. The intersection of the two complete-graph cycle spaces on J is exactly ker(M^T), with row coordinates indexed by J. Since I is empty and both slices saturated, the prior exact split theorem gives
    delta(A)=|J|-rank M.
It remains to prove rank M=2q-2-2d, not just a lower bound for the defect.

## 2. Exact joint cut kernel

Write arbitrary Boolean vertex functions alpha,beta:F->F2. A pair lies in ker M iff for all x and all u,v with uv=1,
    alpha(x)+alpha(x+u+v)=beta(x+u)+beta(x+v).
(The case u=v=1 is automatic.) Put h=alpha+beta and Delta_a f(x)=f(x+a)+f(x). The equivalent equation is
    Delta_(u+v) h = Delta_u Delta_v beta.                 (E)

We prove that, for d>=3, every solution is exactly
    alpha(x)=c0+ell(x)+L(x^3),
    beta(x)=c1+ell(x)+L(x^3+x),
where ell,L:F->F2 are arbitrary binary linear functionals and c0,c1 are independent constants. These do satisfy the edge equation because each cut value is the same ambient linear functional on the common pair direction. The parameters are independent: evaluate both at zero, then subtract the two functions to recover L(x), and then ell(x).

### Frequency lemma

Every F2-linear F-valued function on F has a unique linearized polynomial sum_i l_i*x^(2^i), i=0,...,d-1, by polynomial root bound (these d independent functions span the d-dimensional F-vector space of linear maps). Apply this representation in both variables for every bilinear function. For d>=3 the nonzero residues 2^i-2^j modulo q-1, i!=j, are all distinct: their length-d cyclic binary expansions are a single nonempty proper cyclic run of ones, with length and starting position determining the ordered pair. In particular the 2d residues +/-2^i are distinct, and are precisely the residues for cyclically adjacent ordered pairs.

Hence the good first-coordinate directions u+u^(-1) span F: a linear functional annihilating all of them would give the identically zero function sum_i l_i*(u^(2^i)+u^(-2^i)) on F*, with distinct frequencies and therefore all coefficients zero. Here independence of the multiplicative monomials follows by choosing residue representatives in [0,q-2] and applying the polynomial root bound.

More generally, if B0 is an alternating binary bilinear form with values in F2 and L0 a binary linear functional, and
    B0(u,u^(-1))=L0(u+u^(-1)) for all u != 0,
then
    B0(x,y)=L0(x^2*y+x*y^2).                            (F)
Indeed write B0=sum_ij b_ij*x^(2^i)*y^(2^j) as an F-valued polynomial. Alternation implies symmetry b_ij=b_ji and zero diagonal coefficients (after cancellation of the symmetric off-diagonal terms, uniqueness of the linearized polynomial applies). On substituting y=u^(-1), frequency comparison forces precisely the adjacent coefficients b_(i+1,i)=b_(i,i+1)=l_i, indices cyclic modulo d. This is the displayed form, since x^(2^d)=x.

### Degree obstruction

Use algebraic degree of a Boolean function on the d binary coordinates, i.e. degree of its unique multilinear polynomial. If differences along a spanning set all have degree <=r, then the function has degree <=r+1: express any basis difference by telescoping through the spanning set, and translations do not increase degree. A nonzero top monomial of degree >r+1 would have a basis difference of degree >r. Thus (E) implies deg h <= deg beta-1 if deg beta>=2, and h is constant if beta has degree <=1.

Suppose deg beta>=3. Taking suitable iterated coordinate differences gives a new solution of (E) with beta of degree exactly 3 and h of degree <=2 (choose D-3 coordinates of a top degree-D monomial; its remaining triple survives). Retain the notation beta,h. Their polarizations are the alternating trilinear form T(w,x,y)=Delta_w Delta_x Delta_y beta(0), which is nonzero, and the alternating bilinear form S(w,z)=Delta_w Delta_z h(0). Apply (F) to Delta_w of (E), where the quadratic polarization of Delta_w beta is T(w,.,.) and the linear slope of Delta_w h is S(w,.). For each w there is a unique b(w) in F with
    T(w,x,y)=Tr(b(w)*(x^2*y+x*y^2)),
    S(w,z)=Tr(b(w)*z).
The trace pairing is nondegenerate (trace is a nonzero linear functional by the polynomial root bound, then multiplication by a nonzero element is bijective). Thus b is a binary linear map and is nonzero. Alternation T(w,w,y)=0 for every y gives
    b(w)*w^2 + (b(w)*w)^(q/2)=0,
using Tr(c*y^2)=Tr(c^(q/2)*y). Squaring and dividing in the nonzero case yields the very restrictive condition
    b(w)=0 or b(w)=w^(-3) for every nonzero w.             (R)

For q>=16, a nonzero linear map satisfying (R) is impossible. Fix w with b(w)=w^(-3), and count possible z other than 0,w, putting r=z/w.
* If b(z)=0, then b(w+z)=b(w), so (1+r)^3=1; at most two such r.
* If b(z)=b(w), then r^3=1; at most two such r.
* Otherwise b(z)=z^(-3) and b(w+z)=(w+z)^(-3). Linearity gives (r^3+1)(r+1)^3=r^3. In characteristic two multiplication of this identity by r+1 gives r^7=1. There are at most six such r != 1.
Together with 0,w this permits at most twelve field elements, contradiction.

For q=8 the cube map on F* is bijective since gcd(3,7)=1. A nonzero b satisfying (R) must be injective: if z!=0 lies in its kernel, comparison of b(w+z)=b(w) implies w+z=w. Consequently b(w)=w^(-3) for all nonzero w, including b(1)=1. But S(1,1)=Tr(1)=1 since d=3, contradicting alternation. Thus deg beta<=2 for all d>=3.

### Completion of the cut classification

Now h is affine and beta quadratic or lower. Let L be the linear part of h and B0 the polar form of beta. Equation (E) gives the hypothesis of (F), so B0(x,y)=L(x^2*y+x*y^2). The polar form of L(x^3) is precisely this; hence beta-L(x^3) is affine. Combining h=L(x)+constant with beta gives the stated form of alpha,beta after absorbing L(x) into the common linear slope. Its dimension is 2+2d, so rank M=2q-2-2d. For d=1 there are no shared directions and rank zero; for d=2 there is one good a and two rows with disjoint B supports, so rank two. The same formula holds in both cases (the 2+2d-dimensional displayed family already supplies the full kernel). This finishes the exact quadratic defect theorem. QED.

## 3. Partition of every transverse direction plane by shear graphs

There is a useful multi-slice strengthening. For every lambda in F define B_lambda={(x,x^3+lambda*x)}. Their represented plane sets are pairwise disjoint by the earlier two-direction argument. In fact they partition ALL binary direction planes of H projecting injectively to F in the first coordinate.

For a chosen projected plane with distinct nonzero basis a,b and lifted direction second coordinates y_a,y_b, the equations
    x^2+a*x+lambda=y_a/a+a^2,
    x^2+b*x+lambda=y_b/b+b^2
have exactly one solution x,lambda: subtract, divide by a+b, and substitute. The triangle based at that x realizes the plane in B_lambda. This also gives the unique slice and unique triangle without counting. In particular the union has q^2*(q-1)*(q-2)/6 planes.

For d>=2 the full transverse incidence matrix on directions (a,y), a!=0, has rank q(q-1)-2d. To see this, its annihilator consists of f(a,y) with f(a,y)+f(b,z)=f(a+b,y+z) for distinct nonzero a,b. Taking z=0 shows f(a,y)+f(a,0) is independent of a (any two distinct nonzero a,c are linked by b=a+c). The common function of y is additive by the full equation, and a->f(a,0), extended by zero at zero, is additive as well. Thus annihilator dimension is 2d.

On these disjoint plane blocks the internal tetrahedron row space has rank q*binom(q-1,3). The internal obstruction dimension, before any mixed planes are introduced, is therefore
    q*binom(q-1,2)-q(q-1)+2d = q(q-1)(q-4)/2+2d.
This is an actual lower bound on the obstruction of the configuration consisting of all q graphs on independently affinely positioned quotient slices. Inductively split off the last slice by a new independent quotient coordinate: its plane set is disjoint from all previous internal plane sets (triangles across quotient slices have external directions). The prior split theorem extends every tuple of compatible internal labelings. Restriction of global direction coboundaries onto these blocks is precisely the common internal direction coboundary space, since arbitrary internal direction functions extend globally. Hence the quotient restriction is surjective onto the internal obstruction just counted.

## Scope and next mathematical step

This gives an explicit, exact quadratic shared-relation obstruction, not merely a construction of many compatible directions. It eliminates the possibility of extending the earlier simplex linear bound to all saturated slices, or even all Sidon slices. The partition by shears allows independent internal label assignments on all transverse planes; it gives a structured candidate family for correlated template analysis. It does NOT show a superquadratic Ramsey lower exponent: compatible configurations are not Ramsey-avoiding colorings, and the random-template threshold obstruction remains. The next question is whether constraints can be correlated across shear blocks to suppress all large compatible sets, not merely to create large gluing defects. Also investigate other Gold powers, and bounds for arbitrary disjoint-plane Sidon pairs.

APN/Sidon graph equivalence and Gold functions are standard (e.g. https://doi.org/10.1007/s12095-026-00908-9, and Gold-function literature). The proof here derives the specialized shared-plane, exact joint cut, and gluing statements from elementary field identities and the prior W163 split theorem. External priority is not established. No claim of original upstream credit, no root answer, no official checker or submission. Finite audits check the analytic deductions but are not their proof. The Mathlib helper candidates separately check local field identities; the full degree and finite-field incidence argument is analytic pending formalization.
