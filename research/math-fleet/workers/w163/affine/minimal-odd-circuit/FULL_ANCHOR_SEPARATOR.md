# Full-anchor separator theorem: no density condition on cross matchings

Research-only continuation of the local separator theorem for W163. The minimal-odd-circuit theorem settles the Freiman density threshold, but the following stronger argument bypasses the entire cross-matching rigidity requirement whenever full anchors exist.

## Statement

Let S=A∪B in a finite binary vector space E, with A⊂a+U, B⊂b+V, and a+b outside U+V, where U,V are subspaces. Put W=U∩V. Write P(X) for the statement that every compatible direction-plane triangle sign on X admits a direction-affine graph primitive (edge labels for each direction d agree with an affine function on E/<d>). If P(A), P(B) and both A and B contain at least one full coset of W, then P(S). There is NO density, affine-independence, parallelogram-generation, or dimension assumption on any cross matching. If dim W≤1, the earlier proof already works without full anchors.

## Proof

Given a compatible triangle sign t on S, choose a graph primitive g (fix a base vertex, set its incident edges zero, and use t for the remaining edges). Extend g symmetrically to all ordered pairs with diagonal zero. Compatibility is exactly vanishing tetrahedral parity. Two primitives of the same t differ by a vertex switch, so we may independently switch A and B to make their internal directions affine using P(A),P(B).

For a full W-coset in A, let L_d(w) be the W-linear slope of its d-edge labels for nonzero d∈W, and put L_0=0. These slopes are also the slopes of the local affine edge functions on W, since the full coset determines them. Symmetry gives L_d(d)=0. For independent d,e∈W, compare the triangles (x,x+d,x+e) and their translates by w, all in the full coset. Their direction-plane signs agree, so L_d(w)+L_e(w)+L_{d+e}(w)=0. This identity also holds for d=e or a zero direction. Hence L_d(w) is an alternating bilinear form B_A(d,w). Similarly B_B on B. Switching the vertices of B by a quadratic whose polar form on W is B_A+B_B aligns the two shared-direction slope forms: take the sum of (B_A+B_B)(basis_i,basis_j) times the corresponding coordinate products for i<j, extending the coordinates linearly to E. Its edge derivative in any fixed direction is affine, and along d∈W its W-linear part is the desired polar form. The switch preserves direction-affineness inside B and all triangle signs.

Internal directions belonging to only one component are now handled. For d∈W the two local affine functions can be extended to a single affine function on E/<d>: their slopes agree on W/<d>, the intersection of their linear direction spaces, and the displacement a+b is outside U+V. Define a linear functional on the sum by slope agreement, prescribe its value on the independent displacement to match constants, and extend a basis. Cross directions are disjoint from U+V, so there is no conflict between the internal and cross extensions.

**Full-anchor cross edge.** Let A_* and B_* be full W-cosets in A,B. For any fixed direction d' connecting these two cosets, all points z∈A_* have z+d'∈B_*. Put J(z)=g(z,z+d'). The two triangles (z,z+d',z+e) and (z+e,z+d',z+d'+e) have the same direction plane for nonzero e∈W, so

    J(z)+J(z+e)=g(z,z+e)+g(z+d',z+d'+e).

The right side is independent of z since the local e-direction W-slopes agree. Therefore J has constant derivatives in every W direction, so J is affine on the full coset A_*. (Evaluate a derivative at a basepoint to see additivity of J minus its base value.) This establishes full-anchor cross-affineness for every d' joining the anchors.

**Transfer from the anchors to an arbitrary cross matching.** Fix any cross direction d, and let X_d={x∈A:x+d∈B}. If empty there is nothing to prove. All x∈X_d lie in one W-coset: x+x' belongs to U and also V since both corresponding B endpoints exist. Likewise all y=x+d lie in one W-coset of B. Choose fixed shifts s∈U and t'∈V taking these endpoint cosets to A_* and B_* respectively. For each x∈X_d write

    y=x+d,   z=x+s∈A_*,   w=y+t'∈B_*.

For any other x'∈X_d write e=x+x'∈W. Then all four points x,y,z,w and their translates by e are in S. For any two of these points define the derivative edge label

    D_e g(p,q)=g(p,q)+g(p+e,q+e).

Its triangle parity vanishes: each triangle and its translate have the same direction plane, and repeated-vertex triangles have zero parity by the symmetric zero-diagonal extension. Apply this to the triangles (x,y,z) and (y,z,w) and add:

    D_e g(x,y)=D_e g(x,z)+D_e g(z,w)+D_e g(w,y).

Consequently the function

    x ↦ g(x,y)+g(x,z)+g(z,w)+g(w,y)

is constant on X_d. Each of the last three terms is affine in x on the relevant W-coset: the first and last are internal edge labels of fixed directions s and t' (zero if degenerate), and the middle is the full-anchor cross edge of fixed direction d+s+t'. Their sum plus a constant is affine. Thus g(x,x+d) extends affinely on X_d. Because d lies outside U+V, quotienting by <d> is injective on the W-coset, so this affine function extends to E/<d>. Every cross direction is handled. QED.

## Why this changes the next step

The original sufficient condition required every cross matching to be Freiman-rigid. In dimension four a six-point odd circuit violates that condition even with full anchors; the new transfer uses extra translated triangle constraints to prove the required extension anyway. More generally, the same path argument works for partial anchors if fixed shifts carry the entire matching into a known affine anchor matching. This isolates the next meaningful issue: align shared slopes and build affine anchor matchings in the absence of full W-cosets. The minimal-odd-circuit theorem remains useful for establishing affine anchors when their density exceeds 3/8, and its near-extremal classification can guide the sparse case.

This is a structural feasibility/gluing result only. It does not raise the dimension of a Ramsey construction at a rate sufficient for unbounded log(N)/k², and it does not solve Erdős 161(i).

## Independent exact verification

The companion anchor_audit.py, using the prior W163 exact rank algorithm in affine_feasibility.py, tests 24 configurations with W=F₂⁴ and one private coordinate on each side plus an independent separating coordinate. Both sides have a full 16-point anchor and a partial fiber containing a translated six-point circuit. Each test independently verifies a cross matching of exactly six points whose Freiman relation space has a one-dimensional gap. It then checks P(A), P(B), and the full union using the direction-affine relation-cycle space versus equal-plane triangle relations. All 24 tests pass; all have a nonzero relation-cycle space, and none was skipped.

    {'tested': 24, 'nonzero_cycle_space': 24, 'six_point_bad_fibers': 24, 'local_infeasible_skipped': 0}

This confirms nonvacuous examples where the former hypothesis fails and the new theorem applies. The finite checks are not a proof or kernel receipt. The Lean companion formalizes only the translated path parity identity and cardinal/parity helpers, pending pinned verification.
