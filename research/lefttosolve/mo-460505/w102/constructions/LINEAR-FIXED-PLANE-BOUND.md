# Fixed-plane and elementary-abelian kernel restrictions (2187,3,27)

Conditional mathematical result, independent of the Bose searches. No candidate or reserved interval is retired. The unrestricted existence statement is not proved. Inputs: [ClosedPlaneGeneration](../ClosedPlaneGeneration.md), [EXTENSION-112](EXTENSION-112.md), [PROJECTIVE-TRIANGLE](PROJECTIVE-TRIANGLE.md), and [LINEAR-AUTOMORPHISM-OBSTRUCTION](LINEAR-AUTOMORPHISM-OBSTRUCTION.md) (the latter at 5c6bf6e7a299f208ce8a14702c2de2edc3bdffdb).

**Proposition.** For the regular translation model on V=F_3^7 with uniform geometric line size 3 and triangle hull size 27, the linear automorphism group G has order dividing 27. Every nonidentity order-three element has Jordan type (3,3,1) or (3,2,2), and fixes a vector host pointwise. The kernel of the action of G on a G-invariant vector host is elementary abelian of order at most nine.

## Fixed spaces and the kernel

The fixed point set of any incidence automorphism is closed: the unique third point of a pair of fixed points is fixed. Every proper closed set in these parameters has size at most 27. Indeed, if it contains more than three points, it contains a noncollinear triple and its 27-point hull; any additional point forces the whole geometry by ClosedPlaneGeneration. Hence for a nonidentity linear automorphism, its vector fixed space has dimension 0, 1, or 3.

The preceding automorphism obstruction proves G is a 3-group and contains no nontrivial square-zero unipotent. An order-three element has Jordan blocks of size at most three; its fixed-space dimension is the number of blocks and is at least ceil(7/3)=3. Thus it has exactly three blocks, necessarily (3,3,1) or (3,2,2). Its fixed space is a 27-point closed vector plane. An element of order nine must have a block of size seven: otherwise its nonidentity cube is square-zero. Order 27 or higher is impossible in GL(7,3). An order-nine element therefore has fixed space of dimension one.

G fixes some host H setwise, since there are 109 hosts and a 3-group has a number of fixed hosts congruent to 109 modulo three. The restriction to H has image of order at most three by the local classification. Let K be its kernel. For every nonidentity g in K, the fixed space is exactly H (it contains H and cannot be larger); g has order three, since order nine would have one-dimensional fixed space. Thus K acts freely on V minus H. In particular |K| divides 2187-27=2160, whose 3-part is 27.

In fact K is elementary abelian. Set Q=V/H. The 3-group K has a nonzero common fixed vector in Q: its action on the 81 vectors of Q has a number of common fixed vectors divisible by three, and zero is fixed. Choose a representative x outside H. The map g -> gx-x is an additive group homomorphism K -> H, since gx-x belongs to H and K fixes H pointwise. Its kernel is trivial because every nonidentity g fixes exactly H. Thus K is elementary abelian.

## Matrix restrictions

Choose a linear splitting V=H direct sum Q. Write the matrix of g in K as
    [ I  A_g ]
    [ 0 I+B_g ].
The quotient action is faithful: if B_g=0 then (g-I)^2=0. For nonidentity g, deleting the bottom fixed vector from each Jordan block gives the induced quotient Jordan type (2,2) or (2,1,1), respectively. In particular B_g^2=0 for every g. Since K is abelian, B_g and B_h commute; the square-zero property of B_(gh)=B_g+B_h+B_g B_h gives 2 B_g B_h=0, hence B_g B_h=0. Therefore g -> B_g is additive.

Put W=intersection of all ker B_g in Q. Every B_g has image in W. The equation A_g B_h=A_h B_g follows by comparing upper-right blocks of gh and hg. For nonidentity h, A_h restricted to W is injective: if A_h u=0 for u in W then (0,u) is fixed, hence u=0. If B_h v=0, the equation gives A_h B_g v=0 for every g, and B_g v is in W. Thus B_g v=0 for every g. It follows that ker B_h=W for each nonidentity h.

If K is nontrivial, W is proper by faithfulness. For every v outside W the linear map g -> B_g v from K into W is injective. In particular |K| <= 3^dim(W). Consequently the only possible case with |K|=27 has dim(W)=3.

## Excluding the 27-element kernel

Suppose |K|=27, so dim(W)=3 and Q/W is one-dimensional. Choose a vector t_0 in Q outside W. The map g -> B_g t_0 identifies the additive group K with W. Write g_w for the element identified with w. In coordinates V=H direct sum W direct sum F_3, the action is
    g_w(h,u,t) = (h + M(w,u) + a(w)t, u+wt, t),
where M(w,u)=A_(g_w)u and a(w)=A_(g_w)t_0. The map M is bilinear: additivity in w holds on W by the group law, since all B_g vanish there. Commutation gives symmetry M(w,u)=M(u,w), taking the upper-right block identity on t_0. For w nonzero, the map u -> M(w,u) is injective and hence bijective from W onto H. In particular M has no zero divisors. The group law gives
    a(w+w') = a(w)+a(w')+M(w,w').
Thus L(w)=a(w)-(1/2)M(w,w) is linear over F_3. Replacing h by h-L(u) removes this linear term, giving the same action with a(w)=(1/2)M(w,w).

We need the following elementary fact for a symmetric bilinear map M between three-dimensional F_3 spaces with no zero divisors: the 13 nonzero squares q(w)=M(w,w), counted up to w -> -w, meet each pair {h,-h} of nonzero vectors of H exactly once. First, q(w)=q(v) implies M(w-v,w+v)=0, so v=±w. Second, q(w)=-q(v) for nonzero w,v is impossible. They would be independent, since dependent nonzero vectors differ by sign and have equal nonzero squares. Define the linear endomorphism C=L_w^{-1} L_v of W, where L_z(u)=M(z,u); this notation L_z is distinct from the linear correction L above. Symmetry and the assumed opposite squares give Cw=v and Cv=-w. On span(w,v), the characteristic polynomial is X^2+1, irreducible over F_3. The induced operator on the one-dimensional quotient has eigenvalue lambda in F_3. This is an eigenvalue of C on W as well, by the characteristic polynomial of a block triangular matrix. But C-lambda I=L_w^{-1} L_(v-lambda w) is invertible, since v-lambda w is nonzero. Contradiction. The 26 vectors ±q(w) (one pair for each nonzero projective w) therefore exhaust H minus zero.

Now use the 112 short directions S, a G-invariant projective cap. Exactly four lie in H by the host classification. None outside H can have t=0: for a vector (h,u,0) with u nonzero, a nonzero w gives three distinct orbit representatives (h+j M(w,u),u,0), j=0,1,2, on one projective line. The cap property rules this out. Normalize every remaining short direction to t=1. Under K, the invariant c=h-(1/2)M(u,u) labels the orbits, each of size 27: varying w changes u to u+w and preserves c, so each orbit contains exactly all representatives (c+(1/2)q(u),u,1). There are 108 short directions outside H, hence four distinct such orbit labels.

Even two different labels c,d are impossible. For any nonzero b, the three representatives
    (c,0,1), (c+(1/2)q(b),b,1), (d+(1/2)q(b),-b,1)
belong to the proposed cap and are distinct projective points. Their sum is (d-c+q(b),0,0). Since the signed nonzero squares exhaust H minus zero, either q(b)=c-d for some b or q(b)=d-c for some b. In the second case exchange c,d in the displayed triple. In either case the three representatives sum to zero and are projectively collinear. This contradicts the cap condition, excluding |K|=27.

Thus |K| divides nine and |G| divides 27.

## Scope

This is a further exact conditional obstruction on linear symmetries; it does not rule out asymmetric translation models, nontranslation systems, or either unrestricted existence direction. It uses previously established geometric reductions and elementary finite-dimensional linear algebra, not Lean or a newly run official checker. No search range or ownership record is altered by the mathematics.
