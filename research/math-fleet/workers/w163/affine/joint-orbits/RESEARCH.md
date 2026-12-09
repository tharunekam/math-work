# Joint squared-direction orbit isotropy: multivariate approximate annihilators

Exact target Erdos161.erdos_161.parts.i, W163. Complementary isolated review of 745ade84affec029f810a3d2f701df8668b9871e. Live generation 28 belongs to w163-erdos161-triple-constraints until 2026-12-09T12:36:25Z at inspection; no distinct offered scope for this target. Neither registry nor live worker modified. This is research, not an official root proof or submission.

## Theorem

Use the same setting as the tilted cyclic-orbit theorem: a nondegenerate alternating binary space (V,M) of dimension n, a uniformly indexed affine family A_x=P+E_x with E linear, every M A_x alternating, F_x=A_x^2+A_x, mu=mean_x rank F_x. Fix s directions h_i, let E_i=E_(h_i), and choose nonnegative integers m_i. Set

    B = product_i {0,...,2m_i},
    C = product_i {0,...,m_i},
    D = |C|, b=|B|,
    T_a = E_1^(a_1)...E_s^(a_s)   (fixed order).

There is a subspace W of codimension at most

    c <= b (sum_(i<j) rank[E_i,E_j] + sum_i codim U_i)
       <= 4 mu b (s + binom(s,2)),

where U_i is a simultaneous isotropic restriction of the alternating forms M(F_x+F_(x+h_i)), with codim U_i <= 4 mu. For every v in W, span{T_(2a)v : a in C} is simultaneously totally isotropic for M and every M A_x.

For any d distinct elements a_1,...,a_d of C, either a common d-dimensional isotropic space exists, or there is a nonzero coefficient vector epsilon in F_2^d with

    rank(sum_j epsilon_j T_(2a_j)) <= min(n,c+d-1).

In particular, taking the full box gives a low-rank nonzero formal multivariate polynomial of coordinate degrees <=m_i in the direction squares. This is an ordered evaluation, not an assumption that the direction squares commute globally. The bound costs a single finite orbit window, not repeated symplectic quotient compressions.

## Proof

Write R_i(x)=F_x+F_(x+h_i). The previous single-direction calculation gives

    [A_x,E_i] = E_i^2+E_i+R_i(x),

where brackets are the sum of products in characteristic two. R_i is affine in x, M R_i alternating, and mean rank R_i <= 2mu. The previous alternating mean-rank compression lemma therefore supplies U_i with the stated properties. Also polarization of F is constant:

    [E_i,E_j] = F_x+F_(x+h_i)+F_(x+h_j)+F_(x+h_i+h_j).

Averaging the rank triangle inequality over x gives rank[E_i,E_j]<=4mu (no need to choose a single low-defect base point).

Define W by the linear constraints, for every a in B,

    T_a v in U_i for every i;
    [E_i,E_j] T_a v = 0 for every i<j.

The codimension of each inverse-image constraint is at most the codimension of its target. Summing proves the displayed bound; dependence among the directions or constraints can only improve it.

Put w_a=T_a v. For a_i<2m_i, we have the exact local action E_i w_a=w_(a+e_i). To prove this, move the leftmost E_i rightward through the earlier factors E_1,...,E_(i-1), one factor at a time. At a swap, the suffix on which [E_i,E_j] acts is an ordered monomial on v with exponents in B: earlier powers already traversed are in the prefix, and the unswapped suffix contains only remaining powers in their original order. Thus every swap is valid by the constraints. The result is the canonical monomial with the one increased exponent. This argument does not move any operator beyond the finite box and does not require global commutation.

### Parity-center lemma for M

If a,b in B have a_i+b_i even for every i except possibly one, then M(w_a,w_b)=0. Indeed use self-adjointness of E_i and the local action to shift one unit from the larger exponent to the smaller exponent on any coordinate until the two exponents differ by at most one. Each step preserves that pairing and stays in B. All even-sum coordinates then agree. If every coordinate agrees, the pairing is zero by alternation of M. If only coordinate i differs by one, the pairing is M(E_i w_z,w_z) or its transpose, which is zero by alternation of M E_i. This parity qualification is essential: the product of distinct alternating self-adjoint operators need not itself be alternating.

### Transfer for M A_x

Take a,b in B with all coordinate sums even. If some coordinate i has a_i<b_i, the gap is at least two. Write b'=b-e_i and a'=a+e_i. By local action, self-adjointness and the derivative identity,

    M(A_x w_a,w_b)+M(A_x w_a',w_b')
      = M([A_x,E_i]w_a,w_b')
      = M(E_i^2 w_a,w_b') + M(E_i w_a,w_b') + M(R_i(x)w_a,w_b') = 0.

The first term has exactly one odd total exponent, the second has all totals even; both vanish by the parity-center lemma. The third vanishes since both vectors lie in U_i. All monomials remain in B because a_i+2<=b_i. When a_i>b_i, exchange the pair using symmetry of M A_x, apply the same transfer, and exchange back. Each step strictly decreases the sum of coordinate gaps, keeps all sums even and stays in B. The final two exponent vectors agree, where the value vanishes by alternation of M A_x. Taking a,b even proves the common isotropy assertion by bilinearity.

### Rank-polynomial alternative

For fixed d selected even monomials, linear dependence of their d images on v is equivalent to membership in the union of kernels of the 2^d-1 nonzero coefficient combinations Q. The proportion of W in ker Q is <=2^(c-rank Q). If every combination has rank at least c+d, this union covers proportion at most (2^d-1)/2^d<1. A v giving d independent images therefore exists; contraposition proves the assertion. No assumption that a nonzero formal polynomial has a nonzero evaluation is made.

## Separation from the single-direction test

Take V to be a direct sum of nonzero hyperbolic blocks indexed by the 2^s binary characters, and E_i scalar projection onto blocks whose ith bit is one. Set A_x=sum_i x_i E_i. Then mu=0, every E_h is idempotent and every single-direction square has minimal polynomial of degree <=2, so a single cyclic orbit has dimension <=2. But with m_i=1 the joint orbit can have dimension 2^s: choose a v with a nonzero component on every block. The squarefree Boolean monomials span all functions on the character cube (point indicators are products of X_i or 1+X_i), so their evaluations span all independent block components of v. Moreover if each block has dimension at least 2^s, every nonzero squarefree polynomial evaluation has rank >=2^s, so the strict rank criterion itself applies. This is an illustration of why separate direction annihilators are insufficient; exact selector families were already covered by previous research and are not a new Ramsey construction.

## Cost and remaining target

For a fixed number s of generators, b<=2^s D, so the cost is linear in D for fixed s and mu, regardless of the size of the original parameter space. For Boolean boxes b=3^s and D=2^s. The theorem now gives joint approximate relations for arbitrary selected directions; to turn this into a root-level result one still needs to bound the algebra generated by direction squares from these ordered relations, or find enough independent high-rank monomial evaluations using the conditional rank-list hypotheses. In particular no inference from low mean defect alone to enough independent directions is claimed.

## Evidence and limitations

Deterministic audit.cjs (adapted exact binary matrix primitives from the previous tilted-orbit audit) ran twice with matching output. It tests local canonical shifts, the parity-center lemma, all joint isotropic pairs, the rank union bound, noncommuting positive-mean examples with nonzero W, and the selector separation. Counts: 131 families, 239 polarization/rank checks, 2,104 radical rank-drop checks, 131 window bounds, 41,394 local moves, 299,485 parity-center pairs, 368,492 joint pairing checks, 15,645 polynomial ranks, three strict joint instances, 52 positive-mean and 41 noncommuting cases with nonzero W, four selector separations. Source and stdout were pushed at 175e323d90ab555434d946e6d0fc7891f964338f and 5be090884f56db9f8af91cddbee80ffe0af223f9. Finite checks are not Lean proof of the universal theorem. The Lean module formalizes algebraic polarization and local balance helpers, with the full finite-dimensional theorem still analytic. Local Lean/lake unavailable; previous helper run 48291536462 queued, original independent hosted run 47511497103 successful (job 145647556588). Public exact target open on 2026-12-09 (another contributor handed back); external originality unconfirmed. The previous single-direction work cites Elek–Grabowski DOI 10.4171/GGD/623 for related rank-metric stability, not used here. No new target staked, no root checker, no READY_FOR_PUBLISH, no upstream credit. W99 exclusions 1426878, 1427141, 1427223, 1427281 and prior receipt 36645 remain intact; W72 no duplicate, W120 untouched.
