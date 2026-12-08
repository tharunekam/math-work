# All-rank local obstruction to improving the cyclic Sidorenko bound by fibre masses

W67 generation 7, independent lower-construction/mass optimization. This addresses the stronger already verified cyclic lower bound in FleetHelpers/SidorenkoDensity.lean, rather than claiming that the weaker repeated-fibre rank-six numerical construction is globally competitive. This is a new mathematical obstruction for this fixed model, not an upper bound on the true Turan density, a global optimality assertion, or a Lean verdict.

## Cyclic missing polynomial

Put m=r-1>=2 and q=k-1>m. For arbitrary positive real masses x indexed cyclically modulo q, the missing r-edge coefficient (with ordered sampling normalization) is the homogeneous polynomial

    P_q(x) = sum_{j mod q} sum_{a_0+...+a_{m-1}=m+1,
                                  sum_{i<s}a_i >= s+1 (1<=s<=m)}
                            (m+1)! / product_i a_i! * product_i x_{j+i}^{a_i}.

A missing word admits at most one such start. Indeed every colour with positive occupancy is in the m-window of any admissible start j. If another admissible start is at distance d in 1,...,m-1, the initial d colours at j contain at least d+1 vertices; the next m-d colours contain at most m-d vertices, contradicting the second start's prefix condition of length m-d. Thus the polynomial counts exactly the missing words, not a union bound. Dividing by (sum x)^r gives the missing fraction of the fixed cyclic construction. At uniform x=1, P_q=q*m^m by the unique positive cyclic cut on m slots. See the registered SidorenkoCover and SidorenkoDensity modules for the original clique obstruction.

## Two marked vertices: exact Hessian

Write S_j=sum_{i=0}^{j-1}(a_i-1) for the occupancy a of m-1 unmarked labelled vertices on an m-cycle. Then S_0=0,S_m=-1. Let J be the FIRST minimum among S_1,...,S_m. The cut J modulo m is the unique cut whose proper prefixes have sums >=0 and whose full sum is -1. For a prefix before wrap this follows from minimality; after wrap and before the final point it follows from strict inequality at every index before the first minimum and integrality. Conversely a cut with those prefix properties must be that first minimum modulo m: compare the unwrapped and wrapped prefix inequalities. Consequently J is uniform on 1,...,m under the uniformly distributed labelled unmarked words, by cyclic rotation equivariance.

Add two distinguished vertices, one at 0 and one at d with 1<=d<m. The new cumulative sums are S'_0=0, S'_j=S_j+1 for 1<=j<=d and S'_j=S_j+2 for d<j<=m. Now S'_m=1 and the unique positive cut is the LAST minimum among S'_0,...,S'_{m-1}. Indeed after this minimum every later proper prefix is strictly positive; after wrapping the increment of one gives positivity even at an earlier tied minimum. Conversely the positive cut forces the last minimum property.

Let A=min_{1<=j<=d} S_j and B=min_{d<j<=m} S_j. Since B<=-1, if A<=B then A+1<=0 and is strictly smaller than every later shifted value (>=B+2), so the last new minimum is in 1,...,d. If A>B, the integrality A>=B+1 means a later shifted value is <=A+1; if the only such minimum is at j=m, then B=-1, A>=0, and the initial zero at j=0 is strictly smaller than A+1. Thus the positive cut is in the arc 1,...,d iff A<=B, equivalently J<=d.

With the first marked vertex fixed at 0, there are m^(m-1) choices of the unmarked word; exactly d*m^(m-2) put the positive cut between the two marks (in the arc). Therefore exactly (m-d)*m^(m-2) put their relative linear displacement after rotation to the unique positive cut equal to +d. Rotating to the positive cut is a bijection with canonical admissible words with that positive displacement: the inverse rotates the first marked vertex back to 0. For d=0 all m^(m-1) unmarked choices have coinciding marks, yielding the same formula. The other displacement is negative, by reversing the roles of the two distinguished vertices.

Taking derivatives selects an ordered pair of distinct labelled vertex slots, giving the exact second-derivative coefficient for linear displacement d:

    h_d = r(r-1) m^(m-2) (m-d),       0<=d<m.

This counts all canonical words, including all cases of repeated colours. When summing the cyclic windows modulo q, both displacements d and d-q contribute when their absolute values are less than m. Set C=r(r-1)m^(m-2), and define the q by q window matrix W by (Wv)_j=sum_{i=0}^{m-1}v_{j+i}. Its diagonal Gram coefficient is m and the off-diagonal coefficient at cyclic distance d is max(m-d,0)+max(m-(q-d),0). Hence

    Hessian P_q(1,...,1) = C W^T W,
    v^T Hessian P_q(1) v = C sum_j (sum_{i=0}^{m-1} v_{j+i})^2.

The gradient is constant across coordinates by cyclic symmetry, so its restriction to the fixed-total-mass tangent space is zero. In particular there is no second-order mass improvement at the uniform point, for ANY k>r>2.

## Exact flat directions and local minimality

The nullspace of W consists precisely of vectors with v_{j+m}=v_j and all m-window sums zero. Subtraction of consecutive window equations proves necessity of periodicity; conversely periodicity makes the window sums constant, and the zero total implies the common sum is zero. Writing g=gcd(q,m), the nullspace on the zero-total tangent space is the space of g-periodic zero-total vectors.

For ANY positive g-periodic mass vector x, the q cyclic summands repeat with period g. The analogous m-cycle canonical polynomial includes every ordered word on its m slots exactly once, by the unique cut, and so equals (sum_{i=0}^{m-1}x_i)^r. Comparing repeated summands gives the exact identity

    P_q(x) = (q/m) (sum_{i=0}^{m-1} x_i)^r.

At fixed total mass this is the uniform missing value. These null directions are therefore genuinely flat, to every order, not merely a Hessian degeneracy. At each such periodic x the full gradient is itself g-periodic by invariance; constancy on the periodic fixed-total subspace forces that gradient to have equal coordinates.

On the orthogonal complement of the zero-total periodic directions inside the zero-total tangent space, the Hessian at uniform is positive definite. By continuity there is a neighbourhood of uniform in which its quadratic form remains positive definite on that fixed complement (compactness of its unit sphere). Given any x sufficiently close to uniform with the same total, orthogonally project it to the g-periodic affine subspace by averaging each congruence class, producing p. Then p is positive and in the same neighbourhood, x-p lies in the complement, and the first derivative at p in that direction is zero. Integrating the positive second derivative along the segment from p to x proves P_q(x)>P_q(p) unless x=p. Thus the uniform cyclic construction is locally optimal for every k>r>2, with exactly the g-periodic flat family near it. When gcd(q,m)=1 the local optimum is strict.

This prevents a direct small unequal-mass perturbation from improving the stronger Sidorenko construction. It does not exclude a nonlocal improvement or a refinement of its missing-pattern rules. The prior repeated-fibre optimization is still a valid smaller-model lower bound; it must not be represented as the best global bound.

## Exact executed replay

The companion JS enumerates every occupancy of m-1 unmarked vertices with multinomial weights for 2<=m<=9; it directly checks both unique cuts and the arc criterion for every d. It separately enumerates canonical multiplicity patterns for 2<=m<=11, checks each exact h_d, verifies the full window Gram matrix for q=m,...,3m, and checks periodic flat-family examples. Actual execution: 17576 occupancies, 134142 marked arc cases representing 359801318 labelled choices, 82498 canonical patterns, 2150 Gram entries and 35 periodic mass examples, all passed. The proof is general; the finite replay is corroboration, not a Lean kernel proof. Root IN_PROGRESS.
