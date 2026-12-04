# Independent review of exact nonlocal matching identities

The integrator read the four pinned manuscripts and checked the structural
arguments below. All four identities pass this ordinary mathematical review.
Their implications are recorded separately from the unresolved scalar zero-free
disk. None is a new official Lean verdict.

## Added rows and the beta threshold

On the fixed saturated \(k\)-by-\(n\) base, deleting a selected edge proves
\(0\le c_j\le C\). Deleting the largest selected edge at an unused column
also gives \((n/k)C\le\sum_j(C-c_j)\le nC\).

The multiple-row replacement test is valid. Pair each positive-cardinality
alternating component with a negative-cardinality component. Each resulting
cardinality-preserving switch uses at most one new row. A cheaper enlarged
matching therefore contains a cheaper one-row switch. Conditional independence
of the new exponential entries gives the factor \(e^{-aT}\).
Permutation symmetry of the enlarged optimum's row set gives the binomial
normalization independently of its cost.

The integer moments of \(e^{-T}\in[0,1]\) determine its Beta(1,k) law.
The proposed surplus matrix is a genuine Gram matrix on the same base board.
Differentiating the physical mean formula and using uniqueness of the weighted
compact moment measure gives the conditional first moment. The survivor-count
formula conditioned on the maximum of independent exponentials yields the two
stated monotonicity assertions. It gives no lower bound on a complex
off-diagonal Gram entry.

## Both surpluses from one square core

The same alternating-component argument uses at most one new row and one new
column in an improving witness. The four cases in the manuscript exhaust all
such witnesses. The two separate new-to-old edges can attain their minima
together: they occupy different bipartite endpoint sets and the old completion
avoids both old endpoints. The three families of independent threshold tests,
followed by memorylessness, give the stated interaction \(\Psi_{a,b}\).

For the reduction to single-deletion minors, a one-hole matching corresponds to
a directed replacement path. Nonnegative cycles may be removed, so its savings
are \(d_i-\operatorname{dist}(j,i)\). A two-hole matching has two disjoint
paths. If the specified start and end are on distinct paths, their total
savings are bounded by \(\theta_j+\eta_i\); otherwise the bound is \(w_{ij}+W\).
When the latter is strictly larger, maximizing paths cannot intersect:
switching their tails would preserve total savings and contradict the former
bound. Removing cycles from the switched walks only increases savings.
This proves the positive-part identity, including the complementary
weak-inequality case.

The augmentation formula follows from the same decomposition with net
cardinality change one. Any balanced group has nonnegative switching cost
at an optimal \(k\)-matching. For unique optima, balanced nonempty groups
between consecutive optimal cardinalities cannot remain, proving the needed
nested support property. The augmented survival threshold dominates the
original retention threshold by the established positive-part identity.

The positive kernel with independent row, column and cross-block Laplace
parameters is legitimate. The physical surface \(r=ab\) is not closed under
addition, so its Gram positivity does not automatically solve the original
marked transform.

## Grounded Ferrers law for individual selected edges

Padding a strict rectangle with forbidden dummy-to-dummy edges leaves exactly
\(k\) real edges in every admissible perfect assignment. The contracted
replacement graph has the stated two surplus vertices and arc multiplicities.
On a generic optimal cell its shortest-path charts have unit Jacobian.
Deterministic equality at the terminal endpoint is kept as a pinned stratum;
random path ties and zero diagonal costs are null events.

The combined diagonal and off-diagonal exponential weight is the integral of
\((a+p(t))(b+q(t))\). In the grounded incoming Laplacian, the constant direction
has eigenvalue \(a\). First differences are triangular because a newly
admitted start has its endpoint later in the ordering. Including the last
row's factor \(b\) gives \(ab\prod(a+p_j)\). This accounts for all interior
death layers, not just the exterior paths.

At fixed starts, this determinant makes the endpoint measures independent
censored hazards. Their integrals give \(e^{-H(s_i)}\). Sorting starts
then yields independent gaps with exactly the stated product normalizer.
The cases with one zero surplus and with both zero surpluses have their
separate grounded/cofactor normalizers. The remaining orientation follows
from the rational marked identity at all positive integer surpluses, with
the final empty stage removed as described. The one-edge formula agrees
with these hazards.

The prior shortest-path/Ferrers method for square uniform assignments is
credited to Gilles Mordant, *A central limit theorem for the random assignment
problem*, arXiv:2608.05123, sections 2 and 5. The integrator verified this
attribution in the primary full text. The manuscript's strict-rectangle
exponential calculation is reviewed here on its own stated formulas.

## Gaussian determinant and the limits of randomization

The row-surplus tilt changes the independent Gaussian variances from \(1/i\)
to \(1/(a+i)\), with mass \(\prod i/(a+i)\). Conditional Gaussian evaluation
therefore gives the bounded cost test \(1/(1+\tau C)\).
Uniqueness of weighted integer moments in \(e^{-T}\), followed by Laplace
uniqueness, proves the joint law with an independent exponential multiplier.

Radial disintegration produces the tilted complex-sphere formula.
The factor \(h!\) from the independent exponential is essential and is
included. Compactness of \(C/T\in[1/n,k/n]\) justifies moment determination.
The no-death limit in the opposite queue orientation gives the required
unweighted occupation-sum law and hence the Dirichlet limit at \(T=0\).
The large-\(T\) limit follows from the lower support bound and the
conditional first moment.

The rank-one resolvent has a strictly signed imaginary part on the product
of upper half-planes and is locally dominated there. This proves
nonvanishing of the continued exponentially randomized transform.
Removing that multiplier is a substantive missing operation; no such
preservation theorem is asserted.

## Independent exact checks

The integrator ran the exact symbolic rank-two check with separate edge marks.
It derives the actual optimum directly from the global minimum entry and
three independent residual minima. The difference from the tagged queue
simplifies identically to zero for symbolic \(m,n,x,y\), including the
saturated endpoints.

A separate deterministic integer checker passed 9,216 one-surplus arrays,
5,376 two-surplus arrays, 24,064 single-/double-minor deficit identities,
and 2,114 retained-core augmentation and previous-value identities.
The small binary cases are exhaustive; the additional bounded-integer
cases use the explicit fixed seed in the source. These checks cover ties
through weak optimality comparisons and do not pretend that finite
sampling proves the probability laws.

Exact source hashes, commands, runtime versions, stdout and exit status zero
are preserved in [NONLOCAL_MATCHING_REPLAY.json](NONLOCAL_MATCHING_REPLAY.json).
The unrestricted matching conjecture remains open.
