# Independent review of the first research checkpoint

This is an informal proof review plus an independent exact-arithmetic replay.
It is not a Lean formalization of the finite-height proposition and does not
establish the full catalog conjecture.

## Finite-height argument

The representation of every point by a ternary vector follows from maximality
of the chosen dissociated basis: any relation involving an additional point
must use that point with coefficient +1 or -1. Distinct positive evaluations
exclude equal or antipodal representative vectors.

The finite system keeps one dependence for each (d+1)-subset and preserves
the signs of every nonzero ternary basis expression. Thus it preserves both
the lower and the upper bound on dissociation dimension. Scaling the original
basis makes all strict positive gaps at least one, proving feasibility.

The vertex step is sound: minimizing the largest represented point on a
bounded objective sublevel yields a compact set, since each basis coordinate
is itself a represented point. An extreme point of the minimizing face is
an extreme point of the original feasible polyhedron. There must be at least
one active inequality among d independent active rows because all homogeneous
rows annihilate the original nonzero basis.

Cramer's rule and multiplication by the absolute nonzero determinant give
integer coordinates. Determinant expansion along the right-hand side produces
exactly t replacement-row determinants. The expansion bounds and
t*2^(t-1) <= (d+1)^(t-1) for d >= 3 establish the stated general height bound.

## Refined five-dimensional arithmetic

After dividing each homogeneous row by its gcd, its norm is bounded by the
sum of the six largest absolute scalar products with distinct ternary
antipodal classes. Enumerating sorted primitive absolute coordinates 0..6
therefore bounds every possible row, even though the necessary condition may
admit rows that are not realizable. This permissiveness is safe for an upper
bound. A gap between two distinct positive points has squared norm at most 17;
the otherwise larger all-two absolute vector would require antipodal points.

The Hadamard expression decreases with the number t of active inequalities,
so t=1 gives floor(sqrt(5)*120^2) = 32199. The separate odd bound uses four
independent homogeneous rows and a primitive odd kernel vector. Its rank-one
premise is essential: the arbitrary-rank vertex construction does not preserve
parities.

`verify_checkpoint.py` independently recomputes the complete normalized sign
determinant histogram using Bareiss elimination, and the row bounds using both
signs of all ternary vectors. It also compares the search oracle to direct
subset-sum enumeration and checks the relation-pattern pruning on all tested
small increasing tuples. `checkpoint-check.json` records the actual replay.

The bounds make a fixed case finite. No exhaustive configuration search over
the resulting interval has been completed. Historical originality of these
supporting bounds is not asserted.
