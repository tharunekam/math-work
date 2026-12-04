# Pinned Mathlib APIs for the signed-cube route

This is an API and proof-planning audit, not a Lean verification receipt.
The exact root `Erdos86.erdos_86` remains unproved in this work.

## Source identities

All inspected sources are from Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

| Source | Git blob |
|---|---|
| `Archive/Sensitivity.lean` | `eb881605a2132f8a2d0f5dadc82dca3a168bc871` |
| `Mathlib/Analysis/CStarAlgebra/Matrix.lean` | `177e5295e090342da90f98fe593c2ad160ce0c93` |

Primary source links:

- https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Archive/Sensitivity.lean
- https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/CStarAlgebra/Matrix.lean
- https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Matrix/Normed.lean

## Existing Huang formalization

`Archive.Sensitivity` uses the same underlying cube vertex type as the root
problem: `Sensitivity.Q n` is an abbreviation for `Fin n → Bool`. Its
adjacency is expressed as unique coordinate disagreement, whereas the
Formal Conjectures graph uses the cardinality-one disagreement set.

The relevant proved declarations are:

- `Sensitivity.f_squared (v : V n)`:
  `f n (f n v) = (n : ℝ) • v`.
- `Sensitivity.f_matrix (p q : Q n)`:
  `|ε q (f n (e p))| = if p ∈ q.adjacent then 1 else 0`.
- `Sensitivity.dualBases_e_ε n`: supplies the cube-indexed basis and its
  coordinate functionals.
- `Sensitivity.huang_degree_theorem`: a vertex set of size at least
  `2^m+1` in `Q (m+1)` has a vertex with at least `sqrt(m+1)` neighbors
  within the set.

The module defines one canonical signed operator recursively, on the
recursively defined vector space `V 0 = ℝ`, `V (n+1) = V n × V n`.
It does not give an arbitrary odd-face signing theorem or a Euclidean
operator-norm estimate directly. The ordinary product/function norm must
not be silently identified with the Euclidean norm.

Mathlib's pinned `lakefile.lean` declares `lean_lib Archive`, so the current
verification driver can request `Archive.Sensitivity` as an import and
build it with `lake build Archive.Sensitivity`. This has not been run in
the fleet checker yet. `import Mathlib` by itself does not import this
archive module.

## Euclidean matrix norms already available

Use `Mathlib.Analysis.CStarAlgebra.Matrix` with
`open scoped Matrix.Norms.L2Operator`.
The inspected module supplies:

- `Matrix.toEuclideanCLM`: square matrices as continuous linear operators
  on Euclidean space, packaged as a star algebra equivalence.
- `Matrix.toEuclideanCLM_toLp` and `Matrix.ofLp_toEuclideanCLM`: connect
  its evaluation to ordinary matrix-vector multiplication.
- `Matrix.inner_toEuclideanCLM`: the real inner product agrees with the
  matrix quadratic form.
- `Matrix.l2_opNorm_conjTranspose_mul_self`:
  `‖Aᴴ * A‖ = ‖A‖ * ‖A‖`, including rectangular matrices.
- `Matrix.l2_opNorm_mul`: submultiplicativity for rectangular products.
- `Matrix.l2_opNorm_diagonal`: the diagonal operator norm is the maximum
  modulus of its diagonal entries.
- `Matrix.l2_opNorm_mulVec`: the operator bound, with the vector explicitly
  typed as `EuclideanSpace`.

Thus a real symmetric cube matrix `S` satisfying `S*S = n • 1` has
Euclidean norm `sqrt(n)` by the existing C-star identity and scalar
diagonal norm formula. No new spectral decomposition theorem is needed.

## Most direct arbitrary odd-face proof

For a symmetric real matrix whose cube-edge entries are `±1` and whose
other entries are zero, assume the product around every coordinate face
is `-1`.

1. The diagonal of `S*S` is `n`, since each vertex has `n` cube neighbors.
2. At distinct endpoints with no common cube neighbor, the off-diagonal
   product entry is zero.
3. If there is a common neighbor `v`, the endpoints can be written as
   `flip v i` and `flip v j` for distinct `i,j`. The already verified
   `MathFleet.W33.CubeBridge.cube_common_neighbor` identifies every other
   common neighbor as `flip (flip v i) j`. Hence there are exactly two.
4. The two path products cancel because the four edge signs are `±1` and
   their product is `-1`.

This proves `S*S=nI` directly. It avoids proving that every odd-face
signing is gauge equivalent to the archived canonical signing. A useful
next geometric lemma would state the common-neighbor set explicitly as
the two-element set described in step 3.

The all-ones Rayleigh quotient then gives the density estimate for the
odd-face class. Rectangular layer-block estimates can be derived by
zero-extension of a layer vector and restriction of the output, followed
by the existing Euclidean operator bound.

## Remaining mathematical boundary

An arbitrary C4-free cube subgraph need not have odd parity on every face.
Neither the archived sensitivity theorem nor the C-star norm API proves
that an edge-maximizing minimum-energy graph has few even faces. The
normalization/defect estimate required to reach the unrestricted root
problem remains an independent mathematical obligation. The scalar
signed defect and layer-block operator norms must also be kept distinct.
