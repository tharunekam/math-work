# Nonarithmetic binary quadratic forms: four-point level bound

Status: mathematical proof and Lean implementation design. No compiled Lean proof is asserted.

## Exact algebraic scope

For real a,b,c and a rational vector z=(x,y), define

Q(z) = a*x² + 2*b*x*y + c*y².

Call the coefficient triple rationally proportional when there exist
t∈ℝ and A,B,C∈ℚ such that (a,b,c)=t*(A,B,C).

The strongest convenient finite theorem is:

If (a,b,c) is not rationally proportional, r≠0, S is any finite subset of
ℚ², and Q(z)=r for every z∈S, then |S|≤4.

Positive definiteness is unnecessary for this algebraic statement. It is
relevant only when interpreting Q as the Gram form of a planar lattice.
The theorem applies to integer vectors by the injective inclusion ℤ²→ℚ².

A suitable Lean interface is:

```lean
def binaryQuadraticValue (a b c : ℝ) (z : ℚ × ℚ) : ℝ :=
  a * (z.1 : ℝ) ^ 2 +
    2 * b * (z.1 : ℝ) * (z.2 : ℝ) +
    c * (z.2 : ℝ) ^ 2

def RatProportionalTriple (a b c : ℝ) : Prop :=
  ∃ (t : ℝ) (A B C : ℚ),
    a = t * (A : ℝ) ∧
    b = t * (B : ℝ) ∧
    c = t * (C : ℝ)

-- Proposed theorem signature; proof body not yet implemented.
theorem rat_binary_quadratic_level_card_le_four
    (a b c r : ℝ) (hr : r ≠ 0)
    (hnonarith : ¬ RatProportionalTriple a b c)
    (S : Finset (ℚ × ℚ))
    (hS : ∀ z ∈ S, binaryQuadraticValue a b c z = r) :
    S.card ≤ 4
```

## Mathematical proof

Write det(u,v)=u₁v₂−u₂v₁.

First, two rational vectors on the same nonzero level that satisfy
det(u,v)=0 differ only by sign. Indeed u is nonzero because Q(u)=r≠0.
Choose a nonzero coordinate of u. Collinearity then writes v=t*u for a
rational scalar t. Homogeneity gives r=Q(v)=t²*Q(u)=t²*r, hence t²=1
and t=1 or t=−1. Thus v=u or v=−u.

Next suppose three level points u,v,w have pairwise nonzero determinants.
Form the rational matrix

T = [ u₁²  2u₁u₂  u₂²
      v₁²  2v₁v₂  v₂²
      w₁²  2w₁w₂  w₂² ].

Direct polynomial expansion gives

det(T) = 2*det(u,v)*det(u,w)*det(v,w).

Therefore T is invertible over ℚ. The three equal-level equations say

T*(a,b,c)^T = r*(1,1,1)^T

after entrywise inclusion into ℝ. Multiplying by the rational inverse
shows

(a,b,c)^T = r * T⁻¹*(1,1,1)^T,

so the coefficient triple is rationally proportional, a contradiction.

Consequently a nonzero level contains at most two rational directions.
More concretely, choose a level point u. If every other level point is
collinear with u, all points belong to {u,−u}. Otherwise choose v on the
level with det(u,v)≠0. Every further level point w must satisfy
det(u,w)=0 or det(v,w)=0, because otherwise the three-point argument
applies. Thus every level point belongs to {u,−u,v,−v}, giving at most
four points.

The nonzero-level condition is essential without positive definiteness:
Q(x,y)=x²+√2*x*y has nonarithmetic coefficient ratios and vanishes on the
entire rational line x=0.

## Lean implementation path

The recommended implementation uses rational scalar algebra and finite
sets, without introducing Matrix.PosDef, abstract projective directions,
or a full QuadraticForm development.

1. Prove the collinearity lemma by splitting on u.1=0. In the nonzero case,
   use t=v.1/u.1; otherwise use t=v.2/u.2. The determinant equation gives
   the other coordinate, and the level equations give t²=1. Required
   tools are field_simp, ring/linear_combination, exact_mod_cast, and
   mul_eq_zero.

2. Prove the determinant factorization by Matrix.det_fin_three and ring,
   or use its expanded scalar expression directly.

3. Prove that three pairwise nonparallel rational level points force a
   rationally proportional coefficient triple. The lowest-overhead route
   is explicit Cramer numerators: each coefficient divided by r is a
   rational cofactor-sum divided by the nonzero rational determinant.
   Clearing that denominator reduces the three identities to polynomial
   linear combinations of the three level equations.

   An abstract adjugate route is also available, but requires more
   entrywise Rat-to-Real matrix coercion bookkeeping.

4. For the finite cardinality theorem, split on S.Nonempty and then on
   whether all points have determinant zero with the chosen first point.
   In the two-direction case prove S⊆{u,−u,v,−v} and use
   Finset.card_le_card followed by Finset.card_le_four.

The main implementation work is the rational/real coercion handling in
step 3. There is no remaining mathematical gap. Keeping the first
formal target over ℚ² avoids duplicate integer arguments; the ℤ²
corollary is a later image-cardinality transfer.

## Pinned API checks

All checks used Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474.

- Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean:
  Matrix.det_fin_three gives the explicit six-term determinant expansion.
  Git blob: 9f47c32c8ab7db3de8e5a201746f3b26357590f5.

- Mathlib/LinearAlgebra/Matrix/Adjugate.lean:
  Matrix.adjugate_mul gives adjugate A * A = A.det • 1.
  Matrix.mulVec_cramer gives A *ᵥ cramer A b = A.det • b.
  Git blob: 6f4e185c30b71c0456eedc2ce671df792c615797.

- Mathlib/Data/Finset/Card.lean:
  Finset.card_le_four bounds the cardinality of {a,b,c,d} by 4.
  Git blob: 4e5dc19df677dc5a9aa4a46067990ce08624547d.

## Intended geometric consequence

For a planar lattice with a nonarithmetic Gram triple, each positive
distance from a fixed lattice point has at most four lattice points at
that distance. For disjoint finite subsets A,B of such a lattice,
fixing a∈A therefore gives |B|≤4*D(A,B).

This would rule out the desired sublinear cross-distance asymptotic for
this lattice family. It does not resolve the original unrestricted
planar construction question.
