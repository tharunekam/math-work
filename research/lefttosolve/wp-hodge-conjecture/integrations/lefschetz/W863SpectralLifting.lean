prelude
import Init.Data.Rat.Lemmas

/-! A rational polynomial in an operator produces filtered preimages when it kills the
kernel of a quotient and fixes the desired quotient class. The source level need only be
stable under the operator. Coefficients are recorded in increasing degree order. -/

namespace W863SpectralLifting

universe u v w x

/-- The rational vector space identities used by the polynomial calculation. -/
structure Space (E : Type u) where
  zero : E
  add : E → E → E
  sub : E → E → E
  scale : Rat → E → E
  sub_self : ∀ x, sub x x = zero
  eq_of_sub_zero : ∀ {x y}, sub x y = zero → x = y
  sub_add : ∀ a b c d, sub (add a b) (add c d) = add (sub a c) (sub b d)
  scale_sub : ∀ a x y, scale a (sub x y) = sub (scale a x) (scale a y)
  scale_zero : ∀ x, scale 0 x = zero
  scale_one : ∀ x, scale 1 x = x
  scale_mul : ∀ a b x, scale a (scale b x) = scale (a * b) x
  scale_add : ∀ a b x, add (scale a x) (scale b x) = scale (a + b) x

/-- A rational linear map, with the operations written explicitly to keep the proof
independent of a scalar-extension implementation. -/
structure Linear {E : Type u} {F : Type v} (e : Space E) (f : Space F)
    (map : E → F) : Prop where
  zero : map e.zero = f.zero
  add : ∀ x y, map (e.add x y) = f.add (map x) (map y)
  sub : ∀ x y, map (e.sub x y) = f.sub (map x) (map y)
  scale : ∀ a x, map (e.scale a x) = f.scale a (map x)

/-- Evaluate a rational polynomial at an endomorphism and apply it to a vector. -/
def polynomial {E : Type u} (e : Space E) (T : E → E) : List Rat → E → E
  | [], _ => e.zero
  | a :: p, x => e.add (e.scale a x) (T (polynomial e T p x))

def value : List Rat → Rat → Rat
  | [], _ => 0
  | a :: p, μ => a + value p μ * μ

theorem map_polynomial {E : Type u} {F : Type v} (e : Space E) (f : Space F)
    (T : E → E) (S : F → F) (u : E → F) (hu : Linear e f u)
    (commute : ∀ x, u (T x) = S (u x)) (p : List Rat) (x : E) :
    u (polynomial e T p x) = polynomial f S p (u x) := by
  induction p with
  | nil => exact hu.zero
  | cons a p ih =>
    simp only [polynomial, hu.add, hu.scale, commute, ih]

theorem polynomial_sub {E : Type u} (e : Space E) (T : E → E) (hT : Linear e e T)
    (p : List Rat) (x y : E) :
    polynomial e T p (e.sub x y) = e.sub (polynomial e T p x) (polynomial e T p y) := by
  induction p with
  | nil => exact (e.sub_self e.zero).symm
  | cons a p ih =>
    simp only [polynomial, e.scale_sub, ih, hT.sub, e.sub_add]

/-- The polynomial is constant on every quotient fiber if it kills the kernel. -/
theorem fiber_constant {E : Type u} {F : Type v} (e : Space E) (f : Space F)
    (T : E → E) (hT : Linear e e T) (u : E → F) (hu : Linear e f u)
    (p : List Rat) (kill : ∀ z, u z = f.zero → polynomial e T p z = e.zero)
    {x y : E} (hxy : u x = u y) : polynomial e T p x = polynomial e T p y := by
  apply e.eq_of_sub_zero
  rw [← polynomial_sub e T hT]
  apply kill
  rw [hu.sub, hxy, f.sub_self]

theorem eigenvalue {F : Type v} (f : Space F) (S : F → F) (hS : Linear f f S)
    (p : List Rat) (μ : Rat) {y : F} (hy : S y = f.scale μ y) :
    polynomial f S p y = f.scale (value p μ) y := by
  induction p with
  | nil => exact (f.scale_zero y).symm
  | cons a p ih =>
    simp only [polynomial, value, ih, hS.scale, hy, f.scale_mul, f.scale_add]

structure Stable {E : Type u} (e : Space E) (T : E → E) (A : E → Prop) : Prop where
  zero : A e.zero
  add : ∀ {x y}, A x → A y → A (e.add x y)
  scale : ∀ a {x}, A x → A (e.scale a x)
  operator : ∀ {x}, A x → A (T x)

theorem polynomial_mem {E : Type u} (e : Space E) (T : E → E) (A : E → Prop)
    (stable : Stable e T A) (p : List Rat) {x : E} (hx : A x) : A (polynomial e T p x) := by
  induction p with
  | nil => exact stable.zero
  | cons a p ih => exact stable.add (stable.scale a hx) (stable.operator ih)

/-- Rational source and target, their scalar extensions, and an intertwining operator.
Only the extended kernel is used; the rational map needs no chosen section. -/
structure Diagram (V : Type u) (W : Type v) (E : Type w) (F : Type x) where
  rationalSource : Space V
  source : Space E
  target : Space F
  quotient : V → W
  includeSource : V → E
  includeTarget : W → F
  extend : E → F
  rationalOp : V → V
  sourceOp : E → E
  targetOp : F → F
  target_injective : ∀ {x y}, includeTarget x = includeTarget y → x = y
  square : ∀ x, extend (includeSource x) = includeTarget (quotient x)
  include_linear : Linear rationalSource source includeSource
  extend_linear : Linear source target extend
  source_linear : Linear source source sourceOp
  target_linear : Linear target target targetOp
  include_commutes : ∀ x, includeSource (rationalOp x) = sourceOp (includeSource x)
  extend_commutes : ∀ x, extend (sourceOp x) = targetOp (extend x)

variable {V : Type u} {W : Type v} {E : Type w} {F : Type x}

def corrected (d : Diagram V W E F) (c : Rat) (p : List Rat) (x : V) : V :=
  d.rationalSource.scale c (polynomial d.rationalSource d.rationalOp p x)

private theorem include_corrected (d : Diagram V W E F) (c : Rat) (p : List Rat) (x : V) :
    d.includeSource (corrected d c p x) =
      d.source.scale c (polynomial d.source d.sourceOp p (d.includeSource x)) := by
  unfold corrected
  rw [d.include_linear.scale, map_polynomial _ _ _ _ _ d.include_linear d.include_commutes]

theorem quotient_corrected (d : Diagram V W E F) (c : Rat) (p : List Rat) (x : V) :
    d.includeTarget (d.quotient (corrected d c p x)) =
      d.target.scale c (polynomial d.target d.targetOp p (d.includeTarget (d.quotient x))) := by
  rw [← d.square, include_corrected, d.extend_linear.scale,
    map_polynomial _ _ _ _ _ d.extend_linear d.extend_commutes, d.square]

/-- The correction is independent of the original rational preimage. -/
theorem corrected_independent (d : Diagram V W E F)
    (injective : ∀ {x y}, d.includeSource x = d.includeSource y → x = y)
    (c : Rat) (p : List Rat)
    (kill : ∀ z, d.extend z = d.target.zero → polynomial d.source d.sourceOp p z = d.source.zero)
    {x y : V} (same : d.quotient x = d.quotient y) : corrected d c p x = corrected d c p y := by
  apply injective
  rw [include_corrected, include_corrected]
  apply congrArg (d.source.scale c)
  apply fiber_constant d.source d.target d.sourceOp d.source_linear d.extend d.extend_linear p kill
  rw [d.square, d.square, same]

/-- Starting from any rational lift, apply a rational polynomial to recover level A.
The witness z is any filtered lift after extension. It need not be rational. -/
theorem filtered_lift (d : Diagram V W E F) (A : E → Prop) (stable : Stable d.source d.sourceOp A)
    (p : List Rat) (c : Rat)
    (kill : ∀ z, d.extend z = d.target.zero → polynomial d.source d.sourceOp p z = d.source.zero)
    (w : W) (fixed : d.target.scale c (polynomial d.target d.targetOp p (d.includeTarget w)) =
      d.includeTarget w)
    (x : V) (hx : d.quotient x = w) (strict : ∃ z, A z ∧ d.extend z = d.includeTarget w) :
    d.quotient (corrected d c p x) = w ∧ A (d.includeSource (corrected d c p x)) := by
  have hy : d.extend (d.includeSource x) = d.includeTarget w := (d.square x).trans (congrArg _ hx)
  constructor
  · apply d.target_injective
    rw [quotient_corrected, hx, fixed]
  · obtain ⟨z, hz, hzu⟩ := strict
    have heq := fiber_constant d.source d.target d.sourceOp d.source_linear d.extend d.extend_linear
      p kill (hy.trans hzu.symm)
    rw [include_corrected, heq]
    exact stable.scale _ (polynomial_mem _ _ _ stable p hz)

/-- If the quotient class has rational eigenvalue μ with p(μ) nonzero, the
normalization 1/p(μ) fixes the quotient class. The kernel may have Jordan blocks. -/
theorem eigen_lift (d : Diagram V W E F) (A : E → Prop) (stable : Stable d.source d.sourceOp A)
    (p : List Rat) (μ : Rat) (nonzero : value p μ ≠ 0)
    (kill : ∀ z, d.extend z = d.target.zero → polynomial d.source d.sourceOp p z = d.source.zero)
    (w : W) (eigen : d.targetOp (d.includeTarget w) = d.target.scale μ (d.includeTarget w))
    (x : V) (hx : d.quotient x = w) (strict : ∃ z, A z ∧ d.extend z = d.includeTarget w) :
    d.quotient (corrected d (1 / value p μ) p x) = w ∧
      A (d.includeSource (corrected d (1 / value p μ) p x)) := by
  apply filtered_lift d A stable p _ kill w _ x hx strict
  rw [eigenvalue d.target d.targetOp d.target_linear p μ eigen, d.target.scale_mul,
    Rat.div_mul_cancel nonzero, d.target.scale_one]

/-- Applying the same polynomial to an arbitrary unfiltered rational section gives a
filtered rational section on every strictly lifted level. Its value is independent
of the initial section when the source inclusion is injective. -/
theorem section_of_eigenvalue (d : Diagram V W E F) (A : E → Prop) (B : W → Prop)
    (stable : Stable d.source d.sourceOp A) (p : List Rat) (μ : Rat) (nonzero : value p μ ≠ 0)
    (kill : ∀ z, d.extend z = d.target.zero → polynomial d.source d.sourceOp p z = d.source.zero)
    (eigen : ∀ w, d.targetOp (d.includeTarget w) = d.target.scale μ (d.includeTarget w))
    (strict : ∀ w, B w → ∃ z, A z ∧ d.extend z = d.includeTarget w)
    (s : W → V) (right : ∀ w, d.quotient (s w) = w) :
    (∀ w, d.quotient (corrected d (1 / value p μ) p (s w)) = w) ∧
      ∀ w, B w → A (d.includeSource (corrected d (1 / value p μ) p (s w))) := by
  constructor
  · intro w
    apply d.target_injective
    rw [quotient_corrected, right, eigenvalue d.target d.targetOp d.target_linear p μ (eigen w),
      d.target.scale_mul, Rat.div_mul_cancel nonzero, d.target.scale_one]
  · intro w hw
    exact (eigen_lift d A stable p μ nonzero kill w (eigen w) (s w) (right w) (strict w hw)).2

end W863SpectralLifting
