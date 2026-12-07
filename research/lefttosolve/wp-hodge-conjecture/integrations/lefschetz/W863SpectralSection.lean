prelude
import W863SpectralLifting

/-! Linearity of the canonical polynomial correction of a set-theoretic right inverse. -/

namespace W863SpectralSection

open W863SpectralLifting

universe u v w x

/-- Two additional standard vector-space laws concerning addition. They are needed
only on the rational source. -/
structure AddLaws {V : Type u} (v : Space V) : Prop where
  interchange : ∀ a b c d, v.add (v.add a b) (v.add c d) = v.add (v.add a c) (v.add b d)
  scale_sum : ∀ a x y, v.scale a (v.add x y) = v.add (v.scale a x) (v.scale a y)

private theorem scale_zero_vector {V : Type u} (v : Space V) (a : Rat) :
    v.scale a v.zero = v.zero := by
  calc
    v.scale a v.zero = v.scale a (v.sub v.zero v.zero) := congrArg (v.scale a) (v.sub_self _).symm
    _ = _ := (v.scale_sub _ _ _).trans (v.sub_self _)

private theorem zero_add_zero {V : Type u} (v : Space V) : v.add v.zero v.zero = v.zero := by
  simpa only [Rat.zero_add, v.scale_zero] using v.scale_add 0 0 v.zero

private theorem scale_comm {V : Type u} (v : Space V) (a b : Rat) (x : V) :
    v.scale a (v.scale b x) = v.scale b (v.scale a x) := by
  rw [v.scale_mul, v.scale_mul, Rat.mul_comm a b]

theorem polynomial_linear {V : Type u} (v : Space V) (laws : AddLaws v)
    (T : V → V) (hT : Linear v v T) (p : List Rat) : Linear v v (polynomial v T p) := by
  induction p with
  | nil =>
    exact ⟨rfl, fun _ _ => (zero_add_zero v).symm, fun _ _ => (v.sub_self _).symm,
      fun a _ => (scale_zero_vector v a).symm⟩
  | cons a p ih =>
    refine ⟨?_, ?_, polynomial_sub v T hT (a :: p), ?_⟩
    · simp only [polynomial, scale_zero_vector, ih.zero, hT.zero, zero_add_zero]
    · intro x y
      change v.add (v.scale a (v.add x y)) (T (polynomial v T p (v.add x y))) = _
      rw [laws.scale_sum, ih.add, hT.add]
      exact laws.interchange _ _ _ _
    · intro b x
      change v.add (v.scale a (v.scale b x)) (T (polynomial v T p (v.scale b x))) = _
      rw [ih.scale, hT.scale, scale_comm v a b x]
      exact (laws.scale_sum b _ _).symm

variable {V : Type u} {W : Type v} {E : Type w} {F : Type x}

/-- Linearity of the rational operator follows from its original intertwining
identity when the source inclusion is injective. -/
theorem rationalOp_linear (d : Diagram V W E F)
    (inj : ∀ {x y}, d.includeSource x = d.includeSource y → x = y) :
    Linear d.rationalSource d.rationalSource d.rationalOp := by
  constructor
  · apply inj
    simp only [d.include_commutes, d.include_linear.zero, d.source_linear.zero]
  · intro x y
    apply inj
    simp only [d.include_commutes, d.include_linear.add, d.source_linear.add]
  · intro x y
    apply inj
    simp only [d.include_commutes, d.include_linear.sub, d.source_linear.sub]
  · intro a x
    apply inj
    simp only [d.include_commutes, d.include_linear.scale, d.source_linear.scale]

/-- If the rational quotient inclusion is linear, linearity of the quotient
map itself follows from the original commuting square and target injection. -/
theorem quotient_linear (d : Diagram V W E F) (w : Space W)
    (hj : Linear w d.target d.includeTarget) : Linear d.rationalSource w d.quotient := by
  constructor
  · apply d.target_injective
    rw [← d.square, d.include_linear.zero, d.extend_linear.zero, hj.zero]
  · intro x y
    apply d.target_injective
    rw [← d.square, d.include_linear.add, d.extend_linear.add, hj.add, d.square, d.square]
  · intro x y
    apply d.target_injective
    rw [← d.square, d.include_linear.sub, d.extend_linear.sub, hj.sub, d.square, d.square]
  · intro a x
    apply d.target_injective
    rw [← d.square, d.include_linear.scale, d.extend_linear.scale, hj.scale, d.square]

theorem corrected_linear (d : Diagram V W E F) (laws : AddLaws d.rationalSource)
    (inj : ∀ {x y}, d.includeSource x = d.includeSource y → x = y)
    (c : Rat) (p : List Rat) : Linear d.rationalSource d.rationalSource (corrected d c p) := by
  have h := polynomial_linear d.rationalSource laws d.rationalOp (rationalOp_linear d inj) p
  constructor
  · rw [corrected, h.zero, scale_zero_vector]
  · intro x y
    simp only [corrected, h.add, laws.scale_sum]
  · intro x y
    simp only [corrected, h.sub, d.rationalSource.scale_sub]
  · intro a x
    simp only [corrected, h.scale]
    exact scale_comm _ _ _ _

/-- Any choice of rational preimages gives exactly the same rational linear
correction. The original right inverse s is completely arbitrary. -/
theorem section_linear (d : Diagram V W E F) (w : Space W) (laws : AddLaws d.rationalSource)
    (inj : ∀ {x y}, d.includeSource x = d.includeSource y → x = y)
    (hp : Linear d.rationalSource w d.quotient) (c : Rat) (p : List Rat)
    (kill : ∀ z, d.extend z = d.target.zero → polynomial d.source d.sourceOp p z = d.source.zero)
    (s : W → V) (right : ∀ y, d.quotient (s y) = y) :
    Linear w d.rationalSource (fun y => corrected d c p (s y)) := by
  have hc := corrected_linear d laws inj c p
  have same {x : V} {y : W} (hx : d.quotient x = y) :
      corrected d c p (s y) = corrected d c p x :=
    corrected_independent d inj c p kill ((right y).trans hx.symm)
  constructor
  · exact (same hp.zero).trans hc.zero
  · intro x y
    calc
      _ = corrected d c p (d.rationalSource.add (s x) (s y)) := same (by rw [hp.add, right, right])
      _ = _ := hc.add _ _
  · intro x y
    calc
      _ = corrected d c p (d.rationalSource.sub (s x) (s y)) := same (by rw [hp.sub, right, right])
      _ = _ := hc.sub _ _
  · intro a x
    calc
      _ = corrected d c p (d.rationalSource.scale a (s x)) := same (by rw [hp.scale, right])
      _ = _ := hc.scale _ _

/-- The normalized correction is simultaneously rational linear, a right inverse,
and filtered. A linear rational quotient inclusion suffices for quotient linearity. -/
theorem filtered_linear_section (d : Diagram V W E F) (w : Space W)
    (laws : AddLaws d.rationalSource)
    (inj : ∀ {x y}, d.includeSource x = d.includeSource y → x = y)
    (hj : Linear w d.target d.includeTarget) (A : E → Prop) (B : W → Prop)
    (stable : Stable d.source d.sourceOp A) (p : List Rat) (μ : Rat) (nonzero : value p μ ≠ 0)
    (kill : ∀ z, d.extend z = d.target.zero → polynomial d.source d.sourceOp p z = d.source.zero)
    (eigen : ∀ y, d.targetOp (d.includeTarget y) = d.target.scale μ (d.includeTarget y))
    (strict : ∀ y, B y → ∃ z, A z ∧ d.extend z = d.includeTarget y)
    (s : W → V) (right : ∀ y, d.quotient (s y) = y) :
    Linear w d.rationalSource (fun y => corrected d (1 / value p μ) p (s y)) ∧
    (∀ y, d.quotient (corrected d (1 / value p μ) p (s y)) = y) ∧
    ∀ y, B y → A (d.includeSource (corrected d (1 / value p μ) p (s y))) :=
  ⟨section_linear d w laws inj (quotient_linear d w hj) _ p kill s right,
    section_of_eigenvalue d A B stable p μ nonzero kill eigen strict s right⟩

end W863SpectralSection
