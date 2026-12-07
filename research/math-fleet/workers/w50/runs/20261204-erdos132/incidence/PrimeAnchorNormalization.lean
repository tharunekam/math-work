import Mathlib

namespace Erdos132.PrimeAnchorNormalization

noncomputable section

variable {K V : Type*} [Field K]

def sq (P : V → Fin 2 → K) (i j : V) : K :=
  (P i 0 - P j 0)^2 + (P i 1 - P j 1)^2

/-- Multiplication by the conjugate of the anchor displacement, after translation. -/
def numerator (P : V → Fin 2 → K) (a b : V) (i : V) (k : Fin 2) : K :=
  if k = 0 then
    (P b 0-P a 0)*(P i 0-P a 0)+(P b 1-P a 1)*(P i 1-P a 1)
  else
    (P b 0-P a 0)*(P i 1-P a 1)-(P b 1-P a 1)*(P i 0-P a 0)

def normalized (P : V → Fin 2 → K) (a b : V) : V → Fin 2 → K :=
  fun i k => numerator P a b i k / sq P a b

theorem numerator_sq (P : V → Fin 2 → K) (a b i j : V) :
    sq (numerator P a b) i j = sq P a b * sq P i j := by
  simp [sq,numerator] <;> ring

/-- Nonisotropic anchors permit exact normalization over the original field;
no square root, extension field, or assumption on characteristic is needed. -/
theorem normalized_sq (P : V → Fin 2 → K) (a b : V)
    (hd : sq P a b ≠ 0) (i j : V) :
    sq (normalized P a b) i j = sq P i j / sq P a b := by
  change (numerator P a b i 0 / sq P a b - numerator P a b j 0 / sq P a b)^2 +
    (numerator P a b i 1 / sq P a b - numerator P a b j 1 / sq P a b)^2 = _
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div]
  change sq (numerator P a b) i j / (sq P a b)^2 = _
  rw [numerator_sq]
  field_simp [hd]

theorem normalized_anchors (P : V → Fin 2 → K) (a b : V)
    (hd : sq P a b ≠ 0) :
    normalized P a b a 0 = 0 ∧ normalized P a b a 1 = 0 ∧
      normalized P a b b 0 = 1 ∧ normalized P a b b 1 = 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [normalized,numerator]
  · simp [normalized,numerator]
  · have hn : numerator P a b b 0 = sq P a b := by
      simp [numerator,sq] <;> ring
    simp [normalized,hn,hd]
  · have hn : numerator P a b b 1 = 0 := by
      simp [numerator] <;> ring
    simp [normalized,hn]

theorem normalized_profile (P : V → Fin 2 → K) (a b : V)
    (hd : sq P a b ≠ 0) (i j k l : V) :
    sq (normalized P a b) i j = sq (normalized P a b) k l ↔
      sq P i j = sq P k l := by
  rw [normalized_sq P a b hd, normalized_sq P a b hd]
  constructor
  · intro h
    have hh := congrArg (fun x : K => x * sq P a b) h
    simpa only [div_mul_cancel₀ _ hd] using hh
  · intro h
    rw [h]

theorem normalized_nonisotropic (P : V → Fin 2 → K) (a b : V)
    (hd : sq P a b ≠ 0) (h : ∀ i j, i ≠ j → sq P i j ≠ 0) :
    ∀ i j, i ≠ j → sq (normalized P a b) i j ≠ 0 := by
  intro i j hij
  rw [normalized_sq P a b hd]
  exact div_ne_zero (h i j hij) hd

/-- With anchors (0,0) and (1,0), the first coordinate is linear in
the two anchor distances. It is uniquely determined in odd characteristic. -/
theorem anchor_projection (P : V → Fin 2 → K) (a b i : V)
    (ha0 : P a 0 = 0) (ha1 : P a 1 = 0)
    (hb0 : P b 0 = 1) (hb1 : P b 1 = 0) :
    2 * P i 0 = 1 + sq P a i - sq P b i := by
  simp [sq,ha0,ha1,hb0,hb1] <;> ring

/-- The remaining coordinate products are also determined by the distances
and the first coordinates. This gives a rank-one completion constraint. -/
theorem anchor_gram (P : V → Fin 2 → K) (a i j : V)
    (ha0 : P a 0 = 0) (ha1 : P a 1 = 0) :
    2 * (P i 1 * P j 1) =
      sq P a i + sq P a j - sq P i j - 2 * (P i 0 * P j 0) := by
  simp [sq,ha0,ha1] <;> ring

end
end Erdos132.PrimeAnchorNormalization

#print axioms Erdos132.PrimeAnchorNormalization.numerator_sq
#print axioms Erdos132.PrimeAnchorNormalization.normalized_sq
#print axioms Erdos132.PrimeAnchorNormalization.normalized_anchors
#print axioms Erdos132.PrimeAnchorNormalization.normalized_profile
#print axioms Erdos132.PrimeAnchorNormalization.normalized_nonisotropic
#print axioms Erdos132.PrimeAnchorNormalization.anchor_projection
#print axioms Erdos132.PrimeAnchorNormalization.anchor_gram
