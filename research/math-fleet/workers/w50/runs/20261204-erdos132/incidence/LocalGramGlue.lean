import Mathlib

namespace Erdos132.LocalGramGlue

variable {K V : Type*} [Field K]

def tripleLocal (G : V → V → K) : Prop :=
  ∀ t i j : V, ∃ y : V → K, ∀ u v : V,
    (u = t ∨ u = i ∨ u = j) → (v = t ∨ v = i ∨ v = j) →
      G u v = y u * y v

/-- Rank-one outer-square factorization is a three-index local property,
even for an infinite index set and without assuming symmetry beforehand. -/
theorem global_iff_triples (G : V → V → K) :
    (∃ y : V → K, ∀ i j, G i j = y i * y j) ↔ tripleLocal G := by
  classical
  constructor
  · rintro ⟨y, hy⟩ t i j
    exact ⟨y, fun u v _ _ => hy u v⟩
  · intro h
    by_cases hz : ∀ t, G t t = 0
    · refine ⟨fun _ => 0, ?_⟩
      intro i j
      obtain ⟨y, hy⟩ := h i i j
      have hi : y i * y i = 0 :=
        (hy i i (Or.inl rfl) (Or.inl rfl)).symm.trans (hz i)
      have h0 : y i = 0 := (mul_eq_zero.mp hi).elim id id
      simpa [h0] using hy i j (Or.inl rfl) (Or.inr (Or.inr rfl))
    · push_neg at hz
      obtain ⟨t, ht⟩ := hz
      obtain ⟨z, hz⟩ := h t t t
      have hrr : G t t = z t * z t := hz t t (Or.inl rfl) (Or.inl rfl)
      have hr : z t ≠ 0 := by
        intro h0
        apply ht
        simpa [h0] using hrr
      refine ⟨fun i => G i t / z t, ?_⟩
      intro i j
      obtain ⟨y, hy⟩ := h t i j
      have htt := hy t t (Or.inl rfl) (Or.inl rfl)
      have hij := hy i j (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      have hit := hy i t (Or.inr (Or.inl rfl)) (Or.inl rfl)
      have hjt := hy j t (Or.inr (Or.inr rfl)) (Or.inl rfl)
      have hm : G i j * (z t)^2 = G i t * G j t := by
        rw [pow_two, ← hrr, htt, hij, hit, hjt]
        ring
      calc
        G i j = (G i t * G j t) / (z t)^2 :=
          (eq_div_iff (pow_ne_zero 2 hr)).mpr hm
        _ = (G i t / z t) * (G j t / z t) := by
          field_simp [hr] <;> ring

/-- A global factor, when one exists, is unique up to a single common sign.
Signs may not be chosen independently at distinct nonzero coordinates. -/
theorem factors_unique_sign (y z : V → K)
    (h : ∀ i j, y i * y j = z i * z j) :
    (∀ i, z i = y i) ∨ (∀ i, z i = -y i) := by
  classical
  by_cases hz : ∀ i, y i = 0
  · left
    intro i
    have hi : z i * z i = 0 := by
      rw [← h i i, hz i, mul_zero]
    rw [hz i]
    exact (mul_eq_zero.mp hi).elim id id
  · push_neg at hz
    obtain ⟨t, ht⟩ := hz
    have hsign : (z t - y t) * (z t + y t) = 0 := by
      linear_combination -(h t t)
    rcases mul_eq_zero.mp hsign with hp | hn
    · left
      intro i
      have he := h i t
      rw [sub_eq_zero.mp hp] at he
      exact (mul_right_cancel₀ ht he).symm
    · right
      intro i
      have hs : z t = -y t := by linear_combination hn
      have he := h i t
      rw [hs] at he
      apply (mul_right_cancel₀ ht)
      linear_combination he

def pairLocal (G : V → V → K) : Prop :=
  ∀ i j : V, ∃ y : V → K, ∀ u v : V,
    (u = i ∨ u = j) → (v = i ∨ v = j) →
      G u v = y u * y v

def obstruction (i j : Fin 3) : K := if i = j then 1 else -1

/-- Each pair separately has a real (or prime-field) square factor. -/
theorem obstruction_pair_local : pairLocal (obstruction (K := K)) := by
  classical
  intro i j
  by_cases hij : i = j
  · subst j
    refine ⟨fun _ => 1, ?_⟩
    intro u v hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [obstruction]
  · refine ⟨fun u => if u = i then 1 else -1, ?_⟩
    intro u v hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [obstruction, hij, Ne.symm hij]

/-- Pair-local factorization cannot replace triple-local factorization in
odd characteristic: the three prescribed relative signs are inconsistent. -/
theorem obstruction_not_global (h2 : (2 : K) ≠ 0) :
    ¬ ∃ y : Fin 3 → K, ∀ i j, obstruction i j = y i * y j := by
  rintro ⟨y, hy⟩
  have h00 : (1 : K) = y 0 * y 0 := by simpa [obstruction] using hy 0 0
  have h01 : (-1 : K) = y 0 * y 1 := by simpa [obstruction] using hy 0 1
  have h02 : (-1 : K) = y 0 * y 2 := by simpa [obstruction] using hy 0 2
  have h12 : (-1 : K) = y 1 * y 2 := by simpa [obstruction] using hy 1 2
  have he : (1 : K) = -1 := calc
    1 = (-1 : K) * (-1) := by ring
    _ = (y 0 * y 1) * (y 0 * y 2) := congrArg₂ (· * ·) h01 h02
    _ = (y 0 * y 0) * (y 1 * y 2) := by ring
    _ = -1 := by rw [← h00, ← h12, one_mul]
  apply h2
  linear_combination he

end Erdos132.LocalGramGlue

#print axioms Erdos132.LocalGramGlue.global_iff_triples
#print axioms Erdos132.LocalGramGlue.factors_unique_sign
#print axioms Erdos132.LocalGramGlue.obstruction_pair_local
#print axioms Erdos132.LocalGramGlue.obstruction_not_global
