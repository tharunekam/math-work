import Mathlib

namespace Erdos165.SignedCycleSpace

variable {I M : Type*} [AddCommGroup M] [Module (ZMod 2) M]

theorem bit_eq_one_of_ne_zero (b : ZMod 2) (hb : b ≠ 0) : b = 1 := by
  have h : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
  exact h b hb

/-- Avoiding every annihilator is equivalent to selecting one vector per
space and a functional taking value one on every selected vector. -/
theorem avoid_iff_selector (C : I → Submodule (ZMod 2) M) :
    (∃ f : M →ₗ[ZMod 2] ZMod 2, ∀ i, ∃ v ∈ C i, f v ≠ 0) ↔
    (∃ v : I → M, (∀ i, v i ∈ C i) ∧
      ∃ f : M →ₗ[ZMod 2] ZMod 2, ∀ i, f (v i) = 1) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    choose v hv hval using hf
    exact ⟨v,hv,f,fun i => bit_eq_one_of_ne_zero _ (hval i)⟩
  · rintro ⟨v,hv,f,hf⟩
    exact ⟨f,fun i => ⟨v i,hv i,by rw [hf i]; decide⟩⟩

/-- Evaluation of a zero-sum family by an all-one functional forces
even cardinality, expressed without choosing a parity convention. -/
theorem zero_sum_card_cast (J : Finset I) (v : I → M)
    (f : M →ₗ[ZMod 2] ZMod 2) (hf : ∀ i ∈ J, f (v i) = 1)
    (hz : ∑ i ∈ J, v i = 0) : (J.card : ZMod 2) = 0 := by
  calc
    (J.card : ZMod 2) = ∑ i ∈ J, (1 : ZMod 2) := by simp
    _ = ∑ i ∈ J, f (v i) := Finset.sum_congr rfl (fun i hi => (hf i hi).symm)
    _ = f (∑ i ∈ J, v i) := (map_sum f v J).symm
    _ = 0 := by rw [hz,map_zero]

/-- An odd binary dependence in every selector precludes a safe functional. -/
theorem odd_dependence_obstruction (C : I → Submodule (ZMod 2) M)
    (h : ∀ v : I → M, (∀ i, v i ∈ C i) →
      ∃ J : Finset I, (J.card : ZMod 2) ≠ 0 ∧ ∑ i ∈ J, v i = 0) :
    ¬ (∃ f : M →ₗ[ZMod 2] ZMod 2, ∀ i, ∃ v ∈ C i, f v ≠ 0) := by
  intro hs
  obtain ⟨v,hv,f,hf⟩ := (avoid_iff_selector C).mp hs
  obtain ⟨J,hodd,hz⟩ := h v hv
  exact hodd (zero_sum_card_cast J v f (fun i _ => hf i) hz)

/-- A cover can discard an annihilator whose defining space contains
another defining space. -/
theorem annihilator_antitone {C D : Submodule (ZMod 2) M} (h : C ≤ D)
    (f : M →ₗ[ZMod 2] ZMod 2) (hf : ∀ v ∈ D, f v = 0) :
    ∀ v ∈ C, f v = 0 := fun v hv => hf v (h hv)

/-- Private coordinates give an explicit simultaneous parity certificate. -/
theorem private_coordinate_certificate {E : Type*} [Fintype I] [DecidableEq I]
    (v : I → E → ZMod 2) (p : I → E)
    (hdiag : ∀ i, v i (p i) = 1)
    (hoff : ∀ i j, i ≠ j → v i (p j) = 0) :
    ∀ i, (∑ j : I, v i (p j)) = 1 := by
  intro i
  rw [Finset.sum_eq_single i]
  · exact hdiag i
  · intro j hj hji
    exact hoff i j (Ne.symm hji)
  · simp

/-- The four distinct normals e1,e2,e3,e1+e2+e3 have an even
dependence and nevertheless a simultaneous all-one dot product. -/
def evenNormals (i : Fin 4) (j : Fin 3) : ZMod 2 :=
  if i.val = 3 ∨ i.val = j.val then 1 else 0

theorem even_relation_safe :
    (∀ j : Fin 3, (∑ i : Fin 4, evenNormals i j) = 0) ∧
    (∀ i : Fin 4, (∑ j : Fin 3, evenNormals i j) = 1) := by decide

/-- Removing the common kernel can make the counting obstruction strict. -/
theorem quotient_count_strict :
    5 * (2^(4-2)-1) ≥ (2^4-1 : ℕ) ∧
    5 * (2^(3-2)-1) < (2^3-1 : ℕ) := by decide

end Erdos165.SignedCycleSpace

#print axioms Erdos165.SignedCycleSpace.bit_eq_one_of_ne_zero
#print axioms Erdos165.SignedCycleSpace.avoid_iff_selector
#print axioms Erdos165.SignedCycleSpace.zero_sum_card_cast
#print axioms Erdos165.SignedCycleSpace.odd_dependence_obstruction
#print axioms Erdos165.SignedCycleSpace.annihilator_antitone
#print axioms Erdos165.SignedCycleSpace.private_coordinate_certificate
#print axioms Erdos165.SignedCycleSpace.even_relation_safe
#print axioms Erdos165.SignedCycleSpace.quotient_count_strict
