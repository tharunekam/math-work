import OMAStatements.S_mo_515077
import Reachable

open scoped MatrixGroups

namespace MO515077.Registered

open OMA.S_mo_515077

abbrev Reached (n : ℕ) := Reachable.State (HasWordOfLength n)

abbrev translation (n : ℕ) : SL(2, ZMod n) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.T

theorem translation_mem (n : ℕ) : translation n ∈ generators n := by
  simp [translation, generators]

theorem translation_inv_mem (n : ℕ) : (translation n)⁻¹ ∈ generators n := by
  simp [translation, generators]

theorem append_letter {n d : ℕ} {g a : SL(2, ZMod n)}
    (h : HasWordOfLength n g d) (ha : a ∈ generators n) :
    HasWordOfLength n (g * a) (d + 1) := by
  obtain ⟨w, hw, letters, product⟩ := h
  refine ⟨w ++ [a], by simp [hw], ?_, by simp [List.prod_append, product]⟩
  intro x mem
  rcases List.mem_append.mp mem with hx | hx
  · exact letters x hx
  · have he : x = a := List.mem_singleton.mp hx
    simpa [he] using ha

private def move {n : ℕ} (a : SL(2, ZMod n)) (ha : a ∈ generators n)
    (x : Reached n) : Reached n :=
  ⟨x.val * a, by
    obtain ⟨d, hw⟩ := x.property
    exact ⟨d + 1, append_letter hw ha⟩⟩

/-- Right translation stays within all reachable states for every modulus. -/
noncomputable def translate (n : ℕ) : Equiv.Perm (Reached n) where
  toFun := move (translation n) (translation_mem n)
  invFun := move (translation n)⁻¹ (translation_inv_mem n)
  left_inv x := by apply Subtype.ext; simp [move]
  right_inv x := by apply Subtype.ext; simp [move]

noncomputable abbrev wordHeight (n : ℕ) (x : Reached n) : ℕ :=
  Reachable.height (HasWordOfLength n) x

/-- The actual registered sphere is exactly the minimal-height fibre
within the reachable states, without a generation theorem. -/
theorem layerSize_eq_card (n d : ℕ) :
    layerSize n d = Nat.card {x : Reached n // wordHeight n x = d} :=
  Reachable.card_layer (HasWordOfLength n) d

/-- Any parity certificate for the registered word predicate supplies the
unit height jumps used by the finite cyclic counting theorems. -/
theorem step_of_parity (n : ℕ)
    (parity : ∀ (g : SL(2, ZMod n)) (a b : ℕ), HasWordOfLength n g a →
      HasWordOfLength n g b → a % 2 = b % 2) (x : Reached n) :
    (wordHeight n (translate n x) : ℤ) = (wordHeight n x : ℤ) - 1 ∨
    (wordHeight n (translate n x) : ℤ) = (wordHeight n x : ℤ) + 1 := by
  apply Reachable.adjacent_height (HasWordOfLength n) x (translate n x)
  · intro d h
    exact append_letter h (translation_mem n)
  · intro d h
    have hh := append_letter h (translation_inv_mem n)
    simpa [translate, move] using hh
  · exact parity _

#print axioms translate
#print axioms layerSize_eq_card
#print axioms step_of_parity


/-- Right translation changes the registered distance by at most one at
every level, including odd levels with horizontal edges. -/
theorem weak_translation_step (n : ℕ) (x : Reached n) :
    (wordHeight n x : ℤ) - 1 ≤ (wordHeight n (translate n x) : ℤ) ∧
    (wordHeight n (translate n x) : ℤ) ≤ (wordHeight n x : ℤ) + 1 := by
  have forward : HasWordOfLength n (translate n x).val (wordHeight n x + 1) :=
    append_letter (Reachable.height_spec (HasWordOfLength n) x) (translation_mem n)
  have back : HasWordOfLength n x.val (wordHeight n (translate n x) + 1) := by
    have raw := append_letter (Reachable.height_spec (HasWordOfLength n) (translate n x))
      (translation_inv_mem n)
    simpa [translate, move] using raw
  have upper : wordHeight n (translate n x) ≤ wordHeight n x + 1 :=
    Reachable.height_le _ _ forward
  have lower : wordHeight n x ≤ wordHeight n (translate n x) + 1 :=
    Reachable.height_le _ _ back
  omega

#print axioms weak_translation_step

end MO515077.Registered
