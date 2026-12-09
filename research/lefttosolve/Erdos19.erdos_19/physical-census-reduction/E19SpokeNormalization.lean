import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace E19SpokeNormalization

abbrev Point := Fin 13
abbrev Family := Finset (Finset Point)

def spoke (i : Fin 12) : Finset Point := {i.castSucc, 12}

theorem different (i : Fin 12) : i.castSucc ≠ (12 : Point) := by
  intro equal
  have values := congrArg Fin.val equal
  change i.val = 12 at values
  exact (Nat.ne_of_lt i.isLt) values

theorem present (L : Family)
    (covers : ∀ x : Point, x ≠ 12 → ∃ A ∈ L, x ∈ A ∧ (12 : Point) ∈ A)
    (small : ∀ A ∈ L, (12 : Point) ∈ A → A.card ≤ 2) (i : Fin 12) : spoke i ∈ L := by
  classical
  obtain ⟨A,ha,hi,hh⟩ := covers i.castSucc (different i)
  have subset : spoke i ⊆ A := by
    intro x hx
    simp only [spoke, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hh
  have size : (spoke i).card = 2 := by simp [spoke, different i]
  have equal : spoke i = A := Finset.eq_of_subset_of_card_le subset (by rw [size]; exact small A ha hh)
  rw [equal]
  exact ha

theorem spoke_injective : Function.Injective spoke := by
  intro i j equal
  have member : i.castSucc ∈ spoke j := by
    rw [← equal]
    simp [spoke]
  rcases (Finset.mem_insert.mp member) with same | last
  · exact Fin.ext (congrArg Fin.val same)
  · exact False.elim (different i (Finset.mem_singleton.mp last))

/-- Each admissible coloring with twelve colors has one and only one relabeling
that gives every line through point 12 its other endpoint as its color. -/
theorem unique_relabel (L : Family) (available : ∀ i, spoke i ∈ L) (color : L → Fin 12)
    (proper : ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B) :
    ∃! e : Equiv.Perm (Fin 12), ∀ i : Fin 12, e (color ⟨spoke i,available i⟩) = i := by
  classical
  let f (i : Fin 12) := color ⟨spoke i,available i⟩
  have injective : Function.Injective f := by
    intro i j equal
    by_contra diff
    have ne : (⟨spoke i,available i⟩ : L) ≠ ⟨spoke j,available j⟩ :=
      fun h => diff (spoke_injective (congrArg Subtype.val h))
    have common : (spoke i ∩ spoke j).Nonempty :=
      ⟨12,Finset.mem_inter.mpr ⟨by simp [spoke],by simp [spoke]⟩⟩
    exact proper _ _ ne common equal
  let e : Equiv.Perm (Fin 12) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp injective)
  refine ⟨e.symm, fun i => e.symm_apply_apply i, ?_⟩
  intro other h
  apply Equiv.ext
  intro y
  obtain ⟨i,rfl⟩ := e.surjective y
  exact (h i).trans (e.symm_apply_apply i).symm

/-- In normal form the label of a non-spoke block is a point absent from it. -/
theorem label_absent (L : Family) (available : ∀ i, spoke i ∈ L) (color : L → Fin 12)
    (proper : ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B)
    (normalized : ∀ i : Fin 12, color ⟨spoke i,available i⟩ = i) (A : L)
    (other : A.val ≠ spoke (color A)) : (color A).castSucc ∉ A.val := by
  intro member
  let B : L := ⟨spoke (color A),available (color A)⟩
  have ne : A ≠ B := fun h => other (congrArg Subtype.val h)
  have common : (A.val ∩ B.val).Nonempty :=
    ⟨(color A).castSucc,Finset.mem_inter.mpr ⟨member,by simp [B,spoke]⟩⟩
  exact proper A B ne common (normalized (color A)).symm

end E19SpokeNormalization
#print axioms E19SpokeNormalization.different
#print axioms E19SpokeNormalization.present
#print axioms E19SpokeNormalization.spoke_injective
#print axioms E19SpokeNormalization.unique_relabel
#print axioms E19SpokeNormalization.label_absent
