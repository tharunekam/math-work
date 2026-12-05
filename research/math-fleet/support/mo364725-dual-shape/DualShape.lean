import OMAReductions.R_mo_364725_R2

/-! Finite Alexander-dual geometry on the original ordered vertex set. The
augmented intermediate families include the empty face when it belongs to the
complex. The registered outer geometry uses only nonempty faces. -/
namespace W112.DualShape

open OMA.S_mo_364725

abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

variable {m n d : ℕ}

def augmented (X : Family m) : Family m := insert ∅ X
def registered (K : Family m) : Family m := K.erase ∅
def dual (K : Family m) : Family m := Finset.univ.filter fun s => sᶜ ∉ K
def Down (K : Family m) : Prop := ∀ ⦃s t : Face m⦄, s ∈ K → t ⊆ s → t ∈ K

theorem mem_dual {K : Family m} {s : Face m} : s ∈ dual K ↔ sᶜ ∉ K := by
  simp [dual]

theorem dual_involutive (K : Family m) : dual (dual K) = K := by
  ext s
  simp only [mem_dual, compl_compl, not_not]

theorem dual_antitone {A B : Family m} (h : A ⊆ B) : dual B ⊆ dual A := by
  intro s hs
  exact mem_dual.mpr (fun ha => (mem_dual.mp hs) (h ha))

theorem dual_down {K : Family m} (h : Down K) : Down (dual K) := by
  intro s t hs sub
  apply mem_dual.mpr
  intro ht
  apply (mem_dual.mp hs)
  apply h ht
  intro v hv
  exact Finset.mem_compl.mpr (fun hvt => (Finset.mem_compl.mp hv) (sub hvt))

theorem augmented_down {X : Family m} (c : IsComplex X) : Down (augmented X) := by
  intro s t hs sub
  by_cases empty : t = ∅
  · exact empty.symm ▸ Finset.mem_insert_self _ _
  have ne := Finset.nonempty_iff_ne_empty.mpr empty
  rcases Finset.mem_insert.mp hs with eq | old
  · obtain ⟨v,hv⟩ := ne
    exact False.elim (Finset.notMem_empty v (eq ▸ sub hv))
  · exact Finset.mem_insert_of_mem (c.2 s old t ne sub)

theorem registered_complex {K : Family m} (h : Down K) : IsComplex (registered K) := by
  constructor
  · intro s hs
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
  · intro s hs t ne sub
    exact Finset.mem_erase.mpr ⟨ne.ne_empty, h (Finset.mem_erase.mp hs).2 sub⟩

theorem registered_augmented {X : Family m} (c : IsComplex X) : registered (augmented X) = X := by
  have hn : (∅ : Face m) ∉ X := fun h => (c.1 _ h).ne_empty rfl
  exact Finset.erase_insert hn

theorem complement_card (s : Face m) : s.card + sᶜ.card = m := by
  have h : sᶜ.card = m - s.card := by simp
  have le : s.card ≤ m := by simpa using Finset.card_le_card (Finset.subset_univ s)
  omega

end W112.DualShape
