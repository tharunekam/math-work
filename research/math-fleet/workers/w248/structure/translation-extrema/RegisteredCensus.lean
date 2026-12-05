import RegisteredBridge
import Cyclic

namespace MO515077.Registered

open OMA.S_mo_515077
open TranslationCycles

noncomputable def roster (α : Type*) [Finite α] : List α := by
  classical
  letI := Fintype.ofFinite α
  exact (Finset.univ : Finset α).toList

theorem roster_perm {α : Type*} [Finite α] (e : Equiv.Perm α) :
    ((roster α).map e).Perm (roster α) := by
  classical
  letI := Fintype.ofFinite α
  let xs := (Finset.univ : Finset α).toList
  have nd : xs.Nodup := Finset.nodup_toList _
  change (xs.map e).Perm xs
  apply (List.perm_ext_iff_of_nodup (nd.map e.injective) nd).mpr
  intro x
  constructor
  · intro _
    simp [xs]
  · intro _
    apply List.mem_map.mpr
    exact ⟨e.symm x, by simp [xs], e.apply_symm_apply _⟩

theorem roster_count {α : Type*} [Finite α] (h : α → ℕ) (d : ℕ) :
    ((roster α).map (fun x => atHeight (d : ℤ) (h x : ℤ))).sum =
      (Nat.card {x : α // h x = d} : ℤ) := by
  classical
  letI := Fintype.ofFinite α
  change (((Finset.univ : Finset α).toList).map _).sum = _
  rw [Finset.sum_map_toList, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [atHeight]

noncomputable def translationNet (n : ℕ) [NeZero n] (d : ℤ) : ℤ :=
  ((roster (Reached n)).map (fun x =>
    net d (wordHeight n ((translate n).symm x) : ℤ) (wordHeight n x : ℤ)
      (wordHeight n (translate n x) : ℤ))).sum

/-- The signed difference uses the exact two registered layer cardinalities
and an explicit sum over the reachable group elements. -/
theorem registered_layer_difference (n : ℕ) [NeZero n]
    (parity : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod n)) (a b : ℕ),
      HasWordOfLength n g a → HasWordOfLength n g b → a % 2 = b % 2) (d : ℕ) :
    (layerSize n (d + 1) : ℤ) - (layerSize n d : ℤ) =
      translationNet n d + translationNet n ((d : ℤ) + 1) := by
  have lo := roster_count (wordHeight n) d
  have hi := roster_count (wordHeight n) (d + 1)
  rw [← layerSize_eq_card n d] at lo
  rw [← layerSize_eq_card n (d + 1)] at hi
  simp only [Nat.cast_add, Nat.cast_one] at hi
  have t := consecutive_layers (roster (Reached n)) (fun x => (wordHeight n x : ℤ))
    (translate n) (translate n).symm (roster_perm _) (roster_perm _)
    (Equiv.apply_symm_apply _) (step_of_parity n parity) (d : ℤ)
  rw [hi, lo] at t
  exact t

#print axioms roster_perm
#print axioms roster_count
#print axioms registered_layer_difference

end MO515077.Registered
