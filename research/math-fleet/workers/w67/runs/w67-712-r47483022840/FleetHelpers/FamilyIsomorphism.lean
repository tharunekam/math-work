prelude
import FleetHelpers.MarkedRelabelling
import Init.Data.List.Perm
import Init.Data.List.Nat.Range
import Init.Data.List.Erase

namespace FleetHelpers.FamilyIsomorphism

open FleetHelpers.MarkedRelabelling

private theorem everyElement {α : Type} {p : α → Bool} {items : List α} {x : α}
    (ok : allOf p items = true) (atKey : x ∈ items) : p x = true := by
  induction items with
  | nil => cases atKey
  | cons a xs ih =>
    have valid : p a = true ∧ allOf p xs = true := by simpa [allOf] using ok
    rcases List.mem_cons.mp atKey with same | rest
    · simpa [same] using valid.1
    · exact ih valid.2 rest

theorem permOfNodupCover {a b : List Nat} (nodup : a.Nodup)
    (included : ∀ x ∈ a, x ∈ b) (count : a.length = b.length) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact List.Perm.nil
    | cons y ys => simp at count
  | cons x xs ih =>
    have nd := List.nodup_cons.mp nodup
    have found : x ∈ b := included x (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨found, ih nd.2 ?_ ?_⟩
    · intro y hy
      have neq : y ≠ x := by
        intro h
        exact nd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne neq).mpr (included y (List.mem_cons_of_mem x hy))
    · rw [List.length_erase_of_mem found]
      simp only [List.length_cons] at count
      omega

def Isomorphism (n : Nat) (a b rho : List Nat) : Prop :=
  rho.Perm (List.range n) ∧
  (∀ s ∈ a, moved rho s ∈ b) ∧ (∀ t ∈ b, ∃ s ∈ a, moved rho s = t)

theorem checkedIsomorphism {n : Nat} {a b rho : List Nat}
    (certificate : matchesFamily n a b rho = true) : Isomorphism n a b rho := by
  have data : rho.length = n ∧
      allOf (fun i => rho.contains i) (List.range n) = true ∧
      a.length = b.length ∧ allOf (fun t => b.contains (moved rho t)) a = true ∧
      allOf (fun t => (a.map (moved rho)).contains t) b = true := by
    simpa [matchesFamily, and_assoc] using certificate
  obtain ⟨len,allImages,_,forward,backward⟩ := data
  refine ⟨?_,?_,?_⟩
  · apply List.Perm.symm
    apply permOfNodupCover (@List.nodup_range n)
    · intro i hi
      have yes := everyElement allImages hi
      simpa using yes
    · simpa using len.symm
  · intro s hs
    simpa using everyElement forward hs
  · intro t ht
    have listed : t ∈ a.map (moved rho) := by simpa using everyElement backward ht
    exact List.mem_map.mp listed

#print axioms checkedIsomorphism
end FleetHelpers.FamilyIsomorphism
