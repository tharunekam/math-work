/- Append after NegativeCubes.lean. -/
namespace OMA.CoinCube489584

/-- Deletion order read from a face down to a protected singleton. Reversing
it gives a chain of labeled additions of nonincreasing rank. -/
inductive ProtectedPath (rank : Finset ℕ → ℕ) (i : ℕ) : Finset ℕ → List ℕ → Prop
  | single : ProtectedPath rank i {i} []
  | erase {J : Finset ℕ} {s : ℕ} {rest : List ℕ}
      (hs : s ∈ J.erase i) (hle : rank J ≤ rank (J.erase s))
      (tail : ProtectedPath rank i (J.erase s) rest) :
      ProtectedPath rank i J (s :: rest)

/-- Removal choices on all subfaces containing the protected label give a path
through all other labels. -/
theorem exists_protected_path_of_deletions (rank : Finset ℕ → ℕ) (i : ℕ) (E : Finset ℕ)
    (hi : i ∈ E) (hstep : ∀ J ⊆ E, i ∈ J → (J.erase i).Nonempty →
      ∃ s ∈ J.erase i, rank J ≤ rank (J.erase s)) :
    ∃ l : List ℕ, ProtectedPath rank i E l := by
  classical
  suffices h : ∀ n : ℕ, ∀ J : Finset ℕ, J.card = n → J ⊆ E → i ∈ J →
      ∃ l : List ℕ, ProtectedPath rank i J l by exact h E.card E rfl (fun _ hs => hs) hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hn hJ hmem
    by_cases hne : (J.erase i).Nonempty
    · obtain ⟨s, hs, hle⟩ := hstep J hJ hmem hne
      obtain ⟨hsi, hsJ⟩ := Finset.mem_erase.mp hs
      have hkeep : i ∈ J.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsi, hmem⟩
      have hc := Finset.card_erase_of_mem hsJ
      have hp := Finset.card_pos.mpr (show J.Nonempty from ⟨i,hmem⟩)
      obtain ⟨l, hl⟩ := ih (J.erase s).card (by omega) (J.erase s) rfl
        ((Finset.erase_subset _ _).trans hJ) hkeep
      exact ⟨s :: l, ProtectedPath.erase hs hle hl⟩
    · have heq : J = {i} := by
        apply Finset.ext
        intro s
        constructor
        · intro hs
          by_contra hsi
          have hneq : s ≠ i := fun he => hsi (by simp [he])
          exact hne ⟨s, Finset.mem_erase.mpr ⟨hneq, hs⟩⟩
        · intro hs
          have he : s = i := Finset.mem_singleton.mp hs
          simpa only [he] using hmem
      rw [heq]
      exact ⟨[], ProtectedPath.single⟩

/-- Each path records precisely the labels of the coordinate projection. -/
theorem labels_of_protected_path {rank : Finset ℕ → ℕ} {i : ℕ} {J : Finset ℕ}
    {l : List ℕ} (h : ProtectedPath rank i J l) : l.toFinset = J.erase i := by
  induction h with
  | single => simp
  | @erase J s rest hs _ _ ih =>
    rw [List.toFinset_cons, ih, Finset.erase_comm, Finset.insert_erase hs]

end OMA.CoinCube489584

#check OMA.CoinCube489584.exists_protected_path_of_deletions
#print axioms OMA.CoinCube489584.exists_protected_path_of_deletions
#check OMA.CoinCube489584.labels_of_protected_path
#print axioms OMA.CoinCube489584.labels_of_protected_path
