import FormalConjecturesForMathlib.Combinatorics.Basic

namespace Erdos39

/-- A nonzero difference in a Sidon set has a unique ordered representation. -/
theorem positiveDifference_unique {A : Set ℕ} (hA : IsSidon A)
    {a b u v : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hab : a < b) (huv : u < v) (hd : b - a = v - u) :
    b = v ∧ a = u := by
  have hsum : b + u = v + a := by omega
  rcases hA b hb v hv u hu a ha hsum with ⟨hbv, hua⟩ | ⟨hba, _⟩
  · exact ⟨hbv, hua.symm⟩
  · omega

/-- Delete at most one point per forbidden positive difference. The bound also
holds if the forbidden set contains zero. -/
theorem avoid_finite_differences (B D : Finset ℕ) (hB : IsSidon (B : Set ℕ)) :
    ∃ C : Finset ℕ, C ⊆ B ∧ IsSidon (C : Set ℕ) ∧
      B.card ≤ C.card + D.card ∧
      ∀ a ∈ C, ∀ b ∈ C, a < b → b - a ∉ D := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨B, fun _ hx => hx, hB, ?_, ?_⟩
    · simp
    · intro a ha b hb hab
      simp
  | @insert d D hd ih =>
    obtain ⟨C, hCB, hC, hsize, havoid⟩ := ih
    by_cases hit : ∃ a ∈ C, ∃ b ∈ C, a < b ∧ b - a = d
    · obtain ⟨a, ha, b, hb, hab, hdiff⟩ := hit
      have hsub : C.erase b ⊆ C := Finset.erase_subset _ _
      refine ⟨C.erase b, fun _ hx => hCB (hsub hx), ?_, ?_, ?_⟩
      · apply Set.IsSidon.subset hC
        intro x hx
        exact hsub hx
      · rw [Finset.card_insert_of_notMem hd]
        have he := Finset.card_erase_add_one hb
        omega
      · intro x hx y hy hxy hbad
        rcases Finset.mem_insert.mp hbad with hnew | hold
        · have hyb : y = b :=
            (positiveDifference_unique hC (hsub hx) (hsub hy) ha hb hxy hab
              (hnew.trans hdiff.symm)).1
          exact (Finset.mem_erase.mp hy).1 hyb
        · exact havoid x (hsub hx) y (hsub hy) hxy hold
    · refine ⟨C, hCB, hC, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hd]
        omega
      · intro a ha b hb hab hbad
        rcases Finset.mem_insert.mp hbad with hnew | hold
        · exact hit ⟨a, ha, b, hb, hab, hnew⟩
        · exact havoid a ha b hb hab hold

end Erdos39
