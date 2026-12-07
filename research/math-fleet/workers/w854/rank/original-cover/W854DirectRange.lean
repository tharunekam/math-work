import OMAReductions.R_OeisA247824_conjecture_2_R1
import W854DirectDyadic
import W854FifteenUniform

namespace W854.DirectDyadic

def originalBlockGoal (k : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (∀ m : ℕ, 1 ≤ m → m < 1748116320732 →
    ∃ b ∈ S, b.1 ≤ m ∧ m ≤ b.2) ∧
  ∀ b ∈ S, Nat.primeCounting (argument k b.2) < b.1 ∨
    b.2 ≤ Nat.primeCounting' (argument k b.1) ∨
    (b.1 = b.2 ∧ ¬ Nat.Prime (argument k b.1))

theorem original_of_16_through_46
    (remaining : ∀ k : ℕ, 16 ≤ k → k ≤ 46 → originalBlockGoal k) :
    OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  intro k base top
  by_cases middle : 16 ≤ k ∧ k ≤ 46
  · exact remaining k middle.1 middle.2
  refine ⟨(Finset.Icc 1 1748116320731).image (fun m : ℕ => (m,m)), ?_, ?_⟩
  · intro m lo hi
    exact ⟨(m,m),Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨lo,by omega⟩,rfl⟩,
      le_refl _,le_refl _⟩
  · intro b hb
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
    by_cases low : k ≤ 15
    · exact Or.inl (W854.OriginalCover.original_lower_fifteen low lo)
    · exact Or.inr (Or.inl (high_eighteen (by omega) top (by omega)))

end W854.DirectDyadic

#print axioms W854.DirectDyadic.original_of_16_through_46
