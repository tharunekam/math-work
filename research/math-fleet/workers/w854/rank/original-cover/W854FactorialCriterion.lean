import OMAReductions.R_OeisA247824_conjecture_2_R1
import W854FactorialAnchors

/-! Bind the high-slope proof to @steveDOTdigital's registered interval criterion. -/
namespace W854.FactorialCriterion

def originalBlockGoal (k : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), (∀ m : ℕ, 1 ≤ m → m < 1748116320732 →
    ∃ b ∈ S, b.1 ≤ m ∧ m ≤ b.2) ∧
  ∀ b ∈ S, Nat.primeCounting (k*(b.2+1322164)-20868473) < b.1 ∨
    b.2 ≤ Nat.primeCounting' (k*(b.1+1322164)-20868473) ∨
    (b.1 = b.2 ∧ ¬ Nat.Prime (k*(b.1+1322164)-20868473))

theorem original_of_low_and_middle
    (low : ∀ k m : ℕ, k ≤ 15 → 1 ≤ m → Nat.primeCounting (k*(m+1322164)-20868473) < m)
    (middle : ∀ k : ℕ, 16 ≤ k → k ≤ 33 → originalBlockGoal k) :
    OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  intro k _ _
  by_cases inner : 16≤k ∧ k≤33
  · exact middle k inner.1 inner.2
  refine ⟨(Finset.Icc 1 1748116320731).image (fun m : ℕ => (m,m)), ?_, ?_⟩
  · intro m lo hi
    exact ⟨(m,m),Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨lo,by omega⟩,rfl⟩,le_refl _,le_refl _⟩
  · intro b hb
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
    by_cases lower : k≤15
    · exact Or.inl (low k m lower lo)
    · exact Or.inr (Or.inl (W854.FactorialAnchors.high_all (by omega) (by omega)))

end W854.FactorialCriterion

#print axioms W854.FactorialCriterion.original_of_low_and_middle
