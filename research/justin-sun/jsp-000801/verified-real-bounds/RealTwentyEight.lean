module
public import RealFourteen
public import SignPigeonhole

@[expose] public section
namespace JSP801
theorem twenty_eight_reals {A : Finset ℝ} (size : 28 ≤ A.card) :
    ∃ B ⊆ A, B.card = 5 ∧ AddDissociated (B : Set ℝ) := by
  apply real_threshold_of_positive 14 5 _ size
  intro S hS posS
  exact fourteen_positive_reals hS posS

#print axioms twenty_eight_reals
end JSP801
