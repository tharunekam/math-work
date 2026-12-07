module

public import OddSmallWitness
public import RealWitness
public import PositiveFourteen

/-! Matching lower examples for the sharp integer and real five-element thresholds. -/
@[expose] public section
namespace JSP801.PositiveFourteen
open Finset

/-- The thirteen-point example credited to BAKKAOUI by Arévalo. -/
def bakkaouiValues : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,13,15]
def bakkaouiSet : Finset ℤ := {1,2,3,4,5,6,7,8,9,10,12,13,15}
def bakkaouiBasis : Fin 4 → ℤ := ![1,2,4,8]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem bakkaoui_exclusion : excludes bakkaouiValues 5 1 = true := by decide +kernel

set_option maxRecDepth 1000000 in
theorem bakkaoui_exact :
    bakkaouiSet.card = 13 ∧ (∀ a ∈ bakkaouiSet, 0 < a) ∧
    (∃ B ⊆ bakkaouiSet, B.card = 4 ∧ AddDissociated (B : Set ℤ)) ∧
    (∀ B ⊆ bakkaouiSet, AddDissociated (B : Set ℤ) → B.card ≤ 4) := by
  have basis : SignedIndependent bakkaouiBasis := by
    apply (signedIndependent_iff_trits _).mpr
    decide +kernel
  obtain ⟨hd,hc⟩ := basis.dissociated_image
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · exact ⟨univ.image bakkaouiBasis,by decide +kernel,by simpa only [Fintype.card_fin] using hc,hd⟩
  · intro B hB diss
    have domain : ∀ a ∈ bakkaouiSet, a.natAbs ∈ bakkaouiValues := by decide +kernel
    exact Nat.lt_succ_iff.mp (excludes_correct bakkaouiValues 5 bakkaoui_exclusion B
      (fun x hx ↦ domain x (hB hx)) diss)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem real_twenty_seven_upper :
    ∃ A : Finset ℝ, A.card = 27 ∧ ∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ 4 := by
  let xs := 0 :: bakkaouiValues
  have hc : excludes xs 5 1 = true := by decide +kernel
  have size : (signedSet xs).card = 27 := by decide +kernel
  refine ⟨(signedSet xs).image ((↑) : ℤ → ℝ),?_,?_⟩
  · exact (Finset.card_image_of_injective _ Int.cast_injective).trans size
  · exact real_card_bound_of_check xs (signedSet xs) 4 (fun _ hx ↦ mem_magnitudes hx) hc

#print axioms bakkaoui_exact
#print axioms real_twenty_seven_upper
end JSP801.PositiveFourteen
