import CompleteOriginalCyclicGridWithTail
import ShortSignedOriginalCellMass

namespace E138Regularity.Straightening
open Finset

/-- Complete a physical grid by its last partial slot before counting
discarded short intervals. This estimate is valid simultaneously for
stopped branches and for refined terminal branches. -/
theorem complete_slot_short_mass {p K : ℕ} (fit : K≤p) {B : ℕ} {T ε : ℝ}
    (tp : 0≤T) (ep : 0≤ε) (per : (B:ℝ)*T≤ε*(K:ℝ))
    {I : Type*} (active : Fin (p/K+1) → Finset I) (length : Fin (p/K+1) → I → ℕ)
    (count : ∀ a, (active a).card≤B) :
    (∑ a : Fin (p/K+1), ∑ i ∈ active a,
      if (length a i:ℝ)<T then (length a i:ℝ) else 0)≤2*ε*(p:ℝ) := by
  classical
  have sub (a : Fin (p/K+1)) :
      (∑ i ∈ active a, if (length a i:ℝ)<T then (length a i:ℝ) else 0)≤ε*(K:ℝ) := calc
    _ ≤ ∑ _i ∈ active a, T := sum_le_sum (fun i _ => by
      by_cases h : (length a i:ℝ)<T
      · simpa only [if_pos h] using h.le
      · simpa only [if_neg h] using tp)
    _ = ((active a).card:ℝ)*T := by simp
    _ ≤ (B:ℝ)*T := mul_le_mul_of_nonneg_right (by exact_mod_cast count a) tp
    _ ≤ _ := per
  have size : ((p/K+1:ℕ):ℝ)*(K:ℝ)≤2*(p:ℝ) := by
    exact_mod_cast E138Regularity.Higher.complete_grid_slots_budget fit
  calc
    _ ≤ ∑ _a : Fin (p/K+1), ε*(K:ℝ) := sum_le_sum (fun a _ => sub a)
    _ = ((p/K+1:ℕ):ℝ)*(ε*(K:ℝ)) := by simp
    _ = ε*(((p/K+1:ℕ):ℝ)*(K:ℝ)) := by ring
    _ ≤ ε*(2*(p:ℝ)) := mul_le_mul_of_nonneg_left size ep
    _ = _ := by ring

/-- Summing over the original host, its active cubic parents and all active
terminal parents uses the actual prime-volume bounds p, 4p and 16p. All
three levels include their final incomplete slot. -/
theorem complete_tree_short_mass {A B : Type*} [Fintype A] [Fintype B] (p : ℕ)
    (first : A → ℕ) (second : B → ℕ) {ε : ℝ} (ep : 0≤ε)
    (rootLoss : ℝ) (cubicLoss : A → ℝ) (leafLoss : B → ℝ)
    (root : rootLoss≤2*ε*(p:ℝ)) (cubic : ∀ a, cubicLoss a≤2*ε*(first a:ℝ))
    (leaf : ∀ b, leafLoss b≤2*ε*(second b:ℝ))
    (cap : (∑ a, first a)≤4*p) (cap' : (∑ b, second b)≤16*p) :
    rootLoss+(∑ a, cubicLoss a)+(∑ b, leafLoss b)≤42*ε*(p:ℝ) := by
  classical
  have firstCap : (∑ a, (first a:ℝ))≤4*(p:ℝ) := by exact_mod_cast cap
  have secondCap : (∑ b, (second b:ℝ))≤16*(p:ℝ) := by exact_mod_cast cap'
  have weight : 0≤2*ε := by positivity
  have c : (∑ a, cubicLoss a)≤2*ε*(4*(p:ℝ)) := calc
    _ ≤ ∑ a, 2*ε*(first a:ℝ) := sum_le_sum (fun a _ => cubic a)
    _ = (2*ε)*∑ a, (first a:ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left firstCap weight
  have l : (∑ b, leafLoss b)≤2*ε*(16*(p:ℝ)) := calc
    _ ≤ ∑ b, 2*ε*(second b:ℝ) := sum_le_sum (fun b _ => leaf b)
    _ = (2*ε)*∑ b, (second b:ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left secondCap weight
  nlinarith only [root,c,l]

end E138Regularity.Straightening
