import Mathlib

namespace Fleet687.ClassicalPairs
open Filter Set Topology

/-- Removing the linear Fourier mode changes only the first two jets. -/
noncomputable def tiltJet (F : ℕ → ℝ → ℝ) (v : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x ↦ F 0 x-v*x
  | 1 => fun x ↦ F 1 x-v
  | k+2 => F (k+2)

theorem tiltJet_derivative (F : ℕ → ℝ → ℝ) (v : ℝ) {x : ℝ}
    (chain : ∀ n, HasDerivAt (F n) (F (n+1) x) x) (k : ℕ) :
    HasDerivAt (tiltJet F v k) (tiltJet F v (k+1) x) x := by
  cases k with
  | zero => simpa [tiltJet] using (chain 0).sub ((hasDerivAt_id x).const_mul v)
  | succ k =>
    cases k with
    | zero => simpa [tiltJet] using (chain 1).sub_const v
    | succ k => exact chain (k+2)

theorem jet_iterated (F : ℕ → ℝ → ℝ)
    (chain : ∀ k (x:ℝ), 0 < x → HasDerivAt (F k) (F (k+1) x) x) (k : ℕ) {x : ℝ} (xp : 0 < x) :
    iteratedDeriv k (F 0) x = F k x := by
  induction k generalizing x with
  | zero => rfl
  | succ n ih =>
    have same : iteratedDeriv n (F 0) =ᶠ[nhds x] F n := by
      filter_upwards [Ioi_mem_nhds xp] with y hy using ih hy
    rw [iteratedDeriv_succ]
    exact ((chain n x xp).congr_of_eventuallyEq same).deriv

#print axioms jet_iterated
end Fleet687.ClassicalPairs
