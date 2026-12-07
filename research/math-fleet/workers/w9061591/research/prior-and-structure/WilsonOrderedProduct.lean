import WilsonBareHolonomy
import WilsonFrobeniusIsometry

noncomputable section
namespace W9061591.WilsonOrdered
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy
open scoped BigOperators Matrix Matrix.Norms.Frobenius

abbrev Mat (g : GaugeGroup) := Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ

def length {g : GaugeGroup} (a : g.image) : ℝ := ‖(a.val.val : Mat g) - 1‖

theorem length_sq {g : GaugeGroup} (a : g.image) :
    length a ^ 2 = (2*((g.n+1:ℕ):ℝ))*action a := WilsonGeometry.frobenius_action a

theorem length_mul {g : GaugeGroup} (a b : g.image) :
    length (a*b) ≤ length a + length b := by
  let A : Mat g := a.val.val
  let B : Mat g := b.val.val
  change ‖A*B-1‖ ≤ ‖A-1‖ + ‖B-1‖
  have split : A*B-1 = (A-1)*B+(B-1) := by rw [sub_mul,one_mul]; abel
  rw [split]
  exact (norm_add_le _ _).trans_eq (by rw [show ‖(A-1)*B‖ = ‖A-1‖ from WilsonGeometry.frobenius_right_invariant b _])

def word {G : Type*} [Monoid G] : (m : ℕ) → (Fin m → G) → G
  | 0, _ => 1
  | m+1, v => v 0 * word m (fun i => v i.succ)

theorem length_word {g : GaugeGroup} (m : ℕ) (v : Fin m → g.image) :
    length (word m v) ≤ ∑ i, length (v i) := by
  induction m with
  | zero => simp [word,length]
  | succ m ih =>
    rw [word,Fin.sum_univ_succ]
    exact (length_mul _ _).trans (add_le_add le_rfl (ih (fun i => v i.succ)))

theorem action_word {g : GaugeGroup} (m : ℕ) (v : Fin m → g.image) :
    action (word m v) ≤ (m : ℝ)*∑ i, action (v i) := by
  let D := (2*((g.n+1:ℕ):ℝ))
  have hD : 0 < D := by dsimp [D]; positivity
  have base : 0 ≤ length (word m v) := norm_nonneg _
  have r := length_word m v
  have cs : (∑ i, length (v i))^2 ≤ (m:ℝ)*∑ i, length (v i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1:ℝ)) (fun i => length (v i))
  have q := (pow_le_pow_left₀ base r 2).trans cs
  simp_rw [length_sq] at q
  change D*action (word m v) ≤ (m:ℝ)*(∑ i, D * action (v i)) at q
  rw [← Finset.mul_sum,mul_left_comm (m:ℝ) D] at q
  exact (mul_le_mul_iff_right₀ hD).mp q

theorem action_inverse {g : GaugeGroup} (a : g.image) : action a⁻¹ = action a := by
  change 1-(a.val.valᴴ).trace.re/((g.n+1:ℕ):ℝ) = _
  rw [Matrix.trace_conjTranspose]
  rfl

theorem action_conjugation {g : GaugeGroup} (c a : g.image) : action (c*a*c⁻¹) = action a := by
  unfold action
  rw [WilsonGauge.trace_conjugate]

end W9061591.WilsonOrdered
end
