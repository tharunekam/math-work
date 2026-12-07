prelude
import RamseyPaleyTensorPacking

namespace Erdos77PaleyTensor

open Erdos77PaleyBase

/-- An integer multiplicity can repeat vertices. Every one of the ten original
edge witnesses is charged at most K times. -/
def SingleCap (K : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, i ∈ List.range 10 → total (fiber i) f ≤ K

def fourPoint (v : Nat) : Nat :=
  if ([2,4,6,11] : List Nat).contains v then 1 else 0

private theorem closed_cap (K : Nat) (f : Nat → Nat)
    (h : (List.range 10).all (fun i => decide (total (fiber i) f ≤ K)) = true) :
    SingleCap K f := fun i hi => of_decide_eq_true (List.all_eq_true.mp h i hi)

theorem one_coordinate_witnesses :
    total outside retained = 9 ∧ SingleCap 2 retained ∧
    total outside fourPoint = 4 ∧ SingleCap 1 fourPoint := by
  refine ⟨packed_one.1, closed_cap _ _ packed_one.2, ?_, closed_cap _ _ ?_⟩ <;> decide +kernel

theorem single_cap_upper (K : Nat) (f : Nat → Nat) (cap : SingleCap K f) :
    total outside f ≤ 9*K/2 := by
  have charged_valid : charged.all (fun i => (List.range 10).contains i) = true := by decide +kernel
  have h := Nat.le_trans (one_factor f) (total_mono charged _ (fun _ => K) fun i hi =>
    cap i (List.contains_iff_mem.mp (List.all_eq_true.mp charged_valid i hi)))
  rw [total_const] at h
  change 2 * total outside f ≤ 9*K at h
  omega

/-- Exact integer optimum for every cap. It is attained by copies of the
nine priced vertices, plus the four-point packing for an odd residual cap. -/
theorem single_cap_exact (K : Nat) :
    (∀ f, SingleCap K f → total outside f ≤ 9*K/2) ∧
    ∃ f, SingleCap K f ∧ total outside f = 9*K/2 := by
  obtain ⟨hp, hc, hfour, hfc⟩ := one_coordinate_witnesses
  refine ⟨single_cap_upper K, fun v => (K/2)*retained v + (K%2)*fourPoint v, ?_, ?_⟩
  · intro i hi
    rw [total_add, total_scale, total_scale]
    have h₁ := Nat.mul_le_mul_left (K/2) (hc i hi)
    have h₂ := Nat.mul_le_mul_left (K%2) (hfc i hi)
    omega
  · rw [total_add, total_scale, total_scale, hp, hfour]
    omega

end Erdos77PaleyTensor

#print axioms Erdos77PaleyTensor.one_coordinate_witnesses
#print axioms Erdos77PaleyTensor.single_cap_upper
#print axioms Erdos77PaleyTensor.single_cap_exact
