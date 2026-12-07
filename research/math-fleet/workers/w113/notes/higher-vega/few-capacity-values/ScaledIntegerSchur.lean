import IntegerSchurLift

open Std Lean.Grind W113.FiniteCapacityInterpolation W113.SchurCapacityCertificate W113.IntegerSchurLift
namespace W113.ScaledIntegerSchur

variable {R : Type u} {ρ : Type v}
variable [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem rounded_integer_gap {l : List ρ} (M T : ρ → ρ → Int) (c : Elimination l T)
    (a : ρ → R) (ha : ∀ i, i ∈ l → 0 ≤ a i) (d : ρ → Int) (hd : ∀ i, i ∈ l → 0 ≤ d i)
    (base raw : Int) (hb : 0 ≤ base) (hr : 0 < raw)
    (bound : ∀ i, i ∈ l → ∀ j, j ∈ l → base * (d i * d j * T i j) ≤ raw * M i j) :
    0 ≤ form l a (castMatrix (R:=R) M) := by
  have pos (i : ρ) (hi : i ∈ l) : 0 ≤ (d i:R) := by
    simpa only [Ring.intCast_zero] using (cast_le (R:=R) (hd i hi))
  have bp : (0:R) ≤ (base:R) := by simpa only [Ring.intCast_zero] using (cast_le (R:=R) hb)
  have rp : (0:R) < (raw:R) := by simpa only [Ring.intCast_zero] using (cast_lt (R:=R) hr)
  have minor : ∀ i, i ∈ l → ∀ j, j ∈ l →
      (base:R)*((d i:R)*(d j:R)*castMatrix (R:=R) T i j) ≤ (raw:R)*castMatrix (R:=R) M i j := by
    intro i hi j hj
    simpa only [castMatrix,Ring.intCast_mul] using (cast_le (R:=R) (bound i hi j hj))
  have comp := form_mono l a _ _ ha minor
  rw [form_scale,form_scale,form_diagonal_scale] at comp
  have hT := certified_integer_matrix_nonnegative c (fun i => a i*(d i:R))
    (fun i hi => OrderedRing.mul_nonneg (ha i hi) (pos i hi))
  have := OrderedRing.mul_nonneg bp hT
  by_cases h : 0 ≤ form l a (castMatrix (R:=R) M)
  · exact h
  · have := OrderedRing.mul_neg_of_pos_of_neg rp (show form l a (castMatrix (R:=R) M) < 0 by grind)
    grind

#print axioms rounded_integer_gap
end W113.ScaledIntegerSchur
