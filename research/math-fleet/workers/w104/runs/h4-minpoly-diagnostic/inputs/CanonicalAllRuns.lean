import CanonicalRunTransfer
import FleetResearch.W104.A401119.MersenneCompleteSlopes

namespace MathFleet.W104.Mersenne
open MathFleet.W23.A401119 OMA.S_oeis_a401119 A401119.MersenneSlopes

private theorem slope_mul_input {K : Type} [Field K] [CharP K 2] (u : Kˣ) (t : ℕ) :
    _root_.A401119.MersenneSlopes.slope t u * (u : K) = asTraceSum t (u : K) := by
  simp only [_root_.A401119.MersenneSlopes.slope, asTraceSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]

/-- For every even dimension, every interior cyclic run length has a six-input
fibre for the canonical registered differential uniformity. -/
theorem canonical_six_all_runs {m t : ℕ} (ht : 3 ≤ t) (hmax : t+2 ≤ 2*m) :
    6 ≤ diffUnif (m+m) (2^t-1) := by
  classical
  let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hm : m ≠ 0 := by omega
  have hc : Fintype.card (GaloisField 2 m) = 2^m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm]
  obtain ⟨u,v,huv,hs⟩ := A401119.MersenneAllRuns.slope_collision (K:=GaloisField 2 m) hc ht hmax
  apply canonical_six_of_collision hm t (u : GaloisField 2 m) (v : GaloisField 2 m) (_root_.A401119.MersenneSlopes.slope t u)
    u.ne_zero v.ne_zero (fun h => huv (Units.ext h))
  · exact (slope_mul_input u t).symm
  · rw [hs]
    exact (slope_mul_input v t).symm

#print axioms canonical_six_all_runs
end MathFleet.W104.Mersenne
