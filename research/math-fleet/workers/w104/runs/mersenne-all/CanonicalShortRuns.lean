import CanonicalRunTransfer
import MersenneSlopes

namespace MathFleet.W104.Mersenne
open MathFleet.W23.A401119 OMA.S_oeis_a401119 A401119.MersenneSlopes

private theorem slope_times_input {K : Type} [Field K] [CharP K 2]
    (u : Kˣ) (t : ℕ) : slope t u * (u : K) = asTraceSum t (u : K) := by
  simp only [slope, asTraceSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow)]

theorem canonical_six_of_noninjective {m t : ℕ} (hm : m ≠ 0)
    (hn : ¬ Function.Injective (slope (K := GaloisField 2 m) t)) :
    6 ≤ diffUnif (m + m) (2 ^ t - 1) := by
  classical
  by_contra no_six
  apply hn
  intro u v eq_slope
  by_contra different
  apply no_six
  apply canonical_six_of_collision hm t (u : GaloisField 2 m) (v : GaloisField 2 m) (slope t u)
    u.ne_zero v.ne_zero (fun e => different (Units.ext e))
  · exact (slope_times_input u t).symm
  · rw [eq_slope]
    exact (slope_times_input v t).symm

/-- Every odd binary run of length at most half the ambient dimension has
a six-input derivative fibre as soon as the half-field has more than two elements. -/
theorem canonical_six_short_run {m t : ℕ} (hm : 2 ≤ m) (ht : Odd t) (htm : t ≤ m) :
    6 ≤ diffUnif (m + m) (2 ^ t - 1) := by
  classical
  let : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have hn : m ≠ 0 := by omega
  have hc : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hn]
  have hlarge : 2 < Fintype.card (GaloisField 2 m) := by
    rw [hc]
    calc
      2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  apply canonical_six_of_noninjective hn
  exact short_run_has_collision ht ht.pos htm hc hlarge

#print axioms canonical_six_of_noninjective
#print axioms canonical_six_short_run
end MathFleet.W104.Mersenne
