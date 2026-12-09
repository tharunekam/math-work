prelude
import Support26407BCDEBeyondPWindow

namespace Support26407BCDEBeyondPWindowPowers
open Support26407BCDEBeyondPWindow Repeated41TailEulerOvershoot
open Support26407PredecessorForcing

private def gap (K : List Nat) := 2*K.prod - numerator K

private theorem gap_equation {K : List Nat} {u v : Nat} (below : numerator K ≤ 2*K.prod)
    (balance : (u+1)*(v+1)*numerator K = 2*u*v*K.prod) :
    gap K*u*v = numerator K*(u+v+1) := by
  have sum : gap K + numerator K = 2*K.prod := Nat.sub_add_cancel below
  apply Nat.add_right_cancel (m := numerator K*(u*v))
  calc
    gap K*u*v + numerator K*(u*v) = (gap K + numerator K)*u*v := by
      simp only [Nat.add_mul]
      ac_rfl
    _ = (u+1)*(v+1)*numerator K := by rw [sum, balance]; ac_rfl
    _ = numerator K*(u+v+1) + numerator K*(u*v) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      ac_rfl

private theorem facts {N D u v : Nat} (pos : 0<N) (hu : 0<u) (small : u≤v)
    (eq : D*u*v = N*(u+v+1)) :
    N < D*u ∧ D*u ≤ 3*N ∧ D*u-N ∣ N*(u+1) := by
  have hv : 0 < v := by omega
  have lo : N < D*u := Nat.lt_of_mul_lt_mul_right (a := v) (by
    rw [eq]
    apply Nat.mul_lt_mul_of_pos_left _ pos
    omega)
  have hi : D*u ≤ 3*N := Nat.le_of_mul_le_mul_right (c := v) (by
    rw [eq]
    calc
      N*(u+v+1) ≤ N*(3*v) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl) hv
  refine ⟨lo, hi, v, ?_⟩
  rw [Nat.sub_mul, eq]
  simp only [Nat.mul_add, Nat.mul_one]
  omega

private theorem power_range {N D b i l r : Nat} (base : 0<b)
    (low : N < D*b^i) (high : D*b^i ≤ 3*N)
    (left : D*b^l ≤ N) (right : 3*N < D*b^r) : l < i ∧ i < r := by
  constructor
  · by_cases small : i ≤ l
    · have := Nat.mul_le_mul_left D (Nat.pow_le_pow_right base small)
      omega
    · omega
  · by_cases large : r ≤ i
    · have := Nat.mul_le_mul_left D (Nat.pow_le_pow_right base large)
      omega
    · omega

/-- Only the exact listed ordinary support is used in this obstruction. -/
theorem impossibleA (a b : Nat) :
    (2^a+1)*(41^b+1)*numerator setA ≠ 2*2^a*41^b*setA.prod := by
  intro bal
  have eq := gap_equation (K := setA) (u := 2^a) (v := 41^b) (by decide +kernel) bal
  have pos : 0 < numerator setA := by decide +kernel
  by_cases h : 2^a ≤ 41^b
  · obtain ⟨lo, hi, div⟩ := facts pos (Nat.pow_pos (by decide)) h eq
    obtain ⟨low, high⟩ := power_range (l := 65) (r := 67) (by decide)
      lo hi (by decide +kernel) (by decide +kernel)
    have power : a=66 := by omega
    subst a
    exact (by decide +kernel : ¬ gap setA*2^66 - numerator setA ∣ numerator setA*(2^66+1)) div
  · have small : 41^b ≤ 2^a := by omega
    have rev : gap setA*41^b*2^a = numerator setA*(41^b+2^a+1) := by
      calc
        _ = gap setA*2^a*41^b := by ac_rfl
        _ = _ := eq
        _ = _ := by rw [Nat.add_comm (2^a) (41^b)]
    obtain ⟨lo, hi, _⟩ := facts pos (Nat.pow_pos (by decide)) small rev
    obtain ⟨low, high⟩ := power_range (l := 12) (r := 13) (by decide)
      lo hi (by decide +kernel) (by decide +kernel)
    omega

theorem no_supportA (a b seed : Nat) : ¬Support setA (2^a) (41^b) seed :=
  fun h => impossibleA a b h.balance

/-- Only the exact listed ordinary support is used in this obstruction. -/
theorem impossibleB (a b : Nat) :
    (2^a+1)*(41^b+1)*numerator setB ≠ 2*2^a*41^b*setB.prod := by
  intro bal
  have eq := gap_equation (K := setB) (u := 2^a) (v := 41^b) (by decide +kernel) bal
  have pos : 0 < numerator setB := by decide +kernel
  by_cases h : 2^a ≤ 41^b
  · obtain ⟨lo, hi, div⟩ := facts pos (Nat.pow_pos (by decide)) h eq
    obtain ⟨low, high⟩ := power_range (l := 64) (r := 67) (by decide)
      lo hi (by decide +kernel) (by decide +kernel)
    have cases : a=65 ∨ a=66 := by omega
    rcases cases with rfl | rfl
    · exact (by decide +kernel : ¬ gap setB*2^65 - numerator setB ∣ numerator setB*(2^65+1)) div
    · exact (by decide +kernel : ¬ gap setB*2^66 - numerator setB ∣ numerator setB*(2^66+1)) div
  · have small : 41^b ≤ 2^a := by omega
    have rev : gap setB*41^b*2^a = numerator setB*(41^b+2^a+1) := by
      calc
        _ = gap setB*2^a*41^b := by ac_rfl
        _ = _ := eq
        _ = _ := by rw [Nat.add_comm (2^a) (41^b)]
    obtain ⟨lo, hi, _⟩ := facts pos (Nat.pow_pos (by decide)) small rev
    obtain ⟨low, high⟩ := power_range (l := 12) (r := 13) (by decide)
      lo hi (by decide +kernel) (by decide +kernel)
    omega

theorem no_supportB (a b seed : Nat) : ¬Support setB (2^a) (41^b) seed :=
  fun h => impossibleB a b h.balance

#print axioms impossibleA
#print axioms impossibleB
#print axioms no_supportA
#print axioms no_supportB
end Support26407BCDEBeyondPWindowPowers
