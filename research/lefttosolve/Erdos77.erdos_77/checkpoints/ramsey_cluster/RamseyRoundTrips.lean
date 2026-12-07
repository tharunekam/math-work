import RamseyTraceRatio
import RamseyDrift

namespace Erdos77Excursions

open Erdos77RamseyDrift SimpleGraph

private theorem scaled_log (m : ℕ) (positive : 0<m) :
    normalizedLog m*(m:ℝ)=Real.log (diagonalRamsey m:ℝ) := by
  unfold normalizedLog
  have h : (0:ℝ)<m := by exact_mod_cast positive
  exact div_mul_cancel₀ _ h.ne'

/-- Both sides are evaluated on the same pair of indices. The upper
side uses the finite maximum-clique estimate for the actual Ramsey numbers. -/
theorem scaled_envelope {m n : ℕ} (beginAt : 256≤m) (ordered : m≤n) :
    normalizedLog m*(m:ℝ) ≤ normalizedLog n*(n:ℝ) ∧
    normalizedLog n*(n:ℝ) ≤ normalizedLog m*(m:ℝ)+((n:ℝ)-m)*Real.log 68 := by
  have hm : 0<m := by omega
  have hn : 0<n := by omega
  have pm : (0:ℝ)<diagonalRamsey m := by exact_mod_cast hm.trans_le (Erdos77Bounds.le_diagonalRamsey m)
  have pn : (0:ℝ)<diagonalRamsey n := by exact_mod_cast hn.trans_le (Erdos77Bounds.le_diagonalRamsey n)
  rw [scaled_log m hm,scaled_log n hn]
  constructor
  · exact Real.log_le_log pm (by exact_mod_cast diagonalRamsey_monotone ordered)
  · have h := Erdos77Traces.diagonal_shift beginAt (n-m)
    rw [show m+(n-m)=n by omega] at h
    have upper : (diagonalRamsey n:ℝ)≤(68:ℝ)^(n-m)*(diagonalRamsey m:ℝ) := by exact_mod_cast h
    have logs := Real.log_le_log pn upper
    rw [Real.log_mul (pow_ne_zero _ (by norm_num)) pm.ne',Real.log_pow,Nat.cast_sub ordered] at logs
    linarith only [logs]

/-- A complete low-high-low excursion requires both an upward and a
downward multiplicative interval. All factors are kept without division. -/
theorem round_trip {m n t : ℕ} (beginAt : 256≤m) (up : m≤n) (down : n≤t)
    (a b : ℝ) (nonnegative : 0≤b) (top : b≤Real.log 68)
    (start : normalizedLog m≤a) (peak : b≤normalizedLog n) (finish : normalizedLog t≤a) :
    (m:ℝ)*((Real.log 68-a)*b)≤(t:ℝ)*(a*(Real.log 68-b)) := by
  have upper := (scaled_envelope beginAt up).2
  have lower := (scaled_envelope (by omega : 256≤n) down).1
  have left := mul_le_mul_of_nonneg_right start ((Nat.cast_nonneg m : (0:ℝ)≤m))
  have middle := mul_le_mul_of_nonneg_right peak ((Nat.cast_nonneg n : (0:ℝ)≤n))
  have right := mul_le_mul_of_nonneg_right finish ((Nat.cast_nonneg t : (0:ℝ)≤t))
  have inc : (m:ℝ)*(Real.log 68-a)≤(n:ℝ)*(Real.log 68-b) := by
    linarith only [upper,left,middle]
  have fall : (n:ℝ)*b≤(t:ℝ)*a := by linarith only [lower,middle,right]
  calc
    _ = ((m:ℝ)*(Real.log 68-a))*b := by ring
    _ ≤ ((n:ℝ)*(Real.log 68-b))*b := mul_le_mul_of_nonneg_right inc nonnegative
    _ = ((n:ℝ)*b)*(Real.log 68-b) := by ring
    _ ≤ ((t:ℝ)*a)*(Real.log 68-b) := mul_le_mul_of_nonneg_right fall (sub_nonneg.mpr top)
    _ = _ := by ring

/-- An arbitrary chain of complete excursions grows geometrically in
the index whenever 0 < a < b < log 68. -/
theorem repeated_round_trips (lo hi : ℕ→ℕ) (a b : ℝ)
    (a0 : 0≤a) (ab : a≤b) (limit : b≤Real.log 68)
    (start : ∀ j,256≤lo j) (up : ∀ j,lo j≤hi j) (down : ∀ j,hi j≤lo (j+1))
    (low : ∀ j,normalizedLog (lo j)≤a) (high : ∀ j,b≤normalizedLog (hi j)) (r : ℕ) :
    (lo 0:ℝ)*((Real.log 68-a)*b)^r≤(lo r:ℝ)*(a*(Real.log 68-b))^r := by
  let A := (Real.log 68-a)*b
  let B := a*(Real.log 68-b)
  have apos : 0≤A := mul_nonneg (sub_nonneg.mpr (ab.trans limit)) (a0.trans ab)
  have bpos : 0≤B := mul_nonneg a0 (sub_nonneg.mpr limit)
  change (lo 0:ℝ)*A^r≤(lo r:ℝ)*B^r
  induction r with
  | zero => simp
  | succ j ih =>
    have step : (lo j:ℝ)*A≤(lo (j+1):ℝ)*B :=
      round_trip (start j) (up j) (down j) a b (a0.trans ab) limit (low j) (high j) (low (j+1))
    calc
      _ = ((lo 0:ℝ)*A^j)*A := by rw [pow_succ]; ring
      _ ≤ ((lo j:ℝ)*B^j)*A := mul_le_mul_of_nonneg_right ih apos
      _ = ((lo j:ℝ)*A)*B^j := by ring
      _ ≤ ((lo (j+1):ℝ)*B)*B^j := mul_le_mul_of_nonneg_right step (pow_nonneg bpos _)
      _ = _ := by rw [pow_succ]; ring

end Erdos77Excursions

#print axioms Erdos77Excursions.scaled_envelope
#print axioms Erdos77Excursions.round_trip
#print axioms Erdos77Excursions.repeated_round_trips
