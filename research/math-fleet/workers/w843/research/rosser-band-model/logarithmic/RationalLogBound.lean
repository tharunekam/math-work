import FiveHalves

namespace Fleet687.Rosser.HornerBound

open Fleet687.Bonferroni Finset Nat Fleet687.DyadicWheel

/-- The actual prime density loses only a seventh power of the binary length. -/
theorem density_binary_length (x : ℕ) (hx : 2 ≤ x) :
    1 ≤ (256 : ℝ) * ((x.log2 + 1 : ℕ) : ℝ)^7 * fullPrimeDensity x := by
  let t := x.log2 + 1
  have cover := (canonical_block_window x hx).1
  have mass := density_by_number_of_blocks x (t.log2 + 1) hx
  rw [min_eq_left cover] at mass
  have order : 2^t.log2 ≤ t := Nat.log2_self_le (by dsimp [t]; omega)
  have powers : (128 : ℕ)^t.log2 = (2^t.log2)^7 := by
    calc
      _ = ((2 : ℕ)^7)^t.log2 := rfl
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 7 t.log2]
  have coeff : 2*128^(t.log2+1) ≤ 256*t^7 := by
    calc
      _ = 256*(2^t.log2)^7 := by rw [pow_succ (128 : ℕ),powers]; ring
      _ ≤ _ := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left order 7)
  have cast : (2 : ℝ)*128^(t.log2+1) ≤ 256*(t:ℝ)^7 := by exact_mod_cast coeff
  exact mass.trans (mul_le_mul_of_nonneg_right cast (full_density_nonneg _))

/-- Clearing the grid denominator keeps the exact rational exponent. -/
theorem geometric_level {x b : ℕ} (grid : ((2 : ℕ)^(512*b))^1024 ≤ (2*x)^1025) :
    ((2 : ℕ)^(1260*b))^131072 ≤ (2*x)^322875 := by
  calc
    _ = (((2 : ℕ)^(512*b))^1024)^315 := by
      simp only [← pow_mul]
      congr 1
      omega
    _ ≤ ((2*x)^1025)^315 := Nat.pow_le_pow_left grid 315
    _ = _ := by rw [← pow_mul]

/-- The full support estimate with the exact grid exponent and a polylogarithmic loss.
The sole numerical premise is the unchanged 25-bit integer table. -/
theorem large_rational_log_bound {x : ℕ} (hx : 2 ≤ x) (large : 2^40 ≤ x.log2+1)
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    (Erdos687.Y x)^131072 ≤ (8192*wheelK)^131072 * (2*x)^322875 * (x.log2+1)^917504 := by
  obtain ⟨m,c,b,_depth,lower,upper,rfl,base,top,grid⟩ := actual_grid (by omega : 0<x) large
  let w := 128*c*2^m
  let s := state x c m
  let t := x.log2+1
  let D := 2^(1229*w)*lowCap c m
  let H := 8192*D*t^7+1
  let q := realQ w x*(∏ p∈s.carrier,(1-primeWeight p))
  have pc : 0<c := by omega
  have good : s.Valid := accumulated_valid 2 (block x c m) (halfOrder c m) (m+1)
    (physical_blocks_disjoint pc x m)
  have actual := physical_low_carrier hx pc m
  have sep : Disjoint (highPrimes w x).toFinset s.carrier := by
    change Disjoint _ (state x c m).carrier
    rw [actual]
    exact low_high_disjoint _ _
  have carrier : (highPrimes w x).toFinset∪s.carrier=primesLE x := by
    change _∪(state x c m).carrier=_
    rw [actual]
    exact low_high_cover top
  have hp := remaining_positive primeWeight (fun p => (primeWeight_bounds p).2) (highPrimes w x)
  have pos : 0<q := mul_pos hp (Finset.prod_pos (fun p _ => sub_pos.mpr (primeWeight_bounds p).2))
  have density : 1 ≤ (256 : ℝ)*(t:ℝ)^7*q := by
    change 1≤256*(t:ℝ)^7*(realQ w x*(∏ p∈(state x c m).carrier,(1-primeWeight p)))
    rw [actual,actual_density_factorization top]
    exact density_binary_length x hx
  have enough : (32 : ℝ)*(D:ℝ) < (H:ℝ)*q := by
    calc
      _ = (32*(D:ℝ))*1 := (mul_one _).symm
      _ ≤ (32*(D:ℝ))*(256*(t:ℝ)^7*q) := mul_le_mul_of_nonneg_left density (by positivity)
      _ = (8192*(D:ℝ)*(t:ℝ)^7)*q := by ring
      _ < (H:ℝ)*q := by dsimp only [H]; push_cast; nlinarith only [pos]
  have sand := physical_low_sandwich pc x m
  have upperMean := (sand primeWeight (fun p =>
    ⟨(primeWeight_bounds p).1,(primeWeight_bounds p).2.le⟩)).2
  have qq : q ≤ realQ w x*familySum s.core primeWeight :=
    mul_le_mul_of_nonneg_left upperMean hp.le
  have long := enough.trans_le (mul_le_mul_of_nonneg_left qq (Nat.cast_nonneg H))
  have survived := Y_lt_of_low_state (H:=H) base s good sep carrier numbers sand
    (physical_low_budget x c m lower) (physical_low_moduli x c m pc)
    (by change (D:ℝ)<_; nlinarith only [long])
  have small : Erdos687.Y x ≤ 8192*D*t^7 := Nat.le_of_lt_succ survived
  have level : D≤wheelK*2^(1260*w) := by
    calc
      _ ≤ 2^(1229*w)*(wheelK*2^(31*w)) := Nat.mul_le_mul_left _ (lowCap_level c m upper)
      _ = wheelK*2^(1229*w+31*w) := by rw [pow_add]; ring
      _ = _ := by congr 2 <;> omega
  have bound : Erdos687.Y x ≤ (8192*wheelK)*(2^(1260*w))*t^7 := by
    calc
      _ ≤ 8192*D*t^7 := small
      _ ≤ 8192*(wheelK*2^(1260*w))*t^7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ level)
      _ = _ := by ring
  calc
    _ ≤ ((8192*wheelK)*2^(1260*w)*t^7)^131072 := Nat.pow_le_pow_left bound 131072
    _ = (8192*wheelK)^131072 * (2^(1260*w))^131072 * t^917504 := by
      rw [mul_pow, mul_pow, ← pow_mul t 7 131072]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (geometric_level grid))

/-- A finite initial segment is absorbed into a single natural coefficient. -/
theorem uniform_rational_log_bound
    (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    ∃ C : ℕ, ∀ x : ℕ, 2 ≤ x →
      (Erdos687.Y x)^131072 ≤ C*(2*x)^322875*(x.log2+1)^917504 := by
  classical
  let X : ℕ := 2^(2^40)
  let small := (Finset.range X).sup (fun n => (Erdos687.Y n)^131072)
  let C := max small ((8192*wheelK)^131072)
  refine ⟨C,fun x hx => ?_⟩
  by_cases enough : 2^40 ≤ x.log2+1
  · exact (large_rational_log_bound hx enough numbers).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))
  · have inside : x<X := (Nat.lt_log2_self (n:=x)).trans_le
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : x.log2+1≤2^40))
    calc
      _ ≤ small := Finset.le_sup (f:=fun n => (Erdos687.Y n)^131072) (Finset.mem_range.mpr inside)
      _ ≤ C := le_max_left _ _
      _ ≤ C*(2*x)^322875 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.density_binary_length
#print axioms Fleet687.Rosser.HornerBound.geometric_level
#print axioms Fleet687.Rosser.HornerBound.large_rational_log_bound
#print axioms Fleet687.Rosser.HornerBound.uniform_rational_log_bound
