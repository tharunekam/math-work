import Mathlib

namespace Fleet687.Rosser

/-- Clear the grid exponents first, then extract a thirty-second power. -/
theorem level_thirty_two {K D b x : ℕ} (hx : 0<x)
    (divisor : D≤K*2^(1260*b))
    (grid : ((2:ℕ)^(512*b))^1024 ≤ (2*x)^1025) :
    D^32 ≤ (8*K)^32*x^79 := by
  let P : ℕ := 2^(1260*b)
  have high : (P^32)^16384 ≤ ((2*x)^79)^16384 := by
    calc
      (P^32)^16384 = (((2:ℕ)^(512*b))^1024)^1260 := by
        dsimp only [P]
        simp only [←pow_mul]
        congr 1
        omega
      _ ≤ ((2*x)^1025)^1260 := Nat.pow_le_pow_left grid _
      _ ≤ ((2*x)^79)^16384 := by
        simp only [←pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by decide)
  have level : P^32 ≤ (2*x)^79 := by
    by_contra! contrary
    exact (not_lt_of_ge high) (Nat.pow_lt_pow_left contrary (by decide : 16384≠0))
  have fixed : (2:ℕ)^79 ≤ 8^32 := by decide
  calc
    D^32 ≤ (K*P)^32 := Nat.pow_le_pow_left divisor _
    _ = K^32*P^32 := mul_pow _ _ _
    _ ≤ K^32*(2*x)^79 := Nat.mul_le_mul_left _ level
    _ = (K^32*2^79)*x^79 := by rw [mul_pow]; ring
    _ ≤ (K^32*8^32)*x^79 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ fixed)
    _ = (8*K)^32*x^79 := by rw [mul_pow]; ring

def window (K x : ℕ) : ℕ := 1024*K*x^2*(x.sqrt+1)

theorem window_square_lower (K x : ℕ) : (1024*K)^2*x^5 ≤ (window K x)^2 := by
  have lo : x ≤ (x.sqrt+1)^2 := (Nat.lt_succ_sqrt' x).le
  calc
    _ = ((1024*K)^2*x^4)*x := by ring
    _ ≤ ((1024*K)^2*x^4)*(x.sqrt+1)^2 := Nat.mul_le_mul_left _ lo
    _ = _ := by unfold window; ring

theorem window_square_upper (K x : ℕ) (pos : 0<x) :
    (window K x)^2 ≤ 4*(1024*K)^2*x^5 := by
  have rt : 0<x.sqrt := Nat.sqrt_pos.mpr pos
  have bound : (x.sqrt+1)^2 ≤ 4*x := by
    calc
      _ ≤ (2*x.sqrt)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4*x.sqrt^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le' x)
  calc
    _ = ((1024*K)^2*x^4)*(x.sqrt+1)^2 := by unfold window; ring
    _ ≤ ((1024*K)^2*x^4)*(4*x) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

/-- The actual integer window is long enough for the CRT discrepancy. The
density enters only through the established thirty-second-power bound. -/
theorem window_beats_error {K D x : ℕ} {q : ℝ} (kx : 0<K) (hx : 0<x)
    (qpos : 0<q) (density : 1 ≤ q^32*x)
    (level : D^32 ≤ (8*K)^32*x^79) :
    64*(D:ℝ) < (window K x : ℝ)*q := by
  have lo : (1024*K)^32*x^80 ≤ (window K x)^32 := by
    have h := Nat.pow_le_pow_left (window_square_lower K x) 16
    simpa only [mul_pow,←pow_mul,show 2*16=32 by decide,show 5*16=80 by decide] using h
  have left : (64*D)^32*x ≤ (512*K)^32*x^80 := by
    calc
      _ = 64^32*D^32*x := by rw [mul_pow]
      _ ≤ 64^32*((8*K)^32*x^79)*x :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ level)
      _ = _ := by rw [mul_pow 8, mul_pow 512]; ring
  have strict : (512*K)^32*x^80 < (1024*K)^32*x^80 :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
  have part : (64*D)^32*x < (window K x)^32 := (left.trans_lt strict).trans_le lo
  have rr : (64*(D:ℝ))^32*(x:ℝ)<(window K x:ℝ)^32 := by exact_mod_cast part
  have st : (64*(D:ℝ))^32*(x:ℝ) < ((window K x:ℝ)*q)^32*x := by
    calc
      _ < (window K x:ℝ)^32 := rr
      _ ≤ (window K x:ℝ)^32*(q^32*x) := by
        simpa using mul_le_mul_of_nonneg_left density (show 0≤(window K x:ℝ)^32 by positivity)
      _ = _ := by rw [mul_pow]; ring
  by_contra! contrary
  have replay := pow_le_pow_left₀ (by positivity) contrary 32
  exact (not_le_of_gt st) (mul_le_mul_of_nonneg_right replay (Nat.cast_nonneg x))

end Fleet687.Rosser

#print axioms Fleet687.Rosser.level_thirty_two
#print axioms Fleet687.Rosser.window_square_lower
#print axioms Fleet687.Rosser.window_square_upper
#print axioms Fleet687.Rosser.window_beats_error
