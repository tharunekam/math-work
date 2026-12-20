import CriticalSidonBudget

namespace DenseSidon.MixedRadix.Critical

theorem rate_bounds : (2:ℝ)/5 < rate ∧ rate < 5/12 := by
  have t := Real.sqrt_nonneg (2:ℝ)
  have eq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold rate
  constructor
  · by_contra! h
    nlinarith only [eq,mul_nonneg (show 0 ≤ 7/5-Real.sqrt 2 by linarith)
      (show 0 ≤ 7/5+Real.sqrt 2 by linarith)]
  · by_contra! h
    nlinarith only [eq,mul_nonneg (show 0 ≤ Real.sqrt 2-17/12 by linarith)
      (show 0 ≤ Real.sqrt 2+17/12 by linarith)]

private theorem long_label {k : ℕ} (hk : 32 ≤ k) : 2*k+2 ≤ labels k := by
  unfold labels
  apply Nat.le_floor
  have k32 : (32:ℝ) ≤ k := by exact_mod_cast hk
  have kz : (0:ℝ) ≤ k := by positivity
  have g := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg (k:ℝ))
  have h := mul_nonneg (show 0≤(k:ℝ)-32 by linarith) kz
  push_cast
  nlinarith only [g,h,k32]

theorem labels_le_square (k : ℕ) : labels k ≤ k*k := by
  apply Nat.floor_le_of_le
  have sq := mul_nonneg (show 0 ≤ 1-rate by linarith [rate_bounds.2]) (sq_nonneg (k:ℝ))
  push_cast
  nlinarith only [sq,show (0:ℝ) ≤ k by positivity]

private theorem exists_height (p : ℕ) : ∃ k, p ≤ 2^(labels k) := by
  let k := max 32 (p.log2+1)
  have h := long_label (k:=k) (le_max_left _ _)
  have l : p.log2+1 ≤ k := le_max_right _ _
  exact ⟨k,(Nat.le_of_lt Nat.lt_log2_self).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

noncomputable def height (p : ℕ) : ℕ := Nat.find (exists_height p)

theorem height_cap (p : ℕ) : p ≤ 2^(labels (height p)) := Nat.find_spec (exists_height p)

theorem height_le {p k : ℕ} (bound : p ≤ 2^(labels k)) : height p ≤ k :=
  Nat.find_min' (exists_height p) bound

theorem before_height {p j : ℕ} (hj : j < height p) : 2^(labels j) < p := by
  by_contra! bad
  have h := height_le bad
  omega

set_option exponentiation.threshold 20000 in
theorem height_large {p : ℕ} (hp : 2^20000 ≤ p) : 128 ≤ height p := by
  by_contra! bad
  have cap := height_cap p
  have sq := Nat.mul_le_mul (show height p ≤ 127 by omega) (show height p ≤ 127 by omega)
  have hn := labels_le_square (height p)
  have small := Nat.pow_lt_pow_right (by decide : 1<2) (show labels (height p)<20000 by omega)
  exact (Nat.not_lt_of_ge (hp.trans cap)) small

theorem previous_cap {p : ℕ} (hp : 2^20000 ≤ p) : 2^(labels (height p-1)) ≤ p := by
  have h := height_large hp
  exact (before_height (p:=p) (j:=height p-1) (by omega)).le

set_option exponentiation.threshold 20000 in
theorem modulus_lt {p j q : ℕ} (hp : 2^20000 ≤ p) (hj : j < height p)
    (hm : q ≤ 2^(2*j+2)) : q < p := by
  by_cases h : 32 ≤ j
  · exact (hm.trans (Nat.pow_le_pow_right (by decide : 0<2) (long_label h))).trans_lt (before_height hj)
  · exact hm.trans_lt ((Nat.pow_lt_pow_right (by decide : 1<2) (show 2*j+2<20000 by omega)).trans_le hp)

/-- The absolute-value cap for every signed witness is strictly below the square
of the lower prime cutoff. Each list entry can consequently account for at most
one distinct eligible prime at the larger height. -/
theorem prime_square_separation {k s A B : ℕ} (hk : 128 ≤ k) (hs : 32 ≤ s)
    (overlap : s*s ≤ labels k+labels s) (ap : A ≤ 2^(labels k)) (bp : B ≤ 2^(labels s)) :
    2*(A*B) < 2^(labels (k-1))*2^(labels (k-1)) := by
  have capR (n : ℕ) (hn : 32 ≤ n) : (labels n:ℝ) ≤ (5/12)*(n:ℝ)^2-8*n := by
    have pos : 0 ≤ rate*(n:ℝ)^2-8*n := by
      have n32 : (32:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg (n:ℝ)),
        mul_nonneg (show 0≤(n:ℝ)-32 by linarith) (show 0≤(n:ℝ) by positivity),
        show (0:ℝ) ≤ n by positivity]
    have floor : (labels n:ℝ) ≤ rate*(n:ℝ)^2-8*n := Nat.floor_le pos
    nlinarith only [floor,mul_nonneg (show 0 ≤ 5/12-rate by linarith [rate_bounds.2]) (sq_nonneg (n:ℝ))]
  have a := capR k (by omega)
  have b := capR s hs
  have ov : (s:ℝ)*(s:ℝ) ≤ (labels k:ℝ)+labels s := by exact_mod_cast overlap
  have hb : 7*((labels k:ℝ)+labels s) ≤ 5*(k:ℝ)^2-96*k := by
    nlinarith only [a,b,ov,show (0:ℝ) ≤ s by positivity]
  have k128 : (128:ℝ) ≤ k := by exact_mod_cast hk
  have kz : (0:ℝ) ≤ k := by positivity
  have prev : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by simp only [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  have prevFloor : rate*(((k-1:ℕ):ℝ))^2-8*((k-1:ℕ):ℝ) < (labels (k-1):ℝ)+1 := Nat.lt_floor_add_one _
  rw [prev] at prevFloor
  have lb := mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg ((k:ℝ)-1))
  have sq := mul_nonneg (show 0≤(k:ℝ)-128 by linarith) kz
  have exR : 1+((labels k:ℝ)+labels s)<(labels (k-1):ℝ)+labels (k-1) := by
    nlinarith only [hb,prevFloor,lb,sq,k128]
  have ex : 1+(labels k+labels s)<labels (k-1)+labels (k-1) := by exact_mod_cast exR
  have size := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ap bp)
  rw [←Nat.pow_add]
  apply size.trans_lt
  rw [show 2*(2^(labels k)*2^(labels s)) = 2^(1+(labels k+labels s)) by simp [Nat.pow_add]]
  exact Nat.pow_lt_pow_right (by decide : 1<2) ex

end DenseSidon.MixedRadix.Critical

#print axioms DenseSidon.MixedRadix.Critical.height_cap
#print axioms DenseSidon.MixedRadix.Critical.modulus_lt
#print axioms DenseSidon.MixedRadix.Critical.prime_square_separation
