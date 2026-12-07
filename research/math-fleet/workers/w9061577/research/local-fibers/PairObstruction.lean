import Mathlib

namespace W9061577.LocalFibers

def pyr (a : ℤ) : ℤ := a * (a + 1) * (2 * a + 1) / 6

private theorem six_dvd (a : ℤ) : (6 : ℤ) ∣ a * (a + 1) * (2 * a + 1) := by
  obtain ⟨q, r, ha, h0, h6⟩ : ∃ q r : ℤ, a = 6 * q + r ∧ 0 ≤ r ∧ r < 6 :=
    ⟨a / 6, a % 6, by omega, by omega, by omega⟩
  subst a
  refine ⟨72*q^3 + (36*r+18)*q^2 + (6*r^2+6*r+1)*q + r*(r+1)*(2*r+1)/6, ?_⟩
  interval_cases r <;> norm_num <;> ring

theorem odd_cubic (a : ℤ) : (2*a+1)^3 - (2*a+1) = 24*pyr a := by
  have h : 6 * pyr a = a*(a+1)*(2*a+1) := by
    unfold pyr
    rw [mul_comm 6, Int.ediv_mul_cancel (six_dvd a)]
  linear_combination -4 * h

theorem pair_identity {a b c : ℤ} (h : pyr a + pyr b + pyr c = 8782) :
    (2*c+1)^3 - (2*c+1) + 2*(a+b+1)*((a+b+1)^2 + 3*(a-b)^2 - 1) = 210768 := by
  linear_combination odd_cubic a + odd_cubic b + odd_cubic c + 24 * h

def blocked (i : Fin 64) : Bool :=
  ([5,7,11,13,17,23,31,37,41,47,53,59,61] : List ℕ).contains (i.val+1)

private theorem no_root : ∀ i : Fin 64, blocked i = true →
    ∀ z : ZMod (i.val+1), z^3-z ≠ 210768 := by
  decide +kernel

private theorem obstruction (i : Fin 64) (hb : blocked i = true) {j r z : ℤ}
    (h : z^3-z+2*j*(j^2+3*r^2-1) = 210768) : ¬ (((i.val+1 : ℕ) : ℤ) ∣ j) := by
  intro hd
  have hj : (j : ZMod (i.val+1)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd j _).2 hd
  have hcast := congrArg (fun w : ℤ => (w : ZMod (i.val+1))) h
  push_cast at hcast
  exact no_root i hb z (by simpa [hj] using hcast)

theorem all_three_pairs {a b c : ℤ} (h : pyr a + pyr b + pyr c = 8782)
    (i : Fin 64) (hb : blocked i = true) :
    (¬ (((i.val+1 : ℕ) : ℤ) ∣ a+b+1)) ∧
    (¬ (((i.val+1 : ℕ) : ℤ) ∣ b+c+1)) ∧
    (¬ (((i.val+1 : ℕ) : ℤ) ∣ c+a+1)) := by
  exact ⟨obstruction i hb (pair_identity h),
    obstruction i hb (pair_identity (a := b) (b := c) (c := a) (by linear_combination h)),
    obstruction i hb (pair_identity (a := c) (b := a) (c := b) (by linear_combination h))⟩

end W9061577.LocalFibers
