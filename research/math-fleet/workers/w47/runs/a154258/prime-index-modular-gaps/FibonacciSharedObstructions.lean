import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace A154258.SharedRank

open Nat

private def f (n : ℕ) : ℤ := (fib n : ℤ)

private lemma recc (n : ℕ) : f (n+2) = f n + f (n+1) := by
  unfold f
  exact_mod_cast (@Nat.fib_add_two n)

private lemma addition (m w : ℕ) :
    f (m+w) = f m * f (w+1) + (f (m+1) - f m) * f w := by
  cases w with
  | zero => simp [f]
  | succ w =>
    have e : f (m+w+1) = f m * f w + f (m+1) * f (w+1) := by
      unfold f
      exact_mod_cast (Nat.fib_add m w)
    change f (m+w+1) = f m * f (w+2) + (f (m+1) - f m) * f (w+1)
    rw [e, recc w]
    ring

private lemma determinant (s w : ℕ) :
    f (s+w) * f (w+1) - f (s+w+1) * f w = (-1 : ℤ)^w * f s := by
  induction w with
  | zero => simp [f]
  | succ w ih =>
    change f (s+w+1) * f (w+2) - f (s+w+2) * f (w+1) = (-1 : ℤ)^(w+1) * f s
    rw [recc (s+w), recc w, pow_succ]
    calc
      _ = -(f (s+w) * f (w+1) - f (s+w+1) * f w) := by ring
      _ = _ := by rw [ih]; ring

def lucas (n : ℕ) : ℕ := 2 * fib (n+1) - fib n

private theorem cast_lucas (n : ℕ) : (lucas n : ℤ) = 2 * f (n+1) - f n := by
  have e : fib n ≤ 2 * fib (n+1) := by
    have h := @Nat.fib_le_fib_succ n
    omega
  unfold lucas f
  simp only [Nat.cast_sub e, Nat.cast_mul, Nat.cast_ofNat]

/-- A step of length four times h has an exact proper factor once the two indices are large. -/
theorem even_difference (s h : ℕ) :
    fib (s+4*h) = fib s + fib (2*h) * lucas (s+2*h) := by
  have d := determinant s (2*h)
  have sign : (-1 : ℤ)^(2*h) = 1 := by rw [pow_mul]; norm_num
  rw [sign, one_mul] at d
  have z : f (s+4*h) = f s + f (2*h) * (lucas (s+2*h) : ℤ) := by
    calc
      _ = f ((s+2*h)+(2*h)) := by congr 1 <;> omega
      _ = _ := addition (s+2*h) (2*h)
      _ = _ := by rw [cast_lucas, ← d]; ring
  unfold f at z
  exact_mod_cast z

/-- On the fixed squared-index row every candidate in the chosen ordinary-index progression is composite. -/
theorem fixed_squared_row {k j : ℕ} (b : ℕ) (hj : j < k) :
    ¬ (fib (12*k) + fib b^2 - (fib (4+12*j) + fib b^2)).Prime := by
  let s := 4+12*j
  let h := 3*(k-j)-1
  have hh : 2 ≤ h := by dsimp [h]; omega
  have hs : 4 ≤ s := by dsimp [s]; omega
  have ev : s+4*h = 12*k := by dsimp [s,h]; omega
  have fac := even_difference s h
  rw [ev] at fac
  have df : 2 ≤ fib (2*h) := by
    have hm := Nat.fib_mono (show 3 ≤ 2*h by omega)
    change 2 ≤ fib (2*h) at hm
    exact hm
  have dl : 2 ≤ lucas (s+2*h) := by
    have hm := Nat.fib_mono (show 3 ≤ s+2*h by omega)
    change 2 ≤ fib (s+2*h) at hm
    have hn := @Nat.fib_le_fib_succ (s+2*h)
    unfold lucas
    omega
  change ¬ (fib (12*k) + fib b^2 - (fib s + fib b^2)).Prime
  have sub : fib (12*k) + fib b^2 - (fib s + fib b^2) = fib (2*h) * lucas (s+2*h) := by omega
  rw [sub]
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ (dvd_mul_right (fib (2*h)) (lucas (s+2*h))) with e | e
  · omega
  · have hm := Nat.mul_le_mul_left (fib (2*h)) dl
    omega

#print axioms even_difference
#print axioms fixed_squared_row

end A154258.SharedRank
