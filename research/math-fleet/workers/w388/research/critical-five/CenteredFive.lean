import RichardsPrimeRows
import Mathlib.Data.Nat.ModEq

/-! The centered mod-5 variant of the affine prime-divisor argument.
Each prime gets one residue for the entire interval. -/

namespace WheelCenteredFive

def nonsquare (n : ℕ) : Prop := n % 5 = 2 ∨ n % 5 = 3

private theorem factor_nonsquare {a b : ℕ} (h : nonsquare (a*b)) :
    nonsquare a ∨ nonsquare b := by
  have ha : a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
  have hb : b%5=0 ∨ b%5=1 ∨ b%5=2 ∨ b%5=3 ∨ b%5=4 := by omega
  unfold nonsquare at h ⊢
  rw [Nat.mul_mod] at h
  rcases ha with h0 | h1 | h2 | h3 | h4 <;>
    rcases hb with k0 | k1 | k2 | k3 | k4 <;> simp_all

theorem prime_divisor (n : ℕ) (h : nonsquare n) :
    ∃ p : ℕ, p.Prime ∧ nonsquare p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases split : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a*b=n
    · obtain ⟨a,b,ha,hb,eq⟩ := split
      have la : a < n := by
        have t := Nat.mul_lt_mul_of_pos_left (show 1<b by omega) (show 0<a by omega)
        simpa [eq] using t
      have lb : b < n := by
        have t := Nat.mul_lt_mul_of_pos_right (show 1<a by omega) (show 0<b by omega)
        simpa [eq] using t
      have hh : nonsquare (a*b) := by simpa only [eq] using h
      rcases factor_nonsquare hh with ah | bh
      · obtain ⟨p,prime,cls,dvd⟩ := ih a la ah
        exact ⟨p,prime,cls,eq ▸ dvd.trans (Nat.dvd_mul_right a b)⟩
      · obtain ⟨p,prime,cls,dvd⟩ := ih b lb bh
        exact ⟨p,prime,cls,eq ▸ dvd.trans (Nat.dvd_mul_left b a)⟩
    · have hn : 2 ≤ n := by
        rcases h with h|h <;> omega
      exact ⟨n,(WheelRichards.primeFactor_iff_prime n).mp ⟨hn,split⟩,h,dvd_rfl⟩

private theorem centered_factor (N j : ℕ) (last : j ≤ 2*N) :
    ∃ p : ℕ, p.Prime ∧ nonsquare p ∧ p ≤ 5*N+2 ∧ 5*j+2 ≡ 5*N [MOD p] := by
  by_cases pos : 5*N ≤ 5*j+2
  · let n := 5*j+2-5*N
    have cls : nonsquare n := Or.inl (by dsimp [n]; omega)
    obtain ⟨p,prime,pc,dvd⟩ := prime_divisor n cls
    have le := Nat.le_of_dvd (show 0<n by dsimp [n]; omega) dvd
    exact ⟨p,prime,pc,by dsimp [n] at le; omega,((Nat.modEq_iff_dvd' pos).mpr dvd).symm⟩
  · let n := 5*N-(5*j+2)
    have cls : nonsquare n := Or.inr (by dsimp [n]; omega)
    obtain ⟨p,prime,pc,dvd⟩ := prime_divisor n cls
    have le := Nat.le_of_dvd (show 0<n by dsimp [n]; omega) dvd
    exact ⟨p,prime,pc,by dsimp [n] at le; omega,(Nat.modEq_iff_dvd' (by omega)).mpr dvd⟩

/-- One actual residue per prime 2 or 3 mod 5 covers all 2N+1 sites. -/
theorem prime_rows_cover (N : ℕ) :
    ∃ row : ℕ → ℕ, ∀ j ≤ 2*N, ∃ p : ℕ,
      p.Prime ∧ (p%5=2 ∨ p%5=3) ∧ p ≤ 5*N+2 ∧ j ≡ row p [MOD p] := by
  classical
  let eligible (p : ℕ) := ∃ j : ℕ, 5*j+2 ≡ 5*N [MOD p]
  let row (p : ℕ) := if h : eligible p then Classical.choose h else 0
  refine ⟨row,?_⟩
  intro j last
  obtain ⟨p,prime,cls,le,h⟩ := centered_factor N j last
  have eligible_p : eligible p := ⟨j,h⟩
  have chosen : 5*(Classical.choose eligible_p)+2 ≡ 5*N [MOD p] := Classical.choose_spec eligible_p
  have mult := Nat.ModEq.add_right_cancel' 2 (h.trans chosen.symm)
  have g : Nat.gcd p 5 = 1 := by
    have rec : Nat.gcd p 5 = Nat.gcd (p%5) 5 := (Nat.gcd_comm p 5).trans (Nat.gcd_rec 5 p)
    rw [rec]
    rcases cls with h2|h3
    · rw [h2]
      decide
    · rw [h3]
      decide
  refine ⟨p,prime,cls,le,?_⟩
  simpa only [row, dif_pos eligible_p] using Nat.ModEq.cancel_left_of_coprime g mult

#print axioms prime_divisor
#print axioms prime_rows_cover
end WheelCenteredFive
