import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace BealCM

/-- The two reduced Frobenius traces at 2 cannot come from a determinant-four
pair of eigenvalues indexed by a character of order dividing four. -/
theorem quartic_character_trace_obstruction {k : Type*} [Field k]
    (p : ℕ) [CharP k p] (hp₁₁₃ : 113 ≤ p)
    (z a : k) (hz : z^4=1) (ha : a=0 ∨ a=(-1))
    (htrace : a*z=z^2+4) : False := by
  have small (n : ℕ) (hn : 0<n) (hn' : n<113) : (n:k)≠0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff k p n).mp h
    exact (not_le.mpr (by omega : n<p)) (Nat.le_of_dvd hn hd)
  have hz' : (z^2-1)*(z^2+1)=0 := by linear_combination hz
  rcases mul_eq_zero.mp hz' with h | h
  · have hs : z^2=1 := sub_eq_zero.mp h
    rcases ha with rfl | rfl
    · apply small 5 (by decide) (by decide)
      linear_combination -htrace - hs
    · have hz₅ : z=(-5:k) := by linear_combination -htrace - hs
      apply small 24 (by decide) (by decide)
      rw [hz₅] at hs
      linear_combination hs
  · have hs : z^2= -1 := by linear_combination h
    rcases ha with rfl | rfl
    · apply small 3 (by decide) (by decide)
      linear_combination -htrace - hs
    · have hz₃ : z=(-3:k) := by linear_combination -htrace - hs
      apply small 10 (by decide) (by decide)
      rw [hz₃] at hs
      linear_combination hs

/-- This is the precise odd-Z obstruction in Proposition 6.4. The two local
elliptic traces suffice once the ray-class character has exponent four. -/
theorem no_reducible_frobenius_at_two {k : Type*} [Field k]
    (p : ℕ) [CharP k p] (hp : p.Prime) (hp₁₁₃ : 113≤p)
    (a : k) (ha : a=0 ∨ a= -1) :
    ¬ ∃ z : kˣ, z^4=1 ∧ a=(z:k)+4*(↑(z⁻¹):k) := by
  rintro ⟨z,hz,he⟩
  have hpowers : (z:k)^4=1 := by exact_mod_cast hz
  apply quartic_character_trace_obstruction p hp₁₁₃ (z:k) a hpowers ha
  rw [he]
  have hu : (↑(z⁻¹):k)*(z:k)=1 := by exact_mod_cast z.inv_mul
  linear_combination 4*hu

#print axioms quartic_character_trace_obstruction
#print axioms no_reducible_frobenius_at_two
end BealCM
