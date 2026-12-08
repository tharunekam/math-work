import DiagonalFibonacciConic
import PellConicGap

namespace A154258.Diagonal

/-- Every large prime outside the fixed norm divisor misses a Fibonacci shift
on the whole parity class, independent of the number of selected positions. -/
theorem omitted_diagonal_residue (p c : ℕ) [Fact p.Prime] (hp : 5<p)
    (good : ¬(p:ℤ) ∣ normConstant c) (sign : ℤ) :
    ∃ h : ZMod p, ∀ t : ℕ, (-1:ℤ)^t=sign → (shift t c : ZMod p) ≠ h := by
  have small (a : ℕ) (pos : 0<a) (lt : a<p) : (a : ZMod p) ≠ 0 := by
    intro he
    exact (Nat.not_dvd_of_pos_of_lt pos lt) ((ZMod.natCast_eq_zero_iff a p).mp he)
  have hn : (normConstant c : ZMod p) ≠ 0 :=
    fun e => good ((ZMod.intCast_zmod_eq_zero_iff_dvd (normConstant c) p).mp e)
  have htwo : (2 : ZMod p) ≠ 0 := small 2 (by decide) (by omega)
  have hthree : (3 : ZMod p) ≠ 0 := small 3 (by decide) (by omega)
  have hfour : (4 : ZMod p) ≠ 0 := small 4 (by decide) (by omega)
  have hfive : (5 : ZMod p) ≠ 0 := small 5 (by decide) hp
  obtain ⟨h, hh⟩ := A154258.ConicGap.affine_gap htwo hthree (b := (5 : ZMod p))
    (mul_ne_zero hfour hn) hfive (2*(sign : ZMod p))
  refine ⟨h, ?_⟩
  intro t ht he
  have e := diagonal_conic t c
  rw [ht] at e
  have mapped := congrArg (fun v : ℤ => (v : ZMod p)) e
  dsimp only at mapped
  push_cast at mapped
  rw [he] at mapped
  exact hh _ mapped

end A154258.Diagonal
