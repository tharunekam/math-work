import VerticalBase
import ShiftRoot

/-! Arbitrarily large seventh-power multipliers protecting an arbitrary full vertical
residue class, five diagonals, a mod-four strip, and the seventh-power grid. -/

namespace Erdos203Work.ArbitraryVertical
open VerticalBase
set_option maxHeartbeats 0
set_option maxRecDepth 40000

/-- The multiplier is chosen once after prescribing a vertical exponent, a lower
bound, and a finite list of additional positive coefficients. -/
theorem complete_vertical (L B : ℕ) (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, B < y ∧ 2 ≤ y ∧ (y^7).Coprime 6 ∧
    (∀ c ∈ cs, ¬ (c*y^7+1).Prime) ∧
    (∀ k l : ℕ, (l ≡ L [MOD period] ∨ (k ≤ l+2 ∧ l ≤ k+2) ∨
      l%4 = (k+1)%4 ∨ (7 ∣ k ∧ 7 ∣ l)) → ¬ (2^k*3^l*y^7+1).Prime) := by
  let core := VerticalBase.modulus/6
  let s := inverseSeven*(49+(period-1)*L)+period
  let x0 := ShiftRoot.translatedRoot core seed s
  let x := x0+VerticalBase.modulus*(B+1)
  have hperiod : 0 < period := by decide
  have hs : 0 < s := by dsimp [s]; omega
  have hA : VerticalBase.modulus = 6*core := by decide
  have hAp : 0 < VerticalBase.modulus := by decide
  have hL : L+7*s ≡ 49 [MOD period] :=
    ShiftRoot.shift_congr period inverseSeven L hperiod (by decide)
  have hx0 : 2 ≤ x0 :=
    (by decide : 2 ≤ seed).trans (ShiftRoot.root_large core seed s)
  have hxx : x0 ≤ x := Nat.le_add_right _ _
  have hBx : B < x := by
    have hh := Nat.mul_le_mul_right (B+1) hAp
    change 1*(B+1) ≤ VerticalBase.modulus*(B+1) at hh
    simp only [one_mul] at hh
    dsimp [x]
    omega
  have hxcon : x ≡ x0 [MOD VerticalBase.modulus] := by
    have h0 : VerticalBase.modulus*(B+1) ≡ 0 [MOD VerticalBase.modulus] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simp [x]
  obtain ⟨y,C,hxy,hy,hAC,_,hf⟩ :=
    finite_extension 7 (by decide) cs VerticalBase.modulus x hAp (by omega) hc
  have hys : 2 ≤ y := hx0.trans (hxx.trans hxy)
  have hycon := hy.trans hxcon
  have hy6 := (Nat.ModEq.of_dvd (by decide : 6 ∣ VerticalBase.modulus) hycon).trans
    (ShiftRoot.root_mod_six (core := core) (seed := seed) hs (by decide))
  have hy7 : y^7%6 = 1 := by simpa [Nat.ModEq] using hy6.pow 7
  have hcop : (y^7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hy7]
    decide
  refine ⟨y,lt_of_lt_of_le hBx hxy,hys,hcop,fun c h => (hf c h).nonprime (hc c h),?_⟩
  intro k l condition
  rcases condition with hv | hb | strip | grid
  · have hvert := VerticalBase.vertical (k+7*s) (l+7*s) ((hv.add_right _).trans hL)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hvert
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hband := VerticalBase.band (k+7*s) (l+7*s) (by omega) (by omega)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hband
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hstrip := VerticalBase.strip (k+7*s) (l+7*s) (by omega)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hstrip
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · exact seventh_grid y hys k l grid.1 grid.2

end Erdos203Work.ArbitraryVertical
