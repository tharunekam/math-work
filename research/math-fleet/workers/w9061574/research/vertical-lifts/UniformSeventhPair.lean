import UniformSeventhBase
import ShiftRoot

/-! Two arbitrary adjacent residue classes together with the five diagonals,
the quarter-plane residue strip, the seventh-power grid and finite additional requirements. -/
namespace Erdos203Work.UniformSeventh
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option exponentiation.threshold 30000

theorem complete_pair (L B : ℕ) (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, B < y ∧ 2 ≤ y ∧ (y^7).Coprime 6 ∧
    (∀ c ∈ cs, ¬ (c*y^7+1).Prime) ∧
    (∀ k l : ℕ, (l ≡ L [MOD period] ∨ l ≡ L+1 [MOD period] ∨ (k ≤ l+2 ∧ l ≤ k+2) ∨
      l%4 = (k+1)%4 ∨ (7 ∣ k ∧ 7 ∣ l)) → ¬ (2^k*3^l*y^7+1).Prime) := by
  let core := UniformSeventh.modulus/6
  let s := inverseSeven*(49+(period-1)*L)+period
  let x0 := ShiftRoot.translatedRoot core seed s
  let x := x0+UniformSeventh.modulus*(B+1)
  have hperiod : 0 < period := by decide
  have hs : 0 < s := by dsimp [s]; omega
  have hA : UniformSeventh.modulus = 6*core := by decide
  have hAp : 0 < UniformSeventh.modulus := by decide
  have hL : L+7*s ≡ 49 [MOD period] := ShiftRoot.shift_congr period inverseSeven L hperiod (by decide)
  have hL1 : L+1+7*s ≡ 50 [MOD period] := by
    rw [show L+1+7*s = (L+7*s)+1 by omega]
    exact hL.add_right 1
  have hx0 : 2 ≤ x0 :=
    (by decide : 2 ≤ seed).trans (ShiftRoot.root_large core seed s)
  have hxx : x0 ≤ x := Nat.le_add_right _ _
  have hBx : B < x := by
    have hh := Nat.mul_le_mul_right (B+1) hAp
    change 1*(B+1) ≤ UniformSeventh.modulus*(B+1) at hh
    simp only [one_mul] at hh
    dsimp [x]
    omega
  have hxcon : x ≡ x0 [MOD UniformSeventh.modulus] := by
    have h0 : UniformSeventh.modulus*(B+1) ≡ 0 [MOD UniformSeventh.modulus] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simp [x]
  obtain ⟨y,C,hxy,hy,hAC,_,hf⟩ :=
    finite_extension 7 (by decide) cs UniformSeventh.modulus x hAp (by omega) hc
  have hys : 2 ≤ y := hx0.trans (hxx.trans hxy)
  have hycon := hy.trans hxcon
  have hy6 := (Nat.ModEq.of_dvd (by decide : 6 ∣ UniformSeventh.modulus) hycon).trans
    (ShiftRoot.root_mod_six (core := core) (seed := seed) hs (by decide))
  have hy7 : y^7%6 = 1 := by simpa [Nat.ModEq] using hy6.pow 7
  have hcop : (y^7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hy7]
    decide
  refine ⟨y,lt_of_lt_of_le hBx hxy,hys,hcop,fun c h => (hf c h).nonprime (hc c h),?_⟩
  intro k l condition
  rcases condition with hv | hv1 | hb | strip | grid
  · have hvert := UniformSeventh.first (k+7*s) (l+7*s) ((hv.add_right _).trans hL)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hvert
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hvert := UniformSeventh.second (k+7*s) (l+7*s) ((hv1.add_right _).trans hL1)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hvert
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hband := UniformSeventh.band (k+7*s) (l+7*s) (by omega) (by omega)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hband
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hstrip := UniformSeventh.strip (k+7*s) (l+7*s) (by omega)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hstrip
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · exact seventh_grid y hys k l grid.1 grid.2


end Erdos203Work.UniformSeventh
