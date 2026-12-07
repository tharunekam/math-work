import PairTransport
import ArbitraryVertical
namespace Erdos203Work
set_option maxHeartbeats 0
set_option maxRecDepth 80000
private theorem adjacent_anchor (P r : ℕ) (hp : 0<P) :
    7*r+7*(7+(P-1)*r+P) ≡ 49 [MOD P] := by
  have h : 1+(P-1)=P := by omega
  have he : 7*r+7*(7+(P-1)*r+P) = 49+7*P*(r+1) := by
    calc
      _ = 49+7*(1+(P-1))*r+7*P := by ring
      _ = _ := by rw [h];ring
  rw [he]
  have hz : 7*P*(r+1) ≡ 0 [MOD P] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_left P 7) _)
  simpa using (Nat.ModEq.refl 49).add hz
namespace PairMinus
theorem complete_pair (L B r : ℕ) (anchor : L = 7*r) (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, B < y ∧ 2 ≤ y ∧ (y^7).Coprime 6 ∧
    (∀ c ∈ cs, ¬ (c*y^7+1).Prime) ∧
    (∀ k l : ℕ, (l ≡ L [MOD period] ∨ l ≡ L+1 [MOD period] ∨ (k ≤ l+2 ∧ l ≤ k+2) ∨
      l%4 = (k+1)%4 ∨ (7 ∣ k ∧ 7 ∣ l)) → ¬ (2^k*3^l*y^7+1).Prime) := by
  let core := PairMinus.modulus/6
  let s := 7+(period-1)*r+period
  let x0 := ShiftRoot.translatedRoot core seed s
  let x := x0+PairMinus.modulus*(B+1)
  have hperiod : 0 < period := by decide
  have hs : 0 < s := by dsimp [s]; omega
  have hA : PairMinus.modulus = 6*core := by decide
  have hAp : 0 < PairMinus.modulus := by decide
  have hL : L+7*s ≡ 49 [MOD period] := by rw [anchor]; exact adjacent_anchor period r hperiod
  have hL1 : L+1+7*s ≡ 50 [MOD period] := by
    rw [show L+1+7*s = (L+7*s)+1 by omega]
    exact hL.add_right 1
  have hx0 : 2 ≤ x0 :=
    (by decide : 2 ≤ seed).trans (ShiftRoot.root_large core seed s)
  have hxx : x0 ≤ x := Nat.le_add_right _ _
  have hBx : B < x := by
    have hh := Nat.mul_le_mul_right (B+1) hAp
    change 1*(B+1) ≤ PairMinus.modulus*(B+1) at hh
    simp only [one_mul] at hh
    dsimp [x]
    omega
  have hxcon : x ≡ x0 [MOD PairMinus.modulus] := by
    have h0 : PairMinus.modulus*(B+1) ≡ 0 [MOD PairMinus.modulus] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simp [x]
  obtain ⟨y,C,hxy,hy,hAC,_,hf⟩ :=
    finite_extension 7 (by decide) cs PairMinus.modulus x hAp (by omega) hc
  have hys : 2 ≤ y := hx0.trans (hxx.trans hxy)
  have hycon := hy.trans hxcon
  have hy6 := (Nat.ModEq.of_dvd (by decide : 6 ∣ PairMinus.modulus) hycon).trans
    (ShiftRoot.root_mod_six (core := core) (seed := seed) hs (by decide))
  have hy7 : y^7%6 = 1 := by simpa [Nat.ModEq] using hy6.pow 7
  have hcop : (y^7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hy7]
    decide
  refine ⟨y,lt_of_lt_of_le hBx hxy,hys,hcop,fun c h => (hf c h).nonprime (hc c h),?_⟩
  intro k l condition
  rcases condition with hv | hv1 | hb | strip | grid
  · have hvert := PairMinus.Second.vertical (k+7*s) (l+7*s) ((hv.add_right _).trans hL)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hvert
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hvert := PairMinus.First.vertical (k+7*s) (l+7*s) ((hv1.add_right _).trans hL1)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hvert
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hband := PairMinus.band (k+7*s) (l+7*s) (by omega) (by omega)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hband
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hstrip := PairMinus.strip (k+7*s) (l+7*s) (by omega)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hstrip
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · exact seventh_grid y hys k l grid.1 grid.2

end PairMinus
namespace PairPlus
theorem complete_pair (L B r : ℕ) (anchor : L+1 = 7*r) (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, B < y ∧ 2 ≤ y ∧ (y^7).Coprime 6 ∧
    (∀ c ∈ cs, ¬ (c*y^7+1).Prime) ∧
    (∀ k l : ℕ, (l ≡ L [MOD period] ∨ l ≡ L+1 [MOD period] ∨ (k ≤ l+2 ∧ l ≤ k+2) ∨
      l%4 = (k+1)%4 ∨ (7 ∣ k ∧ 7 ∣ l)) → ¬ (2^k*3^l*y^7+1).Prime) := by
  let core := PairPlus.modulus/6
  let s := 7+(period-1)*r+period
  let x0 := ShiftRoot.translatedRoot core seed s
  let x := x0+PairPlus.modulus*(B+1)
  have hperiod : 0 < period := by decide
  have hs : 0 < s := by dsimp [s]; omega
  have hA : PairPlus.modulus = 6*core := by decide
  have hAp : 0 < PairPlus.modulus := by decide
  have hL1 : L+1+7*s ≡ 49 [MOD period] := by rw [anchor]; exact adjacent_anchor period r hperiod
  have hL : L+7*s ≡ 48 [MOD period] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [show L+7*s+1 = L+1+7*s by omega]
  have hx0 : 2 ≤ x0 :=
    (by decide : 2 ≤ seed).trans (ShiftRoot.root_large core seed s)
  have hxx : x0 ≤ x := Nat.le_add_right _ _
  have hBx : B < x := by
    have hh := Nat.mul_le_mul_right (B+1) hAp
    change 1*(B+1) ≤ PairPlus.modulus*(B+1) at hh
    simp only [one_mul] at hh
    dsimp [x]
    omega
  have hxcon : x ≡ x0 [MOD PairPlus.modulus] := by
    have h0 : PairPlus.modulus*(B+1) ≡ 0 [MOD PairPlus.modulus] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simp [x]
  obtain ⟨y,C,hxy,hy,hAC,_,hf⟩ :=
    finite_extension 7 (by decide) cs PairPlus.modulus x hAp (by omega) hc
  have hys : 2 ≤ y := hx0.trans (hxx.trans hxy)
  have hycon := hy.trans hxcon
  have hy6 := (Nat.ModEq.of_dvd (by decide : 6 ∣ PairPlus.modulus) hycon).trans
    (ShiftRoot.root_mod_six (core := core) (seed := seed) hs (by decide))
  have hy7 : y^7%6 = 1 := by simpa [Nat.ModEq] using hy6.pow 7
  have hcop : (y^7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hy7]
    decide
  refine ⟨y,lt_of_lt_of_le hBx hxy,hys,hcop,fun c h => (hf c h).nonprime (hc c h),?_⟩
  intro k l condition
  rcases condition with hv | hv1 | hb | strip | grid
  · have hvert := PairPlus.First.vertical (k+7*s) (l+7*s) ((hv.add_right _).trans hL)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hvert
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hvert := PairPlus.Second.vertical (k+7*s) (l+7*s) ((hv1.add_right _).trans hL1)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hvert
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hband := PairPlus.band (k+7*s) (l+7*s) (by omega) (by omega)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hband
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · have hstrip := PairPlus.strip (k+7*s) (l+7*s) (by omega)
    have recur := ShiftRoot.protect_shift (seed := seed) hA hs hstrip
    exact (recur.transfer hAC (Nat.pow_le_pow_left (hxx.trans hxy) 7) (hycon.pow 7)).nonprime
      (by positivity)
  · exact seventh_grid y hys k l grid.1 grid.2

end PairPlus
end Erdos203Work
