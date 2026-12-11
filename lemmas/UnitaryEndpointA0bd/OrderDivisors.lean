module
prelude
public import ReturnPower
public import Init.ByCases
public import Init.RCases
public import Init.Omega
public import Init.Data.Fin.Lemmas
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Dvd

@[expose] public section
namespace ReturnOrderDivisors

/-- Every divisor is either small or has a small complementary divisor. -/
private theorem divisor_cases {P B : Nat} (F : Nat → Prop)
    (size : P < (B+1) * (B+1))
    (small : ∀ j : Fin (B+1), j.val ∣ P → 0 < j.val → j.val < P → F j.val)
    (complement : ∀ j : Fin (B+1), j.val ∣ P →
      0 < P / j.val → P / j.val < P → F (P / j.val))
    (d : Nat) (dp : 0 < d) (ltP : d < P) (hd : d ∣ P) : F d := by
  by_cases below : d ≤ B
  · exact small ⟨d, by omega⟩ hd dp ltP
  · obtain ⟨c, he⟩ := hd
    have cp : 0 < c := by
      cases c with
      | zero => simp at he; omega
      | succ k => exact Nat.zero_lt_succ k
    have cb : c ≤ B := by
      by_cases h : c ≤ B
      · exact h
      · have hh := Nat.mul_le_mul (show B+1 ≤ d by omega) (show B+1 ≤ c by omega)
        omega
    have hc : c ∣ P := ⟨d, by simpa only [Nat.mul_comm] using he⟩
    have div : P / c = d := by rw [he, Nat.mul_div_cancel _ cp]
    have key := complement ⟨c, by omega⟩ hc
    change 0 < P / c → P / c < P → F (P / c) at key
    rw [div] at key
    exact key dp ltP

set_option maxRecDepth 8192 in
private theorem small18 : ∀ j : Fin 635, j.val ∣ 402102 → 0 < j.val → j.val < 402102 →
    ReturnPower.powMod 210817253377 71234147834 j.val ≠ 1 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem complement18 : ∀ j : Fin 635, j.val ∣ 402102 →
    0 < 402102 / j.val → 402102 / j.val < 402102 →
    ReturnPower.powMod 210817253377 71234147834 (402102 / j.val) ≠ 1 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem small24 : ∀ j : Fin 186, j.val ∣ 34310 → 0 < j.val → j.val < 34310 →
    ReturnPower.powMod 3453757685761 949399215096 j.val ≠ 1 := by decide +kernel

set_option maxRecDepth 4096 in
private theorem complement24 : ∀ j : Fin 186, j.val ∣ 34310 →
    0 < 34310 / j.val → 34310 / j.val < 34310 →
    ReturnPower.powMod 3453757685761 949399215096 (34310 / j.val) ≠ 1 := by decide +kernel

theorem proper18 (d : Nat) (dp : 0 < d) (ltP : d < 402102) (hd : d ∣ 402102) :
    71234147834 ^ d % 210817253377 ≠ 1 := by
  rw [← ReturnPower.powMod_eq]
  exact divisor_cases (P := 402102) (B := 634)
    (fun t => ReturnPower.powMod 210817253377 71234147834 t ≠ 1) (by decide) small18 complement18 d dp ltP hd

theorem proper24 (d : Nat) (dp : 0 < d) (ltP : d < 34310) (hd : d ∣ 34310) :
    949399215096 ^ d % 3453757685761 ≠ 1 := by
  rw [← ReturnPower.powMod_eq]
  exact divisor_cases (P := 34310) (B := 185)
    (fun t => ReturnPower.powMod 3453757685761 949399215096 t ≠ 1) (by decide) small24 complement24 d dp ltP hd

theorem full18 : 71234147834 ^ 402102 % 210817253377 = 1 :=
  (ReturnPower.powMod_eq 210817253377 71234147834 402102).symm.trans
    (show ReturnPower.powMod 210817253377 71234147834 402102 = 1 from by decide +kernel)

theorem full24 : 949399215096 ^ 34310 % 3453757685761 = 1 :=
  (ReturnPower.powMod_eq 3453757685761 949399215096 34310).symm.trans
    (show ReturnPower.powMod 3453757685761 949399215096 34310 = 1 from by decide +kernel)

theorem half18 : 71234147834 ^ 201051 % 210817253377 = 210817253376 :=
  (ReturnPower.powMod_eq 210817253377 71234147834 201051).symm.trans
    (show ReturnPower.powMod 210817253377 71234147834 201051 = 210817253376 from by decide +kernel)

theorem half24 : 949399215096 ^ 17155 % 3453757685761 = 3453757685760 :=
  (ReturnPower.powMod_eq 3453757685761 949399215096 17155).symm.trans
    (show ReturnPower.powMod 3453757685761 949399215096 17155 = 3453757685760 from by decide +kernel)

end ReturnOrderDivisors
