/-! This is the scalar divisibility consequence of the 5,7,11-peeled
balance. Its three no-seed assumptions follow directly from the 2^81
seed floor of @alanaut24's next-prime reduction. -/
namespace MathFleet.W99.NextEleven

private theorem factors385 :
    ∀ d : Fin 386, d.val ∣ 385 →
      d.val = 1 ∨ 5 ∣ d.val ∨ 7 ∣ d.val ∨ 11 ∣ d.val := by
  set_option maxRecDepth 4096 in decide

theorem supply385 {seed b u v : Nat}
    (s5 : ¬ 5 ∣ seed) (s7 : ¬ 7 ∣ seed) (s11 : ¬ 11 ∣ seed)
    (E : seed*u = 2^b*10395*v) : 385 ∣ u := by
  let d := Nat.gcd 385 seed
  have hl : d ∣ 385 := Nat.gcd_dvd_left _ _
  have hr : d ∣ seed := Nat.gcd_dvd_right _ _
  have hle := Nat.le_of_dvd (by decide : 0<385) hl
  have hc : Nat.Coprime 385 seed := by
    change d = 1
    rcases factors385 ⟨d, by omega⟩ hl with h | h | h | h
    · exact h
    · exact (s5 (Nat.dvd_trans h hr)).elim
    · exact (s7 (Nat.dvd_trans h hr)).elim
    · exact (s11 (Nat.dvd_trans h hr)).elim
  apply hc.dvd_of_dvd_mul_left
  rw [E]
  refine ⟨2^b*27*v, ?_⟩
  change 2^b*(385*27)*v = 385*(2^b*27*v)
  ac_rfl

#print axioms supply385
end MathFleet.W99.NextEleven
