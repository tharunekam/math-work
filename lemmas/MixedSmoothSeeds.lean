import MixedWindow

namespace MixedResidual

/-- At index nine, the binary component and the ordinary successor of 109 both supply five. -/
theorem forbid_9 : Excluded 9 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m109 := successor h m2 (by norm_num : Nat.Prime 109) (by decide)
    (index_edge hb om hd (by decide +kernel : 109 ∣ 2^(2*9)+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m109 (by decide)
    (index_edge hb om hd (by decide : 5 ∣ 2^(2*9)+1))
    (ordinary_edge h only m109 (by decide) (by decide) (by decide : 5 ∣ 109+1))

/-- At index 3 times 2659, the ordinary binary supplier 191449 has successor divisible by 25. -/
theorem forbid_7977 : Excluded (3*2659) := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have seed : 191449 ∣ 2^(2*(3*2659))+1 :=
    dvd_pow_add_one_of_powMod 2 (2*(3*2659)) 191449 4 (by decide) (by decide) (by decide +kernel)
  have m191449 := successor h m2 (by norm_num : Nat.Prime 191449) (by decide)
    (index_edge hb om hd seed)
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact (ordinary_edge h only m191449 (by decide) (by decide) (by decide : 25 ∣ 191449+1)).trans
    (single_dvd h m191449)

end MixedResidual
