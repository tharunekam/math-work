import RankWindow
import VerifiedRank15

namespace FourTermInterval.Rank15

/-- A truncated affine chunk contributes at most the checked rank of its
little-endian availability mask. The future selection may omit previously chosen points. -/
theorem affine_upper {s t available : Nat → Bool} {n a d w : Nat}
    (hf : Free s n) (hd : 0 < d) (hw : w ≤ 15) (inside : ∀ i, i < w → a+i*d < n)
    (sub : ∀ i, i < w → t (a+i*d) = true → s (a+i*d) = true)
    (canUse : ∀ i, i < w → t (a+i*d) = true → available (a+i*d) = true) :
    (affinePoints a d w).countP t ≤ rank (extract available a d w) := by
  have small : extract available a d w < 32768 :=
    Nat.lt_of_lt_of_le (extract_lt available a d w)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  apply affine_of_upper (fun h c => upper _ small h c) hf hd hw inside sub
  intro i hi selected
  rw [extract_bit _ _ _ _ _ hi]
  exact canUse i hi selected

#print axioms affine_upper
end FourTermInterval.Rank15
