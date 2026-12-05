import Central96Root

/-! Restrict the original registered H4 to those colorings containing the central asymmetric 17-progression. -/
namespace Green17Mirror280.Central
open Green17Mirror280 Green17Dyadic

def redGap96 (r : Fin 278 → Bool) : Prop :=
  ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧ (∃ j : Fin 17, bit r (a+j.val*d)=true) ∧
    ∀ j : Fin 17, bit r (a+j.val*d)=true →
      96≤a+j.val*d ∧ 96≤277-(a+j.val*d) ∧ bit r (277-(a+j.val*d))=false

theorem canonical_iff_red_gap_96 :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔
    ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
      16 ≤ (redPoints r).card → (redPoints r).card ≤ 140 → r 277=false → r 276=false →
      (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → redGap96 r → Conclusion r := by
  constructor
  · intro h r red blue lo hi b p tail _
    exact h r red blue lo hi b p tail
  · intro h r red blue lo hi b p tail
    by_contra bad
    exact bad (h r red blue lo hi b p tail (original_red_gap_96 r red blue bad))

#print axioms canonical_iff_red_gap_96
end Green17Mirror280.Central
