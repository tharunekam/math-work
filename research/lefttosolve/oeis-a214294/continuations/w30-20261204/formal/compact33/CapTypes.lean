import Compact33

/-! The cap-six alternative admits a representative of one of these three
hole types even when the initially chosen cap has the (2,2;2) pattern. -/
namespace Packing33Pilot.Budget

def sixType (a b spine : Nat) : Prop :=
  (a=2 ∧ b=4 ∧ spine=0) ∨ (a=4 ∧ b=2 ∧ spine=0) ∨
  (a=3 ∧ b=3 ∧ spine=0) ∨ (a=2 ∧ b=3 ∧ spine=1) ∨
  (a=3 ∧ b=2 ∧ spine=1)

theorem five_type (a b spine : Nat) (ha : 2≤a) (hb : 2≤b)
    (sum : a+spine+b=5) :
    (a=2 ∧ b=2 ∧ spine=1) ∨
      (a=2 ∧ b=3 ∧ spine=0) ∨ (a=3 ∧ b=2 ∧ spine=0) := by omega

theorem six_type_or_double_spine (a b spine : Nat) (ha : 2≤a) (hb : 2≤b)
    (sum : a+spine+b=6) :
    sixType a b spine ∨ (a=2 ∧ b=2 ∧ spine=2) := by
  unfold sixType
  omega

theorem representative_six_type (q : Counts) (holes : total q=14)
    (corners : cornersAtLeastTwo q) (caps : capsAtLeast q 6) (attained : hasCap q 6) :
    sixType q.nw q.ne q.north ∨ sixType q.sw q.se q.south ∨
      sixType q.nw q.sw q.west ∨ sixType q.ne q.se q.east := by
  rcases q with ⟨a,b,c,d,e,f,g,h,i⟩
  dsimp [total,cornersAtLeastTwo,capsAtLeast,hasCap,sixType] at *
  omega

end Packing33Pilot.Budget
