import Init

namespace E107Interval

def Covers {n : Nat} (P : Fin n → Prop) (a b : Nat) : Prop :=
  ∀ j : Fin n, a ≤ j.val → j.val < b → P j

theorem single {n : Nat} {P : Fin n → Prop} (i : Fin n) (h : P i) :
    Covers P i.val (i.val+1) := by
  intro j lower upper
  have same : j = i := Fin.ext (by omega)
  exact same ▸ h

theorem merge {n : Nat} {P : Fin n → Prop} {a b c : Nat}
    (left : Covers P a b) (right : Covers P b c) : Covers P a c := by
  intro j lower upper
  by_cases earlier : j.val < b
  · exact left j lower earlier
  · exact right j (by omega) upper

theorem full {n : Nat} {P : Fin n → Prop} (all : Covers P 0 n) : ∀ i, P i :=
  fun i => all i (Nat.zero_le _) i.isLt

end E107Interval

#print axioms E107Interval.single
#print axioms E107Interval.merge
#print axioms E107Interval.full
