prelude
import ExtremalGap

namespace W388GapPersistence

/-- Every old unit strictly between the two outer endpoints is the middle
    site. Deleting it therefore covers the entire open interval even if
    the new row also deletes an outside endpoint. -/
theorem joined_nonunit_run {m q a b c i : Nat}
    (left : IsGap m a b) (right : IsGap m b c) (two : 2 ≤ q)
    (deleted : q ∣ b+i*m) :
    NonunitRun (m*q) (a+i*m) (c-a-1) := by
  intro j lower upper h
  have lo := left.1
  have hi := right.1
  have old := (Nat.coprime_mul_iff_left.mp h).1
  have fresh := (Nat.coprime_mul_iff_left.mp h).2
  have eq : a+i*m+j=(a+j)+i*m := by omega
  rw [eq] at old
  have back : m.Coprime (a+j) := by
    simpa only [Nat.Coprime,Nat.gcd_add_mul_right_right] using old
  rcases Nat.lt_trichotomy (a+j) b with before | same | after
  · exact left.2.2.2.2 (a+j) (by omega) before back
  · have ea : a+i*m+j=b+i*m := by omega
    rw [ea] at fresh
    have := fresh.eq_one_of_dvd deleted
    omega
  · exact right.2.2.2.2 (a+j) after (by omega) back

/-- When both outer endpoints avoid the new prime, the merged interval
    itself is an ordinary gap in the indicated copy of the product wheel. -/
theorem joined_ordinary_gap {m q a b c i : Nat}
    (left : IsGap m a b) (right : IsGap m b c) (two : 2 ≤ q) (copy : i < q)
    (deleted : q ∣ b+i*m) (keepLeft : ¬ q ∣ b-a) (keepRight : ¬ q ∣ c-b)
    (unit : ∀ x, (¬ q ∣ x) → q.Coprime x) :
    IsGap (m*q) (a+i*m) (c+i*m) := by
  have ab := left.1
  have bc := right.1
  have cm := right.2.1
  have qa : ¬ q ∣ a+i*m := by
    intro h
    have d := Nat.dvd_sub deleted h
    have eq : b+i*m-(a+i*m)=b-a := by omega
    exact keepLeft (eq ▸ d)
  have qc : ¬ q ∣ c+i*m := by
    intro h
    have d := Nat.dvd_sub h deleted
    have eq : c+i*m-(b+i*m)=c-b := by omega
    exact keepRight (eq ▸ d)
  have ma : m.Coprime (a+i*m) := by
    simpa only [Nat.Coprime,Nat.gcd_add_mul_right_right] using left.2.2.1
  have mc : m.Coprime (c+i*m) := by
    simpa only [Nat.Coprime,Nat.gcd_add_mul_right_right] using right.2.2.2.1
  have bound := Nat.mul_le_mul_right m (show i+1 ≤ q by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm q m] at bound
  refine ⟨by omega,by omega,ma.mul_left (unit _ qa),mc.mul_left (unit _ qc),?_⟩
  intro z low high hz
  have block := joined_nonunit_run left right two deleted
  have stop := block (z-(a+i*m)) (by omega) (by omega)
  have eq : a+i*m+(z-(a+i*m))=z := by omega
  exact stop (eq.symm ▸ hz)

#print axioms joined_nonunit_run
#print axioms joined_ordinary_gap

end W388GapPersistence
