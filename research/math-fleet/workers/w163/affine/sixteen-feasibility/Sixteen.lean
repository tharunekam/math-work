import Lean

namespace W163.Sixteen

theorem noFlatOccupancy (a b p q d f : Nat)
    (hu : a+b+2*(q+d) ≤ 4)
    (hv : a+b+2*(p+d) ≤ 4)
    (hf : f ≤ 1)
    (ho : a+3*b+2*(p+q+d)+4*f=16) :
    a=0 ∧ b=4 ∧ p=0 ∧ q=0 ∧ d=0 ∧ f=1 := by
  omega

theorem fourOdd (a b c d : Nat)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2)
    (hpa : a % 2 = 1) (hpb : b % 2 = 1)
    (hpc : c % 2 = 1) (hpd : d % 2 = 1) :
    a=1 ∧ b=1 ∧ c=1 ∧ d=1 := by
  omega

theorem parallelEqual (a b c d e : Bool) :
    ((a ^^ b) ^^ e = (c ^^ d) ^^ e) → b=d → a=c := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem fourTranslate (a b c d k : Bool) :
    (((a ^^ k) ^^ (b ^^ k)) ^^ ((c ^^ k) ^^ (d ^^ k))) =
      ((a ^^ b) ^^ (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases k <;> decide

theorem annihilate (x y : Bool) :
    ∃ a b : Bool, (a=true ∨ b=true) ∧ ((a && x) ^^ (b && y))=false := by
  cases x <;> cases y
  · exact ⟨true, false, Or.inl rfl, rfl⟩
  · exact ⟨true, false, Or.inl rfl, rfl⟩
  · exact ⟨false, true, Or.inr rfl, rfl⟩
  · exact ⟨true, true, Or.inl rfl, rfl⟩

#print axioms noFlatOccupancy
#print axioms fourOdd
#print axioms parallelEqual
#print axioms fourTranslate
#print axioms annihilate

end W163.Sixteen
