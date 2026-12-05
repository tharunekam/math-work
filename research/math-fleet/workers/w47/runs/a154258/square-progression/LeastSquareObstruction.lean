module
public import AllSquareRanges
public import SquarePrimeData
public import Obstruction966
public import SquareFibModel
public import CoreMathlib

@[expose] public section
namespace A154258.SquareProgression
open A154258.FiftyCore

def SquareRepresented (m r : Nat) : Prop :=
  ∃ p t : Nat, p.Prime ∧ 2 ≤ t ∧ (p+Nat.fib t^2)%m=r

theorem every_smaller_class {m r : Nat} (small : m<966) (hr : r<m) :
    ∃ p t : Nat, p.Prime ∧ p≤16381 ∧ 2≤t ∧ t≤72 ∧ (p+Nat.fib t^2)%m=r := by
  obtain ⟨p,t,mark,ht,ht',he⟩ := fromCheck hr (covered_below966 (by omega) small)
  exact ⟨p,t,(Bits.Core.prime_iff_unit_factors p).2 ⟨(marks_small mark).1,
    marks_factorization mark⟩,(marks_small mark).2,ht,ht',by simpa only [fib_model, Bits.Core.fibPair_eq] using he⟩

theorem impossible_of_profile {r : Nat} (prof : ∀ i : Fin 48, atIndex r i.val = true) :
    ¬ SquareRepresented 966 r := by
  rintro ⟨p,t,pr,_,h⟩
  obtain ⟨q,large,differs,ne⟩ := obstruction966 (p:=p) (t:=t) prof (by simpa only [fib_model, Bits.Core.fibPair_eq] using h)
  rcases (Nat.prime_def.mp pr).2 q differs with h | h
  · omega
  · exact ne h

theorem five_classes :
    ¬ SquareRepresented 966 142 ∧ ¬ SquareRepresented 966 427 ∧
    ¬ SquareRepresented 966 667 ∧ ¬ SquareRepresented 966 855 ∧
    ¬ SquareRepresented 966 952 :=
  ⟨impossible_of_profile profile142,impossible_of_profile profile427,
    impossible_of_profile profile667,impossible_of_profile profile855,
    impossible_of_profile profile952⟩

theorem least_obstruction :
    IsLeast {m : Nat | ∃ r<m, ¬ SquareRepresented m r} 966 := by
  constructor
  · exact ⟨142,by decide,five_classes.1⟩
  · intro m hm
    obtain ⟨r,hr,no⟩ := hm
    by_cases h : 966≤m
    · exact h
    · obtain ⟨p,t,pr,_,lo,_,equation⟩ := every_smaller_class (by omega) hr
      exact (no ⟨p,t,pr,lo,equation⟩).elim

end A154258.SquareProgression
#print axioms A154258.SquareProgression.every_smaller_class
#print axioms A154258.SquareProgression.five_classes
#print axioms A154258.SquareProgression.least_obstruction
