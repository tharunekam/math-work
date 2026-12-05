module
prelude
public import AllSquareRanges
public import SquarePrimeData
public import Obstruction966
import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.SquareProgression
open A154258.FiftyCore

def PrimeByFactors (p : Nat) : Prop :=
  2≤p ∧ ∀ a b : Nat, a*b=p → a=1 ∨ b=1

def CoreSquareRep (m r : Nat) : Prop :=
  ∃ p t : Nat, PrimeByFactors p ∧ 2≤t ∧ (p+(fibPair t).1^2)%m=r

theorem every_small_core {m r : Nat} (hi : m<966) (hr : r<m) :
    ∃ p t : Nat, PrimeByFactors p ∧ p≤16381 ∧ 2≤t ∧ t≤72 ∧ (p+(fibPair t).1^2)%m=r := by
  obtain ⟨p,t,mark,ht,ht',he⟩ := fromCheck hr (covered_below966 (Nat.lt_of_le_of_lt (Nat.zero_le r) hr) hi)
  exact ⟨p,t,⟨(marks_small mark).1,marks_factorization mark⟩,(marks_small mark).2,ht,ht',he⟩

theorem core_impossible_of_profile {r : Nat} (prof : ∀ i : Fin 48, atIndex r i.val = true) :
    ¬ CoreSquareRep 966 r := by
  rintro ⟨p,t,hp,_,h⟩
  obtain ⟨q,hq,⟨u,eq⟩,ne⟩ := obstruction966 (p:=p) (t:=t) prof h
  rcases hp.2 q u eq.symm with e | e
  · omega
  · exact ne (by simpa only [e,Nat.mul_one] using eq.symm)

theorem five_core_classes :
    ¬ CoreSquareRep 966 142 ∧ ¬ CoreSquareRep 966 427 ∧
    ¬ CoreSquareRep 966 667 ∧ ¬ CoreSquareRep 966 855 ∧ ¬ CoreSquareRep 966 952 :=
  ⟨core_impossible_of_profile profile142,core_impossible_of_profile profile427,
    core_impossible_of_profile profile667,core_impossible_of_profile profile855,
    core_impossible_of_profile profile952⟩

theorem least_core_obstruction :
    (∃ r<966, ¬CoreSquareRep 966 r) ∧ ∀ m r : Nat, r<m → ¬CoreSquareRep m r → 966≤m := by
  refine ⟨⟨142,by decide,five_core_classes.1⟩,?_⟩
  intro m r hr no
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨p,t,prime,_,ht,_,eq⟩ := every_small_core h hr
  exact no ⟨p,t,prime,ht,eq⟩

end A154258.SquareProgression
#print axioms A154258.SquareProgression.every_small_core
#print axioms A154258.SquareProgression.five_core_classes
#print axioms A154258.SquareProgression.least_core_obstruction
