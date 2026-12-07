import ReflectedBankCore
import ReflectedGramSoundness
import PatternRestriction

namespace Erdos132.ReflectedBank
open Erdos132.ReflectedPattern Erdos132.PatternRestriction

theorem no_realization {n k : Nat} [NeZero n] [NeZero k] (hk : k ≤ 8)
    {bank : List Certificate} (good : verified n k bank = true)
    {s : Certificate} (member : s ∈ bank) :
    ¬ Realizable (colour s.word : Fin n → Fin n → Fin k) := by
  rintro ⟨p,x,hp,hx,edge⟩
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good s member)
  exact excludes_realization hk s both.1 p hp x hx edge (of_decide_eq_true both.2)

end Erdos132.ReflectedBank
#print axioms Erdos132.ReflectedBank.no_realization
