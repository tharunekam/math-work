import FiveBank5Part0
import FiveBank5Part1
import FiveBank5Part2
import FiveBank5Part3
import FiveBank5Part4
import FiveBank5Part5
import FiveBank5Part6
import FiveBank7Part0
import FiveBank7Part1
import FiveBank7Part2
import FiveBank7Part3
import FiveBank7Part4
import FiveBank7Part5
import ReflectedBankSoundness

namespace Erdos132.ReflectedBank.SignedFive
open Erdos132.ReflectedPattern Erdos132.PatternRestriction

def bank5 : List Certificate := FiveBank5Part0.bank ++ FiveBank5Part1.bank ++ FiveBank5Part2.bank ++ FiveBank5Part3.bank ++ FiveBank5Part4.bank ++ FiveBank5Part5.bank ++ FiveBank5Part6.bank

theorem verified5 : verified 5 5 bank5 = true := by
  simp only [verified,bank5,List.all_append,Bool.and_eq_true_iff]
  exact ⟨FiveBank5Part0.accepted,FiveBank5Part1.accepted,FiveBank5Part2.accepted,FiveBank5Part3.accepted,FiveBank5Part4.accepted,FiveBank5Part5.accepted,FiveBank5Part6.accepted⟩

theorem no_model5 {s : Certificate} (mem : s ∈ bank5) :
    ¬ Realizable (colour s.word : Fin 5 → Fin 5 → Fin 5) :=
  no_realization (by decide) verified5 mem

def bank7 : List Certificate := FiveBank7Part0.bank ++ FiveBank7Part1.bank ++ FiveBank7Part2.bank ++ FiveBank7Part3.bank ++ FiveBank7Part4.bank ++ FiveBank7Part5.bank

theorem verified7 : verified 7 5 bank7 = true := by
  simp only [verified,bank7,List.all_append,Bool.and_eq_true_iff]
  exact ⟨FiveBank7Part0.accepted,FiveBank7Part1.accepted,FiveBank7Part2.accepted,FiveBank7Part3.accepted,FiveBank7Part4.accepted,FiveBank7Part5.accepted⟩

theorem no_model7 {s : Certificate} (mem : s ∈ bank7) :
    ¬ Realizable (colour s.word : Fin 7 → Fin 7 → Fin 5) :=
  no_realization (by decide) verified7 mem

end Erdos132.ReflectedBank.SignedFive
#print axioms Erdos132.ReflectedBank.SignedFive.no_model5
#print axioms Erdos132.ReflectedBank.SignedFive.no_model7
