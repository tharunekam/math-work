import SixBankCore
import SixPhysical
import PatternRestriction

namespace Erdos132.SixPacking.Bank
open Erdos132.ReflectedPattern (Certificate)
open Erdos132.PatternRestriction (Realizable)

theorem observed_hues {n word : Nat} (h : observes n word = true) :
    ∀ hue : Fin 6, ∃ i j : Fin n, i < j ∧ Physical.label word i j = hue := by
  intro hue
  have slot := List.all_eq_true.mp h hue.val (List.mem_range.mpr hue.isLt)
  obtain ⟨i,hi,rest⟩ := List.any_eq_true.mp slot
  obtain ⟨j,hj,found⟩ := List.any_eq_true.mp rest
  have pair := of_decide_eq_true found
  refine ⟨⟨i,List.mem_range.mp hi⟩,⟨j,List.mem_range.mp hj⟩,pair.1,Fin.ext ?_⟩
  exact pair.2

/-- One checked finite list proves impossibility for every listed colour word at once. -/
theorem excludes_mem {n : Nat} [NeZero n] {rows : List Certificate}
    (ok : pageChecked n rows = true) (s : Certificate) (hs : s ∈ rows) :
    ¬Realizable (Physical.label (n:=n) (k:=6) s.word) := by
  obtain ⟨valid,seen⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s hs)
  rintro ⟨p,x,hp,hx,matches⟩
  exact Physical.excludes_realization s valid p hp x hx matches (observed_hues seen)

end Erdos132.SixPacking.Bank
#print axioms Erdos132.SixPacking.Bank.observed_hues
#print axioms Erdos132.SixPacking.Bank.excludes_mem
