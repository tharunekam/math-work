import E19SurvivorSafety
import E19CensusFirst6
import E19SurvivorRouteSix
import E19SurvivorRank7Transition

namespace E19PrunedSevenCoverage
open E19CensusInduction E19Unordered E19SurvivorSafety

theorem covers {m : Nat} {old : List Nat} (legal : Legal (m :: old))
    (distinct : (m :: old).Nodup) (six : old.length = 6) :
    Alternative E19SurvivorRank7.bank (m :: old) := by
  have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
  have nd := (List.nodup_cons.mp distinct).2
  obtain ⟨p,hp,iso⟩ := E19CensusFirst6.covers before nd (Nat.le_of_eq six)
  rw [six] at hp
  change p ∈ E19IndexedRank6.bank.rows at hp
  exact advance E19SurvivorRouteSix.routed E19SurvivorRank7.transition
    (Or.inr ⟨p,hp,iso⟩) legal distinct

end E19PrunedSevenCoverage
#print axioms E19PrunedSevenCoverage.covers
