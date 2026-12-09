prelude
import Support26407BCDEBeyondFloor
import Support26407BCDEBeyond925R01
import Support26407BCDEBeyond925R02
import Support26407BCDEBeyond925R03
import Support26407BCDEBeyond925R04
import Support26407BCDEBeyond925R05
import Support26407BCDEBeyond925R06
import Support26407BCDEBeyond925R07
import Support26407BCDEBeyond925R08
import Support26407BCDEBeyond925R09
import Support26407BCDEBeyond925R10

namespace Support26407BCDEBeyond925RForcing
open Support26407PredecessorForcing Support26407BCDEBeyondFloor

/-- On the 34-prime core, the ordinary prime 225618225631 forces its next supplier 451236451261. -/
theorem force451236451261 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (base : core ⊆ V) (hr : 225618225631 ∈ V) : 451236451261 ∈ V := by
  apply Classical.byContradiction
  intro hn451236451261
  by_cases h370378118731 : 370378118731 ∈ V
  ·
    by_cases h740756237461 : 740756237461 ∈ V
    ·
      by_cases h1481512583167 : 1481512583167 ∈ V
      ·
        by_cases h1804423130623 : 1804423130623 ∈ V
        ·
          by_cases h4541118036991 : 4541118036991 ∈ V
          ·
            apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R01.checked h.distinct
              (by decide +kernel) (add_known (add_known (add_known (add_known (add_known (add_known base hr) h370378118731) h740756237461) h1481512583167) h1804423130623) h4541118036991) _ h.binaryFloor h.otherFloor h.ordinary
              h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
            intro z hz
            exact (List.not_mem_nil hz).elim
          ·
            apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R02.checked h.distinct
              (by decide +kernel) (add_known (add_known (add_known (add_known (add_known base hr) h370378118731) h740756237461) h1481512583167) h1804423130623) _ h.binaryFloor h.otherFloor h.ordinary
              h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
            intro z hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            subst z
            exact h4541118036991
        ·
          apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R03.checked h.distinct
            (by decide +kernel) (add_known (add_known (add_known (add_known base hr) h370378118731) h740756237461) h1481512583167) _ h.binaryFloor h.otherFloor h.ordinary
            h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hn451236451261
          · exact h1804423130623
      ·
        by_cases h1804423130623 : 1804423130623 ∈ V
        ·
          apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R04.checked h.distinct
            (by decide +kernel) (add_known (add_known (add_known (add_known base hr) h370378118731) h740756237461) h1804423130623) _ h.binaryFloor h.otherFloor h.ordinary
            h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hn451236451261
          · exact h1481512583167
        ·
          apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R05.checked h.distinct
            (by decide +kernel) (add_known (add_known (add_known base hr) h370378118731) h740756237461) _ h.binaryFloor h.otherFloor h.ordinary
            h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
          intro z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact hn451236451261
          · exact h1481512583167
          · exact h1804423130623
    ·
      by_cases h1481512583167 : 1481512583167 ∈ V
      ·
        apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R06.checked h.distinct
          (by decide +kernel) (add_known (add_known (add_known base hr) h370378118731) h1481512583167) _ h.binaryFloor h.otherFloor h.ordinary
          h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hn451236451261
        · exact h740756237461
      ·
        apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R07.checked h.distinct
          (by decide +kernel) (add_known (add_known base hr) h370378118731) _ h.binaryFloor h.otherFloor h.ordinary
          h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hn451236451261
        · exact h740756237461
        · exact h1481512583167
  ·
    by_cases h1481512583167 : 1481512583167 ∈ V
    ·
      by_cases h1804423130623 : 1804423130623 ∈ V
      ·
        apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R08.checked h.distinct
          (by decide +kernel) (add_known (add_known (add_known base hr) h1481512583167) h1804423130623) _ h.binaryFloor h.otherFloor h.ordinary
          h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact h370378118731
        · exact hn451236451261
      ·
        apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R09.checked h.distinct
          (by decide +kernel) (add_known (add_known base hr) h1481512583167) _ h.binaryFloor h.otherFloor h.ordinary
          h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact h370378118731
        · exact hn451236451261
        · exact h1804423130623
    ·
      apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925R10.checked h.distinct
        (by decide +kernel) (add_known base hr) _ h.binaryFloor h.otherFloor h.ordinary
        h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact h370378118731
      · exact hn451236451261
      · exact h1481512583167

#print axioms force451236451261
end Support26407BCDEBeyond925RForcing
