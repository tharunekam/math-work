import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1
import Mathlib

namespace Erdos64C8

open SimpleGraph

def OrderCase (lo hi : ℕ) : Prop :=
  ∀ (W : Type) (G : SimpleGraph W) [Fintype W] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 4) → ¬ cycleGraph 4 ⊑ G →
    lo ≤ Fintype.card W → Fintype.card W ≤ hi → cycleGraph 8 ⊑ G

theorem combine (small : OrderCase 13 14) (remaining : OrderCase 15 20) :
    OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := by
  intro W G _ _ connected regular noFour lower upper
  by_cases h : Fintype.card W ≤ 14
  · exact small W G connected regular noFour lower h
  · exact remaining W G connected regular noFour (by omega) upper

end Erdos64C8
