/- SPDX-License-Identifier: Apache-2.0
Every inside trace with two, three or four left cuts belongs to the finite
physical word cover. Only actual accepted root traces matter for the bound.
-/
import W19SmallTableLookup
import W19ActualCutBalance
namespace W19BoundedInsideTrace
open W19MarkedCuts W19WeaveTokens W19PhysicalRecordTable W19SmallTableLookup
  W19CertifiedCover W19ActualTraceCover W19ShapeCodec W19LateBranchRules
  W19FamilyReduction W19PlainFinish W19GlobalTurns W19CursorTransfer
theorem covered {floor : ℕ} (t : Trace floor) (side : t.side=true)
    (low : 2≤t.leftEvents.count .cut) (high : t.leftEvents.count .cut≤4) :
    ∃ e ∈ allEntries, Covers e t.label := by
  have sorted : (0::t.allEvents.filterMap Event.number).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨ll,rr⟩ := t.woven.localNumbers
  obtain ⟨l,pl,dl,cl⟩ := actual t.leftRead (sorted.sublist (ll.cons_cons 0))
  obtain ⟨r,pr,dr,cr⟩ := actual t.rightRead (sorted.sublist (rr.cons_cons 0))
  have ord := W19ActualCutBalance.inside t side
  obtain ⟨e,he,hl,hr⟩ := contains pl pr (low.trans_eq cl) (cl.ge.trans high) (by omega)
  exact ⟨e,he,dl.trans hl.symm,dr.trans hr.symm⟩

theorem triangle (P : Pay V V) (bad : ¬P none) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : RootWin f P floor)
    (counts : ∀ t : Trace floor,P t.label →
      t.side=true ∧ 2≤t.leftEvents.count .cut ∧ t.leftEvents.count .cut≤4) : Triangle P := by
  apply W19ActualTraceCover.triangle allEntries checked P bad f hf floor win
  intro t ht
  obtain ⟨side,l,h⟩ := counts t ht
  exact covered t side l h
end W19BoundedInsideTrace
