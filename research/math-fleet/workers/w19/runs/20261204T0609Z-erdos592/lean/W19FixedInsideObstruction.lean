/- SPDX-License-Identifier: Apache-2.0
A winning exact record for an inside triangle-free payoff fixes the cut
counts on every accepted physical trace. Those counts are at least five
and four and the complete event-word language of the record is empty.
-/
import W19RecordMass
import W19InsideFiveCuts
namespace W19FixedInsideObstruction
open W19LateBranchRules W19FamilyReduction W19ActualTraceCover W19FixedOrEscaping W19GlobalTurns
  W19ExactWord W19PhysicalRecordTable W19CursorTransfer W19RecordMass

theorem fixed_counts {floor : ℕ} (t : Trace floor) {k : Key} {P : Pay V V}
    (h : fixed k P t.label) :
    k.1.sum=t.leftEvents.count .cut ∧ k.2.sum=t.rightEvents.count .cut := by
  obtain ⟨l,r⟩ := trace_sums t
  rw [h.2] at l r
  exact ⟨l,r⟩

theorem obstruction (P : Pay V V) (bad : ¬P none) (noTriangle : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : Key) (w : RootWin f (fixed k P) floor)
    (inside : ∀ t : Trace floor,P t.label → t.side=true) :
    5≤k.1.sum ∧ k.1.sum=k.2.sum+1 ∧
      (∃ t : Trace floor,P t.label ∧ record t.label=k) ∧
      ∀ word,accepts k.1 k.2 word=false := by
  obtain ⟨t,ht⟩ := witness (fixed k P) (fun e => bad e.1) f floor w
  obtain ⟨left,right⟩ := fixed_counts t ht
  have balance := W19ActualCutBalance.inside t (inside t ht.1)
  have large : ¬ k.1.sum≤4 := by
    intro small
    have tri := W19InsideFiveCuts.triangle (fixed k P) (fun e => bad e.1) f hf floor w (by
      intro tr ok
      exact ⟨inside tr ok.1,(fixed_counts tr ok).1 ▸ small⟩)
    obtain ⟨a,b,c,l,r,l',r',l'',r'',s,h1,h2,h3⟩ := tri
    exact noTriangle ⟨a,b,c,l,r,l',r',l'',r'',s,h1.1,h2.1,h3.1⟩
  exact ⟨by omega,by omega,⟨t,ht⟩,fixed_has_no_word P bad noTriangle f hf floor k w⟩

end W19FixedInsideObstruction
