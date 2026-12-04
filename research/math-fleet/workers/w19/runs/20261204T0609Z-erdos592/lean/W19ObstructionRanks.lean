/- SPDX-License-Identifier: Apache-2.0
Any well-founded obstruction to the first limit arrow has arbitrarily
large ordinal heights already at states of exact rank ω in late rows.
-/
import W19FiniteObstructions
import Mathlib.SetTheory.Ordinal.Rank
namespace W19ObstructionRanks
open Ordinal Set W19OmegaRows W19ObstructionChain
noncomputable section

def orderRank {g : SimpleGraph Carrier} (wf : WellFounded (Extends (g := g))) (s : Stage g) : Ordinal :=
  (wf.apply s).rank

theorem decreases {g : SimpleGraph Carrier} (wf : WellFounded (Extends (g := g)))
    {u v : Stage g} (h : Extends u v) : orderRank wf u < orderRank wf v :=
  Acc.rank_lt_of_rel (wf.apply v) h

theorem late_high (g : SimpleGraph Carrier)
    (rows : ∀ x y, height x = height y → ¬g.Adj x y)
    (no : ¬∃ S : Set Carrier, g.IsIndepSet S ∧ typeLT S = target) (k lo : ℕ) :
    ∃ r ≥ lo, ∃ s : Stage g, typeLT s.points = ω ∧
      (∀ x ∈ s.points, height x = r) ∧
      (k : Ordinal) ≤ orderRank ((obstruction g).mpr no) s := by
  let wf := (obstruction g).mpr no
  obtain ⟨r,hr,s,exactType,chain⟩ := W19FiniteObstructions.arbitrarily_late g rows k lo
  let atIndex (i : ℕ) (hi : i ≤ k) : Stage g := s ⟨i,Nat.lt_succ_of_le hi⟩
  have bound (j : ℕ) (hj : j ≤ k) :
      (j : Ordinal) ≤ orderRank wf (atIndex (k-j) (Nat.sub_le _ _)) := by
    induction j with
    | zero => exact zero_le
    | succ j ih =>
      have less : k-(j+1) < k-j := by omega
      have step := decreases wf (chain
        ⟨k-(j+1),Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
        ⟨k-j,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ less).1
      exact Order.succ_le_of_lt ((ih (by omega)).trans_lt step)
  let z : Fin (k+1) := ⟨0,Nat.zero_lt_succ _⟩
  refine ⟨r,hr,s z,?_,(exactType z).2.2,?_⟩
  · simpa [z,rank] using (exactType z).2.1
  · simpa [z,atIndex,wf] using bound k (le_refl k)
end
end W19ObstructionRanks
