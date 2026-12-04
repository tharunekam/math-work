/- SPDX-License-Identifier: Apache-2.0
The first limit carrier has one full-order staged family of spaced mixed
finite-height plays. This gives an independent full-order set from a
negative game outcome after normalizing the graph's equal-height rows.
-/
import W19LimitConeRules
import W19LimitInitialBudget
import W19WovenFloor
import W19ReducedRootDichotomy

namespace W19LimitBuilderCase
open Ordinal Set W19OmegaRows W19LimitStagePairs W19LimitStageFrontier W19LimitConeRules
  W19MarkedCuts W19WeaveTokens W19SparseBuilderLoss W19OutsideGraph W19PlainFinish
  W19OrderedFrontierCones W19WovenFloor W19LateBranchRules
noncomputable section

theorem full_type {g : ℕ → ℕ} (hg : StrictMono g) : typeLT (family g)=target := by
  apply le_antisymm ((Ordinal.type_set_le _).trans_eq carrier_type)
  apply W19LimitInitialBudget.cofinal hg
  intro k
  let i := Nat.pair 0 k+1
  obtain ⟨_,_,parsed,fin⟩ := W19LimitInitialBudget.initial_child hg k
  have live : budget g (W19LimitInitialBudget.initialFrontier g k) (cone g i) :=
    ⟨i,parsed,branchEnd g fin,rfl⟩
  exact (cone_lower (rules hg) _ _ live).trans (inclusion_bound (subset g i))

theorem family_at_floor (g : ℕ → ℕ) (hg : StrictMono g) (floor : ℕ) :
    ∃ S : Set Carrier,typeLT S=target ∧ ∀ x∈S,∀ y∈S,height x<height y →
      ∃ l r s side,Reads rootChoice l x ∧ Reads rootChoice r y ∧ Weave true l r s side ∧
        (floor::s.filterMap Event.number).Pairwise (·<·) ∧ Spaced g [] s := by
  let h (k : ℕ) := k+(floor+1)
  have hh : StrictMono h := fun _ _ lt => Nat.add_lt_add_right lt _
  refine ⟨family (g∘h),full_type (hg.comp hh),?_⟩
  intro x hx y hy lt
  obtain ⟨l,r,s,b,rx,ry,w,clock,sp⟩ := weave (hg.comp hh) hx hy lt
  refine ⟨l,r,s,b,rx,ry,w,List.pairwise_cons.mpr ⟨?_,(List.pairwise_cons.mp clock).2⟩,
    reindex (g:=g) (h:=h) hh s [] sp⟩
  intro n hn
  obtain ⟨k,rfl⟩ := numbers_in_range s [] sp n hn
  exact (show floor<k+(floor+1) by omega).trans_le (hg.id_le _)

def game (floor : ℕ) := increasing (rootChoice.interleave rootChoice) floor

theorem independent (G : SimpleGraph Carrier)
    (rows : ∀ x y,height x=height y → ¬G.Adj x y) {f : ℕ → ℕ} (hf : StrictMono f)
    (floor : ℕ) (neg : ((game floor).score (edge G id)).outcome f false) :
    ∃ S : Set Carrier,G.IsIndepSet S ∧ typeLT S=target := by
  obtain ⟨h,hh,avoid⟩ := W19SpacedPhysicalLoss.nonedges rootChoice rootChoice (edge G id) f floor neg
  obtain ⟨S,full,all⟩ := family_at_floor (f∘h) (hf.comp hh) floor
  refine ⟨S,?_,full⟩
  have cross {x y : Carrier} (hx : x∈S) (hy : y∈S) (lt : height x<height y) : ¬G.Adj x y := by
    obtain ⟨l,r,s,b,rx,ry,ww,clock,space⟩ := all x hx y hy lt
    exact avoid l r s x y b rx ry ww clock space
  intro x hx y hy _
  rcases lt_trichotomy (height x) (height y) with lt|same|gt
  · exact cross hx hy lt
  · exact rows x y same
  · exact fun adj => cross hy hx gt adj.symm

theorem forced (G : SimpleGraph Carrier)
    (rows : ∀ x y,height x=height y → ¬G.Adj x y)
    (noCopy : ¬∃ S : Set Carrier,G.IsIndepSet S ∧ typeLT S=target)
    (H : Set ℕ) (inf : H.Infinite) (floor : ℕ) :
    ∃ f : ℕ → ℕ,StrictMono f ∧ Set.range f⊆H ∧
      ∃ b : Bool,PairTurn f (wins G id b) true rootChoice rootChoice floor := by
  classical
  let h := Nat.nth (·∈H)
  have hh : StrictMono h := Nat.nth_strictMono inf
  let t := game floor
  let q := (t.reindex h).score (edge G id)
  obtain ⟨f,hf,pos,neg⟩ := q.realize
  by_cases v : q.value
  · have w := (W19ReducedRootDichotomy.reindex t _ h f true).mp (pos v)
    obtain ⟨k,hk,b,wb⟩ := W19FamilyReduction.chooseLabel t (edge G id) W19OutsideGraph.direction (h∘f) w
    refine ⟨(h∘f)∘k,(hh.comp hf).comp hk,?_,b,wb⟩
    rintro _ ⟨j,rfl⟩
    exact Nat.nth_mem_of_infinite inf _
  · exact (noCopy (independent G rows (hh.comp hf) floor ((W19ReducedRootDichotomy.reindex t _ h f false).mp (neg v)))).elim

theorem failure_iff :
    ¬OrdinalCardinalRamsey target target 3 ↔ ∃ G : SimpleGraph Carrier,
      G.CliqueFree 3 ∧ (∀ x y,height x=height y → ¬G.Adj x y) ∧
      (¬∃ S : Set Carrier,G.IsIndepSet S ∧ typeLT S=target) ∧
      ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,∃ f : ℕ → ℕ,StrictMono f ∧ Set.range f⊆H ∧
        ∃ b : Bool,PairTurn f (wins G id b) true rootChoice rootChoice floor := by
  rw [ramsey_iff_distinct_rows]
  constructor
  · intro fail
    obtain ⟨G,bad⟩ := Classical.not_forall.mp fail
    obtain ⟨free,bad⟩ := Classical.not_imp.mp bad
    obtain ⟨rows,no⟩ := Classical.not_imp.mp bad
    exact ⟨G,free,rows,no,forced G rows no⟩
  · rintro ⟨G,free,rows,no,_⟩ yes
    exact no (yes G free rows)

end
end W19LimitBuilderCase
