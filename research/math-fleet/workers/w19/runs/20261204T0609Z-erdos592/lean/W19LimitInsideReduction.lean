/- SPDX-License-Identifier: Apache-2.0
A putative first-limit countergraph forces genuine inside edges whose
two independently selected physical dimensions lie on any prescribed reservoir.
-/
import W19LimitBuilderCase
import W19MixedOutsideTriangle
import W19SplitTracePrefix
namespace W19LimitInsideReduction
open Set Ordinal W19OmegaRows W19LimitStagePairs W19OutsideGraph W19MarkedCuts W19WeaveTokens
  W19LateBranchRules W19ControlShape W19PlainFinish W19CursorTransfer W19SplitTracePrefix
noncomputable section

theorem firstTwo {a b : ℕ} {l r s : List Event} {side : Bool}
    (w : Weave true (.builder a::l) (.builder b::r) s side) :
    ∃ rest,s=.builder a::rest ∧ b∈rest.filterMap Event.number := by
  cases w with
  | leftMove _ next =>
    refine ⟨_,rfl,next.localNumbers.2.subset ?_⟩
    exact List.mem_cons_self

structure PhysicalEdge (G : SimpleGraph Carrier) (f : ℕ → ℕ) (floor : ℕ) where
  d : ℕ
  e : ℕ
  x : Value (d+1)
  y : Value (e+1)
  left : List Event
  right : List Event
  moves : List Event
  xRead : Reads (root d) left x
  yRead : Reads (root e) right y
  woven : Weave true (.builder d::left) (.builder e::right) moves true
  sorted : (floor::moves.filterMap Event.number).Pairwise (·<·)
  onClock : ∀ n∈moves.filterMap Event.number,n∈Set.range f
  height_order : floor<d ∧ d<e
  edge : G.Adj (pack d x) (pack e y)

theorem physical (G : SimpleGraph Carrier) (f : ℕ → ℕ) (floor : ℕ)
    (win : PairTurn f (wins G id true) true rootChoice rootChoice floor) :
    Nonempty (PhysicalEdge G f floor) := by
  obtain ⟨z,s,good,fo,clock⟩ := finish f (W19LimitBuilderCase.game floor) (wins G id true) win
  rcases z with _|⟨x,y,b⟩
  · exact good.1.elim
  have dir : b=true := good.2
  subst b
  obtain ⟨plays,ord⟩ := unwrap _ floor fo
  obtain ⟨l,r,rx,ry,w⟩ := readInterleave _ _ plays
  obtain ⟨d,l',v,rfl,rfl,xrd⟩ := rootRead rx
  obtain ⟨e,r',u,rfl,rfl,yrd⟩ := rootRead ry
  obtain ⟨rest,rfl,ey⟩ := firstTwo w
  have hh : (floor::d::rest.filterMap Event.number).Pairwise (·<·) := ord
  have hi := List.pairwise_cons.mp hh
  exact ⟨⟨d,e,v,u,l',r',_,xrd,yrd,w,ord,clock,⟨hi.1 _ List.mem_cons_self,(List.pairwise_cons.mp hi.2).1 _ ey⟩,good.1⟩⟩

def Inside (G : SimpleGraph Carrier) (H : Set ℕ) (floor : ℕ) : Prop :=
  ∃ f : ℕ → ℕ,StrictMono f ∧ Set.range f⊆H ∧
    PairTurn f (wins G id true) true rootChoice rootChoice floor ∧
    Nonempty (PhysicalEdge G f floor)

theorem failure_iff :
    ¬OrdinalCardinalRamsey target target 3 ↔ ∃ G : SimpleGraph Carrier,
      G.CliqueFree 3 ∧ (∀ x y,height x=height y → ¬G.Adj x y) ∧
      (¬∃ S : Set Carrier,G.IsIndepSet S ∧ typeLT S=target) ∧
      ∀ H : Set ℕ,H.Infinite → ∀ floor : ℕ,Inside G H floor := by
  rw [W19LimitBuilderCase.failure_iff]
  constructor
  · rintro ⟨G,free,rows,no,force⟩
    refine ⟨G,free,rows,no,?_⟩
    intro H inf floor
    obtain ⟨f,hf,sub,b,w⟩ := force H inf floor
    cases b with
    | false => exact (W19MixedOutsideTriangle.outsideExclusion G free f hf floor w).elim
    | true => exact ⟨f,hf,sub,w,physical G f floor w⟩
  · rintro ⟨G,free,rows,no,force⟩
    refine ⟨G,free,rows,no,?_⟩
    intro H inf floor
    obtain ⟨f,hf,sub,w,_⟩ := force H inf floor
    exact ⟨f,hf,sub,true,w⟩

end
end W19LimitInsideReduction
