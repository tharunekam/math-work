/- SPDX-License-Identifier: Apache-2.0 -/
import W19MixedInsideBCPromise
import W19FilterCycleExample

/-! A genuine winning, right-active inside BC game whose C-then-B
neighborhood promise is destroyed by precommitting even one B coordinate.
This applies to every strictly increasing thinning. -/
namespace W19MixedPromiseOrder
open Filter W19PlainFinish W19PlainFinish.Script W19GamePrediction W19FinishTransfer
  W19FilterCycleExample
noncomputable section

def edge (b c : ℕ) := graph.Adj (.b,b) (.a,c)
theorem edge_iff (b c : ℕ) : edge b c ↔ c<b := by
  simp [edge,graph,earlier,follows]

def plainNumber : Script ℕ := .builder fun n=>.done n
def markedNumber : Script ℕ := .builder fun n=>.cut (.done n)

def payoff : Option (ℕ×ℕ×Bool)→Prop
  | some (b,c,flag) => edge b c ∧ flag=true
  | none => False

private theorem late (f : ℕ→ℕ) (hf : StrictMono f) (n : ℕ) : ∀ᶠ i in atTop,n<f i :=
  (eventually_gt_atTop n).mono fun i hi=>hi.trans_le (hf.id_le i)

/-- The actual increasing inside BC residual can take C's coordinate first
and B's coordinate later, at any starting numerical floor. -/
theorem actual (f : ℕ→ℕ) (hf : StrictMono f) (a : ℕ) :
    PairTurn f payoff false plainNumber plainNumber a := by
  unfold PairTurn plainNumber
  simp only [Bool.false_eq_true,if_false,interleave,untilCut,finish,increasing,
    LabelledGame.score,PairGame.outcome]
  filter_upwards [late f hf a] with i hi
  simp only [if_pos hi,LabelledGame.score,PairGame.outcome]
  filter_upwards [late f hf (f i)] with n hn
  simp [LabelledGame.score,PairGame.outcome,payoff,edge_iff,hn]

/-- The optional cut models the AB decoration of the same B coordinate. -/
theorem nested (f : ℕ→ℕ) (hf : StrictMono f) :
    Keep f (fun c=>Keep f (fun b=>edge b c) markedNumber) plainNumber := by
  change ∀ᶠ i in atTop,∀ᶠ n in atTop,edge (f n) (f i)
  exact Eventually.of_forall fun i=>(late f hf (f i)).mono fun n h=>(edge_iff _ _).mpr h

/-- No single B Builder response permits continued use of the original
C-first neighborhood promise, even after arbitrarily sparse thinning. -/
theorem no_child (f : ℕ→ℕ) (hf : StrictMono f) (b : ℕ) :
    ¬Keep f (fun c=>Keep f (fun v=>edge v c) (.cut (.done b))) plainNumber := by
  change ¬∀ᶠ i in atTop,edge b (f i)
  intro h
  obtain ⟨i,hi,gt⟩ := (h.and (late f hf b)).exists
  exact (not_lt_of_ge gt.le) ((edge_iff _ _).mp hi)

theorem witness (f : ℕ→ℕ) (hf : StrictMono f) (a : ℕ) :
    graph.CliqueFree 3 ∧ PairTurn f payoff false plainNumber plainNumber a ∧
    Keep f (fun c=>Keep f (fun b=>edge b c) markedNumber) plainNumber ∧
    ∀ b,¬Keep f (fun c=>Keep f (fun v=>edge v c) (.cut (.done b))) plainNumber :=
  ⟨triangleFree,actual f hf a,nested f hf,no_child f hf⟩

/-- A on the third row makes AB require b<a and AC require a<c. Together
with c<b from BC the graph remains triangle-free. -/
def abPay : Option (ℕ×ℕ×Bool)→Prop
  | some (a,b,flag) => graph.Adj (.c,a) (.b,b) ∧ flag=true
  | none => False

def acPay (f : ℕ→ℕ) (y : Script ℕ) : Option (ℕ×ℕ×Bool)→Prop
  | some (a,c,flag) => (graph.Adj (.c,a) (.a,c) ∧ flag=true) ∧ Keep f (fun b=>edge b c) y
  | none => False

theorem ab_win (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) :
    PairTurn f abPay false markedNumber markedNumber floor := by
  unfold PairTurn markedNumber
  simp only [Bool.false_eq_true,if_false,interleave,untilCut,finish,increasing,
    LabelledGame.score,PairGame.outcome]
  filter_upwards [late f hf floor] with i hi
  simp only [if_pos hi,LabelledGame.score,PairGame.outcome]
  filter_upwards [late f hf (f i)] with n hn
  simp [LabelledGame.score,PairGame.outcome,abPay,graph,earlier,follows,hn]

theorem ac_win (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) :
    PairTurn f (acPay f markedNumber) true markedNumber plainNumber floor := by
  unfold PairTurn markedNumber plainNumber
  simp only [if_true,interleave,untilCut,finish,increasing,LabelledGame.score,PairGame.outcome]
  filter_upwards [late f hf floor] with i hi
  simp only [if_pos hi,LabelledGame.score,PairGame.outcome]
  filter_upwards [late f hf (f i)] with n hn
  simp only [if_pos hn,LabelledGame.score,PairGame.outcome,if_true,acPay,Keep]
  exact ⟨⟨Or.inl ⟨trivial,hn⟩,trivial⟩,(late f hf (f n)).mono fun k hk=>(edge_iff _ _).mpr hk⟩

/-- After any specific B coordinate the revised AC winning residual is false,
rather than merely having lost an all-endpoints unary sufficient condition. -/
theorem ac_blocked (f : ℕ→ℕ) (hf : StrictMono f) (b floor : ℕ) :
    ¬PairTurn f (acPay f (.cut (.done b))) true markedNumber plainNumber floor := by
  unfold PairTurn markedNumber plainNumber
  simp only [if_true,interleave,untilCut,finish,increasing,LabelledGame.score,PairGame.outcome]
  intro h
  obtain ⟨i,hi,fi⟩ := (h.and (late f hf floor)).exists
  simp only [if_pos fi,LabelledGame.score,PairGame.outcome] at hi
  obtain ⟨n,hn,gt⟩ := (hi.and (late f hf (max (f i) b))).exists
  have more := (le_max_left (f i) b).trans_lt gt
  have beyond := (le_max_right (f i) b).trans_lt gt
  simp only [if_pos more,LabelledGame.score,PairGame.outcome,if_true,acPay,Keep] at hn
  exact (not_lt_of_ge beyond.le) ((edge_iff _ _).mp hn.2)

/-- All three actual phase-specific pair wins coexist. No B response,
regardless of the chosen coordinate or new floor, preserves the AC game with
its updated BC neighborhood. This concerns unrestricted scheduling of residual
scripts, not reachability from the mixed ordinal root. -/
theorem three_pair_witness (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) :
    graph.CliqueFree 3 ∧ PairTurn f payoff false plainNumber plainNumber floor ∧
    PairTurn f abPay false markedNumber markedNumber floor ∧
    PairTurn f (acPay f markedNumber) true markedNumber plainNumber floor ∧
    ∀ b a,¬PairTurn f (acPay f (.cut (.done b))) true markedNumber plainNumber a :=
  ⟨triangleFree,actual f hf floor,ab_win f hf floor,ac_win f hf floor,ac_blocked f hf⟩

end
end W19MixedPromiseOrder
