/- SPDX-License-Identifier: Apache-2.0
The independent late-family local quota restrictions on genuinely live
choices, including the actual past of the other, idle, pair endpoint.
No deterministic Architect strategy and no future Builder values are assumed.
-/
import W19LateControlDigits
import W19RecordedChoice
import W19LiveCursorTail
namespace W19LateBranchRules
open W19PlainFinish W19PlainFinish.Script W19MarkedCuts W19ShapeCodec W19RecordedChoice
  W19LateControlDigits W19MarkedTape W19PredictedHeader W19LateTailReplay W19LiveCursorTail
  W19RememberedPlay W19ClockTraps

abbrev Pay (A B : Type) := Option ((List ℕ × A) × (List ℕ × B) × Bool) → Prop

def Promised {A B : Type} (P : Pay A B) (K : ℕ) : Prop :=
  ∀ ls x rs y b, P (some ((ls,x),(rs,y),b)) →
    ∃ k, K≤k ∧ ls=leftDigits k ∧ rs=rightDigits k

/-- Revealing the right final digit for the first time cannot invent a
later k; a successful branch really supplies it. The left past is
arbitrary and only has to be a real partially recorded owner history. -/
theorem right_reveals {A B : Type} (P : Pay A B) (K : ℕ) (hP : Promised P K)
    (bad : ¬ P none) (f : ℕ → ℕ) (p : Script A) (q : Script B)
    (leftPast : List ℕ) (m floor : ℕ) (win : PairTurn f P false
      (markCounts p leftPast) (markCounts q ([2,0,1,0]++[m])) floor) :
    ∃ k lmore, K≤k ∧ m=k+5 ∧ leftPast++lmore=leftDigits k := by
  obtain ⟨⟨ls,x⟩,y,b,l,r,_,h,hl,_,_,_⟩ := rightChoiceWitness f P bad
    (markCounts p leftPast) q [2,0,1,0] m floor win
  obtain ⟨k,lo,hx,hy⟩ := hP _ _ _ _ _ h
  have his := (readCountHistory p leftPast hl).2
  exact ⟨k,l.filterMap countEvent,lo,right_at_last hy,his.symm.trans hx⟩

/-- The left final digit is selected only after the right final digit
was committed. Both surviving endpoint histories share the same k,
including if the other owner's unseen moves are completely unrestricted. -/
theorem left_matches_right {A B : Type} (P : Pay A B) (K : ℕ) (hP : Promised P K)
    (bad : ¬ P none) (f : ℕ → ℕ) (p : Script A) (q : Script B)
    (n m floor : ℕ) (win : PairTurn f P true
      (markCounts p ([2,1,3,1,1,0]++[n])) (markCounts q ([2,0,1,0]++[m])) floor) :
    ∃ k, K≤k ∧ n=k+1 ∧ m=k+5 ∧ m=n+4 := by
  obtain ⟨x,⟨rs,y⟩,b,l,r,_,h,_,hr,_,_⟩ := leftChoiceWitness f P bad p
    (markCounts q ([2,0,1,0]++[m])) [2,1,3,1,1,0] n floor win
  obtain ⟨k,lo,hx,hy⟩ := hP _ _ _ _ _ h
  have his := (readCountHistory q ([2,0,1,0]++[m]) hr).2
  have right' : [2,0,1,0]++m::(r.filterMap countEvent)=rightDigits k := by
    simpa only [List.append_assoc,List.singleton_append] using his.symm.trans hy
  have hn := left_at_last hx
  have hm := right_at_last right'
  exact ⟨k,lo,hn,hm,by omega⟩

/-- After the final branch opens, a tape has no further Architect move.
Returning its own historical digits is merely a per-view endpoint label;
all future Builder moves and their branch-dependent data remain live. -/
theorem recordedTape {A : Type} {w : List HeaderReader} (t : Tape A w) (side : Bool)
    (hist : List ℕ) : markCounts (view t side) hist=sMap (Prod.mk hist) (view t side) := by
  induction t with
  | done => rfl
  | plain _ ih => exact congrArg Script.builder (funext ih)
  | mark r next ih =>
    apply congrArg Script.builder
    funext x
    cases r.reads side <;> simp [cutIf,markCounts,sMap,ih x]

theorem recordedCursor {A : Type} (i : Input A) (side : Bool) (past : List ℕ) :
    markCounts (script i side) past=sMap (Prod.mk past) (script i side) := by
  obtain ⟨t,hf,hs⟩ := extract i
  cases side
  · rw [← hf]
    exact recordedTape t false past
  · rw [← hs]
    exact recordedTape t true past

/-- The actual winning residuals may retain six different complete
Architect histories. Only the physical vertices are shared at the end. -/
theorem recordedReplay {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Pay A B) (Q : Pay A C) (R : Pay B C)
    (bp : ¬P none) (bq : ¬Q none) (br : ¬R none)
    (al ar bl br' cl cr : List ℕ) (u v r : ℕ) (x : Input A) (y : Input B) (z : Input C)
    (hx : x.retained.map Prod.fst=row v u) (hy : y.retained.map Prod.fst=row r u)
    (hz : z.retained.map Prod.fst=row r v) (s : Clocks) (floor : ℕ)
    (hp : PairTurn f P false (markCounts (script x false) al) (markCounts (script y false) bl) s.ab)
    (hq : PairTurn f Q false (markCounts (script x true) ar) (markCounts (script z false) cl) s.ac)
    (hr : PairTurn f R false (markCounts (script y true) br') (markCounts (script z true) cr) s.bc) :
    ∃ a b c side, P (some ((al,a),(bl,b),side)) ∧ Q (some ((ar,a),(cl,c),true)) ∧
      R (some ((br',b),(cr,c),true)) := by
  simp only [recordedCursor] at hp hq hr
  exact labelled f hf P Q R bp bq br (Prod.mk al) (Prod.mk ar) (Prod.mk bl) (Prod.mk br')
    (Prod.mk cl) (Prod.mk cr) u v r x y z hx hy hz s floor hp hq hr

end W19LateBranchRules
