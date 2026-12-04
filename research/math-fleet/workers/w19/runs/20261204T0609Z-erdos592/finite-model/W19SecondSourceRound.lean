/- SPDX-License-Identifier: Apache-2.0
Four successive genuine shared cuts A,B,C,A. The initially duplicated A
position has an entirely shared typed stack, so its next pending mark
can be replayed after the other pair games have imposed unrelated
continuations. At least one of the B/C right remainders must itself
have another mandatory cut, or the actual third pair closes a triangle.
-/
import W19DiagonalOpening
namespace W19SecondSourceRound
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer
  W19PlainWingFanning W19PositiveRightQuota W19NestedFirstCut W19ControlShape W19MarkedCuts
  W19LateCursorStack W19DiagonalOpening
private theorem bindDone {A : Type} (p : Script A) : p.bind done = p := by
  induction p with
  | done => rfl
  | cut _ ih => exact congrArg cut ih
  | builder t ih => exact congrArg builder (funext ih)
  | architect t ih => exact congrArg architect (funext ih)

private theorem alignedKind (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (L R : Script (Value d) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (ar : ArchitectStep R) (a b floor : ℕ)
    (hl : L (sub d true) a) (hr : R (sub d true) b) :
    ∃ (t : Bool → Script (Value d)) (last : ℕ), floor < last ∧
      (∀ i j, Transfers f (t i) (t j)) ∧ (∀ i, Plain (t i) ∨ Mandatory (t i)) ∧ L (.cut (t false)) last ∧ R (.cut (t true)) last := by
  obtain ⟨t,last,gt,tr,kd,hp,hq⟩ := classifiedFirstJointCut f hf L R bl br al ar d done done a b floor
    (by rwa [bindDone]) (by rwa [bindDone])
  rw [bindDone] at hp hq
  exact ⟨t,last,gt,tr,kd,hp,hq⟩

private theorem mono {A B : Type} (f : ℕ → ℕ) {P Q : Option (A × B × Bool) → Prop}
    (map : ∀ z, P z → Q z) {i p q a} (h : PairTurn f P i p q a) : PairTurn f Q i p q a :=
  LabelledGame.outcomeTrue_mono _ map f h

private theorem leftPos (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (P : Option (Value (d+1) × Value (d+1) × Bool) → Prop) (ep : ∀ z, P z → edge E z)
    (a : ℕ) (h : PairTurn f P true (root d) (root d) a) :
    PairTurn f P true (sub (d+1) true) (root d) a := by
  have nz := (positiveOpening f hf d E nt a (mono f ep h)).1
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (nz (mono f ep hn)).elim
  | succ n => exact ⟨n,hn⟩

private theorem rightPos (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (Ewin : ∃ a, PairTurn f (edge E) true (root d) (root d) a)
    (P : Option (Value (d+1) × Value (d+1) × Bool) → Prop) (ep : ∀ z, P z → edge E z)
    (p : Script (Value (d+1))) (tp : Transfers f p p) (a : ℕ)
    (h : PairTurn f P false p (root d) a) : PairTurn f P false p (sub (d+1) true) a := by
  obtain ⟨c,hc⟩ := Ewin
  have nz := (positiveQuotaAtCut f hf d E nt c true hc p tp a (mono f ep h)).1
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (nz (mono f ep hn)).elim
  | succ n => exact ⟨n,hn⟩


/-- Duplicated AB/AC use the same initial payoff P, whereas BC may
carry independent payoff R. Both only need to imply the graph edge.
All six physical remainders and the exact chronological clocks occur
in the result. In particular one actual right projection has a further
mandatory switch *after* its first cut, not just a positive root quota. -/
theorem twoLeftTwoRight (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (P R : Option (Value (d+1) × Value (d+1) × Bool) → Prop)
    (ep : ∀ z, P z → edge E z) (er : ∀ z, R z → edge E z)
    (a c floor : ℕ) (ab : PairTurn f P true (root d) (root d) a)
    (bc : PairTurn f R true (root d) (root d) c) :
    ∃ (k : Stack (d+1) 0) (y z : Bool → Script (Value (d+1))) (u v : Script (Value (d+1)))
      (ta tb tc ta' : ℕ),
      AllBoth (pending k) ∧ seek 0 (pending k) ≠ none ∧ floor<ta ∧ ta<tb ∧ tb<tc ∧ tc<ta' ∧
      (∀ i j, Transfers f (y i) (y j)) ∧ (∀ i j, Transfers f (z i) (z j)) ∧ Transfers f u v ∧
      PairTurn f P false (render k false ta) (root d) ta ∧
      PairTurn f P true (render k false ta) (y false) tb ∧ PairTurn f P true (render k true ta) (z false) tc ∧
      PairTurn f P false u (y false) ta' ∧ PairTurn f P false v (z false) ta' ∧
      PairTurn f R true (y true) (z true) tc ∧ (Mandatory (y false) ∨ Mandatory (z false)) := by
  have bp : ¬P none := ep none
  have br : ¬R none := er none
  have ewin : ∃ a, PairTurn f (edge E) true (root d) (root d) a := ⟨c,mono f er bc⟩
  let L := fun (p : Script (Value (d+1))) => PairTurn f P true p (root d)
  have hpos := leftPos f hf d E nt P ep a ab
  have initial : L ((sub (d+1) true).bind (render (Stack.root : Stack (d+1) (d+1)) false)) a := by
    change L ((sub (d+1) true).bind done) a
    rw [bindDone]
    exact hpos
  obtain ⟨k,ta,common,hta,ha⟩ := openDiagonal f hf L (leftTurnBuilder f P bp _) (fun _ _ h => h)
    (d+1) Stack.root (by intro w hw; cases hw) a floor initial
  let xa := render k false ta
  let xb := render k true ta
  have pab : PairTurn f P false xa (root d) ta := ha
  have pac : PairTurn f P false xb (root d) ta := by rwa [show xb = xa from (equalViews k common ta).symm]
  have hasNext : seek 0 (pending k) ≠ none := by
    intro h
    have empty := (W19StackSeam.exhausted k (seek_none h) ta).2
    exact W19NoPlainFirstCut.noPlainFirstCut f hf d E nt c (mono f er bc) xa empty ta (mono f ep pab)
  obtain ⟨y,tb,htb,ty,ky,qab,qbc⟩ := alignedKind f hf (d+1)
    (PairTurn f P false xa) (fun p => PairTurn f R true p (root d))
    (rightTurnBuilder f P bp _) (leftTurnBuilder f R br _) (fun _ _ h => h) (fun _ _ h => h) ta c ta
    (rightPos f hf d E nt ewin P ep _ (transfer k f false false ta) ta pab) (leftPos f hf d E nt R er c bc)
  obtain ⟨z,tc,htc,tz,kz,rac,rbc⟩ := alignedKind f hf (d+1)
    (PairTurn f P false xb) (PairTurn f R false (y true))
    (rightTurnBuilder f P bp _) (rightTurnBuilder f R br _) (fun _ _ h => h) (fun _ _ h => h) ta tb tb
    (rightPos f hf d E nt ewin P ep _ (transfer k f true true ta) ta pac)
    (rightPos f hf d E nt ewin R er _ (ty true true) tb qbc)
  obtain ⟨u,v,ta',ht,tr,ab2,ac2⟩ := reopen f hf k ta common hasNext
    (fun p => PairTurn f P true p (y false)) (fun p => PairTurn f P true p (z false))
    (leftTurnBuilder f P bp _) (leftTurnBuilder f P bp _) (fun _ _ h => h) (fun _ _ h => h)
    tb tc tc qab rac
  refine ⟨k,y,z,u,v,ta,tb,tc,ta',common,hasNext,hta,htb,htc,ht,ty,tz,tr,pab,qab,rac,ab2,ac2,rbc,?_⟩
  rcases ky false with py | my
  · rcases kz false with pz | mz
    · obtain ⟨u',v',w',side,e1,e2,e3⟩ := commonNeighborFromPlainHandoffs f hf u v tr
        (y false) (y true) (z false) (z true) py pz (ty false true) (tz false true)
        P P R bp bp br ta' ta' tc true ab2 ac2 rbc
      exact (nt u' v' w' (ep _ e1) (ep _ e2) (er _ e3)).elim
    · exact Or.inr mz
  · exact Or.inl my
end W19SecondSourceRound
