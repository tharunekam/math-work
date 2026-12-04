/- SPDX-License-Identifier: Apache-2.0
A winning left first cut cannot leave a completely unmarked physical tail.
This combines the real B/C positive-root handoffs with a left-source
finish and the untouched BC edge; it applies at every finite depth.
-/
import W19FirstFullRound
import W19TurnReversal
namespace W19NoPlainFirstCut
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer
  W19CursorTransfer W19PlainWingFanning W19FirstFullRound W19ControlShape W19TurnReversal W19NestedFirstCut W19MarkedCuts

theorem plainTransfer {A : Type} (f : ℕ → ℕ) (x : Script A) (hx : Plain x) : Transfers f x x := by
  intro P h
  induction x with
  | done => exact h
  | cut | architect => exact hx.elim
  | builder t ih => exact h.mono fun n hn => ih _ (hx _) hn

/-- In a triangle-free graph admitting a real unrestricted root/root
winning pair, a genuine positive first switching leaf cannot be the only
remaining source of switches on an otherwise plain left endpoint. -/
theorem noPlainFirstCut (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (c : ℕ) (bc : PairTurn f (edge E) true (root d) (root d) c)
    (x : Script (Value (d+1))) (hx : Plain x) (a : ℕ) :
    ¬ PairTurn f (edge E) false x (root d) a := by
  intro wing
  have tx := plainTransfer f x hx
  obtain ⟨y,z,b,t,_,_,ty,tz,hp,hq,hr⟩ := fromFirstCut f hf d E nt (edge E) (edge E) (edge E)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) x x tx tx a c wing wing bc
  obtain ⟨u,v,w,_,ab,ac,bc'⟩ := closeAfterLeftPlain f hf (edge E) (edge E) (edge E)
    (fun h => h) (fun h => h) (fun h => h) x hx (y false) (y true) (z false) (z true)
    (ty false true) (tz false true) true b t t t hp hq hr
  exact nt u v w ab ac bc'

/-- Syntactic one-switch bound on a complete source: no Architect or
further cut remains after any possible first cut. Builder values and
all root headers before that cut remain unbounded and adaptive. -/
def AtMostOne {A : Type} : Script A → Prop
  | .done _ => True
  | .cut p => Plain p
  | .builder t | .architect t => ∀ n, AtMostOne (t n)

/-- An entire winning source cannot be confined to at most one switch,
even if the point of the switch and every earlier choice are adaptive. -/
theorem noOneCutOpening (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (c : ℕ) (bc : PairTurn f (edge E) true (root d) (root d) c)
    (x : Script (Value (d+1))) (hx : AtMostOne x) (a : ℕ) :
    ¬ PairTurn f (edge E) true x (root d) a := by
  induction x generalizing a with
  | done u => exact W19PositiveRightQuota.noPlainOpening f hf d E nt c bc (done u) trivial a
  | cut x _ => exact noPlainFirstCut f hf d E nt c bc x hx a
  | architect t ih =>
    intro h
    obtain ⟨i,hi⟩ := h
    exact ih i (hx i) a hi
  | builder t ih =>
    intro h
    obtain ⟨i,hi⟩ := (leftTurnBuilder f (edge E) (fun h => h) (root d) t a h).exists
    exact ih _ (hx _) _ hi

private theorem bindDone {A : Type} (p : Script A) : p.bind done = p := by
  induction p with
  | done => rfl
  | cut _ ih => exact congrArg cut ih
  | builder t ih => exact congrArg builder (funext ih)
  | architect t ih => exact congrArg architect (funext ih)

/-- Actual finite-height branch improvement: at its first physical
switch the winning left owner has a genuine residual whose every
complete increasing read must contain a *further* cut. The same f and
unrestricted opponent root remain; the new clock may exceed any floor. -/
theorem firstCutWithAnotherPending (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False) (a floor : ℕ)
    (h : PairTurn f (edge E) true (root d) (root d) a) :
    ∃ (p : Script (Value (d+1))) (t : ℕ), floor < t ∧ Transfers f p p ∧ Mandatory p ∧
      PairTurn f (edge E) false p (root d) t := by
  obtain ⟨r,hr⟩ := (W19PositiveRightQuota.positiveOpening f hf d E nt a h).2
  let L := fun (p : Script (Value (d+1))) => PairTurn f (edge E) true p (root d)
  have hp : L ((sub (d+1) true).bind done) a := by rw [bindDone]; exact ⟨r,hr⟩
  have step : BuilderStep f L := leftTurnBuilder f (edge E) (fun h => h) _
  have arch : ArchitectStep L := fun _ _ h => h
  obtain ⟨tail,t,gt,tr,kind,win,_⟩ := classifiedFirstJointCut f hf L L step step arch arch (d+1)
    done done a a floor hp hp
  rw [bindDone] at win
  have current : PairTurn f (edge E) false (tail false) (root d) t := win
  rcases kind false with plain|marked
  · exact (noPlainFirstCut f hf d E nt a h (tail false) plain t current).elim
  · exact ⟨tail false,t,gt,tr false false,marked,current⟩
end W19NoPlainFirstCut
