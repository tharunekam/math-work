/-
Actual clocked plain-suffix handoff on the 591 Script API. Primitives are
extracted from the accepted Erdős 591 proof, credit @aliuyar1234, Apache 2.0;
upstream commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The three-residual completion and early-C handoff below are new w19 work.
-/
import W19GamePrediction
namespace W19PlainFinish
open Filter W19GamePrediction

inductive Script (A : Type) where
  | done (result : A)
  | architect (next : ℕ → Script A)
  | builder (next : ℕ → Script A)
  | cut (next : Script A)

namespace Script

-- Once the other tree has ended there can be no further oscillation cuts.
def finish {A L : Type} (p : Script A) (k : A → L) (bad : L) : LabelledGame L :=
  match p with
  | .done x => .terminal (k x)
  | .architect f => .architect fun n => (f n).finish k bad
  | .builder f => .builder fun n => (f n).finish k bad
  | .cut _ => .terminal bad

def untilCut {A L : Type} (p : Script A) (stop : A → LabelledGame L)
    (resume : Script A → LabelledGame L) : LabelledGame L :=
  match p with
  | .done x => stop x
  | .architect f => .architect fun n => (f n).untilCut stop resume
  | .builder f => .builder fun n => (f n).untilCut stop resume
  | .cut q => resume q

-- The Boolean is true exactly when the first tree supplies the last cell.
def interleave {A B : Type} (p : Script A) (q : Script B) :
    LabelledGame (Option (A × B × Bool)) :=
  match p with
  | .done x => q.finish (fun y => some (x,y,false)) none
  | .architect f => .architect fun n => (f n).interleave q
  | .builder f => .builder fun n => (f n).interleave q
  | .cut rest => q.untilCut
      (fun y => rest.finish (fun x => some (x,y,true)) none)
      (fun next => rest.interleave next)

end Script

-- The single clock controls all Builder moves across both trees, including
-- choices of arities and indices. Zero is excluded at the initial position.
def increasing {A : Type} (p : LabelledGame (Option A)) (last : ℕ) :
    LabelledGame (Option A) :=
  match p with
  | .terminal x => .terminal x
  | .architect f => .architect fun n => increasing (f n) last
  | .builder f => .builder fun n => if last < n then increasing (f n) n else .terminal none

def Plain {A : Type} : Script A → Prop
  | .done _ => True
  | .builder t => ∀ n, Plain (t n)
  | .architect _ | .cut _ => False


open Script

def BuilderStep {A : Type} (f : ℕ → ℕ) (L : Script A → ℕ → Prop) : Prop :=
  ∀ t last, L (.builder t) last → ∀ᶠ i in atTop, L (t (f i)) (f i)

def PairTurn {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (left : Bool) (p : Script A) (q : Script B) (last : ℕ) : Prop :=
  ((increasing ((if left then p else .cut p).interleave q) last).score P).outcome f true

private theorem clockBuilder {A : Type} (f : ℕ → ℕ) (P : Option A → Prop) (hb : ¬ P none)
    (t : ℕ → LabelledGame (Option A)) (a : ℕ)
    (h : ((increasing (.builder t) a).score P).outcome f true) :
    ∀ᶠ k in atTop, ((increasing (t (f k)) (f k)).score P).outcome f true := by
  apply h.mono
  intro i hi
  change ((if a < f i then increasing (t (f i)) (f i) else LabelledGame.terminal none).score P).outcome f true at hi
  split at hi
  · exact hi
  · exact (hb hi).elim

theorem leftTurnBuilder {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (hb : ¬ P none) (q : Script B) :
    BuilderStep f (fun p => PairTurn f P true p q) := by
  intro t a h
  exact clockBuilder f P hb (fun j => (t j).interleave q) a h

theorem rightTurnBuilder {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (hb : ¬ P none) (p : Script A) :
    BuilderStep f (PairTurn f P false p) := by
  intro t a h
  exact clockBuilder f P hb (fun j => (cut p).interleave (t j)) a h


/-- Consume one common plain residual once in two active games. Records the
last numerical value if there was one, and shares the actual resulting object. -/
theorem readCommonPlain {A : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Script A) (plain : Plain p) (L R : Script A → ℕ → Prop)
    (ls : BuilderStep f L) (rs : BuilderStep f R)
    (a b floor : ℕ) (l : L p a) (r : R p b) :
    ∃ (v : A) (opt : Option ℕ), (∀ z ∈ opt, floor < z) ∧
      L (.done v) (opt.getD a) ∧ R (.done v) (opt.getD b) := by
  induction p generalizing a b floor with
  | done v => exact ⟨v,none,by simp,l,r⟩
  | architect | cut => exact plain.elim
  | builder t ih =>
    have fresh : ∀ᶠ j in atTop, floor < f j :=
      (eventually_gt_atTop _).mono fun j hj => hj.trans_le (hf.id_le j)
    obtain ⟨j,hj,hl,hr⟩ := (fresh.and ((ls t a l).and (rs t b r))).exists
    obtain ⟨v,opt,high,lv,rv⟩ := ih (f j) (plain (f j)) (f j) (f j) (f j) hl hr
    cases opt with
    | none => exact ⟨v,some (f j),by simpa using hj,lv,rv⟩
    | some w => exact ⟨v,some w,by simpa using hj.trans (high w rfl),lv,rv⟩

/-- The genuine first-side finish residual after the second side has ended.
Any further cut goes to the rejected none label by Script.finish. -/
def finishAgainst {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (y : B) (p : Script A) (last : ℕ) : Prop :=
  ((increasing (p.finish (fun x => some (x,y,true)) none) last).score P).outcome f true

theorem finishBuilder {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (hb : ¬ P none) (y : B) : BuilderStep f (finishAgainst f P y) := by
  intro t a h
  exact clockBuilder f P hb (fun j => (t j).finish (fun x => some (x,y,true)) none) a h

/-- C may legally discharge both right-side games while AB is arbitrary
and unchanged. The A/B remainders need not be plain: the resulting genuine
finish constraints will reject a later cut in their AC/BC decorations. -/
theorem handoffRightPlain {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option (A × C × Bool) → Prop) (Q : Option (B × C × Bool) → Prop)
    (badP : ¬ P none) (badQ : ¬ Q none)
    (x : Script A) (y : Script B) (z : Script C) (hz : Plain z)
    (a b floor : ℕ) (hP : PairTurn f P false x z a) (hQ : PairTurn f Q false y z b) :
    ∃ (v : C) (opt : Option ℕ), (∀ k ∈ opt, floor < k) ∧
      finishAgainst f P v x (opt.getD a) ∧ finishAgainst f Q v y (opt.getD b) := by
  exact readCommonPlain f hf z hz (PairTurn f P false x) (PairTurn f Q false y)
    (rightTurnBuilder f P badP x) (rightTurnBuilder f Q badQ y) a b floor hP hQ

/-- All remaining physical endpoints are plain, common scripts, but may have
arbitrary more Builder values. Consume C, B, A in this order, getting ONE
object at each vertex and the three inside payoffs on their common endpoints. -/
theorem realizeThreePlain {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option (A × B × Bool) → Prop) (Q : Option (A × C × Bool) → Prop)
    (R : Option (B × C × Bool) → Prop) (badP : ¬ P none) (badQ : ¬ Q none) (badR : ¬ R none)
    (x : Script A) (y : Script B) (z : Script C) (hx : Plain x) (hy : Plain y) (hz : Plain z)
    (a b c floor : ℕ) (ab : PairTurn f P false x y a) (ac : PairTurn f Q false x z b)
    (bc : PairTurn f R false y z c) :
    ∃ (u : A) (v : B) (w : C), P (some (u,v,true)) ∧ Q (some (u,w,true)) ∧ R (some (v,w,true)) := by
  obtain ⟨w,last,_,ac',bc'⟩ := handoffRightPlain f hf Q R badQ badR x y z hz b c floor ac bc
  obtain ⟨v,mid,_,ab',vr⟩ := readCommonPlain f hf y hy (PairTurn f P false x)
    (finishAgainst f R w) (rightTurnBuilder f P badP x) (finishBuilder f R badR w)
    a (last.getD c) (last.getD floor) ab bc'
  obtain ⟨u,_,_,up,uq⟩ := readCommonPlain f hf x hx (finishAgainst f P v) (finishAgainst f Q w)
    (finishBuilder f P badP v) (finishBuilder f Q badQ w) (mid.getD a) (last.getD b)
    (mid.getD (last.getD floor)) ab' ac'
  exact ⟨u,v,w,up,uq,vr⟩

end W19PlainFinish
