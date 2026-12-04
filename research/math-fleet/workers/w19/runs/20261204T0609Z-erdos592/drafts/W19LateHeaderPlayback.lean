/- SPDX-License-Identifier: Apache-2.0
Real shared Script.node openings for the three unbounded late leaf blocks.
Each irrevocable reader list is a function of the two quotas presently
visible at that owner. No assumption bounds, predicts or equalizes the
third pair's quota. This is the header step, not full three-script replay.
-/
import W19ScriptHeader

namespace W19LateHeaderPlayback
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer
  W19PredictedHeader W19ScriptHeader

inductive Lane where | a | b | c

/-- Number of initial second-only positions, then number of initial shared positions. -/
def start : Lane → ℕ × ℕ
  | .a => (0,1)
  | .b => (0,5)
  | .c => (4,5)

def minFirst (l : Lane) := (start l).2+1
def minSecond (l : Lane) := (start l).1+(start l).2+1

/-- Two presently observed counts. Every element is allocated before this
node's arity; no leaf or later header is used by this function. -/
def plan (l : Lane) (n m : ℕ) : List HeaderReader :=
  List.replicate (start l).1 .second ++ List.replicate (start l).2 .both ++
  List.replicate (m-minSecond l) .second ++ [.both] ++ List.replicate (n-minFirst l) .first

private theorem count_append (b : Bool) (xs ys : List HeaderReader) :
    headerCount b (xs++ys) = headerCount b xs+headerCount b ys := by
  simp [headerCount]

private theorem count_rep (b : Bool) (x : HeaderReader) (k : ℕ) :
    headerCount b (List.replicate k x) = if x.reads b then k else 0 := by
  by_cases h : x.reads b <;> simp [headerCount,h]

theorem counts (l : Lane) (n m : ℕ) (hn : minFirst l ≤ n) (hm : minSecond l ≤ m) :
    headerCount false (plan l n m)=n ∧ headerCount true (plan l n m)=m := by
  simp only [plan,count_append,count_rep,HeaderReader.reads,Bool.not_false,Bool.not_true,
    if_true]
  change 0+(start l).2+0+1+(n-minFirst l)=n ∧
    (start l).1+(start l).2+(m-minSecond l)+1+0=m
  unfold minFirst minSecond at *
  omega

/-- Exact last-block lists for the two incident pair parameters. At B
and C the third pair's original parameter is r+4. -/
theorem plans (u v r : ℕ) :
    plan .a (u+2) (v+2) =
      [.both] ++ List.replicate v .second ++ [.both] ++ List.replicate u .first ∧
    plan .b (u+6) (r+6) =
      List.replicate 5 .both ++ List.replicate r .second ++ [.both] ++ List.replicate u .first ∧
    plan .c (v+6) (r+10) =
      List.replicate 4 .second ++ List.replicate 5 .both ++
      List.replicate r .second ++ [.both] ++ List.replicate v .first := by
  simp [plan,start,minFirst,minSecond]

def Live {B E : Type} (f : ℕ → ℕ) (v : View B E) (P : Option E → Prop)
    (p : Script B) (last : ℕ) : Prop := ((increasing (v.game p) last).score P).outcome f true

/-- These are actual active Architect nodes, not arbitrary natural
parameters chosen outside the games. Both genuine pair orientations have
this property. -/
def Exposes {B E : Type} (v : View B E) : Prop :=
  ∀ k : ℕ → Script B, v.game (.architect k) = .architect (fun n => v.game (k n))

theorem left_exposes {A B : Type} (q : Script B) : Exposes (leftView (A:=A) q) := fun _ => rfl

theorem right_exposes {A B : Type} (p : Script A) : Exposes (rightView (B:=B) p) := fun _ => rfl

theorem reveal {B E : Type} {v : View B E} (hv : Exposes v) {f : ℕ → ℕ}
    {P : Option E → Prop} {branch : ℕ → Script B} {last : ℕ}
    (h : Live f v P (.architect branch) last) : ∃ n, Live f v P (branch n) last := by
  unfold Live at *
  rw [hv] at h
  exact h

/-- Commit one entire leaf-block header. The returned fresh physical
indices and arity are shared; both pair residuals survive at that exact
arity, as do all other supplied games. The same statement permits any
subsequent hidden values or choices that those residuals still permit. -/
theorem allocate {A B D E E' J : Type} (l : Lane)
    (f : ℕ → ℕ) (hf : StrictMono f) (v : View B E) (w : View D E')
    (c d : Bool → Script A) (k : Word A → Script B) (j : Word A → Script D)
    (P : Option E → Prop) (Q : Option E' → Prop) (bp : ¬ P none) (bq : ¬ Q none)
    (n m a b : ℕ) (hn : minFirst l ≤ n) (hm : minSecond l ≤ m)
    (hp : Live f v P ((node n c).bind k) a) (hq : Live f w Q ((node m d).bind j) b)
    (other : J → PairGame) (ho : ∀ i, (other i).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, (other i).outcome (f ∘ g) true) ∧
      ∀ floor, ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ),
        xs.map Prod.fst = plan l n m ∧ (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
        Live (f ∘ g) v P ((nodeBody c (headerIndices false xs) total).bind k) total ∧
        Live (f ∘ g) w Q ((nodeBody d (headerIndices true xs) total).bind j) total := by
  obtain ⟨g,hg,_,_,hold,h⟩ := predictActualSharedNodes f hf v w c d k j P Q bp bq
    (fun _ => PUnit.unit) (fun _ => PUnit.unit) n m a b hp hq other ho
  refine ⟨g,hg,hold,?_⟩
  intro floor
  obtain ⟨xs,t,hr,hi,hl,hq'⟩ := h (plan l n m) (counts l n m hn hm).1 (counts l n m hn hm).2 floor
  exact ⟨xs,t,hr,hi,LabelledGame.outcomeTrue_mono _ (fun _ h => h.1) _ hl,
    LabelledGame.outcomeTrue_mono _ (fun _ h => h.1) _ hq'⟩

end W19LateHeaderPlayback
