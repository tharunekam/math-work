/- SPDX-License-Identifier: Apache-2.0
Actual three-payoff replay of the independent, unbounded final phase.
The rows can have arbitrary online Builder filler. Values are not
specified by their geometry, nor requested before a turn is available.
-/
import W19MarkedTape
import W19ClockTraps
namespace W19LateTailReplay
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer
  W19PredictedHeader W19MarkedTape W19ClockTraps

structure Games (A B C : Type) where
  f : ℕ → ℕ
  mono : StrictMono f
  P : Option (A × B × Bool) → Prop
  Q : Option (A × C × Bool) → Prop
  R : Option (B × C × Bool) → Prop
  badP : ¬ P none
  badQ : ¬ Q none
  badR : ¬ R none

variable {A B C : Type}

def Wins (g : Games A B C) {xs ys zs : List HeaderReader} (x : Tape A xs)
    (y : Tape B ys) (z : Tape C zs) (ab ac bc : Bool) (s : Clocks) : Prop :=
  PairTurn g.f g.P ab (view x false) (view y false) s.ab ∧
  PairTurn g.f g.Q ac (view x true) (view z false) s.ac ∧
  PairTurn g.f g.R bc (view y true) (view z true) s.bc

def End (g : Games A B C) : Prop :=
  ∃ x y z side, g.P (some (x,y,side)) ∧ g.Q (some (x,z,true)) ∧ g.R (some (y,z,true))

private theorem flipL {X Y : Type} (f : ℕ → ℕ) (P : Option (X × Y × Bool) → Prop)
    (p : Script X) (q : Script Y) (m : Bool) (n : ℕ) :
    PairTurn f P true (cutIf m p) q n ↔ PairTurn f P (!m) p q n := by cases m <;> rfl

private theorem flipR {X Y : Type} (f : ℕ → ℕ) (P : Option (X × Y × Bool) → Prop)
    (p : Script X) (q : Script Y) (m : Bool) (n : ℕ) :
    PairTurn f P false p (cutIf m q) n ↔ PairTurn f P m p q n := by cases m <;> rfl

theorem stepA (g : Games A B C) {xs ys zs : List HeaderReader} (r : HeaderReader)
    (x : Tape A (r::xs)) (y : Tape B ys) (z : Tape C zs) (bc : Bool) (s : Clocks) (floor : ℕ)
    (h : Wins g x y z true true bc s) : ∃ (x' : Tape A xs) (n : ℕ), floor<n ∧
      Wins g x' y z (!(r.reads false)) (!(r.reads true)) bc ⟨n,n,s.bc⟩ := by
  obtain ⟨x',n,hi,hp,hq⟩ := peel x r xs rfl g.f g.mono
    (fun p => PairTurn g.f g.P true p (view y false))
    (fun p => PairTurn g.f g.Q true p (view z false))
    (leftTurnBuilder _ _ g.badP _) (leftTurnBuilder _ _ g.badQ _)
    s.ab s.ac floor h.1 h.2.1
  exact ⟨x',n,hi,(flipL ..).mp hp,(flipL ..).mp hq,h.2.2⟩

theorem stepB (g : Games A B C) {xs ys zs : List HeaderReader} (r : HeaderReader)
    (x : Tape A xs) (y : Tape B (r::ys)) (z : Tape C zs) (ac : Bool) (s : Clocks) (floor : ℕ)
    (h : Wins g x y z false ac true s) : ∃ (y' : Tape B ys) (n : ℕ), floor<n ∧
      Wins g x y' z (r.reads false) ac (!(r.reads true)) ⟨n,s.ac,n⟩ := by
  obtain ⟨y',n,hi,hp,hr⟩ := peel y r ys rfl g.f g.mono
    (PairTurn g.f g.P false (view x false))
    (fun p => PairTurn g.f g.R true p (view z true))
    (rightTurnBuilder _ _ g.badP _) (leftTurnBuilder _ _ g.badR _)
    s.ab s.bc floor h.1 h.2.2
  exact ⟨y',n,hi,(flipR ..).mp hp,h.2.1,(flipL ..).mp hr⟩

theorem stepC (g : Games A B C) {xs ys zs : List HeaderReader} (r : HeaderReader)
    (x : Tape A xs) (y : Tape B ys) (z : Tape C (r::zs)) (ab : Bool) (s : Clocks) (floor : ℕ)
    (h : Wins g x y z ab false false s) : ∃ (z' : Tape C zs) (n : ℕ), floor<n ∧
      Wins g x y z' ab (r.reads false) (r.reads true) ⟨s.ab,n,n⟩ := by
  obtain ⟨z',n,hi,hq,hr⟩ := peel z r zs rfl g.f g.mono
    (PairTurn g.f g.Q false (view x true)) (PairTurn g.f g.R false (view y true))
    (rightTurnBuilder _ _ g.badQ _) (rightTurnBuilder _ _ g.badR _)
    s.ac s.bc floor h.2.1 h.2.2
  exact ⟨z',n,hi,h.1,(flipR ..).mp hq,(flipR ..).mp hr⟩

/-- The two C scripts now have identical remaining plain structure. A/B
may have different markings and arbitrary remaining Builder choices. -/
theorem finish (g : Games A B C) {xs ys} (x : Tape A xs) (y : Tape B ys)
    (z : Tape C []) (ab : Bool) (s : Clocks) (floor : ℕ)
    (h : Wins g x y z ab false false s) : End g := by
  obtain ⟨he,hz⟩ := terminal z rfl
  have bc := h.2.2
  rw [← he] at bc
  exact closeAfterRightPlain g.f g.mono g.P g.Q g.R g.badP g.badQ g.badR
    (view x true) (view x false) (view y true) (view y false) (view z false) hz
    (transfers x _ _ _) (transfers y _ _ _) ab s.ab s.ac s.bc floor h.1 h.2.1 bc

def firsts : ℕ → List HeaderReader
  | 0 => []
  | u+1 => .first::firsts u

def row : ℕ → ℕ → List HeaderReader
  | 0,u => .both::firsts u
  | v+1,u => .second::row v u

theorem firsts_eq (n : ℕ) : firsts n=List.replicate n .first := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [firsts,List.replicate_succ,ih]

theorem row_eq (v u : ℕ) :
    row v u=List.replicate v .second ++ .both::List.replicate u .first := by
  induction v with
  | zero => simp [row,firsts_eq]
  | succ v ih => simp only [row,ih,List.replicate_succ,List.cons_append]

/-- When BC has just exhausted its quota, perform all v exclusive AC
rounds then share A's last AC cut with AB and use an actual C finish. -/
theorem ac (g : Games A B C) (u v : ℕ) (x : Tape A (row v u)) (y : Tape B (firsts u))
    (z : Tape C (firsts v)) (s : Clocks) (floor : ℕ) (h : Wins g x y z true true false s) :
    End g := by
  induction v generalizing s floor with
  | zero =>
    obtain ⟨x',n,_,hh⟩ := stepA g .both x y z false s floor h
    exact finish g x' y z false _ n hh
  | succ v ih =>
    obtain ⟨x',n,_,hh⟩ := stepA g .second x y z false s floor h
    obtain ⟨z',m,_,hh'⟩ := stepC g .first x' y z true _ n hh
    exact ih x' z' _ m hh'

/-- Arbitrarily many late BC/AC/AB quotas. All three pair residuals are
winning for their actual, potentially unrelated payoffs on these scripts.
The resulting shared endpoint triple satisfies every original payoff. -/
theorem replay (g : Games A B C) (u v r : ℕ) (x : Tape A (row v u))
    (y : Tape B (row r u)) (z : Tape C (row r v)) (s : Clocks) (floor : ℕ)
    (h : Wins g x y z false false false s) : End g := by
  induction r generalizing s floor with
  | zero =>
    obtain ⟨z',n,_,hh⟩ := stepC g .both x y z false s floor h
    obtain ⟨y',m,_,hh'⟩ := stepB g .both x y z' true _ n hh
    exact ac g u v x y' z' _ m hh'
  | succ r ih =>
    obtain ⟨z',n,_,hh⟩ := stepC g .second x y z false s floor h
    obtain ⟨y',m,_,hh'⟩ := stepB g .second x y z' false _ n hh
    exact ih y' z' _ m hh'

end W19LateTailReplay
