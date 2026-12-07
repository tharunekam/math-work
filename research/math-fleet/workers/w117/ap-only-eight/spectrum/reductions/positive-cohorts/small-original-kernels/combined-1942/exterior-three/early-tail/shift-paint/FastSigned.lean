import FastOriginal

namespace W117FastSigned

open W117ShiftPaint
open W117FastOriginal

abbrev Guard := List (Nat × Bool)

def Satisfies (f : Nat → Bool) (g : Guard) : Prop :=
  ∀ a ∈ g, f a.1 = a.2

def markCell (s : State) (a : Nat × Bool) : State :=
  if a.2 then red s a.1 else blue s a.1

def seed (g : Guard) : State := g.foldl markCell initial

private theorem set_ok {f : Nat → Bool} (avoids : NoTriple f)
    {s : State} (ok : W117ShiftPaint.OK f s) (x : Nat) (b : Bool) (h : f x = b) :
    W117ShiftPaint.OK f (markCell s (x,b)) := by
  cases b with
  | false => exact blue_ok ok h
  | true => exact red_ok avoids ok h

theorem seed_ok {f : Nat → Bool} (avoids : NoTriple f) (hi : W117ShiftPaint.OK f initial)
    (g : Guard) (hg : Satisfies f g) : W117ShiftPaint.OK f (seed g) := by
  have walk (xs : Guard) (s : State) (ok : W117ShiftPaint.OK f s) (hx : Satisfies f xs) :
      W117ShiftPaint.OK f (xs.foldl markCell s) := by
    induction xs generalizing s with
    | nil => exact ok
    | cons a rest ih =>
      rcases a with ⟨x,b⟩
      have face : f x=b := hx (x,b) (by simp)
      have tail : Satisfies f rest := fun z hz => hx z (by simp [hz])
      exact ih _ (set_ok avoids ok x b face) tail
  exact walk g initial hi hg

theorem unsat_guard (g : Guard) (cuts : List State) (tape : List Nat)
    (checked : cutVisit cuts 20 (seed g) tape = some [])
    {f : Nat → Bool} (avoids : NoTriple f) (edges : HasEdges f) (hc : AllBad f cuts)
    (virtualRed : f 278=true) (blue276 : f 276=false) (blue277 : f 277=false) :
    ¬Satisfies f g := by
  intro hg
  exact refuteChunk (seed g) cuts tape checked avoids edges hc
    (seed_ok avoids (initial_ok avoids virtualRed blue276 blue277) g hg)

end W117FastSigned

#print axioms W117FastSigned.unsat_guard
