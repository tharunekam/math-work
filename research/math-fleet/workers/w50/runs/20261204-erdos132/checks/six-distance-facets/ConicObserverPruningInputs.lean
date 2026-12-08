import ConicObserverForestCore

namespace Erdos132.ConicForest
open Erdos132.RealRootCover (Coeffs sub agree)
open Erdos132.ConicFrame (Diagram hue)
open Erdos132.ConicSpokes (Anchor Pencil mixed pair)

inductive Blocker where
  | common
  | radius (i : Fin 5)
  | gap (i j : Fin 5)
  deriving DecidableEq

def blockers : List Blocker :=
  [.common,.radius 0,.radius 1,.radius 2,.radius 3,.radius 4,
   .gap 1 0,.gap 2 0,.gap 2 1,.gap 3 0,.gap 3 1,.gap 3 2,.gap 4 0,.gap 4 1,.gap 4 2,.gap 4 3]

def blocker (C : Diagram) : Blocker → Coeffs
  | .common => C.common
  | .radius i => hue C i
  | .gap i j => sub (hue C i) (hue C j)

def badList (C : Diagram) : List Coeffs := blockers.map (blocker C)

def properBlocker : Blocker → Bool
  | .gap i j => decide (i≠j)
  | _ => true

theorem properBlockers : blockers.all properBlocker=true := by decide

def initial (A : Anchor) : Coeffs :=
  if agree A.c₁ [] && agree A.c₂ [] then A.c₀ else []

def primary (A : Anchor) (L : Pencil) : Coeffs :=
  if agree L.delta [] then L.base else mixed A L

def constraints (A : Anchor) (L : Pencil) (prior : List Pencil) : List Coeffs :=
  primary A L :: prior.map (pair L)

end Erdos132.ConicForest
