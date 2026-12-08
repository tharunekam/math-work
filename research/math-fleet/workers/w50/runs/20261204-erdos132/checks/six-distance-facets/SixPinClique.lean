import Std

namespace Erdos132.SixPinClique

structure PairColor where
  first : Nat
  second : Nat
  hue : Nat
  deriving DecidableEq

structure Bank where
  base : List Nat
  stars : List Nat
  pairs : List PairColor

structure State where
  stars : List Nat
  joins : List Nat
  deriving DecidableEq

def colors (b : Bank) (start last : Nat) : List Nat :=
  (b.pairs.filter fun e => decide (e.first = start ∧ e.second = last)).map PairColor.hue

def assignments (b : Bank) (newStar : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | v :: vs => (colors b v newStar).flatMap fun hue =>
      (assignments b newStar vs).map fun rest => hue :: rest

inductive Fits (b : Bank) (newStar : Nat) : List Nat → List Nat → Prop where
  | empty : Fits b newStar [] []
  | more {v c : Nat} {vs cs : List Nat} (h : c ∈ colors b v newStar)
      (tail : Fits b newStar vs cs) : Fits b newStar (v :: vs) (c :: cs)

theorem assignments_complete {b : Bank} {s : Nat} {vs cs : List Nat}
    (ok : Fits b s vs cs) : cs ∈ assignments b s vs := by
  induction ok with
  | empty => simp [assignments]
  | @more v c vs cs h tail ih =>
    exact List.mem_flatMap.mpr ⟨c,h,List.mem_map.mpr ⟨cs,ih,rfl⟩⟩

def extend (p : State) (s : Nat) (hues : List Nat) : State :=
  ⟨p.stars ++ [s],p.joins ++ hues⟩

def successors (b : Bank) (p : State) : List State :=
  (b.stars.filter fun s => p.stars.all (fun old => decide (old < s))).flatMap fun s =>
    (assignments b s p.stars).map fun cs => extend p s cs

def states (b : Bank) : Nat → List State
  | 0 => [⟨[],[]⟩]
  | n+1 => (states b n).flatMap (successors b)

inductive Reachable (b : Bank) : Nat → State → Prop where
  | start : Reachable b 0 ⟨[],[]⟩
  | next {n : Nat} {p : State} (prior : Reachable b n p) {s : Nat} (allowed : s ∈ b.stars)
      (later : ∀ a ∈ p.stars, a < s) {cs : List Nat} (fitted : Fits b s p.stars cs) :
      Reachable b (n+1) (extend p s cs)

theorem enumerated {b : Bank} {k : Nat} {p : State} (h : Reachable b k p) : p ∈ states b k := by
  induction h with
  | start => simp [states]
  | @next n p prior s allowed later cs fitted ih =>
    apply List.mem_flatMap.mpr
    refine ⟨p,ih,List.mem_flatMap.mpr ⟨s,?_,List.mem_map.mpr ⟨cs,assignments_complete fitted,rfl⟩⟩⟩
    exact List.mem_filter.mpr ⟨allowed,List.all_eq_true.mpr fun a ha => decide_eq_true (later a ha)⟩

def distances (b : Bank) (p : State) : List Nat :=
  b.base ++ (p.stars.flatMap fun s => (List.range 6).map fun i => s / 5^i % 5) ++ p.joins

def heavy (b : Bank) (p : State) : Bool :=
  (List.range 5).any fun hue => decide (14 ≤ (distances b p).count hue)

def checked (b : Bank) : Bool := (states b 5).all (heavy b)

theorem repeated_distance {b : Bank} (ok : checked b = true) {p : State} (realizes : Reachable b 5 p) :
    ∃ hue < 5, 14 ≤ (distances b p).count hue := by
  have h := List.all_eq_true.mp ok p (enumerated realizes)
  obtain ⟨hue,small,repeated⟩ := List.any_eq_true.mp h
  exact ⟨hue,List.mem_range.mp small,of_decide_eq_true repeated⟩

end Erdos132.SixPinClique
#print axioms Erdos132.SixPinClique.assignments_complete
#print axioms Erdos132.SixPinClique.enumerated
#print axioms Erdos132.SixPinClique.repeated_distance
