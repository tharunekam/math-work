import PackedSubword

namespace Erdos132.SixRootMasks

open Erdos132.ReflectedPattern (digit)
open Erdos132.PackedSubword (accepts)

def position {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | a::as => if x=a then 0 else position x as+1

def names {α : Type} [DecidableEq α] (seen : List α) : List α → List Nat
  | [] => []
  | x::xs =>
      let i := position x seen
      let next := if i=seen.length then seen++[x] else seen
      i::names next xs

private theorem position_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (inj : Function.Injective f) (x : α) (xs : List α) :
    position (f x) (xs.map f)=position x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      by_cases eq : x=y
      · simp [position,eq]
      · have distinct := fun h : f x=f y => eq (inj h)
        simp [position,eq,distinct,ih]

/-- Names depend only on the equality relation on the edge labels. -/
theorem names_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (inj : Function.Injective f) (seen xs : List α) :
    names (seen.map f) (xs.map f)=names seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons,names,position_map inj,List.length_map]
      by_cases fresh : position x seen=seen.length
      · simp only [fresh,if_true]
        simpa only [List.map_append,List.map_cons,List.map_nil] using
          congrArg (List.cons seen.length) (ih (seen++[x]))
      · simp only [fresh,if_false]
        exact congrArg (List.cons (position x seen)) (ih seen)

def pack4 : List Nat → Nat
  | [] => 0
  | x::xs => x+4*pack4 xs

def signature (edges : List Nat) : Nat × Nat :=
  let canonical := names [] edges
  (pack4 (canonical.take 10),pack4 (canonical.drop 10))

def oldEdges (w : Nat) (v : List Nat) : List Nat :=
  (List.range 5).flatMap fun i => ((List.range 5).filter fun j => decide (i<j)).map
    fun j => digit 6 w (v[i]?.getD 0) (v[j]?.getD 0)

def permSignature (w : Nat) (v : List Nat) : Nat × Nat :=
  signature (oldEdges w v ++ (List.range 5).map fun i =>
    digit 6 w (v[i]?.getD 0) (v[5]?.getD 0))

def oldPins (skip : Nat) : List Nat := (List.range 6).filter fun i => decide (i≠skip)

def starDigits (s n : Nat) : List Nat := (List.range n).map fun i => (s >>> (2*i))%4

def subSignature (w skip s : Nat) : Nat × Nat :=
  signature (oldEdges w (oldPins skip) ++ starDigits s 5)

def allowed (lookup : Nat → Nat) (s : Nat × Nat) : Bool := decide ((lookup s.1 >>> s.2)%2=1)

def maskAllows (mask slot : Nat) : Bool := decide ((mask >>> slot)%2=1)

def projection (star skip : Nat) : Nat :=
  let block := 4^skip
  star%block + block*(star/(block*4))

structure Lift where
  star : Nat
  target : Nat
  sites : Nat
  colors : Nat

structure Root where
  word : Nat
  masks : List Nat
  lifts : List Lift

def Root.possible (r : Root) (star : Nat) : Bool :=
  (List.range 6).all fun i => maskAllows (r.masks[i]?.getD 0) (projection star i)

def Root.explained (r : Root) (star : Nat) : Bool :=
  r.lifts.any fun t => decide (t.star=star)

def Root.cover (r : Root) : Bool :=
  (List.range 4096).all fun s => !(r.possible s) || r.explained s

def Root.maskAgrees (r : Root) (lookup : Nat → Nat) (i s : Nat) : Bool :=
  decide (maskAllows (r.masks[i]?.getD 0) s=allowed lookup (subSignature r.word i s))

def extendedWord (base star : Nat) : Nat :=
  let edges := (List.range 7).flatMap fun i => ((List.range 7).filter fun j => decide (i<j)).map
    fun j => if j=6 then (star >>> (2*i))%4 else digit 6 base i j
  edges.foldr (fun c rest => c+8*rest) 0

def Root.eachLift (r : Root) (target : Nat → Nat × Nat) : Bool :=
  r.lifts.all fun t =>
    let w := target t.target
    decide (t.target<37) && accepts 7 4 7 w.1 (extendedWord r.word t.star) w.2 t.sites t.colors

theorem recover_lift (r : Root) (allStars : r.cover=true) (star : Nat)
    (bound : star<4096) (possible : r.possible star=true) : ∃ t∈r.lifts,t.star=star := by
  have h := List.all_eq_true.mp allStars star (List.mem_range.mpr bound)
  simpa [possible,Root.explained,List.any_eq_true] using h

theorem exact_lift (r : Root) (target : Nat → Nat × Nat) (ok : r.eachLift target=true)
    {t : Lift} (ht : t∈r.lifts) :
    accepts 7 4 7 (target t.target).1 (extendedWord r.word t.star)
      (target t.target).2 t.sites t.colors=true := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok t ht)).2

theorem target_bound (r : Root) (target : Nat → Nat × Nat) (ok : r.eachLift target=true)
    {t : Lift} (ht : t∈r.lifts) : t.target<37 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok t ht)).1

def Root.correctMask (r : Root) (lookup : Nat → Nat) : Bool :=
  (List.range 6).all fun i => (List.range 1024).all fun s => r.maskAgrees lookup i s

def Root.orbitsValid (r : Root) (orders : List (List Nat)) (lookup : Nat → Nat) : Bool :=
  orders.all fun v => allowed lookup (permSignature r.word v)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem projection_bounds : (List.range 4096).all (fun s =>
    (List.range 6).all fun i => decide (projection s i<1024))=true := by decide

/-- Heredity from the six-site bank alone recovers one explicit seven-site lift.
All color names in an erased six-site word may be independently reindexed. -/
theorem lift_from_erasures (bank : List Root) (orders : List (List Nat)) (lookup : Nat → Nat)
    (orbits : bank.all (fun a => a.orbitsValid orders lookup)=true)
    (r : Root) (mask : r.correctMask lookup=true) (cover : r.cover=true)
    {s : Nat} (bound : s<4096)
    (erasures : ∀ i<6,∃ b∈bank,∃ p∈orders,
      subSignature r.word i (projection s i)=permSignature b.word p) :
    ∃ t∈r.lifts,t.star=s := by
  apply recover_lift r cover s bound
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨b,hb,p,hp,eq⟩ := erasures i (List.mem_range.mp hi)
  have orbit := List.all_eq_true.mp (List.all_eq_true.mp orbits b hb) p hp
  have slot := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp projection_bounds s (List.mem_range.mpr bound)) i hi)
  have agrees := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp mask i hi) (projection s i) (List.mem_range.mpr slot))
  rw [agrees,eq]
  exact orbit


end Erdos132.SixRootMasks
#print axioms Erdos132.SixRootMasks.names_map
#print axioms Erdos132.SixRootMasks.recover_lift
#print axioms Erdos132.SixRootMasks.exact_lift
#print axioms Erdos132.SixRootMasks.lift_from_erasures
