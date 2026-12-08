import RoundedIntervalCore
import ReflectedGramCore

namespace Erdos132.GramProjection
open Erdos132.RoundedInterval

structure Bay where
  lower : Int
  upper : Int
  exclusions : List Int

structure Packet where
  word : Nat
  k : Nat
  den : Int
  bays : List Bay
  centers : List (List (Int × Int))

inductive Outcome where
  | invalid
  | negative
  | mismatch
  | coordinates (p : List (Int × Int))

def indices := List.range 7

def distance (word : Nat) (r : List Box) (i j : Nat) : Box :=
  if i=j then zero else r.getD (ReflectedPattern.digit 7 word i j) zero

def firstCoord (D : Int) (d : Nat → Nat → Box) (i : Nat) : Box :=
  half (sub (add (one D) (d 0 i)) (d 1 i))

def height (D : Int) (d : Nat → Nat → Box) (i : Nat) : Box :=
  sub (d 0 i) (sq D (firstCoord D d i))

def pivot (h : Nat → Box) : Nat := indices.foldl
  (fun j i => if lower (h j)<lower (h i) then i else j) 0

def secondCoord (D : Int) (d : Nat → Nat → Box) (x h : Nat → Box) (p i : Nat) : Box :=
  if 0<lower (h p) then
    divPos D (sub (half (sub (add (d 0 i) (d 0 p)) (d i p))) (mul D (x i) (x p)))
      (root D (h p))
  else symmetricRoot D (h i)

def restored (D : Int) (x y : Nat → Box) (i j : Nat) : Box :=
  add (sq D (sub (x i) (x j))) (sq D (sub (y i) (y j)))

def center (D : Int) (p : Box) : Int :=
  ((lower p + upper p)*10000000000 + D)/(2*D)

def project (P : Packet) (selected : List Nat) : Outcome := Id.run do
  let zeroBay : Bay := ⟨0,0,[]⟩
  let radii:= one P.den :: selected.map fun j =>
    let b:=P.bays.getD j zeroBay
    whole b.lower b.upper
  let d:=distance P.word radii
  let x:=firstCoord P.den d
  let h:=height P.den d
  if !(indices.all (fun i=>(h i).ok)) then return .invalid
  if indices.any (fun i=>decide (upper (h i)<0)) then return .negative
  let y:=secondCoord P.den d x h (pivot h)
  if !(indices.all fun i=>(y i).ok) then return .invalid
  let pairs:=indices.flatMap fun i => (List.range i).map fun j=>(i,j)
  let metric:=fun t : Nat × Nat => restored P.den x y t.1 t.2
  if !(pairs.all fun t=>(metric t).ok && (d t.1 t.2).ok) then return .invalid
  if pairs.any (fun t=>disjoint (metric t) (d t.1 t.2)) then return .mismatch
  if !(indices.all fun i => nearCenter P.den 10000000000 3 (center P.den (x i)) (x i) &&
      nearCenter P.den 10000000000 3 (center P.den (y i)) (y i)) then return .invalid
  return .coordinates (indices.map (fun i=>(center P.den (x i),center P.den (y i))))

def accepts (P : Packet) (s : List Nat) : Bool :=
  match project P s with
  | .invalid => false
  | .negative | .mismatch => true
  | .coordinates xs => decide (xs ∈ P.centers)

def choices (P : Packet) (slot : Nat) (used : List Nat) : List Nat :=
  (List.range P.bays.length).filter fun i =>
    decide (i ∉ used) &&
    ((P.bays.getD i ⟨0,0,[]⟩).exclusions.getD slot 1 == 0)

def cover (P : Packet) : Nat → List Nat → Bool
  | 0, used => accepts P used
  | n+1, used => (choices P used.length used).all (fun i=>cover P n (used++[i]))

def valid (P : Packet) : Bool :=
  decide (0<P.den ∧ 1<P.k ∧ P.k≤5) && cover P (P.k-1) []

/-- The exhaustive tree includes every formally admissible list of distinct
per-hue interval indices. -/
theorem cover_append (P : Packet) (prefix suffix : List Nat)
    (ok : cover P suffix.length prefix=true)
    (admissible : ∀ i : Fin suffix.length,
      suffix[i] ∈ choices P (prefix.length+i.val) (prefix++suffix.take i.val)) :
    accepts P (prefix++suffix)=true := by
  induction suffix generalizing prefix with
  | nil => simpa [cover] using ok
  | cons a tail ih =>
    have h := admissible ⟨0,by simp⟩
    have picked : a ∈ choices P prefix.length prefix := by simpa using h
    have next := List.all_eq_true.mp ok a picked
    have result := ih (prefix++[a]) next (by
      intro i
      have hj := admissible ⟨i.val+1,by simpa using Nat.succ_lt_succ i.isLt⟩
      simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm 1 i.val] using hj)
    simpa [List.append_assoc] using result

end Erdos132.GramProjection
#print axioms Erdos132.GramProjection.cover_append
