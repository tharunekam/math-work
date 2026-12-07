import Regular14OffsetData

namespace Erdos132.RegularFourteenCoreCounts
open Erdos132.RegularFourteenOffsets
open Cubic

def T : Cubic := ⟨0,1,0⟩
def edgeScale : Cubic := ⟨2,1,0⟩

def vertex : Nat → Cubic
  | 0 => constant 2
  | j+1 => sub (constant 2) (old j)

def edge : Nat → Cubic
  | 0 => constant 1
  | 1 => ⟨-1,1,0⟩
  | 2 => ⟨-1,-1,1⟩
  | 3 => constant 0
  | 4 => ⟨1,1,-1⟩
  | 5 => ⟨1,-1,0⟩
  | _ => constant (-1)

def coefficients (half : Bool) : List Cubic :=
  if half then (List.range 7).map edge else (List.range 8).map vertex

def scale (half : Bool) : Cubic := if half then edgeScale else constant 1

def vAt (half : Bool) (i : Nat) : Cubic := if half then edge i else vertex i

def oldList : List Cubic := (List.range 7).map old

def residual (h x dy yi w l : Cubic) : Cubic :=
  add (sub (sq x) (mul (mul (mul h w) dy) x)) (mul (sub (constant 1) l) yi)

def ratioWitness (xx yy : Cubic) : Bool :=
  (List.range 7).any fun i => (List.range 7).any fun j =>
    decide (i≠j ∧ mul xx (old j) = mul yy (old i))

/-- Two different old hits either force the unit radius or, on a vertex
axis, determine a known chord ratio and exclude every third hit. -/
def pins (half : Bool) (i j a c : Nat) : Bool :=
  let h := scale half
  let w := vAt half i
  let dy := sub (vAt half j) w
  let x := sub (old a) (old c)
  let yi := mul h (sq dy)
  let test := residual h x dy yi
  if decide (i≤j ∨ a=c) then true
  else if decide ((test w (old a)).norm ≠ 0) then true
  else if decide (sq x = yi) then true
  else !half && ratioWitness (sq x) yi &&
    ((List.range 8).all fun s => decide (s=i ∨ s=j) ||
      oldList.all fun l => decide ((test (vertex s) l).norm ≠ 0))

def pinRow (half : Bool) (i : Nat) : Bool :=
  let q := if half then 7 else 8
  (List.range q).all fun j => (List.range 7).all fun a =>
    (List.range 7).all fun c => pins half i j a c

def fano : List (List Nat) :=
  [[0,1,2],[0,3,4],[1,3,5],[2,4,5],[2,3,6],[1,4,6],[0,5,6]]

def gap (i j : Fin 14) : Fin 7 :=
  let d := (i.val+14-j.val)%14
  Fin.ofNat 7 (min d (14-d)-1)

def distances (i j k l : Fin 14) : List Nat :=
  [(gap i j).val,(gap i k).val,(gap i l).val,
   (gap j k).val,(gap j l).val,(gap k l).val]

def quartet (i j k l : Fin 14) : Bool :=
  decide (¬(i<j ∧ j<k ∧ k<l)) ||
    fano.any fun line => line.all fun e => (distances i j k l).contains e

def ratioOnlyOnce (i j : Nat) : Bool :=
  (List.range 7).all fun u => (List.range 7).all fun v =>
    decide (i=j ∨ u=v ∨ (i=u ∧ j=v) ∨
      (sub (mul (old i) (old v)) (mul (old j) (old u))).norm ≠ 0)

def uniqueElements (xs : List Cubic) : List Cubic :=
  xs.foldl (fun seen x => if seen.any (fun y => decide (x=y)) then seen else x::seen) []

def possibleCross (h x z v : Cubic) (s : Cubic) : Bool :=
  decide ((sub (sq (sub (add z x) v)) (mul (mul x z) (mul h (sq s)))).norm=0)

def lineCheck (half : Bool) (i j : Nat) (line : List Nat) : Bool :=
  let x := old i
  let z := old j
  let h := scale half
  let C := coefficients half
  let base := uniqueElements ((oldList.map (mul z)) ++
                               (line.map fun k => mul x (old k)))
  let disjoint := base.all fun v => base.all fun w =>
    decide (v=w ∨ (sub v w).norm ≠ 0)
  let hits := base.filter fun v => C.any (possibleCross h x z v)
  disjoint && decide (15 ≤ C.length + (base.length-hits.length))

def ratioRow (half : Bool) (i : Nat) : Bool :=
  (List.range 7).all fun j => decide (i=j) || fano.all (lineCheck half i j)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem vertex_pin_0 : pinRow false 0 = true := by decide +kernel
theorem vertex_pin_1 : pinRow false 1 = true := by decide +kernel
theorem vertex_pin_2 : pinRow false 2 = true := by decide +kernel
theorem vertex_pin_3 : pinRow false 3 = true := by decide +kernel
theorem vertex_pin_4 : pinRow false 4 = true := by decide +kernel
theorem vertex_pin_5 : pinRow false 5 = true := by decide +kernel
theorem vertex_pin_6 : pinRow false 6 = true := by decide +kernel
theorem vertex_pin_7 : pinRow false 7 = true := by decide +kernel
theorem edge_pin_0 : pinRow true 0 = true := by decide +kernel
theorem edge_pin_1 : pinRow true 1 = true := by decide +kernel
theorem edge_pin_2 : pinRow true 2 = true := by decide +kernel
theorem edge_pin_3 : pinRow true 3 = true := by decide +kernel
theorem edge_pin_4 : pinRow true 4 = true := by decide +kernel
theorem edge_pin_5 : pinRow true 5 = true := by decide +kernel
theorem edge_pin_6 : pinRow true 6 = true := by decide +kernel
theorem vertex_ratio_0 : ratioRow false 0 = true := by decide +kernel
theorem vertex_ratio_1 : ratioRow false 1 = true := by decide +kernel
theorem vertex_ratio_2 : ratioRow false 2 = true := by decide +kernel
theorem vertex_ratio_3 : ratioRow false 3 = true := by decide +kernel
theorem vertex_ratio_4 : ratioRow false 4 = true := by decide +kernel
theorem vertex_ratio_5 : ratioRow false 5 = true := by decide +kernel
theorem vertex_ratio_6 : ratioRow false 6 = true := by decide +kernel
theorem edge_ratio_0 : ratioRow true 0 = true := by decide +kernel
theorem edge_ratio_1 : ratioRow true 1 = true := by decide +kernel
theorem edge_ratio_2 : ratioRow true 2 = true := by decide +kernel
theorem edge_ratio_3 : ratioRow true 3 = true := by decide +kernel
theorem edge_ratio_4 : ratioRow true 4 = true := by decide +kernel
theorem edge_ratio_5 : ratioRow true 5 = true := by decide +kernel
theorem edge_ratio_6 : ratioRow true 6 = true := by decide +kernel

theorem distinct_ratios : ∀ i j : Fin 7, ratioOnlyOnce i.val j.val=true := by decide +kernel

theorem quartet_0 : ∀ j k l : Fin 14, quartet 0 j k l=true := by decide +kernel
theorem quartet_1 : ∀ j k l : Fin 14, quartet 1 j k l=true := by decide +kernel
theorem quartet_2 : ∀ j k l : Fin 14, quartet 2 j k l=true := by decide +kernel
theorem quartet_3 : ∀ j k l : Fin 14, quartet 3 j k l=true := by decide +kernel
theorem quartet_4 : ∀ j k l : Fin 14, quartet 4 j k l=true := by decide +kernel
theorem quartet_5 : ∀ j k l : Fin 14, quartet 5 j k l=true := by decide +kernel
theorem quartet_6 : ∀ j k l : Fin 14, quartet 6 j k l=true := by decide +kernel
theorem quartet_7 : ∀ j k l : Fin 14, quartet 7 j k l=true := by decide +kernel
theorem quartet_8 : ∀ j k l : Fin 14, quartet 8 j k l=true := by decide +kernel
theorem quartet_9 : ∀ j k l : Fin 14, quartet 9 j k l=true := by decide +kernel
theorem quartet_10 : ∀ j k l : Fin 14, quartet 10 j k l=true := by decide +kernel
theorem quartet_11 : ∀ j k l : Fin 14, quartet 11 j k l=true := by decide +kernel
theorem quartet_12 : ∀ j k l : Fin 14, quartet 12 j k l=true := by decide +kernel
theorem quartet_13 : ∀ j k l : Fin 14, quartet 13 j k l=true := by decide +kernel

#print axioms vertex_pin_0
#print axioms vertex_pin_1
#print axioms vertex_pin_2
#print axioms vertex_pin_3
#print axioms vertex_pin_4
#print axioms vertex_pin_5
#print axioms vertex_pin_6
#print axioms vertex_pin_7
#print axioms edge_pin_0
#print axioms edge_pin_1
#print axioms edge_pin_2
#print axioms edge_pin_3
#print axioms edge_pin_4
#print axioms edge_pin_5
#print axioms edge_pin_6
#print axioms vertex_ratio_0
#print axioms vertex_ratio_1
#print axioms vertex_ratio_2
#print axioms vertex_ratio_3
#print axioms vertex_ratio_4
#print axioms vertex_ratio_5
#print axioms vertex_ratio_6
#print axioms edge_ratio_0
#print axioms edge_ratio_1
#print axioms edge_ratio_2
#print axioms edge_ratio_3
#print axioms edge_ratio_4
#print axioms edge_ratio_5
#print axioms edge_ratio_6
#print axioms distinct_ratios
#print axioms quartet_0
#print axioms quartet_1
#print axioms quartet_2
#print axioms quartet_3
#print axioms quartet_4
#print axioms quartet_5
#print axioms quartet_6
#print axioms quartet_7
#print axioms quartet_8
#print axioms quartet_9
#print axioms quartet_10
#print axioms quartet_11
#print axioms quartet_12
#print axioms quartet_13

end Erdos132.RegularFourteenCoreCounts
