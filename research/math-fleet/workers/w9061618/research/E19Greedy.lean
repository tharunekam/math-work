import E19FastPacked

/-! A deterministic coloring candidate. Its output is checked by the proved
mask validator before this program yields a coloring certificate. -/
namespace E19Packed.Greedy

structure Vertex where
  mask : Nat
  adjacentColors : Nat
  saturation : Nat
  degree : Nat
  color : Nat

private def start (masks : List Nat) : List Vertex :=
  masks.map fun m =>
    {mask := m, adjacentColors := 0, saturation := 0,
     degree := (masks.filter fun n => n != m && (m &&& n) != 0).length, color := 13}

private def better (a b : Vertex) : Bool :=
  a.saturation > b.saturation ||
    (a.saturation == b.saturation && (a.degree > b.degree ||
      (a.degree == b.degree && a.mask < b.mask)))

private def choose (vs : List Vertex) : Option Vertex :=
  vs.foldl (fun old v =>
    if v.color != 13 then old else
      match old with
      | none => some v
      | some current => if better v current then some v else old) none

private def update (winner : Vertex) (c : Nat) (v : Vertex) : Vertex :=
  if winner.mask == v.mask then {v with color := c}
  else if v.color == 13 && (winner.mask &&& v.mask) != 0 then
    { v with
      adjacentColors := v.adjacentColors ||| 2^c
      saturation := v.saturation + (if v.adjacentColors.testBit c then 0 else 1)
      degree := v.degree - 1 }
  else v

private def run : Nat → List Vertex → Option Nat
  | 0,vs => some (vs.foldr (fun v code => v.color + 16*code) 0)
  | n+1,vs => do
    let v ← choose vs
    let c ← (List.range 13).find? (fun i => !(v.adjacentColors.testBit i))
    run n (vs.map (update v c))

def colorCode (masks : List Nat) : Option Nat :=
  let lines := keys masks
  run lines.length (start lines)

def checked (masks : List Nat) : Bool :=
  match colorCode masks with
  | none => false
  | some code => Fast.quick 13 (masks,code)

theorem certificate (masks : List Nat) (ok : checked masks = true) :
    ∃ code, good 13 (masks,code) = true := by
  unfold checked at ok
  split at ok
  · contradiction
  · exact ⟨_,Fast.quick_sound 13 _ ok⟩

def firstSix : List Nat := [31,225,290,548,1064,2096]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem firstSix_colored : ∃ code, good 13 (firstSix, code) = true :=
  certificate firstSix (by decide +kernel)

end E19Packed.Greedy
#print axioms E19Packed.Greedy.certificate
#print axioms E19Packed.Greedy.firstSix_colored
