import E19TwoPassGreedy

namespace E19AffineGreedy
open E19TwoPassGreedy

def affine (a b : Nat) : List Nat := (List.range 12).map fun i => (a*i+b)%12

def priorities : List (List Nat) :=
  let start : List (Nat × Nat) := [(1,0),(7,0),(5,0),(11,0),(1,1),(5,2)]
  let rest := ([1,5,7,11] : List Nat).flatMap fun a => (List.range 12).map fun b => (a,b)
  ((start ++ rest.filter (fun p => !(start.contains p))).map (fun p => affine p.1 p.2)) ++
    [[1,5,4,7,3,6,8,9,2,0,10,11]]

def search (slots : List Slot) : List (List Nat) → Option Nat
  | [] => none
  | order :: rest =>
    match fill order slots.length slots with
    | none => search slots rest
    | some result => some (word result)

def generate (orders : List (List Nat)) (large : List Nat) : Option Nat :=
  let keys := E19Packed.keys large
  search ((keys.take (keys.length-12)).map initial) orders

def accepts (orders : List (List Nat)) (rows : List Nat) : Bool :=
  let large := ordered rows
  match generate orders large with
  | none => false
  | some c => E19Packed.Fast.quick 12 (large,c)

/-- Every success decodes a twelve-color table for a permutation of the input
regardless of the priorities used to generate candidate words. -/
theorem sound {orders : List (List Nat)} {rows : List Nat} (ok : accepts orders rows = true) :
    ∃ c, rows.Perm (ordered rows) ∧ E19Packed.good 12 (ordered rows,c) = true := by
  cases word : generate orders (ordered rows) with
  | none => simp [accepts,word] at ok
  | some c =>
    have quick : E19Packed.Fast.quick 12 (ordered rows,c) = true := by
      simpa only [accepts,word] using ok
    exact ⟨c,(List.mergeSort_perm rows _).symm,E19Packed.Fast.quick_sound _ _ quick⟩

end E19AffineGreedy
#print axioms E19AffineGreedy.sound
