import Std

/-! Finite combinatorics of the six-colour weighted example. All reflection
uses the standard kernel. Colour triples are unordered with repetitions. -/
namespace FleetHelpers.StrictSixGeometry

abbrev Triple := Nat × Nat × Nat
abbrev Quad := Nat × Nat × Nat × Nat

def words : List Triple := [(0,0,2), (0,0,3), (0,1,3), (0,2,4), (0,2,5), (0,3,4), (0,3,5), (1,1,3), (1,1,5), (1,2,2), (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,4,4), (1,4,5), (2,5,5), (3,4,5)]

def code (a b c : Nat) : Nat :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  36*lo+6*(a+b+c-lo-hi)+hi

def accepts (a b c : Nat) : Bool := (174224572025779770122516807923661090783756 : Nat).testBit (code a b c)

def tetra (E : Nat → Nat → Nat → Bool) (a b c d : Nat) : Bool :=
  E a b c && E a b d && E a c d && E b c d

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

theorem code_table : ∀ a b c : Fin 6, accepts a b c =
    words.any (fun ⟨i,j,k⟩ => code i j k == code a b c) := by decide +kernel

theorem tetrahedron_free : ∀ a b c d : Fin 6, tetra accepts a b c d = false := by
  decide +kernel

def image (a b i j k : Nat) : Bool :=
  let f := fun v => if v = b then a else v
  words.any fun ⟨u,v,w⟩ => code (f u) (f v) (f w) == code i j k

def witness : Nat → Nat → Quad
  | 0,1 => (0,0,2,2)
  | 0,2 => (0,0,0,0)
  | 0,3 => (0,0,0,0)
  | 0,4 => (0,0,1,2)
  | 0,5 => (0,1,1,3)
  | 1,2 => (0,0,1,3)
  | 1,3 => (0,0,1,1)
  | 1,4 => (1,1,1,1)
  | 1,5 => (1,1,1,1)
  | 2,3 => (1,1,2,2)
  | 2,4 => (0,0,2,2)
  | 2,5 => (0,0,2,2)
  | 3,4 => (0,0,2,3)
  | 3,5 => (0,0,2,3)
  | 4,5 => (1,1,3,4)
  | _,_ => (0,0,0,0)

theorem all_identifications_blocked : ∀ a b : Fin 6, a < b →
    let ⟨i,j,k,l⟩ := witness a b
    tetra (image a b) i j k l = true := by decide +kernel

theorem covered_pair : accepts 0 1 3 = true := by decide

end FleetHelpers.StrictSixGeometry
