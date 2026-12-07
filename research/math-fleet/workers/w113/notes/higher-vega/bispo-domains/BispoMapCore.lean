import Init

/-! Physical maps from eleven Vega16 supports to the core and hexagon of Vega16. -/

namespace VegaBispoMaps
set_option maxHeartbeats 0
set_option maxRecDepth 48000
abbrev Vertex := Fin 16
abbrev Host := Fin 14

private def attaches (p t : Nat) : Bool :=
  decide (((t = 0 ∨ t = 3) ∧ p < 3) ∨
    ((t = 1 ∨ t = 4) ∧ 3 ≤ p ∧ p < 6) ∨ ((t = 2 ∨ t = 5) ∧ 6 ≤ p))

private def gadget (a b : Nat) : Bool :=
  decide ((a < 6 ∧ b < 6 ∧ ((a+1)%6=b ∨ (b+1)%6=a)) ∨
    (a=6 ∧ (b=0 ∨ b=2 ∨ b=4 ∨ b=7)) ∨ (b=6 ∧ (a=0 ∨ a=2 ∨ a=4 ∨ a=7)) ∨
    (a=7 ∧ (b=1 ∨ b=3 ∨ b=5 ∨ b=6)) ∨ (b=7 ∧ (a=1 ∨ a=3 ∨ a=5 ∨ a=6)))

/-- Original index-three Vega adjacency with the eight core vertices first. -/
def edge (a b : Vertex) : Bool :=
  if a.val < 8 then
    if b.val < 8 then decide (3 ≤ (b.val+8-a.val)%8 ∧ (b.val+8-a.val)%8 ≤ 5)
    else attaches a.val (b.val-8)
  else if b.val < 8 then attaches b.val (a.val-8)
  else gadget (a.val-8) (b.val-8)

private def mask : Nat → Nat
  | 0 => 16383
  | 1 => 28671
  | 2 => 31743
  | 3 => 32511
  | 4 => 40959
  | 5 => 47103
  | 6 => 48639
  | 7 => 53247
  | 8 => 57087
  | 9 => 62463
  | 10 => 63999
  | _ => 0

private def table : Nat → List Nat
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 0]
  | 1 => [4, 5, 11, 7, 9, 0, 2, 10, 0, 3, 6, 1, 0, 11, 3, 0]
  | 2 => [3, 4, 5, 6, 7, 9, 1, 2, 0, 3, 0, 9, 10, 11, 11, 0]
  | 3 => [0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 0, 3, 11, 0]
  | 4 => [1, 2, 13, 4, 5, 8, 7, 12, 8, 0, 3, 6, 1, 0, 0, 3]
  | 5 => [0, 1, 2, 3, 4, 5, 6, 7, 11, 0, 3, 0, 9, 10, 0, 11]
  | 6 => [4, 5, 11, 7, 9, 0, 2, 10, 1, 0, 11, 0, 3, 6, 0, 3]
  | 7 => [9, 7, 6, 5, 4, 3, 2, 1, 3, 0, 11, 10, 0, 0, 0, 11]
  | 8 => [11, 5, 4, 10, 2, 1, 9, 7, 0, 6, 3, 0, 11, 0, 0, 3]
  | 9 => [3, 4, 5, 6, 7, 9, 1, 2, 0, 3, 0, 0, 10, 11, 11, 0]
  | 10 => [9, 7, 6, 5, 4, 3, 2, 1, 10, 0, 0, 3, 0, 11, 11, 0]
  | _ => []

private def missing : Nat → Nat
  | 0 => 14
  | 1 => 12
  | 2 => 10
  | 3 => 8
  | 4 => 13
  | 5 => 11
  | 6 => 9
  | 7 => 12
  | 8 => 8
  | 9 => 10
  | 10 => 9
  | _ => 0

def inside (k : Fin 11) (x : Vertex) : Bool := (mask k.val).testBit x.val

private def lookup : List Nat → Nat → Nat
  | [], _ => 0
  | y::_, 0 => y
  | _::ys, n+1 => lookup ys n

def image (k : Fin 11) (x : Vertex) : Host :=
  ⟨(lookup (table k.val) x.val)%14, Nat.mod_lt _ (by decide)⟩

def omitted (k : Fin 11) : Vertex := ⟨(missing k.val)%16, Nat.mod_lt _ (by decide)⟩

/-- Keep all eight original core vertices and the six hexagon vertices. -/
def embed (x : Host) : Vertex := ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

def targetEdge (a b : Host) : Bool := edge (embed a) (embed b)

/-- Each domain omits an actual original vertex. -/
theorem omitted_inactive : ∀ k : Fin 11, inside k (omitted k) = false := by
  decide +kernel

/-- Every edge with both ends in the original domain maps to an edge of the fourteen-vertex target. -/
theorem original_edges : ∀ (k : Fin 11) (u v : Vertex),
    inside k u = true → inside k v = true → edge u v = true →
      targetEdge (image k u) (image k v) = true := by
  decide +kernel

/-- Composition for any graph presented by its adjacency relation. -/
theorem map_to_double_deletion {X : Type} (R : X → X → Prop)
    (k : Fin 11) (f : X → Vertex) (support : ∀ u, inside k (f u) = true)
    (preserves : ∀ u v, R u v → edge (f u) (f v) = true) :
    ∃ h : X → Host, ∀ u v, R u v → targetEdge (h u) (h v) = true :=
  ⟨fun u => image k (f u), fun u v e => original_edges k _ _ (support u) (support v) (preserves u v e)⟩

end VegaBispoMaps
#print axioms VegaBispoMaps.omitted_inactive
#print axioms VegaBispoMaps.original_edges
#print axioms VegaBispoMaps.map_to_double_deletion
