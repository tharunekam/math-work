import ForcedPropagation
import BitTriangle

namespace W402.EdgeMinimal

open SimpleGraph

/-- Produce candidate exclusions from the current named edge list. The generic
checker separately validates every saturation or cycle certificate it uses. -/
def automaticReasons (n : ℕ) (E : EdgeList) (x : Fin n) : Fin n → Exclusion :=
  let graph := E.foldl (fun graph e =>
    let a := max e.1 e.2
    let b := min e.1 e.2
    graph ||| (1 <<< (a*(a-1)/2+b))) 0
  let matrix := W402.BitTriangle.adjacency graph n
  let row := fun v => (matrix >>> (22*v)) &&& 2097151
  let degree := fun v => (W402.BitTriangle.vertices 21 (row v)).length
  let candidates := W402.BitTriangle.cache matrix x.val (if n < 16 then 6 else 14)
  fun y =>
    if x = y then .loop
    else if (row x.val).testBit y.val then .possible
    else if decide (y.val < 2 ∧ 2 ≤ degree y.val) ||
        (decide (3 ≤ degree y.val) && (W402.BitTriangle.vertices 21 (row y.val)).any
          (fun z => decide (z < 2 ∨ 4 ≤ degree z))) then .saturated
    else match W402.BitParallelReach.search candidates x.val y.val 2 with
      | some path => .ring path
      | none => match W402.BitParallelReach.search candidates x.val y.val 6 with
        | some path => .ring path
        | none =>
          if n < 16 then .possible else
            match W402.BitParallelReach.search candidates x.val y.val 14 with
            | some path => .ring path
            | none => .possible

inductive CompactLeaf where
  | shortage (x : ℕ)
  | deleteVertices (cutMask markMask : ℕ)

/-- Only the forced edge labels and the terminal rule are stored. -/
def expandProgram (n : ℕ) (E : EdgeList) (commands : List (ℕ × ℕ)) (last : CompactLeaf) :
    Option (List (ForcedEdge n) × CapacityLeaf n) :=
  match commands with
  | [] =>
    match last with
    | .shortage x =>
      if h : x < n then
        let vertex : Fin n := ⟨x,h⟩
        some ([],.shortage vertex (automaticReasons n E vertex))
      else none
    | .deleteVertices cut marked => some ([],.deletion cut marked)
  | (x,y)::tail =>
    if h : x < n ∧ y < n then
      let u : Fin n := ⟨x,h.1⟩
      let v : Fin n := ⟨y,h.2⟩
      let step : ForcedEdge n := ⟨u,v,automaticReasons n E u⟩
      (expandProgram n ((x,y)::E) tail last).map fun rest => (step::rest.1,rest.2)
    else none

def compactOK (n bound : ℕ) (E : EdgeList) (commands : List (ℕ × ℕ)) (last : CompactLeaf) : Bool :=
  match expandProgram n E commands last with
  | some (steps,leaf) => propagationOK n bound E steps leaf
  | none => false

theorem compact_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (commands : List (ℕ × ℕ)) (last : CompactLeaf) (ok : compactOK n bound E commands last = true) : Dyadic G := by
  cases result : expandProgram n E commands last with
  | none => simp only [compactOK,result,Bool.false_eq_true] at ok
  | some pair =>
    obtain ⟨steps,leaf⟩ := pair
    have verified : propagationOK n bound E steps leaf = true := by simpa only [compactOK,result] using ok
    exact propagation_sound G p floor ordinary atA atB near independent cap smaller steps leaf verified

#print axioms compact_sound

end W402.EdgeMinimal
