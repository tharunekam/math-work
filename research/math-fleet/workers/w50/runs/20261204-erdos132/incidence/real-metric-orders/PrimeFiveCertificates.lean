import Mathlib

namespace Erdos132.PrimeFive

def pairs (n : Nat) : List (Nat × Nat) := do
  let i ← List.range n
  let j ← List.range n
  if i<j then pure (i,j) else []

def table : List (List Nat) := [
  [0,0,0,0,0,0,1,0,0,1,2,1,0,1,0,1,2,0,2,1,0,2,0,1,2,0,3,3],
  [0,0,1,0,2,1,3,0,0,2,3,2,1,2,1,1,3,2,3,2,1,2,1,2,2,2,2,2],
  [0,0,1,1,2,2,3,2,1,3,0,3,2,3,1,3,0,2,2,3,0,0,0,3,0,2,0,0],
  [0,0,1,2,0,0,2,1,0,2,0,3,0,0,0,3,0,2,0,3,3,0,0,1,2,3,1,0],
  [0,1,1,1,1,2,2,1,1,0,0,1,1,3,1,2,1,3,2,1,3,1,0,0,1,1,0,2],
  [0,1,1,1,1,2,2,1,1,2,2,1,1,0,2,1,1,2,1,2,2,1,2,3,2,2,3,2],
  [0,1,1,2,2,3,3,0,0,0,0,0,0,2,1,3,3,2,3,1,2,3,3,2,1,1,2,1],
  [0,1,1,2,2,3,3,2,2,1,1,3,3,3,0,3,2,1,3,0,1,2,3,1,2,2,1,0],
  [0,1,2,0,0,3,1,0,1,0,2,1,2,3,2,3,2,1,0,3,1,2,1,2,3,2,2,2],
  [0,1,2,0,1,2,3,3,2,1,0,3,1,1,0,2,3,2,3,3,0,1,3,2,2,1,0,0],
  [0,1,2,0,3,3,2,2,1,0,3,2,3,0,3,0,2,3,3,0,3,2,2,3,3,3,3,3],
  [0,1,2,2,3,1,0,2,2,1,3,3,0,3,0,0,1,3,3,1,0,3,0,3,3,3,3,3],
  [0,1,2,2,3,3,0,1,1,3,2,3,0,3,0,0,2,3,2,3,0,3,0,3,3,3,3,3],
  [0,1,2,3,2,3,0,2,1,2,3,3,0,0,2,1,0,1,1,2,0,1,0,1,1,1,1,1]]

def disjointTriple (w : List Nat) (c : Nat) : Bool :=
  let ps := ((pairs 8).zip w).filter fun e => e.2 == c
  let vs := ps.flatMap fun e => [e.1.1, e.1.2]
  decide (ps.length = 3 ∧ vs.Nodup)

theorem four_distance_words :
    table.length = 14 ∧ table.all (fun w =>
      decide (w.length=28) && (List.range 4).all (fun c => !(disjointTriple w c))) = true := by decide

def bitEdges (n mask : Nat) : List (Nat × Nat) :=
  (((pairs n).zipIdx).filter fun e => mask.testBit e.2).map Prod.fst

def edge (es : List (Nat × Nat)) (i j : Nat) : Bool :=
  es.contains (min i j,max i j)

def triangleFree (n : Nat) (es : List (Nat × Nat)) : Bool :=
  (List.range n).all fun i => (List.range i).all fun j =>
    (List.range j).all fun k => !(edge es i j && edge es j k && edge es i k)

def codegreeTwo (n : Nat) (es : List (Nat × Nat)) : Bool :=
  (pairs n).all fun (i,j) =>
    decide (((List.range n).filter (fun k => edge es i k && edge es j k)).length ≤ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_unit_graph :
    (List.range 6).all (fun n => (List.range (2^(n*(n-1)/2))).all (fun m =>
      let es := bitEdges n m
      if es.length ≤ n then true else !(triangleFree n es && codegreeTwo n es))) = true := by decide

theorem no_sixth_root (x : ZMod 5) : x^2-x+1≠0 := by
  fin_cases x <;> decide

/-- A union of at most six chosen sites can be supplemented by one site
of each missing double-or-singleton child while keeping eight sites. -/
theorem eight_site_cover {m children : ℕ} (hm : m≤6) (hc : m≤2*children)
    (h5 : children≤5) : m+(5-children)≤8 := by omega

theorem five_children_surplus {s : ℕ} (hs : 5≤s) (hu : s≤10)
    (rich : 6*s+2*(s-5)<s*(s-1)) : 8≤s := by
  by_contra! h
  interval_cases s <;> omega

theorem fourth_root_orbit_budget {n m : ℕ} (hn : 0<n)
    (numerous : m*(n+1)≤4*n) : m≤3 := by
  by_contra! h
  have bound : 4*(n+1)≤m*(n+1) := Nat.mul_le_mul_right _ h
  omega

#print axioms four_distance_words
#print axioms small_unit_graph
#print axioms no_sixth_root
#print axioms eight_site_cover
#print axioms five_children_surplus
#print axioms fourth_root_orbit_budget

end Erdos132.PrimeFive
