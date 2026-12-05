import Geodesic

namespace W402

open SimpleGraph

def pathLabel (d j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = d then 1 else j+1

def pathPosition (d name : ℕ) : ℕ :=
  if name = 0 then 0 else if name = 1 then d else name-1

theorem position_label (d j : ℕ) :
    pathPosition d (pathLabel d j) = j := by
  by_cases start : j = 0
  · simp [pathLabel,pathPosition,start]
  by_cases finish : j = d
  · simp [pathLabel,pathPosition,start,finish]
  · have large : j+1 ≠ 1 := by omega
    simp [pathLabel,pathPosition,start,finish,large]

theorem label_position {d name : ℕ} (positive : 0 < d) (bound : name ≤ d) :
    pathLabel d (pathPosition d name) = name := by
  by_cases start : name = 0
  · simp [pathLabel,pathPosition,start]
  by_cases last : name = 1
  · simp [pathLabel,pathPosition,last,positive.ne']
  · have first : name-1 ≠ 0 := by omega
    have final : name-1 ≠ d := by omega
    simp [pathLabel,pathPosition,start,last,first,final] <;> omega

theorem position_le {d name : ℕ} (bound : name ≤ d) : pathPosition d name ≤ d := by
  unfold pathPosition
  split <;> first | omega | split <;> omega

def namedPathEdges (d : ℕ) : EdgeList :=
  (List.range d).map fun j => (pathLabel d j,pathLabel d (j+1))

theorem named_path_adj {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {u v : ℕ}
    (edge : edgeBit (namedPathEdges p.length) u v = true) :
    G.Adj (p.getVert (pathPosition p.length u)) (p.getVert (pathPosition p.length v)) := by
  have sides : (u,v) ∈ namedPathEdges p.length ∨ (v,u) ∈ namedPathEdges p.length := by
    simpa [edgeBit] using edge
  have step {x y : ℕ} (h : (x,y) ∈ namedPathEdges p.length) :
      G.Adj (p.getVert (pathPosition p.length x)) (p.getVert (pathPosition p.length y)) := by
    obtain ⟨j,inside,eq⟩ := List.mem_map.mp h
    have less := List.mem_range.mp inside
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp only [position_label]
    exact p.adj_getVert_succ less
  exact sides.elim step (fun h => (step h).symm)

theorem named_path_embedding {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (positive : 0 < p.length) :
    Function.Injective (fun i : Fin (p.length+1) => p.getVert (pathPosition p.length i.val)) := by
  intro i j eq
  have hi : i.val ≤ p.length := by have := i.isLt; omega
  have hj : j.val ≤ p.length := by have := j.isLt; omega
  have ranks := congrArg (G.dist a) eq
  rw [geodesic_position p geod _ (position_le hi),geodesic_position p geod _ (position_le hj)] at ranks
  have labels := congrArg (pathLabel p.length) ranks
  rw [label_position positive hi,label_position positive hj] at labels
  exact Fin.ext labels

end W402
