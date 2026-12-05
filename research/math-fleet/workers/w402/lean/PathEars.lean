import DistanceBound
import GeodesicPlacement

namespace W402

open SimpleGraph

/-- A shortest path between the two marks, together with an exterior neighbor
at each position. Two exterior neighbors can coincide only at consecutive
positions in a square-free graph. -/
structure PathEars {V : Type*} (G : SimpleGraph V) (a b : V) (d : ℕ) where
  path : ℕ → V
  ear : ℕ → V
  left : path 0 = a
  right : path d = b
  step : ∀ i < d, G.Adj (path i) (path (i+1))
  distinct : ∀ i ≤ d, ∀ j ≤ d, path i = path j → i = j
  separate : ∀ i ≤ d, ∀ j ≤ d, ear i ≠ path j
  attached : ∀ i ≤ d, G.Adj (path i) (ear i)
  close : ∀ i ≤ d, ∀ j ≤ d, ear i = ear j → i ≤ j+1 ∧ j ≤ i+1

theorem ears_of_geodesic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (unique : UniqueCommon G) {a b : V} (p : G.Walk a b) (geod : p.length = G.dist a b)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) :
    Nonempty (PathEars G a b p.length) := by
  classical
  have pick (i : ℕ) (hi : i ≤ p.length) := neighbor_off_geodesic G p geod floor ordinary i hi
  let ear (i : ℕ) : V := if hi : i ≤ p.length then Classical.choose (pick i hi) else a
  have facts (i : ℕ) (hi : i ≤ p.length) :
      ear i ∉ p.support ∧ G.Adj (p.getVert i) (ear i) := by
    simpa only [ear,dif_pos hi] using Classical.choose_spec (pick i hi)
  have ends := walk_end_positions p
  refine ⟨⟨p.getVert,ear,ends.1,ends.2,(fun i hi => p.adj_getVert_succ hi),?_,?_,?_,?_⟩⟩
  · intro i hi j hj same
    have ranks := congrArg (G.dist a) same
    rwa [geodesic_position p geod i hi,geodesic_position p geod j hj] at ranks
  · intro i hi j hj same
    apply (facts i hi).1
    rw [same]
    exact path_position_mem p j
  · intro i hi
    exact (facts i hi).2
  · intro i hi j hj same
    apply outside_positions unique p geod (facts i hi).1 hi hj (facts i hi).2
    rw [same]
    exact (facts j hj).2

theorem connected_path_ears {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (unique : UniqueCommon G) {a b : V} (conn : G.Connected) (d : ℕ)
    (distance : G.dist a b = d) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) : Nonempty (PathEars G a b d) := by
  obtain ⟨p,_,geod⟩ := conn.exists_path_of_dist a b
  have ears := ears_of_geodesic G unique p geod floor ordinary
  rwa [geod,distance] at ears

end W402
