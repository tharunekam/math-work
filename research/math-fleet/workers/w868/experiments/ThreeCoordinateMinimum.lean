import W868Draft.ThreeCoordinateObstruction

set_option autoImplicit false
set_option warningAsError true

namespace W868.ThreeCoordinate
open SimpleGraph W868.WidthTwoMinimum W868.TriangleRealization

theorem own_face {V : Type*} [DecidableEq V] (G : SimpleGraph V) {i j k : V}
    (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
    RepresentsFace G {i,j} {i,k} {j,k} := by
  let Q : Finset V := {i,j,k}
  have side {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (ne : a ≠ b) :
      ({a,b} : Finset V) ∈ Q.powersetCard 2 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, by simp [ne]⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · cases h
      exact ha
    · obtain rfl := Finset.mem_singleton.mp h
      exact hb
  have ai : i ∈ Q := by simp [Q]
  have aj : j ∈ Q := by simp [Q]
  have ak : k ∈ Q := by simp [Q]
  refine ⟨Q, is3Clique_triple_iff.mpr ⟨ij,ik,jk⟩, side ai aj ij.ne,
    side ai ak ik.ne, side aj ak jk.ne, ?_, ?_, ?_⟩
  · intro h
    have m : j ∈ ({i,j} : Finset V) := by simp
    rw [h] at m
    simp [ij.ne.symm,jk.ne] at m
  · intro h
    have m : i ∈ ({i,j} : Finset V) := by simp
    rw [h] at m
    simp [ij.ne,ik.ne] at m
  · intro h
    have m : i ∈ ({i,k} : Finset V) := by simp
    rw [h] at m
    simp [ij.ne,ik.ne] at m

theorem realize_of_global_point {n m : ℕ} (T : Template n m) (avoid : T.AvoidsFour)
    (p : Fin m → Bool) (all : ∀ i j, T.graph.Adj i j → T.Active p i j) :
    T.JointlyRealizable := by
  have free : T.graph.CliqueFree 4 := by
    by_contra bad
    obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 4).mp bad
    have edge (i j : Fin 4) (ne : i ≠ j) := all (f i) (f j) (f.toHom.map_adj ne)
    exact avoid p (f 0) (f 1) (f 2) (f 3) (edge 0 1 (by decide))
      (edge 0 2 (by decide)) (edge 0 3 (by decide)) (edge 1 2 (by decide))
      (edge 1 3 (by decide)) (edge 2 3 (by decide))
  refine ⟨Fin n,T.graph,fun i j => {i,j},free,fun i j => Finset.pair_comm i j,?_⟩
  exact fun _ _ _ _ a b c => own_face T.graph a.1 b.1 c.1

theorem two_coordinates_realizable {n m : ℕ} (T : Template n m) (size : m ≤ 2)
    (avoid : T.AvoidsFour) : T.JointlyRealizable := by
  let p (q : Fin m) : Bool := decide (q.val ≠ 0)
  apply realize_of_global_point T avoid p
  intro i j ij
  have order := T.ordered i j ij
  have leftBound := (T.roles i j).1.isLt
  have rightBound := (T.roles i j).2.isLt
  have left : (T.roles i j).1.val = 0 := by omega
  have right : (T.roles i j).2.val ≠ 0 := by omega
  exact ⟨ij, by simp [p,left], by simp [p,right]⟩

def dimensionSizes : Set ℕ :=
  {m | ∃ (n : ℕ) (T : Template n m), T.AvoidsFour ∧ ¬T.JointlyRealizable}

theorem least_dimension : IsLeast dimensionSizes 3 := by
  refine ⟨⟨5,template,avoids_four,not_jointly_realizable⟩,?_⟩
  rintro m ⟨n,T,avoid,bad⟩
  by_contra h
  exact bad (two_coordinates_realizable T (by omega) avoid)
end W868.ThreeCoordinate
#print axioms W868.ThreeCoordinate.own_face
#print axioms W868.ThreeCoordinate.two_coordinates_realizable
#print axioms W868.ThreeCoordinate.least_dimension
