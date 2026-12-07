import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card

/-! The first two distance layers around a degree-two root with cubic
neighbors. Square-freeness separates the new vertices on opposite sides. -/
namespace W402.BallStem
open SimpleGraph

theorem extend_pair {V : Type*} [DecidableEq V] {s : Finset V} {x y : V}
    (size : s.card = 3) (hx : x ∈ s) (hy : y ∈ s) (different : x ≠ y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ s = {x,y,z} := by
  have small : ({x,y} : Finset V).card < s.card := by simp [different,size]
  obtain ⟨z,hz,missing⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  have zx : z ≠ x := by
    rintro rfl
    exact missing (Finset.mem_insert_self _ _)
  have zy : z ≠ y := by
    rintro rfl
    exact missing (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have sub : ({x,y,z} : Finset V) ⊆ s := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  refine ⟨z,zx,zy,(Finset.eq_of_subset_of_card_le sub ?_).symm⟩
  simp [size,different,zx.symm,zy.symm]

theorem extend_one {V : Type*} [DecidableEq V] {s : Finset V} {x : V}
    (size : s.card = 3) (hx : x ∈ s) :
    ∃ y z, y ≠ x ∧ z ≠ x ∧ z ≠ y ∧ s = {x,y,z} := by
  obtain ⟨y,hy,diff⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) x
  obtain ⟨z,zx,zy,all⟩ := extend_pair size hx hy diff.symm
  exact ⟨y,z,diff,zx,zy,all⟩

structure TriangleStem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (root : V) where
  x : V
  y : V
  u : V
  v : V
  distinct : [root,x,y,u,v].Nodup
  rootNeighbors : G.neighborFinset root = {x,y}
  leftNeighbors : G.neighborFinset x = {root,y,u}
  rightNeighbors : G.neighborFinset y = {root,x,v}

structure OpenStem {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (root : V) where
  x : V
  y : V
  u : V
  v : V
  w : V
  z : V
  distinct : [root,x,y,u,v,w,z].Nodup
  rootNeighbors : G.neighborFinset root = {x,y}
  leftNeighbors : G.neighborFinset x = {root,u,v}
  rightNeighbors : G.neighborFinset y = {root,w,z}

theorem classify {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (root : V) (two : G.degree root = 2)
    (three : ∀ x, G.Adj root x → G.degree x = 3)
    (unique : ∀ x y v w, x ≠ y → G.Adj x v → G.Adj y v → G.Adj x w → G.Adj y w → v = w) :
    Nonempty (TriangleStem G root) ∨ Nonempty (OpenStem G root) := by
  have count := (G.card_neighborFinset_eq_degree root).trans two
  obtain ⟨x,y,diff,rootN⟩ := Finset.card_eq_two.mp count
  have rx : G.Adj root x := (G.mem_neighborFinset root x).mp
    (rootN.symm ▸ Finset.mem_insert_self _ _)
  have ry : G.Adj root y := (G.mem_neighborFinset root y).mp
    (rootN.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  have xc := (G.card_neighborFinset_eq_degree x).trans (three x rx)
  have yc := (G.card_neighborFinset_eq_degree y).trans (three y ry)
  have xr := (G.mem_neighborFinset x root).mpr rx.symm
  have yr := (G.mem_neighborFinset y root).mpr ry.symm
  have separate (a b : V) (xa : G.Adj x a) (yb : G.Adj y b) (ar : a ≠ root) : a ≠ b := by
    rintro rfl
    exact ar (unique x y a root diff xa yb rx.symm ry.symm)
  by_cases joined : G.Adj x y
  · obtain ⟨u,ur,uy,left⟩ := extend_pair xc xr ((G.mem_neighborFinset x y).mpr joined) ry.ne
    obtain ⟨v,vr,vx,right⟩ := extend_pair yc yr ((G.mem_neighborFinset y x).mpr joined.symm) rx.ne
    have xu : G.Adj x u := (G.mem_neighborFinset x u).mp (by simp [left])
    have yv : G.Adj y v := (G.mem_neighborFinset y v).mp (by simp [right])
    have uv := separate u v xu yv ur
    exact Or.inl ⟨⟨x,y,u,v,by simp [rx.ne,ry.ne,ur.symm,vr.symm,diff,xu.ne,vx.symm,uy.symm,yv.ne,uv],
      rootN,left,right⟩⟩
  · obtain ⟨u,v,ur,vr,vu,left⟩ := extend_one xc xr
    obtain ⟨w,z,wr,zr,zw,right⟩ := extend_one yc yr
    have xu : G.Adj x u := (G.mem_neighborFinset x u).mp (by simp [left])
    have xv : G.Adj x v := (G.mem_neighborFinset x v).mp (by simp [left])
    have yw : G.Adj y w := (G.mem_neighborFinset y w).mp (by simp [right])
    have yz : G.Adj y z := (G.mem_neighborFinset y z).mp (by simp [right])
    have uy : u ≠ y := fun h => joined (h ▸ xu)
    have vy : v ≠ y := fun h => joined (h ▸ xv)
    have wx : w ≠ x := fun h => joined (h ▸ yw.symm)
    have zx : z ≠ x := fun h => joined (h ▸ yz.symm)
    have uw := separate u w xu yw ur
    have uz := separate u z xu yz ur
    have vw := separate v w xv yw vr
    have vz := separate v z xv yz vr
    exact Or.inr ⟨⟨x,y,u,v,w,z,by
      simp [rx.ne,ry.ne,ur.symm,vr.symm,wr.symm,zr.symm,diff,xu.ne,xv.ne,wx.symm,zx.symm,
        uy.symm,vy.symm,yw.ne,yz.ne,vu.symm,uw,uz,vw,vz,zw.symm],rootN,left,right⟩⟩

end W402.BallStem
#print axioms W402.BallStem.extend_pair
#print axioms W402.BallStem.extend_one
#print axioms W402.BallStem.classify
