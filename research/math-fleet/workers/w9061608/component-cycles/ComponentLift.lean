import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Push

/-! Lifting short dyadic cycles through components and cut edges. -/

namespace W402.Components
open SimpleGraph

abbrev SmallCycleBound (bound : Nat) : Prop :=
  ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
    3 ≤ Fintype.card X → Fintype.card X ≤ bound → D.card ≤ 2 →
    (∀ v, 2 ≤ H.degree v) → (∀ v ∉ D, 3 ≤ H.degree v) → cycleGraph 4 ⊑ H ∨ cycleGraph 8 ⊑ H

/-- A nonempty neighbor-closed part inherits all its vertices' degrees. -/
set_option maxHeartbeats 1500000 in
theorem closed_part {bound : Nat} (small : SmallCycleBound bound)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M s : Finset V)
    (inhabited : s.Nonempty) (cap : s.card ≤ bound)
    (closed : ∀ x ∈ s, ∀ y, G.Adj x y → y ∈ s) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  let T : Set V := ↑s
  let H := G.induce T
  let D : Finset T := Finset.univ.filter fun x => x.val ∈ M
  have degree (x : T) : H.degree x = G.degree x.val := by
    exact SimpleGraph.degree_induce_of_neighborSet_subset (G := G) (s := T) (v := x)
      (by intro y hy; exact closed x.val x.property y hy)
  let embed : T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have marks : D.card ≤ M.card := by
    have sub : D.map embed ⊆ M := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hx).2
    simpa only [Finset.card_map] using Finset.card_le_card sub
  have minH (x : T) : 2 ≤ H.degree x := by rw [degree]; exact floor _
  have usual (x : T) (outside : x ∉ D) : 3 ≤ H.degree x := by
    rw [degree]
    apply ordinary
    exact fun h => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ x,h⟩)
  obtain ⟨r,hr⟩ := inhabited
  let z : T := ⟨r,hr⟩
  have lower : 3 ≤ Fintype.card T := (minH z).trans_lt (H.degree_lt_card_verts z)
  have upper : Fintype.card T ≤ bound := by simpa [T] using cap
  rcases small T H D lower upper (marks.trans few) minH usual with h | h
  · exact Or.inl (h.trans ⟨SimpleGraph.Copy.induce G T⟩)
  · exact Or.inr (h.trans ⟨SimpleGraph.Copy.induce G T⟩)

/-- A disconnected graph on at most twice the verified order plus one has a small side. -/
theorem disconnected_lift {bound : Nat} (small : SmallCycleBound bound)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (inhabited : 0 < Fintype.card V) (cap : Fintype.card V ≤ 2*bound+1)
    (apart : ¬ G.Connected) (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp inhabited
  let C := G.connectedComponentMk r
  let s := C.supp.toFinset
  have root : r ∈ C.supp := (C.mem_supp_iff r).mpr rfl
  have here : r ∈ s := Set.mem_toFinset.mpr root
  have closed (x : V) (hx : x ∈ s) (y : V) (edge : G.Adj x y) : y ∈ s :=
    Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hx) edge)
  by_cases fits : s.card ≤ bound
  · exact closed_part small G M s ⟨r,here⟩ fits closed few floor ordinary
  · have outside : ∃ w, w ∉ s := by
      by_contra! all
      apply apart
      exact (SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
        ⟨r,fun w => C.reachable_of_mem_supp root (Set.mem_toFinset.mp (all w))⟩
    obtain ⟨w,hw⟩ := outside
    have upper : (sᶜ).card ≤ bound := by rw [Finset.card_compl]; omega
    apply closed_part small G M sᶜ ⟨w, Finset.mem_compl.mpr hw⟩ upper _ few floor ordinary
    intro x hx y edge
    exact Finset.mem_compl.mpr (fun hy => (Finset.mem_compl.mp hx) (closed y hy x edge.symm))

/-- Removing a cut edge of a graph of minimum degree three introduces at most two exceptions. -/
theorem cut_edge_lift {bound : Nat} (small : SmallCycleBound bound)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (edge : G.Adj a b)
    (cut : ¬ (G.deleteEdges {s(a,b)}).Connected) (cap : Fintype.card V ≤ 2*bound+1)
    (high : ∀ v, 3 ≤ G.degree v) : cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  let H := G.deleteEdges {s(a,b)}
  have left : H.neighborFinset a = (G.neighborFinset a).erase b := by
    ext v
    simp [H, edge.ne, and_comm]
  have right : H.neighborFinset b = (G.neighborFinset b).erase a := by
    ext v
    simp [H, edge.ne.symm, and_comm]
  have atA : H.degree a = G.degree a - 1 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr edge)] using congrArg Finset.card left
  have atB : H.degree b = G.degree b - 1 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem ((G.mem_neighborFinset b a).mpr edge.symm)] using congrArg Finset.card right
  have rest (v : V) (va : v ≠ a) (vb : v ≠ b) : 3 ≤ H.degree v := by
    have eq : H.neighborFinset v = G.neighborFinset v := by ext w; simp [H,va,vb]
    have degrees : H.degree v = G.degree v := by
      simpa only [SimpleGraph.card_neighborFinset_eq_degree] using congrArg Finset.card eq
    rw [degrees]
    exact high v
  have floorH (v : V) : 2 ≤ H.degree v := by
    by_cases va : v = a
    · subst v; have := high a; omega
    by_cases vb : v = b
    · subst v; have := high b; omega
    exact (by decide : 2 ≤ 3).trans (rest v va vb)
  have marked : ({a,b} : Finset V).card ≤ 2 := by simp [edge.ne]
  have ordinaryH (v : V) (outside : v ∉ ({a,b} : Finset V)) : 3 ≤ H.degree v := by
    have different : v ≠ a ∧ v ≠ b := by simpa using outside
    exact rest v different.1 different.2
  have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  rcases disconnected_lift small H {a,b} positive cap cut marked floorH ordinaryH with h | h
  · exact Or.inl (h.mono_right (G.deleteEdges_le _))
  · exact Or.inr (h.mono_right (G.deleteEdges_le _))

end W402.Components
