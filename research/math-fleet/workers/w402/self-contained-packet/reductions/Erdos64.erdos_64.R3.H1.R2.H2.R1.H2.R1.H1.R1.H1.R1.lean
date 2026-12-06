import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.Tactic
import Mathlib.Tactic.Push

/-! The bounded dyadic-cycle step reduces by strict induction on graph order and by the distance between the two distinguished vertices. -/

namespace W402

open SimpleGraph

/-- Extend the exceptional set to two distinct named vertices.  Every remaining
vertex has the higher degree bound, including when the original set was empty. -/
theorem mark_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 2 ≤ Fintype.card V) (few : M.card ≤ 2)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    ∃ a b : V, a ≠ b ∧ ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v := by
  classical
  have bound : 2 ≤ (Finset.univ : Finset V).card := by simpa using many
  obtain ⟨P, extend, _, size⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ M) few bound
  obtain ⟨a, b, ab, hp⟩ := Finset.card_eq_two.mp size
  refine ⟨a, b, ab, ?_⟩
  intro v va vb
  apply ordinary v
  intro h
  have inside := extend h
  simp [hp, va, vb] at inside

/-- Any list of names shorter than the degree misses an actual neighbor.
Previously excluded names can be arbitrary and can repeat. -/
theorem missing_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (excluded : List V) (short : excluded.length < G.degree v) :
    ∃ w, G.Adj v w ∧ w ∉ excluded := by
  classical
  by_contra! bad
  have sub : G.neighborFinset v ⊆ excluded.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (bad w ((G.mem_neighborFinset v w).mp hw))
  have bound := (Finset.card_le_card sub).trans excluded.toFinset_card_le
  rw [SimpleGraph.card_neighborFinset_eq_degree] at bound
  omega

/-- One edge suffices for a complete branching step.  The additional endpoint
is old, or extends the current injection while respecting the vertex budget. -/
theorem grow_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (xs excluded : List V) (names : xs.Nodup)
    (short : excluded.length < G.degree v) :
    (∃ w ∈ xs, G.Adj v w ∧ w ∉ excluded) ∨
    (∃ w, w ∉ xs ∧ G.Adj v w ∧ w ∉ excluded ∧
      (xs ++ [w]).Nodup ∧ xs.length < Fintype.card V) := by
  classical
  obtain ⟨w, edge, unused⟩ := missing_neighbor G v excluded short
  by_cases old : w ∈ xs
  · exact Or.inl ⟨w, old, edge, unused⟩
  · have fresh : (xs ++ [w]).Nodup := by
      rw [List.nodup_append]
      refine ⟨names, by simp, ?_⟩
      intro a ha b hb eq
      have bw : b = w := List.mem_singleton.mp hb
      exact old (eq.trans bw ▸ ha)
    have bound := Finset.card_le_univ (xs ++ [w]).toFinset
    rw [List.toFinset_card_of_nodup fresh, List.length_append] at bound
    change xs.length + 1 ≤ Fintype.card V at bound
    exact Or.inr ⟨w, old, edge, unused, fresh, by omega⟩

end W402

namespace W402

open SimpleGraph

/- The following two cycle constructions are from the canonical Erdős 64 R4
reduction. The W402 parent has a different reduction ancestry. -/
theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut

end W402

namespace W402

open SimpleGraph

/-- A disconnected counterexample contains a strictly smaller connected component
which satisfies the same degree hypotheses with at most two marked vertices. -/
theorem reduce_disconnected {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (notConnected : ¬ G.Connected)
    (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let C := G.connectedComponentMk r
  let H := G.induce C.supp
  let S : Finset C.supp := Finset.univ.filter fun x => x.val ∈ M
  have degree (x : C.supp) : H.degree x = G.degree x.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro y hy
    exact C.mem_supp_of_adj_mem_supp x.property hy
  let embed : C.supp ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have marks : S.card ≤ M.card := by
    have incl : S.map embed ⊆ M := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hx).2
    simpa only [Finset.card_map] using Finset.card_le_card incl
  have restrictedFloor (x : C.supp) : 2 ≤ H.degree x := by rw [degree]; exact floor _
  have restrictedOrdinary (x : C.supp) (notMarked : x ∉ S) : 3 ≤ H.degree x := by
    rw [degree]
    apply ordinary
    intro inM
    exact notMarked (Finset.mem_filter.mpr ⟨Finset.mem_univ x, inM⟩)
  let center : C.supp := ⟨r, (C.mem_supp_iff r).mpr rfl⟩
  have lower : 3 ≤ Fintype.card C.supp :=
    (restrictedFloor center).trans_lt (H.degree_lt_card_verts center)
  have missed : ∃ w, w ∉ C.supp := by
    by_contra! all
    exact notConnected ((SimpleGraph.connected_iff_exists_forall_reachable (G := G)).mpr
      ⟨r,fun w => C.reachable_of_mem_supp center.property (all w)⟩)
  obtain ⟨w,miss⟩ := missed
  have proper : Fintype.card C.supp < Fintype.card V := Fintype.card_subtype_lt miss
  obtain ⟨k,hk,cycle⟩ := ih C.supp H S lower proper (marks.trans few)
    restrictedFloor restrictedOrdinary
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G C.supp⟩⟩

end W402

namespace W402

open SimpleGraph

/-- If all lost neighbors coincide, restriction to an induced subgraph costs
at most one unit of degree. -/
theorem loss_at_most_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] (v : s) (w : V)
    (keep : ∀ x, G.Adj v.val x → x ≠ w → x ∈ s) :
    G.degree v.val ≤ (G.induce s).degree v + 1 := by
  classical
  let kept := G.neighborFinset v.val ∩ s.toFinset
  have same : kept.card = (G.induce s).degree v := by
    change (G.neighborFinset v.val ∩ s.toFinset).card = _
    rw [← SimpleGraph.map_neighborFinset_induce (G := G) v,Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree]
  have incl : G.neighborFinset v.val ⊆ insert w kept := by
    intro x hx
    by_cases eq : x = w
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · have inside := keep x ((G.mem_neighborFinset v.val x).mp hx) eq
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx,by simpa using inside⟩)
  have result := (Finset.card_le_card incl).trans (Finset.card_insert_le w kept)
  simpa only [SimpleGraph.card_neighborFinset_eq_degree,same] using result

/-- Adjacent degree-two vertices with different exterior neighbors can both
be deleted. Their two exterior neighbors are the only possible new exceptions. -/
theorem delete_adjacent_pair {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x y : V} (xy : x ≠ y) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (atA : ∀ z, G.Adj a z → z = b ∨ z = x) (atB : ∀ z, G.Adj b z → z = a ∨ z = y)
    (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let s : Set V := {z | z ≠ a ∧ z ≠ b}
  let H := G.induce s
  let x' : s := ⟨x,xa,xb⟩
  let y' : s := ⟨y,ya,yb⟩
  let D : Finset s := {x',y'}
  have boundary (z : s) (w : V) (adj : G.Adj z.val w) (outside : w ∉ s) :
      (w = a ∧ z.val = x) ∨ (w = b ∧ z.val = y) := by
    by_cases wa : w = a
    · subst w
      exact Or.inl ⟨rfl,(atA z.val adj.symm).resolve_left z.property.2⟩
    · have wb : w = b := by
        by_contra ne
        exact outside ⟨wa,ne⟩
      subst w
      exact Or.inr ⟨rfl,(atB z.val adj.symm).resolve_left z.property.1⟩
  have floor (z : s) : 2 ≤ H.degree z := by
    have high := ordinary z.val z.property.1 z.property.2
    have loss : G.degree z.val ≤ H.degree z + 1 := by
      by_cases zx : z.val = x
      · apply loss_at_most_one G s z a
        intro w adj wa
        by_contra outside
        rcases boundary z w adj outside with ha | hb
        · exact wa ha.1
        · exact xy (zx.symm.trans hb.2)
      · apply loss_at_most_one G s z b
        intro w adj wb
        by_contra outside
        rcases boundary z w adj outside with ha | hb
        · exact zx ha.2
        · exact wb hb.1
    omega
  have high (z : s) (absent : z ∉ D) : 3 ≤ H.degree z := by
    have noOutside : G.neighborSet z.val ⊆ s := by
      intro w adj
      by_contra outside
      apply absent
      rcases boundary z w adj outside with ha | hb
      · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext ha.2))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext hb.2))
    have eq : H.degree z = G.degree z.val := SimpleGraph.degree_induce_of_neighborSet_subset noOutside
    rw [eq]
    exact ordinary z.val z.property.1 z.property.2
  have few : D.card ≤ 2 := by
    simpa [D] using Finset.card_insert_le x' ({y'} : Finset s)
  have small : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := a) (by simp [s])
  have many : 3 ≤ Fintype.card s := by
    have h := (floor x').trans_lt (H.degree_lt_card_verts x')
    omega
  obtain ⟨k,hk,cycle⟩ := ih s H D many small few floor high
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402

namespace W402

open SimpleGraph

/-- A side whose vertices have no external neighbors except at one distinguished
vertex is itself a near-cubic graph if that vertex retains at least two neighbors. -/
theorem one_boundary_reduction
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (S : Finset X), 3 ≤ Fintype.card X → Fintype.card X < Fintype.card V →
      S.card ≤ 2 → (∀ x, 2 ≤ H.degree x) → (∀ x ∉ S, 3 ≤ H.degree x) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H))
    (s : Set V) [DecidablePred (· ∈ s)] (z : s)
    (sideSmaller : Fintype.card s < Fintype.card V) (boundary : 2 ≤ (G.induce s).degree z)
    (closed : ∀ x : s, x ≠ z → G.neighborSet x.val ⊆ s)
    (marks : (M.filter fun x => x ∈ s ∧ x ≠ z.val).card ≤ 1)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let H := G.induce s
  let rest : Finset s := Finset.univ.filter fun x => x ≠ z ∧ x.val ∈ M
  let marked := insert z rest
  let emb : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have incl : rest.map emb ⊆ M.filter (fun x => x ∈ s ∧ x ≠ z.val) := by
    intro v h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    have data := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨data.2,x.property,fun e => data.1 (Subtype.ext e)⟩
  have restSmall : rest.card ≤ 1 := by
    simpa only [Finset.card_map] using (Finset.card_le_card incl).trans marks
  have two : marked.card ≤ 2 := (Finset.card_insert_le z rest).trans (Nat.succ_le_succ restSmall)
  have eqDegree (x : s) (xz : x ≠ z) : H.degree x = G.degree x.val :=
    SimpleGraph.degree_induce_of_neighborSet_subset (closed x xz)
  have minimum (x : s) : 2 ≤ H.degree x := by
    by_cases xz : x = z
    · exact xz.symm ▸ boundary
    · rw [eqDegree x xz]
      exact floor _
  have outside (x : s) (hm : x ∉ marked) : 3 ≤ H.degree x := by
    have xz : x ≠ z := fun h => hm (Finset.mem_insert.mpr (Or.inl h))
    rw [eqDegree x xz]
    apply ordinary
    intro hx
    apply hm
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x,xz,hx⟩)
  have size : 3 ≤ Fintype.card s := by
    have h := (minimum z).trans_lt (H.degree_lt_card_verts z)
    omega
  obtain ⟨k,hk,cycle⟩ := smaller s H marked size sideSmaller two minimum outside
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402

namespace W402

open SimpleGraph

theorem loss_at_most_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] (v : s) (a b : V)
    (keep : ∀ w, G.Adj v.val w → w ≠ a → w ≠ b → w ∈ s) :
    G.degree v.val ≤ (G.induce s).degree v + 2 := by
  classical
  let kept := G.neighborFinset v.val ∩ s.toFinset
  have same : kept.card = (G.induce s).degree v := by
    change (G.neighborFinset v.val ∩ s.toFinset).card = _
    rw [← SimpleGraph.map_neighborFinset_induce (G := G) v, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
  have incl : G.neighborFinset v.val ⊆ insert a (insert b kept) := by
    intro w hw
    by_cases wa : w = a
    · exact Finset.mem_insert.mpr (Or.inl wa)
    apply Finset.mem_insert_of_mem
    by_cases wb : w = b
    · exact Finset.mem_insert.mpr (Or.inl wb)
    apply Finset.mem_insert_of_mem
    have inside := keep w ((G.mem_neighborFinset v.val w).mp hw) wa wb
    exact Finset.mem_inter.mpr ⟨hw,by simpa using inside⟩
  have total := (Finset.card_le_card incl).trans (Finset.card_insert_le a (insert b kept))
  have inner := Finset.card_insert_le b kept
  rw [SimpleGraph.card_neighborFinset_eq_degree] at total
  rw [same] at inner
  omega

/-- A triangle attached to a vertex of degree at least four can be pruned:
only its attachment loses neighbors, and it retains two. -/
theorem delete_pendant_triangle_high {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x : V} (xa : x ≠ a) (xb : x ≠ b)
    (atA : ∀ z, G.Adj a z → z = b ∨ z = x) (atB : ∀ z, G.Adj b z → z = a ∨ z = x)
    (capacity : 4 ≤ G.degree x) (floor : ∀ z, 2 ≤ G.degree z)
    (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let s : Set V := {z | z ≠ a ∧ z ≠ b}
  let x' : s := ⟨x,xa,xb⟩
  apply one_boundary_reduction V G {a,b} ih s x'
  · exact Fintype.card_subtype_lt (x := a) (by simp [s])
  · have loss := loss_at_most_two G s x' a b (fun _ _ wa wb => ⟨wa,wb⟩)
    change G.degree x ≤ (G.induce s).degree x' + 2 at loss
    omega
  · intro v diff w adj
    constructor
    · intro wa
      subst w
      exact diff (Subtype.ext ((atA v.val adj.symm).resolve_left v.property.2))
    · intro wb
      subst w
      exact diff (Subtype.ext ((atB v.val adj.symm).resolve_left v.property.1))
  · have empty : ({a,b} : Finset V).filter (fun z => z ∈ s ∧ z ≠ x'.val) = ∅ := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,
        iff_false]
      rintro ⟨ha | hb,inside,_⟩
      · exact inside.1 ha
      · exact inside.2 hb
    rw [empty, Finset.card_empty]
    decide
  · exact floor
  · intro z absent
    exact ordinary z (fun za => absent (Finset.mem_insert.mpr (Or.inl za)))
      (fun zb => absent (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr zb)))

/-- If the attachment has degree three, delete the entire pendant triangle.
Its sole surviving neighbor loses only the edge to the attachment. -/
theorem delete_pendant_triangle_low {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x y : V} (ya : y ≠ a) (yb : y ≠ b) (yx : y ≠ x)
    (atA : ∀ z, G.Adj a z → z = b ∨ z = x) (atB : ∀ z, G.Adj b z → z = a ∨ z = x)
    (atX : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = y) (floor : ∀ z, 2 ≤ G.degree z)
    (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let s : Set V := {z | z ≠ a ∧ z ≠ b ∧ z ≠ x}
  let y' : s := ⟨y,ya,yb,yx⟩
  have avoid (v : s) {w : V} (adj : G.Adj v.val w) : w ≠ a ∧ w ≠ b := by
    constructor
    · rintro rfl
      exact (atA v.val adj.symm).elim v.property.2.1 v.property.2.2
    · rintro rfl
      exact (atB v.val adj.symm).elim v.property.1 v.property.2.2
  apply one_boundary_reduction V G {a,b} ih s y'
  · exact Fintype.card_subtype_lt (x := a) (by simp [s])
  · have high := ordinary y ya yb
    have loss := loss_at_most_one G s y' x (fun _ edge diff =>
      ⟨(avoid y' edge).1,(avoid y' edge).2,diff⟩)
    change G.degree y ≤ (G.induce s).degree y' + 1 at loss
    omega
  · intro v diff w adj
    refine ⟨(avoid v adj).1,(avoid v adj).2,?_⟩
    intro wx
    subst w
    have last := ((atX v.val adj.symm).resolve_left v.property.1).resolve_left v.property.2.1
    exact diff (Subtype.ext last)
  · have empty : ({a,b} : Finset V).filter (fun z => z ∈ s ∧ z ≠ y'.val) = ∅ := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,
        iff_false]
      rintro ⟨ha | hb,inside,_⟩
      · exact inside.1 ha
      · exact inside.2.1 hb
    rw [empty, Finset.card_empty]
    decide
  · exact floor
  · intro z absent
    exact ordinary z (fun za => absent (Finset.mem_insert.mpr (Or.inl za)))
      (fun zb => absent (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr zb)))

end W402

namespace W402

open SimpleGraph

/-- Once a known subset contains as many neighbors as the degree, it contains them all. -/
theorem exhausted_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) (present : ∀ z ∈ S, G.Adj v z) (enough : G.degree v ≤ S.card) :
    ∀ z, G.Adj v z → z ∈ S := by
  classical
  have eq : S = G.neighborFinset v := Finset.eq_of_subset_of_card_le
    (by intro z hz; exact (G.mem_neighborFinset v z).mpr (present z hz)) (by simpa using enough)
  intro z edge
  rw [eq]
  exact (G.mem_neighborFinset v z).mpr edge

theorem degree_two_other {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a : V} (degree : G.degree v = 2) (edge : G.Adj v a) :
    ∃ b, G.Adj v b ∧ b ≠ a ∧ ∀ z, G.Adj v z → z = a ∨ z = b := by
  classical
  obtain ⟨b,adj,absent⟩ := missing_neighbor G v [a] (by simp [degree])
  have ba : b ≠ a := by simpa using absent
  have full := exhausted_neighbors G v {a,b} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | last
    · exact edge
    · exact (Finset.mem_singleton.mp last).symm ▸ adj) (by simp [degree,Ne.symm ba])
  exact ⟨b,adj,ba,fun z hz => by simpa using full z hz⟩

theorem degree_three_third {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v a b : V} (degree : G.degree v = 3) (ab : a ≠ b) (va : G.Adj v a) (vb : G.Adj v b) :
    ∃ c, G.Adj v c ∧ c ≠ a ∧ c ≠ b ∧ ∀ z, G.Adj v z → z = a ∨ z = b ∨ z = c := by
  classical
  obtain ⟨c,adj,absent⟩ := missing_neighbor G v [a,b] (by simp [degree])
  have ca : c ≠ a := fun e => absent (by simp [e])
  have cb : c ≠ b := fun e => absent (by simp [e])
  have full := exhausted_neighbors G v {a,b,c} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | right
    · exact va
    rcases Finset.mem_insert.mp right with rfl | last
    · exact vb
    · exact (Finset.mem_singleton.mp last).symm ▸ adj) (by simp [degree,ab,Ne.symm ca,Ne.symm cb])
  exact ⟨c,adj,ca,cb,fun z hz => by simpa using full z hz⟩

/-- In a vertex-minimal counterexample the two genuine degree-two vertices
are never adjacent. This covers both a pendant triangle and a four-vertex path. -/
theorem adjacent_defects_force_cycle {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (ab : G.Adj a b) (lowA : G.degree a = 2) (lowB : G.degree b = 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  obtain ⟨x,ax,xb,atA⟩ := degree_two_other G lowA ab
  obtain ⟨y,byEdge,ya,atB⟩ := degree_two_other G lowB ab.symm
  by_cases same : x = y
  · subst y
    by_cases high : 4 ≤ G.degree x
    · exact delete_pendant_triangle_high G ax.ne.symm xb atA atB high floor ordinary ih
    · have lower := ordinary x ax.ne.symm xb
      have three : G.degree x = 3 := by omega
      obtain ⟨z,xz,za,zb,atX⟩ := degree_three_third G three ab.ne ax.symm byEdge.symm
      exact delete_pendant_triangle_low G za zb xz.ne.symm atA atB atX floor ordinary ih
  · exact delete_adjacent_pair G same ax.ne.symm xb ya byEdge.ne.symm atA atB ordinary ih

end W402

namespace W402

open SimpleGraph

/-- Deleting a vertex of degree one or two costs each of its neighbors at most one degree. -/
theorem delete_small_defect {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (positive : 0 < G.degree a) (degree : G.degree a ≤ 2) (ordinary : ∀ z, z ≠ a → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let s : Set V := {z | z ≠ a}
  let H := G.induce s
  let D : Finset s := Finset.univ.filter fun z => G.Adj a z.val
  let embed : s ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have few : D.card ≤ 2 := by
    have incl : D.map embed ⊆ G.neighborFinset a := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hz
      exact (G.mem_neighborFinset a v.val).mpr ((Finset.mem_filter.mp hv).2)
    exact (by simpa only [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree] using
      Finset.card_le_card incl : D.card ≤ G.degree a).trans degree
  have floor (z : s) : 2 ≤ H.degree z := by
    have high := ordinary z.val z.property
    have loss : G.degree z.val ≤ H.degree z + 1 := loss_at_most_one G s z a (fun _ _ h => h)
    omega
  have high (z : s) (absent : z ∉ D) : 3 ≤ H.degree z := by
    have closed : G.neighborSet z.val ⊆ s := by
      intro w adj
      rintro rfl
      exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj.symm⟩)
    have eq : H.degree z = G.degree z.val := SimpleGraph.degree_induce_of_neighborSet_subset closed
    rw [eq]
    exact ordinary z.val z.property
  obtain ⟨x,ax,_⟩ := missing_neighbor G a [] (by simpa using positive)
  let x' : s := ⟨x,ax.ne.symm⟩
  have small : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := a) (by simp [s])
  have many : 3 ≤ Fintype.card s := (floor x').trans_lt (H.degree_lt_card_verts x')
  obtain ⟨k,hk,cycle⟩ := ih s H D many small few floor high
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

/-- A graph whose only possible degree-two vertex actually has degree two
reduces in order: its two neighbors are the only new possible exceptions. -/
theorem delete_single_defect {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (degree : G.degree a = 2) (ordinary : ∀ z, z ≠ a → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) :=
  delete_small_defect G a (by omega) degree.le ordinary ih

/-- If all degrees are at least four, deleting one arbitrary vertex leaves
a smaller graph of minimum degree three. -/
theorem delete_from_min_four {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (ordinary : ∀ z, 4 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let s : Set V := {z | z ≠ a}
  let H := G.induce s
  have high (z : s) : 3 ≤ H.degree z := by
    have low := ordinary z.val
    have loss : G.degree z.val ≤ H.degree z + 1 := loss_at_most_one G s z a (fun _ _ h => h)
    omega
  have floor (z : s) : 2 ≤ H.degree z := (by decide : 2 ≤ 3).trans (high z)
  obtain ⟨x,ax,_⟩ := missing_neighbor G a [] (by have := ordinary a; simp; omega)
  let x' : s := ⟨x,ax.ne.symm⟩
  have small : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := a) (by simp [s])
  have many : 3 ≤ Fintype.card s := (floor x').trans_lt (H.degree_lt_card_verts x')
  obtain ⟨k,hk,cycle⟩ := ih s H ∅ many small (by simp) floor (fun z _ => high z)
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402

namespace W402

open SimpleGraph

/-- In a graph of minimum degree three, deleting one edge at a degree-three
vertex creates a genuine degree-two mark. Only the other endpoint may become
a second mark, and the two marks are nonadjacent in the spanning subgraph. -/
theorem reduce_no_defects {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (seed : V) (high : ∀ z, 3 ≤ G.degree z)
    (twoCase : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (a b : V), a ≠ b → ¬ H.Adj a b →
      H.degree a = 2 → H.degree b = 2 → (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H))
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  by_cases exist : ∃ a, G.degree a = 3
  · obtain ⟨a,three⟩ := exist
    obtain ⟨b,edge,_⟩ := missing_neighbor G a [] (by simp [three])
    let H := G.deleteEdges {s(a,b)}
    have atA : H.neighborFinset a = (G.neighborFinset a).erase b := by
      ext z
      simp [H,edge.ne,and_comm]
    have atB : H.neighborFinset b = (G.neighborFinset b).erase a := by
      ext z
      simp [H,edge.ne.symm,and_comm]
    have right : H.degree b = G.degree b - 1 := by
      have hb := (G.mem_neighborFinset b a).mpr edge.symm
      simpa only [SimpleGraph.card_neighborFinset_eq_degree,Finset.card_erase_of_mem hb] using
        congrArg Finset.card atB
    have left : H.degree a = 2 := by
      have ha := (G.mem_neighborFinset a b).mpr edge
      simpa only [SimpleGraph.card_neighborFinset_eq_degree,Finset.card_erase_of_mem ha,three] using
        congrArg Finset.card atA
    have rest (z : V) (za : z ≠ a) (zb : z ≠ b) : 3 ≤ H.degree z := by
      have eq : H.neighborFinset z = G.neighborFinset z := by
        ext w
        simp [H,za,zb]
      have degrees : H.degree z = G.degree z := by
        simpa only [SimpleGraph.card_neighborFinset_eq_degree] using congrArg Finset.card eq
      rw [degrees]
      exact high z
    have noEdge : ¬ H.Adj a b := by simp [H]
    have sub : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H) := by
      by_cases low : H.degree b = 2
      · exact twoCase H a b edge.ne noEdge left low rest
      · apply delete_single_defect H a left _ ih
        intro z za
        by_cases zb : z = b
        · subst z
          have := high b
          omega
        · exact rest z za zb
    obtain ⟨k,hk,cycle⟩ := sub
    exact ⟨k,hk,cycle.mono_right (G.deleteEdges_le _)⟩
  · apply delete_from_min_four G seed _ ih
    intro z
    have one := high z
    have diff : G.degree z ≠ 3 := fun h => exist ⟨z,h⟩
    omega

end W402

namespace W402

open SimpleGraph

/-- If the two genuine defects are nonadjacent, every neighbor of either
defect has degree three in a smallest counterexample. A larger degree allows
deletion of the defect while creating at most one new exception. -/
theorem delete_defect_at_large_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b x : V} (ab : a ≠ b) (apart : ¬ G.Adj a b) (atA : G.degree a = 2)
    (ax : G.Adj a x) (spare : 4 ≤ G.degree x) (floor : ∀ z, 2 ≤ G.degree z)
    (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (ih : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  obtain ⟨y,ay,yx,all⟩ := degree_two_other G atA ax
  let s : Set V := {z | z ≠ a}
  let H := G.induce s
  let b' : s := ⟨b,ab.symm⟩
  let y' : s := ⟨y,ay.ne.symm⟩
  let D : Finset s := {b',y'}
  have loss (z : s) : G.degree z.val ≤ H.degree z + 1 :=
    loss_at_most_one G s z a (fun _ _ h => h)
  have same (z : s) (intact : ¬ G.Adj a z.val) : H.degree z = G.degree z.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro w adj
    rintro rfl
    exact intact adj.symm
  have minimum (z : s) : 2 ≤ H.degree z := by
    by_cases zb : z.val = b
    · rw [same z (by simpa [zb] using apart)]
      exact floor _
    · have high := ordinary z.val z.property zb
      have dropped := loss z
      omega
  have high (z : s) (absent : z ∉ D) : 3 ≤ H.degree z := by
    have zb : z.val ≠ b := fun h => absent (Finset.mem_insert.mpr (Or.inl (Subtype.ext h)))
    have zy : z.val ≠ y := fun h => absent (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h)))
    by_cases adj : G.Adj a z.val
    · have zx := (all z.val adj).resolve_right zy
      have large : 4 ≤ G.degree z.val := zx.symm ▸ spare
      have dropped := loss z
      omega
    · rw [same z adj]
      exact ordinary z.val z.property zb
  have few : D.card ≤ 2 := by
    simpa [D] using Finset.card_insert_le b' ({y'} : Finset s)
  have lo : 3 ≤ Fintype.card s := (minimum b').trans_lt (H.degree_lt_card_verts b')
  have small : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt (x := a) (by simp [s])
  obtain ⟨k,hk,cycle⟩ := ih s H D lo small few minimum high
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

end W402

namespace W402

open SimpleGraph

/-- Reduction of the original finite problem to connected graphs with exactly
two nonadjacent vertices of degree two. All remaining vertices have degree
at least three; the distinguished vertices need not have been genuine in the input. -/
theorem suffice_two_nonadjacent_bounded (bound : ℕ)
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H))
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ bound) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (D : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      D.card ≤ 2 → (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H) := by
    refine Nat.strong_induction_on n ?_
    intro k ih X _ H _ D count lo hi fewD floorH ordinaryH
    have small (Y : Type) [Fintype Y] (J : SimpleGraph Y) [DecidableRel J.Adj] (S : Finset Y)
        (size : 3 ≤ Fintype.card Y) (less : Fintype.card Y < Fintype.card X)
        (fewS : S.card ≤ 2) (minimum : ∀ z, 2 ≤ J.degree z)
        (rest : ∀ z ∉ S, 3 ≤ J.degree z) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ J) :=
      ih (Fintype.card Y) (by omega) Y J S rfl size (by omega) fewS minimum rest
    have twoCase (J : SimpleGraph X) [DecidableRel J.Adj] (a b : X) (ab : a ≠ b)
        (far : ¬ J.Adj a b) (atA : J.degree a = 2) (atB : J.degree b = 2)
        (rest : ∀ z, z ≠ a → z ≠ b → 3 ≤ J.degree z) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ J) := by
      have base (z : X) : 2 ≤ J.degree z := by
        by_cases za : z = a
        · subst z
          exact atA.ge
        by_cases zb : z = b
        · subst z
          exact atB.ge
        exact (by decide : 2 ≤ 3).trans (rest z za zb)
      by_cases conn : J.Connected
      · by_cases spare : ∃ w, (J.Adj a w ∨ J.Adj b w) ∧ 4 ≤ J.degree w
        · obtain ⟨w,edge,large⟩ := spare
          rcases edge with left | right
          · exact delete_defect_at_large_neighbor J ab far atA left large base rest small
          · exact delete_defect_at_large_neighbor J ab.symm (fun e => far e.symm) atB right large
              base (fun z zb za => rest z za zb) small
        · apply hard X J a b conn ab far atA atB lo hi rest
          intro w edge
          have other : w ≠ a ∧ w ≠ b := by
            rcases edge with left | right
            · exact ⟨left.ne.symm, fun eq => far (eq ▸ left)⟩
            · exact ⟨fun eq => far (eq ▸ right.symm),right.ne.symm⟩
          have low := rest w other.1 other.2
          have upper : ¬ 4 ≤ J.degree w := fun h => spare ⟨w,edge,h⟩
          omega
      · apply reduce_disconnected J {a,b} lo conn _ base _ small
        · simp [ab]
        · intro z hz
          have ne : z ≠ a ∧ z ≠ b := by simpa using hz
          exact rest z ne.1 ne.2
    obtain ⟨a,b,diff,rest⟩ := mark_two H D (by omega) fewD ordinaryH
    have fill {u v : X} (large : H.degree v ≠ 2)
        (outside : ∀ z, z ≠ u → z ≠ v → 3 ≤ H.degree z) : ∀ z, z ≠ u → 3 ≤ H.degree z := by
      intro z zu
      by_cases zv : z = v
      · subst z
        have := floorH v
        omega
      · exact outside z zu zv
    by_cases atA : H.degree a = 2
    · by_cases atB : H.degree b = 2
      · by_cases edge : H.Adj a b
        · exact adjacent_defects_force_cycle H edge atA atB floorH rest small
        · exact twoCase H a b diff edge atA atB rest
      · exact delete_single_defect H a atA (fill atB rest) small
    · have flipped := fun z (zb : z ≠ b) (za : z ≠ a) => rest z za zb
      have away := fill atA flipped
      by_cases atB : H.degree b = 2
      · exact delete_single_defect H b atB away small
      · apply reduce_no_defects H a _ twoCase small
        intro z
        by_cases zb : z = b
        · subst z
          have := floorH b
          omega
        · exact away z zb
  exact allN _ V G M rfl many cap few floor ordinary

end W402

namespace W402.EdgeMinimal

open SimpleGraph

/-- A spanning subgraph can preserve arbitrary feasible lower degree quotas
while every surviving edge has at least one endpoint at its quota. -/
theorem exists_tight_spanning {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      ∀ a b, H.Adj a b →
        quota a = Nat.card (H.neighborSet a) ∨ quota b = Nat.card (H.neighborSet b) := by
  classical
  let admissible (K : SimpleGraph V) := K ≤ G ∧ ∀ v, quota v ≤ Nat.card (K.neighborSet v)
  obtain ⟨H, small⟩ := exists_minimalFor_of_wellFoundedLT admissible
    (fun K : SimpleGraph V => K.edgeSet.ncard) ⟨G, le_rfl, good⟩
  have hH : H ≤ G ∧ ∀ v, quota v ≤ Nat.card (H.neighborSet v) := small.prop
  refine ⟨H, hH.1, hH.2, ?_⟩
  intro a b hab
  by_contra failure
  have aSlack := lt_of_le_of_ne (hH.2 a) (fun h => failure (Or.inl h))
  have bSlack := lt_of_le_of_ne (hH.2 b) (fun h => failure (Or.inr h))
  let J := H.deleteEdges {s(a,b)}
  have sub : J ≤ H := H.deleteEdges_le _
  have gone : ¬ J.Adj a b := by simp [J]
  have less : J < H := lt_of_le_not_ge sub (fun reverse => gone (reverse hab))
  have lostOne (v x : V) (edge : H.Adj v x)
      (eq : J.neighborSet v = H.neighborSet v \ {x}) :
      Nat.card (J.neighborSet v) = Nat.card (H.neighborSet v) - 1 := by
    change (J.neighborSet v).ncard = (H.neighborSet v).ncard - 1
    rw [eq, Set.ncard_sdiff_singleton_of_mem ((H.mem_neighborSet v x).mpr edge)]
  have feasible : admissible J := by
    refine ⟨sub.trans hH.1, ?_⟩
    intro v
    by_cases va : v = a
    · subst v
      have left := lostOne a b hab (by ext z; simp [J, hab.ne, and_comm])
      omega
    by_cases vb : v = b
    · subst v
      have right := lostOne b a hab.symm (by ext z; simp [J, hab.ne.symm, and_comm])
      omega
    have eq : J.neighborSet v = H.neighborSet v := by
      ext z
      simp [J, va, vb]
    exact (hH.2 v).trans_eq (by rw [eq])
  exact small.not_lt feasible (Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono less))

/-- For quotas at most three, vertices of degree at least four form an
independent set in a suitable spanning subgraph with the same quotas. -/
theorem independent_high_vertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (bounded : ∀ v, quota v ≤ 3)
    (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      ∀ a b, H.Adj a b → 4 ≤ Nat.card (H.neighborSet a) → 4 ≤ Nat.card (H.neighborSet b) → False := by
  obtain ⟨H, sub, works, tight⟩ := exists_tight_spanning G quota good
  refine ⟨H, sub, works, ?_⟩
  intro a b edge aHigh bHigh
  rcases tight a b edge with aTight | bTight
  · have := bounded a
    omega
  · have := bounded b
    omega

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

theorem degree_card {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- The bounded dyadic-cycle problem reduces to the connected two-defect cases in
which no two vertices of degree at least four are adjacent. Passing to the
quota-minimal spanning subgraph may disconnect it. That case is discharged by
strict vertex induction on a connected component. -/
theorem suffice_independent_high (bound : ℕ)
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) →
      (∀ x y, H.Adj x y → 4 ≤ H.degree x → 4 ≤ H.degree y → False) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H))
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ bound) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj]
      (S : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      S.card ≤ 2 → (∀ z, 2 ≤ J.degree z) → (∀ z ∉ S, 3 ≤ J.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ J) := by
    refine Nat.strong_induction_on n ?_
    intro order ih X _ J _ S orderX smallX capX fewS floorJ ordinaryJ
    apply W402.suffice_two_nonadjacent_bounded order ?_ X J S smallX orderX.le fewS floorJ ordinaryJ
    intro Y _ F _ a b _ ab far atA atB lo hi ordinaryF nearF
    let quota (z : Y) := if z = a ∨ z = b then 2 else 3
    have boundedQuota (z : Y) : quota z ≤ 3 := by dsimp [quota]; split <;> decide
    have feasible (z : Y) : quota z ≤ Nat.card (F.neighborSet z) := by
      rw [degree_card]
      by_cases za : z = a
      · subst z
        simp [quota, atA]
      by_cases zb : z = b
      · subst z
        simp [quota, atB]
      simpa [quota, za, zb] using ordinaryF z za zb
    obtain ⟨K, sub, keeps, independent⟩ := independent_high_vertices F quota boundedQuota feasible
    have quotaK (z : Y) : quota z ≤ K.degree z := by simpa only [degree_card] using keeps z
    have floorK (z : Y) : 2 ≤ K.degree z := by
      apply le_trans _ (quotaK z)
      dsimp [quota]
      split <;> decide
    have ordinaryK (z : Y) (za : z ≠ a) (zb : z ≠ b) : 3 ≤ K.degree z := by
      simpa [quota, za, zb] using quotaK z
    have degLe (z : Y) : K.degree z ≤ F.degree z := SimpleGraph.degree_le_of_le sub
    have atKA : K.degree a = 2 := le_antisymm ((degLe a).trans_eq atA) (floorK a)
    have atKB : K.degree b = 2 := le_antisymm ((degLe b).trans_eq atB) (floorK b)
    have farK : ¬ K.Adj a b := fun edge => far (sub edge)
    have cycleK : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ K) := by
      by_cases connectedK : K.Connected
      · apply hard Y K a b connectedK ab farK atKA atKB lo (by omega) ordinaryK
        · intro w edge
          have other : w ≠ a ∧ w ≠ b := by
            rcases edge with left | right
            · exact ⟨left.ne.symm, fun eq => farK (eq ▸ left)⟩
            · exact ⟨fun eq => farK (eq ▸ right.symm), right.ne.symm⟩
          have original := nearF w (edge.imp (fun e => sub e) (fun e => sub e))
          exact le_antisymm ((degLe w).trans_eq original) (ordinaryK w other.1 other.2)
        · simpa only [degree_card] using independent
      · apply W402.reduce_disconnected K {a,b} lo connectedK _ floorK _ _
        · simp [ab]
        · intro z hz
          have away : z ≠ a ∧ z ≠ b := by simpa using hz
          exact ordinaryK z away.1 away.2
        · intro Z _ L _ D lower less fewD floorL ordinaryL
          exact ih (Fintype.card Z) (by omega) Z L D rfl lower (by omega) fewD floorL ordinaryL
    obtain ⟨k, hk, ring⟩ := cycleK
    exact ⟨k, hk, ring.mono_right sub⟩
  exact allN _ V G M rfl many cap few floor ordinary

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

/-- Deleting a set of vertices loses exactly the neighbors lying outside the
retained vertex set. -/
theorem degreeLoss {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] (v : s) :
    (G.induce s).degree v + (G.neighborFinset v.val \ s.toFinset).card = G.degree v.val := by
  classical
  have kept : (G.neighborFinset v.val ∩ s.toFinset).card = (G.induce s).degree v := by
    rw [← SimpleGraph.map_neighborFinset_induce (G := G) v, Finset.card_map, card_neighborFinset_eq_degree]
  simpa only [kept, card_neighborFinset_eq_degree] using
    Finset.card_inter_add_card_sdiff (G.neighborFinset v.val) s.toFinset

/-- A nonempty proper vertex deletion can be discharged by the induction
hypothesis when retained vertices can pay for their lost neighbors, with
at most two vertices allowed to retain degree exactly two. -/
theorem delete_with_degree_budget {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [DecidablePred (· ∈ s)]
    (remaining : s) (omitted : ∃ v, v ∉ s) (marked : Finset s) (few : marked.card ≤ 2)
    (budget : s → ℕ) (pays : ∀ z : s, (G.neighborFinset z.val \ s.toFinset).card ≤ budget z)
    (base : ∀ z : s, 2 + budget z ≤ G.degree z.val)
    (rest : ∀ z : s, z ∉ marked → 3 + budget z ≤ G.degree z.val)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let H := G.induce s
  have floor (z : s) : 2 ≤ H.degree z := by
    have exactLoss := degreeLoss G s z
    have cost := pays z
    have enough := base z
    change 2 ≤ (G.induce s).degree z
    omega
  have ordinary (z : s) (outside : z ∉ marked) : 3 ≤ H.degree z := by
    have exactLoss := degreeLoss G s z
    have cost := pays z
    have enough := rest z outside
    change 3 ≤ (G.induce s).degree z
    omega
  obtain ⟨v, absent⟩ := omitted
  have less : Fintype.card s < Fintype.card V := Fintype.card_subtype_lt absent
  have many : 3 ≤ Fintype.card s := (floor remaining).trans_lt (H.degree_lt_card_verts remaining)
  obtain ⟨k, hk, ring⟩ := smaller s H marked many less few floor ordinary
  exact ⟨k, hk, ring.trans ⟨SimpleGraph.Copy.induce G s⟩⟩

/-- Pass the strict vertex induction hypothesis to the edge-minimal case. -/
theorem suffice_independent_high_with_smaller (bound : ℕ)
    (hard : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (a b : X),
      H.Connected → a ≠ b → ¬ H.Adj a b → H.degree a = 2 → H.degree b = 2 →
      3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      (∀ z, z ≠ a → z ≠ b → 3 ≤ H.degree z) →
      (∀ w, H.Adj a w ∨ H.Adj b w → H.degree w = 3) →
      (∀ x y, H.Adj x y → 4 ≤ H.degree x → 4 ≤ H.degree y → False) →
      (∀ (Y : Type) [Fintype Y] (J : SimpleGraph Y) [DecidableRel J.Adj] (D : Finset Y),
        3 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → D.card ≤ 2 →
        (∀ z, 2 ≤ J.degree z) → (∀ z ∉ D, 3 ≤ J.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ J)) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H))
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ bound) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  have allN (n : ℕ) : ∀ (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj]
      (D : Finset X), Fintype.card X = n → 3 ≤ Fintype.card X → Fintype.card X ≤ bound →
      D.card ≤ 2 → (∀ z, 2 ≤ J.degree z) → (∀ z ∉ D, 3 ≤ J.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ J) := by
    refine Nat.strong_induction_on n ?_
    intro order ih X _ J _ D cardX smallX capX fewD floorJ ordinaryJ
    apply suffice_independent_high order ?_ X J D smallX cardX.le fewD floorJ ordinaryJ
    intro Y _ H _ a b connected ab far atA atB lo hi rest near apart
    apply hard Y H a b connected ab far atA atB lo (by omega) rest near apart
    intro Z _ K _ S lower less fewS floorK ordinaryK
    exact ih (Fintype.card Z) (by omega) Z K S rfl lower (by omega) fewS floorK ordinaryK
  exact allN _ V G M rfl many cap few floor ordinary

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

/-- Outside the named vertices there are at most |V|-|A| additional neighbors. -/
theorem named_neighbor_bound {A V : Type*} [Fintype A] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x : A) (allowed : Finset A)
    (covers : ∀ y, G.Adj (f x) (f y) → y ∈ allowed) :
    G.degree (f x) ≤ allowed.card + (Fintype.card V - Fintype.card A) := by
  classical
  let named : Finset V := Finset.univ.map f
  have inclusion : G.neighborFinset (f x) ⊆ allowed.map f ∪ namedᶜ := by
    intro z hz
    by_cases inside : z ∈ named
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp inside
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨y, covers y ((G.mem_neighborFinset _ _).mp hz), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr inside)
  calc
    G.degree (f x) = (G.neighborFinset (f x)).card := rfl
    _ ≤ (allowed.map f ∪ namedᶜ).card := Finset.card_le_card inclusion
    _ ≤ (allowed.map f).card + (namedᶜ).card := Finset.card_union_le _ _
    _ = _ := by simp only [Finset.card_compl, Finset.card_map, named, Finset.card_univ]

theorem degree_shortage {bad : Prop} {A V : Type*} [Fintype A] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x : A) (allowed : Finset A)
    {minimum bound : ℕ} (floor : minimum ≤ G.degree (f x)) (cap : Fintype.card V ≤ bound)
    (impossible : ∀ y, y ∉ allowed → G.Adj (f x) (f y) → bad)
    (short : allowed.card + (bound - Fintype.card A) < minimum) : bad := by
  classical
  by_contra avoids
  have covers (y : A) (edge : G.Adj (f x) (f y)) : y ∈ allowed := by
    by_contra absent
    exact avoids (impossible y absent edge)
  have atMost := named_neighbor_bound G f x allowed covers
  omega

/-- If removing one named possibility from the budget exhausts it, the
edge is forced in every counterexample. -/
theorem forced_neighbor {bad : Prop} {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x y : A) (allowed : Finset A)
    {minimum bound : ℕ} (floor : minimum ≤ G.degree (f x)) (cap : Fintype.card V ≤ bound)
    (impossible : ∀ z, z ∉ allowed → G.Adj (f x) (f z) → bad)
    (short : (allowed.erase y).card + (bound - Fintype.card A) < minimum)
    (avoids : ¬ bad) : G.Adj (f x) (f y) := by
  by_contra absent
  apply avoids (degree_shortage G f x (allowed.erase y) floor cap ?_ short)
  intro z excluded edge
  by_cases same : z = y
  · exact False.elim (absent (same ▸ edge))
  · apply impossible z _ edge
    intro inside
    exact excluded (Finset.mem_erase.mpr ⟨same,inside⟩)

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

/-- A partial graph embedding gives a lower bound on the degree of each image. -/
theorem degree_of_embedding {A V : Type*} [Fintype A] [Fintype V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y)) (x : A) :
    F.degree x ≤ G.degree (f x) := by
  classical
  have incl : (F.neighborFinset x).map f ⊆ G.neighborFinset (f x) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr (edges ((F.mem_neighborFinset _ _).mp hy))
  simpa only [Finset.card_map, card_neighborFinset_eq_degree] using Finset.card_le_card incl

/-- A saturated vertex has exactly its witnessed neighbors, including in
completions with additional vertices. -/
theorem neighbor_image_eq {A V : Type*} [Fintype A] [Fintype V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (x : A) (saturated : G.degree (f x) ≤ F.degree x) :
    (F.neighborFinset x).map f = G.neighborFinset (f x) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr (edges ((F.mem_neighborFinset _ _).mp hy))
  · simpa only [Finset.card_map, card_neighborFinset_eq_degree] using saturated

/-- The lost neighbors of a named vertex are exactly the lost neighbors in
the small pattern, provided all deleted vertices have saturated neighborhoods. -/
theorem lost_neighbors_of_image {A V : Type*} [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (removed : Finset A) (saturated : ∀ x ∈ removed, G.degree (f x) ≤ F.degree x) (y : A) :
    G.neighborFinset (f y) ∩ removed.map f = (F.neighborFinset y ∩ removed).map f := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨adj, inside⟩ := Finset.mem_inter.mp h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp inside
    have rev : f y ∈ G.neighborFinset (f x) :=
      (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
    rw [← neighbor_image_eq F G f edges x (saturated x hx)] at rev
    obtain ⟨u, hu, eq⟩ := Finset.mem_map.mp rev
    have uy : u = y := f.injective eq
    subst u
    have yx : F.Adj y x := ((F.mem_neighborFinset x y).mp hu).symm
    exact Finset.mem_map.mpr ⟨x, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr yx, hx⟩, rfl⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨adj, inside⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (edges ((F.mem_neighborFinset _ _).mp adj)),
      Finset.mem_map.mpr ⟨x, inside, rfl⟩⟩

/-- A new, unnamed vertex loses no neighbor when a saturated set is deleted. -/
theorem no_loss_outside_image {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (removed : Finset A) (saturated : ∀ x ∈ removed, G.degree (f x) ≤ F.degree x)
    (z : V) (outside : ∀ y, f y ≠ z) : G.neighborFinset z ∩ removed.map f = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨adj, inside⟩ := Finset.mem_inter.mp hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp inside
  have rev : z ∈ G.neighborFinset (f x) :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
  rw [← neighbor_image_eq F G f edges x (saturated x hx)] at rev
  obtain ⟨y, _, eq⟩ := Finset.mem_map.mp rev
  exact outside y eq

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

/-- A deletion certificate on a finite partial graph proves the dyadic-cycle
conclusion for every compatible completion. The surviving marks can differ
from the original two marks. The degree floor for vertices outside the
embedding is three, since both original marks are represented. -/
theorem delete_certified_pattern {A V : Type} [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (removed newMarks : Finset A) (cut : removed.Nonempty) (proper : ∃ y, y ∉ removed)
    (few : newMarks.card ≤ 2) (saturated : ∀ x ∈ removed, G.degree (f x) ≤ F.degree x)
    (lower : A → ℕ) (floor : ∀ y, lower y ≤ G.degree (f y))
    (outsideOrdinary : ∀ z, (∀ y, f y ≠ z) → 3 ≤ G.degree z)
    (numeric : ∀ y ∉ removed,
      (if y ∈ newMarks then 2 else 3) + (F.neighborFinset y ∩ removed).card ≤ max (lower y) (F.degree y))
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ H)) : (∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G) := by
  classical
  let s : Set V := {v | v ∉ removed.map f}
  let marked : Finset s := Finset.univ.filter fun z => z.val ∈ newMarks.map f
  let embedding : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have included : marked.map embedding ⊆ newMarks.map f := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hv
    exact (Finset.mem_filter.mp hz).2
  have fewActual : marked.card ≤ 2 := by
    simpa only [Finset.card_map] using (Finset.card_le_card included).trans
      (show (newMarks.map f).card ≤ 2 by simpa only [Finset.card_map] using few)
  obtain ⟨inside, hin⟩ := cut
  obtain ⟨outside, hout⟩ := proper
  have omittedVertex : ∃ v, v ∉ s := ⟨f inside, fun h => h (Finset.mem_map_of_mem f hin)⟩
  let remains : s := ⟨f outside, fun h => hout ((Finset.mem_map' f).mp h)⟩
  let cost (z : s) := (G.neighborFinset z.val \ s.toFinset).card
  have complement (v : V) : G.neighborFinset v \ s.toFinset = G.neighborFinset v ∩ removed.map f := by
    ext w
    simp [s]
  have budget (z : s) : (if z ∈ marked then 2 else 3) + cost z ≤ G.degree z.val := by
    by_cases named : ∃ y, f y = z.val
    · obtain ⟨y, hy⟩ := named
      have yr : y ∉ removed := fun h => z.property (hy ▸ Finset.mem_map_of_mem f h)
      have inMarks : z ∈ marked ↔ y ∈ newMarks := by
        change z ∈ Finset.univ.filter _ ↔ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hy, Finset.mem_map']
      have actualCost : cost z = (F.neighborFinset y ∩ removed).card := by
        change (G.neighborFinset z.val \ s.toFinset).card = _
        rw [complement, ← hy, lost_neighbors_of_image F G f edges removed saturated y, Finset.card_map]
      have bound := (numeric y yr).trans (max_le (floor y) (degree_of_embedding F G f edges y))
      simpa only [inMarks, actualCost, hy] using bound
    · have fresh : ∀ y, f y ≠ z.val := fun y eq => named ⟨y, eq⟩
      have zero : cost z = 0 := by
        change (G.neighborFinset z.val \ s.toFinset).card = 0
        rw [complement, no_loss_outside_image F G f edges removed saturated z.val fresh, Finset.card_empty]
      have three := outsideOrdinary z.val fresh
      rw [zero, Nat.add_zero]
      split <;> omega
  apply delete_with_degree_budget G s remains omittedVertex marked fewActual cost (fun _ => le_rfl) _ _ smaller
  · intro z
    have bound := budget z
    by_cases member : z ∈ marked
    · simpa only [if_pos member] using bound
    · rw [if_neg member] at bound
      omega
  · intro z absent
    simpa only [if_neg absent] using budget z

end W402.EdgeMinimal

namespace W402

open SimpleGraph

/-- Positions along a geodesic are their graph distances from its first vertex. -/
theorem geodesic_position {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (i : ℕ) (inside : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have initialSegment := SimpleGraph.length_eq_dist_of_subwalk (G := G) geod (p.isSubwalk_take i)
  simpa only [Walk.take_length, Nat.min_eq_left inside] using initialSegment.symm

theorem path_position_mem {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i : ℕ) : p.getVert i ∈ p.support := p.getVert_mem_support i

end W402

namespace W402

open SimpleGraph

theorem walk_end_positions {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.getVert 0 = a ∧ p.getVert p.length = b := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons edge tail ih => exact ⟨rfl,ih.2⟩

end W402

namespace W402.EdgeMinimal

open SimpleGraph

/-- A saturated vertex has no additional named neighbor in a completion. -/
theorem nonedge_of_saturation {A V : Type*} [Fintype A] [Fintype V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {u v}, F.Adj u v → G.Adj (f u) (f v))
    {x y : A} (saturated : G.degree (f y) ≤ F.degree y) (missing : ¬ F.Adj x y) :
    ¬ G.Adj (f x) (f y) := by
  intro adj
  have inside : f x ∈ G.neighborFinset (f y) := (G.mem_neighborFinset _ _).mpr adj.symm
  rw [← neighbor_image_eq F G f edges y saturated] at inside
  obtain ⟨z, member, same⟩ := Finset.mem_map.mp inside
  have zx : z = x := f.injective same
  subst z
  exact missing ((F.mem_neighborFinset _ _).mp member).symm

end W402.EdgeMinimal

namespace Erdos64BoundedCycles

open SimpleGraph

theorem missing_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (excluded : List V) (short : excluded.length < G.degree v) :
    ∃ w, G.Adj v w ∧ w ∉ excluded := by
  classical
  by_contra! bad
  have sub : G.neighborFinset v ⊆ excluded.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (bad w ((G.mem_neighborFinset v w).mp hw))
  have bound := (Finset.card_le_card sub).trans excluded.toFinset_card_le
  rw [SimpleGraph.card_neighborFinset_eq_degree] at bound
  omega

theorem grow_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (xs excluded : List V) (names : xs.Nodup)
    (short : excluded.length < G.degree v) :
    (∃ w ∈ xs, G.Adj v w ∧ w ∉ excluded) ∨
    (∃ w, w ∉ xs ∧ G.Adj v w ∧ w ∉ excluded ∧
      (xs ++ [w]).Nodup ∧ xs.length < Fintype.card V) := by
  classical
  obtain ⟨w, edge, unused⟩ := missing_neighbor G v excluded short
  by_cases old : w ∈ xs
  · exact Or.inl ⟨w, old, edge, unused⟩
  · have fresh : (xs ++ [w]).Nodup := by
      rw [List.nodup_append]
      refine ⟨names, by simp, ?_⟩
      intro a ha b hb eq
      have bw : b = w := List.mem_singleton.mp hb
      exact old (eq.trans bw ▸ ha)
    have bound := Finset.card_le_univ (xs ++ [w]).toFinset
    rw [List.toFinset_card_of_nodup fresh, List.length_append] at bound
    change xs.length + 1 ≤ Fintype.card V at bound
    exact Or.inr ⟨w, old, edge, unused, fresh, by omega⟩

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

theorem geodesic_position {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (i : ℕ) (inside : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have initialSegment := SimpleGraph.length_eq_dist_of_subwalk (G := G) geod (p.isSubwalk_take i)
  simpa only [Walk.take_length, Nat.min_eq_left inside] using initialSegment.symm

theorem walk_end_positions {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.getVert 0 = a ∧ p.getVert p.length = b := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons edge tail ih => exact ⟨rfl,ih.2⟩

theorem sameBool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

end Erdos64BoundedCycles

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 2 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (∀ (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ J.degree z) → (∀ z ∉ D, 3 ≤ J.degree z) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ J) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 3 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (∀ (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ J.degree z) → (∀ z ∉ D, 3 ≤ J.degree z) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ J) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 4 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (∀ (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ J.degree z) → (∀ z ∉ D, 3 ≤ J.degree z) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ J) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → 5 ≤ G.dist a b → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (∀ (X : Type) [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ J.degree z) → (∀ z ∉ D, 3 ≤ J.degree z) →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ J) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro two three four farther V _ G _ M many cap few floor ordinary
  apply W402.EdgeMinimal.suffice_independent_high_with_smaller 21 _ V G M many cap few floor ordinary
  intro X _ H _ a b conn diff apart atA atB _ hi rest near independent smaller
  have minimum (v : X) : 2 ≤ H.degree v := by
    by_cases va : v = a
    · subst v
      exact atA.ge
    by_cases vb : v = b
    · subst v
      exact atB.ge
    exact (by decide : 2 ≤ 3).trans (rest v va vb)
  have lower : 2 ≤ H.dist a b := (conn a b).one_lt_dist_of_ne_of_not_adj diff apart
  by_cases h2 : H.dist a b = 2
  · exact two X H a b conn h2 hi minimum rest atA.le atB.le near independent smaller
  by_cases h3 : H.dist a b = 3
  · exact three X H a b conn h3 hi minimum rest atA.le atB.le near independent smaller
  by_cases h4 : H.dist a b = 4
  · exact four X H a b conn h4 hi minimum rest atA.le atB.le near independent smaller
  exact farther X H a b conn (by omega) hi minimum rest atA.le atB.le near independent smaller

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
