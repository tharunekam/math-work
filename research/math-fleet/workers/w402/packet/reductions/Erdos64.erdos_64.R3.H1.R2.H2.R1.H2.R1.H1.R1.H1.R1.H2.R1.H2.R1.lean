import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph

/-- The exterior neighbors form 0 matched adjacent pairs on a shortest path of length 5. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,8), (4,9), (5,10), (1,11)] : List (ℕ × ℕ)),
        e.1 < 12 ∧ e.2 < 12 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The exterior neighbors form 1 matched adjacent pairs on a shortest path of length 5. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) ∨
     (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,7), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) ∨
     (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,8), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The exterior neighbors form 2 matched adjacent pairs on a shortest path of length 5. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,7), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) ∨
     (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) ∨
     (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,7), (4,8), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) ∨
     (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,9), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

/-- The exterior neighbors form 3 matched adjacent pairs on a shortest path of length 5. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = 5 → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    ((∃ xs : List V, xs.length = 9 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,7), (5,8), (1,8)] : List (ℕ × ℕ)),
        e.1 < 9 ∧ e.2 < 9 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G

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

theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut

theorem uniqueCommon_of_no_square {V : Type*} {G : SimpleGraph V}
    (h : ¬ cycleGraph 4 ⊑ G) : (∀ {a b v w : V}, a ≠ b → G.Adj a v → G.Adj b v → G.Adj a w → G.Adj b w → v = w) := by
  intro a b v w ab av bv aw bw
  by_contra vw
  exact h (square_of_four av bv.symm bw aw.symm ab vw)

theorem geodesic_position {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (i : ℕ) (inside : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have initialSegment := SimpleGraph.length_eq_dist_of_subwalk (G := G) geod (p.isSubwalk_take i)
  simpa only [Walk.take_length, Nat.min_eq_left inside] using initialSegment.symm

theorem path_position_mem {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i : ℕ) : p.getVert i ∈ p.support := p.getVert_mem_support i

theorem outside_positions {V : Type*} {G : SimpleGraph V} (unique : (∀ {a b v w : V}, a ≠ b → G.Adj a v → G.Adj b v → G.Adj a w → G.Adj b w → v = w))
    {a b x : V} (p : G.Walk a b) (geod : p.length = G.dist a b) (outside : x ∉ p.support)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (ix : G.Adj (p.getVert i) x) (jx : G.Adj (p.getVert j) x) :
    i ≤ j+1 ∧ j ≤ i+1 := by
  have di := ix.diff_dist_adj (u := a)
  have dj := jx.diff_dist_adj (u := a)
  rw [geodesic_position p geod i hi] at di
  rw [geodesic_position p geod j hj] at dj
  have forbid (k : ℕ) (room : k+2 ≤ p.length) (leftEdge : G.Adj (p.getVert k) x)
      (rightEdge : G.Adj (p.getVert (k+2)) x) : False := by
    have different : p.getVert k ≠ p.getVert (k+2) := by
      intro eq
      have h := congrArg (G.dist a) eq
      rw [geodesic_position p geod k (by omega),geodesic_position p geod (k+2) room] at h
      omega
    have left := p.adj_getVert_succ (show k < p.length by omega)
    have right := p.adj_getVert_succ (show k+1 < p.length by omega)
    have eq := unique different leftEdge rightEdge left right.symm
    apply outside
    rw [eq]
    exact path_position_mem p (k+1)
  have smaller : j ≠ i+2 := by
    rintro rfl
    exact forbid i hj ix jx
  have larger : i ≠ j+2 := by
    rintro rfl
    exact forbid j hi jx ix
  omega

theorem adjacent_positions {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (edge : G.Adj (p.getVert i) (p.getVert j)) : i+1 = j ∨ j+1 = i := by
  have diff : i ≠ j := by rintro rfl; exact edge.ne rfl
  have d := edge.diff_dist_adj (u := a)
  rw [geodesic_position p geod i hi,geodesic_position p geod j hj] at d
  omega

theorem neighbor_off_geodesic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (p : G.Walk a b) (geod : p.length = G.dist a b)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (i : ℕ) (hi : i ≤ p.length) :
    ∃ x, x ∉ p.support ∧ G.Adj (p.getVert i) x := by
  classical
  let left : List V := if 0 < i then [p.getVert (i-1)] else []
  let right : List V := if i < p.length then [p.getVert (i+1)] else []
  have room : (left++right).length < G.degree (p.getVert i) := by
    have low := floor (p.getVert i)
    by_cases first : i = 0
    · subst i
      have atStart := floor a
      by_cases next : 0 < p.length <;> simp [left,right,next] <;> omega
    by_cases last : i = p.length
    · have prev : 0 < i := by omega
      have noNext : ¬ i < p.length := by omega
      simp [left,right,prev,noNext]
      omega
    · have prev : 0 < i := by omega
      have next : i < p.length := by omega
      have order := geodesic_position p geod i hi
      have neLeft : p.getVert i ≠ a := by
        intro eq
        rw [eq,SimpleGraph.dist_self] at order
        omega
      have neRight : p.getVert i ≠ b := by
        intro eq
        rw [eq,← geod] at order
        omega
      have more := ordinary (p.getVert i) neLeft neRight
      simp [left,right,prev,next]
      omega
  obtain ⟨x,adj,unused⟩ := missing_neighbor G (p.getVert i) (left++right) room
  refine ⟨x,?_,adj⟩
  intro mem
  obtain ⟨j,eq,hj⟩ := Walk.mem_support_iff_exists_getVert.mp mem
  have index := adjacent_positions p geod hi hj (eq.symm ▸ adj)
  apply unused
  rcases index with next | prev
  · have go : i < p.length := by omega
    exact List.mem_append.mpr (Or.inr (by simp [right,go,next,eq]))
  · have go : 0 < i := by omega
    have pred : i-1 = j := by omega
    exact List.mem_append.mpr (Or.inl (by simp [left,go,pred,eq]))

theorem walk_end_positions {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.getVert 0 = a ∧ p.getVert p.length = b := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons edge tail ih => exact ⟨rfl,ih.2⟩

theorem ears_of_geodesic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (unique : (∀ {a b v w : V}, a ≠ b → G.Adj a v → G.Adj b v → G.Adj a w → G.Adj b w → v = w)) {a b : V} (p : G.Walk a b) (geod : p.length = G.dist a b)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) :
    ∃ path outside : ℕ → V, path 0 = a ∧ path p.length = b ∧
      (∀ i < p.length, G.Adj (path i) (path (i+1))) ∧
      (∀ i ≤ p.length, ∀ j ≤ p.length, path i = path j → i = j) ∧
      (∀ i ≤ p.length, ∀ j ≤ p.length, outside i ≠ path j) ∧
      (∀ i ≤ p.length, G.Adj (path i) (outside i)) ∧
      (∀ i ≤ p.length, ∀ j ≤ p.length, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1) := by
  classical
  have pick (i : ℕ) (hi : i ≤ p.length) := neighbor_off_geodesic G p geod floor ordinary i hi
  let ear (i : ℕ) : V := if hi : i ≤ p.length then Classical.choose (pick i hi) else a
  have facts (i : ℕ) (hi : i ≤ p.length) :
      ear i ∉ p.support ∧ G.Adj (p.getVert i) (ear i) := by
    simpa only [ear,dif_pos hi] using Classical.choose_spec (pick i hi)
  have ends := walk_end_positions p
  refine ⟨p.getVert,ear,ends.1,ends.2,(fun i hi => p.adj_getVert_succ hi),?_,?_,?_,?_⟩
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

private theorem shape0 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 ≠ outside 1)
    (h1 : outside 1 ≠ outside 2)
    (h2 : outside 2 ≠ outside 3)
    (h3 : outside 3 ≠ outside 4)
    (h4 : outside 4 ≠ outside 5) : (∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,8), (4,9), (5,10), (1,11)] : List (ℕ × ℕ)),
        e.1 < 12 ∧ e.2 < 12 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 1 := (separate 1 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 2 := (separate 2 (by decide) 0 (by decide)).symm
  have neq0_9 : path 0 ≠ outside 3 := (separate 3 (by decide) 0 (by decide)).symm
  have neq0_10 : path 0 ≠ outside 4 := (separate 4 (by decide) 0 (by decide)).symm
  have neq0_11 : path 0 ≠ outside 5 := (separate 5 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 1 := (separate 1 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 2 := (separate 2 (by decide) 5 (by decide)).symm
  have neq1_9 : path 5 ≠ outside 3 := (separate 3 (by decide) 5 (by decide)).symm
  have neq1_10 : path 5 ≠ outside 4 := (separate 4 (by decide) 5 (by decide)).symm
  have neq1_11 : path 5 ≠ outside 5 := (separate 5 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 1 := (separate 1 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 2 := (separate 2 (by decide) 1 (by decide)).symm
  have neq2_9 : path 1 ≠ outside 3 := (separate 3 (by decide) 1 (by decide)).symm
  have neq2_10 : path 1 ≠ outside 4 := (separate 4 (by decide) 1 (by decide)).symm
  have neq2_11 : path 1 ≠ outside 5 := (separate 5 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 1 := (separate 1 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 2 := (separate 2 (by decide) 2 (by decide)).symm
  have neq3_9 : path 2 ≠ outside 3 := (separate 3 (by decide) 2 (by decide)).symm
  have neq3_10 : path 2 ≠ outside 4 := (separate 4 (by decide) 2 (by decide)).symm
  have neq3_11 : path 2 ≠ outside 5 := (separate 5 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 1 := (separate 1 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 2 := (separate 2 (by decide) 3 (by decide)).symm
  have neq4_9 : path 3 ≠ outside 3 := (separate 3 (by decide) 3 (by decide)).symm
  have neq4_10 : path 3 ≠ outside 4 := (separate 4 (by decide) 3 (by decide)).symm
  have neq4_11 : path 3 ≠ outside 5 := (separate 5 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 1 := (separate 1 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 2 := (separate 2 (by decide) 4 (by decide)).symm
  have neq5_9 : path 4 ≠ outside 3 := (separate 3 (by decide) 4 (by decide)).symm
  have neq5_10 : path 4 ≠ outside 4 := (separate 4 (by decide) 4 (by decide)).symm
  have neq5_11 : path 4 ≠ outside 5 := (separate 5 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 1 := h0
  have neq6_8 : outside 0 ≠ outside 2 := by
    intro eq
    have bound := (close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq6_9 : outside 0 ≠ outside 3 := by
    intro eq
    have bound := (close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq6_10 : outside 0 ≠ outside 4 := by
    intro eq
    have bound := (close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_11 : outside 0 ≠ outside 5 := by
    intro eq
    have bound := (close 0 (by decide) 5 (by decide) eq).2
    omega
  have neq7_8 : outside 1 ≠ outside 2 := h1
  have neq7_9 : outside 1 ≠ outside 3 := by
    intro eq
    have bound := (close 1 (by decide) 3 (by decide) eq).2
    omega
  have neq7_10 : outside 1 ≠ outside 4 := by
    intro eq
    have bound := (close 1 (by decide) 4 (by decide) eq).2
    omega
  have neq7_11 : outside 1 ≠ outside 5 := by
    intro eq
    have bound := (close 1 (by decide) 5 (by decide) eq).2
    omega
  have neq8_9 : outside 2 ≠ outside 3 := h2
  have neq8_10 : outside 2 ≠ outside 4 := by
    intro eq
    have bound := (close 2 (by decide) 4 (by decide) eq).2
    omega
  have neq8_11 : outside 2 ≠ outside 5 := by
    intro eq
    have bound := (close 2 (by decide) 5 (by decide) eq).2
    omega
  have neq9_10 : outside 3 ≠ outside 4 := h3
  have neq9_11 : outside 3 ≠ outside 5 := by
    intro eq
    have bound := (close 3 (by decide) 5 (by decide) eq).2
    omega
  have neq10_11 : outside 4 ≠ outside 5 := h4
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 1, outside 2, outside 3, outside 4, outside 5],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq0_10,neq0_11,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq1_10,neq1_11,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq2_10,neq2_11,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq3_10,neq3_11,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq4_10,neq4_11,neq5_6,neq5_7,neq5_8,neq5_9,neq5_10,neq5_11,neq6_7,neq6_8,neq6_9,neq6_10,neq6_11,neq7_8,neq7_9,neq7_10,neq7_11,neq8_9,neq8_10,neq8_11,neq9_10,neq9_11,neq10_11]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,7),(3,8),(4,9),(5,10),(1,11)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,attached 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 5 (by decide)⟩

private theorem shape1 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 = outside 1)
    (h2 : outside 2 ≠ outside 3)
    (h3 : outside 3 ≠ outside 4)
    (h4 : outside 4 ≠ outside 5) : (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 2 := (separate 2 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 3 := (separate 3 (by decide) 0 (by decide)).symm
  have neq0_9 : path 0 ≠ outside 4 := (separate 4 (by decide) 0 (by decide)).symm
  have neq0_10 : path 0 ≠ outside 5 := (separate 5 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 2 := (separate 2 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 3 := (separate 3 (by decide) 5 (by decide)).symm
  have neq1_9 : path 5 ≠ outside 4 := (separate 4 (by decide) 5 (by decide)).symm
  have neq1_10 : path 5 ≠ outside 5 := (separate 5 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 2 := (separate 2 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 3 := (separate 3 (by decide) 1 (by decide)).symm
  have neq2_9 : path 1 ≠ outside 4 := (separate 4 (by decide) 1 (by decide)).symm
  have neq2_10 : path 1 ≠ outside 5 := (separate 5 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 2 := (separate 2 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 3 := (separate 3 (by decide) 2 (by decide)).symm
  have neq3_9 : path 2 ≠ outside 4 := (separate 4 (by decide) 2 (by decide)).symm
  have neq3_10 : path 2 ≠ outside 5 := (separate 5 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 2 := (separate 2 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 3 := (separate 3 (by decide) 3 (by decide)).symm
  have neq4_9 : path 3 ≠ outside 4 := (separate 4 (by decide) 3 (by decide)).symm
  have neq4_10 : path 3 ≠ outside 5 := (separate 5 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 2 := (separate 2 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 3 := (separate 3 (by decide) 4 (by decide)).symm
  have neq5_9 : path 4 ≠ outside 4 := (separate 4 (by decide) 4 (by decide)).symm
  have neq5_10 : path 4 ≠ outside 5 := (separate 5 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 2 := by
    intro eq
    have bound := (close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq6_8 : outside 0 ≠ outside 3 := by
    intro eq
    have bound := (close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq6_9 : outside 0 ≠ outside 4 := by
    intro eq
    have bound := (close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_10 : outside 0 ≠ outside 5 := by
    intro eq
    have bound := (close 0 (by decide) 5 (by decide) eq).2
    omega
  have neq7_8 : outside 2 ≠ outside 3 := h2
  have neq7_9 : outside 2 ≠ outside 4 := by
    intro eq
    have bound := (close 2 (by decide) 4 (by decide) eq).2
    omega
  have neq7_10 : outside 2 ≠ outside 5 := by
    intro eq
    have bound := (close 2 (by decide) 5 (by decide) eq).2
    omega
  have neq8_9 : outside 3 ≠ outside 4 := h3
  have neq8_10 : outside 3 ≠ outside 5 := by
    intro eq
    have bound := (close 3 (by decide) 5 (by decide) eq).2
    omega
  have neq9_10 : outside 4 ≠ outside 5 := h4
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 2, outside 3, outside 4, outside 5],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq0_10,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq1_10,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq2_10,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq3_10,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq4_10,neq5_6,neq5_7,neq5_8,neq5_9,neq5_10,neq6_7,neq6_8,neq6_9,neq6_10,neq7_8,neq7_9,neq7_10,neq8_9,neq8_10,neq9_10]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,6),(3,7),(4,8),(5,9),(1,10)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,attached 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 5 (by decide)⟩

private theorem shape2 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 ≠ outside 1)
    (h1 : outside 1 = outside 2)
    (h3 : outside 3 ≠ outside 4)
    (h4 : outside 4 ≠ outside 5) : (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,7), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 1 := (separate 1 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 3 := (separate 3 (by decide) 0 (by decide)).symm
  have neq0_9 : path 0 ≠ outside 4 := (separate 4 (by decide) 0 (by decide)).symm
  have neq0_10 : path 0 ≠ outside 5 := (separate 5 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 1 := (separate 1 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 3 := (separate 3 (by decide) 5 (by decide)).symm
  have neq1_9 : path 5 ≠ outside 4 := (separate 4 (by decide) 5 (by decide)).symm
  have neq1_10 : path 5 ≠ outside 5 := (separate 5 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 1 := (separate 1 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 3 := (separate 3 (by decide) 1 (by decide)).symm
  have neq2_9 : path 1 ≠ outside 4 := (separate 4 (by decide) 1 (by decide)).symm
  have neq2_10 : path 1 ≠ outside 5 := (separate 5 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 1 := (separate 1 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 3 := (separate 3 (by decide) 2 (by decide)).symm
  have neq3_9 : path 2 ≠ outside 4 := (separate 4 (by decide) 2 (by decide)).symm
  have neq3_10 : path 2 ≠ outside 5 := (separate 5 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 1 := (separate 1 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 3 := (separate 3 (by decide) 3 (by decide)).symm
  have neq4_9 : path 3 ≠ outside 4 := (separate 4 (by decide) 3 (by decide)).symm
  have neq4_10 : path 3 ≠ outside 5 := (separate 5 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 1 := (separate 1 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 3 := (separate 3 (by decide) 4 (by decide)).symm
  have neq5_9 : path 4 ≠ outside 4 := (separate 4 (by decide) 4 (by decide)).symm
  have neq5_10 : path 4 ≠ outside 5 := (separate 5 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 1 := h0
  have neq6_8 : outside 0 ≠ outside 3 := by
    intro eq
    have bound := (close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq6_9 : outside 0 ≠ outside 4 := by
    intro eq
    have bound := (close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_10 : outside 0 ≠ outside 5 := by
    intro eq
    have bound := (close 0 (by decide) 5 (by decide) eq).2
    omega
  have neq7_8 : outside 1 ≠ outside 3 := by
    intro eq
    have bound := (close 1 (by decide) 3 (by decide) eq).2
    omega
  have neq7_9 : outside 1 ≠ outside 4 := by
    intro eq
    have bound := (close 1 (by decide) 4 (by decide) eq).2
    omega
  have neq7_10 : outside 1 ≠ outside 5 := by
    intro eq
    have bound := (close 1 (by decide) 5 (by decide) eq).2
    omega
  have neq8_9 : outside 3 ≠ outside 4 := h3
  have neq8_10 : outside 3 ≠ outside 5 := by
    intro eq
    have bound := (close 3 (by decide) 5 (by decide) eq).2
    omega
  have neq9_10 : outside 4 ≠ outside 5 := h4
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 1, outside 3, outside 4, outside 5],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq0_10,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq1_10,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq2_10,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq3_10,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq4_10,neq5_6,neq5_7,neq5_8,neq5_9,neq5_10,neq6_7,neq6_8,neq6_9,neq6_10,neq7_8,neq7_9,neq7_10,neq8_9,neq8_10,neq9_10]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,7),(3,7),(4,8),(5,9),(1,10)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h1]; exact attached 2 (by decide))⟩
    · exact ⟨by decide,by decide,attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,attached 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 5 (by decide)⟩

private theorem shape4 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 ≠ outside 1)
    (h1 : outside 1 ≠ outside 2)
    (h2 : outside 2 = outside 3)
    (h4 : outside 4 ≠ outside 5) : (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,8), (4,8), (5,9), (1,10)] : List (ℕ × ℕ)),
        e.1 < 11 ∧ e.2 < 11 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 1 := (separate 1 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 2 := (separate 2 (by decide) 0 (by decide)).symm
  have neq0_9 : path 0 ≠ outside 4 := (separate 4 (by decide) 0 (by decide)).symm
  have neq0_10 : path 0 ≠ outside 5 := (separate 5 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 1 := (separate 1 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 2 := (separate 2 (by decide) 5 (by decide)).symm
  have neq1_9 : path 5 ≠ outside 4 := (separate 4 (by decide) 5 (by decide)).symm
  have neq1_10 : path 5 ≠ outside 5 := (separate 5 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 1 := (separate 1 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 2 := (separate 2 (by decide) 1 (by decide)).symm
  have neq2_9 : path 1 ≠ outside 4 := (separate 4 (by decide) 1 (by decide)).symm
  have neq2_10 : path 1 ≠ outside 5 := (separate 5 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 1 := (separate 1 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 2 := (separate 2 (by decide) 2 (by decide)).symm
  have neq3_9 : path 2 ≠ outside 4 := (separate 4 (by decide) 2 (by decide)).symm
  have neq3_10 : path 2 ≠ outside 5 := (separate 5 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 1 := (separate 1 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 2 := (separate 2 (by decide) 3 (by decide)).symm
  have neq4_9 : path 3 ≠ outside 4 := (separate 4 (by decide) 3 (by decide)).symm
  have neq4_10 : path 3 ≠ outside 5 := (separate 5 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 1 := (separate 1 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 2 := (separate 2 (by decide) 4 (by decide)).symm
  have neq5_9 : path 4 ≠ outside 4 := (separate 4 (by decide) 4 (by decide)).symm
  have neq5_10 : path 4 ≠ outside 5 := (separate 5 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 1 := h0
  have neq6_8 : outside 0 ≠ outside 2 := by
    intro eq
    have bound := (close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq6_9 : outside 0 ≠ outside 4 := by
    intro eq
    have bound := (close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_10 : outside 0 ≠ outside 5 := by
    intro eq
    have bound := (close 0 (by decide) 5 (by decide) eq).2
    omega
  have neq7_8 : outside 1 ≠ outside 2 := h1
  have neq7_9 : outside 1 ≠ outside 4 := by
    intro eq
    have bound := (close 1 (by decide) 4 (by decide) eq).2
    omega
  have neq7_10 : outside 1 ≠ outside 5 := by
    intro eq
    have bound := (close 1 (by decide) 5 (by decide) eq).2
    omega
  have neq8_9 : outside 2 ≠ outside 4 := by
    intro eq
    have bound := (close 2 (by decide) 4 (by decide) eq).2
    omega
  have neq8_10 : outside 2 ≠ outside 5 := by
    intro eq
    have bound := (close 2 (by decide) 5 (by decide) eq).2
    omega
  have neq9_10 : outside 4 ≠ outside 5 := h4
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 1, outside 2, outside 4, outside 5],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq0_10,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq1_10,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq2_10,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq3_10,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq4_10,neq5_6,neq5_7,neq5_8,neq5_9,neq5_10,neq6_7,neq6_8,neq6_9,neq6_10,neq7_8,neq7_9,neq7_10,neq8_9,neq8_10,neq9_10]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,7),(3,8),(4,8),(5,9),(1,10)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h2]; exact attached 3 (by decide))⟩
    · exact ⟨by decide,by decide,attached 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 5 (by decide)⟩

private theorem shape5 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 = outside 1)
    (h2 : outside 2 = outside 3)
    (h4 : outside 4 ≠ outside 5) : (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,7), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 2 := (separate 2 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 4 := (separate 4 (by decide) 0 (by decide)).symm
  have neq0_9 : path 0 ≠ outside 5 := (separate 5 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 2 := (separate 2 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 4 := (separate 4 (by decide) 5 (by decide)).symm
  have neq1_9 : path 5 ≠ outside 5 := (separate 5 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 2 := (separate 2 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 4 := (separate 4 (by decide) 1 (by decide)).symm
  have neq2_9 : path 1 ≠ outside 5 := (separate 5 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 2 := (separate 2 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 4 := (separate 4 (by decide) 2 (by decide)).symm
  have neq3_9 : path 2 ≠ outside 5 := (separate 5 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 2 := (separate 2 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 4 := (separate 4 (by decide) 3 (by decide)).symm
  have neq4_9 : path 3 ≠ outside 5 := (separate 5 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 2 := (separate 2 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 4 := (separate 4 (by decide) 4 (by decide)).symm
  have neq5_9 : path 4 ≠ outside 5 := (separate 5 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 2 := by
    intro eq
    have bound := (close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq6_8 : outside 0 ≠ outside 4 := by
    intro eq
    have bound := (close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq6_9 : outside 0 ≠ outside 5 := by
    intro eq
    have bound := (close 0 (by decide) 5 (by decide) eq).2
    omega
  have neq7_8 : outside 2 ≠ outside 4 := by
    intro eq
    have bound := (close 2 (by decide) 4 (by decide) eq).2
    omega
  have neq7_9 : outside 2 ≠ outside 5 := by
    intro eq
    have bound := (close 2 (by decide) 5 (by decide) eq).2
    omega
  have neq8_9 : outside 4 ≠ outside 5 := h4
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 2, outside 4, outside 5],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq5_6,neq5_7,neq5_8,neq5_9,neq6_7,neq6_8,neq6_9,neq7_8,neq7_9,neq8_9]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,6),(3,7),(4,7),(5,8),(1,9)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h2]; exact attached 3 (by decide))⟩
    · exact ⟨by decide,by decide,attached 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 5 (by decide)⟩

private theorem shape9 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 = outside 1)
    (h2 : outside 2 ≠ outside 3)
    (h3 : outside 3 = outside 4) : (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 2 := (separate 2 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 3 := (separate 3 (by decide) 0 (by decide)).symm
  have neq0_9 : path 0 ≠ outside 5 := (separate 5 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 2 := (separate 2 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 3 := (separate 3 (by decide) 5 (by decide)).symm
  have neq1_9 : path 5 ≠ outside 5 := (separate 5 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 2 := (separate 2 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 3 := (separate 3 (by decide) 1 (by decide)).symm
  have neq2_9 : path 1 ≠ outside 5 := (separate 5 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 2 := (separate 2 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 3 := (separate 3 (by decide) 2 (by decide)).symm
  have neq3_9 : path 2 ≠ outside 5 := (separate 5 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 2 := (separate 2 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 3 := (separate 3 (by decide) 3 (by decide)).symm
  have neq4_9 : path 3 ≠ outside 5 := (separate 5 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 2 := (separate 2 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 3 := (separate 3 (by decide) 4 (by decide)).symm
  have neq5_9 : path 4 ≠ outside 5 := (separate 5 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 2 := by
    intro eq
    have bound := (close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq6_8 : outside 0 ≠ outside 3 := by
    intro eq
    have bound := (close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq6_9 : outside 0 ≠ outside 5 := by
    intro eq
    have bound := (close 0 (by decide) 5 (by decide) eq).2
    omega
  have neq7_8 : outside 2 ≠ outside 3 := h2
  have neq7_9 : outside 2 ≠ outside 5 := by
    intro eq
    have bound := (close 2 (by decide) 5 (by decide) eq).2
    omega
  have neq8_9 : outside 3 ≠ outside 5 := by
    intro eq
    have bound := (close 3 (by decide) 5 (by decide) eq).2
    omega
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 2, outside 3, outside 5],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq5_6,neq5_7,neq5_8,neq5_9,neq6_7,neq6_8,neq6_9,neq7_8,neq7_9,neq8_9]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,6),(3,7),(4,8),(5,8),(1,9)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h3]; exact attached 4 (by decide))⟩
    · exact ⟨by decide,by decide,attached 5 (by decide)⟩

private theorem shape10 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 ≠ outside 1)
    (h1 : outside 1 = outside 2)
    (h3 : outside 3 = outside 4) : (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,7), (3,7), (4,8), (5,8), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 1 := (separate 1 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 3 := (separate 3 (by decide) 0 (by decide)).symm
  have neq0_9 : path 0 ≠ outside 5 := (separate 5 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 1 := (separate 1 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 3 := (separate 3 (by decide) 5 (by decide)).symm
  have neq1_9 : path 5 ≠ outside 5 := (separate 5 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 1 := (separate 1 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 3 := (separate 3 (by decide) 1 (by decide)).symm
  have neq2_9 : path 1 ≠ outside 5 := (separate 5 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 1 := (separate 1 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 3 := (separate 3 (by decide) 2 (by decide)).symm
  have neq3_9 : path 2 ≠ outside 5 := (separate 5 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 1 := (separate 1 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 3 := (separate 3 (by decide) 3 (by decide)).symm
  have neq4_9 : path 3 ≠ outside 5 := (separate 5 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 1 := (separate 1 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 3 := (separate 3 (by decide) 4 (by decide)).symm
  have neq5_9 : path 4 ≠ outside 5 := (separate 5 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 1 := h0
  have neq6_8 : outside 0 ≠ outside 3 := by
    intro eq
    have bound := (close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq6_9 : outside 0 ≠ outside 5 := by
    intro eq
    have bound := (close 0 (by decide) 5 (by decide) eq).2
    omega
  have neq7_8 : outside 1 ≠ outside 3 := by
    intro eq
    have bound := (close 1 (by decide) 3 (by decide) eq).2
    omega
  have neq7_9 : outside 1 ≠ outside 5 := by
    intro eq
    have bound := (close 1 (by decide) 5 (by decide) eq).2
    omega
  have neq8_9 : outside 3 ≠ outside 5 := by
    intro eq
    have bound := (close 3 (by decide) 5 (by decide) eq).2
    omega
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 1, outside 3, outside 5],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq5_6,neq5_7,neq5_8,neq5_9,neq6_7,neq6_8,neq6_9,neq7_8,neq7_9,neq8_9]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,7),(3,7),(4,8),(5,8),(1,9)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,attached 1 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h1]; exact attached 2 (by decide))⟩
    · exact ⟨by decide,by decide,attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h3]; exact attached 4 (by decide))⟩
    · exact ⟨by decide,by decide,attached 5 (by decide)⟩

private theorem shape17 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 = outside 1)
    (h2 : outside 2 ≠ outside 3)
    (h3 : outside 3 ≠ outside 4)
    (h4 : outside 4 = outside 5) : (∃ xs : List V, xs.length = 10 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,8), (5,9), (1,9)] : List (ℕ × ℕ)),
        e.1 < 10 ∧ e.2 < 10 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 2 := (separate 2 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 3 := (separate 3 (by decide) 0 (by decide)).symm
  have neq0_9 : path 0 ≠ outside 4 := (separate 4 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 2 := (separate 2 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 3 := (separate 3 (by decide) 5 (by decide)).symm
  have neq1_9 : path 5 ≠ outside 4 := (separate 4 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 2 := (separate 2 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 3 := (separate 3 (by decide) 1 (by decide)).symm
  have neq2_9 : path 1 ≠ outside 4 := (separate 4 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 2 := (separate 2 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 3 := (separate 3 (by decide) 2 (by decide)).symm
  have neq3_9 : path 2 ≠ outside 4 := (separate 4 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 2 := (separate 2 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 3 := (separate 3 (by decide) 3 (by decide)).symm
  have neq4_9 : path 3 ≠ outside 4 := (separate 4 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 2 := (separate 2 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 3 := (separate 3 (by decide) 4 (by decide)).symm
  have neq5_9 : path 4 ≠ outside 4 := (separate 4 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 2 := by
    intro eq
    have bound := (close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq6_8 : outside 0 ≠ outside 3 := by
    intro eq
    have bound := (close 0 (by decide) 3 (by decide) eq).2
    omega
  have neq6_9 : outside 0 ≠ outside 4 := by
    intro eq
    have bound := (close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq7_8 : outside 2 ≠ outside 3 := h2
  have neq7_9 : outside 2 ≠ outside 4 := by
    intro eq
    have bound := (close 2 (by decide) 4 (by decide) eq).2
    omega
  have neq8_9 : outside 3 ≠ outside 4 := h3
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 2, outside 3, outside 4],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq0_9,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq1_9,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq2_9,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq3_9,neq4_5,neq4_6,neq4_7,neq4_8,neq4_9,neq5_6,neq5_7,neq5_8,neq5_9,neq6_7,neq6_8,neq6_9,neq7_8,neq7_9,neq8_9]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,6),(3,7),(4,8),(5,9),(1,9)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,attached 3 (by decide)⟩
    · exact ⟨by decide,by decide,attached 4 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h4]; exact attached 5 (by decide))⟩

private theorem shape21 {V : Type*} {G : SimpleGraph V} {a b : V} (path outside : ℕ → V)
    (left : path 0 = a)
    (right : path 5 = b)
    (step : ∀ i < 5, G.Adj (path i) (path (i+1)))
    (distinct : ∀ i ≤ 5, ∀ j ≤ 5, path i = path j → i = j)
    (separate : ∀ i ≤ 5, ∀ j ≤ 5, outside i ≠ path j)
    (attached : ∀ i ≤ 5, G.Adj (path i) (outside i))
    (close : ∀ i ≤ 5, ∀ j ≤ 5, outside i = outside j → i ≤ j+1 ∧ j ≤ i+1)
    (h0 : outside 0 = outside 1)
    (h2 : outside 2 = outside 3)
    (h4 : outside 4 = outside 5) : (∃ xs : List V, xs.length = 9 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
      ∀ e ∈ ([(0,2), (2,3), (3,4), (4,5), (5,1), (0,6), (2,6), (3,7), (4,7), (5,8), (1,8)] : List (ℕ × ℕ)),
        e.1 < 9 ∧ e.2 < 9 ∧ G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have neq0_1 : path 0 ≠ path 5 := fun eq => (by decide : 0 ≠ 5) (distinct 0 (by decide) 5 (by decide) eq)
  have neq0_2 : path 0 ≠ path 1 := fun eq => (by decide : 0 ≠ 1) (distinct 0 (by decide) 1 (by decide) eq)
  have neq0_3 : path 0 ≠ path 2 := fun eq => (by decide : 0 ≠ 2) (distinct 0 (by decide) 2 (by decide) eq)
  have neq0_4 : path 0 ≠ path 3 := fun eq => (by decide : 0 ≠ 3) (distinct 0 (by decide) 3 (by decide) eq)
  have neq0_5 : path 0 ≠ path 4 := fun eq => (by decide : 0 ≠ 4) (distinct 0 (by decide) 4 (by decide) eq)
  have neq0_6 : path 0 ≠ outside 0 := (separate 0 (by decide) 0 (by decide)).symm
  have neq0_7 : path 0 ≠ outside 2 := (separate 2 (by decide) 0 (by decide)).symm
  have neq0_8 : path 0 ≠ outside 4 := (separate 4 (by decide) 0 (by decide)).symm
  have neq1_2 : path 5 ≠ path 1 := fun eq => (by decide : 5 ≠ 1) (distinct 5 (by decide) 1 (by decide) eq)
  have neq1_3 : path 5 ≠ path 2 := fun eq => (by decide : 5 ≠ 2) (distinct 5 (by decide) 2 (by decide) eq)
  have neq1_4 : path 5 ≠ path 3 := fun eq => (by decide : 5 ≠ 3) (distinct 5 (by decide) 3 (by decide) eq)
  have neq1_5 : path 5 ≠ path 4 := fun eq => (by decide : 5 ≠ 4) (distinct 5 (by decide) 4 (by decide) eq)
  have neq1_6 : path 5 ≠ outside 0 := (separate 0 (by decide) 5 (by decide)).symm
  have neq1_7 : path 5 ≠ outside 2 := (separate 2 (by decide) 5 (by decide)).symm
  have neq1_8 : path 5 ≠ outside 4 := (separate 4 (by decide) 5 (by decide)).symm
  have neq2_3 : path 1 ≠ path 2 := fun eq => (by decide : 1 ≠ 2) (distinct 1 (by decide) 2 (by decide) eq)
  have neq2_4 : path 1 ≠ path 3 := fun eq => (by decide : 1 ≠ 3) (distinct 1 (by decide) 3 (by decide) eq)
  have neq2_5 : path 1 ≠ path 4 := fun eq => (by decide : 1 ≠ 4) (distinct 1 (by decide) 4 (by decide) eq)
  have neq2_6 : path 1 ≠ outside 0 := (separate 0 (by decide) 1 (by decide)).symm
  have neq2_7 : path 1 ≠ outside 2 := (separate 2 (by decide) 1 (by decide)).symm
  have neq2_8 : path 1 ≠ outside 4 := (separate 4 (by decide) 1 (by decide)).symm
  have neq3_4 : path 2 ≠ path 3 := fun eq => (by decide : 2 ≠ 3) (distinct 2 (by decide) 3 (by decide) eq)
  have neq3_5 : path 2 ≠ path 4 := fun eq => (by decide : 2 ≠ 4) (distinct 2 (by decide) 4 (by decide) eq)
  have neq3_6 : path 2 ≠ outside 0 := (separate 0 (by decide) 2 (by decide)).symm
  have neq3_7 : path 2 ≠ outside 2 := (separate 2 (by decide) 2 (by decide)).symm
  have neq3_8 : path 2 ≠ outside 4 := (separate 4 (by decide) 2 (by decide)).symm
  have neq4_5 : path 3 ≠ path 4 := fun eq => (by decide : 3 ≠ 4) (distinct 3 (by decide) 4 (by decide) eq)
  have neq4_6 : path 3 ≠ outside 0 := (separate 0 (by decide) 3 (by decide)).symm
  have neq4_7 : path 3 ≠ outside 2 := (separate 2 (by decide) 3 (by decide)).symm
  have neq4_8 : path 3 ≠ outside 4 := (separate 4 (by decide) 3 (by decide)).symm
  have neq5_6 : path 4 ≠ outside 0 := (separate 0 (by decide) 4 (by decide)).symm
  have neq5_7 : path 4 ≠ outside 2 := (separate 2 (by decide) 4 (by decide)).symm
  have neq5_8 : path 4 ≠ outside 4 := (separate 4 (by decide) 4 (by decide)).symm
  have neq6_7 : outside 0 ≠ outside 2 := by
    intro eq
    have bound := (close 0 (by decide) 2 (by decide) eq).2
    omega
  have neq6_8 : outside 0 ≠ outside 4 := by
    intro eq
    have bound := (close 0 (by decide) 4 (by decide) eq).2
    omega
  have neq7_8 : outside 2 ≠ outside 4 := by
    intro eq
    have bound := (close 2 (by decide) 4 (by decide) eq).2
    omega
  refine ⟨[path 0, path 5, path 1, path 2, path 3, path 4, outside 0, outside 2, outside 4],rfl,?_,?_,?_⟩
  · simp [neq0_1,neq0_2,neq0_3,neq0_4,neq0_5,neq0_6,neq0_7,neq0_8,neq1_2,neq1_3,neq1_4,neq1_5,neq1_6,neq1_7,neq1_8,neq2_3,neq2_4,neq2_5,neq2_6,neq2_7,neq2_8,neq3_4,neq3_5,neq3_6,neq3_7,neq3_8,neq4_5,neq4_6,neq4_7,neq4_8,neq5_6,neq5_7,neq5_8,neq6_7,neq6_8,neq7_8]
  · change [path 0,path 5] = [a,b]
    rw [left,right]
  · intro link member
    change link ∈ [(0,2),(2,3),(3,4),(4,5),(5,1),(0,6),(2,6),(3,7),(4,7),(5,8),(1,8)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,step 0 (by decide)⟩
    · exact ⟨by decide,by decide,step 1 (by decide)⟩
    · exact ⟨by decide,by decide,step 2 (by decide)⟩
    · exact ⟨by decide,by decide,step 3 (by decide)⟩
    · exact ⟨by decide,by decide,step 4 (by decide)⟩
    · exact ⟨by decide,by decide,attached 0 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h0]; exact attached 1 (by decide))⟩
    · exact ⟨by decide,by decide,attached 2 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h2]; exact attached 3 (by decide))⟩
    · exact ⟨by decide,by decide,attached 4 (by decide)⟩
    · exact ⟨by decide,by decide,(by rw [h4]; exact attached 5 (by decide))⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro case0 case1 case2 case3 V _ G _ a b conn distance cap floor ordinary atA atB near
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,square⟩
  obtain ⟨walk,_,geod⟩ := conn.exists_path_of_dist a b
  have config := ears_of_geodesic G (uniqueCommon_of_no_square square) walk geod floor ordinary
  rw [geod,distance] at config
  obtain ⟨path,outside,left,right,step,distinct,separate,attached,close⟩ := config
  let rp (i : ℕ) := path (5-i)
  let re (i : ℕ) := outside (5-i)
  have rl : rp 0 = b := right
  have rr : rp 5 = a := left
  have rs (i : ℕ) (hi : i < 5) : G.Adj (rp i) (rp (i+1)) := by
    change G.Adj (path (5-i)) (path (5-(i+1)))
    rw [show 5-i = 5-(i+1)+1 by omega]
    exact (step (5-(i+1)) (by omega)).symm
  have rd (i : ℕ) (hi : i ≤ 5) (j : ℕ) (hj : j ≤ 5) (h : rp i = rp j) : i = j := by
    have eq := distinct (5-i) (by omega) (5-j) (by omega) h
    omega
  have rsep (i : ℕ) (_ : i ≤ 5) (j : ℕ) (_ : j ≤ 5) : re i ≠ rp j :=
    separate (5-i) (by omega) (5-j) (by omega)
  have ra (i : ℕ) (_ : i ≤ 5) : G.Adj (rp i) (re i) := attached (5-i) (by omega)
  have rc (i : ℕ) (hi : i ≤ 5) (j : ℕ) (hj : j ≤ 5) (h : re i = re j) : i ≤ j+1 ∧ j ≤ i+1 := by
    have eq := close (5-i) (by omega) (5-j) (by omega) h
    omega
  by_cases h0 : outside 0 = outside 1
  · by_cases h2 : outside 2 = outside 3
    · by_cases h4 : outside 4 = outside 5
      · exact case3 V G a b conn distance cap floor ordinary atA atB near
          (shape21 path outside left right step distinct separate attached close h0 h2 h4)
      · exact case2 V G a b conn distance cap floor ordinary atA atB near
          (Or.inl (shape5 path outside left right step distinct separate attached close h0 h2 h4))
    · by_cases h3 : outside 3 = outside 4
      · exact case2 V G a b conn distance cap floor ordinary atA atB near
          (Or.inr (Or.inl (shape9 path outside left right step distinct separate attached close h0 h2 h3)))
      · by_cases h4 : outside 4 = outside 5
        · exact case2 V G a b conn distance cap floor ordinary atA atB near
            (Or.inr (Or.inr (Or.inr (shape17 path outside left right step distinct separate attached close h0 h2 h3 h4))))
        · exact case1 V G a b conn distance cap floor ordinary atA atB near
            (Or.inl (shape1 path outside left right step distinct separate attached close h0 h2 h3 h4))
  · by_cases h1 : outside 1 = outside 2
    · by_cases h3 : outside 3 = outside 4
      · exact case2 V G a b conn distance cap floor ordinary atA atB near
          (Or.inr (Or.inr (Or.inl (shape10 path outside left right step distinct separate attached close h0 h1 h3))))
      · by_cases h4 : outside 4 = outside 5
        · exact case2 V G b a conn ((SimpleGraph.dist_comm (G := G) (u := b) (v := a)).trans distance) cap floor (fun z zb za => ordinary z za zb) atB atA (fun c h => near c (h.elim Or.inr Or.inl))
            (Or.inr (Or.inl (shape9 rp re rl rr rs rd rsep ra rc h4.symm (fun eq => (by have bound := (close 1 (by decide) 3 (by decide) (h1.trans eq.symm)).2; omega)) h1.symm)))
        · exact case1 V G a b conn distance cap floor ordinary atA atB near
            (Or.inr (Or.inl (shape2 path outside left right step distinct separate attached close h0 h1 h3 h4)))
    · by_cases h2 : outside 2 = outside 3
      · by_cases h4 : outside 4 = outside 5
        · exact case2 V G b a conn ((SimpleGraph.dist_comm (G := G) (u := b) (v := a)).trans distance) cap floor (fun z zb za => ordinary z za zb) atB atA (fun c h => near c (h.elim Or.inr Or.inl))
            (Or.inl (shape5 rp re rl rr rs rd rsep ra rc h4.symm h2.symm (Ne.symm h0)))
        · exact case1 V G a b conn distance cap floor ordinary atA atB near
            (Or.inr (Or.inr (shape4 path outside left right step distinct separate attached close h0 h1 h2 h4)))
      · by_cases h3 : outside 3 = outside 4
        · exact case1 V G b a conn ((SimpleGraph.dist_comm (G := G) (u := b) (v := a)).trans distance) cap floor (fun z zb za => ordinary z za zb) atB atA (fun c h => near c (h.elim Or.inr Or.inl))
            (Or.inr (Or.inl (shape2 rp re rl rr rs rd rsep ra rc (fun eq => (by have bound := (close 3 (by decide) 5 (by decide) (h3.trans eq.symm)).2; omega)) h3.symm (Ne.symm h1) (Ne.symm h0))))
        · by_cases h4 : outside 4 = outside 5
          · exact case1 V G b a conn ((SimpleGraph.dist_comm (G := G) (u := b) (v := a)).trans distance) cap floor (fun z zb za => ordinary z za zb) atB atA (fun c h => near c (h.elim Or.inr Or.inl))
              (Or.inl (shape1 rp re rl rr rs rd rsep ra rc h4.symm (Ne.symm h2) (Ne.symm h1) (Ne.symm h0)))
          · exact case0 V G a b conn distance cap floor ordinary atA atB near
              (shape0 path outside left right step distinct separate attached close h0 h1 h2 h3 h4)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
