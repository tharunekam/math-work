import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Push

namespace Erdos64BoundedCycles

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

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

abbrev EdgeList := List (ℕ × ℕ)

def name {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V := (xs[i]?).getD fallback

theorem name_at {V : Type*} (xs : List V) (a : V) {i : ℕ} (hi : i < xs.length) :
    name xs a i = xs[i] := by
  have eq : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun o : Option V => o.getD a) eq

theorem name_mem {V : Type*} (xs : List V) (a : V) {i : ℕ} (hi : i < xs.length) :
    name xs a i ∈ xs := by rw [name_at xs a hi]; exact List.getElem_mem hi

theorem index_of_mem {V : Type*} (xs : List V) (a : V) {w : V} (hw : w ∈ xs) :
    ∃ i < xs.length, name xs a i = w := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, (name_at xs a hi).trans eq⟩

def required (i : ℕ) : ℕ := if i < 2 then 2 else 3

/-- Names zero and one are the padded exceptions. The other names are ordinary.
Only the listed positive edges are assumed. -/
structure Placement {V : Type*} (G : SimpleGraph V) (a b : V) (xs : List V)
    (n : ℕ) (edges : EdgeList) : Prop where
  size : xs.length = n
  distinct : xs.Nodup
  pair : xs.take 2 = [a,b]
  edges_hold : ∀ e ∈ edges, e.1 < n ∧ e.2 < n ∧ G.Adj (name xs a e.1) (name xs a e.2)

theorem placement_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {xs : List V} {n : ℕ} {E : EdgeList} (s : Placement G a b xs n E) (i : ℕ) (hi : i < n) :
    required i ≤ G.degree (name xs a i) := by
  by_cases small : i < 2
  · simpa [required, small] using floor (name xs a i)
  · rw [required, if_neg small]
    cases xs with
    | nil => have bad := s.pair; simp at bad
    | cons u us =>
      cases us with
      | nil => have bad := s.pair; simp at bad
      | cons v rest =>
        have pair := s.pair
        simp at pair
        have inRange : i < (u :: v :: rest).length := s.size.symm ▸ hi
        let f := (u :: v :: rest).get
        have injective := s.distinct.injective_get
        have left (j : Fin (u :: v :: rest).length) (h : i ≠ j.val) :
            name (u :: v :: rest) a i ≠ f j := by
          intro eq
          have eq' : f ⟨i, inRange⟩ = f j := by
            simpa only [f, name_at _ _ inRange, List.get_eq_getElem] using eq
          exact h (congrArg Fin.val (injective eq'))
        apply ordinary
        · exact fun eq => left ⟨0, by simp⟩ (by change i ≠ 0; omega) (eq.trans pair.1.symm)
        · exact fun eq => left ⟨1, by simp⟩ (by change i ≠ 1; omega) (eq.trans pair.2.symm)

theorem name_append {V : Type*} (xs : List V) (a w : V) {j : ℕ} (hj : j < xs.length) :
    name (xs ++ [w]) a j = name xs a j := by simp only [name, List.getElem?_append_left hj]

theorem name_fresh {V : Type*} (xs : List V) (a w : V) :
    name (xs ++ [w]) a xs.length = w := by simp [name]

/-- A row may branch on one additional edge, preserving all its old positive edges.
The optional final branch appends one fresh name, even when the ambient order is unknown. -/
theorem resolve_row {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {bound n i : ℕ} (cap : Fintype.card V ≤ bound) {E : EdgeList} {xs : List V}
    (s : Placement G a b xs n E) (hi : i < n) (seen : List ℕ) (few : seen.length < required i)
    (old : ∀ j < n, j ≠ i → j ∉ seen → Placement G a b xs n ((i,j)::E) → False)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((i,n)::E) → False) : False := by
  let f := name xs a
  have short : (seen.map f).length < G.degree (f i) := by
    rw [List.length_map]
    exact lt_of_lt_of_le few (placement_degree G floor ordinary s i hi)
  rcases grow_one G (f i) xs (seen.map f) s.distinct short with
    ⟨w, member, edge, unused⟩ | ⟨w, _, edge, _, distinct, space⟩
  · obtain ⟨j, hj, hjw⟩ := index_of_mem xs a member
    have valid : j < n := s.size ▸ hj
    have adj : G.Adj (f i) (f j) := by
      rw [show f j = w from hjw]
      exact edge
    have diff : j ≠ i := by rintro rfl; exact adj.ne rfl
    have unseen : j ∉ seen := fun h => unused (List.mem_map.mpr ⟨j, h, hjw⟩)
    apply old j valid diff unseen
    refine ⟨s.size, s.distinct, s.pair, ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | earlier
    · exact ⟨hi, valid, adj⟩
    · exact s.edges_hold e earlier
  · have sz := s.size
    apply fresh (by omega) (xs ++ [w])
    have enough : 2 ≤ xs.length := by
      have eq := congrArg List.length s.pair
      simp only [List.length_take, List.length_cons, List.length_nil] at eq
      omega
    have keep (j : ℕ) (hj : j < n) := name_append xs a w (s.size.symm ▸ hj)
    refine ⟨by simp [s.size], distinct, ?_, ?_⟩
    · simpa [List.take_append, Nat.sub_eq_zero_of_le enough] using s.pair
    · intro e he
      rcases List.mem_cons.mp he with rfl | earlier
      · refine ⟨by omega, by omega, ?_⟩
        change G.Adj (name (xs ++ [w]) a i) (name (xs ++ [w]) a n)
        rw [keep i hi, ← s.size, name_fresh]
        exact edge
      · obtain ⟨h₁,h₂,h⟩ := s.edges_hold e earlier
        exact ⟨by omega, by omega, by rwa [keep e.1 h₁, keep e.2 h₂]⟩

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

/-- A refuted marked graph may be used inside a larger positive-edge graph.
The first two indices keep their roles as degree exceptions. -/
theorem placement_copy {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (names : List ℕ) (distinct : names.Nodup) (bound : ∀ i ∈ names, i < k)
    (marks : names.take 2 = [0,1]) (target : EdgeList)
    (edges : ∀ e ∈ target, e.1 < names.length ∧ e.2 < names.length ∧
      G.Adj (name xs a (name names 0 e.1)) (name xs a (name names 0 e.2))) :
    Placement G a b (names.map (name xs a)) names.length target := by
  let f := name xs a
  have at_index (j : ℕ) (hj : j < names.length) :
      name (names.map f) a j = f (name names 0 j) := by
    have hr : j < (names.map f).length := by simpa using hj
    rw [name_at (names.map f) a hr, name_at names 0 hj, List.getElem_map]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro u v hu hv diff eq
    have ub : u < xs.length := s.size.symm ▸ bound u hu
    have vb : v < xs.length := s.size.symm ▸ bound v hv
    have same : xs.get ⟨u,ub⟩ = xs.get ⟨v,vb⟩ := by
      simpa only [f, name_at xs a ub, name_at xs a vb, List.get_eq_getElem] using eq
    exact diff (congrArg Fin.val (s.distinct.injective_get same))
  · have pair := s.pair
    have takes (ys : List ℕ) : (ys.map f).take 2 = (ys.take 2).map f := by
      cases ys with
      | nil => rfl
      | cons u tail => cases tail <;> rfl
    rw [takes, marks]
    cases xs with
    | nil => simp at pair
    | cons u tail =>
      cases tail with
      | nil => simp at pair
      | cons v tail => simpa [f, name] using pair
  · intro e he
    obtain ⟨u,v,adj⟩ := edges e he
    exact ⟨u,v, by rwa [at_index e.1 u, at_index e.2 v]⟩

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph Finset

/-- The common-neighbor consequence of excluding a square. -/
def UniqueCommon {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ {a b v w : V}, a ≠ b → G.Adj a v → G.Adj b v → G.Adj a w → G.Adj b w → v = w

/-- Count nonreturning two-step walks starting at one root by their endpoint. -/
theorem second_step_bound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (unique : UniqueCommon G) (v : V) :
    (∑ a ∈ G.neighborFinset v, (G.degree a - 1)) + 1 ≤ Fintype.card V := by
  classical
  let s := G.neighborFinset v
  let branch (a : V) := (G.neighborFinset a).erase v
  have branches (a : V) (ha : a ∈ s) : (branch a).card = G.degree a - 1 := by
    have adj := ((G.mem_neighborFinset v a).mp ha).symm
    rw [show branch a = (G.neighborFinset a).erase v from rfl,
      Finset.card_erase_of_mem ((G.mem_neighborFinset a v).mpr adj), card_neighborFinset_eq_degree]
  have disjoint : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (branch a) (branch b) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨xv, ax⟩ := Finset.mem_erase.mp hx
    obtain ⟨_, bx⟩ := Finset.mem_erase.mp hy
    exact xv (unique ne ((G.mem_neighborFinset a x).mp ax)
      ((G.mem_neighborFinset b x).mp bx) ((G.mem_neighborFinset v a).mp ha).symm
      ((G.mem_neighborFinset v b).mp hb).symm)
  let ball := s.biUnion branch
  have size : ball.card = ∑ a ∈ s, (G.degree a - 1) := by
    rw [show ball = s.biUnion branch from rfl, Finset.card_biUnion disjoint]
    exact Finset.sum_congr rfl branches
  have missing : v ∉ ball := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_erase.mp ha).1 rfl
  have b := Finset.card_le_univ (insert v ball)
  rw [Finset.card_insert_of_notMem missing, size] at b
  exact b

/-- Reversing each incident pair exchanges a neighbor-weight sum and a degree-weight sum. -/
theorem weighted_degree_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) :
    (∑ v : V, ∑ w ∈ G.neighborFinset v, f w) = ∑ w : V, G.degree w * f w := by
  classical
  have neigh (v : V) : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
    ext w
    simp
  simp_rw [neigh, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have swap : (∑ v : V, if G.Adj v w then f w else 0) = ∑ _v ∈ G.neighborFinset w, f w := by
    rw [neigh, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases e : G.Adj v w
    · simp [e, e.symm]
    · have h : ¬ G.Adj w v := fun q => e q.symm
      simp [e, h]
  rw [swap, Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]

/-- A square-free graph with the stated degree floor and two exceptions has at least six vertices. -/
theorem squarefree_order_at_least_six {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (unique : UniqueCommon G) (many : 3 ≤ Fintype.card V) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    6 ≤ Fintype.card V := by
  classical
  let n := Fintype.card V
  have each (v : V) : (∑ a ∈ G.neighborFinset v, (G.degree a - 1)) ≤ n-1 := by
    have := second_step_bound G unique v
    change (∑ a ∈ G.neighborFinset v, (G.degree a - 1)) + 1 ≤ n at this
    omega
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v)
  rw [weighted_degree_sum G (fun x => G.degree x - 1), Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at upper
  have lowerAt (v : V) : 6 ≤ G.degree v * (G.degree v - 1) + (if v ∈ M then 4 else 0) := by
    by_cases m : v ∈ M
    · have d := floor v
      have p := Nat.mul_le_mul d (show 1 ≤ G.degree v - 1 by omega)
      simp only [if_pos m]
      omega
    · have d := ordinary v m
      have p := Nat.mul_le_mul d (show 2 ≤ G.degree v - 1 by omega)
      simpa [m] using p
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun v _ => lowerAt v)
  have correction : (∑ v : V, if v ∈ M then 4 else 0) = M.card * 4 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    simp
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib, correction] at lower
  change (∑ v : V, G.degree v * (G.degree v - 1)) ≤ n * (n - 1) at upper
  change n * 6 ≤ (∑ v : V, G.degree v * (G.degree v - 1)) + M.card * 4 at lower
  change 3 ≤ n at many
  change 6 ≤ n
  by_contra! small
  have values : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases values with h | h | h <;> rw [h] at lower upper <;> omega

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

/- The following two cycle constructions are from the canonical Erdős 64 R4
reduction. The Erdos64BoundedCycles parent has a different reduction ancestry. -/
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


theorem uniqueCommon_of_no_square {V : Type*} {G : SimpleGraph V}
    (h : ¬ cycleGraph 4 ⊑ G) : UniqueCommon G := by
  intro a b v w ab av bv aw bw
  by_contra vw
  exact h (square_of_four av bv.symm bw aw.symm ab vw)

theorem small_orders_have_square {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (small : Fintype.card V ≤ 5) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) :
    cycleGraph 4 ⊑ G := by
  by_contra none
  have six := squarefree_order_at_least_six G M (uniqueCommon_of_no_square none)
    many few floor ordinary
  omega

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

def edgeBit (E : EdgeList) (i j : ℕ) : Bool := E.contains (i,j) || E.contains (j,i)

theorem edgeBit_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V} {k : ℕ}
    {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (h : edgeBit E i j) :
    G.Adj (name xs a i) (name xs a j) := by
  have e : (i,j) ∈ E ∨ (j,i) ∈ E := by simpa [edgeBit] using h
  rcases e with e | e
  · exact (s.edges_hold _ e).2.2
  · exact (s.edges_hold _ e).2.2.symm

def closed (k : ℕ) (E : EdgeList) (i j : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) && decide p.Nodup &&
  p.all (fun t => decide (t < k)) && decide (p.IsChain (fun u v => edgeBit E u v = true)) &&
  decide (p.head? = some i) && decide (p.getLast? = some j) && edgeBit E j i

abbrev Dyadic {V : Type*} (G : SimpleGraph V) := ∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G

theorem closed_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V} {k : ℕ}
    {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (p : List ℕ) (h : closed k E i j p) :
    Dyadic G := by
  simp only [closed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨len, distinct⟩, bound⟩, chain⟩, first⟩, last⟩, endEdge⟩ := h
  have nonempty : p ≠ [] := by intro eq; simp [eq] at len
  have hfirst : p.head nonempty = i := by simpa [List.head?_eq_some_head nonempty] using first
  have hlast : p.getLast nonempty = j := by simpa [List.getLast?_eq_some_getLast nonempty] using last
  let f := name xs a
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro u v hu hv different eq
    have ub : u < xs.length := s.size.symm ▸ bound u hu
    have vb : v < xs.length := s.size.symm ▸ bound v hv
    have same : xs.get ⟨u, ub⟩ = xs.get ⟨v, vb⟩ := by
      simpa only [f, name_at xs a ub, name_at xs a vb, List.get_eq_getElem] using eq
    exact different (congrArg Fin.val (s.distinct.injective_get same))
  have ring := cycle_of_ring G (p.map f) (by rw [List.length_map]; omega) mapped
    ((List.isChain_map f).mpr (chain.imp (fun _ _ e => edgeBit_sound s e)))
    (fun hne => by
      simpa only [List.getLast_map, List.head_map, hfirst, hlast] using edgeBit_sound s endEdge)
  rw [List.length_map] at ring
  rcases len with L | L | L
  · rw [L] at ring
    exact ⟨2, by decide, ring⟩
  · rw [L] at ring
    exact ⟨3, by decide, ring⟩
  · rw [L] at ring
    exact ⟨4, by decide, ring⟩

inductive Outcome where
  | ring (first last : ℕ) (vertices : List ℕ)
  | previous (index : ℕ)
  | copy (index : ℕ) (names : List ℕ)
  deriving Inhabited

structure SearchRow where
  order : ℕ
  edges : EdgeList
  pivot : ℕ
  seen : List ℕ
  outcomes : List Outcome
  deriving Inhabited

def checkedCopy (k : ℕ) (E : EdgeList) (child : SearchRow) (names : List ℕ) : Bool :=
  decide (names.length = child.order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun i => decide (i < k)) && child.edges.all fun e =>
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      edgeBit E (name names 0 e.1) (name names 0 e.2)

theorem checkedCopy_sound {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) (child : SearchRow)
    (names : List ℕ) (pass : checkedCopy k E child names) :
    ∃ ys, Placement G a b ys child.order child.edges := by
  simp only [checkedCopy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
  obtain ⟨⟨⟨size,marks,distinct⟩,bound⟩,links⟩ := pass
  refine ⟨names.map (name xs a), ?_⟩
  rw [← size]
  apply placement_copy s names distinct bound marks child.edges
  intro e he
  obtain ⟨⟨u,v⟩,linked⟩ := links e he
  exact ⟨u,v,edgeBit_sound s linked⟩

def actionValid (db : ℕ → SearchRow) (idx k : ℕ) (E : EdgeList) : Outcome → Bool
  | .ring i j p => closed k E i j p
  | .copy c names => decide (c < idx) && checkedCopy k E (db c) names
  | .previous c =>
    decide (c < idx ∧ (db c).order = k) && (db c).edges.all fun e =>
      decide (e.1 < k ∧ e.2 < k) && edgeBit E e.1 e.2

def SearchRow.action (r : SearchRow) (j : ℕ) : Outcome := r.outcomes[j]?.getD (.ring 0 0 [])

def rowValid (db : ℕ → SearchRow) (bound idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order ∧ r.seen.length < required r.pivot) &&
  (List.range r.order).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
    actionValid db idx r.order ((r.pivot,j)::r.edges) (r.action j)) &&
  (decide (bound ≤ r.order) ||
    actionValid db idx (r.order+1) ((r.pivot,r.order)::r.edges) (r.action r.order))

theorem row_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {bound : ℕ} (cap : Fintype.card V ≤ bound) (db : ℕ → SearchRow) (total : ℕ)
    (checked : ∀ i : Fin total, rowValid db bound i = true) (none : ¬ Dyadic G) :
    ∀ i < total, ∀ xs, Placement G a b xs (db i).order (db i).edges → False := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih hi xs place
  let r := db i
  have good := checked ⟨i,hi⟩
  change ((decide (r.pivot < r.order ∧ r.seen.length < required r.pivot) &&
    (List.range r.order).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
      actionValid db i r.order ((r.pivot,j)::r.edges) (r.action j))) &&
    (decide (bound ≤ r.order) ||
      actionValid db i (r.order+1) ((r.pivot,r.order)::r.edges) (r.action r.order))) = true at good
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at good
  obtain ⟨⟨⟨hp,hfew⟩,old⟩,fresh⟩ := good
  have act {k : ℕ} {E : EdgeList} {ys : List V} (s : Placement G a b ys k E)
      (out : Outcome) (pass : actionValid db i k E out = true) : False := by
    cases out with
    | ring u v p => exact none (closed_sound s p pass)
    | copy child names =>
      simp only [actionValid, Bool.and_eq_true, decide_eq_true_eq] at pass
      obtain ⟨ys, childPlace⟩ := checkedCopy_sound s (db child) names pass.2
      exact ih child pass.1 (lt_trans pass.1 hi) ys childPlace
    | previous child =>
      simp only [actionValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
      obtain ⟨⟨lt, size⟩, links⟩ := pass
      apply ih child lt (lt_trans lt hi) ys
      rw [size]
      refine ⟨s.size, s.distinct, s.pair, ?_⟩
      intro e he
      obtain ⟨⟨u,v⟩,adj⟩ := links e he
      exact ⟨u, v, edgeBit_sound s adj⟩
  apply resolve_row G floor ordinary cap place hp r.seen hfew
  · intro j hj diff unused next
    have checkedOld := old j (List.mem_range.mpr hj)
    exact act next _ (checkedOld.resolve_left (by simp [diff, unused]))
  · intro room ys next
    exact act next _ (fresh.resolve_left (Nat.not_le_of_lt room))

theorem conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {bound : ℕ} (M : Finset V) (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ bound)
    (few : M.card ≤ 2) (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v)
    (db : ℕ → SearchRow) (total root : ℕ) (within : root < total) (size : (db root).order = 2)
    (start : (db root).edges = []) (checked : ∀ i : Fin total, rowValid db bound i = true) :
    Dyadic G := by
  obtain ⟨a,b,diff,deg⟩ := mark_two G M (by omega) few ordinary
  by_contra none
  have place : Placement G a b [a,b] (db root).order (db root).edges := by
    rw [size, start]
    exact ⟨rfl, by simp [diff], rfl, by simp⟩
  exact row_sound G floor deg cap db total checked none root within [a,b] place

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

/-- A positive-edge certificate may rule out a shorter walk between the two
degree exceptions after a geodesic between them has been fixed. -/
theorem length_of_route {V : Type*} (G : SimpleGraph V) {a b : V}
    (route : List V) (hne : route ≠ []) (chain : route.IsChain G.Adj)
    (first : route.head hne = a) (last : route.getLast hne = b) :
    G.dist a b + 1 ≤ route.length := by
  have shortest := SimpleGraph.dist_le (G := G) (Walk.ofSupport route hne chain)
  rw [Walk.length_ofSupport,first,last] at shortest
  have pos := List.length_pos_iff.mpr hne
  omega

theorem marked_geodesic {V : Type*} [Fintype V] (G : SimpleGraph V) (conn : G.Connected)
    (a b : V) (diff : a ≠ b) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.length = G.dist a b ∧
      1 ≤ p.length ∧ p.length + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨p,simple,short⟩ := conn.exists_path_of_dist a b
  have size := Finset.card_le_univ p.support.toFinset
  rw [List.toFinset_card_of_nodup simple.support_nodup,Walk.length_support] at size
  exact ⟨p,simple,short,short.symm ▸ conn.pos_dist_of_ne diff,size⟩

/-- Positions along a geodesic are their graph distances from its first vertex. -/
theorem geodesic_position {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (i : ℕ) (inside : i ≤ p.length) :
    G.dist a (p.getVert i) = i := by
  have initialSegment := SimpleGraph.length_eq_dist_of_subwalk (G := G) geod (p.isSubwalk_take i)
  simpa only [Walk.take_length, Nat.min_eq_left inside] using initialSegment.symm

theorem path_position_mem {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i : ℕ) : p.getVert i ∈ p.support := p.getVert_mem_support i

/-- In a square-free graph one outside vertex can attach only at equal or
consecutive positions of a geodesic. A separation of two would create a square. -/
theorem outside_positions {V : Type*} {G : SimpleGraph V} (unique : UniqueCommon G)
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

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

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
  · subst j
    simp [pathLabel,pathPosition,start]
  · simp [pathLabel,pathPosition,start,finish]

theorem label_position {d name : ℕ} (positive : 0 < d) (bound : name ≤ d) :
    pathLabel d (pathPosition d name) = name := by
  by_cases start : name = 0
  · simp [pathLabel,pathPosition,start]
  by_cases last : name = 1
  · simp [pathLabel,pathPosition,last,positive.ne']
  · have first : name-1 ≠ 0 := by omega
    have final : name-1 ≠ d := by omega
    simp [pathLabel,pathPosition,start,last,first,final]
    omega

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

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

/-- The indices in a route omit the starting vertex but include the ending vertex. -/
def followsTo (E : EdgeList) (last : ℕ) : ℕ → List ℕ → Bool
  | u, [] => u == last
  | u, v :: tail => edgeBit E u v && followsTo E last v tail

def shortcutOK (E : EdgeList) (d : ℕ) (tail : List ℕ) : Bool :=
  decide (tail.length < d) && followsTo E 1 0 tail

theorem follows_walk {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (E : EdgeList)
    (edges : ∀ u v, edgeBit E u v = true → G.Adj (f u) (f v)) (last : ℕ) (tail : List ℕ)
    (u : ℕ) (ok : followsTo E last u tail = true) :
    ∃ w : G.Walk (f u) (f last), w.length = tail.length := by
  induction tail generalizing u with
  | nil =>
    have eq : u = last := by simpa [followsTo] using ok
    subst u
    exact ⟨.nil,rfl⟩
  | cons v tail ih =>
    simp only [followsTo, Bool.and_eq_true] at ok
    obtain ⟨w,length⟩ := ih v ok.2
    refine ⟨.cons (edges _ _ ok.1) w,?_⟩
    simp [length]

/-- A concrete path shorter than the fixed distance between the two marked
vertices certifies that the current positive-edge search state is impossible. -/
theorem shortcut_impossible {V : Type*} (G : SimpleGraph V) (f : ℕ → V) (E : EdgeList)
    (d : ℕ) (tail : List ℕ) (distance : d ≤ G.dist (f 0) (f 1))
    (edges : ∀ u v, edgeBit E u v = true → G.Adj (f u) (f v))
    (ok : shortcutOK E d tail = true) : False := by
  simp only [shortcutOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  have less := ok.1
  obtain ⟨w,length⟩ := follows_walk G f E edges 1 tail 0 ok.2
  have bound := SimpleGraph.dist_le (G := G) w
  rw [length] at bound
  omega

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

theorem placement_names {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) :
    name xs a 0 = a ∧ name xs a 1 = b := by
  have marks := s.pair
  cases xs with
  | nil => simp at marks
  | cons u tail =>
    cases tail with
    | nil => simp at marks
    | cons v rest => simpa [name] using marks

def guardedRowValid (db : ℕ → SearchRow) (guard : ℕ → ℕ → ℕ → EdgeList → Bool) (bound idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order ∧ r.seen.length < required r.pivot) &&
  (List.range r.order).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
    (guard idx j r.order ((r.pivot,j)::r.edges) || actionValid db idx r.order ((r.pivot,j)::r.edges) (r.action j))) &&
  (decide (bound ≤ r.order) ||
    (guard idx r.order (r.order+1) ((r.pivot,r.order)::r.edges) || actionValid db idx (r.order+1) ((r.pivot,r.order)::r.edges) (r.action r.order)))

theorem guarded_row_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {bound : ℕ} (cap : Fintype.card V ≤ bound) (db : ℕ → SearchRow) (guard : ℕ → ℕ → ℕ → EdgeList → Bool) (total : ℕ)
    (impossible : ∀ i j k E xs, Placement G a b xs k E → guard i j k E = true → False)
    (checked : ∀ i : Fin total, guardedRowValid db guard bound i = true) (none : ¬ Dyadic G) :
    ∀ i < total, ∀ xs, Placement G a b xs (db i).order (db i).edges → False := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih hi xs place
  let r := db i
  have good := checked ⟨i,hi⟩
  change ((decide (r.pivot < r.order ∧ r.seen.length < required r.pivot) &&
    (List.range r.order).all (fun j => decide (j = r.pivot ∨ j ∈ r.seen) ||
      (guard i j r.order ((r.pivot,j)::r.edges) || actionValid db i r.order ((r.pivot,j)::r.edges) (r.action j)))) &&
    (decide (bound ≤ r.order) ||
      (guard i r.order (r.order+1) ((r.pivot,r.order)::r.edges) || actionValid db i (r.order+1) ((r.pivot,r.order)::r.edges) (r.action r.order)))) = true at good
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at good
  obtain ⟨⟨⟨hp,hfew⟩,old⟩,fresh⟩ := good
  have act {k : ℕ} {E : EdgeList} {ys : List V} (s : Placement G a b ys k E)
      (out : Outcome) (pass : actionValid db i k E out = true) : False := by
    cases out with
    | ring u v p => exact none (closed_sound s p pass)
    | copy child names =>
      simp only [actionValid, Bool.and_eq_true, decide_eq_true_eq] at pass
      obtain ⟨ys, childPlace⟩ := checkedCopy_sound s (db child) names pass.2
      exact ih child pass.1 (lt_trans pass.1 hi) ys childPlace
    | previous child =>
      simp only [actionValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at pass
      obtain ⟨⟨lt, size⟩, links⟩ := pass
      apply ih child lt (lt_trans lt hi) ys
      rw [size]
      refine ⟨s.size, s.distinct, s.pair, ?_⟩
      intro e he
      obtain ⟨⟨u,v⟩,adj⟩ := links e he
      exact ⟨u, v, edgeBit_sound s adj⟩
  apply resolve_row G floor ordinary cap place hp r.seen hfew
  · intro j hj diff unused next
    have checkedOld := old j (List.mem_range.mpr hj)
    rcases checkedOld.resolve_left (by simp [diff,unused]) with excluded | pass
    · exact impossible i j _ _ _ next excluded
    · exact act next _ pass
  · intro room ys next
    rcases fresh.resolve_left (Nat.not_le_of_lt room) with excluded | pass
    · exact impossible i r.order _ _ _ next excluded
    · exact act next _ pass

theorem route_guard_sound {V : Type*} {G : SimpleGraph V} {a b : V}
    {xs : List V} {k d : ℕ} {E : EdgeList} (place : Placement G a b xs k E)
    (geodesic : d ≤ G.dist a b) (tail : List ℕ) (ok : shortcutOK E d tail = true) : False := by
  let f := name xs a
  have names := placement_names place
  have bound : d ≤ G.dist (f 0) (f 1) := by simpa only [f,names.1,names.2] using geodesic
  exact shortcut_impossible G f E d tail bound (fun _ _ => edgeBit_sound place) ok

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

theorem pathLabel_le {d j : ℕ} (bound : j ≤ d) : pathLabel d j ≤ d := by
  unfold pathLabel
  split <;> first | omega | split <;> omega

theorem walk_end_positions {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.getVert 0 = a ∧ p.getVert p.length = b := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons edge tail ih => exact ⟨rfl,ih.2⟩

/-- Represent a shortest path using names zero and one for its ends and
the remaining names for the internal vertices in path order. -/
theorem geodesic_placement {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b) (positive : 0 < p.length) :
    ∃ xs, Placement G a b xs (p.length+1) (namedPathEdges p.length) := by
  let f : Fin (p.length+1) → V := fun i => p.getVert (pathPosition p.length i.val)
  let xs := List.ofFn f
  have size : xs.length = p.length+1 := by simp [xs]
  have atName (i : ℕ) (hi : i ≤ p.length) :
      name xs a i = p.getVert (pathPosition p.length i) := by
    have room : i < xs.length := by omega
    rw [name_at xs a room]
    simp only [xs,List.getElem_ofFn,f]
  refine ⟨xs,size,?_,?_,?_⟩
  · apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have hi : i.val < p.length+1 := size ▸ i.isLt
    have hj : j.val < p.length+1 := size ▸ j.isLt
    have step : f ⟨i.val,hi⟩ = f ⟨j.val,hj⟩ := by simpa only [xs,List.getElem_ofFn] using eq
    have equal := named_path_embedding p geod positive step
    exact Fin.ext (congrArg (fun t : Fin (p.length+1) => t.val) equal)
  · apply List.ext_getElem
    · simp [size]
      omega
    · intro i h₁ h₂
      have range : i < 2 := by simpa using h₂
      have ends := walk_end_positions p
      have h : i = 0 ∨ i = 1 := by omega
      rcases h with rfl | rfl <;> simp [xs,f,pathPosition,ends.1,ends.2]
  · intro e he
    obtain ⟨i,inRange,eq⟩ := List.mem_map.mp he
    have hi := List.mem_range.mp inRange
    subst e
    have lo := pathLabel_le hi.le
    have up := pathLabel_le (show i+1 ≤ p.length by omega)
    refine ⟨by simpa using Nat.lt_succ_of_le lo,by simpa using Nat.lt_succ_of_le up,?_⟩
    change G.Adj (name xs a (pathLabel p.length i)) (name xs a (pathLabel p.length (i+1)))
    rw [atName _ lo,atName _ up,position_label,position_label]
    exact p.adj_getVert_succ hi

theorem geodesic_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (db : ℕ → SearchRow) (routes : ℕ → ℕ → List ℕ) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j _ E => shortcutOK E d (routes row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  exact guarded_row_sound G floor ordinary cap db _ total
    (fun i j _ _ _ s pass => route_guard_sound s distance.ge (routes i j) pass)
    verified none root within ys ready

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

/-- Additional certificates available when the first two names have degree
exactly two. The three neighbors must be distinct and represented in the state. -/
inductive MetricWitness where
  | none
  | route (tail : List ℕ)
  | crowd (mark u v w : ℕ)
  deriving Inhabited

def crowdOK (E : EdgeList) (k m u v w : ℕ) : Bool :=
  decide (m < 2 ∧ u < k ∧ v < k ∧ w < k ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) &&
    edgeBit E m u && edgeBit E m v && edgeBit E m w

def metricOK (d k : ℕ) (E : EdgeList) : MetricWitness → Bool
  | .none => false
  | .route tail => shortcutOK E d tail
  | .crowd m u v w => crowdOK E k m u v w

theorem placement_name_injective {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (hi : i < k) (hj : j < k)
    (eq : name xs a i = name xs a j) : i = j := by
  have ib : i < xs.length := s.size.symm ▸ hi
  have jb : j < xs.length := s.size.symm ▸ hj
  have same : xs.get ⟨i,ib⟩ = xs.get ⟨j,jb⟩ := by
    simpa only [name_at xs a ib,name_at xs a jb,List.get_eq_getElem] using eq
  exact congrArg Fin.val (s.distinct.injective_get same)

theorem crowded_mark_impossible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2) {m u v w : ℕ}
    (good : crowdOK E k m u v w = true) : False := by
  classical
  simp only [crowdOK,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨⟨⟨⟨mark,hu,hv,hw,uv,uw,vw⟩,mu⟩,mv⟩,mw⟩ := good
  let f := name xs a
  have names := placement_names s
  have thin : G.degree (f m) ≤ 2 := by
    have which : m = 0 ∨ m = 1 := by omega
    rcases which with rfl | rfl
    · change G.degree (name xs a 0) ≤ 2
      rw [names.1]
      exact atA
    · change G.degree (name xs a 1) ≤ 2
      rw [names.2]
      exact atB
  have uv' : f u ≠ f v := fun eq => uv (placement_name_injective s hu hv eq)
  have uw' : f u ≠ f w := fun eq => uw (placement_name_injective s hu hw eq)
  have vw' : f v ≠ f w := fun eq => vw (placement_name_injective s hv hw eq)
  let T : Finset V := {f u,f v,f w}
  have count : T.card = 3 := by simp [T,uv',uw',vw']
  have incl : T ⊆ G.neighborFinset (f m) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | other
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mu)
    rcases Finset.mem_insert.mp other with rfl | last
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mv)
    · rw [Finset.mem_singleton.mp last]
      exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s mw)
  have bound := Finset.card_le_card incl
  rw [count,SimpleGraph.card_neighborFinset_eq_degree] at bound
  omega

theorem metric_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (db : ℕ → SearchRow) (additional : ℕ → ℕ → MetricWitness)
    (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => metricOK d k E (additional row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  cases result : additional i j with
  | none => simp [result,metricOK] at pass
  | route path =>
    rw [result] at pass
    exact route_guard_sound state distance.ge path pass
  | crowd m u v w =>
    rw [result] at pass
    exact crowded_mark_impossible G state atA atB pass

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

/-- A cyclic ordering with marked names zero and one separated by `arc`
steps. Every other name appears once, in increasing order. -/
def ringPositionName (arc position : ℕ) : ℕ :=
  if position = 0 then 0 else if position = arc then 1
  else if position < arc then position+1 else position

def ringEdges (length arc : ℕ) : EdgeList :=
  (List.range length).map fun j => (ringPositionName arc j,ringPositionName arc ((j+1)%length))

def admissibleRing (length arc : ℕ) : Prop :=
  2 ≤ arc ∧ 2*arc ≤ length ∧ length ≤ 21 ∧ length ≠ 4 ∧ length ≠ 8 ∧ length ≠ 16

instance (length arc : ℕ) : Decidable (admissibleRing length arc) := by
  unfold admissibleRing
  infer_instance

structure RingSeed {V : Type*} (G : SimpleGraph V) (a b : V) (length arc : ℕ) : Prop where
  admissible : admissibleRing length arc
  placed : ∃ xs, Placement G a b xs length (ringEdges length arc)

/-- Either no admissible named ring exists, or a largest such ring exists.
A larger ring can be certified by a concrete name-preserving embedding. -/
theorem longest_ring_cases {V : Type*} (G : SimpleGraph V) (a b : V)
    (empty : (∀ n j, RingSeed G a b n j → n ≤ 0) → Dyadic G)
    (step : ∀ n j, RingSeed G a b n j → (∀ m i, RingSeed G a b m i → m ≤ n) → Dyadic G) :
    Dyadic G := by
  classical
  let lengths := (Finset.range 22).filter fun n => ∃ j, RingSeed G a b n j
  have included {n j : ℕ} (seed : RingSeed G a b n j) : n ∈ lengths := by
    have cap := seed.admissible.2.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),j,seed⟩
  by_cases existsRing : lengths.Nonempty
  · let n := lengths.max' existsRing
    have present : n ∈ lengths := Finset.max'_mem lengths existsRing
    obtain ⟨j,seed⟩ := (Finset.mem_filter.mp present).2
    exact step n j seed (fun m i other => Finset.le_max' lengths m (included other))
  · exact empty (fun n j seed => False.elim (existsRing ⟨n,included seed⟩))

inductive RingWitness where
  | none
  | adjacent
  | crowd (m u v w : ℕ)
  | longer (length arc : ℕ) (labels : List ℕ)
  deriving Inhabited

def ringRow (n arc : ℕ) : SearchRow := ⟨n,ringEdges n arc,0,[],[]⟩

def ringOK (largest k : ℕ) (E : EdgeList) : RingWitness → Bool
  | .none => false
  | .adjacent => edgeBit E 0 1
  | .crowd m u v w => crowdOK E k m u v w
  | .longer n arc labels =>
    decide (largest < n ∧ admissibleRing n arc) && checkedCopy k E (ringRow n arc) labels

theorem ring_guard_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {k largest : ℕ} {E : EdgeList} {xs : List V} (s : Placement G a b xs k E)
    (apart : ¬ G.Adj a b) (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (maximal : ∀ n arc, RingSeed G a b n arc → n ≤ largest) (guard : RingWitness)
    (pass : ringOK largest k E guard = true) : False := by
  cases guard with
  | none => simp [ringOK] at pass
  | adjacent =>
    have edge := edgeBit_sound s (i := 0) (j := 1) pass
    have marks := placement_names s
    change G.Adj (name xs a 0) (name xs a 1) at edge
    rw [marks.1,marks.2] at edge
    exact apart edge
  | crowd m u v w => exact crowded_mark_impossible G s atA atB pass
  | longer n arc labels =>
    simp only [ringOK,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨ys,embedded⟩ := checkedCopy_sound s (ringRow n arc) labels pass.2
    have bounded := maximal n arc ⟨pass.1.2,ys,embedded⟩
    exact (Nat.not_lt_of_ge bounded) pass.1.1

theorem ring_search_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {largest bound total root seedSize : ℕ} {seedEdges : EdgeList}
    (cap : Fintype.card V ≤ bound) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) (apart : ¬ G.Adj a b)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (maximal : ∀ n arc, RingSeed G a b n arc → n ≤ largest)
    (initial : ∃ xs, Placement G a b xs seedSize seedEdges)
    (db : ℕ → SearchRow) (witness : ℕ → ℕ → RingWitness) (labels : List ℕ)
    (within : root < total) (start : checkedCopy seedSize seedEdges (db root) labels = true)
    (allRows : ∀ i : Fin total, guardedRowValid db
      (fun r j k E => ringOK largest k E (witness r j)) bound i = true) : Dyadic G := by
  obtain ⟨xs,place⟩ := initial
  obtain ⟨ys,ready⟩ := checkedCopy_sound place (db root) labels start
  by_contra none
  exact guarded_row_sound G floor ordinary cap db _ total
    (fun i j _ _ _ s ok => ring_guard_sound G s apart atA atB maximal (witness i j) ok)
    allRows none root within ys ready

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

/-- The ordinary checker verifies the decoded adjacency data, each cycle and each injection. -/
structure PackedRow where
  header : ℕ
  graph : ℕ
  excluded : ℕ
  branch : List ℕ
  deriving Inhabited

def belowMask (mask n : ℕ) : List ℕ :=
  (List.range n).filter fun j => mask.testBit j

def triangularIndex (a b : ℕ) : ℕ := a*(a-1)/2+b

def unpackEdges (mask n : ℕ) : EdgeList :=
  (List.range n).flatMap fun a =>
    ((List.range a).filter fun b => mask.testBit (triangularIndex a b)).map fun b => (a,b)

def unpackImages : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | left+1, j, mask, digits =>
    if mask % 2 = 0 then j :: unpackImages left (j+1) (mask/2) digits
    else digits%32 :: unpackImages left (j+1) (mask/2) (digits/32)

def unpackPath (E : EdgeList) (n last : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, reversePath => reversePath.reverse ++ [last]
  | steps+1, digits, u, reversePath =>
    let choices := (List.range n).filter fun v =>
      decide (v ≠ last ∧ v ∉ reversePath) && edgeBit E u v
    let next := choices[digits % choices.length]?.getD 0
    unpackPath E n last steps (digits/choices.length) next (next :: reversePath)

def unpackAction (shift idx n pivot j : ℕ) (E : EdgeList) (code : ℕ) : Outcome :=
  let payload := code/6
  match code%6 with
  | 0 => .previous 0
  | 1 => .ring pivot j (unpackPath E n j 2 payload pivot [pivot])
  | 2 => .ring pivot j (unpackPath E n j 6 payload pivot [pivot])
  | 3 => .ring pivot j (unpackPath E n j 14 payload pivot [pivot])
  | 4 => .previous (idx-1-payload)
  | _ =>
    let delta := payload % (2^shift)
    let mapping := payload / (2^shift)
    let k := mapping % 32
    let fields := mapping/32
    .copy (idx-1-delta) (unpackImages k 0 (fields % (2^k)) (fields/(2^k)))

def unpackRow (shift idx : ℕ) (p : PackedRow) : SearchRow :=
  let n := p.header % 32
  let i := p.header / 32
  let E := unpackEdges p.graph n
  ⟨n, E, i, belowMask p.excluded n, p.branch.zipIdx.map fun a =>
    unpackAction shift idx n i a.2 E a.1⟩

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

/-- Numerical fields only select witnesses. The generic row checker validates
the resulting cycles and injections before kernel soundness is applied. -/
def base64Digit (c : Char) : ℕ :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then n-65 else
  if 97 ≤ n ∧ n ≤ 122 then n-97+26 else
  if 48 ≤ n ∧ n ≤ 57 then n-48+52 else
  if n = 43 then 62 else 63

def readWord (s : String) : ℕ := s.toList.foldl (fun n c => n*64+base64Digit c) 0

def leadingZeroBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, bits => if bits%2 = 0 then 1+leadingZeroBits fuel (bits/2) else 0

def variableField (bits : ℕ) : ℕ × ℕ :=
  let width := leadingZeroBits 64 bits
  let scale := 2^width
  let data := bits/(2*scale)
  (scale + data%scale - 1,data/scale)

def decodeRingNames (p : List ℕ) : RingWitness :=
  let forward := p.rotate (p.idxOf 0)
  let index := forward.idxOf 1
  let oriented := if 2*index ≤ p.length then forward else 0 :: forward.tail.reverse
  .longer p.length (min index (p.length-index)) (0::1::oriented.filter fun v => decide (1 < v))

def crowdedAt (k : ℕ) (E : EdgeList) (m : ℕ) : RingWitness :=
  match (List.range k).filter fun x => edgeBit E m x with
  | u::v::w::_ => .crowd m u v w
  | _ => .none

def decodeRingAction (idx n pivot j : ℕ) (E : EdgeList) (code : ℕ) : (Outcome × RingWitness) × ℕ :=
  let tag := code%8
  let payload := code/8
  if tag < 3 then
    let (rank,rest) := variableField payload
    let steps := if tag = 0 then 2 else if tag = 1 then 6 else 14
    ((.ring pivot j (unpackPath E n j steps rank pivot [pivot]),.none),rest)
  else if tag = 3 then
    let (delta,rest) := variableField payload
    ((.previous (idx-1-delta),.none),rest)
  else if tag = 4 then
    let (delta,rest) := variableField payload
    let k := rest%32
    let mask := (rest/32)%(2^k)
    let digits := (rest/32)/(2^k)
    let names := unpackImages k 0 mask digits
    let changes := (belowMask mask k).length
    ((.copy (idx-1-delta) names,.none),digits/(2^(5*changes)))
  else if tag = 5 then
    ((.previous 0,crowdedAt (max n (j+1)) ((pivot,j)::E) (payload%2)),payload/2)
  else if tag = 6 then
    let length := payload%32
    let (rank,rest) := variableField (payload/32)
    let p := unpackPath E n j (length-2) rank pivot [pivot]
    ((.previous 0,decodeRingNames p),rest)
  else ((.previous 0,.adjacent),payload)

def decodeRingActions (idx n pivot : ℕ) (E : EdgeList) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × RingWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then (.previous 0,.none)::decodeRingActions idx n pivot E seen count (j+1) bits
    else
      let (act,rest) := decodeRingAction idx n pivot j E bits
      act :: decodeRingActions idx n pivot E seen count (j+1) rest

def decodeRingCell (bound idx : ℕ) (text : String) : SearchRow × List RingWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let graphData := tail/2^(5*count)
  let graphWidth := n*(n-1)/2
  let E := unpackEdges (graphData%(2^graphWidth)) n
  let countActions := n + (if n < bound then 1 else 0)
  let actions := decodeRingActions idx n pivot E seen countActions 0 (graphData/2^graphWidth)
  (⟨n,E,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

/-- Four distinct named neighbors contradict the degree-three condition at
a neighbor of either exceptional vertex. -/
def fullNeighborOK (E : EdgeList) (k m center u v w z : ℕ) : Bool :=
  decide (m < 2 ∧ center < k ∧ u < v ∧ v < w ∧ w < z ∧ z < k) &&
    edgeBit E m center && edgeBit E center u && edgeBit E center v &&
    edgeBit E center w && edgeBit E center z

theorem full_neighbor_impossible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) {m center u v w z : ℕ}
    (valid : fullNeighborOK E k m center u v w z = true) : False := by
  classical
  simp only [fullNeighborOK,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨hm,hc,hu,hv,hw,hz⟩,touch⟩,atU⟩,atV⟩,atW⟩,atZ⟩ := valid
  let f := name xs a
  have names := placement_names s
  have edge : G.Adj (name xs a m) (f center) := edgeBit_sound s touch
  have thin : G.degree (f center) = 3 := by
    apply near
    have casesM : m = 0 ∨ m = 1 := by omega
    rcases casesM with rfl | rfl
    · rw [names.1] at edge
      exact Or.inl edge
    · rw [names.2] at edge
      exact Or.inr edge
  have differ {i j : ℕ} (hi : i < k) (hj : j < k) (ij : i < j) : f i ≠ f j :=
    fun eq => ij.ne (placement_name_injective s hi hj eq)
  have uv := differ (by omega : u < k) (by omega : v < k) hu
  have uw := differ (by omega : u < k) (by omega : w < k) (by omega : u < w)
  have uz := differ (by omega : u < k) hz (by omega : u < z)
  have vw := differ (by omega : v < k) (by omega : w < k) hv
  have vz := differ (by omega : v < k) hz (by omega : v < z)
  have wz := differ (by omega : w < k) hz hw
  let T : Finset V := {f u,f v,f w,f z}
  have count : T.card = 4 := by simp [T,uv,uw,uz,vw,vz,wz]
  have all : T ⊆ G.neighborFinset (f center) := by
    intro y hy
    have member : y = f u ∨ y = f v ∨ y = f w ∨ y = f z := by simpa [T] using hy
    rcases member with rfl | rfl | rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atU)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atV)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atW)
    · exact (G.mem_neighborFinset _ _).mpr (edgeBit_sound s atZ)
  have bound := Finset.card_le_card all
  rw [count,SimpleGraph.card_neighborFinset_eq_degree,thin] at bound
  omega

inductive LocalWitness where
  | ordinary (check : MetricWitness)
  | full (m center u v w z : ℕ)
  deriving Inhabited

def localOK (d k : ℕ) (E : EdgeList) : LocalWitness → Bool
  | .ordinary w => metricOK d k E w
  | .full m c u v w z => fullNeighborOK E k m c u v w z

theorem local_search_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  cases thing : advice i j with
  | full m c u v w z =>
    rw [thing] at pass
    exact full_neighbor_impossible G state near pass
  | ordinary w =>
    rw [thing] at pass
    cases w with
    | none => simp [localOK,metricOK] at pass
    | route route => exact route_guard_sound state distance.ge route pass
    | crowd m u v w => exact crowded_mark_impossible G state atA atB pass

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

/-- Distance witnesses and full degree-three neighborhoods share the ordinary
cycle and subgraph encodings. Every decoded result is checked by localOK. -/
def decodeLocalAction (idx n pivot j : ℕ) (E : EdgeList) (code : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  let tag := code%8
  let payload := code/8
  let size := max n (j+1)
  let updated := (pivot,j)::E
  if tag < 5 then
    let (base,rest) := decodeRingAction idx n pivot j E code
    ((base.1,.ordinary .none),rest)
  else if tag = 5 then
    let m := payload%2
    let guard : LocalWitness :=
      match crowdedAt size updated m with
      | .crowd m u v w => .ordinary (.crowd m u v w)
      | _ => .ordinary .none
    ((.previous 0,guard),payload/2)
  else if tag = 6 then
    let length := payload%32
    let (rank,rest) := variableField (payload/32)
    let route := unpackPath updated size 1 (length-2) rank 0 [0]
    ((.previous 0,.ordinary (.route route.tail)),rest)
  else
    let center := payload%32
    let mark := if edgeBit updated 0 center then 0 else 1
    let guard : LocalWitness :=
      match (List.range size).filter (fun v => edgeBit updated center v) with
      | u::v::w::z::_ => .full mark center u v w z
      | _ => .ordinary .none
    ((.previous 0,guard),payload/32)

def decodeLocalActions (idx n pivot : ℕ) (E : EdgeList) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then (.previous 0,.ordinary .none)::decodeLocalActions idx n pivot E seen count (j+1) bits
    else
      let (act,rest) := decodeLocalAction idx n pivot j E bits
      act :: decodeLocalActions idx n pivot E seen count (j+1) rest

def decodeLocalCell (bound idx : ℕ) (text : String) : SearchRow × List LocalWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let graphData := tail/2^(5*count)
  let graphWidth := n*(n-1)/2
  let E := unpackEdges (graphData%(2^graphWidth)) n
  let countActions := n + (if n < bound then 1 else 0)
  let actions := decodeLocalActions idx n pivot E seen countActions 0 (graphData/2^graphWidth)
  (⟨n,E,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

/-- Read a sorted list of bit positions as nonnegative gaps. Each gap stores
a unary quotient and a low binary remainder. -/
def graphChanges (scale : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, bits, mask => (mask,bits)
  | count+1, lower, bits, mask =>
    let quotient := leadingZeroBits 64 bits
    let tail := bits/(2^(quotient+1))
    let index := lower + scale*quotient + tail%scale
    graphChanges scale count (index+1) (tail/scale) (mask+2^index)

def compactGraphField (basis width bits : ℕ) : ℕ × ℕ :=
  let data := bits/2
  if bits%2 = 0 then (data%(2^width),data/(2^width))
  else
    let count := data%64
    let shift := (data/64)%4
    let fields := graphChanges (2^shift) count 0 (data/256) 0
    ((basis%(2^width)).xor fields.1,fields.2)

def decodeCompactLocalCell (bound idx basis : ℕ) (text : String) : SearchRow × List LocalWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let fields := compactGraphField basis (n*(n-1)/2) (tail/2^(5*count))
  let E := unpackEdges fields.1 n
  let actions := decodeLocalActions idx n pivot E seen (n+(if n < bound then 1 else 0)) 0 fields.2
  (⟨n,E,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

/-- The sorted neighbors of every currently named vertex. The final row checker
rechecks each returned witness against the original edge list. -/
def rowNeighborhoods (n : ℕ) (E : EdgeList) : Array (List ℕ) :=
  ((List.range n).map fun u => (List.range n).filter fun v => edgeBit E u v).toArray

def insertNeighbor (j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | x::xs =>
    if j < x then j::x::xs else if j = x then x::xs else x::insertNeighbor j xs

def saturatedMark (m : ℕ) (neighbors : List ℕ) : Option (Outcome × LocalWitness) :=
  if m < 2 then
    match neighbors with
    | x::y::z::_ => some (.previous 0,.ordinary (.crowd m x y z))
    | _ => none
  else none

def saturatedNeighbor (c : ℕ) (neighbors : List ℕ) : Option (Outcome × LocalWitness) :=
  match neighbors with
  | x::y::z::w::_ =>
    if x < 2 then some (.previous 0,.full x c x y z w) else none
  | _ => none

def squareAcross (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := old[u]?.getD []
  let nv := old[v]?.getD []
  nu.findSome? fun a =>
    if a = v then none else
    (nv.find? fun b => decide (b ≠ u) && (old[a]?.getD []).contains b).map fun b =>
      (.ring u v [u,a,b,v],.ordinary .none)

/-- Extending one edge can overflow an endpoint degree, introduce an excessive
degree at a neighbor of an exception, or complete a square. These alternatives
need no stored path or selected endpoint. -/
def forcedLocal (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := insertNeighbor v (old[u]?.getD [])
  let nv := insertNeighbor u (old[v]?.getD [])
  saturatedMark u nu <|> saturatedMark v nv <|>
    saturatedNeighbor u nu <|> saturatedNeighbor v nv <|> squareAcross old u v

def residualLocalAction (idx n pivot j : ℕ) (E : EdgeList) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  let fields : ℕ × ℕ :=
    if bits%2 = 0 then (1,bits/2)
    else if bits%8 = 1 then (4,bits/8)
    else if bits%8 = 3 then (2,bits/8)
    else if bits%8 = 5 then (3,bits/8)
    else (6,bits/8)
  decodeLocalAction idx n pivot j E (fields.1+8*fields.2)

def saturatedActions (idx n pivot : ℕ) (E : EdgeList) (old : Array (List ℕ)) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::saturatedActions idx n pivot E old seen count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some act => act::saturatedActions idx n pivot E old seen count (j+1) bits
      | none =>
        let (act,rest) := residualLocalAction idx n pivot j E bits
        act::saturatedActions idx n pivot E old seen count (j+1) rest

def decodeSaturatedCell (bound idx basis : ℕ) (text : String) : SearchRow × List LocalWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let fields := compactGraphField basis (n*(n-1)/2) (tail/2^(5*count))
  let E := unpackEdges fields.1 n
  let actions := saturatedActions idx n pivot E (rowNeighborhoods n E) seen
    (n+(if n < bound then 1 else 0)) 0 fields.2
  (⟨n,E,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles.LocalDistance6

open SimpleGraph

private def bank0 : Array String := #[
  "ND0PEBoNoP8CsJ4D8KcBj6Mp1", "DdD0PEBoP8CsJ4D8KcBj3Mp0", "DeIDiA/A/ACBuJ4D8KcBjTkmT", "DBjBnwGwewd4FQg3EG9KCkTwGoBChk5sqV",
  "Gr4AvgBYBeAF4BMFIN5BuKRPAagcBj5nmV", "Bx8eQOG4aQVVthPAagcBjaMp1", "BvHx5A4bhpBVVhPAagcBjWDp0", "N5A5AsKQKQDCEG4g3ZRPAagcBi0nmT",
  "N/A/ArAvAagcBiYroS", "aCACBcEagcBh1qoR", "BtwXAwagcBhyklw", "G0agcBh3Kmv",
  "2cBg1Emu", "Bg7GDuwzwOKEG4g3vKeEUwWEChk3MqV", "Bthsdhsa8BeAMEQvIXqeEUwWEChkUnmU", "HwXB8FwOHgiAioElPCKYDABj0lqV",
  "DVwHwFwHwEQFQFVPCKYDABjSDk0", "DQwAwIwMY2DYPCKYDABi4tnz", "GpgZGBsDGwCKYDABiYLnS", "GjBMCZ4KYDABh2jnx",
  "NSYPDDABg1jnQ", "FgfoDQfYHYEYDGoGwRk/IAISDAOHL7QBoBjZNn1", "NcFQFQJYC2AnL7QBoBi3spU", "ofEoAApLowetpTIUfawUkAAApMIuetpTIUfawUmcC8C17QBoBiaMpV",
  "DaHxKAAKIujB62lMhR9rBRFWcC8C17QBoBiXMpU", "bSBaBSBaB7QBoBhyDkz", "NnAvAnAvACBuEDfQBoBhTkmS", "LwLwLYDw8FuSACHDKeekCRwBjVlnV",
  "BSDuAAgIM4O4ACAgyg7gAICD4Ng7gAICDKee8BhwBjVqnV", "EwEwLD4PgyYN8FfBTzxgBwBi4LnV", "N3AXA3AXANgLCrzxgBwBiZspU", "N6BoOgaA8DirxgBwBh2EpT"]

private def bank1 : Array String := #[
  "qCoOg7A7AjAYiDYI0fkAEJBvxmhXDoVBvGBm6Nn1", "CnxFAAFZdGD1tKZCh9rBWdRARUDxmhXDoVBvGBmXJqV", "GoiICoCICoAAACeJmhXDoVBvGBlyDk0", "NXgLwF4C8AYKQbksg3AAAkYOhXDoVBvGBlZHmT",
  "NZAyBkDIDCEG4g3UVXDoVBvGBk0nmS", "NcHCAACAwK2lMhVrA6YFXDoVBvGBk3qmx", "DXAoWAAHVAjoVBvGBj3Flw", "G0S2lMhVrA64EVBvGBi1qmv",
  "G2QpvGBh2llu", "NEG5vGBh0ElN", "BGBxgcGB1gOBYThgBAcBiaOoV", "GxgcYHVgOBYThgBAcBiXNoU",
  "GzBzB2F8BhgBAcBh3Dnz", "IwOMDLAzgPAOCdR5wACc6AgGAcBiZvqV", "BpYGWBrwFnAUggGAcBiXMn0", "BsYHGBnAeAcE+BgACeIgGAcBh3NoT",
  "QYBwYBhgZhzB2FhOOaHAecBjXlp1", "DAYMB7GBgAAJozBWBMEAAAmwuOKAAcBiZun1", "GhgYYHMG+BgACeNhcFhPgYAAnQuKAAcBh3uoU", "GhgYYHMGS2FwWFyqAAcBhYOnz",
  "DZg5g7gbAqcBg4qmy", "DbD0HgqcBg3qmx", "EYHGBlwHwFgRYEhjyADABi4tpV", "bAwBwMAdwcRYHBjyADABiYup0",
  "wBgMAYYHKeAABSTgYpgYcMEADABiZRp1", "DQGAMBgDDA1TgYpgYMEADABh5xpU", "NDAwwOcBYJgpgEADABhZNoz", "DRg6gcLCsDABg3toy",
  "N1A1AuBsCjABg1qmx", "BxEQBxEAcweFYIp8jswBwBj6Sp1", "G8REAcweFYIp8jswBwBj5Pp0", "GzBMFYZ8jswBwBjYppT"]

private def bank2 : Array String := #[
  "Ba4C4F4VAeAggK7AABiaSp1", "Bq4C4F4VAeAggK7AABiZRp0", "PQD0AUCsArAShgtQCgBi1Em1", "B2AdgBgLgAAAR4bZQwX9gABi4Km1",
  "D4D4BhpoHwAAAiIMrKGC7AABiXqm1", "GqwCsBMDEYAAACdCSmC7AABh5xpU", "1cBcCwyYOW7AABhYjpT", "G4EwTBGBZMFehAIAYBBjZtqV",
  "b0FhYTBJYWhAIAYBBi5NqV", "3oOgVgFYCEAgCgBh1Em0", "CNQA41AD2AwxgzgsNCsNCC1gABiWqqV", "bsGwTgAAAj4MrCC1gABh4Km0",
  "B4eAAABSXwGAAKTUDwAAAiEDAAAFMYQOAABhaKm1", "N8PBWoHgAABEYGJYQOAABhXqm0", "NzAzAGAMCIgAIlA3AItwOAABg5Loz", "3YNgMBgiIACJwOhoOAABg1loy",
  "GzBMEYCQtcKAVFlx", "BvwWFwUAXsnQ", "GhBxoUAWEnP", "3QhBuAUnmO",
  "KDKDjAFA5BLXhI8pmzoBk3tqV", "NjAjAJAJAY8JApmzoBj1Em0", "GDGDOAMDcLCwrDXhI8qrToBk3tqV", "C4C4BsAOAOA2BbAAAFEbXhIFEToBj6Km1",
  "GtA0B4BQFA8Fa3hIFEToBjVqm0", "b+B+A4GwCYDFIFEToBi5Moz", "BoIAIFB4CwZIFEToBi2Eoy", "3Q0MEG4QN1EToBiTkmR",
  "BcwdtDABkGAG0wBxgXODIFNpwBlVqp1", "HnwAewf8AZgYZjBrhnBmJODIFNpwBk1lp1", "3AYAPUCwwOxg5ODIFNpwBkYwpU", "YYAABSXwGAAKTsGhWFQIDIFNpwBj6RpV"]

private def bank3 : Array String := #[
  "NMNXYNCsKgTygFABiYvpU", "DfgzzcOMCkDygFABh1Flz", "CYBsfegB96AHsAhWEmigmAFABi4sqV", "SpQAAKzsYGefQRgUgaKKAFABiVFl1",
  "G9gdgGAAACeNhU4KKAFABh5Mo0", "aS3BcDYGhJKAFABhWKmz", "N+D4GOKiFABg2soy", "HgeDYJD46CsIwHAABhaSp1",
  "NeB4Ng46CsIwHAABhZNp0", "BpsAbAGHQWEggAJYjiKTDpTjmgXAABg4spT", "DA1oBaAWCYHgpgnRjqHAABjZNqV", "NHAuC4GwAAAJMLQSThjqHAABi5Km1",
  "J4mwBsAYbYSCAAlQ1OGaHAABiaMpV", "aAAAmQngHgMcSCAAlw1GaHAABh2spU", "DWX0D0AuAPAlGIACQg6HAABhWDoz", "FQDjAg4A4OAPM0DjDt4WAABh1Fl1",
  "G3BcDYCQcl4WAABhYqm0", "b2B2AYWFUZYAAJ42AABg4spT", "CsAWBGWAACcgAAJzkGQAAASkFwwACgBh1Em1", "GGTAcZYAAJogAAJo6Gg8AAAErBtnJAAABhVqm1",
  "3sDsAwjLAABPGwkEABLQaoywAAToZAAABg4spU", "DewOwDAlsJRiAAl4NXKAZMoz", "Jz8HwMcSCAAkEDVGWAACYgmSWAABh6MpV", "Jo9gdgGG2EoxAASGBqAAATMFwxQAABh5so1",
  "DQAAE8fg+BjiQQAEigaoywAATUExQAABhWspU", "aS/B8DHEoxAASOBqcVQAABg2soz", "2wsDBIWIbgADjwGQbgAAj8CAYnmS", "N44YiG4AA5EBEG4IKAWnmR",
  "BthnwLAAXpnQ", "BvCBAAVJnP", "G3AuC4ASDku", "fB8DCwbhvBTm0ADprQQXCJ4RBrcBmaKm1"]

private def bank4 : Array String := #[
  "Dfg+BhYN4Kc2gAcjRliAAcBiXKm0", "aWATAFgJgTFiAAcBh5Loz", "NOAsA4FgscBg1poy", "arASsBgAA5hcBgyklx",
  "EcBjB1AUFlhWFhqADABiaNpV", "BscBjB1AUFlhWFhqADABiXNpU", "BuwGGwIMDhxqADABh1joz", "aYagagNgTm0ADjBjABg1qmy",
  "BgDAwD+D4GMoNwsIR4AEABh3joV", "BuwbAMHWCVh4AEABhWsp0", "NMDAAACWM5tAA6QXCEABg3Kmz", "wwD8PAGA6gIACc8NBcOKBIBABiXuqV",
  "GmBg2A0DiAB2guEoFgABhXqnU", "BnnmBmBPBTAoYGgABh3uoV", "MDDQAAEyFsBoHEADggUlBAAABhXqnV", "NMDDUAABNhbAAAAkIM5tAA4YFwhAAABg5qm0",
  "awxSvAAABIwZzaABxQNEAYKmz", "NmCMCYFFgABxwIAAI6CAYlly", "DbCYLCAAHJA+KAWllx", "bYPgUAXMnw",
  "+D4GFg1g2uYACEvBTm0ADmgaUsHcOAcBjXKm1", "DSwCwCYBMBMCYsHcOAcBi5rpU", "04DgLAWBYLHcOAcBiVppT", "arAKwFmAADpgXcOAcBiSkly",
  "YMYOoJwABBhssKwMHcCaABi6Op1", "0YOoJwABChssKwMHcCaABi4Op0", "BphqBqAAAEOGhsCcQAOyBncCaABiVqnT", "GzBMEYEAAO2BJXcCaABiXFly",
  "CgoKwCsA1zAAQMHHNoAHdA2aHcSCgBjVEm1", "BrDEQRAAAEFBngAAAkjOIAHfA6HcSCgBi1DnU", "wMGuYACDglBtcMABLGc2gAcCAgAAFJrND2t4ABjYKm1", "GsMAABCQWN4AAAJEM4gAcGAtcDAAURtD2t4ABi4qnU"]

private def bank5 : Array String := #[
  "BhiEWuNgAKS1wMABSQAAhYLwAAASYZxAA4UBa4GAApjSGOEwE9BwBk2qnV", "awxCJgABRFVrmAAhoLwNcMABKhnNoAHDgJLGOEwE9BwBkXKm0", "BswTBGAAABLha4YACXDAADiQEAACTguEwE9BwBj5Flz", "BthYTAIsAAOLAZFEwE9BwBjWlly",
  "DQAAgMC1zAAQGBsHwKE9BwBiYMnx", "0oXiIKE9BwBiWsnw", "biBiBCDdwBg0nmP", "BwNg2A5gDOYA+KwnLMFJZgABj5qqV",
  "32AMDCYOYOwWQbSyMJCpsP//HojJIU2HNTj0bMFJZgABjZMp0", "BgeAwSUAclAGAAAUlYLgyXglBgABi5Dp1", "BquwWFgWBlgcQ3kG/glBgABiZHmU", "C0AtAEwBGRgADmwFTxwUBoBi3ll1",
  "dgDAwGDGDsIwOqU8AACiKlmOBgABi5Mp1", "BOmAAArOrAYGEwcwcQ3AAD+GQbqqeOBgABiZHmV", "Br4DDBhmHxMHUS+OBgABh5spU", "bEGYxsZFh1OBgABhWDpT",
  "a4MMWHYcQ3AAD1BEG5gABgzkmS", "BqMAjAZ8BgABg3poR", "LAIPAPAsyVgTgABiaRpV", "0sAg8A8CyVgTgABiYkpU",
  "GmGGDAwYwcQ3AAD9BEG9gTgABhzkmT", "fB8FgxRcFwMZ4WM0JAWBBjWEqV", "NXAXA+DQzBBuEDczQkBoBiTkmU", "RgMsDMNjMO2wOzMA3NoAHZgNmAdaZaDgABi3Km1",
  "N/AMJg5g4huAAHlAyDdWZaDgABiZnmU", "KTKeAABSQQOGLDsOIbgAB5wIg3AAAKYmaDgABh6HmV", "GqggcMWHYcQ3AAD0gRBuSmaDgABh5HmU", "BuYGYA4Bhy8aDgABhZQoz",
  "BuwbAUDBDgABg4Eoy", "lgOxgDAwDAwDzBgPcDSCYMhuAAHvAiDdydeADABizkmV", "NnARgOYmCmCdeADABiZNp0", "KTGTAABSagTA7LCsNeADABh6Np1"]

private def bank6 : Array String := #[
  "Gq1AmB2WFYHJ5CoKDABkYtp0", "G1BUBhQKA5tAA4OAZ5CoKDABjVqmz", "cHAcAIFB4B4Ahgg8hULBoBj2EqV", "GogAQAEBoZgg3CBu8hULBoBjTkmU",
  "FhYUeYMDZhgAJ45qG8hUJeABjaLp1", "aeB+B+BYGEQ3AAD/gZBuq8hUJeABjXHmU", "CQAgAgcMAAAFJa4GAApMQ3AADwQEQbgAAFMXkKhIABi6HmV", "1IAQAQOGFYhuAAHhgIg3JXkKhIABi2nmU",
  "DQAAJSC1wYACfDywAA4qAXkKhIABi3llz", "b8HwVitgAAAjECKhIABh4voS", "BoQBBPBMLIABg3roR", "VgFYC1gNYB8MAARm8BTZAUBoBi3poV",
  "YMYOUAMDsL0DYwhABFFTRA0BoBi3toV", "DMDMCMBrgMABWdqOwIwhABHFTbBgBoBi4voV", "2DYJg1rgMABVFW+DWMIQARIVN8ABoBiXroV", "38D8BwNgDYDwYt8ABoBh5spU",
  "aCACBQeAeAIZoBg2EpT", "BuhoZgg3CBvoBgzkmS", "JgD2AM9gD2DJgEwJgwADgcBh6Lp1", "aWAfgGfgGWAsFjgcBhXrp0",
  "NvD8OxsAAActALgcBhSklz", "BgGAWA2MDApPAAEXBvBQSADABh6Lp1", "BpgYDgeIMEISADABhVpp0", "VBUBQUQAAKTZYVhYOADABh5NqV",
  "0wVKAoGwKJzaABzUA1jABhVqm0", "xsAPGwAwMAxYDBgOJgDDA6EHAJA+ABiXMpV", "YGEIjAACs62AAAAURnNoAHOQDcEIAA+ABh3Km1", "BqBqB2B2AYWFSyDaWRhIU5h//4+sBMPAeABh3MpV",
  "YGG+gegNgK6E4gAc9AKRgAeABhWKnV", "NjAcNwwAAROBjAZYAAc/AIAACZg+ABg5ll0", "2YKOjAABFIGYIAAdBAKi+ABg2llz", "bYWBhENwAA/MBkG+i+ABg3HmS"]

private def bank7 : Array String := #[
  "DYBYEwAKAGAoAYAAItAhgQAA6KAZg7S4kAABiXFl1", "DXQHQGwIg9Cc2gAdHAKS4kAABh5qm0", "DwPBsEh8NoDAAUmsJwQkAABh5tqV", "NNgDYAwa4GAAoirYTEAAkQjJIU2HNTj+wEQkAABhZMp0",
  "pJsAbAGFhMQACTDVpIkAABh3Mp1", "BRE8A8BjeJiAASoanAkAABhWsp1", "N19A9ALgC4DQkIABLhkAABg2DpU", "SpNruMABUIGMCDgDg4AwAAR2BAAHUwCYciCAaABiXFl0",
  "CYJghQDhQDAABHoEAAApMptdjAAUmAAHVQCxyJ4AABh6Fl1", "2YJghQDhQDAABH4FWAAHVwCxyJ4AABh2ll0", "EqTa7jAAVOBjAi4A4uAMAAEQQEAAdZANh2CAaABh3Fl1", "DAwFwDx0p04gAFZnTAAEQwGoCPdZ4AABiZrqV",
  "NmCYI0A40AwAARFAVYAAddAPG5Z4AABh2ll1", "3sDsAwJbCqU8AACnDZ4AABhZMp0", "pPYHYBhYSEAAl4NQAABQQTB4AABhXMpV", "DVfg+BjiYgAEggapTwAAKGD4AABg2sp0",
  "D4PgYlPAAApMptdjAAUniYgAEhgapTwAAKKCIAAABg5Mp1", "Dfg+BhVrgYACiPEhAAJFA1OKAZspU", "DbCwMAAAJHAtcMABI4GIbgAB5kAyDcAACQYCAZHmT", "BvHDCQsQ3AADzYBEG4oKAWnmS",
  "G3gXgYqCrAAYJnx", "BuQZAjgAVpnw", "G3BcCEC4ASDkv", "GkN+YFgADZ0ATBuAWolO",
  "aQ3p8BTBuAVolN", "0QbkLxBeARAjs", "DRBeATEir", "NsG5CdheATBkK",
  "eBFwOGwJYWE5NnFygshdOr6nsvPhrZDqV", "aHAHBVQExzygFIPCY3q6LlwBLYLpU", "GBEoAdSgB/B8GOSbnkoLIXTYr6nsvPhr4qp1", "CJgDqYA5ThHwAAojowDBYLA5NnkoLIXTYr6nsvPhraRp1"]

private def bank8 : Array String := #[
  "DYmAOpgD1GAYLBYFDDAdCwBjYKpU", "NjAGDYNgrAMDDAdCwBi4Poz", "NjAGDYNgrAMDAdCwBiYvoS", "EwEwJgJgGwFgYLjhodCwBkZvpV",
  "aTATAmAmAbAWBkjhodCwBj6Qo1", "aWBYLAsB4HEjhodCwBjZwo0", "EoAAJEMYAwRhOXgABSdg2CsAwEkUAdCwBjZvpV", "2UAAEmGMAYFdg2CsAwkUAdCwBi4voU",
  "2UAAEqGYDDw8LgYUAdCwBiXspT", "DeX4PC4Lg2AdCwBh4Mny", "2wYEBDQwdCwBh3soR", "NCAQ0NAdCwBh2Enw",
  "BroGgowkJYs/+KGBUJiz04oYGwBg1qmP", "DwPAuBJigdwXBZwHhYBiaMp1", "a8DwLgSdwXBZwHhYBiWsp0", "NbgG4CwvgNYBwHhYBh1DmT",
  "FhcGFAHhQBrBcCVhYSWcBegBBjSkm1", "GowDUA1AdgBQGWBaBZwF+ABiWJnU", "DQkAwkA5gIAAD6EsAsDVwF+ABh3KmT", "GwHgmCwwOmEAAnM3FMhIY2Cc3BaTQsABiaMp1",
  "NbAeCYLphAAJozcUyEhjYJo3BaTQsABiWsp0", "2YNWuKZCQxsE8QAA8wSwCwKWTQsABh4qmT", "BGU8IAE5mBAAnMZ4AAJzMCABMha6ZTISHNgmQzCAATIZuKZCQxsEyFQ3OAsABi2Kp1", "NgNgRngAAmjMFhgezCAATYZuKZCQxsE2G4FLOAsABiaMp1",
  "2MsAAE8QAAE8ZgAAAToWuKZCQxsE6EAAPkEsAsAAABMwbOAsABh5qmU", "GxlgAAmQkthygAB9gnAcCiuAsABhWqmT", "02ARgNwKsABg4voS", "NPATA6CsABg3koR",
  "BYFgLA0HBiIELDkJgBYBjaSp1", "NWBYCwNBwYiLDkJgBYBjZEp0", "NVgFYCI2DYDkJgBYBi3MpT", "BMEwAAAJyuAuBeAIRYCnkhkAlYBj0knV"]

private def bank9 : Array String := #[
  "DAMDXFMhIY2CaOwbAWAIUwap4ABYBh3Fm1", "BqsArAQAACeLXFMhIY2CeOwbB4ABYBhZspU", "Bq4C4ES+HhYBg2spT", "BthYFwCMBYBg1DmS",
  "ECij+D4CwI4IRYACgBh2JnV", "BtQfB8BYCwAgRwCAEigBh2lp0", "aCArAKwEWAkigBhSkmz", "BjgDmCLgDMLAYLDPDwQNA+ABi4Np1",
  "1YA0A5gcEouAQNA+ABiYMpU", "mCYA4DDgOMDwysBQTwGgBBi3MpV", "cHDUwEwIwIRMAAKIzBaAoIAeABh2JnV", "BvwJgJgRgauFMAAACbCIAeABhZlm0",
  "BoQLAsEwUVhS+ABg3Fmz", "GzBMBAAAeGArAsCi+ABg3KmS", "o6P4PgLAAAAlMcFIACgBhaJnV", "No/g+AsAAACSMcFIACgBhZJnU",
  "cULAsEwWAAAEsawa4pkJBjYKSJoAABhaJnV", "1MBMCMCoGuKZCRjYJEMqJoAABhZFm0", "USm1xTITjGwUlrimQkGNgpKwLBMAAAEmGsGuKZCQY2CmLngAABhWpnV", "Bsp4AAFEVVgWCYGuKZCRjYJUNYEvgAABg3Fm0",
  "DZgmAAACXC1xTISMbBLhAAD0QFYFgAAAkMCAZKmT", "G2FgIoAAemAuDgUKAWqmS", "DWwLB5AAeqA1cKAYLnx", "NeDh5AAeuA0AVknw",
  "aYTILIN5BuAVHlv", "B8HAwYsCWmsCgyHwqoug0Bl6Op1", "b8HAwYsCWsCgyHwqoug0Bl3Fp0", "Brh2AFAdoBMB0AyHwqoug0BlYJnT",
  "Dfgo+BtAMsAwHwqoug0BkSkmy", "BsRi4C4Aqoug0BjXLoR", "aAGgPQPQGuKZCTGwRlg2ugpZTCQl5//2RlSzyHzqKoc0BmSkm1", "BwBwPg+BrimQkxsEUWDa6CllMJCXn//ZFEsBMDVLPIfOoug0Bl3Fm1"]

private def bank10 : Array String := #[
  "BrYDYDBwUsTz5yMjiwbXQUsphIS8//7I40wTAx4H1IABiZqmU", "14HgYOCliefORkSFg2ugpZTCQl5//2RIawsH1IABh1DmT", "DYAAEWFrimQkxsEWHFwFwH1IABh4roS", "2pUaBoH1IABh2roR",
  "adAJQEhIABg3qlw", "YDgUHhYWCoGcGSGaAABiYjqV", "BuNQDUBR6B6AOUYCeecjIIyGaAABh4Oo0", "N5gPDwXIYAIYmaAABhYPpT",
  "BMAoJgmDYMsGNKOaAABiZJp1", "BqQSgSgIwFQKOaAABh4pnU", "KSMGegegUKgKgDlGAnnnIyFCpoaAABh4Oo1", "aqAAAmQuHYHYDCYCYE4SHACHDoaAABhZwpU",
  "BrLR8HwYsCwDjKAnnnIyAg6AABg4wpT", "CE48AAJzCcWuKZCexsE5bAbAyYQACczcUyEhjYJyOE4ieecjIGDIeAABhaRp1", "2MsAAE0Yya4pkJzGwTRbAbAnCMugAE0ZwjJxTIT2NgmiOMoCeecjIKDIeAABhYKpU", "3VrimQkMbBPHw8FxGACDg+AABg4Poz",
  "+A8GwbBAABCQWLUOUYCefzkZMhYtQ2ulGBTCQl5//9kyGwsGLUOUYCefzkZOXJAAABhWKl1", "NjLAABNhjJrimQnMbBNh7A7AYTATAjCQ4AQsExQAABhYwpU", "DaVrimQkMbBOh7A7AYTATAlCI4AQ0FQAABg5Qoz", "1AAATmMsAAEyGMsAAE+GMmuKZCcxsE+H4PgxYBxlATzzkZDwZAAABg4FpU",
  "Gqsoi/B8GLAsA5RgJ55yMgECAYNoz", "abAIwDg4LgMAEBgYCeejFNQCAYvoS", "GngJgUULgMAECgYCeejFNwCAXpoR", "NWwYAIHAnChA3CBuATknw",
  "CQGJAZHMEmOBkCChkufR+6ABk1qpV", "DdgbAsLMKcJvgcAHhgJkufR+6ABkZvoU", "G+DwcWxVEufR+6ABj3joT", "2IlgWCfR+6ABi3Kly",
  "C8AvARgTXFMhIxsEp8lLn831CgBlSkm1", "BECaYqAcWA1xTISMbBJEQ3yUufzfsABk3Fm1", "Deg6CUESEAKjgGUufzfsABkXkoU", "GwbA2BYMGFAAAFJo+BwAeeA+Slz6PsABkaPoV"]

private def bank11 : Array String := #[
  "G+Hg8HGMUqZ7RYABiXjoU", "GwAAEqFrimQkY2CVDLAsF7RYABh5Klz", "25ZwcLRYABhWqly", "DZ0DQUFgWBT2HAB64DYABg3qmR",
  "GmEt5gAeyAyDeQb2LYABg2Hnw", "BJ8DgA9sBi+BwAe2AlwCMA+AwAe2AwEACEwgBVUA6CQBhXjoS", "GwCMBuBuBkbgiiiQABjaQp1", "bHgJgdB0CTgiiiQABi5Qp1",
  "DZsCwMDCIgAQIahHAACWIiiiQABiZPo0", "NlBQRAAAJEKiiQABh3koT", "2eDhhiIgAQoaEcAAJMKiQABhXloy", "4DT8DAwqDOEcUPQ+AABjZOqV",
  "NzUDUBKgqDwUPQ+AABi4OpU", "FJa4pkJBjYKTmBmBTBMFCkhwAgYLigg+AABi6QpV", "Gq7BsFYWEigg+AABiYNpU", "pLYFgYGERAAg4NQjgABJhhHAACSgmKGeAABiZvo1",
  "aq2BYGBhAQAISDQAAEqEAACTgqGeAABh5PoU", "a8HDDERAAhYNQjgABLhhHAACUgmeAABhYPoz", "BrwcMMQEACGg0Iti+AABg4voS", "DTCAACHgrYMAEPBW8wAP3AZBvINwAAhkCAYHnx",
  "GsQQq3mAB/ICINxBvsKAVnnw", "GiDcQbrYYAH9gPYKILxBeARAjv", "GxBEAgvGBuAUEku", "GhAEAgvGBuATEit",
  "BsCwbBnYLBoaHhJpwP3cQrejJBnaMpV", "bsCwbBYLBoaHhJpwP3cQrejJBnXspU", "amBuBkYFMFpwP3cQrejJBm4Jnz", "GtgZugaCjCQ1iz/4oBAGwUJiz04oBAFwP3cQrejJBmVqmS",
  "DfgjAG0TlnVONYZgP3cQrejJBl2lnR", "DGgDmDYM+M+guCWggfiriFZDJBnaMp1", "3GgDmDYM+OguCWggfiriFZDJBnWKp0", "GzBn0BYAAAI4rBkGggfiriFZDJBm3KmT"]

private def bank12 : Array String := #[
  "wFwLoNC4DDwE1o70mCABkXsqV", "10CwI/wAAAE0VGQ1m4KDQB1o70mCABj1DmU", "CwYaAHMCdgsDQXAJrR3jUxRYBlWKqV", "BsCYM9AAATISwAAAR4bBYAAACiImtHekxRYBk6KmV",
  "a8FgmAAAmwnAAACIg8OGutHekxRYBkXqmU", "NTAjA+ClG0TlnVON0GYNHekxRYBj2lnT", "BvQPBw8EQgARUGnekxRYBjVkoy", "beAYDaJyzqnGhAiDdxdCQb+kxRYBi1Hlx",
  "DUrCkxRYBiWJnw", "GzBIAAodAFRYBhWkkv", "CFAP7AP7AMwsKDBGDFhFFhhYBj3Fn1", "asCwOHxieFhFFhhYBjWJp0",
  "NcNw02AsBoPCoBFFhhYBi3KmT", "BswZwgADyFwpglFhhYBiYloS", "2whAAHsNFYVhhYBh3FoR", "amAAH0MwSDfgYG5hYBhTEiw",
  "EGAcGAd2FYTBYOGSJYwDtANk4lp1", "27DgIywACCNGRRkMJDUrP1/kETJEtYAIBjYspU", "BDAGQwB2sEp4AAFJiwOOwcMstYAIBjZRp1", "NIYAyGAO1gViwOOwMstYAIBi5xpU",
  "Nu2wJRwACDDSiUZDCQ1Kz9f5BhstYAIBiZMoz", "DbeA4JwtYAIBh3soy", "YZEAeRAGUCcwEeeeVWgABi6Rp1", "GmGRAHkQBlAnMGeeVWgABi4pp0",
  "GkwCoCoGeVWgABiWJoz", "DCwsMyBOYMI/PbugABi6Rp1", "0wsLDMgTmDPPbugABi4lp0", "9APQBQLwC8BinmitIADBj1kpV",
  "DsA7ADAnAMVqik+tIADBj4LpV", "PgPgGGqgfBlKqeetIADBjXrpV", "mnAAAJ0OAAASMHQAUjgCp562gABi2kk1", "NkwEwLgnHAAIBAgAAJ8LL562gABiZso0"]

private def bank13 : Array String := #[
  "2WBYNDwEUdABYBh2Foz", "BqoCoHwCDeRZBvYBg1Hly", "Deg6AAAIHAqMhrNwUngDYBg1DmR", "rwBq8AfGWBxngcOGSACwBiYlp1",
  "2eA54DLAjLAAILAngHgLgGSACwBh4spU", "BlgHlgGxzBKeAABSWNjuBhwyfACwBi5Rp1", "DcsA8sA2OYFWNjuBgyfACwBiZxpU", "BosBiwHMEo4ABCIG4Lg2CfACwBh5Moz",
  "DRwOwCDQ0PCwBg3soy", "BMEwIsAwOeWYyGEhqVn+/yFQLEYOALAIBh6Pp1", "GzBMCLAMDnlmMhhIalZ/v8hcCxOALAIBh3jp0", "G1gVgOD4AA8UBc8oyGEhqVn6/yGQNB8gAQyBrAIBhXFnz",
  "CGA4YDsPwc+egAQ2BdN5wACcxwOAWAIBh6Pp1", "BsMBwwH4QEACHQL4GAAJoxwOAWAIBh3MoU", "G2HYbn4ABD4GD5AAh8DrWAIBhXNnz", "BgwB4MAYGAYwadMGwOKBoAIBiXrp1",
  "GAYGAegAAJojBrBB8gAQDAQAAE2GmBwwAAIBh5un1", "DQYDBgN8DAAE8TDcICABAUBfAwABOhrAwAAIBhXuoU", "0GAwYDJTDcIPkACA4Dy1gIBg4Onz", "CMA0DAwA8DADuksAAgSAhBdiY3wAABiaMpV",
  "asCwHgZ0FKNsAADBiZxqV", "3oOgXgF4DNsAADBh1kp0", "UnCABLQW4BuAmIAEDwFRhIbNZ/8U7gCsChTWenFO4Ai4AADBh1qp0", "BGoAcagBmGMHcGwWFhUWTIAADBiZrqV",
  "G7BsG4CtazIAADBh4Lp0", "eHgAAAUl8BgACk9A8AAABTGgAAChDIAADBhaLp1", "Bvh4K9A8BLTLIAADBhXrp0", "mBMOAw4DsM2guARIGAABh2spV",
  "GxgZhoBhoB5MFIGAABhWJo0", "jAzzjRgAApNMFomgAABh4JqV", "CYE09SNGAACiNYQmgAABhXpqV", "BtGTAABTHXJgAAATsFlABUSAOgAABg2kk0"]

private def bank14 : Array String := #[
  "b0HQPAINwAAJRA6LIN5PbUn4w0Bk1Hlz", "N2DYAAAhKArBML4eAAAI/AvbUn4w0BkYqmS", "b4eAAAQnAXAQEAQXUn4w0BjVqmR", "bSCnBYQAAfqA0n4w0Bi3tnQ",
  "DVDi3BYw0BhWsnP", "BDAcMBnYBqMAahgBsoBtMAdacRQ1IABjXNpV", "CYJgxwDMBg2OA/8A9g1A9P5w1IABjXFpV", "G2OBzBLBP5w1IABi5qmU",
  "KTcZ0AAFJKDsKcJxw1IABiaKmV", "DVbKDsKcJxw1IABiYqmU", "2BgDrTArgxw1IABh4roT", "DUwFD2CMDQ1IABhWlnS",
  "2WC0E1IABhXLoR", "boKCzCQ1Lz/4qlAFYFPWcAHmDIABg3qlw", "FwFwJU1jgBCUzgvCRhIAUBiaLp1", "auAuBLYMAEETgvCRhIAUBiXKmU",
  "DbCwVBY4AQxAACGIcAoyGr3BVWAJhIAUBh1Dlz", "bBsEtgwAQIbC5wWwDABOfBgIaABiZqmV", "G5gZgQAAQYZgSDWAAABNGxgIaABiXKl0", "3YNglsGACFDYTgtgGACeJgIaABh1qmT",
  "XsGwS2DABDhWwDABObCcFsAwATIbJGHgABiVqmV", "NUNi1DLGUCGEhqXn9/+TRYtQyyjAhhIal5/f/k0YwFsAwATRAAATR0JGHgABh2lnU", "N2DYIAAIGDrYThSmHgABhWKlz", "DbAwMFwGACCgwMJDUvP/irkAaL4HAB5wPgABg4voS",
  "G8MMLgMAEHBgYSGpef/FXYA3gABg3joR", "aIN1sGACEgyKt5gAesCJ5yMVegCAUnnw", "a3ABlgAwCYDDgsGcRPPRir8AbPCCoupsABk6Po1", "BuugBnAGAsGUOERPPRisEAfCCoupsABkXqo0",
  "CbAnDOAsBYHPCCoupCwBk2Kl1", "ngigODeHBHPPIVF0oABk3ql1", "E2BsKB0CtgsGg54QVF0oABkYKmV", "DY2AO8AwiG94FreYAH3AgABChkG5L4QVF0oABj4nn0"]

private def bank15 : Array String := #[
  "BswRgXwWGgKkgABh2lnT", "BsYFnEKkgABh2JoS", "NYiG+QWt5gAf0CAAEDBEG8gABgzknx", "iOFJCefORkZTAlgOWA5BAAjLEYUlHACMuKBwsABiaQpV",
  "2YFgnA5BAAijhwKBwsABh4LpU", "BsYAARxitkYAI4xCABHFwsABhYJoz", "UagMEwTALAawMOGSAsABiYjp1", "DQwNgFgMWA4hAAiwgAAJosTA5oAsABh5wo1",
  "0YPAcDHA5BAAjQxlgAAnjlhoAsABhYwpU", "GjB4DgY4HEIAEeElywsABg5Qoz", "8FFAcUBrYGACIgnBcOEZIBYABh3Kl1", "bGB8HwUYGehIBYABhWlnU",
  "DbwLwDCEG63mAB6ICAAEDgZBvrYABg2Hnz", "UEAQAAAi4IAACcnBIeDgo4AaABh1DmV", "jAjA+D4JbADABWd0FFAAABhWlnV", "G3gXgGEQ3AAATxWwDABPFbzAA9cBAACDQMg3AAAToVAAABg5nn0",
  "NyDIGIhuSreYAHsgIAAQeBEG/KAVnnz", "G2AAAj4K2BgAj4PEAYpoS", "BsgQpEAVpoR", "2oWQkAAV4gCAWkkw",
  "wwDwwDBgPwOCsoGFFFCX+2iABk5Kl1", "aMAYEwRYBsbAwXApNiX+2iABk5wo0", "BpgMFhHAeGGhNiX+2iABkYKoz", "FYHjAYeAZAQSDGGB3B1XAdlpsS9miABk3jqV",
  "axhgaQXBDcAABNGsDW8wAPpARBu4dpsS9miABkUnn0", "Ddg1LAaCoJsS9miABj3KmT", "b4MgZwUEKGS9miABi4qly", "MMA9MA9MAyYD+BgGA6GEhqXn/xQBADUaeCdK0R4BkXqqV",
  "BoMBkwGTAf4Ag3oOGwqprIYSGpef//ySK3mAB+ICJ5yMUAwA+CdK0R4Bj0nn0", "3DAPDAO7C5OdK0R4BjXqlz", "EwfB8FhcJ0EIsEmNEWYBkVpp1", "1gWAxYDBA4Iby3mAB+4CAAAmiINxCwSY0R4BjVnn0"]

private def bank16 : Array String := #[
  "3sDsDXOgSAAFAsAJ6Dx4BiWkkz", "bBsEwVJ4AAS4ZoABDQYwM7CEPDELeABjaFp1", "N8PCwpoABDwZgT4vDELeABi3Fp0", "FJ4AASMGE8AAJGDTQACAQLgKBC8PQeABi3Fp1",
  "ceHhYWzQACAwNHEY8PQeABi1lp1", "NTYNSwGgAAATYag8PQeABiXKmU", "N2DYAAAJSCINwAAgcDS8cDA3PQeABhzEiz", "NGCwcHgsXLgPQeABh4uoS",
  "BphxRIJoeABg3FoR", "baCNC+ABg2snQ", "DGGBmVgGVgG4MUKSHACEuSBiwABiaQpV", "BuYwJlwHRlISBiwABh4LpU",
  "egLA2AJ5yMUIwA48DwBAAChGAEVNAesABi2kk1", "0YEODODoysFNAesABiZwpV", "GDAHgwBjgWSlkMJDUvP//kGG7WwYAIMKgswkNS8/+KE4AUU9ZwAeVAKmgBGoABi3ql1", "BhmGeAAAAUIYQbrYAYAKzq3mAB5cAqqaAUoABiUnn1",
  "YZhngAAAFGGPAEG63mAB5kA7IN9VNAfYABiWHn1", "BjY0gAAAKUMkBDfVvMADzYBVEG5KpoCwABh1nn1", "bcrCwLBEQAIGDTBoCwABhZuo0", "DbHBwiIAEFBrCwABg3uoz",
  "1woIABAMBaBoICABBwawABg3FoS", "6kNAAJTMDpQ0AAlMI4AASkAACUhA3k6GgAEpvQDvQDKDGBuZjghlgABjTEi1", "DAHuwbBWFhSDjghlgABi5PqV", "z3YNghJQAIaC6UNAAJY0KSHACGguSBlgABiaQpV",
  "NT8PCElAAh4LpQ0AAkQxwSBlgABh4PpU", "EZOg6AAUnYNghJQAIBAulDQACTDQnIcAIBAmDoFgABiZwpV", "nTAAAVnfDwhJQAIDAulDQACVDHApoFgABh4PpV", "G67BsERAAgUDCOAAEuGg6cVwAgUDoFgABhZuo0",
  "DfDwiIAEDgYRwAAkIMcFgABg3uoz", "G3BBAAIJAwWxYAIJAwEACCQJi1gABg3NoS", "YYBhgbwYYBzB+YB1CwBqFnheQngABj4Pp1", "GzAoQMAYYHfheQngABjYspU"]

private def bank17 : Array String := #[
  "aGB+MAa3mAB7kAzYByDdjF7HgABiYHnz", "MFADwUANbAMAE5iwFC0U9ZwAe7AKgmCYKKADBkXql1", "GAwYDWwAwAVnVvMAD3oBi6DRJef041XAGQbygKCYJhYADBj4Hn1", "BOAABPGa2QYAJ4zAgATx4xzLF0CGEhqXn//yFQJMBGUxwAhUCooJhIoABjZRp1",
  "3O7jADuMAOYEACZDYwWFqCYJhIoABj6Sp1", "IoDigNPZgzz1ABRVACoJgmHgABjWkk1", "BoAACdCtgGACdCYMdGBGchwAhsCJgmHgABi5xpU", "G8rGdMHAmHgABh4rpT",
  "DVgWCIgAQ+BhHAACSQNMHgABg4Ooy", "DKAyg8YsKYLBQOAADBh4sp1", "GyhUCSgOAADBhYMpU", "HAwAACkrYAwAUkwmCjAhSQ4AQFAdAAADBhaQpV",
  "0oNViwpgsDBg4LpU", "OB4MAeGAYMBjB0GAcKSHACBIDYALAkBh6QpV", "0oPDAPGAwwMw6GA7AkBhYDpU", "jA2CwsLBbBgAgaAtBGB4ACAkBh1Fl1",
  "rAdWAcI4AASEEAACQgvAQ32W8wAPsgEAAAojIN+BAAAkBhaHn1", "DVwOuA4RwAAkYIAAEjBkCG8t5gAfbAOog3IkBg2Hn0", "GwWFhYUKYAAS6BogAEEwFdAGACk2uAAABhWFqV", "eHHHFCmAAEvgaIABACAdXQBgAojOAAABg1lqV",
  "BvHhCOAAEgQEAACQICINwAAgDAK2AMAFMdRFGBuATEi0", "bCOAAErBWBYIiABBkBhHAACQYDTAAYOoz", "boqwLBAQAINgIoLTAAYuoS", "QpIcAIOgMJyHACDoDB8jgA/OAZQAASmCpDgBB0BlACjyAHw4ngABiYDpV",
  "CgYoHKAACSIQBAwIUwboAngABh4PpV", "DQAAJYwjgABLIFYFgiIAEIQGEcAAJFgNMAngABhZuo0", "CRDKcI+AAFJhHAACWwKwLBEQAIRgMI4AASNAaYLAEAABhZuo1", "aAABJhVAAAl0CsCwQEACEoCAABI8BpgEAABg5OoU",
  "BoAAEqGEcAAJfAuDhEQAITgMI4AASRAawEAABg3uoz", "N5QQVwcICABCkBTBawEAABg3uoS", "04AAAhWArYMAEKwGwgAAgXAMAYNnR", "aoWgvEZAsAWrnQ"]

private def bank18 : Array String := #[
  "GkNyF62GAB/kA+QKINxBe4HBhRAjv", "DjAPjAOjDA/BwMOwxRQ/DmIAIBkXKmV", "DTDzYwwDDyYDBQ/DmIAIBj5wo0", "1jTzGBLBg/DmIAIBjYLoz",
  "GsefhxI90IAeQzmIAIBiWsnS", "GzBlsDmIAIBiXroR", "XZhmGAACMsgpYxJPHoyMvBxPBAD6GUcAxDwIBjXNn1", "XbGxuewACKLHPgpYxJP3oyKPhxa90IAfwyjgGIAIBi3tnV",
  "G7BsDIKWMSTx6Mjixz4KWMST96MjisFMDDgGIAIBiZqmU", "Bvh4MgpYxJPHoyJCxz4KWMST96MiQuFYGIAIBh1DmT", "GgAAiwuewACLDMGWwGIAIBh4roS", "G0tgl4GIAIBh3LoR",
  "G7BsDDgIBg1Jlw", "FQVA4FAUGWFYKAaCABh6Pp1", "bUFQOBQFBlhKAaCABh3jp0", "oBgoB5gZgVYC2DABDFRwAtSwBi1qmV",
  "DoOgzAzAiwNAACBDMBQKOAFiABiXKl1", "DFqjKAxJOcejKyxapRgMSTnHoysxgAAAFMVsAMAFZ2sB7oQA8YFQwACABh2lnV", "BtwXA2ASnAcFhPBADygYwACABhZtn0", "DdDQeBQUOJ4IAecDCABg3Nnz",
  "L0BqAagKFQIygMSTj0ZAQdH6GAABiYPpV", "GueDAAKz2AzAMwDCYE4SHACBgmS0GAABiZwpV", "ar8DYDYGLBGUBiScejIKDo0GAABh4OpV", "1YD4A+AgYSGxSf/FLkAPh4LiMAEHB0GAABhYJo0",
  "DgIKJg8HTGAATYUaANGgDuBw5FqeAABiXFp1", "2QEMUAUCwc8YABOheCAHzA1qeAABh4tn0", "FJITA7A7AYjJgAApjsE4SHACGgmSEeAABiZwpV", "BoAABRFYPg+DIyYAAKEPhGUBiScejIeDoEeAABh4OpV",
  "DbVUD0D0Chl6CUYDEk49GQCBEeAABhYPo0", "BGTAABSQAACkvBi2KlGAxJO49GUli1SjAYkncejKTxOeMAAmoLwQA/YFQQgAABh2jn1", "2MnPbAAKIueGAAURbAIWxTnyjAYknfejKIsWpz5RgMSTvvRlEbAhZRhMwkNck//8f0CAAAm4JCzMhrsbg/oEQgAABhZtnU", "c8MAApMZMAAFMQAACmLwLYqUYDEk7j0ZTFi1SjAYkncejKY8TnjAAJyC8EAP+BnAgAABhXNn1"]

private def bank19 : Array String := #[
  "BqsZOe2AAUIXPDAAKELwLYpz5RgMSTvvRlCFi1OfKMBiSd96MoQ8QAACdgvdCAHggN4AA1HBiXtnU", "DZgmBzxgAE9B0W4LgSBuMDc1HBhzEiz", "Ddg2BhwcFwGACDQMBJPRimeAE1HBh4poS", "N8PDKFwGACDwMBJPRimiAE1HBh1poR",
  "bmCDdbBgAhEDEKEDc1HBhzkkw", "u3AYNwywrBQDTQYBiaPp1", "Nu3BwywrBQDTQYBiXsp0", "Hgmn2AKBwIl4prOenHngJYCKG8ACABiXlp1",
  "PAPADgLgDgDgpggB6IDKH4ACABiXtp1", "Ltw0YNwywVrBQwACABh6Pp1", "bcFwNgEpwNgWE8EAPVAYwACABhZtn0", "3Q0HgUHg4nggB64DCABg3Nnz",
  "ETTbAKDbAsJzxgAE5eCAHsgM4EB4ABh3Nn1", "DUTTbAUNsCwgAAE0XuhAD2wGEB4ABhXtnU", "BYXR5gYBqFYNBoMaAABh4qqV", "2tUAYPoLB0CwMaAABhYOo0",
  "Iyc9sAApLnhgAFJeAAAApi8HE54wACbC8EAPhAZQQgAABh2sn1", "BsZMAAFEVWwCVoCFHMwkNcs+v8fGA2EAAAnQkLMyGuxuD4wEQgAABhZtnU", "DnhgAFJjJz2wACmLnhgAFMXgAAAKMLwcTnjAAJ8LwQA+UBnAgAABhWsn1", "1WMmAAChCSvBSvBxAAAJiC90IAfOAwgAABg2snU",
  "DVgWBzxgAEzBMXMCGBuATEiz", "bsGwMbgUAYpoS", "Bvh4Z0EAUkoR", "G5gAAfeAoAVkkw",
  "NA0D4BgbAZsB5VAIAhMjBkNASIBj2rqV", "CwegegFgCgXBsjBkHANDBj4KmV", "G+gegXgMbGIN7wAAAhjINzBkHANDBjVHl0", "DewOwJgcAwGOBkHANDBi5Qoz",
  "Dfg+CwoGDHANDBh4Doy", "wEwNg2A4M4NYDBiSmiwEtDBj2sqV", "GswGwAAASRi4A4uANRhIaxZ/8VBwA+ChMWenFQcAKmiwEtDBjVqmU", "DYHgAABLGKgDioA7gAAAKToMOU0KANDBjVDmV"]

private def bank20 : Array String := #[
  "asBhYLBrBiDdUAAIGDIN1BE23AABjVHl0", "N7A7AmBYIwBE23AABi4wpT", "XA2A2AcHgWBCVMQAJULimm23AABj5DqV", "TR7A7AmBYIwJAgAS4dcUE23AABjaQpV",
  "NAAATx+D4LBwmCQIAEhBUE23AABi4JpU", "GkpcAXAZKMIAEjBE23AABiYDoz", "NgNgHB4TBCM8QAJKDCceAAE5UEEAABh6Rp1", "NbAbAODwkCABJwYywAATRUEEAABh4LpU",
  "DVwFwOIRwAAlINKMIAEpBEEAABhYJoz", "BSBpB/B8DGfFQ8EAPJgGcUE0weABjWrn1", "OwNgWBYAAAJaC54MAArOqMJDWLP/io+AHwUJiz04qPgBcUE1wCwBjVqmV", "eMAfGAcMBwwGAABLwXPBgAFUbDdDQcUE1QaABjVDmV",
  "D0DoLwLwDBzwYABWdEG6oAAQWBkG7igmmAABi1Hl1", "b8HwWDgMEgQAJDAxlgAAmwxlgAAmIKgmmAABiYwpU", "Dfg+CwcBglGEACRQNKYommAABh5Qoz", "G7BsDBwtMGmAABhYpoS",
  "b4eGVgAWJoR", "CwLAvAZAEAPRgEsCAEAQqBUkcDjQDBjUkoV", "HwfA8FweGVhCIwAArKkjhLTQDBj4Jo1", "+D4HguDwzawVUkEDTQDBjYpoV",
  "NWBYBwBwGJgpgkEDTQDBi5vpU", "1wcCgKDLCEDTQDBiXjpT", "EwdBAwBwMAZYAoF3BkFhjyA3QDBj3KmV", "DUwOzAOzAObiFG8wkNks/r/I8NEN4pLOKnHrwDICAIAgJjyA3QDBjXrpU",
  "Fg1g7YDtgOVMAACk8NBVAIAgGA6MEA3QDBjVqqV", "2U8AACiKpgYWgCDc8AAAICgMg3MEA3QDBi1Hl0", "FgDgMIAgEFg0NDwMkkAUcDBjXspV", "IglNgAAVnXQHQFgAAAKIqMJDWLP/iqCAHwUJiz04qggBMM8AUcDBjVqmV",
  "ZgFgFgagTA8FMGlMdwDQDBj5Pp1", "Lga2A2BNxCjeYSGyWf1/kbBohvFJZxU492AZAQBA0BMMdwDQDBjXrpV", "eBKbAAArOmBg0A2ics6pxpPACIN9QAAgeAyDcwzwDQDBi1Hl1", "3oOgAAATUGlG0TlnVONKIAZge6EAPfgEzwDQDBiWlnU"]

private def bank21 : Array String := #[
  "GtgNgOKcBwWE8EAPggGNYBSwBiZNnz", "GvA8CgocTwQA+GAZSwBhXNny", "4YcAeHAHmAmA6RgAEpjApgpKBAESgbFAPeABiaFpV", "G0YoB4oB7AsDpGAASRmCsFAPeABhykpU",
  "0oGwGwJzzAAJYvBAD5IBveABhXNnz", "BBQBkKORhIa9Z9f4+WATsAzsA5zzAAJELwQA+WAfJAJeABiWrn1", "EGAbwPAAAAmjvE55gAEmF4IAfNAN4YAeABh5Nn1", "NMJgmCYgACePh4XAwYAeABhXMp0",
  "3w+D4CW4AAAJcL3QgB9EA+ABg2snT", "FgH4fB8DpjAAJzcFwbAovgAABh3sp1", "aoNgNgUbnjAAJoznmAASMF4IAfVAMvgAABhZtn0", "IBAEAAABSXPDAAKS6YwACeOhoeHgAABg6Mp1",
  "aIBAECrpjAAJkOhoeHgAABg3Mp0", "DdB0B0BzxgAE2FlUYSGsWf/FWUAPgoTFnpxVlACAVqmT", "TkQo3mEhrln9f5HoFoIyIUbzCQ1yz+v8j0DIhRvMJDXLO6/yPQOoCZEKN5hIa5Z/X+R6Bc8wACVgvBAD7oBkQrjIa/jcIXgIgiwBh3Nnz", "OFwXBMQABOdgmYSGuWf/FWkANgQo5mEhrln1/j74BpEKOZhIa5Z+v8hiAqAAiwBh6Op1",
  "GuFwXBMQABNHYJmEhrln/xVrADYEKOZhIa5Z9f4/CAZEKOZhIa5Z+v8hmAqAAiwBh3Ep0", "NIUcjCQ1yz6/x+MAtgNgaqMJDXLP/iraAGAAAkEC90IAfjAIiwBhWrnT", "CsBKwGQBAD8oBLAgBAENwHRzAaCwBi0koV", "LBMAwawXBknAHWG6OIACwBiYpoV",
  "NsGwGwHTGAATxmBAAnww3ims4qcfpAMwIAh2AuIACwBh3rp0", "OHgeAAAApLnhgAFJdMYABMhmBAAmINTAgCHoCIACwBhaLp1", "3h4HgVdMYABNhmBAAmYNTAgCH4CIACwBhXLp0", "BsYGDnjAAJ0NKIN1FAACAEAyDewBg1Hlz",
  "GueYABJ4F4WYJBuAACKICMDewBgzEiy", "DcwAAP5gGYAAAgFAKYKACr6AGwBg4Ekx", "BqIAAH9QDYBwKACr+AGwBgykkw", "sAsCPAPAxiSzRnfHoA5DBmZEqV",
  "G0mZIEAP8gGzRnfHoA5DBl2EpU", "wYwcYGYWE4PdCAH+wDSKLt74/0A5DBm3tnV", "wzDmD34GOKh7oQA/6AaRRdvfHoA5DBmaNnV", "NjAjAtwPDVRdvfHoA5DBl3spU"]

private def bank22 : Array String := #[
  "JgmCAAAKS54YABSegEAAAChCJMpNwCwBj6MpV", "bMEwSvQCDKJMpNwCwBj3MpU", "NsLDsMhuwYLgMAEBBpBvACAIPQDMpNwCwBjYnoT", "NhQPQPQCwJNwCwBiVqmS",
  "bxkN8YXAYAIKDCDeAEAQggGwBg3HoR", "FNAEMAGEMAGAACMsUCHokAABiWqmV", "2MJDgBCQdg9gyG6QWC4DABCQaQbwAgCEUAnokAABh5noU", "pAAAUmMJDgBCwePD8MhuxS6Rlw4AUnhcBgAhYMIN4AQBCOAXAkAABhZnoV",
  "arGEhwAhoJcAXAZokAABhYjpU", "C8AsGsGQ3KAwXAYAIeDSDeAEAQlgFQ3AAABh5noV", "bGAzAMwBYGwAAAFEZHAAABhaRpV", "2YGwGwDg8NXAAABg5xpU",
  "DWQGHDcMhuwuAwAQKBhBvACAIUQCAWHoT", "BgwA2DADtQ2GEhroH/xWlACYZC0UwwkNdA/38eNgDRTGidA/pxqtAC90IAeNgCkhYGQ13G4QpgGygUcgABi4NnV", "DeGAPhgDUNhhIa6B/8VpwAgAAioOaoMHACCQKgUcgABiYKmU", "C4YA+GAMAAApNYAAAi4KdmKBWgABiXqmV",
  "18B8BghuqYLgMAEGgaQbwAgCFkAqBWgABh3HoU", "WwbAoahlgAAAjYKKgwcAIPAmKCUgABiYKmV", "D4D4DDnhgAFEQAACiJDfTBcBgAhEDSDeAEAQugExQGAABh6HoV", "2IIgxzwwACmOpDdhcBgAhMDCDeAEAQvgFQGAABhWHoU",
  "DQwOwOwJgiEACIQIimAABg5Loz", "DRg+D4LCIQAIjAmAABg1poy", "G2wbAwUKAVJlx", "KRmHACMyjMOAEZjCY4AQ2BnAnAyMwYARlcZhwAjKozDgBGbPpoAofCBkYjp1",
  "MHwfBYUODGmSIKgAIBjaRp1", "NyDhjj4yG+QLgMAEPgYQbwAgCGsAmSIKgAIBjVnoU", "G3BbBsDC4hgAiQyIKgAIBi2Joz", "0oAQAQCwJBbAwARYVRYHACLCKgAIBh4qmS",
  "CU2AABVhnGQcAI0MYSHACAoCXAFwGRkDACNDIEACUi0AcIBiYjpU", "CYGwGwDg8JggASRlPAAApLhjSgAIBi4rp1", "BsuAuBxKAACWMlshgAljIEACWJjSgAIBiYppU", "YPg+CwcHCYIAEiGU8AACkyngAAUxcECgAIBiZRp1"]

private def bank23 : Array String := #[
  "BowfB8Fg4OEgQAJMKpKYNgAMDBi5xpU", "G2wbAwAABKhWwGACVCuIYAIuCNgAMDBiZJoz", "NvDwzlXEMAEZBMDBhVpoy", "NTMAAD0cAVsDABGwbFMDBhSkkx",
  "doB3hMGJzAYYgYgrgABi5po1", "BskB6gFB7BGAxGA4YgrgABi1JmU", "C/AN4LDoYSGugf/FdcALDFACACk1UAjhiGgABi4DqV", "BsjCQ10D/4rsgBMCG5gquAwAQbAbCQbwAgCAOALhiGgABiXHoU",
  "DZGEhroH/xXbADxhAECWAhWBiGgABh4upT", "bsGh7BRYSPdCAHqYA2gABg4NnS", "HgUIwLYNgYMGAjgABiWJo1", "DUCMDdg2BiMAwoDgABh1JmV",
  "DXgsOw3SMAAlixlIoDgABhYEpU", "bOgKGoawKCKgscAITgLgABg4Klz", "TAEwCVsihoAnKYCYDFvDZAABiVJmV", "NoAABNFUBUDYPDZAABh4ql0",
  "FgFgSwLBlACACkuaBQAYBiYrqV", "NpMyIIAexgCroJAABhUko0", "wzDeAAACRgsEMSPdCAHsoAxmWAAEkBi3tnV", "GBrngwACspgGE2RlTDgBOhFzQ0AEkBjZRqV",
  "lNgAAVnRgVWBhhzQ0AEkBi4uqV", "mBOBOAMAAAEpBYsDDhzQsBgkBi2rnV", "mCMCMAAABMwXPBgAFZ1oFXNDwAkBiVFl1", "NAwzDeBzzAAJaC8ChxPBAD28AZxQACABh3Nn1",
  "WFBA3c8GAAVnVQAARWBGBu5oSAABhzEi1", "GxgRgWwbAxoSAABhWJo0", "EwTBXBcGAAAFJIAAAKGDoAAkBhaJo1", "CwoIG7ngwACpCS6AACMQIwN3HAAABhTEi1",
  "2YJgvDwzVxXAAABg1po0", "0wc8wACSQIAAEkgSG5gEKuAwAQDgGwkG8AIAgZgCAZHoT", "BrDnmAASWBWFIbsLgMAEBIB4EG8AIAgagCAVnoS", "BqZgAAe/gDkKAWEkx"]

private def bank24 : Array String := #[
  "dB0Hh4Z8RQPBAD4EAbxn6DUaABj2sn1", "DcwMwOgWYSGugf/FAaADdcD3QgB8GAJn6DUaABjWrnU", "Y6gPqA7DwyjHDLMQkCQBj4sp1", "DcwLuoK4DLPQZgABjYrpU",
  "Ng2CVMAACk1uoGAAUxtBbKBoAiwyM/QZgABjXLqV", "2U8AACiKrnhgAFCElWBQWwMAEaFFQWOAEC4BM/QZgABi4Kl0", "E4UHACBkAyhQcAIGQCeAeBi6AMAFJlJniBgABjYDqV", "C7yAwzDXQBgAojYRIl4qQOenHx4A6IhniBgABjYPqV",
  "GueDAAKzcBgYLoAwAUxHEiZCpA8enImCqZhniBgABjZQqV", "lNgAAVnVdBhhdAGAChDWphniBgABi4OqV", "0w6DoBButgDABRhZVwGACCEAwAgCCaAJniBgABiUnoU", "Ntg2Bj4PgiEACMg3iBgABh5Joz",
  "Dbw8MCAIIhAAjYJgABg0koy", "3MAAD5sAdFWwMAEdBVBQAUEoAJgABg4Ekx", "dCFmpjzCQ10D//8iuAzAORCzUx5hIa6B//+RXARxIWamPMJDXQP//yK4CEDchZqY8wkNdA//8fOgDNTGidA/pxsvADDWQs1MeYSGugf//kVwEAAEVwEYG8gijl4ABjTEi0", "bdsMJDXQP/igpABUAAARCBRUGDgBBWATl4ABh4KmT",
  "BTMJDXQP/igrABmIAAnN5MFwTBbqAcgABi5Op1", "bmAEDfipiAMAAEXQEYG7qAcgABiTEi0", "BSYyYAAKTMwkNdA/+KC8AGYgACeNpYaFYKAcgABh6Op1", "BqszCQ10D/4oMQAZiAAJkNpYaFYKAcgABh4up0",
  "3YNgZWGEhroH/xQZgAqEj3QgB9SAMcgABhYNnT", "CkJjgBBuAZQmOAEG4BjCY4AQbgE8A8B0xgAE5mAgCIgyMEgABh4Dp0", "bBSYByYB7AQ4S2BgAi8DWDYEgABiVFl1", "10B0B0xgAE8aLsEmAgCKgqjYEgABh4Pp0",
  "DwPAAAAUlzwwACkumMAAmQ4xUwEARcEAAApjoEgABhaQp1", "14HgVdMYABNhxipgIAjIJLoEgABhYOp0", "NMDBzxgAE6GlEG64DABCCAQAARsGQbwAgCDaAMgABg2HoT", "UhMcAIQwDKExwAhDAMYTHACEMAnBMwkNdA/+KEEAGYEACczAQBHQZeGgABh4Dp0",
  "bBsCgoWFR82idA/pxtLAC90IAfcgDWC4GgABiYNnV", "DYDYGzMJDXQP/ihFABMDCYEACeNTAQBEIEAAAojZIGgABh6Qp1", "DXgeCZhIa6B/8UI4ALDEwIAEyGpgIAiMDrIGgABhYPp0", "NMDAhuyrYBgAmwrgMAEJYBAABEoGQbwAgCDuAOgABg3HoT"]

private def bank25 : Array String := #[
  "FITHACE0AyhMcAITQDGExwAhNAJ4B4DpjAAJzMCABOhmAgCJwMnCGCs4cCBk4Dp1", "BsGwAAAJo9B0FhaD3QgB+GAMpmeCGCs4cCBl6NnV", "2A2BpgYUAgATEGmKkD04oTwAaAIAisDOmAAAqiqg+CGCs4cCBl5wqV", "BrwPA6gwACZCwxQCABMwaoAgCLQM6YAACuKg+CGCs4cCBlYOqV",
  "GwGwNc8GAAVl0xgAE2EwMJgQAJqDUFOB6cUKYAMwEAReBJVUECGCs4cCBlaQp1", "14HgVdMYABOhYYmBAAm4NTAQBGIFlUECGCs4cCBk4Op1", "BpgYOeMAAnwgAAJ8JDcAABOQVsAwATkFcBgAhZAIAAIzAyDeAEAQhQBECGCs4cCBkZnoU", "NYYc8YABMQRFIb2KuAwAQtgEAAEagRBvACAIQ4AiGCs4cCBj1noT",
  "0AAEbgcwAAP0QBAABFMBWwMAEUwEAAERYBABQtgAmCs4cCBjYkky", "DchUQAAP0wBVBRoFABQugAis4cCBi1kkx", "BpDchuQvWwYAIYQDhAsaAogvs4cCBiRAjw", "DXgeC1wFIXtEANtIATBu4cCBh3Imv",
  "GyEhEL2iAG2sAJg3cCBhUomu", "GsMMN7aAUhOwvcCBhTBkN", "NYbqgBQzgAiBg1jlM", "NYbqgBQ0gAiBgyjlL",
  "Bo1gCsL7BuASChq", "GDOAbOAdhSG0GxjBgJobw20ovtKhnZun1", "GrQGWgGWgGMFAg3uLAwb6Jobw20ovtKhnVIm0", "esAfrAGYZjAINwAACk1Zg3nRNDeGQovtKhnaIm1",
  "31gD9YAzDMYBBurRg3nRNDeGQovtKhnUEm0", "CDgDg4A4wGIwKQAAFJszRNDeGQovtKhn1EqV", "BWAysAysA2gYqkAABRHbzRNDeGQovtKhnVqqV", "G6jQA0AMAYDLMGDfRNDeGQovtKhm1olU",
  "BpQZQZYA4CQNywBNDeGQovtKhmTEiz", "nAacBvwGx5ZxDf4MQsb6E0MouGQsv9pV5o6Np1", "09gDPYAzAYBBupoJACaLHcMGDfQmhlFwyFl/tKhoZom0", "Bp+AZ+AbBgIN1NBIATxiMMG4mhlFwyFl/tKhn1Imz",
  "NBtBpBMTGUMaCCaGWQyFl/tKhoZvqV", "GsgMgWDwbwbAQMCCaGWQyFl/tKhn3lp0", "GlgFgbApoJACeOvwcCaGWQyFl/tKhnXLnz", "GQHoaFgoYAACcsgbAQMCDkJobwyFl/tKhoXNn1"]

private def bank26 : Array String := #[
  "0sAsDYJiAAJo7gXA4HJVzKVFgIBlWrp0", "OA4PCYgACeIAABSVNAkAKT0GhRJVzKVFgIBk6Lp1", "NOA4PCYgACZCr0GhRJVzKVFgIBk1qp0", "N8PD0BlU0EgBNwRBu4tHQGDdVzKVFgIBkXGlz",
  "bmBcZgcTKVFgIBjYpoS", "N2CI2AiVFgIBiUkoR", "BphhhlgIBhSDkw", "4CgAoA0DMDGDMDkFgUEGAABh6Sp1",
  "DeAoAKANAzAxgkFgUEGAABh5Kp0", "DVoBaAJgFBQEGAABhYlpT", "EguAuAWAxMTgAATlQGAABhaRp1", "GyC4C4BYDExOAABNFQGAABhYkp0",
  "BuqsArARgYGAABg1poz", "BOD4D4BYEcBCMGPEgBABiYrqV", "NIVgFYCcDAAAE0fEgBABh2ro0", "HAnAacBhgAAAFJEG5hGDBg3s8WAABh5olV",
  "NkIQIQAwBBuYKmDBg38WAABhYom0", "BtDQbQYwCDdiYwwb2AABg2olT", "Ch8B8AsBQzg4UMhgxQAABhaRp1", "DaHwHwCwFDODghgxQAABhYqp0",
  "arAKwE4Gso4ABDQVNBIATxEVQAABg5Loz", "BoBoAAACcxgRgWFgposAABhykpV", "DYDYFgVAboGodwawWCKOHoAABiXKoV", "FgFgAAAJ4vgGAAKzpMAqpZoAABh2lpV",
  "sAsAAABMhJgNU0BIAVnVRwQAABh3lpV", "OA4AAAE2F8AwABWdLAVJVJAAABhVFpV", "BoAACdCrAKwE4AAACZgzjgAEEgVNBIATMEAABPQZAAABg5ro0", "byrgLgVAoqeKAVqoz",
  "DSwCwDBIG5gATEiy", "3UDUAAAIPAiAgAUmlx", "WDjGgDxoAywFgEMxByAgAIBi4lpV", "G3ArAKwE4A4DFgbhAgAIBi2rp0"]

private def bank27 : Array String := #[
  "FwKwCsBOAAAAUmk8AAhUCpoEgBSWLCS/FOAABi6Lp1", "DdBcBcCoFSgzi/FOAABiVqp0", "3UDUAAAIZAiAg3EAAARYVOAABhYmlz", "TwwzDsNCgIhBzdKOAABi5FqV",
  "0iw7DlAqIAABNHdKOAABiYtpU", "BrAhiGYECDeowwbqOAABhVolT", "YAGASDhFBFBEDhXgkBj3Dn1", "vAvAXA8OHPwACAYDwoIgsCAkBjXMn1",
  "DYDYFhsBwe2BwewWCqgiDQAkBi4On1", "bBsAAACZC0G0GMAg3ngsDBuoIgUBoYBjVIm1", "sLAwdAdAGDRBuwYN1BEBgAYBi1olV", "Dw1A1AAACBYCpoCQArIg30AAEdB1UEQOAABiYml1",
  "NzAzAjAAAAT4ZhTQSAE+HAAAE1BEQOAABh5xpU", "G7BsEwCLYjiuAABg4qpT", "BYGWBtBrBrB0Q3RixuoABpMh5i3NqV", "GtBtBjBoehhgEN4hfQw3xfpMh5iVIm0",
  "sGsHUFh2HEFEN2LG+gABMh5iVqqV", "BtQVAMEIEIAYCpDeRew3xfMh5h1olU", "sLD4PAggjPBPAkBhaOoV", "2wsPg8CCCM8PAkBhXDoU",
  "jTAABPhVgFYB9BgACkmBgagAAkBh1pqV", "JgmD4HwHwH0GAAKIhgamAcgAAkBh2rqV", "sLAIIgiB9BgACmOjAqsEgAAkBhVqqV", "GhAEAAACagvgMAAUISUAAIRgKmgSAFKGlkBgzFl0",
  "BgYfBxYYmeFCgQBBh6OoV", "BpgYfBxYYmeCgQBBh3DoU", "wYwdwGGYb6DAAFJIQiI8ABoKBh2rqV", "B8CsArAXwRngAAnoJhIoADABh4pp1",
  "YB7BsEwfBMEaoJADABh5Rp1", "BKbAAArOlgFgJA3AAAKUOvgADABhTEi1", "N8PAAABMYF8BgACjCygABDEBEG4AAIhgPKYNzABg2ml0", "WBgYfBwmJnhIAOABBh3DoV"]

private def bank28 : Array String := #[
  "N8PAAABM4EAAIagKqmgSAFEQAARHATFMG5ghRjpEmkBk3ml0", "gIAAAJpAvgMAAUkAAApIAAQ3AQAACmIg3U0CQApiAACJICAAAUUEwbmCFWJEmkBkaGl1", "aICAAACawL4DAAFEVQAAhyAkog3AABEsBcUwbmCFWJEmkBkVGl0", "bmBmBcNC8CFWJEmkBj5Joz",
  "3YNgiCFWJEmkBjVpoy", "aYGGIguWJEmkBiyDkx", "DWAIFYpEmkBiXsnQ", "3MpEmkBiWLnP",
  "GiDcQbiDcIG8mkBhzkmO", "BnwB2EOAecxoVx5QyxygMYBkXtqV", "DbCDgDA4A5gODeAwlDLHSAYBjXNn0", "4goAwKAOwoEAAUmaBisoZYIAYBjWrqV",
  "BsFAGBQB2Cog39AqBDBuoZYIAYBi3Im0", "aBgGMGDAdhzHSgbGZYIAYBiYwpT", "GjB2GYahlJYIAYBh4Koy", "G2HUBQTEIAYBhVqoR",
  "DdQNQBButpSGQpN7g4QTBuYBg1olQ", "IGAODgDYGDWDaDsqjEU00oBABjYqp1", "NAwDQwD+Cw2g3CwpDU00oBABi5On0", "DbAwWDSRi00oBABiWKoz",
  "Dc2Aw2AYMz0oBABh1joS", "1QAACDCtpSGQpN7g6wbgcDBuoBABhWolR", "GDAHgwBgYBjB2GUFmQgYZIYKgABjYNqV", "aBgGBgGMHYZQCgUZIYKgABi1qoU",
  "GjB8HnMGFIYKgABiZNoz", "GmAQdjEYKgABh2roy", "BvwYg3KDZag8DBuKgABhXImx", "CwGDMHDKDjAACM2gxSOa84ABi6Ko1",
  "DbAYMwcOMAAIo2gxSOa84ABi2Ko0", "BqWAebAYbAMAAAI45ua84ABiVjoT", "BqOAYg3aCoHAwb684ABh3Imy", "C4HnmYWhXDmgmpKBwBj3qp1"]

private def bank29 : Array String := #[
  "BuglgGlgHsBhsAwAAAjQ+Gegk6GAkBj1joU", "BocBhwGMHwPAYQk6GAkBi3Nnz", "BQGFAZhMQABOegmgYnkEkQAkBjaNp1", "aFAYUBmExAAE0egmgYnkEkQAkBjXtp0",
  "30DUQbtAAACPg1Ahg3EkQAkBiXImz", "DQAARcHlAABEIEQbgABBYFbSkMhSb3B2wNwOBg3kQAkBh4olS", "2RRhRBuAAEGgVtKQyFJvcHdA6FBg3kBg3olR", "bMEYEwJA3eFkBgzFlw",
  "PgPgXBYBgbYG6BzBkWEoJlhQAYBjXDn1", "BsmAZYBMAWBOGwJlhQAYBi5xpU", "BssBnAWAcFlhQAYBh4rpT", "UNQxUA+MA7QLDLGgMAYBiVjoV",
  "BrGxhQHJCAIN1tKQyFJvcHEgLGgMAYBh1olU", "X8HwOBh1gbIGYZFhOHgIAYBiXDn1", "BhmGJgGYVgOGYbxgAABRFwEAAYBh6LoV", "NY2MWA2Lgo2CE1EAAYBhVqoU",
  "DWOYIwJgmOlEAAYBhZFoz", "G52EwWFmYBgykoy", "JYDlgM4CwDgqPPJAABhaRp1", "2WA5YDOAsA4LPJAABhYrp0",
  "No6NWAlYB4PJAABhSkoz", "DAwtQvGLHAhggAANi5rqV", "aiwBosAeoFwHAHAdCGKAABh4qp0", "I4B0gAAKSjgHUBQBQHOE4GKAABh3qqV",
  "aqFAYUB6gagCDcAACXCtpSGQpN7g6EBuAwbmKAABhYolU", "egegbA0GwWHQYYN1B4FmgBiXDn1", "agGoBPAMAAAoingGAABIwRwHAwbqDQG4ABiXolV", "HgHgCwBwCwHhsoNBYABh3Mn1",
  "DAMEh8Eh0DwXBqoLBoABh3Nn1", "D4PgocKNV8LCJVBIAABhXKn1", "BrGxzBGBMFSgAAJqDIAABg5lo0", "BuedhMFhOLIAABg1Foz"]

private def bank30 : Array String := #[
  "DdwDg3AEG/ilItJRg7EBAACEwJg31VDgkBi4Gly", "BuYFmAAAEKgfBVDgkBiTEix", "DQgoCAQblItJRg7UBuFMG7gkBhVGlw", "BrhTgkBhWsnP",
  "jA4wPsDPA7w6csEkBoYBjYjp1", "G9gfYGeBygAD0bLCsEkBoYBi4tpU", "GBhgaYHKeAABSbg5w6cNzQkBoYBi5Rp1", "DQwMMDTA1bg5w6cPQkBoYBiZxpU",
  "GpgaYHcHGAAPYbDCkBoYBh5Noz", "GrBrBxgAD6GRikBoYBh3Noy", "DdD0MAAP4RButRSGQ1N7g4KAaDBvoYBhVImx", "CMDjAzC4MrDDAggAYBi5Op1",
  "aWBlgZcBFTcgA8wawjAggAYBiZKo0", "GAwYDjA7AsBimFBMAgAYBi5Rp1", "8DwWHIHyBgAB7giDcAAESFaikMhqb3Bw0A5AYN1DAIgAYBi0Fm1", "BOmAAAqirMHMHOBFTcgA+QdjCUUAgAYBiZKo1",
  "DQwMMDmD4OAlysUAgAYBh5xpU", "BowYwdhkKCUggAYBhYqpT", "DbDsOoIqbkAH+DMQgAYBhVqoy", "3UDUBTUgA8IExRButpSGQpN7g4uATBuYBg1olR",
  "SwHLAYwS0AtAAAB4wIg3WopDIam9wcZAJg3UMHqBYKBjVIm1", "D4A+AUIwIwFNSADygdSBusChg8QAKBi0FlV", "XB3BsQAAecCIN1NEgBHGjWopDIam9wcdAKmgJACs8GDdQwf44ABi4Im1", "uDuDYnwDAAFZ1TUgA9IEQbgAAiQraUhkKTe4OPgFXgwbqGD3AABiWolV",
  "BqsArATgOAw4cGD3AABh5xpU", "NXAXAqCgyj3AABhYjpT", "NsLAoMz3AABhVjoy", "PYDCQDCQDLAWAigiQPQAKBiaRpV",
  "DfYDCQDLAWAigiQPQAKBiYvpU", "aYWAYGGBgAB9QIg3U0SAEVBWopDIam9wcrAPBg3PQAKBh1Imz", "YzAwzDTA5qbkAH3AyMVhgYgBABi1qp1", "wGBMDTA1NSAD8gdEG4AAIyCtpSGQpN7g5eAQAAE0bAwb2GBmAABiZolV"]

private def bank31 : Array String := #[
  "DWDBYNYMAAP2BEG6miQAjYK1FIZDU3uDmIBU0EgBPHgwb64GAABh1Im0", "1gwWDWDU1IAP6BEG4AAI6CtpSGQpN7g5mASXgwbmAABg2olT", "aWAWAYYYGAABg1poy", "DCgyg5gwYJjhON8WAABh6RpV",
  "3Cg5gwYJjhON8WAABh4vpU", "1joPoNTUgA8UBwQbgAAiUCtpSGQpN7g52AdAwb2AABg0FlT", "NzAzAGCMAAeOAksi2AABg2roy", "HHDDhuHIUgADyQGkAAEpsjAAAGBhWlqV",
  "awwAABJGIIgAADywEQbqaJACKwKLUUhkNTe4OggEwbmBg0Fm0", "LCwGAsDNApAAHmgNIAAJYzEoABYKBh3tqV", "BowDAAABIhWgFoAAAPPARButRSGQ1N7g6KATBvYKBhVIm0", "DQ0FBcBcCwopuQAeiAolgAAKBhVFqV",
  "NUFAsAsBTUgA9MBVSBuSqBg0FlU", "DAwU0JACXCpqQAeqAygYAAI1AraUhkKTe4OlgEAAApIAABRhMG/gA4ABhXolV", "BrDAAAEhBAAD1wEQbqaJACNwNGtRSGQ1N7g6aAVNAkAKIqaBIAUoTBu4ABg4Im0", "GGAAAJGC+CmjSAFJU0CQApIAAeyAiDdTRIARyBWopDIam9wdPAKmgSAFMVNAkAKcJg3EAAABg1Im1",
  "DWGFNCQAkoL4DAAFEVVNSAD2wEQbgAAjsCtpSGQpN7g6iASURTBuAWolU", "G5gZgDAAABJwQwFNCQAk4IAAEvBAAAk8CAZLoz", "bsGwGEijAELEKAVqoy", "2YJgjAU0SAEQQFIG4IKATFlx",
  "YDAB4DAB3AwHWsFgo4AAuDKBjZDqV", "BuBgB4GAHcGB1uHFqCoAAuDKBj6Sp1", "8DwOEwTApqQAfOA6kDeIFB0HASDKBj0FlV", "DQGAMBgDDA0wMMKwMB0HASDKBjZxpU",
  "0DAMDANYEYuGHASDKBiYupT", "BAwBwMAcYGWB1h3g4FAAuDKBjYjp1", "DYwOMDLA7wPC8FAAuDKBi4rpU", "pQGAMBgDDA5g5TwAAKTGHOGgAAuDKBi4jp1",
  "GgMAYDAGGBzBqxhzgYYuDKBiZxpU", "BOmAACbDRAABNhjTAABNhGDGDrApAAH6gPFwcjNDASDKBkWrqV", "BhgKAwoDUOkAAfuA7JGAASDKBiWkqV", "0AABPhUNQwAA/kBEG+q1FIZDU3uDt4BQwbyDKBh1om0"]

private def bank32 : Array String := #[
  "aMGMHWAIpYGcXDnAAKBh5Loz", "BphmHcBwIREKBg2roy", "RYWEwZCGWCjwygABBi5RqV", "3MgVgFYCzPJABABhykpU",
  "1w3A9wNTUgA8GARButpSGQpN7g7yAQAAJYraUyFC1giMCYN5ABABhWolT", "BrONNAABXGNJAABXFWAVgIQMPFKAABhykpV", "BrguBrgYAAeHAIg3WopDIam9wd9ALgYN/FKAABh1om0", "EYHheBeBbATU3IAPEgFSTCsAABi1Fp1",
  "BOmAAArQ0IwGjAYmAc1NyADxYBpOgAAojbQlNCsAABi6Kp1", "DZ0wAAFeFMDTAxYDmpuQAeNANJ0AAFMZWlNCsAABiYqp1", "CLOmAAAqIMaT0AAFRBVgFYC0wU8sAABhykpV", "NcGXcD3A1NSADyIBAAAT4RButpSGQpN7g4HAEAACSguBg38sAABhZolU",
  "DaOg+g1NSADyYBEUQbraUhkKTe4OCQBAAAk4NBg3sAABg4olT", "BjgFwBhcAampAB5UAiDdbSkMhSb3BwWAIAAEpBCAwbmaCWAABiWolV", "YBMAYTAGmB6WBYcZwZpoAABh6Lo1", "BrAWAYWAawZwcEIRpoAABhWro0",
  "DZgmCMCUAAebAJLoAABg2lpT", "D8DDACQDCQDLADA4cEI4AABiZpqV", "DfgLALA+DNAwEI4AABh5Jp0", "HYHDAa4C4EHAZQTBuaU4AABiZjqV",
  "4ZgZgDBwGBYcAAAFEc1ww4AABh6Sp1", "2jYNgMCBg4I1Qw4AABhZDp0", "eAeAcAsA+AAPTgHwepuQAenAMp4BYABh3Mn1", "OwOwFgIwDomCjJsHnoACr0AqWAJoABiXuoV",
  "MAwNBqvQVAkZNgcgAKvwCpoBoABh3Nn1", "dgdgLARgHuwKgcwUZNgcgAKwQCpYHgABh4On1", "D4PgcCYD1Ul8LCjJsDkABWGAVLAAABhXKn1", "1wmCYIwAAAE3BqUAABPwbAAABg5lpU",
  "BtFhYTBIsEKAVFpT", "BuYGYEAACKoDkKATEiy", "Dfg+BwEG5SLSUYOLQBXBTBuAWmlx", "HAGBhgdeDhYWllmApoKBj3NoV"]

private def bank33 : Array String := #[
  "bMHeDHQNBWADAKBh4vp0", "3YNgsM6DDAKBhXDnz", "TAZMB1BpgbAWBPgYAAnKuSAKAKBi6OoV", "NLAywNYPA4J03nAAJouSAKAKBiXtp1",
  "aWBlgaweBwT4GAAJ4yAKAKBh3NoU", "BosALAPgAD4oB8HqbkAHxQDKAKBhXMnz", "OwAwMMDmBTUgA+OAdgSBuYdggCOAKBi0FlV", "BsYHGB7AsEwT4GAAJ0IgCOAKBiXuoU",
  "GgoBgoBgAAioOoC1FIZDU3uDkEASqWZDRawRUEwbiOAKBh3omz", "wGDAZQewWCwTBOKBIAKBiXrp1", "GxgcYG+BgACaOwLBME+BgACZgqBIAKBh3uoU", "GxgcYHrsCwTBKLIAKBhYOnz",
  "OwNgDAwwOYFNSAD6YB2BIG6QOOAOAKBiUFlV", "BGBxgYAACaOgAAJiDsCwTBAAAJyC54AAKBh5un1", "bMHMGAAAni+BgACZg+DhYT4GAAJ2D4AAKBhXNoU", "GzBzBkqi+DhYWiqBg3Nnz",
  "DIMgVgFYAAAPtgGkyqWZDcWsE5WopkNFrBHsBU0EgBOVJsACgBiUEm1", "G/B8D4D4CmpAB90ArUUyGi1gj6AiDdTRIAROBW0pDIUm9wcpgCAAAmiYN5sACgBh5olU", "IOAGg4AZoCmpAB98AmwGIN1NEgBFIGyRMFgABi5olV", "34PgAAD8IBAABFYEYFqKQyGpvcHK4AqaCQAmQqmDeRMFgABiYIm0",
  "IAgAAAKS+AwABSQAA/GARBuAACLQJgtRSGQ1N7g5ZAFTQSAE2EAAApiYN5HwAABh6Im1", "aEAQKgAB+UAiDcAAEXgTBaikMhqb3By2AKmgkAJ0JKYN5HwAABh3om0", "EQCEcBxwGLAUVgEN8b6cLnAAB5jZro1", "apoEgBREYBwMcDAAD9IBEG4AAIzArUUhkNTe4OXwBU0EgBMQcMG7hc4AABiVIm0",
  "KaBIAUxU0CQApIwDgY4GAAH6wCINwAARqBWopDIam9wcwgCpoJACZg4YN3OHwAABiVIm1", "DSVUYBwMcDU1IAP2gEQbqaJACNwK2lIZCk3uDmMAQAAE1BwwbuHwAABh2olU", "0A0AqAoWCNGAACk0D4HwAABiZyqV", "acBwFgZRowAAURwQHwAABh5xqV",
  "2MmAACmOqsArASmgSAFOHlHwAABhSkp0", "GGhobB7BqakAH9QCIN1NEgBH4FbSkMhSb3BzWAIAACegqaBIAUkEwbm14gAABiWolV", "KChsGwGCDARqCP8ABABiZjqV", "BogITBMEYE4AA/yAdf8ABABh2lp0"]

private def bank34 : Array String := #[
  "CHAGhwB9AAAH+wCINwAARFAQAACkrUUhkNTe4OcQBU0EgBMYEwb+91h1OBwBkZom1", "b4eCmpAB/0AqqaJACI4CtpSGQpN7g5zAEAABMoFTQJACgQJg391h1OBwBj4IlU", "gIAAAFJfAYAApKmpAB/8AgAAFMRBupokAIkgK2lIZCk3uDnUAQAAEzgVNAkAKDAmDf3WNOBwBjaIlV", "DRAQVU1IAPAQBJRBupokAIlgK2lIZCk3uDncAQAAE0gVNAkAKFAmDf3WNOBwBjXolU",
  "aAaAbASDEhiN8m4y1zrGnAZgGXmZro1", "0sAsAmApAAAURqKbBIAURtrnWNOBwBkZlqV", "GoGoFwcJgcGBgajnWNOBwBkZxqV", "bsGwGCDAlCtEjnWNOBwBj5yqV",
  "2YJgjAZZTQJACjDIrnWNOBwBjYlp0", "BGTAABSQAACk2FhMAAABShlNAkAKUIAABSwXWNOBwBi6Fp1", "bGTAABRFWwsJg5bRXWNOBwBi1Fp0", "bmBmBKaCQAnkCAACLEA5C2NOBwBiTEiz",
  "G/B8DgAACLoCIN1NEgBF0BKRaSjB0SAIAAIswCYN9OBwBh4mly", "BoQBBQ+CiDcpFpKMHRYAtQKYN9OBwBh1Glx", "aAAHi4AuCmpAB4uANOBwBhXsnQ", "NGQFopwBg2KnP",
  "LMA5gzwIMDYDA6qLFH5QOyAIBk3snV", "YVGiBwKAgxYoxQOyAIBkYupV", "bYDA4DBjBkN2JjDBuoxQOyAIBj1Im0", "2wGBwGDGDIbsTGGDcxQOyAIBjWolT",
  "NnAnAoyhQOyAIBi4Loy", "sAsBcAAACUzgTgZwo454OyAIBkWro1", "cBwNAAABJGoKg1CFHHAOyAIBj1qo1", "NOAmAJgGKUAAEsWHHAOyAIBjZwpU",
  "DVAsAsDKUAAEiHHAOyAIBi4FpT", "GstODDgOyAIBiSkoS", "oJgaYGjciIXmDDfF6ijFP+QBB5k4Im1", "BsweDMBswHwjcwkXmDDDfF6jFP+QBB5kZolU",
  "2wEGwMhG7Ei9jGG+LzFP+QBB5j3IlT", "BsGwGEhoMBCgnDgkh/214IBk4Op1", "dYBmH1gHLAbngwACskN2JjzMG7gkh8ngIBj3olV", "BOA/Ab8BueDAAKokN4wYMG+yW0h/yAIBk6IlV"]

private def bank35 : Array String := #[
  "NqCEDhA3PBgAFcSG7Exhg3cWxk2M3kAIBl5IlV", "agbqAUDngwACuOpDcwJYwMG7ghk2M3kAIBlYIm1", "NMAAAE6FMDTA7gywhEpFpwowkYIhk2M3kAIBk5Lo0", "2YOWMCMCAAAkoJk2M3kAIBkWloT",
  "2w7D0E4hEpFpwowk4M2M3kAIBj4Loy", "BjiESkWnCjCUgAASksDLAyG7Exhg3cpZ43kAIBkVIm1", "BrHEIqK0i05cYSRU0JACSJYGWBkN2JjDBupZ43kAIBj2olU", "24JwJwIRKRacKMJY5CKitItOXGEsYRKRacKMJaDZ43kAIBjYLoz",
  "2MCMAllNCQAkQ+L43kAIBi4loS", "BoaAAAEpqCoIRKRacKMJMKQiorSLTlxhJhhEpFpwowkEDICT43kAIBkZro1", "BswAAASRjAjAAAAlQymhIASoQAAJDAqCT43kAIBkZFoU", "boAAASxqCoIRKRacKMJcMIqK0i05cYS4YRKRacKMJFAiT43kAIBj2Loz",
  "BpLMEwCLHCz43kAIBjVFoS", "BqIIENxA3kAIBiUmlx", "Da4CBvwIBgzEiw", "INAwXA1wNG/FEQvYxhvi9wGTYAB5i5om1",
  "NCCGD4KDoOPBwybAABiXLpU", "N0DBcDIb8UTGGDcybAABh3Imz", "GAYCMAyMA2YDEG+XDfXg2SAIB5j1qpV", "sAAACaKsBqwHpDdiMGDBvrwbLAABi5IlV",
  "DXBTQSAE8TBcDXAyG+TGGDfwbLAABiVIm0", "HBTQJACkqaCQAmQmC4GuBkN8mMMG7vNLAABiVIm1", "DXBUAABNhMFwNcDIb5MYYN/NLAABh2olU", "2MCMBTQSAE6GpdLAABhYFoz",
  "DZQJQBAhuIAABBQbAABg4Gly", "8FgkFIAAJTMEwWExZUjgAYBiykqV", "DVgSAAACSNPAEDchUjgAYBiTEi0", "BEChRWB1gesBiDdi4bmCqSwAB5jVqp1",
  "TpgAAKzrhKBKAQ3AAAKIgABDQSFFSWAABiYGl1", "DbAw3A9wPghvrHAwYN1SWAABh5olU", "G8MdB9BkEN5QwwbyWAABhVolT", "bKBKAlFy2AABg4Noy"]

private def bank36 : Array String := #[
  "DoDoFhSAACUgwGDAdQTEoABYKBh2sqV", "Ddg2AAACSMwMgbIGQ3jBvYKBhVIm0", "C4C4FhRTYkAJYqgaoHMCGFgAAKBhVFqV", "aWAWApoSAEiEmAJgFQgbsKBg0FlU",
  "PA8CwUgAAkwswGzAcjEoABoYBh2sqV", "DWwGwAAAJUKoGqBkN5YDBvoYBhVIm0", "DwPAsFIAAJcLYGzAahzFIASAYBh2lqV", "GtgNgAAASEEYCG6spoEgBQhWAwbyAYBhXom0",
  "B4HgAAAkYJgAAAUlzwwACkkNwAACmMpoEgBRhcDBuYBg6Im1", "a8DwAAASUEwVIbkspoEgBShcDBuYBg3Im0", "DYNgU0JACTgjAUGQ3AAAKTAAAFOGwMG9gAWABhXIlV", "3w8AAAJSCYEN1NAkAKIuHKaBIAUEHgwb2ABg3om0",
  "Hh4AAASsEwc9TQ5ACkqaBIAUkhupoEgBTGU0CQAoYPBg3EAAABg1Im1", "b4eCmhIAS0Ewc8MAAoiqQ3JZReDBuAWolU", "0GPAAACXgmAsBiwGQ3pDgwbmBIAJkBiVIm1", "bMEoAAJPAxgRgURhxIAJkBh4lpU",
  "FhYSpgAAUmkAAEogZgmCYIMAAJkBh2lqV", "GyngAAURVAAAlMDTwBA3JZkBhTEi0", "WDAwDAwDGDsMWA/g4EG9ECAB5waxJjWJn1", "FQLAsAAAEkgRgc8GAAVnSG6mgSAFEYwbiAAODKBiVIm1",
  "GEwTApoSAElgVCMCMDQgb5IAADKBh0FlV", "GEwSgAAlsDGBGBRUYoDAAkBh4lpV", "lNgAAVnQAAJdA0poCQAqiEDcAAAoYKsgAAkBhTEi1", "BrhKBKApoEgBShIb0oAAQTAVFkBg4Gl0",
  "BsYEYAAAEpgZhTQkAJTA4AABIEBkBg5Qoz", "2YJgqFsQMFkBg4Koy", "TBtsAbbAHoHBrBpSCLobCxq9oYBl3qqV", "BpcAXATgZWEuhsPK9oYBk2Kn0",
  "2AuAuBsGweh5gdYQgIuhsNH9oYBlXKp1", "B2B2AYLB2AAABRGrRF0Ngo9oYBk6Mn1", "Dfg+Bhw+Nal0Ngo9oYBkWDn0", "b2B2AYZB1INgo9oYBjWsnT"]

private def bank37 : Array String := #[
  "TB7BzBkMAcGAbnjAAJyWBiYBwwHTkmACxABi3Mn1", "MGsGMHBgGBgGAAAmjMG7AcYHWuT4ABABiXsnV", "GngXB3BumMAAnjhhT4ABABh5Np0", "FJjJgAApKQaHobpjAAJkMjF4ABABhaNp1",
  "BqqQaHobpjAAJsMjF4ABABhYtp0", "DaQKQBgc8YABOhpSG9QYNxABg1Imz", "BcA4sA4sAzBJFjaV5hIU5h//8hiAkNwAAE5jg2MwbqAGWABh6Im1", "DRcA4sA4sAzBJFjaV5hIU5h//8hmAkNwAAE0Y4MwbqAGWABh0Em0",
  "BvYHYBgkixtK8wkKcw//+Q1AaiLG0rzCQpzD//x7MAmWABhXMnz", "DA+eAPngDOAYOYgACc5WOKACWABiXKp1", "dgdgGAAACaO2FTg44AWABh6Mn1", "BvwfAwAAAnjxVQ4AWABhWsn0",
  "Bs4E4A4BLoRhWABg2KnT", "HYHYBhUGIAAAJzUQ49gAABh5snV", "b8HwMSHDnjAAJo1EKNgAABh3Mn0", "aAaAcEwfDqBgAFJyxQNgAABh5uqV",
  "DZwJwBwHPDAAKIqumMAAmQ0NgAABhVqp0", "CYH2B2AYSgeg54wACbDVRpNgAABh5sn1", "bOBOAOA6YwACdCrGFNgAABhXqp0", "KgqAoAAACkueGAAUl0xgAE+EAAApjMVgAABg6Kp1",
  "G1BUBQKumMAAmIJLMVgAABg3Kp0", "aUBQDA54wACZgmKEKQ3jBuAVolT", "BICgsLAbAMhupoJACc0VBBg3MOelwAYBjXIm1", "EwBMApoCQArNphyRwAYBi4Fo1",
  "GrgUYZCWAAEvgTByRwAYBiYJpU", "B0FMYxw50hwAYBi5EqV", "BjAMYMUAoBg9oXR0hwAYBjZPqV", "GwbQMBhQrhh0hwAYBi5OqV",
  "EwbGBGBxGHAAABQhMCBwAYBiaQpV", "bYTBMBEwQyiBwAYBh4wpU", "DgLALAuGIUi4AAUkR6TwAYBi4tqV", "4CwCwNuIyYAAKIiJDwAYBiYKpV"]

private def bank38 : Array String := #[
  "34KMMhHAACR4CYeBIkBh4Jo0", "1Ao6MhupoJACcgjgYYN7G2cBIkBjYom1", "G6gUdGQ3AAATsE4MMG+2cBIkBi5IlU", "2AjI8KBQzTgcBIkBi5DqV",
  "GoFFwGYEW8kcBIkBjZEqV", "DYM8xgME1WwkcBIkBi5KqV", "bMEYEYEYEsZMAAFDBkcBIkBiYwpU", "wAAAKTKBKAigAAAU4QAACigqAcBIkBiYNo1",
  "NsFZgmCYjJgAAoIMZMAAFHBcBIkBh4KpU", "WEwTBGTAABSZiMlNYkAKTGTAABQwYyYAAKSDYABIkBh4wpV", "2wmCYFZhTQJACiKi2LIkBhZQo0", "BshIAAASlAYwIwFNBIATaBCBu0LIkBhTFlz",
  "D4EHAHBwB5xgRgFgYQNzDEfQAjgKBjUFlV", "bYDYBjYBjBRngchg3fQAjgKBi1om0", "FYBWAosDIRwAAlWAxwGo8gIDtYKBkYJo1", "BYBhYBzBMFhMAwHoGAaj2ADtYKBj5Qo1",
  "+A+BDgHDgHnGBoQN4gUewAbgKBjUFlV", "FYFYBYAAABQh3OLhR/ADgKBi2LnV", "3sDsAwZcsKnB/ADgKBiZsn0", "RBGgHGgHRzBMBwccGJ9ACaABiykqV",
  "Fh2B2AYbmVOAn8AaABiZsn1", "bmBR0cEDcAABNQdX8AaABhzEi0", "BvwfAwiVUaABg3Mnz", "CYPYM8A8BjYNzxgAE54qEGABwKBiXMn1",
  "YNYP4PgYWDAAATR4q0RYAAKBh3snV", "BtYFYBYEhyG6YwACePFxYAAKBhWrp0", "mAfYHYBgKBueMAAmQ2FShp4AAKBh5sn1", "bWBWAWAq6YwACbDnFx4AAKBhXrp0",
  "CsCsAsAAAApLnhgAFJAAAKYumMAAnQ5SeAAEg4BuNAAAKBhaLp1", "bcFwHAqSumMAAnwoREKBg3Lp0", "wCwCwAwLg4LB6bAABiZFqV", "DhGBGAqBbYJLAABh4Fo1"]

private def bank39 : Array String := #[
  "BvwV8GQlgABIeATCRwDABh4JpU", "WDAgYNgbYGQ3gAAChCIGDfy0hwDABi2olV", "PBcHgcFHR66YwACcg+GcWEhwDABiVqp1", "NgbGBGA2BGHAAABTFQBwDABh6QpV",
  "DXgmCYHgmCCVwDABhYwpU", "EKRcAAKT8FfBkI4AASMgEwMDwDABh4Jo1", "I2BGBGA2BGEZMAAFERHggDABiYwpV", "KGwIwIwGwIw0AAApiIEADABh5Qo1",
  "8GzBMDwTEZGAACuMZMAAFCFxgADABh4KpV", "14FZgmB4JglAAAKMJgADABhYKo1", "2MmAAClDS0EDcAABP4GxTABgzEi0", "DXBwAAAklALnjAAJrArCkNwAAh7AIIKYNzABg2mlz",
  "BsGwLAeBngc4E4GOGACaABiXLp1", "eHg4akGkHUFQJYACaABh6Lp1", "G9gdgGGZJIMrxLcw+1eQAQBiDK8S3MPavHn4AiaABhXMn0", "bBsCwHBnBojgo4AaABh2LnV",
  "DewOwDAAAAojmVOGgAaABhaMn1", "BvwfAxqiVUaABg5sn0", "GuDgAABJmAeUhupoJACfCAAEAkATwUwb6ABg3Glz", "fB8FHBkJYAASagEw0PAAKBh4JpV",
  "B8HwTBMHhMEa4BQAKBh4wpV", "eB4OJgmDwlYyMAAFZ0DwAKBh4LpV", "DwPBMEweExsZGAACuKugAAKBhZQo1", "OA4KMMhLAACT0AmGgoAABhYJpV",
  "8DwTBMBEwRrgLAABhYwpV", "BGRgAArO0poCQAriEDcAABN0B1MAAABgzEi1", "GuDgAABKGAXPGAATEEAABMQQAAE/BIbqaCQAn4IAAQGQBAAATfATBuAZml0", "bRQAABKKAXPGAATMExQhSG4AAQGwBhBTBuAVGlz",
  "bXGRwLwAYpoS", "BtEIQAVpoR", "aiYAAHr4AkIC4ASDkw", "DSG5DchuwgLINwABzvACAXHmP"]

private def bank40 : Array String := #[
  "BpDchuQ3EG7xAK4ucRPhj0nmO", "0hfYNzBuwvcRPhiVBkN", "aQvIXkJxBfPhhRAjs", "GvADa8APvAMsCwsDwOFBFiQBUjBj3ro1",
  "BywB8sAaWAeiwHMBgYXAwoIUABUjBjYvoV", "Bt2MHMGWBMG4UIUABUjBi5rpU", "DHwXZwHBw4EN7G6hDgDAkZ5j3qqV", "34LgMMw5wElYYSFOaf/xjCQ3SVxhIUxp//GMKoiwAEjBiUolU",
  "Dbtj41DjoqwAEjBh1ppT", "axsfGVLBLc0/XjOEhuVLhLY0/XjOFGG8jBhVGly", "DAgu2NQUCKCG9Y3MKKA0AZ5jVpp1", "BoQXbGoKBFBDesbqKA0AZ5i1FpU",
  "N0GNjqAqWCW5p+vGKCQ3KlwlsafrxigqWUyEgewSxYbmAADBhVGlz", "1jY6gSVhhIU5p//GOCQ3SVxhIUxp//GOCSsNzBg1olS", "BoYRwBkcAZYFhMBDgoEOwADKBjWKp1", "Dw1WAVgOwCpYJbmn68ZYIQNypcJbGn68ZYKhSwADKBizFl1",
  "DVDYNgWCYKwxSwADKBiVppU", "C8A4MwMwEwIwKYFBwQ/AAKBi1ppV", "Lgaxsc4BUsEtzT9eMCBIblS4S2NP14wIGAAAKIsN3FPAAKBiaGl1", "DWgzzqAqWCW5p+vGDAkNypcJbGn68YMDasN1PAAKBh5Gl0",
  "G5gZgJgJKwwkKc0//jCgQgbpK4wkKY0//jCgfAAKBhUFlT", "NWBYMwFFYYSEuaf/xhwIQN+BgbqBg0Eky", "FQEXbGcBwUEN2LG6hQwGhMh5j2Kp1", "DXDYNgWCYKwxQQAJkBiVppU",
  "KgqDMDMBMCMCmBQQ7AAkBi1ppV", "IgiDcwMwEwCpYJbmn68Y8CEDcqXCWxp+vGPAgAAFEVFLAAkBiTFl1", "GsbHOAkrDCQpzT/+MiBIbpK4wkKY0//jIgdcAAAkwsN1LAAkBh5olU", "G551AkrDCQpzT/+MmBIbpK4wkKY0//jJgUAAAlQsN7AAkBhVolT",
  "GrAsGYCisMJCXNP/4yoEIG/HijA3kBg0Eky", "DoIgzzKlgluafrxlwJDcqXCWxp+vGXAmCllMhIHsEhBAAAlLDdwSRsAABi3ml1", "NMMwy4BJWGEhTmn/8ZkCQ3SVxhIUxp//GZAnApZTISB7BJEAACRgsN3LBsAABiaIlV", "DWNjNASVhhIU5p//GbAkN0lcYSFMaf/xmwKgpZTISB7BLEAACSgsN7BsAABh5IlU"]

private def bank41 : Array String := #[
  "NB1gH1gGWBlSwS3NP14zoEhuVLhLY0/XjOgRBSymQkD2CTggAASIWG6hWaA2EABj5ml1", "DesA+sAywNJWGEhTmn/8Z8CQ3SVxhIUxp//GfAiCllMhIHsEmEAACUgsNxWaA2EABjZIlU", "BQAAAKTsGwLBMFYSmpZTITgewUxcWaA2EABjVpp1", "BquwbAsEwVgS2aA2EABi1FpU",
  "asCwZgKKwwkJc0//jBQEIG6llMhIHsEvBUspkJA9gkIIAAEngRgb6A2EABiUEkz", "1YFgzASwTmnacYOAhA3MUIWIUYG42EABhzEiy", "BphMFwXBsA2EABh4Onx", "BrFhoaA2EABh3Enw",
  "NKlgluafrxhoCkrDCQpzT/+MNAVFYYSEuaf/xhoClgnNO04w0BEABg2snP", "LAOAw8MUA3geDLPCCIgsABj4KpV", "NKgGYCMDoDCYHQHQPCCIgsABjYOo0", "BswAAB+LwHgXBcDQCCIgsABi4snT",
  "eB4AAAE5qNBwcDDBEGtABjaOo1", "14HgAAATRqNBwcDDBEGtABjXEo0", "2A2BRAABPGYGGLAi4BDDBF4sABj4uqV", "E4pAAJkM5RyAATIQAAEyEMDMBSymQkAewVnRDDBPQsABj3Mo1",
  "2A2AAAAmwzBrFgpZTISAPYKoq3AIYYIgsABjaOo1", "2aAACdDOWAACdDMAAAeYLwHgXBcBKYYIgsABi4snU", "BvLuBGDEYIgsABiZPoT", "b0ExkIgsABh4voS",
  "NsAAA+QZBINDQsABg2DnR", "OA2AzYDsMywGGHWS4B4aBjZJp1", "BuZQPBvB0FSxbuMGUgJDcqXLZxgykBkEYb2S4B4aBi1Gl0", "WoYsAeLAGxqCwbHQkqyXANABi1FqV",
  "1UALAMLANYNJWGQp3uDLQEhukrjIUz3BloCqkDDeyXANABiVolU", "NzAzAJgJCXANABh3JpT", "wAwCQMwMwCYBJWGQp3uDMQEIG6SuMhTPcGYgKlggBwKBi0FlV", "BwHA2BdCNJy+AAKQgNg+EaTkpZTIT+PYKlgNQpY4SEhUjBkXto1",
  "DDMOw4RGAAFZ04CpYt3GDNQEhuVLls4wZqAsN1LBAEhUjBj1Gl1", "Cjo1LKZCQHsEyFWAVgIIG/GrA3UsEASFaBjTEi1", "C4C4A4GoGoDgkrDIU73BnICQ3SVxkKZ7gzkB1SwQB4aBi0olV", "cDHAygwQoKli3cYM7ASG5UuWzjBnYCpZTISAPYKsKllMhIA9grLDdSyQcNABi1Gl1"]

private def bank42 : Array String := #[
  "0DQFBCIwAArO0JKwyFO9wZ6AkN0lcZCme4M9AVaVhupoANABh1olV", "BqsArAThcAAACYgqWUyEgPYJiDoANABhZupU", "NXAXAqNAxdABg3FpT", "2wsCpYt3GDAYBSVhkKd7gwGAdABg2DnS",
  "DANifAOfAPw3BwY4lGgDwaBiVFp1", "BrAWAYWAdQJlWgDwaBh3FpU", "bcHh+G4eBDeuDwaBhUolT", "BMMegiIIcZGWAQd4KBjYOpV",
  "NyDMDMCmAIG/AwN9ADgKBh0Ek0", "wMB4DqDM0OJSwCFgIBi4OpV", "C7TATAjAmChFFHAaABiXJpV", "NzAzApgCBuqAAAmw8DA3U0AaABh0Ek1",
  "Dbg8Pw3DwIb1wAAAJ0JKw30AaABhZolU", "boCGIdAgQ3tDlYb6ABg0FlT", "bUFQAAB5oDxkDi6ABg2LnS", "CkCkDsDsAmAAAAlIQNywNSAADKBiTFl1",
  "C4JwJwDgAAAkjWsN9WAgAKBiYml1", "GhUFQaoAAASxIb0qw31oAAKBh4Gl1", "bkGQJgJgRgKWUyEgewSIQgbzBoAAKBhUFlU", "gUAOBQA72C4LCwlCSwDAFaBi3to1",
  "GmGYZ8BrAVLxLg0/XjEoB4MKwDAFaBiXroU", "Y2NEDhQwAApLg4UEAAlwkMXvAAFaBiYLqV", "NuC4IRMAAKIquAAAEhBIb2MN/AAFaBh1Gl0", "PBcFwOAAAEjBgAACkqWUyEgHsFGHGG+rCQAaBiYml1",
  "BIaGhtAAAElBIbwAABRFSymQkA9gpQow30oAAaBh4Gl1", "G3BcCoCoDgpZTISB7BJwSG9qoAAaBhUolU", "WAxYDYcHCggAEpBII0vaAIAYBiYrqV", "PC4LgcFLKZCQPYJWDaAAAURAAAKGCw39oCgABh4IlV",
  "N0NDBCgAACWgkN5SymQkA9gooKllMhIB7BTFhvoCgABhVGl0", "Q0NCEVLKZCTD2CkqWUyEgHsFJoAAAl4JDeUspkJAPYKOCpZTISAewUIWG+jAAABhVGl1", "DdDQhEwAAoirQpZTISB7BIIEhvMsisNzAAABg1olU", "NmCYAAA+8BAAAkMCpZTISB7BIYG4LgAAAlkCAZMnT"]

private def bank43 : Array String := #[
  "G2FgAAH4gJQuhobCiIWvlgBjWKnS", "18AAfmAuFwU2C2vlgBiYNnx", "18AAfqA0aFWvlgBiWknw", "buCkNyG8g3kG9gBg2Hmv",
  "LACwHYHYAQRATAIwCnjA9OAKBj0FlV", "M83DcMQEG8gMEpZTISAPYKyjDdTxgevAaBj1Gl1", "kCQRBEAgIN5AwtVYbqeMD1oABjVolV", "a2A2BHAOBMEwMeMD1oABi5snU",
  "14HglAoLCwMD1oABiWDnT", "NsMJg+D4D1oABh4toS", "2RiwCAID1oABh2koR", "GyChRoABg3smw",
  "MDHYHYDGbBsFIScACEuKWOAABiaQpV", "aYZ8HwYngOMoCefwjIIqWOAABh4FpU", "14CpgJcXn68ZZAPh4UcdAOUYCefwjIY2OAABhYLoz", "NgNgZCceAAE5hOKllMhPD2CcrAsA4TiJ5/CMgQqGeAABh6Rp1",
  "a2A2BkZYAAJoxkpZTITg9gmisA4ygJ5/CMgwqGeAABh4FpU", "N8PBsWAAhQ6qWUyEgPYJ4meAABhYPoz", "D4DwbBsEAAEOFzWDlGAnn/hGTIXNYOUYKWUwkJef//ZMhsLBzWDlGAnn/hGTlxQwAABh3Mm1", "N7A7AYjLAABNhjJSymQnB7BNh2DYIwk4AEBBMEwAABh4wpU",
  "DewOwGKVSymQkB7BOh2DYJQi4AEDBEwAABhZQoz", "DUAABOYywAATIfg+DIywAAT4YyUspkJwewT4fAcZQE8/hGQUFQwAABhYFpU", "NVZfg+DBF8PAcowE8/hGQcEwAABg4Koz", "DXBwbBgAISCYMJgJ52jGawCAYvoS",
  "2ihsGAAhYLGJgJ52jGbQCAXpoR", "1rmAAhoOiiDcQbhA3CBuATknw", "GAwYDI/DYcHBjghvY3k9a1BvkBB5lVpp1", "BqDAG2BV2FmHrWoN8gIBkZMm0",
  "GuHgsBDfwYrWoN8gIBj0mlz", "BgYWAQYwWAcB0TAknrWoN4gkBk1pp1", "BqDAHsFYDAeGHrWoN4gkBkZMm0", "DXgD14A7MNjcHCjJT1rUG+3gBk1Jo1"]

private def bank44 : Array String := #[
  "EGAcGAewVm4YStz+eQWABkZMm1", "1w8FgIb+DFcAAACbDqw3tz+eQWABj5ml0", "BtAg4ENxDLQpWG7+eQWABizFlz", "3wpEYeQWABh2Jmy",
  "NIbyhkGQWABg3IlR", "DGHgGHgHjDQeFIIABLgBh3koV", "bbAdsB2GEBDdSymQkHsEUZQiBhvLgBhTFl0", "IcA4cA7CoJgzYY8AA0kBh2lqV",
  "KEsBywGxyBDdSymQkHsESGSDWG/gADgBhVGl1", "GzBMEYEYGrgBg2Fm0", "DYNgWCYKYAoDoBAAUm0kSADABh0lqV", "BqwTgcwQQN4UDDAxgxgbyADABhTEi0",
  "MwMwJUwAAKTGBUUspkJAvYKY5o9gADABh2pqV", "GAYGAcqYAAFEagRM0NjAADABhWlqV", "NlPAAApjqjhwpZTISAewUYSpYtvGDBkATABg2Lm0", "WBcHAYGGhY2MfxiQABkYtpV",
  "G1AIACiNFLKZCQL2CiNFLKZCQL2CnDQCAApwi4GCQABiWsqV", "BGBGEwLAsGTIGCQABiZNqV", "GzBKsWDg4JIGCQABh5tqV", "C87KlwlwefrxhGAIMB8JtIKDgABh3roV",
  "B4UeGMbSpEhoAABhXqoV", "bcqllMhIB7BThUspkJAPYKSDItoAABg5Mm0", "SngAAUkAAApNAAAFBBUspkJAPYKCCpZTISAewUsEAAApYMAaMm1", "bKeAABRFWjFUspkJAPYKaDosAWKm0",
  "G0YTBcFwYAZOoz", "G0xYaGgAXEoy", "NlBSymQkHsEWgWhURj3cAB94CAXsnR", "a1+AAfiAkNyG8g3kG4oKAXHnw",
  "JPhwAH5gMXw4AD8wF8GAA/MBggAEJMMTBgBhqAKh/eABiXjoS", "CwFTIS4vP14w3AEMDDA2KEg0NCkLgK6T4ABkYjpV", "GjAOAQ31A1AjQKgqBhuLgK6T4ABj4ml0", "BpUwEuLz9eMOwBUFAhEAAAliK6T4ABi3koT"]

private def bank45 : Array String := #[
  "DSpgJcXn68YegD4eEUAAgw8JCOAAEiHSQABhXroy", "FYBWAiQCQGMGBu4zwuQABi0Ek1", "BrwPAQ35A5AlAzwuQABiYIlU", "bgbgYYMSmGWCQABi5wqV",
  "bdB0CMZGGWCQABiZQqV", "GygoKWUyEgHsFMdUQAACRgmWCQABh3koU", "NjAwigAEHBAAAlQqWUyEgewSoahHAACSg2CQABhZPoz", "GzDEUAAhIPLUI4AAScGQABg3qoy",
  "M8ypmJcHn68YmgD0HQMaGXDgmgYAYBi4Lp1", "Z5gZgWTBMFGVHAAhoIuCXIAABi5RqV", "asCwTgWFQTgTgliDgABi4rpV", "jzAzAiJgmCjOTgAQCBMOXaDgABjZxpV",
  "JUoAAFZ1YFguCwyC4JyXaDgABi4Lp1", "SpQAAK47qQ31A1AmWoKgYbuCaDgABiYGl1", "NKmIlwefrxiyAJgYRQACBwOVCOAAEuGEcAAJFAiaDgABh5Po0", "0qYiXB5+vGLYAuDhBAAIJA8IAABIQQAAJHA6DgABhXroT",
  "NKmIlwefrxi6ALDEUAAgsClCOAAEjBhHAACSQLgABg3loy", "WBYEsHDScuUuEAABjYrp1", "lAewbBbYWEjikuEAABi4qp1", "Brg4JxUCSkuEAABiYLpU",
  "MwMwIAAApKllMhIB7BSZgmChSTgAQmBcUEEAABiaQpV", "3YNglbCwkUEEAABh4KpU", "0wMIoABC4GEcAAJUMIqWUyE4ewSoVFgYSExef/xjSAKYCi87TjGkAYRwAAl4MI4AASqBEEAABhYPoz", "BpgYQQACGQPKpZTISB7BLhUWJhITB5//GNYApiKDztOMawBCFuFEAABg4voS",
  "EpYYigAENgYRwAAkIMIqWUyE4ewSEGoRwAAkMDCOAAEsgZAwAABhZvo1", "BoAAEkTAwggAEOgQAAJGCpZTISB7BIwaAAAkUCAABLYFQwAABhZPoU", "aAABLFhiKAAQ+BhHAACSgwipZTITh7BJQaEcAAJHAwjgABLoEwAABg3loz", "BpKwxBAAIAgLi0kL8KAXqoS",
  "DQAAgGAtcwAEAwFr8AA9mASG5DeQbyDcAAIBwCAYHnx", "aKCtfgAHtQCQ3IbiDcQbiQKAWnnw", "GtdgAHtwC3ApC8heILxBeARAjv", "3jEsYAY9gCAWjmO"]

private def bank46 : Array String := #[
  "YD2DYA0A7mC4LcMRgDgYBiaFp1", "NBgPYNgDQDuYLgsRgDgYBiSkp0", "G2GgGGgHMCwXAkDcYG5gDgYBhzEiz", "E8BzwGTAeGGbhOEhkgIAYBi4FqV",
  "G5hGAZgKB4FBxkgIAYBiXqoU", "MwjAMjAOFDAACkjI4qzCQqiT//jqEgdGWAAYBi1qqV", "IhMBkwHChgABRFjYQtGWAAYBiVEqV", "DYRMAAKY62AAACbCkjirMhTP3BwgiDdyhgBwgmWAAYBh1olU",
  "24O4PYDBJCuWzowcYNLIN3gcEAOMEwb2AAYBhZInT", "DdD0PwYSQrls6MHKDIN5BwQA5QTBuYBg1InS", "QUBhQGVAch2FnBwmKLLIAABiZKqV", "NeDKgMqA9g8BkK4S5JP1eOkG4LLIAABh3LpU",
  "Bo0BjQG4WwkjirMhTP3B1ggAASxEG7lDADrBYbrIAABhUFlT", "sAABOawO4wPYNJCuWzowdoKnCIASIZBuOBuCAHaCYN1OTIAABiVInV", "BtqcEQAmjWB3GB7BpI4qzIUz9wd4IAAEmEQbjgblDADvBYbuTIAABh3IlU", "G7Br4KcEQAnjlwTIAABhYLpT",
  "F2AAAmQ6gagLAMCSFctnRg4YFThEAJcMg3MG6gjQCgKBi1InV", "JgJgKcEQAmw5gZgNBsYCSOKsyFM/cHFAuUMAOKBUEGAAKBiUFlV", "uwAAE6FwYSQrls6MHHAqcIgBIwTg5BupwEQArLggBxwJg3UEGCgABiYonV", "u1OCIAT4YRGAAFZ1wYSRxVmQpn7g5IEAACSgiDdVyhgByQLDdQRIAABh3IlV",
  "NhFgABNhAAATYdgAAATEHwU4IgBMQcuARIAABhZrpU", "GwiwAAnQ0vgYogmhIAABg1qpT", "G/B8CnCIASsFLFqBhuAWGly", "BvFhxbAAYNnx",
  "BpHBEAWlnw", "BrDgwAWJmv", "Lvw2PEDz3A1DvDUNywQHECPgBkZyqV", "NPgM+A1DY8zODCD44iwQHECPgBj5Op0",
  "1Q1DCDzJCIQHECPgBjXLpT", "aEGEGwkhXLZ0YO6BoEG8g4IAd0CYN3ECPgBi1onS", "DDcAsAwsAzBThEAJSkhXLZ0YO+BwQbyo2cYPckpFs/9GFdyAFwQA74Ewbq0/wcQfgBkVInV", "DTDcAsAwsAzAAACSKSOKsyFM/cHAgOCDfhyhgBwICw30/wcQfgBj3IlU"]

private def bank47 : Array String := #[
  "lRs4wepJXEWz/8YV3oAZNpGD1JK4i2X/jCu9AC4aGgYKcIgBLFJCuWzowcGAqAg3cEAODATBvoKBhVInV", "LAsAAABRGYJgU4CIAVm4NSBuMDdRwADABhzEi1", "3cDcCYOOFg1uBwADABhZtpU", "N6DoLAghw0DABg2lpT",
  "G7BsFwKcIgBLh5QAA9wTABg2Lmy", "KoD2DYJgSjKw8AHiABh5tpV", "DWJ4DngMwISRxVmQpn7g48BKAQbuUMAOPAWG/iABhZolU", "BsGwTAjGVFg4AGgYBh5tpV",
  "cVB1BsEJI4qzIUz9wcmA6INygcoYAcmAsN3AAEABhZolV", "bYagagGCSFctnRg5UBoEG+rggByoDIAEABhWonU", "BvGh6GwQkjirMhTP3By4CIN1ByhgBy4Cw3EABg1olT", "G5gZgXKAAHlAzAVq2UYM0wBEABg3Mmy",
  "wwDwwDRwDzmBYIMA7tRgCDgYBiykqV", "GwYBwYBzBMCwAYB3AkDcYG5gCDgYBiTEi0", "jAjAaDhEwAApLHMDYvUlzC9gCh1gAvpE4AApOwaCuKADgYBi6Po1", "C4O4PYUMAAKI2FAgAJENEDhOKADgYBiYOqV",
  "BuwbBCJgABTHUwAAAkwiDd4HBADowEwbqADgYBh1InU", "Ng2AwAAAlQpIVy2dGDpQEAAApK4DggB0oCYN/GEgAYBiYonV", "B4eGsAAAS4UkK5bOjB04CAAAUREG7QOCAHTgJg39oAAYBh4InV", "bYWHQdAYapI4qzIUz9wdSAiDdyhgB1IDoAAYBhVolU",
  "1gG4D4Bj4BsHBqcIgBIwUkcVZkKZ+4OrAQAACkiDdyhgB1YCw3dRBAAABiUFlV", "lNgAAVndg2CcCgQAElBGQrhLok/V460BuBRBAAABh3LqV", "DYNgnA1TgIgBWcuDRBAAABh5LqV", "lNgAAVnfDwqBWgQAEjgU0BBAAABhVqqV",
  "N1A1ARTgRACjCAABJIFlEG9QMNxAAABg2Gl0", "BuYGYEAABLQQAAJLAqcIgBLQQAA8EBmArVsowZ3gCAZMmz", "Ddg2C8VoUAAPDAbArVsowZ4gCAWKmy", "BrFg9AAPFAXBh4knKMZ5gCAYJnx",
  "bnD0AA8cBox4knKMZ6gCAUlnw", "GiDckFEG4g3CBuATkkv", "EKAcDAGMHYVUB2EhqGhiQ6lw5mtIHBmUkp1", "asGRgGPAduLAwkKa8//jPsAWKiCQ6lw5mtIHBl3joU"]

private def bank48 : Array String := #[
  "bSgGlIcRFgAAz9AFTFcFhABjSkkz", "DaQBBukhXLZ0YOCgHgcBwQA4KAVcFhABiVonS", "3YA7uDTYBgMUD2DsOxwZTFdYBABkZOqV", "Bp2AYoHUGwnodkZTFdYBABj3FpU",
  "BsKAZ2AcIbBJgawYADAKAFTFdYBABjVkkz", "BYbGAbGAawYAACcuLAwkKa8//jAOAFiiAQtpTFMB4IBkXpoV", "a4OGXhYTBpTFMB4IBj1kk0", "TUQDUQDRAxgAAAlQvAQw3tpTFMBoDBkWGl1",
  "ODhl4WEAAAURmDQAGA0ANtKYpgBABj6Ek1", "G0UJCHFrYAAMB4AdKYpgBABjSkk0", "bSiDdJCuWzowcXAIAAEjB4HAHAcEAOLgEwbqYpgBABi5InT", "DRBukhXLZ0YOMgFRSCgKBwQA4yATBupgBABh4InS",
  "DSG9CSOKsyFM/cHGwDoZA5QwA42ARABg2olR", "CQBAEHhCDdTiIARlJCuWzowcdANEg4IAcdAJg3MEAMAYBiVInV", "LQAoAoCnARACsnBrIDIDDcwQBwABh2Gl1", "DVwFwMyBADA2AEQBwABhXjoU",
  "1AM6A+CG4YGAACJCkjirMhTP3ByMA8wHvgHvAblDADkYBYbqKGgABh6IlV", "DTUAzoD4IbhgYAAIsKSOKsyFM/cHJQDzAe+AblDADkoBYbqKGgABh0FlU", "qDM4AzOAOwIbkAAAjQpI4qzIUz9wcnALg5QwA5OATLA8AaBiUolV", "BgGcwBnMAZGAd4ZgWmWBIADBiSkk1",
  "CwOsDrA2MhuAACIgpI4qzIUz9wcrAOKzlDADlYBYbmWBYAIBiXIlV", "BgM7AM7AMmA4Q2C1UABgnACZYGgABh1Ek1", "Bsp4AAFGFlUVphIdB5//GCkALGlcJcHn6vHLwDMa4UHnynHLwDkHLYGgABhXuoU", "LDDYA9gu1DdgOT2DAAYKwAmKW4AABiSkk1",
  "wGpwEQArPAAABREQbqcRACMgpIVy2dGDmYBzA0YDnwDcEAOZgEwbma4wAABiUFnV", "BgPVeFOBEAKYkNwAARsFJHFWZCmfuDmoBzA58A54DcoYAc1ALDcxQwAABh3IlV", "aSmCnAiAFCGrgcVQwAABhZPoU", "BKeAABSQAACkgAAFGHGFOBEAKMNaAAABSQZAAABg6PoV",
  "bKeAABRFWlxitCxZAAABg3qoU", "BsxMWFwYAZNoz", "BtlnGgAWkoy", "NlOIgBE4FQOFRCtWyjBg7ACAXsmx"]

private def bank49 : Array String := #[
  "GiDdJCvWx0YPHASG4hIN3ggB44DoABg2nnw", "bgMYFwIAAISMEkBlgZGVq2UYMH4ATWaEAABiWLm1", "aMC4EkhWrYdGEERgywDI5IDAAYQQA2aEAABhykk0", "awmoFUCaEAABhYupT",
  "BOVFiYSHQef/xhFACQ3NASQrls6MHSwCaBobQNA4IAdLAJg3UcQEAABiZonV", "J0wAAFZ+AsD4J0U7CIAVk4DgLAUFwEAABiZDqV", "NVWCYFgU4CIAVRsLCYJSQEAABh6Sp1", "DQAAEyHMCzAU4IgBMhmCYKQEAABhZxpU",
  "NZdgtgsLCEAABg4qpT", "NUWBhIdF5//GE8AJgWAlxeerxhPAC4sDCQqLz/+MJ4AaAovOU4wngBEAABg4Poy", "DMCzAigOgQUHDBldgABBj5JqV", "DRgUWBkOl7gwpgBcWBkKl7gwpgBMGV6AABi4DpU",
  "BoDXAOCSQrVsOjCEgrgQwGoYoGAAwqgBcMG5aAABjSkk1", "CwJQAASISwNwNwNuC4AAACiLhgqaAABi6QpV", "GnBKAACTCcHQdBoaGpgqaAABiYKpU", "aAABKhYiQAEPBHArhLi8/V47CAYcHCi8+U47CAYkK1bDowh4IqaAABh3uoz",
  "DAMCiwMh0vcGF0ALiwMhUvcGF0AKhgykAABi4DpV", "EBBTgiAE0YhuoJI4qzIUz9wdlAKhRQ5QwA7KAWG6hgn4AABi3IlV", "4DglAABIwd6DoNDQVUMEwAABiYKpV", "NAAAkoIAACZCYRIACBwJgpwRACZDUSFath0YQOBMEwAABh5vo0",
  "0AACTgsrESAAgkCxUSFath0YQSBEwAABhXqoz", "NkXIEABBYHIEK1bDowgsCAXjoS", "C7DYKAACDQNgRsCZWrZRgw0gBcIHKMADBjWFm1", "DZgzApJCtWw6MIPAzAnmAIHKMADBiykk0",
  "CYMwKSQrVsOjCEQMwZgeIHKUAIBjVkk1", "2YMwJwcoUXn2nHdQDKLhQefKcd1AIQN5gzzAGBuIHKUAIBizEi0", "LsNgoAAIVA2CSFatgHRhTHYEkK1bAOjCklatlGDDiAFwgcpwABi2Jm1", "bYbBSSFath0YQuBsFdgJQAGHMAIgcpwABiWkk0",
  "BsFhsFAABDIGwIEOjK1bKMGHUALkgKMADBi2Fm1", "ZgTBmBSi4UHnynHfQCEDeYHDwYG7kgKUAIBizEi1", "ZgTBmBSSFath0YQ6BmAhVyQFOHgBi2kk1", "bBYbBSSFath0YQ+BsNV1AAYewAuSApwABiVEk1"]

private def bank50 : Array String := #[
  "DVFiYSHQef/xh9ACYRIACAICYMtRIVq2HRhAEBhHAACTgiGD4bFCwBkZPo0", "1RYmEh0Hn/8YfwAsQIACAYDKJXCXB5+rxwKANKLhQefKccCgDAhWrYdGEAwEAACUgmD4bFCwBj3uoT", "DVFiYSHQef/xiBACxEgAICgLFRIVq2HRhAUBhHAACVgj4bFCwBjXqoy", "oD2C2DLCwkcUP3tFCwBkYup1",
  "DWE1AqgSUP3tFCwBj4OpU", "SnCPgABSdgtglOEVO9EAKTYWEihntFCwBjaRp1", "Gq7BbBYWEihntFCwBjYKpU", "GwjgABJhMIkABA8BLAS4vPV4xFgBhFTtEAJMNAUXnKcYiwAxIVq2HRhA8BhHAACRQJntFCwBi4Poz",
  "bSmECAAgiAliJcHnq8YjQAqcIgBKhoig85TjEaAGBCtWw6MIIgJwvtFCwBiYvoS", "lMI4AAS4WIkABBMBYhFTtEAJcNRIVq2HRhBMBhHAACSQMgIPtFCwBj5vo1", "0AACSIAAEhBMIEABBUBMFOEQAkINQIVq2HRhBUBAAAksCoIPtFCwBj5PoU", "0AACWMI4AASMFiJAAQXAWIRU7RACRg0SFath0YQXAYRwAAk0CIPtFCwBjXloz",
  "0lUViBAAQZAWKgQrVsOjCDIC8KPtFCwBi3qoS", "aQ3AACDYCkhXrY6MHoQCQ3IbpIVq2HRhBsBkG7wQA9CAdFCwBh4Hnx", "GkN3QVJCvWx0YPRgEhuQ3EG7wQA9GAVCwBhUnnw", "NIXpIVq2OjB6UAkLyF6UCiC+wBgxAjv",
  "RsAcbAGDAcYG0GYbQcYdqOGA+sKBHBk3spV", "bBwBhgDgdhjALAeTAYOGA+sKBHBkZwo0", "bCgGMBQfGYJYMGA+sKBHBj4Koz", "EUBscUBjAUGYEEWDGljAfWLLHBk4No1",
  "asCGAewJgZwLBMDFjAfWLLHBkZMn0", "YYBgMwwwNDgyMlLGA+Nw4HBk3lpV", "WBYNg2CODZgYUsYD6w4HBkZMn1", "Dbg+Bw8PgY0YknZRjxBAADxB1EG4AACbCw3sYD6w4HBj5ml0",
  "boBBQIBAxoxJOyjHmCAAHmCIN6VhuYD6w4HBjVGlz", "b4eEoWGD6w4HBi2Kny", "NxwUVphIdBJ//GLEAOwD6w4HBi3NoR", "DgA4DsDsAAAEZfBjRiSfZRkZJgD4BwQA45AFQRw9IKyRHBlUFnV",
  "DPNw3DAABFF8GNGJJ9lGRRMKQb64IAcdgCYN1BHD1iyRHBk1InV", "DYDYCYCYEgECnARACssaMSTsox+ggAB+g6oI4esKBHBkTFl1", "LguD4PgcPBjRiSdlGP8EAAP8EQb6w3UEcPa04HBkXGl1", "aGgEAQUCGsaMSTsox4QIAAeECIN1WG6gjh6w4HBj1Gl1"]

private def bank51 : Array String := #[
  "N2DYHwY0Ykn2UZGhjgfBTGuGJJ/tGRoZgYkBzBIKBi5sn0", "N8PB8GNGJJ9lGR4ZQfBTGuGJJ/tGR4bBzBIKBiWDnz", "DQAAREHHBTiIAREG2BzBIKBiYtoS", "0xUovBzBIKBiWqoR",
  "GuDDGjEk7KMesCxIKBhWJmw", "XbGMGMHYcRUEKPAA2ABiZrqV", "DWNjSCw7DIoqPAA2ABh3Lp0", "G0gUgRgMSTsox8QJIBIAAAfECIN2G42ABhXGlz",
  "BGRqEhyGnGJZ44AWABh5uqV", "BtQVA4FAUGRE4AWABhXLp0", "BtwXAMBwHBaiDcwb2ABg1InT", "BhYBYCYCYHhMSTlGMaYASJkAMaYAdGEAaABiXEp1",
  "2ECEAmABAAAATRBANgHKGAHLYAmEAaABh0FlU", "C7WAYNhKLijxfADlABi5tqV", "DPNYHDcNjbAAACiN4oAaABh6Op1", "amm4UdHkmsoAaABhXLp0",
  "CGA4YD2DYJQa+gAISDYEKeAARABiXMn1", "TIBzIB3wHfAcYDEk7KMeKA4AAAURAADxQFRQCw4kBizFl1", "lwDlwDjAYknZRjxwEwAAAKYqgAB44DrDdSSwWBABi5Gl1", "CaA5oD2MBiSdlGPJAWAAAChDqAAHkgIg3VYbqKAWBABiYml1",
  "wxqBqAmkoAAQCBqBxWGQpvuDHKAFQQABABh2Km1", "9rIygMSTnsoysvayUYDEk57KMrMYDXgoACsgAAJuDtYDlDADm0AVDAAABhUFlV", "24LgGA4DguUAABOQRBu4IAc3gCYNzAAABg5onU", "G6GgYKChWKIN3BADnEATBuAVonT",
  "C4DbAbAxQYWCE4jEk9lGQSBckskADKBjYup1", "DWoBqAoSBUCMoDEk9lGQWBkskADKBi4OpU", "DYEpwj4AAUlsDFCU4RU70QApKwQnEYknsoyDQKgkADKBiaRp1", "BrYCrYGKCwRlAYknsoyDwKgkADKBiYKpU",
  "BvgosDCQ6KT/+MeoAfBsaAAhEDCIxJOyjHtgLiwMJCopP/4x6gBkADKBh4Joz", "D4Pg2DYKWA40nJrHDgJJ/uUZV/QAWvoACEwNg17JRgMST+yjJyoYFA4DKBjWKn1", "fB8GwbBbGk5Paxw4CSf/lGVf8AFTgIgBWQAAhUDYPayUYDEk/soyaKhg0ADKBi3sm1", "BqwdgcdgMcRlgAAnjsE4SsACFwJg0ADKBiZwpU"]

private def bank52 : Array String := #[
  "Brh8BHwYRGWAACZDGUBiSeyjIZAuAABg4FpT", "BJgGNgGDAewIwH4PayUYDEk/soyckwGAAENgbB7WSjAYkn9lGTYVaEgAYBiXsm1", "BuoAIAwLQHUC0Bwg3Yb6EgAYBh1olU", "BvwfBkZYAAJ4rBGWAACfD4RlAYknsoyHwMgAYBhYwpT",
  "wlAFAFAigRA1OCIATsFwQA6LAEwbqHOaAABiYonV", "GwLBvwfBkZYAAJsMZYAAJmD4RlAYknsoyAYCo8aAABh4KpV", "DQg4jPAABOhXgOwXgNs2SjAYkn9lGToTAw8aAABhVqp0", "GxlgAAnw8sYDEk7KMfiAteyUYDEk/soyfCED2slGAxJP7KMnwgAB+ICS6AABgzFlz",
  "B8HhsGwT2slGAxJP7KMnL2slGAxJP7KMmIL2skqMHDEk/9oycgABAkBsHtZKMBiSf2UZOQXJAAABhXsm1", "DewIywAATR7AYjLAABMwYyU7IgBNHYIwlYAECwExQAABhYwpU", "DewNewGFFU4IgBPHYJQjYAEDQFQAABg5Qoz", "DUAABOfgjLAABMh+DIywAATcGMlOyIATIYywAAT8GMoDEk9lGQPAZAAABg4FpU",
  "ar8DL8GSKEL4SjAYknsoyCICAYKoz", "jYNgmC0DIYrBQ2gBIkBi3qqV", "G5gZgWHBjX0ABBUBmDJGgBIkBiaMn1", "3YNgkUEa+gAILgNgmgBIkBh5sn0",
  "E6DEk7KMeDAL2sjSAxJO9lGUl9BiSdlGPBgEZCuEuiT9XjqMAaDEk5KMeDALaBQAFJGRxVmEhVEn//HUYA0Ek5RjI6AE9DABgkBi1pqV", "JcFwPayNIDEk72UZRE4DgbQKAAojqPayUYDEk57KMrIgwAIgkBi3LqV", "QZ5mDh7CDcAABO4FyhgB1OALDfwjABgkBi2olV", "GVgVgPayNIDEk72UZQhLALAbQKAAoQ649rJRgMSTnsoyuKiDABgkBi3LqV",
  "Gq2gWgDAaAaBaiDcqlmQ4JrBPYEwbiDABgkBiVonV", "a9rIygMSTvZRlKF7WSjAYkneyjKUMYDEk7KMeNALXhQAFKGlAADxoBEG4AACZgsNzABgkBh3Gl0", "e1kZQGJJ3soynC9rJRgMSTvZRlOGMBiSdlGPHgFrwoACnCAAAUkAAApwgAB48AqcCIAUkQbgAAJqCw3cAAkBhaGl1", "GvayMoDEk72UZQQXtZKMBiSd7KMoIMYDEk7KMeRALXhQAFBBVEUAAPIgEQbgAAJuCw3cAAkBhVGl0",
  "2YJguBTgiAEwwG4JFDBUgbjA3kBgzEiz", "DXBhwbCgAIVgMYDEk7KMeVALEBJOUYyXgBkBg4poS", "2jKGwoACFoDkBJOUYyYgBkBg1poR", "a19AAQvARBveCiDcQbhA3kBgzkkw",
  "BjY6NYNINDiG6MWN3ABSm5Y55kaOp1", "DWNjo1g0giG6MWN3ABSm5Y55kXMp0", "2joxg0OQbwWRKijMJDmNP//kMWHBADr8ATBvY3LHBi1InT", "LtjGDIULDEKEHCgAU3LHBj5qqV"]

private def bank53 : Array String := #[
  "GsbGEFhlAoTE4HgJkBiVqp0", "0EAEAYFQNRBvBZEuKMwkKY0//+QoWGG/gJkBh1olT", "8MQxgYGAwYYoMkkMkAkBjYjqV", "DYwJID8JIDMIRYAD1IBkkMkAkBi4Lo0",
  "YDBgMAAApJYCisMJDntP/4yigBKwS3tPV4yigBcVhhIU9p//GUUALBPacpxlFACoYDFGAkBjWsn1", "DAwwMAAAoicFgTAe+BMB6ChgMkAkBi2Dn1", "GrBrxsHHDYDBgMkAkBiZwpU", "NcCPAgh4MMkAkBh4PpT",
  "WHwfBGeAACcpgESVwlzafq8dpgD4GCSFcufRg7TAFRZAkAkBi3Lp1", "bUFQDAUEg3gsiVFGYSHMaf//IaCpwRACYg0MOCAHaoAmDdZAkAkBiZonU", "HwfBGeAACeKYAAABSQwPBTgRACkmFJsAB7cAqJAkAkBiaLp1", "NCAIIzwAATIVgVGAQYMJAkAkBh1qp0",
  "DYywAATYWVMCIFOCIATcFIG8CJKMS2NPdXkBgXFkAkBhTFlz", "3cBieBikAkBhYpoS", "DegykMkAkBhUkoR", "DeOEkBg2kkw",
  "CYGmBxgdrAMFHsDBg4wVBdBgKBkVFqV", "bGBxgd6GsaikMJDktO3/kEUgbrGopDCQ5LT7/x8UAuUMAO5QBMFQWQZgKBkUFlU", "YUAdwOHQZeGSlFBZDgKBj5JqV", "N3A3AXAOBVwQwVBZDgKBj2kk0",
  "NAYA0wAwPHCsHAVBZDgKBjZQoz", "NAwDWBKLihZDgKBiYMoy", "BDAcMB2mAuk1FIYSHJaf/+PngHhgwpMo1LIYSHJafb/yUjA4MCQZgKBjaKp1", "DYwOMDtYBgIxgwMCQZgKBi1Fp0",
  "G3bgSAsaikMJDktO3/kDBSBusaikMJDktPv/H0wC5QwA7zAGQZgKBiUFlT", "C4Lg+DoMngyECQKgKBi6Jp1", "NuC4Pg6DJ4MECQKgKBi0kp0", "N/A/AeDVwSQKgKBiWkkz",
  "pPAACXDKeAAEuGaAAEuGE8AAJcIwZElcJc2n6vHfYArBxJIVy59GDvsAVkIYDgKBjXLp0", "HBGARgMXAwAAE0UgbzWkjitMhTP9wgKAuUMAO/QB8M4JDgKBjUFlV", "GBgDgGsDAAABRGzbywJDgKBi6Op1", "1hgKA3DNZKwJDgKBiXEp0"]

private def bank54 : Array String := #[
  "NAAAk4JwSDeZRFcEAOAYATBuIpQAKBiVonT", "aMHIpYCwZxRgwAH5QCpQAKBh4roS", "BphnA4IREKBg3LoR", "BYOzDXSSikMJDktP//H6QCxnNgTggSwSABi6KpV",
  "GuHbGUGTwQgSwSABiVqpU", "aDAdwKGRLlCi0+044GgBmBgSwSABh1Foz", "BqY4CxqKQwkOS07f+QeBEG6xqKQwkOS0+/8fvAIAAIkLDewSABhYolS", "YLB2x5SgAAlLwRggQsSABi2qpV",
  "NGAIOYMwyJcVZhIVBp//xwTACxsCSOKsyFQ/cHBMAIgQsSABiVqoU", "CHYYhocDDgAAAUliIHCNASABiXLoV", "DVgwAAJEKo4CxqKQwkOS07f+QuBEG6xqKQwkOS0+/8f3AIAAIiC5QwA4LgBYbiNASABh5IlU", "BoYHoLBWAAAEmHNASABhXloz",
  "BtKUCxqKQwkOS07f+Q2BEG6xqKQwkOS0+/8f7AIAAIqC5QwA4NgBYbyABg4IlS", "YDsGwOiw+KOIbuFjdQ7wceLB5j1Fp1", "aDgGCQB+CaEbwY7wcWABiYwpU", "G0NB0Yg3gsiXFGYSFMaf//IUgKxuKQwkKS07f+QBAQAARsFbimQpNYIAgLDfwcWABh3IlT",
  "BDgDQ4A1DKgD8OLcA3gxRykhgABi4JpV", "NiwDGDUwAwAAE0RBvBZEuKMwkKY0//+QtATgAABHwXKGAHCUALDdykhgABiZolU", "GxwGYaiDeCyJcUZhIUxp//8heAqAAAIhAuUMAOE4AWG6khgABh3olT", "BgDSDSAwAAATIRBvBZEuKMwkKY0//+QxAdAAAERgXKGAHCkALDfxZeBgABi3olV",
  "G5eARJXCXNp+rxwrAD8GJIVy59GDhWAFZeBgABiXLp0", "RgHnCQBmAAACdCIN5rSRxWmQpn+4Q1AVAAAETgXKGAHC0ALDfw1+BgABi3olV", "MEwMw1wHAAAAojTQAATIdvPeBgABiaOp1", "BrCwbG0FGtNAABNhveBgABh3Ep0",
  "2lGA0CQbwWRKijMJDmNP//kOwExXBADhmAEwb+BgABhVonT", "DXg3AYKJcGni8ZrwAsRgABg1poS", "GFg8gY5BvJZEqKMwkOY0//+Q/AZDAAAloLggBw3ACYN1OaoAABiVonV", "BvBg8Hx2IN5LIlxRmEhTGn//yAEA8AAAjMC5QwA4cgBYbuaoAABh4IlU",
  "BSDAAeNgDODAAeNgCAAAUmMGAA8bAFJCuXDowcOwAsgwAHjYApI4qzIVD9wcOwAwIAZtQAqNBwABh1joV", "VgVgAAAFEcLAIkrhLg0/V44egBWAAACRDmqKHGgABiXLoV", "LguAAAApihwacDgAABJhRVRQoAABh1qoV", "NeAl3AYpIAASoWJQoAABhZppU"]

private def bank55 : Array String := #[
  "NkOgykgABLhynV6DgKBjYJpT", "BoirCuDgl6DgKBiWkky", "G5gAABCcBBBYYG7gKBhTEix", "b4CDcAAPKQB4pBWG7gKBhXGlw",
  "BdmH0AYGRJXCXBp+rxxLADMGkkhXLh0YOJYAVLJcCClABj3LoV", "Ng4A2wNwGLsBislwIWABi5ppU", "NeDoMvgylwIWABiYppT", "b8BwFGpZDCQ5LTt/5AhUMriCWlp268gQoIWABhWkky",
  "GgaCoAgIhPAACUzFo4AWABh5Op1", "BgYBgenBlgxkwp4AWABh6Sp1", "3YNgHAWBiEsAAJY3F4AWABhZupU", "3w8CgcMhLAACRDEWABg3DpT",
  "2EcAAJMLKcEg3gAAgYJRqWQwkOS07f+QMEwb2ABg1InS", "GAfCwDB8JRJRYaAABhaRp1", "BoGAfCwcJRJRYaAABhYsp0", "3YOgGDIkrhLi0/V44wgBWBJJCuXHowcYQA6AABg3Loz",
  "DTgkG8AAELBJSjUshhIclp2/8hYJVLMhyawQsEwb6AABg4onS", "BbDG4WHOAACU1h+HaCGhgABiZOp1", "BtsMbhYcoAAJI1h+HCGhgABh5upU", "B4eAAABSTDAAAlicDhNBJ4BgABh1qo1",
  "G7BsCu4EI4AASISiXBp4vGeUALF4BgABhVpoU", "Ng2DcBihQwAApLF9jAAABh4pqV", "Dw8N6DKFDAACiOVjAAABhYJqV", "GnAcEImAAFMdSjUshhIclp2/8gkCoZXEEtLTt15BIFDAAABg2kk0",
  "GgAASEGEcAAJCCcEg3gAAgsCAABKQSjUshhIclp2/8gsCVSzIcmsEFgTBuAZInT", "DTFUJBvAABBoGxSjUshhIclp2/8g0CVSzIcmsEGgTBuAYInS", "YwAywFCL4AMDAOmBMC/Rgv8ADqBkaFpV", "0ZgDOCMQAwYDrBYLRgv8ADqBj4FpV",
  "BpwEacBrG4pDCQpLTt/5A2ARBvOJRuWQwkKS0+3/ksXKGAHHsAJgv8ADqBjUolU", "NUM4JBusbikMJCktPv/HroAgABCoFY3FIYSFJadv/IHQCpwiAEiFwQA4+gBMG4v8ADqBi4onT", "oUJQOUDuBQyaAACc1pR4ADqBi3Ep1", "24Lg5AWNxSGEhSWnb/yCEAiDecijcshhIUlp9v/JULlDADkCAFR4ADqBiUolU"]

private def bank56 : Array String := #[
  "N1hFgABPE4JBusbikMJCktPv/HsYAgABDYFY3FIYSFJadv/IIwCpwiAEuEwbiAAaBhZInT", "BEEaTWNxSGEhSWn7f+TmFJrG4pDCQpLT9v/JzyAsbikMJCktO3/kEoBEG9JlG5ZDCQpLT7f+SEFyhgByFACooAAaBh0olV", "DQAAE0QAAE2GEWAAE2E4JBusbikMJCktPv/Hs4AgABD4FY3FIYSFJadv/IJwCpwiAEjBcEAOQ4ATBuoAAaBhZonU", "3WlUJBusbikMJCktPv/HtIAgABAEBWNxSGEhSWnb/yCkAqcIgBJQXBADkSAEwb6Bg4InT",
  "fBmHhyDeCyJUUZhIcxp//8hTAIAAQDAbU4IgBOVOEQAk4LggByLACYN/BYhgABiZonV", "N2DsPQxBvBZEuKMwkKY0//+QqgEAACUguUMAORoAWG4hYhgABiYolU", "N+DMPDkG8FkSoozCQ5jT//5CuAQAAgOAqcEQAnipwiAErBcEAOR4ATBvYhgABh1InT", "FgdsMeh2HcQ3SxvpI0ceLB5j1Fp1",
  "NgwAAE0RgsPRBvBZEuKMwkKY0//+QtgFTkQAgWAgAAJsIAAEvBcoYAckwAsN9JGhgABiZolV", "b4anBEAJ4mHHIN4LIlRRmEhzGn//yF0AgABA0BU4IgBOhU4RACQQLggByVACYN5GhgABh1InU", "BvhkphxiDeCyJcUZhIUxp//8hfAKnIgBA8B5QAAJDAuUMAOS4AWG+hgABhXIlT", "UdBg0HYg3gsiXFGYSFMaf//IYQCpyIAQRAQAAExBAAAkUC5QwA5MgBYbyEhgABh6IlV",
  "bR0GDQYg3gsiXFGYSFMaf//IYwCpyIAQTAQAAEzBAAAkcC5QwA5NgBYbyEhgABh3IlU", "Fx4B2pwIgBSTDSwAxBvBZEuKMwkKY0//+QygFTkQAgqAgAAJqCAABJIFyhgBydACw3cEEBgABiXIlV", "GgAAJkJYCpYCwKcCIAURlFgAPfwBEEBgABh5Lo0", "BSQAAE2EsAAAApiWAsCnAiAFMXCkWAA+BAFwwBgABh6Lo1",
  "1UAABOhOAlOBwoaAwBgABhVqo0", "14OXcBgolwaeLxgPgAsRgABg1poT", "XAoaBwUZwOFGAAAnOhJ8gAABh1koV", "a8G4DFCbAACaLF8gAABhYpp0",
  "EgAAAUmETAACk9BlCbAACeOUgAABg6Jp1", "Bsgr0GUJsAAJkOUgAABg4Jp0", "bCLAACbCyqcEQAmcDIHCoAWkkz", "NzAU4RACXQIAAQogHoWGBuATEiy",
  "N8AAAhWAiDcAAPkwBU5EAIVgPAAAQpgFhuAYGlx", "BohaCiDcAAPlQBIqgVhuAVGlw", "agcDAGx5cEUFa065cKy0CEjBm3Np1", "aAwBmG4rDCQp7T/+MDMAFjIbuK8wkKY0//jAzABRwD065cKy0CEjBmUolU",
  "GmGorDCQ57T/+MDUAFwMCgcEAOXYATBu65cKy0CEjBl4InT", "CgPYFgmDYKwvHLLlwrLRYDBl5Jp1", "BpgBgGxuKwwkKe0//jA5ABzIbuK8wkKY0//jA5ABVAwAAE0XKGAHL8ALDczrlwrLRYDBl0FlU", "N7AWDMCWAAAIUOrrlwrLRYDBlSkkz"]

private def bank57 : Array String := #[
  "axuG0HKFRIADBhYLoy", "BgGAawZgSwAABAQaMABgfgAmSV5YAIBjVkk1", "DRUA3qAPNxWGEhT2n/8YIIAKZDdxXmEhTGn/8YIIALE5QwA5jgBYbyV5YAIBi0olU", "b0E4BWCW9p6vGCGAD0BDcAAPqQBIV5YAIBiUmlz",
  "BqwZgME9pynGCKACsAQN8GBvYAIBhTEiy", "FwPgLAXAjgvDObOmgABjZFp1", "G/ArAXwAABCwQAAJI0ObOmgABi5Ek0", "KcA6cA8cA8wHFYYSFPaf/xglgA5gBA3cV5hIUxp//GCWAC5QwA5ogBUc1w4AKBjUFlV",
  "bQHtAYwMbisMJCntP/4wTQAcyG7ivMJCmNP/4wTQAWGG6jmuJAJkBj1olV", "BXgHXgHngHmAmAVglvaerxgngA5gBA3AAD7UAdUc1wYAkBjTFl1", "BmgHmgGsGYDBPacpxgogArAEDfdQAAJKCMDdRzXGgABizEi1", "3YFgmDYKwvGVzXGgABiZppU",
  "3wcLDwuLTXGgABh0kpT", "BrhsE4AABBIExbFAAYK4AOgABg1Eky", "BqhZB0GgABg3uoR", "0F2xlYJb2nq8YLYAJDcAAPwQBYmG4gAMEjBiaGl1",
  "PgMMwwAARRUVhhIc9p//GC6ACIN1FeYSHMaf/xgugAuBhrggBzjACYN/KAAEjBiZonV", "BoQXbGVglvaerxgvgA0ENwAA/FAGYbqAAEjBh1Gl0", "axsYAAIkKisMJDntP/4wYQARBuorzCQ5jT/+MGEAGhhwQA5zgBMG8jBhUFnT", "BYGDGxqcRACLC4rDCQp7T/+MGMAEhu4rzCQpjT/+MGMAHgAABOZyhgBzpACw3UGoAADBiXIlV",
  "zAzATAjAYpg1iQoAADBh6Jp1", "G7BsCwTBlYYoAADBhVpp0", "asCwZgSnBEAJkIAAQ2BJTBgykkz", "CGeanEQAiYLisMJCntP/4wawASG7ivMJCmNP/4wawAWBCcoYAc8QAsN/C8AAIBiXIlV",
  "Ng2BYJg2sFOAiAFZmAIAmiI8AAIBh6Fp1", "b0HQTgFYJb2nq8YN4AJBDcAAP1QBI8AAIBhUml0", "asCwZgME9pynGDiADgQN8GBuIBgzEiz", "WDGx3AVglvaerxg5gAkNwAA/ZAEAABOcYbyLAByABiXGl1",
  "MNQNQAAAR0FRWGEhz2n/8YOoAIg3UV5hIcxp//GDqADtC1FMhwTWCdDI8ASABh0onV", "N2DYFgmBKwy8ASABhVpp0", "GrAsGYEAAECwElEUABg8gAyABg3Ekz", "IAgXApgCAJzMCAIGgMwBAE2FTphGAJzMAQBMwZkAMHsAHzwAABhUkp1"]

private def bank58 : Array String := #[
  "GwbAsEwZWGTpgAAKyIajAR1oABkZpqV", "bBsCwTBlYbiqijAR1oABj6Jp1", "asCwZgQAACZCAAEEwEAABMQVOCIATIQAAE5BAAYQIAKjAR1oABjZkk0", "1wcNgmUAAIKgJi2KAAwgwATAR1oABi1Ekz",
  "DQAARaBMFOIgBFoG4Lg2AR1oABiYvoS", "14VjQ0PAR1oABiXqoR", "aorDCQ57T/+MIkAErBLe09XjCJABcVhhIU9p//GESAD4ME9pynGESADoABg2snw", "MCmAMpgD1AI54LgWosDIdFPcIOgIgxxhIABi4Oo1",
  "DRsAxsA2KgAACCIQFBrGosTCQ6DTt/5BExxhIABiWLn0", "MDBwEG8kB84B1A4IAdFQAmDdQZ6xIABi4InV", "rArAzAAAAKIqLEwkOg0//jCRABz2YJgljUWJhIdBp2/8hGAqDLBIABiaQo1", "24Lg2DVRYmEh0Gn/8YSYAKdhYSxqLEwkOg07f+QlATLBIABh4Ko0",
  "0GA6YMwAAAhOA8fHwAAwlQAbBIABhZEkz", "BoYHWGwAABCkBIyAAGEuADIABg1Eky", "DgPPM8D4xBvMTggB0fACYN5DDCQBUjBj4InV", "1NPYIwNRYmEh0Gn/8YTYANwWFhLGosTCQ6DTt/5C0BM0ABUjBi4Lo0",
  "ZmGYYyuEuDT1XjpGAEAACWNBDcAAPAYAQAACkzDexhgAEjBi4ml1", "24LgVASQo1LiYSHQafb/yRCqAQ3XGDijMJCmNP//HgUAKphgAEjBiUolU", "JcA5cA1gmBw1grDJGaAADBiVpqV", "NcNw8wKYMwAAAhqAqmaAADBhykk0",
  "BLgHLgHmANwoNPFOOlYAZgzACBvgwN9GeAAIBiTEi1", "NuC4GgGVwlwaeq8dLQAgAASEFoCG4AAeDQAkGeAAIBh0ml0", "FwJp7AkhRqXEwkOg05t/5TFRYmEh0Gn/8YVIAKSFGpcTCQ6DTm3/lJsLCWNRYmEh0Gnb/yHYDIwQAABh4Lo1", "DaOj2CsNgAACHoCqSgAMKsAEwQAABhVEk0",
  "DZgmAAAIFAgAAScFJCjUuJhIdBp9v/JODcFwLGosTCQ6DTt/5AoEQAABg5Mnz", "bYWAAAQOBkXQ0FjUWJhIdBp2/8gcCAWKny", "BsIAAgkCMrhLg09V46bgBhuFBp4px03ADACAIAwCAXNoR", "Gd4HeBgAAjKisMhz/cGFmACIN5LjBRRmEhzGn//yECALE4IAdOQAmDcRQMKBUjBj6InV",
  "Bud4GAACKKisMhz/cGFqACIN5LjBRRmEhzGn//yEGALE4IAdOwAmDcRQMKBUjBj4onU", "BhpgaYGMsRLg05VeQeBY9gAPDoAZ0S+UYOaz/kAVrcAEhvKMCjEtjT3V5CFAEAAApMw3talAxYEjBkaGl1", "HguAuBLAYNBthFAxYEjBj3lp1", "NJA1A1AU4iAEWFxWGQp/uDC7ABoIbyXGDijMJCmNP//kIkAdRFAxYEjBjUolU"]

private def bank59 : Array String := #[
  "G2FgorDIc/3BhegAsewAHiMALisMhT/cGF6ADYEjBh2Dnz", "McZgBxmAHIwB0gABHhy4KKMGwCQEjBjXJqV", "GyMAcjAGAACIgiDeS4wUUZhIcxp//8hHgCcBgeA4IAdRwAmDczQCQEjBi6InV", "bJgHJgGAACJgiDeS4wUUZhIcxp//8hIgCoMJA4IAdSQAmDfQCQEjBiZonU",
  "DPM8DPAwAARUEQbyXGCijMJDmNP//kJMAWJwQA6lgBMG6ggABUjBi3onV", "DIMgVAVAU4iAEXBAAAKI0EN5LjBxRmEhTGn//yEqAOqOAAEjBiUolV", "DZgmDYAAAgCA2GtwXAAAAnQuAAEjBh5sn0", "2wsPAAAIBgPGhocsjBhWKnz",
  "GgaAwo4mCjjS/AFADBi5pqV", "WCYJg0AAAgOA2GhcG6WoAADBiZsn1", "BqYCYEYDEwUMWoAADBh3pp0", "CwMC4DLgNTiIARGBcMhvJcYOKMwkKY0//+QoQB4AAATIZyhgB1ZACw3UGoAADBiXIlV",
  "mAmBGAAAAURYpg1iQoAADBh6Jp1", "asCwTBrlYYoAADBhVpp0", "bmBmBTApwRACfCAAEFYB5TBgykkz", "KA7MA7MAwAARWBUBBvJcYKKMwkOY0//+QqQBYucEAOsIATBu4BwDaBiaInV",
  "DQoDswDswDAABFoFQEG8lxgoozCQ5jT//5CrAFicEAOsYATBu4BwDaBiVInU", "DANQqYA6mAMAAEXgRBvJcYKKMwkOY0//+QrQBYU4EQApM4IAdZQAmDfRwAqAIBi1InV", "uTAOTAMAAEYgVOAiAFZEG8lxgoozCQ5jT//5CvAFhTgRACiM4IAdZwAmDcyXAOAIBi1InV", "F7JgHJgGpxEAIzAqkN5LjBxRmEhTGn//yFiALAAABTGcoYAdaQAsN9HAOAIBiXIlV",
  "G5gZgUwKcCIAUIQAAg3AJKAAw5QAXAOAIBh1kk0", "BFAN4AAARuBOCS4wUUZhIcxp//8hagCYGE4IAdbQAmDcQLQADaBi5InV", "BIbGRgAArIAAI5AqAg3kuMFFGYSHMaf//IW4AsMTggB1vACYNxHgADaBiaInV", "TATAjAiCimCjz08AAIBi6Fp1",
  "1MBMCMA0BioEAAUIWD08AAIBiVpqV", "G5gZgUwKcBEAK4gABCCAdQAGHeACI8AAIBh1kk1", "1oGgOClIIbyjAoxLY091eQvwBI8AAIBhUml0", "bmBmBTBgQN8GBuIBgzEiz",
  "EFhYTAlYZOaA0ZgKBjXpp1", "YFQFQAAARHARwBBvJcYKKMwkOY0//+QxQB2haimQ4JrBPwXPABgKBiUonV", "DcTATAU4iAESQFIKAgbyXGDijMJCmNP//kMcAVuKZCgmsE8fABgKBh0FlU", "Bi2A7YDU4iAESwFQshvJcYOKMwkKY0//+QyQBoAAAKStxTIUE1gmQsN78ASABh6IlV"]

private def bank60 : Array String := #[
  "CLAsEwalYZa8ASABh1pp1", "3MDMCmAIG+agAAJnAjA38ASABhTEi0", "G5gZgUwAABCmAeVIUABiAgAyABg3Ekz", "LguC9gRwsLCoUEJAKgKBjYNpV",
  "DQNBGRgAArOnASAQ3lGBRiWxp7q8hpgCAAAmYLDdSwAKgKBi3Gl1", "OADgJQAAiuAlgJcmnq8Yg4AMlOogBFcBoCk05TjEHABkBAELIBUtoAABh4NpV", "uC4Ng1HCwsIhSwICgKBi4wpV", "wDBGRgAArOgAAi2AnAIN5LjBRRmEhzGn//yGyAOoAACbCYN1NACgKBiVInV",
  "wMAgCAAAEXQEQbyXGCijMJDmNP//kNsAdAAAToXBADsmAEwbqCACAKBiVonV", "BQUEwEwFOIgBF8B1UIG8lxg4ozCQpjT//5DdAFyhgB2VACoYAAKBh0FlV", "tAtAsFqLAyHRT3CGMAlguIUYQxgFbiwMhUU9whjAMSAGIiACoIHAABh4Do1", "BgGA4JLjBxRmEhTGn//yHCAJCnBEAJmCq5QwA7MgBYbqG2RgAkBjZIlV",
  "MDDVOIgBGUBUJQMhvJcYOKMwkKY0//+Q4wBU4IgBNQdXKGAHZsALDdQzhgAkBi1olV", "C4Lg3YBFcLCwoyMAAFcVLBgAkBiYKpV", "LguDYNjIwAAVMFwU4CIAVmwsIlU8AAkBh5Qo1", "ZgZgUwKcBEAK0IQN9pQAAEwwEYG6kgAABhTEi1",
  "BuYGYFMAAACeggABDeAQAAE1gVOCIAT0EAABMUBAAYjoAMgAABg5kk0", "G7BsFYeKAAEOIBaFHBQAGI+ACAVEkz", "GgAAjiAwgACBkAuCnEQAjiA1ACAIcwCAYtoS", "bmCwgACBsA0VACAIdQCAWqoR",
  "GnQKINyG5DfuBZBuAWHmw", "DwBmHfhiDcygDMMAAPRoAaNjXFWYSFJgf/8drQAhgbDdyg+MXD0K0aBmTEl1", "BowZTAGINxwGO43KGAHa8AKg+MXD0K0aBl0olU", "GygLi4pDCQpMD3/x6RADAwHcA+MXD0K0aBlXNoz",
  "sCwJgKBcBijBDTQ+MTj0K0aBmYvqV", "DSgI4AyJcKMD5TjtqAFcAAABNHUDQ+MTj0K0aBl3Fo0", "Bh1gdiDd4MwAAD0uAFQY1xVmEhSYH//HbcALDfTQ+NTD0K0aBmYml1", "BgjAXSLikMJCkwP//HpkAMWAYAACZDmBrAAABRHNND45D0K0aBl6Oo1",
  "0wmAYI4DAAATYdgzVND45D0K0aBlXLo0", "BtKoLY1xSGEhSYH//j06AEQcVphIUmB//GJuACjINsACBgj45D0K0aBk4Mmz", "Deg+KoOwo5D0K0aBj2Fny", "oOa2NcUhhIUmB///JS4SHNbGuKQwkKTA///kpHNbGuKQwkKTA7//kpeOa2NcUhhIUmB///JSYAAB6hACxrirMJCkwP/+O4IAZhvoTQzeHFaBk1Gl0"]

private def bank61 : Array String := #[
  "2GA4YDUFsa4pDCQpMD//x6jACIOK0wkKTA//jE9ABRkG2ABCQRFMAFaBi4Mmz", "BILikAN85DitjXFIYSFJgf//8ojYxrlCTA+047igBGBu5YTwAaBizEi1", "DUxBuFAfAwAAB6nACAAAmixrirMJCkwP/+O44AZhvYTwAaBiYml0", "EwawRgcYGoLY1xSGEhSYH//j1SAG3FaYSFJgf/xihgAoyDbAAh4Kg2EWQAaBj4Mm1",
  "DYyYAAKIqiDcKA+BgAAD1WAEAABMhmG42EWQAaBjZml0", "HBqAZqAdcaMAAFMXCkAABSQg5ywi6LAaBj1jqV", "BRGMmAAChCAAAUIRBvvAwAAB6vACAAAnQsa4qzCQpMD//jueAGYbuWEWQAaBjaGl1", "brGTAABRhZRBuQYAAB6xACAAAnwsa4qzCQpMD//juiAGYb2EWQAaBi3ml0",
  "DRBvyBRCK5QwA7pgBEWQAaBiUolT", "GyDc4Fsa4pDCQpMD//x61ADODDiuCAHdUAJg3WQAaBh4onS", "NkG6gtjXFIYSFJgf/+PW4AajHBADuuAEwb6Bg0FnR", "EwaFAGYoAYg3sNwmAAARmK5ZkKJrBGWG/gQ2AAIBi3olV",
  "GvgTAorTCQ6UD/+MVUAGMLgwQ2AAIBiXNpU", "IgsIAAApMwpwIgBSdBDWAAIBh6NpV", "2ILCVmNBDWAAIBh2qpU", "G5gJBjGlIJaYHdXj2CAHBgb2AAIBhTEiz",
  "1YFAQECtEtMD1eMV0AFjSkEtMDurx7DACyDbAAhkCIBg4Mmy", "0Qb8gUAAB7FADQIBg0mlx", "DYHQSGhAwHGADAflrUUHFABj2Fn1", "bsCwZ4BlgXBngHGTAAeyQA2tRQ0ABi4rpU",
  "PCiAABSfBwzQDOCoMaASwhQ0ABi1qqV", "BpwKxQHUAAAezQAxQGAACJDUDDewhQ0ABiYml0", "BtwKE4HcE4HMg2wAICgIhQ0ABh4Mmz", "oD6CwcPMcOoBCzwiRIABi3kp1",
  "2YIwO4LCMDUEgzwiRIABiYtpU", "bUCQawJBsewAHtUAIiRIABh2Lnz", "HwXBcAAACZC5gHWDmAcMDfTx6GAABizEi1", "DfC3A5iYOBDx6GAABiXqp0",
  "EFgUQAAKTbgZgxMHCipEGAABi3qqV", "PnEAAURpPAAAojcHMQABMhuDpiAAJ8KiyEGAABi3sp1", "NgpPAAApjbgesbgcwcKqeEGAABiaPp1", "GkswHBwAACdCcHAAAJmDeEGAABh5sn0"]

private def bank62 : Array String := #[
  "BtgodyqHKLOAABg5Mnz", "GYHmBjB0eOKyJcVhhIU2B///k5sswRwABABh6Mn1", "Ddg9gzDkkRwABABhXMn0", "M82JBulgGpwIgBSaFSRS2mQ5j/cIzA5qcRACMwJVLMhwJrBSTBvdqAB4YBi0FnV",
  "CwDCwD0GGM69nKAB4YBiXqqV", "G9B0BgwR6gAAjcCVyzIUCawUxYbqAB4YBh1olU", "Hh4VA4J0J5ARJQADABh1pqV", "3UDUAAABPhEG6nAiAFEQAA94gBVyBQADABhWml0",
  "bBMGYHKGYHxOG5oAABiZsn1", "G5gUgcYUgdwG5oAABh4tpU", "+AAAApNhsHbBxFJZoAABh2Ln1", "BrCsoHcEoGwoZZoAABhYrp0",
  "GYGYEqYAAFJUVphIdSB//GMqADGFwYOpAAABh3NqV", "2DYJUwAAKI2zGgmpAAABhWqqV", "DZTwAAKY6qCnAiAFJB5ZFkZBtgAQ1AZAAABg4Mm0", "bbgMZ4rEAZJoz",
  "Bt0GJkAVpoy", "1QU4iAETwGBBTwVAAGM+ACAYEkx", "CUI2ABD0BWosDIdFPcIG8AJYLiFGEDeAFbiwMhUU9wgbwAxAQBGdsxgABiYDoy", "Bg4rTCQqcD/+MaMAG4KNAM0DkWRJ+s4ABkWqp1",
  "uHAOmNpwDjgM4OTxJ+s4ABj3Np1", "DWETUCkHFYZCn+4MacAHxJ+s4ABjWKn0", "BmBKcCIAUnMAAAApIoG4TyeJPxgABj6Mn1", "bPSQc1MaV0hLjA//15RGYekg5saWQlxgf7q8ojoaCSeJPxgABjZNp1",
  "N2CU4EQApjbBrReJPxgABi2Jn0", "aVolxgerxjXgAqBBCSiwTYHZTj4qAFkG2ABAWAZPxgABiYMmz", "NcGNK4S4wP1eODcAErRLjA9XjGxABY1xVmEhUYH//HBuACkQEARMERZPxgABiYLoy", "GAMlAOmDg70Lk8HPlJADBkXNp1",
  "KgHYBsAYMBgAAi4OwXGgAMbUAGTwc+U0ABj1Ek1", "NcIwNQIwJDwc+U0ABjWFn0", "CYNUDnpIOZWNUuRhIdGB///ykzF4Hd4Hrwc+lIABj2kp1", "bYDYBhgYAAI6DsESBpBkAAMbsAHwc+lIABjXkk0"]

private def bank63 : Array String := #[
  "WE9JBzKxqlyMJDowP//+UxmHpIOZWNUuRhIdGB///yk3cGgjmDgoABi5Np1", "GYFmBAAAFEXDQAAChDCOYaAABiaMn1", "BuwWwWtDLOYaAABh2Jn0", "BqitMJDowP/4xwwAVAhcouKwwkKbA//8fKQAojINsACB8A6AABg4Mmz",
  "aoKK0wkOjA//jHFABUWY1wowPlOOEsAGICAInAlC6AABg4Ooy", "ODzAzAgAARSBcGKYLADRoDBiSkk1", "FD2DYIAAEVgaMrDQAGOSADYAaBABh1kk1", "G5gZgViYorDIc/3BjlgA6BABhXMn0",
  "0JMA5MAwAAJaCQ3iOUXFWYSFNgf/8cKYAIAAfMwA0CDDdQAGBABhzFl1", "BmBmBAAAFEbNzJAABABhaMn1", "Ddg2C1kRBABg2Jn0", "GwbBAAAjUCR1gRoAAx0wAZDABhaEk1",
  "DYNgkko3DABg6Mn1", "Ddg2CSSjDABg2Fn0", "KAQAAASSBIbhAAAAUkAAPn4AUkA9cA5IDYbuMgA0ABiZml1", "DYNgqLEDvZxcAAABh2Ln1",
  "lNgAAVnaQAASkGMLguDBcAAABhXNqV", "NjBTgIgBWbguDJcAAABhZNqV", "CU2AABWdlZjQ0EcAAABg2qqV", "2UFOBEAKGDSmKiMg2wAIPwCAYMm0",
  "0wAAAkECwAABKoFThEAJBA1EBAERwEAACQoCAZQoz", "DWBhcuFqICAIkgI4KAYKoy", "0QbthQAEIoBIbkNywWQbwAgCC3ACAWnoR", "CUI2ABCOAVqLAyHRT3CC5AC2KgAIyWC4hRhBcgBW4sDIVFPcILkAMSAGPWADdgABhYDoy",
  "OZElkJcYH3V5FEolxgeLxj2gAjIkshLjA86vIokDaRJZCXGB91eRRGwiSyEuMD7q8iiRKJBJgdlOPqYASDSWQlxge6vISQDZ3KJNA1j4Ekz", "DXAiSuEuMD9Xjh1ABcGxUABHEiXFWYSFRgf/8cOoAJRLjA8XjHvABVs5gABh4Loy", "LcUyFBNYJoqCg2KgAIkOqKYSHRgffxj4gAkS4UYHynHDuADqI5gABh4Ooy", "YNsDbA6wCDnKJWCW2B+6vJI0wHgoG0c1yi4pDCQpMD//+SnQBxDfFaBj2Lm1",
  "Gi4Bi4BgAASRSBvGBuDBzXKLikMJCkwP//5LEwcEAOHsAFxDfFaBjUFnU", "HB7WDkucXFIYSFJgf//8pL2sHNcouKQwkKTA///5SQAAJYpA3JAJAYOa5RcUhhIUmB///JENDggBw+gAuAOIaFaBjUFnV", "DdwNwAAAJMLXhQAFEVWDmuUXFIYSFJgf//yRDKLirMJCkwP/+OH8AGYbuIaFaBi1Gl0", "wGEGAAASoRBvMgGRMgGwc1yi4pDCQpMD//+SYZRcVZhIUmB//xxAgAzDdRwHUAaBi1Gl1"]

private def bank64 : Array String := #[
  "NAAAlQjgDgMHNcouKQwkKTA///kuFhVwQA4gwATBv4HgFaBiZonU", "CkyngAAUkAACXCINygKBg5rlFxSGEhSYH//8kIOAAAFMXBADiFABMG/gFaBh6InV", "GqgAASEEQblAUDBzXKLikMJCkwP//5IwcJXBADiHABMG/gFaBh5InU", "9rBzXKLikMJCkwO///KkPwfAAABJQRBvwwc1yi4pDCQpMD//+SMHZRcVZhIUmB//xxEgA0rAaBh3ml0",
  "9rBzXKLikMJCkwP//+Ul7WDkucXFIYSFJgf//8pIAAElBEG6goMHNcouKQwkKTA///knBox7WDmuUXFIYSFJgf//8oi4IAcRYAJg3UAaBhaInV", "BoQBAAABKQRBuqQwc1yi4pDCQpMD//+ScHWUXFWYSFJgf/8cRoAMw3UAaBhWml0", "zAzAKsBBBPQUgxIMGBv4AIAIBhzEi1", "b4eAg35Ao5AawcovIJMD+ynJ+DQIAIBhUml0",
  "sJwAAS0GwSQcXtKwS5wP7q8mEDOAACXgzU6RACWgxmVeCCCYQKSDLMS4wPwq8mEC4wBgABh4wp1", "N2Aj2CcCOwkkGWYlxgfhV5MYEVgBgABh5Rp1", "SmwAAKzt0GdAmVgBgABhVpqV", "BsoKcCIAUoVAlpUAAZCYAJgABg4Ek0",
  "NMAAAJFAmCSDk9pWCXGB/dXk0gQAAJHAqcIgBIoGKsBBBNIEAACSwJgABg5Qoz", "BrBwrDYqAAi8CkLTQpgABg4Koy", "LIS4wPV4yGQATDDCjUkkyWQhNoHKci0EuMDurx9/ADIAgCUygAAk8CYJg2OAABjZwpV", "aWQlxgerxkNgAuE5FcJcYH6vHFCAC4JIOT2lYJcYH91eTeBnJxVmEhUYH//HFCACkowEASRAAAlECJg2OAABi4Lo0",
  "DSyEuMD1eMh0AFhGEkHF7SsEuUD+6vJxApSAIAljKAACUwI2OAABh4FpT", "KLIwkOjA//jIfABMDCjVpI4sjIUyf7hOYGMsAAE5XOSi0MJDowP//H4UANSAIAkQygAAlUCYJgqaAABjZwpV", "aosjCQ6MD/+MiEAFQUEkHJ7SsEuMD+6vJ1AgAAJo05OFGB8pxxTgAyjAQBJhAAAlcCJgqaAABi4Oo0", "aosjCQ6MD/+MiMAFhhJBxe0rBLlA/urydwMZYAAJ41IAgCVDKAACWQIqaAABh4KpT",
  "NgzYJOwsJJBloJcoH4VeTyBMC4wAABiZKqV", "cFOAiAFZcE2oEkWK5wUYSEExIwAABh4rp1", "BqBqAm1QJJaixMh05PcJGDp4wAABh4up1", "DYN2CVsLCSQZZiXGB+FXk/gdAwAABhYqp1",
  "aYRlgAAmwmCSDi9pWCXKB/dXkwQGMsAAExBjJTsiAE2GiKUDlOMi0AGQBAEnBSQZZCXGB+FXkwQEwAABg4wpU", "NMKUwSQcntKwS4wP7q8mGAmKpwRACdDSFGBynGReADKMBAEpBSQZYiXKB+FXkwwEwAABg5Qoz", "JywAAAnwsJIOT2lYJcYH91eTFAQAAE1BU4IgBPhqUYCAJWCAABIcBcMEwAABiZwo1", "BoAACaLEZYAAJiCwkg4vaVglygf3V5McBjLAABNwYyU7IgBMQaQBAEtBlAABIkBEwAABhYFpU",
  "BurBisJIOT2lYJcYH91eTJAZFqUYCAJeCAABIsBEwAABhYKoz", "DWvUABE8BIbgAAieAthQAEBMASG5DcIWQbwAgCEFACAYnoS", "Na9QAEUQEhuiCthQAEBUASG5DcQbwAgCEHACAUnoR", "DWvoACAuAJC8XAUheQvhIBRBeARAjw"]

private def bank65 : Array String := #[
  "bmjALjCAGR6AC6T8n780qnBH2jmP", "0wYbmKAKQnMG7C/8n780qnBGVBkO", "DUYbsIAZIIAP780qnBE1jmN", "NYbsN5DAFYX2Df80qnBDyChs",
  "NABR6QAJCdhuKtV5iyhjL", "aQnPWAFYbsL9V5h0hkK", "BgzgGzgHYSHNBsMZYAAUYBh5un1", "NWgMtAMtAMYKAgb0g3sODAAUYBh1HmU",
  "HrAH6wBmGYwCDcAAApMIN7tkAAYBh6HmV", "N9YA/WAMwzGAQbqwg3tkAAYBhzkmU", "CBgDgYA5wGKkAABSbckAAYBiVEqV", "rAZWAZWAbQMVbSAAAoiYkAAYBh1qqV",
  "Buo0ANADAGAyyg3YkAAYBhVnlU", "NGDGDrBuSAaAYBgyChz", "nAacBvwGx5ZxDchvCHwagAiAChiaMp1", "GnsAZ7AGYDBIN1MAoATRY6QbscKAC4ABh5nmU",
  "Gn4Bn4BsGAg3UwCgBPGEG+EC4ABhVHmT", "0G0GkDFMMUZpYBIABh5vqV", "ayAyBYPBvBsMBBYBIABhXjp0", "aWAWBsCmAUAJ46/BxIABg3Lnz",
  "MgMoCgsFDAAATlkDYYCAwOgAABh3Mn1", "DSwCwNgmIAAmjuA4XAOgAABhWLp0", "4Dg8JiAAJ4gAAFJUwBQApPQUaGgAABg6Lp1", "04Dg8JiAAJkKvQUaGgAABg1qp0",
  "G+Hh6AyuDdTAKAE3BcWhwb9AAXClz", "bYJgX4EAYpoS", "bwsECAAVJoR", "GrAiwIASkkw",
  "Cw7DqCi8JhjHFBk8mqVFgIBmZyqV", "0Q9A9A6BjcDYEFBk8mqVFgIBl5Kp0", "NOgDoCsBQUBk8mqVFgIBlYjpT", "geAeA2AcDDE4AAE5Uk8mqVFgIBlaRp1"]

private def bank66 : Array String := #[
  "aIHgHgNgHAwxOAABNFQGAABhYlp0", "bq7AOwHYFGAABg1poz", "XC4C4BYHwTCEGBDwCQBiYrqV", "NIVgFYD8C4AAAE0RDwCQBh2Lo0",
  "OBOA04DDAUG4AABSTCUG7FIISAABh5nlV", "aIMgMgBgSDcwVkG7EISAABhYnmU", "bQ0G0GMFDdiob5SAABg2HlT", "CFwFwCwPgQQRggxQAABhaRp1",
  "DSFwFwCwPgQQRgxQAABhYkp0", "arAKwH4Eo4ABDQdVMAoATxEVQAABg5Loz", "B4B4AAACc0gUgaGgposAABhyDpV", "B7YAftgBqYBQAmwvcAdGMFDdiob5KOLYAABiWHlV",
  "B4B4AAACeL4BgACs6WAqppYAABh2DpV", "PAPAAAATISwNUwAoAVnVRwQAABh3jpV", "EgSAAABNhfAMAAVnTgVJVJAAABhVDpV", "BoAACdCrAKwH4E44ABBIEAABMwVMAoATMEAABPQZAAABg5ro0",
  "byrgLgAgaCi+KAVqoz", "2cCcCwbqCgASChy", "DQIACAAACDwKIAUilx", "waoGYMbGMFDfJF6L6G+MGBcIEALChj2HlV",
  "G3ArAKwC4G4FgwLhAgAIBi2Lp0", "XArAKwC4FJ4ABCoEAAApKmAKAFJsGFDhAgAIBi6Lp1", "G6C4C4DQdArxjhAgAIBiVqp0", "DbQLQAAAhkC4NyCAAARYRAgAIBh4ilz",
  "DQ8MMw1g+gQgQlKSJQgAIBj5Dp1", "BvDGh6GYUNyKhviKSJQgAIBjVnlU", "BqwawfoERayJQgAIBi4spT", "EABAHAIThKKWUYFYLUBk3Fn1",
  "D+A/gCwPCc/AAIBgMopZSiwLUBkXNn1", "bAbALAmDU4DGBOA5gVsFFLKEALUBj4On1", "DYNgAAATITQM0DGAIG9IN7DhRSypAFCIBkVHmV", "sLAwdAdAGDQb6oN2FFLK8ACIBj1nlV"]

private def bank67 : Array String := #[
  "DwtAtAAACBYC4N1MAKAFZ0AAEdB1UEQOAABiYil1", "NrArA7AmAAABPhxTAKAE+HAAAE1BEQOAABh5xpU", "G3BcHwWAiojiuAABg4qpT", "BYGWBtBrBrB0INxBvMJYAAVvihi3MqV",
  "NaDaDGDQ9DDACBvELyF8g3oVvihiVHmU", "sGsHoWHYbQVQ3obzGgABvihiVqqV", "GmgGgDA6A6AGBoN1ZF6L1Bvvihh1nlU", "BYWHwMIiYR4OABBhaOoV",
  "G2Fh8DCImEOABBhXDoU", "CNMAAE+F2AdgH0GAAKTR+AAABhVpqV", "sAsDYGwGwH0GAAKInga+AOgAAUBh2LqV", "4Dg8HgeB9BgACmKQarEGgAAUBhVqqV",
  "b4eAAACagvgMAAUISUAAIRgKmAKAFKGlUBgxil0", "YMYO4DDMN9BgACjCIISiE4AAkCBh2LqV", "LAFgVgKwCsA+gwABShcNlsGBkGgCwBiWLqV", "4BwXAuAuA+gwABTho9peMkGgCwBh1qqV",
  "SmwAAKzpoBoFg3AAAKEOrgACwBhSCh1", "DfDwAAAT8F8BgAChgmKAAELQHwbgAAj8C4N2WwBg2Cl0", "ICAAACYQL4DAAFFBAAAKKCAAELwHhuAAAUlTAFACkgAAiCA8NwAAClCAaCl1", "BogIAAAJjAvgMAAUcFxQAAhiA8N1QAARDAeG/KAVCl0",
  "G/gfgJgRQsAZJoz", "BoIAICwUAVpoy", "asCwISCoASkkx", "BtyC0AXtnQ",
  "bUAWrnP", "Bog34b0N7BuAUEmu", "z4A7CHAPOY4rwuGqeVpBNUBmXpqV", "DbCDgDA4A5gODjDwFw1Tyt6RNUBmXMn0",
  "4goAwKAOwoEAAUmmNCQuGqdR6RNUBmWLqV", "BsFAGBQB2CpDc0CQbpUAuGqdR6RNUBl3HmU", "aBgGMHYYMBzGxp2qdR6RNUBk4wpT", "GjB2GEBh5RWqdR6RNUBk4Koy"]

private def bank68 : Array String := #[
  "bYaaFMCIAYBh1qoR", "1KG4EAtgyCSo7044QVBuYBg1nlQ", "gYA4OANgYNYNoOyjoRTSwCQBi4qp1", "NBQDRQDMGg7DnDpTSwCQBiZOn0",
  "NsDBYNKYTSwCQBh2qoz", "DWLCsEROwCQBhVloS", "aoAABBhWwZBJUd6cdYKg3cHCQBg2HlR", "BgwB4MAYGAYwdh6Bh2URhlhigABi4KqV",
  "GgYBgYBjB2H0ChRlhigABiVqoU", "aMFwedGDFhigABh5Moz", "GmGh0xhigABhWLoy", "BtwZDcoNlkG7hUCgABg3HmR",
  "wMGOAMPANiY4wAARkoNTRTQ4ABi1loV", "BoYGMCwY4HGAAEUaMPDRTQ4ABiZqo0", "GjBmDhlBxgABHGmBBTQ4ABh2Koz", "NRwDIb0SDdwqDQ4ABhXHmS",
  "HgOmGOEjgOw8sNzQSRYABi4LqV", "NsGOANjgDYYYBAAABGh0PQSRYABiVloU", "0OAw4DGDiMPASRYABh3Mnz", "CgMKAzCYgACc0UxoOCKAABh6Mp1",
  "0KAwoDMJiAAJo0UxoOCKAABh3sp0", "aaBqQ3oAABHwZBulQCKAABhXHmT", "BoAAIuDyo3AABEIEAAILArYMgkqO9OO2BUG7g4KAABg4nlS", "bIqNxhQAAg0CtgyCSo7047oGhvRQAXnlR",
  "N+Bw4b/A8KARilw", "ZAZAyCYdA2wOoPLFFLAmANUBj3Fn1", "0WA+wBgLAMIWA1LAmANUBjZxpU", "0cD+AwOBiHA7AmANUBi4kpT",
  "oahlQH3AdoFeDfwbuM0WcBvihkVloV", "G2HYYUByUN4QFsGQSVHenHEgLBmizgNUBjVnlU", "HBIEgmGQOsDUPLDDNAhANUBj3Fn1", "YZhiYBmFYBg4e8AAAFEcMM0GANUBjaLoV"]

private def bank69 : Array String := #[
  "NY2MWA2LgYoyNUEAAYBhVqoU", "NjBYDC4OOlEAAYBhZDoz", "Bsw4MaBGYBgyDoy", "BwMcD+AwOD4ONPJAABhaRp1",
  "0cDHA/gMDg+BPJAABhYrp0", "N4+MwnAuCIPJAABhSDoz", "YGF6HFscTgQxwAA1i5rqV", "aiwBosAfoHwPAPAdCGKAABh4qp0",
  "I4B0gAAKSjgH0DQDQHTg4GKAABh3qqV", "aqNAY0B+gI39AAAAlwrYMgkqO9OOhAVBu4GKAABhYnlU", "iAiBsCbBCEoLA0ABh3Fn1", "MAwKHCgIbcHgoNBYABh3Mn1",
  "LQLQE8AwAACmKeAYAAElBUG7g4KCwK4ABiXnlV", "GAGBOAcE4BhsoLBoABh3Nn1", "SBIGJjdSCW0FBIAABhXKn1", "bx8ZhOAYXBSgAAJqDIAABg5jo0",
  "BpGRsVAxoOLIAABg1Doz", "buAcGN9wPFGRKyhh2IC4NwAAhMCAYCly", "N1ATUAAAIVAhAASChx", "0IKMbhAMiVlDDtQHhvcKAVClw",
  "BohIAWsnP", "jA4wPsDPA7w6sJEFKuFCtUBl4lp1", "BvYH2BngcoAA9GrDJEFKuFCtUBlYspU", "GBhgaYHcHKeAABSZw3DqwsFKuFCtUBlZRp1",
  "0MDDA0wO4NWcNw6sFKuFCtUBk5xpU", "GpgaYHcHGAAPYaMMsFKuFCtUBk5Moz", "GrBrBxgAD6GmEFKuFCtUBkXMoy", "N0PQwAA/hEG61DIJLDvTjgoBkG9CuFCtUBjVHmR",
  "BGBxgbYGeHhRgmaJsq4sNUBmZOp1", "NLAywN2AiplQAeYNWAmaJsq4sNUBl5Ko0", "wGDAcYH2AwsCwUop5sq4sNUBlZRp1", "HgeCwpA6QMAAPcEhuAACJCtQyCSw7044aARBukCgmaDsq4sNUBmTjmV"]

private def bank70 : Array String := #[
  "TpgAAKoqzBzB/gRUyoAPkHaMFDAIgAYBi5Ko1", "0MDDA5g/gwlcHCjAIgAYBiZxpU", "GjBjB2GECUUUIgAYBh4qpT", "DbDsMECKmVAB/g0wIgAYBh1qoy",
  "DQIACAUwoAPCBobmKtgyCSo7044uAVBuYBg1nlR", "CWA5YDGCagGoAAAPGBEG61DIJLDvTjjIBkG6ngEAcCBi1HmV", "BGARgFCcCcBTCgA8oGhvqwKeCQACBiTjlV", "uDuDYgAA84EhupgUAI40a1DIJLDvTjjoBEG/CmAFACsqeAw4ABiYHmV",
  "C4O4NifAMAAVnVMKAD0gUbgAAiQrYMgkqO9OOPgGhvwqp4LAABh2HlV", "GlgFgMXBwxwx4LAABhZxpU", "DTgODNAjCLAABg4lpT", "DfDw6CrAABg1loy",
  "B7AYKAYKAbYFghGWAgACBh6RpV", "b7AYKAbYFghGWAgACBh4vpU", "NMLAwzDAAD6gSG6mBQAioK1DIJLDvTjlYBEG/AgACBhVHmT", "MZgUwBlMAZhzUyoAPuBphJHCQCQBiVqp1",
  "DAYDDMNTCgA/IFG+gAAjIK2DIJKjvTjl4BUG9gAAAmjI4GAABh5nlV", "1gwY2MAAP2BIbqYFACNgrUMgksO9OOYgEQb8KYBQAni4GAABhVHmU", "NYMGNjUwoAP6BRuAACOgrYMgkqO9OOZgGhvwSmAABg2HlT", "BrYDYDFGAABg1poy",
  "RQZQfwWCWMMIISAABhaRpV", "GxQfwWCWMMIISAABhYvpU", "1ioOoNTCgA8UBRvgAAIlArYMgkqO9OOdgGhuoSAABgzjlT", "N/A/A2CMAAeOAksiyAABg2Loy",
  "MDAAACU3B3BgAB5ICQ3UwKAEUgUWoZBJYd6cc/AIg3UAAAiBh6HmV", "0wMAAAJI3BgAB5YCQ3UwKAEVgUWoZBJYd6cdBAIg3UAAAiBh3nmU", "BYWAwFgaoFIAA80BpAABLGmLeAAcCBiXsqV", "aMAwAAASIWoBqAAADzwEQbrUMgksO9OOigGQb+AAcCBh1HmU",
  "0NBQbAbA8KKZUAHogKI5wAACBh1DqV", "GqCgeAeAphQAemA0N1SVwAACBhTjlU", "wwAABLhiCIAAA9UBIbqYFACNQKLUMgksO9OOlgEQbqYAoAUlQAAGBhaHmV", "awwAABIQYgiAAAPXASG6mBQAjcCtQyCSw7046aARBupgCgBRFQAAGBhVHmU"]

private def bank71 : Array String := #[
  "BgYKYCgBIwVMKAD2QGUDAABHIFbBkElR3px08AqDcAAApIAABTGwgCwUUBi3nlV", "BrDAAAElBAAD2wEhupgUAI7A0a1DIJLDvTjqIBEG6mAKAFEVMAUAKEIgCwUUBiYHmU", "YYAAAk4L4KYMoAUlTAFACkgAB7oCQ3UwKAEegVqGQSWHenHUwCIN1MAUAKYqYAoAUYXaAAUUBiVHmV", "NYYUwFACUgvgMAAURVUwoAPfAUbgAAj8CtgyCSo7046qAaG5LS6AAUUBh2HlU",
  "DfwPwNgWAAACVgqYCgBKwQAAJDAgAASmBUUBhZLoz", "0EAEDwcNFKFqFUUBhVqoy", "G/B8Dhw3UwKAERQEUFUUBhRilx", "BgMAHgMAHYMB1dgsCg+AAcCBi5FqV",
  "DcDADwMAOwwOrvhwUEAAcCBiaSp1", "LAsBhcFwKYUAH1gNDfYgUEDgACBiTjlV", "NAYAwGAMMDTAwwMLCEDgACBh5xpU", "aBgGBgGsCMMcTgACBhYupT",
  "CBgDgYA4wMsDrD8JzzwAcCBi4lp1", "DYwOMDLA7wDwDwLzwAcCBiYrpU", "ClAYAwGAMMDmDlPAAApMYbhOeAAcCBiYlp1", "aAwBgMAYYHMGrGGYbheAAcCBh5xpU",
  "nTAABNhogAAmwxpgAAmwjBjB1gUgAD+QHw8IdGigACBi2LqV", "GGAoDCgNQ6QAB/YDtJZwAACBh2EqV", "GgAAJ8KhqGAAH+gIg31WoZBJYd6cdzAMg3RwAACBhVnmU", "aMGMHWAWAIueHhCBg5Loz",
  "aYZh3AcCCAhCBg2Loy", "vg+BwOCYlCpCLQCQBj5RqV", "BphMFwXBOAiKkPgCQBiyDpU", "1w3A9wNTCgA8OAaG62DIJKjvTjvoBUG62DEo4cjIjAgAASxkPgCQBiWHlT",
  "BQLAMPDwuDGKJFSExgABBjyDpV", "a4Lga4GAAHiwCIN1qGQSWHenHAIAyDdwVITKAABi1nmU", "XgWCsBqwHfATUyoAPGgFTXnxkAABj1Dp1", "BUIwGjAZhzUyoAPHgGk6AACiNElJLYMU1H8OTlcbRKKnxkAABj6Kp1",
  "BsmBpgbHNTKgA8iAaToAAKY1KqKnxkAABjYqp1", "BYFgMLguCcDRBRUhkAABiyDpV", "DXBl3A9wNTCgA8qAUbgAAJ8K2DIJKjvTjgsAVBu4AAASUFUhkAABiZnlU", "bR0H0GphQAeXAKNxFWwZBJUd6ccGgDQ3oAAAk4MhkAABh4nlT"]

private def bank72 : Array String := #[
  "BjgFwBhcAamFAB5kAo3WwZBJUd6ccHgDQ3CAAACUgmeCSAABiWHlV", "BgEwBhMAaYGWBtg8DwYZ5YAABh6Lo1", "awFgGFgGsGcHEhIJ5YAABhWLo0", "DbguCcCUAAefAJLYAABg2DpT",
  "D8DmAJAMJANsCYMcEI4AABiZpqV", "DbgbAbAYlCEI4AABh5Jp0", "B6BzAcBwY0EwXBuSk4AABiZlqV", "4dgdgLAWBwYMAAAFEdxww4AABh6Sp1",
  "No+D4HA4CGM1Qw4AABhZFp0", "I0WwYlHw5GToYzWwYlHw5GToQAAE6FYNYMAAPVgEQbrUMgksO9OOIQBkG4gAGBhVnmV", "GQZBq8AvAKYUAHrQCtgxKOHIyJICAABJoFRwAAGBhzklV", "GAYFgcFYDeplQAevAMsFQKGANCQBiXKn1",
  "FwXAAAAUIXwDAAFZ1TCgA9iAaG62DIJKjvTjicAVBuqAABKIFQQACQBh2HlV", "LguAAAAowpqYUAHswDq2DIJKjvTjikAVBvqAABKYFRQCgABh4HlV", "aGgAAAUodfAMAAVlTCgA9qAUbqrYMgkqO9OOKwBobkoAAEqgVLAAABhYnlV", "NMLguCcDAAAE5B5QAAEwgbAAABg5jpU",
  "GsaGhUCWKMKAVDpT", "G6gagIAACK4DsKASChy", "34PgcOG4yJWUMOMwBcG7IKAWClx", "EwTAlgxRaFn2AQkCBjaPp1",
  "bMEwJYMUVn2AQkCBjXjp0", "G7BsHhUX2AQkCBi3Fnz", "EwGTAdQbAwPgYAAnMWArln2AgkCBkaOoV", "DSwMsDwwdN5wACaMcDln2AgkCBj3sp1",
  "GlgZYHhg+BgACeMcFn2AgkCBjXMoU", "Bs4E4D4AA+WATB6mVAB8sA32AgkCBi3Nnz", "B+AOBjgcphQAfNANDf4DD0U+QzwkCBkTjlV", "NjA4wNiwfAwABOhpgU+QzwkCBj3uoU",
  "0FAMFAMAAEVBUFqGQSWHenHI4AyDcaliYcORkVB+QzwkCBjXnmT", "MBgwGUGxYUwWDlnyGAkCBj3rp1", "BsYHGBvgYAAmixYPgYAAmYNMFnyGAkCBjXuoU", "bGBxgerFgotMHyGAkCBi4Onz"]

private def bank73 : Array String := #[
  "D8CHAxwO4FMKAD7IBob/AkDjhASACBizjlV", "RgcYGAAAmiAAAmIOsWAAACcg0wOOsAACBiZun1", "GzBzBgAAJ4vgYAAmYOcPgYAAnYNYOsAACBh3MoU", "GzBzBkqi5xotYCBg3Mnz",
  "EgSBeAXgAAA/CAaTGpYmHw5GTlahiYcORkfQFTAKAE5U0ABoBhzkmV", "BtwXA+A+AphQAfjAKN1qGJhw5GR/AVMCgBE4FbBkElR3pxyyAKg3AAATR0ABoBhZnlU", "CDgBoOAH6AphQAflAKNzYDUwKAEUgZLUEgABiZnlV", "DTgOAAAPzgEAAEVgRgWoZBJYd6ccugDIN1VMAoATIbUEgABh4HmU",
  "FBQAAAKS+AwABSQAA/SASG4AAItAmC1DIJLDvTjl8ARBuAAAUxUwCgBNhvwAABhaHmV", "BqgoKgAB+sAkNwAAReBMFqGQSWHenHMIAiDclUwCgBOhvwAABhXnmU", "KBI4DjgMWArAIxvje0nCAAChi5ro1", "BqmAKAFERgBwDBwDAAD94BIbgAAjMCtQyCSw7045lAEQb4pgFACYgyc4AABh1HmU",
  "pgCgBTFTAFACkjADgGDgGAAH8QCQ3AABGoFahkElh3pxzOAIg3xTAKAEzBdLwAABh1HmV", "0lVGAHAMHANTCgA/mAUbqYFACNwK2DIJKjvTjmkAaG+AAAJqDLwAABhWHlU", "B6B6A0CwERowAAUkgRDwAABh5yqV", "b8HwOBwJGjAABRFDDwAABhZxqV",
  "NjJgAApjrcFwTgKYAoAU4eXwAABgyDp0", "BgoKFh2GphQAf7AKN1MCgBH4FbBkElR3pxziANDdTAFACkggAAJ6Cb3gAABh2HlV", "UFD4PgcDgiNQwoACQBh5lqV", "NEBC4LgnAnAAH/wDqoACQBhWDp0",
  "hwBocAYIAAAeAgCQ3AABEUBAAAKStQyCSw70453AGQbqYBQAmMCJICgABh5nmV", "DXBwUwoAPAwBVUwKAERwFbBkElR3pxzyAKg3UwBQAoECAAAmUDICgABhYHlU", "CigAAApL4DAAFJUwoAPBQBRuAAAUxUwKAESQFbBkElR3pxz2ANDdTAFACgwIAACZwPgAABg6HlV", "bRQqphQAeDgCjclUwKAESwFbBkElR3pxz6ANDdTAFAChQIAACaQPgAABg3nlU",
  "qAqAbAMEEOGN8buA6mwAHAtJj5ro1", "GngHgFwGUgAAKI0UyBQAoj6ZAAABh5jqV", "9A9A+BMDMMDA1JAAABh5xqV", "34PgcDgRKKFZJAAABhZyqV",
  "G3BcE4GMqmAKAFGGRZAAABg4jp0", "jJgAApIAABSdDQqBAAAClCpgCgBShAAAKWCAaDp1", "NjJgAAoiroaFQJy6KAVDp0", "G6gagIpgFACeQIAAIswDkKASChz"]

private def bank74 : Array String := #[
  "N+D4HDG4AAIugKmBQAi6AjIlZQw6PAFwbgAAi1AKnHRoIBjYily", "0IAgoxu+CjIlZQw6RAHhu3AqnHRoIBjVClx", "NAADx0AeFMKADx0AaHRoIBiXtnQ", "Gj4CkVoIBhWqnP",
  "WYBzBngQYGwGB1FSKPziQABjXtnV", "MIjfgRwRiRRjiQABi4upV", "NsBgwYMYMhuxCDfJRjiQABiVHmU", "BtgMGDBjBo3YqG+RjiQABh2HlT",
  "Bv4H4A4BBDiQABhYLoy", "FgFgHgAAASn8D8AcDhRyTyQABi2Lo1", "OA4EgAAAkiCACAUGkKOSCQABiVqo1", "asB8AfAFgZKAACWOOSCQABh5wpU",
  "a4IgIgHAkoAAJEKSCQABhYEpT", "NZZwJwMkJCQABgyDoS", "CQMMwyG5EQvIXyDeUUY4YAChjYHmV", "NmBwmDmDRvwYSL0XqDdiUY4YAChi5nlU",
  "bYUWGjchiRei+hvkY4YAChiXHlT", "D4PgcJDOCIUGEcEsHDiQBjYOp1", "B1gGYfWAcsBo3c8GAAVliob5OCWFteABjXnlV", "DgPBvBo3c8GAAVRlBuxbJ5WEgABjaHlV",
  "DSgkOQ0bueDAAK4sVDfJx5WEgABi5HlV", "B6BvoDQOeDAAK46kNzAlpBvOCWEgABiYHmV", "0wAAAToUwNMDuB4LCERkSvChiRgiWEgABh5Lo0", "NuDlnAnAwAACSg2EgABhWDoT",
  "NsOw9CQ4hEZErwoYk4MgABg4Loy", "DHEIjIleFDEpAAAlLGxkN2IQb5OUEEAABiVHmV", "NY4hFQ2ESvHhiSKmAoASRY2NG7FQ3yUEEAABh2HlU", "a8H4H4FwQiMiV4UMSxhFQ2ESvHhiWMIjIleFDEtBEEAABhYLoz",
  "Bs4E4GEqmAoASIfFEAABg4joS", "kJAAACUggAgaEIjIleFDEmGEVDYRK8eGJMMIjIleFDEggZAwAABhZro1", "24AAAJIzgTgYAABKhUwFACVCAABIYFQwAABhZDoU", "2QAAAliCACBCIyJXhQxLhhFQ2ESvHhiXDCIyJXhQxIoEwAABg2roz"]

private def bank75 : Array String := #[
  "GktQVAginCz47UAIBjVDoS", "b0HQcN0Q7UAIBiUilx", "1EYbiAgIBgyChw", "gUDBcDXAyG/FEQvIXiDfGHDLM0QAChj5nmV",
  "aEEMH0HBQeHEyszXAABjXLpU", "DVAwXAyG/FEIN8YszXAABiXHmT", "BgGAYMYNmA+G/DezxY+aAMChj1qpV", "LAAAAmirAasBo31iUG7Bh4sfHAABi5HlV",
  "1wUwCgBPEwXA1wMhvkIN8YsfHAABiVHmU", "OCmAKAFJUwCgBMhMFwNcDIb5CDfGLFiHAABiVHmV", "GuCoAACbCYLga4GjfKhvjFiHAABh2HlU", "Bs4E4GKYBQAnQ0tiHAABh4Doz",
  "DfQPQMbkEAABBQXAABg4Cly", "EQMHBSAACU3ehQROiCgAYBi2jqV", "a0BwAAASRODODYbxBmiCgAYBiSCh0", "iBQorA6wPWA+G/DeYdYiBgAChjVqp1",
  "E6YAACs64egegY3AAAKIgABDQSHaISAABiYCl1", "BtgYbge4GjfjWUG7GaISAABh5nlU", "BvDHQfQaNyKhviSAABg1nlT", "b6B6BUBFyyAABg4Moy",
  "OgOgWFIAAJSMGMH0FMWAADDCBiWsqV", "bsGwAAASRmCQ5DEG9INzDCBh1HmU", "HAcHhRTIUAJYqGodwJxYAADCBh1DqV", "08A8BTAUAJEJcAXAUN1WDCBhTjlU",
  "eB4FgpAABJhmDmDphLAACtUBiWsqV", "NbAbAAAAlQqGoYg3pBusCtUBh1HmU", "HgeBYKQAAS4bDmDUOmJABwNUBiWDqV", "1sBsAAACQgjAQ3VpBusCmAKAFCFwNUBh3nmU",
  "PA8AAAEjBMAAACkueGAAUkhuAAAUxhBu4KYAoAUYdUBhaHmV", "DXgeAAACSgmCpDclhBu4KYAoAUodUBhXHmU", "DYNgUwFACTgjAjdKAwAACkyg3sAAACnDIACgUBh3HlV", "3w8AAAJSCYEN1MAUAKI5wg34UwBQAoIKgUBhXnmU"]

private def bank76 : Array String := #[
  "Hh4AAASsEwc9TA1ACkqYAoAUkhupgCgBTGEG/CmAKAFDBcYNgYAYBjVHmV", "Bvh4KYCgBLQTBzwwACiKqNyWob8KKYNgYAYBi2HlU", "WC4JQAASaBu8ocOLGDIQIAUBj4jpV", "NY8AAAJBAmDGxkN4Qb8EGDIQIAUBjVHmU",
  "NDQlTAAApNIAAJRA3aUESYNgIAUBjWDqV", "2U8AACiKoAAEpgURhvEBKYNgIAUBiyCh0", "BYBUAxUAzBYFg7ghBuIN7iRg2DhQrTbqhmWsnV", "OgWBYAAAJJAjA54MAArOiDdTAFACiNIN5GDYaArTCBk1HmV",
  "4XBcCmAoASWBUJwJwKG+5IwbAwDTCBkTjlV", "4XBKAACWwM4E4GUUZIwZCDANUBkYjpV", "lNgAAVnQAAJdAojDdTACgBVEAAAoYKsjBsDANUBjyCh1", "GuHoHoGN1MAUAKUNKAAEEwFRTBsDANUBjYCl0",
  "b2B2BMAAAEpgcUwFACUwOAAASBARsDANUBi5Qoz", "N+D4LCoVEDBTANUBh4Koy", "IwNpwA2nADjgNYNYPwpywByiQBi3pqV", "DSOAMjgDhwDyrCwByiQBiWqn0",
  "MDZAZA6DQ74PgpxQBqiQBi3Mp1", "DsDsAwWDsAAACiNtOGACiQBiaNn1", "G/B8DDh8a1GACiQBh2ln0", "b6B6B+BcHRhiiQBhWsnT",
  "Jg9g5gyGAODANzxgAE5LAxMA4YDpy9AByQBi3Nn1", "MGsGMHBgGBgGAAAmjMG7AcYHtOWoACQBiXtnV", "G/gXB3BumMAAnjGGWoACQBh5Mp0", "UmMmAACkggaHobpjAAJkNMIoACQBhaMp1",
  "GqggaHobpjAAJsNMIoACQBhYsp0", "0CAAgBgc8YABOhpRBvSDeiQBg1HmT", "BcA4sA4sAzBJCrYN5hIa5R//8hiAkNwAAE5hBuxnBqAGWABh6HmV", "NFwDiwDiwDMEkKtg3mEhrlH//yGYCQ3AAATRhBuxqAGWABhzjmU",
  "BvYHYBgkhVsG8wkNco//+Q1AYhVsG8wkNco//8ezANGWABhXNnz", "BgfHAHxwBhwHMQABORg83CnHAPWABiXKp1", "HYHYBgAAAmjthbgU44AWABh6Nn1", "b8HwMAAAJ48XQU4AWABhWsn0"]

private def bank77 : Array String := #[
  "G/gfgXAS6FGDgYBhWqnT", "dgdgGFQZAAACc0hTii4AAYBi5tnV", "G/B8DEhw54wACaMkFO4AAYBh3Nn0", "6A6B8EwbqBgAFJxwcJw4AAYBh5uqV",
  "38D8C4HPDAAKIqumMAAmQ04AAYBhVqp0", "mB9gdgGEoHQ54wACbDNBWji4AAYBi5tn1", "b+B+BcDpjAAJ0KtGDi4AAYBiXqp0", "EAEDQAAAKS54YABSXTGAAT4QAACmNMC4AAYBh6Kp1",
  "BoIAIGgq6YwACYgktMC4AAYBh3Kp0", "b0HQDA54wACZgmLQ3CFlBuYBg1nlT", "Eg0LCwbAyG6mAUAJzRCDchLB7XAABiXHmV", "FwBcBimAFACs7YNHAABh4Do1",
  "GngLgLgcUJYAAS+BtHAABhYJpU", "HQImEEceaHAABh5EqV", "DGAeoAwaDB6GqoaHAABiZPqV", "DBuwJJwrYaHAABh5OqV",
  "Rgb2B2BMGMYAAAUIZAHAABhaQpV", "2YPg+CwTEZXAABg4wpU", "JgbAbAODGIUi4AAUkwOGAABh4sqV", "BMDYDYBwbkZMAAFEbAGAABhYKpV",
  "NuBcBcDihHAACR4DGAABg4Jo0", "oFHRkN1MAoATkGQb5ljdSAABiYnmV", "0UCjo0bgAAJ2CoN8zdSAABh5HlU", "UCYOYMmA+CLeWSAABiZEqV",
  "BsFHR6gJSEWSAABiZFqV", "MGeewWqpYWSAABh5KqV", "0MDsDsCYGCWMmAAChg2SAABhYwpU", "GAAABSfQPQKgoAAAKcIAABRQXASAABhYMo1",
  "GjAr8HwWGRkwAAUEGMmAACjgyAABg4KpU", "Bg+D4LCMmAACk5GSmMKAFJjJgAAoYMZMAAFJB8AAABg4wpV", "0YPg+CwVxTAFACiKi2KAZQo0", "GuDgAABKUBpApA4bqYBQAm0C0KARilz"]

private def bank78 : Array String := #[
  "GwIGAOBgDucCobngZh+fQAlgCBjTjlV", "bYDYBjYBjBRngdIN0fQAlgCBi1nmU", "7AOwC4FgWBQjgABKsBlHkDAJiQBj4Jo1", "HAMHAP4BgsBgmBj21H0ACYcCBj5Qo1",
  "dgdgQYBwYB2sFDfYgUfQANgCBjTjlV", "BWBWAWAAAAUIdzw8JR/AFgCBi2rnV", "3sDsAwZcsJwp/AFgCBiZtn0", "B4IsA4sA2OoGESDSD19ACaABiyDqV",
  "Cw7A7AMNzJwrX8AaABiZtn1", "G6gMbGjDcAABNQdX8AaABhyCh0", "BvwfAwiVFaABg3Nnz", "BMHsGeAeAxsG54wACc8VGNADwCBiXNn1",
  "YNYP4PgYWDAAATR4toxoAACBh3tnV", "bWBWAWBIchumMAAnj4eFoAACBhWLp0", "BMA+wOwDAUDc8YABMhsJQrQwAACBh5tn1", "NrArALAdMYABNhVzw8IwAACBhXrp0",
  "VgVgFgAAAFJc8MAApLpjAAJ0IAABTHKTwAAkHAPhCAAACBhaLp1", "G3BcBwKumMAAnwkqCAhCBg3Lp0", "JgbAbAOCYM8LB7XAABiZDqV", "BhOBOBlQbYNHAABh4Do1",
  "bcC4C4HFCWAAEh4BtHAABhYJpU", "CwYEDCw7DRvUNxAAAAoQiJaHAABiWHlV", "DwXB4HBGgHGgG6YwACcg74cZYaHAABh1qp1", "Bgb2B2BMAYDGAAAFMZAHAABhaQpV",
  "0YPg+CwGDEJXAABg4wpU", "BCkXAACk3AuAuBxQjgABIyAbwGAABhYJo1", "QMDsDsCYAwGIyYAAKI6eKAABh4wpV", "EBgdgdgTAGAxoAABTHRQAABhZQo1",
  "MG/B8FgMGRkYAAK4xkwAAUIbGAAABhYKpV", "0YFfg+CwGDCUAAAowmAAABg4Ko1", "GxkwAAUoaVEYbgAAJ/A2KASCh0", "a4OAAAEkoBc8YABNYFYXhuAAEPYBcG4IKAWClz"]

private def bank79 : Array String := #[
  "2DYFgPAzwOcDJwHFkIICaABj3Lp1", "PDwcNSDSDqBKg0kIICaABjaLp1", "3sDsAwzIhRvMhrl63h5+AMkhXGQ1/G4QAQBkIICaABi3Nn0", "Ng2BYDgzg0cEUeQhgaABjWrnV",
  "BvYHYBgAAAURzJwrSQhgaABi6Nn1", "N+D4GNUSoqQhgaABiZtn0", "a4OAAAEmYBxvyqYBQAnwgABAJAFwbngohgaABh3Clz", "eHguAuBxQlgABJqAZSWmEAABi4JpV",
  "CYJg+D4LAwxNUkJJQACBjYwpV", "GAYKPg+CwMFYyMAAFZUkJZgACBjYLpV", "GAYPg+CwMM2MjAABXFVSQngACBi5Qo1", "BgGD4PgsExCVSQknAABi4wpV",
  "jIwAAVnURhupgBQAqiAAAm2AqqSEEAABiSCh1", "Brg4AAASggFzxgAE+EAABPhxuAAAnoKmAUAJ6CAAEBcAXBuAAAm6AyEEAABh5il0", "NooAAAlDALnjAAJiCIuN/FAACAyAPDd8FEEAABhVClz", "Ddg2BiigWEAABg4poS",
  "b4eGUAVpoR", "bmAAB66AKD4CoASkkw", "DSG+N0br4CgADnmAFhuAXImv", "BpDfG6N3qAVhuAUomu",
  "aQvxei9heATBkN", "G6DdE9C+huAVAjs", "NeAG14AfeAcwXB4EoIl4ZMOpCHalGfhpXro1", "HLAHywBpYB6LAYwTFwSgiXrMOpCHalGfho4voV",
  "aQYAZBgB2YZYBhuAwQiXrMOpCHalGfhoZrpU", "wcF38HwOHAg3EG8oRL1mGwyEMRRnKhpXqqV", "acDwGGYf4CRsMJDXKP/4xhEG6RuMJDWKP/4xhVES9Zh1IQxFGfhn0nlU", "aRgGRgHeahnQxS9Zh1IQxFGfhnVppT",
  "DbvMaWGQ1y/eGcONxpcZDWL94Zw8N09Zh1IQxFGfhm1Cly", "DAgjA4wO1BQIoxvjdiMKO9Zh1IQ3BnKhoVpp1", "aoXbGEAQUEENyG9KO9Zh1IQ3BnKhn1DpU", "DdC7qAaWGQ1y/eGKDjcaXGQ1i/eGKDw3UsYknA6Mli71mHUhDcGfhm1Clz"]

private def bank80 : Array String := #[
  "GsbGCAkbDCQ1yj/+McEhukbjCQ1ij/+McElEG/hg1nlS", "CgQ4AZDgB7BYLAmcPAoEPwADCBjZMqV", "C8DWNjnAGlhkNcv3hlg8NxpcZDWL94ZYKhTwADCBixil1", "NUPg+B4LgzwxTwADCBiVppU",
  "eAcHYHYDYFYDGwKDghmAACBi1ppV", "XA1jY5wBpYZDXL94YEDjcaXGQ1i/eGBAzg3AAAKIuKGAACBiaCl1", "BrQZ51ANLDIa5fvDBgcbjS4yGsX7wwYG4b6qGAACBh5Cl0", "Nu1wEjYYSGuUf/xhQIg3SNxhIaxR//GFAmAACBhTjlT",
  "NeB4NwFDYYSGuSf/xhwNDdjQbiBgzkky", "gJd3BcFCCDcQbzChQwGhvihj3qp1", "NMPg+B4LgzwxQQANUBiVppU", "JCQ7A7AbArAY2BQQ/AAUBi1ppV",
  "HgeDU07gGlhkNcv3hjwPDcaXGQ1i/eGPAgAAFEVFPAAUBiRil1", "axse4CRsMJDXKP/4yIEhukbjCQ1ij/+MiB1yQbgAASYVPAAUBh5nlU", "bnn0CRsMJDXKP/4yYEhukbjCQ1ij/+MmBQQbgAASofAAUBhVnlT", "GvA8G4ChsMJDXJP/4yoGhuxoN/FUBgzkky",
  "qCIDgzg0jYYSGuUf/xlwJDdI3GEhrFH/8ZcCYKWMSTgdGSkQbgAASEFQ5UkAABi3nlV", "2YOYMuAGlhkNcv3hmQONxpcZDWL94ZkCcCljEk4HRkjBcG4AAEkZJUkAABiaCl1", "DbDsM0AaWGQ1y/eGbA43GlxkNYv3hmwKgpYxJOB0ZJQeG4AAEsZUkAABh5il0", "Gg6wD6wDLAxpYZDXL94Z0DjcaXGQ1i/eGdAiCljEk4HRknB4bgAASIVC8kAABiZil1",
  "G9YB9YBlgaRsMJDXKP/4z4EhukbjCQ1ij/+M+BIUsYknA6MkwiDcAACUgi8kAABh5HlU", "GAAABSbtoKgTQlNSxiSfA6MpjI8kAABh1DpV", "NV+D4HguDPAl8kAABhVpp0", "14Hg3AUNhhIa5J//GCgNDdSxiScDoyXgqWMSTgdGSEHQbgAASeBkAABgzkkz",
  "NaBoNQEsMhrncGDgLDcxQhYhbBuASChy", "bDBcGwXAAYOnx", "BsYaHgAXDnw", "aNLDIa5fvDDQFI2GEhrlH/8YaAqGwwkNck//jDQFLDIa53BhoCAWsnP",
  "CYCwXhygHxnFnhBHQIpEABlYKpV", "BqUAjAZgdBDBoaHhBHQIpEABk4Oo0", "DdgAAD8eDwLgaC4BBHQIpEABkYsnT", "PA8AAACc4ig4OBhg6BFPiABk6Oo1"]

private def bank81 : Array String := #[
  "DXgeAAABNHEUHAw/CIJCABj3Do0", "EwEwDg6IAAJ47BGCXAIYfhVYsABkXMqV", "CcUgAEyGco5AAJkIAACZCYZgKWMSTgDoys6IYfhPQsABkXMo1", "TATAAAATYdg2MFLGJJwB0ZVG4FRDD8IgsABj6Oo1",
  "bNAABOhnLAABOh2AAAPMHg8C4CW4DD8IgsABjYsnU", "DeXcDDCj8IgsABi5PoT", "b0CMUIgsABh4voS", "DfAAAPkEhINDQsABg2FnR",
  "LA2AzYDODNcBhhygwAwaBi5Jp1", "GuGUC8BrwHQNLHL4YZSA43GlzF8MMpAZDhuigwAwaBiVCl0", "BchiwB4sAbHoLBsaSKUGACABiVDqV", "DXQAsAwsA1g0jYJyj9OMtASG6RuExR+nGWgKog3IUGACABh1nlU",
  "b2B2AbAEGACABhXJpT", "u0QNwNwC4BI2Cco/TjMQEQbpG4TFH6cZiAqSADwCBiTjlV", "HAcDYF0XwpOX4AArWA2FE+EaTkpYxJP+OjKlgKhgFDQrXhj3to1", "XbHCIwAArOnANLHL4YZqA8NxpcxfDDNQFwbqSADQrXhjVCl1",
  "BjY1LGJJwHRkyFaAWgEYbiG2DdSQAaFaBiyCh1", "B8B8A8D0D0DwSNgnKP04zkBEG6RuExR+nGcgOqSAAwaBiUnlV", "BwMcDKDBCgaWOXwwzsBxuNLmL4YZ2AqWMSTgDoyrDw3UsYknAHRlZUUAYCABiVCl1", "iCIEghEYAAVnRBI2Cco/TjPQEhukbhMUfpxnoCqIN6VSQACABh1nlV",
  "DWYBmAYw4AAAExBUsYknAdGTEGQACABhZupU", "a2A2BiKBiiABg3DpT", "Bvh4DSxy+GGAwCkbBOUfpxgMAiABg2FnS", "wDYlwDlwDcPw8GMlGgDwaBiVDp1",
  "awVgGVgH0CVWgDwaBh3DpU", "BvwOG4fg4CDe+DwaBhUnlT", "TAkEWAcWAbHcFDdjQbqNAFgCBiTkk1", "DWAsA+gSUOLNAFgCBh4OpU",
  "MDAeA+gyULhSwCFgIBi4OpV", "Y2NsBsCsAwRFFHAaABiXJpV", "3cDcDLgobqgAAJsOg34U0AaABhzkk1", "N+Bw3D8HAhvfAAAAnQyDcl0AaABhZnlU"]

private def bank82 : Array String := #[
  "BoQUdGIUEN4IOUQb6ABgzjlT", "b0HQAAB5oDxkDi6ABg2LnS", "E4E4AEABAHAAABKeG5hYAADCBhxil1", "BcE4E4BwAAASRMJwb7ICgACBh4il1",
  "DQqCoNUAAAJY43YuG6vgAACBhYCl1", "aCACAuAuBOApYxJOB0ZIhEG9wCBgzjlU", "FCgB0KAHewHBYKFYKADAFaBiXto1", "GzBzBnwGsA0vMhsF+8MSgHiMDAFaBh3roU",
  "BYdhogcKGAAFJcHCggAEuEiY8AAFaBh4LqV", "DbguCETAACiKrgAABIQeG4wODfFaBhVCl0", "eC4LgcAAAJGCMAAABSVLGJJwDoyjC4N8kCQAaBh4il1", "CQ0NDaAAAJKDjcwAAAKIqWMSTgHRlKHhuhgAAaBhYCl1",
  "G/B8DoDoHgpYxJOB0ZJwRBva6Bg0nlU", "CwGLAbDg4UEAAlIJBHJoAIAYBh4rqV", "Dh8HweCljEk4HRkrBtAAAKIyDcAAAoYOgCgABhYHlV", "DdDQwQoAAAloON2FLGJJwDoyig8N1LGJJwDoymKgABg1Cl0",
  "IaGhCKljEk5h0ZSVLGJJwDoyk0AAAS8HG7CljEk4B0ZRweG6ljEk4B0ZQhEAAABg1Cl1", "BoQBBCJgABRFUQUsYknA6MkECQ3mUQbyKAVnlU", "N2DYAAA+8BAAAkMCpYxJOB0ZIYG4AAAJZA3AAZMnT", "b4eAAAfiAlC6GwugAWKnS",
  "NfAAH5gOHBNgsAYNnx", "18AAfqAooUAWknw", "G7guNyG9DdhuAWImv", "Bh2YdpBEBcAnASB+HRuPpYCBlzjlV",
  "Bw+Nw+MQ4byAwGCljEk4A6MrPDdJA/Do3H08aBl1Cl1", "RA0EQNAoCDeQMLRBurIH4dG4+mgBlVnlV", "GjgDgMZDB8HwH4dG4+mgBk5NoU", "BqYGYOBsDGwH4dG4+mgBk4snT",
  "DSgxIwCAdG4+mgBj2joS", "GohQeGG4+mgBi2DnR", "BsgoI+mgBh3smw", "2A2BjJtcACEooLAsA6PQiEvorgBl6Np1"]

private def bank83 : Array String := #[
  "a2A2BjXMABBFFBYNCCBjDgBjWDnU", "Bvh4Mg1wAIYjSxq+GGWQCkbBNUfpxlkAiCBjDgBi2Fmz", "D4PgxrmAAgQ8J4NcGAAnPgYCCBnDABjZsnV", "GvA8FAAAQYfDjoAAAE0fCCBnDABjWLm0",
  "N+D4Ma5gAIUPCeDXBgAJ4iCBnDABi2DnT", "bAWD4PgwAAIcIAACcqWMSTgOjJz4AAAJkPg4oIIGsABjXMm1", "GuawsZQMh/8WCbCMAwY5rCxlAyH/xYJouawsZQUsZhIek//+yaPgWMoGQ/xYICD4KCCBpEABjYwpU", "GuawsowMh/8WCdCMAwY5rCyjAyH/xYJ4uawsowUsZhIek//+yePgWUYGQ/xYIGD4CCBpEABi5Qoz",
  "DmsLKMDIefxYK4/B8GNcwAEFBAAATlrgwAEyFrlLGJJw3RkyHwa4MABPh0IIGsABi2DnU", "N+D4MAACDgqsvgIvgIIGsABiWKmz", "NcHBsGAAhIJhJgZD3YGawCIGsABh4voS", "DaKGwYACFgsSYGQ92Bm0AmsABhXpoR",
  "Na5gAIaDovDcQb6DewbmsABhUEnw", "JgMmAyPw2HBwY44b8N6TzkgkLChj1pp1", "BowJgMLAxmBgYeckEgIBi5Mm0", "a4eCwcN/BgwckEgIBiUilz",
  "CYDJgNPw2HBwY44b8N6TzkgUHihj1pp1", "aGBMDFhgsBmGeckCgUBi5Mm0", "14A9eAOzDY/DLKFPOSC3gBjVJo1", "DAMEwMWGaYYp5yQWABi5Mm1",
  "Brh4LBjfwYMLgAAATYXBvr5yQWABiZil0", "DaBBwxuIYxoUvDdyQWABhxilz", "DbDOEYSQWABhWJmy", "DRBvJkGQWABg3HlR",
  "WBh4Bh4B4xR4ShSMcsBpgBjXkoV", "NpgOmAzDCDG6ljEk4OjIosKAhw3McsBpgBixil0", "EGAcGAfh0FwZsMaMckA0UBjWjqV", "FCGA4YDuQxupYxJODoyJCwRw33RjkgBgBi1Cl1",
  "G3BcE4E4GpjkgBgBiWDm0", "GMAdwAwGcDDdAwNcDywbyMf0gDABjSCh1", "G0wG4agcNzDKCQ5DMf0gDABi2il0", "BhmHKmAABSawGKKWMSTgXRlMc0dRjkgDABjWpqV"]

private def bank84 : Array String := #[
  "BMAxMA5UwAAKI9BQkobakB0WDABjWjqV", "DZTwAAKY60OHCljEk4B0ZRhGljV8MMGQBkB0WDABi2Lm0", "FwOKwMNAwsfD6UT4ABkYtpV", "DeKAQAFEaKWMSTgXRlEaKWMSTgXRlOGgEABThG1mhMT4ABkWsqV",
  "DMAwhgWDFgnVmhMT4ABkZNqV", "N2BhWMHBHDVmhMT4ABj5tqV", "Bh5mGNLjIfBfvDCMASYD4S3VmhUd4ABj3roV", "Dwo8MY2IVtWaHR4ABjXqoV",
  "BrHKpYxJOAdGU4VLGJJwDoykg0i2aHR4ABi5Mm0", "JTwAAKSAAAUnEAAAKCCpYxJOAdGUEFSxiScA6MpYMAAAUsGQHR4ABiaMm1", "NlPAAAoiriGKpYxJOAdGU0G0WQHR4ABiWKm0", "1ihguDLgHR4ABh5Ooz",
  "Dcow0EHR4ABh3Doy", "DWFBSxiScHRkWgWhUY93AAfeAp4ABg3snR", "a1+AAfiA43Ib0NxQVhv4ABg3Inw", "vALwGUgUgMaDfHGAuQABiTkk1",
  "NeB4CG/IHIEoGAuQABh4HlU", "NSOJhIfBR//GHIAmBhFAAIY8Unx4AD9wGuQABhZPoz", "BqRxMJD4KP/4w7AFhiKAAQISIQuQABhXjoy", "Cj48AB/YDN8eAA/sBk+PAAf2AwfHgAP7AXxYAD+wGKAAQYeJMWAGHoAyL8eABiXlo1",
  "PA8A0wMh8V+8MPwB8PCKAAQoSklAaVGQ+K/94hQlJKAzIfFfy8QodUUGzSQABjXro1", "GBhFAAIcOqWMSTgDoysysoJgyCQABjZvo1", "TpgAAKzswxFAAICCrayigyCQABi3qo1", "G5uBuBhhSgyCQABiZwpU",
  "BqdB0CMQyCQABh4EpT", "NxQUFLGJJwOjJcPKiYMAMSQBSQABg3koS", "CT4cAB4kAxfDgAPEgGCAAQkHi2wABg3loS", "zzGmZkPgv3hiaAPQdAxocWOeAYAYBiYLp1",
  "cHmBmBZMEZUcACGg0wC5pIAABiZRqV", "BqwLBOBYVBTgOaCDgABiYrpV", "EgeYGYERMEZycACAQNMBhyoDgABi5xpV", "BKlAAArOrAsFwWGQVwOSoDgABiYLp1"]

private def bank85 : Array String := #[
  "SpQAAK47rjfUDUAwZagcG9QOCaDgABiYCl1", "DRpiZD4L94YsgCYGEUAAgcDlCOAAEuGEcAAJCDCaDgABh5Po0", "NGmJkPgv3hi2ALg4QQACCQPCAAASEEAACRg6DgABhXroT", "DRpiZD4L94YugCwxFAAILApQjgABIwYRwAAkoLgABg3joy",
  "WBYEsHDkcuUuEAABjYrp1", "lAewbBbYJWDikuEAABi4qp1", "Brg4JxUEikuEAABiYLpU", "MwMwIAAApKljEk4B0ZSZghSTgAQmBpgcUEEAABiaQpV",
  "3YNglbBKwUEEAABh4KpU", "0wMIoABC4GEcAAJUMIqWMST4dGSoVDgYSHxSf/xjSAMI4AAS8GEcAAJBApgZD4u4MaQBEEAABhYPoz", "BpgYQQACGQPKpYxJOB0ZLhUOJhIfBJ//GNYAhCjCpiZD4O4MawBEAABg4voS", "EpYYigAENgYRwAAkIMIqWMST4dGSEGhHAACQwMI4AASKBpAwAABhZvo1",
  "BoAAEkTAwggAEOgQAAJGCpYxJOB0ZIwYAACRQIAAEjgZQwAABhZPoU", "aAABLFhiKAAQ+BhHAACSgwipYxJPh0ZJQaEcAAJHAwjgABJIEwAABg3joz", "BpKwxBAAIAgLiyQqwsAXqoS", "DQAAgGAtcwAEAwFr8AA9mAcbkN6G4AAQDgFhuAYInx",
  "aKCtfgAHtQDjchvQ3EgVhuAWonw", "GtdgAHtwC3AuLyF9C9heATBkP", "NYksYAY9gCAWlmO", "MEMA0MA0sA06gk3D0QJMaqM6QXBmaDp1",
  "0wQwDQwDSwDTqCT0QJMaqM6QXBmSDp0", "1NLANLAOoGgyCwb2DcQJMaqM6QXBlyChz", "EMBm8AZvAGYYgJlQGR2DewbyGSDpNKjOkEShnSCh1", "BuYjAZglDehvKH4GSDpNKjOkEShm3qoU",
  "ZhGAZGAcKGAAFJKQblGQmi/3h1CQOjBAk0qM6QXBm1qqV", "EQmAyYDhQwAAoixtCGjBAk0qM6QXBmVEqV", "GwiYAAUx1sAAAE2FJBuUxfww4QVBu5QwA4QTBAk0qM6QXBl1nlU", "BtwdwewGCSDcxfQw4waWQbyDdwQA4weBAk0qM6QXBlZHnT",
  "boeh+DCSDcxfQw5QRBuIN3BADlBIk0qM6QXBk1HnS", "IKAwoDKgOQ7C7gxOFFlsEmlRhAXBmZKqV", "GvBlQGVAeweBSDcZCZL7eHSDcFlsEmlRhAXBl3LpU", "0aAxoDcLYSQblMX8MOsEAACWNDehu5QwA6wVsEmlRhAXBlTjlT"]

private def bank86 : Array String := #[
  "LAAATmsDuMD2DSQbmL6GHaCpwiAEiEQbiDdwQA7QRwNTk2B1HgBj1HnV", "banBEAJo1gdxgewaSDcpi/hh3ggAASYaG9DdyhgB3gjgbk2B1HgBjXHlU", "bsGvgpwRACeLhcE2B1HgBi4LpT", "BdgAAJkPoHoCwDAkg3MX0MOGBU4RACXDIN5BuoIsDytoCBkVHnV",
  "LgLgKcEQAmw1gVgNBs4CSDcpi/hhxQLlDADigVBFgdRoCBjzjlV", "LsAABOhcGEkG5i+hhxwKnCIASME4MQbiDdwQA44FTgIgBWVBBg51HgBj4nnV", "LtTgiAE+GERgABWdcGEkG5TF/DDkgQAAJKDQ3obuUMAOSBVUEWB1HgBjXHlV", "2EWAAE2EAABNh2AAABMQfBTgiAExBcLgEWB1HgBi5rpU",
  "GwiwAAnQ0vgYohRoWB1HgBiVqpT", "Dfg+BThEAJWCRYrg36B1HgBh2Cly", "3gw4Y2B1HgBh4Nnx", "NIYIx1HgBh2jnw",
  "Bs4XgBg2Jmv", "Bd/BseIHnuBqGofhzllgARABi5yqV", "Br8BvwGobHmZwYQZF4dlgARABiZOp0", "BqhqGEHmUQlgARABh3LpT",
  "BoQYQbCSDcxfQw7oGgQbiDdwQA7oEgRABhVnnS", "DDcEsA0sAzBThEAJSkg3MX0MO+BwQbiDdwQA74HhWhlADABi1HnV", "aYbglgGlgGYAAASRSQblMX8MOBAcob0N3KGAHAgPGhlADABiXHlU", "BhmG4BAEBgpwiAEsUkG5i+hhwYDICDcQbuCAHBgKmkgAQCBi1HnV",
  "GgaAAAAojUFQKcBEAKzkG2DewbqaSADABiSCh1", "GzgTgTBxxsFwa6SADABh5tpU", "bUFQWBBHhoSADABhWjpT", "G7BsHwKcIgBLh5QAA9wTABg2Lmy",
  "ugOYJg2BKMYsDCwBtABiZtpV", "BrE8BzwGYEJINymL+GHHgLQUN6G7lDADjwGwBtABh5nlU", "CYJg2BGMYsKLCwGgYBiZtpV", "DioOoNghJBuUxfww5MB2hvQ3coYAcmApYWAEABh5nlV",
  "DbCUCUAwSQbmL6GHKgNEg3cEAOVAddWAEABh2nnU", "DeND0NghJBuUxfww5cBob0N3KGAHLgKWAEABhVnlT", "BvYHYDHKAAHlAjaxdDDNMAdgEABg3Mmy", "emAH6YAaWAZhYJgamAcmBiM8CDgYBjSDqV"]

private def bank87 : Array String := #[
  "BtTAHUwB2FQNBZBYN7BuZoRyTgYBjyCh0", "ZgZgNBwiYAAUljGBsXpcwvIAoeYAL6ROAAKTobArhmpCTgYBkaPo1", "Lg7g9hQwAAojYUCAAkQ04CDhmpCTgYBj4OqV", "BuwbBCJgABTHUwAAAkwyDeQbuCAHRgPBmpCTgYBjVHnU",
  "bBsBgAABKhSQbmL6GHSgIAABSZBu4IAdKAuHjNC4CAYBj4nnV", "Dw8NYAAAlwpINzF9DDpwEAAAoiINxBu4IAdOA0eM1ICAYBjYHnV", "2wsOg6Aw1SQblMX8MOpAVBu5QwA6kBM1ICAYBi1nlU", "NYBuC+Aa+AbBwanCIASMFJBuUxfww6sBAAAKTQ3obuUMAOrAXUQzUgoABjzjlV",
  "EpsAACs7sGwNo9LmF5AFEBABoEABJQSkG4yE0X28OtAbgUQzUgoABjXLqV", "GwbA2j0uYXkAUQMAHVOAiAFZcLg0QzUgoABjZLqV", "BKbAAArO+Hg2j0uYXkAUQUAFWgQAEjgaNAQzUgoABi1qqV", "Gti9LmF5AFEHABbGD0uYfkAUQcAGhTgRACjCAABJIFlcG7g36AzUgoABiWCl0",
  "3sDsBgAACWggAASWBU4RACWggAB4ICNrF0MM7wB2DUgoABh5Mmz", "34PgzxWhQAA8MBG1i6GGeIA+EgoABhWKmy", "bGD0AA8UBcJ5kJNgZ5gCoABg4Jnx", "Bsw9AAPHAaJ5kJNgZ6gCoABg0lnw",
  "aINyQVwb0N7BuAUEkv", "CDAMzgDKDt4OmA2NwzDjEpHEqs4JBk0kp1", "1YMjAMeA7cOBhIe1R//GfYAsUQUpHEqs4JBkXloU", "BtGAc8G4GHZYADP0AZHEqs4JBjyDkz",
  "3kAQbpINzF9DDgoB4xwQA4KAXEqs4JBjVnnS", "DdgDu4NNgGAxQPYPKw3EpHekQ4JBk5OqV", "GnYBigdQbCeh1kpHekQ4JBkXDpU", "BsGAcxxcGBgAMAoAVg5HekQ4JBj1kkz",
  "LDYwDYwDWDAAATlw4GEh7VH/8YBwAsCEQVjJHEiPHJBk3poV", "0wMLLDwsDJHEiPHJBkVkk0", "BRqIBqIBogYwAAASoXgcG5FjJHEiHBPhk2Cl1", "MDCyw8IAAAojYAAMBoAdsZI4kQ4JBkaEk1",
  "NYYk4ELXgABgPACZI4kQ4JBjyDk0", "BtKQ3SQbmL6GHFwCAABIweMkG7ggBxcA5I4kQ4JBjZHnT", "0hukg3MX0MOMgFRSEEG7ggBxkAo4kQ4JBi4HnS", "2hvQkg3KYv4YcbAOg5QwA42AcgkQ4JBiWnlR"]

private def bank88 : Array String := #[
  "kAQBB4RDdTiIARlJBuYvoYcdANAg3cEAOOgEgQAcAYBh1HnV", "1ACgCgKcBEAKycGyDg3kBACwABhWCl1", "NbAbAqBADA2AGwABg3loU", "1AM6A+EbhgYAAIkKSDcpi/hhyMA8wHvgHQ3coYAcjAO8BqGgABhaHlV",
  "DTUAzoD4RuGBgAAiwpINymL+GHJQDzAe+AdDdyhgByUAqGgABhTjlU", "xAxnADGcAOwob0YAAI0KSDcpi/hhycAuHgHgDXhiUnlV", "DCJgDiYA9wOwMOQM98A0AHhhyDk1", "+AdQBnUAcsBsa4yHwzcHKwCw3fAYyLBv4BYAIBhyCh1",
  "CgPLAPLAMWA2OOgTQAGCcAKvgGgABhVEk1", "GyngAAUYWVQ2mEh8HH/8YKQAsaNxkPgvt4cvANy5AxrjIfDNwcvAOgABg3uoU", "4DDoA7DAODAMwzg7voMABgrADIW4AABhyDk1", "BgNTgIgBWeAAACiJDdTiIARkFJBuYvoYczAOYGjAc+AYg3cEAOZgEQ4wAABhzjnV",
  "GA9V4U4EQApijcAAEbBSQblMX8MOagHMDnwDobuUMAOagGeA5AwAABhXHlV", "aSmCnAiAFCGcW4IwAABg5PoU", "JTwAAKSAAAUkAAAow4wpwIgBRhgAACkg6EAaPoV", "DZTwAAKIq0uMVi6EAXqoU",
  "awxMWGXAAZNoz", "bmWcIAWjoy", "DWFOIgBE4FQOFQbWLoYYOwAoAXsmx", "GkN0kG9i3Qw8cBRuIPBADxwFhuAWonw",
  "DwDAsHhjwI7Acwedhk0J+boABk2sqV", "NGBsDAAAgiMEkBngY2sXQwwggBIxk0J+boABkWLm0", "1hNQJKg0J+boABjYupT", "JyocTCQ+Dj/+MIoASG5oCSDcxfQw6WATQNDokG7ggB0sA0KCogJ+boABk5nnV",
  "BOmAAArPwFgfBOinYRACs8RYCkgJ+boABj5DqV", "aqsEwLApwEQAqixTAwoLgJ+boABkaSp1", "BoAACZDmBZgKcEQAmQzBTALgJ+boABj5xpU", "ay7BbBYVgJ+boABi4qpT",
  "aocDCQ+Lj/+MJ4ATAcDIfFdvDCeAFw4GEh8VH/8YTwA0DIfE3BhPACJ+boABi4Poy", "3AzcCaA0EFCwFWiPm2ABBlZJqV", "NOBQ4Ck4/TjCmAFw4Cko/TjCmAEVaI+boABkYFpU", "aA2wFgwAAISC2AKB5jaxdDDCqAFQ7AbcI+boABk2Lm1"]

private def bank89 : Array String := #[
  "EwJQAASIUwNwNwNuAAAAojcDiigiwABi6QpV", "GrBKAACTCsHQdBoa6CigiwABiYKpU", "aAABKhYiQAEPBLAbjIfFfbw7CAaJBtYs6GIeCWDjIfHNwdhAKgiwABh3uoz", "HAcChwFJx+nGF0ALhwFJR+nGF0AKiihCwABi4FpV",
  "QEFOCIATRkbqCSDcpi/hh2UAqCUN3KGAHZQCiihmCwABi3HlV", "sCwSgAAkYO9B0GgroKKOCwABiYKpV", "GgAASUEAABMhMIkABA4EwU4IgBMhokG1izoYgcDKOCwABh5vo0", "aAABJwWViJAAQSBYokG1izoYgkDOCwABhXqoz",
  "Bsi0CAAgsDQINrFnQxBYGwABg3loS", "V4AxeAOcBuUZD4r/eHbwDKI3GQ+C+3h28A8N+g9ABgNwb+E8dIBgBjWCl1", "GmFOBOAAAEHgeg9AE8dIBgBi2Dm0", "JuANsDcORhIfFR//GG0ALUkYVcoqHMwkPg4///5SWGOgO4AyrlFQ5mEh8HH//yEQNOB+E8dIDABjYqpV",
  "BphfB8AAAQmB6D0DjE8dIDABi2Lm0", "wG7gGbgHMJINrFnQxCoHQSQbWLA6GKY9AAAw4gBSQbWLA6GKT4Tx2gABi2kk1", "N8PgzAAAhcD4K/ANrF0MMOYASUTx2gABiWJm0", "D4PD4MwAAIZA+GCHRjaxdDDDqAFwRw0AHhi2Dm1",
  "B8Hh8GYAAENgfBJBtYsB0MVkbWLoYYdwAzgjhYAIBi2Km1", "BuBcG4GGCSDaxZ0MQ6BuAhVwRw0HgBi2kk1", "dBodAjCSDaxZ0MQ+B0NVAAYewA6uCOGgABiVEk1", "DVDiYSHwcf/xh9ACYRIACAICYMtCOAAEnBiQbWLOhiAIDCOGgABh5Po0",
  "1Q4mEh8HH/8YfwAsQIACAYDKI3GQ+C+3hwKAMAABKQYEG1izoYgGAyi4yHwzcHAoAuGgABhXuoT", "1Q4mEh8HH/8YgQAsRIACAoCxQjgABKwYkG1izoYgKA2gABg3qoy", "FAewWwZYJWDih6EAABi4up1", "awmoFJUCh6EAABiYOpU",
  "CU4R8AAKTsFsEpwip3ogBSbBKwUEEAABh6Rp1", "1XYLYLBKwUEEAABh4KpU", "2EcAAJMJhEgAIHgI4GQ+K7eGIsAMIqdogBJhoRwAAkUDEg2sWdDEDwGBkPibgxFgBEEAABhYPoz", "DaUwgQAEEQEcTIfBdvDEaAFThEAJUMcLAg2sWdDEEQGJkPgbgxGgBEAABg4voS",
  "BKYRwAAlwsRIACCYCxCKnaIAS4aEcAAJJAxINrFnQxBMBpAwAABhZvo1", "BoAAEkQAAJCCYQIACCoCYKcIgBIQYAACSwMCDaxZ0MQVAZQwAABhZPoU", "BoAAEsYRwAAkYLESAAguAsQip2iAEjBoRwAAk0DEg2sWdDEFwEwAABg3joz", "0lUViBAAQZAWJ4WBBtYs6GIMgMAXqoS"]

private def bank90 : Array String := #[
  "NIbgABBsBSQb2LdDD0IB4bo3SQbWLOhiDYC8EAPQgFhufnMGEJBj4Inx", "aQ3dBUkG9i3Qw9GAeG6N3ggB6MAsN3MGEJBi0onw", "BpC9JBtYt0MPSgHF6L0oFYXmEJBhzBkP", "R8AcfAGHAdg0HNB5bhqSASAUBiYNpV",
  "BoHAHGAuBscrAZhMGSASAUBh5vo0", "GgoBzA0HnMWCSAUBhXqoz", "oDYwoDmBoOIYsCPNAWAYBiXso1", "NGCYJgXA8GBjYNAWAYBh5NoU",
  "YYhgO4wNDgyMlHAV4ABiYDpV", "YBgmCYMzWNgU0B4ABh5NoV", "N+C4HDwuBjSmQlmwPEEAAPEHVwbuDcAABNh0B4ABhZil0", "BoQaFAhoMaUyEs2B5ggAB5g8N+G9L4ABg1Clz",
  "bYWCJnh4ABg2qoS", "bmKGwT3H6cYsQA7B4ABg3Mnx", "/AFgPwBYB8GNKZCdmwRkAAEZLgEYBwQA45AFxwASNUBizjnV", "Dh5uHm+DGlMhOzYIogAAiiYQg3EG7ggBx2AOuCAANUBiVHnV",
  "fBcHwXA4eCnARACssaUyEs2B+ggAB+g654AAUBhxil1", "B8FwfBcDh4MaUyEs2B/ggAB/guDdwb644AaABh3Cl1", "g0Ag0KBDWNKZCWbA8IEAAPCB4b8N1XFAAABhVCl1", "NmCYHwY0pkJ2bBGhzHwUxrimQn7sEaFjYFAAABg5NoU",
  "BswAAAjw5inEQAjwsbAAYsnz", "bYPgxpTITs2CIgoj4KY1xTIT92CIg4AWjoS", "aYqJngAWKnx", "BrhMaUyEs2B6wMAWJmw",
  "BdsYwYwdh0hIUSiwJjqBtoCBlZrqV", "1jY8gsOw5DQ0KwJjqBtoCBk3Lp0", "G8gcgRgUyEs2B8QLIDIAAAfEC4N3BuJjqBtoCBkXClz", "EZHoSHIdGccSeCAmO4toCBk5uqV",
  "BvQdB4NA0HFECAmO4toCBkXLp0", "b8HwDA8DwWsg3kG4mO4toCBj1HnT", "CPAPATATAsJmQk2BjTADMgBjTACRo2gmOo1oCBlXEp1", "GwgQgFwCIAAACaKIB8A5QwA5bAE2gmOo1oCBkzjlU"]

private def bank91 : Array String := #[
  "BdrAMGwmhocXi+AHeDCBj5tqV", "zz2Bw3DsNoAAAojnigA4DCBi6Op1", "Gpp+FHR8VqigA4DCBiXLp0", "jgP4PgwwMGvoACEgkeCgAA2DCBi5sn1",
  "BLgHLgGGgGGgHGBTISzYHigJgAAAURAADxQFRQCx4CBixil1", "EuAcuAcYFMhLNgeOAmAAABTFUAAPHAXBvqklgsWDCBj5Cl1", "BNAc0B7GBTISzYHkgLAAABQh1AADyQHhvw3VUUAsWDCBjYil1", "CvQPQKNJQAAgEC4bBNUfpxjlAD0CggAWDCBi2Km1",
  "B7WRlApkJPZsFZe1kowKZCT2bBWZwGvBQAFZAAATcHbwHKGAHNoAqaAADCBiTjlV", "BvwfAMDwPBcoAACcgyDeQbuCAHN4A6AADCBh5nnU", "NCAIDCQkKxRBuIN3BADnEATCBhVnnT", "BcBtgNgYjDJtsACCQKwSCAODgBiXNp1",
  "1mAZgGMa+gAILApgCAODgBh3Mn0", "2A2Bj5sbFgAUlHzUxro9ACksm2wAINArBIADgBhaNp1", "1sBsDFUa+gAIPArBIADgBhWKn0", "Bvh4Mg2wAIRAqGwTXH6cY9QAsawAHtgLhsE1R+nGPUALgBg2Fmz",
  "KPawroGQmfNgpCIAL2sK6BkJHzYKQiACCwBkgYYEYFJvlGCXM/yAKQiADGBKEbAAhMDsCnhAARABi5Qo1", "DYNg0HAMYJgpN8owS5n+QBSEwAZge1kowKZCfZsE0ZRgUyE2bBCoHwUEAARABiYOo1", "GwbBSb4tglzP8gCkKgArApwEQArOgABC4EAABPFQQADABh2Lm1", "b2B2AxgwY19AAQyBa8UABMh2AQADABhZsn0",
  "BvwfBiGCNfQAENgWvFAATYTABg2Dnz", "CYNgDgOw+BOA3tZKMCmQn2bBORge1kowKZCfZsE6GUYFMhNmwQ6B8LGAGgYBiZQo1", "BuIHQdAMDQRBKDdQbmAGgYBh1nlU", "N+D4Ma8UABPEYGvoACAIC14oACYg+GgYBhWsnz",
  "BMAwfB8GNeKAAmQzA19AAQDAWvFAATMHwUDIAEABiWsn1", "2DYHtZGcCmQn2bBNhWB4FgbMUABNh2kymQlmwPvAaTYAD7wFRYAEABh6Lp1", "b4eD2sjOBTIT7NgnQuEg4NmKAAnQyEhYAEABhVqp0", "DXtZGUCmQn2bBPhe1kowKZCfZsE+GMCmQlmwPzAWvFAAT4XDlAAD8wElEABgxilz",
  "BsFh8HwYAAAnIAACYgqcEQAnIAAQLAQAAE7B8HJAAABhXsm1", "G2D2sjKBTIT7NgmjYY9rIygUyE+zYJmC9rIqlBxTIT/dgmi9rIygUyE+zYJ6DGUCmQmzYIGgPhYBoABhYwpU", "G2D2slGBTIT7NgnjYY9rJRgUyE+zYJqC9rJKjBxTIT/dgni9rJRgUyE+zYJ+DKMCmQmzYIHgPhoABg5Qoz", "9rJRgUyEns2CuPwfBjXigAJkIAACcteKAAm4LVPcOQAmQtfQAEEQFrxQAEwgRAAABg2Dn0"]

private def bank92 : Array String := #[
  "G/B8GKssigABBMBGF8JBg2Kmz", "RMEwbAmSMKOkANFpBjXkqV", "N7A7AYwYMa+gAILgObBokANFpBi6Mn1", "b8HwYhgjX0ABBkBTwkANFpBiZsn0",
  "CdCmQlmwPCgF7WRpApkJezYKS+hTISzYHhQCUg3GQmi+3h1KANCmQkmwPCgFtAoACklINyjITRf7w6lAGhkJNgZHwAmI8AcFpBjVpqV", "lwXA9rI0gUyEvZsFETgOBtAoACiOvayUYFMhJ7NgrKKPABUFpBjXLqV", "BIZ5mDh7UN6G7lDADqkAQAAE8gfK8AcFpBjWnlV", "ZWBWA9rI0gUyEvZsFCEsAsBtAoAChDq9rJRgUyEns2CuOKo8AcFpBjXLqV",
  "araBaAMBoBoFrIN5BuNSxOOEyMn0Co8AcFpBi1nnV", "GvayMoFMhL2bBShe1kowKZCXs2ClDGBTISzYHjwC14UABShpQAA8eAXBu4NwAAEzB8AcFpBiXCl0", "9rIygUyEvZsFOF7WSjApkJezYKcMYFMhLNgeRALXhQAFOEAAApIAABThAADyIBU4EQApPDfhuAAAmoLgAFpBh6Cl1", "Ne1kZQKZCXs2CggvayUYFMhL2bBQQYwKZCWbA8mAWvCgAKCCqIoAAeTAPDfhuAAAm4LgAFpBh1Cl0",
  "bUFQZApwRACYoDkEiigtg3sG9pBhSChz", "GuE4NhQAELQGMCmQlmwPLgGgZCTYGTEANpBhYpoS", "bRUNhQAELwGgZCTYGTMANpBhVpoR", "DWvoACGICIN8QXhvQ3sG9pBhUEkw",
  "xsdGsGCBocINxBvMI4AKUZNChj6Op1", "BrGx0awYIEINxBvMI4AKUZNChj3Mp0", "G0dGMGhiDeCyJUMphIaxx//8hixIN3BADsEAbDIYBiVHnT", "F2xjBoEFh0UU4UACjIYBjZqqV",
  "DWNj0LD0KKYUACjIYBi1qp0", "Deg6AYGg1obwWRLhlMJDWKP//kKFhQbjIYBh1nlT", "jAzAjAKwDqCYCsA1QLgMkkcAOgBjZMn1", "3YNIDsNID8IRYAD1YBkkcAOgBi4Lo0",
  "BmBmAAAAUkMBQ2GEhr3H/8ZRwAjYZDXrt4ZRwAuGwwkNeo//jKOAFhkNebgyjgBUMEjQOgBjWsn1", "DYNgAAAKIjBMC4HtguB6ChgcAOgBi2Fn1", "Bowa5sGMMWBgcAOgBiZwpU", "0wTwTM4cAOgBh4PpT",
  "DhsGwRngAAnKwESNxkNmvt4dqgDYeCSDdNfQw7VAFRdAAOgBi3Lp1", "BoIAIAwRAQ3gsiVDKYSGscf//IaCpwRACYgkMSDdwQA7XAFdAAOgBiZnnU", "bBsEZ4AAJ4rAAAAUlYLBTgRACk+FJsAB7kAqNAAOgBiaLp1", "DfDwjPAABMhcFXDgQkNAAOgBh1qp0"]

private def bank93 : Array String := #[
  "2MsAAE2FlZAeBTgiAE3B4bwIkZTIaxd28QGBcWwNQ4DCBjRilz", "DdwLOKNQ4DCBi4poS", "N6CQiNQ4DCBi0koR", "GsMI4DCBh2kkw",
  "2DYCwK1gOgOqG9DdwcY4GBgChjVDqV", "aWAWAMB0BrKoZDCQ1Ljt/5BGhusiXDKYSGsUf/+PjgFyhgB3OAJjgYSABiTjlU", "woA5gMOgksKVYGgABh5JqV", "BuYGYCYAwKmCGOGgABh2kk0",
  "aAwBpgBgeXBcFhOGgABhZQoz", "GgYBrAmhocWgABg4Moy", "EsBywGx2siXDoYSGzUf/+PogE8ClgpMZVLIYSGpcfb/yUuHSASABiaKp1", "2cDnA87WBIKcHSASABh1Dp0",
  "bnmYUgLKoZDCQ1Ljt/5AwaG6yJcMphIaxR//4+qAXKGAHeoAyASABhTjlT", "JgmDYOgkWClOAWABh6Jp1", "2YJg2DoJFglOAWABh0kp0", "BvYHYCwamCOAWABhWkkz",
  "pPAACXDKeAAEuGaAAEuGE8AAJcIwZEjcZDZr7eHfoArB4JIN019DDv0AZbEjgABiXLp0", "BgnAJwEmBgAAJo0N5rSRw2iYo/9OQFAXKGAHf4A+GswAABiTjlV", "MDAHAPYLAAAAojW554wAABh6Op1", "BrDAUB+HGtJ4wAABhXEp0",
  "aAABJwXgEG8yiLIN3BADgKAEwAABg1nnT", "BowcilgLBnhGDAAfnAMAYroS", "BphnA4IICEAXLoR", "Fg7JgNZEuHQwkNko//8frAJYDh02A4IVe6DgCBkaKpV",
  "Brh2WBtAcFPAIVe6DgCBj1qpU", "BpYEwFQGRLlGQ2O7g4HgBrAYVe6DgCBjVDoz", "aRzgLKoZDCQ1Ljt/5B4FG6yJcMphIaxR//4/iAVBuAACJDe6DgCBi4nlS", "MFg7LAzgp4JQAASkwQqQrDgCBkWqpV",
  "aMAQcwaYGRI3KMhsF/vDgqAEsBJBuVBfww4KgB2AQqQrDgCBj1qoU", "BDsMQ0OBhwAAAKTEDDhCpaDgCBj3LoV", "NWDAAAkQqzgLKoZDCQ1Ljt/5C4FG6yJcMphIaxR//4/yAVBu5QwA4MgBAABEQRCpaDgCBjZHlU", "DTgsGgYuAAACTDipaDgCBi3joz"]

private def bank94 : Array String := #[
  "DaWoFlUMhhIalx2/8hsCjdZEuGUwkNYo//8f9ANDdyhgBwdACAACKgyABg4HlS", "DAdg2B0GwHwaB1DehvOCh3g4sSChj1Dp1", "BoOAYJAH4JoR5w7wcWABiYwpU", "BtDQZoGjeCyJcMphIaxR//8hSArK4ZDCQ1Kjt/5AEBUG63DEo6ZGQBAQAARsHwcWABh3HlT",
  "EOANDgDUMqAPwYtwDzhRykhgABi4JpV", "DYsAxg1MAMAABNFG8FkS4ZTCQ1ij//5C0BOBQbuUMAOE4AQAAR8FykhgABiZnlU", "bHAZhqjeCyJcMphIaxR//8heAqFDdyhgBwpACAACIQKkhgABh3nlT", "GANINIDAAABMhRvBZEuGUwkNYo//+QxAdChu5QwA4VgBAABEYHxZeBgABi3nlV",
  "G5eARI3GQ2a+3hwtAD8CSDdNfQw4WgBxZeBgABiXLp0", "BGAZwcZAGYAAAJ0KN5rSRw2iYo/9OQ1AVChu5QwA4XgBAABE4Hw1+BgABi3nlV", "MEwMmA1wHAAAAojWzQAATIfPeBgABiaOp1", "BrCwZYG0FGtTQAATYfeBgABh3Ep0",
  "2lGA0AQbwWRKhlMJDWOP//kOwExZBu4IAcNQA+BgABhVnnT", "DeNwIZkNguXhmxADRgABg1poS", "GFg8gLAxBvJZEqGUwkNY4//+Q/AZDAAAloMg3cEAOHIAVOaoAABiVnnV", "G8GDwZ4HaN5LIlwymEhrFH//yAEA8UN3KGAHDsAIAAIzAuaoAABh4HlU",
  "FIMAB46AM4MAB46AIAABSYwYADx0AUkG6C+hhw9ACyDAAeOgCkg3Kgv4YcPQAwIAZtwAqJCwABh1loV", "VgVgAAAFEcLAIkbjIbBfbw4fgBWAAACRDuKKHGgABiXLoV", "LguAAAApihwacDgAABJhVRRQoAABh1qoV", "3gl3AskgABKhpQoAABhZppU",
  "BpHQSSQAAlw0oAABg4JpT", "aIqwpgYIAWkky", "BuoAAAQnAQQVLBuASChx", "BvhjcAAPKwB4cG9IKAXClw",
  "XZhtAGBkSNxkNgvt4cTQAzBokg3QX0MOJoAZRRr58CowCBlXLoV", "DYOANMDcCzMClGvnwMgCBkZppU", "asHQSbBWvnwMgCBj4ppT", "DdgGAZVLIYSGpcdv/IEKijcQyGpW3vECFPnwMgCBjWkky",
  "IAgBAaBQhPAACU0xoY58gMgCBkZOp1", "BgYBge3A4MWFhYpY58gMgCBkaSp1", "DVgWBcDYLCEsAAJY1xY58gMgCBj5upU", "1wcGg8OISwAAkQ058gMgCBjXEpT"]

private def bank95 : Array String := #[
  "NhHAACTCyvAIN4AAIGCMqlkMJDUuO3/kDBkG8gCBhVHnS", "MA+FgGDxNDQSkVdgACBi6Rp1", "DQMA+FgxNDQSkVdgACBi4sp0", "BuwNAMGRI3GQ2K+3hxjACsCJIN0V9DDjGAGVdgACBiXLoz",
  "NeAhvAABCwSUZVLIYSGpcdv/IWDINxqWJx0yMhYNgACBhYnnS", "LYFgO4NsDnAABKa8Ow9DFPoIACBj5Op1", "NtgWA7g2wOUAAEka8OwzFPoIACBjZupU", "B4eAAABSTDAAAlicDg0FIYpQIACBjVqo1",
  "bMEwK7gQjgABIhGZDYLl4Z5wA0YpQIACBi1poU", "EwTBuBZChgABSa+xinAACBjYpqV", "WFhvQSQoYAAURqxinAACBi4JqV", "DRgGCETAACmOoyqWQwkNS47f+QSBUUbiGQ1K294gkChinAACBiWkk0",
  "GgAASEGEcAAJCC8BDeAACCwIAAEpBGVSyGEhqXHb/yCwMg3GpYnHTIyCwKnAACBh5HnT", "NMWQIbwAAQaBsUZVLIYSGpcdv/INAiDcalicdMjINAiBg4HnS", "woKFYC6TcMhhIalR//49ZAEsCQ4MWlDwAaBi6Op1", "GlAUATgBpwGR1mlDwAaBiZKqV",
  "04CNOA1lcMhhIalR2/8gbANDecRlcshhIalR9v/JYuUMAOPoAVDwAaBh0nlU", "Bqh3AQ3WVwyGEhqVH3/j18AQAAhUCsrhkMJDUqO3/kDoBkG7ggBx/ACpwiAEiHwAaBhYnnT", "IJSB0gdwSBwTQAATmtGCAAaBiXEp1", "BpwHByAsrhkMJDUqO3/kEIBobzkMrlkMJDUqPt/5KhcoYAcgwAmCAAaBh0nlU",
  "DdYRYAATxuAhusrhkMJDUqPv/HsoAgABDYFZXDIYSGpUdv/IIwDIN1OEQAlwiAAaBhZHnT", "hGk1lcMhhIalR+3/k5hSayuGQwkNSo/b/yc8gLK4ZDCQ1Kjt/5BKAaG9JjK5ZDCQ1Kj7f+SEFyhgByHACooAAaBh0nlV", "0AABNEAABNhhFgABNhuAhusrhkMJDUqPv/HtIAgABD4FZXDIYSGpUdv/IJwDIN3BADkSAFThEAJGCoAAaBhZnnU", "N1pdAhusrhkMJDUqPv/HtYAgABAEBWVwyGEhqVHb/yCkAiDdwQA5FgBU4RACSg6Bg4HnT",
  "B8GYPgZDeCyJUMphIaxx//8hTAIAAQDAbU4IgBORBu4IAcjQAqcIgBJwfBYhgABiZnnV", "3YNsD0NG8FkS4ZTCQ1ij//5CqAVBu5QwA5HgBAAAlIIhYhgABiYnlU", "34MwfAyG8FkSoZTCQ1jj//5CuAQAAgOAqcEQAniIN3BADkiAFThEAJWDYhgABh1HnT", "CwO2BYD6DbA7qG9DeTSRo4sSChj1Dp1",
  "2DAAATRGBsD1G8FkS4ZTCQ1ij//5C2AVORACBYCAAAmwqDdyhgByVACAABLwdJGhgABiZnlV", "BvhqcEQAniYPBkN4LIlQymEhrHH//yF0AgABA0BU4IgBOhEG7ggByXACpwiAEggZGhgABh1HnU", "Bvhkpg8GjeCyJcMphIaxR//8hfAKnIgBA8B5aG7lDADkyAEAACQwOhgABhXHlT", "BR0GDQdo3gsiXDKYSGsUf//IYQCpyIAQRAQAAExBobuUMAOTYAQAAJFAyEhgABh6HlV"]

private def bank96 : Array String := #[
  "bR0GDQaN4LIlwymEhrFH//yGMAqciAEEwEAABMwaG7lDADk6AEAACRwOhzVwqatHgBl3HlU", "C48A7U4EQApJhpYAaN4LIlwymEhrFH//yGUAqciAEFQEAABNQaG7lDADk+AEAACSQLglnlwqatHgBmXHlV", "0AABMhLAVLAWBTgRACiMosAB8CAIlnlwqatHgBl5Lo0", "KSAAAmwlgAAAFMSwFgU4EQApjSLAAfBgC4OaHlwqatHgBl6Lo1",
  "GqgAAJ0JwEpwODQUaHlwqatHgBlVqo0", "BvHLuBDMhsFy8MCEAGnlwqatHgBk1poT", "LgTQOCjOBwowAAE50JP8eXCstHgBl1koV", "N43AshNgABNGv8eXCstHgBlYpp0",
  "gAAApMImAAFJ6CSE2AAE8a8eXCstHgBk6Jp1", "0hXoJITYAATIa8eXCstHgBk4Jp0", "DYRYAATYWVTgiAEzgSDhUeXCstHgBkWkkz", "bqApwiAEugQAAhRAPQqWDeXCstHgBjyChy",
  "3wAACFYDjcAAPlQBU5EAIVgPDg3AACFMAistHgBi4Clx", "0QtBcbgAB8uAJHDeqBdHgBhVClw", "1A4GANjuDKk1pwADXhi3Np1", "0BgDMNw2GEhr1H/8YGoALHQ3cN5hIaxR//GBqACjgHpwADXhiUnlU",
  "DTDUNhhIa9x//GBuADwYSDdwQA5egBRwADXhh4HnT", "CBAMOEcFDnA0ckAAHhh5Jp1", "BpgBgGxuGwwkNeo//jA7ABzRu4bzCQ1ij/+MDsAFUDAAATRobuUMAOYIATKAAHhhzjlU", "NAgDB4DD4AAAhQ6qAAHhhSDkz",
  "GsbhtB1Enhg4Loy", "GCoDODcNhhIa9R//GCCACoaN3DeYSGsUf/xgggA4qB0N3KGAHMcAMoOAAIBh5nlV", "BsDgG8BhjwAABAwaMABghgAiOAAIBh1kk0", "0qA3DcNhhIa9R//GCKADRo3cN5hIaxR//GCKADlDdyhgBzLADOAAIBhUnlT",
  "NBAuAbDIa9dvDBHABThuAAH1oAoIBg0ily", "GwAwDwKw7DzjKJsAABiZFp1", "BoYFhgYAAAQsEAACSKKJsAABh5Ek0", "CjAOjAPDAOcNhhIa9R//GCaADuBQ3cN5hIaxR//GCaAC5QwA5pgBUUGAACBiTjlV",
  "0oAbSgBjAxuGwwkNeo//jBPABzobuG8wkNYo//jBPABYUG6igQANUBi1nlV", "OWAPlgDSwDouAbDIa9dvDBRAB5A4bgAB9uAOqKPAAUBiRil1", "BlgHlgG0GoDDIa83BgpgAtAw33UAACSg2DdRQoAABhyCh1", "DfgeC4IwzDzmVQoAABhZppU"]

private def bank97 : Array String := #[
  "NCCQ0JjY07XGgABh0kpT", "bIMJIAABBIExQAGCyADYugABg1Eky", "GpdBkGgABg3uoR", "DQQYBwYB2NhkNeu3hgugA43AAD8MAWOG8oAPDXhiaCl1",
  "HAYZhgAAiiobDCQ17j/+MF8AEhuobzCQ1jj/+MF8AHgwkG7ggBzlADvlAADXhiZnnV", "0IIYDhgOxsMhr128MGEAGjG4AAfjgDw3lAADXhh1Cl0", "DWNjAABEhUNhhIa9x//GDGACQ3UN5hIaxx//GDGACQwIN3BADnSAHXhhTjnT", "LAwY2NTiIARYXDYYSGvUf/xgygAo3cN5hIaxR//GDKADwAAAnNDdyhgBzrADKDkAAHhiXHlV",
  "H4H4GwWGLB8G5IkAAHhh6Jp1", "DQQAQPDhHAIEkAAHhhVpp0", "N+D4HguBTgiAEyEAAIbAkvhgyDkz", "BQ4bhqcRACJguGwwkNeo//jBtABRu4bzCQ1ij/+MG0AFiihu5QwA55gBvKsAAIBiXHlV",
  "DoOgaCoNTFOAiAFZmAIAmiosAAIBh6Dp1", "aCACBOANhkNeu3hg4gApw3AAD9cAUsAAIBhUil0", "GtA0GoDDIa83Bg5gAkMNyLBuIBgyChz", "BYLBrB3ANhkNeu3hg6gA43AAD9sAQAAE5cG+SLAByABiXCl1",
  "DD0D0AAAEdBUNhhIa9x//GDuACIN1DeYSGscf/xg7gA6i1DE44TIydDI8ASABh0nnV", "Dfg+B4Lgs8K8ASABhVpp0", "a8DwbgYAAECwElAAYPYAIiyABg3Ekz", "BgGBkBJgCAJzMCAIGgMwBAE2FTphGAJzMgBg+gAzAEATMHzwAABhUkp1",
  "B8HwPBcFnhTpgAAKyIcgAABh5pqV", "HwfA8FwWeGyqkgAABhaJp1", "BrwPBuBgAACZCAAEEwEAABMQVOCIATIQAGEGACAAAnIMgAABg5kk0", "bISHQIygABBUBMUABhCgA2KAVEkz",
  "BoAAItAynEQAi0DcGwXAAYvoS", "BrwtoeGgAXqoR", "aobDCQ17j/+MIsAEbDIa9dvDCLABcNhhIa9R//GEWAD4MMhrzcGEWACAWsnw", "BgUwBlMAeoBHLKocTCQ2Djt/5B0BuDgQrXaEdHIABlYOo1",
  "Bo2AY2AbHQAABBEIGg1lUOJhIbBx2/8girXaEdHIABk2Ln0", "DAwcCG8kB84ByDdwQA6LgBqBQrfKEdHIABlYHnV", "LALAzAAAAKIqHEwkNg4//jCTABz2YFlUOJhIbBx2/8hGA0wKFaoEdHIABk6Qo1", "04Dg2DVQ4mEhsHH/8YSoAKdgsqhxMJDYOO3/kJQGsFaoEdHIABkYKo0"]

private def bank98 : Array String := #[
  "DQ4DMLg3AAACE4CxsYADCXAB41wZYDXhjZEkz", "GigbGh0AAAQpAcwAGEyACQZYDXhiVEky", "BnAc4HOBjgeZDeYEG7ggB0hADWA6AAYBiYHnV", "BqaewRgahxMJDYOP/4wnQATgsFlUOJhIbBx2/8haA1gJhIAYBiYLo0",
  "Z3ZRuMhsF1vDpKAEAACWNGNwAA8CgBAAAKTw3tAmGgABiYil1", "24LghASQZVLiYSGwcfb/yRCRQ3XGDhlMJDWKP//HgcAKomGgABh0nlU", "JgGJgHEBgoaOAQJYEw8AaBi1pqV", "BqhqGYXBkDwAABDUBVEw8AaBiSDk0",
  "TIBzIB6gFcZDYRuDpaAFw1AYbkWDfwJhYAbXhjyCh1", "NuC4IgKNxkNgut4dLwAgAASEFOG4AAeDwAoJhYAbXhjUil0", "OBNPYEkGVS4mEhsHHNv/KYqHEwkNg4//jCrABSQZVLiYSGwcc2/8pNgsqhxMJDYOO3/kOwGsLAmHgDXhjYLo1", "BrGx9AxodAAAEPQFUABhWgAkomHgDXhi1Ek0",
  "G7BsAAAQKBAAAk4KSDKpcTCQ2Dj7f+ScG4FlUOJhIbBx2/8gUDcAmHgDXhi5Mnz", "Bvh4AABA4GRdBZVDiYSGwcdv/IHA6HgDXhh2Kny", "GwgACCQJRuMhsF1vDpyAGgBAEAYBK4yGwjcHTkAPgDXhh3NoR", "XAc4HOBgAAjKhsE9x+nGFqACQ3kuMFDKYSGscf//IQIAsCDdwQA6dgBpAYBhaHnV",
  "aXAc4GAACKKhsE9x+nGFuACQ3kuMFDKYSGscf//IQYAsCDdwQA6egBpAYBhYnnU", "YGwDGwDAABHFQ2Ce4/TjC5ABIbyXGChlMJDWOP//kIUAUsQbuCAHT8ALlgGgHhiTjnV", "Fg2A2BhwcFBpgA0ABhXjp1", "NNAAgAIBTiIARYXDYJ6j9OML0AEihvJcYOGUwkNYo//+QiQB10ABg0nlU",
  "DfDwUNgnuP04wvwAWPYADxKAFw2Ceo/TjC/AB0ABg2Fnz", "Y8zADzMAORgDpAACPDcGVQpYA4ABh3JqV", "BsjAHIwBgAAiIJDeS4wUMphIaxx//8hHgC4GEg3cEAOpIAeBAA4ABhaHnV", "DZMA5MAwAARMEhvJcYKGUwkNY4//+QkQBoYEG7ggB1LACQ4ABg5nnU",
  "Tgc4GOBjgYAAIqCQ3kuMFDKYSGscf//ISYAsCDdwQA6mgBnAAAYBhXnnV", "HQdBCBCApxEAIuCAAAURIobyXGDhlMJDWKP//kJUAdsAAABg0nlV", "N2DYJgAACAICYa3AAAAnQ3AAZsn0", "N8PCwAACAYCxocugAWKnz",
  "aBoPDisEpFgHgaBiZpqV", "GDYNgQAAIDgJglwbIsAAaBh5sn1", "NfAfAsM+BMsAAaBhXpp0", "LAwDgMOA1OIgBEYHNG8lxg4ZTCQ1ij//5ChAHgAABMhobuUMAOrYAbRzsAAaBi3HlV"]

private def bank99 : Array String := #[
  "D4D4FgAAAURxYPg3DAAAHhhaJp1", "bEEQcao4BAnhg1pp0", "DXgeC4MgU4IgBPhAACCsA8vhgyDkz", "BoDswDswDAABFYHQIbyXGChlMJDWOP//kKkAWLEG7ggB1jADWYBwDaBi6HnV",
  "NGgOzAOzAMAAEWgdAhvJcYKGUwkNY4//+QqwBYEG7ggB1lADWYBwDaBi1HnU", "MA1CpgDqYAwAAReBIbyXGChlMJDWOP//kK0AWFOBEAKSIN3BADrOAGUswAqAIBjVHnV", "C5MA5MAwAARiBU4CIAVkhvJcYKGUwkNY4//+QrwBYU4EQAoiIN3BADrSAGMGzAOAIBjVHnV", "XsmAcmAanEQAjMCqjeS4wcMphIaxR//8hYgCwAAAUxobuUMAOtYAZSzAOAIBi3HlV",
  "G7gbgZcCnAiAFCEAAINwCSgAMOcAGzAOAIBiVkk0", "EUA3gAABG4G4JLjBQymEhrHH//yFqAJgYSDdwQA63gBpL3QADaBjZHnV", "CQ2MjAABWQAARyB0CG8lxgoZTCQ1jj//5C3AFhgQbuCAHXEANJdgADaBi6HnV", "DBwCwDCwDU4iAEdgWNG8lxg4ZTCQ1ij//5C5AFjaG7lDADrmAG81LsAAIBjXHlV",
  "1sBsCsA0CYoEAAUIY1LsAAIBi1pqV", "DdwNwMuBTgIgBXEAAIQQDqAAw8QAZLsAAIBiVkk1", "2IIgOClThvKMBlMhrF3bxC/AFLsAAIBh0il0", "BuoGoCcEMNyLBuIBgyChz",
  "IPDwuCzwpQA0bgCBi3pp1", "wOgOgAAAiOArgCDeS4wUMphIaxx//8higDqLUMTjhMjJ+C4ADgCBh0nnV", "BsuAuApxEAIkgOQUUN5LjBwymEhrFH//yGOAK3DEo4TIyeLgCBhTjlU", "xbAdsBqcRACJYDoWjeS4wcMphIaxR//8hkgClDdbhiUcJkZMhAAAKTYASABhaHlV",
  "EeB4Lg2zwqQASABhVpp1", "G6gagJUDDcjUAABM4GwbyABgyCh0", "buBuBlwAABCmAeUABiBgApCyABg3Ekz", "4DgvYEyworBwJAMgCBi4NpV",
  "6DoIyMAAFZ04GQMbyjAZTIaxd28Q0wBAAATMFwbiAAMgCBiXCl1", "BwAcBKAAEVwEcDIbJdvDEJABkp1EAIrgNICAIWQDAyGyNwYhIAIhoAABhYNpV", "cBwbBqZYSFYCAIEgCBiYwpV", "GAYIyMAAFZ0AAEWwF4BBvJcYKGUwkNY4//+Q2QB1AAATYZBuYAEgCBh1HnV",
  "wMAgCAAAEXQEhvJcYKGUwkNY4//+Q2wB0AABOhEG7ggB2VAC4AKACBh1nnV", "UFBcBcBTiIARfAdVobyXGDhlMJDWKP//kN0AXKGAHZcAOgAACBhTjlV", "0A0DwWocBRcdOnIYwCOEVhQxDGAVuHAUVHTpyGMAxIAYiYAJgLAABhYFo1", "YBgOCS4wcMphIaxR//8hwgCQpwRACZgqDdyhgB2bACrI2TgAUBi5HlV"]

private def bank100 : Array String := #[
  "wMNU4iAEZQFQlA0byXGDhlMJDWKP//kOMAVOCIATUGhu5QwA7OgB1UMIhz4TA4UBl1nlV", "4Dg3YBFywjIwAAVxrBRQhz4TA4UBlYKpV", "DgODYNjIwAAVMHFOAiAFZsCWsFFCb4TA4UBk5Qo1", "NQNQEqBTgIgBWhYb7SgAAJhgNg3UUJvhMGgBkSCh1",
  "3cDcDLgAAAT0EAAIbwCAAAmsCpwRACeggAMR8AEAABMUBUJvhMGgBj5kk0", "b0HQJoeKAAEOIBaFAAYkIAI4KJvhMGgBjVEkz", "aAACOIDCAAIGQDinEQAjiA0AIAhzANvhMGgBi4toS", "3MFhAAEDYBSgBAEOoBhMGgBh2qoR",
  "GnQKQ3xujfuBWG+gBg2Imw", "YIXmBiFYHfQZFwfhyc0DaBABjYpp1", "3bgD0DcA8b2gRI3KMiDV/vDtiAEAAPSIAaGOG7ggaBABiRil0", "DDAPDAPAwOyU3lisiXDYYSINUf//8pNCOeABABiZpo1",
  "G9gawauYxmOeABABh5Mn0", "G4wGgwcleABABhVpoz", "DXDRMRBABg3Mny", "DVBZEuGwwkQao//8emwAuGYSINUffxiagAkEWVLhsMJEGqP//kOFBABg4Ekx",
  "DSA8FADwUAPJgDqsZIYAQCBjVpo1", "BpYBYGwUN7wOMAAEUfgLEiRsMiDV7t4iiZIYAQCBizjlU", "HAcHgmQEfAQJpkhgDABi1DqV", "N5A5ACBTgRACiOoCrGkMiCWbg9RgBsG5khgDABiSCh0",
  "BowewGYewGwYOEhgDABh5Mnz", "EwWDFUBmHbA4eChmaADABi3qpV", "BrG4EAAAmjRmaADABiZpo0", "KQAAFJlTAAApOdBMAAAJ41IaADABh5po1",
  "1XYMMMYYm8sSJGwyINX7t4mQuaADABh5Mn0", "BudBMMtaADABhZJoz", "DfBGEzDABg2Dny", "BrBAzIg1cvDFNABIIVI2GRBq7t4gcCxpDIglm4PWYATABg4Ekx",
  "BgNw6YDMPG9YGAACMgAB61ADcNyg/FOC4gACBj3il1", "NFwDDgMwKDoykFOC4gACBjWLn0", "G1DfwXAAABHwUcoYAd2QAuC4gACBizjlT", "SBgHAbBQb8B+GRjnBdQAaBj2Dn1"]

private def bank101 : Array String := #[
  "BvHAGYdDfFANjhwNyhgB3dADfjwAaBiUnlU", "DaMbtQGQAACNCWI2NcshhIglR//+RKBI2NG5RkQSv94d3wA8N7wAaBhZClz", "CwzA9g2Nj0gMw4sAwwPOTdCg4ABi4jpV", "2mAzDUExwDroNoPdCg4ABiWqp0",
  "B4DHgMwuAwAAAKS7dBgkABi2Dn1", "zA8wNjMMw5YDGDzIdujR4ABi4rpV", "kJAcD1QwAACmOSrt0aAABiWLn1", "GmGjclYwAARiBhwMAABOhUG7lDADvWAEAABMwd0aAABh5nlU",
  "1jRvmAACMwMUHy0N3KGAHe0AKi6AABg3nlT", "DVDaYSIRcf/xi0gA1lwaAABg3Noy", "EDAHAwB0YB5ABgGMGWB6GhKAAMgCBiXLqV", "bRgHRgGMHw3FgMAAEQgQAA9pgBnBuMgCBh3Cl0",
  "FGAdGAYwfg0FIAAJY8URoAEgCBh3LqV", "NGDGDAAAkQiDd4FOIgBHoGVIkG8gCBhVHnU", "FCxgDsYA4wN5YrY1QyGEiCXH//8kwgAAicCWI2NUshhIglx//+R+BY0bjIglfbw78gBcG+GAAbgCBiXCl1", "YMYMAACVCIN1wLQAACiLggB37AC4ADgCBh0nnV",
  "BhmGAABLhIbtApxEAIhgMAAAUx0QbuCAHf0APgAACBhVnnV", "DVwFwFOEQAkINDfwJQAARFAUcoYAd/wAiBgzjlU", "sOwwAAJGCQ30FOIgBEcBLFbGuGQwkQSo///IvApgg3cEAOAEAFTgRACk6Bg6HnV", "DbDAAAkoJDfQU4iAESQEsVsa4ZDCRBKj//8jECmCDdwQA4AwAVOBEAKI6Bg5HnU",
  "ZMAaMBowG4cNwAARmBAAD3KAF5YsaMhkQSvu3iTguDcw/ABjgYBiVCl1", "BtmAdmAZgpwIgBREYN5YsaMhkQSvu3iUgqgAMYEAF5YsaQyIJ7NwlIJjgYBh4Ek0", "owDowDGDBApAABKwaBAAFJphNAAcNUBiXuqV", "VQHVAbhw3EgMAAEcgQAA91gBRwb7oADgYBh1Cl1",
  "0wzDAAAl4Ig31U4iAEUwGU4EQAowyDdwQA4DQAVOBEAKcLgYBhVHnU", "lANOA04DoxupwIgBSQAAR6BAAD3eAEAAApLyxUxo3EMiCV/+8SCB4bqGIALWABh3il1", "DTDMMAACQwIg3U4iAEVwFTgRACiKnAiAFOGQbuCAHAiACpwIgBQwbWABhVHnU", "DDMMAACRQIg3U4EQApKnEQAiyAynAiAFMVOBEAKCDIN3BADgTABU4EQAooKgAWABhVHnV",
  "GmGYanCIASOBobqgAAi2AxKYqg3coYAcCoALi2ABg3HlU", "DDMNThEAJJA0NwAACkyAAAFFBcoYAcC4AIAABSQRAA4ABhXnlV", "NY2MAACSwJDdTiIARfAZVTgRACjgiDdwQA4GQAVOBEAKWC4ABg1nnU", "DGxgAASaBIbqcCIAUlTiIARhAYAAApipwIgBSQRBu4IAcDYAKnAiAFNBEAAABg1nnV"]

private def bank102 : Array String := #[
  "axsanCIASeBRuqSgAAjGA1i0N3KGAHA6AD4rgrhgABiVnlU", "BrAAAEogaU4RACUQOXArhgABh5Noz", "BuTC0mgrhgABh2qoy", "aoKcRACNICiC0grDINsACG4ChgABg4Mmx",
  "CUI2ABDkBWocBRcdOnIGsAI4RWFDEDWAFbhwFFR06cgawAxAQBGbAABg4Foy", "GDhtMJEJqP/4xoQAbgjQONAORTDw4ABi2qp1", "GOHAPK2nAM4OOA5JDw4ABiXNp1", "1goCPQJw2Ceo/TjGlABkJDw4ABh2Kn0",
  "B2AMCnAiAFJ7AAAAKSk4PJIOAABiaMn1", "bj0kLNTGjdIyIRX/+8URp6SFmxo5GRCK/u3iiOgmhJIOAABh5Np1", "DfgMFOBEAKYp8GtRIOAABhWJn0", "0bTIhFdvDGtABUCCEZBtgAQDgGUWGRBrNwfEwAuAABg4Mmz",
  "Brgxo3GRCK+3hwagAjaZEIrt4Y14ALGjcoyIRX+8ODUAFBFiAgCJguAABg4Loy", "DAJQDyjg2O9CQwMEgHhi3Np1", "TAMww6AMwAABFwegQcDAAY2YAOyGBgkABiVEk1", "BphOB6BOBIGBgkABh2Dn0",
  "GwaoHj0kLMbGqXIwkQi4///5SavA2Nw9GBhIABiWjp1", "DWMdANgAAEdB6DBwM4MABjcgAkGBhIABh3kk0", "Bhj0kLMbGqXIwkQi4///5TGnpIWY2NUuRhIhFx///yksaXByGDgoABiZNp1", "dgMdgYAAAURcNgAAChDIYaAABh6Mn1",
  "BvwZ8Ca0TKYaAABhWJn0", "BqhtMJEIuP/4xwQAVAhcouGwwkQao//8fJwAoyDbAAgbAKaAABg4Mmz", "aoKG0wkQi4//jHDABUWKFiAgCJwLGuMiEc3BwkgA6AABg4Ooy", "TAOGgDhoAwAAJSIN5DQPHBADhLABwSQDQIHhi3nnV",
  "DDu0AABFYFhjrAAY44AOiSAaBABiVkk1", "G9gdgMZiKGwT3H6cY5IAOSAaBABh3Mn0", "NDTAPTAMAACWg43iOURuUZEGr/eHCiACAAHzEANAhw3EMAGBABiRil1", "dgdgMAAAFEczcwRwABABh6Mn1",
  "N+D4M1RERwABABhWJn0", "DoOgsAAARqBzTQzAAY6IAKeAFDABh6Ek1", "+D4MRhKM1QADABhaMn1", "34PgxGEoxQADABhWDn0"]

private def bank103 : Array String := #[
  "FAIAAAJJA43CAAAApIAAfPQArIB64B8N5IDcbAHkkABjZil1", "HwfBlCYgedrjYA5gABi2Ln1", "BKbAAArO0gAAlINXBlwDYA5gABiXNqV", "bSnARACs3BlwTYA5gABiZNqV",
  "BKbAAArO4rWgmhYA5gABh2qqV", "NYUFOBEAKGDSmKjINsACDsAo5gABhYMm0", "0wAAAkECwAABKoFThEAJBAwAAEhQGICAIjgM5gABhZQoz", "DWBhcuFhwWICAIkgM5gABhYKoy",
  "NIbthQAEIIBxujcsFgBAEFmAFhu5gABhWooR", "EoRsACEMArUOAouOnTkFqAFsVAARkcIrChiC1ACtw4Cio6dOQWoAYkAMekAFxgABhYFoy", "WZEjkZEIr3bxFEZkQiuXhj1gAlIkcjIhFc7eIokFaRI5GRCK928RRKwiRyMiEV7t4iiQQqRyMiEV3bxCKAZRIZEEs3B9RADYUKWANi4Ekz", "GuBEjcZEIr7eHDmAC4NioACOJEjcoyIRX+8OHMAEZkQiuXhj2gAquAABg4Loy",
  "C3DEo4TIyaKgoNioACJDqhmEiEXH38Y94AOpEuMiEc3Bw6gA6AABg4Ooy", "Q4A9g2DEkLKLRsMiD1+7eJ4sGAwYsHYACfFaBi2Dn1", "BqmAamAYAAEkRBvOBmDCzXKLhkMJEEqP//5LFwcEAOHkAGfFaBiTjnU", "YPawslzi4ZDCRBKj///lJe1hZrlFwyGEiCVH///KSAABLEQb0gUgMLNcouGQwkQSo///kiGhwQA4ewAVAASFaBiTjnV",
  "3cDcAAACTC14UABRFVhZrlFwyGEiCVH//8kQyiNyjIglf7w4fQAXBvSFaBh1Cl0", "mAwgwAACVDjeZAMiZANhZrlFwyGEiCVH//8kwyiNyjIglf7w4fwAeG8ooAAaBh1Cl1", "BoAAEqGcCcBhZrlFwyGEiCVH//8lwsSDdwQA4gQAVfAAFaBh5nnU", "BSZTwAAKSAABLhIb1BUDCzXKLhkMJEEqP//5IQcEG7ggBxBgAgAAFMVaBhaHnV",
  "DVQAAJCCQ3qCoGFmuUXDIYSIJUf//yRg4IN3BADiFABJVaBhZHnU", "B7WFmuUXDIYSIJUd//+VIfg+AAACSg8N+GFmuUXDIYSIJUf//yRg7KI3KMiCV/vDiHABrAaBhXil0", "B7WFmuUXDIYSIJUf//8pL2sLJc4uGQwkQSo///5SQAAJKCQ30NBhZrlFwyGEiCVH//8k4KYIN3BADiJABe1hZrlFwyGEiCVH///KI6Bg6HnV", "NCAIAAAJSDjdUhhZrlFwyGEiCVH//8k4OsojcoyIJX+8OIsAHhvaBg2il0",
  "agagDWAgInoJwEHARYNxAAAIBhSCh1", "b4eHDfkBOQGsLKLyGRBPs3CfgoIBg0il0", "CwnAABLQbBJCxe0bDIhNfu3iYQM4AAJeDNTpEAJaCkhRzMiEV8LeJhAxmNeCAiYQLnAAABhYwp1", "DdgI9gsI0kKOZkQivhbxMYGsBeAAABhZRp1",
  "SmwAAKzqdBdAleAAABg1pqV", "BuKCnAiAFKFQJaUABkIgAoAYEk0", "DTAAACRQJgkhZPaNhkQiv3bxNIEAACRwKnCIASKBgAAJLAjWAgImkCAZQoz", "awcKw2KgAIvApCzQsAYKoy"]

private def bank104 : Array String := #[
  "HIyIRXbwyFwATDDCjUkkyWQhNoHKUAAEngZAEASmkZmRCTNwffQAmOWOAABiZwpV", "aORkQiu3hkMgAuE5DcZEIr7eHE+AC4JIWT2jYZEIr928TeBnIblGRCK/3hxPgAoAABKIGUYCAJIuWOAABh4Lo0", "NHIyIRXbwyGwAWEYSQsXtGwyISX7t4nEClKAACUwMgCAJY2OAABhYDpT", "BQ5GEiEXH/8ZDoAJgYJIWL2jYZEJL928TmBjLAABOV0i4czCRCSj//x+DADSgAAlUDIAgCRDGOKaAABiZwpV",
  "GqHIwkQi4//jIfABUFBJCye0bDIhFfu3idQIAACaMAABK4GUYCAJMM5OMiEc3BxSgAuKaAABh4Oo0", "BqhyMJEIuP/4yIQAWGEkLF7RsMiEl+7eJ3AxlgAAnjSgAAlkDIAgCVDKaAABhYKpT", "bBmwSdgkhR0MiEl8LeJ5A1g5YqEwAABjZKqV", "4KcBEAKy4JtQSHGa4KGJCCjluEwAABi4rp1",
  "GoGoCbSWocRTceTpyRgpUDi6EwAABi4up1", "Ng3YJWwSQo5mRCK+FvE/gawcMEwAABiYqp1", "GmEZYAAJsJgkhYvaNhkQkv3bxMEBjLAABMQYyU7IgBNhkkKORkQivhbxMEBkAQBJwYmRCRuDIrABMEwAABh4wpU", "DTClMEkLJ7RsMiEV+7eJhgJiqcEQAnQySFHEyISXwt4mGAyjAQBKQZGRCJuDItABEwAABhZQoz",
  "CcsAAAJ8LCSFk9o2GRCK/dvExQEAABNQVOCIAT4YAACQ4DKMBAErBtAwAABhZwo1", "GgAAJosRlgAAmILCSFi9o2GRCS/dvExwGMsAAE3BjJTsiAExBpQAASJAZAEAS0FQwAABhYDpU", "G6sGKwkhZPaNhkQiv3bxMkBkWAAAkWAyjAQBLwYwAABg4Koz", "DWvUABE8BIbgAAieAthQAEA8Acbo3CFgBAEICAFhuAYooS",
  "Na9QAEUQEhuiCthQAEBEAcbo3gBAEIGAFhuAUooR", "DWvoACAmAJC8TAXF6L4KAVheATBkQ", "BtoQCzCAGR2ACAWlmP", "GmEg3MMAVE9C+huAVAju",
  "2EG7CAGR+ACAVlmN", "G8NyG8ggC0L7BuATEis", "BQfoBhwHoSBQRB8NxBvQ3NA7Bv4GBiIz8P2ZZGkShpZmm1", "G7AcHcE8CwcKGBiIz8P2ZZGkShpXKn0",
  "GnoBjgehIFBEHw3EG9DewbmBiIz8P2ZZGkShozFmz", "NYeDSD4biDehvQIWDdkjfB5mUhhEoBIYomS", "K4DZgNmAzBjhQAJTaB8NxBvQ3TQsG8hhihio/D9iJZGkShqWomV", "BYFHR7BMBYG+BQN1gbyGGKGKj8P2ZZGkShpzEi1",
  "aRgGRgHmBhARROgGGKGKj8P2ZZGkShpYOo0", "GAGAoAAAFJEGOBQAKSmcPAZIGKj8P2ZZGkSho6Qo1", "GhgBgKCogmcPAZIGKj8P2ZZGkSho4Mo0", "BtwQAAEqF4GOFAAlQrBxIGKj8P2ZZGkShoZKnz"]

private def bank105 : Array String := #[
  "DdC5ZBwInzgABh2Kny", "acDFDDgABg1poR", "Gg6wMdANQtA6A3BLWAlgABiVDn1", "Bo4GSgGwlQBlB8NxBvQ3KDywb2AlgABh2omU",
  "NGBsDwGCMAAI4wlgABhXLoz", "Bi4EYJgfFlhKOUFgABiYsqV", "mAOAWCaAACaMwTY5KABNGcAAIsOqWIFgABiYrp1", "C4EYJgfCYHuWCspoFgABh6Rp1",
  "0YGwPAAABMhGBjgoAEyGMAAI8NoFgABhZro0", "NMHgEGUwjAACIg1gABg2Loz", "VgY6AY6AahaEg4I5IaAABh1Dn1", "0YBgbA8GIwAAioNIaAABhXLo0",
  "GBg8AgAAAUnGOBQAKTGAAEXBnAAABg6Lo1", "BpgYPAIK5GAAEZBnAAABg2Lo0", "Bo4BwMMrAAAI2CwAZJoT", "BpQKGYAACOg4AWpoS",
  "3xeG/DfhuARilx", "CDAHOAUHkcEJIIoIAUBjYOpV", "BMAqAawemGRnDGYYlgoIAUBi4MpV", "GpoBigfgMHoKGQhFgoIAUBiWKn0",
  "GvAOAxYRgoIAUBh3Loz", "FwXA4bBPBxnCggHSAUBi3Kn1", "0NCjwtkCEIUEAIAUBiWKn1", "14BwAAAE8WGOCgATxsIwEAIAUBh5ro0",
  "BsgUBLnEwIAUBhWLoz", "aeAcDFDCgIAUBhVpoS", "KG0A20A5oNjG4g3ob2MNzDqdAjABANk3ImV", "nQhWwyQGFZ0+Az4DMDDG4g3ob2GDf11OgWqAUBk2InV",
  "E6EYVzYZcDCqLHAUACqJ8BnwGYaYY3EG9Dewwb+up0CMAUBkXImV", "CoKg24NWOAoAFcccNBWp0CMAUBj6Np1", "BtwXBMDg4eDcYG+p0CMAUBjTEi0", "NuC4PgooxuIN50CMAUBi4Gmz"]

private def bank106 : Array String := #[
  "BgYcOAwchnFpYCQABh5sqV", "GuDhQxQoJYCQABhYPp0", "FYAYJqA0wNhMDsJRwAAkYNCLWCQABiZLo1", "uAYbLB4sHxKOAAElBoQ4CQABh3ro1",
  "OAOAAAAUxY1gwpACQABhaQp1", "DSgKAlzGKQABg4Np0", "aMAwTBRy0AAASsGQABg0koT", "GCwMsDcPDUMiG5FoBY8OHBi3LqV",
  "LgPgM+AxgOC4NxuIN6G7Bg30AsB4Bh6InV", "DdBEDRAzBQ0MbiDehvhg3sB4BhWInU", "BwmDPNMmDLACDFABiVDn1", "FQOzEAzEA6QODNNsAoFABh3Kn1",
  "NoDGBsDUDpgMYKYDsJRwAAkcDGCrSFgABiZLo1", "GGvAIdYGYcSQAAkkDMOUoFgABiWLpV", "GmCrwVgZhWB8SjgABJYGYUoFgABh3ro1", "NHAHAXAY4CgAVISXG4g3obugGDewFgABhYGm1",
  "BqwHAcAwMcCgAU4Vg5fBuUDcYG9gABgzEi0", "PAPAlAlAmC4MbiDehuYN7AAkd4BiWonV", "F4EYEYHYFQcPBCcgABRGYLJAAd4BiYNp1", "nTAAAVnSQCQAAACmLICvg3SBuoAAd4BhzFm1",
  "cBgGCwTjE8CLJAHB4BiYPqV", "CdMAABWdKAoAAACjC0GNxBvQ3VMG+gAB4BhXGm1", "wMHgKDw4OJIAAS2BmPAcBrgBiYrpV", "BNANNAOhIAAACnDxjBvg3SBv4CgDgBhzFm1",
  "YGHDwRkYAAKzkZMcZQAKzxJAACXwMxoDgDgBh1jpV", "BgYPBquMcBQAKo8SjgABIEBmFAADgBhZLo1", "LAsBwHAMDHAUACrDrL4NygbjA30AAABgzEi1", "DTwDwDgYcVgAACQoCAAAmsCAZpoU",
  "1IEgUMwAACQ4C0KAWpoT", "Gkgq4GN8b43nBuAACLYCAYily", "a0GN8b43uG7oKAYClx", "bQ3ob0N2NBuATkkw"]

private def bank107 : Array String := #[
  "0QbiDcQbqsXhiTjlP", "BGB0oBwoB1QHzAabFXSWGbYB4BjZxqV", "bzAcKAaeUwHGBwd52GbYB4Bi4sp0", "BtMBpjBDAcwDAcGOBmbYB4BiWFoz",
  "BudlBfDeQb6Dcwb7YB4BhzFmy", "BsYEYBwN4gbpB4Bg0FmR", "YwBgYB2gYHTDHAlimmAkaBj4PqV", "NgwDjA1g2EwOsKsU0wDgBi3roU",
  "DU80lBiU0wDgBiXNpT", "GsaglAfDfQb1Ahg30wDgBh3onS", "G5p8N5BvoN2VQMG7gBg2omR", "BYQcAc4HHIN9BuAACMmDeywRtgABi4Gm1",
  "kB8QoB7UBHw3kG+g3AABFEwb2WCJAABiXGm1", "BtsJGB0ww4WCJAABh4Pp0", "BsYGwsGmBscsFCJAABhXtoT", "NY80oD4byDfQbgAAioKgYN5AABg4omS",
  "LOjAODAOmAwMA7GDZA6OQ7WSAABh6Np1", "1jgYA7gwDvhvIN9BuAACPCYN7WSAABh5mm0", "bnBgHcMB8N5BvoNwAAREEwb2SAABhWGmz", "OANjYxwJBvoNwAARMEwb2MMAEABiXGm1",
  "NA4AwOAMAABNHOG8g30G4AAI+CkBg3MMAEABh3ImU", "BwBgcAYAACeJUBoDAfDeQb6DcAAEQgVAwbmSFgABh6ImV", "GgcAYHAGAAAmQlQGnDeQb6DcAAERgVAwbmSFgABh2omU", "hgOGAwDADsKCAAFJTsDgGDBgPRigElABi2jqV",
  "jgDAUAMBQAwAAE6FN4byDfQbnAYN9GeAFABiWomV", "xsYAABTEcAAAAow7w3kG+g3AABHwTBvoxQAABh6Gm1", "NzzJSgpeG8g30G4AAIhAmDcxQAABhWGm0", "GxgZgRgGKmBAAASkFQAABg5Foz",
  "GzBsEwLBWKAWFoy", "3sBYOwDhYhfBuATEix", "BrDgMEAXLnw", "HGAGcYAZBgBwhcYGx2FgblnjWakd4Bk5yqV"]

private def bank108 : Array String := #[
  "BpBgBkGAHcxlgeVlg2AEABiZOp0", "Bt2xygACGPhMQ2AEABh3NpT", "axsYAAQIeG8g30G5g3EABg2onS", "BGBkwGmBpgdWFeAYAYBh6Qp1",
  "GxgZMBpgdWFeAYAYBh3so0", "G9gcIAAhw8QY7QAIcMwTgABg3roT", "BhgGBgGDAdGBhYOKBgAaBiYMp1", "hgPSMA0YDRgMAABNGmCnHAAABhZvoV",
  "2MDJgNMDTA4RYAATxrCnAAABg4Po0", "BsYGTAaYGmBktYUAYvoT", "BpMATAKwAinA3iBuATFmy", "ChgDoYA4GANLDA2LhizQEjgBiaSp1",
  "NoYA6GAOBgDS2LhizQEjgBiZKp0", "WYB2YB3CAAIeDxwY7QAIeC4WEpYDqBcd4BkXroV", "cYAZxgBkGAHGB2Ye1hSkgALjgBi4voV", "BTGFAOFAMAAIDA7w3kG+g3QwbqSAEjgBiWonV",
  "BsDAHAwB2S4wWBxcSAEjgBh5tpU", "BsGAcGAdphwEREjgBhXNpT", "CMDjA1DYqwqyQPAYYBi3to1", "DewPsDhAAEFgeIMdoAEFgZgpA8DgBh3roU",
  "QYA0GAMYOGA6MDBYLPEgDgBiYMqV", "2GA4YDUNGAzCmCvEgDgBh4voU", "BGBxgYAABSUwNiETAACmNYVZIADgBh3uo1", "GxgcYGqmBsEtYVIADgBhXuoU",
  "27HA5eG8g30G4AAEtBMG7gBg5Gmz", "G3ZQcN5BvoN/FMG7gBg3Gmy", "RgMwRgOpgoVFFUHAWYBkaQpV", "1GAzBGA6mCnFFUHAWYBj5vo1",
  "NTA2EwOrClFUHAWYBjZwpU", "DUwNirClUHAWYBi3soz", "NhAAEAQHiDHaABAEBmCcB4BhXroS", "wYAYGAd3bHKABAMB4wD4byDfQbgAASobMG7j6WwgB4Bj3ImV"]

private def bank109 : Array String := #[
  "IYD2GA6MDBYFBUVcgDgBj6Rp1", "NhgOGA6MDBYBUVcgDgBjYNpU", "UlGAzBGA4RwAAkQ0wUIKilADgBjZvo1", "DVUYDMEYDAAAkw0wUKilADgBi5PoU",
  "1MDYTA4RwAAlQ1hSlADgBh4Poz", "GpgbCYHy1hTgBg4voS", "0BjY2OUACCIC1hTIcOLBKdDhvIN9BuAABKwTBvZ3FgPABi5ImV", "HwGGYYAAQTAXAYOG8g30G7HCgAS0HTBvZ3PsAABi5onV",
  "BoQXbGocN5BvoNwAAJYmDd3PsAABiWGm0", "DWNjAACC4DQYcN5BvoN2OFAAkECYN/sAABhUEnT", "CwGAAABOWNjY5QAIMgPHDeQb6DcAACQwOGDcQosAABh3ImV", "CYAmAVgGNY7AnAsAABhaSp1",
  "0sAsBcDM+CsAABg5Np0", "NbgG4D4GOCgATISWwsAABgykpT", "DFLAHSwBwsAfDGWBkIQ4aAEABh3NqV", "BsLAHCwBsfDeQb6Dcwb6AEABhXGm0",
  "DwQsAcLAGx0cN5BvoNzBuYJ4AABh5mm1", "aIU4B04BscoAEJwFOOG8g30G4AAEogTBuJ4AABhUEmU", "sKQAAFJ4YA+GANDAMgGA7tHDwElABiWjqV", "XAlFAHRQBscoAEKwHeG8g30G5XNMhg4sEqgTBu4SAFABh2omV",
  "KYwsAcLAGxgAAFGHeG8g30G4AAEvBMG7h4AABhaGm1", "0lhwDhwDzpeG8g30G4AAEggTBv4AABg2Gm0", "GxgRgZgSgACGIDGL4AABg3FpT", "BRQmmOBw3kG+g3AAAkUCYN/AAEABhXGm1",
  "QcAcHAGxwUACaMWO0ACGoCBgGxygAQ1AWOAoAFZ4byDfQbgAAS+BPAzBvIC1gABh3ImV", "BAQYRNrClAFgABhYPo1", "IRGAAFZ0cDVjgKABXHhvIN9BuYN/BAAABhZmm1", "nTAAAVnYRGAAFUVSgJeG8g30G4AAEmgTBuIAAABg2Gm1",
  "BsYEYGYAAACdCxwUACdCmBAAAJ+CAZlpU", "BswTBsHKsEEKAWFpT", "BvYHYCwMcKABIsBmFLBfBuATEiy", "BoAAQBgFhjlAAgDALgMEAYLnx"]

private def bank110 : Array String := #[
  "aFAuUGEYBg2Lnw", "LDpgPmAzDhFBMDMNiMOEnBrgBjYrn1", "1jrA1QKwNCgmIQHBrgBiWsp0", "DWoAUAUBqAxuIN9BuYN3BrgBh2omT",
  "TpHgABM8BpFgABM8BhSPAACZ4DMDBUBxgYwYwTgYIoDgBi3ro1", "BpYHGAYYEwMGgaMBhgYwQgIoDgBiYrn0", "Dg5gMYAAACk2GJgYwZhSGAoDgBiWLo1", "GnBzAaowWGJgYwZhGAoDgBh2Ln0",
  "bmBsCYGwZgMvg3SBuoDgBhTFmz", "vYPBYPDYL4lGA4FABiSkqV", "G4AcCcAcBuA3G4g30G4AACaJg3UYGgABh5mm1", "DVg+AYPgWAAABPF4PBuYGgABhTEi0",
  "BsQKGgoRBjcQb6DclMG+gABg2Gmz", "GlgFgbBYWgABg3KoS", "BjY5YDo5YDogABKZGIRwAlrgBi3LqV", "G0dHaBgAASRtA8biDfQb0GDdwAlrgBiWInU",
  "GNjrA1QKwNKMcqABLGYtCABrgBiWsqV", "DWoBqAFAY4UACRCKArjcQb6DcwbiABrgBh2omU", "FgFgOEwOGYa3AAABh2jqV", "NQDUA8DwODgVQ1ibRJ114/OAXd4ADgBiWpqV",
  "BmAZgAwIwAwDCiAAEuHVR94ADgBiXNqV", "bAbAGCYBg1gwV194ADgBh2sqV", "3MDMDYEwNgY4FAAowsvg3SBv4ADgBhTFm0", "C7jA1wIwNMOAiZfKAAh4BiXNqV",
  "LAsHwDB8AAABRHfBv5QAEABhzEi1", "DXwHwDguA4MbiDfQb6mDdQAEABhXGm0", "BEEQKGgoAAAFJY4FAApONxBvoNwAAChCYN3AAABg6Gm1", "DYgiBQ0FBXG4g30G7KYN3AAABg2Gm0",
  "aWAWAAABLwdgY4UACXg2EAZKoT", "acBwBC+HEAWKoS", "1cDG+N8bgABDoFwb4AXilx", "14BBuINxBv8KAUnlQ"]

private def bank111 : Array String := #[
  "mB2CaTB0x4cOPYwAABiYvqV", "GzBgoBmBhjBpgd4WPYwAABh3to0", "BrQJgbXFSsZhIZBR//48FAFYMUD4byDdQbqDDcwAABg0FmT", "38BrCpWMwkOgo//8eDgCVKxibBR1148HAFripWMwkMgo//8eDgCAVDoS",
  "GLpQD4Y6oDMOcLPezgqgABjXro1", "BqJAHGBq4BnBcBIHkH4NygbjA3ezgqgABizEi0", "G5QHuB3QfDeQbqDcoPGG7gqgABh2omT", "CGA884wA4DjAOBvEDdIDDQUB4BiUFmV",
  "0cDHA7AAATRKC+G8g3UG7DfQUB4BhzFm0", "CwsKUA0zA6YcOLDQ0DgBiYvqV", "2lAOlAPiINh8DnCzQ0DgBh3ro0", "YMoAzKAPiIN8DY5YLBEaCgABiXto1",
  "KOjmAaA3CYMtMaCgABh2FqV", "DRoDGgO4DguDVl8G5QNxgb6CgABhTEi0", "DfwJgwRbAAACTgsaCgABhZDoT", "GggWCcSLigABg2joS",
  "3GCNYUaVGQ56/94gMDGCgABg3Lnx", "FgDu84wDogACM+ExOAgakd4BjXNqV", "24OMA+MA2sKlYzCQ6Cj//x5KAIAAIo8N5BuoN2G4gakd4Bi2onU", "4CFAOFAP4JgsJg4+BQEBwd4Bi3NqV",
  "GnwBMATAFSsYmwUddePKQBtgFTgb5A3EBwd4BiTFm0", "wDgwDgwDuC0RgM4EwOtQEDQh4Bi3NqV", "bgLsqVjE2Cjrrx5aAKMB7w3kG6g3AAAKIsN1AQPB4BiaGm1", "a6BdlSsYmwUddePLwBTA+G8g3UG+rDcQPB4Bh3Gm0",
  "FgDu6NDAOiAAIiDIxOAgelrgBjXKqV", "0NANDANDANrCpWMwkOgo//8eZgCAACJg8N5BuoN6GG4gelrgBi2InU", "WAd3UCGAdGOaABFQSgmIwECRrgBi2sqV", "GtQCGAaGAbXFSsZhIZBR//483AFjigARcFXhvIN1Buw3ECRrgBiWomU",
  "BASBzAbWFSsZhIdBR//485AEAAEZBY4FAApKcN5BuoN2OBQAKMLDdQEBwloBi4onV", "SgGjAaMBtYVKxmEh0FH//jzsAQAARsFjgUACiPDeQbqDdjgUAClCxwFAArLDdzQgODgBi2InV", "BjgKABWUYDawqVjMJDoKP//HnoAgAAjoLHAoAFMc4byDdQbscCgAU4WOAoAFUWG4mAgODgBi4onV", "NVRgNGA2uKlYzCQyCj//x5+ALHFAAj4IAABQh4byDdQbgAAFBB1YbqAgODgBiXImV"]

private def bank112 : Array String := #[
  "2sCMCMAqVjE2Cjrrx6CAJMAxwKABRhZTgb5A30DgBhTFm0", "BDsD7A2sKlYzCQ6Cj//x6GAIAAIjAkMcN5BuoN2OBQAKKCw3/wCgABh0EnV", "C2A/gP4DYGOAoAFZ2wHwCgABhykqV", "FYEYEYBgTAUQABE4G0QgCgABh3FqV",
  "BcEwTAwWBuSogCgABhWFqV", "GkwCsArAHAxwKABTQWXRfBuUDcYG6gABgzEi0", "DfwPwGsKlYzCQ6Cj//x6aAJUrGJsFHXXj00AWuKlYzCQyCj//x6aAKgABg1DoT", "Bi7zWAygogACLwLhEWgFjx4BiXMqV",
  "Dg1gPWA4AAEYgTg3hvIN1Buww30AsB4Bh6InV", "1Q3A9wOAABGYFQ4byDdQb4w3sB4BhWInU", "P2AO7MAzADogACNQMjFoBYlrgBi3KqV", "BMAYTAHMcUACNwO8N5BuoN9AFBrgBiWomV",
  "bYBsAYbAHAAAjkDw3kG6g3Y4FAApi4MN1BrgBh2InU", "QwGcGkUAAR2BIixzQAI7AuFw4HsoFABi3ro1", "YDA5gzD8Mw9gYDrsAoFABh5Po1", "alwXAcDHAoAFKHXwblA3GBuoFABhTEi0",
  "BrAesBzHFAAiCAkcN5BuoNwAACnCxIYFgABh5omV", "buBwAAIhgLHAoAFESOG8g3UG7HAoAFBBxhuYFgABhYonU", "BjgUACk7ge4HAAAiKAscCgAUx4byDdQbscCgAUMHGG8gFgABhWInV", "aruB7gcxxQAIjgJLw3kG6g3UXGG9gABg3ImU",
  "kCQJgJgAAAiSAmBwN2gbjA30AB54Bh0EnV", "C4LgY2OAABEsB4byDdQbsN7AAkd4BiWonV", "BoaGecAACJoDvDeQbqDdVhuoAAd4Bh2InV", "BigHAYcBwAAIngJQfDeQbqDfVhvYIAB4Bh2onV",
  "J0wAAFZ27AAAKMJQcN5BuoN1WG+gAB4BhXGm1", "BsGwJFAAEUwEiLHNAAimAuFxoDuAABh3ro1", "Djh8DYfA4yMAAFZnCwwQADgBh6PpV", "CdMAABWd4fA2HwNWcLFAADgBhZPo1",
  "GgYWFqHdMExYtQAABh5Po1", "BjeLuMjAABUhrCwbAgAABh3tpV", "NYV4u2WsLLAgAABhXto1", "E6YAACs7cFwHAxwFAArwkvL4NygbjA30AAABgzEi1"]

private def bank113 : Array String := #[
  "Bv4H4EwZYuAAAJ1AsKCOIIAYBjZjoU", "aCACBYIlwuCOIIAYBi2joT", "bgAAIygLDHFAAjKAuEYOIIAYBiYrny", "ak4LlEwIAYBhWLnx",
  "BoGAwbAwdUUghjgDgBi3jp1", "TBowIwGwjAawWEYSCWADgBiZrn1", "BtgYJgeJgbhxMCWADgBh3ro0", "BtgYJgeJgbhxMWADgBhYrnz",
  "BzAOwMGOGA4YDcOJiTSrAEABi3ro1", "1zAOwMGOGA4YDcOJjSrAEABiYrn0", "BMBqChMHIaBEAAAUkjQgAh4BiaQpV", "BcAAABRE4DgAAATId8G5QNxgb+aEAEABiTEi1",
  "GpgagoOEgRakaEAEABh4MpU", "N+A4HgODG4g3UG9Kw3EAEABhXGmz", "aGhbAdbAYAACc43EG6g3oCBhupp90AABi2InV", "aBoEgSBjgKABWdYlNK0AABiYFpV",
  "GnAcFwAAAJmDYeDcoG4wN1NH4AABiTEi1", "ODgoKGyBEqQpowAABh4MpV", "G/AcDwHAAAAmwscFAAmw43EG6g3AAATcFhvowAABhZmm0", "NCBQkFClxuIN1BvIrDcwAABg2Gmz",
  "akCQZoYAVDoS", "HGDAbDHxxsgYwZhwwYlj+sqgABj4rn1", "mAYE4DTgOYNwAACSLAljiCgABi6DoV", "2wMFQNUDsEAAAljljiCgABiWjoU",
  "aOBwOBYMUkAAJELiCgABh3KpT", "eAeB8Dg4CGIYg3UG9DDdQwYY11wABkYGm1", "FhYGCh4obhswoYcGqgABjXro1", "JgmAYM3AAAJcLChhxKgABi3joV",
  "WFgYPiKAAKzqIAABIQcUMCCgABiWjoV", "0cDgcAAABNhsGOCgATYWKSAAEjBMCCgABh5qpU", "GlAQUFLxlJAACSgiCgABhWKpT", "DTgcU4BBuINxBuAACOQKgABg0nlS"]

private def bank114 : Array String := #[
  "G43xvjfYVSxiScdGPwQBcG+fomArXhj3ilx", "BrDdhuw3EIoFsG4mArXhiyChw", "G43xvjdSxiScdGPxQB4borXhh1Clv", "wBjBmBBGKBpLBW4Al4ABh5vo1",
  "DbGAMGAzA0DEgMhLCvAl4ABh4JpU", "NGDMCCMUDSWCl4ABhXjoz", "HAZhmGMGUHQGHw3EG6g3MG+nAPB4BiTFm1", "NjAjA7AAAATR7AOBukDdIHAPB4Bh0FmU",
  "Fh2GsGUGoA0BiDdQbqgIYN9OAODgBiXonV", "G8fG4YAACZDR8NxBuoN1VAwbuAODgBh2omU", "LDsNYMAABNhcMaA+G4g3UG4AABTFQMG464B4ABiaImV", "EwTB8DgYfBYW+4B4ABh2FqV",
  "bcFwJgWAwJgasvg3CBu4B4ABhTEi0", "BpgYMCK4YMF4ABg5LoT", "awxlCGF4ABg2LoS", "3YOKawqVGQ5/dwfvgD4ABg3Knx",
  "WDLA1gywN8FLGJJ8dGRkAAEZ4biDdQbmDdwwAkd4Bi2onV", "CYBuAJgG4D4Jg04G6QN3NAAd4BiTFm1", "MZhsZhlB0HDcQbqDfTBu4oAB4Bh3Gm1", "BYMsDWDLA3wUsYknx0ZEhAABEh4biDdQb0GDdxQAlrgBi2InV",
  "Cw1g7DWDfBjlLGJJ+9GRYWOKABFh3huIN1BuYN3PABrgBiWomV", "EYHYEYHYCwDAxwFAArOnA3SBu5oADgBhzFm1", "LgTAuBMCwGBjgKABUh0l8G4QN3FAAABhTEi1", "NMDB8FLGJJ8dGREFh8GOUsYkn70ZEQXDBglAAABg5LoU",
  "GmAAAImDsDHFAAiYPFYAYqnz", "GsPgpYxJPjoyKg4+DHKWMST96MioNCGEAVjoS", "Bri+BFIAWKnx", "MGMgWDMFg6OOG8igiG8hIApJk6LoV",
  "NMGMgWDMKOOG8igiG8hIApJk2LoU", "BgGAwvAYcGsKMyHQX5eH/YA2KKCJajEgHhk3LoV", "GBgxkG5RxIooIlyEgHhkWLoV", "GnAmAYMascHAoIlyEgHhj5po0"]

private def bank115 : Array String := #[
  "BqgsDGYQoWDIGaYYBj2poz", "NWBrCpWMwkOeo//8eAwAlSsYmvUddePAYAWuKlYzCQx6j//x4DAC4DIGaYYBjVDny", "GxBQ3ob0NwAA8EB0G4imaYYBiTkkx", "8GGJDcJDSQAAEZsM33gaYYBkYqn1",
  "NggMDDonCwzVTogaYYBk4Mp0", "GAAAApJhxscbg+CljEk+OjI42SCFTogaYYBk5roV", "GzAkCphmPkpYxJPjoyJCoCFTogaYYBkWppU", "DWCPCOh8FLGJJ8dGRYZFTogaYYBj5LoT",
  "HCQRk+CljEk/joycmGKGPkpYxJPjoyNCoGJLogaYYBkaJpV", "BgLAMAAAE0c3IoAAjwnA4Y9ogaYYBkZjo1", "BqgkEZPgpYxJP46MniYZj5KWMST46MiIKgY9ogaYYBj2ppU", "GnAwSokUAARMFQ9ogaYYBjWjoz",
  "Br4KWMST46MioNDehvQ3AAD1QHQbgAAiUDogaYYBizkky", "a4rDdhuw3UsYknHRj1wE4Wwb6YYBhyChx", "cDBtBDgY4GOBiBDFZIAnwHhi5LoV", "DQwO4Lg0Nw+DipPAnwHhi3qo0",
  "arAfQasBtYVKjIc/u4PEIAcbkN1BvQYN/AnwHhiWInT", "cBwWG4fBxT4qAAJyIJB7wHhi5qo1", "DSwMgywLCgAAE0fJB7wHhi3Kn0", "04DgcPg4p8VAAE8ZB7wHhiXqoz",
  "EwZwHA+KgACcuHwcU+KgACZCZZIDwHhi3qo1", "bocYPkpYxJP46Mmi+KgACaMZPgpYxJP46MmiAAAmjjchuoN6DBvZIDwHhiWInU", "BpwHBq4fBxVLIDwHhh4qnz", "EgLA1gywMhoORi894E+ABi3KqV",
  "NGBoPQ2g7G5DehvQw394E+ABiWInU", "DUgSChvQ3UsYknHRjxmAEAAPvAdBvr4E+ABhzkkz", "KGqBqoBqoBuFwZCD4qAAJyINIPeABi3qo1", "YKdIwfJSxiSf8dGVl8RQABWZ0jJ8FLGJJ/x0ZWdxuQ3ob0MNxBpAeABiWInV",
  "DYwfJSxiSfx0ZPGMnwUsYkn8dGTxob0N1LGJJx0Y8cgBAAD9QHQbgAAJ0JpAeABhzkk0", "Br4qAAJkJKw3YbqWMSTjox+4CAAHjsAPLYN5AeABhSChz", "DBjgbQS4G4dwYgQxGFAEgHhiZLoV", "GowHsGjAag2BigTEp4EgHhiWsp0"]

private def bank116 : Array String := #[
  "SgZYBYCwdgWFPiUAAUlwfHiQoHhj3qo1", "BpQFAAAAmQ43UG6oCGDcfHiQoHhjXonU", "BKBlgFgPiUAAUlYOwLCnxKAAKYyD4kAoHhjXqo1", "G1BlgFgKrB2BYUSj4kAoHhi4qn0",
  "CwAAACklgCHYFhQAABRhkMZAAoHhjZqn1", "acBwKuHwcU+JQABShMZAAoHhi3Ko0", "LDjB8lLGJJ3joykviUAAUmMnwUsYkneOjKSAAAUlKgmKQZAAoHhi2sp1", "1U4CU4HD4OKEUZAAoHhiXKn0",
  "CBYOw1gxBCgmLQqADFABi2sp1", "NxIEgob0N1LGJJx0Y8pgBAADx4B0G6oqADFABiTkk0", "DIwfJSxiSd46MpMZPgpYxJO8dGUmhvQ3UsYknHRjyqAEAAPIgHQbgAAFMRDIAFABiTkk1", "aj4lAAFEVWG7DdSxiScdGPJgEAAPK4ASWwbjIAFABhyCh0",
  "0oKgKCoPFxuQ3obsN1ABg2omT", "BgYDBsDBtAWBCYaAAHhiZyqV", "BthYUZQ4VAQoaAAHhh5wqV", "YcMaA1g82BwNCG80GQoOBDAKBJjYqn1",
  "Yt4DMN4DY4KABMhxuQ3obscBQAKzww3UBOBgABiWInV", "GLd4DMN4DAAATYcbkN6G6vDDdQkBgABh3ImV", "FhDgawY4GsGxwUACdDjchvQ34YbmEaAB4BiWInV", "DCODsM4OwwAAE+HG5DehvvDDcwjQAABh3ImV",
  "BsJFAACuOtDehupYxJOOjHmkAIAAelAOg3pVDQAABhTkk1", "NKCoCgqDMCDQAABg2jp0", "aD0NoPJimDhOPLAHAHhiZvqV", "w6B9BugdgAACbg43Ib0N9Bhv5IAkABh0FmV",
  "Rk+CljEk7x0ZTGMHyUsYknPHRlZjJ8FLGJJzx0ZWaG9DdSxiScdGPOIAQAA9aAdBur7zAAABhzkk1", "DQAAChC+IoAAqiqw3YbqWMSTjox68AgAB5zADrYN/DAAABhSCh1", "GjBMAwTBx4Rk+CljEk7x0ZRhZTAAABg3Np0", "BhYGFgAAAUljgUACkkCEZPgpYxJO8dGUoQAAClCAaNp1",
  "NMLAwsFSBCMnwUsYkneOjKcPKAWsp0", "bIBBIBAxwUACYwIwvg3CBuATFmz", "KgdQaoGoJg4FQgAVI4dHhj3tp1", "GjgTgNwE4DcA1xTIYHFgmjjchuoNzBvI4dHhi2onU"]

private def bank117 : Array String := #[
  "YGMGGBjBywdh5UYYADwHhh5tqV", "1YOw1g7Dy4KKjwHhhXNp0", "PD4CwPgLAOC1wAAHhh2FqV", "MGwDBsGMGCaigAAHhhZsqV",
  "BuLBMCwTBr4Nwgbsvhg0FmU", "BIAwMYMMDIWDsOioUAE+ABh3Np1", "FCEDBA4QNN8G4QNwgtIAkABh0FmV", "DBpQahlByuNyG9DdGG6gAkABhWonV",
  "BvgkCQUN6G6ljEk46MekQAgAB80A6DclkABgzkk0", "HhGD5KWMSTvHRlJjJ8FLGJJ3joyk0N6G6ljEk46MekwAgAB88A6DcAAAowmAAABgzkk1", "boPiUAAURVYbsN1LGJJx0Y+iAQAA9KgBpbBuASCh0", "gLgdwa4GYY3IbqDcAAApOGDcQqAAPHhi3omV",
  "BIDgTAOBMGmHDAqAAPHhiSkqV", "FgmBYJgsLROAAPHhiXFqV", "BQ4WDhYbxKuAAPHhh2FqV", "HIGHAcUB2G4bDh0EWh694Eh4Bi5LoV",
  "GpAkFDehvQ3UsYknHRj1CAEAAPugHQbq6AEh4Bhzkk1", "BGD5KWMSTnjoysxk+CljEk546MrNDehvQ3UsYknHRj1GAEAAPvgHQb6yaAB4Bhzkk1", "18RQABVFVhuw3YbqWMSTjox+EAgAB6lACS2DdwAB4BhSCh1", "BrgYOBgAAAm0CYvg3CBvoN7Bv4BgzEi0",
  "GuHg4eGNyG9Dd4Vhv4Bg3Gmz", "FAUGg0GgAAAnLXFMhgcWCcQONyG9DdhuoABhoBh3onV", "MDDA7guD4PBw4EG9aABxkKHhjXqo1", "EwcwZwHB8Hg4cEN61QABkKHhi4qn1",
  "4Nwzg3DAAATIdxuQ3UG5WNMhwcWCZCYN3NAAgHhiaInV", "TpgAAKzqwTAsEwK+DcIG5KoAAgHhh0FmV", "BnmKBsbhsOHQRjeo9PeA7gBJjZLoV", "CdMAABWdSBIKG9DdSxiScdGPW4AQAA/mAdBuroAHEABhzkk1",
  "FCMHyUsYknPHRlZjJ8FLGJJzx0ZWaG9DdSxiScdGPXIAQAA/qAdBvrIsAEABhzkk1", "TpgAAKzr4igACqKrDdhupYxJOOjH9wCAAHrsAJLYN1AAEABhSCh1", "DgYOBgxwFAArIAACYYDvg3CBvoN7BuoAAh4BhzEi1", "Brh4OHgAAAm4LHBQAJuDjchvQ3AAATFAWG4h4BhZmm0"]

private def bank118 : Array String := #[
  "BtAhQISLjchvQ3HBWG5in0MhMTAcXBm2Gmz", "b4eGN8b43AABFSAVLGJJx0Y9hgBcG6ljEk46Mf/AKn0MhMTAcXBmYCly", "DXAhuQ3IbqwKAAHgIAyDcAAPYoAX0MhMTAcXBl3nlR", "aIY3xvjdSxiScdGPY4AeG6ljEk46MeBgCMhMTAcXBk1Clw",
  "NIbkNyG4KAog3ZIBRMTAcXBj1nlP", "BuLyF9C9huwvcXBh2BkO", "BBQBkwDCjcZCXr7eHSkDfMC/BuFAYwN1KCat4ABjUEk1", "1hgDYYA0jc9bQw5FIG+YF+DexgbqCat4ABizEi0",
  "b4eBUjc16+jh2JQdDcoMoMwbiat4ABiYGmz", "Bvgko3GQx6+3hxDIN7xvQ3HAwwMwb6t4ABh4omS", "NEElG4yGPX28OYZBveN6G5QZg3t4ABhUFmR", "FGBjBwwYwdgsCgg+AABiaRp1",
  "BtGBjBwwdgsCgg+AABiYFpU", "DYwAAjjFjSmQmZsEcQ4AOA+CEHx4ABiYPoz", "4JwKcHF0Igh4ABj4up1", "aBgHYwXYwTA4YIgh4ABjYrp1",
  "aAAAnjDAYYHBgYYHMCYDiggh4ABi5wo1", "bGWAACZDGBjBwwYwdgsCggh4ABiYwpU", "BrLGBjBwwYwdgsAgh4ABh5Qoz", "aAACJgsaUyEjNgiYLYDYCwQh4ABhYvoS",
  "GqK8DwOF4ABg3soR", "KGAOhgDgYAwwOsw4jMc01IAQDBjZyqV", "wINBjYygkG+43obmDdzTVgADBi0omV", "0hgDIYA7GDmPjqI004AMDBi5Np0",
  "27Y/Do4yK04AMDBiWppT", "GsbHxyDfG9DdDBu4AMDBh2Gmy", "JUnwAAKkMpsAACpDdsahQhFeCFgADBiWpp1", "0ILtjUKEIpS1gADBiWFpU",
  "G6DGxlBIN8b0N2NKZCQzYJYmDe1gADBh2Gmz", "axsZQSDfG9DclMG9gADBhWomS", "EgQ4AYwDAmTAIZwIEdXnAd4BkZQqV", "B4aTAEwCsBEDfwblA3ESKcAd4BjTFm1"]

private def bank119 : Array String := #[
  "BqhMEwbBLBZJoAd4BiWppU", "vAOCMCMDMCTAlBwR1AB4Bi2ppV", "C4GsbGOBIN8b0N4AAAoiYN3JFAB4BiaGm1", "1oM8ygkG+N6G9qYN5FAB4Bh5Gm0",
  "GxgRgZgRA38G5QN1AB4BhUFmT", "N7A7AWAIG/Hg3GBv4Bg0Eky", "qAi7OCjBAhuxCJPAfrgBjXsp1", "BrhMEwbBLBZJ4BrgBiWppU",
  "CoKgjAjAzAkwJQR9ADgBi2ppV", "iCINjAjAzAiBuAAAUR8G5QN1JNADgBiTFm1", "axsY4Eg31xvQ3wAACTCYN5NADgBh5omU", "bnmUEg3xvQ3QAACVCYN9ADgBhWomT",
  "N7A7AWAIG/Hg38UYG7gBg0Eky", "dBEGecg3MMb0N2NKZCQzYJCCAABKTBvZrRsAABi3mm1", "NMMw5wJBucGN6G7GlMhIZsEkQAAJGCYN7LBsAABiaImV", "DWNjqCQbqGN6G7GlMhIZsEsQAAJKCYN7BsAABh5ImU",
  "BoLYDtgOWA5BuIY3obsaUyEhmwScEAACRCYN5Cs0AABiZmm1", "G2wHbAcsByDcQxvQ3Y0pkJDNgkwgAASkEwbis0AABh5ImU", "CgAAAUmYJg2CWClNjSmQnDNgpi4s0AABh2pp1", "DVZgmDYJYIls0AABhWFpU",
  "DewOwFgCBuxpTISGbBLwWNKZCQzYJCD4NwAAJPAjA30AABg0Ekz", "DewOwFgCBuYoQvg3iFGBuATEiy", "GigrCwXBcEAYLnx", "bjhoaEAXLnw",
  "G43xu4N3BuAXClv", "ODPOMCwYWDGDY04I5mFsoEUBl4pp1", "GhwGOB6A4GUAg34b0N5BLBu4I5mFsoEUBlWGm0", "DAxg1AYMLANYOhFg6KzgjmYWzgUBlWFqV",
  "BqoAWAYWAawYg34b0N1cgsG7gjmYWzgUBk2omU", "ajAIwGYDCjcZCYr7eHYgNAjmYWzgUBkVpoz", "uAuBcA4HQfDehu0DQWDdRwR7WWzgUBlYGm1", "/A/AsISKAAFZhJjSmQkpmwVmOA4JRwR5aWzgUBlXjpV"]

private def bank120 : Array String := #[
  "LgLgGGqsaUyEgM2CqNYWFKOWAAUBiZPoV", "GzBMAwYwsAAACZCxpTISDNgmQuWAAUBh5ro0", "G2FgYJjgy2AAUBhVloz", "0MBwHA4owUBg4Ony",
  "0wThvw3UBgxilx", "WCw4ODLIPIPHDyxIABiZxpV", "DegbAlwPLguBJTyxIABiXsoU", "NsODgyyDzyxIABh4lpT",
  "JsDWDlg1gzCcMuQpIABjYwp1", "N4+CMsAAE0fwPwIy/BIABiYrpU", "FrAdYHVgdYGsEIJgyBIABjZRp1", "bIoBigdwXBkJgyBIABi5PoU",
  "FBAACkyMBjBwwYwdFgoJigpIABjZQqV", "Gq2sB1gdWB1gawQmWBIABiZxpU", "BSbcDuDlPAAAow1wdwbhOGWBIABiYwp1", "Gq24HcHS1wdwbhGWBIABh4wpU",
  "GmDCwGKuAuBWBIABhZLoz", "GsY4NA0FIABg1qoy", "MA1glwDlwDGAIG+weDeUDGBv6zQoFABizEi1", "NYOA4PAQb43ob5BmDezQoFABiWomU",
  "LYOA4PC4BBuAAAUnG9DcSzQYBwBi0omV", "BeKCgIaAg3AAAKI43ob6YNxLNFgABiUFmV", "BpwHBcGuN6G7QNAYN7NFgABh4Gm0", "sLCE5AACkwmxpTITJmwUng4DgnLLGgABiXjp1",
  "N+D4FWNKZCQM2CiL4MAAS4aMLLGgABh3uoU", "DAwhOQAApMJyAAFMYTY0pkJkzYKYsWFhY5ZIAABh4Pp1", "0wMFSVjSmQkDNgoQsWFhZZIAABhZvoU", "DVgWBwuAAACSg1xIAABg4Onz",
  "aYOKAAHkgON8buDdwbgAAjECAYily", "GsAAB5YDjfG/DfhvMKAXilx", "bRoUQAXLnw", "Bog3EG54LIN5BuAVHnP"]

private def bank121 : Array String := #[
  "OAMGMGHALSVw2mEhkFH//j5SUbjIY9fbw5uARBuOBw3obmGGoCCBwBj0omV", "oDDMMUBaSuG0wkMgo//8eiko3GQx6+3hzkAiDcoOG9DfbBuYYagJIABjUFmV", "1WAVgOwJaSuG0wkMgo//8fithXDaYSEwUf/+PxKlymw2MHOwCYagJIABi2qoU", "C4C4HwQAABSWNKZCQM2CkohBhuBIABiaKoV",
  "GrgLgfBKohBhuBIABiWKoU", "bDBWAwuAuAsBuBIABh5Poz", "GxhcGNA0DhIABg3joy", "B3AYYGGBpK5RkMhu4OigFJgDEG/DdG4IGkBg3s0QHgoCBjWomV",
  "6BoIwOMDKlymw2MHRwDUAg34b0Nwg2wb2aIBwABiWGm1", "bjAYwAYFIaIBwABh4Jp0", "EwTAMHFBQAAAFJY0pkJAzYKT4BwABhaQp1", "GzBMAwcUFAr4BwABhYFp0",
  "2MCMB4CpcpsNjB08ApK5RkMhu4OngFwABg1DoT", "BMBsBsCwsGDETNWAYBwBiYFp1", "aOAHwBh8Aa0lcNphIZBR//4/wVwBBuOBw3ob2AYBwBh0omU", "MgLALAWwrhtMJCYKP//HhAzAEDfhYG+rAsB4BiUEk1",
  "HAD4Aw+ANaSuG0wkMgo//8eMCuAINxwOG9DcAAAojtg31YFgABh6ImV", "DSgEQDEQDWkrhtMJDIKP//HlAtAINyg4b0N9bBvYFgABhUFmU", "BpYBYEtJXDaYSGQUf/+POBWwrhtMJCYKP//HnA0tgABg2qoT", "MgyCoQAAnNGNKZCSZsE5RKEAAJ8MnAAABhYKqV",
  "GwGwLCYGDNIxRQgAABh5wqV", "bAbAsJgYMnTAAAVRY0pkJAZsFZ3FHAAABhaQp1", "DSwCwIAABMhY0pkJBmwTIcwAABNQXAAABg5qoU", "acBwTKiOKAWKoT",
  "aMHgeAULRgAYuny", "aYCCQUwAXLnx", "GDGDuAfAPwSUbjIY9fbw7WARBvcGN6G6igqAggEUBkUomV", "GGYegRAYgko3GQx6+3h20AiDfQxvQ30wbqKCoCGAUBj0FmV",
  "GoMAdmAjgG2BrgDgbHKCoCGAUBjZvo0", "BqGAdsCUBvBtAUHCoCGAUBi3koz", "BqYEIFSNymwX8cO5gHCpcpsNjB3MAiGAUBh2qoS", "YGnAacBiDGlMhIZsEpSUbjIY9fbw7qARBux43ob6GYN/GCoIGAUBj0FmV"]

private def bank122 : Array String := #[
  "NuC4AAAJIlSNzXr6OHdwCIdDdQUDBuYYYhIABi4mm0", "BsGwQAABSWNKZCQM2Cko0DQcRhihIABiaPo1", "BuwbBKo0DQcRhihIABiXso0", "GpgQAAEmFjSmQkM2CTDZnBihIABh5KoT",
  "BqwVLIhChIABhWKoS", "GlAVI3Nevo4cAgCko3GQx6+3hwCALCjcZCXr7eHAIApG562hhwCANIABg3Lnx", "4LA8BHAO+D4IwUHRkuAABjXsqV", "CwMLg22A2wOWBYLhTxkuAABi6Pp1",
  "0wGBMDMMAAEca4zxkuAABiZun0", "awYLBgAAiQ0QhkuAABh3Mnz", "BMATANBMFIZgaozTxwABjYJqV", "qCoHCwSjQ40wzTxwABi4FqV",
  "NHAHAAAATxQqXKbDYwcHgCkrlGQyG7g4PAEzTxwABiVDoU", "DwJQJQLgKAQb1Bjehv0HQGGaW8sABjYGm1", "BKA2GDDoAAARMGtQwzS1gABi3Mn1", "bcFwAAAJ0MIFSNymwX8cOFQBzUzS1gABiWqoU",
  "0NAAABPhgAACksaUyEgZsFJkQAAAoQmaOAABh6KoV", "BuhoAAAJiDKyIymaOAABh2KoU", "0xYoAAjYLCwYuAuBaOAABhZLoz", "2KAAI6DjgjQNBOAABg4Loy",
  "GqHi43xu4N3BvcKAXClx", "BYBYFwUtJXDaYSGQUf/+PtAVsK4bTCQmCj//x9oCVLlNhsYOIQBUkMEEs4DBBk2qoV", "DgODQrURFJDDCzgUBj2KoV", "DawsCwJhcBcDJDDCzgUBjZvpU",
  "Dbjg4LGgaBDDCzgUBi3jpT", "NbAwqRua9fRw4pAFJRuMhj19vDikAWFG4yEvX28OKQBSNz1tDDikATCzgUBiXLny", "0JAYBg4o0PAQQblEjgUBkYMqV", "3IHgeAqXKbDYwcWgCkrlGQyG7g4tAEQblEjgUBj1DoU",
  "sGrgGdAa0lcNphIZBR//4/sBOgMhu4fDehuWB2DcQQbhNDgUBkUomV", "BcBwVosBiwAAAFERBBu8DgUBj6KoV", "N0FChwEcNRBu8DgUBjWqoU", "3MAjMB8qAAJUNBu8DgUBi1ppT"]

private def bank123 : Array String := #[
  "BkGQPA8BUuU2Gxg43AFJXKMhkN3BxuALCuUZCYbuDjcAUuVBYQcbgCoYAIAYY1jVDoV", "FwXAcFLSVw2mEhkFH//jwoBWwrhtMJCYKP//HhQDqngKADBBi2qoV", "0NBQrURVRQAAUBh2KoV", "BrYGNgPlQABJQWFgAAATIWNKZCQZsEyFQAAUBhZrpU",
  "BrwI8D5UAAScHHBlUBg1lpT", "GvjQABKQZFAABEYHhvw3UBgxily", "JgGA4KEgxI3Teudo4oFQA0JBrCjcZE3rn7eKBUANCQako3GRN65+3igVADQkGFSN03rn6OKBUALgxIJIhpwAY1kaOo1", "DbAwULQOqMEkQ1IABi3Mo0",
  "DWwCgKkbmvX0cORwBSUbjIY9fbw5HAFhRuMhL19vDkcAUjc9bQw5HAGkQ1IABiXLnz", "UJgtQOoMAABOUShRSwssABi3En1", "0wGCzA5g3xUAATRphSwssABiZuo0", "NYMLYN8VAAE8aywssABh3Moz",
  "BgYJgZhsRhySKDjgABiXlp1", "GGjBmBzBgAAJsNAAAJosSCWDgABiZun1", "GsGGwdhvioAAnQ0+KgACeOCWDgABh3uo0", "GsGGwdh8tEuWDgABhYunz",
  "YKChMWAAACcoYYoNUiDgABjYFpV", "GpgTgAATRTAfNQABMwaENUiDgABi1pp0", "PBOAABPF4HzUAATUHHAAAApLGlMhIGbBSaUiDgABiaLp1", "BrwTgAATIXgfNQABNwccFaUiDgABiVlp0",
  "BrK+KgACcgyKAACIIDjfG7g3cG8iDgABh4Clz", "bRUjcpsF/HDmEAUlG5RkMgv94cwgCwo3KMhMF/vDmEAUjcqC3hhzCALgABg1qoS", "BYHBUDpYGYDAAAlKESPIOAABiVFoV", "BrhocYQyARPIOAABh4tp0",
  "uAAACksaUyEgZsFJxGgaBIQOAABhaRp1", "24VxGgaBIQOAABhYsp0", "BpoBQNgFSNzYr6OHNYApKNxkMivt4c1gCwo3GQmK+3hzWAKRuitoYc1gDOAABg3Loz", "G0oAAIngON8buDdwbtCuAABg4ily",
  "uAYwAGAGcGAYAZDfG9DcIDQMwb6nfFABwBjWGm1", "EwJgpgCBu4b4N5gGBvqd80AABi0Ek1", "MIwsFDKNnN80AABiZtqV", "a2AcDYE4AAJELCwTQAAkoPEo80AABh6Lp1"]

private def bank124 : Array String := #[
  "DXgUHgnAABJhxwmgABJwSIy/1LhHDTCBl5Lp0", "DYCNgTgAAlQsLBNAACUgymxpTIThmwUmU8AACkymmW1LhHDTCBmZLp1", "DWwEbAlAABLhYWCSAAErBY0pkJAzYKIq2mW1LhHDTCBl5rpU", "FJeB4JwAASEHHCaAAEtBlNjSmQnDNgpjKeAABTGMGW1LhHDTCBl4Lp1",
  "NVeB4JQAASMHHCSAAEvBY0pkJAzYKEJLGW1LhHDTCBlYLpU", "aAABJQQAAJBAvjQABJQQAARjAcb43cG7g3AAAkCA21LhHDTCBk5Clz", "NcUYUAAEZQHG+N+G/DcMF1LhHDTCBkXily", "DSG5DecFAAD6IBkG8g3S5IAdCgDLhHDTCBj3nnR",
  "DQAA+mAaG9DdLlLADocARHDTCBizjlQ", "BpDchvVAog3EG6XJADokAXDTCBiVnnP", "EYLUAYoGkGxEHk4a8UAQYBi6PoV", "BsYLUAYoGkGxk4a8UAQYBi3poU",
  "b2AMAQN1D0G44GMDfxQFABh0Ekz", "arAbwODehuyBmDdQFABhWomS", "b2AEDfsDQbqgYwN1ABgzEix", "oaoGKgGKgG4YcEhhBaKEkdgABjXtoV",
  "DewBgCBv2AWB6Dd0DGBuoTVgABiUEk0", "G4YB4YBhA37ALA9BucGMDcTVgABhzEiz", "NGD8BBuAACJC4N6G74G2BmDfVgABhYomS", "BphiAg3ZXBvQ3iDMG9gABg0FmR",
  "BgMGA4MA8EBBuAACNC4N6G7oG2BmDcyTWgABiaImV", "DQYDBgODAPBAQbgAAjwuDehu6BmDcyTWgABiUFmU", "CKAaKAaqAcGBhgdIYQMGGSWAABiYPqV", "GqoBqoBqgAAiQsAgAgSGSWAABh3soU",
  "2MAAIsNgwsC4HuBSWAABhZNoz", "DYwAAjQ8Y4dBWAABg2poy", "DeUQbyK4N/QPQDBuAXmmx", "BvCKBUua/IwdWgCAXNnw",
  "IGAOBgDAYAwwODAwwOIzHNNCDgQDBj5yqV", "YEGhYdhsaUyEmbBBEQb64N6G5g3c00ISADBjUomV", "NgwDgwDmDGDhgxg6iNNCCgMDBjZNp0", "2YOYMYOUAAQIaPD8OtCCgMDBi2ppT"]

private def bank125 : Array String := #[
  "aMGMGAAEGEQbuDehuhg3MDBhWGmy", "JUnwAAKkMpsAACpCMGMHYc4AAhQ0IoV5oAADBh2pp1", "BoQDBjB2HJjSmQmzYIcNCKFKOAADBh2FpU", "boWHYYAAQEEQbuDehuxpTISGbBLEwbuAADBhWGmz",
  "bYdhsaUyEmbBAwRBu4N6G5KYNzBg2omS", "4FAOBjgYAAQUEQbuDehvGDcxtlAB4BizFm1", "MAsAYLAGWBzY0pkJs2CDgvBwGBuGJFAB4BiaMp1", "NwHAMHAM4ObGlMhNmwQkGQIGBJFAB4Bh2Fp0",
  "04M4NjSmQkzYIWCkDd4G5QN1AB4BhUFmT", "N7A7AGAIG/Gg3GBv4Bg0Eky", "BAYGGBrBzY0pkJs2CHg0YcDFJ4BrgBiaMp1", "GkBgYYHNjSmQmzYIBA0YcDFJ4BrgBiXsp0",
  "CoKgHAxwPMCUAAQGBYUbTITJbt4eOAjYVy2mEhMlH//jxwFQR9ADgBi2ppV", "RBEGnBnBgABAoFIG4AABRF4G5QN1JNADgBiTFm1", "DVg1g2NKZCTNggcCIN9XBvQ3wAACTCYN5NADgBh5omU", "NcNw2NKZCTNggkCIN3BvQ3QAACVCYN9ADgBhWomT",
  "N7A7AGAIG/Gg3kUYG7gBg0Eky", "BcBKA2NKZCTNgg0DaBuDehuxpTISGbBKQAAJCCYN9LDEgABiYImV", "BqOAeNAAAEHgRBu4N6G7GlMhIZsEjBAAAkiYN7DEgABh2Gm0", "8A4GOB5gSY0pkJs2CEQKRsks0MPVARpctgpKPenHqgLhprXAFABi2FpV",
  "XAhEwAAoiAAAURY0pkJM2CEwIg31wb0N2NKZCQzYJEIAAEnBMG+mt0AABiZImV", "NEJThFjSmQnzNgpjKbGlMhOGbBTEAAIVAiDdwb0N2NKZCQzYJSCAABJhMG+t0AABh2Gm0", "aCU2NKZCcM2CkynCLGlMhPmbBQhlNjSmQnDNgoQgABC4EQbuDehuxpTISGbBKwQAAJUJg3ss0AABh2Gm1", "1WETAACjCysaUyEmbBDIEQbuDehuxpTISGbBLhAAAloJg3s0AABhWomU",
  "DewOwBgCBuxpTISGbBLwWNKZCQzYJCDoNwAAJJAjA30AABg0Ekz", "DewOwBgCBuYoQug3WFGBuATEiy", "GgABD4FjSmQkzYIfA0YYAYOnx", "GggtMIAXMnw",
  "NEG4g3kG8g3S5IAd3gCAVHnP", "Bg0UA7xYNjEG6fDdG4YGoZg3McEczCNhUwJJBnUomV", "TAMEYYMFhm5mOCO4RsKmAYBmZro1", "bUCwWBUjc2C+jh3qANwagVLmwyMHeoAuCO4RsKmAYBl3NoU"]

private def bank126 : Array String := #[
  "NMAzCxgPMDMLDMDPAzwOwkkYyNbgUBlZro1", "TArgGMAAABRHcowwxySSyNbgUBlaOoV", "DbBaAzDVKYRySSyNbgUBk3MoU", "NMJhDDhKOSSyNbgUBkVpoz",
  "NGAQKkblNev44d/gDGBUuU1+xg7/AGSyNbgUBj2qny", "BBwBnBw4Bw4B5sKNxkJivt4cAQA0MKNyjITFf7w4AgBUEyQ1LpbgUBl1po1", "CwMDCYTOE1QTJJLpbgUBlVlo1", "DRgfBTnEAJYvgpjXFMhL7sEscowwTJJLpbgUBk5uoU",
  "FIAACkypgAAUkwfBTnEAJEL4KY1xTIS+7BIhSmEkJJLpbgUBkZuoV", "NVGAAACTCxpTISGbBJhyjDFJJLpbgUBkZKn0", "NMHwU5xACVC+CmNcUyEvuwSoUphJJLpbgUBj5OoT", "0w5UphJLpbgUBjWKny",
  "alCnRAB4QPDfhuAAHhArpbgUBixilx", "NEG4g3U6IAPGBkG8g3S5IAcEQAqdEAHiQDbgUBh1HnQ", "Go3RuUKoN1BulylgBwTACLArgUBhXHlP", "DwuwOw6w1gyQyZeAABi4Fp1",
  "2YLDj4BYAWAwyZeAABiYLpU", "HCTAzDlPAAApMYZh+GSGGeAABiZQp1", "a4SYGYasYZh+GGGeAABh5wpU", "aMBhwwsD4D4GGeAABhZLoT",
  "aYMEY4RBECeAABg1joS", "bMBUuU1+xg4QgBSVyjIY/dwcIQAtAAVDnx", "BEDTAxBQSVxkMfm4OEYARBusHjdG6hmGw39Iqh7WABj6ImV", "GkwAsAxwBpA3FgCwPwb6Dc4MYG/pFUO4ABjTEi0",
  "0YCpc1+Rg4TgBSVxkMfm4OE4ASJFUO4ABi3Dnz", "BQng6gmA2L0i6LsABjaPp1", "1Qng6gmA2L0i6LsABjXlp0", "GDGDGAwypG5sF9HDhaAFJRuMhkF9vDhaAFhRuMhMF9vDhaAFI3QW0MOFoAcU9IrlJAA1kXLoV",
  "MMwzBhj0wwQRT0i6JAA1j1poV", "BowGEwAAAJsIwYAACIg6+kXQ4ABi5jn0", "0wYsKUwQAAETBkXQ4ABiSDnz", "BrgsAhLBFAAEVBXQ4ABh2qoy"]

private def bank127 : Array String := #[
  "BUBQFAmAwo3GQmC+3hw3ACphRuaZCYL/vD14BIEe0mCIYTR4Bl1poV", "DAMBUjc2C+jhw5ACko3GQyC+3hw5ADrGlMhIDNgrOCPaTBdoTR4Bl3LoV", "LAwMGNxwVQR7SYKgTR4BlVloV", "DRgGAqXNfkYOHoAUlcZDH5uDh6AEh7SYKgTR4Bk3Dn0",
  "EoThwYKI9pMGQ3R4Bl5PqV", "EpsAACs7VBDEI9pMGQ3R4BlYPqV", "MAwGEwAAAFMeMAABEYHRHtJguDR4Bk6Dn1", "0wMGLAlIQAAESgXtJguDR4BkSDn0",
  "NcFgAAAkYLGlMhIZsEjBpYIoAAicDJguDR4BjZKoz", "NocFFpwigACKQIuDR4BiWKoy", "NWFRujdQbqDdLlLADiWAEAAPhgHR4BhXHlR", "3G+N3Bu4NwAA/YHR4BhXClw",
  "JoDTQDCgNhRuMhMF9vDieAFaAwgbhA3AACEyDeQbpckAOJ4AVOiAD44B0AsDgBh1HnV", "DaQNSAxQNhRuUZCYL/eHFEALIGoN1BupyIAQRUG6g3S5SwA4ogBAAD5IBsDgBhXHlU", "BoZYWChkKGQ4SPABDgBiXspV", "GnBKBKBxCEIADgBhWpp0",
  "HAODipAAAUmFDAACmMx7gADgBh4pqV", "CgUNIqQAAFEYUMAAKENjgADgBhYJqV", "3WETAACjCyyDfwbqDcYG7gBg0Ek0", "uAYuAZcBuDCjcZCYL7eHF0AIg3CBuAAEBBkG8g3S5IAcXQAmAJE4ABiVHnV",
  "BXADFcAMuA2FG4yEwX28OL4AVOAiAFZEG4QN5BvIN0uSAHF8AKnRAB9cAiAEmQABiVHnV", "v4Aa/gBqcBEAKywo3GQmC+3hxhACpwEQAqiINwAAgoMg3kG6XJADjCAFTogA+yAfAwmQABiVHnV", "BZAdkB6qwo3KMhMF/vDjGAHVG6g3U5EAIOCoN1BulylgBxjACAAH2wCYAmQABh3HlV", "FsB2wHEGQwo3KMhMF/vDjKAEING6g3U5EAISCoN1BulylgBxlACAAH3QCoGhgABh3HlV",
  "XgXgHBvDCjcZCYL7eHGcANDCjcoyEwX+8OM4AVTABgABhVpoV", "Dg0Eo8cKOERgABWdCQ9sgAABh6Lo1", "F4BwQiMAAKzvFRKGkgAABhWpp1", "J0wAAFZ2ERgABXHWQb8eDdQbjA3cAAABg0Ek1",
  "BtwDgDgQg3xujeUVhuAZmm0", "G6BQFBCDfG6N5huATFmz", "NSBIECBv4N1BuAUFmS", "BgYSeMaJZJgmIA09gRBlaSp1"]

private def bank128 : Array String := #[
  "DTAwk8RLDBgAARBiZKp0", "bxxkgVI3KbJfxw48gBwqXKbLYwceQAmAADBhWqpT", "BMGZgHYKcEQAnLgwAAAnNaKEAADBiYtpV", "BqnBEAJopwMAY2AYg3EG4AAQiBSBvIN0uSAHH0AKnRAB/UAqEAADBh1HnU",
  "BuqcDAGNgGjdG6nIgBCYEoG6g3S5SwA4/gBAAD+4BEAADBhXHlT", "E01OCIATIXBwEG4g3AACFQKQN5BulyQA5AgBUMAGADBiVHnV", "LuEWAAE0eMKkblNgv44cgwApKNyjIZBf7w5BgBYUblGQmC/3hyDACkblQW8MOQYAcUUAIADBiVqoV", "mmAAAnQwiMAAKzqqN0bqciAEMgSgbqDdLlLADkKAEAAP+gFRwAADBh3HlV",
  "0AABMhhFgABMhsFOCIAT4XBgAABPhpwAADBhZtpU", "1l4U4IgBMQaMEWjBg4NpT", "YNGA0osOjLDYtDCywABiYtpV", "2aA1KANI3QW0MORoAVoDEG4g3AACAIDIN5BulyQA5GgBU6IAPBQB8CwABhVHnU",
  "NpA1UA0jcqC3hhyPACyBo3RupyIAQDAVBuoN0uUsAOR4AQAA8HAGwABg3HlT", "HgK4AyuAMhG6N1ORACAoCoN1BulylgByRACAAHhIAzJogAABiXHlV", "NgGAYBDUIYKAxogAABh5qqV", "bSBSAUFCbAACeNogAABhWFp0",
  "E4yCgYOjBg2JQgAABhaNpV", "DU4yCgYOjGJQgAABhWqpU", "fBSEbAACk0gAAKTUgAAKYwoYAAUmsIwgAABiZlqV", "BsAwDAiwZChgABRFM3QwgAABh5vqV",
  "FghEwAApiAAAUx2AAAKMMJsAAJiDMCAgAABhaFp1", "1whEwAAoQktSwmwAAmYNggAABg3lp0", "bCLAACagqLIN+PBuoN7FGBuATEiz", "zAbMBnAcAg3EG4AAQZAZBvIN0uSAHKUAIhpACFABi1HnV",
  "SBICgKBTgIgBWeM0RdsAFABi5jn1", "DIMgJAJA2onNsAFABiWFp1", "ZBkHHGaCSjcoyGTX+8OVYAdSVyjIZPdwcqwAuGoAFABiWKp1", "GhoFAUCnARACs8Zqs5IAFABh3sp1",
  "DXgOA4IQbgAAJ0ON0bsaUyEhmwS6BxhvIAFABhZGm0", "b4HAcEIN+XG6N1ABg0omT", "GqChCDfG6N2NKZCQzYJAgKMN1ABg2Gmy", "DAzAwig8UNLPDBPwAMDBj5FqV"]

private def bank129 : Array String := #[
  "G8cZIJKNyjIZJf7w5bgBsSVyjIZLdwctwAmAADBhWKpU", "EpqY1xTITjuwUlTgRACkigZGAY2AYg3EG4AAQtAUgbyDdLkgBy5ACp0QAeYgDYEAADBh1HnV", "DZTY0pkJwzYKIqlBkYBjYBo3RupyIAQvASgbqDdLlLADl2AEAAPMwBEAADBhXHlU", "BiU2NKZCcM2CkynCLGlMhPmbBSeJTUxrimQnHdgpjRkpsaUyE4ZsFMUtAAADBhWjp1",
  "arwpwIgBQhowlSjBg4MpU", "GCWAylADSN0FtDDmCAE2gDEG4g3AACGoDIN5BulyQA5ggBU6IAPOQBc0CwABh1HnV", "DRglgMqgDSNyoLeGHMMAJyAaN0bqciAENwFQbqDdLlLADmGAEAAPOwB0CwABhXHlU", "wFuAGUoAaRugtoYcxQAocAYg3AACHIDIN5BulyQA5igBU6IAPPQBM8CwABh1HnV",
  "MGpBlUAaRuVBbww5jgBOQDRujdTkQAh2AqDdQbpcpYAcxwAgAB5+AJgCwABhXHlV", "G6qEg3AAAk4Pg3UG7KMDewABg0Ek0", "PAoeEhPJBLRlMhkl928SZAZwVY0AABh2FpV", "EhtAh0YIfCQg0AABhYNp1",
  "GggSnCLGlMhPmbBTGU2NKZCcM2CmMg3AAAloPg3UG4ijA30AABg0Ek0", "lNjSmQnDNgpMpwixpTIT5mwUIZTY0pkJwzYKEMg3AAAl4Pg3UG4AABQwRgbuAAABg0Ek1", "BqsImAAFGFlkG7GlMhIZsEggfBuoN1FGBuATEi0", "8PA4DghBuAAAUnG6N2NKZCQzYJRgLGlMhIZsEhgWG/gAFABhZmm1",
  "N8DgOCEG6uN0bgAASKBAAAlKAsN1ABg5ImU", "0QUFCEG+N0bsaUyEhmwSnAWNKZCQzYJHAsN1ABg2Gmz", "1QUIQb43RukLSCsN1ABg2omS", "0AAIEQDjfG6nIgBAiAXBu4NwAA+WAVABg4Clx",
  "0mBcb434b8NwAA+aAVABg1Clw", "DVOiAD1kAWG7DeeBVkBbBvYN1ABgyChv", "MAMDOYDXAXA+CUU/LpZLod1QjRDBpZMqV", "B4Hg3EYDjA9g2BYJSfLpZLod1QjRDBo6Sp1",
  "24LgYOBuAWBYKfLpZLod1QjRDBoZvpU", "BuhoYoOgODhLpZLod1QjRDBnXjpT", "UAMBQA87BKYUHD8ulkJ+3TBtUBoXLo1", "aDAYMBrMAeYGtJVDaYSGQcf/+PoSpG5sF9HDnaAGKlzYZGDnaAE/LpZCft0wbRDBoXNoU",
  "BgYYGtgGtgHChgABSaMOChD8ulkvt0wbRDBoXtqV", "G7B7BwiYAAURVnAIbuDehuYNz8ulkvt0wbRDBn2Gm0", "uBWB1gc4BDcAAApLg3ob4YN/H5dCcl9uq0bRDBpYmm1", "bNwBzcAa0lUNphIZFx//49QWJwCG6rg3obn5dCcl9uq0bRDBo0omU"]

private def bank130 : Array String := #[
  "8PwwAACkwiYAAUmoCG4AABTFwb0N0MG5kgAEUBiaGm1", "G+H4atQENyVwb0N0MG5kgAEUBiYGm0", "WHYYQXQHi4Gigx0IYYYYAUBjYtqV", "bOgHOgHi0lUNphIZBx//4/QagIbuDehuxpTISBmwURMG5jgYAUBiWGm0",
  "MHmhCLGlMhJmbBSWNKZCQM2Ck1AQ343BvQ3Y0pkJAzYKYmDfxiqAAUBi0mm1", "BsImAAFEVZwCG6UBuDclMG5iqAAUBiZImU", "aEpsaUyE4ZsFJY0pkJAzYKTCLGlMhJmbBTFjSmQkDNgpjUBDdwb0N2NKZCQM2CjCYN/GWAAUBiWGm1", "Bsp4AAFEVYRMAAKEJLUBDdwb0N6UwbmWAAUBh2omU",
  "bmeH4Hi0YWAAUBhZKnz", "1EEAQKYUBg1qny", "BYHAwBwMAfHbAdsH4dXGIc0ARBwBjZtqV", "3YO2A7YDjYDoeD0Kc0ARBwBi2pp0",
  "a8GbAZsBlS5TX7GDoeAEhvw3obow30ARBwBiWGmz", "gWDJgMmA6sDoTQpxTQBkABi2Fp1", "BpQVBWB1gZUuU1+xg6JgBIb8N6G7GlMhIM2CaLDdTQBkABiWGm0", "BtQVgdYGkrlGQx+7g6KgBIb8N6G+rDfQBkABh2omT",
  "B4DGD5gPmAyAYDo8NQoSzwBBwBi2pqV", "GhB4YMBgwGVLlNfsYOjIASG/DehujDezwBBwBiWGm0", "GhIFA2BtgZUuU1+xg6NgBIb8N6G7GlMhIGbBSWG/rPAkABiWGm1", "bIFA2BtgaSuUZDH7uDo6AEhvw3obqsN7PAkABh2omU",
  "NWBYCpcpr9jB0fACkrlGQx+7g6PgBZfAkABhVDnz", "3w8OG/Dc4G7g3kABg1Cly", "FgaCzhwqJDwRSzxwABi4FpV", "BrBgksBpUgAABJFSzxwABiWKn0",
  "TAYRnQAAUlisDhoGgxS5WBwABi4rp1", "BOmAAArOqAAABRE8Dhvw3OBu4NwAAJBAqKWBwABiVCl1", "a4GDhuBrSwKWBwABh5uo0", "BtDFHQU4WBwABhXLoz",
  "NWBQKlzYZGDpeAFJXGQyGbg6XgBaBwABg3DoS", "YGExw4SeBkAABh6Sp1", "aYGExw4SeBkAABh5Jp0", "BqwLAkJYAASx8MkQABJQRkAABhSDpT"]

private def bank131 : Array String := #[
  "KA8B1mAdmAYQEN+G9DdGG/pLsQAMDBj2Gm1", "ChIRGAZGAcgQ34b0N9Yb+ku1AADBjWomV", "GjBmaDQJQAAErBku1AADBi5Kn0", "DAMAAABScwqRuU16/jh09ACko3KMhj1/vDp6AFhRuUZCXr/eHT0AKRuU9bww6egBIUUX4KADBjVqn1",
  "GBgAAAURQkDSD2gAAJeCoosQYADBjVEn1", "UFCERgABWdV4b8NzgbuDcAACWQKii1AADBi1Cl1", "1YFgJYSwAAkoPhkiAAJDAgAAJ8Ki1AADBiZjpU", "Brg4QlgABJwRBJEAASKBEW1AADBh3jpT",
  "GwjgABKQZFOFU6IAPvwBYbsN/hTBgyChy", "C2AxQMDAOwzDZQDECg8oTwJASUBi3qqV", "BQdwZAkrjIZDNwdSwAkanRAB+GALDfbBvYNxPAkB4BiSCh1", "DQYDKgMw0FAyKxQ/AkB4Bh1qn0",
  "NUGCKOnAQkB4BhYOoz", "ChMgDMFAiaBx9EAB4Bi5uoV", "3Q0NiQhFgABNGnAh9EAB4BiXLo0", "DE0A00A4UMAAKSwlhQ4GNEAB4BiZvqV",
  "bRCJgABRFWwhNgABMhSNk1mhh+eAI0uWwU1HvTj88AdEAB4Bh2Fp0", "BDQ2KIRYAATYSOnBH8AB4Bh6Oo1", "0Q0NiiEWAAE6GnBH8AB4Bh3Lo0", "sgDwDDwDuDhv4N3Bu4NyNF8AB4BiVCl1",
  "GIRMAAKIgAAFEdhNgABMQXg4GAAAAoQ4Y8AB4Bh6Mp1", "BuQiYAAUx1hNgABMwZAgwZU8AB4BhXsp0", "DYRYAATUFRTAIG/g3KBv4Bg0FmT", "BpgYQQN+HBvoN7Bv4Bg0Eky",
  "MBMA3BwUFoD4MOg2QBRrgBiyDqV", "2oFoDWgNJXKMhj93B1pACp0QAfwgCw36Cwb2DeQBRrgBiSCh0", "BvhmDSVy2mEhj1H//j+MAUlG5RkMev94dawAqCSuUZDH7uDrWAFRrgBh2Knz", "QYAzgcNoO4OjivBzQDBrgBi4Lp1",
  "N0NhCg6cFDQDBrgBiZOo0", "N4VwDUHBJRuMhkF9vDriAEwSVxkMhm4OuIATBrgBh3MoT", "BgUDKAbKAdQKdEAH9YAsNyOwb2DfRZABrgBiyCh1", "DhXANXAPYTYAATRcGJiAAJsJhGJABrgBiaMp1"]

private def bank132 : Array String := #[
  "NIWgNaA4TYAATxoyYgACdCxSO4BrgBi3sp0", "GwiwAAmQkvKQ34b0N8Ybu4BrgBiWomT", "CXADSBaA0lcZDIZuDr2AFJXKMhj93B17ACp0QAf5gCw3kLBvYNxFjmNGDgBjyCh1", "MFwNIbgAAJo8N6G+AAASkFhuIscwIDgBjYImV",
  "NxYDEA6FwMgwXA0scwIDgBi4tp0", "avAdEQGAQNyXwblA3cwIDgBiTFmz", "BIgYUbTITJbt4f9gC6QBukAY0lctphIY9R//4/7AEIG4AACbCcDcoG5lDcQGDgBjzFm1", "FqQaQaSjcoyGPX+8OwoAfBu4N3BvIGkcQGDgBjVCl1",
  "DTB0DdA0lcoyGP3cHYcAKnRAB/+ALDeQsG9g3kcQGDgBiyCh0", "DqAbqAYgYaEAAAFJrFDUkcQYDgBjVqn1", "GCYGmBmHCbAACbC4GHScQABRHhiUEd1ADgBjaMp1", "EQRBsIjAACqKpgEDcAABNQfBuUDdSR1ADgBizFm1",
  "GwiwAAnwgAAJ8JKQ3AAATcHhvQ3wAACSwLDeR1ADgBiZomU", "bCLAACYgiKQ3kXhvQ3QAACTQLDd1ADgBh3omT", "aYGEEDfhwb6Dc0FsG7gBg0Eky", "SD4G+BjSVy2mEhj1H//jwaAEhuYcN6G7GlMhIZsEogQAAJSw314PsABiaGm1",
  "GyD4GNJXLaYSGPUf/+PB4ASG5hw3obsaUyEhmwSmBAAAkiw314PsABiYGm0", "NAAAAKTTAdMBkN1Chu49oPsABi3omV", "2BmBmBAAAFEdmHGgPsABiaFpV", "GvBsGwWtmgPsABh1lpU",
  "w1AqXNhkYOz4ARpK5bTCQx6j//x4XACQ3Y+G9DdjSmQkM2CWwIAAEqFhuYAXYABh5mm1", "JMDTAxpK5bTCQx6j//x4ZACQ3UOG9DdjSmQkM2CXQIAAEuFhu5wBYABh5mm1", "2ERgABVFVJXKMhj93B2jACp0QAeGwAsN2G8hYN7BuI0BYABhyCh1", "DfDjMGkrltMJDHqP//Hh0AKSjcoyGPX+8O0oARpctgnqPenHh0AJKkrlGQx+7g7SgB0BYABhWKn0",
  "qwDVgMrgDYoyU6MaUyE5ZsFJZA0tPAYFABiYtqV", "GsgbC4EpsaUyE4ZsFEeG9DcAACTgsN/AYFABh2Gm0", "CQxoJTY0pkJwzYKYkNwAACk8N6G7GlMhIZsEhwEAACUgsN9CEgABh6Gm1", "FwNAAAKEJDcAAAojw3obsaUyEhmwSsEAACRICw308EgABh4ImV",
  "G40EpsaUyE4ZsFGEhvrw3obsaUyEhmwSLAQAAJaCw38EgABhZmm0", "BIKwGrAcpwoxpTIT5mwUmjJToxpTITlmwUoeEtNKAFABiXtqV", "LgQiYAAURAAAKIgAAFOEhvvDehuxpTISGbBIIEAACR4Cw301YAABh5ImV", "GiEpwixpTIT5mwUxlNjSmQnDNgpjKbGlMhOGbBQQSG/DehuxpTISGbBJEBAAAkMCw31YAABhWGm0"]

private def bank133 : Array String := #[
  "NBKbGlMhOGbBSZThFjSmQnzNgoQymxpTIThmwUIZTY0pkJwzYKGCQ34b0N2NKZCQzYJJgIAAEigWG9khe+jAPDBk2Gm1", "1WETAACjCyqKQ34b0N2NKZCQzYJHAgAASVAWG8he+jAPDBkWomU", "aYGEEDdjSmQkM2CS4CxpTISGbBJIFwb6DcAACWoDYNxe+jAPDBj0Ekz", "aYGEEDdYVkFcG+g33BbBu+jAPDBizEiy",
  "BpDchuAAH3wDIN5BulyQA7fgBU6IAPG4ATAPDBh4HnR", "FBQIEAQJKKLQNGAUBiaPp1", "DVBQIEAQJKKLQNGAUBiXjp0", "DZAiQKkblNev44dxQApKNyjIY9f7w7igBYUblGQl6/3h3FACkblPW8MO4oAdGAUBh1qnz",
  "UEUEIEDBCFBiAIAUBi5pqV", "GyBEgRGD5qd8QAmjQ+agACaJiAIAUBiVpp0", "FCUJGD5qd8QAnjng+agACeIAABSWNKZCQM2CkqAIAUBh6Lp1", "BtCUJGD5qd8QAmQ54PmoAAmQqqAIAUBh1lp0",
  "BsYPkp3xACbC+KgACbDGT4Kd8QAmwsr4KdxACIg8N+G4AAIiCIAUBhRilz", "CsDYSM3wKlqljMJFJOP///K+cAN2AYwd2AahQ8GTAdSGBABwBiWpqV", "aeBlS5ssjB3TACTAZUjc2C+jh3TACTAZDfG6N0YbmBABwBh2Gm0", "NAoCpc2WRg7qgBjAypG5sF9HDuqAGMDIb43RuxpTISBmwUlhu4YkAABh2Gm1",
  "GlAkrjIZLNwd1wAxgaSjcZDIL7eHdcAMYGQ3xujdVhuYkAABhWomU", "DXgeB8FO4gBGwcb43AABGwTgbuDdlkAABg4Clz", "RdgGGwBsdYHdHHdSDACBwBiWpqV", "BtcMBlSNzYL6OHd0AJUjcpr1/HDu6AEhvjdG6MNzACBwBh2Gm0",
  "GhWDAZUjc2C+jh3fACVI3Ka9fxw7vgBIb43RuxpTISBmwUlhu4MBIABh2Gm1", "BtYMBpKNxkMgvt4d4QApKNyjIY9f7w7wgBIb43Ruqw3MBIABhWomU", "JQPoPoDlA/oDnAAAmw2CYo9wBpwBiyDp1", "2A7S2AMqRubBfRw7ygBLYAyG+N0bsN1DgBpwBiWGm1",
  "B4HF4BlSNzYL6OHecAJeAZDfcbo3RhuoUABwBh5Gm1", "FBHQHhUjc2C+jh3pADoENy4DxujdjSmQkBmwVlhuoEBYABh0mm1", "FBaD4saUyEis2CslSNzYL6OHesALGlMhIDNgrJDfG6N2NKZCQGbBVFhuoFYAABh2Gm1", "UFr4igACqKSjcZDIL7eHe0AKpDfG6N9WG6jQAABhWomV",
  "Br4lAAFOHlfBTuIARiBxvjcAAEYgTgbuDcAABMIHQAABg4Cl0", "GyK4OCnRAB5pACw3YbjCgAB5pACASChz", "CIOINQ1DSEqAAE5oghQQD0kABi4OpV", "Hh+HCRQAArKhpUuU1+xg76gBIb43RujDdRQNBBwBi2Gm1"]

private def bank134 : Array String := #[
  "oCghJjSmQkpmwVRUGNKZCQGbBVFJXKMhj93B33ACQ3xujfWG6h6AFIWDBj2omV", "EYPkpx8QArL4igACsxk+CnHxACs6p0QAecQAsN2G4AACawIAAecQAqHoCwWDBjSCh1", "BsJUAAJsL5Rgp3xACbCAAAmwxk+CnfEAJsL4KdxACPQON8bgAAj0CcDdwbgAAJtAnoCwWDBi5il0", "NhKgABOhfKMFO+IAToaV8FO4gBH4HG+NwAAR+BcG/Dd4WwWDBh3ilz",
  "FUBhgBgHBEXgI4JAABh2pp1", "N0A0Aw0A0lG5RkMev94cAIAL4KdxACIYDjfhuAACIYDw34b44JAABhYil0", "BoAcA8gBwDSVyjIY/dwcAYAKnRAB57ACw3aAAAPPYAbBvYN1GgAABhSCh1", "GAGAcEAAAUR28JAJAABhaJp1",
  "0YBgULWEJAABg1pp0", "B4cfG4JhFngeAABhYuqV", "BpwOG4fBEr4eAABg3qo0", "6A4DgSVyjIY/dwcBoAKnRAB6FACw36AAAPQoAbBvYN3AOAABhSCh1",
  "4HDcMAAAojxtAAAFCHw8AAABg6Ko1", "BqhR0epFMogAVqo0", "kbKLA0MTcE7ANVANoFUAygfBTuIARVAcb8NwAARVAeG/DddcBhYABixil1", "aFHR7IPiUAAURoICF2wBYABiVqo1",
  "BRGD5KcfEAKy+IoAArMZPgpx8QArOxg+inPiAFMUjZRYGhidgvoUAAUx2wBYABh2FqV", "HB8B5QHoZQG+CncQAi2A434bgAAi2A8N+G8huIOBYABiZCl1", "ECPSOiMHyU58QAow0II8gBYABh3LpV", "BkJFAACsvlGCnHxACs7GD6Kc+IAUoZAh9CgAClDqkgBYABhXsqV",
  "bGD5Kc+IAU4XxKAAKcMZPgpz4gBTh5Qgb8N9BvYABg0FmU", "BphGEEDfjhvoN7BvYABg0Ekz", "JMA6oDqgNkDsOEEpQADXSUBi3qqV", "BohZAbIHZAa0lcNphIY9R//49FAFJRuUZDHr/eHBKACYJK5RkMfu4OCUAHXSUBiWKn0",
  "C4AwgC4A0lG5RkMev94cE4AL4KdxACNIC4N8bgAAjSAuDdwbgAAFJU4ANd4Bi5il1", "BqOAfQI4BpK5RkMfu4OCkAFTogA9QgBYbqgAB6hADYN7Bu4ANd4BiSCh0", "4DgSVyjIY/dwcFYAKnRAB6jACw3AAAKYgAB6jADYN7BvYAgNd4BiyCh1", "CiIeAeh4BpKNyjIY9f7w4LQAXwU7iAEbwFwb43AABG8BcG7g3AAAKEOgANd4BiaCl1",
  "bqJAYkBpKNyjIY9f7w4LwAXwU7iAEcQHhvjcAAEcQHhvw3Zdd4Bh4il0", "FAtAZwHAp0QAeqQAsN+gAAD1SAGwb2Dd9ALKNd4BjyCh1", "GhHAa0B6tAb4KdxACOoDw3xuAACOoDw34btBvIAKNd4BjZCl1", "BEJFAACsvlGCnHxACs7GD6Kc+IAUxox9CgACmLFIAKNd4Bi3sqV"]

private def bank135 : Array String := #[
  "Gxg+SnPiAFCF8SgAChDGT4Kc+IAUISUhvjdG+MNzABrgBh2omU", "GGQG5AawLAm4ZCaaeDRgIUBjWpqV", "DR4DTBQDWkqhtMJDIOP//HrYArSVw2mEhj1H//j1sAQgbq+DfQb+DRgIUBizFm0", "CgMoA0lG4yGQX28OD0AFJRuUZDHr/eHB6AC+CncQAj+A8N8bgAAj+A8N+G4AABSRP4NGDgBjYil1",
  "E1MFAOIIgCBuAAAUIeG+g3l4NGDgBizFm1", "BuQSCSuMhkM3BwggApK5RkMfu4OEEAFTogA9cgBYb6gAB65ADYN7Bv4NGDgBiSCh0", "MLQDZgOnANJRuMhkF9vDhDABKkblNev44cIYAL4KdxACIUA43xuAACIUA8N+G9ngtoABiRil1", "BOBjwHQ+IoAArK0lUNphIZBx//49lAHQgbgAAFOHwb6DezwCAIUBizFm1",
  "GSGDAaSjcZDIL7eHCOAC+CncQAiJAPDfG4AAIiQDw34b7Z4PBDgBi4il1", "xIPiKAAKykrjIZDNwcJIAOqdEAHsEALDdUAAPYIAbBvYN7PAIDgBiSCh1", "Br4lAAFGFlIbqLjdG+AAAJrAsN/AIDgBh4ImU", "ISUAAKS+UYKc+IAUkAAApMZPgpz4gBSSG4AABRwcbo3QAABNoFhuIADgBhaImV",
  "BsJKAAFEXyjBTnxACiKpDeRcbo3QAABN4FhuIADgBhXomU", "aYRhBA344b6DdUFsG7gBg0Ekz", "BVANZANTANXAMqRubBfRw4UwAUlG5RkMev94cKYAL4KdxACJUA43xuAACJUA8N+G+ig9YABiRil1", "CQcJFAACssatJXDaYSGPUf/+PdQBIb8NwAAE0TBvooBR4UBi2Gm1",
  "QkUAAKo4qtJXDaYSGPUf/+PdwBIb7w3RuxpTISDNgncCAAAniYN9FAKAUBiaGm1", "CQ7DgNJRuUZDHr/eHCyAC+CncQAibAON8bgAAibAPDfhvukgXYABiZil1", "EJFAACsyGpK5RkMfu4OFsAFTogA9pgBYbsN1QAA9pgBsG9g30UBYABhyCh1", "EJ0jB8lMa4pkJ/7sFZnR8WNKZCdWbBWZ0jJ8FMa4pkJ/7sFZnRjSmQnBmwVkhvjdG7GlMhIM2CfQIAACdCw39ogAABh2Gm1",
  "BsYPkpx8QAqi+IoAAqjGT4KcfEAKoqkN8bo3Y0pkJBmwT4QAAE/gWG+ggAABhWomV", "aYRhBA3Y0pkJBmwTBAWNKZCQZsExB4b6DcAABOUBsG4gAABg0Ek0", "GmEYQQNzFDBeG+g3nBbBuATEiz", "0huQ3fBTuIARTgEAAPhQBkG8g3S5IAcMoAKnRAB7dACAYHnS",
  "GgAB8OAKN0bqQKoN1BulylgBwzgAgAB7fACAXnlR", "DSG5DcAAPiQBEG4g3S5IAcNIAKnRAB7hACAVnnQ", "GxYCo3RvQ3obpcpYAcNYALjAKAVnlP", "DAwAdmHMHAwBmHqB1WeGyrqxmoZAdTBoWFp1",
  "BAYAZhvKNxkMgvt4cN4AOyDe8b0N2O3sJAD0TBvZ4bKuvGoZAdTBn5omV", "2BgDY2FG4yHwX28OHEAGQb3w3UG+dvBAD8TBv4bKuvGoZAdTBnWIn0", "NgYA2N5RuMhkF9vDhzABkG943ob529hIAeQmDcbKuvGoZAdTBm3omT", "CGANhgDgYA0OAN5RuMhkF9vDh1ABkG943obssAYYG9hIAewmDdyQhsq68ahkB5Bn3omV"]

private def bank136 : Array String := #[
  "bGAMEGAdBgGmBTAEATREDCWAABiaFp1", "bMBhDAdDAawUwBAE8TCWAABh5Fp0", "GjdBZQw4ewAbSBvmBfg3JRgbiWAABhTEiz", "NKNzYLqOHD6ACUGUHQ3UFAwb2AABg4mmy",
  "OgZg7QBsKNxkPgvt4cP4ALgwoN03ggB6gmDeRbTgBwBi4on1", "EoGwCgG8o3GQyC+3hxAgA3INyg8b0N9a8pkMLFgkiYN5FteAABiUFmV", "GjMAdgwlGBo4VteAABh0kp0", "1jAMsAw2Ctizg9eAABhWEkz",
  "1lKNzYLqOHEOADIN08b0NxwMoMwb+AABg3mmy", "DBwwcYGFgsDhgqGgABi4tp1", "DZQAASRlAABLhkx9IAEkQ4AOA+CMEwAABh4wpU", "C7AAAliwo3GQ+C+3hxGgAyDeGA+G6g3zt4IAeMCYN7GPoAABiWIn1",
  "DbtjyQAJELyjcZDIL7eHEeADIN4YDxvQ3zt7CQA8oEwbmPoAABh3omU", "YHKeAABSQwOGAYJgTAUExQAABiZRp1", "NDA1QwOGAYJgTAExQAABh5xpU", "UmU8AACjCMHKeAABTGMDCwWBwxQAABh4sp1",
  "DVaUYMYOMDCwWAxQAABhYtpU", "BoAAEjBAAAloLHkgASMFsBsBYJQAABg5Qoz", "Bqi+K8DwOEAYMoy", "GsKNxkPgvt4cToAJRubBdRw4nQAXlG4yGQX28OJ0AG4BugsoYcToAMAXLoR",
  "GDAHwYAYGAbHnINwYDxvQ3zewkAPqBMG9lJLDIADBj0FmV", "bYFG9sFqjh9wMg346G44GYN1JLDIADBjYmm0", "BBgHgwBgYBsecg3xvQ3zewkAPyBMG9lFAfSADBj0FmV", "DwHYAAAFESje2C1Rw/YHZBvx43objgZg3sooDIADBjaGm1",
  "aSB8alG9sFqjh/QMg3I8b0NygzBuooDIADBi3mm0", "bIGBzDHDgoDIADBiYwpT", "G2HMGxzDDhDIADBh4Noy", "MEkKpjRukZD4L/94lKAoB5KGhaEB0B4Bi6PpV",
  "0wSQqmNG6RkPgv/3iSKZKGhaEB0B4Bi3tpU", "BsYEYEQN/BuUDd7CQA8cBEB0B4BiUFmT", "akhVMaN0TIfBf/vEiFKA1DhuoN3QHggB5ICYNx0B4Bh4Iny", "CWHwOHwRDAAAEmEkD0ICoDgBi6Ek1"]

private def bank137 : Array String := #[
  "alh8Dh8EQwAABKhsIg4DgBiyDk0", "NzTkG+N6G+AAASxewkAPPATBuIg4DgBiWomT", "BqSFUxo3RMh8F/+8SEFJCqY0bomQ+C//eJEKUB8N1Buw6A8EAPRATBu4DgBhYIny", "BQB514BlG9sFqjh6YCkhVMaN0TIfBf/vEmGQbkY3obgAASkwbyURWngABjUmm1",
  "2GAyNJCqY0bomQ+C//eJIyDcQxvQ3AAAlQvYSAHqgJg3URWngABi0omU", "wAAAKSkhVMaN0zIfBf/vEnBRJQ0KwRWngABi3tp1", "NVmDYJglgpAEASkERWngABiWFpU", "BqgkhVMaN0TIfBf/vErBSQqmNG6JkPgv/3iRgpIVTGjdEyHwX/7xJh4bqDd0B0B4IAe2AmDdWngABh4Inz",
  "3sAb4LFDD3QHsAIG9Kovg30UYG/gABgzEiy", "a0KUb2wWqOHvgNwDfBYoYe+A3gABg3roR", "aC7Y5BuxjdG8w3cAKCjTBi6Gm1", "+AwzDAABFGQbuBhw3UG+vBAD4wEwbiaAAMDBiZon1",
  "BoQXbHRIN8b0N4wb6AAMDBh2Gm0", "GsbGAACJDIN6GOG6g3eCAHzgJg3MDBhUFnz", "CwMGNjY9IAEWGQb8Y3obgAAJzPYSAH0gJg3EOoAADBiXomV", "IwIwMwGLWEwKQoAADBh6Jp1",
  "GzBMGwZYsEoAADBhWpp0", "3sDsBYGPEgATIYlMDBgykkz", "EgaC7Y5BvjdG8w3kWAGwaCBjXmm1", "G2Fh4JSCOFYAbB4BiUkp0",
  "OF2RlBSAAEXByIhGgLB4BiXtqV", "GjARkYAAIyDIN1eG6g3IMG+gLB4Bh2In0", "Dfg+BwSIYZbB4BhSDkz", "YBCYCYBYGCFngAPHhiSDk1",
  "DTDMMAAEfBkG4AACaPDdQbzwQA/0BsG/gAPHhh2on0", "CYJg2BIQxYKkAFB4Bh5pqV", "DOwOwFg24MAAAEzBAAAKI+8AB4Bh6Ek1", "1Pg+BwiGAAAE1B18AB4BhXkk0",
  "DYwIwGPSABE4GliBv4NygbvYSAHhQD4Bg0FmT", "CQXbHSAAEUgSJGIRoBRrgBi3uqV", "MDGxsekACKwOyDfG9DdgwbiDABrgBiWomV", "BphnmAACLQMg34bqDfGPEgATxeCAHiwCYNzABrgBh2In0"]

private def bank138 : Array String := #[
  "MM8wAAReBkG7HhIAFJ4bqDfGPEgATIXggB40AmDexxLhWQoIUBlWIn1", "DTDPNj0gARiBkG6uN6G+AAAJsL2EgB48AmDdxLhWQoIUBk3omU", "b8HwOBEQwMLLhWQoIUBkSDkz", "BRCwBwsAbHIN8b0N0AAATkwb6G8lwrId4UBl2Gm1",
  "BlOAdOAbHpAAjcDIN8b0N6AAAExBewkAPKgEwb6G8lwrLzgUBl3omV", "BCnAOnANj0gARyBSQbq43obgAAJmC9hIAeXAJg3sQ3kuFZDgUBl0omV", "DYcA4cA81ZBvrjehuAAAmQmDfQ3kuFZDgUBlUmm1", "NjAjAzAWobxTcedOPNgGcAAI9ArcN4pqPOnHmwDMAQBNoE3kuFZDgUBk3lp0",
  "mCYNgAAAKTMeEgAUlYKYAgCbwPkuFZDgUBkaFp1", "DZgmDYFZYKYAgCcQPkuFZDgUBkWFp0", "N7A7AWBjxIAE9BCBuIui+DeYUYG8uFZDgUBjzEiz", "GgAAiKAgAAjiAsMekACIoDcFwUuFZDgUBj4roS",
  "0cFzBc0NCFZDgUBi2LoR", "bw3xvjecG7gUBhXClw", "2BDgHYeE4BgZGOOULAABiVkk1", "a4GHIGsHvAdYWFOULAABh4NpU",
  "IsA42AOYCwM4cM7WILAABiYrp1", "1jYN42RWaGHrwD4Yg33QD4b0NzYDewkAPXgGwb2ILAABh0FmU", "YBg4BjfFYoYexAIg3OAGA+G+VA8EAPYgGwbySYLAABiYIn1", "cAYMA/ADBegAAFEcFYAwAAChDJoLAABh6Rp1",
  "aCgGGBCAYXqguAbLoLAABhYsp0", "DUYDMAb4rFDD24BG6KyhhyQgAvGyKzQw9uAbAABg1loz", "CYHmAcwAAAJytQ3ig486ce5AOwJA3zA3UA+0A1gbiSKSAABiTEi1", "2oOED+gOG9wXA8EAPdgGwbyKSAABh4In0",
  "FmG8H4dlBzBuAwc54SAABh5QqV", "aYZgqRrgQYHYV4SAABhYPpU", "DKAbKAewAAAJsK1DeKDjzpx8EA7AEDemA0wMoDWBupoBYABhzEi1", "FwFwLgWVQ3ibBx914+GAeG9DdGQLBupYBoABh3mm1",
  "B+A34D0FlUN4mwcfdePigHRBvqB8N6G/4GCB2DdRwQAABh5Gm1", "WgFoDSgEG6uvDeoKgeCAHxwDYN1JAAABhYIn1", "DRMAxgmDGGXMAABMwZAAABg5ro0", "BosBmFgmJqKAWLoz"]

private def bank139 : Array String := #[
  "BoYCyqG8TYOPuvHzQCwo3GQ+C+3hybgAy1DeKDjzpx80AmHgABg3uoS", "HBMEkAAJSoSY9kACU4gVw4YZgwDgBjYOpV", "LgGBeAeuBeAdYWFOWAwDgBiZwpV", "TgBQMUDDgBBvw3ob3gbYN3LBpoABiXmm1",
  "E4AOA1jwSABWeG9De8BWwbuSCLAABiZGm1", "CoEpsAACs6KAqIN+G9DfINbBu5YLAABh2Gm1", "BqMAjAZgDfFYoYfZAI3RWUMOUMAF42RWaGH2QDYLAABhVlo0", "HBMEkAAJcIhJj2QAJcLFcOGH4AABiYOpV",
  "TAAAkILoH0Hw3UG9wXA8EAPugGwbuKOSAABiZIn1", "DBjBsQasBAwHMFGHoSAABiZwpV", "Bh6YK6rgQYHYU5oSAABh4NpV", "NmCYBgeUbjIZFfbw5TQAXlG0yGRW7eH4wCjLoSAABhWLo0",
  "FYAYAYDiDBgOmCYKMMwGAABiZwpV", "XA0wDA6UMDrCwpwwGAABh4NpV", "TBMAwMeEgAUxxgAAApjoAABQQXHAAABhaLo1", "bYWBgx4SABQhTCUxXAAABg1po0",
  "GhgAAASCBcGPJAAkEDxRgAZOoT", "BowDC0EUwAXMoS", "1OG/DfhuARilx", "VAGDEDxAyYCocdY0IAUBjYlp1",
  "LBYZB8ZB5bjhg0IAUBi4pp1", "GtgHBxweXBcCRg0IAUBiYNpU", "DWFG5RkPiv94csYAJRuU2K7jhyxgAvKNyjIZFf7w5YwAcG5UVnDDljAB0IAUBh1qoz", "zgwDjAyje2K1Rw/2ASjc2C6jhyygAwwGIN8b0N4wb2kHHASUBjTFm1",
  "GxgDA8o3GQyC+3hyzgAxgJA38G5QN3sJAD/oBkHHASUBi0FmU", "DgNygDZQDKN7YrVHD/4BKNzYLqOHLSADoYg3TxvQ3BgMwb20s4IAUBjTFm1", "23lG4yGQX28OWsAG64DobqCr2EgB4CAJg30s4IAUBi5ImU", "FG4LAN8Vihh4GAI3QWUMOW0AGKAwgb34N60Axgb2kHPAEUBjTEi1",
  "sAAAoi8o3GQyC+3hy3gA2IN64DxvQ30AAAoQvYSAHgoAmDe0g4IAUBi6ImV", "G3q8o3GQyC+3hy4gA2IN7QPG9DdlewkAPBwBMG8g4IAUBiUomU", "BpgUb2xWqOHhIAiKuAN8Vihh4SAM4IAUBh3roz", "QMAcDAHDAdlG5sF1HDl1ABEG+N6G8YN1BASGwSUBj3mm1"]

private def bank140 : Array String := #[
  "LukDAAATRYUbjIfBfbw5dwARBvuN1BuQYN1BMmQ9rB4Bk2In1", "IwIwBgY8SABPF5RuMhkF9vDl5AB1IG/g3KBu9hIAeHgCoJkyHcB4BkUFmV", "F3kGAAAmQsKNxkPgvt4cvYAIg3xuoNyGPBIAFZeCAHiIAmDdQTJkOIFABkWIn1", "Bd1BseJAAmwvKNxkMgvt4cvoAIg33G9DdFXsJADxMATBuoJkyHtYABkXomV",
  "F2AAAnQsKNxkPgvt4cv4AIg3Y8EgAVR3G6g3Y8EgAVxeCAHioAmDdQTHGQ7gABkUon1", "C71jxIAE+F5RuMhkF9vDmBABVEG+uN6G5K9hIAeLgCYN1BMmQ7gABj0omV", "0wAAATEFhjxIAExBAAATCBXAXAhMmQ7gABjZro0", "NYMXBhWgaCmQ7gABiWLoz",
  "BrQMKNxkPgvt4cw4AJRubBdRw5hwAXlG4yGQX28OYcAFBugsoYcw4AM7gABhXLoS", "B8DhCgHCgGYOEjAfhiYHpIBYABhyDk1", "aXAZcBiDEOBlIBYABhYPp0", "FAxQNOOI3BwYnABYABhZwqV",
  "BpgYKkMWFhZYABg4Op0", "ERicBgsbiOACAAXiYPp1", "PAZgYaQxYWFkgBoABhYOp1", "04DgWVQ3ibBx9148rAHG9DdGQDBvoABg3mm0",
  "wGtAa0BgAAFCEQb3jehvOBvYSAHloAmDcQxAAABh0FmV", "acBwdB43obsgMgGDcxAAABhZmm0", "CGA4YDI8NGgaCcNFAAABhZqqV", "0oCgVyeBwlAAABg4Pp0",
  "xA8QOkAABSbSsNQpBAAABhXqqV", "KgqCE2PmQAKUONzQDQHsJADzcATBu4fgAABh5omV", "+D4FdmgABLQaMHDAAABhYOp1", "BgYAAAFCHdWLCwssAAABg4Mp1",
  "BrKUBQCDcxZFxvUFQPBADz0ATBuAYIn0", "1YFgWVQ3ibBx9148/AEAACQwMtQ3ig486cefgDwAXuoT", "EAQUIAATkQox5kACc0QAAkUDTEgHgABhYOqV", "BgYJqMWFhZYIHgABh5wqV",
  "TpgAAKzqgoYINxQPG9Df4MIMwbq4oHgABiXmm1", "BpgYazpgAAKosWFhY4oHgABh4MqV", "BgYbOmAAAqQ6seCQAKyxYWFmgHgABhaQp1", "NWBYAAAE6FwY8SABOhAAAk8DXHgABg5uoU"]

private def bank141 : Array String := #[
  "1wcOWgAACUQNEXYdwIyABj3MoT", "BswuNwAAgpAON8bzg3AABF8BdwIyABi4ily", "BuNwAAgrAON8b3DeEFdwIyABi4Clx", "GiDcQbiDdaBSJBuIyABh1HnQ",
  "DjAHMDh5DB5WvGaAABiUlqV", "DSMA7MBjUM9g/GaAABh3Ek0", "NkCjc2K6jhzhgA04ByDcaA8b0N/DagMwbmaAABhXmmz", "DMDMAmAllcN4mwUfdePWwBW8rhtMJDIKP//HrYAlG5TYLuOHOKADFcpsJjBzigAqaAlgABiWqoV",
  "zAzAJgLWFG5RkPgv94c44AMtw3igo86ceugCwrlGQ+G7g5xwAVNDXgABiXqoV", "bBsBYFqtJQpoaAABh2KoV", "GwAACZCcDHiQAJkNh+AsFoaAABhZxpU", "BsyqHAIDhaAABg4spT",
  "a8DCjcZD4r7eHOeACUbmxXUcOc8AF5RuMhkV9vDnPABG6KyhhzngA6AABg3Loy", "YNYNlgDeVyjIZDdwc6IALOAcg3FQDxvQ3hFo3lUshhIYlx///JS9hIAezgCYN3ODhwABiUFmV", "BrhqEItGwqlkMJD0uP//5JGERlUsgmpcfbrySMItG8qlkMJDEuP//5JGwhEalkElx9OnJIkODhwABh3Ek0", "BrYBYDCuUZD4buDnVABK5TYTGDnVABeVyjIZDdwc6oALhwABhVDoT",
  "HANYNrAMQb0OHjehuwcDwQA9tAEwb+cFLCjgBjYon1", "PDKAxvisUMPbwBW9w2Cgo96ce3gDYb4ODcwGBv5wUsaABizEi1", "BtcBswGUb2xWqOHuIAreVw2mEhkFH//j3EAWwMQb1geN6G60BmDdwUsaABiTFm0", "BsGwQgsBBhmBDhKODgBwBiYtpV",
  "DhuGCAN8Vihh7qANmeDdQb2DdRw8BoCBizEi1", "cgcgKEoaqYIQo4eAABh3Ek1", "aDAewXBYZKMHMYAACfC4eAABhZqoU", "GhgfhocZh2Yi+AABg2KoT",
  "DXgkUo3titUcPfQBYUblGQ+K/3hzzgAjfFYoYe+gDeAABg3roy", "oCgoQi0bCqWQwkPS4///krBhEZVLIJqXH268lYMItG8qlkMJDEuP//5KweIRGpZBJcfTpyVgkGCASAA1iXEk1", "BqwLAWAwrlGQ+G7g56wASuU2Exg56wAXlcoyGQ3cHPWAC5UBhBz1gAiASAA1h1DoU", "HICgoUItGwqlkMJD0uP//5LHkCEWjeVSyGEhiXH//8liYcYZoFgABh3Ek1",
  "NuC4NgWVw3ibBR914+FAFbyuG0wkMgo//8fCgCUblNgu44c94AMroFgABhWqoU", "JAagoXIEIjKpZBNS4+3XkmGwMIRGpZBJcfTpyTCQZIHgABh3Ek1", "NuC4NgVYUblGQ+C/3hz5gAy3DeKCjzpx8SAJLIHgABhXqoU", "0NDwAAAKSAAAUxY8JAApNIAAAUYZAAABg6KoV"]

private def bank142 : Array String := #[
  "BuhoeCpLSUtgYBgUBiWKoU", "14AAAJGCAABJYFhjyQAJGDi4EYBgUBh5Loz", "BsgorQuI0EYBgUBh2Loy", "aocN8b43nBvhgUBhXClx",
  "4BwcUY4FYaOEaQQAABh0kqV", "1cD4LCXAAABFHNO4OQQAABhWEk0", "GoUBGrYVw4mEh8lH//5HGZAaAQAABg4vpT", "WVw6CbBR268gSArK4cxNgo7deQJAVlcOQmwUduvIEgJFlcOImwUe3XkSFZXDeJsFH3Xj5sAVvK4bTCQyCj//x82AKyuGJsFHbLyBICVymwmMHQKAC4JIABBiWqoV",
  "NWwrh0MJD4KP//kCwFq2FcOZhIfBR//8gWAtWwrhyMJD4KP//kCwEjVsK4cTCQ+Cj//8iw61bCuGYSHwUf9/IFgK3DeKCjzpx86ALCuUZD4buDoHABc1oABBiXqoV", "FwFwPgtVRCFLAAABhWKoV", "DYAABMhGBjxIAEyFhcBcBYLAAABg5xpU", "BsymGNA0DgAYspT",
  "BuMKNxkPivt4dB4AJRubFdRw6DwAXlG4yGRX28Og8AEcAborKGHQeACAXLoy", "GjYVS5GEh8XH//yCoC0bCqXAwkPi4//+QVAVlUN4mxcfdePpwB1o2FUswkPi4/7+QVAVqG8UXHnTj6cAYgIAioLuAABhXuoy", "EwEwSgAAlIyqXETZOO3XkFwGTH0gASmGpcRScdOnILgMgEARcEyRzxwABi4upV", "HAGVS5CbFx268gyArK4dBNgo7deQZAaOj4b0N+g6CwbmWKOAABiZGm1",
  "BWBHBq6cHLAsFGCDxwABiZxpV", "BsYEYDwMK5RkPhu4OhkAErlNhMYOhkAF5XKMhkN3B0MgAiDxwABh1DoU", "BZXDoJsFHbryD4CsrhzE2Cjt15B8BWVw5CbBR268g+ArK4cRNgo7deQfAVlcN4mwUfdePsQBW8rhtMJDIKP//H2IArK4YmwUdsvIPgOiC1gABh2qoU", "1bCuHQwkPgo//+QhAWrYVw5mEh8FH//yEIC1bCuHIwkPgo//+QhAWrYVw4mEh8FH//yEIDrVsK4ZhIfBR/38hCArcN4oKPOnH2YAqiB3gABh3qoU",
  "BYBYEAAAUkAAAoix4SABScW4dBQUdOnIRgIAABTEwQOAABh6KoV", "DTgOCV1RCUQOAABhWKoU", "aMAAAEjBGVS5CbFx268hOAseSABIwQAAJKDDUuQouOnTkJwGICAInAuAABg5Ooz", "NMFFEHFqICAIpAuAABg3Moy",
  "FqAN5RuMhkV9vDonABW8rhtMJDIKP//H3oAsYg30PG9DdCgDewkAPvQBMG5iigoAUBi0FmV", "3IGFG4yHxX28OikAFZXDeJsFH3Xj78AcgaDobqCg8EAPvwBMG6igoAUBiZIn0", "BsEAAAUnYGPCQAKSjQNBxWAoAUBh6RpV", "G7BK7AjQNBxWAoAUBh4spU",
  "amARZXDiJsFHt15GYFZXDeJsFH3Xj8UAVvK4bTCQyCj//x+KAJRuU2C7jh0XgA4VymwmMHReACoAUBhWqoT", "BgacBvoBvKNxkMivt4dGIAKoGIN2PG9De4NrymQwWLBOTBv6TRIAUBi0FmV", "BtwFG5sV1HDozABAAATRuAQ6G4oGoGDeTRIAUBiZGm0", "YB2wAAAFJSQq2NcOZhIfBR5//yknBlBtBnOBIAUBh6RpV"]

private def bank143 : Array String := #[
  "0DAO2BU4MoNoM4TR3gABiYspU", "amARq2FcOJhIfBR//+R6BZWFG5RkPgv94dHIAOLcN4oKPOnH54AsK5RkPhu4OjkAHR3gABh3qoT", "LguAo3Niuo4dHYAIAACdCIYh0N1BQMG6gjqOAABi5Gm1", "FwNcD0o3Niuo4dHoAIAACfCIN6PG9DfwxDMG6ghyOAABi3mm1",
  "GwbBaqjQNBxKCaOAABiYspV", "GpgQAACZCAAAmYLHiQAJkNmcCaOAABh5qoU", "BqwTKosiEaOAABhWKoT", "DSgYUbjIfFfbw6RQASjc2K6jh0igAvKNxkMivt4dIoALwDdFZQw6RQAYgIAiSAuAABg3Loy",
  "MGCNWwrhyMJD4KP//yJYCYSgAAlLCcBo0EZ5q3gABi1ppV", "1MAjVsK4cjCQ+Cj//8iaAyyuG8TYKPuvH74AsKNyjIfBf7w6SQAcW4bxQUedOP3wBhIZVLmJsXH268kj5q3gABiXqoU", "GAwTAkhlUuYmxcf268pMoAAJYxUUboNku3HETwFMCSYMr1LmJsXH/+vKTi4EVDdCS6cMRPAYxSdWAABi4LpV", "1MCVIsrhyE2Cj268iiAseEgAURsItw5Cgo9OnIogMJDKpcxNi4+3XkiFSdWAABiZKoU",
  "WAAAApMAAAUxWBjwkACmMiQkMqlzE2Lj7deSYfNWAABh6KoV", "BqwKxKsEiQkMqlzE2Lj7deSofNWAABh2KoU", "DXBZVDeJsXH3Xj+kAVvKobTCQyLj//x/SAIAAEuFIgIAiuAlc2MRg6UwAdWAABhXNoz", "DBhjYlAABIQcRoGgjPJeAABiWLpV",
  "asBwcsAhIkJNGwqlzMJD4uP//5IwfJeAABh2qoU", "DRg1AAAkoMtQ3ii486cf3gDEBAEXQFhXGQ+Obg6WQAZeAABhXuoz", "YGEWqYUboGQ+S/+8RfAZQAAScEo3tktUcP8QBYUblGQ+S/3h0tgArgDfJYoYf4gDKOPIAABiXrpV", "BgYbKAACUgxUUboNku3HEYQFjwSABWcXAioboSXThiMIDKKTIAABiYLpV",
  "wxqsoAAJWDiNA0Ep5IAABh2LpV", "aMAAACZCAAAnwseJAAmQgAAS0GogIAjKA55IAABhZuo0", "aYMoigAAS8GogIAjOApIAABg3Moz", "BoQqhw3xvjecG4IKAXCly",
  "0QbiDcQbgABBWAawWQbuCAHTOACAVnnR", "Wn4WsFQedQ3RMw45JAZhQBkWKoV", "bMG0AQUEMgETjkkByABjYvpU", "BAAAFJcBBjwkACk4jQJO0kByABi6RpV",
  "GyrgIYjQJO0kByABi4spU", "NuBoMbgAAiw43xu4N80kByABiYilz", "NKBhRuMh8V9vDpzABKNzYrqOHTmAC8o3GQyK+3h05gAvAN0VlDDpzABkByABh3Loy", "OgME1gTMHDQjHJEJByABj5Np1"]

private def bank144 : Array String := #[
  "BtgwYWHYYAAEkazZWDgABiXNo0", "GrBnKAACWLGbYGhWDgABhYLpT", "YWB4HMTgAATlFAwySfFDgABi4Mp1", "CwAAAJo5ygAAkwsZtgbSSoDgABiaLpV",
  "GuAAACeKcoAAJUOJvBSoDgABh1lpU", "BpLMKNyjIfBf7w6gQASjcpsF3HDqBABeUblGQyC/3h1AgAw3Kgs4YdQIALgABg1qoT", "oHYDdgNhXGQ+Obg6gwAVAQb0Zjehu8EAPDIATBu4B4BwBh0Fn1", "C0C0CY8EgAVmQ1hHAHAABhXEk1",
  "awwwrjIfHNwdQ4AJXNjEYOocAF5XGQyObg6hwAXAABg3Do0", "DQDQBgiCGEkDAWAABhXEk1", "GmgGgOCyqG8TYuPuvHiEAK3lUNphIZFx//48QgBAAAlIKK2AABg3No0", "DAY4GOBzB+ChiAAACdDJ4DgDgBh1DoV",
  "BWBaB2ga1DeKLjzpx4lADVgbx4NzAYG/geAABhTEi1", "NLALAGDUAACXgy1DeKLjzpx4nACy+AABg3uo0", "DgOAwAAAKSAAAUIWPCQAKSAABIIGgAAClCAaOo1", "NOA4DBVlAAAkMDXKAXMo0",
  "0AACRQLi43AABGIHG+N5wb4AZClz", "BpwuNwAARmBxvje4boAYCly", "BZXDoJsFHbryF8ArK4cxNgo7deQvgFZXDkJsFHbryF8ArK4cRNgo7deQvgFZXDeJsFH3XjxiAFbyuG0wkMgo//8eMQArK4YmwUdsvIXwCVymwmMHU2ACbmWWwgYDBBlWqoV", "cGhRwbMGiSG+lE0BgUBk2KoV",
  "NTQ0EathXDiYSHzUf//IYwDMgEG+lE0BgUBkYvp0", "QAABSeOGPCQAKTY0DQJelE0BgUBj6Rp1", "BsrxxY0DQJelE0BgUBj4sp0", "DWwMYUbjIfFfbw6pQASjc2K6jh1SgAvKNxkMivt4dUoAKDdFZQw6pQAVE0BgUBi3Loz",
  "BkAwDAwrlGQ+G7g6pwASuU2Exg6pwAXlcoyGQ3cHVOADw5UBhB1TgAqAgJRBoYBANkVDoV", "GrYVw6GEh8FH//yG0AtWwrhzMJD4KP//kNoBathXDkYSHwUf//IbQC1bCuHEwkPgo//+Q2gFZXDeJsFH3Xjx+AFq2FcMwkPgo/7+Q2gFbhvFBR5048fgBathXDIYSHwUf//IbQDogJZCgYBANkXqoV", "BoKFaOA4IqICXwBgUBjWKoV", "DcwMwCBvmsUMPIYAYzwAATIXjZNZoYeQwAiXwBgUBi1lp0",
  "yB4HgYVyjIfDdwdV4AJXKbCYwdV4ALyuUZDIbuDqvABcqAwg6rwATAog0MDg1j1DoV", "0FCnDQRNMeXwBgUBjWqoV", "1sBsDIzwAAT4XlG0yGTW7eHkkAKa+XwBgUBi2Lp0", "Bq2FcOhhIfBR//8h5ALVsK4czCQ+Cj//5DyAWrYVw5GEh8FH//yHkAtWwrhxMJD4KP//kPIBWVw3ibBR9148lgBathXDMJD4KP+/kPIBW4bxQUedOPJYAdTAshQMDg1j3qoV"]

private def bank145 : Array String := #[
  "NBQrUzlF7HSQBVfwAUcCWQYAAUBh2KoV", "NgNgYx4SABTGM8AAE1BYAAAKY6AAAUodAAAUBhaLp1", "GvA8CMeEgAUIYzwAATcHCXlUBg1pp0", "BsZYAAJyDIvDcAAEVwHhvw3UBgxilz",
  "BhQMGg2g00lF7LSQBVfQAaQBAEjgcMtQ8oABBjXNpV", "DaYUblGQ+C/3h1ggAlG5TYLuOHWCAC8o3KMhkF/vDrBABwblQWcMOsEAG1DzgABiVqoU", "FAbhSSAawLAAAAUlEk4ioOAABjVJoV", "ODHgkACs6G5QiyuHETZqPt15JoFkAiRYtnERhJoGTmoOAABi4tp1",
  "JobRQjVsK4cTCQ+aj//+SeBmQCJNYWJkPnWbhJ4GRuoOAABi4vp1", "C3hXEaBoEpWoOAABiYsp1", "BrwMuNwAARlAcb43nBuAAAnw2oOAABh4il0", "NeAoGFG4yHxX28Os0AEo3Niuo4dZoALyjcZDIr7eHWaACg3RWUMOs0AGUYCAJVAuAABg3Loz",
  "MBgmDmDjLAABOakAQBK4FjwkhjgABi4upV", "04CjcpsF3HDrRABKDKDxvQ3VAVAMG4khjgABiYmm0", "wGCYOMmAACkzBxlgAAnjUgCAJbAsOCaDgABiYupV", "0wGCYNWYMAABMhqUYCAJdAsCaDgABh5Oo0",
  "GAAACkmFh2HGWAACbDUgCAJfA454DgABh3NpV", "1hUwsOwwAAE6GpRgIAkCA54DgABhXNo0", "CYCYAAABSRvmsUMPOIAYzwAAT4XjZNZoYecQApYkDgABh1lp1", "DYDYAAABRGM8AAExBeUbTIZNbt4ecwApto4DgABh2Lp1",
  "PA8AAABTFjwSABWYzwAATMHNVlADgABhVpp1", "aS0wo3KMh8F/vDrhABKNymwXccOuEAF5RuUZDIL/eHXCADg3Kgs4YdcIALgABg1qoU", "BYDAwDsPYOM8AAE3BRgOwpOQAApMYGjAdokxZYABi6Lp1", "BMjVvK4dDCQyCj//+SNAaEat5XDmYSGQUf//yRoDLeVw2mEhkFH//jz2AEAAAojKk4tW8rhmEhkFH/9/KIre4bBQUe9OPPYAXlcoyGQ3cHXKADokxsgABi2KoV",
  "oCg1WQxvQ3VAVAewkAPPoAdEmHAABiZImV", "rArAGBjwSABWeNjLAABPQa0aHAABh4upV", "DDGsK4yHxzcHXWACVzYxGDrrABeVxkMjm4OusAGUYCAJJgNgHAABhXDo1", "BwHAYIkZYAAJhA1IAgCSoDGRgAArLgWAABhYupV",
  "oCgOAQxvQ3VAVAa8pkMBYsFZMG+ibeAABiZImV", "CwCwBgjIwAAVR2MsAAEygakAQBJkBjIwAAVx0KeAABh4upV", "CwCwNGDUAABM4GWobxRcedOPRIAZRgIAk2AkpgeAABhXuo1", "cBwGGkrHgkACsgAAJpA1KMBAEnQFlMAAABg5Oo1"]

private def bank146 : Array String := #[
  "2MsAAE1gQAAE1gXFxuAACJEA43xvODcAABPYHWj8KyHDTCBl5il0", "BsZYAAJtAtC43AABEmAcb43uG/Quj8KyHDTCBlYClz", "BpDchuQ3AABEqAQAAgfgDGCyDdwQA6+wAT8KyHDTCBk4nnS", "NIbkNyG5cCgABBBAEQbuCAHX6ACKyHDTCBj0nnR",
  "DaG6GAtDehu5QwA6/wAXDTCBiTjlQ", "sDBkDUOjYBAxE0WAFABh5wo1", "BoQA4B/AYEXwRQZhuWAFABh2Ek0", "BpgyBqHRsAgYiWAFABhYKoz",
  "BrQayqG8TYOPuvHp0AIg3Y3BuoN6HggB6dACYN1ABg0Fny", "EDAGBgGwwDAboGdAcjAdJJ7xYABi2EpV", "GAYwa3lUNphIZBx//49QgB0QbgAASRcG9DdbANJBlUuImwcfbrySL2EgB6hACYN5JPWAABiZImV", "aTgGcG8G8GUcGxWVHEOECA+DJPWAABh4No0",
  "GmGsqhvE2Dj7rx6lACIN2PJAAkQuDdQbvgaSMGV6lxE2Dj/9eSIXggB6lACYN/WAABhWInz", "GmGt5VDaYSGQcf/+PU4ARBuyuDehu+BpIMqlxE2Dj7deSYXsJAD1OAEwb2AABg3omS", "wGMHHgGsqhvE2Dj7rx6pACIN2PJAAlQuDdQbsaSMGV6lxE2Dj/9eSoXggB6pACYN5SNoAABiWIn1", "DQYDGDjwDW8qhtMJDIOP//HqsAIg3AAAlwuDehuxpIMqlxE2Dj7deS4XsJAD1WAEwbyNoAABh3omU",
  "wDTgMYMHgDW8qhtMJDIOP//Hq0AIg3AAAkILg3obgwGkgyqXETYOPt15IQXsJAD1aAEwb+DOoAABiXomV", "KIygAAkQrga4GUdGyWVHELBGVy6CbJR268hYO7gZ4NoAABh6NpV", "DdZQAASYWg2g8ODoENoAABhWppU", "b2AkjBlepcRNg4//XknBCBv2AkgyqXETYOPt15JwdBukgyqXETYOPt15KhGBvoAABgzEiz",
  "G8rHkgASkEQbyK4N/QPQDBuAYGmy", "GrKobxNg4+68etwAreVQ2mEhkHH//j1uAFFArmwiMHZCACAXNoR", "BAwBkYB2HxiDcmA3BvQ3BwDBgNrymQxYsEZMG9pLG4ADBjaImV", "GwMAZGAdh8Yg3JgNwb0NwcA2vKZDFiwRRMG9pLG4ADBjUFmU",
  "G2AAAI4+G4N6G64GYN5LG4ADBi4mmz", "MQAWAPEDsAYOwIWAxuWQSVHTpyCwOllA9SADBjykk1", "sLAAABNEAAEWHRBv4bg3obrgZg30soG4ADBjZmm1", "DXC4OYMAABPGsDuwOwKsoG4ADBi5Qo0",
  "G8EoAAI8Ig3ENwb0N2gzBuoG4ADBiXmmz", "Buh2HcHfB8FG4ADBh4Noy", "B5gHDAYMBxgZh2YZhjgcuBxBuWaDsB4BjZNqV", "3DAMGAzDDA5QAAioIwaKC4HWaDsB4Bi2jpU"]

private def bank147 : Array String := #[
  "GkwGkhRsapcTCQ+Dj//+SxXA0vg+CtAB4BhYOoz", "BphgAAjILGIN3BvQ3jBv4BgzFmy", "ih8Bh8ERAAASYUg9SADgBh6Ek1", "aih8Bh8ERAAASodSADgBhyDk0",
  "1w6MQbuDehvgAAEsWvKZDFiwR8EwbyADgBhWomT", "BqSFGxqlxMJD4OP//5IQRBukhRsapcTCQ+Dj//+SIVoDcG7HoDwQA9rgBMG7gBg4Iny", "CnADAYAwUA3BvQ3CYAwAAJMLXlMhixYIjAmDe0hjSAABi4omV", "bYPAGAACJQKSFGxqlxMJD4OP//5KhEG7Dg3obgAASRMG8hjSAABiUmm0",
  "BUAYcBg8AYAAInApIUbGqXEwkPg4///kuEQbuDehukhRsapcTCQ+Djn//lJAAAliYN5SG0AABiWGm1", "aBgGqkhRsapcTCQ+Dj//+SIRBu4N6G4WAYAAEhBa8pkMWLBFIEwbyG0AABh2omU", "1JCjY1S5GEh8HH//8lYI3yWKGHuEAK3DeKSjzpx7hADIAgCVgm0AABhXlpT", "DpJYUMQPARzksKGIHgI4yWFDEDwEcJLChiB4CAAAnLxsks0MPcYARuVJZww7TQAb0AABhVlpU",
  "qAMcDjwDAABF4FJCjY1S4mEh8HH//8k4Ig3IcG9DcAACXCYN5K40AABiUmm1", "BoMBpBpIUbGqXEwkPg4///khBEG4g4N6G4AAEpBa8pkMWLBGIEwbq40AABh0omU", "GAAABSUkKNjVLmYSHwcf//yQwKSmkhRsapcTCQ+Dj///lMacAACZD0FY40AABh3tp1", "Gq0bAAAAmwxLSAIAkUC40AABhWFpU",
  "bSpIUbGqXEwkPg4///kjgRBukhRsapcTCQ+Dj//+S8FJCjY1S4mEh8HH//8k4Lg39A9AeCAHu0AJg30AABg4Inz", "3sBahvFBx50493gB7ACBvIoQug3SFGBuATEiy", "G7Cy1DeKDjzpx7xACYMK4yHwzcHa2ACAXuoR", "0AwYwYAAI9AiDdhwb0N4wbiGAhQMDBjaGm1",
  "+BMDTAwAARREG7gYODdQb68EAPeoATBuIIYOAMDBjZon1", "GhAMGMGAACIIDQIN3BvQ3jBuIYOAMDBi2Gm0", "DVg1gwAARIRBvQw4N1Bu8EAPfIATBuYOAMDBiUFnz", "GgAMAMAwAwYDpAACIoCjAaMB1RoowEGwWDBkXtqV",
  "GjADAYMBgAAiOAiDdwb0NzBuowEGwWDBj3mm0", "YRgcYHmB0gABHhyoKhCjAywWDBj3tqV", "bMGYHmBgAAiIIg3VcG6g3MG6jAywWDBjWIn0", "WGwewYAAImCINwAACkuDdQbseJAAmwvBAD4GAEwb2KMPAWDBjWon1",
  "NVA1QNj0gARUFVIG7wNygbqMPAWDBi0FmU", "MAwMMDTA6QAAi4L4G+B1CFGBigQDBj3lqV", "NGBMDTAwAARkEQbuDdQbseJAAmILHhIAFEXggB8JACYN1GBigQDBjWIn0", "DAmBpgYAAI2CIN2PCQAKS4N1Bux4kACZgseEgAUxeCAHwsAJg3sUYGOADBjWIn1"]

private def bank148 : Array String := #[
  "NGBMDTA2PSABHQRBuq4N6G4AACagkr2EgB8NACYN9AOADBh3omU", "DBYNYMAAEfBEG4AABSXBuoN2PEgATcFjwkACjC8EAPh4ATBvYoAADBh2on1", "GmCwawbHpAAiECqIN3BvQ3AAATkGlewkAPiIATBuoAADBhWomU", "b2B2AMDHiQAJ2DWKNyyCSo6dOQ/ATBgykkz",
  "eEYHGB0gABEoEjKgmIRoAwd4Bi4PqV", "bMBYGWBgAAicCIN3BuoN2DBvoAwd4BiWIn0", "LA4M4MAAEUgRBuAAAUlwbqDfHggB8ZACYN7BAAd4BiWon1", "BpQNBtBsekACKwKqQN3gblA3ewkAPjYARAAd4Bh0FmU",
  "Dfg+Awopld4BhSDkz", "gYA4GAMBgDDA0DA6LijQzANB4Bi5qqV", "YAwGAMMD2cAAI1gOFHRs1lRxAaARlcugmzUduvIDQDxcCDANB4BiaNp1", "GgYBgYBjBzgABG0BTDgIiDANB4Bh3tp0",
  "fAZ8BxgABGoGMAAI3gMWPyABGoGpFPB6APHhjYOo1", "GAwYDuD2mA7g6+ClBAAPHhiZQo1", "OwOwBg0LiAAATcHVHkAB4BiZkk1", "E6YAACs78HwGERAAAJyCqoIAB4Bh3kk1",
  "aMGMGAACO4CyiDdwb0N4AABMQTBuIAB4BhZmm0", "aYZhgAAjyAiDdwb0N4xTBv4Bg3mmz", "kAYGGBlgdIAARBAWg5GIRoBRrgBi3qqV", "wLBrBsekACIYDog3cG9DdgwbiDABrgBiWomV",
  "GmBwZwYAAIigIg3cG6g3xjxIAE8XggB81ACYNzABrgBh2In0", "Bg4bhgAAiOAiDdjwkACkuDdQb4x4kACZC8EAPm4ATBvYIADgBh2In1", "Bpg4bhsekACJICIN1XBvQ3wAABNhewkAPnIATBuIADgBhXomU", "G/B8BgRESQrgBgyDkz",
  "EEwNMDAABE0BEG7CvI1IsjCfC4N1BuV7UojB89ACx4kACfC8EAPnoAbBu5ogA8Hhi2In1", "ToUjU4IjCs6mBpgbHpAAieAiDcpGpBEYTEFwb0N3laZDEs3B8/ACAAAmIL2EgB8/ADYN1AgA8HhiXomV", "GvQD0AAACIsAsK8jUiyMJmCINykakERhMwaG4gA8Hhh0mm0", "D4P4MAAERoBEBBuIODehuAAAUm30EAAHhi6Gm1",
  "DsA7ATBxbxG0EAAHhiZpqV", "NfAfAsCIi0EAAHhh2pqV", "0sAsCYMYJcEAAHhhSDk0", "BBgGPAY4GcGx6QAItgIg3MNwb0NwYDAAAT0F7CQA+lgBMG+iiwHgBiXomV"]

private def bank149 : Array String := #[
  "N7A7AY5jGVyyCalR268g5AKuiKbgJCnhkWkk0", "EDgzgwAARfARBuww4N1Bux4kACYQLwQA+ngBMG+iS4BwinhkaIn1", "BgcGcGAACMICIN2HBuoN2PBIAFZY8SABMYF4IAfUQAmDf26JLgJCnhk2In1", "BhpwZwbHpAAjGAiDdhwb0N1QAAEygXsJAD6mAEwb6aJLgJCnhkXomV",
  "G9gdgDAx4JAArjajK5ZBNSo7deQggEAAApQ6JLgJCnhj2kk1", "GxkwAAUYWUAAEUIBIEG5Dg3ob6JLgJCnhj0mm0", "BYGWBgAAijAIg3cG9DcAAApIAACfgmDfTRJkP4Cnhk3mm1", "DgzgwAARSgHRBvQ4N6G4AABREAABMIEwb6aJIh4CnhkaGm1",
  "DewOwBgtWjYVyyGEh6VH//yEkAgAAJlgKi6JIh4Cnhj3kk0", "Pg+AwAAAKTAAAFCFjwkACkwAACZoCAAAUcHRJEACnhjaEk1", "N+D4DBWZYAABM8BkXRJEACnhjWEk0", "BvYHYAwMeJAAnUCEDdIWoXQbogowNxJEACnhizEiz",
  "0AAEdQEAAEV4BY9IAEdQGjDJEACnhiYuoS", "G7grEC0winhhXMoR", "DoKFBEDWCMJjQw5QHgBi4sqV", "1sAwYUblGQ+K/3h3qgAlG5TYruOHeqAC8o3KMhkV/vDvVABhuVFZww71QAYw5QHgBiVqo0",
  "GsKOhkPiu7eIWQC1hRzMh8V3bxCyAWsKORkPiu7eIWQC1hRwMh8V3bxCyASje2K1Rw+2gB1rCjMh8V3LxCyARvisUMPtoAWsKMhkPiu7eIWQCY3wHgBiXro0", "CwWEAAAUko6NisqOIWwCx4SABSQAACiODpFYUMQtgHNDGgHgBiaLo1", "DXDiVzVPBDGgHgBh2Lo0", "DRwCgEBBuIcN6G+gHgBhUmmz",
  "DUgGDgIG/Hg30G/gBgzEiy", "4OBg8HCDwaWGGGeoAABiYkp1", "bYGFFh2HUIGeoAABh3NoU", "bNYUcjIfFd28QzgEo5NisqOIZwC15RyMhkV3bxDOAUwcorChiGcA+oAABhZLoz",
  "B0CwKFYH0FIAAE5MJgzR/KAABi4sqV", "NbAAAATRYUblGQ+K/3h30gAlG5TYruOHfSAC8o3KMhkV/vDvpABhuVFZww76QAbR/KAABiVqo0", "FgAAATxmsKOhkPiu7eIbQCUdGxWVHENoBa8o6GQyK7t4htAIAABScHSKwoYhtAOGaOoAABiaLo1", "GuAAACZDJB4kGqiaOoAABh1lo0",
  "NgNgAAAJsLCjcoyHxX+8O+8AEo3KbFdxw77wAXlG5RkMiv94d94AMNyorOGHfeADKKPKAABiVqo1", "Dg4AAAJ0MyB4yB6iKKNADgBiVlo1", "2DYFgDgNZVDeJsHH3Xj8SAFbyqG0wkMg4//8fiQAphXNhEYO/MAFRRI1oABi3NoV", "4OAAABQhODRBvw3obgAAScFUwbqKHBoABiXmm1"]

private def bank150 : Array String := #[
  "UUAAAFGFQ0QbseCQAKzw3obgAASkHUwbqKFAAHhiYGm1", "BoAACagjBxUvFKFAAHhh5ppU", "DXFMCIilAAHhhWppT", "GwwYni4nhgyDky",
  "BrCjmZD4ru3iACALWFHIyHxXdvEAEAWsKOBkPiu7eIAIAsKNxkPivt4d/4AJRvbFao4flQAsKNyjIfFf7w7/wAWsKMyHxXcvEAEARvisUMPyoAWsKMhkPiu7eIAIAuLJAGJNjXroz", "wDAwDCwDa8pkMFiwTkrmwiMHABAAiDfhvQ3mG6ilgkbB4Bj3mm1", "CGAaGAZwAAAJosK4yHwzcHADAAiDfeG6g3IYbqKWC7B4BjWIn1", "IwGjAYAACeLCuMh8M3BwBQAIg33huoN1sA3ggB+bACw3UUcwOB4BjWon1",
  "RgRgax4kACZC8rjIZDNwcAcACqkDc4G5QN3sJAD86AFRSwOB4Bi0FmV", "F215TIYLFgmwlc2ERg4BIAEQb8N6G6mAasBsN1FBkFqFABj2Gm1", "jAaMB6AAAnQsK4yHwzcHALAAiDfhuoN+GPBIAFUXggB+hACw3UUsFqFABjWIn1", "TA0wMAABPhYVxkPhm4OAaABEG+8N1BuQx4JAAri8EAP0YAWG6ilgEFABi5In1",
  "EwNMDAAATEFhXGQ+Gbg4B4AEQbseCQAKzw3UG9DHgkACpC8EAP0oAWG6ijmBwABi2In1", "RgNGA9Y8SABMwXlcZDIZuDgIgARBurw3oboyvYSAH6cALDdRSwXYABi3omV", "mBpgarHiQAJqC8rjIZDNwcBMADog314b0N6V7CQA/UgBYbqKWBwABiUomV", "GzBAAAJuC15TIYLFgm4LHiQAJuDw+AV7TIYLFgm4OKWBwABh5ro0",
  "G2FIuERBECWBwABhWLoz", "GzCuMh8M3BwGQAJXNhEYOAyABeVxkMhm4OAyABaBwABg3DoS", "BWAJgGgGBYOWDGRKwoYgOgCNyyCSo6dOQHQBEMbo4ADBjSkk1", "FYAmAyBYMIG6sAsH4Nygb6MDcQxulgABizEi1",
  "1wCBZVDeJsHH3Xj9qAFbyqG0wkMg4//8ftQAoaAAABLExulgABiXNoU", "LgFgM0AZguBOHVGAABIoEQxsngABi2Ek1", "aMHgrLUN4oOPOnH7kAJYAAAEmExsngABiXuoU", "BgIAAAFJAAAKYseEgAUmjgAAAlQmNkAABh6OoV",
  "0wEFSWjgAAAlwmNkAABh3MoU", "1hXKMh8t3BwKQAJXKbKYwcCkAC8rlGQyW7g4FIAGQBAEmgdkAABhVDpT", "CwsO6wsMQNgOwwwMTQ0ngABi1qo1", "GjAsDgsqhvE2Dj7rx/DADLUN4oOPOnH8MAKwAAASUHQ0ngABiXuoU",
  "DBwoAAAKSYMeEgAUmnAAACTg6GkAABh6OoV", "0wcKFTCnAAACUg6GkAABh3MoU", "ODg0EgsqhvE2Dj7rx/JACt5VDaYSGQcf/+P5IAUaAAACVgqCGlgABiXNoV", "YBgWBw1MIyU9rimQw/uwVgcAFahvFBx504/lgBWAAACWgqCEngABiXuoV"]

private def bank151 : Array String := #[
  "YGDhRqtOAAAEvBUlz7WwaDXhlXMoV", "DYYMkgABIIElwAABMQZAEAS6Blz7WwaDXhk5jpU", "2MEkgABIYFDFkAQBL4H7WwaDXhj2jpT", "BpQrDdTkQAgfgCw3YbgAAjaAggtg3WwaDXhiyChy",
  "G8N+G/DdHBveC6DXhh1Clx", "mA4MA4MA5MA2sKOhkPmu7eIIYAtGwrl0MJD5qP//kEMAbDC0NQBRrgBjaPp1", "0sDhgOGA5YDSCRiNQBRrgBi3rp0", "DWg5YDlgMhvw3UG7RsK5ZDCQ9Kj//5BHAF4IAf2wAmDdRrgBh2Inz",
  "YGowBqMAZEMBrBqCUggZABrgBi5sqV", "NWDhgOGA6wNCgmIZABrgBiWsp0", "0UCsDrA9SG/DdQbtG8rlkMJDEqP//kE0ATBvrgBhWomT", "BgFgMjAMjAMhPCYvAAwd4BiXuqV",
  "bISgRYBxYBkN+G6g3aNhXLIYSHpUf//IKIAmDcwd4Bh2In0", "BQmCKA4oDOCwmBE0AAd4Bh2FqV", "BpYAcAHAKhA3OBu0Dd7CQA/0gBd4BhUFmU", "BryjoZDJLu3iCuALXlHMyGSXdvEFcAWvKOJkMku7eIK4AteUcDIZJd28QVwBeUbjIZJfbw4KoAF5RtMhklu3h/rAC8o3KMhkl/vDgqgAXjZJZoYf6wAteUZDIZJd28QVwBU16wAGJNj2LpU",
  "BSZYDlgOghuAAAnQ8N1Bu0byuWQwkMSo//+QWQBewkAP9oATBvY4ADgBh5omV", "GseEgAURnAyG7HiQAJ8OcN1Bu0bCuWQwkPSo//+QWwBY8JAApi8EAP94ATBu4ADgBhYIn0", "Y8JAApLHhIAFMZwOcDIbseJAAmIPDdQbtGwrlkMJD0qP//kF0AWPCQAKELwQA/4gBMG+gADgBhWIn1", "1UlnA5wMhuAAAmYPDdQbtG8rlkMJDEqP//kF8AWV7CQA/5gBMG7gBg3omU",
  "DZgbAbAY8SABNQQgbqKcDdoG7gBgzFmz", "GAMgwAyDADRgNFgYuGNHANB4BiZrqV", "YGowBqMAewwHkple0yGZYsFOEZXLoJs1HbryDKAPFwoANB4Bh6Np1", "aMGpgGpgHGBpKZXtMhmWLBQQTgIiNB4BhXtp0",
  "FwTA2A2At6hsFRx704/+gBlTAAAoYK3uGwVFHvTj/6AFoNkADYABiWFqV", "GgAAFFBlwDlwDIb8N1Bu0byuWQwkMSo//+QawBAAAKIteUyGCxYJsJg3kADYABh3omV", "Hgx4SABRwSKAMigDIb7w3UG7RsK5ZDCQ9Kj//5BtAF4IAeAIAJg32QBoABh2on1", "aAAAUkGaA5oDVIb8N1Bu0byuWQwkMSo//+QbwBAAAKEL2EgB4BgAmDeQBoABhZomV",
  "DWvKZDAsWClgjAMAQNwAAExBZfBvoABgzEi0", "DTgqDqDIb8N1BuMrlkE1Kjt15BzAExTBvoABg3mmz", "FYDY8JAAp4OLKobxNg4+68eBIAJDcAABOeG6g3aNhXLIYSHpUf//IOoAjBvBADwJABMG8gFgABhWIn1", "BqsBhC4t5VDaYSGQcf/+PAsAEhux4kACaPDdQbtG8rlkMJDEqP//kHcARg3sJADwLABMG9gABg3omU"]

private def bank152 : Array String := #[
  "04NSG7HiQAJ48N1BuMrlkE1Kjt15B5AGRTBvosAHhh4Gmz", "GwGwGGGPCQAKFAle0yGBYsFCgQAAChQLXlMhgWLBQoFRwXAAHhi1qpV", "MDDA2PCQAKHA7AV7TIYFiwUOBAAAKHA615TIYFiwUOBlLXIAPHhjYrpV", "DBjB6x4SABRIHwK9pkMCxYKJAgAAFEgVWvKZDAsWCiQMo5IAPHhi4LpV",
  "NeUyGBYsFFgRgGBjwSABWQgbgAAJhA74N1HJAAHhiTEi1", "0r2mQwLFgo0DCLAACbCAAAmwgAAJiCQ3Y8SABMQeG6g3GVyyCalR268hBgCAAAmMCYN3JAAHhh5mm0", "aoQiwAAnQ0pikN+G6g3GVyyCalR268hCgCUKYN5AAHhhWGmz", "G/B8HDfhvw3cG/hg1Cly",
  "DEkaYAAJiQDIRo15TIZrFgmJAMaMfpAAmJAJEaFe0yGaxYJiQDWEOUSAA1jYrqV", "aoJBw34b8NzwHBvCNBwABh1Cl0", "BssDCuMh8M3BwiwAJXNhEYOEWABeVxkMhm4OEWABtBwABhXDoT", "B4B4HDfhvw3RwbuNcoAABiVCl1",
  "NWBYGFcoyHz3cHCPAAlcps5jBwjwALyuUZDJ7uDhHgAdcoAABh1Dp0", "oGCoHw34b8N7Bwbwgz+oAABi1Cl1", "DhNyCDKEGcoAABiYJpV", "EsCwZCbAACbDuAAAFMZQcoAABh6Dp1",
  "NnBwSE2AAE6FCWcoAABhWjp0", "bCLAACfDysN1ORACE2ALDdhuQAABJQbBuoAABgyChz", "aYGDRsK5ZDCQ9Kj//5CdAEZXLIJqVHbryE6ALRvK5ZDCQxKj//5CdAGG5ZBJUdOnIToAuKAVEky", "CDKpdBNg49uvIvgJBlUuYmwce3XkXwEgyqXITYOPbryL4CQZVLiJsHHt15F8BWVQ3ibBx9148MwAVvKobTCQyDj//x4ZgAlG5sF1HDhOgASDKpYmwce2XkXwFMrmwiMHCdAArpIRQA9hBkXNoV",
  "4FgMCNGwqlxMJD4OP//yMIDpGjeVS4mEhkHH//5GEBGDiDUuIoOPTpyMIDduLYKjcAD6Bk4uoV", "Cg4MaoKmHV24tgycAD6BkXMoV", "G5BkBGjYVS5GEh83H//5GUBSCaBFsEQAD6BjZPp0", "C4LgAAAKSwcDHhIAFJWBJIwkOk1/Chiv+AM4IEQAD6BjaSp1",
  "G6Ggrig4OEIEQAD6Bi5Mp0", "NzGFG5RkPkv94cKkACUblNku44cKkAC8o3KMhkl/vDhUgAYblSWcMOFSABEQAD6BiVqpT", "NGwrlzMJD5KP//kK0AWjYVy4mEh8lH//yFaALRsK5cDCQ+Sj//5CtAFZXDeJslH3XjxBAB1o2FcswkPko/7+QrQBW4bxSUedOPEEAGQBAEhBkQAD6BiXqpT", "cGcGAAAnK8BkN2HBvQ3nggB4hgAmDdQwIA0I8jBkYIn1",
  "J0hFj9yABUwYRY8cgAVMFjxIAE0VvKobTCQyLj//x4igAsUEN9cG9DdQxYwAI8jBkUomV", "BYdhjK5cxNko7deQswB2ghuq4N6G8YN1DHgAI8jBj4Gm1", "CYJghgGBjwSABWTDQAAJSCoYEAA8jBjSkk1", "EwTAx8HwYoCChhwASfXhjyDk1"]

private def bank153 : Array String := #[
  "LCwjAwYIAAAloKuqWAASUBiXkk1", "BYWEYGBDBAAAEvB1UMAAIUBiSDk1", "CYJgG5cxSUdOnIXoAjAMDHgkACqIQN9V0G5KMDdRQAAUBhzEi1", "3MAAATMEZXLmJslHbryF+ALHiQAJmCAAAmoMNy5iko6dOQvwBkAQBIYFQAAUBhZqpU",
  "1EUUQcWpAEASKBUBg2KpT", "BYBhNgGOBsWhMOeOkcAHhjYsp1", "aaAlg3qXATjjvRlLwFJRvapcDCQxxx/+yl4CkalwE44p0ZS8BktG8qlwMJDHHH/7KXgMgCAJJA+OkcAHhi1qpU", "cDCWA8fA8nCIUFwkcAHhjZMqV",
  "aYJYN6lwE4470ZTMBSUb2qXAwkMccf/spmApGpcBOOKdGUzAQAACiMlo3lUuBhIY44//ZTMBkAQBJoFhxwkcAHhi6KpV", "1hLBvUuAnHHejKagKSje1S4GEhjjj/9lNQFI1LgJxxToymoDrJaN5VLgYSGOOP/2U1AZAEASeBxwkcAHhiZqpU", "0wSRo2FUuBhIfFx///JRApIMqlwE2Lj7deSiBSRo3lUuBhIZFx///JRAySDUuAouPp05KIGokcAHhh4Ooz", "CQGCWDepcBOOO9GU5AUlG9qlwMJDHHH/7KcgKRqXATjinRlOQFJLRvKpcDCQxxx/+ynIDIAgCUwLAiFkjgABi6KpV",
  "FvHxsKChMCFkjgABiYtqV", "BpYBhMjRsKpcDCQ+Lj//+SuBmQZVLgJsXH268lcDMjRvKpcDCQyLj//+SuBpkGpcBRcfTpyVwJYFFkjgABh4Oo0", "NPAmG6nIgBDVAFhuw3UUlsG8jgABhSChz", "LAwAAAnKhqHVwcSaCDgABiXNo1",
  "BhiWDepcBOOO9GUBgFJRvapcDCQxxx/+ygMApGpcBOOKdGUBgHZLRvKpcDCQxxx/+ygMAyAIAl0CxJ4DgABh6KpV", "awiWDepcBOOO9GUCgFJRvapcDCQxxx/+ygUApGpcBOOKdGUCgGS0byqXAwkMccf/soFAMgCAJfA54DgABhVqpU", "aSsKNxkPgvt4cNsACUbmwXUcOG2ABeUbjIZBfbw4bYAFBugsoYcNsADjgABg3LoT", "0BRzbJZUcQ3wBUFAghuRw3obsN7ESAPBYNjUmm1",
  "1MAc5LChiHCAIwDBwEDfjwb6DcRIA8HhiTEi0", "CwjAwIYIkNYAAHhh2pqV", "DRgiwCwMsFcAAAkSAiJAAHhhyDk0", "sAsBhXKMh9N3Bw5QAJXKbSYwcOUAC8rlGQym7g4coAGgAQBSdcRIAABiVDqV",
  "MI4DgThNoAEAURcRIAABh2jqV", "bPA8DDeJJFU9o3QMhiV//eJ6wCw3YbgAAJrA62DcRIAABhSCh0", "bmMKNyjIfJf7w4dYAEo3KbJdxw4dYAF5RuUZDJL/eHDrAAw3Kks4YcOsADIAgCSIDIAABg1qpT", "DAYKEiNGwqlzMJD4OP//5JMBkQZVLmJsHH268kmAyI0byqXMwkMg4///kkwEAABMwaRBqXMUHH06ckmAlgESSYkAABiZuoV",
  "FCIwAArOxnBLHy+SAKGwDCbAACagxnBJXtkZDPs2ChsAxnBMvAgChsAzgAATRjOCWvLIyGfZsFDYBQwYkAABh1pp1", "BqwLAwrlGQ+W7g4eIAErlNlMYOHiABeVyjIZLdwcPEADIAgCS4CYkAABhVDpU", "BlcugmyUduvIeoAjK5cRNko7deQ9QBGVy4CbJR268h6gCsrhvE2Sj7rx5EgAreVw2mEhklH//jyJABAAATIRlcsTZKO2XkPUAZAEASZAd9oAABhWqpU", "GjYVy6GEh8lH//yHuALRsK5cTCQ+Sj//5D3AFo2FcuBhIfJR//8h7gDoAACbC0bCuWYSHyUf9/Ie4ArcN4pKPOnHkWADIAgCTYCrYQAABhXqpU"]

private def bank154 : Array String := #[
  "zAAACkgAAFEWPCQAKSAAAnQw3LoKSjp05D5AGQBAEnQEAAApiYUkPIcNUBkaKpV", "DURXUAABPhqQBAEnwElUkPIcNUBj2KpU", "NEWEWAAEwgQheG/Dfhujg36FkPIcNUBjVClz", "NobgAAi/ANDehvGCqDcbliUdMjIf4AvIcNUBi1nlS",
  "NIbkNyG8EC8SDdwQA4f4AFTkQAgAQAvIcNUBi4HnR", "BpDchuQ3IEG7ggBxAQAKnIgBABgBcNUBh1HnQ", "VAUDwPAN8lihh5MgAjdJZQw4gYAF42SWaGHkyACNypLOGHEDAAuaWL1gABjVlpV", "BMAwRg8o3GQyS+3hxBQALyjaZDJLdvDybABeUblGQyS/3hxBQALJyjB75AArioAOuWDr1gABjWLpV",
  "BYGEwx4JAArKGGoq5pr1gABi1ppV", "DVgWVQ3ibFx9148nwAVvKobTCQyLj//x5PgAlG5sV1HDiEgAUUCubGIwcQkADpr1gABiXNo0", "FgYTFghgXAaJjIiyuHMTYKP7deUlzSRlgABi1ppV", "DUoDGBVhRuMh8V9vDiGgAZahvFFx5048owATBhXGQ+Obg4hoAHSRlgABiXuo0",
  "WBgAAAUkAAApix4SABSUphJNNFgABiZuo1", "BphMJjIiyuHMTYKP7deURQwTGRGLK9w5ibBR//ryiKJjIiyuHMTYKP7deUIdNFgABh1ppU", "BowLK4bxNgo+68eVIAK3lcNphIZBR//48qQASjcpsF3HDiJgAYwK5TYTGDiJgAdFgABhWqoT", "BYGEwYJkSSaNhXLmYSHwUf//5OUo3NJHgABiVlpV",
  "DRoDMIRU5ogBNHEphNJHgABh3uo0", "NGDVhRuUZD4L/eHEZAAy3DeKCjzpx5XgAmDCuUZD4buDiMgAZHgABhXqoT", "MEIqc0QAnMIqc0QAmQwixT3PUAJzlGGCppIAABiaOo1", "aMAAACaIAACbCx4kACaOUYY5pIAABh5qoV",
  "BphCKnNEAJ4wipzRACdDCLFPc9QAnilMJpIAABhZuo0", "aYEvKlMJIAABg2KoT", "NSjhupyIAQGB4b8NwAAgMCARily", "0KCjc2K6jhxJQAJRuU2C7jhxJQAJBDcjG6N9Us9YtIUBkUmm1",
  "G3A4DdFZQw4k4AEblQWcMOJOAB4kG/Hg3UG6lnrFpCnhkTEi0", "YLgQ4NSlnhACnhkVpqV", "NCgwiIjZSlnhACnhj2pqV", "bMAwRhjGuWClnhACnhjSDk0",
  "GsKNxkPivt4cS8ACUbmxXUcOJeABeUbjIZFfbw4l4AFBuisoYcS8AClnhACnhi3Loz", "NgGsGsqhvE2Lj7rx5jgAsKNyjIfBf7w4mIAEQbjwGuB43obzwQA8xwATBuIk/jBACnhkUFn1", "GwDWD1byqG0wkMi4//8eZIALyjcoyGQX+8OJmABEG48B43RvSYBvYSAHmSACYNxEnDBACnhj3omV", "bIKCyqG8TYuPuvHmWACt5VDaYSGRcf/+PMsAEAABPFEK5sYjBxNQAMnDBACnhjXNo0"]

private def bank155 : Array String := #[
  "NgGsHoPKNyjIZBf7w4m4AEeAxBvKgHjdG7XlIZDEhZuFJa8pkMCxYKSYNxHzMnFABHhk0FmV", "GuBgqAAAmwy1DeKLjzpx5ngAzCuMh8c3BxOQAPzMnFABHhkXuo0", "FDAAABSQAACmLHhIAFJAAAToas+ZEFABHhj6Oo1", "2hhUlAAAT4as+ZEFABHhj3Mo0",
  "1gRcb43xuAAEPgXBuAABLQZEFABHhi4Clz", "YMMbHxCDeTHDpENA4IBj3No1", "aYMK5RkPnu4OKGABK5TZzGDihgAXlcoyGT3cHFDAAzAEATRdIgoAIBi1Dp0", "FAQwo3GQ+K+3hxRQAJRubFdRw4ooAF5RuMhkV9vDiigAUG6KyhhxRQAJHhInlADA1j3Lo1",
  "tjcb43xuAAEBwEMDcG4AAEigRGpk4oAIBj4Cl1", "YIxpgrSYI1IgoAIBjXMo1", "wRhjG4AAAUIZgCAJ0PhIgoAIBi6Dp1", "0wmExGWYAgCfDIgoAIBiWjp0",
  "NYOBhuQqntG6JkMStf7xNRAFhuw3AAAk0CAAECiAERbBvIgoAIBiSChz", "BrCjcoyHwX+8OKiABKNymwXccOKiABeUblGQyC/3hxUQAMNyoLOGHFRAA4oAIBhVqoS", "WBgxOBzgcIqdogBKaYlMZErYFDFeGSTtBwABi3No1", "aUCYGNYUZkPksuXiSMJKdogBJEo2yWFBxJFryjMhklly8SRkgABJGTtBwABiVppU",
  "dJLAoYliOclgUMSxTAsBvksUMPO0AGElO0QAli8bJLNDDztABkgABLGXlBwABiVlpV", "BrCjoZD5LLt4kQtYUczIfJZdvEiGMISU7RACRCUb2yWqOHneADJAACRCAAAUR2VyBwABiXrpV", "wmNhJTtEAJMOSQAAkwgAAFMVXSUBwABiWLpV", "GlASjA1hRkMh6Vl28SoYoyNSsKjiVC15RkMhiVl28SoYZErAoYlQyUBwABh1kk0",
  "NkGFcoyHw3cHFfAAlcpsJjBxXwALyuUZDIbuDivgAVBwABg1DoT", "TgFAggQ3EOG6N1CMAWABiZmm1", "GpBME4SDdwUG6QCMAWABhzEi0", "LCMJg5gwAAJKDUAAAnipbwAABh2qoV",
  "DYwEISU7RACTgsCEkAAJODbwAABhZrpU", "MIQuBCiAABSYRDwAABh5yqV", "NMIiIogAAURjDwAABhZtqV", "BusYZCanNEAJ8LLkyAAE+HwAABgyDp0",
  "GFgYGGYYAAEvBpgAABMQXLAAABhWqoV", "BsYZCanNEAJmCIZMgABMwVbAAABg5Dp0", "DBKKMwAAAkMDTAAACagiBAAABhWKoV", "KIxhkJqc0QAm4O5MgABNwQAAChCYAAABg6Dp1"]

private def bank156 : Array String := #[
  "brMJCanNEAJyCkyAAE5BZfsAAIBh2jp0", "bCKnNEAJ2DYrDdTkQAgewAsN2G4AAQPYAbBuIBgyChz", "6SWBQxJYEc5LAoYksCmAoDfJYoYeiIAMJKdogBJYF42SWaGHoiADJAACSwM5QCAJyoOAHhh1lpV", "MJgsDhNTtEAJNA4WBzQAAk0DKbAAArMwBAE0XBoOAHhiZLp1",
  "wmCwOElO0QAk8DhYHJAACTwOqzlAIAnioAOAHhh5rpV", "BshIMK5RkPhu4OMCABK5TYTGDjAgAXlcoyGQ3cHGBAAuAHhhVDoU", "JgMHAMjXlGZDJLly8TYTDW8rhtMJDIKP//HoyACINywPG6N5teWRkMTLNwmwjBvYSAHoyACYN3BIsAHhiXomV", "wSmwAAKzsYYgwZwIAsAHhhyDk1",
  "1wcFlcN4mwUfdePR0AFbyuG0wkMgo//8ejoAIAAErga1sAHhhWqoU", "CoHHAccBwipxogBSchFTtEAJZA1QipxogBQh0A8AHhh3uo1", "a4OCoAAEtgZbhvFBR5049IQAZl8AHhhXqoU", "oohFTjRACkwipxogBTGEWKe49QApMIqdogBLoGqEVONEAKUPhg6Oo1",
  "NooVJQAAJfA1cvhg2KoU", "CQkGFcZD45uDjIgASubGIwcZEAC8rjIZHNwcZEACQoB5wABh3Do1", "BwkJBZVDeJsXH3Xj0pABW8qhtMJDIuP//HpSADCKnaIASDAUI0QBhwABh3No1", "YHBw2EVO0QAkKAy1DeKLjzpx6VgA4roDhwABh3uo1",
  "BhRRqsIqdogBIcBpNVABwABhXMo1", "NkJBhXKMh8N3BxmQAJXKbCYwcZkAC8rlGQyG7g4zIAEhwABg1DoU", "Iwm1hZGQ+ks3CYwMKKcaIAUmZZNpCIwmMDNryyMhlJZuExgaCAAFJoAEAUodGAAABhZDqV", "JTYAAFZ2YSFFONEAKIpQQAAojQAIApwmAAABg2jqV",
  "GwipxogBTHVhupyIAQUIAWG7DcAACXoCAAEFCAERbBuASCh0", "NhFTtEAJIgIAAEkQHG6nIgBBCAcb43AACCEApCuDcAACX4CAZClz", "2EVO0QAkmApguN1ORACCMA43xuAAEEYB4bgQKAUily", "aINxBuIN1ORACCUApIN3BADjSgAVORACCnACAVHnR",
  "Nobo3RunAqKDdyhgBxpwAKpAKAXHlQ", "B4FgJRKyqHITYuPzdeUBgGTAMIG5wSYBjcpKzhhxqQAIwN3BV0YskDaBkzEi1", "MFDCYHqYHYUYLA4KogskDaBkZOo1", "GG4sGsHxTDgZIogskDaBkXNpV",
  "YariwawfFMOGgogskDaBj3No1", "akDwPAwrlGQ+G7g42IAErlNhMYONiABeVyjIZDdwcbEACogskDaBjVDoU", "NeB4OG6nIgBBmAeG/DcAAIMwCogskDaBjUilz", "YGEYfAQaTFZP6olgkDaBlZsqV"]

private def bank157 : Array String := #[
  "YRkYAAKzvDdTkQAg3APDfhuAAEG4Bsn1CgAIBjUil1", "aeAeBlhIZMgABPGn1CgAIBi4Dp0", "HgGAborKGHG7AAycBhA3eBOAxuUlZww43YAEYG4g/sAAIBizEi1", "DQjIwAAVneG6nIgBB6AeG/DcAAIPQCIP1CgAIBjUil1",
  "B4B4AAABTHLDcmQAAnQyj1CgAIBi6Dp1", "GpAkBKnCTIAAT4b1CgAIBiWjp0", "a8DwCKw3IkqntG6JkMgt/7xPFAFhuw3sG6gAIBhSChz", "BgYRsB2Bh0hWT76DgABjZsqV",
  "GDTgYUblGQ+C/3hxxwAJRuU2C7jhxxwALyjcoyGQX+8OOOABhuVBZww444AFR76DgABi1qoV", "GsMfB5YfwfF76DgABiYDp0", "YOCWsLAyHzNm4TIWElg2ZIjCZClrywMhkzZuEyGwTCZAhCZDOT6gkAA1jYDp1", "DEhIamJxCPUDgABiWjp1",
  "N41cGFG4yHxX28OOeABKNzYrqOHHPAAvKNxkMivt4cc8ACg3RWUMOOeABgmSnR6MATofUDgABh3Lo0", "DTgYbkKp7RuiZDErX+8T0wBYbsNyHgsG7gABgyChz", "CgihllhSgkAABhWpqV", "NsBgpyathXDIYSHpUe//5NGcllcMgmpUet15NGcmreVwyGEhiVHv/+TRAAATMGcluGQSVHqdOTRokAABg1Ek0",
  "MMcAQPAQOZAACePFLRQAABh1lp1", "BpgwofB/BgAAJkNZ7RQAABh2qoV", "1hhW4OiAABTG4PLRQAABhWjqV", "FAYBgoSnRq2FcMhhIelR+//5WYSnRZXDIJqVH63XlZhKdGreVwyGEhiVH7//lZAAATsGEp0W4ZBJUfqdOVmiZAAABhVEk1",
  "FGqrAwo3GQ+K+3hx3wAJRubFdRw474AF5RuMhkV9vDjvgAUG6Kyhhx3wAMEyU6PRgCegmAAABg3Lo1", "DaU4GG5JNU8o3RMhiVt/vFI0AWG7Dcg4LBuASCh0", "aYuN1ORACGMA43xuAAEMYBCFcG8AYilz", "BjKwOM8AAE5ysDkGgvDU+cAHhjZLp1",
  "GpARM2jYVS4GEh8XH//+TRImYyqXATYuP268miRM2jeVS4GEhkXH//+TRAAATRImY1LgKLj9OnJophJTo9GAJo2E+cAHhiYOo0", "cLChIJWVQ5CbFx/brykMAjcqCzhhx6QAMTAGEDd4ImAPwbuEh+cAHhjTEi1", "woAAAKImHphgAAJkNJhJTo9GAJkNg4aecAHhi5Oo1", "MNIlo2FUuZhIfFx9//k2EiRlUuYmxcfN15NhIlo3lUuZhIZFx9//k2EAABNhiJGpcxRcfJ05NhTCSnR6MATYbAwQecAHhi5uo1",
  "MaqAAAUIWNjAAAToaTCSnR6MAToeFAecAHhiXNo1", "DXgjJgAAowsrCjcoyHwX+8OPiABKNymwXccOPiABeUblGQyC/3hx8QAMNyoLOGHHxAA+cAHhh1qoU", "Hg8DwSDCuUZD6buDj5gASuU2kxg4+YAF5XKMhlN3Bx8wAO2DzgABiVDqV", "8DwJawsDIfQ2bhOYFhJYNoSIwnMClrywMhlDZuE5gdpWDzgABiYDqV"]

private def bank158 : Array String := #[
  "BCQkNTEVvXT+JAEjBkWjqV", "BpwHAw3IVT2jdEyGJWv94n9gCw3YbkEtg3XT+JAEjBjyCh0", "E8AwYDYMIzwAATkHJYDpOQAApKwZwd5dOoQQAkfhlaLp1", "HgeCMjAABWdWVw3ibBR9149kwAQAACiMtw3igo86ceyYAPl07gQAkfhk3qoV",
  "B4Hg1wY8EgAVkAAApjXl06jAAkfhk4qoV", "kJCMjAABWdVoAAAKENeXTyAAkfhkWKoV", "BISHh4MK5RkPhu4OQGABK5TYTGDkBgAXlcoyGQ3cHIDAA+XT+EgEjBkVDoV", "aCPAWBhXGQ+Obg5AoAErmxiMHIFAAvK4yGRzcHIFAAwTJTonRgCqPlOT+SAEjBk3Do1",
  "BOmAAArOjBSpOLVsK4ZDCQ9Kj///lOGVJxWVwyCalR/brynDKk4tW8rhkMJDEqP//+U4QAAExQGVJxW4ZBJUf06cpw6+XT+SAEjBkVEk1", "EZGAACs7qw3U5EAIQsALDdhuQS2Dfy6eQAEjBjyCh1", "bGWAACaQIAACaQJi43U5EAIBYA43xuAAEAsAQAAEyQFwby6eQAEjBjZil0", "DYywAATWBWFxupyIAQDQBxvjcAAIBoAlgvDeeQAEjBiYClz",
  "NIbkNyG6nIgBAPAEAAIUgMg3cEAOQeABU5EAIREAMjBhYnnS", "MHgMDHEIqG6iV6cMSmkJDIlehQxReAeB0SsChiUm4AUAIBiVpqV", "BQFBJrCjgZD6Lbt4kjYSKODaLSo4kjJryjgZDKLbt4ki8GzYAUAIBiYLqV", "IoIRLRsKpdDCQ+bj//+SxIkZVLoJs3H268liRLRvKpdDCQybj//+SxYIkal0FNx9OnJYwip09GAJYyjCanPRACs/YAUAIBiaOp1",
  "aoKiHGCEhrYAUAIBh4rqV", "GvBIPBw3U5EAIDIA8N+G4AAQGQBUAIBhUil0", "lGE1DcRK/ThikwkMiVqFDFJlOEVDcRK/ThikjIlYBQxSeG6nIgBAbAHhvw3AACA2AIgAAIBhUil1", "bKMJqd6IAURhJQAAojKcIqd6IAURVYbqG4iVpwxAdAFhuw3GRKwoYgOgCIBgyCh0",
  "CgoEJgehJRRKAPAEUBiYPqV", "NkCJBhRuUZD4L/eHIhAAlG5TYLuOHIhAAvKNyjIZBf7w5EIAGG5UFnDDkQgAfAEUBh1qoU", "SBEgRxKMKKd6IAUmhiFFAACkm4AAEUBiVpqV", "UJQgQSjCineiAFEccIUUAAKI7YAAEUBh1lqV",
  "2UYTU70QApjCSgABTGU4RU70QApjrw3U5EAIE4A8N+G4AAQJwBEUBhRil0", "LAyubOIwcikACVgGUbmxXUcORSABKwDoIb43RvMN1CjwBwBiWGm1", "GvA8GN1ORACBWAON8bgABArAHlcG6qjwBwBh4il0", "rDA2FG4yHxX28ORaABYUblGQ+C/3hyLQAJDcjMbo3eCAHuGACw3sHvAMDBi0Fn1",
  "BCRQAArO43U5EAIF4A43xuAAEC8AQAAChguDcAAAoQ2DwBwBh4il1", "G6uDgw3JJqnlG6JkMStv94pugCw3ZSRK9o4GQxK3dvExmAHwBwBhSCh0", "jOgAApMJyip3ogBSQAACkynCKneiAFJxupyIAQMwBxvjcAAIGYAgAAFHB4bgAAFKFwBg6Cl1", "DYzoAAKIwnKKneiAFEVcbqciAEDUAcb43AACBqAMi8N+VwBg4Cl0"]

private def bank159 : Array String := #[
  "BoJAiQYUblGQ+C/3hyNwAJRuU2C7jhyNwALyjcoyGQX+8ORuABhuVBZww5G4AFwEhDBiVqoV", "BIESBDFQxGAAEhDBiVpqV", "2UYTU56IAVRhIoAAVRlOEVOeiAFUVeG6nIgBA7AHhvw3AACB2AMhDBhxil1", "geB4MbqciAED0Acb43AACB6AIAABQIFwb6ocAWDBiYil1",
  "1wcGG5JNU8o3RMhiVt/vFOsAWG7DdUkSvaOBkMSt3bxMggBcAWDBhyCh1", "IzUAAFZhOUVOeiAFZ2U4RU56IAVnG6nIgBBBAHG+NwAAgggCAAAUKB4b62DBhaCl1", "DTCMJjwkACnDCKnaIASqB5ThQAAJVA2DBhSkk0", "MEMFYZwRjgAAHhhWpqV",
  "GEYXCaQnhg1pqV", "BqgigmQip2iAEtgRAAACWwPhgyDk0", "GgdGaB0bVMKNxDIelf+8QSwBYbtYUZDIeld28QSwBsG5iADmAIBiyCh1", "bEGIcQYh8N1ORACCaAPg3AACCaALmAIBh0il0",
  "I4BrAjgG8o3KMhkF/vDkngATAIG5wN9Bu9hIAe8oANuACGAIBi0FmV", "JRhNTnogBWYSKAAFZlOEVOeiAFZ3hupyIAQUQB4b+DcAAIKIA3IAGAIBiUil1", "BsgRIEEN9aOG6N2sKZDwsWCggmAIBhUon0", "kD8CQMjSyrOoABh1pqV",
  "MDwdA8BDfaMbo3awpkPCxYKKCYoABhUon1", "DJRhNTnogBWYSKAAFZlOEVOeiAFZ2gIG/DfQbvYSAHveACoABg0FmV", "GmEYUIqdogBI0B4JQAAJGgMimKoABg3kk0", "BxcVAAgCkwip1NGAJHgLFACAJHgNAAgClg0ACAKKDJgAAIBh0kqV",
  "HDHDGKhryjMhlFhcvFHBhAAAIBhVpqV", "BQlCZZsqIBg2pqV", "wjCAAAKEMIqdogBJUB40AACSoCAAAUCBAAAKWCAaEk1", "BrExMsIqdogBJcBIAAAkuAjC6KAVkk0",
  "MEMFxnChngADvHhiWpqV", "GEYRCaQjvHhh1pqV", "BqgigmQip2iAEnQHAAAJOgLvHhhyDk0", "cXExCKnU0YAk+AsUAIAk+A0ACAKLA0ACAKTOgAHaIBi0kqV",
  "KEoTIjLXaIBh1pqV", "MIwuIRU7RACUYDxoAAEowEAAAo8CAAAUxd4BhaEk1", "DWJiIhFTtEAJSgJAAAEpQGIUld4BhVkk0", "BQIUCMK8jUhZGFBBIblI1IERhQQcbo3dwAHvHhi0mm1"]

private def bank160 : Array String := #[
  "FBFBMhFTtEAJUgO4AABKkBNZLQAHhiyDk1", "CEgRIENeUZDIYlYXbxTEhuV7RkMhiVhdvFFB4bo3a8pkMCxYKXAmskoAUIBjUomV", "RAsqhvE2Lj7rx8IgAxA4ENyMbo3Mbjh0A5wBkUmm1", "j1wcKCG5hjdG7XlMhgWLBTYE1jh0A5wBj0omV",
  "BCM1AABWYTlFTnogBWdIbsMY3Rux4SABSwXggB8KgAsNzWS0A5wBjYIn1", "DCMKEVO0QAlmA6SgAASzAQAACnwLKaySgBwBi2Ek1", "DCMJjwSABWYRU7RACWoDpAAAEtQGlNZLQHgBi2kk1", "BiYmPBIAFUYRU7RACW4DqoAAEtwEAAAoGA8prJaAABiVkk1",
  "GmEYTHhIAFBgQgbqKMLw30G4oLYN7JaAABhzEi0", "NIbkNyG6nIgBCJAEAAIYwDCKnaIAS7AZBu4IAcokACpyIAQxYAZaAABhYnnT", "BqNwAAhlAKN0bgABCLAH0FUG7lDADlFgAQAAhjQA6AABg4HlS", "NIbkNyG6nIgBCNAEAAIZwCIN3BADlGgAVORACGPACAUnnR",
  "DUb6QKjdG8eAtDdyhgByjwAORAKAUnlQ", "NIX4vRfE4ArDdheAWBkP", "DSF5C9SYAVE9C+huAVAju", "DcXovAAZfUACidhuAShjN",
  "Nxei9E99wArDdheAUhkM", "G4nABT7IADifhuARghL", "BqJ0TkLyG77YAKAUgjq", "bjchvjfhuASjiJ",
  "DUPzeTx8AmQo", "NQ+QnIbxcAiQH"]

private def bases : Array ℕ := #[
  0x800400040010002001022018420b14222,
  0x2000400080008001000a021020018420b14222,
  0x400000000400080008001000a021020018420b14222,
  0x4200010004000800010010002021020018420b14222,
  0x100008008000a0002001000a001020018420b14222,
  0x100008000140020010002001020018420b14222,
  0x4000200080008000040020010002001020018420b14222,
  0x8000200080008000040020010002001020018420b14222,
  0x100008000100010000810024001110420b14222,
  0x200080008000100010000810024001110420b14222,
  0x2000100008000012010000810020001110420b14222,
  0x8000010010000810020001110420b14222,
  0x80010000c010224001010420b14222,
  0x20001000400080010000c010024001010420b14222,
  0x10000000005010100c010020001010420b14222,
  0x200010000020001010100c010020001010420b14222,
  0x200004000400001010000c010020001010420b14222,
  0x10000200014000400001010000c010020001010420b14222,
  0x2000100000200400100004010020001090420b14222,
  0x2000100000200400100004010034001010420b14222,
  0x2000200400100004010024001030420b14222,
  0x4002000200400100004030024001010420b14222,
  0x400000a000080400100004010030001030420b14222,
  0x2000002000080400100004018020001010420b14222,
  0x40002000080400100004010020001010420b14222,
  0x4000020000010420b14222,
  0x4008004000800080004002412020018020b14222,
  0x100004000002004000800080004002402020018020b14222,
  0x80018000400a003020018020b14222,
  0x10000000000020080080018000400a002020018020b14222,
  0x400000000400080008000400a003020018020b14222,
  0x10000400000800400080008000400a003020018020b14222,
  0x400800400080008002400a002020018020b14222,
  0x10000800400080008000400a002020018020b14222,
  0x8000000000080004002002020018020b14222,
  0x100000a00200080004002002020018020b14222,
  0x100004000100000a00200080004002003020018020b14222,
  0x2000100000200200080004002023020018020b14222,
  0x4002000100000200200080024002002020018020b14222,
  0x4002000100000200200080004002002020018020b14222,
  0x80008000800180042000202020110020b14222,
  0x80008000400080042000202020110020b14222,
  0x800080008000400080042000202020110020b14222,
  0x100008000012080040000202020110020b14222,
  0x100004000040008000810080040000202020110020b14222,
  0x80008000010080040000202020110020b14222,
  0x80008000400008048020202020090020b14222,
  0x400080008000040008040020202020090020b14222,
  0x4000020008000410008040020202020010020b14222,
  0x4000080008008010008040020202020010020b14222,
  0x100000000000008040000202020010020b14222,
  0x2000100000200200008040000202024090020b14222,
  0x2000100000200200008040000203020090020b14222,
  0x200010000000020000804a000202020010020b14222,
  0x20080020004804a000202020010020b14222,
  0x80000800080020000804a000202024010020b14222,
  0x400800080020000804a000202020010020b14222,
  0x2000100008000600008042000202020010020b14222,
  0x100006000200008042000202020010020b14222,
  0x2000100002000200008042000202020010020b14222,
  0x2000100002000200008042000202020010020b14222,
  0x8002280200008040000202020010020b14222,
  0x4000002002280200008040000202020010020b14222,
  0x100004000100002080200008040000202020010020b14222,
  0x100004000100000080200008040000202020010020b14222,
  0x2000100000200800140004402000210030420314222,
  0x1008004000800100004402010210030420314222,
  0x100004000002004000800100004402000210030420314222,
  0x80080018000c002000610030420314222,
  0x10000000000008080080018000c002000210030420314222,
  0x400000800400080010000c002000610030420314222,
  0x400000800400080010000c022000210030420314222,
  0x100800400080010000c022000210030420314222,
  0x4010000800400080010000c002000210030420314222,
  0x8000008400100004002010210030420314222,
  0x100004000100000a00400100004002000210030420314222,
  0x2000100000200400100004002020610030420314222,
  0x4002000100000200400100004002000610030420314222,
  0x4002000100000200400100004022000210030420314222,
  0x200400100004002000210030420314222,
  0x80008000800180044000800210090420314222,
  0x800080008000400080044000800210090420314222,
  0x20000800080008000400080044000800210090420314222,
  0x8000820080040000800210090420314222,
  0x4000080008000020080040000800210090420314222,
  0x80008000020080040000800210090420314222,
  0x80008000040004040020800210110420314222,
  0x8000000004040020800210110420314222,
  0x100004000020008000420004040020800210010420314222,
  0x80008000020004040020800210010420314222,
  0x2000080002000200004048000800210110420314222,
  0x2000100000200200004040000800610110420314222,
  0x2000100000200200004040000800610010420314222,
  0x10000080020004404c000800211010420314222,
  0x8080020004404c000800210010420314222,
  0x100800080020000404c000800210010420314222,
  0x10000c000600004044000800210010420314222,
  0x2000100008000600004044000800210010420314222,
  0x40002000100002000200004044000800250018420314222,
  0x1002000100002000200004044000800210010420314222,
  0x2002300200004040000800210010420314222,
  0x100004000020002300200004040000800210010420314222,
  0x4000100002100200004040000800210010420314222,
  0x100004000100000300200004040000800210010420314222,
  0x100000100200004040000800210010420314222,
  0x2000008000200080008001004000611090020314222,
  0x80000100008000200080008001004000211090020314222,
  0x208000900008001004020250098020314222,
  0x400080008000100008001804820250098020314222,
  0x200000004080008000100008001004020250098020314222,
  0x2000008000400100008001004000250098020314222,
  0x80000000080000408900008001004020250090020314222,
  0x80001000080000008100008001004020250090020314222,
  0x8000408100008001004000250090020314222,
  0x2000080000800080008001004020210098020314222,
  0x4000800080008041804000210090020314222,
  0x10000100004000800080008001804000210090020314222,
  0x10000100004000800080108001004800210090020314222,
  0x8000100064001004000211110020314222,
  0x80008000100064001004000211110020314222,
  0x8008000800024001004000211110020314222,
  0x1000080000400800044001004000611110020314222,
  0x400800044001004000211110020314222,
  0x100040000400800004001004000211110020314222,
  0x8000c00024001004020610110020314222,
  0x80008000800024001004020610110020314222,
  0x800081064001004000210110020314222,
  0x10000200008000800001024001004800210110020314222,
  0x40000800080000102404100c000210110020314222,
  0x10000200008000800001024041004000210110020314222,
  0x40004000080004001004020210130020314222,
  0x40040004000080004001004020210110020314222,
  0x4040004000080004001004020210110020314222,
  0x800004004800080004001004000210130020314222,
  0x1000800004004000280004001004800210110020314222,
  0x800004004000080004001004000210110020314222,
  0x100004800020064001004000211010020314222,
  0x2000100000800020064001004000211010020314222,
  0x200000800c000020024001004000611010020314222,
  0x2000008004000020024001004000611010020314222,
  0x8000010000800c000020024001004000211010020314222,
  0x4000008000400020054001004000211010020314222,
  0x4000048000400020044001004000611010020314222,
  0x40000400020044001004000211010020314222,
  0x4000100040000400020014001004000211010020314222,
  0x4000800040000400020004001004000211010020314222,
  0x100006000020024001004020610010020314222,
  0x10000c000020024001004020610010020314222,
  0x2000100004000020024001004020610010020314222,
  0x8004000020024001004020210018020314222,
  0x8004000020024001004020210010020314222,
  0x10000100040004000020004001004020250018020314222,
  0x40004000020004001004020250010020314222,
  0x80040004000020004001004020210010020314222,
  0x40000400020024001004000610010020314222,
  0x40100040000400020024001004010210010020314222,
  0x4000100040000400020024001004000210010020314222,
  0x4000800048000400020004001004000250010020314222,
  0x20000080040000400020004001004000210030020314222,
  0x80020000080040000400020004001004800210010020314222,
  0x400020004001004000210010020314222]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let text := (if k < 80 then (if k < 40 then (if k < 20 then (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then bank0 else bank1) else (if k < 3 then bank2 else (if k < 4 then bank3 else bank4))) else (if k < 7 then (if k < 6 then bank5 else bank6) else (if k < 8 then bank7 else (if k < 9 then bank8 else bank9)))) else (if k < 15 then (if k < 12 then (if k < 11 then bank10 else bank11) else (if k < 13 then bank12 else (if k < 14 then bank13 else bank14))) else (if k < 17 then (if k < 16 then bank15 else bank16) else (if k < 18 then bank17 else (if k < 19 then bank18 else bank19))))) else (if k < 30 then (if k < 25 then (if k < 22 then (if k < 21 then bank20 else bank21) else (if k < 23 then bank22 else (if k < 24 then bank23 else bank24))) else (if k < 27 then (if k < 26 then bank25 else bank26) else (if k < 28 then bank27 else (if k < 29 then bank28 else bank29)))) else (if k < 35 then (if k < 32 then (if k < 31 then bank30 else bank31) else (if k < 33 then bank32 else (if k < 34 then bank33 else bank34))) else (if k < 37 then (if k < 36 then bank35 else bank36) else (if k < 38 then bank37 else (if k < 39 then bank38 else bank39)))))) else (if k < 60 then (if k < 50 then (if k < 45 then (if k < 42 then (if k < 41 then bank40 else bank41) else (if k < 43 then bank42 else (if k < 44 then bank43 else bank44))) else (if k < 47 then (if k < 46 then bank45 else bank46) else (if k < 48 then bank47 else (if k < 49 then bank48 else bank49)))) else (if k < 55 then (if k < 52 then (if k < 51 then bank50 else bank51) else (if k < 53 then bank52 else (if k < 54 then bank53 else bank54))) else (if k < 57 then (if k < 56 then bank55 else bank56) else (if k < 58 then bank57 else (if k < 59 then bank58 else bank59))))) else (if k < 70 then (if k < 65 then (if k < 62 then (if k < 61 then bank60 else bank61) else (if k < 63 then bank62 else (if k < 64 then bank63 else bank64))) else (if k < 67 then (if k < 66 then bank65 else bank66) else (if k < 68 then bank67 else (if k < 69 then bank68 else bank69)))) else (if k < 75 then (if k < 72 then (if k < 71 then bank70 else bank71) else (if k < 73 then bank72 else (if k < 74 then bank73 else bank74))) else (if k < 77 then (if k < 76 then bank75 else bank76) else (if k < 78 then bank77 else (if k < 79 then bank78 else bank79))))))) else (if k < 120 then (if k < 100 then (if k < 90 then (if k < 85 then (if k < 82 then (if k < 81 then bank80 else bank81) else (if k < 83 then bank82 else (if k < 84 then bank83 else bank84))) else (if k < 87 then (if k < 86 then bank85 else bank86) else (if k < 88 then bank87 else (if k < 89 then bank88 else bank89)))) else (if k < 95 then (if k < 92 then (if k < 91 then bank90 else bank91) else (if k < 93 then bank92 else (if k < 94 then bank93 else bank94))) else (if k < 97 then (if k < 96 then bank95 else bank96) else (if k < 98 then bank97 else (if k < 99 then bank98 else bank99))))) else (if k < 110 then (if k < 105 then (if k < 102 then (if k < 101 then bank100 else bank101) else (if k < 103 then bank102 else (if k < 104 then bank103 else bank104))) else (if k < 107 then (if k < 106 then bank105 else bank106) else (if k < 108 then bank107 else (if k < 109 then bank108 else bank109)))) else (if k < 115 then (if k < 112 then (if k < 111 then bank110 else bank111) else (if k < 113 then bank112 else (if k < 114 then bank113 else bank114))) else (if k < 117 then (if k < 116 then bank115 else bank116) else (if k < 118 then bank117 else (if k < 119 then bank118 else bank119)))))) else (if k < 140 then (if k < 130 then (if k < 125 then (if k < 122 then (if k < 121 then bank120 else bank121) else (if k < 123 then bank122 else (if k < 124 then bank123 else bank124))) else (if k < 127 then (if k < 126 then bank125 else bank126) else (if k < 128 then bank127 else (if k < 129 then bank128 else bank129)))) else (if k < 135 then (if k < 132 then (if k < 131 then bank130 else bank131) else (if k < 133 then bank132 else (if k < 134 then bank133 else bank134))) else (if k < 137 then (if k < 136 then bank135 else bank136) else (if k < 138 then bank137 else (if k < 139 then bank138 else bank139))))) else (if k < 150 then (if k < 145 then (if k < 142 then (if k < 141 then bank140 else bank141) else (if k < 143 then bank142 else (if k < 144 then bank143 else bank144))) else (if k < 147 then (if k < 146 then bank145 else bank146) else (if k < 148 then bank147 else (if k < 149 then bank148 else bank149)))) else (if k < 155 then (if k < 152 then (if k < 151 then bank150 else bank151) else (if k < 153 then bank152 else (if k < 154 then bank153 else bank154))) else (if k < 158 then (if k < 156 then bank155 else (if k < 157 then bank156 else bank157)) else (if k < 159 then bank158 else (if k < 160 then bank159 else bank160))))))))[i%32]?.getD ""
  decodeSaturatedCell 21 i (bases[k]?.getD 0) text

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 6 k E (witness i j)

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

private abbrev Good (i : ℕ) := guardedRowValid db guard 21 i = true
private abbrev Segment (offset length : ℕ) := ∀ j : Fin length, Good (offset+j.val)
private theorem append {a l r : ℕ} (hl : Segment a l) (hr : Segment (a+l) r) : Segment a (l+r) :=
  join (P := Good) (offset := a) (left := l) (right := r) hl hr

private theorem eightBlocks {a : ℕ}
    (h0 : Segment a 16)
    (h1 : Segment (a+16) 16)
    (h2 : Segment (a+32) 16)
    (h3 : Segment (a+48) 16)
    (h4 : Segment (a+64) 16)
    (h5 : Segment (a+80) 16)
    (h6 : Segment (a+96) 16)
    (h7 : Segment (a+112) 16)
    : Segment a 128 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment 0 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 128 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 256 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 384 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 512 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 640 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 768 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page7 : Segment 896 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page8 : Segment 1024 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page9 : Segment 1152 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page10 : Segment 1280 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page11 : Segment 1408 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page12 : Segment 1536 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page13 : Segment 1664 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page14 : Segment 1792 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page15 : Segment 1920 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page16 : Segment 2048 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page17 : Segment 2176 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page18 : Segment 2304 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page19 : Segment 2432 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page20 : Segment 2560 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page21 : Segment 2688 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page22 : Segment 2816 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page23 : Segment 2944 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page24 : Segment 3072 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page25 : Segment 3200 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page26 : Segment 3328 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page27 : Segment 3456 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page28 : Segment 3584 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page29 : Segment 3712 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page30 : Segment 3840 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page31 : Segment 3968 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page32 : Segment 4096 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page33 : Segment 4224 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page34 : Segment 4352 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page35 : Segment 4480 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page36 : Segment 4608 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page37 : Segment 4736 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page38 : Segment 4864 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page39 : Segment 4992 128 :=
  eightBlocks
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page40 : Segment 5120 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page41 : Segment 5136 6 := by
  decide +kernel

private theorem allRows (i : Fin 5142) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append (append (append page0 page1) (append page2 (append page3 page4))) (append (append page5 page6) (append page7 (append page8 page9)))) (append (append (append page10 page11) (append page12 (append page13 page14))) (append (append page15 (append page16 page17)) (append page18 (append page19 page20))))) (append (append (append (append page21 page22) (append page23 (append page24 page25))) (append (append page26 page27) (append page28 (append page29 page30)))) (append (append (append page31 page32) (append page33 (append page34 page35))) (append (append page36 (append page37 page38)) (append page39 (append page40 page41)))))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 6) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 5142) (root := 5141) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3,4,5,6]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance6

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance6.complete G conn distance cap floor ordinary atA atB near
