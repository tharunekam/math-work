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

namespace Erdos64BoundedCycles.LocalDistance7

open SimpleGraph

private def bank0 : Array String := #[
  "Rgd3MGsHLBkP6xMf+CABgDRiZuqV", "BpYHMHMGsHQ/whuxMP8biABgDRh3Np0", "N8Fg1gyH5Dfh+QvsH7DfF5gDRhWpnT", "WAWBbBIPxgECEABoBiTEi1",
  "NLALAsBAfiEABoBh2kp0", "Y5AbQbQYQP6FBucD+hfkDg34X+CYAADRiUml1", "LA7A7AOD0kB/wAAAURDAfiBAAABhaNp1", "NOD4PgUOIH5GqwPxAAABg3Np0",
  "BuQKGoYID+lSBuWA/WBuATmmz", "INCoLDsMQfiDdrjHSsNWBObB/MD8wbiHAA8kBiWpnV", "IFAsAsAhIH+iPADkgBiTEi1", "0YO7MOQfpkQYP/ADkgBh3Np0",
  "DKA8oDqAYMQfgAAFJEG7XGOlYasCZDYP5gfmDdQQoA8kBi4JnV", "DADALALAWBIH+qCFAEgBiTEi1", "wYwewbBKGao4AEgBh1qpV", "DbgMMwxB+SiDewfgAAJ8MwPzBu4AEgBhZnm0",
  "N0GNjEH4g3sH4izA/MG8gBg3Hmz", "NMDCwf2D/YH8gBgyDlS", "Bog/EH8QP4gf0gBg4Mnx", "aIPxB+ED8IH8gBg2Enw",
  "aINxBuEDcIH8gBg0EmP", "oYAahgB3TBiF2JbljqAcXoBj5yqV", "GwYBwYBzBrBzHWMdjqAcXoBjZOp0", "DZg5g1g5B+ZbSHS6St3g/FiMH7qAcXoBi3NpT",
  "asGsGIPxBusD8YH5g3cXoBh2pnS", "cDYNgshAf2wPzKLYgBcgiBk2kpV", "aUCsArAQwOCi2IAXoBjTEi0", "BsGBhgYg/AAAliIN1gf8DA/MG62IAXoBi1pnT",
  "BoYUGcEQP2uMQ6V0Vu8HiCiLA/dYKuFAXoBkYLqV", "G4uAuACA/oSBuWA/yBYG9groAXoBjUml0", "wDAAAAUksDLAxB+IN1gfjA/MG6miyAMXoBj1pnV", "DAwAAAKInBnBiD8AACXCIN9WB+MD8wbqaLoAXoBjUlnV"]

private def bank1 : Array String := #[
  "NBwDBwDLA1JAf8AAAJsIYD8QAEgBhZtpU", "BoUBhQGcEQPyKVYH8gBg3NpT", "auAuACA/UVIG7YD9YG8gBgzmmy", "wGBhgdEg/MtpDpdRW7wf4KUYP9SADgkBiXuqV",
  "BtwTBzBiD8QbtcY6VjVgSRWB+MD8wbyADgkBh2pnU", "FGBgB4GAHYYGl3FF2aAEABiZDp1", "cAMAYDAGGB7IP8WZxGyVscHlA3Bg/uQAEABh5tpV", "DQgUMwMwIjWQAEABhTEi0",
  "aDAYMBmHIP0WZxGyVscHpAxBg/EABg3NpT", "BoaFh2GIPwAAE5EG7XGOlY1YEuFYH4wPzBu4AAkBhaJnV", "boaFhiD8AABNEQbtcY6VjVgSEFYH4wPzBu4AAkBhYJnU", "FhgOAcwSEQP2uMQ6V0Vu8HvAkIsD8QTxoCABi4LqV",
  "CU2AABWdmCYAQH4AACZCkDdMB+J4ACABh0lnV", "BoQBBmBmACA/SBuWA/WBv4ACABhUml0", "BDAGAYGAYYHQ/YyG8Qw/xuoQQDwDRi2rp1", "ESmwAAKzqQaQYg/AAAT4RBusD8YH5g3UYAaABh1pnV",
  "gwsAPCwAxB+AAAmIIg31YH4AABTEwbiU5IAABiaJnV", "Nw4A8OAMQfgAAJmCIN1VgfgAAFCEYH5g3U5IAABh5pnV", "JTYAAFZ3MDMAEB/qkDcsB+AAAUEFYG6hAAABhUml1", "NIIzAzAqUxRAAABgzEi0",
  "aYZhiD+RRBusD8AACRQIwPzBuAZHmz", "NY2MQfiDdYH5wowPzBuAXHmy", "Bog/EH8QP6IH8AYMnx", "EDAHAwBlIZY2vOJLpQYj//kZMBB/ED+IH8QP1EG8UGIyo5GVLB1NvHc+QBl3soV",
  "MAYDAGGBmBD9IH6QP5IH9apYOps4c+QBlYMn1", "NLAhgOGA3CQfsUYP7B1NnDn+kBlZupU", "EKgLwFQgPykiogQwpN2Dpxs4c+QBl1qo1", "HhsQP0gfhA3LAfgAAFEVgb3YOps4c+QBlUml1",
  "00AoKCB/rYOps4c+QBkzEi0", "BuhMHMHIP8YjB+Ops4c+QBkXNpT", "DfAQfkPyG9g/GB+YN5s4c+QBjWpnS", "WwHGB7BTAZSNcMzziSucGI//5EwYpBvFODEZU8iYNhSOE288+QBkYNp1"]

private def bank2 : Array String := #[
  "2KA7CYOIgfkSjN8PgACnIDsD+QwHkgBiXNpU", "NzAzAQfxA/iB/ED9RBvFBiMqORcEwHkgBh3soT", "UBp2CacQPyJRnwAAU9AVgfuOGAEgBiXNpV", "amBmAg/iB/ED+iB/T4GAAJouGAEgBh3soU",
  "amBmBD9IH6QP5IH9amAEgBhYMnz", "NSCIH6QP+UIG5YD9YG8gBgzmmy", "GDgDA6CH+EN0ph/jfWhg4cFjRj3uqV", "BtwDgCD8h+Q3a4x0rGrAkjYPxgfmDfSwDgkBiWpnU",
  "LCBgDKRZhueJsoMR/XyJQJgIPxB/ED+IH6iDeKDEZUciUDehgHEABi3soV", "FgAwBhMAZgQ/IfpA/kgf1t6WAEABiYMn1", "0IFCiAgf66WAEABhzEi0", "a4Xcg/TIgwf2AEABhXNpT",
  "BGBxgewSGUjXDM84krpBiP/+RaBikG8VIMRlTyLQNhWGGAkABiYNqV", "G5geYGYCD8QfxA/iB+og3igxGVHIvAmGAkABh3soU", "BMDTAzAQfiD+IH9ED+nwGAAKTIZoAABh3soV", "amBpgZgQ/IfpA/kgf0qZoAABhYMn0",
  "04BB+Q/ZSG9g/AAAk4IwPzBvoAABg5Hmz", "GqAg/IfkN7B/IowPzBuAXHmy", "KwDKwDIf+Cwbg/RuYPyF9g/Yb4vU8EPHcsDRkWpnV", "FQGVAYQP0g+DYH+iDe4H4gvsG/C9TwQ88sDRjzmm1",
  "BYGWBkP1BjcH6NzB+Qv2wfsN8XqeCHlgDRjXHm1", "0wkgABIhEH4g/iB/RA/rwQ8kABiZspU", "GEkAAJMIg/EH8QP6IH9QfOWwABSfeCEgABiZspV", "bJAACVCYEPyH6QP5IH9K+CEgABh4Mn0",
  "BrEkAAJcIg/EH4QP4IH9CEgABhWDpT", "0wEUhuQ3kG4AAIjgMg3kH4AAeLAMgABg3omS", "DZLB/YPyQXYH8gABgyDlR", "BpD8h+IP4Qf0AWDnw",
  "DSG5DcQbiDcQfkQKAVImP", "BpC+wbmDdheAVhku", "GkL7BuMD9heATBjt", "FgYDQGVAcQUBA/kG4YD9xwyVKajkKqfwRHBpTljV"]

private def bank3 : Array String := #[
  "CMBmGqBWB+Ag/sH+jA/MG7jhgvcw4BHBlWpl1", "Bpwch2BxgbFmHTAeQbwbhgvcw4BHBk5Qp0", "GxBbAcwd0gmYZgvcw4BHBkYKpT", "CMA4oDJOCiODWGeCQbrA/TA5gfmDcRxGC9zDgkBlVnp1",
  "NLgPCA7B+ED8QfiC+wbzA/MG7C9xGC9zDgkBk1hk0", "JgyoDW18SqACk2D8IH4g3EH4gvsG8wPzBuwvkMIwXuY8HkBl1hk1", "TAe+FED94JBuAAAURWB+sHMD8wb6BGC9zDgkBk6Hp1", "aWBiFED+QkG+qwP3DmB+YNxGC9zDgkBkYnp0",
  "Bohlg/CB+INxB+IL7BvSzA/YXmC9zDgkBjzBjz", "G/BYd7B4WD+wfi9zDgkBjVGoS", "Dfgo08CB+ED9PBzDgkBiXDnx", "NswsH9g3sG7gkBhSDlQ",
  "Bd5gZgRHwfApbfAAHBi4qpV", "NcJgODODAACCIID/wsMB/bfAAHBiZrm0", "BtFgoahgABDFIH4gsD/fAAHBh1lmz", "DgOAAABOSg4mOlZVgQIYgfiEsD9Qx4A8HBi3mo1",
  "CwsGxMdK0VYE0VDUMAAIMKQPxDVgfqGPAAHBiYrm1", "BoAACeOYGYE2JjpWirAnj8HwGPAAHBh5qpU", "NJdg2CCAIPAAHBhWqpT", "NSgDAwMgHBgyDlS",
  "UBgYYHORQAQMEiQfxIdMpqd4NaBYidMpq4GtAmD9T1PAABiaSp1", "BtAYHORQAQUEiQfxIdMpqd4NeBYidMpq4GvAmD9T1PAABiZPp0", "RgcYHYP7B+YGDhYP1FErEwAkBjyDlV", "BEEQAAAFEYROlZVgQkGD4nSuqwISDCA/2IG+wP1gbqKFPAABiTmo1",
  "N1hIoAIWDB8qgAhYMQP5Bvlg/kgAbUDMD8wbqFPAABh5ppU", "GwkUAENBg+VQAQ0GIH8g3SwfyQANuBmB+YN1PAABhYppT", "BoQPxB+IN+BBfYN5gfsL/AABg1hky", "SIdM6Kd4N2BsH9g/tgMwMJkk1THBuwNg/cFa3AABJjSDlV",
  "b4QmUAEBgYPnUAEBgYgfyDewfzA/MG4rWIAABiZJp0", "FwJTbEx0r4qwKTCZQAQKBg+dQAQKBiB/IN5xMdK4qwJY2D+YH5g3UE4IAABiZJp1", "2EjpWVYEDgYPkdK6rAgcDED9WQb2D+UAAEiGYH5g3E4IAABh5npU", "DQAAAFJhMoAIJAwfOoAIJAxA/kG84mOlcVYEmGwfzQANDAZgfmDdw4IAABh4pp1"]

private def bank4 : Array String := #[
  "GqwkdKyrAgsDB8jpXVYEFgYgfyDeR0rVgNFAbB/KAACVDMD8wbuSkwAkBi2npU", "NigAaOAhA/EH4g3bEx0rirAlwiC+wbzA/YXykwAkBiVhkz", "GiKED8QfiDdp0rVgNJARBfYN/FmB+wvkwAkBhzBjy", "GwMdKyrAhEDB5jpXVYEIgQQH4ABpYCmA/kBgzljR",
  "sGA9g2CUDgsH9g/CDQiRQDgBi4qpV", "GpAUGUGAAEKgUESKA8HBi1lm0", "YBgYB5gZgXwKWL4A8HBjWqpV", "BgMGA3DYNgtCBQR4A8HBi1GpV",
  "24Bgxg4kABDYGkH9hrGD8R4A8HBiZro0", "G6BhmHEgAIdA0g/4jB/4A8HBh1moz", "aiAYGFg/8HBhSDlS", "Bgxg7B/YPzAwsH9g/UUKOA0BJjSDlV",
  "kJDQgfiD8QbiC+wbzA/YXqKNADgBiTBj1", "DYSKACAoDB8qgAgKAxA/kG+WD+SABr4DOQoAIqDMD8wbqNADgBh5ppU", "BsJFABAcBg+VQAQHAYgfyDdLB/JAA2EBmB+YN9ADgBhUlpT", "NwIH4g/EG62igAjIIgvsG7KYN2F7gBg1hky",
  "JYD2DXKMUAEpBQDBQDLARsogAJT4ehyQgBABiykpV", "Nz4+OIH+hIN5kOlbVO8GzgKwP05gfmDdyQgBABiYnp0", "GhChQAQPAYPpUAEDwGIH8g3oQAAUlYH9EADaQFQmB+YN5HLABABiZpqV", "1QVCB+IPxBvYPxBfMD8wbsL3LABABh1hk0",
  "GxIdK2qd4NtAQgfiD8Qb2D8QX2DcoJgfsL7ABABhTBjz", "YDsLvMIf1hmPzGghABBLRj4uqV", "4IMDDA4kABBcB2QftiiAAmi2MQAEuGMH5jQwAIHBi6Lo1", "GqEMGMHEgAIMgMg/bFEABPFsYgAJCDGD/QwAIHBiWro0",
  "JMYMYMAAINgIg/AAATIQAACkgAASMHRdFAAHBi5rm1", "NjDMOJAAQdAZB+2KIACbC2JEABRFsYgAJKDGD9dFAAHBiWro0", "NiRAAUmMMw4kABB8BkH7YogAJ0LYkQAFMWxiAAk4MYP7NFAAHBiWro1", "DVYwzDAACEICIPwAAE+ElAAAlIMYP9FAAHBh4rm0",
  "PA4YMYOkSgAhGAyD9dIooAJiCukYoAJWDGD8xpJwFgBi4mqV", "DVziigAmYK5RigAloMIlABCUBg+NQAQlAYgfyDewfxQAN/AWxiAAloMwPzBvpJwFgBiVpo0", "FDHTIVYEbgZmOmQqwI3AyQANAgGJjpkKsCNwMDHTIqwITgMHmOmVVgQnAQQH6zNOmUVYEvBTAfuqwFgBiTljU", "ohQoAIUgMH0qACFIDED+Qb0IAAKIrA/ogAaDAMqYAAFJmB+YNzNBAFgBiZpqV"]

private def bank5 : Array String := #[
  "G2D9XUIH4g/EG4gvsG8wPzBuwv0U4XQP3oBk1hk0", "F0aRQAUlc2ooAJ2CuTYoAJFAwaUAELQGD21ABC0BEH4g3sH7UADQ4BAAAkUDMD8wb+0U4WQv3oBlVpm1", "oY6ZCrAj8DMx0yFWBH4GSABokAxMdMhVgR+BgY6ZFWBC8Bg8x0yqsCF4CCA/MdMgVgR+BWY6ZCrAj8CmA/fQVRP3oBkTljV", "LB/rYiIACqIQPxB+IN1RBfYN5gfmDdhf7RThfH3oBk1hk1",
  "G2D9sSIAChCED8QfiDclEF9g3MWYH7C/RThfH3oBkTBj0", "a2KIACYwJgYDC2D+wb2DdThfH3oBjyDlT", "BrYxAASeBLALAeFSB+AACI4DMD+YH7hfH3oBjTEiy", "2BAAQ5AYPoACHICIPxBvYPwADSYBJBRgfmDdfH3oBi2plx",
  "3sFEH4g3EG8QP5fH3oBi3snQ", "aIPxBuINwgf33oBh2snP", "0QfiDcQXiC8IH/3oBh0EmO", "HwZgfhYWEwXgMGnZ5RZ4ABiyko1",
  "G24MZhjBhA/CB+4WF5RZ4ABiXDoU", "3MDMAEB+8jVSGDsWoAGnwCxhgYYD9RZ4ABh1mmz", "BsMGUHIPxB+IP6gjB/Z4ABhXLny", "bmBmBZjA/GB/4ABgzEix",
  "EwAGAGAYAYMB0nQACMsUwMaOP8KAHBjaPp1", "BtgAwBgMAZQZWGOP8KAHBi3up0", "bBgYYGAACOMg/KYh0req7wcIMYP/8KAHBiWrnz", "NzAzAk8KAHBhzEiy",
  "QYBwYB0YGYdFAAEWEIH4QP7CcMMUeDgBjXGo1", "2GA4YDsJgygzB+YNzBuGA/MMUeDgBi3DoU", "BBgHBgHGB2HFAAEeFIH6QPzgoRMAAKS4YYYIDgBjXGo1", "BsYHGBuhQACIgnBIP5BvINyQH8YYYIDgBi3MoU",
  "wDAwDDAzDhEwAApMUAARMEIH4QPzDsKETAACmLhhigDgBi4Oo1", "aBgGBgGGBmGrGGAAIqCIPxB+YdhEphigDgBiYuoU", "aGBhgYAAIuCAABLhkH5TEOlb1XeDggSmOlbyK4JcJg/MUA8HBiZLnz", "G4GYGYAwUlQACMg5xceeM8FAHBjaPpV",
  "G9BsGwGAwIReM8FAHBi3jpU", "gwMMDAABHQQAAJKDIPymIdK3qu8HHAgAAFJjB+rxigAHBi5Ln1", "1QzAzAVgAAEyHxigAHBiTEi0", "G7BsAAAEpBMAQH7yNVIYOWBZQwH5igAHBh1mmz"]

private def bank6 : Array String := #[
  "BphmGAACIwNiyD8piHSt6rvBzQMYP3Bg1lny", "EGBhgZYHIPymIdL5qu8HPAoxGD9w4JFgBiaPp1", "bBgYYHIPymIdL5qu8HRAoxGD9w4JFgBiXup0", "NYLAywMQfyDdYH9AwPzBu4JFgBh1pnz",
  "NzAzAIpFgBhTEiy", "YAGAMBgDiB/IN1gfjA/MG4hx7AoABi1npV", "DDAMAwMA4gfyDfVgfoMD8wbiPLAoABiXnpV", "0gFAMFAOwMEI0I/LAoABh2kp0",
  "bsGwGAID95GqkMHdAkBgP7AoABhVmmz", "NCB+IPxBuykL7BuMD9heoABgzBjy", "D4Ng2BwMDTadMiqwJTED8piHTKarvBwICsD/yhxAFgBi5Fp1", "KBoNzAzAIvKJAFgBiTEi1",
  "BpAwYwYAAI7AyD8piHSt6rvBwoCw06VvVwNugEwfqJAFgBh2rn0", "NcNw4gfyDeRAAEiFYH8kADb4BGB+YN5AFgBhUlpT", "OgWDWDiB/IN5EAASYVgfyQANwgHBgfmDfwwJDgBiaJpV", "eDYNgMAQH7yNVIYOLAdDAf2eGAIABiVmm1",
  "boY4B44BxA/kG8iAAJcKwP5IAG5QCMD8wb+GAIABh0lpU", "0GAwYDEH8g3WB+MD8wbmAIABhVnnz", "IKBgxg4gfyDeYgACcrA/hgfmDex6wCDgBi3np1", "aoLBrBxA/kG8iAAJKCsD+SABusAjA/MG/tADgBh0lpU",
  "EgEAMAwMA4gfyDeYgACeKwP8GB+YN7HnBoABiXnp1", "BohIchxA/kG8iAAJSCsD+SABu8AjA/MG/nBoABh0lpU", "gEMWAPFgDiB/IN5EAASsFYH8kADeIBGB+YNxHnA0ABiUlpV", "wYwYAAIogIAABRGQflMQ6VvVd4ObAdjB+I8oAABh5rn1",
  "bsGwamAID95GqkMHOgLKGA/8oAABhVmm0", "NCB+IPxFEG8ikL7BuMD9heoAABgzBjz", "DQgfiD8YUQbtQAN8gEhfYN6hRgfmDdheAVhky", "GsgrgIP4QbiDeIH8AYMnR",
  "bQIP4QbiDcIH8AXsnQ", "IWIWxIP3kjJTHBv8AuD4yQwN/gEwf2oOiMww6QBlaRpV", "aIWIMSD95IyUxwaAgC4PjJDA0BAEwf2oOiMww6QBlYupU", "fAvAEH4AABSSH8g3iQ6VtU7waBgCsD/BgfmDeRbmiMww6QBlZHo1"]

private def bank7 : Array String := #[
  "b8FwKiD8h+IN3gGB+YN7c5RcGBABkVpn0", "BrwVhBA/c5RcGBABjzEiz", "aIPyH8g3iQ6VtU7waEgCsD9BgfmDdRcGBABi3noy", "ShBQBpBQBpIP4kOmU1O8GhYA3BE6ZTVwNCwBMH9qe7lGwBABk5Gp1",
  "18CJ0yVgNDQBmgggfqe7lGwBABkTEi0", "BCBCAAAAUkIH5wSD+IG6wN1FDuXQBABjzmo1", "IgiAAAAoiIPyH8g3iQ6VtU7waIgCsD/RgfmDdRQ7lGwBABkXno1", "Buog/IfyDeRAAEmFYH8kADRMAVwBgfmDdQ7lGwBABj5ppU",
  "NEH5D+QbyIAAlQrA/kgAaKgC0AwPzBu7lGwBABjYppT", "aIN+UhvsD8heMD8wbsL1GwBABiVhky", "Bog3eQ6VtU7waMgCQ32B+Qv0BgfsLxABgzBjx", "BYDGwx7B3AxSMlQARlizzlADgBi6RpV",
  "04M8z0MBAzzlADgBiYspU", "GsFAYZhwg/YyMH7lADgBh1nnz", "3w+g8MkB/sD/YH7gBg1Goy", "bAsKMDjA2wCH9YZj8SwBQBLRi3sqV",
  "0YIkDJAyH4wEN5h/jewBQBLRiWrn0", "RgD7AsDCUDEH8IN4gf1QJIHgABh3soV", "aMEcCog/GB4IwfyA4AHBh4Ln0", "GEoAAAFJdAUAApIAABTEQfmEhGD8QAAHBhaLn1",
  "DTCUFSUQfmEhGD8QAAHBhXLn0", "DhxsA3CbSDEVfGl4AlIMzjiSukGI3/yEwMED8g3CpBiFU8hMDYRlg/wE4GBj4PqV", "FYBhscA2A/MH5g3DAfmWAAVgBiWDnV", "aeBwxbAYQPxB/CDcIH9WAAVgBh3MoU",
  "HwcMEwGED8Qfwg3CB/ToCgAFJ9oAFgBh3MoV", "G/BwwTAcg/IfxDeQf0roAFgBhYMnU", "FCyJFSsMIhAzLIkVKwwiECED8siRULDCIQMg/iBussiRUrDCIQMkADTkAUwH9gfQQIBi0lpV", "MlMpIqcCGFZ3YH4g3IbtQANOwBIX2DcYH5g3YXiOAPAIBiVhk1",
  "NLgE4AQfkPxBvYPxgfmDdwAIABhVnn0", "GgKgCD8h/IN6BAAFJWB+gwPzBuIwAoABh3nqV", "BJ8y0JFXoQwqQzfTEAAVIdgfiDfSG7UADUEASF9g3GB+YN2F4pAAABhVhk1", "3YH4g31Ib0pC9xRgfsL5AAABgzBj0"]

private def bank8 : Array String := #[
  "1IgQpIqgQwkUCSA/2B/sD93tAABh1Goz", "beEcKED8YH4wP9AABgzEiy", "Cw7MMwykGZxxJXODEb/5A0BggfhA/INwpwYhVPIGgIGAdYa8NABiaQp1", "2w7MMwykGZxxJXODEb/5A8BggfhA/INwpwYhVPIHgNYa8NABiYFp0",
  "WYdmAYAABSTYAQf2INxBvED+hLDQNABiZsoV", "DTwFfD0AwfmDcwbhgP7DQNABh2DnU", "DbY7YDPAEH9iDcQbhA/rQNABhXMoT", "Cw7MMw0YDpB/IPxg5JHDWgABiXFp1",
  "WYekYB9gEP7IbkN0gf0AAAmjI4WAABh5snV", "G2xkwH8Ag/sQbiDcIH9OgUAAni4WAABhXMoU", "G2xkwH8BD+yG5DeQf0S2AABg4MnT", "8DwbAYZSDM44krpBiN/8g+AwQPwgfkG4VIMQqnkHwGwjLA8NABiYNqV",
  "02ANgDApBmccSVvgxG/+QhAeBB+INxBvED8g3CgxCqOQhAbA8NABh3MoU", "BmBFAcUB2cwBA/GB+MD8xwAEABhzEi1", "9A9AAAAKI+GmD8wbmDcMB+ZYANABh2DnV", "Bp4B4DGpAg/hBuINwgf1YANABhXsoU",
  "GvwfAxmIP4QbiDcIH9OgKAAUlwAEABhXsoU", "OwOwDBQ3QFAAKSIP4QbiDeIH9OgKAAUR9YGgABh3MoV", "b2B2AYUapD+IbkN0gf1rYGgABhYMnU", "+D4GAAACkugKAAUxEH8INxBuED+nQFAAKEPpAAABhXsoV",
  "Dfg+BhUlIfxDchvIP6ZZAAABg3snU", "DbwnFywsH9g/AAAkkCAZKoz", "GwhJxYP7B+sKAWqoy", "anCNgoAAQ3AbB/YN7BuASDlR",
  "aIP0gfkN+QUheQvkG8g/AAHXQCAXImQ", "0h+Q3sH4ABruAIwPzBuAWplv", "BcBcAsAsCsDIUZjiSts2I9/j5WB/IqjMdx+lQO+kBn2qp1", "IAIC4C4DwWEwbJYzHcfpUDvhHBn2jp1",
  "a4KwCsBMBID8pHqSGD8YMB/YzHcfpUDvhHBnZGn0", "BrwFgFgEwDID8zHcfpUDvhHBm1lmz", "DVwFwLCIH5SPUkMHsKwP3cfpUDvhHBlzFny", "BYBwHMCDAkg/zwRwf2efz2scqP8JLRn4Pp1"]

private def bank9 : Array String := #[
  "0OA0mAYMSQf+COD9z3hQBLRjYNpU", "4OGYGYAwQiYAAUkkB+Uj1JDB4gteY6VlVgSxDAfiOe8oAHBjZmn1", "NcMwMwFRgBAflMQ6VtUu8HmCAABIhDAfue8oAHBi5Lm0", "DaNg2AwiB+Uj1JDB6gteY6VlVgSYVgf+8oAHBiWmnz",
  "3YNgMEgflMQ6VtUu8HuDSrA/8oAHBh3rmy", "obBsDzpWKwHyCYJA/KYh0rapd4PkHFgf+O9YIABi6Lm1", "BqhsGwPOlYrAfYJgkD8piHStql3g+wVgf+O9YIABi1lm0", "GvkoAH6DmBmACA/edKxWA/QYgbtgP1gbu9YIABiTmnz",
  "BoQPxB+IN+CF9g3GB+wv9YIABh1hky", "JBI6VisB4QJYBYBMAyA/EOG8oDgBjVlm1", "Br5qAB4wK4C4FhED8pHqSGDxgVgfuG8oDgBizFn0", "UHzUADygdg2AwiB+Uj1JDB5QMpteY6V5VYFJWB/o4b2gABi2mn1",
  "bI6VisB5wOwbAYJA/KYh0rapd4POBVWB+4b2gABiXrm0", "DQgfiD96ABs+AIg3a8x0rKrAkwkL7BuMD9heb2gABh1hkz", "aED8Qf0og3adK1YDaEASF9g3UUYH7C/2gABhTBjy", "GuFwRA/hBuIN4gf2gABg4MnR",
  "G0aAQP4QbiDcIH8AWEnQ", "HwTBkwWERCAgpNvAEHBj5xpV", "bsBhQ0GYNBhA/KYh0rapd4PmBWB+opNvAEHBj1lm0", "Ch0rFYD6gdQDA4BB+9qgAfUCQ/Ib2D8wb+opNpAqQBkVpm1",
  "FgUFg/EG70ADa0ASG+kL7BuMD9hf6ik28CQBj1hk1", "bqAUAg3UCG7TpWrAbXgCQvsG+owP2F6ik28CQBjTBj0", "GzBkwWERWDCk28CQBi4lpT", "NojCmIdK4qXeD+gbB+UkVJDB/QM28CQBiXqoy",
  "FAwAAASkoNIH5SPUkMH/AywP9GOdYQNEHBk3Gn1", "2oIYCGARAfmOdYQNEHBkVlm0", "osAAAJYqGoaQPykepIYPDAWvMdKwqsCkrA/0Y51vAEHBkWmn1", "NsGvMdKyqwJEKhqGED8piHStql3g8UBVWB+Y51vAEHBj3rm0",
  "BYHBYBwTeY6VlVgSYZkAASYZTwAAKS4ZolvAEHBkYsp1", "DaUAAEqGk15jpXVWBKhyTzHSsqsCVDIgACVCZolvAEHBj4qpU", "mBiYLCm8x0rKrAlwyngAAUmZAAEuGU8AACmLhnlvAEHBj5Rp1", "DZgYmCwpPMdKyqwJCCrIgACQgkpnlvAEHBjZxpU"]

private def bank10 : Array String := #[
  "D6KAB54CUBQWD8QbkN3AhfYNxgfsLxDPLCo4ekBk1hk1", "DRgGAAACSghA/kH7zpWKwHogKQNywH6wNzPLCo4ekBkTmn0", "CgKCwfiDd6ABuSAJDdrzHSsKrApJC+wbjA/YXiM8sOgekBkVhk1", "GlAUFg/EG6pDdp0rVgNywBIX2DclGB+wvM8sOgekBjzBj0",
  "DYAACVgzXmOlZVYErBwpiHSuKl3g9cBsH9g/KSKkhg9cB8sOgekBjZKoz", "20WQpiHSuKl3g9kBsH9g/KSKkhg9kBsOgekBi2qoy", "1CkepIYPbAUKYh0rapd4PbAQAAg0DYN7BuOgekBiSDlR", "aED+QfyDd4UheQvkG8g/AAHHYA+kBhXImQ",
  "cGPwMMYMIH4QP3Cwk9AxugABiZupV", "GsDB3QFByD8QfiD+CAAfCA1BGD9QxugABiXLoU", "Ddg2AwiB+9AAPjASPUIYOQQBegAbsgDmUGsD8xugABh2mnz", "2wcBB/CDeIH9ugABhYMnS",
  "DcwM7wAACDCMD8YH+gABgzEix", "Iw/Aw6UAAIyED8IH7hYUginAABiaOpV", "2MPwpQAAiiED8IH7hYUginAABiXNpU", "bYFB9AUGYPzBuYNwwH4inAABh3Doz",
  "Cw1gsOcaAARIYgfxA/8DgnTjkAAnMghyAABiaRp1", "2w1glAACLCkD9IH/gcFGWAACaMghyAABiXNpU", "bEgAEaHwbGFgAI0Mg/kG8g3JAfwhyAABh3Moz", "CHh4ZgbGYHED96AAfqAkeoQwcpgC9AA3rAFYH7hlCaAABizFn1",
  "BdjB2BQe7AsEwThiiaAABi4vp1", "DRg9gGDAAATxjAACJgiD8QfrBMEAAAnQuSCaAABiZuo1", "0w/Aw4ywAATIZQAAioIQPwgfuFhRlgAAnwyCaAABh4upU", "DTD8DDZYwAAi4Ig/EH7hYQiiaAABhZOoz",
  "BoAAIyC4NhIACMgiD+EG4g3iB/aAABg4snS", "G2LQIP4QbiDcIH8AWsnR", "BgUGhQYwJ0Fw4YIeNEHBj6NpV", "BpgUGgwJ0Fw4YIeNEHBj3NpU",
  "G4OB6A4GCA/KR6oQwgsCYIeNEHBjVGnz", "2MDIwAgfgAB4kAoIeNEHBi1lmy", "DCFA2lgR6mkMJSKBiD8wggAHiwC2CQAEpjB+I4NozQEHBkWroV", "aYRQZSPUQhhJEoMh+YAAB40AgAASRjB+4NozQEHBj4Lm0"]

private def bank11 : Array String := #[
  "GEAAAUkpHqIQwliQ/MAAA8eAQAAJYxg/c0kRg4ABjYrm1", "BrE0sCPU0hhIhVEH7EEAA8iAWwSAAkQxg/0kRg4ABi3LoU", "BibASAApLSwI9TSGEmFzYwNgAKSAAAUxEH7EEAA8mAWwSAAkwmD8TSVA4ABi1koV", "DWJUlKR6iEMJUJD9gAAPKgEAACVDGD/SVA4ABiXLm0",
  "1GlgR6mkMJcKFI9RCGEuEEB+Uj1QhhDYGVA4ABh1Gnz", "NmwSAAkIMIoQPwAAh0C4ABgzEiy", "8EwYeCD/iCAAebAMhGD9yXmBoABi3LoV", "lAbAJAAVmUDQQH70AA86AQAAJIuS8QAABiZGn1",
  "jA+BiMD4Li1yQQAABh6Sp1", "2YAgyYAgiKQQAABhZFp0", "2IiMeCRAAEmEQAABg3qpT", "YKEXAGYRcAfgMFhSAABOfOKA0ABiXjqV",
  "aoAAAJoxgZGBYMgP3oAB6cAuKA0ABhzFn0", "BioDDjDIf8AAB6kAvgUx0raargniYP/OOCwABiXrm1", "6C0AAAojMBA/AACB4D5wwAABhzEi1", "DWAAAE2FoNhoNIH70AA9aAQAAJKDqsD9wwAABhWmn0",
  "NqWx4JEAAScEwAABg4KpT", "CgoAAAJ8MYGRgYyA/egAHsQCpoA0ABhzFn1", "YGAAACYgqGoYID96AAezAIAAErB0MB+pYB4ABh3Gn1", "BgYAAAJmC6IkAArOggP3oAB7UAgAAS0FUMB+pYHgABh4Gn1",
  "YYAAATUF0RIABVHVUgfvQAD24BAAAl4OqwP1LAAABhWmn1", "2AAATYQAAE3BmwJAATYceCRAAEggbAAABg5qpU", "BtSyLJISIAAkMCAWqpT", "NTIChUyAAAEegbB+ASDlS",
  "YWCSSB+UkFQhhCMBU4og5o4HBkVqoV", "NkQ6VwUO8HwQCIN7B+Q3IX2Ddhe4og5o4HBjzBj0", "GFAQfkP5BvYP5NUAD4YBGB+YN3HFUQA4HBj2npV", "BhYOWDkH8JLapQAUR2TVAA+KAaMH7jiyBo4HBj6NpV",
  "1hYOWDEH+sEAA+OAaMH7iyBo4HBjVnoU", "G8RgZGA9qgAfJALID96AAfJAKyBo4HBizFnz", "vApg1MAyBB+IP4QbhA/oQESyAa4HBkXMo1", "mDswOrB+AACJoDYP7BuYCWWjw4HBkSDlV"]

private def bank12 : Array String := #[
  "GwEGB4YB6Q/IfxDdIH9KiAi8YjnngBk4snV", "PAhg9xgMh+Q/iG8g/rUQERgjnngBkXsnV", "4RgZGBlkxAAE2HRAxgjnngBj6Fp1", "bRMCTAkkxAAE6ExgjnngBjSkp0",
  "alRyy2lABDsBCB+AAEOwEYH5gjnngBizEiz", "0QfvaoAH2QCQ/Ib2D8AAPsgFbSgAh6AjA/MG4jnngBiVpmy", "BwcHyUAD7YBjAyMBkB+9AAPtgFRRYRwRFgBkTFn1", "4DgjAjAxIH8EAA+6AWnSuCuBpTACoosJdjFgBkVloV",
  "0DQTkUAEAYBtVggfgABAGAVFFhHDFgBjzEi1", "Fm8xDplRTXeEiEtHmIdMpqa7wkQ2D9CteYh0rgprvCRDsD9CweYh0raprvCRCAACMIDYP1FFhFB8ABjyDlV", "INXOkulABVGDV0nLpQAVREG7YBIACqOkN1SF9g3GB+wvUUWEc8ABjTBj1", "Bog/fJQAPygEh/IN2ySAAlQ2D+SABpbADORQAQEgEYH5g3UWEc8ABi5ppU",
  "Bog/fJQAPzgEh/IN2ySAAlw2D+SABpdACMD8wb2Ec8ABiUlpT", "GiDdsEgAJCC9AA0vgBIbiKQvsG7QowPzBuwvEc8ABh1hky", "Bog/CB+Q/Ib1gpC8hfIN5B+AAOyQBc8ABhXImR", "NegAH7QCQ/Ib2D8AA0xgBIgUYH5g38ABg2plw",
  "0Qf7wLINwADTKAEMB+ATljP", "GkPyG5C8heINxB/ngKAVImO", "BpDewfmkAowPzBuAUllt", "DSF5CchOILxBuARAkM",
  "RgRgT8AmB8CjgQgh6VZpUOXBn2KnV", "Cjg1YAWAuDcUcCEEMxZpUOXBnSklV", "BoDAGJgGQ/AwDJAflgZDekG8g/GDcCEEMxZpUOXBm5opU", "DQMAxYDIfgwGkD84MhvCDcQfiEEMxZpUOXBmUEpT",
  "aLAZD8huWBpA3IXhA/EF4g3EEMxZpUOXBlxAkS", "aBxQGWAsFwUFBiD8QbiDcIH8xKQoYyh0sQQzFmn0iBmaKp1", "aaBxQGWAsFwUCD8QbiDcIH8xKQoYzh0sQQzFmn0iBmWKp0", "NVgBYAQfigaID8QbiC8QXhA/sQQzFmn0iBl0ElT",
  "dgGsHAwBgMAfhQTWOQp4wwRB/BA/tNLEEMQVmmSXBnXEqV", "0wgGAN8BEB+sHIP9LEEMQVmmSXBm2InU", "GIDANEAh+DAaQP6AgAFJIbiDcQf0AIATxE0sQQzFmmSXBm1IqV", "BpwYg/YgCH5DdVIG5C8AABMhEF4g30sQQzFmmSXBmRAkU"]

private def bank13 : Array String := #[
  "auAOBUGgjKAABIQQAGWDZhoABh3ElT", "arACwGghiiDcYH5hoABhTEiy", "3CH9YZoABg3uoR", "NsCG9oABg2rnw",
  "bBsEGBkdghg/MH9gAMGBUsEArwHBjYklV", "bZgGZgHYSE1jkKeMKBEH9ED+GDskcFOABi5upU", "bbAZsB8SE1jkKeMOBEH8ED+kcFOABiXEpT", "GmB4AQPwQH6wcg/cFOABh2InS",
  "GwbBAYB9AYdHYOaxDBiwKhgcBAWBi5MnV", "bDgGVwBpgVgODYAg/iB/ESkKGMaBkkcBAWBi5qo0", "bFAawXBQ8Ag/CB/ESkKGMeBkcBAWBiYKoz", "FmB4Eg/GDyB/MQACRCQ3LA5BvIP6TQIATmw6Rw0ABi6Ip1",
  "DbYSAQfmGED+YgAEmEhucGINxB+6Rw0ABiUEp0", "aYZwYg/EG4AAEqEIG5C/UQXiDeRw0ABhxAkT", "0oOgoEOXIHNYhgy4Fw0ABhYMnS", "BtwZBoJoAAMyB0ABg0ElR",
  "BcGHAYcBpuBhBA/CB+YeCjTA8BnBjaOp1", "bcGHAYcBuBhBA/CB+YeCjTA8BnBjXup0", "N8AoDCgOYHAQbiDfTA8BnBi2KnT", "GGAfDAHEwBgYBgYB+DGAAAnLmsQwYCAybppgAWBjWFnV",
  "DfBMCsBwmEAAmjED+YlIUMYGA7ppgAWBi4qp0", "CAAABSYRMAAKSsFwUTCAATxEH4QP5iUhQxgoDppgAWBiaKp1", "GiCqwXBRMIABMhEH4QP5iUhQxg4DppgAWBiYKp0", "BtYFYAg/ZQQH4g3CB/pgAWBh0ElT",
  "bWBWAAACJg+HgED8YH5gAWBhTEiy", "UwDUwDmDngOAIFBjnAsKKBj5Kp1", "BsYAexgB4MAYwOFgGB7YYGoYc4AgKBjaSp1", "G4MAeDAGDAd8EwLAYc4AgKBi5qpU",
  "NwwDwwDDA4ILBwc4AgKBiVFpT", "GhgYYHcCY4AgKBhyklS", "DMChgDoYAwwOmCksAAR8HOQCAEpUaaYBuABjaFpV", "G7BRgHRgGMHWGcgEAJI6aYBuABizFpU"]

private def bank14 : Array String := #[
  "FJYAAiMDOWAAIjAvlgACIwIQP5AIASxVVAOABiVlpV", "ygPKA4YDhgO6w2QCAEiFRxVAOABizFpV", "DQwMMDnA1mDAAAJMIADHwFxVAOABiZklU", "0YMYOoLBAAAJUIADIQFVAOABh3ElT",
  "bdgAAisDIP5g5RgfuABgzEiy", "GmcSVvjJH/jJQGYO2GMQfwg3EG4QP5QMUsADDXBjZEp1", "GmmcSVvjJH/jJwElANPMAh/MCQP6YFEKaR0rfHjvCWgqeAAKBh5Po0", "GkPzDyB/IQACWNIN5B/IBACXg+AAKBhYopT",
  "EYEYE+A+BMHwKeACgKBiWKnV", "KSsCsC4NxRQAAKBhyklV", "GgAAJ4wiwAAniQ/MPIH8hAAJUJDekG8g/kAgBIoFQAAKBhZopU", "DSUh+xhA/kIABLhIbwg3EH8gEAJHAqBg4IpT",
  "CPAPALAuDoDgYlGPADgBiWKqV", "BsrAKwE4Ccg/AAATRAAZqAmPADgBh5ElU", "NRARAEH+QQgP5CAASUEQbyDeQCAEmgfADgBhVIpT", "QwGywBssAZD9iIH8hAAJOCQ3AAATkQbiD+QCAEngfABjgBh6IpV",
  "GwwGywBkP2IgfyEAAlIJDcAABNEQbiD+QCAEogfABjgBh4IpU", "BWBWAUGnmAQ/sJB/TAU0jpW+Ed4QdAVHWADgBiZPoV", "YYhEYAAVnSH8QP5CAAS0EhuAAAmQiDcQfyAQAlUCoYADgBh3IpV", "NAAATYVYBWAnA1wAABMQQAGAQCYADgBhZklU",
  "2lXAXAqBDFAAYDALgBg3ElT", "FgoYYB4YB3dkDmsQwYFAMg4AABhZsnV", "2sCsCcBO4BB+AAAm4IADA4Bk4AABhZElU", "CGA7LAMh+wED+QgAEjgSG4AABSRBuIP5AIAS+B8UAWABh4IpV",
  "FEawKwJwNuDAAAE7BAAYLAPggAABhaElV", "DdbguCoNBAAAE9BAAYNAIgAABg3ElU", "GiD+sCsAAAEVwHQpfFGB+ATEiz", "NIfkPyG7woQNyF44KILxBuARAkS",
  "3YAAAhmA2BDdsFjB+AYLnx", "G+GoLwQ3jB+AVlnw", "DWH8QvGB+AWplv", "EgmDMsJDRQ0DSYdPYc4WBlaNpV"]

private def bank15 : Array String := #[
  "GpBMGZYIoaDjeEDwWBjWrpU", "BswXdwKKRzWdDB+KQPxgf+EDwWBiTEiz", "BshyGgAAeQ1AGA/EDwWBh2Gmy", "aCACA4CD/wWBhWKnR",
  "DNwA5gwYA5gODuBRSOazoYPoUgfjA/MGrMCgWBjTEi1", "DZgdA24DMDCwNM4krhFSP/GJQCYeGrMCgWBi4jp0", "BgagGBqBgQ/Ib5Y3kNW4EA0kNkWrn1", "+Bw1A0AAAoiAAHmCCA/qAMB/IauQAWBi2Gm1",
  "G4MAYMB5gfBrsAAAIsMwOaxDBisA6uQAWBiZMnU", "Bv4Fg4RIABGhEH8QP4iUhQxi0A6uQAWBiYKoz", "Ng2CYLvwrDwkMCgWBi3FpV", "zAzAvg+DeAAAREGYHNYhgxiAfCSQAWBiZMnV",
  "N/AAAATxfAwABPGwcIkAAiYIg/iB/ESkKGMZgGSQAWBh5qo0", "NBAJeKIkAAioIg/CB/ESkKGMagGSQAWBh3qoz", "DYIAgIAABFwbBzWIYMbgGQAWBhWsnS", "DRB+IP5FiB+INwgf2Bg0ElR",
  "HFWAeMCD+CB/UUaunLcOBABkYvpV", "bMEED+7lFI5rOhg84EYH66cvwBABjTEi0", "Fgig7wyw0McunLcGAKBkXup1", "TBeAMBgwHAAAFEc0ABkEAuXTliAABjaElV",
  "bYQgGBhgdqgADIYBXTliAABiyklU", "Nvg+BQIfojmsQwZFALliAABh4snT", "Bog/EH6iki1h0MI8JDciQbyD+IEAI8NiAABhXIoy", "HgLsAa7AGwxMQACUiD+CB/TKRzWDoYSkws5QWABi5Rp1",
  "+DTAPTANhiQgAEkSH9IP6RSOawdDCSOmBhQWABiZxpV", "NjAjAAAAljeBeAILAYUCgKBiWKnU", "UKAAAkQhAEBBAAABSXNYhgyeAbBiwAKBiWFnV", "2lFI5rB0MJMNwXArhiwAKBhyklU",
  "8KUUjmsHQwlQ3BcGGBjwBABiWklV", "G0AABLh6DoFFI5rAdDCiNDmsQwZVAJjwBABh2FnU", "CigAAJCCEAQKKRzWA6GFMVFI5rAOhhWhUUjmsB0MKS5rEMGVwDYMCAABh2LnV", "2lFI5rB0MJGDoaCqEoADLIBMCAABhXElU"]

private def bank16 : Array String := #[
  "DSH5D8AACSgpA/UUkWsOhhEYEhuopHNYOhhJQZBvIP4gQAiMCZ8tSo0WBkZIoz", "NIfkP3FkH6iki1h0MIlAkNxBuIP4gQAiUD8tSo0WBj1Ioy", "0huQ3UUjmsOhhE4GQbkLzhRBeIN9So0WBixAkR", "GsAAB5YCw/iF6ikc1nQweWAjA/Ybyo0WBiXplw",
  "DcNBWH8QvGB+w30WBhUllv", "FjB2MHYbGQ/x+Q3IX43xeI4YCXYYDRkXpl1", "DYCYDYCYChoMe0YlI6hj0WvwAD0dEcMNLBABjTFn1", "3YNgOCXA2uwAD8ZgYcMNLBABi5MnU",
  "BowOGDgcyDRiUjqGPIdgMNLBABiYtoT", "B4X4KE4NdgAHsNhjkgCOBABi5MnV", "2YBgzyYJkGjEpHUMfQ7AoYCOBABi4toU", "EUA0mAAABPG4GQaYZxJWpH/MfwpA/GB+ooYGoBABjTEi1",
  "mCYBgcM2ZBoxKR1DHiDsCihhIBABi4toV", "DZg2AwsGPaMSkdQx5gtfgAHmDqSA/AAATYQwH6hhIBABiZmn0", "DbDwY4Y9oxKR1DHqC1+AAeoMQP6VYH5hIBABh1mnz", "G+ChNdgAHuDYZIBABhWLnS",
  "2hJkGjEpHUMfIPhIBABhWroR", "ax7RiUjqGPsFwEH8QPxABg2Kmw", "FQKDYDYGRlAwziStSP+Y/QYygMSkdQx+gxlAYlIdQyEiJaesAkBjYFpV", "GwnEwziStSP+Y/wYPiMSkdQx/g+Hg2LAAQRJAfkgP5aesAkBi4Ko0",
  "CoFDsDsBiMoGGcSVqR/zHhAxlAYlI6hjwgdgjCTgAQxEOHQsAkBjYwpV", "G6FHYHYDEowMM4krUj/mPGBlGAxKR1DHjA7BKEXAAgQuHQsAkBi5Qo0", "FJI7A7AYlGBhnElakf8x5QIAABTGUYDEpHUMeUDOEXAAgwuXLQsAkBjZwo1", "1Wj4PgyMoGGcSVqR/zHnAxkwAAUIYygMSkdQx5wMZQGJSHUMhQ3LQsAkBi4FpU",
  "jJgAApIAABTF8ZTMdK+isCk/B8GRlAwziStSP+Y9IGMmAACjDGUBiUjqGPSBjKAxKQ6hkOERLQsAkBi4FpV", "GqkvwfBkowMM4krUj/mPWBpZRgMSkdQx6wPhKMBiUh1DICDLQsAkBiYPo0", "BsZQMM4krUj/mPaBlGBhnElakf8x7QIID9rjHSvVgPaBMdKxWA9oHYH6YD/QsAkBh0llz", "BQbAbAw0DiSucVI/8YIgDCcRiUjqGPeBWCE4jEpDqGQUFTTygABiaRp1",
  "DVBsBsDDROJK5QUj/xgmAMZQGJSOoY+IGMoDEpDqGQcFTTygABiYFpU", "DYPiMSkdQx8wPh4NiwAEJBkH5ID/TygABh4Koz", "CwdgdgMbgRlgAAnMZQGJSOoY+oHYJwk4AELBMcMkc0ABjZwpV", "NuA4DgoYAAATRlGAxKQ6hkNBcMkc0ABi4Po0"]

private def bank17 : Array String := #[
  "1w+D4MCCMsAAE8YygMSkdQx+QMZQGJSHUMh4Ig0ABhYFpT", "YDAMGwFgZhYMOGOA0ABiYlp1", "DYywAATR7A7AYNA4ygMSkdQx/QOwRhJwAIDAmOA0ABh4wpU", "DdewOwGEg5RgMSkdQx/wOwShFwAIFAuA0ABhZQoz",
  "Pg8Ng2Cc1kowGJSO6hkyFzWSjAYlI7qGTkAAIHAgAB4IDYOayUYDEpHdQyfC5YA0ABh2Lm1", "DQAAE0YywAATYfg+DIywAATEGMoDEpHUMeGA+EZQGJSHUMgkDYA0ABhYLpU", "brS/B8GGLKMBiUjqGPFAfCUYDEpDqGQWB0ABg4Loz", "PCMAMAMChUAAABNQZRgMSkdQx44DKMBiUh1DINA+BChIABiYPo1",
  "BmBF8BiUjqGPJASgKBr8AA8kB0AABNEMB/4EeAABh4mn1", "a4fB8GCEZYAAJyDGUBiUjqGPLAfCMoDEpDqGQiBEeAABhZwpU", "BMCMmAACk9gdgMJgRlAYlI6hjzQGMJOABCYER12BIABi4wpV", "EwNAAAKI9gdgMJgSjAYlI6hjzwHYJQi4AEKgZF2BIABiZQo1",
  "CMmAACmIAABTGL4DEpHUMeiAtcyUYDEpDuoZTFzWSjAYlId1DKYtfgAHogOggPwAAE6EMB/ItQAABh6Gn1", "NjJgAAoQksXwGJSOoY9MBa5kowGJSHdQyhC5rJRgMSkO6hlCFr8AA9MBSB+AAAnwrA/tQAABhVmn0", "LAAAAUmMmAACjD8HwZGWAACYwMZQGJSOoY9UB8IygMSkOoZDYERwgAABh4LpV", "DYyYAAKUNLF8BiUjqGPXAWuZKMBiUh3UMpQuayUYDEpDuoZSha/AAPXAUgfgAAJmCsD9wgAABhVmn0",
  "FhGTAABThAAAKcMXwGJSOoY9kBa5kowGJSHdQynC5rJRgMSkO6hlOFr8AA9kBSB+AAAmoKwP9AgAABhVmn1", "NVJRF+D4MAAATSBlGAxKR1DHtgPhKMBiUh1DIAgIgAABg4Lo0", "bMEwSLcFwRCpA/GB+ATEiz", "2L4DEpHUMe+AuDg2DAAQFARB/ED+AlIUMYggCAYqoS",
  "bRQ2DAAQHARB+ED+AlIUMYhgCAXqoR", "aED9rmAAgSAkgog3CB+AUElQ", "K7GDkH6ikM06VyY/eEJ4MOMH+zIUcGIWBkaLpV", "2uxg5B+opDNOlcmP3hBHiMH+zIUcGIWBkVlpU",
  "NtYFgzAhgfzIUcGIWBjzEiz", "BrwKKQzTpW5j94QIRBuw/GB+w3UcGIWBi3ply", "N8A9g8DCYo8DHJl7QGIWBk4lqV", "G7AwMBhxwfHgAPvAXJl7QGIWBkYPo0",
  "DwyhAABSTAwYo6Gg85MjQGIWBkXmqV", "Dco1VgLAihiexqPU8gIIAAEiFh0AMB+5MjQGIWBj4Gn0", "beWxyD/MhjjB/MjQGIWBjVmpT", "G5IUuYg3YfyD8YH7DfQGIWBiUlly"]

private def bank18 : Array String := #[
  "JpzMdKyKwJT8EQPywIowziSubGo//yDg8SwPzAkBhaLp1", "anMx0rIrAkj8EQPywIowziSubGo//yEg8SwPzAkBhYrp0", "KE05mOlZFYEsVgiB+WBFGGcSVzY1H/+QsFh8zHSuIrApKwPxAAAkBhXrp1", "NTTAAAkQrBED8sCKGJ7Go9TyGgsKrA/kBg5mn0",
  "bIx0rIrAkwyiY6V0VgSYUwCwIowziStzGo//yHgpA32B+mA/kBg0llz", "C7Y6YOQfzUUhmnSujP7wgEDxRg/8UA0ABh5rqV", "BrGx3gTUUhmnStzP7wgMCIN2H8g/GB+w3UA0ABhZpl1", "u84w5B/xkbRg/0ABg6Lp1",
  "27zjDkH/GRRg/0ABg1mp0", "BueaQcYg3YfyD9lGB+w30ABg3plz", "QwHTgGIZcHAGIN2H8g/AAAToRgfsN9LEeAABiYpl1", "DQAAJSCmASA/LAihiexqPU8g0DRgAAJohgP7EeAABh4mn0",
  "mmmBihxA/UUhmnSubH7wg8DMQABPFJDgJ8ABiVlp1", "ruNGAACiIYHIP1FIZp0rox+8IRA2E3lMdK6YiuCsmD91LcBIABi3rqV", "DVZQJQDwFFIZp0rcx+8ITAiDdh/IPxgfsN9LcBIABiXpl1", "BGTAABQhAAAKEIAAEggUwCQH5YEUMT2NR6nkKgdMAAAE6EMB/pYgAABh6Gn1",
  "NjJgAAowsoAAEhgVgiB+WBFDE9jUep5C4FgAABPhWB/YgAABhVmn0", "NWBYBFzAsWGB+ATEiz", "acLuBLA8EAYqoS", "b0E4SEAXqoR",
  "DZCQfoAWklQ", "IgbBsCwKgTBWBgDmPODKBj1GqV", "E4CwLBmBeBAABBHQAGQ4AmAOY84kBjaElV", "bUDg4bBkEAAEMQAGRIAuY84kBiyklU",
  "NzAzAMw4krg5qP/GRYAggPwgb7A/TAfuY84kBi0llz", "DjYNgWAIJgrAwB7O9YKBj1qqV", "FwLAsGYHhAABChzQAGR4AmAPZ3hABjaElV", "Bug4OGwCEAAEOFAAGSIAvZ3hABiyklU",
  "LguBYFgzAgAAgIOKAOY9YKBjSklV", "0NBwcNggAAgYKaAAyVAFQBzHhABi3klV", "27Mw4krg5qP/GS4A6iD8huw/gAAE6EYH7DdzHhABiZpl0", "27Mw4krg5qP/GTIAiD8huw/uUYH7DdzHhABiXplz"]

private def bank19 : Array String := #[
  "aYGYcSVwc1H/jJsAbgYKDmoU8ZNgDcGwDIEABh4uoS", "BrBmHElcHNR/4ydAHQYKDmoU8ZOgDoDIEABh3EoR", "BrBPc1CnjJ8ARB/4RA/YJzUKOMnwBEABg2snQ", "YBYBhYBiD/4KKKQzTpW5n94QdASG7D+4GB+w314AAKBh6Jl1",
  "1gOAw4DEH4QEN2H8QMD9hv4AAKBhXJl0", "DQNAYUUTA8FAgACk+KABwKBiZqqV", "CwTBMFgAAECF0C4FFI1zHQwhGA75oAAKBh5snV", "mAmBGAAAAUx2mBYNAAAKBhaKp1",
  "asCwTAS1g4KBg3Kp0", "NzAzApgAACCwOKBgyklT", "eHDAcpAHKQBiD+QIbsP7IGB+w3cAO4ABh3Jl1", "YeBngZD8Q40b4/kXkGD/G+L9AJADRh6Jl1",
  "NVAVAGBUEB+WUYDE9jUep5C8BaDwA4ABhVGn1", "bmBmBTAED9wGB+4ABgzEi0", "UMdKwisCk0mY6VxFYFJTATABAfllGBhnElbmNR//kMwEIG+wP0wH7gAAkBhUll1", "C4LgUUgzSOJK4wajl/5OhcNgNI4krjBqP/GXIA2DhYDNI4krjBqC/8hcDIGiR0ABi4EpV",
  "HgHgRkYAAKzog/UUhmnStzH7whuAkN2H8w3cAL0ABh3pl1", "DwDwBB/sVFIZp0rcz+8IcgLD+1GB+w3kCQ0ABh4pl1", "EgSCMjAABWdEH6pDdh/EowP2G5gA0ABhXJl1", "DMDMC2YAgfsoAACagjA/EAAABgzEi1",
  "BuYGYFyzAAAEAQHAAAE3BAAZhgCAZklU", "bsGwVgAAEAwFJFAAZigCAXklT", "BrhBAAIJAiD+iB/QBACAoCAYtoS", "G0QQACCwIg/ggfwBACA4CAWloR",
  "BoQP2hSG5ILIN5B+AWImw", "IMA4MA5itk2kE9UEdTx+sA6CK6XSIcpGgBlaNp1", "NgwDgwDmJk2kE9UEdTx+0A6CK6XSIcpGgBlWrp0", "DbtQEH7RPVBCnjNEAYgfsK0gnqgjqeP3gFkGuABDGXSIcpGgBkYMmz",
  "aIN/BjEH7D+Qf8DA/YbyIcpGgBjYply", "aINxAQfsP5B+QMD9hucpGgBiXJlx", "Bcg/sGAzDiwD4MOMH4qEQZ8brGgBl6Lp1", "BtyD+wYDMOLAPiMH4qEQZ8brGgBl1lp0"]

private def bank20 : Array String := #[
  "DXgEG8LAGIP2H4wP2G8+tIABiXplz", "BbEg/uGA7DJYA+Bg4wfqSYnygABjZrqV", "GsfAINyLADEH7D+QfjA/YbyYnygABi5pl1", "Xkg/sMDY44DI1jjB/onygABiaLp1",
  "beSD+wwNjjgMhjjB/onygABiVmp0", "NyQEG7LDgGIP2H8g/GB+w3nygABh0llz", "CWAwcAwcA5AQb5iAg/YfyD8YH7DcQwedoABi0ll1", "bqBqAAAAmiSA/a/AAPBwBTyAwedoABiWmn0",
  "LBQKAwAwDMLgxyxzygABi5FqV", "3MAwrnKQABMhuCxzygABiYtpU", "BsGwSpgAAUmYqBAAFMdBNGDygABiWrqV", "DZTwAAKIqkqgIP6IH6Mg1wAIHAmDygABh4Mm0",
  "G3LuBiwRQABHwbygABhZKoz", "bdAjhFAAEQgbygABhXqoy", "aMKoUg/QABnuAKgABg4ElR", "ShFwAIPAlg+MIYQagEwfhgP4gQAjMnAABhYDoy",
  "t4NYMh+jdw2NH+P5F5g/xvi9z3hkABzRj0ll1", "Y5CfGCFPGfoA70FmhoIMs2NkJ8YI+p5HFzwMgAKBi5xpV", "Ddgtgig2uwADx0AaLwMgAKBiWKnU", "BiQnxghTxgBAC5RBlmxshPjBH+p5Segs0NBBlmxshPjBH1PIsPvA+AABiZxpV",
  "G2GwQAAI0OwSKgAMAYAfA+AABh3ElU", "DWifGCFPGAUAKgQ/RIH8nxYJsEdRx5GALINcACGwI+AABhYMmz", "2DYIAAERBsCJEAAYBwAuBhoABh6ElV", "3YNggAARMGwIkAAYCQAuBhoABhyklU",
  "DUDUCMDQjAWDTgoCgKBi2KnV", "JgzAzAgAARcHbNOFgAKBiSklV", "mDMDMCCB+IXAwP9OEg4ABiTEi1", "Cw2DYIAAEbB2RUABgRADpwEAABh3ElV",
  "NmVQIfokD9GQa4AECQFwEAABhYMm0", "DRFMGBB/RA/ogQAj4IAAEtBEAABg5Qoz", "GsYIP4IH9ECAEQgfFEAABg4Poy", "DQgftgwAEDwEhuMLIN5B/AEAIVQCAWooR"]

private def bank21 : Array String := #[
  "BKEXAAgiAlg+MIYQrgFsTAARkwfhgP4oAMDYAXAABg4Doy", "GWZFSE+MEfU8iiJ8YIE8YHQAjKRUhPjBG1PIojK0ipCfGCPqeRRGVhFSE+MEfU8ijIP8gfyfEglQR1HHnYAlINUhPjBHqeQTAZFEpNA1jYElT", "zAzAK8QBBOUgSA4BgfiGA04ABiTEi1", "bYWAID/kDkBrByi4glQR3UcmjoGA04ABh1Gn0",
  "SDGAeYg/EG4wY8BjwGw/kH4wP2G6y4wCgABi0ll1", "Bu4G4GLBQIAAoje4wCgABiZKqV", "EpsAACs7dB0COFAgACmM4wCgABh3qqV", "NiVQUJB+gADBSAEwCgABhYElU",
  "N5TAwbEwAETBEH9ED+AAAkIKgABg5Qoz", "aww2JgAIqCIP4IH8YqgABg4Poy", "Ng2CNI4krnGCP/GC8ANhIU4wQp4wXgBsJRBlmJ8YI8KeTMFxQwAABh4vp1", "2InyghTxgxACYGCiDLFzWCfKCP6nk1BEH9ED+IpQQo4wYgBkAgBJFRBlkJ8YI8KeTUFQwAABhYwpU",
  "GyE+MEKeMGYATAwUQZZOawT4wR/U8m4JD+SB/IUYIUcYMwAyjAgBLFRBliJ8oI8KeTcEwAABg5Qoz", "BOTAwm1RJMjoITkEQf0QP6FlMT4wR1PHqYAyAQAkQygAAlYLhgmeAABi6QpV", "Jo6YGCiDLJzWCfGCP6nk7BIfyQP6UYEAJMIAAEtBcMEwAABiZwo1", "GgAAJ4sMKIMsXNYJ8oI/qeT0EQfwQP6QCAEqGUAAEvBMEwAABh4PpU",
  "GkrDCiDLJzWCfGCP6nk/BIf0g/pRgQAlwgAASCBEwAABhYPoz", "NkH7XGAAiUCAACJQLYMABDMBIbiLIN5B/AEAIeQCAYooS", "DRB+1xgAInAnCtgwAENQEhuINxB/AEAIewCAVIoR", "0QbtcwAENwHcFIX/QKILxBuARAkQ",
  "DWuwAD2EAWEBdgfiC8MB+ATljP", "VgVgTAHAdwBwGkD8YH6jiC7IfeKBnBmTEi1", "GmEwWBg4XA4aCC7IfeKBnBl6RpV", "BrFhwxRoUCC7IfeKBnBlZxpU",
  "GwbAuBsS4HKbosaMSkc6hlJmBiwQVwfeKBnBlZsnV", "DRgHAzDBwOV2AQVwfeKBnBk5No0", "3waDyaDsMVwfeKBnBkWGnT", "0oNhCg7wVwfeKBnBkWmoy",
  "F3jAeahiD9h+INzDGB+w3U0alrHw6KBnBm0ll1", "NBgPYGIwNcD8JgY0alrHw6KBnBmZsnU", "GhgfhkwYhYYalrHw6KBnBl2LnT", "4AwG6LGjEpCdQyc5GgfhYYYfl3bHw6KBnBnaMnV"]

private def bank22 : Array String := #[
  "YBYDAAATRMMHA7dg9IHgABh5to1", "BvgGBuixoxKQnUMnjk0HYZIHgABhWGnU", "Bo4GSsIUHeHgABg2moz", "3wcAgfrA/kG4ijA/MG/gABg4Hny",
  "0NCwwAAJSxhA/WB++BjpWxWBIwZBuMD8wbyAABkBh6JoV", "N0NCwwAAJIhA/WB++BjpWxWBJQZBuMD8wbyAABkBh3JoU", "DBjByGSh4WGOAQAsBh6MnV", "sBiwGQYY4WwOFIAAsBiaNo1",
  "NHAxwNhKJXwFIAAsBh4No1", "DSCJgMt50wYrAlQ3ASpA/GB/IAAsBhTEi0", "Z/B8BhYRA/GDYNGGgGABiYNo1", "Bo0BjQGxrghABIQRB+w/EG6qDA/YbmGgGABh3Jl0",
  "CAIAAACkscLgIQAUmMPAQAGABhaNo1", "DQgCBVjiMPAQAGABhWro0", "DMDzA2PDh1GNGJSCdQyk0BAAKTED/jWB+YwEAABh1mqV", "4aYYuAQgArLRPlFSFfGHkALosaMSkE6hlEdgN5QAABh5No1",
  "olNgAAVnVWEnRY0YlIJ1DKY+BlAAABhWro1", "10WNGJSCdQyhCuAhABQQQAAJNAkoID/YH4ihgP1AAABgzljU", "G+AAAEvBcAgfrA/XBCACXgyDcAACTwIwPzBuAZHnz", "NEAhaAgfrA/kG8QowPzBuAVnny",
  "BoQPwgfuAg/iB+AWKmx", "GKOjIftBtBuD8huQvoMH7DfF+mGoutToYDRl1poV", "DZgmAi4LgSB+MD8w1F1qdBABkzEi0", "MbGoWHYaUPyG7Ew/xvIw1FsToYDRlXrqV",
  "DagqAQfqlAUDD8QbjA/YbmGotidBABkXpl0", "SGhoCD9cBCACkqCgsD9BBuMD8wbiGGoqho4kBk0moV", "mCYFwCEAFZuC4NSB+MD8Qw1FUNBABkTEi1", "aEAQAgP1wEIAKYyEg2A/1SBusDcw1FUNBABjzmn0",
  "eFwXAIPzgOBYH74GOlYxWBSRBuMD8wbiGGoqtA4kBk3poV", "DQqCoBB+9ZjpgMVgURKAoGH4g3GB+w3EMNRVGkBABk0ml1", "CiYJg24LgVSB+MD8Qw1FVoBABkTEi1", "b4eAg/cHBYH4g3JRgfmDcw1FVoBABj4Hn0"]

private def bank23 : Array String := #[
  "QEBB+AAAUmihYH64CEAFJEG4AABRhGB+YNzHHcAIWBjaHn1", "GiAgIP1aKFgfiDelGB+YNzHHcAIWBjVnn0", "aIPxB+4ODYmAAjoIg/iB/ESkKGMT4AXHcAIWBi5Koz", "Bog/EH9DYmAAj4Ig/CB/ESkKGMUIAXcAIWBiWqoy",
  "GiDcQbtcYACIQIQog3CB+IWBhUElR", "DADAbgBAzDphJ3eDFKAGIH7wSilyAW4kBj4KpV", "GAYHQNSkJCUESAW4kBjXqpV", "3A3AXAXAIQAVnZYH6giQCxABizEi1",
  "DSwDMOmEXd4MVYAWPi5HBirACZh0ri7vBirADMi5DBirACsAiQCxABiZuo0", "GnAZh0wi7vBitACx8XI4MVoATMOlcXd4MVoAZkXIYMVoAXCQCxABh3Eoz", "aUEg/kH8g/SxABhWklS", "ZgZgEwBmHTCLu8GLEALHxcjgxYgBMw6Vxd3gxYgBZFyGDFiAFTQRoNABi3Fo1",
  "LgLgRmHTCLu8GLMALHxcjgxZgBMw6Vxd3gxZgBZFyGDFmAHVNPANABiXKo1", "NGAQfiD9gQf0QP6QCAEsdPANABh5tpU", "0wEH4g/wQfwQP5AIASIfANABhWlpT", "aINxBuQ3ZZBvIP9ABg2Imy",
  "NWB+sD8wfhgP9ABg2DnR", "B0HQME+LmoV8YvQAkBA/kG6wPyDB/5mgKsBw1j1Hn1", "NzAzAYKLmoU8YvwA8AgPwgb7A/4M0BVgKBizljU", "Ng2BYCJgrAhxhgFgKBi3qqV",
  "BqwLBmBisMglNQJRyJDhhgFgKBiSklU", "BsGwLA9YzEOJMKKajX/kWEwyCfRTUKV8iwz4DMQ4kropqNf+RYRkFRTUCU8iwuMMA84BJjVEqV", "1YFgCB+ED8IH6phgHhABiWklU", "sCwZgYwTmoUcYyQAhA/wAAApiMD9xmgKEABizEi1",
  "BYFgzAzYAAAojgAABQhAAYywAuMMAEABiaElV", "Brg4bAlqjKAAxmgBMMAEABh3klU", "aZhxJhFzUf+MZ4AWCfFzUK+MZ4ATMOJK4uaj/xjPADcDBRc1CnjGeAG4NgMAEABhZOoz", "GmYcSYRc1H/jGiAFgnxc1CvjGiAEzDiSuLmo/8Y0QA6DBRc1CnjGiAHQEABg3Eoy",
  "BjgwDgwDmDkH71qKQzTphRn+8IxA4xGD8Rbx5oosBj4PqV", "3wmDmDetRSGadMHM/3hGYGQbrA/kH4wPzBvbx5oosBjXpoU", "BoWHYYAABSXrUUhmnTBzP94RqBkG6wPxDkH4wPzBvqbeBoosBj0loV", "0sAsC3wUUhmnStzP94RuBSBvsD8kB+wMDebeBoosBjUml0"]

private def bank24 : Array String := #[
  "QhYdhgAAFMXrUUhmnTBzP94RyBkG6wP5B/wMD8wbqUADAsBiVpoV", "nigHigHYRA/MopGvox6OEdgaQAAFEdWB/YADAsBh4PqV", "3UsAsBlMopGvcx6OEegYgbtgPyQH6wNzAsBhTmn0", "DgGDGDetRSGadMHM/3hH4GQbrA/40GB+YN9KAYAsBiXpoV",
  "BuTBMFvgopDNOlbmf7wiCApA32B+SA/YxgbqAYAsBh0ml0", "F0GGYYAABSXrUUhmnTBzP94RDAZBusD+jkH4wPzBupIAAsBh0loV", "0GAwYDVMopGvcx6OERQFYH8g/JTBvIAAsBhZnn0", "XhgHhgGDAcg/MopGvox6OERwFKQAAFJiDB/YAYAsBh4PqV",
  "KIgwGDAemUUjXuY9HCJIDIN1gfyD8AAApQjA/MG/gAAsBhaHn1", "G6hgYYGZRSNe5j0cIlgMg3WB/IP+UYH5g3sBg4Hn0", "YwMAwMAxg5B+9aikM06YUZ/vCJoCjEYP1AGp8ABiYKqV", "Noxgxg3rUUhmnTBzP94RPAZBusD+Qf0DA/MG+p8ABh1poU",
  "xgYBgYBjByD98FFIZp0roz/eEUQEpoDeQ4kropqJr/ymLBoPOldBiuCmJg/kAJ8ABh3rqV", "NKaA3kOJK5qaia/8oQjBjBqvgopDNOlbmf7wimAiDdh/IPxgfsN58ABhXpl0", "NAMGMGuAhABSXrUUhmnTBzP94RVAZBusD+QflWYcCCfNTUTWvlJGB+YN9KAFAkBiVpoV", "GpgVgVgW+CikM06VuZ/vCK4CkDfYH5TDIJ81NRFK+URTAfqAFAkBh0ll0",
  "FWYcCCfNTUTWvlJMMw1wEIAKYvWopDNOmDmf7wiyAyDdYH8g/Ksw4EE+amomtfKYrgIQAUkYH5g30oA8ABh1poV", "0phkE+amoilfKImGYZK+CikM06VuZ/vCLYCIN2H8g/KYZBPmpqIpXyhCqMD9huoA8ABhYJl0", "kBgxg1wEIAKML1qKQzTpg5n+8IugMg3WB+kg/XAQgAoYIwPzBvYAFAkBh5poV", "kBmGYa4CEAFKF61FIZp0wcz/eEXwGQbrA/kH64CEAFFBXAIQAVkYH5g300A8ABh1poV",
  "XAIQAVkw1wEIAKcL1qKQzTpg5n+8IwgMg3WB/kg/XAQgAo4K4BCACqIwPzBu5gA8ABh4poV", "DVTDMMAAAoIL4KKQzTpW5n+8IxgIg3YfyD8AAApIOowP2G9gA8ABhYJl1", "BrLMEwLgIQAUMEyika9zHo4RlAYgbtgPzFJAfrA38ABgzmn0", "BQYZhkPWopDNOmDmf7wjOAyDdYH+SD9cBCACmgjA/MG9uAAABhUloV",
  "EwKwKwFwCEAFZaCEB+opG0YdDCNIDouAAABhTFqV", "CvgMxDiSuamoTX/lUTDMO3wUUhmnStzP94RrARBuw/kH4AABQIEgYH7DdTSAAABh3pl1", "NmCYFgJAfqKRtGHQwjaAsKhgPzSAAABhYGqV", "FhYa4RA/UUjaMOhhG8BXAIQAVnNVgfyAAABg5mqV",
  "asFwXAuAhABQ4GlUUjXMOhhHEBCBvsD84UMB+ATljU", "Deg6CQfyD+QfoAWklT", "Ng2AQfiD+k5AAJDgIg/ogf0wCAE5ELIABABiaNp1", "3w8BB+IPxB/BA/pgEAJorIABABh2sp0"]

private def bank25 : Array String := #[
  "0QbiDcAACRYCQ31kG8g/EswGgBiWImz", "DXrUUhmnTBzP94R7ATKKRr3MejhHsBNBXwUUhmnStzP94R7AfBRSNcw6GEewHwAABGMBswGgBh4snS", "a9aikM06YOZ/vCPoCZRSNe5j0cI+gL4KKQzTpW5n+8I+gIgopGuYdDCPoCISgugBg2snR", "CweFMH0CTByD+wlGhFMPCABj3qp1",
  "1wr4r0E0IpgCABi2mpU", "FwJgYpcAAAApKwP7aEV2gABjYMnV", "DcwFwFawhgf6EV2gABizEi0", "FgAAAUnJcBCACkzQAAAFMbQiqAABiaMnV",
  "2wVymgJbQiqAABiWLnU", "Bsg/kH6hSD9AAGS0AIiqAABh4klT", "g/EH5gwIP6IH9MAgBOaRmcACIgyWCWAABiaRp1", "0QfiD9jBB/BA/pgEAJo2CWAABh4jp0",
  "awINxBu2JgAIqCQ31kG8g/iBACJEAiWAABhWooz", "DRB+IP6CH6SD9GRacACLg2AABg4smy", "BSD+QfqChIP0AAZNwAqKeKAABiYklV", "GiD8QfmBg2QwAEkRB/RA/pxkcACNgqeKAABh5xpU",
  "0QfiD9hhshgAJYiD+CB/eKAABhYjpT", "CkZHAAj4M4yOABHwTB+YP2yGAAkQmD8MB/OUBACcmWkAABh4jpU", "g/EH7DDZjAASYRB/BA/pgEAJoyngAAUlwxQAABh5Rp1", "BpD8h+ww2QwAEqEh/SD+nKAgBPFUxQAABhZxpU",
  "DSG5DdrhgAJcIAAEuFsTAARKBIbksg3kH8QIARQgFQAABg5Ioz", "NIbkN2uGAAkIIitiYACJwJDcQbiD+IEAIowCAVIoy", "DSF5C9rjAARSBSFIXpQKILxBuARAkR", "bYP2H7DcwfkJxgfmDdheAVhkw",
  "DbB+w/YbmD8JAUhOMD9heATBjv", "BrD9huw3WB+xABlNACAWjmO", "aw/YbsN7B+xABlPACASjmN", "BrDeogFYXsL7B+ASChs",
  "Pgy0A5gsIwyw8DNGaZxMrivTXItNLRq3jo1", "GqFpYBhA/CB+yBiDexBuIP9GaZxMrivTXItNLRqUDmU", "NMPQUPB/4P0+G/Dfh+uBmaZxMrivTXItNLRp1Cmz", "NIRoH/QUzll5GpjESmEUBJXKoS"]

private def bank26 : Array String := #[
  "sLBIwyEXPMdK/KwJT4Qi57GmGcSVqR/+ZKZAQRF1IABj5vo1", "NmDIYAAAJIsbAxoxKQGoZJFQQRF1IABj5OoU", "DbBIwyEXPMdK/KwJYwi57GmGcSVqR/+ZLEQRF1IABjXkoz", "NSMCXPARF1IABi3DoS",
  "DXBwfyD9oH6wP11IABh3Lnx", "GuD+QftA/WB/IABg3mnQ", "kA1gWAcDo8UHDzwlgKakBJj3qp1", "GuHEwBxMAYQP0gfiDcjEG4g/IEsBTRgBi2omU",
  "GCwLAcHIaGDwfAglgKXYBJj3qp1", "uAOAOBcD+4BwH+uDd4HBu4PwAACiIglgKCABi6Cm1", "NaAoCg8H+gcD/hvIcN+H+olgKCABiWCm0", "aOBjgaoBFgKCABh3Knz",
  "BhmGMGMGCA/BARAfhA3EF4gvCBuoIIAUGHBjUDmV", "8Pw3g3g/B/oHA/4bsaMSkANQys4vxfw34fooIIAcEHBjWCm1", "iCIEgSAIH4QJA/EG+kLyF4g3EH6qgggCQHBi2omV", "N/A/ATAw4AAAEyFjRiUgGoZMhEEACABh5un0",
  "NBABAWBFBlEACABhXDnz", "a4OD+QftA/lgfiABg4roS", "aFQFBUHg/KDwf8N7F+L+G/D/ThgAGHBixim1", "GggRACACA/iAEB+EDcQXiC8IG7hgAGHBiUDmU",
  "4/D46PDQjh/jfG/D+zzigAEHBi2qqV", "G6ChoeD9Q8H/DdjRiUgDUMoji/F/Dfh+jigAEHBiWCm0", "hoKGh4P1Dwf8N2NGJSANQymOL8X8N+H7GjEpAGoZSdOOAAHBiWCm1", "DQgkAgCB/IBA/EG6pC8heINxB+SuOAAHBh2omU",
  "DXBwhAAEDgXB/IP2gfvdGBjpX5WBLhWB/4AABg4roT", "a4QgACCQLg/kH7QPxFWB+AXmnS", "bRCAAILA8PxB/oP7B+AVloR", "DWheG4g3WB+AUllw",
  "G8PxB/oP7B+ATFnP", "QwGoRD8IH9kN9DIXkLxBuIP7DMLCZlisYBHBl5omV", "2KA1wKH/QP9wM6G9C+hfoP6gxLCZlisYBHBl0ElU", "BsMB0RD8IH9kN9DIXkLxBuIP7CZlisYBHBlUDmT"]

private def bank27 : Array String := #[
  "aYY/EMjF+L3Bu4PyLGvSQHBjYimy", "DjMDyLA4xwwxA16CABkYsp1", "NLAlAABJGTGjEpEahkkeIsDgwxA16CABj4vpU", "xKeAABSTwPjymBjHDFA16CABj5Rp1",
  "DWFTwPjymBjDFA16CABjZxpU", "DZgAAAkwsaMSkBqGSYWKYGFA16CABi5Poz", "NsKXKww16CABiXsoy", "2x+Q/ofzD816CABiXLnx",
  "anD8Qf6D+wf6CABhTEiw", "BDAcMBwYBxgdcGB5hDmjgAwCBi5yqV", "DFCQsOwyH6QP9IbiDcQfuaWAACBiVImV", "aowBqMAd3WHWRWhgAcCBiZNp0",
  "GwwHDAdh50Y/4fsRgAcCBh2qpT", "G2HYePzgf434b8P0cCBhWCmy", "JUnwAAKkMpsAACpCDAYMBmGlGP+H7F54AACBh2qp1", "aoDBjB2HQQQ/EH9KSAACBh2DpU",
  "boGGYePzgf434b8P2NGJSA1DJYyAACBhWCmz", "DbDsMh+kD8huSiDcQfiBg2omS", "BQKHwfA4SAhQ/ob0N9B+YEqwAGHBjVEpV", "EBgGBgGGBvBwIPxBuIN4gf5phywAGHBi6Mp1",
  "2BgMGAxg5AgQfiDcQbhA/RywAGHBiWDp0", "DRgxgxB+iA/EG4QN7ABYBhUDmT", "24LgofsUN9B/YBg0ElS", "CBgYYGsG4IIPxBuINwgfzDkgHCsHBjaMp1",
  "BqBgYYG4IIPxBuINwgfzDkgHCsHBjXsp0", "kJDsDsAozHSt8m1XxAYEo3SbgOH7A+D94H6gimABgBi2qpV", "eB4NKDKD4fngPwAACiPDfwbqOGABgBiRim1", "asGsGQ/JAf6kN8kG8g/AAAkwuGABgBh5omU",
  "a4bhkP0gfkN0EG4g/AAAlQmABgBhWomT", "24LgofsUN9B/IpgBg0ElS", "OAeFGozDpW+Db74g0Dj84H9h43Y0YlIDUMkIPDfh+AABKRHkgABh6Cm1", "aDgHhRqMw6Vvg2++IPA4/OB/jdjRiUgNQyRg8N+H4AAEkRHkgABh2Cm0"]

private def bank28 : Array String := #[
  "CwBgYYGVRmHSt8p7whECVTHSqGDyQFh+sD9ws8KRsC1ABkWDpV", "cCETAACiIAABREh+SA/0huxoxKQGoZIhkG8g/AAAk4NnhSNgCABj5ImV", "DRCU4RY0YlI81DKYymxoxKRhqGUxx+cD/G7GjEpAahkpB4b8PwAAJMPhSNgCABjWCm0", "GglNjRiUjDUMpMpwixoxKR5qGUIZTY0YlIw1DKEOPzgf43Y0YlIDUMlYPDfh+AABKhkESNgCABjWCm1",
  "1WETAACjCykP0gfkN2NGJSA1DJcIg3EH4AAEtBESNgCABi2omU", "G3BcFD9jRiUgNQyXgsaMSkBqGSEGhvoPwAAJJAyNgCABiUElT", "NqCoGH5ihCsN1hbB+NgCABhyChy", "aAAEPgcfkP6H5THSt8VwQ+BYfiABg4Lnx",
  "MIwNw6wPjh/w34b+D+Ycs4aeYEHBkWqqV", "a8CwdYG4PzgflBR4vxe4N8s4aeYEHBj4Cm0", "N+CLgDcAgfggP/gEG8g3cNDCQBiVImT", "MMA7BgMgw8YDNA7QNoOkDqwMxZw00ABi5sqV",
  "GgwGYYhk0BhgZD8QfzHZw00ABiWEp0", "aEEaAdAg/CB+EBDfUQbiD9w00ABh0DmT", "BswfGPxC00ABhXtoS", "DQBwDBwDODAAAlPD/wf43uG/D/RigBBYBixim1",
  "DQYDBgMw2NGJSA1DJIhA/BAfiDcIG5igBBYBiUDmU", "TAMTAOYMeA6IAASx8MjH/D+zxigDCQBi2qqV", "0eAx4D8MAACRDw/8H+N2NGJSANQyiPDfh+higDCQBiWCm0", "ENDQUAAAJMPD/wf43Y0YlIA1DKY8N+H7GjEpAGoZSdGKA0ABiWCm1",
  "BoQBBIMaMSkBqGSoRB+ED8huqINxB+SmKA0ABh2omU", "buAAABLhY0YlIDUMlw5xcKA0ABhZPoT", "3oBFQiI0ABg3soS", "BjAdmAfg/xgPH/g/CDxvw34f3bXHtAABi1Cm1",
  "vALwF8AlQMaMSkANQys7L3HtAABi4kqV", "bAbAysGNGJSAGoZVHVZHHtAABiZRqV", "N8PBwfyD9oH6wP3HtAABh3Go0", "LKgNCoDEH4ID8QbiC8QXhA3kcOkAGHBjUDmV",
  "jgOOA2PNhPIGJPCwCQBiZRqV", "JgOJgMh+hDeQbyD9WfOHKAABi6ImV", "NLA4sDIfhA/IbqiDcQf6yOHKAABiWomV", "DegyDoCjdFuA4eHAND9oH+QOHKAABh3Ko0"]

private def bank29 : Array String := #[
  "8NDwjCMAAQxAQAACkgAAFKHQY0YlIA1DKTpPnJ5AhYBk6Oo1", "b4aHhGEYAAhmAq8uhpPnJ5AhYBk3Do0", "BsAAENQHH5D+h+AABKQZh/PnJ5AhYBkYLnz", "aoWKAACOQPD8Qf6D+wfnJ5AhYBjTEiy",
  "GgABDkBcH8g/aB/sKsD95AhYBiVmnR", "BvYLj8h/Q/mH4hYBhVlnw", "BWBWAmA0GZ4P2QH4AAQlRwACABhzFnV", "EwTAMCwHA/BAfgABBHoH+hgP1LPGgABiYGnV",
  "LCwMHDXB+kD8AAIYlA/VWB+pZoAABh3mnV", "bGGYbwCD+IH6wcWSABgBh5so0", "CwGBQgDcFgOB+kD8AAIMJQPzg9gfrpQABgBiXmnV", "WDwCG5w/ogAAUR8H9pQABgBh3tqV",
  "aIa8P+H/g/4b+DdQABgBhRim0", "GzGxyAg/CB+hgBg2Doz", "0PCaDkCBB+INxBuED9CBBhgCAHBi3so1", "BsgoEeccP+G/DfwfzBhgCAHBiXtp0",
  "KAoEwGgzDwH7ID8AAIOCp4ACABhzFnV", "OA4Bg8N8H4AAerAJQPxgfqCCGgABiTEi1", "GAYNWC4H4ID8AAIWD0D9UMB+oYGgABh4GnV", "BgGBYNfAMAAVm4H4ID8AAIaD0D/UMB+oJ4AABh5GnV",
  "GBhrgr4P0gfgABDwSgfkqwP1BAAABhXmnV", "NpVwMf4/cH+N5wbuD8AABMQRAAABg5im0", "GtBj/H/D/G9w34fmKAZCmz", "DaH9D/QfsUN9B+AUElS",
  "0QfiD8IH4g3CBuAUDmR", "JlAeUBjAcD8IH4AAQSBaB/LA/EM2wiSOSSCBl4GnV", "NjAjAzAw4H8QP4PwACCwKGbYbBy2yCBlVln0", "IGAOBgDtOH8g/0H8EAAg0C+AwABSYwfiGbYZSC2yCBl3roV",
  "NgYA4GAO04fyD/QfwfgAEHgVYwfmbYZSC2yCBlYLn0", "gwDgwDsAAApPD+Qf6D+CAAQiBfAYAApjGD8QzbCYC2yCBlXLoV", "BsGAcGAdq8P5B/oP4PwACEwJLGD8zbCYC2yCBk3Ln0", "NMMw2HDh+8D8YLbCYC2yCBkZNoz"]

private def bank30 : Array String := #[
  "BgGGYbCwcP04b8N3gfjBeSewACXBjYtpV", "GhgGGYbCwY/TG+NzgfjBSewACXBi5No0", "GCiAABSWNjxw4f8N+G/g/MJyRgACXBi2qqV", "GrgK4/x+4PwAAEyHG7g3cH+SMAACBh4im0",
  "BpwPAIPxB+ED9lEG8g3MAACBhVImT", "G55pRj/h+xCBg2qoy", "BHDcMhwcH7g3cG7wP7jRwYBoHBi4tp1", "QFAxQOQfgABAUBaB+obA/NRZHgCQBjZmnV",
  "WEYHGB7sHGCwTBqeDAFABi6Rp1", "bxMHMHr4cw4WKeDAFABiYup1", "G54fhsOHD94H8YeDAFABh5to0", "DUEPKOH/g/mDAFABhXtoz",
  "BhTAdMB44cP+PB/MaKCkAABiYtp1", "aYUwHTAeOGP+HB/MKCkAABh5to0", "4HA4FgwIP4gf1EAACkuY4kAABiYMqV", "BQEFBvGCD8IH9RAAAoiY4kAABh3sqV",
  "DTg1OAQfiD8IH4AACbCIN5Bu4kAABhVImU", "Dcf4/cH9LjdjRiUgahkZgXBu4P8kAABg4imz", "DWH7D+wfiDDexbB+ASChy", "BuP8f8P8bsaMSkDUMjcDw34foAWCmx",
  "BhNPwIEH4g3EG4QP6QwCCYCziXBkZso1", "BrCh5Rw/Thvw38H5hWCCYCziXBkXtpU", "Gp+BAg/EG4g3CB/SCCYCziXBj3soz", "xkDHlHD/jhvw38H8hjQgi0MWEHBlXtpV",
  "DVgcV6mmGcSVwixH//IggLiwU0wziSt8WI//5EEBKpoxOixB1PIggLD9YH7hoQRCBaQBj2Do0", "BsQUP6H+g/AABGhob6D/UQRCBaQBjUElT", "DFKANYMEH8QP7AAAE5MfZRMBaQBkYMo1", "BidIyY0YlI8ahlZnSMnwY0YlI/ahlZyjh/GTGjEpGNQyaPg/kdbxBMBaQBkaNpV",
  "mquCCD8IH8gAACeJjxBMBaQBj3so1", "BsZMaMSkY1DJkND+h/oPwAARUGhvoPwAAE+HxBMBaQBjUElU", "BrKw/Yf2D9jRiUgahkXBYbiLYPxBMBaQBiyChz", "ChoKGhmHgP0QH4AAQ1AXBBBcByQBjzFnV"]

private def bank31 : Array String := #[
  "MLAwsLgf5A/AACG4C0D/Vgf+fw2exiiOG2Bm4GnV", "Y4Y43wfhA/AACHIDoP1bB/5/DZ/CiOG2BmXmnV", "DfDwx/j9wfgAAJkON2NGJSBqGRVAXBu4P2NGJSBqGR8F/DZ/CiOG2Bl5Cm0", "a4EPyH8g/ZSG4AAIhAyDeQfgAAiuAjZ/CiOG2Bk4omT",
  "0Qx/j/h/jdjRiUgahkWQHhvw/Y0YlIGoZEYF/CiOG2Bj2Cmy", "GkPyH4g/IblCiDcQftgqiOG2Bi2omR", "0GBcbkN6G4AAeKgCYP2G6iOG2Bi3plw", "DcbkN6G4uApg/YbuG2Bh3Jlv",
  "BgbGGBlgYQP4QbiDcQfzCeACgVhpJjXuqV", "GiwG0GLAYID9EB/IN2JBvIP3hAB6KgRgBh2In0", "BgbGGBrB0aD+ob0N6H8x4AAVhpJi2sqV", "BpYGaAWB9A/VNAfqDdhQbqD8RgBhWomU",
  "SAWAd4AWAYID9EB/IN2JBvIP7ABwdYBiWIn1", "DgPIA4DCB+kD9jwkACiOiDfBBuIP3hAB9CYAAdYBh6In1", "BEAxwMcDCB+kD9jwkACmIg3wQbiD94QAfwseCQAKzYOABgBh2In1", "DgbHgkACshA/SB+x4SABQhwQb4INxB+8IAPEFjwSABVERAABgBh4on1",
  "NHA1RwPQflA/AAAKMNDfKG9D97CgA8wdTAABgBhXomV", "DRwLgHA+B+x4SABShPAf0vg38G5gBgxim0", "CBABA6Ar3SiGD3BK9jpVDB7gsP9AYBYkBiXDpV", "DB8HwbAUb3SbkOHyCQ/TVCwBYkBiXupV",
  "BgEAQeGoYYqIABYkBh3KpV", "GjgXAOB8D88B+4N0cG7g/JVABg2Cm0", "Bh8HwbAUb3SbkOH+CQ/MCvdKIYP8FQ8AOFGBi3upV", "BgEAQeGpjEoAA4kBh3MpV",
  "cC4BwLgfseEgAUxHAfgAAFMXBvrg3cH4AABThcAAABg6Cm1", "GlBoFB4P2PCQAKEJwPyXhvw34fiKAVCm0", "BrhIP3B+oP/CWB+AYroT", "DVgCB/4P9B+ATFnS",
  "GiD/h/Q/ELB+AVloR", "BQHgMJAxQRoOEw9GqbDRgBl4jp1", "NiCoMyDDCQEw9GqbDRgBlZElU", "0gr3RiGD4gSvY6NQwfECGA/6A9GqbDRgBkXDoz"]

private def bank32 : Array String := #[
  "uA+BKAxeAxUFDj2AgBgBi4klV", "BMGFwHFwHrGwAAAJouPoABgBiZuo1", "BtgaBpGgeeEZOgY6V9KwJ4voABgBh4KpU", "BqGgcaB54EpgBg3Koz",
  "LgYAwwOQgo3mYdK6Tb++H7A8FG9lJt6HD9geIgwoAkABh5uqV", "w4mANMDww9eB/4PA/8DCQADFABh6Np1", "DWOLANYNGPwfiHg/EGDFABhWsp0", "oGDtcDcMIH8INxBuED+cPABRoHBiXjqV",
  "1cDcMEB+CA/kG7hIN5B+1gxPQLEMmwqqFABhWIn0", "QDB3sD8AAApjsD8AABOhjN7mwvgAKOmADYP1PABaQBiSCh1", "Bw4uAPoH/QP1Bvqg3UH72FAB44Cp4AFABh2omV", "1cDcPIH+QPwAACmMg3cJBvIP3hAB5ICAAAUYVAAFABhaIn1",
  "1oOjCB+ED8lEG9Ag3EH7wgA8sBpVABg5on0", "BtwHB8D/4H7g3RwbuD9RVABg2Cmz", "GuAejAGswBmGg/0H4AACc0N7ob0P3sKADzwG0BgBABh3omV", "NuDYH8oHsD+UDsH5gBABhSCh0",
  "WBg0Gk0HkZOgY6VulYFJ8NAABABhYDpV", "NMEaDmg1c8BABg3Do0", "WQHUBoGwaBvA/TQoAIAUl1AAACBh4tqV", "NRoOaDTPBFAAACBhZuo1",
  "GGCCvdGIYPbASvY6NQwe2AhgP+g8BYBYBh3Do1", "9AM9AOoMgfseJAAmIKSDciQftYMT0CxDJiC4BgBYBh4on1", "4GOBpsmeCtgABYBhXKo1", "BowB3BwBlex0ahg+EB0H+g/AAATUGhurAdDeh+9hQAfCA7oQHAABh3omV",
  "BOmAAArOkFe6MQwfGAlex0ahg+MBWB/0HgHAABhXDo1", "Rk6BjpWdKwKzuwP2PBIAFcdgfgAAJtA60tg/cAAABgyCh1", "24DguB+x4kACdg3A/AAATsFwbmK4N3B+AAAm8CAZim0", "3QUPB+x4kACeg+D/ReG/Dfh/EKAVCmz",
  "UbQdG0GCA/BAfyDdiQbyD94QAfWAyCYAigRgBj2In1", "xARAxARA6B/vQP1BuwoN1B/IJgOARgBjWomV", "BcBwXAcHwP2PBIAFZ+B/vg38G8gmBIBgBixim1", "LgOC4Dg+B/8D9wbo4N3B/sgmA4FABi2Cm1"]

private def bank33 : Array String := #[
  "NBQ0FDwfseCQAKz4P94b8N+H6snlWfvBgkBk1Cm1", "a4OEg/AAAToXB+oP/B0DHSulYESwFYH/lWfvBgkBkZLoU", "NcOWQfuD9Qf+AAAImgKwP1WfvBgkBj4mnT", "G0CD/h/Q/EHQMdK6VgRPAbB+fvBgkBi3LoS",
  "DRB/w/ofiCILYP/BgkBh4GnR", "aIN+G9DdYH5gkBhUllw", "VAiQbgkHYVhmP5HrALCQXjZQo1", "aBAdBw/T4H6cN3dYBYKBi1Cm0",
  "G6gKgMPxDYH4gw3dYBYKBiSChz", "VA4BgdQBgdhWGY/ELo4ACQXjZQo1", "B+BsFhfBssDhTnAAKBi6Kp1", "0EDw4ggnBTnAAKBiWqp0",
  "G/A8FwISpjnAAKBhyklT", "GyHIdhWGKBg4Noy", "4B4D/H8aTcyT/aABXUBjSbpeQACuoDGk3S8gAFbwFwbuD8gSwbQaABi4im1", "cBDB6MGRHAQJY8AABh6Qo1",
  "4WGjBjBpWGIZY8AABh4tqV", "GtgUhyHlYZY8AABhYNo0", "G7gBA/8H+g/8AABgzFpT", "g8H+P3QN0DEHBu4PxAQRrQaABi4im1",
  "aAQ9EMiyAgQRIAABh6Qo1", "FDN6D6DYjgxgwRIAABh4tqV", "DfCjo8jgwRIAABhYNo0", "0Qf8P6H8gEAJKDIAABg1lpT",
  "CzQBvk1IMPRgEh+aBodEg3kH7wgA9GAaDNNeAABiYon1", "NYqAZnnSuEWrvh6UA1UBnnSuER3g9KAdNeAABh4Po0", "DhYAAAFJcGPCQAKTlYZpoAABhaQo1", "a4WCrhlYZpoAABhYMo0",
  "ODhoDM86Vwi1d8PVgEbzMOlcItffD1YBx+Q4P00FPDWgABiYNo1", "kJDQ0h/SD+0DPOlcIjvB60AqWAmgABiYPo1", "BwcLDVcrDFLAAABhYMo1", "3cDIlgAAExBAAATsGQCAEigbAAABg5lpU"]

private def bank34 : Array String := #[
  "b0CUYuiyAQAkcCrywUSCBjWlpT", "DVAQfpw/ofpC2D+wUSCBiTEiy", "NIf4/R/YTD+wUSCBiXLoR", "0F3j/h+xjfF+L+G/D+sAXbmmHBj6Cm1",
  "DgTA0wMh/kD/gwIbyDeQfvCAD3YB0RwAMbYBi5on1", "aEF3j+jwf434b8P5wAMbYBiWCm0", "NWDWDIfhA/IYIbiDcQfvCAD34BMbYBh0Dnz", "YAQAQFgpTY9kgAVTgHgpiHSuaod4RYbNADYABiVGp1",
  "GjADAYMB8PxwH+N3Bu4P9ADYABh3im0", "MLsw+BB/CDcQbiD+vPAaUBpJjXtqV", "bMGYHmBiD9EB+qQ3kG8g/8BYABhWIn0", "LDYPYMh+kD8AAApJDdjxIAE2EQbiD94QAfJAMlgAABhWon1",
  "avALwFD9U0B/Q30G9gAABg0DmU", "YBgYYGmB+GIP4QbiDcIH9eeAUSGHBjXjqV", "0YEwNMDEH6ID8hux4kACYgyDeQfvCAD54BY8JAAoj4BRJYBiWIn0", "MCYGmBiD9EB+x4SABSSG7HiQAJmDIN5B+8IAPogFjwkACmMngPBYBiWIn1",
  "DRgTA0wOh+KA/VRuAAAmoKg3UH72FAB9MAkvgPBYBh3omU", "DBYNYMh+kD8AAApJDdjxIAE3BEG4g/eEAH1QCx4SABRhk8ABYBh2on1", "GmCwawaP1Sgfo3AAATkGhvQ/ewoAPrgGl8ABYBhWomU", "34PgKYh0rgqHeERgWPEgATsGxbB/YBgyDlT",
  "BkAGAYGAYYGx8P9Dhvw38H+hWaAGQCXBjXtqV", "3oAwMMD4fjgP8b2L8XuDdwf6AGQCXBi3im0", "eF2R8CD+EG4g3EH8R54DVgTpJj3tqV", "aMCQaQYg/RAfqkNyJBvIP/ASACBh2In0",
  "boaFQWIyyACBhSklT", "DBXBcE4CMWSAABiBiSklV", "bMHMGQ/SB+AAAmiQ3hBuIP3hAB+cAyAABiBh2on0", "UAwMMD4f3A/xvYvxe4N3B/gggCysCXBj3im1",
  "DB6B6AIP0QH+gAAJkIg3kG7WDE9AsQyZgiOAKACBiVIn1", "rguCcDWMAAAKYgAAJqCJoAACBh6ElV", "baGhUGISgAAJuDoAACBhXklU", "G7gbgUP+U0B/Q30G72FAB/EAiBg0DmT"]

private def bank35 : Array String := #[
  "BAu2MQfwg3EG4g/mE8c4GrsVhpJlXuqV", "wLBrB0P9NAfo3YUG6g/8cIAsRgBjWomV", "DTA4M4Mh+kD8hvgg3EH7wgA/uAWPEgATxcIAsRgBi2In0", "YOG4ZD9IH7HhIAFJIb4INxB+8IAP8gFjxIAEyGRwgDRgBi2In1",
  "Bpg4bho/KB+qjfKG9D97CgA/2AQAAE2FwgDRgBiXomU", "G6GhUGYhQogDRgBhyklT", "Fo6aIYQBgEsnTRDCAMAli6aIYQBgEr3TiGD/4BK9jp1DB/8AsPyumgGEAYBVIgDQGBi3Dp0", "FALAGCwB8PzwH+N0cG7g/AAATR0dIgC1ABjWCm1",
  "ZhwB4cAaPygfo3oob0P3sKADwMAQAAEzB0dKgWCABjXomV", "ow4A8OANH6FA/VRvQ3ofvYUAHgoAgAAJqDYjpEACABjVImV", "DQcAwcA8fqnA/1xvw34fgAAJsOjpEACABi1Cm1", "G7gbgGedK4THeDwkAWVh+sD+YBACcQLpEACABiXjp0",
  "DcDcApqHSuE4d4RVAQAACkgAAFKFjwkACksP1gfzAIATmBUJEACABiaDp1", "b0HQKCvKw/sH8wCAE6gZEACABh2Dp0", "G1BUDD9jxIAE/BMXxWG9wtg/EACABhSChz", "aQ/AABFsBx+j+wKY6VwhXBFsBYfiABg4roS",
  "NK8dBOkxHqeQLgFpXjmJ0mI9TyBcAtK8cROkxHqeQLgEo3sdJvQ4eJgCj9pXjE6TEeJ5AuAVB+0rxkE6TEep5AuASvY6VQweJgCctAAUJNjXMpU", "DhgDMMAAApI3mYdK4Ra++HioA0P9B/GBo3rwDob0P3sKADxUAa4DUGQzywABjXomV", "BuwMeEgAURVlAACMIDRIZpnSuEWy74jCA3A14xMQFiGURGQzywABi5upU", "UnwY8JAApiN7RMQFiGUxAAAKYygABGMBUQozTOlcItsu+KTIZpnSuEWy74jGA6DXjExAWIZTGQzywABiaOpV",
  "1XwY8JAAoQxLKAAEZQGQzTOlcItl3xGUB0BCQzywABiXKpU", "DeQBmedK4Rau+HjoAjeZh0rhFr74eOgDj8QQzywABh4Noz", "+AY4Gx4SABShG9omICxDKUIAABShlAACNIC4cmsGaZxJXCL0b/8jSApteMTEBYhlKGTxiwABiaOpV", "0fAMcDY8JAApwje0TEBYhlOHllAACNYC4cmsGaZxJXCL0b/8jWAteMTEBYhlOGTxiwABiXEpU",
  "0YPUh/RnnSuER3g8jAHxiwABh4Poz", "DQBg0AbHhIAFDBAAATkIH4ID8QbhA3eEAHkoAqSGAQwRgBj0Dn1", "cAwcA2PCQAKKCAAAmiIPwgfkN8EG4g/eEAHk4A6pIYFARgBjWIn1", "C4LgG9omICxDKOCAAAnQ+D9jwSABWfgf7w38G6khgcBgBixim1",
  "FwXAN7RMQFiGUkEAABPh8H/wP8bo4N3B/qkhgUFABi2Cm1", "BoaA3tExAWIZSwQAAExB4fseCQAKz4P9xvw34fqqSGCwABiVCm1", "G7gAAAJ0IAACZgseJAAnQ5xcSGCwABh5wo0", "BvQcqioREGCwABhYMoz"]

private def bank36 : Array String := #[
  "BeAXgL4BrBkFKj0FqeSGBGSVGhIcSGBa8ZBSoxBankhgSSoAhhIYG1iYfukDgKBlZEqV", "NgNgYkHJB6oOCYfukDgKBk5KqV", "BsGwMeEgAUKBG9omICxDKFAgAAFCgZQAAiBANwbcDXjExAWIZQoFwTDckDgKBkaOpV", "N8PBjwkAChwI3tExAWIZQ4E4WUAAIgwDoaDXjExAWIZQ4ETDckDgKBj3GpU",
  "bgbgFwDWDIKSnoLU8ksCMklNCQ4ksC14yCkpiC1PJLAkkoBDCSwOiYbu6QaABk5ElV", "Hh4SD9wfqD/Vgf6Jh+6QaABkXGpV", "aHh4MeEgAUaBG9omICxDKNAgAAFGgZQAAiJAO6DXjExAWIZRoHRMNyQaABj3KpV", "BqgoAAAJiCIPwAAJRA8P6H5LYPxMNyQaABjTEi0",
  "DSH4AAIjQDj9H9gYsw/NyQaABiYroT", "0AAER4BkH7g/UH+hUKsD+QaABhVmnS", "GkPyIFx+j/iYf6ABg1loR", "qAIKOIo8rDwDEeWABi4jp1",
  "DbC4NLg+OguDEeWABiYNpU", "DYMYKN7qNyHD00AXCQf0AEAKSV7qRDB6aAIuAYiwABi3uqV", "eCZtRUAEAKI0OAYiwABiXMqV", "GuGSD9wfqD8AAEWHWWB+YiwABh4mnU",
  "YRD8AAApOP0f2ESAARoZh+4CiwABh5ro1", "G0IqIP+H9D8AAEeGsH6iwABhVGnU", "2If4/R/xEgAERBmH6iwABhXLoz", "DcEH/D+h/GFAAImCiiwABhVloS",
  "GoETPOlcJTvB62AKReZh0rhK94PWwBWB/UHgkAABhYDpV", "B4DMOI3mYdK4Sb++HroAo/R+UD+VIRuAAFUMAUbjgdDeh+9hQAeugCMHYWACABh3omV", "2BQ7VDSsFXAACABhYKpV", "34PDMCB/4P9B+AACNgiABgzFnU",
  "ChEQQf8P6H4AAI6CAAAUmwfqBg6GnV", "FBIRwAAlQgAASoRB+AAAUR4f0PySaV44icpiG9TyiYDtg/kAAABgzEi1", "bQiIIP+H9D8AAEQgdbB+AVGnU", "aQ/TH6P7CJAAIjAwjgABIQZh+AYLoz",
  "BpD9Mfo/sIwoABEoExZh+AYroS", "ODhkg/cH6g/AABE4FFgf6AY4AKBiYGnV", "KCgkI4AAScEQfpw/ofkk0rxxE5TEN6nlHQHbB/oBmgABhzEi1", "DQAAJYkP8fo/sIkAAisDCOAAEpBmH5mgABhZro0"]

private def bank37 : Array String := #[
  "SISH8pwj4AAUnH6P7CJAAItAwjgABKwZh+YPgNhEHUjxnBm5ro1", "GgAASYSH6uP0f2EYUAAi8CAABLQZh+PgNhEHUjxnBmZLoU", "0AACVCQ/x+j/iJAAIxAwjgABLwZh+NhEHUjxnBlXLoz", "bykP8fo/4jCgAEZgQhZh+NhEHUjxnBlXLoS",
  "DSG9QuN0bwAAQ/gEwfsNxEHUjxnBkYJlx", "GkN8bo3gEBTB+w3HUjxnBjXJlw", "0QbovfwFoX0N6H8jxnBiWAkP", "DeG5DeheMD/xnBhzljO",
  "DHAQZj/H9GP6Mf2aHwBiQBJjWjqV", "DUQHAoMb43xvcN+H4+AMGABiRim0", "0oFCh/Q/EKH+g/MGABhVEoz", "F2jHj+QfqD9iYf2ABgHANiXuqV",
  "1YNYOh+IP8biDehuMD8wbmAsBhXJn0", "EGBhgdD8QfgAAFJxuIN6G/AwPzBuaQAAsBh1pn1", "BQGFAchYcP4gftA/1YH+gAAsBhXuqV", "0sAsDQfggP9eG6QNygbrA3sBgzmnU",
  "GAwYDcDDx/IP0UH8QYP5ACxwsBiXuqV", "GGYdD8Qf7jcQb0NwAACiIwPzBuoABwsBh6HnV", "BrGx0PxB/jcQb0N9RgfmDdwsBhXnnU", "DBjB0eP5B+oP0YjB+IALaABh4PqV",
  "asGsHQ/EH+NxBvQ3oGB+YN7aABhVpn0", "cNw6H4g/xuINwAACk0N1vCIAKYjA/MG6gAaABhUln1", "2w7DofiD9XG4g3objA/Yb6ABg3Jl0", "JA4Oh+IP1vCIAKTjcQbpQ3W8IgAowjA/MG/gAAkBhZJn1",
  "4dD8QfreEQAURxuIN8obreEQAUoVvBEAFZGB+YN1MAAABhZJn1", "a4bh0PxB+AAAUxxuIN6G4AABThVGB+w3kAAABg3pl1", "2YJg0H4ID9bwiAChDw3SBuSlA3WBuATmnU", "FDUOh+IP8biDehuAAAUkYH5g3kAWGABh3nnV",
  "FD8Qf7jdbwRABWaG4AABREYH5g3kWAGABh5HnV", "EpsAACs7Q/EH6uNxBvQ3AAAKYjA/MG6gAGABhVnnV", "BtwXBoPwQH63hEAFJBJeG6QN5FDAfmABgzljU", "bCD8Qf8CD+IH+LCmABg5MoT"]

private def bank38 : Array String := #[
  "DYQfiD8gQfhA/S5CYLbYBj2DoS", "G0N6G7FDfQfiYLbYBi0ElR", "NEG4g3EG4QN7bYBh0DmQ", "MNMDjDjDsK0FAWHCBi6Rp1",
  "0w0wOMOsK0FAWHCBi4GpU", "Brg/cH44D8cB/MEIAHCBh4Noz", "LBgOuMDCwcMsAHnCBjYmp1", "aMGjAYAACaIwcMHMFOeAAHCBiZwo1",
  "aYaYHGWAACeJhxh2FeAAHCBh4wpU", "DTDTAyUw4w7CnCBhZQoz", "DBhxhzg/YsK0KFA8wCBjYOpV", "NOBwfuD9wfjgP5glEgACBh4No0",
  "Z3fD+GA+G8g30G9reIgAniMD8wbiDFgACBiVpn1", "Nzu+H8MB43EG6g3sAABMhGB+YNzFgACBh3pl0", "wYcZMAAFJjJgAApiYcxYVo8AACBh4wpV", "NYMNUlMOYsK8AACBhZQo0",
  "3sDsBYFvEQAT4fB/yiBgzEiz", "PQHLU0wziS+k2I//yHgmU0YnUmxDq+Q8Gc9TTDOJK6TYj//IeCpoxUmxBqeQ8EwsBECMAABJi5yqV", "N+By1NMM4kvpNiP/8gECZTRidSbEOr5AIGc9TTDOJK6TYj//IBAqaMVJsQankAgSgYMCMAABJiZxqV", "D8D8CYGH7D/WH7D9hQMAABJh6Dp1",
  "DQQAQLBh+w/YfsP8MAABJhWDp0", "BthYMN2G4gw3ZbB+ASChz", "bw/4f8cP3gfxgAYtoS", "BMAwcP+H9hw/Th/GAjj+UBYBJj4No1",
  "GzAMGP8f2GP0x/GDj+UBYBJjYtoU", "BYGFCAACk8P+H/HD/h/MWcdQBYBJjWqqV", "0weBXG+NwAAJEON2NGJSDUMhEC4N3B/jjqAFABiYCm0", "awoCD8Qf4IPwgfzqAFABh2DpT",
  "DVBwEG4g3pRBvIN1ABg1ImS", "3H+PyMf8P7FABg2qoR", "Dcb43xuxoxKQahkMgeG/D9FABg2Cmw", "TAoLAxQ/ofkUP6H7nBfCLQeBJk1EqV"]

private def bank39 : Array String := #[
  "DawEwEQKG9DcAAII0N9B+ilgEFABiUElU", "MDDh/w/44fynCLGjEpHmoZSXgf2GKaAFABiZto1", "aYCD8Qf4IP4gf2KqaAFABh5MoU", "GscP+H5HD/wfyaAFABhWqoz",
  "DRB+IP0EH4QP5FABg2DoS", "oHAwcDAjwfhA/0H9g/kUEC0mABjTEi1", "BvD8Qf4/If43Ib0N6DB+w3UEC0mABi1pn0", "ZAyQNkDJA3B/IP6H7Ew/EUsAUmABjXLqV",
  "OH4g/x+Q/xuQ3AAAKI0N9MH7DcRTQEmABi0ln1", "G8PxB/j8h/rjchvQ3MH7DdTQEmABiXJl0", "CQ4fiD/H5D9bwiACk43IbpQ3MH7DdxRwCQkBi0mn1", "OBg4GC3giACs+D8IH+6D+wfuKOAGABiTEi1",
  "3wfhA/cH8g/W8IgApj4Nwgb66DewbqOAGABhzmnU", "0OH4g/x+Q/xuQ3c8x0rDKwKTQ3MH7DdxTwABkBi3Jn1", "UHAwcDAjwfhA/3Qf2D9xSwGAsBizEi1", "8H4QP3B/IPwAACmPg3CBvowP3FLB4ABiTljV",
  "BvD8Qf4/If43Ib0NyUwfsN1LB4ABh3nnU", "HD8Qf4/IfgAAFJxuQ3W8IgApNDcAAAowmD9hupYAABhaHnV", "N4fiD/H5D9XG5DehvSmD9hupYAABhVnnU", "b4eGN8bgAAS8HG7GjEpBqGQjAXBu4P2NGJSDUMgsDYAABg4imz",
  "1wIbkNwhSG4AAQaBkG8g/AACEoCAYImS", "DRDG+N8bsaMSkGoZCcB4b8P2NGJSDUMg8CAWCmx", "NIbkNyG8Qog3EH9IKAWomQ", "yDIPgmH7D/hh+w/UUMUlQHnFxJlyDlV",
  "hiGOEotJDiCPwP0gb8eDdQb8KKGKSo8CqBkzljV", "GYGYBMAMFmmGKKGKSoDyqBkyklV", "BsGwFgGEjCbqooYpKgPWBkXElV", "GuWM0DpfKLe74gwmHB0otZHiDC54zQOlcot7viDC2AOEotJDiDC2AsEoYpKgPWBj5xpU",
  "BrljNA6Xyi3u+IUJhwdKLWR4hQueM0DpXKLe74hQvAOEotJDiFC8DgYpKgPWBjYjpT", "B2AdgAwIQH7D4D8XGSEqAFsiBlVqqV", "B8B8AYIwzjXGSEqAFsiBk1GqV", "B2AdgAwAgfreCIAKz4P9cZISoD0iBkTEi1"]

private def bank40 : Array String := #[
  "1MBMAsAYH4wPxgf6EgACBhyDlU", "oox+Q3Ixujchh/+h4dHhRw1k1HnV", "0wMPB+IN+HBvQ340PDo8KKBjzljU", "mCYNgiFgiHaCgAKBiXKqV",
  "BvYHYCwWKmGaCgAKBhyklU", "HYHYCwBA/zwf4AAAUkYH7tDwWABiTEi1", "7A7AWCzTDAAACiIAABShdoWAABh6ElV", "G/B8DhIwmvLoWAABhXElU",
  "Bsi8P+H/D+4Hgf3BWAABg5Noz", "G8P+H/D/Q8H+hWAABg4Noy", "NxvjfG84N3B+AYCmx", "DMDMBMAcJtJBiCwPD/h+ODJtNBiCwPD/wfpp/ilgABi2lp1",
  "LCwME4f8P+H/g/3Two4BgBi2qp1", "GhgCD8QfqKQcJRa5IcUzARB/RA/jDwo4BgBiZQo0", "aYJw34b8N/Buo4BgBhximz", "CwLAIPxB+opBwlFrkhxTcBEH8IP7hTwoIABJi5Qo1",
  "NMFFIOEotckOKcgIAAI0ON8b43nBu4PwAAE0fClgABh5im0", "DWAAAR4cb43xvcN+H+qlgABhYimz", "Bog/EH4g/ggfxClgABhYNoy", "0QbiDcxSG5Eg3kH9gABg2IoR",
  "FDkCkH8g/MJB/IP0IEOHjsABJjYElV", "GmEhw/4fpw/4ftBOHjsABJi4Np0", "BuQKGN8b43nBu4P88agABh4Cmz", "FgqH9D+ofpQ/QixbWe8ABJj5Mo1",
  "B8AwCD8Qf6IP6IH9MAgBNHLND0gABiaQp1", "aEBgIPxB+IP4IH9MAgBPFND0gABh4Np0", "GmAg3EG4AAI8JDclkG8g/gCAECQH0gABhWooT", "Nof0P6h+mg/T0gABhWDoy",
  "B4VD+h/4UP6h+hCgqZoTsABJk6Mo1", "24GgAAAkjjfG+N3Bu4P8UFTNCagABkZCm0", "BpQY/x/j94HB+OEmkgxBEBFTNCagABj4NpT", "cBgIPxB+AAAnIg/ggf2WFwdCagABkaQpV"]

private def bank41 : Array String := #[
  "uAAABNHQAAJMON8b43nBu4P8cewiP4xAdYBl5im1", "NOAwEH4g/AAATxEH8ED+ewiP4xAdYBlYDpU", "GkoAAEuHG+N8b3Dfh+giP4xAdYBkYimz", "BgUBQAAASEHG+N8b3Dfh+oIgiOLVAdYBlxim1",
  "GoiwP1gfmD8MB+IgiOLVAdYBlWDo0", "DYBQcP+H/D+ZaEiOCpN+SHFRoBeB+OEmkgxB8BnKAgBPFQRBWyj5QHOGBm4NpV", "DBgQ/If6Q/pB/TlAQAmQ4oIgiKPlAdYBl5wpV", "Kof0P9of40D/AAACmKgiCI/lAdYBlaMo1",
  "G1Q/of0P00H6EoiCI/lAdYBk2so0", "BpDchuAABLQQAARaBIb8sg3kH8AQAhOAiI/lAdYBj5IoT", "DSG5DfxQAAReBIbiDcQfwBACFIC/lAdYBi1IoS", "bELQ3ob0N9BvBgoAQrAVAdYBh0DmR",
  "dgHYCYIQH7DoD8bAAWHCBi1qqV", "B8B8CwjDLbAAWHCBiVGqV", "7AOwEwBA/W8EQAVnQf7YAAwCBhzEi1", "BpYBYEwMDA/GB+MD8wCBhSDlU",
  "DBjBiD8Qb5w3RvZgwPzBu4ACgKBh1pn1", "BowYwYg/Ib5w3RvZgwP2G6gKBhXpl0", "MEMBwwGIPxBvw3RvjnmOlYZWBSRgfmDcQAskDKBi3Jn1", "FBnmCA/SBvvg3UG6wN9AAkDKBiTmnV",
  "GJgxB+IN+G6N3PMdKwZWBWXPMdKwysCmMMD8wbmAAYDKBiZJn1", "MJg5gxB+IN+G6N9AAAKEKowPzBu4AADKBh3nnV", "0F2IPxBvw3RuAAAUYRgfmDcQAXQFKBi3nnV", "GAGAwYDEH4g33hujeGB+YN3ADQFKBiVpn1",
  "FAUDFAwQH4QN98G6g31GBuoAAFKBh0ml1", "MDBjBiD8Qb8N0by3giACsreCIAKkIwPzBuYADgKBh1pn1", "DAwYwYg/Ib7w3RvKsowP2G9gAAKBhXpl1", "BvYHYAwWKKODSCUxE1HIhA54KBhSklU",
  "B2B2AMAQP80H+AAAFJGB+oAClABhzEi1", "dgdgDBZtgAABREAAApoNgAFABhaElV", "N+D4DCSTXxVABg3ElU", "DRB+IPxB/RA/jDFABg5Qoz"]

private def bank42 : Array String := #[
  "JguH/D/jh+SipwlHwQwpZALwPx0m0SDEVgc0Bsb4ChQ1kaNp1", "bYXD/h+Rw/iDwfxAg2N8CQBi2jp0", "BMFMAwJYP7B+lg/sH8gMh4DhxJjyDlV", "BgYAAAFEWQiABGIFhuw3AAATIWG+2D+QGQ8CQBiyCh1",
  "NcBB+IPxB/RA/lg1GQ8CQBiZQo0", "Btw34b43RwbuD+lGQ8CQBiWCmz", "NEH4g/EH8ED+48CQBhYDoy", "BgajAGIP3B+oPxuXBpiHEl9FMR//yOQKMRg/kBwtIgCBjYvqV",
  "G8PxB+Q/Ib8N1BusD+gYH5g3tIgCBiVpn0", "MDUYA1GAOQfuD9Qfjc+DTEOJK6KYj//kegWIwfqABIgCBiXLqV", "N4fiD8h+Q3VxvQ3sH4wPzBvIgCBh3Jl0", "BIcPxB+Q/IbreEQAUnhuoN0WB+MD8wbqAAkHCBiUmn1",
  "UAyKAMigDiB+8D9oH4zQaQTqKYi6vkQwEzqAgMFEVgfqAAcJCBiXuqV", "Bw/EH5D8hut4RABTHhuoN1gfreCIAKyt4IgAqiMD8wbr4AAgCBiVpn1", "DeH4g/IfkNwAAChDjehvYP1dRgfmDdQAAgCBh3pl1", "3wfhA/kH4QN1vCIAKMJwN2gbsrYD9YG4gCBhTmnU",
  "YDIwDIwDkH7g/UH6DNBpBOopiLq+RLAYhh/IAGAsBh3uqV", "eD8IH8g/CBuAAAUR8G+g30MB/IAaACBhzljV", "DeH4g/IfkN+G6g3WB/qMD8wb6ACBhXnnU", "HD8QfkPyG4AABSeG6g3W8IgApKwPwAAChCMD8wbiBg6HnV",
  "N4fiD8h+Q3V4bqDdYH7KMD8wbiBg1nnU", "34Pg4b8N8buDdwfiBg2Cmz", "NglgYfsP2H6wP4RBBCEEAwhTBIAA1i4Do1", "wDBrIRAAiyAsN2G5DDcAABNGwfuStgAABiSCh1",
  "BsNy4NMQ4kvmpiP/+RbARmg0gnTUxF1fItgMNz4NMQ4krmpiP/+RbARwaQU1MRNTyLYDStgAABh5Kp0", "GCMjAABXHVkIgARdAWG7DchhuAAAmQ2D8QtgAABhyCh1", "Gqw3Lg0xDiS+amI//5F8BGaDSCdNTEXV8i+Aw3Pg0xDiSuamI//5F8BHBpBTUxE1PIvgMtgAABhYqp0", "DTAwUH6g/lB+ODSCUxE1HIwgNKAWElT",
  "KChjljgZh0vpNv98QmgEw4MdSbXR4hNALnjgZh0rpNv98QmgHgcGUm00OITQDxGFAAeBJiZjqV", "NzPB/4P+H88D8cGTaaDEJ4BmAQAmioACQBhWsp0", "PA8HDfhvjdHBu4PxAiMACQBi2Cm1", "Myh/Q/AAAKI0P5oH44NoKbETUcjSAzAIATIdECoACQBiaMp1"]

private def bank43 : Array String := #[
  "BqJQ/of60P7Qf0wCAE2HQ5gFABiWDp0", "BoAAErgaG9DdG9KoN1B+ODRMRMQyNoC5gFABh2omT", "0huQ3yFIb8SDeQfwBACFkAshEACN4C5gFABh4ooS", "GkNyG5DcgQbiD+AIAQtgFkIgARxAVABg2IoR",
  "BhQIPxB/gg/hB/JpIN8ABJi4DpV", "NkLB/YP2H6wPyJBsgABh2Do0", "NkGQiABHHG+NwAARxxvw34fpsgABhVCmz", "IPxB+gg/ogf2RkyHEACcmD4EgABiZwpV",
  "bQ/ofpQ/mgf2AAAJoj4EgABh5so0", "ExGTIcQAJ4shEACPoCw3Yb4AACPoCw3VQpBwZOLdmhxUhAGwfuaAkgABiSCh1", "UgAAKI0P6H+0P5oH9gAACZC54EgABh5so1", "Buog/EH4g/ggfyRkyHEACbD4EgABhYNpU",
  "bQ/of0P7QfyUsgABg2soz", "0QbiDdkIgARUEhukg3kH8AQAhvALIRAAiFAMgABg2IoS", "Go3Ru4qN0UG6g/gwUAIcQCHAsgABg4ImR", "FAwxBA/I4f6D+sH5mgFpkUGBjzEi1",
  "DRB+Q/ofkN8b0N0f0MP2G+gFpkUGBjVpn0", "JAyQMjkH+P6H+MTD+zgAUmABi3LqV", "IPyH9D8hvjehuAAAURUH+mD9hvaQAmSQBi0ln1", "Bog/If0PyG+uN6G6g/MH7DeQAmSQBiXJl0",
  "kBB+Q/ofkN1vCIAKTjehuig/MH7DcQwASekBi0mn1", "MDCCB+t4IgArPD/awfiGACSQBiTEi1", "DQgfyD/QfhA3W8IgApjw3KBvrUD+wbmACSQBhzmnU", "NAQfkP6H5DfG9DdzzHSsMrApKg/MH7DcTQAGhkBi3Jn1",
  "oGBhBA/I4f7WD8RwBQasBizEi1", "BA/kH+g/CBuAAAUx4b6DfRgfiOAKCQBiTljV", "0QfkP6H5DfG9DdQfkpg/YbuAKCQBh3nnU", "IPyH9D8huAAAUnG9DdbwiACkqD8AAAowmD9hvoACQBhaHnV",
  "DRB+Q/ofkN1cb0N1B/SmD9hvoACQBhVnnU", "GkNyG7IRAAjUCAACPgkN5BvIP4AgBAPAFkIgARSgGQBg5IoT", "YRhBA/44f6D/iwf6GADmABiTEi1", "BB/Q/Ifo/Ib0nGgQAp4ON0bxg/Yb6CAEmABiXJl1"]

private def bank44 : Array String := #[
  "QP9B/IP1B+EDdbwRABWeG+g31Wwb6Wkc0GABjTmnV", "Qf0PyH6PyG+N0bkaYP2G+lpHBBaABj1nnV", "ED/QfyD9QfhA31XhvoNxgf6WkcMaABjTljV", "CD+h+Q/R+Q3W8EQAVnG6N91MH7DfS0jggABi1HnV",
  "aQ3IbshEACIYCAACLQJDeMmQ4gAT4ZBvIP4AgBAdAFkIgARZgG0jggABiZIoU", "GgAAi8CjdG4AAIigKNxFUG6g/gwUAID4AgAAi1AMjggABh4omT", "DSG5DdkIgARHAQAARiBIbiDcQfwBACBCALIRAAi3ALggABhVIoS", "BswqN0bkgqN6G9D+DBQAgRgC5AogABg1ImR",
  "GkLyF6LyUBaF9Deh+AWAkQ", "DcXovYfonMH7DdheAVhkv", "BuL0XsP8cBUTmD9heATBju", "BuL8TgAMKEAHE/C/h+ARghN",
  "GovROicheQ3IflGAKAVAkM", "BuP0TsP8b4vxOAThkr", "BuNyH/D/h+ASjiK", "ah+fy+Tx8AnQp",
  "ah8hOQvIfxcAiQI"]

private def bases : Array ℕ := #[
  0x80080008000200010003004412003002058504222,
  0x400080008000200010002014012003002058504222,
  0x4009000200010002004012003002058504222,
  0x404000800080020004411003002058504222,
  0x8004000800080020004410003002058504222,
  0x4000100080021014010003002058504222,
  0x40004000100080021014010003002058504222,
  0x4004401000100080021004010003002058504222,
  0x4000004001000100080021004010003002058504222,
  0x8080020014011003002058504222,
  0x800008080020014010003002058504222,
  0x80010000800008080020004010003082058504222,
  0x80020004010003002058504222,
  0x8000100080061000210002082058504222,
  0x20080008000100080061000210002082058504222,
  0x100000000000000800100080041000210002082058504222,
  0x100000000008080040000210022082058504222,
  0x2000100000400008080040000210022082058504222,
  0x4002000100000400008080054000210002082058504222,
  0x2002000100002000008080044000210002082058504222,
  0x4000000002100008080040000210002082058504222,
  0x4000100000100008080040000210002082058504222,
  0x1000020000200010080050000210022002058504222,
  0x40000200010080044000210002002058504222,
  0x2000800040000200010080054000210002002058504222,
  0x1000200010080040000210002002058504222,
  0x100000800800002000104011022082018504222,
  0x80008000100043000104010022082018504222,
  0x40008000100042000104010022082018504222,
  0x80010000800100002000104210022082018504222,
  0x20000800100002000114010022082018504222,
  0x80000800100000800020003000104011002082018504222,
  0x10002000040004800020002000104011002082018504222,
  0x4100004800020042000104010002082018504222,
  0x2000100000800020043000104210003082018504222,
  0x100000800020042000104010002082018504222,
  0x100002000108000800020002000104010002082018504222,
  0x80002000004001000040006000104210022002018504222,
  0x2000100002000040004040114010022002018504222,
  0x20001000040004000104010022002018504222,
  0x4000000003100040004000104210002002018504222,
  0x100004000100001100040004000304010002002018504222,
  0x10002000100000100040004040114010002002018504222,
  0x2000010000100040004000104010002002018504222,
  0x40004000104010002002018504222]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let text := (if k < 22 then (if k < 11 then (if k < 5 then (if k < 2 then (if k < 1 then bank0 else bank1) else (if k < 3 then bank2 else (if k < 4 then bank3 else bank4))) else (if k < 8 then (if k < 6 then bank5 else (if k < 7 then bank6 else bank7)) else (if k < 9 then bank8 else (if k < 10 then bank9 else bank10)))) else (if k < 16 then (if k < 13 then (if k < 12 then bank11 else bank12) else (if k < 14 then bank13 else (if k < 15 then bank14 else bank15))) else (if k < 19 then (if k < 17 then bank16 else (if k < 18 then bank17 else bank18)) else (if k < 20 then bank19 else (if k < 21 then bank20 else bank21))))) else (if k < 33 then (if k < 27 then (if k < 24 then (if k < 23 then bank22 else bank23) else (if k < 25 then bank24 else (if k < 26 then bank25 else bank26))) else (if k < 30 then (if k < 28 then bank27 else (if k < 29 then bank28 else bank29)) else (if k < 31 then bank30 else (if k < 32 then bank31 else bank32)))) else (if k < 39 then (if k < 36 then (if k < 34 then bank33 else (if k < 35 then bank34 else bank35)) else (if k < 37 then bank36 else (if k < 38 then bank37 else bank38))) else (if k < 42 then (if k < 40 then bank39 else (if k < 41 then bank40 else bank41)) else (if k < 43 then bank42 else (if k < 44 then bank43 else bank44))))))[i%32]?.getD ""
  decodeSaturatedCell 21 i (bases[k]?.getD 0) text

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 7 k E (witness i j)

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
private theorem page11 : Segment 1408 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page12 : Segment 1424 1 := by
  decide +kernel

private theorem allRows (i : Fin 1425) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append page0 (append page1 page2)) (append page3 (append page4 page5))) (append (append page6 (append page7 page8)) (append (append page9 page10) (append page11 page12)))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 7) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 1425) (root := 1424) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3,4,5,6,7]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance7

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance7.complete G conn distance cap floor ordinary atA atB near
