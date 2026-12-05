import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

namespace Erdos64BoundedCycles

open SimpleGraph

theorem adjacent_positions {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (geod : p.length = G.dist a b)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (edge : G.Adj (p.getVert i) (p.getVert j)) : i+1 = j ∨ j+1 = i := by
  have diff : i ≠ j := by rintro rfl; exact edge.ne rfl
  have d := edge.diff_dist_adj (u := a)
  rw [geodesic_position p geod i hi,geodesic_position p geod j hj] at d
  omega

/-- Every position on the shortest path between the two exceptions has at least
one outside neighbor, including its two endpoints. -/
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

/-- Even-indexed path vertices have different outside neighbors. Both those
neighbors and the path vertices count toward the total order. -/
theorem order_of_marked_distance {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (unique : UniqueCommon G) {a b : V} (p : G.Walk a b) (geod : p.length = G.dist a b)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) :
    p.length+1+(p.length/2+1) ≤ Fintype.card V := by
  classical
  let K := Fin (p.length/2+1)
  have inside (i : K) : 2*i.val ≤ p.length := by have := i.isLt; omega
  have existsOutside (i : K) := neighbor_off_geodesic G p geod floor ordinary (2*i.val) (inside i)
  choose f separate adjacent using existsOutside
  have injective : Function.Injective f := by
    intro i j eq
    have dist := outside_positions unique p geod (separate i) (inside i) (inside j)
      (adjacent i) (eq.symm ▸ adjacent j)
    apply Fin.ext
    omega
  let P := p.support.toFinset
  let D := Finset.univ.image f
  have independent : Disjoint P D := by
    apply Finset.disjoint_left.mpr
    intro x hx hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact separate i (List.mem_toFinset.mp hx)
  have total := Finset.card_le_univ (P ∪ D)
  rw [Finset.card_union_of_disjoint independent] at total
  have cp : P.card = p.length+1 := by
    change p.support.toFinset.card = _
    rw [List.toFinset_card_of_nodup (p.isPath_of_length_eq_dist geod).support_nodup,Walk.length_support]
  have cd : D.card = p.length/2+1 := by
    change (Finset.univ.image f).card = _
    rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
  simpa only [cp,cd] using total

theorem distance_at_most_thirteen {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (unique : UniqueCommon G) (cap : Fintype.card V ≤ 21)
    {a b : V} (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) :
    G.dist a b ≤ 13 := by
  obtain ⟨p,_,geod⟩ := conn.exists_path_of_dist a b
  have count := order_of_marked_distance G unique p geod floor ordinary
  omega

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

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

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

/-- Exterior names run in first-occurrence order. A set bit joins the ears
at the corresponding pair of consecutive path positions. -/
def earRank (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => earRank mask i + (if mask.testBit i then 0 else 1)

def earOrder (d mask : ℕ) : ℕ := d+2+earRank mask d

def earEdges (d mask : ℕ) : EdgeList :=
  namedPathEdges d ++ (List.range (d+1)).map fun i => (pathLabel d i,d+1+earRank mask i)

abbrev EarSeed {V : Type*} (G : SimpleGraph V) (a b : V) (d mask : ℕ) : Prop :=
  ∃ xs, Placement G a b xs (earOrder d mask) (earEdges d mask)

theorem ear_search_conclude {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d mask bound total root : ℕ} (distance : G.dist a b = d)
    (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (seed : EarSeed G a b d mask) (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness)
    (labels : List ℕ) (within : root < total)
    (start : checkedCopy (earOrder d mask) (earEdges d mask) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨xs,placed⟩ := seed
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

namespace Erdos64BoundedCycles.EarDistance4Mask0

open SimpleGraph

private def bank0 : Array String := #[
  "OYCw7AsIYDcEcPCQYBj6Qp1", "N5gLDsCwhgsEcPCQYBjZPo1", "3sDj4OIwEcPCQYBi5Qp0", "0OA8CwA4DLBw8NABh3uoT",
  "N7A4+Di8NABhXmoy", "BngHPAfGxcIEHFFHqKANABiYGqV", "Bo2AdhzBMB8BkGHwCigBwApiRijU", "Co8B8dhYGCICIgWqKANABh2CjU",
  "DYRwAAkQpgMLAxcKANABhYPoz", "NZUwGFgYuNABg4voS", "DWwHCYGwMMNABg4Onx", "NeCiweBNABg3Gnw",
  "NLAWBCwNABgzjnP", "HAxwOw2DDHgsFDjzFDt5ujABk4GqV", "DbDsMwmDYGgMLwJDFDsNEABjXijU", "EwWHYZhMAAABSbwGgMLwBDFDkFgApjxijV",
  "Cw4+NiwAAAKI+GQMZBaIYocgEABjWCjV", "G3ewGBhDBqYocgEABi4On0", "GrBzBTAMBgocgEABiZNoz", "BthWBgwcgEABh4Noy",
  "DcwFBQRiwEABg3Lmx", "DfBhiYEABg3Gnw", "BMAMAMAwGA+AaDD4BQTDAbLAApkRijV", "LAMAwMGEUBigaICIgWqCYYDYIABj2CjV",
  "BqsBYOfHgAIY2E4CYYDYIABjZvo0", "CkAABSZUwAAKSuBw58eAAgQ8VEgYDYIABi5vo1", "BqqsBYQIACDDYTgoYDYIABi5OoU", "GrgcOfHgAIUPFQYDYIABiZPoz",
  "GrgcQIACHDxDYIABh3GoS", "a5+AAQEEwg+gAICCYBgDYIABh3Hnx", "ZgEoBxgZgHAYRgqKGgABi5wpV", "BuYBUBxgZgHAYQqKGgABiZvo0"]

private def bank1 : Array String := #[
  "UcAYUBkcAZhsGwAABBwRQM4NoNcDUwDcUMWXgABjVjm1", "CkAABRHMDYwMwDgMJxQz3gABi5vo1", "N12CYNgUGJQz3gABiYMpU", "N2CYNgUGIz3gABh3soz",
  "3MAwgQAEPBMKj3gABhXuoS", "DcwDCD6AAgECYRHgABg4Onx", "OwDnDAAEZ2AcDmDYM2KQwzw8ABi5Qp1", "07AOUMAARR2AcDmDYM2Iwzw8ABiZwpV",
  "BocBhwHGAAEcegY6DjIwzw8ABiXso0", "DQAARIcwDCBAAQSBMJ8MAARkEzw8ABh5OoT", "EwGEwGEZPh4AAnIAACc3gNBl4DghkgAApixijV", "FgxYMRk+HgACaIAACaLQZAmQWuCGeAABiWCjV",
  "BoAAI8OYBhAgAIPAmE+GAAI+DGT4eAAJ4iGeAABh5OoU", "0AAERBzAMIPoACEQJhAAAiECSmeAABhYunz", "GgAAiYOwMQIACEwLE+GAAIjA+AABg3GoS", "NUXYGIPoACFQLEUKAXGnx",
  "G3C8XDwAAB5ICAXnnQ", "aRESBYKAWnnP", "aYeBgASjju", "GoAVIlt",
  "HYEwGgZgxWAkjz8cnVfiHsBnYtnV", "NkMYE1QZwAaiYW4Ejz8cnVfiHsBm4soU", "BqAbmAYMB5YOFhUdkODzDEVfiHsBl5npV", "7AmAAAAojuGDFYakeYcnVfiHsBm6NnV",
  "DfgsNUYy4keYcnVfiHsBmXtnU", "Brhlg4WERIEeYcnVfiHsBl4npT", "G3BYEOBhoBAYcnVfiHsBlSjjy", "3hUGcAGiCxdAcnVfiHsBk3soR",
  "DdgUygA0waEMHVfiHsBj2pmQ", "BvgIAAGqDmgxfiHsBi0mlP", "1TWcAGuDxxCHsBh2Lmu", "DAoGPMDAykEwRDsDY3EHsBnZqqV"]

private def bank2 : Array String := #[
  "FQN44pgsMFTQaABjXto1", "1wRNOiwoTAMFTQaABi4wp0", "JgZ5uEwOCMBYIImAaABjZPo1", "1iM3wa6+AAoimoWCgmAIImAaABi4Kp0",
  "YRm+DXXwAFJjN8GuvgAKYpp0WFCYDhgmAaABi4wp1", "aqSpp0WFCYBgmAaABiZvo0", "BrDEMAmAaABh5OoT", "HwPgfA+BMCYHKZoAOMFTFABxg8AAGpAvBw4IIAZgSBjUnlV",
  "NgFgNgFgWCwGBgpgBQArOuCKAaABiSjj1", "2cAACeMZ4AAJ4sMQwCKAaABh5OoU", "aSsMQwKAaABhYtnz", "G5kYaABg4uoS",
  "BuZaABg2jnx", "BroAB3guUzQAd4JhaABg2rnQ", "BOBs4B7BsAAA4IFTKADbgWHAwuRhwKASBjaJmV", "2oNqA/DwAAHDAqZQAbkDRlDChhwKASBi5pmV",
  "1OA6cA+wOwBgkpmgA4oGSABuwLGYBhwKASBiZqpU", "aqB/B8BhJTNABxwMkADegc2BwKASBh4KpT", "38D4JgmBTFAByQPAABvwLwcKASBhUnlS", "FhYOAoH4eAAA5YFTKADQQFjFMBQAlLCkgQOAOBi4JmV",
  "sLBwo8PAAAc0CplABoYDimAoASRUwAoAVlhSRYV4ABi1JmV", "BYWDhCLnjwACs74eCmKADngQADRQHAAAJYqsKSBB4ABiWJlV", "b+B8EwTA4cXDwcSBB4ABh5npU", "DQQAgsLCgiIkBB4ABhTjpT",
  "3YLCwsDBTAUAJUNL4ABgyjjy", "JoDuaA1DaD2Cgw2DbKKAASBi3mp1", "RmoAAKzCcoue/AAKzvwfAYUUzQAdkDRAA08BzYLKKAASBiYKqV", "38D4PwPgmCYFMUAHbA8AAGogLwcKKAASBh0nlU",
  "QAgBACCwsKCIiQUp4AABhzjqV", "N2Cw2Cw0NAwUwBQAoiqp4AABhSjj0", "aAABKhYc/AAIDAsVh4AABg4tnz", "DeVgAAIFAsVgAYNnS"]

private def bank3 : Array String := #[
  "3HPwACBwOXHrGIFApjXNnx", "3EhcuLGIFApi3tnQ", "GgADiQFTFABxIDxxxGIFApiXLmv", "0sFIIIlAphVqmu",
  "2DYDC4LgzwyI08AxxAOBjZvqV", "2YJgz4PgMBgoY8AxxAOBi3mp0", "0cAcCiMCMDQWAxxAOBiTjnz", "NgNgWCwJgMMTGeArZAOBi6Pp1",
  "a2A2BYLAmAwxMeArZAOBi3mp0", "BpYBYDFhHBqrZAOBiXHnz", "C8C8DiYgACcza4cABOTgmEAAnNwKf4DJAOBjXnp1", "2A2BYJgJgMTCAATRYtxTwDJAOBi6Pp1",
  "DSwCwGAAAE8WuDAATxsI4AAAE6HwDJAOBiZnn0", "NOA4MJeJQ5TJAOBh2nnz", "GysArADBBAA3cBYjJAOBh4qoS", "BsuAuAYQQAN5AcjJAOBh1DoR",
  "3JgmBgAA3sBUJAOBhUmlQ", "G2FhoOBgyjjv", "ewHsAMEwDAWAwKjgPha8ABkaQpV", "b7AewAwTAMBYDDjgPha8ABj5vo1",
  "G/gfgGFgYHBjgPha8ABjZwpU", "Bv4H4BhYGBwYPha8ABi3joz", "NLALA4XA4fCgAccCPha8ABi3moS", "bAjA7C7awDawDsOiABokA46fHvFASBj1GqV",
  "NhgOwsDDtgO2A3YAAA0WAVCfHvFASBjUnlU", "FJlOEfAACkjAMFgEAQKZQAaNANDCmFAB4gsSHvFASBi6JmV", "GqjAMFgEAQKZQAaPANDCmFAB5gsSHvFASBi5JmU", "BhMGhoRgRgCCwCDzIe88ABjTjqV",
  "sCwsLA4OLjdFIe88ABjXHqV", "ODjjhQ0iIVFIe88ABi2nqV", "DeDgUFCwsFMAUAKEJLIe88ABiSjj0", "BSVYBWAsBgsJgYhHAACRgmOA+88ABjZvo1"]

private def bank4 : Array String := #[
  "NVVgFYCwGCwmBgAACSgqaAAAph5PoU", "1cBcDgw4sMhHAACTg6AAAphYPoz", "auAuBwYcWGSKpg4voS", "2YJgY2BiD6ABwICpg4Gnx",
  "BthYZ4Ypg0Gnw", "N+D4FMKAD0gQABwoCkKpgxijP", "cDDA6DMAzMA2DcA2KEUmw0AQBjYGqV", "0MDTANwDNwDjBYEUmw0AQBi3noU",
  "IwHsCwaFBAACknoBnoBkTDh6kyAAQBizjqV", "G7B0FwK2BgYWFCkyAAQBiSjj0", "24LgGBUmcAGrwC4UyAAQBh4spT", "E/AHPwBmAuAaweCwMYYEKeeL0AQBjVqnV",
  "TATAhFgABNG4GuAwAFZ2MFgRTyw0AQBi3noV", "XBcCQQiMAAKzrgYGGQUKeSAAQBiSjj1", "0AABMhhFgABMhuC4BgVJnABrcAuFeSAAQBh5spU", "NZdDQMFSZwAa5ANFSAAQBhYMpT",
  "NKCYJgUygA12AWKLAQBg0mmS", "BswTBmwMQfQAOdAbAQBg4Gnx", "DbCwTwzgQBg0Gnw", "b8HwAADoQG0UQBg2CjP",
  "EX0ADowGD6AB0YC59AA6MBeQAOjAVPZwAbDAK30ADowF6ABsMA2KkY8Bi0Gnx", "gwDzAtwcGNjzAAANigFTCgA9FQMcfQMASBjUnlV", "NqgMOAw4DMKwScfQMASBi3so0", "G2Fh4KkzgA2SAWEfQMASBiYMpT",
  "oCgjAGAYBgzAagAbLALGKWUFg4SBjVqm1", "DCYHBwa4DAAVneAADZoBUwoAPoVBSygMASBi0nlV", "NAAATxjJ8PAAE8RgGD4PgUygA2eAXBgAAP4TCygMASBiZpmU", "GkpgYBAECmUAG0QDRgAAeILCgMASBh4pmT",
  "4OBQUHgeCiwoTQ8qDQABi5mqV", "BqhUDDBYBYAggg8qDQABiTjp0", "CYDAwMPDYGGJjzRKDQABi5mqV", "NMJgcHDi4eBXRKDQABiXHp0"]

private def bank5 : Array String := #[
  "xYUUAAAFJa4GAApJERIAAAFMRGAtClZwBkaHp1", "NYsKKFSIiQJRGAtClZwBkWnp0", "BtGhkGQGBgpgFACfDymAtClZwBjyjjz", "TAYTAYODhsDUADcIBxHBFBoVpaSBk1qm1",
  "C4HC4HAoCga4DAAVneAADcYBUwoAPGBUHBFBoUraSBk0nlV", "JQJQEwEwNQFBQRhwRyxNClZwBlYrm1", "FwOFwNcBgAKzvFw8COCGBNClZwBk3no1", "E5Ro+H4AArMZqAACszpGT4fgACs7kGQGBgpgBQArjq4IoNClZwBkSjj1",
  "aAAAnQzBMDGwMPhgACKQNgIoNClZwBj5GoU", "BvLMEwMbAwAACKwNgoNClZwBjYmnz", "2wsM8MfDAAEWgeNClZwBi3moS", "NsLDPDHheNClZwBi4Gnx",
  "34PgAAD5gQABxMAqYUAHzAwAAeeAilZwBiXijQ", "GhAEFQoAA4qAZEFlZwBh1CjP", "GqZQAb3AIABvcAlwLZwBhWolu", "1TKADfIB8gVwBg0Glt",
  "BthYAVBks", "BohwASkkL", "tgO2AyMAhgLBidRTQpKRukY+J0+ppaNpV", "22A7YDIwCGAsGLRTQpKRukY+J0+po5snV",
  "28DvAyYCMDjJTQpKRukY+J0+poZtpU", "NvAyYCMDjLQpKRukY+J0+pn4MnT", "GqYApgEYFBYApKRukY+J0+pnWKmy", "BDAZMATARgWGaa7Qo4ZWkY+J0+ppXHp1",
  "NMA9MAyYDDAGDZjRTQo4ZWkY+J0+po6Op1", "N0wD0wDJgMMAYJhTQo4ZWkY+J0+poWnpU", "JgMmA4YAAAApIMA1wwAEiEwYjFNCkpWkY+J0+poZsnV", "BpMBkwHDAKgwAAAEmEwYlNCkpWkY+J0+pn5Mm0",
  "aWBlgcYAYDXDAASoWMtCkpWkY+J0+pnWsnT", "BpYGWBxgBgcrGSkpWkY+J0+pm3Mmy", "DAAwCDwA8AyBMHDgo4salK0jHxCepn3roV", "DMDzAzwOPjfA24MpRwYUlK0jHxCepn4voV"]

private def bank6 : Array String := #[
  "DVYBWA2CYJgGAcBwnBlCTAsBjZopU", "GrgLgeFhYGBQURlCTAsBi0DpT", "NPAPAMDBUAYCgZVCTAsBiSkkS", "1+AfgNwAwDDiTAsBh4Lnx",
  "DYQIQOgGBiTAsBh1mnw", "30D0BMAYMsBgzFlv", "0B3YB2YBzB2CwZgUFFpxgaABiaIp1", "Bo0B3YB2YBzB2BgUFFpxgaABiWop0",
  "DbMA5gxgMFQNgKAhxgaABhykkT", "bYGHwJgZgAAeQnXIBcQJgaABhXFly", "sLAWAFgFwMODDAxxjQABiaQo1", "DbCwFgBYBcDDgwxxjQABiYHo0",
  "wDBrAawBMAzATAxYeGOHwADxjYPo1", "I0kAAFZdgHYDVYBWA7A2BjwxwgADxi4Gn1", "Hh4KAwGBgqBwUG+GOEAABiSkkV", "aYGD4D4GwZYZwSmOEAABh4voU",
  "BtgYfAAABLha4YACXCmAMGYAAHuCdcgF/AuEAABhZFlz", "3hgIBFWAwRAAA+QTrkAsEBEAABg2lly", "bEEQeCcIQAXmoR", "b8HwPA4ZQATDnw",
  "GvA8BweKARijP", "XwDXwD45gmDgwtGaOsEKFApk4MnV", "DePjmAmAOClYAzQwEKFApj2Km0", "NMAbTAGYYYFGGAAAAUm8ZpZxwFApkYMm1",
  "NawDawDYxgGBrgYACiLHEZpZxwFApj2snU", "NYBtYBsbXAwAFJGAYGuBgAKYscWjNDBwFApj2snV", "NawDawDY1RgGAlY4jNDBwFApjXMm0", "0weDeD3AGBhwsNDBwFApi5Loz",
  "NYkPoDDKODBwFApiWroy", "N9A9AmAwxwFAphzFlx", "MMw5g2GB4DMMcOJGGGJKd4Apk2rqV", "DZg5g1gXAmDjAAARROuQC3QEwwxJTgApj3Fl0"]

private def bank7 : Array String := #[
  "WHYbg0AAABSWuBgAKTYMEIAACOJ1yAW+AuBjQABh6Fl1", "G2HYbg0CtgwQgAAIkJ1yAXCAuBjQABh2ll0", "bYdh5gZMCweBjQABhZQoz", "bx7Alg4CBjQABhYNoy",
  "N7A7AbAWBhjQABg3moR", "Fh2HGBGAlqwfYBABi4MnV", "4+OYNmDgwtWCwBABiWLnV", "GkwBMAGBMBwUrAWCwBABh2Km0",
  "oahrgJBigYAACLgnXIBd4D6wWGjABi2ll1", "NMMwwwJwMMAwsKwWGjABiWsnU", "DDMNOAwwCAAARoTD1gFIEABi3toV", "DTDMMMBrgYACiJhYVgFIEABiWsnU",
  "wzDDAa4GAApIYDXAwAFMTCwtWCwEABiWsnV", "BphmGGAqGASmFhWCwEABh3Mm0", "wzDDADAAAAKSgAABThvWAVgABiYMm1", "DWNjGAYFWuBgAKCCxxWAVgABh2LnU",
  "DGxjA1wMABSRgAAAKYtcDAAUMFji1YNAABh2LnV", "BrGxjAqMBKorHFYNAABhWLm0", "BsYAAR0HsDsBsBYGGNAABg5Goz", "BsYAAR8H4PgeBwzNAABgzDoy",
  "DQhXgeA4HhcOMyxILexYcAgAB4ICAXijR", "sOw4wIwLAYJ1NPqwECDsBlaNpV", "2w7DjAjAsBgtNPqwECDsBk5snV", "3j45gmDgwtPqwECDsBkZtpU",
  "bxzBMHBhPqwECDsBj4MnT", "NJgCYAMClYCwECDsBi2Kmy", "C8UA8UA7CUDPAnDTTnKwEIDsBlZLqV", "2wsOLBjTnKwEIDsBk2rpU",
  "CGAyUAyUA24CU2uxgAKTWChpvvqwEIDsBlXHp1", "EwGTAZhym12MABREYNmNNPqwEIDsBk6Op1", "DSYDJgMw9RgmNPqwEIDsBkWnpU", "MMwwwAAACkhgNcMABKhMLCM0+rAwDsBkZsnV"]

private def bank8 : Array String := #[
  "aYZhhgKhgAAAS4TCwlNAA8Bh5Mm0", "axsYwDA1wwAEhBY4tAA8BhWsnT", "NY2MYBgMVji8Bg3Mmy", "UEsGOBYWBgoJARI18ngABi4Ip1",
  "BvwKCgeAeBlGvkAABh1jpU", "GvgPgAAAiMCYGAoAAAEsVBPkAABhSkkT", "JgcwcwcYFHGAVAGFaxZAADxi5MnV", "NWDsOw5gcOYGOKxZAADxiWKm0",
  "CkA3A7AM7AMzAOwLAzBQoxWLIAABiUGqV", "1cAzAMzAMAAEVgTAwqAAACXCoK2LIAABhykkU", "GmBhuAxwyrIAABhXLpT", "BRjQ4AE5mxocACctcGAAnNsBbANgUFgCghwAIDxi2Km1",
  "sGsG1wYACaNh2HMEwaxxKCJAADxiXMm1", "BUBlQGYUQewWCZighwsFABi3to1", "uAuBCLXDYACs6AACNQJgYVAAABKQVBVQRIAABhykkV", "DTAwAAATYWuDAATYdwBgY4AAATUERIAABhZrpU",
  "GsMUvQGGEOLIAABg2rpT", "a8HoHoEwGHi4ATFly", "sGGGBIASAXAMOPCSg0AdjxjaLp1", "sDFhcFwNwDcAGAYa4AAASRESUAgFjxjZll1",
  "BpgmmWA2BYJSUAgFjxi3no0", "bnGhoOgOgDAxQAABIhUAgFjxiUFlz", "QMAcmAYqAY2AbsBwwG2B0wfiyUGgDsBj3jo1", "GzAYGBgcDFhiyUGgDsBjXLp0",
  "FgwwwAAAUlrgYACkqBhnCSUGgDsBi6Lp1", "bYMMMKqBhnCSUGgDsBi2rp0", "axYPA8FQVBMBhgAAEjBUGgDsBiUFlz", "BAwBxgdgHsEKAdgih2GUHggsBjXjo1",
  "NYsFwFwJgAAATRwAACTgnXIBdcAmUHggsBi3Fl0", "BnDQNAAAAUlrgYACk2DAAACeKAAASkE65ALsgEygEAsBiaFl1", "bnDQNArYMAAAJkKAAASsE65ALtgEygEAsBiWll0", "NcLgfDAAEVwEAAEVwEwMKgZVA4zLEgt7F3QCoqgEAsBhykkT"]

private def bank9 : Array String := #[
  "G9gdgNgLAw+GAAIsgLHh/fXpmDSBl3moS", "GgGgRBoaEQOgOgDAxQAABIIFSx/h169MwaTxnUFl1", "tAtAeBoGgeCoKgmAwwAACQwKlj/Dr16YgTSBnUFl1", "BYdhtAsDIDIFgxuAAASKBOuQC8oBUsf4bH/XpmDSBn4ll1",
  "KwKwFgmCYBgODQAAJEKlj/DYvXpmDSBnXooV", "jB86S/AAFZjB9Jy/AAFZnLAAEYwGERgABWdAABGMBMDCoNVA4zLEgt7F6QCSqWP8OvXpmDSBmykkV", "NhLAACVD2B2A2AsDE5YAAjKAsWP8OvXpmDSBmZmpU", "bCWAAEuH4PgeBwzP8OvXpmDSBl0GpT",
  "DYRwAAkIIivA8BwPC4cZliQW9i94BAAD1IB8OvXpmDSBlXijS", "b8HwPA4ZWC4OvXpmDSBk4Gnx", "DQgCCQoRPXpmDSBj0Gnw", "2QkFBDjMsSC3sX1AK8C3pmDSBjVijP",
  "G1hmDSBiWqmO", "2jSBhVGmN", "3gjDSBhUnlM", "BMEsBLAMFgMTA5hlggAApjZvqV",
  "bYTgTgYcGWBhlggAApi5PqV", "BqwBwAcB8HC4BlggAApiXGn0", "BswSwEsAwWAxMFggAAph5OoT", "G2E4E4GHBggAAphXHoS",
  "TAwkDJA1QBgklcjvJAApkYDp1", "NgFBlBywShsikjvJAApj6Qp1", "a2AUGUHLBKCkjvJAApjXjpU", "YAAACkiwAsAxMDAwPgwABIhMUkcJAApjZuoV",
  "GjAqLACwDEwMDAAABJhUkcJAApi5On0", "aYDgDgZYYYPgwABKhkcJAApiXuoT", "DTAcAcDLDDDlcJAAph4Ony", "DTAw+BwcMOuQCxUAZAAphTllx",
  "B8BwKHh4ScB1hJaTHOANARkZmqV", "bMBoG+Ae+Ae4FpMc4A8BjYjp0", "CGgDcOMDjA68JDEMc4A8Bj5qqV", "HYBYG7BsEPAcAAAURkUMc4A8BjaRp1"]

private def bank10 : Array String := #[
  "G/AcHh4RIHa2HAABhYvp0", "GnASBkgbYAwWHAABhXjoz", "YZhkwHEwByYBnYB6BhcOGaABQBiXKm1", "MMwyYDiYA5MA7YDbAzDbhwwwAABh2qmV",
  "NHAxwOmCGAAABPEwwAABhZvo0", "BSAAApMqYAAFJKDKDrCMAAAEyExQwAABh5vo1", "Bqo4GOB0wQwThFz/gAE2EwAABg5OoU", "NKDKDrCMKUwAABg5Poz",
  "BpQZQdYRgAXDoS", "SYA+wCYDkwDWBYGwOBBsMwAK8Bj1ImV", "mwDmBwuAkAkCYNAAAkj8BxmWJBb2LMwBIEGw5AA8BjSkkV", "DRMAzAGA9QOwQwmDGw5AA8Bi3NoU",
  "NmAwMDBjLA5AA8Bh2rpT", "DsDsBjQYAE5rAWBYFgbA4UHwwAK8BjVImV", "mCYHC4CQCQGNAYAFZ0AACVCoHGZYkFvYs7AEhQfJAA8BiykkV", "DZgMDAwAAATxY0GABPFjLAfJAA8BiZrpU",
  "DbBhhglxOJAA8BhWLpT", "1iweB4HBwMUg65ALQQB8Bgzlly", "1sBsBYGNgY8Bg3Gnx", "Dj4/AMDnCocFBb4viQBkYMqV",
  "PDw0cAcCmCGB8MAARRcFBaFkABjaOoV", "0QECgKCsIwfDAAEcVBaFkABi3uoU", "DGA8YDjAzCoFggAARIQAACkuCgvN8ABjXNn1", "NagNqA0wOsIwfDAAEWF8BgACiKgvN8ABi3MoU",
  "IPdKcWN/wAKTB7pyixv+ABSRgfBjRsACksaBgAUkYA4AwEFBaJBQBjVImV", "bB7pTj+AAURg905R/AAKInA+AwABRFU4NAwlBaJBQBi1Dm0", "g90px/AAKYwe6co/gAFMTgfAYAApiAAAUxOAwY0DAApNx4UFo8ABi2Km1", "2D3SnFjf8AChDB7pyixv+ABQhOB8GNGwAKELGgYAFCE4DBW4UFo8ABiWqmU",
  "TAYIkAaJAGxgAAIqCoIoIxPg8BkXLn1", "Bph8HwTA8AwYIoIxPg8Bj5uoU", "BSZTwAAKSwEAQWEgYPhgACMgooIxPg8BjaOoV", "aqwEAQWEgYPhgACNgooIxPg8BjZOoU"]

private def bank11 : Array String := #[
  "TBMEHulSP4ABSTAwfQYAApLGWByMUF5yV2iWwVOBo2rqV", "FhYQe6VI/gAFEWGH0GAAKI7icSMUF5yV2iWwVOBoWLqV", "Gwe6U4/gAFMYPdOUfwACmLwPgMAAUx1eBwcOUg65ALYwBMUF5yV2iWwVOBnzll0", "DXxwABEYFsBsBYGNgYUF5yV2iWwVOBnZGoz",
  "DXxwABEoF4HgcM8MF5yV2iWwVOBmzDoy", "NfDAAETgThTgODLA4zLEgt7FtIAqgpyV2iWwVOBl3CjR", "14HgcM8MV2iWwVOBk3mnQ", "GyEhQggmiWwVOBjzDnP",
  "GqCgnBxmWJBb2LbwBWwVOBixijO", "bgADNwHgVOBh2JlN", "4DgsDA0BPBGgxRigoBgBi4GqV", "00A0Aw/AFAuBQOMyxILexbqAOGWABgBh1CjU",
  "azAFgTBsE4WwWABgBhZNnT", "BrYBwWHhURgBg2mnS", "JlcAasB2BgVwB2G4I0EhNHgABiTmqV", "G2GYLgWGYdgoHGZYkFvYt9AHBNHgABh1CjU",
  "3YDDYDgpNHgABhYKmT", "WB/gHgTIAATmj4zcgATm8DCRxSwBYBi3up1", "2+AfFQABNG+AmCcWAAE0YwODgxxSwBYBiXro0", "TBrgTB3BMgABPGM6AACkmE4cSOCABYBiYvp1",
  "Bswa4EwdwTiwAAmQqmE4cOCABYBh5vo0", "D6RcAATYV4B8VAAE2H8CYJxYAATYeODgzzihgGABi3ro1", "BtgDPA22AMwuCcWAAE6HTCcOPOSAGABiZvo1", "GDpEQACsmC4G4cCgcZliQW9i40Ac85oAABh1CjV",
  "DZkAAJiDsE4sAAJiCYbAcFRK5oAABhYKmU", "G7gGLuAMBgwxYZoAABg4rnz", "G9gTAMDFMWKAXHmy", "b0BgxmcIAYLnx",
  "GseChUAVDmQ", "BswY4GAABqQLgAUFlv", "B8BnwHsEUB+FhPBYppYRDsw6GjOBm4Mo1", "DYwMcA5gxwDjCMMwNLCIdmGwDOBl5tpU"]

private def bank12 : Array String := #[
  "DZgygOwmJjYPGgABhWspT", "BvYDDFaGgABg3Hmy", "DQDQJiAASloGghCUHNeABgBiXNp1", "LALAOBYNWCYkwFPeABgBiaOp1",
  "bOBOAAABLHYNgnCsPeABgBh5tnU", "DagqAAACRD4eFReABgBhWmnT", "mAJgJiAASYawlYAw9aAKABi3tp1", "LALAmIABKh24lwHNaAKABiWsp1",
  "2ThgAJcMoumAAlwgAAS4eOKsNaAKABh2nnU", "xQDxQDOCuAzBjQ6hwdGB4ABi5qmV", "NUNQywJIDMFCQdGB4ABiXKn0", "pMYEYAAAElBjCAAAKY5gCNGB4ABiXtnV",
  "GzBMExAAJOCrMTpwgAFCHYNGB4ABh2sp0", "mCYJiAASkF04QACkuZN8aABSZidOEAAow7A5owAABh3Np1", "BswTAAABKwVWPCQAKIzFS7BowAABhZtnU", "BshAAJaDKMgAEtB7AYYowUUwAABg3Hmz",
  "a2B4t4DYDgwwAYmoS", "BrwZA8FGYAXGoR", "acHIGHAAAHrA4AVijQ", "BnLAcsBsfGoMWHxzhmGGTJQxwsBk3qmV",
  "JgmAYNbAbAWBhGDDDJMBwsBj2mnV", "DbCwMHgeBwyjDDJMBwsBjXGoU", "DMAzATBsGwThAAAFJ/zDJMAcsBkaNnV", "a2A2BYeHhUQAABRHzDJMAcsBj4NnV",
  "BQEAApj2B2AMFICgAFMWGKzfMMmwAsBjXHm1", "0wMFwDgJcOAAAIcIAAfkCcZliQW9i9EAcMMmwAsBi4CjU", "NXAODcAYDgYYsMMmwAsBiZLoz", "DWgUOgMFDM4mwAsBh1joy",
  "BrwOEwY4GAABs4CAAEFBsBg0Flx", "GqCKDigAB4ICcZliQW9i9kAUsBg3CjQ", "BphmAAMwgEMFsBg2JlP", "NyksBgzjmu"]

private def bank13 : Array String := #[
  "JgGCYJiY7AsBFAHMDxjZxqV", "NvAjAvAw4JgcE0AMDxi4No0", "0sCYCwLiE0AMDxiYGpT", "mDpgNYMMCkAYKQLgmAQcMERXADAkpk4rnV",
  "C8B4HgeAMAcCcAcBw1wwRFcAMDxkVijV", "NjADAAAATxjAjC5gHFBFcAMDxj5wo1", "2YBgjLAABMhmCYuwFBFcAMDxjYwpU", "DZgGBlmCYuwBFcAMDxi5Qoz",
  "BkGQWDoDQToAQaCh+IrgBgBj5oqV", "bAbALAUDBFCw0jLB+IrgBgBj5mqV", "FgFgDB2BsF2AsBwbYMIrgBgBjaIp1", "04DgMPg8L4HBQMIrgBgBi0Gp0",
  "DZgmAYBwBwAAB1gqDKIrgBgBiSkkT", "G7BMGwY4WFgrgBgBh4toS", "b4WHglHBgBg2moR", "BgMYMYP4EQNgQxwwQgAtABiaGp1",
  "DQYDGDGD+BgQxwwQgAtABiWmp0", "afAIgaIHcGWAgAtABh1ijT", "asGsGYGAwRAtABhVIny", "CgMKA2gGAMDMJiIUsEHgyQBjWso1",
  "BpYBwbAxsDgyRIAEkbDiwQeNABiZupU", "acCh4Z4UMkSABLHgQeNABh3DpT", "BhkBkD4ITYAATn4BDHDDCANABh6Gp1", "DWGQGQPghNgABNH4BDHDDCANABhzDp0",
  "BsIsAAJ463BlwUCANABhVijT", "bmMeSABLh5aKNABg1jnS", "JgLAZgNmAxguCzsGbwHYABjXqmV", "LA4GwNsD0wY0JOwZvB4ABi5KmV",
  "wMMwzAeA2wHBjWPBvB4ABiaGp1", "BrDGxsEgbwUZhvB4ABh0Gp0", "NJAyQO4MOBhIPB4ABhVijT", "BvwfAMDDHFL4ABg3rnS"]

private def bank14 : Array String := #[
  "EMAQwA7AJkAASmqyyQAAkpi3up1", "jAIwGnwEyAAJI1OCQAAkpiXMp1", "DV8AXwCQgAEsYwGSeaABLGRAAEsbCQAAkph3LpU", "Jg4UA4UA0UA6CAASIar0ggAAkpi3qqV",
  "BqKAaKAYYDSAaoEkggAAkpiZKn0", "KTbAWwFMAAAAUxkQABKhqEAgAAkpiXupV", "DVbwLwKwJTwAAKEMyAAJcNQgAAkph3Mp0", "F4F4Ep4AAFJrAlNj8kACkyngAAUYZkAASEGoQAAAkph5Op1",
  "Bt4F4CtYDHhIAFEaWRAAEjBqkphZupU", "GYBmAJgJYFgYYt8AAeApiZsqV", "DWwGwCwJlHmgAScFwcMy8AAeAph5MqV", "DVYBWAGAYBYBjyQAJSCOBeAphVImU",
  "FwFwDAwHA8CgHAZQJAApNDgAAAphUGqV", "08A8BUBUBjwkACiLQKgADnQFjTHGpYkF97HOgLKpgykkU", "GYBLgBkuAGaBjAsBhGAYcBQBiYNo1", "2MDjAxgGCLANjyQAJBA1gbAYcBQBh1ImU",
  "TBzBmBhHAbhcDKBIAFJSDwsBjQABh2IqV", "GrgLgGBgx4SABRG4FQAB0oCoSBjQABhSkkU", "KwM8xgGBsBjyQAJHA1gbB4AcBQBh1ImV", "DBcBcC4KgY8EgAVmkDQAB1ICoSHgDQABhSkkV",
  "NMDDVsBsBwYRjQABg2moU", "MDAoCgbAhQwAApLYDDByAAABhUGqV", "YGDYEKGAAFEWwHBjVSAAABhYmqV", "YY14IUMAAKYvBRiuSAAABg4GqV",
  "NhEwAAoQkpwXBhwUOKAVijU", "Dfg+AAACVQIwMeSABKoFhjgAACQICAZLnT", "BoQBBcKYZhAYKAWLnS", "awMDDgYGDYKAYHmx",
  "G4YZQwwATjmw", "NsBgwABi+ANgAWJlP", "XgHrAesB0LAoZYHZWHYfjscuBsAwgpm2noV", "BswTAMA4GwHBsEfjscuBsAwgpmXoo0"]

private def bank15 : Array String := #[
  "CwsDAAAApLnhgAFJKDwUPCMkMcAApi6Io1", "NsLAwVKDwUPCMkMcAApi3Io0", "NswBgGAcBhikMcAApiZKmT", "DbYDAwKDMMcAAph1GmS",
  "1UAOAUAABwsAsaY41LEgvvY4WAccAAphSkkR", "CcBcCwsNCcDDgxRxknFAAgpkZHqV", "0OA6BYFgMA4D4OPBxknFAAgpj5mpU", "7AbA8PDhsBYGHByREnFAAgpkZmpV",
  "4GwGBho4GWGcAAAFEXLEnFAAgpj6Sp1", "DSg8GGCgThCNbEnFAAgpjZNp0", "BrwCAgQ8DhlEnFAAgpi4GpT", "04CLguA4AAA/QQAAR4XFAAgpiRijS",
  "0YLCwxjTHGpYkF97HGwCAAx9AERVAAgph2JlR", "G2FhjDAgphTjmw", "D4JwsLDwShjwUkU4BgBi6Np1", "N+CcLCw8EoYUkU4BgBi2mp0",
  "GsHBUFQSEinAdYBizjmz", "DghgsLDEoYxSRQBYBiaMpV", "NOCGCwsMShhSRQBYBiWDpU", "BeAXgC4A4AAACk7Bi4DCikgj8BYBj3moV",
  "BkBkA0BQ0AAAoj4I0GKKSK8BYBjXGoV", "b2BazBMDg+AwAAAmwqSK8BYBi5nm0", "b8FYWFEQZSyK8BYBiYHmz", "BrBQFBIK8BYBh1DmS",
  "BvwPgAADmYBaY41LEgvexo+AJxmWJBb2LR4Ac8BYBhSkkR", "YZh5gFAUAwUoophgBQBjYNpV", "oah6MF4F4CwGC4DClhhgBQBi2moV", "BuYCYCuAauAdGBrBMVhhgBQBiZso0",
  "bsCwLQGtAc4WRhgBQBh2Loz", "EYAoHmAUBQDBTZwgAJzMgABOVFMM0oBQBj4Np1", "0YLwLwAAAE0VgMFwFMM0oBQBjZmoU", "UgAAKTKmAABSTDIMgAAATxcGGgyQM0oBQBi5moV"]

private def bank16 : Array String := #[
  "GqpgAAAJkIwDBOCYDHEhhgBQBiZHm0", "aYZBkDK4MNBhhgBQBh5GoT", "BqwGBhULBhBgBQBhYHmy", "PgMFsA1sA/gCgNQcEaAw0NQSwGgBjWGoV",
  "3KA8oDXAGCMLDgNQSwGgBi3tp0", "2DwGAygD4oEAAUkYHCkdQSwGgBjZuqV", "Bq4CrnhgAFERgrDgdQSwGgBi4tp0", "CMmAACkgAAFJaAAAApi54YABTEwmJFBQSwGgBiaNp1",
  "bGTAABRFVoCUwmJFBQSwGgBiXNp0", "NTATAUBgGBhgSwGgBh0Hmz", "FIz4AAKXAsSjPgAApcDGdAABS4HwKAoKJCwigBgBiTjm0", "MLCwMFg1g7gcJggAJovB5YTVgABi1Ip1",
  "EmAmBowDAw4AAAJ4sAAAFEfLCSAABiaHm1", "DZYFgMDDKAAAEyHNbCSAABh4Hm0", "auAuA8DKAABKQQAB18AtMcaliQXvY1LAE4zLEgt7FrsAOCSAABhSkkT", "GjAMBwOFiwAAIvAyAABg4qmS",
  "BpgYKFFEKAVImR", "MNg2AYMMDjCwxsC030gnAsOBkZoqV", "3sBsAYLsBYDgLA30gnAsOBj3op0", "PgeAwAAAKS54YABSb4HBQOD0gnAsOBjaIp1",
  "34HgMFb4HBQOD0gnAsOBjXIp0", "Bo4BwDAOAAAO2gFQOMyxILexbJACkgnAsOBiykkT", "CwOwDgAAATnsDYGDgYkeSTbAsOBkXmoV", "BwfAoaAAAmj8HhihkjySSAsOBj3GoV",
  "bsEwTBsGOBhCbAACeLySSAsOBjYtp0", "B4AAAFJhEwAApNhYeCUMQmwAAmQySSAsOBi6Np1", "G+CthYeCUMQmwAAmwySSAsOBi4Np0", "G0QiwAAnQ0pQFBRISSAsOBiTjmz",
  "GGYZH4YYZjgIKCJPHQGEOBk2Ln1", "GwGQGOfImgAVnWwFgYQYFBEgtAoOBj2moV", "NbAMPg+BsBYGHAYBEgtAoOBjZmo0", "BrwMBAEDwOGUGEgtAoOBizDoz"]

private def bank17 : Array String := #[
  "fAYWGIfBCLAACc2G4YYaGAMGgBiXGo1", "B2AMEwfYAUBgAAJozBrAxowaGBgGgBiYmoV", "B8BhYe/AAAAnjYbhipho4AGgBh3GoV", "acC4C4BwRhZCbAACZC4AGgBhXtp0",
  "oNA0AAABSXPDAAKSoTEkJsAAJsOgBg6Np1", "GqDQNAqoTEkJsAAJ0OgBg3Np0", "GsQiwAAnw8owDAxmgBg0Hmz", "CwMzAwzbAsMrAWwADxiYHqV",
  "N7AdgHYDsDYGDgWwADxh4moU", "7AdgHYDsDYGMlLCwADxiWmo1", "DewAAACiLsA7AdgbAwcEICwADxh6GoV", "34NXwHwPg8MUKwADxhZmoU",
  "MGDwGCUBsbHcGh+CngIANQBi1ImV", "0sAsA4M4MYLgMLhQCgBQBh6KpV", "acBwKGoZhoMRCgBQBhZqpU", "wNgDAoVgNgMoggAUmgIACZg7BogWAABh3oqV",
  "YPAYa54MAArNwPAyiCABRGgIACag+AgWAABhYIqV", "DbgZJBAApjUHgAAAm4OoAA4lAFQOMyxILexcBADS2AABgykkU", "GsDAMDDhIuPC2AABg4nmz", "IAIHwbgbgAAAJz8HhkoAEADxh4Go1",
  "PgUHwHwAAAE0fg8MhEYAAVm84AADxh6Go1", "BOmAAArO/A+A+BCLAACePweGKzgAADxhYmoV", "Cw7DOA4DDQYqNACUhQBiXqpV", "BgGBsA0A0BzwYABWdOBBAABQBhVImV",
  "agagJAUAwJAwwsFhIBYgABh4LnV", "B0HQNgKCgAAAnwtgLAwwoHggABh4Go1", "KAoGwNc8GAAVRVhFgABMQWwGGFAAgABhUGoV", "qCoGSIIAFSGERgABWdAAATWBJQABxyAKgcZliQW9i4qAGlcAAABgykkV",
  "GsAAAJqDCLAACagjAMDDgAAAm0DgAACYYCAZnm0", "G44pgYZQ8KgoKAYHmz", "DRgGCwsMwABghACAACLoCAWJlS", "bcFwYcAAAfFAL4KcZliQW9i46AEAAIJQCAYCjR"]

private def bank18 : Array String := #[
  "G6GgigAAHxwCcZliQW9i4+AFOBRsJjw7xj1CjQ", "NxwMAAByKAIABtiAMkCnXIBchACJjw7xi3Flv", "DUoYRwFAANswBOuQC5GAHw7xhzFlu", "BtqAoADBWAHw7xh0jjt",
  "GogtAK7xhUmlM", "LCwRYAyQGPWA1g6wNYNTxgAHApixijV", "DUGAO4OywGGGGLxgAHApiZnm0", "GoYB6GcGZmRgAHAph4Hmz",
  "RgNw7jgPPBwMQzIhGAA0Bh6Gp1", "NRgNw7jgPPBwMQIhGAA0Bh1Gp0", "Go4B57gbhmFwbDh6mAA0BhYijT", "0YBgwws0Bg4sny",
  "ChoO0DaDODMzIygnvAHApj4Hm1", "DaQCQKQCQLgzMUE8AHApixijU", "XAwoDaDCgOcAAEsdBKjKCf4A0BjXsp1", "BqgoXBgwGGKqCf4A0Bi4ijU",
  "EZ0AAFJhOUXPUz9QApIAABSZThFz1M/UAKToIYIwgAABTFQTwA0BiaCjV", "NjOgAAojCcouepn6gBRFXQQwRhCVQTwA0BiYCjU", "BsoAAJcMJYAAS4RgGDDCwTwA0Bh4snz", "0RRgGDDCzwA0BhYKnS",
  "hgHZwZiZYCGNABgBiYnpV", "DZwBwBwMODg7QggJI8GNABgBhzjm0", "BuAOYPg6A86BYA6xy1WAABi3LoV", "4wA4GAPYGNYTgNhYGyQgAKI2GFWAABiaHpV",
  "NOYA4MA/DMVA8cGyQgAKYmFWAABh2npU", "4wDbJCAApN7AwwjCwCOWIAABiWnpV", "BvGAat7AwwjCwOWIAABh5Hm0", "BzAbZIQAFMb8MAAAKTmODZIQAFKEQwIAABh1npV",
  "N5gNUlvwzMcOUwIAABhVnm0", "aMAwTBhhYIAABg4snz", "UdNoABOYwHTKAATmMCYMsLHHkMIAFApj3Kp1", "EoHEEoHNAABNGINqnBBlLAFApj4Op1"]

private def bank19 : Array String := #[
  "nGFHPUzeoAVmE0gABWbCdIRc9TN6gBWdeDiwcHBwR4ib4clFoRgpnzFl1", "pAJApAJAuDM3HBHiJvhyUXhgpnRijV", "KOm0AAmwzA6ZQACbDMBYGWFjjyeIm+HJReSBnXKp1", "JiCc0AAE6EQTanBHiJo6HJReSBnYOp1",
  "JxhRz1M3qAFZhNIAAVkwnSEXPUzeoAVndBDBE1cEeIm+HJReSBm1ijV", "GzQAATEEYITYAATEEYJgwwsEeIm+HJReSBmYsn0", "BowGKMEwYYWeIm+HJReSBl4KnT", "GngXBngwkKwIm+HJReSBlWjjy",
  "GmFgjEm+HJReSBkYMnx", "BphYIxHJReSBjVDnQ", "asAwGGxYkFnsYaA0MMCAYaAnJReSBjVJmP", "1YBgMwaliQXexh4CQwxSQDDwFReSBiWJlO",
  "bmeSBhVjjt", "BMABQBlQCwawcwzAOWa4sAsBjZKm1", "BqsAYBoBhoBseDGWa4sAsBi2mpU", "GqCGAaGAZYDFa4sAsBiYLoz",
  "wywDCWA5MAyYDoCAAnPDheeE4sAsBjZGqV", "aTAZgAAAmix4MZeE4sAsBi3mpU", "CwNgAAApLnhgAFJAAATxwQxIQ4sAsBiaGpV", "DSwNhUAABMhwQxIQ4sAsBiXGpU",
  "ayuG4dY2A4sAsBh4qmz", "LguBhoGgODgw8PDHDgABiVjqV", "18B8AMB4HgMHBOAAAE0THDgABh4Fl0", "NfAGC4Lgxw1GDHDgABhZCjT",
  "GxAYaGglBgjgABg1ijS", "FMAxYAEQAwRADLATmDs0F5gADsBjVGm1", "Df4D+ALgLwGPBiF5gADsBi3mp0", "QAEAaAAAAUlzwwACk5Bghl5gADsBiaGp1",
  "BoEABAGgK5Bghl5gADsBiXGp0", "GrQC0BMFwXBjhMBgADsBh1ijT", "VgFYAYPg+AsCwGCk8AAJUOwKJGAA8BiaLp1", "1cBcAwCAIDg4MCJGAA8Bh1mp0"]

private def bank20 : Array String := #[
  "GhgBgAAASEF4HgMHBw1EEeA8BiUFlz", "owDGAYgDGIA8wKg6zR5CCDAFApkVGm1", "N1gNYAMCsCwDAMPB5CCDAFApj3rp0", "NYDWADAAAAKS54YABSawLAMCk8AAJOD4KJCCDAFApj6Lp1",
  "N3A3AGBW4OBgYEJCCDAFApjXLp0", "UngABKwZTwAAlYM0AAJWDCeAAErB2DYDBiwnkAAsBh1np1", "CsArADAWBYDBvhhnkIIMAsBj3rp1", "LgLgGGnBwYKiCWkIIMAsBjXLp1",
  "DTwFoBaAGC4LgxwGAlkIIMAsBi1ijU", "7A7AmBQzrEUkIbXkgApkXKm1", "B4B4EZOebAAKztwXBjgAAAURUkIIkAApjRijV", "8A8AYLguDHAAAApiMGqSNojwABjZCjV",
  "JAkGmGhoJQAAAUITBVSQgjwABi4ijV", "BoYAYAAAElgXgeAwcHAAABOweGWQgjwABiZll0", "NGAYAAAJNAyEgxRRopAgjwABhzFlz", "bsGwGDwrCwQjwABhYnoS",
  "3w8GMcLwABg1noR", "aMAwMVAAVDjw", "GjAAAaaAmGxYkFnsYdALDAgGHQCAXJmP", "ZgfgPBw8HDg4VBJI8+6OQDSBlTll1",
  "acGHBnHHhI8+6OQDSBk5Rp0", "3weDh4OGuUyPSAfjEBAPx8+6OQDSBkTjoz", "VgdYGYJpmDXKMwcFiQX72PIWJrlMh0gHkLvUw51aOQDSBmXMoV", "3sD2DIwDXAIwDwYOYMwxg/Uw51aOQDSBl4GpV",
  "UFB0AoABWWwe5TA+gBWdYYs+Q51aOQDSBlYtp1", "1YBguDLgxwMHDiQ51aOQDSBk5CjU", "+AAAAUl4OHg4cHBoFJHlaOQDSBkzll1", "NcNgY2BgwVMFgAAAToZHlaOQDSBkZno0",
  "bR4Z4Yww4cvlaOQDSBj1noz", "NMNBNBKGKFaOQDSBjRijS", "BYHgx4M4Y4EWCPujsARgplzmpV", "BswbAYbAYNcpkekA+wYgIB9g2CPujsARgplTjo0"]

private def bank21 : Array String := #[
  "YDgw4M4Y4jJgAApIixQAFApi4npV", "DRgODDgzhjhWxQAFApiZHo0", "HgHgXBlwY4AAAFJcFLLAAApiRijV", "bYWDwcPBw4OGAAASoVbLAAAph5ll0",
  "bxxIESBFFCAAAS4bAAAphTFlz", "DYDgw4MYRiwJJYAsBizmpV", "NGB4OHg4a5TI9IB6QJ4wBASMGICAekCJJYAsBiTjo0", "UGwMbAwYGFgAAAUnQJKwAsBi1no1",
  "DXg48M8MYYjJgAAoiJKwAsBiTmpU", "PB4Z4YxGTAABSWOIyYAAKY2BFAAsBiYnpV", "DXg8M8MYVY4JRFAAsBh5Ho0", "PgPgFAUDwcPBw4OAAABSVBBAA8BiUFl1",
  "fAfAeDh4OHBw0AACXggAAFEVJOIAABiZFl1", "RBEGyBEgRRQqAABIIEAAApioIIAABh4ll1", "GjAMFwZcGOBK4AAAJqCIIAABhZijU", "BpgYaCaCUUOKIAABg1ijT",
  "BowMDAw1ymdAB/QJwoAAf0CAYjjy", "aYYYY1ymdAB/wIAAf8CAVjjx", "aMAABo0AmGxYkFnsZdALXKZ0AHggLDAgGXQCAXJmQ", "aAAaPAIwGYNSxILvYy+AQwVhikgGXwCAWplP",
  "BpgAAaRAJhsWJBZ7GYQDjAgGYQCAUnmO", "aTApgZg1LEgu9jMYBxikgGYwCAUnlN", "PDkEgEMxKEIY1R9eqTqGTLYOjxo4GqV", "a8CweHgWAICCj6/1k6hky2CNjxpVijU",
  "q8CweHgWAYGGjMsSCnsWB4ALCj6/1k6hkyyEOjxpWCjU", "Gsg4CAgcDDGqjMsSCnsWCIAOKPr/WTqGTLYOjxo1CjU", "G2FhMPr/WTqGTLYOjxoYtpT", "8DwLB4eBYAgIKaa/1k6hky2CNjxpVijV",
  "8DwLB4eBYBgYaMyxIKexYLgAsKaa/1k6hkyyEOjxpWCjV", "BISDgICBwMMaqMyxIKexYMgA4ppr/WTqGTLYOjxo1CjV", "BoAACZDCLAACZDYWExpr/WTqGTLYOjxoZtpU", "BrLxxZr/WTqGTLYOjxn4NpT"]

private def bank22 : Array String := #[
  "0wMAwPC4KABiXHmy", "G2FhMC4KABh4Onx", "bxxKABg3Gnw", "EMBigYoHYYoDgbBmmOUtoABj3so1",
  "BokBiQGYJBKGmOUtoABjXMoU", "GuEwTBsAYHhmDUsSC72MAwBWDPANikgGAYAuUtoABiZJlT", "NosLDwGDQzBqWJBd7GAoAuDFJAMBQBUtoABh0mlS", "DhI4DSOAxgokcMPwhoABjZRqV",
  "BkqQi598AArIcBoMChIYZhghoABjYqqV", "aqHAaBwGMFEjhhghoABi6QpV", "BsIuf4ABIhmCEXPUz1ACRCcGGBhghoABiZvo0", "KQAAFJlTAAApMIuf4ABJhsIRc9TPUAJMKgjBihghoABi5vo1",
  "GqgAASoZgUwFACVCcGGBghoABh5OoU", "BsIuf4ABLhsIRc9TPUAJcKgjBghoABh5Poz", "Boi2CgjAhoABhXKoS", "aYGExoABg3Nnx",
  "3ALgAAAjJGRmCgkjgYABi3In1", "GzBkwZ4GAkjgYABiZuoU", "BSZTwAAKTYPhgACOKWCCDEjgYABh6OoV", "Bqtg+GAAIkKWCCDEjgYABh5OoU",
  "oBgoBxgb4YAAiw2D4DAAFJWgNhQkMNCQBi3MoV", "DQ4DDgPMAAEaEYFZQkMNCQBiXKn0", "cBwTBMGAAAFJMNixILPYwlAFYEYEAwlAGxIII4ABi4JmV", "a4OEwTArhmDUsSC72MJwBWBGKSAYTgDIII4ABiXplU",
  "FDFAxQN2A3wwABEwQAACk2D4DAAFGFjxIYKAQBi3GoV", "BwcJgAAAKIzBsGAAAFCEw2LEgs9jCsAVg1gQDCsAfEhg4ABiaJmV", "bRRYa2HgjKYbFiQWexhaALgwIBhaAMhg4ABh0mmU", "EHulOKmfqAFJ4g90px/AAKTB7pTj+AAUEG4kENS3gABjYwp1",
  "bB7pyipn6gBRHiD3TlH8AAojB7pyj+AAUMG4ENS3gABi4vpU", "KQAAFJCgMgKAxgyIMMNS3gABjZwqV", "aq+CmDKAFCGYHwGAAKEL4DAAFHBQwNS3gABiXuoU", "EpvhsAAUl8BgACkvgpgygBRhmB8BgACjC+AwABSQUMFCS3gABiXuoV"]

private def bank23 : Array String := #[
  "Bsp4AAFEVVMAUAKUMwUtioYGSKrRvihsBlYOn0", "CkvgpgygBThmB8BgACnC+AwABTQUMBBENRTBvihsBmZuoV", "NAAAKIvhgACJwL4KYMoAUEGwfAYAAoIL4DAAFPBYEMNRTBvihsBl3GoV", "G6qYAoAUMGYDFCFQwMNRTBvihsBlZOn0",
  "JTfDYAApL4DAAFJAAAKEL4YAAisC+CmDKAFFBsHwGAAKKC+AwABQYFgQyRTBvihsBlXGoV", "DZTwAAKIqsoAAItAqYAoAUcGwcUoVgyRTBvihsBk3Gn0", "a+OAAIvAmBhSjgAECQFiRTBvihsBkZNoz", "18cAARiBYYnNjwAECwFTBvihsBj2moy",
  "Br4YAAjMDMLxcPBxvihsBi3Hmx", "BrDEeC5vihsBi3tnQ", "BuZJvihsBi2nnP", "aRESChsBhzjmu",
  "BtFChsBh1jjt", "DKAywCwDDuJcAy3ACQBiaNp1", "DcoDLALAuJcAy3ACQBiXNp0", "BigHGBGBYcYWYCkmGACQBi5Np1",
  "G5QHGBGBYcYWYEmGACQBiZtpU", "BSZgmDjmKU8AACmOweGGACQBiYtp1", "arMEwccxEuwGGACQBh4tpU", "GscfH2BlGGGACQBhZHmz",
  "Nwj+BKYSQBg3nmy", "GygSgDAMBmDUsSC72MYwBWCQBg2JlR", "HhmweNgRwXChgGBgBiaNp1", "BvhmNgRwXChgGBgBiYNp0",
  "DTgdgHYCwaCAbIIwZgGBgBhzjmz", "GzgbMBAAAiQmGxYkFnsY1gDYGBgBhUnmS", "CSAMCQA8YD7AkQDGDAABFhMNixILPYxtAEwYEAxtAFzTTg4ABi0nmV", "FWAfAKAemDDgoShuaKA4ABiYKo1",
  "G+HZQcwZhsUgedp6KA4ABh5Np0", "GzQHMHYEXkxqA4ABhWnpT", "BuEZ8FYTDK4ABg2Hmy", "GjBUCijAZg1LEgu9jHcAWKSAY7gC4ABg3plR"]

private def bank24 : Array String := #[
  "HgWAWBEUuBrSfABABi3NqV", "G8MbG9stAARRqwzSfABABiVHm0", "0w3gPeA3xwABHFhi4KfABABh1Doz", "tAcrAHKwBjBROBjAnBikyABABi5Gp1",
  "BscBjwGPAb44AAiwmBgWBaCkyABABiZKo0", "JQOUDAAAKSSBkgb44AAjQsMHBKeSABABiVDo1", "arGBGAx0AAAmQ5geSABABh5spU", "GzBMGdMuwSABABhYspT",
  "Dc8+wIw2LEgs9jIkATBgQDIkARABg0nmS", "FAeimRjSAlJYBYD6SUyO0gIqDRCYHjfHAABiZsqV", "1UB8JKZHaQEXBkpkRpARcFmARAgAARWBMNixILPYyNAGwYEAyNAFTfHAABiUnmU", "KSXAFwD5YAAjIIwGCwSCAAljGGPHAABiZqpV",
  "BqrsA7APjgACNgxBANBAZRiAAkQmPHAABh1Do0", "NSBIHywABHQTBhwkEABJhvHAABhYqpT", "BmA7MA2wOlAOqAwAAR8GeDWA8MMKEAABiZOn1", "GsoBvjgACIQIwGCwSjEABLhAAATRMKEAABh4Ko0",
  "GvQG+WAAIjAmDDhIIACQg0ZYAAJ4qEAABhXqpT", "pGfAAIlAxmwACJQMyAAE5RgOFg4xVpGgABiYmp1", "NYD1gOZAACaNBglqOGa4AABiYsp1", "BsZYAAJ4xk+HgACeL5YAAikCMBgsEggAJODRlgAAnQma4AABh4qpU",
  "NJXwMAATIXxwABFYEYDBYJRiAAlINy64AABhZKoz", "JyAAAmwvgYAAmwvjgACLQJgw4SjEABKwYAABMQZA4AABhZqo1", "DQAAE0YywAAToYyfDwABOhfLAAEXgTBhwkEABLQYywAATMEQ4AABhVGpU", "DdeV8cAARiBMGHCUYgAJeDKK4AABg3qoz",
  "a+GAAIzAgAAjMCMAQoAAIjgIwGYNSxILvYypAFYGKSAZUgCAYplS", "GvhgACNQNQpgSCmBmDUsSC72MqwBcGKSAZVgCAWplR", "beAw4MYAXmnQ", "G5BlGIATDnP",
  "BqgoUYAVijO", "bALAmAsAwMDAAAdIzLEgp7FmyADIp67FpEKsBlWCjV", "2AWBMBYBgYGAAA5GgZliQU9izbABkU9di0y0sBlWijV", "HgOCwOBhhjVQAB2IzLEgp7Fm6ACkinrsWlwsBk1CjV"]

private def bank25 : Array String := #[
  "02AYYtgGAzB8KhIABj5vpU", "CdMAABVHTYBhi2AYHB8KhIABjYuoU", "NPAzLwMB8KhIABi4vpT", "NmCYOLgOB4IBt4CKhIABh3Lny",
  "aeBmXhIABg3DoR", "wFgNjY2NwqBhDMGpYkF3sZhgCxSQDMMATBoAQBh6JlV", "NMBYDY2NwqBhDMGpYkF3sZigCxSQDMUATBoAQBh3plU", "N2CwMDBcAAAc4IzLEgp7FnaADoAQBhWCjT",
  "MA6oD2D2DaDWCjAoEgBh6QpV", "DQMA6oD2D2DWCjAoEgBh3oo0", "N2CwMDBcAAAdoNAzLEgp7FnmACoEgBhWijT", "FUA9g9gyoDaDWCjA4AOBh6QpV",
  "DVUA9g9gyoDWCjA4AOBh3oo0", "YGGgcBweDwch6BmDUsSC72M0wBAAAKSxSQDNMAVBAXgABiZJlV", "CpAGqQB6qBikiXgABiXso1", "FUA1UAzoD1VYKUMHgABh3qo1",
  "bsFgYGC4AAACdCAAAmYIAA5IElGZYkFPYs/wAcMHgABhZijU", "DfDhhhoOVRQABywIzLEgp7FoCACngABg1CjT", "GwWGwWBgYLgAADmgRmWJBT2LQMAFwwAAQBh2CjV", "DYLDYLAwMFwAABzwNAzLEgp7FoKAC5YAEgBh2ijV",
  "eHHhwww0GqgADogRmWJBT2LQcAFHFAAABhVCjV", "DQAAEyGsBh8MAARGBYlgsFAAABg5OoU", "BrLWAwAACJQLEsFgAYunz", "bcGPhgACJwOThwAXuoS",
  "G3BiQuThwAYOnx", "NGAYGDgsHAgGmwCAXrnQ", "0wMMUHAgGnQCAVmnP", "GqEhoAAGnwD8KAUFlu",
  "GoQKAWDjt", "CwCwM+LiXAU0RgOvE5tOsBm5OqV", "G8Z5twFFWGitwOvE5tOsBm5nnU", "C4HYBIBhIBmC4GYYYbFiQWexnuAIABuLgwIBnuALj+twOvE5tOsBnWpmV"]

private def bank26 : Array String := #[
  "GzBMGbExAAAFEdg8sEDA6QBjaOp1", "NsLBPLLXwsEDA6QBi5Op0", "NxNP4EpiEDA6QBiWHnT", "BtQVAMFAwGYNSxILvYz/AFTKADeFYDA6QBh2plS",
  "LGAOBgDVgMsDbAa5TB0AJTbXDAASnjSkigBgBi0HnV", "3VgDpYA88LBTAUAJItBANZgEAACSKkigBgBiTjm0", "BDAGAwB5gcwfwNcpg6AEsba4YACWIYGw1wMABSdKSSAABiWnnV", "BpDAGAwB5gcwfwKYCgBIhsAACRCGBsKqSSAABh3Hm0",
  "0YBgeDKIIBsgySAABhXsoz", "DRgGDwyUyFIBtgyAABg3qoS", "B4bEwTBCgdYGKTYAABiYnqV", "Ddg6OvAOvAMAACSM2AoMKTYAABh5Po0",
  "2D2DAAAKTXgHXgHNgMKeSEAABiYPo1", "DoPoPRgGBMlMhSAaMCp5YAABh3qoV", "BusoAAJMIwDAYPA2SmDoAScGkCAaUD5YAABhZspU", "bKAACVCYGDEg2SmDoASkGkCAacDYAABg4spT",
  "G8rXKYOgBKwVMBQAlYIwGGxYkFnsYGQAgAGpArAwIBgZACAVJmS", "EMAwYDCDMDBihsxgAJaDKZOkA1YFR4TwCQBi4Kp1", "BthBmBgxQ2SmDoAS8GkCAa0D4TwCQBiYspU", "bge4GMAwGDg2YwAEggVMnSAa8Dq/CACQBi4Kp1",
  "DoPoPTAwYobMYACQwMpk6QDYgZPCACQBiYqp1", "BuowNcpg6AEigVMBQAkUCMAAAEmEw2LEgs9jBGAEAA2YFYGBAMEYAfCACQBh5JmU", "NGBrhgAJHAgAASOBAAAlQjAZg1LEgu9jBKAFTKADagWKSAYJQAiACQBhYJlT", "0wa5TB0AJJAqYCgBJIEw5TDYsSCz2ME4AQADbgXBgQDBOAGQBg4pmS",
  "cJOA04DLgNTAUAJLAwAAElgZieRw9CgABjXHm1", "FgsCwfBsmMGAhw9CgABi5NqV", "0+APgISwAAljcFwNkMABJ4Fw9CgABiVIpU", "MB5CamYoASITAwYlNTMFACktmpg6AEogaYIBvwIiWiCgABi4sp1",
  "bCWAAEmEYBgMFWyGAAlMCpkqQDQQGWiCgABiYqpU", "BKamYKAFJlOEVM8UAKTCamYoASoTAwYlNTMFACmLZqYOgBKoGmCAaGAuCCgABh6Mp1", "1WEsAAJcJgYMErZDAASuBlMlSAaKAuCCgABh4KpU", "BCKmYoASEFTAUAJCCMDXKYOgBLIFTAUAJZAjAAAAUkw2LEgs9jBuAEAA0cBWBgQDBuAERwQsCQBi5pmV"]

private def bank27 : Array String := #[
  "DYRwAAkYIAAEjBGBrhgAJbAgAAS2BVGAzBqWJBd7GDkAKmUAGkgKwMUkAwcgBcdwPYHsBj5JlU", "NhFTMUAJKCpgKAElBMGuUwdACXQKmAoAS6BMDDYsSCz2MHYAQADSwFwYEAwdgBdwPYHsBjVJmT", "GwjgABJwXFMGuGAAl8D8KYGYNSxILvYwegBUygA00BcGKSAYPQAvYHsBiWJlS", "G3gXgMODGPYHsBiYGnx",
  "bkGQZRiPYHsBiTDnw", "NUFCijHsBhVijP", "bAYUBhQHZgGRsWHkmhmLADVABiZsqV", "GqFmAdmAcwZgwxTBANXAbADVABh2Ip0",
  "DAXAmCYJQO4LgpOCAApKKOYAGABiWIp1", "dAdjAHYwBxgYwDAYbScEABRGmCAa2A6pYAGABiaMp1", "bZgHZgHMGYGDCtJwQAFMaYIBroCpYAGABh5Mp1", "aMEwcwYwErgYbFiQWexhPACAAa+AzAwIBhPADYAGABhZpmU",
  "BphYdhmFBhsWJBZ7GFEAIABsIDYMCAYUQAmABg2pmT", "bsGwGFgAAHiCuAMyxIKexa8gAmABg3CjS", "wGAYImAOJgDcDDYsSCz2MKoAQADZQHFNMAeABiXJmV", "bnmw4QwTXDAASRmdowQEkdMAeABh5nm0",
  "FJlPAAApKaeURhNcMABLGMAeABhaHm1", "Gqpp5RGE1wwAEiGMAeABhZHm0", "Ch2gwQFJmdowQEmGR2jBASYbguAsBrgYACktBANDQBUxtIBtoCI8ABgBhzjm1", "GG4bhuGAAAFEYwgAAJULXAYACsiHAkgABiWnnV",
  "BhuG4euGNcDAAUxjCa4YACXCqIkEgABh3Hm1", "GjAMBK1wMABQhMNixILPYwxgBAANzAcYEAwxgBkEgABhYJmU", "YGEImAAFJAAAKSAAAUYWuBgAKMNBhsWJBZ7GGUAIABuoCjAgGGUAJgAABg6JmV", "0wMIRMAAKIq0tBhsWJBZ7GGcAIABu4CjAgGGcAJgAABg2pmU",
  "bsGwGAAAEnBa4YACTg2AAAecCuAMyxIKexbHgA4AZCjT", "Bvh4MSLwAAHpAtAMyxIKexbIgAoAWijS", "0YBgYyUx9IBvoCAYKnx", "NMDDEUx9IBv4CAVGnw",
  "NKAoKFMoANAgHQYpIBhxACAVplP", "2ANgGGLYBgNwRTjQmAYBk6Qp1", "DTYA2AYYtgGCwRTjQmAYBkZPo1", "DTwDwMy8DARTjQmAYBj5Qp0"]

private def bank28 : Array String := #[
  "DZgmDjgwOCAIBpSAKnn1IABi3roT", "Bp4B4GZeHn1IABiXjoy", "FAYcwTAMGYHmBqYUAH0LBhsWJBZ7GH0AIABo0A/rjPKOAQBkUmmV", "DDfDwcNDQYAAD+EzBqWJBd7GH8AKmUAGjwCxSQDD+AH1DPKOAQBj5JlV",
  "3YLAwMFwFBQAAD/gRmWJBT2LacAHFDPKOAQBjWCjU", "MBYDY2NwMFMKADzB4MNixILPYxBgBAANJgEAAApLAgGIMAPqCD5TQkgBk4JmV", "MBYDY2NjcNMAAA9QTMGpYkF3sYhQAqZQAaVAKmAKAFEWKSAYhQA+oIPlPEgBkWJlV", "DdgsDAwXA1AADxQFTAFACmIzLEgp7FtaACoIPlPEgBj2ijU",
  "Dw4YYaBrgYACkgAAFJAAAKEIAAeOAqYAoAUIRmWJBT2La8AFFBB8pIABjaCjV", "Bvhwww0DXAwAFEVWUAAPJARmWJBT2LbEAFFBB8pIABjVCjU", "pNYFYDEI4AASMFiWCwMUM8pIABjZvo1", "Gq1gVgMAAASUFiWCwUM8pIABi5PoU",
  "BtwXBkI4AAScHJw4M8pIABiYPoz", "NuC4MkXJw48pIABh4voS", "DRgGBhjiweCAaigCpIABhYLnx", "NMDDMIeCAajgDIABg1mnw",
  "bISCmFAB6QKQoABqSAK4KAUFlv", "aAAarAIABqWAKmUAGqwCAWjju", "GrQKmgKAVDjt", "GZgLMAazAGMEwIcGoCpPN73ncI+pjsBoZNn1",
  "bMAzAGMwBzAzAYwDAZg1LEgu9jFCAFYJPN73ncI+pjsBn2JlU", "CYJg3A9wO4FgGAYDMGpYkF3sYowArApIN70qeQ+pjsBn2JlV", "2DYAAACiNsB2wGYJYaoYpIN73ncI+pjsBn2mn1", "GpgJgajBZsBgYZIN73ncI+pjsBnZnpU",
  "DVgWAwk8GGEN73ncI+pjsBm3npT", "3AwwMlgDJYAxgkgzAUGKb3h07hFRjsBoWsn1", "GEwEwAYDtg2DTAwxRIb3h07hFRjsBn6HpV", "biwLAGB3h4MMJIb3h07hFRjsBnVHpU",
  "BosBiwGsGYEpgZg1LEgu9jFiAFwYpIBixACb3h07hFRjsBm5JlT", "YNnAOYDBQmLYFHpN487hFRjsBnZQqV", "NYTATAqAYLYDAw9Jve87hFRjsBnWHpU", "aCBggbgYcpgZg1LEgu9jFuAFwYpIBi3ADJve87hFRjsBm3plT"]

private def bank29 : Array String := #[
  "BXgHcFkBhoBmFwZ5cSTYAAwBiXKoV", "GxgDBMQABNhpwAAJo5gTYAAwBh4sp0", "FJhEwAApMwGExAAE6GpwAAJ47BYAAwBhaMp1", "GqzAYTEAAT4anAAAmQ7BYAAwBhYMp0",
  "NZUwEwBFGC2CRTDYsSCz2MYIATBgQDGCAEwBg0nmT", "2YJgGB8AwWAwBg2Djy", "MDCwqChKOhHQICUuLAjgABiXMo1", "eAeBUFhuRg40DgABh3Ko1",
  "2YJgsOOMwDg0DgABhXLoU", "OOBQMgoMiw9wOY+NQYcsGgBi3tqV", "NMMwwgUDDwEOYOoPDDkgABh2qn0", "VgVgAAAFJGCETAACmJFYOFCkgABiXuo1",
  "XBcAAABRHTCETAAChDlw4sEgABh3Ko1", "NMDDWwKBloTQsEgABhXMoU", "CsCsAEAYAAACkgAAFKFTAFACk1hIUHgABh3uoV", "BtwXB4GEImAAFEYRMAAKcMIqYYoAURyUHgABhXDo0",
  "LguCETAACkmEImAAFMYRMAAKCDCKmGKAFMcuHCgAABhYOo1", "24LgVMCUxVMAUAKEOXCgAABg4uoU", "GzBMAwPgGAAAErBWBTAUAJWCAZDjz", "G2FgYRAxorgAVDjy",
  "aYMMHgOFgAYLnR", "axmJBQAVjnQ", "GsMYAUGmv", "BtFHgATFlu",
  "fBMEwDBwwdOCYIQ+DfzmUgBnZvo1", "G+EwEWHThYCYIQ+DfzmUgBm4KpU", "FJlPAAApNh4WBhxh0YIQ+DfzmUgBmaPo1", "Bqth4WBhxh0YIQ+DfzmUgBmZPo0",
  "GzAMFmfAwwIQ+DfzmUgBl5OoT", "YNgDAwwOcPUQQh0EbjmUgBnZwpV", "bWBMAAACaIwVgZzDasSC09juGsDUQQh0EbjmUgBm4Dj0", "KTGdAABSWBAw4w6gQQh0EbjmUgBmaQpV"]

private def bank30 : Array String := #[
  "1VgQMOMOoEM80EABi4wpU", "+CYPgmAAAApIAACbCMBYBzDasSC09jlBcEM0GgwBjWDj1", "EFgEFgAAAURAAAToTA4NOYbViQWnsc4LghmgEABi1Dj1", "b8HwDBZmrDAhmgEABiZOoU",
  "3YDAwYYEVweYbViQWnsdYJmgEABh4rnz", "BoQGEiZmgEABhXHoS", "YBgHQDmAdAOEXPOYbViQX6eyUmBYBzDasSC09jvBEMT1gAwBjWDj1", "DawKwFgAAAkicFgeAAAOCBMT1gAwBi5om0",
  "pNwRnQAAUm4HAAACWKhwkAAA4YFT1gAwBiaIm1", "1W4LgcAAAJEKhwkAAA4oFT1gAwBiYom0", "BwVgVgLAAABJhlOEXPOYbViQX+nspMpwi551GYNqxIL/72Uk8AAAccCoxPeAABi5om1", "ChtwXA4AAASoZThFzzmG1YkF/p7KIynCLnnUZg2rEgv/vZRFIAAByQKlPeAABiYom1",
  "DZgmCEXPOYbViQX6eyXCYFganMNqxILT2OWBUwBQApip7zwABiYDj0", "K2EJKAAFJsNhFzzmG1YkF+nskILBwEpzDasSC09jmgVPeAABh1Dj0", "DTAwxhiEXPOYbViQX6eyRguDzDasSC09jngfeAABhYrnz", "GmCisODDoAB0QOeAABg4GnS",
  "NYTMoeYbViQWnsdMCAVnnx", "blGOgAHVAoAWmnQ", "DVwKKAADQIBOYbViQWnsdcCATFlv", "DchSCDDasSCp7GgwCAVijO",
  "B8HwfBeBqB6gfguAopYKXcTJyhSBm1Dj1", "axMEwSwZYYwpYKXcTJyhSBmZxpU", "BuWFhOCcJYKXcTJyhSBl4jpT", "8PAw4Yq2DxllvDjJyhSBmYOqV",
  "amAmAsAwWwMLAwZZZ3DjJyhSBmVnnU", "CwLA4GBheDqBgAFJxoHARllncTJyhSBmTjqV", "24Lg+AsBzwwACiKrhsBllncTJyhSBl1Dj0", "GzAMAwODwLBMtlncTJyhSBlZMoz",
  "BtgYGFEg4VncTJyhSBk2Doy", "1oGgKBYGHcTJyhSBkUmmR", "Lsw4bA2HgcKIAgIypIs4VcTJQqsBm3Ko1", "F2YbB7B6w8DhRhAICKKkizncTJQqsBmYqoV"]

private def bank31 : Array String := #[
  "DWGBgGC8MMMYkWVKllQowBlZnpU", "G5hgYQgjCWVKllQowBkzjpT", "1YFgKAoNgVKllQowBkWDjy", "oFgYYGC2AwWDQ0SUVKlcVEgBl1nn1",
  "a4ZjBheDDhSUVKlcVEgBlUHp0", "G/AWAWA4AAASx2AAAERBUVKlcVEgBk3jjz", "C4LgeB4CgKBoFJPpUqWVEgBl2IpV", "4DgGAYHDVgpABASYVPlRUqWVEgBl4spV",
  "KChpgYUKuFIAICVCpJRUqWVEgBlYMpV", "DfgLALAAAATIXPGAATIXAAACXDsAAAIyDJRUqWVEgBk5jj0", "GhAcBwMtAAAEhB8AAARsFRUqWVEgBkXDjz", "DWgaAoFgYMVUqWVEgBj0mmS",
  "GrAsAwGGGYNSxILvYyogB8VikgGVEAMqWVEgBjYJlR", "1wcDBhDMGpYkF3sZUwAsUkAypgBWVEgBiUnlQ", "auAwAAa5ALwAADrgViAXPYAMgBg3Flv", "agHsFQaZhKGwGBwWCKaA00BjWGo1",
  "G7AigGxbAYJgeCKaA00Bi3qoU", "bMCwWgHAcBgAAH4qaA00BiUHmz", "CcBMDaD6AYDAwedRmDasSC/ex5CZg1LEgu9jK6AFYGKSAZXQAyEUcAY0BjWplV", "mBtgLBWAYVgeGgAAJogAB7DIRSwA0Bi5om1",
  "0YFCoNAAABPGigRSwA0BiVjj0", "DfBwuBi4BAlAAD+FSwA0Bh1Imz", "0wmBGCgWCwA0BhXrnS", "bYHA85htWJBdPY8wWDDYsSCz2Ms4AWg0Bg0mmR",
  "GAwDAxgMwDJgMYMAAEZM1IZgAwBjWDj1", "3VAMcDrAMDg2CwAAD3B1IZgAwBi4om0", "UGUGAAAUm4GLgUPDgAAPkGzWhgAwBi5om1", "GzBYKjAwYLBEAQESHWhgAwBiZLo0",
  "GlBMCMGCwaGhgAwBh3rnT", "NgNwNgPKA7Bi4CGQMAAP8Fx5aOAABi0Hm1", "BphMFh4bDBwLBEAQEeF5aOAABiZLo0", "yA6BYDoIAAUmwkEyQxP6OAABi5rqV"]

private def bank32 : Array String := #[
  "WAYAAACiIwTgxtMAEBMhMSUdx4ABjaMp1", "1wMNTCoymACAmwyUdx4ABi2Hp0", "NmBoGDgWBgw2LEgs9jL6AGlUdx4ABiUmmT", "BthxmKDhEAQEZBdx4ABh2roy",
  "DVwFwGAADcoBsVYgF1OAD4ABg3Flx", "GwTBMCgYMMWKOAe40Bi6Op1", "2w0gPSAzBhh51GYNqxIL97HxAmYNSxILvYzCgBcGKSAZhQAqOAe40Bi5JlU", "wVBUDgAAAUlQGB8BRRwA40Bi1jj1",
  "34JgmAAAESEwYYVWBRwA40BiZrnU", "0ILCwAABFhYzHBwA40Bh1nnT", "G1gVgFAUAAAfkC40BhWImy", "GCMCMA4PgMDCpPAAEeHxxQBw0Bi6Op1",
  "0wmCYFAIGGJxQBw0BiXGp0", "1YKgqAAAETBnAwWBQBw0Bh1nnT", "CoOFYDVgMwYYedRmDasSC/ex4ICZg1LEgu9jMqAFwYpIBmVAC5yQBg0Bi2plV", "DVBMDTA3AAABNGihyQBg0BiVjj0",
  "6DoFgtAtAOAAACVCYAAB4oCo54A00Bi0Hm1", "PDwcLguBgAAAoiAABLh0AAPHAVHNAA0BiVIm1", "DTCYJgAABHQdWGAAAE2FYHNAA0Bh5rnU", "DWLCwAABHwcylcNAA0BhWrnT",
  "BpQKCivOYbViQXT2PNAWDDYsSCz2M0IAWg0Bg0mmS", "aAhiGMCwGBmDUsSC72M0YAaGKSAZowAysVwHhABjWplV", "2YDAoBgWAYDDYsSCz2M0oAUgsVwHhABi0mmU", "YJgMBMAxMAxgMAAAJY2sVwGgwBjWDj1",
  "GCYDAoBgMFgYMNixILPYzUgB21iuAEABi0mmV", "G1gVgGBQaoAAHrgNiuAEABiXIm0", "TBMEiAARaBAAAKSwwcCwSACAlQ6EOAEABiZrpV", "BqswTAAACLwLDBCwScIEBLhEOAEABh2rnU",
  "NsLCRAAIxA5lDhIAICQguAEABhXLpT", "GAwMDkAzkAzBAAAJGDJhiqAAwBjWDj1", "GulEAAmjcFwMAAAJoqHhwAAHwgOhiqAAwBi5om1", "C6AMugDMDDjdKkYACeNYOHoIimAFABjZNqV"]

private def bank33 : Array String := #[
  "HoBnoBmGmEwQAEyGsE0MWSycQX7uSBm3Kp1", "mAwMCgMNWBgw2LEgs9jN2AHXQxZLJ9B7uSBmUmmV", "GzBMEiAAR6BdKIABOhYYRYJABAS0ExZLJ9B7uSBl3LpU", "bMEwAAAj8DysMIsEnCBAS8FZLJ9B7uSBlZLnT",
  "BYWEiAARBAQAAE5dKIABMQcxwkAEBIIGSSycQt7uSBl6LpV", "CaMwTAAACIYCAAAmYLDGrBJwgQEhgdJJLJ9B7uSBl5rnV", "G2FhIgAERQEAABPF0ogAE1BzHCQAQEigZJLJ9B7uSBlVnpU", "BpLYWAAAIjgLi5jhJwgQEjgZLJ9B7uSBk1nnT",
  "2JAAIkgMYUAAiSArgLgMAAGloApCgADlYBWIBd3gArJ9B7uSBkXFly", "BpYK4YsDD0AA/cBx9B7uSBjYGnx", "NoRwx6AAfyAp7uSBiXGnw", "Bq4HYKAAOYgEZliQU9i71ABMNqxIKnsaZgD7uSBiWCjP",
  "1oMAANNQBZgVYgF3uAD7uSBiTllu", "GwfsBzB7AZhYKDihmBoABi5Mo1", "GjwGcwB+GcwB0wTChmBoABiZHp0", "GjAMEwFgaweBmBoABh4vpT",
  "DwHOAABOTAwsDg9BwEPOBoABh6Pp1", "aPAc4AAE0TAwsNBwEPOBoABh3rp0", "brsBwZwbCwMEOBoABhWmnz", "G/gdh+BqDHFoABg2Doy",
  "DwGcwBsHMAZwUwTBih+AIABi5Hp1", "bBuYGMGYHYGCwWGSeAIABiaMo1", "G+GwZhsHww4SSeAIABh5Mo0", "GmBhYHBpR4eAIABhYvpT",
  "GDDMMQYUMMHDgQywCyQBi3roV", "DWwNgAAAlQowwYGWAKABh0Gm0", "jI3Aw8DCdQUAApKEIowQAABhzmqV", "G/B8DoCgAFEQAAEyFWQWAwQAABhVDj0",
  "BuwHBnBgAASMFhYGGUQAABg5Gnz", "b4KGoai44YATmny", "GrAMCwDAcw2rEgtPY4oEw2LEgs9jPqAEAAcUCAVJmR", "OGGHgYWJhEhDkAISBjaHp1"]

private def bank34 : Array String := #[
  "a4YYeBhYmTIABeSBizjp0", "DccCgKBTAoARxWAAAEcReSBh2jjz", "OGGAgYWJiWSYA4eSBjTjp1", "G3A0FBQFAjCwMSYA4eSBizmn0",
  "bjgoKCmBQAjQrAAACNC4eSBh3jjz", "KBYGNgGCYYaDQMSoCgeSBjVnoV", "1wxjwMLMmIAAmjSoCgeSBi0Hp0", "G44a0qmBQAiYKwAAAiYKgeSBh4Djz",
  "BnhMAEBOZgAgJkLoTKBATmYAICfCpkwpARUGZAACczAEBFQbS5gAeSBjTjp1", "Jwww8DCyhAACaNBAAE2GdMAABWbONgAeSBjVHqV", "Bwww8DCyZAACeObMQABOhVtNgAeSBi6Hp1", "BuOAAACZCAAAnwugUAAmQgAAJqCpgUAI2CsAAAI2DNgAeSBiZjj0",
  "GpQyiK4qmBQAjoLgAACOg+SBhXDjz", "GrAMCwDAcw2rEgtPY4MBMNixILPYwEwAVMCgBHwQABwYCwIBgJgA+SBhVJmS", "GrAMCwDAdRmDasSC+9jhQEzBqWJBd7GAqACEKpigA4UBYpIBgKgA+SBhWJlR", "mAYBgcMxw2B5AAIABh5vqV",
  "2wMDChEo8JAAIABhZPqV", "a0DQFAUCMLAwIABgzmn0", "EwDAMHGXAsHg+gBoABh5vqV", "bYGBgQmg4CGgBoABhZPqV",
  "akCQaCgoMLAxroABg2mn0", "DDAPDAMYMoGGgWCwkD3gABh3roV", "YNQG1AegAAFEWFgYAAAKMMgHgABhYGn1", "alAaUBiGx4YUOHHgABg2rnU",
  "GA3Aw8DC2DiQoEAAU4UkCeAABh1nqV", "BuwfB8CaAaaAdCwCeAABhVDj0", "LAYBglTAAApNBAACmLgsFw9geAABh5vqV", "N4MDCVMAACiNBAAChDQ4RFgeAABhZPqV",
  "Bsp4AAFMdWV0BQACjCIrCwMeAABg4mn0", "WCdgNgGAAAUkbAO68JAQAABhVHo1", "Gq8roCgAFOFRWFgYsUQAABg5Gn0", "CU8AACkgAAFJAAAKYgAAFBBdAUAAoIIAABRwccMAAAKaCAaGn1"]

private def bank35 : Array String := #[
  "DZTwAAKIqkpiyLjhniuA6k0imUgBlXGn0", "asAwLAMBzDasSC09jqwEAAETgTDYsSCz2MDsAEAAdWAsCAYHYAI6k0imUgBk5JmT", "SAhICCgKCMlMwoATlYAAAE5kMB1JpFLh8SBm2jj1", "JAiQIUFBGFgYkMB1JnEUy8SBmzmn1",
  "cMcM8DCooaDQkMB04mkUy8SBm1noV", "KgqDVXQCgAFZjJTMKAEyGb3NOYcViQV9PZMhAAATIZDATF0mkUy8SBnYjj1", "BwxwMPAwlDUnFAEBNhkMBV0mkUy8SBm1Ho1", "JyjRTPCgBWYzUAAFZnSMlM8KAFZ3UlZYyUzCgBOhcAAAE6GQwHUmkUy8SBmXDj1",
  "DVgGBYBgOYbViQWnsdyAgAAjUCYbFiQWexgkgAxkpmFACfCAAO5AWBAMEkAEwHUmkUy8SBl5JmU", "1YBgWAYAAARuBOozBtWJBfex3YCZg1LEgu9jBLABEVTFAB3YCxSQDBLABHUmkUy8SBlYplT", "1wMHAwOYbViQWnsd6AgAAjkCYbFiQWexgmgAgADvQFgQDBNABHUmkUy8SBlUnmS", "a4GDgYbCnUZg2rEgvvY78BMwaliQXexgngAqYoAO/AWKSAYJ4AMmkUy8SBkUnlR",
  "DVwDmG1YkFp7HAQCdRmDasSC+9jgIBAANtQBeAAAcZgCsQC93ABkUy8SBjXFlw", "auAAAOBgEAAcagCpigA4GARmWJBT2L3kAEw2rEgqextuAMy8SBiWijP", "GnMNqxILT2OCgE6jMG1YkF97HBQCAAbcgCbgKsQC97AB8SBhTllu", "MAhoMaBQDAYOETDasSC09jpEHAIABh6Lo1",
  "aMAhoMaBQDAYRMNqxILT2OREHAIABh1mo0", "3QJAJAHAkYbViQWnsdi4HCQBh2DpT", "oDmCYJ81AAE5zjwyQVngCQBi4Hp1", "Cw2wdAKAAVmfNQABNFCBBLFngCQBiaHp1",
  "NO+KmS0pATxJAOpkoKQE8SQKQJGG1YkFp7HUNngCQBh2DpU", "DXxUAATIYgJYgkDmG1YkFp7HcPgCQBhVDjz", "oMj3A1D3AzCjcLiyjgGCQBi5Gp1", "TAYwTA2B62B2BwGAAA4wbKWACQBiaIm1",
  "NLAzCweDeD4UGAABygqWACQBh3om0", "acBwXAYWES2ACQBhYspT", "JgmAYFBQsDgMAAB0gqaAGCQBiXom1", "CYJgGB8RQABWdsDgMAAB1gqeAICQBiYIm1",
  "BYWBg+IoAAqjqvCgwAAO0FQQACQBh3Im1", "0AABMhOB8VAAEyE4LgMLCAAATEEQACQBhZspU", "DWVQUNBjiMWQBg3spT", "NWAYFgGDwOYbViQWnscnAJhsWJBZ7GDuACAAOTgGQBg1JmS"]

private def bank36 : Array String := #[
  "cGGAUBnAimAoASk5htWJBaexxQIAAEpEakQCyQBjXDj1", "HBhg6AUAArOyGpgKAEkTmG1YkFp7HHAgAASREalxQCQBjYjj1", "CgjGugFAAKoqCqmAoASxOYbViQWnsckCAABLERqdACQBi2jj1", "DVBQcDCEXPOYcliQX6eyRDlIAICRDqdACQBiXqpU",
  "EpvipnSgBSZTdGDzqMwbViQX/3spMpqZgoAUmU4Rc86jMG1YkF/97KTQxCLnnUZg5rEgv+9kmFJTJgpASYXNACQBh6Mp1", "GviUAAURdGDzmG1YkFPp7KIq0MQi55zDksSC/T2SoUpABASoXNACQBh3KpU", "NWAYFgGCEXPOozBtWJBf97JcJzDasSC09jmoBMNixILPYwhQAVMBQAlwgADmoBYEAwhQAdACQBhVJmT", "asAwLAMEIuecw2rEgv09khBOozBtWJBfexzcAmYNSxILvYwhwARFUxQAc3ALFJAMIcAGQBg2JlS",
  "JDkM4DA4GGFgiYbViQWnsdUDbfSB4tgBj5ro1", "acBgcAwMMLBEw2rEgtPY64GZPSB4tgBj6Lo1", "aqoMKBhmOETDasSC09jsgZPSB4tgBjZLo1", "KAoHxFAAFZqDag8DmG1YkFp7HbAjBJ6QAtgBi2jj1",
  "EwZgoMKGhmOETDasSC09jugfT4PBABi6Lo1", "CVKAABWdDVBQV8DmG1YkFp7HfAjBJ6QPBABi3jj1", "yAchjIBviKAAKzuvgcw2rEgtPY4EBGCT2jRWBABj4Dj1", "mBmCYG+IoAAqiqS+BzDasSC09jgwEYPT6w0BABjYDj1",
  "LYB6tgGYMKrB5q4PMNqxILT2OFAZPaN0BABjYrn1", "EgRIKChqMLAMEIABw4DJ6w0BABizmoV", "LBgwFBjAUHeE6NkpnDQArwpSLKfABABjWHpV", "DXxFAAFaFWldAKAAVREXwOYbViQWnscWAjBJ6fABABi5Dj1",
  "BKlAAArOviKAAK8OvK6AUAAriYogcw2rEgtPY40BMJPSABABiZjj1", "BqwDAsAwHMNqxILT2OpgEAACWgmGxYkFnsYUYAJwAADqYBYEAwowAfSABABh5JmU", "NWAYFgGAAACXgnUZg2rEgvvY6qATMGpYkF3sYUoAJCmKADqoBYpIBhSgAyABABhWplT", "NcDBwMDmG1YkFp7HVwCEKYbFiQWexhTgAgADq4BYEAwpwARABg0nmS",
  "cDBwMFMBQAlJzDasSC09jrIBAAAkMCYbFiQWexhUgAwi551GYNqxIL/vZKQAB1kAsCAYVIAMg4AABhZpmV", "1YBgWAYAAAJIgAASKBOozBtWJBfex1sAmYNSxILvYwqwAYRc85htWJBfp7JIqYoAOtgFikgGFWAC44AABhZJlU", "NcDBwUwFACWJzDasSC09jroBAAAkcCYbFiQWexhWgAwi551GYNqxIL/vZLEAAddALAgGFaAC4AABg3JmT", "GuBg4GBKkKdRmDasSC+9jr4BMwaliQXexhXgAqYoAOvgFikgGFeACAUnlS",
  "DVwFwDmG1YkFp7HYQCdRmDasSC+9jsIBAANCoATmG1YkFp7HOgIAA6TAFYgF+uACAXllx", "DVwAABz4CAAOxgEAAdKgCpigA7GARmWJBT2L9kAEw2rEgqexoXACAXCjQ", "1oDmG1YkFp7HZQCdRmDasSC+9jsoBAANDIATmG1YkFp7HQgIAA6XAFYgF+2ACAWllv", "DYwXOBZkBRmWJBT2L90AEw2rEgqexobACAVCjO"]

private def bank37 : Array String := #[
  "0w2LEgs9jC5ABDoBTMGpYkF3sYXIAIzLEgp7F++AD1wCmnZviMqBFykkN", "bF2ALnZviMqBE1Bks", "BsQn+MAVviMqBD0Air", "1CE4jlRiThkq",
  "BMHMHzARgMWDAqSDmpA8Bj6QpV", "BswcwfMBGAxYMOSDmpA8BjZvo1", "bYdh9gTBnGSDmpA8Bi5wpU", "bYfYEwZxjmpA8BiXtoz",
  "GhYAFgEMBTmpA8BiXroS", "BDANDAMYMMCmCYcBUJA8Bi6Rp1", "1DANDAMMCmCYcBUJA8Bi4MpU", "pIwYwaMBCOAAEsQwGDBgyQUJA8Bi5vo1",
  "aqMGMGjAAAASIQwGDBiQUJA8BiZPoU", "aYZhpgQjgABJhGDGMUJA8Bh4Poz", "DTDMNMClGDGMUJA8Bh4voS", "1mAZgAYC4pA8BhYLnx",
  "1sBsAMCIpA8BhVmnw", "0MAMCYIw8Bg0olv", "CwALAIYAsCrBxDBE80YABkZvqV", "DQ4AOAjAOCuBDBE80YABj5PqV",
  "2MCMAsAMCsDBE80YABjYIn0", "0LAAsAhgCwKsBE80YABi5Qoz", "NDgA4CMA4K80YABh4Goy", "o7YDtgOmAzDsDBQqLWNBTlABjWmqV",
  "G2YB2YBzBjAYCgbAoJBY0FaABiUijU", "NsLAYPgDAAADxBzM0FaABh3Jlz", "GMBjAcwHMAzABgUYKWBsNAApjYPo1", "EYEYEZGAACs62A2AGB8EpY0NAApi4In1",
  "PDwKAYDAwFAcFDVLGgYABiUijV", "2wsBg+AAABMha4MABMhDAMAAA+QczLGgYABh5pl0", "BvHBgEDKMDAAAfYKImgYABhWplz", "a2A2AGBYRizGgYABhYvoS"]

private def bank38 : Array String := #[
  "GvA8AwcVngDxhXooR", "GjAMFhITHgDxhUDnw", "DSwCwIYXxgyDkP", "B4fB/BqwBYF4CwSARwA8BiYrpV",
  "DaQPwP4Az+AMsDLgRwA8Bh4sp0", "TQGsFTAHUwBpgcYDEYKGBwA8BiZRp1", "BtIGsFTAHUwBpgcYDEYGBwA8Bh5xpU", "FJcKsA6sA1g5TwAAKYzBkxIBwA8Bh4wp1",
  "DVXCrAOrANYMlmDJhwA8BhYwpU", "NcFg1g8wJgcCwPBwA8BhZLoz", "NocPYLCg4BBwA8BhWroy", "N7A7AbAYY8Bg0olx",
  "DDMOYNhgeAzBwzgQPDDlABi2rqV", "2YOYNYFwJgAABFHOM8MaABh3Jl0", "Fh2G4NAAAAUlrgYACk2DAAAI4oQnggABhaJl1", "Bth2G4NArYMAAAiQoQnggABhWpl0",
  "Bth2HmBxMCwOHggABhZQoz", "bx7ARYOFHggABhYNoy", "b2B2A2AsDDAgABg3ooR", "DBjBmwEwEMKANYBABiYMnV",
  "GGYZ4G2BwcYoDwBABh2LnV", "DV4BeAXALA+CwvDwBABhWKm0", "E01wFIDAABFwcTHAeGjABiWpl1", "bYdh1gTgYwTAYMeGjABh2snU",
  "F3TgGAACNClOAVIEABiXtoV", "bYdh1gNcDAAURmAwYVIEABh2snU", "Fh2HWA1wMABSRga4GAApjMBgwoDwEABh2snV", "DbDsOsBUYCWYDBjwEABhXMm0",
  "Fh2HWAMAAABSSAAACnCw4BVgABh4Mm1", "BvHx3AYKtcDAAUEGwYxVgABhWLnU", "HHx3A1wMABSTAAAApi1wMABQwbBjFACAABhWLnV", "BvHx3AqYEqi2DGCAABg2Lm0"]

private def bank39 : Array String := #[
  "2MAAI6D2B2A2AsDDCmiHg8Bi5Ioz", "2MAAI+D8HwPA4ZmiHg8BiUDoy", "GhCvA8BwPC5wAAHggPg8BhXkkR", "YMYM2AmAsCwYdRSwAosBjaNpV",
  "DRgxgzYCYCwLBjRSwAosBi5snV", "0wzDPAsDg4xSwAosBiZtpU", "DTDPAsDg4ywAosBh4MnT", "GrwC8AuBYXgosBhWKmy",
  "C8DgoA4KAMYCOuNFDcAoJARj5LqV", "0YBg8KUNwCgsBi2rpU", "CeA00ywJTa7GAApPYHCaa6wCgsBjXHp1", "Xdhym12MABRFYNrRSwCgsBi6Op1",
  "Dbuw9VgpSwCgsBiWnpU", "Fh2HWAAAAUkYGuGAAlQzAYMGKCAAsBiZsnV", "NsOw6wFRgAAAlwzAYMKCAAsBh5Mm0", "DePjuAwa4YACQg2DGCAAsBhWsnT",
  "3j47gMDFsGMsBg3Mmy", "oJWA3CwsDBQkEg0R8ngABi4GqV", "DRg3A3AAABEIEwMBQAAAJIqCCPkAABh0ijU", "NkJAsAsCEPkAABhVjpT",
  "QoBwoBuBhjBvBpgZKFimAAApiaSp1", "GwoBwoBuBhjBpgZKFimAAApiZLp0", "UgG4XYB3YB2YB2BYGYKBQe2LIAABiTmqV", "1cCzAOzAMAAEVgTAwqAAACXCoK2LIAABh0ijU",
  "GuDhmBxwyrIAABhXLpT", "FGNDgATmbGhwAJy1wYACc9wHcBeAWBeCghwBYApi2Km1", "Hg3g2uDAATR8PwxwBwNsKUEGAAApiXMm1", "BUBlQGYUQewWGJigiwcFABi3to1",
  "uAuBCLXDYACs6AACNQJgYVAAABKQVBVQRIAABh0ijV", "DXBwAAATYWuDAATYcwJg44AAATUERIAABhZrpU", "bRRS7BYEEOLIAABg2rpT", "BsQdgdgNgMMeKAUoly"]

private def bank40 : Array String := #[
  "fgXB8HwCwAsBYUhaDVAFApi6Lp1", "BYGLBcBcB+AfgEwBgAAAkjmiLAsAApiZpl1", "DTAoMoNsAsBYErAsAAph3no0", "G5w0DQQgQgLAYAAASIUsAAphUmlz",
  "IGAOTAMVAMbAN2A4YDbA5g7xbAUAsBi3jo1", "NuBwTATAGDwpbAUAsBiXLp0", "DQoWBYAAACktcDAAUkwhCrAUAsBh6Lp1", "N0KFgWBUwhCrAUAsBh2rp0",
  "G1gLAsCwTBMAwOAAAEjBIUAsBhUmlz", "gYA4wOwD2CFAOwUNPBAMaABiXjo1", "BrFguAuBMAAAEnBwAABNHBAMaABh3Jl0", "M4aBoAAACktcDAAUmwYAAAlIKAAAJ4oIAgABhaJl1",
  "Dc4aBoFbBgAACVgoAAAmQoIAgABhWpl0", "a4XA+GAAIrgIAAIrgJgYVAyqEoogABg0ijT", "G9gdgNgLAww+GAAIsgIgABg3ooS", "DIDIDQJAkDQQgQgLAYAAASCBRRz9AAApi0ml1",
  "BWBWBECwLBEEwTAMDgAABIYEhRz3AAsBi0ml1", "WHYbQLAyAyBYMAAASKBzUUc8wHQABjYpl1", "FYFYCwTBMAwHAAABIh1Rz1DQABi3moV", "BGD50l+AAKzGD6Tl+AAKzOWAAIxgMIjAACs6AACMYCYGFQaqESqOeYAABiUijV",
  "NhLAACVD2B2A2AsDDE5YAAjKAueYAABh5opU", "2EsAAJcPwfA8DhmeYAABhUGpT", "DYRwAAkIIivA8BwPC5wAAHqQCAXkkS", "b8HwPA4ZlYKAYInx",
  "aEAQSFCIAUGnw", "BshIKCELwKAVkkP", "aYTgAWqmO", "BrEAVGmN",
  "BrgRwATllM", "BGAd3bg4MREkkg5xU/nEZgRSBn5xqV", "BrCwLBZngRxU/nEZgRSBnYqp0", "JThFz34ABVGDAMYBgrwPNEBxU/nEZgRSBm4OpU"]

private def bank41 : Array String := #[
  "GAwYDigNfANfAOYDLSY4wYABj4jp1", "EMBwwHGB2FhEgeaYoY4wYABjYvp1", "BscBgsAYLAHTAMFqoY4wYABi5OoU", "BsYGSBkgZwHAY4wYABiXjoz",
  "SYBiYBiYBmGTAZ2AagYWKCYZYCAQBj3Km1", "BTAZMBkwGYaYHbAbYGYW4oJhlgYABjWqmV", "GjgY4HTAMEAAAniJhlgYABi5vo0", "KQAAFJlTAAApJQZQdYGEAAAmQyBlgYABiZvo1",
  "DVRwMcDpgGCnCLn/AAJsKhlgYABiZOoU", "aUGUHWBhUplgYABh5Poz", "GlBlB1gYVgYABhXDoS", "a2A2AsDAwbAYABg3Inx",
  "CcDnA8wwOcEjDDAlHiQBj4MqV", "GeejgDgUwPhgACKIwRhhhwkABi6OoV", "BqaZQFBWD4YAAjiYRhhwkABiXuoU", "RgNGAxgzCoAAARIZgAAApJhhgxoABi3Nn1",
  "NagNqA0wOsHwwABFhMJ8BgACiJhgxoABiXMoU", "IPdKcfwACkwe6co/gAFJuB8BgACkgAAFJuBQMKxhjwAQBi1Dm1", "BsHulOLG/4AFEYPdOUWN/wAKImwD4MaNgAURY0DAAoibABwAYBhjwAQBiVGmU", "CD3SnH8AApjB7pyj+AAUxuB8BgACmIAABTG4DCY0DAApOWMMCAABiWKm1",
  "Ng90pxY3/AAoQwe6cosb/gAUIbgfBjRsAChCxoGABQhuAwlcMMCAABh2qmU", "NfHAAEVBbAbAWBgYNgMCAABhZIoz", "GvjgACLgvA8Dhhh4CAABg0Doy", "Br4YAAjIMinAcGbBwwAXEkR",
  "DMCYEiANIgDvDHDGEcNAsBj3Ln1", "NbAbAWBhjYDGEcNAsBjZIp0", "BSYyYAAKTw8DwOGZ4GEcNAsBi6Ip1", "arw8DwOGZ4GEcNAsBi4op0",
  "NsLgOA4Fg4oEcNAsBiXEkT", "NYuC4LAwMM4cNAsBh4uoS", "Dc0NDhhhNAsBhXDoR", "kM8zgGBYJii0h2APsBjaNp1"]

private def bank42 : Array String := #[
  "2QzOAYFgmKFDwBYBh3tp0", "NfAOA4BYCgYLjwBYBhYqmz", "dBsBMBkwGsFw0GZGEgAQBh6Mp1", "b0GwEwGsFw0GZGEgAQBh3sp0",
  "G9gLAsFoDYB4EgAQBhVGmT", "IwGHAYcBxgWDhSMuAAR4TCEGCgFABiaRpV", "GpgYoGKBzBxQxGCgFABh4opU", "BucB5wHWBa0qgFABhWqmT",
  "DA3gmB4N4OkCYAAAEyEAAERgfgiHDPWAABiUijV", "NDgMOA6wBgnDDPWAABh4qm0", "FQVAWAWA+WAAIyCAAAUlYFFNWAABiYrpV", "HBnBkgZIHKAmAYcKCCWAABiYtpV",
  "LCwKDKDmDQAACmKrEoYWAABh4opV", "BpLnAecB1gAAAJ0IwQAACZggAAJyCYWAABhZqmU", "BuoHqB3BymEoti2AABg5KmT", "GzBMD44AAiMDeGWAABg2roy",
  "bgbgAAASmsA4BgcLaBIAQBiYKm1", "Og6AAACSO3AoGFRZwAAQBh3qm1", "b2B2AxoYAEsVgWC0BsA8BwAAQBhVGmU", "GoGoC4Bg+AcBwYsCgJIA8ABh3EkV",
  "b2B2AMCwNgNgaB4ChIA8ABhXGn0", "+D4DBwcH0GAAKS8DwMoBgAUxSD5AAABhTmqV", "DZgmB8BgACiKtIDGgYAFCElAABH4FQiJAAABg0ijU", "GzBMD44AAjMCAABIQWNDAAkIN4YAZLoz",
  "bYWD44AAjUCYsIIAWLoy", "GvhgACNwNwsQVgoKQAUnlx", "BrwPA4ZngAXonQ", "BshIUIggAUDnP",
  "BqgoJwQASDkO", "N4AAYDALgAWFlN", "MDBQaBhDgTPBRRTlMdhZtTRWBn2oo1", "VBUD4GygZKBwoop0jsLNr7RWBn1EkV"]

private def bank43 : Array String := #[
  "DRgBgMMDjghwDYCwsGHQBYBi5mpU", "aYBgcoRQHgcGHQBYBiXmpT", "GqgDAGAXABgNQci1DSb+w1hsHQBYBh0ijS", "G3AUBQQhYBgzjmx",
  "BshYBg1DmQ", "BMC2AcwLYB/gZcAoHFmnB8OAQBj1EkV", "WgAwFoAMCw3DA4OMs04LgAQBjXJl1", "DSYAmALgGIuA2Bhi04LgAQBi5MoU",
  "BqsAmAcEcEmBw4LgAQBiYnmz", "GlgGgZGgeGYLgAQBh2DoS", "NWBQlCWAQBgzjmx", "EWAZgGBhgdQU4HgKG6SABgBiWGqV",
  "DZgGBMDTAwwAAARRDAag5FqGk39hvg2aSABgBh0ijU", "BtwXAMGggwMSABgBhXtpT", "bGBGAhgBgzjmy", "NAUNQyDBjHDPGAEgBh6Lp1",
  "00BQyDBjHDPGAEgBh4Lp0", "GhgWFgPAHAYHAMGGAEgBhXJlz", "MDAYMYMoIsDjA/gEHGGBIABiVGqV", "wAwLCw3DgMDgUMcZoAABh3Jl1",
  "0UAUA8A8AYAAAE8QAARUEYGoORahpN/Ya8DYZoAABhUijU", "DUwEwDgjgiUAACXDoAABg5Hmz", "BqwLAoShCKATmmy", "DQwHAYAwKxQAAgcCAYKmR",
  "aMFBgMEkKAVGmQ", "Cw7DmCYDQBBTRRJ2EnSARlWDo1", "6DoDQCIDIgOYCGNU08HYSdYBkWKo1", "DawE8A08A4wLgwMAw08HYSdYBj5tpU",
  "DbgUgOYNBBgY8HYSdYBjXtpT", "BswTAaBIHYSdYBizjmy", "CYOqA7DjgzBQkT94EbARYBj6On1", "2YOqA7DjgzBQk94EbARYBj3Dn0"]

private def bank44 : Array String := #[
  "DQwLAMCw3AwMAADRwEhgQ8BYBh3Jlz", "NTALAvAl8BYBhYHmy", "HB9gAAASnKwdR8HgAJTxI4BoPsBi5OoV", "Bs3PcAAkjJz3AAJIzgPgwABJGYFYCYOHPwACDgmGBoPsBi3Ln0",
  "LDsNMAAACWOPgMAAUmMJiQwQAPsBi3uoV", "bYdhpgPgwABIhxWMJgwQAPsBiYOn0", "mDmDDQDAAAkwxgjqPg8ABJhSQwwNBYBi3GoV", "Nm57gAEqGTnuAASoQwHwYAAlQmAYFgw5+AAQ8EwwNBYBiXLn0",
  "TpgAEAgZUwACAQL6DAAFJUKBAAScHxGCABYBi1jqV", "MB9BgACiIwGAYFhviGCABYBi5rqV", "NGB9BgACmJgwMHGKiGCABYBiZLqV", "NDADAsHwGAAKEJLjgYGAABroDSsGCABYBh3Jl0",
  "NTAAAAk4L4MAAScEsBwvAAACXgiABYBhZHmz", "GrBIpwUQgELYBg3nmy", "acBwSChYBg1DmR", "OGsAwYwaUB0wbhmUpBfwAQBjaMp1",
  "GuGsAwYwaUBzhmUpBfwAQBjWLp0", "NrASgNKA5g6wGwJBfwAQBi1GmT", "C9AO9AMAABObeBYK6yDLHUSAQBjaHm1", "NvQDvQDAAATRt4FgriDLHUSAQBjTmm0",
  "6jxwACkjBjBtgDAAAAUlhYGHPwACGQNjLHcOAQBj3Ln1", "LBeBeAuA+AYAArO4YHAAAbiAuGWMsfwAQBjXJl1", "bWBWA+AwABTHVIDgbAMsfwAQBi1GmU", "NMDD4KVYDBhwsfwAQBiZIoz",
  "DWGAgcGMofwAQBh2ooy", "DQgCBcDDgUBAQBg1EkR", "GwbAWASBjwHYuBzCmhgoBgBi2Do1", "BpzAGmAXAZYEwHBkwGGhgoBgBiZtpU",
  "Bp2AawHBYKCWDBgoBgBh3tpT", "BpYBYBwLAjGoBgBhTjmy", "BFAMoNjANmA1CYMwKDrBR4w8EgBi3Gn1", "BpG2BmDGOGSH4w8EgBiYrp0"]

private def bank45 : Array String := #[
  "DZgsLBmAzA4AADQ4BsMEQ8EgBiXJlz", "NcAbXAGFAdgrAZhsG4JR4EQ0AsBi0HqV", "N2D2DMFwJg9gUOMEQ0AsBiVEkU", "MEhyGIgHsBQRgRYEQ9IABi3MoV",
  "bYdh3BcAAACZCAACLgqtQci1DSb+w0eARg8EQ9IABiUijU", "BZAdkB0CAAKSYMZxkhqAiEgABiYrqV", "BswTBYWCuGDgAAaTAJLgiEgABh3Jl0", "DYYD2DwmCcLlAAAkoIiEgABh5Hmz",
  "bGB+AhYVE4sgABgzmmy", "GuAwQQtwsgABg4KmR", "BMCwsEwGPHAwcAADTYBIywwABgBh3Jl1", "BqYCYBYEwTCABFGYDAwABgBhYNp0",
  "CwLAAAAUl8BgACknBYKCWDBgBg6Np1", "asCwKnBYKCWDBgBg3tp0", "BpYBYBwHBUCSBgBgzjmz", "WAxYDYMPgUHBDCiZAGEgBiaIp1",
  "0WAxYDYMPgUHBDCiZAGEgBiWIp0", "BvwVBMDBwPgcMGEgBhVEkT", "KGxgGxgG+BgACcgAAiYLqPh0ACJg1B1gIAPEgBh3GoV", "NdN5wACaMnP4ABFQYufwACKggAAJovhgACKgsLAw5+AAQ3AfEgBhXLn0",
  "MDFAGxQBmAAACeIAABScGBw8AJEgBh3In1", "LgVA+AYAArOrgYcD4HDEgAEgBhVEkV", "NmCwsHwGAAKY6nAYHAAAazANhkgBg3Jl0", "bMEwPgYAAnQ0tQLBsEgBgzmmz",
  "MLCwMKPwUCYDoEACPwLwUBAATnQFgABhTDqV", "NqAmAyYDqDwAAATRAABEEB8GoORahpN/Ya5ANlgABg0ijU", "G7BsEwVrItgABg4Hmz", "Uc84ABOZuecAAnMnP4ABEoGLn8AAiUC+BgACcvhgACJQPYEwcOfgAEA4B0ANAsBh3Ln1",
  "sDsNvgDb4A3wMAATRfDAAETgdjCY8sAAsBh4On1", "TpgAAKzpgYLgYcChxlgAAsBhVEkV", "JgmCwsMOAwOAAA2GAccA88ABh3Jl1", "MAwTBMGvgYAAmwvhgACLQKg2AjgA8ABhXGn1"]

private def bank46 : Array String := #[
  "CoKguC4HwDAAFZ0AABMwQAARPAdWoORahpN/YbHANiigkh0PhccWBmUijV", "BuwbAAAAnwvgYAAnwzBOEAAAmoIAACZwKgkh0PhccWBl5nm0", "Bvh4CLYVE4qQokh0PhccWBlXnmz", "aAACNQL4YAAjUC4DAYQAAIqgIAAI1gMh0PhccWBk4qmS",
  "NuFoMGJcFtBR0PhccWBkXqmR", "BpgxnGGwKPhccWBjXrnQ", "DWMQhBccWBiVjnP", "NShigAA2qAUcWBhUmlu",
  "C1wFD4Pg8MygTjg4YABi4oqV", "GtwB4FwXAaAAAOR4css4YABi3kkU", "34PgOC4ss4YABiYwpT", "DbwCwCwLgyws4YABh3toS",
  "BuBogdHQfHQdIfEhjljt0YABj5Qp1", "2+MMHg2Hg0IYcsU0YABi1jo0", "0weDeDSw0MsU0YABiYDpT", "nSgABOaEAAJzodgdgbAw4aoBgYABiXoqV",
  "B4Hg34Pg8MyhRlhgYABi4oqV", "08AAABPG4LgqAAAcoPBlhgYABiXkkU", "DTBcAAACXCuBcFgSuFhgYABh5PoT", "GsNAIrQaHFBgYABhXooS",
  "BqwDBQlDDgAAbvAMYABg0mlx", "DwTBzB1gRgsEw73gMPsBjaOpV", "BrwTB1gRgsEw73gMPsBjYOpU", "CsBWBWBGAMAAABSTCsNHeMAPsBjZKnV",
  "NGgDQDQFWHeMAPsBi1DmU", "DTg3DcMAAEWEoAABxQJCeMAPsBiVkkT", "DbguCYDBi4MAPsBh2KnS", "BMHMGWBGCwTCOW8BgsBi6Op1",
  "bMGWBGCwTCOW8BgsBi4MpU", "sAsAMAYAAACkmFYMcKABLERyxgAsBi5qnV", "aWAWAGAqMBhWAAAEiFyxgAsBiZKmU", "GnAcAwGDFwxwoAEmGxgAsBh2KnT"]

private def bank47 : Array String := #[
  "NOA4BgMGLilsBg3KmS", "QwEMA3AdgdgTBYKeBYB4kpjXtoV", "sOw5gDA0MBYLMBhSwAB4kpi4voV", "NBgAYC2ApgBwKYCcKwAB4kpiZrpU",
  "BoYAYF4FYBQVgVF4kph1mpT", "BWBWB3AKwFJ4AAiMCrAHAwMGWHAAJApiaIp1", "24Lg9AXAMFwFDDBHAAJAph0Dp0", "Bs4H0B9AAAAicCOAOAAAOBAdZAphVkkT",
  "cGYBmAJgCwJgcCwPCwZvAA8Bi3LpV", "FDYDYBYGnBYUHAIWDMAA8BiWLpV", "bAWAWAMHYF2AsGnB4MAA8Bh6Gp1", "3wOA4DD4L4HBQMAA8BhUGp0",
  "bMEwDAOAOAAABKQVBl8Bg0ijT", "zAzAKDYHDYBgvLAsAApiXmo1", "DewOwLwEwEwDwDCwBAAkpiXooU", "Pg+DIMghQwAApKwLAkDHtAAAkpiUDqV",
  "DaQKQIRMAAKIqzBMAAACZCAAOTAdAAAkphyDkU", "IRGAAFSG8C8C4FwHxwABHYFcA4MULCwAAph3oo1", "bOBOAAACPQI4A4AAACdCAAOXAVbCwAAph4kkU", "VBUAAABSYRMAAKSAACPwJQFAAAAnwgADmQEAAApi4AAAphaEkV",
  "2oKgVAABEEBKAoAAAExBAAHNgJK4AAAphYEkU", "D8D8BjYwAARDAbguAAAc6AyGO2gAABiaEkV", "WAWAMHYF2AsGnA62gAABh5GqV", "JTYAAFZ04DgMPgvgcFC2gAABhUGqV",
  "2YJgGAcAcAAACUQKhEugAABg0ijU", "NTATADAcMcDCxQADTkAQAAJTA4AZJlz", "BqwLAMFCUMAAGnYA1CoAUoly", "BswTAcGHgpgAYNnx",
  "G2FgoIwAWonw", "GokgATjmv", "GGYeeEQZhjhhCng7dSFmQBk2LpV", "jJjjKABWdVAbAbAWBgYKFHB3bqQpgBk2on1"]

private def bank48 : Array String := #[
  "G3BcBg2A2AsDAwYJYlp1I0sBk5ooU", "boaDDwPA4YYJYlp1I0sBkUDoT", "HwfAIGEbAHMQABOY2ANwwwMCNxLSZg0sBl4op1", "HYHYAUBjBMwBzgYAAmjMwBrAwMGmeI3EtLg0sBl5ooV",
  "Pg34DCbAOcDAAE8ZsA3DDBUwI3EtLg0sBlYooV", "GpgJgDAMBwTAAAAmQ4wI3EtLg0sBk5Nn0", "sAAABSYyYAAKSsBgYKFgAAAmwpgrEtLg0sBkaNn1", "GrAqsBgYKFgAAAnQpgrEtLg0sBkYtn0",
  "GrgLgcpwYcD4AAA4GAeGLEtLg0sBj4EkT", "1cCYDgOAwPAAANWQBsMtLg0sBi4ply", "BrQWCgoMJAAAatgDxLg0sBiUjlx", "BqgihEAAA4SASM0sBhXkkQ",
  "OG4fhsCoHYMHBcKGHuAS8BjYspV", "DcwNgxwDxwDGCjAMDAw8QA8BiZtn0", "N2DwygMwpgYY8QA8Bh2snz", "1sCcBsBwY8QA8Bh4Ioy",
  "BWAVgAAAJTMFBtH9AASmwEcBrBA8BjXNoV", "FwFwAAAJI7YUG0f0ABJHgRweBA8Bi2soV", "DZte0ABLGTXtAASxfBgACWNcdgNfQAEOFweBA8BiWnn0", "woA8KAO4K4DMGLQ6POAXvA8BjYKmV",
  "aoah1gMgZhKCOAXvA8Bi3qnU", "GYGYD4MAASoQAACkjBRgAAAFMTAxwCPA8Bi3Nn1", "3YNgAAAlwqmFMD4DAAFCFhwCPA8BiWsoU", "bBsAAAEhBfAYAApL4McOgAUkwpgfAYAAowsCOAQA8BiXtoV",
  "G7BsD4MAASMFVjgUACiJhTBSsOAQA8Bh4Nn0", "0AACSgvgwABJQWwJwGwHBhgQA8BhZIoz", "1xXgqB4KMwQA8BhXooy", "BuoGoBwYcAAA5SAc8Bg1kkR",
  "TBMAwNgNgLAxnmECggABi4IqV", "BYWBhrwPA4ZiGECggABiXoqV", "GmBguAcGHAAACOIAA5eAeMECggABh4EkU", "ww0AAABSXwGAAKSoIoAAAiQgADmIBIQQOAABhaEkV"]

private def bank49 : Array String := #[
  "1hhoFVBFAAAEWEAAczAJCSAADsBh3kkU", "DcwMwBghgmDwYjsBhZLoz", "3YNgMIwsBDDsBhVjoy", "0YBgbAcGwFARQADY0ATsBhUmlx",
  "YDGDGD+BEDYEMxwEqgnAABi6Ip1", "0GAxgxg/gYEMxwEqgnAABi2op0", "0+ARA0QO4MAAHPwCqgnAABiVkkT", "GrBrBmBgMEgnAABhVGnS",
  "GgYWAWBbBwsGZOBQAQBh6Mp1", "NGBjhQAJIlgZhoDBUOBQAQBh3qnU", "GjgAAASxGAYOwDgeBQAQBhVGmT", "HAhgGDsA4OwGTCgATl4KToACAID4sHAABh6Gp1",
  "0oIwMPgUPgZMKABNGQsHAABhTmp0", "aMAoAoDHBQAJ4gABAUB1AABFQVBHAABg0ijT", "2mOFAAlw8uhFAAPjAXAABg1joy", "JgLAZgNmAxgjgywajQeABi3KmV",
  "WBwNgbYHpgxKCWDUaAABiZKmV", "GBhmGYDwG2A4MMbYkaAABh6Ip1", "NYY2NgkDeCjMkaAABhUGp0", "NuAkDJA8OAAAdZAKQaAABg1kkT",
  "BuwbAcFhxxS6AABg3Loy", "6gOoBaAmIABKZihxZJAADxi4up1", "DsDsDVwJiAASRzjHPJAADxiYsp1", "NbgG4CUAAEsbgkx0oAEsZCAASxvJAADxh4rpU",
  "GOFAAkQ0UAdFAHOBmAwWUBpoZPAADxi5qmV", "DRQMUDGASA5FAZPAADxiZKnU", "CkpQCUBqAAAAUxkIABKhmKJJPAADxiYupV", "GqpgJgbBKeAABQhmIABLhxjJPAADxh4sp0",
  "BMBMCU8AACk7BKbHYoAFJlPAAAowzEAAkIOMY5IAADxh5Rp1", "DUwEwFdgY4FAAojSyEAAkYOMZIAADxhZxpU", "jAJcAMlwA7NA1gjC0gWCAQBi3toV", "2MDjA2OFAAk4IwDBFgHWBsEgWCAQBiVGmU"]

private def bank50 : Array String := #[
  "Jg5g3AwMI4DuBlAUACk+CQeIVyLDA8BkWGqV", "GrgLgGBgxwKABREAAIWgKoAAI9AqEgIVyLDA8Bj0ijU", "FYGebHCgAS0EYBgbArA2AQQrUAQC8BkVGmV", "YLgLgXBUDHAUACsgABDEB0AAEQQFQkBBCtQDA8Bj0ijV",
  "NMDDVsBsBwYYUBCtQDA8BjWon0", "CgoDAMDYD6DAAFJbAoeA/EK5AA8Bj0GqV", "MDBsB9BgACiLYDgxvmEK5AA8Bj4IqV", "YY14H0GAAKYvBRmKmEK5AA8BjXoqV",
  "NuB8BgAChCSnBhwAADgMAXFEK5AA8Bi1kkU", "G7BsAAAElgTgY4UACSwNhxwAABK4G5AA8Bh5Loz", "N8PBoVQ4IIyF8Bg2Loy", "4OAQfAGAGBYTFY4AADxh5mqV",
  "GlgFgTBTA8HBg4AADxhYIp0", "4DgAAAKS+AwABSbCsJAhjxg6Ip1", "NOA4FbCsJAhjxg3op0", "NyDIKSBIAAAJMIAA4RAHxgyDkT",
  "CwCwK8J0oACAsA0QAD04BcZQAgABiZnqV", "MDDYDgzg0sNSxQAgABh5jqV", "1QUGwGwFgYxQAgABhYIp0", "FAAABSSg7A7A2BhYPEBQgABiYop1",
  "EUOgSDGBINhYGN9wAgABh5ro1", "BvwVBYcBgABAqAQ4DAABGUBUIhwAgABhUijU", "GBh4HBnBxowAAUmwYQjQwAgABh5nqV", "CMmAACiIAABREAAAow62A2AsDDGCAAgABhaIp1",
  "2MmAACmOtK8DwOGYggABg3op0", "bcFwHBhwAAAS8EAAcSgDwoogABg4EkT", "JBqBqAUAwFAwsDFgZRgAABh5ro1", "EhIagagNgUIAATRbAWBhhUhgAABh5oqV",
  "DYyMAAFUVRgGBsCZAACeLYFFEhgAABhUGp1", "QH4Bn4BvBQgABMheBwzJ0wAAFZVoEgABh3oqV", "FBQ6BjgKABWdGCAAATYZtgaAAmwmCnAAABhZtoV", "DJ0wAAFZnR8MwABWXgoQAAnQvA4Zk6YAACuJpAAABhZIqV"]

private def bank51 : Array String := #[
  "RkYAAKzqr4BgACqLwTIAAT4XgcMwlU06bWGwnJR8dBErxqaIp1", "24LgAAATEF8DAAExBODDgAAAk8CAAONQB4AAATKB06bWGwnJR8dBErxp5kkU", "G6GgYqgigAABKIEAAcbgCQcK6bWGwnJR8dBErxpXkkT", "DZgmBwxwMJhQADQaAEAAEQIBybWGwnJR8dBErxo4ply",
  "G2FhQlDAABoPACDAqWGwnJR8dBErxn0olx", "2nDGoFAAD6IBLBZFPGgJKcBHXnmw", "BtUJTApZFPGgJKcBGTmmv", "BpwIICgAMS4AXBR8dBErxk2FlO",
  "GhcAoADEyAEdBErxjSjjt", "NoTYBSBErxiUFlM", "IDADhgMmAwsAVgPgpKaEtA8BjXNn1", "GkFABwKAHYdQCegKaEtA8Bi3JmU",
  "BhQBwUAfAUBygawcoMd5TQcA8Bi3uqV", "2CgD4CgOUDVypTQcA8BiXMn0", "N406PjMIsDkwPQcA8Bh4wpT", "NTo7DLBjY7cA8BhYLoy",
  "2jLAsK2DcA8BhVooR", "NVgJgVgKw8Bg0olw", "UoB0oB2AwaGYMWWM0F8BABjWIqV", "N2DYBguDmAwmAoO4GgM0F8BABi3JmU",
  "G5kwEwGDFQGAegogABh5Qoz", "amWBYMZUogABhYGoy", "EDgBwOAGxbHR5WSiQgUCwBi5rqV", "NsLAYGMwRiSQgUCwBiWrp0",
  "BowDAAABLGYAAAhwnAGBggUCwBh2Jlz", "LsLAYM0zBiIckIHOBABjVop1", "DRgGBDgDmAoHBUCQgdIABiXJmU", "HAMHAOYJgDAOAwuBSQgVYABi3Mn1",
  "wDAlAbMAAACZCUCKgKSEAgABiXJmV", "GjAMAAAEhB1mAAABNhmAAAISCcAYGSEAgABh5pl0", "NMDAAACRg2FLYAABCwVAYEEAgABhXplz", "BqsBbATArAKLWAgABg4ooS"]

private def bank52 : Array String := #[
  "NXAvAsFwLjxg1ooR", "DbwOwK8AIXxgyDkQ", "mA2MA4YDtIwPIMsDDgOQ5xyfEgABi5yqV", "1jAOGA7GgOQ7zZgOzRgNyfEgABiZLp0",
  "DYYDuMgDo2IwPOufEgABh2rpT", "bchmBhY4HYBgcgABg2Jly", "bcGY8EgABg2IoR", "xwDzCgNPNqA2OqA2NjTgPyg2DgABi5Rp1",
  "BuUB8FBsUcwZQc0Cg2DgABiXLn0", "GwoBpkTGxlgeY2DgABh4wpT", "amw4JpuAoGWB+DgABg4Doy", "XYGAaQdGBywOAWFW8Bi6Pp1",
  "Bt2BgGkHSwOAWFW8Bi3op0", "DYMA4MA+YDDgIQW8Bh3Nnz", "ygPKA8u0xg2NYDtNJAAW8BiZvqV", "DXBwYKDrA5QWDpAAW8Bh3up0",
  "G2FgYa5MW8BhXMnz", "DNYFgMGJoDzmNBALA8BiXmqV", "0wmCYMxwMsC4BALA8Bh3Mn0", "DFhYJ0CAAKSYUgABGwTgqgc0AA8Bh3sqV",
  "NTTAABHQVRgAAATIUVA0AA8BhXJmU", "BoAAEnBplYYbA8Bg0olz", "GlQAelQAaMAzAQg/ACCwBi3Nn1", "vSwA9LADMNCwDsEGIACwBiXMn1",
  "aYGELAGJAcGIACwBh2rp0", "MDCFgDzAAAKSMFJ4AAS8FYLhQIACwBh6Lp1", "awxDgGmqYOEQIACwBhVop0", "bDgHDgGAABIYEYKU4JgywBg2Jlz",
  "gwDYYA4AzCkAAItAlBVA4YBIABh3MqV", "aBwBgcAYAAIvAjAUDgqAYBIABhXJmU", "DgY4GYGCgkBwXAoIBYABh3Mn1", "4DDgMwUBgjAACMwI4FOAoYSAABh4Mo1"]

private def bank53 : Array String := #[
  "jIwAAVnQAARqBVGAAABNhKBFQFHCIZYjwDxk3JmV", "bDgHDgGAABJ4ElGAAABOhGAAABOQTgmDHCIZYjwDxkZpl0", "NigOKAwAAJRAmHKYWKoWCCIZYjwDxj3plz", "BrFwMAAAjsDMLmPAZYjwDxi4ooS",
  "BuaGdCokhYjwDxiVooR", "DegNAUOgzCQXwDxhVkkQ", "NdATwDxhWsnP", "Bd2HOBWTmgjgFW8Bj4tp1",
  "NsOw1g5QAB6MwWEYaCaAW8Bi4spU", "uzD8OU8AACkjgVk54aAW8Bi5Rp1", "Bt2YfhqjgVl4aAW8BiZxpU", "DTDMPw4wAB7CMBhcaAW8Bh5Moz",
  "DWNjjAAH0JgxEaAW8Bh3Moy", "GiGIYAAfwzBMCBgW8BhVpmR", "GeZYHBYGdgYYIEUAI8BjZOp1", "DfD8O2AitlgAeYNQwAgRwA8BiZLo0",
  "IwOMDLAw4B8AAeoL1ssAD1BCCUMDgdA8BjXNn1", "GADAGADAwDhgNKA0YAYJMBQwO8A8Bi4On1", "YAYBgBgwHGB6qmAYSwKGBwA8BiXMn1", "BuebhzAwSzBiYGGBwA8Bh5xpU",
  "NTTo7DLBFgRwA8BhYrpT", "bR0ZYEVssAD/BoMBwA8BhVooy", "DVYBWAWwwAPCBmAxaw8Bg0olx", "GJplgWGMVBgGDiAABh6RpV",
  "BuJlgWGMVBgGDiAABh4vpU", "BphoehrYYAHnA2DFgAACOOgMDiAABhUjlz", "1WAVgLYCMAAekDWDiAABhWIoy", "YvAODjiowHBMCCAABi5QqV",
  "28A4OOKjAcUCCAABiYvp1", "3+A/gEcALAlAABLGS2QwASxjgUCCAABh4opU", "mBiHGBigGBglgIKgjwBABjYLqV", "aEHKAoKFLAKgjwBABi5OoU"]

private def bank54 : Array String := #[
  "KSVAQwHDAaAAAFMRgCgPDQAKDxiYwpV", "BqpYFgwxSngAAUIYMDQAKDxh4vp0", "lPAAApMpvhsAAUksCwYYpTwAAKMMGBYAAKDxh5Rp1", "NVfAYAAoiWBYMMVLBgKDxhZxpU",
  "GqwCsBbATAAABJQVsBgAkoNYKDxhZIoz", "auAuBeBYOLcKDxhVooy", "Bt4F4HYEtgYAIhAhCqDxhSDkR", "IMAMgwA7sN8AAeGAvWywAPDAbDlB8JAiCwBj3Nn1",
  "GAwANgMADAMAO9BgPGA7lgUHw0AUUBjYOn1", "DYNgeDeDWwwAPHARgGB4Jg1QfDQCwBi2Jl1", "eHhkhyGthgAeSAmGmEhYKD4SAABiUjl1", "BsLAHCwBsaYGJgcZgMD4SAABh5xpU",
  "bDgHDgGsCLARsGSAABg4upT", "3POsCMAAeeAsMNgSAABg2Ioy", "C4Eg2A2AWBYEcMSTKgAABiZnqV", "BwYsANiwAwsA5wAB6YCmBOAACSO5gcSS4OAABiaMp1",
  "DaGOANjgDDgOcAAeqArBOAACWOwES4OAABh2Hp0", "bDgHDgGAAHrgKwMMNgOAABg0omT", "yIPYNgWCzOIjQZQAESBi4npV", "DRC4CbADJsANbDAA9sBGAYLCYOFACwBhWJl0",
  "hwAyHAD+C+CU8AACkrgZoHACwBh4up1", "NzzPgPg4VDgHACwBhYopU", "IOAODgDzWCWCU8AACkyngAAUx2DFAACwBhZRp1", "2DgDg4A81glgVJdgywBg5xpU",
  "CYDJgNjANQ8otlgAfKAsRgedbgBYABhXLqV", "GsYBsYBgAAJiCthgAfOAmCpgOB2AYHYABg4Jl0", "JCQvAvAfQYAApNIAA+kBsBGAAABhWDqV", "BOmAAArYMqT4AAFbBVgFYB9BgACiNIAAJaDs2AAABhWHqV",
  "4OD6DAAFMUwKQAAS8HcwFXUAAABhYMqV", "CijX0GAAKENIAA+8BWCkAAEggVdg1UAAABg3sqV", "aAABIYF8BgACjCygAB+ICsHKww2AAUomU", "3POsBYAAAJFA6Kww2AAZIoz"]

private def bank55 : Array String := #[
  "1NO4HA4XMeBQBg1ooy", "3cDcAuAODHC4VQBg2EkR", "BkTgBxOAGcHNbLAA/kBMOg7DPSAABh6Lp1", "0cDHAwAA/sBGAYBwJgcDPSAABh4pmU",
  "RIcA4cA6wFgAAAKSww2AoYSAABh4opV", "GqnBnBrYYAH/gIwcDAtgYAIkJwTBwYSAABhZpl0", "GqGoa2GAB4EAmBBgtgYAIsKhYESAABg5Jlz", "FwwH2B2G+AAPBgF62WAB4MAigRil+kDoABj3Nn1",
  "BGAxgwMA73GA4wMYOWAxS/SAABi4On1", "GgAAJ4wcAcHAHWBGAAPDgFhhsBS/SAABiWIo0", "BjANjAMAAApKh0a2GAB4kAmFmC2BgAiYJcB2CiiiyAABi0jl1", "BNhfAMAAVnawIwAB4sAsMNgKKWSAABiWIo1",
  "GgAAJ0MOAcOAdYCwasMNgKWSAABh5opU", "BvLFAcUB3A4ZjwWSAABhVopT", "bGABpxgAcZLZhgAnK2AYAJywwBsMAa2GAB5EAmBgtgYAI2CDgHYAYBuCGeAABiWJl1", "GqgU0AdNAHJgCGeAABh5OoU",
  "aqBWgHWgHJgGeAABhYunz", "C7DADjJbMMAEyFbAMAEyHOFsMADy4BMDBbAwARCBBwDsAMAxLD3gABiWJl1", "DYoDIIkwLD3gABh3uoU", "hgOggABSUSoBgUJg9YeAABh4vqV",
  "BqqoBBEmBYeAABhYun0", "ayrBGWAACYgxktmGACYgsMNgeAABg4opT", "McoGsFHAHRwBrBOT4eAAJyobAhigmeAABi5Qp1", "CaO1gLBGWAACagxktmGACagsMNgGKKeAABiZopV",
  "GgAAJ41gAAAJuCtgGACbgsMNgKKeAABh3oo0", "BpLcDhGWAACcgxktmGACcg5jwKeAABhYIpT", "BeBeA+ZgACcxBFg5bQAABh4jp1", "BWAVgHzMAATRII1wygAABh4np1",
  "HzMAATxIIVA3UBVwXAAABh4wp1", "NfMwABMhWBEWBXYNXJAAABhYvp1", "NjJ8PAAE2GMsAAE2GsBYIywAATGBjJbMMAExgWGGwJAAABg4opU", "GvgYAAnQ0tYCwFCrYBgAmUCww2AAZIoz"]

private def bank56 : Array String := #[
  "Jy+BgACfCAAAnw3A4AAAJnArYBgAmcDmPBoBebQ2BHjxlZoo1", "BoAACaMZPh4AAmIMZYAAJiDcDhGWAACaQMZLZhgAmkDmKBebQ2BHjxlUGpU", "DdXwMAATMExbgcFhcx4BebQ2BHjxk1ooz", "Bu4G4BcAcAAAIigK2BgAiKA44AAAj2A+bQ2BHjxkYkkS",
  "3oOgNAUBwVKPQXQ2BHjxjVkkR", "BoAAe/AK2GAB78AtgQ2BHjxi3tnQ", "2CBXghHjxh2rnP", "BGBxgZYGHALgeFekFBywBi6Op1",
  "GxgcYGHALgeFekFBywBi4Nn0", "DSwMsDFwDjikFBywBiWmnT", "C7BgOMDjA6WBz0hIwW8Bj3Ip1", "DAYMBxgeswGYCwQAACaM56Q0CwBi5tnV",
  "aGBhgcwbYGwOE54wACeN6Q0CwBiXNn0", "NDAwwOYNsDYHCJaQ0CwBh3tnT", "DfD8OcAYDC40CwBhYsoS", "NEOoDBiI0CwBhXMoR",
  "NKgCoCYJgQMCwBg1pmQ", "8PwywOCwM7AwTTzgABiaQp1", "3wywOCwM7AwTTzgABiYupU", "DbYC2ACwCoYDTzgABh4roT",
  "DGxrBhgUwTDhg2DgABi4sp1", "asGsHGAYRgMIwDBg2DgABiYwpU", "UYB0YBkwBgTAVgcwFgoJmgogABjZRp1", "G0YB0YBkwBgTAVgcwFgJmgogABi5xpU",
  "SpgAAUxcOYGIwpwAAmwzBiYGGGaDgABiYOqV", "BpMATAMwErAwAmaDgABiYroU", "FJlPAAAow55uGMFYWOGaDgABiYsp1", "arS55uGMFYWGaDgABh4spU",
  "BrhuHMDBizBiYGaDgABhZQoz", "BtHR2GWCLAjgABg4Loy", "aWAWA2BQYDgABg1ooR", "a7AOwAYHi1gAUolw"]

private def bank57 : Array String := #[
  "DoOgysCsAYFCkDyVgYAUBi0jl1", "2DYBgmAwmAAAIIzgb5Kw9IABi3pl1", "eHgYbYMWAAAQxqAYFfJWEgABiXJl1", "0mAJgGYBgwqBgJWEgABh5Qo0",
  "NGAqAKgJgUJgWwYAIMKBgWEgABhYJmT", "aWAWA2BjFUgABg4Goy", "GuwDsAGBWEgABg2IoR", "vAvADgOOKjAUECAABh6Rp1",
  "NvAvADgOOKUECAABh4GpU", "NFwAXAIwIwAAjjFbIwARxjgECAABhYIoz", "FYFYAwKChkDlnEwAABi4jp1", "BGFJvvAAKWQDkwMMTBoJgTpGXgAArLh+EwAABi5RqV",
  "DZgYYmDQTAVcMEwAABiYup1", "0mAJgGYAwMIAABMhgYBxQwAABh5wo1", "NLALAbAYYoywAATYYMBQwAABhYwpU", "0sAsBsBhipYMAwAABg5Qoz",
  "GuwDsAGAAACKgrYGACKg1gAYooS", "GvgPgDA4twAVooR", "DUwEwLBbBgAgcCcKASDkQ", "OPj7AzsAwVgOJDBkDAKDxj4wpV",
  "2eA54DiwPCwMDBkDAKDxjYtp0", "SngAAUkWAxYDY6YHAw4cMsDAKDxjZRp1", "1UWAxYDY6YHAw4MsDAKDxi5xpU", "1jY0wMTA4zAYsDAKDxiZQoz",
  "NzWBFgI2DDAKDxh4Ooy", "DawKwOwGGGwDAKDxh2IoR", "BcCQsLDwI4RjybADRzxjaSp1", "1cCQsLDwI4TybADRzxjZGp0",
  "Bd2GfAIwHHB4CnhgYaKDxj2mnV", "GGANhgDtMDWAwzDeC2U8MBAKDxjXtnV", "BrgLAYsBpgJgSgABFh1zA48MBAKDxi5spU", "BtA4GOBrAsEoAARodgIMBAKDxiWHpT"]

private def bank58 : Array String := #[
  "BtYFYHYDDDYDgABg0omS", "TAMHgGYAYZgBzBjAsE4KNAwCwBiaLp1", "2wMBANgDDYAzBwqNAwCwBh2rp0", "NELgsOwxgGCwmDgwCwBhWJlz",
  "DPP4L4ITjwAAnK4GOBQCwBh6Rp1", "G5/BfBGWAACaK4GOBQCwBh4OpU", "DT4A+AbgONQ4BQCwBhYIoz", "FgMWA2OpgUDBwxQAABh4jp1",
  "BrGxpgSYAAACaIAACbDmAw5oACwBh5wo1", "G55rBLBGWAACeMZYAAJ0OwZoACwBhYwpU", "NzzWCWAl5dgywBg5Qoz", "BJTwAAKBAkMAYTAGEwBmGMEJYAAScEYKgyXNIAABi4LpV",
  "aAABKQWNjmAAABNGYGAwKXNIAABiZJl0", "FJjJgAApIAAErBzzsAAAE8bDBgpfQAABh6Jl1", "GqgAAS0HPOwAAATIbDBgpfQAABh4pl0", "/AgsAwsA/g44PAMCkAGABiWmnV",
  "PAcEMA0MA2YD2CYNYLYwLQAABh3tnV", "bISCYCYFhqLQAABhWDp0", "Ck8AACjwMp4AAFHgYzlwAAUeBPAPAGCcAAIzA7KgAABhWHp0", "zWA9YDAAAkcDhgAAAmYJgOB2AYHovgAABh3Jl1",
  "1wcEwEwJwAAjcCrqvgAABhXsp0", "ooAAAKS54YABSVgWCcAAI5AgAAFMdgAAAKEPgAABg6Mp1", "DaKFVgWCcAAI7AkuwMvgAABg3Mp0", "BoAAI9A1gVgdgWKww2AAUomT",
  "G1gVgdgAAAj8DEKww2AAYooS", "BtwXB8AILmPAAVooR", "b+B+A8GOCIKAWEkQ", "ChgBqGAHDAfwfBYdhngKOSIrlDRQBk2mnV",
  "CQwA5DADwYA0wMw7sw7ZRyRFcYBQBkXtnV", "DWCwMsD2DGB4JhyRFcYBQBj5rpU", "DcODODMJCyRFcYBQBjWrpT", "FDgY4GsCLBsBElJccYBQBj4np1"]

private def bank59 : Array String := #[
  "asAAACaLwbwYwcDAtgwAQoTgmDjxzkgABiZJl0", "NSsCsDsDVhhsBzkgABh4Ioz", "NEMQzAgwWwYAICCoWBDkgABhYply", "LhgPsDsOwwKEE00oGABjWrn1",
  "NsPsDRgEYCw7DPAE00oGABi2mnU", "WDAaYGYd28E54YABSYQTTUgABi3Nn1", "2wYDTAzDu3glYTTUgABiXtnU", "HYH8HYGjAIwHHB4DglgoGABi2mnV",
  "BAwBqQHAwB0YB0gbYFOCWEveABjXNn1", "CYJgSgNUDUVRwSwkeABi2snV", "MA1QMDANGA0wNqDbApwSwl4ABi3tnV", "YDBgNYNc8GAAVRIeCc8GAAVIZw9WEgABi4tn1",
  "MB6DAaYGsCurwTLOCWEgABiWrnV", "DQAAJODWBWB2BysMNgCWEgABh5Io0", "0AACUg1gVgdgMMNgWEgABhWIoT", "bYtwXB8GY8EgABg1ooy",
  "ZxCOAAEpAAAlLhuHYWAAAQaBcBgYkoJ3EAABjVpmV", "Dc4hFbMYAJIrYDABJFw3DsLBbBgAg8C4DAwoJ3EAABi2Jl0", "FBWBWAMBBGpUk/iAABj5DqV", "wfAfAGBEuNcUk/iAABjZQqV",
  "GpgJgWBBGqknEAABiYDpU", "Ng4MDBwYYqHFBe4AAuBj5GqV", "aeAeAMBBCqgvEAABiYHpU", "0B4sFOAdOAawSnCPgABSdglOEfAACmLig+EAABi4vp1",
  "aqAQRKkqg+EAABiYPpU", "JThHwAApMpwi5/4ABSVgRFglOEfAACmOwSnCPgABRhUEEAABh6Rp1", "NVWBEWAl2ClUEEAABh4OpU", "NrArA7AhHAACUgwitmMAEpBYYbAEEAABhYIoz",
  "G1gVgdgWKtgMAErBYYbAEAABg4ooS", "BKbguD4IRwAAloMIrZjABLQcx4JAwAABhZoo1", "GgAASRrArA7AAAAl4K2AwAS8FhhsBQwAABhZIoU", "aAABLG4Lg+CEcAAJBAwitmMAEggcwwAABg0Goz"]

private def bank60 : Array String := #[
  "BpLcFwfAMLmPAOtKDOBjVooS", "38D8B4AAAgeArYMAEDwHHAAAIHwCOtKDOBjYEkR", "aCACBIIgqUIQKOtKDOBjVkkQ", "NYY9gW4NKDOBiXGmv",
  "BuZoKDOBh1Gmu", "DZCQjOBhVCjN", "CYBiYB3BsYBsYBmDC4CQKSKBYABiUml1", "GjAMBYHMC2AdsGYSKBYABh5vpU",
  "GmBgcHYLwHMKBYABhXmpT", "Bq8BrwGkCwPBYABg3Mny", "zAbMBrIBrIBmDhnwKSGBoABiXJmV", "BtWAdWAaMBzBMSGBoABh5vpU",
  "BtcB1wHYWGBoABhXrpT", "BvYHYHFoABg3Nny", "CweAMHgDmQABJhMMeAzgtoNOBIABh6Mp1", "DbB4AweAOZAAEqEwx4DOBoNOBIABh2Gp0",
  "Gx4Bx4BjAcGLgOBIABhXJmT", "EDAHAwBrIB1gMMdgSGOEgABiWIoV", "bBgHBgGGBsXBZnwGOEgABh1oo0", "GYDZgNaA6EAASUEwhQwAApLhNB4wQAABh4MqV",
  "2ETAACiKoAAEnBGAwcMeAwQAABhXJmU", "0wMAAAJCCAABKQWU4JgQAABg5Onz", "GsMGLYqhYAXLny", "G7gGBwOHwGDEAYEkR",
  "BvQMKFAQMYASDkQ", "BboBgDgGYWsHIwHIzwREAsBj6Mp1", "BtugGAOAZhawdIzwREAsBj2Dp0", "DXoBMAYAWAMYIoDKBigzwREAsBjXJmT",
  "MbHmBMBYHMCqAZQJRIwz/CIgFjxlXJmV", "bnnsFgcHYKGwoAABBhQwz/CIgFjxk0ol0", "xhgHhgHbhmga4HihYYwz/COgDsBlXKn1", "ELAHCwBgAAJkOLgfAcC4GsMAAAFETGGf4REAsBk6EkV"]

private def bank61 : Array String := #[
  "bDgHDgGAAAmwo0AQKDQZmpgmDwABiVkkU", "BrWAdweFhSzAmDwABh5Qoz", "DW4D0BDizwABg4Ioy", "00BhhcDwABgzmoR",
  "BqAeuAZqAfDQaCg0CeZkHJSZHgABi4kkV", "bgwBmYBjA4DBZhvAbgAAELBxSZHgABiZJl0", "NodA1D4q6ZHgABh4Ioz", "02AzCgwtigAAIeCngABg0oly",
  "LYAy2AMjAMKA2HCuwwO7FgAW8BiZoqV", "BpGAZGAdGAdhWGZ8FgAW8Bh1op0", "bRgHRgH8FWFgIW8BhVkkT", "8CiAMxgDMYA6mAOaCaAAABOeONPACCwBiSDkV",
  "NSQDKwDKwDPAvACCwBh3Nn0", "oBwYBwYB2UGcHKGdoIACwBh3uqV", "NSgO7AAAlwq5YIACwBhXMn0", "BpwHAMBgyuAAAQeBywBg2Jlz",
  "MBlIBlIBxIBmAcBlBNA4YBIABh3MqV", "BsSAcSAYwDAUDhQYBIABhXJmU", "DTgOAYDBHAAAIVA5IABg3plz", "BhdgAASkH8DzAwAAE5KDmHFcAA8BiXGn1",
  "3w/DGD8DGAAABNh8KFcAA8Bh3JmU", "UkxgDMYA7GAOOBhgmA9H0AA8BiVkkV", "EYBkYB0YB7MQABMhWCwAAAKIvBgYGo0AA8Bh6Lp1", "BpMBkwHTAcxAAE2Fw41kEGD0AA8BhXrp0",
  "BwMcDTTAAAkMCkBwPAoIBYABh3Mn1", "zzsAACRQOgAAJ8KhYoYSAABh3Nn1", "BGRgAArOjAqMAAACbglAlCmgAABhXJmV", "NOA4BgAAATMEYAAAE5BMCVwAACA4DmgAABg5pl0",
  "1QUDBRTCxWKAAAgSAoAUolz", "a0KYMMLgAAAjUCAYmoS", "axmNBcKAXmoR", "BpgeCgAG6gNQAWijQ"]

private def bank62 : Array String := #[
  "GmGQSeABg2snP", "zAc0BzQGIeFIAA+TBwk94Qhm0AsBkWIqV", "BvgtAa0BgAB6JgYOGPB4Qhm0AsBj4JmU", "DVIDUgPhDCwQhm0AsBjXLnz",
  "BhrAMgGMgHyB1wdWgUnMQAsBj5rqV", "BtwekB6QGYMLgJBIUnMQAsBj0ml0", "DdXwMAATxAAD6EYDAwcMeAUnMQAsBjYpmT", "Cg0D8PChAACZDSAAP4TCNMAAE5cJQTiEMQAsBkYsqV",
  "Bx4eFCAAE2GkAAeIJhGmAACaLhTpgAAKzK5CEMQAsBkYsqV", "DYyMAAFZ8PCZAACdDOAAPMEwjPAABPFwlVJCEMQAsBj6Mp1", "2MsAAEyEAABMhAAAT4XwMAAT4QAA9QRgMDBwx4JCEMQAsBjZpmU", "bGWAACbCyiKAAHuCYMMUJICEMQAsBi3pmT",
  "DdwNwDA4HD4DDiMQAsBh4kkS", "3oOgYUKAgYIsBgyDkR", "WAwBwDBwDWwwAP0EwBgNi0DwAAEZS7DPAABiaJl1", "NWAwBwDBwDWwwAP8EwBgNjAAARRS7DPAABiUol0",
  "UQgQgJA4AAAFJWwBgApPDDQODPAABh6Sp1", "BtEIEICQOCvDDQODPAABh5Lp0", "BkBkAOAfAAHlAvWywAPKBkQGJSweDoABi3Nn1", "fAfAuCw1WA1YDMLFLB4ADxiYOn1",
  "DcDcAAAApji4C4HwHBnGqWCQBQBiWEkV", "DoOgAAAKEKNA0AQKGoQqpYPAABh1kkV", "auAuBcHh4MsxYPAABhZxpU", "NaBoNAQELPAABg4opT",
  "DTQDQGGFwPAABgzmoy", "YwOAw4DSYNgcFTxhoABjZIqV", "sNDgMOA0zA5g2CRTxhoABi4Op1", "DTDMOYJhTxhoABiYvpU",
  "DTDMOYJjxhoABh4uoT", "DDhwHAYcBkTAxsDimBhoABi5oqV", "NnAAAmiYZhzBMaGBhoABiaPp1", "DZwAAJ4sbHYWGBhoABh5Pp0"]

private def bank63 : Array String := #[
  "BpK+AAPBAXrZYAHggJ4FoABg3Nnz", "DAwTgJQAASMHQRnngABi4mpV", "BgMbHMwHbaCMHgABiYwpV", "bxx+BOAACTgiMHgABh3mp0",
  "ZlB8C4C4BwBQGFAecJprgAABh5kkV", "DgFgMWA1g0MAAAAoimBooHgABh6Pp1", "GqA4GOBuAwarAoHgABhXop0", "buB7gYwTHgABg4Onz",
  "GhQQABOc803AxgWBwwQAABh4wqV", "NHAxwMYJgwQAABhYuoU", "BAwBwMAboGAAAUnwDA4wOlNAsCwBiYmpV", "BjAGYwBzYBmAGAYAAeuAmGsKC2BgAj0CQpoDgABh0omV",
  "PDwJAyQPHAMBMBQQwAABh4wpV", "NAAAToVsAMAFUVRgmFFAAABhYuoV", "DWUAABPhAAAT0HcD3AxgmFAAABg5un0", "GiL4vQfQZhYAZOnz",
  "awwuBEKAYGoy", "MbHUFYHWB0gAD4wEwYiLOCgC3jxjXMqV", "GlQBUBMAIGCBgAB8oDMBgi2BgAiWAuCgC3jxi1pmU", "LALAeDoPoOwotlgAfOA02BJwEAHjxi1oqV",
  "DbwLwGwOwOwFsMAD6QGYFYAAETwFwEAHjxiUol0", "F4F4DYHYHYAYFIAA+sBjBzOAgADxi2IqV", "yDIHg+D4BgsNmDOAgADxiVoqV", "DR4AeAYTATALAlsAYAKY6uAgADxhyDkU",
  "4ZIB5IBzQAAkIKwJWSgVgBQBiaRp1", "BtYFwXBcAAAfmAtgVwGwwtgYAIsgKgVgBQBiUomU", "rArAlTAAApNwdwawUgAD9QFhjsBzOFgBQBi2IqV", "XBcEqYAAFEdD0NweDcz4DOFgBQBiVoqV",
  "DZTwAAKY6/AuAuA8BwZwyuFgBQBh2EkU", "XBoaGg4PBaB5nwGUCEAABiVoqV", "G/AuAuA8BwKrYAwAURzlUCEAABh5EkU", "SngAAUkAAApIQNA0EgoAAAFMVsAYAKYoQAAAUEFwEAABhaEkV"]

private def bank64 : Array String := #[
  "GyngAAURVCBoGgkFAlQgxTDDfYhMNFApl1kkU", "BoAAEhgXwYAAkMCYMMLgAAASTATDfYhMNFAplZGoz", "NKFYzGgVBTfYhMNFApk3moy", "BpgtgYAI2gNoKAAb9ANRYhMNFApj2ijR",
  "DQAA8SAVsMADxIBrgYhMNFApi3tnQ", "NFgW0MtFAph2rnP", "D4PgnwHwBwDgzDGODQABiVoqV", "aMA4A4FweGGODQABh4EkU",
  "BomACYBMAwTFODQABhZQoz", "0WAFgLAwsrQABg4Doy", "DSwCwJg4YzQABg0GoR", "BhmGsHhwZwZhoaFRYzQcA8Bi2sqV",
  "DVg1g3B4NYODBIzQcA8BiXJmU", "DQwMMDZgOEwCwLDQcA8Bh5Qoz", "0YNsAhYDg4cA8BhYOoy", "7gO4C8CcAsDwmCa7AAPUFRxYsWABi2qnV",
  "BhmGOA8GOBeBmG2FKOLDgABiXtnV", "N8HYB2AFgCwGGJQAAjwuLDgABh5opU", "aIPgPgDgHBmSgABEQbDgABhUDpT", "GngDgDgXB4MuTgABg4EkS",
  "CMBowHOA6B2BwV5wCw8BiaOp1", "ajAaMBzgWBwV5wCw8BiWsn0", "3uA7gLwPCYJrsAA8YFwCw8Bh2qnT", "GAYGAdsBtgZYCwU54wPA8Bi3Hp1",
  "bbAdsBiwDoGMEwV4wPA8BiXNn0", "NtgO2AxYCIMYJgowPA8Bh3tnT", "Xgd4GOAAAAnJg54wACZDYV4wDw8BiaNn1", "C2A7YDFgAAAE0dGAAABNhmCnPGAA8BiZtnV",
  "DbwO8DHAAAATxMHPGAATobCvGAA8Bh2sn0", "Bt4HeBjgEphy2FGAA8BhWsnT", "FgFgJgOwDsAMFSeAAEnBpRIwAABh6Lp1", "BpwHAsD4D4BhVIwAABhVop0"]

private def bank65 : Array String := #[
  "DVgWAAACVgzBMAwMZqKgEAsBiUmlz", "18B8AcA4NFzAAAReBEAsBhYooS", "DYgiAoFBEiFEAsBhVooR", "NKAoNAQSsBg1kkQ",
  "C8AvADgDgXAUBQYpoNAABh4EkV", "aJgAmATAMAwVoNAABhZxpU", "NFgBYCwMDCtAABg4jpT", "DSwCwJg44hHAAPFAdAABg4Goy",
  "/gMw7uYOnAjCMRo8wA0Bi5RqV", "0wjA4wNsAh4FgtAwA0Bh4jpU", "GuAwWDwbwawGBgtgwAQ4YwA0BhVpmT", "TA2DAsDLA2wMYGg0nLBQCwBiVjp1",
  "FgDAmBsDbA0wNGAYAAAE0QAAgYM5YCAABh5pl1", "DXAYLB4N4NYDAwWwDABPFbBgAgoNYCAABhVpmU", "1wGCweDeDWAwMCUAAIODCAABg2Jlz", "BYBYCg7AOwAsAww5pAAABh2IqV",
  "DsA7ACwGrYAYAKywx5pAAABh4IqV", "HAcGvgPgDgK5hpAAABhVoqV", "NAAATIRwBwLg0NDJAAABg4EkU", "DXYB2AGCwsJlgAAJSCAZQoz",
  "GvgPgGHHFWKAYIoy", "CwAsBYGBhKEYKiwgABi6Rp1", "GiwAsBYGBhKEYKiwgABi4DpU", "DSwCwJg44hHAAPlAYRwAAliKiwgABiYGoz",
  "FYDFYA0wEwAwOoDqAjAGBFsGACCwLiggUC3jxj1pmV", "jAGAYBgFAbAbADA2cUEAgHjxjUol1", "BhMAQBBGBGBLYAYAKzriggEADxiyDkV", "DwPDw8AAAJcI4A4FwZriggsBQBi2EkV",
  "kAgICAAAEhBKAoNDUVcUEAgABiVkkV", "NdgHYAYLCwlCUEAgABh4wpU", "DXYB2AGCwsKiEAgABhZQoz", "nL4D4BhxxUZYAAJiCYIjwgABi6QpV"]

private def bank66 : Array String := #[
  "CaLsA7ADBYWFsAAAmYLiggAWApi5wo1", "GgAAJ4vgPgGHHFRlgAAmoKggAWApiYIpU", "BpK+A+AYccU4ogAWAph4Ioz", "GzBMAwMMRhgAH+gPi2AphYmoS",
  "G2FgYZiWAphUGoR", "0wMAAA8CAVsGACAoCKC2AphRijQ", "CMMAA8GAXwwADwYBggAHgwC2GAAeDAOMI63hABiVGoR", "BJgHIchmBIHJMTnjiAgABi5wo1",
  "Gy4By4B7A4OFgwcFHjiAgABiZRp0", "BvYHYDYDDDiAgABh2IpT", "wSQDi4A9gWCiwoOAwIkIUQ8EABjZOp1", "NrAKCYJgGBicBIBCiAgABiUmmU",
  "YMYMAAApJgcGcHYMMKFCjgQ0AwBi4pl1", "KwKwAAAEyEoJgmAYGJwNUcCAgABiUmmV", "1jsDsBsAAABNh1YYcCAgABh5opU", "bnwfA8FLmCAgABhVopT",
  "Btg8DwHA4ZxggABg4EkS", "VgSEgMAqAYwJoGDDmDaABQBi6Nn1", "BeB3gawbsBFgcHBhzaABQBi5uqV", "2sCsDsDsBsBhhzaABQBiWIp0",
  "+APgLDVzwYABXEOA44V5TaABQBjZoqV", "BeB3gawErngwACpDsFhpwGHChTaABQBi5rqV", "rArAMOwOwGwAAACmOsMWDaABQBiaIp1", "DbguBj4PgeAlzDaABQBh1op0",
  "IgIgHAcGQOE6D+AARKBUMIArgwBjWqnV", "PAPAHAHAMDDYNWBjFDeAAwBiXtnV", "BUCsCsDsDsBsBhhNOYwAABiWIp1", "nTAAAVnSgmCYBgYUAAAChCqoYwAABh0mmV",
  "2wsAAAJSC8DwHAyuGcYYwAABhZkkU", "bxwAABKwZCQUKEIQwAABg2EkT", "GzBMAwYwAACMQOi4AYmoS", "bYWBgmTCoAUGoR"]

private def bank67 : Array String := #[
  "BpgYAAB7cAgAG24A1wugQBhWCjQ", "CGAYgUBgYWFhbCLYMAEJUFFUMCx2ABj0ol1", "DZgmAwLAsGFUMCx2ABjZupU", "JGAGcYAYMBgwHYYGiWLAYwfrD0EWPywBk4moV",
  "BYYGYGFhYawi2DABAhKD1h+Cx2ABj0ol1", "FIAACmMwTBpgWBYMesMCx2ABjZupV", "NJagqA0CosMCx2ABi2sn0", "NsLBg4OMMCx2ABiXMpT",
  "CYJgfJrpwAE5fJrlsnwATksCwYVRTwB2ABjaOpV", "DZgmAAABNFbAMAE0SwLBixTwB2ABi5tn1", "DbCwfJrpwAE8Xya5bJ8AE8Tg4xTwB2ABiZupU", "DbCwJTg4zwB2ABh2rnz",
  "BvwfB4eE12AAfPAJ2ABhWqnS", "BgYoA3C1gDtYA8phiIEaeQLIABjSDkV", "GgYBlwGXAYEAxDgaeQLIABi3rpU", "GA7NAzQOU3PWzNgApJhkUAhSQLIABi2Ip1",
  "DQYDNAzQNUwyKBSQLIABiVopU", "GjAMCoGAABAYEcCQLIABh3JmT", "DRgGBUDFsGACBQJwLIABhXply", "Fg1gyGGIYMisDk8QKASBi6Sp1",
  "1YNYMhhiGDIk8QKASBi5Gp0", "NPgM+A3DETxB4ABh3npT", "NAzQNAwPM+DpoDKCR5B4ABiaSp1", "00DNA0DA8z4OKCR5B4ABiZGp0",
  "hgOGAwYDz4YRDDbA3DUkMaGCwBjYmoV", "ooAAAKImBgAABLhsNYRbBgAhMCoKSCB4ABiUol1", "bLAcsB6pgAAAJsNSCB4ABh5vpU", "bOBzgawUtCB4ABhXrpT",
  "aMAwKLMBgx4ABg3Nny", "GA7iQDiQDmQABKSLkTQR/BIABi3Ip1", "NuDPAzwNkBiOAR/BIABiXrpU", "LgMuA2QGIcDwiiBIABi3spV"]

private def bank68 : Array String := #[
  "GgwGMAwTAqBi2DABAEBHAEUQJeABi3pl0", "YDkgOSA5kAASYZTc9bM2ACmMpuetmbABSWgkTQRwJeABi5Op1", "GyQHJAcnrYbABKhVJWgkQRwJeABiZvpU", "DsA2A7AVgdYGAAAUmYGwJbBgAgOAuCCAeHjxjUol1",
  "BMAwTAYYLALAhg1wQQDwDxiyDkV", "E2Ac2AabEyAAJGDYbQXGOCeAjw8BjXMp1", "PwPg/AYeA4Pg1jhVwTwEeABi4EkV", "IAQAgQiMAAKzuSCgEGEauCCAeABiVkkV",
  "BowDAAABKQaVzzAAJZAzAYMCCAeABh5Nn0", "BpQFAAABKwQAAJbA1BUCAeABhWsnT", "DTAw0VzzAAJdA2DGeABg2rny", "BnAZ4GeB8TBsFeUVxB4ABjXnp1",
  "GyBgYOeYABJEAACSNg4MaCAABBkBUVxB4ABi0jmU", "BYPDwY44RixTRB4ABi5IqV", "BowDAtgDABRFXERTRB4ABiXHpU", "aAxoDVAAAAKTDgaL47B4ABjXMpV",
  "FgZYHrCYEpufmAAURrRQ7B4ABi6Pp1", "GnBnB4sEpufmAAUxpQ7B4ABiXsp0", "EpufmAAUmU3PWzNgApKYEpufmAAUIakEQ/B4ABjYPp1", "GbKbn5gAFEZTc9bM2ACiKwSm5+YABRhqwQ/B4ABi6Pp1",
  "bqtgDABTFMCloQ/B4ABiYOpU", "BKcIuf+AAUmU3PzAAKTKbn5gAFCGU3PWzNgAoQrBKbn5gAFOGlPB4ABh6Pp1", "GwiYAAURVZVgEWlPB4ABh3LpU", "NGAYHPMAAlYLnrYbABKwZgMGPB4ABhXNnz",
  "0YBg0VbAYAJaDMBgx4ABg3tnS", "BgYAAASlzzAAJeC562GwAS8FzzAAJNgNgxkh4AABhZtn1", "GjAMAAAEkQAAJBArYDABIIEAACToDMBgwp4AABhZNnU", "BpgYAAASxc8wACQwLnrYbABIYFzzAAJPgNgx4AABg2jnz",
  "BpgYEpQsILYMYAWrnS", "0wMAAA8xAEAAIdgK2DABDsBAANGIAYAAIMQCAYCjR", "awwAAHmYA+goABozADMwKAVijQ", "a4OEagKAXKmv"]

private def bank69 : Array String := #[
  "NooldwIuBjVGmu", "BvHBA5AKIuBhzllN", "sBiwG2AbAcWAYeFoHGAjuaNjABkaPp1", "aLAYsBtgGwHFgGHhGAjuaNjABkXmp0",
  "a7AOwBYEwMDhgjuaNjABj3Gnz", "fAfAOA2A5iAAJzYYUIIEdQNjABj6Gp1", "DXwHwDgmIAAmjYYUIIEdQNjABj3mp0", "DVwFwJg1uA4BgsEdQNjABjVCjT",
  "DR4DODMMuCEdQNjABjYroS", "DSQNhNCdQNjABi3LoR", "GqHITBUGgNjABh2plw", "GsCFDENjABh2DnP",
  "0wsJDCDABg0jmO", "dgNYOiCgNQsOEckHTIBgBjYrp1", "DSwBgxgwwFgOBiQdOgABiYDpU", "DRQMUDYdOgABh3joz",
  "BgxOkWvdCX+AAriwxWCDA44EIIFgBjZyqV", "BsYAwDBTgQmgABiYHpU", "wMMDjATAAAAKSYRk+HgACeIqSAmgABi6QpV", "BoYGGBxgJgUjJ8PgACiJgAAAmQuSAmgABiZvo1",
  "GjBjBzAsGrEZPh4AAmwyAmgABh5wpU", "aMGMHMCwMUomgABhXnoz", "aYGFMAYAmgABhXuoS", "aYGFMAYGgABg4Onx",
  "YpHAAEZmDLA2BGEMMRzxoABjYrqV", "Bs4P4ABFGYOYMsDYEYRwRzxoABi6Qp1", "2wsIsCMARzxoABiZOo0", "BRAAApNJ4AAFJ44jgmBQxTxoABi5Oo1",
  "NVsLCLAjAEFTxoABi5voU", "DeOI4JgFTxoABiZPoT", "DsA2A7AFgNgFgDAAAOKBYcMk8KggAsBjUml1", "XAOBcCYDgmAYFsAMAFZ2yTwqaAABi1CjV"]

private def bank70 : Array String := #[
  "bGAAETBg+UfAAE8TAwpgDA85odWBgBj5Oo0", "2MAAIqCSmBhTAGA5odWBgBjYOnz", "DYwAAi4LDFYDBodWBgBi3Noy", "2RXBwyYLAdWBgBiXtnR",
  "G5lwYWBgBhXNnw", "BtFCWBgBg2mnP", "1bGAB1QNQpgBgzjmu", "SC2A7YD2C2CjwjDqkSFABjaSp1",
  "DXQGNYD1gNgoJDDqkSFABjWIo0", "wzDODsDsC8DFLCnESFABj2Io1", "FBQ1YFg5AzkDwcMUsKkSFABjVEkV", "3YOwOwBg+AYGNcsKkSFABi5mpU",
  "b4fB8BgEBhiKkSFABiVGpT", "DTCYJgBAOAEDwskSFABh1CjS", "GzAoDAUDFQSFABhWpmR", "awYQwUwSFABhXtnQ",
  "3GIwlABg2mnP", "NpxVABg2Hmu", "HDCKAMigDmC4GKQwRD0OKABkYwp1", "NOAPAMPAMmArAsIwRD0OKABj4PpU",
  "mBDgHDgHGAWAYVggiIIOKABkZPo1", "1iM3wa6+AAojCgHMBwMQgiIIOKABj4Lp0", "YRm+DXXwAFJjN8GuvgAKYxQHFAcwHAxOGCIIOKABj4wp1", "aqSxQHFAcwHAxGCIIOKABjZvo0",
  "BthYUwFgCIIOKABi5OoT", "BsDYGwNgDAGBy2cADhBWxgAcILBQY4IYIWuQsBkUml1", "mAGAmAGAYDAoKC2AGACs7Y4IYIOKABjVCjV", "2cAACeMZ4AAJ42FhTAWAIYIOKABi5OoU",
  "aS2FhTAWAYIOKABiYtnz", "BvHFYHAIOKABh4uoS", "BvHFYOKABhWmnx", "BroAB2guWzgAdoNOKABhWnnQ"]

private def bank71 : Array String := #[
  "LYBhgb4EwGBgYKD4Gwc8HJSQl4ABi1CjV", "G5jgahYWC2MADggSgzDJoDRSQl4ABiUol0", "NhgPBgUGKQl4ABh3soz", "DRQEgkl4ABhXMoS",
  "DhM8/AYKJFBMPwOAOBj5RqV", "ZKkIuffAAKzm4DAoSGCJhgOAOBj4rqV", "arnm4DBRIoJhgOAOBjaQpV", "BsIuf4ABIhhFz1s9gAkQhgHAYQmGB4ABiZvo0",
  "CkAABSZUwAAKTCLn+AASYYRc9bPYAJMIwKDFIGB4ABh5vo1", "aqAABKhWwGACVCGAcBhKGB4ABh5OoU", "Gwi5/gAEuGEXPWz2ACXCMCgxGB4ABhZPoz", "aIowKDF4ABg3LoS",
  "CqA0YDqgOjGAYKGK9KGAAsBi3sp1", "CM1AABWYTlFz34ABWd2DYIwotnAA7IGtKGAAsBiYLqV", "DewNg7A2AYBgWxgAdsCwUGKGAAsBh0ml0", "D4PD4PAwMAgzEMp4AABh1GqV",
  "2YDCYDAEAEBQWwBgAoirYp4AABhVCjU", "GgAASoTAwhgc/AAIFAzB4AABg4tnz", "3lMDCGAAAIHAzAAYNnS", "1hiMHPwACCQNgAXNnx",
  "awxGCwtgAXtnQ", "NAAHEgK2MADiQGgABz4CAXHmv", "BpYLUIKAVnmu", "sAsCoBg2CYWDsChRQw+xXBSOBlUmmV",
  "NLALAGDYLGFg7AxQw+xXBSOBk5moU", "DTgOAw8JMcPgQw+xXBSOBkTDoT", "NeCYHCwyYNg+xXBSOBj4tny", "DZCwo4Sw+xXBSOBj2mnx",
  "BowDgAADqGxXBSOBi2CjQ", "1GFBXBSOBizjmv", "X4A1wPg0LBYEsGLKGD4f+x0TcsOBoWrqV", "auB8GgPAZYDQKGD4f+x0TcsOBnzjm0"]

private def bank72 : Array String := #[
  "EhvgWDBgYAAAFJWwBgApNxwoYJoIABi6KnV", "bIb4FgwYGCtxwoYJoIABi1qnU", "GpBYZ5zFwYJoIABiYwpT", "GmE4ewGEJoIABh4Loy",
  "FgFgOFAwYwxUSKf6gFgBjZHqV", "bOBOBWFhKf/gIABi3npU", "DwDwBg8PDMAYAAACk0lgABLGRT3gIABi6PpV", "DUgSAwEBDYDBVT3gIABiXmpU",
  "BoAAEmHYJhhYFYD3gIABh4moT", "BtLsDDHYHgIABhTmny", "BvhZjguAIABg3moR", "wW4BqFhYIUAaaAd0BsYthgAfoKaUMWXgABjUol1",
  "NODsDqBjw2DOB0DUMWXgABizjm0", "NYMNQCgMEMWXgABiXsoz", "YKMnw8AATmMnwWzzABOcwBgyFRQz3gABjaQpV", "DRggAAE0VsAwATRzAGDJxQz3gABi5vo1",
  "0woyfDwABPGMnwWzzABPHYDBJQz3gABiZwpU", "0wiXYDBIz3gABh3roz", "BSAkFICQTBMFQSBhUC2GAB6wLghlgDABi2pl1", "ZBIZBIMMItgBgArOuCGeAABiTjm1",
  "BoAACeOwTDCwdgPhgACKgiGeAABh5GoU", "aS7BMMLB2AAACLgmeAABhYmnz", "G+FmOHwPhgACMg+AABg3moS", "G+FmOHwWKAYGnx",
  "DXgAAD7gVsMAD7gQABwoDYAXijQ", "NkMhQABw4DIAVijP", "I2MjGDsYUPg4doy/0SfcsBl6Gp1", "NI2MjsYUPg4doy/0SfcsBl3mp0",
  "24BguDAABxoDZoy/0SfcsBlVijT", "VAaBjAwwMBQSeO15+iT5gBlYLqV", "bMFgGBUCgYGDAAACaLtGX+iT5gBlWpl0", "boGGgihqAAOTAZNGX+iT5gBk3ijT"]

private def bank73 : Array String := #[
  "DbAMC4BgMDBjGNABg4JmS", "DRwLQtABg1DnR", "BmAZmAbGMAwKBgkDAhigLGABi2pl1", "ajAaMBtwG4MDA2BcBigLGABiWmn0",
  "JgMmAzCigQABScMHg0PMEAGABiYGqV", "BtwHArnhQAAOfAcMEAGABh3CjU", "DWYD2C42BwxiEAGABhZOoz", "BvhEeFCZGABg4Ooy",
  "mCYOMYFgYMKTkAAlLYGeDGAAsBiaGp1", "2wsDBwxhQeBDGAAsBh4Gp0", "G3BcBwAAASxwAAdSA2GAAsBhVijT", "BhxwYVBwwUGJR4ZQk8ABi4JmV",
  "aMFhYDBUCgYSDBvA8ABh2pl0", "YGDg4WGQcMYoNAoZQkA8Bi4JmV", "GAYLCwmCoFAw1gAABMhUN4AABh2pl1", "24LgODUAACQg54AAAJsIAA7MBsN4AABhZijU",
  "BuhoKAAAEjBQQpQAB2oDJ4AABg3ijT", "Brh8AwWHwSigAAiECAYqnS", "bQEBhwEEMKAVGnR", "BthocMKGIAUjmQ",
  "BtJcKAVnmv", "CYGmBxQGYJjExQp4IDLVpk8BlXuo1", "BsYHOAwMBwclscAD0bPBAXFpk8BkZspU", "bMHUGGElscAD8ZBAXFpk8Bj2IpT",
  "NWCYFsMADyGgwYmBcAXFpk8BjXJmS", "MGMHGB2EYH4WFB8CnngZb9p1YBl2mn1", "BsGwYeBmjBQAAOEgGU88DLVp1YBlWijV", "b3AfcB1gYwTFGHngXFp1YBkZuo0",
  "b6B+gZhZTHgXFp1YBj3uoz", "JgNtgDbYA+MwRMDYmDD68C4tMgBk3Do1", "BwMcDnAYGDZrY4AHqDYYU8C4tMgBkaMp1", "aUGUHUGGE1scAD3BkU8C4tMgBj2Ip0"]

private def bank74 : Array String := #[
  "2wmBbDAA+QaDBiYCUQceABh3JmT", "2wmAAAPsHgwMViYDgceABhYJly", "DcMBgvgYceABhWKnR", "bYAAB/gkMZYUeABg0olw",
  "ByB8YB8YB55gedGxsHGLLo08ABjZDqV", "No+YD5gNiSAAQRKBLLo08ABi3spU", "3jgwWwYAIYgAB5QKbGWCLo08ABiUolz", "Z5gAAJzxxYAABAhWwwAPOBYKDBgUkMNJAUBjVpmV",
  "DPMAABNFwcDAAAIMK2GAB6QLGWC2AGACsqSGGng8BjVpmV", "Z5rYBgAnjxwYLYMAEKEAAPWBY3LBVSQw08ABi2Jl1", "38D8AYAAAEyFbAMAEyFMAYKQw08ABiZvpU", "0EAEAwZVgMIw08ABh3rpT",
  "DZgmBYGGLgbA08ABhWmny", "eAeAuAuBPWxwAPmBegAHzAylgRYIABi2nn1", "cBwDA4OAwaAABJFSx4mgABi4tn1", "BQUNMKKFgMFQAAJYqWBGgABiYNn1",
  "GzBMCwSIAAkQsMTgNgWBGgABh5mpU", "DbCwcJEAASYcyoBGgABhUGpT", "DbguClqBQUAABzkA2gABg2ijS", "aYDAAAEAgVsGACAQN8DGgABg4KnR",
  "awYDCwQYAVqnQ", "B4Bg0AeAY2MsDY4kpdj1o80gBlVEkV", "BoYAYC2GAB4oCYGDGoGwpdj1o80gBk4pmU", "KTmB5gZhbAYRWxwAPHAaEwRY9aPM4QBl6Mo1",
  "NAAAKI7B7BsXgxFbHAA8kBpQRY9aPM4QBlZso1", "BQgAApjSdAABTEMAMBbDAA8sB4MDBjWFBFj1o80gBk4pmV", "Gkt4F4DAwBwEkAA80BhFj1o80gBkZrpU", "DcgyDDAUCSAAeeA1j1o80gBj4rpT",
  "0MAMAAAPRARAwUGD1o80gBjXJly", "aMAwLYYAHpgJDDGZo80gBiUmmR", "4HBtBRYMMVFIwN8G2wBj5Nn1", "bcGDAAAEHBzAAB1MA2KaN8G2wBj4CjU"]

private def bank75 : Array String := #[
  "DQQwAAAKS+AwABSQAAhIKIAAOqgGRSwASwBiaCjV", "N0EMFQAAhYKIAAOrgGRSwASwBiXijU", "NsAwAwFsDABFhWwwAPdATAwYRiwASwBh1pmT", "DbAMAMAAAEaEAAPfATAwYRgSwBhWJly",
  "wZQHAcDF4MSQAD4QGrCwAQsBiZrpV", "bwMAwLYGACIgrYYAHxgIAAEkWGMywAQsBh5pmU", "sAwAwFsDABEwVsMAD5QEAACWJgYMSmtmDABSWDFLANABiZpmV", "G2AYAYAAAIqCAAHzgIAAEiEwMGFWFLANABh5Jl0",
  "G8DAMC2BgAi4K2GAB9ICAABJhYYzLANABhUmmT", "DeBgGAAAEZBAAD6wGlYYzNABg0mly", "NpbAwARsGxdABg1DnR", "BwGD46AqgDQAAIPAyBwAADtYBkkIVQDhQBjXijV",
  "TBOBOAwMGyQAD8QGyQiwDhQBi5rpV", "GmFUFQLYYAH5gIhMOAiwDhQBiUomU", "bUFQYYSQAD9QGSwDhQBh1opT", "BqwTBMAAAfuA0GDDg8DhQBhXJly",
  "BGA9g2D2DwAAIZAgADuoBsMUnQFgQBjWCjV", "NgezBzBmEsBhJbHAA/sBozzQFgQBi5spV", "DXQOkDpA/AwTJgjzQFgQBiZOo0", "bYdhsTgxJbHAA/8BrQFgQBh4spT",
  "DATAMTAMwdA/DEyYkZoeaABi3Do1", "acBwXBgAAQDAQAAE0bgAAHfwDYZoeaABiYCjU", "UFDQAAAKS+AwABSUAACAoCAAAnjoAADgEAZDNAaABh6CjV", "NUFDQVQAAIDgIAACZDoAADgMAZDNAaABh3ijU",
  "G2EwTAthgAeJAPBgAABIwWGU4NAaABhZJmT", "G8WFgthgAeLAJDCi4oaABg0mmS", "G/B8AwSBC6ABg1qnR", "B8HwGFFgwxKAhigLGABi2noV",
  "N9A9AGBwYYbAa+gAIIgJigLGABiWmn0", "DAMD6DAAFJYYbAnSgAIJgMvMEAGABi5mqV", "BpgYUPoMAAURzHg0PMEAGABiZGqV", "bcD4DAAFMdQAAguA0UAADhMAcMEAGABh3CjU"]

private def bank76 : Array String := #[
  "BuwbBccOGMTkgGABh5Ooz", "G+HhEEUJkgGABhXDoy", "C4BgPAPAWgFoAAACUgABB0BAAHDIA2OaEsAWUBjWCjV", "CwsJgmAAAETBAADz4BMDBwY1zQlgAQBi5pl1",
  "NsLAwMFsDABFQVsMAD0IBxQeCjQlgAQBiUmmU", "bxxYWAAAIuCAAHowCwwRglgAQBh0jlz", "sDhMBgYHBOPMTQ8ABjZNoV", "HDaLBhiUJwYTQ8ABi4toV",
  "DWgmCYBgWBhhGwGvoACFICYTQ8ABiWmn0", "BtwXAAABIQQAAhWAkq2AYAJkIAA4nAGwTQ8ABh3ijT", "sLDjgYBgWwMAEQgVsMAD1oBYKDAAAE2FQwjgAUBi1pmV", "GBg4OFhYLYGACIwK2GAB68AsYAAAnQrYAYAKyoYTQA8Bi1pmV",
  "MDDjiwsAAARKBAAD2IBY3FsAwAT4VVDCaAABiWJl1", "G3BcD4GAAJkIAACZCAABKQQAAhmAgAAJiCtgGACYggADi8AbDCaAABh5ijU", "N0NB8DAAE2FlAAAlYIAAQ1ATFAAHGIAyCaAABhVijT", "G/B8AwLYGACKwIAAIrA2igAAiWA6AABg4qnS",
  "GhAEBgtgYAItAtCxoKAVGnR", "Gy2GAB7sAgAB7sA3YKAAH8QCAXnmw", "Gy2GAB70AvQLcwKATmmv", "GuDgAAbygCdgKAUFlO",
  "aQRzgKASjjt", "BsBsDCsAywLCUIMCxmkh1ZZKJnCNzxo3sqV", "GuDgrAKwHYEwXFgZpIbDZZKJnCNzxo0omU", "FBQxcBcD4LAIIjgxmkhsNlko2CNzxo0DqV",
  "Bvh4XwfAWBYKgAGkJmkhsNlko2CNzxoSDkU", "BvYHYBMBMEwxmkhsNlko2CNzxn5Loz", "G/B8BYFhZkhsNlko2CNzxnVmoy", "1WAVgOwIwuBsNlko2CNzxm0nlx",
  "nA/gycAywLCOBQ0Uw20slGwRuBn5vqV", "N+D7APgO/AyE0Uw20slGwRuBn3Nn0", "DZwP4MsCwjg0Uw20slGwRuBnXMoT", "mfAAUAcwWOSrRRCNhsslGwRuBp3qp1"]

private def bank77 : Array String := #[
  "sWAwMA1g2xgWBz2ii94ABj3mp1", "LAaYHoAACeMWAcYAwUwOe0UR4ABjZun1", "Bo4GsG+BgACZDHAcwGFYe0UR4ABi3uoU", "NHA1g2WOA5gMKw0UR4ABiYOnz",
  "HwfwfYB4F+BkYYYEDoABjXNn1", "bOBzgfwZYFhHAYYEDoABi3MoU", "goA4KAO4FQBgSgPjDDDAvHYABj3pmV", "NFgMWA0wOMAYKYDDAvHYABjXuoU",
  "CwGLAaYG+AwABSYwBgpgEMMC94ABjXuoV", "0WAxYDTA1YwBgpgMMC94ABi4On0", "DgY4GsGAAAUl8BgACjDMBhWAhhgR4ABi3MoV", "aOBjgawatLMBhWBhgR4ABiXMn0",
  "G3dwOHgYuY8BgR4ABh5Ioz", "Nu9CgQRJAR4ABhVooy", "b0HQNAoIAAbUDQcL4ABg2EkR", "bcEuBl4ABg3tnQ",
  "boTQIAWjnP", "GsMPAAVGmu", "CyA7IDyAYDBwaCRTTTwPcgBj3spV", "DRYAuAZgOMGIwADkVwM00kKPcgBj5mo0",
  "0cA0CYyMAA7FoE0kKPcgBjXmoz", "BQOcDzGD4LD4KjjRzT5NLkDxk4In1", "asGsGMAg4MSOaSNLkDxj4spU", "BQGKgGFAZgYMRgAHUK4GSckaRpcgBkYGo1",
  "BQhNIAAVnVAwMGIwADuFcDJanSRpcgBkZGo1", "ITSAAFUdVMDBiMAA4QVwMFJzSRpcgBkaGo1", "GwmkAAK4q6sMZGAAcYLQJJzSRpcgBj3mo1", "NWD4HgWBcA4FwMAANPAWGVzSRpcgBjXkkU",
  "0YDgsKwLBMCEXSRpcgBi4NnT", "DRguD4LQBgVAyRpcgBiWpmS", "NsLQAAB1gqERpcgBh1CjR", "BtHHgQsFpcgBh2jnQ"]

private def bank78 : Array String := #[
  "BugoaCAAGsgOSVQBhyDkP", "C+Aa+AbwcZGHEoANABhaOp1", "Bq+AbwcZGHEoANABhYup0", "DR4AeA8CwJi4NABg2jnT",
  "FMA1MA8zgWD4Js3DgAJy4AWABhaOp1", "apgGpgGcCwfBOeMAAmi4AWABhYNn0", "BueZ8A12AAfQzBa2ABg2qnT", "MAYDAHhgHMChYU4YB4ABh3Ip1",
  "MMA8MA2PZg2AAABNFMCAAATYXDAAABhZtnV", "3GA8YDzsPBzxgAE8VgnPGAAToTAAABg3Nn0", "G4wHjAedh4EqwXKAXtnT", "BvwfwaweDBg2AAYooS",
  "aEG4CGMPAAXIoR", "FwBcAvALwC4EZ4AB9g/BYpNvE5gBQBkYsp1", "BgYHgZ4HcG2BwVwop4nMAeApkaRp1", "H4H4FoEwWgAADugTDLVFPE5gBQBj1CjV",
  "NnAnA3A3A2CccAA8IFYLFPE5gBQBjZso0", "NqCoOg6DwKBwvE5gBQBi2Doz", "a+BcFwHAAACNDgABvoC4Y5gBQBh4EkS", "Dbg+D4AAA84EYOXhQBg1pmR",
  "3Q0FBAADQIBoRQBg2EkQ", "HeAfeAdh8RgBwBwZ4edQFFG2pk6Rp1", "G94B94B8RgBwBwZ4edQFFG2pk4NpU", "2w7D7AhHAAPeBuYDzqAookpj4Moz",
  "iYA4mAMJgDjAowJhwywdQFNckplYqp1", "BuTAHkwBjBgAAJomCMAzATAw54DqAookpkZwo1", "BuWAeWAZhxlgAAniwmA2BYZ4DqAookpj4wpU", "BuWAeWAZhkrCYDYFhjqAookpjZQoz",
  "Bhi8C8A4NBMrQOoCngpjaIp1", "1hi8C8A4NBMrQOoCngpjUDp0", "Bu4E4E4A4AABpUA6uoCngpi2EkT", "ChqH4MMZTgAHOgL4CSB1AUUBi6Gp1"]

private def bank79 : Array String := #[
  "aofgwxlOAAc+AvgJ4lgAUBiYmp0", "DTwDwLgAAHQgMwWolgAUBh1CjT", "GjBjB/gRhgAHigLwWVgAUBhYsoS", "DTDBA8JCSUBg3MoR",
  "BzAfMB5gTwCsBtdgAHkgMYEoJoqgUeApkWqnV", "gwDgwDMwDPARgPMDz1YKUE0WwAApjXtnV", "DXAGAwYDJgJwwADzQE4JjwE0WwAApi5soU", "DaAwMsDYFCwQ0WwAApiXMoT",
  "uAuALAHAeB8FeM01oUeApkYNn1", "aNgA2ALwAcA12AAemAxgRmlgUeApjWqnU", "GwbA+BMHYXA54YABSVgrxmggAApi3Nn1", "bsGwPgTB2FwKrBRmggAApiXtnU",
  "GhgMwDMBMEyuDGggAAph5Loz", "BowNgNgWFRggAAphVooy", "F2sBoGaBrAoSCClhyiAABi2soV", "jAjAWCYBg1wxSx7uAABi3ro1",
  "TBMDhYaYStCKWHOAABiXLo1", "aMCwGBgwxKAAcBAK4GWHOAABh5mpU", "NMHBhjMlAAOBgFoHOAABhTmpT", "3DgAAHBQCYOFSuAABg1CjS",
  "NmCYIAAIAgMMKAUnlx", "bgG4DjmDjiuwFDGScFjyjxk5OqV", "B2B2AxsYwMMWyYCjiRgDyjxj6Sp1", "UBQHAWAWBAABAcBtUcSMAKDxjUnl1",
  "0YBgLALAmD4LiwcSMAKDxi5opU", "aYGBwHBYBBEcSMAKDxiUDpT", "YwGMAWAbAdgUIMMugUeApkYtn1", "BmBmBpwHgfBQgyWgUeApj4Nn1",
  "DZ4CeAXAXAa7AAP5AYwIyWgUeApjWqnU", "BDAYwZ+AbHgGBgYB4LAZwcgyVnAeApj5Ip1", "NhgMYM/ANjwDAwMA8FgM4MyVnAeApjZopU", "HgHgQi554ABSXPDAAKTYXA54YABTFYKEGSMAeApjXNn1"]

private def bank80 : Array String := #[
  "aeAeBCJgABRFWwuAlWCjJWNxdrHAplXtnU", "CgoGBgwxSAAchAK4GKEMlY3F2s0Bl4mqV", "BsIjAACsmBgwxSAAcjAK4GOEMlY3F2s0Bl5GqV", "JTYAAFZ1VhjMpAAOSgFoEEMlY3F2s0BlYGqV",
  "BtoFoBwHAAAOTgEwUIlMlY3F2s0Bk1CjU", "34PguC4DgAABEYHAADcYBcJFlY3F2s0BkZEkT", "BoQBBoaCgAACJQKAAG5QDRY3F2s0BjyDkS", "G/B8AAAePAIAAQnARgOF4w3F2s0BjYJmR",
  "aEAQAAB5EA0gpgQl2s0BiUomQ", "DSYFGCAAHMQDl2s0BiXKmv", "NMJmBUs0BhWKmu", "UY0BhBbA4cSCJGWUGjgOBjYtn1",
  "DQwMwNAMODAoAAByKUWMEaeABi5Jl0", "BtjBKAMCgMGQLYwAOxMEaeABiXJmT", "30CYOPwMEaeABh3GoS", "EGAYMBlBrBbBcG0CUgwgEeABi4tn1",
  "GqYBkwGwYawIYaGM0EeABi4LpU", "NsGNcDDg8AADfYBcMM0EeABiYEkT", "BYOg6DYJYHDaBJRhgEhQBi4tn1", "BYWDGAAAmiuBhwb4AAG/wC4YowzweABi6EkV",
  "N44zAAATxaBFAQAANAQBoQwzweABiWEkU", "BvYEYAwMGESwAAEuEzweABh5OoT", "N+CYDDGKEXweABhXIoS", "bsFsDQJeABg2rnx",
  "amBZceABg2HnQ", "KH7AfsB6GVgHYZYMbHaixghYHjxj5rqV", "N0MrAMrAMsBjsKa2LABBEMCxghYHjxjVop0", "NVgGNjWwYAIYzArAcWBghYHjxi0olz",
  "Bg3AwwAwAAAgQzAYFAtjAA4oGoFCqMELADxj3pmV", "FYAYMYPsCmBWA3iwsKMELADxjaIp1", "Bq4BhmH8FYLgEcKMELADxi1op0", "DfgosCw+AlAANFwBMELADxiSDkT"]

private def bank81 : Array String := #[
  "Y/gXAXAvgBASsKMQLA8BjXtpV", "4Y1wD1wDqDcULLFgLA8BiXspV", "GsLBrB3AWBsEeY8FgLA8Bh1op0", "oKGIGIAwJBJAAIOC8ClvBYABiXspV",
  "/AM/AOYJgWwYAISCAAAURAAHVA4pI9BYABi5Jl1", "DsDsBWAVgLfwMlJCBYABiXtpV", "GGMgyCoN1ULQUsBYABh3rpV", "N3ALAywNcDDg3AZQADScAWAAAExBsBYABhZkkU",
  "BvQHBnBtAih0AABpSAOGLYABg1kkT", "bqBqAYMgEJYABg2sny", "HoHoEwccfgZI4DQABh3GoV", "b8HwUTAYMMQg4DQABhXHo0",
  "BsBsAsCw44oRMAAKS4oDwABh3Io1", "arAKwHYFBAAILAwWxYAILA4qoDwABhXHoU", "PD2AYEQYGKQz3ggABi5RqV", "DewOwIwBgMDChEwAAoQmHggABh4Oo0",
  "OwOwIwBgMDChEwAApMImAAFGFwwEAABh4Oo1", "3sDsCMAYDAwlaUwEAABhYuoU", "HwfAAAAUmYDBhihEwAAowwiYAAU4XFAAABhXIo1", "34PgVmAwYYqURVAAABg3IoU",
  "bmBmBAAAScFbAYAJOCuBkAZNnz", "bsGwUitAkAWrny", "amBAABDoFbBgAh0DlwAYHnR", "asF8KkQAVnnQ",
  "BpQMMPAAVGmv", "XgHSBx5BMFhPQAD5SQI/H4WR70sBmWqn1", "nRJgGYZYEYasERIEfj8B70sBlWsn1", "DbDnA6O4PjhNoNLEfj8B70sBk4wpU",
  "GsbhggMAgBAAAaogDkfj8B70sBkYEkT", "RYBsZgxMZNAAPYWgTT8fgPcgBkaGp1", "BsWAZgxMZNAAPoWgTT8fgPcgBkYmp0", "1jmAYAAA/h1iD8fgPcgBj1CjT"]

private def bank82 : Array String := #[
  "NCDjMmNwPwNABh4Ooy", "NOCwOChONABg3IoR", "CYAwmAPgYPjDAzCWCRQPAsBiaSp1", "DQmAMJgD4GD4zCWCRQPAsBiZKp0",
  "DRgxg4Q4pQPAsBh3rpT", "UfGUGUHOAABOSJGLJAPAsBiXup1", "NeAwzDAAATRjAipAPAsBh1opU", "N1ODODGBUAsDPAsBhWsnz",
  "GchyHcAAACcmCSwHUOWYAAsBiZNn1", "NHAxwMYJiAAJoqBYGWYAAsBh5Mp0", "BsDAAAKSYZhxg8BFGHsAAsBiXrpV", "CiI4GOBjBMQABMh0sCwwYAAsBh6Mp1",
  "3UoMoMwmIAAmwnBIYAAsBhWIp0", "GzBMFLOAYDAcC2MADg4BXAsBg2pmT", "aMAwGCQGBQLgAADhIBsBg0mly", "DLAGywBl0AcYdAsDwSik2AgW8Bj4GpV",
  "GlgYHAGMBgYRwSk2AgW8BjZuo0", "GnBmDDEoU2AgW8Bi3uoz", "DRgMDBiCAAfUCuBggW8Bh3GoS", "JgmAsDpgORAMwYYoRwAAlKgidCgW8Bj3Ho1",
  "DEDEB4IRGAAFZ2wAA2BAGwRAUESYAW8BjVkkV", "0YBgMISwAAliYMSQAD9gVwMESYAW8Bi5mpU", "GmBgxCWAAEiFjJIAB/QLQSYAW8BiTmpT", "DYRwAAkwsqgAAH/AmLEW8BhVCjS",
  "MsAbwOgcYdBwigHOSAECwBiYGp1", "bmmYMMShSAECwBh5Oo0", "Bp4AwGBgxBAAPFAVwMECwBhXGoT", "kBgYMQmwAAnLGTQADxwFoEcACwBhaGp1",
  "GpAYGDEJsAAJosZNAAPJAWgcACwBhTmp0", "BuQiwAAnjqoAAB5YCAABLwYiwBg1CjT", "bMEwHBygADlIBCFOCwBg2Jly", "Bw+PjOAw5DgECoBIABiZoqV"]

private def bank83 : Array String := #[
  "GjBzgTgDB6BcGCoBIABh2sp0", "ngG0Hoeh3BkYAAGzYAsGgGH0BIABiZkkV", "wc4E4AwAAAFEduCwwoBIABh6Mp1", "GmHUFQGGuhIoBIABhWIp0",
  "2YJg6AYFQFsYAHNQCRIABg2pmT", "DZgmA4CAABzcAvCnBIABg3ply", "PAwMGCQLJoAB7oCOAjgAL8Bh6Gp1", "N8DAwYJAsmgAHvgI4DgAL8Bhzmp0",
  "G4pAKQCgAAHwgIAAEqgbL8BhVCjT", "46gqBwY45GJALA8Bh6Pp1", "DeOoKgcGJGJALA8Bh3op0", "0wuC4BgVAWDLA8BhWsnz",
  "DNnAOQ5D8AAAE5AAAlwrBUGHcAA8BiWqn1", "wnAnAGCYgACaOrBYY8AA8Bh6Mp1", "GsVBUBhMQABPFwk8AA8BhWIp0", "DZgmAluAAACQwIwLYwAOlgHl8Bg2pmT",
  "DgDgGBgwSBZRAAPxAWgsIABYBhzmqV", "3MUgFIBQAAD8wEAACQ4DYIABYBhVCjU", "KgNwDNwDuC4BgVAeDPPAFYABiWsn1", "aeAeAMBgYMQQAD9wFcDPAFYABh3GoU",
  "BIEgMDBiFDAACksZRAAP5AWgsIBYABhzmqV", "G5kImAAFEVVAAAP7AQAAJHgMQIBYABhVCjU", "GMwHAMHANYMAAP9AQAAJIgMRbmgAABh1CjV", "SmwAAKztQVAYUCAAKI6EjmgAABhWIqV",
  "GzBMGvQAAASqBGBUBbGAB10A8ugAABg2pmU", "GzBMAAAEkgTgAAAlcCMCigADr4BAAAkuAnAAZJlz", "NsLBYVQyFMAAB2EAsgqgAUoly", "BswUweGWoKAYHnR",
  "BthWAgkATjnQ", "BowQsC4AWKmv", "wMMDJgOrAWCqwwbWYTJe6hwgpn2soV", "NLAywP+AjAegAHovWxwAPRjBtZhMl7qJApm2qn0"]

private def bank84 : Array String := #[
  "BgYYGTAdMHWA+AwABSVgqwywAJApi3toV", "0MDDAyYDpg6wFVgoywAJApiYNn0", "GrwAsBiwGAAHsMwBgLYwAO4gE4KwAJAph5JmT", "GsgDgYAAfQ2AwLYwAO5gFQpAphXpmS",
  "tGAyOAMjgDMM4DmgAH8KgYRAiywgAApi4sp1", "2ED0AYDBgM4Pgy+CywgAApiXIpU", "GqgZwHnAYAAeYNgMDQLYwAO8gGiwgAAph0jmT", "EgEgagagGBQTWxwAPUGM8AAE5pNAAAph6Lp1",
  "GkgEgagagGBQTWxwAPcGM8AAE0ZNAAAph1mp0", "BsZYAAJ46ygSgLYYAHyDIBgAAASodAAAphXJlz", "Bs4E4A4FwcoABvaAMpg4kkS", "UGWBQMcAbHAGAAH6CYWEgtjAA4DAHBKK8AABiUjmV",
  "b8H4H4FwHAqAAAb4gDKK8AABh4kkU", "DhuHYEgHBgAB4QJhYLYwAOBwBUJSwINA8Bi3pmV", "ChAABRGk6AACiPwfgfgXAcGgAG+oA+EpY8AABh4kkV", "3UwMJgYJIAB68ArgZY8AABhZmpU",
  "BrDFhhJAAPYgFoE8AABg4mpT", "Bo0AAAHswCcAwXKAVCjS", "GpAkGgoAAG/oAiEAVkkR", "FwaHwfBxYMMUgSiAaABi5GqV",
  "G3gXgFgeHhhwCUTwaABi4upU", "NPAPAuDQ0AADQGAHwUTwaABiYkkT", "BsBsA4OOJoHDFEswaABj4mp1", "28C8AsDw8MjLAABNE4DFEswaABjYupU",
  "DbwLwCwPDwzU4FEswaABi5Ooz", "4WAYDg1sDABHhAAD8geLBwWxgAcPgDOUc8AgsBjXpmV", "GmwGwDAYGAAAIiCw4FgAADiEAVBK8AgsBjUml0", "OCwDAOBjga2BgAiYIAAf0DYOC2MADiMAVsAYAKTOUErwaABjVpmV",
  "GuCwDAOBjgYAAIqCthgAf8DYOAAA4lAFWUErwaABi2Jl0", "BofB8FIAAE2GwYYjFBKswaABj4mqV", "DbgLALAmBwcMVsFBKswaABjZOo0", "VAFQBMBmAKgAqALYGACNggAB4oCmAtjAA4rAFhRRyzAIt4kplVpmV"]

private def bank85 : Array String := #[
  "GAGBeBqB2B2AthgAeOA6YKKCMALR4kpk0ol1", "ZBkAAABTHsDsCYFsAMAFZ1RQRgBaAkpkSDkV", "eB4JgDAAAD6oBcHDVFBGAFoDxj1CjV", "OA4AAACjCoHgHgXAAAaHwA+GqKCMAJxQBj2EkV",
  "UFAAAApQpAkGhq2AGACsgAGiEAIgqooIwAtABjYkkV", "G/B8AAACdg2DDFyrAoIwAtABi5xpU", "aEAQaLxmTgIwAtABiYopT", "GnAcFhRQnAtABhXIoy",
  "BpYBYCLYGACLQLQotABhTjnR", "EweGwMGgYwYxOFgBQBh6Rp1", "bMHhsDAwYxOFgBQBh4rp0", "BrwDAwYYcFgBQBhYOoz",
  "FGvNAATmbXmgAJzPAPgYAAnMYD0AA98BetjgAe+AyggAQeApi2qn1", "BsGwMwG+BgACaNwHgTB6sFKGAAeApiYNn1", "mCYPBcA4AAA/aAbQHC1QwABQBh1CjV", "NeAAABMhfAwABMhGBgwsOAwABQBhZuo0",
  "2QZTDGJFBQBg3uoz", "24Lgw4AADR2AFwxQBg2EkS", "0FgHAxwNbDAA+sBcLAoAAByiAKUKCSwAApiZpl1", "b4EwGTAewSQAD7QFsASSwAApiWIpU",
  "8EhgsBiwH4AAAFJxh4HLCwAApiVopV", "GqpgFgZYGAAH4gKhMC2MADlcAaLCwAAph3JmU", "FQZgww4GGUQAD/oB+BLSCCAABiZGqV", "bnwWgHAAAH/wC4eErYCAABhVCjU",
  "NsMg8g1sMAD9wHgwUAABy6AKECAABg5Jlz", "Dg4aGhMcEZOJBQAOBiYrqV", "GyEgYGAwMRQADwUAQAAE0ckNAABhXGo0", "CYJg8NgYGDGJwoEAABh4rqV",
  "Brg4DAwYAAAJkMqoEAABhYOo0", "ooAAAKS+AwABSTDGIAABNhgAACmLgAABg6Oo1", "G0UKmGMQAACdDErgAABg3uo0", "3luC4MOAAACWg+AABpXAC4YAZEkT"]

private def bank86 : Array String := #[
  "N0NBFDxRAAA0sgBoTwDxhYkkS", "NmCYLKYXwDxhWHnR", "MDAYNgWA8yiAAeKgDTB6APCwBh5mqV", "GsBYBhYB5YBgAB4uALAwJBIB4W8BiVCjU",
  "DU4BOA+DGB6AAePAJhx4W8Bh2snz", "BUBUAIMIMwfMwABOZoAB5EAzIABEhiDAAW8Bh6Mp1", "DVQFQAgzB8zAAE0ZoAB5MAzIABFhiDAAW8Bh3sp0", "NDADAfAwABPHUAAEaEAAPKgGYFsYAHPYAsW8BhVpmT",
  "DDwDwDgzg1AYJrY4AHlwDNbCwAR4UwHBAAL8BiVop1", "bUYEYAAAeZALC2MADn8ARAAL8Bh0jmU", "Jg8Pw7wLwIsCa2OAB5sAnA4ugkA8Bi1op1", "DMcA8cA8zsJrY4AHnQDs1sLABFQQwHDAkA8BiXrp1",
  "aGAGAAACLggAB58AgAAJsK2MADoUAWNTAkA8Bh4JmU", "BgGAAAApL4DAAFJAABGQQAA9CAQAAE6GwWxgAdDgDgAABQh0AA8BhaJmV", "aMAwKgAAjYIAAejAIAACfDYLYwAOiQBxl0AA8BhXpmU", "DRQBQCwCwFsDABHQVsMAD0oBEXiw8Bg0olz",
  "GKQKQIwIwIMCaAAenAIwGOIAAUBiWIp1", "DajAjAWwwAPUgFQYAAHR4AuIAAUBh0jl0", "MZ5lgFgUwTQAD1YBsDH8DgABiWIp1", "BoYAYC2BgAiUCthgAetAJgAAAmQgADpMAWFX8DgABh4Jl0",
  "wDAAAAUl8BgACkrYGACJwK2GAB68AsWAAACbCAAOlQBwAAApi7gAABhaJl1", "0YBgVWwMAEUgVsMAD2IBYsAAAE6EAAdLgDhK7gAABhXpl0", "MAAACkrAsAPAGDwBgAAisCAAHswCMC2AYAJ8K2MADpkAckEIAAUBiVpmV", "wWwBgAoiMAwB4Bh4BrYGACLQK2GAB7UA2AAACYggADpsAc2QTgAABh2Jl1",
  "BpYBYFMGq2AMAFMeLATgAABhYop0", "EZMAAFJAAAKScBwVgAAAUIVsAYAKEJHDgAABg6Ip1", "DYyYAAKIqnAcFYMpHDgAABg1op0", "G0WAWAkC2AYAJyDIoABqPACASDkT",
  "cCAbAGGwBjAbAc1scAD34BmthYAI3A1FgoAqgkpjaLp1", "bwIBsAYbAGME1scAD4IBmthYAI5A1FgoAqgkpjWrp0", "JgJgGwGbAa2BgAjsCthgAfDAIAABSZgAAHVIAnA4OWFgCgkpjZpl1", "1UBUBWAVgAAA+KAVWFsYAHVYAtgWFgCgkpi0omU"]

private def bank87 : Array String := #[
  "1YFgPAzwNbAwAR+BWwwAPjgGwAAHVoA0ECAABg2Jlz", "wMGGHDMmgAHqYA+CGIWAeApi6Gp1", "DTAwYYcMyaAAeqgD4GIWAeApizmp0", "DbgtAUAAA9XAHwcLWwAAphVCjT",
  "bAbAHAwQCwNgIEMMCACCwBiZvqV", "BokAJAKwCsBGeAACaOwTQAD6IBmQACJIC2AYACwBhWIp0", "CMA1AMwDMBMBhRlgAAni6csgAE8WHLAAABhZupV", "BqsArARngAAmQ7Aqw2B4ACwBhZIp0",
  "UmMmAACkrgLgRngAAmw+AAABTHMeCwBg6Ip1", "NVXAXAjPAABOh8CXMeCwBg4op0", "bAbAODaAsBNgIowwIBoABh5vqV", "GugOgKwCsBGeAACYg7BNAAPugGZAAIqgLYHgAABg2Ip0",
  "VGBGAsFCAARXARGAAABhWDqV", "MwDMAOATAUgAAKI0IABFkBzXUAAABhYMqV", "GwGwNKAsCiAAfjANIAACmNCAARbAUVUAAABg3sqV", "0lVAVAVgFYAAAEXQEAAPygGlYWxgAdlgC2AAUomU",
  "eEiAciAZhd0ZYAAJ2DWBwAAph6OpV", "b4SIByIBmF0ZYAAJ6DWBwAAph3LpU", "BYOg6CMFgpAAAUnIQBwAAph4rqV", "BqowGBgwxFAAPdwBAAATCBxwAAphXGo0",
  "BgYMMRowAAUnMogAHvIAtAhgAAAphZmqV", "DbQIyYAAKIqqAAAe9gDaA4VKpg1CjU", "bGWAACZwJwtwXBhwAAGsUALhcKpg2EkT", "ZgCwGYB4BYH8FSAkCBQBiWroV",
  "DZ4BeAngIwHoAB/cAvWxwAP7gGkCBQBh2qn0", "DwHwDwLgmDmDfAYAApKwVICwBQBh3toV", "08B8A8C4Jg5g1VgqwBQBhYNn0", "Bg5kA5kA6gkNwWBhGgUWFgElApjZsqV",
  "N1AVAGQDGQDWCa2FgAjuA1C2FgElApi1op0", "CwbAsAaAYaAcYUgAAKTRbCwAR5AaQAAFLgYQFgElApi2LqV", "1UYBgMDBbAwAR7AWCgWwDABMQQAB3SANgElApiUml0", "KQAAFNgdhXC0BQAAD48AVsAYAKTsy2AeAph1CjU"]

private def bank88 : Array String := #[
  "bcFwYcCirYBgAmoIABrZAC4Fgtq1oABiYkkT", "HUjkAAnLpxyAATm8C8CiQACIEAxWwsAEQIBAAATlSRptOAApj3Ho1", "Bg2A2BYMMUZYAAJoxkYAAKzhhSBNOAApj6OpV", "E6YAACs62A2BYMMQAACeKuKSBNOAApjZOo1",
  "DQ0wD0wDqCNMAAEyFw47Hgc6yBNCAsBkUDqV", "qBqBqA+AYAArOxngAAmwrBNbCwAREgFsDyyBNCAsBj1op1", "J0wAAFZ0YBgMDBbAwARFgFgoFsAwATCBAAHfIAqSBNCAsBjUml1", "TAMArAGKwBgAAiNAIAAeKgC4gGMAAACYwK2MADvsAVsAMAFZIcwpHi1oABkaJmV",
  "DQ0NCNMAAExBcNWwAwAVnMeAwpHi1oABj5IqV", "TpgAAKzowGBgwxFAAPowBAAATMHFJHi1oABjXGo1", "FoFoEZGAACs6oAAB9KAK2AGACpCS3KpIE1oABi1CjV", "BsZYAAJuCAAAm4NwXBhwAAAJrArYBgAmsCAAa7wAuAAACcIDIE1oABiZkkU",
  "2MsAAE5BkXQ0EUGhQADXiAGiMFE1oABh1kkT", "2YJggAARMgFbAwARMgHIAAEZYBE1oABh4nnS", "2wsI2BUpoF1oABhVnnR", "BowAAB5KAK2GAB5KAMAAH14A5oABg3qmw",
  "BpgTgLWICoAVqmv", "1bGABwPACDwCgAGnCACASjju", "YMMsA8sAxYDGAwuOLWaP+M8vjn1zxn2qnV", "awYZYB5YBiwGMBhccWaP+M8vjn1zxnXKm0",
  "wwuAmnuAMBhcKWf/jPKJrn1zxn2qnV", "YYHAnAYxgMLhrgMABWVLP/x+8vjn1zxn4qnV", "MMDgQiMAAKzs4AwGFwqpZ/+M8vjn1zxnXKm1", "G7gbgHAeAeBl4RLZ/+M8vjn1zxm5mpU",
  "G9B0CgkCQJCF/+M8vjn1zxmTmpT", "2oKgKCIIgMAABwg+M8vjn1zxlRijS", "BcAwjYA42AOw/gQwDzoNES8Z5fHKckpm2GqV", "GzBgbAGGwBmwHMHQAADlBES8Z5fHKckpmRijU",
  "CYCbADJsANMBoOYAwMYtES8Z5bGcpzxm5Lp1", "mDA2AMNgDNgOYNGCwAAHSCAAAUR0RLxnl8cpzxmaCjV", "bYIHgGHgGeB2BhwAAOsHURLxnl8cpzxl2ijU", "GswDMAGBMMZLxnl8cpzxlXLpT"]

private def bank89 : Array String := #[
  "OADgCIwIwI4JFBEhdOYABj3soV", "C4O4PMAWAxYD1iYMsMUEaB9AApjYvoV", "FwFwAAAE8XwHwPD4MyUEaB/GABjVGnV", "sLBEgSDQ0wEAABxQKqgjQOYABi2ijV",
  "BrMAzABgAAAJsLXBgAJsMwxgjQOYABiZrpU", "DWwGwBgpbMTQOYABh2rpT", "BqYCYFGFFiuYABhUnly", "aDAAwE4WOYABhYMnx",
  "BoYAYFROYABhWGnw", "bMEwXBgAUomP", "KwJYCWADA8BgqHLE0AJxQBj5Km1", "BswTAGAxsCwGEYE0AJxQBjaMp1",
  "BsCsArABgdBJpgTQEhQBi2KnV", "DbCwGAQ8HBiQTQEhQBiZMp0", "N8BgGAcBwMAAA9hYzQEhQBh3JmT", "GrgLgDAIGEkhQBhVGmy",
  "ywsBg8PCYgAEpcGBBgjABQBi2Gp1", "BrwVBUHQdBIQACSLBgjABQBiWDpU", "WFgMHh4TEAAli4MUp4AAFJEGKABQBiZMp1", "BthYDB4eEhAAJELgxKmKABQBh5spU",
  "BowDAOAAABJha4YACTC4GAAAe4LGKABQBhZJmT", "0wMCgpaGAAA+QcRQBg2pmS", "NmCYPguDBQBg4Inx", "NsLAIIhhQBg0Dnw",
  "DUgSDxQADaSAFQBgyDkP", "MMAbDAGuAsCwXD4GWjFF8eJAkpk4tqV", "27WCsAYGwGGOwDFF8eJAkpkVGm0", "LcLgMHgeDMbQGAApPweYoviQAkpkZGqV",
  "GrgLgHBMGNcDAAURVMAABy4CYoviQAkpjxijU", "F24XAYSDwZnweYovhQwDxkTmqV", "DVwFwDgmDDBwAAHNgMqYovhQwDxj3CjU", "DQNAoWCAAAFJa4GAApLFAAA50BgAACmJii+JADxjaCjV"]

private def bank90 : Array String := #[
  "1oGgULBFWKAABz4DEpii+NCwBjWijU", "BrheBeBMBwWeCi+NCwBi5Moz", "BtGQZBYKEi+NCwBiWDoy", "1sBsBjNCwBhUomR",
  "DWwGwGGCNCwBhVonw", "Z51GQZBYKEnklHcDCwBj2Dp1", "bMAwLAYZh0YAAgicGYElHcDCwBjZLo0", "0wKBsBsC4GFHcDCwBi0omT",
  "0wcGOjAAECGjYHcDCwBiWroy", "BrgAAEGGjCQEDCwBhUnlx", "cwHzAd2BDAwKiggsAApjaQpV", "bzAfMB3YEMDDiggsAApi5vo1",
  "BvYH2B3wRhiggsAApiZwpU", "b2B3wRhggsAAph3toz", "DZ4CeA4sHwwABFhsAAphXooS", "BgGBgHSMBrAYWCglgAApiaRp1",
  "BoGAYGAdLAYWCglgAApiYKpU", "BSUYDRgOTAhHAACWNYMGKaAAApiZvo1", "1VGA0YDkwAAAJENYMKaAAAph5PoU", "1MDTA5YIRwAAkw3GaAAAphYPoz",
  "amBpgcsFLcYpg4voS", "sDgCgMKA7gULgMLwawBywBi1Dm1", "24LgygOQeAwz4DWAGABhzmp0", "Bt4GUB5QGAACOgmGAADhoBgAAJY2AGABhXCjT",
  "BtwXBaA8BhnwGABg1GnS", "CoFYDYDYDFQPhgACIQKKWBDQABiXmoV", "G1gXA2A2AMDEhAAJIzlgACIwJwWBDQABh5mpU", "24NB4HgMMkIABLH4BDQABhTmpT",
  "DQAAROBJWuGAAkQmGAADi4BEXQABg4CjS", "IYDuAwFgMWA2M8AwmuGAAkw8eBB8AABiXKm1", "G3BcEJ4AASR+D4DDJiAASoTwBB8AABh5Gp0", "FwXBCeAAEsXgeAwyYgAEuH4JTwAAKToM8AABh5Gp1"]

private def bank91 : Array String := #[
  "bcFwQlgABIheB4DDJCAASEH4FTP9IBQBi5mpU", "DYRwAAkwgAASYQAARiBAAAkYLXDAASMEwwAAchAMAABKwf9IBQBiZCjT", "NhHAACVDSgAAjMCorCAADkYBtF9IBQBh2ijS", "BwJgRgEYAYKkAAQ+BODFd4KfGAVQBk3LqV",
  "KCwTATAMNqQABAEBUEd4KfGAVQBkWrqV", "aDAZgZgAABAMBoAACWKQJ4KfGAVQBj0nl0", "/A/AuCCAggAAAR2BHAHAmAAAcrAKnlvGAX3gpkxijV", "B+B+BcAAAI9AjgDgTAAAOWgHVPLC0wC+UBk4ijV",
  "IAIGhoAAI/AlAUFgAAOXgGVU8t4wC+UBkYCjV", "CAIDC0NCwYkU8t57AVQBkXjo1", "DYDYEIjAACs6AAEDQGgAAJCCkCqnlvGAVQBj0nl1", "GuDh8HwTA4WUvlvGAVQBjZspU",
  "bRQEAQWFElvGAVQBi2DpT", "3IGwGwHFYEPGAVQBiUomS", "1sBsDwAACCoCwwWCmAVQBh4Inx", "14HgEFwXMVQBhUGnw",
  "B2A4YDhgO2OWA6MUf1mjVABkZHp1", "0DAOTAOTAOXAxiUf1mjVABj5Oo0", "DA4wO3BPANPAMAAApNgxgAA6GAbSj+ssFABjxijV", "bWBWAMErij+ssFABjYqnU",
  "DAYMBgAAFJlgPwiGgTJTT1mjVABj3uo1", "KEAAFEaToAAKI1gVgPAMFuKaessFABjYqnV", "G6nAcFhYJgRh4aessFABi5tpU", "GqChxwsEwIessFABiYtpT",
  "DawKwOgkIssFABh2Kmy", "NuC4JAwksFABhVGnR", "BYWB4B4BwXBY4ZIjggABjYjp1", "GlwBcAuAuA2RgAIo/BYZIjggABi4spU",
  "MDC4LglPAAApNgcFnDhljggABi5Rp1", "BpgYXBcCtgcFnBljggABiZxpU", "bOBOBsGwNiYACLCsFljggABh5Moz", "G1BUHh4NiYACNC4TggABhWDoy"]

private def bank92 : Array String := #[
  "DbguBrjAAR4eUwAACAwPBiwBhVpmR", "zgHLgHLgH4bAsCZqbWAEgBi5Mo1", "0OA9gLAywM4IibWAEgBiWKnU", "dA3QMAAApNIHSBiHg4SKS4AEgBiWHo1",
  "arTAdMB3BcLgYxS4AEgBh5tpU", "bWB1gehENAmUgBg4tpT", "QwDCAsDcEuANLgDAAATkw6AAAdrAMpYANABhxijV", "GzwHPAfhsCwZWABwAph5so0",
  "pMp4AAFJpA6QMQ8HBJwAphaMo1", "NVpA6QMQ8HBJwAphZMo0", "HMBhcAYXAHUFhAAAioOeCQWAeNABh0nl1", "N+D4NgAAAToRg3AAAHdQDK+NABhYCjU",
  "IAg8AAACkvgMAAUkAABPhMOgAAHdwDAAAFMdABg6CjV", "BoQBB4KgAAJiCYdAAAO8gGJdABg3ijU", "lQBpUAagYccLBVIAJAAph3LqV", "BeA8DwWD4BgACs6cAAACagmAAA76ATAAAAphRijV",
  "BKBqCh4GHgsExRYCAAsBh5OqV", "vAeB4LA4AAAE5BMNAAHAIAytgDQABhYCjV", "GQSEhxqgAAAnYLCoAA4DAG1kAAABg3ijV", "G7BWBWB0ElKAWKnU",
  "BuwVgVgeAwXi4AZKmz", "BvhcFwCBhIAVGmy", "24LgaFMAAAgeA8YAXJmR", "Hg4eEsB5geYGYMYAA4NAGIccTBkANhgBk1ijV",
  "DSwCwJgcEwIwcTBkANhgBkZOp0", "pMZMAAFJOA4LChYJgTBkANhgBj6Op1", "NVOA4LChYJgTBkANhgBj4up0", "N2DYBYAWAAABFhGCUBkANhgBi2qnT",
  "8BwHBIehTCAATloKwGwF+0Apj3tp1", "+AGC4LgGgBoAw3AAAHDIA22A2AvxgBjXCjV", "DYNgFgBYAAABPEAAERBGC2wGwFhgBi6KnV", "N8PAcAcAAABMhAABEwTCGwFhgBiVGnU"]

private def bank93 : Array String := #[
  "b0HQWgWgMrXGAAioIjmvBgBi1Dmz", "CzAOzANUDMLBYKnFBHNHtgApk2rp1", "YsDgOB8AwABWdeB4DAAAcRgC4oI5oVgApkRijV", "HBnB5gDAmBGGCKoI5oSgsBk4Np1",
  "KGoe7AYLBMI4oI5oSgsBkXtp1", "MWBwHA8DwGGgADikAbVxQRw5CEABkYCjV", "BnCgobISDCoAA4rAGJXFBHNCEABj3ijV", "Ddg2CsCsAAAERgRgqGuDAAT4VBHNCEABjWqnU",
  "N2DYKwKwGuMABEoEYIgRRHNCEABi3Kmz", "eHhcFwAAAJyAACJwJhNcGAAmYKgjmpEgBjaKnV", "2DYKwKwAAAE0WuMABFIEYLQAAE1BcUEc0YABjZqm1", "DfDwuC4AAAE8QAARWBMJrgwAE3BUEc0YABi1GnU",
  "N8PC4LgJWuMABFoEwpFEc0YABiVGmz", "bcFwAAAi8C1xgAIvAgAAi2AmAAAQ9AeMc0YABh4pmS", "BuhoRCugrAAAQ/ASE0YABhWpmR", "BpwHABAuAAGhuADwAAH7wCYABg3kkQ",
  "GqCggABocgAkcQKAWEkP", "eB4DCvAvAzPCMHxBNHsGjxlZmqV", "BoYAYEYB8AfAODgAAOQwBHxBNHsGjxk5ijV", "CQkGJIEgRBC3xBNHsGjxkaGp1",
  "DZCQYkgSBEELxBNHsGjxkTmp0", "BthYDBEEQUUAADkkARBNHsGjxjxijT", "0MAMCwsMMBNHsGjxjYvoS", "DRgGDjhNHsGjxi3moR",
  "DURQUHsGjxiTjnw", "LoAwBApgOmA0vCrHr9CIGjxl4Oo1", "BrAwMLgLgGwGoSrHr9CIGjxlVmp0", "GrgJgKHYH2BgADlUAbHr9CIGjxk3ijT",
  "BpgYKBHKGHr9CIGjxkVqmy", "BwHAAABKTAwSC6A7NGGCfoVFmjxl1qnV", "DQsACwBrhgAJImCsAwxGGCfoVFmjxlVGm0", "HABwAwMLgLgZjaAwAFJ8wwT9CIGjxlUGqV"]

private def bank94 : Array String := #[
  "BqYCYDXAwAFEVXBwAAHL4AyAHQABh3ijU", "NAAAkwtcMABJhsLCYHQABhZQoz", "2l44sHQABhYNoy", "2rCwHQABhXnoR",
  "CdHYWC2Aa2AeMbGsFqDCQA8BiZrqV", "NoywLCwlgOWA6YzCQA8Bh1op0", "NVgMpgmBWAHAzCQA8BhUolz", "CcwGBgNgGNgGxlShdDgAARi5mqV",
  "CsB2A4UwTArAaXAZhY0SAABh6Ip1", "NXA+CisLBcA0DY0SAABhVop0", "b8DIEaBmgfwEoABo2gAyAABgyDkT", "BvYH2B1A0CSAABg4Moy",
  "xsYh0gAAlJhrAZQMRFtAAW8BiWsqV", "aIYhgAASRmCYAoAKAMFsMAD9gQwNAAW8Bh1pmU", "KOjLAotkMAEsbAMAMClglIAA8Bh1oqV", "1WAVgFsBgAkQvBTBMCvBhIAA8BhUol0",
  "KwCsB2BSAACTDTBMHBg5pAAABh2IqV", "uAuB8EhWFhpDBpAAABhVoqV", "b8HwMgSQJAtgDABTHUAA0fQAZAAABgyDkU", "GjAMAAAEhBWwGACQgzAsEAZQoz",
  "BpgYGLYOEAYLoy", "cYB8YBlgehfhqgakB1CBkKgMEgBj5qqV", "1LANLAMqA0DQGJBkKgMEgBjWsp0", "6DoCwAAACkrYAwAUng4EysKgMEgBi6Np1",
  "Deg6AsBXg4EysKgMEgBi2rp0", "aWAWAUHYDDEKgMEgBiVGmz", "FgFgUngABKh7A7AYYbMMABObxoqDQABi6Gp1", "acBwfB8GY2YYACaNoqDQABiXmp0",
  "BoAAEhBa4MABPHVwcAAB0uAIqDQABh3ijT", "0wMHBwsOAAARqBMXQABg4voS", "1hiijgi4XQABg3moR", "4YYPAwgtEY7wzCnIRGjCwBk5mqV"]

private def bank95 : Array String := #[
  "3jQHgMeAwAARRhAMPgwAAHT4AmACwBhRijU", "GpwCcAMA4BhcGACwBhXMpT", "fwH8A1wYACcjAMGdgMMOAANUApiVGm1", "/APwFwIjXAYACs7gAA6lAFQAAUAphxijV",
  "BcAYXAGAAAniMBh2AwxGAEhywBiVGnV", "B+AfgLghEYAAVnQAAR4cGAAAdUgCroABywBh3CjV", "PwD8BcAAAIiDrXAYACs4MAAA6rAHUwAECwBh4CjV", "BCBCBoQiMAAKzoAAImCqhgAAOrQBJVAACwBhWijV",
  "DU4BOAGAAABPha4MABPhHAMLiwBg5spU", "1UBUAwEUoGIiwBg2spT", "0MAMBYAoAKAMFsMAD9QFiwBg1pmS", "2A2B0EYEYHFaAqYAABh6Sp1",
  "GtgNgdBGBGBxQqYAABh5Gp0", "QBBOBUFQGFgMEigEwBJYBi1GnV", "HAcFNcBgAKzqgthgAf6AqAdABYBiUjmV", "LCwDADAWAAACTCYLYYAH/gLGqAZAeABiXJmV",
  "BxwMAwOGgAASoWFsMADwIBxVQDIAABh2pmV", "G9gdgHADAAwEy2DIAABhZrpU", "G/B8CgGAGBSDIAABhVopT", "GigCgUwTAYvBgAUoly",
  "8A8BoEwEwMYqUuwwAJUBjZGqV", "1YLQLQIMAMDgwuwwAJUBi2IpU", "xwCgMKA4YBgvAYdZjqA0JApkWIpV", "HGgYV4B14BgAAjMClCIAAA7NAHXXYoDQ8BjWijV",
  "0MAMBYDAwAAAkwgAB5EAsa3YoDQ8Bi3Jl0", "BgGBwAAAKS1wMABSWGAAAJUIAAeTAOAAAFCG7DAA8BiaJl1", "aMAwOCrDAAAEuEAAPKgHGW7DAA8BiWpl0", "BoYAYCwCgCgUGC2AwASEFbDAA8uAWDAA8BhZJmT",
  "PgCAMAMBhiYkdzAA8BiaSp1", "N+AIAwAwGGJidzAA8BiZGp0", "DaYJg1WwDABPHgwdzAA8BiYIpT", "nCPAACczgAATmE2AAE5LALAnAAAmQzWyDABMhMLCRZzAA8Bi5Ip1"]

private def bank96 : Array String := #[
  "dgdgQmwAAmiDAAwBgYUICo4MOt0GqDxl6Sp1", "G/B8EJsAAJ4hgBgMMSso4MOt0GqDxlZGp1", "GwiwAAmQgAAJkNMEwAAAJ8K2AYAJ8PBg4MOt0GqDxk5opU", "NhFgABNhZawsBFIYMOt0GqDxkVopT",
  "2kgSBbAYAJDAjCgAGnCACOt0GqDxjyDkS", "BtGBgeCgABA2Ad0GqDxi4Hnx", "G0wwdAuqDxhzmnw", "wB0AeMMTQMUKCmgEABiZvqV",
  "BoYA0BDQAwDBwiimgEABiYnn0", "GjgODA4FhSmgEABh4rpT", "+A+BYSFQMSYqBx5hgHgQBizDqV", "Ddg2BYNwBgAAHeoA3BhgHgQBiWCjU",
  "B8B8CwEGLMkOPMcFlhQBjYGqV", "2DYFg3cAYAAACiPgAAO+QBuPMMAEABiaCjV", "G+Hg4dAYaiAAA77AGIMMAEABh4CjU", "0sClLAcEwIwMAEABhZOoz",
  "04DgoWCYEABg3uoy", "NFgBgFgOJQEABg2qnR", "cBwBgY0B0gYGBBBggDzABiaHn1", "BpwHAGB0gYGBBBggDzABiYHn0",
  "BuwWwFwHC4GMQgDzABh5Ooz", "3wvA0AhoEzzABhXDoy", "9AY2NKA1wBwAgeCwwsACWApi5ooV", "NagGNjbgJwBgGCcsACWApi2pl0",
  "NY2NcAcAIHgssACWApiXooT", "iBrAesBmwGuAwEBhiGsAOUApi6IoV", "BqIGsB6wGuAwEBhiGsAOUApi3ooU", "LAxgPGAyYD2CWCgQQQawBoApi2DqV",
  "aKA7AOwDIEQKwCsthgAfZAIAACZCawBoApiUomU", "Bp8AfAJAAABIQWWwBoAphxijT", "8BGA0YDkDgkYVA4kG0DQQQBjXmp1", "GsMbGcHhIKgWG0DQQQBi3ooU"]

private def bank97 : Array String := #[
  "Bp8AfAbgAAAScEAAcHwA2tgAQQBh2CjT", "TBYdhzBOBoGBwOAgwgkDABi2pl1", "NqAWAFgKgTgPsBcCWwwAPygEwgkDABiUomU", "sALAHwHYBg8AwMAAAFJMoawA6wBjaIoV",
  "0cAcBED4GJAwwAAAoioawA6wBi5ooV", "CoKgFgBYAkCIOwNlsMAD9YBAAATYVDWADABiUomV", "NPgD4Al3AAAAkMCAAAnQjAAAOFYAYAABMwTWADABh5ijU", "BqICIHQAAASKB5TAAAcLQAyi2ADABhYCjT",
  "NFgBgAABF4EWAjhTABg4qnS", "LAtA2C2DjhoMtCQDQApiZuo1", "FoAYD4AaA3AGgPAAAcMwA2iWSAGABiXCjV", "BpwKFA0BxgYEEWSAGABh2Hn0",
  "aaB4XgQ0CZSAGABhXLoz", "HBEAwRAkOgAAATlwEAABw5ADaKDYAABiRijV", "10B0AcCRAAI7AtAigqAAApiWspU", "DgiAYIgOC4GAAAnjICAAA4egBtPLoAABiRijV",
  "2A2BsAAAURWCRAAI/ArBaKOAAApiaNpV", "14HgtXCRAAIggLhKOAAAph4NpU", "YDAMHEofBIgAEQwEw8FKWAAQBiWjpV", "0+AGA+A3AAAAT4QABxFADKqWAAQBh2CjU",
  "WDFgIfBZkhwpTwcBQBi4GqV", "B8AMB8Bu4AAACZggAAFEfAAAcSQAwAABQhUpoAABh6CjV", "1EAwRA6AAABNQdRAAAcSwAzKpoAABhYCjU", "GiwAwAAAiaAiwDhOLoAABg4qnT",
  "BvgAACJ4DaAEKAVDmy", "aOAYIgo4BEAVGnR", "DOAbOAbCwc8CQWcgailjg15gBj2IoV", "GrBfDEGBwwHiljg15gBjZxpU",
  "a4WRkMGljg15gBi4mpT", "aMGqBxhDg15gBiXMoy", "YDBgNMDcBYDWDYXAywM4MAAcWwAyiimg15gBjxijV", "BubYGnAZh4bBSimg15gBjZxpU"]

private def bank98 : Array String := #[
  "1N4NgQ8KfWgEABiYupT", "BGRvAUHYWBghgwIY5gHEABjXsqV", "GvgPgAAAJo+FhYCFgY5gHEABizjn0", "BNgHNgHME4BIGAAHk4AnA4WMfRoEABjWpl1",
  "bNAc0BgAAS4WOSDlsMADykAcMfRoEABi0omU", "C2AaMBowGsBQbwYUHYAADjSAGEMfQNEABjXijV", "JwGnAYAACdCAAAURriwsNAAAKEIhj2AEABi6Hn1", "BqoGqBgAAJ8OtEccMpj2AEABiTmn0",
  "3wEUAACTgpgRhj2AEABh5Ooz", "DRCRVgmEEABg3uoy", "2sAYKwKhrjAARGBEABg2qnR", "IoB2GB2QGIJgeMJA4IFAbGABjTmn1",
  "EUA7A4PKIsONIcEBgGABiYHn1", "G5lgZhlgciAARxWCYoEBgGABh2rpU", "a0AwOGsFhgGABhXLoz", "BGA2wMw8g2wMjYsMEAGABh6Rp1",
  "1GA2wMw8g2wMjYsMEAGABh4qp0", "OIAziAMAAApIaAYwcawWKeKAGABiWrpV", "OQDOQDAAAKIhwGRsiAAREFYJghRQAGABh3tpV", "3VYJYAAAE2HhcDGJQAGABhZuo0",
  "BrhOFKQ0CZGABg5Ooz", "JgTIA0yAOQDA2AsCySRwAWApi2rpV", "Cg00A00A6DDZEAAjIKwVSCAAWApiXtpV", "Bu4HbgZQY4A4BwWCAAWAph2IoU",
  "CdEgAEyGgQACZCNAY6iQACZDQgAEdBYOB7AICgApi1GqV", "RgNhGA0eB4MY1QVoAAAph4GqV", "28B4LwAgAAAToc1cAAByTADoAAAphRijU", "IwGwjAcgm8DwIwQoQAAQBh1GqV",
  "G3gPBeAkAAACYg4AAOS4AZUQAAQBhWCjU", "dgPYN2AxgGAUDMAAA9bAGYONFAa8ABiWpl1", "sF4DwXgaAAAmoOOAAA5NgBgAAChDooDQABh4CjV", "16A3oDMJgyJEAAisCsEwQoDQABhWrpU"]

private def bank99 : Array String := #[
  "wqDqDJgMwIkQACLQKwTBCjB8NhujABk2rpV", "vAeC8AAAAojoAACdg4AAAUYXAAAcoQAwAABThUYPhkGjABkaCjV", "NyCQyDUAABPQUpaAAByjADCKYPhkGjABj3ijU", "bWAMAAAIzA1gXitcYACKoCPhkGjABjYqnT",
  "NrAGAAAEagZAAARXARkGjABiVqmy", "bcBhcLcE1xgAIsgOjABhVGnR", "DATAzLAOsLBtDAARnGJeBgAUBiVjqV", "BvgWBjXGAAiiAACKIMAGAAAHt4A+BgAUBh0jl0",
  "xYdBbwWGBgaGAcvDQCwBiWIoV", "NPALA2uMABEhMAAA9zAE4FfDQCwBh2Jl0", "B4MwPATA2wDBhhJeAjgABiVooV", "GDwNLA2uMABGhAABGhAAAKImAAAe7gCcAAABQhl4SAABh6Jl1",
  "biQHBtcYACPCAACPDqwAAHvIAqDL4SAABhYJl0", "GnAqAmESAABg2soz", "ccRwH4QwYwawaKSA+AABiYnn1", "BswA4Bxk12YACaMMBpgQwGYMSA+AABh5upU",
  "HwXA4cXAEHQQAApNGZYeAABiZxqV", "aEGhQRoUEAAKI0ZYeAABh4rqV", "aCBqAAAmw0JgRhYeAABhXto0", "GkQHGTXZgAJ0LwawTGeAABg3upT",
  "BhwB3DBtgV4DC2GAB8SAImAdggkuAABi0omV", "BrHGTXZgAJopgRhggkuAABiYOpU", "FwRk12YACeMZNczAAUlMCMMkEEEAABiYOpV", "24AAAEyFVMCMMEEEAABh4No0",
  "SBsYAACbCkGmBGGWWOEAABiYNo1", "XAAAAURjJrswAE6GMmuzAATkHUwIwywwEAABh6OpV", "N0NYya7MABPhjJrswAE7BWCYQwEAABhXLpU", "DYya7MABMQRFEKMMw+HDEAABgzjnz",
  "EUAwSANjLgPiMqNd2AAnMZUa7cABMwaUEQOAABiZLqV", "NjJrswAE0Yya7MABNQYya7MABMIFMCMMEQOAABh5upU", "EZNdmAAnjGTXZgAJuDGTXZgAJjAxk1zMABSUwIwwwZAAABh5upV", "DQAAEyEAABOQQAAEygVUwIwwZAAABhZto0"]

private def bank100 : Array String := #[
  "ExCMmuzAATsEAABOwTDow+OF4DcECgEABiTjn1", "CkAABREAABOhAAAT0EAABNIHUwIwxxwAEABh5to1", "N1jJrswAE+GMmuzAAT8GMmuzAATWBWCYRwAEABhXLpU", "0RQhWhVgmEEABg2roz",
  "2sAYKwGuMABH4Goa4wAES4BEABg2qnS", "NrAGCsAEFiDIFEABg3Kmx", "CiwsGkA/AQzBIDs0YAVEgBjTmn1", "mBSA5gcKsNyzUgCEgBi2Hn1",
  "mBweQDrbCwVyQdWAEgBi5nn1", "Cw2wopXjjVLNWAEgBiYHn1", "DVglgNA1wMYtWAEgBh5No0", "lOnAABSaEAAFJ+C+D8DJzLDQEgBi4tqV",
  "BhmGxoSpgAAUR3KLLLDQEgBiYrqV", "JTwAAKYgAAFMVglg2JAAIiCuBjFZIAEgBh6No1", "bKeAABQhJXCcIkAAiYLQJlIAEgBhWro0", "BtYAwAAAioNYDXGAAiqAzXGAAitAMgBg5KnT",
  "BoDGgMoNoMwo4wAEXBWCpxxwAWApi5OqV", "CVKAABWY0nJrvMABWdNAqBrjAARZAQAARZAeDAAAPwwBnPAAWApiYpl1", "vAeC8B4AgjJrswAE8QAAE8dcAAB0DAC5YAAAphxijV", "LwHgvAeBIIya7MABMhAAATIQAB0FADa54AAQBh2CjV",
  "HwPw3wPwzAwa4wAEXwEAAEXwFgAAPyQBsCHDAa8ABiWJl1", "C8B4LwHg2MmuzAAToQAAE6FwAAHQkANq4YDQABh4CjV", "GQSGQSGxk12YACfCAAAnw60AADoWAGJXBAAABhXijV", "NrAGAAAESgawGuMABGUBoya7MABMQWuMABF6ARAAABg5KnU",
  "G1gDAAACJwNYAAAIzgMYoAAIvwCAYqmz", "BtwGAAAIpA3A1xgAI0gM1xgAIwQCAVGnS", "bcBgsLcFYLQwKAVGmx", "G4cBwAAGweADwVgKAWEkQ",
  "KwDLA3DmA+YDcMwaAAAdFwAxDl6Unw01QBk1ijV", "GjQA0AYDBUEl6Unw01QBkZMp0", "BwBwHBgAAApK2AMAFJsKkUnw01QBj6Sp1", "0cAcBwYVsKkUnw01QBj5Lp0"]

private def bank101 : Array String := #[
  "PDwcMwPMDcMwiAAAdHwAxCjnoAEABi1ijV", "LwLwJTwAAKI6tgBgArPYFJxAAFEbBSQAEABh5Op1", "OAOAsGqrYAYAKo2FJxAAFMaUcQAEABiaSp1", "DSwCwCVwcEwIwcQAEABh5upU",
  "04DgooWCYEABg3upT", "NFgBYAYOOJQEABg2qnS", "IOCwMsDocPMqg3DzuOAGABi3nqV", "GnB4VB1BxwMZBDuOAGABiVnn0",
  "b0HQGAwMgESOAGABhXMpT", "+D4AAAE5HAHAeCYAAAhoK2GAB/mAKKP4Ae6wBjVpmV", "QBAAAAmiUBQSFhrAAAQ8FbDAA/1AGhR/ADzABi0mmV", "BMBMC0C0AAACVCtgBgArOqP4AGABiVDm1",
  "G7BsEAAAmQrYBgAmQ8LgYxP4AGABh5upU", "Bvh4TKQ0CZGABg3LpT", "QeFFBgMDhxSBgNwA6wBi3MpV", "NkBwBwCwMWCYRwA6wBh3up0",
  "8PCigwlTAAApIwOHEIAA6wBh2DqV", "GyngAAURVHAHAeAYAAAg0CthgAeAwAo6wBhVpmU", "8BAcAcBYMsJhJCQNDABiXup1", "NHAHAeAYFQAAhECthgAeBwAo4OADABhZJmU",
  "X4eFKmAABSWOJAQoQAAQQBh5MqV", "JTwAAKIgAAFERwBwHgGAAAAoQmAAAQqBWwwAPBYAdcBAADABhaJmV", "DZTwAAKY6lAUEgYMrAAAQuBWwwAPBoAaDABg0mmU", "dgdgKGofgMHQDYADAApiTjn1",
  "cBoGaBsbHeCaPgAAAph2Hn1", "bAbAtWwAwAVmggAEkgVwJRAAAAph4NqV", "B4HghEYAAVnZWggAElgWghAAAAphWrqV", "DAMBwKEYcUEAAk0C0HhIAsAQBh2jqV",
  "DAfAHwEIjAACs7uAAAAn4IAA6rgBlVAAAQBhWCjV", "GA+APgNwAAAEwgdWwAwAVkAAdWQA2sgDQABhYCjV", "BgiAiBCIwAArO9AAAAmMCqAAOrYAYlcAAABg1ijV", "baBaAAABKoFbAGAChgmKAVDm0"]

private def bank102 : Array String := #[
  "BosALADAAABK4HjiOF15gBh5KnT", "DRwBwDDIUgi15gBh1GnS", "nABgODAMIBguBMDrATQwceABi3MpV", "CoAwOGAzDdBYO4EkMwceABjYMpV",
  "0jAMMDpQDww6YO1DTwDkMwceABizjn0", "0UDCDmJCyEDMwceABiYIoz", "G6CwYAAQXAVsMADxaAFQHAceABhXJmS", "UGBgcDgwkcDl+E5AeABj5mqV",
  "0oCgGCE2uWzeACSLFl+E5AeABjZMp0", "BwMDA4KQAAFJIjgEeE5AeABjZGqV", "DVQgCAYISwAAkQsWeE5AeABi2rpU", "BgaAoDQKEWuWzeACTDCOAAEmGYLQDESVZAeABjZIo1",
  "DVAYFYSwAAlQsWSVZAeABi4rpU", "DQlNrlsx4AKTKcItctnvABSTCU2uWzHgApjCbXLZvABLhyQR5ZAeABi5Mp1", "BqsImAAFETAlhLAACQg5J5ZAeABiZrpU", "bCLXLZvABIwWuWweACRgjgAABCkBWwwAPH4AVAcBZAeABh3JmT",
  "BsI4AASUFRTgWwYAIVgIAAeQQAqBweABg2ply", "BNOghgQKDqQQAABhaSp1", "1NOghgQqQQAABhZIp0", "NKDKDoTAjAQAABg3upT",
  "LgeGAYAACcjBjB3WMGKBngfqPYAABiTjn1", "0sgDcMMA/BnANMDQw+AAB2JACGBqPYAABhxijU", "biwc8EoHZCBvYAABhWIoz", "CTAzBwzgGBg3AOTgigCwBi4Io1",
  "C1YMwYo1Aww6A5OOACwBiZoo1", "DWAAAE8RQNwLAwAAh6ArYYAHlMAMuAZwOOACwBh1pmU", "eHgFAbgwkxAAE+GpOSSAABiZOp1", "YAAATYdcCwMAACTggAAFETAAAIAQCthgAeVwAy4BnBJwwAABh6JmV",
  "3AAAE6Gg4MAACUg6sAABAGAVsMADyyAGaA1BwwAABhYpmU", "DVF5UwIwwwAABg4OpT", "CgHgAACbgjBjB0QCAGB04BuaJYAABiTjn1", "wMHgxjYTYAATRmIAAnIOY55YAABh6Sp1"]

private def bank103 : Array String := #[
  "NYYkEyE2AAE8ZiAAJ2CiOYIyAEABjZLp0", "HwHwAAAE9BSgNKA7CwcLBRzBMA6iwBkTjn1", "oMoMAABPwUwNMDrMTVHMGwCiwBjzmn1", "WYA1mAMAABOhaBJsCYRRzBMHHgQBkWIoV",
  "HBwAAAKEJwAAASSBVMAAAgTAK2GAB5pADpwKOYJg4EABj4JmV", "ooAAAKMMIjAACs6oAAASWB1YAACBUArYYAHmsAKgo5g2AEABjUmmV", "GwiwAAmYIAACZggAAJnA0qYEYY5g2AEABi5upU", "bCLAACagqKkKsEwg2AEABh3MpT",
  "G1gVgDBELUNcMABI8BEABg2qnS", "CYMYOgwODUgOblsHgAlKwVGAGkgApiXMp1", "BuMB0GBwakByEAAkisFWkgAph2rpU", "CiAogMo5bB4AJY0EAAljChgABSXkAEgApiVGqV",
  "mAwxsBsCYDDYUMAAKIqkAEgApiYmqV", "BYMajwPBYMKwoYAAUxkAEgAph4GqV", "beA8EImAAFCElODLwHgAAHbsAMgAphRijU", "wywOgwODZA5uWweACXCsExmYAaeABh3Mp1",
  "GpYB0GBwbIHIQACQgrBMZ6eABhWrpU", "Z51BRy2DwASMGggAEjBhQwAApLyAH+ABiVGqV", "CwYTTeB4LBjYUMAAKIyAH+ABh3mqV", "vAeCETAACmIAABTHTgy8B4AAB3FADAAAFGGQAeABhaCjV",
  "BuQSEImAAFCElUEyCQAAHccANS+ABg3ijU", "G1gVgDAAABKwZGuGAAlSA+ABg2KnT", "zLAywMw+JCAAS0FYJghRIAGABh2rpV", "a0DQDAyARZIAGABhXLp0",
  "DGAfgHgGHgGcAAACeIhgABB2AVsMAD0iAE4PXYAGABiZpmV", "YawLBauBjF5wAGABh5Op1", "DaLB6A3oDoiYM4MhwAGABhVnn0", "DDYYUNKIAAFJIY4gxYAGABh5oqV",
  "CiKwLBaAAAUYeFwMYvAAGABhaOp1", "Burg4VKQ0CZGABg3Mp0", "NYD1gOVAQWAFgJhPAHAWApiWIoV", "JgmAwhEYAAVncAAATUEwKAAAISQC4AAWAph0mmV"]

private def bank104 : Array String := #[
  "JpxwYsALAaGhMOAYs1oApjYIo1", "BMEwGG42A2AwYJYAs1oApi0GoV", "vAvAeCERgABWdAAAKMOavAAAO8YAXAA1oApiRijV", "BcDXA3DMDAAABPQaNgAAIUQCthgAepwA2ChYA1ujABi4pmV",
  "C8C8B4IRGAAFZ0AAApw5Q8AAA7zgBpABujABiXijV", "TBMBhJgHDAbYBgmeBZZoQQBjUGoV", "CYJgMNKDMAABMYEwUFsMAD1aAGwBZoQQBi0mmV", "C8C8B4NQAACig5rwAADvaAGZbAFmjABiYCjV",
  "GQZBIQiMAAKzpKAAAUcFJAAAd7wA1K4AGjABh2CjV", "BtYFYAwAAASDAQAAE0gaRWuGAAkRAOjABhZqnU", "G3BcBgAABIUBWFmuGAAkTAOjABhVGnT", "bWBWAMA4LIVAujABhVqmy",
  "Dw4EBDLCYTw5goIABi3up1", "BpwVgbXDAASRMFsGACGUAgAB67AClAfDmDgABh4Jl0", "cA4DYTA2wDBhhPDmOAABiVoo1", "DTgrA2uGAAkQgAASIcMFsGACGkAgAB6/AClAfDmOAABh4pl0",
  "EOAMtAMyA1g1sBgAkwmC2GAB7BACnh/AAsBiZJmV", "HAAAAURAAAKENYG1wwAEqEAACVDhgtgwAQ2gEAAPYYAd48PYAABh6Jl1", "DVDVluDa4YACXCAABLhRhbBgAhvAIAAexQAkPYAABhUml0", "UBQWGwmBGGDchYAABiaOp1",
  "1QUBghQwAAojxHBchYAABh5MqV", "BwhgNwOQDOQDPA5CQcDgAAHASADSbhYAABiRijV", "FBQiDYUMAAKENYZNhYAABh5NqV", "GBg8GohChgABRhswVBYAABh5yqV",
  "awxIKksKGAAFKGRFBYAABhZLqV", "NhEwAApw8pgqAkRYAABg2spU", "8Kgo4WDsK0EEQAABiZrqV", "CwmDZTa7GAAojKbXLZjwAURTAjBjwEQAABh6Op1",
  "DeLCU2uxgAKYym1y2Y8AFMVgmMEQAABhXup0", "F5BkBhRAAAoQwoYAAUmSzAQAABh5MqV", "EGhoUEbChgABRGvAQAABhZLqV", "2ETAACmOtKtgDABShTAjAQAABg3tpU"]

private def bank105 : Array String := #[
  "CU2uxgAKTKbXYwAFOGU2uWzHgApwpgRhkh+WzwEABj4Op1", "DNlNrsYACiMptdjAAUEGU2uWzHgAoIKwTCaeWzwEABjaOp1", "3UxVsAYAKGCmBGGeWzwEABi4NpU", "SnCLXewAFJlNrsYACkym12MABQhlNrsYACigym1y2Y8AFFBWCYRSzwEABiaOp1",
  "GwiYAAURVZXFWCYRSzwEABiWrpU", "bWBWAMDXLYPABKoFrhgAJVA1DXDAASkgGzwEABh2qnT", "BtYFYAwLYDABK4G4WIlgXwEABhXKmy", "UDLAywMw+KOGAAlKwTBGnUGRwEgBj3MqV",
  "J0wAAFZ1oGgMJCAASRZAIkUUGRwEgBjWspV", "LAsFq2AGACsrgYxadSxwEgBjZtpV", "nTAAAVnXBwlZCAASIWgTJRSxwEgBi2rpV", "NrArAGAAACTC1y2DwASBAWuGAAkCAzXDAASqgFSxwEgBiZqnU",
  "KwKwBgAAAlQtctg8AEgwFrhgAJBgNKbXYwAFJa4YACVcAmKWCAABiZqnV", "BtYFYAwAAAS4VsBgAkKAgAASFAZUAACVkAqWCAABh5Km0", "G3BcBgAABIQWuWweACQ4C1wwAEhwGa4YACVsA2CAABhVGnT", "24LgMDFWwGACRICSC10CiAABg1Gmy",
  "3DgOAAAIFYArYMAECsAQADc5AB4AACBVACAYEkR", "BqKCgWgKAAbnYAJBXAKAVkkQ", "GrYYAHwUAMFAKAAaSMACASjjv", "BvHAABufgAgAGklAAiKAKAWllO",
  "GkEaCAKScAKATFlN", "G1ZkAKAVhks", "G0ATBkr", "FsB2BQwWD4EKHBYlUv7IvcgeKBLaQp1",
  "G2wHYFDBYWCKeGxapXc5L7iD5Rq5Po1", "Bt4HwUYcEKHBYlUv7IvcgeKBKZQp0", "0OAsDgLDwocFiVS/vhvcgeKBKXuoT", "Bt4HwUYcFiVS/vhvcgeKBJ3moy",
  "GA7Cw0KwIisCQZwA8USqX98N7kDQqBLZIqV", "DbDYFDUOImA4KBA8USqX98N7kDQqBLSDkU", "GWAcsBsfGMBAjFFDKDDiiVS/vhvcgeKBK4IqV", "aLAbGxsbgiAiIErQIHiiVS/vhvcgeKBK1kkU"]

private def bank106 : Array String := #[
  "pMI4AASYSYBMCrAwMUM8INABjZvo1", "GqgAASoSYBMCrAwUM8INABi5PoU", "bCOAAEuEsBYK4YM8INABiYPoz", "NEUsBYK4Y8INABh4voS",
  "GtgWNgGDgINABhYOnx", "NeCR4GNABg3Gnw", "NkOC4NABgzjnP", "BwGGYcwbBMFg0F4EkjJLWCEABj3kkV",
  "GyYByYBuwHYZg4WEgoEOsaTPYWUCsQCygTJLWCEABjVFl0", "DoG4BuAZgOgAAAKTaBweAhkltAgDxjyDkV", "Hgxsdh4AAAFEbDIOMgtEMktoEABjVkkV", "DTDMOYK1GAwMktoEABi4On0",
  "DVg5gGCGAwktoEABiZNoz", "2wMIwYtoEABh4Noy", "G5gIjYDChoEABhXMmx", "NsKYYEABg3Inw",
  "XAXAsFQNUD+BMCqxikpADDxj0GqV", "GswDMBfB8EwWBweBikpADDxjSDkU", "MGWBlgZqAZhzBB9AAQxpixikr0AYBj3Hn1", "BswTAcC4F4GGGSpikr0AYBjYEkU",
  "FhYKAAABSXwGAAKS0GQIwkAAAUxMUlIAYBi6EkV", "2wsFBVoMgRhIlMUlIAYBi3kkU", "BowZgZgAABDhmwGM4UlIAYBiZMmz", "aYbBsAAAQEGeDElIAYBh2Dmy",
  "2YJgWBDgWIBYoDIAYBhVFlx", "CwGwGaAxaEIa88btWDABkXtqV", "DagWgFoAAAIODGBDHnjdIDABjWLm0", "bUG4G4ESAAhIMYOHjdIDABi2Koz",
  "FzgY4HYdhmoBsZow4ZjLMdIDABj0GqV", "0OA1Bg1AM1ANYNQSwyAwzLMdIDABjSDkU", "TBMAAABSYSUs8AIeDB8lLvACHg3AinkydIDABj1mpV", "UReDeDGCwjDWBU8MdIDABj6LpV"]

private def bank107 : Array String := #[
  "NAAAKYyHIZhxMK4p4IIgDABjZrpV", "BpLuBuAMAAACdDGDh4IIgDABi5qo0", "BvQdAYcsxQIIgDABiZKoz", "2YJgWBQHAWIBbYCIgDABh2lly",
  "bMEwLA6Bwsh1DSb7C3QFapALdATABg2FlR", "B8BnwHdEwQIACDQNTBggDA8BiaOoV", "GnwGfAdEwQIACDwNTBggDA8BiYuoU", "Oo8cAApN3MDn4ABCIGD6AAhECYHAAAAUkxhgBA8Bi3Hn1",
  "BwPgM+A7mCD6AAhMDQAABRHWDGKAA8BiYOn1", "04HwGAAKY6rgXgZUGKAA8Bh1kkU", "NODODGCYIiAAjQxh4MKAA8BhZLoz", "BqhmFhEQAEeGYEM8Bg3roy",
  "cKAUAzCwiIACIgzChjkuOABABi3ro1", "3cDcDYMOCU8AAh0DsEuOABABiZNp0", "UmMmAACk7gbgbBhwUngAEPgdgEOOABABiaNp1", "ar0HQeCKF4OOABABh4tp0",
  "NKAoPg+AAAIBgMYcOABABhWKmz", "KwsFwFwKgQMDLBPAEgBiWjqV", "aUBQagagAABAcBAABHQXQBPAEgBh2Gm0", "VhYdB0HwSMWCKABgBiWjqV",
  "MAwZgZgAABAsBAABEIEAABMhbAYAAAKI7YJIAABh6Mm1", "0wMNg2AAAIGgIAAIjAgAAJsLwZqJIAABhWDm0", "2YJgWClAABHoF0ChZDqGk32FgQCtUgFgQDIAABg2FlT", "2YJgWAAAETgQAAR+BkU4CHWNJnsLBgFYgFgwCAYlly",
  "2wsHBIUEFUCHWNJnsLCgFYgFhQCAUFlx", "aqC3HDwAAB84CAXnnQ", "bEESFIKAWnnP", "bWDgAUjju",
  "GoAVGmN", "B8FwaGYY4XHpHqbh0ulFKQBnYNo1", "GqGMFEYPUvgA1G4JHqbh0ulFKQBm4Ln0", "BuAbUBvQG7gGLAdhnVhhkgwm4dLpRSNQBn5Hp1"]

private def bank108 : Array String := #[
  "G4E4AAABRHTCycDJAjsPjcrjABmaNo1", "3oKg1YkqJAjsPjcrjABl3No0", "G7AYRhmwESBAjsPjcrjABlYHpT", "DTCYNgIcNAIDsPjcrjABk0jjy",
  "DSgSMGqXwAaIIgPjcrjABj2Lmx", "BvEw9S+ADTB0DcrjABi3Lnw", "1S2ADVBQhYgFoQCrjABh2llv", "GgAGuCIULIdQ0m+wtGAVqkAtGATABg0FlO",
  "wKDPYDyYMpBMFSweABj5qqV", "VA2uDgsMFSweABjXto1", "NcEWgNaA6JgoLAMFSweABi4wp0", "CYGcB5wG4RgOBMBYIIiAeABjZPo1",
  "1iM3wa6+AAojlAahMCgWAIIiAeABi4Kp0", "YRm+DXXwAFJjN8GuvgAKY6geoHRMFBYDhgiAeABi4wp1", "aqS6geoHRMFBYBgiAeABiZvo0", "BtMWAiAeABh5OoT",
  "IQAQIQAQGwNgcpdgA4wVLMAHGCAAakCIRAtUgFtQC4IIAKgSBjTllV", "OwBsA7AGwGwNgODgpYAwArOuCGAeABiUjj1", "2cAACeMZ4AAJ40xYCGAeABh5OoU", "aS0xYGAeABhYtnz",
  "bWceABg4uoS", "bWeABg2jnx", "a6AAd4LlLsAHeDwYeABg2snQ", "jAdGAf4H4EwSUuwAcEDMSgANuB1RRwKASBjaKpV",
  "amB0wGCACBYSUuwAcMDZKAA3IFRRwKASBi5qpV", "NHA0cA9g2AAAcUCpbABuwLg4EOsaTPYXHAKxALjgFRwKASBiZll0", "0oPw8AABxwKlsAG9A0UEOsaTPYXJAKxALkgFwKASBh4Flz", "0CABA2DYFLMAHJAgAG/AiEQLVIBcsAqASBhTllS",
  "CwsHBUD8PAAAcsCpbABoICwpYGAEpIdY0mewuaAViAXNAKkgQGAWBi4Fl1", "WFg4UeHgAAOaBUtgA0MBUsAYAVlSwMAJIkOsaTPYXPAKxALngFSRYV4ABi1Fl1", "LCwcIRc8eAAVnfDwUswAc8CAAaKAqgAASxWQ6hpN9hdEArVIBdEAqSBB4ABiVllV", "Bv4HwZgZgODHHDwcSBB4ABh5npU"]

private def bank109 : Array String := #[
  "GggBBsGwUYQRICB0NhkKDxkzjpT", "b2BsGwbA4KWBgBKhpR0NhkKDxkUjjy", "kMSAxIDBAywopdgA64GykABpoDZRxw+sMiyTxmYqqV", "BGagAArMJyi578AArO+HgAAOyBUtgA08BooIdY0mewu2AViAXbANlPA+sMiyTxl4Fl1",
  "GgQAIAEACBsGwKWYAO2BAANRARCIFqkAu6AVPA+sMiyTxlTllU", "QAgBACDYNgowgiQUp4H1hkKDxlTjqV", "3sDYOwNg0NBwUsAwAoiqp4H1hkKDxk0jj0", "BoAAEqFz8AAgMDTBh4H1hkKDxkYtnz",
  "G8oAAQKBpgwH1hkKDxj4NnS", "Brn4ABA4GsYH1hkKDxj3Nnx", "GpC1jFhkKDxi3tnQ", "DQABxICpZgA4kB8GOOBkKDxiXMmv",
  "aWCiGEEKDxhWKmu", "LguC2DYMcE4kOILAWBi6Sp1", "DbguC2DYMcEkOILAWBi5Gp0", "aGAGAg4A4HBQOILAWBiTjpT",
  "DYDYAwHAWBWMMWbILAWBi6Sp1", "BrYDYAwHAWBWMWbILAWBi5Gp0", "BqYCYEwMBwa7ILAWBiXHpT", "dgdgU4AAE5m10YACczCAATmYLgUUZILAWBjZHp1",
  "NgNgDAWAWBMIABNGs1hSRILAWBi6Sp1", "NTATAgAAE8WuDAATxYGA4AAAE6GRILAWBiZnpU", "GrAsES4YKHLILAWBh2npT", "2YJgUPDw0LAWBhUjjy",
  "GzBMC4EYPgAN5AbAWBhYKnx", "BthYNBPgAN7AbAWBhVHnw", "NdAdAAAN9ARBZDqGk32FhIA2Bg0FlP", "FsBbAdgVMFgKigg0YABjaQpV",
  "G2wFsB2BUwWDigg0YABi5vo1", "beBeB8FWHCgg0YABiZwpU", "beBeB8FWAg0YABh3moz", "aHABwHBgYPhgAOOB0YABhXooS"]

private def bank110 : Array String := #[
  "6BwUGDBYWFOAdlIADRIBdchBUACTxkVqqV", "BrgmAmBMFOAdOAYABosAvQC1SAWLgDchBUACTxjzllU", "FJlOEfAACkrAsFgEAQKWwAaNANCljAB4gkOsaTPYWMgCsQCxkAVBBUACTxjaFl1", "GqrAsFgEAQKWwAaPANCljAB5gkOsaTPYWNgCsQCxsAVBBUACTxjZFl0",
  "BwuAoCgHAHA4EBB5UEHwADxjzjqV", "JgDAMAwHAxxxuiUEHwADxj3HqV", "sBgYGChuEEKiUEHwADxjWnqV", "GmCwKCh4eClgGAFCElUEHwADxi0jj0",
  "CkkwBMAmBUI4AASMEYDAxQzwADxi5vo1", "aqTAEwCYFAAASUEYDBQzwADxiZPoU", "aWAWAsFQjgABJwTBgzwADxh4Poz", "DSwCwFgqRTBjwADxhYvoS",
  "BrYDYDHHEH4ADgQHxg4Inx", "14Hgwgjxg0Gnw", "Bvh4AADhQFSxgA9IFIXxgyDkP", "CwWBTAMYFMAwADU4BMMWqQCzMAXEG8cK6w8Bk3FlV",
  "N1gPWAzAweBM4oEG8cK6w8BkZoo1", "aoawKGYSwGGSG8cK6w8Bj5sm0", "E8GcYFoBloB2RwYWG8tZTA8BkTjp1", "asAwKtcDAAURAANXgHFkOoaTfYWdgCtUgFnYAm8tZTA8Bj4FlU",
  "DhCSgABSTAAAApIAABTFrgYACmIABrEAsIsh1DSb7Cz0AVqkAs9AE3jhTA8BjaFlV", "1whJQAAoiYKkoABrMAsIsh1DSb7Cz8AVqkAs/AE3jhTA8BjWllU", "bMBhMCQODhkFHjhTA8Bi0jjz", "DZgmDIwepfABrcAuDhTA8BiYLny",
  "acHwfAAAOZAYAAPUFTA8Bh1kkR", "bYWCTD1L4ANdgFTA8Bh1jnw", "NUFBS2ADXoBIECHWNJnsLSQB8Bg0Flv", "EX4ADnwGD8ABz4C5+AA58BegAOfAWPwAHPgL1L4ANfgF8ABr8A+fIwQBi0Gnx",
  "B0HGhlhYTwHZSAA2CAdEy0cASBjZqqV", "BvoBwDAMEuAcuAYABsMA+gKWMAH4rVIBaeALky0cASBjTllU", "NsLDwYkpfABsUAqEy0cASBi4LpT", "UBQbgXBcFwTBMNgANjgFSRmng4SBj2Km1"]

private def bank111 : Array String := #[
  "0OgGAYGuAwAFZ0AA2SARBSxgA+hWqQC1UAVNAoASBiTllV", "aAAAnjGT4eAAJ4jAMHwfApbABssAuAAAfwkOsaTPYWrgCsQC1cAdAoASBh5ll0", "NJTAwCAIFLYANmgGgAAPEEh1jSZ7C1kAViAWsgCoASBhYllz", "DBYNDQeB4MRGND6HgABiZmqV",
  "Buh0DDFwXBQICD6HgABhzjp0", "2CwsLCwmCmGPNUHgABiZoqV", "NsNgcHBjjh4FdUHgABh3Hp0", "ceFFAAABSWuBgAKThBEgAAAUxUHgABhaHp1",
  "DePCihXCCJAlUHgABhWnp0", "bRoZBkDg4KWAwAnw8vgABg0jjz", "dBodBoSEhYWNgANugFzwAG4SBi2Km1", "BkEhkEgMAwNcBgAKzoABt8AiCljAB4wK1SAW1gC5YAASBhzllV",
  "DUDUBMBMCUBEYUHJC/AABiYsm1", "BcDhcDXAYACs6xxw8Cg4oPAABh3no1", "nKNHw/AAFZjNQAAVmdIyfD8AAVncgyBwcFLAGAFcdXFAAABhUjj1", "DQAAE6EYBg2BhiwfDAAEUgVAAABg5IoU",
  "BvKMAwbAwxYAAAisCAYonz", "GmBh4ZnD4YAAi0CAXooS", "BpgYeGZw8KAYInx", "Dfg+AAAcPAIAAfMCpYwAfMDAAB5YCAXkkQ",
  "NCAIAABxEA1CxoKAVEkP", "GqWwAbzAIABvMAkwKAWmmO", "apbABvUA9QKAUGmN", "0h1jSZ7C4MAVkOoaTfYXBgDwAUijM",
  "BTgHYQOAHmqBsVeUEQZDEqiEfKERkF4prXoqV", "2wgcAMBwA5gMBwNwoEgSBktITxQkkBOChK3Ln0", "IKAOwCgOUDAAAKSxU5QRBkMViEfKERkF4pq3Nn1", "GwKAGAoAdgrMEoCLEAuLAFQRBkMViEfKERkF4pqXFl0",
  "0hgDtjsMjANjToRBkMViEfKERkF4pp4wpT", "NtjSDLyhkMViEfKERkF4po4Koy", "DWNGgGCYZGITxQkkBOChH1GoR", "GpMEwOQCYFiEfKERkF4pmzFlQ"]

private def bank112 : Array String := #[
  "LAMLAMwTMFgWDM9gJgOUEGHh4ApjYDo1", "NmAYDgwwIwzYEGHh4Api5rpU", "G2BgoYwTGGHh4ApiVmpT", "0wODmCYGDgKDWIBc2APh4Aph3Fly",
  "CBwA4HADYtjo8ypw7wANApi5qqV", "G2FgYMYwTCI7wANApiWqp0", "0wMAAAJYzAmAcAAAQ4VqkAuhAHwANAph1llT", "F2FgYZpjBMEOOsAR4ApjVGp1",
  "BpgYIcAcwOBQLEAulAF1gCAApiXFl0", "cAwcA5gmAYDA4HBR0gGAApi3Ln1", "GBhKBswAAAJkKFAsQC6kAVHaAAApiXFl1", "DTAwAAAkIOswTAAAAmwpgHAAAEJBWqQC6sAXaAAAph5llU",
  "GsMAAASMGwsKVYFAAAIWCtUgF1oA6AAAphXllT", "GmFYBgw3AKK2Apg4moS", "axcDGOgPApg1GoR", "buAXAHBuAEKpgxijQ",
  "EwGxgHDAdpkHGByGHAZYHOGPDgABiZyqV", "GsYBwwHY0ByHneczAeMBmPDgABh5Kp0", "NhgO4yAOjYs4wO/DgABhWqpT", "bchmBhYDgdrVIBd2ALgABg1llS",
  "bcGPBjgABg1moR", "xwDzCgNNjzagNjY9QPOA/KeCgABiZRp1", "G5QHwUGxRzBxQfQKeCgABh3Kn0", "bCgGmQxxYGx5+CgABhYwpT",
  "amw4OCafgWBigagABg4Doy", "PD8O0YDUOYNLYMPNBDAFxoOBj5vqV", "Nuxg6MNgEUBxoOBi3qp0", "GzBzB9gdgcSgKAOBh3Nnz",
  "QoBwoB5b6QgACuNwabhkVoIYCiAOBjZvqV", "bYWBhaBsNBzAkgCAOBiXmp0", "WAWBMFxYKD7wALOBjXup1", "DYNgMNpgMcDTAzgpQTwALOBi6Pp1"]

private def bank113 : Array String := #[
  "JpgAAjIIAABTEYNRYgF6oAqCWAAOBiXFl1", "BthYGAAACdCSsRwMCWAAOBh5un0", "bxwxy5KGWAAOBhXLnz", "5UAG5UAGjAGEIVygSAYBjXNn1",
  "FuWAG5YAZhsFgHghXeAAYBi3Ln1", "DTAwhYAxDhXeAAYBiWqp0", "BgYQsAeYAABSRglgpPAACWg8OHeAAYBiaKp1", "DWGIcA01TCcCHeAAYBh1Gp0",
  "2HAOHAMAACQQIwTAcFKtUgF8oA+AAYBhVllT", "BBgGwwBwBmEUFIAARWBUHHWA4ABiXLqV", "aBwBgcAYAAItAjA4FAsQC+kAXWA4ABh3Fl0", "HAxwMwMFA4EgcFHSBIABiXLn1",
  "BwGHAZgoDBDgRgABGIE4FHWOAABiYLo1", "jIwAAVnQAARmBVGAAABNhQoFiAX3gCo4wAABh3Fl1", "2HAOHAMAACTQJKMAwAAAJ0MwHAAAAnIK1SAX4gC4wAABhZllU", "bFAcUBgAASeBMDDlsFCxVqkAvzAEwAABg3llT",
  "BrFwMYAACOQMQrwYAYmoS", "BuaGJsLIIAVGoR", "BvQGgKGdBg4KAVCjQ", "G0IAWrnP",
  "C7BgOjA4wO2AQwyZf/nCNApmXGoV", "NhgOGAyYDfAAHovUuYAPR4jDJl/+kNAplXNn0", "wAwDADBgN8BgACkxgcYHRgewCGGTL/JCwgpl3uoV", "GgGAGAYAYMBqxgcYHRgewGGTL/JCwgplYOn0",
  "DTDMNw4wAB7CGBGGGTL/JCwgpk5Loz", "DWNjjAAH0IwTCTL/JCwgpkXLoy", "No6MAAP4ZgmBMCj/JCwgpjVFlx", "C7zAPAzwoxTVW7/HaAgpmZOp1",
  "NsOwwMAipcwAeYMYFYKaq3f4oAgplZKo0", "BGBxgZYHeA+AAPUF6lzAB6gkSihlu/R8oAgpmXNn1", "YAMAYAMDAOGA0oDjAhgzAUUMtQ/4oAgpl4On1", "wAwDADBgOMD1WYIw2BRQy3f4oAgplXLn1"]

private def bank114 : Array String := #[
  "bdmGeBcGErhSgdQAOBiZxpU", "Nu2NINBKKdQAOBh4qpT", "axsbIEVLmAD/BGCYdQAOBh1Goy", "BrkA5AKWMAHhAzBMBipgOBgzFlR",
  "KTXAWBYEzYOJQwcSFABi4vpV", "GmBwZwaljAB5QMwTAwmAcAAAIorVIBYfACYOAABhZllU", "awoaljAB5wNhYYsCgAACOK1SAWIQAuAABg3llT", "DW4BuArAjAAHpAsNgOAABg1moy",
  "YGClgYASkNAA0AUsYAPWB0FqkAsSgBl4AASBhzllV", "BrDAAAEkSQCQAAA9oGwsKFLBgBGhWIBYnAD4AASBhUFl0", "YGClgYASxUsYAPeBmCKA0wAAACkgAAjwrVIBYpADIQA4ABh3llV", "GsMAAASIQAA+IGwsE1gUsAwAoipYMAIiCsQCxWAEQA4ABhYFl0",
  "GGAAAJML4KWMYAUlSwDACkgAB8wNhYLApYBgBTFSwYARMFYgFi0ALpAAABhVFl1", "NYYUsDACVC+AwABRFVSxgA+oGwsFgJQAARUFapALF4AZAAABg1llU", "BrcA3AVgLAwAABLhUsDACXC2AAZGoz", "a6A6BcDhgivAAVGoy",
  "G7gbgFwBwKWDACNg2KARijR", "KOMUNQ5DkpcwAf0CxKBEhm+sAFApj1GpV", "bQ4Bw4BrAsBGwJhm+sAFApjYup0", "NIzzrAjAAHggLDYDG+sAFApi1moz",
  "DRDENSxgA8MBMDCwEFqkAsegBsAFAph1llS", "WAoNgNgLgHBTCh5AAFApi5nqV", "MIrADisANYOcAAeOAjBbOAACSLChwkAFApi6Lp1", "axFwBxcAbhzgADyQEwpwAASxxwkAFApiVnp0",
  "1w3DAADywEYBgmBwkAFAphzFlz", "CHADIcAPP4PglwMckWAB1ApjYnp1", "3PM+A+DgOA4kWAB1Api4mpU", "CFgNuAbgA4CAAAKTYOcaAB1ApjYnpV",
  "2i4CbADJsANSxgA9MBGAYJgsFqkAsmgBcaAB1Api1llU", "EHAHBwB5rAsFsEp4AAFJlPAAApjjigAB1Api5Rp1", "BsHAHBwB5rAsFsCpLigAB1ApiZxpU", "mAyYDYwDUPKKXMAHsgLFnGB27wDQFApi3KqV"]

private def bank115 : Array String := #[
  "NYwDYwDAAATEFSxgA9sBMDBWwHA1qkAsqgBMUoNAsBi4FlU", "KChmBmA+gwABSaQAB7oD4fJijAAsBjVjqV", "J0wAAFbBlSfAAArYLcA3APoMAAURpAABLQdcRijAAsBjVnqV", "BgYPoMAAUxGC2kAAEvBVmRijAAsBjYLqV",
  "YY19BgAChDSAAPjATCVpAABIIHWRijAAsBi3rqV", "GgAASGBfAYAAowsoAAfKAjAMHLMFBijAAsBiTFl0", "Dc86wFgYAAAkUDorYDCjAAsBh5Goz", "NTTuBww4V4MsBg1Goy",
  "N3A3ALgDgxwiFsBg1ijR", "E0yNYFgtgRCBAIAQYBiaRp1", "NoKAOCgDuBwx4MEBgAYBh1GpU", "NECMjrAjAAH4gLDYDBgAYBhVmoz",
  "KwB5YB9gdhvgAD8wF6lzAB+YCROGecDoABjXNn1", "BgwAyDADAwDvcYDjA4YPYHDPOAABiYOn1", "GnBnBgAB+4CMAwAAAJ4zAcAAAI0KxALOIATPOAABh4ll0", "CJDgHDgHWAsDAAABSWwGFFaOAABiYmpV",
  "CLwA4vADAAD+wEYBgAAATYZgyDAABEQViAWdQA+oYOAABiYll1", "DVYoDigO4HDAAACmLwYoYOAABh5mpV", "BpK4bhqWMAH/gIwDAAAAnwzA4KWDACKgrVIBZ5ACYOAABhZllU", "BtHRqWMAHgQCYGAi2FClgwAi4K1SAWewAuAABg5FlT",
  "DiwA84DWBiMsAAE5jJS8GAE5bABgPRykigABi4mpV", "0oEVAioA7MBykigABiYun0", "NjLAABPHXgAAPDgEwMLAOAwAAR0FYgFoEAKkigABh1Flz", "IMA7TYmQAAnM1LmADxIBMJjjNS8GAEyFxSlgAYBi1Dp1",
  "jJS8GAE2FSwGAE2EAABNGwUsYAPFgEYBg2YAsA1LBgBEIFapALQoAXFKeAABiZllV", "GxlgAAnQgAAJ0KlgMAJ48AAB40AmBhYBwGAACIwKxALQ4AVKeAABh1Fl0", "bGSl4MAJ8KlgMAJ8JLwpYwAePAJgYWAcBqWDACJQK1SAWiQAqeAABhVllT", "WDAcZKXgwAmIKlgMAJiCxgGxgGpYwAeRAJgYWAcBqWDACJwK1SAWiwAmOGeAABiVllV",
  "Jo7WAsDEZYAAJmDGSl4MAJmC2AwZYeAABh5mpV", "aAAAnjWAwAAAmoKlgMAJqC2AxYeAABhXmo0", "BpLcDhkZYAAJuDGSl4MAJuC8GeAABg4GpT", "DOIywAATkEAABOQSQCQAAA8yATAwWAAAEXgViAWkwAuGWAASBiVFl1"]

private def bank116 : Array String := #[
  "CfMwABNFYLiwDQMDu3DFabQVEaAgpmYwp1", "GcRkpeDACegqWAwAnoL4BgACs6pYwAedAJgYWCqlgwAjMCtUgFpcALhitN+hcaAgpmVllV", "bGT4eAAJkMZYAAJkNYCwMRlgAAn4MZKXgwAn4LYDBitN+hcaAgpl4mpU", "a+BgACbCy1gLAwEKpYDACYQLYDCtN+hcaAgplZGoz",
  "Tl8DAAE6EAABOhuBwwAABMYFSwGAExgXgwQNN+hcaAgplZmo1", "GgAAJoxk+HgACfDGWAACfDcDhkZYAAJlAxkpeDACZQLwSNN+hcaAgplTmpU", "DdXwMAATEERbgcMOFeDNN+hcaAgpk1Goz", "N3A3ALgDgwAAEfgVLBgBH4FwAABG8BN+hcaAgpkYijS",
  "BvQdAaAoICC0YguhcaAgpjVCjR", "DQAA9aAVLGAD1oBYhcaAgpi3tnQ", "Bq8C5aAgph2qnP", "BDAcMBkwHbAKwExOesPBgYBjaNn1",
  "GxgcYHeAuBZesPBgYBi4Nn0", "0sDLA/4DjisPBgYBiWonT", "BgMGA4wOUYTeAAFWoBJgMwAAAE5mJz1gYAYBi5tnV", "DQwMMDmDLA2BzxgAE0bL1gYAYBiXNn0",
  "aGBhgcwZYGwa2VgYAYBh3tnT", "a4bhnwAYEYYYAYBhYroS", "bRogDBMIYAYBhXLoR", "axAMQEwTAmBQYBg1Flw",
  "Cw7DzAPAzwoTzygABiaQp1", "DbDzAPAzwoTzygABiYupU", "0DAAMA/AjArDzygABh4qoT", "XYwbYGwLBThg6CgABi4rp1",
  "aMGMGbAVgMLBRg6CgABiYwpU", "KMAMowA6YAmApgbAYUEzwfQABjZRp1", "NKMAMowA6YAmApgbAYEzwfQABi5xpU", "EqYAAFMTDPAuDIwpwAAmwuFGGeCgABiYOqV",
  "GrwC8AuAGBGComeCgABiYqoU", "FJlPAAAow3ZhvB4OFOGeCgABiYrp1", "arS3ZhvB4OFGeCgABh4rpU", "aYZhngXBhiuFeCgABhZQoz"]

private def bank117 : Array String := #[
  "DWNjSDQSinUAOBh4Koy", "1kBkBoBgmHUAOBh1GoR", "G2gWgTBMHipgOBgzFlQ", "CVHqXZgBJBAGU3qXZgBJBAGwlF6l2YASQQBMJOepdmAEkEAZgjJPKEABiWqn1",
  "Hh4MbYWGLAUAAAQRWqQC26AFSQnzgABi3FlV", "1WAVgEwEwMYzAsKQnzgABiZwpU", "1cBcBYFgTNg4nzgABh4GpT", "N8KwKwNgYbAnzgABh1moS",
  "DWQGQJgmAhMAQUsMAIULgABg4Flx", "B+B+B8HwZi4BhYNAABhaRp1", "G/gfgfB8GYuBYNAABhYHpU", "0+APgFwOIwAAjjFS4YARxDgNAABg4Goz",
  "XgXgTgIiQOWdQAABiYjp1", "FQEiWuH5QAABiYvp1", "0sCYKMFBVwxQAABh4up1", "NVgFYBMBMBhjMCwAAATIXJAAABhZwo1",
  "NXAXAWBYMzYOIywAATYZAAABg4wpU", "GrgLgLAsGZsHFKAZQoz", "bWBWBsDAAAIqCpYMAIqC2AAYmoS", "G3BcHhjivAAVGoR",
  "NfAfAeBSwwAgUCUKARijQ", "4+PsDsAwVgM4kM0LAFApjYwpV", "DSeAMngDLArBYMM0LAFApi4tp0", "SngAAUmLAOLANjmCMPDHDBsLAFApj5Rp1",
  "1WLAOLANjmCMPDDBsLAFApjZxpU", "NY2NMBMDjMDGBsLAFApi5Qoz", "NzWBYCNgTLAFAph4Ooy", "2sCsDYGGwGLAFAph1moR",
  "tgDwDwHgqHDOEgB1Apj4np1", "zz+D4JcDccsEgB1ApjaRp1", "3PP4PglwMsEgB1Api4HpU", "Bp8AfALgcBwHEgB1ApiYGoz"]

private def bank118 : Array String := #[
  "XAdgYULYBrYBmE4CCnJkkAEYBj2qqV", "DdgouCw7DGAYJgsFqkAuLgBcmSwAYBi1llU", "Dc81gWC2CMsAAE8cmSwAYBiYwpT", "RYBxYBscwUYKDhgzIAABi4jp1",
  "GsbGmAmBZgAAAJogAAJsLDikqAAYBi5wo1", "bnmsCwWwRlgAAnjGWAACdDikqAAYBiYwpU", "bnmsCwWwEvLkqAAYBh5Qoz", "bWBWBsDAAAIyC2AwYBg4moS",
  "FgKBwHB4UxSLABQBh6Sp1", "BpYCgcBweFMSLABQBh5Hp0", "XdhnwE4HHCwKKA0OABiWonV", "YYA2GAO0wNYDDMPbJRQCgABh3tnV",
  "aYLBrBrgDBaygABEYFhQCgABhZrpU", "1hw3DaAwpQAAiUDigABg1npT", "QAAAowwwHCYAcJgBmGMEMEJsAAJzRK5HkAABi4Kp1", "BoAACaLGxzBMAAAEhBDAYWqQC5mAG5HkAABiZllU",
  "pMZ0AAFJAAATxzzsLAAACRgjBi1SAXNQAqHkAABh6FlV", "1UAABMhzzsLAAACSgjBi1SAXNwAqHkAABh4llU", "sAWBxYHPAccTgSaBAOABiWonV", "4AYH4BgcwewMwHssFJokAABh3tnV",
  "GqCgmAmAeBrokAABhVjpU", "pAAAUkGRYzoAAKSCeAeA8EoAARqB1QIAABhVnpU", "ZrAesBgAAJmDkpqWwMAKvYAmBgAABLwbAcDWqQC6CAGRQQAABhzFlV", "aYGC4AwKygABHIHVQQAABhXrpU",
  "DDAAABSXPDAAKS0BhAAAFMZQAAjsCAAAUIXAAABg6LpV", "awwq0BhEsoAAR6BZXAAABg3LpU", "bWBWBsDAAAI/A2K2AwAYmoT", "aAACIIDaBaAMAwJCzBQATFly",
  "bcFweGBgrwYAVGoR", "a+A+A8GOCYKAVijQ", "NDBwMcDuDMKQwwYIjqsAsBkZLp1", "bg4GOB3BmFIYYIjqsAsBj5qpU"]

private def bank119 : Array String := #[
  "bcHcGMAwTAOAsQC6qAFVqAABh4Flz", "FRwHHAawLAmwEOEKEAABiYnp1", "BqwAAAJovBvBjAMHEwHApYYAQYVqkAusgBEKEAABh5FlU", "alYFYGwMatgMKEAABhYGoz",
  "GiGIZgYEWCgpYYAQ4VqkAuugBEAABg4llS", "LhgPsDsO7IQTzQOABi2qn1", "2w+wOcCcCw7DWATzQOABiWonU", "CwYDTAzDu3PDAAKTZCCeKAABiXNn1",
  "G2DAaYGYd2rZCeKAABh3tnU", "dgfwdgc4E4HHCwOCaAOABiWonV", "QMAakBwMAdGAdIHMTgigCaABi3Nn1", "TBMCUBqgaqiOCOAaABiWrnV",
  "BgGqBgYBowGmBtQcxOCKB4ABiXtnV", "DAYMBrBrngwACqJDngwACpDZOHpQAABiYtn1", "BgPQYDTA1gV1ZbJwRQAABh2qnV", "GgAAScGsCsDYGOVsBgRQAABhZGo0",
  "BoAAEpBrArA2BhsBhQAABg1moT", "Bti3BcHhjwYAVGoy", "BhdrAsCI2BSUEk0ASBjYDpV", "NziEcAAJIgAASRKAoDAwWAAAINArEAu9gBUEk0ASBi1Fl0",
  "BGwBzAYGBhZRw4oJJrTgYBkWqnV", "LAxYQjgABIhAAAkQ6MEwKWAYAURAACEQKxALv4AXFBJLDgYBj1Fl1", "OGcQjgABJhAAAkwmBhtgpYBgBTEAAITArEAvAgBcUEksWABjXll1", "NlgWBjTYAwMMDUEksWABi4PpU",
  "BnEI4AAS4QAAJcLnqWGYAUlSwDACkmBhYKWAYAUYQAAhcCsQC8KAFygkjgABi1Fl1", "bnEIqXhgBIQVLAwAkILnhgAFEVTAwsKVSwwAhkCtUgF4cAKgkjgABiVllU", "bWBWBsDEI4AASMGEVLwwAkYLYDAkjgABh4Goz", "NrArA2BhRVLAwAkoLYDEjgABhYmoS",
  "CU3BcHhkI4AAScGEVLwwAk4LwZIWDgABh5mo1", "NAAAkjWBWBsDAAAEpBUsDACUgtgMKWDgABh5GoU", "DQAAJY3BcHhkI4AASsGEVLwwAlYLwWDgABhTmoz", "aS3BcHhmivBjgABg1GoS"]

private def bank120 : Array String := #[
  "a+A+A8GAABAcBUsMAIDgLgAAEDIBHzvSWBjYCjR", "2IIgkEJBaDYFHzvSWBjVCjQ", "BvECsMeDvSWBiXImv", "3MEPSWBh2Imu",
  "BqJSWBhWEkN", "swMFgODcOvA2NNBIABh6Pp1", "DbMDBYDg3DmNNBIABh3mp0", "0cDbwDbwDLASD4NBIABhXLnz",
  "GzwHPAYwUHARIABg0FlS", "BgNmA9oD2gOZAAEpMJw6AxYQAABh1mp1", "04KMA6MA6wMLGBoABh3qpU", "N2QD2QDMMcFiAXqwAmBoABhXFlz",
  "BvYHYHFoABg3Nny", "JQMAzAwkNi4WA7SA4ABh3jpU", "DY8A48Axgw4FiAXsQAyA4ABhXFlz", "EDAHAwB7IB1gMdgMSGSDgABiVmoV",
  "bBgHBgGGBsXBZ8GGSDgABh1Go0", "GYDZgPaA6EAASMEwnCFDAACk9BowQAABh4LqV", "BsImAAFEVQAAJKCMBhjgsQC9yAEwQAABhXFl0", "NMDAAACXCAABJwWWOBgQAABg5Onz",
  "GsMCLIsoYAXKny", "G7gGBwGDh8DEAYCjR", "BvQMKDFAQYARijQ", "DEHAYFAGw4cOgRwH8G4ozwREAWBkYjpV",
  "NWgEwBgiwDGCKA2CgWIBfFACozwREAWBj3Fl0", "BqKAawGEcBmDEoGAAEMcWqQC+OAEzwREAWBjTFlT", "BjYwYCYCwOYFUA0KBYgF8kALjDDWERACgplXFl1", "bnmGBYHB2BgoYAAQYVBapAL5YATDDWERACgpkzFlU",
  "YwwDwwDtwzQPJQzzDDWERABuBlXLn1", "ELAHCwBgAAJkOLgfAcDC4GsAAAFEfMMNYREAWBk6CjV", "DYcA4cAwAAE2FGgCBQxoM1MMNYREAWBkVCjU", "1MAsCmKlMNYREAWBj5Qoz"]

private def bank121 : Array String := #[
  "1YDgrLwABg4Goy", "DVwFwHgzwABg0HoR", "NcAzUAzUA+Gg0FDGgTyQ7C3HgABiYijV", "NooVA5Q+Lq3HgABh4Go0",
  "GmYBjA4DAYWAAENBcF4DWqQC+6AG3HgABh5FlT", "02AzCgwYsAAIeDQtUgF98APgABgzFlS", "C2AMtgDIwDCgNhwuDA7tw/gALOBi5mqV", "aRgGRgHRgHYVhnwY/gALOBiVGp0",
  "NowDowD+CrCwELOBhVCjT", "HgUQBmMAZjAHUwBzQXDQAAAJzxoASAYBhxijV", "GpIBlYBlYBrBSAYBhXNn0", "FAODAODAOzgyg81CnAAAYBhXuqV",
  "NSgO7AAAlwq2YYBg3Ln0", "04DgGAwAACDwLgyrVIBfvACYBg1llT", "wGUgGUgHEgGYRQBwH0FgA4ABhXLqV", "2JAOJAMYBgcCgWIBfzAC4ABg3Fl0",
  "DTgOAYDAAAIVAuCLVIBf1AC4ABg3llT", "HAdJgB0mAHQYTEAATkwY7AY8sAAOBh1Gp1", "Bvh+GMH4GMAAACbD4LEAv8gBsAAOBhXFl0", "CkmMAZjAHYwBxwMMEwHpoAAOBh1CjV",
  "nAMnANjZiAAJkLwDBLAAAAURHA7AAAOBhaKp1", "0qAyoDyYgACbDIGE4alBuBg3qp0", "HAxwNNMAACQwJwJB8DgBIABhXLn1", "DPOwAAJFA6AAAnwyhkgOAABhXNn1",
  "RkYAAKzowKjAAAAm4KFAsQCwFABEAAABg3Fl1", "NOA4BgAAATMEYDAAABOQQAAgOAuBKtUgFgOACAZllU", "DVBQMFFMGLFAACBIDQtUgFgSACATFlT", "GtCmDDAAAI1A4AYooS",
  "axmXCoAXooR", "aYAAG5gJ4LIAWkkQ", "aYQQIAWrnP", "CaA5oDEPCcAAfJhOFoGguNpvVTAgWBl6Lp1"]

private def bank122 : Array String := #[
  "GzQHNAYh4TgAD0TCcEcrRqsAWBj1mp0", "DdoD2gMAAPxMDDHBYgFguACrRqsAWBjYFlz", "obQC4Bi4B7gZhIkHlhTlMQAWBj5qqV", "GpB5wHnAYwUHAQ5TlMQAWBj0FlU",
  "bq+BgACeIAAfQjAYGGOCxALB0AFTlMQAWBjYllz", "oRA/DwoQAAmQ0gAD+EwnCNMAAE5U91aMQAWBkYrqV", "48PChAACbDSAAPEEwnCNMAAE0Z0wAAFZdrlaMQAWBkYrqV", "BsZGAACs+HhMgABOhnAAHmCYThGeAACeKqjlaMQAWBj6Lp1",
  "DYywAATIQAAEyEAABPhfAwABPhAAD1BGAwMMcFiAWEoALlaMQAWBjZll0", "GxlgAAmwsoigAB7gmDDCULEAsJwAVaMQAWBi3llz", "DdwNwDA4DBw+DiMQAWBh4ijS", "b0HQMKDFAQEWBgxijR",
  "WAwjgOOA1LGAD9BMGAYDAABGcWqQCwtABdunvAABizFlV", "1MCLAOLAMAAP8EYDBFLBgBFFhYgFheADunvAABiZll0", "KHQHQCgcOAAACkqWAYAUmhLHvAABh6Sp1", "2h0B0AoHDhWhLHvAABh5Kp0",
  "B8B8AOAnwAB5QL1LmADygWCJSweDoABi3Nn1", "LgLgfAsGqwGrAcYcKWCQAApiYOn1", "DcDcAAAApji4C4HwHBnGqWAwAsBiVijV", "DoOgAAAKEKNA0AQKCaQqpYPAABh1CjV",
  "BqYCYBYFMTLYPAABhZxpU", "1YFgOCsvAABg4mpT", "1cBcCijPAABg0Hoy", "BjEDgMOA5gTAcFTxhoABjZGqV",
  "Cw1A4DDgOYMwNMCRTxhoABi4Op1", "0wzDpgGBTxhoABiYvpU", "0wzDpgGDxhoABh4uoT", "MOHBAcBhwGxMCYDimBhoABi5mqV",
  "DZwAAJomGYdMAwaGBhoABiaPp1", "2cAACeLGx1gYGBhoABh5Pp0", "BpK+AAPBAXqXMAHggKwRhoABhXNnz", "DAwlAABIwc00wQngABjYopV"]

private def bank123 : Array String := #[
  "MCrA6wPYGA7TVAngABi4wpV", "3jicAAEnBzVAngABiXop0", "Myg+BcBcA4MCgMKA+E0EIEAABiZijV", "4FgFgMWAwAACiIYG5gaGAngABiaPp1",
  "Bqg4DgY4HqMGwGAngABh3mp0", "Bq4GuBwwWAngABhYOnz", "0KCAAJymeYwLgewOGeEAABiYwqV", "GjgY4HDBYGeEAABh4uoU",
  "IGAOBgDVAwAACkhgfhnShhYIAYBi4mpV", "xgDMYA5sAzADAMAAPXATBjVLBgBHoFQWIBYzgAqGFigABiTFl1", "Dw8MJAyQMMBwzAUEEEAABiYwpV", "NAAAToVLAGAFUVYYLBQwEAABh4uoV",
  "DWUAABPhAAAT0FcDXA4YLAwEAABhZun0", "NEXxWg2g4w4EAABg5Onz", "DWGIhcEAABg4Ioy", "xsdHWB1gdIAA+MBGCYSSgACwgpi3LqV",
  "BtHRzB0H0GAAHygMwDApYMAIlgNCgACwgpiVFl0", "Y2NoNg9g0gopcwAfOAjBMOEAAAgpiVGqV", "NtAtAmASAEgFLGAD6QGYBgVAABE8BEAAAgphzFlU", "FYFYD4AcAHALBSAAPrAWOwJ8wAAApiVmqV",
  "uC4IgFAFAcHgzfg8wAAAph1GqV", "GkQBEB8C4C4DwHApYBgBTHUwAAAphRijU", "DhkgHkgHNAACQgywJlSDAAsBh6Rp1", "BrhkgHNAACRgywJlSDAAsBh4vp0",
  "BWBWBKmAABSbg7g1gpAAH6gLHYDE/oAAsBiVmqV", "uC4JUwAAKI6Hobg8Gb8GfoAAsBh1GqV", "NlPAAApjr8C4C4DwHBnDLoAAsBhVijU", "XBoaGg4PBhoH8GfI8AABh1GqV",
  "N+BcBcB4DgxVSwDACiPLI8AABhZCjU", "BKeAABSQAACkhA0DQSCggAABTFSwDACmJAAABQQZAAABg6CjV", "GyngAAURVCBoGgkFBCUgxZAAABg1CjU", "DQAAJDAvgwABIYEwYYAAAkmA4AZIoz"]

private def bank124 : Array String := #[
  "DShWMxUFRTfo+BCzxk3ooy", "GmAABvsAqWDACNoDaCyfo+BCzxj2kkR", "bAAB4kAqWMAHiQCx4Q+BCzxi3tnQ", "NhYFwQhCzxh2qnP",
  "GBsawdYHMFwcwMJgTjkgCAOBi2snV", "EnAGxjgH0GKAGAYPQGuOSBIABiUFlV", "G8wHGBxgdkVgcOB5puSBIABh5Qp0", "BtMB3bQah5gcYHHBpyBIABhYGpT",
  "G4wG0AoHiDBjBpIABg0GoS", "DbgDAsOPBYgFlOADIABg3llx", "HwGfAZYE2ucABGSwOOwKSQDgOBiaOp1", "NPgMsAAAEUSwOOwKSQDgOBiYtn0",
  "DZNc4ACOMWucABHELAHPYABHGa7AAPMGMCQDgOBh2snT", "WYA1mANMDpgMMAYJhySQOAOBi3Hp1", "FMB0wHGBoAACaLnsAAiwxgGCMBOSCAAOBiZtnV", "G1gdYHMDnjAAJ4gAAjQzAwmBSCAAOBh3Nn0",
  "bWB1gcwErnsAAjwzAwmBCAAOBhXtnT", "DDF2cHEQfhEEeJGCgABiZmqV", "DYg4gxBcBcD4MeDJGCgABh0Gp0", "D4D4DcA3ABwAwThCkgABSf0lIAABiZKqV",
  "EQbEDoDoAoBhUQpIAAUR0lIAABh4qqV", "GwnIAAUx1FAFADAMBAAABNhlIAABhUFlU", "GvgPgfB8FwZ4UtIAABg4CjT", "24AAAR0Fz2AAR0EMAwsOPBYgFmGACAYlly",
  "3Q8UYGOCBBYgFmKACAXFlx", "aEAQaCCEAVCjQ", "LwC8B8HwXBiIooZK+UAWBkYCjV", "aFgAWAQwFhVgoZK+UAWBj5xpU",
  "BocAHARgcUZK+UAWBjYnpT", "BsYEYEwQjgAH1AmBhK+UAWBi4Ioy", "OAZh3cwfFYhGYdpNlAAyBkZRqV", "DTCMDjA+wLBDgnGTNlAAyBkYjpU"]

private def bank125 : Array String := #[
  "NcFgsA8Aw8A9gYUsMAIcLgsQCzVABUeMASBiVFlz", "YGwMDGx2GYSFBuOUekAYBjVDp1", "FgTAmCw7DDAMNAACBggAAJorAtUgFmyAC45R7QABi5llV", "GuCwWHHxjAwpYYAQUFSwGAE8XBYgFm2AC5R7QABiVFl0",
  "GuCwWHHxjAwAAEHBJXBapALN0AFR7QABh1llT", "DYDYBQKwCsB2AwxPqKDQABi1mqV", "BWAVgOwGNUsAYAVlg3qKDQABi4GqV", "DwPBq4C4HwYrnqKDQABiVGqV",
  "aAAAmQ/B8FwYiKKDQABh4CjU", "1uAbgCwLDMAAAlILgyqDQABhZQoz", "NdAdAODhEsWjQABg4Goy", "4AOAjA4rjQMMCAABh6Rp1",
  "0OADgIwOK4MMCAABh4GpU", "bGBGBMEI4AB6oCYGEI4AASxMCAABhYIoz", "H4H4GLIBrIB8OWcAAApiYjp1", "BmYEwOG4bFhOkZeAACsuH4AAApiZPqV",
  "DcwJgWgNaA2LBVwwAAAph4up1", "DwPDw8AAAJcPwfBcGa5oAAsBh1ijV", "JAICAgAABIQQgCDQTVXJAAABhVCjV", "1mAZgAYAwow0JAAABg4wpU",
  "GswDMADAGFGAgAZQoz", "CctgNgBgMVGWAACYgsGONAABh6QpV", "TRZgGYAGAMKAAATMEw1wxQAABh5wo1", "0AABPFsBsAMBioywAATUFgxQAABhYGpU",
  "NJWwGwAwGKcVhQAABg4Goz", "GhgBgDBGGAAfaA8ceKAYooS", "BowDAYYQQAUGoR", "NWBYAAA/EBUsMAICgIoKASDkQ",
  "tgDMcAMxwAxgmA4NMYOJwQy3UOAdjxlWonV", "3BgDwYAzDsA7ANhgQy3UOAdjxk1Go0", "YMAeDAHFgGx8B8B2UIAAKTghDL0OAdjxk1mqV", "NsLBV4I4LjBDL0OAdjxkVijU"]

private def bank126 : Array String := #[
  "BoOAcwUwGMEoYAB/YDjGX4LAsBiZIoT", "FgHlAbChtBrgZhHBoWSuQU4ABjVGo1", "bKB5QGVgGMBcBzAxxSuQU4ABi2snU", "CwLAFAYAABSXgjggAAE8XDPJ+/A4ABjZijV",
  "cNcAAACiMhKEAAAmQ0EJ5K/A4ABi4ijV", "aDgHMEwDBKGAAeFAOMZrK/A4ABiZIoU", "DRgqCYDCjKW/A4ABh0Flz", "BooHYWBgQmI4ABg0GoS",
  "GjBMBhjgtUgFpKAC4ABg3llR", "HBwozATAMTAN4MEMQwRhgADsBi1mqV", "aYWFQbwPAcGGGGOAAsBh1ijU", "GzBMAwShgAHkQDjGOAAsBhZIoT",
  "JDkMAABOQoDCgOSAAIkJhHAIKSAQAsBiYqpV", "FhYRkYAAKzrwPAcGcYpYAAsBh1ijV", "GgAAJ4xlgAAnjMEwDBOGAAeXAOMZYAAsBhZooU", "NJbCwMAgTEsBg4ooT",
  "BYEYEYF4BYAAAIiDwYKDAAg0BiWjn1", "NzAk1zgAImDFrnAARMGYHPYABEwWuwADzoBsDAAg0Bh2snU", "JgDADALAc8MAApMwAAAioLHEoUAA0Bh3Nn1", "DZgDADALAVmBz2AARcFjiUAA0BhXtnU",
  "DQQAQAgCA4HBloII0Bg4CjT", "FIYAB6UAzhgAHpQDKGAAelAMYYAB6UAvhgAHpQDBAAPSgFsMAA9KAcYIEta1lABjWIoU", "MCYBiYB7B6CUxoBjQABh5xqV", "BqglYHWBxQABHwRgiwCCLBjQABh4Ko0",
  "JQ1gAAAKS8DwHBgAACZguGeSIEAABiZijV", "tcAAACiMhIKCAAAJqDRJ5YEAABh5CjV", "GzBMAwMuMZrYEAABhYooU", "DmAeYHmB9BGjAABSRgImB08DQABiYPqV",
  "xW+HEaMAAFEcRE88DQABh4OqV", "CMmAACmIAABTGYJgGAAAAoIOMZvmgAABhaIoV", "DYyYAAKEJLYWBgYqYmgAABg0GoU", "GjBUFQTAYUOKEKAUFlz"]

private def bank127 : Array String := #[
  "BowAAAjEC57AAIxAzAYGGOC1SAWqoAJmDQ8BiYllS", "DTCYWwYYShapALVcAHQ8BhXFlR", "DTAwAAD34BAANvQBjwXQ8BhVkkQ", "BgYoA3C1gDtYA8qYYIMWlwO4ABjRijV",
  "BoGAZcBlwHMETgWlwO4ABi3qpU", "GA7NAzQOU3PUvMwApJhZUBhRwO4ABi1mp1", "DQYDNAzQNUwsqBRwO4ABiVGpU", "NGAYAAAgw4ixALWMAFwO4ABh3Flz",
  "NGAYFLDACFDiLVIBaygAu4ABhXllS", "GDGDIYqMDIWDk8QWAwBi6Sp1", "NGDGDIYqMDIk8QWAwBi5Gp0", "NJgMmA3AUDFDxB4ABh3npT",
  "NAzQNMDA8mgOeDqCSXB4ABiaSp1", "NNAzQNMDA8mgOqCSXB4ABiZGp0", "hgOGAwYDz4YMNEcNsDUk8EWAYBjYooV", "CigAAAoiYGAAAEuGwY1SwwAhYKLVIBa5gAqSCB4ABiTFlV",
  "bLAcsB6hgAAAJsMYSCB4ABh5vpU", "Gzgc4GMFLMCB4ABhXqpT", "GxgRgKKYWF4ABg3Nny", "CyIDIgORAAEpXA6gkzR9GBYABi3LpV",
  "0qAKgIoA4B9GBYABiXrp0", "QwDKAQMDCwsGAwNSwwAgcCi1SAWv4ALiqGBYABizFlV", "0mAJgAAACiJhYDBaKGBYABiaPp1", "BpYBYGrHBhKGBYABh5Pp0",
  "GnAcE1+AAfrAOGBYABhWsnz", "FwGXAcwROBpR/A4ABi3KpV", "NsYBgmAAAIRA4ixALYkAFR/A4ABiXFl0", "OGcGeBngcwRcGiiiA4ABi3LpV",
  "bcSAcSAc3qWZgBJQZTc9S8zACiJBQVCiiA4ABiXmp0", "GA5IDkgOb1LMwAk4MpuepeZgBTGU3PUvMwApJQSUWKOA4ABiZPp1", "BskByQHIgACUgqkpQSUKOA4ABh5upU", "QQEEAkwTAAAAUlMAYIQFLDACGwKijgAAgpizFlV"]

private def bank128 : Array String := #[
  "B+B+B8FFDDwHB8G2AAjgApiRijV", "CbAObAOjYkQABLwbD4kzQBoigOBi3LpV", "/A/A+Bh4DgY+DeFdAGiaABiYCjV", "gAgBBCIwAArO5IKGBARrYACaABh1CjV",
  "DYwIwAAAJFAgAAJyDSmFhCaABhZtn0", "NmCYAAAJHA2KxxCaABhWqnz", "BsoEoCQphaCCaABhWrnS", "mAJgGyccABKWycpZ2AEpsBglsAPeABiaOpV",
  "GkwBMA55gAEkXPUszACSNgMEIAPeABh5tn1", "DSwCwGyccABLFsnKWdgBLHgwveABhZupU", "0sAsBzzAAJELnqWZgBIh4MPeABhWjnz", "GnAcDKpYGAEmFrsAA8RAHPeABhWsnS",
  "EMBsdYGhAIQHwfAGAMHGaAABxSBiVijV", "KA3wHgGAYHPMAAlwgAAS4UwAAAguA7oAAJSBh1Fl1", "DX0A30Axg0JgmJSBhXHpU", "oNAMAwOepZmAEjBUsDACRggAAFJUsMAINgJC1SAW2YAMgAASBhTllV",
  "GxBIGBg55gAElBAAAkoKwMKgABB0BWIBbagAyBgzFl0", "Cf4EGAcGAdhWGEwGxyBQALOBiVCjV", "DRwMcDwYLg5hQALOBh3rp0", "CYAwMMSo5+YABSaIAAFJdQwACVg6H+AALOBiVjqV",
  "sMbAOVHPzAAKI0QAAKIuoYABLQRgrDb8AALOBiYrqV", "4x4D2VHPzAAKY0QAAKYuoYABLwTC4V8AALOBh4LqV", "DZTc/MAAoQkowDA55gAEggQAAJBAzAYAABCkBUsAwApQrEAtwQAbOBhVFl0", "SgGCAEE2Ac2AbGMIpYBgBSQAACklwHYGAAYBhxijV",
  "1wGAYHPMAAkUDMBgAAELQFSwDACggqWAYAURWIBbigAmAAYBhVFl0", "Sm56l5mAFJUsAwApIwDA55gAEjgQAAJHAzAYAABC8BUsAwAoYKlgGAFMViAW44AOgAAYBhVFl1", "bKbn5gAFEVRgGBz1LMwAkkCpYGAEkgZgMFLDACGICopKtUgFuSACYBg1llU", "EDgzg8GB4OYsLAAsBh3qp1",
  "OAwDA55gAEmgQAAJNAzAYAAAFEQAAhqAqWAYAUkHViAW5oANg4AABhaFl1", "NoMDBzzAAJPAgAASeBsGNQAAhuAqWAYAUsFYgFueAC4AABgzFl0", "JTc9S8zACkqWAYAUkwMHPMAAlECAABKIGwYAAAKEIAAQ5AVLAMAKaCsQC3RABEAAABgzFl1", "Gym5+YABRFUwMHPUszACUwKlgYASmBsGGVSwwAh2A+KtUgFumACATFlU"]

private def bank129 : Array String := #[
  "BsYEYDnmAASqBc9SzMAJVAmFhaC0QuJfREQBmXNnz", "2MCMC4VSwMAJXAmFhC0QuJfREQBl3tnS", "TBMAAAEpc8wACTwLnmAASyBc9SzMAJZAscUhoLTOJfREQBmZtn1", "bGBGAAABJEAACUQIAAEtgVLAwAlsCYWEpoLTOJfREQBmZNnU",
  "BswTAAABLFzzAAJTAueYABLoFz1LMwAl0CxxoLTOJfREQBl2jnz", "bMEwEtQvwrHELTOJfREQBlWqnS", "aYGAAAejgCAAaRQAgABASAVLDACAkAwAAQrgHTOJfREQBk4EkR", "awwAAHpIAgAGkcAIsC1kCuJfREQBj1EkQ",
  "NpLAXJfREQBjXMmv", "NpJfREQBjWImu", "DSCCaAXBEQBh0nmN", "PAYfAfAOCowwqAVj3BXhABj3IqV",
  "bYLgLgTBcBwDBZY9wUdhABj2EkU", "NMDA4NBHgaC9wUdhABjXGpT", "NXAXAdAHgDgNA8JwUdhABi2CjS", "NODMHCHAUdhABiYKnx",
  "NYoigUdhABiXKnw", "bMBBQdAdhABh2llP", "G2BhIcLEAt+QARABgzFlu", "B8B8dGKBQZh4I4oY6dWBgBkYqp1",
  "GlgBgDBjBrAcDChjp14ABjYDpU", "awKBigZjp14ABi3joz", "MGJ0i17oS/wAFcWKsEGBxQQhNGFgBkZyqV", "DYwGGOOFBCE14ABjYHpU",
  "RgBgYYGmAAAAUkwjJ8PAAE8RUUME14ABj6QpV", "DYwAwMMDTApGT4fAAFETAAABMhcUME14ABjZvo1", "NmAYMYNYNWIyfDwABNhUME14ABi5wpU", "DZgGDGDWBilME14ABiXnoz",
  "DTCpgDAE14ABh3uoS", "DTCpgDA14ABhYOnx", "BikcAARksCYPYEYQwxBU0DoABkYqqV", "Gzg/gAEUSwJg5g9gRhHBBU0DoABj6Qp1"]

private def bank130 : Array String := #[
  "G2FFgRgCCprwyBgBkZOo0", "KIAAFJpPAAApPFHBMCkhrwyBgBj5Oo1", "arYUWBGAI5rwyBgBj5voU", "bxRwTA5rwyBgBjZPoT",
  "DgPMOA1gWAYFLMAHFA2HHFCxALh0AGTzmiwcWBj4Fl1", "XAOBcCYDgmAYFLAGAFZ2yTzmvWBgBj2EkV", "BsYAARMGD5R8AATxMKmAMDzmvWBgBjZOo0", "DYwAAioJKYVMAYDmvWBgBi4Onz",
  "2MAAIuCxVgMGvWBgBiXNoy", "2RXDMGDYPWBgBh3tnR", "BuVwYWBgBhXNnw", "bQiGBgBg2mnP",
  "1SzAB1QNQpgBgzjmu", "F4DOQDNgM2A7cA4MDsYNi08tJ9GDABkZIqV", "DZuAMGA/gDAzDQMMI8tJ9GDABj2IpU", "1YDChgpgtJ9GDABjYNnT",
  "7ATYOwEGC4BgY089pKGDABkWIpV", "DsDYOwBguDRgY417lpKGDABkZopV", "Hwb4fAYaCphhGjlpKGDABj3opV", "NmQAAmQrA+ZgACZCYUMFMDlpKGDABjYNnU",
  "aMDLMAwWA4Fhi1SAXHoANpKGDABi3llT", "DTCYM6A4Og8LJKGDABiWEkS", "BswDAhQWFQKGDABh2llx", "BrFGFYGDABhXtnQ",
  "DbAw4UOFqkAuRQATABgzFlP", "1hixTABg1nmu", "BwyYCoDKgNjKQwRD15zxQBlYwp1", "DTgJgDwM8DsGIwRD15zxQBk4PpU",
  "JgRgTgc4GYMVggiIJ5zxQBlZPo1", "DWIzfBrr4ACiMwSgbGQgiIJ5zxQBk4Kp0", "GEZvg118ABSYzfBrr4ACmMwVB1BsZOGCIJ5zxQBk4wp1", "GqkswVB1BsZGCIJ5zxQBkZvo0"]

private def bank131 : Array String := #[
  "bYVMBYA2AKABh5OoT", "EwAwEwAwDAYNQNQHCxwTQDQOBi2EkV", "B4PB4PA6B0GYpYAwArOuCOCaAKABiWCjV", "NnAAAnjGeAACeNhUwFgCaAKABh5OoU",
  "GkthUwFgaAKABhYtnz", "BvFWBwKABg4uoS", "G8VYKABg2mnx", "GugAHaC5S7AB2g8cKABg2nnQ",
  "DA1sA3wJgMDAwkHwNg54Mw6wd4ABi2EkV", "GqGTAYwYwk6wd4ABiXro0", "Bs4GoWFgpZgA4YEwqDGgPhapALmkAGwd4ABhzFlT", "NFAiEd4ABhXLoS",
  "DhPC4O4MYKJFBMPwSBQBj5RqV", "ZKkIuffAAKy4HBjAoSGCJhgSBQBj4qqV", "aq4HBnBjBRIoJhgSBQBjaQpV", "BoYEIuf4ABIhhFz1L8wAkQmGQmGB4ABiZvo0",
  "KQAAFJlTAAApIwQi5/gAEmGEXPUvzACTCwlIGB4ABh5vo1", "aqGAAABKhUsDACVCYZKGB4ABh5OoU", "aMEIuf4ABLhhFz1L8wAlwsJGB4ABhZPoz", "BowCKwl4ABg3KoS",
  "PQHygGzAfKAYwTAwlZRywAWBi3tp1", "IzUAAFZhOUXPfgAFZ2wsAAB2QJgxwoLEAufwAbKGAAWBiYFl1", "30DoPQOgmCYFLMAHbAjBRYKGAAWBh0FlU", "D4PD4PAwMNDMIcp4AABh2IqV",
  "DZgMJgMOg6CQUsAwAoirYp4AABhWEkU", "GgAASoTChgc/AAIFAzB4AABg4tnz", "3lMKGAAAIHAzAAYNnS", "DWKMHPwACCQNgAXNnx",
  "BrFGCwtgAXtnQ", "0AAcSAqWYAOJAWGAAB0YCAXHmv", "aWC5koKAVHmu", "GqwKQQAUjjt"]

private def bank132 : Array String := #[
  "BrANrANLDsO4GgmEkYHEAFApjXLqV", "aoKCae4EwTBwwYHEAFApizFl0", "wMEu4HDPAh4PMD6SAApjXmqV", "boaBG4G4C4BwAAGkKpgdwAApiRijU",
  "NmDmDTgBwHCY4dwAAph5Koz", "2w1QCgosIdwAAph3qoy", "a1ANQAUBMCgwtUgF1CACpgzllR", "Z/BzgZYFYHAoBxoABh5vqV",
  "b8H2AfAdnhCBxoABh3Nn0", "Dc/gywKwOBxoABhXLoT", "T7AAoA7JxZBXgABi3sp1", "C2PQMA9gGC2HPBXgABiXop1",
  "MaYHoAACeIsBxgQwTA54KAABh5un1", "bmsG+BgACZCOBzBGFh4KAABhXuoU", "bmsGyjgcwRhYKAABg4Onz", "dwH3AfwZYFYHAJYBoABh3LoV",
  "G/B/B9gNgWeFYBoABhXNn0", "IKAOCgDOAYNQOEoDWIBdbgAmSApIABiXll1", "GpYBpYBpgcYEMEwSApIABh3uoU", "EsA0sA0wN8BgACkxgQwTAJIHgABh3uoV",
  "algGlgGmBqxgQwTBIHgABhYOn0", "E4DTgNYMAAApL4DAAFGGYIwsBJAAABhXLoV", "NTgNOA1g1aWYIwsJAAABg3Ln0", "Bt3cDhngYrwYAZGoz",
  "G3ehQghIIAVGoy", "b0HQNAoAAG1ApQcKAVijR", "BvwWOEAXtnQ", "GhBJQAWjnP",
  "awxwAWImu", "GOjswY5wADpYxQ6BH43r4wugBlaIp1", "1jo7MGOcAA5FjKBH43r4wugBlUHp0", "2YLYsAAB2KhEH43r4wugBk2EkT"]

private def bank133 : Array String := #[
  "NGD+C4I4EnRUx4YBj3Kny", "GNjoEsA9CKDOBGH2SdGR4YBl4roV", "GzBjUBsWAAA6hUIgw7idGR4YBk2EkU", "PD8ORAAEsZBwEKglDFDCkp+R4YBk3tnV",
  "BMEwZrFgAAOEFQiFDHidGR4YBk2EkV", "0YP4PwJEAASYbgcI4NTHidGR4YBkZqpU", "GmGEAIEiAAJUOhRKHidGR4YBj1GpT", "NhA5eg6CghapALuMAGdGR4YBjTllS",
  "NEJQyidGR4YBjXroR", "BvwDBUCgsQC7nABGR4YBiWllw", "aQIaFR4YBhWjnP", "BQUEwOzg0owSQ88IAYQsBjZuqV",
  "DUYDRgN8AQow4zygAQsBiXup0", "GvwD8BYHgMZMCgAQsBh2jnT", "EYHGB2sBwXDZuHAATnxgBgsBiaOp1", "2MDjA1gOC4c8YABNHxgBgsBiYNn0",
  "G3fwNdgAH0NmpgBgsBh2snT", "kYA5GAMGA9gTjBhzxgGAsBi3Gp1", "YDBgO9AAATR2CYIwAAATYXPOAAsBiZtnV", "DQwMMDtzxgAE8fCwmHPGAATofOAAsBh3Nn0",
  "GhgYYHZL4WExyuAAsBhXtnT", "14N4NYGPBsAwsBg4moS", "DZDcMEHgYsBg3GoR", "dgHYAOACwAOAa7AAPsGxSRsuDwDxj2snV",
  "MbHMHwTBqYGwMWGKSNlwADxjXtnV", "B+B+AaBMBoAAA7YEwy1SRsuAABi2EkV", "NcHD8D8DYJxwADwgZjiRsuAABiZro0", "bRQCACB4ZBZsuAABh1joz",
  "Br4FwXAcAABvYCAACNDjhkuAABhYCjS", "BpwfB8AAAecCMHHKAVFlx", "G6GgoAAG/gKUIAVijQ", "Cw7DtgA4AsBrsAA9YGCwBQQy3VOlg9jxmWsnV"]

private def bank134 : Array String := #[
  "KwDKwDpgOYDD2YGNiwWDUEcCAFjxjXtnV", "DTAJgDCYAyYDnDAAPeBsywEcCAFjxi5roU", "1gLAMLAMYJE4cCAFjxiWroT", "C8Ay8A+wCwFwODgzxmg4MFjxj4Nn1",
  "DQsACwBuALAa7AAPqBsMUAMFjxi2snU", "EsA0sA0wDDc8MAApMwbAxYZ4yQAFjxi3Nn1", "1LANLANMAw1Zg2BiwwyQAFjxiXtnU", "0wbgG4AcAMCcGWQAFjxh5Koz",
  "aw6A6AUAwVFjxhVGoy", "E02MsDuBoJE4UcKWCgsBjXLoV", "G4G4DwGFwTg54MAArKjgxgAsBi3qo1", "dB0EgxuhRUKqOHAAsBiXKo1",
  "aMCwGBhKAAdCAsMY4OHAAsBh5opU", "DTBwYYlAAOjAcxHAAsBhUGpT", "bhwAADpQEwcKlsBg2EkS", "QQQaBoHDPAh4JGAAAph6Gp1",
  "0QQQaBoHDPAh4JGAAAphzDp0", "18Ah8C4LgOAAA1KAQAAJYmAAAphRijT", "LA7wDLA7wDXA4ODFErNDwDxjWrn1", "aHARgYcBGBtdgAHpgMFgErNDwDxi2snU",
  "mBLAOYEsA3PDAAKSGB7AxYYolZoADxi3Nn1", "2YEsA5gSwDVDA9gYsMlZoADxiXtnU", "CoMwqDYYpAAO1AcxPgMLNAABh5oqV", "DfgODDgAAHbgJgoSsrNAABh2EkU",
  "oKDcA3ADgBgSAAAFJ9UpAADxi5qo1", "OJ0wAAFZfAfA8MOChAABRF4M10pAADxi4GqV", "NVhIoAAVl8B8Dww4KToAAKYvBikpAADxiaGp1", "aAaAcGHAAAO/ATBQtUlIAABh2EkV",
  "a+AyvgXBcBwAAGuwCAABLQccAAAE3BlIAABhZijU", "NiCINDQUAADXoBAAAl4KUSLIAABg4ijT", "G7gbgAAB9ICMAAAQBAXAIVYgF6iACAYFly", "3oOgoAACAYDQQtUgF6mACATllR"]

private def bank135 : Array String := #[
  "0IAgAAD7QEwFBSFiAXqoALrcYSBizFlw", "beCwAA4WAcrcYSBiXMmv", "bDQKkYSBhWLmu", "MMHB20CKAABskA2YeRimAWABiaCjV",
  "awwcHbQIoAAGywDeRimAWABiVCjU", "b2BmBMBhXEYamAWABh5Ooz", "BvwbBYMURWABg3Goy", "awDawDGDsNNIMMPKcGAAAgpiZqqV",
  "aBQBgUAdhoMDQZMGAAAgph1Gp0", "DUwEwEAAAljMEwOQDAgphTFlT", "YJgJgTgawTAwpZgA4QSgWIBe0gAuH0AAApiXll1", "UwBlMAZhWATAZgw3Aa2B40AAAph6Gp1",
  "0rAMrANi4CwNjHQHg0AAAphVGp0", "BpYGWB7gLgHAAAbdAO4BKpgxijT", "CfwLgLgXwIIXgwGYAOBi3toV", "HDGuAeuAdQbkoZ4sAAOBh3roV",
  "0rAMrANi4CwNjCN4MsAAOBhVGp0", "EQGRAdhYAAAScEwMCAAB3ggAAFJWqQC93ABUsDgABh1llV", "D4Bj4BzBMAAAEpBAAHBAgAAFEVqkAveQAVHAqgABiYFlV", "RAZEB2FhoAAErBMDAgAAcMCAAAUxWqQC97ABUcFgABh1llV",
  "MMAgAgVBusoaChgAABhXqoV", "aWBlge4C4GHAAAbtAO4DKwAAAmIJgAABg5ijU", "acGcH0DQIoAAG7wD0GGKAVCjT", "BvYAwMdgDCsZwAYnnS",
  "G/AYZ8GIQAVHnR", "BpgRIIAWrnw", "DhQA/gfA9gsLq5ywL2LaABj3GpV", "DZgegMAAIIjAMCYpZgA6YHVAOwL2LaABjXFl0",
  "BswKWGAEMRgsDgAAHVA4tUgF8aACL2LaABi4llT", "HYHYGYEwGFeF6lgTCwgsBkaOpV", "b8HwbBYMUISlgTCwgsBj5upV", "Cj4OAAJ4zfBwABPH+AoRYAATxziUsCIJbQ8BkXtoV"]

private def bank136 : Array String := #[
  "Ng2AHAMsDfghFgABMhrAYFLeEDQ8BjYvoV", "EwegegAABAQRgGBNUswAd8DqpbwgaABi3Fl1", "BswAAAJ0MIsAAJ0KlhgBAwRgGCwOAAAcCA4tUgF8yADbwgaABiZllU", "NsOVSwwAgoJgYcKAAA4MBRapAL5sAHwgaABh4FlT",
  "b2B2A2AwxnAgaABhVnnS", "FUBk4Bk4B50GDgeAAGhoAkgdAh6M0LjgABjVijV", "G2FgpYYAQsFSwMAJImBgOBoAAOJARDWqQC+hABM0LjgABi4llU", "sB2FhFS4wAhoKlhgBDQVLAwAliYGA4GgAA4sBWqQC+jABkM8ZjgABjTFlV",
  "B8HwAAAFEZg2MLCQzzjgABi3qo1", "N9A9A1MIQABAIFCgqAzzjgABiXroU", "VgFYCAAAKSpYBgBSc8KwzxlgABi3toV", "1sBsAsCETAACiMIqWYYAURrAzxlgABiXjo0",
  "HwfBMEImAAFJhEwAApjCKlmGAFMYwsJDPeAABiYPo1", "b8HwTAqSqWAYAUIYwsDPeAABh4voU", "N7A7AbAYAAAkoKlgYASUFjOPeAABhZHnT", "BvwfA8GOLiEeAABg1HnS",
  "BsAAEHgVLDACDwOOEAYNnx", "BtEKlEAWqnw", "GowxwAWImv", "vAOeA0wOYDKDnAmCwUswAdGAnAsQC+7ABslRgg+EqIWBl2ll1",
  "BzAYcByoBjBpgoRgihRgg+EqIWBlVGp1", "0GA4YDTMIwOYMoNjTNRgg+EqIWBk4wpU", "2VANMAMBQuCYFAAAdSAyBgg+EqIWBkUFlT", "EWAbGYMU0AA9hYxKBGCD4SugBkaIp1",
  "bFgGYMU0AA+hYxKBGCD4SugBkYop0", "BrHMAwAAB/DrEGCD4SugBj2EkT", "GhAYZTgxiD4SugBjYOoy", "BqwWFCwIYD4SugBi3GoR",
  "MsAbLAGXQBxh0CwPBKKKaG9BZLOBl4IpV", "GoYBgcAcwGFRwKKaG9BZLOBlZuo0", "ajAdgxUoKaG9BZLOBk3uoz", "NGAwggAH2CYMY4aG9BZLOBkXIoS"]

private def bank137 : Array String := #[
  "DDAGwwB+ADAHMFMCAAASljQKEgLOBi3GoV", "BEBEB4IRGAAFZ2wAA1FAGwENB4ALOBiVCjV", "GjAMBhCWAAEsZIAB4QJgxjh4ALOBh5opU", "aYGDEJYAASIZIAB4wLGJ4ALOBh0GpT",
  "GwjgABJhZVAAAPKBYiLOBhWEkS", "GWAN4HQOMOg4uMPxQ0AYBjYGp1", "0GA07BipQPxQ0AYBi5Oo0", "GngDAYQQAD1gTBjHBQ0AYBh3IoT",
  "EgMDBiE2AAE5mgAHtAsYlBvGAAYBiaIp1", "NSAwMGITYAATRmgAHvAsYhvGAAYBiUGp0", "bkIsAAJ46qAAAfECxEGAAYBhWEkT", "NmCYLgQAAcTAPKtUgF/WACYBg1llS",
  "DwcIYDhgPQuAANWwBuMudBIABh6CjV", "DfBwhgOGA9C4AA1dAG4ydBIABhxijU", "GGYYAABSZgmCcAYAAAJYgADjIBkPBwNAWBiUFlV", "BjYwAACiNhYVAYAAASIdAAHGwCtUgF/mAD4OBIABhzFlV",
  "Bv4H4Gwa8WMOBIABhZvpU", "GggAgeBEmOBIABhXqpT", "G/B8AwOEhxIABg2rny", "DKAawOG4cuAYAAEpYqGHCXAAOBiWsn1",
  "GzBMCTgDA6AAAOSgGXAAOBhzFlU", "w2giwDiwDvAzBQjgY3CTAAWBiVDqV", "DWgmCYFCcAYAAAJOCAAOUgFWTAAWBh0FlU", "GYwhwBocAaWAYAAeWAgAAFJiFBJ8AABiWEkV",
  "GzBMCQc4AwKgADloBWqQCwCgARJ8AABh5llU", "FGngHoeh3BgABrqAMAAAUYWKHCXA4ABiZCjV", "BRGYJg2cAYAAAJeCAAAUIQABzEAgAAFKFapALASABcJ8AABh6FlV", "N1sLCoDAAACQQLKAAOZgHlWqQCwFgAZ8AABhXllU",
  "GAAACkxYBxYBp4BsZgAAa9gDmZKBNAAWBiZijV", "TpgAAKzswTAoTgDAAABIoEAAc3AMg4NAAWBh0FlV", "EZHMEwTgaAAOcgFFqkAsCIAFwCA4ABh3llV", "TBMGzgDAqAAOdgFFqkAsCYAFQJIAABh5llV"]

private def bank138 : Array String := #[
  "BOmAAArO2FgrUBgAABJYHUAAc9AK1SAWBUACoIt/j42TABlTFlV", "G7gbgDBIgACXgxwUrgIt/j42TABk5rpU", "N6DoDCRAAEggZQot/j42TABkVmpT", "bMEwDC1AMEQqlmADoYBUFiAWBsAD/j42TABj2lly",
  "bsAwbB4MYmCj42TABi4HnR", "DfAw8BDE2TABhzjnQ", "0wpBSE2TABh2Lmv", "CmAwOAMECEDYKCalrAB8wcBiCDgABh6Kp1",
  "NpgMDgDBAhA2CgmpawAejCCDgABh1Gp0", "BsOAaoCljAB+MwEFAKBiDgABhXFlT", "bcAAAeQjA8ClmADqIB4WIBYKQALgABg4Fly", "B/wBxgLgAAASmMDhWAzQQAwBzxi5NoV",
  "bNr2gAJIya9oACSLWAFgPgwABJF6lrAB9CTAGaAwBzxi2sn0", "FWANVgDDA2B8BgACkgAASxDAYzAzQwQABzxi3toV", "aqwBqsAYYGwKvgwABIhDAYzAwwQABzxiYNn0", "QgcIHIBgYYGcGfB8FYwxQADxi3GqV",
  "I0kAAFZ20C0BSxgA9QQwCAAACiNjJAADxiXFlV", "DfwPwJwJwBwAADaUAXg1jJAADxh4ijU", "Cgb4DDFRAAPAgHDBDg8oAAOBh5IqV", "D4HwHwPwPwLgAANqQBODfC8ZIAABh4ijV",
  "bcFwWgAAB4UAnAMFqZIAABhWEkU", "BtwAAAScF8GAAJOCAAH+DMAwPApZgA7OAeFiAWD8ADIAABg5Flz", "BuhIoAAeEDYGEgpZgA7SASFiAWEEACAXlly", "GpAkGgAAbYgCoCEAVCjR",
  "DgUPg+DgYGKWDRqmAWABi5HqV", "b2B2AuB4ZkwaoggWABi4upU", "Bp4B4FwAAG24AongoggWABiYijT", "GwGwJg4r4HDFE8QWABj4mp1",
  "DewOwFwPDMmCMsAAE0TFE8QWABjYupU", "N7A7AXA8MyYNVE8QWABi5Ooz", "sEwAwCwMsDAABHhmCgAAd5AKwOUcEDwWBjUFlV", "N4WAYE4DUsGAERBAAD5gbDhSzAB3sAuCxALCmABUcEDwWBi3ll0"]

private def bank139 : Array String := #[
  "4WAYDgzg1LBgBEwQAA+oGwUsAwApKlmADvoBcFiAWFUACpTZPD9ABj1Fl1", "G8LAMBwZwYAAIqCpYwAfcDYKgADv4BcFqkAsK4AFTZPD9ABjVllU", "BQ+D4KQAAJsIwMUsBimuID9ABj4nqV", "acCYCYGwOGYMCqmuID9ABjZOo0",
  "B9Af0B5gRgNBtBqWDACNggAB/QIYDClmADgUAVFNkB8iwgpk1Fl1", "D0D0AmAzA2gNoBSxgA/4FMDVFNkB6gckpkzFlV", "PA8AAABTGcCcAcBSwBgBWdUU2QH6AkpkRijV", "BcFwTAGAAAHqwDxxqimyA9wApj2EkV",
  "BwHAAAAUYQAACnCeAeBcAABumAPhqimyA8QsBj1ijV", "CgoAAAFKEAAAoIKQJBoAAG6oA6IKqKbID9ABjVCjV", "b8HwAAAJ2CMDFLByqbID9ABi5xpU", "GhAEGimGU4bID9ABiYmpT",
  "DVgWDwoRDD9ABhXGoy", "DTwDwKFLBgBFoFoX9ABhTjnR", "BhWB+wGYEWDFLQHWG0CgABiXGo1", "BlgGBgHquAa8B2AwHDAY4Gx40CgABh6Gp1",
  "Dc4DBgNaA2QOQMDjAyg80CgABhYGp0", "BscBqQHoSKAABvKAIhQigABg1ijT", "DZgUsYAPZAbA4AABxCAOLVIBYeQAKgABg4FlS", "GFh1AYJgBgmAGYCYBgAG9IA4pvgAFjxi1ijV",
  "azAMwAYBhTFvgAFjxiZuo0", "UmU8AACktgNgDAxWXgAFjxh6Oo1", "GqtgNgDAxWXgAFjxh5Oo0", "UWDYDYAwMVkQ6QAADxh5uo1",
  "G4G4BgnAUQAD5QG3NcsAADxiZLqV", "BKbAAArO9B0DCoFEAA+cBkcsAADxh1mqV", "GhgNQDUAAAH0gMwJQpZgA4xAElsAADxhXFl0", "JQHdjBJAACRgyUtYAPrAYsAQ33MAA8Bi5qpV",
  "BoSAd2YSQAAkoMlLWAD7QGOCWnMAA8Bi1DpV", "NVmBNNYJoAAScGalrAB94C2BMGnMAA8BiVGp1", "NXA3A3AxYAADf8AXgcHDHMAA8Bh5ijU", "CkyngAAUloOg6BHAAA0AgBkKKEsAA8BhaCjV"]

private def bank140 : Array String := #[
  "NVaDoOgRwAANAYAZCihLPIDQ8Bi5CjU", "igG8C4C4GHAAAaBQA3B4LBjjmdQwaABj5ijV", "0YN8A98AwAA/kBGBFLMAHIIAyDmdQwaABjXFl0", "BSZTwAAKTINA0CKAABoJADoCHCWdQwaABi6CjV",
  "arINA0CKAABoLADoCHCWdQwaABi5CjU", "wGBhQgAApNEAA/OARgYxwUJZ5AaABjZoqV", "NMGGKEAAFEaIAB+kAmGJQJZ5AaABi5IqV", "G5mpwAAB+sA8vhWLZ5AaABiWEkU",
  "GzAAABJoF8GAAJNAqWMAHhQCMFgcAAA5NAHFqkAsUoAF5AaABh5FlT", "DbB4VSxgA8OATDhQAAHJ4AotUgFinAA6ABg3llS", "G7BsDDGbC6ABg1nnR", "BncFYAwUQADxYBqoDy3DAsAWBi4rqV",
  "E4yMAAFZ3QuAwogAHjQDUIABFFHDAsAWBiVmqV", "NmCYAAARxAADx4BMFLMAHK4AnAsQCxXgATAsAWBh4Fl0", "sLAAAApL4DAAFJAABEhAADyIBMGFLMAHLIAqCxALFiAB8AAWBhaFl1", "DbCwVAABFhAADyYBMGFLMAHLYAqCxALFmAB8AAWBhXll0",
  "DZgmBQUFLBgBGhGCgAAcugDIWBg0FlT", "BBgHBgGobEMBvB4VhgZh+JAKBZzxjZmqV", "DcMA8MA3wIMDsMeC5AKBZzxi1Gp0", "GoYBoYB2FwABopACIKBZzxiVCjT",
  "GBgwxWBzQADwUAcxKNACAOBh6Ip1", "BpgYMMTQADwcAcxKNACAOBh3Ip0", "NlgOWA1AAAPCQBUsBgBOhpbVQLOBh2EkT", "dgdgLgPgYAAnJYHBwZ4AOBZzxi5toV",
  "a2bzQAE0W4BuA4AAATRepawAelAOCAOBZzxi2sn0", "LANMBMDYHwGAAKS+BgACeMwMWGaPIABZzxjXtoV", "Deg6AYHzMAATIaZAAIhA0PIABZzxi3rp0", "PgMAAUlMBMDYHwGAAKYvgYAAmwzAxYZpIABZzxi3toV",
  "aqmAmBsBKAAAnQzAxYZIABZzxiYNn0", "UB0GkAZpAHGBhgdUl2FgArOBj3GpV", "bdjA+ZgACYgyXYaALOBi4rp0", "CgvAMAAApN2YPmYAAmYM0AA9mAaZAAIrAqtYaALOBjVjp1"]

private def bank141 : Array String := #[
  "Og6CMKQAAFEVgzYRYSPAOBi5xqV", "DdRgMDCKAAePgCwxjhYSPAOBiXIo0", "GBgwxGjAABSaIAB5CAOYlHlAPAOBiZoqV", "acEZMAAFEVVAAAPIwBUsBgBM4EAABM4G5VAPAOBh2EkU",
  "2YJgfAwABPQdFAABGoEAAPegEYFLAYATSBUswAdCgCsQCxugAfAOBhVFlz", "SHGAjAIwGYBhMDHhg8ADxiXtoV", "BpeAYYAYAAAI5AzApYDACbQKlmADokAVLAYATRWIBY4QAJg8ADxh1Fl0", "Bh0HQCgUEAAKTWY4MAADxh3qqV",
  "bwlAJQCowPUtYAPigHKgoMAADxhWqn0", "XgMwMGGKIAB5eAOYlEhgAABhXIqV", "aaAsGsGoAAB5iAKlgMAJ1AgAAJ1AypgAABg2EkU", "aOBjgbGgmAAGlkAKlgMAJ8PLQARijT",
  "DaPUs1gBOWzeaAAnLcA3AcKWAwAnIAACc454A3ADxi2sn1", "DoOgGB8zAAE0aalkwAiOApRqTAHADxi3qp1", "nRS8BgBWdTATA2BVSwGAE8QAAE8WLDHDAHADxiYNn1", "EELgeBcBcA4AADTCAFSwGAE3BAAATcFyQkCAApixijV",
  "HAa8BnBnB1gPmYAAmwzUtYAPqgFsCalkwAiaAzpxCQ4ABjVGp1", "G3A8C4C4GHAAAaZQAqWAwAnYLgrOpCQ4ABi6CjV", "N0JBoGgRQAANM4AVLAYAT0EAABPQaNXJCQ4ABiZijV", "BwZGRgAArOqAAAehgCpYDACY4CAAAmOAzK4YA4ABh2EkV",
  "BswTA+ClmMAJmCpYDACZggAAiqAgAB90AjApYDACZICpZgA6lAFSwGAEwgViAWP0ACYA4ABhVFl0", "2YJgfAwABNQVFUsGAEVwFSxgA++ARgLBQAB1OAIwq1SAWP8AC4ABg1llT", "UfCYAAoGAvgMAAUDAXYDdgNQAAD0kAVLAYATNAQAAEzQGkDALOBh2EkU", "2YJgAABFsBAAD8YBVUsBgBM8BUswAdVgCsQCyBgATALOBh4Flz",
  "JIDUgMWAxYDsRgAA05gBfBSzGAE5AAATmjUmAYAYBixijV", "TAZGRp6YTUtYAPzgGmpZMAIvgKOGAYAYBiVGp1", "bMEwAAAjCAgAB+kAgAAJsKlgMAJqgKlmADrEAXwUsxgBPFYgFkJAAmAYAYBh4Fl0", "2YJgUsGAEYwFSxgA/WAaVcFAAHWYAkq1SAWQsACYAYBhXllT",
  "BLAcwJgJgTgewAAAJyxYYZPgADDxi2soV", "YeKAeKAaGEyAAE0ZoAB+8AqWAYAURAZkAAjOA6mZIAA9jxi4Lp1", "UUuAwAomAqWAYAUTAUsA0sA1AAAPWQBUsBgBN0BAAATdAbTJAAHsBiWEkV", "GzBMClgwAjWAqWMAH8wCAAAmoIAACb4CAAOuwBWqQCyJgAZAAHsBh3llU"]

private def bank142 : Array String := #[
  "BJgHJgHkGYDA+alxGAFJmgAH9QDTIABG0BMO/U0IJpXsaYnOBnaLp1", "bLAcsBsGD5qXEYAURmgAH9wDTIABG8BY7U0IJpXsaYnOBm4Lp1", "BMEwKWDACOICpYwAf5AIAACdggAAJygIAA7BAHVqkAsjIAFTQgmlexpi8BmXllV", "2YJgAAATEEAAEcwEAAP9gEYAAAE9BUsBgBOcBUswAdhgCSrEAsjYAHQgmlexpi8Bl5ll0",
  "bYWBigAAjqAgAB/0AmHiqWAwAnSAqWYAOxQBWIBZHQAIgmlexpi8BlTFlz", "sLB8FLMYATlSwGAE5AABHcBAAD/4BMAAAEwgVLAYATrAVLMAHY4ArEAsj4AGwgmtsaYnOBl6Fl1", "EwTA+BgACaIAACaKlgwAjyAqWMAHgIAjAAAAmMCAAAnaAgADskAdWqQCyQgAXLCCa2xpi8Bl5llV", "2wsHwUsxgBPFSwGAE8QAAR7AQAA8DAEwAAATKBUsBgBO8BUswAdlgCsQCyRgAbCCa2xpi8BlTFl0",
  "DbCwfAwABMhJVLBgBH0BUsYAPBQBMDhcQUAAdmgCtUgFklAAiCa2xpi8BkzFlT", "G7BsDAAAI/gKlgwAj+AsYAACLkAia2xpi8BkYnnS", "G+HhgEC4jsC62xpi8Bj1HnR", "NgAA8LAFSxgA8LAEAAPcwBy2xpi8BjXsmw",
  "BsGgK6gKlpi8BiWKmv", "0AA2jgBUswAdrgDrgLpi8BiUjju", "BuZSQCp8Api8Bh0omN", "YMYPwPAYnBoNDFBDvLBhABj3Gn1",
  "NUwDsBgMAwLYGMEO88BABi5rpU", "G8GDAwXhiO88BABiYrpT", "2YLg+AwcGFg88BABh0Fly", "HANcDY0JhcDGDqMstZggABi6Rp1",
  "0HANcDY0JhcDqMstZggABi4qp0", "NGDoDBgYJwUEtZggABiYKoz", "OAfCsB41QBzFOjAACc2aTq3ggABjZrqV", "wFTADmgAAmjowGAYEsDwONW8k4ABjaKp1",
  "BowKsAc0AAE8TBgYJwkNW8k4ABi3qp0", "CwHMCghhQwYKasZYgABjUFl1", "FEAAE2GaAACbDMBhs4Yw2B2Apq3ggABi4ooV", "1YAAAE6GYNbgAAAkYJhYMGC1SAWUsADq3ggABiZllU",
  "a4cthoAAASUFjjGFqkAspoAG3ggABh3llT", "bkFgw4vggABhWDmy", "axUJnh8AgABg3IoR", "G/A+AAAaMDYAVkkQ"]

private def bank143 : Array String := #[
  "UFDoOgGBicA4DUiOABABi3qp1", "EQbECgoTgaA0GOCOABABiXGn1", "BswTBOBuAYOAAAQxYWBYgFlZAAiOABABh5Fl0", "2YJgFAoMCFLDACBCtUgFlbAAuABABhWllT",
  "2wsNAIGKAAAgw4sQCyugARABgzFly", "PBUGMGPAjBwe0M4dIABjZQp1", "Da4DDgOA+AxcBjQ3hIABiVmn0", "FoCKCgiAgAABSVLAMAKS0GaGkAABh6Gn1",
  "baAigoIgIq0GaGkAABh1Gn0", "BrDBwEEGkAABhWjpT", "eHg8BYFWGaDYAABh6Sp1", "b4eDwFgVYaDYAABh5Hp0",
  "WBYHCwsFLAwAkILBgAAELBxhYgFltAAqaCAWABiXll1", "BYFgcLCwUsAYAVlSwMAJGCwAAENBxhYgFlvAAqaKA4ABiVFl1", "CwLA4WFhqoAAElBYUsMAIeDjC1SAWXEACppoAABh1llV", "GvA8AYDBLmGAAACdDpoAABhZtpU",
  "GyEgMGIjHLoAABg2spT", "NYYUsDACVg2KAWDmy", "G/A+AAAaSAgABA4FSwwAgcDYAYEkR", "GhBEAABpYCkLIAVEkQ",
  "G4QRwAWCjP", "twDzELAOA2MqEDFA7Lesz3TbppgBm3HqV", "DTAOA4UDWCuDWBjAPLesz3TbppgBmTjnU", "NKBwfA2KKIDyhYgFmDAA+sz3TbppgBl5Flz",
  "DZwDDDgmgsz3TbppgBlYNny", "LLA1g+AwNgAA1cBocJDDvDPdNqmNpgBnXEkV", "GmEkAAJI1B8OGeBGO8M902q5pgBmYwpU", "BpQOFQMMNBlCxALMWAB8M902q5pgBl4Flz",
  "CjqC+CoT4GPAz3hnY2iXpgBmYOqV", "Bp8BMBwHwEhwHge8M902iXpgBmTjnU", "CwVIA2wNUgDTAzBiiwxYgFmRAAme8M902uVpgBmzFl1", "OA3wIOA0wLwTA1gAAAoiZ7wz3TbppgBmaHnV"]

private def bank144 : Array String := #[
  "BooHEEKBrBCCwZr7x9AABiUHnU", "2SAAEjBnAMMjgqXx9AABh4Nnz", "DVFKBcBh9AABhVGoy", "koA/CQ+PDQ8NAADawGYPQQzxlqAABizEkV",
  "NHA4gogsKoOwIwDzxlqAABiTjnU", "BtwGGOEhlqAABh4Nnz", "MDBwNAkQKkAAEiFoM8zywkABi1mqV", "buBuAAABJhGDLgcODAzywkABiWCjU",
  "XAmCYDgXAkCA8AQzxwNABizjnV", "UgdIHQgABMhMPPhwoQzx2gABi3rqV", "QpEAAKzEEQW2EIWGKiGeKAABiUHnV", "NmQAAnQzlQAAnQ3AYZOESmeKAABh4Nn0",
  "DeUYGI4AAAJKC4eKAABhZKoz", "aYZKDi0KAABg4Koy", "G2FQGCKDC1SAWbEACAWllR", "BuhiVEAWjnw",
  "BphJkKAWKmv", "0HgCB4LDND0Owwhz3+AegBjaHnV", "3QeAIHgsM0Owwhz3+AegBjVHnU", "DegYYOBsD3+AegBi4Ioz",
  "RYBxYBwnQAAnMsBweGE4ZagkegBj6Rp1", "bFgHFgHCdAACaMsGGE4ZagkegBj4rp0", "D4KPgsDBirzhl+AegBj3GqV", "24GwGwJgUsAwAoirMDHDhl+AegBjYnnU",
  "uC4GwAAACktgTAxMDHCjnhgsegBj1nnV", "NDQeAAAAoi8Fhm2GEKOeeAegBjVHnV", "bCVAACfCAAAnw6uDDBwNgOeeAegBi5oo0", "bCVAACYgiLRmKDweeAegBiXIoz",
  "BssGYxxeAegBh4Nny", "bcFQAAGnwCiYegBhWkkR", "BtQiYQegBhWjnw", "DBIOwsHBQYxHg0cMHosI8BkYopV"]

private def bank145 : Array String := #[
  "NqYJgYGBghzRmDQ8BjVnnU", "BQZgWGYB4B4FAAABSdBxzRmBo8BjzjnV", "MKsLDAAACiPBhmuOaMQA8BjZHnV", "BowWFhqpYwAecCYUMOgOaMQA8Bi0Fl0",
  "BowWFhcAAAekCYGDDgtUgFndAA6MQA8BiYllT", "G5cFwKAAAQ4QADV4BsMQA8Bh1kkS", "DeOBAAAPaBYYxapALPCAB8BgzFlR", "BqA83MA3MAzBiilrAB7wMoUOKuygOABjVmqV",
  "0YLCwUsYAPiBMGg2FBYgFnlAAquygOABi5Fl0", "0w44MAAA+YFhNSwYARxxapALPOABuygOABiTFlT", "Bx8YAACcmHh4GCljAB9QLAAAIkPCxALPSABUUcUDwOBjVFl1", "GealgMAJomHHBgAAH3AsKWDACLDmrVIBZ6wAKijigOABi1llV",
  "G7gbgDAmAAAAnipYDACeIwSjigOABiZxpU", "G9B0BgsBKYTigOABh4qpT", "mCjoxg2DYBgUsYAP6BAABEQbBYgFnxAA+M0AMLOBjVFl1", "TBaBaAMFhYDAYapYMAImCx4zQDwOBizFlV",
  "FB8B8C0DDgUsAYAVneKPGaAOABiWCjV", "BoAACZDMEwMUUMGaAOABh0HnU", "2YJgZVglGgAIJAsMNgaAOABhZIoz", "bYWDgoZjwOABg3Ioy",
  "24LgAACDQIABs0A6KpYMAI6DOABg3EkR", "DAYMBxwHWBKNAAQeBMIkAAjLYDmuF4ALOBj5Io1", "DQwMMDlA7g0MYiQACKLwObJ4ALOBjaIo1", "Ddg2AYJgmpawAeeAywPgbJ4ALOBi5Lp0",
  "pMZMAAFJ8PAwsJqWsAHogM4RBJ4ALOBiaLp1", "NV8PAwsJqWsAHpgM4RBJ4ALOBiYrp0", "YBgZAZAzAzAYAABGhhBSRwBgOBi1HnV", "MAwWFhpgAAAURUsGAEVgWFJLAAOBiTFlV",
  "aMAwbBsFwKWMAHsgJhqAACLQNgsQC0GgAZLAAOBh5ll0", "GmBh4eGgpYwAe2AsAAAi8DwsQC0HgAbAAOBhVFlz", "YGHHCljAB7oCxwAACMQOKWAwAnKxALQiAB0HAWABh5ll1", "DRgGCwsAAA98BMEUsGAEZgWAAAE0ZHAWABh3FlU"]

private def bank146 : Array String := #[
  "0wMOOFLGAD4QFjgAAEagVLAYATxWIBaFQAIgjsKuNTDhgpmzllz", "FYMMHgHgUKWAwAnIAACcuOCCOwq6Xs2RgpoTjnV", "DBTBMDClgMAJogAAJogAAjoLGuWsQR2FXSY2RgpoZHnV", "DC2wsMUsBgBPEAABPEAAEfBxVxwQR2FXSY2Rgpn4nnV",
  "DAMFhYAAAJkIAAfSAmGqWDACPQLAAACfCtUgFodAAuOCCOwq6TDhgpnZllV", "NMDDjhSwGAE2FSxgA+sBYAABH4HFLAYATEFYgFofAAuCCOwq6TDhgpm1Fl0", "GmBhxxSgAB9oCwpYMAIggOGKtUgFohAAiCOwq6TDhgpmVllT", "NuC4AAAROBAACCYCAAbzAIAAIhgKlgwAiGA2COwq6TDhgpl4kkS",
  "BuhoJCgABBUBAAN6gEUFkOwq6TDhgplVEkR", "GnApYwAfmAgAB+YCuCwAAerAIq6TDhgpkXsmw", "1QUsYAP1AdQWWgWTDhgpi2Imv", "aAAaIYAJBDhgph0jju",
  "JgmAYIQJwcPgYMDGaWAFjxjUGqV", "GxgRgLAGAmAGB8AABv8AmaWAFjxiyDkU", "sAjgGjgGrAIcAY4AwBgSGM0kAIsBjXsnV", "sOw7YDmDJg0AA0DAEYLAAAAoiYzSwAsBi6EkV",
  "N4+O8DsEsAADQUATDjUzSwAsBiWkkU", "DQcA8rAMO4IwzSwAsBh5Loz", "DQoDS4NCYSwAsBhWroy", "1QUHQBg4YsBgzFlx",
  "8C4C4BgUHIDBJIxx4aABi2Im1", "GmBhOAMDAAAIorEAtH4AExx4aABiXFl0", "C8D2D2DMLBLBTAMAA0RAFjiRjhTgABiyDkV", "NMDCcDoBgYAABEhWIBaQwAJjhTgABiYFl0",
  "WFgYUEAAKTcGcxiSMcbYDABjYLqV", "YGE4AAABREAAAoQ6MDgwAACNCsQC0jgAZGONAABiaFl1", "1hioNWUwowAAEeFYgFpJAAmONAABh2ll0", "GjBgwNgMbBw4ONAABhZGoz",
  "DTBDB4M8CKNAABgzDoy", "DdC8A4DgAAHFAqKARijR", "GuExwAXKnw", "HgB4BEQEQEguMMGS8GAsBjZLp1"]

private def bank147 : Array String := #[
  "BMDTA7wA4DDgNYNypQQID2AwkpkaSp1", "LgLgeD4D4AAAQxHAzJQQIDuMNApkWInV", "SBINCwsE0AA0pAEwEFVBAgPYNApj2kkV", "NfgH4DKwKwLgjDBAgPYNApjZrpU",
  "bCBCAlwXBoTAgPYNApi1mpT", "aoKDoDoAwcMPYNApiTFly", "CwAsBTgTgHBmUKOMcD2B1Apk5HqV", "DsA7AQsALATAwxRCpYcD2B1Apk6Sp1",
  "Br4D4EOAOBYZkqpYcD2B1ApkZIp1", "aMAwY2A2AxsHDhYcD2B1Apj5mpU", "DTAwR4HgzwIocD2B1ApjTDpT", "3Q0CDgOAAAcCA0r2B1ApixijS",
  "aAAENBa5gAIaC4THD2B1Api4Knx", "b4tFhD2B1Api2qnw", "NooUGFqkAtOIAF1AphzllP", "VgNWA3CcDnAzAAA1DAFhIhSzQGhgBi3kkV",
  "NAwDAwD2CYMTAjCzQGhgBiZupU", "0GA/CwRYJjQGhgBh4OpT", "GngHgVgVgDAoWhgBhWsnS", "Fh8cBgYwUmIwGIEcAMcsBjZtqV",
  "WAXAFwFYAAAEkawBg2ECWABgBiZMnV", "BowSgcoG+BMQACWNMcCWABgBh2jp0", "DX4B+AsAAAJEOWABgBhWDmz", "akCQXAy3AYRgBg2InS",
  "WALALAGCWDR9WAEABi3Kp1", "EYHGBygdhqwTCaKWAEABiaOp1", "GxgcYHKB2CwTCKWAEABh2qpU", "NlA5QMsAsAYGgmuGAAkQ2AEABhWsnT",
  "Dag6gywCwBgkJlEABg3Mmy", "BKAZQcMB1AiYEYUaKCFgABiXtoV", "aGgHGBzByEAAkjYULBMKCFgABh2jpU", "BpwAAASxOAwigOa4YACQgiFgABhYsnT"]

private def bank148 : Array String := #[
  "NLAJSwBgUDFHxmYAYBjYMmy", "XcJYAASlYJYMcJ1FLD55BIYBlaNpV", "Bt3CWAAEkZCAASoXCcEolFLD55BIYBk5tpV", "DYRa7YACWLXDAASxLAAAAlwlgDBNcMABKQVLD55BIYBkZsnU",
  "CEWu2AAkQtcMABIhLAAAAkIJYAwSm12MABSZrhgAJWCYpYfOYAYBkZsnV", "bCOAAEmEAACTCWAAABIwSwBgVgAAJaCpYfOYAYBj5Mm0", "bCLXbAASoWuGAAlQnAAABJQTgMJrhgAJeDYfOYAYBjWInT", "bCOAAEuHlOBxTgMIIUfOYAYBi2Imy",
  "BrYDYDHg+AYOYAYBh4Gnx", "a8DwYIRAwYBgzDnw", "xlgWDwZUw2B5T0hI0Dxj4tqV", "b2BeB2BMEMDYFhYKSBI0Dxi2Im0",
  "PgyD4LCMDBtAYACkvBwpSQHADxi0GqV", "BpYEwFgDwFg1wMABRFUAA1/AHhSQHADxiSDkU", "XcFuBhIPBmfApSQPOABi0HqV", "1cCYFwDgwAA2DAEwcJVSQPOABiXEkU",
  "BoLBoFBAAACktcDAAUkAA2FAFiiAAAKYqSA4ABh6EkV", "a0Fg0CgioABsOALFESqSA4ABh2kkU", "GmFYFYFwWZYSA4ABhYroT", "aYNgNgMIw4ABg1Gny",
  "BaBgEAQWEhWGS4AABh6Pp1", "BtoGAQBBYSFGS4AABh3jp0", "DTBsBsBjwAAAliIS4AABhZGnz", "BYGGwAAAnKadEoSIAAkQ6GAYABh6KpV",
  "BtgYbAAACaKdEoSIAAkw6GAYABh2qpU", "CYJgDAMAAAE8XCOCRAAEqFRR/BwABi3KpV", "LCwGBgAABMh2iUJEAAS4VNPBwABiWqpV", "BgYZWBWBcFmapo4AABh4roV",
  "NAAAToTBsBsBjwAAAkYJKxo4AABhZmn0", "N5WHgeDBAAACSg44AABg0Gnz", "1hxaKAAAgsCcC1SAWtEACATllS", "G+HhoSIAVjoR"]

private def bank149 : Array String := #[
  "DTgdAdAMHheHsBhTFlw", "Dg7mAO5gDvjyjFHF8BjABj5Hp1", "NAwDkwDkwDlgxwlHF8BjABjZOo0", "BgcYHbgngGngGAAAUmwAANqwBYy0o4pgDABjSDkV",
  "GlgFgDArYo4pgDABi4snU", "wGDAYAABSZYDI8JwSiU0F8BjABjXuo1", "ChAABRGk6AACiJYBYDwDBtimgpgDABi4snV", "G6jAMFhYNgTDGgpgDABiZtpU",
  "aYGHHDwWYpgDABh4tpT", "GuDhsExwpgDABh2Lmy", "DTgOCQMJDABg2InR", "eHguAuA2RgAIzcGEhjnIAABi4rpV",
  "G2Fg2A2AcAYFhjnIAABiYjp0", "MDD4PgsJTwAAKS8FmOGPoAABiZRp1", "BpgYfB8Fgq8FmGPoAABh5xpU", "GuDhsGwNiYACLDMcPoAABhZLoz",
  "BtFHh4NiYACNDYAVjoy", "04Dga4wAEeHlMOAAAgMCAVFlx", "zgHLgHLgH4bAjGaUcA9IYBjZLo1", "DRID6CHAOHAPYGMUcA9IYBi2LnU",
  "OgboGAAAUmkDpAxDwsRTQA9IYBi1no1", "DVaYDpgPi4JYMcLQA9IYBiZtpU", "DawOsDI0JwSi9IYBh4tpT", "KwPwLQLQAwJwYESSA+QYBjWqpV",
  "a0FwXBhYCwTCSSA+QYBi4tp0", "rArA/A4lTAAApIYE4MX4wA+QYBjYKqV", "LguAEDSJUwAAKIjBUZ4wA+QYBi3qqV", "GyngAAUx1nAnATAAABFQYQCFqkAthYAEwA+QYBiTllU",
  "CYBiYBmBhxxVCOaAKkDDxjXKqV", "CwMDBMB8AwABWdSAAABPhAAN3wBWBwwAkDDxiyDkV", "RgZgYOHCg0FRYOGeAkHWBjZOqV", "LwHgeCwOAAABMwQADeMATDZVzwDEgYBi4EkV"]

private def bank150 : Array String := #[
  "MgkJDjVAAABNQQADeUAWFbVww7AaABi3kkV", "3oDQDQNgmKUw7AaABiWLnU", "DdgLALA8BgkWw7AaABh5Mmz", "b4HAcAgYSaABg2Imy",
  "GnAcBgcLwAAECQFYgFsdAA6ABg3Flx", "oCYB0BnQGMAAAIpA9QHRrVIBbHwALjiAGhgBizllV", "G7BsEwYmBGDiAGhgBiZOp0", "FJjJgAApPh4WCLBMCAGhgBh6Op1",
  "Bqvh4WCLBMCAGhgBh4up0", "bsGwVgVgAAAiwjAoWhgBhWsnT", "sAwDAkHMIABOdDKJyQAMMDxi3tp1", "B8AMFwXBaBaAAAb9gCYbgWuSABhgBiXEkV",
  "GwbBWBWAAAAniAACIgjBs5oABgBh6MnV", "Bvh4XBcAAACZCAACJgmFoABgBhWInU", "b0HQGgGgMrXGAAioJgBg2Dmz", "CzAOzANUDMLCmJzQAQgDxi2qp1",
  "FgMEgSB8AwABWdMDAAA0CgBUHPAAgDxiSDkV", "JwOcDmAYEwIwwRfACgWBi4Np1", "Kg6g9sDBYJhHPACgWBiXtp1", "BiwOA4HgeAAA0FgBMNtXPA8EABiYEkV",
  "ZwoKGyEgAAaDQAsKxK54AEABh3kkV", "G7BsBYBYAAAIjAjA0E1wYACfD4AEABhWsnU", "Ddg2AsAsBrjAARKBGCQhFEABg3Mmz", "Hh4HAcAAACcgAAicCYTXBgAJmCYAGgBhaMnV",
  "Ng2AsAsAAABNFrjAARSBGDYAABNQXBAAABhZsm1", "3w8DgOAAABPEAAEVgTCa4MABNwRAAABg2InU", "b4eBwHAStcYACLQJhSKAWImz", "acBwAAAi8C1xgAIvAmAAAIqgPAAAQ3AViAW0sACAYlly",
  "BqgoRCsLgpAAAQ5AViAW00ACAWllx", "DTgOAAAcSgD2C5wAAH3wCAXijQ", "1QUAABxOAKEYQKAVijP", "LguAwtwNwPDMlBFLpcKwr4BgpnZoqV"]

private def bank151 : Array String := #[
  "0MAMCMA+APgAADRKAHjgfHwJkABjZkkV", "aGgxNA0AgibCHwJkABi6Ip1", "boaDE0DQCCJCHwJkABi0Hp0", "NsLAYIgiAAA0VgBIIHwJkABiSDkT",
  "NLALAcDAwsJkABhYvoS", "NOA4KGGJkABhXooR", "2ihQUJkABhTjnw", "B1AGGQaFMB0wHWBP7TwABjYOo1",
  "DWBgYfAfAUDYDhP7TwABi1Ip0", "a+AmAoAAGjcAPYH2Bv7TwABiXkkT", "DRgGBQZA1CzTwABhWKmy", "cBwAAASkYBgqC6A7NSAEGgBiWKnV",
  "DRsAGwBrhgAJImDsAwxSAEGgBh2Im0", "PADwAwMPgPgNoDAAUnMNIDwABh0GqV", "1MBMBrgYACiKoABpBADxxIDwABhXkkU", "0AACTC1wwAEmGwpjwABg5Qoz",
  "NpeKzwABg4Noy", "N44sLDwABg3noR", "FsaQYzAbMB9gd5TgwUkAOBi5qqV", "DWNGgGDsD7Ayg5gwUkAOBiVGp0",
  "NSYJgKDKDGByATAUkAOBhzFlT", "wODmDnAPnAMYGFLGAD3gSgWIBbfwALh7CggABi4ll1", "YVgGCwJgaYGTAbcBuweLCggABiaGp1", "1i4GHBYNYMsDdA8LCggABh1Gp0",
  "N3AXAECwMsDAAHLYA7gEqggABhRijT", "G9gfYGqBQiggABhYLoy", "DGx0dIAAJSMGsB6wHMJJwGgLOBi2LqV", "BtHRgAASRmCYPQP0DGBMBSxgA/YFwGgLOBiVFl0",
  "GNjZAopcGAEsRg7A+wPQmHOAkAOBiVGqV", "1yAcgFLAwAkQzBMDoDoAwKpgOAkAOBhzFlU", "G4BuArApAABJhWBsBsBjYJ9wAgABiVmqV", "B0B0C4HBweB4M3w9wAgABh1GqV"]

private def bank152 : Array String := #[
  "Bu4G4C4BBwHAAAOawBUsAwApjqYYOmrAOBjxijU", "BowDAmAAABIQVLAwAkILEYOmrAOBjZQoz", "aYGCwGLkOmrAOBi4Koy", "OMA+MAywNoL8NUDqEHIQbBQoOBk5qqV",
  "GpYBpYBtQDQTFCHIQbBQoOBkWrp0", "B0HQNgOAAABSVLAMAKS4JloQbBQoOBj6Np1", "G9B0DYDgq4JloQbBQoOBj2qp0", "NbAbAFAFgGGIQbBQoOBjWImz",
  "NgNgUngABKhFgBYBswwAE5YYrBhBsLAOBj6Ip1", "a8DwDgDgNmGAAmjmRhBsLAOBjXop0", "aAABIQWuDAATx1AANPIAeOBBsLAOBi3kkT", "DXBwMKMUAAEagWBsLAOBiYvoS",
  "NooYq4XLAOBhXooR", "HDDB4GUFsaJ4doVQALOBi5oqV", "bxoDwGPAYAAIougGGAAagQA8GFiqAAYBiSDkU", "Br8A/ABgPgRhiqAAYBh3LpT",
  "OYDmAa4MABOTgOBhYKUEWAJDDxjWIm1", "EYEYAYGY1wGAArOgAGocALCghQADDxiyDkV", "XAGFwBgAAJ4jAYCwDDEoIcJBgYBjWInV", "bgG4C4IRGAAFZ0AAEeEAA1FgBwYFVBAgBgYBi3EkV",
  "3ANwFwAAAiIOtcBgAKyAAajQA4MGqghw0AYBi4EkV", "HQHQNCERgABWdAABEwVQADUeAFDAlUEKAAYBiWkkV", "1+AfgAwAAAE+FrgwAE+F8CMMEKAAYBh5rpU", "GwgQgDAIsQTCKAAYBhWrpT",
  "BqYCYCwEQBEAMDCljAB+oCYBg1Fly", "CwsOw7CcA4MkDBxhxAaABi5Pp1", "DM8wwMHgLgjDXGJAaABiZqpV", "bYJgJgLAMAAAEsWFLGAD+wFYgFvLAAmJAaABh3Fl0",
  "DhYFgcAAACktcDAAUkwAAAkQ4pYwAf6ArEAt5oAEw4AABhaFl1", "N4WBYHBUwAAAkw4pYwAf+ArEAt54AEw4AABhWll0", "G9B0AwEgEgaEw4AABg1GpT", "BqYCYFg6A6AMHKwATFlS"]

private def bank153 : Array String := #[
  "EwTAMAQYQYYFmKaAEgYBiWKm1", "wMFBMBMBYNYUsYAPDgFSwMAJIrEAt64AFRwAAYBh1Fl1", "0wzD4bAMBgzHBwAAYBhZmpU", "GsZDwMGCJQYBg4GpT",
  "FBAYDBgMj4PgmgcsAADxh1mpV", "aGGBOAZOAYAAIzAoAAarwAkEa4JIAABh3EkV", "NTATAWAkAYAAAE8WFLGADyIBUsDACXCJIAABhZFl0", "B4Zw2A2BAAAFJo1ylw2AFJcHFOAaABiYmpV",
  "CCaQ8DwQAABRGjXKXDYAURoc0AaABh4GpV", "pimAmAsGjAAAAnQsKWMAHlwCpYGAElBWIBb5wALlgAABhaFl1", "aSrAsDgYAAAJ8OKWMAHmQCpYGAEnBWIBb6QANgAABg3Fl0", "NNATATAWAYBFYAADzYBAAAlIK1SAW+sACAWllT",
  "sCwODXKWGwAnKlgMAJyYZiljAB50AqWBgBKwViAW+0ADIKABABh5ll1", "1MBMBYGuDAATRAAATRGAhgAAPPgEAACWgqKABABh5FlU", "GrAsDg1ylhsAJ4qWAwAniYYpYwAehAKlgYAS8FYgFvxAAqABABhUFlz", "CMOGwGwGFLAYATkAABOXBxRgBoYBi4mpV",
  "CY0h4HgxSwGAE0QAAE0aHJABoYBiYGpV", "E8UwEwFga4MABOhAAAToRg1gAAPTgEAACRQK1SAW/cAC5IABABh5llV", "apYDACZCsCwODXKWGwAnwqWAwAnwmGKWMAHqQCpYGAEjgViAW/kADIABABhVFl0", "GsqwLA4NcGAAmIIimGAAB6sAgAASSBWqQC39gARABg1llT",
  "DSCDgOAAAdpgCpYGAElgVhRABgxijS", "GsMGBgmCgABA+ARABg4Hnx", "DcxhhCBRABg0Hnw", "CKAaKAZYBgcGWBUhgGwoorxVwrNB1Apmzjn1",
  "GzAx8MFYBxgorxVwrNB1ApmZxpU", "BthmRkwrxVwrNB1Apl4opT", "NmC4UNwBVwrNB1Apk3Loy", "I4DVgNikMEUUULQrNB1Apl4nn1",
  "2sBWA44DMPCmCUULQrNB1AplZxpU", "24FwNgQrCULQrNB1Apk4upT", "SAxIDeDwqKY4EMV46UKB1Apl4PqV", "GvgPgAAAJo2EwFgOHgYrx0Ix9B1ApmTjn0"]

private def bank154 : Array String := #[
  "TYA4YDhgNYCoDeDAADXKAFiwhDBACEABi3kkV", "EcBxwGAAAmQqwGxVpgAAAUREMMAEABiaHn1", "NlA5QMAABNhXA8qY1MMAEABh0Hn0", "G7BSgAASMFMCMMMAEABhZOoz",
  "DfBRVgmEEABg3uoy", "0sAYIgsEABg2snR", "BwHBMHcGWBplPAMBhlgBhgBi3nqV", "BtwdwaYGUkHBBlgBhgBiYnn0",
  "FwbwG8BcAwAAAFJWAQzwAMDxiyDkV", "fAHwCcAPAAAAFEQADXuAFYBg0TzeABgBi5kkV", "RA1EBUAkAAAApiAAa+QAuBhKiGeABgBiZEkV", "GlwBcBWAMAAAI0NYBLGeABgBh4snU",
  "GuwB8B2AYDA4PgMeABgBhZGoT", "GvgIgfAwYURBhgBgzDoS", "B8BnBYUdEiAARMGQs4ckcUDuABjWqpV", "0sDwmC+BiRzQOABiXKo0",
  "wHDAdmHWBtgcxjgjqAOABi4qqV", "vVguFgAAAKIrBjhOSKAOABiaOo1", "G24RDhq4JRSKAOABh5Oo0", "BpglgGsG8DBhEGKAOABhVmoT",
  "E6JAAJzQIABObQGHUSAATmhAAI+DWD+PaDwDxjWIqV", "JgDAmBhhbXElNAADxiYIqV", "1YJgWCwAAATxLAAANiIARgMFNAADxhyDkU", "B4LMAazAGYKgciAARKBsLGJKWAgABiWqpV",
  "Bt4DwXgKGAAAmw4AAbFQA5KqWAgABh4EkU", "ChGBxgZgoSIABFIFoLGJKSAYABiWqpV", "C8B4LwAAACiOgAAJ8OAAGxkALGQAABQhkpoAABh6EkV", "BuQSGQagAAJiCgABsbADiTKpoAABhXkkU",
  "aWAMAAAIvAlgGLZoAABg4snT", "a4DAAACMQMEKAWKmy", "GnAYTCnBIAWInR", "EYDRgOkMSwmPGKCuqPBABk3tqV"]

private def bank155 : Array String := #[
  "bkGQVgDB0AAAIoqFQILhnAABi4sm0", "NDQUM8PBtAYACkzHDgg2HAABi4jqV", "2oKgsGuBgAKIqtiYACJC0Ag2HAABiVDo0", "GmD4HYHYDDh8DA2HAABh5GoT",
  "DWIg+D4MoCDHAABgzDoS", "DhDBuEhYEwGYeSCjgABh6Qp1", "GuEMG4SFgTAeSCjgABh4Hp0", "aMBhjA2AwjCjgABhVmoT",
  "wbgGcBgdAZwAAAioMKBiSFggABiWIm1", "GmBrAGWAMCtAG1xgAIuDUEoSFggABh4snU", "RAMRAPhAAACkyFYGAAbOQApxKSBgkABiSDkV", "BJgHJgG0GYZgQYYAAI2DEKKGaAABiWIm1",
  "uAYuAey4HmUwqpIaAABh0Hn1", "aMBgYYwNgMAAAJ0JKxIaAABhZmoU", "aYMMZg8GcuaAABg0GoT", "GuAwNiYACIwMsDi6AABg3Koy",
  "DQNAjIFQLBUH4QDgABiYOqV", "HBwmg2wUEwwQDgABh4NqV", "NGAYKgbAbAYRgQDgABhVmoU", "BYHApgHMQACRCcFnDghxogABi4tp1",
  "G+EwSgAAkwya6YACTDIQACTDfBKAACQQIhxogABiYqpU", "DCwxgPGA5iAASoZTwAAKTYWMOSBogABiZRp1", "aYWGMB4wHIQACXCrYWMSBogABh5xpU", "BwcJwnA7CIwyQLNFABi4NqV",
  "YNgM2A0AAAKItcBgAKzFAcUBgAG1UAKJCJIHgABiSDkV", "BrQNBMMSphQZIHgABh4Hn1", "GjAMBg2A2AwIpKxIHgABhXmoU", "EwTBYUEAAKSHABwHFAgACkm9wAgABiYGqV",
  "cHCSiiwqBAAFEdwxwAgABh4IqV", "GAYDAAAApi2A2AwAAAUcHWDJAAABhaGoV", "NMDBgleB4MkXJAAABg0GoU", "NcBgAAAkEC1wwAEggWxMABEMBlgAAAlcCAZKoz"]

private def bank156 : Array String := #[
  "bQYDCtiYACIoDOGQrgYBhWqoy", "BtwNcYACI4COCmDgAAHo4ArVIBclwALgYBhVllR", "BGAzC4FAnAN4HgGDSwt71+UA8Bj0HqV", "GvATgGoOwHgYGAAbawA2h71+UA8BjVkkU",
  "DWsAzoDOAwODIOT1+UA8Bi3Mmz", "B8FhUFeFCccKLev1k+ABkXopV", "CYAwfBTHgYDBmGqLevygABjZHn1", "1NgwSQ0LOLevygABi1mp0",
  "GzAcDoBgSqWMAHqoA+vygABiTFlz", "NCCsEGDDYvygABhzjny", "GlA2A2AjCgABg1GoR", "C4fAONgOwIeDxSQcA8BiaQp1",
  "24fAONgOwIxSQcA8BiYHp0", "NHwDIvA2wGwJiQcA8Bh1moT", "NwGw4bUBsShMOKesAo8BjYtqV", "bMBwYwIagHFgRgABFhxTwgA8BiYKo0",
  "mCYDgwAACkjBFgRgABGhxRQzQA8Bi3Ko1", "WFgoYAABREw2OCMAAI8KKKCAA8BiWqo1", "aPgHreBtgNgQAACbCAACIgsKCAA8Bh5moU", "BpEB5BvA8FSgAAiYOCAA8BhYmoT",
  "Da7BBgwY8Bgzjny", "BYFgmAwGCLAjAACLg2CjiijgABi3Ko1", "cHCwYMNjgjAACMg8KOWDgABiWqo1", "G3HOEwceGMOWDgABh5wpU",
  "BtUWBAgmWDgABhYPpT", "aQUDYDYEjDgABg1moS", "jAMD+BiAAAlIAAIhAoYB56w/kAABi4moV", "2ILQBgDAmBCw/kAABiWKnU",
  "GsGAgMEcEYAARKBQ/kAABh4Koz", "sjgoMGDBzRvsaeABj5wqV", "aTADATAdBMEABNGcDRvkAABiZDp0", "GAcbAH0HwfBAAASoQAARWBxzTPkAABi0GoV"]

private def bank157 : Array String := #[
  "I4GLYJggAJkO2BgAAAURcEe6gWABjaSp1", "bKGXhMEABNh4Y1Ee6gWABi5Lp0", "G/B8FLUe6gWABiVjpT", "BhKgewbwMQAAElBAABGYHGAzHUNygWABjzmoV",
  "axDAZgRLBxgABGoFHUNygWABjWqo0", "IIRgOQUDDwMDnBsNygWABj5uqV", "BowMYAABRFjGFgsc0NygWABjaSp1", "DTDPXExwk0NygWABi5Rp0",
  "BdsaBhqBxwRgABHoFFBDhNUWABj2qo1", "MDAIGwGwIAACQQIAAI/A6woIcIYWABjXmoV", "LAsBhbZcGwCBsKCNAWABiTjn1", "BhjVXgeCAAAkUCAACIYDighygWABi0GoV",
  "bgwYy3BMSQAAkcCAAAmoIhygWABiZrpU", "DUME0LJIAASSBcVygWABh2rpT", "BqwpwOgGAAAItgNQqljAB9CAKgWABhTFly", "BpYLcBg6CuAAAfRgCtUgFzzAA2ABg3FlR",
  "BgYYHuBhwI4Bo4BgAG8UAMIKKeFpA8BjVkkV", "GzgYYB4YBlgZgcEYKeFpA8Bi5xpU", "BtQYwHjAbChMeFpA8BiYspT", "DRgODODiQACJDVgeFpA8Bh4Koy",
  "uB8FQYBwYBzBpxYcOFWFkg8BjXnpV", "Bp4GGAMDHAGxwBxIABGhhg8FWFkg8Bi4Ko0", "GjBg4A4AABvRADUWFkg8BiVkkT", "pgDKYAxgTQDLASBQMMUUUA8BjYsm1",
  "0rAMrAM4DDQzgAABEwVCMUUUA8Bi2DnU", "HAYcB1AnAbaAwAFJYUJiQywUA8Bi4tqV", "DdQNQBga4GAAoirEgAEXBiwPAywUA8BiYKo0", "BtXYAAEhBMBgMGWwUA8Bh5Hnz",
  "Nq7MVgwYUA8BhTjny", "2DjqAwzDYUJhxywtIABi4sp1", "NHA5gUCEA2KkJywtIABiXtpU", "bqAMGecSAARCBiwPCwtIABh4Koz"]

private def bank158 : Array String := #[
  "GzDCGFDhIABhVnny", "EhYV4eFCcMOEmwMkABjXmp1", "GmAsBohQFAAAb6QAgAASoRCElzgkABiyDkU", "BpQVRQAABLFQlzgkABiTjnz",
  "HH4esB6wG8GxxzEggmgYABi5RqV", "GvBmAwJ4Bp4BxIABFoGLAoEl2gYABi4Ko0", "0DNA6DgMDgAABF4FEDiFBJcqigABj2snV", "NQNQDAYGuAwAFZ2JAAIxAxYFCgkuEAABi4Ko1",
  "0YKYYAAAkIJhqYAAAJsIkuEAABiZnn0", "DTCswAACRgsMUsuEAABh0Hnz", "DVFdAdAMNFUsYAP2QBEAABgzFly", "wCFFwGAYHcDXGAAjkDEWKoHAABiWIm1",
  "Bp4AAAEkSwNCJAAI7AmgKoHAABh1Do0", "whgAAAUlrgYACk6FIEYoHAABhaLp1", "GsIYK6FIEYoHAABhWrp0", "DWQPQPQDDIFLGAD+MAXAABgzFlz",
  "HwHZgHbg2BygAAlQmHh1QHmrDQA8BiYNpV", "24M4DDQzga4wAERQFQk7DQA8Bh5Mm0", "mAgoJgDgOE4n7DQeABi1mqV", "CJANhDDjQmPclYaAABh3LqV",
  "BqgxqDoBhqpYwAf2gDYaAABhTFl0", "aAABJwRgiQACJoDLBS6AABg3Koz", "JgmBsAOADgOOFJHgA8BiYGpV", "KwOsDAAATRLAGBpAMsBQ0FJPAA8BiZMnV",
  "DgY4HrXAYACs3KAACWgmHQKqOCAA8BiYPpV", "Dg4arYSgAAl4Jh4a4pIAA8Bh4NpV", "BMEwBwAcBwGBYKSFBIABiYGpV", "Dg4GChqHYSgAAkMCm4p4BIABh4IpV",
  "BQUNdAdAMNVLGAD/0AVJAAABhTFl1", "DQAAJHAjAAAAmILXBgAJiDEgAEXQGWAAABPQZAAABg5qo0", "aAABJIEwMWJAAIvgM4eKAWqoz", "BqwpQNgNgMIwAVGoS"]

private def bank159 : Array String := #[
  "G3BGCtcYACMYCYOAAAeBQArVIBdVQANpA8Bh4FlR", "2CsQMQLAg4FADgABhYDqV", "BpBDYDYDDgABg1moU", "BYBQHwYJQGlAcSAARpAY4IwAAjjISBIABh1Do1",
  "DZgbAbAYVAABEhmAwAABg5GoU", "CwAAAKTGTAABSXgeDAAACmIAAIsNgAaGoV", "bYKvA8GEoAAI0NgAYmoU", "G0wwMBhQAVnnz",
  "KWDw8KE4sOPkABhaPp1", "DaWDw8KE4sPkABhXmp0", "BeAXgCCPwOwOwGGDAGpADxiVmoV", "EWdMAABUQfwOwOwGNAABFwWHCQJADxiZGoV",
  "MgMgaCB8HwYqAACMg4IAJADxh4moV", "eB4CwBguAsAAAEfQG8B8ALGgBiaMnV", "BshIHAYaBwAAAj+AwgIALGgBh5snV", "5A5AzCga4DAAVnQADRDABtRABIABhVkkV",
  "G1sDDAAACZgmAwGHLIABg5nn0", "BteGYorBgxIABgzjnz", "rYHBwkFAwMN0AkHjxi6Ip1", "NrYHBwkFAwMN0AkHjxi0Dp0",
  "PADwBBHYHYDD4Dt8Gkg8BjVmoV", "HgB4DsDsBjQAARWBfAMHaaQEg8BjZGoV", "JAJA34PgxUAAEWgYgYdugEg8Bi4moV", "BuYuAOAOAAAaKYAIAACdD4RLugEg8BiZkkU",
  "BqI0BQFAAAaKoAPKIUg8BhSDkT", "bBSoCoFgQoIoAcA8Bh4DqV", "NIIbAbAYPAcA8BhVmoU", "mCYBwNQEQDYqQpDQAo8BiXtp1",
  "aYNgNgMKgAAjkCeAYGAA8BhZGoU", "MAAAFJjJgAApLwPBgAABTEAAEdgUgY8Bg6GoV", "DWFXgeDCUAAEegUgY8Bg4moU", "NphhDDl8Bg1nnz"]

private def bank160 : Array String := #[
  "MQlE4AAV/AbwLwLCigAABOTgUA0kABhzjn1", "0EBE0JCQAANGcAEAABMIEQvA0kABhyDkU", "NgpYLg7AjYEwzwDNFABi4Np1", "BMChgYYAAATITDTAAAAoiZ4DgABh6Hn1",
  "BqwUYZgAACbCwxr4DgABhUHn0", "GkEFA2A2AwjDgABg1moT", "CkBE6A0AAA0cQAQAAE1gVCRw/kABgBi3EkV", "BErAGDoAwGuMABFiAVDXD/QAABiZsm1",
  "NkJC4DAwGAAAEWYBiD/QAABh2InU", "mAJgIUnJ0foABWyAXUnKPkAArZALaTlF3mAArZALaAwAFJ0PK/QAABiZjqV", "pQzw8G0BgAKI8Mao/QAABh5rqV", "34Pga4GAApjrkExAAE5B/QAABhVjp0",
  "cBwFgDA1xgAIuwC0E4eLYAEABiXMm1", "DAhiHYbDwYAAAmIIAAItgOWYugAABiUGoV", "GqCgcBgqcDXGAAi/ANR4ugAABh2Im1", "G5gwXBTEAATCBmQAAmoJKugAABhXLp0",
  "RDAAAApLXAwAFJ0KYgACYwMyAAE3BAAAKMOgAABg6Lp1", "BqIYK6FMQABMoGZAACcg0ugAABg2rp0", "BtinCugOgGAAAIkYAhgqljAB5pACATFlz", "BoAAIzgNwAAAjJALXGAAjJAJgAACJKALgAAHmsAK1SAXbsACAYllS",
  "BtILoSwKwTgLQAAHm0AK1SAXb0ACAWllR", "DcOA4AAB2VADxfgKAVijQ", "BWAZYG4cwHzAbhmAABpIgAtBEObYXEew0csBl1EkV", "baBaAYDBKCbYXEew0csBlZLp0",
  "uC4HBgAAApKlgGAFJmKQXEew0csBk6Sp1", "DbguBwYVmKQXEew0csBk5Kp0", "Hh4OGYHmBuGYAAGkyADEEQpunEew0csBlVEkV", "FwFwJTwAAKI6pYAwArPYFJxAAFEbBRzHEew0csBlZOp1",
  "XBcCwaqpYAwAqjUnEAAUxYlLHEew0csBk6Sp1", "3YNgJcxMCMLHEew0csBkZupU", "DfDwRFgmHEew0csBj3upT", "DawKwBgzFCew0csBi2snS"]

private def bank161 : Array String := #[
  "IDA8DPA6DDynCoPzyCAOABi3nqV", "BqwWFQdQeLBIMZDyCAOABiVHn0", "BvQdAYDBESCCAOABhXLpT", "fB8AAACc3BcDwTAiljAB6LACAAENBUewAVoYBjVFl1",
  "BAEAAACaOhoSFgxqljAB6NACAAEPBWIBd3QAKj2AChABi0Fl1", "BMBMA0A0AAACVCpYAwArOqPYAOABiWDm1", "G7BsFwAAAmQqWAwAmQrBjhPYAOABh5upU", "Bvh4RDK4JROABg3KpT",
  "BB4UUGAwXGSBgVwBoYBi3LpV", "2QuC4MLAWCYRwBoYBh3up0", "Dw8KKDCVMAACkjBcYIABoYBh1jqV", "Bsp4AAFEVbguB4EwEUsYAPTYAQAAg0DoYBhVFl0",
  "DwELguDFgsJhJBwPBABiXup1", "G3BcDwJgKopYwAenwAgABCIFYgF3vAAuABABhZFl0", "PDwCAIDCVMAACk0DBcYIAAI8Bh1jqV", "Ep4AAFEQAACiNwXA8CYBgAAAUIdUsYAPUYAQAAhUCsQC75gARAABABhaFl1",
  "GyngAAUx10NCQWBhlUsYAPUoAQAAhcCsQC76gARABg0Fl0", "Hh4HAMAAABSTBYHAAAPU4AVLDACGQK1SAXfcACegKAABh4llV", "QENUDAAAAoiw4UAAB6pACpYYAQ2BWqQC78gATMAAABhYFlV", "JgJgMUEAAkkDqlgDACsuErgAADxh4NqV",
  "LAsEIjAACs7lBAAJLAq0TgAADxhWqqV", "PwPwND0OhhoDSAEg8BiTjn1", "Hh4cfHjgMCaYwAA8Bh1nn1", "GAGAxQQACUQLKpYAwAqwzA4a7gAA8Bh4tqV",
  "DAMG5QQACUwNKpYAwArQ2FCrgAA8BhYNqV", "BgPgD4DcAAABMoEAA01wAdUsAYAVmZVAAgABhYEkV", "DBEBECERgABWd6AAABM4EAA02QAValcAAABg1EkV", "aaAaAAABLIFSwDACjguKAWDm0",
  "2sCsAYAAAJbA5iwsAZMnT", "BtwXAYdCokAWInS", "BOADAcGAegMEmB3BYCLIYGDtpgBk3LpV", "VAGBwwGYbLB6HAimKYGDtpgBlYLpV"]

private def bank162 : Array String := #[
  "DScAzBKA4wrg80sA1DkUwcaABizjn0", "NFAxDmKQRA8UwcaABiYGoz", "N0Fg1QFLGAD2SAEAAINgKxALwyABcaABhXFly", "UGBgcDDhIcDm6FZAaABj5oqV",
  "0oCgGCYhNrlL2wAkjm6FZAaABjZLp0", "cDAwOCkAABSZDgMaFZAaABjZIqV", "NV0NAYJiEsAAJEOaFZAaABi2qpU", "BgaAoDQKhFrlL2wAkwwjgABJhLQDYMOV5AaABjZGo1",
  "DVAYFZiEsAAJUOOV5AaABi4qpU", "DQlNrlLxsAKTKcItcpftgBSTCU2uUvGwApjZCbXKXtgBLhQxp5AaABi5Lp1", "BqsImAAFETAlshLAACQgpp5AaABiZqpU", "2EWuUvbACRgtcpY2AEjBHAVAUsYAPbYAQAAhaArEAvFYAF5AaABh3Flz",
  "GwjgABJQVFOBUAAAPboAVLDACF4CtUgF4tAA6ABg2llS", "BQUBAhgQmg6QQAABhaSp1", "1QUBAhgQqQQAABhZGp0", "DWg2g0TAjAQAABg3upT",
  "4ZZAG4YYB+DOAaYGgABqCgAmHwGBiKTIAABiSDkV", "G44BgAAJonBnBsTBwZYGKBqTIAABhzjn0", "BuVgc8FKBogeTIAABhVmoz", "kwMwGBwOAXANhzgmgAYBi4Go1",
  "tWDMGDChQGgPHOeAAYBiZmo1", "awAAAniKBuEsBy4BqWMAHu8AIAAQAgFYgF4/AAueAAYBh1Fl0", "4OAkBlwGwlMQABPhnOWOAABiZOp1", "wAAAmw64SwGAABJwTAAAAojLgGpYwAe8wAgABAKAViAXkMAC5wwAABh6Fl1",
  "G4AAAnQ0TgYAAEpBY1mgNSxgA96gBAACAcArEAvIoAFwwAABhYll0", "DVF5UwIwwwAABg4OpT", "CgHAAAJuCcGcHkQCBRgGOBueJIAABiTjn1", "BgYfBjG5MQABOQYTYAATRxwRIAABh6Sp1",
  "GsMBAmJMQABOwYTYAATxQRIAABhZKp0", "HwHwAAAE9BWgNaA5gsHDwUEAFAYBiTjn1", "CgygwAAE/BXA1wPKk1RwAAYBh0Hn1", "CzAGswBgAAJ0MQFBNgSMKGAcA8BiVmoV"]

private def bank163 : Array String := #[
  "Dg4AAAFCE4AAAJJAmCuqWMAHwUAIAAQLgFYgF5VAAqOYKgoEABj4Fl1", "BRQAAAUYYRGAAFZ1QAAAksCxqpYwAfBwAgABAyAViAXlcACo5g2AEABjUFl1", "GwiwAAmYIAACZggAAJnA0qYEYY5g2AEABi5upU", "bCLAACagqKkKsEwg2AEABh3LpT",
  "BpYBYAwRCxBNcMABI8BEABg2snS", "UsAYsBsMKQHNyljYASkcDqhPABjQDxiXLp1", "aLAbDCkByEAAkiOB1QhjQDxh2qpU", "CEAhAMUcpY2AEsaCAASxhQwAApL+ADQDxiWIqV",
  "IwAYDEwWowAYEKGAAFEReADQDxiYoqV", "TAGDcsJVMAYIUMAAKY+ADQDxh4IqV", "G2FCJgABQhJUgIAANTkAFYDDQDxhSDkU", "JYDVgNhhIOblLGwAlwrgbQVBH4AMaABh3Lp1",
  "DVYDYYSDkIABIQVwNoKgjMaABhWqpU", "4DgqCjlLGwAkYNBAAJGDChgABSXkAFaABiWIqV", "BYMKCg8DwbYMQoYAAURkAFaABh3oqV", "BeA8EImAAFMQAACmOnBgABqhgA3gPBAAAFGHwAaABhaEkV",
  "DcgkIRMAAKEJKoIAAaooAOQSFS6ABg3kkU", "BpoBoBgAABKwZGuGAAlSA6ABg2LnT", "jMDBQ5CAAS0EQaCoxwYAOABh2qpV", "BrQNAMERIYYAOABhXKp0",
  "DjAPwDwDDwDOAAABPEQ1LGAD5aAEAAIPwCsQC8+gAfaoAOABiZll1", "cwHogJAYkBqAAACZCwQpYwAfLwAgABCCAViAXn8AD4wAOABh1Fl1", "2izoDOgPIgYO4MgwAOABhVHn0", "DDYYUNKIAAFJIY4hQoAOABh5mqV",
  "CiKwLBcaAAAUYVgxwrAAOABhaOp1", "Burg4RFK4JROABg3Lp0", "CeA54DhBIPg+CeDBADgHjxiUGo1", "JQCUAKBCIwAArOnAAAAmoJgKAAAEJoBkAAHjxh0Fl1",
  "BDEOeD7A7AiCGHA8EADxiYGo1", "CUAlAW0dgdgQgKA4AEADxh0GoV", "WBYKERgABWdAAAKMJAABqwgA6mEgAADxhSDkV", "C4GuBuGYGAAACegsUdgpYwAfQwAgABCqAViAXpMAC4A0YABh4ll1"]

private def bank164 : Array String := #[
  "C8C8B4IRGAAFZ0AAApw4AAasoAKPBKAAXhABiXkkV", "2AY2AccG2A2BMCAU88I8BjVmo1", "VBUChowHAAAAmMCYKCljAB9JAC4A88I8Bi0Fl1", "F4F4DwagAAFFBwAA1awAdeCZXAHnhABiYEkV",
  "MgyCQhEYAAVnSUAAAo4KAAGraADIVK4AHhABh1kkV", "BpYBYAwAAASDAQAAE0gZFmuGAAkRAPhABhZsnU", "GnAcBgAABIUBWFmuGAAkTAPhABhWInT", "GmgGgGA4LIVAvhABhWKmy",
  "Lgo6wNSwMAJSiljAB9VACsQC9SgAdEmCgABiZFl1", "GnBWBtcMABJEwSgMAAPq4AVLDACGkArVIBepwAMmCgABh4FlU", "cA4DYTA2wDBhGNEmKAABiVGo1", "NOCsDa4YACRCAABIhMMSgMAAPrYAVLDACG0ArVIBeqwAMmKAABh4llU",
  "cGGGAN0DMMobQYACTDUIAAKSmidAAWBiVHqV", "cAAABREAAAoQ1gbXDAASoQAAJUJhmgAB9fACpYYAQ4gFapAL1eAB0TIAABh6FlV", "NUNWW4NrhgAJcIAAEuFhAAA+wgBUsMAIcwCtUgF6xAAzIAABhUFlU", "UBQWGwmBGGDshIAABiaOp1",
  "1QUBguIUMAAKInBshIAABh5LqV", "4QwG4HIBnIBngchIAAGsOAC4HBSrhIAABiSDkV", "BQUIg3sChQwAAoQ5OhIAABh5NqV", "GBg8GohlChgABRhwXBIAABh5yqV",
  "awxIKkqUKGAAFKFHBIAABhZKqV", "2ETAACnDymEigRIAABg2rpU", "XKbXKXjYAUlSwDACk3GAGGBuG1wwAEvBAAAl4LA4GAAH3EAKlhgBADAFapAL2CAB0EEQAABiVllV", "CwmDZTa7GAAojKbXKXjYAURTAjBjwEQAABh6Op1",
  "DeLCU2uxgAKYym1yl42AFMVgmMEQAABhXup0", "FpAkBhRAAAoQ0KGAAFJTRAQAABh5LqV", "ECgoUEbQoYAAURvAQAABhZKqV", "2ETAACmOtKpYBgBShTAjAQAABg3tpU",
  "BKbXYwAFJlNrsYACnDKbXKXjYAU4UwIwyQwwAABh4Op1", "Bmym12MABRGU2uxgAKCDKbXKXjYAUEFYJhNAwAABhaOp1", "G6mKpYBgBQwUwIwwwAABg4NpU", "JThFrvYACkym12MABSZTa7GAAoQym12MABRQZTa5S8bACigrBMIAaOp1"]

private def bank165 : Array String := #[
  "NhEwAAoiqyuKsEwinnreMlABkWqpU", "NLALAGBrlLGwAlUC1wwAEqgWgmuGAAlJAPnreMlABj2snT", "NLALAGBSwMAJXA3CyFLAvreMlABjXMmy", "oHWB1gZh0cMABKeFgmCNOodnrCk+gBl3LqV",
  "BOmAAArOtA0BhIQACSMRIIoodnrCk+gBlWrpV", "WBYLVLAGAFZWDHC06nnrCk+gBlZtpV", "BOmAAArOuDhSEAAkQquCUSinnrCk+gBk2qpV", "aWAWAMAAAEmFrlLGwAkCAtcMABIEBmuGAAlVAKnnrCk+gBkZsnU",
  "FgFgDAAABKha5SxsAJBgLXDAASDAZTa7GAApM1wwAEq4BMU89YUlABkZsnV", "DSwCwBgAAAlwqWBgBIUBAAAkKAqwAAErIBU89YUlABj5Mm0", "NOA4DAAACQgtcpY2AEhwFrhgAJDgM1wwAErYB89YUlABjWInT", "BpwHAYGKpYGAEiQEkFroF9YUlABi2Imy",
  "BuHAcAAA4wwAQAAgXgCpYYAQLwB4AACDtADYUlABiYCjR", "GooKAAA4xQATEBSHeAUUlABh1CjQ", "aAAaQkACpYwAfoQA6EAslABhUjjv", "3MAANcMAEAA0hYAEyQBVABg2pmO",
  "aiOKAKQ0AKAUmmN", "G1XUAKAThks", "CcB7A0HmMEEFO8EOvW19gqkpnaIp1", "G0I4BtBjBEVO8EOvW19gqkpnXno0",
  "NjADADAhgYY8EOvW19gqkpmyDkT", "KwHjhsccB5iA4HmwQ7wQ69bX2D4pm6Ip1", "GqwHjhsccB5iA4GwQ7wQ69bX2D4pm1Ip0", "1HAOwz3A3D4uDcPXwQ69bX2D4pmYEkT",
  "EcA8xgtCrCQrx5HXraWD4pnYHp1", "GxgBgBgQwHigCAmiwwrx5HXraWD4pmzjo0", "CLAOWA5YDYzCmJDK0IQ69bSwVBnZoqV", "DrAPWOYJOA6WCM6AACiOhWhCHXraWD4pnaHp1",
  "G9wHnYSoHThGdAABTFWhCHXraWD4pm4np0", "6wDjOgAApLHMFoUsChleCHXraWD4pnYnp1", "BvWAarHMEIUsBleCHXraWD4pm5no0", "7gMAAApMZ0AAFMc7CpwjOgAApQyFeCHXraWD4pm2Hp1"]

private def bank166 : Array String := #[
  "1XuAyXOwqcOVQiFgABiWHo0", "aWBMEwVgorDAiFgABh4jjz", "aGBMEYZlgABg4LnS", "FDQdoG0GMERVJQCQGDxi3no1",
  "DYwAwIwAwIYGGPAAGDxhyDkU", "BcDSgNoGg0oDmgABLFKpCA0AwBiXLp1", "BqhMChcGWGKiA0AwBh4EkU", "CE5AACkvnKDXKXvYAUmwAAAKTKb4Ncpe9gBSdBOEQAAApj4AAwBhaEkV",
  "GwnIAAURfOUGuUvewAojYK6CcIhL4AAwBhXkkU", "jAm2TQAEuGMBsigAJcJMBWGY6wQAKDxi2qpV", "BUFUB1BVAckAAJCDtU5wBQKDxi3tpV", "DQSg+bXKW3sAKy+RIAArLQSm+DXKW3sAKzoYFTtAAKDxiUomV",
  "IwAwIwAwIYNYYcYAADxhyDkV", "BGBNsmgAJODGA2RQAEnBLArDMdY4AABh2qpV", "JBQ5BQ5IAASkFNqd4AYABh3tpV", "BYSg+bXKW3sAKy+RIAArNhKb4NcpbewArO6CImrjAAABhWEkV",
  "0sCYCwJgrARWGDAAABg4jj0", "2SAAEvBDAfJgACXgzBGGYAYLnT", "GhgBCzBGGYAXqmy", "GnBYXGYAWDjx",
  "bYTCIAXrnQ", "BthMIAVDmv", "DTBigjFjSZ7C+ggAViAX0EACAVFlu", "0wYIWRihpN9hfQwAK1SAX0MACAVllN",
  "dgCYDMND0PwYYzTQQhHIjMApSBm2opV", "NBwDkPsA/sA0wOJjQQhHIjMApSBmYHo0", "NdADwDDwDmHAQhHIjMApSBl5Kmz", "w2wDCWA5MAyYDoCAAnNwcXnjkQhHIjMApSBn5IqV",
  "aTAZgAAAmj4MMDBnjkQhHIjMApSBnXopU", "sDYAAAKS54YABSQAAE8RDMMEMkQhHIjMApSBm6IpV", "0sDYVAAATIRDMMEMkQhHIjMApSBm3IpU", "NZRIDEgOwsokQhHIjMApSBmYqmz"]

private def bank167 : Array String := #[
  "eAeAYNA0DwYMDhob5EgABi2DqV", "auAuAmAcBwDBwAAAmjigb5EgABiYJmU", "1cCYLguDNeJgz5EgABh5EkT", "GtBYaGghFgkgABg2EkS",
  "fQGKBDwBw8AaoFmFmmiAAMQBi1Gm1", "aDgAOAFwG4HgwwMGiAAMQBiXop0", "UAFAGgAAAFJc8MAApPQCGYYCAAMQBh6Ip1", "aFABQBoCvQCGYYCAAMQBh3Ip0",
  "DVoBaADAuC4M4DAMQBhWEkT", "rAKwA4EwTBMMPBSeAAEqExoAAQBh6Mp1", "GrgLgFBYWFmSFoAAQBhWGp0", "aqAqAAABIQVgWDDgGDUQBg0mmT",
  "rQDaCngDp4A/QDDmCzRZAAKDxi1Gm1", "12AdgBwGwKcHBZAAKDxiXsp0", "dgHYAcAAAApLnhgAFJbApwpPAACTgmJAAKDxiaMp1", "DXwHwCgVeCqKJAAKDxh3Mp0",
  "FJ4AASsGU8AAJWDNAACVgwngABKwZgmAwYLApEIIkBQBjWHp1", "GYBmAHATA4HAcNnLIABQBiXsp1", "bAbAKDVgIKChW1IABQBh3Mp1", "Bp4D0A9ATBcFwZxMBLIABQBhWEkU",
  "LBrB9BMCQdhZQpoGDQDxi3Km1", "IgIgRk55sAArOrAsDAAABREQU8AADxhyDkV", "8A8CYLguDAAACmPEwapYYAABh5EkV", "SBINsNDQQAAAoQkWCqngAABhYkkV",
  "NTATAAAAksCcBwDBxwy4AAAnYPgAABg5pmU", "DVgWAAACTQKgoGBBCaKAUomT", "GzBMDwpgwsEAYnoS", "bYWDGOEAWHoR",
  "aMAwMVAAVDjw", "NMAADTQFgjFjSZ7C/HgAViAX48ACAXFlv", "EwDBDBMMWFlBBP7qEwSSBmZRp1", "byAGBBgRgYTAp4hP7qEwSSBmUnmU"]

private def bank168 : Array String := #[
  "2wWBhYGGuUuOyAfjEBAPxGQwAwBiTjoz", "KwOsDGBQ1DGCYa5ClkZAaTf9h5C1ylw2QDyExl8FygAwBkXLoV", "G9gewbjAG+A4wBrB4MHMGYZl8FygAwBj4IpV", "KAoHQCgAFZbB7lLD2AFZ2sYMoFygAwBjYtp1",
  "BqwTBcGXBlhxxwoFygAwBi5EkU", "GQAAACkzBTBGBgsCigdAAwBi0nmV", "BrhMFMEqYGCwAAAJ0KgdAAwBiZno0", "2iwrCYYcOUdAAwBh2Hoz",
  "DbDQTQTgggwBgyDkS", "+BYJYLhhjxwCAKDxizmpV", "3YJgYmBhrlLjsgH2DEBAPsFwCAKDxiTjo0", "TAMEMFwwxGTAABSfJAAKDxiYnpV",
  "2YBghguGGFZAAKDxh5Ho0", "BuAWAWAcGHBnHAAABSQAAJMOa8AADxh5pmV", "NRAWBhYGFRAQ8AADxhSDkU", "GuDgoIoIQQAABLhTxg0omT",
  "GwDBDBaDDEwOPAQBQBiTmpV", "BswLAwsDB4wBASMFrlLjsgHpAxAQD0gfAQBQBhzjo0", "kCYKYIwMCwAAACkyNBgBQBiWHo1", "BrwKFhWEwwcEZMAAFEdBgBQBhzmpU",
  "B4LCsKMmAACksMHBGTAABTFwIABQBh4npV", "a8FhWEqwwcBKIABQBhZHo0", "GQGQBgGBYMWDBAQAAAKSooAAQBh0mmV", "XAXAODDgzjgAAAoiAABLwdUtYAABh5JmV",
  "DQNBqgighBAAABTEAACQQKqjgAABhYpmV", "BswTBcGXBhLxwAAAmoLgAABg5kkU", "BthYaCaCEEOKAWEkT", "BowMDAwcK1yl7AB/QIAAf0CAYjjy",
  "aYYYY1yl7AB/wIAAf8CAWDjx", "0wAANGgFhrlL2ADwQEjFjSZ7C/ngAViAX88ACAXFlw", "0wAANHgFgMFWRihpN9hf0QAK1SAX9EACAWllP", "DWAADSIBwjFjSZ7C/pgAViAX9MACATllu"]

private def bank169 : Array String := #[
  "1gmBcWRihpN9hf1QAK1SAX9UACZnApiTllN", "BaA1wFwDDsIsDgy9AAYBiaNp1", "DVoDXAXAsIsDgy9AAYBiXNp0", "CqAeYGYFhjBRgGCkmSAAYBi5Np1",
  "atAeYGYFhjBRgGEmSAAYBiZtpU", "BSdg2DjMKYJTwAAKYseGSAAYBiYtp1", "arsGwcZhTASsGSAAYBh4tpU", "Btx8cwMSYDGSAAYBhZHmz",
  "bEdhksGIYBg3nmy", "DeQOQBgGBYFkYoaTfYX+cACYBg1llR", "FhGwHHBiwfBjggGBgBiaNp1", "G2FHBiwfBjggGBgBiYNp0",
  "BqwBwAcBUJgYgGBgBhzjmz", "BsQcwTAAACJCsBGLGkz2F/vAAmBgBhTlly", "xwBgOAGtAYwR4BjAAACLCsBGLGkz2F/xAArEAv+IAFzTTg4ABizll1", "VYB8AoB6YMShihuaKA4ABiYKo1",
  "BuwecoG4dnB0gedp6KA4ABh5Np0", "Bs0BuH4EXWFqA4ABhWnpT", "GxFYZ4LBjK4ABg1nmy", "DRgqAYFFWRihpN9hf+wAK1SAX/sAC4ABg3llR",
  "DIBmAZmAZYDHYDDnghQBABi1Hm1", "GjBiuAauAb5TUuOsgIosXHghQBABiVnpU", "BrwBwAcA+OAAI4qAhQBABh1Doz", "BcDxMAPEwA42AMYFYDpGfAAIkMxkhluABABi6Rp1",
  "BrQeLAHiwBx4BmDhYhluABABiYqp0", "VgNWAwAACk5wHnAZGxUKeOABABiVnpV", "Gqx4Bx4BvjgACPCYGEwAAAmQ+OABABh5qo0", "BskByQG+OAAIiCwxYyuABABhZKoz",
  "aRkYwDAsBGLGkz2FgGgAKxALANAARABgzlly", "cWEWAcWAcwDB4ZjkyGADABi5tqV", "BuYGYHwDBRgGEyGADABiZNp0", "BSYyYAAKTsGwBAYUwMSGADABh6Np1"]

private def bank170 : Array String := #[
  "BquwbAEBhTAxII5QNpQBj4tp0", "BtAgAgTAwmAwI5QNpQBjVnmz", "JYBpYBtB+Bh1YGFkgjhEEEO0BlWmp1", "BVgHWzAwAAAmiAABLhTAYyyQRxgghQBkZnm1",
  "N2BkDZA+HwwABEYGg4LiQRxgghQBj3NoU", "G1YYSgAASMFYMQRxgghQBjYHmz", "BoVKQBykAdhgAACbCAABJQVgxzVBHKAhQBkTjm1", "buBuA+ZgACaJhTBAAToXDVBHKAhQBj5Lp0",
  "BSYyYAAKT0HQPmYAAnixTBAAT4aFBHKAhQBjaLp1", "Gq9B0D5mAAJkLFMEABMQaFBHKAhQBjYrp0", "Br4GAAJsLKMBijAAACIYCsBGLGkz2FgUgAKxALApAARHKAhQBizllz", "GvhgACMQIAAIxAjB4owAAAiKArAsjFDSb7CwKwAFapALArAAXKAhQBiYllS",
  "NfDAAEZgZhTAwHBXBZGKGk32FgWgAK1SAWBaAAqAhQBh2llR", "GzgODDHAhQBhXonQ", "BtQUZhAhQBhUDnP", "NkJAQxQBg2EkO",
  "BYBgWA2BMBgYAADpIxA0mPYYfgC44gIZbw8BkVkkV", "CwDAsBsCYDAwAAHIoRiBpMewxBAFxxAQywmgBkWkkV", "4GDgeCwYY0AAdiqRiBpMewxDAFHHEBDLeABj1EkV", "aTAVMDFg/hBDLeABj5Op0",
  "lCNJuf/AAKo6WBVhnHhBDLeABjYup0", "NuC4DBYJgUBBDLeABi3snT", "DSYCpgYsBDLeABiYvoS", "0sCrDDLeABh3joR",
  "GYGYBYC4C4HwXBRoKOG94sM8BkTjm1", "FDBjB5gJgMMKOG94sY8BkVnm1", "FGGYewLBm8Yqo4b3jw8Bj5Hm1", "0YDDMPYFgvAHAMFkYoaTfYWCWAArVIBYJYAC4b3jw8BjZllU",
  "0wY/BwyAoGFkYoaTfYWCaAArVIBYJoACb3jw8Bi4FlT", "NsLAwXAAAHaCRiBpMewxZAH3jw8BiVkkS", "OLMA7MA5g7AwYsIcN7wJIYBj6Kp1", "DeLMA7MA7AwYsIcN7wJIYBj3qp0"]

private def bank171 : Array String := #[
  "BgmDmD2BYBgHAAAAKTMCyMUNJvsLBVAAVqkAsFUABc0AGgBh5llV", "GjAYZh7AsAwUKkYsaTPYWCuAArEAsFcAB0AGgBhTll0", "0wsOw/BwMFCwWRihpN9hYLIACtUgFgsgAOgBg1llT", "bYWBguAAAOSBQjEDSY9hjKAOgBg2kkS",
  "B0AYIkA4kA5MAzDpAxwKFkYoaTfYWC6AAuaIAAWBiUFlV", "2HAOHAPOYDCcHBQIAAWBh6Lp1", "bFAcUBp2DFRQIAAWBhZLp0", "0YE09gWC4MMCMWNJnsLBjAAViAWDGAA2Bgzllz",
  "DYDGAYLMA7MA5g1gOAAABOVkYoaTfYWDKAA+SYAAYBiVllV", "avAa8B2Bg4ZkggAJUKSYAAYBh5opU", "KTKeAABSSMj2BYMgAAJcOIYAAYBhaHm1", "NVIyPYFgyAAAkIOIYAAYBhZHm0",
  "BSBpgckB8JgbYG4fGkggAJGCMGYDigABh5opV", "EmAmBscBweAwJIICgABh3snV", "0YBg2BQzg1AAAT4VkYoaTfYWDiAArVIBYOIACICgABhYFlU", "MAwEZHsCwUAAASKBIxY0mewsHMABWIBYOYADIoABABhzll1",
  "MAwQiYAAURAAAKI7AsGnAAAAUYQAAEzBWRihpN9hYOoACtUgFg6gAMjgAABhaFlV", "BpgYQiYAAUx18HBQpQAAE1BWRihpN9hYO4ACtUgFg7gALgAABg2llU", "bYWBguAAABLwQABw4CAABJYFxSMQNJj2GQYA4AZEkT", "G8cMNAEKAAOJAWhSMQNJj2GQoAoAVEkS",
  "BswbC0YYwAYOnx", "BthTCYAXMnw", "BqgoECBgAWDnP", "GmDhYIgsgAUmmO",
  "bQAVjjt", "4cgkAhxxQiMECUeTGgZEK0Bl4IqV", "NeDYPDwbAMDBQIxA0mPYZJgCwo8iAGRBh0BlVkkU", "rIeAgIPAwxqlgGAFJIxA0mPYZKgDijyIAZEK0Bk2EkU",
  "bQwWDyIAZEK0BkYtpT", "EQRAYAgAgTAYGEgQAAawkYsaTPYWEeAAqaSIAZUB0Bk0Fl1", "kJDwEBB4GGNUsAYAVkjEDSY9hk2AOKaSIAZEK0Bk2EkV", "aAAAnjCLAACeNDBYaSIAZEK0BkZtpU"]

private def bank172 : Array String := #[
  "GktGHGvC4KABi4NpT", "Dcy4PC4KABiXHmy", "BtDBYC4KABh4Onx", "G0YKABg3Gnw",
  "FMBqgaoGYZHAaRmmOcloABj3ro1", "NUgNSAzCIgCAbYOmOcloABjXLoU", "DXCYJgsMDA48A1LYAN0FZGKGk32FhQgAK1SAWFCAAucloABiZFlT", "bRYWHCDBqWwAb4KyMUNJvsLCjAAVqkAsKMABcloABh0FlS",
  "DhE7gPuAxgokcMPwhoABjZRqV", "BkqQi598AArKJwGMChIYZhghoABjYqqV", "aqicBpwGMFEjhhghoABi6QpV", "BowQi5/gAEiGEXPUvzACRCcGRhghoABiZvo0",
  "pAAAUmVMAACkmEIuf4ABJhhFz1L8wAkwqCRihghoABi5vo1", "GqjAAABKhUsDACVCcGRghoABh5OoU", "GmEIuf4ABLhhFz1L8wAlwqCRghoABh5Poz", "GmAiqCQhoABhXKoS",
  "BtWBhoABg3Nnx", "CWA04DTgMsDWDTwsNEIxA0mPYZggDjhIYGAYBi2EkV", "GwoBwoB1gb4YAAiiYSGlIYGAYBiXLoU", "Qe6U4qX+YAUmD3TlFS/zACkzA+CljGAFJUsAwApMwWCggABtwJGLGkz2FhdgAKxALC7AAbEjgAYBiVFl1",
  "bB7pTj+AAURg905R/AAKIzA+AwABRFWYLChFLYANyBWRihpN9hYXoACtUgFhegAMjgAYBh1llU", "DQNBYKChYcAAAFJCAAA3YEjFjSZ7CwvwAFYgFhfgAMggCQBh6Fl1", "NaBoLBQULDhUAA3oEjFjSZ7CwwQAFYgFhggAMggCQBh0Fl0", "OA4JgmBSwDACkgAAFMSgAAN+BIxY0mewsMMABWIBYYYADYkM84ABi4Fl1",
  "Brg4TBMCpKUClsAGggKyMUNJvsLDFAAVqkAsMUABkM84ABiXllU", "FQOKA4oDZgN8MAARMEwAAAKSlokMHA8Bi3IoV", "HBwmAAAAojMFgpYBgBQhAAAKUOgAGigJGLGkz2FhkgAKxALDJAAdEhg4ABiaFl1", "G0UWGthwpYBgBRh5QADRwEjFjSZ7CwywAFYgFhlgAMhg4ABh0Fl0",
  "EHulOKl/mAFJg905RUv8wApNg+CljGAFJUsAwApNhwpYBgBShAAAKCCAAaSAkYsaTPYWGaAArEAsM0ABsSWAABh0Fl1", "bB7pTj+AAURg905R/AAKI2D4DAAFEVbDjlMVS2ADSwFZGKGk32FhngAK1SAWGeAAyWAABhUFlU", "18cAAR0GrCUcAAhcCYSWAABhZNoz", "Br44AAj4NcObHgAIZA2AABg2moy"]

private def bank173 : Array String := #[
  "18MAARCBCFzMOBgXVYr8EwBk3Hmx", "G1x0KxYr8EwBjXtnQ", "NojL8EwBiWnnP", "1ERQEwBhTjmu",
  "1kFUtgA1kBEwBhWDjt", "BcBcDOwosDhTfAYBABi5OqV", "Ns8ywOE7A43QgYBABi5nnU", "FwOwJIAySAMwXAzDHAAA18BIxY0mewsOMABWIBYcYAC49ggYBABjWll1",
  "Ddg2DMwqYAAACiLHlggYBABi6Op1", "G+HgmxVhrlggYBABiZOp0", "GyadhYsGQgYBABh1nnT", "N6DoBgGBFgUtgA2cBWRihpN9hYdYACYBABhWllS",
  "TeAHl4AdhHBbXKWNgBKWuGAAlPwaUsMA8YBjTmnV", "GlgTBWEwNBANMFSwMAJIgAASRUsMA8YBizjm0", "CWAGZYAZhWFtcpY2AEsWuGAAlisFtcDAAUnSlhgAYBi2nnV", "GiWAGZYAZhWFqWBgBIhAAAkQrBaqlhgAYBiXHm0",
  "DRgGCx4IggG4gNhgAYBh3roz", "NGAYLPBS4MgG5gJgAYBhXqoS", "OGxMEwUUBzBilqAAYBi4nqV", "DVg6OvAOvAMAACSKgWBWClqAAYBiZPo0",
  "WDWDAAAKTXgHXgGWBWCgh2gAYBi4Po1", "DQbQejAMFiKXBkA3sBUEKAAYBiXqoV", "DdZQAASYRgGAwmyUsbACTgvBIEA30BEKAAYBh5rpU", "bKAACVCYGDE2SljYASkGQkCAb+AqAAYBhYrpT",
  "3la5SxsAJWCpYGAErBGBYAADQIBIxY0mewsQUABWIBYgoACYBg1Fly", "MMAwYDkMwMGJsxgAJaDQpc2QDQYBUCCOAABiYKp1", "BtyGYGDE2SljYAS8GiQIBoUAiCOAABh4rpU", "XA1wMYBgMGzGAAkEC4KXNkA0OAbWJIAABiYKp1",
  "DQbQemBgxNmMABIYGhS5sgGiQC4JIAABh4qp1", "BuowNcpY2AEigVLAwAkUCMAAAEmFYAADRYBIxY0mewsQ8ABWIBYh4ACJIAABhZFl0", "GjA1wwAEjgQAAJHAjAAABKhUtgA0aAVkYoaTfYWIiAArVIBYiIADIAABg4FlT", "DTBrlLGwAkkCpYGAEkgTDlcAADR4BIxY0mewsRMABWIBYiYACAYlly"]

private def bank174 : Array String := #[
  "GFDAcMBvBilgYASWBAAAksDsGT2KGbgOQNQBlXnm1", "LBYFg+DZjEMDChm4DkDEYBlZNqV", "Bp8AfAQlgABLG4LgbIYACTwKhm4DkDEYBk1GpU", "DAeQmpeGAEiEwMGJs1LGwAlEDKal4GAFJmCAaXAJh2nYDkDEYBlYrp1",
  "BsJYAASYRgGAwbIYACUwKqlyZANMgF2nYDkDEYBk4qpU", "EpqXgYAUmU4RUvwwApMJqXhgBKhMDBibNSxsAJVAympeBgBTGYIBpsAqHYDkDEYBkaLp1", "DVYSwAAlwmBgxNkMABK4ElUuTIBp0AqHYDkDEYBkYKpU", "BCKl4YASEFSwMAJCCMDXKWNgBLIFSwMAJZAjAAAAUlYAADT4BIxY0mewsSMABWIBYkYACYodgOQNQBkZll1",
  "NhHAACRggAASMEYGuGAAlsCAABLYEYFVgUtgA1CAVkYoaTfYWJKAArVIBYkoACodgOQNQBj5FlU", "2EVLwwAkoKlgYASUEwa5SxsAJdAqWBgBLoEwcAADUYBIxY0mewsScABWIBYk4ACdgOQNQBjVFlz", "bCOAAEnBcUwa4YACXwPwpg4KWwAalAKyMUNJvsLEpAAVqkAsSkABOQNQBiVllS", "2cCcBwYY4OQNQBiYInx",
  "DagqCjMIOQNQBiUDnw", "NkJAQEMNQBhWEkP", "2AxoDGgOzAMoNiw07NDUKABjABiZrqV", "NTswDswDmDMGGKYIBq8AqABjABh1mp0",
  "BgLgTBMEoHcFwJScEABSVJsAOABiVmp1", "B0B2MAdjAHGBjAMBhUnBAAUR2YIBrMA+ooAOABiaLp1", "BtmAdmAcwZgYMVJwQAFMVZggGtQCooAOABh5Lp1", "0YJg5gxgJXCYAADW4BIxY0mewsTsABWIBYnYACoAOABhZll0",
  "DTCw7DMKLAAA1yASMWNJnsLE9AAViAWJ6AAuABg2llz", "N2DYDAAAPEGwXAIxA0mPYYSQAuABg3EkS", "wGAYImAOJgDcHAAA16ASMWNJnsLFBAAVJkAaABiXFl1", "BuecYSYDXDAASRYmdowQEkZkAaABh5nm0",
  "UmU8AACkppzEsDXDAASxykAaABhaHm1", "aqmnMSwNcMABIhykAaABhZHm0", "UO0GCApMztGCAkwyO0YICTDMEwWDQQDbQFrgYACkqW1kA2KAbPAYBgBiTjm1", "DAmAyYDMKAAAKIrAAABKhxrgMABWbLBjgABiWnnV",
  "wJgMmA9MKa4GAApisDXDAAS4cVs8DgABh3Hm1", "DRgGAla4GAAoQuAABssAkYsaTPYWKeAArEAsU8AB8DgABhYFl0", "DAwhEwAApIAABSQAACjC1wMABRhooAANmgEjFjSZ7CxUQAFYgFiogALgAABg6Fl1", "GmBhCJgABRFWlooAANngEjFjSZ7CxUwAFYgFipgALgAABg2ll0"]

private def bank175 : Array String := #[
  "Ddg2AwAAAk4LXDAAScEAAPOBsFwCMQNJj2GF8AOOA9CQBiZEkT", "Bvh4MSKAAHpA8NARiBpMewwwgBQ9CQBh2kkS", "aMAwMXClvZANqgE9CQBh4Knx", "aYGGSlvZANrgE9CQBh1Hnw",
  "DUgSAQCBS2ADbIBWqQCxXQAGQBg2FlP", "EwBMBUwMWBuCWEgABi6Qp1", "aTAEwFTAxYWCWEgABiZPo1", "BpYBYFWGcCWEgABh5Qp0",
  "NuC4DAwWDiAIBokA2EgABhXsoT", "aWAWBVhkgABg3joy", "wcbBsCwageoGpYwAfQ0AAG5QCRixpM9hYtIACbXGAA8Bi0Fl1", "GG+Hg4aGgAAH8LClsAG5wCsjFDSb7CxawAFapALFrAATKGAA8BiZFlV",
  "3YLAwMFwFBQAAD/gSMQNJj2GHcAOKGAA8Bh1kkU", "YCwGxsbgYKWMAHmDwAAAUkAA3WASMWNJnsLFvAAViAWLeAAmUEUDWgBjYFl1", "wFgNjY2Nw0wAAD1BUsAwAoipbABu0ArIxQ0m+wsXEABWqQCxcQAEyghgGgBi1llV", "G7BYGBguAAAHigOqlgGAFMSMQNJj2GH0AKghgGgBiWkkU",
  "Hhwww0DXAwAFJAAAKSAAHjgIAABQhUsAwAoQkYgaTHsMP4AUUEEAABh6EkV", "DfDhhhoGuBgAKIqgAB5ICykYgaTHsMQIAUUEEAABh1EkU", "KTGBGBCOAAEjBoYGDAxQwAABh5vo1", "BqsYEYAAAElBoYGDBQwAABhZPoU",
  "BswTBCOAAEnBowxgwAABg4Poz", "GzBMEi0YYwAYvoS", "04Dg448GHggGpQCAYMnx", "1QUCCBDHggGpwCAWGnw",
  "GuDgpYwAekCkKuCgAGqQCAUmmP", "BoABqsAgAGgYAqWwAaBgCAWjju", "GrQKCgKAVDjt", "IkA7COA5wMjAMwzCkMcsYE9jdJlFQi8BoVnoV",
  "2wBgOILDA7qQsYE9jdJlFQi8Bn2HnU", "BtYCwVgXBvAaAYE9jdJlFQi8BnVGmz", "DQgWDBgywE9jdJlFQi8Bm3ooy", "CSgBxsBqB4GgeBYHB5ZQbE9jdJlFQi8BpWDj1"]

private def bank176 : Array String := #[
  "NcCmAMqAzDpEAASRMMyzkgAwBiYopU", "bWAYLBcHWA8BoDkgAwBh1Gmz", "BgMGA5wO1CsY8ZoAggwBjXuqV", "BqcBpwGAAAmiMFOFgMBngAgwBiWHnU",
  "YDBgMAABPGxg6kAAACkiMEAAwBiWsnV", "NqCoDBQPAVPAsDgMEAAwBh2Dj0", "BoAAEhBZTgWDBgywEAAwBhZIoz", "0xVBwQwTgwBg3Ioy",
  "BjY9DiAw0NiWDhTSwHQABi2qn1", "0eAPAHgLBYBgGAMDjSwHQABiZoo0", "DSQEgJA4cDAwGAiwHQABh0Doz", "cGMzAMwMwDsNiOAiQbLDwABi4qn1",
  "GYD0YNmAzgMKmLLLDwABiaQp1", "NbAzDbA1BirLLDwABh4wp0", "DVglglAwJaLDwABhVnoT", "bA3BKAzCWCmQAAnPBhGJSIAABiTmp1",
  "aYMJsKGY4ScIEBIwZSIAABh3snU", "DTDU8A8AAACSg2BwSIAABhZDjz", "BcFwZBYZA8AMApKwLQABi1Gm1", "XBcCQakBCAAAJsKktDQABiVmoV",
  "MDBQUEYgAAE6HcUlYAABh3roV", "BoAACZCYAAAJ8J4DpRAAJkJ4AAAEtBsDglYAABhZjj0", "1lYEVIEgAAAl4PChYAABg3Djz", "auAcGLgMHAEKAAbsCwIBjNACAXJmS",
  "acBguBigRiBpMewxngBQRjRpNPYb0CAVkkR", "asEgoHARixpM9hY44ACAUFlw", "1YMMCFkYoaTfYWOSAArVIBY5IACAWllP", "YGoHsGYGoHYNgWCSPIoGYSBk1Dj1",
  "G/BfBhCgYEECSPIoGYSBkZwpU", "0YNg3AoGJQegAH4yPIoGYSBj3Knz", "wIYBoYB7A8FYAAB5CoGGSPYDGYSBk0Gm1", "NMMw9CQYlB6AAewmSPYDGYSBkYqn0"]

private def bank177 : Array String := #[
  "eB4FgMFgx1CQACk2BBg0Dj1AGgBiTjqV", "bMEwOiSAAUR2A8BUw+D1AGgBh1Dj0", "NOC4DgMJ4GGX1AGgBh5LoT", "GqGgoMUhmgBg1joS",
  "FgZhigEgbgxcPQAD1B8AWFgBh3Kn1", "DZgMAwMMDsAAA9wQAAJI2FgBhTmm0", "C4LAkDaC4CQNQ8AToABh1Dj1", "BMBgGBrBoYHYAAB9ggAASIQAACiPgBwABhaGm1",
  "bYMDBuAwfAAAfoIAAEmHVwABg3mm0", "DUgDASAhQeBwABg1joT", "YPUBUAUDFAzCOB6AAeEC4AFoABh2qn1", "BswGBKAcSgHYAAB4wIAAEhBFoABhXmm0",
  "2BYBgzCDA1goEAAUkwksCzwABh2mqV", "BswGErYAAB5wIAAElBmCzwABhYmm0", "LBgAAApMAAAUxdEkAApPAAAekCAABJwbDwABg6Gm1", "BtgwrEvAAAesCAABKQbDwABg3Gm0",
  "EwTAYVAsFQWAAAe0CAABKwRAAFgBhTmm1", "LswCAAAAoicAQKHgBoABhVDj1", "TBMBgsG2AAAfECAABLwVRAWAABhYmm1", "WFgxrgrwAAHzAgAASCB10AAABg3Gm1",
  "BpwXAcGGEysAAAJuCAZroU", "BqhoKCMWSKAVnoT", "auAcGLgHCqBGIGkx7DIWAFBGNGk09hvICAVkkS", "GnAYLgMHBgABvYCwIBkNACAXJmR",
  "GrAcEgQRixpM9hZAoACAUFlw", "XZg2B8MThBAAP+BgAQEJUMwMgXePDSBl3KoV", "BdmGwewesTg9AAPBAYPgICCKhmBkC4PDSBlYKn1", "GpgUmAxxYWHHBmBkC4PDSBk5npU",
  "1YKWDCOOCBkC4PDSBjzjpT", "akDwPAkHwC4PDSBi1jjy", "BQDBSYDEwWAwaFgrKY4XAYSBlWHo1", "aYOFLBlhwYQrKY4XAYSBkzmp0"]

private def bank178 : Array String := #[
  "N2A8A8Aw+AAACWIAAQEFxEBIwBi4jjz", "BcFwJA8DwJBECiinMBIwBj1mpV", "MAwHAcBhPBsgAgJMKgpHMBIwBj4LpV", "BgYKGqDFIKyACAlQqWHMBIwBjXrpV",
  "bsAAACZCeAeA6KQACZCYfAAABLhAACEg2HMBIwBi5jj0", "N8GVIEgYCAAACQggABCwXMBIwBiXDjz", "NWBYBgaCgxXMBIwBiUFly", "BuYuAwcDwAAGmwCwIBktADIwBhXJmR",
  "EwTYBqUAYoGgwRYEEAA90BPBAgIBAyWt2gDABjYqoV", "NsJ4DpAxUAzCOB6AAe+AwO/AgIDA2t2gDABi2qn0", "2sCsAoO4MAAEcUgt2gDABiVmmz", "DfgWAwYyIgAIkOgDABhYIoy",
  "IwOMDlA1wOwrGPGWIAgjABj3uqV", "GygcoG4UMDhYDAZZgAjABi2HnU", "GF4HeBvgwABLFQzCOB6AAfSAwO/AgINAiMuxIDABjYKn1", "RgcYGEG2FSAAABRERlqADABi3snV",
  "DagqAwPAPA1UDgAACEQJlqADABiWDj0", "NAAAlQvgwABKh+BYDBjIiAAioNqADABh5Ioz", "BvKEDgxiREABFwTABg3ooy", "WCwLBrB6FYx4DAKABh5uqV",
  "NBgHCmHAYJgEDAKABh2HnU", "FgTAYIgAAEsQAA/cBAABHQdCGgFgBiTmm1", "oWGYGYAAABRHQAAh0DoQkAABh2Dj1", "DSg4GAYMYOpDUQkAABhWsnU",
  "0MAMBICEgkAABg1jpT", "WAmAdho8AZgYVg9AAP/AYHfgQEAwGzgigFgBi1qn1", "NmAYBgmBAAAJCCAAHgQCAACJwLgigFgBiTmm0", "BMBGAaHgYwRYD0AA8GAYHfgQEBwGzghhoABi2qn1",
  "EwDAMEwbcGAABJQQAA8KAQAARWBAAAKI2cEEAABiaGm1", "bYGBhYaGAABJwQAA8OAQAARaB1cEEAABh3mm0", "LgsDAmA7BOA7gAAAlIIAAeJAIAAIvA5BmOKaAABiTDm1", "LgAAAKIkwHpwLBjGREABGIExwwAABh6Io1"]

private def bank179 : Array String := #[
  "N0NSwNQcExIiAAjMC44qAAwBi3Io0", "acGDBHBIIACXgmK4qAAwBiYLpT", "BMEwLAYIgAAEggQAA8iAQAARuBU8HQA4wBjTmm1", "2A2AMDhTDhYDAp4JgAgwBjWHnV",
  "mCYFAwPAPA1WgAAIMgKngqAAwBi2Dj1", "aAAAmQvgYAAmQnBgwRwSCAAkcCAAAnYPgqAAwBiZrpU", "ayqCGEoSCAAkkDooqAAwBh3rpT", "BowGCwsToIxo0mOexEEBoWAjFjSZ7CyYwAEwBg0Fly",
  "+CvgxQMLCjQ9gwA0Bi5xqV", "GqgFgZgZgKgUTACAkjMAgIRgL+AA0Bhzjp0", "BMAwMoA5gMoAzgAAD0IBAABEcBmBQ7gPA0Bi3mm1", "TAMJgfAMAAVnTgAAD0YBAABEkBmBQ7vAA0Bi5Gm1",
  "sDG2D4BgACqKqgAAHpQCAACJYDYKHcAA0BiXGm1", "1MCkwGOOHcAA0Bh1np0", "BoDMMwOYMwM4AAA9SAQAARPAbCQ0g0A0Bi4Gm1", "MbB2GvgGAAKzsGoAAB6sAgAAiiA8SGcAA0BiaGm1",
  "CYG0mAxwAAAUxsOAAACnDocAA0Bh6Hp1", "DVgpYMIJeCBFcAA0BhYnp0", "akDwPAkBAAAEnB0Bg1jjz", "FYD8LAeA2MxwmwDkAEBKQfOGgDABiXMpV",
  "DVYD8LAeA2MxwmwDk4QICVguGgDABh5MnU", "34PgWAwYyIgAIugOgDABhYIoz", "DDMNqA3wMAATlqAxgMKYHoAB7kAwfAQEPQFSQLA9gBi4Kn1", "xsYAACaOmDFYQQAD3YBgAQEPwFRzQA9gBi3KoV",
  "DGx6+BgACeKpgxWD0AA96AYPgICAEAqKAA9gBiXKn1", "FHoAAAJkPGgxHBBAAPfgGABAQBgEQASDABh5qoV", "rArASB8AwABWdSAAAEZwFVRQADABh1mm1", "BvwAAAJ0L4GAAJ0PwLAYMZEQAEaQFQADABhZoo0",
  "GhByhA4MYkRAARrATABg3ooz", "TBGB4EwFUAYAAEmgQAAE3BAACAsA6O4AKABiXDj1", "WE6REAArLCQWGgAASeBAAATkEAAIDQDo+gAABh2jj1", "GnAcGGEkwQAE8ZgAgJ2C+gAABhXrp0"]

private def bank180 : Array String := #[
  "LBw4YWQDUAAAEyEAAPmgEAAEcwGwUPKTWZ3KI5yh0BoXmm1", "mB0iIABWTA8A8DSgAAAlUCAAAn4IAAQJgFQ8pNZncshyh0Bn5jj1", "cD4DAAFMQAACmJwYYWzBAAToZgAgJhAqBJNZncshyh0BnaLp1", "GqD4DAAFCElUEYpggAJ8MwAQExgRJNZncshyh0Bm1np0",
  "NWAYFgEVoKChSMWNJnsLKdAAZNZncshyh0BmUFlz", "auBmLgMHB0KAAaLgCwIBmpADZncshyh0BlXJmS", "3MXA/BaCMQNJj2GasAKCMaNJp7DRkAXcshyh0BkVkkR", "NWAAAPtgHDA+BVkYoaTfYWVGAArVIBZUYACshyh0BjXllQ",
  "BrhdAqMLIxQ0m+wsqUABWqQCypQAFyh0BiTllP", "NaDFAAA0fAFgQDNiAFyh0BiUnmO", "Fg2cA7CwMKYGGFSGGgABiZQp1", "bYeC2Aa2AdhYZgdClkY0aTf7DkVLMAHIrIxQ0m+wsqsABWqQCyqwAGQQAABhVllU",
  "OADgJTwAAKT2BScQABSSwOwDgUUIAAYBiZHp1", "McAbHAHMFhScQABREwpg1hRwAAYBh6Sp1", "1sBsDVMBiYJMCwxwAAYBhZnpU", "GvA8CwZYSwcIYBg3npT",
  "BmBrgYsBiwHFgHFA4KDNBIABiWrn1", "CGAeqYBqYBmGMB0KWRjRpN/sOEEAABNFSzABwgrIxQ0m+wsrcABWqQCytwAFQIBIABh5llV", "bMwGzAZh5YeCwcIIBIABhVHpU", "DVYDVgNjMDoUsjGjSb/YcoJKpZgA5QVkYoaTfYWV2AArVIBZXYADIABg5FlT",
  "CwbOAcwWCgYUwMKBLGgABiZQqV", "bNgNgVAmAxMCYFgJIAABhVnpU", "3IPINwMDoUsjGjSb/YdYPKpZgA6wVkYoaTfYWWCAArVIBZYIADIAABg3llT", "YDTgN4MuA3AwOhSyMaNJv9h2ggAAJiCpZgA7QVkYoaTfYWWGAArVIBZYYADJegAABh3llV",
  "bMFwTEAATYacAACaLhegAABhYrp0", "FJhEwAApNhoTEAAToWKcAACeNGgAABg6Lp1", "Gq2GhMQABPhYpwAAJkNGgAABg4Lp0", "NZXQHQBFWAYDoIxo0mz2HFAyKAAOKBIxY0mewsssABWIBZZYACATllz",
  "G1gVgHA2BYPAAVjjy", "LAYsBsgYhEHUHVhlgfhqDEkg80BjXtqV", "BpMBkwH4GCh4VB5gYhuGYkkA0BiWqn0", "YD9QD9QDcHAwOhSyMaNJv9hzQIYGpZgA5oFSwMAJYrIxQ0m+wstMABWqQCy0wAFxYEkA0Bi3llV"]

private def bank181 : Array String := #[
  "RgRgAAAFEVg1GDBwYZSQ2eWgBlXuo1", "EwTAAAAUx1wVyYcGCFSQ2eWgBl3Ko1", "GmBgS2DQMUIoGCFSQ2eWgBlXLoU", "BYBYAQeEImAAFJhFSzDACk5cGCEyw2eWgBlaOo1",
  "aWAWAEHhCJgABRGEVLMMAKI5GCEyw2eWgBlXDo0", "EYEYHQLAAAAUkAAApipYBgBTFgwkGCHQg2eWgBl3uoV", "NmCYAgcIRMAAKIwiYAAUIYRUswwAoQ5GCHQg2eWgBlXDo0", "CYJghEwAApLhCJgABTGETAACjDCKlmGAFGHJhwYIfA2eWgBlYOo1",
  "DZgmBVwJaVSwDAClDkwYIfA2eWgBk4uoU", "BtYFYBwNgWDwAAASsFSwMAJWCIfA2eWgBkZDjz", "DbguBQeDiQ0UfA2eWgBj1Djy", "Brhxw4FgeA2eWgBi4MnR",
  "bQQRQcA2eWgBi2DnQ", "DaKHgeWgBh0Gmv", "adBGNGk2ew4sBOhSyMaNJv9hxYCEGgBg0omO", "BcGgxYGC4HjhwYYIgPEABjYqp1",
  "bMFmMfAwYIgPEABi5OoU", "CiAABSaTwAAKTYGEiYEGKOAPEABiZOoV", "Gq7BMGwMVjCggPEABiZvo0", "b4WHhlJggPEABh5Poz",
  "BBcHhcAAACcuCQHQRjRpNnsOocg8g1FEEAEABi4Dj1", "G2FhTgwohg0EABi5wpU", "UmM6AACk8cMVRghg0EABiaQpV", "Gq8cMVRghg0EABiYwpU",
  "BsFYGwVgAAAFJAAATYVgPAOgjGjSbPYcoLgggBg0Bi1jj1", "PC4PC4AAACiIAACdC4JAdBGNGk2ew5wdcEEAEABiVDj1", "Dfg+AYLMY1YEEAEABh5OoU", "G/A4XHDgIr0EY0aTZ7DrBEAEABhYsnz",
  "NCAwkTMEABg3HoS", "HBWBOgHWBOgHCLnnQRjRpN+exKVgPAOgjGjSbPYd4IhiCAA0Bi1jj1", "bWBWAsAAAEkTgsAABwQJ4BiCAA0BiZmm0", "FJuCM6AACk3A4AAASxUOAABwwKQKCAA0Bh6Gm1"]

private def bank182 : Array String := #[
  "1W4LgcAAAJEKhwAAOKBSBTwh6czycJTSBnYmm0", "BwVgVgLAAABJhlOEXPOgjGjSb/PYpMpwi550KWRjRpN//sUkAAccCeAoxPCHpzPJwpSBn5mm1", "ChtwXA4AAASoZThFzzoIxo0m/z2KIynCLnnQpZGNGk3/+xREAAckCkClPCHpzPJwpSBnYmm1", "G1gVgQi550EY0aTfnsS4VgPAOgjGjSbPYcsDqpYBgBTFTwhyZzPJwpSBnYDj0",
  "K3BCSgABSbg2EXPOgjGjSb89iQguCQHQRjRpNnsOaBJVPCHpzPJwpSBm1Dj0", "1wcLjhwhFzzoIxo0m/PYkYL0EY0aTZ7DngfCHpzPJwpSBmYsnz", "GmCiuDDGOgAHRAiHpzPJwpSBl4InS", "NoiCKHoIxo0mz2HTAnpzPJwpSBlWHnx",
  "2jMR0AA6oFzPJwpSBkWonQ", "1kA6CMaNJs9hwEAnQpZGNGk3+w4CAToIxo0mz2HXAgAGz4AvJwpSBjUomP", "3IUGBVLMAHAwCgjGjSaew2hAFwpSBiWEkO", "B4DOYA3DOYA6YGwOYUOSRoABi6Sp1",
  "0eAzmANwzmAOmCYUOSRoABi5Hp0", "DhuGAAAUncDsNwOhixSSSRoABi1jo1", "1UYBgLA5gxYHCSSRoABiZvpU", "0wMDg7BHCiSRoABh4vpT",
  "3YDgzg1gYYSRoABhWony", "mDsAYCMAwAAJSRgHYHAYocigIABjUGm1", "sGzYBzYBjBTA4GBkkigIABi5vpV", "b4bBmGwfDFhEkigIABiZLo0",
  "GzwHPAZhWFDEigIABh4vpT", "DBhmGIMKGGDhwIZIIAgYBjXsoV", "DRg2AAACVDWBwGBkggKABiUGm0", "BGRmCwWCwY6goABSYhFGSOAABiUHqV",
  "3YNgdAUAAoiAAAmQqyDwGSOAABh1Dj0", "N2A4M4MAACRgrAwwyyOAABhZInz", "G+ChqGorhmOAABg0Hny", "asAwLAMB0EY0aTZ7DkoBAAHJQCRixpM9hZpYACAVFlx",
  "YSwWCwIRWWMkAISBi6Hp1", "BphLBYLAhFWMkAISBizjp0", "DYwSBIHgUsGAEcQAARxMkAISBiWjjz", "DCWDhYMSkUWMMHASBjTjp1"]

private def bank183 : Array String := #[
  "G5AMEmAmAw0FOYBoJSBi0Hn0", "GxgoKDwKWDACNCAACNDoJSBh3jjz", "KAYKYEwGKaDQUOoFgJSBjWHoV", "0wnCwWDKmIAAmjOoFgJSBizmp0",
  "BsYa0rwKWDACJggAAiYNgJSBh4Djz", "VhMAEBOZgAgJkLoTKBATmYAICfDMgABOVLmDICKgzAEBFQdO8gAJSBjTjp1", "BDC2Cw2DKEAAJo1BAAE2GdMAABWdOPgAJSBjVHqV", "BhLBYLBkyAAE8amIAAnQ6rpxAAJSBi6Hp1",
  "2MAAAEyEAABPhdAoABMhAAATUF4FLBgBGwQAARsFxAAJSBiZjj0", "2YZRFcWQUsGAEdBAABHQZSBhXDjz", "BqwDAsAwHQRjRpNnsOhgEAAdDAKlgwAj4JGLGkz2Fm0gAKxALNpAAZSBhVFly", "BqwDAsAwHQpZGNGk3+w6KAVLMAHRQCEKsjFDSb7CzawAFapALNrAAZSBhVllR",
  "DTAG0wBjBGBpoBlAwsFgOgPAABh6MoV", "BvwOgFAAKycAwUYBgPgPAABh5RqV", "BKbAAArOqhAoGFMDHgPAABhYuqV", "NGAYEwJgTAYUEEPAABg1Ho0",
  "DMAYBgTATAYPAo2AwEgIABh0Hn1", "BuA24DAAAKItgb4WYC3gABh1Dj1", "DwTA0wPRBwzFTAWAABhXIn1", "BpQFAkCQGES8WAABg2qo0",
  "ODAw2DPA+HBBg9HKeAABiZvqV", "Bo8B7AdgGdgGUCwMKeAABhYon0", "UwDUwDGDMCJUwAAKToBgYgOgeAABh4wqV", "3wdAKAAVkYMlTAAAojYZwPgeAABh5RqV",
  "JTYAAFZ1UQMElTAAApjwhHgeAABhYuqV", "2U8AAChCSqCgYSi8eAABg3qo0", "eDYG2BgAAFJ8CQNwzE9AEAABhWon1", "2qA6oDVEUwpF4EAABg4Ko0",
  "B4EgfgAAAUxHwDHwDcMyQ5BQAABhWon1", "BqpK6AoABRFRTC0XhQAABg5Ko0", "lPAAApIAABSQAACmIAABRhdAUAApiAAAUcFiAAAKeCQAaKo1", "DZTwAAKIqktLIrEEKQAXKo0"]

private def bank184 : Array String := #[
  "NWAYFgGA6CMaNJs9h28AgAAisCAAO3gEjFjSZ7CzlQAFYgFnKgAJ2dTmeWgBk5Flz", "BQIUCJAkDwRkpeDACcgAAJy4IHZ1OZ5CISBm2jj1", "YRhLAsGNBRQ4IHZ1OInkYSBm0Hn1", "YRhWCwZRQ0Gg4IHZxM5nkYSBm2HoV",
  "VBUGqugFAAKzN7mnQRkRpM/PYmQxkpeDACZCAAAmQuCBqJnU5nkYSBnYjj1", "YRgsFgsGKCbOKAICbC4IGqnU5nkYSBm1Ho1", "TlGil+DACsxmoAAKzOkZKX4MAKzupKyyEZKXgwAnQgAAJ0LggdnU5nkYSBmXDj1", "DVgGBYBgOgjGjSbPYd9AIAAI5AgADvoBjJS8GAE+EjFjSZ7CzowAFYgFnRgAIgdnU5nkYSBl5Fl0",
  "1YBgWAYDoUsjGjSb/Yd/AIAAI7AqWYAO/gERVkYoaTfYWdKAArVIBZ0oACdnU5nkYSBlYllT", "NcDBwMDoIxo0mz2HAIAgAAj0CAAOAQBIxY0mews6cABWIBZ04ACdnU5nkYSBlTlly", "GuBg4GB0KWRjRpN/sOAwB+FUswAcBgCsjFDSb7CzqQAFapALOpAAXU5nkYSBkTllR", "DVwDoIxo0mz2HAoAnQpZGNGk3+w4FAEAAcDALwAAGiMALAgGFqAC5nkYSBjXJmQ",
  "auAAAOCgEAAcDgCpZgA4HAEjEDSY9hhbgAoIxo0mnsNEoAXkYSBiWkkP", "GnQRjRpNnsOCQBOhSyMaNJv9hwSAIcCgAGicALAgGFyACYSBhUnmO", "wCBQMFBoDAYOEUEY0aTZ7DpEHAIABh6Mo1", "GjAIFAwUGgMBg4RQRjRpNnsOREHAIABh2Go0",
  "3QxAxAHAkgjGjSbPYdi4NAYBh1jpT", "UB9gdgMPmoAAnM+BxkgrFAAYBi4Hp1", "Hwb8DoBQACs4+agACaNEBCWLFAAYBiaHp1", "Bp3xUuWjICeOIB1LlAyAnjiBISQRjRpNnsOobFAAYBh1jpU",
  "Br4qAAJkIIBKCBIHQRjRpNnsO4VAAYBhVDjz", "oNM3ANQzcAzCjsyyjgSAYBi5Ip1", "mAxgmBsD1sDsDgAAHGCYWUEAAYBiaGm1", "aWBmFg8G8HwoAADlBYUEAAYBh3mm0",
  "Dfg+BwMJglEAAYBhYrpT", "JgmAYFBQsDgAAHSCYKaASAYBiXmm1", "CYJgGB8RQABWdsDgAAHWCYKeA4AYBiYGm1", "BYWBg+IoAAqjqvCgAAO0FhRwAAYBh3Gm1",
  "DQAAEyH4HxUAATIfgcDCYAAATEFwAAYBhZrpU", "BrKEAQUMWGKYBg3rpT", "asAwLAMDgdBGNGk2ew4rAEAAcVgCRixpM9hZ6IACYBg1Fly", "MEYBQGMCHQRjRpNnsOKBUsDACUgAASkxZxEAEJSBkXDj1"]

private def bank185 : Array String := #[
  "wRg6AUAArOyGdBGNGk2ew44FSwMAJIgAASRMWlywAYBjYjj1", "wmNdAKAAVRMFToIxo0mz2HJAqWBgBLEAACWJi0mAAYBi2jj1", "GqCg4GFkIuedBGSGk357EiGQAQEiG0mAAYBiXqpU", "JTfFS+jACkym6MHnQpZGNGk3/+xSZTUvAwApMpwi550KWRjRpN//sUmhiSEXPOhSyMmNJv/2JMKlzAyAkwqGAAYBh6Lp1",
  "NfEoAAoi6MHnQRjRpMfnsURVoYkhFzzoIyQ0m/PYlQyACAlQqGAAYBh3KpU", "NWAYFgGCEXPOhSyMaNJv/2JcJ0EY0aTZ7DjkAQABxyAKlgYAS4SMWNJnsLPfAAViAWe+AAmAAYBhVFlz", "GrAMCwDBCLnnQRjRpN+exIQToUsjGjSb/YcdgCpZgA47AERVkYoaTfYWfCAArVIBZ8IACYBg1llS", "lgG8CWAeCDhhgYQgAHVAuCekb4tgBkYooV",
  "YIYEwHQCgAFZ2w4HoIxo0mz2HXAuCOB4tgBjWHn1", "UBQPiKAAKzUG1AdBGNGk2ew7IGwOBwRwAtgBi2jj1", "MEmBNAawTQHZOjZKXwsAKzOCP4PBABjVnpV", "EqUAACs6GqCgqdBGNGk2ew7oGwOBwRwPBABi3jj1",
  "ZAOQxkA3xFAAFZ3U6CMaNJs9h3wNgcDgljRWBABj4Dj1", "FwNYFwN8RQABVFUlOgjGjSbPYcCA2BwakSQ0BABjYDj1", "WwD1bAMwYVWDxw1egjGjSbPYcGAuCWN0BABjYsn1", "wjBYFg2aCgoIQADhQFwSQ0BABi0HoV",
  "MEmAUGmAUHeCTo2Sl8LACvDOLZ/ABABjVnpV", "GviKAAK0KtK6AUAAqiIp0EY0aTZ7DiQGwOBwR/ABABi5Dj1", "lSgAAVnXxFAAFeHXldAKAAVxMU6CMaNJs9hxYDwoOCOABABiZjj1", "BqwDAsAwHQRjRpNnsOVQBAAAlYIAA5VAE4CMWNJnsLP7AAViAWf2AAiOABABh5Fl0",
  "GrAMCwDAdClkY0aTf7DlcAQAAJaCpZgA5XAEhZGKGk32Fn+gAK1SAWf6AAuABABhWllT", "BrgYOBgdBGNGk2ew5ZAHxQAByyAJGLGkz2Fn/gAKxALP/AARABgzlly", "OBg4GClgYASk6CMaNJs9hy2AIAAEggQABy2AMIuedClkY0aTf/sSkjFjSZ7C0AQAFYgFoAgAMg4AABhZll1", "asAwLAMAAAEkToUsjGjSb/YcugCAABIYFSzABy6AMIuedBGNGk357EkVkYoaTfYWgGAArVIBaAYACo4AABhZFlU",
  "GuBg4KWBgBLE6CMaNJs9hy+AIAAEigQABy+AMIuedClkY0aTf/sSxIxY0mewtAUABWIBaAoAC4AABg3Flz", "DXAwcDAlOhSyMaNJv9hzCAJwqlmADmEAVkYoaTfYWgOAArVIBaA4ACATllS", "auAuAdBGNGk2ew5jAE6FLIxo0m/2HMYAgADsIBOgjGjSbPYc2AgAGoEALAgGImACAXpmR", "auAAAOdAQAB2MAgADmUAVLMAHMoAkYgaTHsMRUAFBGNGk09hqDACAXEkQ",
  "GtAdBGNGk2ew5nAE6FLIxo0m/2HM4AgADsoBOgjGjSbPYc+AgAGoUALAgGIuACAWpmP", "GwgucCtICkYgaTHsMRkAFBGNGk09hqHACAVEkO", "BqJAKRixpM9haCIACsjFDSb7C0EQAEjEDSY9hiNgAh6AKAUijN", "wYwawbhyDBChRCGhHkHpTMvqoSlBoaNp1"]

private def bank186 : Array String := #[
  "NGDGDWDkGCFCiENCGXokEOBkXtp0", "asGsHUGQGGNAQ0IBiQgAiGXokEOBj2Jmz", "BqwHBsFmNgGXokEOBjYooS", "xsZ4AwLAjAb0BjA4fAeBKGFGG+iwOBk3CjV",
  "CGAaGAawHBsG2Y2AoYUZeiwOBkYooV", "apgGYLgLAMFjFgYUZeiwOBj5qpU", "NYaBwMJM4UZeiwOBjYqpT", "aMDQdAyo6AZeiwOBi0FlS",
  "a4UeEiPBeiwOBiWIoR", "DaDCQUCBCwOBhVEkQ", "QYBwYBkYBrgeFYY4YoRwFABjYrp1", "DSMAyMAwwPiwjLAAII4YoRwFABi4mpU",
  "wDAwDhgPYHB4OMJTwAAKTjhjhwFABi5Rp1", "BoGAYGAcMB7A4PBxgrhjhwFABiZxpU", "2GA4YDeDYMJRwACDDxjhwFABh5Goz", "NjA4wPGAgIRwFABhXGoy",
  "BshyGAAEOFYMPAlABg1CjR", "Y4BjBkUAamAasB6HuBsKGxYd71gABi3Gn1", "DSg9QPOAzBwOBQ6jd71gABiZto0", "NIwDgwDOAiAwAAgoOwKB4F71gABh1CjT",
  "DTgwAARIWHCmBAMUcAH1gABhUnmS", "BpgyjA8DwNCAYpIANgABg4Jmx", "EwcwcwTB2AMGYUngAELB4zwoTxYABi6Gp1", "G2HYdhYfAYbAQEIoTxYABiTDp0",
  "BpMBkwH8CwAABDwWgsDwITxYABh1CjT", "agNTANTAMAAESF8DAAE5mFBiwQSw8ABi3uoV", "GrgMoBsoBzA+GAAIsIAACaLn4ABAYHgQSw8ABiXGn0", "C4EwTA+gwABSWDCVMAAgUDxjpCCWAABi5GqV",
  "DQbYWD6DAAFEcYCAhJCCWAABiYmqV", "BqwHAcD4DAAFMdQAAgkC0CgeBCCWAABh1CjU", "GvgYAAnQ0oAAI6Cw4UwIBitgAiWAABhUnmT", "aAACKgvhgACKgmAAAI+CwMDwPA0IBiugA2AABg4pmy"]

private def bank187 : Array String := #[
  "BrisBC4YSEg0IBivgAuBg3pmx", "BQSYByYBxQHMDBg6GAAQiBsOwP0FcMCQBjXGoV", "BuKAeKAZwAABCYGYHgAABFE8C0FcMCQBi4CjU", "JYDnA7CwoIAAUnGOPgMPkGWwCQBjVmqV",
  "NOBV8BgACiIAAQuBeBgAAESE8CkGWwCQBi5CjU", "SngAAUkAAApKgAAAUxfAYAApiAAEMgbCQwAAEWFILQWwCQBiaCjV", "DZTwAAKIqqBKAAENgbCQwAAEaFILQWwCQBiXijU", "NsOw3gMODgcLwWwCQBh5Noz",
  "DeOQYIUKIQWwCQBh3toy", "3IMgYxoCGhAMXEAGQBg2Jmx", "MHDNMDTAwAAgGAmAgAACKg5BGH8HAABiWijV", "NtA7A7APAzKH8HAABh2Ip0",
  "wAMBZgYTYDAqG8HAABi5yqV", "bdzBxwMDwUOG8HAABiZxpV", "G9gdgHgFga2EG8HAABh5Ip0", "EYAAAAoQgwAFAGBQBpwGYAAAjQyMAwIBi+gA2DsHAABiUnmV",
  "UR7A7APALAAAAKMNmbY8HAABh6Ip1", "Ddfg+BIDgpZE8HAABhUGp0", "NEgBIAwaAoKHAABg1EkT", "0sAsBYGg8HAABg1Doy",
  "Bg87BQWDQpQEAABhaQp1", "DRg7BQWDQpQEAABhYOp0", "NDA6OijoKwNAwEAABg4uoT", "N8FgGCxglEAABg4Koy",
  "BZzQAAlOZ4Vw54kAABh4vp1", "bMBYBYEkAAJI0SgAAlQvB4kAABhYjpU", "BnNAACWOYsEYSngAAUlwQ4AABh4vp1", "NlAABIhk+HAAEiGSAAEiH4JgzhUQ4AABhYqpU",
  "zzmgABJhzPCU8AACk3Ep4AAFMXJAAABhZRp1", "NzzkgABKhzPBW4JZAAABg5xpU", "0AACXC+DAAEuHwWAYLGAAAJOCAZKoz", "aIog4GEmSKAXqoy"]

private def bank188 : Array String := #[
  "bEEQBA8KgILPhxuBi0FlR", "a4XGILPhxuBi3rnQ", "BtERPhxuBi1mnP", "G5hhwsQC0mwAFxuBhzllu",
  "GF2DAZDQLBnFhhgBQBiaRp1", "aYXZDQLBnFhhgBQBiYup0", "GkAwGDAY4DDYBhgBQBh2Ioz", "YMXYYGoawWcaMdwAO0BjYop1",
  "bOALAYsBjAjAwLgNCAY14AJjuABQBiZJm0", "wMMDAAAKTnmOBsUUZKWOABQBiWjpV", "BqoMBgwGOBsAAACZDMNgWOABQBh5oo0", "BoYGGBlB4MtjwOABQBhZIoz",
  "NqAcDHAzDDBoGhAMbcAFQBg2Jmy", "GygSgXgAADlBxQBg2EkR", "hgOGA74sG4CMMUBI+gBjXGn1", "0swAyzADhgP4PCsMMUBI+gBi3IoU",
  "BIwByMAYMBrA4VmD4DAAFJwQzwA+gBi3uoV", "DZGAORgDBgNYHCswVwzwA+gBiYOn0", "NAwDAwDJgPwmDBsDwA+gBh5Ioz", "TAMAGAYGAYmAewJMGDYAiwtAFABi5Io1",
  "DB8DRYDFgO8AAABNEAAEeFgAAcMDmCLeAFABiYkkV", "NYqDIPIMoDDhwreAFABh2jp0", "BtQXBKBKAMAwErweAFABhWJmz", "DQwMMDODEJMkFABg2Ioy",
  "acGcHkDi4AAOWBRFABg2kkR", "DAzQI4DjgMwAABGcMHDoGhAMdEAFxKfAABiaJm1", "DQwM0COAzAAAEUcMHDoGhAMdMAFxKfAABiXpm0", "DgqAsAsAw4mDHEnGwAYBj4mqV",
  "2oBgPAPAuBWcScfAABi2Ho0", "BtGBxgZYGISQQScfAABiWIpT", "aWBlgaIEgAACIwLAAA64FMcfAABh4kkS", "BfwRgfhXYZ6yQ8ABiaPp1"]

private def bank189 : Array String := #[
  "bfwRgfhWGescQ8ABi3IoU", "DfgPA4sG4CscQ8ABiXGnz", "MHZGAcwUsGwOescXgABjXop1", "LTA0GA1grGAAABNFhz1jiAABi5un1",
  "NtYAwNwrMHwMAATxz1jiAABiXuoU", "G2sAYG4VmBLljiAABh4Onz", "LtcDwlCwwQyyQ8ABi3NoV", "NbgG4A8DiwFgIyyQ8ABiXGn0",
  "tDgDQ4AwAAE8ciDIBgwAARuBQAAcWA5oyyxoABiyDkV", "DSgygxgAABEYFBgUGhAMfEAEyyxoABiXpm0", "Bd5gPgMAAUlYJQGBgQyyXgABi3uoV", "27zAVWCoGBgyyXgABiYOn0",
  "C72AAAApL4DAAFMXCMHwGAAKMOCGWSAABiXIoV", "bd7AqSuEYUuGWSAABh3In0", "2MCMBYIxQAAJBAsWSAABhZMoz", "BswTA4QwuSAABg2Ioy",
  "BtwXAcEQsOCzAgGP+ACAUnmR", "GsGHD4EAXmnQ", "G4wREEATDnP", "G6EkAVCjO",
  "mAYBgBgDAECaCCSFncDOBk1ijV", "TAMAwAwBgsLDQAByMhaCCSFnkIOBk2ijV", "WBgYBgMOONlQAB2NoIJIWewOBkUCjV", "amAcAMBMMKIJIWewOBkZPp0",
  "CurAoBgWYIJIWewOBj4vp0", "GnBMFxQJIWewOBjXKnz", "amA4AwEwxIWewOBi4uoS", "BqwUBgWWewOBiXDoR",
  "BpwTBcEWewOBiXqnQ", "WHYZhscTB5QQMHKEsInnVQOBlaGp1", "G2HYZhscTB5QRKEsInnVQOBlUGp0", "Bswcwdg4EgUgAAOkGEsInnVQOBk0CjT"]

private def bank190 : Array String := #[
  "BqYC4CwDAYHgcNCAZD4AJ+NNABiYpmy", "DVgaBwMGEgaEAyIQAdNABhUmmx", "BYAwWAO/gMLCw2CPzFBEPAsBj1mqV", "DbuwMFgCBDFBEPAsBjVijU",
  "sAYLAHfwGFhxsJ8XmKCICEgBj0GqV", "DbuwMFgPAVAAHFApBGKCICEgBjWijU", "wMwGzAbgtAbAwTAnmKCIKAChj3roV", "LuwMFgPAAAAKIwAABQhAAHJA7eYoIhYABjaCjV",
  "DbvhhwSDWZQABywMYoIhYABi0CjU", "BthsEYAAhYLYEwwoIhYABiZOoz", "bx4RgACGgvBYIhYABh3Doy", "G7BYDBMKLYABg3qnR",
  "0BiBEBmFhjGhxGPH5IBQBjYGp1", "HBpgYWB4C4E4AADqgVgjHtABQBiZijV", "GmFQDgY4H0DQYxINCAZHYAPtABQBh2Jm0", "awxwkDQVAAA7IFwtABQBhZCjT",
  "b0HQXgYAAONgGhQBg2EkS", "CBgwGDAZYG8AhYwQ5IA+gBiaIp1", "GggYMBgwG8AhYwQ5IA+gBiXop0", "DSQCwMsDvAxgAAchAKZIA+gBh2kkT",
  "1hjhIHCAAHBgNE+gBhVijS", "BfwE4Bk4BmFhjCcUg1OAFABi0Gp1", "fgacBgYWB4CwSAADhwGRJwB4Chi0CjV", "G1AVgGVgG3AfgYcOFJwB4ChiWjpU",
  "qCoEwN0B4DDhwqFJaJBIsBjYNpV", "DgMDCwPAWChEYAAVkAAcaAgAAFEYxJOAFABi6CjV", "1QYY4SBwlQABx4CAAAUxlJOAFABiZijV", "a+ALAYsB3gYAABLhAAAk4LAAA5iASXJOAFABh5kkU",
  "DYgHAxwPIEAAAkIIAAEpBwAAczAKOAFABhTEkT", "3oOg+B4DAxaFABg2Jmy", "BUCwLB4NBxMSLSIAABiZGqV", "GjAsCwdBXBaVAAsBiWHpU"]

private def bank191 : Array String := #[
  "DdCWAwIBJAAACQQLAAA52ATDFAAsBhYEkT", "cCwLB4NBxMaBLAAChiZGqV", "NuDw8GgrgMBLAAChh2HpU", "kAkAmAyYDPgMeAAAdBAIAABSVPCIAABiZEkV",
  "BcFweHg0FpgoIIAABh2HpV", "DYwMLC8B4IAABNhAAHSgOsIIAABhZijU", "NmGOMgkKlAAHTgMIAABg0CjT", "BOWAAI5AvlgACOQMoAAguAugax4AABg3MpT",
  "FADAGAwBgYB4sFgoQhZwoB+gBi2mqV", "DQMAwMAw4BsCYxwoB+gBiUom0", "HABwCUAlAAsAYAAEqgcAAHTwCWB1BadFANABi5EkV", "DUwEwAsA1wAAAJaCMBgAAAURSwDaEAydQAbOFANABiaJm1",
  "1YFgDgNoAAAJeCYMapwG0IBk7gAuFANABh5pm0", "BDAZYHhgGYBoBqFCOFGgABiXro1", "BpYHMEsBvhgACI4C2BMMOFGgABh3uoU", "BwdhChgABSaQAAJiDSAAITgLwWZpwYAABh3NqV",
  "bsAAACZgwiYAAURVsBgmCVwYAABhXqnU", "BOA04DAAAKTnmiAAABIMBQAAddAIoCKaAA0gBiWkkV", "wwDAYMB8gPAAABJYGzVNAB+gBiUom1", "JgJgbgLgDAYaq0IBlCgAqSYANABiZpm1",
  "J0wAAFZ1YFg6BoAAAJPAmDCrQgGUOACpoANABh0mm1", "HYHYEwbA+GAAIqgLYEwwpoGgABh3uoV", "DYNgAAAT8GERgABWdsBgmFVLAAABhXqnV", "3YNgWAAABMIG5QAAExgWLAAABg5spU",
  "b4eDgMLFC4AWIpT", "a4OAAAIugNkLJgvDAgGUiACAUnmS", "N8HwUAAIegLwWYAYOnx", "GiH4LISIAXMnw",
  "BvBhYAVDnP", "GyHUClQKAVllO", "IFAwTiYwQDZ38XiQYBlZxqV", "BrYC4HgKBGAPAODg2d/F4MUYBl1no0"]

private def bank192 : Array String := #[
  "BsDwMfBLA4ZoxIItjWQNABkYoqV", "D8CsDQwGHCAAAKI2Egi+WQNABj6Lo1", "GggXAMGUWvAi+WQNABjYLo0", "b4WCg4IkBBC+WQNABi3Nnz",
  "NYsGgYRAiAhoQDKnABWQNABh3pmy", "G3gDgCgHBixALWfAAdABgzllx", "BYDDMOy0Ng0KPAIAChh6QpV", "DVgMOy0Ng0KPAIAChh4PpU",
  "DZgGCYMowAAcFgCIAChhTEkT", "YZh3wdsHGYEWHDgABh6Sp1", "GmGYd8HbAYEWHDgABh5Ip0", "0YBg7AYMLB4HDgABhYGpT",
  "BhOAABOTD4MY4aCsDgABhaGp1", "GmE4AAE0TD4MY4aCsDgABhTDp0", "br+B+AeAMDwRhSzgABg4CjT", "BpgYfBiTgABg1moS",
  "w7DBgDGDBgDowDoqIAASlwg4sAChi1nqV", "bsFGAYAAEkaMA0QMYLBYgFrbgAIg4sAChiTll0", "TA0wNYIQMAACWMIHcBgsQC1uQAFSQFh4Chizll1", "BYdhuE8BmE8B6GsVA0IBligAqSAsAChiVpm1",
  "GjBjBzFsGYAwayAsAChh5wpU", "NMMw7Lw2AwsAChhYDpT", "BwHIYcBsch8ViabjhtAgABi5yqV", "GmGYcRHB7AYWNAgABh5Dp0",
  "0YBg7AYMJIAASMGwtAgABhYGpT", "wnAAAnJh8GMTQAAkoPEIAgABhaGp1", "DTCcAACaJh8GMTQAAk4PEIAgABhTDp0", "br+B+A8AweExSwgABg4CjT",
  "ODgoahmHgligoQAAChh0GqV", "BswAAAJozBlGGAAA41AEQAAChhTEkU", "DDMOBQDkoDLAoMJHHgADxiYDp1", "UaEJUAAJkNgAAAmQ2CIwAAOOQBAAAKI7I48AABh2kkV"]

private def bank193 : Array String := #[
  "GjAMHYDBhJAACQwNhCVAACbDGGF79Gw6QBlYGpU", "BhKmAABSTD4MYogABIoHiEYp79Gw6QBlUGqV", "DZTwAAKIq/gfgPAMHhMMsYp79Gw6QBk4CjU", "NMDD4MYAAAkkDwIsp79Gw6QBkZGoT",
  "BrDAQJiwpF79Gw6QBj0GoS", "DRwLAwmAQX9Gw6QBjXqnR", "0ECQMBCyGw6QBiUCjQ", "bwxY6QBhVDnP",
  "algLQ6QBhWFlO", "FwXBGBjAYGFmCCnlnkYkABj4KnV", "Bo4FYCwAwFYZwMeWfQkABi5spU", "GlBcDgGBKGWfQkABiWIpT",
  "DUYChgeDhgQDL3ABfQkABh0nmS", "BGAzXARgKGCYOsDYEAy+QAfOenQkABjUnmV", "BoYFwDAMFjCOenQkABi4KnU", "DQwAAAJYhwAYEcCenQkABiYLoz",
  "WA5wMWA0mQAAnNQxsdGAbQeckkwkABjYmp1", "bMgABNEMC4BgGCxiwckkwkABi4KnU", "YZhmAAABSXDyDIIoNBhRyTQkABi0CjV", "aGAAAAmQgAAS4Q4AMCOBVyTQkABiZro0",
  "aMDKAABIQRQBglCTQkABh1moz", "NMWYBAjQkABhWjny", "10BcAAAdmA44LEAtgEABkABgzllx", "CDAMDAO+HCoMMDDA+PAABzSAJ8BySaH3gABjSDkV",
  "aEChmEsE4HSaH3gABi4qp0", "BqwSG4HMMaH3gABiYPoz", "bBoGEhnBrBRjh+9oAARj5Np1", "BvAAACaLgR6gdmOH73gABi3to0",
  "BqgsDFuBsH73gABiYOpT", "E0AAEyGcAACcmCgiwU573gABiaQp1", "Bs0AAE2GcAACaJgoIsE573gABiYDp0", "brStAsDFQx73gABh3uoT"]

private def bank194 : Array String := #[
  "GjBYwngABg4KnS", "DBlQGVAYAAEpOCggjjJAAQsBh6OoV", "BowZUBgAASROCggjjJAAQsBh4uoU", "QBAMAoAhRKHCgANABhZrqV",
  "DZgSgEoCIOgKAAAcPAOKrEAth0ABkANABhTll0", "BrGxuDQIUGAADoUAaNABgzEkT", "CYDJgPwmgABKhYzJGJA0AsBh6Op1", "NJgPwmgABLhYzJGJA0AsBh4up0",
  "LgqDqDuBwhSQAApMoYI4AAsBh2IqV", "NhOQAAoiuAuArRQeDAgGZiAC4AAsBhUnmU", "BGgHGgGxNAACSgpuFlYKAECwBh6Op1", "bGgHGgGxNAACTguFlYKAECwBh3Mp0",
  "BgmmYUKSAAFJxhOGFOAAUChiUGqV", "QnIAAURGAYAAACiJwHgbBAAAFCE4N4U4ACwBh6CjV", "NhOQAApiYGGqgkHhMqgQ4ACwBhUCjU", "GhxoSQAAl4JDhIWZYOAABhaPpV",
  "bocaEkAAJBAkOEhZYOAABhXjpU", "D4PgjRgAApPg4RwJPjAAABh4LqV", "hNIAAVkIAg2NGAACiIhRKHjAAABhVmqV", "GxBGTAABTHWIGgZQABy0A4oqxALY7AATAAABgzll0",
  "DZIAASSBlHAACSQPAwWMeKAYKnT", "asKMHCwZAAAj8CAYtny", "aYEOCQIKAYNnx", "aQYSYAVDnQ",
  "b4FAlDQgGaeACAVJmv", "a5AtaAqLVIBbI4ACAWllO", "BYMMDYwwNjMI4PMRQ+0xysDIOBmWHoV", "NYwDYwDGD2CsEyBQ+0xysDIOBl1CjU",
  "DUMA1sA7gwwMHAAAdZgCGBuA+0xysDIOBlYkkT", "14GwLAYJYMI0xysDIOBkXqnS", "FgNiIMgFgNYNhigAAdbgCsHRpwT0IchkDIOBm4kkV", "aDAciAAJI4wG2BYDBLBjhuCetMchkDIOBm3qnU"]

private def bank195 : Array String := #[
  "NvAOgORAAEsTBYCwJwMbe4ZkDABk4NpT", "KB2qwBpgAAASIX0MAATmTzAAJENhUakEbe4ZkDABl5On1", "DZEAASYXgbAGCWDEkEbe4ZkDABlXqnU", "iAiAjAY4GkDDAgAAOwQBShSwbODPiTABlYkkV",
  "BQIAAojScQABRGRAAEuF4GwLAYJYM1Swbe4ZkDABlXqnV", "DbwAAAE2HWRAAEhBMFgLAnCwbe4ZkDABk5tpU", "NyClkQABIwWHA4Kgbe4ZkDABkXtpT", "Bs4Ci3Alwe4ZkDABjVpmy",
  "G6CMZQAAOywBQgZkDABiYEkR", "bMEAAOBgHiYEAzcQATABg0nmQ", "JgO3AmA2MA87uRYOwIABQBh5oqV", "GsYB3AUDGAYYH4WPAIABQBhWIp0",
  "GhgcoBgGB4AAO0wBxQBg2EkT", "BhgDY9BhgDBgMQmNh4BAA+gBh6Ip1", "NYYA2PQYYAwYDEJh4BAA+gBh1Ip0", "DQYD6AYAYDLA2AAB2yAOY+gBhWkkT",
  "BfANMD8CgTA2gMOHCtYAFABh2jp1", "DYgDAzAMDHAwAAE0QAAE2HAAB26AKJYAFABhYkkU", "G2gSgDBaA8AAA6YHV4FABg2Jmz", "DgsDhrBdBlFsB2CHSAAwBiWHp1",
  "b8AwbgAAAJogABBwXg3AaEAzhwAZdoAABh5Jm0", "FJCAwfJIAApPQAAAJ4gABCQQAB2QMh0DQgGcSADKgAABhaJm1", "GqhAYdAAAAmQgABCwQAB2wMh0DQgGcWADKgAABhXpm0", "Cy4DzMC4DZwDAAATYQAAhoIAA7oFoGhAM40AEw7gAABh0om1",
  "VgRgWFYAwWgAAFEWDHgAABhaMp1", "G3BMHFwGFrngAABg2Ip0", "1MBcBMCEVgAAclAOizAgGcmACAUnmT", "GmCwDBZlgAXqnS",
  "GzCYAVmoR", "EgMSA6u4wAAjJAwaKeDaLQABjYGo1", "0TAMYDBMDeBzAMAAILAgADiwFvAN4GhAM5sAEwaLQABiZpm0", "BosBmDCwcg7AYAAQaBAAHGgMg0IBnOgA6LQABh0omz"]

private def bank196 : Array String := #[
  "KwmgAAnNdzgABEhIDA08/HgABiaGp1", "NrCaAACaNdzgABFhIDA08/HgABiTDp0", "N1AABGhsGgUESA/HgABh1CjT", "G4sAwWYngABg3qnS",
  "RgDgaDaD7AHA+AABzkAowEwIBnTgA2DUANABiUnmV", "Ls8CYMJwAAiYPG54UANABh6Gp1", "G3aQWMTgABFQSEUANABhUGp0", "0SAEgAAARcFoFBNABg1CjT",
  "WHYcyAAJMJ4GeFOWACAApiXNp1", "GyeYABKhlF9gAEqEAACVD8EYFYWACAAph3Kn0", "E0xgKAAAIBgNQbwNCAZ2YAOgqAOAApi3pm1", "aMGMHMgACQg1gMLBQqAOAApiXup0",
  "GDGDmQABIwXziAAKTWAwsFKDoAAApiXup1", "DRgxgwAAJKCrWAwsFDoAAAph5un0", "YZhzIAAk4IAABSbgx84gACjC4U5oAAAph3Np1", "DVTDMMAACUg3BlK4VoAAAphXNn0",
  "HQGsG4ZgwsH0GAAEDwEAAdeAiEg0IBnfgA6CA9AABiWJm1", "pgmDCMAAIrA8booNAABh4Go1", "Bo0BsDQHIgACXg6ExQwoNAABhYNpU", "BWFhGjAABSbGKQAAi8CQijAAABhUGqV",
  "bGTAABRFUAAEYgTwGgUEZTAAABg1CjU", "DZEAASKBlGgACRQOLAMFmaKAXqnT", "acKYOE4AAAjUCAYroS", "BrFFRcKAXroR",
  "BrD4LcAAA43AFwWIBbYoACATllw", "bwYSIAVDnP", "QAQNgFAMGNUt3kA4GAcAAHAwDEBDQgGemACYIgiK51MEMOBm6Jm1", "DQQAQNgFAMGNUt3kA4KAcAAHBQDEDQgGeqACYIgiK51MEMOBm0mm0",
  "BGBGBEFcAAABSQYBgQDPXABkYIgiK51MMIOBnUnmV", "OgsLA4KQMg1jAAA8hyRgiCIrnUxQOBm0CjV", "2UCUAeAeDU8DhYgFtogAJgiCIrnUxQOBmTll0", "BowWEYTAiCIrnUxQOBl5Poz"]

private def bank197 : Array String := #[
  "GmHExDYIABh3moy", "BugUCUDYIABh1Hnx", "BugIABg1DnQ", "CxYDY7AwyDoONAAAPUHBAlh8WDABj0CjV",
  "b0DQDAjAwHBaAlh8WDABjZtpU", "NDAXAgAB3sA8EMCAZ9IANh8WDABi0nmT", "DWgTAGBjVLd5AO+gFKB8WDABiVpmy", "BFoAdGMAYAwOE2BkhDh0F4ABj2HqV",
  "bRhgLgQ4G4AADgEAQwJoDYEAz7wARDh0F4ABjUnmU", "GwbAsEICFPAYliuHx4ABj5Ip1", "WBYA4AMDXC4YEEOHx4ABjZrpV", "DQ4BYHBwzW4EOHx4ABi4voU",
  "GuAoAwURGOHx4ABiXLpT", "NFATA5TwAABzCALwcLEAtu8ABHx4ABhzlly", "bRQkR4ABg3ooR", "BRQYGHwMYw8HE4xwDwChi0GqV",
  "uC4A4AOAXAHAGAwAAD3gdnGOAKABiaCjV", "G6GgKAKA0BQGDAAAfEDGOAKABh0CjU", "NfAfATA8DAYAABzMAjgODQgGADAAuAKABhZJmz", "DYgiBYBBgwAAHNQCUDQgGAFAAqABg0mmy",
  "EgDBjB2GihYwQ6QA+gBiaIp1", "aSAMGMGihYwQ6QA+gBiXop0", "GlBYdh4wAAOM4AUyQA+gBh2kkT", "gwgyg4zMFCTgMhSxQsGgBi3ro1",
  "DWwGDwMYOJywABFQRgLwDyxQsGgBiZupU", "14MSDMCJAwRQsGgBh3GpT", "DgBgxgygyCAAHQwDhh3CAGgBi0om1", "WAMADAQmwAAmj4W8MGPCAGgBiaMp1",
  "DeAwAwITYAATxEIjPCAGgBh2Ip0", "2IIRYAATISW5QgAAHFYAiDAgGAZAAiAGgBhUnmT", "FwGgCgAoCpAAEMgTCiZCWADABi2HqV", "CwAwAMAeAeBRBrGmCWADABi5sqV"]

private def bank198 : Array String := #[
  "1wDADASBIJXBAADABhWIqV", "BqQUgUgQAA4zAHghgQDAQgATABg0nmU", "DRQBIASAGBjVLd5AONQBZaDABg1pmz", "YCcAnAJGBMeocAFABiZrqV",
  "CIBKwNY6MQcAFABiZxqV", "CQNkVJASAghQcAFABh5wqV", "DQwAwCQMgcAFABhWjp0", "wJgGCwBsOHwAAAmoLGAAORIARYDSQwAFABh2EkV",
  "DQwBwLgGBYJUwAFABhYtp0", "wAAAFJhEwAApJQaBgMDhAAAFMVABg6Np1", "0YFSg0DAYHCJVABg4Np0", "boBQAUAMHgAAOygHRaFABg2Jmz",
  "GKgzAFgDMBgOCQuBAvLQdgABj3toV", "sAYAGACwDY7eGBAiCFgABi6Mp1", "bwGAGAHAecRgiCFgABiWIp0", "0OA4lIAAHJ4AnBiDAgGA9AAiFgABhUnmT",
  "BwjA1DcJ4EILwDEAsADxh2IqV", "NeAMAMBwAAATSBsADxhSDkU", "Y9AOA+PjRgNgEAAAPzAXDIEAsA8Bh1ijV", "uAXAbC4GAAAJtAjB6AAOUIAUsAwAACiIgFgABhaEkV",
  "1oDQPGgQAABN4EwwAByjACnAetgABg1kkU", "G0oweCinCxCo0IBgSQANgABg4Jmz", "B0HQIgIgAAAJpAgwAAA6zAEEAQWIBboIACbhoAABhzll1", "CwcBgBgZ7JjhoAABhWIqV",
  "Dc84AABOwSQAABzCAKQEMCAYE8ADoAABg0nmU", "bCLAACZCSjB4aK8LkKRoAABg5Jmz", "WHAYAYDhyFRlgAEgBhWIqV", "1kBw3DgAAEwgSAABzOAMgwIBgVQAMgBg0nmU",
  "BgBgQmwAAnwzgAATxvTQAABh2jp1", "YIgiCFGAAExBpAAAmQmAwOG0jQAABhZtqV", "BgGBCjAACZg0gAATYRg2CnTAAAVlxCgAABh4tqV", "wMGwowAAmoNIAAE6EwGDwp0wAAFURCgAABhYNqV"]

private def bank199 : Array String := #[
  "BVAOwOwDgwDCAAAAow7B+GAAHjwD2BiHagngdCNABkYijV", "NGCFGAAE5BpAAAmIJgMDhOmAAAqjTpgAAKkKgngdCNABj4NqV", "DBsIjAACswmwAAnYM4AAEzBMBgcNZl04ngdCNABkaNp1", "NAAATUGEWAAE9BAAAT0EYPAAABOIEAABMMBAAHCoAgAAJmgIitCAYGUAC4ngdCNABj5pm0",
  "1xYRYAAT8HxTAQmFFBQABwuAJ4K0IBgZwAPgdCNABi0mmz", "NAABG8B0JQUdCNABiVDnS", "biC2AwQAAQEgFgdCNABiYKnx", "G8GELAuCNABhXKnw",
  "GAYB4BYB4D4HggAA8+AQgtAQdDqS0gBk2ijV", "GBgSA4EgBBIbQAAehANoCDodSKABkUCjV", "BowDBYRhMCDodSKABj5uo0", "aYGHExCDodSKABj3Goz",
  "NMLAYJhz8AAgwjodSKABjYKny", "baBQJQAAEKEdSKABiVHnR", "NY4MJz8AAhwyKABhVGnw", "DMDQKAUDUETQkTzgABi5IqV",
  "NOCIkTzgABiYLpU", "XgfBQOBjgcpwi5/4ABSUTQNzzgABi4op1", "Ng4A9g+AvAPPgNzzgABiYOpU", "0PglOEXP/AAKSoSnCLn/gAFMZYDRNCzzgABiYtp1",
  "NXAVUCWWA0SzzgABh4NpU", "DfCQizzgABh3roz", "EUBpYB3AHAbhnWWBiDhjgABiWHqV", "N3Ag4A63AIAAHT4A0YBywGwIBgjQALhjgABh0nmU",
  "DjhQ8IiwkQ84ABi4LpV", "BDAcMBqHhrhEWCqDgABiYNpV", "BqBqBvgOBmWBuDgABiYOpV", "bBsDGqqGqJYWDgABh4IpV",
  "BubKsAAACfCLAdiwWDgABhZvo0", "BqbgIo4HI4WDgABhXtoz", "GuEhDgABg3LoS", "wOGA3DwhRz/AAJTRAACU5Z4c9IAQBi1mqV"]

private def bank200 : Array String := #[
  "1cB8CEXP8AAkiAABJGwcAABwHACRrEAt5UAB9IAQBhzll0", "BgcMB4wHjAcKOf4ABLGiAAEschcA3A8oBQBiVnqV", "DcYD4wDhFz/AAJEIAAEiHQGAAAcCwAg4BrEAt5kAB8oBQBhzll0", "CgNMOAw4DzHA6xYDkD1gABh2HqV",
  "BsHAHRwB08BAAA65AFUlYEAwU4AH1gABhUnmU", "Gwi5/gAEuFYBwIj1gABhXtoz", "sA7AwmIoDODMLD4wAA+2ATYD8SFgABhxijV", "2HAOOA86eAgAAdfgDDAawbAgGCtAAyFgABhUnmU",
  "JgmAYIweB4AAA++ARQMwBIAQBh2CjV", "BjYxYDAAATIbgKBjwaEAwWIAEwAoBQBh4Jm1", "BDgHDgG8GdPAQAAOxQB1VgQDBZgATAFgABhUnmV", "0lAAAToWOEXP8AAlYNYHCwHlgABg5vo0",
  "N5c4Rc/wACWg3Bw4GlgABg5Poz", "BviuCRFgABg3NoS", "HCCGYJkUAfhSgnpQAABi5xqV", "DJ0hFz94ABWRDME3CjBERQAABi4oqV",
  "FRDGDODgDWCjUERQAABi6Qp1", "1XUwThQDcKUERQAABiYNp1", "2EXP8AAkwuEIuf4ABJIGaA7MERQAABh5Po0", "DQAAJULgAABJYGkDsxQAABg5OoT",
  "RgB0lQAAnNzAHYeFCDTwgABiZLqV", "NnKgABNGSAAEhB8JIAASeBo8A+PTwgABh4OpU", "xgMBgDlOEXP/AAKSYgGoZ0cBp4DwgABh4op1", "DYGANUxANQzo4DTwgABhYIpU",
  "ucAACbDGdAABSdgKCHArgNwoAgABh4op1", "TQAAToYTc/wACUg+EJuf4ABK4HaeA+OQwAgABh4vp1", "QwHOAABPh0vAMw41XCtAAgABhaRp1", "aAAAmIMIuf4ABLQXCEXP8AAlsCSwsBsYgABg5vo0",
  "pAAAmYIAACZgwi5/gAEvBcIRc/wACXQMpwi5/4ABSbM0AAABg5vo1", "2cAACaggAASCBcAAAJfAq2YAZOoU", "a4sIuf4ABIYGiEXP8AAkCAyIAXooz", "aULQGCyIAXIoS"]

private def bank201 : Array String := #[
  "KgGKgHGB1AxKEx4AEAsBh3NpV", "0YIYGDBQsPgEAsBhXGoU", "wjClGFHP/AAKTCigABScY4CDQAAsBhVmqV", "bKMJuf+AAURhJQAAojKcIuf+AAURVeB4JBwsBg1ijU",
  "hwDlA5QOYKEMAAHS4A7BqAwcADxiUom1", "DawKwLCsNhgwcADxh3MpU", "uBwuDjiiAABSbM0AcADxh2IqV", "GvAq8FGDQAADv8AaGBAMHaABcADxhUnmU",
  "lA5QMQDA3gEE7EaD0ODgABh5IqV", "DQwN4AwMwzKAAB1NACirgABg2kkU", "wYVjEpwi5/4ABSeDwGH0BwFABiXmo1", "CM1AABWYTlFz34ABWdlOEXPfgAFZyDIHDgAAAoIIAAeSgDQQ6gAFABh6CjV",
  "eBweBwrQABwJACwwIBg9wAL2AAABhUnmV", "D+Ab+Acowo5/4ABQhhRQAAoQywHb8HKgDQABh4LqV", "BPQG9AepBxGBjBgAAFHBAADysAQwMw5MAAABhZCjV", "CUYTc9+AAVmEigABWZThFz34ABWdlGFHP/AAKUMKKAAFKGi1MAAABg1mqV",
  "NlGE3P/AAKcMJKAAFOGU4Rc/8AApw8owCAAA4zgB0LFWIBb+oACATll0", "WgNBaA0FOpgAEA4BMKJcAAugBiWHqV", "FwOFwOEhIW4IAAugBh2IqV", "NyCQyCQoAAcFwA8EMCAYQUACugBhUnmU",
  "TBTBZBkDqYABA2ATaAA+gBiWjqV", "0JIDkgPwaAw4cLfAEA+gBiYtqV", "DQBADAegwHwAAOOYAUoDo1iAXACAAuIAA+gBiTll1", "BGagAArMJyi578AArO6GgYcOFqIAA+gBh4NqV",
  "Deg0Og0PDwAAHX4AiLQ+gBhWJm0", "XA4XA4ZhwHTB5IHtAIsBi2HqV", "NzDgOlSgAAHCUAPgwIBhEwAPtAIsBiUnmU", "IwMYO4HDMOA7MkD2g08Bi2IqV",
  "BuYcB0SkAADhSAHwYEAwi4AH2g08BiUnmU", "BYGx5wCAEFHY4HtBYQBi1mqV", "MLBhOA04DuwAB13ADQ4HtA5QBi2EkV", "BmHAdAAAFOEgAAcLwA6qwIBhHQALge0GgBiUnmV"]

private def bank202 : Array String := #[
  "aEAg0DQWLgAA5DgBJaVYgFwKgAKnj0NgABjTll0", "NgOwzYDjSgAApJh4PA4TgIp4QZAWChkYNqV", "4CwPQLAzgeB4AAA9TAHRFPCDIAQBj2CjV", "HwTgbE4H8GYAAOwIAaBFPCCoBQBj2EkV",
  "PDwGBYCwEpCRFDsINgABkXNoV", "CHohxpQAAUYTBwOBQiBFDsINgABj4NqV", "M9zoAAApoJAAA4egB1JWBAMJWABEU8INgABjUnmV", "bGdAABTh5fDw8VIV4VGhAMJaABU8INgABi4Jm0",
  "mCmClGFHP/AAKTCigABSXUwACEMA2BtU8IYEgBj2jqV", "CBYNMD0EwPhAAACkwNDGAAOxoARg3EU8IYEgBjyDkV", "IzUAAFZhOUXPfgAFZ2UYUc/8AApjCigABTFQEJBiVEU8IYEgBjYNqV", "JRhNz/wAChDCSgABQhlOEXP/AAKEIAABQh8PAAAAocCAAAUiBAAHcoAgAAFLgdaEAwmoAERTwmgABi6Jm1",
  "2UYTc/8AAowwkoAAUYZThFz/wACjCyiAgkLMKAAO5wByFaEAwm4AFTwmgABiUmm0", "BoAAEnQGwGCc/AAIPwCw5+AAQmgHwmgABh4qnz", "Br4LYDBAABCCAWAAAhPAImgABhYKnS", "BvBhOfgAEIYBxz8AAhRAOgABg3Knx",
  "G8GFFAuUwKAXqnQ", "BoAA7xAEAAcUwAgADlSAEAAdnQAuICrVIBcG4ACAXFlP", "G+YClUAqrALnwCrVIBcHIACATFlO", "YwB8wHngGrAaYHlEWGjgHY8QJ5CL52EwBm1mp1",
  "0jAOzDuYPIYNUD8QJ5CL52EwBmWIo0", "DUsA7DGBQR4A+LjDAQJ5CL52EwBlxijT", "DPO4DAYMYMwIxwyRxCCL52EwBm4mqV", "DdwNwEwMgYwgyRxCCL52EwBmWIo0",
  "bgMmAGyYAYAACeO4AwMebwGsQC4RQAFwxSxCCL52EwBmzll1", "DdwNwEwJWwgxSxCCL52EwBmXIo0", "CaegwYcYbFAQACkpgaOGCBCCL52EwBmYoqV", "b0HQLBKkuSGCBCCL52EwBl0Go0",
  "GrAcHKxcMCBCCL52EwBlZPoT", "NcFDIjBCCL52EwBk3roS", "B8HwOCQeBgQIY444jBfOwq0BmaRp1", "BvwfA4JB4GBAg444jBfOwq0BmYjp0"]

private def bank203 : Array String := #[
  "24LgMMgYwhywA0Bh2Ioz", "4B2wGDgGnQBsMWOBggAsBiXHqV", "bZgGnQBp0AdKgGDCZggAsBh4nnU", "EUBqYBuCmAZMB0UW4GIGaAABh1nqV",
  "NXAJgMmA1wBgaDFViAXC6AAmaAABhTll0", "G3BcBgy2EGaAABhXIoz", "EGAYmAagJgGxsbFRAABOXAx4aABiXGqV", "DVAFgDAAATRBYA6MGKQMx4aABh1nnU",
  "MMbgx0dHRUBAAKSIGNAABh1mqV", "1cANAMYA0A1RgaDFwFiAXDOAAmNAABhTll0", "HgHgWE0AAE2HimEAAmwxnQAAUlwoQAABh4op1", "B8HwOF4GE6YAACs0CAAToUywQQAABh5xqV",
  "dgdgLBtsAwTCAAT4RQNg9AQAABh6Rp1", "BvwfA4K3gYazCAATEHNAQAABhYmp1", "DbguAwAAATMEAABPQWLGUQAABg5oo0", "N0NBhRfFyQQAABg0Goz",
  "GnAMBwtjDgAYKny", "BqwSgwggAWEkR", "aYSZQAWqnw", "GlAUCLVIBcPYACAWllP",
  "BQD0BgUDAYIIMIHwwzC64oWBlaKo1", "N0BgUDAYIIMIHwwzC64oWBlZqo0", "DSgGA4BgolAwzC64oWBkVmpT", "GpwE4GTBYHAsQC4gwAEzC64oWBjzlly",
  "BtQMapb/IBxoChATBQEC64oWBi0FlR", "EwIUA4UA5gHAomBYDgxYgFxDgALh4OXXBABjzll1", "bkGQJAYDBZR4OXXBABjXqoU", "BLAcsB2DGqW/yAcmApAAAHiDYOAAAI4kLVIBcRYADoSXXBABjaFlV",
  "GywHYMapb/IByoCkAAAeYNg4AAAiQkLVIBcRoADoSXXBABjZFlU", "CQHSgHSgGMGZYQjg4C65oYBj4HnV", "WCjAOjAOwAAAKELGqW/yAcyArAAAHuDYaAACNCtUgFxIgALg4eXXBABjzFlV", "BqYCYGcBsMqwY4eXXBABjXuoU"]

private def bank204 : Array String := #[
  "sAcBhwHYAAAFKFjVLf5AOdAQAA+wbDUAAERBcFqkAuJUABMcBitkABjXFlV", "XBcBwAAAFEcAAAKMIAABThY1gxwSNkABi6PoV", "3Q0FDVKURcxwSNkABiXmoU", "BswR8A4MMZ4SNkABh5Ioz",
  "G2EiBRmIISNkABh0Doy", "2UFCxUtkABhWEkR", "DWNUt/kA6kB0NkABhWjnw", "HAcHGR0ggEGoopRmnADxkYMo1",
  "PAY8BmBwe0nAfCiitsUADxj4Lo1", "GmFYYB2YwGDAbeAemAaitsUADxjZmpU", "axWMByZgYYG5AatsUADxizmpT", "NMHD0NYDYtwNjsUADxhxijS",
  "DRguGMUADxhXqoR", "GGM5wwYDkDAwwOyA/MElAKDxjTmqV", "3PMOA7QzA62DWDMElAKDxixijU", "EH8GMGYUZxRgiBQADxi4LqV",
  "Bo8AqPAVxgiBQADxiZvoU", "CkyngAAUkkAAAApiSAAACLDRCGBQADxh6PoV", "BqpIBKSAAACNDRCGBQADxh5PoU", "bGAAEeEYAwJwYxQADxhZKoz",
  "BsYAAREEwGCoxQADxhVDoy", "DTFGgAAA8UBGgEoWqQC4vwAHxg3llR", "EFhdhAxGBkOeDiAABiZRp1", "DbDWCMDowPYLYwD4UEDiAABiaSp1",
  "NWAYLtYOAYDYEDiAABh5xpU", "BrgYXbgRjiAABhYmpT", "bMGQMTBhDiAABhWIoy", "B4OBhdbgDAYMB4YFiAABh5xpV",
  "b4KgYwTB1AAAHpgPQdG9Aa1SAXGaAA6FiAABh3llU", "a4GF1uAYHliAABhYmpT", "bMESzBhFiAABhXIoy", "HhYXX4SnIABKcMcCCAABiZGp1"]

private def bank205 : Array String := #[
  "DSwIAACSPBYEoyAASRCgMTB82yHADxk5Io0", "IwDyuCcAAQuBQ8BNQbOJmyHADxlZDp1", "sAwXWsExAAJEIMB6ooJmyHADxkZRp1", "G8bhMHUwfhbMBqqCYJmyHADxk6Sp1",
  "GuBhdbgSyEAAlQhgeCYJmyHADxkZxpU", "BtDF10SEAAlwjBoJmyHADxjYopT", "bYQiyLlgmyHADxiUGoy", "DZQUJChXADxhWEkR",
  "BLASwHoHTEZ4FgABh5wpV", "bLASwAIHTF4FgABhZvo0", "GYcBuGuB2gDAcgYGGB2AkoBQBiRijV", "pAAAURlgJYDaYlAFgABhZvo1",
  "brOBOBWVgABg4KpU", "bOBOBWVgABg3qoz", "GzBMD4YAAjw2FCAAIIgNgABg3toS", "hwDg4DgYDQsDDAwwNYPGA1aIligABjaGp1",
  "NhwDg4DgYDQsDDAwwNYPGA1aIligABjTDp0", "axOHYwHJmBwwGIligABiRijT", "aLACwFMVigABhYPoy", "EhCOAAEpAAAlIAAIyDxgGAAHgQDYbBiwHxAa1SAXH2AAuEAABhaFlV",
  "BshCOAAEkQAAJIgAAjYPGAYAAeDANhsGLAa1SAXH6AAuEAABhTFlU", "eBGwMJsGWGKCVgFABiZKqV", "BtwK2eGSEAABhYMpU", "DmAMAAApIAABTHUDjDmA4fAEAABh6QpV",
  "NOwDlOEfAACiMpwj4AAUIZjsDvAEAABhYqp1", "07APVlmOwOEAABg4KpU", "GiwAsBCOAAEhBpiEAABg4Poz", "0WAFgDFpiEAABg4voS",
  "C4GuBuHBBoRgckwbHIA8BQBhxijV", "aAABJEWAhHAACXgiwFMSgABg5vo0", "BLEWAhHAACQQIsBKcI+AAFJpi0AAABg5vo1", "GgAASIRYAAACQwIsArTEAZPoU"]

private def bank206 : Array String := #[
  "DQAAJMI4EI4AASKBHArLzAADxh3qoz", "2lHAOFHArLxg3qoS", "BYDFgN4OYPQcOMYOaDoUzAAWBiaSp1", "DRYDFgN4OYPQcOMYOoUzAAWBiZGp0",
  "mDmDAAAKTEEQHAoGGTgVwABuBi1CjV", "BMHMGAAAURcNQkDBM1JwK4DwWBi4CjV", "6A6BUFQAAAj8DowUKuBXAAWBiUFlV", "Dc89gsHCcCVXAAWBh5rpU",
  "NTT8OKKhXAAWBh1mpT", "34PgeC4MGAwcFiAXJOAA2Bgzlly", "Bg6DoAAARHAagAAD14BGCoFBapALkpAAVFgAABhZllV", "gCCw2DYNYcCFBYAABhaSp1",
  "N8PBwsKwEGCHBYAABhZqqV", "Brg4GCQJAQIZYAABg5Kp0", "GzBMGQMMYRYAABg2IpT", "F+AdgcCwawdwdxoGFgABh3mo1",
  "BpYCwTBMD4YAAimA/BQgACBUAmFgABhXtoU", "CsAzCwhEwAApPh+GcHPgbGh4AABhYPo1", "GlYBmFgr4fhnBz4Gx4AABg4voU", "GzBMEysYR4AABg3IpT",
  "BFgHOmAAAqoMlAG4ZQYYGx0cBxwGsGIHDgABh2qqV", "GhYBmBQYAAIugMcBgAB8UAmAAAEpBDgNapALk/AAXDgABhVllU", "PgOw1gOETAACkiwHHBxoDFgABh3oo1", "DSwFgmBV8MAARhAfgoQABBGATFgABhXtoU",
  "FYGYHwHCJgABSYRMAAKYvgfHWDGg8AABhYPo1", "NrAzA+A1SV8D46wY8AABg4voU", "PAzwMAABPhWBiY4wwEgAYBh4nnV", "BINIMAABMQdcMywhNAAAYBhYHnV",
  "E6YAACpQJQowHAwAACNYCAAH0wCMAAAEjgaQMwAQWABh3FlV", "DBjBgAAFCHVAQRLElAAWABhYCjV", "IwBiMAYAACbgiFYZmblYA0AOBhzjnV", "E6YAACqwKwowAAAjiAqjASgAASaB1apALlTAAbACgABhYFlV"]

private def bank207 : Array String := #[
  "TpgAAKtAtCmEIjAACs6AACOYDqAAH2wCYMoAAEngVqkAuVUABUcCHymAxABkzFlV", "DZgmCAAAT0EAABM4FhjBFcCHymAxABkZopU", "BthYXipC5iCHymAxABj0GpT", "2lBQqFQUFHymAxABjWEkS",
  "NGAYOwWwgAAg9AKmAxABiYNnx", "NMDDifgUxABhWqnw", "b4eGcCsbgAOKQB4aEAxNYAExABhWJmv", "4FwKNwA/BoPitwD4dQRYe4ABjaPp1",
  "KNDjWHD4FQDrQRYe4ABi5sqV", "DePCCoA6MioDwRYe4ABiXrp0", "a4BgYMFjDGqW/yAcYgDYe4ABh2qnz", "CgMCGExAAE5GCTKHLBwABh6Kp1",
  "GqAwIYTEAATRGCTHLBwABh1Dp0", "2YBQFLgZAONwB1KAoBgRapALlvAAbBwABhWllT", "0cBQYHARwABg2EkS", "NlLgZAOOwBiBwABg2DoR",
  "CYDwMPAmAw8OJDBEAgABi4wpV", "NOAsCLAODwsDBEAgABiYjp0", "Ep4AAFJsJgpgsHAw4cMMAgABiZRp1", "NVsJgpgsHAw4MMAgABh5xpU",
  "DRguDLgGDhwYMAgABhZQoz", "BphoJoGBFAgABg4Doy", "GATAGEwBhBQxkQw4+wLAsBi4PqV", "2QGQDGQDUBgjBhjVLf5AOSwB+wLAsBiWqn0",
  "DwGWANlgDFgMAAApLBQLVIBcwoAC4/wHAsBi2llV", "DgLgGLgGYDAMAAABRHVguHHuAAsBiaNn1", "bQNAY0BsGBhq4RHuAAsBh2on0", "G3BcGHA4WOAAsBhVijT",
  "eBngbhZmcBB6gEmABiaGp1", "GngbhZmcBB6gEmABiYmp0", "BwcNg2BhYLhgAAApKnqAaABiVnnV", "BtwXBhwKuEAAAmQnBnHqAaABh5ijU"]

private def bank208 : Array String := #[
  "boaCKFEyqCECKDYt4QBj3CjT", "BwkCQJoCEAAAnQ6CIoCKDYX4QBkZijV", "24LgokkAwJCKDYX4QBkTjnU", "CMBppvByE4JiWSEUFQF4QBk3IqV",
  "Ng2BhYJwAAATIVgY0AAAojZIRQXB4QBkaHnV", "Bvh4Y4VAAACbC4ZrIRQXB4QBjzmnU", "bcFwUNBSjA0GOKsQC5oQAERQXB4QBjTllz", "2OA4IoV4MAABGIFQXB4QBi4soS",
  "DZQUKQSYUXB4QBiWIoR", "NkAAA8cBwAAc3gCR4QBhUomQ", "VgGkC4GuBsUUWGLHWDdABjYqp1", "NSBcDXA6KJjLHWDdABi5ro0",
  "bOB0HQAABDGYLgcHWDdABiXFlT", "wsPDw+ChMww6QNABiaOp1", "DTCw8PD4KEww6QNABiXGp0", "bh8AfAKgJBq6QNABhzjnT",
  "3QuC4GgcMyQNABhWCjS", "N6DoLCYCKKNABgzllx", "bAHzgH7AbGwxGF+WCccaABjYOo1", "a1gGVAbcBmBgdAZwSWCccaABi5Nn0",
  "DRwJgAACDgjAw8HC1SAXN6AAiccaABiYFlT", "NUAbVAHNgRwHOAw+BgACc8KWCkFaABjWon1", "GZqA+AYAArOnBUHgkpYLwaABi2EkV", "DRwJgAAATxfAwABPEAAIaCMDDwcLVIBc4YADYLwaABiZllU",
  "DSgsCUAAIeCYZIELVIBc4oACLwaABh3llT", "NWA4Dg0NDwzjwaABhWCjS", "asCwTA4MMaABg1nnR", "Dh9AWBlgbhSIABGbgMdKwgWABjZrpV",
  "YboLAcBwPBGGRgiwgWABi2CjV", "BuhpBpBsMRhWAiwgWABiZOo0", "GnBnB0UUiAARIdCwgWABh4rpT", "DWgaCwGBwxYgFzpgAIgWABhTlly"]

private def bank209 : Array String := #[
  "D2AZQBMAYTAGMDoBYFngwOGAYBi3toV", "TA4CoBioB6MEwxqlv8gHT4A+LAGAYBiWqn1", "3TAPTAOwYMET4rAGAYBh4Gp0", "BsCCoAwqAPOcBgAAApPGngPAYBiWon1",
  "M1A1AfAMAAVnZDMS08AAYBh2EkV", "04JgmB8BgACmOoAAQyBGBMg8AAYBhVllU", "asCwHAcEkGhkYBg2CjT", "JgTATAdAdAAAAkIIAAQ6BmAAABOfKAAAgpiTFlV",
  "EwJgJgAAASMEAAIfAzAAAAmiYatUgFzygAPnA8AApiYFlV", "LBYFg0AACSggABAEBsAAAE8WFVqkAuecAB84AAAph3llV", "BtwagagLgLgJBxw4AAAphWEkU", "wzzrAcK4FaoAAOBiZLp1",
  "GzBMBUBlQGAABKwQAAgOAjAAAAnQ6oAAOBhzFlU", "KTGTAABSU0/CimQACJwOgoAAOBhaLp1", "DVU0/CimQACKQOgoAAOBhYrp0", "uBcG4G4BwDBHgMMapb/IB12ANlALAWBiWqn1",
  "BwJgmB8AwABWdAAAkMCAAEDwEYAAAE1BsIAAWBh0FlV", "DgTBMAAAEigQAAgiAjAAAAm4OgAAFMVqkAufcABs4CgABh4FlV", "UFhYaAABI4EAAIJgJgAAAnIKoAABQhWqQC5+QAG2gAABhXllV", "BugsCwHAcCQJAy4YugAABg2CjU",
  "DWgaAAAEagbAYNFooWIBc/oACATllz", "asCwTA4AAAjcC0KwwAACJICAYnnS", "GuDhYUZC5hYKAVHnR", "LYJg5gzgWBMeCMaFnQ0WApkYtqV",
  "BuLgeH4bDGwaFnQ0WApj1mo0", "asHh+G4AABCEBsMxapALoHAAVnQ0WApjTFlT", "WA+gTYPYMYGgmEdYK4NEggpkWqqV", "NUEwCMjsAAAhKAzBwxYK4NEggpjzFlU",
  "LBoBAQ2MyiAACePHh9grg0WApj3mqV", "GpAsAAACZCcBwOAAAI8Ktgrg0WApjRijU", "G2HYdFFjKrg0WApi5Loz", "bsGwMGDErg0WApi2HnS"]

private def bank210 : Array String := #[
  "Deg6CwKBQYWIBdCoACpgzllx", "BTBzBtAcGsBDwYrSwAsBiaRpV", "bTBzBtAsBDwYrSwAsBiYtpU", "Brg8G8HgAAQ1ATDQWqQC6GwAHSwAsBh1llT",
  "BMEwGgcgxkmeMkHHAsBjYOqV", "GjQGNAZwLAqAYMCBggHAsBiWHnU", "BgMGA2wERhjhzGSAAsBi2IqV", "MBgwG2A+gwABRHWGLjzGSAAsBi4IqV",
  "GBhgbwa+gwABTFXMiDGSAAsBiXoqV", "28C8BIHwGAAKEJKuBODhGSAAsBh2EkU", "BpwZwZgwxy2GwSAAsBhZGoz", "NUNQ2MzjwsBg1moy",
  "04DgcGhcsBg1ijR", "ngGMG8B7YBrwGMGWHDihuAAOBi5LqV", "bGBYGDFjChuAAOBiYOpU", "BMHAAABSXwGAAKSxkmSOAAOBh6OpV",
  "GzBwqxkmSOAAOBh3upU", "GiGh6GxmEeCOAAOBhVmoz", "BrgsCwMcMWOBg2HnS", "TBRwB0cAfQFAQmAAACPDI5IcNABizll1",
  "GzBcFwKW4yAcBQAgABAuAZgMEwAAAJIrVIBdHoAC5IcNABiYFlU", "LDQ0AAACkvgMAAUlS3GQDgOAEAAIGQDYMLAAABLFapALo/AAXBANABh6FlV", "DbDQ0FVLcZAOBIAQAAgbANgwsAAAEiFapALpBAAXBANABh3llU", "NRARAfAfAMHBBANABhWEkT",
  "jAwYDKBLANLANizhRY6wWABi2qp1", "b4HgZ4Gxlx8FY6wWABiYmpU", "Bo4CwawYAAQRgEYAAAJCC6wWABh3FlT", "YsIywAATkAABOfg+DQcAAAR8FYgF0lgALhijAWABizll1",
  "GtgbYGYMQAACaNh2BOSDAWABiZmo1", "BrwbwbGUZYAAJ48fBSDAWABh4mpU", "NeDeDYyJePgjAWABhZGoz", "4YYmD0E40KgQcMCBbAWBjXqqV"]

private def bank211 : Array String := #[
  "N3AXAXAOAYI0BhjVLf5AODoAdKVahxgWBkWqn0", "HQNA0EH0jAAFUX0hAAFUTB9BgACk2Ea0pV6BgWBkVHqV", "BswHAcD4DAAFEVQAAgzAIwUAAASCB0pV6BgWBj0FlU", "DgkJC7MGNUunkA4RgBUuhkA4RgB39KVehYCARlVDqV",
  "FFChqGYRBkFm60pV6FgYBkZqqV", "DZgOA4MQMQAAAg5AIwagAASOB0pV6FgYBj1llU", "COAaOAbQHBoAAAFJOAAAEagViAXTCAA60pVuUeABkTll1", "2YDgOAAABMwQAAg9AIwKsoAAElgVqkAumMAB0pVuUeABj4FlU",
  "sFBQAAAKS+AwABSQAAE1BAACD8AmAAABTEAAApQgAASaBWqQC6ZQAHSlXoeABjaFlV", "DbBQUFQAAE3BAACEEAmBLygAASeBWqQC6ZwAHSlXoeABjXllU", "GuDgsCwJBIrBBwqlXoeABi2HnT", "BpwHBjgAACNYCAACPwMwuAAAiuA3oeABh4ijS",
  "GqCglFoKCCoyC+ABg1CjR", "YHBnBsVhjiNBHAABi5OqV", "BYBYGrBmMSgYyNBHAABi5yqV", "BpwHAq4ImSNBHAABiZGqV",
  "NwuALgCgipciZARIdBHAABh4jpU", "IMDCgYGBwXBKBqLGHAABi2qn1", "eGlgRYCZYSLGHAABiZPqV", "2rguBjLGHAABh4spU",
  "CYEwJpjgXBMCwDBixALp9AAZHvHAABiTll1", "PBsGwTgDAAAAURnA04AAACjDI8HAABh6RpV", "2Q8PCoDDWoFCl8HAABhYqpU", "NHAHAUFAhHAABg2EkT",
  "asCwKXEyAcTQAxIABGQXAABg2Doy", "GGbQMKCgWB0AAAiHAJwdznmKCAABixijV", "BvwfAMDgcDHHmKCAABiZKp0", "DQ0KgSoAAACkygIKMKCAABiZRp1",
  "BqowVBUEoAAAQzgGUAoFqkAuo0ABMKCAABh5FlU", "BMEwHgYeBKeAABSTDw4UFwCAABiZRp1", "E6YAACs2FhMFMDgYcKfICAABiZyqV", "VsLCYKYNcDDhSQCAABh6Sp1"]

private def bank212 : Array String := #[
  "0YBguDLgJeHBiQCAABhZxpU", "BpgYaCaBFGCAABg4qpT", "1ESBhiJAAItAkCAABg2Ioy", "UgbHhyFQeHEHUEoceNCrFaABjYqpV",
  "CcAbOAboBwDBpwDA6BQ0GsQC6nQAHxoVYYABizll1", "hgGqgHaUDFieNAgYABiWon1", "Njg85DZgNJsDbAxg9AgYABh0Gp0", "GnBooKAwdAAAIowCYZhwgYABhRijT",
  "SB0LgYcBwOAAAIpQDWBCQAsBiVijV", "2XgNeA3zMAATRnAABLhy4kBCQAsBh3Ip0", "fgOcDwM8DzLgQQcEmABi0GqV", "DUQNcDDgOBwAABFWAVwIQcEmABiXCjU",
  "OFDYEsCwWAAAIggLAAABSRBBwaABiVnnV", "1oEUFBWgAAEV4BJWgiBBwaABh5ijU", "MXBnmsFQEAApKbYIKAABiZLqV", "GboJpuFFQEAAojYIKAABh1mqV",
  "0YHQLguDXQGB0CjlWIBdWoACIKAABhTll0", "DQAAJeC+BgACagqKoKCEKAABg2EkT", "FwKgKgAAAJz0HQAABATAGYPDj9ADdABiXFlV", "EhcFwUBgBgaAAAIngO/YANABhzjnV",
  "GpAkCaGgIAAAi9ANCJYANABhVijU", "DjQ0EUFAQoAABF+AbE9oAWABhxijV", "bsGwMLAsFgAACKoCwQroAWABhVHnU", "OBWAZWAag1gGYTGMapcPIByLAD5gHEmABi2qoV",
  "4AAACfDr4BgACsgABAfAE9HRUuVkyArWA/BYLVIBdYoAD4iQEmABi5FlV", "KCU2AABWdAAATEFUAAIEIAmGBBwtUgF1jgAP2AEmABiXllV", "G3BcGHAcDgAACMkA+GWAEmABh3CjU", "DhoaCKCgAAAUmgAAEZYBEEI9YAaABh1ijV",
  "bsGwMLAsFgAACMICwrYAaABhVnnU", "WFwXBhwHA4AAAjPAKZ5QAGABh3CjV", "2DYGFgWCwAABGUBAAAKIgAAFBBY0AAAooPpAAABhaHnV", "DfDwxwcOAAARnAdTFxxZAAABgzmnU"]

private def bank213 : Array String := #[
  "BtHAcHigAAS6BiQACNIDgAAEkQGyRuaWNQBkZMoz", "BtKCh8LEgAEawFEwWRuaWNQBj2Koy", "DbQUAAPeQBzAAByhADZApuaWNQBjUomR", "DfAAAPewB8DUBWNwAHKMAPDQgGPlAA6WNQBiXpmw",
  "0QfQFEGNwAHKUAJDQgGPnAA2NQBh1Jmv", "Lsw3CoRMwzSwAWBiaPoV", "Nu3CoRMwzSwAWBiYvoU", "DewGwHCwjgLgPSwAWBh5Loz",
  "34Hgo4lCwAWBhVmoy", "DXgGCcDDA4FiAXXOAA2Bgzllx", "dA0FYdYciNgZClhqAABiaPoV", "BvQNBWHWHIhClhqAABiXmoU",
  "GuGguB5VwHlhqAABh4rpT", "BugMFjClxMgHLcAJqAABhWKoy", "HhQXAabhlLgHigRlqAABi4tpV", "NuBaA5wsytAPgRlqAABiYvoU",
  "GjAMBhsawAHyDAAAjwpgdBlqAABh3kkT", "4GOBgAAJyxEEYYzx2gABi3uoV", "NGAYDDMGNYAD9BgAARMEigzx2gABiXkkU", "GAYFMAzASA2NYAD/BgAARUGgwzxzQABi3kkV",
  "LguAAABMhAAAKIzhZm8GGeKAABiaPoV", "G6GgAAAmw61EiEGeKAABh3moU", "NpTgGAAACRg2MceKAABhZKoz", "GqBgosmEKAABg4Koy",
  "GqBQFB4qLVIBdgoACAWFlR", "JgJgTAsGsGwUDgtUgF2DgAKjg1g4Fjxj2FlV", "G3BcAwFgTlgACKNxYWDg1g4FjxjZopU", "N0NAwODIjg1g4Fjxi0GpT",
  "OA4DDGCMGOHBhpBHAsBj3qoV", "aYGCoHoMZPBhhpBHAsBjXto0", "UFBjY4UMAAKSYTGESGGsHAsBjWKqV", "DRgGCETAACiKrBQOC1SAXYmAAmGsHAsBi2FlU"]

private def bank214 : Array String := #[
  "GmBgAACIg3AxrAAfkCAAH5Azg4MogsBhZEkT", "GsMAAAiYOgxrAAfsCAAH7A1FAgsBhSDkS", "BBgbhIwByMAewMWQarHgADxiVnnV", "DUwJgnA5wNjwWBapALsbAAbHgADxh2FlU",
  "DoG6BgAAFJPgM+A2JAAAJYoQpYAADxh3CjV", "bcFwDBME5YAAjYNwwrYAADxhZopU", "3Q0DCwyIzxg0GpT", "1YFgAABHwWNYADxwEAAPHATDxgyDkS",
  "odYWBgmMcZuHADQChiWopV", "C4DlC0C0BYGJw1woAAChh1nnV", "GsDgY4G8GYSYQoAAChhWKp0", "aMDwbwbA4BgtUgF2VgAKhg2FlT",
  "aQDaQDYSAwWDuMAACTg5gAAJyQICgABhaCjV", "1pANpANhIDBYO4wAAJSCAAAmiQICgABhVCjU", "HAcBhmGMEYMKXQyAc+QAnIYAGABiWKqV", "BUgdIGNADQCwMSacjgAABh1nnV",
  "DgOCFDAACmIwbYxxsjgAABh4qqV", "UFDYUMAAKEJgrJhEjgAABhYKqV", "0YBghEwAAowsrHhwtUgF2cgALgAABg2FlU", "NMDAAAEbgTgY1gAPfAQAA98BvARQAAJSCAZEkT",
  "BrDAAAI5AqDGsAB8ICAAHwgMIWKATEkS", "GNQsLAwLA1DzEYxCFMQAgWBj0DqV", "GqBwGBgAACPQJQAAB8oDRoCFMQAgWBjVEkU", "HBJgHJgGYYwJMWAvEUxAaABj5Kp1",
  "NwwYYAABEEBcNjWAA+kBAAD6QGVo/EUxAaABjTEkU", "YpAAAUmLAOLANjMJM4UIUxAaABjWKqV", "GqsbGUBQEqLVIBdpIACIUxAaABi2FlU", "sAsBIFgWAAAERwFjWAA+8BAAD7wEwUEKoDQDxjSDkV",
  "lA4OAODgD2BQ7BGO4GFDaVQAgWBj5GqV", "BOmAAArOnAYGAAAIlgJQAAB+YDQqoIVQAgWBjVEkV", "BLAcsBnAYGAAAImgLGsAB+oCAAH6gOkKCFUApmABj3EkV", "KOj0NBYGIAACTgsaoIVQCuABjUHnV"]

private def bank215 : Array String := #[
  "cBgYAAAiiA6xrAAfyAgAB/IDqjKoY5SHSmATABl5kkV", "BOmAAArOqDDAAAIpgKrGsAB/YCAAH9gMS0qjpSHSmATABlTEkV", "BuwbAsDg4UhAAJaCIrpSHSmATABk5rpU", "Bvh4OFFFIQACXgyHSmATABj1mpT",
  "a4ODQBC0UYOCrEAu10ABHSmATABjTlly", "GjAMDYLYXCmATABiYNnx", "0wMOIgTABhWonw", "G8KDGsAB4cAsbgAOlYAcaEAyNoAETABhWJmv",
  "BsDQwDVQDswkYSwfgDQChi5Oo1", "GkYBuFYGhgGoJmMHogDQChi0Gp0", "bcCVAsDGsAB40AgAB40AzAgDQChhzEkT", "MAzg7MJHDYRRIAGABh5Oo1",
  "BuwTDCOEAGABh1mp0", "MA9gSzCocFAwKDsCEAGABiZjqV", "BsFMDDDAAABRGw3QEAGABh6Gp1", "N8KwzM14EAGABhUGp0",
  "DVgw4KwylEAGABhXCjT", "bIWxJiGABg3Ioy", "CKAasBqwHBgZkBuGsGlmiQ8AApiUGqV", "0yAzIDRYNwY1gAPPgEAAPPgGyiQ8AAph5kkU",
  "TgXYAABSWNwYRapALt9AAdDxIAApiWFlV", "0YKwKwAwFYgyzxIAAph3soU", "DBhFgHFgGAAAUkYDDQuNDQsAApiWqn1", "DBWBWAAAAURDADAAAAKEO5ZoSAAAph6MoV",
  "GmFwXBqMAwMqSSAAAphWIoU", "GrAsGHBWGSAAAphRijT", "Ck5AAJGDKcgAEjBmIABIwaYHTkAAkYLDhYJA4cDwChiTmp0", "BsGwJY8BmF4IYWHSAAChiZjqV",
  "8BjwHTAYMMOFhoAABREwSAAChh6Gp1", "BpIGSB1gxmUcayAAChhUGp0", "CUBpQG+A+BMFnClwMgHVkAMiQ04ABiWKoV", "TA0wO7MDDUggkOA4ABh2IoV"]

private def bank216 : Array String := #[
  "HAcCoCoAwGFFQobxDaRA4sBlYNn1", "JCQtAtA0YLGFLgZAOr4AVDeIVBA4sBk2KoV", "BwBwJgmDdSgKDhFqkAu5kABUN4hcA4sBkWFlV", "BqwLBhwAAASKBrA4MpQAAE1BN4hcA4sBj5ijU",
  "DXBwRQAAAkcDcKCOL4hcA4sBjUCjT", "DWFgnBjhIXBcA4sBiYnnS", "G44VGEI4sBhTmnR", "cGgB4BpBxwwHwxrAAfHAIAAfHANRKByKoAaABiSDkV",
  "G3AsBgYXwKoAaABh4up0", "BoAAAFJcHxKAAKSwxBAoAaABhaOp1", "G6CrgwxBAoAaABhXup0", "BqwMLA4TwaABg1nnT",
  "ODUB1BtQHwwxTjqAAyQBi5oqV", "bsDGwOFYRBYOoANABh5Op0", "B4AAAFJVgOVgNjMMM4PLkANABiVGpV", "CiOwMbA4Vhth4oANABh6Op1",
  "G6+GeFFxwoANABhXIp0", "DkDkBIEoDmCsOFLgZAOv4AVNA04ABiWKoV", "HQdAoJgZgYalQpYA4ABh2IoV", "GoGoBQRBjAMFBYEoKGBKgABiYNn1",
  "CACBIPiKAAKzowRgwpcDIB2FACpoCgABh2KoV", "JgmA8B8RQABXHdWCgOBapALu/AAVDAAABhWFlV", "04FgYWBwgAAE3BMHgpTAAABg5nnU", "aoOGOFFIrEgATjnT",
  "GnBhwTwIAVijS", "wa4A5rgDvA0y4YzGkOJcFChkaIp1", "0wa4A5rgDvA0y4YzGkOJcFChkUDp0", "aMDeAeN4BnAxrAAfvAIAAfvAPwGkOJcFChjzEkT",
  "MIwOMDIwDGCmBhjVLf5AOyoAVGGcEpcFChk2qn1", "GtcAbXAGobeAeHAxrAAfzAIAAfzAPwGGcEpcFChkTEkU", "mDmDTA0wMwfQoAApNYZxIwwgJcFChkWKqV", "Br4lAAFEQAAEyFVgcAwWqQC70wAEwwgJcFChj2FlU"]

private def bank217 : Array String := #[
  "DZwOcDGAYGVwy+DwDQChh5MoT", "Dag6gzAwoSCDQChhWKoS", "CPADKIAxoDaDhgMwMI8Ayg4IHCrAGABiWKoV", "DbsgOyeAOTANQY1gAP/gEAAP/gG3gMAACSKrAGABhyDkU",
  "GzDDFh8CrAGABh4mpT", "HAxwNQIwDMDBOA0ugEBwGGABiWKoV", "mCYFgZA2QMYIwYUuBkA7UgBECQIGABiWKoV", "uC4BwHxFAAFUdVY+CwWqQC74wAEQLAGABh2FlV",
  "0AABMhnxUAATIWGGLD4LAGABhZmpU", "NZbMzgILAGABhXmpT", "BpwYcEeBhimABg3CjS", "BdghAfDDEoYo5gQOAChjXup1",
  "G2FFQxmCHDDmJAAChiUGpU", "USFAYGEBgYageQhqiY8AABi2KoV", "CgoPiKAAKzxrDFmuY8AABiXIp1", "BqwHBhwAAASYY8AAACTwOa8OY8AABh5CjU",
  "GuCwMLBxIAABKh8AABg1nnT", "BqgihyyQTCoQAUCjS", "cCgYY0Y7gAACVQKIoTYD9ABi0CjV", "GlgNBNBII4TYD9ABiTjnU",
  "BGYGHhh1hiwSJsApmABjXCjV", "NMDgPwDTPwDY1gAPIwBAADyMASCJsApmABi3EkU", "BYEzAw8MOsMUJsAogApjRijV", "cGGNGMAAAojcAAAS+BRw1QmwCuABi5ijV",
  "GhAsDCwOEAABLhY1mwCuABiUHnU", "D4OPg8LigIABSaNd6bAaABjXHqV", "CG4CGwxUe4p6bAaABi5uqV", "BqwLA4TGqCL6bAaABiZnnU",
  "BYDIDMAYDysMyDFQmwEmABjXCjV", "C6QAAFEXxFAAFZvaJMRQmwEmABi3IqV", "pisDCwOEAABKwWAAAClDoAABRwVCbAaABiaHnV", "BpK4Y4UQAAEtBzlkWbAaABhzmnU"]

private def bank218 : Array String := #[
  "NWBYHBwpCAAS8EgwAABg4LpT", "oWHhnhRYRIBANABh3IqV", "0sBoJoJBOBANABhTjnU", "FvA4WLBmGLILAGABiYuqV",
  "BeyFEjhsJILAGABh3uqV", "1oJoGGLC4LAGABhTmnU", "BhoPhoNhiTFJJ8AABiXIqV", "BqwMLA4TFDKY8AABhZnnU",
  "CgIABSfg4+DwuKAgAFMdsHAOABiXHqV", "BhSAAAojQ4UMMW5IHAOABh3IqV", "BTFYGFgcIAACUwLGgAAFGEAAAoIMg8AABhaHnV", "BpK4Y4UQAAEqgcpTF8AABg0HnU",
  "JAkAAABSTgw4I8DLAAAAphRijV", "EZGAAAURODDgjwMWCQABmABh3CjV", "WFg0E0GYAABLYHjdAAGABhTmnV", "BQhODDg2PAxoNdBgAABhZijV",
  "E6YAACs6AAAUYVBFBWSAAACWIChKIAAABg0CjV", "GrAAAAmMCsDg4UhAAJAgNKAZrpU", "a4FCuFFFIQACQYCAVmpT", "NaChoBQUAAETYBozcFWIBeHYACATlly",
  "NcAAA+2AToFY1gAPYQBY3AAcAoAONCAZUcACAXpmx", "1QAAD7oBAAD2MAQABwDgAkMCAZUkACAVJmQ", "DSL4FY1gAPZQBY3AAcBIAKNCAZUsACAVpmv", "BMBMCwsLQYPwWw2YdAGQBl5upV",
  "DVgWDjizwWw2YdAGQBlYoqV", "Dfg+CwRYOFsNmHQBcQBlXHo0", "DWwGwOOLFsNmHQBcQBlXIpT", "b8HwWCLBwNmHQBcQBkYnnS",
  "WChgDoYAzDMDHAmKKXOZAPoXPVdhlQ6PBcQBnaKp1", "DXCjAOjANgoLOPVdhlQ6PBcQBm2qp0", "BowbB7BsawAHiDRdhlQ6PBcQBl3FlT", "dAMdAPYBg0BwOg4NVsMqHQBcQBl6Sp1"]

private def bank219 : Array String := #[
  "GjoBjoB7AMGgOB0WaCAABh5Dp0", "G9gdgGBhMaCAABhYupT", "BOAABOfg+BhinAABLhwQCAABhaOp1", "bOAABNH4PgYYpwAASEEQCAABhXGp0",
  "G6rAsBhlL4McCAABg4nnT", "BwcPg+BjoCgsdoAWABh1DqV", "bMHoHoDGsAB4QPhRoAWABhXFlU", "BGA6MA4ywAATxAAATxmBjWAA+HAEAAPhwBcDDJyTQkAOBi4EkV",
  "CYHTAcZYAAJkIAACZDtgxrAAfEgCAAHxIA0MJOSOAAOBiXkkV", "BdAd0BtgDBRqGFAaOSWAAYBiYjp1", "BwuCYJgAAAKELGsAB6QO+Cq1SAXjSAAuSSCgABiYFlV", "CjQsLDQAACjCxrAAesCqIarVIBeNYAC5J4AABh3llV",
  "BvYHYBgYUZYAAJiCxJ4AABhYupU", "lTAAApPwfAwxUgAAkUDnpAAABhXIqV", "GyngAAURVWBYDDBF8GOJAAABg4nnU", "N+D4GGJxQAAJJA4AZOoz",
  "GhAEGZLCoAXIoy", "Brg4MIIYQAVHnR", "24DBjWAA/IFjWAA+dAFjcABwggAtCAZYMACAXpmw", "EwYYGodjBiGXgYwaYG4SCK8RBMwsgQBmXto1",
  "BrA8BsYWAZhzBFYHCK8RBMwsgQBl1mpU", "aOBawGEwpcDIBwjgAq8RBMwsgQBlWKoT", "KwDg8NcAwAAATk0CcLLUrxEFwsgQBmZsoV", "BwL1YDCZAACaMxRS5zIB4YC4UrxEFwsgQBl6Kp1",
  "BpQW4MTIAATxsIUrxEFwsgQBlYKp0", "Bo4FwErGsAB44DxQrxEFwsgQBk3FlT", "GggIwoOAAAQEGYhEFwsgQBj0CjS", "0IGDCIFwsgQBi2onx",
  "Ng7GDYxMAzAAAEZY1gAPNARYDWDWqQC8jQAEwoUFQXgQBkTFlV", "Gl0AZLAG2AoMMIoUFQXgQBj2on0", "NMLwFgY1gAPtQBAAD7UAWIgwUFQXgQBjXkkT", "GGJwBmDwKcAdHMQABOaMykUKC48WChkUGp1"]

private def bank220 : Array String := #[
  "NMBg7BcDXAwAARYWNYAD1QFYNhapALyVAAVFgAChh1llU", "DsD7A0wCwGNUt/kA4XwAVFDgkABiWjn1", "tgDLYA0gAAATIbVFAngABiYNn1", "XgGXgHR6wYAAAJsMqooEAABh2qn1",
  "BpheAsAAACdCMDGsAB+CAIAAfggCxEpgoEAABhZkkU", "NYyBw5TBjWAA/DAEAAPwwByYEAABgzEkT", "DWDCiCYEAABg4Ooy", "DANYKQAHADGAAAPxwBYXgMwUGKCAABiYkkV",
  "BrICEMAYwSQAAkjMRUuUyAfKAmKCAABh4qpU", "BowBoBmGxrAAfOA6FC1SAXlOAAqCAABhZFlT", "dAAAAnJgzgGxgAAj4LGsAB9ICqB50C1SAXlSAA2NCAABh6FlV", "b0AAACaJgzgGxgAAiECxrAAfWA50C1SAXlWAA2NCAABh1llU",
  "CDAODANgAACVCVAZgxUKSDQAYBiWIoV", "BuBuAAAAmQjAYYAAIlAsawAH3gPFaAa1SAXleAAqSCygABiYFlV", "6DoAAAE2Ew1jAABE4FjWAA/EBVIWqQC8sQAFSQCAABhzFlV", "2tiSAAEjBgAAE6HCXiQCAABhZxpU",
  "bXkkAAJKDcqECAABg4mpT", "BSB2B2A2AoMMIZQAYABh2on1", "1YFgAAATRyBjWAA/dAEAAP3QBYiDBQAYABhXkkU", "MQOwOwAAAJWDsBQMMIZwAgABh2IoV",
  "DVgWAAABMhVGBjWAA/hAEAAP4QBiDBwAgABhYEkU", "EaYAAJsNIAAJeDQIAApjQQAApOQhZpAAABh3IqV", "BAEGSAhtAgAChDQQAAoiiRpAAABhUGqV", "DXBwAAAT4dWUwY1gAP5wBAAD+cAcmJAAABgzEkU",
  "DQAAJFAsGEIswAZOoz", "acLjFYAXIoy", "GsLBnwvCYAWnnR", "4KHh4MMVkjVEEQzC2ABlXIpV",
  "NHA2DYDCYUuBkA4lQAdUQVDC2ABkWKoU", "KDwhSIAAVR8GNCggABSbNNUQRHC2ABk1DqV", "0cCYHQFXQGNYADyIB4o1RBkC2ABj3FlU", "GuCgihIcAABBsBmJRBkC2ABjUCjT"]

private def bank221 : Array String := #[
  "BqwMLAAACNDwQdS3TIB5UA2ABg1HnS", "MdgbgGxm4BgAASljWAA8uASCgYWqQC81wAFzwDQChiaFlV", "ax2BuAbGAABJFjWAA8yASCgYWqQC82QAFzwDQChiXllU", "MMw5gyDyDAAAlixrAAebAI4BgtUgF5tgAKigBDQChi4FlV",
  "MMw5g0AACRCxrAAedAPA4BgtUgF5ugAKigEDQChi4llV", "GNjsNVAAAkwsawAHnwCQUDC1SAXm+AAqOADQChiXllV", "Br4BK+AwMGGGOADQChh5upU", "NiCIMMEYTQChhYOpT",
  "MZAJAegJAZgxrAAeCQAgAB4JADRAAAJyxoeAGABh5kkV", "GvgPgOAwZEBhn+AGABh4OpU", "DgxmCuAauAYAAElBY1gAPUgFHDhapALzpAAdHvAGABiYFlV", "HwAAACiL4DgMGaYZo8AGABh6OpV",
  "NiDWIKDBGE8AGABhXIpU", "DVgODDgsAAAhuApSmABg3CjT", "Og6B4CQHgGAQSoIABLQdWAAAgpiVGqV", "1MBMAEBQBAAAAl4LGsAB7MA8MWAAAgphzFlU",
  "DAOBjgbYDQBgUXsAAi0Cwxqlv8gHF6ACrQNCAApi2qn1", "BOAmAmA+IoAArOgAASGBY1gAPbgFgAAAoitUgF57gAKtA8AApiYFlV", "TgJgJgaAABIoFjWAA9yAXBgAAApitUgF58gAKtDwAApiYllV", "qBYFg1UAACRwLGsAB7sA0YAAAUIVqkAvPsABVoAAAph3llV",
  "1YFgODDgsAAAgFALLoAAAphRijU", "NA0BICwEgMZEAgSvAALOBiTDqV", "sCoCoAwGDg0DgowHPAOBi3soV", "BuBuA2BowUXsAAjsDjGqW/yAcZYAKrAPAOBiWqn1",
  "4EwTA+IoAArKhoAAEogWNYAD4oB14VYAAOBhzFlV", "DVgWA4MOAAABOQbAAAIDwCjLYAAOBhVCjU", "E6RAAJ2DQIABOwXCYHB1IgAE7BoQACIIDlBAAJVApAMiQDwChizmqV", "IAgosKGMxONVoAAChh0GqV",
  "BYFgODDgAAAT8GwAACBUA4AAAUx0AAAoIKjAAABhaCjV", "Brg4KCKAAACYQPAAAQLgFCUxTAAABg0CjU", "DVgYWAAAESQHAAAJdA8DC4AZHnT", "GuGOAAAIlgKfCkIATmnS"]

private def bank222 : Array String := #[
  "00FYY1gAPqgFjWAA8cgBY3AAcboAONCAZh8ACNhEZKwBj3pmx", "bIAAB47ACAAON8AE+BREZKwBi1pmQ", "DcY1gAPsgFjWAA8egBY3AAccIAKNCAZiMADKwBhXJmv", "XAfAYfAJx4SGaBwABiYwpV",
  "BtFEiAbFZ4GaBwABh4mp0", "afAYfAJx4aBwABhZPoz", "DMCMCcAcBjWAA8hAADyGYDgxYgF6QgALhg0EFABizll1", "uAAABNE+Aw+A3jwxwQBwABh5vo1",
  "3QAAATxRAREAgQQQBwABhYKpU", "0lRAREAgQRwABg3qoz", "1jVLh5AOPEAEhwABg2joS", "GQVAgwBgTGGHDygABiXqo1",
  "DY4CDg4cLCHDygABh5wpU", "BqUAeAxrAAe4IAAe4KwPBwsQC9LwAHygABhTllz", "DOmERgOUA7QNxiTigABi4nnV", "NzA0wGNYAD7BAAD7BSgCMhYgF6ZgAJiTigABiTll0",
  "BTAGMHwXB1QBmCJwHKAZhiRygABi4ijV", "BcFAAAFEc8AAAEyHjcMMCCgABiaPo1", "N0K1QQAAATYSEMCCgABh3mo0", "BoYCDBeDGCCgABhYKpT",
  "wTgAATmaAACfCYDBaGIoCgABhaKp1", "BowTgAATRmgAAmIJgMFoYoCgABhVDp0", "bqYqlvMgHISACdAMawAHgIAnQFGgtUgF6ggAKgABg4FlT", "C4KY3AUGNYADzOAEAAPM4ASMtYAAWBh1EkV",
  "NSgEoB4Og8GNYAD2gQAA9oGw4WIBeooADYAAWBhTll0", "GUxuAxrAAeawAgAB5rADZAcrsAA8BiVkkV", "DXwAAAEyFS3mQDkRAB+AAAPCQBsPBapAL1JAAbsAA8Bh5llU", "FJlPAAApMQAAAJsKlvMgHImACEDGsAB4WAIAAeFgDwILVIBepYAC4AA8BhaFlV",
  "BqsQAAAJ0KlvMgHIqACEDGsAB4aAIAAeGgDwILVIBepoAC4AA8BhZFlU", "F4DRgEYAoNgYYuFeABgYBiUHnV", "EwJQCUBkHQTAxrAAfkCAAH5A7ILEAvVEABV4AOABhzll1", "bTG4DGsAB53ACAAHncAPKR4AOABhXEkU"]

private def bank223 : Array String := #[
  "CwNAzQNaAwAAE1BUt5kA5HQAXg2NYADxUAQAA8VAEAAAoIPC1SAXqqAAmLwDTAChjVllV", "TBMBhUDDFAQACiOurwDTAChjWIqV", "WFgYTDhuZQEAApiqrwDTAChi3IqV", "CmNwAAAChCxrAAefwAgAB5/ACAAAU4QAACjg7ivANkABiaEkV",
  "NrOgZWNYAD0CAEAAPQIARFkVPANkABhzEkU", "aGAMAweKsGQAAErgdkABhZNoT", "0YDAwcEshdkABhWqoS", "NUt5kA5KwASNkABhWDnx",
  "BoeHghhF+BkGDygABh6QpV", "G6Hh4IYREGDygABh4GpU", "DZgk4zygABhXqoz", "BRIGGweLB0pYYYAARi6Sp1",
  "bRIGGweUpYYYAARi5Hp0", "OCQUDDJMMEBigABiYwqV", "bkCswTAIZRQABHhEBigABh3so0", "BrhkCEZPgxvsACbCRbgZBigABhYwpT",
  "FDgYUVB5ThngYAARi4np1", "C4NWDAAATR8AAAE+HiVgPhwwCgABh5vo1", "N0HDjJ8GN9gATxEIyfBjfYAExBIlwMgwCgABhYwpU", "a4ZKIGKRLgZCgABg5Poz",
  "aMEQw+DG7AAjYKgABg2qoS", "NBQMKcDzNDUM1AgADxh6Ip1", "DdBQMKcDzNDUFAgADxh0Gp0", "BMEwXB4HBYMawAH1gIAAfWAqDCxAL2DAAVFFgAApiTll1",
  "BkHkGnAbCLByOHbkB6ooEAABh4ijV", "BtTBYWxrAAeqwAgAB6rADbAYHqoEAABhZkkU", "Nqw4tjWAA9WgBAAD1aAG8GDEAABgyDkT", "0YBgIyfBjdgARSBEAABg4toS",
  "UNAAACUuHQqB8EWCMKAgABiXmo1", "2YxIGNYAD1mAHQIoMKAgABh4EkU", "BsoAAJYjBJAACSgxDGKAgABhYKpT", "ocGKIAASIcFA6MUMAgABiYrqV"]

private def bank224 : Array String := #[
  "BtwAAASYRQNBQNoKKA+DEMAgABiZPo0", "SngAAUmk6AACk2HYc4AAE8c7AzBSQAgABh5Qp1", "DhtJ0AAFERg4YNwMNGA8UNQAgABiaSp1", "N1lAABIQTDjDAAATYcxMD4NQAgABh5wpU",
  "BsoAAJGCxzHSoiwZAgABg4wpT", "LguA4BgmGDgaDvQAADxh3IqV", "DQ0FAwtzCFDQAADxhUGqV", "DVgWCAAATxMGNYAD2OAEAAPY4AfDxgyDkU",
  "B4FQVAUBwZcFhDgIAAJChh0CjV", "G2HYbYGAABJYG8AAAPZwBMDBapAL2nAAZChhXllU", "NBtBvgAAASaBvAAAD2kATB4FqkAvakABfQAA8Bh3llV", "CwsDCYo1DDIPQAA8BhXIqV",
  "NpgAABMQcY1gAPaIAQAA9ogB18Bg1kkU", "WFgYTBwYQYYLQGoABgYBh2oqV", "MB0YB0YBgAASqBGAAAPcQBGDfA1qkAvbEABUDwOABh3llV", "YLguDTgGBjWAA82AQAA82AVZBYgF7ZgAKgAOABhTll1",
  "G0wAAAnIOMawAHtkAIAAe2QAsEOABg3EkU", "EwTAYDgbFAQACko7gAAChh2IqV", "UQAAk8DClAACegjgbFEAAJdA0BAAKIpLgAAChh2oqV", "FhYGEwUHquGFAQACmLgAAChhUGqV",
  "pgAABMIHAAAChCxrAAe4QAgAB7hACAAAUEFjQAAClg6AAABg6EkV", "BtYAAAmMCjKxrAAe4wAgAB7jACYuaKATEkU", "GgAASuBGAYAAAJCgJQuT4MbsACL4CAZNoT", "BuQpgYDgqT4MbsACMICAWooS",
  "GmERkYKAWKnx", "GJgBxcAehiSAHmYVaA+nxYCzxkYGp1", "BsXAHoYkgB5mFQ+nxYCzxj3mpU", "MBjBpygdFEIZ4H0hYCzxj3rqV",
  "GygZUBq1Bp/AxrAAe1AIAAe1ANh4LEAvc0ABH0hYCzxjTll0", "BcBwHBYMMMcDAlyBkBwA0Rj3IqV", "aCgocZuYQQYSBkBwA0RjUGqV", "GrB4eGGDGsAB73ACAAHvcAOo+kHADxiyDkU"]

private def bank225 : Array String := #[
  "BYGBhMWEAhgYGmpSSwAWBi0GqV", "wBQHFAeigadwMawAHvwCAAHvwCYOCxAL3XAAVKKAAWBiTll1", "BsxGFgoMawAHv0AIAAe/QAkaqKAAWBh1EkU", "MawbGWB1gbD6MbsACLg0QABFwYhJKCAA8BiVDqV",
  "BpYHWBvgxuwAIyCAACMghAxrAAfOgCAAHzoAsCC1SAXu6AAqCAA8Bh4llU", "aAMBwwGYYYHddrBKUkAMLOBjVCjV", "MBmAdmAahvgxuwAI6CAACOgsawAH0IAgAB9CAIAABQh1SkgBgYBi1llV", "YHwY3YAEfBAABHwRg0AAAowqoBrVIBe8YACpSzQOABi4llV",
  "BgbAdsB6+DG7AAiECAACIQJgxrAAfSgCAAH0oAqgAAFKFapAL3lAAVKSAOABiTFlV", "BsxGFgxrAAfCwAgAB8LADykKSAOABh3EkU", "oGmIbhmZAAAFJIRTQANChiaHnV", "YHwY3YAETgQAAROBVA9AAAKGCYLVIBe9YACpSzwAChi4llV",
  "BgVAdUB6+DG7AAikCAACKQLGsAB9aAIAAfWgCqAAAUUFhapAL3tAAVKWAAChiXFlV", "BMRhYAAAFCFjWAA+JgBAAD4mAEAAAoYIAABRwdAAAKaCpQQAABh6EkV", "NsmOGVjWAA+KgBAAD4qAFRZF8VQQAABhTEkU", "NGAYHwY3YAEXgUyfBjdgARIgEQAABg4toT",
  "aMAwAAAjECmQAAIkwCAYsny", "IOAOXAOwGDtBGA0MN4JFBJU0YABj4GpV", "0GA7g0KgmgABJGwUCFBJU0YABjYqp0", "DdwHCItAxJU0YABi3roz",
  "YGuAMD5sbsACOQM0AARyBscBiilzCZATlwoRLM0YABkaKp1", "NGDaAwfNjdgAR2BmgACOwJQYQoRLM0YABj1Ip0", "DZAAAEegZQGNYAD8EAZQCgWqQC+AQAERLM0YABjYllT", "ChwmCaAAEuGYKgzDHDBE80YABj4np1",
  "NuArAOSAAEhBjJ8GN9gATYYyfBjfYAE0crA+DBE80YABjYwpU", "aVgHKNAAEjBpdcrA+BE80YABi5Poz", "HQAgfBjdgARFAQAARFATQGNYAD8kATQNBapAL4JAAbBBLM0YABj4llV", "DwAAAE0b8AwAAExB3D4DMHDEE80YABj5vo1",
  "EFE4AAE8dsJoAASkGwXA2EcUE80YABjYqp1", "DdAAABMhLgOjJ8GN9gATUFEuDIUE80YABi4KpU", "1lLgOcVEuDIE80YABiXqoz", "KKFwOwogABLwbDIPjEcME0NAChjYvqV"]

private def bank226 : Array String := #[
  "2uAwAAJBA+FmIhChg5Po0", "DWAM1gDuCIJMDzFg00AABuBh1GqV", "biBiAYHAoYYKxuBhVCjU", "BhmGTAa4AwMawAHgYAgAB4GAJwLEAvhsAB0ADwWBhzll1",
  "3EDEDwWBhiozwWBhVHnU", "eAeBcGPoxuwAItgNEAARbAaAgAFJ1wAAWBh1DqV", "DIMgUDB9GN2ABF0BogACLoDUBAAKI5qgAAWBhYqqV", "G1BUD4MbsACL4CAACL4DqxrAAfxgDQy2Bg0FlU",
  "XB6HOAACUQNBhmGSZIOsDA8Bi4wp1", "1QfBjdgARjAQAARjAbwAAA/nAEweBapAL4nAAXAA8BhZFlU", "MMwywOVMAACkvoxuwAIygNEAARlAZwzQsBQA8Bh3KqV", "Ep4AAFEQAACiOvgxuwAIzgIAAIzgN4DGsAB/WAIAAf1gCYPAtUgF8VgAIgAA8BhaFlV",
  "bKeAABTHV8GN2ABGkBAABGkByBjWAA/tAEAAP7QBYkFqkAvi0AB8Bg4llU", "OwGTgGTgG+DG7AAjWAgAAjWAmDGsAB/eAIAAf3gCgAABSh4WqQC+LwAFwABmABh4llV", "2CoKgWBhiijXAAOABhUHnV", "2eA54DAAAl8DcImEOABg3ro0",
  "EKUAAJlA1Aw+jG7AAjiA0BAAKSk6AAABhWoqV", "TBMExrFAQACiJF6AAABhXIqV", "FhYWarmUBAAKY6AAABg0GqV", "G0wAAAmsCSgAB9fADyyKcLQAXkkU",
  "DQAAJEgIwDA+DG7AAjyAtC5PgxuwAI2wCAZNoT", "FoGaB2gfhmYQRIoKhYOANzxkYnnV", "MMMDMMMD6ChjWAA8pAEAAPKQBuBYgF8ggAKgiAHeCzxjzll1", "yBIMgSB8GN2ABH8BAABH8B1jWAA8BgBAADwGAEQVUEQA4CzxjUFlV",
  "BKbAAArqAzjST4Mb+wAK6gMqT4AAFdQGNJPgxt7AArqAxk+DG+wAJkIAACZCxrAAfaQAgAB9pADqgiADADxiyDkV", "TExGT4Mb7AAmwgAAJsKgxrAAfawAgAB9rACRqgiAHAWBi1EkV", "BxvB8b4MbsACIUAgAAiFAOQMawAHgkAIAAeCQAsMLVIBfJIACoIgAwJChjYllV", "ExMRk+DG+wAJ8IAACfCxrAAfbwAgAB9vADqgiADA8Bi1kkV",
  "ExMRk+DG+wAJiCAAAmILGsAB9xACAAH3EAOpCgiALOABi3EkV", "LLIyfBjfYAEzBAAATMHWNYAD7mAEAAPuYAVSVlUEQAYABiTEkV", "Bs4AAJOgIAAEnQEYBgfBjdgARGgGMnwY32ABNQcnwY3YAEd4BEQAYABh5NoU", "GygAAk+AjAMAAAIjwC4uQAAI8QCYABg4snz"]

private def bank227 : Array String := #[
  "GwgpgYPgxuwAIkQCk+DG7AAjzAJ+Gw2lIsBk2ooS", "NMDAmBUuoFGw2lIsBj2Inx", "1QY1gAPQQBY1gAPDIAWNYAD76AFjcAB0QgAo0IBnYwAI2lIsBi2Jmw", "G0IYChsAt/AKAAOiMAFGBAM7KABlIsBh2pmP",
  "4HgNKeANTANjWAA/AgBAAD8CAEwEBCsBwNABh5kkV", "2YLwEwFLcZAOicAFjWAA8PgBAADw+AEwOBapAL5fAARBwNABh4llU", "CwyAAAApKwPiUAAUlS3GQDopABY1gAPEIAQAA8QgBYUFqkAvmEABkANABhaFlV", "NsMgVWBS3GQDorABY1gAPEYAQAA8RgBYUFqkAvmMABkANABhXllU",
  "DSgJAJAY1gAPxIAQAA/EgBMBAQtABg4EkT", "ZYBqDkBo5AbQMawAH4sAIAAfiwAyUUhgIAYBiaEkV", "blgGoOQGjQMawAH40AIAAfjQAyUUhgIAYBiXkkU", "FiQHCQHYcwfhEbCaaAIAYBiZGqV",
  "bYcwdhMGxsGYK6AIAYBh0GpU", "sJQMLAPwFALAwYDtWA9GBYAYBiVmpV", "HQFA+IoAArOsGAAABRGo14AAYBh2IoV", "Bswcga8gMawAHjMAIAAeMwAnB4AAYBhVllU",
  "DgMZAMKA0MA04DYaBjWAA/MgBAAD8yAGopNA04ABiTEkV", "DSQEoDZAGCYUuBkA6PwAdA04ABh2KoU", "KB4PweDGB9CgACkzGC1oCgABiZqqV", "BshiEhmD6FAAFEZjE1oCgABh5KqV",
  "2YDwHxKAAKY6sawAHj0AIAAePQAspwLVIBfPoADoCgABhYFlU", "BoBlA0CYGwYAAAFJSgO1oKAABh2DoV", "BswHgKsMawAHkEAIAAeQQA8pwLVIBfQIADoKAABhYllU", "LBIAAACkgAAFMXxKAAKTjGsAB5DACAAHkMAIAABQQVBapAL6DAATAAABg6FlV",
  "2wSBUlxjWAA8igBAADyKAExVBapAL6FAATAAABg3llU", "GnAsDCwFAYPAMKAWHnT", "BpwYcHhYIAVijS", "JgcJgTYys0oIABzOBjXIqV",
  "BtwHAsDCwQwcwoIABzOBi2HnU", "BuwGDDHD4EIABzOBiYmpT", "TgAATluAm+OgACc2E0AAE54PAlHWADBzOBj5Gp1", "IwDGDIwDWCaAACaOwVmG4oYADBzOBjaSp1"]

private def bank228 : Array String := #[
  "uC4DgWBhYLZhQwAAOBh2HnV", "NAAATIdgfFQABMhMGGOHwIwAAOBhZmpU", "GsvgxmERBOBg3mpT", "acGHBeCwJOBg1CjS",
  "XEGAHYEGAGwWBmHFJIw0OABi0Gp1", "bZwZ4B54BsawAH8MAIAAfwwA5RIw0OABiXEkU", "IYB2CGAbGwZhKeAABSeLDtGg0OABiZGp1", "ahgHYIYBsbBmCvFh2g0OABh5mpU",
  "N2DzYO+BYAAAJaCAABJhWC0OABhZCjT", "HAMDTYA02ANjIsDpNA8AChiXGp1", "NODVwDVwDGCYUuBkA6cQAdA8AChh2KoU", "FcAZwZXAGmQAAAJ4sawAH88AIAAfzwA2AAAFJlGBKgABiYkkV",
  "BwcHxFAAFZ0YJhS4GQDp1ABVoCgABh2KoV", "BqwbB5sHeCwAAASOBAAAkoOtoCgABhZCjU", "acCwSwVLxigABg2HnT", "DQMOgboGwYAAAJyUFooAAChh2DoV",
  "bHAsDCwRwcYoAAChhWHnU", "BwcNgGD4JkAAJ4zHH6YAOABiYqp1", "BRRvgYBBMgABMhsI0YAOABh3qp1", "OCOBYGFgt4zVgAABhWHnV",
  "aeAcGHBeCwAAASqBAAAkMCS1gAABg5CjU", "NOCIOWIGNYADz+AEAAPP4AUAAAkUCAVllT", "GqCKEIOGQpwsAUCjS", "BXAG8DFAHwRWakewgAYBjXIp1",
  "BswfAwxrAAehQAgAB6FACAABJF8BYFqkAvsUABkewgAYBi4llU", "WAAABSQgfEoAApOMawAHocAIAAehwAgAASxiBwWqQC+xwAGR9AAYBiaFlV", "G2CoQYxrAAeiQAgAB6JACAABIhiBwWqQC+yQAGR9AAYBiXllU", "34OPgYGDh9AAYBh2HnT",
  "DgcHDjiUM0Q4qFANChkZQp1", "CwAAAE0Tgw4LDwWAAACQ4C8G8aIcbAAYBjaCjV", "04AAAE8VBFDgQcAAAJEgMgQIcbAAYBi0CjU", "N+Dj4JBglcbAAYBiVnpT"]

private def bank229 : Array String := #[
  "Bh4YYYHhuBGGbIAAAgpiYqqV", "MaaxjAIdBMJIAAAgph3qqV", "NUAQFAECwY1gAPTIAQAA9MgBAAAlILAgphTFlU", "B4fB8DMBsJJgAAAph1mqV",
  "FgIBBYBAw2B5vBgAAAphUGqV", "GpB8DYHjYH4LBqpgxijU", "DHMEMBwwGxkmB2osAAOBh3GqV", "04FgmBYGMwwOYsAAOBhWHnU",
  "FhSAAApOIHYYgbDYHhFGggAAOBhVmqV", "BqvwNgeNgeeCwISuBg1CjU", "wDKAmA3DMGNYAD1SAEAAPVIAQAAJJA2AAABSVqkAvukABUsAOABh3llV", "BDAbCgEgHQEgHrGsAB4HgAgAB4HgA2QShgAABhVEkV",
  "BvwNgbYHngsGrQcpgAABg5ijU", "GG0GKwBisAbGsAB6vACAAHq8AI4AAABQh0ACgChh3FlV", "BhisAYrAGxrAAesQAgAB6xACOAAAAUYVqkAvvEABMA8AChh4FlV", "xi4B6LgGqxrAAeswAgAB6zACAABKYEoAAAClCtUgF95gAJgAAChhZllV",
  "UIfgbA8bA88FgAAAlaAgAAFOHQAACjgyAAABg6CjV", "DWUIHg0eDQQcAAAJXgIiyKAUCjU", "BrwPA4OEcKQAYLpT", "CAYGaBmgaIHSAABOSYDUEwMYMiTxpAAApi4MqV",
  "DQAAE0UQNEDMBgEKjxpAAApiWIoU", "BYUgAAKSooAbYDGRMBxghpAAApi3GqV", "GwPiKAAKy8GgAAFEeJkAAJkKZKBpAAApiZIp1", "BuuwMbAwYXgRpAAAph2HnU",
  "GA4BeAP0AXgDxjWAA8KQAQAA8KQAdDQYwCgChizEkV", "BsoBGAZGAbGsAB7HACAAHscAI4BgYwCgChiXFlU", "BMFgjAaMBsZWKBpAAChiXIqV", "BuwLAwsHgqcCOBpAAChh2HnU",
  "GA5QDgA4AwOANjWAA8MQAQAA8MQAXgAAAKToM4DwOBi3EkV", "1LAP0BLAMYGNYAD2eAEAAPZ4AZgM4DwOBiTFlU", "TBwvAa8BsZWKBnAAOBiXIqV", "bcCwMLAw4KzBnAAOBh2HnU"]

private def bank230 : Array String := #[
  "UEaAYeAdjBsawAHtUAIAAe1QAgAASVAWMAAApK1SAX4qAAiM8AABh6FlV", "NKCNAMPAOxg2NYAD2uAEAAPa4AQAAJLgKq1SAX4uAAiM8AABh0FlU", "KS4MZoGYGHIGISHYM8AABiWqn1", "DQg0H0KAAKI7B4ZwZgR4M8AABh5vqV",
  "DXxKAAKY7BqYMTIAATKBsHgM8AABhZGp0", "EDYAQDBiwXAGQ8AABhzmqV", "BSAAAojsBgwxYLgaqQ8AABh4mqV", "CkAABTHfBjM4aBWQ8AABhXmqV",
  "GkpwYcGeCwAAASOgExbFGF8AABg5CjU", "oKAIHQAgWDGsAB7nACAAHucAIAAEpwFiQAAAgphzFlV", "JAkAAABRE4MODwWDbAAAAphRijV", "wOAVgGsGVgGMDGsAB7rACAAHusAIAAEqwGYNFgDwOBiTFlV",
  "BMBwLAwsDDhsxosAAOBh2HnV", "TpgAAKzoAABRhODDgzwWBNZAAAOBhVCjV", "BShODDgzwWDWgJdBgAABhZijV", "E6YAACs6AAAU4VBFBBBwAAAkrAKrKIAAABg0CjV",
  "BrwAAAJ9AvA4OEAAAnGAiKAZrpU", "Bsh8LIUUUoKAVmpT", "DWgoaAhjWAA8QgB5BSGIFWIBfnIACATlly", "DQAA/CAWNYADxGAFjWAA99gBY1gAPF8AFjcAB2BgA40IBgIoACAXpmx",
  "DQAA/GAQAA9+gBAADxhABAAHYKACQAXJmQ", "DcoFY1gAPE4AWNYAD3+AFjWAA8YwAWNwAHYOAC0IBgJIACAUmmv", "Cw9QPUDsKKJjFNMGwNhse2WChnZLp1", "DdQPUDsGKKLNMGwNhse2WChm5qpU",
  "FeAY8BoGBxGAGxrAAeNIAIAAeNIAJHAAABSbddY2BsNj2wQBnXkkV", "JBsIjAACssMUUWbpg2BsNj2wQBm5qpV", "Bo8BeBcFwYYGGtpg2BsNj2wQBmWCjU", "G9B0FDGsAB4zACAAHjMANwOA2BsNj2wQBlTllz",
  "N6DoKDsapbvkA8agBOpbpkA8agB8OBsNj2wQBkXFlS", "JgJgBgCgYAAEpY1gAPh4AQAA+HgBsHBapAL9PAARAugTcNhWC8BmYFlV", "LAsAwQiMAAKzoAAEkWNYAD4iAEAAPiIAeKFqkAv1EABEC6BsNhWC8Bl3llV", "G7BsDFg4DBMDC6BsNhWC8BlZupU"]

private def bank231 : Array String := #[
  "YLAegDHoAwAAJELGsAB8VACAAHxUALCwULVIBfqoAC5/FANABi3llV", "Dhhi2jwcEnOFANABiZIp1", "mDYNgYsHDNYdoANABh5upV", "GpgdB0FDGsAB5DACAAHkMAJBLRoANABhTll0",
  "3w8M4oTNABg3IpT", "N+D4KGNYADwgQAA8IExdABgzjnS", "BHAMpgDY5gYlCzxwJCgChi3MpV", "20DS4A5gMJhjVLh5AOysAFwJCgChiWqoU",
  "4EWNUunyAecDBjVLp8gHnAvUukyAecDChgABSVLoZAOy0AHVCACgChi1DqV", "BNANNAOwYhQwAAoiUFmmCACgChiZqqV", "DZghEwAApjrKAxrAAfKQAgAB8pACOAYCACgChh3FlU", "KHQN0DMGGJQ7JcAWABh6OpV",
  "NodA3QMwYYrJcAWABh3IpU", "w2BMDTA5QWCfAAHxA1hADwWBiWDn1", "VANQCQDQwDTGNYADyVABAADyVABI0AAAoQ1nAkWABiXkkV", "BwJghEYAAVnSgY1gAPmYAQAA+ZgBVosIAWABh3FlV",
  "aSrAcBwY8EYUsIAWABhWCjU", "NaBoKGNYADy+AEAAPL4AXDFiAX7uAA2ABgzllz", "GrAsDDGsAB+wIAAfsCjFi2ABg1HnS", "sE4DSwDEoA24DGAYJgxSjgDgChi5Kp1",
  "G1IB2EeAZ3AGxrAAfPQAgAB89ADWBtwGwtUgF++gAKjgDgChiYllU", "bGAYGEcDDgDgChh4upT", "CcAACczhHgABOSYCaAACc2FcHCjqADgChi5Op1", "HMAZzAG+Bs0AAE0Rg7AxgmBhTQA0JChi6Sp1",
  "EuAcuAdhSBmDGsAB9FACAAH0UAOFAwtUgF/CgAKkgDDgChi3llV", "PA8FQQiMAAKzpwMawAHlWACAAHlWACr4KaADgChiTEkV", "GgAAJsMIsAAJsMYBgYRwMaADgChh5upU", "G0swMMShjgChhYOpT",
  "OAWB8HwKW8yAdqoAL4AA88B00Fl6ABi2Dn1", "CAwDrsw3YDfAAHogNumgcaABiYsn1", "GjgTBKBsawAH1EAIAAfUQAsPBwtUgF/IgAOgcaABh4FlU", "KQNNPDCFDAACk1BAAJWDhGlgJaABiZKqV"]

private def bank232 : Array String := #[
  "BwJghEwAAoiAAAUR1jWAA+qgBAAD6qAFh4OFqkAv5UAB0UAaABh6FlV", "BpQWEImAAFMdWNYAD6uAEAAPq4AckCFqkAv5cABUAaABhXllU", "BqwHAcGFAUHhy8aABg2CjT", "GrAsDDGsAB7oCAAHugKMaABg1nnS",
  "oDuywKsPgXAUVwAMLOBjXtqV", "CgO7jABgOhgTAzAdTQAMLOBjaPp1", "Nu5gDA1aMFg2BTQAMLOBi5Pp1", "bmAGBhgaYFmA+AAPlAZjQAMLOBiZsn0",
  "XAsAYFWAdWAalvMgHbaACxrAAfZQAgAB9lACGAAAAUk1gARgYBi1llV", "GYAYGGBpgVmA+AAPpAbTaABgYBiZsn1", "asBwHBk4arBaABgYBh2CjU", "3wMMw3CvB8AAfaAxgYBhWDnz",
  "IQGhAdhxxZ4JAOABh5yqV", "34Pg4kxvAAfiAygAD8QGQgAErgeLJAOABh3HpU", "WBgYRCwBBxGJLAOABiZDqV", "eDg4DAYGFoAABRFgwoAOABh6OpV",
  "GiFFBgwxa4oAOABhXIpU", "GtA0FAAAEtBY1gAPT4AQAA9PgBpaFiAX9uAAuABgzllz", "JQGDAYMBrQHBgawPgAD+wGuzQFAJChi2Kn1", "adAZ0BqGYGFHFjeAA/0BnDQFAJChiYNo0",
  "LtPgwhQwAApNQQACQoDnhqwBwJChi4KqV", "BMEwQiYAAURAAAKI6AABIcBY1gAPv4AQAA+/gBMDBapAL+/AAdGAAJChiaFlV", "bYWEImAAFMdQAAJEgLGsAB+BACAAH4EALDC1SAX+CAAmAAJChh3llU", "GAwYD0ODA1gt8AAeFANatAUA8BiWKn1",
  "FBYWEIjAACs6AABI0BY1gAPwoAQAA/CgBYEFqkAv8UABUYAA8Bh3llV", "asCwHAcGXAUDhrwYAA8BhWCjU", "iwDiwDuxg0QO7DDcNzQBANChi3sqV", "aRgGRgGdAdMHT4AA8aAbQBANChiWDn0",
  "yECEB8B8AAABNwWNYADzxABAADzxABAAAKY5qQAoNChizEkV", "LMDMDYKfAAHkQDbowsANChi4sn1", "tg2DfCnwAB5MAyuvAANChiYMn1", "GzBMEImAAFCEl0GNYAD8mAEAAPyYATgMPAANChh1llU"]

private def bank233 : Array String := #[
  "rwDRYA0WANPcAAABPwQAA8+QAQAACnDl4BZ4LOBi3kkV", "GAeYGYCwWvgADzIBmPALALOBiYMn1", "aSBkgawZgYSHFjeAA82AZLALOBh2oo0", "wGDAbDEKGAAFJoRwYaDoHAB4LOBiXuqV",
  "zAzAhEwAAoiAAAURWC18AAefAMw4AALOBh6Mn1", "3YNghEwAApjq4T4AA9CAbLOBhWIn0", "JgOmA6YDMEWQDAAATWBY1gAPQUAEAAPQUAEAAApYKAAAFOGUYAIAYBiTkkV", "WHYe2DBglHEYAIAYBh0GqV",
  "DgmCYIRGAAFZ2hjWAA/SgBAAD9KAFAAACmKgAAYBhVllV", "GrAsBwHBkUBKosYBg2CjU", "YMwMwFgOCfAAHqwDMGAGABuBiYMn1", "TBMCdgAABLMBY1gAP1YAQAA/VgBAAAKI6YA4AOBhzFlV",
  "DDYNghEYAAVneFB8AAevANlgAAOBhWIn1", "BIcfGMFBjeAA9iAWGNUuHkA7twATAk04ABiWqoV", "JhQGFAeoME+AAPZgFhS3mQDu5AB0A04ABh2Kn1", "EwTBCIwAArOgAAS7AWNYAD9mAEAAP2YAQAAClDQtUgF/5gANgA4ABhXllV",
  "eHwfA4GAwUGN4AD24BYY1S4eQDu9AB0AkAWBh2qoV", "EwTAqAABL8BY1gAP24AQAA/bgBAAAKCDrKtUgF/7gAOgCgABhYFlV", "CwsIRGAAFZ3UAACQEAsawAH7kAIAAfuQAgAAFDBpVqkAv/kABMAAABg0FlV", "a0DQUAAAShAWNYAD3GAEAAPcYAVFqFoWIBf/YACATll0",
  "DVgWBhjWAA9+AQAA9+AQAAJRgIAAEgoBHBWAAAJHwCAZHnT", "Brg4YxrAAfBAIAAfBAMoKHAuIQKAUHnS", "NY1gAPhgEAAPpwBY1gAPdIAWNYAD+CAFjWAA9JQAWNwAHeSAC0IBghYACAYJmx", "SBkGgmgj4MbsACMgAAjLDF57CIOg2wQBlUCjV",
  "Dego6ChjWAA92gBAAD3aAG4HB7CIOg2wQBkzll0", "b0FHQUHY1S3fIB7vACdS3TIB7vAD4cCIOg2wQBj3FlT", "EgWFwZcGPgxuwAIkIAAIkKWHCINgWKsBk1ijV", "BMDoKOgoY1gAPeYAQAA95gBITA2w4RBsCwQBkTll1",
  "BsDGwMODhm8GARBsCwQBj6Op1", "N8M8MooQgRBsCwQBjXIp0", "DWgoaChjWAA+mAQAA+mAWURBsCwQBjTjnT", "jA64DaCuA8skPj3mMEzQYgQBlZGp1"]

private def bank234 : Array String := #[
  "KCEigABWXyjBjT2ABWdMGNYAD+qAEAAP6oAUsOFqkAsAqAAfFACuABiXllV", "boNBQ0FAwMawAHv8AIAAe/wAkLEAsAuAAVACuABhzll0", "acGHBj4MbsACMggAAjIKWCuABhXCjT", "JgAgCAIAhMDGsAB/bACAAH9sAPCYHlABTsAgpjzFlV",
  "oLAcGHBj4MbsACOggAAjoO+UAFPQApjRijV", "BvQUdBRMDGsAB8HACAAHwcAKgsQCwD4ABUAFPQApizll0", "BAICAgImxvAAfjAM4AA/GAWGKYQACYgmOAFOwOBjXHp1", "cUJQjDFuKUAFOwOBjXIp1",
  "WBwYcGAAAJ0L4MbsACJQIAAIlAuG2AAABTFSgApmABi6CjV", "G8KCKCAAAJ8L4MbsACJwIAAInA0cEqgApmABiVCjU", "GrAwsDDGsAB+sAgAB+sAkECKpmABh0HnT", "oaDo2g6NhislSgALmABjXIp1",
  "1wUEUEkHwY3YAEWgQAARaBmLygALmABi0CjV", "NaChoKGNYAD4uAEAAPi4AXDFiAWAvAAKgALmABiTll0", "BqwMLAwxrAAfzAIAAfzAJKQEKLmABh1HnT", "NgHMHMGwxmH2BsTh4SCA8AChiYLp1",
  "NqD+DqDMDCTG8AB/cAyCA8AChh2opU", "BqYGYZhmFBjeAA/yAcY1S4eQDv/AB8AChhWqoT", "WDY1g2NiE6AAE5fKcGN9gATmmEAAmQoQoAAChhaKp1", "bCVAACaL5RgxvsACaIAACaMZPgxvsACaLGsAB/7ACAAH/sALA4BgtUgFgOwACoAAChhZllU",
  "BsJUAAJ4vlGDG+wAJ46sawAH/0AIAAf/QA4UDC1SAWA9AAKhg3llT", "YFgMWA2Lg6wNsDpw8JGgUADxiYLqV", "DXDWA6wOsDMKDG8AB4GAOMapcPIBwCQAOgUADxh2qoU", "wKAwNwDNwDY1gAPAMAEAAPAMAHAg4WqQCwIYABk8YAABh4FlV",
  "DHpeAeF4BgAAJ6CxrAAetIAIAAetIALh8AAACZCAAAURk0CgABh6EkV", "3MyA0MgMAABPwWNYAD1rABAAD1rABoCAAABNh10CgABhZEkU", "UEJKAAFJfKMGNewAKSAAAUmMnwY17AApLGsAB4EgAgAB4EgA4EHC1SAWBJAAJgAABg6FlV", "aUEJKAAFEXyjBjXsACiKrGsAB4FgAgAB4FgA4EHC1SAWBLAAJgAABg3llU",
  "acGHBj4MbsACJoCAACJoD4CKAXCjT", "C46AzoDszlgO+A1e0BBwsBjYGqV", "iQo9ozAwkxvAAeJgDIrQBBwsBi2opV", "GQWEJFAACsvlGDGnsACs6xrAAeCYAIAAeCYAOaC1SAWBTAAKvABwsBiXllV"]

private def bank235 : Array String := #[
  "BpwYcGPgxuwAIqgIAAIqgKKAAgsBh1ijU", "sKEoRjMEOGFKADgChiUGqV", "sBwYcGAAAJ0L4MbsACLICAACLICAAAUR8N4UoAaABh6CjV", "BrgoIoIAAAnwvgxuwAItgIAAItgOogQoAaABhUCjU",
  "asDCwMMawAHj4AgAB4+ANQoi6ABg1nnT", "BboHOgeYjCeUcBDQChjZOp1", "FhCRQAArL5Rgxp7AArOgAAJxAsawAHhCACAAHhCACQUDC1SAWBhAAPvADQChiXllV", "Hg3g6ihKg2ElUgIGGABjYup1",
  "LCMHyY09gAVl8RQABWYyfBjT2ABWdAAATqBY1gAPCUAEAAPCUAFOFqkAsDKAAZV4AGABiUFlV", "1YDgw4MfBjdgARnAQAARnAU194AGABh3CjV", "1oKGgoAAAToWNYAD6iAEAAPqIASJBYgFgaQAD4AGABhTll0", "FhYHBhwY+DG7AAjWAgAAjWAoo4AAsBh1ijV",
  "cHBQRQQAAAoi+DG7AAjaAgAAjaA7QQoYAA8Bh0CjV", "sCwHBhwYAAAUxfBjdgARvAQAARvAUlPAALOBiVCjV", "HBwUEUEAAAKEL4MbsACOICAACOIDrsp4AAYBh0CjV", "NBQ0FAAACbgsawAH1sAIAAfWwA7qSrEAsDmAAVDAAABhTll1",
  "1YGFgYY1gAPNwBAADzcAQAAE5BAAATFAQAAEzQGlAAATlATAAABg5nnU", "a4Y4YxrAAecgCAAHnIA2KOCngs4KATmnT", "DWNYADzsAQAA8PgBY1gAPsIAWNYADw5ABY1gAPZ0AFjcABwQQAL4MbsACPIC0IBgwYACAYJmy", "0AAPPQBAADxCAEAAPsYAQAA8OwAQAA9nwAQABwQwAPYKwIBgwoACAXpmR",
  "1jWAA8/AEAAPEYAWNYAD7KAFjWAA8PQAWNYAD2hABY3AAcEUAC0IBgw4ACAUmmw", "1BAUSgFs4BQ/AFaMAUAAcEcACwIBgxIACAUmmP", "NY3AAcEkACEkAKAVjju", "KwHpAawasBmEhmEcEAIB060HR6OwyIkoRuBoXroV",
  "DAhAeQDAcBQaUGUa0HRyM7DNgoRuBoVEkV", "DTMAxgGCMDmDMDgrMD0HRyM7DNgoRuBn4nnU", "NLQDmCjD4OwHRyM7DNgoRuBnXspT", "aMAwegcYGYFBTAgGDKgAJyM7DNgoRuBmUnmS",
  "NMDCYOw2KKM7DNgoRuBlTjnR", "uBi1C4SDYRWA1HZxLDNgoRuBm6Ip1", "24GLULhINhFHZxLDNgoRuBm0Hp0", "GqFnArAdpgeUHZxLDNgoRuBmVEkT"]

private def bank236 : Array String := #[
  "CYBq4BrgZgYLAIMUUnjBE8BGgBj4nnV", "GvgVgPgAAAJonBXgMYYPh8BGgBj0om0", "IguCIFC4yDERRg+Hw8ABj4IqV", "G2oWcBQKlBlBg+Hw8ABjVEkU",
  "BoAAIiCMDKMEWBACAdoI+Hw8ABi4roT", "DQAARMH4GGMHw8ABh1mny", "1RTAwjggBAOCB8ABg2roR", "LAsAwbh8bBEwo4bR8JoABkYGo1",
  "BtGAaMBmDrAGYMPlgACKKsB44bR8JoABj5mpU", "G0wGmBsO4BsY+WAAI4obR8JoABjVGpT", "DUwN8MAARIQAARIVCwUEh8JoABiVCjS", "aMAwSwPhgACLDACAcsCJoABhXroR",
  "MwHZgGMAwUgbAYFBMCAYNuAAuCAoEgBiUnmV", "a4GwGYGHhwxRSCAoEgBh4nnU", "BswGD4YAAjiAACOPwMUFAoEgBhUmmz", "TYBmBg0FDQEeGOHMeAABiZxqV",
  "TAYGBh8DDD54AAioO54MHgABh6Gp1", "NsGGGAgzHzwABFwUMHgABhVGp0", "axYPhgACMggAAjIKgSqCXgABg1CjT", "GjA+GAAIiCMEsD4YAAjYMAIB2wPgABg3roS",
  "aMBijBLBorwIB3QPgABg4Lnx", "BYKMA6MA9gMDB4GNiilSAGEgBiTjnV", "GwgQgbgWcBQXBmSAGEgBh1EkU", "HQDjA4wMwzAwMNYNiinJB5oABiTjnV",
  "bMEwPBmDEYAARIVDJB5oABh3mo0", "sLBhMDoQAAUmQ2MfTAAETgUFIBoABh1GqV", "GpgaYGq+GAAIpAgAAikCoEqglIBoABhVCjU", "aAACPCMAwSwPhgACKwMAIBxYDoABg5LoT",
  "BMBhMBhGT4eAAJyAAAnPwMUFA5YAEgBh0mm1", "JgMJg+BhiMAAImCoY44NAABh3mo1", "JyjR8PwABWYzUAAFZnSMnw/AAFZ18MAARiBAABGIFQVUEnFAAABhVCjV", "DQAARcEYIyfDwABMhGCWB8MAARmBgBAOTAVAAABg5LoU"]

private def bank237 : Array String := #[
  "BoAAIyCMDKMEsAAAI1AvAgHKgImCYAEOBjYrnz", "aAACNgmBhOD4YAAjcDACAcuAiYAEOBiWroS", "3RTAwnDIV4EA5kBEOBhWrnx", "BMBMCwphDMUXwwAWBj5upV",
  "DVgWDisMUXwwAWBjYmqV", "2YJgUDgjBRfPAABiXHo0", "DQwAwOKxfPAABh3GpT", "2YJgoOCMPAABg4nnS",
  "CwBxQGYPApgHVIAAJSJIN88ABi3IqV", "GpgQ4BjBHQBxhcZIN88ABiYnnU", "TA2AAAAUkYDMAxglggBAOpATJBo8ABiZroV", "10BVhhsAYJBo8ABh1mn0",
  "Btg8BgbAZhOEAIB1oDo8ABhXroT", "CwDMBYDVgNQ2NUDk3HBvgABiXjp1", "Bg2BowEwGMEsAAACaLwIB2IC44NAABh5rn1", "BrDwGBYGYTg+BgACeMAIB2YC4NAABhXroU",
  "DWHgMCwMwnAleBAO1AdAABg4Lnz", "4ODwPAxoVAcFpwAEABh2jqV", "NmB0B0BijhwAEABhXJm0", "igDIoA6xyfSAAChi4sp1",
  "RgGRgHUHpMBzAMEwOSSAAChiYjp1", "B4fAGAGAcBwOFwZOSaAAQBiVEkV", "B4fBGWAACdCAAAnQmEwa4AAAikCrOSCDQABiYCjV", "gEEZYAAJ8IAACfDrFgrQAACKwOs5J4AABh3ijV",
  "BrYDYBhTEZYAAJiDJ4AABhYupU", "CVMAACkvA8DFZSAACRQPpAAABhXGqV", "bKeAABRFUYBgEWsLjJAAABg4nnU", "14HgYrAAAJJAuKAZOoz",
  "GyEhlIsKAXGoy", "aYGFxEIAWnnR", "1A1AsGwN4O4DQN3ANoQDCGwAFSQN1CGCQBkXpm1", "3NYOYGDg6wyQN1CGCQBj5xpU"]

private def bank238 : Array String := #[
  "DU3DsMuEMEAABhYqpT", "Hgxg4CguAoFg0NGODQABiVEkV", "G2FgiB0eQXBINCAYRGAAmODQABh3pm0", "GDGDKDcPjIrwNgwxQAABh4KqV",
  "DSgygwAAEyEYBglgVgBAOOgExQAABhXroU", "DWVwGAcDGCy+A1LiZAOPgFQAABg5Koz", "BtBgUGYSYgalxMgHIQCAYKoy", "DAVAah0GFGYRgSBqXEyAcjAIiggINABi4Ko1",
  "NsOwLAmAMCwcBAOSgFS3GQDkoBU8IINABizjnU", "GgMqA1DoMKMwkhA1LiZAOTgERQQ8eABi4Ko1", "MBhwGGBjBjAOB7YOErAYAABRERTwngABi6HnV", "DQwMUDGDMMwKD4olwPVTwngABiWHnU",
  "BoAAEqEYBgWAQgBAOWgHwngABh4roT", "WAYGlgHGBgkGR8UQwdiggLQABizjnV", "1GA5XAM8DkNYOaAACaMlCggLQABiYGp0", "DAwwMEDjAw8CwPii0NRRS3gABizjnV",
  "kBiQHIZGRJAACSguEIGCghiHgABi4vpV", "BoAACbC4DAqMFiKXEyAc3AJgqCHgABi5qo1", "E6YAACs6qAAAnQ0GGphIpcTIBzkAqKCHgABiVGo1", "NAAAT4QAAJWCMAwSwMsAIBzsAqCHgABh5roU",
  "NEUAACWgmBhOEAIBz0AiHgABhVmoT", "bR4owSwI8CAc/APgABg2rny", "Bg0g8zg9BKJhRQN8ABiaQpV", "DRg0g89BKJhRQN8ABiYNpU",
  "0KA2JAwMJCg1LiZAOigFQN8ABh2qoz", "agwPgwABIhGCWCAEA6OAd8ABhXroS", "JgmBQAAAkw7B+HcHcBtCAYSmAAqeMPRoABjYpm1", "+D4Bg0YLCFLiZAOlgFTxghoABi3qo1",
  "NDgOGAYIwOYOwcLcDsPxghoABiZnnU", "GigcYGEwdh8UXQZghoABhzjnT", "BowPgwABIwRglgfBgACTDACAdRAIhoABhXroS", "NCjKKDB9GAAJKC4CF5RTRoABi2jqV"]

private def bank239 : Array String := #[
  "No0HwYAAk4IAAEnBCAhi4BBoQDCXwAFRS3gABiYpm0", "C4GLB8GAAJCCAABIQegoocAAAR/AZxQxvgABi4ijV", "zDgN8GAAJEIAAEiEYAAACiIwWapcTIB1kAuKCHgABiaKo1", "amKBvgwABJhAAAkwmGphIpcTIB1sAqCHgABh1Go0",
  "NfBgACVCMD4MAAS8EYJYHwYAAk4MAIB10AiHgABhXroT", "BvKMAQowSwSK8CAdfAPgABg4Lny", "iAwmANjFgOiww0YhgjQABjYvp1", "bw+B6G+DAAEigQAAJFA+GIeaHoG0IBhNoACYhgjQABi0om0",
  "DA9DegMwfBgACRwIAAEjgfDEPNDhoQDCbwAHQRR7QABi0om1", "CiJgMBoGMFmqXEyAdnAOghgjQABi3qo1", "GhYB65jgc0AAJMOQcjAhgjQABiXsp0", "PDwGAgYMkFLiZAO1gFzTGeAABi3qo1",
  "JCQmCaAAEuHUxxbGeAABi3sp1", "CQkLAYOaAAEhBVS4NwfGeAABi3up1", "4OG0K2GBhiGeAABi4vp1", "BRRqus0AAJKCSyMOCGeAABiXtp1",
  "aAABJwRgfBgACVwIwSwUsAIB3UAiGeAABh5LoU", "aAABKQRgAAAlkCMCwCDwIB3cAmeAABhYrnz", "NsUwfBgACWwJhOEAIB3kA+AABg1moS", "JgmB8GAAJSAABKSgYYQhRQxo8ABi1Go1",
  "SAwmANjFgMh82AAJIzfDgACSMRmBgqCA8ABi4wp1", "E6YAACs6w+DAAEsQAAJYmBhIqpcTIB38AqKCA8ABiWqo1", "DXwYAAkQgAASGBGB8GAAJBgIwSwQAgHAIAqCA8ABh5roU", "B8GAAJMIAAEigRgfBgACQoCMEsEpvhsAAUmAEA4DAExQQAABh5roV",
  "GgAASoQAAJHAjAAABIcBGCWBV4EA4FAFQQAABhZLn0", "a+DAAEuEAACSQJg+DAAEiQEwnCAEA4HAEQAABg1moT", "BoirCmBYKYTg8CAcEgCAVmny", "NQQ9BSFLMAHBYAswKAUFlR",
  "BvhmGAAA4NAHhYgFhjQACAXllw", "aIIjAAA4PAFYgFhjwACATFlv", "hgDEYA7MO2YDsVQDGDsG0fVGUjxxuBm1Go1", "G4MAbWAYYGxEZimAfhm0fVGUjxxuBmWIp0"]

private def bank240 : Array String := #[
  "NBgPwzgUFWAPOFLGAD8QAA/FwFw9IABiSDkT", "DgMOA7gMBgzAYNMcMGyxIABjYoqV", "N3A3ATAqBhMMGyxIABi1Go0", "CsBsqAGyoAYAACeK4GMEHAcwIBhUoAC4YJhhIABjUnmV",
  "Bu4G4CYFKkYYJhhIABi3Go0", "CgYoHoMGGwYcmB0BAAKSjhguBIABi4mqV", "G9B0CwSthKhguBIABiUGo0", "bMCwcphMWAuBIABh5PoT",
  "G2DgxZxIABg3soS", "Pg+BwaAw8FBMMAgAwBh6Rp1", "N+D4HBoDDwUEMAgAwBh4jp0", "BtwXBMFQMJggAwBhVGoz",
  "HgWwDp0AOnQA1gGBUCkzWDgBQBiYnnV", "BsoETAGYRMAZhqWMAHhAgAB4QKwWDgBQBh2EkU", "CYFUA8gVQDcOs0tYaAABh2HqV", "BvIAuAYuAfIAwSswIBhXoADYaAABhUnmU",
  "bcFwTBMpGaAABg3Goz", "YCYDEwDEwDPATOBNSxgA9IFYGPOAQeABiYkkV", "BooHAwBgAAJowMAZGAdVBOAQeABh2HnU", "GBjYB5ANgHd0wUBAAKTZwCAABh2GqV",
  "3kADAMoAMA1RguQJgQDCxwAFwCAABhUnmU", "B4B4BYE0AAE2G4jOgAApMwgAE2FRRgAABh4mp1", "DAfwfA4GHhUCAAToZ0wAAFZxRTAAABh4oqV", "dgdgLBowbBCgcwgAE+Fg1JAAABh6Rp1",
  "BvwfA4KmHhTCAATEHXFJAAABhYop1", "24LgmAAABMwZgAABPQWXJAAABg5mo0", "boaFgotnioAUGoz", "BpwDAcKsGTgAYNny",
  "G7BKFgggAVCjR", "GmDglQAWrnw", "aUBQI0IBhbYACAVpmv", "PQP0D5QDmBwmC4RSTdOIRRoAplYKo1"]

private def bank241 : Array String := #[
  "D8BvwGYHB6nAdeCighGEoAApkYMo1", "bAwBgYBsQMBowGxi2AbeAaghGEoAApj5opU", "GwYBgwHkGBpgeIvAYhGEoAApjUGpT", "GgwGYegvAbGuBqWMAHmgIAAeaAmEoAApiSDkS",
  "BoYCwfBYoAAphXtoR", "CGA4YDswzDgwMMDxNwM2hqvAAgpj0GqV", "G3YMB5obgawewaljAB6YCAAHpgOhqvAAgpjSDkU", "LgMrAMw1gzQOjYKMGw1wAApjYIqV",
  "DXYB2AV7AqGw1wAApi5voU", "BSZTwAAKS+AAACLC+AAAAUx+CrQ1wAApiaPoV", "1V8AAAEaF8Al+CrQ1wAApiZPoU", "bGAAEeEMAYFg3As1wAAph5Noz",
  "BsYAAREEYDBw6C1wAAph2joy", "aYr0A9AAAB/g+gI0IBhfIACpg3pmx", "ILCwguMDQhwwKAABh5Rp1", "NGwDWCMD2CMDmMA7xRQKAABh6Sp1",
  "NWAYLWCwYDxhQKAABhZxpU", "BrgYW4WmKAABg4opT", "bMFQTAwmKAABg1Goy", "JWANcD4aBis1oaAABh3HqV",
  "arAbQDA0CcFAdRoaAABhYnnU", "BrgYW4XBgeaAABg4mpT", "BswUwEpGaAABg3Goy", "PCwvwulOQACU4ZY8AABh5Ip1",
  "BpYEAABJEsDgKA5RkAAkjY8AABhZGo0", "B+BxYEwFgTAgHQ4AqXMyAdDgCmprQAABh5Dp1", "BYBgtYLgYDmIABIh1QZAAABh5Rp1", "NHgNwmD8Jg6ZgO1VLAAABhaSp1",
  "DXAwtwuDA5CAASoSXLAAABg5xpU", "BtDF0XDByEAAlwoAYmpT", "G2EIthkioAUGoy", "bKEoIUKAVCjR"]

private def bank242 : Array String := #[
  "EwB0DEwBmAqMEQDgABiZwpV", "DRMAiDEwBmAqEQDgABh5vo0", "LBgMw0wPNAOAwwMMDUsYAPFgEAAPFgFzQM8AOBiyDkV", "KQAAFERMA0TAGYCpwQDgABh5vo1",
  "N1FgBYBsCoQDgABhYNpU", "aLACwDYFTgABg3toz", "GxgPhgACPDGBWEAIB1CALgABg3roS", "IMAwYDBgPIMDDA0404DeDEIilgABi6Ip1",
  "DYMAwYDBgPIMDDA0404DEIilgABi0Gp0", "GoMAZhmHicBwwGmBqWMAHmQCAAHmQCIilgABiSDkT", "a7AOwHYFSlgABhYPoy", "BYZcFwYjhTghWgAYBi5NqV",
  "NjAWCMCsMEKEAABh4KpU", "FYGkEI4AASxAAAliAACOg8YB3BgAB74DYLIBtCAYZyAAuaSEAABiUmm1", "arVAeoGaSEAABh4MpU", "TA1QMAAApIAABTGmA8wKFxwEAABiaQpV",
  "1YOU4R8AAKIynCPgABQhrA9gpxwEAABh4tp1", "1YPVlrA9gpwEAABhYNpU", "GuwEI4AASEF2A7AqEAABg4Poz", "12AMV2A7AqEAABg4voS",
  "TAZMBmHjoGgnAbGmBqWMAHrwCAAHrwCpoFgABhyDkV", "GgAASRdgHYCEcAAJeD2BVoFgABhZvo0", "SxdgJThHwAApLsBCOAAEggewKjJAAABhZvo1", "0AACRC7AKuwAAAEhgewKpAAABg5PoU",
  "BoAAEmF8B8CEcAAJFA/BUAXtoz", "bSvgPgHC/BUAXtoS", "YDBgN4PYMYPjCBwGDYEHHeQAYApjaSp1", "DQYDBgN4PYMYPjCBwYEHHeQAYApjZIp0",
  "bB7BgAAFJaBoDgkFLGAD34BzFHH0AGYApj2kkV", "FwdwYAABREw1CQ3FLGAD4IBAAD4IBRFHHkA4YApj4EkV", "DYDYEwTAAACPwOsFAqo44gAYApjUmm1", "aYZh/BRK4Y44gAYApi5spU"]

private def bank243 : Array String := #[
  "NY2MIKoS1AEgBh2IpT", "aCACAMGQKFSDAgGGwgAMgBg0nmS", "GDoOgAABEcBqCoAAA8SARgUGhAMNjAAfBAAABhZpm1", "CAILAEDQQNBCJA4AABhaSp1",
  "DfDwcLCwmFBLA4AABhZtqV", "a4OBg0DQKCY4AABg5Np0", "BswTBUDDCY4AABg1GpT", "B8HYHB4fh/gdxoODgABh3mo1",
  "aWB4TA+GAAIpgMwXwQAgHcoAuDgABhXroU", "FgzCwcNw4RMAAKSuB2bGh4AABhYPo1", "GrBmFg4bhqrgdmx4AABg4voU", "GzBMEwykZ4AABg3GpT",
  "HwHYeH+BnBGHxILDgABh3so1", "NLA8JgfDAAEXQGYL4IAQDu8AbDgABhXroU", "LMAOsDMHDXA4RMAAKTYXGwYJEgABh4Po1", "aFgGYVBgAAjCAxwGAAHowCYBwGAABLQWhAMN9AAZEgABhWJm0",
  "KwMwcNcDhEwAApMImAAFMbC42JAYAABhYPo1", "bWBmDhrgapLYXGwYAABg4voU", "PAzwMAABPhGDLiwwDgFABh4nnV", "Eg0gwAAExB0wSiJLAAFABhYHnV",
  "CdMAABUoEoUYLgYAABGsBAAD1oBGCkDAAAkcD4DwEABh3Jm1", "BwZwYAABQh1QEMlLGAD+IBAAD+IBRPAAEABhYEkV", "DcAY3AGAAAm4Ig4GGmHXEoA0GgBhzjnV", "TpgAAKrArCjAAACOICqSjBoAAEmgWhAMONAAVAFgABhYJm1",
  "CdMAABVoFoUwhEYAAVnQAARzAdWUAAPagEwAAAk8C0IBhx4ACIAAABg0om1", "GzBMEAAAnoLDAAACZwIi4AZmpU", "G2FheLmJCoAUGpT", "BtKFQqggoKAVCjS",
  "GjB2CjBWDwIBwNACAYLnx", "BpgYXDwIBwPACAWrnw", "b4QQL4KWMAHgYAgADgiAFYgFikQACAVFlv", "RYBxgcwRBVqCXY36IaOIOBlaMp1"]

private def bank244 : Array String := #[
  "DYsA4wOYIgpQSwhwEgBiWIp0", "G5gXEAwUgUkDAgGHQgAIhwEgBh0nmT", "NcNCxExwEgBhYvoS", "GjB+CUKWMAHhoAgAB4aAMgkgBg3EkR",
  "dA0FYdYc2BohCkiqAABiaPoV", "BvQNBWHWHIhCkiqAABiXooU", "bIWDgxZkiqAABh4spT", "bYTBYilxMgHCMAKqAABhWqoy",
  "8KC4DcAoDlwDsyRpi2AABi4rpV", "G3AtAc4VaAeZxpi2AABiYvoU", "GzBWAACPDaljAB8ghgdBi2AABh3ijT", "cDHAwAAE5YsII8yTWgABi3uoV",
  "NmCYAYDgAARMEwUsYAP0FIOgyTWgABiXijU", "BMEwIYBykBgAAioJgpYwAf4NBhkkggABi3ijV", "LguAAABMhAAAKIzhbmcGGSWAABiaPoV", "G6GgAAAmw61EiEGSWAABh3ooU",
  "DaU4BgAAAkYKwZcSWAABhZNoz", "BqgYKK4JEWAABg4Noy", "aoFAUCeK0IBh4YACAVJmx", "wJgDgCwMsDYFAeBoQDDxQAHx43hIeApj1Jm1",
  "BrHYWExiIR43hIeApjXGp0", "DcgoAAEcVwFLGAD3gQAA94E3hIeApixijT", "zsLClA2M6DjR4/8JBQBj1mp1", "aSBMEwSGDChR4/8JBQBjUGpU",
  "OAOBCBCB8BgwAAAUlRzm8JBQBj2IpV", "4A4HwVhrAAABRFTRG8JBQBj4opV", "BQFBoQXCrGAAAFMVPG8JBQBjYIpV", "NJaAABEwXBcAwUsYAP2BAAD9gcAAATofG8JBQBi5ijU",
  "G0AACKg0NAwpYwAf0CAAH9Apym8JBQBiZCjT", "DQQAQLBSxgA9BAEAAPQQBI8JBQBh2EkS", "HABgTAHAYcBmAwcNCAYe2AAicH/h8gApkVJm1", "GvwHMHMHYFB4AABJFSxgA9FAEAAPRQBcH/h8gApj5EkU"]

private def bank245 : Array String := #[
  "BCBwgYAABSbDsPhAAAJYqWMAHo4AgAB6OAOKWJAAApiXEkV", "BswTBcGDE5YAAj4OK2JAAAph5mpU", "DbCwiGMRJAAAphUGpT", "G0AACIwPgpYwAeWAgAB5YCpgxijS",
  "UlgACJQM5YAAiUDGWAAIlAyQABEoF8sAARKBxhMn/KGAChjVmpV", "oDMLCwkYzaEECJAAChiUGpV", "BrE4HOB/BmBwJECJAAChh2qp0", "DRg+D+DYMJwGhAMPtAAZAAChhVJmz",
  "NIBtIBhgaQLBvB5gAAScFSxgA9XAEAAPVwBAAATnDDFgABh6EkV", "a0gG0gGGBpAsG8GAABKQVLGAD1kAQAA9ZAEAABNHDDFgABh2kkU", "Dw8Bgxg5gsRS6GQDjSAFdDHAOABi2qqV", "CtA7QMiAIgBgrSF0M8AABiWHnV",
  "4DghQwAApiMGlgZcOYM8AABiYtqV", "FBQ2FDAAChCYKnAkQYM8AABh4NqV", "aMAwQiYAAUYWVjw4aEAw/sABM8AABhVJm0", "G0AACOwOeBgpYwAfGAgAB8YCIoAAEpB8AABg5CjT",
  "bQAAI9AoIMKWMAHygIAAfKA2KAUCjS", "GNQsLCLA8xQ2NN8cwCkgBjTDqV", "1QygAARBASgAAD6QE0DQ8cwCkgBi2ijU", "DgkwDkwDMMYFAsCsNlRzAeABjZNp1",
  "DcsKAABEUBcNVhSxgA+0BAAD7QGjlRzAeABi0CjU", "xSAAApMWAcWAbGYHAlxbxzAeABi2qqV", "1VjYygKBCVoQDECwAHxzAeABiVJm0", "DIMgygAARLARBSxgA/MBAAD8wFTywEgApixijV",
  "BYQ4Bw4BmEAABIQaGDcMUc6wCkgBjZnnV", "CdMAABWdygAARPASgAAD9wE0BVTywCkgBi2ijV", "CWA5YDygAARRAdUsYAP5AQAA/kBIU8sA5mABjXCjV", "DGx2FhMAAAScFE1TywFmABizmnV",
  "ygAARVAd1UsYAP9AQAA/0BFA2VRzrAeABi5ijV", "nTAAAVnUoAAEVwFUlYUsYAP/AQAA/8BpVPLAeABiUCjV", "N+D4HgoRZCAAS0HPLAeABh5spU", "NCAIJCpCAAS8FLAeABhWIpT"]

private def bank246 : Array String := #[
  "NkJAYAhaHBSGBAMQfAAXkYqBABjUnmS", "0YBgrB8FeBAOS4AXkYqBABjYLnx", "BpgYXDwIByZACYqBABiVmnw", "3hQUsYAPjQBAAHJsAKljAB4sArEAsY2AARABg1Flv",
  "YUHD4PHg6U8lIAARi6Sp1", "NYUHD4PKU8lIAARi5Hp0", "cChIGBFmGKCVgABiYwqV", "G1ArMEwWUKXEyAcowAqCVgABh3qo0",
  "NkPjgjkDsyVgABhYwpT", "LAIPOIyfBS/GAE5AgOzND1gABh6QpV", "2wCDziMnwUvxgBNGzND1gABh4IpU", "2YPgSz1gABhXtoz",
  "DBg4dB0ZThkhIAARi4np1", "BMGvBgAAJo2AAACbCvAcww5oFgABh5vo1", "BthIcZPgpfjACePEZPgpfjACdCyB2ZoFgABhYwpU", "GyGS8crIHZlgABg5Poz",
  "aMFiQAgHLUANgABg2roS", "LAwmGwMwbA0S2AxFgAAph6Gp1", "DbAwmGwMwbA0S2AxFgAAphzmp0", "WAxYDLAmCsJgUsYAPrQBAAD60AVBAgADxiSDkV",
  "GQeQaMB8I8HbhqWMAH14AgAB9eALkB6oIEAABh4kkV", "bUwWFsWpYwAevAIAAevAIYHqIEAABhZijU", "DasOLy1LGAD2IBAAD2IBGDEAABgxijT", "0YBgsSAEA5hgBEAABg4roS",
  "GFgAABKUwPhMDoszdPDQABiXoo1", "2YOBINBSxgA9uASKNPDQABh4CjU", "NlAABLEYJIAASUFYCLPDQABhYNpT", "w4JgdEAAJENMBigdGKODQABiYsqV",
  "DZgAAAkwigbQCgaRQHMKODQABh5Po0", "CU8AACk0nQAAUmw5wAAJ42H2B4YKHIDQABiZQp1", "HDaToAAKIjBuAwcjAZh4poDQABh6Sp1", "brKAACQgmGAAAmwmHJgeZxoDQABhZwpU"]

private def bank247 : Array String := #[
  "2UAAEjBY6Vjlg0QjQABg4wpT", "TBMAwRgMGY0H5gAAAph3GqV", "WFgYTGmGIhgAAAphUGqV", "bTAAACeJwMKWMAHywCAAHywCpgxijU",
  "XgLBrBqwGAABJIGcAwAADwwEwaEAxGcABsAAWChh3pm1", "BtQVAUBwY4XAQpYwAfogCAAH6IA2ChhTEkU", "B0DdA1wAAAJNAzgGAAAeOAnA0IBiNYAC7gAAQBh3pm1", "WFgYTBgghpQbgAAQBhXGqV",
  "NpgAABMQTgUsYAPqgEAAPqgHUQBg2CjU", "BguDuDbgMAACUwIwcAAB5oDYTA0IBiOIACIABmABh3pm1", "mCYBgjAYGERw/UADwwBiXGqV", "bMEwDBGAwMIiqgAGABhTmnV",
  "BtMAAAJyCcDCljAB90AgAB90AkGABg3CjU", "YJg5g2YDAAAlsD4cAAB6oCYXA0IBiPIACIAAgChh3pm1", "BMEwDBGC4GMDFChQEAAoiZgAAChh0GqV", "G1BUBQHBipQUKWMAH8oAgAB/KAJgAAChhTEkV",
  "KYAAATCBOAAAAoQsAAAFBBUsYAPygEAAPygHQAAClgyAAABg6CjV", "G1gAACYwKgy4YqljAB+cAgAB+cA6KAUCjU", "GgAASuBGAAACQoCMFhQsAIBz5ACAZLoT", "BuQpgOCmEkAIBz7ACAVmoS",
  "BowWIpbzIBz9ACAWqnx", "f4Bi8AdhTgZFMeD57BgYApj6HnV", "Bv+AYvAHYU4GRWD57BgYApj0HnU", "GPYNjrA6CChBAfGBgYApj3sqV",
  "2sDNgNWYLINCpBgQDEjwAEfGBgYApjUnmU", "BMAwDBGDGYnHqBMCwAWpj3GqV", "FgYGExuYiEKBMCwAWpjUGqV", "DZiMLDVSxgA/2AQAA/2AR8YOAApixijU",
  "MawbGWB1gbD6KXjACIg0QABEQZAiMB8YWAQBjWjqV", "DSwOsDfBS8YARMEAAETB0GFLGAD9QEAAP1AaGhAMSZAAR8YWAQBi4pm0", "LAwMJgGA7wIBBNQPnsGEgBj0GqV", "BQCwHLAejBZAoVIMCAYk6AAqB8YGEgBjUnmV"]

private def bank248 : Array String := #[
  "2YjCwUFLGADwUAQAA8FAGQZTB8IFEgBjWijU", "BoAwHdhkYBjBsKWMAHgkAIAAeCQAjBgjB8ILa+gBk2kkV", "MBmAdmAchvgpeMAI6CAACOgqWMAH/gIAAf+A6AAAUREYPhBbVABkWJm1", "MD4KXjACPggAAj4IwaqgGAAAUxaEAxKUABEYPlsLGABkYpm1",
  "MDYDtgPXwUvGAEQgQAARCBMFVLGADwYBAADwYBAAAKELQgGJTgAIjB8ILGABj0om1", "DZiMLBlUsYAPDwBAADw8ASDB8ILGABjXCjU", "BQNMQzCSiAAACkoYPhBJ4Chj6HnV", "MD4KXjACJwIAAInAqgemAAABThaEAxK0ABEYPlsJAChkYpm1",
  "MDoDugPXwUvGAEUgQAARSBVUsYAPFgEAAPFgFgAAAoILQgGJXgAIjB8IJAChj3Jm1", "BMRhYAAAFCEAAAoYIAABSQVLGADxcAQAA8XAHQAACmgiMHwg8ABjaCjV", "NsmOGVRbFUsYAPGQBAADxkAfFMHwg8ABi0CjU", "0YHwUvGAEXgRgsSAEA6VgBHwg8ABiYroT",
  "aMAAAIxAjBYilvMgHS0AIg8ABhYqny", "EUA1gg4AzCSDcKZgNJPCzQABiTmnV", "0OAxgMKgsJoAASRUCPCzQABh4tp0", "DYwK0DIyzQABhXsoz",
  "GBrgDA+al4wAjkDNAAEcgVgHAujGzDhATkRaTTQABi6Np1", "DRg2gMHzUvGAEdgZoAAjsC4FARaTTQABiWmp0", "DZAAAEegZQJQFLGADz4BKBoQDEwwAGTTQABh4pmz", "FDhMFQcwTQAAlwmGOGODQABiYnp1",
  "bcCwcZPgpfjACaMZPgpfjACbDJAACQg1gecGODQABh4wpU", "1YPWllGgACRg1gecODQABhZPoz", "HQAgfBS8YARFAQAARFATQDQFLGAD04B0GhAMTLAAbJDTQABiYpm1", "HgAAAJo/B6AAAmIJ8B4YOG4DQABiZvo1",
  "gonAAAnjthYTQAAlILDho5YDQABh4tp1", "G6AAACZC4cZPgpfjACag1waIRYDQABhYNpU", "DWVw3Frg0QjQABg3toz", "ooHA7DIOwogABLwc4RwQAAChh4vqV",
  "bHAYAAEggfDMkQgQAAChhZPo0", "BoMYMjAOUAAEhgQYDfJS8YARTAWwFgqPSWAAQBiYNpV", "Bqg+Cl4wAiqAgAAiqAzgGAAAe3AJwNCAYm2AAyWAAQBh5Jm0", "wzDLA5UwAAKS+il4wAiuA0QABFcBeBwqPWEgAQBiXNqV"]

private def bank249 : Array String := #[
  "SngAAURAAAKI6+Cl4wAiyAgAAiyAzgGCljAB7sAgAB7sAnA0IBib4AD5QAAQBh6Jm1", "bKeAABTHV8FLxgBFsBAABFsBqBhSxgA96AQAA96AVBoQDE4QAFQAAQBhYpm0", "MYAzGAO4GgYjDWDzFSAAcgBiUHqV", "G2gWgWBwNBqWMAHk0AIAAeTQA8uSAAcgBh2kkU",
  "VwBlcAZUBjBU4MCAYnOAAiKADkgBiUnmV", "DbQLQPAYKWgNYDsa4HCAoQqADkgBh2nnU", "BYBYEwT6KXjACMoDRAAEZQGgIABSTXoAEgBiWjqV", "XBcBg4b6KXjACM4DRAAEZwFcDoCAAURt9oAEgBh4tqV",
  "GzBMD4KXjACNICAACNIDqwpYwAfLALLoAEgBhUmm0", "JgO0C0D4DgkFLGADyyAEAAPLIAQAAClgueABmABiXEkV", "qCYJgmGGE1wwAGABhzmnV", "Bs8BzwGAABL4HicEQgwAGABhXso0",
  "BClAACZQNQPopeMAI4gLCUBAAKTInAAABh1mqV", "EwTBMMaRQEAAoj4nAAABh3GqV", "BYWFm5itAQACmInAAABhUGqV", "NpgAABNYEl5dFAAD2MAThaHAAABg3ijU",
  "0AACRICMD4KXjACPICMFjQsAIB11ACAZLoT", "o2g6MwiOK4cEcUPAQcgBjYnnV", "BjLA2MsDsOQ3FLGADzWAEAAPNYAUcUAa4YApjXkkV", "TAMEwDA+Cl4wAj+AgAAj+A6wpYwAfhAIAAfhAKrigBQYApi0mm1",
  "SmwAAK6gM40k+Cl/jACuoDKk+AABXUBjST4KXeMAK6gMZPgpfjACZCAAAmQ6pYwAe2gCAAHtoAuKAJAApiRijV", "oIoIcGOFwEKWMAHnEAIAAecQAuKANDdChjTEkV", "BMTEZPgpfjACdCAAAnQqWMAHuIAgAB7iAOuKANAQBiWCjV", "BMTEZPgpfjACfCAAAnwqCljAB7mAIAAe5gDIauKAFEgBiWijV",
  "TExGT4KX4wAmIIAACYg6pYwAe6gCAAHuoAkOKALGABiXCjV", "WWRk+Cl+MAJmCAAAmYOq6qWMAHu4AgAB7uALK4oA8ABh0CjV", "2cAAEnQEAACToCMD4KXjACI0AjBZGT4KX4wAmoMAIB2JACoA8ABhZLoU", "2UAAEnwEYAAARHgEYLHFUt5kA7FgB8ABg4qnz",
  "NhBTB8FLxgBEiATCSAEA7GgB8ABg1moS", "0wJgUwkUt5kA7HgB8ABg1Gnx", "1QUsYAP7gFQUsYAPQYAQAB2RACpYwAfAgCsQCyCIAB8ABg1Flw", "2jyBaEKAVSzAB2TADBgKtUgFkEwACAVllP"]

private def bank250 : Array String := #[
  "DDAMHAPDAO8K2NEod4Qj8sEABkYIo1", "GowGtgHYYcBhKWMAHokAIAAeiQAvgZ4Qj8sEABj5EkU", "1LANgoDBiaBS3mQDsyAEQj8sEABjWqnz", "CQDMMw/AwuEYxgwQQjsFgChkUGpV",
  "NFgNgWA1YDMGJNS3mQDs6AEQQjsFgChj2qn0", "Ga4Ga4HwDBIpbzIB2fACoQQj8WEABkWqn1", "CcC4JwLg2YKOFCCEdgEABj3Jm1", "GvgPgWGHAYSljAB6VACAAHpUAOuCCEdgEABjZEkU",
  "Bs4HwGAwVLACAdpQAiEdgEABi4roT", "GxBwigxKWMAHpkAIAAemQAodgEABhzEkS", "DQgYMKAEA7UgBEABg1moR", "XgEOAGYXgLAMDDwYaBGOAjQABiYCjV",
  "GmDYGOAMDqAZhLgKW8yAdrQAuAjQABh4qn0", "BoOAbwKGYgjQABhVmoT", "MLDQWDhwOC2JBj3gABiYGqV", "aWwBpBAAAJowAgHbMAJj3gABh3roU",
  "DHBHoOBFqFvB5IMeAABh4LqV", "DS8A6NVgwgAAEyGAEA7bgBMeAABhWroU", "GsZAyuEYZIJeAABg0CjT", "aYUxEeAABg3uoy",
  "WAMbgDDA2LgpEAASm5APwcDJBo8ABiYnpV", "aMGAABJHYGGBwJBo8ABh1Gn0", "C6YDGDsDgOkQABLFCDJB5oABiYopV", "C4BgAABIhngMYNMIAAAoipbzIB3DACZINAABh6Kn1",
  "NaBgAACTDSBmDFqpbzIB3FADINAABhWqn0", "1hjYIzCgBAO44AdAABg1moT", "F4CwLAAAAnLQQwPBhoEJIA8ABh3ijV", "N+D4AAAJCD4FBmJIA8ABhVGn0",
  "GHwfA8ChmIJYDQABh1moV", "3w/DAAAkoJQGDEqpbzIB3PADYDQABhWqn0", "CNMAAE2GkAAEnByggABSaBAAFMRC/5AAABh3GqV", "gCDBCQ1EoIAAURoEAAUIb5AAABhUGqV"]

private def bank251 : Array String := #[
  "GuDgAAAnw6ssYZIJCEogEjABjUCjU", "DQAAJaCYUxCKogEjABiZOoz", "G+KxWUjABhXGoy", "GjBTCycOAgHdsAMjABhVnnR",
  "DaAAA8sBUsYAPZ4AQAB3dADkjABhXFlw", "BYRMAY2Aa2AbFJC9zgAgChjZOo1", "NDA7gUCghgYODPErgAgChjUCjU", "argGcFhmBhQQACGKcAIB3jACrgAgChiWroT",
  "WHgobAYHJZBmPOAOABiZOo1", "3YDBhgiSuAOABiWIp0", "BhMFgDOAoMwVQDMKCAAQoYAQDvSAHxquAOABi1moV", "2AwGCsAAACiLDG6CuAOABiaIp1",
  "G+DBhca5iuAOABh0Gp0", "BowHBhwKWMAHuEAIAAe4QA0quAOABh3EkT", "a4UbFJOABg3Goy", "IIBrwGvAYYGOBtQHiDBuHaAsADxh0GqV",
  "1qA2oD0Hg4wzQSsADxhZijU", "cBGBxgYAABSRYDcEYaEAxYEAB0A8ADxh1pm1", "0MAsAsAYFaCAAQ0EiAEA78gB8ADxhXroU", "MDAFgGFgGAAAUkwYggUt5kA79gB8AaADxh2qn1",
  "GAWAWAAAAURGAAAAoQjBQQACAQOwAgHf0AOgAADxhaLoV", "0YDgODUwZTCggAEBgYAQDv+AHxg1moU", "DSgKAw8AYBSxgA95gBAAD3mAHxgyDkT", "WlgGFgGFgGoOEYZnFYAdgABh0CjV",
  "GmFbAHWwBjAYQ4GpbzIBwCgAmoAChh4Kn0", "CsBsU8AdPAGAAAUkwYig1LeZAOAcAEQAoAChh2qn1", "GmBYBYCowUEAAg0C4QAgHASACoAChhWroU", "nADAwwMAAApJYGUBhOA0IBiyoADoBIAChh1pm1",
  "GBYBYGjAAAAURGCggAEIgXCAEA4DQAXAAAChhaLoV", "GsHAcBhqYUEAAhMDRACAcB4AKhg3roU", "DlnTAAAV4aOjGAwhBS3mQDgRAB0AdgABh4Kn1", "Dg4FgFgaMFBAAIXApACAcCYAIgFgABhWroV"]

private def bank252 : Array String := #[
  "4OBYBYAwbQQACGQJEAIBwKgAqSFdYDABjXroV", "Cig4Dg0wVMKCAAQ2BgBAOBcAFSQpgDABi1moV", "aMAwHBgAAEkgTgxSxgA+FgBAAD4WAFlAAATkGQpgDABiZkkU", "0wMFBAAAJLAqCKWMAHw0AIAAfDQA2KpgDABhzEkT",
  "DRghggAAgCAtC8YpgDABh4nnS", "BphGEAAEAwEhDABg0HnR", "D4GKKDC4TMY8MsQFgChjUGpV", "NMHgeDKyoMsQFgChi3up0",
  "BOBOB0HQDBIpbzIBwSgAyMtQWEABjWqn1", "JwJgnAdAdA0AAESGjiRliAEABi3Jm1", "aMBwHBjwGEpYwAfGwAgAB8bADrhliAEABiZEkU", "DTgGAYIAAIHgMhxliAEABh2nnT",
  "DVBQSQYlLGAD4+AEAAPj4AUEABgzEkS", "Y7A3AM3ANjAAAlJAAAIiCxUDQgGLcgAMkgAgChiaJm1", "NY7A3AM3AMAACSJAAAImCxUDQgGLdgAMkgAgChiXpm0", "pJ4GeBygZhTgKW8yAcGYAKi6AAgChi5qn1",
  "BOmAAArOgAAFEUg0gzBiqBS3mQDg1ABUMAAgChiWqn1", "NbAbA1MKyMAAgChh5upU", "BrwPAxSQgChhXupT", "xkAkBiQHoRhRIIAAAnN4SAOABh5ijV",
  "DWwGwDCsiFSAOABh3upU", "wbDFQRaFAgACk0SHHAOABiZDqV", "bAbAAAAKImFZbI8AOABh6OpV", "NeB4NWKS8AOABhXGpU",
  "aMBwHBigpYwAfNwAgAB83ADSuABg3EkT", "+D4IgiAMBQpQoIABKwTFAA0DxiWmqV", "GigCgTBMEAABLQYAAEVgaFAA0Dxh0om0", "wHAcGgIGBhRQACF4DECAcJYAMnAsADxiVmo1",
  "FAGAYIRGAAFZ0AACQQNAAAIvAgAAFEcaEAxdcABkYAADxh3pm1", "BpQFADAAwHhqpYwAfQQAgAB9BACYAADxhSDkU", "0DQEgEgGERjDBEtAA+gBiUDqV", "MEgZIGME4BgkClvMgHCmADIwD0GgBi4Kn1"]

private def bank253 : Array String := #[
  "BYBYEIGjBQQACHICRACAcKoAMjPPYxsKgzasBnWroV", "KQKgqCERgABWdMAAAJLA6gAAjkCISM8/hsKgzasBm0om1", "NGAYDgODAAAE1BUsYAPpYAQAA+lgBRlM8/hsKgzasBmWkkU", "BOkQACbg0CAATcEYBgnUiAATcGggAEngaiAAQ/ATgGwP4bCIZ2lChm0HqV",
  "QBBRQYXCZmyM8/hsKh2lChm0GqV", "wDAcBwYAAAnYIAABTHFLGAD6iAEAAPqIAdAAAKCDIzz+GwqHasBmaEkV", "DTAwUFBAAAE9BJUUsYAPqYAQAA+pgBMUzz+GwqHasBlzEkU", "DRgGCAAAlcDAABAOAfF4zz+GwqHasBlZHnT",
  "DTAwshYAAICQCQj+GwqHasBk0HnS", "BoAAQFgEkFAAD6oBUsYAPrIAQABwzgA4sQCyc4ABGwqHasBj4Flx", "aNAoAAfXAKljAB9bACAAOGkAFFiAWTpAAIqHasBi2llw", "bZAtdAKpZgA4awASHasBh2FlP",
  "NDQqAYBgKAoEaEAxfcABMMcBp8ABjVJm1", "DWgaAoOOEwxwa8ABiVGoU", "Ng2BYDDhjIhgwyQs8ABi4MqV", "WBYJgMBg0YIsAAAAoipcDIBw5gAmGKA8ABiaKoV",
  "GuDhYMGBhHBqpcDIBw6gAmKA8ABh2qoU", "Bt8E4ceGMKA8ABhZPoz", "2CCoIEE8ABg3joy", "D0DWD8DBiggEKE8EhQBjYuqV",
  "DZgmCGDwMDBQgEhQBiWHnU", "cBwVhMfGcOBgBxQBiZuqV", "eCYJghggAACiPgYGGiFWABQBiaHnV", "NkLCwjC1EGGFWABQBhzjnU",
  "G3BcGHApYwAfdwAgAB93AC4WABQBhWEkT", "PAzwNhwuMwhQgDuABiaIp1", "DTwNhwuMwhQgDuABiYop0", "4OEwTBDBwYAAAFJMFFCAeABiWHnV",
  "DbguDDgVwAABMhUsYAPv4AQAA+/gBcGFCAeABh5kkU", "boaCKCMqljAB+BACAAH4EANGCAeABhXEkT", "wkCQJoIAAAnQqWMAH4MAIAAfgwAiE4GANABh5kkV", "DSwCwPgKA7Gu4QD0gXAQDiTABUtxkA4kwAdGANABhzjnU"]

private def bank254 : Array String := #[
  "RYNYNwMGKSk0I/gESsBkXGqV", "CYJghggAAEyFwMNMAAACiMmhHEASsBj6HnV", "BthYRhAAAJsNDDGuhHEASsBjUHnU", "DZgmCGCllLGAD4gXFMGBAMYlAARHEASsBi0nmT",
  "NwYMGCWAoV4EA4nQAXEASsBiYrny", "ahghhODwIBxPgAysBhVmnx", "CIA0A6Gg7MDC41A1LgZAOKEAGRfDAeABi2qoV", "DTwNgMK+BfDAeABiYup0",
  "BIAAACk+D4lAAFJYoIPDAeABh6Op1", "NSBXwYoIPDAeABh3up0", "NGCGDwWA4DAeABhWHnT", "YSgMoNKA+GGKcfxQCxABjZmqV",
  "DZgpgs2Bgh/FANABiZOp0", "JgTAHAJYBlgaWAZ2NdwgHigJgmA0IBjHIAD5/lANABi1Jm1", "FEZgpgs2BjfPFANABiaOp1", "DdbCsJPDPFANABh3Gp0",
  "GQGQOgaDGAYIsAQeBAOLUAFTwwdgABi4Ln1", "B4HgcHxFAAFZ0YLEUuBkA4twAVPHFgABiWqoV", "CYJgnAY9YKB4GhAMZDAAVPDHgABiVJm1", "BISFD4igACs6YKmEilwMgHF2ACp4YAABh1GoV",
  "BrwDBDBAAAJqD4LAcDL4YAABhZnnU", "BsgYRhOKIOCgYAABgzjnT", "acGHApYwAfswAgAB+zACQAWEkS", "YNcAc1wB2Xgagx8e4WHEeChj6Gp1",
  "aYNcAc1wB2Xgagx8e4WHEeChjzDp0", "aMDeAZwN4B58AAAIpAnA4WHEeChjUCjT", "DDAGwwBpQGMEsCPAgHGSAC4YoGnEeChkWrn1", "BrGAbGAaYH4ZgYRwRAgHGWACYoGnEeChj1mo0",
  "Jg5g0wNMDMH0KAAKScFheHjDAHEeChj2qqV", "a+JQABREAABMhVYMJwGhAMZZAATDAHEeChjVJm0", "DZwOcDGBlGCxwUuBkA40QATAHEeChi5KoT", "Dag6gzAwkoUuBkA40wAXEeChiWqoS"]

private def bank255 : Array String := #[
  "DwAzCAMaA2g4MAzAwigw8A1LgZAONUAEwIwDuABi2qoV", "NuyA7J4A5MA0vA4AAEcgc4DAAAkiIwDuABiRijU", "aYVgwxwIwDuABiYopT", "HAxwNQIwDMDCROA1LgZAONsAHQKDTuABi2qoV",
  "CoKgcFwNcDGCxFLgZAON0AHQOLDuABi2qoV", "BcFwTgPiKAAKo6qxYcNCAYzSAA6AwDuABiVJm1", "DQAAEyEwfFQABMhrBhjgwDuABh5opU", "1lYuMwgwDuABh3opT",
  "GnBhwYpYwAf1wAgAB/XACYruABhXEkS", "sGYFQHwxWaCj+SCUgChj3up1", "DTChii4EMyfwwEgChi0GpU", "USFFhAYGFmoGpcDIBx1gAiUfDAeABjWqoV",
  "GhoPiKAAKzxrFYJ/DAeABi3Gp1", "DRgODDgAAAkw4AABJ4FSxgA/wgBAAD/CAHVh/DAeABiZEkU", "BrgMEMHCwAAASoSDAeABhWHnT", "GqCKHKkwqljAB/lACAAH+UAOeABgzEkS",
  "GBQccacaAAASqBUsYAP84AQAA/zgBlB9ANABiTEkV", "24CguAoDsa7hAPGgFwEA49wAVLcZAOPcAF9ANABhzjnU", "DDA+ANoA+ANQAABFsBOAiQ5gBmABi3CjV", "Gp2Fh5YeKWMAH+0AIAAf7QAjA5gBmABiXEkU",
  "MMD4AygD4AwAACk6EAACL4CcCg5gAgChi0CjV", "DwOHwfwYwEDBIKXAyAcf4AIgzmAOABi5KoV", "MG2Fh5YeKWMAH/MAIAAf8wAqqDmAOABiXEkV", "DVAYIYIAACQguCwErmAOABh0HnU",
  "CYHhMGh+GhjApYwAf9wAgAB/3ACp57AADxiyDkV", "YDMOONOMAAAoigAAEhwFSxgA/8gBAAD/yAHVPPYAABiTEkV", "DRgGCcFg1QxfPYAABh5nnU", "CgjgOYND8NDGBSxgA/+gBAAD/6AFQdwAwDxiyDkV",
  "GHHGnGAAAUYUAAAkaAqWMAH/8AIAAf/wAmGqDuAGABiZkkV", "FMRghggAAJaC4LAAAAUodAAAKSCoPYAABh6HnV", "0lMIwgAAJeDQ4ctivYAABhTmnU", "a8DwURIQACQQOPYAABhYMpT"]

private def bank256 : Array String := #[
  "PBQFQDFQD4pAAAnORGCePa1gABjYLqV", "aoAAAJouG4YwWIpcDIByLgA+Pa1gABi2qoU", "IBQGFAfFIAAE8XDEMsEOx7OAABjYGqV", "0AABMhcNwxgVyhS4GQDkbABOx7OAABi5qoU",
  "FgPAmDyYOQAAAk6AqWMAHgeACAAHgeACsBAkqPaTQABj5EkV", "1LAMAAAoQpYBlAUCNCAY1SAAiePaTQABjVJm1", "KYgAAJ8LhuGMAAABRhGCzVLgZAOSEAETx7OAABi6KoV", "0lAAATEGjozClMJFLgZAOSMAHx7OAABiVGoU",
  "B4eAAABSUgMEgIUsYAPBcAEAAPBcAFTwxwADxiyDkV", "mmAAAURODDgxSxgA8GQAQAA8GQARgU8M8BmABjXEkV", "CgoDBDBAAASuBcFg1TwzwOABi0HnV", "ChCcGHBuKWMAHg6ACAAHg6ACmqhrGOAABi5kkV",
  "TpgAAKzoAABRhUEUFUAAAlaAqWMAHg+ACAAHg+ACSqeGOAABiTEkV", "a8AAACegvBVLIQACXQOeGOAABh5spU", "bIeLIVIQACXwKGOAABhWIpT", "aMEMAILKWMAHyQDmCkMCAY16AAuAABg0nmS",
  "GuCljAB8sAgAB9GAKljAB4TgAgADk1ABLgVYgFltQACAXllx", "NUAAA+lAEAAPCkAFSzABybgAotUgFltwACAWllQ", "BpCljAB88A04CqWMAHhWACAAOTkAFYgFluQACATFlv", "EYGDAdQJYBpYBsHBceaSeQmFlIOBl2rp1",
  "G/AngGngHcYwx4aSeQmFlIOBlYopU", "GzgVgdYGpYwAfiAAH40SeQmFlIOBk3Jmz", "BJsA5sA6wmgAAnLBgYbAoYyQgmFlIOBl5Ip1", "BqTYBzYB1hOWAACaLBgYbAYyQgmFlIOBlZopU",
  "FJngOeA7iaAACeOMMeEgyQgmFlIOBlYop1", "NVngOeA7icsAAEyHGGPAyQgmFlIOBk4opU", "NZTgODDCUsYAPDsAEAAPDsAGwyQgmFlIOBkZEkT", "BqgoIxKWMAHh6ACAAHh6ADwggmFlIOBj4kkS",
  "GjAMCljAB+MA8TAgGNrgAImFlIOBjUnmR", "JgY2oDYzgqPANQMsYagyJOIOBl2GqV", "1VAMYBglBSxgA/OAUgYEAxtsABsYagyJOIOBlUnmU", "BsWAd2B4MKWMAH2CAAH2CeAYagyJOIOBk0mmz"]

private def bank257 : Array String := #[
  "FsDgZQZgYVwKG8CAcqoALh9MEAABi2rn1", "QsAd2B4MMZ6eBeNMEAABiaGp1", "2HAO+AQzE0gtMEAABh1Gp0", "DTAwTsCWSMEAABhVCjT",
  "0wpiEAABg4Ooy", "GNjCA4DgqhLGWAEgBiWIqV", "GggAgDAMEoKWMAH9wDIMCAY3WAAmWAEgBh0nmU", "KgGZgGZgGMGoKEwdQaljAB4qgAgAB4qgApsHoxQ88ABi2EkV",
  "3GA8YDsDAAAEZBmDUsYAPaBAAD2geQNVoQDG7wAExQ88ABiYJm0", "dgdgPgwABJhAAAKSwweBGGKA8ABiVmn1", "DQgCAAACVCqYGEcEAIBy0gAmKA8ABh2roU", "OwOwCCGGDwH8xQAABiVGqV",
  "7A7AmGH0GAAKI6eBG8xQAABiYGqV", "HwfBbmPoMAAUxVSC8xQAABh3mqV", "BpgYPgMAAUISWgRZIxQAABhVCjU", "0AACTgvgwABJwTCmJQAABg5Ooz",
  "BsisVkAXuoy", "BowDAsKUCSluMgHLuACAVHnR", "BlgGig5AbkB0JCAAAIyk46hXwPaOBk6CjV", "G5YBooOQHQkIAAAiik46hXwPaOBk3ijU",
  "xsNBtBmHbB+EhGnihXwPaOBk5IqV", "aYZhsHsHKzB2HihXwPaOBkUGpU", "BhSB+AGAYIAYGLAbGjAZnhhfwPaOBk2IpV", "NAqB8AwABWdYAAAKImEpcTIBzBgAmeKfwPaOBkVGo1",
  "bMGuIGICljAB5oCAAHmgLweKfwPaOBj2Jm0", "PAxIDVA14DUKGghAAAERBSs8U8lAaOBkXijV", "0UD6Aw2DCagNS4mQDmJAB8U8lAaOBj2qo0", "E3C8DvAxgoIAAUlYLLM8UK+AaOBk5tqV",
  "DaMg8gzCggABRFwYkM8UK+AaOBkZNqV", "BswTgavgMAAUxZVLGAD1wEAAPXAXgaEAxxkAB8UK+AaOBj4pm0", "CwqAAAApIAABQhfAYAAoQ4AAAUoVLGAD2QEAAPZAZBoQDHGwAHxT+AaOBjaJm1", "NsKgVZc5VLGAD2wEAAPbAZBoQDHHQAHxT+AaOBjXpm0"]

private def bank258 : Array String := #[
  "BrwQwDBYFAcCluMgHMqAD5QBhVHnT", "G4cBwKWMAHkSACAAHkSACR5QBhWEkS", "JgMmAzDMLwBglLiZAOZkAFSQ0BWgBi4Ko1", "WBlgbHrGQGEpcTIBzNgAqOABWgBiXqo1",
  "b2ApgGpgHcMMGFwOABWgBh5opU", "DfgVgOIzGNBWgBhXopT", "0A6gBgNjgwh4DUuJkA5oQAdPKAGgBiYKo1", "Dbg2C4YYMOPKAGgBh4IpU",
  "aHgAAAUl8BgACkxGYwQoAGgBhaIpV", "Buh4KxGYwQoAGgBhXopU", "BpwQwDBlgyqW4yAc1IAOgBg1HnT", "BuHAcDCljAB5OgAgAB5OgApmgBg2kkS",
  "OAMBtMAbTAGxTHWOCgAChiXGp1", "GmG4HuBmFOApcTIBzXgAuCgAChh2qo0", "axwwDBnBwKW4yAc2IAKgAChhVHnT", "IwDDA0UKkA6kA0hAAAEegQAAE5nFvWAABiXCjV",
  "GiYBlUAZVAGYSlxMgHNqADbzgGABiWqo0", "wmDmDuJTwAAKTmB2DBhyLDgGABiZIp1", "DTCYOYO4VzA7Bgw7DgGABh5opU", "BkEYHGB2gZYFsFDwIBzdgAiHB2AABiYrn1",
  "BOBOA+AYAArOmEilxMgHN6ACIsWAABh2qo1", "NOA4IYBgzjVS3GQDm/ABsWAABhVHnU", "G5MHMGwAABJwQAAJLAqWMAHlmACAAHlmACIuWAABg5EkT", "LAcEMAwZwcCluMgHOGADpYAAChh1HnV",
  "GyDEQbAAACaJhaClxMgHOKADYAAChhXqo0", "BeA+BeAYAAAJ4jBKXEyAc44ANvGgGABiYKo1", "yCIMg1gAABMhMJS4mQDnJABtoAGABh3qo1", "HAsBwQwDBnGqW4yAc5YANhAAABhVHnV",
  "NPAw4DgYAAAkMCAABK4FSxgA8vwAQAA8vwASXBAAABg5EkU", "NuDlaBoFLGADy4BAADy4BAAAkUCQAWJmz", "BqKChhwuwqljAB5hgAgAB5hgAoATEkS", "YGMewbwUoGHwW8eQafX0DxlXtqV"]

private def bank259 : Array String := #[
  "BrhTBMEAABJFSxgA86AQAA86ARQNAA0Dxh0om0", "BQysLCEOHgIFYAADxh0GqV", "G+HBA8APAKqWMAHmWACAAHmWADYAADxhSDkU", "NeB4KcMTxg4spT",
  "KGg0MA0MA1g2BQtgELOFAGgBiWrqV", "G9gNwG3AcpYwAenAIAAenAOOFAGgBh0om0", "qDw0cA0cAzAAACQgqWMAHqQCAAHqQCAAAUmwaEAx2sABMYYAABh6Jm1", "bUHho4BmAAAEjBUsYAPVgEAAPVgFWwaEAx20ABMYYAABh3pm0",
  "FIAACk/AtAdxmcIJwYAABh3oqV", "arhwHBhKAABJEBUsYAPNkAEAAPNkAEYAAAE6FwYAABhZEkU", "b8DoDoGZwQYAABg2IpT", "CYKQNsBsCgAAE5ODLGkAGgBiZspV",
  "DWOwG8A28A4AACWgqWMAHtQCAAHtQC4GkAGgBh0om0", "GDpAMEwNMDgAAJeCpYwAe3AIAAe3AJhyBOAGgBiUom1", "KI62A2BQAACZC4ZIkAGgBh6MpV", "N1eB4KAAATYaEkAGgBhYspU",
  "N8A98Ax4DiAsDYMJS4mQDn1ABUsFgABh2qo1", "FQVBr4BgACsmAAAEjgVLGAD34BAAD34BAAAKI2DQgGPAgAKjgAABhYpm1", "NAAATEHDgODNQAAJRgKljAB51gAgAB51gAjAAAAn4LgAABg5kkU", "NMVFBQQAACUoCpYwAedoAIAAedoAJgEKAWkkT",
  "MBhQGWAggGIDBIrAbwIBz+gAicG0GmABjYrn1", "G6cAdgxnBgYGAABKkBUsYAPPEAEAAPPEAGeA8cG0GmABi5EkU", "CsA6gJYAyWANSxgA+SAQAA+SAaLgMcKWGmABjXJm1", "HwTgPgMAAURAAAKImAwWqXEyAdAYAJjgQGmABi6Ko1",
  "DQgqB8BgACmOrBhKXEyAdAoALgQGmABiVGo0", "3wNANAxhggQGmABh2IpT", "LAMwxWAMVgDUsYAPogEAAPogEwnAcCMA3QChjXJm1", "w2+A74DMBgpwFLiZAOgsAFwoA3QChi6Ko1",
  "BrGIHiBsGFUClxMgHQaACoA3QChiZKo0", "GAwYDOA4KAAATIaEUooA2UgBjYspV", "N8EMA0MA7icAACbDlhYfAooA2UgBi5Ip1", "F8A18A/DBAMAAAE5B2EAAAROgEAAApjKOAS2mABjYijV"]

private def bank260 : Array String := #[
  "UgUgFgNBowSPAgHQqADK5AWEABi2rn1", "JwJwHwDAAFZ1SxgA++AQAA++AaNZWoAEABiXJm1", "0AABMwbA4DgwwAAAkDAKljAB6FgAgAB6FgA0uWoAEABh5kkU", "GqLwoKCMAAASCgFSxgA9DQAQAA9DQAUEABgzEkT",
  "DsBhMA4KOBjFkAA0DxiYNqV", "D4MWDVClDEkAA0Dxh3tqV", "BooFMEwAAAJ4gAASRAVLGAD9IBAAD9IBo0DxhUom0", "IDBmgZoGTAZhwgdyEGODAADxiYqqV",
  "GjBCBwgbAQGEpcTIB0SgAuDAADxh1Go0", "GAMAUDAAAToQAAJLgKljAB+8AgAB+8AgAAFMWGhAMexAAdA4sADxiYJm1", "GAwa+AYAArIAACfCAABJkBUsYAP4gEAAP4gEAAAoQ40IBj2YADoDAADxh4pm1", "N1pgmBYOCDAADxhWIpU",
  "FDKwsIQogAAUlwIFYAADxh0GqV", "UGnAcFAAAFEcTQAADxhYspV", "NtSNwNwBFUsYAPSMAEAAPSMAHxgyDkU", "bBwvAa8BsVloFAGgBh3Gp1",
  "3w2A0A0BhjCFAGgBhWIpU", "w+AwyYDJgOIogAAUnMTFoAGgBh0GqV", "MMwCDCDiKIAAFEZg8SjcOAGgBh5IqV", "K6cBwUAAAUxoTwAGgBhaMpV",
  "GjAS4cBwYpYwAel4AIAAel4AKUugBg2kkU", "BKBmBYGWBsVkYNAAChh3Gp1", "BrGTAZMBgAAJnAgAASxAVLGADwkAQAA8JAFWoGhAMfLAAdAAChhYpm0", "aA6KAOUDYrJsDkFBoABh5Op1",
  "nAmB8AwABWdAAAlqAqWMAHhoAgAB4aAIAABQhIaEAx88ABkHWAABh4pm1", "BUFhr4BgACqKoAACbQIAAEtwFSxgA8PAEAAPDwBAAAKMLQgGPogAMgYAABhUmm1", "NGDDgODKUAACTMAqWMAHp2ACAAHp2ACSyKYAABg5EkU", "UwTBaFEAACk0XAKgAAChh0HqV",
  "EAh4UUXFEAACiOZrgAAChhUGqV", "DAAAAUxw4DgwAAAoYIAAEnIBUsYAPUEAEAAPUEAHQAACng6AAABg6EkV", "DTAlRQUEUUAACTsAqWMAHqGACAAHqGACEKATEkU", "GwwDBkKUCMgqluMgHSmACAVHnT"]

private def bank261 : Array String := #[
  "GwwDBBQKpYwAf1gC/AuMCAY++AAjYGxgOBjUnmS", "aAAHj4AgAB7FACAAHqSACpZgA6VwAcIFGxgOBiXFlR", "NUsYAPIQBUsYAP7wBAAD2OAFSxgA9SwAQAB0sgA4sQCzbIABGxgOBiXllw", "BqljAB5GAKljAB/iALJAKpYwAepoAIAA6WwAViAWbbAAJgOBhTFlv",
  "GA7aBQUODwOzg1LGAD1PABAAD1PABxyTNA8ABiyDkV", "14HgGBwWA4PCTNA8ABiZNp0", "NDQqAAAApNQIoRFtNA8ABiZPp1", "1WoKgGCUCUBSxgA8rAEoGhAMftAAdNA8ABh5Jm0",
  "CGA4YDAAAKSMGhmQAAAeWgD6BtCAY/eAAqSC6a8ABjYpm1", "CwLBMAwaMFFS5gA+hiBAOmcAFSQMa8ABi4Lo1", "0DQaUHHCQUuYAP4VNAa8ABiVmoV", "Dg4WDBgYUVLmADxBhEYAAVmIEA6awAVPAs8ABiYLo1",
  "cHCwYMNMKClzAB5gqwAgHTaACpYA8ABh4roV", "aMAwfBS/Bx4YxYA8ABhZvpU", "DTAwCAICBBM8ABg3tpT", "aQQUDDCPgAD5B8ABg1Gny",
  "OCwsI4OEIlAPNABh6Op1", "NYSDQ0ESBSxgA9aQAQAA9aQAclAPNABh2EkU", "DZg+D4EmBSxgA/wQAA/wfNABhTjnT", "DCeAaeAbhcYwRIDTuABiaIp1",
  "BrCeAbhcYwRIDTuABiYIp0", "24DgODLgUsYAPXEAEAAPXEAFjTuABh3EkT", "FA+FYDMGKwQlYEteABi4Op1", "NMNBQUEAAATR0FLGAD11ABAAD11ABzFANeABh2EkU",
  "DZgGAYJSxgA9YEAAPWB1teABhWHnT", "jgrAasBmDFJCKAKOABiXGp1", "GzAMAwAAAJozApYwAeHwAgAB4fADMCAZAmAAqAKOABh0nmU", "GBhcBwHBiljAB6+gAgAB6+gAsKKAOBQBiWEkV",
  "BMAwDAAAAmQzApYwAeIwAgAB4jADswIBkC4ACooBoABh0nmV", "GzAMAwUwAAAJsKljAB9QIAAfUDrAAAJuCoBoABhZnnU", "BtgYGFYUqljAB9wIAAfcDSLoABg0HnT", "cA0A0CoKgAAATlSxgA9bAEAAPWwB8OHGABtABiXJm1"]

private def bank262 : Array String := #[
  "EhMEwfB8CapYwAfsCAAH7AuMkkBQOBjTjnV", "1IEg0NBKFLGAD2JABAAD2JABSMkkBQOBi2EkU", "SBaAZaAbaAZgMFFS5gA/4FIgQDqZABcYobgfwOBkWro1", "nA2ERgABWQAAE2FhSxgA9jAGw4aEAyCUABcYajgfwOBkZJm1",
  "KglNgAAVnVQAAE6HFLGAD2UAQAA9lAHghoQDIJwAFxkjgfwOBj4Jm1", "BtwXAcBwZ4KWMAHsiACAAHsiADhkjgfwOBjXEkU", "BhoaCgoIAAAUkQUsYAPZMAEAAPZMAFMMMkcDgOBjWEkV", "2YJgGAYJSxgA8kBAADyQFWMkcDgOBi2HnU",
  "mCYBgGCUsYAPHYAQAA8dgByYEAyC8ABMMkUEgOBjUnmV", "2YJgGAYJSxgA80BAADzQEQhFMkUEgOBi2nnU", "mCYBgGCAAAKY4pYwAePwAgAB4/ADMCAZBmAAmGSeDwOBjUnmV", "TBMAwDBAAAFEQAAChCpYwAeiAgAB6IDsAAAUUEwyTwAOBi6HnV",
  "2wsDAwtWVSxgA9MBAAD0wGcUyTwAOBiUHnU", "DcwYPFGCfAAHqgIAAEugVLeZAOq8AGTwAOBh5Knz", "BqIYGE+AAPXAfhVLeZAOrEAHwAOBhWqny", "GqWMAHsgKljAB72AKljAB5JACAAHyEAKljAB7SgAgADqzABWIBZzMAAuBg4Flx",
  "YoBmGYH4ZgYhzAcsAgIIlLi1oABkYKqV", "NBAMBgoKXMAHugKQAgHVuACIlLi1oABj2roU", "BogwYGFJS5gA98BkJAQDq5ABlLi1oABjYrpT", "OA4PD8D4Dk40NyUv5oABkZsqV",
  "B8HwaMEJ0AAJorA8FghyUv5oABj6Np1", "0IAgMIToAATxcJCRyUv5oABjXtp0", "2EqAAEyElyDIFLGAD4kAZBoQDISwAGUv5oABi3pmz", "CDAPCYDDA5GAzgwYDtw3D04ZcOAApj6Ip1",
  "KwG7gGAAAmiYZmxm+Cl4wAiYIAAImCcHtjThlxoABj5CjV", "DYYDwYOTA+MMDtw+QPThlxoABjYIp0", "aDAecI4ZhsaljAB7dgAgAB7dgAsgbhlxoABiyDkT", "BCgHxBgHnGGB/BowHxqWMAHt6ACAAHt6ACcG4LqSlxoABkSDkV",
  "2EqAAE0aNDDAMaAzCkpcwAfmAyAgHWaACLqSlxoABj1mpU", "BcHcHcKKAAFJLAsvUqSlxoABkZtqV", "kCJDchRQAAoiDAaYGkkqSlxoABj5uqV", "NhJQAApjrCdAACbCIJkqSlxoABjYsp0"]

private def bank263 : Array String := #[
  "LA4DAcAwUFLmAD+wGiAEA61QAXLD3gABiXroV", "HCgAABPh0wUDCgpcwAf6AwAgHWuAC5YeAABh1moV", "BvhrCdAACYg8WZYeAABhZRp0", "KTCSgABSRAAAAoQwnQAAmYJEieAABg6Rp1",
  "BqogywnQAAmoJEieAABg4wp0", "2EqAAE3BcUYBgowAB4UA+KpcTIB1vgA+AABg3qoz", "BgcYGDAYwcQUGmOH4YleEAABiaIp1", "aGBxgYMBjBxBQaY4YleEAABiUGp0",
  "VhlBYTAkpYwAeLAIAAeLAIglBgNABizjnV", "oOgwjCUNSxgA8aAQAA8aATDXA9EEoEAABiWHnV", "acHqAAAmwjBPgADx4BRS3mQDrpABEoEAABh2qn0", "DVDFBOMw81LGAD3dABAAD3dAByDEAABgyDkT",
  "cDMISoAATkYBgpKXMAHkwCRICAddoAMhRvgABiYLpV", "oNiEqAAE0dMIwfJS/GAE0TCkpcwAeVAMgIB13gA+BvgABh1mpV", "GjBqGKCLwGWBrgaljAB7xgAgAB7xgAmHvgABhSDkU", "EgOwhKgABMhhJQAApJhIGFJS5gA8yAZAQDrzAB0B7QABh4LpV",
  "DEJUAAJsMZPgpfjACbgwkoAAURMDCkpcwAebAMJFAACsyAgHXqADoAVgABh6LpV", "MQlQAAnQwkoAAUxMISKAAFZMKSlzAB50AwkUAAKoyAgHXuACOgNAABh4LpV", "BrAAACfCAAAUITBUwoKXMAHnwDrACAdfIAOgNAABhZLoV", "NhJQAAowgAAJ6CyjBPgAD0IBUt5kA6+wAdAABg2qn0",
  "BoLDMNCE5cAAJmCNgHEEGOGHgABiZRp1", "J0wAAFZ2EqAAE1BGAYKSlzAB6UAkSAgHX+ADYGHgABh4LpV", "CEqAAE3B0YIwfJS/GAE3BGCkpcwAenAKSAgHYCACZYHgABh5rpV", "nTAAAVnYSoAATkFUwjB8lL8YATkEwpKXMAHqQDICAdgYAPgHgABhVmpV",
  "BCRQAArIAACZwOjBPgAD1YBRS3mQDsFAB8AAABg2qn1", "2EqAAE9BAAAT0EAABNIEYBgowAB60A0qlxMgHYOACAZqo0", "2EqAAE/B8VYUwMKMAAevAKlxMgHYSACAVGoz", "EwRg+al+MAJzMFNS5gA9iASJgQDsLABMSM8JoABjYrp1",
  "VgOMHyUvxgBNF8VAAE0YyfBS/GAE0QAAE0ZGAOYNSxgA/VAEAAP1QByDaEAyJcABEWM8JoABjUmm1", "Fgoz1UcDkTQM8JoABi4tp1", "bQMEYPkpfjACZCMFJS5gA9uASJAQDsRABM8JoABiYLpU", "GjA+KgACbCMFGAAPcgEhS4mQDsTABM8JoABiXqoz"]

private def bank264 : Array String := #[
  "FgOMHyUvxgBOhfFQABOhjJ8FL8YAToQAAE6FDAMMDUsYAP3QBAAD90AWQNoQDInwAGR5KeAABi0mm1", "YIz8OdIPlH8AAVmj5R8AATRkSQfKeAABi5IqV", "DYNzVnAAAniHAciSCKeAABiYNp1", "0YIwfJS/GAEzBGCkpcwAfBAJEgIB2NgAiKeAABh4rpU",
  "MAAACkjA+KgACagjBRgAD4YBIUuJkA7HQAZHH+AABiXqo1", "FEQAAE6EYIwfJS/GAE3BGCkpcwAfFAOyAgHY+ADI4eAABh6LpV", "3UAABPhMIwfJS/GAE5BMKSlzAB8cAyAgHZCAC4eAABhVmpU", "NEUYIyfBS/GAE7BGCgpcwAfJAJEAIB2RgA+AABg3roT",
  "CgwrA2g2g4TlHwABOZjhwxwa8ABi4op1", "BtwRk+Cl+MAJojBGD5KX4wAn4IwUlLmAD5oBkBAOycAExwa8ABiYrpU", "WAgxmEHoRo+Cl+MAJ4xAgmKA8ABi4IqV", "2MnwUvxgBMhGCMHyUvxgBMYEYKSlzAB9EAqEgIB2VgAmGKA8ABiYrpV",
  "2QjJ8FL8YATYRgjJ8FL8YATKBGCgpcwAfTAOsAIB2WgAmKA8ABh3roU", "DaUYHxUAATOBGCjAAH1QCpcTIB2XgAqA8ABhZKoz", "8IyfBS/GAE+EYIwfJS/GAE0gRgpKXMAH1wC+EZKX4wAnMgIB2YgAuD5QAABiYrpV", "FDYyfBS/GAExBGCMnwUvxgBNYEYKClzAB9kAxk+Cl+MAJowAgHZmADJ5QAABh3roV",
  "DQAAEzBGB8VAAE2gRgowAB9sAwfKPgACeKlxMgHZqAD5QAABhZKo0", "aoowPCjBPgAD7oBJVLeZAOzcAFQAABg4Knz", "nMZPgpfjACbgjBGD5KX4wAnECMFJS5gA++AUkBAOzkAEwZAAABh5rpV", "aAAAmiAAAnIIwPioAAnMCMFGAAPwgFFLiZAOzsAEZAAABhZqo0",
  "mAAABOwRgAAATqBGCfAAH4wCpbzIB2egAuSBNAABiYKn1", "FEQAAEyGMnwUvxgBPQRgjB8lL8YATuBGCkpcwAflAOyAgHZ+AC5YNAABh6LpV", "UgAAKYgAAJsIAACfgjA+KgACeQIwUYAA/OAdUuJkA7QQAXJAAABhZqo1", "BpKAAAnQxk+Cl+MAJhAmEYPkpfjACewJhSUuYAP0gGQEA7QwAZAAABg1mpU",
  "3lGFMHxUAAT6BMKMAAfrAKlxMgHaKACAVGoz", "aCD5R8AATmEqAAE5GCMHyUvxgBP4EYKSlzAB+0A6EgIB2jgAmKGe88ABjYLpV", "2QfFQABNEAABNEYIyfBS/GAEwQEYKClzAB+8AiEAIB2kgAqGe88ABi5LoU", "DYPlHwABPF8VAAE8RgfFQABMMBGCjAAH8QCpcTIB2lgAme88ABiXqoz",
  "ECD4qAAJkIAACZCMEZPgpfjACYoCMFBS5gA/mAYyfBS/GAE5gBAO00AGQQz3gABi5LoV", "BsHyj4AAmwvioAAmwjA+KgACY4CMFGAAP6gF8VAAE0VLiZAO08AEQz3gABiXqo0", "GwlQAAnQ0owEgowT4AA/uAdVLeZAO1EAEz3gABh4qnz", "BB8o+AAJ8IAACcwlQAAnwmEYPkpfjACZYCYUlLmAD/IBkBAO1MAFw8LQABiaLpV"]

private def bank265 : Array String := #[
  "BNF8VAAExBAAATEEYIyfBS/GAEzQEYKClzAB/sA7ACAdqoAMmjhcbCLoOWBmZroV", "2D5R8AATMEAABPGEqAAEzBMIwfJS/GAEzwEwpKXMAH/QDICAdq4AOjhcbCLoOWBl1mpU", "0lfFQABNQVFMIyfBS/GAE0QEwoKXMAH/wDACAdrIALhcbCLoOWBlVmoT", "g+UfAAE3BfFQABNwQAAE5MHxUAATTATCjAAHgIAqXEyAdrYANjpGwijYOWBl6Ko1",
  "hKgABOQQAAE0QAAE5BGAAABNUBGCfAAHgYA6pbzIB2ugAyWOkbCLoOWBl5qn1", "DYPlHwABOwXxUAATsEAABPEwfFQABNcBMKMAAeCgCpcTIB2vgA2OkbCLoOWBlVGo0", "NhKgABPQSXRTBkFMJ8AAeDgCpbzIB2wgAukbCLoOWBk1Gnz", "DVLGADwkAVLGADxWAFSxgA98gBAAD+iAFSxgA+VQAQAB2xgAvgpeMAIsQCsQCz8YABkbCLoOWBkYFly",
  "0AAPCwBAADxaAEAAPfYAQAA/pgBAAD5XABUswAdsoALMCrVIBZ+UAAiLoOWBi3llR", "GqWMAHhoAqWMAHi8AKljAB79ACAAH9UAKljAB8sgAgADtnABWIBZ+cAAroOWBiTFlw", "NDwFGIBX+AXrgFlsAVSzAB20gArVIBZ+kAAuWBhTFlP", "N2sAVSzAB21gAuWBhWDju",
  "BGDFYHWBkBAYIihmBRwFABiZopV", "DcoDSAuAy4D8DgY3AAcijQgGR8gALhRwFABiWJm0", "DDAM4BgGAIPgeCgEA7F5OFNAABi4MqV", "MYDUNMDAIJCoBAOIZOFNAABiWKqV",
  "2oAgyDINSJAAAcwsCAZH+AAuFNAABh4JmU", "NnDoPoMIJEkFNAABhWopT", "DY4FBQIuAwENAABg1EkS", "Q9gP2A3Bg2A4kD7A5xx/WAABi5yqV",
  "NJAyQMwOCuDcNx/WAABiZNp0", "XBKcIsb5gAUkYBgYeBcDmNnhAOUFSVPWAABi5Np1", "TpgAAKzrQbQbgOAxuAA5wSGhAMkLAAVPPWAABiYpm1", "DdRgGBh4Lg6QEA6QfPWAABh5spU",
  "NMDDJDQ6QEA6wfWAABhYMpT", "DdD0Pg4AAB2gkMCAZIiAA2AABg4JmS", "4YwbgAABIQWGNjzjOKymiAFABi0CjV", "DbA4GwNsDcDgY3AAcECjQgGSKgAKmiAFABiWJm0",
  "BYNgbYGAAAUnHAAAcMCwIBki4ADZTdAEgBi4JmV", "BYHAAABIhbA2wMAAAoiw4HAxuAA4oHWhAMkZAAbKa4AABiaJm1", "bwoAAASYXg3g9coUGNwAHHAtCAZI2AAqa4AABh0mm0", "BowDAxIQpcjIB3JgA64AABhYqpT"]

private def bank266 : Array String := #[
  "DAewLAAABLQcUFDYLBJwTBW0gAOBkVCjV", "LgoAAATRaDaD48EUswAdy4AOuCYK2EAABj0FlV", "akQcQeMSEiCYK2EAABjZMp0", "4OAAABSVBQ4OBjcAB0QKNCAZJKAAqCYIlgFABj2Jm1",
  "BBgHBgHYwDAoWBEjGuwgHTAqCYIngEABj2nnV", "BRQAAAUxAAAlILngwACs6rhCgxuAA6oFoQDJKQAFQTBEEAABjUmm1", "1YNYMlAAAT4eLDATBEEAABi5xpU", "DXDcMRSJGBEEAABh4tpT",
  "0YBg8WsGhYgQDulABEAABg4Loy", "uYOwsLswS0DQNABhzmn1", "DSwLBYFgY12EA74FwEA74FwEA7qQAVLcZAO6kAHQNABhTjnU", "BYYGYGFd8SOeGAAUnwWABhaHn1",
  "G2GBmBhXxI54YABRHwWABhWHn0", "BwPOwwNhivAsWGABiXoqV", "bYYGMAwXdg54YABRGsWGABh3Hn0", "LDAxgGC7sHPDAAKYznhgAFJ0Cx4ABh3Hn1",
  "NsMDGAYLuwJZWx4ABhXnnU", "LGDMDAAAApN3w54YABRhnPDAAKcOgWAABhTmn1", "G2MGYGCt3xSwi2AABgzmnU", "NAAAk4IwDBWCMbHCAciA2AABg2roz",
  "BRgG0CNgbYG4RAilmADu9ABMLDRwAChiUFlV", "BrgAAAmiKgGKgG4EMMbgAOVARBoQDJSQAHRwAChh2Jm0", "GNoNgdgN2Awg/BFLMAHeCACYKaBwAChiUFlV", "Bq4GuBiCrgMEYaBwAChh5wpU",
  "wDWAAABNhFwDFwDVAMGNwAHNgKNCAZKeAAmDxwAChiZJm1", "KIrga4HoAABQhlAABIYFwGCcDAwBwAChh6QpV", "N1aDaDZZQAASKBoMKhhwAChhYNpU", "BYcTBMFjhhgjmggYBQBi5yqV",
  "DVwLguBOJAQDowHRwBQBh4MpU", "KA2gsLYDtgOEDGBFLMAHeeAC4KaBwBQBiUFlV", "GzgTgYAAAURlAABJoF4I4DAwBwBQBh6QpV", "NqCoE1lAABJ4GQlBhwBQBhZwpU"]

private def bank267 : Array String := #[
  "LvA7CwMNYDBJVAp4NABizmn1", "GlgQYAYDGuwgHWgLgIB1oC4CAd64AKluMgHeuACp4NABhzjnU", "ClgDssDMDC4/Dic8MAApLmBQQWABizmn1", "GhBsYAACYQKMBqGeMKDG4ADsQFoQDJZQAFQQWABh0mm0",
  "FlgZgYcfhw54YABSa3PDAAKYqoFNAABiXHn1", "2ywMwMOPw4VrJVNAABhXnnU", "lkA1kA2DCQAAAKSuBi0BNAABiYGpV", "wFBYLBrBuHgilmADvjABuAQvNNAABi0FlV",
  "HDRgGCQAAAKYorICAd2AiENNAABiYMpV", "HBXANXAMQ1wAAAKEMYCFoNAABiZwpV", "CjVoDWgNWUAAEhQGgAAAowxKwLwNAABh4NpV", "DaKWOBQUCJFGFENAABg1EkU",
  "C4LgcFgWAwsEAAHAwCwwIBku4ACIDxhYJmV", "MGMHGBgAAFEbXgNeA7sQrAAoDxh1CjV", "nTAAAVnQAAE7gVgWBU4GNwAHBwCw0IBkvYACoDxhWJm1", "sOBgGCUAAEjwEMA4DCY2WEA4SATNAADxh4NpV",
  "NAAAT2BWBYFSU4GNwAHCwCw0IBkv4ACIAADxhZpm1", "BOmAAArOgAAJ9AuDhrwyqDG4ADhoBxoQDJgQAHxg5Jm1", "C4CgSHgDh4A3DhFLMAHfyACYeKAAChh0FlV", "BOmAAArOjAMEgUCUgIBxEAqAAChhYMpV",
  "OA4OHgeBjX4QDiYBeBAOJgF4EA7/QAVLeZAO/0AFxzAChiTjn1", "F2YGGoH0H4JEeyAAChhXHn1", "HPBgAFZ2jVwGCcDBQAAChhZwpV", "TpgAAKzrngwACqKpLKAACT4DQYVDChg4NpV",
  "Gws6YAACuwNwXAnEgIBxsAqaKABQBiYMpV", "nAnAzXgjgMLAABQBhaQpV", "2oKgRWUAAEpQGQlBhQBg5wpV", "E4E4BwAAAJogPDB4DG4ADkIBxQGCQBh3pm1",
  "VBUCgAAAmmA6RiQMbgAORgFGhAMmXAAZACQBhXJm1", "C7AAATVAeGPAcBjcAByUAmgbiAEABh3Jm1", "uwAAE1wFzwYABWdIwQKBjcABycAtCAZM2AAuYAABhUmm1", "DA5AAABNkBcgNyA7sYMoGNwAHKQC0IBkzoADYYAABhUmm1"]

private def bank268 : Array String := #[
  "CdMAABWdVyDICGCUAAcrAMgwIBkz4ACoYPicvQABkYJmV", "DgQAAATdAWIDYgO8IKBjcABy0AtCAZNCAAqCELycvQABk0mm1", "HHBgYSgAAlqA4qkxssIBy8AqCEK2cvQABk4NpV", "C4O4PVXDWQwFQQhEcvQABk6QpV",
  "2jQ9DV1lAABLkBoJZhQQhEcvQABkYGpV", "CdMAABWdZY4FBQIcXRUhVDBEcvQABj1EkV", "aAABL0BGAYAAAE5wGsLhYgQDgQgATBEcvQABjZro0", "aAABL8BMDCkFuIgQDgRgAREcvQABi1moz",
  "NAgUYBgrBIAQDnYBcvQABh2LoS", "B4HeGsF3CmAAEpjAxwOgEA56AZaOABQBiWIqV", "2hHAACSIAAEkYwOMD+BjAABz8A56OABQBh0omU", "o2gzMAzMA8zCTJaOAFABiZIp1",
  "aAABIhFwDFwDYxUAAdDAJwMCAZNuAA6OAFABh2pmU", "4ch4YGEKYAASYZQMqA6gEA6KAZWJoAABiWHqV", "GwjgABKhAAAlQi4Bi4BgAAFEWMAAAKEIAA6OATgYEAybsABlpoAABh6JmV", "2EcAAJcIAAEuEaAxoD1xGUAAdJAKgwIBk3oADpoAABhZpmU",
  "aYGBEgjGywgHSwDoAABg4tpT", "iCYNgcBg+wPsD4UswAcDcACYKL4AAChiUFlV", "Nc8GAAVmcAACaM2NhgATRyYKwUEwAAChiZRp1", "1VzwYABVHYPYOw8DgpRQAAChh6Sp1",
  "GgaAAABMhhFjcwAJSCxoYAEpBuC4GNwAHUwC4NCAZOOAAqSABZQBiVJm1", "CIOIMAABNhhFjcwAJWCxoYAErBuC4GGNwAHVQC4NCAZOSAAqKAB5QBiWJm1", "nQsaGABLQbguDWFWNwAHVwC4NCAZOWAAzZQABQBiaJm1", "BoAACfDCLG5gAS8FjQwAJeDoaCuasbgAOsgGhoQDJzQAFRQABQBh5pm1",
  "JCQuA4DgUFBjQGABWdZSFLAAABhVEkV", "DbguAAABMwWNBgATMHHCMLAAABg5xpU", "BuhoKKlEwAYspT", "GjAMEIsbmABI4GEcAAJHA1hECAcEsACAYLoy",
  "nAc2Ac2AfGgYTgxowXOQcAChkYqp1", "BshCLG5gASWBY0MACSwP4H+BiHCMMbgAOygFoQDJ2QAEwXOQcAChj0mm0", "LQLQKKLLAzDBuQcAChkZQqV", "Y24LgzLhHDBuQcAChj5KqV"]

private def bank269 : Array String := #[
  "DRgGBjQMACmOsilyMgHBVAAiAAChhYKpU", "9AdIHSB5KcI+AAFJMLNgwOAAChh4tp1", "BpgYKlAkxssIB28AuAAChhYNpU", "lOEfAACkynCLG+YAFJlOEfAACmI4CEaGSAAChiYup1",
  "GbKcI+AAFEZThFjfMACiMpwj4AAUITCRgQSAAChh6Rp1", "3VjQMACmLKUCESAAChhYOpU", "lOEXP/AAKTKcI+AAFJlOEfAAChDKcIsb5gAUIZThHwAApQmEjChg6Rp1", "1zwwACiKrLymEjChg4MpU",
  "BcDgYGCgoQpgABIEBvCgEA72ATA8ASOBiWGqV", "GzAYQjgABIMBAAAkGA/B8DFBQAADvoB8ASOBh0mmU", "FEAAJeDCmAAEvB+D4IUY3MACQoDCmAAEhQHJcEgAOBiVmqV", "WDDDAQBBmaggAAOBhVGqV",
  "DWLCEcAAJDAgAASGBUFBjQMACmOrLOBg1CjU", "LC2GGNjTCKEkoAEgBh0GqV", "BhsI4AASNAQAAJGgOhoMYlAAA4HAFgQDJ+wAHwAEgBhZJmV", "axYQjgABJIEAACSQKgoOGoi0gBg2ijU",
  "FMBgYGFwMMaCgagAGABhzmnV", "FQVBCjG5gASTAYUwAAkmA7KgAGABh1mqV", "BMBgYGDDG3Ar6gAGABh3GqV", "BYMMMbmK6GqgAGABhXmqV",
  "DWLCEcAAJTAgAASmBZWNAwAKMLgItimABg3CjU", "BnEI4AASqBAAAlUC54YABSQAACkgAAFKFjQMAClDQAAAUMEAAApoMAaCjV", "NziEcAAJXAgAASuBc8MAAoiry0KL4sAWCjU", "NGAYIRY3MACT4DCOAAEnwGsIRwAAlkDECAcIMACAYLoz",
  "0YBgY0MACUIDCC1hsLACAcIUACAYroS", "sAsC0C0DjgjwaYcAChi4GpV", "BWBWAwwmBmuA6AYcAChi6QpV", "BtwXBmSgAAlisCK0aAYcAChiZwpV",
  "C4DWCEcAAJUgIAAEqQHQ9DYAAHEYA56eDFhZQBjUomV", "TpgAAKzqhCLG5gASrAWNDAAlWA3BcDG4ADiUAXBoQDKGQAHQDFhZQBi1Jm1", "dB0GhCLG5gAStAWNDAAlaA3BcDDG4ADicAXBoQDKGwAHQDDh5QBi2Jm1", "DUBwixuYAErwFjQwAJXgNwXBqrG4ADikAXBoQDKHQAHTwYcBQBi5pm1"]

private def bank270 : Array String := #[
  "CdMAABWdhFjcwAJYgLGhgASxAdDQVzVjcABxWANDQgGUPgAKgg8IJKJxuBlZJm1", "YDAMBBCeCl0MgHCXAA64Xjwgk5xuBl4qqV", "0LguDMnAwNQXjwgk5xuBl5xqV", "G6GgiUjgABJwVahhQXjwgk5xuBlZRqV",
  "E6YAACs7QcBwKCgxoDAAqQkpikKCDwgk5xuBk1EkV", "DQAAJWCMAwQixuYAEuwGEcAAJdgNYRAgHCfAAiDwgk5xuBkZro0", "CWgjAMEIsbmABL0BhHAACXoDWEpwj4AAUmIEA4UIAEwQelwk5xuBlZro1", "GgAAS8EYBgY0MACX4CAABL8BrBWAEA4UYAEQelwk5xuBk5LoU",
  "DQAAJBAmBhCLG5gASAgGEcAAJAQDcRAgHClAA+lwk5xuBkVmoz", "DRhTAwY0MACQMAgwLcQAgHCnAA+lwk5xuBkVmoS", "DfDwzDAAAcKkADwsQC0lIABlwk5xuBj4Flx", "0QEERgAAcKsACsQC0lYABk5xuBizFlw",
  "sDLA7gcGsA2sA2JNBSQWcGgBi2oo1", "1MBBgDQYA0wBg7AxiQWcGgBiZwpU", "BqwIYBrAYfAmWcGgBh4OpT", "G/BUFQTBcGWcGgBh1GoS",
  "GMMDuDYYqj0gE4AOBi3nqV", "brAaoCFAGwMFYVEgEIGgBiYHn0", "NWBGA0MA1gML4MEIGgBh4GpT", "34JgiW4MEIGgBh3moS",
  "D4OMA/gsJsCZAAEpyRxowGgBi4Op1", "1sCSAAEkZOe4ABJEsCPAkQABJFxowGgBiYGpU", "BYEMA0MA1gML4JkAASxlPAAApOSKAwGgBiZQp1", "asCGAaGAawGF8EiAAJEKuKAwGgBh5wpU",
  "G/AAABJhc8wACTDMEAABIwbgwwGgBhZGoT", "DQgpbCUXQQwGgBhXGoS", "N6BQUAAAh4IwCGgBg2kkR", "4+MmAyYDTFFBcXygABj1GoV",
  "EZGYFgZYGYWoooLiqAABjUGoV", "GzBWB1gfDGwRgoLiqAABi5xpU", "G2FwZGeEwLiqAABiYupT", "BswTBMIxscIBzSAKqAABhWqoy"]

private def bank271 : Array String := #[
  "bA3BWA1YDpwRNAiwmwFABiaRpV", "1sDcFYDpwRNAiwmwFABiYupU", "1w0EYDRgOwgQEmwFABh1GoT", "GhoGFmgHlhUbQU8eoDxj3IqV",
  "JBpB6CYGmB2FqIbQUAoDxi6GoV", "DVgWAAABPGAABFwZgUsMAIVAgABCoHQUAoDxiSDkU", "eE2AcwTBKAACXDGWAACZDYTGywgHO4AmsEcNFABjYtpV", "YGGYKsAe8bGRMB4bQcNFABi5xpV",
  "NMDAAABOhdAwAAR0E4FLDACGwIAAQ2BGDQcNFABiXkkU", "BYWBgmmEEgxUCAAKSbQksFABi4IqV", "NMDAAABMQVXPDAAKIgAAiECcClhgBD4EYGXQksFABiYEkU", "DDAAACZggAAFJAAAKYueGAAUxAABEYFQUsMAIAgIAAQBATAAAApQ6CgFABh6EkV",
  "GsMAAAJqCqSgAAiUCoKWGAEAwEAAIBgJhy6CgFABh3EkU", "3YBgGAAACWguLkxscIB0KAKgFABhZNoz", "G+BgYeKkxscIB0OAKgFABhWooy", "BowKCgsKxuAA6JAHGhAMp9AAVABg2Jmx",
  "WHdhmGYbYGxDBxQGgliguAABi4GqV", "bZh3CgH0EwcVAadiguAABiVGoU", "bLAbCglCguAABh4upT", "FBhYBgfaAfaAdhULRRwADxi2oqV",
  "DTDsCYLQmBSwwAgmAgABBMB0MFwADxiyDkU", "FGxjArwBq8AYwJwDG4ADpUAcaEAyokABFoYKggABjZJm1", "TAGAcGqsAarAHYSlhgBBcBAACC4CMAAABREWhguAABi6EkV", "G2AwKCuAauAfEpYYAQZAQAAgyAmGuhguAABiYEkU",
  "uC4EwKgqBhMUMAigABiVGoV", "ywBssAYAABREwVAAABFQTBkDY3AAdOgCjQgGVIgAKggGWgABi3pm1", "DoOgWCc8GAAVnclUUEAuAABiUGoV", "NmBzxgAEzBAAATMElMJiwEAuAABh5xpU",
  "G2DnjAAJqCorFnAuAABhYtpT", "b4TBMF8EQIB1KAIuAABhWLoy", "PgnCUWN9gAT+cAFoGg8DD4EzQeygABiaQp1", "N+CcJRY32ABP6QAWgaDwMPgTQeygABiYDp0"]

private def bank272 : Array String := #[
  "1YJgqCoGLgyygABhVGoT", "DgObAMw6COAwAARKBMJ4DY3AAdWgCOBtCAZVCAAqAXgABh6Jm1", "DQ4DmwDMOgjgMAAETgTCeA2NwAHV4AtCAZVGAAqAXgABh0mm0", "1YJgYtbgwXgABhXmoT",
  "B8BYEyAAE5m55wACc8R4ExAAE5UMICAABiYGp1", "HgNYEMA0MA1gML4JiAAJo6mBqKAwGgBiaQp1", "DcDcAUDGAAAEXgRg1jcAB1uAOKKAxoABiXpm1", "dB0BhrngwACsgAAjECYKsbgAOuQBRoQDKrQAFRQCAABh5Jm1",
  "1YJgAAATYXPGAATYWIAABMQbgxQCAABhZmoU", "BrhYUuRi6CCAABg3GoT", "EYBgMAYDAGMGUFLQHMa/CAdfgDqwLNoABi2nn1", "ETAHEwBjBu4AAAI5AjBuAxuAA7BAHGhAMq1AAdWBYgABiaJm1",
  "NiwDiwDMOgAABHYEw6BjcAB2GAKNCAZVuAA2BYgABh3pm0", "BuBEwBxMAYwAAAj0CMBGxuAA7FAHDLA9oABiXpm1", "6CLAOLAMw3oAAAR+BMGNwAHY4Ao0IBlXYACZYGgABh0om1", "bcFwTAxThKLG+wAJgJAA65YGgABhXGoU",
  "NwB0Ax0AxgAABEMBGDcBjcAB2WAOGOANoABiXpm1", "3AGDXPBgAFZGDcBjcAB2aAONCAZWCAAmWWAgABiZJm1", "B0EpsAACs6YKgAAiOAmHQMbgAOzwBRoQDKwwAExwAgABh3Jm1", "uC4Jgc8MAAoQgAAFCFinCUWN9gATAiAB3DJAAABhaGoV",
  "G6GhYOeGAAUYWXKcJRY32ABMCYAFJAAABg0GoU", "DTgGAYAAAJRAyLlECAdqgCAZMoz", "aoGBhMKlECAdrgCAWIoy", "0YCgKBEFQAAdsgCwIBlZoACAVpmR",
  "aoKFgggAVCjQ", "RQGofGAfGAdSGMHd24oIT6OXCS+Apm5yqV", "GqGwBgGBgHHBYMBjBmGoIT6OXCS+ApmZIp0", "BthAwGDAdhiMBoIT6OXCS+Apl2IpT",
  "bIwGjAalhgBBGAQAAgjAOID6OXCS+Apk2EkS", "oZ2AMAKAeZUgUyfRy4+VgkpnXIp1", "bMDQYwDAYIxSAgHc4AimT6OXCVgkpmWLpU", "NcIwAwIwAAAJYqWGAEFIBmT6OXCVgkplyDkT"]

private def bank273 : Array String := #[
  "BlhAYBgYB0dhkMByLPoBoOBjUGp1", "DZCYAMAwMA5gYhgNLPoBoOBi2IpU", "BrAawEYEYAAABSbCQEA7vAFSwmAFABi2LpV", "BRQMAwaYAAAFEUpAQDvEAVLKAFABiYspV",
  "G61wIYBoYBtwAAAEhBUsMAIMwCAAEGYBAAATYbKAFABh5kkU", "DbQRgNGA3QAAAJGCpYYAQagEAAINQDSqAFABhZEkT", "aUBQTAooAA73AE4GBAMrrAAVABg2pmS", "C1gD8FYCPgDj4A+K74AzDikUAKDxj5mqV",
  "Dg2MYAFgDBYA61FgDAwDMSkUAKDxjaMp1", "Bqh5mADgGDgHSOAYMBykUAKDxi2Ip0", "DFwLAGArgGrgHSjiMWwADxj2Ip1", "BOmAAArO3BGAGBGAAAAURUsMAIQQCpKSwADxiyDkV",
  "2w1gWAAACVCAAEEgQwNQABwDACwwIBle4ADKSwADxiZpmU", "G8bg4AAAS4QAAgsCMAAA4CgBxgQDK+QAGSwADxh0omT", "SgGwwFgGFgHUGcFhpYBtgbwdgUigBQBi5oqV", "2wYYSwDSwDI2MWwDQUigBQBiWIp0",
  "EAECYJgcCLhFPKEAABiYqpV", "jA4wNjSMA01gNQSmWAABi4upV", "DAwc8GAAVnVSK8FBSWAABiYspV", "1YG4C4FsA1sA24AlUsMAIUQCAAEKIBAAAToRSWAABh5kkU",
  "a4OgaC8BrwG6ApYYAQpgEAAIUwDyyWAABhWEkT", "GhgBgegfBMbHCAcFQA2AABg4Noy", "BMA3DfAfAAAAlLh/BVLSdABQBi4Lo1", "DZDANDAMAAIfAsAADgyAFcDSdABQBiUomU",
  "BOwMMAMA0AYDDEwDpgQDg2AGViSYAABi5Mp1", "BqQYWAYWAYAAQDAZgAAHB0AI4DAgGWIgANiSYAABiZpmU", "YdIAACk5BjAMBgxhYB1AIBwfADLSZSAABi2LqV", "FEdCwDCwDAAAksCAAEBwGYAAAChCAAOEIARwGBAMsVAAZaSYAABiaJmV",
  "DdQ4DDgMAACTQIAAQJAbBlAAHCMAJQMCAZYuAA6SYAABh4pmU", "pgOmAxUAFQBqAAAHCUAM4DAgGWMgAKmhguAABi4pmV", "VwBiYAJgD0BswFSg2KOAABi5Rp1", "TpgAAKzsYEYCtYRAgHGTAAqaKOAABiYLo1"]

private def bank274 : Array String := #[
  "dgHYB0D3sCpyzZAAApi5wo1", "CdMAABWdfAfAAAAlIKvwVGDZAAApiYMo1", "NlAABKwQwAwBgpdwJjZYQDheAHZAAAph5tpU", "2UAAEtBGAYDDoJjZYQDhiAHZAAAph2opT",
  "G+K9APQHQrGmABBkB9AY3AAcMwAo0IBlk4ACpg4Jmy", "DgYXbhIKCY4AABg6Sp1", "GuBhbhIKCY4AABg5Op0", "bMFQVBMDCY4AABg1GpT",
  "YsAZgxqoB2geYAAQhATBoMAAcOwAqDAgGWXgAIyWYAABiaJmV", "G4sAZgxqoB2geYAAQjATAAAcPQAqDAgGWYgAIyWYAABiUomU", "8BuBhduEKBrgeKDJ4AABiZMqV", "bcEwUwMAAAJkKuDJ4AABh3GpU",
  "aYJ2FG4bHYx4AABg4Ioz", "IwG4chgGhgG4awRwGlAIBxFACINABQBh2IqV", "0oKOA44D3AAACFoCwAAOI4AdABQBhUomU", "Blh6GYGGhHAdQCAcSQAqOYYAABiWHqV",
  "bofYH2B8gAABDEBGAAAcSwAsCAZZ+AAuYYAABh5pmU", "B4DMEmANJgD6Ah4NYJwOwYYAABh5jqV", "GmDwTgc4H8Cpg6YwACdCYYAABhZIp0", "UgAAKSw0EoHKB9AxicgYAABhWIqV",
  "1VoDgTTaClUsMAICYA5QYAABg5EkU", "BYFNz5gAEzBnAAAmYJYHEp4AAFJdMYABMwdBgAABhZGp1", "HAwu3CR1BgAE1BnTAAAVnBHgAABhZyqV", "CwDBdrBtQ6YwACbgsCIAAABhaSp1",
  "GuBhduCs6YwACcg64IAAABg5Ip1", "GzBOeMAAnYIAACdgzAwAAAmUCy4AZmpU", "BthOeMAAnoOi2GHCoAUGpT", "bKChUI8KAVCjS",
  "aMAwVgxsMIBxjACAWroR", "BaAYsALAMNgVKCouusoAApk4tp1", "BowDA1AJMbLCAcZwAiouusoAApkYNpU", "FgBYCU4R8AAKTKcIsb5gAUlsCoVDOsoAApj6Rp1"]

private def bank275 : Array String := #[
  "BosALAKtgVGaOAABh4MpU", "GxgRgRgABFhixswAIsNYRAgHHXAA6OAABhYLoz", "GUDAYMBkeQaWGjAewdvWAABh6Ip1", "BuUDAYMBkeQaWGjAewdvWAABh0Dp0",
  "3KRgNGA8xSwwAgZgCAAEDMAfWAABhSDkT", "WBYFkAwwNQGNwAHHUALDQgGW0gAMvCwADxiYpm1", "NngMAABNFjRgARUFwcMgwAAgdAIwAADjuAHGBAMtrAAfCwADxh0omU", "O8A7BuASwDSwDUsMAIHIAgABA5AEAAApMvDQGgBiWkkV",
  "N0MAABMhY0YAEZBDgMOAwAAghANgAAOPYAXg2BAMtvAAfDQGgBh2pmU", "DlANijYCwDCwDKgPIPLDSwDbAxeCgBQBiUDqV", "LBhuAYSwDSwDAAAKI6pYYAQPwBAACB+AIAABQhF4WAABh6EkV", "G8Y6BicBpwHqpYYAQQQBAACCCALL4WAABhWEkU",
  "a7AOwAi9gVWAABg4wpT", "MYDjAjAWBYKwxzVSWAABi4qp1", "GHOAABNGuA64DY9XA6RwyfWAABi4tp1", "CeLsA7AbGWAACeg9gVOGSWAABiaQpV",
  "aAAAmQvgPgRlgAAn4PwVGSWAABh4MpU", "BrKMAwBC+gJMbHCAcjQAyWAABhYNoz", "RgRgLAsFYY5tgAABh4qp1", "FEZYAAJogAAJogAAi8DZAdkB3BsaYAEG4BsGQNjcAByRAC0IBlwoAC5PgAABh0mm1",
  "nSMmN8YAFZnSMvAABWZ0jLwAAVR1A5gN/LbgAABi5OqV", "xoDAAqirruoBwP5TAAABiYup1", "zZ0jJjfGABXGdIy8AAFcZ0jLwAAVIdgpxTAAABh5IqV", "BzwYABWdY0BgAVISVl2CnJAAABhYop1",
  "NdgHYCMsAAE+GMmNxgAT4ewKpAAABg4wpU", "GuwDsAIrGgwAJiD2BUAZQoz", "Tl8B8AAABMwWNBgATMEAABOYH4KrBQAABhZwo1", "DQAAE0XwHwIywAATUGMmNxgATUGMsAAE6gfgoxQAABhYDpU",
  "DdXwHwHFuF+CpQAABg4Moz", "BnnsAwDBSAAEQwFoFgmNphAOUoAbUkRgAWApj5tqV", "DdwNwFwJwJwJwAAiKA3Cki8AB2Apj2op1", "nTAAAVnWgaA4JCQUsMAINIA5KW8AB2ApjWEkV"]

private def bank276 : Array String := #[
  "wMMDTTMEqIU0wA6gQBjWnn1", "WBYGgaAYEgtnAQDlaAFTTAGgQBi2HnV", "CYJgY0YAETQFzwYABWdYKDUAAcrwAqaIAAQBiUmmV", "G/B8AAAIngNwXAYMaYAEK4BGBwY3AAcsQAtCAZdKAA6IAAQBh5pm0",
  "DQgCAAAEUQHQ0GGNMACFkAmDG4ADlmAFoQDLpwAEQBg0omz", "DQNAUBgYJAQxtMIBy1ADdlgAABh5tqV", "BwcDBoGg1QTHFgAABhZsqV", "BswTBUFQMMJlgAABg1Gp0",
  "CwOA+Az4DOCziy/CgIABi4PpV", "DfCYJgjAACLYDFjZgARbAb4IgQDkTgAb8OAABh4Lo0", "NQIUA4UA7UCTSxKeAABi4nn1", "NGCYKYDpgOYGDCxKeAABiYwpU",
  "YIyYAAKTMFMB0wHMEwYWWJQAABiYwpV", "GjArMFMB0wHMEwYWJQAABh5Qo0", "GAAABSbCsDrA4yYAAKMNhYxZbgAABh4PpV", "aYK2FYHWB0thYxbgAABhYPo0",
  "4BCwsIwAAjSAxY2YAEaQGCCIEA5GoAEQEuAABh4Lo1", "BYGFg4bhxkYAAKzRYx4YeAABh4wpV", "CwMIyMAAFZsHDcOMjAABVGxjwQCAABh4wpV", "LAwVsHDcPXbGPDAAABhZQo1",
  "NmCYJhixWXDAAABg3Gp0", "DUAYGIDYgOIMYNQGNwAHNUALGgwAJjAtCAZeSAA2BSWAABiYpm1", "wUGmBhS1AkxscIBzXADYsWAABh4No1", "LAGYRkxpjAArLGgMACssaMACO4DDAYcBgABD+ATAHAMAAc2QAgAAJnAsCAZeaAA2BOaAABiWpmV",
  "EwFBqrGgMACqIizAlhYkaAABh4Oo1", "LAwc8GAAVndWNAYAFcTFsLGLDgAABhZQo1", "mCYJzwwAClCAAAUoWGAAAChwO4YAAABg6Gp1", "DbCwnPDAAKcPLmJCoAUGp0",
  "bSgoMaDAAnEDEKgIKAVCjT", "BowDAAACIMAsaMACIMA1hACAck8ACAYroS", "GmBgFAtxACAclEACAWLoR", "Bvh4MaYAEA8AQ8BVLDACFSAIAA5KYAFYgFq0wACAVFlw"]

private def bank277 : Array String := #[
  "BowBlYBjYBjAWBjBjB7BhgalhgBCrAEAAIVYAkwHqh2CgABiyDkV", "bKwB4wHAwHYdhsTBqWGAEEQAAgijAah2CgABiRijU", "bIMAYBpLAZ2CgABh4vpT", "Og6BYIwJgpgUsMAIWIAgABCxAFRTwUADxiyDkV",
  "B4eFgMDgMGMGwwpYYAQswBAACFmAOqKeCgABiTEkV", "GuAAACeLnjAAJ4vBxMMKeCgABh5xpU", "bQSyBFmeCgABhYupT", "aMAwKGTGxwgHPkAKgABg4Noy",
  "OBQUNQ5wAASk4LMEM+ygABi6Qp1", "DTgUFDnAABJE4LMEM+ygABi4Op0", "0A0CIJwAASxUEocHxligABjYPp1", "BwHBIbOAACRCxZjghligABi4Op1",
  "NXAAAAkwjAMHGuTGxwgHQMAIhligABiZNo0", "DcgAAAlQzBMFiQAgHQUAJligABh2KoT", "BvKYGBCTGxwgHQcANigABhWooy", "MwNgwzDhCzNMAgABh6RpV",
  "NzA2DDhCzNMAgABh4upU", "N8LEwNMDY4UsMAIFAgABAoGwMAgABhRijT", "DRgGCEWNUvPACRDcGTGxwgHQ8AIgABg4Noy", "0FAwxQ1DsKjKGAADxiUGqV",
  "GrB4Qixql54ASRAAAkjWClhgBDTAEAAIaYAqGAADxhyDkU", "GFDWAbhQkYYZTQDwChi4OpV", "DCwhFjVLzwAkQgAASISYDJgMwMFLDACGuAIAAQ1wB0AAAoiZQwAABh6EkV", "NY4hFjVLzwAkwgAASYSwMsDYYUsMAIbIAgABDZAHVQwAABhTEkU",
  "NuAYBghFjVLzwAkoMIsapeeAEqHJjY4QDo2AEwAABg4Noz", "GjAMDi8uUAIB0dACAYsoS", "Ng2CYJgwsFLDACFwIAAQuBUUE8sAApjRijV", "DYNgmCYMLBSwwAhkCAAEMgZgUUE8E8ABjXijV",
  "B4eFhZrHClhgBDYEAAIbA2CqignggABi3CjV", "BpgAABIhGAYIRY1S88AJeDcGTGxwgHSUAKgnggABiZto0", "BcFwAAASYRgGCEWNUvPACQQMpwixql+eAFJyY2OEA6TgBMUEEAABiZto1", "24AAAJUIwDAAABIYFXKAEA6UgBUEEAABh5MoU"]

private def bank278 : Array String := #[
  "N0AAAJcJgYQixql54ASKBSY2OEA6VgBEXwiYDABj2ooz", "DRFMDA4VKAEA6WgBXwiYDABjWIoS", "0oCgRjcAB0vADjQgGYRgAIiYDABiVpmx", "GlAUCAADpiAHGBAMwlAATABg1JmQ",
  "BgaYGVBMCYGmBrAwpYYAQ8wBM0VQAWChjTEkV", "DYFghgbA2wMAAIGgOiBmiqAAQBi2CjV", "BroFIHSBuBhxZmiqAAQBiYIo0", "GzBMFjGywgHTkAKqAAQBh2qpT",
  "4KBYHNYBtYB2GJpukiAAQBi1mqV", "DVCwjgKAoAAAgqAwgaGkiAAQBiWCjU", "I4DjgOoPgw4MLMU0cAMWChjYOo1", "CECECwjgKAoAAAgyA6IKaWAAQBiWCjV",
  "a8AwDAAAAmw6rBMbLCAdQwA6WAAQBh5tpU", "GyBgYUrhMbLCAdRQA2AAQBhWopT", "14LguAwAACDguDG4ADqOAFoQDMOwAEQBg4Jmy", "B7AGbAYMBwwYwdsYwedYGaR8gFABizmpV",
  "NCwDMYA2wMw8CoDODHA1LDACALACAAEAWAE4OR8gFABiSDkU", "GlgbEDAaSwH8gFABh4Poz", "amB2HgVAcSqWGAEJwEAAITgJwcgFABhRijS", "DoOgjAgwBgUsMAIBEAIAAQCIAfM8AKAkpjSDkV",
  "0Ng2AYKYDpgPfM8AO4ApjWkkV", "Dw8GDCsDrA9RSwwAgFQAgABAKgBV8zwB4Api6EkV", "G7BsFMEAABIQVLDACF4CAAELwEzwB4ApiRijU", "E4DhoA4aAMAACTCYKgeVBQH5ggDVABizjn1",
  "Ddg2CmCAAAkoKlhgBDMBAACGYCFAZggDVABiXCjU", "F4Bl4BzBAwGDAYwGCY6gYABST8zwB4ChjUGqV", "3YNgMBgCgMKAygxSwwAgHwAgABAPgB8zwB4ChizEkV", "BsGwUwOeGAAUxAAAKYwAAErBUsMAIcgIAAQ5AdAAAKMPmeAFABiaCjV",
  "b4eFYOeGAAUISWAAAloKlhgBDsBAACHYDSmeAFABh0CjU", "GgAAScFzzAAJOCwxxMMeAFABhZQoz", "2RcwizFABg4Ooy", "BwMcD4rCGA4YDgAAJDAqWGAEAIBAACAEA2CmhjiAABixijV"]

private def bank279 : Array String := #[
  "GsDAMFhuAeBzGywgHWsAOhjiAABiZtpU", "G4YGHHQTGywgHW0AJjiAABh2npT", "GpBpBgABD4FjcAB1vADjQgGYxgALiAABhYJmy", "KwMwhgxg7BhEBA5JBgAApiZGp1",
  "14PgAACSJhLAcsB5ilhgBAZgBAACAzADthgAApiSDkU", "2YKYIAACTwKlhgBAaAQAAgNANhgAAphxijT", "BhoNQMDDG8A5jaYQDruAExthgAChi2oqV", "GjA3gG3gGAAECQEwY3AAdeQA40IBmNoADthgAChiYJm0",
  "EYBkYBgYBgAASoTDHg3DUsMAIDsAIAAQHYAQAACkoptjgEABi2EkV", "DAMDngwACs6AAEDQEhjcAB19ADjQgGY4gAKm2SAABiYJm1", "DZgpgWDWDgAAJZAqWGAEC4BAACBcA6gAAJsO2SAABh5ijU", "DbCsHDcOAAAlsCpYYAQMgEAAIGQDS2SAABhUCjT",
  "aMAwKLlECAdgwAyAABg4Moy", "wsLYPYOwYRFgzEqAAApiZmqV", "DZgYjggAAJAgKlhgBA+AQAAgfAKkqAAApiRijU", "BgqA4EeANHgDAAAkMCAAEGQEwY3AAdiQA40IBmPoADqkqAAChi4Jm1",
  "EwMRwDBjBwAAEhQFSwwAgjAIAAQRgHQAACiOqTYAABiaCjV", "2wyUDDMOAAAkOAqWGAEEoBAACCUA6qTYAABh0CjU", "bKAACVCMAwYRlICAdjwAzYAABhYspT", "sAAAE5o6PAAAJcKWFmeOYAABh6Qo1",
  "2wAAATRo8AAAkIKWFmeOYAABh4Oo0", "HAMHAMAABPFgAACRgxEBo8Gp5rxoABi4Oo1", "VBUBhoAAEogQAAhOAkgbG4ADsuAHGhAMyLAAVPNaAABiYJm1", "sLAAABNhc8GAAVncAAAk4KWYp5YAABh4Io1",
  "BoAACdDKAACUgjAMGEuUgIB2bAD5YAABhZspU", "BvLKAACVgmBgiUgIB2dADYAABg2IpT", "DdFKAoMhUAAHZ8ALIKwIBmSYACAVJmS", "aMAwWIxsMIB2hACAWroR",
  "MB7A4bhosFQw5JkuNsAQBkZqqV", "DewGwBgGCcAAIo2BYExs8IB2lADJkuNsAQBj5Np0", "OwGwBgGCcAAI42Ep4AAFJLAmNnhAO04AVJMENsAQBj5Np1", "BvYDYAwDBKAAESGwVLAmNlhAO1IAZMENsAQBjZtpU"]

private def bank280 : Array String := #[
  "Ck/A8BgYTgABFh4OCY2eEA7VgBMAyAAQBiWop1", "1X4HgMDCUAAI0PBwTGywgHa0AIyAAQBh2opU", "a8AAAI8M4E4BgAAEPwE4GNwAHa8ALQgGZRgAIyAAQBh5Jmz", "DZAAAERBqCoGAAAgBALG4ADtiAFoQDMpQAEQBg0omy",
  "OwNwVgNWA3CtBEIETZQA+gBjZQo1", "GtgbhoKwGrAcwgIEilQA+gBjWop0", "bcHQDAoKClhgBA7gBQQlQA+gBiWkkT", "jAbYG4IYBoYB1EgIBFgUqAFABi5nqV",
  "D8DYFgGAYJwAAjYO5MbPCAduwA6EqAFABiaNp1", "NBA8HAwMJwAAjoKTGzwgHb0AMqAFABh2op0", "DfgcAAAR8FQUCVjcAB2/ADjQgGZZgAMqAFABh2Jmz", "NsOw6KRCFABg4Ioy",
  "BMBmFsBlgbFIwGoOTaQBmgBjZOqV", "1hbAMYEKAOrAhjXYQDuKAGVABmgBiWnnU", "BpWAa8BjAxQpYYAQQ4AQAAghwAphmgBhWkkT", "JKAOxuAzCipJxIAEABhzmn1",
  "G2EwTBIxs8IB3LADIAEABhWqp0", "BYLQBgKCkYDVgNjXYQDuaAFyQAEABh2nnV", "G1gFgDAYTgABF4EAAAoiTgHMbPCAdzwAiAAEABhaNp1", "bcBwGDE4AARiB1KgOY2eEA7ogBEABg5Np0",
  "acAAAIzAgAASMEAAIIwDSsbgAO6YAcEABg3Jmz", "CwYQNgbYG4UECIQ4NAGgBh5Qo1", "2yBwRgNGA5wAAjcDOmMAAmijGzwgHdcAOgBg2op0", "aFCgGmBpgdFbBoRdlgAABh4Io1",
  "bYTBME6YwACZCjGzwgHdsANlgAABhWqp1", "rALAGAYKQAAj0DOmAAArJDqDAAJsMxtMIB3dADdrAAABh5tqV", "24DgMDCkAAI/AzpgAAKouoMAAnQzG0wgHd8ANrAAABhWoqV", "CdMAABWbgOAwMKQAAiCAzpgAAK4uoMAAnwzG0wgHeEAPjgAABhZtqV",
  "CtwHAYGE4AARDASXXTGAATEGY2eEA7xgBcAAABg6Np1", "NOAAAERQFzxgAEzBAAATMEAACRQIAAQagHlY3AAd5QA40IBmbIACAZpm0", "1QAABEcBc8YABNQVFAAAkcCAAEG4BY3AAd5wAo0IBmbYACAUomz", "NUCgKBIVAAB3pADkKwIBmboACAVJmS"]

private def bank281 : Array String := #[
  "BwsLCywDMGERQdYAf4Api3GqV", "JDkPQbA2wPZhEMAB4Aph6Ip1", "NCCgAAJYmGKWGAEAcAQAAgDgD4AphRijU", "8I2AOYJgjAACKIDWEI4AASIYgQDmtgARAcJFABiYLo1",
  "DATAMwVYA2OPRMA7MkAJFABh5Qo1", "BtUB0AABKhMMUsMAIBoAgABANAGYJFABhXijU", "LCwhQMUDMGAgkKBAAFJU0AFABh5mqV", "2gAAJCCq54YABRHFLDACAiAIAAQEQBmBl0AFABhZijU",
  "FJoAACRggAAFMXPDAAKYsIpYYAQEwBAACAmANgAAAUoVABg6CjV", "arQAAElBJWEUsMAICoAgABAVAGw5VABg3CjU", "G9B0AwKCgpYYAQX4AUEFABg2kkT", "IAIGhYdh1EiECLAA+gBiZmqV",
  "Ng2BYBgGCcAAIxgO5MbPCAcAYAIiRAA+gBi6Np1", "b4eDgYGE4AARlAUmNnhAOAUAGRAA+gBiWop0", "NcHAAAEZwFQUCVjcABwDgA40IBmfYAC+gBhWJmz", "Hg+BgwsOB3AAEABh5OqV",
  "JDQgxikUHAAEABhYuqV", "DQQAQBgSCrAhjXYQDgNABEABg2nnU", "3oOgMGKFLDACDPACAAEGeAFMEABg2kkT", "yDIJgmCxGNnhAOBEAExTkAGgBi2qp1",
  "b8HwVAcAAA4EwAcYEAzQcABU1ABmgBi1JmU", "LB0HQDAUFIxrsIBwKgAiPABmgBiWnnV", "bBsCwDAYTgABHcBAAAKI7MbPCAcC4AIiVABmgBi6Np1", "b4eDgYMTgABHkB1mNnhAOBkAGVABmgBiWop0",
  "Brg4AAAj2AqKAAENYBpWNwAHA2ADhmgBhXJmz", "BASDSDIQQofBAAABh5yqV", "BoQKGoacRFGCBAAABhZxqV", "HwfA8BwHBOAAEQIBtdMYABPHGNnhAOCEAERLgAABh6Np1",
  "NCAIJBQUJwAAiDAM6YwACZCjGzwgHBGADLgAABhWop0", "LALA2AYBgUHUGAATYZjaYQDglABtRTkAGgBjZtqV", "BpwHB4GBhSAAEQ4BdQYABOhmNphAOCcAFRTkAGgBi2oqV", "Dw8HAwMKQAAiJAM6YAACsuoMAAnwzG0wgHBSACoYAGgBh5tqV"]

private def bank282 : Array String := #[
  "PDwcDAwnAACIsAq66YwACYgzGzwgHBWADp/DjoRsCQBlaNp1", "NcHAAAERoBc8YABMwQAAEzBAAATOBAACH0AsrG4ADgtABxoQDNIQAF/DjoRsCQBk5pm0", "bRQAACI8AueMAAmoKipCgABD+AWNwAHBeACjQgGaRgALjoRsCQBj0omz", "BowDAAACJEA2EgsAIBzmwALjoRsCQBj4roS",
  "DTAwJgWSAEA5zoAERsCQBiVmoR", "NUFAFAVSwwAg9QAgADnPgAVLDACCaAKxALYPgAGQBg1Flw", "I4AMAMAYKQEA4NwAdCgB5DDxjYMpV", "BgDgHSBSBtZhgAH0DxiYKpV",
  "DbGOEMA0MA2JSwwAgpgCAAEFMAX0DxhxijU", "NA6PMHAxwOqEkAA0Dxh2oqV", "1wzQ0FWNUs8AIMLGmABBho0DxhUom0", "DBQqDqDzTsLMUFAGgBh4rp1",
  "NsY4uDuDlLDACC2AIAAQWwBsJg1AGgBhWijU", "BKkIqX4YAUmiAABSagqDEfwAGgBh2IqV", "wUqQipfhgBRGiAABREUDFAxgsInwAGgBh2oqV", "wUqQipfhgBTGiAABTHVRgsPQDvwAGgBh3IqV",
  "BhSpCKl+GAFCGiAABQhc8GAAVnVdTCTwAGgBhUGqV", "NlOEVL8MAKMLKcGUUKWGAEIaAEAAIQ0AKcugBg2kkU", "BEBUAwMM4SY2mEA4TwARAAFABhWoqV", "BuhoKsbgAOFEAFGhAM1FAAVABg2Jm0",
  "BcB1wGYQoGxSbhbkgBhaHn1", "GlwHXAZhCgbFJuDkgBhTjn0", "UFgWAYDCwzmNphAOFcAG1AAEABh5tqV", "NcHAwYzhOY2mEA4WQAVAAEABhZNqV",
  "bOBeAysapZ4AQOBY0wAIHA8rG4ADhbAB1EABg3Jm0", "BQNQzCu6dQMAApNoAAYAph2oqV", "aDozCunUDAAKIzG0wgHC+ADoAAYChh3NqV", "HBMGFgUBQKWGAEHkAQAAg8gDqugAEgBhWijV",
  "E4F4DnhgAFCEAAAoQgAAFDBY1SzwAg8CxpgAQeBAAAKOCxuAA4YwAdaEAzVcABcAAABg6Jm1", "G1BkDnhgAFGFlUVjVLPACEQLGmABCIGRWNwAHDKAC0IBmrIACAUmm0", "GjAMFiRAgHDOACAWLoz", "UAzCMMw6tmA4Qs8AYApi5NqV"]

private def bank283 : Array String := #[
  "bMAwTMBswGMDGqWeAELgWNMACFwOdgAYAph0mm0", "sDCYbA2wPDBETMeAAAphzmqV", "bUwWCrClhgBCHAEAAIQ4A+AAAphRijU", "wo08A08AzAQxCzDDgAcgBiYrp1",
  "BtTBYXalhgBCLAEAAIRYAuCrgAcgBh2ijU", "CDExsdW2BzG0wgHDqACIWAEgBh5NqV", "NsDCbA2wMwY1SzwAgGAsaYAEAwFVjcABw7gA2AEgBhUmm0", "w0BBQSQDSQDY1SzwAgKAsaYAEBQFhjcABw8gAgAAFJaEAzW0ABMeAAChh2Jm1",
  "FTBYXYAABRFhSwwAhJgCAAEJMAdAAAKUJhQAABhaCjV", "2rDi71xSwwAhKgCAAEJUAeVQAABg0CjU", "0YBgYsSIEA59IAFQAABg5Loz", "uYwjI9BhSwwAhMgDRIkNAABh4ijV",
  "DQAAE0cwPMD4ELCzHkNAABh4NpU", "kFAoMoOhKIgwINAABh5tqV", "Bs4AAEyEYBgmgAAmECqRTAgHEOACINAABhYsp0", "BQwMGMG4TBh45oNAABh5tqV",
  "Bs4AAE6EwzD8JoAAJ0JGZxoNAABhZRp0", "FLRRAAApIwYwcgmQwGRYkNAABh5tqV", "FEZwAAJiCYZh+AAABQhtzOFANAABhaRp1", "brOAABMwWNjEGWRCNAABg4op0",
  "HBwAAATUEMAMDYFgpAQDiTABMAgAYApiYMpV", "cE4AAE3BDADAmgAAm8DsCwUwIBxKgA+KAAYApiYsp1", "CdMAABWdVAAATiBuC4LAAAIRgLgAAOJcAFgQDNiwAFQAAYAph4JmV", "UwAAAUIc1hSwwAhYgCAAELEAZAAAAphRijV",
  "TBMAwRwZwYwMapZ4AQnAWNMACE4CoMbgAOJsAFQAAYChh0mm1", "FMAAAFKHFBQUsMAIWoAgABC1AHVVAAEgBhWijV", "4+N4NQGgMwY1SzwAhWAsaYAEKwFhjcABxPgA60IBmyYADYADQChh2Jm1", "BTAAABQQcVYUsMAIXIAgABC5AHbAAGABhXCjV",
  "VgAABQwUc8GAAVndcUsMAIXYAgABC7AFl8AAABg0CjV", "aAAAmcCMAwMAAAJ/A2KLECAdA8ACAZro0", "GpCmBhgILJECAdBEACAVmoz", "GjAMFiQAgHFSACAWKoS"]

private def bank284 : Array String := #[
  "FCEWNUvPACUsaGABKfDwMGNUs8AIbgPDG4ADirABaEAzZ8ABUGTwsAQBjZJm1", "TlSEVL+GAFZ2EWNUvPACSLGhgASREBBhjVLPACHICxpgAQ5ASGNwAHFaAC0IBm0IACoIjgsAQBjZpm1", "ExGFgxoDAArOqWGAEMcAQAAhjgCoIjgcAApjRijV", "LAcsBwixql54ASIWNDAAkQmHDGqWeAEPQFjTAAh6AsMbgAOLEAFjQGABVFoQDNpQAFQRHAJzQChkZJm1",
  "LAcsB8cIqXhgBJhAAAkw6YKWGAEPwEAAIfgLAAA4swAdWBAM2nAAVBEcEjQChj2pmV", "ExGFgxoDAAqQkqlhgBDNAEAAIZoA6oIjgkGABjXCjV", "WTHDngwACs6xoDAAqwsqlhgBDPAEAAIZ4AkqgiODQABi0CjV", "GjAMEIsapeeAEhBhFS8MAJCDYkQIB0IwAIiODQABiZLo0",
  "aMAwMaGABIwQAAJGDYilwMgHQlAAuDQABhZKoT", "cBkgdhYOG4c6UAAJzGBjBzBuDRwFABiZxqV", "DTwMYMYPjQpg4wMoPRwFABh4jp0", "+B4BgGCiAACeMg4UAgHGCADchYAABh5MqV",
  "CDZAwMIUUvDACVg0QAAlYNFQCAcYYAMhYAABhWIqV", "DZCEVLwwAloIAAEtBqCoNVLDACBEAqAAA4xQAWBAM25AAdNAABhZJmU", "WBcD0JThFjVL88AKTKcIqX4YAUm0ETi1NAABh6Rp1", "MgmBjQMACiIAABRG0ggwCNAABh4OpV",
  "bYcaEpwixql+eAFMZThFS/DACmMicCNAABhYop0", "LglOEXPUv8wApMpwipfhgBSZThFjVL88AKEMpwipfhgBQhmgAAmYJQZwpoNAABh5Rp1", "GueGAAURVY0DAAowss5UAAJqCoZxoNAABhZwpU", "BoAAAFJlOEXPUv8wApjKcIqX4YAUxlOEWNUvzwApQynCKl+GAFKGRCDANAABhYop1",
  "1VzwwAChCSsaBgAU4eWRCNAABg4IpU", "TsHYNgYYpKgABOwczgZAAAChh6QpV", "NAAAT0Hw8MyRCJAAAChhZwpV", "JUhFS7hgBV4GVJwipfwwAq8DCLGqXngBKIFjQwAJRAiAgwxqlngBBKAWNMACCUAkMbgAONkAFoQDNzQAEQAsAQBh5Jm1",
  "LQLQHgOCQkFLDACGbACAAEM2AFVwABmABh3EkV", "WgWgSAwCAhTh4AWGABh3Hn1", "JgmCY1hhFbAAGABhTmnV", "pgAAApwueDAAKzrGgMACpCSgABD5AFlo8AAABg4CjV",
  "aAAAmkCMAwQixql54AS2BhFS8MAJbA2CLECAdE0ACAZro0", "FIAAE1gQAAE1gRgGCEWNUvPACXQMIqXhgBLoGyU4RUvwwApMQIB0TwAPgDQABhZro1", "Bs4AAE2gRgGBjQwAJfAgAAS+BsVUuBkA6KIAHQABg5KoU", "DXhTAwhFjVLzwAkCAwipeGAEgQGSIEA6KYAHQABg1moz"]

private def bank285 : Array String := #[
  "DTAwY0MACQYCGCyKXAyAdFUADOvAUYBi1GoS", "NUFBjVLPACDkAqWGAEHIBUsMAIa0AIAA6K4AFSwwAgBQArEAtmuAAfAUYBh1Flx", "NooY0wAIOwC7AuvAKpZgA6LIAEDgFWqQC2bIABUYBhVllQ", "DwBjsAY2AZhxmGYY4GGBqWGAENiAEAAIbEAKMB+CjgDABiSDkV",
  "BsQSDAMBpLAajgDABh4vpU", "BIUAAAFJc8MAApIgRZjgDABhaRpV", "GyFCogRZjgDABhYupU", "BvgUBQAABBhUsMAIbkAIAA6MYAFFiAWzjAALgDABhWllz",
  "mA7DsDBMs2MYNSA08DQaABh3CjV", "0wTcJhOxLQaABhUHn0", "GnB4agABAQVLDACG/ACAAOjSABWgPQaABhXFlz", "uBqFgYI3AbcB8SlhgBDggBAACHBADQ4DwAsBhyDkV",
  "DXA4EMDBwSdMYABNGYEA6NoAHwAsBhVmp0", "YGCbhUTnjAAJ44k4EgEABhzmn1", "BYBYAwDBYCCTGywgHIOACoCWAABh4tpV", "B4Hg1zwYABVFUAABMQaGNwAHISADjQgGb+gALgWAABhYpm1",
  "acHg54wACdCAAAnQgAAJmCAAENBUsMAIcsAIAA6OoAElWIBbPUAA2AABg5ll0", "BqgIOeMAAnw8qigABDwVLDACHNACAAOjuABWIBbPcAA2AABgzFlz", "GmBhxQkxscIByHgA2AABg4Noy", "7gDGwDsDBFQOws2O3D8EgDABhxijV",
  "aYdgYIqB2DHalhgBDpgBAACHTAC4cgDABhSDkU", "GyBh4KAAAQOBUsMAIdUAIAA6P4AFFiAWz/AAMgDABhWllz", "BCgGnMSFhhjgdvjwaABiaHn1", "GwoBpzEhYYdvjwaABiTmn0",
  "0ijECMzwaABhYtpT", "MbF4fGYcDAd5B8djLaAABiZmqV", "NAwDsDDNw7CIzuyA7aAABhRijU", "DTDwpQAAhMCpYYAQ8IAQAB0iwAKLEAtoWAAbaAABhZFlz",
  "WMHcFAHnGBxBKAeeFAgAsBiZnqV", "LBOAABNHOxgsMtg2YEA6R4AFQAgAsBh6Lp1", "NcJwAAJ4p2YcJeEwIB0kQAIgAsBhVmp0", "TBzBpgTAmmApYYAQ9IAUEFAcA+gBiWkkV"]

private def bank286 : Array String := #[
  "CwCwLGAAABNhhQDmNlhAOSsAF2+8ogFABj4tpV", "B4Hg3w0AAAE5BVY3AAcloAONCAZxCAAu3wogFABjWJm1", "QBARwAAAnw4mO3wqgEABjYvpV", "HgeAAACQwPgqAAAnoIUBsbgAOTEAHGhAM4lAAXb7yuAABjZJm1",
  "EhIaAABIoEQV1AAAT8FjcAByZgAo0IBnE4AC7fCuAABi0om1", "0AABNQTDwAAATsEAABMIEAAIDgKlhgBD6gBAAHSfAA8qxALaPgAHfCuAABiZll0", "GuKwIaKMKAAECQFSwwAh9wAgADpQgAViAW0hAAKuAABhTFlz", "GrC1CCCuAABhYOoy",
  "LBgwmNjyISD8GAAAph1mqV", "asEwDBYTFhGAAAphRijU", "DDNQAAAlECmgGmgHQwxuAA5PwAUaEAzjMAB8GAAChh2Jm1", "LBMAwWFh2HMWFoAABRHxIAABhaCjV",
  "a4WBhxx8dnFrIAABg0CjU", "NGAYLCdIwACVCRICAdK8ADIAABg4rpT", "LAY8BlgYweeewcGB5ogbgQAABhTmqV", "NFwDsDDPhKA7BwOogMQAABgxijU",
  "bJz7AAJGCxqMG6RgAEjBFgMQAABg4vpT", "BUBgYOYgACciwHoQwAABh5Pp1", "buBAwBpApYYAQA8AEAAdLkACixALacgAEQwAABhYll0", "FJc8MAApLwMTEAATxqSmYEBKQfAwAABhaSp1",
  "arIZMQABMhowAABg5Op0", "ayueMAAmwygAAkOA8OkYABLQTDgwAABg4wpT", "GwbBMAYCwTBgYWAADoApiRijV", "8PCwGBwGDGDsYY2wAATABh0CjV",
  "uC4AAAJGgJQFBqMbgAOVsAHGhAM5PAAdAADABhVpm1", "BCgHCgGAAAmYLnmAASKBmMg7EjAAaABhUHn1", "TsFzwYABWdVUsMAIA+ACAAOmSABRYgFtSQACIAAABg4ll1", "NAAAToQAAE3Bc8YABNwWAAAE9B4dIwACSQOYAZxpU",
  "3lkXPFIdIwACSwKIAYupT", "44FAFAsHTMAAk0DSg2KSA0Dxj4rp1", "DXglAABJkBOA4KoHSMAAk8Dg2KSA0DxjYtpU", "kJCVMAACk0gAAk2AqChVCWEQSA0DxjWoqV"]

private def bank287 : Array String := #[
  "NlPAAAoiqAABJ0B0NC4o0DxhUom0", "wSEgAAAmwqCgAAEPwFSwwAgFoAIAA6a4AFFiAW1XAAMgADABhWll1", "wFgGAYLDHSMAAlcDMbLCAct4APhwAoDxiYtpV", "qCU2AABWdWBYFQAACmLG4ADlxABYaEAzmUABcAAoDxh2Jm1",
  "BgcJQAASlATAw4odIwACWwMxssIBy5gA+NAADxh4tpV", "EpsAACs6AABKcBcHBUlAAAKMLG4ADl1ABxoQDOaQAHQAADxhaJm1", "2oKgmCpZSwwAgG4AIAAQDcAHxgyDkU", "MEzAHMwBgAAJuDSgABAWAVLDACAcgAgADpxgASQPwB72gBiXFl1",
  "E03PMAAkGAzG2cJeAD2gBh6Hn1", "NA4RlgAAnYJgYcTpGAASFAUkBAOnOABMLAGgBh4rpV", "DCU2AABWdAAAT0FzwYABVFUxQAAgRAKlhgBAPwAQAB06QAKxALa0gAHwAGgBhTFl1", "bMEwDBlFClhgBAQQAQAAgIIAKMugBg2kkU",
  "BgpQDpQDc8wACRYDFBlw8CAdO0ADIACOABh1nn1", "0wzDAAATGBoAACBcAqWGAEBFABAAHTvAAmAggChh3ll0", "iYA4mAMw7DMDAijsWgQABSaKAQDp4gAbAANoChiVqqV", "DDMMAABM4EAAAoiMGgABA2AVLDACAkgAgADp5gATBYgFtcwADYAAgChh6Fl1",
  "GsbGAAAmkDqYAABA6AVLDACAlgAgADp6gAWFiAW11AAIgChhWll0", "CkB+wH7AYAAEvwHKQMIUAAApQsbgAOY0AFGhAM6BAATAASwsBiWJm1", "KUwzDAAATaBGFAACCEAqWGAEBPABAAHT5AA6YACOABh3ll1", "GDGxgAAJvA6YFCgABBGAVLDACAogAgADp9gAViAW17AAKgAOABhTFl1",
  "bMEwDBhi4pYYAQFMAEAAICmACSuABg3EkU", "RAaaYAAEnQGYsAAAKSkYAGAChh2nnV", "DAAAAnUDrngwACsrCgABBSAVLDACArgAgADqAgATBYgFtgQACYGAAChh5Fl1", "BhKbAAArOgAAJ3AqtCgABBWAVLDACAsgAgADqBgAWFiAW2DAALgAAChhXFl1",
  "EwTAMGOeGAAUIQAAChCAAAUsHFLDACAtgAgABAWwAdAAAKFA6AAABg6EkV", "DbCwMEc8MAAowsuiopYYAQF0AEAAIC6ACcKATEkU", "Nc8wACU4CAABKcBAAAkRAPQrFwwAZQoz", "DXPMAAlSA0gpMC5EYAYLoy",
  "GjAMFiQAgHNGACAWKoR", "DQDeCwzAwVA3CY2mEA5pQAdCFegfOAQBk2oqV", "0VANKA5g7guCYHBjcABzTgAtCAZ02AAiFegfOAQBkYJm0", "aoWCKDh8SlhgBAaQAQAAgNIANegfOAQBjTEkT"]

private def bank288 : Array String := #[
  "24GAAAg9AKlhgBAawAQAB1FQALwOAQBhXlly", "sLC44JzzAAJTmaGeA4WChjUHnV", "Nmd5gQEkZHeYEBJGYA4BjX4QDmvABeBAOa8AEAACSKlvMgHUZAAmeA4WChizjn0", "C12ANdgDGYAzAwwwY3AAc2IALQgGdSgAOhkgcUWChj4Jm1",
  "wDBdswOeYABIhYY0MEAUWChjUHnV", "GmBhdYQAAEmHM1MEAUWChi3Hn0", "wMJwsIAACVDjnhgAFJwAAAoQ34xwAWChjYnn1", "NMDC6wnPMAAlw4AAAURxzwwACjD4xwAWChi3nnV",
  "04DgmDHPDAAKY62EpYYAQHsAExwAWChiTEkU", "SgGkwBpMAYwDB8HOBmExscIBzegA+M04CAQBjYNo1", "JQH0H0HtwMZYMbgAOb8AFoQDOswAHxigCAQBi4Jm1", "GnAcEwZYSlhgBAgQAQAAgQIAOpigCAQBiXkkU",
  "UFCwQAAApLnhgAFJ4lLDACBBgAgABAgwAQAAChDGOAAQBh6EkV", "BqgoWCK8SlhgBAhQAQAAgQoALLGOAAQBh3EkU", "bcAAAEtBc8wACWgsAABCyAVLDACBDgAgADqYgAXgWIBbbEAAuAAQBhZFlz", "DdDxcAACFsAqWGAECJABAAHUzAAyCxALbZgAEQBg3Fly",
  "oYoShqHEYsGJSbAADxi2oqV", "DfCmDJgRSwwAgRoAIAAQI0AFSbAADxiSDkU", "OCQ5DIcKhixhTYAABi5Qo1", "DXBiw7DkKGNwAHOiADjQgGdigAJhTYAABiYJm0",
  "wkFBiA2IDoAACGUAqWGAECTABAAHU9AAsLEAtt6AAXEqAAChiZll1", "ojYDAYWHYZhKWGAECVABAACBKgA6AAAUIRKTYAABiaEkV", "BuvBgxx8bEpYYAQJcAEAAIEuACyqTYAABhzEkU", "GjAMDBGUgIBzsgAzYAABhYspT",
  "GOUDsw6DCBiY2mEA52wAbePrQOABjYNqV", "NlA2AgiDYY3AAc7oAONCAZ2iAA+PrQOABi4Jm0", "eBhzBmFIAAE8WPBEM8dxgOABjYnqV", "0wwAAEyGxgeDoMJjY4QDnhAB8dxgOABi4No0",
  "kgGMGJAfFIAAE2E4NLozx7AOABi4wqV", "0YMAABOhuhUglyzx7AOABiYGo0", "cZgYZh58VBDhrPrygABj5nqV", "G00AAExBqDqDeBggQNZ9KAABi5Ip0"]

private def bank289 : Array String := #[
  "IRGAAFUTAw6QAAJmCxYSI4sWAABh4uqV", "0wAAATUEYBgEPBJjY4QDntABsWAABhYNo0", "8gGYGChnAecB3BgABABAFSwwAgV4AIAA6rIAFYgFt2QAC4kNAABhzFl1", "HAAABOQXDcMAAAojwAAAUIWLWHDgAABhaQo1",
  "G0AAAJ2DR0epDLljgAABg4Go0", "pAAAUmKAoGHUDAAKCCk6AAABhWoqV", "CkAABREwtYMHUDAAKGCdAd6AAABhXIqV", "KQAAFMWJzwYABWdVxh1AwACig6AAABg0GqV",
  "BpKMGOeGAAUcFxTCUsMAIF2ADRQAZEkU", "C8BcAYBgmxqlzwAi2AsWUTAgHVnAAmJPADABiZLp1", "CdMAABWdeAoCgUsMAIF+ACAAOrSABRYgFt6QADoPADABh2ll1", "MeEYeDCZWCFAaABiZnn1",
  "BOmAAArO4ITAhYloFAaABh0Hn1", "BweAAABRhmD4Jg+BSwwAgYoAIAAQMUAExI4AFjxiyDkV", "UAAAClCYJXAdcBsSlhgBAxwAQAAgY4ANGmJHAAsBiaEkV", "B4Dgc8GAAVx1ZQAAgNgCpYYAQMkAEAAdXMADqxALb5gAExIYAABh5ll1",
  "CdMAABWdkFBzwYABUhJaUAAIDoAqWGAEDLABAAHV1AArEAtvqAAdAYAABhTFl1", "DQAAE6gRgGBiUAAI1gJi5SAgHQaACYAABg5spU", "NuFMDDJQAAjaApSAgHQeACYAABg2IpT", "0oCgQAAdCIAJIKwIBngoACAVJmS",
  "BowDBYjGwwgHQmACAWqoR", "D4JyjBjfYAE1qwAFIEg8Ij4MHxrg+gBjaSp1", "DfgnKMGN9gATWtAAUgSDwiPgHxrg+gBjZDp0", "DVgsgyBjLgHxrg+gBjWopT",
  "OAzCw2gjgMwAACBaAKlhgBA2wAQAB1hQAPGsQC3AoABXxrg+gBjaFl1", "NDgMwsNoI4DMAAAgXgCpYYAQN0AEAAdYcACsQC3A4ABXxrg+gBjTFl0", "DVgtWDDLgXxrg+gBjXopT", "fBTgAATmbnzAAJzxYTEAATk8CRbxrg+gBj5Ip1",
  "B4DWBTANTAOWC2YgACaPwNgag8a4OIsBj6Sp1", "BcBcAYFAYAAAgbgCpYYAQOUAEAAdY8ADqg8aYw+gBj3ll1", "NA0BhrngwACsmAAAQOQBUsMAIHOACAAOsiABVWIBbhEAAqDxrg+gBjYll1", "NWCAAATYXPGAATYQAAExBYMMuDxrg+gBi5opU"]

private def bank290 : Array String := #[
  "NcKlMXGE0FAGgBhXIpT", "DRgYUFBSwwAgdoAIwCGgBg2kkS", "DMDYMMwxCywWhgDABiaRpV", "DcwNgwxCywWhgDABiYupU",
  "NcDBwbA2wMAACWKKWGAEDzABAACB5gAmGhgDABhyDkT", "NGAYIsapc8AIkwDZcEQIB1nwAJgDABhYLoy", "CwCwDCYMAAAkw2ClhgBA9wAQAAge4AKghQAYDxiyDkV", "FgWAwGCwAAAlQ4pYYAQPkAEAAIHyACMCghQPDABi3kkV",
  "ODgwYcaAABLhRSwwAgfYAIAAQPsAEwVUEKADABiXEkV", "GmEoAAJEIwDBJjVLngBE2AbLgkBAOtOABEKADABh5rpU", "NYlAABJhMDCTGqXPACJ0AySAgHWpAAqADABhVmpT", "bSlAUClhgBBAQAQAB1qwAKLEAtxWAATABg2lly",
  "cDHA+DBiWA5YDAAAk4KKWGAEEDABAACCBgAmCgjRuAABiyDkV", "GsDAMFhHge4EgIB1rwAIjRuAABiZrpU", "DcMDDi6CQEA62IAHRuAABh1npT", "NSDSDJVLDACCEgAgADrZgAViAW4zAAJuAABhYlly",
  "I4BmFg4TFhYqByh0ghIABizmnV", "24GPBgw4rQOYEA624AF0ghIABiWrp0", "NsAAAJYgAAS4QAAgwgCpYYAQQ8AEAAdbkADcEghIABh3llz", "CgoGBgxsHsGAABIoFFLDACCIgAgABBEQATBRwuWAABiyDkV",
  "B4Hg0oMoNjLFHSWAABiYtpV", "DbAAACVCAAAni54wACeIAAElBAACDOAKlhgBBFQAQAB1vwANwLEAtx+AAXSWAABh5ll0", "G8AAAS4SUAACTggABBpAFSwwAgi4AIAA64IAHQWIBbkEAAyWAABhXFlz", "BowDAIohkxscIB0sgA2AABg4Noy",
  "rA9BhjY0wi0CBaHIAABiZKp1", "1hQMMVgNWAwAAJRAopYYAQR0AEAAII6ACYaHIAABhyDkU", "BrEoAAJYmBhEIxssIB0vgAnIAABhWrpT", "oMaBhiwawYAAEqgUUsMAIJCACAAEEhABMHKPoAABiSDkV",
  "NUAAAE0VB4N4MAACQwIAAQdQBUsMAIJGACAAOuaABWIBbk0AAqPoAABhzFl0", "bKAACVCMAwa0YxssIB0ygAvoAABhYtpT", "DgMBgYVgNWAwAAJbAqWGAEEnABAACCTgAjBQ7SXAAsBi5EkV", "acAAACbClgGlgGAABJIFSwwAglIAIAA66YAHSXAAsBiTFl0"]

private def bank291 : Array String := #[
  "cBgMDCWAaWAYAAEvgVLDACCVgAgABBKwARgoUBewgFABjZEkV", "DgAAAT4dSwDSwDAAAk0CAAEH8AVLDACCWgAgADrrgAQAACiKxALcrgAFQF9AFABi6Fl1", "GqAAACYgpwGnAYAAEngQAAhAgCpYYAQS8AEAAddkADqsQC3LIABF9AFABiYll0", "sCwAAAFJmDAAAJCgJClhgBBMQAQAAgmIAJgFQAoDxiyDkV",
  "BgYAAAFERgYAAAkOA4pYYAQTMAEAAIJmACMBgFwNFABi3kkV", "YYAAAKYmGaAABIkBRSwwAgmoAIAAQTUAEwVMAqAFABiXEkV", "aAAAmYMoAAJeCMAwAAAJyCS5MbLCAdO4AIqAFABh5tpU", "BqiygAAkECYGFipMbLCAdPIAIqAFABh2opT",
  "GjCqChsKeCsbgAOnsAHGhAM9vAAVABg2Jmy", "BYHDOAYDCkAAI1gJExtMIB0+gA3oOAEABiZtqV", "1wo1AwYNA6QAAjaAzG0wgHT+ADoOAEABh2oqV", "DTgUAAARvAQAAJYyY1S54ARvASoDY3AAdQIAOOAEABhXJm0",
  "uAawDAMHwSDqBgAFJY2mEA6gwAX0NWAABiYtqV", "aA3DTAwCCkAAI5gLqBgAFEZjaYQDqFAB0NWAABh2oqV", "NOAAAEdQFzwwACmOoAAEqGTGqXPACOoDQxuAA6hwAWhAM97AAdWAABhYpm0", "BgRYKEAAFJUYA1GAMYKQAAjuAuoGAAUITg5MLAGgBiWoqV",
  "hhQgAAoiMAwa6gYABRhIY2mEA6iwATkLAGgBiWrqV", "w6hAABTFQUNpAACPYCq6gYABShRjaYQDqNAB0LAGgBh4tqV", "HAAAAUIQAAR9AXPDAAKcIAABThAAAkoMmNUueAEfQHWNwAHUeADjQgGfBgAOhIAABhaJm1", "GqDKAACP4C54YABQQRFAAAk4MmNUueAEfwFjcAB1IgAo0IBnwoADIAABg0om0",
  "BrBgYRCSAgHUmADIAABg2LpT", "uvAMAABOR8AwwMhgDAACFOAKlhgBBVQAQAB1/wAIYGsQC3P4ABFQEAGABiWll1", "GgMOA7DcyowM4NQEAGABh3nqV", "DQcA9gI5UDkwoNjEAGABhWnn0",
  "BBCAwYwbFIAAEyFHUDAAKTJhQAABh1mqV", "BhgwMNwOcAACbDbB0TAgHYHAAms5QAABiZLp1", "BXQAAE6Hjw/DAACFiAKlhgBBXwAQAB2CQANCxALdEgAExhQAABh2ll1", "BaMGMGxqjqBgAFCGRhQAABh5mqV",
  "NlTDMPMJXUDAAKMJhQAABhUGqV", "BowDA54YABShpaQyihQAABg4CjU", "DRgGBRaMkBAOqcAFQAABg4spT", "bBIGDQYxSKAQBmgBiXGqV"]

private def bank292 : Array String := #[
  "bIWgSQNAxYWgMa7CAdVYAJmgBhWnnU", "FFwLAoKDhSAAETYBdQMAApNwMbTCAdVoAMgAGgBhWoqV", "GrAAACJ0AueGAAURVYY3AAdV4AJGgBg0om0", "pAO8DAAAT8F4MYEoDUsMAILiACAAOw2AB8ACwsBhzFl1",
  "NTgOLAMAAEUIBTAwAAJZAmCrG4ADqzABRoQDPpwAGwsBhXJm0", "B4ZBsEeZUwY4GYDwOABh3nqV", "DdoDmDMKw0rDBQPwOABhTjn0", "XgZh0IAAKSYGFGNUueAERcAaQAAJnAzwbHQCAdiMADYABjABh5rqV",
  "F4GAAAmkCAAAUReDGDQAAhmgCpYYAQXsAEAAdiUACAAAUIViAW6lAANgAOABhaFl1", "G5BgAAJrA6yGYAABDPAFSwwAgvoAIAA7E4AFlWIBbqcAAuABg2ll0", "MNgPQMDCkAAIrQDITG0wgHV+ACpLgAABh2rqV", "N6AAAEV4ByDINBjcAB1ggA40IBn2oADLgAABhZpm0",
  "BSRcAwAARYgG3AAACRICuBgAAFFBY3AAdYYALG0IBn24ADbgAABhaJm1", "aqLgGAACLMA24AAASLAVwNxWNwAHWKAC0IBn3IADbgAABhUmm0", "B4LBoaCcTqBgAFJ8LDgAABhZjqV", "BqwTQAATGBc8MAAoiqSsECDgAABg5Ip0",
  "BgOwAAE8gbg7g8wMAAIboAqWGAEGLABAAHY1AAtAsQC3WoABP5AAABh4ll1", "GzQAATOBzzIeDAAAKIuBBByAAABhZNp1", "KQAAFMVgqGGHUDAAKGDt6AAABhXIqV", "pAAAUIXCc8GAAVncx1AwACigq6AAABg2oqV",
  "ayjBjnhgAFHBcUoXFLDACDJgAjBQAZEkU", "YgYgMKBQRBIYOAgHY/AA6BQAgsBiVnnV", "C8AwGAYHgnAAAmKAyUTAgHZBAAmJHAAsBiZLp1", "TpgAAKzoAACY4C54MAAqirQpYYAQZkAEAAdkMADoHAAsBhzFl1",
  "GhoVgjGvwgHW2AC8CAdbYALwIB2RQAKlvMgHZFAA6AQHkABiTjn1", "cfGxINBYw4aAwWGABiXHn1", "D4Bj4BgAAJmgN5iAAAQ8QBUsMAIM+ACAAOySAB1WIBbskAA6A1gGABiWll1", "RkebKyZRroPAGABh2nn1",
  "VAMVAMAABPoHjUGNAQMNAp4aABiYGo1", "B0HQAAAJpgLngwACs7oKWGAEGlABAAHZPAArEAt2eAAdBadAABiYll1", "BxqAAACYICoahsaIEGJFNAABiYGo1", "BOmAAArOgAAJrgKrngwACuOoAAQ+wBUsMAINSACAAOymABEVYgFu0wADoFNAABh2ll1"]

private def bank293 : Array String := #[
  "wDBmueDAAKsLLGLlFCk6fQsAQBj4CjV", "0AABMcBGAYAAAE2wGUAAIpYA2LlICAddoAM6fQsAQBjZspU", "BpIKYGDoLKAAEU0AUpAQDrvABfQsAQBiWIpT", "GgAAingCUBQbgqAADrxABYEAz+UABsAQBhVJmS",
  "DYDwXAMAwSgABHCAdBYJjZYQDrzABU9oAABh4NpV", "G9BsHsHNjVLngBFTAEAAIAcAKlhgBBtQAQAB2XwAMgsQC3b4AB9oAABhZll0", "DAwAACkkdB4fh4AAEASAFSwwAg24AIAA7MIAFYgFu4QAC5ZoAABhzFl1", "NGAYMlAACOcA6CwTGywgHXyADZoAABhYNpU",
  "BYwBgAAFMdg9g2FLDACDdgAgADsygAcUA1iAW7lAAJhpKOAABi4ll1", "CzAMAAAoQ6G+H4eAABAHgBUsMAIN6ACAAOzOABWIBbucAAmGloAABiTFl1", "Bog5gG5gGIcQQcGloAABh4Lo0", "DcAAAApQ3AobB7BsKWGAEHBABAAHZrAAuaCAAsBiTFl1",
  "DoAAACnDoeH4eAABAKgBUsMAIOGACAAOzaAB1YgFu7QAC5poAABh4ll1", "BowDAIuqwTGzwgHYKADpoAABhZNp0", "FIAACnDMEwUgAAKGDSAAEeoB+CY2mEA7BwAb8loAABiZtqV", "HQUIAAKCCxseuCwclRYloAABh5oqV",
  "KYgAAFDBGAYAAACjgzgABHyAdWCY2eEA7CwAVBoAABhaNp1", "DSVRTAwkWcAAI+wC4TGzwgHYaADoAABg2op0", "NAABH6AbguAwxwY3AAdh4ALQgGAAwADoAABg5Jmz", "SAgIUgAATkwMKQAAj/ALhMbTCAdiIAMmgAABhWoqV",
  "hSAABNEwMJ0wAAFZpAACICAIcBzG0wgHYmADoTgAABh5NqV", "+CcAACeIwDArqwTGzwgHYqADOpAAABh4tp1", "CG0gAATITAwnTAAAVxpAACIKALhMbTCAdi4AOpAAABhWoqV", "BOkZeAACszpgAAKzSAABNhMDCdMAABUhpAACIOALhMbTCAdjIAPjgAABhZtqV",
  "CMjAABVFWcAACdCYGDLOAAEQkAdcJjZ4QDsbABcAAABg6Np1", "DQAAE+GMsAAE+EAAEQsAbguAwxwY3AAdjoALQgGAEQACAZpm0", "DRFAABENAHQ0GEoY3AAdj4ALQgGAEwACAYpmz", "BgFYAxWAOKAwrDaA3gQDtFgAfDJyAMPYQBk1nn1",
  "BgTA0wPVwBgAACA1ACpYYAQeMAEAAdo0ACuAsQC3hoAB8MnoAPYQBkaFl1", "aYLBrBtAYAABAbgBUsMAIPKACAAO0eABaBYgFvDwACMnoAPYQBj3ll0", "XAGAwzDGAAAIDkAKlhgBB5wAQAB2kQAJIH4M6AMPYQBkXll1", "aAwY2PWgMAAAgOwAqWGAEHpABAAHaTAArEAt4mAAfBkQAPYQBjzFl1"]

private def bank294 : Array String := #[
  "24LgpxgxrsACbYIACwYZqoAGgBhXIp0", "LgDBKgHKgGMAAAQH4AVLDACD2gAgADtLgAVwPEgLGgBiXll1", "C4Awa54MAArIwKWGAEHvABAAHaZAArgLEAt4yAAfFiQGgBiYll1", "DQGEZGAACs6qYAABAhgBUsMAIPiACAAO02ABaBYgFvGwAD4UAGgBh3Fl1",
  "BcFwTnhgAFCEAAAoQzjBjXYAE2yQAFgwzVAAGgBhaIp1", "G6GhOeGAAUYWWcYMa7AAm2WAA4wmgBg0Gp0", "0YBgYUFBSwwAg+4AKCGgBg2kkT", "WG4GBg4CYBiYBgAAJzOEWNUvngBOVLDACD8gAgABB+QAfF4MBoApjSDkV",
  "GmFhCLGqXngBIsBAAAkWAzhFjVL54AT0EAABPQTAwF4MBoApixijU", "MKGsA6HAwkzxeBAFoChj4OpV", "GFhCLGqXngBI8BAAAkeAkwGTAc4RY1S+eAEwgQAAEwgTAw0AAAoj4vBgDABi6CjV", "1jiEWNUvPACSICAABJEBLAywOcIsapfPACYwIAACYwLDGovBgDABiUCjU",
  "BtwDAMEWNUueAEaEAbIRY1S88AJJgMQIB2rQAJgDABhYLoz", "uC4IzwAATkYBgmxqlzwAjRgDZSbGqXngBJUBmBAO1eABUKYADABiaLp1", "DdDQjPAABNEwMJsapc8AI0oAyTAgHaxAAqYADABh1mp0", "BsZYAAJ46lAUClhgBCCQAQAB2swAKLEAt5mAATABg2llz",
  "awDXgPgwAAAk2A6wHrAcAAAm0DmOANwADxiRijV", "NsIoMoPLQwMDNwADxh5Ip0", "2YJgsJFIUsMAIQeACAAEIPABNwADxhyDkT", "MNBqBgYZN4B0AgHa7AAuAYgAChiVmqV",
  "DRgbwDbwDAAATYVLDACEJgAgADtegATBYgFvPQACYgAChh4ll0", "jAMjAMDAMwAAAlKA48HAAAJ3A4AAAUlBAOQaABiVCjV", "YBgc8GAAVnQAAE+FSwwAhC4AIAA7YIAEhYgFvQQACIBuAABh4ll1", "aMAwGCwawYAACYwOKWGAEIZABAACEMgA6gAAJsJuAABhZkkU",
  "BpgYMOG4ZQqKWGAEIbABAACENgA0puAABhTEkT", "NAwlDUPIjDwOSwADxh6Ip1", "3QMJQ1DyIySwADxh0Gp0", "2YJgxYUhSwwAhEIAIAAQiEAGSwADxhyDkT",
  "YKAAACZC0gG0gGAAAnYIAAQOoAVLDACERgAgADtmgAWFiAW9NAAMigAChh6Fl1", "aYKAAACbC0gGAAAnoIAAQO4AVLDACESgAgADtngAWFiAW9PAAMigAChh3Fl0", "BgGA4AAAE6EAABPwQAAgeQAqWGAEInABAAHbRAAmgbiTQaABiXFl1", "DAwUAAAE+FzwYABWdAAATCBAACB7ACpYYAQikAEAAdtMACsQC3qYABcSWAABhzFl1"]

private def bank295 : Array String := #[
  "DRgGAwmDmDAAATqBxSwwAhFYAIAAQisAHUAABNheRSWAABi5kkU", "GmBgxYdh3CopYYAQi0AEAAIRaADSyWAABhTEkT", "8E4AAE5o3gYyTBFDQaABiYtp1", "GnBcAAACbggAAJpAgABBBgBUsMAIRiACAAO22ABNA1DQaABh3Fl0",
  "BQYMDBhLANLAMAABPoFFLDACEZgAgABCMwAaBFDwAsBiSDkV", "HBcAAACdgueGAAURAAAKIgAAJtAgABBDgBUsMAIRqACAAO2+AB1YgFvXwACIoWAABh6Fl1", "1Q0AAAE9Bc8MAApjqAAAm8CAAEESAFSwwAhG4AIAA7cIAFYgFvYQACoWAABhTFl0", "BtKMAweLRkxscIB28gA2AABg4Noz",
  "KPQP0DjLAABOXBYOug80AADxhaQpV", "DfCYJgwAABMcBIUsMAIR6ACAAEI9AB0AADxhSDkU", "GCoDgR4A0eAMAABO4EAAIJEAKlhgBCPwAQAB26QAJgsQC3tIAB84AAChh5ll1", "cAwDAwMGMGAAAmWA4pYYAQkEAEAAISCADoAABRH2gAABhaEkV",
  "BqgYGGGGYYAACZoCilhgBCQwAQAAhIYAOugAABgzEkU", "Bg5A5AAAAkVAKgoAAAJzgKESWIAAsBiVijV", "CdGAAE+GNGAACiN2TpgABIuAVLoZAO3iABE65KAaABjZqqV", "aGhGjAABTHM0OA7CJL8AaABiZvqV",
  "HBUFQOeDAAKzoAACYYCAAEE6AFSwwAhJYAIAA7eoAHVYgFvdQADJegAABh5ll1", "NjJgAAowssZ4AAJqCYGEQjGzwgHcaADegAABhWrp0", "CkjQHxMgHMgGAAAmOAgABBQgBUsMAISeACAAO3yABMNYgFveQACIAAChhaFl1", "aqNAfEyAcyAYAACZICAAEFGAFSwwAhKIAIAA7fYAFYgFvewACIAAChhTFl0",
  "Y6CjA4wMoMOA2DDmDU1IAABh0DqV", "HhQmnGWAACeg7RlijgAABhYGpV", "BowDAYZhgAAJwgKlhgBCVwAQAAhK4AOtDgAABg5kkU", "CwAAAFJmCYMAAATjASFLDACEsgAgABCWQATAAADxhSDkV",
  "YAAAKImBhjGxgAAJygKKWGAEJbABAACEtgA6YAAABgzEkV", "bGeAACZQIwDAIuuTGzwgHc6ACAYtp0", "CwAgAgShwQMUET4TgAABiaHnV", "BoaEaMAAFEXPBgAFZ2okQiQTgAABh5mqV",
  "EZMAAFMQAACmMZ4AAJrAjAMAAABRwdyY2eEA7owAZJAAABhaNp1", "BsZMAAFCEljPAABNoEwMJFSY2eEA7pQAZAAABg2op0", "DYywAATeBeFUFB8FxBWNwAHdOADjQgGAmwACAWJmz", "RgYImBpgeMEJBuEXAB4ApjVmqV"]

private def bank296 : Array String := #[
  "DTDQGAAACTsAwAACY0AmE4AAAphRijU", "DBw3DUMYmPU08AABiZwo1", "DXBiw7DmxqlzwAjOgCpYYAQm8AEAAdxkADQsQC3zIAB08AABhZll0", "GCgAACM+AKiAaiAYAACbDNjVLngBGfAFhjcAB3YgAo0IBgKUAAys4AAChiZJm1",
  "MAAACiIwAAAShgGw7DgAAEyoBMLQAAChDK2gAABh6CjV", "DWNTAAACUUA8fHAAAJlwCxMugAABg0CjU", "DwGCcLwxK9GgEABiYnn1", "gYRkYAAKztRCGJXYAEABhzmn1",
  "JDjJgAApiSBlAUEh0mWIaA0Dxi4KpV", "kM4BgGBQUFLDACE+gAgABCfQAU2xDQGgBiWkkV", "HAAACNaALngwACuOoAACcgzY1S54ARrQB1jcAB3fgA40IBgLMAA2IWAABh4pm1", "oRkYAAKzoAAI14AueDAAKkJKAAAnYM2NUueAEa8AWNwAHeCACjQgGAtQADegAABhUom1",
  "NjJgAApw8pgYRCTAgHeGADegAABhWLp0", "DAPPIMAAEbMASGAMwAAAT8E4NjcAB3igAsNCAYC5AALmPABmABi1pm1", "KwDYMAAAJVwCrAewAACakAkgaGDhuY8AOABiZCjV", "DcAwDI5MDSwoNj8AOABhVnn0",
  "CAQQwYwbFIAARuQBdQMAApKXKjgAABiWoqV", "Dwzz8PQ2IQYEyjgAABiZwo1", "DRgxg1WHUDAAKYqCjgAABhZoqV", "BqsYZh65jqBgAFCFSjgAABh0GqV",
  "aMAwOeGAAUYWWQxSwwAhSYANFDgAABg5kkU", "XAxAixqlzwAiMwAlAUAAACbwKMbgAO9UAGcIsapfPACbcAtCAYDJAAJgDABhVpm1", "UY1S54ARGoAQgCAAAEcUASgKAAABOIFGNwAHeuADjQgGAywADJQADABh1pm1", "aAAAUcFwVUFAAAIOsAKlhgBCmQAQAB3QwAKLEAt+GAATABg2ll1",
  "wYHAzAAACWsA5AAAJvQDneQaaABg3CjV", "FLBc8GAAVnVVLDACFOgAgADujgAUWIBb8cAAuAABg4ll1", "YNg9gwAARzQBmgOaAwAAE8gdWNwAHe+ACjQgGA0wAC4AAFAph0om1", "GDIBgAAAlxAKgoQAACcMAprgAAsBhVijV",
  "UCBcHPBgAFSElZQAAg9QAqWGAEKjABAAHdNAA6sQC35oABMAAABg6Fl1", "DQAACgwNBK54MAAqwstKAAEHuAFSwwAhUoAIAA7p4AFYgFvzwACATFl1", "GjAMBQqi5TAgHfOACAYsp0", "BIWgWgSQNAxYEMa7CAd9IAIlABmgBiWnnV"]

private def bank297 : Array String := #[
  "OFYBwHAsEYAAR2QBoTGNjhAO+sAExZzQGgBi4No1", "CMjAABWdAABHbAFzwYABVFVhjcAB32gAkGLKAGgBiUom1", "BoVhYIxr8IB33gAvAgHfeAC8CAd1kACpbzIB3WQAJiwgHkABizjn1", "aHHx2SMOBixgOOABi3Hn1",
  "WPgGPgGAACPCAOYgAAAmaA6sbgAO/MAFw2hAMBzgAF7LWAOABi1pm1", "bhGRyqWUamLWAOABiVnn1", "FgAAAKCC8AwDBFjVLngBEqgBshFjVLzwAkDgDECAd2EADq1hgDABi4Lo1", "MKAAAUuBjIwAAVnVBQAACELACpYYAQrkAEAAd2MACixALfxgAFWreADABi2ll1",
  "sBcAxcAwAAR6QBcLAAATVAd5WNwAHf2AC0IBgO8AAvurKAaABjUmm1", "3NQPUDmLHPBgAFSFOVWrKAaABi2nn1", "YAAACnQLngwACs7qpYYAQr8AEAAd2kACixALf0gAFWrWOAABi4ll1", "MAAACnwMZGAACs654MAAqiqSgABCJgBUsMAIWCACAAO7WABWIBb+sAAq1YwAABiTFl1",
  "aMAwY54MAArw8ri4pYYAQsMAGigxYwAABh5kkV", "IyYAAKeCAAAU8EYBgAAAKBgM4AARMYAdymBAOAKABMOYwAABiaMp1", "BsZMAAFAgQhTAwFBZwAAiZQApTAgHAHAAuYwAABh2Ip0", "GgAAiZwAlAUEYKgAA4BIAHWBWBAMB+gAEwAABg1JmT",
  "GjAMAAAI/IAgAAiaQA2DYCqXAyAd3UACAYqoS", "GmBh9gKawCyKXAyAd3cACAVGoR", "1QUJCAWzwBVLMAHd5AAotUgFv+QACAWFlQ", "RgdQCwGLAZgwWB1AIBwEQALhIp8LtGIEOBmWIqV",
  "DQYDSwDSwDsFLDACCIAAQROAAAcBMADIp8LtGIEOBl3JmU", "DBuBgYQAABSWCKkJFPhUGIEOBl5nn1", "a8DwKsMapZ4AQIWNMACBCcDG4ADgLgAcaEAwIWAAZFPhUGIEOBlZJm0", "KBigeIGwYcKAAABSZjZYQDgMgAfFp8LtGIEOBl4NpV",
  "BRAAAojSeAABRF4Hg1hjVLPACFCxpgAQoTgY3AAcBsADjQgGBDwAD4tPhUGIEOBlZJm1", "3U4DgseC4FLDACFugAgABC3QATCtPhUGIEOBk5kkU", "DVBQkkNBSwwAhb4AIAAQt8AFitPhUGIEOBk5EkT", "NkJDGNUs8AIGCxpgAQMFQY3AAcCEACjQgGBFQADPhUGIEOBkXpmy",
  "DUDnA5YD42FD2gPMsYS6nwy8IEOBm5Pp1", "bLAbAgxoYAEkawNjVLPACDgsaYAEHBoY3AAcCUACjQgGBGQACYS6nwy8IEOBmYJm0", "DYAwbwHvAcsBEAIB3kQAPl0SueGQIEOBmYroV", "eB4NMDDkD5A5wgBAO8mAB8uiXU+GQIEOBm1moV"]

private def bank298 : Array String := #[
  "BowMaBgAUx1MFClNBsCAOBjZnn0", "CmA4wNgMDjgMAAAoQgAASoVLDACHggABDwawMAAcC0ADYbAgGBIQAD5dFoNhbAOBlWpmV", "NgUgAAKItgGgeH4bDFhol9oNhbAOBlXoqV", "Gq3AcBwKCgpYYAQvEAEAAIXiADnl9oNhbAOBk3kkV",
  "BQhGAYJjQMACnCAAAU4TDa8vtBsCAOBkaHn1", "1lMDCY0DAAoIIisUvtBsCAOBj0Hn0", "DTAwrwtBsCAOBi4upT", "PDwMGNDAAlINgxqlngBBYFjTAAgsC4MbgAOByABxoQDAloABUWQMZAiAOBk4pm1",
  "BAQY1jQwAJWDwxqlngBBoFjTAAg0DQxuAA4HYAFGhAMCXgAFRdAZAiAOBkYJm1", "MAwMaAwAKzpgoUoYBsCAOBjZnn1", "J0wAAFZ0wMJjQGABVFVilF0BsCAOBj0Hn1", "NAAATYYRYAATYTAwrwl0BsCAOBjZupU",
  "2lYYoQhsCAOBiYOpT", "GjAMBQMaGABIoEoVJS3GQDvXgARsCAOBiVHnS", "BtwMapZ4AQyBUsMAIZAgABCsgBUsMAIYOACAAO9iABWIBcDEAAiAOBhYFlx", "tAGKgHFwBtBjAYSMbHCAcEkACYBEsEhQBjWqo1",
  "ZAmA4FBSwwAh0CAAEOgdAAHBLAAogZgESweABi3JmV", "DXDwYYooOESweABiXmp0", "RgOoEYDMGAAACkzhqXEyAd7kAD44dAeABi4Ko1", "bBsBgYVsRqQdAeABi4vp1",
  "8PDWGKVnAdAeABiXmp1", "BswErg8DDGqWeAEBwFjTAAgOAnAxuAA4KoAHGhAMCkgAEdAeABh5Jm0", "DVghgmg4x4EA74IAEdAeABh1nnz", "DaJDGNUs8AIFgLGmABAsBUGNwAHBZAAo0IBgU0AA+ABg4pmy",
  "HCQYYpoLYOQCEAABh4vp1", "Bs4BhnnEQAgHfHAAiEAABhYroU", "GAAACkmDF4HeBzQKXEyAd8kADIFDQABh5qo1", "TgAAAFETAYM87YAQDvlgAZAYAABhaLoV",
  "BtQasGCadACAd80ACYAABg1moU", "KJBwsPgoMxxwwAABh5sqV", "b4GBhKcIuepf5gBRGhwwAABhZPp0", "BcAAAApJgYUAAAUxiPAwAABhYOpV"]

private def bank299 : Array String := #[
  "BqogwxUpwi56l/mAFCGNfBIABiXmp0", "XAlOEXPUv8wApJgYUpwi56l/mAFGGhSxfBIABi5Pp1", "DVTAwqUixfBIABiZupU", "BoAAACkynCLnqX+YAUxYYqU4Rc9S/zACnDCBfBIABiXmp1",
  "1UlYYoRZfBIABh3GpU", "DYYKEXPY1S/8AJaDCLnqX5gBLQUx4EA774AFfBIABh1nnz", "2GAwY0MACXg+KmKW4yAd+EADIABg1HnS", "wBwDo1BSwwAhWAgABCsBsAABweQAJIGIKggOYABjXpmV",
  "NMHBiwY1SzwAhaAsaYAELQGwY3AAcHsADjQgGBbwACKggOYABi5Jm0", "YAAAKTRCSgABSc4Y1SzwAheAsaYAELwHhjcABwfQAKNCAYFxAAIuAOYABiaJm1", "DWFaM4Y1SzwAhiAsaYAEMQHhjcABwfwAKNCAYFzAAIuAOYABiYJm0", "GjBDBmOCluMgHfrAAuYABhVHnT",
  "gOA4GMokDtA0SEABiXmp1", "BswPA8FgxqlngBDcBY0wAIbgI4DG4ADhCgAc0SEABh3Jm0", "IwHUGIHiBmDAAABSZS4mQDv4gAdLASEABiVGo1", "cGgcDGVtIASEABh3mp1",
  "DZgeDV4GFLDACHoCAAEPQE4AABwiwAOSEABhXpmU", "mA4NDUFLDACH4CAAEPwGlAMAAcI0ACYSAgOGABiXpmV", "BYBghgwAAAojmqW4yAd/kADICBYABh1HnV", "NmBw1sGNUs8AIAwCxpgAQBgE4GNwAHCRAA40IBgYUAAiBYABhZJm0",
  "WAAABSaISUAAKSAAAUIeGNUs8AIBQCxpgAQCgFQY3AAcJMACjQgGBhwADYABg6Jm1", "2wVoZeGNUs8AIBwCxpgAQDgFQY3AAcJUACjQgGBiQADYABg4Jm0", "0YIYIAACQQLi48CAcJcADYABg2Hnz", "FhWFNjRYAE5mIAAnMyAAJDApGeIAYABiXnp1",
  "CweBweCgoccCDANAChiXop1", "BoHAcDDFaqoANAChh4vp1", "BgwEwDEwDY0GABMhxjVLPACBEAsaYAECIB4Y3AAcJ8AC4NCAYGTAAIg5CgYABi2Jm1", "GDATAPRMAwAAE2HFLDACBMAgABAmAeAABwoQALgwIBgZUAAiD8AYABiWpmV",
  "gNAsDQFBQYY0QYAYABh3op1", "WAWAYGFbSkWZQAYABiYvp1", "cGnAwxSvLcgAYABh3mp1", "DdTgw4FBQUsMAIbSACAAENpABpVAAYABhXkkV"]

private def bank300 : Array String := #[
  "0YIYCgzHBS3GQDgFQAEQAYABhVHnU", "EoDSgMGA5wNQkwgAAEZwFJSQFB5QBi3CjV", "CGA4YDmDmDAAAKI2ClhgBDbwAQAAht4AKAgKSDgb5QBjWEkV", "BMEwQkUAAKo6qxoMACdgjAxqlngBBGAWNMACCMAsbgAOFiABMGhAMDSgAFQQAb5QBi2Jm1",
  "FYFYA4GMAwUoMAAS6BeDgBAOFmABUcMFDVABjWLoV", "mCYNcGNBgAT8EYGNMACCcAsaAwAKosbgAOFqABMGhAMDUgAFSwFDVABi2Jm1", "mCYISY0pgAVljQGABWWNBgATCBGBjVLPACCkAsaAwAK4sbgAOFuABMGhAMDVgAFSwUDVABi2Jm1", "JgmCEigABVHVQAAExgRgUsMAIKwCAAEFYBJQABwuQAJgwIBga0AAqCADVABiWpmV",
  "cBhwGxmDGcSlxMgHASgAKjhgoGABi4Ko1", "LCw2hjQYAEzgTBVjVLPACC8AsaYAEF4BY3AAcL0ACw0IBgbEAAqWAoGABiUom1", "sLCEmNKYAFZY0BgAVljQYAE0gTDVjVLPACDEAsaYAEGIBY3AAcL8ACw0IBgbMAAqWCgGABiUom1", "WFhCRQAAqjqoAACawJgSqWGAEGYBAACDMAgADhggAWGBAMDagAFQQAGABh0omV",
  "CwsJCQY0GABNoHGNUs8AINQCxpgAQagFQY3AAcMMACjQgGBtwACooAeABh4pm1", "GCGAoGNAYAFZ1FVLcZAOAvAAVFAAABhVHnV", "aMEMExoMACcQIAACcQIAAEkQHRclAAABg5nn0", "0wjCY0GABOYGYUAACSYCkAUHnz",
  "GqgrGqWeAEHoBUsMAIPQCAAEO6AFSwwAhxYAIAA4DUABxYgFwtQACAYFly", "NY0wAIPwCAAEH4BAACHfACAAEONABUswAcBuAAhwKAXFlR", "NY1SzwAhBAKlhgBCCAfCAVSwwAhx4AIAA4DkABRYgFwuQACAXllw", "RwHBBgYYGpYYAQ5EAEAAIciADYCFiyA6FxCvaOBmWEkV",
  "DIDICgoKWGAEIoBAACEUA6AAOGmABRgQDA44ABsWQHQuIVoOBl2pmV", "eB4BgGBwSA4GNphAOGqABvyyA6FxBgOBl5tqV", "G1BUAwSgSgKsapZ4AQkgEoGNwAHDXAAtCAYHLAANiyA6FxBgOBlZpm1", "aUBQGBgIBAQxs8IBw2QAKyA6FxBgOBk4Np0",
  "MAwfB8AAABSWNAwAKTx4ZSE8CAhQ2eA6FxBgOBk6Qp1", "BpgYBAECpAgmeA6FxBgOBkYMp0", "0ggoCgYYR0MAAgII6FxBgOBj1GoT", "DsB0ZhcFwRBvgeUmhNBcRjIMBzxmYKp1",
  "GzgahYccVBqWGAEKoBAACFUAgADhxgAcYEAwOuAARNBcRjIMBzxl0omU", "BsHIZhcFwRBkY4RChNBcRjIUaOBmYKp1", "LgHAcGZYB5YBrgapYYAQ6cAEAAIdOACwAAAURUJoLiMZBgOBl6EkV", "GtAoKCZwHnAbQKWGAEOpABAACHUgA5qJoLiMZBgOBlWEkU"]

private def bank301 : Array String := #[
  "FJMBgGCdJS8wAhoLGywgHDrAAiDwVgABiWrpV", "KIsGBhvE6Sl5gBDwZAQDgVwAEQAVgABh5rpV", "G2pQFBMI6Kl5gBAIEVgABhVmo0", "mGOwPsDsjRgAApNCAAEzBMPMD1ST1gABizDqV",
  "PBowDBYTpKXmAECgYyYAAKIyAgHAugAJiT1gABiYrpV", "SGsGBhxOkpeYAQOBjJgAApjICAcC+AA6D1gABh5rpV", "GxkwAAUISUAABOQVBQoQj1gABhVCjU", "GwbBkChYUYTwICCwLhkgoFABi4wp1",
  "oaEZMAAFEeg6DWNUs8AIbQCxpgAQ2gHQY3AAcPsAC0IBge8AAuGSFgABiYJm1", "aYDAMFhOipeYAQeBAAAKcMQIBwM4AC5oFgABh5ro1", "NYMDCMmAAChDxOkpeYAQiBjJgAAoIMgIBwNIADoFgABhYrpU", "jJgAApLBgYRkwAAUYeJ0lLzACEwMZMAAFDBkBAOBrAATAFgABhYrpV",
  "DVWDAwpeJ0VLzACFQKixAgHA2gANgABg5Lo0", "3MGAYJ0MAAhcCcKxsMIBxBQANgABg2qoT", "FHkpbsyAhkCeKluzICGQJ4OwICGQLGuwgHEHAAuAgHEHAAqWGAEMgQAAhkD4ABQOBhzjnV", "FhYGBhI56l5gBDYFz8AAhsCk54MAArOgAeABhWnn1",
  "LCwMDCc9jQeABWXPBgAFZc9S8wAh0C5+AAQ6BnPBgAFUVAAOABhXHn1", "CwsDAwmNAYAFUVVLDACHwIAAQ+B210AAABg3nnV", "NzBgGAAABNhY0GABNhnQwACAICAAAnECpcDIBwPIACAZqoU", "1EMDClnQwACAYDMKpcDIBwPYACAWKoT",
  "BrnqXmAEBQFSwwAgKAsapZ4AQBQBUsMAIAoAgABAJQAVLDACHpgAgADgfQAFYgFw/QACAYlly", "UBwGHAZYGwHByJIMyUxU4IAOBl5qqV", "0YBgYnTUvMAIEgJEwIBwQIACMyUxU4IAOBlYrp0", "FJGAYLCdFS8wAgWA0RAgHBBgANkyUxU4IAOBlYLo1",
  "NEFTAwzidNS8wAgaAzAgHBCgAMyUxU4IAOBk1mp0", "g8BgGBidNS8wAgeAkTAgHBDgALgz4xU4IAOBlYrp1", "PDRgGCwnTUvMAIIgKTAgHBEgAIyT4xU4IAOBlaLp1", "0QVMDDOJ01LzACCYDMCAcEWAAyT4xU4IAOBk1mp1",
  "NECUYBgnSwACCoCjGywgHEjAAz4xU4IAOBkWqpU", "GAYI6gDoUAAAguAwwHFgGk6OZSKn8IAOBmaHnV", "ChzwYABWduDYcJEcOZSKn8IAOBl5oqV", "YBgY2dFS8wAg2A0RAgHBJgALhzKRU4IAOBlYLo1"]

private def bank302 : Array String := #[
  "BowDAxOmpeYAQdASJgQDglQAFwwAABhZLp0", "GgAAAKSQYGEpwipfhgBRhnTUvMAIPgMwIBwS4ADoSSAABh1mp1", "0AwDAxOmpeYAQhASJgQDgmQAFxQwAABh4rp1", "GjAMDCs6Kl5gBCMBoiBAOCbAAdAwAABhYLo1",
  "BpKMAwCLOlgAEJQGhS5GQDgnQAEwAABg4KpU", "wIJp+DFMHOWFSAABiZjqV", "DZThFS/DACiIwDBKcIqX4YAUUGdNS8wAhSA3BMCAcFCAA2FSAABh5Lp0", "DGAZgAAAUcGiyA7IDGDY1SzwAgVgCxpgAQKwBY3AAcTkADQ0IBgi0AAmOM8AABiUom1",
  "FAYBgYkJ01LzACFoDswIBwUoACZY8AABh5Lp1", "DWBgGBjWdFS8wAheAqEQIBwU4ADY8AABhYLo0", "qCEZTUvwwApIwZBkAIGAAEDEAZAAAcT8ACwIBgjMAAipoNAABiYJmV", "NKAYBghGU2NUvzwAojCMpqX4YAURnTUvMAIZgMwIBwVYACpoNAABh5Lp1",
  "C4JThFS/DACggjAMEpwipfhgBQIGdNS8wAhqAynCKl+GAFMZgQDgrQAFQQSAABh5Lp1", "rA4RlNjVL88AKGCAAAUGBlOEWNUvzwAoYO0B7QH4bGqWeAEDcAWNMACBuANoGxuAA4ooAFoQDBHIABUEwAAApiUmm1", "agK+HgYAABA5AHgAAcUcACwIBgjsAAqD4AEgBiYJmV", "eBgAAAUoSXisDrA9yEVLwwAlcCAABK4FVQZAAABh0CjV",
  "ChowDAwSzoqXmAEPQFliBAOC1AAVLAAABhYLo1", "bYowDAsLOlgAEPwERVLkZAOC3AAbAAABg5qpU", "YDAMEpwixql+eAFGgZ0VLzACAEA+EQIBwXIACI88AABh4Lo1", "YAAAFERgGBidNS8wAgDAJEwIBwXYAC5I8AABh4rp1",
  "YAAAKY6YGGKzpqXmAEAoBmBAOC9AARA8AABhVmp1", "UIQAACgwIwDAAAAUmBnSwACAcA6pcjIBwX4ACIAAABg6KpV", "1lKFMDCoWdLAAICQCpcjIBwYIACAVGpU", "HAwDBCMpsapfngBSZ01LzACAsAkTAgHBhgAJjgjyAABi5Lp1",
  "aRGdAABREwMMnTUvMAIDQDMCAcGKAA2AjyAABiVmp1", "NCDUYBgnRUvMAIDwCkQIBxXQAIjyAABh2Lo0", "KwNQhJjVMAChDCcosapfngBQhugO6A1g2NUs8AIKIAsaYAEFEAXQNjcABxXwALQgGCUwADIYIlgAApjUmm1", "FQIzoAAKI+HgYKWGAEFMAeAABxYQALAgGCVQADIYIjgEgBjYJmV",
  "HCw4MMzz1iEVLwwAkiAgAASRAVZDBEEAABi0CjV", "0YBgYjOgAAoQzpqXmAEC4BImBAODPAATBEEAABiYrp0", "KTGdAABQQTAwyM6AACjDOmpeYAQMgGYEA4NEABkBEEAABiVmp1", "DVRgGCE5RY1S/PAChgzoqXmAEDYBIiBAODTAAREEAABh5Lo0"]

private def bank303 : Array String := #[
  "CAgmnYI4dxyWA0gABiZtqV", "bGdAABRGM6AACjgjAMDEZ0AAFBBnTUvMAIHwDMCAcGuAA2A0gABh4rp0", "jOgAApjGdAABSQRgGBiM6AAChgzpqXmAEEIBjOgAApMwIBwbIACp4EgABh4rp1", "0lsUYBgYUWdFS8wAgjAKsQIBwbYAD4EgABhZro0",
  "BGdAABRhAAAKTGdAABTQTAwyM6AACjgzpqXmAEEoBmBAODdAAVAEgABhVmp1", "DVaXxTAwyRZ0VLzACCcAxAgHBvgAMgABg1mo0", "BGE5Mb5gAUCBhJjVMACgQIAABSRgGCdLAAIKQCjGywgHF3AAyCmEgABiWqpV", "BkZ0AAFBgTAwzQnTUvMAIKwDMCAcHGAAiYQ0gABi6Lp1",
  "GRnQAAUKBMDDJ01LzACC0AyEwIBwcoACLgJlEgABjWLp1", "1QGAYITlFjVL88AKHAwnKKl+GAFDgZ0VLzACC8AqxAgHBzgALgJlEgABi5Lo1", "FGEYBgJZ0sAAgxAOqXIyAcHSAAuAyEgABiYqpV", "BGagAArOgAAFKEwMGWdLAAIMwCpcjIBwdYADISEgABh1GpV",
  "bGdAABRoHlaFGAYJ0MAAg1AKQAgHGDAAyEgABhWKoU", "BQMAwSjCbGqX54AUmUYTUvwwApM6al5gBBuASJgQDg7wAFxwEAABh4rp1", "aMAwQkxqmABRGElAACiM6WAAQcgEhS5GQDg8QAFwEAABhYKpU", "DAMEowmxql+eAFMZRhNS/DACmM6al5gBB2ASJgQDg8wAEyQEAABh5Lp1",
  "0AAAoiYGEowmxql+eAFCGUYTUvwwAoQzpqXmAEHoBmBAOD1AAdAEAABhVmp1", "bqMAwSnCLGqX54AUYZThFS/DACjDOipeYAQfgEiIEA4PcABEAABg4Lo0", "0JThFS/DACkmBhKMJsapfngBShlGE1L8MAKUM6al5gBCCAZgQDg+QAHQEN7QABi5Lp1", "SEpwipfhgBREYBglOEWNUvzwApwynCKl+GAFOGdFS8wAhDAOxAgHB9gAKjghjQABi4Lo1",
  "DdRgGCEmNUwAKCDCSgABQQZ0sAAhFAKlyMgHB+gALghjQABiZqpU", "FCEYBghJjVMAChgwkoAAUMGdLAAIRwDGE5eAAFJUuRkA4P8ABEcEEAABiZqpV", "NZRgGBjQMACigqLOhgAEJIBVUuBkA4QEABcEEAABh4qoU", "UkAAApQjAMEJMapgAUcGElAACjgzpYABCWAUUuRkA4QMABHQEEAABiaKpV",
  "aAAAURlOEVL8MAKcJgYSjCbGqX54AUkGUYTUvwwApIM6al5gBCaAZgQDhBQAHQEEAABh1mp1", "bqIpgYQkxqmABSwYSUAAKWDOlgAEJ4BUuRkA4QcABEEAABhVGpU", "kISUAAKSAAAUkYBglOEWNUvzwApoMpwipfhgBTQZ0VLzACFEAiEQIBwhIAC5YDQABh5ro1", "DYwnLwAAojCSgABREYBghJjVMACngwkoAAU8GdLAAIUwCpcjIBwhYADYDQABhYKpU",
  "CMJy8AAKYwkoAAUxGAYISY1TAAoEDCSgABQIGdLAAIVQDCSgABSVLkZAOENAATJAAABhYKpV", "BsZ0AAFCElGAYGNAwAKDAjCzoYABCuAVVLgZAOEPAAZAAABg5KoU", "IwnLwAAowgAAFJjOgAAowmBhKMJsapfngBQoGUYTUvwwAoUDOmpeYAQsgGYEA4REAB8AAABg1mp1", "BqsJKAAFKGlMDCU4RY1S/PAChwMpwipfhgBQ4GdFS8wAhbAMQIBwiYACAVmo0"]

private def bank304 : Array String := #[
  "jCcvAACnDCSgABThAAAKSYGEJMapgAUSBhJQAAokDOlgAELoBUuRkA4RUAB8U8IYIABjVGpV", "GxnQAAUEFURTAwY0DAAosCsLOhgAEL4BUuBkA4RcABU8IYIABi1GoU", "a56l5gBDCAVLDACGEAsapZ4AQoQBUsMAIUIAgABAwQAVLDACAbwAIAA4RkABhFS8MAJHQCsQC4zIAB8IYIABiYllz", "1z8AAhjAIAAQxgFjTAAhRgCAAEKMAQAAgYYAIAAQDiABUswAcI2AAnwKtUgFxmwACIYIABh4FlS",
  "BrnqXmAEMoBUsMAIZQCxqlngBClAFSwwAhSgCAAEDFABUsMAIBzAAgADhHQAFYgFxnQACYIABhTFlx", "DXPwACGcA5wKxpgAQpwBpwFMcAUOoAVSzABwj4ACtUgFxnwACIABgzFlQ", "GsbgAONuABAAHG3AAgADhIQAFSzABwkIACAXDjv", "1jcABxuQAJuQAokYAKAVDju",
  "DaAAYKvAAOyoAKAWBkt", "BtCsQAKATBks", "aicAFBZ4AAxqQAKAVAir", "NROFogAKATgiq"]

private def bases : Array ℕ := #[
  0x800080008000040200080280400023050206a2,
  0x40008000040200080280400023050206a2,
  0x8000400040010002000800a0400023050206a2,
  0x20001000000000000400200080080400023050606a2,
  0x800080000080400200080080400023050206a2,
  0x800000000000000000000080400023050206a2,
  0x80000080800400100010500823010606a2,
  0x40000000080000280800400100010500823010206a2,
  0x800080000080800400100030500823010206a2,
  0x40008080020100100050400823010206a2,
  0x10000000008000400080800201001000d0400823010206a2,
  0x800010001001000020100090480823010206a2,
  0x10000004008010000201000b0400823010206a2,
  0x200020000800400020100030400823010206a2,
  0x200008000200020000800400020100030400823010206a2,
  0x20401000400020100010480823010206a2,
  0x401000400020100010480823010206a2,
  0x100000800004000401000400020100010400823010206a2,
  0xc00040002000200020180010400023810206a2,
  0x1000000802000800100080010500023810206a2,
  0x2000800100080010500023810206a2,
  0x8010000800800100080010400023810206a2,
  0x10000000000000400080010000200800d0400023010206a2,
  0x400400080000200200a00b0400023010206a2,
  0x400400080000200200a00b0400023010206a2,
  0x200008000400080004000200a0090400023010206a2,
  0x8000840000800400201800b0400023010206a2,
  0x80800080000800040020080290400023010206a2,
  0x40020080090400023010206a2,
  0x100400040004000400050080030400023010206a2,
  0x40001000020040080030400023010206a2,
  0x80008080400040090010400023010206a2,
  0x800080000080400040090010400023010206a2,
  0x100008000080400050180010500023010206a2,
  0x80002000040008000080400050080010500023010206a2,
  0x2000080000401000020040080010500023010206a2,
  0x80000401000020040080010400023010206a2,
  0x20000000080000000800400100100140421850206a2,
  0x1000040000000080000280800400100100140421050206a2,
  0x800080000200800400100180140421050206a2,
  0x20000800080000200800400100100140421050206a2,
  0x40008000080100100160040421050206a2,
  0x40000080040008000080100100140040421050206a2,
  0x100010008000404020100100240421050206a2,
  0x100040008000400020100100240421050206a2,
  0x100002000100040008000400020100100240421050206a2,
  0x80004000200022100100040421050206a2,
  0x1000800080004000200022100100040421050206a2,
  0x40000000020004000200020100120040421050206a2,
  0x40000080020004000200020100180040421050206a2,
  0x8001000080020004000200020100100040421050206a2,
  0x10000000080018001100801001c0021850206a2,
  0x200010000010080018001100801001c0021050206a2,
  0x400000000400080010001100801001c0021850206a2,
  0x10000400000100400080010001100c01001c0021050206a2,
  0x402000100400080010001100801001c0021050206a2,
  0x10000000040010000100801801c0021850206a2,
  0x10000010040010000100801001c0021850206a2,
  0x200010000010040010000100c01001c0021050206a2,
  0x100010040010000100801001c0021050206a2,
  0x10001008001800110080120140021050206a2,
  0x20001000000408001800110080100140021050206a2,
  0x40000004040008001000110080100140021050206a2,
  0x40001004040008001000110080100140021050206a2,
  0x1000001004001000100080120140021050606a2,
  0x40001000001404001000100080100140021050606a2,
  0x1000000404001000100090100140021050206a2,
  0x4000404001800100080100140021050206a2,
  0x4000404001000100080100140021050206a2,
  0x200000000800080010000220801002c0021050206a2,
  0x400000010000200801002c0021050206a2,
  0x8000400040010000200801002c0021050206a2,
  0x400080200022080100240021050206a2,
  0x400010004000200220080100240021050206a2,
  0x400000004000200030080100240021050206a2,
  0x400020004000200020080100240021050206a2,
  0x20004000200020080100240021050206a2,
  0x400000010001100801400c0021050206a2,
  0x200010000010040010001002c01400c0021050206a2,
  0x100040010001000c01400c0021050206a2,
  0x400040000401100801000c0021050206a2,
  0x100004000400040000401100801000c0021050206a2,
  0x10004000400040000405000801000c0021050206a2,
  0x10004000400040000405000801000c0021050206a2,
  0x100200040004441000801000c0021050206a2,
  0x2004000200040008401000801000c0021050206a2,
  0x80004000200040000401000801000c0021850206a2,
  0x80080004000200040000401000c01000c0021050606a2,
  0x80000000000000000401000801000c0021050206a2,
  0x8000800002002001000c0140040021850206a2,
  0x8000800002002001002c0140040021050206a2,
  0x200200100280140040021050206a2,
  0x100004000100001000200a00100080140040021050206a2,
  0x200100080140040021050206a2,
  0x40001000080400180200100080100040021850206a2,
  0x2000002000800080000100200100080180040021850206a2,
  0x4000010001002001020c0100040021050206a2,
  0x4000010001002001020c0100040021050206a2,
  0x40004000010001002003000c0100040021050206a2,
  0x80002000010001012001000c0100040021050206a2,
  0x80002000010001002001000c0100040021050206a2,
  0x200008000010001000100200102080100040021050206a2,
  0x8000010001000101200300080100040021050206a2,
  0x200004000010001000100200300080100040021050206a2,
  0x200004000010001000101200100080100040021050206a2,
  0x1000100200100080100040021050206a2,
  0x8000040400110010040c21010206a2,
  0x80040008000040400110010040c21010206a2,
  0x800040004001000400050010040c21010206a2,
  0x800080000000800400010010040c21810206a2,
  0x80000200800400010010040c21010206a2,
  0x20000800001000200800400010010040c21010206a2,
  0x10000004080014004400e0010040821010206a2,
  0x10000004080014004400e0010040821010206a2,
  0x400000040400080010004400e0010040821010606a2,
  0x800040400080010004400e0010040821010206a2,
  0x10000000040010000400e00100c0821010606a2,
  0x200010000004040010000400e0010040821010606a2,
  0x10010000004040010000400e0030040821010206a2,
  0x40084040010000400e0010040821010206a2,
  0x40004080014004400a0010240821010206a2,
  0x200200010000010080014004400a0010040821010206a2,
  0x400000100400080010004400a0010040821010206a2,
  0x400000100400080010004400a0010040821010206a2,
  0x800004040010004000a0010240821810206a2,
  0x600010000010040010004000a0010040821810206a2,
  0x8000400010040010004000a0090040821010206a2,
  0x100010040014004000a0010040821010206a2,
  0x40000800001000100c0010004000a0010040821010206a2,
  0x800000010000220d0010040821010206a2,
  0x10000200d0010040821010206a2,
  0x8000400040010000200d0010040821010206a2,
  0x400000040400080010004400c0010140821010206a2,
  0x10000004040010004000c0210140821010206a2,
  0x400080040010004000c0010140821010206a2,
  0x80004000800050000404400c0010040821010206a2,
  0x800040000404400c0010040821010206a2,
  0x20000000004000400040000406000c0010040821010206a2,
  0x40200040002444000c0010040821010206a2,
  0x8004000200040004404000c0010040821010206a2,
  0x80004000200040000404000c0010040821010206a2,
  0x80004000200048000404000c0210040821010206a2,
  0x80040402090090040821010206a2,
  0x10001000080040402090010040821010206a2,
  0x80004000040500090010040821010206a2,
  0x10020004000040400090010040821010206a2,
  0x80008800800400080010140821010606a2,
  0x800080000080800400080230140821010206a2,
  0x1000008000080800400080030140821010206a2,
  0x4000080000400080800400080210140821010206a2,
  0x1000080000400080800400080010140821010206a2,
  0x40001000080000300800400080010040821010606a2,
  0x8000800001008004000800100c0821010606a2,
  0x80800080000100800500080010040821010606a2,
  0x400000400100800500080230040821010206a2,
  0x40000040000400100800400080230040821010206a2,
  0x40000400100a00400080030040821010206a2,
  0x1040000400100800400080030040821010206a2,
  0x20000040004400100800400080030040821010206a2,
  0x4000008000400004011008004000800b0040821010206a2,
  0x800040000400100800400080030040821010206a2,
  0x200008000004000400100800402080010040821010206a2,
  0x8000004000400101800500080010040821010206a2,
  0x200004000004000400100800500080010040821010206a2,
  0x200004000004000400101800400080010040821010206a2,
  0x80010040821010206a2,
  0x4000008040004000400100080210040421010606a2,
  0x20001000000801000400100080010140421010606a2,
  0x100008008000800400100080010040421010606a2,
  0x400400080000800200d0050040421010206a2,
  0x8000000020090050040421010206a2,
  0x200800080008000800020090050040421010206a2,
  0x10000000000000400080010000200b0010040421010206a2,
  0x8000840002000400200d0010040421010206a2,
  0x200800080000800040020190010040421010206a2,
  0x800080002000040020090010040421010206a2,
  0x10008000800800110080090040421010206a2,
  0x800000200100008000800800010080090140421010206a2,
  0x10000100040008008000100a0090040421010206a2,
  0x2000010004000800800010080090040421010206a2,
  0x1004000400040008000500c0050040421010206a2,
  0x8000400020000800100c0010040421010206a2,
  0x10000200800050080210140421010206a2,
  0x40001000040010000200800050080010140421010206a2,
  0x1000100001002000080010080010140421010206a2,
  0x100001002000080010080010040421010206a2,
  0x400080004000800a00502c0021010206a2,
  0x400000400400080004000800a0050240021010206a2,
  0x100400080000200800a02500c0021010206a2,
  0x400080000200800a02500c0021010206a2,
  0x8000800080002000800a0250040021010206a2,
  0x20008000800080002000800a0250040021010206a2,
  0x200004000004080002000801a0050040021010206a2,
  0x400040002001800a0050040021010206a2,
  0x100008000400040002001800a0050040021010206a2,
  0x80010000084080002000800a00500c0021010206a2,
  0x200010000080080002000800a00500c0021010206a2,
  0x8000800008002040800a0050040021010206a2,
  0x1000080008000800008002040800a0050040021010206a2,
  0x10000000008000400088002000800a0050040021010206a2,
  0x10000200008000400088002000800a0050040021010206a2,
  0x4000080008000400008002000c00a0050040021010206a2,
  0x8002000800a0050040021010206a2,
  0x10000000000100800008000405800c0050040021010206a2,
  0x400000000800048000404800c0050040021010206a2,
  0x10000200008000800040000404800c0050040021810206a2,
  0x20000002008000800040000404800c0050040021010206a2,
  0x10000100040000401800c0050040021010206a2,
  0x200040000400800d0050040021010206a2,
  0x80004000200040000400800d0050040021010206a2,
  0x40200040008400800c0050040021010206a2,
  0x400001000200040000400800c0050040021010206a2,
  0x400001000200040000400800c0050040021010206a2,
  0x80004200040480180050040021010206a2,
  0x200800080004000440480180050040021010206a2,
  0x2000000400010004000040280180050040021010206a2,
  0x80200010004000040080180070040021010206a2,
  0x2000000000200010004000440080180050040021010206a2,
  0x2000001000200010004000040080180050040021010206a2,
  0x40000400020004000040080290050040021010206a2,
  0x40000400010004001040080280050040021010206a2,
  0x8000200010004000040080280050040021010206a2,
  0x20000800020002010040480080050040021010206a2,
  0x20000800020002800040480080050040021010206a2,
  0x800020000800020002800040480080050040021010206a2,
  0x1800020002000040480080050040021010206a2,
  0x800020000800020002200040480080050040021010206a2,
  0x80200010004000840080080070040021010206a2,
  0x80200010004000840080080250040021010206a2,
  0x2000021000200010004000840080080050040021010206a2,
  0x2000001000200010004000840080080050040021010206a2,
  0x8000200020002000040080090050040021010206a2,
  0x8000200020002000040080090050040021010206a2,
  0x200008000200020002000040080090050040021010206a2,
  0x4000100020002000460080080050040021010206a2,
  0x4000100020002000040080080050040021010206a2,
  0x200008000080010000400800a00102c0021010206a2,
  0x400004000080010000400801a0010240021010206a2,
  0x400880050000400800a0010240021010206a2,
  0x400080010000400800a0010240021010206a2,
  0x100000040800040000402800a02100c0021010206a2,
  0x400000040800050000400800a02100c0021010206a2,
  0x200008000800010000400800a02100c0021010606a2,
  0x20000000808000800010000400800a02100c0021010206a2,
  0x800010800401800a0210040021010206a2,
  0x8000800010008401800a0210040021010206a2,
  0x200008000080048000400800a0210040021010206a2,
  0x8000200008000080048000400800a0210040021010206a2,
  0x200008000080008800400800a0210040021010206a2,
  0x200008000080008800400800a0210040021010206a2,
  0x400004000080008004400801a0010040021010206a2,
  0x80080004000080008000402801a0010040021010206a2,
  0x80000800080008000400801a0010040021010206a2,
  0x8000040010000401800a0030040021010206a2,
  0x800040010000401800e0010040021010206a2,
  0x20000000000800040010000401800a0010040021010206a2,
  0x40010000401800a0010040021010206a2,
  0x4000080010002400800a00100c0021010206a2,
  0x2000400080010002404800a0010040021010206a2,
  0x20000400080010002600800a0010040021010206a2,
  0x2000020000400080010002400800a0010040021010206a2,
  0x100000800080008000400800a00100c0021010206a2,
  0x80008000400800a0010040021010206a2,
  0x10000010000400080048000400800a0010040021010206a2,
  0x10000400880008000400800a0010040021010206a2,
  0x1080018000100040080080010240021010206a2,
  0x1000020000080018000100040080080010240021010206a2,
  0x80001000020000080018000100040080080010240021010206a2,
  0x40001080008400100040080080010240021010206a2,
  0x1000020001080008000100040080080010240021010206a2,
  0x200000000004001000404802802100c0021010206a2,
  0x400000000004001000400802802100c0021010206a2,
  0x400001000004001000400802802100c0021010206a2,
  0x10000280001000400800802100c0021010606a2,
  0x20000000810000280001000400800802100c0021010206a2,
  0x600010000080001000400800802100c0021010606a2,
  0x20200010000080001000400800802100c0021010206a2,
  0x1200010000100040280180210040021010206a2,
  0x1000028000100040080180210040021010206a2,
  0x1000028000100040080180210040021010206a2,
  0x100002001000008400100040080180210040021010206a2,
  0x80200010000080001000400c0180210040021010206a2,
  0x1000020000180014000100040080080210040021010206a2,
  0x1000020000080014000100040080080210040021010206a2,
  0x1000020000080004400100040080080210040021010206a2,
  0x40040001000014000100040080180010040021010206a2,
  0x2000040001080014000100040080180010040021010206a2,
  0x1000040001000014000100040080180010040021010206a2,
  0x1000024000100040080180010040021010206a2,
  0x2000002201000024000100040080180010040021010206a2,
  0x1000004400100040480180010040021010206a2,
  0x2000002001000004400100040080180010040021010206a2,
  0x2000002201000004400100040080180010040021010206a2,
  0x100020001000004000100040080190010040021010206a2,
  0x8020001000004000100040480180010040021010206a2,
  0x1100020001000004000100040480180010040021010206a2,
  0x200001080020001000004000100040080180010040021010206a2,
  0x8000001000004000100040080180010040021010206a2,
  0x400008000040008001100240080080010040021010206a2,
  0x400001000040008000100240080080010040021010206a2,
  0x1000040008000100240080080010040021010206a2,
  0x8000010000800040001000400800800100c0021010206a2,
  0x40000801080014000100040080080010040021010206a2,
  0x40020800080004000100040080080010040021010206a2,
  0x40080080010040021010206a2]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let text := (if k < 152 then (if k < 76 then (if k < 38 then (if k < 19 then (if k < 9 then (if k < 4 then (if k < 2 then (if k < 1 then bank0 else bank1) else (if k < 3 then bank2 else bank3)) else (if k < 6 then (if k < 5 then bank4 else bank5) else (if k < 7 then bank6 else (if k < 8 then bank7 else bank8)))) else (if k < 14 then (if k < 11 then (if k < 10 then bank9 else bank10) else (if k < 12 then bank11 else (if k < 13 then bank12 else bank13))) else (if k < 16 then (if k < 15 then bank14 else bank15) else (if k < 17 then bank16 else (if k < 18 then bank17 else bank18))))) else (if k < 28 then (if k < 23 then (if k < 21 then (if k < 20 then bank19 else bank20) else (if k < 22 then bank21 else bank22)) else (if k < 25 then (if k < 24 then bank23 else bank24) else (if k < 26 then bank25 else (if k < 27 then bank26 else bank27)))) else (if k < 33 then (if k < 30 then (if k < 29 then bank28 else bank29) else (if k < 31 then bank30 else (if k < 32 then bank31 else bank32))) else (if k < 35 then (if k < 34 then bank33 else bank34) else (if k < 36 then bank35 else (if k < 37 then bank36 else bank37)))))) else (if k < 57 then (if k < 47 then (if k < 42 then (if k < 40 then (if k < 39 then bank38 else bank39) else (if k < 41 then bank40 else bank41)) else (if k < 44 then (if k < 43 then bank42 else bank43) else (if k < 45 then bank44 else (if k < 46 then bank45 else bank46)))) else (if k < 52 then (if k < 49 then (if k < 48 then bank47 else bank48) else (if k < 50 then bank49 else (if k < 51 then bank50 else bank51))) else (if k < 54 then (if k < 53 then bank52 else bank53) else (if k < 55 then bank54 else (if k < 56 then bank55 else bank56))))) else (if k < 66 then (if k < 61 then (if k < 59 then (if k < 58 then bank57 else bank58) else (if k < 60 then bank59 else bank60)) else (if k < 63 then (if k < 62 then bank61 else bank62) else (if k < 64 then bank63 else (if k < 65 then bank64 else bank65)))) else (if k < 71 then (if k < 68 then (if k < 67 then bank66 else bank67) else (if k < 69 then bank68 else (if k < 70 then bank69 else bank70))) else (if k < 73 then (if k < 72 then bank71 else bank72) else (if k < 74 then bank73 else (if k < 75 then bank74 else bank75))))))) else (if k < 114 then (if k < 95 then (if k < 85 then (if k < 80 then (if k < 78 then (if k < 77 then bank76 else bank77) else (if k < 79 then bank78 else bank79)) else (if k < 82 then (if k < 81 then bank80 else bank81) else (if k < 83 then bank82 else (if k < 84 then bank83 else bank84)))) else (if k < 90 then (if k < 87 then (if k < 86 then bank85 else bank86) else (if k < 88 then bank87 else (if k < 89 then bank88 else bank89))) else (if k < 92 then (if k < 91 then bank90 else bank91) else (if k < 93 then bank92 else (if k < 94 then bank93 else bank94))))) else (if k < 104 then (if k < 99 then (if k < 97 then (if k < 96 then bank95 else bank96) else (if k < 98 then bank97 else bank98)) else (if k < 101 then (if k < 100 then bank99 else bank100) else (if k < 102 then bank101 else (if k < 103 then bank102 else bank103)))) else (if k < 109 then (if k < 106 then (if k < 105 then bank104 else bank105) else (if k < 107 then bank106 else (if k < 108 then bank107 else bank108))) else (if k < 111 then (if k < 110 then bank109 else bank110) else (if k < 112 then bank111 else (if k < 113 then bank112 else bank113)))))) else (if k < 133 then (if k < 123 then (if k < 118 then (if k < 116 then (if k < 115 then bank114 else bank115) else (if k < 117 then bank116 else bank117)) else (if k < 120 then (if k < 119 then bank118 else bank119) else (if k < 121 then bank120 else (if k < 122 then bank121 else bank122)))) else (if k < 128 then (if k < 125 then (if k < 124 then bank123 else bank124) else (if k < 126 then bank125 else (if k < 127 then bank126 else bank127))) else (if k < 130 then (if k < 129 then bank128 else bank129) else (if k < 131 then bank130 else (if k < 132 then bank131 else bank132))))) else (if k < 142 then (if k < 137 then (if k < 135 then (if k < 134 then bank133 else bank134) else (if k < 136 then bank135 else bank136)) else (if k < 139 then (if k < 138 then bank137 else bank138) else (if k < 140 then bank139 else (if k < 141 then bank140 else bank141)))) else (if k < 147 then (if k < 144 then (if k < 143 then bank142 else bank143) else (if k < 145 then bank144 else (if k < 146 then bank145 else bank146))) else (if k < 149 then (if k < 148 then bank147 else bank148) else (if k < 150 then bank149 else (if k < 151 then bank150 else bank151)))))))) else (if k < 228 then (if k < 190 then (if k < 171 then (if k < 161 then (if k < 156 then (if k < 154 then (if k < 153 then bank152 else bank153) else (if k < 155 then bank154 else bank155)) else (if k < 158 then (if k < 157 then bank156 else bank157) else (if k < 159 then bank158 else (if k < 160 then bank159 else bank160)))) else (if k < 166 then (if k < 163 then (if k < 162 then bank161 else bank162) else (if k < 164 then bank163 else (if k < 165 then bank164 else bank165))) else (if k < 168 then (if k < 167 then bank166 else bank167) else (if k < 169 then bank168 else (if k < 170 then bank169 else bank170))))) else (if k < 180 then (if k < 175 then (if k < 173 then (if k < 172 then bank171 else bank172) else (if k < 174 then bank173 else bank174)) else (if k < 177 then (if k < 176 then bank175 else bank176) else (if k < 178 then bank177 else (if k < 179 then bank178 else bank179)))) else (if k < 185 then (if k < 182 then (if k < 181 then bank180 else bank181) else (if k < 183 then bank182 else (if k < 184 then bank183 else bank184))) else (if k < 187 then (if k < 186 then bank185 else bank186) else (if k < 188 then bank187 else (if k < 189 then bank188 else bank189)))))) else (if k < 209 then (if k < 199 then (if k < 194 then (if k < 192 then (if k < 191 then bank190 else bank191) else (if k < 193 then bank192 else bank193)) else (if k < 196 then (if k < 195 then bank194 else bank195) else (if k < 197 then bank196 else (if k < 198 then bank197 else bank198)))) else (if k < 204 then (if k < 201 then (if k < 200 then bank199 else bank200) else (if k < 202 then bank201 else (if k < 203 then bank202 else bank203))) else (if k < 206 then (if k < 205 then bank204 else bank205) else (if k < 207 then bank206 else (if k < 208 then bank207 else bank208))))) else (if k < 218 then (if k < 213 then (if k < 211 then (if k < 210 then bank209 else bank210) else (if k < 212 then bank211 else bank212)) else (if k < 215 then (if k < 214 then bank213 else bank214) else (if k < 216 then bank215 else (if k < 217 then bank216 else bank217)))) else (if k < 223 then (if k < 220 then (if k < 219 then bank218 else bank219) else (if k < 221 then bank220 else (if k < 222 then bank221 else bank222))) else (if k < 225 then (if k < 224 then bank223 else bank224) else (if k < 226 then bank225 else (if k < 227 then bank226 else bank227))))))) else (if k < 266 then (if k < 247 then (if k < 237 then (if k < 232 then (if k < 230 then (if k < 229 then bank228 else bank229) else (if k < 231 then bank230 else bank231)) else (if k < 234 then (if k < 233 then bank232 else bank233) else (if k < 235 then bank234 else (if k < 236 then bank235 else bank236)))) else (if k < 242 then (if k < 239 then (if k < 238 then bank237 else bank238) else (if k < 240 then bank239 else (if k < 241 then bank240 else bank241))) else (if k < 244 then (if k < 243 then bank242 else bank243) else (if k < 245 then bank244 else (if k < 246 then bank245 else bank246))))) else (if k < 256 then (if k < 251 then (if k < 249 then (if k < 248 then bank247 else bank248) else (if k < 250 then bank249 else bank250)) else (if k < 253 then (if k < 252 then bank251 else bank252) else (if k < 254 then bank253 else (if k < 255 then bank254 else bank255)))) else (if k < 261 then (if k < 258 then (if k < 257 then bank256 else bank257) else (if k < 259 then bank258 else (if k < 260 then bank259 else bank260))) else (if k < 263 then (if k < 262 then bank261 else bank262) else (if k < 264 then bank263 else (if k < 265 then bank264 else bank265)))))) else (if k < 285 then (if k < 275 then (if k < 270 then (if k < 268 then (if k < 267 then bank266 else bank267) else (if k < 269 then bank268 else bank269)) else (if k < 272 then (if k < 271 then bank270 else bank271) else (if k < 273 then bank272 else (if k < 274 then bank273 else bank274)))) else (if k < 280 then (if k < 277 then (if k < 276 then bank275 else bank276) else (if k < 278 then bank277 else (if k < 279 then bank278 else bank279))) else (if k < 282 then (if k < 281 then bank280 else bank281) else (if k < 283 then bank282 else (if k < 284 then bank283 else bank284))))) else (if k < 295 then (if k < 290 then (if k < 287 then (if k < 286 then bank285 else bank286) else (if k < 288 then bank287 else (if k < 289 then bank288 else bank289))) else (if k < 292 then (if k < 291 then bank290 else bank291) else (if k < 293 then bank292 else (if k < 294 then bank293 else bank294)))) else (if k < 300 then (if k < 297 then (if k < 296 then bank295 else bank296) else (if k < 298 then bank297 else (if k < 299 then bank298 else bank299))) else (if k < 302 then (if k < 301 then bank300 else bank301) else (if k < 303 then bank302 else (if k < 304 then bank303 else bank304)))))))))[i%32]?.getD ""
  decodeSaturatedCell 21 i (bases[k]?.getD 0) text

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 4 k E (witness i j)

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
private theorem page40 : Segment 5120 128 :=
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
private theorem page41 : Segment 5248 128 :=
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
private theorem page42 : Segment 5376 128 :=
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
private theorem page43 : Segment 5504 128 :=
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
private theorem page44 : Segment 5632 128 :=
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
private theorem page45 : Segment 5760 128 :=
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
private theorem page46 : Segment 5888 128 :=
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
private theorem page47 : Segment 6016 128 :=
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
private theorem page48 : Segment 6144 128 :=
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
private theorem page49 : Segment 6272 128 :=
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
private theorem page50 : Segment 6400 128 :=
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
private theorem page51 : Segment 6528 128 :=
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
private theorem page52 : Segment 6656 128 :=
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
private theorem page53 : Segment 6784 128 :=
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
private theorem page54 : Segment 6912 128 :=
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
private theorem page55 : Segment 7040 128 :=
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
private theorem page56 : Segment 7168 128 :=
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
private theorem page57 : Segment 7296 128 :=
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
private theorem page58 : Segment 7424 128 :=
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
private theorem page59 : Segment 7552 128 :=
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
private theorem page60 : Segment 7680 128 :=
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
private theorem page61 : Segment 7808 128 :=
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
private theorem page62 : Segment 7936 128 :=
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
private theorem page63 : Segment 8064 128 :=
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
private theorem page64 : Segment 8192 128 :=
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
private theorem page65 : Segment 8320 128 :=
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
private theorem page66 : Segment 8448 128 :=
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
private theorem page67 : Segment 8576 128 :=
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
private theorem page68 : Segment 8704 128 :=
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
private theorem page69 : Segment 8832 128 :=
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
private theorem page70 : Segment 8960 128 :=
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
private theorem page71 : Segment 9088 128 :=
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
private theorem page72 : Segment 9216 128 :=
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
private theorem page73 : Segment 9344 128 :=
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
private theorem page74 : Segment 9472 128 :=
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
private theorem page75 : Segment 9600 128 :=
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
private theorem page76 : Segment 9728 12 := by
  decide +kernel

private theorem allRows (i : Fin 9740) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append (append (append (append page0 page1) (append page2 page3)) (append (append page4 page5) (append page6 (append page7 page8)))) (append (append (append page9 page10) (append page11 (append page12 page13))) (append (append page14 page15) (append page16 (append page17 page18))))) (append (append (append (append page19 page20) (append page21 page22)) (append (append page23 page24) (append page25 (append page26 page27)))) (append (append (append page28 page29) (append page30 (append page31 page32))) (append (append page33 page34) (append page35 (append page36 page37)))))) (append (append (append (append (append page38 page39) (append page40 page41)) (append (append page42 page43) (append page44 (append page45 page46)))) (append (append (append page47 page48) (append page49 (append page50 page51))) (append (append page52 page53) (append page54 (append page55 page56))))) (append (append (append (append page57 page58) (append page59 (append page60 page61))) (append (append page62 page63) (append page64 (append page65 page66)))) (append (append (append page67 page68) (append page69 (append page70 page71))) (append (append page72 page73) (append page74 (append page75 page76))))))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V}
    (distance : G.dist a b = 4) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (seed : EarSeed G a b 4 0) : Dyadic G :=
  ear_search_conclude (total := 9740) (root := 9739) G
    distance cap floor ordinary atA atB near seed db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.EarDistance4Mask0

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near seed
  obtain ⟨xs,size,distinct,pair,edges⟩ := seed
  have placed : Erdos64BoundedCycles.EarSeed G a b 4 0 := ⟨xs,size,distinct,pair,edges⟩
  exact Erdos64BoundedCycles.EarDistance4Mask0.complete G distance cap floor ordinary atA atB near placed
