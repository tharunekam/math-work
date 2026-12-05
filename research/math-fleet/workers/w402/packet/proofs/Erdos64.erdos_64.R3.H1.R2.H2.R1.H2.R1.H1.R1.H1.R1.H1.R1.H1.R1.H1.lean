import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

namespace Erdos64BoundedCycles.EarDistance2Mask0

open SimpleGraph

private def bank0 : Array String := #[
  "gIcGFGZJU4YYIakaA5kYvqV", "N8PAwGAoMIyjDBDUhQBjXto0", "1cAmAGAcBgwMDBDUhQBi5OoT", "NaAsAwKDGBDUhQBiXEoS",
  "dgAwHYEwDgUkoABKXBw0csIOBQBjaMpV", "34AwPgsCgoocsIOBQBi2LpU", "BowFgLAAABLFjMsIOBQBiYLnT", "BsYCoBKIOBQBh1ImS",
  "aMCgYMMOBQBhWnnx", "a4YiOBQBhWLnQ", "NODjhQBg1qmv", "VgFYCMCjiwsHHH145SFABk5MoV",
  "04DgLAjAy4nH145SFABkZEp0", "eAeBDAZijinjUymFABlXLn1", "B8HwOFhMGmDGMMKOKeNTSFABk4un1", "TBMEYAMAxGFKGYp45SFABk5Qp1",
  "BOmAAArO5gZgBgKsGBgo4p45SFABkZMoV", "BthYTAyhgZMU4p45SFABj5wpU", "BvHFgMCWUp45SFABjYMpT", "G7BsAwYwx45SFABi2JoS",
  "DRgMGOUtCb4A9Qcw5SFABiXrnR", "amBmSFABhWqmQ", "1hjlLQm+APkFFABg1knP", "ODhsBgMCYwwpIeLeABi5OoV",
  "NmAYAwMYMDA/SeLeABjZsn0", "OD4McpaEjvgFJlN8GOUtCd3wCk7AYDAmMCGSeLeABjXEoV", "BqtgYDAmMMGSeLeABi5Mn0", "NmC4GRUtCb4A9hiQAHsLBgYSeLeABiZNoz",
  "2w0GRUtCb4A+hiQAH0OMeLeABh2koy", "NzLeABhVqmx", "M7ADzsAOMCkaAARmjHx8ADxBGCwsJFFNBiCgBj6Mo1", "Dc+AOYCYBeAMOOFFNBiCgBjYMo0"]

private def bank1 : Array String := #[
  "b2B2Ax6QAI4nAICCgBh2Knz", "CDABgGAGawBmsAYwRk+DHKWhP3wCcxgbgcMMSWBgCgBiZOoV", "GmsAZrAGMEYD4qAAJo7gcMMWBgCgBh3so0", "GmsAZrAGMEYGu4HDDBgCgBhYsnz",
  "hsAOGwA4wKRoABHhox8fAA/QRgsLCSwENEgBi6Mo1", "Nh4A5g5gPwDDjiwENEgBiYMo0", "DewOwGPSABEwTgENEgBh2Knz", "UGADIMAMFgDBYAxgjJ8GOUtCfvgE5RgFwOGGJLDwEgBiZOoV",
  "NBYAwWAMYEYB8VAAE0VwOGGLDwEgBh3so0", "NBYAwWAMYEYDVcDhhjwEgBhYsnz", "agRgagRgaGRhK7AgAA5i5nqV", "CwcLBxsHhoi7AgAA5i5tqV",
  "TBcEwXAyaloTfAHtAzIAD2gdMDAQ4SAABh6Np1", "NsNCw0GTUtCb4A94GZAAe8Cww4SAABhWnp0", "BrHKWhN8AfECAAHxAsriyAABg1qmz", "aMAwMcpaE3wB8wIAAIlAscpaE3wB5YDmSAABg4LnS",
  "BqYBwoAAfUCAAHmgOYAXqmR", "GmDHKWhN8AfcCxyloTfAHngKIAWLnQ", "G5CogqIAXKmP", "sAwRMAcTAGUBhwwx4IeETdkWBJlXtp1",
  "GlgE4Bk4BmBQYwwIeETdkWBJk3upU", "BoYGGBqwDg4eETdkWBJkVqmz", "HwfAMGMGuAUFFEnjwia4WBJk2Lp1", "Bowbge4HmAsAAACaOZnjwia4WBJkZLnU",
  "NVAzgM4AsDXwia4WBJj1ImT", "3oPoPYHBETwia4WBJj2LnS", "BsGwTgc4GuBjBjDEnjwia5YBJk2Jp1", "NGBOA04DzAMGOUtCRfAJI5njwia5YBJkZLnU",
  "1MBcDXA8wMzwia5YBJj2qmT", "GqgewMMcpaEi+ASIUTwia5YBJj4LnS", "LDQHAxwNlFLQkXwCU0BAAlOMMGGHbwibqgBJl3tqV", "BscBxwHmBmGHbwibqgBJlVqm0"]

private def bank2 : Array String := #[
  "DAMC4GuB5gMcpaEi+ASxAAAKSxyloSL4BLhzBHNsRAegAtk5rnV", "1MBcDXA8wFQAAJEIAAEhBzHNsRAegAtkZKmU", "DTBoNoPYGOUtCRfAJMLHKWhIvgEjBRNsRAegAtj2LnT", "1oNoPYKVRUQRAegAti3KmS",
  "GvwB8AfANgbAsCwUegAth4Fnx", "bCAiAiA8Hg4OEegAthyknw", "NfAPAPAuBwYYSFtgxhiv", "DQ0Lg9QGwNgWBYDBjQIUeCQBi4sqV",
  "DadgDYA2AFgFgmCYBCiQABh4Po0", "FUIAAKS+AeAeAOA4WFgxIcCQABh3mqV", "DbguBVOA3A3A7ALAYYcCQABhYDn0", "1i4SwDvAYzwPAwMLiQABg5Biz",
  "C1AMsC1ANMCwcMRPCAAWBJiWLnV", "Bs8B2wE8B8wBYBwccCAAWBJh1qm0", "CYBOAZMATgGjATBmCCABYBJiWqmV", "DSUAywEwLBhjlLQkF8AoiiCABYBJh4rnU",
  "wKgMsAqA0wLBjlLQkF8ApLHKWhIL4BTFE1oAABJh2LnV", "BpUBlgFQGmBYKkqJoAABJhXKmU", "dAYMAdAYMAWBYOCInuAJBQBiWLnV", "FUBgwAMAWBYMMcpaEgXwCsonuAJFABiZLnV",
  "FoGDAWgYMAWBYaqie4A8ABh3KmV", "BTsAbAGwFYCwTBMBhCLAACag+4eAABh4Po1", "DgjNQAAVk4N3AXAXAbA2BhhX3AAABhYDn1", "DWGDg4fAPAPAuBwMDCpXAAABg5Bi0",
  "Bs+AeAeBcDhYWDBwWKAYvoT", "G4oERAkCQaFDDEATBiy", "BsQJAkGhRxxigAXkoR", "b0DQNA8HhmBAATDnw",
  "a+AeAeA4Y0KATAhv", "amAwAWplu", "7gDuAXwBGAEYA5tAA6WObwAOlTzbPQmfYyEQwNto1pm1", "B2B2BWAsCwTBcAAA5HeGFPNs9CZ9jIwwNtoXrm1"]

private def bank3 : Array String := #[
  "G5gZgCYAJgGwBgMdLgAdix5o8BoBiZspU", "bsGwCwAsB4DAx0uABxDo8BoBh2EpT", "G+AYHgx2AA5h8BoBhVEmS", "DR4AeAuB0AA6h8M8BoBhYKnR",
  "aSASBoOgAHcIhoBg1GnQ", "I8AjwDuAmwCbAHNoAHCCxzeABwgqeaNBoQBjVpm1", "GYBmA7AWBYEwDgAAHGDrDnsapaE/4BBFTzRYAQBi3rm1", "02ANgNYDWAWC4GOlwAOUFjzRYAQBiZspU",
  "NPAPA3A3AcNBjpcADnBzRYAQBh2EpT", "NcLgcGOwAHSDYAQBhVGmS", "NfgH4A4HQADrBcGOUACFDYAQBhYKnR", "GwgQgKDoAB2gscoAEOEQBg1InQ",
  "HARgRgWD1M0AHeC+AAd4LmsepaE/4BCXNY9S0J/wCAg+cUJBJQBjXLn1", "2wsPggprPABwQLm0ADggTDUJBJQBjVpm0", "2AGAGAYLA9TNABwwL4ABwwLXhQAFJc1j1LQn/AIYuax6loT/gEFB8YagYBQBjWrn1", "BrYAYAYBgsCmKADigQABxQKrnsapaE/4BAhc9jVLQn/AIOCYagYBQBi3rm0",
  "GjgDgQUzQAccCqDFQAgwqgxUAISCagYBQBiZMoT", "EpsAACrDONJOgpn1QAqwypPgAAVYY0k6CmXVACrDBTWeADkgXNoAHJAyekJBJQBjVpm1", "BsAMBsAMAwWBTFABywIAA5YHXPY1S0J/wCHC57GqWhP+AQ0GT0gYBQBi3rm1", "GzgAATxjPAABPEcAcCCmaADmgVQYqAEBBVBioAQ8H0gYBQBiZMoU",
  "Gko4A4DoABzwLHKABAwWOUACAQMgYBQBh4qnT", "GlAUEFM0AHRAqgxUAIKCqDFQAgMCYBQBhYsoS", "GlA6AAdMCxygAQcFjlAAgUCYBQBhWqnR", "GvUzQAdUCpigA6oFQBg1ImQ",
  "2Dh4BQBQNHLCJYteABk2noV", "2CwGAYCgfBaEvgDsgdYY0csImteABkaNoV", "DYCYAwaMAwAADtgXPY1S0J/wCGLnsapaE/4BDwXPY1S0J/wCDQOjlhEseABj4Lm1", "bsFgMAwFAx0uAB3QLDDlhEseABjWHpU",
  "GpgDAUBQOgAHfAscoAEBgWOUACEQNhEseABi2KnT", "amAMCgoMdgAOBAQAAgUCAAEJgREseABiXKmS", "GmBg+AAcGAuax6loT/gEOFzWPUtCf8AgcC5rHqWhP+AQqBseABhWrnx", "aYGAAA4UBc9jVLQn/AICC57GqWhP+AQSBc9jVLQn/AIXA+ABg3rmw"]

private def bank4 : Array String := #[
  "aDYBgMHRY9S0J/wCEvbFaE/gDhwHGGNLHoTP+TgBJl4Po1", "BtgYDA6DGqWhP+AQRfBaEvgDiQHGGLHoTP+TgBJlYtoU", "YEwBgAAAKSAAEMXQADiwFjlAAg4LHKABB4FjlAAh0C5Y9CZ/iABJlZKnV", "NGBMBz2NUtCf8AgQqgADjQFz2NUtCf8AhILnsapaE/4BCIFz2NUtCf8Ah8DY9CZ/iABJk4Lm0",
  "BqYAwAABBhY7AAceAgABCwQAAhMCAAEAQE9CZ/iABJkXqmT", "BqwGAAAQoXQADkQFjlAAhoLHKABCoFjlAAgGAiZ/iABJjWqnS", "BrnsapaE/4BDhfAAOTAXNY9S0J/wCHguax6loT/gELgXNY9S0J/wCAoD/iABJiWLnx", "Nc9jVLQn/AICCAAOVAXPY1S0J/wCAQLnsapaE/4BDIFz2NUtCf8AgOAiABJhXLmw",
  "LAYMcoAEJax7vAAhIAAQMF0AA5cBY5QAIDAscoAENgWOUACBID4QRRNEABJkZKnV", "1MAYAAAgiAAEFBa+gAIIsdgAOZAQAAgUCAAEOgQAAgWAiHpRNEABJkYKmU", "asDHKABDFz2NUtCf8Ag4IAAQxfAAObAXNY9S0J/wCBwLmsepaE/4BD4FzWPUtCf8AgaAnpRNEABJj4Lnz", "DWOUACBC1j3eABAhAACEgugAHOgLHKABBIFjlAAgCAscoAEDwFRNEABJi4qnS",
  "GuexqloT/gELBax7vAAgwtfQAEGEAAc+AuexqloT/gEFgXPY1S0J/wCAYC57GqWhP+AQRAdEABJh4Lmx", "NpdFY7AAdCAtCigqYLJg2qmQ", "BQKA0AoDQPgfBYWDEoB4AJBh5wpV", "2YDBYDBYHoD0AQJAABhYEo0",
  "2gkDoCQOgfA+CwsGJAABg4GpT", "CwMMAMDMeA6TUAHUgM4BgYCLSWAABiaNp1", "04MYBgTfNaEvgDqwGoGGLSWAABh2qp0", "0jJAyQMAAdaA6gFAoSWAABhYrmz",
  "EwHDgHMEwBgIlSOoWAABiZpqV", "0MAMAUCM1AB2IDcBgYOoWAABh4tp0", "DMAhwAyHADAAHZgNlAoSHIWAABiYrm1", "TgAATIdmAAAAojMAYG4G4BwVJoWAABh6Rp1",
  "NnAAAmw2GtgMHQdAoVoWAABhYvp0", "NpRgGB6A9AhFQAdyAqDBi2AABg4Noz", "BMUDTbMUABOWPm1S0JH+ATnYNgMDBhwxQAABh4sp1", "DYya/UABNGMmPc1S0J3+ATRjLAABNGMnPY1S0J3+ATRdgOwJgmAwoywAATcExQAABhYwpU",
  "1rxQAE8WPc1S0JH+ATx1c9jVLQkf4BPF2A7AmCYDCkVQAABg5Qoz", "CcteKAAmQse5qloSP8AmQgAAJkLnsapaEj/AJkL4HwWFgxAAAJ2CIAAABg5wo1", "0AABNGMmv1AATYYyY9zVLQnf4BNhjLAABNhjJz2NUtCd/gE2F8D4LCwYjLAABPQZAAABg4GpU", "G6teKAAnQse5qloSP8AnQ0r4HwWFgxeKAYMoz"]

private def bank5 : Array String := #[
  "Br8AfAPwB8A2BsCwLBQtAAth4loS", "BsICIEICIDweDg4QtAAthykoR", "DXwDwHwDwLgcGGFhdAAthRhiw", "U8Hg8HgOA4WFgwpsgTfAJBj4wpV",
  "C4Lg0cBwHAcOwCwGGFHATfAJBjYjoV", "BrFx8BwfAcB4HgYGFxdgTfAJBjZhi0", "hYBsAWAbANgNgmCYDCMmAACk6LGwb4B5JkYwpV", "SpQAAKzs4BwTgHA2BsCwLBWBvQb4B5JkYjoV",
  "BBKlAAAqiSBEBIEQCwDYGwbAYEHovQb4B5JkZxqV", "BrGNAoNAoPB4ODgrovQb4B5Jj5Fp1", "YYODh4PB4PC4HAwMLdF6DfAJBjZhi1", "Bs8Hg8HhcDhYWDBwUt6DfAJBi5Qo0",
  "G4oESAhICGhQwxaDfAJBiTBiz", "NkBCQENCjjjFDfAJBh4Eoy", "N0KNCh4PDMCDfAJBhzDoR", "GvgHgPgHgOGWLIABgzAhw",
  "10AA5OAWOwAHJwCmAwAWplv", "GqQKmAwAWIlO", "BqwYAWJlt", "GrAAUDlM",
  "G4AUHkr", "BsBsDwDgPgOCwvAr0haxjIVqnBl6Op1", "NbAbA8A4D4DgsLwL0haxjIVqnBl2jn0", "Bp4B4DWAUhaxjIVqnBlWrnT",
  "xgOMD+D4HB7myjBbEq/8ATlYFgsDAsCnPSFrLIVqnBl5Qo1", "N+D4HBsBzxgAE0VgsDAsCvSFrLIVqnBlXNn0", "BvwfA4NgarBYGBYFSFrLIVqnBk3tnT", "BtwXAzAOGVrLIVqnBkYsoS",
  "G6Gg2BQlrLIVqnBkWFoR", "FgFgcwEYExMFgKigj+N1l8NVYtn6QpV", "aWAWBzARgTEwWDigj+N1l8NVYtnZso1", "GnAcHYEwWWHCgj+N1l8NVYtm5wpU"]

private def bank6 : Array String := #[
  "DTgODsCYLLDQkAAth2Eoz", "NCwALACYBkIgARYYwPgkAAthWKoS", "IwMOADgCwCgRJgDAcU8SgAAtjZQqV", "DVYBWAKBMsAL8GU8SgAAti4IpU",
  "WGQUAcFAGmAMChhhjimm8AFAtj5JqV", "DewOwDgjAYU0ygAAti4JpU", "EWANFgDMBgAAAKSAAAUxsKdoigAAti6QpV", "EWAcWAZgMEpwj4AAURlOEfAAChDYWygigAAtiaRp1",
  "GxYBxYBmAwasthSgigAAtiYFpU", "FJmCYEYAMCEcAAJCDMDAYGKOAAAtiZso1", "1WYJgRgAwAAAJGDMDAYKOAAAth5MoU", "DbCwTAGCEcAAJKDYYMOAAAthYMoz",
  "2wsEwBgcWwwYtg4soS", "EwFgFgcwEYEwiB2BuaDCgABi6Mo1", "bYHAcHYEwWcOaDCgABiYFp1", "bYHAcHYEwWcaDCgABh2Fo0",
  "NmALAAsAJgGQiABFIGMD4DCgABhWKoT", "BeUdGcF4HA4SW+HfSwABjYFqV", "3hcBcAYPAYDCTw6iwABiYBi0", "aMEwTAjABgTBg6iwABh4Moz",
  "+gPQIRYAATkAABOVwFwPg8HBzQ7gABJizBi1", "M1A1AOCOBwlBbFRTT/AETwFJ36HEAABi4lqV", "GkQiwAAniAAAni0DQGAQCFBgxKuaHEAABiZhi1", "aMEwTAjABgSmtioJj/gCKYCxCLAACZCYaHEAABh4Mo0",
  "NGCYJgRgAwJhlMHEAABhYsoT", "wAAATmwsEwBghFgABMwbGNGiwABh6Mo1", "wAAAJozBMCMAGAAAAmoMxpg5okAABh5soV", "aYAAAJ42FgmAMEIsAAJuDYxokAABhWFo0",
  "DTAlsLBMAYJFsYkAABg2FoT", "ayAyBcFwfB4YMKATAhy", "azAMwEYAoKGAsEAYKmR", "a2A2BMAwOEAVGmQ"]

private def bank7 : Array String := #[
  "GpgGGQiAjcBi3Lmv", "GrAwgjcBh1lmu", "aKAgjcBh0mlt", "BTAYiAdMBsMAagGB5dpgaMBmHMbghagDgBi5yqV",
  "BrDAHUDDAGRgHWITBuBhmGUAhagDgBiZEp0", "BpGAcRgHZQFBPA8GXBagDgBhzDpT", "BtlBdoBoGWICgDgBhTAhy", "aMDMA4XBg4DgBg3snR",
  "BDAGQwB+HwXgHBYShngQANtjaPp1", "aQwB+HwXgHBYShngQANtjYOpU", "aeAeAFgBngQANti3Mnz", "ODADwYAwYDBgNwbAjJ8GuWxKv/AE5LAsDCsUMEAANtjYtoV",
  "DYMA4MA3B8pAAE0VgLAsDCUMEAANti3upU", "NgwDgwDcNVgLAsDCMEAANtiZOnz", "BhpgaYGYe4C4FINmtiVf4Ajw0nIACPC2A2AWBQgIzwAAti6Fp1", "axrBrB9A0AIAQPA8BwUIzwAAtiXlp0",
  "DfQLQLQPQHwa5bEq/wBEwQAARMGjgOBjUzwAAthxhiz", "OgqCoOg8HAIBDwcOMKBQ0zQAaBi5kqV", "N+C4Lg+AIBAoKHgeDMg0zQAaBiTDp0", "GgQGIGIAEBaAaBmamWAABhTAhz",
  "BtwXAzAOD4NctiVf4AjYODgWAABg3snS", "G3BzAOGi4OAAYLmx", "G6HYFCFAAVlmw", "mB5ogaYGkYHdyG0Gx524pos1CQcBkZyqV",
  "GsYBkQGoMYB5d3RlhzGpos1CQcBj5Rp0", "GgwG0EDAYQBgbhRxmhos1CQcBjYkpT", "0MDtAMDqDgODHgs1CQcBizDoy", "N6DQVA6A4LAIA1CQcBiTAhx",
  "sAsCGAJgKwmBg1JPCG4HFgtlaNpV", "DSwCwIYAmArCYGJJPCG4HFgtk5roV", "04DgjALAuLDJPCG4HFgtkZtpU", "DTgOCMAsC4sPCG4HFgtj1koT"]

private def bank8 : Array String := #[
  "BvMBzAKwDUADegSYBbSgAgoPgBg1pmy", "CwooA6KAMMDJgUMMMkkWwICQBjZKqV", "NjAjAuBckq8ANBASYCRbFgABiWqpU", "7wDbgG4AoEzwAs+AaT5CFgABi4Ip1",
  "CrAOrAMwpTbDSAAojthFQHSSCFgABiaQp1", "bVgHVgGYWthFQHSCFgABh2opU", "JgmAGAAAAKTGA2CQAEqGMBgY9JoAABh5roV", "2YFZgBgIwAAAJcMYDAxJoAABhZLm0",
  "NsLAMCYGwSAAkIMwYZoAABg2roT", "BthYBgTAYswYYAYLmy", "BcCQXAWCQ+DwWBwsLgsLYAAgti6Sp1", "DVwJBcBYJD4PBYHCwsLYAAgti5Fp0",
  "RgRgTcA0DQJfgBbEAhwCggoHAAti3In1", "CwCwLgngJ4CYHPYABEoFQQ0PAAti3Mn1", "ZgZgSwLAmAGArKK2Kcl/+AIwQDaCghJgAAti4un1", "GwbBa4OCqwDBrKK2Kcl/+AIwwDKCGgAAtiXFn1",
  "a2A+A2B+A+BcDgWAWAwyngCGgAAth5jpU", "a8EQPACBEGhQcBwYkGgAAthTDpT", "DQIDoAIBUDoDgzDFtgzAhy", "0WAFgBgMIhcHAtg3snR",
  "NRgMwAADZQGMDoWtg2plw", "DRwDBhCgtg2FnP", "DQwMtg1EmO", "Dw8DAYFDCMYpwwwdwjrQhgC5m4uqV",
  "DVgWAYFBjhwjDB3COtCGBJl3Eo0", "DSYAwOBhijB3COtCGBJlZPoT", "0sBhQzJ3COtCGBJk3koS", "3hhh3COtCGBJk2LnR",
  "CsArAWD4YAAjPHCjhg2UXHp1CGBJn3soV", "NgNgTAYaGAcHBYFKOGDZ3Hp1CGBJnZPoV", "GoGoBwawwo4YNncetCGBJm2LnV", "BpYBYBwTjgACJDwww4YNncetCGBJmZto0"]

private def bank9 : Array String := #[
  "acBwKBGYIdjsHgBjWsoz", "GmFgAACNDjgwwdjsHgBi4Mny", "bUHK1AA0CAXNYlXwA6QTsHgBh1pmx", "BvCUZngBg2snw",
  "BwHAWBMGXFhSP4Q7HI0AW5l5kqV", "FhYTBowZMGFSOCHY5EgA5k6Rp1", "G8cWBgljFOCHY5EgA5kYtp0", "N2DYDDMoQ7HIEABjWqoz",
  "aYMNetiVXwBBhOBhg7HIEABi4Mny", "GzA4MMHIEABh3Lmx", "BuNetiVXwBDhUMEABg2Enw", "FwFwLCYPAwOCccUBDQBxjWkpV",
  "BpYBYEYHHDigIKABiWroU", "Ng2AwDAhJQAApJwcWFOOOAKABiYNpV", "bsGwGAYCpwcWFOOAKABh5NoU", "BpgYNetiVXwBBhDAa9bEqvgCEgsMOAKABhYsnz",
  "BswBgAABChAACFgsMKABg4Lmy", "DHgw162JVfAEOEwa9bEqvgCGgqGZayzeAABi4sn1", "G2AYAwAABAQQAAh4JwMMWWYAABh4Lm0", "GtgDgJlgBf8A2YAABhXIpT",
  "D4AwMY4UCDpy4AsBAGzTBoABiaSp1", "Br4AwMY4UCDpy4AsDAGzTBoABiZGp0", "BgWAYNetiVXwBCQQAACktetiVXwBA4HYGGLWaIAABiYsn1", "BpYEwKgABCwQAAgkDYMMWaIAABh4Lm0",
  "EwGAwYwxRiWCBoABi6NoV", "bYMGCZlKWCBoABiZtoV", "WFhMGgABAIEAAIPAnAwwpZ4AABh4Lm1", "NmC4GyWxKr4AgMDIgAIDAgAAJiCS1Z4AABhZupU",
  "NsNBslsSq+AIFAyIACBQJi14AABg3HpT", "GtetiVXwBA4EAAIHA2KwwAWLnS", "BrDXrYlV8AQSBa9bEqvgCFwNGYAWsnx", "BqwuQtGYAXrmw"]

private def bank10 : Array String := #[
  "IwBoYBpYB2wYbijhYEABi3Lm1", "mAaMBpwHwMHt4xuKOGgABiVpm1", "GxgYwYYHYwdYGsGnCoHKOGgABh5Rp0", "G2MHDAcYHmBzB+DDGOGgABhYwpT",
  "BsMBxgYwd2DEmgABg4Ooy", "sCsDrA2FDMowRQNHgBi4Pp1", "GxMAcTAGAABJHhhgRQNHgBiWLnU", "MI4DjgPcDsAAACk44MMCCGAHgBiZsn1",
  "DagGDGD7AVagAbNALmsSr4AdKAiGAHgBh1pm0", "BsoHKB9B8JRmGAHgBhWsnz", "YCgMKA1QPGvWxKhfAE5UMwwEAEABh5sn1", "DZgDgMOA1wNwYYEEAEABh3Lm0",
  "DQoDCgPGvWxKhfAE8VDMEAEABhYMnz", "HAYcBgAASMHGGJNKBoABiWLnV", "TAHAYcBrgegAAJogAAJsLgwxJowAABh5rm1", "BrAoGKBtBtetiVC+AJ4tetiVC+AJ0NGZowAABhWsn0",
  "NFAxQNoMl5aMwwAABg3rmz", "BqMB2Lf4HwbBsCwUAYloS", "BqYHYIAQeHg4UAXFoR", "aBAQgQgfB4ODgwkKARhiw",
  "OBLsGA4GAODAPDAPYDDLaY4BPQANtk4ppV", "BrHMBugXLAbGWBsbhaY4BPQANtkZFqV", "G2FglgGyAx/B4ODgY4BPQANtjzBi0", "UNQ2LmA7LA2Nwq0xwCahQAtkXFqV",
  "BYWAwcJYB6x/B4ODgYQAABRHTHAJ2AAtj6Bi1", "N44MCE4DzCAQooYtTHAJ2AAtjXBi0", "1+AHgB4DsDYFgWCYCwHAJ2AAti5Qoz", "bCASASB8Hg4OFgJ2AAtiYFoy",
  "CkCGAMwyMAyMA7jA7BjB0DrgPQANtk4Jo1", "DaDAOECGA4YDsMDuw8DrgPQANtkZxqV", "BgYMIYBjwFrgHBsGwLBohrgPQANtj6Fp1", "awxiMBkgW0Ch4eDhrgPQANtjTFp0"]

private def bank11 : Array String := #[
  "BpwHA6AKAKB8Hg4OAki9aABizBiz", "qgOqA6GA4wOMDsYO+MhDRJF6twBJk5kqV", "DWGMRgO/DwcJLRJF6twBJkXFp0", "DTgODj4PAwtRJF6twBJj3Biz",
  "YYxMDELUPDwcJLRJF75gBJkaFp1", "1hjEwMQUPDwcJLRJF75gBJkWlp0", "DTgODhQ+DwcDCpRJF75gBJj3hiz", "IYGCGAYoFzEAATmb1sSoXwBOVzSrwA0LAGaABoWAJg6JIvRgBJkzFp1",
  "GGMRgO6CAAJo0etiVC+AJo+Hg4U6YAACsxhaJIvRgBJk5lqV", "YYxGA9uYgACeM3rYlQvgCePh4OErKaJIvRgBJkaFp1", "acBwcAAAJkIAACfC162JUL4AmQ/B4ODgYQAACag6JIvRgBJj5hi0", "GqCgQyiKEAhRQxOKJIvRgBJjWhiz",
  "b+A+A+BcDhsGwMDCvBIvRgBJi4joS", "0ECIIg0KPDwyQvRgBJiTDoR", "DegaBoPg8My4XRgBJhzAhw", "NWxKvADRsAQwAABzMAxgBJhXKmP",
  "OwOwLgUFCK36AB85immlPHI8Atk3no1", "BoYBgYHgODXy4AD0VybwBb2AOmlPHI8AtkZtpU", "GjAwwkFDXy4AD8VybwBb6AOlPHI8Atj2mpT", "1IEga/AAPIVPHI8AtjVnmy",
  "Ngt+gAewreoAHsL0ADSUAXPYlXwA56AfHI8Ati1pnx", "NgNgdgTBxCAAPoXubBbEq/wBGc8YopY9e8AtlWEoV", "0LAAsAhgHuoAD+Fr3cAB/CtyVeAGlIAuQAHQQCYopY9e8Atk2KnU", "HwfAmAMDEIAA8QXQFAAKTZnjFFLHo8Atk3MoV",
  "34PgTAGBgAAPMFWzDFFLHo8AtkYMnU", "BowDA2A+NAAeoKFRS9bf4A9QUxW9vwBpeAKIpetv4A6OAVFLHo8Atj5Poz", "BpgYPA+NAAe4KFRS9bf4A9wUxW9vwBpiAKIpetv4A6SAVLHo8AtjXroy", "FhYDBkIAA+QTCzBBFPOU8AtkaMoV",
  "G2FgMGQgAD7BMLBBFPOU8AtkWEoU", "NmCYFAAAP0Fr3cAB+grc3gC5MARFPOU8Atj2snT", "YAYBgYOmUAAnNJ0AASIWvnwAH+CubeALlQBEeEU9o8AtkaNp1", "GjAMDDDplAAJotfPgAPCBXNvAFy4A+EU9o8Atj2rp0"]

private def bank12 : Array String := #[
  "10CgAE8QAAJUOrX4AB4wIhgFgBh1nmz", "18B8DlfAAHlAgAAjYLDBgFgBhYrny", "NiCIHwAB5wOi5lgBg2rnx", "BxwcEVub4AHpAvdQAHpArclXgBqGALkAB1sAqOKeC3gBjWKnV",
  "2BYFgYsFtUAD1gQAA9YHXwa5bEq/wBFHMUMxSwHgBjYMnV", "04DgitugAe0CuLVQARxYYMxSwHgBi5to0", "BSAAApMqYAAFJUFCK26AB7wK4tVABEhzJBSwHgBiZto1", "BqpwHA+AAPiBa9QAEWFhhxSwHgBiZLn0",
  "DVBQitugAfMCuLVQARocxSwHgBh5Noz", "BqgoPgAD6gWvUABHhywHgBhVkny", "bBbdAA+4FbVAA+4FqABqiALmsSr4AdpAPgBg1pmx", "NgsDAwUGvnwAH5A0VJpTxoABi2op1",
  "NmAwUFB8AAfsC16gAIqCwxpTxoABiWrn0", "DZgMKKGvwAD+gQAARcFhhTxoABh3rmz", "BrDEIAA/4F7mwWxKv8ARIXubBbEq/wBGQczxoABhXMoS", "GsMAAB4IC+DXLYlX+AIsL4NctiVf4AjYOZoABg4MnR",
  "FgwYPi1y2JV/gCMwixKnwA8MBxQoRwEt4ABi5Oo1", "GEwPg1y2JV/gCKOgAB4oC+DXLYlX+AI8L4NctiVf4Aj4LDAgiglgABi4snV", "BswGAAAI4tfgAHjgIAAIiCAACIQLDAiglgABiYLm0", "NsGAAARIXwAB5IC16gAImC16gAIjA5iglgABh3Lnz",
  "NfBrlsSr/AEWGEAAeWAvc2C2JV/gCKgvc2C2JV/gCJQLDAlgABhWsoS", "Br4NctiVf4AjQgAB5oC+DXLYlX+AIuC+DXLYlX+AInA5lgABg3snR", "CwYsGHwa5bEq/wBHhc2D/AARl0KAARkAAPPAXwa5bEq/wBGQXwa5bEq/wBFIHJPKWAABiWEnV", "a16gAIoubB/gAIogAAiIL4AA9EBa9QAEbBa9QAEVgWGPKWAABh5Ln0",
  "BoAAI4gAAiYLoUAAji1+AAemAgAAjoIAAItAsMKWAABhYrmz", "DWvUABEhc2D/AARIQAARUF8AAeqAteoACPgteoACLwOWAABg1kny", "GsritfgAHrgIQsQuYAXLmx", "BzgHHAcwTAMBHQGFCKKIIQABJj5Kp1",
  "NGDBQDUMFAOEAAe2A1BmKKIIQABJjWKoU", "GjAMCQRkoAHugPwOFKIIQABJi4upT", "MDpAAAnJgYRwHCjEqfAD3wHoFCtKCoIQABJj3MqV", "axwBscAYAAfCA2oMMKCoIQABJjYsnU"]

private def bank13 : Array String := #[
  "E0A00AwAACkvhQAHxgLXw4AD4wFcEq8ANfQBggAOFQBU0BKkAAtjWKoV", "TgNOAwAACiIUBhQHCAAPlAd0MxTQF4AAti3MoV", "DdbgAAATYbgODsDsCYDCzQF4AAtiZxpU", "N0KXQUPg+CwYkF4AAth4wpT",
  "BqgofgfBCLEqfAD6wFYKF4AAth3Foy", "T4A4D4A4CwGBgYdA5o94AAti5EqV", "bMDYAYDYAYDpKAASRbCTlsSp/gCSMkABxCALpMSr4AcQgDo94AAtiYkpU", "BYGAABLFMKAwoDAAD8QFknKgASxKBhhyQx4AAti5MnV",
  "DSwMwMHSUAAkQthJy2JU/wBIhjJQAPzAagUJWQx4AAtiYupU", "BKboagAFJlNsHuWxKt/gCkyngAAUmU3wa5bEq3+AKS6agAEmFsJuWxKn+AJMPwfBYMUp4AAFMXNB4AAtiZRp1", "a6AoABRFsHuWxKh/gCiKr4NctiVD/AFEXSUAAlQthJy2JU/wBKh+D4LBiJdB4AAth5xpU", "a6CgAEuFsHuWxKn+AJcIAAEuF8GuWxKn+AJcP4HwbBsCwV4AAthZFoz",
  "BroKAASEFsHuWxKn+AJCCIoIAQeHg4V4AAthWloy", "0CAhAAgIQPg8HBwYOFtgxhix", "CwsMgkMgkPg8HBwU0CyABhJjTBi1", "sLAYOKKPg8HAwtU0CqAwaBjXBi1",
  "44MCHQCgAFZbB7lsSoP8AVnQgEKKGJVTQLIAaBi2hi1", "18B4HwHg7A2BYFgmAsDQLIAaBiZxpU", "GxBIRBIfB4ODhYLIAaBh4lpT", "MMZEEhEEg0Ch4eDhogSABhJizFqV",
  "BpwHA0Cg0Ch8Hg4OAgSABhJiTBi0", "wMGLguA4IUYlT4AeNAKwWQtEBQCABi3FqV", "BhjNDdBQ8PBwktEBQCABiYFqV", "NOA4OFBQ+DwcDC1EBQCABh3Bi0",
  "oKBDoCgAFJbB7lsSof4ApIAABSXwa5bEqH+AKSEAhRQxAAAFCEQHAABhaBi1", "1QUCHQFAAKItg9y2JUP8AURVCAQooYmUQHAABhWhi0", "38B8D8B8C4HDYNgYEV4HAABg5Doz", "NBAiAECINCjw8MkHAABgzDoy",
  "G9A0HQNB8HhmeKATAhx", "Br4AA86AWvwADzoBWxKvADbcAQwAAByeAMAXKmQ", "Bp8CgAG3IAhgOWxKvgByiAMAWplv", "Bq2JV4AbdgCMCmAsAWqmO"]

private def bank14 : Array String := #[
  "Db0BRgpMNtiUklt", "D20AGy5tABstIANlymEcBi0omv", "mAmB7ATAWBQqOeEAABi6PpV", "BqYCYHsBMBYFOOeEAABiZwo1",
  "GrAsH4FgcFOeEAABh5vpU", "BqwLB+BYHBeEAABhYEoz", "Gh4AHgAcBFMGv+ANocEAABg4Nny", "bAZsBuEYAwENA1y2JV+AH0JwWEU0BoBi6KnV",
  "BpsBuEYAwENA1y2JV+AH8JwWEU0BoBi4qnU", "14HgtgA4B8DwEU0BoBiVEmT", "NgM2AzgBgBgOBrlsSr8APMG4GOCgATkQEU8CwBi5qnV", "GmYBmYBrBFAAAAJo+EU8CwBi1qmU",
  "02AzgBgBgOBrlsSr8APcG4GOCgATxEU8CwBiYqnT", "UwHTAawBgTAMExYSWEUseABjYMp1", "zAMzANYEYDQwAAAE0WsW5KvwA+wSwAAAE2GSwilgABi5qmV", "NNgM2A3BMAYGOCgATxa5bEq/AD9BOBjgoAE6GwilgABiWKnU",
  "abAZsBuCYAwErWLclX4Af4JwcoilgABh3KmT", "b4OL4LgGFhSlgABhYvoS", "BogINAxxVgABg3toR", "BroDoDwIAWnnw",
  "VAMYA4aANWAFAsFAwU01oZA6wBkXNoV", "DUwIcA4WAOMAzAMMCMM01oZA6wBj5uo0", "DVgigOHAOYBgmE1oZA6wBjXKoz", "GtAFAHBoZA6wBi1qmS",
  "0MAsBrlsSr8APeBLAwZA6wBiYKnR", "MsA8sA5tfoACMxgPhPgAEZuOFBNSCHboBkaPp1", "DcsAwAARRjAbOD/AARRuOFBNSCHboBkYtoU", "2TX6AAjjFr9AARxfDAAEcbwBNSCHboBj2pnz",
  "CpgBlMAazAGswBxgABEhDAg+UWuWxKv/AE5GCYYcUE1YHboBkZOo1", "DTMAzMAwAARYQwJgfAwABNGYYUE1YHboBj3toU", "DTMAzMA3wwABGhDAmDWYYE1YHboBjYNnz", "FgMwDMwDcHwwABHhDAXA4oYsfwmrA6wBkWpn1"]

private def bank15 : Array String := #[
  "GvA8C4EwTIABEQYwfwggCwBi4Mp0", "kJAAAApL4DAAFJaCw8JjwggCwBiaMp1", "DZCQVaCw8JjwggCwBiXsp0", "BrQNAFAMoggCwBh1qmT",
  "aAACMgvhgACMghgFgNctiVfgB44CWBggCwBhYqnS", "2xRgOBrlsSr8APJATgSwBg3qnR", "FgAWAfwF4H8AvASjMqAEZUEzTZAABjZRp1", "N2DYMwJgzALALA3AMJRTTZAABi6Sp1",
  "GswDMArAFgKwG4E4yKgBHFTTZAABiZxpU", "DWwGwFwDgXA6DTZAABh4opT", "0OADgAoAKAZEoAEWHZAABhVkoy", "WFgHABwFGuWxKv4AhECKAAACND4zSQBoBi1EmV",
  "2MCMAsCIIgGBjigAR4WuWxKvwA9cBOAzSQBoBiWKnU", "twBrcAZgxFA0FCGaWLeABjXtqV", "BqYCYAMAbgGGBGGGaWLeABi2sn0", "jAIwBMAAAAUkMAAAEVBaxbkq/AD3QEsAAAApj4zSxYABi3qmV",
  "BqYCYBYAwKscUACLgtctiVfgB74CcDHAoAFCEzSxYABiYKnU", "CYCYBYD4McOgAUljgUACkjAxxQAIyC1y2JV+AHwgJwMcCgAUYbGaOAABiWKnV", "1MBMAsB8BgACiKowAAAjYLWLclX4AfGAnBSmaOAABh3KmU", "GrAsAMADAMiUACOgyjQAEAQEAACRg6OAABhZLoz",
  "a4OAYAYDIlAAj4KiuAABg1poy", "1jigARCBAACAoCEKAUklx", "a8DwDgoAAfWA4AXpmw", "GyEhaCoAVpmv",
  "mAmAtgBYBYFCo54SwODcBk6PpV", "BqYCYC2AFgFgU454SwODcBkZwo1", "GrAsC8AcBwU54SwODcBj5vpU", "BqwLAvAHAcF4SwODcBjYEoz",
  "a3gDeANwEUwa/4A3kBwSwODcBi4Nny", "MBgwG4CwCYBHQNctiVfgB/IC1i3JV+AH0NhBDcAijcBk6KnV", "GgwG4CwCYBHQNctiVfgB/YC1i3JV+AH8NhBDcAijcBk4qnU", "N2DYBMArA3AcBBDcAijcBkVGmT"]

private def bank16 : Array String := #[
  "DAYMBnA7AJgLA1y2JV+AH/gLHBQAJy1i3JV+AHmCICCG4DABjZqnV", "DQMAwMA1gQgAAAE0fCCG4DABjVqmU", "GgwGcDsAmAsDXLYlX4AeDALHBQAJ4tYtyVfgB7giCG4DABi4qnT", "MDADwMANYMwBg2CsGJLCCHYs6wBk4Mp1",
  "GAYGAawcwGowAAACaLWLclX4AeHAIAACbC1y2JV+AH2DJYQQ3A6wBkZqmV", "BoMBgwG4dgJgMcFAAni1y2JV+AHiQCxwUACdC1i3JV+AH6DYQQ3A6wBj2KnU", "DQYDBgNw7ATAJWsW5KvwA8WAeVrlsSr8AP8EQQ3A6wBjXKmT", "N8HF8NwLCwoQ3A6wBi4voS",
  "0QEOg44o3A6wBiXtoR", "BvoHoHwI6wBhWnnw", "qAAwBw0AesBqBYGCgppr2gABi3NoV", "GpgQ4BwsAYYAGAeYFhhpr2gABiZuo0",
  "GrBFAcOAYwbBIxr2gABh3Koz", "DegtAOD2gABhVqmS", "BuYCYDXLYlX4AebAONYtyVfgB7wOgABg4KnR", "QYBwYBza/QAEZmB8J8AAjNxwoI4GAQBi6Pp1",
  "GwYBgAAijMDZwf4ACKNxwoI4GAQBi4toU", "Gya/QAEcYtfoACOL4YAAjit6gAfUCI4GAQBiWpnz", "CBgAwMA4GAOBgDjAACJCMEHyi1y2JV/4AnOwTDDiglgAQBi5Oo1", "aBgGBgGAACLCMBYD4GAAJozDCglgAQBiXtoU",
  "aBgGBgG+GAAI0IwFgazDAlgAQBh4Nnz", "WADAMDANwfDAAEeHMDcDhiix/CaAABi2pn1", "a8DwbgDBMgAERBjB/CaAABiYMp0", "CQkAAACkvgMAAUnoDBwmPCaAABh6Mp1",
  "NkJBXoDBwmPCaAABh3sp0", "BvQdBaAyiaAABhVqmT", "BoAAIyC+GAAIyDmAmA1y2JV+AHswDjWLclX4AeOA6AABg4qnS", "Bti7AsDXLYlX4Ae1AKNYtyVfgB5ICAXqnR",
  "CmAKYBDAFgQwH4EozKgBGVBM0kQCwBj5Rp1", "DSwCwCYAMAmAmCYFwLCUU0kQCwBjaSp1", "bjAYwAMBMAMAuBOMioARxU0kQCwBi5xpU", "NzAzADAsAwGg0kQCwBiYopT"]

private def bank17 : Array String := #[
  "2sCsC0C0BkSgARYZE4HesBjVmoy", "CYAJgCMBuBuBmBRrlsSr+AIRAscUACNC1y2JV+AHwQC1i3JV+AHqgPjNLOB0qsBk6KnV", "DRYAWATA6DoNgY4oAEeFrlsSr8APhgFrFuSr8APXATNLOB0qsBkWKnU", "IOAODgDMGBgqBoKEM0t61nesBlXtqV",
  "DUwEwMYAHAPMCwwM0t61nesBk2sn0", "DmA5gEYAAAApOYAAAIqC1i3JV+AHyQCAAAUxa5bEq/AD3QHxmlvOHesBk3qmV", "N7A7ATA2BVjigARcFrlsSr8APlgFjgUAChC1i3JV+AHvgJmlvOHesBkYKnU", "7A7ATAfBjh0ACkscCgAUnYGOKABGQWuWxKvwA+aAWOBQAKMLWLclX4AfCA2M0s4HesBkWKnV",
  "G9gdgJgPgMAAURV2AAAEbBaxbkq/AD54BpWuWxKvwA+MBM0s4HesBj3KmU", "3YNgrArAZEoAEdBlGgAIAgIAAEjB0s4HesBjZLoz", "DfDwuC4GRKABHwVFs4HesBi1poy", "1jigARCBAACAoCEK4HesBiUmlx",
  "Dfg+AcFAAD64BW1QAPrAXesBh3pmw", "NCAILIFW1QAPtAXesBh1pmv", "PDwOBjGMiKMMUE8IuEABk4OqV", "NOA4CwGCOMeDMUE8IuEABkXEoU",
  "DSYBYJYKUE8IuEABj5Poz", "0sBwnCE8IuEABjXkoy", "amApLFv+ANygHM8IuEABi2Lnx", "CYOwFgmAYDCsKcMQwTwyEABk5vo1",
  "DgQ2hjLCEpxQwTwyEABkaRp1", "3gIKMYyIpQwTwyEABj4OpU", "DQgo4YyIowTwyEABjXsoz", "DdBh8GLc38AEWHEQTwyEABi3KoS",
  "3YKXETwyEABiWKnx", "BrWLclX4AfILWLclX4AeFAIyEABh2qnQ", "Na5bEq/AD7Ba5bEq/ADw4BEABg1qmP", "0NBQ2BhMODTgNSzWvOAA5j2HpV",
  "0YGDCwrCrNa94ABi5voU", "0wxji4ta94ABiXkoT", "GsY1y2JV+AHjAtctiVfgB48A694ABh1qmS", "NWAAAPYdBrlsSr8AP+gFrFuSr8APKBaxbkq/ADyIB94ABhXqnR"]

private def bank18 : Array String := #[
  "rAKwHYD4YAAjMoUAAjMkvbD4A0BAHMUcM0I6GxiwBl3toV", "+D4JgMNMJQoABFG4pRwzQ+GxiwBlZPoV", "NzAzATAnHAAEcYuWxKvwA8QWMxwzQ+GxiwBk5uo0", "Ddg2BYKIuWxKvwA8wcQzQ+GxiwBkXEoz",
  "eHwfA+GAAIsMoUAAiwyS9sPgDQkAcwQQzQjofCwBlXtoV", "DCYJgY3iUKAARobihBDND4fCwBk5PoV", "NYYAAATxa5bEq/AD5gWuWxKvwA8+ARDND4fCwBkVqmU", "1YFgAABEQQAA+wSVrlsSr8APDQBaxbkq/AD6gWsW5KvwA9CATND4fCwBj4qnT",
  "BtgAACJgvgAD9BYzND4fCwBjYNny", "BrgooAAf4LXLYlX4AeIgC1i3JV+AH5AtYtyVfgB6UAj4fCwBi2KnR", "Br4AA8IHEQfCwBh3Nnw", "NGFW1QAP6BW1QAPUgGwBg1pmv",
  "DA8ChUEhISOKOeeABjXHoV", "FgYsKKFsg5KvwA9HUSRxRweABi5uoV", "DVgYsKKGRoAD8URxRweABiVno0", "DWLCihbnsSr8APIURRweABh2Hnz",
  "No0GLc3wAPYVtUAD2FbVAA8cBW1QAPZgFweABhVpmy", "GkCDHUAB9CAAH0IAAeSAgAB7UA+ABg2plx", "qCoJBijjKkMHxIABi6Rp1", "bcFwMfQAHiCpMWsW/+APEHMkMHxIABi2Ln0",
  "NyDIGLi3wAPMFSXsbHuAPMHMMHxIABiWsoz", "aFGhk0AAE5YubfAA9QSEQRTxIABiaNp1", "BuhRoZNAABNFi5t8AD3BIQRTxIABiWkp0", "1w1cGLc3wAPkFbVAA9UBW1QAPggFTxIABh1pmz",
  "DQo0KIwfNjvoAE5fNQABOWToAD7BRJNKSAABiVnp1", "NjB8mLc3/ABNF8VtVQATRjJ8GLc3/ABNFbQUAE0WLc3wAP0FbVAA/QVtUAD2QFbVAA+KAdKSAABh1pm0", "Gxg+THfQAJ4vioAAnjGT4Md9AAnjqx1AAf4IAAf4IAAe2AgAB8cAqSAABhWplz", "GsW5vgAeECAACKgsdQAHhAtctiVfgB5qALWLclX4Ae6AtYtyVfgB8kAyAABg4KnS",
  "a4q2qAB4wIAAeMC1i3JV+AHm4AtctiVfgB74C1y2JV+AHywCAXqmR", "GsW5vgAeUCx1AAeUC1y2JV+AHnIAtYtyVfgB8IC1i3JV+AHzQCAWKnQ", "atqgAecCcK1i3JV+AHnYAtctiVfgB8YC1y2JV+AHzwCAXKmP", "GNgsKCGwW5KvwA+cRFGgQ84TABj5OoV"]

private def bank19 : Array String := #[
  "NsFgYIomgAHo4kjFsOFABjVkp0", "1h4AAA/EAAPpAQAA+qATFsOFABi3Jlz", "ZBkCgAAAnIAAeQraoAH1gK2qAB9cAuCGKIgFABj2Jm1", "RmoAAKzsZPgxbm/4AJoqAAAewgAB9oCAAH2QC4IYpgFABjXJl1",
  "b4eEwcRk+DFub/gAni2C3JV+AH0LGYIYpgFABi5OoU", "b4GBLw162JV+AH8LGYYpgFABiYsnz", "GiFgQ2C3JV+AHiDiIpgFABh3LoS", "DWCGvWxKvwA8wcRFABg2snx",
  "FAwMDgCDiikcXQYABxjZEqV", "aEAQKS5cvgDVMAcxxdFgABiXLpU", "BMCYDAoDQGGxWxKvwA+QWESQS9FgABi5Mo1", "bMCrEkAA+weMwS9FgABiYrpU",
  "CwAAAKS+JQABSQAACmOSQAD9BIRNNFgABh6LpV", "bYKkuSQAD/BIRNNFgABh3rpU", "1wcGwW5KvwA8IHCCNFgABhXNoT", "BvHAAAeFAIAAfxANgABg3Jly",
  "xYUOEkAAJTOLmsXJKv+AJTJqgAeUDiJp4TWgABi4NpV", "acCgxJ8Vsa5Kv+AJItetiVfgB5wMIrY5/sAEkcRPCWAABh5sn0", "acEnxWxrkq/4AliAAHpAgAB4sAgAB/cAiWAABhXJlz", "BpKAACMggAB6wIAAeygCtqgAeNAK2qAB/kA2AABg4pmy",
  "6S5tgmn+AI2C6a5Ngmn+AI2CuMKSoAjYMVsg59P0ARsFrEuUiFPuARsH7GKDgABi4IqV", "VBUBgYOEhtWGKDgABiYHqV", "DXBwkJBSXLh8Aa2gDmGKDgABh3LoU", "sAsBQQlVFsc+H/AIhAvjQABIhm+S2NclX/AEhBnSS3tclX/AEhBYsLBxDNDwABi6Mn1",
  "acBwMPjQABJhm+S2NclX/AEjBa9bEq/AD6gYvUABEYHOOBDNDwABiYsn1", "4DgAAAkoIAABTGdJLg1yVf8ASodzLKZoAABiZuoV", "BqgoAAAScEAAAoQtgtyVfgB+QKqIIZoAABh5OoV", "bOMlsa5Kv+AJSCyzfJbGuSr/gCUggAB+wIAAedAIAAeEgCZoAABhXJl0",
  "0AACRggAASsF8aAAJGCAACKwIAAf0CAAHu4AraoAHnwCtqgAeFgDoAABg5Jmz", "Bqi6KAACLQIAAf8CAAHvIAraoAHoQCtqgAeGgCAXpmy", "BrXLYlX4AeCAvCtYtyVfgB72ALXLYlX4AejALXLYlX4AeHgCAXqmR", "a1y2JV+AHhgLWLclX4AelALWLclX4AeIgCAVqnQ"]

private def bank20 : Array String := #[
  "a1y2JV+AHigLWLclX4Ae/gC1y2JV+AHpwC1y2JV+AHiYA6ABg2qmP", "HgaqDJ/AGwYAuA4DhBbdAA+WLdDwAPkgiSbWH1gABj2soV", "BSAoKDG5gjqWH1gABj4Mp1", "SBIGFcz0qWH1gABj4sp1",
  "Kg1Vhs1sSr8APNAdczVqWH1gABj5Mp1", "G6vkSAAKywxbp+AB7CS5kyKWH1gABj6Mp1", "arqS42a2JV+AHogLFun4AH0LKiSKWH1gABjXsp1", "NOA4FtUAD+FrlsSr8APTAQAA/hitTXfAB/C1i3JV+AHtQC1i3JV+AHkIAqWH1gABi4qnU",
  "D5yg1y2JVv8AUmU3wa5bEq3+AKStqgAeILXLYlX4AeqAgAB4gxWprvgA8QWsW5KvwA9uAWsW5KvwA8jAFxSw2AABi4qnV", "BsJyAAFEVVtUADzBYtzfAA8wQAA9cBixLmq/ADzBW1QAPcgFbVAA8lAFSw2AABiYpm0", "DeOGuWxKvwA9kBYtzfAA9QWOoAD1Baxbkq/AD5MAWuWxKvwA92AWuWxKvwA8nAGw2AABh4KmT", "bwAAHuCAAHtgLHUAB7graoAHyoAgAB70AgAB5SAI2AABhXply",
  "KSY7UACUygAAlMJMdqABKVtUAD5BYtzfAA+QQAA90BAAD5cAVtUAD34BW1QAPKwBc14AABh4pm1", "DZyixbm/wASRkxyoAEkXyixbm/wASRa5bEq/AD3wFi3N8AD7BY6gAPsFrFuSr8APmQBa5bEq/AD4IBa5bEq/ADy0AdGWAABh4KmU", "2UVtqgAljCUWLc3+ACWIAAfoIAAfCAsdQAH6CtqgAfNgCAAHwwCAAHl4AmWAABhXplz", "aSraoAH+C1y2JV+AHxgIAAf4LXLYlX4AfOgC1i3JV+AHxQC1i3JV+AHmIA2AABg3qnS",
  "Bq2qAB4QLFub4AHhAgAB8oCAAHz4AraoAHxwCtqgAeZgCAYJmx", "a1y2JV+AHzgLFub4AHjAsdQAHjAtYtyVfgB9CALXLYlX4AfJALXLYlX4AeagCAXqmQ", "aULSCraoAH0YAywKbgKAWJlv", "BMAYwaYDhuHsFG0AG04AmGMHoy5eUd+zABJmaJm1",
  "DQsAzDWCjo/AYGMy5eUd+zABJl0km0", "EqYAAFJmBuAbgBwBgvAz5GKeUd+zABJmZrqV", "bKmAABRGwdAdAKAwyBJGKeUd+zABJl5LqV", "GyngAAUx1TAVAKBUCDV8AG14A0GKeUd+zABJlYJl0",
  "CYAwJgDA1i6JUD8AUldAKACk7gMKYYp5f+zABJl5wqV", "GywGCwGDWLolQPwBRFdAKACiPQYYYp5f+zABJlZQqV", "NmBrFuSoH4ApitoFABTFrlsSoH4Apjr6B6AYp5f+zABJk3koU", "a4PgPA+A8HYHYEwGEp5f+zABJkZPoz",
  "G0RBIRBIfB8Fgx5f+zABJj3moy", "wBowGhYAaFgBwWAHdaeeQjpSzABJl5HqV", "NQwDgsAOCwA2N6oMl8AbegD8GeeQjpSzABJlYMpU", "BAwBjBynCLHeoAFJg4A4OAPOoAgTRyQjpSzABJlXKp1"]

private def bank21 : Array String := #[
  "ajAasHAHBwB51AECLqdaAABi2KpU", "NzzixyvADcMARwFCdaAABh4qnT", "bnnBzFeAG4oAnAoaAABg4KmS", "GDMOBwA4HADg5ivADccASgUNDJ4AABiYKmV",
  "NIwDAAAkjmNAecmOV4AbkgCcCDJ4AABh5KnU", "Ep4AAFJuC4KThAAKTwrAUfKM/gDcsAZgsFLAAABhZRp1", "axxjgfHScIABRHGJg8JQZAAABh6Sp1", "3U4DgkIABJhYzAGAYDAZAAABhZxpU",
  "GqChIQACVDmwGBgwAYupT", "DeVwcOwJgMKEcAAJWCAYPoy", "JgGMHOAACUmGnAacBxwHahTgqB6AABi4Mp1", "NGDlFjtQAJIpwGYacBxwHahQqB6AABiYupU",
  "BoAAEsY4DjgP0DNQQAACQQJ6AABhXsoT", "HYGdgHcwgAE5m5bEqD8ATlcCwsOPD0jgABiYrp1", "bGWAACaMZNctiVZ+AJozlEAAmjOTlsSqPwBNEsCcIvl8AbugDQlgABIoH0jgABh4vpU", "SngAAUlMDpgOwwOYQACeM3LYlQfgCeOwGBgx4EjgABh5Rp1",
  "NVTA6YDsMDnKIABMhnJy2JVH4AmQ7AYGDEjgABhZxpU", "CFAGhQBsDB0aXUYtQPwBSUWDcRAEAABiaJl1", "BQMUDW0BQAVnV0AoAKIvVBlPgDeUAUxzAEAABh4MqV", "UGUGwtzWJUB+AKyMGoJdRjVA/AFMURVAEAABh6Jm1",
  "BxxSAACTg6toCgArK6AUAFCFIEQ3AEAABh4OqV", "wYwdIAAJSDquq6AUAFGHoFCrAEAABhYLqV", "GgAASsFbQKAClDS+gegKCAAASqBEAABg3soU", "DQAAJaC4rg4dgdgTAYUI4AASuBEAABg5Poz",
  "b4tFHwfBYMUI4AASyBEAABg3uoy", "BnnCLJ6gASmEVumxKt+AJSUA4CgIkLiEgABjYsp1", "NzzZIUACSK3SYlQ/AEkSgOBQkLiEgABi4MpU", "CQGtzWJUD8AUnAYANkhQAJYrdJiVD8ASxMOZgDmDMsLiEgABjYMpV",
  "CgeaAAAURhFk9QAJEMIrdNiVb8ASIdgMDBjwLiEgABi4rp1", "3UAACTCJAZGRqkwVACTDIILiEgABiZKmU", "Epwix3qABSZThFbmsSr34ApMpwj4AAUmU4Ra5bEq9+AKTCLJ6gASoYRW6bEq34AlQ7AYGDAyEgABh6Rp1", "GscCgAURW5rEqB+AKIqskKABLhW6TEqH4Alw7AYGDAyEgABh4LpU"]

private def bank22 : Array String := #[
  "DYRY7UACQgwitzWJVvwBIQYRwAAkIMItctiVb8ASEHsDsCYDChHAACRICrRAegAtjYPoz", "axwoAEjBW5rEqH4AkYJitctiVD8ASMHsDsCYDCLBRAegAtiYvoS", "SmEWO1AAkoMIrc1iVb8ASUGEcAAJKDCLXLYlW/AElB+D4LBihHAACRoDIKsRAegAtkZvo1", "GgAASRY4UACTgrc1iVD8AScEAACTgtctiVD8AScHsDsCYDCAAAkeAqKsRAegAtkZPoU",
  "BoAAEsYRY7UACUgwitzWJVvwBKQYRwAAlIMItctiVb8ASkH4PgsGIRwAAkiAqsRAegAtj3moz", "0lY4UACVgrc1iVD8ASsGxfg+CwYkwURAegAti3roS", "b+B8H4HwbBsCwUegAth4Fnx", "GggBACAEHh4OEegAthyknw",
  "N+Dw+DwcHBi0Ftgxhiv", "EBDKIJCIJDw8HBjQI8qQABi4mqV", "Da7A2DsDYFgWCYBCiQABh4Po0", "FUIAAKT8Hh8Hg4OFgxIcCQABh3mqV",
  "NuC4FRwHAcBwLALAYcCQABhYDn0", "1i4XAOBcA4PDwMLiQABg5Biz", "gkDDGNAoNAoeHg4OOCgABJiTFpV", "GzsA2A7ANgbBsEwGEIsAAJouCgABJh4Po0",
  "CjSgAApL4DwPgPB4eFgwZoAABJh3kqV", "2M6AACiKs4BwTgHBsGwLBOFAABJh4Dn0", "8AwXAOBcA4Ng2BYAAACkuHoAABJiZlpV", "NCCM6AAChDCBEEIEQNgNgbAYEHoAABJh5Qp0",
  "ICFIAACkksQSEQSCgocZJoAABJh5EqV", "aqxjQKDQKHh4OBLoAABJhYlpU", "FdgbB2BsCwLBMBhCLAACZg+4eAABh4Po1", "DBOAzg04DOD2DYFgfNsFxTL/AERTABq2mKA8ABi4lpV",
  "DXYBsB2AbAzAzATAk+MJ/AGjEAMaQnsAAK+DoiKA8ABi4wp1", "SpQAAKzrsA2A7ANgZgZgJgDBOkI7AACoQOi4A8ABiZwo1", "2M1AABUhfAeB8B4Ng2BYDCNIT2AAFRgXe4A8ABiZQp1", "BqrK+A8D4DwbBsCwGE6QjsAAKlA+4A8ABh5Qo1",
  "4IzUAAFaE4KW4HC4HDYNgY33AAABhYDn1", "1hg4OPg8Pg8HBwMIRXAAABg5Bi0", "bfB4fB4ODhYMHAMKAYvoT", "BuKBAQCAQCFFDEATBiy"]

private def bank23 : Array String := #[
  "GhAIBAIUUcYoKNkLtAqndtmXkoR", "N0KNCjw8MkNkLtAqndtlzDnw", "34PD4PDMqFkLtAqndtlTAhv", "aAAaRwApVgBYvgA7AwLtAqndtk2IlO",
  "NJIBQALGEAHYGNAqndtj1okt", "BqVYAWMYAPhhoVUxDUolM", "aMoAvhhoVUxDVIkr", "bhoVUxDUnkK",
  "NndtiTlkJ", "DYNgmAMBYDAwmKwxBBPaso0BlZkqV", "1MBMAMAcAYFgsLFBBPaso0Bk4MnV", "DRAQ4MKMySlBBPaso0BkYOp0",
  "3w8DAYCgwhjBBPaso0Bj3MoT", "DVwCYAYBwGGBPaso0BjYtny", "NaAsAwKDPaso0Bi2knx", "YYcMcNAwoEElLFJe0EFA5k3EoV",
  "bgG4AMBOADAHAGBYNUsUl7Qg0BkYMnV", "DewAYDsCYBwJxUABHGsUl7Qg0Bj5ro0", "DfgDA+CwKCUl7Qg0BjVqoz", "DRgLAWAAAEWFil7Qg0Bi3qmy",
  "BsYCoFL7Qg0BiUnlx", "DRgUDDjQg0Bh2EnQ", "GuGQg0BhVqmv", "NOC0Bg1JmO",
  "HAcBYEYGVhwoKPYRyiwBkZvqV", "BqsArARgUccKKPYRyiwBkYrn0", "BpwHAWBGBlYKPYRyiwBj4kpT", "BCTooepbEn3wCuhACeAeBDARihgiiXywBk2qnU",
  "Pg+BwsJgdAUAApJgxmeMUMEUSiwBk3NoV", "34PgcLCYFTBjMMUMEUSiwBkYNnU", "FgFgDgDAjkyMQwRyiwBlYsp1", "DYNgMNGCsKcMMQwRyiwBk4pp1"]

private def bank24 : Array String := #[
  "NmCYIwAYBiGAwMNQBcYiwBkYvpU", "CVMAACk2FhMEX00AAT4QwMjAQyQBcYiwBkXkqV", "Bsp4AAFEVcwMwAwGVhgyQBcYiwBj4rn0", "DbCwmAxQwMjBiQBcYiwBjZPoz",
  "3jiwGBJjBcYiwBi3roy", "N2DYBgzBcYiwBi1onx", "GjAYLalR0XwDvBhcYiwBi3Kmw", "BqYEYiwBh2Jlv",
  "BrC2pUdF8A4YGwBg1Gmu", "BcC8BcA4JgLAzAxxzQBSABi1kpV", "NJgDgJgCwJzQBSABiVpnU", "GwFgbBYDBMDpIgAFJPAzHHNAsABiXLpV",
  "N2AsDYLAYJgVPAzHNAsABh5LnU", "0YNgGBbUqOi+AcwzAtqVHRfAOaBtAsABhYKmz", "NsIwJgAAHUIAA54GsABg3Jly", "3sB8Bj8Ak8BsABg2Enx",
  "4YAxOAMTgDzAWAwGB4MzxigLDABi3NoV", "GicAYnAHmAsBgMDwZhigLDABiYLnU", "DABgAGAKwAwLalR0XwDlBAAAKStqVHRfAOuBpGKA8ABiYKm1", "GgYABgCsAmAqAAOcEAAdkDGKA8ABh3Jl0",
  "GiYBWAMBhsEwTAYKA8ABhZPoz", "0WAuAwY8LCwY8ABg3koy", "sDwSEwZcDHBgkgg2ADABi4Po1", "GuDhsBgMCZgg2ADABiYtoU",
  "BswDAGBjDA2ADABh5LnT", "OAAACcxlgAAnNgYDAmZYaADABh5rnV", "a4OgtqVHQW+AmjGToLalR0dvgJo7AYDAmCaADABh2koU", "brYGAwJmaADABhYrnT",
  "LAxc0uOj+AckCHABwCwVAtyVHRfAOLAZLSAOABiVonV", "7AOA4OwFuCQATRpLOASABiVpnV", "BMC4C4DZuLAATxVpLKAWABiVqnV", "FgEFgmCwDASMGDF14AABiXupV"]

private def bank25 : Array String := #[
  "BsGwWGjA6aEAAqi6aEAAri6aEAAqQ5klh8Z7QgAtk4rp1", "CwnR0FtSo6Mt8BWZ0jJ0FtSo6Pt8BWdgsBgnR0FtSo6Mt8BUhnR0FtSo6Mt8BXGdHQW1Kjoy3wFWHMksIZ7QgAtkaNoV", "NGDYNgGBbUqOi+AdUCAAAnwralR0XwDlwGsIZ7QgAtj4Km0", "BthYJgCKAAOuBAAHMgMIZ7QgAtjXJlz",
  "NmC4FvSo6L4B2QLyAB2QPigAAisCZ7QgAti4sny", "NsNBb0qOi+AdsC8gAdsC0L7QgAtiWGnx", "DTBbUqOi+Ad0CtqVHRfAOfAbQgAth1qmw", "atqVHRfAO+BAAHfAwgAthVJmP",
  "NBBYwWtg2plu", "WBDgHDgGGAYGBQZhmhDPPSo0Bk4Np1", "BvmAfmAasAWBWhDPPSo0BkVJmU", "YE4DTgPMCYJYAAACk5CaEM8940BkZqm1",
  "aqAuAuAWBcGK6EM8940Bj0nl0", "1UDVA9gsJwSEM8940BjVqmz", "DDUD1A9gsJhbUqOgF8BObwIZ54SwBj5qm1", "NTA3A9wPMCYK0IZ54SwBj2Jl0",
  "bqB7BYTC2pUdAL4CeMIZ54SwBjYqmz", "HAMHAPMCYKkkIZ56TABkVJmV", "BMDcD3A8wJgtAAATRAAATYaSQhnntABj5pl1", "DTDoPoPYLCW1KjoBfATxW1KjoBfAToaQhnntABjVqm0",
  "G9B9B7BYRLywhnntABi2plz", "bLgDgDgLBYWFhhnntABiYuoS", "bNAUBQOHHHHntABh3EoR", "bjwHAcHDhISHtABhTDnQ",
  "DeOHBcB4NABgzBiv", "bxw4LgPAMKATAhu", "G1gAWIlN", "DgIwIwLD4JpYvwA2ZsoANm0p4TUhcLhAtmaMp1",
  "DQ4CMCMCw+ByV6AGougANR0p4TUhcLhAtmVGnU", "bYWHwPSxfgBuLWUAG4iH4TUhcLhAtmVImT", "DYBYBYCYAwDAMDpqOh8A0hok0p4SRyF0hAtm2Ep1", "ZgAYAGAGDUwErUANYQADWEAABNGk0IfhNSF0hAtm5qmV"]

private def bank26 : Array String := #[
  "a2AGAGAYLA5K9ADaF0ABtCxwUACeNoQ9D4bA0Bk2KnU", "1sAMAMAwWBK1ADeEAA3hJYQ9D4bA0BkXKmT", "GjgDgPSvQA0QY9D4bA0Bj4rny", "CkZcAAFOGMmAACnDKE4telf1QBThjOXAABThhOLXpXdUAU4XpYvwA0wWsoANMFzQg+EwO0Bk1ImU",
  "bADAbADAMFgclegBqgugANUFjgUACk3nNCD4bA0Bk2KnV", "NbADAbADAMFgStQA1wQADXBVnNCD4bA0BkXKmU", "NlAABIhhLAACRCOAOA9K9ADZBtCD4bA0Bj4rnz", "NZRwBwGwAG2DCD4bA0BjYJmy",
  "DSgKB6V6AG6DD4bA0Bi4Lnx", "aUBQNgAN8EbA0Bh0mmw", "a5K9ADQgUrUANCB0Bg0nlv", "DAMFg8GEYKCEsUsLtYA5kXkqV",
  "BuwcPAKAKAx+ATJANilhdjABjWEn0", "BIZgTAGAOBR6gBpwLGAAAUkxEsUcFjABkaMn1", "3YLAYBgKBsqADUgaKQfGS3NYlR0f/wFEREsUcFjABj5tpV", "BuwWAwDAUDmQUdH4BqwND4McOgAUxEsUcFjABjZuoV",
  "BuwWAwDAUDnqOh8A1oGglsUcFjABi5sn0", "GwEwBgGAAAApIwOgANeBaxbkqOj/AP4a1ihgDABi4KnV", "BrYCYAwKjAMAABsQLXLYlR0f4B4g1ihgDABiXqmU", "N2CwGAYCgW2PABswNChgDABh1koz",
  "DUwBgKAoGwAG1AxgDABhVpmy", "NTAGBQUFtwANuBjABg2plx", "aYGDoADcgWsW5Kjo/wD5BjABg2KnQ", "0wMAADdgWuWxKjo/wD7BjABg3KmP",
  "DhIbAMBhFqgAfLY0AG9AuHlmrCDlABjaNo1", "uBMGjAGA162JUdH+AejN6gBvwJwMOWa0DlABjZsn1", "BrQbAMBg2C3JUdH+Afi5kFHR+AaCAqGWa0DlABi3uoU", "NsDAYGvWxKjo/wDyFz1HQ+AaGAqGa0DlABiYMnz",
  "BMEwDAGAtsuADRQE4NByV6EWaABj4rpV", "BMG5gTAGAGBGA2NABo4CsDDuKaEWaABj6No1", "BthsFgMAwTBFqgAfwtjQAaSAuGOKaEWaABjZNo1", "GYGYAYAwOnDQA0sBODfOprQaABjZuoV"]

private def bank27 : Array String := #[
  "DYN2AYDBsFuSo6P8A8wXMgo6PwDTQFQVcU1oTQgAtkXuoV", "aMCYAwAAAJ0IAAeoLYADTwFbVAA94GU1oTQgAtj4pm0", "0YEwGuWxKjo/wD3B5QADUQFrlsSo6P8A+IG1oTQgAtjXqmT", "BqYAwAAB8grbgAamAgAB8wNoTQgAti3Jly",
  "GrAYAAB9gtgANVAVtUAD6gYTQgAtiWJmx", "BrXLYlR0f4B+gugANXAWsW5Kjo/wD7gbQgAth1qnQ", "GtctiVHR/gH+CAAayAtctiVHR/gH5AwgAthWqmP", "CwGCwGDXLYlR0f4B4QLFub4AHyx1AAfIABrYC1y2JUdH+AfsDWClhNAAtjZqmV",
  "NWAwWAwW1QAPRa5bEqOj/APGBAAD0XQAGugLWLclR0f4B/QIilhNAAtjVGnU", "BqwGCwGDXLYlR0f4B5QLFub4AH4sdQAH4gAGvgLXLYlR0f4B/wKlhNAAti1GmT", "NW1QAPIWLc3wAPIQAA84FsABsICtqgAeCA1hNAAtiYJmy", "NAAD2EAAPSBY6gAPYVtwANjAQAA8MBhNAAth3plx",
  "GraoAH0LFub4AH0IAAesC2AA2UBW1QAPFAdAAthUmmw", "N5WhVtwANnARwWtg2Jlv", "FGgwxjwHA8BwcOCgoOGGIYEkABjzFoV", "BsrACwCsALAJgTBMEwMGGIYEkABjYvpU",
  "JUwAAKTLgDgLgDgLBYWFgIYoYEkABjXkqV", "2U8AACiKrYBYDYBYFgsHwfBGKCBEkABjYjn0", "uAwbALAbALAsFgOA4AAACkyCIoYEkABj5loV", "DXCU8AAChC+AeA+AeAsFhYWGCIoYEkABjYwp0",
  "BRRSAAApJLECQRAkDhxxwYYoYEkABjYEqV", "GqsY8BwPAcHDgoKBKYoYEkABi5FoU", "Gy4A4C4A4CwWFhYYoYEkABiZPoz", "Bs0BQNAUDhxxwYEkABh3koy",
  "3HgOB4Dg4cJCQEkABhTDnx", "DeHDhwqBQkABgzBiw", "BvDhw4BAIWKATAhv", "DWwAGgwCtuABoMA1gAWIlO",
  "BoUC1gAVnkt", "BtwAVolM", "BsATjkr", "aATkkK"]

private def bank28 : Array String := #[
  "QEODCjMkjDrDBEEQZDgA5lZwqV", "DfDwMBgUMIyYMEQRBkeABkYNp0", "1YFgGBQY4YEQRBkeABj2koT", "NJgDA4GDBgRBkeABi4uny",
  "DSwGFDGBkeABh3Enx", "a4ceABg1qmw", "BwAcAWBYRgXAYcGaAGCgBiXEo1", "NVgFYCwc/AAII3gaAGCgBh3Ln0",
  "DYDYEwGD4lAAFJDAODhgsAwQACgBh3uo1", "NbAbAmAwVDAODhgsAQACgBhYun0", "6A6AMFQDAoMMOHnAAABhWnqV", "DdQNQDgcFXAAABg1qm0",
  "DSwCwDglDAAIcLhwAZMoT", "GnAcChQQAWLoS", "DTCwAACBg5jgAXrnR", "G1AosAVImQ",
  "BvCJQAWLnP", "VgFYCYKOLDhzxQB5QBi5MoV", "DTgOAsCYMuLxQB5QBiZEp0", "DwDwIYDLgUcBIx5QBjXLn1",
  "+D4HCwsNMGMYxRwGh5QBi4un1", "EwTBGAGAxGEMChiAB5QBi5Qp1", "BOmAAArO5gZgDAqwYMKKAB5QBiZMoV", "G2FhMDKMGTEYKAB5QBh5wpU",
  "G8cWBglkx5QBhYMpT", "bsGwGGMZ5QBhWJoS", "GmDDHKWhN8AeoOHB5QBhXrnR", "GzBjh5QBhWqmQ",
  "BuMcpaE3wB8gp5QBhVknP", "WOAH8FjgB8NY9UUJ/gD5ZFS0JvgD7BnFAZUcjsoZQBmXpo1", "UGADUGADIGADOCYIzUAAFZ4+CsHFATscjsoZQBmXup1", "wMAPAwA4DADsNGBVhYIwcUB8cjsoZQBl5vo1"]

private def bank29 : Array String := #[
  "GwdBsHQbjgh+WQeABj1qm1", "bYWBgMGMGDAh+WQeABjZOoU", "G2BgMGMGDB+WQeABi4snz", "DeGDBMYWQeABh3EoS",
  "BrBgmMeABg2Enx", "CsArATBSNAAIzRj4+AB5gjBYFgSaACCgBiaMo1", "auAuBYRgXAYcaACCgBh2Eo0", "GlgFgMekACOJwCCgBhWKnz",
  "HweFhYGEZPgxyloT98AnIYBwcMbBJ4ACgBh5OoV", "BuwbAYBgPioAAmicHDFh4ACgBhXso0", "bsGwGAYGpwcMWCgBg4snz", "I2AONgDmCkaAAR4aMfHwAP8EYLAYJNANEgBiaMo1",
  "2PAOwKCcAw4MNANEgBh4Mo0", "0sAsBj0gARME4NEgBhWKnz", "nF/AAIqDYOi/gAEVBY9S0JvgD+gVwPEgBhWLnz", "YGAHAwBhYBhYBmEZPgxyloT98AmjGT4McpaE/fAJyOBwxxJYAEgBh5OoV",
  "GhYBhYBmD4qAAJovioAAniOBwxxYAEgBhXso0", "aFgGFgGYako4HDHEgBg4snz", "DcAbANwBsAsGOlagAABiZnqV", "8GPBhYHDYRagAABh5tqV",
  "DWwBwGwBwETwBVYDagAABhWnp0", "LAKAsAoEwG0LwAABiZpqV", "HwBgfAGBjHDW0nwCrwEQLwAABh5oqV", "BMFwTBcDJqWhN8AfcDMgAPuBAAAKYmGiBAAABhaNp1",
  "G2GhYaDJqWhN8AfkDMgAPyBJWBAAABg2kp0", "axyloTfAH7AgAB+wIi+KAVqmz", "BpgYMcpaE3wB/QIAAItAscpaE3wB6oDjgAYLnS", "GzA8KAAH/AgAB64DjgAXqmR",
  "awxyloTfAHggLHKWhN8AeyApQAWLnQ", "BoYK2CpQAXKmP", "2DwyDANOGA4YDsMDMMMME/LYX2ugAtm4op1", "NMFMAw4Aw9gsLCwuCME/LYX2ugAtmZFoU"]

private def bank30 : Array String := #[
  "CiAABSaTwAAKSwrAYoDH4cccaEooYYst6ABkZFoV", "arIYBhwF1gLBMEweEgYst6ABjZvo0", "GyMBigXcDhYWAgYst6ABi5Poz", "DgUJDAMKA7pgMw0wPQxRVAQIl6ABkXoo1",
  "2QwDDgL7A2CYJguBVAQIl6ABj5wpU", "CkxnQAAUmRgMUC/g8LCw0FAQIl6ABjaQpV", "1WRgMUC/g8LCw0FAQIl6ABjYwpU", "Cg1QMoNUDmAw4RKHFAwJbhQBj2LnV",
  "Kg9QOoOYDDGOUtCQL4BWUUHFAwJblABj4rnV", "ND6D0PoOYDDVUocUDAl6ABjXKmV", "0wMGPwHwHwNgsLCwOAlUDAl6ABi5FoU", "NMGNwFwFwNgsLCweAxTAl6ABiYjnz",
  "1jAQIgiDw444UDAl6ABiTFoS", "G50DQNB4cccSAl6ABhzDnx", "BvwPA8HHgoKF6ABhTBiw", "G/A8DwceAgIFC6ABgzAhv",
  "GxwYAWplu", "4OEwccYoQVJ3gA6cyhTwsZo1GCAtlYOpV", "0DAAwDAwPAcGOjwAORVFnAKTgHwsZo1GCAtk5so0", "NBgBgYYSChjo8ADsVRZwClIBsZo1GCAtkWGoz",
  "24FBQgp2gA4hosZo1GCAtkXEoS", "DUgSBjsABzCpmATtgCZo1GCAtj1EmR", "DXqdoAOoVOUAHUNo1GCAtjVInQ", "bAbA7AmDibaAB3CYOWyamoT/gEJ8GGSOQiCAtlaNp1",
  "BrYDYHYEwcPgAHCC5rHqWhP+AQR8GGSOQiCAtlVmn0", "DQsACwCGAc2gAcYLHN4AHGDGGSOQiCAtk1pmz", "IwIwNgOmaHKZ/AOUFE8AU3AMlmDPHI5GCAtmWnp1", "ZgDBJsJuUz+Ac4MpqADnB0wmD0+DPHI5GCAtmZNp1",
  "bsAYBgGA+a0JfAHSCqxYSeDPHI5GCAtl4tp1", "HYHYCMBoYBgAAOsEAABMhsKTwYZI5GCAtlZrm1", "34PgTAGBh8AA7QWvFAATYeLwYZI5GCAtk2rn0", "Dfg+BMAYGAAB3g0vEYZI5GCAtkXrmz"]

private def bank31 : Array String := #[
  "aMAwNgOhQAOCBOmCHKZ/AOCBMDNAhoBiYuoS", "GmBg8DoUADhgTpghymfwDhgdAhoBh3GoR", "4AOA1A1AHAUcs3nA5oBkWnpV", "GYGYAwPTRcms/gHHA0koAOOB0wVRz3nA5oBkaNpV",
  "3YNgMGGHyWhL4A5IFVhRz3nA5oBj5tpV", "NmCYAwGHwADlgRgsJz3nA5oBjZrn0", "DbCwGDHwADmgTDj3nA5oBi1knz", "DZgmBQAAHPAsc3gAc8CprOAVRAPnA5oBiWLmy",
  "+D4FyaVABKYYCGAc2gAdECAABKZTzXtAJoBj1pm1", "TATAYsLAYAAAJIgADpgd4lPNe8BoBjXrm1", "aGAGAYGDZFAASxnKgAETBY6XAA6oFUmcAquAfNe8BoBi5spU", "aMAwMMNkUABIhY6XAA64FUmcAqyAde8BoBiWKpT",
  "BrXlAASYQAARcFlY7AAdkCpmASCQA+8BoBh1EmS", "GvgPgSK6AAdsCAAEHgc8BoBhYKnR", "bEEQOgAHdAxCpoBg2KnQ", "BgBgdgKHhNtAA74Hhy2TU1Cf8AhOhHJBoQBjaNp1",
  "DQwAwOwFDwfAAOBAXNY9S0J/wCCOhHJBoQBjVmn0", "BoWABYB+A5tAA4MBY5vAA4MBhHJBoQBi1pmz", "ENAHDQB2BgMCg+a0JfAHCgLFEmhHLWAQBj2np1", "NbAbARgFBYHwADhwEwc1j1LQn/AIMOhHLWAQBjWrn0",
  "NbAbARgKFgAAHEgJg57GqWhP+AQoRHLWAQBi3rmz", "HgeBMAAABOXB8AA4sBa8UABMhYc1j1LQn/AIcOhHHHgQBjaLn1", "GwGwEYAAABNHVgAAHGgIAACbCYOexqloT/gEBBk0I44AQBjZrm1", "GvA8CYAAACeLg+AAceAteKAAnQsOax6loT/gEDB0I44AQBi3Ln0",
  "GvA8CYBK4AADkQHlYc9jVLQn/AIKCI44AQBiXLmz", "GswDMAMCwMdDgAcmAzAw44AQBh4soS", "GtgNgGDgx0OAByoDYY4AQBhWEoR", "GmCwGDHYADlwGwsUQBg1GmQ",
  "LgfB8HD1M0AHMgL4ABzIC5rHqWhP+AQlzWPUtCf8AhoPnBDJBJQBj3Ln1", "bxwcEFNZ4AObAXNoAHNgLnsapaE/4BBEwxDJBJQBj1pm0", "BsCwLAxYPUzQAc6AvgAHOgLXhQAFJc1j1LQn/AIYuax6loT/gEAgfGGIYYBQBj2rn1", "BuwLAsDFgpigA58BAAHPgKrnsapaE/4BAhc9jVLQn/AIDAmGIYYBQBjXrm0"]

private def bank32 : Array String := #[
  "BpwHBBTNAB0ICqDFQAgwqgxUAIFAmIYYBQBi5MoT", "CU2AABVhnGknQUz6oAVYZUnwAAKsMaSdBTLqgBVhgprPAB0YC5tAA6MBc9jVLQn/AIUMnlDJBJQBj1pm1", "2BYNgWBiwUxQAdKAgADpQHXPY1S0J/wCHC57GqWhP+AQSBk8oYYBQBjXrm1", "Bs4AAE8YzwAATxOA4IKZoAOnAVQYqAEBBVBioAQWB8oYYBQBi5MoU",
  "aSnAcDoAB1ICxygAQMFjlAAg0CoYYBQBiYqnT", "BqgoQUzQAdWAqgxUAIKCqDFQAg8CYYBQBh4soS", "GqDoAB1oCxygAQcFjlAAhECYBQBhWqnR", "a9TNAB14CpigA68BkVQBg1ImQ",
  "LAwMBQFAiGAKEwB0csZYteABkWnoV", "NgsDAwUHwWhL4A7MB1ijRyxmteABj6NoV", "NgTAYaYGAAA7UBc9jVLQn/AIYuexqloT/gEPBc9jVLQn/AIZA6OWMseABjYLm1", "G7BYGBgoMdLgAduAsUOWMseABi2HpU",
  "bMBgoKDoAB3ICxygAQGBY5QAIdA2MseABiWKnT", "bMBhRQx2AA7sBAACBQIAAQ+BMseABh3KmS", "BrDD4AB3oC5rHqWhP+AQ4XNY9S0J/wCBwLmsepaE/4BAEBseABhWrnx", "GsMAADvwFz2NUtCf8AgILnsapaE/4BBIFz2NUtCf8AgGA+ABg3rmw",
  "Gg2AwYdFj1LQn/AIS9sVoT+AOAgHGFDT3jPSEABj4Po1", "bYMGDoMapaE/4BBF8FoS+AOBgHGFD3jPSEABjYtoU", "BhMBgAAAUkAAIYugAHBQCxygAQcFjlAAg8CxygAQJAXPeM9YABjZKnV", "BphMDnsapaE/4BAhVAAHBwC57GqWhP+AQkFz2NUtCf8AhEC57GqWhP+AQLAfeM9YABi4Lm0",
  "DZgMAAAgwsdgAOEgEAAIWCAAEJgQAAgaA+M9YABiXqmT", "2wYAACFC6AAcLALHKABDQWOUACFQLHKABA8BM9YABh2qnS", "DXPY1S0J/wCHC+AAcNALmsepaE/4BDwXNY9S0J/wCFwLmsepaE/4BBEB9YABhWLnx", "DXPY1S0J/wCAggADh4Bc9jVLQn/AIBAuexqloT/gEMgXPY1S0J/wCCYDYABg3Lmw",
  "sGGOUACEtY93gAQkAAIGC6AAcRALHKABAYFjlAAhsCxygAQVAfSAkgABiZKnV", "DZgMAAAgiAAEFBa+gAIIsdgAOJgEAAIFAgABDoEAAILgKhgkgABiYKmU", "G2DHKABDFz2NUtCf8Ag4IAAQxfAAOKgFzWPUtCf8AgcC5rHqWhP+AQ+Bc1j1LQn/AIMgJgkgABh4Lnz", "axygAQIWse7wAIEIAAQkF0AA4uAWOUACCQLHKABAEBY5QAINgIkgABhYqnS",
  "Nc9jVLQn/AIWC1j3eABBha+gAIMIAA4yAXPY1S0J/wCCwLnsapaE/4BAMBc9jVLQn/AIOgMgABg4Lmx", "2l0VjsABxsAtCigr4KAWqmQ", "Bg3ABwDcAHAbBYWFhcEoKjjS2AAtkZlo1", "Bs3ABwDcAHAVgLBMEweDijjS2AAtj6QpV"]

private def bank33 : Array String := #[
  "NnQBQHQBQLgcLCwEFHGl3TjUZh5Bm5wpU", "CXAOBcA4OwNgmCYLgUxRQJm6cajMCBnaRp1", "DZoFBoFD4PCwsNAxRQJm6cajMCBm5Rp1", "GBgx+A+B+A+BsFhYWBwaYo4M3TjUZh5Bm5lo1",
  "aYMbgLgbgLgbBYWFg8BKo4M3TjUZh5BmZDoU", "GsYCBEAIEQeHHHCg4M3TjUZh5BlzFoz", "NzoGg6BoPDjjiQM3TjUZh5BlTDoS", "DfgeD4Hg48FBQ3TjUZh5BkzBix",
  "DfgeD4Hg48BAQcXTjUZh5BkTAhw", "10AA5mAWOwAHMwDHBjjUZh5Bj2plv", "NagWODDUZh5BjWIlO", "BsoIZh5BiWJlt",
  "NlB5BhUDlM", "BsAbAJgKwGwKwBYGYCYAwMCpZ7zhgiABk6Sp1", "G1gVgHB2AsHYFMEwLA5Z7zhgiABkZupV", "akCQODQCDQKHg4MJZ7zhgiABj5Op0",
  "G3BcCh8Dh8FYWDh7zhgiABjXEpT", "N1A1AMNgsNgcDDzhgiABizFnS", "BoXB8Dh8FYWDhnh4dOKCABj5upV", "BuoFYHYCwdgUwLAxZ4dOKCABj3uo0",
  "boXB8Dh8FYWDh4dOKCABjXEpT", "NMNgsNgcDA4CUdOKCABi4lnS", "XBcE4AAJT8Dh8FYWDhmhnvOKCABj5Op1", "bcFwSgAAkj8Dh8FYWDhhnvOKCABjZupU",
  "0AACWMI4AASxMNgsNgYcDA4AAAJcPvOKCABi5FnT", "0lY8OPDKGFARfOKCABiYFnS", "bVgVgTBYMOKCABh4Knx", "G1wXBYcKCABhVEnw",
  "GsbBYbA8CCABg0DlP", "a0DDQKDgATBiu", "PgCC4HC4KwsPDND3pUIcBiBk5upV", "1YLsDsCYLBiT3pUIcBiBk3qoU"]

private def bank34 : Array String := #[
  "3wyQkFgWAwYT3pUJ72VqQtmXsoz", "BvwGGwWGwMWpyE/gDiFTlABxC8FHpUJ72VqQtl3jnS", "CjVp8AY0DNq0+AMaBk1afAGNAxatPgDGgYNWnwBjQL2rT4AxoFiVOQv8Acw+9lK6QtkUnl1", "Cjo9g0PQ1gjDZQw73hPMVqQtmWpl1",
  "TTTA1bQFABWTCDKAGRAyhh3lkJ72VqQtnYImV", "QiMAAKzqYEqtoCgAqjNlADJgZS3He8J72VqQtnZomV", "E6YAACs7CIwAAqiqsFqwxKGHe8J72VqQtm1omV", "1YFghLAACVDdgdgTBYMGHe8J72VqQtmZqpU",
  "a4OEJYAAS4b4PgsOHe8J72VqQtl1EpT", "NhHAACQgiKYMbBYbAcCe8J72VqQtlUFlS", "bcDhcFYWDIKch/4A6wc8J72VqQtk4Onx", "BuhRoXHAgJ72VqQtkXEnw",
  "b4ceGMWpyE/gDvBU5QAd4Mh72VqQtjzDnP", "DWLU1CfwBwQKmKADggWNUtCfwBwQMg4WVqQtizAhu", "5iuAGCgOjC2VLQti0HlO", "vAvAtgPguJQdG4Bg4CoIIfvCWABkYOo1",
  "BsBsCw2YLCwlgmFBBDPCWABj5Qo1", "DSwCwCYAw4sOGBBDPCWABjZtn0", "NOA4CwGCOCBDPCWABi2knz", "DSYBYJhYDPCWABiYuoS",
  "NLAcLPCWABh3EoR", "BqYDglC1O+AYmAiWABhVqnQ", "BMHYCwTAMBhMUXB0vgGKgJih+E9oABj4OpV", "bMHYCwTAMBhMWCh+E9oABjZOoU",
  "GCU4Rc9ams/8AKT+BOA561NZ+AEMWOGHFDBPGSABj4tn1", "+AAAAojcGYAAAQId4YcUME9oABjYLnV", "N4ENaGMsIkUME9oABi5wpU", "N4CCjGMkIME9oABiXtoz",
  "0IKOGMkIE9oABh3LoS", "boMOetTWfgBAQSM9oABhWpnx", "bsBikZoABg1pnQ", "BsAWJmv"]

private def bank35 : Array String := #[
  "NlABg1Jlu", "BoGgCBMDYEwHAwYXOPAKxQBEck1wEABjYmp1", "BcFwHBmAYYxxojkigEABi5ro1", "bMAwMGFhMWDkigEABiZOn0",
  "boKGwMJhEigEABh1koz", "BphjHFigEABhXEny", "NYyEABg1Jlx", "NWAAAdw6DFqahP4A6YGEABg3Jmw",
  "NgNgFgWFhEgAITYYYoIODABjXEo1", "GqwCsB2A5+AAQRi+gAIImEUOY/4BnYCYoIODABi3Mn0", "+D4JgMHxKAAKSYRIACGNnBhikgDABi3uo1", "Dfg+CYDBUwi+gAIENnBikgDABiYun0",
  "G5gZgJgShgAEGGDVLQn8AdIPDCkgDABh5NoT", "3YNgWCiDVLQn8AdYJEgDABhWkoS", "FgWAWBwYRIACHDZp7whYABi3Eo1", "Bvh8HwOfgAEBBi+gAICCYRQ5j/gGBwD7whYABiXMn0",
  "DCYJgYfEoAApPESAAgYNnGnvaAABiXuo1", "NMJgmBhXiL6AAgoNnHvaAABh4un0", "awwAABJhvaAABhVJlz", "DVgWAAAISCAAOOBpWLU1CfwBxYDaAABg4Jmy",
  "DbAAAIWC6AAckDwwAXsnR", "a4aKAAOWBYtTUJ/AHHgMAVpmw", "GugAHNAkYAWsnP", "BrwsAVImO",
  "GwZgLAxYFAMClvahP4A6bCz0n6qh0M/4YBnWmn1", "DSwJmANeAkCwGRwCZGAH0n6qh0M/4YBm2Eo0", "IwBhMDgjALVFngA7FMAAAApIyek0qh0M/4YBnaMo1", "1GAMJgcEYBcKABxCmBSEVMcUAKI2ek0qh0M/4YBm5KoV",
  "DUwGLChMBaos8AHMKwa+k0qh0M/4YBmZMo0", "G5gGAYEhIKa5aE/gDqFbsAmVgBk0qh0M/4YBl1mnT", "axYUJgLhQAO4Vg0qh0M/4YBlVEoS", "bAsDFgUAwLVFngA4QXuhFTWLQn/wCU2FgppVCKxl4YBmZso1"]

private def bank36 : Array String := #[
  "aMDwKFQSEg562nQASRcMEQZHDABkWkn0", "DYFgYsKKFqizwAcoL3QiprFoT/4BLGU3ujBjVLQn/8ApJjhgiCIDABkZso1", "GrAxYUUKW9qE/gDnBc9bToAJEKrhgiCIDABj5Nn0", "BqwMWFFC4UADpBe6MGNUtCf/AJMJgiCIDABjVEoT",
  "NYsKKFNctCfwB1g0oiCIDABi1knS", "bRoLU1ngA7QVMUAHaDCIDABh1ImR", "DSBBbaAB3ggADvBjABg2IlQ", "WEwTA4UMcYRp6Q0WABi5Op1",
  "G1BUEgxQ4EZ6Q0WABiZwpU", "BtwXAt1AA4oEhKIMWp38A4oGQ0WABh1qnT", "DcgyBaoM8AHHA4lDlsh3AOOB0WABhWLoS", "BHAPsDWDsDMGJCiwQTyzAWABi5Np1",
  "GpgMTQHNAfAAAEkZMgpaE34BCh2AjyzAWABiVooU", "GwbAw0DQMSiClu/gHfgIAAEsZMgpaE34BDhTBC1OvgHNAop54C/ABi1koV", "hwD8IcAzgmgABIhWqbPABzwMp4AAFEaIkyfwDIoBUszwDmABjZMp1", "IGAMwgYAxgBwD1wsHgxhTzwDmABi6Sp1",
  "agagXA4XAt1AA6YHdVPPAWABiVqnV", "bcDhcDEkAAJcK1SZ4AOqBZePPAWABh5spU", "G6FGhkkAAJCCtUmeADrgSPAWABhWGpT", "NcDFcFqazwAdkDWABg1ImS",
  "BgNgLA2AsEhIMWCCHH8AABiZJqV", "bkEhkEhB7pLb9ABJF0lAAJIrlQAO6BVLAJrYAXH8AABh1GpU", "YMgkMgkIPdNams/wAli6amKoASxlNTMFACkiPc4AABiWEp1", "DQo0KIPdNams/wAkQumpiqAEiFaps8AHAgMpqZgoAUR0Q44AABh6Mp1",
  "N0KNCiD3SW36ACTC6SgAEmFcqABwYDq44AABhVEpU", "BsHuitTWf4ASoXQUxVACVDCLnrU1n+AEqFTAUAJUK1NZ4AOFAVMUAHCgM4AABg1ImT", "DYPdFbfoAJcLoKAAS4YRc9bfoAJcPKttAA4cBAAHDgMAWIlS", "GrU1ngA4kBAACCwK20ADiQFi1NQn8AcbAMAXpmx",
  "NaFUxQAcWAgADiwFjVLQn8AcdAMAXJlw", "1ams8AHGgK20ADjQFi1NQn8AcfAMAVpmv", "GqYoAOPATwVjVLQn8AchAMAWplu", "eAhLgHAuAcFhYVBIYIh6WX/KmaAtn3ko1"]

private def bank37 : Array String := #[
  "3YNQJWALAVgCwJgmBkFPRL8AcnALBg6AGABiYPpU", "2rAWCsBYJgmBklORD8AdJAI6AGABh5OoT", "ZRT0R/AHKwCyanoj+AOVgFklPRH8AcrAMZYAAJyxynoj+AOVgFi1RQn8AcpAKoqADlIBRHAFEcAIiwGABh3no1", "eHhGWAACaMuAcC4BwWFhuKKaAGABiZPo1",
  "0AABPGMsAAE8asBYKwFgmCYGTU5EPwB08AqaAGABh5uoU", "BpLXA4XA4WFgIaAGABhYuoT", "BphsFhsFgxanoT+AOZgFT1ABzMA3BGABg4lny", "DgUI8DwPA8LCwqBwxfA8ABi3EoV",
  "GlgKgRsBsBsBsEwTAyKnIl+AOrgFgxfA8ABiYupU", "bdgbB2BsEwTAySnoj+AOcgFfA8ABh5Poz", "GUU5EPwB1sAsmpyIfgDrYBZJTkQ/AHWwDCVAACcscp6IfgDnYBYtUEJ/AHOQCqCgA5yAUQwBRXAD4e8ABh3HoV", "DgOCEqAAE0Y8DwPA8LCw3FJPA8ABiZOoV",
  "aAAAnjCVAACeN2BsHYGwTBMDJqeiP4A5+AZPA8ABh5vo0", "0lvg8Pg8LCw0PA8ABhYPoz", "BmAmBmAmAMFaUkAWUYBjWJm1", "3MBMDMBMAYKUkAWUYBi1Jl0",
  "Bx+Hx+HMBhQCAApJGeU8AKUYBjWsqV", "G5gJgZgJgDBKyigAUYBiVImU", "bAsGwLAYS1NYB4AUlbQKACksWpqE/gDpIBtKKACQBiVpm1", "bsCwbAsBhKYAoAURVY1S0J/AHSwDKKACQBh2pl0",
  "GmBgxsFhsFgxanoT+AOngFT1AB08AnByqACQBhYlnz", "0wY2Cw2CwYtTkJ/AHcQCpygA7iAXg8WQBg4DnS", "1jPDjw4YtT0J/AHUwCp6gA6mAVCQBgzFnx", "3PDjw4YtTkJ/AHdQCpygA7qAZCQBgzDnQ",
  "NYtTUJ/AHVwCpigA6uAWNUtCfwB1cAgADq4BUFCQBgzBiv", "GsWpqE/gDvIBUxQAd5ALGqWhP4A7yAfIFEBC4WQBgzAhu", "hgDIMAMhgDgwD8IoADpm9rlR3gHTJ4wXcdlcf+1eAto3Ko1", "BBgHBgHYb2BNLlx+AYPgDJ4wVkdlcf+1eAto3Lo1",
  "QYBwYBgYBjAxquwSwWEnjB8dlcf+1eAtoZuo1", "uGA7hgMMD4zA1MUAHAIAsapaE/gDgEAbgcNk8YPjsrj/2qwBnzAh1", "aDAYMBzAjAeEGKADmHMAMBi8YPjsrj/2qwBnZMoU", "NgwDMPBGAY5S0J/AHUKYAYDEYPjsrj/2qwBm4rnT"]

private def bank38 : Array String := #[
  "KGAMMDTAsKFggxQAdwsDBlo4GCGGABjZMoV", "WBMCYDDhwY5S0J/AHCDoYDFoIoYI4ABjYrnV", "BrQLBwYMaFgwDAIoYI4ABi3kp0", "BrwJgGFQEoYCUNU/4BheAMoYI4ABiWqnz",
  "DWLCgiDFABzgjBkYI4ABh2GoS", "DWCKGOUtCfwB0gjBkI4ABhVmnR", "N8AAB1gymKADuYBUxQAcJgC4ABg1omQ", "YGGBpgWFEXrU1n4AQmLFAB2gsDBko4oYIGABjXso1",
  "BqMAYDgQgACCKMBBAAd4KYAYDE4oYIGABi5qoU", "amAwUEIAAhimBBAAcECsAwYoYIGABiVDoT", "GtgGDnrU1n4AQIZBjlLQn8AcMCKAt2ATxQAoYIGABh1mnS", "BoNgYsKIvWprPwAgwxYoAOKBc+EVLY1Cf/AJSMGTiihigABi3so1",
  "NsFgYhAAEKGiCAA44F7owY1S0J/8AkiMGSihigABiXKoU", "DWgsKAAAhwsepqE/gDkgYRc9ams/wAliMGShigABh4tnz", "GsOetTWfgBAQaGOUtCfwBywJKMGRigABhYLnS", "aoOetTWfgBAwQABzQMpigA4FAFTFABxKAKgABg1omR",
  "NUVQAAHPAwAA4HAEAAcTgCAWolQ", "BQYAeGAcGAaDAGwmBwxyloT+AOiBg5QAITYYZIqmrWYeAtlYLnV", "amATwBk8AawOEUAB0wNhxIqmrWYeAtk5qo0", "CdADJ0AM4EwFgigAOqBmDwU80+rWYeAtlXKo1",
  "YYB4YBwYB6wmBwxyloT+AOuBg5QAIENhinimrWYeAtk4LnV", "GzAWBqWAnATkkAEGGTFAB2QLHimrWYeAtkZspU", "2wOA4FQIsaqSEv4BChkxQAdsDimrWYeAtj3spT", "BqoCoAAAQ4VMUAHCYA2rWYeAtjXomS",
  "HCwOA4GQIsaqaEv4BAQZsUAHfApgjSlat4eAtk3sp1", "1ICgKBiXtl8AxbAFqHsl8AxbAFiamJah55f8BAwXywCfGAHSlat4eAtkXkpU", "a1D2S+AYugDEEQAABBQVMUAHDIAylat4eAtj3omT", "NQBhUFoBgtyQAQcGDlAAg4JDAmjmrWMeAtk2LnV",
  "2QYEGNDGQUtCfwBw4DAQAISCmjmrWMeAtkVkoU", "GwLC4PC4HUFAAKTFjVUQl/AIWDRigA4kBSUhuat4eAtk2EqV", "DXQFAAKIqgABDQVMUAHEIA0huat4eAtkXomU", "bcFwMMpuat4eAtj3tpT"]

private def bank39 : Array String := #[
  "WCYHQHQBQGIoADjwFOHBccORYABj5qo1", "DRgGAwmBwsYckcORYABjaSp1", "DTAwYsKJMkcORYABi5Rp0", "NA0FQGgGC3JABA4GDlAAgcCQwpIohyLeABkWLnV",
  "FEXQCgAFZ0AAIJAqYoAOLQBlJFEORYABj3omV", "04DAwAAATodWLgAABNwZFEORYABjZvpU", "NUGGOXIiRVEORYABi3spT", "GuDgx6moT+AOdAQhcORYABh2sny",
  "BvHFYABg2olR", "pFIAITAzikAEJgZRSACEwMUAARlcUgAhMDOGAABhWJo1", "BDAPMoCgOKAAIorBsWKADowFwRww9DQABi3so1", "BskByQGoUAAAjiIMepqE/gDpQGwIMMQvQABi4tn0",
  "wxQ4RQABEh1ixQAdOApkhhiEgABi3so1", "DVgMGgXBIAIbAwEACGwKrBhiEgABiWLoU", "BqwOBhF0FLY1Cf+ARoWOUtCfwB1YC+Cltd7ACNDjBiEgABh5LnT", "BrhQxF0FLY1Cf+AR4WOUtCfwB1oC+Cltd7ACPCkgABg1knS",
  "DRFAACAICAAOvAVMUAHIoA0gABg4ImR", "wwBwwGGB8BgcUAARMGMAAIyIsWKADsQHwSRwwH8ABi5Mo1", "DYMA4MA2AAARRlCKlsahP/AIqCyCloT+AOzAYCABAUBWDLAH8ABh3LoU", "bBgHBgGw6FAAI4ydFS2NQn/gEXBY5S0J/AHagMHKABAcBWDH8ABhYLnT",
  "FgQYA50jJ0PoABVQQYDOCKAAIyDGAAESFxYsUAHbgLGOaAGGABiZMo1", "BqwHAcDAAAIsMoRUtjUJ/4BGwWQUtCfwB3IDAQAIFgOaAGGABh3LoU", "WA4DgYAABGhlCKlsahP/AI6CyCloT+AO7AXQlFS2NQk7+AVsF0BQACk4ZoA4ABh3LoV", "1YDgOBh0KAAR4ZOipbGoT/wCPgscpaE/gDvQGDlAAgeAq5oA4ABhYLnU",
  "GuDhISDKlDVP+AZMgC4ABg2qnz", "JgFgFgGAoAAAImDKEVLY1Cf+ARGBlOKoMahP/AIjAsWW4AGABiZroV", "BYNOA4GAAARUGUIqWxqE/8AiUCyCloT+AOBgF7oSnFS2NQl/+AVGBxw4AGABh3LoV", "aoKBQTEAATxlOKlsahP/AInAzQAHBQCxQ4AGABhYKp0",
  "LALAUDB0KAARkGToqWxqE/8AikDKcVOY1Cf+ARSBAAAKSxI9gAABh5rnV", "DTgOBhwAABGwZQipbGoT/wCKwLIKWhP4A4SAYCABBsBdAUAAoi9gAABhVkoU", "DoCgAFJOA4GAAAR0GUIqWxqE/8Ai0CyCloT+AOFgF7oSnFS2NQl/+AVWBdAUAApjmlgAABhXLoV", "1U4DgYdCgAEfBk6KlsahP/AIvAscpaE/gDhoBg5QAIPgJLlgAABg4LnU"]

private def bank40 : Array String := #[
  "NlCKlsahP/AIxAiLJ0VLY1Cf+ARiBAAHDwDCYC4RsMhABlWolT", "0AAERgQAARmBdCgAERgQAAhGAgADiIBUxQAczgDC4RsMhABkYomS", "DShahQAAhKAgADiYBUxQAc0gDC4RsMhABkXImR", "GDFwbgXBsFhsFgxaooT+AOjQBVFQAdGgC8FJyj4ABJ2AXLPMLxcI2HwAtnZjo1",
  "DWMCAEAIPDjw4YtUkJ/AHN4AqkoAObwBULPMLxcI2HwAtmzFpU", "Dc0Og0PDjw4YtUUJ/AHSIAqioAOkQBkPMLxcI2HwAtmTDoz", "Bvh8HgxamoT+AOcwBUxQAc5gCxqloT+AOcwBAAHOYAqCgLxcI2HwAtlTBiy", "DfD4PBi1NQn8AdKgCpigA6VAFjVLQn8AdKgCAAOlQBo0GUXCNhkoAtkzAhx",
  "GsapaE/gDj4BxBWNUtCfwBzqAMxqloT+AOdwBY1S0J/AHS4AiNhkoAtj3Jlw", "axqloT+AOQgGYtTUJ/AHPIAsWpqE/gDpkARkoAtiVJmv", "GsapaE/gDkYBY1S0J/AHPIAzGqWhP4A57AFjVLQn8AdNgCoAthWJlu", "CKpsp8AOmKpMp8AOmEaVADpip7KfADpdGlQA6WJaiJ6fwDpNoE8DIABjYnqV",
  "GCgoDBREEhuCBH2AABiYmqV", "bEDExbL4BmGAMgSBIRUzQAdiqKgA7HBH2AABh2so0", "eDIMgipmgA4hVFQAcQ5JCXtZH+AcQmLKWAABiWso1", "DSgKBjFbKWAABh3tpU",
  "ILBKb4rb1QAUkQ4xk1LQn8AcvAK1Nn4AOoUlN8Vt6oAKYmJOWAABiXrp1", "BqhUCrDJKahP4A5iAcJZOWAABh4NpU", "EhsEpvitvVABTGU3xW3qgApJEpvdGC2/0AFJxk1LQn8AczAK1Nn4AOEGU3xW3qgAowmHSWAABiVmp1", "aUCroCgAFEWMpXSWAABh4tpU",
  "DwlN8Vt6oAKYym+K29UAFJlN7owW3+gApiwtTZ+ADlByU3xW3qgApwqaIWAABiZLp1", "aqSugKAAUIWFSUAHODgi6IWAABh5tpU", "QAAAKTKb4rb1QAU4ZTfFbeqACjDKb4rb1QAUxlN7owW3+gAow4yaloT+AOdgFamz8AHSDKb4rb1QAUMEwIWAABh1mp1", "GqktKIuMkpqE/gDnoBVJQAdYKKKIWAABhXNpU",
  "NOA4GNUtCfwBz8ArU1ngA7QVtoAHaC9SWL+AHaDWAABg3plz", "BEEIEICHsi8AzbAGQkHqZoAO8Famv8AHeCQI4JAABh2Ln1", "BkGQFAUAAACaOaIIeAABh3so1", "KFQVBoAACeMVM0AHDA4qJ4EAABh4Mo1",
  "IwdSclLY1Cfv4BWfBQxQmgAAmQ4yamoT+AOjgFU1ABxQKWJZQAABiWmp1", "NV1dAKAAVRAAATYYsUAHSQDhKJZQAABh5Mo1", "EpsAACs7q6AUAAriAAAnQxYoAOlgHGWxBAAABh6Mo1", "GymwAAKoqkrKAAAnwxUzQAcsDFigA6aAUpRBAAABhXMo1"]

private def bank41 : Array String := #[
  "bF84SYtTUJ/+ATEGL5ukxamoT/8AmILGqWhP4A6eAVqazwAc0CttAA5oF6ksX8AOaBjDDJDq0jKENtm3pl0", "0xXBwUxQAc8CxqloT+AOogEAAc8CxamoT+AOpwBjDJDq0jKENtmZJmz", "NooUxQAdECxqloT+AOpgEAAdECxamoT+AOqQBjJDq0jKENtl4pmy", "PittUAEpdGD1qaz/ACUraFABKYRc9ams/wAlKmKADpgWNUtCfwB1UAgADpgWLU1CfwB1WANIeMl60jKENtmZpm1",
  "Br40AASRdGD1M9QAkiAABJGEXPUz1ACSLGqWhP4A6uAVqazwAdUCttAA6oFjVLQn8AdWgDOeMl60jKENtmZJl0", "Br4rbVABLF0YPWprP8AJYraFABLGEXPWprP8AJYqYoAOuBY1S0J/AHWQCAAOuBYtTUJ/AHV4A+Ml60jKENtl0mmz", "NfGgACRC6MHqZ6gBIhJWNUtCfwB1sArU1ngA7IFbaAB2QLGqWhP4A6xAGMl60jKENtlXJly", "BJjVLQmPwCQYCxqloSH4BIMBhFz1NYtCf/AJBgL4sapaE1+ASDAXRg9TWLQn/wCQYCxamoT+AO1QBUxQAdqgCxqloT+AO1QBAAHaoAiAhpkvWkZQhJkzAhy",
  "BqmKADugVqazwAd0CAAOvgFTFAB1qAMpigA63AFTFAB2uAMvWkZQhJkXomR", "0AAd8CAAOwgFbaAB3wIAA63AGAAHXIAgADtkAfWkZQhJj3IlQ", "apigA4EBWprPABwICAAOxgFTFAB1yAKmKADrsAVMUAHbYA2kZQhJjUGmP", "0MFygW7AWvQF3QFkZQhJi1olO",
  "BoADACAGQnAFVsAJgZQhJiVnkt", "aAwCwAKroATBQhJh1HkM", "2QnAFV8ALAhJhUHkr", "G1hAKxJg0nkK",
  "FAdhrBm2AYSwcoYTyuUwuEEJiBn6Jp1", "aFAdhrBm2AYUoYTyuUwuEEJiBn0np0", "bWAxjBMEqBoYTyuUwuEEJiBnXHkz", "DbgzMLCwcJMTyuUwuEEJiBmzkkS",
  "NWAsAsAMDyuUwuEEJiBmWqnx", "UGADUGADQYA4MAyDDiHANQUcMEOzqUwuEEJiBo3ko1", "DVDADKwDmwDGCwmCcMEOzqUwuEEJiBoZwpU", "NUYAy4DMOLCMEOzqUwuEEJiBn4KpT",
  "apwBxg9jfgARIeJg7AEOzqUwuEEJiBnXMoS", "xgNQwA0GAOGA5g8MMwYDUFwNxQwTzqUwuEEJiBoYvp1", "N0MAPBgDDA5g8MMwYDUFwNQwTzqUwuEEJiBn4OpU", "GoMAcGAcIuexv4AEsTAHANQQwTzqUwuEEJiBnXpoz",
  "DQYDJTAHANQQTzqUwuEEJiBm3JoS", "RgGMGMH4cQdhDgcYcIJ7SmFwghPwhoWpp1", "NhgOGAwwPwzCUDUEcIJ7SmFwghPwhn3IoU", "N8Pw3wMAACWJYEIJ7SmFwghPwhnXHkz"]

private def bank42 : Array String := #[
  "FAOKAwYDBgOYPQzBQSxYAHwJBi3JoV", "G2HYbYG4YYVYAHwJBiWIp0", "DbguA4JgWCHwJBh0nkT", "IYB2HYcSAeGFQAIBOZxQFAyABi3JqV",
  "G4kAeJAGAABIQZgiwNQFAyABiXHk0", "CQkAAAJGDAAAJ4opoNAyABi3Hk1", "BIGSBhgYYHYesAAAFEVBFLAAyABiXJoV", "NuC4NTgmCYFggAAE2EAABMQbAAyABh5nkU",
  "G6GgoWFg4VKYoyABhYHkT", "GxwGAACKwNisDAMCYAyABhYtny", "GygbQuGBgsAyABhWpnx", "GxQQyABhWJnQ",
  "BKAyYBoND4PgWBiwGw04ABi5wpV", "DdQGM+D4HPY2PkAQRYGw04ABiZvo0", "DdQGM+D4HPY2PkAQxGw04ABiXkoz", "DewOwIAQBAh04ABhXKoS",
  "YHTAdBg4cbBsBgoTigyA4ABi4vp1", "amB0LA4cbBsBgoSgyA4ABiYOpU", "N0FwIRc9jfwAJYzBMDnsbHyAIcLAyA4ABh3toz", "G7gEswTBACAICCw4ABg3MoS",
  "IwDIwDy0DhsDsLC8CyXA0ADhi5oqV", "1gNYBYBwNjAjADAhSYHAQUGwQCgABh6Qp1", "3cDcBwKCYJgGBgQCgABhYLp0", "GuDgUEYEYEAIAhIKgABg3KoT",
  "HgeBOAbgG4CE0IAhYMwQpMDgIWDZoEgABh6Qp1", "NkJBUB0B0CE0IAhoNhoEgABhYEp0", "F4BeAc9jZHR5wEPBc9jYnR5wEPBgdAHAQ8Fz2NQnzAIeChIGAQ8E4OwLBRQAAAhhzkkV", "+D+DzzuBz2NQnzAIBAoSBgEAgbCwcLVHAAABhUnkV",
  "NZgGYAYNQAAE2EsAsCAEAQGBMHAAABg5uoU", "BrYDYBhSnAcEAIAgUCwAXMoT", "Bq4DiuexvgAQOBc9jUJ8wCBwIwDBmAAYtny", "BrQOexvgAQSBc9jUJ8wCCQJgYbAAWqnx"]

private def bank43 : Array String := #[
  "DVhUJAwCCwIwWABg2KnQ", "BYDChjEsBywHBwBjA4oJhkgABjZEqV", "FQbBAAIIwQACDwMEJQwCDwMAIAg8DMHYDjhhkgABi3MoV", "bxiQoBwoBuexsvIAhECYThhkgABiYPpU",
  "BrhwPAY8BxAgCEwMwRhkgABh3uoz", "YyEnPY2+ABOUBQDBQDc9jZeQBCoEwrDx6AABiZvpV", "NmDAcAwcA4AQBC4EYKTx6AABiYuoU", "NyEnPY2+ABPFAUA3PY2XkAQyBMLx6AABh3opT",
  "wYJjAsBiwGDgGMEhgmaAABi4Ep1", "EwaAAAmiAAAmw4DgGDgHACAIdAjBSKGaAABiZuoV", "BrEJOext8ACeMJOext8ACdCgUBhQG57Gy8gCHwJhKGaAABh4PpU", "GkvKgUBhQHACAIAgJhGaAABhZOoT",
  "DXPY3wAISC57G+ABAMBc9jUJ8wCAYCMAwJgaAABg4tny", "GhugehuexvgAQFAQAAgKAuSxp6I84CAoCk9EIcBAUB8JyghYAAhi4Hk1", "Guexszo84CA4DI6AOAgOAuexsTo84CA4DA6AOAgOAuexqE+YBAcBQkDAIDgJwHBYKaAAAhhzkkU", "NAcwbMBzBwlgABLGCEoYBAkBoAQBAkBnKaAgABiXIoV",
  "aoKDnsahPmAQLAUJAwCBYDMCwQ0BqqaAgABh4HkU", "BKMJuexqE/5gFJhJCVAwCkynCLnsahP+YBSUJADAKS57G+ABA0BAACBoDYWDhISAGAUxcp4AABh0Hk1", "DZRhNz2N/wAKIwkoAAURlOEXPY3/AAoiq57GoT5gEDwFCQMAgeA2Fg4RKp4AABhUnkU", "bKAACXDCWAAEuFz2N8ACBwLnsb4AEEQFz2NQnzAIIgIwDAmB4AABg4tnz",
  "NEUAAIJAgABBMBQkDAIJgIwDAmAAYMnS", "1z2N8ACCwLnsb4AEFQFz2NQnzAIKgJgYLAAYNnx", "GtCrgpgYLAAWInQ", "BswTAsEwAWLmv",
  "MAaDAHGBjBwi/gAPkuA7swMFgMKGB8bpMfgBl4Po1", "NAYA0GAOMDGDjB/AAeiXAd2YGCwKGB8bpMfgBlYvoU", "Bo4A4EwSGB8bpMfgBk2nkz", "DTgOCYJB8bpMfgBkXHkS",
  "B4DKAoMTFAzCYhWWYHxu0fgBl0oqV", "DRsAzgOCYAAAJIrBDQGoWWYHxu0fgBlZHkU", "8DwAAAFJXAXAPAAAAlieBYKWeB8btHoAhlzkkV", "8BjwGAAAURUFCwAAAkQ2DhapZ4Hxu0fgBlUnkV"]

private def bank44 : Array String := #[
  "0LAMLAOsDODVrpJGMAkwjBSAAngBh5upU", "0OAw4DuDUGukkYwCVCYQngBhXIpT", "G3B3BuHKMCYAngBhWsnS", "EMA7DCQDCQDpA5iAASljjUBg/JAB3gBiWpp1",
  "BthhIBhIB0gcnISMYBJFjjUBg5AB3gBh3IpU", "bSB0gYAAEsQAA/QYoJ3gBhWJmz", "CMAzGAMxgDc1kIvQn8wCRC5rIwehP5gEiGwAAATmwcLIOwQUsHgBizkkV", "GAYGAewwHCL+AA8IHgcDYGAYEwLHAsHgBiaPo1",
  "aDAYMBxgcIv4ADxgSCg8MDBYHAsHgBh4Po0", "8PAcAcCYAAAEyFYJ7GAAoJBi0nkV", "EBAoCgsAAAE2GwcLXsYAHgBiTkkV", "MAwMA2oDhgMAAApi+kDgACmKgwMAwJgKYYAHgBiaPoV",
  "Cw7DhEYAAVnYUMAAKENBAAJKCwqoIYYAHgBh2oqV", "GwiYAAUYWUAACTggAB7QMUEYAHgBhWJm0", "24O4MAACUgtdgAHvAuBijAMCYHgBg5MnT", "G6HoditdgAHxA0GBgsHgBg2InS",
  "GwAbAGukdAxwEpc1kIvQn8wCUuayMHoT+YBKfwGuQkYwCUoSAYBKewLBSQA94AhizkkV", "Bx8b4DmshF6E/mASRc1kYPQn8wCSNg1yEjGASRQkAwCSNg4WqSAHhABiUnkV", "BqcAnAFgNwDcA10hiAJYjBSAHhABh5upU", "aqAqAcDoDoDXSGIAkQmHhABhXEpT",
  "JgNzWQi/8ACTC5rIwf+ABJhc1kEvPRH5wEmFrhgAJMIAAEmFqT0QMcBJh8KRhhIAAhi5Hk1", "1rpnQMcBKha6R0DHASoXNZCL0J/MAlQuayMHoT+YBKh/Aa5CRjAJUKEgGASoewLBwJB4AhiTkkU", "BDAcMBuayEX/gAS4XNZGD/wAJcNg1wwAEuEAACXDYOEhIAYBSZOBIBABiUHk1", "GwwHDAbmshF6E/mASEFzWRg9CfzAJCDYNchIxgEhBQkAwCQg2DhKuBIBABh0nkU",
  "UOgA4CRgtdM6BjgJGC10joGOAkYLmshF6E/mASMFzWRg9CfzAJGD+A1yEjGASMFCQDAJGD2BYGCAB4AhiTkkV", "BWAYwZwawAAAFEYwfwAHigJ4G5rIwf+ABJQXNZGD0J/MAkoIYGYTBmeCABABiYvoV", "uCU2AABWdc1kIvQn8wCTguayMHoT+YBJwbBrkJGMAk4KEgGAScGwcJUwQABABh0nkV", "GwiYAAUISUAABMQQAAJSChIBgEpBGAQABABhWKm0",
  "04DgMVrsAA8sBa4YACVgtchIxgErBGAYMwBABg5MnT", "NUFBrsAA80Ba4YACWgtchIxgEtBMDDYBABg2snS", "OayEXyOj84CXguayMHyOj84CXguayEnoT+YBLwWukdAxwEvBkdABwEvBbJCRjAJeDsEJSViAAAhjaIpV", "GuayEX/gASCBc1kYP/AAkEC5rIJeeSPzgJBAtcMABIIEAACQQLUnkgY4CQQOwTiViAAAhi5nk1"]

private def bank45 : Array String := #[
  "a5rIRfI6PzgJDAuayMHyOj84CQwLmshJ6E/mASGBa6R0DHASGBkdABwEhgWyQkYwCQwPhKCAAAhh5opU", "GuayEX/gASKBc1kYP/AAkUC5rIJeeSPzgJFAtcMABIoEAACRQLUnkgY4CRQPhCAAAhhTmkz", "BrmshF6E/mASOBc1kYPQn8wCRwJ4DXISMYBI4FCQDAJHAngWAhgzkkS", "KJgwoDCgOMH8AB7IC5rIwf+ABKhc1kYP/AAkkC5rIwehP5gEkgTAwWAwpAAJBiaPoV",
  "NomDCgOMH8AB7YC5rIwf+ABLhc1kYP/AAksC5rIwehP5gElgTAwWAwpAAJBiXtoU", "CU0JwDAKTKcIoT4GAUlzWQm/8ACTQMpuayMHoT/mAUmU2uZGD0J/zAKS2YwAEmgTClJAAJBh6Jp1", "1VzWQk9CfzAJPA6HobZISMYBJ4EwpQQDgJBiYIpU", "OayEX/gASiBc1kYP/AAlEDMDXDAASiBAAAlEDMCwQAABSUJAMAkwmKCAEABiZnk1",
  "Nc1kIvQn8wCUwLmsjB6E/mASmBmBrkJGMAlMChIBgEpgZgWCVAAAlQqCAEABh5HkU", "Nc1kIv/AAlUC5rIwf+ABKoGwa4YACVQIAAEqgbBwkJAMAlwiAEABhUHkz", "DXNZCL0J/MAlcC5rIwehP5gErgbBrkJGMAlcChIBgErgbBwhFEABg0nkS", "YwHGBuayEX/gASyBc1kYP/AAlkDYNcMABLIEAACWQNg4SEgGASMGwgglgABi0Hk1",
  "NxgOMDc1kIvQn8wCWwLmsjB6E/mAS2BsGuQkYwCWwKEgGAS2BsHCAAAkoIgglgABiUnkU", "jA4wNzWQi/8ACXQLmsjB/4AEugbBrhgAJdAgAAS6BsHCQkAwCTgiHGFgABiUHk1", "jA9jA3NZCL0J/MAl8C5rIwehP5gEvgbBrkJGMAl8ChIBgEvgbBwgAAJSDIGFgABh0nkV", "BuoAAEmFrsAA/EBa4YACRQLXDAASBAWuQkYwCQICMAwJgCGFgABh5MnU",
  "aAABKhAAAkcCAABIMBQkAwCQYCMAwJgGFgABhYMmz", "3la7AAP1AWuGAAkkC1wwAEhQFrkJGMAkKAmBgsFgABg4snS", "EItdsABKWuGAAlIAAEhBa7AAP3AWuGAAksC1wwAEhwFrkJGMAkOAmBgsEhoAABhZsnV", "GwjgABJEAACSIAAEjBAAD+QEAACTQIAAEiQFCQDAJEgIwDAmApoAABhZMm0",
  "bCLXbAASxa4YACWIAAElBa7AAP7AWuGAAk8C1wwAEiwFrkJGMAkWAmBhoAABg2EnT", "2EcAAJEJK4oAAf6AxCmgpgYLAAWImy", "GtfgAH/gMwTAsEwAYLnx", "a1+AAeBANhYOEAVknw",
  "a12AAeDAIMC1wXAcEAWFlv", "bYWDhYAWrmO", "BvHFEAVkmN", "BtoaCgASkls",
  "G1BUEAVBir", "CsDrA0wOwCwJgmBiVFBANTrYyVJhWohpaMpV", "DawOsDTA7ALAmCYGPFBANTrYyVJhWoho5rm1", "NuDuDWD4DgsLDFBANTrYyVJhWohoZspU"]

private def bank46 : Array String := #[
  "24NYPgOCwsMMA0EDhiYLmz", "0DAAMAvAosAsDSQBhVqmS", "CwPA8HhTZ4BLagA+a5QBoOBjWmp1", "hgGhgGWBtgbAYGG3ihgAlABi6Np1",
  "BqGAaGAZYG2BsBgYShgAlABiWGpU", "BYGWBmwCYAAABSWNDAAkQzAMAwMGKGAOABiZrm1", "NLAywM2ATAVAAAkwzAMAwMKGAOABh5LmU", "NODODPAWBjQwAJUNgYGGGAOABhWLmz",
  "BpwZwZ4CwctgYGGOABg2rmS", "HBYLBMBMDYKwyUEYAABh6Sp1", "1wWCwTATA2CsMUEYAABh5Gp0", "2wODYNgmCEYAABhYopT",
  "BOAABOZwjwAAnM0AAE5uBcBcAsCUMYYAABiZIp1", "sCwTQAATRsEwEwNgrDZRwYAABh6Sp1", "0AABPGEWAAE8bA4Ng2CYJwYAABhZopU", "aS8KHh4WEYAABg4IpT",
  "BvwfAIpYBYEATkkS", "GpwCcBuBWEAYJnx", "aqAqB0FwAUmnw", "Bsh0HQGEATlkv",
  "HAMPANwcFIDrCoIoNeKAIrWBwhk3NqV", "aHgGpAakB2HFeKAIrWBwhkWlnU", "BoOAYOAYcB7BsBhKAIrWBwhj2GpT", "aHAYcB7BMEwDAwIrWBwhjWrmS",
  "L4Ay0AwSAMEgDWA4DgsMECOAInHhwhk3Mp1", "CsAwcAwcA9gAAAkjswTAMDAgRwBE4BwhkZrmV", "DRDVA1QOQkCABLHYNgMKIRwBE4Bwhj3NpU", "GhQGFAfgAABIhsLAwxwBE4BwhjVqmT",
  "2QkNgZUmAYGBE4Bwhi3Lmy", "EmAbFB7AGewByCAAlNYSFoSCPcGQBwhkaOpV", "KwJgsLg7g4wBgY1hyQQcGQBwhkZvo1", "DaYDcKCoDKgOQQAEsawtCQQcGQBwhj3HpU"]

private def bank47 : Array String := #[
  "bYcaHocwGGYYAJBhXmoz", "NsGVjQwAJMJhcUYAJBhYFnS", "CwsBCEcAAJSICEwGDGKAMAJBh6Po1", "NsLAQhHAACSIgITAYMKAMAJBh3ko0",
  "NANAhHAACWJUBCJgABSaRwkcAJBi3to1", "BwHBCOAAEiHSwLCETAACiOSCAcAJBiXso1", "184cAASYXyhwABJhAAAkwqwCsB2BaiAcAJBh3ooU", "BwDcITwAAlQpgYMBzCAAk4IwdhGBxh6OAIAJBiZOp1",
  "NBwDcISwAAlwpgYMByCAAlIIwdhGBxhuAIAJBh5upU", "CwsIRwAAkIMImAAFJhFjTMACkzAYQiYAAUxhEwAApQ5JIAAJBh4Po1", "BthYAAASMFVjQMACiMwGBLy5IAAJBhYvoU", "DYRwAAkoIAAElBsAAAJeCxoYAEvBMLipBg5FnT",
  "BsI4AAScFxeAhWIipBg2FnS", "NGDMDMBMCpBg4Inx", "0w2DYFgpBg0Gnw", "NWBYBgpBg0nkP",
  "CTAPgmA7BsBiAYgDClBMP2+HSABk0lnV", "YMGA1g1g+Eg2LfClB1R+3wIABk2FnV", "JgHqYGqCACAYUoJh+3wIABkTlk1", "bMCsArAdgUJh+3wIABj5oo0",
  "KQAAFJlTAAApNguAuB8FSB+3wIABjZoo1", "BqswKwCsB2BSh+3wIABjZPoU", "bYLgLgfBR+3wIABi5Ioz", "2wXAXA+C3wIABh3moS",
  "aUHwfBMEIABg3nkR", "WA2QEunKHAPUFBgDQYAwwMYFBLpyhwDzQEw6DAOABi5Rp1", "ONaBLpyhwD3B8PCwmEunKHAPPATeDAOABiZQp1", "aOAKAKB0HQGFeDAOABhzlk0",
  "3Q0CwCwJ0sAmKQATAOABhXEpT", "DsDDAPDAPTAPYJDNAGBYOQrKAOABi5Lm1", "G/BxgHxgH1gH4XB0dhYGArKAOABiVkmU", "OAdIAACksYBsYBp4B9BZh3QCAPCBjaKAOABiUkqV"]

private def bank48 : Array String := #[
  "Gqp4Bp4BtAYZhVgqAOABiTlk0", "BusB6wHSBsCMoqAOABh3NpT", "FFsBwATma2A4AJyxoMACciwC4BwUWB4KWWFjSQBjVqmV", "WYA1mANjQYAE0awP4PDw2wsDB4NSywsOABi2rmV",
  "OA4KQAAJ40Y2GABPGgIACeNUgAATEF9WOAOABi5OqV", "SgNKA1g2jo6AgAJkJwGBgigpOAOABi5yqV", "E6YAACs7CIwAArjq0DQGFKWOAOABiTlk1", "BthYAAAJ0LGgwAJ0M4FYQAACbg2OAOABh5upU",
  "bxxy1BcUiuAOABhXMpT", "bYagagGFOABg0FnS", "2AGAx4DUAY1AH4WCWeUWcSABjYrqV", "GngQ5AGOQBz44BMjgA+UWcSABi3mo0",
  "BmA9gynAOnAOYDCMnweAAKS4We8EcSABjYJpV", "GrwC8B+BK+8EcSABi3po0", "DuA/gkCwCwKMnweAAKY2edIcSABjYEpV", "WCgdAMdAOYDCMnweAAKIxk+DwABQh2zwgcSABi6QpV",
  "1YKB0Ax0A5gMNWXwgcSABiXko0", "BvHhYWHIHIBhQgcSABh0lnT", "BHAeOAa4GuB9B0DQVAIA8cBrAg8EABiZpqV", "1OA6cAwAAE0WgMIAAPJAbwg8EABiTlk0",
  "N48LCwMNQAAJODQg8EABh2lnT", "CoKg3A3AXApT3gggABi3po1", "BGT4HgACs6AAAmwtA0BhAAB54DKeEAgABiTlk1", "DePCwsAAAE8WNBgATxMIAABOhAAAloNeEAgABh5lnU",
  "BpAhxwSsXKAABLwaEAgABhWFnT", "GjBmBmAmBQgABg3ooS", "PD8Pj4/wKUceUYSABjXpo1", "BBgHBgHTAcoGwjgABJGYMMDUcO0YSABjXto1",
  "KDKDcNmAwVhHAACWIgijhQYSABi3so1", "Rg+dJfgACsxg+k5fgACs2EIjAACs7YcgcgGFKOJASABiUlnV", "VYB1YBqwHuBuAuBSjjwIEABi3poV", "WDWD441jQGABWWJUAACTQNKOPBgABiYlnV"]

private def bank49 : Array String := #[
  "EYPnSX4AArMYPpOX4AArMIjAACs7q0DQGEAAHxgMo4N6xZADBkTlk1", "2EsAAJCCMGYGYCYFOWAAIpgM4N6xZADBj5opU", "2EsAAJGCYbBsCwT0SwIBFUBN6xZADBjUGpT", "NhHAACSgqLUKsCwDBAAB9ICAAHoQD6xZADBi3nkS",
  "DTDYNgWCZBaxZADBiYInx", "NY8PBwpZADBh0Hnw", "NcHAwrwVOBTBg3HkP", "G2FgYAAXXAMACvEATBg0hiu",
  "4WFgmAmBsFlIZoh68AAhkYwp1", "BpwFgFgcwHMArAUZoh68AAhj4JpU", "TAmCYEYBGAzAqwQdEE8AAhkZJo1", "axYWCYCYGwUZpgdFgcBREQdEE8AAhj4Gp0",
  "jNMDosDgKSAAAUmYJgRgEYDMCnDNEE8AAhj4JpV", "NVsLBMBMDYIljNEE8AAhjZpo0", "04Dg2DYJgtEE8AAhi5IoT", "DYGwNgbAmAkwDAMDBhXggjlIAohlXrmV",
  "NgFgNgFgWGywPOgOAcYLwgBxg0YV4ILXgAhkXFn1", "8BwPAcHGsTg86A4BygvCAHKDRhXgnngAhj2Fn1", "B4DgeA4ONY0BgAVlicHHQHAOcFwQA5waMK8E8AAhjXlnV", "DZwAAJsMZ4AAJsJwHBsGwTBK8E8AAhi5IoU",
  "NpTgODYNgmC8E8AAhiYnkz", "NUFDw8LCE8AAhh4ooS", "NUFDw8LC8AAhhTmkx", "a86A4BwQLjoDgHBAlgFgQhgzkkQ",
  "UwHxUHa8BrwGPAfGYbDGeaM/WtOABkZuqV", "bxHgHHgHx1hxEaM/WtOABj4Op0", "Dw48CKOjYgAACkvCAHHA1bRn6sOABj5Fn1", "BpgqsCwDBISBgECHRn6sOABjYHk0",
  "EhIAAAFJYMNg2BYLKzRjWtOABj5poV", "FBAACiJhSSgABRHVgWAYJhCQMAhQ2aMasOABjYHk1", "G6jAYZgZgJgRhaMasOABi5Io0", "DbDYCg1A1AMJwQA6IGMasOABiUFnT"]

private def bank50 : Array String := #[
  "GmDGwbAsFkOhkOABi4Ioy", "BqwLAMFoAABBQRkOABh3HkR", "DXBwMLEJAwCDguABg3nkw", "zzBwD7A2BJgmAYGFFDAOTgJBj3rmV",
  "BTANcDMPYLDZz0JwwCCLn4ABBF4QA7YGlBMMDTgJBj3Fn1", "rAbQbH4caxOehOGAQxc/AAIYvCAHdA0oJggDgJBjWFn1", "qwDCwD8OHPBgAFZc9jQeABWWJz0JwwCBC5+AAQIXhADvgaUE/SAAJBjXFn1", "rAesfhwqxoDAAqixISBgEGEAAIMLggBwIDSgmSAAJBi3lnV",
  "BowDBmBmAmBQmSAAJBiZpo0", "KQAAFJlTAAApJgYbBsCwVISAAJBh5po1", "GqjAMGYGYCYFKSAAJBh5IoU", "aYGGwbAsFSAAJBhZJoz",
  "DTAw2DYFgpBg0GoS", "7A2DsDYEmCYBgYsUMByEABjXLm1", "N7A2DsDYEmCYBgYUMByEABi3rmU", "L4DfA74DfA3Po0PAApNYWDnophgELBkgEKGDVlABjXsqV",
  "B2BsHYGwakwTAMDAhQwaEABi3Lm1", "N2Cw2Cw1nPQnDAIeC5+AAQ8F4QA5UBpQwaEABiXFn0", "bBYbBYAAAFJMEJAwCAQIAAQCBcEAOXAaEKCAEABiWlnV", "G+HHhwqxOehOGAQGBc/AAIDAvCAHMgNKCAEABh2Fn0",
  "eHHhw54YABSXPY0PAApLE56E4YBAoFz8AAgUC8IAc2A14oYAABh3Fn1", "DfDjw4VY0DAAoixISBgEDgQAAgcC4IAc6A0oYAABhXlnU", "a56E4YBBIFCQMAgkCsCwDBAAASUFCQMAh8CYAABg4nkz", "DXPwACCwIAAQWBWBYBgnFAACAICAYHkS",
  "Nc9CcMAg0ChIGAQaBcHAwkJAwCAYCAUHkx", "Nc/AAIPAvCuDgYQoKAUnkQ", "DbCwMAALPQBAAHTgKEhgDpwGABRXACAXBiv", "3jhgACz8AaQWABRZACAUBiu",
  "BswTA4LAAWKlt", "G2FhQAVFls", "bRQigKATDlL", "LVgE3eADgiBhTElL"]

private def bank51 : Array String := #[
  "TATAzAmBGARgKwJgp1BBBN8ABBkaPp1", "02ANgJgODcDcCwtBBBN8ABBj5pn1", "NcHDw4WBYNDihBBN8ABBjXpp0", "NPAPAsFDoOg4hBN8ABBi0mnz",
  "1MCTgE4C8CsBN8ABBiYooS", "DVglQFQMgt8ABBh0HoR", "Dbg5A5AhBgzjkQ", "NCD4PghBgzkkv",
  "YYAwoDAwDAwDBgMMDEBCGAzDFDEG8LBQBj3Lm1", "YBrgBgZwMaAwAKzsoYg3gIABjTjkV", "BswKwCsAmBMEYg3gIABi5ppU", "KQAAFJjSgAApNguAuAsFhOA3gIABiZppV",
  "GqzArAKwCYEwSg3gIABiYvoU", "NsFwFwFgsI3gIABh4ppT", "GrA2A2BYXgIABhXnky", "BtguAuAsFgIABg3moR",
  "u8wQOYPYEwNgUIT2gceJBjaNp1", "Nu8wQPYEwNgUIT2gceJBjWrp0", "38DzzNgNgTAmBj2gceJBi3Lmz", "HYHd5rBsCwOF72gtYJBjaMp1",
  "BvYHd5rBsCwOF72gtYJBjWsp0", "3POsBYNgGBj2gtYJBi2rmT", "CUDu2NMDMBMBYJzx20DgJBj3MpV", "Ng4A4OAOsBYNgGBjx20DgJBjXLm0",
  "EoHKBhwGHAZYHwAAAFJkCAHjAygAuYFTxr0DgJBj3EpV", "EwcwcUBxQGmAAAURsI4LVPe0DgJBjXNpV", "Ddc86wAAAE2EAABMQVg2AYGPe0DgJBi5rmU", "amncFKYrh4GGe0DgJBiZLmT",
  "DU09gMGDC0DgJBh2lnS", "BWAVgFwJgnBKMtWgABj3po1", "QYBywHLAZYBwax8OCUYIYAJBj4Po1", "DOGA4YDFgOVJhwASx0wGAYGHHD8IYAJBj6Sp1"]

private def bank52 : Array String := #[
  "BqcYHGBjge4GwYGGOKGgABh5Jp0", "GjgY4HIIACTDFgVwKGgABhYOpT", "gwDpAAAnMYHGBnBjgbBgYHBiKOGgABiYPqV", "Gk4Bk4BjgcwWKOGgABh3uoU",
  "EYBkYByWwOACQgrwC8B+AWBcKaAYCQBiVqmV", "BRgDUYA2GANYLgAAAkYNsaAwAKysHgYKaAcgABiVkm1", "EYDRgOGA2NuBjQwAJKCqx4GA4GpoGgABh2rmV", "GkoAACdCOBjgcggAJODMEWBXBoGgABhZupU",
  "bylBlByCAAlINhHBaGgABg4upT", "N2CxWNDAAlYMwYWgABg4FnS", "D8D/Azg4wM4NBwYMDBx3HgCwBi5sqV", "1eAXgISwAAkj8HwSCAAl4MgQA8kBlABbID44sAABh3EpV",
  "DVDUOE8AAJYtA0EwgAJBA2EcE4sAABhZOp0", "2BooBooBwngABIhmEABIYGwjgpTwAAKTopoAABh3Mp1", "N7A7uEsAAJMMggAJFArBsCwIqpoAABhXNpU", "CuA4RwAAlQmKAGYoAcwWGZQMCP4wAABiZvo1",
  "GkcUBxQHGBMD5Q4AAlwlAYP4wAABh5PoU", "KTCWAAEhBAAAKYsaBgAUxkEABJYGLAgAACjD54wAABh4OpV", "GqwngABIwZTwAAKEMpsbhgAUIZhAASaBsI4KU8AAClD4wAABhYup0", "lOEfAACkyngAAUmE8AAJKDKeAABRhlNjcMACjDMIACTwNhHBSngAAU4dDAAABhZOp1",
  "bCJgABRFWEsAAJODSsaBgAUoZBAASiBsI4IRTAAABg5upU", "bCOAAEpBAAAlIOwAAASmBY0MACUwMYMGEAZFnT", "DYRwAAlYNi+FQsxjEAWFnS", "ChqGsgHkwWDBwbCljMckAJBj4NpV",
  "GuHYHYCcBwwGcGsE4GMDFjMckAJBjZrmU", "DaPg+BUDjA1DcDDDMckAJBi1omT", "8AoHcBgcBhmHAAASITHDEkkAJBjzjkV", "NcMAABNFjQYAE0ZQKUHDEkkAJBjXuo0",
  "NjJ8PAAE8YyfBjfYAE8ZgsGKGDEkkAJBi4OpT", "CMnw8AATmMnw8AATIYyfBjfYAEyGMCYDBwMBUUOwkAJBj6QpV", "NAAATRAAATYWNBgATYYwJgMHAwcUOwkAJBjZvo1", "2Mnw8AATxjJ8PAAE6GMnwY32ABOhmCwYoYUOwkAJBi5wpU"]

private def bank53 : Array String := #[
  "aS8swWDFDBlhpN5yAPxlXsoz", "GjBmBmBsAwVhpN5yAPxk3poS", "KBigfwJp/AIUOBhiihXiTebggPxmXLm1", "LguBwcDgY0BgAVnYAACVgqKFeJN5yAPxlzjkV",
  "2EsAAJYjBmBmBsAwTlgACNYDKFeJN5yAPxlZppU", "2EsAAJEJhsGweBg9MsEARtAVeJN5yAPxk0mpT", "NhHAACTCy+HwfAYQQoAAf+A+JN5yAPxkXnky", "DTDYNg8DDEFpN5yAPxj4Jnx",
  "NY8PAQYpN5yAPxj0nnw", "GiAQBAxBQL5yAPxi0Hkv", "BpgxRAAp7gBPxhVBiu", "IOeHAOlcBcA7nhwDpsABg3Enw",
  "PA+cA6GAMMDMPgMLCkNQkYYOBQBi6Hk1", "08D5wDoYAwwMw+AwsJQkYYOBQBi0Hk0", "GhgcuAewFgFAYYOBQBiVomT", "BDAfLAHLAawSwGBhekYYKBwBjWJqV",
  "DTYD5YA5YDrAGDsCYNQEkYYKBwBi2Hk0", "bAZsB8sAcsB1gDB2AMAAABSZgUkYYGAJBjUHk1", "B0DdA80A/wJwDBgwAAATIbZSRhhoABizlkV", "NEwDuwDrAcHDUAABNhGBiRhhoABiZrmU",
  "GiwHfAdwUUUphhhhoABh1pmT", "anfBHUEGBhoABhYPoy", "G5tA0AwUZoABg3qoR", "GjBmA4SLoABg3Nnw",
  "iYA4mAO1APYNMguA9wMwzRQSTxYABi4tpV", "DRGAMHANjYLFgNjGBg8ASTxYABiZvoU", "DRMAwoDzwscDMMSCTxYABh3ooT", "3YOMAAQITDYFDLxYABhWroy",
  "axUCDAxYABg3Lmx", "zAdh7AWBlgYwdgDAsEwOeWkBYJBjUHk1", "Hg8OgnAnAMGDA4LZzy0gFABizlkV", "3jjYNixwPMwyjy0gFABiZMp0"]

private def bank54 : Array String := #[
  "a7AbsBrAYbAoVgbFlABi2GpT", "NrArAUOgGBgbFlABiWrmS", "DYNgcNwwAARoQAAJSUCmmgbFhQBj1omV", "B+B+BaBaAAACPCWBcCmmgbDiQBj1qmV",
  "Hh+HcFwAAAiIIAAEsdVMMU00DYEABjVpmV", "DcwPMDlAAENBkCABIhGDMA4HC00DYEABi5tpU", "Ddg5QABDwZAgASYTDYFCi0DYEABiYNpT", "0AAIBA0qVAgwMDYEABh3Lmy",
  "GgABAYGRaYJsAAAIbAjYEABh4Onx", "DShawng6FEABg3Mnw", "NMHgOBDgwBwIC6AC7IBEABg2jnP", "i54cA4MBg54cA4MBXAXAegAHydzw4BwYCIsABhXEnx",
  "HYDWBwsDDYFDKQwtoABiaNpV", "QYB9gfBsEAA/GmCbAfDAAEUZJPBoABiZuoV", "12A1gcLAw2BQpPBoABh2mpU", "G/AEEEAA9hrCeB8MAARIfBoABhXMoT",
  "1YAAA+h1AetrgAfQqgKgDAxoABg3rmy", "DVgegAH8JhsDoFLoABg3Nnx", "BCknAA8QYTk4AHiDCMnAA8QaDZOAB4gvhLQAEZLAuCt1gDABiYKpV", "zAzAfCWgAIo6mAmAMBhgqKGHgABi6QpV",
  "Ddg2B8JaAAjiqsCwGDCKKGHgABiZwpV", "G5gZgREABEhfOLgAe4KYCYAwGGKGHgABh5vo0", "3YNgiIACLCsCwGDCGHgABhXqoz", "DXwwABGhfBjdgARoYIAB9g0wTYD4YAAjIPgABg3uoS",
  "3lY0YAEeF6AAfoNME2BYvgABg4Onx", "sCwLAjAACMrgLgREABEQSgjABfUAuCSJAABiXko1", "MwMwHwloACJgiKmAmAMBhOkZPh+AAKyph+EwAABjYwpV", "BtIYAAjjsGwPhTQAEVBnKnAAAqYKwLAYMTlGj4fgACqJh+EwAABi5QqV",
  "RmoAAKzsoYAAiQ7BsD4S0ABFwVFWBYDBidIyfD8AAVxMMQwAABiaQpV", "TpGT4fgACsyhgACLDsGwPhLQAEZBcVYFgMGJ0jJ8PwABUhFwQwAABiZwpV", "NVjAACNDsGwREABGwYyfA8AAVkFYFgMGGVwQwAABh5Po1", "GgAAjwvhgACOgvgxuwAI6DBAAPWBpgmwHwwABFIEQwAABhZOoU"]

private def bank55 : Array String := #[
  "GgAAiIIAAI+CxowAI+C9AAPaBpgmwAAARWBEHwIygBhj4unz", "aAACJgvhgACIQL4MbsACIQMEAA94GsJ8MAARaBHwIygBhjXHoS", "DVFGFegAHxA1hPA8KIygBhiXMnx", "GgAB8wLGsAB8wJg8BwIcGAOzAXQAWFgCIygBhiXjnQ",
  "G1CsSCghwYA7UBdABYaAKgBhhWDnP", "EXQDgHbgL3QDgHbgPwfBHdAOAduA+SABhXEoR", "ngGQtAbgxeB4GQxCNHFgABiUHpV", "DdBwsFg2BQotHFgABh3tp0",
  "3YKwKg7A1AaBUAYGHFgABhYLmz", "G3AYXAQxMVgABg3nkS", "BqZAsGwMtgABg3NoR", "aAoWEmAmAmkJxkcBGbBiV4JAABh5JqV",
  "BqoEwImE4wOAiiljYTjM4CKNhVAmcIwOAjwqSJAABh3Hk0", "aWBB8QcA8wYwAAiIPwfBEQAEcTCMAFjoAyJAABhYEoz", "LAVgFYCQgAIkMYUlOACJD2BMFhGWAACcuKKaAABiaQpV", "04FwFwJCAAiw+HwWEZYAAJoqKaAABh4GpU",
  "DaMAAI0MWNmABGhiIACNDFgaqaAABhYOoz", "wZgZgSgDAYTnmEwAABi4pp1", "BYNYOYFDaDBicMEwAABiYvp1", "bMAAACeOYGYERAARMFYEwBgMAAAE6FxQwAABh5wo1",
  "BthGWAACZDsGwSEABFQXBYDBiMsAAE+FQwAABhYwpU", "Btgy7BsERAARcFwWAwYEUwAABg5Qoz", "BsAACMgsaMACMg3BWEwAAAiMCAYuoS", "bWLoXFgUKAXMoR",
  "BpwdB0EhwYA46AXQAWagCAUjnQ", "o2AagDMPBMBMDi8s7lpCyABkWnp1", "Lg3w8HBw3DmBjy3lpCyABj5rm1", "0IBBOBDEOwy3lpCyABjYtpU",
  "GiAhRR0dhnlpCyABi5Lmz", "WGedwGCEgYBBhWgMwYuBDLAxSyABjzkkV", "NvAvAnAMGHQMwkPBgD6gTLAxSyABjUln0", "UOgAOApMYHGBlgQOgDgIcKEgBgFJQkDAIcPwWEIZYW0rgAhkTkkV"]

private def bank56 : Array String := #[
  "JYDoYA6GAMMDMEJADAKIoSBgEBBsDBi0QywtoABi0nkV", "G3gXgTgGDGqEgBgFMUPBgD9gYywtoABiWln0", "MgyCoGMAAAKSxAAAFCFCQAwChCh4MAf0DGWEgABh6Fn1", "BuQZBUDGKsTKh4MAf8DGWEgABh0Fn0",
  "bcG4AirgLgRgOEJRA4CEg2EgABhZQoz", "bodA0DQTBRkgABg4Koy", "b4ZgZgQAgCGghgsgABg3MoR", "GgCCwXAXAUGLxQdFgABi3tp1",
  "NPgMg1A1AmDhQdFgABiWLpU", "0+AqBwVAVAmDgdFgABh4Lmz", "o1CoGMqBioQDoQDQ8GAPNAZSfFgABiaFn1", "No1CoGMqBioQDQ8GAPPAZSfFgABiUFn0",
  "H4H4AAABSYsAsC4JTxSVgABi4Ko1", "FEbgY2DWNjmBiFIgcBBYETPPFgABi6Qo1", "GgAAFMdDPBXPOwxIFPPFgABiZwo1", "aS3BKAAETBAAATocwMwDgYvPFgABh5spU",
  "boSgABFQeXYNgUMvFgABhYspT", "ajFQVAMDFgABg3LmS", "Cw+AcDHAzBCQMAhUC4GDFxJrQPFABizkkV", "G6HOBOAYMHAYSHgwB74DrQPFABiUln0",
  "hSA1IDOCOBMDTA6ABAFJlBQ9aAFABi3rqV", "bOBOAYMHBKoSAGAURQ8GAPjAY9aAFABiZln0", "FJqCoGMUGIAAApihIAYBTFDwYA+UBtaAFABh6Fn1", "1WoKgYxQYiVDwYA+cBtaAFABh0Fn0",
  "BtYFYGQdB0AwMaAFABhWLmz", "/A/AcAAAJCCWAWBcDl2EABABi1qm1", "NC4LgAAAkYIAACaOtIBtIBmGOXYwAABiXrm1", "DbgmCAAnjmBmAcDhXYwAABh5Mp0",
  "BSYyYAAKToTgABFoGYIACZDsGwKFFYwAABhaMp1", "aroTgABF4GYIACbDsGwKFFYwAABhYsp0", "DQAARiBSlSoKgGBgwAABg3LmT", "baKAACMwNMEwQAgCB4CAACOoCAYuoS"]

private def bank57 : Array String := #[
  "2qFrCwgBAEEQHcF0eABhXNoR", "DTgkwVCQMAgmAocGAO3gF0AFw4A+ABg2DnQ", "KwFgqAAAIS4Liw4AISqAqAMDGlFDsNgABj4rmV", "dgfBayJgAQRpgmCIEAQXAYwAAj6A6UU8NgABjZuo1",
  "bWAsFQMaYAEMdQFwacAEMVQFQBgYUU8NgABi4Lm0", "0IJkTAAgQ1hYRAgCDYDGAAEQIBU8NgABiXMoz", "asCMgYAEGHYNggBAEHQEAAEQYB8NgABh3NoS", "JgzAzAkEABKaQkcAEKFMBMAYDCFJAcBB8BcUEP2gABjaQpV",
  "DbDYNgkEABJFYFgMGEUEP2gABi4KpU", "2hHAACWMIsbmABLFkTAAgINMEwRAgCEYDGAAERIBEP2gABiYOoz", "NiVjQwAJELIGABAwaYJggBAEJQEAAERYBP2gABh4uoS", "EpoRwAAkwwixuYAEmFkTAAgoNYWEQIAhOAxgABEaAZBT2gABiZuo1",
  "NAAAkjAAASoWNDAAlQsgYAEHBpgmCAEAQpAQAARHgFRT2gABiZOoU", "aAABLGhHAACXDCLG5gAS4WRMACEg1hECAIVgMYAARIgFT2gABh3Ioz", "BpLCKyBgAQsGsLCAEAQtAQAARJgH2gABhXMoS", "acDGmABDQQAAhoMAAELwFCQMAheAocGAOCwBdABdGAOgABg4DnR",
  "NUGNMACHg+LYgqHBgDg0AXQAXSgCAUDnQ", "2gwQkGAPNgE2BYAFAKACAVBiv", "DWGAALqQBQkMAcIgCIgKATAhu", "G2Fg4UAWKlt",
  "G8cUUAVDls", "CMA80AywCwIwBg6QCgTAYMkEcIjqa3EzCYEctp3uoV", "wzD3MDYLCsAYIyQRxjqa3EzCYEctpZpnV", "DTDMPMDUCsCUCQRxjqa3EzCYEcto2Jm0",
  "NY2PYPDi4GIRxjqa3EzCYEctoYJnT", "DQzgOkgDpIA/DYKgMDBhy1BHGOprkzCYEctpZPoV", "NmDMDMBswwAE0YwK1BHGOprkzCYEcto5Mp0", "CkxkwAAUmw2DYLBswwAE8ZglBHGOprkzCYEctoaMp1",
  "DVbDYNgsGzDAATIZglBHGOprkzCYEctoYsp0", "NzAa4MABNhZdQJgWAoBHGOprkzCYEctn3qmT", "NzAuC4NgmBYBgMHGOprkzCYEctnYqly", "BuwaGh4WDgYMGOprkzCYEctm1Elx"]

private def bank58 : Array String := #[
  "G9B0Bg4DYABhWInw", "EwHZgHCalzgBCZqWOAEJDgFwDgmtkwAQmwcul0IAsBj6Lp1", "DSYDhAAEEQAAgiHALgHAxU1zgBBGwcul0IAsBj4qmU", "NDgFwILZMAEMVsGACGLcA3AWEul0IAsBjVGlz",
  "QwAwDADTA0wOGA4YDVQDmtkwAQIZgccul0ICwBkVkp1", "BDAZDAHBbJgAgwrYMAEGFmAzA2YFgGAAABNFxy6XWgABj5ql1", "BsYGRgHCAAIUIAAQoWwNgsHAwWwDABPFy6XWgABjVqmU", "DYwMjAOC2TABDhWwYAIcLYGwWDgYEq6XWgABi2Klz",
  "1aAWgDYCXWgABh4JnS", "GrQC0AbAWgABg3pmx", "mAwIwDNMAM0wAwwKEaSnACCg5ooaAABh6RpV", "G2DBMBmsAYwSQIoaAABhYrpU",
  "aWAAACOPQIoBooBmwChaAABg4pnT", "JgGJgGWBoTBMChsDh5wAEABh3IqV", "0sAsAAABNGoKgNgJwAEABhWpnU", "BhmHYTBMBoFAQACk7AmpAAABhXtqV",
  "DbCwVWgFoA2ApAAABg3pm0", "GsqsArAQjIAEBgYkAAiIMJRHACAwNgAZQoz", "GrgLgQjIAECgYkAAiYNhwAYOoy", "GqLCAAIHAwWyYAIHAwEACBwMAXooR",
  "RgZwLgTUscAIJAwwGuAcE1smACCQNhoaUAsBiaLp1", "BsYGcC4AAAQWBXAOBiprnACCwNhoaUAsBiXKmU", "bnAWEFLHACDQK2DABBoEOAlBqlxfgCDQNhaUAsBh1Glz", "YMAGDAaGAcwAYBoYBoMAc1smACDwMwOaBpUCwBjVkp1",
  "DAcwZgLYMAEIgQDADzA2YFgGAAABNFzQNIgABi5ql1", "GhgdhsAAAQmBAYA9gsHAwWwDABPHQNIgABiVqmU", "GhgdhsC2DABCoEBgD2CwcDAlNIgABh2Klz", "DV4BeAmAwNIgABh4Hoy",
  "YDzAUMugDmBYBgRQw1IgABi4qmV", "BoMB5gLYMAENgczADA5gWAYGwMw1IgABiZql0", "BoYHsC2DABDoFNgGDsHAw1IgABh1Glz", "1TAMUAlmD1IgABh4Moy"]

private def bank59 : Array String := #[
  "BGBxgYAAEpYqi4cAJSAAEAQFcA4GKoucAIAgNhIyQ8AsBi3KmV", "DZqWDgBJGSlg4ASRWwGACSMFLHACAYCtgwAQDAQ4AOAsIyQ8AsBiVGl0", "GAwYDWwGACWOYC2DABAUBqCYFgAAAKTYyQ0aABi3Kl1", "aGBhgYAAEiHYAAAgOA7BYOBgtgDABREyQ0aABiVqmU",
  "DAwwMAACTDsAAAQJAVsAYAKTsFg4GC2AMAFMZGSFgABiVqmV", "BoYGGBrYDABKh2BbBgAgWAq7BYOBgSmSFgABh2Kl0", "N2AAACXCtgMAEuEMAAACTgwlEcAIGgOSFgABhZQoz", "G+AijBIrglgABg4Loy",
  "GxgRgQEACCICmBlgABg3toR", "s4FYBWAiIAEEwGYLBzTQmgABi4Po1", "GA0zD2uA64DMIhHNPGgABiYOo1", "DTDsGMOAw4DMMtQI9PGgABh5Np0",
  "bYSgABEhmCYKgWBPGgABhWppT", "G6gagVgWgABg3pmy", "hgOGA6Ta7wAEaFcBcCdJAAg6A0m13gAI3A2HHlmEAEABi5wqV", "GYGYFwRgRgHBqYCweeEAEABiaOp1",
  "bsGwaEwTAoLA4eEAEABh3Ip0", "3Q0KgqCsCEAEABhWpnT", "WFhOAAEVBmCYKgmEAAnKwJowAABhaNp1", "BthYTgABFwZgmCoJhAAJorBowAABhWkp0",
  "NAABGQddQNQKwIwAABg3pmz", "GiKAACNg5gZgQEACFYCAACIoCMBgAYvoS", "Bui7BsEBAAhaAjgpgwAXuoR", "DbwVbBgAheAmEAWonw",
  "HDgUEIAAhIAAQmitAM8DJxQQRsNoABkVpm1", "GrAwuAuBCUgAQzAYNlwAEEbDhQQRsNoABj4OpU", "BswTBEQAIagLYsABDHYNAQRsNoABjXuoz", "BGT4eAAJzGT4Nd+AAnKsArAQlIAENwGDZcABAhhSQ4AQ3AbAVFBB0NoABkaQpV",
  "bGT4eAAJoxk+DXfgAJorgLgQlIAEOQGDZcABBhsOFFBB0NoABj5wpV", "DQAAE8WuDAATxVgFYCIgAQ7AWxYACFDB84zgBDsBsFBB0NoABjZvo0", "BpKuAuBEQAIegLYsABDhsOBB0NoABi3toz", "2DXcABAQYQABAQYQABD8BgtkwAQ/AYCABD8Bh0NoABiXooS"]

private def bank60 : Array String := #[
  "DAZMB8TBMFuAYhRruAAgYKwacWy2AABjXEqV", "DSYDtwDtwDrATBzEAQUGcWy2AABi4JnU", "N4mCYL4DEJQABBwVgWy2AABiWkpT", "FIRm7sABOYRm5sABOWwjN3YACcp4Bp4BnwCYOYgCEg3qEEAABiYJnV",
  "CwsAgLgMuA5g1LSi2EAABi4np1", "NbAAAATxAACGg+FeAdeAdYGSi2EAABiZJm0", "BoQEuYGYERAAgNAIwGC2EAABh4Poz", "aAAEAgRDEDxA7gSEAABg4pmy",
  "QpIcAIEQDCchwAgRAMoAAJSHABwEFSHACBEAygAspgB8AABg4GpU", "BwYc4tdsABJFjDgMOAzC5ThFrvYACko5oWAABh4tp1", "GmHKAACWLGHAYcBmFqpoWAABhYOpU", "UhJiAIJAzhJiAIJArwC8BMBgIAABg4HpV",
  "dMAfTAHKAACTDsCYGUGmGppYAABh4MpV", "2DYJQAASodWwAwAVkoAAACjCQpZoAABh4NpV", "DMDMBVbADABVEoAAAClCQpJ4AABh4OpV", "GGYcoAAJCDqupgSgAAFOFFJAAABhYLpV",
  "aAABIwaXMDMCIgAQQgFsWAAhMDCOAAEhgRgMJAAABg5vo0", "NAAAkoOwbBEQAIIwC2LAAQqBhHAACRQJgwAXtoz", "1xZgmCAgAQSgFsGAAhcCcKsCgAXuoS", "FISYgCGQM4SYgCGQMJEQBDIFeAXgJgkIABKTAwYSABh4HpU",
  "ZoB0cAdHAHkwQjPQACSMpwj4AAUnJzSRmgABi4sp1", "Ddg2CUCQgAEsVbSRmgABiYMpU", "LguAAAApK2AMAFJjAkIABIhAAAKYwpIcAILQDOOBmgABiaQpV", "boaCswSEAAkwkqhOBmgABh4LpU",
  "2EcAAJUMItdsABKhzAzAiIAEGIBbFgAIBgIwGBmgABhYPoz", "bytcMABLhzAzAgIAEGYBbBgAICgIwGBmgABhYvoS", "JTCOAAEhBhFrtgAJCDsGwREACDUAtiwAEBwGEcAAJXAmDHgGgABhZvo1", "NAAAkiAABIwWuGAAkYOYGYEBAAg3ALYMABAkBAAAlkCMBhYGgABhZPoU",
  "NAAAljCOAAElBhFrtgAJKDsGwREACDkAtiwAECwGEcAAJbAmGgABg3koz", "DSVxdg2CAgAQdgFsGAAgaA9CmDGgABg3toS", "GtcwAEDwEAAIHgIAAQegFbBgAg9AJg4WgABg4Inx", "Na5gAIIgKIK/ArFEAVonw"]

private def bank61 : Array String := #[
  "DVgWCuCeTmAIhjTlkP", "BvwfAMFjmAIhiWnku", "aEAQGEIhhTkkt", "wVIBtAMBFgaB3BxGACBwBh6Jo1",
  "aMFSAbQDARYXBxGACBwBh2Jo0", "bYLAOBsDgMAwMCBwBhXqlz", "GAYDDMOw0LgsJSUgIBwBi5Jo1", "NDQWA4DgtYsFJWABwBiZIoV",
  "bYLAOAAAAni54wACeOwOAwDAwoABwBhZql0", "3hwKAl8KDAwxwBg3Klz", "NWA4DgmLBwBg2IoS", "0sAsCmBwBg2Hkx",
  "GBh4JgdEDgIzUFQLAAACMpVRbDoj8BGVUWwPAEZtYAAsBh1EmV", "NTNS4HRH4CKMlLDgBFGKlhwAiilbIHRG4CKOYGYEtgYAIoiJAAsBh1Gl0", "FhYLAlbIHRG4COOwdAtgYAI4jAMAAABSdCHAaABiXKl1", "3jhwTA6IHARIfDgAAESEwMFsAYAKIiHAaABh3qmU",
  "DjhwTA6IHARYXPWwNgApK2AMAFJ8AAARYTAwWwBgApjYQoAABh1qmV", "BvHDglbIHRG4CNC54YABRFXwWwMAEaEwMCUQoAABhWKl0", "BpYBYEmB0QOAjwpWyB0RuAjwzAoAABg5IoT", "EZJgdBwOArwzpgAAK8Mo0TA6LgcBXhjSegAArwpWyB0RuAiIOYGYEtgYAIiCY0AAsBh1Gl1",
  "HDhw4JgdEDgImD4cAAAiYJgYLYAYAKyYsAaABh3qmV", "4cOHBK2QOiNwEVBc8GAAVnfBbAwARUEwMFTEgAABhWKl1", "DZwAAJkMZ4AAJkJYBYEmB0QOAi4KVsgdEbgIuDMEgAABg5IoU", "GspYBYEAACMgrYGACMgzAAYnkz",
  "acBwSYHRA4CNgpWyB0RuAjYNgAYooS", "GnAcFotgAVnkx", "DZgmA7UDgGxA2FgATkkQ", "QYA0GAMMDscAwmCYFgqNeOAbMCYYetk5hQ5Rwhm6Nn1",
  "BqGAaGAYwZQMWFg4SgYetk5hQ5RwhmXNn0", "GmGlgHOBMDh2Fgetk5hQ5Rwhl4soT", "DZgFA5wHCwsNk5hQ5Rwhk2rnS", "GpwHUFhxw5hQ5Rwhj2KoR"]

private def bank62 : Array String := #[
  "bYDBaABg1JmQ", "BQwBsGGcBhcHDHDigjiGIEABkYup1", "GsGGcBhcHDHCgjiGIEABj4OpU", "EwTA54YABSZwJwHRWxCdsAhi4WFgYpIIZgABjZso1",
  "2YFZwJwHQwACBC4WFgpIIZgABi5LoU", "DbCoKgdFbEJ2wCDDRxxIIZgABiYMoz", "NqCoHQwACFDRxwIZgABh4roS", "a562ITtgEOFbEJGwCHCMEZgABhVJmR",
  "DXPwACAgiKMEAVIlw", "CLAMuA+gqDhijhUDUcI4BwBi6LpV", "NiwDLgPoKg4Yo4UcI4BwBi1kpU", "b8GwfA4CAAAQxMMcI4BwBiXKmT",
  "G+gegMDBcEI4BwBh1Ily", "BowXBAQAIMM4BwBhXpoR", "Dw8NgsJgGDsLCssIoGBwBjWHp1", "NFA9g2AAAEUYwFCYJgaCsIoGBwBi2sn0",
  "N7A7AsFg8AAAgIIwYIoGBwBiXqmT", "wehoAAAiQiAAACcsWFg4VAgIYChwBi5tn1", "D0D0BzwYABWdGC4JSwkgBwBi1Il1", "G9gdgWAAACeLnjAAJ4rB4AABBwRgywkgBwBiZqmU",
  "N+D4OCVwEAAAhIJggkgBwBh3KmT", "BoAAIiC57AAIiCMFwQEACFg0gBwBhYpoS", "NMUw0ICABDQZwBg3JoR", "DZgmC8VwBg0Hkw",
  "C4FwNcDGBhQiBAEJlBUES0AJBj5oo1", "DbA4M4NsDmC4DDwcUES0AJBjaQpV", "3hQ1DeDsNBgQUES0AJBi5wpU", "3QaDaDMMiBAECGES0AJBiVooz",
  "BrwbwYwS0AJBh1poS", "EoDSgPijo5gyBgQcEMO8AJBjYNp1", "GvBmAeBngYwQitiE42ASR4iBAEOGEMO8AJBi5Io0", "DfDIHg3gxgMO8AJBiWJoT"]

private def bank63 : Array String := #[
  "DdgSDMIRWxCcbAJEJEQIAgYMIBwBhXIoy", "owDIUNQ5gKDhijQ00gBwBi4tp1", "DSFDUOYCg4Yo00gBwBiYNpU", "B4eAAABSXg3gxghFbEJxsAlwwitiE42ASxiBAEJBpDdABwBiZoo1",
  "G+CrwbwYwAAASIQAAJCCtkEjYBCwbdABwBh5JoU", "0QkOQzCEVsQnGwCRgwitiE42ASYYgQBDQbdABwBh4Ioz", "GyHIZhSqKtkEjYBDwZwBg4poS", "FKAdKAZgGB9BMEwWCgxY9CxYABi4vp1",
  "CgPcwJgzAjAULCoGgrCCxYABiWsn1", "BrYDwPAsHAAAEsRgyxYABhXqmU", "eCQkAAACkueGAAUlwIAAAkQmCOAABg6KmV", "DXgkJBVwIAAAkwmCOAABg3KmU",
  "BvIHIFIFIAwOAABg1ooz", "QwBkMAaaYGYUEcgQAJcJQdadB6AABi3JpV", "aDgHMDYHDYCwIYBgAASEEYGOdB6AABiZqmU", "DQoDsHgIeBwRgMAACRgmB6AABhVGmT",
  "JAGAAAmQgkAdIAwUUxCx8AhMC4FgAQBh1Il1", "NOAYKgGA8A8CAAAk4NgAQBhVGmU", "UGAwB2ADAHMEwcUc4AgCwBh2HqV", "1sCjo+GwFgAAAlYIgCwBhVqmU",
  "BBgBscJUAAJsICgBowHKAMEgQAJaCmSBAEtBkNaAABh2JpV", "GtgTBw2AsCoAAEvBJdaAABhZKmU", "eAAAApNhCSgABSSHgcAAACmIAAEggTAAAAow6AABg6KmV", "DXgVsCHgcCUAACQwJhS6AABg4KmU",
  "GwlQAAmYJijB0EixAgCAYDaAABg3Ioz", "WDYOg2A8A8CAAAkcCIHgAQBh1GmV", "GggAAAJ6DkGQDBUHgAQBhVIl0", "NgsNgmCYGg+ErOCgCwBiZsqV",
  "DWwOGwDQM0DWAAACTQKgCwBhVqmU", "CpAMAABMYEOAxgAAAKSUEYChYABh1Il1", "DWwONgbAWBUAACUQIwEqhYABhXqmU", "8BHg8AAABSXPDAAKS4AAAFMQAAJTAmAAABRhEAABg6KmV"]

private def bank64 : Array String := #[
  "DXgI8HgVcCUAACVQJhSmEAABhXKmU", "BrnjAAJmCYowVAsLGEAABhYIoz", "KwGmrAah0F3BwxR4xawaABi5uqV", "anuBuBOAocVAxawaABh2rnU",
  "cBsGwUgUgOoGAAUmgIAEugRsLSAABiVqqV", "Og6CoKgdQMAAojpFEAAE5gc0LSAABh5rqV", "bISDnhgAFMdRgYrSAABhVIl0", "BsBsAEAEDIMgWAAACQYDIJACwBh1qmV",
  "MMwwUAwAAE+FYJgGCUEQAJCgKYIEASFAZBYsaABiWJoV", "PA8EJFAACsgAAFMdcFQAAJDgJhRIHAaABh3qmV", "BsBsAFAMAAAoQrBqAABIkBGDJBotYABiXqmV", "2A2AAAAUYdc8GAAVlYCUAACRYDGC1SYhPHwCagmBdDgABiZKmV",
  "DwPBoAABShVcGUAACRoCYJINDgABh3KmV", "hIoAAVkAABMMB1zwYABUhJRgpSgpAoAABhVIl1", "BsJUAAJ2CAAAnYLnjAAJtAgAAJtAjAIoAACYoDECAIXgMoAABg5oo0", "BsJUAAJ6DornjAAJvAvCmA4LECAIYgMoAABg2Ioz",
  "BswTBKgowAABDMBQkDAILQCAYHky", "BswTBDAAAENQEAAILwCAVnkR", "DbCwjDcFQkDAIMQCAWHkw", "JMAecTBMFh4RoCJYisRAFJBl4kp1",
  "arAKwFwTBYCJYisRAFJBlYPpU", "CTAMuA5ThFCfAwCk8TBMDgQmgZYisRAFJBlYpp1", "aXAavEwTA4EIZYisRAFJBk4IpU", "DRguC4FxQkbAIMMZYisRAFJBk3poz",
  "BcB+HYGEYEYCwZ0jNCR8AhQuGgPgisRAFJBlaRp1", "BpoGIfDEwTA4JQPgisRAFJBk4pp0", "BgYLgKitCR8AgIKoLHACAgngHgSEgYBAQQAAgINh4IrEQAxJBlVGl1", "IwDIwDeDjYHgcFsQkbAIGCtgwAQMEwWwAwAVmw8EViY0FJBlVqmV",
  "RgGRgG8HGwPBrghIGAQUEAAIKCYK2HgisRAFJBk2Kl1", "NJQAAE6FgYLguBcUJGwCDg3gisRAFJBkZpo0", "3lww0NBcUJGwCEg3gisRAFJBkZJoz", "DRguC4FwGACFgwisRAFJBj3ooS"]

private def bank65 : Array String := #[
  "OCgyg4RohPBgEpmCYPBEoUEz5AAJBjZRqV", "GVBwjRCeDAJIzBMDhKkIoTcDAKyigYImSAAJBjYuqV", "G6HociAAJYzBMDgqlCgmSAAJBi6QpV", "2EUJwMAkQwi56E+GASIRguC4FxQkbAIDAwmSAAJBiZpo0",
  "BSAAApMqYAAFJhFCcDAJMMIuehPhgEmEw0NBcUJGwCBQNISAAJBh5po1", "1UAACVC55gAEqEYLguBcBgAgcDKSAAJBh5IoU", "DYRQnAwCXDCLnoT4YBLhMNDQXFCRsAgkDSAAJBhZJoz", "GiKYaGguAwAQWBpBg3IoS",
  "6DQ6DQqCoPBbEJGwCDQK2DABBoGiloYPgEGgZFHAAsBiVEmV", "NVNaEj4BB4FUljgBB4FUVoSPgEHgVQWOAEHgTwDwJCQMAg8CAAEHgVHAAsBh1Gl0", "EcA9QEcA6UA5gXNCRsAhECiYGAQiBWw1FAaABjVpp1", "TBoGAYGAawagISBgEJgQAAhMCMAAABRFfFFAaABi3Kl1",
  "CM1AABWYTlFCXgYBWdY6DwsLBQUKPFFAaABiYOqV", "N2Cw2CwmBQqCoGglFAaABh2rnU", "MwOg0OgqCoBgXAYAIZAogBgEMgbFLDgABiVooV", "G0UOetgbABRFbAGACiLgQtiEjYBDYFbBgAhsCYLYAwAUoVLDgABh5KmU",
  "lGE1sQnxsApMJLYowAUmU4RWxCfGwCkrYAwAUlz1sDYAKYrYAwAUxcFsQkbAIdArYMAEOgTBbAGACnDIoYAABh1qmV", "GyjCaE+BgFEYSUAAKIynCKE+BgFEVXPDAAKEJK4ISBgEPgQAAh8CYCKoYAABhWKl0", "BswTBLYhI2AQBAUJAwCAICMAAAEnBQkDAIcQCYAABg4nkz", "DZgmCWwYAIBgIAAQDARgkUAAIcwCAYHkS",
  "NsLCWxCRsAgKAoSBgEBQEwQkDAIdQCAUHkx", "NsLCWwYAIDgI4KYdwKAUnkQ", "asCwVwXAhowBpSAMAXFmv", "Brg4WhoIaMAaVgCASkmu",
  "1hhCRgDS0AS0BYAFQmACARhit", "pgGpgG1AewbA2AEHhgYKCJWpTEVgA3stnVImV", "NzA3YDHAGAMCDAM4IwMRK1KYisAGYtmZrpU", "bsG+BlAYDBDAahK1KYisAGYtl1kpT",
  "DSgzASgGPQNC1KYisAGYtlYKly", "FwODhxMEwLBx8KE45qrVIisAGYtm5yqV", "a4FBWBWAKAmAYI5qrVIisAGYtmZNp0", "NKBKASgFyBgAljqrVIisAGYtl4JpT"]

private def bank66 : Array String := #[
  "UwHLAcsBtgEwGwUlMHACRDOWWBgABiaSp1", "bWBzgbwFgeFhWWBgABh5Lp0", "LgLgQi562ewASoYRc/wACVCMBQKODxgABiXpo1", "BYwB2MAfsBrYDABLhzAJA2KgGBQUEChgABiYqmV",
  "BsBsBoN2BU4DAw2BRwBgABh3ro1", "BowEqMAjALkDABIwQAAE6HsCwxwBgABhZwpU", "DTBMBMBcgYAJKDy/BwhgABg4OpT", "1bAYAJOC4tgUBgABg3JoS",
  "BzAGcwB+FYH0FhYOEQTgdEGoYEgABhzkkV", "a7AZwJgJgLA+BsOGMDGYEgABhZql0", "a+BqCwLA4RB5RmEgABg1Glz", "BqoBLMBQUgABg3MoS",
  "BROBzgcwQAJSQWB4WE454AABh4wp1", "DJUhFz74ABWRwOEXPp6ABJFJgcDCMEXAAABiYrqV", "NVHAxwOQIAEsUmBwMJQXAAABh6QpV", "Gwi5/gAEiGEXPWz2ACRCmBCLn+AASEG4BgGBMAXAAABhZvo0",
  "pAAAUmVMAACkwi5/gAEmGEXPWz2ACTCsEIuf4ABIwdAwMFg0AAABg5vo1", "aqAABKhWwGACVCmAAABJQbgGAYEwJAAABg5OoU", "NhFz/AAJcMIuetnsAEuFYIRc/wACTg6BgYLAAZPoz", "GiKsEi6BgYLAAXLoS",
  "G1gVgGEwWEwAXNnx", "cDOA0A0DwmBQMIxQw7COoABkZQqV", "NOA4DwDwMwPQBgzAMEw7COoABkXuoU", "GeYAABSbuw4MMEw5DOoABk3Jn1",
  "BwHAAAAURfDAAESE8A8DMDRgGDMAwwTD0OoABkaOoV", "NUFDV8MAARYUgSDYDAw2AwTD0OoABj3IoU", "OYD8wDlOPAAI0JYGWBrBB7pTj+AAUnMwMFgcMEwxLHIABk5Rp1", "N5gPzAOco8AAjwlgZYGsEHunKP4ABRHMwMFgMEwxLHIABkZxpU",
  "D4BqCgsAAABSVgcEQPCMwMMEw7CHIABk1GmV", "bjgHjgGq+AwABQhqAYBgTAMEw7CHIABkXuoU", "EsA0sAwAACkgAAioKoAAABRhKCMMEw5DHIABk3Ln1", "BjgHjgGAAAURfDAAEXBAAAKEKYD4DAAFKHRgGBMAwwTD0HIABkaOoV"]

private def bank67 : Array String := #[
  "blAeUB6vhgACMgsqwPgMAAU4TAwWBQEx0zoHhkXIoU", "BB7pTj+AAUmD3TlH8AApJ4D4DAAFJAAAKSeBWHhQGxMiFnhk1Gl1", "Ng90pxWz9gAojB7pyitn7ABRH4HwWwZgAoitgDABRH4PDNBQGxMiFnhkVHmU", "EHulOK2fsAFMYPdOUVs/YAKYpgPgtgzABTFbAGACmKYCwMVAMGhQGxMiWHhk1qmV",
  "BsHulOP4ABQhg905R/AAKEKYD4DAAFCElTAWBjQGBQGxMiWHhkWKl0", "EHulOK2fsAFGGD3TlFbP2ACjCsD4LYMwAUYVsAYAKMKwOAAABScMFsAYAKY6FAbEzoHhkVImV", "bB7pTj+AAUoYPdOUfwAClCsD4DAAFKGlWBwVwwJVAbEzoHhj1Il0", "DXxwABE4GsCsAwmCwmFAbEzoHhj5Noz",
  "DXxwABFIG4LgYsOIbEzoHhjWkoy", "a+GAAIrArCrAsFi4Dm4AMNYAYbEzoHhjXFmx", "bcFwMWHFkzoHhiXtnQ", "boaGcEUzoHhiWknP",
  "GuDhI0FHhgykmu", "4zMLDGwNsDeAwMME4FngBiaRp1", "DeMzCwxsDeAwMME4FngBiYrp0", "GdgcC4GGBKeAABSbCwywcQFngBi4rp1",
  "N7AOCpgKYCwVlgcQFngBiYtpU", "MzCwlPAAApOwewbwSngAAUxMDDLCQFngBiZRp1", "3MwsFdg9g3gJTAwyQFngBh5xpU", "1MCwh4AeAMJgvCQFngBh5Noz",
  "asHESASAxYVngBhWkoy", "HBwcDEgx4TQEPZIFg8Bi6PoV", "GnBwcDEgx4TQPZIFg8Bi3koU", "eAXAUwDwA8AugDABSTCUZ7JAsABjZoqV",
  "DUgNArAkAkBdAGACiLEZ7JAsABi4oqV", "GlgFgItgDABTHWR7JAsABiXHkU", "NuAwY2DYIAACVCYRbgAxGgBpAsABhYlmz", "NOgOXYNgjCsABgzlky",
  "C4O4Ow0CEg0g6wRxIHgBh6Rp1", "24O4Ow0CEg6wRxIHgBh4rp0", "cZ5+FhhwbwGBhjhQgBYYBi4rqV", "DYDYBwSMAjAWC2AGACs0Z0AAFEdPCAHgBiYtp1"]

private def bank68 : Array String := #[
  "Z5+FhpwZwbwKmBhijgg4OABi6Rp1", "b8HwWFeBeAYTBErgg4OABiZto0", "aEAQcWQZAxYQg4OABh2koz", "C4C4G4FeBeAYWEbXhBwdoAhkZpqV",
  "1oGg6CyDIGOLXhBwdoAhj4pqV", "TBWBMFYAwXgRhhy8IODvHHBk0nqV", "BcHSBcHSAuAYHrwg4O88BkVpqV", "XB3BrgFQHpgrbrwg4O88BkYJqV",
  "BocJFAACs6HrQSrGtrwg4O88Bj2JqV", "mCYBgRbADABWdkZdeEHB3gBjXHkV", "baBaAYAAAJiCsCwRheEHB3gBizlk0", "G+HgYMLAsEYphFuADFeAGEHB3gBiYlmz",
  "DfCuC4DCsBhXB3gBh4Ony", "NEGMcHCYInB3gBh0lmx", "DbQ0GLh3gBhXEnw", "CLcAGLcAMG4AMW4AXtwAYtwAsbgAxbgBagAxbgBU3ABi3ACig2ACxhAB8L6rOBjTFmx",
  "jYA3CcDnAzCYE1DzEHKCUCAVQBj5Ep1", "GtgNgNgbYGwsCwKCUCAVQBjWKl0", "DPMAAApN4HeB2QcMWEo4UCAVQBjWko1", "GqpgJgQwWHE4UCAVQBi5opU",
  "1YFgjDgiUCAVQBiYopT", "B4PguQDuQDxwAAATlwME8dQ4BQBi6Kl1", "DXg+C5APHAAABNFwME8dQ4BQBi3ql0", "DWgTATAhgdQ4BQBiWIpT",
  "+ASB8HHjgAAAmQuBhQYVRQ4BQBjXql1", "Bv4H4FMBABNhVRQ4BQBi2Jp0", "BJgGTAaKAcsBzgxWEHwIBCQUsexQ4BQBjXLn1", "DUwBg3AmAgAnwqzgAATIcexQ4BQBi4Mp0",
  "LAAAAUl8BgACkmHQTAQATEEAAApjOAABNhSxQ4BQBiaMp1", "DVgVMOgmAgAmYJLOAABOhSxQ4BQBiXsp0", "3l9ATATAhgUUoJQ4BQBh1ImT", "DZgGAYAAAgMDMY4BQBhWHkS"]

private def bank69 : Array String := #[
  "FmAdmAasBsBoGwLYDABKRgUFAHssABiYKl1", "bdgHdgGuAYZ4eAAAEkTDHssABh1qmU", "D4N0B4DgOBdAGACkrAsBgxoAYsABh5QqV", "NWBYHwJbAGACiKphTAYsABhXuoU",
  "CTAOTANyAAAAKSWAoILAcAEAg0CIA0sABh3MoV", "BwcHQAAACiNrFYQAQCDwPgAsABhXLoV", "BrQNB8GqVB8CAQiBsABg3En0", "LCwd4A2NgSDpwDWygMgEhBjAHtYABiVpqV",
  "pwDpwD7A1hYLBYFsBgAkYIwOGYAZYABh6Kl1", "2qA6oD+DHDhwWwGACSgmFGZYABhYKl0", "YwDcwDcwD7AYmBoNYAAAJOCMChIChYABh3qmV", "NJgMmA1dg1BGYDg+BAIbAsqhYABhXMn0",
  "BYWD4LYMwAUkAAApjsCglcBwfAgEOgQAAClCoAtYABh3Mn1", "CwLAAAAURAAAKENphTBABAIfAvgMAAU4RABYABhaOoV", "1wcNWWYrCACAQBAXwGAAKCDYABg3LoU", "zzcNw3woMgAUlYFgMGE0D3gABh4NqV",
  "BqwLA+AwABRF8FsGYAKImFMEAEAgKAvgMAAUUH3gABhXuoU", "CwLA+AwABSZ8BgACmL4LYMwAUxMKYIAIBAcBfAYAAo4NgHgABhXuoV", "asCwKxKtgDABQhMKYIPgQCBIDIvgABg4On0", "Dg4AAAFJgAACjCtgDABRhYrCD4EAgWAgAAFLB0AAABg4un1",
  "1wcFZ8BgAClC+C2DMAFKFigAgEDQF8BgACmg+AABg3IoU", "fAMAAVRcHDdblYrCD4EAgeA+KAXLn0", "2YBgGAAAIIgIAAEngVsBgAk8DMYAZHkT", "DbAwMAAAgmAxC2IAVnkS",
  "GmBgwsCwSYKAUlmx", "BwFwCwOGDGDRgOglr0UcBBcBg+BAILgNA+LxMADYAhk6On1", "BQ1wOAcAcB4DAwYcELxMADYAhk4vp1", "C4G7gbgV4F4BhYTghBMADYAhkZto1",
  "BrQdB0FkGQMcQhBMADYAhj4ppU", "N6DoLIMgY4hMADYAhi5Noz", "4sLBLZxI4CEICww0E4ECEGSQB08BkaRp1", "N4sLBLZxI4CEYCww0E4CEGSQB08BkYkp0"]

private def bank70 : Array String := #[
  "BqYCWwiRwEJQGCWvjRwEJQFKMAFmGADZIA8Bh2koz", "LANMDumDmDGDrCACAQnAUwMQz1AA8Bi3uoV", "aFgGmB3TBzBjB1hB8CAQpAUwMz1AA8BiYOn0", "BIchgAAFJqgOqA5w0GJQxIAW8Bi0npV",
  "JgMmA3g48cNcDAhTw1AA8Bi3qmV", "sCwamAmBGCphKGFAA8BiVIl1", "BpLeB3gdOAYWEAAAnQmFAA8Bh5to0", "3IPIOqBji5VAA8BhZNoz",
  "Dg8DPA7ioGOIgw7gAABh5No1", "b0CYCYEYLmBgAmiYOIoAABh2Ip0", "opYDgBSVsAYAKSySlkHACqJ4GZQAACeLhhJAAsBi1Gl1", "DwLYAwAUReDTAN4N4PHBwAAATITDRUMIoAABi2Kl1",
  "DagXAXApQJQGSIIAFSGcMIoAABiZppV", "BqYCYEYEq2AMAFCFcwMAE6GMIoAABh5Ip0", "CkrAsEwAAAUYVsAYAKMK5gYAJ8LEIoAABhaIp1", "GqrAsExSrmBgAmILEIoAABhVop0",
  "DZgGAYAAAgFAK2AYAJmCYscKoAABg2nkT", "GmBgwsCwUATlky", "B6AdhYCwGYTBiHEwZghhYNFJBj4LqV", "BpmAZmAaYEMHwQhhYNFJBjVIl0",
  "BrwPAwsHwLAMHBhYNFJBi4KmT", "GBhgdHIHeDFhIAQCRDaCgikgNFJBj3tpV", "BGRgAArOpgJgQwfBKCeANFJBjVIl1", "BrwPAAAAni+BgACeLCwfAsAwcCeANFJBi5qmU",
  "bISBLjgEDgYEeANFJBiXqmT", "XBcGZToAwAnK50A4ATlU6AcAJyYUgAs9QAZCS8AGVbZBk5mqV", "NAsDKCUCUCMDWDaFENLwAYJBj5wqV", "Diw0wmCYPDFccNLwAYJBjZvqV",
  "DUwEwIYPg+BcwMAEyGNLwAYJBi5Ip0", "UmMmAACkrAsEYBAECqMXAcAKkNLwAYJBiaIp1", "GqrAsEYBAEC5gYAJ0NLwAYJBiYop0", "GzBMAwDAAAEEYBWwDABPh5bwAYJBh0nkT"]

private def bank71 : Array String := #[
  "mBuBuBXgXgGEwAgE5hCsJrQiwAhk5Jp1", "Cwb0HQWQZAxMAIBNGMsJrQiwAhkYpp1", "2oKgKAoAAAgpAIAAEhgasJrQiwAhjzkkU", "FQVAuAuBGGlsJrQhxQBk2Jp1",
  "GQBYB+gWMAdjAHDACAUEazsJrQhxQBlVImV", "NBcBcCV0wmAEAnQxvsJrQhxQBk4pp1", "RkYAAKzq4C4FUBhKMsJrQhxQBk6Jp1", "GxkYAAKoqtA0ESsTACATEGMsJrQhxQBkVpp1",
  "NmCYBgGAAAINQCAABJ4GAAATMGlsJrQhxQBj2HkU", "FhYGBgAAEG4BAAAlECAAAUlbAGACkwAACaggAAFOGwmtCNABjaHkV", "2wsDAwAACDkAgAASmBVgAAE3BEWwmtCNABjVnkU", "GmBgwAACM4CsCwUiwmtCNABizlkz",
  "BpgYMLAsEAACNIDcKAACLsA2tCNABiYlmy", "DWGMcHCrBXoFtCNABh0Fmx", "04GGDgggWdABaQgAiNABhXjnQ", "aoZihOgAtIwAdABg0DnP",
  "b4AAWkoAISAsATAhu", "GsMAAMvYAYAFcKAC5gKAUhit", "NgFgWDBgsGcMWKAynj0slnDBl5opV", "NsGoAqALAKBYKcIAailDgynj0slnDBl0FnU",
  "1sAsCwYMFgzjIynj0slnDBlUDpT", "DbBYK4cdA4BpCcCnj0slnDBk3HkS", "OAvAOCwsPgwwpBgiU8ZklnDBmUDp1", "acHwSAEAki10hhAJI1sBgiU8ZklnDBl0HpU",
  "NgFgWBgYLBnEp4AAFJskGGU8ZklnDBl5Ip1", "a2AWBYGBgsGcK2GGU8ZklnDBlZopU", "BtgsAAAEmFrhgAJMNcGBwGU8ZklnDBk5HkT", "DeHClohhQU8ZklnDBkWnkS",
  "mwGwCwLBgwWDMrKEU8IslnDBl1Ip1", "GsXBcBwCgCBwGgKEU8IslnDBlTAh0", "G2FgsA4FODjoHANsFwEU8IslnDBk3HkT", "NgboDoBoBwI4UAAAnLhADdBorAinnBXdnDBl5lnV"]

private def bank72 : Array String := #[
  "GoGoFwXAcDIGnBQpokA5wBizAh1", "BYWCwAAASoWuAwAFZ2tARFNAgBwBiWHk1", "DbCwWAcAAABMha4MABMhpwYcNAgBwBh5nkU", "bxw4FAy1RlAgBwBhWnkT",
  "amBsGwGKYWAgBwBhYrny", "DVg8PBjhwBg1pnx", "0wMNBwBg1JmQ", "GwCwCwLAwMFgZNS5wAhMxAAhNIUABLxiaJp1",
  "NbALALAsDAwWBk1LnACCMxAAgjIUABLxiUmp0", "G2FgsDHqXOAEMUQAAIY1LxhUHkz", "DjhwXAp4GTUtCZ8AgQzQkTAIEMwBAE5cAADxhaIp1", "DeOHBcCngZNS0JnwCDDNCRMAgwzAEATRcAADxhUop0",
  "NXA0HgY9S0JnwCFDcFwISBgEKHXxgzjkT", "YGHgx6lzOifgIcKgoTOgDgIcLJqWhM+AQ4ZoSJgEOE80ADgJyoAAAhhaIp1", "0wMPBj1LnACAgqAAAQEFiVLPNE/AQEFJ5oE4CAgoSAMAmioAAAhhWnk0", "Gsepcjon4CBgxOgDgIGDA6AOAgYLHqWhM+AQMFx0DgG9AtOgcA3oFCQMAgYIhgzkkT",
  "NgFgFgWBgwsDKKWhM+AQUGiEiYBBQck0AgGgBh5oqV", "DbCwWBj1LQmfAIOChIGAQcGtAAABNEAABNhsAGgBhWnkU", "BvHDgx6lzgBCQQAAhINYhIAwCeKEgDAJ0OgBg3Hkz", "DYBYBYFgYGCwMmpaEz4BCwZoSJgELBnHCgAJBiUDp1",
  "WFgsDHqWhM+AQ0FrgwAE0QAAE0UJAwCGg1oAACbCAAAmILjgAABhZnkV", "BvHDgx6lzgBDwWuQkMYBPFCQBgE8QAAh4NISAMAnQoSAMAmYLgAABg0Hk0", "bxw4MepaEz4BAIFrgwAEyElQkDAIBA1yqKAUnkT", "bsGwMepc4AQGBY9S0JnwCAwNgAYrny",
  "UjLgAAoEDGTAABQIGUJxY9S/nACgQMZy4AAKBAwnFj1LucAKBAsepc4AQKBRAAAgUDRiieABLxjUHk0", "Dhw4cNCmgZRS0JnwCBwNEJEwCBwNAAgCkuMUSQADxjUoqV", "N0Gg0GgY9S0JnwCCQNwXAhIGAQSBVMUSQADxizjkU", "DDwMPBj1LnACCwKgAAEFgWJUs9ET8BBYFJ6IE4CCwKEgBgFJcYojgAAhjWnk1",
  "ax6lzOifgINAyOgDgINAsepcTon4CDQMDoA4CDQLHqWhM+AQaBcdA4Bq4C06BwDVwFCQMAg0CYojgAAhizkkU", "BGRgAArYM6Rl4AAK2DKkJxY9S/zgBWwY0nLwAAVsGFJxY9S9zgBWwWPUtCZ8Ag8ChIGAQeBrQAAAKSAAAUxMUSwGgBi2nkV", "3hw4cGPUucAIRAgABCIGsQkAMAoihIAYBQhMUSwGgBi3Hk0", "OHDhwY9S5wAhMC1yEgxgFJQkAMApIAAQmBpCQAwCmKEgBgFGFxiiSAABi0Hk1"]

private def bank73 : Array String := #[
  "DeHDhwY9S0JnwCFQLXAwAFEVUJAwCFQNEtLJby+/QplsBl0nkU", "DZQAASUGEsAAJKDsGwMepc4AQuBY9S0JnwCFwNhby+/QplsBlYrnz", "1xdg2AAAIZAoSBgEMgbDy+/QplsBk4KmS", "Bvh4Mepc4AQ2BY9S0JnwCGwPC+/QplsBkYLnx",
  "DfDw6F4/QplsBjVImQ", "G1xwplsBiVGlv", "QYB50AcGAYMB1gVgGEwTAsE6kxwDawGVBFHCVBgBkaOp1", "DYYDhgMMDuC4GLCwcLFBFHCVBgBj4up1",
  "0MDDA7DFgWCXAXAcIAbeAzdgAz0gBhFHCVBgBjZlnU", "aMHwjg4TQNA4QA3EBolHCVBgBi4FnT", "DUwBgrDwnCVBgBiYIny", "NXAsDgYY8OGiAG6gLYALZsAGVBgBhyjmx",
  "0wuBCVBgBh0Gnw", "BqwZhgBg2HkP", "HgGDwcLjhgwEBKGCoEAHBj0GqV", "GhgGwEwZnAecB4oYKiQABi2HkU",
  "Brh2FgoLAsBgwYKiQABiYtpT", "BtLALAGEwTAKiQABh4Poy", "OwPg+CYFzMAD7Bc1wg+AABjYqp1", "ugGugHYWGrAsBgwjigg+AABi6Rp1",
  "Bq6Aa6AdhYLAsBgwigg+AABiYKpU", "DaWCsAwmCYLCEcAAJEIg+AABh4Poz", "bSwVgGEwTBYMo+AABhYvoS", "DwDwLDwQIMIOcEUk84MBQBjWHkV",
  "DZQAASRpYBYAwmCYLCTziQABiZvpU", "lAABLGlgrAMJgmCwjCcvAACkiSeEAABiZvpV", "bKAACRDSwVgGEwTBYKyeEAABh4voU", "bKAACTDThcDFhYceEAABhXkpT",
  "G0pwHAwx4cPA+AC29ABEAABg4Dny", "G1RoZxwQAXkoR", "DVBQzBAh8AFuCACATjnw", "BrXYAB5QJQoAFuGADjgATAhv"]

private def bank74 : Array String := #[
  "DGAYYHcE4E4BhMFhOpMcA0+ATDzxjgOABi6Op1", "1mAxg9CoKgYsOJjxjgOABiXEp0", "N6Cw1AKBYFgnCAGowClBjgOABh0FnT", "b4bAwYWFhljgOABhVIoS",
  "2wsAgeBAHsNOABg2snx", "1sAAAPobwcdA4BqkA8OABg3HkQ", "MYYB2EMBwwHKCgABbogA4IaO8EaEABjTAh1", "DdgsLBYI4GuYACCLRADVoBc3ABgTgA2O8EaEABi3Fm0",
  "BbgGYbcBtwHjFhYNdRhAIYyMaOOwR4ABjWsqV", "bBthYAAAFEVgWCOBrmAAgQtEANYgGjcAGBWADZo7wR4ABi6Fm1", "b4ccauDhKDXMABBhaIAazAOhI7wR4ABiZFm0", "3sDsCjIETwR4ABh1nkz",
  "GzBMHwPAgD7BoR4ABhXMny", "Pg+CwsAAAJT4LAsEAAEBBcIAa5ANHYAMDMAGOAwzwQHgBi6FnV", "aEAQccAAASREHBwgAAgYLhADXYBEIzwQHgBiSjnU", "DoDoAoEAEAgoLXQYQCCgwAgDwgbwoMJGeeHwABjUHoV",
  "FFwXBRsBgYWFhCIwAArNIzyygABi0Do1", "C4Lg2AwMLCwhEYAAVmERgABVGzZGeCAABi4Io1", "NuC4NgMDCwsFdbJGeCAABiYooV", "3sDsBrgYACjCy5AiGeCAABh1nk0",
  "2YJgAAAkILXDAASEH4HgQB6wNeCAABhZMnz", "DbCwMUIHgQB7QNCAABg2sny", "BrYAAAQGBa5gAIDAgAB7wN4ZwAYHkR", "BrwFCgAB8QMIIQAWnkQ",
  "BqwLBMKAVqmP", "lgGWB1gVgGEwTAsE6UxwDaIBMfSmGLoHVQBl5Op1", "GpgoBrBWAYTBMFg2URwDaYBfSmGLoHVQBlZNo0", "BKeAABSUsAywOsCsAwmCYFgnSmOAbVAKjmGGLoHVQBlZOp1",
  "DVUsAywOsCsAwmCYFgnTkOAbXALmGGLoHVQBk5upU", "CkpwGcHcFwMWFg4WaGGGLoHVQBk4up1", "GqpwGcHcFwMWFg4WGGGLoHVQBkYupU", "G3BuBiwLBLgLgOEANugGTsAGCuADGGLoHVQBj5FnT"]

private def bank75 : Array String := #[
  "Buh0CODhNA0DhADb4BocA1QBhyknS", "DbgcDgYY8OGiAG4QC2AC4HAB1QBhSjmx", "D4PgxMAsBuAMLcBFFFDuSBQBj1nk1", "VBUDoDGtcBgAKy9iEmwB7gqDDgooocQBQBjYMn1",
  "aeAvAUsFYBhwoocQBQBi5xpU", "BqQMgU4XAwocQBQBiYnpT", "FhsDhnAcCgsCwGDDgmSMEAMIBkZtqV", "bsA4DoyHAN2gFsZDgG7QDWhIZIwQBQBjYkpV",
  "GqDQU4DgMWFhwZIwQBQBi5Rp0", "JAQpwuBiwsOJTwAAKSYNgQBQBi6Rp1", "NkBCnC4GLCwlPAAAoiYNgQBQBi4np0", "JTwAAKTKb4LYhOzYBSacLgYsLDiU8AACmLhmgQBQBi5Rp1",
  "1V8FsQkZsAojThcDFhYcEpmgQBQBiZxpU", "NuBwOA4GGPDgRYwAXD4AOgQBQBh5Doz", "boUKChmCBEYALiEAEQBQBhTjoy", "3HBrjAAR0HRQALiMAHHBQBgzAhx",
  "BNuADB5ABk3ABg8gAxbgAweQAYNwAYPIAL24AMHkAFzcAGDyACpuADB5ABYbABcRgA2kc45LxjzFmz", "OwHCgHCgH0GnUHcBwGCwaktYcBLxj6QpV", "GuwHCgHCgH0GncBwGCwaktYcBLxj4LpU", "BqOAaOAawRgw0QA0FAHWktYcBLxjXFmz",
  "GA7Du0OANiwskc0pljABLxkWrp1", "BueawLAw4QA0JAFrgwAE2G0pljABLxj4FnU", "DaA9oD2D2DAAAKTYKan1jABLxkYLpV", "G4HuBxQHFAYAABRFPbgOAwWBTUljABLxj4OpV",
  "BuqOAaOAYAACbCsCwRgw0QA0PAEAABMQbUljABLxjZlm0", "DUoDSgOlcHCYxogBoiAJi0ljABLxi5Fmz", "DU04EAB4oCYGFjABLxiXLoS", "LguAw8PDwWBYJhwgBoqAMHYAMI8AGUcSsrg8DxkYFnV",
  "BYFg3AmDcDYAACSKKOJW0ADxjVnk1", "bXAdwVwHQwawTkkACOg8OJW0ADxi5opU", "DbQPQtA6cGCJW0ADxiWIpT", "GmGYGGcBwAAAiECy20ADxhzjkS"]

private def bank76 : Array String := #[
  "YwBhgYAAEpuw2wO2wPHCAGj4AtcGAAmEDOACGAJBiZlnV", "a1wwAEkdUA5g5g2GiAGkIAgAAJjAxgCGAJBiXlm0", "aYwBhgYAAEsbsNsDvHCAGkYAtcGAAmUDCGAJBh0lnT", "WB3GB2GBza5YACRDMH8HYcwcxiAoAJBh6Np1",
  "BsYGGBgAASYWuDAATRsOw7sPHCAGk4AtcGAAmkDCAoAJBh2lnU", "bGBhgbXDAASodbDsO7DxogBpSAKwsoAJBhXFmz", "NgbgbA2BXgsFJpAAi8DxYcHgABh6Ip1", "DXg6DweChBwYcHgABhUHp0",
  "BvgIODoBwHAAACMwOvgABgzjkT", "DVFa4YACSgmDDHgABg3roS", "XhQB4UAYAAEnBtwcJjHCAGmYAtcGAAnUDGSAGAJBiYlnV", "Dag6g0wAAJI0DBMEXoEAjkDSAGAJBh2sn0",
  "D4lAAFJa4YACVggAAFJ2gNYIwYaIAabgCAAAnkDCSGAAJBiZFm1", "Br4tcXAAURAAAloLXAwAFEeNwcJjHCAGnIAtcGAAnsDSGAAJBh5lnU", "lNrsYACktcDAAUl8WuLgAKYgAAS8FrgYACmLg4TGOEANOwBa4MABPoG9oAAJBh2lnV", "GyngAAURVfEoAAoQtcMABIIElcHCYxogBp6AIAACfwNoAAJBhXFm0",
  "NID0gN8aAAJcPAcBuBhEAgEQwGEQwAYABiXMo1", "PDwsN0KIAASEFYLBigwwAYABh3tqV", "GtgNgbgAAASMGmPSABEcBi9AgERwEwAYABhWIn0", "eB4Og0Ogp9CgACkuDCnAAABhUHqV",
  "BroDoD4lAAFEXBU4DgAABEsBZXAAABgzjkU", "NfGgACUggAASkEAACTQLXDAASaBgQAH9gJgwwAZLoT", "GvjQABKwbFeFgQAH+gLGYAWroS", "DGDAdhgwGcHoWHwx0WcgegILMDxj5upV",
  "bYdhsbGYQIADwIB8egILMDxj1ooU", "CoJg5g5gMMYJkUgARVAYgEAiqAy8eggLMDxkWIo1", "NmCYFVgAABFcBMM8eggLMDxj4nkU", "WFgAAAUkAAApi+JQABSXAAAEWQGYTx+ALMDxjaHkV",
  "DbCwVJXAAAEWwGYTx+ALMDxjXnkU", "BYWAUBnBmDh4AAAi6AyhuH4RECQMDxj6HkV", "BthYBQGcGYOHgAACL4DKH4RECQMDxjzkkU", "OwDjwDlPAAApNwJgbFgWBuFmnjECQMDxj5Op1"]

private def bank77 : Array String := #[
  "DTsA48A1bgTA2LAsDcLHMVYSBgBjZupU", "EwFgFgfB4fBsAAABRhrOYpQAIAhj1nk1", "MEwTB0HQLBgAAIzgNnMUoAkJBj0nkV", "YJgmDjhYAAACnDVnMU40BgBj1nk1",
  "wTBMGrBgAAI1gKutnMU7QBgBj4nkV", "wsLDVXBAAARtAbUls5ilABgBjXnkV", "DXxKAAKUNwUpwMMKLw0QA1rAFsAF0iAC5ilABgBiyjm0", "b8Hh8GLAsE8DwOEANbQBk7ABhzgAylABgBh5FnT",
  "0IBAIEcHCkJBwgBreAJBgBgyknS", "ChgPIIYDg9K2UlPm4CRwKaSmgcBI4FgjAN06DgGuIAzIkoAABiZuqV", "BjoNDoNg9K2UlPm4CSQKaSmgcBJIGaAgwkoAABh5tqV", "BsHpWyMp83ASWBTCU0DgJLAwilbHynzcBJYF0pjgGuoAtlMcA11AGkoAABhZEp0",
  "BgFgGwFgHbwAAAj2AzCCJFgABh6HkV", "GmAWAbAWAbwAAAj6AzCCJFgABh3HkU", "ZgcgRgGMAZjAGiAyBGC2PTmwCP4DKD4oAABiZsn1", "DoD4igACs6iUgVgAAAFCFQQoAABh5Qp1",
  "N6DoGuBgAKY6wIAD2IBaBgQoAABhZroU", "C8NDoOYDoIAAUlIGgMKBCQwoAABh5tqV", "1VEpAGCYOUwoAABhZRp0", "UkAAApi+JQABSaqBjiwAAAKCCoAABg6Sp1",
  "GqktVAxxYGKoAABg5Pp0", "3UDUA4DgYYkAIBL4GUAF1eACoAABg0jpT", "gIVcDFhYcEKeAABhaSp1", "BogIVcDFhYcKeAABhZEp0",
  "kAgq4GLCw4IMEAABhaSp1", "NkAgq4GLCw4MEAABhZEp0", "NDoCYDJgPwaBoBgoyQxQAABh5qqV", "b4IloEYEYDhB6VsjKfNwEiwExQAABhZRp0",
  "BSAAApOQUCAAKMNBAACmNgWBpBOjQcA2XAFTBQAABh4uqV", "pAAAUR0NoEAAUoaCAAFCGYJgUKGJBQAABhYtqV", "N1ZeVEUKgqCD0rZFzQBMwZQAABg5Mo0", "bcBwHAwwovEgBAJJgMoALsMAFQAABg4jpT"]

private def bank78 : Array String := #[
  "0Cg0FUQAATkcBiwsOFLXKV8LjHQkIBnZyqV", "CQEBCqIAAJo3AxYWE6YAACsqGZKV8LjHQkIBnZHqV", "GDUSaAACeNoEwTBoKqCpKV8LjHQkIBnZRp1", "NVfEUAAVmpoAAJkNwMWFhxqo5KV8LjHQkIBm6Sp1",
  "0AABNhuB8VAAE2E4DgYYAAAT8HiQAgEnQGUAF2aAC5KV8LjHQkIBmZjpU", "NpdBQUMwIUiQAgEnwGUAF2eADKV8LjHQkIBl3jpT", "GuGODXDAAS6B6FAAu0QAchBV8LjHQkIBkzAhy", "BqwLAAAH3wCxApgthgAeigCLjHQkIBj3qmR",
  "NMDAAAPwgFQAAD0cATHQkIBi1Jlw", "1wcMYFYWwwAPSQBkIBhVImP", "GFD4Piw7DGDiYNhTSWgABiaSp1", "DWFD4Piw7DGDhhTSWgABiZEp0",
  "mAAAAUmwsOIwIwJgzgWyE5G4B+OGGCWgABiZwpV", "DagV4PAPAiCAHkNGCWgABh3ro0", "3jgiYJgsNQISWgABhYwpT", "EwMWEZPgtnmACcxgRgTB3AtkKSNwD6HHLD2gABiaQpV",
  "NsM4jJ8Fs8wATRmCYNAhLD2gABh4HpU", "aWAWBcE58RwDcEAbD2gABhXuoz", "wYdB0cWGMHDDDhjgoADhi4op1", "Jg0AABNGwAAATYYwIwFgOB84g4B6g45YGgABh5vo1",
  "BthGT4LZ5gAnjxGT4LZ5gAnQzBMDgoEJYGgABhYwpU", "GkvHLMEwOCgQmgABg5Poz", "NuC4FsgaAH2DWgABg3MoS", "DGaAgoODhGQGZAbRADc0AaJQsEAABh3Fm1",
  "aQRkDCgoZlh2HOAC71ABsEAABhTjp0", "DcgYcMCCQAAu9wAWwNsDEAABgzAhz", "DwsOw2wNQcHCYxogBumAIAACdUAztAABLxiXFm1", "DSwMsDbAsJgbARbDAA8oEAAPKBtAABLxh0Hk0",
  "+D4Hg48K0NBdEJNgDzgaABAFJU4AADxh0oqV", "bxx4aBgcBwLYhJsAekChIMAekCq4AADxhTjkU", "HhhgGBwBgKC2GAB6wIAAesCtJ6INwD1gUJADAKSpQAAAhh5Hk1", "DTAwOBbIHQbgHtAvOgHAPaBcdA4Bu6ALToHAN3QBWxCTYA9oFCQYA9oFQAAAhhTkkU"]

private def bank79 : Array String := #[
  "WDWDbAsJgWxCTYA94FCQYA94G0AAACkgAAFMXOACGgBiWnkV", "BrhvBxYPAthgAfECAAHxA2ISAGAURQkAMAoQuACGgBh5Hk0", "4bhvBxYPAhIAYBSVsMAD5gQAA+YGQkAMApihIAYBRhU4B4ABh0Hk1", "GuG4bwcWDwKrYhJsAfUChIMAfUDEtK4B4ABhUnkU",
  "a4oAAEtBYuC4FsgaAH3A14ABg5MoT", "DfFzQ0FsgaAH5A14ABg4soS", "24LgeCAH7A14ABg3Lnx", "3Abh7BYGBhYWC6GAB/QM5RwABLxi5JqV",
  "3sBsBsCw2BEWwwAP+BAAD/gZRwABLxiUHk0", "+B4Hg48K0NBdEJNgDwQGgAQBSVKCAADxiUoqV", "BvHHheB8BwHAtiEmwB4YChIMAeGAqqCAADxhzjkU", "BsAMAMAwWBQWwwAPFAQAA8UBWk9EG4B4oChIAYBSVKeAAAhiWnk1",
  "BpgYLAtkDoNwDxwF50A4B44C46BwDfcAWnQOAb7gCtiEmwB44ChIMAeOAqeAAAhhzkkU", "OwGwGwLDYFsQk2APJAUJBgDyQG0AAACkgAAFMXKGAGgBiWnkV", "b8DwPBx4LYYAHlgIAAeWA2ISAGAURQkAMAoQqGAGgBh3Hk0", "HwPA8HHg1yEgxgFJQkAMApK2GAB5oCAAHmgMhIAYBTFCQAwCjCpQQAABh0Hk1",
  "G/A8DwceDXAwAFEVVsQk2APPAUJBgDzwGJaVQQAABhUnkU", "Br4LZmACLgvg1y2fgAi4NwXAtkDQA9EBoQAABg5MoT", "DsBsDsBsCw2BEWwwAPTAQAA9MBnLAABLxiUHk1", "Bx4ceGh0BwHAtiEmwB6oChIMAeqA64oAADxhzjkV",
  "wWAwWBbIHQbgHrgLzoBwD1wFx0DgGgcALToHANA4AVsQk2APXAUJBgD1wFwwAAAhhzkkV", "fA8HwPBx4LYYAHsgIAAeyA2ISADAKyhIAMAqi44AGgBh3Hk1", "PgeD4Hg48GuAwAFZ1bEJNgD2wFCQYA9sBldXFAAABhUnkV", "DZwAAJ0MZ4AAJ0L4LZmACIwL4Nctn4AIjA3BcC2QNAD3QGlAAABg5MoU",
  "N5QAARKBa4wAESgbguB4IAe+A0AYrnz", "18FszABE4F8GuWz8AETgdDQWyBoAfCA0AYsoS", "NSF0NB4IAfGA0AWrnx", "asCwLYYAHygK2ISbAHygJgAVqmQ",
  "BqwLBOCoSDAHzgJgAWKlv", "WHQaHQaCgoLZM6TcA+kBmdIOAfSArmYAH0gJins9gEgLxk0np1", "BvIGQcgZBcFwLYhJsAfWAoSDAH1gKns9gEgLxkTjkU", "1bJHSbgH2gMTpBwD7QFbIHSbgH2gLzpBwD7QFx0jgGh0ALTpHANDoAVsMAD7QEAAPtAXs9gEgLxjzkkz"]

private def bank80 : Array String := #[
  "GwWGwWBgYeHguZgAfeA3gABLxh6Jp1", "bsFhsFgYGHh4LmYAH4gPgABLxh0mp0", "G/B4fB4Ii2GAB+YCAAH5gNLxhUHkz", "bBYbBYMGHh4LmYAH6gOXgCQDxh6Jp1",
  "BuwWGwWDBh4eC5mAB+4DngCQDxh0mp0", "N+Dw+DwWwwAP5AQAA/kBtaWQDxhXHkz", "GwFgbAWCYAgCctdMMQBOVsmaAH9gMwQA/sBXMwAP7AVDUAADxiUnp1", "NgsNgsDAw8PBczAA/0B2UkAADxh6Jp1",
  "N+Dw+DwAAATxa4MABPFbDAA/8BAAD/wGAAAToQAAEzBkAADxhZnk0", "DQgEAgECVbDAA8CAQAA8CAblUXxg2nkz", "HwN8D4gwwAP0GaA5oDWyBoAeDAMLiH4ABgBjZsoV", "NcHDYDCYJgsJ06DgGjUAMiH4ABgBi5uqV",
  "bRR4eDFhYcWCH4ABgBiZOqV", "ISKAAFZfKMFsPMAFZ2MnwWw8wAVnYNgMJgmCwnUmOAaOQAyp4ABgBiaOp1", "GwkUAAKovlGC2HmACqKvh4MWFhxYp4ABgBh3up1", "BvweHweGLAsE8DwOEANHoAZuwAY24AN4ABgBhZlnU",
  "NCAQCAQRwcKQkHCAGj8AJBgBgyknT", "FgtgsNgMDB5AAesC8EAPIgFQcAoABh1pn1", "YIwfJbDzABWXxFAAFZjJ8FsPMAFZ1EWwwAPJgEAAPJgGqA80gDgJmDIvQAABh5nk1", "G9BodBoHAcDDCJgDAJqDOAC9rABvQAABhUjp0",
  "DwISAGAUkoMwMFDWxCTYA8uAUJBgDy4BpCcF0g3gABjWnkV", "N2BYDAwiQAHzAxBADzIBF0g3gABi1po0", "wEBgqQBrBKBKA0QA0lgBi3ABjigA0gueS3gABj4lm1", "+DTCJAAfcCAAAURQkAMAojEEAPOgGkFwi3gABjWro1",
  "GsFgYQSYYAH5Axk+C2PMAFMYyfBbEJebAKYrZI0APPgGFwi3gABi4spU", "BAxGT4Nctj/ABSYyfBbHmACkyYYAH7Axk+C2PMAFCGMnwWxCXmwChCtkjQA9CAZwXaHgABi4spV", "NYa4GAAoirEgAP6BZUJADAKMMQQA9GAYXaHgABiZLo0", "YCHDQSYYAH/AiYBiYBrZI0APSgGUF2h2AABjXspV",
  "BGByA1wGAArO1BUEQQA9OAZQXaeAABi3ro1", "GhBqiQYYAHhgNQVAtkDQA9SAYXaeAABiZsoU", "BMHAAABSeIgiQAHigIzAHEEAPVgGUF1noAABjVoo1", "GuAwAFZ2UCUBbJGgB60AygusQAABi3spV"]

private def bank81 : Array String := #[
  "0IESDDAA8kBqCoFsgaAHrwDC61M15yTgBlZsoU", "jJ8FseYAKEMZPgtjzABSQAACnCiQYYAHlgNQVAtkDQA9iAYwXCM15yTgBlZsoV", "DVWURUR5AAeaA1BUDwQA9mAYXCM15yTgBk5rn0", "BQ6AA4CgQKEgBgFAgYwfJbEJPNgFSgXxQkUGAVKBjJ8FsQk82AVKBQkAGAVKBcdA4BplAC06BwDTKAFbEJNgD2oBQkGAPagHRwjNeckoAhlTkkV",
  "GAAABQYGMHyWw8wAVOBfEUAAVOBjJ8FsPMAFTgThVsMAD24BAAD24BsQkAGAVnRwjNecMrgBlXHk1", "YISAGAUKBjB8lsQk82AVSBfFCRQYBVIGMnwWxCTzYBVIFCQAYBVIFrgMABWdWxCTYA9yAUJBgD3IBldHCM15yTgBk0nkV", "bCSgABQhJTgOBhg4VCQAwChwKJgDAJ7AzgAvkQAXCM15yTgBkXjp0", "IwfJbHmACkviUAAUmMnwWx5gApIAABSVBQzAAACiQKEgBgFEgUTAGAT6BnABfJgAiM15yTgBj6Dp1",
  "Gxg+S2PMAFEXxKAAKIxk+C2PMAFEVVBQzFhUTAGAT+BnABfKgAiM15yTgBj0Dp0", "1wxwxrgwAE5gZhQAL5cAFCQBgEwQEEFM15yTgBjTAhz", "DVgWAAAPdAVsMAD4YBWxCTYA+GATBbDAA8FgB15yTgBi4KmS", "GrAsAAAe+AgAB8UAoSDAHxQCYAAB4NAD5yTgBiXqlx",
  "NcHAAAPhAVsMAD44BWxCTYA+OAVsMADweAFyTgBh1HmQ", "1wcIwWSBWAiAWTgBhVIlv", "BrDAADH1ABAANPYAUJGANPYAYAFH/AAgAG+0ALgBg2hiu", "BuYAAx9wAT6AWABSAQAPvAKAUBit",
  "BrDD8gCgAX0YAIAF9KACAVmlM", "G5nSgC9OAKATFlL", "BoATpUACgcAKASDjK", "G6XAC4AUEjp",
  "GoATEjo", "IGAGgYAYWAaMBGBGAYGEYYYeva9YQqHR9Z0btrXto1", "GoGAGgYAYWAaMBGBGAYGEYYeva9YQqHR9Z0btq4tn0", "gwBoMAYcB0IAAKSmBMEwMMXjDBPa9YQqHR9Z0btq2pqV",
  "DQcAwcA1QsAnAcIwwT2ndYQqHR9Z0btq3pm0", "2GAyGAO4MMJgQ4o/GCGho9SosxKZOoT", "GxgegjEQ4o/GCGho9SosxJ3uoS", "RwHHAfYBYBYHHEJ4Tzq9YQqHR9Z0btq6Np1",
  "bHAfYBYBYHHEJ4Tzq9YQqHR9Z0btq4Po0", "BoWABYBbAHgKFwQ49OGCGho9SosxKXpmz", "BBgBzpCXQAArw0wEaQnL4AAV4WYCmAiwDmwDrBD8J/69YQqHR9Z0btr3pm1", "DQDADAMANawA5gmCYBgMBD8J/69YQqHR9Z0btrYOpU"]

private def bank82 : Array String := #[
  "YAwGAMAAApK3AHYWFgYMOKeEfYbHoIBl3MpV", "aHAaocBvwG4BYBYBwKeEfYbHoIBlXGoU", "DgDA4AzgOA4LCElAACk8OKeUtYbHoIBl3upV", "DV+ANfgDbgLwLgdBQACRgqeUtYbHoIBlXMoU",
  "WwDWwD1wDsISUAAKTYWBhCSgABTFhxTwhYbHoIBlYOpV", "NWwDWwD1wDsFbCwMCVhTwhYbHoIBk5OoU", "NDgMOA0wJgmAxWGLwhYbHoIBkYtnz", "G64B9gFgHBYohYbHoIBj4MnS",
  "BooGsFhYZlYbHoIBjWpnx", "G/AcChYbHoIBjWInQ", "NLA0IbHoIBi0nmv", "BtQHoIBh1HmO",
  "BsIBg1okt", "EmAGSYAcYEwEwEYEWAmA4Z43AxJwBkYOo1", "GkmAGSYAcYEwEwEYEWAmAZ43AxJwBj4uoU", "SwBksAdCAACkzBYFgTBHAsBhnrAxJwBj3NqV",
  "BvYHYCpYAYGwWBnrAxJwBjYNnU", "aDAcGAfMBMHCksf4Aaw3rAxJwBi5Jnz", "0MD7AsCFJY/wA2hrAxJwBiYJny", "BmAtgGGBmArALBSRBAEpcalYGBABjaMpV",
  "G7AvAYwbAuA4alYGBABi2IpU", "aPAQwGFgFgAABLEAA0wZwlYGBABiXokz", "BowNwA4BLYGBABh1HmS", "aYKBwMSgIGBABhXNoR",
  "BpwDB4GBABhWknQ", "DeAADbBqBABg2Ikv", "CwSYA9AjgDmBIFRZLwA3QawSxzSq3gBBlYupV", "dgWAYHMBzATAYbYJZaVWABBkZMo1",
  "BoYFwODgYMeGhkJZaVWABBj4Jp0", "bcAwNgNgeDFZaVWABBjVJoT", "aMHYHYFgxaVWABBi2Ioy", "N2CMCMCVWABBiVHmR"]

private def bank83 : Array String := #[
  "DQwAwBBg0Ekw", "hgOGA7gLA+Dji8IYChwBi6Op1", "2GA7gLA+Dji8IYChwBi4tn0", "Bv4H4HYEIYChwBiWrnT",
  "CDADBgODAODAM4LCYHubKMFJYv/wBOWGJzwkgBwBi5Qo1", "DQYDBgM4Jgc8YABNFYGGLwkgBwBiXNn0", "aDAYMBnBMGqwMMQkgBwBh3tnT", "GrgLgTBGCksX+AH6CpLIeAG3A0gBwBhYpoS",
  "DWgaCwUlkPADcgZwBg2JoR", "QYAZBgB3wBYFgqDJT+AN2BUMzyUgABjZQp1", "LEAwGAMBgDgMAOsAMAsAYAwNgFRzyUgABjaSp1", "NVAwDAwDgYA7gGA4DAYPBRzyUgABi5Rp1",
  "DYGAOBgDLgJgmAwMJzyUgABiZwpU", "2DAM0CwsGGLyUgABh4OpT", "0UBaAWgJgTCBAEaGUgABhWJoS", "BGBGB/AfwBcBCmAAEplSBAEeG5eOGAABi5MqV",
  "BYWCwLAWBrgYSDCjnOGAABi5yqV", "KSngQBLE4DgnTAAAVRmIAaWAplPAgCWOzAgCAwKhrOGAABi5Ip1", "BYWCwLAWBOmAAAri4GGqsKeOGAABiaSp1", "0MAMBWAVgJwISwAAkwzlAgCLg+OGAABh5spU",
  "DRgGBcBcCoISwAAlQuGAABhWIpT", "DYRwAAlw8tQVAAACNgmAABg1HmS", "DbCw0UAA1UBgAAg0CAYIkx", "G8cAAGrgM8KAWIkw",
  "DfhWiAGsgMAXLmv", "DWiAGtgMAVqmu", "BroKAVIlt", "CcAycA18AnAuCsM94R/B2XEBBm3poV",
  "DeGAPhgD7A+D4LDiM94R/B2XEBBmXuo0", "BBgDQYA44DTAWBYDCETAACksUhnvWp/B2XEBBnYPo1", "GoMAaDAHHAaYCwLAYKsRnvWp/B2XEBBm4voU", "bBgHBgGHAcTHvWp/B2XEBBmZNnT"]

private def bank84 : Array String := #[
  "NhgMUAiz1qfwYBBj4NnS", "G6wA4BwVqfwYBBjYJnx", "N3AKBQfwYBBiUmnw", "aYBBhUEkv",
  "IwDhgMYAwEwCGANYNgYpA/CSp/CgBk5wqV", "DSMA4YDIYAwwEwFgmCYJQ/CSp/CgBk5OoU", "CMDAAAKSRgGDAMDBJQtjm+wB+LihgkqfwYIBlYNnV", "CjAHGB0jJ8EoWxzf+wCiNwMwGwAAeQuKGCSp/CgBk3ok1",
  "GlgcwerBg4EwHQIJKGCSp/CgBkZwpU", "a1gGpgHMHQYMMEJGCSp/CgBj3poz", "BswZMBmDhRxxCSp/CgBjXNoS", "BswdHgYMZSp/CgBi0onx",
  "3QMJKFsc32APMF/CgBh2snQ", "BrYEoqgBg1okv", "tgDXYA/gmAwjwDg0YIGgIBi6Op1", "NLYA/gmAwjwDg0YIGgIBi4tn0",
  "GrsAfwTBeA12AAfiYIGgIBiWsnT", "BIwA5GAPRgDtAzCYWAwc0YIaAIBjXKp1", "kYA9GANMDQAAE0QwLCrAmBzRngAIBi5tnV", "DZMA9MA1gc8YABPEYOK4LDRngAIBiXNn0",
  "BsmAemAawEowcVwWBngAIBh3tnT", "GhgYYG4WFHGXgAIBhYJoy", "GuDhsEIBg0noR", "BvYHYEIBg1okw",
  "7AM8CMCYJgrg40YIGgBBi6Op1", "08CMCYJgrg40YIGgBBi5Nn0", "Bp4HMBMAYHwNdgAH2CYIGgBBiWsnT", "CMA6MA1g2gOmLAwc0YIaABBjXKp1",
  "owDrABgNAAATRDADAiwDBzRngABBi5tnV", "DaYDuAMBzxgAE8RgGCOBjRngABBiXNn0", "BtMB3AGASjAMEcDBngABBh3tnT", "BooGKBrAYGDGXgABBhYJoy"]

private def bank85 : Array String := #[
  "1sBsAMDQhBg1JoR", "HwfBcAYFhcHBYKGIAPABiZPqV", "3oA0wEwBYBWAGCMJgGB1FPAPABi6Pp1", "1YFgVHAXAMJiwMFFPAPABiZPp1",
  "NmCYGBgDAYiwFPAPABh5tn0", "NsLDDAYMvAPABhWmnz", "NMDAMBrsAA+YGgYPABg2knS", "CwCwIwGKsBsnHAASlVFPAeABi6OpV",
  "BpYBYEYDFWA55gAEkbFPAeABiZtn1", "DTgOCYMrgbJxwAEsVPAeABh5upU", "BpwHBMGTnmAASIfAeABhWmnz", "bMEwBgfAy+ABg2snS",
  "NGAPYNgcDCYsDCxRZB4ABi3rp1", "24LgkBAEGgZRZB4ABiXLpU", "BXgDVAVAKCcABtIDZNvB4ABi3qp1", "CwLBKbn5gAFEdMJiwMLFPB4ABiaPp1",
  "1YFg1MJiwMFPB4ABh3KpU", "JgmAAAApLnmAASoQwGIsBzzAAJOCYp4AABh5tn1", "BswTAqAABLhDAYiwAAAJSCp4AABhZNnU", "BthYOeYABIQRgyOBzzAAJWD4AABg3Nnz",
  "BthYGKMGRwaKAXtnS", "3sDsCwAACHQMsKAYIkx", "G/B8HHwsAUEkw", "GvAsCoKAXMmv",
  "GyDgAWEmu", "aAVqmN", "HYFsBsBYFhMFgKihlmGTDY1sNwBoaQpV", "G9gWwGwFgWEwWDihlmGTDY1sNwBn5vo1",
  "BvwXgeBwcWHChlmGTDY1sNwBnZwpU", "BvwXgeBwcWBlmGTDY1sNwBm3koz", "3+ALgHuhwAaw1mGTDY1sNwBmXuoS", "EGAPMAoBQEScU8Q2azDY1sNwBoZQqV"]

private def bank86 : Array String := #[
  "aUAVAHCoBqeIfCoOABkYIpU", "IwLwJwAGiDOXIQfCoOABk4rp1", "YDBswBYBynCPgABREYJgFgNxQQfCoOABkaRp1", "NMBgmALAPUYJgFgNQQfCoOABj4LpU",
  "pMI4AASoUwCYBYJgMBgMDFDPCoOABj5vo1", "GqgAAS4UwCYBYJgMBgMFDPCoOABjZPoU", "BsI4AASEFYCwHCwYMGDPCoOABi4Poz", "NMVYCwHCwYMGPCoOABiYvoS",
  "GqwE4DhCoOABh4Onx", "Bq4FQUOABg3Gnw", "BHgHHgHMEYFwHB8Bg4IIOABBi6Pp1", "bHgHMEYFwHB8Bg4IIOABBi4uoU",
  "BvYHYEYEIIOABBiXLnz", "KGAGQwBhYBhYBjBB8otctiE/7AJyGAcFgsHDjgkgABBi5No1", "BoWAYWAYwBgPgYAAmicFgsHDgkgABBiXuoU", "GhYBhYBjAGBqcFgsHAkgABBh4Onz",
  "GpgJgBgNYhOwBrwMWuWxCfsAhw0gABBhYsmy", "1YFgGBrEJ2ANiBhBg2Jmx", "4YA+GAMMDmC2AzgYaD4MUENHgBi6OoV", "N4YA+GAMMDmC2AzgY4MUENHgBi3GoU",
  "2rAMDAMMAwGAMAwUENHgBiZPoz", "2uAxgYMBgYENHgBh3toy", "2rAOYHAwtHgBhXNnx", "FBgB0GAGDAbD4YAAjMwCgZwMcGSWHngBi6OoV",
  "BtBgB0GAGDAbD4YAAijMBwMcGSWHngBi3LoU", "oYAahgBvhgACOJYFwcPgMAAUkwEMkEJHgBjYuoV", "GwwHDAbov4ABEhAABEhVMkEJHgBi3Ln0", "wYA8GAMGA3wwABFhmB8BgACknAw+AwABTHgQySwHgBi3uoV",
  "3BgDwYAwYDAABGhmBU4GCXgySwHgBiYOn0", "DasA6sA3xwABHhmBwMKSwHgBh5Noz", "Da4DfHAAERBsKGKwHgBhXtoy", "a+GAAImCYswXgBg2Jmx"]

private def bank87 : Array String := #[
  "DAMBwHBMbIZAEfBUUCABABiWopV", "PAPAsAUAwUAywNuBRwABABh2kpV", "azAU8AdPAHMERAARxzJwABABhZpo0", "BrYFSAdhEQAESFEhABg3poz",
  "DSwCwBABg2Kmy", "VYBgoBsGDDEUFgZoFgABh4OqV", "aCgGqA2AAwBygLAMAYGhoFgABhXNoU", "DUMA3CGA7CIgAIiCiVgABg1poz",
  "GzgEoAAImCYVgABg4Mmy", "Hh4FgFgUgANhAaQAG3wDvhAAABh4qqV", "JgJgVIB1IBnAuBtp4CAABh4nqV", "BrcA3AHAcF4CAABhUoo0",
  "DANMBMCmgDAAAkQ1AWAYKFhp4EAABh4uoV", "1YFgmCIgAI6Crl4EAABhYJo0", "BwcAAACkvgMAAUmwiIACPggAAFMUhAAABg6Jo1", "Brg4K2ERAARCBJUhAAABg3po0",
  "DQAAJCC+DAAEhBnAAAAlIIAAIjAmEAZMmz", "aYtQWKAACJQLEAXsmy", "BthYHCwYKAWIkx", "DZgdAAbqAqgsAXrnQ",
  "NsHQAG7gMAVonP", "aAVIlu", "uwBrsAewTBMDggB01gNZR2wBvYC5pbaYdSobSUIBn6MnV", "aBwB+FgcDggByNwcaW2mHUmIbSUIBn4snU",
  "08A8BuAW2mHUmIbSUIBnWKmz", "OsA6wNzWKlGCXr/8ATk2AzYDcLCYJQS+PwA4hOBhzS20w6kxCoUIBn5Qo1", "NWwDWwDcDBrgwAE0bBwQA5hOBjS20w6kxCoUIBnWsnU", "1bANbANwMNbBzYgB1CcDC20w6kxCoUIBm3Mmz",
  "NuC4FYCCXr8ANDgGCXr8ANBQB0w6kxCoUIBl4voS", "BuhoLgQS9fgBokAwS9fgBoOAI6kxCoUIBk3moR", "CwLA4OAYGIWyTewBxgmEoYWYdSoXNUIBm2kpV", "BqwLAMHDmSbsAaNAIwOCAHKCWAYWYdSoXNUIBmZsnU"]

private def bank88 : Array String := #[
  "1wcDAhzJN2ANHgEwcEAOcFwPCgBh2GnT", "GowCMAYbA5sQA6QfCgBhWEmy", "BsGwTBMDGyyAHWDWAyTRwAJS6ijgGBABjaNpV", "3YNgmCYHBADtBrAa4YACSOijgGBABi5snV",
  "b4eFhYMbLIAd4NwMk0cACWKjgGBABiZtpU", "DfDwsLBwQA4IFrhgAJELgGBABh2GnT", "G9gdgFgGBABhWKmy", "1wAwYAGATALALAOCw09TgGEABjXGp1",
  "BpgHpgGsBgMCW2GijgGEABi6Op1", "BumAemAawGAwJWCjgGEABiWmpU", "BYFgGAAAApLXDAASIRgcEAOWBLAa4YACRgmKOAoABiZsnV", "NWBYBgVAAAkwjA5sQA5oEsAAACSgqOAoABh5Mm0",
  "GuDgYNcMABKhMHBADngTga4YACTguAoABhWsnT", "NcHAw5TBzYgB0QJwSKoABg3Mmy", "bmBmBcAwsoABg4Jnx", "bsGwaEoABg0nnw",
  "boaEAVokv", "2A2ATAZMBoWx7uwB2QL0LY13sAfLggB2QKmhgSfoIBj2EnV", "LgDC4AwYAYHBADtgSwNfWhgSNPBBkaMnV", "BoaAYaAYYDBg4IAd0CcCqmhgSNPBBj5snV",
  "GpgJgBgGGwDAYWhgSNPBBjZtpU", "asCwDAx4GDBgSNPBBi2mpT", "DQYAGAuAMBjcABwYDSNPBBiWJmy", "EMBDAHgRgRgNmMABKXoXOSfYA/hlBGWBwPBBj5Jp1",
  "BSUxwAJIxgRgMlMcACSM4ADX4B2cABp6AKnqWBwPBBj5Kp1", "FgWAYEwEwDDw1ViUUWBwPBBjaSp1", "DQYAGAuAMAMBshgAJEM5YADiwGUWBwPBBi5ppU", "NDADA0BgGBshgAJML1yQnsAcaA2BwPBBiUmpT",
  "DdDQa4YACVDSgADjwFwPBBh0Eky", "CwNArAasBvQtk2+wB9goWybewByICYVEuehbJt/sAlLllg8YYIBj3tp1", "DSgcgHIAMB6Fsc32AP0FjsAByYC4IAcmA1lg8YYIBjWJnU", "BSWAA5UBnLAAcqAxlgAOVAYSwAHKgL5YADlQFksAByoCxSZL+AHKgIq9oAIBi1JpV"]

private def bank89 : Array String := #[
  "BwcKoDqgOw8Ng2lLLASABiUnpV", "aMAOAYOAcYBgYObEAOZASwNbLASABh5sm0", "GmAUBhQHMDDDmxADmwE4LASABhWEmz", "NsLAAAc6AgAB5wNyyABg3Iky",
  "HMm3YA2uAXMk3YA2uAXMi3YA2uAXMg3YA2uAULY9vYA58BZRzRyAJToACigBh2Em1", "wDA+A+ADAPQtjm+wB6wOgAASRcEAOhASwPDPACgBiaMnV", "GmBhEEQBgPQtjm+wB7QIAAEsXBADowE4DPACgBh2KnU", "BMEwEwAAAEiFlGuHIAkQ1gNcDAAUnQx1gBABi4snV",
  "CwsNLAAAAkwso1w5AEmG4GuBgAKI6GGABABiYMnV", "Nmxo4AEqGTGjgASoSwCwGuGAAlQmGABABh2Km0", "CYCYAwBgRDgoMcJIEABjXtoV", "dUAYwDBoAAEhBcEAOtASwGuBgAKMKgyRIEABi2snV",
  "DaUA6UA4YDmDIM4CEQyRIEABiXuo0", "MAwRgAAAFJAAAKELXDAASUFzYgB2ICWAAAAU4fDJFgABiYMm1", "aYGEwKtcDAAUYQAAJOC4IAdmAnA1wMABQQTJFgABh4snU", "wMIRa42AApLXAwAFJmBrgYAClCAABKQXBADtQE4GuBgAKGDoYoAABh2snV",
  "0wMIRMAAKIqzBytcMABKwXNiAHbgJwKKYoAABhXMm0", "G2FgAABLQWuGAAloIAA7kBAADwwGAAAksCoAABg5Ikz", "3jjxQAB3YCAAHigM0KAWoky", "GzBMD4ADeoBeCAHjgMAYLnx",
  "G2Fg+AA3uAXggB5ICAVmnw", "aAAb5AJYKAVIlv", "BoABvsAgwKAAa8gCAWqmO", "G/QK9gKAVJmN",
  "BsAVnlM", "MDPADGA4JgY4ODiwwfWYQ7Wcah0Bn4Pp1", "CYGzBMBwTAWA8DZvsAYjYp6zWo7Wcah0Bn5tn1", "asFhYKFgcEhwp6zWo7Wcah0BnXupU",
  "BthYKFgcEhx6zWo7Wcah0Bm5Nnz", "FJxAAJzMIABOTgOB04gAE5mvABjCOizWo5acah0BnWLp1", "ZgGYCYFg1k8AGUN6fes1qOQ2cah0Bo4sp1", "NgNgbYOCuMngAzhpPes1qOQ2cah0BoYMp1"]

private def bank90 : Array String := #[
  "Bs4BwHAWAAAAmQmDl4AMEHwk+0FABjZLnU", "BtgsDKyABhgmgTUMsAYYIk+0FABi2omT", "NUFA4GHLwAYoM+0FABiWLnS", "BqwDgOCVs4AY4KWUAMcGY0FABhYIkx",
  "a4FBQlbOAGSCllADJBlABg0Ekw", "NbAAywVABg2Kmv", "MAwbA10lLQn+APmSEkwB8tklS2fgB8ySxkAPmtSRxYABBjaJpV", "DRgGDYGuUvYAPRAAD0WsQpck/wB6LESSzAHowiRxYABBi5omV",
  "GmBh4NdJS0J/gD8ZISTAH4tklS2fgB+MksZAD8aRxYABBiZppU", "BpgYeDXKXsAHkIAAeQtYhS5J/gDyFiJJZgDyFxYABBh0GmT", "DWuipaE/wB7DBCSYA9hehJMAewtclS2fgB7ClhIAewjIABBh0Eky", "YYAywAwOwWBs1L2AD6GaAAfQsngAw4GkcCYBwBi6Mp1",
  "GsMAZYFgsDZJUtn4AfwySxkAP4UyZwAxIGkcCYBwBi3ppU", "LCwWBrlL2ADxBAADxBYvABiwLIAGLAgAAFJksBIAlj6RwNgABi5omV", "DbCwWBrkqWz8APMFLCQA8wVUrZwAxoFLKAGNAwAAEiGRwNgABiZIk0", "3jhwa5S9gA9QQAA9QWLwAY8CyABjwMlgJAEmFwNgABh0omT",
  "DeOHBrkqWz8APcFLCQA9wUrZwAyIFLKAGRA1KNgABhWIky", "Na5S9gA+QWuSpbPwA+QXLwAZMCNgABhYLnR", "Cco8AAJmDB8WuUt9gBMwYwfJrlL/YATMGEo8AAJmC+UYeAAJmC1yVLZ+AH2ClhIAfYJhIABBh0Ekz", "2A2AWAWBYLA2aVLZ+AH6DNLGQA/QUzZwAy4GyRgYBwBi0mp1",
  "BYWCwLA1yVLZ+AH+ClhIAf4OpWzgBmQKWUAMyBgAAE0bJGFgABiZok1", "BvHDg4NcpewAeECAAHhAsXgAzYFkADNgZLAJAE8ZGFgABh0omU", "3jhwcGuSpbPwA8YFLCQA8YFK2cAM6BSygBnQMSmFgABhWIkz", "DQAARoXwwABGha5S9gA8oFrkqWz8APKBcvABnwNgABg4rnS",
  "DeVrlL2ADzgWuSpbPwA84Fy8AGAgNgABg3rnR", "BoAAekClhIAekC2ABgYCAXqmw", "asK2ABgoCAVJmv", "DWLwAYOApWzgBg4CAVHlu",
  "IYDhgOGA5gYDA2OOJAwfaF1DIza0BnZvo1", "NwYAwYDjAgwDMDDYLBQwfaF1DIza0BnZOoU", "2GA4YDmBhjjgwfaF1DIza0Bm3poz", "DQwOYGGPDgfaF1DIza0BmXMoS"]

private def bank91 : Array String := #[
  "BsGAdgl7OAGIgMoABg3Jnx", "QwBkMAZYHD4YAAjPCwGAhghxYABi4uoV", "bDAcMBui/gAEUWPwAYqAxghxYABiXMn0", "EGAcGAYMBzA+AwABSWHwwABHFjw4EMEGAABiXuoV",
  "DYMA4MAwYDmBVgAAESFjw4MEGAABh4On0", "DYMA4MA3xwABFhsMTFnADGwGEGAABhZJoz", "GwwG+OAAI0PCJizgBjoDGAABg3poy", "a+GAAI8PLNQmwBj4CAWokx",
  "LguDYIwOGA7CwoTJnADIQGUMScMHgBjUopV", "GjAMFcBxgbBEBAEUTwGzjYAyMBMScMHgBi5to0", "NMDC0DmDwiAgCOKQScMHgBiWkoz", "a2AAACJCllADJwGYcMHgBh4Iky",
  "BtI2AMpAWzjYAykBbKNgDKQFsI2AMpAWvjYAykBa6NgDKQFsZAGUgMQEARYRSAoJBiWko0", "B4Hg4sAYDGAYM4YUGGWwHgBjYmqV", "DRgGCMA4IgIAjwngKmGWwHgBi4No0", "YGAAABSXwGAAKTMChEBAERBSAAAApiZKwHgBiaNo1",
  "NMDBWYFCICAImCkBKZKwHgBiXto0", "NbAAAAlQvgwABKhAABFQfBLKAGZgMxKwHgBh5Ikz", "GvBygAAi4IgllADNQGywHgBhXoky", "bmBmBIvgBg1qmx",
  "DbDGOwAZyA3gBg3snQ", "N4RjsAGdgPgBg2GnP", "NkJDDAGegPgBg1omO", "kwBpMAesBmAwMcHAxIGKDhtZwBkZvo1",
  "G4GAGYaYBlgWBgGBYKGKDhtZwBkZOoU", "GpMAZgMDHBwMGKDhtZwBj3uoz", "awcHDAwcKDhtZwBjXNoS", "pKHAAEpnKHAAEp0wDlBgACUvlDgACUmDwOgYAwOAXB2htZwBj3LoU",
  "EGAHYXBCSgABSTDiYDBxQwsrhtZwBlYupV", "GlgFgOk+MHwACiPwNdCwBgsAqeMsrhtZwBlXNoU", "QMAcDAGYQkoAAUk4ISUAAKY8MDBw4p7wrhtZwBlYOpV", "GwMAcDAGYKnAS8MDBwp7wrhtZwBk5OoU"]

private def bank92 : Array String := #[
  "BumAemAYAAEqEwfAAOUF4IvMAYRAPlsoBwBi4rnz", "GzByuS1nQA5wTBYGwdYAwmAVsoBwBiYNnS", "brAbD4AB0gyDgoBwBhXLnx", "GuS1nQA6wWHDhwBg3tnQ",
  "HBgB8GAHBgHoWGgxUCgoooeh8SABkYOpV", "gwDgwDpwDzA3iwZDABhsAyiih+8SABj5MoV", "aBgHYVYBngRgGBweCih+8SABjZuo0", "aDAfCQTAwoCCh+8SABi3uoz",
  "2qA9gI4ZDABiEAx+8SABiWsoS", "NpAmC8SABhWpnR", "3wZAAxKAeWQwwBiUAyABg1omQ", "GGAOMDjA2gDA8dFaWs+gCEsjgAxOAaQzxIoABi2Io1",
  "NqgNwkLAwYSCgzxIoABiZPoU", "DaWANMDhyWs6AHPAgABDFhsnWAMVgHxIoABh5NnT", "BqwEOS1nQA6IEAAIEOZIoABhYtnS", "DXgZAAxeAZDDAGLwDIoABhVomR",
  "BsoABg1pnw", "EMBqgQwGDgG4OetLWfQBCXJazoAdcCAAEOE4HBBAIgABi2knV", "auArARetLWfQBBF0Vpaz6AICCwyOADGoBhBAIgABiZMo0", "DWQKghAIgABh0ooT",
  "NXAi9aWs+gCBC6K0tZ9AEFBxkcAGOQCIgABhWGoy", "LBQoTAUDgwUFAigmhgABi4PpV", "GuAUBmEsBuetLWfQBCQXwADgQEAAIUJCgmhgABiVmn0", "FwFwAAACk5gRetLWfQBDhdFaWs+gCFgwi560tZ/QBLFkcAGPwDGKeBgABiZso1",
  "NXAVmCCAAQ0GEAAQEEAACRCmDOAGQQDKeBgABh5JoU", "GtBsEXrS1n0AQMF0Vpaz6AIeDCLnrS1n9AEmFkcAGQwDeBgABhYMoz", "G2EEAAgEDCAAIKDSpgzgBkUAxgABg4poS", "BrnrS1n0AQGBc9aWs+gCDgsgAZHAIAAQiBkMMAZHAJgABg1omR",
  "2RShZhUsoAZJAM1CbAGSQCAWokw", "wh4AwwBgWDOFg4cMNQUMJoBBk4up1", "DUwEYBGArAGCa3xl2AEEYw1BRRoBBj4vpU", "FgWCVMAACkpgJgXBoGD6IT4AyeARDJBRRoBBj3mqV"]

private def bank93 : Array String := #[
  "DZTwAAKIq7gbgPgAHKgMZYYGABBi1pn0", "YNwLg3AMKBAAFJnRgAIMMZRljgABBjZpqV", "DTDoNDoGKBAAFEaITYAyqAZRljgABBi5JqV", "DcwMwNg12AAAIcJljgABBiUEk0",
  "1GARgNg8BgZHABlkA1jgABBh5Moz", "DUwEwPAQMGRwAZbALgABBhWGoy", "N+Dw+BkADLoBhBg1omR", "DAUAwCwCwPDjwcM8SwBwBjYkp1",
  "GqwBYCsAeBGTAAQkFMmcAMwgGM8SwBwBi4ppU", "NgKDYEYEYCwSTGbPgB04CsFgoJgiwBwBjZRp1", "BrYFDYEYEYCwTTGTPgB1ICsFgJgiwBwBi5xpU", "BSXgeCYJgcJTwAAKYsOHDhgiwBwBi4vp1",
  "aq8DwTBMDgSsOHBgiwBwBiYvpU", "3MCYMwLglFgAIDApizgBmsAwiwBwBh5Joz", "DdgsNg0ExZwAzaAawBwBhVJoy", "BvQdAAAEDgZwBg2Ikx",
  "B1AHYbBxsHEmjOAGcQDG8GUgoABjVJqV", "BpsA2AeAeAAAEFgYAAEXB8GUgoABi3ok0", "DdQNQNgGUgoABiWLpT", "BgHHQBx0AcYAwTW+UewAg8CeBoGUm0goABjZPo1",
  "a4NgQkAcJAGAAEIgYAAEdBUm0goABi3ok0", "5gPmAwAACkuYuDXx+wCEwLIPdHTAITAtfGwBnsAviYAz2ARgU8sowoABjXko1", "wGDAYAABRGYLAYGDwNU8kMgoABjYPo1", "BgYYGAAAUx2w4MMSBVTy0goABi3uo1",
  "NJcwMwGAAAE6GQCAImCyWADAEAby0goABiZspU", "Ddg2DOWQCAIqCyWADAMAa0goABh4spT", "DXBwZAAwFAGQwwBgKAMgoABhVomS", "BuwbA+AAcLAMoABg1pnx",
  "QYBwYBuGYD4MW5v4AIzKKeeMeABjWsnV", "OgOgdgDgayABgWAIAAI6DIYYAwLAFRTzxgABi1omV", "DdgmDMCKAAI4ziwAEBQGTFnADA0AZTzxgABiZpo0", "BvhYbBFAAESGTFnADA8AbzxgABh1Joz"]

private def bank94 : Array String := #[
  "0oJgzAbBgAIEgL3MXBv4AIjAznlIABiWpoS", "bSgABAsBKFrhXlIABh4Ikx", "KwBYCsBKAAEZkgACPCmko2IAjKZM4AYKgDOGBBUJIABj6JpV", "GrgHAuBKAAEUZIAAiIKZM4AYLgDGBBUJIABjVJpU",
  "NiAgCOMQEARMF0I0IAjjGAAEcYwAMGQBhBUJIABi0ooz", "JxYACCYDKLAAQTAYwAAiQxQABFQdXGgAdVAPhcJIABi1Joz", "HAkBwGxnYAwdAGMzAGDoAjA5KfEcJIABkYkp1", "zAzAlAlAZPABg+AM5MvEcJIABkYsp1",
  "CQlA2UBQSBVwRPEcJIABkYwp1", "DaJgVmBQYUNXDPEcJIABj4up1", "BuYEwZgRgABEwYoAAj4IAACbCAAAnQpizgBhKAM4YEcJIABjZpo1", "bsFhsEoAARUGSAAIhAxlgAAnQxlgAAnwpkzgBhOAMYEcJIABi4ppU",
  "N2Cw2CMAAIuDFAAERgeURUxZwAwpAGEcJIABiZJoz", "0AAEZBAABEoF0KAARkEAAIRgIAAI9ApZQAwrAGAABE8BcJIABh4oky", "G2KcKAAEJQH4VLKAGFoAyIKJIABhXIkx", "BoAA5mAZwVsADC8AVtoAHaQDIABg3Kmw",
  "DQABzUAgAMMQBAAHawCAWKlv", "NbgVsADDMAVtoAHbQCAVJmu", "FHGAMNQBm4wBhqAMnGAMNQBi4wBhqAMHGAMNQBe4wBhqALHGAMNQBPTFMBBjVknU", "8AwDBsHYBYC3tQnsAcit7eAByIhkiit05OkBBmWmn1",
  "JgBgBgGAwLe1CewB2K3t4AHY6562h0AFERDHEUVY5OkBBmaNn1", "NTADADAMBgchKYA4hcgAOIdTHEUVY5OkBBl1mnU", "aMCYC4NQnsAcwwQlMAcwrTBnQA5hnEUVY5OkBBlZJoT", "EwAwEwAwDAYHISmAOoXIADqEAAAow6WkUVY5OkBBl1mnV",
  "GzgAATRjPAABNEYEwFwahPYA7hghKYA7hWmDOgB3DWkUVY5OkBBlZJoU", "3UYEwFtoAHCCAAOEFaGQT2AOEGkUVY5OkBBk4omT", "GmCwLg1CewBxgwQlMAcYK0wZ0AOMGUVY5OkBBkYpoS", "0wWBbaAByggADlBWhkE9gDlBVY5OkBBj0GmR",
  "at7UJ7AHOC5CUwBzgrS1nQA5wUsSAHODY5OkBBjUEkw", "MwAMADADAmAWAWA5AAdILhkiirHPuNwBmVmnV", "GWAO0DLA5gMDAwcgAOsHVBMkUVY5ONwBmVknV", "NzAmCYJgXGgAdoLI4AMTwBhMkUVY5ONwBl5so0"]

private def bank95 : Array String := #[
  "CkAABSZUwAAKTsFhYWC40ADvBZHABiiANIOCIfhZwBkZso1", "NVzAmCYJgWmDOgBwQKYM4AYpgDKOCIfhZwBkZJoU", "bsFhYWC40ADhgWRwAYqgDOCIfhZwBj5Moz", "3YLCwsFpgzoAcUCmDOAGK4AiIfhZwBjUmoS",
  "BwlAKCUAoCwCwHIADjgbJJCIfjzABk1mnV", "2YDCYDBQUFvbwAOSBcJJCIfjzABkWmn0", "BGAMEYAwHAcDkABywIAABSaOMAYugDJJIRD8DABkaLnV", "GzAYTAYKCg5AAc0CrJIRD8DABj1knU",
  "bYbAttAA54EAAc8CyABjCAIAAEmGSwSAISDIRD8DABjYomT", "NsNgWlrOgB0QNKliQA6IFLKAGMYAwAAQsERD8DABi4Iky", "G8eC20ADpgQAB0wLIAGMoAyWCQBDQT8DABh0omR", "G8eC0tZ0AOqBSxIAdUCllADGcAbxTABg2Ikw",
  "DVtoAHXArS1nQA64FsADGkATABg1qmv", "3IVLEgB2QIADGsATABg2qlu", "NwLg3AuBcmoT2AO2BkhKYA7YFaZM6AHbA1qSGAABBi6JpV", "N3AuDcC4FtoAHdAgADugVoZJPYA7oGESGAABBiZomV",
  "Deg0Og0FyahPYA74GSEpgDvgVpkzoAd8DSGAABBh5ppU", "b0Gh0GgttAA4EBAAHAgK0MknsAcCAmAABBhUGmT", "NXFqE9gDgwGCEpgDgwFb2oT2AODAXISmAODAVpazoAcGApYkAODARBg0Eky", "B4OCgKBaWs6AHCgMgliQA4UBSygBjuAMAABKdPKEgABiXIk1",
  "GxgagagGEIAB3DBAAcOAnB5Q8SABiWLoU", "lAlAzAmCwe2gAcIK3t4AHEgMp6QLSABi2pn1", "WD4igACs6tLWdADiwEUBLEgBxYDAAASIVPKASABiXIk1", "G2BwanAttAA40BAAHGgLIAGP4A8SWAkASYfKASABh5omU",
  "N4UFBbaABx4CAAOPAWQAMgQBIksBIAlQqASABhYImT", "G7BYbA6AAdILkAByIDSABg1pnS", "NgsNgsIPdNaWs/oAlLppYqQBKVzoAHJgLJ4AMhQBpNABwBh6Mp1", "bsFhsFhB7pLb9ABJF0lAAJIrTJnQA5UBTJnADIcAZNABwBh0mpU",
  "CD3RWlrP6AJYuglipAEsYRc9aWs/oAlilgJAEsVtoAHLgIAA5cBZAAyJAEAAApMlgJAElB9IoAABh5omV", "Gwe6K2/QASIXQUAAkQwi562/QASIQAAJEK0tZ0AOZAVUsSAHMgKWUAMiwBgAAJODIoAABhZIk0", "Ng90Vpaz+gCTC6CWKkASYYRc9aWs/oAkwpYCQBJhW2gAc2AgADmwFkADI0AZLASAJSCoAABg0omT", "bB7orb9ABKhdBQACVDCLnrb9ABKhpVpazoAc6ApYkAOdAUsoAZHgDWKAWIky"]

private def bank96 : Array String := #[
  "Bq20ADnwEAAccCtLWdADnwFsADJEAVtoAHJYAkikOjZSfjx7uBJXqmx", "aAAOSBAAHQgKWJADoQEABkmAIAA5NAGkOjZSfjx7uBIXKlw", "Bq20ADowEAAcsCtLWdADowFsADJUAVtoAHJ4AujZSfjx7uBHVGmv", "DWhZQUABkuAKiArZSfjx7uBGVJlu",
  "DWQAMmQBSygBkyAMxSfjx7uBFVnlN", "bNgKYfjx7uBEUkkM", "DbDx7uBDUnlL", "DdAf9xiTEjq",
  "N9xhTkkJ", "UsANSwAzuAMMDsLA3ANoDYDEMCT1ABi6Pp1", "1SwA1LADO4AwwOwsDcA2gEMCT1ABi3kp0", "DAZ3AGdwB9gAAAFJsOIwTQD1ABi5qn1",
  "N0wDAwADALwFYTQD1ABiUnnU", "09AM9AP4OCLQD1ABh3Knz", "FgSgGSgG8GOelR0DHgJzKAgFlABiZqn1", "bMFuAduAYggFlABiWpnU",
  "aSgG8GOelR0DHgJ4wgFlABh4qnz", "xYA8WANiwsDBGgxzxgSFABi4Op1", "JgtwDtwDbA0AABNEAABNhnPaAFABiZpnV", "DbC6A7oDeBz0qOgY8BPFz0qOgY8BOhvaAFABh3Kn0",
  "G3QHdAbwEvLaAFABhXpnT", "NLgD4BiwlABg4soS", "00BEDOFABg2EoR", "NMFABg2rmQ",
  "BoYAehgBsMAdgaBlBjgdcBxihoAQBiaJnV", "BuhgB6GAGwwB2BoGUGOBxihoAQBiUnnU", "GrAMHgTgGcCYAwShoAQBh5Qoz", "GuBgIKCwGFoAQBhYMoy",
  "GqDwPBMFhoAQBhXsoR", "cGAHGeAAIzGb0qOjjwEZYcfUjgAQBjYtp1", "D4LDYzwABFGM3pUdHHgIo/BYTikjgAQBi6Rp1", "N+CwkgACOMnpUdDHgI4/BYSkjgAQBiYNpU"]

private def bank97 : Array String := #[
  "BsYAARIYuelR0ceAiQxQABEhi9KjoY8BEhLALAOAQBg4Moz", "KYBkwGJwBjAMEsBywG4YpILgAQBi6Sp1", "apgGTAYnAGMAwSwG4YpILgAQBi5Hp0", "BSUwBgjLAABPGSAAI8MnpUdDHgI8KYAwRngLgAQBi5wpV",
  "NVigACIgxelR0MeAiILHgLgAQBiYNo0", "NWAwjLAABNhkgACJgyelR0MeAiYKwGELgAQBh4wpT", "CmAZMBlBUGMAwSwHLAZQbhljgAQBi4kp1", "1MAYAAAE0QAAE+GKAAIuDF6VHQx4CLgpgDBOeDgAQBiZwo1",
  "DVgMIywAATxjLAABMQZIAAjIMnpUdDHgIyCsBheDgAQBh4wpU", "1YDAlMWKAAI2DF6VHQx4CNgrAYTgAQBhZQoz", "aAACOguelR0MeAjoLwPBMEwWDgAQBhYsoS", "3xZCQsLDgQBg3MoR",
  "GOAccBhgBgGCwQqOEjgABi6QpV", "G44BxwHsGwMDBOOEjgABiZso1", "G5QHKBjAMDDhOEjgABh5wpU", "blAfh4YYUjgABhXMoz",
  "GmwCcBMEwWEjgABhWLoS", "DQGNAeYHGBiBUBqDFgw4IIgngABjYGp1", "3MDA4A4RwAAkisCwMWEIIgngABi5Mo0", "0pANQAAAlisCwWEIgngABiXsoT",
  "N2DhHAACRC4OGcQngABhXMoy", "GMAPGA4wOEZ8AASmEZvSo6PHgJSxYHAw5ZoAABh4tp1", "DZEAASRk9KjoMeAkixZoAABhYNpU", "BNgB4oBxQHCM+AAJYwjN6VHR48BLGwsDzwCXwFxRgAABh4mp1",
  "MYDjA5ThHwAAojCM+AAJEMIzelR0ePASIWLDWHJAAABhaRp1", "bjAcYHrIgACTDJ6VHQY8BJhYsGJAAABg4GpU", "GwjgABKhhFz0qOjx4CVCsCwMWEAYMoz", "DeVz0qOgx4CXCsCwMWEAYsoS",
  "CUwjgABIQYRc9Kjo8eAkIMI4AASkFwcM4rAEAABhZso1", "DQAAJIgAASMFz0qOgx4CRggAASsFYFgYsJwEAABhZMoU", "DQAAJYwjgABJQYRc9Kjo8eAkoMI4AAS0FwcM4EAABg2Eoz", "0lcXxXBwziEAABg3MoS"]

private def bank98 : Array String := #[
  "Bs4F4AAAQTARgGBYUwl4QBh4LmR", "2oMgVBTAwYl4QBh1mmQ", "DRgl4QBh2olP", "DhgAzhgAyGAPGAy8A2GwWyfwAfPYGoJYIEABi6Qp1",
  "DThgAzhgAyGAPGAy8A2GwWyfwAeioJYIEABi4Ep0", "GqGAGoYAZPAGwJYIEABiWJoT", "G4sAbCYBhlYIEABh4qny", "BuLAwkIEABhYKnx",
  "C4BCwAdhlAfSAbUBtgtkvgA+hYEccN4ABi6QpV", "GrgELAB2GUB9IBtgtkvgA/hYEccN4ABi4JpU", "NTAMEwDCccN4ABiXKnz", "sA4LFgA7DDAOwbBbJfAB5gsOecc8YABjYJpV",
  "TAMFwAAAE0VwEwDDZzzjhgABi6Kn1", "1YGGgAAATxaBYGLzjhgABiVIn0", "BrYLZOACPCSgAAjwzjhgABh1JnT", "BsQNgtk4AIiDUDhgABhWJoS",
  "BoQGLUBgABg1pmx", "VDAB1DABmGAHg4GwkYYZYEABi6Kn1", "G1DAB1DABmGAHg4GwkYYZYEABi1Hn0", "IsAaLAGBwB2AMBkFgbFAgA8YHRhhmgABi2kqV",
  "GgcAYHAHYCwGrUBhhmgABiVpm0", "a5YAZhWBsWAwRhmgABh5Qoz", "a5wBsXB5wYRmgABhYLoy", "C/gBr+AGHAQjgABKYwIwAAjwlgFgHAoII7gEABjYMo1",
  "GTAHkwB6sAZhcHqwGE4GYSggngEABi5Qo1", "Gk4Bk4B3AxYGGQgngEABiZqn0", "aVAehnDCQngEABh4qnz", "FgDgGDgGXAZhxYcYIIIIaAQBjXnp1",
  "GzATgGTgGAAAmjgggh4ABiVpm0", "GlwGXAfhYNelR0CngJ4wgh4ABh3Knz", "BgwAwOAMDgDJwDYcDBwxzwhhoABi3nqV", "BpOAZOAdwGDwgA/YHwhhoABiWqn0"]

private def bank99 : Array String := #[
  "GCoDKgNoAAAE8QAACk8MQg+EAAQBi1In1", "BpOAZOAaoAACfDUA+EAAQBiVpm0", "acBwAAASkFlEVrls8ADwQGEAAQBhVJnT", "3wsVYAAAROBmCYLAQBg4soS",
  "DRBwSFsLDgQBg3MoR", "NcGuWzwAPHASwLCwOzAJdgEQBg1mmQ", "4ArADCsAMMCsD44lDwNFABiXpp1", "DcZADxkANUBILwNFABh1JnU",
  "ajAIwHwPCADzQHiYLwNFABh1Inz", "QYAeLAHiwBwOAGxYOGKCgOFABiXnp1", "BsXAHFwB44BygOFABh1JnU", "bBwBwcAeqgOFABh2qnz",
  "YsAeLAHBwBmFhYTwHxhgSFABh6Pp1", "biwB4sAcHAGYWFhxhgSFABh3np0", "cWAHxYAZFgBlwHCFaAFABiVJnV", "BDgBkOAGHATEAATIbCwvHaAFABiXqp1",
  "BiwB4sAcHAGYWFhqs8B8Y4aAFABh6Pp1", "GwcAcHAG2ASgAAJ0JgYAAAJmDaAFABhZqn0", "GwoBwoBvBysMKLaAFABhXKnz", "2wuBYGMlABg4soS",
  "DeNBwxFABg2EoR", "BsGwFQHGgHxRgGGBeH+7gEABjZHqV", "Gk4B0YB0YBowEwMX+7gEABi3npU", "LAwwDwwDaAAAApMILM7gEABjXppV",
  "BrFuAZg4WHEp4AAFEXDLM7gEABi4Pp0", "LcA7DwOCU8AACkyngAAUx8M8JU7gEABjYPp1", "NPAPAOCwpU7gEABi3qpU", "E4Bk4BmDhYSngAAUmU8AACmMp4AAFGFwzw87gEABi5Pp1",
  "DScAycAzBwsFSWlcM87gEABiZvpU", "NuC4GLAwy87gEABiZKnz", "boaGcMI7gEABh1Gny", "RYBk4Bk4BsOBgjhgieexoABjaPpV"]

private def bank100 : Array String := #[
  "GxYBk4BsOBgjhgjnrCWABjYPpU", "aXgGXgHoTnrCWABi1JnT", "3w8DB4QAeBAPrCWABiWqny", "BSUQAI+DOUQAI+DsEiAAJTIIAPBgGwP3lHWABjWrpV",
  "GwJgrgOuAzDZEAASRkEAHhQDmjhnlHWABj2ppV", "bxWB1gagYcThnlHWABjXpp0", "NUMwMwAAAJEPEwRnlHWABi1Inz", "QcAYOAYOAdgXAfBhRwHRmjhnpGWABj5vqV",
  "BtgXAZcBmHFhxjhnpGWABjXnp0", "BSUQAIrAzlEACKwKYEiAAJcMggA8eAbA/e0WABi2rpV", "DYNgLgMuAzDZEAASEGQQAeRAOKOGe0WABjWppV", "0weB4NQAAJGDYGAAACbDOGe0WABi5qn0",
  "DWJCQAAAkoPDFLGe0WABiXKnz", "GuL4oAAIzAlBe0WABh1pmy", "bcHhUKcAwDAAAEEwEw0WABhYLmR", "G6AgoGBgqCsWABg2rmQ",
  "I0A2DADjQDMGBYDMAgok8ZI7WgQBkXko1", "DZgYJwDmAwggAEEa8ZI7WgQBj5KoU", "1gwAzCLAMAAIY4ZI7WgQBjWJnT", "BuWDEEAAgQ1I7WgQBi3KoS",
  "BpQGEH4ABBhU1y2P/ACDC7WgQBiWqnx", "4OFTa5bH/wAjKpvwgBGTg4VN+IAQoZQxQQ2gQBj6Pp1", "04OHwa5bPwARRfDAAEUTg4ggAEOFQxQQ2gQBj1GoU", "1UmuWx/8AI4qi/CAEcWuWw8AEcQAARxmCYIxQQ2gQBjVInz",
  "BgwAYgwAZgYCwGLAagUGSgG4oZaVGgQBkXmp1", "TAYa1y2HgAiwgAAiwzAYQfgAEFBAAATRnFDFFGgQBj5qn1", "NsGHwa5bPwARoXwwABGhsGIIABBwXwMAATxlDFFGgQBjXqoU", "bYMNcth4AI8IAAI8NgxB+AAQkEljFFGgQBi4Knz",
  "Br4Nctn4AIiC1y2HgAiIIAAQsGoFFGgQBiWJnS", "Br4YAAiYJitctjwAQ0GoFGgQBh1pmx", "CpgDsJYBM3YgB7kAmK5RTPBgQBk3Lp1", "GHE4GYwBmGmgcZpRTPBgQBkaOp1"]

private def bank101 : Array String := #[
  "GjBLAZwAAB70AmEgKABh1pm0", "G8bANAbwAAAiQ0gKABhUnnT", "CwHMAGAYwFgZMB0nCAEDgWMDAPww0HgQBi6Op1", "0cDsAYDMDgywMYPMw0HgQBiXEp0",
  "cMAGcMAGxwB4GB8MQQACCwNKGAhoABiVHoV", "LAWA9AAAKIgAB8cA1AoYeAABh1pm1", "DbAwFgM4NQAARMEAAIPAgAAJsMYeAABhZpnU", "N4YHA1AAAEVBAACEQNLeAABg2pnT",
  "NUHgiQACLgwexsfIAhMDYeAABg3soy", "YB8gcwTBGgGMFWAbBGtPaAABiZHp1", "Gk8AZPAGAACNggABC4EoNPaAABh4pnU", "BGAGEYAapPYQAliAABLFT4QAhkC8IAPpgGYGug9KjoeeAljKaEgYABiVIn1",
  "qGADqGADMMAMAACRCwwOBtdB6VHQ88BIhg/AAIbA7KaFgEABiYKn1", "DSA9IDAAAKY1wHXAegAB9cA1ApoaAABh1pm1", "NuC4DAlx8mAAJUNgMFoaAABhZxpU", "DdDQYR8mAAJcPBhaAABg4tpT",
  "LBSYANSYAM4Evco6MeAgGAiSASKABiVpm1", "DQQAQAAAJGCbQBpetjvQA++AUvdiAH3wDSASKABh3Kn0", "gCBwNwDNwDYfQYAApN4wAKABh3LqV", "GvA8AAACZC+AwABRFUAAEWgYwAKABhUnnU",
  "+BU3sIASkFUnsIASkEAACUgqfCAECwF4QAflAMwTBeUACEABiVIn1", "BTgDsJwPBgDMM4DBgPGA8/OeAEABiXEqV", "BYSmwAAKzoAAEtBYY4Yg/AAIHgKt5wAEABh4Kn1", "GnAcAAACYgqCgAAEEQFwAEABhWpnU",
  "CYOg6B8GAAJBAlBYGEEAAgmAqhCAEEwG9YGgABh3KoV", "04DgAAATUFUAAEcgQAAgqA0tYGgABhYJnU", "KCgAAAm4IAABSXwGAAKSAAAUxAABHYEAAILgIAABThpAAABg6JnV", "GqCgAAAnIKpKAACPQIAAQZARFpAAABg3pnU",
  "NfBgACSQIAAEkgbFeCJAAI/AzBMFgAZMoz", "Br4MAASWBWFkIkAAiCA2FhwAXMoy", "BuQZAGClgWFgdmAS2gCAVmmR", "Rgapsa+PsAQhAVGAM4OOFTfiAEIQGUFjQwQBi6Pp1"]

private def bank102 : Array String := #[
  "NjA4MbFyAIRgJwccQQACEYDKCwYABh3KoU", "DVSY18fYAhKAqfCAEJQF4QAf/AMmNfHsAP/gGYKwYABhVInz", "IYDDA0MAwwMMDYhgMoMlANxQfYAAxi3mp1", "BgOD2Nj5AEKQHcGAOYDAwg/AAIUgIAACaM4oPAABh5qn1",
  "DQwODGxcgCFYDhgHYMMQQACFYC+BgACeMoPAABhXqoU", "BoYHB7Gx8gCFoDhgHYMMQfgAELQElvAABg4Knz", "GwY2LkAQvAYPY2PkAQvAfAABg2Hoy", "CcDqDMYAzGAOcDcCXADYtSDaAABiZJp1",
  "0kwAyTADAACGYDSDaAABh4pnU", "0rgDK4A5QAASxjaAABhYnpT", "cCxgBrGAHcHBsByHGvNaAABiZJp1", "BtyAdyAYAAQ5AUgvNaAABh4pnU",
  "0uALgPg41taAABhYspT", "BMEwbgY8BjBRxYUWCaAABh6Sp1", "BswTBuBjBRxYUWCaAABh5Lp0", "p4AZLAGSwBjoBzQACAEAlBKCsaAABiZJp1",
  "8A8C8CwnAAAnwrBYKDYaAABiZRp1", "G2wHbAY8B8OCrBhwwpoaAABh6Sp1", "G3BcBKAAAnQlgGAAACZg+BhoaAABhZxpU", "BuhocpwMKKIMaAABg4upT",
  "oUAGoUAH8Awdgwl8HKOjngICwDBAAICwDCSASKABiVIoV", "DXQHQOwDaAMwS92IAeTgDSASKABh3Kn0", "I0wAATxjgI4B9BgACknYwAKABiXMqV", "eB4BgNwDNwD19BgACiN4wAKABh3LqV",
  "aMAwAAAJsL4DAAFMdYwAKABhUnnU", "zAw0Aw0AxYDuCYQACdCxYUMSaAEABh6Rp1", "3MDDQDDQDuCYQACfCxYUMSaAEABh4sp0", "C4Bi4BypgAAUkoCgLAsD0wCacAf9wAEABiXGqV",
  "TpCAEDYBlSEAIGwDKmAABRFVIQAgbAO2ZwAEABiXIqV", "IsA4sA5UwAAKYmBhoar5wAEABh3EqV", "DZTwAAKEJLoaAAAQPgFwAEABhWpnU", "TBFQBxUAbYBQGBhBAAIIQCqEIAQQgG9YGgABh3KoV"]

private def bank103 : Array String := #[
  "BuNAHjQBgAAJ2CqAAEEYBEWMcNElABi4JnU", "sOA0Aw0AxYDOCYQACegsUMeMXwElABjYnp1", "NAAAT8FV8BgACiJKAAEE4BUWMXwElABi5JnU", "JTwAAKSAAAUkAABMIEAAApi+AwABTEAAAowgABBSAQAACjgxigElABiaJnV",
  "bKeAABRFUAABMYElpQAAgrAMixigElABiXpnU", "2cCcAoVYGAAAJfAygElABh5Moz", "BtQVA4YCC0lABhXMoy", "BtwXAcAwGElABhWrmR",
  "BYRwHhUB2DEEAAgzANCGBoABh6KoV", "BthHAeWDEEAAg1ANCGBoABh3KoU", "NMCeAPKAwAAg3AOGBoABhWJnT", "bFgGUBhB+AAQcgF4QAepgDoABg2qny",
  "0BzwHPAfIH4MWHDBjuoAABiaRp1", "aNAc8BzwH4MWHDBjuoAABiYsp0", "DTwDwKwHSY1MTo94CD8AzuoAABh5Moz", "CkpsIASIYyniAEIIBmgAAnKpTYQAkQxpOoAABiZIp0",
  "GBwHBxyBkWCSgbCOaOoAABiZyqV", "DdIDsLCaAACeJQK0aOoAABh5Ep0", "0lKAoHyYAAlwuoAABhWppT", "ZwHGBGBwPAYYFJTYQAkINgYcOKPoAABiaSp1",
  "bqBzBMBAwEcMEKPoAABh5Np0", "EQRAEAQAABCaAVNNPAABiWJnV", "GBgbAGwDmvilR0eeAj4MwbYKaKOAABiWLo1", "BoDGgMAAApjoaGnBisppoAABh3Mo1",
  "DSUYBgkEACIwL5MAASsEAABOhkEAHtoA5poAABhZtpU", "DTAwkEACJQL5MAAS0HlkEAHt4ApoAABg4tpT", "18GAAJeD4oAAe4gCUEAVpmy", "GXAHlwBjwGXAe4GxYeDCk6sA+ABjaSp1",
  "blwB5cAY8BlwGxYeDCk6sA+ABjZJp0", "BpcBlwGWAxoU6sA+ABi4spT", "RgYAACc3QHdAagcEhAAJEOUiuasA+ABj2HpV", "DZgmC4IzhACGEAtdGZ4AIxAqCuasA+ABjYup0"]

private def bank104 : Array String := #[
  "TAYAACeOLgB4uAG6gGcEhAAJUOUilFgEABi2HpV", "BOBOAAAAURnAAAmQjgGEwaYSWFgEABiaRp1", "2oKg1nAAAmwlAxYMWFgEABh4mp0", "BtKUBQFgMVgEABhXMoz",
  "BST4PAAFIYBJoA4yfB4AApDAMZYAAJyUEJUU94QApDAMhAAJKDBjZOQBDWAZz3gCEABi4MpV", "HBvHBhxBAAIbQDOeACEABiYqoV", "BvwZgZgKfCAEN4BeEAHxIA8TBeACEABh1In0", "KIAAFJIBjQDkgUAABMh0CwJRkAAlYMHsbHyAIcQDGGgEABh3so0",
  "FhGT4PAAFJfAYAApLDHDEEAAhzAL4DAAFEZwQAEABh3qoV", "DbCMmAACiKrDHDEH4ABDqAdYQAEABhYKn0", "bGWAACfDyqCgAAEO4BEABg2pnT", "JgI4AyOAOwMIPwACHkAvCAD5MAZFA9oABiWqn1",
  "EwF4Bl4B6AAAmiAABIoEAAIewDlIoBoABh5pnV", "bYFQGVAecMQQACH0A0oBoABhXKoU", "GmQGZAZKAABJIEAAIfwCloABg4JnT", "HMA3YDtA7QNDglGQACSwOJOTYAKABiWLo1",
  "DQjgMSAxIDAAAToQAAJNAgABADAHZyRAAABh5JnV", "0YBgfMwABPGYQACfDMIAPnwByRAAABhZNp0", "FJjJgAApJgYTCABFcBfMwABMhmEAAmIMwgA+hAFBAAABg6Np1", "BqpgYTCABFkBfMwABNhmEAAmYMwgA+jAFBAAABg4tp0",
  "Br4GAAJ0NKooAAItgIAAfSgCUEAVpmz", "bcFwXCgAAi6AnAMAwAAAivAJgAYrmS", "G6Gg+CqBgYMQKwAXLmR", "BoiAoAAfVgCwMEAXolQ",
  "BtaAuGEAXIlP", "GjAAWnku", "WgDFoAxg5g7DzA6YDY1MTo3gHSxscgB0ymn0CL5XgBk2Jo1", "bMGHAOCAHI2wGlR0DwDkQAByIwDAGBmGn0CL5XgBkZrm0",
  "NsMUBwQA7G8DSo6B4B2IAA7EwMGH0CL5XgBj1mmz", "NLAaCDogBxDCL5XgBi3KoS", "BuUBsalR0bwDmFjcABzC9bOABzCYCL5XgBi3rmR", "LAsAwUwHTAbIjAAjKgxwo49ls55XgBlXmo1"]

private def bank105 : Array String := #[
  "BpMAYGsAZrAG+CWSd8gCKJwQnJ3QA7hYsBLFqABi5wpU", "0sBg3AM3AN8Esk75AEcVDBLFqABiYGpT", "GvgljXfIAiQvgl3CAIkMHRADjBhLFqABiXKoS", "DWNGABFhZXwADlBrFqABh1Jnx",
  "YOYN2A9AoCgTQ6B4Bzg0CAHODasBJFqABjWrqV", "DZg3MA5QHBADpBLoA0qOgeAdIIAA6QRggtqVHR/AOkEwsBJFqABi4Lm0", "NOA2Azgi6IAdYMYAARxhJFqABiXMoz", "BphYAAAiQwSo6J4B2gpgdA8A7QRJFqABiWqoS",
  "NBjANjANzAOLogB3gxgABFhMkBkFqABjXNo1", "DTMA9QDB8AA4IGkBkFqABi1Jn0", "CwCwDgAAAKSxoGABSYuiAHDAxgABHhdSPAA4YFyQsFqABi6Oo1", "04DgUFYuiAHFAxgABEQaQsFqABiXMo0",
  "0wsAAARMEAACTCxoYAEmGCVHRPAOOBysFqABh5KoT", "NY4AABFQaWCVHRPAOSBSsFqABh2KoS", "a4rggBywLGuyAHLAugAHLA1qABhUnnR", "cwDcwD1AMwDKAugDSo6B4BzQIAA5oEYHLbwAOaBMFNDXgABiXLm1",
  "2YBgmBwsIsA4TklR0fwDngWNDXgABh5wpU", "NsDCwo4ozXgABhYHpT", "DTAw4glR0TwDpgbXgABhXqoS", "GsOgAHVAsvgABg2pnR",
  "wzDGwDofA2NSo6N4B1wLG4ADrgTAwuDYUcWxmgABjXrmV", "GhgcYHmBm4BjgJkdA8A7IGQQA7IGcWxmgABi5tpU", "BowcwewZQJkdA8A7YGQQA7YGWxmgABiWrpT", "DVA5AMAAd0CMDlt4AHdAmBmgABhXLmy",
  "FRgB1GAGYwB5MG5gHMGzAbMBsZBjQISFABi5sqV", "GmMAZjAGcwBumxqVHRd4CNDUGxqZnRvAOBAWNnkAOBAbQISFABiXsp0", "DTmAM5gDdBjUqOi7wEeFjUqOjeAcGAjAMBgISFABh2rmT", "wzsAzsA3QY1Kjou8BEQQAAE5Y1Kjo3gHCgLG4ADhQEwMFQNjwfAh4ABi3rmV",
  "BDAcMB4wHswIAE0XTSo6KPARMFMzoHgHDgMwgBw4DCPAh4ABiaNp1", "2MDjA8wOYEACeLppUdFHgIqCmZ0DwDiQGYQA4kBvAh4ABh3Np0", "G5geYG6CVHRR4CLgkowOW3gAcWAmAh4ABhXLmz", "HgBuMAbjAGDgGcCZnQPAONAYQfChYABi3Np1"]

private def bank106 : Array String := #[
  "1BQA0FADKCoEqOgeAceAgADjwEYHLbwAOPATATzgSEABi3Lm1", "NyCoKgyBjUqOjeAciAsbgAORAXrZwAORATDzgSEABiXrmU", "sB2FhoUAQAKTSAAEfBODcFQNzwgFlABi3sqV", "0LCw0OKAIAFEaQAAiEDnAfDg6EAEABi3kqV",
  "BUG6gagFAqlR0DwDlwEAAcuAjA5beABy4CYOeEAEABiXLm1", "GgAAiUCAAAnwkr4ABzIDeEAEABh1Jn0", "BswTAAABLwRFdAAObAQAARiBEAEABhWpnT", "DQAARSBCFMOIJUdE8A50BdBKjoo8BGYGEABg4qoS",
  "DVhWCIJUdE8A58BdBKjoo8BGoGEABg3KoR", "uB1BrgboJUdFHgIyAACMuaujEqOi/wEZaujDwARldGJadH8A6EBXRjegB0IDxpzwaAQBi3rm1", "a6E1sSo6L/ARRktg4AIouhFbEqOi/wEUXQY1Kjou8BFF62cADowFjRgARRY1Kjo3gHRgLG4ADowGwsDswCUKAFzwaAQBiVmmU", "EYHMHGB5gbqJUdFHgI40IABHFNDoHgHSgNAgB0oDec8BqFABjXNqV",
  "3MDqDzA3QSo6KPARIRgGAwc8BqFABi2Lm0", "MwPMDAAAKSxqVHRvAOpAQAACmJh5zwHYABi3rmV", "BuwewboJUdFHgI0IAAI0KqVHQPAOrAQAB1YCYGDGgYAFCFhzwHYABiZLm0", "ZgeYG6DGpUdF3gI8LGjAAjwloBsalR0bwDrQEYBgAAAKMJh5w7B4ABi5LmV",
  "N2D2DdBKjoo8BEQWNAwAKIgAAiIKVHQPAOvAQAB14CYGDGgYAFKFhw7B4ABiWLm0", "Ng2NAwAKTsG6CVHRR4CJgsaBgAUxAABEwUqOgeAdiAgADsQEwMGNAwAKcLGnPB4ABiWLm1", "N2DV2DdBjUqOi7wEVBJWNGABFQWNSo6N4B2YCxuAA7MBMDARWHPB4ABh2rmU", "0wYdBKjoo8BFwXQY1Kjou8BFwYJUdE8A7UBdBKjoo8BEsBvB4ABhYqoT",
  "GzAAACMgsaMACMgugAHbgN4ABg3pnS", "G46CVHRR4CNgugxqVHRd4CNgwSo6J4B3IC6CVHRR4CJ4D4ABg1GoR", "BxwwdAZ0BuhJKjos8BHQTBMUUEP2gABjYGpV", "GmBuAZuAcRAAR8EYMdOPAA70BYUEP2gABi5uo0",
  "BrB0BnQHEQAEQgTBMEP2gABiXGoz", "DTB0EqOijwERgXQY1Kjou8BEYGCVHRPAOAgF0EqOijwEVwGP2gABh3KoS", "aUKxowAIlAugAHAwCyC2gABg4JnR", "HUA6g3UA6g3QSo6KPAROBAABE4EYBgMJPCGIKFABj2Lm1",
  "CoMgqDINY1Kjo3gHBwCxuAA4OAXrZwAODgEwk8IYhYABjXrmV", "B0EqOijwERBAABEQWNAYAFZ18AA4SAaTwh6AABi1Jn1", "DTAwdBKjoo8BEwQAARIXQSo6KPARaBdBjUqOi7wEWgYJUdE8A4WAXQSo6KPARhAbwh6AABiZKoU", "BswAAAiwgAAioIAAIvAsaMACLwLoABw0AgAAjGAwh6AABh4pnT"]

private def bank107 : Array String := #[
  "aw6CVHRR4CLggAAjQuglR0UeAjEC6DGpUdF3gIxAwSo6J4Bw8AuglR0UeAjKAv4dGEABjVGoS", "DeWRZhXQADiIBnBYdGEABiWJnR", "GpUdA8A4mAWNSo6N4BxMAjBGEABhXolQ", "BVgDtsAO2wA7CiXYQBCXSpwAOKgFxHBEJFqABkZOqV",
  "4wB6Gho3AGcEk0djAEERDJHBEJFqABj5NqV", "GhwAcBJ0QA4yAZJdhAEMXBEJFqABjXNpU", "EaAdhYagZEB8GEk0djAECHhFDcMJFqABj5KqV", "0pgDKYAwAACiJhJ0QA46AZJdhAEGF1JcADjoBkcMJFqABjaOpV",
  "aVgGVgHqxJ0QA4+AZJdhAEKGcMJFqABi5upU", "DTgOCEAA5CAYQABDhMJFqABiWpoT", "BwHBCSXVCAJzCSWNdXIAnMnRADkYBkl2EAQEF1JcADkYBNRzQFqABjaOpV", "GqChCSXVCAJowkljXVyAJoydEAOSgGSXYQBAwZRzQFqABi5upV",
  "acBwAAAJ4saDAAnjCAAcnAMIAAgoKZwd0AOTgFzQFqABiZpoU", "1QUCWEAA5SAYQABBwbQFqABh2JoT", "Nil2EAQkFLkIAhILggBysAsa7IAcrALoABysA1qABhUnnS", "OGAGw4YAYYHhSAcIABy0AwgACFgugoABKaTygSFABi0ooV",
  "BosBsGFhFKjongHLwDGAAIaDB7opUdHjwEkbygSFABiZKo0", "BpQGAAAQ8GEXPSo6PHgJYygSFABh3Knz", "NxjiKVHRPAOZgGMAAQCBg90UqOjx4CRDSFABhYKoy", "DAjAejAGxgGxgGxqVHRvAOagEYBgMHW4II4FABj2rmV",
  "agVAUBQUSo6J4BzcAwpCAECgYLpwAObgHZk4II4FABj4LqV", "2CwMDDbwOFIQAgcDwqY4II4FABjYMqV", "IMAPTAAACRCYWD0qOieAc7AIAAQSBhFz0qOjx4CQgxjhg4FABi5Kn1", "GzAYXgd4HCAAILAzhg4FABiXJoU",
  "sGLQO0DAAAKTCAAc/AMIAAg0C6CgAElBvOWAFABiWJoV", "BswGD40AAS4VQAAJcLoYABB4EAACTguWAFABh2pnU", "aOBvjQABIQWOIpUdE8A6GAYwABCIGD3RSo6PHgJSDWAFABhXqoz", "DRwMxWOHpUdE8A6KAQAAhMDCLnpUdHjwErBlABg4qny",
  "HgMY4B4xRFKjongHRwDGAAIVAwe6KVHR48BLQawdB4ABiaKo1", "GngMYxRFKjongHSQDGAAIXAwe6KVHR48BLwawdB4ABiYKo0", "RUAOCgDAAAlixuAA6WARgetiVHR/AOlgEwMsHRhYABjXrmV", "BrYBhiwBviUAAURMIwABDYGsHRhYABi3qo0"]

private def bank108 : Array String := #[
  "NgGGLAG+JQABTEwfEoAApMUqOieAdPAMYAAh0DesHWgEABjXqo1", "a2AYYsAZKYKvSo6J4B1EAgABD4GsHWgEABi4qn0", "DwMY4BgAAFJfEoAAowsRSo6J4B1MAxgACAIDB7opUdHjwEkgb1g2AEABi2Ko1", "a8DCuOAdKw9KjongHVQCAAEAwGEXPSo6PHgJLA1g2AEABiWKn0",
  "bcFwHA6EsQAgKAw2AEABh3NpT", "GUBmBhSAABOcjgN0KYgBAcBwjTi2AEABi3JqV", "GxwHHAboAB1sAuhgAECQEAACUQLi2AEABiWpnU", "CEgDhIAwAACkxwHkIAB10AwgACBYC6CgAEpgZTTQaEABi2JoV",
  "DmAbmAZQFAxqVHRvAOvgEYILZwAOvgEwU08G4EABjYLmV", "EXAGMAwD0AZwQnCAEDwGEp8ADsIBoUOTxYEABjZQp1", "CdMAABWdUFBWEAAQRAZTTxYEABi3JoV", "CfC+IoAAqQ6SugAHZQC6GAAQTAQAAJbAqaWAEABiWpnV",
  "DbgpbgAAATEGQIAEhgTgTI6B4B2cAyCAHZwDaWAEABh5tpU", "3Q0DFkCABIoFQTI6B4B2kAyCAHaQDWAEABhYNpT", "NUFA4VKjoHgHawCAAO1gEYHLbwAO1gEwEABg3Lmy", "wmAoIRc9Kjo8eAlMIuexqVHR+8BKXpUdE8A7aAQAAg2Awi56VHR48BIMBrPGB4ABiXKn1",
  "axYZB7opUdHjwEkYPdFjUqOj94CSMUqOieAdvAMYAAg6Awe6KVHR48BIUBvGB4ABh4Ko0", "aoAAASxY0MACWLoAB3EAuhgAEHwEAACQ4DGB4ABhXpnT", "DcdBQACRC6DGrgASIYQADuYBhAAEIQF0FAAJEgN4ABg4poS", "CwYe6MPAAJS6CgAEpdBQACTC6DGrgASYYQADuoBhAAEIwF0FAAJFgN5wQAABh3JoV",
  "DbBh8aAAJIgAASRAAAlQsaGABKhdAAO7gF0MAAhKAgAASNAZwQAABhYJnU", "a90YeAASxfGgACWMHuilR0ePAS4YPdFjUqOj94CXDFKjongHeQDGAAITgMHuilR0ePASPAYQAABg3qoz", "10FAAJEJLCLnpUdHjwEhBhFz2NSo6P3gJCC9KjongHewCAAEKQGEXPSo6PHgJIgMAYqny", "2EAAQrAXQwACFYClR0DwDvoBY1Kjo3gHfQCMEAXolR",
  "G2goAA7+AWNwAHfwCMEAXHkw", "BqVHQPAOAQBY1Kjo3gHAIAmEAXIlP", "GgYCmEAWHku", "EHJHAHS9yRwB0zBMAwOSGAOlDkjgDpOnAJk4AdHIJSohjzkkw",
  "B2B9gYcBjAxqB1B2FhwYpMnM56t4+DhnaNoV", "b2B9gYcBjAxqB2FhwYpMnM56t4+DhnWpoU", "BoLAHhWAcwGDEpMnM56t4+Dhm5Poz", "Gg4BoXAdgxlMnM56t4+DhmXpoy"]

private def bank109 : Array String := #[
  "aXAYwDBxKCQBhXInx", "OMAyGAOHANhgDDgNgcDngPOCHDDMPwCQBj4up1", "NGDjAwoDQaA+MpA0jDMPwCQBjXopU", "awwBhwHnDEUAARxjMPwCQBi3Koz",
  "aoDQGAACJCYGBE5SXnRjwEDBPwCQBh0ony", "DTwGUYKQBg0nnR", "RgcYHUAoFaAZgYVoByXIQBBwVFBE2QSABj0nnV", "GmE4AwMTgHAMEoImmAABi5wpU",
  "axUBhlQKBgImmAABiYEpT", "GtA0EwWGmAABhYtoS", "BFmAdQMVAMAwYYWLGAABh6Sp1", "BpFQMVAMAwYYWLGAABh5Qp0",
  "DYwIwJgPLAJpIAbGAABhYmpT", "EWAcWAbFLg1+8AIiCxcGzgAiINQKODxgABiWpoV", "bAbAzAAAAkwsUlcGvd/gCJg7MEwKOA3gABiXtoV", "PA8GwAAASodYVsLDhRwGAABh2qoV",
  "bWAsEkAAJcKwOAAACZDOMkKARcFwGAABhZxpU", "G3A4SQAAkILhQymAABg4kpT", "aYuhoKihACNgmAABg2Joy", "BGAHlwGeAHhngB5aCJOAABiZIqV",
  "Gk4AaYAZpgBuTLCAITAiJOAABh4npU", "DS4CegDmCegDpOAABhUnnT", "GPAVYAeMFWAHOwBsUWOOAABh6Sp1", "bjwFWAHjBVgBsUWOOAABh5Ip0",
  "asE7AHOwB0OOAABhYupT", "HgcFIAAE5cJeAPBQOXgDtOWOAABiXIqV", "BpwAAAJozgU4BjBTgHOWOAABh0nnU", "B0HQFgMNBLoAYwDBKGCwWABiXIlV",
  "4DgAAATIZwFPBCAFZGDZQwOAABh0nnV", "Buo4AAACbCOAwAAAmIM4yQoBGIEwOAABhZxpU", "aUFKUGGLOAABg4wpT", "bcFwKihACNQJwOAABg2Loy"]

private def bank110 : Array String := #[
  "BwbAKAYCgwYLzwlgKABi4wpV", "vADA0UAwFAmCYLDwQEAABh4toV", "NCBwJ4A8IJ4A68A4QEAABhZOp0", "DcgHArwDGCvAOEAABg0nnT",
  "BHAccBrB7gHMgHxYLBCSACAaBiXoqV", "BosALAbB8AwDBSACAaBh3In0", "hgOHAOHAMeAAAAKSMEJYAAaBh0nnV", "DRwBwPAIFTBT0IARFATCcpLzox4CDIDYAAaBhVIn0",
  "GoB6sAerAGAAAmw5AwMFhYcCCALWABiWpoV", "BpYBYFhCAMCnoQAiSAjBCALWABh1In0", "CwCwLBoAAACkjAMEJoAWABh3IlV", "acBwcGCnoQAiaAmCqnhCAFCGcpLzox4CEIDoAWABhYIn0",
  "WcAdnAGxPAdgxPAcoHCGA04ABiXtqV", "BYBYFhoAABREYAAARRAQAAClC56VHRjwEJQEQwCgABh4IlV", "acBwcKeEIAUxMFPQgBFMBMFPCEAKcM5SXnRjwEJwEwCgABhVIn0", "BwHBwp4QgBSVPCEAKEJgp6EAIqgJgp4QgBQQZykvOjHgIUgLpAAABhVIn1",
  "GnAcHCrKYAAAiuAmBiznpUdGPAQrAZAAABg3olU", "Bui2AAAEigbAAACXwKooQAiyA4AZMoz", "G8HC8AgqooQAi2AoAYMoy", "GqehACLoC6C1AAVpmR",
  "NgYiQDRgPYBIDYlIA4wSdHNjKSABlXpqV", "2JANEgD6AYOgGCUQA4SdHNjKSABk3In0", "CwYLABzBXAdgHgGxYTgk2E1DKSABlWJpV", "BphwAahwAawMLBYQk2E1DKSABk3uo0",
  "KGADDgPDgDhwDGAOAxg0Jz0qOjHgIdgLgk6MxDKSABlYolV", "YcAGocAGsAAABRFhYLDQAAChDOCTo1DKSABk6Oo1", "aYoAaigBuGuOHDLCTo1DKSABkXKo0", "bMEQVwHUFQTo1DKSABj2poT",
  "2YAgvA6gqA1DKSABi1pmS", "CDgDOBHgDY564NSo6P/ARUEYHPSo6DHgJTPAbnpUdGPAQCgH0hMEzFKSABlYIlV", "bHgGcAAAEkQAARcEYE8AwAAgHAMhMEzFKSABk2Hk0", "BGQBl8AbFwbGdAEZBmCYDwKyQqHMlKSABlXHo1"]

private def bank111 : Array String := #[
  "jQDYrgMAAAoiwoDQHtZbQV4ABi3Ko1", "Gy4BqGowDgDAxz1walR0f+AjoNbQV4ABiXIn0", "1jDANQHA6gqDQV4ABh1pmT", "YcAeHAGHAacKDGRhhgKCQBi3Ko1",
  "BocBhwG4HgDAMDnpUdDHgIjAxhgKCQBiXIn0", "oDCgNQAAATxcpLzoY8BEoEwMMnPSo6MeAgVAJhgHYABiaIlV", "0KA1AAABMhcpLzoY8BE4EwMMnPSo6MeAgXAJhgHYABiZIlU", "BCQA0JADMYAwAAE2FmAzAAAApiYRgc56VHRjwEDIBVXGGB4ABjUHlV",
  "QsANCwA5gDQD2eA6ACAFCFXGGB4ABi2JqV", "EgSAAACVggAAi0DRAYAAQOgEbGGB4ABi2Hk1", "FREAxEAwAAJaCAACLwIwTcAYAAQPgFdGGB4ABi2Hk1", "w4A8OAMOA94VzWgAgBThtGGB4ABiYsqV",
  "GhwGHAdhSiLUFQGGB4ABh1pmU", "N8PAwcUAACQwMwTBYGB4ABhZNoT", "BogIMFC2Fhx4ABg2qoS", "BpwDAMGQt4ABg3nnR",
  "IMA4MA9ID0gNoKgqBRSwkCQBi2poV", "BpwHAeAAACKIwDA56VHQx4CPQKXuUdDHgIozlJedGPAQWgFSwkCQBiZon0", "BqgoJAAACOJgYOelR0MeAj8Cl7lHQx4COLlJedGPAQXgGwkCQBh0Gnz", "BoKC/ADL8AMAAESEYBgtPWFpAaBjVIn1",
  "RcAcXAGxcGk4AJo6AAAmjDZ6wUAaBjUolV", "DTCAMwgDYpcGvN4ATxAABGhMFPEIATxMFZykvOjHgINQDp6wUAaBi5on1", "CKAcUBsUuDXm8AJkIAAI8Jgp4hACZCYJganghACszlJedGPAQbgHT0ghgABi5In1", "EZKeaEAKyp4IQArLFLg15vACbCAACIgmCniEAJsJgoKeCEAKozlJedGPAQcgHQ7WBgABi6In1",
  "E6MXBuTgArOxkYAAKoqsXBpOACdCp6EAImCYAAAJ0JhrOelR0Y8BB2AdPWBgABiXolV", "2IIgYpcGvN4AT4WLg0nABPhqCoPWBgABh2poU", "BoQBAp4hACYgiLUFQWBgABhVpmT", "OCMBowGxylwal50f+AiiAqehACMgmCXuUdDHgIyCYTnpUdGPAQggFzxIoABiaIlV",
  "a4IwGxylwal50f+AimAqehACNgmCXuUdDHgI2CYTnpUdGPAQhgFzxIoABiYolU", "CGAaGAYAAI6CMFJuUl50bHgJ4uUl50Y8BCKAZWMvHgABjYIn1", "BtDAHQwBscpcGpedH/gIrgKnoQAj4IwDgDAxKlwa550f+Aj4M56VHRjwEI4BlsvHgABi6IlV", "DaMA6MA2OUuDUvOj/wEWQFT0IARCBMCgMGJUuDXPOj/wEQgZz0qOjHgISQDsvHgABiZolU"]

private def bank112 : Array String := #[
  "FEB6IB6IBscpcGpedH/gItgKnoQAiMCYVAYMSpcGuedH/gIjAznpUdGPAQlgFyieJBcgBj5olV", "FEB6IBscpcGpedH/gIugKnoQAiUCYCgGDEqXBrnnR/4CJQM56VHRjwEJoBcKgmpBcgBkYolV", "YCgYoHvCtAAABTEwnOeJBcgBjYKp1", "NJQAAEzB5QAARhARgYlS4Nc86P/ARSBAACFEAueJBcgBi2Hk0",
  "G+HgYKLMEweJBcgBiXtoT", "IAIE+Ac+AYAACcgAAi0CMAwSjjgCLsaBj1In1", "nwDnwDAAATRAABF4FKnPOhjwEXgRg2oh4hQCaImOSALsaBj6In1", "DaIDogMAABPEAAEYgTBKnPOhjwEYgTBWcpLzox4CFkAqOSALsaBjZon1",
  "GMQPEDUOEUKCAAJkJhKbKQBcgBjYMqV", "BOmAAArOgAAJ+Cp4IQAqiAACNoCMCoAAQugFRyQBcgBi2Hk1", "3w8AAAE6EwU8QgBOhAAATCBmCYLByQBcgBiZtoU", "NEBDlYGFsLDiQBcgBh2qoT",
  "04AAAR2BGAYFPQgBHYEAAEcwGS5CAIYwDcgBhYnnS", "DVDoUwMNQWS5CAIZQDcgBhVHnR", "BpYFgWAcBwHbgEgaADcgBhVmmw", "BoAwaAOGA0YDkGLBgQvJKCiIEABj1Ip1",
  "G4OAGsDFgMCMBrBOUl50Y8BDWAZKCiIEABjZIn0", "DZCtANYGBgWCc9Kjox4CG0AqCiIEABi4IlT", "DcUA3DODBwnKS86MeAhvAKiIEABiVIny", "HBCaksa937AEpmCansIASms/Vh7KEABkXnp1",
  "CGA0MA4TUljXu/YAkixYMTU9hACSO1mlh7KEABj6Pp1", "2GA0MA4SSxrtyAJYsWDEkAAJY2lh7KEABjVHpU", "BCKksa937AEiFTyEAJEKwMWAwAAAFJWCcpLzox4CHcA20sOIEABjZon1", "bCKWNduQBJhAAAkwqrAxYDAsE56VHRjwEPIB0sOIEABi5IlU",
  "GwipLGvd+wBKhU8hACVC4ZwYOE5SXnRjwEPYBsOIEABiVInz", "BsIpY125AEuHlcM4MHCc9Kjox4CH0AuIEABh3olS", "NSBIEuQgCH8AuIEABh2nnR", "0IAgAQFEABg2Hkw",
  "0ChDwB5xDwB14BsWjDlWgABjaOp1", "a0ChDwB5xDwBsWjDlWgABjXIp0", "Da8AwAAhjXgHJchAEAcATDlWgABi4HnT", "QwBkMAcMBrBWgHYQhhh+8AaBj0olV"]

private def bank113 : Array String := #[
  "GiMAYjAHGB3AUG4cGE5SXnRjwEAsATBUDCwaBjVIn0", "GQwANkMADEMAOGA0MAwwNgMDhDBUFLWABj3nqV", "IYAYhgBlgaMEIYKgIWABjXIlV", "YYB4cAeHAGAAAmwqeEIAUx0AAICIAiGCoCAyABj2Hk1",
  "bIwByMAbGAbhngYKeEIAUIZykvOjHgICYAmCoCAyABjVIn0", "RgGRgHGBuCnhCAFJzgwU8IQAowzlJedGPAQFQBcYKgYSABjVIn1", "NIwDIwDjA3BXODClnPSo6MeAgLgCYKgYSABi3olU", "bfAbGXwGYrHBgKgYSABiZQoz",
  "G4geJiB4QwYSABhYJoy", "DDgDw4A0OANiwYnA54DtALWABh6Pp1", "DcOAPDgDQ4A2LBicDtALWABh3np0", "DUOANDgDLAY0BgrWABhVInz",
  "MHxQB8UAZwYkBgAAAnM5SXnRjwECMAfH8AWABiUon1", "DwDDwDuDTCYDCYgACaM48AWABh6Kp1", "aJAYkB6DFgxMQABPG8AWABhXKp0", "BvQdAWASsDBWABg3IlT",
  "WAYWAehOgHmZeKIAAWBiZqqV", "G9B0E4E4CpiEAJozIACA4CugAABhXLp0", "Ck8AAJKDCeAAElBnAnAVMQgBPERAAABhXNp0", "EYHhQB4UAZwTBgAAJkOKBhOelR0Y8BAxAHQTAAABh0olV",
  "Ddg2BYFdVTEIATYYTAAABhXup0", "8PBwAAAKSAAAUxAAAKEKnhCAFJVMQgBOhjAAABg6Op1", "DfDwcFSVlVMQgBPhjAAABg3Kp0", "DXBwAAAl4KniEAJiCIsAUnnT",
  "GFgB4WAGFgHDAdJ4AASCBMPDieA7wwBSwaBi6Op1", "Nw4A8OAMOA4wMkDYECIwBSwaBiXHp0", "oHAHAuCiA+KOJ8A5bGAKSABi3Hp1", "WGHAHhwBhwHtIHQAQAojQIABMhrGAKSABiXpqV",
  "NDgMOAwAAE2HUAAIIYAmAKSABh2Hk0", "Brg4AAASWBAACAoCMFLKSABhXnnT", "BRAdEBigYoHcAAACcuCVOedAx4CcmE5SXnRjwEEcAVJACwaBiVIn1", "OA4LghLAACTwNwcSEAAk8DKKGASABiYNpV"]

private def bank114 : Array String := #[
  "BwHAoMaoZIQACUQIgwp4R1EFlABkYwpV", "jIwAAVnVPBCAFcQAAE1B1AACCaAKnhHcFlABj2Hk1", "NcHAAACVQIAACbCAAEDwEYFPEIATYQAAE3BkuQgCCeAPhHcFlABjZnnU", "bRQAABK4GlAACCICYSLJchAEFEARHcFlABi1HnT",
  "NODIU4GIIABBMBncFlABiYtoS", "GqChkEAAgqA1lABhXNoR", "BrguCuAwGFlABhWLmw", "QUAcaAfhnBgYbhOUl50Y8BBZAG0gJgABiaIn1",
  "bBQBxoB+GcGDhOUl50Y8BBbAG0gJgABiVIn0", "1oIgRAYWCc9Kjox4CC6AMgJgABh4IlT", "MHhcEQXAxIOFiiWBgABi5kqV", "BsQbBsCpiEAJoyiWBgABiYNp0",
  "8BgKBoFAoBDizZWBgABi5kqV", "FgeA8AAAAoieBqpiEAJkJg4WOWBgABiaQp1", "GuEgkGqQKmIQAmwsUOWBgABh4Jp0", "ap4hACdDS0WBgABhWpoT",
  "3wkBgkEuQgCDWAJgABg2nnS", "EzAHIwBjBxgcYHnBgMHOUl50Y8BBtAFShhmgABi1In1", "DZmAORgDGDjA4wPODAYOc9Kjox4CDeAKhhmgABiXolU", "G4YcGFsB+HBhmgABh4mpT",
  "YwBmMAdjAHmcGBhzlJedGPAQcwBMcHcAaBi6In1", "hgMXANwwYNAACDqAIhjg6gABi2Hk1", "NjA4wPjAPODAw1CcpLzox4CDuAJjg6gABiXIn0", "RpgAAmQo4Bo4B2CqBCAFJx7GOGgABi4MqV",
  "NDQ4cNcFUCEAKI0MGGOGgABiYJqV", "DfDwAAAToVPCEAKY6sGOGgABh3NoU", "N5bYDhFLGu3IAkoMSAAgkDbAfHGOGgABhZMoz", "DbwOEUsa7cgCTgxIACCwN4GQQmgABg4Moy",
  "jAxg4wOKAzDzgwUJz0qOjHgIQYAuCKHgABiXIlV", "bFgHMFhCKWNduQBKwYkABB4GDAOEUsa7cgCSPGCKHgABh5Mo0", "N8IoDAAAlimDXOQBCIEAACWgsKHgABhXtoT", "BthxCKWNduQBLwYkABCYGEUsa7cgCRCQngABg2Koy"]

private def bank115 : Array String := #[
  "BGBjBwiljXbkASkAACUxgecGAwc5SXnRjwEIsAXKCKLgfyQBk1In1", "2MDGDhFSWNe79gCSKnkIASRjA84MBg5z0qOjHgIRoAqCKLgfyQBkXolU", "2whFLGu3IAljCKksa937AEsYRSxrtyAJcPGCKLgfyQBj4Moz", "NJRFU8hACRCxKLgfyQBjYtoS",
  "44AAAlMIpY125AEmGEUsa7cgCSQMSAAh0DCKksa937AEmGEUsa7cgCRgkIY4LgfyQBj6Mo1", "DeOAAAJIwiljXbkASoYRSxrtyAJLAxIACHwMIqSxr3fsASoYRSxrtyAJKCQY4LgfyQBj2Eo0", "GgAASxAAAlwgAAScFMGucgCAICp5CAEuEAACTQLE4LgfyQBjZNoT", "NJRFkVMGucgCAYC8LkLgfyQBi2qoS",
  "NSAAAICgKQFAUCWNc5AEGoBfyQBh1pmR", "DPAGQsAGQsAGwxlgGsDQVijiAoABi5KqV", "EwBlgBmWAHqwWDDhWaCAoABiaKpV", "GlgGcAZnAG4cZRaCAoABh3KpU",
  "aTgGTgG56VHQx4CJDCAoABhUonz", "DTgOAYHPSo6MeAhSgCoABg2IlS", "GXgB5eAH8FhJz5pUdHngI0MopggCAaBjZPp1", "BCwAZCwAe5YBmCwMGCGAewSkggCAaBi6Sp1",
  "wMMDFQDFQD0Bg1z0qOjHgIVYAqSCB4ABiWIlV", "aCwBgsAeFYBzBNz5JUdHngImCxSCB4ABh5vpU", "Gg4Bg4BpYMZCB4ABhXtpT", "IwDIwD2DMwDGgPh0UqOhjwEXBiQACLgxhg6gABiaNo1",
  "EMA0MAw0A2MA2wkABGQdi6CVHRx4CMgyGGGgABiXNoV", "1GA0YD2DZgMcDUHRSo6GPARsGJAAI2DGGGgABh2po0", "vgO+A30kAATIYUMAAKTMFhW4wQAABiXIqV", "CgYoGHAYcB5ChgABRFjYwwQAABh3KqV",
  "a4OEImAAFMdQAAE6EAAEQgYwQAABhUnnU", "DS4DLgPlc9KjoY8BEYEYOAAAJSDOUl50Y8BC9AEQAABg5Inz", "00DNA3PSo6GPARKBMCLFnKS86MeAhfgCAXIny", "KAZjAGIwBlA56VHQx4CJwJg56VHQY8BKcnKS86MeAhggCIcCAyABi6In1",
  "GgoBmMAYjAGUDnpUdDHgIpAmDnpUdBjwEkcnKS86MeAhhgCIcCAyABi0Hn0", "1IAaAOhsJAARWBWCMKAARWBcCAyABiXNoT", "sBYIPADg8APhwSQgAEiG8dSQAyABjWJpV", "1IAaAMGgDhNgABNGdSQAyABi3Kp0"]

private def bank116 : Array String := #[
  "0BFgBkWAGx4JIQACVDebLwAiQBjWJpV", "cALAGCwBsQmwAAmQ0nIACMwIAABRHbxzwAiQBi6Op1", "DVAHAMHAPITYAATYWNZzwAiQBiXHp0", "DYRYAAToaUAAEbgbwAiQBh1HnT",
  "DfDw0BgAACGmAIiQBhWHky", "BMHMHmB7BwoBjgag6KVHQx4COwMSAAR2BlFDVwYCQBj2po1", "GxwGGBuA4G56VHQx4CPQIwOelR0GPASkFz0qOgx4CSM5SXnRjwENcAVDVwYCQBjZon0", "bKBjB0OelR0MeAj8CYOelR0GPASsFz0qOgx4CWM5SXnRjwENkATVwYCQBi3Inz",
  "NlAwAARBASXRZLkIAhtgCYCQBhYHnS", "YGHAYcBpCbnpUdHjwEpUGMrFDVQKCQBj3pp1", "BocBhwGkJYAASRUGMlDVQKCQBjXKpU", "BwcIRc9Kjo8eAli56VHQY8BLEAAApLnpUdDHgIjgIwOelR0GPASGBc9KjoMeAlwzlJedGPAQ4QBMUNbACQBjZon1",
  "GuEI4AASIQAAJEKoAAIkgIwAAASEEAACRQMlyEAQ4wBUNbACQBi5HnU", "BtEIuelR0ePASYXPSo6DHgJMLnpUdDHgIlgJg56VHQY8BI4Fz0qOgx4CRgzlJedGPAQ5QBNbACQBiXInz", "NhHAACVDSgAAiaAmCipCyXIQBDnAGQBg3nnS", "BgMsAVgDWCk5AARPARWAOVgDvPSASABiaOp1",
  "BoYGcAuAbhJLJuuQBFEBFwDvSASABh3Ip0", "BrhLgGAACKYDLgHSASABhUnnT", "FYCsCwAgAIBhTyEAJEIwThgCwyABi1In1", "KwFYBoBoGsDBOeAAyABiXIlV",
  "aTwBk8AfEJsAAJ4uCheAAyABh5Gp0", "0AsAsCwUmj3GsAS4VUCEAKTDoQASABiXuqV", "sAsDbCdJAARdAVPBCAFZVQIQAojToQASABiZuqV", "GnAcCvEkso65AEXwFVAhACmNoQASABh3KqV",
  "BrwPAp4QgBQhAABGEBJYQASABhUnnU", "DYRYAATEERdDQVIhACTgyABg2JpT", "JAIgGIgGoYAABKQTDJz0qOjHgIf4AiCB4ABh6IlV", "akAiAahgAAErBMMnPSo6MeAgAQAiCB4ABh4IlU",
  "xMp0degCNICKwBisAZYFgWAcB6YBKUgAuUYB4ABiZGqV", "ELAHCwBqFgGgGxRtoYB4ABh5yqV", "2YA0Aw0A9aFSIQAkECYB4ABhWJpU", "b4eAAAI3gIwUt4ABg3nnT"]

private def bank117 : Array String := #[
  "WBYJhAAJzMgAEcQGSWTdcgCOICqbxiAE5lN8oAABiXHp1", "rArAlAsJQKCAAJo0qHIoAABi5uqV", "aaAaAMEksm65AEdQEYJiAAJ4qHIoAABiXMp1", "BFAOgsAsCw1SZvcawBJYGYgACZDrGDooAABiXup1",
  "OA4J0wAAFZ4nTAAAVRkllHXIAjyAzop+IQArNBAAE2GdMAABUhtPooAABiZuqV", "0sAsBWw1pOQAEewFTwQgBVGYgACdDSpooAABiaOp1", "GqnAcGvBLJLJuuQBH0BmIAAnw0spooAABh3Kp1", "N8PAAABMQQAAR/ARgU8QgBMQQAAE9BkuQgCAZADooAABhZnnU",
  "DRAQMUAAEQIBMPFkuQgCAbACoAABg1HnT", "kDBQDBQDcMU8hACVwJgocTlJedGPAQDoAZO4AABh6In1", "BouAYuAbgAACIUAqElyEAQD4AZO4AABh5HnU", "BDgoKGKGZEgAEQ4BpCGgABh6No1",
  "B8Ax8A5sA2JsA+IX8l4AABi6Jp1", "DSwCwBQIwpMAAKoigKoEIAUxn8l4AABiZOqV", "DYRGAAFcdSgAABEaASgkuQgCAnAC4l4AABh5HnV", "NkJBTwhACjDIgAIUwCyqkQgBIMBl4AABhXMpU",
  "3jgQGAQAACArAD4AABg2Hkz", "GBqAPAGDwBuDDnpUdAx4Cc2gggCAaBi0olV", "BgwkAwkA6Mc9KjoGPATRMNnPSo6MeAgLwA6CCB4ABiZolV", "0LAMLAMAABPGRAAQtgEAABNwVSIQAkWAiCB4ABh3spU",
  "0gPSA3geAAAApKwOUl50DHgJyCoSJPIUAkaAqCGAAaBiZIn1", "DgMOA3DGHPSo6BjwE2EYNnPSo6MeAgNQAvoQQAABiaIlV", "aKBigdCY56VHQMeAnQmCs56VHRjwEBuAFQQQAABh5olV", "aAAAnwjwGPAZKAACJ8AjBxxJchAEByAEQQAABhZnnU",
  "aIpIGSBgAAihAJgQRJchAEB2AEQAABg3nnT", "FYDxgBhqAGsHNAGUDEYUAAijAN5ywJAaBi5NoV", "rAAAATRjgOsCGA1gU8hACTICMGzlJedGPAQH4AfOKAAaBiaIn1", "BtwAAAJ4ygdwRgbgp5CAEmwEwnKS86MeAgQQAuKAAaBh1In0",
  "SA2CQPGA6QAAJkLEUBxgd5zTQ4ABi3tqV", "sCniEAJsOwwGwAABJ8BAAAKIznpUdGPAQIoAfOaKAABiYolV", "NcAAAE6FwjA8U8hACUICYKeEIAUxnKS86MeAgRwAuaKAABh1In0", "4AAAJ8KnhCAFJcIwPFPIQAlGAmCnhCAFCGcpLzox4CBJACpwwAABh1In1"]

private def bank118 : Array String := #[
  "1wU8QgBMQVXCMDwAACUoCYMs56VHRjwECWAFwwAABhXolU", "GmKMKp4hACZgzCqkQgBKcBwwAABg4MpT", "LgMuAwAAEygYQIQAAARagEYJSwB5AaBi3nnV", "BWBWAAAAm4LwPBqwDBKGAJAaBiVIn1",
  "BcFwAAAJyDISDgp5CAErQEw2cpLzox4CBTACpoAAaBh3In1", "LALAAAATsGECEBhTyEAJXgIwShgCwyABi1In1", "I8A48A4RYAATYQcA3Kil50a8BABAE4ISSpjXx9sAT0FSwk04ABi3to1", "BYBYAAACfg6p4IQAqip5CAEswEYFPBCAFcZRQGtSABi1In1",
  "sAsBTxCAEwgYRGAAFZ3VgAACWoCMBLKGANSABiXolV", "YUANhQAwAAE5gSSAMAAEYYBGDZRwFrWABi1HnV", "sAsAAABMoElU8EIAVlTyEAJcgIwSigBs4ABi1In1", "sAsBTxCAEzgVg1VgAACXYCMHLKOAs4ABiXolV",
  "mSAwiMAAKzqnghACogkowCKAAEDGAFQwA4ABh2Hk1", "WBYFPEIATWB2hgAACX4CYs56VHRjwEDKAFRQCgABh4IlV", "HBwU8QgBNoGERgABWdVwAACQEAmCiznpUdGPAQM4AVLAAABhXIlV", "GwiwAAnoIAACeggAAJvAgAAJ/AyIACAmAKniEAJvAgAAJngKpEIASBgHLAAABg5spU",
  "NhFgABPwfFiFBBZEABAVAFEFVIhACQUAoAWKpT", "ap5CAEg4BAACAuAIcClAUEAVpmS", "a4VQKAAEBkAXAYBgAACESAJgAYLmx", "G0DYC0GBhFgKwAXLmw",
  "FBwAZcB4OAG5S4MS86P+AhLlMal50e8BCXKS86MeAhLlQWxLzo/4CE0jFHwMlBCmaBmXIn1", "NocAM8Dw4A3PXBiVHR/wEEXPY1Kjo94CCLnpUdGPAQRc+C2JUdH/AQRjFHwMlBCmaBl0olU", "oocAMeA8OANK4Mc9AEMUsa5yAIYpchAEMUwWxz0AQxjDFHwImhCmaBmUnnV", "ChwAzwPDgDcpcGJedH/AQIQAACiLlMal50e8BAhcpLzox4CBC5UFsS86P+AgQ7OUl50Y8BA8gBMMUfA+BCmaBl6In1",
  "BtFAGkHigG5S4MS86P+Agw6uUxqXnR7wEGFykvOjHgIMLlQWxLzo/4CDDOUl50Y8BA9gBMUfA+BCmaBlVIn0", "HKXBiXnR/wEKFSXuDGAKS5TGpedHvAQocgU8IQApM5DGpkd/vAQoZGCYqSHwIUQBmZIn1", "aUDnrgxKjo/4CHDoJcCEAURc9jUqOj3gIcLnpUdGPAQ4VZyGNTE6veAhwmCYqSHwIUQBl4olU", "IhgAZlAGsAguDDgAgIKnhCAFMWNMACAggABAQYLYcAEBBAAAKYxggqKkhE0IUQBm3Hk1",
  "EOAeuDnsilR0e8BAwXBLGxcgCBgmGKKkhE0IUQBmWqo1", "HAAABTFylwYl50f8BBQVJe4MYAowuUxqXnR7wEFBcpLzox4CCguVBbEvOj/gIKDqnhCAFGGcpLzox4CCFACYYoqSHwIUQBl6In1", "NIJXKXBiXnR/wEHBUl7gxgClC5TGpedHvAQcFykvOjHgIOC5UFsS86P+Ag4KnhCAFKGcpLzox4CCHACYoqSHwIUQBlVIn0", "YHGbXPgtiVHRf/AUkQc9KjoDHgKSuDDgAhIKnhCAFOFjTAAhIIAAQkGC2HABCQQAACnDGGKJ2BE0IUQBmXHk1"]

private def bank119 : Array String := #[
  "564MSo6P+AhYOpcCEAUEFz2NSo6PeAhYIAABQQZyGNTI6veAhYJkiqAAQBi5IlV", "2M2qgtj7vACmKnhCAFMXKXBiXnR/wENBUl7gxgChguUxqXnR7wENBcpLzox4CGguVBbEvOj/gIaCp4QgBQwZykvOjHgII0AMiqAAQBiVIn0", "IzaqC2Pu8AKEKnhCAFJU8IQAoQuUuDEvOj/gIeCpL3BjAFFBcpjUvOj3gIeC5SXnRjwEPBcqC2JedH/AQ8FTwhACigzlJedGPAQR4AZSWAAQBiVIn1", "DYzbBbLOACjCqyueuDEqOj/gIBApcCEAUcFz2NSo6PeAgEC56VHRjwEAgXPgtiVHR/wEAgXFnPSo6MeAgkQAyWAAQBh3olU",
  "BrlLgxLzo/4CAwKVwY56AIDAueuDEqOj/gIDArgw4AIDAuUmB0Y8BAYFMEIAgMDYWAAQBhZMoT", "8DngM8DngNz1wYlR0f8BAoFz2NSo6PeAgUC56VHRjwECgXPgtiVHR/wECgawQDQGaBi0olV", "JB0gaQdIG5S4MS86P+AgcDrlMal50e8BA4FykvOjHgIHAuVBbEvOj/gIHAzlJedGPAQS4AbPAAGaBiVIn1", "8BjwHOAABPE4HKZNLzo94CCQJwJY2bkAQSBcOw0KAQBjXtp1",
  "ZBuQOUuDEvOj/gILAqS9wMYAqi5SXnRjwEFgXKgtiXnR/wEFgVPBCAFUayw0KAQBi1In1", "KAoHPXBiVHR/wEGgdS4CEAVxc9jUqOj3gINAuelR0Y8BBoHWchjUxOr3gINA2WBgAQBiYolV", "Cco0bBbPnABWYzUAAFZnSMmwWz5wAVnXPXBiVHR/wEHgUuAhAFSFz2NSo6PeAg8C56VHRjwEHgXPgtiVHR/wEHgSWc9Kjox4CCfADZ4AAQBh3olV", "NnAAAnwxngAAnwuUuDEvOj/gIRApXBjnoAhEC564MSo6P+AhECuDDgAhEC5SYHRjwEIgUwQgCEQNh4AAQBhZMoU",
  "0RXKY1Lzo94CEwKWNc5AEJgXPY1Kjo94CEwLGmABCYFyoLYlp0f8BCYFMFsa9AEJgbAQBg4rmz", "DXKXBiXnR/wEKgUrgxz0AQqBc9cGJUdH/AQqBXBhwAQqBcpMDox4CFQKYIQBCoHgQBg4soS", "1ymNS86PeAhcCljXOQBC4Fz2NSo6PeAhcCxpgAQuBcqC2JadH/AQuBTBbGvQBC4EQBg1kmx", "BrlJedGPAQyBS5CAIZAuelR0Y8BDIHIU4DgOzAJc8AEQBg1mmQ",
  "BQwB0MAcOAbDAGHAbCWSc5AENgZ4DlBDkB0FABj3IpV", "BsMBg4Bz4BuUxqXnR7wEOgXKS86MeAh0CMHE8BzlJedGPAQVoARDkB0FABjZon0", "BsYGFAdEBuUxqXnR7wEPgXKS86MeAh8CYETlJedGPAQV4ATkB0FABi0onz", "aHAcUBpY1zkAQBARgh0FABh0nnS",
  "DgaA1PIQAlLlMal50e8BAMBcpLzox4CAYCYTBygc5SXnRjwEFmAFwHClABiaIn1", "3gaA1PIQAki5TGpedHvAQFAXKS86MeAgKAmEwc5SXnRjwEFqAFwHClABiUon0", "2waCWgDc9jUqOj3gIDgLnpUdGPAQHARgnClABh3IlT", "EYDmpL3OMASISMA1PIQAkQqeIQAnLlMal50e8BAkBcpLzox4CBICYUmpL3XGAJzOUl50Y8BBcgB8OQE0FABjVIn1",
  "EYDmlyhAEmEjAPQAAJMIAACaLnsalR0e8BAsBc9Kjox4CBYCYUml1QgCaM56VHRjwEF2AHw7A0FABi3olV", "NmpL3OMASoZpcoQBKhVMQgBPE7A0FABiXMp0", "igN4IWAOkDYJA2IWAPihx/A0FABi5oqV", "DVglYA2AAACiKWTc5AEEQGVgDVMQgBNhvPA0FABiaOp1",
  "a4S4B5qlk3OQBBMBlwDVMQgBOhvA0FABh5Op0", "acCniEAJ8KWNc5AEFQEYOW0FABhUnnT", "DVPIQAk4LiuUmB0Y8BBcB0FABhWJoS", "CoMgcpLzoMeAlMqAbnsalR0e8BBkBc9Kjox4CDICYSoBznpUdGPAQZIAfA9IFABiZolV"]

private def bank120 : Array String := #[
  "14IRSxrtyAJIwixuYAEkXKY1MTo94CDYCljYuQBBsBVz29IFABj3to0", "CAhQ5SXnQY8BLGkDc9jUqOj3gIOgLnpUdGPAQdATCkDnPSo6MeAgzQA6WmxIFABjZolV", "Hg0AAAojCKWNduQBIhYhFjcwAJELlMamJ0e8BB8BSxsXIAg+A2iuexIFABj6No1", "bIawiljXbkASYchFjcwAJMLlMamJ0e8BCEBSxsXIAhCAyuexIFABjZNo0",
  "DVBykvOgx4CVDNAbnsalR0e8BCMBc9Kjox4CEYCYTQHOelR0Y8BBpgBexIFABiZIlT", "DUuEIAlw8rlJgdGPAQlAUwQgCEoDIFABhXsoS", "OAw4DhwDhFTGv7QAlKnkIASlz2NSo6PeAhOAuelR0Y8BCcBGCUfT2CQ4aBkUolV", "UDFA4oDhFjcwAJIgAASR1ymNS86PeAhSAuUl50Y8BCkBMJykvOjHgINkAKj6dQA4aBj1In1",
  "GKAMUDUl7gYwBWUsa5yAIVgKXIQBCsBGBLgIQBWZQVdTqAFABkUnnV", "ZQD0oOEWNzAAk4IAAEnBU8EIAVRY0wAIWgIAAQtARgVlBXTqAFABj3Hk1", "DYRY3MACTDCKWNduQBKQYRUxr+0AJMMIsbmABKQXKY1MTo94CF4CljYuQBC8BhXTqAFABjZto0", "FIAACkypgAAUmEWNzAAlQwiljXbkASsGEVMa/tACVDCLG5gASsFymNTE6PeAhiApY2LkAQxAazTqAFABi5to1",
  "1UAACXClwhAEtBU8hACXCAABLQXKTA6MeAhmApghAEMwGfTqAFABi5MoU", "bCLG5gASEGEUsa7cgCXgwipjX9oASEGEWNzAAl4LlMamJ0e8BDUBSxsXIAhqAzqAFABh5Noz", "BpipcIQBIIEIVykwOjHgIbgKYIQBDcBlABg2KoS", "BGgHGgH2BqB4GoOUmR0Y8BDkBTJCAIcgN4ApqwaBi2JpV",
  "DZ0AzoDnQDkEsg5yAIdgLlJgdGPAQ7AVJAaBh3MoU", "FEowm57GpUdH+8BSYSc9KjoXHgKTKcIuexqVHR/vAUlz0qOgMeApLlMal50e8BD0BcpLzox4CHoCMEIAJAaBh1In1", "BsowmxvmABRGElAACiMpwixvmABRFVLGucgCH4ClyEAQ/ARgpAaBhUnnU", "MwHDQBw0AZsByChQ5SZHRjwEAIBTJCAIAQDKAFCAaBiWLpV",
  "14NB4HKY1Lzo94CAMAuUl50Y8BAGARglCAaBh3In0", "EowmpLGvd/sAUmElJe5cYApMpwipLGvd/sAUlSXuDGAKS5TGpedHvAQCgFykvOjHgIBQCMEIACAaBh3In1", "NlGE2N8wAKIwkoAAURlOEWN8wAKIquexqVHR7wEA4Bc9Kjox4CAcAjBCAaBhUolU", "Bg8A8AAAApLlMal50e8BASAXKS86MeAgJAIAABRhnIY1MTv94CAkAuLAgAaBiYon1",
  "R4BswHHgG4UjNuYAElB1wcpjUzOj3gICwCljZuQBAWAYwAgAaBh6Np1", "GyQG2ByQHQkHQ5TGpmdHvAQGgFLGzcgCA0AwgAaBhWqp0", "IzoAAKTCcosb5gAUkAAApMpwixvmABSQAAChC5TGpedHvAQHgFykvOjHgIDwCYAAAFBBnKS86MeAg/wA6Bg6In1", "2M6AACiMJyixvmABRFVlcpjUvOj3gIEQC5SXnRjwECIBMDFnKS86MeAhAQA6Bg4In0",
  "HgeCLANz2QSo6PeAgTAMWAaYIQBAmAfCw04ABiWKoV", "DQgCA4HKZJLzo94CBUAnAmSEAQKgGw04ABh3spU", "SEhHAeUQAAKS5TKJedHvAQLgGOA0qo86Ax4CmMoA04ABh5PqV", "Brgq4KS9wYwBQhcpjUvOj3gIGQCMCnhCAFCG04ABhVIn0"]

private def bank121 : Array String := #[
  "OA4AAACkpcCEAUYXPY1Kjo94CBsAuelR0Y8BA2AQAACjDOQmB1Y8BA2AZPLYxDLSABk4IlV", "DhrgpL3BjAFKFymNS86PeAgdALlJedGPAQOgEYAAACiKnhCAFKGcpLzox4CENADIpYxDLSABkaIn1", "DaKFJe4MYApwuUxqXnR7wED4BcpLzox4CB8AmGqnhCAFOGcpLzox4CEPACpYxDLSABj5In0", "CUYTUxr/tACkwkp6wgBSZThFTGv+0AKSp4QgBSVJe4MYAoILlMal50e8BBCAXKS86MeAghAJgp4QgBQQZykvOjHgIREAPlLGIfrSABk1In1",
  "BsowmxvmABRGElAACiMpwixvmABRFVLgQgChguexqVHR7wEEYBc9Kjox4CCMAmBiznpUdGPAQiYAVLGIfrSABkXolU", "DXKY1Lzo94CCUApY1zkAQSgEAACTwLnsalR0e8BBKAWNMACCUAjAMDGmABC0BMLGIfrSABj4rmz", "DXKS86MeAgnAKXIQBBOAYhXPSo6MeAgnAIAAQTgEYBgAACF4CYGIfrSABjYLmS", "1ymNS86PeAgpAKWNc5AEFIBc9jUqOj3gIKQCxpgAQUgEwMGNMACGICwfrSABiWLmx",
  "BrlJedGPAQVgFLkIAgrALnpUdGPAQVgFWBTAwzBWLSABhWrmQ", "WDBB0BnQG57IJUdHvAQWgGh0EqOjHgITCCxwWABiZqoV", "1iwoOgNLJOcgCC8AkSchAEEZyxwWABiXMpU", "DWCDoDc9kEqOj3gIMQDQ6CVHRjwEMaxwWABh2KoT",
  "G+CWNc5AEGYBS5CAIMwCMAAAQIZwWABhVHnS", "5gOUAoGgcpjUvOj3gINQCFoAbnsalR0e8BBqAWNMACDUAjA564NSo6P+Ag1AJhJpI8WABi4Lm1", "NagMwhFSXu8YAki57IJUdHvAQbgFwdBKjox4CFDpI8WABiWqoU", "LAxKAACWMYTk56VHR+PAUmMJyc9jUqOj/eApLJGABByAaJIABDhpNJAWABiYJpV",
  "NYhFSXu8YAkQqsaBgAURc9kEqOj3gIOwDQ6CVHRjwEBBtJAWABh5KoU", "DVCEVJe7xgCTCljXOQBB6AUuQgCD0AjAAAEDBpAWABhVHnT", "DaVQAACCgsaYAEH4BAACD8AjBWABg3nky", "CwWDhQNAY0BpZFzkAQggGE3PTE6PHgJTFyEAQcGcCOH2gABjXuo1",
  "BogwoBoBueySVHR7wEIYBx0kqOjHgISDIQACSMJL2gABiWKpU", "PmAOzAOzAMMgDc9jUqOj3gIRQCxpgAQigEYEro1z0AQigEwUdBJaAABjaLm1", "HmAbMB6zAaWUc5AEI4BhRQAAojNz00Ohx4CRDRyEAQ0EdBJaAABi3NqV", "mAsAsDWNAYAFZSyjnIAhJAMKKAAFMZfBJaAABi4uqV",
  "BYHBpwKpZRzkAQlgGFFAAChDNz00Ohx4CVDRyEAQCBvBJaAABiXMqV", "bCSgABRhZUsa5yAITQClyEAQmgEYAAAJcMlyEAQnoARJaAABh4nnU", "DeOGNMACE8AgABCeARgpaAABhXnkz", "4FCNITl8AAKiCGgGGgG57IJUdHvAQogGcJJU550fHgJy6CVHRjwEDgYySp8PDAE5rGO4AABiaKoV",
  "BpwThJKnPOj48BNEAAIJAsaYAEKYBAACFMAjBGO4AABh3nk0", "DdUsa5yAIVQClyEAQqgEYAAAJOCAAEFgZLkIAhRQAu4AABhZHnT", "4OEhIGFDImABCuAZSwx1gABi3po1", "FgFgGEJUAAJo6xoDAArLnsglR0e8BCyAaQmlTnnR8eAmwygoABKwZT1mGAABi5KoV"]

private def bank122 : Array String := #[
  "4Dg1iEqAAE8VXPZBKjo94CFsA0hNKnPOj48BOhdBKjox4CEQMoKAAS0GUsdevCYABkWKoV", "CkppU550fHgJ8O0hNKnPOj48BPhAACEwLGmABC6AQAAhdAIwSljpPCYABj3nk1", "DQAAE2EAABMQYSoAATYUsa5yAIXwClyEAQvgEYAAAJBAgABCoGS5CAIU8ANjpPCYABjZnnU", "2lMVLGucgCGEApchAEMIBMAAAJDAgABC4GS5CAIVEALpPCYABi4HnT",
  "Nc9Kjox4CGQJQrnsalR0e8BDGAXPSo6MeAhjAIwTnpUdGPAQqYAZPCYABiYIlS", "a5TGpedHvAQygFykvOjHgIZQCMDnpUdGPAQ2BvCYABh0onx", "GuelR0Y8BDoFz2NSo6PeAhnALnpUdGPAQzgEwnPSo6MeAhVwAiYABhXIlQ", "DgOBz0qOjHgIfAqS92MAQlz2NSo6PeAhpALnpUdGPAQ0gEYFPhACE0UocrHAISoOjnE8YABkYolV",
  "Brg4JchAEEXKY1Lzo94CGsAuUl50Y8BDWARgc9Kjox4CAICAAEEZykvOjHgIVsALmjnE8YABj6In1", "BtFCXIQBDFymNS86PeAhtALlJedGPAQ2gEwc9Kjox4CAYCAAEMZykvOjHgIV0AOjnE8YABjZon0", "IzU+oQApMJyipL3fjAFJU8IQApMpwipL3fjAFJS5CAIELlMal50e8BDeAXKS86MeAhvAJg56VHRjwEBQEAAIELlJedGPAQr4AdaOk8YABjUGn1", "GxnQAAURhOUUu9CAKIquelR0Y8BAcBUl7sYAgwuexqVHR7wEOIBc9Kjox4CHEAmCnwgBBhnPSo6MeAhYQA6Ok8YABi4IlU",
  "alyEAQoUsa5yAIcwClyEAQ5gEYFJe7GAIUIAAQJAZLkIAhYwAuk8YABiYnnT", "NAACHCAAECwFjTAAh1AIAAQ6gEYFPhACHDAABCygBk8YABh4Hky", "1LkIAgIKWNc5AEO4BS5CAIdwCYKS92MAQEEAAIGgKXIQBCzgB8YABhTmnR", "DTFPBWNMACHkA+QKYVpAKYABg1Hkw",
  "2YJgGAAAdbQAnRgE0iACAVEkP", "BswTAMFvAKAE0mACAUkju", "BswGFhYHXgE0qACAWGlt", "bYMcHXgE0uACATmls",
  "3w4OjAJpkAEAJpkAEAQkEACASjjL", "GnRgE02ACATkkK", "G06AKAUEjp", "lgA64DZgJYDzAzAzAGCg6HHCgurPCclosPcxBMXJlV",
  "cBwfwHwBwBYBYGqGp5zU/IuE4l0TD/3Jr2onV", "GAGVAYmAGDAYmAcYEYDwUHQ44UFz/CclosPcxBL2rnV", "2AWBYFgLBcFwaqwoannNT9uE4l0TD/3JrWqnV", "bOAmB2B2AWBsEannNT9uE4l0TD/3Jq5vpU",
  "pAAAUmNKAACk1AsHwfAcHhWHnNT9uE4l0TD/3JqZvpV", "Bqs4CYHYHYBYGwUnnNT9uE4l0TD/3JqYsoU", "BtQLB8HwHB4XnNT9uE4l0TD/3Jp4vpT", "NFgFwBYA4JgsOFBc3CclosPcxBJWHny"]

private def bank123 : Array String := #[
  "boLB8HwHB4K4IABh2GoR", "BosAuALAHBMFgIABg3nmQ", "FYCwXmAHMGsD4AwGAoDijB8GWABj3nmV", "BsOAcGAewbAMCjB8GWABjWpl0",
  "DYOAODAPMAYEgMDB8GWABi3JlT", "BYDDgOwYlA5gEAJysCg4aMHx4ABi6Op1", "DRYDDgOwYmAQAmisCg4aMHx4ABi3Kp0", "DQ4DmCsCoNegMHx4ABiXtnT",
  "DWKOYOhNGLDHx4ABh4Poy", "BvDFhoMeF4ABg3moR", "uDgDg4A6cA+Lg2DCwxp/AOABi5LqV", "BoGAdLAHSwBycpZsAIoxgMaewBuABi3KpU",
  "GA7pwDpwDNwDlNrlLxsAKTMGRhSwBuABi1pp1", "DQYDpwDpwDNwDVmDJSwBuABiVJpU", "NNwDNwDzAnAGCwBuABh2plz", "afAZ8B5gXAMBuABhXJlS",
  "nTAAAVobCnAOnAPMA6A4GCx/AOABiWpl1", "GlgF4Bl4B5gAAASRuDoBgUDCx/AOABiZJlU", "LALAAAAKSXgGXgHmBcAwGCljgBgYBi1plV", "BYWBoBoGYB0BowKWOAOABiWpl1",
  "DSwCwJwJywABFwdWuksbACTDYWOAOABh5upU", "04DgqA8BrpLGwAlQ8OAOABhXKpT", "G1BUAAAI2CWByuABg2onS", "DAMLAPMAoFA0AYDBVn+CCgOBj4KqV",
  "3MDMBaAGCs8QCgOBi0mlU", "uXAOXANcBIIwOwUlbpyxOAKTwqzxAaABi5Op1", "NsrAMrANcAoLBXizxAaABiVplU", "XZeAZeAeYA4AwGClggEgYBi1plV",
  "XfBkBmQHsBQaYMKWCAaABiUmlV", "BpeAZeAc4E5YAAikDsAYGrwWCAaABh5upU", "BpkBmQHUDh4DBICAaABhXGpT", "BtQVAAACLQMYDwaABg2rnS"]

private def bank124 : Array String := #[
  "uOA44DBwDsHDvDBjzUaMDzjABjZrqV", "bYA4Bg4BlwHMQACSMwNBaMDzjABi1pp0", "NLgMuA8wLQBgMDzjABiWplz", "UqAHSoAcwawPgbAsAwGAoEhkhJx4YBj3nmV",
  "bmBmAVgHcEYHQRkhJx4YBjXqoU", "2DYC4DLgOFDAACk6EwZaMMBx4YBjVIqV", "boaEImAAFEVcwDgGAwMMBx4YBi1plU", "JgmCcCggAEhBoAIAUlcCvxhgODABjYrqV",
  "CwsNqCggAEjBmCgAgBRFoLxhgODABi4LqV", "NqCoMwAAAJKDaBqMBhgODABiWpl0", "bMEwAAAiGA1gAAAScERQAAJJAmBgODABh5NnT", "G2FgAACIoDcEirCsODABhWqnS",
  "DRwXwWBYLBwAACC4DODABhYMnx", "Bog4OHFDILODABhXMnw", "DYg8Ig4MGDABgzkmP", "2YGDABg1omu",
  "agGoCygtxAA6XQADpWBRyQt7xoBj2rnV", "DYDYAwGFwa4gAciwYKOSFvBoBjWqnV", "G3BWAMAMADALB2BOSFvBoBi5wpU", "boXAYBgBgOHwSFvBoBiYGpT",
  "buB8C4C4EwWFvBoBh3soS", "BuQVgCgCgPIAHUIIFvBoBh4Nnx", "BsAbASQABGYYCGA2CMKS8ABGZxQQVktvBoBlaQpV", "aeAeBJAAEUYwIwPBsBQQVktvBoBk4GpU",
  "bGAAEcYufwACOMUAARx/A/ALAOAQVktvBoBkYMoz", "OwJgk1zgAIkMWucABEhc9gAESF0AA5QXKXYAOUFxQQfLZSRoBlWonV", "VAGoasArAZgDAkGMDkrOAHOCYOKCD5ZD7xoBl3Jl1", "DYCwDAMAAAI0O3A8gAdILngwACqJg4oIPlt7xoBlWqn1",
  "BsBYBgGBz2AAR4bg1SwBgBWXEADrB1MHFBB8tvBoBk3tnV", "BtwXBJAAERBjLAABNhDADAcPglBB8tvBoBkYwpU", "G3BcEUAARMGlDADAcPghB8tvBoBj5Qoz", "DQAARUFz2AARUH4FwFwJgsB8tvBoBjYsoS"]

private def bank125 : Array String := #[
  "a4oQNA0FhxoBg3MoR", "GwgQgFgFgfBoBgzkmQ", "WAyUAyeAMngDtSzABxwOwDA9KjgBxwJg54RxCQiwBkXplV", "EwGTAewWFYGvIAHJAsGDnhHsAiwBj6Nn1",
  "GlgZYH4cXA8gAcsDjHhHsAiwBjWqn0", "DSoDKgOcCYHEADmgXQADmgRHsAiwBi2rnT", "NAcD2AJAMJANSzABzwPgYGDDmyEfQCwBj5JlV", "GzgTgOmMAAmiYTgAHRA2yEfQCwBjZLp0",
  "FJjJgAApNQVA6YwACeNgxOAAdMDSEfQCwBi6Lp1", "Gq1BUDpjAAJkNgxOAAdUDSEfQCwBi4rp0", "G5gOeMAAmwsoAA64FUAYEEfQCwBiWJlz", "NuC4NgWBMBYDCfQCwBh4soS",
  "DdDQ8HBYHBiwBg2GoR", "NfAfAcBgkWwBg1nmQ", "DhwKAtAOg8ByVHADvgXEADvgcYMKaPCAOBjYNnV", "NWBcBcBiSVHADgQGSVBwBBGSljgBBHhTQCAOBiXqpU",
  "arAKwAAA4MBAACGK0yUPAEMbDQCAOBh3plz", "FYBWAXJKoHAE5W58kqmcATmSVHADhQGSVBwBAhkpY4AQIbDVFPAAOBi6KpV", "NVgFYAAABNFzxgAE0QABw4CAAEGFaZKHgCDDYGFPAAOBiZpl1", "DVwFwFySqBwBPFbnySqZwBPGSVHADiQGSVBwBChkpY4AQoeFPAAOBh5qpU",
  "Bq4C4BKAAOLAQAAhwrTJQ8AQ4ePAAOBhXJlz", "2KVBwBAQYJUHAEBBelRwA40BclRwA40BUsMAICDOBg0mlS", "LBMAMEwA3BMDsAwH0kcAOPATD0EcDTgYBjaPpV", "DbBYAwWAOhYPgYDDEcDTgYBi3kpU",
  "DSsAysA4wHKXYAOTATgcDTgYBiWqnT", "BmAVgGVgHcFJyAAJzGBOAAcqAzEACEgyiygDgYBi6Lp1", "N2AuAy4D0JgnAAOXAZiABCwaygDgYBiWrp0", "3oMwMwNQAAhoIwGCgDgYBh1Jlz",
  "aiBogYhcDyABzYCjDgYBhWrny", "EAYDJwDJwDo5gmBABKZqXYAOdAZqWOAEAgZQJ4NWABi3Kp1", "NsnAMnAOjmBz5LMwAkjKAAc+AyEACAwMJ4NWABiXrpU", "BwZwdIFIEYE1LHACBQN5xNAWABi3Kp1"]

private def bank126 : Array String := #[
  "ODODqDYwJgQASIZqXYAOjAa1ie9ay2ABk4Kp1", "ChqHCIwAArOqzBMCACTDNS7AB0oDNSxwAgkDOCe9ay2ABkXqp1", "BuYGYBKAAOnAQAAgsCAABKhGBSwMAJWCYCe9ay2ABj5Jl0", "G5gZgKWYAOpAVLDACDQIAAEuEYAAAJaCYe9ay2ABjXJlT",
  "BuwbAAAOrAQAAg8CIpgpYGAEvBY9ay2ABi3ply", "I0A8BwDBwDdNSzMAJTME4AB1oDMQAIRAxh269a2gYBk4rp1", "BtwXA6RgAEkYwJKXYAOvAZ269a2gYBkYqpU", "CU1LwMAKTKcIqX4YAUnQ0HTUszACWMwTgAHYgMxAAhUDKa9a2gYBj6Lp1",
  "1XQ0HSMAAkQzBJS7AB2YDJSxwAhcDKa9a2gYBj4KpU", "zAzAc9SzMAJMKlgYASYQAB2oCAAEMgQAACkjApYGAEkgTAxTXrWEABj5pl1", "BuYGYDnmAASoQAAJUKlmADtwFSwwAhsCqMAAAElgTBTXrWEABjZJlU", "G7BsDnqWZgBLhUsDACXCAAO5AQAAh0CYKWBgBJoFjXrWEABi1Jlz",
  "3YNgc8wACQgiKpZgA7sBUsMAIfAmDwrHrWEABiVplS", "a+A+A4AABAEBUsMAIAgIwGAAAQZAbWEABh4HmR", "bEEQUBgpgw2C2EABhVHmQ", "NmAAAcBAKlmADgIBYYEABg3Imv",
  "BtgDAuYAVImu", "FgsBYFg2BcFwTEgh+M1thGSBRmVom1", "HDgcHDwaGhbmSCH4zW2USBRl1Im1", "G1B2B2AmAmBCH4zW2USBRlYvpU",
  "Buh2B2AmAmBH4zW2USBRk4uoT", "EGAYWAdgoLABwBgcAZQOBkh2MG22USBRmZJp1", "aLAdgoLABwBgcAZQOEh2MG22USBRl4Jo0", "sBiwGAAAnjYKCwaBQOCknjBttjCSBRmYLo1",
  "LCwAAAKIrBcEpYAwArOsMKSeMG22USBRl4Im1", "BoAACbDr2B2AmAmBSeMG22USBRlZvpU", "UQAAToQAAE6GMJyc/8AApPYHYCYCYEJJ4zW2USBRlZvpV", "DZoAAJ8KvYHYCYCYFJ4zW2USBRk4uoU",
  "GiL8HwLAsF4zW2USBRkXtpT", "NWBsBsCYLAzW2USBRj3Hny", "34PgWBYLW2USBRjXNoR", "CoDKgNIPCWDWDYYU0sEOhcUSBRl4Io1"]

private def bank127 : Array String := #[
  "NOCYMwPMDbA8NgHFsOiAABjZtpU", "NULDYPYNDwFsOiAABi2ppT", "bPBvBmBgOiAABh3omy", "IwMcD2AwsHIDcgMw2PLCIKpAABj2op1",
  "DTBNYKYOYPjLCIKpAABjYppU", "GswEYZh8MCIKpAABi3omz", "BFgDRYAwYDrAKBxAMYJGCIOgBABj2plV", "Go4Bo4BwwGGB3AMGoSgZhyBmCIOgBABjUkl0",
  "OBjgewcGDkBqoAYAUlLg0YIg+AABjWqqV", "3sDsCUsAwAoiqwwYIg+AABi3om0", "NOA4M4MYAAAJCDMDKIg+AABiZQoz", "BqgoahmBi2A+AABhYEoy",
  "amAmBsEAXuoR", "CYFCw5gFgMwfCWgAIzYTBmASDABh6QpV", "NmBQsOYBYDMIiAAijYGASDABh3ko0", "G2GwPhgACOIAAI43BMSDABhVomz",
  "BKBKAWAWB8ERAARIVHBZoABiXko1", "BKBKAkCwFBEQAEWHVJCRoABiXro1", "mCYFCMnwPAAFZjJ8FLPGAFZMHwloACNDYRk+B4AAqioYBoABh4MpV", "bYbA+GAAI8IAAI8NwQAACZCpYDACZCwwYBoABhZom0",
  "bx4PhgACIggAAiIOhMuZoABg1Imz", "GvhgACJgpgJgbBsFoABg3uoS", "BqipgJgbBsFoABg4Onx", "oGKBp3cFgnQYUMOAoCQBh6Jl1",
  "BooGKBp3cFhQYUMOAoCQBh2pl0", "C4HCwWgNw4vD8PMcOywJoABjXom1", "DbgmBcBcAoFgrLLHgABiYMpV", "NTnDAAEWFMqAyoDMNBYE7LHgABh5Qp0",
  "uCVMAACktgTAuAuAqgBgBQhWBwt04HgABiZsqV", "3QlTAAAoi8Fg0DQKoAYAUYXCi04HgABh5MqV", "DZTwAAKY6vA4XApYBgBShpY7EIBzoC4HgABhTlmU", "aAACJgpgJgbBsD4YAAiGA3gABg5OoT"]

private def bank128 : Array String := #[
  "DMDmDzA5g3C4Ng0I7EIB0IC4IYdh0tuCZ4BmzlmV", "SBkgdhOAAEXBoo6MwmCAAmjYOCGeHS24p4Bl3kp1", "BOUaPh+AAKzGagAArM6Rk+H4AArOxk+HgACeIAACeOhK5jghh2HS24p4BmVIm1", "GgAAjYMZPh4AAmQpgJgbBsD4YAAiWAwhh2HS24p4Bl5OoU",
  "GgAAjoLKmAmBsGwAAAiaAxh2HS24p4BlYunz", "GgAAj4KwLB4eD4YAAieAx2HS24p4Bk3NoS", "DQhVgWDw8EQWHS24p4Bj3Nnx", "b4XwfAMBhi24p4Bi3nnQ",
  "BohBAEBgwp4BhTknP", "QehAOzAXPQgHZgJYBYBwWDH0AB86r1ABiSknw", "CMDxjsGBwNjDAcGKRXLAPABi5nqV", "BscB3gV4H4BYBwK5rQPABi4up0",
  "MsAOMDMOw2DYHCU2Hi7lCApNJprQPABi2spV", "Bphq4AawK3BigHBnBprQPABiYtp0", "BtYEwVgHBnBrQPABh3Noz", "0sCLAXAmDQPABhWnmS",
  "TlTgAAVoYwOgsCLAXAmBRfAPABiWnmV", "GhgVgTAAABJEaA6wHDcFBRfAPABiZNo0", "QECwIsDcCYFLDJEDQIBj2nmV", "GAYAAACiNwWAAAEiG4KOjVLPAPABiWso1",
  "N1LApQAASYSwFwJgsLPAPABh5upU", "04KUAAEqE4GgsOPAPABhYupT", "BvLMB3uoQD9BmAsD4PABgzknS", "8DWA7gcC+ANw4cDEAzBgyxSQeABi0mlV",
  "DdsA7QJg7A7AGCxSQeABiWso0", "BcD4FgsFBYK4DSDMs0EEgFBjYnqV", "BmAYVgDAAAAURrAODODTLPAeABiaNo1", "N2Bi4DDW4FDULPAeABh2oo0",
  "0UDpwDMFgWBwvAeABhXIpT", "bMFMFwDAYeABg2HnS", "B6AYYG4ccBmwGnAbGxlwdhmPCaAABiZsqV", "DTMA44DMFgWBw5iAASRvCaAABh2sp0"]

private def bank129 : Array String := #[
  "BswUwOGMAjgFABh2nmT", "UYB0YBzAYMYcB+CgYUSGSHhaQBjYGqV", "GiwGLAYOAaYCwNBGSHhaQBi3qoU", "PDUD1AzDJgOwYAAAKS4OERoyQBaQBi3roV",
  "NrArAVsFQBgQyQBaQBiWJlU", "mDmDmCL6UIB+wMwFgfBIRihgFABjYkqV", "H4Bn4BtA4eBhmEhthihgFABi4wqV", "a4OFoAwJgJgSBihgFABiWso0",
  "KCgYUIAAKSsCwUAEAKENBAAJODCGSAFABiYMqV", "NVmCAAAlIMwMowGSAFABh2nmU", "aoswQAAErBmC4BgMAAAJJAyAFABhZHnT", "NsLRbDQMGFhVABg4nnS",
  "DZgpg0GFABg2Imx", "DsA7ALwBYEyLjgARmIgAIyWAo4IkoBABjWoo1", "aBmgfwXAYEZHcGsiUACKKjlgoBABi2qo1", "BsYA4HcA4HMGwDBGDlgoBABiZwpU",
  "GzAUHoWHgYTFgoBABh4MpT", "DwF4BeALAmRccACLDEQAEWEsCxgjwBABi2oo1", "DwiCIIwHgTATAZEoAEaGxmhgBABi2qo1", "BISFwGBGR3BqrIlAAjw2MEABABiaNo1",
  "10AAABMhOA4HQBgQwMEABABh3pl0", "BrYBhMBgytgLAsFJ8KEA9sBEABABhZPoT", "14GLBh4HBwiBABg3roS", "BN8KEA98Bk+FCAe+AxfChAPfAXwIQD3wFj4UIB74CMEwOB3woQD3wEQYEeAxi3koT",
  "EaAaKAaKAYAAEkTgmBwsMpQsWABjXJlV", "hQD0AACWLHAUACsnBMDgtMYUmqvQEbBsMpzTgABjYplV", "CMjAABWdVAAAkQscBQAKonBMFgKRlKDgABjaJlV", "2MjAABVFXUAACTCoWFHFhlKDgABi2JlV",
  "1cJTQ4AlQyXCM8OAJUNhYLB8BlKDgABiYGp0", "oD2ANAMNAMAACXCOB8GFDFhqKDgABi3JlV", "NhgOGA8gFgNk3HAAiUCUCpqKDgABiYOp0", "mCYAAACk6DHAoAFJ6DwMAAACmOSKDgABh6Qp1"]

private def bank130 : Array String := #[
  "BswTArodB4GBLkmjM1IABjYMp0", "a6A6AmB4JgODgoujM1IABi3roT", "wLhKaHAEpBkuEZ4cASkGsLBYPgsZWjUtIABkYGp1", "LCwYz0M/BQY2i0mjUtIABj6Qp1",
  "GugOgKFQKAwMGEmjUtIABjXpl0", "BkBmQGIXAYCHcEgEAJeCjJFAAjMCpJo1sKAYBkWspV", "BmBmBGRgAArOtAAABIIFoBgMFJNGIKAYBj1plV", "dAdAAAAToVCoFDRgQwUk0YhIABjXpl1",
  "DWwGwDCYDAAABPhJVgWCAAATGBk0YhIABi5voU", "14HgYsGBFcHCKF0YhIABiXqoT", "GzBMcUACPQIAAI9AzAkKwwYhIABh4omy", "G2ExxQAI/A/C2GZIABg1Imx",
  "BrhcDhTH0AB4kAhwLIABg1lnw", "JPhQgHiwDF8KEA8WASwCwIBABCVgO+FCAeLAKiQABhXkoS", "BYTYBsWGhnAfhPAdcBsUaU00oEABjYGpV", "N3AuCYJgrg3AYU00oEABi3Im0",
  "6DQsLCAAAKSxwKABSdDoMxTTTgABiaIm1", "Deg0LCwldDoMxTTTgABiWIm0", "zAzAmAAAIULg4agDBBKw4AhQmCilgoBABi4Jl1", "MwMwJgAAAKIqWGAEOHbAYDBRSwsWABi3JlV",
  "GwbBYAAAFMVLDACAg6rwYMMKKWDgABiWJlV", "N+AwmAwJYhABAwVgWChHAACQgqWDgABh5vo0", "NCBiwYiEAEFBcHChHAACRg2DgABhXqoz", "bMCwVAsEAgAg4LQNAorgABg3roS",
  "BCkg4AhIMJyDgCEg1hYQXIOAISDICACUrB8BtAAIBh4GpU", "oDsM2DYIRnhABJEwMJThHwAApLDih6EAABi4up1", "BtQLAsEgIAJYlAUCqh6EAABiYOpU", "Epwj4AAUmwlOEWO9QAKTsGwQjPCACRCYGEpwj4AAUxYUEEAABh6Rp1",
  "DVbDYNgkBABJhMDAlYUEEAABh4MpU", "aYTAYQjgABKhhFS8MAJUMQgAgMCsCwUI4AASCBEEAABhYPoz", "BphMBhyqWBgBLhgEAECgVgWCGFEAABg4voS", "CUsWDEI4AASEGEVLwwAkIMQgAgcC4OFCOAAEigZAwAABhZvo1"]

private def bank131 : Array String := #[
  "GgAASRMJgMAAAJGCpYGAEjBgEAEEgVgWCAAAkcCoIPtVui4lMtnh9Rp5PoU", "GgAASxYsGIRwAAkoMIqXhgBJQYhABBYFwcIRwAAkkCIPtVui4lMtnh9RpXmoz", "GkrFgw4sAgAg0C4OEsKeKpVHkrKwcHqBI3qoS", "a4XA4AABB4FSwwAg8DTH0AB7cAgABBqAapVHkrKwcHqBH4Fnx",
  "BtGhRELTH0AB7kAtwLVHkrKwcHqBG1Fnw", "1jqAA92AZ2BWGAABxWAIASHwAnkrKwcHqBFxhiv", "2YJgsOC0BVMtnh9RkWEju", "G2Ggtnh9RjTEkN",
  "bYWHBHh9RiSkjs", "G8WHh9RiVGkr", "DSB9Rhzmkq", "aKwCgCI3gAR9Rh0DjJ",
  "FDADUMANjgwDjAzgxgRgNRzxYEABi2kpV", "0BgD7AYyMAw5zxYEABiZsn0", "0DAP4MSYLxYEABh2Hnz", "asFYEABhXLmy",
  "HGANRgDz8IYDuYNQzBcDbA7HPGgABiXsp1", "NUYA8+IYDuYNQzBMDLA3PGgABh2rpU", "awwB+DXrYlRfAEsbmBwvGgABhWKnz", "G8WSzA4WgABg1pmy",
  "WAxsebCgcGMGOeUDQ4DhjXkqV", "KgJYAyWANWA2YJgsHPGAHgBiVpm1", "1NNQ+MmDwvGAHgBh2sn0", "3j4wAAJELgTAbBGAHgBhWLnT",
  "GE01Dxr1sSoXwBOZgcIwEAEABh5sn1", "2YM83DjAWCEEAEABh3Lm0", "NTTxr1sSoXwBPGYHCEAEABhYMnz", "EDgBwOAGAABIQYwFgpNKBoABiWLnV",
  "EwZ5uHoAACaIAACbDGAsFJowAABh5rm1", "awmnRtetiVC+AJ4tetiVC+AJ0MwOFowAABhWsn0", "DU06Ml5ZgcIwAABg3rmz", "arAcisf4HwDAMBgAYooS"]

private def bank132 : Array String := #[
  "DVwPMEAIDAwYkADhhXIoR", "GgQEIEIEwGBgYABLQLhgzkkQ", "MAfhCwBwsAcwZjheKBGkuABjWJn1", "aEwBhMAcYCwKBGkuABi3Lm0",
  "YB+A2AY2AcwNetiVBfAFJzcLxQIcOABi2Kn1", "DeAsAwsA5gzVcJQIcOABiVpm0", "NsLCYDAAAIMIATcCIcOABh3EkT", "8BsAxsA5gI06OwcJQIsYABiaLm1",
  "DfAbAMbAOYCNOwcJQIsYABiVpm0", "NsLBQmAwMAAAgIIAT0CIsYABh3kkT", "BR0aIGiBzBwgAACc+EooEeHgBi2sn1", "UNQ0QOYMa9bEqBfAFZAAATRcJRQI0EABi4sn1",
  "JYBpYBkMTA162JUC+AKy162JUC+AKogAAJ4uEooWzwABi2sn1", "Cjo4yMAAFZ2YFdWvWxKhfAEyFwlFAjwABiXrm1", "bYWAAACbCAAAmILXrYlQvgCbDMBgYGAAAQsEAJHAVAjwABh5kkU", "DeOKUxbBhhgAAIaCAEkgIjwABhWkkT",
  "b+A+A+B4fAMAwGEAEAh4IjwABhYnoS", "DQQIgiAQCAwMIAIBAIHwABgzmoR", "aICAQTAYGBgMKASkjw", "RQBxgZhqHWFgYGDCgwhGSaywBRlUEp1",
  "DeSAPJANQmAYDCgwhGSaywBRk2ooU", "GqHoWAwGBhkgGAEqgIhGSaywBRkYEkT", "b4SHwYGDDDGdGASuAmSaywBRjYkjy", "xsbBhcEItetiVd8ASmEWvWxKjo7+AlPGaAZqywBRjZvo1",
  "GmGYDBWAAABJE6ABgJI2DEgZqywBRjZNoU", "BrBhcEItetiVd8ASxhFr1sSo6O/gJY8YZqywBRi5Poz", "awYXAS8YZqywBRi2noS", "FaAdaAfhofBgYMMGwGdGATCAuc0ZPiwBRkZEj1",
  "0oMoPYKgGAwMKkAwAmMBc0ZPiwBRj4EkU", "FgFgNkkABLHYJwRTkZPiwBRlWrpV", "KIvlQABIhmCGA5wRRsZPiwBRlWspV", "GwbAAAAUxMNVuDjHBF0ZPiwBRk2npV"]

private def bank133 : Array String := #[
  "bqAS6gFBYWBgxQ5oyVkCABj2ooU", "XAXAsCgPAhJQAApMJHQoDAUmjYSUhAKS45ow7kCABkWmpV", "BpYBYDYJAASEFU6AAYCiM5ow7kCABj2roU", "CkocAASMGwfKHAAEjBmDU6AAYCmM5owdkCABj2soU",
  "bBsBhCSgABSYSUAAKI3BCSgABQhhI6FAYChDxjjmjPkCABj4NpV", "N2DYDBXW4GU6AAYCjDxjmjPkCABjZNoU", "NMDBwAAAlINgcBwWjPkCABi4snz", "2YLFcLA4DgjPkCABiYLmy",
  "DWKOFBQvkCABh2snx", "G0cKChCABg3rmw", "EUB6QHEgEgdBoGBgxlgVqeVYABj3oo1", "GqDoGhMEwCtTwgABi4KpU",
  "Y+B4Hg48AAACktetiVBfAFJocIQjwgABiaQpV", "1j4HgeDjwVocIQjwgABiYJpU", "BpglAadgwwwwdGASHAIjwgABh3Ejz", "G3Bxx4XgfBR4AMBDYHwgABhUFoS",
  "GggRBEEwGBgYSAASLAIgABg4EkR", "8OwGwGwLDYKQnKPwAQEFYFgpAEAjLigmmAABi6QpV", "DRD4HgeDjw0HBwkAQCKKgmmAABiYGpU", "NPA9A6CYJgiAQCOImmAABh4Joz",
  "ZQGkCewWFhYGBgw4rREEAABjZGqV", "BKA09gsLCwMDDWHDBEEAABi4up1", "BvYDYDYFhsDXrYlQvgCeIAACeKwLBRAIBGhcUEEAABiZwo1", "b8DwPBx4Rk162JVr4AmQxlgAAmQuDhSAIBHhUEEAABh4wpU",
  "b8DwPBx4NetiVC+AJsLK4OFEAgERBEEAABhZQoz", "BvHHheB8FAAAiYJ0AGAiYJ4AMBA8BEAABg4loS", "DSCBDIAgpRTwAYCCICATloR", "3IChQgYjoAYCCYCmCgBLLACARhiw",
  "aMAwRgAXKmP", "XagGKB2oBwgAD5cOYHC80JVu3xsoAJRm5MoV", "BuZgYUbIHCbEqfAD0RgVA0JVu3xsoAJRmXEp0", "bIbIGyBgAB+LUAJVu3xsoAJRl4snT"]

private def bank134 : Array String := #[
  "LJQDTJQDhAAHkKhzA4QyCaAABiaMoV", "NslANMlAOEAAewzA4QyCaAABiWKoU", "GjAMCQRkoAH0PwCaAABhYupT", "C6QAAJyYGFHAHCjEqfAD+EYOgzQqKaAABi3MqV",
  "G0cAdHAGAAHiCYcYAqKaAABiYsnU", "GgGGgGAAAUl8KAA8wWvhwAHmDMEwWCg2DigABi2KoV", "cBhwGAAAURKgMqA4QAB6g7MDhKDYaAABiXMoV", "brcAAACbDcBwdgdgAAAJiDDYaAABh5xpU",
  "BuhS6Ch8HwGLaAABg4wpT", "DVBQ/A+CEWJU+AH2CYaAABg3Ioy", "UbYPctiVP8ASlQUHwAB+gvpBbmsSr/gCU+EIKAHgBh5Ln1", "GrhNzWJU/wBJFcJOaxKn+AJIvg1y2JU/wBJGC26AB/graoAH+DMEwWHgBg1pm0",
  "FHRtg9y2JU/wBLFQUHwAB4QMYCwUgBoABhWrn1", "DSMjfBrlsSp/gCRDRQ1+AAeMDGAsFoABg3rm0", "FHRugoABJhfBrlsSof4ApMIAA8oF7mwWxKh/gCmMYCwWgFgABhWsoV", "2FAOFAMAACVC+DXLYlQ/wBREAAPOBfBrlsSof4AoQzA4VgABg3snU",
  "B8GuWxKn+AJcIAABSQAACmLoCgAFJa/AAPSBAAAKMKwWhoAABhZLm1", "DWwe5bEqf4AkILXhQAFEXNg8eAAoiSvgAD1gWvCgAKUMwOFoAABg5rn0", "lNr8oACkteFAAUlsHuWxKn+AJGC14UABTFzYPHgAKYgAAFGF8AAe0C14UABThmBwcAAABg1kn1", "GyngAAURVfBrlsSp/gCSgktK1+AAe8CIswOEAXLm0",
  "BroKAAScFsHuWxKn+AJOCAABJwXwa5bEqf4Ak4P4HwDAMBgAZIoz", "BroKAASkFsHuWxKn+AJSDIoIAQGBgwAWooy", "BoEBCABAQgTAYGBgAE1wCATkkR", "HwDHwDmAcAcAAAPuBT7AGWjwDhj2InV",
  "arAKwB4D4UAB+QLXw4AD8gZgsLAGWjwDhjWKoV", "C4LgjALgMuA4QAB+wKwWAIlDwDhjXMoV", "NDQmA0D00DhAAH9AquFYAuDwDhi6MoV", "bYWCgoTAYGAAAIsIAThAIuDwDhiXEkU",
  "OOHQFAAKS2D3LYlQ/wBSQAACkvg1y2JUP8AUmwYYYAABGhACcYBFwADhh6EkV", "N44dAUAAoi2D3LYlQ/wBRFWwYYYAABHhACcoBFwADhh2kkU", "G/gPgfgPgeHwDAMBhEAgERBFwADhh5Hoz", "aCBEAIEQCAQGBhEAgETBFwADhhzmoy"]

private def bank135 : Array String := #[
  "aIBAIBBMBgYGCimAJRhykjx", "MYBsYB2DmAahYaG+VAAeWA0ooZICEABjXopV", "NmAcBiEAAeaAsTAYDgcoZICEABi5soU", "DbAoMhAAHngOWDEZICEABiWFoT",
  "DVCwfAAHogIwZICEABh1ony", "1IAAA9MBa93AAemAmCCEABhWsnR", "BhpgfDXnQoYCMgAAjIAAeqAzg4Iooo4CCABjWFnV", "2YDBzYPOjwwEUXB0KAARRhAAHrgPEwGEoo4CCABi5soU",
  "2wYc2Dzo8MBHGh0KAARxhAAHsgJFgwo4CCABiWEoT", "BwcMbN7jo+MBEhZN1QAIkM3UAB7YCcHDJuKgATmEUcHWABi6Op1", "acHDmwedHhgIsLoUAAiwwgAD3QE4OHQKAATREUcHWABi2EoU", "1jZPcdHxgI0LIuqABGha86FDARoQAARoZgmDWwUcHWABiWKnT",
  "kBGcOgUAAmQuAAACZD4MR0AGAjIIAAIyCAEy0AMgijgYABixhi1", "NsGHNg86PDAREF0KAAREGEAAfGAugUAAmjYMOgUAAmwwijgYABiXMoU", "Btgw150KGAiYIAAImCAAHygOtgxSyjgYABh4MnT", "1zYPOjwwEVBa86FDARUF8AAfOAjBjgYABhVony",
  "BroUAAi4LitfgAH0gIwYYABg1nmx", "Vge4GYGEeAbD6UAB9YDIMceUfWiAABjXnqV", "BseAceAb4AA+0BUAAARRHAUfWiAABi4rn0", "mDmDWDuAaA8GgPwYjoAMBE4EAAETgQAmdgBUUU0xoABjRhi1",
  "DcD3AwAACiPIHvIG1+AAfiAjBiiimiAABi1nm1", "BtwMXBqcFgYZSimiAABiZxpU", "BuhmgocMJSmiAABh4tpT", "NUFB4IoAAjwvjQAH7gJhmiAABhXooy",
  "x4x3YB0wGMGYdMBzB1FB5gGAjEDZniAABiaFp1", "ax4x3YB0wGMGYdMB1FB5gGAjMDZniAABiVFp0", "BuUZRgGYegxmGdABgI1AgAAjUCAE0kAJniAABhxhiz", "0leCKAAIuDB0WJV+AH/gJhniAABhYIoy",
  "wYwZhvAwR4QoxKnwA8CAaOhoABKWLxhjwCABi3EqV", "DTDMN0FAAJI8eFgAAHgwDODghhjwCABiWFnU", "MeECBHDqCgAFJcKooPQAwEegdMMCAABiZFqV", "G5lDoCgAFEXBXQYjoAMBH4EAAEfgQAmpgBMMCAABhxhi0"]

private def bank136 : Array String := #[
  "NAAAkwgAASMF0FAAJMLwRQABEIEYBgMMFwADhh5Ioz", "bSqLIRQABEYEwMGEFwADhh3Ioy", "bkBQuQTAYGAASXgCdABgIigLhgzkkR", "GYGwHAbmAYcB2EHUYlX4AePAJhniUGAgABi4IqV",
  "bB4KB67AYoHwYGDCPc2C2JVRH/gIoiUGAgABiXIqV", "0cAwPAmAwMAAARxACTUAToAMBEsBUGAgABh4EkU", "oGAAACkpA6AoABSbBhhgAAESEAJNwBOgAwETQFQoAABhaEkV", "NKBhVILBhhgAAEWEAJOQBOgAwETwFQoAABhXEkU",
  "GwjLQAPMgGMlAA8yAZgpWAABhYppT", "BwxOAxBOA8NA8rMDkD0AMBFMBUKWAABh5lqV", "bcBwUGgeGgdDEdABgIqgIAAIqgIATaQAyKWAABhxhi0", "BpgYNA+VAAefAPCMKWAABhYvpT",
  "CYGWBsYeAYgHgHmh5TGegBgIsgNuHWAABiUFqV", "BpYGcFGh5ofDEdABgItgIAAItgIATbwAuHWAABhxhi0", "IjADiMAMAAApLoAwGBgAACMggBKOAKngYCiABi3EkV", "CJgDiYAwAACiPGmDDDAAAI2CAEpIAqeEgCABiXkkV",
  "XBcBwUOgFAAKzm0MR0AGAjCAgAAjCAgBN1ACp4WAABhxhi1", "G3gAAAJ0N4CwMAAAJmCS14WAABhZxpU", "G5By5A4YotWAABg4opT", "24LgOBr48AB68AmGWAABg2noy",
  "NCoJtedFQwEpqDCgMDBhGvmhQwESgXFgYABh6Ip1", "3QqCbXnRUMBJGoMKAwMGGvmhQwETgXFgYABh0Fp0", "aUBQTAYGAASrgCdABgI2gNgYABhXkkT", "dgMigDcJvc2C2JUdH/wEiG0DxQMDBhHubBbEqmj/wEVgfHGggABiXIp1",
  "DegkI4Da/AAPcgEYJwNHGggABh1nm0", "GuGswGBgAACLwIASugCdABgI5gOggABhYEkT", "RkaMAjAPc2S2JU/wBLhmCYLBRQTgDgBi4npV", "E09DQeC4Lgo9lHDgDgBiYvpV",
  "CgoXB2AIHkIAA+CAUAAATxYlHGgEABiWFoV", "kJB0AoABWda/AAPhgEYFUUceAABh1nm1", "DXAAABNhAAATEF0CgAE2GYDAwMAAARyBACWcAToAMBH0BceAABhZkkU", "G0Upi2DDDAAAI7AgBLSAJ0AGAj+A+AABg3EkT"]

private def bank137 : Array String := #[
  "WAKAYKAbwcOAAAfJANMEoCMGAbgBjWInV", "G1QHVAYAACaLg+AAPlgGC36AB8sAnBCMGAbgBi4Ln0", "LgxQOJgD8ImAMwzBhgAAEQQEAJbwBUD1wAbgBjZEkV", "0AABMhVdAUAAoi4PgAD54BsDgj1wAbgBi5Ln0",
  "CU8AACkgAAFJAAATYQAACmLoCgAFMaHwAB9EA8KEJwAbgBiaLn1", "bKeAABRFUAABOhJaHwAB9MA8KEJwAbgBiXLn0", "UYB0YBjB50fBrlsSo6P/gJHA5BoGBgw+DXLYlVEf+AiSAuBWAVVgBjXoqV", "0YMYN0AYDAwAABEsBACXkARWAVVgBi3EkU",
  "DAwzD4AAAKSYMMMAAAiaAgBL2AJgIQBVgBi3kkV", "DVgWBw48HAAAPtgGVfBrlsSof4AoQoIQBVgBiWFnU", "ODhQQIEUOoKAAUnKkD0AMBEqARAnAFgBiUFqV", "1oGgkHQFAAKI4rSsR0AGAiXAIAAIlwCAE6sAInAFgBhxhi0",
  "bcFi3AAABKYE4BgGAwyIBAIqgInAFgBh5Hoz", "DdDQqFUDAwYSIBAIrgNgBg3noy", "BqgoTAYGDIKdGATDgCdAtgBg2kjx", "2gO0DfCgAPzgFr4cAB+cAvc2C2JUdH/gIy9zYLYlX+AIzWAgEc0ADhi2KoV",
  "NOAPTgDhAAH6QCIQgE8oADhi3MoV", "G4HcHqgHuqAcIAA/WAVXubBbEqOj/wEcXubBbEq/wBHGEAigADhiWFoV", "DSgKB7myWxKjo/8BEhbI6FDARIYSYlT4AftAJhgigADhh3IpU", "CYO1g6ODAOYPQ+YDmwDqOAz0AMBFOAVBigADhiTlqV",
  "GrB0UfMB2sHNgHMHDAZ0AGAipAIAAIqQCAE70AJigADhhxhi0", "HcAxBQ2gPQ9oDhAAH8wD0G9zYLYlR0f+Ajwvc2C2JV/gCPDKaCgADhiWFoV", "1hVrwoACiL3NktiVHR/4CIgtkdChgIiCMAwGGaCgADhh5opU", "UnAAACmIAABRha8KAApi9zZLYlR0f+AiYLZHQoYCJgmBgwigADhhaIpV",
  "BquEtK9zZLYlR0f+AioLZHQoYCKgmBgwigADhhWopU", "1QUHubFbEq/wBFwWxUABFwYRYlT4Af7AJhigADhhXHoz", "jJ0Do6DATmMmwe5bEqOj/8BOYyOjAMBOYyfBrlsSo6P/wE5e5slsSo6P/ARkFsjoUMBGQRgGAwwXAAADhh6IpV", "NdAoABNFsHuWxKj/AE0QAAE0Xwa5bEqP8ATRe5sVsSr/AEbBbFQAEbBGAYDDJAAADhhZno1",
  "BsZOgdHQYCeMZNg9y2JUdH/4CeMZHRgGAnjGT4NctiVHR/+Ani9zZLYlR0f+AjoLZHQoYCOgmBgwjhg5opU", "a6BQACZC2D3LYlR/gCZCSvc2K2JV/gCPgtioACPgmBgwjhg2noz", "uBwuBw48OGvwADwUAY6ADARCBAABEIFDG0ADgBiVlm1", "C6NOhUwERgVzaqACIwK5NOhUwERgVxaqACIwMFt0ADwcAVtUADwcAToAMBEYEAAERgdsDGUAHgBiVpm1"]

private def bank138 : Array String := #[
  "BaQWQ9zYLYlQf4Aqi14KAAqi+DXLYlQf4AqiqxHQAYCMEAgAAjBAIAT1QAqEIrRH6QgaBlxhi1", "Bw1wMDCEAAeFgC9zYLYlR0f+AicC9zYLYlQf4ArjOCK0R2OQgaBl3MoV", "ooY1iEAAeGgC9zYLYlQf4Ari9zYLYlR0f+AikC9zYLYlX+AIpAvc2C2JUH+AKkM4IrVWOQgaBlZsoV", "JyjQ6PAMBWYzUAAFZnSMjo8AwFZ1hgAAPDwBfBrlsSoP8AVIXwa5bEqOj/wEVgXwa5bEq/wBFYF8GuWxKg/wBVhnBDFWOQgaBk4MnV",
  "8gPkD8gNQUHubFbEq/wBFoFsVAARaBhFiVPgB4iAJhQ+DXLYlR4/+Ai0C4IrTD6QgaBlXHo1", "JyjQ6PAMBWYzUAAFZnSMjo8AwFZ18GuWxKg/wBVEAAPEwBfBrlsSoP8AVoXwa5bEqOj/wEXgXwa5bEq/wBF4F8GuWxKg/wBXhnBDDD6QgaBk3snV", "CihrwUABWXNg8PAAVnV8AAeKgC14KAArwtedChgIxAteoACMQLXgoACogzgjrV6QgaBk5rn1", "Cco0OjwDAVmM1AABWZ0jI6PAMBWdVJWvwADxcARFOgAwEZgQAARmBMWcEMV6QgaBkXLm1",
  "Ne5sFsSo6P/ARqBa86FDARqBfBrlsSo6P/ARqBOgAwEagZgMDAwAAATcEAJuwBOgAwEaIBEMV6QgaBj5EkU", "17mwWxKv8ARuBa9QAEbgXwa5bEq/wBG4EAAEbgZgMDAwkU6MAm9AEAAEaYBMV6QgaBjYkjz", "Ne5sFsSo6P/ARyBa86FDARyBfBrlsSo6P/ARyBOgAwEcgbBhhgAJvwBOgAwEaoBV6QgaBizkkS", "a9zYLYlX+AI7AteoACOwL4NctiVf4AjsDsLYMMMHRgE4IA1wL6QgaBiUEjx",
  "Br4AA8hAFr8AA8hAEYBgjCQgaBh3KmQ", "BpGAowDBGAgaBhWplv", "GmBhMaBg2qmO", "GmBhaBg0klt",
  "CTV8AGzFq+ADZg1fABsvavgA2XNXwAbLVsAGypq+ADZMJcATlgCatG8JRj0mly", "BYDBDgBkOAHmRxMFo4MvWCWxjAJRm3Hp1", "amAR4AZHgB8ZMBcE4MvWCWxjAJRmWLpU", "0GIOAODgDzlNi3Nx4AKTMBQWjlvWCWxjAJRmXKp1",
  "BuwQcAcHAHmrMBQTlvWCWxjAJRl2KpU", "bnnmAMAwGFvWCWxjAJRlWqnT", "3PPMAYBgMPWCWxjAJRk1qmS", "UOEOAcOAechAAJTMChCKa9Y6xjAJRl3NpV",
  "BsHAHBwB5gYMAwGBg69Y6xjAJRl1qmU", "G555gAAASxEBgGBrFuSofgCRgmA69Y6xjAJRlZKnT", "LCLAOLANjnAAAnMmLm1hwAVxjAOCECe9Y6xjAJRl6Np1", "3iOA44DnAAAmjMQACTDMChCe9Y6xjAJRlXtp0",
  "Ddc88wAAAJUIwDAYe9Y6xjAJRk1pmz", "amnsHKYGDWLclQ/AErBY9Y6xjAJRkWKnS", "BYGLBOA04DcOYMvHJCYoY7OAJRmXsoV", "BYI4B0cAesW5o8AEkWOFAAkiMAwGHjkvKoY7OAJRmWKnV"]

private def bank139 : Array String := #[
  "DbBYLTZIUACWMwWHOeJFjABi4rpU", "GrBoZgMW5o8AEiFbQoAJEIwDAYeJFjABiVpmz", "BqwCGYDHCgASYWUYBgMJFjABh2ply", "wwDhgOGA4YDzAYtzR4AJUK2hQASoRgGAwM8IYoDABjVpm1",
  "DcMA4YDhgOGA8wGOFAAlwgAAS4RgGAw8IYoDABi2pl0", "wwB14BsMAZYDFuaPABIQRgGAwk8oCYDABjVpm1", "IYDThgNjcwGOFAAkYIAAEjBGAYDCTygoDABi2pl1", "N1zAYtzR4AJKCAABJhY4UACSgjAMDWLclQ/AEngTDygoDABiZKnU",
  "bmAAABKhW0KACTggAAScEYGuWxKh+AJRAmCgoDABh4KmT", "DdgYtzR4AJSDyscKABKQTAwaxbkqH4AlMCwoDABhYqnS", "UaEIrc1iVb8ASlbmsSofgCU5gMW5o8AErBW0KACVgjAMBh5ywFjABi1pm1", "0gQhFrlsSrfgCSLXLYlQ/AEkcwGOFAAloIAAEtBGAYDBywFjABiWpl0",
  "Qix2oAEsWOFAAljmAxbmjwAS8EAAApLHCgAS8EYBgaxbkqH4AlkCYCOOADABiZqnV", "DYRwAAkQgAASIcwFVtCgAkECAABIIEYBga5bEqH4AlsCYOOADABh5KmU", "NhFjtQAJMLHCgASYdgYtzR4AJDAscKABIYEwMGsW5Kh+AJdAsOADABhWKnT", "BsI4AASoaXYFtCgAkUCUKYGDXLYlQ/AEvgWDABg3KmS",
  "CFhDgHDgHmQ2a3JUPwBKZgULRzQDlABi3Lp1", "BrEOAcOAeZDZLYlQ/AEkZgUJzQDlABiWspU", "G555gNctiVD8ASxGAYDDQDlABh1qnT", "BwRHAccB5tktiVD8ASIZyhAATmYOg5QTNAaABi2LpV",
  "NzzzAAAATRAAAkwjAMC2hQASJATATNAaABiZpm0", "FIAACkypgAAUlNPYAAAE8QAAJUJgYLaFABIsBYkNAaABh5pm1", "NVzzzAa5bEqH4AlwgAAJkIwDA1y2JUPwBI0BMFNAaABh5KmU", "DU09gZQAAJCCYGC2hQASPAWNAaABhZJmz",
  "Gpp7A1y2JUPwBIwTAwa5bEqH4AkiAsaABg2qmS", "DGA4wOMD2BbQoAJS1y2JUPwBJQQAAJSYGDWLclQ/AEkwFhzwhjgABi4KnV", "3GA4wOMD2BrlsSofgCTgsW5o8AEkWOFAAkiYGDXLYlQ/AElQFjwhjgABiYKmU", "RgdkBnBsC2hQASxa5bEqH4AlIIAAEsTAwaxbkqH4AkuAsSGALgABiZKnV",
  "jA4wPN2BrlsSofgCVgsW5o8AEiFjhQAJEJgYNctiVD8ASZAWJPKDgABiZqmV", "N1zAW0KACTCxbmjwASYQAAJaCMAwLaFABJsBMPKDgABh5Jm0", "BuYAAAEqEAACXgscKABKhGAAACToCYKDgABhYJlz", "N2BbQoAJcLFuaPABLhCFMDBbQoAJPgLDgABg4pmy"]

private def bank140 : Array String := #[
  "EIrblABKVtCgAlOwLaFABIQWLc0eACQggAASGBMDBbQoAJQgLBgsln9kADhk5pm1", "GwjgABJEAACSOYAAAEjBAAAkUCxwoAEjBGAYAAAJRgJgIsln9kADhk5Jl0", "GwituUAEsVtCgAljsC2hQASUFi3NHgAkoIAAEjgTAwW0KACUoCsln9kADhkUkmz", "bCOAAEiEl2BxUhTAwnBWFn9kADhjWJly",
  "DfwPg/A+AYBgMNkADhh4Inx", "BoIAQAgBAYGDhg0Gnw", "EowIBCYRgQCExAQCEzAYTAYLAsCIwIBCYwBI3AD7tCAAhizkoy", "BDAcwaoB6oBkcYxeSCgEABiWsp1",
  "BswaoB6oBkcYxSCgEABh3LpU", "BvgcBwbAMAwGCgEABhXJmz", "K4By4BowGvAfgEC8BzAQATkwpaASEABiYop1", "BuwWAAAmjl7AYGBhsaASEABh3pl0",
  "mBjY9wH0GAAKTDZwAEABiWsqV", "LCwzz3w6B9BgACiNZwAEABh2LqV", "G5gPgMAAUx19A6AYBgi5ivADfwFwAEABhYqmU", "G/gODh+BSjAMAAAEjBEABg2Hoz",
  "NcHDYBgGAwEABg2qnS", "C7YOAAACUtYtyVD8ASnYBgGCjaADQoBMDLCxYABiaJm1", "NvFAAACSLWLclQ/AEkfAwMOGLCxYABh5Jm0", "BkDZA/g8Ag8F0AoAKS4GFY4BYABh4wqV",
  "Bv4H4Dg4LaBQAURVGAYAAAJaC4BYABhWHo0", "CAgoKAAAEmFrFuSofgCTD4GBhwxYOAABhaJm1", "HwfgfgODgtoCgArOjAMAAAEggRDAAABhWHo1", "a+AwABTHUEAIAgGAYIuYrwA0iATAAABg4qmU",
  "GuDgAABIQdgW0KACQgjAMEmOV4AaTAJgAZKnT", "G0UGL4GBgQwAVqnS", "agFQGoBUBkxQAJSt02JUPwBKegnBEXXSAABj4wp1", "1sBYGwFgZMUACSK3TYlQ/AEkfCcMXXSAABjYvp1",
  "DfDwkx0oAEsZLc1iVT8ASxlAABLGTXLYlU/AEsWSFAAlit0mJUPwBLGwMXXSAABi4npU", "tAbQa0BtBjAMBgx4T8JqSAABkZIoV", "DXQPQ3QPQxgGAwwT8JqSAABj5on0", "kFwNw1wPYNglOkNgACkhBOCYJqSAABj5rqV"]

private def bank141 : Array String := #[
  "BqvYGwdgbAyYoAEuFbpsSofgCXDCYJg/HGQAJRl5Rp0", "BSfQOg9A6BkhQAJCCt0mJUPwBIQWgAAAKMNIYJg/HGQAJRl4wpV", "DVfg8Pg8GTFAAkYK3TYlQ/AEjBcJTwAAKUMYJg/HGQAJRlYvp0", "JTwAAKTKb4bAAFJ+Dw+DwZMUACSgrdNiVD8ASUFwlPAAApwzhig/HGQAJRlZRp1",
  "1V8BgACiPweHweDJCgAScFbpMSofgCTguAixig/HGQAJRk5xpU", "1wcGOFAAlIK3NYlQ/AEpBAAAlILXLYlQ/AEpBGAYDAAACXwKg/HGQAJRkZHoz", "DaKGOFAAlYK3NYlQ/AErBsUwMGAQU/HGQAJRj1noy", "bMBhMBhYWAAAQFAXGQAJRiykjx",
  "NmAwmAwWBYBwUAJPYAXGQAJRi3kkQ", "bYMWDDg4ABJ9ACJRhTkkP", "E8AZPAH4aGoCBBgYEMKKSHpeABjXJm1", "C4AwuAOoFwNYPcgMDBhRSQ9IABi1GnV",
  "DdgYsIMA6mANYFgucHA8QMA/FSQ9IABiZlo0", "3wziGA6sA3BwqKDxAwDyGQ9IABh1Foz", "DZgYBg9IABhWIoS", "PwDPwDAAAlNhfAckBjA9zFeAGwQCohihhIABjXqmV",
  "Bd2DG6geIGIMMRDhihhIABi4sqV", "bsGwMWAgsFODgeIGAeIJihhIABiXFo0", "eHhnAAABSWuWxKgfgCkuDhVFB4gYB5gmSBIABh6Fo1", "b4eGcKuDhVFB4gYB6gmSBIABh2lo0",
  "BtYMAAASoWuWxKh+AJUIwDAYSBIABhZIoT", "bcZymBgxIABg1ooS", "DWAxg2FYDzzWgPaA8I6yhg2AABi4Ip1", "Dcg+QNGAwAAJI3BggYwZg0GYahg2AABiXJl0",
  "BYEzgB3BYBhrkFABLGwcU9QkgABjXnpV", "xmHDHk2Ab4LmdDUwEiGU3wOhsDAVmcUXwkgABjYHp1", "GMMDMOGPVyCgAkwqziigkgABi3rpV", "EwDgcxMG8YwDAYOKKWAABiZooV",
  "G7AsDFgyrBTg4HiBgHnAqKWAABh2lo0", "aUHZYEZgYMKWAABhWIoT", "VAoT4Bz4BzBAATmMnRhkgABjYsp1", "DDTA7BipAPakA5ggAJosMRBjhhkgABi4up1"]

private def bank142 : Array String := #[
  "NmCfBbToamAk4L4HQwMBJwRgGCwM1YABiWIoU", "MMw7BgLAPQwsA5ggAJkLBhywZiighYABi4up1", "mDaYKPgtzWJUdF/4CbCAAAURo+DXLYlR0X/gJsIwDAYGWAhYABiaIoV", "G2FYSHrIZgYMWAhYABh5IoU",
  "asDFhyraCgAnw04OB4gYB9wIhYABhXFoz", "JgmCfBbToamAkEC+B0MDASCBGAYFPA1YABiWIoV", "TBMFE+DFuadD8wEhgdGAYFNA9YABiWooV", "WFhZqq2gKACsmBgwpoBYABh5IoV",
  "BqwMWAAACZCAAAm4KwLaCgAm4NODgeIGAf8DoBYABhZlo0", "BrhnDLIrhVFB4gYB4IDYABg1loz", "2W0KACSwKwowDBYABg2Hny", "UWH4GfgGSBkgbJigASlbpsSofgCUzhhwuAABi4Pp1",
  "GGC4HXAYKAb4ModDowEkXwW6jEqOh/4CSMqPgdFYGArMIY2AuAABjYLqV", "GmC4HXAYUBhQGyQoAEsVukxKh+AJYqyg2AuAABi6PpV", "BsCwLAxYLaAoAKztODgeIGAeWAqDYSAABiWFo1", "DwcHDOGOAoAFZW5rEqA/AFZ2qKDxAwDzQFQVAAABh1lo1",
  "NnwY46HRgJUL4Lc1iVHQ/8BKhfA6GBgJUL4NctiVHQ/8BKhGAYDAVAAABhZooU", "UgAAKTKmAABSZ8GOOh0YCXC+C3NYlR0P/AS4XwOhgYCXC+DXLYlR0P/AS4TAwYsAAABg5ooV", "1WY4UACQgrc1iVD8ASEEAACQgtctiVD8ASEEYBgMHAAABg5Hn0", "bPgxx0OjASMF8FuaxKjof+AkYL4HQwMBIwXwa5bEqOh/4CRgmBgwAZIoT",
  "BsxwoAElBW5rEqH4AkoKimBgwAVnny", "bRoMTEdAGAeyAgAB7ICAEn+ACARhix", "FG0AGh4AzbQAaHgDJtABoeAMW0AGh4AwbQAaHgC9tABoeALm0AGh4AtIANDwBU2gA0PAFYFgbAEtcAKiXjEJ4jzhlUmm0", "YB+AoGKBj4Bj4B8TBaMPTDEXJYDhl2qqV",
  "DQoDeCYHgnwDnwDGAwMPTDEXJYDhlVpm0", "m4doBgAAFJ7QDGAYFtAoAKY6ex6YYi1ADhl3pl1", "DXgmB4J8A58AwAACiIwDAAAAUITDRh6YYi1ADhlaJm1", "GyFhIUQHRAepgYMrBh6YYi1ADhk5pm0",
  "EBCwaxbkqB+AKSRAfgRAZgYNctiVA/AFKFhbGHph6FADhlYKnV", "aFhYMcBQAKytzWJUB+AKzrWLolQPwBRFdAKACiLhRCGHph6FADhk3rqV", "3YLgaxbkqB+AKYraBQAUxa5bEqB+AKY60d4GAfWAmHph6FADhkTln0", "G3weHweAwDAYHph6FADhj5Hoz"]

private def bank143 : Array String := #[
  "BBNOii4LgpAAAnKSjjrgL0ABj4rqV", "TpgAAKzrwTA8HIHIAwGCk64C5DABj1pm1", "TpgAAKoqvBMDwaMAwGCk64C7EABj3Jm1", "nTAAAVx1kLCQ1UwMAAAClgsKTrgL0ABjWJm1",
  "C4HC4GsW5KgPwBWVtAUAFZa5bEqA/AFZ2jvAwD9wFSdMA0ABizln1", "NAAAToYSoAATob4PD4PAYBgMJxgIBEIGdMA0ABiZno0", "N5YIBAIBAwMGE0ABg4Hoz", "BSMBAIlAnnFQEBOSwLCYJg+D4IwBL5ACYJAABhTko0",
  "BgG9gGMG9gGEDcBrgdjByjB82uWxKv/gChQIjQICCwBi1EnV", "hcAxcA9zmCYBgGAwAAAKIiPACCwBiaHo1", "DYaAxoDTsLAwMGNfACCwBh3no0", "BBGD5NctiVHQ//AUl8WuWxKi/gCkxk+DXLYlR0P/wFJa5bEqB+AKTwYGEowfNrlsSr/4AosCxIIACwBh2qnV",
  "2MHyOh4GAoi+JQABRGMnwOh4GAoirwYGEowfP4AAo0CwIACwBhXJm0", "fUAfqAfqAdChMEwDAYRg+R0PAwFKF3PAEjABi6IoV", "OISKAAFZfKMDoPAwFZ3QIEFBQnPAEjABiXsqV", "FWgGuB1oB0WFgYGDEZPgdDwMBQQfBIDABh6IpV",
  "QkUAAKy+UYHQeBgKztgQqYGEowfNrlsSr/4ApUCw5IADABh3qnV", "bUChUCgEDKMAwSjB82sW5Kv/gClwJhIADABhZqmU", "sCO4CMYLMHBA0aABiVqnV", "bBCRQAArL5RgdB4GArO4AAAURMDCUYPn8AAU2BYc8AaABh3pm1",
  "DagUKgUAgGAYJRg+bWLclX/wBToEw8AaABhZqmU", "KgUKgUGuWxKgfgChC1y2JUD8AUkAAAoYIwDBKMHzaxbkq/+AKfAmCmgAABhZqmV", "BtQKFQKCrKoowDBKMHzW36gAoCAmGgAABg5pl0", "BYFhMFgugFABSYofM9PAwExgTzooCAmMDSAJjIAdKAAABhZkqV",
  "FQKFQKHh4LoBQAURcHDdUAAABhZsqV", "CoFCoFAIBgGCUYPm1i3JV/8AUHATCRcAAABh5qmV", "VAoVAoaqugFABQhaBoNbcAAABhZtqV", "VAoVAoatoCgArK6AUAFGFoGgJZkAAABhZuqV",
  "CwYsGNVJV0AoAKULg4TKYAAABg5rqV", "DbgcLgcFtAoAKcPLUYPmdHgYCbwL5qAAJvAnmBgHqQCAWFp0", "BoUaFDHAoAFJW5rEqB+AKSAAAUlrlsSoH4ApNRg+Z0eBgJxAvmoAAnECeYGAerAPgAABg6Fp1", "boUaFDHAoAFEVuaxKgfgCiKtRg+Z0eBgJzAvmoAAnMCeYGAetAPgAABg1lp0"]

private def bank144 : Array String := #[
  "BsYPkdHgYCdQL4qAAJ1Axk+B0eBgJ1A1CsTEdAGAevAIAAevAIASqoAJmvKtYLh2XWtnRhiz", "BswGEwGFhYAAAiyAgBMtACdAGAexAOvKtYLh2XWtm4EkS", "NmAwmAwsLBsFOjAJl4AQAA9mAfKtYLh2XWtmXkjx", "G2DFgxxwAEzEAJ0AYB7UAqtYLh2XWtlzkkQ",
  "DbBiwY44OjAJmYAW4FtYLh2XWtlUEjv", "0AA1tAGwsFQBM1ADYLh2XWtk2GlO", "1vAWwsEwBM3ACeGi4wxEVmkt", "DeOFQBM5ACeGi4wxEUmlM",
  "bxwmAJnYAR2XWtjVGkr", "BoATPQAnRgEz0AIASs4AIAj1YAGXWtiUjjK", "Nn4BVpAFAEetAA2thTjjJ", "CYG0HMEwbAsGMGsDFhI0TwR6kZ4BlVpm1",
  "NnAnAmCXArg0TwR6kZ4Bk3Mn0", "KgqCwAAAKS1wMABScmgtDRPFakZ4BkaMn1", "2oKgsFcmgtDRPFakZ4BkWsn0", "DZQJQLC4HBwsMOBPFakZ4Bj2Biz",
  "DTD4PguC4DCzPFakZ4BjYooS", "DWAgCDQ0GJFakZ4Bi0EoR", "BvQaGgjHQakZ4BiUkkQ", "NcJikZ4Bh1FmP",
  "BphcYZ4BhWqlu", "axEJ4Bg1Glt", "lgJYAsDsCYJgLAYFRQzw618h8FBm6QpV", "2WAlgCwOwJgmAsBhxQzw618h8FBmZvo1",
  "DZwJwDg+CwsDgxQzw618h8FBl5wpU", "NnAnAOD4LCwOAzw618h8FBlXkoz", "G3gXgWE58DHQn+A1hc+HABrDeHWvkKgBkXuoS", "IcA5wP4FwHQeY6E/wG0LptMdCf4DaEYMYNx9CD72vkKgBmUkkV",
  "BoMBgwGsBYBgYLBOKCD72vkKgBl6Rp1", "BoMBgwGsBYBgYLBKCD72vkKgBlYNpU", "UmEcAAJEIsALATAmAMAwTAwYoZ72vkKgBlZvo1", "DVQAAJMIsALATAmAMAwTAwoZ72vkKgBk5PoU"]

private def bank145 : Array String := #[
  "NhHAACVCOAOBYLAYGFhhnvSCgBi4Poz", "BvKOAOBYLAYGFhnvSCgBiYvoS", "0sAsAwnQeY6E/wG2C6D+ADbBvSCgBh4Onx", "BpwHAxNBoSCgBhXGnw",
  "N2DYHQAG+DSgBg2lnP", "sLCoPUDMDChwpAyXtA8BjZro1", "DZgnA84DGAYHCWDQyXtA8BjZKmU", "NsKgzAwocIyXtA8Bi3roz",
  "DagzAwonCXtA8BiXqmS", "bMBg5SzHQn+A1IFqlmOhP8BqQNwXtA8Bh1Ilx", "bAbA8FQOwsJbAwARmRhg3vA0Bj3qmV", "NPAPAVFYcAIolgWDlL4ANaBapfABrQJhg3vA0BjVHl0",
  "B8HwOFBgYXBy2BgAjitgDABSTDBvHIABjaKmV", "G/B8DhQYGEtgYAIkK2AMAFETDBvHIABjVqmU", "D4PgcHwa5bB+ACkrYAwAUkwMJbAwARYVsAYAKYyMMG9oABjVqmV", "BvwfA4Pg1w8ABRFUwMIAAEaElMMG9oABi2Kl0",
  "DZgMHSiY6E/wG3AtlEx0J/gNuBuC4FxDABHhsMG9oABiZIoz", "bYMMMaGguIYAIiDG9oABh0Eoy", "DWLBsHGOhP8BuwLntMdCf4DdgVsDABEwTF9oABhUkkR", "1YFgdAAb0DGFNdgAH+DoABg2lnQ",
  "DVgWBsABvwMYUEKAXFmv", "CYGjAIwAYGwDQFqAKA6w7eEWGSgBlZKmV", "DVg0wEwBg8LCoyw7eEWGSgBk2Kl0", "DZQJQBg1ARg7eEWGSgBkXMpT",
  "EwBMAeBOAABOZrZBgAnMwIAE5pRzPeEWGSgBlZOp1", "BsGwDBo4A4EwIAE0bYBglLPeEWGSgBk6Sp1", "DYwIwLgAAATxWwDABPHMCrPeEWGSgBkZupU", "NmCYNAl2CveEWGSgBj3LpT",
  "G6GhsGweEWGSgBjWknS", "YCOAaOAYwLAoLAxYOa94Ru2U8BlXMqV", "GhwGDAAwEwDA4Swa94Ru2U8Bk3KmU", "aMHMB8wG9SzHQn+A1UBuC94Ru2U8BkVIlz"]

private def bank146 : Array String := #[
  "CYATAGEwBvpMx0J/gNXAbC4Ng5gIAJzZYUPjsEigBkaIp1", "asAWAYWAe4HxoTAQATRkUPjsEigBj1op0", "bxuB7gaJxqPjsEigBjUkkT", "3Q0HQEY5TsEigBiWsnS",
  "CgcYEYBwAAASliqLFwAlM0HhBDUAc0Bj5KmV", "bNSwcAJIyUsHACSN4F4D1L4ANhAVsBgAkiIPjUAc0Bj1Hl0", "CgYYAYFgAABLFiqLMdCRfwJY0S2AMAFJ8IPjUAU8BkZKmV", "bNSzHQkH8CRDJSzHQkH8CRCWAWA9SzHQn+A2UBWwGACRDcEIPjUAU8Bj1Il0",
  "MAMCwAAAkwmBhy2AMAFJWwBgApj4QVkagCgBkZqmV", "aDAAwEwLYDABKhFAlSUQVkagCgBj5Kl0", "CU1swYAKStgDABSQwAwLAAACXCYS2AMAFMVsAYAKMPhB8agCgBj1qmV", "2U8AACiKoYAYFgtgMAEhBMIlpRB8agCgBjWKl0",
  "BthYAAASMFbAYAJGC2BQAAEggR8agCgBi5NnT", "bxworwUMKagCgBh2rnS", "Br4AA+oHYNgfAAbmAxhSgBg4Fnx", "BYUKGMGobDEkR4wLAFBxi3npV",
  "aeBnAZgG9kDHQn+A3cBcDMA0sDAsA0Bh0kkU", "ZCU1L0cAKSx0otg+al/+AFJZNS4HACk2DIyc2D5qX/4AUmwmg8AA0BhaLp1", "DYSUAAKIulFsHvwAFEVbCwmg8AA0BhXKmU", "0sCwLAepfABvoDYNUvgA30B0Bg1Hlz",
  "agYDAHYGADAGMH4aprMdCQP4E5vDAkA8BiZLp1", "BswZwHOBzgagj2QMdCf4DQIBYsDAkA8Bh3soU", "FgyEpqWY6E6P4FJY6UWwfNSzHQn//ApLJqWY6EwP4FJMGRk5sHzUsx0J//wKSYUKmsx0JA/gTxc0AA8Bh1mp1", "NhJQAAoi6UWwe/AAURVMDCiWwDABMh0AA8BhXKmU",
  "NmAwmB6lmOhP8BocAmDVLMdCf4DQ4BuC8Bg1Ilz", "DwEMAbBDAHMGw8Dh6C5gYAJzCJAAiwBiUEp1", "3MCuA1wOuA3BrjHQm+A0WATCYJAAiwBh2rnU", "GswG8DMBo1xjoTfAaNAPgtgGACeOoiwBhUkkT",
  "DDkOQ81A3RmxLABOc1gYsDFCwaABiYsp1", "DTgOAYBgAAATRgAAE2EAABNQVCwaABh3Kl0", "Bw3DLgNuA3wMdCb4DSYBRrjHQm+A0mAUWwDABOhAAAToVHAkaABiUkkV", "EJFAACs6MAwAAAJkMAAAnwgAAJyCoIAaABh3Kl1"]

private def bank147 : Array String := #[
  "1w1cBgGAAABNhlsAwATEFbAMAE7B1rhkOhe5X0JBnZqmU", "bRQYGFLLYBgAmYK2AYAJ6DrhkOhe5X0JBm4qmT", "BqB1B6gcYObN/4ACcumkAAnKgsDFg5bXDIdCcV7EJBn3Lp1", "BGDmyf+AAmi6KQACaMZObB/4ACaIwAAAJojBsAAAm4IAACYQLltcMh0JxX0JBnZql1",
  "Gxg5snrZ/gAni6K2JYAJ4xk5sHrZ/gAniYLYBgAniYS2AYAJyCtgGACYwNtcMh0JxX0JBm1qmU", "2MHNk/8ABMhdFIABMhjJzYP/AATITAlMKxShdcMh0JxX0JBmWKlz", "GvgAD5QFYFgfAAajAMYU5sH+AAjECMh0JxX0JBlYFny", "18AAfOArAsDYADUoBjCphR0JxX0JBkXFmx",
  "GvgAD6QFwcHwAGpwDMUJxX0JBjSknw", "NrBQADVIBWzAA1SAbDBjhX0JBiWhiv", "BtFDYADVYBspX0JBiSkmu", "NWgWRjCJBg1hit",
  "fgeSAYMBgwGGB5RlAZF2B14fggA8Bh6Fp1", "b+B5IBgwGDAYYHlGUBkXYHXggA8Bhykp0", "BvYHDAeYYGOB3x8HJsHggA8BhTBiz", "MEoDSgOZAACc8GBhEKFwGKAA8Bh6Rp1",
  "DTBKA5kAAJo8GBhEKFwGKAA8Bh4vp0", "G6vgYAAnisBhcCwBgKAA8BhZMoz", "BYFg0KwOsDPAsDwKUsC4AD8BjVIl1", "DwPAAAAmivALwBYEwFgSCANEHVNFgA8BiUEpV",
  "DsDsAAABPF4HgrAGCiQFPJAA8BiVopV", "HwfAAAAmQyEhcBhcG0qpIAA8Bh0FpV", "BoAACbCAAAmIL4GAAJiCsBhcCwBgZIAA8BhZso0", "2lMVwY0HAYE8Bg3soz",
  "NuDcDcCYBgAANsFQ8Bg1kkS", "MGoY4GOB9A0GVMAQCUmAAFBhh6Lp1", "aMGoY4H0DQZUwBAJImAAFBhh3rp0", "BvoHoDQLBAAASxlBhhVFlz",
  "FgMw3C4AMAwMA2MwsLEEGKAABhiUBi1", "G0dGYZhuDGgMCGKAABhh2Go0", "Dw/DLAbAbAiwFPCQABhiWGo1", "UdGYZhuDGhowIpIAABhh5Mo1"]

private def bank148 : Array String := #[
  "DdewOwFgcIAACQgjAAAAmwySkWABhi5ql0", "N+D4HCiAAAkYJhSykWABhiZKlz", "Zxg4Bg4BuGYXBMCACSg0YcjSykKAkBj0Fp1", "DSg7DCwDCwDWDGCQEAEnBooJACAScHSykKAkBjVopU",
  "zTaDSgNKA2wNgowYKACASkGzSykKABJj1qqV", "x0aAGAYGAebHAAABRGQAABMhzbNLKR4ABjZhi1", "b2B2AsDhAAAS0EYNdLKR4ABi5Kl0", "YMYMlAPcDKVMAACkwwUAEAl4M2GSkKAkBj4LqV",
  "MMw9fAMAAVnoGgSlTAAAojGFABAJBA2GSkKAkBjYrqV", "JTwAAKYgAAFMewOwFgcIAACQwIwbYZKR4ABi6Kl1", "GyngAAUISX4PgcKIAACRQJgZKR4ABiVFl0", "Dbg3A3AmAYJgAAAkcCAAaCAsKLKR4ABh5EkT",
  "N0Og6CwMLBIUAA0MByR4ABhSkkS", "GrBUEUBQJ4ABg2qmR", "G2EwMDAMEx4ABg3tnQ", "bxYYYGEAWknP",
  "DTBwxoQBpYCAWJmu", "Q4AfGRwB+wBsA5bOAB0rYwAOlaqM8AHSSA6jBEEDDCG8Bl1Il1", "GrwH4H4DoKZ4AORepjgA5F0AA5EAAcjijBEEDDCG8BlVHmV", "7AGwBsBWAsDoAB2IAA7GOBRgiCBhpW8BlVqmV",
  "fAPAPAuBwdAAOIQABxDsqoKMEQQMMo8Bk6KmV", "DW4AuALgEwJgGAYAADVQFQMEQQMMo8BkVkkU", "hwDjgPNgwMCsAysA10AYAKTSjBENoYYQBhlUEqV", "BegG4ImAmBYDBcCRm+DXL4ACsyjBEPQYYQBhlYwp1",
  "GIzfBrl8ABWUwEwLAYDgSM3wa5fAAVRlCCIggYYQBhlaQp1", "tAPVUwEwLAYDgTWUYIggYYQBhk5vo1", "bgC4AuATAmAYBgWwBgAowgAAFGEAA18BY1RgiCBhlABkaEkV", "DXQDQDQFgsDAwWwBgApQ0oABsIDhgiCBhlABjykkU",
  "0sAsB0MAB0gzA6UHAB0gzAiCBhlABjZOoT", "LgLgXBcCYEwDAMAABsoCoKKCCFnMo8Bk1kkV", "BoGg0NBYLAwMFsAMAFZ0AA2cBxRQQQs5lABkSkkV", "0AABPGMsAAE8SwCwHQwAHeDMDpwcAHeDMKCCBhlABjZuoU"]

private def bank149 : Array String := #[
  "0lOA4HQwAHBA2FhYIgKSABiYuoT", "0sAsB6AA4YGYHNi/wAcMDMKSABhYtny", "acBwPQAHFA2FhKSABhWknx", "DXQADjgXLZwAOOBcgAOOB8McEAbiAqSABhWpnQ",
  "IwHFQBrgHAcBwLYwAOSBTA61ANGA1Bp7QABiVFl1", "BoYG2BSAKAQMChp7QABh4MpU", "BoNgMSnCLn/gAFJlOEXPWz9gApNQDAkYB7QABh4kp1", "BvYDCtQDAkx7QABhYLpU",
  "GlQBUAsHgx7QABhXmoz", "D4BwEXgd4HUFgkxrQABhaQpV", "a+AcBF4HUFgkxrQABhYLpU", "YGGBmgFgUgVAQMCgYNDQABh4MpV",
  "fAfAOAjagsEmBADQABhYLpV", "DYwCYAmAGCYHzi4AO2BAAATYdbQABg5vo0", "DZgLALAMLBQpbQABg3loz", "3UDUAYHBjQABg3GoS",
  "XAGQwBgMAZgYODgtjAA4EBDQDhAeUBQBiVHl1", "a4a4HuBcEwTAMAABo0A+UBQBh2EkU", "BRtB9BoWFgYAAAFJWwBgApIABo8A56wABhaEkV", "G0bQfQaFhYGCoABpEA56wABhVkkU",
  "1YFgKCoKEXP8AAkwp6wABhXloz", "HANhw7gYMCsAysAw2AOnEgcABhiUEqV", "Bw3DsLgmCYBgDYAw2AMAA0uAWNcSCwABh6EkV", "bR0fGhYWBgHgGHgGAAaZAOSCwABhSkkU",
  "DhuHuBcEwDBoaAABpsAsGAF2ABhiSkkV", "4+P4DBwcFsYAHJgLoHJB0WDgUBQBiZKl1", "o6PoNCwsDDVsAMAFZAANPgHFTACwABhZEkV", "BpLmBmAMEwPnFwAcuAwi5/gAEpBAAAT4awABg5vo0",
  "BuwbAYWChCLn+AASsERawABg5Poz", "bAWBYDwPB6luADmwFyluADmwFbGABzYDiguACA0Bi1Hl1", "BmAM5gD0IRc94ABNEAABNGxg7ZA3g5AsA8UESbAA8BjTBi1", "wO9+DwcHAAAc+Ay2AGACqNCgiKAA8Bi1qmV"]

private def bank150 : Array String := #[
  "QwBgMAfweDg4AADoQGWwAwAVlbADABXFKgDcEGZB4ABjVqmV", "BgO97A2BYFgWxgAdGAyqg4IJgGCwBjWKl1", "wO1fg8HBwWxgAdKA7asrggmB4ABi1Fl1", "NzAzAGCYHyi4AOnAYRc/wACSQMIue8AAnwwgmB4ABiZPo0",
  "SngAAUkAAApOYGYAwTA+kXAB1IDCLn+AASWBpCLn/AAJiDOGGB4ABiaPo1", "Bsp4AAFEVdg2AwsFCEXP8AAk0DGGB4ABh3lo0", "NzAzAGCYHSg4AOtAQAAJPAqLGB4ABhZOoT", "G7BsBhYKEQt4ABg3FoS",
  "1AKgNQCoBsAbALYwAOxAVqozwAdiAkgO5SwAG8BjVIl1", "NPA8DwPB6mOADswFymOADswEAAdmA45SwAG8Bi1HmV", "DsDYOwNgWBYAAB2oDHA5QwAW8Bi1qmV", "+Dw+DwcHAAAduA7KqDlPAA8BiaKmV",
  "N3AuDcC4JgmAYAADYYBUFPAA8Bh1kkU", "B8Hh8Hg4OAAA7sBYlsAYAKTiigAFBhiaKmV", "CqLAcAKIngeB4Hg9S3AB3oC5S3AB3oCtjAA70B1yggAJBhi1Hl1", "D4PD4PBwcAAB34DLYAwAUxWwAwAVlbADABVFXKWAABhi1qmV",
  "Dfg8Pg8HBwWxgAcBAMAAAUIVdXKWAABhiWKl1", "DcC4NwLgmCYBgWwBgAowgAAFGEAA2aAWNcp4AABh6EkV", "N6DQ6DQsLAwWwBgApQ0oABs8A4p4AABhSkkU", "GgAASkGYJgegAODgFz8AAhCAjAMEx4AABg4tnz",
  "2xZgmByAA4SAQAAhGAjAMEwAYNnS", "DbCwegAOFgFz8AAhKAmBhYAXNnx", "BthYOQAHDQDOCmBhYAXtnQ", "0AAcPAK2MADh4BMHDGhAG2QCAXJmv",
  "NIgVihGhAG2wCAVpmu", "GrAsF0CnAATDkt", "G2YAVnlM", "bIATklL",
  "BogQATEjq", "ZgGZgGOBnQH8BYEYOEo4YCdpFateYzClJpXto1", "aGBLgGTAUwHMFwTBOGAnaRWI9eYzClJpZwpU", "BowTQGWBYaFhGAnaRWI9eYzClJo4MpT"]

private def bank151 : Array String := #[
  "GowAMBYFQEwI4AQBhXsoS", "FwXAsHHMBgYcKBhOWNAAQBiZyqV", "G1gVgCgLgGGgMCWNAAQBh5Jp0", "alAJQEJYAASx0NAAQBhWGpT",
  "BjY8wCYCmA6SnwABIh2CcMKAAQBiaSp1", "Dc89gLAsPCMKAAQBh5Np0", "BMBMCEWNUvPACVCxqlh4ASoYwCgUEAA4QBiVmm1", "MwDMAuBmAWAMG5gKeEgAQBiYrm1",
  "BsBsBoN2A4DAwV2BSQAAQBh4Lm1", "GowCMBCWAAEjBBgLAlmAAABOhyQAAQBhZspU", "GpgJgQlgABJQQwOLDlQQBg2KpT", "GwjgABJwXFLAKAQBg1GmS",
  "qwDqwDrA7gxoDUHgeCcJQQSAABh3ooV", "3NjjApwDTAxgWA4IQSAABhZspU", "BqecwVQGYOChSAABg2KpT", "BqYFwDASpgSAABg4qmS",
  "FGec4AAJSWBYeBE444AABh2sp1", "Mzoxqlx4ASRmCVGNUuh4AVkwcErSPgAABiYNqV", "bnnKAACWMwKmDgkoPgAABh6MpV", "DWNUsPACRDCLGqXngBIhTAuAYBgY1Sw8AJCCmAPgAABhZrm0",
  "pAAAUmVMAACksapYeAEmGEWNUvPACTCsGgYGDGqWHgBIwVgUAAABg5rm1", "aqAABKhhHAACVCmBcAwDAAABJQUwBAAABg5KmU", "NY1Sw8AJcMIsapeeAEuFYNAwMGNUsPACTgrAAZLmz", "GiKsGgYGEirAAYKmS",
  "CgdAawLAMGdAdQZgYULB4IdpLAgYBkXLp1", "bNBAAVlk5NUth4AVnoNDADAvC8ENQ0AYBjXso1", "NRgAwPBGADAmCYMENQ0AYBi3ooU", "BKA7mBKA2gzCoCgpBDUo4AYBj2qqV",
  "DbIDZA9QGQOoBgkEwBDUo4AYBjYLm0", "EcAwAACkzAjgG6ArgGAAAUxaBFLEOw4AYBj3toV", "a4K1A4NgNgQiYAAUIVgrEOw4AYBjZvo0", "BoDWgMAAApKwJga0BqGYGFCwCBDkI4AYBj3Lp1"]

private def bank152 : Array String := #[
  "BRFwAAAKEOuDYDYFCJgABShWCEKO8IuCvxkegZhoaPo1", "DdaGWh4HgoRMAAKcLhKO8IuCvxkegZhn3uo0", "GwjOyAApLJwjJql+eAFJCCETAACkynCLGqX54AUl4HgoRMAAKCC4SjvWCvxkegZhm6Po1", "DWwjOyAAoiycIyapfngBREIIRMAAKIynCLGqX54AUReB4KETAAChguCjvWCvxkegZhm3mo0",
  "DYRnZAAUxZOEZNUvzwApjCJgABSYRMAAKYynCLGqX54AUxeB4KETAACiguF4o7wyCvxkegZhn4Po1", "DWzggAKELJyapeHgBQhVJZTY1S8PAChC8DwTiuEo7wyCvxkegZhnYvoU", "2sCsCYDAAACXg1gw7wyCvxkegZhm2plz", "NrArAmAwCFrBjwyCvxkegZhmWJlS",
  "a4XgPAMAwZgyCvxkegZhl4Inx", "bRkEgYGCCvxkegZhk0Enw", "DZgMFBQYvxkegZhkSkkP", "2YDDw8BkegZhjTEju",
  "bcYegZhiVJlt", "bcYZhhVplM", "OGGAYMBpgwGGB3MMY4ox5Ag4KBkWKp1", "BuGAYMBpgwGGB3MMYox5Ag4KBj2Jl0",
  "NAwD2A+ADA2wFgWAwOCgx5Ag4KBjUllT", "GA/BEAYN4HBwYYVMBgBOVAiYgDCGzHkCGgBjaFp1", "DQYD8EQHgcHBhhUwGAE0VAiYgDGGzHkCGgBjXlp0", "NPAcDwHwLgcHBSwGAE8daDHkCGgBizBiz",
  "DQYAGArYHkCGgBiYMoy", "CgYoH8Cb4FhYTDGOMssA4KBjXpl1", "NPgD4DYH4B+AbAWBYDA4KDLJAg4KBjUllU", "CICIHhCBCA8Dg4MMKoAYAUlQoIAxQdMskCGgBjTFqV",
  "Bp4B4Dg+A+BcDg4KWAYAURVoMskCGgBizBi0", "NAAAkwvgwABJhBgAYCtgskCGgBiZMoz", "2lDADArwkCGgBh3soy", "bMEwZCGgBhWomR",
  "GgwAMBWwCGgBhXtnQ", "aGAGBWgBg2lnP", "BwcExQP4PgsJhjLD0jUgKBjZqpV", "BqwZhwH2B2BMEYGDBj0jUgKBjYpl0"]

private def bank153 : Array String := #[
  "1wT+D4LCYYz0tEgKBi3qpT", "b+B8GwbAsBgcFEtEgKBiUllS", "1P4PgsJhjNEgKBh3plx", "BgZKAZKAcofB8FgwxghkjVHeABj1Jl1",
  "GrAsGoFQGCQWBkjVHeABjWqn0", "E+DXDwAFJAAAKT2B2BMDQGBgxIzbN0eABj5JlV", "Nnwa5Sx7ACiKlgGAFEfg+CwoYYwzbN0eABjZpl0", "lNS8DACkqWAYAUmfBrlLHsAKYqWAYAUx+D4LBhjHGSN0eABjVJl1",
  "Bsp4AAFEVZ8GuHgAKEJL8HwWDDGGSN0eABi1plU", "b+B8GwbAsBgYKiDACPCcHERAGZAyN0eABiZFoz", "0EAIPDwcGGFRBgBEQVCIgDNgd0eABhzFoy", "N+DwcHCoFLBgBEwTFo0eABhTBix",
  "a2A2BSweABg2snQ", "HMB2B+AZ+AZYFw4cI56SQKBkWknV", "EwcUBxQGxgABBHYLCgjXDhHPGAKBj5tnV", "GpYBpYBtgbh8FgMGwxjhHPGAKBjXKp0",
  "HubKMH4ACkvc2MoPwAFJ+AAAApLnhgAFJ+CwmGMcI4YAKBi6Jl1", "Ne5sowfgAKIvc2MoPwAFEfgV+CwmGMcI4YAKBi3Jl0", "Bv4H4GwfB8GwLAYHBQI4YAKBiUllT", "CACB4BAEHg4MMKmAwAnKgRMQBhoDojkgABiaFp1",
  "BoIAIHgEAQeDgwwqYDACaKhMQBh4DojkgABiTFp0", "BvwfA4eHg4VApYDACeOtAjkgABhzBiz", "DXQwACCgtgNgUYYAB8wMsDkgABhYsoS", "a6GAAQcF4HgmshwAH1A0gABg2FoR",
  "Nc/AAISDIowDBkAWomQ", "BrwPBZCzgAXMmv", "BshIVQAWImu", "BpgYIAUFmN",
  "GqCgwATkkM", "BwMFguBYEwOuDgQYZlj5xiHDhmaRp1", "NcDBYLgWCuDgQYZlj5xiHDhmYsp0", "BqbgXAMAwREAZiYZlj5xiHDhl0noz"]

private def bank154 : Array String := #[
  "CYA2guw3AuAwMLA4JBCj3QEABj4loV", "DXBhYLgWBMDkGK4BCj3QEABjYnp0", "RAGEQBrQHwmAWAcCgiW6HgQBj0GmV", "kAwkA1wOoFChgw2UES3QEABjWomV",
  "DSwNdwHAsC4BgGAAABNhyIgDBBES3QEABi5no0", "acHQUHBoGBhSpEQBhgy3QEABiYHoz", "DTCmDQY3QEABh2plS", "G0TAYaAADHBEABgzEjx",
  "C7MA7MAzg6LvLQISRwBYSBiaQp1", "DbswDswDODovLQISRwBYSBiYLp0", "LZAZAuBwsLBiuDPSAMASBiZQp1", "XAXA3A3AsFguAwMFgODYCAM9AfSGAASBiZloV",
  "GrgJgDAmAAACLDrLAYSGAASBh5Km0", "BrQdB0HDhoMMOChAQBgEAmAASBhTFoT", "asBgsAAAI8M4MSBg2Kmy", "BsG4MwHOB9A4MwHoMMGGoQEAYFAOiuKAIABizFoV",
  "WAYLgWDTCL5qQAiYNYCwaaKAIABiaPp1", "NcDDQcGIvmpACKg3A4aKAIABh3sp0", "aWBuA0BYFwDBF6gAIuDjxAGNAqAIABhXHnz", "UmEgBJhjMSAEZBSL5qQAjINwDAqYSAEmGYgDHgT04AABh0np0",
  "DhYMWFwOEgxXBlgtCABQBi5sqV", "LA3A3cB81AAE8SwLgGAYAAACiOTEAZMDo04AABh6Hp1", "NODoOgfNQABMhODQMDDVJiAMqB04AABhYHp0", "aYPioAAmwsswGAAAEjBAAZcC4AABgzEjz",
  "NiIACIwNF6gAIjAzBYKKwAWplS", "BowFCxgcEAXrnR", "14LBioKg4AAYbAIgATBiw", "GzChIAWrnP",
  "G1AMFQAUolu", "BthwoYAUnlN", "awKCowKAVkkM", "aBoJgSBIKQGAYGwAMlB0Y4+rtbSI9JKBoaIm1"]

private def bank155 : Array String := #[
  "B8HwSAYAYGhAoJYeM8sDJxkBqBl3MqV", "1kBkCoIQIQCwCwCgM8sDJxkBqBlTmnU", "XA1wOYBwMcDGAYGQAMITkRnlgVGYBqBmaImV", "B+B+AWALACwGzBMBYGiM8sCo3sBqBmXHqV",
  "egegfBaBaA8AwQ6M8sCo3sBqBmXNqV", "HwfA4XBcG+BhK+M8sCo3sBqBl3MqV", "NXAXAmB8B8AYBgmBlM8sCo3sBqBlWnnU", "0DQWEQRAAAAUljQMACkmBhYAAAFKFwgDFwEzywMnsBqBk6HnV",
  "DWgaCwiCIFTAwsOVwgDGQEzywMnsBqBk2HnU", "NWBYDCYJgjgOBS46AMcHywMnsBqBkZKoz", "DXBwYsLCUFBS46AMkGwMnsBqBj1Goy", "1QqCoDBS8AGWDQMnsBqBjUllR",
  "NMJgmCAAZoLgwMnsBqBjXplw", "axYWEAAzwaHsBqBiUklv", "NsAAGSgJqBhTEju", "D4DsA3A7AOwsAwNi0McMDpoABi6Rp1",
  "N+A7ANwOwDsLBi0McMDpoABi4rp0", "1cAMDWAMDXANAMDgMDpoABiTFoz", "DYC4AYGsAYGYGComADiE4AAAE5kEpRpoABjZlo1", "+A7ANwOwDsLAMDYt4yRxRpoABi6Rp1",
  "NCA+A6D4D44GDyIRxRpoABiYop0", "a0AwbgMG0DDComADuFQJYiAMogFRpoABh2Foz", "BowLAsEcBhpoABhWqny", "B8HwXA4XBYWHgxaEhhgbAABi4kqV",
  "auAuA+AsD4BoBoBgcBhgbAABiTFo0", "EwegegNgAAASxbAqAYBgbAAy4GiQxT7AABi4om1", "GrgLgPgLA+AYGComADpBOBUxT7AABiWlo0", "DQNBEDhEAAABSWNAwAKSwwqJgA6wVAAAApjEQBl0AmKLAABh6Fo1",
  "1oGgiBwiBVhhUTAB2gqBLEQBl8AmKLAABh2Fo0", "aMCwLAAABLhY0MACXDHAYKLAABhZKnz", "NMHBwEWUGLAABg2Kny", "BtgxYVBUClmADhgQAGZQCwATBix"]

private def bank156 : Array String := #[
  "DZgmBgABgoCpZgA4oFgZC/iRhRkXJlw", "G1BUAwUC/iRhRjUnlP", "DbCwwABhICpZgA5IGRhRh0klu", "QwGpgHkoCwfFhYRlIAwsB08IUcBQBjYspV",
  "BwPGAGCsCsC4NDAMNPODQABiZQo1", "2UD2BYFgzz42MvODQABh3rp0", "G9gVgNBx8ZgYPEAYiAuDQABhVmnz", "NMLguDQGBjQABg4Joy",
  "3QjAjA2DQABg3GoR", "BGBxgbgsFGefGxxCGeCgABiXrqV", "GuDg2Bx8ZgYPEAYyAmeCgABh1mn0", "GlwAcAHABgTBeCgABhZQoz",
  "BpoAoAoAwWCgABg4Eoy", "FwXAjAVgVgUm56l+YASkMCbnqXzACLCYaCGA8ABiaPp1", "DdDQTAuC4Bgm56l8wAjQsCGA8ABh3rp0", "BqYCYEYEYGwGA8ABhVmnz",
  "FhYTBxmx5mGhwigKABxiaPp1", "G2FhMHGbHmYQigKABxiXmp0", "GswDMAuAMAwaqBoABhWrnz", "BRDAYgE5mhgMQCcrwC8BGAxoMACc2DBAGVgKls0AZWAsgAZWAqCKABoBiUEmV",
  "zzPAzwO4GNBgATRjAwZAAy0BY1QQwAABh2omV", "1mAZgFwAAAE8WNBgATxGAYAAAE6F4gDLwEQwAABhZrn0", "1sBsBoCUwMOV4gDMQEwAABg2Lnz", "BtgmAmA4swAAAj4JgAYuoS",
  "G8LAsFgEKwAXKoR", "GlgFgPAAVGnQ", "DAMDAMGA4MA02QMwlPJCIW3VABk3GoV", "2RgDIwDxgPGA4wvJCIW3VABkZspU",
  "2TAMmA8wOYpCIW3VABj2KpT", "ayABn4CYCIW3VABjWomS", "C3ADjgPOwnPJCZq2mABk3NoV", "YHeYMB7wYFgc55IRC2mABkXKoV"]

private def bank157 : Array String := #[
  "1LAPLAOWAywPwywMsDRQ8uRdBoABiZMp0", "NlgMsD7A9g9g9g7JdBoABh2IpT", "G9gewbKYGDIAGCQCxoABg0EmS", "1gGmBpgfwYIHZmFYYABoBh2rp1",
  "aqgGqgGlAYoH8GYKEYABoBhXMoU", "34P4P8DAAAljMFhoBg3Imz", "MAwYDygPKA9QNMwUIxIAFABh3KoV", "bsHsH2BuGTFIAFABhWKp0",
  "NuC4DgGBkADCoBMFABg2omT", "kwD2D2DKQDyoBAAnLE4oEgABh3NqV", "NKQDKQDAAAkIIwGDGoEgABhXIm0", "CQkAAAJGCAAAniYIpICgABh3Im1",
  "M89QPUD6DAAAKI6YUSngAABhXNoV", "BtwXBqcAAACbCMAwMgAYfAJgAAAmIPgAABg5omU", "boaChSmBgyABiEAsGKAYImT", "NDgOxWBgGBz1LzACDQLxAGIwCAYrny",
  "NFA8MDBz1LzACDwLxAGJQCAWrnx", "BowDBEKAWqnQ", "BuAPoNcDc+aFLZ+gEJmhhiAQl02NUv8AITNjXAAhM2SAMUgHgQsBhoBiaMp1", "Bo3AH0G56l5gBBEAAIIuaials/QCCLUTY4gEEWwAMVgHgQsBhoBiYIm0",
  "DXPkhS2foBDGKGGIBDGCGGIBDFz2NUv8AIYsaYAEMWCAMWgFS2aAMWgFkADFoBsBhoBh0EmT", "F7AGOwBuepeYAQIQAAgQiGYGDYAGLwCwxoMACcuAbgEABiZom1", "a57GqX+AEGFjTAAgwqGyABjEAmAAACaJgbgEABiYomU", "Bt7AGOwBuepeYAQoQAAhQmBg2ABjMAsMaDAAnibgEABh2Imz",
  "DJgB7BkwH5gG6bGqX+AEOGbGuABDhmJwQsFlABi3Mp1", "DzAGAAAmjmBuexql/gBAQWNMACAg6MAwMgAY3AJgAAAmwuCFgEABiZomV", "a9gGxoMACeOwbnqXmAEDBAACBgmBg2ABjkAsMaDAAnQiFgEABh2Im0", "a9gGS7Buexql/gBBQWNMACCgmBgyABjsAsctgEABhWomT",
  "Nc9S8wAg4Lnsapf4AQcEYBgc9S8wAgOAvEAY9ANgEABhYrny", "DoP0D6Dc9S8wAhIIAAQkFzUUUtn6AQkFqKMcQCEgtgAY/APHjBELBhoBj4Im1", "Nc+aFLZ+gELBkhhiAQsFz4oUtn6AQsGCGGIBCwXPY1S/wAhYLGmABCwWCAMggFS2aAMggFkADIIBMHQBhoBi0EmU", "FHmB8wHmBwlgABLGDGuABDQYEABDQTC8YKg4EABjXMoV"]

private def bank158 : Array String := #[
  "aoKDnsapf4AQ8FjTAAh4NGMDIAGRQCYKqeeRmIAYBkYImU", "BKMJuexql/+AFJhJjVMACkynCLnsapf/gBSWNAwAKS56l5gBAIEAAIBAmBg2ABkcAsMaBgAUx8p55OIAYBkWIm1", "DZRhNz1L/MAKIwkoAAURlOEXPUv8wAoiq57GqX+AEBgWNMACAwJgYMgAZJALBKp55OIAYBj2omU", "bKAACXDCWAAEuFz1LzACBQLnsapf4AQKBGAYHPUvMAIKgLxAGSwD55OIAYBjYrnz",
  "GiKAAEDgWNMACBwIwDAAAEFwFS3aAMmgF5OIAYBi4KnS", "1z1LzACCQLnsapf4AQSBMDBz1LzACDIC8QBk8AuIAYBh4Lnx", "asKYGDYKpbtAGUQCYBg2KnQ", "JvivMAITJ8V5gBCYPivMAIS18kRWz9AITFkgDKYBjAAymAVRMAHCwDEQBlMAuacBoBiVpoz",
  "BduAduAYMB4rgGmBpmDweSaWEPBoBjZxqV", "bwrgGrgHicBmEhaWEPBoBi4op0", "Hh4AQGBAcwTBYKOLoPBoBjXom1", "B4eBhswTBYKKPoPBoBjYMpV",
  "QEGNVsLCTJAGXQDwppoPBoBi3MpV", "BpwJwGSpwGMAAACdCMAwOERAGXwDpoPBoBiZro0", "GqCoGqBmHKYGFERAGYQDoPBoBh3roz", "NfGSGaxAJy10YPkhS2f9AJy2SGQxAJy2EXPkhS2f9AJzMEwSZIAzGAbCVFNABoBi6MpV",
  "18VAAE0XRg9S3mAE0QAAE0YRc9S3mAE0ZgmBsADMoBsPFNABoBiZom1", "BrXxkhmsQCeLXRg+SFLZ/0Ani2SGQxAJ4thFz5IUtn/QCeNhYSZIAzOAeFNABoBh5spU", "18VAAEyF0YPUt5gBMhJbCwbAAzSAeNABoBhXImz", "BpYFgWBYMEAZrAKls0AZrALIAGawDoBg0EmS",
  "BzAPuA/g+4Dy+GFAwkcPwoFABjZEqV", "BovAHmBmBxYTh+LElABjXMpU", "EMAYGAeHAHhwBym6DG64AFJxwDMFCkcMLElABjYKp1", "DYMA8OAPDgDVxwDMFCcMLElABi3KpU",
  "3HAPHANBgHAMLElABiWqoT", "NzgPOA0GA4LElABh2KnS", "CdHQY3LgAVobw4A7w4A+wMYEcXQElABi2KnV", "DbzgPOA/QMAACSMoRABBYEYDgUuGgDPYBcXQElABi5KoU",
  "UhEAEGgZwiACDQIAABSQAAJYwgAZ9AKoGADmoBUuGgDPoB0kDElABi1JoV", "C7AAAKI6geoGAABIh0wMFBS4aAM/gFTTQElABi3KoV", "DXg1eBiSAAEmGMLTQElABiZtpU", "2QkMkgABKhmLQElABh4NpT"]

private def bank159 : Array String := #[
  "a4crgMDYAGAoAmElABhWImy", "OYBuwGUgGmUgHlMIACUsQgQQseABi3Mp1", "G7BlIBlIBp5OhJq4AEkWIQQseABiYNpU", "NOA4AAAJYjAMBgAABIIEQseABh3ImT",
  "pCIAIdAzhEAEOgZQiACHQIAACcwgAYGgCqBgA6KAVLhoAwNAGQMeABh1JoU", "wcyAcyAd9Bwi56lvMAJowi56lnmAFJMDBQiIAwPAGwwQLeABi3ro1", "2ZAOZAMGA+gwAAE8VTAwUFLhoAwRAEwQLeABiXKoU", "TTEBB9CgACk1AgAJcLEYZ40eABi3MqV",
  "DKA84DzgPQAAE2EAAAoQjAcClw0AYKgDpTNAeABi5qoV", "bKbAAArOoHqBqgAAJ0IAABRhMDBQUuGgDBcATDNAeABiaKoV", "a+JQABQhJQAAJKCMAwGAAAEngTNAeABh3ImU", "1wEVwAAAk4IwDA2ABg2AJgxoYAEogdAeABhZImz",
  "2iiRTAwbAAwdAFhjQwAJTA+ABg4Imy", "PcA9ID0gOD3SUvzACUukoABKTCkPyqAFABjXspV", "N8gPkD5A4Rc9S/MAJIwW6Sn+YASRGBQeIAwhAHTyqAFABi5Ln1", "2jKAxg8oDg90WNUv/ACWMHuipfmAEsegzAwiIAwjAHyqAFABiVmo0",
  "BKb4sb1gAUmU3Rg9jVL/8AKTKbG4YAFJlOEXPY1S//ACkwe6bGqX/gBIhdNjVwAJEMxKKAFABh6Np1", "Br4lAAFEXRg9SzzACiKsHukpfmAEmF0lAAJMMxKKAFABh3MpU", "Qe6LGqX/gBKhdBjVwAJUMIuexql/4ASoWNDAAlQgAAFJGAYGwAMKQBMGNDAAl8CYpYAABh5om1", "Ng90VL8wAlwugoABLhhFz1L8wAlwgAAS4VRgGBkADCsATAAACQICpYAABhZImU",
  "DYPdFjVL/wAkILoMauABIQYRc9jVL/wAkILGhgASEEwMGwAMLQBYY0MACQYDYAABg2Imz", "DYPdFS/MAJGC6CgAEjBhFz1L8wAkYJimBgyABheALAoKAWomS", "DZgmAAAIQgIADDEAVLMAHaQCwAXplx", "bMEwRgql4AMMwBAAHawCwAXJlQ",
  "OBEBSAFgGwwqJgA4VAFoEiIAzXAFxRy1KOreNBRmWFo1", "3sDsBRy1KOreNBRlzmoU", "FYA74DL4AwsA3ALANhhUTABwyAJQREAZtgC4o5fqvreNBRmTFo1", "NzgE4BQGAYFQMAHcwCqo5fqvreNBRl2noU",
  "C0AZgbAbAnAacBlgVAIACksK4pqbUvreNBRm5wqV", "BrB4HgqBqgZwHBUAgAKI44pqbUvreNBRmZQqV", "bnAJwGrGgYAFMRgGBUDAB3kAwEAZCgCpqbUvreNBRl4noU", "GoCoAAABSQAAChCxoGABQhMDBUDAB3sAgAAFKGAgDIcAVHLUvreNBRlaHoV"]

private def bank160 : Array String := #[
  "bqAqAqymBgqBgA76AeWAgDIkAbGABhWHoU", "NjAjAKAoLGABhVmnz", "XA+Bw+DgXAokEsPAHuBQBiYMqV", "aYBBGBGBsHyGABhzmoU",
  "WmAYTBxcG1AYoGxGALSGABiXmp1", "vAWHbAfgvAaMAwKgYAOBwBAAAKIwEAZJgD4ASGABh6HoV", "NZA47wMQZAMDBUDABwSAOsBAGSoAyGABhWHoU", "auAsBYAwDBSyGABhWrnz",
  "YGAQRgRgFBoAkGABhzmoV", "BeAXgPwFDwGAYFQMAHB4A74A4GABh2noV", "DIDIAIAhrGgMACsmBgqBgA4RAFWAgDJ0AXAAGABhYnoV", "Bq4CwFgAAAJkLGgwAJkIwDAAAAmoLxAGLYAmABg5rn0",
  "GtA4HAymBg4rxAGLoAmABg2Lnz", "aWAWAUBQGABg1GnS", "VgDWsANoB4Do0GgawDMDBUDABwyAMBAGUoAmDwWEABiTmoV", "NmCUC4LwWEABh3NpU",
  "BYAYBmEwSm56l5mAFJ4cCIwAWEABh3rp1", "BoGAZhMCvDgRWEABhXKpU", "JTc9S2ZgBUIGcqOepfMwAqECcEhkBYDJUc+al83ACoQJQPBoAsEABhzmoV", "DcDcBcBwuBcC0DGAYFQMAHEYAwEAZXgDIHgEABh4noV",
  "HQdA0G0aDQGBgqBgA4lAFWAgDLEAZAAEABhWHoV", "aDgGWB3ASsDAMDnqWZgBIQXiAMbwBEABg5rn0", "GhQGcHoYYGDnqWZgBIwXiAMcQBEABg2rnz", "NcLgGAYFFEABg2qnS",
  "UWBYBGRzCAAlPgRKDY4AABiXup1", "BhhMCcqOepdMwArLn0Us7ACSLgl5zAAABh3sqV", "DTCYE01ZBAASxcEnDAAABhaOpV", "a4XA56lmYASIXPY1Sz8AJEIwDA56lmYAS0F4gDHsATAAABg5rn0",
  "pAAAUmVMAACk0aDnqWZgBJhc9jVLPwAkwmBg56lmYAS8F4gDH0ATFAAABhZrn1", "DVXC4AAAJULGhgASoRgGAAACQQKlu0AY/gCAZKnU", "DaNBz1LMwAlwuexqln4AS4TAwc9SzMAJDAvEAZAgCAZLnz", "bRoCKYGBQqlu0AZBgCAWKnS"]

private def bank161 : Array String := #[
  "PAOBYBwBwDAwuDIiAME4AbAE/QABiXlo1", "GQBA6REAArNQaWAWAUBhYAjQABhzmoV", "aiAEFAQaGggwDA8QBkSAIjQABhYrn0", "PnEAAUl05PUvMwApIAABSZTc9S8zACkyEgwwqJgA5rAHQSIgDBaAHQABg6Fo1",
  "GvnEAAURdOT1LzMAKIqyEgwwqJgA5tAHQSIgDBeAHQABg3Fo0", "BQtAaAoLQMwEGBwAVB5QBi4KnV", "bEGwXBEAwDAyABkiAKCoFABh2omU", "FoDQTBaA0EnuopeZgBSXURAAKTLYAoFABiYNqV",
  "LgcDC4HDZPdRS8zACiLqIgAFEYQAoFABh4HqV", "BsnumpeZgBTF0kQACmJQSm56l5mAFMdRgGBUDAByeALKoFABhWnoU", "eAYKgeCYFwKAIAFJj9YFgABiXtqV", "FwbIFBIDAMCoGADlMAQAACnCdgFgABh2noV",
  "PmiAAKy6cnqWzMAKyMGym56lszACsvA8EtgFgABh4NqV", "D5ogACqLpyepbMwAqiYarISFQBAAoQ1gFgABhXNqV", "bkEgoZBIMowDA2ABlCANgABg4Im0", "Q0PDYFBQwwMMmIAyjAEQAOgABh5Lp1",
  "BuhsHgoKGGBhily0AZSgCOgABhZqpU", "C0BoDC0CQfSIAApNQCAApjQQAApisgGgABh4NqV", "LgcDC4KNfSIAAojUAgAKELHgGgABhYMqV", "GvnEAAUxUNWVjQMACjCMAweLAQBneAOgABg3HoU",
  "DIJAwyCQk91FLzMAKS6iIABSagEABShoIAAUoVcAAABhYNqV", "LgcGLgcNk91FLzMAKIuoiAAURqAQAFOHLAEAABhYMqV", "bJ7pqXmYAUxdJEAApjKbnqXmYAUx1EVjQMACggjAMCoGADmkAYCAM9QBEAABg4noU", "CT3TUvMwAoQukiAAUIQAACkym56l5mAFCEAAAoQgAAFDBY0DAAoYJgYKgYAOawBAAAKHAwEAZ7gCAaHoV",
  "BsnumpeZgBRhdJEAAowqym56l5mAFGFlUUwMFQMAHNoApCwEAZ8gCAWHoU", "DYwmCYAAAJVAgAMtwBUswAc3gCwAXplz", "GxhMEwXCqXgAy5AEAAc4gCwAXJlS", "bYMVBUClmADpsAQAB02AIADC6AEAAICQCATBix",
  "NmAwUswAc6gCAAOdQBAAYAQAiwKATEjw", "NsLAABl+AKlmADncAVLMAHT4A4AVJlv", "NsLBS8AGYIAvIC0IC4AVplO", "GgAMwwBUvABmGALAADAOAEABhlACAWEkN"]

private def bank162 : Array String := #[
  "G4oC4CQCmcAqiGXJi1EkM", "1wABTLAClAQg2AAmXJh1Dkr", "BYGPAY8B+FhYfBCDCh4SwTQQYBj6In1", "GlgY8B+FhYfBCDCh4SwTQQYBj4on0",
  "0wzD8LBwngpASwTQQYBjWsnT", "NguYGNgo4WA4Jy2g6fAYBj4tqV", "1oJgmBoAAAE0XAYFgsJY6fAYBj3rm0", "eF3MBhsCwUCAAKScEoNhLBPAYBkWrqV",
  "BswTAqAAAmQuAwLAwNhLBPAYBj5rm0", "pNhYAAAFMXThAAKSAAAmw0GDhlhLBPAYBjaLm1", "arYWBKAAAnQ0GDhlhLBPAYBjXLm0", "DXwHwFwHg5YwwwhLBPAYBi3FmT",
  "NODcBMC4FgGDLBPAYBiYqoS", "1Q6BYNBwMBPAYBh1EoR", "DawNwIoPAYBhVplQ", "G2gDAgwIYBg0kkP",
  "BNgGeAWB2BYBwLBYdlvTqQgWBkaQp1", "Bs2AZ4BYHYFgHAsFlvTqQgWBkXko0", "G9gdgKwEwNgWD4KAB+NvTqQgWBj3qoT", "NMA9gwGAMjAOMDqDPQDMMYHLJD5yQgWBk4Ep1",
  "RgD2sCMDGCMAAABNGYNgGDcst5yQgWBkZvoV", "DRMA7gmDMJghFgABPGw8DDst5yQgWBj4Po0", "0TAO4JgzCYCWw8DDt5yQgWBjYvoT", "Bu4G4GwRhYGF5yQgWBi3FmS",
  "C0DXAXA+CQgAEp8JBAB5g2BwOKS85o0WBkXLpV", "bNbRoAJI/B8H4C2hQASRbIYACSK2qAB6ghgKS85o0WBj1mm0", "BaB5gZgJgWgchAAJYrBIIAPcEYJgcEOXnLAWBkWrpV", "BuQeYGYCYGQbZDAASIVgk1IAPkEYJgEOXnLAWBj5Lm0",
  "BScwMwEwGyGAAkwrBJqQAfYIwAAAFMZg8FSXnLAWBkZrm1", "N2DYFgVkIABKhcJBAB+gmDZIQAFCGwFSXnLAWBj3LpU", "NkhAAUnYNgWBzZyxgAKSAAAUxkIABLhcJBAB/gmDZIQAFGFxSXnLAWBj1kpV", "aqS7BsCwNkMABIQXCTUgA8IEwpbBSXnLAWBjXLm0"]

private def bank163 : Array String := #[
  "GyEAAkYO4G4GwNkMABIwYwsDClopkAWBjXFmT", "GrAsC4CiwAAeUC8FopkAWBi2mly", "1MDMAYPgMIPUADzgZkAWBh4Knx", "asGwGAQMWBg1Gnw",
  "PgMDQE1Bwk5uQAesCYOGaOeYJaABjXrm1", "aWAWBMEwNA6A5+gaABiWEpU", "BowVASASAyAsEnRAB7wIwJ+gaABh2LnT", "DBrAmnsGawGDDhaw9AaABi5Gp1",
  "BrhppiDhJzcgA+YEwoyw9AaABiYrm0", "NmDPNYJsDU9AaABh3MpT", "WDMJgmCkAACctwGsChlrQdAaABi3LqV", "DagbgNuA1gk6IAPyBGBhjQdAaABiWLnU",
  "B6B6AAAAUksD8D8BbVAA/YEMBTzQBkgBi1mm1", "dgdgKGeawSc3IAP6BGBhTyQB6ABi3Lm1", "+D4AAACmKaeuEnNyAD/gTBXFPNAaABiYrm1", "NmDPMAABOhJVgmwIAABMwfNAaABh5spU",
  "DbBNPlcJ4JRdAaABhWspT", "BrwLgLgRhhhaABg3FmS", "DYFgFAFA2A4HBYDBjw1JAPABi5mqV", "DZgLALAmAAACSLQOgGFJAPABiWEnV",
  "NaCwKAoGgmIABLFwnglJAPABh3Mp0", "LATAM8DcLATANoKQ2KM1JB4ABiaIo1", "BuoCoBHqBWAqAME3P0ADzwEg1JB4ABiXKn0", "qCYAAACk1BMQACVCsDYE6cIABTER1JB4ABi4Mp1",
  "TBoAABRGYgAEuFYJsB04QAChDq1JB4ABi5Mp1", "2wVAAAKYzEAAkILhPBOnCAAUYZFJB4ABiWsp1", "GktQTBUAAAEjBWBsCpVJB4ABh3snU", "HQTA+AwABSQAACkgAASUFYJsAAAApwmPLIAABiZMnV",
  "Btg58JzgAFEXThAAKIhBMQACTguE8E6cIABQQfLIAABh2sp0", "dOEAApNg58JzgAFMXThAAKYubOWMABSZiAASkFwngnThAAKGDIpIAABh3Mp1", "DVbB8BgAChCStkhAAURAAAlYLhPBKKpIAABhZsnU", "2QgAEtBeBcBcBshgAJaDGGGFIAABg3FmT"]

private def bank164 : Array String := #[
  "NmBcBcDxYAAPjAXgvUGoVBqhRk2mly", "20AYEYAACHQKGoVBqhRj0kkR", "G1gfBAAB84D8LGoVBqhRj3plQ", "DbgCCpBYVBqhRi0olP",
  "BswjFqhRh2lmO", "bSFqhRh1Glt", "DSgWY6E/AWLAIAFiwDqhRhzhis", "Ng2BYFDqDYMHCcMEEAIABh6Pp1",
  "Ddg2BYFDYMHCcMEEAIABh3tp0", "1YFgXAqDMBgRiwEAIABhWHnz", "G2EwaYAwDAcEIABg4qoS", "BdwfBjB8OHgYGGOCSoAABiWsp1",
  "axAXWBbAZQFA2AMAkmIAABiZNnU", "BpgXAbgBIBzAcFcEmIAABh3Lmz", "GwLA8DIEwgAE5MDC4UGIAABh6Sp1", "G7AsDwMgTCAATRMDC4UGIAABh5Gp0",
  "BqwTBqYSIAAlQmIAABhUnpT", "NcA2ORAAEuHXANMDcIw2NiQSzVBYABi3lmV", "Bph2ADAGuAmAMAwHBWaIAABh4qoU", "sCwSIAAkYMKAewGFgYWKSDBoABiXlmV",
  "UBAAKI0nCAAURMNwFwNmCOCuBSQIAABh3Lm1", "DVgXAmDUwkQABJwRgAAATYWLCQIAABhZnpU", "a4NBYMSIAAlIJhS5wIAABg3HpT", "a0EwWKsCPAwATEjy",
  "BvQWBgYKEAXqoR", "BswbAYWEAUolQ", "IoDigNYLBYNMDOCsLQsZ4G9iAWBkWHqV", "a2A2AWAcBgsBhYZ4G9iAWBj3lmU",
  "oEAAUl4HgOBQdQMAApMw4MSaM8DffAWBkXlmV", "a+A+AmBMCvhTBOBngb6AWBjXLm0", "GlgJgWAwUwWHgb6AWBi5Qoz", "BpwLBwYVgb6AWBiYGoy"]

private def bank165 : Array String := #[
  "I4DjgNwEOBwN4DAwsHPABeABiXtp1", "N+C4LgmBgsCLAUPABeABh2snU", "DQHaB18AdfAG8DwaFAABAwZBAPeABiUnlV", "NDgMOA5gLAiwFa4BAPeABh3Mn0",
  "BcHcHMBYEWA4UKGIAeABiWsnV", "aHAYcBzAAAAURLAiwAAAChDXBIIAeABh6Mn1", "GigYoHYanBHAy2gIAeABhZsn0", "Bq4C4EweEcFoeABg3Lmz",
  "8BwZA4HAAAAnNYOCCOCACgBiYtnV", "BrYDYCYFwVYOCACgBh5JlU", "eAAAApMZMAAFJeBYNCgAAgMDxIACgBhaJlV", "DXgVeBYNCgAAgUDxIACgBhYplU",
  "GIDSgNKA3DQoEAAmw0PAYGGOGAAgSBiXtqV", "6kEAArMwXBcEwaYI4oAASBh0nlV", "DMA4AcAzg2CYFgGBHJCQWABiYKo1", "OpBAAKy2A2BtwUq5IKAABh4plV",
  "bAjIwAAVnWwLggAAg8DqongAABh6JlV", "DXgjIwAAVRVeDQoAAIRAkrngAABhXJlV", "NmEAAm4K4C4EwTeMAAm4PhHBcvgAABg3Lm0", "BuwbAcEixhcBhYAXlmT",
  "bMGwGFhQBACFwJgsKAYooS", "Bth4McUAQAhkCwAUEoR", "a8CwDAibC4AUkkQ", "GzGgxIAXFmP",
  "BohKEAVkmu", "GoYGEATFlt", "Bogsx0J+AvmAVLMdCfwGUgIAF8wCAVhis", "CgRDAcwZ8AcBwLgTjmhEsQioG5GkBn4wp1",
  "BiVIRc++AAVlAYDrAsLDYIwRUBEsQioG5GkBoYqqV", "DVUBgMYOsCwsNglBUBEsQioG5GkBn6QpV", "DdgrA7AmCYCwGBUBEsQioG5GkBnZvo0", "BSAAApMqYAAFJ8Lg+CwsDgywBEsQioG5GkBm5vo1"]

private def bank166 : Array String := #[
  "Gq7BWB2BMEwFgMKKBoABh5OoU", "BvhcHwWFgcGKBoABhZPoz", "b4XB8FhYHBoABg3EoS", "BpwfBLAsFoABg3Nnx",
  "BLAdYGRYIKBzg4Tij2JA4aBj5KqV", "2sDpgzEUexIFABi4MpU", "KSzAcwZMAMAwJgQqKGHgABi6QpV", "G0jJ8PgACiLMBzBkwAwDAmBOKGHgABiZvo1",
  "BurYHYZYBgYLBKGHgABh5wpU", "BrYHYZYBgYLBGHgABhXsoz", "CYAwJgDAuAuBwiwOCSAASBiUkkV", "JgDAmAMC4C4HCLAYOCOAAWBiTEj1",
  "DIMjyDI4giAoK1VwQwAABh1plV", "0AABMhfDAAEVBWAsBMAYBgmBgQwAABhZOoU", "DWUAAEXBWAsBMAYBgmBgwAABg4unz", "Br4YAAjILgcCwGBhYYAXuoS",
  "bYrgcCwGBhYYAYOnx", "BtgsF4eEAXtnQ", "BvDhCAgAWmnP", "NBUFQbAqAsCoFY4xwGx+pYSBlTml1",
  "3IMg1AjAjAQxwGx+pYSBk0nlU", "SCQ9gaBYGgqwUsx0JAPwKSQ4xwGx+pIWBlZGl1", "DcgyDUCMCMBIxwGx+pIWBk0olU", "kNDQ2BoFgaClLMdCQD8CmKlmOhIB+BSXGOA2P1FABk1Gl1",
  "boaGwNAsDQUqSmOA2P1FABkVplU", "bGBGBcEGBmOA2P1FABj5Poz", "GzBMGhDAg2P1FABjXmoy", "JgJgCGIZYFhcCihgNjMFYSBlUnlV",
  "BoMBgwGmBYLAYTwXChgNjMFYSBk5toU", "GhgawcODFIRBgNjMFYSBkYtoT", "sDQHBwcDplAAJzUYQqxw2NRYSBk6Ip1", "BqwNAcHBwOmUAAmjUYqxw2NRYSBk0Ep0"]

private def bank167 : Array String := #[
  "4MgMgBgRowAAUkMCwMJCYk0AASBh1GqV", "GxkwAAURVLAsCwE0AASBhUnlU", "bxw6BQACbCyoiwSBg0kkT", "LA4JAyQNEDAMDDNAAWBiTEj1",
  "DWwEgzLAsCwEjNAAWBh0olU", "DRwEwBwKYFLMdCQH4E8eNAAWBhZGlz", "BsGwXgYwKFgAAAnM4OEo4eCQWBi3spV", "EAECMjAABWdLAsCwHglHACQWBiUolV",
  "ccOgFAAKzqIsBgoIAAWBhzEj1", "aAAAmQxlgAAmQjgJgDgVMClmOhID8CfDwIAAWBhZml0", "GspQLAUFWClmOhID8CYgkWBg4mlz", "R8KBQLAUFSClmOhID8CZgqWY6EgPwJyoKAABhaGl1",
  "bwoFAsBQVIKWY6EgPwJqCpZjoSA/AmioKAABhZml0", "aOAmAOBKGriqAABg4plT", "bAbAjPAABOVgGDiwGDLW4AAYBiYKp1", "DwPBsZ4AAJouBgRwYI44AAYBh3Kp1",
  "cEZYAAJ4gAAJ4jgJgDgVoAACdCAAAnoLlgAABhZplV", "GqEZKWY6E4PwJkKlmOhID8CZCUCwFBSlmOhID8CfgqWY6EgPwJ8NgAABg1Gl0", "GxlgAAmwspQLAUFCKEKAVplT", "bYWFMGZMKAYsny",
  "bxxWCIAWEnx", "0AAPHAYwasx0J/AZuAmE2ABm4CAXFmw", "BpIKigoIASkmP", "NmGrMdCfwGdgLE2ABnYCAWFmu",
  "EWAdDgMB4HeHhOKD4R0eh+R+XPaBpYqp1", "BtDgMB4HeHhKD4R0eh+R+XPaBo4KpU", "LguAAAApJhBgHwD4GGKCIOj0PyPy5oBoZuo1", "bcCphBgHwD4GKCIOj0PyPy5oBn5PoU",
  "BugxDAiBECCIOj0PyPy5oBnYOoz", "BrEMCIEQIOj0PyPy5oBmYvoS", "NiBECQkD0PyPy5oBlWEnR", "jA7BQ3QGgpYMIkK9RoZCdy5oBm4Gl1"]

private def bank168 : Array String := #[
  "0YHwHwDg44sM4UED4G/ABj0npU", "DVwFwOEGBwED4G/ABjUkkT", "Bq4C4HEwGGwUD4G/ABizEjy", "Cw4MMfQDPQDPAMDB4MUXwPjfABj6PoV",
  "2w4MMfQDPAMDB4MUXwPjfABj3qoU", "aWBxTBIBACWKpGOhIH4EscXwPjfABjYupT", "LCwAAATlQzAjPAMDB4MUs8CsjfABkXqo1", "KPg4AAmjN8HAAE0YRYAATR1SzHQkAfgVm8PCfDAAETBUs8COjfABkXtoV",
  "sLCEWAAE8TDVVLMdCQB+BVE8AwMHgxSzwPjfABj4voV", "BoAACZDCLAACZCWBxTBIBACXCqRjoSB+BLhyzwPjfABjZupU", "BrKcBFYSAQAkIKpGOhIH4EhBTwPjfABi4OpT", "NXAXAUsx0JA/AkYJiyEgPjfABiWEnS",
  "b4PBODhaKPjfABiYNnx", "DRCQqKLfABhWknw", "CGA8rADKwDJYA+CQMjqINYNxyQ9IABi0nlV", "3iYPjgjwAxwO8DYMJyQ9IABiZQp0",
  "N5gPw2LCw4yQ9IABh4KpT", "De4D2C8OIIABAh9IABhXMoS", "BgaTAHJgHx2GYZmC4HaOKSBIABiYvp1", "G5MAZMBvB2GYZmC4HaKSBIABh4OpU",
  "DZMAzYDhFz2N/AAljnYKChSBIABhXroz", "BtsBkudgoKFIABg3LoS", "NsEGBHPY3wAIGDIABg2rnx", "DFgDxYA9YDsLD7AxwMYOsDcBg5CwPADhiZvo1",
  "NRMAOmA5gMOLAPMDWCmA7tSwPADhiZOoU", "DcWAPWA7Cw+wMcDGDrA3CwPADhh3koz", "DawOwY44D2DcKwO/ADhhXEoS", "BMCYAAIsKQVBUChRwI4ABi3Gl1",
  "NLAsM3QUsx0Jp+BGhuPCCAAQ8FRwI4ABiXMoU", "xYA9sAxgxcA7CU4Rc9jVLMdCf/8CklwGMGoOBhqFJA4ABiXqo1", "27YDlwDsFa4DcFCYO1JA4ABh3LoU", "BuwLAMDhosGwAAASYZA4ABhUkkT"]

private def bank169 : Array String := #[
  "G7AsEwJxrBsFK4ABgzEjy", "JiYBiYB0wGsGxYGDhMCHAALDhiYOqV", "NmCmA6YDWDaDWBQYnAALDhh3LoU", "uC4JCQAABGwQAACksKCAIADhiXGl1",
  "WFhWB1gbh74OChkoYAADhh3LoV", "0zAMzAP4AAAJMNwVqwYAADhhZplU", "02AzYDCAAACVDoVjhg1plT", "GwORgDkYA1gmAgBLhMDAwpB0AASBiUop1",
  "2YLg7g24DAABEoGYcB0AASBh3Gl0", "CMjkNYOhjyQyOSDrGgAD5BiZoqV", "NpgOmA3AmA2GGJXj0AASBhUEp0", "aTAZMBrAwMDgiwSBg0kkT",
  "XAuDuDbgMAAEWgaYCg4skAAWBh3Gl1", "GqAuAYuAawAAASsEwMDCkAAWBhUolU", "LgLgfBxMDqMb4AEAwGiAAQDAfgfygAABh0EqV", "JgJgNBsFIZigAABh0GqV",
  "KgGKgG4WDDDFQAQApjqrigAABhZoqV", "G7BsCwMDA4IsBKAAAm4KgAABg0kkU", "bsGwLAwiLByyKATEjz", "NODAABHYE4WcGJz2N8ACBoCAYtny",
  "1Q+hajJz2N8ACB4CAWqnx", "bwhgiIKAWLnQ", "LAYUKwNjzODzgOcUUMsaABjZGqV", "FQbBAAIIwUsx0JT8CCMFmOhIfgQR8PCAQAQRggAEFQFywMsaABi3MoV",
  "BvGRQGm57GyWY6E/+BDEwMHPY2XwAQxywMsaABiYPpU", "GuB4HxxWY6Eh+BAhmCYIhABAhYMsaABh3uoz", "xkJOext8ACchQGm57GyWY6E/+BBhMDBz2Nl8AEGHLAPwaABiZvpV", "BswBwHnBZjoSH4EKEYBggEAEKFiQPwaABiYuoU",
  "G5CTnsbfAAniFAbnsbJZjoT/4EOEwMHPY2XwAQ4cPwaABh3qpT", "DnAGZwBxWY6Eh+BAQRgGCIQAQEFiQxTwaABi3uo1", "EwaAAAmiAAAmwhwHnBZjoSH4EDBGAYIBABAwWJJDwaABiZuoV", "BrEJOext8ACeMJOext8ACdCKBpuexslmOhP/gQUEwMHPY2XwAQUHJDwaABh4PpU"]

private def bank170 : Array String := #[
  "BpLyigacFmOhIfgQcEwMIBABBwcM8YASBiZOoT", "Brnsb4AEJBc9jVLMdCf/AhIM4OE57G+ABCkB8YASBh4tny", "FGsGrAawcJYAASmClmOhKfgQsFYILMdCQ/AhYIwQCACFgmFlBB7AAjhj3KoV", "DVBQc9jVLMdCf/AhoKlmOhIfgQ0GNA2FBB7AAjhjYJlU",
  "NCUYTc9jVLMdCf/8CkwkpZjoSofgUmU4Rc9jVLMdCf/8CkqWY6EgH4FJc9jfAAh4IAAQ8GssoIGAAjhjVGl1", "2UYTc9jf8ACiMJKAAFEZThFz2N/wAKIquexqlmOhP/gQCBUsx0JD8CAQNYoIGAAjhi1plU", "BYHg14DeDhLAACTDBSzHQlPwIDAvBBZjoSH4EBgTBygg6gABi3KoV", "CUYTc9jX+ABWYSKAAFZlOEXPY1/gAVnXPY1SzHQn/wIFAqWY6Eh+BAoEwMHKCGgABiUnlV",
  "BuwLBsCwMWCJ4KCGgABh0kkU", "0PoPQ3PY1SzHQn/wIJAqWY6Eh+BBIGmCAAACkuUEPADSBjYJlV", "N2BYNgWBiwRPBlUEPADSBi0kkU", "BsCwbAsDFgiKWY6EgH4FMVLMdCQD8CkgAAFKFSggYASBi0kkV",
  "BuwLBsCwMWCIqS8qggYASBiTEj0", "BsoAAJSDCWAAEpBc9jfAAhEC57GqWY6E/+BCIGcHCc9jfAAgBAIgYASBh4tnz", "2xQAAhMCpZjoSH4EJgZwcIAAIAwCYASBhYMnS", "Nc9jfAAhUC57GqWY6E/+BCoGoonPY3wAIBQCYASBhYNnx",
  "bcLUUQcCyBg2KnQ", "OBsG4DQbgInwOOS47UYFABk0kkV", "auBmBmBMEweEYOS47UYFABkXqpU", "BtgWBYDAmS47UYFABj2noz",
  "DQdoGINYB+DWAYh2BxBrBzBtgcnJsIYFABj1mqV", "NCDQ8HsA3sA6yw3JsIYFABjXml0", "FJCCYCMwaCIUclxiCAlABk5Nn1", "2DYPB0AoABWWg1EeBRyXGIYFABkUkkV",
  "NOD1ODcDCwAABNhvByXGIYFABj5to0", "DVDUOhiSlhCXGIYFABjXtoz", "HwfA6MHsa/AAnNg4GE8FwoYUJiCAlABk4soV", "QBA6MHsa/AAmjvFDFIRChhxiCAlABkXsoV",
  "DQNBB7osaPwAKy6AUAArMIuexo/AArOojwKGHGIYFABj0kkV", "a+KgACZC6MHsa/AAmQgAAJkMIuexr8ACZCMAweEYGHGIYFABjZqpU", "DXxUAATYXRg9jX4AE2FlMDAQmHGIYFABi3KpT", "bMBhMBgiGIYFABiUnlS"]

private def bank171 : Array String := #[
  "CwcFwGsBcBmBgIKFYWtRrwWBj5qpV", "2MDXAeB4KmBSzHQkD8CSPBhxRrwWBjXml0", "DQWDFgxQgAApJBhQBACWJHHmNBrwWBjZnqV", "BrQTArISCJYMGNBrwWBizEj0",
  "1cDsFwMwMBBQtBrwWBiYqpT", "TATAmCwGAYPA4JS02AWQWBj3qpV", "CYPB0AoABWWg1wR4GFLTYDwWBjTEj1", "WFg+IoAArLowexo/AArOmBgIKEopYDwWBi3KpV",
  "DXgfFQABMhdGD2NfgATIQAAEyGEXPY1+ABMhqYFLMdCQPwJGDwpYDwWBiZml0", "DZB8VAAE2F0YPY1+ABNhZasFLMdCQPwJKCRYDwWBh3Glz", "NmAwmAwRLwWBhUolS", "BGA7TwDTwDuDUEMDDHCTSxIAYBi4Mp1",
  "DR4DcwDsHMAxCwkMw4TSxIAYBiVnpU", "NlAuDuDNAOCeCxIAYBh3MoT", "0IAg8JSzHQkD8CRDIAYBhVGly", "SwGBgGwBgGxxcBhMBACQQKpmOhIH4EmGgQg0AYBiaHp1",
  "GywGBgGwxxcBhMBACQwKpmOhIH4EqGgQg0AYBiXnp0", "DVgPAPAmBEUsx0JA/AlwuAg0AYBhzEjz", "QcAeGAeGAYMBsckBzDEoWMMCwLDhjWqo1", "a8wBvMAYuAamAdwSlmOhIH4EjBMMCwLDhi1Gl0",
  "LBrB3gd4G+hQABSaIAASoWFBYIQzwALDhi3KqV", "NfEoAAoiAABLhVcHAYDAzwALDhiWKnU", "HgZ4HYMWDAhUAQAlIKqGOhIH4EngaFGeAAYBiWIqV", "1YFgiAAABOhiBPAAACVgqmeAAYBh0kkU",
  "Dbg7gwAAJKC4XKcF4eAAYBhZMoT", "Buh6G4tEoQgYBg2IoS", "BWBuGLAcqAYmAfwWDhB7osbNZjoT/+BKTBgwp7wADhi1mp1", "G1wH8BmAfqAZsB2DgYSAgAkiwp7wADhiVJpU",
  "CSA3DFgNiLANhw4qAIASKBVQx0JA/AlsD5TygIABi0EqV", "0YBgeBHDUsx0JA/Al0CAABI4FVTygIABiUkkU", "DAMEpufCLGqWY6E//4FJcEcNSzHQkD8CXwIAAEkgQAACmOlPOAABiUkkV", "2YOFZg40Usx0JA/AksCAABIEBJVPOAABhzEj0"]

private def bank172 : Array String := #[
  "N8LDwoAACXCpZjoSB+BIMBUsx0JA/Ak0D6wWABh4mlz", "DfCwoRXhRQWwWABhXJlS", "IYDhwDhwDuQwAAJTMMVBgECxgDhi3to1", "Gw4Bw4BgwHIcIuexv4AEkZhioECxgDhiXMoU",
  "wDAkEQIilmOhIH4EiwEAACVQIAABSRAQLWABiUkkV", "3w4mCYERSzHQkD8CVwIAAEjQFUQLWABhzEj0", "Chw4Bw4B3EAAAEmF8SgACkzDE4aB5gDhi3to1", "iQDg4A4OAOwAAJUL4lAAFEZhifEUAAVlwkBhgDhi3to1",
  "IcA4cA6HxFAAFZAAAlwviUAAUxmGJ8RQABVGXDQBgDhi4No1", "DYcA4cA7VfGgACQggAAFCGYYtXDQBgDhiYtn1", "JgeB4JgRFLMdCQPwJAgIAAElwHXBwUWABiTEj1", "GAYEg1IERSzHQkD8CTICAABIMBVcNAWABh0kkV",
  "DfDwfEoAApw8tAAASOBAAAkKAgAASbAdAWABhXJlU", "GgAASkGwfGgACUg+FAAASSBUsx0JA/Ak6AqWY6EgfgSHAdAWABhZGlz", "G2LwIUsKpZjoSB+BJ8BUsx0JA/AkSA2ABg3mly", "BMAjAGIwBwe6TG/gASl0lAAJT8HCLnsbL9ACUjBkjkmAAYBi3qpV",
  "C9UgNjUgOD3RY1SzHQn/8CSMHuixv4AEkYioEEmAAYBiWoo1", "azAdgzAcHumxqlmOhP/4EsXTUsx0JU/AliIZhwkmAAYBh4rp0", "LCU3xUsx0J6PwKTKbowexqlmOhP/+BSZTUsx0JwPwKTKcIuexqlmOhP/+BSYPdNjVLMdCf/wJELpqWY6EqfgSISDDiQGAAYBh1kp1", "GviUAAURdGD2NPwAKIqwe6TG/gASYXSUAAkwkcGCGAAYBhXKpU",
  "Dw8IPdFjVLMdCf/wJULoKWY6EqfgSoYRc9jVLMdCf/wJUKlmOhIH4EqGgAACkqWY6EgfgSrAVLMdCQPwJKgMg4AABhZml1", "G+EHuixv4AEuF0FAAJcMIuexv4AEuEAACXDSoAAElwEAACVoC4AABg5JlU", "aIQe6LGqWY6E//gSEF0FLMdCVPwJCDCLnsapZjoT/+BIQVLMdCQPwJCDSlmOhIH4ErwFSzHQkD8CTIC4AABg1Glz", "2D3RY38ACRgugoABIwYRc9jfwAJGCYtNguIKAVplS",
  "NAACBEAxg1ZjoT+Ay9AEwmwAMvQBY3AAchgCAXlmx", "GkwLGDFmOhP4DL8ATCZAAy/AEAAcigCAXFmQ", "bMNWY6E/gMwQBYmwAMwQBY3AAcjgCAWFmv", "2YYsx0J/AZhgCxMgAZhgCkgKAWlmO",
  "0ABmKAKlmOhP4DMUAVmOhPwFrcAKlmOhP4DBaAEABgtACABa3ACAWBit", "G44CrMdCfgLXIAVLMdCfwGC8AIvAKABa5ACAVBis", "BhYcbAHYZsBzYBmFQYABa7AC7XL47K4F5LZuoEJRqThi1", "McceAfGeBzwHvAd4GxwloAFr0ALtcvjsrgXktm6gThp1Bi1"]

private def bank173 : Array String := #[
  "Bu4DguAuBcEwTAx8Ci6HxrHy+uwBm2Gl0", "OgoaBoNCwsAAACkqYAoAUnAgUXQ+NY+XzgBmaGl1", "3oKGgaDQsLBXAgUXQ+NY+XzgBmVGl0", "DQYA4AYCtgXQ+NY+XzgBl4upT",
  "bgbgOC4C4FwTBMDHwKWaHxrHy+uwBm2Gl1", "6DoKGgaDQsLDcCBSzQ+NY+XzgBmVGl1", "DQAAE8YRYAATxBgDgBgK2CzQ+NY+XzgBl5upU", "NJQwFAMCvDQ+NY+XzgBlYOpT",
  "BswUwY0A+NY+XzgBk2onS", "0GAcAYCtgNY+XzgBj4Nnx", "aGBQGBQ+XzgBi2lnw", "DZgpgyQXzgBh3Imv",
  "vEoDqApgDKYAzAwWBgxS5HgABi4pqV", "DbaDOA6wM4DjAwOBS5HgABiZQo0", "JwAAACk7A4dgfYHWBjAsGGCJHgABiZrpV", "G2rqB3BqBzDEoCJHgABh4Po0",
  "3wo+D+DuDMHBJHgABhYrpT", "Br4FwVwdwbHgABg3Gly", "F8UAfFAHXBWwwxSgDFgfCOBYABiVplV", "aBgHvAe8B1YBQGBgwQBjQIjgOAYBiXpmU",
  "YDBgPkD5A4AAApNwTDDBAGPAqCeAAYBiVJmV", "38D/AwAAJEKwKuHwLBCeAAYBh5un0", "0EDBAwAAJMLhQEDheAAYBhXMnz", "LAtgDLYA9sA+J0wAAFWFUwKAE5MHBNJOBYABiVqp1",
  "aZgGZgGAABLhWCQBAMGJOBYABh3Mn0", "LVgNXAO4wNTAFACk3BAAAJ4mGwxSgDMgdJGeAABiWJlV", "DQAAJGCsCrgpgCgBRH4DgpGeAABh4un0", "IyYAAKSAAAUkAACSguAAABTGhTAFACmIQKFIwAABhaOn1",
  "BsZMAAFEVQAAJOC4EtAQKFIwAABhXKn0", "NfAfArglMAoAT4eVgwAABg3Glz", "bYrgYRhcFYPAAYloS", "BtDExoXEgAXloR"]

private def bank174 : Array String := #[
  "GmDoDoGQAFv8ALgBg2hiw", "PggoDCgNcBNcCwYmCAMJAZGgANBRiVJmV", "GqGefhYNA4WgANBRh3Mn0", "Dfg+Bw8DCoDDAALgoAdBRhThiz",
  "wcGYDZgNwqD0DgvBAAWYBiXLn1", "Bt6B6BWBWBGDFKAMRARAAWYBh1plU", "CngeCsDQmAwMGCAMTAVHAAUYBiVJmV", "KkJC4LgsNYYYIAxUBU0AAYBh3pmV",
  "b8HwOHgYAABAQdWDDIAABNhAAuHgB0AAYBhZhi0", "NCAIKBBgAAIGDjCVKABcRACYBg2Biz", "sCwdB4eFhWDEo3wAABh5lqV", "DfQPQPCYNg2BUwKAE0U3wAABhVkp0",
  "EQDAbAMbANwsMwqC8AAuLgBMC4AABRiThi1", "wGwDGwDcLDMAAAhYOWgAXGQAmB0AB4BiWBi1", "DA8BjwHRxsAABDQdItJUAC42AEwOgAABh6Bi1", "b2B2AsDgqYFACdCMAwRKOgAABhWLp0",
  "+D4HCgAAApKmAKAFJVMCgBPhMDCAAAKMOgAABg6Lp1", "G/B8DhQqqYFACYgmBhUugAABg1qp0", "bcFwOEwKYBQAmYJisPAAXGlz", "2wbAbAoQAB6IDLAAYtoS",
  "DeHgeChAAHpgMAWloR", "G2AwQwYsKAXImw", "FYAGABgEwKTlkAEJZAmBGLW5b7Mh0CBMBRnaSp1", "G0LAHCwBsbgxMJW5b7Mh0CBMBRm4lqV",
  "BMC4IWAOFgDYyYAYBg1MC3LVMh0CBMBRmZqpV", "0CAYMGNjcDBjAALmIAXLVMh0CBMBRlzhi0", "N0I4DjgPMsAwMJYLVMh0CBMBRlVGpT", "NzzVgJgMIwYpQBnoDMh0CBMBRkWJlS",
  "DgDMEyUAyUA6OANYDAwYU4oZmQ6FLGQBm1GqV", "1MCo4A6OAOsCMDBilAGAQC4oZmQ6FLGQBmWJlU", "B2B9gdYGxgGsAwQCACBgjBqOKuXCJklLGQBnXuoV", "CWAMlgDtA89TAGCD4gAgoJgo4q5kJklLGQBm3Kn1"]

private def bank175 : Array String := #[
  "eBngZ4B4Dn4ABBwdoPiACDgqaPBQ2QBjXNn1", "fB/B3BswHvwOCvgYQfEAEJBMNTQoA2QBi4On1", "3cCTAOTANwMIwuCsGXQoA2QBiZlpU", "b0EsBywHQxMaFwoA2QBhykpT",
  "BKBygdwDBB8QAQ8EwsGCDNCQBjXKn1", "0YBgmCYHQwACAQNAIAIBAmCDNCQBi3NoU", "DAwsKCAAFJsKHgqQAB+4DKDPFNCQBjYNqV", "a4OCgq8AwVgYoNCQBiXIm0",
  "HUeOAAUkYBgmCYHPwACBwIAABSaD4gAgcD4Z4GCQBi3Nn1", "FI4ABBIGccAAgkDKOAAQSBhHAAIJAxQACCQLo4ABBIHQjAAH+gKGC1rTiQBj2ro1", "HgcHDXwDAAFUVRghgsPDDACQBiXIm1", "2nwGAAKEJLWBMBgYMUoAw6ATDACQBh2JlU",
  "aYMbG4GKYWDGQAAEhgQALq4ATACQBhZBiz", "NYzzoY4xIoUAC6yAGQBg2hiy", "BYBoDzAmA2A0wFDQGCD4gAhMDGChVgg4ABi3Kn1", "DTCgw2BYJBQcJVgg4ABiYlpU",
  "BthWAAABLEwMKg2KUAYnANgg4ABh3plT", "MCYDJgPYFgkFBwMJVhgAKBiaRpV", "0wJgPYFgkFBwMJVhgAKBiYvpU", "gwDgwD1AFgNIGgmDRRRuSAABi4vpV",
  "wMHwDAAFZ3YFgkFBwlFWSAABiYlpV", "2wfAwABNhAAATYawJgAAAkIJgYasUoAxiAVWSAABh5plU", "G8PgYAAnQ0twWAAAEjBYYYpQBjMA2SAABhUllT", "BuwbAsCoAwWSAABg2Loy",
  "cDmDBQNioM4DBKJTjmA4ABi5Fp1", "LA8DsNrAmAAACUgmBhGwBsUoAxyAVOPYAABiaJlV", "BvCQfFwWAAAErBYYjwDYpQBjsAuPYAABh3plU", "buBKAACRDIBACWgjAMEYPYAABhYMpT",
  "BYWCoCoBsBMBgjFKAMfgFTxR9AABi4plV", "qCoPDwiEAEEQEsDQwFPNNAABiVmo1", "BSOAAQTAZxwACCYC6OAAQTAQAAJcLoEYAA9OAdlPPWAABiWro1", "CwsPDwcNAAAkIJgrIp5YAABh1qo1"]

private def bank176 : Array String := #[
  "0AABNhfAwABNh3ATAlAABIwZAIASOBGAYIwkodACwBi5spU", "NpegWCUAAElBkAgBJIEwMJgdACwBh3spT", "1xeg6CsCYFhTBGCAMlgGwBg1pmS", "a4OAAAQdAZgYeCwBg2Glx",
  "B0B0BmAzA9A9A8JypwAEHwGFRQAABRiZyqV", "DXgeDwsPg+CYtBxQAABRh5xqV", "3w8NgWAwjDJQAABRhZFp0", "pMZMAAFJEBDwcGJhJRg6Fp1",
  "NVEBDwcGJhJRg4lp0", "NMDDw8HCoKgwAC8iAFRgzhiz", "0O4Lg2BiMHCsMk4AB4Bh4Fp1", "2pgOmAyLgsJTAoAREFhhilAGXQC4AB4BhYJlU",
  "aGgAAAUl8BgACk+DhkxRcJ4Bg6Fp1", "BuhoK+DhkxRcJ4Bg3lp0", "GmBh4eDg0HGTKABebAD4Bg2Biz", "BgGBYFg4sKwYQwcADgBh5kqV",
  "BswTAcBwbAmwTAgATRcADgBhSkp0", "Og6TAOTAMIO4IAAEdBYYYIAzSAbPAPDgBiVJmV", "GoHVMAdTAGpgBQArNwQAAI+CwwwQBmsA2CA0DgBiVJmV", "UmAcmAamAFACsqYAUAKo3BAAAiECwwwQBm0Ail4ADgBiVJmV",
  "NpMA5MA1dbglMCgBEYFhhilAGbwDZ4ADgBh2JlV", "3cDcAwjCYEACfDWDL4ADgBhYFp0", "dB0AAABSXwGAAKTQxMTAgATEG4AAAKULgBg6Fp1", "3oOgVoYmJgQAJmDccrgBg3lp0",
  "BpgYOCi8KYBQAmoOQAF68ALgBg2hiz", "BsHsHYdhpgKAwSpN0YLU9n9wArCAmGgBNCQBiXKn1", "CpgDqYA2g9gTAVAGCIIAIvAqGgENCQBiWLo1", "BUZGAACs6rMAAAIxAmBgwQBn0A+ANCQBh1JmV",
  "JMA5MA5D2DYDBoIhAAjMCMEQQARmBo0Ag4ABh2Lo1", "KjIwAAVnbgsAAARqBVYYYIAwBAHwA4ABhYJmV", "WG5gB7mAHAwB2MCosDgBG4EwvxSwCQBi1qo1", "CdMAABWd2DYFgVAGCQIAI5AqFhSwCQBiWLpV"]

private def bank177 : Array String := #[
  "K18FMDKAFcVMAKAFcawJgMDBggDAcAVHWUXG4v3NIxjhoVJmV", "p8FMDKAFSFTACgBUhuCwAABHoHWGGCAMCQBUdZRcbi/fQxjhn5JmV", "VGRgAArOvgGAAKsLLcFgpgUAI/AsMMUoAwLAFR1lkbi/fQxjhnWJlV", "0wMPDwcAAAE3BAAATWB4UwCgBNYHIAABOoEAC+KAF1lkbi/fQxjhm5hi0",
  "GsMCAhRIrQpCVwoAF8cANlkbi/fQxjhmVBiz", "Brg4AABBCAZgAABEUBUwKAERQFh4Fkbi/fQxjhl4mly", "NooAACCMA2A4Lkgbi/fQxjhk1Glx", "14EoFeCAAD/IBnC/fQxjhj3tnQ",
  "2QkL2Bai/fQxjhj2rnP", "DTCMEfQxjhi0Fmu", "GqCgAAwbAEgxjhhzkkN", "FwTBcGhYKCwUHBGA5AHgBiZyqV",
  "0mA9A9A6AwqQ5AHgBiWrpU", "B2B2BsAAABSZgmDYIsA1JNAHgBi6NpV", "N7A7A2CkJMbpgAURmCYNgiwJJNAHgBiZsoV", "34Pg8NbCw8I4JNAHgBh5tpU",
  "34Pg8LCw8I4NAHgBhWLoT", "aeAeBYFgcXA0QBhSAPgBg2Jmy", "aAaBYVAWBwcAEB0hjg4DABi5Qp1", "GYB6ZgGcAwWGeAwcPYBmCjjg4DABi6Sp1",
  "bOBOAMA4EYBhMCsBzjg4DABiZwpU", "bUFQGBQTAxYTg4DABh4FpT", "MbHMHYTBxhhgABfrADZrwBIkBi1hi1", "DMIM7D4sOYI1GCAAL9oAbNeADABiVBi1",
  "amAmAsAAACeLYJAAS4RgGBYKYNeADABh5MoU", "1UAlVAaAAACQgmFeADABhWLmz", "asCwODYJAASMEwMHCsDABg2soS", "LBYUEAbYJAASmggDAAAlNhMDcBz6RbFgABjUGl1",
  "LDmCYLDWCgIGBiSRbFgABi5KqV", "3YNgKAwOCyRbFgABiWqpU", "G4DbgMYDgAAAKTGAYTAqBwySCFgABi6NpV", "NdA3QMwUJTbDSAAojMDFhSSCFgABiYFp1"]

private def bank178 : Array String := #[
  "BroG6BmChrMDFhSeMEBEY8BkWlpU", "mAmAsAAABSWwSAAlwtgkABIIEYBgWCmD0nhBEBEY8BlZsoV", "BqYCqYCwAAASEEAACQwIwDAsFMEnhBEBEY8Bk5Mm0", "BqwLA4NgkABIwWwSAAkUCYGDhWHhBEBEY8BkWsoT",
  "DVgWBwUU4UwMHCsBBEBEY8Bj4Mmy", "GrAsAwDBYZjggDbgREBEY8BjXnnR", "NuAwmCwYOBggDFMAREY8BiWpmQ", "a4GBhwjggDdgREY8BiTlnP",
  "BsweEgY8BhTEju", "E7AHOwB1gZYBzAuBAADpzAzQFHB8MKAKBj2ml1", "TATA1sBUBBgGBsCUk8MKAKBjXMn1", "EwEwBDbAENoBgGCYUk8UYAKBjWsoV",
  "vAvAfIkAAVRMNVmB4JwYIAxfAFSTyQAKBi2pmV", "aPAdwDwGuBWAMAwGDhkQgDRwGTyQAKBiZno0", "Gkgeg0FwGBgxQkQgDSQHyQAKBh3noz", "NeBYLwBgjBxAA7hyQAKBhXonS",
  "BtwWgWC4AABpoCYKBgzEjx", "pwDpwDsHwMwsPg5iU0McLCABjVHo1", "DRgmDmD7Axg5gGDi0McLCABi5toU", "DTCw7D+DsDAiMcLCABiWroT",
  "G1QH+B1xMAAA6QccLCABh2mly", "BMAxMA9g2g5EAASlwYmHCoUsOMDQwBjSkpV", "DRgzAzA0wMwIwOCsOMDQwBi5qo0", "aYbBsGsGwTChOMDQwBiWKoz",
  "ygOA7zQHA0yOo0OOMDwAhjZnqV", "bYSAegw4ZwGBgkwgDXwFxxgCABiUnp0", "1DA4Dg9RwAADYQFxgCABhzEjz", "GsNBymHBoGMGgAAWGoAJgCABhXBiy",
  "CwDjA3EA9BxAPYJhisCksYABRjVqo1", "GpgD4BqA+AbQDAMCCksYABRi2soU", "BvYGxYdgYAAEsTDgAAEdBwACw7ABksYABRiThiz", "DYDUAyM1APIOhAACcmBgcFIack0IABRjWJqV"]

private def bank179 : Array String := #[
  "acgGcgHMFhGDBAGQ4A+AIABRh2pmU", "cYAACePHME4FhGDBAGRIAqeAgABRiWpmV", "sDQAACiJYEwOEwAADqgZQQAABRh2ml1", "DXgMHgWAAABNh1WAw4cIQAABRhZtoU",
  "2QYkHClcGCKJRg2roT", "CwGDBtAHsCwbBbBnBCDJAAwBiXMn1", "G1bLAGWBMEwAADugTJAAwBh2ml0", "GsXAAABKQTCuAAAEXgc1AAsTQAZAAwBhZBiz",
  "D4DPgOsBYKwDA4BgMFJAYAwBiWroV", "UWAUGlgTBMAAA4MBU0AAwBh2ml1", "aAAAnixcD5SAAJ4gAAS8EwrgAABGoHGAAAE6EACxTAB0AAwBhZhi0", "GkuaAAAEggWLQAABG4FM5QALFUAEwBg3hiz",
  "DwOQrAWCsAwaAYIwE0DgABh2roV", "Bs+B4w+BgAASKBYIAABHYFMAAATMEACxZAB0DgABhVhi0", "DOPgPOD4DAAAkcCwQAACPQKYAAAmoIAFi2AC4sEgABh1hi1", "DSwIgUIgaAYBgksEgABhWsoU",
  "wBgMAAApIMBzAcFgAAAmwsEAZTgC4kCwABh2pmV", "cHgMHgWAAAAoiAAAUIVgMONnCgAABhaNoV", "BtEgxIOGrK4MESgAABg2loU", "aaAYHAaAIo4AABpMA+KATEjz",
  "BthOAMEYOIAHMgMwsAXonS", "bYVAMEWCrYcyk+wGlwCAUolR", "3wY4MJCQpjdQBzoCAWLmw", "G6BhMOIAHPgMAUFnP",
  "BgTAWDcBCgDdAAAD5e1gAPlYDC7HdLhsJqPSkBnXsm1", "uA8F4Ewa9AAPRmCOCcLsd0uGyqPSkBm4rn1", "14GLQDBQsJwxgACxzABsd0uGyqPSkBmVhi0", "N6BYGgMJhQlgd0uGyqPSkBl4KpT",
  "bWAYVAMESAthzKT7AalAMuGyqPSkBk0olS", "OgzC8CYOg3oAB9DHBLgCJLopcNlUSDKBnYrn1", "bWAqBzAuBWAMAwGFhIIA1SAZLopcNlUSDKBm4npU", "bd4DGAb0AA8QZgoAACWLBAGYoAropcNlUSDKBmWpmT"]

private def bank180 : Array String := #[
  "C7AOaAACcsZBYXYBvQADzBlCaCTglNUwEjKBlYrn1", "GkYBmFTAHeA9AAPUGYKAAAkwsEAZkgC4IRtUwEjKBlWpmU", "C8C8AwPQDegAHuDMFAAASoWCAMywBUkCNqqNEjKBl2pmV", "oIAAURpOQAAoiuBWBMGjBGDiAB24CsCkgRtUwEjKBlYInV",
  "GgAAJsOswLgVgDAME5BgASEGwkEAa1AMgRtUwEjKBk5npU", "BtLYNBcBgYMcSCANbgERtUwEjKBkYHpT", "jAtAN6AAf4MwVgAABJQWCAM0wBtII2qo0SkBlWpmV", "LAcFYBhowRg4gAd+A1pBG1TASkBk4InV",
  "NYrQDBQsOAAAE8cYAAsjwAZBG1TASkBkVhi0", "NUKwDCoBgiVbDmUn2A1+ARG1TASkBj0olT", "Btg0EwaKcAABsEAm1TASkBjTEjy", "BoQcPQAD0geJQqhTASkBiWrnx",
  "GsGEw4gAcJAOhSkBhWonQ", "RgPYDBYFgzgNcDmJWghICABi1HqV", "G9gU4B1gbQFwHcGMEthzKT7AbJAOghICABiUolU", "2jTA0YDaDWCiQgAfEDghICABh2spT",
  "GjAMAAAfMDBrAAfMCsBhICABhYMmy", "CWAaWAagwAABKYIAB9QLgYGDEhigKCABi3roV", "DcwMwBgTAfBgACSMYRigKCABiVqn0", "GwbAYLAsDQPoMAAUmYUPGWACABiVGqV",
  "NaBoEfAYAAoiqgwS2HMpPsBtUAmWACABh0olU", "GjAAABJhfBgACTCMAAAf0DLAYWACABhZMmz", "GmFKYAAB/wM4MCABg3smy", "HwOG4ehoOBhMOIAHHwDCDHhoABiZonV",
  "BrQbQdwaDCwUTEADwwHDHhoABh3Np0", "BowDA0AAAeKAvawAHigKwGHhoABhXsmz", "2BLAOhh8DAAE5ggAHjgLgYGDEhhQKEABi4roV", "G5gDAMCYAAACaMYRhQKEABiVqn0",
  "BsBgYLAsDQPoMAAUmYUPGLAEABiVGqV", "NaBEfAYAAoirUAwS2HMpPsBucAmLAEABh0olU", "GYGYAwDAmAAAAmwxhKGFA4ABiVqn1", "DQNAiPgGAAKztQDBLYcyk+wG6wCoY0AABh0olV"]

private def bank181 : Array String := #[
  "DRgGB8DAAE+EAABPh1AAD0wGWAwMG1wAwBi5sm0", "GmBg+BgACYgiKAAHqgM4MG1wAwBiXMmz", "aYGEi2EAAEGgXDGLAACzDAB1wAwBh4hiy", "GsMcQAAQeBoTOAALMUAEwBg3Bix",
  "FAbh3AmB0MQQAD2wFwMGGPDBKAR4BRj2roV", "aCweQcbkDExxIXihQCABRi4FpV", "GsZB+HhkHmoWShQCABRiXIp0", "Dc6gzMJhxAA5+AZQCABRh5InT",
  "QYBjB+GwewekBjBzHEhSbp7gABRjXFpV", "uDZwJwBQMYIwcQAOhgGk2wnAABRjZInV", "DQ1WoKgMJhxAA6KAaTdHAABRi2onV", "NGDMDMB8zAAEyEwMIzUAD6QHdHAABRiYqp0",
  "wAAAKTsGwNiRAAUl8zAAE2GYYtHAABRh6Kp1", "NMFdg2B8zAAE6GYYtHAABRh2qp0", "1HwMAAT4eWoBglsOZSfYDQkAXAABRhUolT", "DbAwMJCw4KDAALN0AFRgzhiy",
  "wtAWAmA7QGcA5oHgdxorAAKBjZOqV", "3wNQDyDg1AMwmHEADqYBTxorAAKBi5onV", "NcKwFwKwBgGCEmAA/cBkEAaIgDorAAKBiYHpU", "4VgAAAFJfAYAApK4FYAwDBSQwAIhAuEggDRMAfHrAAKBiaHpV",
  "NouBVoLgMDBiiQQBoqAPrAAKBh3npU", "2sDAwsAAAgmA4wAABKhAAs6QAbAAKBhVBiz", "oUFoDoYWgOCAAf+AuBgwx6QKCABiaLoV", "DaFBaA6GIIAB4EAuBgwx6QKCABiWroU",
  "YFBMBMB9BgACkmBwRooAHgwDvnvACABi4qqV", "w1YFgbERAAVl9BgACiMwoXnvACABiZKqV", "NRQfAYAApjqgwS2HMpPsBpCAPvACABh0olU", "cNw6NDQcDCYcQAOzgGU86xoABi4onV",
  "GvhEdAAVlwMHwDAAFZggAHiwCsAwDAYKU/5A4ABjaLoV", "BrXwiOgAKo0MPgGAAKowQADxoBcDAwYU/5A4ABi5roV", "wDBrYiIACuKYGsYSnpA4ABiVqn1", "ERQfAMAAVnagGCWw5lJ9gNKwBU8IAABh0olV"]

private def bank182 : Array String := #[
  "bWBgYUthwAAEKQEAABNwcYAAAkMCABZ/gA6IS+HQu4fc0jWBo5hi0", "BtwwxwQAAEKwGRUwAACRQIAFoCACIS+HQu4fc0jWBoXBiz", "bMEwAAAj8CcAABpiAJwq+HQu4fc0jWBnTEjy", "NggAHmQC9AAPMgGYHCwBBTgYIAwmgBHQu4fc0jWBmWpmR",
  "DZgAADzYB4mAAAd5AOYgou4fc0jWBlXmlw", "bYHQKRYAADvYBQfc0jWBjzFlv", "bMH0CgAMKYAQADTkAUc0jWBi1EkO", "BpHFDBAGFUAMjWBh0nmN",
  "BaAPuA4HADocAMwMHDHBAGnoAqDAMAkBiWnnV", "1wcMuA6MIwU2gA1FDAMAkBh3Im0", "2YBgpgGDDAAC0TABMAkBhVhiz", "ChmAmA0GghhUvAcKABiXLp1",
  "NYsDDjKwAAATRMEYQAC0XAB8DQABhWhi0", "DUSMDXQABg0Glz", "NjALAKAsDQABg2GoS", "BoaGwMHBEBBgYZKGA8ABxiXko1",
  "NTgBgODMCwYcCwIwDgABhZwpU", "aqAYKGwcZQcDgABg4EpT", "HHHx/BogRhGCm0AGuCniACwkBiXIm1", "atALQAwWEwMGGAAFpKADoAAkBhVhi0",
  "BOlAACeNCAAE8ewIUoAATxaCwogABKhh8SEgABiWLqV", "LgLgfBxrQJxVnAAABhXLqV", "3jgAABNhQsAoNXAAABg0Gl0", "Bq4CwTBSjAMAAAEjBlMhUAaECAZMoT",
  "DWgcLAwMFFlMhUAaMCAWLoS", "aWBMBQbAAVGnx", "obhkGhGEYKbQAacC+BxgHLGABiaIm1", "BrcBwcG4BYBgUFYBgHLGABiTmnU",
  "BcA2AZgoLAxRIHBCAHNEABiZwpV", "CsDcBcBwuDRgGBgAAAojjggDWcAdGAc8ABiaHnV", "NuDoGgo0DAwzVHBAGtIAmAc8ABh2nnU", "DTBQWBiiQOCc8ABhYwpT"]

private def bank183 : Array String := #[
  "DUwJAwfBTMoAR4ZRNAMKBi2LoS", "HDLAHxlgc8B3gZhGCm0AG1Ap5giKYFnjKBlXIm1", "G6gKgKgWDEwxhgABahgAmCIvgHjKBkVhi0", "GwLAsDFhRAACWMqQUzlACWKMVYwRF8AMKBkXLqV",
  "awxYAAASIZPgpnKAEiGYCgKBUwRF8AMKBj0Gl0", "1wmAAACTCMAwPgpmUAIyDKZCoA3oERF8AMKBjZMoT", "OgaDoGgo0DAw4xHBAGvIAuCGLYA3jKBk2nnV", "DFgxYAAAS4ZPgpnKAEuGYCgKDXBDF8AMKBj0Gl1",
  "GzgAATxjPAABPFwmAAACQgjAMD4KZlACPgymQqANDARDF8AMKBjZMoU", "aSuEwSfBTOUAJGCMAwAAAiEDPCANFATF8AMKBi4qnz", "BtFgopgYPgpmUAIjAymQqANHAV8AMKBiYsoS", "BtFgYGBQs8IA0kBMKBhVqnx",
  "DTCYJgUygA0sBYQ6lmYn2A0sBMKBhVJmQ", "NMJgmAAA00BYQ7FmUn2A00BMKBhWJlP", "EwOXAOXANUBYBgKCMMOwDgkBjXtpV", "NEwDXAQwDQwDGAYDCwMOwDgkBi2nnU",
  "DMBswH+B+AAAAUmYJgVKgA1MBUckQDgkBjWopV", "sGsHSB0gYAABRFwMLZRywDgkBi3NpV", "3VTANTAMwmB5AAew2GwTwgDVwFywDgkBiZqn0", "vDw/DuCYLg4Rh2AEABi0Gl1",
  "DVMA1MAzCYJgeQAH8JwHBPCANbAROWAEABiZqn1", "a4WFgxKga4YYABa0gAuWAEABh1Bi0", "Bq4GuB5xw8gAPMFQUKeEAa+A2AEABhZKnz", "NBegHegG0BwbAAACcmBgwjggDZsAZDNeAABiTmnV",
  "GjQGNAbFhYHAcFPCANjATNeAABh4qn0", "WBnBtADAYMBsAAAJ4mBgwjggDZ8AZPHoAABiTmnV", "BqsImAAFEWLCweQAH2CcFPCANnAfHoAABh5Kn0", "Ep4AAFJAAAKSAAAUxhEwAApjnHDyAA/QVBQp4QBtICZoAABhaKn1",
  "2U8AACiKpLnHDyAA/wVBQp4QBtYCZoAABhYKn0", "BtwXAYcowQwKbQAbaAuFoAABg5Imz", "boaDBhGCm0AG3gNEAXImy", "BphMEwAAB5QKmUAG4gLB1LMxPsBuICAYJmR"]

private def bank184 : Array String := #[
  "HhUChUCh4ODExIoADgkBh0lp1", "CwXgPBeA8GjBDAptABuoDmgAAkBhaIm1", "NcMgkMgkDCMFNoAN3AUkBg3Im0", "DbBiwYnwUzKAESEAAESHDAAC2FABkBg1hiz",
  "PYDk7A1g7A4cDUcaAYrgBjUGl1", "C6A2wO6A1gokwoAPiBMDDVMlUAb6AqKAEjgBiXMpV", "3aA7QO0Do0IMKAD5gRgGBFMhUAb+AqAEjgBh5soU", "CElAACkvlGCmPKAFJAAAKTGT4KY8oAUlwMIwfRU8oAREGsHAQAEjgBh6Fp1",
  "bCSgABRF8owUx5QAoirQxMUXFEjgBhXlp0", "8F4DPA14DPA3g04hNACzgBiVqqV", "NfA3g3wN4OKAoNACzgBh0Gl0", "CMBlB5rBn4GAwfFYeGAoDgBiWlp1",
  "NozoDzAzoDsKJMKAD/gTAwUyVQBosAmAoDgBh2GpU", "YhJQAApL5RgpjygBSQAACkxk+CmPKAFJAAAKMJgYYAAAUxcEAbjgDIADgBhaHnV", "NYhJQAAoi+UYKY8oAURVpTAwwlcEAbkgDIADgBhXnnU", "KQNA6gNA4oCg94ADgBh0Gl1",
  "hIoAAVl8owUw8oAVndAAAAoixMUXFHgADgBhXlp1", "brkEhkEgYphGCm0AGlQCjgBg0Fm0", "XA4XA4UDBDAptABpcAyhAAABhZom1", "E6YAACs7oUaFBhGCm0AGmQDOAAABg3Im1",
  "G2DFgxavgpmUAIrAgAAJjAgAAisDhhgAFtOACAZhi0", "bxnGT4KZlACLQJQoAAItAowgAFtSACAWhiz", "BphMEwAAB6YCplABp8AsPgpmUAIvAnUszE+wGnwCAYJmS", "GmEwAAB6oDMAABqEAsRCnYsyk+wGoQCAXplR",
  "axYWAAAeuAqZQAajAOHUszE+wGowCAUlmQ", "axYMgtgAAalAOHYsyk+wGpQCAUllP", "a4OEgATEju", "NUygA1SAVIFAAY/QAoAVkkN",
  "WHwWEbAHGwB24BmAUAhg6V+GunJ1X5QZBho1qqV", "NDgFwK3AO3ANMAOAqCV+GunJ1X5QZBhoTml0", "FwCwCGAMhgDXAAAAKS6V+GunJ1X4Q7BhozEj1", "BwC4FbgHbgGmA0IA0hDgNAANIQAACiLpX4a6cnVflLBhoaGl1"]

private def bank185 : Array String := #[
  "0UBoK6A7oDWBoQBrCKAAAaw6+SCAABh1Gl0", "aaAaAqA0CGCSCAABhYspT", "cAHALgRwHAmBUFQKSAwA0BiTml1", "DgA4BcCOA4EwGhAGiCAAaIOqSBQCwBiWGl1",
  "oAoDQSgoLA0IA0wdAANMFVSQCAABh1Gl1", "DSwCwEwAAAEyFYFMAoATIY4KQCAABhZxpU", "BpwHAsDK4ShCAABg4qpT", "3A3AsGwGwCwBgwYBlYAA0BiWLqV",
  "DoOg4eB4DgMNQwlYAA0Bh1qqV", "BvwfBHAcCYFQVBYAA0BhTml0", "uAsAsCoOOYJgRJOAFCwBiXHn1", "B4F4F4FwFgRYCntqANkgF7UgDQgZWACCwBiXNn1",
  "DAwwDwwDmAMBYNQOVpSAYCwBiYOn1", "BgxgPGA7DVRgcLWloACwBh3Kn1", "34PgjgOBMBoQBpwIABpwLLoACwBhWGl0", "IAglBQWBoQBqQIAABSVMAUAKSAAakCAAAUoZAAABg6Gl1",
  "GhAEEoKCwNCANWBVAANWB5ZAAABg1Gl0", "GtgNgWBhGGOLYAZFoz", "BrwPBwxMJIAUFoy", "bxxUCVBgAFvKACAUBix",
  "DZgpgU5tQBtsAuakAbMCAXtnQ", "NsKwU5tQBt0AuakAbUCAWnnP", "NUxtQBt8AtCANuBaEAbfAKm0AG3wCAUEmu", "BMA2YDqDoNsDYJA2OlqlaoqHBc0BmaQo1",
  "0TANmA6g6DbA2CQOlqlaoqHBc0BmYIo0", "GrAZwBxg4FAwQBk5ADqlaoqHBc0Bl3JmT", "asFQd0BgAAbnALFKAMnYAVaoqHBc0Bk4JlS", "IYDLAIYA7DsCEaTUz1ACUwjgABKZUmqNqAEpmAQqhEm9Vw4N20Bn4Lo1",
  "EgwAYMB2DABgwG2BmGmEqTVG1ACSLHCFUIitVw4N20BnZQo1", "NDAwwNMBwGBFUIitVw4N20Bm2qp0", "CeAMngDjwDXA4XAWDsJ0SANHAXD6IitVw4N20BnZmqV", "MDDA0wDcAwAACiNJ4AASYRgGDZhAG8QC4UIitVw4N20Bm6Kp1"]

private def bank186 : Array String := #[
  "0YMYNYDoD1oMDCYQBvMAuEcAW0Bi1Gp0", "DVgWAAACXCYAAG9QC4MUoAykgBEcAW0BiWJlT", "LAYwYwawHB0AIATkwMGgUylQBvcAyOEkJA0BjXMqV", "BqwLAcHGBQMEAZTQAuEkJA0Bi3JmU",
  "H8A38AwwMMDTAeAYHgUx9QBvsAqOEUNA0BjXMn1", "WBYLQNjAAABMhKBggDKiAFRwhgA0Bi3JmV", "NWBYAAAJSDrAAAJsJgAAb/ALgxSgDKmAFwhgA0BiZplU", "a4OAAAErBqVgAA0BAGhilAGVUAIhgA0Bh3plT",
  "BswbBMG4Gi4MBgA0BhYroS", "DbDwsOgQw0Bg1qoR", "N+B4L4Cg0Bgzmlw", "DgMTAMWA9gWAw2AKA5gxxgvAABi4npV",
  "BoUBmGwPAcSB8AAGhYA4xSgDK+AFxgvAABiYJlU", "G7gLgW4A0BgAGygJgvAABh4Glz", "CbANcDjsDg5kAAJzbAc4YYSwAYBjYop1", "GxlgAAmjxlgWEwTAuAYYSwAYBi4npU",
  "mAewMZhYcyAAE8SYDrlPAAApLhiiwAYBi5Rp1", "aJgHsDGYWHOVAACZCTAdapiiwAYBiZxpU", "EZU4AATYYywAATYfgLAsJgmBcCRhhPAABi4npV", "EYAxGAPMBMAYMwJyoAAToRIDjBwmKPAABi5xpV",
  "EwD0TAPYFgMNgnKgABPhmFZGKPAABiYqpV", "GzIAATEGcqAAExB3AXAtwCUAA3UBAACDgmKPAABh4Gl0", "0xVgmAwGAYNgiEAEJBiEAaWQAqPAABhZHoz", "BrhYMGBh4RCACFgxCANLYAfAABg4Hoy",
  "N2CYNgAACGg+AABpdACATEjx", "aEEhBAAAb6A+KAVGlw", "boIYIAWsnP", "zgPwXAXA+CamVAB83DChVgyVwIDSBlZKp1",
  "IwDWA3AM3ANTCgA9GcDAAA0rAHWKUAZfwAqFWDJXAg0Bk5plV", "0wdA3QO4LAQzwlWDJXAg0BkYopU", "NcDoDOgNTCgA8hqGAADS8AWKUAZgwA2DJXAg0Bj0nlT", "3cDcDYIwAB7DgwDJXAg0BjWLoy"]

private def bank187 : Array String := #[
  "BQbQLgLgfBRTKgA+huGHWAADSBiZKqV", "1oGg+D4FMKAD+GwmBilAGYkAJjgADSBiUnlU", "IFADgUAO4MIDPgOwgQAHiCYWGCGaBoW0BjXMoV", "GhgYYGmAfAb1MqADzB4GCoHhAGnIAmaBoW0Bi3Kn0",
  "sCwKYCgBJhUwoAPUEAAApJgAAadgCAAAUxYpQBmPADYzQJA0Bi3plV", "1wcAAAJUIAAe4MwqplABp6AKmAKAFCFggDMiAEzQJA0BiYJmU", "BwcAAAJcL4KYMoAUlTAFACkgAB8gzCmUAGn4AqYAoAUYWCAMyYAXGOAA0BiVJmV", "DXBwUwFACQgvgMAAURVUwoAPsGYAANQQBpWKUAZlQAmOAA0Bh2JlU",
  "G7gbgbBYAAASMFTAUAJGDgwOAA0BhZLoz", "3oOg8OFFQw0Bg1qoy", "Dfg+B4IoCg0Bgzmlx", "KgzDcMeAPHgDAADxgZjUygA1JAFggDM6AExTdAASBi1pmV",
  "GpgF4Bl4B1gLAqBwMFQcQgDUYBU2wAESBi5Lo0", "xsYAABSV4BeA/AooAGpQCoYkEAESBjVmo1", "LAsAAABREyAzIDuBwIMNiEAanAKhiwAESBi2Lo1", "DdcwMwEwJKZUAHrA2EYGBiwAESBiZqpU",
  "BuwbAsElMqAD2geJhiwAESBh4qpT", "BrgsCwKYUAHvAmAwMUoAzUgBESBhUnlS", "JAEAQHBxYWEwEAJTMEAERBmEAakQA2DFACwBiZHp1", "DYHsGwLAYOHhYcxqkhQAGQBi6Sp1",
  "BwMcDMD0A1MKAD6gdAANWwBAAAlixSgDNeAFSRYkCwBi4JlV", "BQZQbGvgGAAKyphQAfcDKgAGroAgAASIWKUAZsQAqSFACwBiYplV", "BtwLAsEwGAwDBIBACTDIEAEZBkEAamQAyFACwBh5npU", "N0HBwsGDAwkAgBKhkCACNgyCANTYAVACwBhUHpT",
  "Ddg2BgAAEdB5QADU6AGwBgzEjy", "N+D4HggADXoB8WwBg2Glx", "TANwHgMeAwAA8EBgAARlYNTKADWcATqWZiQ9gRmwsywASBi5pmV", "0MDXgNeA6wFgVAGCQQBsEAysywASBi4rpU",
  "BgYAABSVcA1cA6wJQAB4oDIIAEcRgkCACOMggDYYB8MEywASBjWLpV", "BYNGwDGwDAADxwGAABEhYUygA1tAE6lmYkPYESHxQywASBi5pmV", "1YNcwMwEwIqZUAHkgMQgARYTBQywASBiVqo0", "08DPAwAA8sBgAARocUygA1xAE6lmYkPYEaEywASBh5JmT"]

private def bank188 : Array String := #[
  "BYI0nLwAAVWBFQDFQDuBwZQDAAATmIQAI8JhEIA2WAXPEElpw0SBk1mo1", "BuYGYCYE1MqADzwGM8AAE0YwMPEElpw0SBkZKp0", "BSYyYAAKTsGwLBNTKgA9EBjPAABPGYYEElpw0SBj6Kp1", "BquwbAsE1MqAD0wGM8AAEyGYYEElpw0SBj4qp0",
  "GxlgAAmwsqwLAphQAeqAmAwMUoAzngBElpw0SBjUnlT", "TAbCZ8BnwGAAHrgMAACMgqZQAa+gCpgFACcsEAZ0QAuKsILtODgBk1JmV", "kwDYUwAoAVk/AMAAPZAYAAEbBoUygA1/AFTAKAE0WCAM6YAXFWH0tODgBk3pmV", "mA2NVPgM+A1MKAD2wGUwKAEdBAANgQBAAATxYpQBnVAC4qwktODgBkWJlV",
  "NWBYJgMBgGBUwKAEyGYQBq9ACqwktODgBj5Hp0", "KTGTAABSXBwsGDAwVMCgBNhmCACPwMwgDV+AGwktODgBjaHp1", "NVcHCwYMDBUwKAE6GYIAIggMwgDWCAGwktODgBjYnp0", "BuwbAwpgFACfCAACIYDygAGsMAIktODgBizEjz",
  "BvwfA8EAACJwKmBQAicCAAbjAIAAIigMtODgBiYmly", "DQgCCQkhQADcoBHBdODgBh1Glx", "aAAH0gNgphQAfSA3hODgBhXtnQ", "G1gvEITgBg2qnP",
  "qAY8BuHHgx4XBxgg+Ub7w0Bk5OqV", "auBYbAbgGbgHsGMAg+Ub7w0BkWrnU", "BowLAcBwTCwQ+Ub7w0Bj5Nnz", "GAwYDSDvgsGKFMoANmQBIYIAz2gBUEcG+HQ0BkYpmV",
  "BcBcCw2CMlMMKAFZ3BgUEEUb7w0BkWrnV", "DQAAE8YywAATxGBYDgOCYWCEEUb7w0Bj5tn0", "0lMHBQULHCEUb7w0BjYtnz", "DhDAdmsAZrAGTAdDAABtCALFKAM+oATAyEfTfA0Bk0nlV",
  "LBGRgAArO1oFoEwGHQKZQAbRgCwQBn3ACYGQijfA0BkZpmV", "DVwFwLDYNgdMYABPHBgGQijfA0Bj2Lp0", "GgaDjw8HTGAATIQAACkqYAoAUlDCQijfA0BjaLp1", "1oGg48PB0xgAE2FVDCQijfA0BjVqp0",
  "BrwPBOeMAAnQ0swFAUAijfA0Bizmlz", "YDBgM8DPA7YFMoANrQBYIAwAQAVBBFG+HywBk1pmV", "VB1B2GwVBowIoIIo3wiwBkWrnV", "GzBzBjBYTAcEwsEIIo3wiwBj5tn0"]

private def bank189 : Array String := #[
  "G2GYcWChY4QiwBhYtnz", "cBwZwdgcDnjAAJzeEIACywBh2qn1", "1s3DgAJo2FhMAAACaMwKdQAbbgC5AA0PAGywBhWonU", "Ex4DHgOYNMwUMrAAzywBiXpqV",
  "2YJg5gxgmBzxgAEyFYIzywBh3Nn0", "mCYOYMYJgc8YABNhc8MAApMsFIAGCwBh3Nn1", "BswTBzBjBMAAACdCrLBGCwBhXtnU", "WFh2GYAAAFJsHPGAAT4ZzwwACjC4WgACwBhWqn1",
  "DbCw7DMFbAAABMQalcKwBg2qnU", "14HgnPGAATMExZgAANHQBsWwBg2Glz", "FhZAdkBmHCgoWOEIAaABhaNn1", "NuC4LDYPCYEACaIwTAQATRmEAaQgCIAaABhWLp0",
  "GhoceAgAAAUlTAFACkzAgATxMGJhAGkYA6ABg6Lp1", "BuhoceAgrMCABMhMGJhAGkoA6ABg1qp0", "BrwPBTAyqYBQAmwlC6ABg3Glz", "mmiBogdg4MVEQ4CAASBh5Qo1",
  "BsZGAACs1wXBMAAACfCwplABumAJ1LMxIHsCfCYoAASBh5pmV", "TpgAAKzqtoaFgAAAmIOKZQAbqgCdSzMSB7AmIMgAASBhYpmV", "FhYEEKZKoA3XAGQQBpeAMggDdcAZCAMCsAGUAA7yAZBAGxEAPh1vAABiYEpV", "xcFwTA8CwPBbpgPAABh6QpV",
  "G5oaFhIOEhSpgPAABhZwpV", "jIwAAVnUYYUwAoAVIQAAE5gSUAA2LgBMAAABgzEj1", "BrwPBOeMAAmIIAACYgzAAAAnYKmAUAJ2CAAabgCAAAnUCAZml0", "bISE54wACZgmLYaKAAacgDcKAVGlz",
  "G2FgYRhkYYAB6YDYAYloS", "bxwxMJIAUFoR", "GgAB64CUCFBgAF3mACAUBiw", "GjBDAptABvSALUADUEAWQUAAcFgCAXImv",
  "DTCMFNoAN6wBagAahgCGgKAUFmu", "QUBxQGoawWDQgDe0AZgAA3tAGhilAGCCADKQ+PQikkRQpBhn5plV", "aYcOHBwPAhsIA5GwAAcjAAXfYAI+PQikkRQpBhm2Bi0", "DBFBChIIbCAOxAAAKTKYAoAUlAAB2MABd+gAj49CKSRHJBhmaBi1"]

private def bank190 : Array String := #[
  "NYIoIUJBDYQBxCrIAAOIYAC7/AB8AA0BhVBi0", "3hw4TAmCoKgI0Bgzmlz", "GNYNjLA6wOINiYSIOMAANBRh5lqV", "NMBYDlgPgsDY6gMMAAvBQAZAANBRhzhi0",
  "aDGWBsYsBywHSB5MUgcktAAWYBiTFqV", "GAsBywHwWBsaGwgDjB1gwwAAcYIAABREAC8JABlIAAYBh6Bi1", "GsDgc4GQcHmhsIA5QcYQAAcoOoAF4WADIAAYBhWBi0", "N4cOEwJgaEAasgCAAasgDSoYBg1Glz",
  "ClwAxMA5MA2CYDMNTG1AGgMAKmAUAJzKZQAaAwA0MEAYK4AKjQFADKBi5pmV", "FwGM3gAABMQUUGAADKBiTEj1", "wsNsDsM2A7YDQ2EAdoO4AAO0EAC8TABMCYAAkBiVhi1", "aMHZ4CwWFgqYFACZDYKmwDgBMhphAGsIAiYAAkBh2Lp0",
  "w4cODgeBDYQBwQKmAFACuOuAADggQALxcAFQYAAkBh1hi1", "NMO0gcOOFVTAoAToeKmEAaygCYAAkBhVqp0", "GBhw4cHA8FQVBgAF42ACo4AABRhzhi1", "YGHDhwcDwIbCAOOBAAAKI4AAOOB0AC8dABU0AB4Bh2Bi1",
  "YYIoIUJBDYQByQOgAAFMUAAHJAqgAXj4AKmgAABhVBi1", "DeHDhMCYGhAGtoAqYBQAmoIAACaggAGtoAgAAJhAkugAABg5ml0", "NIoIWCwaEAa3gCpgFACbguKAAa3gCMKATFlz", "NmCmBT21AGhkAL2pAGuIA1AAYNny",
  "NmCmBTqADQ2AFyABrmAOgAYInR", "uAOAsFhYcYYHYQjSjIdCLGH6BmZKqV", "GzYBtgFgWCwDBgwaUZDoRYw0BlWLpU", "GsgEgUpjagDRCAEw0NTKADRCAFggDB1ABUZDoRYw0Bk5JmT",
  "DgLwDg+CYJwAAJzNTIKAE5mBAAnMwKbZ5DoRYw0Bl5Lp1", "uAOAsFhYWHthzAgATRsJSR5DoRYw0BlaSp1", "NbALAsFgGAAABPFTAKAE8cGCR5DoRYw0Bk5rpU", "DXgODhwMCVDB5DoRYw0BkVqpT",
  "bw4VUFQDoRYw0BjTmly", "BoCgswDKCQ1A7hwtB5DoRZSwBk5uoV", "DWgKAzAPgoJCcJR5DoRZSwBk3qo0", "NKCzAMoJC4cJ5DoRZSwBkXKoT"]

private def bank191 : Array String := #[
  "G8OFNCANiwBAANiwBJRCwBhWGly", "BR0bQFBSmNqANGoAQAAJTimUAGjUAJ1LMxIPYEpewDASBiaJmV", "BtG0BQUpjagDRuAEAACSOKZQAaNwAnUszEg9gSRewDASBiZJmU", "LAsDBiYJgVQBQApNAgDbmAF0h7A0ABi5nqV",
  "GnBwxlhYKoAoAURoBABIQaBAG3UAMh7A0ABiZHqV", "N2C4FMAUAKYgAASMHV7A0ABhzEj0", "DeHCmhAGy4AgAASoVMBQAlQgAGy4AgAASUF7A0ABh5Glz", "BpFFNCANmQB5QADZkAXF0ABg1Gly",
  "BrAbYDYBYFgsAwYMEoIAA0Bh2Lp1", "DWQGQCQEwJTG1AGkUAJg0GplABpFADkDBAGEyACIAA0BhZpmU", "B4HgODhwMAAACkqYAoAUlDC0Bg6Lp1", "NeB4Dg4cDBVDC0Bg1qp0",
  "3jhwTAqgqBw0Bgzmlz", "Lgh4A4eAMAAEZgZgmBEcAMCwBh3HoV", "DTDbAPbAOAAAlwmFhEGAADpQEAC9bABMCwBhXBi0", "DghgOGAwAACkgAAJ4nBsG4AkCwBhzEj1",
  "OBZgHZgGAACOQI4DwbcAAAFEY4BAACwBhaOoV", "NKC2A7YDAABHYEoJCI1lCwBg3KoU", "BvHDgmBNCANrwBAANrwBpXCwBg2Glz", "CoCoC4C4AAAI/AvBkDwXGgAABRhXGoV",
  "GmANpgDcGFglMbUAaWwAgAAJoymUAGlsANDBAGFeACYCQAKBh4JmV", "RkYAAKzrQcAAAJmCmgAAKBhTEj1", "MDDjhwAAAl4KmAFACstBuAADtQHUAC9rABMAAABg3Bi1", "N44cEwJoQBtyAIAACbCpgFACbCAAbcgCAAAm4LgAZml0",
  "NIIoWCaEAbdgDSgAG3YAyLQAVGlz", "0AAESwGYKYFPbUAaZQAvakAbegCUKAYtny", "BOBwOBwJgTA0IA2/AEAA2/AGE9h0AUUBRkWGl1", "BUKFCgsFg0IA3BAHQADcEAYT2HQCwBRj1Gl1",
  "bw4cOEIuehvwgEsQAAJY1BUGAAXu4AL2HQCwBRjThi0", "D4B4D4B4CwWFhWFUCANxQBHT2HQBwkBkWLqV", "RAkEQJA4ccbcVQIA3HAHT2HQBwkBj1qqV", "DXgOB4Dg4cGhAG5IAsMAAG5IAz2HQBwkBjTFl0"]

private def bank192 : Array String := #[
  "CNgFgNgFgWCwKY2oA05gBjBTKADTmAGWo5mJAewKEIlFl4dCMpBV4BnUlmV", "N4cOHCEXPQ34QCQggAASEFDYQBwsAq4AAOFgFlAAvgQAVFl4dCMpBV4Bm2Bi0", "BFBFEIuehvwgEjBAAAkYKGwgDhoBAAAKSAAAUxUwBQApKAADhoBAAAKUIAF8GACosvDoRlIKgBmaBi1", "aRQRRCLnob8IBJQQAAJKChsIA4eAVSVAABw8A8oAF8KACosvDoRlIKgBmVBi0",
  "DZQAAjCAgAAjCAzBTAp7agDT2AF7UgDdMAYRc9DfhAJOCsvDoRlIKgBl4tnz", "DYwAAjGAzBTAp1ABp9AC5AA3VAGRfDoRlIKgBk4InS", "DZQWwrBT21AGn8AL2pAG64AjoRlIKgBkWlnx", "bYVgp1ABqBAC5AA3ZAERlIKgBjUFnQ",
  "BqmNqANQYAWhAG7YAtCANQYAVNoANQYAUNhAHGQDIKgBh0Emv", "XmABhGAGjmABhGAH8HhDAd2EggDd0AfHMJMAMBRj1ppV", "EowAbDAHaMAGwwBrA4AwHdmGxCAN3wB8cw0AMBRjZLo1", "CGA4YDz1MAWAxgGDWA5hAGokALgw0AMBRi6Kp1",
  "bGBxgaawDgZgYbgcwgDUWAEw0AMBRiXKp0", "aOBjgduBgAGo0AMxSgDDhAB0AMBRh2JlT", "gwDjA4wNYDg6AEAJyYGA4GplKgDUeAGQwE8ABRi3sqV", "NJwDJwDmAcDmCAMOUAEwE8ABRiXpmU",
  "BGAZGAYeAf4BYEvAXFAA3rAFQwlwABRi1mo1", "BGA0YDuw3A7BwhgMwjIwAAVmQQBvaAKggIgABRi1ppV", "EYDRgOw3A7Bw2GA7MFYhAG94AqGAgABRiZLo1", "0cDHAyWYIAABOh3AwADUyAGYpQBh2gAmAgABRh5plU",
  "0oMoOwuXoMAA1NgBmKUAYd4AIgABRhYJlT", "a3Aa4EwW4FgAG+oAwgABRhYmly", "NdA2gsLoAADfcAZRg1Glx", "YGGBicAdGAABqhADjFKAMPUAFTwCAW0Bi2JlV",
  "wYwYqAdYWsAAGqMAKMUoAw9wAVPBoA0BiYJlV", "DSwOYHYDmCw3ADwDwYPBoA0Bh5rpU", "GnB2D4HYcdAhhoA0BhVqpT", "bHwG8EwXwFBoA0BhTmly",
  "BHgGFAZYGx0WHGB2YZwcx6BwAYBh6Rp1", "NmDkwDMPimA4wO3CeCcYQB0MA6BwAYBh5lo0", "DbDlgNjIrA5g7opBwAYBhSkoz", "FIwgDo4BnGEAdHAMowgDo4BhGEAdHAL4wgDo4BUyNQBqxADEIA0EgBiEAasQAxEAYgoAMQgDfWAHQZAABhyko0"]

private def bank193 : Array String := #[
  "CcAwyAMMgDlQOwgAAE0QADVmAFGKUAYg4AIiwJvPCwBj2JlV", "mDmD3YODCtwngAAAKIiNBvPCwBjaFo1", "NsOw/AhiuikNdBvPCwBi4Fo0", "Nj4DeCYL4GUAA0IgBAAAkIJvPCwBiZGlz",
  "GyIHIWEEAABoTACYpvPCwBiVGly", "N+D4JCjPFAAvyQAfCwBhWhix", "NCBDBPCwBhXMnw", "wGgMaA7gsLDwzD2DOCV54Aa0Bi5Ip1",
  "BphhQGFAamCgBBGwmNgAA1hgBUNilAGIuAD54Aa0BiUllU", "buBuBsEoAAhjYYMF4Aa0Bh2LpT", "BMHMGAAAnKYAAQIbCYlMoANY4AaGCAMRsAFTwAGnKBi4JmV", "LguAw+D4FMAKAFZtyAAv1QAVPAAa0BiWhi1",
  "3cDcDYLCwAAATxUwCgBPHBgvAAa0Bh5rpU", "b0HQeHHBKhha0BhVqpT", "BvwfA8EwRQFB4a0BhTmly", "FmHDgHDgGLgHNTJQAgYJQGBhTCANaIAZDH8AABiVJp1",
  "Gi4Bi4BgABBQZglMoANaYAUYIAxJwATH8AABh1pmU", "NHgMeA1MFACDgzBAAGtUAKMUoAxKQAX8AABhZJlT", "sHWB1gawGBhMAgBObClNIA0XgBVY8AABh5Kp1", "aTAYAACaIkBiQGpgoAQsGwlgwADWyAFINilAGJaADY8AABhUllU",
  "a2A2AGAWBayQANGYAVg8AABg1mpT", "w1wD1wDXA7Cw2DEHCV5YAABh5Fp1", "G2JAYkBqYKAEAgbCYwADW+AFINilAGJmAD5YAABhUllU", "1cDXA9glAAEBgbAYKQQBo5ADYAABg2LpT",
  "XHAccBhwHSAAIFA6FIAAE5MDCUylQBrjADIw4AABh2JqV", "aHAYcBgABA4GYJTKADXKAFGCAMTkAEw4AABhVpmU", "BjANjAOHAOHANTBQAgkDMEAAa5wAy2HMpIPYEpBUEAAMBRiWJlV", "C8BrwGZAZkB2AAAErBMAADQjAB1QQACQBhzEj1",
  "jAaMBgAAFMVMFACDQNhaAAa6wAjBsbFKAMT8AFQQEgABh4plV", "J0MIjAACs6AAEHgZglVMoANdoAUYIAxQQAVLAAABhVpmV", "auBrgewWFgAAAnwsowAAAJqDSCANI4AbAAABg5rpU", "DWg2g/DjgRTBxaQQBpJACAVqpT"]

private def bank194 : Array String := #[
  "N+D4HgmCAANJYAShfCwBg2Gly", "GKAGYoAdcB5zBEQAIXAlBYMOALAMBRiXso1", "GwwHDAecFMlACGQM4GMFQQCANe4AbAMBRh3qoU", "Og+g1MFACGwMAAAUlTAUAJYgAGvkAMxSgDFNAB8A8ABRh4JlV",
  "0qAyoDAACHQNhAAASIVVMoANfYAZggDFPAB8ABRhYpmU", "IRMAAKSAAAUlTBQAh8DMFaBqYCgBJhAANfoAZilAGKiADoCAABRh5JlV", "bCKmGKAFEVMAUAKIgABAEBsIAACVDYamUAGv8AMwQBipgAiAABRhZpmU", "SmpmCgBSVMAUAKTCKmGKAFMVMAUAKYgABAMBsIAACXCplABsBADMEAYqoANgAABRhVJmV",
  "GyngAAURVhEwAAoQkqmCgBAUBsJTAUAJCCAAbAwAzFKAMVcAFRg2JlU", "7AOKAxYDFgPYJwABAcBMJggASMEYJgQASMGYQBpdACpIAAKBh2Lp1", "BueYAAQJAZggAAJKDKZQAbBwAuDBAGK2ADIAAKBhZpmU", "FJlPAAApKaYAAQLAbCAAAk4MplABsJADQwQBiugAqBg6JmV",
  "BqqaYAAQNAbCAAAlIMplABsLADQwQBivgAqBg5JmU", "CuDuDAACB4DAAASsFhTKADYaAE6lmYkHsCVg6DwASBh4pmV", "Wh6HoAAQRAbCAAAloOKZQAbDwAnUszEg9gS0HQAASBhYJmV", "EhgGhgG4MKYKAEEwGwlMBQAl4IABsRADrFKAMWUAFwDwABhWJlV",
  "BIRGAAFZ1YFMAKAFUQAAJCgKoABomgAuAAABgzEj1", "NMDD4PgUwBQAowyDLhigAWCEACAWhi0", "34PgeCYIAACRQKmAoASKBAANN4AQAAJEgPgAZGlz", "BoQBBIWEcKAAacQAlgogAVGly",
  "GgABB0B8FMFACDoDOEAYOnx", "Br4KIVEAXKnw", "NGCGBTqADY+AFyABp3ACAWonP", "VoA7gTYsLCcFCmEAbIQAjYB0NyNDKBlaKp1",
  "NVoA7gYsLCcFCmEAbIwAjYB0NyNDKBlYKp0", "GrBsFhYLAYQABslADMUoAxeQAR0NyNDKBkUllT", "sGwWFgsBhGCpgUAJzcFScIA49AFRYgHQ3I0kBlaFp1", "GuHhxw4MTCpgUAJo6FYgHQ3I0kBkykp0",
  "Bpg8HE12AAfQgAB9CpgFACeOuAADkEAQALBuABHQ3I0kBj1hiz", "DXDw4cGGAADUKAGHQ3I0kBjzFly", "bIAbQVBYeAwUIExV0HQ3Id4Bm3HoV", "BYNgsLBYGIw2kBABJGkoQByOAIgTL0HQ3Id4BmaFpV"]

private def bank195 : Array String := #[
  "DXDw44cMmKQEAEsU3VCCRB4Bj0FpU", "1Fg2CwsFgjBTKADZqAGYIAxiQAVCCRB4Bi0lmT", "a8HE12AAfIIAAfILLgAA5NAFwAAsIYAGRB4Bh2Biy", "BUFQaAYAYCeFaMTKQ0BkXno1",
  "NCwsOBgGC3woQTKQ0Bj3to1", "DacJgqCoFCCTA0Bizml0", "8BQUJgmBE8K0GkwKwBkXHoV", "LAYGGgsDhbeFCCVCwBjXKoV",
  "2lwHCYJgAANTYAdVCCVCwBi2Gl0", "CmgosLAAAApKmAKAFJAANToAQAAChCoQSIABiaGl1", "G00FFhYKgAGp8ALKoQSIABiVGl0", "BrwcTXYAB6wIAAesCAABIwQAAJaCpgKAEjBwAAcvgC4AAWFUACoQSIABiZBiz",
  "DZAia7AAPaBAAD2gVF8VAABzCANAAFhXAAyIABhVBiy", "aMAwImSIABhWnnx", "ERgGBgHRoWFg0FgAGqcAMYABRhaGl1", "GxGAYGAdGhYWDQAAGqkAMYABRhVGl0",
  "b8DwWFg12AAfUCAAH1AvAUGAAWF8ACYABRhThiz", "EOAHMFmAd6HcHkhMEZbg8AkBi3qo1", "NFA7GDsLC4AA2rgBRilAGNWADbg8AkBiUllU", "NJgMGA/DjjhiwADViAG8AkBhTFlz",
  "Ch5w4eD6Nd4ACPDRAAEeEwMGKBAGkqACIAYAKBhzmqV", "BqLgPgPg13gAIiCAACIgsBwG4AAGkuACYAKBhTEj0", "KqDILCwYAANr4AUYpQBjZgA6AsA0Bh2JlV", "IhcAfAPg13gAIqCAACKgmGmAABpNgA6A8CQBhzEj1",
  "VUGQWFhoABtjACjFKAMbcAHQEgABhVplV", "N+B4LCwa7AAPHAQAA8cBeAAABOhJcAAHPYAgAAJmCABYcQAMgABg5hi0", "0IJDjhrsAA8kBAADyQGQ5UAAHPoAqKABYcwAMgABg1Biz", "Bsgj4Nd4ACOgjgUgABg3MoS",
  "EYDnA/DjicDuGDmD3A6w6ThAHQIAiAEAABhaFp1", "DUwOoMQIIqDuMOw+g7jEAABgykp0", "BoQSBHDXYAB6ICAAHogMh4cwdgADoUAQALD2ABEAABgzhiz", "BdB0DQUaFhYNAAAayQA3qsAABRiVGl1"]

private def bank196 : Array String := #[
  "G/B8DwcWDXYAB6oCAAHqgLwFBgAFh/AA2AKABRhzhi0", "UHdjBqFhYGHAAG3UAKMUoAxyQAbWACAkBiUllV", "bcHcHEHhxxwwYYABrPADWACAkBhzFl0", "EDAYMByBAhYWEhAAGtEAP2AKAKBiTml1",
  "Pg+B4OLBrsAA90BAAD3QF4AAACiO4AAOkQBAAAKEIAFiHAA/YBYABh6Bi1", "NCAIJAjhrsAA98BAAD3wGQ1QAAdJgCygAWIkADYBYABhVBi0", "NEUAACTguDE+DXeAAjMDHBYABg5OoT", "Bsi0ZPg13gAI1AyhYABg4uoS",
  "bIJcKlYABg2snx", "jAbQX4cccMTCXqWAABRiUFqV", "G/A8DwceDXYAB9ICAAH0gJQFBgAFiTAAqWAABRhzhi0", "BhmHMG+DXeAAjiAACONhYUplABuJADQwQBjugA6AADKBh6JmV",
  "YfA8DwceDXYAB9oCAAH2gKmAFACs7gAA6hAEACxLgAbKOAAkBiVhi1", "BqYHEF+HHHDDAABrlADKOAAkBhzFl0", "JNMoN8GuUz6AEaFTAoARobCwgADceAGhbDmUkB7ApPqCAB4BiVplV", "N+B4Hg48GuwAD8wEAAPzAVcAAHU4AsoAFidAAqCAB4Bh2Bi0",
  "QSEgQINdgAH6gIAAfqAgAAFJAAAKYqYAoAUlAAB1SAIAABShAAsT4AFQQAABhaBi1", "aEEhIECDXYAB+4CAAH7gKpKgAA6rAHlAAsUIAFQQAABhVBi0", "18Gu8ABFQXB8GuUz6AEVBnwa7wAESwGOAQAABg5OoT", "fA8HwPBx4NdgAH9gIAAf2AlAUGAAWKUAC54AABRhzhi1",
  "PgeD4Hg48GuwAD/QEAAP9AZ0UzAoAVMGdMAABUwcAAHWIAgAWKcAC5YAAkBh1hi1", "D4Hg+B4OPBrsAA/8BAAD/wHcAAHWYAqgAWKkAC4oAB4Bh2Bi1", "BBIBBIECDXYAB4EAgAB4EA6qgAA61AHUACxVgAXFAAABhVBi1", "GzgAATYYzwAATYXwa7wAEfBcHwa5TPoAR8GfBrvAARVAY4FAAABg5OoU",
  "bSgAAiEC4KYFACIQMAACK4DHAAYtnz", "a+DXeAAiMDQ+DXKZ9ACIwM+DXeAAiyAygAYuoS", "BpQtE2CygAWqnx", "DRghgU6gA3UgBcgAbAQAtdgAHiwCAWonQ",
  "DRghgU2gA3VgBagAbAwAjQKAXImv", "EbAHGwBjAGBcHhJ9MIA+VssMuEQlIIKBmZPqV", "BawLBpMBhQGYGF4IsMuEQlIIKBl5KqV", "aTAZMBzAMGcFIIA3YgBsMuEQlIIKBlXqpU"]

private def bank197 : Array String := #[
  "FgmAwooA6KAOYGLg3AAA07QAVPDsAgBqBjzEj1", "BpMBkwGAAAURmAYOOA4KQQBu1ACoDsAgBqBjaKpV", "GlgZYHrYGHKChSCAN24ATsAgBqBi5qpU", "1cBcCYKQjgYIAyDQATsAgBqBi3pmT",
  "MbgPAY8BrBMQABOVQJgQAJyMCmTqAN3YAVJDsABBqBj3sp1", "bcHGBxgYAACaJYE+AAPMEsC8DsABBqBjaNn1", "bocwcwYAACeJwT4AA9QTgjsABBqBi5tn0", "Lg7g9oDAAATITCLApA3CAAxqBj4tn1",
  "Boeh7CIwAArIAACbCxPgAD5BOCkDkAAxqBjZNn1", "SHIegwAAAnQnBPgAD7BOCkDcFABqBjZNn1", "JgmAwhEYAAVnTQGFUAANQEAGQPQABqBizEj1", "1cBcAAABMQZgmWUygA3kgBOBggDIdABPQABqBiZpmU",
  "DWgaAxbClMoAN5YAVBggDIfABPQABqBiVpmT", "3YNgqBDCmKUAZEIAJqBhUllS", "sBOAZqAawawJQHRdgAHlAqFZ5AkCwBi3Fo1", "DbgPgNYKguDmCAANlIASgR5AkCwBiWGl0",
  "DVgGwDVA7Cg7AAPSBMMkCwBhXKoT", "x2FhnG4UMdHmYZ6KfgAaaBjZrqV", "LANgGNgHsJsAAJojBYRwGGGD8ACwBiaKp1", "DXAeAx4DhNgABPEw4lBhD8ACwBh3qp0",
  "2EWAAEyElMKgQYAAAJcLFKAMi8AGwBg0nlT", "BDAfwX4B3BcFhYTAQATmUydQBvdADYPCgABh2Lp1", "DS4C4CwJkoIAE0VSoAN74AVSBQAkYKmSqAN74AfCgABhWJpU", "MBrAVgGcBwIYByngAAUkwMJgIAJ4ymTqAN8IAbACgABhZMp1",
  "NBgNYCsAzgOBDANUwMJygQATIZTJVAG+MAKgABg5spU", "BdsdwXApgKAEpBSAAACUg4AAO+wBYAAseIAEZEAAABh2hi1", "LAsEIjAACs7ChgABREYJCMJEAAABhXqqV", "LAsGwoYAAUxGBQjDLEAAABhYKqV",
  "ODhCIwAArOqwoYAAUITCUGEEAAABg1qqV", "NhEwAAowsphUCDAAABIIFilAGSCACAUnlU", "24LgcJglFYUygA33gBUwFACQwLBAGSGACAZJmT", "N0NCiwsUygA34gBUwFACRQLBAGSKACAVpmS"]

private def bank198 : Array String := #[
  "Bg1AL4Ay+APjDAmCkEAbSwAqkEbBYABjVqpV", "bYEYBkYBzApgKAEkTAAA1LwAY4DkEbBYABizEj0", "FgIwBiMAcwKYCgBLEAA1MQAY4DskGTBYABjTEj1", "zAiYA4mAMw8PMAAAAoiMG0ggDaiAGyQdBYABi6LpV",
  "bsEWAcWAbAh7BqYUggDamAGQdBYABiVmpU", "G5qGob4AA9MBGBIdBYABh2snz", "aIYhzBAAG1cAJQbBYABg1Gly", "BGAPYMzGAO4NgouwAD1wFikHwYABRi6Oo1",
  "0RgD2DO4NgouwAD2QFikHwYABRi3uo0", "DDAGFgGnAedxwHcGYGCqAoASUG6BAGp+ACqQfEgABizmqV", "BoGAcOAcwXgamAoAScEwAANUEAFWQfEgABiTEj0", "Da8A2NjAAAkwjB3b4AA98BjA4fEgABh2lnz",
  "BuweHMEAAbYwAlAkgABg1Gly", "FhMAjAGIwBmAABqjgAo4B2KFBIABiTEj1", "BvBnAGZwBwlgABJGRAAEhBkgAbZwAvBmBqFBIABh2GpU", "amAmAqTAcAJGC+AAPnAUlBIABhWrnz",
  "FgaDiw4RwAAkQwiqTMcAJENF2AAfSA6HSOHDgABiXFo1", "bxoLVJkHACaMJYAASYZEAAScGSABttACmwB3BuHDgABh2GpU", "amAMCpMBwAlQuXBUma4ASoUnDgABhXLoT", "GAwsJWAOVgDlMBQAkaAsAAASNAcAAHC8AIAFklAAmNNAIABiWhi1",
  "0GgtUmQcAJsLGxgAAS0EAABNhVJgOAEtBnwAB+IDsY08AABh2ln1", "NXCKpM44ATxWqTIOAE8VqkyDgBOhhLAACRgyIAAl4MkADbqAEoE08AABhWGpU", "bCLAACZCS8sFqkzHACSgrVJhOAEggQADbuAEoE8AABg1Glz", "Pg+ChgLAOYIAA28gBTgPNRQwAABh1Gl1",
  "GjgcwcI4AASkFwmCi7AAP5AeOrgNQwAABhZuo0", "GlB2HCOAAErBosKLsAA/sBI4wAABg3Foz", "BnMAMBgwHmpgKAErgTAAA1YQATg3SOACQBiTEj1", "DWIsA4sA2JggADcCAEoDwOQQAABhVGl0",
  "zAzAAAAKTsGwZA+AAPAgFJQQBIABh2rn1", "zAzAAAATIdgsKgg7AAPBgFJQwDgABh3LoV", "GGIRGAAFZ1WYIAA3DgBKBFLAAABhVGl1", "NhFgABOhAAAToSWEsAAJHAyIAAlMCMAwAAAJmDKZKoA0MQAbAAABg5spU"]

private def bank199 : Array String := #[
  "BsIsAAJ8PLCWAAEkgZEAASqBMDBRZTJVAGhmACIAYBhXspT", "NhHAACSwKwtwswSmUAGhqACpgKAEhQFTAUAJUgLBAGUSACIAYBhVJmS", "MWCwSIByIB7BMEpgKAEpAAAlKwWOOGpA0BjTml1", "BiwWDYJglMBQAkiAABJHVgscUE04ABjYml1",
  "zhw3wsJTAUAJYgAASxAANyYAVXCxxw04ABi4Gl1", "BvHx2gSgADyYBGBUmA4ASIZxw04ABiWspU", "3j4+gfAAHlQCMEnkQASYZw04ABh2qnz", "BWYEwGTAbGpgKAEtQG8AAHFcANgAWU0AD4gw04ABi2hi1",
  "G0AwGDAZgpgKAEkwEgAACSYCAAavoAJwYgw04ABiTEj0", "NMA9MAwAACkl4ByIHYSmAoASEEAACQggAG50AKigJM4ABizml1", "XdhCIwAArOsKYCgBLsBSDAABxdACkAAFlTAAqKA04ABiWhi1", "N4+NjAAATYdRgGBUmA4ASUGUyVQBokgAqA04ABh5spU",
  "aRkedKYGCpMBwAk4MpkqgDRLAB04ABhWLpT", "BuecwKYCgBKQVMoANE0AFTAUAJOgKmAoASAgFggDKhAB04ABhVJmS", "wDA4YDTA0wNcDUwFACQMAwAAEgYBwAAcZQAwAFlbAAyUcSwA0BjWhi1", "DQwOGA1g2Dw5glMBQAloIAAEtBIUcSwA0Bizml0",
  "CIYAOoYAMMDDAywNTAUAJRgIAABSQAAJRgIABrGgAyUcTwAkBjTEj1", "BgcMBrBsHhzBKYCgBIIEAACQQIAButACAAAUR2SjiSAABi6Gl1", "BowcYG4eAh2EpgKAEhgQAAJDAgAG68AOqjiSAABiTFl0", "Bp4GRxdgAHrwCMCTiSAABh3Moz",
  "BrwZHB2AAexAIwJSAABg3KoS", "BgwgGDGDA4A7CUwFACSQIAAEkgQADdqAFFANNRQAABhaGl1", "DRgwgGDGDA4A7CUwFACSwIAAElgQADduAFFANRQAABhTFl0", "aeBygAAljJTCUAJKCoDAqTAcAJNAymSqANGEAFQAABg4spT",
  "fAGBrA6B+HMEpgKAEngQADd2AFUDKgMwRIAABh5Gl1", "Bq4GAAAmiUHRgAASYbg6LsAA92ATg4RIAABhXFo0", "DAwwMAAApKwBB4cwSmAoASmBAAAlMCQpoAA0Bhzml1", "MDDAwAACiPhzBAAASqB0kBQwDgABh4Gl1",
  "DBjBgAAFMXDRDsJTAUAJXAgAASuBAAN4YAVVLAAABhTFl1", "BoAACdCeBygAAkYMlMJQAkECSjAMCpMBwAlkDKZKoA0bQAbAAABg5spU", "DeVIOUAAElBkphKAEhgTAwVJgOAEtgZTJVAGjeACAWLpT", "a4qmAoASKBlMBQAl0CplABo4gAqYCgBICAVMBQAklALBAGWKACAVJmS"]

private def bank200 : Array String := #[
  "BdAboG6BwmpmKAEpmphKAEjgaDAwVNgOAEvgZTJ1AGjmAD4ToAW0Bi3sp1", "GtwG3AcJYAASRkQABJIFwGCQEAEgQGQQBo6gAzoAW0BiXqpU", "cM5AM5AOE1MxQAljNTCUAJLAxBmBgqbAcAJBgKmTqANHcAEQnQAMBRi3sp1", "EwGB0BnQHoKYCgBISAQAACiIAAEhIBAANbMAHRCdACQBiTEj1",
  "DZCeA54D4sJTAUAJDgIAAEhwEAA3pgB1kOdACQBh5ml0", "BYHkpqZgoAUmE1MxQAlQzUwlACUQJwZgYKmwHACRIDKZOoA0fQAdC9ACQBiYMp1", "DVYSwAAlwyIAAlMCoDBICACRYDSCANH8AG9ACQBh4KpU", "CETAACkgAAFJAAAKYwlgABIQZEAASqBTGAYJAQASNAaQQBpAgAjINACQBiaKpV",
  "DZThFTPFACiMpqZgoAURlNTMFAChDCamYoASMGamEoASuBMDBU2A4ASPAZTJ1AGkGADINACQBh2Lp1", "bCJgABTHVlhLAACSgyIAAlkCYGEgIAJIgNIIA0hQAdACQBhVqpU", "NhFTMUAJOCpgKAEnBUwFACWwMwSmAoASTAVMoANIcAFTAUAJFwCpgKAEnYBYIAy2wAdACQBhVJmT", "DYRwAAlIMi9CzBKgoABpEgAmQK9ArFKAMt0AGQBg2JlS",
  "OOTAOTAMwWBYJCjcL7MEQLCwBj5Fp1", "BugjAaMBmEwAAASOgEAA1xwAbg7MEQLCwBjTEj0", "IoAyKAOYGgMDCYAAAJHwCAAa5IANClmKGrCwBjzEj1", "F3CIwAArOzBAAASIQAAJIQCxSgDLlABUswwLCwBjXplV",
  "NrgOuA3Bj8NZMBQAkwjAMEpkqgDSTABswwLCwBi5spU", "20DtA6MxCTAUAJUJgYSmSqANJUAEwLCwBh2LpT", "hIDEgNYGg8OYIAABOXgsKGpA0Bizml1", "aYZhpgbDCmAoASmgGwAAcrwAwAFmlAAqGpA0BiWhi0",
  "CgYoG4MNBQYGCqAoASVgGgBABSUoEAa6oAPhQ04ABiYnqV", "2YJgaAwMFMBQAktAKoAAEloBAANdcAGhQ04ABhzEj0", "G0B7QGKBlBwoYAAUmQoCABJwTAwkKBAGk+ACoeBpA0Bi3qqV", "DCYJgsEMFMBQAkxAOgAASYgEAA12wAVDwM4ABiTEj1",
  "DFhYQiMAAKzrCmAoASrgFIMAAHLkAKQAAWa8ACoGA4ABh2hi1", "GwiYAAUISWYIAACWgyAAAEmoBYpQBl8gAmA4ABhXplU", "NzzmCMUAACXgqZQAaU4AKmAoASbgFTAUAJWwCwQBl9gAmA4ABhZJmT", "Gpp2EEKplABpUgAqYCgBJyAVMBQAldALBAGX6AC4ABg1pmS",
  "CWAMsDIZAykA5qYSgBKTwObAUAJDAmBgoSmTqANKsAHQvRigABi2Kp1", "akwBl4ByIAAki0GMBwUggDStABvRigABiYKpU", "BAsDlOEVM8UAKSyBmQHNTCUAJYzYCgBI4EwMFCUydQBpXgAyDRigABiWLp1", "GpYBsgapkByIAAkQyBAAkkCYGChSCANLEAHRigABh1qpU"]

private def bank201 : Array String := #[
  "apgKAEmGYJQAAAksCpgKAEoYBUwFACWcAsEAZg4AJigABhYpmT", "IWAMwoMBg5gAAAlFAIABr3gAjBqHAkCwBiTEj1", "NKgPYNgsJoAAJozUwlACXCMFMIA0DwAXAkCwBh2Lp0", "pMMBhgfhzBAAGgiACUCSGAkCwBiWGl1",
  "EwHrgFwBzQAATIZqYSgBIwQAACiM2AoASmBGAYJTJ1AGl2ADoAkCwBh6Mp1", "aWB0BoBzQAATYZqYSgBJQdZsBQAlUCYGEpk6gDS9ABkCwBhYsp0", "eBngbg4KYCgBJwTDAAAk4M+AAPFQBtAQ8ABRiZNn1", "CGAaGAfgwIeHMEAAAUR8CBDQcA0BiTml1",
  "FoBloB7UHIgACVgqEgQAJbAmBgoUggDTDAB8AcA0Bh4qpV", "WDWDMPAgsIAAAoQ6AABoOgA74AYIABhzFl1", "TBMBhQYapgKAEq4BVAAAlXAIABsAgAkvgCgABhTEj1", "aAAAm4KmAoASCBmCpQAAJAgKmUAGmSACpgKAErIBUwFACX0AsEAZjoAKgABg5pmU",
  "BsiqYCgBIYGwgAAJBgKmUAGmWACpgKAErYBUwFACX8AsEAZj4AKgABg1pmT", "NKFmCFBVC6BQEBWKUAZkIAKgABg4JlS", "ODh0HQaEJYAASmRAAEjgRgpBAGhOADYKAAYBh1qpV", "YGGB7VAcwQABoUgAigaCA6AAYBiVGl1",
  "HBw2EsAAJYyIAAksCqqQKAEsRgpBAGmmACIeAAYBh4KpV", "oohEYAAVnYSwAAkQyIAAk0DrIEACRoCYGFIIA01QARAAAYBhXqpV", "BsIqZigBJhUwFACTCpgKAEngZggAAJHgKmUAGmuACpgKAEs4BUwFACQWALBAGZWACYBg5pmU", "EIqZigBKhUwFACVCpgKAEogZgpTUzBQApIAAEkQFTKADTZABUwFACWkAqYCgBINAFggDMtABEAAABg5pmV",
  "2EcAAJcIAAEuEAACUwMwQAAEkwFUAA02wAQAAJawCAABIPAFilAGZeACAZJlU", "GwipmKAEhBUwFACQgqYCgBKoGwgAAJKgKmUAGm6ACpgKAEtoBUwFACQiALBAGZiACAVpmT", "BsI4AASMExbhbCXBQADTfAB3gUTAVilAGZmACAVplS", "0AAPNwBGCGBTqADThABcgAaHIALXYAB5fACAYInR",
  "k2j5+EAjMW0fPwgEZbR83CARmj54QB5yALm0fPwgEZMIwVSdQBpxgAobR8/CARmk0gDQ7ABfSeEAeYQA6L7pe8VJVAtRm5nqV", "KwKwJgsGwJwGwK3RfPIdBQIBRlaPp1", "DbguCw4eCoHgpfPIdBQIBRk3kp0", "bsFhsBhGGNeoACJDPIdBQIBRj2lnz",
  "NgsNgsIwfNrvwAE5fNQABOTCMMaib6OxwgFSGMaJ5CYAIBRk6Fp1", "Bvhx4cRg+bXfgAJovmoAAmixMJaJ5CYAIBRkUFp0", "NjB8mu/AATxfFQABPGMnwa78ABPHV8Gu8ABHhAABHhKAoMAAs/YAF5CYAIBRjThiz", "GHkB8gfkB8gbCIAAbFYAIjNPITANDKBlTEj1"]

private def bank202 : Array String := #[
  "DUwMw0wMw7guAwgADTzABlsOZSQPYE0TAmAADKBi0llV", "GHQaHQaD4Nd4ACKggAAioO4AAOhYAQALQCABMCYAAkBiVhi1", "Dfg8Pg8LCwjgqYQBongAiYAAkBh2Lp0", "IBAIBDjgAAApKmAKAFJlCphAGiiACYAAkBhaLp1",
  "NCAQCAQ44VlCphAGimACYAAkBhVqp0", "N8OPDioKgYYAANFUAGkBgzFlz", "QODODrCwrAANP8AFQWw5lJA9gTkSRAGh4Bi4plV", "sAZAHYBkAaHAsDAABsdgAvYPgGh4BjTEj1",
  "WAqWBMGxwMSmTqANQMAF7BAGh4Bi6Mp1", "BpwanBYWEoZKZOoA1BQAbBAGh4BiWLp1", "3YLDYGIwa9QAETgZBAGh4Bh2ln0", "8OPDiMH0a5+AApL6FAAFJyYqAIAJ0KO8AB4Bh0FqV",
  "NsIwfJrn4ACiL4lAAFEYyfBrn4ACiKr4Nd4ACKwIAAIrAgAAJ8OAADpCAEAABPQQALQuAB8AB4BhWBi0", "G+HHhxUFQTCmUAGoaADLUczEgewJ+D4Bg0lmT", "JAMpAPQoqwsMUygA1DwAWCAM2MAFyQGjASBi1pmV", "2j5uEAjEC5snz8IBGIFDXz0IBGIF84IA9nAFTJ1AGoiADMIA1EQAZiAM2UAFzUPn4QCMQMwgDZLABcUYGvPLAhkXkp1",
  "FQdhxmgGxmgHZa5IDXg0Bi6Pp1", "BwDwLBhEUwAoAVx3UAA2TwAXJAa0ABiTEj1", "DdgsODCMEe5sPAARuBhwJAa0ABh3FoU", "BCigABSTCMKAQAJ0NAEAE9BbTAAPS4AVE4A0ABiUFqV",
  "Hhx4EQooAAURYmKAQAJ8O1AEAE/BE4A0ABhykqV", "N4hJQAApjq+DXeAAj0CAACPQIAACYggAAJhAqYBQAmIOAAAJvAgAWikAC4A0ABhXhi0", "N8OPBiYRr1AAR+Bk0ABg2lnz", "Ck4QB03ADKcIA6bgBjOEAdNwAwnCAOm4AXzhAHTcAKmTqANSEAGYQBo8gAzCANSEAGYEACagtngAHp8AMwgDZbABHwAABhSkp1",
  "D6Nn4ACIYDGD5td+AAmi+agACaLExMCABNwZgIAJnA6ogAABhUFp1", "CBAgRGD5td+AAni+agACeOWTAgATkHaYCACaQKogAABg6Fp1", "DYwfJrvwAEyF8VAAEyGMnwa78ABMhAAATIXwa7wAERwEAAERwEAABOwQAAE1gVMAoATsHAAB09ACAAAnkCABaMwAIgAABg5hi0", "NjB8mu/AATYXxUAATYYyfBrvwAE2FlfBrvAARJAQAARJAdFaFQAAdPwA7CgAWjUACAVBiz",
  "DQAA+BAEYIYFOoANSsAFyABpBgAvg13gAIlgLXYAB6pACAYInS", "NAAD4MARghgU2gA1LQAWoAGkKACaCgAB6rACAXomx", "DQAA+FAEwjBTqADUvABcgAaQ4ALXYAB6tACAUFnQ", "2HAUwjBTaADUxABagAaRIAKvAKAUFmv"]

private def bank203 : Array String := #[
  "NUygA1MwAQADSLABAANTMAEABnDgAgAGzaADSQC2h4aFdRBFWkkO", "aplABqagAkaAKmoAoADOJABm8AUXCpv7JkSkkN", "N4sAUAFUNAAnAlARy6AAipv7JjVDks", "aACqHgAUigBQBHL4ADv7JiTjjL",
  "BtEQAtCUBHMIADv7JiUDkq", "E4AcDAHQ4UMAdzDGWCAkWABiXro1", "BrTAGwmBuDg4ZxCAkWABh4Gp0", "2cCYGgvAQYBgYkWABhXqoT",
  "cIGANwoYA7uEWAAE5mGMlYAWABh4Po1", "DbCEWAAE0QAAE0aYDAx1J8BTDYAWABhXJlU", "BsGAbhRgHd6zDGWABg4voT", "PgZoA7Dg0D+gPoPDAwwwoCgABh3Kp1",
  "BrhagHR1AdgxMMYoCgABhXuo0", "NfQDteg5gMDAwMdSfAUYKgABg4JlT", "GcA3CGA4MA7C4RYAATmtgYMQY4AABh4Po1", "azgG4QwHBgHYWAAAmjWwMGY4AABhYvoU",
  "2EWAAE8dZQmAwMDHUnwFSC4AABg5JlT", "WBYJQLQIRYAATIYwMGFJBmgABiYPo1", "aBoNqBQAAATYUoU0GgABh3uoV", "CwLA4gHsQcwGAAACdDGBgwpIEAABh4voV",
  "4OGwiMAAKokWDEIsAAJ8Mwwo4wAABh3ko1", "ODhqutgwAAAmIMwxilgAABhXtoV", "DQAAE6GEWAAEzBAAATMGAAATkFslsOiHMBOhmAwMDAx1J8BRQNgAABg5plU", "DeWEWAAE1BUWsWwYYYMdSfAUcCAWplT",
  "bMEwOAwUAXImS", "CVgDl4Axgl4A5iAASlIJxzBMHA2ABkYMp1", "NuCYGguA4EGAYGPDBMHA2ABj3qoV", "NgwDocIMA7C5hjDBMHA2ABjZvo0",
  "OgdlAGMHQWUAcxAAJEMoUnMGwA2ABj4Mp1", "DhsGAbhBgHYWAAAURmGMEMGwA2ABjYvoV", "NUIRMAAKY6yhMBgYGOpPgKqBMGwA2ABi3JlU", "BQmCwUHUhAAKS2dHLYdGPMBSaACAFJnRh0BzAS4WHEMEwcaABj3KqV"]

private def bank204 : Array String := #[
  "dNCAAVls5OWw6GPMBWbDjXUhAAKItnRy2HRjzAURwwMMEUl5xUOpxmP1EXJpWqqV", "104QACmLZycth0Y8wFMbWU2uWw6MeYCmMwGBgYGOpPgK2BUl5xUOpxmP1EXJo4JlU", "6cIABQhbOTlsOjHmAoQwiYAAUkAAApMAAAUIZTa5bDox5gKENgwwwY6k+AroFSXncOpxmP1EXJoaJlV", "104QACjC2cnLYdGPMBRhhEwAAoirMtgwwwY6k+Ar4FSXncOpxmP1EXJoWplU",
  "GyEAAlIMwTA4NkMABKQRgqXncOpxmP1EXJn3ImT", "bMEwOFijBXncOpxmP1EXJnWnly", "3YFgYsDA4DguHcOpxmP1EXJm4Fnx", "b4OGcMKChenGx9SAxBFyknw",
  "bnFQKCgoenGx9SAxBFzBiv", "DTCpxmP1EXJk2omO", "BphRmP1EXJkTllt", "DRgMdCfAUeAnQwCjwEwP1EXJjTkkM",
  "NGAyZAUiAgApEBMFEXJiUEjr", "GmOhPgKTATJkBSYClAR1mAA3JhTDkq", "EgHRDgHxRTgGLgGLgHZBgegYMgEABi5vpV", "BvQPgDBIYMgEABi3No0",
  "WA4P4DsOOqA6MkMvwEABjYqqV", "NgmBTAMYAAACiJh2xkhlgEABi6Oo1", "b4WCsBmGrHUhlgEABiXIo0", "BtAOAfFBOAYgIWRlgEABh3kpT",
  "G+EQZ4CDFVgEABhTlny", "1wGCEABg2onR", "HAdKAdKAfh4YIMU4dYxz2gABi2Fn1", "0FAMFAPwI7BMwMFDwxz2gABiXqmU",
  "DVYDGDwMM4Jw5z2gABh5Ooz", "DVwMwEGNQr2gABhXIoy", "BrgoDBWgABg4InR", "BgDqCcaAARmcYKWZNeQIy44gliAABjYtp1",
  "/gOw3jnGgAEUZxgpZk15AijTkgliAABi6Rp1", "Df4DsOOUAAI4ygpZkx5AjjUgliAABiXNpU", "bEgAESHwiQACJgsjBSzJryBEhjAACJDGClmTHkCJDQliAABh3Ioz", "IKAOiiHAPgQpwDDgMOA7L1gg2AABi3kqV"]

private def bank205 : Array String := #[
  "N0PDwBwDygnANirQE/CYBABjzln0", "BqsBmDHKAAEeGUFLMmPIEeGjLAABPGE/CYBABjYupT", "SUAaQdKAcwVOG9xfCYBABk4np1", "kwDMFDpgOmAzDTA9MNwxxfCYBABkYkp1",
  "BqmAYwAAAJ4mHGAAEVBjBSzJjyBFQYAABOhnLBfCYBABj5uo1", "arAZhGWAACZCxygABFwZQUsyY8gRcGjLAABPhrBfCYBABjYupU", "GqwGYMrHGAAEZBjBSzJjyBGQYRZfCYBABi5Ooz", "DQAARsFwAABEoFkFLMmPIEbBGCpfCYBABi4onS",
  "G6LQcKYVCYBABh2InR", "G0wGEY60+AoWARABg2plw", "FQDQO4DHA7gMAAISmnhCAEABi3Lm1", "OAsDcg8Mgq0ECAEABiXIpV",
  "3gHAPigHAMQLgOyGDECAEABh4vp0", "bggXAeeBcBsVCAEABhTlnz", "I6A4D4oDgMQLgOyMP2iigEABi4vqV", "G6HgIC4B54C4BsVaWAEABhzln0",
  "aMDgMCQRksyR5Ahw2AEABhXNpT", "YzBQpAAAnJgcHkaLMkeQICDWUMAEABiWrqV", "aTgGUBOAYAAQMFBgUMAEABh3Lm0", "BNANNAMAAApMIlABBQZkInABBQbCMeKfAUfAKjgEPEABi1po1",
  "TgNOAwAACiJUBqBUBxIACDg6YGGKSAPEABiWro1", "FwXBsHgxsBhWqWBoEABiYFn1", "DQ0PAQ3PBilZSQAEABh2Fn1", "NZbgGAAABPhuA4IAABNQaQAEABhZupU",
  "3QMBF0FCcWEABg4upT", "1QcFAYKEABg2onS", "CbAMMCw+Bs4gAJSyM2qWZOfIEprTxwSIABi3Np1", "DWyjMABJFkZQapZk78gSRkIABJGEZMapZk78gSRbKIACSLIyapZk58gSRrxwSIABiXIpU",
  "BMA3gMBMA1gbOIACWLIzapZk58gSxpTwAAKTaOASIABiZOp1", "GiYBvAYCYBrA2UQAEiFkZNUsyc+QJEMrOASIABh5upU", "CwMsDMKgMINZRSzJM+QKSygiABSY0WZI8gQWBMwQAIABiXtqV", "HBwbERAAVlkYNUsyRnyBWbDYNZRSzJM+QKIsoIgAURpwQAIABh3sqV"]

private def bank206 : Array String := #[
  "3YNgg1kVLMkz5ApiyAiABTGEWNUsyTPkCmOphUY54RBkJ/YBRmTln0", "BISBYEwFgTBWBj0T4CnYBPRgFOwCoRjnhEsJ/YBRm3kqV", "D4PgGB4BgSCggAEjBjRZkjyBCYHTMMc8LpsJ/YBRnXtqV", "BwcNCw3QUJiVcMc8LpsJ/YBRm4vqV",
  "3YNgUGFAwiWMc8LpsJ/YBRmWln0", "PDwbEiAApLIwapZkmfIFJwAAApMIsapZkmfIFJYoAAAowxjnhEsJ/YBRl6Fn1", "G+Hg2JEABRFkYNUsyTPkCiOKsVSxjnhEsJ/YBRl2Fn0", "BrYxAAS0FkYNUsyc+QJaC4AAAS0GEWNUsyc+QJaCMFTnhEsJ/YBRlZInT",
  "GtjEABLwWRg1SzJz5Al4NHimFXhEsJ/YBRk2InS", "NgQAEAQGmBkDAAgCAmEY60+AqWAREsJ/YBRkWplx", "G0wBgphHUwCpoBsJ/YBRjWGlQ", "BtgYTBkyAr0BABXoCJ/YBRizhiv",
  "BswDBGBjoT4CqIBOhgFUQDYBRhTkkO", "YBgYBkYBwYBvAmYGAYGooocgEABjVEmV", "BpMBYbhmwCuAawLgZgoocgEABi5xpU", "GlgcdGeAtAbgwocgEABiYmpT",
  "F3iYAdDAGTAdMB0wHWMU0FlABjWHqV", "NxMAPEwAxMAzgxgYMU0FlABi2qmU", "aMAebAHmwBmwGobIKWZIjyBSRgzAwyximgEABi1poV", "G4sAeLAGLAYwahqmBhhimgEABiVGmU",
  "BozAGynMAdcBuHMSmgEABh5Poz", "Bo2AZ2AdoHR2WgEABhXtoy", "1aA6MwqEABg0Fnx", "XMBhsdHcC0BqDQdDhg2AABiaRp1",
  "G3MBhsdHcC0BqFDhg2AABiYmp0", "Bph2QHIdBg2AABh3Noz", "FCFgBuDhsdWAawasBmDDhhmaAABi4mp1", "FwaqwBgAAJorB1wG4cxOOGaAABiZuo1",
  "G6CuAcZOedGwYCeLh2gdHZOGaAABh4vpU", "Gq4Bkrh2gdHZGaAABhZOoz", "GrQG550MGAiINGYVaAABg0Fny", "GugZi0ZhUATlnR"]

private def bank207 : Array String := #[
  "BtGBgY60+AryARABg2plw", "B0DsHDo7A4NDZCZwAQlQhAaeABh6Mp1", "NdA7Bw6OwOBkJnABBFQhAaeABh2Kp0", "NOA4GQMACGMwaeABhXKmT",
  "GxVA0AIEMqAoAQIbCwPBgFAIA6eABhVGoS", "uBrgbQZ2AegdgGYVKCAkeABiUFn1", "NGDYBgrA4SKACFCsHhCAkeABh5wpU", "Bph4GEJFABDhcBCkeABhYLpT",
  "OMAbjAGMGmxkSAAgIMYGGOAElABh6Lo1", "GuMAbjAGMGmxkSAAgYMYGGOAElABh1mo0", "B4GGAeBtoRAAUmYODk4AeABiWKqV", "NwG3AYwDA2hEABRFkKHABBwT04AeABiXMqV",
  "6BugZhpg2hEABTFVkKHABCQVC04AeABh3sqV", "a2JEABQhAAAToSVkDAAhYIwI4AeABhXKmU", "Dbg3guD5YEABDQRgGAAACSgseABg5KoT", "BuhyGhwIACHgmBg4ueABg2KoS",
  "FgbQNBrQHCLnsapZjoT/+BKYRY1SzJz5AlK0BgABAIGC2SU0yc+QJSMDFghjoAABi5Lm1", "axmBhBrJKWZOfIEkWSRAAkjRGSzJHkCAwIhjoAABiXNpU", "GhKbXPidHcMBSZTZFz4NUsx0J//wKTKbnnRmDAUmU4Rc9jVLMdCf/8Ckwa57JqWY6E//gSxY58zodGAljZWCH4AABiZPp1", "1sSIACiLIwapZkmfIFEVYRY1SzJM+QKIwaySlmTnyBIhZJEACRDZCH4AABh5upU",
  "bBrnsipZjoT/+BJhY58DodGAkwwi57GqWY6E//gSYXPOgwYCTCYVH4AABhUFnz", "2DWRUsyc+QJULIIgASoYRY1SzJz5AlQ0phUATlnS", "GwIACDQNMgYAEGgTAwMdafAUSgCAWplx", "DaeFMDA6mAUTgCAWGlQ",
  "DFgDCmADMDDgqYAOMLwVAU9CBABkYKpV", "DagkJCgVAU9CBABj3Np0", "JgiYAxgGBoJMA4oJx3AU9CBABkZwpV", "aCYAcwAAAFESTADcHCYvHAU9CBABj6Op1",
  "NBYA7DUlgDoosnAU9CBABjZOp0", "DdgaCQ2CgwqU9CBABizlnT", "LwDsLBQz4DPgOpDGg9CBABj4Kp1", "3+A/CEqAAE0eOYKjGg9CBABjYIpU"]

private def bank208 : Array String := #[
  "Q8PABwA8GDECHADYoAAIGDSGKYigBABjykn1", "aYZQFBVAahqmKYigBABjYNpU", "EsBmBhKeAABSawOsDY6U8AACmNIZIigBABjZQp1", "BssBmBgrWB1gbHEsZIigBABi5wpU",
  "BqsBuHKxjBVIigBABiZIoT", "auB0ZmFSgBABhWooS", "BswUYGBjrT4CkUARABg2plx", "wzKCQMKNkDlRZkh5AjN7xCVgABi2nqV",
  "2Q2QOoKgZAwAARRTxCVgABiYLm0", "aDYKBWAM6A9gFYAzCqxbCVgABizlnV", "BoweBQDAkEprMkPIESFbCVgABiYNp0", "3AGUDgNwBgAAiwmGMDhiCVgABi4Lm1",
  "BtwDAMAAABRG4DggAAChDWCCVgABiaQp1", "BugYGGugoTLCCVgABh5Qp0", "DVBwUBgqVgABhWooT", "B0HQFgTAWBMFYGO9PgKVwBO9gFK4AqCCQsABiSkn1",
  "2DYFBjhQMIAAITA2qCBxoABiWln1", "B4eDZEIACsslFqlmSY+QKzhGsUAAEKgZVQQKAABh2Fn1", "DWyhAATIWSi1SzJx8gTIXAAABMhjJjVLMnHyBMhGCoQKAABhZooU", "BrZQgAJsLJRapZk4+QJsNDKYVKAABg2IoT",
  "GxEABHQZgpkRgAR0EwMDHWnwFMIAqAABg2ply", "NmCvFMDA6mAUxgCAWGlR", "b8LMAwRgY6E+AplAE6GAUygCATkkQ", "PgMDDjiorNkT5ZP/yQlBm5xqV",
  "KAoLBUJ8sn/YFBl3Np1", "HgMDDeJWscJ8sn/YFBlaOp1", "a4OAwThPlk/xABkWoo0", "DAwwODgDzhwo4A2Kg86MGAgwwfgAEGGjA1FEHlk/xABk4Fn1",
  "asDg4AAAFEWBgqsEHlk/xABkaIo1", "1woo1wwqEHlk/xABj5oo0", "a4OAwXlk/xABjWnnT", "FYBuDhGBuBeAYvAGxUHnRgwEDBg/AAIGDdgfmq08sjxABk4Fn1"]

private def bank209 : Array String := #[
  "G+HhMIABNFwq1SuABABi3Hp0", "HBwjA+F4DLwDYqB0IMBBwYIABBwbsD85iuABABjXloV", "Brg4RgfC8Bl4BsVB50YMBCQYPwACEg3YG5iuABABi4Fn0", "CcBrBrBuidCQYCbDoDBVIpiuABABjZoo1",
  "BRHRgGDwuA4IAAAoQ3hiuABABi6Op1", "bqYGAhoKEyxiuABABiYup0", "GuDgoDBSuABABh5HnT", "OidCQYCcuDg6J0JBgJmCx0ZKWY6E5fwJyMFSqSOABABi6Io1",
  "GgAAJouDgAAAmoLJKWZMHkCaIwVWSOABABiZnnV", "GuidCQYCeNFDonQkGAm4LHRkpZjoTl/AniYVSOABABh5oo0", "aS0USKYVOABABhWHnT", "GzBRgYGBjrT4Co8ARABg2ply",
  "CgcHAoBgqxS0gEABi2oo1", "0LgGAYMgsKWx2qAEABjYuqV", "1hwcFRgqx2qAEABi5Io1", "Bm0UaskQQAKyYVWKKAEABiaIo1",
  "Bqg4OCgMFKKAEABh2nnU", "10ZnRTDAUlk3Rk1SzHQnn/ApNFDonQSDAUmU3RY1SzHQnn/ApJhUo4AABhaIo1", "a2cEABRFk5NUsycPkCiNFCphUo4AABhWHnU", "GyCAAkIMwUYMkGABIQTAwMdafAVPgC4AABg2plz",
  "2YKMDFMDA6mAVQgCAWGlS", "NgdCDAQ+Bg86MGAh8DMAwRgY6E+AqjAE6GAVRgCATkkR", "BoILYGEwZMgKUwBOgGAdVAIAA6qAQAUpgCAXhiw", "bwxYZMgKVQBOgGAdXAIAA6uAQAUqgCAXBiv",
  "BswDBGBkyAqpAEAFVIA2QKAUEju", "DWGEMdafAVVgCAWJlt", "1hg6mAVWgCATFlM", "NMdCfAVXgCZMgKrwBMmQFLoApQEADwACATDkr",
  "adDAKsQBsQFXwFAEAEQACAUjjK", "MxEA+DEA6KLCwhC0JWYTvfMYp8zCoR0JRr5qpV", "GuFhXgGHgGYTFMQwCkWAQzC2rmMhc2GhNBKBL1omU", "GiIB8UUWFhCEQzC2rmMhc2GhNBKBLXqpT"]

private def bank210 : Array String := #[
  "a0FhQYQgIUIAKBhTllS", "SwD0Nj7A7DMJiUGwAUKBi6Mp1", "1LAPQ2PsDMJiUGwAUKBi2rpU", "HYDWwGACWNhjBAAAFJMKYhgFcJigiAAKBi5omV",
  "GuwGAABIhsMYJUwpaGAUIKgiAAKBiZIl0", "a+BrYDABJh4zCYpiGAUYIiAAKBh1omT", "NfA6XjMJiloYBSgqBg2Ily", "JYDHAxYDYywNhiw+LsOUDc0B5AEkBjZyqV",
  "axlgcWAcsBsMDwHxxygJAEkBiZKp0", "DYsA+OWA1DMJwpAEkBh1HpT", "MAMYIAABOTBiGAVoKgwDsAkBi4ImV", "GAN4N4MIAABNFimIYBXgqHAsAkBiZImV",
  "G0bwcaGgxTAgATxnAsAkBh4Lp0", "NYdAY0DCJasAkBhUFlz", "BG8AhwYXDFLQwCigdsCgABh6Il1", "a8AhwYXDFLQwCjgdsCgABh5Il0",
  "MQG8AgQoWxUAQAKTEaGsCgABiZrqV", "1hQMJVbAGACiMuYGACZDMBACTgmsCgABh3lp0", "DHxa4yS4kCk4AAAUliAAAKYrYAwAUxlzAwATYZgIASkGsCgABhaFp1", "bj4tcZJcSBRHFWIllzAwAToZgIASsGsCgABhVlp0",
  "DbAwmFsAwAT4eUAACWgoigABgzhiz", "BowXHHiqQBUwKgABg4HlS", "VgPKGKMDjA7mA5gIASCBvHrKAABiXlp1", "bIBACSLheHhXrKAABh1HpU",
  "C8DCDhwcNwyMvF+KAABiZIqV", "YN8LgODj45YAAACiN4sKAABh6KpV", "NMBDQUCMjnDWsKAABhYqpU", "NMDCYWDWDAAAksCiKAABgzhiz",
  "aoDBccTQqkAUCAqAABg4nlS", "LwDUOcAAEpnFrjJuJAlOhYXhKJHAAkBiXqp1", "GyAQAkjIBACRgvi10jJuZAkjKAACSMotcZNxIEkfCpHAAkBh1HpU", "M5YDrA5wAASxnFrjJuJAlioZhOEp4AAFJnSAAkBh6Kp1"]

private def bank211 : Array String := #[
  "NzlgOsDnAABIhnFrjJuJAkQmE4SngAAURnG8h8IAkBkWKp0", "CTAOU8AACk0wHOAACTDOLXGTcSBJh0BglglPs8h8IAkBk5Kp1", "GyYBq0wHKAACVDKLXGTcSBKhEBglgvs8h8IAkBkZqpU", "BSZYDlPAAApjWBzgAAlwzi1xk3EgS4TCcJTwAAKMMos8h8IAkBkWKp1",
  "GqywGS1gcoAAJCDKLXGTcSBIQTCcKWs8h8IAkBj2KpU", "QEFIDIzC4YpaGAUmA7azyH1gABkYIl1", "MMKBhatgBgArMugDABRF8WuoZNzIElBNazyH1gABkXlqV", "wwYSq2AGACqK6AMAFMaAIASKBVazyH1gABkYFqV",
  "Mx8WuMkXEgVR1Vi1l0AYAKENAEAJCgNazyH1gABj1lqV", "DbAwMJhbAGACjCygAASHAUSzyH1gABjThi0", "GgAAS0EAACSwL4tcZNxIEtBGC44oAACRICpAFOgLyH1gABi5HlT", "N8VoUwiCKLBVIAp8BH1gABh3nlS",
  "2YJgMHCMDHcnwFBEANgABg4JnR", "CYJg5g/DiDODMHxnwACMpawDQUKBi3np1", "NeAhANoCEA7AwrCwqwDQUKBiTllU", "3w/g/DfHAAEcRgMLQUKBh2rnz",
  "DwWAxAHQMQB2BhCAhWjmAGAKBizllV", "NuC4DgGB8Z8AAiwmDmAGAKBiXrp0", "EpAHKQBvjgACNCMBYGYUlmAGAKBi2rn1", "Lg24AAACiJwDBTAgATITCUGAGAKBiaLp1",
  "N0NDVQMKYEACbCxGAGAKBh4rp0", "NUFAYKlMJaGAVmAmAKBhXolz", "aH0HocYPm1xk/iQJy+agACcmExOCAAUKBiXrp1", "CMHya4yfxIE0XxUAATRjJ8GuMn8SBNEAABNEYLTCloYBW4C44AAKBh5ol1",
  "DYwfJrlsMn/SBPF8VsUwATxjJ8GuWwyf9IE8VsAwATxMJimIYBXIC4AAKBhVomU", "NjB8muMn8SBMhfFQABMhjJ8GuMn8SBMhJTCYpaGAV2AqBg2Ilz", "KNgwVQDYVQDMIMDpwp4sAkBi0Fl1", "BpQDgZQaAhmE4Ecp4sAkBiZKp0",
  "LAzAwODKBwyUKOMnxIEQgZQ7QsAkBi5HqV", "DScAycA5QAAiMCcBwDAw7QsAkBiYOpU", "DgzAwYzg1BwyUKOMnxIESgZT1AsAkBi5HqV", "DScAwAACiJOAcoAAROBOA4AAAChCMAwMKFAsAkBiaOpV"]

private def bank212 : Array String := #[
  "GlQHqVAcoAARSBUFBlMDDFAsAkBh5upU", "1QUBgnCUgChYBsAkBhYHlT", "hKdBACcvlGDXTMn8yBOZgEAJzGT4NdMyfzIE5hOgABOXynBrjJ/EgTmwpRZAAEkBi1Hp1", "HCw2wOw4UoAATRfKkGuMn8SBNEwnCdMAABWYQ/AAEkBi3qqV",
  "Cw9g7D2DhOgABPF8pwa4yfxIE8dMJwVlPAAEkBiaKp1", "GypCLjJ/EgTIWynCLjJ/EgTIZNjoACMwLYqAAjMCWBPlGDXGT+JAmQ+EeLAKIYAVNAwAkBiWmo1", "LguB4N4OMAAI1AqgPlGDXGT+JAmwjAwpYUPAkBi3to1", "BoaEhyHsYAARuBfKMGuMn8SBOhMDBXFBAPAkBiWso1",
  "DDEYPk1xkn4kCsviKAAKzGT4NcZJ+JArOmES0oIAAkBh0Fl1", "GwlQAAmIL5Rg1xk/iQJiCAAAmIMZPg1xk/iQJiCME4UpAFGwCIAAkBhZnlU", "DYSoAATMF8owa4yfxIEzBMUwqKUgCjoBkBg3nlT", "CPiaAxAwuGKWhgFHwCJtgdoABi3ol1",
  "YUGDC1bADABWXxnwACIICuYGACaMwCAEzgbGsCgABiXlp1", "w+IoAArOmEqtgBgAqiuYGACeMwCAE0gZQm4yfEgRDAVSsCgABiZFp1", "Zr4igACqOKsWsuYGACZDMAgBNYG8sCgABh1lp1", "DVBQGCcHCUgCk4BsCgABhYHlU",
  "BCSgABSXyjBrjJfiQKSAAAUmMnwa4yX4kCkmFRRSkAUpAIgAABg6HlV", "BsJKAAFEXyjBrjJfiQKIqmFRRSkAUrAIgAABg3nlU", "bYGFgYTC2AYAJiCIswqIAThiz", "BsYAARPAXxwABE8BmCYDBwjAx3J8BRfACAYJnS",
  "DUQWYJgMHCMDtYBRhACAXmmx", "2wsGKJgx3J8BRjACAXpnQ", "DbCwYojtYBRlACATFmv", "BuhoRjoT4CjOAEyZAUZwA0JQEAxwACATDku",
  "0QEI6GAUaQAgAo0gBIAEAyQACAUjjN", "NMdCfAUawAgAp2AToYBRrACAVkkM", "BZgHZgHMGQwnAfh+GRYI6HQ8PzHQXJnaSp1", "BtmAdmAcwZDCcB+GRYI6HQ8PzHQXJnZGp0",
  "bMHMGMHh1EI6HQ8PzHQXJm2spT", "GhoUdGMFhSlg+HQ8Mw/oXJnVIl1", "QBApgFACaIhiHQMEwbSlg+HQ8PzHQXJnWHlV", "BvwfAYPAAAAnipgFACeMw4Vg+HQ8PzHQXJm5tpU"]

private def bank213 : Array String := #[
  "aEAQMSBLZReCw6QBiWqpT", "bISAwUaFE1DAKlgGw6QBh3omy", "OGlIAdhYLaFABKTCTVLOgPYCUlgdLQwCpoBEk9VtA6QBkVIl1", "fBYca0DQMGBhgkniNA6QBj3Lo1",
  "FgcJgMJgMKQQAEsdYEkENA6QBjZvpV", "2YGgqBQqBQQYBgYkENA6QBi3uoU", "NcKLBiwYpBAASYcENA6QBiXnpT", "DTClYW0KACVCwcBwSoHfsAzQdA6QBh4Fny",
  "DHBwhPAACU2DFgxTCAAlw2Gf4A6QBjXkp1", "0sBoGghLAACSNQVBSQBVsAmf4A6QBi3npU", "cHCE8AAJY2DFgxTCAAkYMp4AAFJywzwA6QBi5Pp1", "GuDhCWAAEiGwYsGKQQAElBVwzwA6QBiZvpU",
  "bCOAAEmEAACTCYAAAScFhbQoAJOCwcBwSpHfsAw4HwA6QBh5Fnz", "2EcAAJUNKxIuYoKEQ6QBhVlny", "DGA4YDoosYO7hg7SxTQqgABi3uqV", "0jAO8YwMDjA/BQUIhTQqgABiYln0",
  "BpYH8B4GYAAASxpiAK0gHQqgABh1nmT", "bcA4GYMapZ0B7ASIaWhgFawCqgABhWIly", "FBgLAMwYgwDmSU06A9gJMNaTUigABi2qpV", "2CgDsEoDaAwY1SzoD2AlQ0tDAK3gGTUigABiWIl0",
  "G6AAAEsQQOKDUigABh3KoT", "MmpZ0B7ASEEILBjVLOgPYCQg50tDAK5gHTZOCgABi4Il1", "GYA3BwmgAAmjbMB2xbeaOOCgABiaPp1", "DRsA6KJoAAJ422B3laOOCgABh3op0",
  "BoMBkuMYMH4KChEOCgABhVlnz", "NYEUoGNUs6A9gJSDSgABg1Imy", "CMB0ZmYMapZ0B7ASsFLAOloYBX0AiCq4AABiZol1", "aMHRxxmAAAEtBpiAK/gGSq4AABiVnmU",
  "G0ZmYMapZ0B7AS8GloYBQCAKq4AABh2Ilz", "SQDTA1DkDCwAAAkEDTEAUBgC7RdBIABi4HmV", "NYkJAYGNUs6A9gJDA0S0MAoFAHRdBIABiXol0", "lAMYPJBS2NOgD2ApJgxqlnQHsBKhAAAkUDTEAUDgC7RfDgABi5HmV"]

private def bank214 : Array String := #[
  "DWFRgY1SzoD2AkcCxqlnQHsBLhloYBQSAOigoBABiYIl0", "JDiEVLY06DPYCkqWxp0AewFJUtjToA9gKYmAAAEkgaYgCgsAXaWABABiVnmV", "DchEwAAoiqSmDGqWdAewElgaWhgFBoA6WABABh2Il0", "DYRYAAT4eUYISwAAkoNWABABhWqpT",
  "JYB1IB8cZgWBgAASeBpiAKEQBEaEABABiYnmV", "1gwhNS2NOjPYCUgkwHOAABNGZNTToD2AlEDaEABABh4tp0", "GJThFS2NOjz2ApMpqWxp0YewFJMITUtjToz2AlYM4AAE8Zk1NOgPYCUwN54ABABh2sp1", "bCJgABRFUwhLAACWggAAJkNIEACVQN4ABABhVqpU",
  "BrLCKlsadGewEvBUtjToD2Al4JQDAxqlnQHsBK4GhABg1Imz", "GwjgABIIEIVQGDIWhABg2nlS", "CmAeWAYeAbDAHrAbmAbGqWdAewEtgVqawPACUraFABKWYDloYBQ6AKlqAg4ABi4ol1", "Dfg+AweDOA84DpBAASRkCABLoGEKAg4ABiaKpV",
  "aEAQMSGoHqB0ggAJYyBAAl8DKAg4ABh5qpU", "0YFMBQAkQrU1geAEiEAACQIDMQBRGAIg4ABhYnmT", "BxxISAwMapZ0B7ASDAVqawPACTCtoUAEmGWhgFEoAqCGBIABiXol1", "BxxowMapZ0B7ASFAVqawPACVCtoUAEqGWhgFE4AqCKOAABiYol1",
  "BBGqmDGqWdAewEhwFamsDwAlwraFABLhpaGAUUgCoJoAABh4Il1", "D4PgMHg1bQFABWaQQAEhBpW4A4ABiZqpV", "BOmAAArOhAEDEgrSCAAkYMgQAJFgMo4A4ABh1qpV", "0AABOhhFgABOhGBTAUAJKCtTWB4ASUEAACRoDTEAUXgC4A4ABhZnmU",
  "N5TBTAUAJOCtTWB4AScEAACR4DTEAUYgC4ABg4HmT", "2QkBgkVEFW0KACUgykAUZgC4ABg3nlS", "BhYFgYMGLU06A9gJSpgKAEpY1SzoD2AlIAAEpOA4JVDv2AZ2A+ePRigABjaFn1", "mDVMBQAkiMCmAoAS0FamsDwAloIAAElQGmIAo3AHzxiCgABi5HmV",
  "Nxwxhi1NOgPYCWKmAoASxY1SzoD2AliAABLFQUIjxiCgABiYln0", "BoAAEiEYAAAJBAgAASZAVtCgAkEDKQBR2AJiCgABh4HlT", "DVMBQAkwmCmAoASGBWprA8AJDAtgtMQBR6AKgABg4nmS", "hFTMUAJSpgKAEpUwFACVCYKYCgBIoFamsDwAkUCAABJ0BpiAKPwBEAAABg5nmV",
  "bCOAAEkQAAJIgAAS4RgAAAkcCAABJ8BW0KACRwNKQBSCAPgAABg5HlU", "GwipmKAEsVMBQAlipgKAEhBMFMBQAkkCtTWB4ASSBAAAlCAzEAUhgCATmmT", "DYRwAAkQkpimCwsYLSkAUigCAVnlS", "2mAwmAwcHAx3J8BT3ACAYJnR"]

private def bank215 : Array String := #[
  "bWDFgxRQY7k+Ap8gBcyyHhJjUmnQ", "G1AoVAoKWdGwDCIBAAYRAKyHhJiTBiv", "BuhRoUGOhPgKfoATJkBT9AClAQFdAAPhJhTDku", "CwGFDOHAPPM4OMlqgcAKBjZHp1",
  "3jDwD4+OYJgYlqgcAKBi3uo0", "wsAAACkuHuBuG4eDAMDAkjAcAKBi5vpV", "2oFSwLCvDwPBgFQUAMjAcAKBiXGoU", "N4o+g6OjQwMMcAKBhYPpT",
  "GMUNUDUNQ4Sc8ybhIE5MDDLHlgAKBiZvpV", "DZgcNcDcNwxgGBiXlgAKBiYuoU", "bihqgahwk55k3CQJ4mBhlgAKBhXqpT", "MwcA88xgGBiRW6AAKBi3uo1",
  "BMGgAAJouGuBuG4YwDAAAAmwsSKsAAKBiZuoV", "BrEJOeZNwkCeNG0HR0cJOeZNwkCdCYGGKsAAKBh4PpU", "GktG0HR0ZgYcuKBg5OoT", "HADYhYA6giwDGCKCvA8AQYBiWIm1",
  "VgHRYAYFgBjBaxTEAU0gD4AgAYBh6HmV", "aXAdHAGBwBmFlMQBTWAIgAYBhWnmU", "BxisAfBrAGYWUxAFNoA6YABIYBiWnmV", "BhLAe1gdYGxsTEYABIYBh2qqV",
  "BqWAerGMEoUYBg1nlU", "E+AbhfgGxZRhgYMBypgUAJ8NIDgBABhykp1", "BqIHNgGsF2AZhMKYAoAURpSDr2AY7ALgBABhUFl0", "BQSoByHVAYwRQUYAA6QBh1Im1",
  "4SwDAAAKIsYwSmAKAFCHaYgCnkATAABABhaHmV", "aQnAeuZhKYAoAUYaYgCnsARABg1HmU", "CcAahSwBgsAamAKAFJUwBQApQ0ICwCQBh1HmV", "NPA7gcDCUwBQAoikGrTUMAp/AGwCQBhYom0",
  "LBhoDFBhHApgCgBQQaUg69gGRwDIoKAABh0Fl1", "0YIAAAoQgAAFEQAAChgqQBUGAPgKAABhYnlV", "bTgGDgGYSmAKAFGFTAFACig60xAFQoAqAABg5nmU", "JYBgAAFJYxggAAClDRR2zWpAPYCYwMlgAABhZnlV"]

private def bank216 : Array String := #[
  "NTgNTAFACiJhKYAoAU4VMAUAKSDxTEAVEgCIAAkBhYHmU", "FMAUAKSnAamAKAFMczCUwBQAoIKmAKAFLBpiAKiwBnQAAkBh1HmV", "NVTgMlzMIxdFpSAKjQBkBg2HlU", "NsDAwmFMAoATWBWFMkJAcGAqWdGwDKoBAAZVAIAA4MBkBg1hiz",
  "KwDKwD7Ao2AYKlASUYBiVom1", "KCgvAe8YwVSUYBh1HmV", "rA6wMIFgGCvgOtAUYBh1HmV", "BwGHAa0B0ZhK01DAKlwB0AUYBh2Im1",
  "KAoISc8yS4SBVHVRgtaUYBhVIl1", "FBQ4CAYFqawB4AVlTACgBWasCQBhVHmV", "FBQhJz1MMkusgVlTACgBWVqawB4AVRUwAoAVRqwCQBhVHmV", "oohJzzJLhIFUdVGCW0BQAVx1qQBg2HlV",
  "DwbwYgYV7TEAVQgCYBABhYnmV", "DgMOA1wLgMJjVLOgB7AVRpaGAVRgCpgBABh2Il1", "UBQQk56lsaY6El/8CqOqWxp0APYCqLGqWdAD2ArjRgBABhVIm1", "BQUISc8yS4SBXHdRgiWhABg2nlV",
  "FwdwbgYSmAFACsrU1gDwArLLTEAVUgCKgABhZHmV", "cNw80wmNUs6AHsBWhWprAHgBVFbQFABVGloYBVWAKgABg5Il1", "BCTnqYZJdZArKmAFACsjBKYAUAK4rU1gDwArjy0dtFsQD2An4PgKAABhaHmV", "BsJOephkl1kCqKmAFACqJhKYAUAKkK1NYA8AKkIi0xAFV4AqAABg5nmV",
  "Qk56mGSXWQK4qYAUAKypgBQAriYSmAFACrCtTWAPACrCYtMQBViANgAABg6HmV", "BOmAAArOwk55klwkCpCqSmFSqLSkAVZgCAVnlV", "bYGBhMLaCgAmcCprFnQD2AmcCAAAmcCxqlnQD2AmcCZISA6kBUs6NgGewCAAz2AQAB1ICAZhi0", "G8MMWLaCgAmkCprFnQD2AmkCkKZISA6sBUs6NgGfQCAAz6AQAB1YCAVBiz",
  "DZgMJgMHBwwx3p8BVpACAYpny", "BYbYHYbYHIbFxeI3iJYB3jKBl3NqV", "2Q4g5DiDGCo3iJYB3jKBk1Im0", "Y7AZgD8BmAMYKoK8RvEQRAHjKBl1HmV",
  "NUFAYIw4VmoYBWCAJvEQRAHjKBk4om0", "IzoAAKTCcoueZP4SBSQAACkynCLnmT+EgUkwmCAAACmNNQwCsMARG8RDAHjKBk6Im1", "2M6AACiMJyi55k/hIFEVTCYIJaahgFYoAm8RDAHjKBkYIm0", "BjsBmAPwGYAxgq8RvEQfABDKBl1nmV"]

private def bank217 : Array String := #[
  "1QUBgmNUs6APYCiLE1DAKyQB8AUKBh4om0", "IzoAAKTCcoueZP4SBSQAACkynCLnmT+EgUkwmNUs6APYCmOU1DAKywBUKBhaIm1", "2M6AACiMJyi55k/hIFEVTCY1SzoA9gKEOU1DAKzQBUKBhYIm0", "HBpwGcHCWAAEnB4GCwtADB4KBiXMoV",
  "B4KCgMFoAABREAAApQzEAVogDoAYAKBh4HmV", "NFgPgWAxAwmNUs6APYCnCxqlnQB7AUxpqGAVpgCYAKBhWIm0", "EJRhNz2NUsx0J//wKTCTGqWdCnsBSZThFz2NUsx0J//wKSxqlnQB7AUkwmNUs6APYCggsapZ0AewFCGmoYBWqAPgAAKBhWIm1", "NlGE3PMn8JAojCSgABRGU4Rc8yfwkCiKphMpi0xAFa4AqBg2nmU",
  "VM9NgGD4AqkemwDB8AVRPTYBg+AKoHpsAwfAFTz02AYPgCpx6bAMHwBMeifAViQAqbRZ0AewFJPRgFYkAIqAAABhSkqV", "4bAYRMB8EwGqgCgBRGcaPMnwkCQwO2sA4DABiZlqV", "G0eDEWBkFgcqgCgBTGVsA4DABh4lqV", "Eowm55kvwkCswkUAAKzKcIueZL8JArOjBKChRgADABhVom1",
  "eGwGEsGwFgY4GqgCgBRhnGjzJ8JAkkCS2sAoFABiZlqV", "GiHgxOHgcGUHKoAoAUoZlsAoFABh4lqV", "oSjCbnmS/CQKzCRQAArMpwi55kvwkCs6MFrQgAFABhWIm1", "ZBxkGwGEhyHKoAoAUEG+wFgABh2lqV",
  "GqCgMEqyqYAUAKozUMArpAGwFgABhYIm1", "CUYTc8yX4SBWYSKAAFZlOEXPMl+EgVnTC1pVMAKAFcaahgFdYAuAAABg6Im1", "2wMLAwmFMAUAKOC4pkhIDkIBUs6NgGGYAgAMMwBAAHIQCAVhi0", "DhjhixbQKACkqaxZ0AewFJAAAKSxqlnQB7AUkyQkByMAqWdGwDDUAQAGGoAgADkYBkBg6Bi1",
  "3hjhixbQKACiKmsWdAHsBRFUyQkByUAqWdGwDDcAQAGG4AgADkoBkBg1Bi0", "DZQAAS2BhLAACWwMwGEwGDg4YY70+ArRgBkBg4pnz", "G9CzAYTAYODhh3MArSgBkBg4GnS", "BtgxYMUUIY70+ArTgBkBg4Jnx",
  "bYMWDFFB3MArUgBkBgzFnQ", "BuhRoUGOhPgK1YATJkBWrACZISA5eAUoCBBYABkBgzDkv", "BogQIEHQwCtaAEAFa0ALECgCBBoABkBg0jjO", "0x0J8BWvACACv8AToYBWvACpZ0bAMRQBkBg1kkN",
  "aZMgK2IAQAUAQAgArYgBRwFkBg1Ejs", "DTHQnwFbMAIAKAYAToYBWzACASkkL", "0yZAVtQAgUAu1AKASkjq", "IwCMAmAmBYFgTAeLAK24ASDINjlQFweDZDaJJwxBMVmo1"]

private def bank218 : Array String := #[
  "RkY8BjwGsFgYGEZLYYYAKysCkgJ6AHWBj2KpV", "GeaYEwaMCqYDqSC6AHWBj6Lo1", "ammsFgqYGGqwKSC6AHWBjZro1", "DYNgrArAMJg2YFgjHWnwFb8AKkgqgDnWBj4pl1",
  "bcDh8HwTAMAwSwUgqgDnWBjZom0", "BuhQEAQWBgYTgqgDnWBi0Emz", "NuC4GLCwcIx2J8BXFACqgDnWBi1pmS", "24LgYsLBwjHWnwFccALnWBh2Jlx",
  "Mdwa7AGuwB8bBYJCWA44ABiYIqV", "BtwbwD4Bj4BtgSwWA44ABh3uoU", "4TA+gHQQAApL6AZhoWF4wA4ABh3qqV", "DcwDBsBVsB0AYBgQwA4ABhXKn0",
  "aGB8aCwBgZgYLA4ABg2GpT", "FOBosAZwWFheEQIARobH0ACgBiXoo1", "NRNolAI8JYBwHBYTAhohAI8JjtT4CuqAGLRIAR4X0ACgBh0Em0", "BDgdmAdmAdgYGE4RAgBEQWxIgAKTY5gAABh2oo1",
  "BsOB2YB2YB2BgYThFokAImCq5gAABhYom0", "C4BwM1ANZgDWYA7AwMJwi0SAEVBMQNgAABiUEm1", "Jg3YNgaCw0JQNgAABh5tqV", "a2A6A6A+ZgACfC2AMAwYNgAABhVqp0",
  "HwVBhoBhA8DwAAAJiDODFZdgAABh3Nn1", "Bpg2A+ZgACZgtgKjAy5dgAABhYKp0", "DBsAAAApL4DAAFJfMwABNQWwAAACmIwDAAAAUoaTEIBHwXFgAABhaKp1", "aw8Cr5mAAJuC8BKYGHKlgAABg3qp0",
  "NmB8DAAE5BkUwmAAAERgTqYBXpACAVmlT", "NmCsCsAwmBYIx2J8BXrACAVpmS", "sJsA7AcDEJsA6LYyMGCIgIAYBj5sqV", "begILBZgYLZMHACSKwGCIgIAYBjWKp0",
  "WEprZgwAUkAAApMwGEwLYDABLEAACWIAAIrAnUwCviAEQYJgIAYBjYGlV", "G3oLBapgYSAQAkQrAYJgIAYBi3rpU", "Z5zYBnBYWF4RAgBF4Fw/CIgAIYBkXoo1", "BswTAcBwWFghohAIxAmO1PgK+4AYtEgBGIE/CIgAIYBj0Em0"]

private def bank219 : Array String := #[
  "M8xMAxMA7AwMJwiBACMwLYkQAFJcMQbACwBjWoo1", "NzzEwDEwDsDAwnCLRIARqBVMQbACwBi4om0", "LgY0wGMAAApIwLZMHACRgpgSdQbACwBjYMp1", "GhnqwZgAAFETAwWyYOAElBWARQbACwBi3sp1",
  "Buswcr4DAAFOEwmAAACTggAAjsCdTAKAEAFQbACwBiZGlU", "SmtmDABSQAACk2AAABQQXwGAAKCCxYLYDABKQQAAJSCAACPQJ1MAoAwAVNACwBh6GlV", "DZTWzBgAoirYGKxYLYDABKwQAAJWCAACPwJ1MAoBQAVNACwBh3mlU", "NmCsCsAwmBbAYAJaCsEY7E+AoBwAdACwBhVpmT",
  "bMFYFYBhMHirBGOtPgKAkAGwBg2Jly", "BISDYAIAICoDYAwDBiigmAAYBi1qpV", "cHD4PgTA2QIAEkRgGBSVqAAYBi4rpV", "FFGhAECwKyBAAliYGCwKKKAAYBiWrpV",
  "bMFYFYBhMAAAEiFYIx2J8BQIgAqKAAYBh5pmU", "JgrArAMJgAAAkwymtmDABSVgjHYnwFAmACYpIAABh5pmV", "BswVgVgGEwAAASoVVgjHWnwFAqACpIAABhZJl0", "BthcFwMWAAAEuFwjHYnwFAuADIAABg1JmT",
  "NsLguBiwEVwjHWnwFAyACAVJly", "G2FguAuAqCmOhPgKBsAGOhgFA2ACAWkkR", "BrgMAwWYAXnnQ", "G0GBhIATknP",
  "BqgoGTICghABSAAFBCACASkju", "BshIGOhPgKCMAGOhgFBGACAVEkN", "BoXA4WFgwxcOGKSZIuq5wXAxhRnYvqV", "1YGDwDwDAwOA4MPEMA1GTJF1XP4XAxhRnZlo0",
  "aFGhxwAAAUnMjDoTSRdVxn4XAxhRnaRp1", "WAAAAojbMEwMGFgY7E+AoKwAZNJF1XP4XAxhRnZJmV", "3Qo441zIihNJF1XP4XAxhRm4vp0", "DXDEgSBhhwUFBDxDANoZF1XP4XAxhRmZFoz",
  "G1hYYxwY7E+AoMQAV1XP4XAxhRl3pmS", "DWKgqBwUKDoDANEFXP4XAxhRkzBix", "NqCoBgox1p8BQagAv4XAxhRj0nlw", "BjAO4JKAN0DsgOvAM4DClAkvE8z8Nh5hRnYHo1"]

private def bank220 : Array String := #[
  "HMAbYBhswTBGFgtgwAQRMdifAUHIAKgTQYAkBi5JmV", "NOwDeBiwsGLhQwTQYAkBiXrp0", "DVg2BhYDwDA4AAAgQmOtPgKD0AHQYAkBh0llz", "GvAxYWExwtgwAQYTHYnwFB+ACYAkBhXpmS",
  "mwDCYJgOoAzCwWwYAIUJjsT4ChBABUsR4ZIABjZpmV", "DVMA9gYWA8AwMFyBgAkicBwYeQYBoQIgR4ZIABi6FpV", "BqsB+GOCQMMLkDABLFQUEPIMA0YER4ZIABiZlpU", "bPAxYWDHC2DABAwTHYnwFCOAD4ZIABh1pmT",
  "N8FCoKgWwGACTCy0HQGAacCZIABhTBiy", "B8BuHhjgkDDC6AwASoVBQQ9AwDUgXCAICwBiZFqV", "TwMAAASRsLDWOAAAhIJjrT4ChNABcIGgABh5Jl1", "2wY8FCoKgWwGACQggAASEGg6AwDWgVLGgABhzBi0",
  "14GFsBgAkQ2FgxwtgwAQ0FbAYAJGCY7E+AoUQAbGgABhVpmT", "BrwMMthYMcAABDwVFMdafAUKYAOgABg2Jly", "DRgGCXAYAIBA2gABg3HoR", "4eHgxYWDFwoYZawNAkBi3rqV",
  "1YFgUGDwDwDA4AAAgUCY60+AoWQAbSAAkBh0ll0", "GvA8DFhYTHC2DABA4Ex2J8BQtgAyAAkBhXpmT", "FwY4MwG4ODFxnlnAiwKwBj4tqV", "NcFgYPAPAMDDwiQACLCcGWcCNCwBi4Fo0",
  "BQ4OEaMAAFJxIEgYYXQDABPFQUD0DAN+BdaQNCwBizFqV", "2wjJgAAoiqoVBUC2AYAJkIAACZDQdAYBoIDaQNCwBiTBi0", "DYDYBhMEwAAAFJMLBbBgAhECtgGACbCY7E+AoZQATLSBIABiZpmV", "GtgNgGEwTAqYWAAACdCY60+AoZwAbSBIABh3pl0",
  "BrwPAxYWDHC2DABCoFbAMAE+Ex2J8BQ0gAyBIABhVpmT", "HC4FgYPAPAMDBIkAAi4JwY5Jx4CwBi4Fo1", "sGIyMAAFZ1QqCoFsAwATMEAABMwaDoDANLAXJOACwBiTBi1", "NgNgGAAACeMwTBphYAABDYEAABNQTHWnwFDeAC5IwAABh5pl1",
  "a8DwMLYBgAmQ2FgxwtgwAQ6BWwDABNwTHYnwFDiADIwAABhVpmU", "14HgYZbCwY4AACHwMimOtPgKHMAEwAABg2Jlz", "NAABEIFrjAARCBGAYJcBgAgCA0AYnoS", "0YUwMJcBgAgGA0AWnoR"]

private def bank221 : Array String := #[
  "NGBbBgAgKAigpkyAoeQASgABQ8gAuqRcDSBj1Ejw", "GzBMCgoIdTAKHsAGRcDSBizmlP", "NcHAx0J8BQ+gAmB0MAofQAToDANbATSBhWkkO", "NooMdCfAUP4AJ0MAofwAToDANdATSBhTkkN",
  "Y2NwyYDZgMwlBiU8N22AeKBkWroV", "NEYA1YDWDMJgmAwtgsDyDANR8N22AeKBj5qpU", "0TANcDYsLBi8ODyDANxN22AeKBjXqpT", "NcNhYNgWAwMDoDANIQADSE6mAUQ4AO2AeKBiTFlS",
  "C4DFgNUDUPOOMtChBBRu2wBQBj5qqV", "DVDxw8HBhjFBQmAgBJE8wwDaQFRu2wBQBjZFp0", "24GPBQqDOAAAJYnQGAbWAgAG1gJu2wBQBizBiz", "GigZwMWFgwdAYBoggAGiCSnUwCiPAB2wBQBh4GlS",
  "2ig4IiOBQBg3Mnx", "ChWBTgHWBDA06CwDVBpPBpYABiXIm1", "G3BVAdwWFhLBM8SwDXBvBpYABh4up0", "aWBYFgFAeIYBsgxCABHGJ0FgGyCeIYBuoDpYABhUEoz",
  "CnANiwIUwDTA3DYTgPYMwpNDxYABiZxqV", "0pgDpgPQYXgPYOng9DxYABh4np0", "FgWBKA6g44LFNA9YABiWroV", "BYAAABRHSwKwadBYBoQMpoBYABh3Im1",
  "aWAngGWBqMAwUQgAREGJ0FgGjAwAACbDoBYABhZoo0", "BpwKQGcBgYUQgARMGJ0FgGlA1LYABg2ooz", "DZgMGJDAABFQRwDHYnwFFKADYABg3pmS", "qDujLPA80ODA6EEBAKCQBiZvqV",
  "NDwDDA8cLcGGMUFA8wwDQ4BcACQBhTFp0", "DbCoGLUKgULA6AwDRIBAANEgGQBgzBiz", "LALAGCiEACOgxOgsA14HQw8oAKBi2oo1", "BsGcBwJBpgYUQgAR8GJ0FgGxA6GAoAKBiUEo1",
  "G5YB5YBjBHBGAoAKBh2roU", "DwKgaoG8DCwWCwAAAJkJgdAYBtQIABtQJ1MAoswAdNFgAKBiTFlV", "MsA8sA9MAAACiIwRwGFpIAAKBh6LoV", "G5wHnAbGphKDFIAAKBhYroU"]

private def bank222 : Array String := #[
  "mCqAywDCYAAAE+EwOgMA3YEAA3YE6mAUXIALjDNV+FgKBk5GlV", "JTYAAFZ2wOBiwAAATEFg6AwDegQADegTqYBRdgAuMdV+FgKBkYGlV", "2wsKgY4UKgxQ1OgMA02AQADTYBMdV+FgKBjzBi0", "NmAAACVgmEwMKKAACLwI4BjsT4Ci/ABdV+FgKBjZJmT",
  "2w0ViwwAAEYgSgMdifAUYIAN+FgKBiVJmS", "BphMKdAYBooCY6E+AowwAToYBRhgAnQGAahANgKBhWkkR", "DwmDTA+GLCwYvDg8wwDRwGTUuLSBQBj3qp1", "2YDgOBQqAYIx2J8BRjgA6lwoBQBi0omU",
  "JgfSMmuWw6H+YCkxo+TXLYdD/MBSVCoBgjHYnwFGSADZqdABQBi0omV", "DZgeBV4AAARITAYJp0FgGmgNqdABQBiZIm0", "BuwLAwsHHgYGB0BgGngIABp4CdTAKM0AGdABQBhzFlT", "B4OGOFGgwxigoUAIATk9AwDVoBkToAeKBi5lqV",
  "N6A0Bg0BQqDOAAAE0ToDANXgEAA1eAdToAeKBizBi0", "3wOA4GLCwYOgMA1UBAANVAdTqYBRpgAzoAeKBiYGlT", "NkJAAAETBYMJp0FgGrgNeKBhYImy", "IYDAwDhgMwiIACKgjAiimISAABi3Mo1",
  "BtrAGqgHawBjBF6gAIuCUCmISAABiZun0", "IwOrANYOgQABSeLBgwMMMGISAABiZtqV", "BswbBYKzBHBYHmGAa+AmISAABh2Kp0", "8LDw4YsAAACksShweYYBsIDIISAABh3qp1",
  "GqzAYTAxAAASoTHYnwFHCACISAABhYpmU", "BKwBsgNBKwBviUAAUkYIvUABEIEoPKdgAABiZun1", "GwTA+IoAArNhphMEcFgeYYBs4CodgAABh2Kp1", "NmDV8SgACmJhMDEAABIwTHYnwFHOACdgAABhZpmU",
  "Ck2AAABQhfEoAAoQsWGQAAElBMdifAUdIANgAABg6JmV", "BqtgysWGQAAEnBMdifAUdYANgAABg3pmU", "DagWBhYOKgMDA6AwDbwEAA28BOpgFHaACATFlT", "LDiWAzQOWAwAARaBMDCk0MACVgtOgsA3EBclYLAMKBjUEm1",
  "BqwMLA4GBgwcBwTAIATRlYLAMKBi5Fp0", "pLhjhQ2SEABSWGMUFCYBACeJ5hgG0QDYLAMKBiaFp1", "1VwxwoYYxQUJgEAJkJ5hgG0wDYLAMKBiWlp0", "NCmAwmBgAAApIAAEhgTHYnwFHuAD44M8AKBi4pmV"]

private def bank223 : Array String := #[
  "CsNfEUAAVliwwAAAoiAABIoEx2J8BR8gA+SNQKqFQXDo7ThoaJmV", "DZgLALAMJg1MDoDAN9ATqYBR9gAyNQKqFQXDo7Thn4GlU", "C4FgYWBwMDBg4DgmAQAmIKpSNQNhUFwis7Tho5Fp1", "DQ1wxwoYYxQUJgEAJmCeYYBt0A+SNQNhUFwis7ThoWlp1",
  "TAWAAAAUxLAMJg0wOgMA0GAQADQYBOpgFICAD5I1A2FQXDo7Thn6GlV", "2wOAlOBiwYOgMA0KAQADQoBOpgFIGADI1A2FQXDo7ThnWGlU", "DagNAYNAUKgxQkU6AwDcYBAANxgE1A2FQXDo7ThmzBiz", "2IgAIigJhF6gAIigMwp0BgGiQCY6E+ApBwAWDoYBSDgAnQGAblAI2FQXDo7Thl2kkS",
  "0cFGAwnEAGiwDQ2FQXDo7Thl3nnR", "GqFQDBRjrT4CkLABFQXDo7Thk0nlw", "aYMTiADR4BoXDo7Thj2nnP", "BoABpEAmTICkPABUAAUh4AIABu0Ajo7Thi1kju",
  "GnQGAaTAJjoT4CkRABw6GAUiIAJ0BgG7wC7Thh2EkN", "C9AMWA3QOEDIYMJ0DnA1IABh6Oo1", "NvQDFgN0DhAyGDCnA1IABh3Io0", "GhIBkWDEhy2HRmAbitmABuJjsT4CkXAB1IABhYJmT",
  "CFwA3DTA+KYDmD44mGDyDANNgEwYACwBh2qpV", "DVgtsAMWwA3za5bDoXzATRmtgmACaNBgYLYeeYBrCYACwBhWGp0", "GtA+LXLYdC+YCeK2AYAJ4y2HRmAbQrZgAbQmOxPgKR0AGwBg1pmT", "sGsGMHYIwHGBgeQYBvCopIAABh1qpV",
  "DXxa5bDoXzATYVsAwATYQYDBgMAABNGWw6MwDRBWzAA0QTHYnwFJCACpIAABhZpmU", "DhwzD4JgOwYAAAKTMMHkGAalAJngAABhWKpV", "DVZgMAAAEyGMdafAUkoAPgAABg4Jl0", "DXxa5bDoXzATEFbAMAExBsGGWWw6MwDXBWzAA1wTHYnwFJOACAZJmT",
  "Hxa5bDoXzATMFbAMAE5WwDABMwbBiiWw6MwDZBWzAA2QTHYnwFJSADICDgABh5pmV", "18WuOhcMBNQQAAE0QAAE1BmAw0I6AwDbBAANsEx1p8BSVgAqCDgABh5Jl0", "DXxa5bDoXzATcFbAMAE8VsAwATcGwYolsOjMA3QVswAN0Ex2J8BSWgAiDgABhUmmT", "FwU8Ab4HYMLYBgAnIAACczDB5BgGsQC5NgsCwBi3qpV",
  "WBtgDbA3za46FwwE7BmIAAnYM4AAE0TAw08wwDQgXFAsCwBiYLp1", "TxfFrjoXDAT0EAABOhAAAT0GYDDY6AwDRgQADRgTHWnwFJmAC4oDgABh5pl1", "NWwDABMhfFrlsOhfMBPwVsAwAT4VsAwAT8GwYlsOjMA0oFbMADSgTHYnwFJqACoDgABhVpmU", "1lfFrjoXDATCBEUIWwYjoDANOBAANOBMdafAUm4ALgABg2Jlz"]

private def bank224 : Array String := #[
  "BuwLAsDFgYGB0BgGuwCAAa7AJ1MApOQATKBhTFlS", "LA1wBiDQagiQBmgZgYSGth55gGrA2YBYABh6Mp1", "asDXAGINBqCJAGaBmBgth55gGtA2YBYABh2Gp0", "DVCYDCWQDWw6MwDXgTHYnwFJ+ADYABg3pmT",
  "B4wB+MAdLAHhhEQgBTsCQBi3Ho1", "4wBuMAbGDAemFOADsCQBiWnn1", "E2ANNgDqCBgD2hgDOgMA2OAQADY4BOpgFKKAC4A8CQBh2GlV", "DZDADWCwwAwwMMDsIwMDyDANuB8CQBhZrpU",
  "FgsDYG8HbAaqAZgYKpAIAUlbD0zANyB0NEgABh2JqV", "LAMGsCMBzAYbGBgeQYBuwNgEgABhZrpV", "NWCYDC1MdifAUpoAMgABg4JmU", "GmG4TB2DEwweQYBvwMgABg1qpT",
  "rgBrBEYAYQVGAG+bXHQuGAmYMxAAEzBRYAzAwWw88wDQQFS7SACQBi2Jp1", "LBWwB7tgHMBhYRgYHkGAaGAqWoACQBiaLpV", "BrhXgHvAdgxxMMHkGAaKA2oACQBh4LpU", "Pi10zoXjATkGYEACZDMCABOQXza46FwwE5BmIAAnILJwIAFJXM6MwDRwFc8ADRwFbDzzANHAZWsgAABiWJp1",
  "CwNcAa4G+jXHQuGAnYNBAAE7BSoA50wAAFZMDCgAgBRFbD0zANJAZG/gAABiZsqV", "TAasAPVYDfNrjoXDAT0GYgACegyAwDBScAgBTFbDzzANLAdlfgAABiaMp1", "NWBrgDVXA3za46FwwE/BmIAAn4OpgYUnAIAUIVsPPMA00BlfgAABh2Kp1", "DXxa46FwwEwgQAAExBAAATCBmAwmVbDozANPAVswANPATHYnwFK+ADfgAABhZpmU",
  "DXxa46FwwExgTFGFsGJbDozANRAVswANRATHYnwFLCACAVJmT", "DdgWBYGLAwOgMA1MBAANTATHWnwFLGACAUlly", "0J4N4OwYoOgMA1UBAANVATHWnwFLKACIUsRowekBkXpl1", "J0wAAFZ2GDWBGA5gMCIDWw6MwDVwFbMADVwEx2J8BSzgAyaWYAekBjVJmV",
  "CvAPd4DsGFePCYYxwWYAekBi6Sp1", "uAYuAaeWDGrYAYAKydAYBu0AgAG7QCdTAKWsAFwWYPAkBi3mlV", "XYB3YB13tgwtgBgAqidAYBroCAAa6AmOtPgKW0AFwWoNAkBi2Jl1", "WHYZhj4tcth0C+YCqL4tcdAuGAqjZOC9JsAkBjXHo1",
  "Y2MwDgPVsAMAFcdaUCW4sAkBjWnn1", "BOmAAArOzAYMq2AGACrCdTAKXMAFwW4sAkBi4GlV", "Hxa46BcMBUh0lmAwpVsAMAFaE6AwDe4BAAN7gE6mAUuoAKgSzAAkBi5mlV", "J0wAAFZ18WuOgXDAVYVWWwY5ToDAN8gEAA3yATqYBS7gAuCzAAkBiVmlV"]

private def bank225 : Array String := #[
  "DdgWBYGLAwMFyBgAk4JwHBIBACQICeQYBquANgvH1gABjZlpU", "3wcHDOGGFyBgAlIKhIBACQYCeQYBqyAIvH1gABizlpT", "bmcXB4LYDABKwbFFBToDANWwBAANWwBH1gABhzBiy", "DRgGCW46MwDbwFx0FgGgIA1gABg4InR",
  "MwEwGkA2kA3xwABGXAYEcCHjQUKBjWrn1", "WBoMg3IJglsOjMA3MBWzAA3MBMdifAUwYALgQDQUKBi1pmV", "NTA0wPiYNjjiYYPMMA0HAEQDQUKBiYqp0", "CzANYDcAxIDNwDfHAAESHYMYPDcEQ8GAKBjWrn1",
  "FjAHtjAGDAZgAAAURlsOjMA3kBWzAA3kBMdifAUxIALgiAGAKBi6JmV", "2zAOzAMMDY1lsOjMA3sBWzAA3sBMdifAUxYAIiAGAKBiYpmU", "IYDcIYDtgAAAoQy2HRmAb6ArZgAb6AmOxPgKY0AGWiAGAKBi5pmV", "Dgw9MPiwYAAAKIzDB5hgGiIAuCAGAKBiWKp1",
  "N1UFCYDCljoDANAgEx1p8BTIgAiAGAKBh3pl0", "CMHya46H4YCkviUAAUmMnwa46H4YCkgAAFJmAw0I6AwDQYBAANBgEx1p8BTJgAuCoAAKBiZpl1", "DYwfJrlsOh/mAoi+K2FMAFEYyfBrlsOh/mAoitgDABRGwYolsOjMA0KAVswANCgEx2J8BTKgAioAAKBh0mmU", "C2AMAFJjB8muWw6H+YCmL4rYUwAUxjJ8GuWw6H+YCmK2AMAFMbBiWw6MwDQ4BWzAA0OATHYnwFMuAC4oAAKBh1pmV",
  "arGD5NcdD8MBQhfEoAAoQxk+DXHQ/DAUISWwYjoDANEgEAA0SATHWnwFMyACoAAKBhWJl0", "N2BYNgWBiwMDA6AwDR0AQADR0ATqYBTNgAqBgzFlT", "FDAHfAdDAG4BgbHEwweYYBo0AiAHoekBi6Lp1", "BbAOoIMA7CDAPbOgMA0hAEAA0hAE6mAUz4AKgQAQekBi2GlV",
  "2jAOjANwGDY4mGDzDANIgEQAQekBiYrp0", "FgowDMgOjAMgYNDAwoAIAUlbD0zANJgG1iACAkBi2KqV", "DgYemG4WDEwweYYBpUAuCACAkBiVqp1", "1QUJgMLVbDozANLgEx2J8BTTgAiACAkBh3pmU",
  "BYFBQmAwsKU3HQ4YCKwJ5hgGmQDqTAAekBi4Lp1", "cISKAAFZfKMGuOg/DAVnbBjiYYPMMA02AXDAAekBiXrp1", "IwfJrjofhgKYviUAAUxjJ8GuOh+GApiAAAUxmAwtWw6MwDToBWzAA06ATHYnwFNaAC4YAAkBh6JmV", "BsYPk1x0PwwFCF8SgAChDGT4NcdD8MBQhJbBiWw6MwDT4BWzAA0+ATHYnwFNeACYAAkBhVJmU",
  "G7AsGwLAxYGB0BgGoQCAAahAJjrT4CmxABkBg0llz", "PBw8HDOGGFzAwATlQUJgEAJyCeYYBsiAIgAABg6Fp1", "DfBw8HDOGGFzAwATRUJgEAJ2CeYYBsmAIgAABgzlp0", "BucZxUCgtgGACeOuinQGAbKgCAAbKgCATBiz"]

private def bank226 : Array String := #[
  "2MAAI7AvjgACOwIwDBLcdGYBqkAuOgsA07AGV1mtwEDhkYInS", "DehRgGCW3AA1WAWkAGnoA1mtwEDhjXnmx", "GmBhLcdGYBq0AuOgsA0/AGtwEDhiXonQ", "aYGEtuABq8AtIANQQBEDhhTlmv",
  "eHFgxYMccSgoHmGAahgD4wZABMKBj6Kp1", "G+HFgxYMccSgoHmGAaigD4wZABMKBj1Gp0", "G8eFQKFQKBgYHQGAajgCAAajgCdTAKcUAEwZABMKBjTFlT", "NgsNgmAwmAwjgOA8QwDW4BcEM0AMKBjVqo1",
  "BOUaLZ4YAKzGagAArM6RktnhgArO1AoVAoGBgdAYBqWAIABqWAJ1MApyQAXBDBsAMKBjzFlV", "GzAYTAYAAAJ4y2HRmAa7AK2YAGuwCY7E+ApywARDBsAMKBjZJmU", "GzAYTAYEsdAYBr0AgAGvQCY60+ApzQATBsAMKBi4plz", "BtgxYMS2HRmAa/AK2YAGvwCY7E+ApzwARsAMKBiVpmS",
  "BtgxYMR0BgGwQCAAbBAJjrT4CnRABMKBhWJlx", "o+CAPUGb4IA9QZPggD1Bi+CAPUGD4IA9QXgQB6grYd+YBsMAneGAbDAJ3hgGqoArfgAbDALyADVUATFDaekBjTkn1", "QYQdhdAd0BmBhLfgAbFALyADVcAdUEaHwAkBjWnn1", "TATAVAe5sDoDwwFZa8FAAVl8GuOgPDAVnRgGBbDxzANjgFQR7wAkBi2Ko1",
  "1YJgMJgMLCOA4DyDANkgER7wAkBiZrpU", "FHYDoBjBjoBmBhLgdGYBssAwOgsA1dAF8GuOgPDAVIZPq/AAkBjYooV", "WGg6AUAArLYPcdAeGArOrAwYGCZJS/AAkBi5Np1", "BYNmAwmAwsI4DgPIMA2eAZCPAAkBiZrpV",
  "NWAlmAwmAwlsOjMA2iAVswANogEx2J8BTwgAiPAAkBh1JmU", "DbBiwY4lBQPIMA2mAfAAkBhYrpT", "a4VAoVAoGB0BgG1QCAAbVAJjrT4CnlABkBg0lly", "GA1uAOwW4AxgGCXA6MwDa4BgdBYBrSANHQRhgHpA+aF4gCwBjaIoV",
  "kN0KKBgGCW46MwDbIBlByMMA9YHzQhACwBi5InV", "GiDEB8MQGYGEuB0ZgG2wDA6CwDW0AbQhACwBiZooU", "B0Gg6AoABSWwe46B4YCkgAAFJfBrjoHhgKSwxICACRCoKEgIAR0E8gwDcsAfBACwBh6FpV", "b0Gg6AoABRFsHuOgeGAoiqwxICACTCoKEgIAR8E8gwDc0AfBACwBh2lpU",
  "BtMBhMBgdAYBuEAgAG4QCY60+Ap8QARACwBhWJlz", "GQSEhoUUDAMEtx0ZgG4wDKDkYYB9QLmhKGwCQBj5InV", "kGg6AUAArLYPcdAeGArOvg1x0B4YCssMSAgAkIKgoSAgBEoE8gwDdMAXPFOAABiaFpV", "G0wGEwGC2HRmAbnAK2YAG5wCY7E+Ap9wAfFOAABh1JmU"]

private def bank227 : Array String := #[
  "BIEg0I0m6G0AArjGk2we46N8MBXGNJ6AACuMaTfBrjo3wwFcWGJAQASUFQkBACKQJ5BgG64AqKSbwCQBjTlpV", "FswGEwGAAACbCth0ZgG6wCtmABusAmOxPgKfsAFRSTACQBi1JmV", "BtrMBhMBgAAAnQnQGAbtAIABu0AmOtPgKf0AFSTACQBiZpl0", "bWDFgxynQGAbvAIABu8AmOtPgKf8AGTACQBh4plz",
  "2oFCoFDRQAARiBOgMA3fAEAA3fAGQBgzBiy", "GzAYTAYHQGAbCgCAAbCgDMKdTAKgMAGQBg2GlR", "FHYDoBnBjoBmBhLgdGYBvUAwOgsA2HAF8GuOgPDAVmBsMwzQAkBjZIoV", "BYaCwOgFAAKy2D3HQHhgKzvBgYTAgBFFbDzzAN7gHwwzQAkBi2sp1",
  "BuweFQKFQKEQgARxGAYDxDAN8gEwzQAkBiVqo0", "HBwsGLBihAABSZQUD0DAN9gEwxSwAkBi4rqV", "DVagUKgUDA6AwDfoBAAN+gEx1p8BUGgAmCAAkBh0ll0", "NmAwmAwgAARoVsOjMA3+AVswAN/gEx2J8BUHgAiAAkBhZJmT",
  "CMjsLoDugMwMJb8ADQEAXkAGyYA/CqSdTQAkBjWnn1", "DYDYD3NgdAeGArLXgoACsvg1x0B4YCs6AAAmiMAwHkGAbKgCpLTQAkBi4qpV", "bBsG1AoVAoRCABEwRgGA8QwDQUAVHDQAkBiVqo1", "jIwAAVnagUKgUDA6AwDQcAQADQcATHWnwFQuACooAAkBh0ll1",
  "DQAAE2GMsAAE2GYDCYDCAABFwVsOjMA0JAFbMADQkATHYnwFQyACoAAkBhZpmU", "bS2DFgxAAAjIK2HRmAaFgCtmABoWAJjsT4CobABkBg4pmT", "E0x0A+DAwlwOjMA0NAGB0FgGz4AyglGWA+wBj2ooV", "3IJDQooGAYJbjozANDwBnByMMA+EBEoywCwBi5onU",
  "CjQdAUAApLYPcdA8MBSQAACkvg1x0DwwFJYYXMDABPFQUJgQAiiAnmGAb/gCoywCwBiaFp1", "No0HQFAAKItg9x0DwwFEVWGFzAwATIVBQmBACKYCeYYBoBACoywCwBiWlp0", "SGQUSwHmBLAYwDAtkQ4ARGBPEMA0VAEzEiwCwBi1qo1", "UaDoBQACstg9x0B4YCs7RAAAoiYGFAIARKBWw9MwDRcATEiwCwBiWsqV",
  "21mAwmAwWw6MwDRkAVswANGQBMdifAVFIAMiwCwBh1pmU", "UwGEwGAAABSVsDABFIE6AwDRsAQADRsATHWnwFRWACYkOAABh4pl1", "bWDFgwqAACKwK2HRmAaOgCtmABo6AJjsT4CotABkOAABhZJmU", "FGS2MMAFJWwBgApNgxYMAAAi0Cth0ZgGj4ArZgAaPgCY7E+AqLwARAgAABhVpmV",
  "G0ZMAAFEVbBiwYWwMAEXgToDANIQBAANIQBMdafAVGIAIgAABg2Jl0", "BtQKFQKC2AYAJyDIoAAIxgJ0BgGhEAIABoRACATBiz", "DZgMJgMAAARmBWwMAEZgToDANtwBAANtwBAABGUBOpgFRqACAYmlS", "DbBiwYqFOgMA25AEAA25AGcFOpgFRuACAVmlR"]

private def bank228 : Array String := #[
  "GrYdGYBpSAJ0BgGlIAnQGAbdgCY6E+AqOQAQAA/sBOhgFRyACdAYBoXADoZlkBXJkXEkQ", "Bq2YAGlYAgAGlYAgAG3oAmTICo7AB9BQAVHYAIABoZACZlkBXJj2kjv", "ath0ZgGloAnQGAaWgCdAYBt+AJjoT4Co9ABOhgFR6ACdAYBobACZlkBXJjzkkO", "DVswANLwBLwFwQFMmQFR+ACACo/ABDoBVkBXJi0Ejt",
  "BpjoT4CpBABMmQFSCACACkaAFKAglCAARXJh1jks", "FgMGMsD2DYJiPxQkADhi6Qp1", "1YDBj2DYJiPxQkADhi3Mo0", "aWBMFME3ALgKAgABhXIoT",
  "CwmCmCzDDFZ3gIABj4Hp1", "BMBgIwBqMAZGAZGAZh6YZh+KEAABi4Ep1", "mBowGGTAeYGYEAAAnjGH44AABiZuoV", "BqwGDGWB7BsFCLAACZDH44AABh4Oo0",
  "asBgxlgewbBMs4AABg4uoT", "DA8OAPDgDrA2A0YjHanwFSmAC4NgAABh1Jm1", "1TAKAE0TcAzcA6wtA1BiOxgFSqACNgAABhVmmU", "BIDEgMMClUAUAKS7WgAABh5nqV",
  "CgYoG8CgoOGqoAoAURlGgAABhZtqV", "18B8C4FMAUAKY6jAqYFACbDmgAABg5Lp0", "HATAMTAMwo9AAAApIwKmBQAnQ4JIAFABh5Mp1", "CmsWZIHyBREUDFA5g1QMI7GAVL4AIngAABhZmmV",
  "DQAAExBBQDBQDrBKGI6mAVMIAPgAABg1mlU", "CgYoHMCgoGEY7U+AqYwARBAAABhZpm1", "bqBqBTAICBgY60+AqZQARAAABg5Jl0", "FwFwPgUFCgEABSbCgCABTHNFAAABhZtqV",
  "G/B8BYCpKpgCgBQhVMCgBOQVAAABg5Pp0", "Og6AAAApLQAAAFMQAACjCAAAUEFTAFACjCoKmBQAnYMAaSp1", "BvQdAq0BLSmKoKmBQAnoMAZKp0", "BrQNBUCmAUAJ+D4qIAXrpT",
  "D4PgLAotsKACc0U1izJh8gTmkAACc0Y1SzJh8gTldAUAE5U2izJB8gTlRBIAABh5PqV", "E0XQHQJguDuDMIx1p8BU5gA3IZIAABiZpl1", "zAzATA1wcBgU2izJB8gTxYEwZIAABiZyqV", "Ddg2DVYKKF0BQATITBTaLMkHyBMhwwZIAABh5NqV"]

private def bank229 : Array String := #[
  "2DYJ0wAAFSFYFtAUAFZU1izJAfIFZ1jVLMkB8gVlcwUAE2EwU2azJB8gTYcUUwAIABiaSp1", "DVgWCYFtBQAToVNYsyQfIE6EAABOhY1SzJB8gToaUwAIABh5vpU", "Brg4WC2goAJ8KmsWZIPkCfDy0IABg3qpT", "KA1nADWcAOwrC0g2I7GAVP4AM2AJggABi1GmV",
  "BoBoA4CmAFACs6iTYCggABiXLo1", "BtgHtgG9gGprFmSA+QKzBgGlvoCggABiXLo1", "4DgsGNVpQCggABh4KqV", "4DgsFtAUAFZU1izJAfIFZ2rAAgABhXKo1",
  "aWAWB4TBTBZggABg3IoU", "HQdBTAcGcHGO1PgKosAEQF0rgABi4pm1", "3UDUCeDeDjHWnwFUaACpjgABh4Jl0", "Fg1gygcEgSCgEABST0YBVHgAyMEjgABiYkqV",
  "FhYTBVAIACiOGkEjgABiYnqV", "bBsBgoKFAIACmO4roEjgABh4tqV", "GzBMAwErg4UjgABhYOo0", "qCoAAACklAcGcGgAABThQwBjgABh3LoV",
  "CYJgAAAKIjBrg4UImAAFBBnADgABhaOo1", "DbCw1MKKKETAAChgzgABg3No0", "WFgYQitplABSYRU1izJM+QKTCJgABSYRY1SzJM+QKTQiYAAUUG0AAABg4Oo1", "DbCwMFtAoAKIqaxZkgfIFEVWNUsyQPkCiM4sAYuoU",
  "bsGwMGEYWFC4AZFnz", "Bvh4YxMSIATlny", "GuAwQwWYAYInR", "bQYRhIAUGnQ",
  "BpQIUCKWZPIDKQEABlICAThiv", "BqgighjoT4CqrABOhgFVWACATkkO", "BBgBmGAG0F3xTDBjtT4CqtABuz6BVFUNgbxRm6Jm1", "sA7GD2wYmGIiz6BVFUNgbxRmWqqV",
  "ILwHvAc6MapZk4PkCs2DFMMGO1PgKrEAGyjoLFUNgbxRmWJm1", "Bs0BmgatgxTDB2MAqswAbPoLFUNgbxRl2mmV", "3YFgWBiwMJhQUDqYBVagAvoLFUNgbxRlTFlU", "WBgwmJVAFACkqJ9BYqhsDBRl0FqV"]

private def bank230 : Array String := #[
  "B4ODhnDFlqqAKAFEUlYQdCLOekBlTlqV", "NYzjHDwUwBQApjqpZk8gM7AToBgHCCAAOEEABnYDYQdCLOekBk1hi0", "G+Dg4ZwxSgoGOtPgKr0AEQdCLOekBkUllz", "LA2DYGLAwjCXQFABOVNosyQfIE5soOiDoRZyQBl5lqV",
  "axjQKCKCLmCgAmips1mSD5AmioOiDoRZyQBlSkp1", "EeDg4ZwxMS6AoAJ4qbRZkg+QJ4zpgAAKyIfiDoRZyQBlUFqV", "eDg4ZwxMS5goAJkMZOedBsGArOqbNZkg+QJkKqniDoRZyQBk6Fp1", "bnGOHgtoKACbCprFmSD5AmwgAAJsLGqWZIPkCbCpZk8gMDgE6AYB2ggADtBAAYHAPiDoRZyQBkZhi0",
  "GoQlAgtoKACdCprFmSD5AnQ0qlmTyAwSAToBgHeCAAO8EABgkAiDoRZyQBj1Biz", "GjBDBZhQDoRZyQBjYIny", "NGCGCzFARZyQBiYHnR", "BoA4BgcAZcBuG4bh2VjhgAQYBi4Po1",
  "Gg4BgcAZcBuG4bh2ThgAQYBiYuoU", "NzDgOjAwMdqfAVaYAJgAQYBh2Jmz", "BuY4HRgYGOtPgKtUAEQYBhVJly", "FDhBwB0cAeecggAJSYGCCKOAAYBiWspV",
  "2BwA6HADrDAwMdafAVbIAJguAAYBiVJl0", "G5jgdAAASxEDAwMdqfAVbYAIuAAYBh5Jmz", "LCFgDpYA2NjnAAAnMlqmxg4AVxGAYMMCSAAYBiaMp1", "N4hwDpwDznAAAmjMIACTCYGCCSAAYBh3Mp0",
  "brmcHQAAEqEwMDsYBVwgAyAAYBhVGmT", "DUyg65WGDHanwFXGACYBg1pmy", "HRgBkYBjYB6FLU1geAEpUwFACUmBgdjAKuUAFWigYDABi1GmV", "N6MAMjAMbAMQpbQoAJIgAASRMDA6mAVc4AOigYDABiWGlU",
  "2Qxw3DMDBS5NMkPkCWPCgYDABh3NpT", "DRgDXgPRgDg4A5amsDwAkQmBgdjAKusAGTygKgABi1GmV", "UYBqHRgGJAe0toUAEmEAACTCYGB1MAq7QAZPKDgABiWGlV", "BpwUtTWB4ASoQAAE8VtCgAlQmBgY7U+Aq7wAfKDgABh5Jm0",
  "NkKJVMBQAlwgAAS4TAx1p8BV4gAqDgABhYJlz", "DaKWprA8AJCCtoUAEhBYYMdqfAVeYALgABg1pmy", "BRoQi56msWY6E//gSlTWLMkPkCU0tTWB4ASMFTAUAJGCYGB2MAq9QAfOKADABiVGmV", "DSBCEXPY1SzHQn/8CSLGqWZIfIEkaW0KACSggAASUEwMDqYBV7gAuKADABh2GlU"]

private def bank231 : Array String := #[
  "CEXPW06PpgJYraFABLGlqawPACTggAAFJW0KACTgmBgY7U+Aq+QARHPACQBiZpm1", "BsIuedHgwEiEAACRDSqmAoASkEAACUgmBgY60+Aq+wAXPACQBh5Jl0", "BsIuetp0fTASYVtCgAkw0tTWB4ASsFbQoAJWCwwY7U+Aq/QAfACQBhVpmz", "Gwi550eDASoaWlMBQAloOisMGOtPgKv8AGQBg2ply",
  "hYQcAdHAHnmQyammSHyBKTAwTxxwAqwBi2qp1", "axBwB0cAeeZDJKWZIfIEkTAwRxwAqwBiWLpU", "3McDpjVLMkPkCWJgYGO1PgKwUAFwAqwBh1Jmz", "4IhwDpwDzzZJSzJD5AkQmBhOUEACc0agmOABABi1qpV",
  "G5nB0AAAmiAABJhMDA7GAVhIAImOABABiZmmU", "KQAAFJlTAAApKah0AAAniAABKhYYOxgFYWADIOABABh5mmV", "armcHTGqWZIfIEuEAABMhMDAx1p8BWGgAqOABABh5Jl0", "GpqHTKAABIQWGDsYBWHgAuABABhZGmT",
  "NTUOmNUsyQ+QJGCwwY60+ArEQARABg2Jly", "owDowDiCmNUsyQ+QJKCtTWB4ASlbQoAJSYGOtPgKxMAGTxgKgABi4Jl1", "CmA6YDW0BQAVmlMBQAkixqlmSHyBJwQAAJIsMGO1PgKxUAFwfKCgABi4pm1", "pgPaYDVpjVLMkPkCUgrU1geAEsVtCgAliwwY60+ArFwAZPKCgABiYpl1",
  "04KUwFACRCtTWB4ASIQAAJWCYGB2MArGQAfKCgABh5GmU", "BshQAAEmEAACWgraFABJhMDqYBWNgAqCgABhYGlT", "NopTAUAJUK1NYHgBKh8Vg7GAVjoAKgABgzmmS", "EIueph0erASlTAUAJTSmAoAS4VqawPACXCAABIIFhg7GAVj4AMg4AABhZmmV",
  "BsIuedHgwEkQAAJI0AABIQQAAJDAraFABIQTAwOpgFZCAC44AABhZGlU", "BsIueph0erASxUwFACWNKYCgBIwVqawPACRggAASKBYOxgFZGAC4AABgzmmT", "Gwi550eDASISWlFOFYYOpgFZKACAVmlS", "GwGgjAACLYCcBwDBRQABFsBlElkYHAKBj4Po1",
  "NgWEoAARdAT8A9PwDGCyUS8YHAKBjaPpV", "14OJQAAi+AoQGhAZhJS8YHAKBi3spU", "DjsAAACkzBTBZYauXjrHAKBkXoo1", "OOwwAACiMYAARjAXYDY3YDMLbVycLHAKBj5Po1",
  "27mCCAIDA7GAVmIANycLHAKBjYGmU", "PpFoAAoQ2AAABQhmCmCywES8MHAKBjXoo1", "GOwAAAKMMYAARpATYDsM2AzC2UuRgHAKBjZPo1", "GxkwAAUoaUAAEawEsDUsCYuRgHAKBi5uoU"]

private def bank232 : Array String := #[
  "CwsMAAApwxgABG0BfA7B8DMLWEScHCwKBjZPo1", "URjJgAAoIIAABQQQAARvASwNLAmIRLwCwKBi6OoV", "N1jJgAAoYJigAAjiAnAcFlLwCwKBiXMoU", "G7BsDHBhGCgdTAKz8AHwCwKBhzFlT",
  "UnQABLQXzoAAloJhGExapmSD5AnKpgUAJyv+ACABiUFp0", "MgyDjQsKwkpMGAcZAIgO+ACABi5mqV", "2DYGODCMJi1TMkHyBPEAAAoiqYFACeOiH+ACABiaFp1", "G+HhhDExMWqZkg+QJkOqpgUAJkP+ACABhykp0",
  "G5nAAAEigWLU0yQfIE2FTAKAE2FjVLMkHyBNhZVLMnkBgSAIAA4+AQAGBIA+ACABhXBiz", "aAACP4CMEMFmHCiABg4ony", "GwLBsCwMWBhMKCgdTAK00AHSigADKBizFlV", "BjOM4hFzzo8GAkiAABJFTACgBWdUsyeQGB4AnQDAOSgEAAclAIADA8AdKKAAkBiVhi1",
  "DfBw8HDOGKUFAx1p8BWogAqKAAkBh0ll0", "hCEQi550eDASIQAAJEK2gUAFJU1izJA+QKSAAAUljVLMkD5ApKlmTyAwTAE6AYBykAgADlIBAAYJgCp4AABhaBi1", "ahCEQi550eDASYQAAJMK2gUAFEVNYsyQPkCiKqlmTyAwVAE6AYBysAgADlYBAAYKgCp4AABhVBi0", "bKAAERYBAABEWARghgsyEXPOjwYCVD4AABg4onz",
  "NjAACI0AjBDBZnKAYHnS", "Bo8CmEYSIAUFnx", "GmEYSIATlnQ", "NUEUEMdCfAVr4AJ0MArXwAToBgHNQCATkkP",
  "bQlCGTICthABABWwgAtwKAUEju", "SDgECgcGcGjBhGBq2dWllgjhl5so1", "NCDjBBiYqGgyxq2dWllgjhlykpU", "GuAQKBwaMGFq2dWllgjhlWLoz",
  "BphSBoGGgKWZPIDCkAYABhSAK2dWllgjhk3Biy", "sEgoOA4OJwig0BBOzqkFgjhl5vpV", "NqB4DQDQMGCpBBOzqkFgjhl3Mo0", "2QoOA4OJwhBOzqkFgjhlXlpT",
  "b4DAMDEIueph0erASIROzqkFgjhk3Iny", "LBQoOA4Jxc9TDo9WAlNxFBYp5bakFgjhlYPp1", "GqFBwSgAAkicE4RQKeWzqkFgjhlYupU", "GrgQi56mHR6sBLEYIYGIRc9TDo9WAlw+WzqkFgjhk3Inz"]

private def bank233 : Array String := #[
  "NJRgGCYEWR4ABhXnnS", "CJwDDgM4K7CxgDzgx2p8BW9gAicDEk0ABjVJm1", "21gDYzCeA0A4OFLMnkBh6AJhAAMPQBcDEk0ABi3hi0", "E4BhwGcC2gUAFJrsLzh4DHanwFb+ADpwOw0ABi1pm1",
  "BpOAYcBnArXYXnDwGOtPgK4EAFwOw0ABiWpl0", "DYNgWBYJgMJgMGLBDHanwFcGACo4KCIDABjVpm1", "DYNgWBYNmAwmAwYsEMdafAVwoAKjg4IDABi2pl1", "Dw8HBwsGLDWM4MdqfAVw4AKjgoKgABi0lm1",
  "PDwcHDbBhWwYzgx1p8BXEgAqODigABiUll1", "auA8AAAEjBGCGCYZXoBgHLAuByAABh5on0", "GtBIAAASUEwjCx6AYBzQJyAABhUFnz", "GuKMEMEwkDgQBzwJyAABhYnnS",
  "B4HgOCiwrBjODgMdqfAVyIAKlgIoCABi1pm1", "eB4DgW0BQAVmwrBjODgMdqfAVyYAKlgKgCABi1pm1", "B4HgODVbCsGM4OAx1p8BXKgAqWDgCABiWpl1", "0whFz1MOj1YCRCAABLwRghgmFwHoBgHXA2DgCABh5on0",
  "LgLgQi56mHR6sBJhAAAkECMEMExKcIueph0fqwFJegGAdkCZYSAABh5on1", "auAAABKhAAAkMCMEMEwq4EAdsDYSAABhZHnU", "NaCEXPUw6PVgJcIAAEigTCMLHoBgHdAyAABg0Fnz", "BoinCmEYWOBAHfAyAABgzlnS",
  "2YDAoCgYHAOxgFdCACAUGmR", "2YDAoLAoDgOpgFdGACATmlQ", "NOA4DHQnwFdKACAAOFAToYBXSgAoAWEkP", "GuDgZMgK6cAEcFABXTgAoAVEju",
  "mAyYDCgOYOwrDjgMdafAV1IAPjD8oanBO/eKBnUnl1", "BtoEYHMF6BlgFAY7U+ArqwATD8oanBO/eKBm2Jm0", "DawFg2D4PsDGAYJg4AgDsT8oanBO/eKBmZMoT", "BtwOHgEH8GYGEAQBxCoanBO/eKBlWGoS",
  "bsAwQwWD0ABzCanBO/eKBk3Inx", "OAw4DcM3gEDAw4gCAOodGLo41XYTvznKBoWLoV", "G3BcEwfAWBMMapZk/IDuEx2p8BXagAmLo41XYTvznKBn2Jm0", "LBqA2oDcBID8BDMDCAIA4QZGLo41XYTsdeKBoWGoV"]

private def bank234 : Array String := #[
  "DQ4DDgOYCwKLAVMdafAV3IAOgp6BoKBjWpl0", "G4DbgOYCwIsBwMdqfAV3YAMtBTkIAKBj2Jm1", "OAw4DmDSwIAAAojFgAAAFCEx1p8BXegAy0FOwAKBjaJl1", "GigYoHYHBaxwMpjrT4Cu/AB0FOwAKBi4Jl0",
  "DdgigACIgjBDBWEUAB1gxQDAOhAVOwAKBiZIoz", "3wigACJgmEYXEUAB2gxQDAOjAVOwAKBiUHoy", "aMCijAAAO8F4DHQnwFeKACAAOlAToYBXigAqBg3EkR", "H4HmB1gwHxGGTAeJGBmOtPgK8cAHR7tsDHgBj0ml1",
  "0zAOSwA2DCMLjmCAOpAfdtgYABi3Hp0", "GzBwwcZkyArywAQAB1YCACvLABdtgYABiVEjz", "DjAOdAO4FAwAAATmwJ2+AABi4un1", "0zAOFgDEDCMLOaAA5IGaAYB14CJ2+AABiYop0",
  "DRg1GAAAcsDmY6E+Ar0QAQAB2ICdDAK9EAF2+AABh3EkT", "aGBuBhYWAACPCpZk8gMkwBogAGSYA+AABg3Biy", "4OwKQDOCjgwMHCgCAOeB8AA0BhaMoV", "04OwKQDOCjgwMHCgCAOiB8AA0BhWJoU",
  "DVwAsAzBBgosapZkz5AioJjrT4CvZAB0Bg0nlz", "ClgDEwDlMAMYIYJsCMDMSCAIABiXHn1", "NKYA5MA5EAASYRgGCkgGAd6AyCAIABh4opU", "BWAeWAdEAACkywGYRhWHRAAdkDRAMA78B9YAIABh3IqV",
  "DTBWGAYAAB2wK2AZjoT4CvhABOhgFfCADRYAIABhXEkU", "NmDDA2JjGWeAzHWnwFfGACIABg2plz", "Ehw4BgAASMHDgDuBwRA2IAABObQYgAABh3In1", "BcALAMwmIAAmiMEMFMBABPh2YIA4OAdCgAABhaHp1",
  "a0AcBsTEAATxMIwpgIAJiDMEAcJAKgAABgzlp0", "DYYCUxTJkBX1gAgADhYBABX1gAoAVEjz", "bYrhgwGEAWqoy", "jAZ0BpgZEwaMBmExNAAcSAzQDAOHgFwYgAkBiaIp1",
  "BqMBnQGmBkTBmExNAAcWAzQDAOIgFwYgAkBiWIp0", "Bp0BoYBogYwAADjQEx0J8BX5gAgADiYBOhgFfmACYgAkBh3EkT", "wgoDAAAkQhgcwU0BsFAY7U+Ar9QAZFDgYABiWJm1", "GzBwwDAkGZMgK/cAEAAcXAIAK/cAEQbgYABiVEj0"]

private def bank235 : Array String := #[
  "BmAbMBwwDBEGZMgK/kAEAAcZAIAK/kAHxYjeAABi1Ej1", "NYwDiYAxghgmJIBgHGwDYjeAABiYopU", "zAdEAACkxYBkGEYWUQAHLgNEAwDjoBsEeAABh5IqV", "BqowEowAADmQE4DHQnwFf+ACAAOPgE6GAV/4ANqeAABh3EkU",
  "GuBg4GFhygAAj0CpZk8gMwQBogAGYIAqeAABhXBiz", "BSBSBCjGqWZOfIEnBMEGCoxqlmTPkCPwJjrT4CgBgAdGOAA0BiUnl1", "NcNwwAAJSC8DhMMapZk/IDnwE4DHanwFAFAAmOAA0Bh2Jm0", "mwDGwDjBsDMLAuAwAARDAVLMnkBmOAPAADMcAXDBCAIABi3Bi1",
  "GzwHJgHOUgACZCMEMExJAMA5SATBCAIABiYopU", "FIHSBypgAAUmWAzCMLKIADpQGiAYBysAmMMAIABiXIqV", "NlPAAAoirDAMAAA6cBHAMdCfAUA0ACdDAKAaABoMMAIABh3EkU", "jQDjQDAAAT4SwBghgmHoADqQE9MEAYABi3In1",
  "vA7wOGDRgAAHVgI4BjoT4CgIgAQABzEAnQwCgIgAT0xQAABiXEkV", "DQzCgQABTEYIYKAEAFOHaAgDmYBUIxQAABiZHqV", "EpsAACs6xQIAAoQmEYVACACggq0BAHNQCIxQAABh4HqV", "bDAyjAYpkyAoC4AEAAc3AIAKAuABQxQAABhVEj0",
  "BswSK4AAASaB48GAwpQAABg5Koz", "BthQ8KRoYMUAXqoy", "NokUGQU6mAUB0ACATmlR", "WeBw2AY2AcwIYHUwCgPgAbDHvpQMJBhkzmlV",
  "NGAbAMbANoDAwjHvpQMJBhkWLoU", "s6AzoDcCITY1SzJk+QKTwYGDGqWaaf0B3oDYY9zAMJBhkZNp1", "GnQGdAbgQqYGHEAQB34CY9zAMJBhj5MoU", "2uDwuCYGGNUsyfkBwEAmO1PgKBOAB9zAMJBhjWJmz",
  "KAwwORYAzgRYA5g2IAABOTHWnwFApAAiHCP3MDQBhk2pl1", "1wVwDVwDLARARAGBHCP3MDQBhkZMoU", "E4A7ATgDHA5DQwYlekP3MDQBhk2qp1", "4DIBjIBzBpBQQAAoikFsokP3MDQBhkZQqV",
  "NmD1mDMIwskP3MDQBhjzlpU", "bDgY4HMCFAdTAKBmABP3MDQBhjTmlT", "DAbEcDGAeoHYMwGxAAAJ8JjrT4CgagAZDOe+hTQBhk0ml1", "RgexMAZgMEMFMBABMQZggDq4B0Oe+hTQBhkaHp1"]

private def bank236 : Array String := #[
  "2YOLANgwjCmAgAmYMwQB1kAuKA/ABhi4np0", "BSTAAI+DOTAAI+CkBhGFkkABxUArIPABhiUFpV", "M4BmFTgHTgHMBhAAAJuCY60+AoHoAFSnJB54Bhj2pl1", "agNiqgOqA7DWIAABOQTHWnwFA/AAqU5IPABhjYJl1",
  "Bm2HYbExJqAAAnw5Y5IPABhi4FpV", "BphPiUAAUYWWYEKA6mAUEMAC5IPABhiTmlU", "0xWBgYGDxTJkBQRQAIAA7KAQAUEUADIPABhh1Ejz", "0wAABFYEwsCgRSzJ5AYBwAgAMA4AfABhhUBiy",
  "DQugN0DdA3QMwjCsJggDtIBEGcPADKBjYHp1", "BphmHAbwTBMEsDgY7U+AoJYAEzgADKBiWJm0", "10DugMYBgMmQFBNAAgADtoBABQTQALgADKBh1Ejz", "cAYDmBOjOCQMLR6igAKBi4mqV",
  "aYVAUCDB6igAKBiXNo0", "CwKCZAOMnPbAAKTDBJo/7AAKBi3npV", "BhNAcZOe2AAURsGMwttH2AAKBiaPpV", "aYTQHrYMZhX2AAKBh3Ho0",
  "2w2wMwc9gAEegQAAR6BMKVSzJ5AYGQAgAASMGAAYGQA2AAKBhVBiz", "DMBzB3BMHMGYTFSbAAI/AuDGCHuAAkBiaFp1", "Gtgdh6Fh2GxZUYnuAAkBh0Fp0", "eHgWBEGh4MEp8iKAABi3Ko1",
  "BgYSEgxx7Sn2KAABiXnpV", "BUZOebAAKzswTAigdTAKDGABU8QAABhzmlV", "G2G2BmDnsAAiSAgAAiSAmFgSgAAJ0KlmTyAwSgBAAAl4MAAwSgB8QAABhZhi0", "BvG8Gw57AAIlgIAAIlgLHHKpZk8gME4AQAAJBAwADBOAEQAABg1hiz",
  "G2AwQwTD0AB0MAuewACJoCAXIny", "eQH5AfIGMHIGMBkyAoNYAEAAcFgCACg1gAVHFgyQDKBj1Ej1", "mBpgdQGHph1AYTQGOtPgKDaABUceCQDKBjUll1", "GhoWFAQUWGTGqWZPyA6SAVAx2p8BQbwAKjjwaOHKBj2Jm1",
  "sDLA5yYABFUBYzBjAABFUBMFVLMnkBgxACAABJYGAAYMQAqOPB5oKBjVBi1", "UGUHYJp2GzgrqY60+AoOYAFRx4NAKBi4Jl1", "GhoWFF1hjDGqWZPyA6eAVAx2p8BQdQAKjjwK440Bj2Jm1", "BbANbAOcmAARbATAAAEWwEwsGgUsyeQGDcAMAAwbgBUceAT0ABjXhi1"]

private def bank237 : Array String := #[
  "EgMSA2Bg0YFTJkBQeQAIAA4ZAEAFB5AAoo4Udha1ABkVEj1", "Re6dJewACsxe6k5ewACszkwACL4C+IoAArLGgAAi+AscEqlmTyAwdgBAAAlUDAAMHYAVHCjcC1ABj1hi1", "2wfKgACSgjBDBMSQAHVwDOTAAIwgMkAwDh0AXCjcC1ABjZopU", "bw+VAAEnBMIwskgAOsgGSAYBw+AKjcC1ABi0FpT",
  "a+NAAEpBGCRRgAAHWwC4GOhPgKECABAAHEIAnQwChAgAdhTcC1ABiXEkS", "bwYRhY5AAddAM4K5AMA4jAG1ABhXonR", "3iYGAAB18AuB2MAoQoAG1ABhWmmQ", "DwPBYGwNsDnAwAITYWEJogDsIBUMEtAKBi6Qp1",
  "NPA8FgbA4kABBGwsIggDsYBUMEtAKBi2Lo0", "N/ALAoCABDFcGnABDGCAA7KAYAgDsoBMEtAKBiWGoT", "FrAnsHsGUH2BrBOKe0NAKBjYHp1", "KwNWDYOwPsDgQAEGEYBgAAATRgCAO0gFxTQNAKBi5soV",
  "24HDw+D+DiQAEKEwMIRYAATxiCAO1gFTQNAKBiYMo0", "NuBw8Pg/g4EABDhMDAlgCAO2gHQNAKBh4soT", "Ddg2AYIYLB6AA7eAdAKBhXIny", "oDCgNw0HgYgOJAAQMEwMKIggDuIBUcGNLAKBjWLo1",
  "FwXBCIwAArOjBDAijgQLAKBi3Hn1", "gIOGh4MgcCAAg4JgYZAEAd1AKjg0gAKBi2LoV", "BsIjAACslgXAWBKyiiNAAKBi5un1", "J0wAAFZ1U4NA4IAACTDrKONAAKBiYOn1",
  "N2DYJEAASoRghgrCSAA72AZIBgHIIAuNAAKBh5opU", "b4eEiAAJcJhGFxJAAd9AMkAwDkMAdAAKBhUHpT", "aMAwCK8AAA7+AXgMdCfAUKUACAAORQBOhgFClAAqBg3EkS", "NDGDGDSgNw4MDCYgAQGBY1SzTT+gOAQB8MWQAJBhjWpp1",
  "BoYGKBiga4BwKkxZknyBAoEYDCQgAQKBMWQAJBhi2qpU", "IRpNjVLMnz5ApMYUmxqlmT58gUmYDAYFtKACBwMY60+AoVYAFSSQAJBhi0nl1", "DVXgeC4IAAIJAsKaxZknyBBIFjVLMn5AcDgCY7U+AoVoAGSQAJBhiZpm0", "2QkNCAACCwOKaxZknyBBYFjVLMn5AcEgCY7U+AoV4AGQAJBhh5Jmz",
  "dAYwbQKDwbwd4GYMUhtGAABhi4qpV", "bMBgMEMEuYKACaMwQBymAJtGAABhiYnp0", "pMImAAFJsGDCMJcwUAE8ZggDlUAdGAABhh6Hp1", "1WwYMIwlzBQATIZggDlcAdGAABhh4Hp0"]

private def bank238 : Array String := #[
  "2GAYGFtBQATYWUyZAULkACAAOWQBABQuQAJhg1Ejz", "eBgoMoPgwW0oAIXAzgY60+AoXYAEQbQJAkBi0ll1", "awnMHMHYQAAQyBmMMdqfAUL0ACbQJAkBiUnm0", "bDAMDEgZMgKF+ABAAHL4AgAoX4AHQJAkBh1Ejz",
  "8EhDADAd0B3QGZMgKGCABAAHMIAgAoYIAGR36AYABi1Ej1", "1jgwjCXMFABNFw+B36AYABiYlp0", "BgAABSYRMAAKSQxMS5goAJ40YEH6AYABh6Fp1", "bipDExLmCgAmQ0YEH6AYABh4Fp0",
  "0wMFtBQATYcZQAAJFAqWZPIDESAGAAYiQA6AYABhXBiz", "BA8DPA+GDCcAACcyhCAJAkBh6Pp1", "DRA8D4YMJwAAJoyhCAJAkBh4Pp0", "FoaGMHYQAAQLAcU1izJPkCBYCxqlmT8gOKQBMdqfAUM8ACKwFFA0Bi4Jm1",
  "GCOAYWAYQG4BsTgAATIZQhGIQAYABi3rp1", "2CERgABWd4MIwl0AoAKY0BAHOYAmIQAYABiTlqV", "1YIYBgW0BQAVx1MmQFDVAAgADnUAQAUNUACIQAYABh1Ej1", "2MDBbQKACjDjKAABKYFSzJ5AYlwAwADEuAEQAYABhXBi0",
  "aIqwLAMEMEw9AAcZgCYABg3Inz", "GwPAx8H8G4GC2lABBcBnAx1p8BQ2wALhlAHAkBi0ll1", "GFQOcDnAwg2IAABNHZ3m0AAkBi3Mn1", "DYYBgVYkDJkBQ3wAIAA5/AEAFDfAAuG0AAkBiVEj1",
  "WGBxA6BqwGrAcCAAg6AjAkAQBx2ALhnAI0ABi3soV", "bAxCIwAArOmEYScMOGkA0ABiXFn1", "MBBhBmEYI4MWszgAABiZlqV", "GxgYKraAoAKkOEoAAEgwFSzJ5AYpwAgAAJvAwADFOAFwzgAABh3Bi1",
  "1YFgmIAAmIIwQwTE0AByGAM0AwDokAbDgAABhaIp1", "Brg4TEAATMEwjCyaAA5FAGaAYB0WALgAABg5Ip0", "bDAMCinAAAORwBOAx0J8BQ7QAIAA6NAE6GAUO0ADUKAXEkT", "2iUEUCwU6mAUO8ACATmlS",
  "CcJCQ0LAAAIWgOKaxZknyBC0BY1SzJ+QHJYAmO1PgKHiABE/gUMJBhj6Jm1", "DZwkJDQsAAAheAqaxZknyBC8BY1SzJ+QHJoAmO1PgKHmABE/gUMJBhj1pm0", "wVwDVwDEONmA7hwjE+gFTQBhkaOpV", "BtcFYHWB2AAAQzAWJbQKACiJjtT4Ch7gATE+gFTQBhkVpm0"]

private def bank239 : Array String := #[
  "CcKwOsDW0CgApNgAAENQFiW0CgApiY7U+AofIAHQ5AGABhi1pm1", "NnCsDrA1bBbSgAhuAsRKY60+AofYAE5AGABhiWpl0", "HgTMBghgl0AoAKMNAQB06AJpJAGABhi4nqV", "SGwiMAAKywYRhLoBQAUoaAgDp8AZJAGABhiZHqV",
  "DdWBgGCW0CgApw8pkyAogIAEAAdQgCACiAgAZAGABhh1Ej0", "tAQENCwAACH4DimsWZJ8gQ/AWNUsyfkBy6AJjtT4CiBgATAAJBhh6Jm1", "GQNBkD6JAAFEbg7g0MGKQj0AABhi4qqV", "LCERgABWdsDCMLLD0AABhiTlp1",
  "BawMAwMLaAoAK46mTICiEgAQAB1SAIAKISAB80AABhh1Ej1", "NnySAAKMLLMCgigdTAKIWAB0AABhhTmlU", "NMDAAACXglBhQIpZk8gMZoAQAGM0AJhg0Biz", "JlByEhYWAAAQFgGnCgx2p8BRDwAIgCQDKBiaJm1",
  "GpyEhYWAAAQGgGnCgx2p8BREQAIgCQDKBiZJm0", "DIDIBhGEugFABSXuRSYIBPFRCANAKBi0FqV", "NgsLCwMIwl0AoAKI7jhCANAKBi4lqV", "eHG8cMTEugFABTFVBCANAKBiYFqV",
  "N48DAwc8wACSwIAAElgVtAoAKEJKpZk8gMbIAQAAE6GAAY2QAiANAKBh1Bi0", "Dw40NDjjJioxBCALDgBiUFqV", "BvHgYGDnmAASeBAAAk8DiqlmTyAxugBAAATEGAAY3QAiALDgBh2hi0", "ECDDDnmAASiBAAAlECAAAUlFtAoAKSAAAUxUsyeQGN8AIAACZgwADG+AEQAYABhaBi1",
  "DSBBhhzzAAJTAgAASmBVQlUsyeQGOEAIAACagwADHCAEQAYABhVhi0", "2wsBghgmHoADn0AXPMAAlUCYABg3Inz", "sLB85AAE5GCGCYmgAOfwBpMwACVwM0AwDsUAbDgAABhaIp1", "N44fOQABNEwjCyaAA6BAGaAYB2OALgAABg0Fp0",
  "GvlIAAniMAwauAAA6DAFwMdCfAUSkACAAOyQBOhgFEpAA6KAXEkT", "N44MIwscgAOhQB6FcgGAdlgCAXonS", "BvEwAABBSAVtKACCkAsAADocAXA7GAUS0ACAYGmR", "aRYKwLgAA6JAGg7GAUS8ACAVmmQ",
  "1iYkcgAOiwBcgGAdogCAUFnP", "bRGgLQY6E+AomYAHTAU6GAUTMACASkkO", "DUBUAoBSAMUgDQwRxQVsIyVxXYTcBhRpXrpV", "NgsJgmDT8A1wD8A7wnFBWxyVxXYTcBhRo6Oo1"]

private def bank240 : Array String := #[
  "DfDiwsEIDaBCA4QlBWwLCABjXNo0", "sBhKb4LbtQAUmU3wU1izJ2+QKTKb4bAAFJlN8GNUsydvkCkzEoIgLCABi6Qp1", "GrAYLaBQAURU1izJA+QKIqzEoIgLCABi3qpU", "CYAAACkmAwQwTFqgY6E/4DqFUDoVgHUMEAwDt8ATFB8CLCABj5ooV",
  "BswKmAwQwTFqeY6E/4DuFTzoVgHcL0AwDuEAVB8CLCABjZIn0", "G2DBhGExaoGOhP+A4QVQOhWAcIMEAwDuMAR8CLCABi3ooT", "NsGDCMJi1PMdCf8BxgqedCsA4wXoBgHcoAiLCABh4Iny", "qA7UFCoOoMIMwMAQNjVLMeif8BygiOOEAABiYrqV",
  "GzBGAEBggYIGxqlmOhP+A5wTHWnwFFJAAuOEAABh5Jl0", "DbCYUO1DYtTTHQn/AdILFqaZPyA6QTHanwFFLAAuEAABhYpmz", "mCa2woAJzNTWLMmHyBOZwAAJzNjVLMmHyBOVzBQATn4FNmsyQfIE5UcQEAABiZOp1", "DAw38D+D/A/g1zBQATRsFNmsyQfIE0ZSQEAABh6Sp1",
  "DVgGBbQUAE8VNYsyQfIE8QAAE8WNUsyQfIE8ZYGKQEAABhZupU", "NcDBbQUAEyFTWLMkHyBMhJZwyEAABg3KpT", "EMBq4Bq4B2ExYQbFqaY6E/4DhgWLU0yfkBwwJjtT4CiqgAdSNgAABiVpm1", "DVcA1cA7CYBgMINTDoVgHFAqYoAOKBOxgFFXAAyNgAABh1GmU",
  "QoBqYAoAUlLgDS4A7CYtTDoVgHHAqYoAOOBOxgFFZAA2TIAAYBiVGmV", "CmAKAFEUcA0cA7CYUwAoAVmhTDoVgHJAqYoAOSBOxgFFbAAilOgAABiWmmV", "GgAAFMUcA0cA7CYtU6AYBywIAA5YE6mAUV0ADZOgAABh2GlV", "Deg6CM8AAE6FTAFAChCSoYJOgAABhYLp0",
  "8PCM8AAE+FbQKACkqaxZkgfIFJAAAKSxqlmSB8gUmYnAAABg6Qp1", "3w8IzwAATEFbQKACiKmsWZIHyBRFWYnAAABg4Kp0", "GxlgAAmYJimAwQwTFqgY6E/4DpgVQOhWAdMCAXooT", "B4NgzgzAhTAPYJwynQhg4AOBjXKo1",
  "CwaFwLaAoAKyprFmSA+QKztwxOCGHgABiYKqV", "DQAAE8TAYIYJi1QMdCf8B2QKoHQrAOyBggGAcCwAiGHgABh5IoU", "CkxkwAAUkAABMhYMIwmLVAx0J/wHbAqgdCsA7YGCAYBwNACoHgABhaIoV", "1UAABNhYMIwmLVAx0J/wHdAqgdCsA7oGCAYBwPACoHgABhYooU",
  "BrDFKYRhMWp5joT/gO+BU86FYB3wPgABg0Fnz", "FJyAASeBUFAwjCYtUzJ+QHAgKpqADgQExAI0ABiTlp0", "BAQ4YMIwmLU8x0J/wHBgKnnQrAODAXoBgHBUAKhAI0ABiaIn1", "0QEOGDCMGLU8x0J/wHCgKnnQrAOFAXoBgHBcAKhAI0ABiVIn0"]

private def bank241 : Array String := #[
  "MwAAApL4DAAFJYmJHzMAATIQAACmKeIS/CoCtBRlaFp1", "BuYqxMSPmYAAmwkqeIS/CoCtBRlXlp0", "GvgYAAnQ0oAAEsgSgQoEUsyeQGT0AIADJ6AES/CoCtBRkThiz", "3jgYIYJi1OMn5AcaAqcoAONAdhXAgDg+AG/CoCtBRj4nnS",
  "aQQYRhMWpxk/IDjwFTlABx4C4EAcIQAioCtBRizlnR", "1i1NMdCf8ByICph0KwDkQFjVLMdCf8ByICdAMA5EBMdCfAUYMACAAOEYAToYBRgwAKtBRh3kkQ", "bAsGY4HnnQYGDFqaY80/4DkwFQaBbTABi2mp1", "1YMxwPPOgwMFMPJWAcqA6BbTABiWJpU",
  "MZYGoDBDBMWpxk/IDlwFTlABy4DYsAjCQBi3nnV", "IzODdAKAAVkwjCYtUDJ+QHMgKoKADmQGAIA4VgBsa8DCQBi3HoV", "DN0AoABWXQCgAFUeDCMJi1QMn5Ac2AqgoAObAYAgDhaAEVjQDCQBi5HoV", "G5nBq6mEYTFqcZPyA50BU5QAc6AuBAHC8ANjQDCQBiYHnV",
  "bYGDoCgAFGFlYqUsyeQGVEALnnRgwEOEAAIcIADKiAHQJDABh3hi0", "cMPiUAAUl0YPOg8GApIAABSYRc86DwYCk5UpZk8gMqYAXPOjBgICCAAEBBAAZUwAuADABhaBi1", "G8MPiUAAURdGDzoPBgKIq5UpZk8gMqoAXPOjBgIGCAAEDBAAZVQAuADABhXBi0", "NomAwmAwYtTTHQn/AdKAsWppk/IDpQFDHanwFGXAAuADABhVpmz",
  "BswGEwGCmHQrAOnAVMUAHTgKHYwCjMgATABg1GmS", "0GMw4DzzmprA8AJSYGDFqaY80/4DqQFwWBa1ABi2sp1", "DdgzDgPPOQQAEkTAwY1SzHkn/AdWA2Ba1ABiVqpU", "B+BseHnmRNTWB4ASxMDBi1NMeaf8B1oDoGQHFABi3tp1",
  "ZgMbHsggAJEIwDAoewHFABi3rpV", "DQYtgNsDlNamsYeAFZlNamsYeAFUZqawPACTCYGDFqaY80/4DsQGWiwHFABi3Np1", "N2DNXPWQQAEqEwMGNUsx5J/wHZgOiwHFABiYrpV", "Btgw6AoABRhZTCpSzJ5AZZwAuedGDAQKBAACBQIADLOAGwHFABh3hi0",
  "HGPiUAAUl0YPOg8GApIAABSYRc86DwYCksVKWZPIDLSAFzzowYCBwIAAQOBAAZaQAmAFABhaBi1", "BvGPiUAAURdGDzoPBgKIqsVKWZPIDLWAFzzowYCCQIAAQSBAAZawAmAFABhXBi0", "NmAwmAwYtTTHQn/Ad2AsWppk/IDuwFDHanwFGtAAmAFABhWJmz", "FIGwRAd4GYRhMWqJjoT/gO9AVROhWAd6AkRQDAOJ4ATGnMA0YYBj3Io1",
  "GwMPiKAAKy6MHnQPBgKzpEggAJSCYGExqlmPJP+A78BMKCADgBiXLpV", "BrhoUaFEwQAE8RgGCUw81YBwEAqCADgBh2sp0", "0FHGcYAAAUmUFCmLU0x5p/wHAwDYCADgBh2qp1", "DVZgMJgMAAAE2FTDoVgHBQCpigA4KAUOxgFG3AAiADgBhVGmU"]

private def bank242 : Array String := #[
  "UGFwNw7g0kEABIIF9Jwk6J0fwYCqwLqTlDqAAVWBY1SzHkn/AcHAKjgyBZyQBj3LpV", "sDCVJ8AACrQLoBQACs6AAAURqUsyeQGXsALnnRgwEMgQAAhkCAAy9gBUcGQDCQBjXhi1", "HDGPiKAAKy6MHnQPBgKzoAABTGpSzJ5AZfQAuedGDAQ2BAACGwIADL6AFRwdACQBi3Bi1", "E6YAACs7MBhMBgAAAmYKmHQrAOGgFTFABw0AodjAKN+ABUFQdACQBjVGmV",
  "NmAwmAwAAATUEAACSQLFqaY6E/4Dh4BYtTTJ+QHDwCymO1PgKOCABFQdACQBi5pm0", "DbBiwYcUAACSwLFqaY6E/4DiIBYtTTJ+QHEQCY7U+Ao4YAEdACQBh0lmz", "bMBhMBg0KxqlmOhP+A4mAWNUsyfkBxMAoY60+Ao4oAGQBg1Jly", "BjQ88yKDAwXNrA8AJTKYeasA4qAdCwHFABiXsp1",
  "HDE+IoAArLowedA8GArOscWKWZPIDMSAFzzowYCA4CAAEBwEABmJADoGAFABh3Bi1", "G+EwGEwGDGqWZIfIEsWLU0x0J/wHGQCxammT8gOMgFDHanwFHLAAmAFABhWJm0", "JTWprMPACkqEwGEwGDGqWZIfIEiFi1NMdCf8BxsAsWppk/IDjYBQx2p8BRzQAOgAFABhWJm1", "NUFZgMJgMGNUsyQ+QJMLGqWY6E/4DjoBY1SzJ+QHHQChjrT4CjngAVABg1Jl0",
  "2YDCYDAAACVCph0KwDj4BUxQAcfAKHYwCjogAVABg2mmT", "Dg0KNCiYIACcjAMEph5qwDkIBk0AB4Bh2Lp1", "NCCwYsGAAAE0WNUsyQ+QJCCxammOhP+A5GAWLU0yfkByMAmO1PgKOqAB0AB4BhUlm0", "FC4JgMJgMGNUsyQ+QJGCxqlmOhP+A5KAWNUsyfkByUAoY60+Ao64AEQIAB4Bh1Jl1",
  "OFgxYMaAAAURmCAAmQnAcFKYeasA5OATAAB4BhaMp1", "bRxnGazBAATYVBQpTDzVgHKQD4Bg2sp0", "DjiYDCYDBjVLMdCf8BysAsapZk/IDlYBQx1p8BR3QALhoAABhVJl1", "FGNUsyUPkCiLGqWZIHyBRGYDCYDBjVLMkPkCVgsapZjoT/gOWgFjVLMn5ActAJjrT4CjvgAZPADgBh1Jl1",
  "FZgMJgMAAAExBY1SzJD5AloLFqaY6E/4Dl4BYtTTJ+QHLwDpjtT4CjwgATBAAABhZpm1", "CdMAABWd1sGLBgAABMwWNUsyQ+QJeCxammOhP+A5iAWLU0yfkBzEAmO1PgKPGABUAAABg0lm1", "GzAYTAYAAAJqCAABIIFTDoVgHMwCpigA5mAWU7GAUeUACAZmmU", "bYMWDDigAASGBUw6FYBzUAqYoAOagE7GAUecACATFmT",
  "2YDCYDAoU6AYBzcAgADm4BQ6mAUekACAVmlS", "UaEwGEwGC1NYHgBKVtCgAlLFqaY6E/4DnIBYtTTJ+QHOQChjtT4Cj1gAfAASUYBiVpm1", "0gQmAwmAwUwFACSIAAEkWNUsx0J/wHOwCxqlmT8gOdgFDHWnwFHtAAyUYBh2pl0", "BRocZxhFGgUAFJUFBam0DwAljMWppj0T/gOegHQEANUYBi2qqV",
  "BwmAwmAwWprA8AJEIAABRFbQoAJELFqaY6E/4Dn4BYtTTJ+QHPwDpjtT4Cj4gAdDwAUYBiaJm1", "BtFgxYMLU1geAEmHVbQoAJMLFqaY6E/4DoIBYtTTJ+QHQQCY7U+Ao+YAHwAUYBh0lm0", "BKa1NZh4AUlbQKACk2DFgwtTWB4ASoQAAChCtoUAEqFi1NMdCf8B0MAsWppk/IDoYBMdqfAUfUADIAAUYBh0lm1", "DZTUzBQAoirYMWDDKpgKAEuEAACXCxqlmOhP+A6KAWNUsyfkB0UAmOtPgKPuABUYBhUll0"]

private def bank243 : Array String := #[
  "BswGEwGC1NYHgBIQVMBQAkIKmHQrAOjgFTFAB0cAodjAKPyABUEUCQBiVGmT", "NmAwmAwW0KACRgmKdAMA6SAQAB0kAodTAKP2ABEUCQBh2GlS", "EBCwYsGFqawPACSgsapZkh8gSlbQoAJKCxammOhP+A6WAWLU0yfkB0sAmO1PgKP6ABU0BFADKBjZJm1", "osGLBhamsDwAk4LGqWZIfIEkVtCgAk4LFqaY6E/4DpoBYtTTJ+QHTQCtoCgArJjtT4Cj/gAVBUUEkAKBj6Jm1",
  "J0wAAFZ2wYsGGNUsyQ+QJYqYCgBKQQAAJSCxqlmOhP+A6eAWNUsyfkB08AqmOtPgKQCABUcUEkAKBjZJl1", "NmAwmAwWprA8AJWCpgKAErBAAAkQqYdCsA6iAVMUAHUQCdjAKQGABcUEkAKBi5mmU", "EwGEwGC1NYHgBLQVMBQAloIAAEmFTDoVgHUwCpigA6mAZTUzBQApJ2MApAoAERxQTwABi5mmV", "DZgMJgMFtCgAl4IAAEqEAACXgnQDAOqgEAAdVAKp1MApA4AFxQTwABiZGlU",
  "DbBiwYWprA8AJBAqYCgBIIEAACXCph0KwDq4BUxQAdXAJ2MApBIAFQTwABhzFmT", "DbBiwYW0KACQwIijCnQDAOsgEAAdZAJ1MApBYAETwABhTFlS", "NYtTTHQn/AdbAKmHQrAOtgFjVLMdCf8B1sAnQDAOtgEx0J8BSDQAIAA5WgBOhgFINAAuedGDAQFgHwABg3kkR", "NYtTTJ+QHXQCpigA66AWNUsyfkB10AgADroBMmQFIPAAgADleAEAFIPAAjQKAXEjw",
  "1i1NMdCf8B18AqYdCsA6+AWNUsx0J/wHXwCdAMA6+ATHQnwFIRAAgADliAE6GAUhEACASkkP", "NYtTTJ+QHYQCpigA7CAWNUsyfkB2EA4QKZMgKQmABWYBQAUhMACASkju", "BpjoT4CkKgATJkBSFQAIAKmEAFSzJ5AZ1QApQEIdQACAVjkt", "aACpjABOhgFIXAAgApC4AHrgFAEIdwACAVDjM",
  "NMdCfAUhkACZMgKQyABABUygApQEIeQACASjkr", "GzOAKdDAKQ2ABQ2AFAEIewACASjjK", "DUICEPoABQfAQh9AAMaIAKATAhp", "GofwAKATiiI",
  "aATCiH", "aASghm"]

private def bases : Array ℕ := #[
  0x400000004003001001002018080a1c290e,
  0x80000000400020004003001001002018080a1c290e,
  0x410000800000104003001001002018080a0c090e,
  0x4000000010002002001001002018080a1c290e,
  0x200010000002010002002001001002018080a0c290e,
  0x10000000000002002001001002018080a0c090e,
  0x1000100040010002001001206010080a0c090e,
  0x200080008002001041086010080a0c090e,
  0x4000080080008002001041006010080a0c290e,
  0x800020002000c002001001006010080a1c290e,
  0x1000000202000c002001001006010080a0c290e,
  0x8002001001006010080a1c090e,
  0x100010008002001001006010080a1c290e,
  0x400000000100010008002001001006010080a0c090e,
  0xa00040002002801001082010080a1c290e,
  0x200040002000801001082010080a1c290e,
  0x200040002000803001202010080a1c290e,
  0x40002002803001002010080a1c290e,
  0x400020002002801001002010080a1c290e,
  0x1000400020006000801001002010080a1c290e,
  0x100010002000801001002010080a1c290e,
  0x10000400018000900000402000801001002010080a0c290e,
  0x410000800000102000801001002010080a0c090e,
  0x100180100200809021c290e,
  0x800020002000400100180100200809021c290e,
  0x100180100200809021c090e,
  0x40002000200080100100200809021c290e,
  0x200080100100200809021c090e,
  0x20000400010008000400300140100201808021c290e,
  0x8000100040002000400300100100201808021c290e,
  0x20000000000000000000300100100201808021c090e,
  0x1000200200100100201808021c290e,
  0x1000200200100100201808021c290e,
  0x80040100210808021c090e,
  0x400480140300200808021c290e,
  0x20008000800080140300200808021c290e,
  0x200008004000400080140100200808021c290e,
  0x800040000040004080040100200808021c090e,
  0x4000400180240100200808021c090e,
  0x2000100008004000400180040100200808021c290e,
  0x4000100004003000200080040100200808021c290e,
  0x808020c090e,
  0x10000800040004000a006002000100d0808020c090e,
  0x8000400040008006002000100d0808020c090e,
  0x80008000800010008004002000100d0808020c090e,
  0x8000800010008004002000100d0808020c090e,
  0x800080000400010200200200090a09020c090e,
  0x8000800080000200010200200200090a08020c090e,
  0x800080000200010200200200090a08020c090e,
  0x40010200200200090808020c090e,
  0x20001000040010200200200090808020c090e,
  0x800004000102002002000c0808820c090e,
  0x80008000800004000102002002000c1808820c090e,
  0x800080010042002002000c080a020c090e,
  0x8000400080000042002002000c080a020c090e,
  0x10000400000401042002002000c0808020c090e,
  0x10000400000408042002002000c0808020c090e,
  0x400042002002000c0808020c090e,
  0x4000100008100420010008010020008080a020c290e,
  0x100008000420010008010020008080a020c290e,
  0x200008000c000020010008010020008080a020c290e,
  0x20000020001004001000008100200080809020c290e,
  0x2004001000008180280081808020c290e,
  0x1000000400010002004001000008100280080808020c290e,
  0x1000000000010002004001000008100280080808020c290e,
  0x20001004001000008100200080808020c290e,
  0x2000080004000c001000008100200080a88020c090e,
  0x1000000000200080008000084008100200080a08020c090e,
  0x200000008000004088100200080a08020c090e,
  0x8000200200040008000004088100200080a08020c090e,
  0x200040008000004048100200080a08020c090e,
  0x8100200080a08020c090e,
  0x10000900010001000010008100220080808020c090e,
  0x80000010010008340300080808020c090e,
  0x1002000010008300300080808020c090e,
  0x8002000010008100300080808020c090e,
  0x20000100008002000010008100300080808820c090e,
  0x2000000010100008002000010008100300080808020c090e,
  0x20000800010009000010008300200080808020c090e,
  0x20000800010001000010008300200080808020c090e,
  0x2000080010001000010008100200080808020c090e,
  0x100200080808020c090e,
  0x400000010002001202801010010a14290e,
  0x20040010002001202801010010a14290e,
  0x20040010004003002801010010a14290e,
  0x200020040010004003002801010010a14290e,
  0x400080004004001802801010010a14290e,
  0x40000200400080004004001802801010010a14290e,
  0x8000800000008004001003801010010a14290e,
  0x8000800010008004001002801010010a14290e,
  0x4000000040004001000402401010010a14290e,
  0x400080008003802402001010010a14290e,
  0x1000000010010001802402001010010a14290e,
  0x200010010001002402001010010a14290e,
  0x10001002402001010010a14290e,
  0x2000080040004001000402001010010a14290e,
  0x10000100008001003802000202008090214290e,
  0x200011000100008001003802000202008090214290e,
  0x100008003002802100202008090214290e,
  0x4000000010000100008003002802000202008090214290e,
  0x8001002802000202008090214290e,
  0x400001000040008001002802100202008090214290e,
  0x400001000040008001006802000202008090214290e,
  0x1000040008009002802000202008090214290e,
  0x20001000040008001002802000202008090214290e,
  0x20000000004000c011002002000202008090214290e,
  0x1000004000c001002002000202008090214290e,
  0x400020008011002002000202008090214290e,
  0x400020008001002002000202008090214290e,
  0x400001000200002001402102800202008010214290e,
  0x400001000200002001402102800202008010214290e,
  0x4000200002000402102800202008010214290e,
  0x4000200002000406002800202008010214290e,
  0x200010000200002001406002800202008010214290e,
  0x1000200002010402002800202008010214290e,
  0x2000200002001402003800202008010214290e,
  0x24002000200002000402002800202008010214290e,
  0x20002000200002000402002800202008010214290e,
  0x20002000200002000402002800202008010214290e,
  0x200002000100002001402002000202008010214290e,
  0x1000020002000100002001402002000202008010214290e,
  0x8000040006000402002000202008010214290e,
  0x402002000202008010214290e,
  0x8000800020010002400201004004050604290e,
  0x8000800000010000400201004004050604290e,
  0x1000100040010000400201004004050604290e,
  0x400201004004050604290e,
  0x200008000c000c0000400400281004004050204290e,
  0x2000800010400404400201004004050204290e,
  0x2000800010400400400201004004050204290e,
  0x8000800000400400400201004004050204290e,
  0x1000001002000c002001001004804090604290e,
  0x20000000000002000c002001001004804010604290e,
  0x202000c002001001004804010204290e,
  0x10000400000100100010008002001001004804090604290e,
  0x100010008002201001004804090204290e,
  0x400000080100010008002201001004804010204290e,
  0x10000002000080100010008002001001004804010204290e,
  0x2001001000804010204290e,
  0x8000800002002000801001000804090604290e,
  0x80001080010002002000801001000804010604290e,
  0x20010021002000801001000804090204290e,
  0x100000020010001002000801001000804090204290e,
  0x810002000080010001002000801001000804010204290e,
  0x1002001014810a04090e,
  0x10100081002001014810a04090e,
  0x100002000800000410000081002001014810a04090e,
  0x2001000400080010004801002001004810a04090e,
  0x400000010004801002001004810a04090e,
  0x100002000080004000c0010000801002001004810a04090e,
  0x8000400040010000801002001004810a04090e,
  0x20008000800002000402001003004000830a14090e,
  0x400000010004000401004000890a14090e,
  0x40010004000401004000890a14090e,
  0x4000002080004001000401804000810a14090e,
  0x80008004000400401005000810a14090e,
  0x10000400010002200400403004000810e14090e,
  0x100008000400010012000400403004000810e14090e,
  0x800040010002000400401004000810e14090e,
  0x800040010002000400401004000810e14090e,
  0x4000080000020008010002000400403004000810a14090e,
  0x400008000020008010002000400401004000810a14090e,
  0x8002000080204010810e04090e,
  0x100040008008002000080204010810e04090e,
  0x10000040020010002000080306010810a04090e,
  0x200010000010020010002000080304010810a04090e,
  0x80004000800100040800c0204010810a04090e,
  0x1000080002000200100000800c0204010810a04090e,
  0x800040004000c004080080204010810a04090e,
  0x10000800040004000c004080080204010810a04090e,
  0x8000000040008004080080205010810a04090e,
  0x200010004000a000080080204010810a04090e,
  0x400000002000100040008000080080204010810a04090e,
  0x10000002080014000480800204000890a04090e,
  0x200010000200080014000400800204000890a04090e,
  0x800400080010000402800204000890a04090e,
  0x10010000800400080010000400800204000890a04090e,
  0x4000100080000404000800a06000810a04090e,
  0x200080000806000800206000810a04090e,
  0x80000400200080000806000800206000810a04090e,
  0x20080010000804000a00206000810a04090e,
  0x1000080010000804000800206000810a04090e,
  0x200008000100008800400401800a04000810a04090e,
  0x1000100008000400400800a04400810a04090e,
  0x10020000400100008000400400800a04000810a04090e,
  0x400000020400080010000440800204000830a04090e,
  0x80080018000480800204000830a04090e,
  0x800400080010000480800204000830a04090e,
  0x10000400800204000830a04090e,
  0x400200010000002040010000400800204000830a04090e,
  0x100004000c00040000800440800204000810a04090e,
  0x400100008000400040000900440800204000810a04090e,
  0x100000008000a0010800480800204000810a04090e,
  0x10008000800080010800482800204000810a04090e,
  0x400010008000800080010800480800204000810a04090e,
  0x10200008000400060010800400800204000810a04090e,
  0x200008000400040010800400800204000810a04090e,
  0x800020004000400040000800480800205000810a04090e,
  0x20004000400040000800481802204000810a04090e,
  0x20004000440040000800481800204000810a04090e,
  0x800000004000400040000800480800204000810a04090e,
  0x800008004000400040000800480800204000810a04090e,
  0x80002000400040000800400800204000810a04090e,
  0x2000800080000040c002000400404004890214090e,
  0x80000400803001001000804890604090e,
  0x80000800040000400802001001000804890604090e,
  0x80002400503001001000804890204090e,
  0x200000800040002400502001001000804890204090e,
  0x10000000010000400502001001000804890204090e,
  0x100002000400402001001000804890204090e,
  0x8004000600040001000100400801004810604090e,
  0x80002000400040001000100400801004810604090e,
  0x80002000400040001000100400801004810604090e,
  0x4000400000401001400200801004810214090e,
  0x8004000400000401000400200801004810214090e,
  0x1010000c000400004000200400200901004810204090e,
  0x80001010000c000400004000200400200801004810204090e,
  0x4000080008000400004000200400200901004810204090e,
  0x20000100400080000400402803000800810614090e,
  0x100400080000400400801000800810614090e,
  0x10000008008000800400801001800810214090e,
  0x20000100080080010400400801400800810214090e,
  0x2004000080080000400400801400c00810214090e,
  0x8004000680040000800200801000c00890214090e,
  0x20000010004000600040000800200801100800890214090e,
  0x80002000400040000800200801000800890214090e,
  0x400010001000800201801000800810214090e,
  0x8000400010001000800200801000800810214090e,
  0x20000110004000400001400800800101000800890604090e,
  0x4000100004000400000400800800101000800890604090e,
  0x8000400002400500801101000800890204090e,
  0x8000400002400500800101000800890204090e,
  0x8000400002000400800101000800890204090e,
  0x80000000040002000400800501001800810204090e,
  0x400002400100080000904800101001800810204090e,
  0x400100080000904800101001800810204090e,
  0x4000100082000804800101001800810204090e,
  0x1000100080000900800101001800810204090e,
  0x8001000100080000900800101001800810204090e,
  0x80001000100080000800800101001800810204090e,
  0x80004000810002400400800101000800810604090e,
  0x1000000000100008002000400801103000800810204090e,
  0x800008000100008002000400800103000800810204090e,
  0x2000400800101000800810204090e]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let text := (if k < 122 then (if k < 61 then (if k < 30 then (if k < 15 then (if k < 7 then (if k < 3 then (if k < 1 then bank0 else (if k < 2 then bank1 else bank2)) else (if k < 5 then (if k < 4 then bank3 else bank4) else (if k < 6 then bank5 else bank6))) else (if k < 11 then (if k < 9 then (if k < 8 then bank7 else bank8) else (if k < 10 then bank9 else bank10)) else (if k < 13 then (if k < 12 then bank11 else bank12) else (if k < 14 then bank13 else bank14)))) else (if k < 22 then (if k < 18 then (if k < 16 then bank15 else (if k < 17 then bank16 else bank17)) else (if k < 20 then (if k < 19 then bank18 else bank19) else (if k < 21 then bank20 else bank21))) else (if k < 26 then (if k < 24 then (if k < 23 then bank22 else bank23) else (if k < 25 then bank24 else bank25)) else (if k < 28 then (if k < 27 then bank26 else bank27) else (if k < 29 then bank28 else bank29))))) else (if k < 45 then (if k < 37 then (if k < 33 then (if k < 31 then bank30 else (if k < 32 then bank31 else bank32)) else (if k < 35 then (if k < 34 then bank33 else bank34) else (if k < 36 then bank35 else bank36))) else (if k < 41 then (if k < 39 then (if k < 38 then bank37 else bank38) else (if k < 40 then bank39 else bank40)) else (if k < 43 then (if k < 42 then bank41 else bank42) else (if k < 44 then bank43 else bank44)))) else (if k < 53 then (if k < 49 then (if k < 47 then (if k < 46 then bank45 else bank46) else (if k < 48 then bank47 else bank48)) else (if k < 51 then (if k < 50 then bank49 else bank50) else (if k < 52 then bank51 else bank52))) else (if k < 57 then (if k < 55 then (if k < 54 then bank53 else bank54) else (if k < 56 then bank55 else bank56)) else (if k < 59 then (if k < 58 then bank57 else bank58) else (if k < 60 then bank59 else bank60)))))) else (if k < 91 then (if k < 76 then (if k < 68 then (if k < 64 then (if k < 62 then bank61 else (if k < 63 then bank62 else bank63)) else (if k < 66 then (if k < 65 then bank64 else bank65) else (if k < 67 then bank66 else bank67))) else (if k < 72 then (if k < 70 then (if k < 69 then bank68 else bank69) else (if k < 71 then bank70 else bank71)) else (if k < 74 then (if k < 73 then bank72 else bank73) else (if k < 75 then bank74 else bank75)))) else (if k < 83 then (if k < 79 then (if k < 77 then bank76 else (if k < 78 then bank77 else bank78)) else (if k < 81 then (if k < 80 then bank79 else bank80) else (if k < 82 then bank81 else bank82))) else (if k < 87 then (if k < 85 then (if k < 84 then bank83 else bank84) else (if k < 86 then bank85 else bank86)) else (if k < 89 then (if k < 88 then bank87 else bank88) else (if k < 90 then bank89 else bank90))))) else (if k < 106 then (if k < 98 then (if k < 94 then (if k < 92 then bank91 else (if k < 93 then bank92 else bank93)) else (if k < 96 then (if k < 95 then bank94 else bank95) else (if k < 97 then bank96 else bank97))) else (if k < 102 then (if k < 100 then (if k < 99 then bank98 else bank99) else (if k < 101 then bank100 else bank101)) else (if k < 104 then (if k < 103 then bank102 else bank103) else (if k < 105 then bank104 else bank105)))) else (if k < 114 then (if k < 110 then (if k < 108 then (if k < 107 then bank106 else bank107) else (if k < 109 then bank108 else bank109)) else (if k < 112 then (if k < 111 then bank110 else bank111) else (if k < 113 then bank112 else bank113))) else (if k < 118 then (if k < 116 then (if k < 115 then bank114 else bank115) else (if k < 117 then bank116 else bank117)) else (if k < 120 then (if k < 119 then bank118 else bank119) else (if k < 121 then bank120 else bank121))))))) else (if k < 183 then (if k < 152 then (if k < 137 then (if k < 129 then (if k < 125 then (if k < 123 then bank122 else (if k < 124 then bank123 else bank124)) else (if k < 127 then (if k < 126 then bank125 else bank126) else (if k < 128 then bank127 else bank128))) else (if k < 133 then (if k < 131 then (if k < 130 then bank129 else bank130) else (if k < 132 then bank131 else bank132)) else (if k < 135 then (if k < 134 then bank133 else bank134) else (if k < 136 then bank135 else bank136)))) else (if k < 144 then (if k < 140 then (if k < 138 then bank137 else (if k < 139 then bank138 else bank139)) else (if k < 142 then (if k < 141 then bank140 else bank141) else (if k < 143 then bank142 else bank143))) else (if k < 148 then (if k < 146 then (if k < 145 then bank144 else bank145) else (if k < 147 then bank146 else bank147)) else (if k < 150 then (if k < 149 then bank148 else bank149) else (if k < 151 then bank150 else bank151))))) else (if k < 167 then (if k < 159 then (if k < 155 then (if k < 153 then bank152 else (if k < 154 then bank153 else bank154)) else (if k < 157 then (if k < 156 then bank155 else bank156) else (if k < 158 then bank157 else bank158))) else (if k < 163 then (if k < 161 then (if k < 160 then bank159 else bank160) else (if k < 162 then bank161 else bank162)) else (if k < 165 then (if k < 164 then bank163 else bank164) else (if k < 166 then bank165 else bank166)))) else (if k < 175 then (if k < 171 then (if k < 169 then (if k < 168 then bank167 else bank168) else (if k < 170 then bank169 else bank170)) else (if k < 173 then (if k < 172 then bank171 else bank172) else (if k < 174 then bank173 else bank174))) else (if k < 179 then (if k < 177 then (if k < 176 then bank175 else bank176) else (if k < 178 then bank177 else bank178)) else (if k < 181 then (if k < 180 then bank179 else bank180) else (if k < 182 then bank181 else bank182)))))) else (if k < 213 then (if k < 198 then (if k < 190 then (if k < 186 then (if k < 184 then bank183 else (if k < 185 then bank184 else bank185)) else (if k < 188 then (if k < 187 then bank186 else bank187) else (if k < 189 then bank188 else bank189))) else (if k < 194 then (if k < 192 then (if k < 191 then bank190 else bank191) else (if k < 193 then bank192 else bank193)) else (if k < 196 then (if k < 195 then bank194 else bank195) else (if k < 197 then bank196 else bank197)))) else (if k < 205 then (if k < 201 then (if k < 199 then bank198 else (if k < 200 then bank199 else bank200)) else (if k < 203 then (if k < 202 then bank201 else bank202) else (if k < 204 then bank203 else bank204))) else (if k < 209 then (if k < 207 then (if k < 206 then bank205 else bank206) else (if k < 208 then bank207 else bank208)) else (if k < 211 then (if k < 210 then bank209 else bank210) else (if k < 212 then bank211 else bank212))))) else (if k < 228 then (if k < 220 then (if k < 216 then (if k < 214 then bank213 else (if k < 215 then bank214 else bank215)) else (if k < 218 then (if k < 217 then bank216 else bank217) else (if k < 219 then bank218 else bank219))) else (if k < 224 then (if k < 222 then (if k < 221 then bank220 else bank221) else (if k < 223 then bank222 else bank223)) else (if k < 226 then (if k < 225 then bank224 else bank225) else (if k < 227 then bank226 else bank227)))) else (if k < 236 then (if k < 232 then (if k < 230 then (if k < 229 then bank228 else bank229) else (if k < 231 then bank230 else bank231)) else (if k < 234 then (if k < 233 then bank232 else bank233) else (if k < 235 then bank234 else bank235))) else (if k < 240 then (if k < 238 then (if k < 237 then bank236 else bank237) else (if k < 239 then bank238 else bank239)) else (if k < 242 then (if k < 241 then bank240 else bank241) else (if k < 243 then bank242 else bank243))))))))[i%32]?.getD ""
  decodeSaturatedCell 21 i (bases[k]?.getD 0) text

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 2 k E (witness i j)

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
private theorem page60 : Segment 7680 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page61 : Segment 7696 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page62 : Segment 7712 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page63 : Segment 7728 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page64 : Segment 7744 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page65 : Segment 7760 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page66 : Segment 7776 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page67 : Segment 7792 6 := by
  decide +kernel

private theorem allRows (i : Fin 7798) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append (append (append (append page0 page1) (append page2 page3)) (append (append page4 page5) (append page6 page7))) (append (append (append page8 page9) (append page10 page11)) (append (append page12 page13) (append page14 (append page15 page16))))) (append (append (append (append page17 page18) (append page19 page20)) (append (append page21 page22) (append page23 page24))) (append (append (append page25 page26) (append page27 page28)) (append (append page29 page30) (append page31 (append page32 page33)))))) (append (append (append (append (append page34 page35) (append page36 page37)) (append (append page38 page39) (append page40 page41))) (append (append (append page42 page43) (append page44 page45)) (append (append page46 page47) (append page48 (append page49 page50))))) (append (append (append (append page51 page52) (append page53 page54)) (append (append page55 page56) (append page57 page58))) (append (append (append page59 page60) (append page61 page62)) (append (append page63 page64) (append page65 (append page66 page67))))))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V}
    (distance : G.dist a b = 2) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (seed : EarSeed G a b 2 0) : Dyadic G :=
  ear_search_conclude (total := 7798) (root := 7797) G
    distance cap floor ordinary atA atB near seed db witness [0,1,2,3,4,5]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.EarDistance2Mask0

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near seed
  obtain ⟨xs,size,distinct,pair,edges⟩ := seed
  have placed : Erdos64BoundedCycles.EarSeed G a b 2 0 := ⟨xs,size,distinct,pair,edges⟩
  exact Erdos64BoundedCycles.EarDistance2Mask0.complete G distance cap floor ordinary atA atB near placed
