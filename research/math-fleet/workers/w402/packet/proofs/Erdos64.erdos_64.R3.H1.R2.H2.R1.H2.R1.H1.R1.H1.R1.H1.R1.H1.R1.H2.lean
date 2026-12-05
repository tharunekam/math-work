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

namespace Erdos64BoundedCycles.EarDistance2Mask1

open SimpleGraph

private def bank0 : Array String := #[
  "sOw4wFMAlgBgsHUU0CBIYBj6NpV", "2w7DjAUwCWAGCw0U0CBIYBjZsnV", "N4+OYFYCcAw4U0CBIYBi5tpU", "DeOYFYCcAw40CBIYBiYMnT",
  "b2B2ArACBIYBh2Imy", "BBgHcYHGBnA5rIReg61f7ASlYAwGKRTRYAYBi4Po1", "BsGAdxgcYGcDmsjB6DrV/sBJFYAwGJTRYAYBiYvoU", "axsYwZgDgNcMABLHhjRYAYBh2snT",
  "GsbGMGYA4BLwxYAYBhXMmy", "Bq4C4CYAwHBYAYBhYLnx", "GtA0CwGCgYBg1nnw", "CGAhgPg+BcC8C4LwJDLc4igABj4Fp1",
  "b/AfwBeAF4BeAXAQlEAEETLc4igABjYKpU", "BgAYBYFg2AsCU8AACknAWAxIYY4igABjZQp1", "BoMADALAsGwFgKnAWAwYY4igABi5wpU", "NVgFYCWAlgCwJwJQiACDCY4igABiZKoT",
  "Bq4C4E4E4BwVA4igABh1JoS", "DQYBYFgAACHCsDCgABg3plx", "BuoAcAHACKATmlQ", "GuDg4YAVJlv",
  "a4DAAWomO", "bQAUHmN", "G3AAUnkM", "FDj4zgLAIyJgrJPGSOQ2cchuBnZPp1",
  "MMbHF9JMbawAKzYTAgwSgnIYSOQ2cchuBn5IqV", "axsathMCaDBKLIYSOQ2cchuBnaPo1", "BpYBYHMBGBMLIYSOQ2cchuBm5spU", "KQAAFJjSgAApJwHB2BMFngYSOQ2cchuBmZspV",
  "GqlgFgcwEYEx4YSOQ2cchuBmYtn0", "acBwdgTBYYSOQ2cchuBl4spT", "BoWABYATAUSOQ2cchuBlWqmS", "acBwdgTBSOQ2cchuBlWlnx"]

private def bank1 : Array String := #[
  "C72ALAOwCwJgNRxQCR4BjaOpV", "DbvYAsA7ALAmCRxQCR4Bi5roV", "Nu/AOA+A4LBxQCR4BiZupU", "2/AOA+A4LBQCR4Bh3roT",
  "NPAPAawCR4BhVpnS", "BgHYYGGBwe6K0tQxX/gEpcFgWCwMDHPAB4BiXto1", "BoGAdhgYYHCLnrS1DFf+ASRcFgWCwMHPAB4Bh4tn0", "bduDYCwOgoABLGwMPAB4BhXLoT",
  "Bt24NgLAS2Bh4Bg4LnS", "OACgDAoAyOwE1BhzxRYABiaRp1", "NOACgDAoAyOwFBhzxRYABiYop0", "N7A7AODxRYABh2ooz",
  "MmAOw4Cw4AsAoERxz1BYABi5NqV", "2DANWAVgCgkgAx4Fz1BYABiXnpU", "DDMMYAwIya/UABPEAAApMwQqOKBYABi6PpV", "BphmGMAYAAACZDSMmv6gAKIzBOOKBYABiZto1",
  "GsbGYDBGTX6gAJsOthOKBYABh5vpU", "BrGxmAwUthKBYABhWnoz", "bMEwIwAYExYABg2sny", "FgWD0AwKAw9AFAcgAzYFTzQEmABi1mnV",
  "TAZMBuFmDg2AMHDoBQACsqeKAKABiXroV", "HgHgC4B4eAuAdgKeCASABiVpnV", "BGBxgbhduDYAwarqp5YAABh4LnV", "2YJgfKgACTCjATkoACMQIYEx5YAABhZspU",
  "G2Fg+VAAEqFMBrJLAAjMCMFYAABg2FpT", "NfGgACXCzAcrMBGAMKAWqmS", "BthYJgXCjBYAXsmx", "GuDsAmAYYAXJlw",
  "bwsBhIAWKmv", "GvgLAwAUllu", "GzAAVFmN", "aAUHlM"]

private def bank2 : Array String := #[
  "uzYCMBWArAVJDBBDQkBkaOpV", "27NgIwFYCsHJDBBDQkBj5to1", "NuzwJgXAuJDBBDQkBjZupU", "2zwJgXAuDBBDQkBi3toz",
  "NXgF4BrABBDQkBiWonS", "DAHYMBgwHcD4ugxqULV/4BKRgWCYEkME8AkBjXsoV", "GgMAdgwGDAdwQi57GpQtX/gEkRgWCYkME8AkBi4Mn0", "bd3AMGwOjIABLGYME8AkBiXNoz",
  "Nu7gGDYCWYE8AkBh4tnS", "3cDcDmAmBqADFB8AkBhXImx", "Bu4CYEwJYtXgDHBkBg3qmQ", "BgGoZ2wMBgxKWkceABi6Op1",
  "BoGAahmwMBgxKWkceABi3Mp0", "axqgJgJrQCYEoWkceABiWsnT", "NBQDTAXAKBqADPBkceABh3Imy", "CjtMCwAAJSjAKgWBgIUkYrgABjYNnV",
  "G2sFuDpyAASRTAXA4YUkYrgABi2op0", "GulIABLFMB0n2AASxXAUGoAMKBkYrgABiXImz", "JhAAJzIQACRDOKQACctcGAAnMnmAASIWuGAAkQiWSk8OABjXIm1", "LBawAAAJo2AABJhTAXA3hgSyUjgABi6NnV",
  "BrhbgAAAnjYAAEqFYGgIyyUjgABiWonU", "NWBYCVMAYBgyUjgABh4roT", "asAipgTAGBkjgABhXqmS", "GuCwGBgjgABg3LoR",
  "BqwJgaKAVJlw", "asFgYIAXKmP", "BrQNQAZcCAUomu", "aAUnkN",
  "BQLALAmAjIz4A4JwwTNeMXHY5D8Bn4wp1", "GJUhFz74ABWZgmAYE6wLCMETFNeMXHY5D8BoYoqV", "NVmCYBgTTrAsJQTFNeMXHY5D8Bn6QpV", "DUwEwPYCYCwITFNeMXHY5D8BnZuo0"]

private def bank3 : Array String := #[
  "KQAAFJlTAAApKwLB+BYHBSChhIABiZuo1", "GqpgJgewEwFgSihhIABiZPoU", "asCwfgWBwShhIABh5Ooz", "GrAsH4FgcBhIABhXloS",
  "0PAA8ADgEPW7YBhYDIABg3rnR", "bBsFvA2A4CCZIYr4A1QeFFLe8B4BjYMpV", "Bt2sFMBxGA1AA1wZNYrwBh4CpbwB4BiZqm0", "G24VgETA1AA2QZNYrwBiIDbwB4Bh4Kmz",
  "14HgtgFwHwGswANsHwB4BhVFmS", "Bd7AFgBMAqTOADdBVJgaAEplRS1gAwBjaMpV", "272ALACYBqABvgsaGABJHxS1gAwBi5qm1", "bd+AcAWAqTOADQgVSYGgBLFS1gAwBiZspU",
  "2/AOALAagAaMCxoYAEiG1gAwBh4Kmz", "b4eAuAKwFgAwBhVHmS", "IMA4MA7WBMAYFgrBS0gFABiaNp1", "NgwDgwDWBMAYFgrBS0gFABiXspU",
  "C7WBmAAAAKTGA1AA1YFjQwAJYsaGABIQTFLeAABiZqm1", "27WBmAVjAazAA1oEAACRCAABIwVLeAABh5KmU", "G3bg2BMDUADXgWNDAAkwsaGABJQbeAABhWKmz", "G3bg2BMDWYAGxA0ri+AABg2qmS",
  "G+HgEKuAYWEAYOnx", "GiAg0DHEAXLnw", "GugOgPAAVmnP", "BrwPAAUolu",
  "XAXALAVgFYD4PgnAcMsRw+FcFkBl4mp1", "GhYAFgHwHwB8BOA5MULl+AORMsRw+FcFkBlYrpU", "GwbBMGYGYEp4AAFJWBYBwDBwzRw+FcFkBlZRp1", "N2DYJgzAzAVWBYBwDAzRw+FcFkBk5xpU",
  "DWYBmAWCsCsAcCUaADQwHRw+FcFkBkZLoz", "a2A2A4XBcBQOShcfgDRQFw+FcFkBj1moy", "KwKwHQHQFgclqGK/AHcMwNQANHAZtYrwBn4CoI4fCuP8Bk6Km1", "2sCsB0B0BYHJahivwBwgzA1AA0kBm1ivAGAQCoI4fCuP8Bk1Im0"]

private def bank4 : Array String := #[
  "bYWC4C4CXIYr4A0sBclqGK/AHGC1mABpYD4Bg1FmT", "BQ2DYE+wMmBMCxwwLWAwBi3tqV", "0LAAsA7AJgGoAGngLGgwAJomA4AwBh4Km0", "BwAcA2amQaAFJa+E1Mm0AKT8BYCps4ANRAVTYDQAnjYAAwBhaMp1",
  "DQ4AOAV+AsBqABqYCxoMACZDYAAwBhXqm0", "1WAVgPg+BTKADVQEwBg1HmT", "BwGHAabBgMBQNBSAKFABh6Pp1", "GhwGHAbBgMBQNBSAKFABh3up0",
  "amAmBmjAJgWKFABhXMnz", "IYDWBYDIDTAfCbTYAE5GBYJDFA9YABiYNp1", "ZgGYDUwAAAE0YwGoAGvgLGgwAJsLGgwAJqCYoBYABh5qm1", "GswDMAmAAAAnjGA1mABsICAAAnQgAAJuCoBYABhXqmU",
  "1sBsBYCWYGoAGxgLGgwAJ8LGgwAJyDYABg4Kmz", "sCwJvmYAAnKYAwLBI5IAFABh3sp1", "MwDMA+BgACaIAACaKYGxgNZgAbOAgAAJmCAAAnoLngAABhZqmV", "DWwGwHwY02ABPFjQYAE8VgmBqABtICxoMACagsaDAAn4PgAABg2Km0",
  "BrYDYD4GAAJkJKsEwNZgAbWAuKEKAWqmT", "NWBYEwEwAADbQEAAdUCkKAYply", "DXBwWBYAADbwEAAdcCAUllx", "Bq4C4DiAB2QLkAGKQCAXonQ",
  "GtA0DiAB2wLkAGKwCAVonP", "DehQAGLQCAUnkO", "G7goADF4BAAYAgCAWHlN", "GsQKBgKAVnlM",
  "aAUFkr", "aAUGjq", "NgzADABgCwLAwMBgnDEmTyGwKisYlGIzBqZvo1", "Ng1MAMA4DCwWCcUmTyGwKisYlGIzBp4un1",
  "DRDwMBgUCMxiUmTyGwKisYlGIzBpYNpU", "3wMBgUCMximTyGwKisYlGIzBo3uoz", "BqwDAoMcODyGwKisYlGIzBn2loS", "0YFBjhwGwKisYlGIzBm3Fnx"]

private def bank5 : Array String := #[
  "BvDFgIBhWKmw", "DgA4AsCwmDwMLwDDHAEHHBJj3Fo1", "NVgFYCwc/AAIIvY3gFGCY4Ag4IBi3Mn0", "bAbAmB8SgACkmAYBwcFgRhkgA4IBi3uo1",
  "BrYDYEwKmAYBwcFgRkgA4IBiYun0", "B0B0AYKgGBQYcLxggAHBJi2nqV", "DdQNQDgVYMEAAIBh2Km0", "aWAWAcEoYABDh4YEAAIBhZLoT",
  "BpwHAoEYIBg2LoS", "NMLAAAIGDjgwIBg3snR", "DagUVacAUMCIBg1Jlw", "BvCUYIBg2LnP",
  "FYBWAmCjjicclQBIBJjZLoV", "04DgLAmCziwclQBIBJi5Fp0", "eAeBDAXBwo4IFODABjXMn1", "HwfA4WG2BgxmSjgg0DABi4un1",
  "EwTBGAGBMGAwShmeADABi5Qp1", "BOmAAArO5gZgDAqwxKOeADABiZLoV", "G2FhMAwMtjBhOeADABh5wpU", "BvHFgYSYxeADABhYLpT",
  "N2DYDDMjABg1ooS", "DTBhanMQm+APUE4GDABg3snR", "DZgcGDABg2qlw", "DcWpzEJvgD5BUDABg2FnP",
  "VgFYCYIYCi4v8AD5GAsCkUEWSuUdEgBl6Lo1", "NXAXAsIwLgMDgUEWSuUdEgBlVlo0", "0sAsCMB6m8AoMBEWSuUdEgBk1qnz", "+DwsLCMnwWpzEJ++ATkwDAODjYKRQRZK5fEgBlZOoV",
  "N2DYDAMB8VAAE0Tg4sJQRZK5fEgBk3ro0", "3YNgMAwNTg4sIRZK5fEgBkYrnz", "0wMFqcxCb4A/hDAWpzEJvgDzgXMbwCiwFZK5fEgBj4MnS", "bMAYAAAeIIAAekCtTeAUaAq5fEgBi3qlx"]

private def bank6 : Array String := #[
  "C4HC4Fh2AGBnDkkgqNABJj1lpV", "2MCMDsA4JgkkFQ4ABi1qn0", "GwMbAYJgPkkAAUk8DGJySQdAABi3rpV", "N2BjYDBMBU8DGKSQdAABiZLn0",
  "B2ALgHYAuAOBgzpJPAABi4nqV", "wYMGPAYbSOAKZAbJJPAABiYtqV", "DXwAwHwAwNZJPAABh2no0", "0wMFqcxCb4A8IEYFqcxCb4A/IE4GJPAABhYMnT",
  "DQwBgAADxgQAA/YE4GPAABg3qly", "HBwGBhgweDMUEceBgBJjVln1", "DQ4CGAwjAYIRx4aABiZuoU", "DRQIwYmDBx4aABh3FoT",
  "CUAYJQBh2BY73NAABi4ppV", "EwHgTAeBwxjWLHONAABiYopV", "NMCwDBanMQm+APeBAAATxWpzEJvgDxwHYGHONAABh4MnU", "aWBMBKAAHxAgAB5IDYMONAABhXqlz",
  "Dg4WDBgmZKSABgBJiZLn1", "buAMBhGAwQiOAaABiZuoU", "UmU8AACk9AYMTBhGOAaABh6OoV", "Gq9AYMTBhGOAaABh5OoU",
  "DDYNgMFqcxCb4A/YEAAApK1OYhN8AemAnAxIxQAABh4MnV", "2wsJgVAAD+gQAA9UBOBgxQAABhXql0", "2YLgWqLEJvgD/gYiAB/wIAAEtB5ZQAABg5Noz", "NsNBaosQm+APBAYiAB4ID4sAWmoy",
  "Bq1OYhN8AeGAgAB4YDMKwAWKmx", "awtTmITfAHigK1OYhN8Ae6A0YAWLnQ", "Bo4K+C0YAXKlv", "ayAFBQCAWomO",
  "4OEwccKGQkp3gA6colFHDsDIxcosBmYOpV", "DRsAzAWBYDwGFxdwAORcFHDsDIxcosBl5ro0", "0eA2BwcEgxcXcADsaHDsDIxcosBlVloz", "DbgUFCCnWADiHDsDIxcosBk3GoS"]

private def bank7 : Array String := #[
  "1IEgW6gAcwyABg1Glx", "GvU6wAdQqcYAOoXJwBREAyABg1JnQ", "GwGwOwJg4m3AAdwuYtU2oT/gEJzQh+D2gBjaNp1", "GtgNgdgTBw+AAcILmrU9iE/4BBHQh+D2gBjWFn0",
  "NCwALAIYBzcABxgra7gAcYLYAUXAIh+D2gBi2Imz", "IwIwLgOls3KX/AOUEwksQh+PaABkWnp1", "DMAYJTjByl/wDnBlMwAc4OzBenQh+PaABkZNp1", "N2AMAwDAm9iEvgDpBVsKTQh+PaABj4tp1",
  "OwOwEYDQwDAAAdYIAACZDMSaEPwaABjZsm1", "BvwfAmAMDD4AB2gteKAAmw2aEPwaABi2sn0", "b8HwJgDAwAAO8GlsEPwaABiXsmz", "BowDAsDoYADggTpjByl/wDggYOXwCkoBPwaABh4uoS",
  "0wMHB0MABwwJ4ISpy/4BwwMHL4BScA6ABg3KoR", "uC4GwHzQxsl/wDigTCcjABxQNEmr4BSkA+VyQB4YBjZtpV", "NmCYAwGHwADjgRgmPaSADABiaMn1", "bYWAwY+AAckCYWaSADABh5sn0",
  "BvQdA2A4MSexCXwBywMmr4BS8AyADABhWnpT", "GtgNgLAAAOaBW13AA5oFDABg2Lmy", "eHgsGwLBYMKHDFJy4BTMAuCJ8AABiZyqV", "b2B2BYMWDwcCJ8AABh5Jp0",
  "aWAWBeBeA2RQAEsZ8AABhVmpT", "HwfAyTSwAJEMMBDAObgAOqBAAAkQtgBTkAqCLAGgBiWIm1", "EwEwGLCwGAAACTCAAOuB2xQRIAABh3sm1", "a2A2AsCwNkUABKhnKgAEXBXJ3AA7IEAABPERIAABhZrpU",
  "NeB4HBwbIoACXCuTuAB2wJLIAABg1qpT", "a15QAEhBAABGwRFW6gAd0CAVGly", "NHAHAdAAO+B0UAAITAuUvgFQwCAYKnR", "BpQFA6AAcCA1CuUvgFRQCAVqnQ",
  "uB8HwcHA9S7ABwYC+AAcGAuatT2IT/gEJ84ILILFsBkWFn1", "BvHBwQapfgA4UBc3AAcKAtgBUkAmGILILFsBkWIm0", "BsCwLAxYPUuwAcOAvgAHDgLXhQAFJc1ansQn/AIY54wxBVAFsBkWsn1", "BuwLAsDFgpZgA4kBAAHEgKrnrU1iE/4BAhwwxBVAFsBj3sm0"]

private def bank8 : Array String := #[
  "BpwHBBS7ABxYCqC0wAgwsGIooAIBi5LoT", "SmwAAKsM40k6Cl/TACrDKk+AABVhjSToKXdMAKsMGqX4AONAXNwAHGgLYAVRAMnlFJBYIBj2Im1", "GwLBsCwMWClmADjwEAAceA6561NYhP+AQ4ck8oooAIBjXsm1", "Bs4AAE8YzwAATxOA4IKXYAORAVQWmAEBBY8oooAIBi5LoU",
  "NJTgOB0AA5MBW5IAIGCwoooAIBiYqnT", "aoKEFLsAHKgKoLTACCg4ooAIBh4roS", "NUFB0AA5cBW5IAIOCoAIBhVFnR", "a9S7ABzICpZgA5kBWnAFXQCIBg1Jlw",
  "C4M8CgKCQ0kkZYvaABkWnoV", "2CwMDBQg9iEvgDnQHaLSSRmvaABj6NoV", "GwJgMNMDAAAc+AuetTWIT/gEMXPWprEJ/wCHgsaSSM0aABjYMm1", "bsFgYGCguTuAB0IDRSSM0aABi1npU",
  "NmAwUFB0AA6MBW5IAIDAsSM0aABiVqnT", "DZgMKKFuoAHSgIAAQKBYM0aABh3Kly", "DWGHwADpwFzVqexCf8AhwuatT2IT/gEDgc0aABhWsnx", "NYYAAHUgLnrU1iE/4BAQXPWprEJ/wCCQOaABg3smw",
  "BYOgUHTWp7EJ/wCEsPm1iE/gDqwEgwnLLCCOEABj4Pp1", "Btgw6C1NYhP+AQRMIPYhL4A60BxQrLCCOEABjZtoU", "MJgMAAACkugAHXgIAAQxW5IAIOCtyQAQeBYEssIJIABjYqnV", "NMJgc9amsQn/AIEKoAA7EBc9amsQn/AISC561NYhP+AQiBYssIJIABi4Mm0",
  "aoVA561NYhP+AQYXwADswFzVqexCf8AhYLmrU9iE/4BCYGsIJIABiWLnz", "aYAABChW6gAdqAgABDQQAAhUCwIJIABh3qly", "NYdAAO3AQAAhwrckAEPBW5IAIXA4JIABhWqnR", "BrnrU1iE/4BAQQAB3IC561NYhP+AQCBc9amsQn/AIZA5IABg3Mmw",
  "FgxYMLckAEJc9amsQn/AIGCAAEJfAAO7AXNWp7EJ/wCAwLmrU9iE/4BDYEySyjgABi2Fn1", "DbBiwYc9amsQn/AIKC1b3dABBFr6AAgiAAO9AXPWprEJ/wCBQLnrU1iE/4BDoGSyjgABiWFm0", "atyQAQxat7ugAhi6AAd+AgABBwVuSACBwK3JABD4FiyjgABh4qnT", "GgABAhAACEgtfQAECFbqABwEAgABBIEAAIAgLCjgABhYKly",
  "DVuSACDC1b3dABBhdAAOBgEAAIWCtyQAQWBW5IAIBgLgABg1FnR", "DaXRVuoAHBQC0KKC4AWqlw", "DXQADg4BW6gAcHALIAUFgCAWomP", "NEgVScAUGgCAVplO"]

private def bank9 : Array String := #[
  "1kAKDwBEdFRnBj1omN", "NFRnBiUnkM", "DVJwBQmAJnBhUmlL", "CwsAwBgOAMBYHBhSTTkhcSBBJlVGm1",
  "1cBcB4JgnGDPALRMDAwsIwZwChcAZNOSFxIsBkZwo0", "DWgaCQsGGGOIwZwChkAdOSFxIsBj4Moz", "Bs4AcAYPclfgFkOOSFxIsBjXrnS", "BuQLAwoSFxIsBi2JoR",
  "NWBQFxIsBiTmmQ", "1hDl2AXwpIsBhVlnP", "bIsBhUmlu", "BwHAWBMGXFr3lDwBJjaLp1",
  "acBwFgTBlxr3lDwBJjXFpU", "NVgFYCMCgAAdjYe8oSABiXJlz", "FwFwLCYDwPA4KHjB7WfwDiGQz3j8CwBj3lo1", "DSwCwCYCDWcAotAEz3j8CwBjXtoU",
  "Ng2AwhEwAApIwXA4WFSGe8YCwBjYPo1", "bsGwGCowXA4WFGe8YCwBi4voU", "FgFgDgLmlVwA4QbDR7LL3gABj3Kp1", "BsGwGAwW2FaGLL3gABjXIp1",
  "bMEwRgAwDFNy5eAWUDGLL3gABi3LpU", "sLCYJUwAAKSGBjl0iQATEGY8Z73gABi1lqV", "Bsp4AAFEVcwMwAwGUAAdIJgZ73gABiXJl0", "BthYTAGBiizF73gABh5LnT",
  "3jiwGBLL3gABhVpnS", "Br4EHtZ4BbwJwGD2s4BSCAPgABg4Nnx", "2IGvY4BcQKgw9rOAUhgCAWmnw", "aKAAWKmv",
  "E0HpGUGf4B8vQekZQZ/gHyg9Iygx/APlqD0jKDP8A+VoPSMoM/wD5Ug9Iygz/APlKD0jKDP8A+U0OiUYM/wD5QekZQZ/AOKBsBE91vOPww2Bm5FqV", "YNdAyMAKSQB80J7vGFABkYIo1", "NPA+D4FgjCTPALyBMDAwlBnAKSwB0J7vGFABj4wpU", "PgeB4FgjCTPAL2BMDAwjJgAApMoM4BSaAOmhHPGFABj4wpV"]

private def bank10 : Array String := #[
  "G/A8DwLBKEWeAX0CYGBgrGDOAUngDoRwdOOxiBuBmZQo0", "GhgBgDgAAB9CtqVXADngTARwdOOxiBuBl3qmz", "B4HwHgfAsEYSZ4BYICYGBhKDOAUpgDJIT3CoOxiBuBm4wpV", "+B4PgeBYJQizwCwwEwMDDYwZwClUAZJCOCoOxiBuBmZQo1",
  "NmIAAniGAGAOA6YwACeIAAeYK2pVcAOqBMJCOCoOxiBuBl3qm0", "GhgBgDgEr1tSrcAPUEAAdcCYCOCoOxiBuBlXJlz", "GtgBgGCwQQAD3BfBqVbgB7guCoOxiBuBk4soS", "a8AwMQQAD5BfBqVbgB8gioOxiBuBkWLoR",
  "BrDgAAH2C9bUq3AD7BOxiBuBjTmmQ", "boq2pVcAO+BYOxiBuBjXKmv", "GggrBiBuBiWJlu", "GqgBTKAJuBhUolN",
  "BYGwbBMA4AwWDntcANnhjRwigCwBi3Nn1", "GlgbBsEwDgDBYPc1wA1HhhwigCwBiXtnU", "BpYBYD4D4AigCwBh0mlT", "NnAnAWCMFs8AtsBOiC2dgGkMFs4BTaAKgCwBhYroS",
  "G1BUDglcGeAW6AnRBbOwDWGC2cApvAGwBg1noR", "DoFgsCwHgMKHwcSUVywWABjWIqV", "DWwGGwPgUAAARRUVywWABizmmU", "NsGBgjJyvALjAck5XAKdQBVywWABiYupT",
  "NgNgMTwAQVgAAAiQqWeewWABjTmmV", "Dg4a4DgDA57XADVBRhSxywWABi4Nn1", "NAAATxhFgABPGwYGCcnK8AukByTlcAp7AGxywWABiZupU", "DSXjDBrpK8AusBSTlcAp9AFywWABh4OpT",
  "0wMNgfGC3NOhKv/AREGwWABhWqnS", "SBsBsC4Lg0DCRh3OAABi5Ip1", "BroDoEYEYD3QYuTToSr/4CSJh3OAABiTmmU", "BEBEAGAOmK4M/ANCBOgDoAsBcIQARcFQx7UgABi2LoV",
  "wxCIwAArOqCgAACMgqGPOAABiTmmV", "NMDDYNgdIwACTDOSVeAXuA6mPOAABh5qpU", "DWGPDwdIwACVCiSrAL5AfOAABhVGpT", "1zzAAJcPLBaVeAX2AuAABg0mlS"]

private def bank11 : Array String := #[
  "a4OAQsFpV4BfoCpbABqwK0q4BUeAJgOBhYJlx", "DaKELVYBf4CpbABrQK0q4BUiAJgOBhWJlw", "WB4JCYLgYzhKxTz6AeBJj5LoV", "GmBhx4HbJymfgGxAotCTtk5TP+AgjKefQCQBi4OpU",
  "aMGTA57XADZgVqS57e4AhiYefQCQBiYtnz", "OAAACcwiwAAnJglg57XADagVqS57e4AgQsCBzQCQBiZtn1", "0wfJrjoUyesBNF8Iya46FM/rATRUPA7ZOUz8A24FFoSdsnKZ/wEGFRzQCQBiXFpU", "N1MEsHPa4AbkCtSXPb3AEKFhzQCQBh4Nnz",
  "DfDwXAa5TPALGgFymcAqfAHQCQBhWqnS", "BgYRgRgHQ9rmfgG9A1AAABKVDHnAYiQBj2snV", "BUBUCMAICKgRQlDHpaMEeBJk3LoV", "BsGwDBrngwACqNg55gAEsXPa4AaCArUlz29wBBQWFDHpCAiQBj4tn1",
  "bBsAwQiMAAKzutgAABIhe5rgBoYCtSXub3AEHBYUMesAiQBjXtnV", "DfDwXAXAdIwACTDOSmeAWXAJ0SUzsA0UBkpnAKqQBMesAiQBi5qpU", "aICDQOkYABKhSqTPALMgE6JKZ2AaOAyUzgFVYA+sAiQBiXKpT", "DXPMAAlw8p0LUzsA0kBsAiQBh2JlS",
  "G+HgdC1M7ANLAVLYANLAVLDACHgmAiQBhYJlx", "GiAgdC1M7ANNAVLYANNAVLDACAQIiQBhUllw", "bBwdNFwZ+AaeA9AUBhFrzpouDP+AhMWvOmi4M/4CAwNKQ8sgABi5LqV", "24OgOl64M/ANRAVLDACCJQJgsOAIIrgzgFWoAye8sgABi4Jl0",
  "HgdtHwZ+AamArA+FGeAWlAJgYUAIAKSlIM4BVuAJknvKLgABj5wqV", "BqwHbF8GfgGqgK1JdBvcAQIVVgVAMAIEMnvKLgABjXsoU", "GsHbF8GfgGrgLAgIKGXvKLgABi3moz", "NmBakvc3uAIUK1Je5vcAQaBvKLgABiWqnS",
  "BrQLUlz29wBDhUFqS2D+4AhwvgzgFX4AqLgABh4Nnx", "WpNIR7gCAgrUmcI9wBAQVqTKEe4AgIMUAARmKkvc13AEZjACsEAfcLgABiYIo1", "HweCwLBFAAEUZQizwC2IBMDCKkvc13AEUdjBnAKwwBc8I4LgABjZQo1", "GxgRgAAAjitSXPb3AEFBWpLnt7gCFQN4RwdKAYBj2rn0",
  "DYwIwHPUtmAESFakvc3uAIOCtSXub3AELgYRwdKAYBjWqnT", "DAYAYAAAIsOgtSXPb3AEJBAAATl1GzepeOwAritSXPb3AEMgTDR5COCYAYBkZtn1", "zRgGAAAEaFakue3uAIWCAAAmi57XADZwFakue3uAIbAsKJCOCYAYBj3Nn1", "2YJgDAmIAAnjNakvc33AEeHEpCOCYAYBjXrp0"]

private def bank12 : Array String := #[
  "0MAMBakvc13AERBJVLDACHgqWGAEPgTARw5DgYBjVJlz", "BOi1Je5uO4ArwhgBgCgAABAIEAABOQAAgCAmEhHDkWABjXJlU", "NGAYFqS9zXcARUFSwwAgMCqpbABt4CpYYAQDAWBHDkWABi3plz", "NAABFwTBakug3uAIFArUl7mu4Ai4KwKgGAECgXDkWABiYsoS",
  "2RWFqS6De4AgcC4KgGAEDgTkWABh2LoR", "NWpLnt7gCCQK1Je5vcAQSBUsMAIJApC2ABgzmmQ", "eDg7aPkz8A3cBWB8qM8AuSATAwopJnAK2wBsMXSuAABjZIqV", "GDTBakvc3uAINAqWGAEEQAAgi9zXADeQFakvc3uAIGgLFhimOAABi4NnV",
  "GnbN8mfgG9gIYBgtSXSb3AEHgTAwc9UswAhiYphgAYBi3spU", "BsQCDQLUlz29wBCIFz1LzACBC5+AAQIVqS2T+4AhEC+TOAVwgCphgAYBiZNnz", "DAMAAACc0ELUlz29wBCYFz1LzACDC5+AAQYXPa4Ab+ArUlz29wBBMBU8MlIAYBjWln1", "YBgc8YABNGEVLGGAFZ1akvc3uAIVAqWGAEKEAAIUL3NcANAgFakvc3uAIKgLCnhhgAYBi3tnV",
  "GhgGAAACeLnjAAJ4rUl0m9wBC4EwMFSDACFwPhhgAYBiZspU", "aMDBKtSXSb3AEMgWGFSDACGQJhgAYBh3MpT", "GsDAtSXPb3AENgVqS9ze4AhsCpYYAQ2BAACGwJgAYBhTmmS", "BRakvc27gCUzWpL3Nu4AlMlqS9zbuAJStSXuadwBKVqS57e4Ah0C56l5gBBQXPwACCgrUlz29wBB0BMHV4ABh3Nn0",
  "cBwAAAFJWpL3N7gCHwKlhgBBwQAAg4LYO4ACDgrUl7m9wBB8BMNLT6WgABjYNnV", "4a4AAAFEVqS57e4AgCAuepeYAQkFz8AAhILntcANGgFakue3uAIQgJhop6WgABi6Nn1", "2ijVakue3uAIBgLnqXmAELBc/AAIWC57XADR4BWpLnt7gCEYCwp6WgABiZNn0", "CUYTc9S/zACkwk564ABSZThFz1L/MAKS54YABSZRhTwAAoQrUlz29wBAUBc9S8wAhoLn4ABDQXPa4AaRAK1Jc9vcAQlAbFPOAABiWln1",
  "DZRhNS/DACiMJKAAFEZThFS/DACiKq1Je5vcAQHAVLDACHggABDwXua4AaTAK1Je5vcAQnAWFPOAABh3tnU", "BrnqXmAEAgVLDACAQKlhgBAkBAAAlwqWwAaVAKlhgBCkBMPOAABhYplz", "GufgAEBgQAAgMCAAECwERQADS4BAACFYCYOAABg4JlS", "BrnqXmAECgVLDACBQKlhgBA0BUtgA0yAVLDACFoCwAVJlx",
  "DXPwACBwJwp4KAAabAN4KwAVplQ", "NU1gA06AUobwBe8AtgBQBACAXImv", "NU1gA0+AUobwBfEAtgBQDACAUGmu", "apbABqEAoQKAUnkN",
  "HwfAcHFhYcHBcDhhg6BUEKinZBJn4lqV", "sCwWGsGBgxYHBOGGeBUEKinZBJnaPo1", "Brg4cYwxnChGGeBUEKinZBJm3uo0", "BvYCwTAMFhGeBUEKinZBJmZKoT"]

private def bank13 : Array String := #[
  "BvwOFgYcCPoMJBJjVFoS", "GrAjAh4PoMJBJi3Fnx", "bmAxaVeAWAgDhgYBhVplQ", "BMHYCwTAMBgMFIKl4BYGAMYpbhH0OABkYKpV",
  "bMHYCwTAMBgMCVSh4BYKAMpbhH0OABj5KoU", "MSnCKkra939wBSZwBwFJW17u4AhjwMAYG4oYI+iwWBkYun1", "+AAAAojcGYAAAQIdWDHFDBH0OABj4JlV", "DeBChjM1iElDBH0OABjZwpU",
  "DcUOGBDMojBH0OABi3uoz", "0IKOGMYIhH0OABiVJoS", "BoQKStr3dwBAQWOKH0OABh3Inx", "bsBiuCOABg0olQ",
  "Cj4PgbAWAwlGavALFQBycVcAoTgBcMlTQAOBjYnp1", "34PQPQGSirwCxcAYyZwBYuAMmYAoUgBMlTQAOBi4spU", "HwfA2AsEp4AAFJMJRmrwCxkAc8JxVwChWAFwzzQAOBi5Rp1", "N+D4GwFgVMJxkrwCxsAc8JRVwChaAEzzQAOBiZxpU",
  "NdgHYAWAMDCUUq8AsdAGLWLSr8A1YHzQAOBh5Koz", "Br4D4A4DDCIqsAsfAGLWLSr8A1oHQAOBhVFoy", "Bo4A4AwMWlXgFkIAuBg0mlR", "iAiAcDg4TBxOMMaAJBJjVHqV",
  "acBwZgZgAAAijhhjQAYBiVplU", "NLALAOCUcAAgoPEo4AWTgDGAFDkAJjQAYBh5Ioz", "GnAcCgQlEeALKQBjACh2AHQAYBhWooy", "aoKAAAQkFCkrZ8AbkCYBg0nkR",
  "LALAmA4ODBSEra90PeARmEM8cCAWBjXFoV", "bMEwLgHA5+AAQ0GDmv8AsvAGM8cCAWBi3Nn0", "TBMAwPgMAAUmwY4MJgQzyQAWBi3uoV", "2YJgGBWwY4MJgzyQAWBiYOn0",
  "BuYGYCYDhKKkJatn+AQGBYzyQAWBh5Koz", "Ddg2BYKMSQAWBhWKoy", "Hh4cMODGTGgggYABiaOoV", "Bvh4cMODGWgggYABiXFoU"]

private def bank14 : Array String := #[
  "NYYWBz8AAgsCoOfgBZ6AL4AUTwAiOdQz54YBk3Inz", "UngAEGgZTwACDQMZ4ABBoGE8AAg0C+ZgACczgBRRADPhPKGR4YBk2op0", "YYWBYHzMAATRAAAKTScCAEmGk8ALQQBnACimAGx4RzqGR4YBlaIp1", "DcxwcHzMAATxVSifAFoYAzgBRVAD4RzqGR4YBk0op0",
  "GvgYAAmQkoAAQmBAAAlwoalbPgDUwERzqGR4YBkUnkT", "N2DYGAAAR0ERQAAROBxzqGR4YBj4plS", "b4eGeKkKjqGR4YBjUolR", "DbDIXiGR4YBiXtnQ",
  "BvBF4YBhWonP", "DWswBRhAD4YBhWLmu", "8BsAcBwIwEUJWzsAdMo4AWogDGAFGMANghgTwABi5Io1", "GyDGhoHgTgpfgA5GE2ALUwBnDAFGUAIhgTwABiYLp0",
  "BrB4B4C1Jig8P4B2JgTwABh1HoT", "aoKDwRQlbOwBxClEeALVwBjACjSAETwABhVooy", "a8DwKS1h0bwDmHwABg0nkR", "Eozh4Ba2ALYDYDhhgsHg4TjDgFG0ALhhhjQABi5Rp1",
  "Bs4yh4Ba6ALYDYDhhgsHg4SjDgFG8AJhhjQABiZxpU", "DbguA4EqOyMN4BwgyiqHgFr4ArUk6Iw/gHCDFCoVgG2gJhjQABh5Qoz", "DdDQUEqOyMN4BxgpVGHgFsIArUk6Iw/gHGDFCoVgG3gJjQABhYFoy", "BYccLAlDE0Oe1n4A5QfBzwkgOABi3Fp1",
  "GuDgwQ9s3XADnBYozwkgOABiWln0", "G1gVgMHA5CVs7AHSC6AFHkAIkgOABh2onT", "KwKwGDgOB0xgAE5mhK2dgDrBpPAC2kAZwAo9gBsGEEAABiaIp1", "DbguDFB0xgAE0ZoStnYA7QUonwBbWAM4AUfQAmEEAABh3Ip0",
  "G5jnjAAJ46qS1h0bwDvBEEAABhUnkT", "DZgmBwAABFweWEAABg4qoS", "G2FhRIsAVGoR", "G0UMWlXgFuYA4AVplQ",
  "NAAHHAuazgC3UAWswBSHACAXMmv", "oeGweBgYSVtdTWAPljxh+Clx6loYBmXFqV", "bsFwFgGAwMap3gFvIAxh+Clx6loYBl2qnU", "DRwGGIoS9bPwBzQMo4AW9gDGAFI0AJ+Clx6loYBlZIoz"]

private def bank15 : Array String := #[
  "4Dg2CEqAAE5GCW+Dms9gDyEwlNCTCEhABj3uoV", "LguCEigABWSwNGBjVO8At/AGU0JUEhABjWqnV", "GgAAJ4wlQAAniOAwxFCXrZ+AOmBnHAC4EAYwApJgB0JUEhABi5oo0", "NJSgzIoS9bPwB1QKUR4AuDAGMAKSoAZUEhABiYIoz",
  "CsCoFQHQAwKFgsNCMSFnwBABjYvoV", "1gcBQYihL1s/AHZAwjgBcOAMYAUmQAyFnwBABi4Io0", "DwFQFQFwHUicAO2BAAATxihzWdgDtgTCMaBnwBABjYtnV", "xCSgABREAAAoiOBrEUJetn4A7oGkcALiwBjACk6AEx4nwBABi6Io1",
  "NyElAACmOpQZFCXrZ+AO+BSiPAFxoAxgBSfAD4nwBABiXIo0", "aYGFKpCXrZ+AOBAaMnwBABh2plT", "N4GB8AA4MBU+IAP0FinwBABh4Lny", "NUMUhL1s/AHCgKHpWz4A1CARABg0nkR",
  "SgFAsAGAGCMBsTAARmIEAIzRCJbpQ8ABjWqo1", "BrDFBQJXB/gFy4AuEVNYtJ0Qf/4CKMFIW/sA1KAZbpQ8ABi5PoU", "DTAAAEcQAA8oFSEvWz8AcWA2bpQ8ABiYplT", "GGHQJqhJCXrZ/wCJC6ADAHYtKJQf/gHnAwlgBc2AMoAUrQAqOHTA8ABjYIpV",
  "YY2aoyQl62f8AiwpW2MtwA9IGSEvWz8AceAxlgBc6AMoAUrwAqKPTA8ABjYopV", "ZmqzU1i0nRJ//gI0IYEkJetn4A5EBSiXAFz4AygBSxACpLTA8ABi3IpV", "DQAAEyEwdFIABMhAABHhAAD2gVIS9bPwByYDZLTA8ABiZplU", "GsrAAAIiCAAHvAqQl62fgDlQGTTA8ABh3JlT",
  "0MAkAMBSEvWz8AcuAoelbPgDWYB8ABg0nkS", "Cg6DoFgzIgQAioJhCLABgOBiWlo1", "08AWAnAFgDBrjAARcGLiIARcF0zoSr8A1uAbABgOBh2qnU", "CQDgVAOAxUDqEgAFJmhJ2UUd4CMgooqwC6sAaTOhKvwDXIBk8AAOBh1FqV",
  "G7A6JIABRHYFQAARsEAAPyB8AAOBhUmlU", "BqwNAsDQOBg0nkT", "CoOKghgMwNAzBoNCMKBgCABiVqp1", "NUCkAykA4MAxgbEwAEQgYgQAiEC5seAUxQAqBgCABh2qo0",
  "KHIHIAwJW2LtwA8EBbEwAERgYgQAiMC9UUrbR33AEhBtFDQOABiWqo1", "MLgYuCYKLiIARKB1gAAAojooKAABh6NnV", "axoZoWFFxEAInA5qoKAABhWonU", "DWGAAARSBAADxwFSEvWz8AdaA0uKAABg4plT"]

private def bank16 : Array String := #[
  "Bhikpqa5CXrZ/8AnKVti7cAPJAaQmprkJetn/wCczU1yEvWz/gEVgYuIgBFYF0AKZ4AVJKCEnM6wBk2onV", "E1UghL1s/4BFoGipwQl62f8Ai0DNUoIS9bP+ARaBmqMEJetn/AItAzVBCXrZvwCLQM1NghL1s/4BFoF8MALvwBhACmiAFSQHSs6wBj3ooV", "EYSOAAFZdESAAVR1VSEvWz8AdmAoelbPgDZ4BUkoISs6wBkUnkV", "BrAAACZCw6KQACZCAACMQIAAeeAqQl62fgDtQEAABNQckoISs6wBj5plU",
  "NxlwAAEZgQAA9EBUhL1s/AHbgLiooISs6wBjXJlT", "NMDB8AA7kBeEAHpgIwsISs6wBi4Lny", "2wAAHdgNwrms4AvJAFrMAU2wAys6wBiXMmx", "NYfAAO9AXhAB64DSs6wBiVmnw",
  "0AAd+Asgq2YApvgBs6wBh2Jlv", "BoECrY3gC88AWswBThAC6wBhWKmu", "NvgWwBg1nmN", "GhUFQEMCE4ADZyMKOsHWABjZLp1",
  "NqCoCGBCSl8AGo5KOsHWABi5qpU", "1IEgalbgBuLXSUlf4BuOOsHWABiWplz", "DZCQclTgBpCljXKvANIcsHWABh3JlS", "GwbAsCgoAAASlS2ADWFCl2AXtgCQpK+AU7QAqWesHAsBjUmlV",
  "GYGYGQZBINStwA2h0hSz1gYABi2pl1", "DTgOBjwa6SxsAJYunJwA3hziz1gYABiZupU", "NUFDBBrpLGwAkQok1zPgDRBT1gYABh3FpT", "a4ODoPcANMFlczAFPUANgYABhWsnS",
  "BroPcANUFsHuAGqDxB+AF8oAvgBT3ACYABg4Inx", "DUPa5nwBrgoetrPgDXBSh/AF84AvgBT5ACYABg0onw", "BrWYAX0gC1K3ADZB4Q5bWfAG9wCAUnkP", "CHxcz4A2wUPg5nwBtggAB8oe5mwBtguZgCn6AH1iEABiXsnR",
  "CoKgkDAYIgoopfABug44wwI7fq2ABlVFqV", "0kAkCIGOU/wC+8AVLYAN8GQe5SUQaz7gEUVOfwCoCAEwwI7fq2ABk3JlU", "KCg4UDBICFHuZsAaECghhgR2dS2ABlXlqV", "bcFwCAwKxhgR2dS2ABk3Kn0",
  "BOBOAIAAAFMZxhgR2Vy2ABlXLn1", "GyEh4KWwAacC9ykog1n3AI0LVvY48UJV/4CNDhhgR2Vy2ABk3JlU", "4EOCGIQAB4gvg1ylj2AFMXwa5Sx7ACkvg1yl+wAjwvg1ylj2AFGEQw/BHbS2ABlWloV", "N4UHuUvYAPMFUlpYw/BHbS2ABk5On0"]

private def bank17 : Array String := #[
  "DiU3wa5S97ACkvg1ylj2AFJIhAAHqC+DXKWPYAUYXwa5Sx7ACmL4NcpfsAImC+DXKWPYAU4YQwwqxjjABkXtoV", "Bsp4AAFEVSHuUvYAPcElpQAARUERYwwqxjjABj4On0", "04HgfHAAEXBfFrlL9gBFwYpRBrO4A+QZRwAsAgBjAComAEwqxjjABjZIoz", "Dg+A4PA+AAAbMC1aVeAWAwAtStwA2YFaVcAqKgBs0YVaxYOBkWpl1",
  "KQKgpAqAAABNHcs0YVax4YBkVplV", "GhehYAACeKVIgtrP4A/wVbNGFKqxIkBk4JlV", "BDgQ4AANyBalbgBuQLlQY08UJX/4CPg7ZowpVWDABkWpl1", "qDagAAATYVLYAN2B1Jcs1qirWDABkZJlV",
  "EqUAACs6qAAAnQkqkog1ncAeUCy5Y6jCrWDABkZplV", "SpQAAKo6rqAAAnwqWwAb8CyqSiDWdwB5wNKlmjCrWDABj3plV", "BrwPdJSYogtrP/gExBeB8cAAROBbKLgBoIDFKINZ3AHpAyjgBYRADGAFSMAOjCrWDABjZIo0", "GnA+OAAIpAgAB6wJiuQANDAXuZwBYTAC5mAKkoATCrWDABi3snT",
  "bIPjgACKwKIraz4A0UBilEGs7gD2gUojwBYVADGAFScAKrWDABiYIoy", "aiC2s+ANHAWhWswAsLgBalbgBo4CpKINZ3AHvAogtrPgDSUAbWDABh0nkR", "NAAD4gWoAGkgLYADSQFrMAVKwA2DABhWLmw", "GzCuQANLAWsdwBYbAC5mAKloATABg2KnP",
  "DhSU4eAWHQA0nJ7Guh/gHzScmnY6H+AfNJyY9rof4B8mBgcHDXQpKe8AfM5Q4BUvACo4YJ/2EABkaSp1", "NnGT2NdD/APRm+TTsdD/APRnJ0PALD4ATgOB4GuhOW4AejJp2Oh+AaWgC4YJ/2EABj5wpU", "NHAk9jXQ/ANRAWOlDwCxCAFQUJBMkQa5n8AfjJp2Oh+AaXgCYJ/2EABjYFpT", "2L2NdD8A1MBkJBroaAB5CJ/2EABi3GoS",
  "bAsCwMWDXYAB7CAAHsLVporcAPYUkoIJ6ygWBkUml1", "awxYNdBKtwA+helQ4AfQtcpewAfQqWMAH0KoAVOQAmCIJ6ygWBkUolU", "BmJoiDXM/gD+FNEPc1n8Afwpohz2s/gD+FNENg5n8AfwqoAYAUlKKcAWKQA0gBU7ACowRBPWEABkYoqV", "BqZog1zP4A8QWug+W4AeIKYoe5rP4A8QUwQ57WfwB4gpehsHM/gDxBazACxWAFSwDACiKqHuaz4A05AEwRBPWEABj0nkU",
  "a4ODXQ0ADzBTBDntZ/AHmCAABJhwRBPWEABjZOoT", "SmwAAKsM40k+DXf4ACrDKk+AABVhjST4NdfgAKsLXQSrcAPUF6VDgB6gtcpewAeoKljAB6gqgBVBAC4IYJ6ygWBkUolV", "JoiDXM/gD3BTND3NZ/AHuCmSINcz+APcFMUPc1n8Ae4KYIc9rP4A9wUvQ2DmfwB7gtZgBYxACpYAwArOoe5rPgDT8AXBDBPWEABj0nkV", "2cAACeMZ4AAJ4uDg10NAA+QUwQ57WfwB8ggAASEHBDBPWEABjZOoU",
  "DSVwcHiAB9gpehsHM/gD7Bk+DXfAASMHDBPWEABi4tnz", "2ihroaAB+gpghz2s/gD9BUVBPWEABiYuoS", "NooeIAH+Cl6Gwcz+AP8FPWEABh2mnx", "a12AAeEC1yl7AB4QLkADawFzMAVTQA2EABhWsnQ"]

private def bank18 : Array String := #[
  "aMKpYwAeMC1AA20BazAFU8AI2BOCWtj3Mmv", "BrpUnuAHlAxpMcAPKBa6FJ7gB5QL6THADygXUm4AbeAtpNwA28BmlEXtZ/AHzSeAFj8AM4AVUQA2HGa0WBOCWtl6Ip1", "DUzRKDmfwB5wKZoi9rP4A84FM0Qk5n8AecCmaHxaz+APOBRODmfAG4gKJvaz4A3EBmlEXtZ/AHopRPgCyCAGcAKqYAXGa0WBOCWtlUGp0", "NRKDmfAG5gKIvaz4A3MBRCTmfAG5gKHxaz4A3MBazACyGAFaURe1n8AfipKIvaz+APxRF7WfAGqIAma0WBOCWtk0nkT",
  "0AAPIWuwAD1gWuUvYAPWBcgAbqAwczgCyKAFzMAVVwA60WBOCWtkYMnS", "aAAHsIAAe0CpYwAe0C1AA3cBe1nAFkcALWYAqsgB0WBOCWtj3smx", "0AAPoWuwAD3gWuUvYAPeBcgAbyAtY7gCySAFzMAVWwA2BOCWtjWGnQ", "3liFagAb2AuY3gCyWAFrMAVXQA2BOCWtjWKmv",
  "DQADfQFS2ADfQFrMALJoAQADVsAROCWti2nmO", "Bv4KlDOALJ4AV0BROCWti1HmN", "GgAWUQAuCWtiUGjs", "NKYBQAVZQAiWth1Ikr",
  "bZwCiWth0Hkq", "G2thTmkJ", "G2thTFjo", "NtgykjH",
  "gwAyDADswDOAjsGAQNwQgnjBU4TLN5Rn0Hp1", "MDADwMAMBgDQwDMAYDAwD4wYD0YNQwgnjBU4TLN5Rn6Ip1", "DAwOD2DVCoFDCCeUU4TLN5RnXpnV", "DYGAOBgDQwDmBw2MYM1gzCCeUU4TLN5Rm5nkU",
  "BsGAcGAaMB2FHmYJiCeUU4TLN5RmTlkT", "BtgcH4GBwTAYCeUU4TLN5Rl4voS", "G8CDChYMeUU4TLN5RlXtoR", "04FA4JgUU4TLN5Rk3Nnw",
  "CDAGgwBowGnAaDuSUyHwQkMDnAzAoNRQwfTYU4TLN5RnzlkV", "NQYAywNYBgsYEwDBQwfTYU4TLN5RnZxpU", "NQwDODcDAwWBgwfTYU4TLN5Rm4opT", "2YDCYDAfTYU4TLN5RmYPoy",
  "IMAO5QAASksBQPA6CiRQw7TYU4TLN5Rn4LpV", "BvwHBGeAAQoeIzO5JTYfBChODhQw7TYU4TLN5RnYqp0", "CMAYjAGopbvTYU4TLN5Rn4KpV", "C7lAABIhLA08BoKFFDPTYU4TLN5RnYLpV"]

private def bank19 : Array String := #[
  "NAAAkwzBrFAAIGCYRO5JTIfBAwZgMFBFFdoABjZvo0", "DQAAJUNhFAAIKCxE7klMh8EFBsGBFFdoABi3toz", "bywQACDgwO5JTIfBBwVFdoABiXqoS", "CwHyhwABKYSwACEg2EJHckpsPghIJYFgKighhoABjaQpV",
  "GlgQjgABJGKAAQsGwidySmQ+CFglgWDighhoABi5vo1", "NOB8ocAASxhLAAIaDxCR3JKbD4IaCcHCghhoABiZwpU", "GnBCOAAEiGKAAQ8HiJ3JKZD4IeCcAhhoABh3loz", "NhAAEAgYIABAIGCDuSU2HwQCBgdySmQ+CAQJYBYBhoABhXtoS",
  "EMA0yg1AwswWBhRw1oABiaRp1", "NQwDTKDUDAwWBhRw1oABiYIpU", "pMwQjgABLGEcAAJCDFAAIHAmETuSUyHwQOBmAwMUEU1oABjZvo1", "BqswAAASIQAAJGDBAAIJAmEDuSUyHwQSBmAwUEU1oABi5PoU",
  "BthCOAAEmGEcAAJKDFAAILAsRO5JTIfBBYGwYEU1oABiYPoz", "BthSuLBAAINAsQO5JTIfBBoGwYU1oABh4voS", "DQAAg8CcCDuSUyHwQeBOCYJg1oABhYNnx", "BsQqgoWFhoABg2onw",
  "GygWgUAWLmv", "EGADAYAwwP4CgI0UA+LCw8tIBiFABjWnp1", "N+DzAOYDDmC4tIBiFABi4rpU", "aBQB7AUHYVIBiFABiYLmz",
  "bbAZwGeBiFABh4Poy", "GGAeGAYYGKByGEwGUHjFQbMBqKKH4MRYSBkzlkV", "NTALA2OYDCYEwDBRQ/BiFABj5xpU", "1YDg7BiwWBhQ/BiFABjYqpT",
  "GDAHgwBlgZ4Bwah8cWFhoxQwMRIWBkWpqV", "OA4cA4cA9DeAjAPQzDdGKGBiFABjzlkV", "aAAAniugHsGh2FGKGBiFABjYLm0", "0AACXCsBLYMWCwMKGBiFABi5Qoz",
  "BoiuHGcOGGBiFABiYNoy", "PMAyghGeQAEpmAw5guFHDxiFABjaRp1", "DfMAygkEABJGYJguFHDxiFABjYIpU", "G2wEI4AASxzgM8HDxiFABi4Poz"]

private def bank20 : Array String := #[
  "GDGAoMoE5sA8YDjBwwVsLg4ABkYnp1", "DU2AMoJBAASYQwLDDAjAwVsLg4ABj4wpU", "amwBqEoxAASoQwLDDAjAVsLg4ABjZQoz", "TmMsAAEyFPAOQQAEuEYOMYJhRbCZg4ABj6QpV",
  "CaIAACbCmwB7KMQAEhBDAsMMCMHFFsLg4ABj5wo1", "NAAATxjLAABOhTwDkEABIwRg4xgmFFsLg4ABjYNpU", "BpLyp4ByjEABJQRg4xgmFsLg4ABi4Noz", "BpMA4psBjgLg4ABh4voS",
  "GlgHgJQ4ABg3toR", "QYBgYB5kYBkYB2BhmOSAC2ABiXnkV", "BvGAfGAY4DQOAwHAcAhwC2ABiZKp0", "nAZwZwchsFBhIUaEOAEABiXuqV",
  "NCQDCQD2BWQNAEOAEABh2pnU", "GiGIbgcFOAEABhWrpT", "YBgYB8bwegw4awMWaAEABh6Sp1", "aBgGBgHxvB6DCwMWaAEABh5Hp0",
  "Ck3B3BlgDBYUMKSAGgBhiWpnV", "oicGcH2AMDGKSACgWBiWpnV", "GAwYDzRgNGAzg7Aw1VSQAEABh3HkV", "N4+M8DJQAAE6HwcM4JgmCQAEABhZtpU",
  "DSMjSD5RCjULCwEABg3NpT", "1INIMAAPLAdgULCEABg3Lmy", "mDAewFB0QGwIewMCCDVgABiYKqV", "BpIGogHUAh1BMEwCDVgABh3toU",
  "bDAegoZHIQACWKSO5JTCHwSxsLDVgABhYtpT", "IMAwwMoCgyOQgAEiFJHckphD4JENhYOClgABh6NpV", "2DAMMDKAoOQgAEmFJHckphD4JMNhYOClgABh2qpU", "BqOAYwZjBGClgABhYPoz",
  "DDAOiAACcrBjhsLgawMGGSFgABiYNqV", "Brh4uB5MEwGSFgABh3toU", "4wD4wDBgOcDHAxg0HckphD4JGCYJqCLFgABiTlkV", "IKAOCgDAAAKIyCAAkoMhAAJKCiR3JKYY+CSgyO5JTCHwSUGlPNFgABiWrpV"]

private def bank21 : Array String := #[
  "IMA4MAwAACmKhqshAAJOCkjuSUwh8EnBsLBSzRlgABi4NpV", "DSUAABOhRwDAAATMEYMxgjCzRlgABiZvo0", "N5UoDUUwTMJjRlgABh5Poz", "3RdgQdySmEPgloNhRlgABhYLmy",
  "KBigaaAcI4AASmwsLiwzSkgABi3oo1", "DXzhwABJF8ocAASRJgD4A8A8AzSkgABiXsoU", "GgDBoA1QOEcAAJYwiYAAUkwMJiwzQmgABi3oo1", "GvA8BwYAAEiFUoDAoFAzQmgABiXuoU",
  "CgYoHCJgABSYRwAAkwjBCKDuSUxofBSRgjCwyw+AABi4Po1", "DSgyg1QAAJUIwIO5JTAh8FERgjAyw+AABiYvoU", "KSAAAUxAAAlwgAAFGEYEHckpgQ+CmIwRhppdeAABi5PoV", "GqwiYAAUIYRwAAkIMImAAFKEwhFB3JKY0PgoQmExpdeAABiZvo0",
  "BKcI+AAFJhEwAApIAABTGETAACjDCOAAEjBhEwAApwmEIoO5JTGh8FGEwrDNeAABiXlo1", "2U8AACiKpLSgAASUERTAwmDNeAABh3ooU", "2EcAAJOCAABJwQAAJTAgAB/oDsCDuSUwh8EpgbCteAABhZLmz", "2EcAAJSDItQoAAf+A+HFeAABg1omy",
  "DYwHoAB4EAogtYFwXAAYMnx", "NmB6AAeDANwaGgAWKnw", "GhQL0GgAVqmP", "BLANYFgmB4M4MYONTGuo/rAPmywgmiOVraWBmaOn1",
  "NTgNwcLCQ1DMCOwgmiOVraWBl3Fn0", "Gpp3AAAH4uFhQgmiOVraWBlWrmT", "G5gDBmBYWCwYmiOVraWBk4ooS", "bsBhsHHGiOVraWBkUGoR",
  "DZgmDYBgOVraWBjVHkQ", "axlraWBiWpnP", "BdQB3UAd4HDBC4G4ZIqh0aixyWBm5Rp1", "GtbABtbABk2AGMHYDATAaYHWGopIqh0aixyWBm6Sp1",
  "aTYAZNgBkwHDDGYGpIqh0aixyWBmZxpU", "aTwBk8AZYBGZIqh0aixyWBl4lpT", "DSwCwIwAB7Cqh0aixyWBlWqoy", "CeA4OAO3AM8B8AAfQvY3gAPoZgcUksOjXyxyWBm3Jn1"]

private def bank22 : Array String := #[
  "BgMWAwOAMnANwsHDTBYNMDcUk04BQBjYOn1", "3jAPjAMYMYPPDDu7GDUk04BQBi5Rp0", "0jAMjAMw84TxMk04BQBiYtpT", "BphmH4MsYAA9QbCw04BQBh2noy",
  "G/B8AAAe4OwU4BQBhWLmx", "Y7CwmBwxgTysMc2gABi6Rp1", "NY7CwmBwxgysMc2gABi4op0", "3MDMAYKgMc2gABiWIoz",
  "sOw3golAAH+DGTG4wAJzQcBwLIy2gABi6NpV", "2w3goixvAAeECAAAmjQcBwLIy2gABi3so0", "Bj0NBsCiJqjgDxgaMaiau4A8YGwISwavGgABi5xqV", "BYNWA8wMwBgjNjcYAEyGaAACZCAAAUR2xIy2gABi6Ip1",
  "DXDXA9g2AwjNjcYAE2GaAACbDrIy2gABiUGp0", "DYyY3GABOhpZgmBjRgARMEAAETBGAy2gABh1HkT", "DVDUMAAPWBY1gAPyB2BjRgARUGwq2gABhWLmy", "G0dGxrAAe0CAAH7A7A4thWgABg2rmR",
  "GgAB7wLGsAB7wIwMYAXpnQ", "GxCmGIAWJnP", "LzADvMANjANM4Gg2gyLYvxhgXhWwDhhlXJqV", "bYwB2MAYMBnAcBgg7klND4Ho3hhgXhWwDhhk2JnU",
  "aDAWEWAYMAsEwBgZgXhWwDhhkZIoz", "DQwOI4DDAcLAXhWwDhhj0ooy", "G/AOBlgFgXhWwDhhjTlkR", "CFgDhYAyYDmDMuAg4MzQXhUQSWBk6PoV",
  "2FgDhYAyYDmDMuAgzQXhUQSWBk3loU", "1BgDIYA2MwGBB3JKaHwPEFjQdySmIfBHHQXhUQSWBkZJnT", "HgAMAYDAHsGwRkg7klNkPgnIwIO5JTQ+B5gsaDuSUxD4IkOjtBeFbAWBk5JnV", "GnBcBwRkg7klNkPgmjsAAACaNhTtBeFbAWBkWrmU",
  "0DAOwY7DUYAAA9wQAARodBeFbAWBj4nkT", "0GA/DwMEHckpofA+Qc0HckpiHwR4ReFbAWBjWJnS", "G8Z8GAAAfYIi+FbAWBi2HkR", "GoO9JTQ+B+gvAgD9BFbAWBiWqnw"]

private def bank23 : Array String := #[
  "u5KY1x0esBCYwOMDY0wAISpx0RYB7oCAAHugOwWFhSljgBgBhi2rmV", "NTATADAkpx0YsBBGSmNcdHrAQRUyTjo6wD3wE7kSSU0fgeECp0kRYB4QNjgBgBhiZupU", "NWBYBgkpx0YsBDGSmNcdHrAQxUyTjo6wD4QE7kSSU0fgeMCp0kRYB4wLgBgBhh3GpT", "GpgJgKY1x0dYB8YCpx0RYB8YDMBgBhhUonS",
  "KwM4CDADIMAPg4FgsJCAASkTwQGgBhi3IpV", "BqkBcFwMaYAEKEAAPnAbCwrwQGgBhiWrmU", "GmBYBYCDuSU0PgesCAABLFgQGgBhh2pnT", "LALABgAYCwOCQgAEiFRSfAABhi2opV",
  "4DgDADA4UNsJCAASYVPPAABhiWIpV", "GmBYBYAAACeLGgwAJ4jAg7klND4HxAgAASoWPPAABhh5pnU", "GsHAcBKYIO5JTQ+B8wIAAEuHPAABhhWJnT", "G/B8AilgFgRhgzlkS",
  "BgGowBqMAYYHRKAAIWC4KFhYWCgAhQBiZtpV", "TAcHYWGgAB+QIAAEkdaOABQBiWHkV", "DSoD0EYDRgPhgwQdySmh8D9gUHckphD4JY6OABQBh0onU", "BuhocUSgACAQPFhYOABQBhWnpT",
  "b4eAAAQGB4Y1gAP9AdgpQBg2Lmy", "CaoGGBhgYAAQKBQxp3JKYc+CUsawAH/gOwMaGABKbChPLAOABiWLm1", "GptBhgYYGxpgAQOBQdySmEPgkiAAHgQDsAAAEkbCvLAOABh2rmU", "MDDYNgQxp3JKYc+CWKDuSUwh8EsRgQdySmh8DxQEAAApKDuSUwh8EhBl4YAABh5pnV",
  "2YLCwVY0MACRCAABIhGAAAPHAQAAJGD4YAABhZHkU", "1jw8EMadySmHPgkwoO5JTCHwSYTBB3JKaHwPJAUHckphD4JKCYAABg0onT", "N44Y0MACVDSmAAAeWAuKAXHkS", "DQAAhECxpgAQiBY9gAPFgFB3pKaHwPNAXgQB5oCAYKnx",
  "NmFY9gAPGgFB3pKaHwPPAXgQB54CAWKnw", "ag7klND4HogLGsAB48AjwKMCIKAUnlP", "TAGeBMB4HgybAAeRAM0B1Ap7jDsJ2V0lABm5Kp1", "Dgzgw4D04PgzhQzDDsJ2V0lABm5Qp1",
  "Fg9WDsNYNWcDuwPA2FHDDsJ2V0lABmaSp1", "DbDsNsDuCwWDGHDDsJ2V0lABl5wpU", "3j49DhwTDDsJ2V0lABlYNpT", "DgDgDQGNAbhMCnHRFgHmwCLjDDstlc4lABm3HkV"]

private def bank24 : Array String := #[
  "M81wNw1wPiwZRgAPOgHZGWAOABiVHqV", "BrhuG8GwPAxrAAefAIwGWAOABh0nlU", "GhoRB8EQUWBhiGOAWABh6HkV", "G6GhEHwRBRYGGGOAWABhzlkU",
  "HWAfWAYXAGMAAABSWNYAD0oBmBRhgWABhi0nlV", "aLACwDYBwVASlgFgRhgWABhiTlkU", "QwDQwDCwDSwD2Awz2DhRhgGAWBi0GqV", "EsA0sA89gmAAAApQ9gTAMGgAAFEVGGB4ABiaHkV",
  "BqcBpwGn4WHL8FgYamGB4ABh1HkU", "HPAHzwBugDAAAAUoWNYAD14BmAQzwPABhi0nlV", "CoBYAWAfEUAAVk4NAAAKGCWAWBCGeAABhiTlkV", "mB4HgRA2BEDhB3JKYEPgoIIwCGOAAWBiVHkV",
  "CYHgeDYAAACjg8Pig7klMWHwUIdVEMECAABiYnkV", "WEhIb4AAAFJBIsDBXUQwwAABh3nkV", "Br4lAAFKEAABMIGlGBxbFqAwwAABhWJnU", "BrwbwYwsEAA9oHwuA4JgmAwAABg5MoT",
  "2Q5DggAHvAiGgoWFgAXMoS", "aAAHxAsawAHvwDsDhYUAXrmx", "aAAHzA7AoWEAXLmQ", "BtQrGsAB8MA+BHEAVlmv",
  "2wDBgNEwPMDQoMjtIOhJLBBkY2E3eABmZxqV", "NxgNQyMMDySA0g6QNKLBBkY2E3eABl4sp0", "DQYDkgOKAAfsDGAAPxpA4nckpofA/GwsBBkY2E3eABlXsoz", "aGQwB9B8HQMawAHkIAAeQmGI4lox0NhNxgWBm0lnV",
  "NI/g/gyoCYJglox0NhNxgWBmXso0", "aeAeAhjTuSU3PgfQjBox0NhNxgWBl1HkT", "IwGOAuBrgYUA8EwTAIlox0NhN1gBhm3so1", "EGAZ4FgeALAaGNO5JTc+B4goO5JTQ+B4gjAAAAmjoiWjHQ2E3eABmZnkV",
  "NhgNIPBIGNYADzBAADzBMEHckpgh8E8RwOWjHQ2E3eABl0mnU", "BqQcJAOBoY07klNz4HqCg7klND4HqCYEujHQ2E3eABlTlkT", "EeUBkZhyGR23gGxMHmjnhHQ2E3eABmZvqV", "NkOQ5ghOgABMwZoAAJo3BZDnhHQ2E3eABl3qp0"]

private def bank25 : Array String := #[
  "GA8UAwwOEqAAE1BOCTWAA88BkxvAAfYOSY07klNz4H2DYWEhgLg4ABi2qpV", "aAAAmQqxgAD9BQdySmBD4KIxO5JTQ+B+gzBMBgLg4ABiYMo0", "QkoAAUkAAApIAACbCAAAUxigAHpgMYAA/wUHckpgQ+CmMTuSU0Pgf4NhYKDg4ABh6Mo1", "NhJQAAoiqAAAnQksUAA9UBjAAHhAxO5JTQ+B4QNhYKDg4ABh2Io0",
  "GwlQAAnoPLor0AA9cBfAAHjAvO5JTQ+B4wLg4ABhWKnz", "C7GDZgPpAMOA7CRAPDKDB4ABiYpp1", "BouAewTAeBoY07klNz4HnAoO5JTQ+B5wI4HxqDB4ABh5HkU", "DQGAAAUnwhJQAApNgkGhjTuSU3PgekCg7klND4HpAmBQZHIB4ABhaHkV",
  "Bo0Bq+FgkGhjTuSU3PgesCg7klND4HrAmBQZHIB4ABhYHkU", "DAwwPGA1g5QOTWAA+EBjB8mN9gATYZMbwAHtAyY07klNz4HtA2FgpIe94ABi2opV", "ISKAAFZAAAKI6x7AAe8C+AAPeBUHnckpofA94GYFJDx4ABiXMn1", "DePj1igAHygL4qAAJ8MYAA+IHiJ3JKaHwPiBmCYJDx4ABh5so0",
  "NIyOKAAfOAvioAAmIMYAA+YEiJ3JKaHwPmBsLDx4ABhXsoz", "sBGRzCAATmkDmdySmCHwTlZAMyA7PKHgABiYPp1", "DYNzzjJ8Jsb/AAmiHAcZPhNjTuSU38+CaOOAccByCKHgABiYNp1", "DYwfJjfYAE8YwfJjfYAE3BkxvAAfkDGD5IY07klN/PgnjJjTuSU3PgfkDMEwCKHgABh4tpU",
  "2MnwY32ABMhjJ8GN9gATkGDG8AB+wMZPghjTuSU38+CZDBjTuSU3PgfsDMEwKHgABhXtoT", "yMnwY32ABNhjJ8GN9gATsGDG8AB/QMZPghjTuSU38+CbDBjTuSU3Pgf0DMEwKDIHgABiXtoV", "NAAATREIwfJjfYAE6GTWAA/MBjB8mN9gAT0GTG8AB/wMYPkhjTuSU38+CdDJjTuSU3Pgf8DMEwDIHgABh5tpU", "cUgAAKTnSAABPHN8aLAAJ8Jwb40O5JTLD4J8O4GZYHgABh4lqV",
  "1UAABMhfFQABMQXxUAATCBjAAHhgL4oO5JTLD4JiDE7klND4HhgMwTBYHgABhXso0", "DWWMHyY32ABMwZNYAD+QGMHyY32ABMYGTG8AB4oDGD5IY07klN/PgmYMmNO5JTc+B4oDYWHgABg4NpT", "wRnCco+AAJzm+M1gAE1BHA3xmdySmWHwTUHOA5wMQxT3gABi5Rp1", "NAAATRfFQABNwYoAB/oC+KgACZwMYAA8kBfFB3JKZYfBNwYnckpofA8kBmCYBJD3gABiZso1",
  "BoAACeIAACcggAAJpAvgADywFB3JKYIfBOQXnckpofA8sBmCYJD3gABh4Mn0", "DSV8VAAE7BigAHgQC+KgACawMYAA80BfFB3JKZYfBOwYnckpofA80BsLD3gABhZMoz", "BAhCVAACcgAAJyAAAnoIAACbQL4AA88BQdySmCHwT0F53JKaHwPPAZgmCQwwAABh4sn1", "a+KgACaIAACaMZPgxvsACfgwawAHhQDGT4Mb7AAm8DBjeAA9EBjJ8EMadySm/nwT8GDGnckpufA9EBmCYJHAAABhZtoV",
  "BsHyj4AAnjCVAACeMYPkxvsACYQMmsAB4cAxg+TG+wAJxAyY3gAPTAYwfJDGnckpv58EwgZMadySm58D0wGwsHAAABg4NpU", "18VAAEyEljJ8GN9gATGBg1gAPEgGMnwY32ABOYGDG8AB6oDGT4IY07klN/PgmMDBjTuSU3PgeqA2FgAZNoT", "BCVAACbCAAAnIAACbCAAAmUC9AAPFgEAABOoF8AAeuAoO5JTBD4JlAvO5JTQ+B64DYWHgeAABhZsn1", "bB8o+AAJ0L4qAAJ0IAACaL4qAAJnAxQADxoBfFQABO4GMAAeyAvig7klMsPgmcDE7klND4HsgNgoeAABhWFo0"]

private def bank26 : Array String := #[
  "GwlQAAnw68qQr0AA8eAchXwAB7YC87klND4HtgNhYGa0K2P7eSBl2Inz", "axrAAe6AgAB5EAsawAHj4A7AhjTuSU3Pge6A2Fa0K2P7eSBlYLmy", "0AAPfAQAA8mAQAA8hAHYEHckpofA98BsK0K2P7eSBk3rmR", "BrGsAB8ICAAHlQCxrAAeRgD4IY07klNz4HwgPEK2P7eSBkVlmw",
  "NjBS4FJQF8OKP7eSBi1omP", "2YJgreSBh1Gku", "CMBowHOBzgbBwZhjxAB0ynhPDCAWBj2pn1", "G4YB4YBnBzAYDA4QAcixeE8UAWBi5nnU",
  "NxgPGA7BgwcIAOxyE8UAWBiXnnT", "DRgMNwMBgRBw4A4h8UAWBh4ooS", "NMGOhgwRBw4A5hUAWBhWIoR", "aUBghwoA6hOgGAdQ2Bg1HkQ",
  "CwLBR2NfJHrAQksCwmA8kIMBCZHQLAO4XU8NIIABhj6IpV", "DSwLBSGNe71AIIlgWEwIcggEEXCADhB08NIIABhjZnnV", "04OFHY18kesBDE4OLA8kIMBDGR0CwDjB8NIIABhi5opU", "04OFIY17vUAgQnBwhyCAQIXCADlBNIIABhiVnnT",
  "Bqjsa+KPWAgwnghBgIMKmNfaAEGEsAsCAACDDIIABhhzlkS", "BQYAfBgBjAYZhjAcCJOHAHSCOiyGk0OABkaIpV", "DdgDAXAdMYAdYOiyGk0OABj3Lp1", "hgDQYAzBjY9MFB0xgB2g6eGk0OABjaOp1",
  "BpDAGgwBmDGxmCgiThwB3g+Gk0OABi1opU", "EwGCkMa93qAQUGYDAYEOQQCCguEAHBAgAAFJQ4QQCTDLw0igABi5nnV", "DZgMFMa+0AIOCrMBgMAAAQcFDhQBwwIAAEqHw0igABiZHkU", "bYMKQxr3eoBCQbBgwQ5BAISC4QAcUChwggEuE0igABh0HnT",
  "DbBhTGvtACFg2DBgAAELBQ4UAccCIsigABhXHkS", "GqQxr3eoBDQVMa+0AIaC8QAckDUCgABg2pnx", "BqHIIBDwfFAAHLA1AAWJlQ", "Fg5gsw5vSUwfA5oEQclkYOt8ABlWKp1",
  "uA3DTAsNtjm9JTB8DngVElkYOt8ABk1Jp1", "DSwOGAuTxgB0QMlkYOt8ABkXspU", "DQMXANMAjsDAQzCGA5US8ph+B0wKny8YOt8ABk5HqV", "DUwCwAwNMAAAAojMEsByeMAOqBUS8YOt8ABkaPpV"]

private def bank27 : Array String := #[
  "DVgOAYNYNbCcDk8YAdcDIw08ABiZvpU", "BqYBwMYAA7IEw08ABh2JlT", "04Bgc8YAdsCAAEBBkPcOAO2B08ABhUmny", "cwHzAZwcGHFhw4QAd0CpJ71GGABhkYHnV",
  "uAuB8G5gPOgWAd8CWAWBHQDAO+BUk9IGABhjTlkV", "QwBkMAcwGBgMBghwoA4EBUkMFPOABjXHkV", "IwDIwDsGN4YMGEOFAHBgKqkhgo4ABi4nkV", "bCwB5gDBLAbGBgGTAb5yFgHCgMhgo4ABiZvpU",
  "NhwD2AwnA8wYDfJSSmH4HDgJgo4ABh3npT", "DGAMxgDTgMMDzhgwQ4UAcSAxhgIWABiaHkV", "DTGAMxgDTgMMDzhgwQ4UAcWAxhgIWABiTmkU", "GEwTBcGYDAcCHCgDjQGxhgoOABi3HkV",
  "GLCwqD3hgwKBDhQBx4DYwz2gABizlkV", "YTBMGqFgAAAUxcIAORAVaLGGGgABiYHnV", "DdgAAAToSVjAAHJgNQGGGgABh2JlU", "BuwTA4AABBYEYOUWA3iADlQEAACVgmGgABhZJnz",
  "3wsKAAAg0CYDgbxABy4DougABg1Jny", "NUIQABB4E4HQGAHMgOgABg3NoR", "mAZYGMBh2BgMAbAG+kxYBzYDp7xXgABi6Pp1", "0WAzgzBj4YMHzUkph+BzoD7xXgABiXnp0",
  "BoeAYAAQqBDwDeIAOfAVDxXgABh4Jnz", "IMAMgwAwAARIeHHoigwESFD3HUkpmPwRIbDhwgA6EBMYoOGABhjYnnV", "BtmAdmAcToIMBFhQ4ggEWF50CwDowEsBz0HUkpmPwRYY6AYB0YCYoOGABhizlkU", "QMAcDAGRgGAACNCxmh7jqSUzH4I0Jgw4QAdKAocCCAUkxig44ABi0HnV",
  "NgYA4GAMjANDiCAR4WM3PQdSSmY/BHhMGEOFAHTgKpig44ABiXHkU", "WAxYDIzBMMFwOj0lMHwOpAXGKHgABiYKqV", "DSMjAAAToVVwNcDAAHVgNQGKHgABh2JlU", "DWLgzluCJAAIqCYMKHgABhZQoz",
  "3NBNCJAAIuCxngABg4Koy", "NkWEAAQHAUOIIBGQTgfBSSmH4HYgPgABg3toR", "F4F4AYGGBgADswHRbGA8ABi2JlV", "fB8CwLBzgABFHZgWDm8YAdqA6CGA8ABiaPp1"]

private def bank28 : Array String := #[
  "GhAEDg4c4AARxsHDm8YAduAiGA8ABh3sp0", "BrwPAAACJC54wA7kBAACB4DIe4cAdyAmA8ABhUmnz", "C7yoMqAoDgODR5WA4ABi5wqV", "DYNgWAYJwAAjQ6MBwPpMWAd6A6CWA4ABiaPp1",
  "b4eDgYTgABHhMFB81JKYfgd+AiWA4ABh3rp0", "a4OAAAIiCoKDxABwEA2A4ABhVJnz", "CoB6DFIAARWBsKDAwdQYAcDAJgggh4ABi4uqV", "BswdB0AAAItA2BgMDhABwUAlA87hYBwUAiGB4ABh3nnU",
  "1wcAAARcEAAIOgIwavEAHBwDymB4ABhXJnz", "PDwmgACMgzEAATmcAAIyDME0OGCATmYQACcqWowAABiXpp1", "wdB0BQaUEwgAE0XzUkph+BwsAqPIwAABiXrp1", "DgODwMKQAAjoM6YAACszpgAAKomFAgAE8X0Ukph+Bw0AqLYwAABiZvqV",
  "eHg4GE4AAR8HVdTCYQACZC+aklMPwOHgFQQwAABh6Pp1", "Brg4AAAiECAAAmwgABCcBGAAABMQUOCCATYXiADiIBAAATkEQwAABhZpn0", "BtFAAAIjA0oAAQpATAxXiADiYBsUwAABg0onz", "BoAAIlAgAAj0DCAAIVgKHEEAj0CcEwTAAYtoS",
  "GnC/CwgACFoCoWFgAWooR", "G3gtQVBYUAWLmw", "BKM6DwDjYBhGdB4BxsAvnQWAcbAJYBYFOgMA42AbG04EvhaQBk5lqV", "QGAHbhgwGRuGBgGxvg2cCEzFlABlZoqV",
  "NtiOA0GAOOA9gdMYAcfAI2cCEzFlABk3Np0", "BeRQGhgGAAAUlD5tcdSSm9+CBDFAfhYWFnAhMxIlABk6Np1", "KIgwG6IwA5GATADAMYJgcIAORgHagEWcCEzFlABk2nnV", "NvJQNDAPVD5tcdSSm9+CFDKB+FhYWcCEzFlABkWop0",
  "BocBsB8AAAEOHYLCcCEzFlABj3Lmz", "sCwOkMAOUgGMCMCRJw4A5SAVLKEEoFABj4mpV", "aBmgbHWBYUMbxABysAvSqUInhgCsqWFQIT8FABk5Jn1", "DQ0NGDYsBg5RGAHLQCqpZwIT8FABkYvpV",
  "DQ4DYD4AAABMhAACDg7AhwQQCZDYVZwIT8FABj5rm0", "aKB4IgMoAAQkHw4pwIT8FABjVomz", "NdEYAczAJYCIuHAHMwCIT8FABi4Goy", "gYA7cODAMMDuwYpND2NcdSSm/fglPg2UMEzFlABlZoqV"]

private def bank29 : Array String := #[
  "DbLAxwDu9gdMYAc3AIiGgEABiXNp0", "LODFAOwAACkofNrjqSU3vwQCBvwsLAQ0EuABiaNp1", "BRFBgDmAwTGBjcIAOdgHagECGgEABiWnnV", "Ns4MoDvVD5tcdSSm9+CBQN+FhYCGgEABh2op0",
  "DTg8FAAAIHA7BYWgEABhXLmz", "CgnxMFhMAwEaCAhoABh6RpV", "aoJ8TBYTAMCCAhoABh4mpU", "3w1AACDQOwIcEEAnjYQhoABhXrmz",
  "BWBWBKAACSgukMAOjgEsCRJw4A6OAVBH+AABiYmpV", "yDICYCgmAjA3FNGeAABiYwpV", "aGhthnFgYKooIeAABh4vpV", "NODwAAATIQAAE+EAAIVA7AhwQQCfDYUIeAABhZrm0",
  "NUBBlEUAAIXA+HFeAABg1omz", "GmHBgKA+ERYB1EA+AABg4Poy", "2AGBOAACUrBmDhzAsHN4wA6mAdJCw8ABiaPp1", "BrwDBOAACSLhsUdhN4wA6qAZCw8ABh3op0",
  "NGAAACWLnjADq4BLAkPcOAOrgGw8ABhUmnz", "C2GVgAwMA7AwMGVgA1g2FBcF0K4ABj5GqV", "DbxlwAwYD4YYZcANw88UkF0K4ABjaSp1", "NBgMKwA2ORAAEqEKwAywDBjw0K4ABiZxpU",
  "NDAwuAPORAAEuE4GM0K4ABh4opT", "BhlgDAYewDAsG+kxYB2EA6SBg4ABiaPp1", "NYzgMGPwMHzUkph+B2MAyBg4ABh3np0", "GnALgHqLgG8QAdlAJg4ABhVJnz",
  "XAAABJwZ8A1DmCfAN4gA7OAdL0WAABiZpn1", "MZwTgAAlIJgxsfhpg4b6TFgHaQDpIWAABh6Pp1", "3NQnAABKwWM8xBijfNSSmH4HawDIWAABhXpp0", "NUAAAJaCNAZgSjQG8QAdtALi2AABg2pnz",
  "C7FwDjCiHsa46klN/fgnNhOUYKohjXHekpv+/BVHgBOB1BgB28AjpwAEABiXNqV", "BGmAACaNIAAJBA7agHSAACXwMwLpwAEABiYNqV", "C7GgPeFUPo1x1JKb34INgOgoWFhpwAEABh2oqV", "Bo0BjQGAAAmQqAAAQdAdgsJwAEABhXLm0"]

private def bank30 : Array String := #[
  "CNMAAE2GMKKY1/tACbDcFwUBAAKTSAACQoDMC6MUJdoABj4NqV", "Luj0jQVRr7QAhCA6FAQACiNhYaMUJdoABjWqqV", "No6MAABPh1AACEYDsCHAggFMbCMUJdoABi3rm0", "XIAAASaBZoAwAACkmChs0AbxAB30A56MfRKgABjZpn1",
  "DQAAEzBVZQAAhOA7AhwIIBRhsKMfRKgABi5Lm0", "BKeAABSQAACkgAAJqCAAAUxAAAKUIAAQpAfBDgQQClDxRihKgABiaLm1", "Bsp4AAFEVQAAE3BJeUAAIVgPhxRihKgABiVom0", "GgAASqBjAkWMAMAAACSYDihKgABh5Qoz",
  "bcLMEwDAqCpKgABhYNoy", "BowDAUEHpKYPgcEgDKgABhWKoR", "CzAGswBhwHYKGwYOEAHBYA5KOHAAWBiWnnV", "GgMAZhjA+BuBgMCJOHAHBoAuHAAWBh5opU",
  "0DANjMKGDBEnDgDg8AXAAWBhWopT", "GsZQUGCHCgDhEAToBgHCIA2Bg1HkS", "FGRx4BpgfEeAfgYRmioAABiaRp1", "BtGRx4BpgfHgYRmioAABiYop0",
  "aeBweBGBKERYBwuAOioAABh5Qoz", "BxzQAATmYAwHCYBwKSmIMBIhcMCoAABiaSp1", "NmgAAmjYDBRYFBKaklMPwOGwBMCoAABh5Rp0", "N1KCgoESEEAlQioAABhVJpT",
  "GeRgNgZhxxgBgWFJTEGAlwuKa4AABiaSp1", "BqaTA8GxMAwcEKa4AABh5Kp0", "BEEQBAsAQPEAHEYAqGJNAABiYJn1", "ODgTAEwCHxOpJTMfgjoOngKGNSAABiYMo1",
  "FHRgAAFMdAjdAYFZQw4AABh4Po1", "GkowMSgABEIEAABOhGBEhBAJSDOQMA4pAEw4AABhZqpU", "GmGSgABEYHlMESEEAlYMnpKYPgcVgC4AABg4qpT", "BqHCCAS0EYNFAAHFoA1AAWJlS",
  "DGxlgZg8HSeAAEp8DAYH0mLAOLwB0EMPGAWBjaPp1", "BueZwbEhiDBg+aklMPwOMQBEMPGAWBi3sp0", "DTgzgwAAJYiAwMPEAHGYAueMAOMwBMPGAWBiXJnz", "cE1Ma/aAEWgaOjKAAAIHQDsBQWEYIYCCAWBjXrm1"]

private def bank31 : Array String := #[
  "BMBwZwYAAEmEAABNHRgYeIAONwBjNALAWBiZpn1", "2wUNQ3gAAATxYMHCADjkActALAWBh2nnU", "GqGoYAAEuElMMeIAOOwBrAWBhWpnz", "cwHzAdwfBwcWB5oCDATmZ0CwDj0AZASABhh6Ip1",
  "DeYD5gPg4OLBDgggE0XCADj8AZASABhh4HnU", "G3B3B8POgWAcggCWAWBayABhhTlkT", "BhgHhgGhgGYMbGYKCJuHAHIYAiJAKOABiVop1", "BDANDAMsDMNmAwGAAABNhQ4UAcigCAAAmiIkBoABh5nkV",
  "DUYDRgM4NiwYMEOCCAToXCADkcAUOCCATxkBoABhUHnU", "DUYDRgM4NiwYMOVDhQBySAJLoABg3HkT", "sHxtMAYYHIgACXgtMAYwXCB2AABh6QpV", "GrB8bTAGGByIAAkEC0wBjBCB2AABh4GpU",
  "BusoEoFhR2AABhYrmz", "NcAaYH4cebXAG4ZhKKeAABh6Sp1", "a1wBpgfhx5tcAZhKKeAABh5Hp0", "Gi4B+AuAYYEhKeAABhYwpT",
  "TAAAAnM6AZQKEiAAJLAzoBjBSGoeAABiYGpV", "TgAATR2MAwmCAAmwxgBgHAxJIeAABh6Rp1", "bOAABPGYGJggAJ0MwDAoZIeAABhYvp0", "aSjByjAcD4RFgHLoA+AABg4Poz",
  "wYjLAABOWqANoNiRAAEpgWqAMYKQ1AAABh4GpV", "bGeAACaIwVBzBAATkEYDgfGYsA5hAE1AAABhYvp0", "cFQVAAAAnYMoAAAQlgGUCwrQxAAABh5rm1", "EZMAAFEQAACiMZ4AAJkIwbMEABPQRgOB9JiwDmUAdFAAABhaPp1",
  "bGTAABTHWM8AAE2EwmCAAn4JgoPmpJTD8DmcAVAAABg3tp0", "bGWAACdDSqAQqg8QAc0gCAVJnz", "DgM4MAACXwLaAc1Ma9tACXwJgAAAnLaAbxABzWAObqYA4ABiaJn1", "NDgM4MAACQIC2gHNTGvbQAkCAmAAACaLaAbxABzaALqYA4ABiUmn0",
  "sPjQMAoOgEABSQwJgRiTTAH8ABi5qqV", "YA+YDipjX7QAjSAlAAAELIB2AoLCk2wIK4ABjXrm1", "EhwEHgD0YAeAN4gA5zAFWTbDg4ABi4pn1", "CjPQAAJEgISAZgAAAnQhIBvEAHOoA6yaYA4ABiWpn1"]

private def bank32 : Array String := #[
  "0YGWYgACfCMCJhBAJ9AxmDAOdwB2QqnhaQBj4qp0", "BIDQM0DAAAkaAueMAOeQBpNTGv7QAkaAyHuHAHPIAiFkKopJaQBk0mn1", "BwFgZYGAABI8BpNTGv7QAkeAjAAAAmYLxABz2AOiFkKoqRaQBk3Jn1", "CgcGcGAABJEB2k1Ma/tACSICYAAAJqC8QAc+gCqIWQqnhaQBkUon1",
  "CMmAAChCAAAUIRg2cAAI7gMxAAE3BGBEwggExQGkwYBz+ALiQqnhaQBj6Kp1", "bGTAABRhZTCcAAI8gMxAAE5BMETCCATHAZvSUwfA6BAGQqnhaQBjWqp0", "DQAAR7AbFQ4IIBMkBGAkFAAHQYA1AqnhaQBi2JlT", "GsgswQIACG0AgAAj6AzAMFwXAqnhaQBi4soS",
  "BthAgAIbwD+C2BhoaHhaQBh3soR", "aYcQL0BhoJaQBhVqmQ", "EGAGBgGHAaWNi+2AITmpjY2gBCUPY2J1JKb34IS6IwA6LAFRIzQ8ABi3No1", "EMAYMBigaWNi+2AII6mpjY2gBBFD2NidSSm9+CCNhYKJCA8ABiWoo1",
  "BrwGGmT4YAhiYcnjADo8AZCA8ABh4PpU", "BvgYYAAQITDAAHSIAiA8ABhYJlT", "BgWDAAATkMAoDoDDAmCb4SUkpsfggwuKoA8ABiZwpV", "14JwAAJomGljZvtgCFCmb4YAhQqZN9oAQoTDm8YAdKgDooA8ABh6Pp1",
  "2QnAAAnixpY2b7YAhwpm+GAIcKmTfaAEOFjm8YAdLgCoA8ABhZPp0", "GkqWNi+2AICC54wA6ZAFTGvtACAgqfCAEBBkPcOAOmQB8ABg0mnz", "BSBSAh9DqSU2PwQMGMCMDfK4A4ABi5sqV", "BDAdYHUG1AUAwMaK4A4ABiZvqV",
  "C4DWAYGNUyb7QAg4IwFYBvpMWAdPgDpoA4ABh6Pp1", "BpoG4GGKZN9oAQkEwLgN81JKYfgdQgDoA4ABhXsp0", "04C4DUxr7QAhYIwFwG8QAdRgC4ABg1Jnz", "YGRmGMoYAENBoIAAnJgHAdHpKYPgdSgDYwQAABh4KqV",
  "NcA4DAACHghwGAAOpwBTBUMAQ8EwQAABhYJlU", "CkIsa5gAUmk4RY3zAApIwKY2NoAQCBGBD2NidSSm9+CAQMXpKYPgdUgCp4KAABh2qo1", "NgAAATISwMAAIDAwYBgADqsAUwVDAEBgVPOaAABiYJlV", "HgeDWFVMbG0AIFAoexsTqSU3vwQKBdEYAdWgCo4aAABh3No1",
  "JCQzdVMbG0AIHAocBBAKyh7GxOpJTe/BA4GwsFFAAABhZNo1", "DWU4C4DUxr7QAgkCp8IAQSBGAAABPhLgN4gA6xAEAABOQVAAABg5pn0", "GqBoGpjX2gBBYFT4QAgsCYCKaBvEAHWYA2KAZJnz", "BpgqEIAQaBMEPgdSSmx+CDQMHpKYPgdagCAWKoS"]

private def bank33 : Array String := #[
  "hE72NohSSm/fglJ3zQpJTGPwSk75IUkpjH4JTCLnsag6klN+/BKXPQdSSmMfglLzoFgHW4AuexqDqSU3vwQeBc9B1JKbH4IPAx0AwDrcAXFUUPAQBhjzlkV", "BTgGDgHCKmNf2gBJFTyEAJIsKY19oAQiBU+EAIRAmDDxAB1yALlIO9JTAx+CsqCq+UNAlABk1Jn1", "JwHucIsbmABLEAACWLDGmABCYEAAITAmDAAA67AFz0HUkpgY/BVFQVUUNAlABkXplV", "CcBp5wixuYAEiEAACRC56DqSUwMfgrLGmABCoEAAIVAmAAA69AFz0HUkpgY/BXFQVUUBNFABkXJlV",
  "U4Bwih7GuOpJTfvwSYUPcdSSmMfgkwocBBAKyh7GuOpJTe/BC4FD3HUkpsfghcCYKQ9wMUArLhAB1+AKqHAQQCpCoKzZQ8FABkZHnV", "CcB7nCLnsag6klN+/BKhc9B1JKYx+CVCrq57GoOpJTe/BDIFz0HUkpsfghkCYIcKAOwQBZVBVRQ8FABj1HkV", "DYRUxr+0AJcMIoexrjqSU378EuGEWNzAAlwqY2NoAQ2BhFz2NQdSSm/fglwoexsTqSU3vwQ2BmCYBVRQ8FABjZto0", "BSAAApMqYAAFJhFTGv7QAkIMIoexrjqSU378EhBhFjcwAJCCpjY2gBDoGEXPY1B1JKb9+CQgoexsTqSU3vwQ6BsLCxRQ8FABi5to1",
  "DVVPIQAkYKHuOpJTGPwSMEAACRgqhCAEPgXPQdSSmMfgkYKHwOpJTY/BD4GYJgdRQ8FABi5MoU", "DYRUxr+0AJKDCKHsa46klN+/BJQYRY3MACSgqY2NoAQBAYRc9jUHUkpv34JKCh7GxOpJTe/BAEBsLBQ8FABh5Noz", "DVPIQAk4KHuOpJTGPwScFxVQhACAYCh8DqSU2PwQDAbCw8FABhWIoS", "DVMa+0AICgKHsa46klN78EBQFjTAAgKA7A57GoOpJTe/BAUBsK8FABhWLmx",
  "ap8IAQHAUPcdSSmx+CA4COC7A56DqSU2PwQHAbClABg2rmQ", "CwYDw0Dm0wAISpjZ2gBAkBNA0PY2Z1JKb34IEgNhYaAlqAABiYtp1", "Bt4aByIACCKpQgBAsBNA0PkdSSmx+CBYDYWAlqAABh4MpU", "FwGljZvtgCBoCmT4YAgaApY2L7YAgaApg+GAIGgLnjADtUAVMa+0AIGgKnwgBA0BkPcOAO1QBcUEsU8ABjUmn1",
  "MYDUM4DoEgNTGvtACB4Cp8IAQPATASA3iADtcAdcUEEAABiVJn1", "DbEOIORAAQYVShACCIDEGh8jqSU2PwQRAbCwUEEAABh4MpU", "TAYwTaYAEKFTGztACCYCMCHsbM6klN78EEwGb0lMHwO2wBMOEEAABiWqp1", "BwMAAAoixNpgAQ4dUxs7QAgqAoexszqSU3vwQVAXTGAHboA2eEEAABiXNp1",
  "CgwAACmObNpgAQEFVTGztACC4Ch7GzOpJTe/BBcBsLCwEEAABh2op1", "BpKxUHLUCHsbE6klN78EGQGYJgEEAABhYNo0", "4Hg3g0yfDAEGwEUAUBD5HUkpsfgg2AzBMFgA8ABhYMpV", "GpY2b7YAg6Apk+GAIOgKWNi+2AIOgLnjADuUAVMa+0AIOgKnwgBB0BkPcOAO5QB8ABg0mn0",
  "DgDgFwGpjX2gBB8BLgN4gA7nAEAAApPgQAABhZJn1", "BpwHAeBsaYAEIQE8DAAHdIAwkp6wgBREQAABg4JlU", "jCdFP+EAKMMKKesIAUYaIAAFJUKEABDQVUhACEYCoIfQ6klNj8EIwF9FJKYfgd1gCshYAABh3sqV", "EgSAwzVMo+0AISgJgeBvopJTD8Du0ATAA4ABhZPqV",
  "DgAAAKYnAeBqY19oAQnAVPhACE4CMGngbxAB3eAIAABRhsAAABg6Jn1", "BqgSqCQamNfaAEKQFT4QAhSAmCQbxAB3iANKAVJn0", "EYTkh7jqSU34/BQwYSQ9x1JKZcfgoYIAABSZUoAAFSGRAAQKBVKEAIVgKHyOpJTY/BCsBdIYAd5gDIH4AABh3MpV", "BRGVKAABVh1UoQAhaAocBBAKyh8jqSU2PwQtAZgmBwEwAABh4spV"]

private def bank34 : Array String := #[
  "CM1AABWdAAAKYypQAAK0KsiAAgkCqUIAQvAUPkdSSmx+CF4DYWFiggfvKABj2IpV", "2M6AACkgksimECAAgsCqEIAQxATBD4HUkpsfghiAwekpg+B3yAKggfvKABjWKoU", "JRhNTGv+0AKTKMJoexrjqSU3+/BSZRhNjfMACkqY2doAQzAZRhNz2NQdSSm/34KSh7GzOpJTe/BDMBmCYDJ08nDPKABk5Np1", "NlOEVMa/7QAojKcIoexrjqSU3+/BRGU4RY3zAAoipjY2gBDUBlOEXPY1B1JKb/fgoih7GxOpJTe/BDUBmCYJ08nDPKABkYNo0",
  "pIhKMJqY1/2gBTGUYTQ9jXHUkpv9+CmM2mABCIGUYTY3zAApipjZ2gBDcBlGE3PY1B1JKb/fgpih7GzOpJTe/BDcBmCYB808nDPKABk6Np1", "0AAAojCSnrCAFCGEkPcdSSmXH4KEMJKAAFCFUoQAhyAwk56DqSUy4/BQhQ+R1JKbH4IcgMwTAI08nDPKABkYMpV", "brKMJqY1/2gBRhlGE0PY1x1JKb/fgowzaYAEKgZRhNjfMACjCpjZ2gBDsBlGE3PY1B1JKb/fgowoexszqSU3vwQ7AbCw08nDPKABj4tp0", "CkqeEIAUoUPcdSSmDH4KUIAABShVCEAIegLnoOpJTBj8FKFD4HUkpsfgh6AzBMHiknDPKABj4soV",
  "arCSnrCAFOGEkPcdSSmXH4KcMiAAhkDCSgABThVKEAIfgMJOeg6klMuPwU4UPkdSSmx+CH4DYWCknDPKABjZspU", "RhOXgABSYzoAAKTKMJqY1/2gBQQZRhND2NcdSSm/34KCDNpgAQ2BlGE2N8wAKCCpjZ2gBACAZRhNz2NQdSSm/34KCCh7GzOpJTe/BACAbCw0UEDPKABjYtp1", "NhJQAAoirKcIqY1/2gBQwZThFD2NcdSSm/34KGDFpgAQ6BlOEWN8wAKGCpjY2gBAGAZThFz2NQdSSm/34KGCh7GxOpJTe/BAGAbCwUEDPKABi5to0", "BqmNfaAEAoBQ9jXHUkpvfggFAIAAQ+BY0wAIBQDsDnsag6klN78EAoBsKEDPKABiYrmz",
  "GqfCAEA4BQ9x1JKbH4IBwCAAEAQEAAIBwDsDnoOpJTY/BAOAbCjPKABh4LmS", "BqmNfaAEBIBQ9jXHUkpvfggJAIAAQDAWNMACAkA+Dnsag6klN78EBIB4jPKABh1lmx", "1T4QAgLAKHuOpJTY/BAWARQUWBfDivKABhVomQ", "NcIAOCoAZgmCQ4UAcFQAqABg1Gkv",
  "bMEwQXAKAUFju", "BvwMPBUAWDlt", "BoQZIUASjls", "bxMYU2A4EgAgDgSACARAhr",
  "GoAUGkq", "BpTYDgaACASkjJ", "aASjjo", "GgiAKATEin",
  "FWB1gZgQWB3GOEwoQKOGDT9y2Cap5rhL6Rp1", "bVgdYGYEXGOEwoQKOGDT9y2Cap5rhL4sp0", "CmA6YDGCsGFglPAAApNwYfgKOGDT9y2Cap5rhMYsp1", "GzBMBwKzD8BRwQTT9y2Cap5rhMYtpU",
  "CmA6YDGCU8AACk1gwsEp4AAFMbgw4BRwQTT9y2Cap5rhMZRp1", "bTAdMBjArWDCwEsw4BRwQTT9y2Cap5rhL5xpU", "NGAYHAYLDMC4BRwQTT9y2Cap5rhLZNoz", "aYGFBhxsFRwQTT9y2Cap5rhK3Noy"]

private def bank35 : Array String := #[
  "G3B4aVxoYBi2Kmx", "0wrAMHCwVxoYBiXsnQ", "GsXAxRoYBhWFnP", "LDsOYDYBkm8AB82AwOopoUGw4YBk6NpV",
  "Bth2HMBsA12AAejYDBopoUGw4YBkZsnV", "3j47A8Bkm8AB+PBgpoUGw4YBj5tpU", "BvHYHgNdgAHkPBhoUGw4YBjYMnT", "aWAWAx7eAA9hUGw4YBi2Hmy",
  "mAwLAywNwc1kIvMdS/8wJTxCLzHUv5gPodgpFNCgmAYBj4Po1", "2YDAsDLA3BzWRg8x1L/zAkjxGDzHUv5gP4dglNCgmAYBjYvoU", "BrGxmFwNdgAHiCw1wwAEseNCgmAYBi2snT", "BrGxmFwAAB5gsEvCgmAYBiXMmy",
  "bcFwNfgAHqD4OCgmAYBiYKnx", "boaDX4AB7giFAmAYBh1Gnw", "BrXYAB8gyKwYBg1plP", "FgODDcAOYBgKDmBhQ0EW8HCWABjVGoV",
  "bFgGYZgwUFiwW8HCWABi2qp0", "DRgBQDqCsAwlA8HCWABiXsmz", "NgwDsOKYHBiYHCWABh3moy", "IYAzgOB8Z1AASksDw4LAckEkWABi6Rp1",
  "DSGAM4DgkEABJEsDw4LAckEkWABi3mpU", "BqsArAPjQABLGUYgAJYrgRCAD+GwkEkWABiXroz", "LDADYwYDMIMAxgYvMDcMOwkWABjYlp1", "GwMAcwTBKMQAEmEAABNGMBYDCMBxywkWABi5vo1",
  "2DAOwsJBAASoYywAATxmBwYmBywkWABiYvpU", "GwYB2FhKMQAEuElmBwYmCwkWABh5Poz", "bmBmAIswbA8IAPkEwkWABhYrny", "G7BsFh4PCAD7BYkWABhWrnx",
  "Br4AAAfoLFwWABg3JlQ", "eB4OLCmBwYmBT0+V4ABjaPp1", "NeB4OLCmBwYmBT0+V4ABjZPp0", "G7BmBmBMFwPCADxgTD0+V4ABi3Lnz"]

private def bank36 : Array String := #[
  "NiCINCsAAAIEJhUHlaFQpqkBk3snS", "wAwDgOCYgAEpLA8OLDHM8YFQpqkBmXnp1", "BqsArASIAAkjJrjgAJIyEAAkieBIIAPSBsDHM8YFQpqkBl3rpU", "PA8FhYTEAAljKeAABSZgcGJgsMs8YFQpqkBl5Pp1",
  "DXgeCwsJCAASIVZgcGJgMs8YFQpqkBlZvpU", "G5gZgAAASYWuGAAkwzBcDwgA94Ews8YFQpqkBk5Lnz", "BuwbBS2Gg8IAPiBY8YFQpqkBkWrny", "Br4AAAQcFrmAAg4IAAfMCx4XAYFQpqkBj4JlR",
  "NiCRQAA+oHBDQFQpqkBjWplQ", "NbAbAuFFQpqkBjTFlv", "BvFgpqkBiWnmO", "aQpqkBiTmmN",
  "DfAwkBg0mjs", "BLAcsBp2DQJAxYKOWSA00BjYNnV", "GzBMBYGXAMbBYGDlijA00BjZqo0", "bYWBoGeHDFijA00Bi3qoz",
  "DPwzOBGAJgLDz1inkA0Bj3roV", "2GA7CGAzg8JgwMD1inkA0BjXtpU", "YDMAYDzsISUAAKS4DBjwWesUIA0BjYPpV", "aDAZgDAedgq4DBjwesUIA0Bi5PoU",
  "BqwLAOBMHBgytOpmYDBBsUIA0BiXMmz", "NcM7C8CMAwUIA0Bh4Lny", "GtA+AsGcXAIA0BhWJlR", "3jIJgY0Bg3Lnw",
  "3w5A0Bgzmlv", "bYEMNOpmYDLB0Bg2Hmu", "xgwB3gwBgYBmFNBZ49DM4AYBkZMqV", "CwNjADYAw2ANYJgMEwLPCDM4AYBj5rn1",
  "NsGAwYDY7gYMPCDM4AYBjYvpU", "GzAHgGHgG4WDCwCDM4AYBi5Lnz", "DgOCtAMMDBgNYBg4eDBDFHm4AYBj3rqV", "Da0A60A3gWCYDDYDFHm4AYBjYLn0"]

private def bank37 : Array String := #[
  "4FAGAwYDoIAAUlYBg4eDBDDHw2jccgYBmXrqV", "BrwKugKAAURWCYDDYDDHw2jccgYBl5Ln0", "JTwAAKSAAAUmQAAAKYugKAAUxcLBjwMXw2jccgYBlaLn1", "Bsp4AAFEVZAlcLBjwMXw2jccgYBlXLn0",
  "DWNMBj3A45YkADnBXw2jccgYBk5Hoz", "3NYM+gIiQAOkE2jccgYBj0noy", "G+gegJAYGGjccgYBjUmjx", "DTgWZp1M8wHaCYMNOpmYDLgTccgYBi3Mmw",
  "BvgcgYBh1Glv", "aszTqZ5gOCBYxp1MzAZsCYBg2Gmu", "lgOWAzA4MYDBjrBxQEcQKByBkYGqV", "G9gd4B9gTAs0DqZ5gOKBsFARxBISBjXKoU",
  "BDAGQwBgAAFJsOwLFARTBISBj3LoV", "GtGAG0YAZDAH8EJKAAFEZgODg4FARTBISBjXNpU", "4YA+GAODANYISUAAKTCSgABTEYLBiwcUBJBISBjYOpV", "N4YA+GAODANYFSUYLBiwUBJBISBi5OoU",
  "GGAeGAbFhDBhwI4oCOIDABjXupV", "NjgOYI4DMFmgdTPMB0QOwHAoCOIDABi3KoU", "JRhNz1madTP/MCk3KcIueszTqZ/5gUm/QAAB0wIAABTEwqCygJIDABi0mj1", "GrBCSgABRFYFXwFmadTPMB1QKgSygJIDABiWJlU",
  "BuedhgYDhOAJIDABh4tnz", "aDAfEYA4BgwJIDABh4LnS", "bwgwUVBIDABhYNnx", "NImAoGDABg1mnQ",
  "XewUXJ3QAQkmAsOwDUsDDCQSBj6OpV", "Nu/BoCwOPgUsDDCQSBjZupV", "G3ewThQAEMSYCw7AsDDCQSBi5roU", "NvwaAsDj4DDCQSBiXroT",
  "Bp4B4C3JABBhsDDCQSBiVmnS", "Sg7gAIUIoDYO4ACFCszjqZ5gOJAUwDHCgSBiWLnS", "DAOwwMMDg90VmadTP8wJI8MMTBB7orM06mf5gSkywM0ASBi3to1", "DQMA7DAwwOEXPWZp1M/zAljwwxMEIueszTqZ/mBJGwM0ASBiYtn0"]

private def bank38 : Array String := #[
  "bduDoKAASxmBhYHQUAAkQqAASBhXLoT", "Bt24EswMLAyyBg4LnS", "C4AYAYCYDEyAB0wLmqGIAABi4qp1", "DQaMAwLNM6meYDlQFYMmQAOqBUKGIAABiXqp1",
  "BpoA0AaANAbgKGIAABh0npU", "BrgDWBQcFC8YDzYmBz5eIAABi2mo1", "GmESAa4ESAazTOpnmA5sB1gP5eIAABiZKp0", "GFxQHcUB3AnSAAApKMKJeIAABiZFqV",
  "1VNPcAlkQAOfAZeIAABh3npU", "GOAOYJTdGD1madTP/MCkynCLnrM06mf+YFJ2CU4Rc9ZmnUz/zAowzIAHAgLmuEIAABi4qp1", "ZQDsNlN0YPWZp1M/8wKIynCLnrM06mf+YFEVmmdTPMB0YD4SnCLnrM06mf+YFKGZAA4MBUOEIAABiXqp1", "GqD4lAAFMddwFmkdTPMBwoDyuEIAABh4HpU",
  "FwJThFz1madTP/MCkym6MHrM06mf+YFCGU4PdFZmnUz/zApMpwi56zNOpn/mBQhWaZ1M8wHTgOwKfIIAABiZKp1", "Br4lAAFGFVldAUAAojuBIgAdSA/IIAABh5npU", "0AAABSZThFz1madTP/MCmMpujB6zNOpn/mBShlOD3RWZp1M/8wKYynCLnrM06mf+YFKFZpnUzzAdWA+Epwi56zNOpn/mBRQZkADiwFRIIAABh1Ip1", "aq+JQABThJeXoFmkdTPMBxoC4siAB1oDIIAABhXHpU",
  "DXwHwFmadTPMB14CAAOPAVAAACXg3AIAABg2JlT", "b6B6AszTqZ5gORAQAB2ICEKYVAAUmjy", "Brg4AABC4FZmnUzzAdmAmCzNOpnmA5MBadTMwGDQCAXsmx", "3wyFAAHKgJgAAO1AQAGDwCAXGlw",
  "NoWZp1M8wHbgLCzNOpnmA5cBadTMwGEQCAWLmv", "1kFY5BQAGEwCAWmlu", "BcBWAVgCwBgY2WgA6bCcB1FBD8LlcKm20Bn6NpV", "1cBWAVgCwBgcIAORsJwNFBD8LlcKm20BnZsnV",
  "DWgXAXAOAwY2WgA7HioFBD8LlcKm20Bm5tpU", "1oFwFwDgMHCADiHioBD8LlcKm20BmWGnT", "0OADADAY3AAcwubIAOYT8LlcKm20Bl2Fmy", "wWBYLcGBgxixTwn4XK4RBW0Bn4qqV",
  "Fg3MDMCwmCwcIAO4TBrhgAJI2KCH4XK4RBW0BnZsnV", "bYhx8aIEwUKCH4XK4RBW0Bm3Lo0", "N2DYOLDhwgA4wWGuGAAkQiH4XK4RBW0BmYsnT", "DdQNQF4BzZABygn4XK4RBW0Bl2Hmy"]

private def bank39 : Array String := #[
  "BNAc0BuBGRpMFgxMDghhuAABi2mp1", "bmBmA4TBYOEAHSCYNcMABJFrhgAJcIhhuAABiZMnU", "bmBmBITBYObIAOsEwAAAkIJhuAABh4smz", "G7BsFFhw4QAdoLDXDAASIWuGAAkYJuAABhWGnS",
  "cFsBbABgWGnqUXwEABj3Gp1", "WDDAPDAObXTAASRDA7BiYN0UUXwEABjaOp1", "DVgwwDwwDlAABLEMDsGJgUUXwEABi2mpU", "EwGHFgYGDaDAASIYYMsUtKgEABjYlqV",
  "NMJga4YACTCAABJhvAjAVUtKgEABi4Lo0", "GLAAAApL4DAAFJa4YACVCAABKhyCYAAACmKiigEABiaLo1", "BrFgq1wwAEuEAACXDkEwEqiigEABiXro0", "NcMABIQcwMwAAACkzBYOEAHNAmDXDAASkFrhgAJDAmKKOAABiZsnV",
  "GgAASMHMDMBWYLBzZABzwJgAABKwQAAJFAqKOAABh5Mm0", "1rhgAJKDsGwWHDhAB0QLDXDAAS0FrhgAJHAqOAABhWsnT", "DXF2DYLDhzZAB0wLHipCuAABg3Mmy", "bmBmByByAATmlx",
  "2wsAAB1wOcXAAXplQ", "N44AAHZAoQAUllP", "GuAeuAdhqCwLAhgYBAw4cJYqhMKBWBl5qqV", "DbYDtgMwDAKAMBhYDgcJYqhMKBWBlVGp0",
  "DcwMwFg2DYAAB3wKgJYqhMKBWBk0olT", "NME4BOA+CYICAB5DYqhMKBWBkYnoS", "1hUBUAIICAB7CqhMKBWBj0noR", "0EAAAPoTQBMKBWBi0mjw",
  "YHBjAMBgxXYaFhFBMKDSBk5wo1", "GrAKAKBGAidlhFBMKDSBk4Ln0", "GmBwYwDAYZWFhFBMKDSBkYGoz", "BqwOBOAcYDmyADjQE4BFBMKDSBj2Lmy",
  "BeBzBMFhCM+AAJTWcCgl2BMKDSBk6Rp1", "beBzBMFhIgACSMcCgl2BMKDSBk4GpU", "GwjgABLGwuBcCUaAAJYwOqIzAfYIl2BMKDSBkYKoz", "BgbYAxgiYDiwDGDzA2HDBEcBMKDSBlYmp1"]

private def bank40 : Array String := #[
  "0mAwwAwBglGgACTCAAAmjXMDigjgASBi5wo1", "BpYGMAwGEiAAJUMZYAAJ412CgjgASBiYwpU", "NLAxgGAwlGgACXCS12AjgASBh5Qoz", "0RTA4NgMIwwAHOgLgASBhYqoS",
  "GsKHgxSBg3qoR", "YBzAsCwKAwZYMeskcOKABjXqqV", "NzAULDsOMCYHHa9d0A6MBskcOKABi2rn0", "YBmCwLBQIAApNhjBQxayTwKABi2sqV",
  "bMFh2GroRgObIAOnAVCyTwKABiWLm0", "DZYDlgPQYY6LCTwKABh3upT", "DWNjMNwHCADqwHwKABhWHnS", "DwDDwDcFoBaAJgHNkAHWgL3HY1f0A60BUkWUaCABjWLm1",
  "OADgGNQNQNY7AAdeAuEAHXgKkixgCABi2FnV", "zzmDMDMBwWczXM8YD8gTAAACWKkixgEABi2snV", "E07DYNg2hwgA7MBYAAAkQqqSLKAABiXsnV", "NY2Mw3A3AkIABJhnKCAEXBkIAH9AyLKAABh5npU",
  "bnmx0HQSEAAlQyEAD/gbKAABhUnpT", "bygAB4ICAACNgmFQKAABg0mjy", "a+Aw+AAAO7AWAAAhcDosAYJlR", "DYgyIAAB3oDmQsAUnlQ",
  "BtQGA4KAWmlv", "FhYCDGx3A0HChhVgmpR4YBlYPo1", "auBGBGAYLAME1Sh0AHomFWCdh4YBkZqpU", "1oJgmBhwMFWCdh4YBj1FpT",
  "0WA2DYGqhkAHkOWCdh4YBjVplS", "GjQG4G4EBABwkAidh4YBi0noR", "GwLAYMDAMHBgQpQwfSth4YBlWKqV", "asEwPgGIBmIBgADhoBiBQwfSth4YBk1plU",
  "NGAYMYoowfSth4YBkYlpT", "BpwHA4eQfHgAPMEfSth4YBj4Poy", "DHAGYXoB3oBgADiYB6AyR3CSth4YBlVplV", "XKAACSI4A4BwehgZN8uAA9wTJPCSth4YBk5vpV"]

private def bank41 : Array String := #[
  "DYYDAAAlixsdwUMcSCHgABh4Ho0", "GygAAkQlAUChjAmCHgABhXrpT", "GsqhqG1+AAfoMwKHgABg4Lny", "IwOMDLATa7AAP8GcBwgA46AbBiXNWADgBi6MnV",
  "GzBzBnAybeAA8IGoGNnoAOPgHjHNWADgBiXtp1", "2YOYM4GuwADxgagcIAOQgHjNWADgBh3snU", "DQ4AOAMGPbwAHlAsbgAORgFzZAByMA2ADgBhWFmz", "FQGMGMHYeDXYAB5wLhAByUAsY1wYACcyaEABABiXsnV",
  "NcAkAwkAwAAJULX4AB6QNgR4aEABABh3Ln0", "aKBigdQBgAAB6wLmyADlIB1EABABhWKmz", "wxIA8SAPcDGAYG0DAATkQMLCKBoABiVFqV", "DdwPcDGBrgwAE0QABy0AkCKBoABh1plU",
  "BuUB5QGAABJQWvwAD4gZgcdr13QDl4BeIAHxAqBoABhWrnz", "DGA8YDDA5iAAJzMFgxMExAA+YFzUgOEABi3tp1", "MDDA5gAAATR0AAPqBAAATYXNkAHMwCYMAAAJiC5owAABh5sm1", "GjBjB2DXBgAJ4tdgAH3AtcGAAnQuEAHNQCxjXBgAJmDowAABhWsnU",
  "BowYwdgSgAB+QPK5sgA5uAWMUUwAABg3Mmz", "3xdwNwOAAARiBgIAHgQCAYnoS", "3oOgImFgIAHgwCAXnoR", "bISBgwAUmjw",
  "BKOAA5+AYRwAHPwC+OAA5+AWRwAHPwCWAsx1RjMCE3NlKAYBjVFoy", "KHAYBgxi+CwE809gJSBj6RpV", "2hwGAYMYvgE809gJSBj4lpU", "1YGgFAFAbDAAPHAYwE9A809gJSBjYroT",
  "NOA4Ng+Al09gJSBi4Koy", "Hh4TBMGTQAAlM2A4Zqr09gJSBlYlp1", "bKAACSMnw4AAkjcFwLgSQAAkjKAACVCZqr09gJSBk4qpU", "ODgMAwZNAACWMp4AAFJvgsHDDL09gJSBk5Rp1",
  "DXBwGAYMkgABIhVvgsDDL09gJSBkZxpU", "GgAASYXwYAAkwnAcGwfAAABIwTL09gJSBj5Koz", "2lUFDwCBRb09gJSBjXqoy", "2ECED4PgAAHVQC9gJSBiUnlR"]

private def bank42 : Array String := #[
  "CYIYCGAnAnAsGwIpPJU8dARmcAAEpBU9QUwAWBjZKp1", "KBYBYCMAjAMBgBgdgLOaiVSn+wHoQCKigUwAWBjaSp1", "GnAcCYCYGDAqMHwGCigUwAWBi5Rp1", "0YAYAGAHAHAMPgnKIAIBAygAAl4KgUwAWBiZqpU",
  "DTAMAMAoCgYCCJ0qlHQEBgZQAASCBUwAWBh1IpT", "DYQIQNg2AAAdhAIAAQKBUwAWBh0olS", "GggAgAAB6sAmgWBg0mjx", "SQHJAYwDBWFFQNdTQAPnAfGbYD1gBjXLqV",
  "DdQCwMsDGBrsAA+kBWczXM8YD6QFjsAB2cAmbYD1gBi2KnU", "CY4B44B2FDYYAB9YDMEAQAg0CRCM1wGWABjWroV", "Kg1AfAMAAVnQwGuwAD7QFwgA7WAWOwAHawCIzbAWABi2KnV", "N2DYNQAA9qAQAARkEwqAzbAWABiUmj0",
  "3PMwGDYDCUYgAhMCAABKIHbAWABh5Koz", "BqabBh4MTC2ABg1Goy", "Br4D4AAA7mAQAAhcCIvi2ABg3JlR", "Z50OEwTAgBGWJga6egAfuAyKAIFgBiXMp1",
  "Bt2HYbQNhgAH8gMYEAQAhsCd0FnQDu4Ba6GgAfyAqAIFgBh3LoU", "DcwMwLBrsAA/sBAABHFZzNczxgP7ATBkHcAB/YCIFgBhYMnT", "FYBWAmEAAnL4TOAATmZAACczIABEhmBACJDYKGYAFgBiXMp1", "M83Bw2ZAACaMwTAgBFhYmBrp6AB/4Co4AFgBh6Op1",
  "BuYGYAAACeL4GAAJ42DXYAB4EAgAAjQrOZrmeMB4EAmDg4AFgBhZsnU", "G7BsBLw12AAeDAIAAI8Kzma5njAeDALFFgBg3snT", "HAMm0OABOZMacACIgxY04AERBZBvAAeFALHt4ADwoBa4wAERBc2QAcBgDo0ADgBh2Fm1", "MB2GwbBUG12AAeHAIAAImC4QAcCgCw1wYACaLXAYACs2CcBoABiWsnV",
  "WGwbA1wGAArNDXYAB4kAgAAioLhABwOALDXBgAJ4tcBgAKo2CkFgABiaMnV", "MB2GwbBqoAAeLALXGAAi4LmyADgkAWAAAEyHWwSgAABh3Mm1", "BuhobgbgNmGAAmwzAgBG4ESgAABhYHp0", "FhsGwZgeg12AAePAIAAI2C4QAcGgCw1wYACdC1wGAAqw3oygAABiXsnV",
  "bYbBsGYHmBgAB5EAtcYACOgubIAODwBYAAAT4aWQygAABh3Mm1", "3V8BgACmO4G4DZhgAJiDMQAPsgEygAABhYnp0", "EZMAAFJAAAKSAAAUIXwGAAKEPQdA2YYACZgzAgBH4GYgAfbAKgAABg6Hp1", "NjJgAAoiqy9B0DZhgAJqDMCAEQQGYgAfdAKgAABg3np0"]

private def bank43 : Array String := #[
  "Na4MABNwXFAAD74BAABEMBMKg0blcsnVo7cQ1BoUmjz", "Br4D4AAAInAtcYACJwIAA4ZAEAAIOgIAAI3AgAAiKA3A+XlI9KG3IOgBH4plS", "DYgiBIUAAcNgCAAEHwHIUcF0FcsnVo7cQ1Bm2plR", "1rsAA8+AQAA8+AYQUwAAD8oBAAZXgCsnVo7cQ1Bl3mlw",
  "BrXYAB6EAoQKxnAoADLEAXVo7cQ1Bk1Glv", "BpCAswMgAZZgDo7cQ1Bj2lmO", "2wZAAy1AE7cQ1BjVFmN", "G24C2CIBxCAGwcQ1BiTEis",
  "DbA1BhTljL", "DdA1BhUHkq", "QYBvk2wFSMEYGDADAMD5UAqXPlYCpNRTQLDgBjaPpV", "bBgG6DbAUiMEYGDADAMDoUApF7oWApGRTQLDgBi5uoV",
  "bDAb5NsBWJhMGGAYGD5UArFz5WArFTQLDgBiZvpU", "bDAboNsBRCYBgGBg6FAKIXuhYCiHQLDgBh3LoT", "DcwHPbYCmF7G2AphRgHqbYCmF6aAUwvgBTC59AKYbDgBhXIny", "GGAaYMBgwGGB2GBpuhOwFUKgg4DgBiaQp1",
  "BuGAaYMBgwGGB2GBufKwFcKgg4DgBiXmpU", "MAwAACkug2wFCDYBgbYFg+DAAEsbB0KAUIMwGKSADgBiZuoV", "BoGAarntsBRg2AYG2BYAAASIbBz6AUYMwKSADgBh5On0", "GgwG6DbAUoPAwbwcPgwABJh4dCgFKDYSADgBhXuoT",
  "NBgNz22ApweBg3g4peHPoBTg2DgBg4Ony", "DATAKYAymAOMA4JxYcyVqbIqP/wR6kAEYLAR7R0AABi5ql1", "BrCGAcwKCwGFHh7R0AABiXso0", "1YCsA5gUKDDjR0AABh3qlz",
  "4SBIHTlYCvBz4McJyoBXg2B0AABh6Sp1", "DeEgSB05WAoIHPgxwnKgFBA2B0AABh5Jp0", "G/A6ErAUMC58rAUMC6VAKGB1cB0AABhTFpT", "DDhNgHNgGMFGUeDtP0AABiWLo1",
  "1wiwDiwDGCijONP0AABh4ql0", "eHglHRjBxiUKaLAAIBiWLo1", "4OCKGMGYtUWHSIegKyoKaJADABiXso1", "4OCUdGMGq5Qpo0AABh4ql1"]

private def bank44 : Array String := #[
  "34HQlYCngXPlYCngZgJXBw4AAATofNMZgBABjZlpU", "NCB0JWAqIFz5WAqIGwooI5dMZgBABi2lpT", "NULCw0UhEA5XACZgBABhzEiy", "DZgmBwZACqgRABg2nmR",
  "cHEhuouwFXA8JAjC6RHABGaJKCQAkBiXrqV", "akDoLsBWQLnrsBWQMwJAuIoAIoqCQAkBh1Fl0", "2SoiwAjiTAEwFwKiDACOMU0ArYGQAkBhVJoz", "BgnAnAWAYLCcV2AroGMxgARITJpOKlj7AiQyCDQAkBiaRp1",
  "DTCoKgcDDicV2Ar4GMxgARYTTOlUVj7AiwiDQAkBh4qp0", "Ng2CwUNQ3NXYCgQEAAEaEwW2I4AI0KKKABIkBiWLm1", "GyIQAFZAAAKIuguwFBgLnrsBQYDMGriKACPCp4AAkBh1Fl1", "DXguC4AwHgiIACIg6gAAJsMVLsBQoD4AAkBhZqo0",
  "GyGhoDBIREABEwaWKl2AocBkBg1qoz", "wwWDCAw0MoudgKJAV0iOACKgqSIgAABiXrqV", "3QoRARAcudgKLAdBcRQARcFc6AUWAyIgAABh5ql0", "BxiQJA6k7AUaA8RatVGHSx9AUldCCACk0nQCjQHwIgAABh5rqV",
  "GxatUmHSx9AURXEggAoi6E7AUeAufOwFHgLp0Ao8BjJamsOlj6AoiqIgAABhTFp0", "BKdBYAR0GdAGAE2EmAJgHUnYCkQFRzJo2aLsCbCudEGAE2FU6IMAJsNE0ApEBNr7AgAYBjZpqV", "DjKOjdSdgKTASMUNYwR4gAABh5nqV", "aoOhOwFKgLnzsBSoDMEWrVNh04+gJ8KguaCACfDr4gAABhWlp0",
  "bJCAApK5RU1h0sfQFJdCdgKXAXPnYClwGwAAAKTFq1TYdOPoCYgxktTWHSx9AUlc0EAExBAAAKEIgAABg6Fp1", "a2SEABRFcoqaw6WPoCiLoTsBTIC587AUyA2CsWrVNh04+gJmCuaCACZgsogAABg1lp0", "DYtWqTDpx9ATUFcUEAE1BsLCMlqaw6cfQE1BUVEA5/ACATEiz", "2IgAIpAzBMDguIoAIpAsgBToCAWnmS",
  "2YJgcFhVJoBT4CAVplR", "14PD4OHJoBUIC6AFQgNgAXonQ", "DZAQCAhyaAVGAugBUYDwAUFnP", "aIMgBUoCQpNAKlAQAVKAnTQCpQFEA6JACASDkO",
  "GsgBU4CAVnmN", "DTpoBVICAUmjs", "DVJoBVYCAUllL", "44sM83DQwrODDsDz0LBE7KSxfCgBLYrqV"]

private def bank45 : Array String := #[
  "G7BsBg4bhjAxhlglgW0BjWLo0", "bcCwawbwSgpmwF4sQUywFYgNglgW0Bi5KoT", "boOHIJVBmwFkOQUywFZgIlgW0BiXKoS", "GxgRgLAuAFagNgW0Bh0nlx",
  "NyDIGqZYCtwFTKAVuA20BhWJlQ", "DQsM8xgMdTBTAhLAAAQnBDLUUCQBjaJl1", "N0LDMYDHUwUwIIsAABBHBDLUUCQBjXJl0", "TBMAAABSYwIwFggEAEMYQAr0BnDACzBcE8UUCQBjZnoV",
  "24FZwJwHglFTNgLUE0TqYOYECGKmWAr8BE8UUCQBi5Ko0", "BthMEwOEAgAgwwgBQEApPDQC3B8UUCQBiYnoT", "NqCoJBKos2AuQTROpg5gQoYqZYCgYBUUCQBh4Koy", "NyDIGqZYCgoBMdTBTAhwqZQCgoBUCQBhWJlR",
  "NuC4GwAoOARFOZlgKDgGQBg0mjw", "EwGEYTDgCExgRgLAxOAFCQDSEZh0BCVDWc4LgABj4np1", "CdMAABWdnCIcAQRuC4GwAoWAUwWHAEEWDmZYChYBU8c4LgABjUmj1", "DRgxg3gnGDNgLGBYcIwZYChoBnCIcAQx8c4LgABi5wo0",
  "NMMw5BcIs2AsoHKIwZYCh4Bc4LgABiYHoz", "NMJQJQBgUsMAIMKguDLAURAKYLDgCDC4LgABh4Jly", "BuQZA2DLAUTAKoBgBChgygFEwCLgABhWLoR", "ThEOAIcMoRDgCHDGBGAsEIgwBDhiCACMxgBRUAiU4AIBiYHoz",
  "BMBhJKgcARRilQOAIoqitBgBOYwIwFgVACi4BcUEc8ASBjUnlV", "c1IygyPYEcTmnKMGR7AjjGWAACaIAACaNwXA2AFGQCpYAwArOnMywFGQC4YIjkgABjUmj1", "2MCMBYJxgzYC4gTAwiCACJDGDLAUbAIAACeLigjkgABi5wo1", "DZgmBwjCTNgLmBYYkCACLDKDLAUdAMZYAAJkKgjkgABiYwpU",
  "NmCYHCUIs2AuoFhiIIAI0MYMsBR8AsojkgABh5Qoz", "G3BcDYMsBSEAgAAjwqWDACPCqAYAQsGDKAUhALkgABhYsoS", "boaDYMsBSMAiKqAYAQ0GDKAUjAMgABg2KoR", "GteywFJQC1zLAUlALWUApKAVLDACHg+KATFmQ",
  "NaygFJwDxx4NgBScAtMywFJwCAXImv", "NaygFKQCQQINgBSkAtMywFKQCAUFmu", "GiAgAClYBOZlgKVgFEA7PACASDkN", "BsEwYYHsHg6SrAUtANgeSpgLDAWJRMdKvYDZ0Uc/wqCcVyKBm2qpV"]

private def bank46 : Array String := #[
  "GjBnAjAbwNgOeqwFLwDYWwOfQCl4BmBRz9FgKBjYOn0", "GhoBmE4DFpVsBY4CtlAKYgFz9FgKBi2Jlz", "34HPVYCmYBmBzVWApmAWLSrYCyQH9FgKBiUllS", "NzAqB0AKagE6VWApqAdFgKBh0mjx",
  "JgmBjzQDYuDNbKAU3AKink3oEABj2Jl1", "G5gbA6UbAU5ALhMFzkqOwFngJgxI6o0wG8Knk3oEABjZxpU", "bsHg6UbAU7ANFhaVSjsBaICxkjqjTAaIPk3oEABi4mpT", "BFAOw7D8Mw0IYD4c+FgKegFxki9PEABj3roV",
  "G2HYYAACaNAwUWBAAAIsJki9PEABjWplU", "bAPAY8BgAAJ47BGAUEYCoAVBAIhki9DgSBj0nlV", "BmBISGYAAABRF0AKhgHTBwEMkXoEABjUmj1", "acBwOfGwFRQC8DYDhYWrn0AqKAZgMkXoEABi4On0",
  "N+Bz42AqOAZgc2NgKjgGwpYgQAiYMYADdBkXoEABiZFoz", "GhA58bAVJANg5sbAVJAPEQIARUGMABvg3oEABh1Foy", "Nc+FgKlgGwAANCBcVEA7vADxoEABhTEix", "aIeFHE59AKmgGwEABg3Hnw",
  "B2A2B4fhumqwFTwCwxSaVbAXKAmE2sWlXsBpQLhUmpBoKBj6Kp1", "G/A8AhumqwFUQDmHmqYC5wFibWLSr2A04FUmpBoKBjXqp0", "GvA4OgqwFUwC56rAVTAMwMWlWwF0gMmpBoKBi0llT", "2CbgDm4A8wBglHAAIEL4HCi7k1IDABj5No1",
  "B4LgdCdgKrgFz52AquAZgcN8JgEAJozgANaBELk1IDABjaFp1", "NkNB0J2AqyAXPnYCrIBsKBCYBACeM4ADXgbk1IDABi1lp0", "N6CiwsAADYgSVEA7/ACdqVs9ANiBk1IDABiTEiz", "DSMjUOMI1IDABh2noy",
  "BtQVAAAEDBaygFXwDIDABhWLmx", "BEQKFhYAAG3AoiAeCgBPJK2egG3A6La1YBABjTEi1", "DVCwsJnTJbD6Ag4OTOmS2D6AijOAFYwCk89AL5Aba1YBABi4np0", "BuQOmS2H0BCQYPOmS2X0BCQXQArKAVHTJbB9ARxYPJK2egG7A61YBABiUmjz",
  "BtQVAYLZQCs4B1YBABh2Jly", "BGeZhJtIi4AiwsSAQAlKYIBLFIAYBjZtpV", "N8HCMCMCJ0rYdQEPBlGBACSMYAVrAJhLFIAYBjWno0", "EKKJgodK2HUBAIGNGAACk0OlbB1AR4aQAraAUnpoBYMAyGE1IAYBjXnqV"]

private def bank47 : Array String := #[
  "GxkwAAURVgdK2HUBAYGDzpWy6gIDAugBW8AmCktYY42wIiCYTWhzOcYBk0mj0", "boaFhYAAGjgLFpVsBYcAogHioAVJawxxtgRMETWhzOcYBkTEiz", "CKFCwsAADSQEQRAPFwAnmlbPQDSQER4SxaHM6wBlTEi1", "albZxi4AlwzStso4uAJozBMETpmth9AQSBlGBACXDGAFdQD4SxaHM6wBk2no0",
  "BKh0zWyPoCQgzBMFDpmth9AQWBjRgAApNDpmtg+gIyDSAFdwDKmAFjQCrXhNaHM6wBlZHqV", "BsZGAACszBMFDpmth9AQaBjRgAAojSAFeQDOmAFjwC7XhNaHM6wBlZnqV", "BqthYUOma2H0BB4GNGAACmNDpmtg+gI6DSAFewCk9NALIgHXhNaHM6wBk4nqV", "DYyYAAKEJLA6ZrYfQEIgYPOma2X0BCIF0AK+gFR0zWwfQEfBYPNK2egGpgPhNaHM6wBkUmj0",
  "bUFQGAAAIhA8q2UAr+ARNaHM6wBj2Jlz", "GzBMAAAQqBAABEYGxWsoBQCAMWs0AsuAdaHM6wBjYsmy", "NsLAAAIXAlCtZQCgMAVsboBZkA6HM6wBi2Kmx", "G5CuZQCgUAeOPB0AKBQBsHM6wBiXonQ",
  "BrmUAoHAEggQdACgcAeHM6wBiWonP", "BrWUAoJAHhbKAUEgCIAAoJAHhEA8tAC6wBhSDkO", "DWIQWwBg1mmN", "0KgqAhgQpwAGzhhR3vb62ABk5Lp1",
  "BtQVAQwIUlL4ANRxR3vb62ABkZqpU", "BqQJAINStwA3FrpKSv2A3F3vb62ABj2plz", "GyEgIOSpwA0hSxrlWwGkPvb62ABjXJlS", "Ng2BYKKAAAJSpbABrCdS5gLVgFSV2AoVAEhSz3vb7gkBk0llV",
  "zAzAyDIJAhqVuAG0OqWe97fEABkWpl1", "acBwMeDXSWNgBLHh05OAG8OWe97fEABj5upU", "GqChgg10ljYASISDya5noBog+97fEABjXFpT", "1wcHQe4AaYLK5lAKHQB97fEABi2snS",
  "Gug9wA1QWwe4AaoPD4AUPgDB+AFtQD7fEABiYHnx", "ad7XM9ANcE71tZ6Aa4L4AUQgCk79ALbgHfEABh0nnw", "DWswAtyAWpW4AbIPDB3Laz0A3kBEABg0mjv", "O+LmegG2Cd8HM9ANsEAAPk73M1ANsFzKAUSgCIABg3snR",
  "0CwLARYPcpewAei1b2ONE6Vf7AjLHPVsBb0AvcqwFE4AgAAjMjFBvCgKBj3Gn1", "DXBwuBq3scaJ0q/2BFEAA3wXMg1avYDfBWlVgKKQBatJ1Pcx/QEUTFBvCgKBjWpl0", "CoKgEDAwCAiopfABoQLjFBtBWABj1FqV", "NiCIAgY5T9gLhgFS2ADRgRBTn2AotAF7lJPBrPtARITFBtBWABjXJlU"]

private def bank48 : Array String := #[
  "B40lsBcUAqFQYcFChUFEmPGXsBpQNEmPGXsBoUAuWBAWABiZIqV", "DTxnLYC44BODNCiJ1yxgNOBidapcwGnA2BAWABh4lpU", "nEx009gNSBlEx009gNSBSxsKWwGpApUxz6ewGpAtWmmwFyQC5SabAXJAL7oAWABiUlqV", "lTAAAoicGUCAAKEL6NcpY9gBQh8ONpOUfADVgbboAWABiZlqV",
  "2VMAACmKglAgACjC+jXKWPYAUYRAhWkABo0A7oAWABh5FqV", "DZTwAAKEJK+DXKWPYAUoaUAA0eAXwa5Sx7ACggiKiAeugBPBbWegGjwDoAWABhTEi0", "GnA8D44AAi4L4tcpfsAIuDFJ4NZ2gHyDGAFHYAyjgBdEA2ABg5Hoz", "4+Djw+AAA2YFq0q2AumAVpVYCj0AWpW4AbMDZoAAKBh2pl1",
  "Mzg83ukpMTwW1n/oCaJwcIAA/QVCg8FtZ6AbUDOj3KlFJ4NZ/2gKzY4AAWBh2roV", "BSBUFIFQAAAJ46rZ4AAYBh1plV", "BoXoWAAAmQzo9yZRUeC2s//QFUdbNAUA8BiYJlV", "EOBDgAA3YHWpW4AbsC5UGNNE6V/7AiEDZoCgABh2pl1",
  "VBtQAAAJ0KlsAG9A6krLZY4AABh5JlV", "BKlAAArOqgAAJ8JKyqSeDWdoB5wNLY9gAABh5plV", "CVKAABVHVdQAAExBUtgA0EBZaVSTwaztAPSB5bDAAABhXplV", "DXge6SkxPBbWf+gJmC8D44AAikC2UXADQwGKTwaztAPWBjACk0AZRwAvGATAAABg5Ho0",
  "04HxwABFYEAAPaBUVyABooC5lAKTwBe5mgF5QCAXsnT", "GyD44AAi0CeK2s9ANHAYpPBrO0A94GMAKUQBSeOgF5wCAYHoy", "DTwW1noBpIC8K1mAF6QC1K3ADSQFSTwaztAPiBYPBbWegGqQCAUmjx", "NAAD5gWoAGlgLWUApVAFsABpYCAWLmw",
  "2oVyABpoC5lAKVwBax2gF7QCAWKnP", "OFJThsBe8A0nJ7Guh+wHzScmmY6H7AfNJyY9rofsB8sMHBOULAUsgDw10KSnugHyooJniH7G2jABm6Sp1", "2cZPY10P2A9Gb5NMx0P2A9GcnQ2AviATgOB4DBroTluAHoyaZjoewGsQCoJniH7G2jABmZwpU", "DXgk9jXQ9gNTAWOlDYC+YBUFCQTI8GuZ+gH4yaZjoewGswCJniH7G2jABl4IpT",
  "DYvY10PYDVQGQkGuhoAHkPiH7G2jABk3FoS", "bAsCwMWDXYAB7CAAHsLVporcAPYUkIYniGw21ISBm0ll1", "GsMWDXQSrcAPoXpUOAH0LXKXsAH0KljAB9CqAFMYAiCIniGw21ISBm0nlU", "BmJoeDXM/QD+FNDvc1n6Afwpodz2s/QD+FNDtg5n6AfwqoAYAUmkAKZQBSemgF+wCYQRE8Q2G2jABm4nqV",
  "BqZng1zP0A8QWug+W4AeIKYne5rP0A8QUwO57WfoB4gpedsHM/QDxBazAC/oBUsAwAoiqwd7ms9ANegEQRE8Q2G2jABmUmj0", "a4ODXQ0ADzBxMDue1n6AeYIAAEmERE8Q2G2jABl5OoT", "CU2AABVhnGknwa7/AAVYZUnwAAKsMaSfBrr8ABVha6CVbgB6gvSocAPUFrlL2AD1BUsYAPUFUAKawBc8JniGw21ISBm0nlV", "TQ8GuZ+gHuCmZ3uaz9APcFMjwa5n6Ae4KYne5rP0A9wUwO57WfoB7gpedsHM/QD3BazACwMAVLAGAFZ1g73NZ6AbDALnhM8Q2G2jABmUmj1"]

private def bank49 : Array String := #[
  "NnAAAnjGeAACeLg4NdDQAPkHEwO57WfoB8ggAASEEQwSxYwQBj5OoU", "0lcHB4gAfYOJedsHM/QD7Bk+DXfAASMEwSxYwQBjYtnz", "Nooa6GgAfoKJgdz2s/QD9BUUSxYwQBi4uoS", "DaKHiAB/gol52wcz9AP8GxYwQBiWlnx",
  "a12AAeEC1yl7AB4QLkADbQFzKAU7gDYwQBh2snQ", "BowqljAB4wLUADbwFrKAU8gDYwQBh3Mmv", "DXSpPcAPKBjSY4AeUC10KT3ADygX0mOAHlAupNwA3EBbSbgBuIDNJ4vaz9APmcAKewBpPACxEAdCjNOAwQBj6Hp1", "GpmeUHM/QDzgUzPF7WfoB5wKZnhJzP0A84FMzvi1n6AecCecHM9ANzATze1noBuYDNJ4vaz9APRnACn0AUnnoBYmAKjNOAwQBjTlp0",
  "aeUHM9AN1ATxe1noBuoCeEnM9AN1ATvi1noBuoC1mAFioArSeL2s/QD8VJPF7WfoB+LB4vaz0A2qATNOAwQBi0mjz", "BoAAeQtdgAHrAtcpewAesC5AA3cBcygFQIAwczQCxcAdOAwQBiYMnS", "0AAPYQAA9oFSxgA9oFqABvIC1lAKgwBe1mgFjIAuAwQBh3smx", "aAAH0LXYAB7wLXKXsAHvAuQAN7AXMoBUKALWO0AsbAEwQBhWFnQ",
  "byxCtQAN9AWsoBUOALmN0AsdAEwQBhWKmv", "DQADfwFS2ADfwFhrMALHwBAANvgEwQBhWmmO", "BoEC4k7NALIQBwgUQBg1GmN", "GgAWRgCATljM",
  "DQAVHgCSgKAVHkr", "bIgKATmkq", "GoATFjp", "HIDKBGAjADAmAUAwsGHKLoRdDpWKNifxoXrm1",
  "azARgEwBMAMAwWCMKLoRdDpWKNifxn2pl0", "BrMATATBYTBLoRdDpWKNifxnYupT", "BCVGPc2/ABOZvaKgAnMJMdVAAnIAACczBMBwcGGSCLpzQ41WKNifxoYtn1", "RgTBGBnFGAbgiLpRNDpWKNifxo4wp1",
  "CuAe8JgTBYTAhFMByCLpRNDpWKNifxoYMp1", "EJUY66ABMhmIAAmQpgbMAwDBYascZIIunNDpWKNifxn3rm1", "BsJMdVAAmwswBMBMFhMEIunNDpWKNifxnYupU", "bSswBMBMFhMEunNDpWKNifxm4soT",
  "DAAACcvooAAnLYBYFhxYThoRdDpWKNifxnZupV", "aUCYEwDBYCgMcZZoRdDpWKNifxnXrm0", "UQAATxAAATxjCcmO9QAKSzAEwEwWEwQlmnNDpWKNifxnZupV", "2aAACZCqzAEwEwWEwVmnNDpWKNifxm4soU"]

private def bank50 : Array String := #[
  "BrK2AWBYcWFo/CPtWABkXupT", "DWwFYDsDwUI/CPtWABj2KnS", "GtgFgWHFhCPtWABi3soR", "DWwFYDsDwotWABhXKmQ",
  "FwNw/g+CYJoABCTBgwvLGeAABiXMp1", "DRQBgDAxMcA7GeAABh3uo0", "G/gfAmA4JGeAABhXKmT", "aGAoFAmBLB+AABg3NoS",
  "YA2TADMOcWuWxKimOi/+CUmGMF3bjjghwABi4lp1", "GwGAGAwBygAAkiAwBgwHEwBkYBzjghwABiXmpU", "sDQYAxmAMGAwAACk5lgZ4GDAeYwZmAYATEDRTHR4ExAmOOSAABiRAh1", "GlAKAmBKuOSAABh3NoU",
  "1wAAAkwxgDAYDBOSAABhXMoz", "UPgmgAAnPwTBNAAIKCYMGFoQAABhaMp1", "NUPgmgAAmj8EwTQACDgmDBhoQAABhWDp0", "38DX4MwEwHBIQAABg3KmT",
  "aYoYEwGFgwAWrny", "Ch8D6NctiVFMdF/8Ep+CYKIABDQTBgwpCPBIABiXsqV", "38DMB8WuWxKimOi/+CSPwfAmA4JCPBIABh3KmU", "2YJEAASxGCwhJy2JUUx0f/BAIFjjPBIABhYrpT",
  "GzBMBLsFgQxIABg2ply", "34AAAgUCYMGFIABg4MnR", "Pg+CbX6AAjL4z4ABGc4OCwlBB8IAkBjaPp1", "b8HwRgABFFs4v8ABFHODgsFBB8IAkBjWjo0",
  "Gya/QAEcWvUABHF8cAARxnAhB8IAkBi2rnz", "BGlAAIkL4z4ABEhHAfRsVsSopjo//BEhVA4za9bEqKY6P/wRIVwFCiMVTwj4SSgkBl3KmV", "amA+M+AARYWLAwmDYIKA5FPCPhPAkBk4Pp1", "CYGpgPjgACNCWAAAAniwYTAMFIoIPhPAkBkZtn1",
  "DVgWCMAAI8JwPioAAmQ4xYGEoIPhPAkBj3to0", "asCwPjgACIgnAy4xYGEIPhPAkBjYtnz", "MmAOoOTX6AAiYMoAARMF1JQWxKimOj/8ETBGC7txQQTWMgABkXFpV", "BYFhGFAAIqDGAAEVBbOL/AARUFw1xQQbMMgABkWno1"]

private def bank51 : Array String := #[
  "G4BcCMKAARcGMAAIuC2cX+AAi4KKuKGS6xytKQBl2oo1", "EJNfoACMgygABGQXUlBbEqKY6P/wRkEYDAYJ0jJ8GuWxKimOj//wVRnSMnwa5bEqKY6P//BWZ0jJ8GuWxKimOj//wVxFxQwSxytKQBl4upV", "GxhQACNgxgABGwWzi/wAEbBldVgiVxQwSxytKQBlZNo1", "bNsH+AAjoMYUAAjoL4w4ABHQQAAR0GMAYDAYJQwSxytKQBk3MoU",
  "BNtH+AAj4MaUAAj4L404ABHwYUUAAKS2dH+AAj4MwUQACAYCYMGHlDNBytKQBk2DqV", "DXxnwACIQMJKAAFEWzi/wAEQgVcwMwEwHCMnwa5bEqKY6P/8ExBlDNBytKQBkXKmU", "Gya/QAERgWvUABEYF8cAARGBDAmAwsGDNBytKQBj2rnz", "BKk9AARKBpNQAESgYwHzUAATkMCYITctiVFMdH/wQJATCwYUaM0atKQBkaLp1",
  "DZQm5bEqKY6P/wROBlNy2JUUx0P/gicDMD5qAAJojBYQm5bEqKY6P/ggWAscaM0atKQBj1jp0", "2YHxUAATxmDUYNgsJFYM0atKQBjWplz", "NjAACKwL44AAisD8EwAABA8BMGDC0atKQBi4MnS", "a0LMAwWEGuWxKimOj/4IIgLHGatKQBiXrmx",
  "aEFgmCsYxatKQBiXsnQ", "NsDDjCEtKQBh1pmv", "G7AsFFKQBhVImO", "3w4yQBg0llt",
  "G0IATFlM", "BsAUHkr", "+A4DgFwC8CwsJQzJLEnkZxH6nBn3Jm1", "FgFgNgLBYODhrBgxKGZJYkIZxH6nBnYNnV",
  "amArATBsEYAwMGZJYkIZxH6nBm5ro0", "KQAAFJlTAAApKwLgWHhMBhkhJYkIZxH6nBmZro1", "BqqYCsBMGwRgDAw5JYkIZxH6nBmZMn0", "asC4Fh4TAYZJYkIZxH6nBl5Loz",
  "BqwLgWHhMBhYkIZxH6nBlWDny", "NXALAmCkIZxH6nBk2Hlx", "GUA8mAwMJYBgMBwOQRVNekIaRjqnBn4wp1", "NjAGCTADAGBnAMRVNekIaRjqnBnYupU",
  "JTdDUAApMpvdGH4ABSZgMDCWAYDBqA3FNekIaRjqnBm6Qp1", "DVZgMDCWAYDBqA3FNekIaRjqnBm3upU", "3MDMAmAGAwGAwlNekIaRjqnBmXNoT", "MwMwIToAATkmAGB9GLm0x0q/2BGhMBgMIQIpokIaRjqnBm6Np1"]

private def bank52 : Array String := #[
  "BuwbBCdAACaJYBg9zFtmY6Vf7AjwsGDAimiSgsBjWjp0", "bCVAACeJYGpYBMAYcGalWwFhAymiSgsBi3Jmz", "HOAecB7BsEwLAMEYWDiigpHwuEABlXsp1", "ITBMGwGEsAwGE6Rk+DFuaY6Vf/sCsi4oprwuEABk4upV",
  "BuwbBMCwDBGFgq4oprwuEABkZMo1", "BuYEwTBMCwGAwGEoprwuEABj3NoU", "BsFhYQooAAUmwcHuYttDHSr/YEbBYMGBFFNAuEABj2jqV", "G2EJKAAFEdgVuC4DCMnwYtzTHSr/2BOhM1KtgLaBlFNAuEABjXJm0",
  "Ddg2DMAYFgDAsGFNAuEABi2Lnz", "Ng8PDYDB81AAE5cBgYuaYAIhA8SaU0SEABjVjp1", "G3BGD5MW5pjpV/7Amj8EZPgxbmmOlX/sCaPwXAYRk+DFuaY6Vf+wJmCZqVbAXMDaU0SEABi3Jm0", "G7A+KgACeOwazAMC0ALqBUWU0SEABiWHlz",
  "2wsPgcHwYtzTHSr/YETgWDBi0SEABh4NnS", "G+GwGDgMCQvGSEABhXrmR", "bwEFGMZSEABhWpnQ", "3wYoMCEEABg1nmP",
  "G6DBmpVsBfwMAVJmu", "GsIAVIkt", "vAOGAywDgsOOMws1YeynDXhk6Pp1", "NLwDhgMsA4LDgws1YeynDXhk3IoU",
  "G9gKwHwdgeEwPEANx1YeynDXhkXKnz", "GNhgDBgMw6YDGCxgGDcs1bxinDXhlXlp1", "SYBgYB7GBMAwAAAJomBh2DlmrBinDXhk5un1", "bLAYMBzBYGD4GAAJ4sMfFmrBinDXhkXuoU",
  "GywGDAcwWBgSsMfGrBinDXhj4Onz", "buBuA4DAtAC0QFoLBinDXhjWHly", "D4Pg0NBMCYIAEpmBzwlgzw3Xhk2Lp1", "HwfBYWBwDBrwTAYSgglgzw3Xhk6Mp1",
  "DUwEwDgOC8AAACWIYAglgzw3XhkZrmU", "NWBYFBQyAAACRCMAlgzw3Xhj1omT", "DYNgmCYBgWDwjAwPhLBlgTXhlZtqV", "GuG4YwDBWBMEACVDGAPhLBlgTXhk2Lp0"]

private def bank53 : Array String := #[
  "LgLgVBUBQXBSAAApNgjnhNaVoyPHhl2FqV", "1UuALgCgKAAACQg3hNaVoyPHhlVlmU", "HQdBYWB4EwQAJGD4TAycCABSXPCa0rRUGHhl1op1", "2TAYAJKDKLIYAJKCvALwHgAABJQfCa0rRUGHhlVnmU",
  "dAMAwVgAAAScFYAAACkgAAFMVHh9rStGQHhl5LmV", "GmBhcEwQAJSCEDgMDJwIAFEWTgQAKEPh9rStGQHhlYrp0", "Bk4EACksjKfCABSTAwuCYIAErBcBgZOBAApiycCABRhc8JrStGQHhlWLp1", "1WMmAACiJgYXAAABLQXAYCWl8JrStGQHhk5rmU",
  "bIEACXgyjCABLwdwNwHAYFoAXeAuKJrStGQHhkWHlz", "G7gbgLgBCuFhWFrStGQHhj4pmy", "N6DoGgo4uLStGQHhjWJmx", "NWBMBwGBwgBtQKtGQHhi3qnQ",
  "GuCwUOEANuBGQHhh1JnP", "bMFAABuQPhgzFlO", "HAcFwTBMAYBYFgYGQlkvAsBkZlqV", "24LgRgLYC2AjAGQlkvAsBj2Lp0",
  "o6MYLvMy2EskAsBj5mqV", "BMBMCYNg2BgwtY0WwlkvAsBkZnqV", "JgmAsDQwAwAAACmLYEYAwRiwlkvAsBj6Mp1", "2wsDgGAYCV4JgMKwlkvAsBjXsp0",
  "BAEFhkGQfAoREANHAVLaekAsBjYKo1", "GwbBMEwLAYRkYAAKyxYOClhBkkAsBj4wpV", "bBsGzBMCwGCrFg4KWEskAsBjZQo1", "acBwXgEpMATABgWEskAsBi5rmU",
  "NUFDICwCwBgEskAsBiXrmT", "aMBYBYCYFhAQA1EBskAsBh4qoS", "BpgcBwLBxAQA1MBkAsBhVGoR", "NngeAAA1UBsBgzFlQ",
  "BjAGYZjAGGBkch2GcWChiGYoBABj6Sp1", "GmMAZhmMAYYGR2GcWChiGYoBABj5Jp0", "aGByGGBnBbBYRiGYoBABjYvpT", "BgHOAABORgxgyg48Lw4rPKGYoBABj3up1"]

private def bank54 : Array String := #[
  "BswAAAJoqHMDg4HAMBgagcgBABi4tpU", "DdZQPgeCUDwi+IAckCxFAcgBABh4jnz", "XAXAsDgPA8JgMJAkBowBiXroV", "0sAsBeAuCYJgkBowBh1nmU",
  "BmBmAMBQcwVgLAGBYSAI4BABiWLoV", "bmBmAMChzBWAsAYFgI4BABh4LmU", "GwbAYWFwAAAFJcBgZARAApjxIEgBABh3roV", "BuwbAYK2FwOAwEvEgBABhXrmU",
  "BtwctwHAYMGEgBABhZNoz", "boaCgxjEgBABhXtoy", "BqoAwNAqAYNEANzARABg1Jmx", "CkZGIAjM4yMQBGeLicTSUOYEAgUxkYgCMyQAtqAdKAABhYopU",
  "HAWAWAcFhxKeAABSTCQCKAABh4vp1", "BvYEwfB8HYHg2RgAI4qiKAABhYqpU", "Fg881gzCYDCYPBySxw0ABi5lqV", "NQPg+DUDwYk+IAcKAsWuSWKAABiZDn1",
  "DZgjAjAmAYDCU8AACjDYSWKAABh5Rp0", "JglPAAApMYEYEwDAYSngAAUobBRQKAABh5Rp1", "2YFYwIwJgGAw5bBQKAABhZxpU", "BSbCYJgsDCU8AAClCxKeAABQQeLAKAABhYvp1",
  "arYTBMFgYcrBi8KAABg4vpU", "DUwBgWBYEwHBsTAARcGIgBokAqAABg5Koz", "DVgMHBwWBsTAARkGIgBosAqAABg1qoy", "G0TXGAAjYNi0AAGjQCATFlR",
  "04BgGBaAFzwDsKAWHlw", "N44iDIAAcyAgBKeANFMdHgSngCARAhv", "BrAABpMAgAXTALYKAWoku", "G4VAoAF1QCAUDkt",
  "DVoAXXAMATmls", "bZAsAUGjr", "GOYJguBwoGCw+CQJQkM/4eUZZSABJaRp1", "NY5gmC4HCgYOCQJQkM/4eUZZSABJYnp0"]

private def bank55 : Array String := #[
  "Bph7gbgGgDAcEVFMdH4F4igCPKhsCwBj4Hoz", "Fh2HcEwcQnHgABOZgsFBHBsCwBjaRp1", "2w7gmDiMsAAE0ZgsFBHBsCwBjYOpU", "DS4AuAJgLDXBHBsCwBi4Moz",
  "SYByYBmGmwodgYThgiP4bAkIBlYnp1", "BowYwZYAAACaIYBgAAAmwhgDA4oI/hsCwBkZwo1", "BphmGcEZYAAJ4jAxGWAACdCMBgoI/hsCwBj4wpU", "BphmGcBKMDHKMBgI/hsCwBjZQoz",
  "Bs4E4EYBgYY/hsCwBi4soS", "DagqCYGGBsCwBh2FoR", "DcwMwFgGCwBg1pmQ", "4OBgxsZwcYwoMKCeABQBiYspV",
  "a2AjAPBvBlwGwQEACCJwCeABQBh5roU", "a8CYEhmgeEBAAhioeABQBhXLoT", "34FwFwPCwSYsWI/AsYFQBg2Goy", "YHBgHBgHagIwBrBYIYlo/QABi3HqV",
  "NBgMRgDEYA6QKwLQJglo/QABiYNnU", "BsMBwwHx1Bo/QABh0Gjz", "QwHSExoAgIK4C4CwGFggwWfYSzQABjZxqV", "TATAnAnAdMYABNEmA2DbLNDQABiaQp1",
  "1YFgqCoHTGAATxLA8LNDQABh4Ip0", "NVgFYBzxgAEyEl8NDQABhVmoT", "CKA4oDsJgsLOCgwrLHgABh6Qp1", "DYoDigOwmCwOCgwrLHgABh4Lp0",
  "2wsJwICABDQdbHgABhXroT", "XaoGAAAnNFwXBRxYcKWKAKABiYtn1", "NA0EwTA54MAArO1ApZYAABh0Gj1", "G2FgAAAni54wACeM4CwQEACAwIAACdDZYAABhZroU",
  "bxwS1A4QEACBQPLYAABg3LoT", "3MDMBYAAAgcCMHi4AYpmS", "3YNgcAAAgkCYIAUomR", "3UDUBwWFXABYoCAUmlw"]

private def bank56 : Array String := #[
  "OAsAsDwOAMCYMcMsSQA0BjYlp1", "0mAPAPARgCYD4LgMsSQA0Bi4rpU", "FhMEwOFhKeAABSXgGDJwzSQA0Bi5Rp1", "NsJgmBwsFXgGDIzSQA0BiZxpU",
  "NjAuC4LwIwFgODSQA0Bh5Loz", "2YNDQyCYHCQA0BhVpoy", "NUOQOQHBQ0Bgzmlx", "4DDgOYLs8DcFHHsYGKABj3rpV",
  "3cAJgDsAmANYAwFgLA3HsYGKABjZuo0", "DegCwD4CwDcBgcHsYGKABi3Foz", "FuBhFgGxFgG4TA4KJEYYGKABj3Fo1", "TBc4AAE0RgssAuA6TEgCEg6osYYGKABjaLp1",
  "bYXOAABPEws4DQNQsYYGKABi1mp0", "GkpgaBmBoGAAENBAABHhXABcICYYGKABiXmlz", "JgXdQZgGBYCYwJgJAEPBgEAEPB0YYoIKABjVpoV", "bKBygZgAAAmiYAABAIEAAETBXABcoCYYoIKABi4Gl0",
  "GoBhzBb5SAAJ42qBUE5QIAJ46MezgKABjXrpV", "aYKgAAJkLICIAFEQAAgUCAACLgrgAukBMezgKABi5Gl0", "SngAAUkAAApLAAABTEAABNhYZARAApiAAEDgQAARkFcAF1gJhjgKABiaGl1", "DZTwAAKIqsEoAACdCwAAEEgQAARsFcAF2gJhjgKABiWGl0",
  "bWA4VgcqwWEwWBjgKABh5Nnz", "BtwUXA4cWHDgKABhWrny", "aMG4AwHA5RTHR+BeYDoKABg2nnR", "DADA8DwDwDA4HPYABGTDxigwWABi2rn1",
  "N/A/AbFzgAIo5gZgeC4EAACKJigwWABiWqnU", "NgNgLBWBWBYTA57AAI4yMUeCaABjXNn1", "0wMCMjAACFwIAAIpArgAvsBMUeCaABi3Gl0", "BsBsBYKwKwHPDAAKTYTA57AAIsNh4xR54ABi3Nn1",
  "1sBsBYKwKwFbCYAAARobAxR54ABiXtnU", "HgeBwuAAAApNwOeGAAUYeLBz2AAR4ePGKPAABiWrn1", "GvA8DhcCtwUvFgAACIg8GKPAABh2rnU", "DRg3A3AdFgAETBGA4IqKY6PwLCgGIIAIzAqPAABhZHoz"]

private def bank57 : Array String := #[
  "aYdB0DosAAioJhFRTHR+BYcAxBABGoGyjONhcMliBmVHoy", "a57AAIuC4tQXCpUUx0fgWJAKjONhcMliBl0Gjx", "DbguCYBwWSopjo/AsWATONhcMliBlWIkw", "a8DhsFsENhcMliBkXKmv",
  "NkKPC8BcMliBjVFmu", "b8DAAFkQCMliBiSjlN", "bJUUx0fgWTANiBhVoks", "dgRgdgDBGAsEwBgDBH6yWivA0BkXtqV",
  "30CUD0D4JQHg4mHqKY6H4GIvQAYj6yWivA0Bj2jn1", "BMC4EwIwNuCwmA4PWS0UA0BjaLm1", "asGgsEwaHFgoWS0UA0Bi3rm0", "GzAMEwJgGHEDFUlH4FnQC4S0UA0BiYpoT",
  "DZgGBMAw4cGHSrYCz4B0UA0Bh3KmS", "DTCwWBgiBiqSj8C0IBUA0BhUmoR", "2YeBKimOj8C0YB0Bg1Ikw", "uBMCYAwGCYHDaLkY6VP2BCZGKpKPwLSgFw00sIIKABjaJpV",
  "NaCwWAwYWAiRiqSj8C04Bo0sIIKABi1JpU", "NGDcBwOBwMHKKY6PwLUgFQsIIKABiWHnT", "NSCSBrlsMdKn7AgQqCVFMdH4FqwCIIKABh1Iky", "DBuA4HBuA4OlIABKTCSimOj8C1oBpIoAIMLhxwjgABi6HpV",
  "aYdBQodBQ6UgAEkWJKKY6PwLXgFxwjgABiTmpU", "a2MHLYY6Vb9gSxoRa5bDHSrfsCWLXLYY6VP2BDhUEqKY6PwLYgFwjgABh1Ikz", "a6MgAEiEYCUwAACAgpUUx0fgWzAIjgABhUGjy", "DfAYPAwa5bDHSp+wIGDww6VbAW1ALgABg3KmR",
  "DRg8Jg4UVcAFtwCAWmlw", "DcgSBiAAYcCwAEg8AMwx0q7AYcCUx0eBIPACARAhv", "BogwQw6VbAW7AMAVJmO", "NsCFwAW9AMATmlt",
  "QHAYcBnBnBzAQoOK8RJeJcqoTH6BoZqqV", "BswTBOBzgahNRTHR+BcEAq8RJeJcqoTH6Bn5Hp0", "2DYBgGBgwgAACktY9yVFMdAe/BSbBQRJeJcqoTH6BnaSp1", "N2DYBgGBgwlbBQRJeJcqoTH6BnZGp0"]

private def bank58 : Array String := #[
  "NmCYFgWBsAMBi0eJaw0BjYwpT", "nAAAnPQdAUBQceF4cQgeJaw0BjaRp1", "aAAAmjYWDg4PAMGQgeJaw0BjYLpU", "3X4PgeB4OJiKimOh+BmwMUAGbA+Jaw0Bi4Doz",
  "mCYFgWBsAMBic0+gJaw0BkZQo1", "G2Fg4ODwDBkKmlAJaw0BkYLo1", "NVmCYFgWCE5cAAJ4tgBgMTmlAJaw0Bj5wpV", "NjPAABMh+D4HgeCYmopjofgYGAsU0AGBgOlAJaw0BjZDp0",
  "UmMmAACkxngAAmwhAEEhIEWTUUx0PwMFAcpoAMFAVAJaw0Bi6Dp1", "GqxngAAnQhAEEhIEWTUUx0PwMHAcpoAMHAVAJaw0Bi4jp0", "BsZYAAJ8PKkHHDDEAAwkBSopjofgYSAgBIxADYUx0eBIxACJaw0BiRAhz", "GxgRgXgXgLAcEJaw0BiYroS",
  "BswTBkGQOCgJaw0BiVjoR", "GqCg4OFaw0Bhzmlw", "Bvh4AAGnApUUx0fgXjAKVFMdD8DEQGw0BhXIkv", "GiAABqQKVFMdH4F5QClRTHQ/AxMB0Bg2Iku",
  "FoMAYdAHsAwTBRmAoDGhLwqCps1gIBlXqm1", "NBgPagDmCYGAwMAA1oHwqCps1gIBk1ok0", "G7B4HA4cPUUx0fgXrALyAB2IqCps1gIBkWnnz", "GGLgmC4O4MAA2IFTwqeUo1gIBlVok1",
  "BcFweGnAcFhsFsFhKeFQUo1gIBk5Qo1", "bsHgcDgAAAnixoMACePD1FMdH4F8QC8gAdQ+FQUo1gIBkZnn0", "N8BBQoJSHqKY6PwL5gF5AA7hFQUo1gIBj2Hnz", "0QUFDjwvDiUo1gIBi4Ooy",
  "DAkoAYwZQdYFYEhAAJSmAGB0Fh4yQKMoUIBkYPpV", "DVQFQLAYDAMDUGskAN6BUygA3oEyQKMoUIBj1JmU", "DTgcFgGDh6imOj8C/YBeQAOcGQKMoUIBjZHnz", "CYCYAwPBMBwGDRADQQFhhRxQKMoUIBkZKm1",
  "CwLBphIWCgw0QA0MBzFNAKMoUIBj4qm1", "NAAATxjLAABPE4HBYBg4eopjo/AsBAF5AA7QdAKMoUIBjZnn0", "BpKoUOBgQ9RTHR+BYGALyAB3gqMoUIBi4nnz", "Dj4xDzYYuuA7u2PRwUKMbgIBkZvqV"]

private def bank59 : Array String := #[
  "BohuHgR1wHXAdDhmCYihgSABiXnp0", "Bvg4GDhuGm9RTHR+BYSALyABxQKhgSABh4nnz", "C+g6gAAATk0A0CwtgsKRfSASABi5wo1", "NjPAABNGKA4wIwDAwxfSASABiYup0",
  "B4caMAAFJ4w4DgGBgYDDQfSASABi5xqV", "IyYAAKIgAAFEYzwAATIdjAjAMDDPPSASABiaOp1", "BsZMAAFMdYzwAATYZgmBhhPSASABh3up0", "2MsAAE6GlAAAkECYFgFgGgSASABhVpnT",
  "BGAAAAkMCMBcAXAVgAAAJycEgTH4AABi5LnV", "JgaAABIoEwNANAuAAABNFQkCYwAABiYrnV", "GlgFgWwbAyYMACcgiYwAABh0op0", "BIDMBBwocNwyg3qKY6PwLHQBeQAOyBcEowAABiZHn1",
  "BowGBYBYEwgAE2FkwYAE9BVlOgA2MBEowAABh5Jp0", "pMZMAAFJGAwLALAmEAAnQsmDAAn4IAABTGk6ADZQGQowAABh6Jp1", "NVMGDgOCYQACfCyYMACYQJKt6ZlMdH+Bs4CowAABhYpp0", "DZgmCEVjQYAExgRhQADaQEwAABg1okz",
  "b4TCvA8HEw+CimOj+BhUAsUEAGFQCAYjoS", "GiEhIEWPgopjo/gYXAOUEAGFwCAXDoR", "3EgYYgAGGQC9KimOj+BhkAgBKBADYUx0eBKBACARAhw", "bISEAUGjv",
  "IJUUx0fwMOgF6VFMdH8DDoBclRTHR/Aw6AWpUUx0fwMOgFiVFMdH8DDoBAAHFgKVFMdH4Fl4AmsBHhiUGjw", "zDAyNQoMCgyg6KKY6PwLMQBoQAONARGFeUdzgIBk1HqV", "DSOoBgOQDOQDAAHHgKVFMdH4FmYAmFeUdzgIBkUGj0", "BgqCYEoDSgNKimOj8CzUAVGFeUfQgIBk0Gj1",
  "CMCMA8DPA1gAAAKIvdCAHsKjCveV/AIBk3rnV", "TBMGpBpBuAAABTF7oQA+hVUYV5R/AIBkZrnV", "BvwTBTAS/B/BgAB/CAAb+ApUUx0fgWdgCYV5R/AIBj5Ik0", "DZgSBINAMDwGCV5R/AIBjYPoz",
  "BthWAQYQYAAeYIABoMApUUx0fgWfgD5R/AIBi3Iky", "ZwHOBmCwOAwYwfHSEvOaUdzgIBk0lqV", "BWBnMFMG8fGAAHuCAAaHAKVFMdH4FoYAy85pR/AIBkaIk1", "DbgTsKwIyMAAPkEAA0SAUqKY6PwLRQB85pR/AIBj3Ik0"]

private def bank60 : Array String := #[
  "04M4NYOgeCAH2DoOaAABhYLnz", "lAqQDqQDAAATlMALANoHuhAD9BW6QAP0FRkgCSABi1pnV", "bPgHPgHMFR1gAAB/ggAGjwClRTHR+BaWAJkgCSABiXIk0", "l4A5eANYBgfRrEqKY6P/A8IEAAdSApUUx0fgWmgCoyQLHgBi0Gj1",
  "T4Bz4BzBTAAAAUR2sAAAPGBAANJgFKimOj8C08AVGSBYABiaIk1", "BtEB0QHYVhrcAAAeUCAAaVAKVFMdH4FqIAmSBYABh2ok0", "BGBGBcHGwBxsAawFA90IAecCrzKB4ABi3rnV", "DZgmBYOPjAAD0gQADTIBSopjo/AtVAHzKB4ABiZok0",
  "FJlPAAApNhWDgRkYAAesCAAabAKVFMdH4Fq4AmKB4ABh6Ik1", "BqthWDgRkYAAe0CAAadAKVFMdH4FrIAmKB4ABh5Ik0", "E0/AwAAAKMKkBhAw1kgBp8ApHoxQAABiVJmV", "BrGgMACs0BAAKIsoBgAUoQwLgGCUQxQAABiZPqV",
  "BKbAAArO0gAAkECrQEAApiygGABThGDQMIQxQAABh3sqV", "BoAAEhgSVjQMACggiKsHQPBAD6gdAxQAABhYLn0", "GgAASKB0U4DgsNgtgsJQAABg5Qoz", "acKoKHHheHEAYOoy",
  "a8DwcTDkwwgCGQLEEAGVQCAXjoR", "Um5iVFMdH/gf0CMEpuYlRTHR/4H9Axm5iVFMdH/gf0DCbmJUUx0f+B/QL5uYlRTHR/4H9AjA2bmJUUx0f+B/QLWSAGrQC4EUsagwBj1HmU", "GzBMFoAAB/wIABq8ApUUx0fgW1gCYKCgwBiXIkz", "Um1iVFMdH/geCAjBKbWJUUx0f+B4IDGbWJUUx0f+B4IDCbWJUUx0f+B4IC+bWJUUx0f+B4IDNrEqKY6H/A8EBGBrJADWIBcCKW1YwBj1HmU",
  "FIvdPsAApjF7pNgAFMXuiWAAUxnPGAATRAAATR0AAPDAQADWYBSopjo/AtvAFRhYAwBiZok0", "bYWE54wACeOoAAeKAgAGtQClRTHR+BbiAJhYAwBh2okz", "YOG4YAAI0NhMBwPBADxwEwMCMFCXgBjWLn1", "NMGg2g3PYABHhTAOAsBrErm5RTHRD/wUoWLdNKimOiF/goQiMFCXgBi1pnU",
  "wGBMBMA4CwHUDAAKSwyL3LpNKimOjt/gowvcszGyOmjfWBThFIIw8HgBjZJqV", "GNMFgWBQOB1AwACiOMi9y6TSopjo7f4KULZpoUx0f4GvQDIIw8HgBi4pqV", "NmCYJzwwACmOrFzSopjogf4KcIABr8ApUUx0fgW9gCIw8HgBiWok0", "DAYEwFgLALAoBAAUmbF62OpNKimOjv/gooMqUAGwQCKQRgoSABjZJqV",
  "MaYLA4HAcFAIACiM2L1sdSaVFMdHf/BRwXTTQpjo/wNhgGQRgoSABi4pqV", "bMEwWrGgYAFMWscuaVFMdEP/BSQQADYoBSopjo/AuBAERgoSABiXIk0", "BMEwTnhgAFJAAAKSAAAUIWNAwAKELYvcyi5pUUx0d/8FLBAANjgFKimOj8C4MAZBGHgABiaIk1", "G2FhOeGAAURVZQAA9kBAANkgFKimOj8C4UARGHgABh2Ik0"]

private def bank61 : Array String := #[
  "bUFQDAxoMACbguKAAORgFKimOj8C4cAfC9GT+ahnTH10Ipp0Gjz", "BoAAIjAuewACIwLwPBxMOTDCAINgLFBABncAtRI/OhKmetBChJYjoS", "aULISBFjkwwgCDoDlBABnkAtRI/OhKmetBChJXDoR", "DUgSBhiAAZ7AL4KAEuMANhTHR4EuMAJI/OhKmetBChIRAhw",
  "DXBwjBQABysArgAuPAG/OhKmetBChHXGlv", "2ihaBVwAXIgDOhKmetBChGUmlu", "Da4FAAuTAEABgCAJKmetBChFWFlN", "0AC5UAQMBWetBChD0llM",
  "2XAVF0IpiTljL", "aUx0eBLvACIphTEiq", "FgFgAcAaYEoEwDAp5gKkwzxoBABi4Kn1", "NLALAlA1QEwEwGsMBSKmmApEzxoBABiWKm0",
  "BMCTAOTAPwTAAAAKTozxYDABi2Lm1", "YHkQB5EAcwdrBuB6AAAURawwFEOjPHgABiWFm1", "G1gVgWGqmGAphmBRAKYTPHgABh3olU", "2YO6wIwNwPAsYPHgABhZHnT",
  "bYd3BMHQkFmHgABgzlnS", "WAWADgGDgGAABKUwJgGBTygWBABi2qn1", "BYBYCoCoGhqYCYDWGAowVNMBRgqeEABABiWKm1", "ahgGhgGsFYFYDgeBMAweEABABh5nnU",
  "DUYDcLguChILAwEABABhYnnT", "EwchzB3YFBxKNKEAJMOUGHKaAABiYqqV", "BtvB3KA0Eo0AASoVgKDHKaAABh4Oo0", "LDgMOA40YAAKTecwOA2OEAEABi3NqV",
  "1NMBMCwTAAATIWsMBXg0aOEAEABiXMm1", "BWBGTAABTEAAApisFYGuB4EwDBo4wAABh6HnV", "DbgjJgAAoQkrhcFCQWBg4wAABhWnnU", "NkQABJwZRoAAk4NhyqYYCigXCYFEAooEwAABg3olT",
  "BsipgTgLAYDApMLAUcCAYpoS", "asFQODBgpMLAUkCAXpoR", "GqSywFLAqgTAAVokw", "N4UwwFNA0WCiAU0CAWolP"]

private def bank62 : Array String := #[
  "QwHDAaMB2obE4GsHnmxOBuGOFgABiYvqV", "G0YB0YBpQHnYUWDFGGOFgABh3qo0", "GjwHOAxuBgMElthogH4uFgABhZNoT", "aSB1BQwYOFgABg3NoS",
  "3YFgWCwMFPMBVwNgABg2Knx", "amAmApLbAVkCAWJmw", "7gMMD7gP4NhjZgNwxg087cs9IijwaBkZyqV", "NZgNw2YDsCAwPhizs9IijwaBj5Op0",
  "NDA+AwPQWBYM9IijwaBjXFpT", "G1gLBWAcBwTBIijwaBi1nnS", "DA0DwPA8DwaAYDg0klInhQaBkXMp1", "CwrAWCsBYAAAJIjgDgTBukkpEUAaBj5nnV",
  "boWoWsCwJkGAH2DIQACWMkpEUAaBjWLpU", "24HC4HAAACRCUBQWEpEUAaBizmnT", "BtYCwVgMqwJUGAH+CthgKLAZEUAaBiWHly", "2wUwwFGgKVBgB4QIAAQUGYFEAo0BUAaBhXolR",
  "2wUllgKPAXFmBSaAUeA6Bg2okw", "3hTDAUiApUGAHlA2CiAUiA6Bg0olP", "LgfB8HBwaDhuGmgYAfPlLDQu07gBk2nqV", "DeODgPgFwEqDAD0QAA9EwbDQu07gBk2Fm0",
  "GMAxDGDNA0Ng2BNAwA9YGgIABSbGDYaFQ7gBk2LqV", "NWgPQPQDYDYFUqDAD2gQAA9oFbDAUyAmDYaFQ7gBkWHl0", "ChgD48MA8MAwwPwhgMMDTQMAPYfGDYaEQfgBk2mqV", "NYYA1QAwO4HBKgwA+hAAD6FrDAU6AmDYaEQfgBkWLm0",
  "BXAZcBlwHWAsCVBgB8wIAAfMCthgKfAfGDYaEwngBk2Hl1", "GYCYCYBhMGgAAFEUqDADxBAADxBawwFQgIAABQh8YNhoVHgBkaMm1", "N2BYFgYsNUqDADzBAADzBawwFRgLKYNhoVHgBj3Mm0", "amBcEEqTAD1BTAmAYFQMBUoCNhoVHgBjZKoT",
  "lNgAAVUGcaSfBKvwwBVQZUnwAAKqDGknwSq8MAVUFwxwNKgwA9wQAA9wXBNDQu07gBk2Fm1", "BaA9AWgPQDYDYNSoMAP6BAAD+gVsMBVIC4JoaFQ7gBkWHl1", "DUBUDUBUC4HBKgwA+wQAA+wWsMBVYC4JoaEQfgBkWLm1", "DYFg2BYGLDUqDAD9BAAD9BawwFWgKrgmhoVHgBj3Mm1"]

private def bank63 : Array String := #[
  "bOAABNhjPAABNhTAuCCVJgB/gpgTAMCoGAq8BEtwgAaBi5KoU", "G0qYFwPQADwgUwJgGBSX2ArEBtwgAaBiYpnz", "asGhBKkwA8YFYLAwVAwFZgIgAaBhYqoS", "1YNB6AAeUCsFgpL7AVqA6Bg0mnx",
  "dAdAdAdBmBmA4gFbgIjfHg0TABjzmnV", "GwDwPA8DwKAoDg0RvjwDABi1nnV", "TgHBOAcGwLAsCZhgB6wOiNDwDABiaNp1", "DagUKgUPBwcEzDAD2gdDwDABh2mp0",
  "bcDhcDglQYAe8CAAHvAtYYCvwHwDABhWLmz", "DoOj6Do+OCBDEPJPPCwDgBiZuqV", "DXwPw3wPw9DYNgzwUCjgBiXFp0", "mGgH4LBJKkwA+oFYKwMFSMBQUAyeDlHaABjXqpV",
  "3oKgUFBMCCVJgB9wKYBgB9wMwDB4O0aABiWqoU", "DiElAACkvlGCVPDAFJAAAKTGT4JU8MAUkAABNhSoMAPyBAAD8gWsMBQkAgAAFMfBQaABh6Mm1", "BvEJKAAFEXyjBKnhgCiKoAACdClQYAfsCAAH7AtYYChYBJfBQaABh3sm0", "DawFgrAWA4DgmBQaABhVnnT",
  "VAoVAoTBAATEFYFgTMMAPjAZhAAJzIGAABhaLp1", "BtQKFQKEwQAEzBWBMwwA+UBmEAAmjIGAABhVpp0", "DawFgrAWDVRUqDAD5wEAAPnAVsMBRMAmAABg2Hlz", "NsEqDADxQFTDAUVAKVBgB9ICAACIQMwKIBRUAmAABg4IlS",
  "NsAAA8cBUllgKLgEAAPrARhZgUmgFFwCAXokx", "N4SoMAPJAVMMBRkApUGAH2gNgogFGQCAUolQ", "DeCwVSWWAo2AbwWwUmgFGwCAVIkv", "Ddg2AAFHQCAVmju",
  "DgkOwI1g4WBMwVIwFHwDoIKDo/E1kkIBm1HpV", "G3B8F3AoPIAHI8WBgIKDo/E1kkIBmVnn0", "DawOwLVArAqAAAdjMBQKDo/E1kkIBl0nlz", "BshuEwKIBSUAqDo/E1kkIBl3IlS",
  "2wokAgc2gAcwjo/E1kkIBlXMmx", "N0FJZYClIB4mA/E1kkIBkVokw", "CMB2HdwODyAB3DQ0FgYKCqMfxiNVGkIBnZnn1", "bMHaoFYCwTAUDiqMfxiNVGkIBnUnl0"]

private def bank64 : Array String := #[
  "DUYDsO4HB5AA4waJCwYtbhC3gBjYHnz", "BsoGmAAAECFYGsMBTEAqS2wFMQDbhC3gBi2Jmy", "YGsHEwYJAGAAEGHcDAAAlLWGApmAXNoAHOCIp5rcIWABkWFm1", "NOBiBAAQoTgDQDMHQIgHSCp5rcIWABj4uoU",
  "sCwcAwGAAEOGQAAAli1hgKbgFzaAB1goooNbnkWABkXsm1", "oQAAURpOgAAoicDECAAgIJwbcBg6BEA7QVFBrcIWABj4uoV", "N1zATAuC4JBAASYVgYGBSZWAp2AVBrcIWABjZppU", "BuwLBoaEggAJULhhgpMrAU9AJrcIWABi4ppT",
  "DewOg5VJZYCn4BaCYLcIWABiVoky", "3IEABCQVDQYdAiAcUCIWABhXKoR", "BqwWKsDmGAqGAXEADjgVOMBUMA2ABg2KnQ", "MDImCYHDgwYocUE0s4ABjYrp1",
  "NImCYHDgwYoUE0s4ABi4PpU", "PDwAAAKSsFwXBFAAIYpgMDAqJgKkgExTws4ABi5qo1", "N8FUwLguBcHpVnAECFYGBgUmFgKlgFTws4ABiZJoU", "GiDhoaEUAAgwrBhgqJgKmgHws4ABh4Koz",
  "1YNDQXB6VZwBChcMMFJhYCp4Bs4ABhYpoS", "aAAEOFrmAAhwqYYCqIBcJgs4ABhXolR", "GrelUcAQEFbXPSruAICCpLLAVTANwTA4ABg1okw", "BYXZDgYWFAQAgYLqEQDsgbLWCvHgBjXKqV",
  "0weBNPgAAIKC5hgKrgFxAA7YFjn8ADtgbWCvHgBi3snU", "G1gVgKgLBMBQWCvHgBiUnlz", "LzQDzQDWC5ggAJy4MGCkzsBVsAusFWDABi6Jp1", "CwVgVgKgaAAOBAZgKCQ6wV4ABi0nl1",
  "DdID0gNYNDQmCAAni4YYKTOwFXwC6wV4ABiZJp0", "DawKwCVSWWArCAWgmCwV4ABh1okz", "DawKwHkADhwFwAACAgzA55EA4cBV4ABhXHny", "Bd5BkDXDAASlrDAVlAKktsBWUAmGWDjXgBjWJm1",
  "BoQBBdgABAoFxAA4sBY7AAcWAmWDjXgBi2LnU", "MHgeAAACWPAAABSQAAgcC4gAcaAxY5wAIHA6MMcUHgBjYsnV", "xISGgAASISAAACiIAAQSBcwwFawC4gAceApoywUHgBi4MnV", "2sCsBUDVYJgKAywUHgBiUnl0"]

private def bank65 : Array String := #[
  "sHgeAAACVCwAAEGgWuBgAKS5hgK3gGbHDgASoZCJZ4QHoIBk5snV", "DjZCQAAAlw4AAEHgWuBgAKIuYYCuIBcQAOVAUkZZ4QHoIBkZMnV", "sFYFYCoDXAYACs6AAOXAZgKCRlnlBoIBj0nl1", "NrArAa4GAAoQkqkssBXUAtBMBlnlBoIBjVok0",
  "NrArAAAAkoLXDAASUF5AA5sBcAAAgUDMDFnlBoIBi5Hnz", "24LgcV5AA50BoAACBwNhnlBoIBiWnny", "DQAAgkCAAEMgWuYACGQKmGAr2AXCYFEAr2AVBoIBh4IlR", "1YXYVTDAV9ANFgogFfQDoIBhWolQ",
  "wwBsSYBmEmAZwcDAw4oIYnjQaBkYnp1", "GsSYBmEmAZwcDAwoIYnjQaBj4HpU", "EwTAAAAUkw3AwzAYHRIgHTgJiignjQaBj5uo1", "GzAqYbgYZgMDmwogHUgKignjQaBjZNoU",
  "NsGOhjYMHRIgHVgKgnjQaBi4Ooz", "BrHQxsGDmwogHWgInjQaBiYtoS", "NTATAcQAOvAVOMBQWAPjQaBh2KnR", "DDwA8PADnAMBg8Z4o7CAaBkXtoV",
  "DEgDxIA6g2i2DBzYUQDswHxnkrCAaBj6NoV", "3MDMAwsAAARxcwwFCIAuIAHagLHP4AHagJnkrCAaBjXsnU", "Ng2BgAAApPC3hEAFJAABEhcwwFCYAuIAHbgOGeS0AaBi6MnV", "3YNgYV4AABFhcwwFCoAuIAHcgOGeS0AaBi2LnU",
  "2YEwLgiQACNCmAuKVRwBCwRgVEwFC4A+S0AaBiZKoz", "2wWDQiQACPCsC4pVHAENBVEwFDIAy0AaBh1Goy", "NW9Ko4Ah4IipUDAEPBmBRAKGwB0AaBhUolR", "DUwPBMBzaABwEAqS2wFDoA6Bg2Jmw",
  "DYDYA2A2CSyIBwMAnklS46AgMCeS4iAgMCmQMAQGBVSxTUjwsBkaLpV", "3wPAPA8JLIgHBQCeSVLjoCBQJ5LiICBQKZAwBAoFSxTUjwsBj5rpV", "DdgNgDYDYHkADg4BW9Ko4AgcCt8QAQOBkdL1x0BA4GxTUjwsBjZnn0", "3wPAPA8HkADhIBW9Ko4AgkCt8QAQSBkdL1x0BBIFTUjwsBizlnz",
  "GniuIgILAnglS46AgsC5ZEA4WAXNXRAOFgFKgYAgsCAAEFgVkAonAHUjwsBiTmly", "NgAwHmowBrAEgGsDXQUzAEKFcEqjgCDQJgqBgKKQBskFTVtWABkXKoV", "0GA7u0yBgCDwLJYADh4BkFTVtWABj2LpU", "MB3dgAAFJTATATIGAIRA0lgAOIgGyxTVtWABj6LpV"]

private def bank66 : Array String := #[
  "NDA7u1VgWBMgYAhMDZ4NWABiVlpU", "LBWBWAsDyABxUAgAAFJW9Ko4AhUCt8QAQqBmBbyIAJMOrNAWABiZnn1", "1YKwFawFgAAHFwClQMAQuBAACFwMwAAASobNAWABh5Hl0", "BrhcFwODyABxkArelUcAQyBW+IAIZA2C3kQAS4dAWABhVnnz",
  "1wuC4HAAAcbAKVAwBDYEAAIbA2Ai2ABg3nly", "WA8DwPA8JrIgHHQCeaVLjoCHQJ5riICHQKZgwBDoHRRwGAsBi3Lp1", "DYDYDYDdgeQAOPgFb0qjgCHwK3xABD4GZ0vXHQEPgdFLAAsBiaHn1", "DTwPA8DweQAOQgFb0qjgCAICt8QAQBAZnS9cdAQBAVLAAsBh3Hn0",
  "Bp5JUuOgIBgJ4riICAYCeCVLjoCAYC5ZEA5GAXNXRAORgFKgYAgGAgABAMBWQCj8AbAAsBhTmlz", "BMHuBzB2FhRbhsZ5ppoLaABi5vqV", "Ntw741gWBb0zjgCA4DnpoLaABiXsp0", "G1gLBWAsC3pVHAECQFb4gAgSAzBoLaABh1nnz",
  "UngAOVgGU8ABysAxngAOVgGE8ABysAzCAATlUzAUjgCpM7AUjgDctBIABiVlp1", "u9DQmEAAmisCwJmDAEDQHdFNBIABiYrp1", "DawFgrAW8RABPFYHkADl4BW9Ko4AgeArfEAEDwGYFNBIABh1nn0", "bWAsFYBKsAAA5iAUqBgCCICAAEEQGYNBIABhXnlz",
  "C4HC4HB5AA5mAQAAE5W9Ko4AgmArfEAEEwGwW8RABMQVJAaABh6Hn1", "KwFgrAAAATR1YAABzUApUDAEFQEAAIKgMwAAAJmDoo4AABh5nl1", "bcDhcDg8gAc3AIAACeK3pVHAEFwFb4gAguA2C3iIAJqCo4AABhXHn0", "DbgcLgJXAAAc5AKVAwBBkBAACDIDYOK4AABg3Hlz",
  "Bq3pVHAEGwEIVTDAUrgClQMAQbAQAAhsDMCiAUrgCAYIlS", "GrfEAEHQFSWWApZAEAAIOgIAAQ6BmBSaAUsgCAWokx", "DVvSqOAIPgKmGApbAFKgYAg+A/C2CiAUtgCAXIlQ", "ccHAyLUqdgCEsg1wAISxr+AB0EAsbgAOggFKgYAhIAAQlRTQdCYHkaBlWFm1",
  "CKgDEOVAOsBYAgSoGAIRgIAAQjAZgc1dEA6GAVBM0HQiNGIaBmWnl1", "ZgJgJgGEwLeCIAKzqVAwBDEAAIYtYYCmEAXNoAHRQCoJmg6EQIIaBl3Mm1", "GwLAsDFhrXJUzAECFrmAAgQuYYCmMAXEADo4Ba4DAAVxUEzQdCrQIaBl2LnV", "bAsCwMWGqpUDAEGEAAIMLWGAplAFzaAB0kAkqgmaDoTAIaBlWLm1",
  "NTAuC4GxSpmAIUKYC4pVHAEKwEYFRMBTOAImaDoTAIaBk5qo0", "BSAAApMqYAAFJWDQ0GxSpmAIcKwLilUcAQtATBUTAU0gDIaDoTAIaBkZqo1", "aqmBcFwNgwAEBBTAXCIAIXgIwKTCwFNYAqaDoTAIaBkZJoU", "NWDQ0GxSpmAIGCsC4pVHAEMQEwVEwFNoA6DoTAIaBj5Koz"]

private def bank67 : Array String := #[
  "asGhoNgwAEFBWBcIgAhmAqTCwFN4A6Bg0moS", "DYDYDYDYHkADqoBW9Ko4AhqArfEAENQGjXHS9fdAQcFxRQGAsBi3Hn1", "8DwPA8NeQAOrgFb0qjgCG4Ct8QAQ3AaHS9cdAQ3AXFJAAsBiWnn1", "GnmlS46AhyAnkuIgIcgJ4pUuOgIcgJ4LiICHIC5ZEA6yAXNXRAOsgFKgYAhyAgABDkBWQCnUAVJAAsBhzml0",
  "JgMJgMOKNDTQGAIaC5tKIB1sA2KOA7aABjWpqV", "10D0N0D0NKgYAh4IAAQ8FrDAU8gCxr+AB10AqOA7aABi3sm0", "FwNw1wNw9CgEABSVgWBb00jgCH4D4pYLaABi3lqV", "BtYCwVgLAqt6VRwBACAVviACAEAzApYLaABiVnn0",
  "VgLBWAsAAABSQAB2MApUDAEAYBAACAMAzAAAAUYfFHAaABiXHl1", "bcDhcDg8gAdlAKq3pVHAEAoBW+IAIBQDYLeEQAUoVHAaABh2nn0", "C4HC4HBbwiACkra54dABSXkADs4BW9Ko4AgHAK3xABAOAbBbwiACnC4ooAABh1nn1", "G3A4XA4KtcDAAURAAHaQClQMAQEgEAAICQDYCKooAABhXnl0",
  "at6VRwBAWAWuSpmAINApUDAEGgVMMBUOAKVAwBAWAQAAJSDMCiAVDgCoAABg4olT", "1b4gAgNALXMABB4EAAIPAqSywFRIAgABAaAbFmBSaAVEgCAYIky", "1b0qjgCA8AtclTMAQiBSoGAIRAqYYCosAUqBgCA8A2CiAVFgCAUolR", "1b4gAgRALXMABCYGYVSWWAqNAEiBbBSaAVGgCAVIkw",
  "BriAB3MAubQAO5gHYNgABUeAMAVmjv", "3qBVMMBUiAKkssBUiAMAWlmO", "DVMMBUmAKkssBUmAMAVlmN", "1EA4OQAMATEis",
  "3w8AAVLgCATFjr", "0xWJR+BcqSywFTIArMViUfgXKIBwegATmKxKPwLlxaOEpjTEit", "N4Y4UmgFTYAjZIpiUDks", "LDAzBMAYJgcHBUTAVOgCIOmiwjlD0dcepn5qo1",
  "LDAzBMDRgmBwcFJhYCp8ARB0kAjlD0dcepnZpoV", "XowbCwGFhRQqJgKoQBM0kAjlD0dcepm2qo1", "GpgGEwDA4ODzmAqjAHSQCaD0dcepl3Hn0", "wMMDMEwBDGCYHAMDUmFgKpQBEFR7AaD0dcepm5poV",
  "wejBsLAYWFAwaomAqnAExR7AaD0dcepmWqo1", "TA0wmAAAApiwMDg4POYCqkATNLAaD0dcepl6Hn1", "asDFgS4YUUPOYCqsAdLAaD0dceplZHn0", "DVgYWAwsKKFJhYCq0AbAaD0dcepk2poT"]

private def bank68 : Array String := #[
  "0wmAYHBwWQCq8AZVYh+oARRk3Gly", "GwLAw9cInMVKkcfwSl64NdE5ipUj7+CUmFhRQqJgKsQBslKrENQARRlaKo1", "N2BYGHrjA5iqSjj+CSL1xa6BzFUlH38EkTCwoUmFgKswBslKrENQARRlUmoU", "GsWC3mORGBLFbXPMc6MCWJhRQ85gKtQBlKrENQARRk5Hnz",
  "BrFgSmFFCyAVbgDKrENQARRkWmly", "bRMEwWgo5gKuQBUQCrkAbENQARRjUolR", "aRMEwQgpJ7AVdgCpNAKuwBNQARRiVIkw", "bMEwSjmAq9AFST2Aq9AERRhTFjv",
  "OGAMnAMMDcGDBYMuDzAVfgDYRg8RgPnSTQA4YBi4voV", "DfBNMiQ0GBCTQA4YBiWrpU", "0IFBQ4kPDwuLQA4YBh2snT", "GpAkGgMB1iIB5C4YBhVGly",
  "WGBpgZQKgUaEHmArHAGoIweIwHsIiwxIAYBi3uoV", "N2BgqAzBYM4i8wFZIA2EIvEYD6GwxIAYBiXto0", "DYGIRMAAKTCLXGwAFJMFgziLzAVlgDYQi8RgP4fLNAAYBiYPo1", "G7Awq1wMABREwWDOIPMBWaANhGDxGA8QbNAAYBh4voU",
  "NSBIGuOlSxugJMJ0qWB0BJhGA6xEA8wdAAYBhVGlz", "3IMga4YACVDSjAAAHqCYBg0mjy", "NgWCVAOVAPYDAAACUrIBWmAPB1iIB7g2FO4AABiWml1", "GmA4A4DAweEgIAJIqkYCtUAVO4AABh3KpU",
  "bkGQZgUDBIAAB9gu4AABhUmjz", "LsMDlA5QMAACRCsgFbIAnWIgH6CoYUAYlgBjXGl1", "HwfAAAAmicBwWG7BShhQClgBi2snV", "BAEAAACeKgocb4eFxKGLAFgBiWLnV",
  "DMDMDIMga4DAAVnRgkAAA8YFQw4AABh0mj1", "BpwHAwAAAmwtcGAAmwjB4SAgAkIKpGArhAEw4AABhZqpU", "NUFDKUwEJAQASMFUjAVxgC4AABg2qpT", "1wcFPMBXKAMwTBKKAUolS",
  "LguBZzQSqb+OwJSMDg4HSqYHQEpVMwFc4A6PadAAHBjXKp1", "GhoLOaCVTfx2BJHcMKKDpVMDoCSKpmArpAFRadAAHBi6Kp1", "bcFwLOaEn8RgSxGBwcDyAiAlipMrAV1gDadAAHBiXJpU", "BoaCzmglU38dgSIZTSrAYApMptclWMwBSTCig6VTA6AkQqmYCu0AVNAAHBh6Kp1"]

private def bank69 : Array String := #[
  "DdDQWc0JP4jAkwqmFFB5ARASYVJlYCu8AXaYfOcW7aq2TaBo2ppU", "NWc0Eqi/jsCVCs5opVB/HYEqFTzAV4gDMEwR0qWB0BKhSoBgCVCogFeIA6YfOcW7aq2TaBoUolT", "DVnNCL+IwJcKzmjB/EYEuFSX2ArzAGYJgjrAiAlw8qk0ArzAEfOcW7aq2TaBnVIky", "DZgmCU8wFeoAqS+wFeoAneIgH5AucW7aq2TaBmYFnx",
  "bYWCnmAr3AFSX2Ar3AE7xEA/YEW7aq2TaBlWFnw", "BtNUZhUo+wNhATrEQD+gUQDidAA9C7aq2TaBkTEiv", "G8MMJYwAyEB4mqMwqUfYGxgKq2TaBjWjmO", "BpGYljADIwEi2TaBiSjmN",
  "GyVMAMlAZQUAJO0AGAAukBKpKPAk7QATaBhRAhs", "HChxqDhRIDAIeEHUASSBjYMo1", "1NwzAGBO5re7MBiNgxZiqR7AxGQUASSBiUml0", "KHHGjAABSVBwokBgEBPAASSBiYsqV",
  "BtwRkwAAURVSC4BAYPAASSBh1HmU", "qwDqwDGBQMMwLBibjAUCQA2CguAAESBi3up1", "DasA6sAxgoMMwLBh7jAUCwA2AuAAESBiZun0", "BXAdcBmAAABSWNg4ybjAUDQA8Nm4q0o/gZwuOAAESBiXNp1",
  "DVa4DrgMwY2DjHuMBQPADw17irSj+BgguAAESBh3Nn0", "cbQHtAZgIZYMadKlgfQFGFqADDBY06VLA+gKSpLbAUEQAuACASBh6Jm1", "BvG0BmAhlgxp0qWB9AUoWoAMUFjTpUsD6AoipLbAUEwAuACASBh4pm0", "BKB+GYAwSgbGnSpYH0BThmt7swGOCGBsWYqkewMcEyQMBYSBi0ml1",
  "CwfOIAAoicAAABRHjQAAChCxTADJBAAAKCCphgKC4ATJDwASBiYqmV", "NfNjTpUuL6ApjwIGDGnSpYH0BTG2NOlSwPoChgtQAZYLGnSpYH0BRhUltgKDIAZDwASBh2Jm0", "g+bGnSpcX0BQhjJjTpUtj6ApLGnSpYH0BSTBjTpUsD6AoQ4xp0qWB9AUUFqADNBY06VLA+gKUKktsBQbACJIAASBh2Jm1", "Br5xAAFGGMmAACiKqgykcrFMAM8FxVMMBQdADIAASBhWqmU",
  "2YJgjgeBTjAUHwAqS6wFB8ALXGKtKP4GBAyBg3lnT", "DAbgYDADAbFPO0zirSgf/BOWFJbYChCAFxbAQA0Bi5pm1", "GB7QwYBgbFPO0zirSgf/BNHGoAMKBUltgKEYAdLAQA0BiWJm1", "CkCoIyMAAFZ0YKQKgAAATx00AA0Bh1mj1",
  "wbgsBgMGZgGxmxTADEgbg5sAhATIVMMBQnADorSwFgBi5qmV", "CcCMDZwOIwGOg0NDCwFgBiYLo1", "hxGRgAArOjAIcUW92YDGgZrMVikfwMaB08AFgBh0ml1", "FB4POjih4Mw/C4tLDQIABiYLpV"]

private def bank70 : Array String := #[
  "qCMjAABWdGBWoGUAABMQQAULwA6OEkPvhKcIBl3mj1", "MpNR3uMVqUY9+Cs8GAwMU87TOKtKB/8EzBnRijvcYrUox78FZnRijvcYrUox78FaFqADJgdRscIJx9BKcIBmaJm1", "GspNR3uMVqUY9+CqJDBgxTztM4q0oH/wTUGdGKO9xitSjHvwVRnRijvcYrUox78FeFqADKgSVSW2AoZgB0cIJx9BKcIBl3pm1", "B9IQABXGMjAABWdGDVlEUAABNwWnMVaUfwMuB0UQkh9BKcIBl5mj1",
  "+kIAAqQ7GRgAAqiqYEtKYoAACcggAobgBacxVpR/AzIHRwkh9BKcIBlWGj1", "DXgmCYJinnaZxVpQP/gnYLwKcYChyAFSXWAocgBa4xVpR/AzYFwkh9BKcIBk3lnU", "BswTBHApxgKHYAQAGdA6KogFDsAIkh9BKcIBkWIlT", "14Lw+DhhhMGAGIwDxNNAq0o/gYjAMh9BKcIBj4joS",
  "GyEIBARmJgwAxKASGmgVaUfwMSgF9BKcIBjTDoR", "DWGmcVaUfwMTgHOJKmAGJwCAAxOAQAlLwAZrjFWlH8DE4BKtKPAlLwAdBKcIBixAhw", "bIKcYCiGAFSXWAohgBa4xVpR/AwUBaZxVpR/AxSARKcIBiWlnP", "apLbAURQAqYYCiKAFSV2AoigBRAOOkAC05irSj+Bg4CVaUeBKZgAqcIBhzEiu",
  "aAAwkBUmgFEcAIADFoBcIBhVokt", "0sFUQCiSAFKmAGLwCIBg0HlM", "JAIJCEAgECMxM2AGMQCRONMrEo/gYxAN2KEGdJwBkaDp1", "2QCCQhAIBAjMTNgBjMAkONMrEo/gYzAN2KEGdJwBkTDp0",
  "BrHDDjPKxKP4GNQDnGSVMAMagEABjUAgBKegAznmKxKP4GNQCViUeBKegA2KEGdJwBjxAhz", "NilUH9gMIXQfGAwhalUH9gMIWQfGAwhU8wFFEAKkvsBRRAC55isSj+BiYC4zysSj+BjcAqEGdJwBjYFny", "GwM8rVI/gYwqeYCimAFKmAGMIADFQE6VL6AYwqIBRTAClTADHIBEGdJwBi2olR", "NcZ5WJR/AyhYZ5XJR/AyhU8wFFUAKkvsBRVAC55isSj+Bi4C4zysSj+BjsAmdJwBiWlnw",
  "1SXWAorgBU0wFFcAKkssBRXAC5ZisSj+BjICiAcfYAFxzFYlH8DGQErEo8CVFABdJwBhzEiv", "NAAYIIADGwE64gGCCpNAKLIAQAGPwDJwBhWIku", "1KmAGGCAAx0BOlS+gGGCogFFsAKVMAMggFwBg0FlN", "1RXwVSaAUXQAwwKAUHks",
  "NUQCi+AFSaAUXwAyQKATljL", "0wgFRAOQUACAEqeACAUkkK", "DUQDkHAAqiAKATkkJ", "aAOQkACAShiI",
  "aQsAKASjjH", "aASDim", "aARhiF"]

private def bases : Array ℕ := #[
  0x800000001000800400040100181208081860ae,
  0x200008004000400400100100301208081860ae,
  0x2001000040100300101208081860ae,
  0x80008000400100100180101208081860ae,
  0x1000080040008000080100100100101208081860ae,
  0x400008008000800500040200401808081860ae,
  0x200040001000800500040200401808081860ae,
  0x400040002000200400040220401808081860ae,
  0x2000200400040200401808081860ae,
  0x4000400500030100601008081860ae,
  0x8004001000040030100481008081860ae,
  0x8004001200040030100401008081860ae,
  0x4004001000040030100401008081860ae,
  0x40008001000600220100401008081860ae,
  0x4004001000400220300401008081860ae,
  0x10000200080001001000400220100401008081860ae,
  0x80000001800600020100401008081860ae,
  0x800400020100401008081860ae,
  0x4000000400000000400008001840ae,
  0x18000a0000000100600300004500408041840ae,
  0x4000800080002000100200300004500408041840ae,
  0x80002000100200300004500408041840ae,
  0x8000100600200004700408041840ae,
  0x800080000800100600200004500408041840ae,
  0x200010004000900200200004500408041840ae,
  0x4000900020002000100200200004500408041840ae,
  0x4400040600300004400408041840ae,
  0x1000020000400040600300004400408041840ae,
  0x1000020000400040600300004400408041840ae,
  0x40001000014000400040200300004400408041840ae,
  0x1000090000400040200300004400408041840ae,
  0x20001000010000c00040200300004400408041840ae,
  0x20000200014000400040600200004400408041840ae,
  0x100022000200014000400040200200004400408041840ae,
  0x200000000000000200200004400408041840ae,
  0x800000001000800400020030401801881040ae,
  0x1001000400108020401801881040ae,
  0x8000000000004000400400108020401801881040ae,
  0x200008004000400400108020401801881040ae,
  0x4000800800400008060401801881040ae,
  0x4001000800600008020401801881040ae,
  0x1000000801000800400008220401801881040ae,
  0x800040008001000800400008020401801881040ae,
  0x100040008000080500020200400c01881040ae,
  0x2000040040008000080400020200400c01881040ae,
  0x4001000040018100400801881040ae,
  0x8000080400210100400801881040ae,
  0x8000800600010100400801881040ae,
  0x40000008020008000800600010100400801881040ae,
  0x4000800000000100400801881040ae,
  0x4000600050008002001001000c1809081040ae,
  0x400000000000000001000c1809081040ae,
  0x400000000000802000404c1009081040ae,
  0x101000802000400c1009081040ae,
  0x10000400000000080000101000802000400c1009081040ae,
  0x100008004001000100080120051009081040ae,
  0x2004001000100080020051009081040ae,
  0x10800200100020441009081040ae,
  0x20001000000000000000100100020041009081040ae,
  0x1000000080100400100100120041009081040ae,
  0x1000080081000400100100020041009081040ae,
  0x1000002000800040400208140201001081440ae,
  0x800000000800040480208040601001081440ae,
  0x800000004000400040400208040201001081440ae,
  0x40000000100800400008140201001081440ae,
  0x100800480008040201001081440ae,
  0x20004000100800480008040201001081440ae,
  0x40002000100800400008040201001081440ae,
  0x800080000040800400002020601801081040ae,
  0x20001000000088000010080100120201001081040ae,
  0x20201001081040ae]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let text := (if k < 35 then (if k < 17 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then bank0 else bank1) else (if k < 3 then bank2 else bank3)) else (if k < 6 then (if k < 5 then bank4 else bank5) else (if k < 7 then bank6 else bank7))) else (if k < 12 then (if k < 10 then (if k < 9 then bank8 else bank9) else (if k < 11 then bank10 else bank11)) else (if k < 14 then (if k < 13 then bank12 else bank13) else (if k < 15 then bank14 else (if k < 16 then bank15 else bank16))))) else (if k < 26 then (if k < 21 then (if k < 19 then (if k < 18 then bank17 else bank18) else (if k < 20 then bank19 else bank20)) else (if k < 23 then (if k < 22 then bank21 else bank22) else (if k < 24 then bank23 else (if k < 25 then bank24 else bank25)))) else (if k < 30 then (if k < 28 then (if k < 27 then bank26 else bank27) else (if k < 29 then bank28 else bank29)) else (if k < 32 then (if k < 31 then bank30 else bank31) else (if k < 33 then bank32 else (if k < 34 then bank33 else bank34)))))) else (if k < 53 then (if k < 44 then (if k < 39 then (if k < 37 then (if k < 36 then bank35 else bank36) else (if k < 38 then bank37 else bank38)) else (if k < 41 then (if k < 40 then bank39 else bank40) else (if k < 42 then bank41 else (if k < 43 then bank42 else bank43)))) else (if k < 48 then (if k < 46 then (if k < 45 then bank44 else bank45) else (if k < 47 then bank46 else bank47)) else (if k < 50 then (if k < 49 then bank48 else bank49) else (if k < 51 then bank50 else (if k < 52 then bank51 else bank52))))) else (if k < 62 then (if k < 57 then (if k < 55 then (if k < 54 then bank53 else bank54) else (if k < 56 then bank55 else bank56)) else (if k < 59 then (if k < 58 then bank57 else bank58) else (if k < 60 then bank59 else (if k < 61 then bank60 else bank61)))) else (if k < 66 then (if k < 64 then (if k < 63 then bank62 else bank63) else (if k < 65 then bank64 else bank65)) else (if k < 68 then (if k < 67 then bank66 else bank67) else (if k < 69 then bank68 else (if k < 70 then bank69 else bank70)))))))[i%32]?.getD ""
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
private theorem page17 : Segment 2176 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page18 : Segment 2192 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page19 : Segment 2208 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page20 : Segment 2224 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page21 : Segment 2240 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page22 : Segment 2256 15 := by
  decide +kernel

private theorem allRows (i : Fin 2271) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append (append page0 page1) (append page2 (append page3 page4))) (append (append page5 (append page6 page7)) (append page8 (append page9 page10)))) (append (append (append page11 (append page12 page13)) (append page14 (append page15 page16))) (append (append page17 (append page18 page19)) (append page20 (append page21 page22))))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V}
    (distance : G.dist a b = 2) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (seed : EarSeed G a b 2 1) : Dyadic G :=
  ear_search_conclude (total := 2271) (root := 2270) G
    distance cap floor ordinary atA atB near seed db witness [0,1,2,3,4]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.EarDistance2Mask1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near seed
  obtain ⟨xs,size,distinct,pair,edges⟩ := seed
  have placed : Erdos64BoundedCycles.EarSeed G a b 2 1 := ⟨xs,size,distinct,pair,edges⟩
  exact Erdos64BoundedCycles.EarDistance2Mask1.complete G distance cap floor ordinary atA atB near placed
