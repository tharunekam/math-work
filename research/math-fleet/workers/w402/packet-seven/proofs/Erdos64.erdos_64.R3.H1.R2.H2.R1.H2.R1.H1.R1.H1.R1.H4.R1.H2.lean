import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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

namespace Erdos64BoundedCycles.Distance10

open SimpleGraph

private def row0 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(17,13),(18,9),(19,17)],19,[17,20],[.ring 19 0 [19,17,11,0],.previous 0,.ring 19 2 [19,17,11,2],.ring 19 3 [19,17,13,3],.ring 19 4 [19,17,11,0,2,3,13,4],.ring 19 5 [19,17,11,0,2,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 11 [19,17,13,4,3,2,0,11],.previous 0,.ring 19 13 [19,17,11,0,2,3,4,13],.previous 0,.previous 0,.ring 19 16 [19,17,11,2,3,4,5,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,17,19,1],[],[],[],[],[11,17,19,6,7,8,9,10,1],[11,17,19,7,8,9,10,1],[11,17,19,8,9,10,1],[11,17,19,9,10,1],[11,17,19,10,1],[],[11,17,19,12,1],[],[11,17,19,14,7,8,9,10,1],[11,17,19,15,12,1],[],[],[11,17,19,18,9,10,1],[],[]])

private def row1 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(17,13),(18,9),(19,17)],19,[4,17],[.ring 19 0 [19,17,11,0],.previous 0,.ring 19 2 [19,17,11,2],.ring 19 3 [19,17,13,3],.previous 0,.ring 19 5 [19,17,11,0,2,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 11 [19,17,13,4,3,2,0,11],.previous 0,.ring 19 13 [19,17,11,0,2,3,4,13],.previous 0,.previous 0,.ring 19 16 [19,17,11,2,3,4,5,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,17,19,1],[],[],[],[],[11,17,19,6,7,8,9,10,1],[11,17,19,7,8,9,10,1],[11,17,19,8,9,10,1],[11,17,19,9,10,1],[11,17,19,10,1],[],[11,17,19,12,1],[],[11,17,19,14,7,8,9,10,1],[11,17,19,15,12,1],[],[],[11,17,19,18,9,10,1],[],[]])

private def row2 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(17,13),(18,9)],17,[11,13],[.ring 17 0 [17,11,2,0],.previous 0,.ring 17 2 [17,11,0,2],.ring 17 3 [17,11,2,3],.ring 17 4 [17,13,3,4],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 16 [17,11,0,2,3,4,5,16],.previous 0,.previous 0,.previous 1]⟩,
   [[],[11,17,1],[],[],[],[11,17,5,6,7,8,9,10,1],[11,17,6,7,8,9,10,1],[11,17,7,8,9,10,1],[11,17,8,9,10,1],[11,17,9,10,1],[11,17,10,1],[],[11,17,12,1],[],[11,17,14,7,8,9,10,1],[11,17,15,12,1],[],[],[11,17,18,9,10,1],[]])

private def row3 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,0),(12,1),(12,10),(13,3),(14,7),(15,8),(15,12),(16,5),(17,11),(18,9),(19,13),(20,17)],15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 [15,12,10,9],.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,8,7,14],.previous 0,.previous 0,.previous 0,.ring 15 18 [15,8,9,18],.previous 0,.previous 0]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,13,15,12,1],[],[],[2,3,4,5,16,15,12,1],[11,17,15,12,1],[],[2,3,13,19,15,12,1],[11,17,20,15,12,1]])

private def row4 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,3),(14,7),(15,12),(16,5),(17,11),(18,9),(19,13),(20,17)],15,[12,18],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 3,.ring 15 9 [15,12,10,9],.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,12,1,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[15,12,1],[],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,13,15,12,1],[],[],[2,3,4,5,16,15,12,1],[11,17,15,12,1],[],[2,3,13,19,15,12,1],[11,17,20,15,12,1]])

private def row5 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(18,9),(19,13)],17,[4,11],[.ring 17 0 [17,11,2,0],.previous 0,.ring 17 2 [17,11,0,2],.ring 17 3 [17,11,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],.previous 0,.previous 0,.ring 17 16 [17,11,0,2,3,4,5,16],.previous 0,.previous 0,.ring 17 19 [17,11,0,2,3,4,13,19],.previous 4]⟩,
   [[],[11,17,1],[],[],[],[11,17,5,6,7,8,9,10,1],[11,17,6,7,8,9,10,1],[11,17,7,8,9,10,1],[11,17,8,9,10,1],[11,17,9,10,1],[11,17,10,1],[],[11,17,12,1],[],[11,17,14,7,8,9,10,1],[11,17,15,12,1],[],[],[11,17,18,9,10,1],[],[]])

private def row6 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(18,9)],13,[3,4],[.previous 0,.previous 0,.ring 13 2 [13,4,3,2],.previous 0,.previous 0,.ring 13 5 [13,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 11 [13,3,2,11],.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 16 [13,4,5,16],.previous 2,.previous 0,.previous 5]⟩,
   [[13,4,5,6,7,8,9,10,1],[2,3,13,1],[],[],[],[],[2,3,13,6,7,8,9,10,1],[2,3,13,7,8,9,10,1],[2,3,13,8,9,10,1],[2,3,13,9,10,1],[2,3,13,10,1],[],[2,3,13,12,1],[],[2,3,13,14,7,8,9,10,1],[2,3,13,15,12,1],[],[],[2,3,13,18,9,10,1],[]])

private def row7 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 6]⟩,
   [[9,10,1],[2,3,4,5,6,7,8,9,1],[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,7,9,10,1],[],[],[],[11,9,10,1],[],[2,3,13,9,10,1],[],[],[2,3,4,5,16,9,10,1],[11,17,9,10,1],[]])

private def row8 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(17,13),(19,12)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,19,16,17,15],.previous 0,.previous 0,.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19],.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,20]]⟩,
   [[9,10,1],[2,3,4,5,6,7,8,9,1],[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,7,9,10,1],[],[],[],[11,9,10,1],[],[2,3,13,9,10,1],[],[],[2,3,4,5,16,9,10,1],[11,17,9,10,1],[],[],[]])

private def row9 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(18,10),(19,12),(20,13)],17,[4,11],[.ring 17 0 [17,11,2,0],.previous 0,.ring 17 2 [17,11,0,2],.ring 17 3 [17,11,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 8 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.previous 0,.ring 17 16 [17,11,0,2,3,4,5,16],.previous 0,.previous 0,.previous 0,.ring 17 20 [17,11,0,2,3,4,13,20]]⟩,
   [[],[11,17,1],[],[],[],[11,17,5,6,7,8,9,10,1],[11,17,6,7,8,9,10,1],[11,17,7,8,9,10,1],[11,17,8,9,10,1],[11,17,9,10,1],[11,17,10,1],[],[11,17,12,1],[],[11,17,14,7,8,9,10,1],[11,17,15,12,1],[],[],[11,17,18,10,1],[11,17,19,12,1],[]])

private def row10 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(18,10),(19,12)],13,[3,4],[.previous 0,.previous 0,.ring 13 2 [13,4,3,2],.previous 0,.previous 0,.ring 13 5 [13,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 11 [13,3,2,11],.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 16 [13,4,5,16],.previous 8,.previous 0,.previous 0,.previous 9]⟩,
   [[13,4,5,6,7,8,9,10,1],[2,3,13,1],[],[],[],[],[2,3,13,6,7,8,9,10,1],[2,3,13,7,8,9,10,1],[2,3,13,8,9,10,1],[2,3,13,9,10,1],[2,3,13,10,1],[],[2,3,13,12,1],[],[2,3,13,14,7,8,9,10,1],[2,3,13,15,12,1],[],[],[2,3,13,18,10,1],[2,3,13,19,12,1],[]])

private def row11 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(18,10)],12,[1,15],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.copy 7 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 18 [12,1,10,18],.previous 10]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],[2,3,4,5,12,1],[2,3,4,5,6,12,1],[2,3,4,5,6,7,12,1],[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,13,12,1],[2,3,4,5,6,7,14,12,1],[],[2,3,4,5,16,12,1],[11,17,12,1],[],[]])

private def row12 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11)],10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 7,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 11]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],[2,3,4,5,10,1],[2,3,4,5,6,10,1],[2,3,4,5,6,7,10,1],[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,13,10,1],[2,3,4,5,6,7,14,10,1],[],[2,3,4,5,16,10,1],[11,17,10,1],[]])

private def row13 : SearchRow × List (List ℕ) :=
  (⟨17,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5)],11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 13 [11,2,3,13],.previous 0,.previous 0,.previous 0,.previous 12]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[11,16,5,6,7,8,9,10,1],[]])

private def row14 : SearchRow × List (List ℕ) :=
  (⟨16,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 13 [5,4,3,13],.ring 5 14 [5,6,7,14],.previous 0,.previous 13]⟩,
   [[5,6,7,8,9,10,1],[2,3,4,5,1],[2,5,6,7,8,9,10,1],[2,3,5,6,7,8,9,10,1],[],[],[],[2,3,4,5,7,8,9,10,1],[2,3,4,5,8,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,10,1],[11,5,6,7,8,9,10,1],[2,3,4,5,12,1],[],[],[2,3,4,5,15,12,1],[]])

private def row15 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,11),(14,6),(14,7),(15,8),(15,12),(16,2),(17,16),(18,9),(19,15),(20,5)],14,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 0,.previous 0,.ring 14 8 [14,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 18 [14,7,8,15,12,10,9,18],.ring 14 19 [14,7,8,9,10,12,15,19],.ring 14 20 [14,6,5,20]]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,14,1],[2,14,7,8,9,10,1],[2,3,14,7,8,9,10,1],[2,3,4,14,7,8,9,10,1],[],[],[],[],[2,3,4,5,6,14,9,10,1],[2,3,4,5,6,14,10,1],[11,14,7,8,9,10,1],[2,3,4,5,6,14,12,1],[11,13,14,7,8,9,10,1],[],[2,3,4,5,6,14,15,12,1],[2,16,14,7,8,9,10,1],[2,16,17,14,7,8,9,10,1],[],[],[]])

private def row16 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(13,11),(14,6),(14,7),(15,8),(15,12),(16,2),(17,16),(18,9),(19,15)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.ring 5 17 [5,4,13,11,0,2,16,17],.previous 0,.previous 0,.previous 15]⟩,
   [[5,6,7,8,9,10,1],[2,3,4,5,1],[2,5,6,7,8,9,10,1],[2,3,5,6,7,8,9,10,1],[],[],[],[2,3,4,5,7,8,9,10,1],[2,3,4,5,8,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,10,1],[11,5,6,7,8,9,10,1],[2,3,4,5,12,1],[11,13,5,6,7,8,9,10,1],[],[2,3,4,5,15,12,1],[2,16,5,6,7,8,9,10,1],[],[2,3,4,5,18,9,10,1],[2,3,4,5,19,15,12,1],[]])

private def row17 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,6),(14,7),(15,8),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15),(20,11)],20,[11,17],[.ring 20 0 [20,11,2,0],.previous 0,.ring 20 2 [20,11,0,2],.ring 20 3 [20,11,2,3],.copy 16 [0,1,2,3,4,5,6,7,8,9,10,11,12,20,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 13 [20,11,0,2,16,3,4,13],.previous 0,.previous 0,.ring 20 16 [20,11,2,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,20,1],[],[],[],[11,20,5,6,7,8,9,10,1],[11,20,6,7,8,9,10,1],[11,20,7,8,9,10,1],[11,20,8,9,10,1],[11,20,9,10,1],[11,20,10,1],[],[11,20,12,1],[],[11,20,14,7,8,9,10,1],[11,20,15,12,1],[],[],[11,20,18,9,10,1],[11,20,19,15,12,1],[]])

private def row18 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,6),(14,7),(15,8),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15)],11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 16,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 17]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[11,18,9,10,1],[11,19,15,12,1],[]])

private def row19 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,6),(14,7),(15,8),(15,12),(16,2),(16,3),(17,16),(18,9)],15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 [15,12,10,9],.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 18 [15,8,9,18],.previous 18]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[2,3,4,5,6,14,15,12,1],[],[2,16,15,12,1],[2,16,17,15,12,1],[],[]])

private def row20 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15),(20,5)],17,[13,16],[.ring 17 0 [17,16,2,0],.previous 0,.ring 17 2 [17,16,3,2],.ring 17 3 [17,16,2,0,11,13,4,3],.ring 17 4 [17,16,3,2,0,11,13,4],.ring 17 5 [17,16,2,0,11,13,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 11 [17,16,2,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 20 [17,16,2,11,13,4,5,20]]⟩,
   [[],[2,16,17,1],[],[],[],[],[2,16,17,6,7,8,9,10,1],[2,16,17,7,8,9,10,1],[2,16,17,8,9,10,1],[2,16,17,9,10,1],[2,16,17,10,1],[],[2,16,17,12,1],[],[2,16,17,14,7,8,9,10,1],[2,16,17,15,12,1],[],[],[2,16,17,18,9,10,1],[2,16,17,19,15,12,1],[]])

private def row21 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.ring 5 17 [5,4,13,11,0,2,16,17],.previous 0,.previous 0,.previous 20]⟩,
   [[5,6,7,8,9,10,1],[2,3,4,5,1],[2,5,6,7,8,9,10,1],[2,3,5,6,7,8,9,10,1],[],[],[],[2,3,4,5,7,8,9,10,1],[2,3,4,5,8,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,10,1],[11,5,6,7,8,9,10,1],[2,3,4,5,12,1],[11,13,5,6,7,8,9,10,1],[],[2,3,4,5,15,12,1],[2,16,5,6,7,8,9,10,1],[],[2,3,4,5,18,9,10,1],[2,3,4,5,19,15,12,1],[]])

private def row22 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15),(20,11)],20,[11,17],[.ring 20 0 [20,11,2,0],.previous 0,.ring 20 2 [20,11,0,2],.ring 20 3 [20,11,2,3],.copy 21 [0,1,2,3,4,5,6,7,8,9,10,11,12,20,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 13 [20,11,0,2,16,3,4,13],.previous 0,.previous 0,.ring 20 16 [20,11,2,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,20,1],[],[],[],[11,20,5,6,7,8,9,10,1],[11,20,6,7,8,9,10,1],[11,20,7,8,9,10,1],[11,20,8,9,10,1],[11,20,9,10,1],[11,20,10,1],[],[11,20,12,1],[],[11,20,14,7,8,9,10,1],[11,20,15,12,1],[],[],[11,20,18,9,10,1],[11,20,19,15,12,1],[]])

private def row23 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15)],11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 21,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 22]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[11,18,9,10,1],[11,19,15,12,1],[]])

private def row24 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,6),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9)],15,[12,18],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 19,.ring 15 9 [15,12,10,9],.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 23]⟩,
   [[15,12,1],[],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[2,3,4,5,6,14,15,12,1],[],[2,16,15,12,1],[2,16,17,15,12,1],[],[]])

private def row25 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,13),(18,9),(20,17)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.ring 5 17 [5,4,3,2,0,11,13,17],.previous 0,.copy 4 [0,1,11,13,4,5,6,7,8,9,10,2,12,17,14,15,19,3,18,20,16],.ring 5 20 [5,4,3,2,11,13,17,20]]⟩,
   [[5,6,7,8,9,10,1],[2,3,4,5,1],[2,5,6,7,8,9,10,1],[2,3,5,6,7,8,9,10,1],[],[],[],[2,3,4,5,7,8,9,10,1],[2,3,4,5,8,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,10,1],[11,5,6,7,8,9,10,1],[2,3,4,5,12,1],[11,13,5,6,7,8,9,10,1],[],[2,3,4,5,15,12,1],[2,16,5,6,7,8,9,10,1],[],[2,3,4,5,18,9,10,1],[],[]])

private def row26 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,6),(20,17)],13,[4,11],[.previous 0,.previous 0,.ring 13 2 [13,4,3,2],.copy 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 16 [13,4,3,16],.previous 25,.previous 0,.previous 0,.ring 13 20 [13,11,0,2,3,16,17,20]]⟩,
   [[13,4,5,6,7,8,9,10,1],[11,13,1],[],[],[],[11,13,5,6,7,8,9,10,1],[11,13,6,7,8,9,10,1],[11,13,7,8,9,10,1],[11,13,8,9,10,1],[11,13,9,10,1],[11,13,10,1],[],[11,13,12,1],[],[11,13,14,7,8,9,10,1],[11,13,15,12,1],[],[],[11,13,18,9,10,1],[11,13,19,6,7,8,9,10,1],[]])

private def row27 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,6)],17,[13,16],[.ring 17 0 [17,16,2,0],.previous 0,.ring 17 2 [17,16,3,2],.ring 17 3 [17,16,2,0,11,13,4,3],.ring 17 4 [17,16,3,2,0,11,13,4],.ring 17 5 [17,16,2,0,11,13,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 11 [17,16,2,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 19 [17,16,2,3,4,5,6,19],.previous 26]⟩,
   [[],[2,16,17,1],[],[],[],[],[2,16,17,6,7,8,9,10,1],[2,16,17,7,8,9,10,1],[2,16,17,8,9,10,1],[2,16,17,9,10,1],[2,16,17,10,1],[],[2,16,17,12,1],[],[2,16,17,14,7,8,9,10,1],[2,16,17,15,12,1],[],[],[2,16,17,18,9,10,1],[],[]])

private def row28 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,6),(20,11)],20,[11,17],[.ring 20 0 [20,11,2,0],.previous 0,.ring 20 2 [20,11,0,2],.ring 20 3 [20,11,2,3],.copy 27 [0,1,2,3,4,5,6,7,8,9,10,11,12,20,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 13 [20,11,0,2,16,3,4,13],.previous 0,.previous 0,.ring 20 16 [20,11,2,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,20,1],[],[],[],[11,20,5,6,7,8,9,10,1],[11,20,6,7,8,9,10,1],[11,20,7,8,9,10,1],[11,20,8,9,10,1],[11,20,9,10,1],[11,20,10,1],[],[11,20,12,1],[],[11,20,14,7,8,9,10,1],[11,20,15,12,1],[],[],[11,20,18,9,10,1],[11,20,19,6,7,8,9,10,1],[]])

private def row29 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,6)],11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 27,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 28]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[11,18,9,10,1],[11,19,6,7,8,9,10,1],[]])

private def row30 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9)],6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 13 [6,5,4,13],.previous 24,.previous 0,.previous 0,.previous 0,.previous 0,.previous 29]⟩,
   [[6,7,8,9,10,1],[2,3,4,5,6,1],[2,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,4,6,7,8,9,10,1],[],[],[],[2,3,4,5,6,8,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,10,1],[11,6,7,8,9,10,1],[2,3,4,5,6,12,1],[],[],[2,3,4,5,6,15,12,1],[2,16,6,7,8,9,10,1],[2,16,17,6,7,8,9,10,1],[2,3,4,5,6,18,9,10,1],[]])

private def row31 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,8),(15,12),(16,3),(17,16),(18,8),(18,9),(19,16),(20,15)],18,[8,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 7 [18,9,8,7],.previous 0,.previous 0,.ring 18 10 [18,8,9,10],.previous 0,.ring 18 12 [18,8,15,12],.previous 0,.ring 18 14 [18,8,7,14],.ring 18 15 [18,9,8,15],.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 20 [18,8,9,10,1,12,15,20]]⟩,
   [[18,9,10,1],[2,3,4,5,6,7,8,18,1],[2,18,9,10,1],[2,3,18,9,10,1],[2,3,4,18,9,10,1],[2,3,4,5,18,9,10,1],[2,3,4,5,6,18,9,10,1],[],[],[],[],[11,18,9,10,1],[],[2,3,4,13,18,9,10,1],[],[],[2,3,16,18,9,10,1],[2,3,16,17,18,9,10,1],[],[2,3,16,19,18,9,10,1],[]])

private def row32 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,8),(15,12),(16,3),(17,16),(18,9),(18,10),(19,16),(20,15)],20,[15,18],[.previous 0,.ring 20 1 [20,15,8,9,18,10,12,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 7 [20,15,8,7],.copy 31 [0,1,2,3,4,5,6,7,8,15,12,11,10,13,14,9,16,17,20,19,18],.ring 20 9 [20,15,8,9],.ring 20 10 [20,15,12,10],.previous 0,.ring 20 12 [20,15,8,9,18,10,1,12],.previous 0,.ring 20 14 [20,15,12,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[20,15,12,1],[],[2,20,15,12,1],[2,3,20,15,12,1],[2,3,4,20,15,12,1],[2,3,4,5,20,15,12,1],[2,3,4,5,6,20,15,12,1],[],[],[],[],[11,20,15,12,1],[],[2,3,4,13,20,15,12,1],[],[],[2,3,16,20,15,12,1],[2,3,16,17,20,15,12,1],[],[2,3,16,19,20,15,12,1],[]])

private def row33 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,8),(15,12),(16,3),(17,16),(18,9),(19,16),(20,15)],18,[9,20],[.previous 0,.ring 18 1 [18,9,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 7 [18,9,8,7],.previous 31,.previous 0,.previous 32,.previous 0,.ring 18 12 [18,9,10,12],.previous 0,.ring 18 14 [18,9,10,12,15,8,7,14],.ring 18 15 [18,9,8,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[18,9,10,1],[],[2,18,9,10,1],[2,3,18,9,10,1],[2,3,4,18,9,10,1],[2,3,4,5,18,9,10,1],[2,3,4,5,6,18,9,10,1],[],[],[],[],[11,18,9,10,1],[],[2,3,4,13,18,9,10,1],[],[],[2,3,16,18,9,10,1],[2,3,16,17,18,9,10,1],[],[2,3,16,19,18,9,10,1],[]])

private def row34 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,8),(15,12),(16,3),(17,16),(18,9),(19,16)],15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 [15,12,10,9],.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,8,7,14],.previous 0,.previous 0,.previous 0,.ring 15 18 [15,8,9,18],.previous 0,.previous 33]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[],[],[2,3,16,15,12,1],[2,3,16,17,15,12,1],[],[2,3,16,19,15,12,1],[]])

private def row35 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16),(18,8),(18,9),(18,15),(19,16),(20,15)],20,[7,15],[.previous 0,.ring 20 1 [20,15,12,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 8 [20,15,12,1,10,9,18,8],.ring 20 9 [20,15,18,9],.ring 20 10 [20,15,12,10],.previous 0,.ring 20 12 [20,15,18,8,9,10,1,12],.previous 0,.ring 20 14 [20,15,12,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.ring 20 18 [20,15,12,1,10,9,8,18],.previous 0,.previous 0]⟩,
   [[20,15,12,1],[],[2,20,15,12,1],[2,3,20,15,12,1],[2,3,4,20,15,12,1],[2,3,4,5,20,15,12,1],[2,3,4,5,6,20,15,12,1],[],[],[],[],[11,20,15,12,1],[],[2,3,4,13,20,15,12,1],[],[],[2,3,16,20,15,12,1],[2,3,16,17,20,15,12,1],[],[2,3,16,19,20,15,12,1],[]])

private def row36 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16),(18,9),(18,15),(19,16),(20,15),(20,18)],20,[15,18],[.previous 0,.ring 20 1 [20,15,12,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 35 [0,1,2,3,4,5,6,7,20,15,12,11,10,13,14,9,16,17,18,19,8],.ring 20 8 [20,18,9,8],.ring 20 9 [20,15,18,9],.ring 20 10 [20,15,12,10],.previous 0,.ring 20 12 [20,18,15,12],.previous 0,.copy 35 [0,1,2,3,4,5,6,14,20,15,12,11,10,13,7,9,16,17,18,19,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[20,15,12,1],[],[2,20,15,12,1],[2,3,20,15,12,1],[2,3,4,20,15,12,1],[2,3,4,5,20,15,12,1],[2,3,4,5,6,20,15,12,1],[],[],[],[],[11,20,15,12,1],[],[2,3,4,13,20,15,12,1],[],[],[2,3,16,20,15,12,1],[2,3,16,17,20,15,12,1],[],[2,3,16,19,20,15,12,1],[]])

private def row37 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16),(18,9),(18,15),(19,16),(20,15)],18,[9,15],[.previous 0,.ring 18 1 [18,9,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 34 [0,1,2,3,4,5,6,7,18,9,10,11,12,13,14,15,16,17,8,19],.previous 35,.previous 0,.ring 18 10 [18,15,12,10],.previous 0,.ring 18 12 [18,9,10,12],.previous 0,.ring 18 14 [18,15,12,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 36]⟩,
   [[18,9,10,1],[],[2,18,9,10,1],[2,3,18,9,10,1],[2,3,4,18,9,10,1],[2,3,4,5,18,9,10,1],[2,3,4,5,6,18,9,10,1],[],[],[],[],[11,18,9,10,1],[],[2,3,4,13,18,9,10,1],[],[],[2,3,16,18,9,10,1],[2,3,16,17,18,9,10,1],[],[2,3,16,19,18,9,10,1],[]])

private def row38 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16),(18,9),(19,16),(20,15)],15,[12,20],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 34 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.ring 15 9 [15,12,10,9],.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,12,1,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 37,.previous 0,.previous 0]⟩,
   [[15,12,1],[],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[],[],[2,3,16,15,12,1],[2,3,16,17,15,12,1],[],[2,3,16,19,15,12,1],[]])

private def row39 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16),(18,9),(19,16)],15,[12,18],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 34,.ring 15 9 [15,12,10,9],.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,12,1,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 38]⟩,
   [[15,12,1],[],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[],[],[2,3,16,15,12,1],[2,3,16,17,15,12,1],[],[2,3,16,19,15,12,1],[]])

private def row40 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16),(18,9)],16,[3,17],[.ring 16 0 [16,3,2,0],.previous 0,.previous 30,.previous 0,.copy 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,14,15],.ring 16 5 [16,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 11 [16,3,2,11],.previous 0,.ring 16 13 [16,3,4,13],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 39]⟩,
   [[],[2,3,16,1],[],[],[],[],[2,3,16,6,7,8,9,10,1],[2,3,16,7,8,9,10,1],[2,3,16,8,9,10,1],[2,3,16,9,10,1],[2,3,16,10,1],[],[2,3,16,12,1],[],[2,3,16,14,7,8,9,10,1],[2,3,16,15,12,1],[],[],[2,3,16,18,9,10,1],[]])

private def row41 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 40]⟩,
   [[9,10,1],[2,3,4,5,6,7,8,9,1],[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,7,9,10,1],[],[],[],[11,9,10,1],[],[2,3,4,13,9,10,1],[],[],[2,3,16,9,10,1],[2,3,16,17,9,10,1],[]])

private def row42 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,6),(14,13),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12),(20,11)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 13 [5,6,14,13],.ring 5 14 [5,4,13,14],.previous 0,.previous 0,.ring 5 17 [5,6,14,13,4,3,16,17],.previous 0,.previous 0,.previous 0]⟩,
   [[5,6,7,8,9,10,1],[2,3,4,5,1],[2,5,6,7,8,9,10,1],[2,3,5,6,7,8,9,10,1],[],[],[],[2,3,4,5,7,8,9,10,1],[2,3,4,5,8,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,10,1],[11,5,6,7,8,9,10,1],[2,3,4,5,12,1],[],[],[2,3,4,5,15,12,1],[2,16,5,6,7,8,9,10,1],[],[2,3,4,5,18,10,1],[2,3,4,5,19,12,1],[11,20,5,6,7,8,9,10,1]])

private def row43 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,6),(14,7),(14,13),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12)],11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 42]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[11,13,14,7,8,9,10,1],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[11,18,10,1],[11,19,12,1],[]])

private def row44 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,11),(14,6),(14,7),(15,12),(16,2),(17,16),(18,10),(19,12),(20,14)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.ring 5 17 [5,4,13,11,0,2,16,17],.previous 0,.previous 0,.ring 5 20 [5,6,14,20]]⟩,
   [[5,6,7,8,9,10,1],[2,3,4,5,1],[2,5,6,7,8,9,10,1],[2,3,5,6,7,8,9,10,1],[],[],[],[2,3,4,5,7,8,9,10,1],[2,3,4,5,8,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,10,1],[11,5,6,7,8,9,10,1],[2,3,4,5,12,1],[11,13,5,6,7,8,9,10,1],[],[2,3,4,5,15,12,1],[2,16,5,6,7,8,9,10,1],[],[2,3,4,5,18,10,1],[2,3,4,5,19,12,1],[]])

private def row45 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,6),(14,7),(15,12),(16,2),(17,16),(18,10),(19,12),(20,14)],11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 44,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[11,18,10,1],[11,19,12,1],[11,20,14,7,8,9,10,1]])

private def row46 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,6),(14,7),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12)],14,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 0,.previous 0,.ring 14 8 [14,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 43,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 45]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,14,1],[2,14,7,8,9,10,1],[2,3,14,7,8,9,10,1],[2,3,4,14,7,8,9,10,1],[],[],[],[],[2,3,4,5,6,14,9,10,1],[2,3,4,5,6,14,10,1],[11,14,7,8,9,10,1],[2,3,4,5,6,14,12,1],[],[],[2,3,4,5,6,14,15,12,1],[2,16,14,7,8,9,10,1],[2,16,17,14,7,8,9,10,1],[2,3,4,5,6,14,18,10,1],[2,3,4,5,6,14,19,12,1],[]])

private def row47 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12),(20,6)],20,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 4 [20,6,5,4],.previous 0,.previous 0,.copy 46 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,20,15,16,17,18,19],.ring 20 8 [20,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 14 [20,6,7,14],.previous 0,.previous 0,.ring 20 17 [20,6,5,4,3,2,16,17],.previous 0,.previous 0,.previous 0]⟩,
   [[20,6,7,8,9,10,1],[2,3,4,5,6,20,1],[2,20,6,7,8,9,10,1],[2,3,20,6,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,6,20,9,10,1],[2,3,4,5,6,20,10,1],[11,20,6,7,8,9,10,1],[2,3,4,5,6,20,12,1],[11,13,20,6,7,8,9,10,1],[],[2,3,4,5,6,20,15,12,1],[2,16,20,6,7,8,9,10,1],[],[2,3,4,5,6,20,18,10,1],[2,3,4,5,6,20,19,12,1],[]])

private def row48 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12),(20,6)],11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 47,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[11,18,10,1],[11,19,12,1],[11,20,6,7,8,9,10,1]])

private def row49 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12)],6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 13 [6,5,4,13],.previous 46,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 48]⟩,
   [[6,7,8,9,10,1],[2,3,4,5,6,1],[2,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,4,6,7,8,9,10,1],[],[],[],[2,3,4,5,6,8,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,10,1],[11,6,7,8,9,10,1],[2,3,4,5,6,12,1],[],[],[2,3,4,5,6,15,12,1],[2,16,6,7,8,9,10,1],[2,16,17,6,7,8,9,10,1],[2,3,4,5,6,18,10,1],[2,3,4,5,6,19,12,1],[]])

private def row50 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,6),(14,13),(15,12),(16,3),(17,16),(18,10),(19,12),(20,16)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 13 [5,6,14,13],.ring 5 14 [5,4,13,14],.previous 0,.ring 5 16 [5,4,3,16],.ring 5 17 [5,6,14,13,4,3,16,17],.previous 0,.previous 0,.ring 5 20 [5,6,14,13,4,3,16,20]]⟩,
   [[5,6,7,8,9,10,1],[2,3,4,5,1],[2,5,6,7,8,9,10,1],[2,3,5,6,7,8,9,10,1],[],[],[],[2,3,4,5,7,8,9,10,1],[2,3,4,5,8,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,10,1],[11,5,6,7,8,9,10,1],[2,3,4,5,12,1],[],[],[2,3,4,5,15,12,1],[],[],[2,3,4,5,18,10,1],[2,3,4,5,19,12,1],[]])

private def row51 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,6),(14,7),(15,12),(16,3),(17,16),(18,10),(19,12),(20,16)],14,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 0,.previous 0,.ring 14 8 [14,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 50,.previous 0,.previous 0,.previous 0,.ring 14 17 [14,7,6,5,4,3,16,17],.previous 0,.previous 0,.ring 14 20 [14,7,6,5,4,3,16,20]]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,14,1],[2,14,7,8,9,10,1],[2,3,14,7,8,9,10,1],[2,3,4,14,7,8,9,10,1],[],[],[],[],[2,3,4,5,6,14,9,10,1],[2,3,4,5,6,14,10,1],[11,14,7,8,9,10,1],[2,3,4,5,6,14,12,1],[],[],[2,3,4,5,6,14,15,12,1],[2,3,16,14,7,8,9,10,1],[],[2,3,4,5,6,14,18,10,1],[2,3,4,5,6,14,19,12,1],[]])

private def row52 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(14,8),(15,12),(16,3),(17,16),(18,10),(18,14),(19,12),(20,16)],18,[10,14],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 8 [18,10,9,8],.ring 18 9 [18,14,8,9],.previous 0,.previous 0,.ring 18 12 [18,10,1,12],.previous 0,.previous 0,.ring 18 15 [18,14,8,9,10,1,12,15],.previous 0,.previous 0,.previous 0,.ring 18 19 [18,14,8,9,10,1,12,19],.previous 0]⟩,
   [[18,10,1],[2,3,4,5,6,7,14,18,1],[2,18,10,1],[2,3,18,10,1],[2,3,4,18,10,1],[2,3,4,5,18,10,1],[2,3,4,5,6,18,10,1],[2,3,4,5,6,7,18,10,1],[],[],[],[11,18,10,1],[],[2,3,4,13,18,10,1],[],[],[2,3,16,18,10,1],[2,3,16,17,18,10,1],[],[],[2,3,16,20,18,10,1]])

private def row53 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(14,8),(15,12),(16,3),(17,16),(18,10),(19,12),(20,16)],14,[7,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 51,.previous 0,.previous 0,.ring 14 9 [14,7,8,9],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 15 [14,7,8,9,10,1,12,15],.previous 0,.previous 0,.previous 52,.ring 14 19 [14,7,8,9,10,1,12,19],.previous 0]⟩,
   [[14,8,9,10,1],[2,3,4,5,6,7,14,1],[2,14,8,9,10,1],[2,3,14,8,9,10,1],[2,3,4,14,8,9,10,1],[2,3,4,5,14,8,9,10,1],[],[],[],[],[2,3,4,5,6,7,14,10,1],[11,14,8,9,10,1],[2,3,4,5,6,7,14,12,1],[2,3,4,13,14,8,9,10,1],[],[],[2,3,16,14,8,9,10,1],[2,3,16,17,14,8,9,10,1],[],[],[2,3,16,20,14,8,9,10,1]])

private def row54 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,12),(16,3),(17,6),(17,16),(18,10),(19,12),(20,16)],14,[7,18],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 51,.previous 0,.previous 53,.ring 14 9 [14,7,8,9],.previous 0,.previous 0,.previous 0,.ring 14 13 [14,7,6,17,16,3,4,13],.previous 0,.ring 14 15 [14,7,8,9,10,1,12,15],.previous 0,.ring 14 17 [14,7,6,5,4,3,16,17],.previous 0,.ring 14 19 [14,7,8,9,10,1,12,19],.ring 14 20 [14,7,6,5,4,3,16,20]]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,7,14,1],[2,14,7,8,9,10,1],[2,3,14,7,8,9,10,1],[2,3,4,14,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,6,7,14,10,1],[11,14,7,8,9,10,1],[2,3,4,5,6,7,14,12,1],[],[],[],[2,3,16,14,7,8,9,10,1],[],[],[],[]])

private def row55 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,12),(16,3),(17,16),(18,10),(19,12),(20,16)],6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 13 [6,5,4,13],.previous 51,.previous 0,.previous 0,.previous 54,.previous 0,.previous 0,.copy 54 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,18,19,17]]⟩,
   [[6,7,8,9,10,1],[2,3,4,5,6,1],[2,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,4,6,7,8,9,10,1],[],[],[],[2,3,4,5,6,8,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,10,1],[11,6,7,8,9,10,1],[2,3,4,5,6,12,1],[],[],[2,3,4,5,6,15,12,1],[2,3,16,6,7,8,9,10,1],[],[2,3,4,5,6,18,10,1],[2,3,4,5,6,19,12,1],[]])

private def row56 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12),(16,3),(17,16),(18,10),(19,12)],16,[3,17],[.ring 16 0 [16,3,2,0],.previous 0,.previous 49,.previous 0,.copy 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,14,15],.ring 16 5 [16,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 11 [16,3,2,11],.previous 0,.ring 16 13 [16,3,4,13],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 55]⟩,
   [[],[2,3,16,1],[],[],[],[],[2,3,16,6,7,8,9,10,1],[2,3,16,7,8,9,10,1],[2,3,16,8,9,10,1],[2,3,16,9,10,1],[2,3,16,10,1],[],[2,3,16,12,1],[],[2,3,16,14,7,8,9,10,1],[2,3,16,15,12,1],[],[],[2,3,16,18,10,1],[2,3,16,19,12,1],[]])

private def row57 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12),(16,3),(17,16),(18,10)],12,[1,15],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.copy 41 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 18 [12,1,10,18],.previous 56]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],[2,3,4,5,12,1],[2,3,4,5,6,12,1],[2,3,4,5,6,7,12,1],[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,4,13,12,1],[2,3,4,5,6,7,14,12,1],[],[2,3,16,12,1],[2,3,16,17,12,1],[],[]])

private def row58 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12),(16,3),(17,16)],10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 41,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 57]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],[2,3,4,5,10,1],[2,3,4,5,6,10,1],[2,3,4,5,6,7,10,1],[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,4,13,10,1],[2,3,4,5,6,7,14,10,1],[],[2,3,16,10,1],[2,3,16,17,10,1],[]])

private def row59 : SearchRow × List (List ℕ) :=
  (⟨17,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12),(16,3)],16,[2,3],[.ring 16 0 [16,3,2,0],.previous 0,.previous 0,.previous 0,.copy 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,16,14,15],.ring 16 5 [16,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 11 [16,3,2,11],.previous 0,.ring 16 13 [16,3,4,13],.previous 0,.previous 0,.previous 0,.previous 58]⟩,
   [[],[2,3,16,1],[],[],[],[],[2,3,16,6,7,8,9,10,1],[2,3,16,7,8,9,10,1],[2,3,16,8,9,10,1],[2,3,16,9,10,1],[2,3,16,10,1],[],[2,3,16,12,1],[],[2,3,16,14,7,8,9,10,1],[2,3,16,15,12,1],[],[]])

private def row60 : SearchRow × List (List ℕ) :=
  (⟨16,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12)],3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 11 [3,2,0,11],.previous 0,.previous 14,.previous 0,.previous 0,.previous 59]⟩,
   [[3,4,5,6,7,8,9,10,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,7,8,9,10,1],[2,3,8,9,10,1],[2,3,9,10,1],[2,3,10,1],[],[2,3,12,1],[],[2,3,14,7,8,9,10,1],[2,3,15,12,1],[]])

private def row61 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,10),(13,4),(14,6),(14,7),(15,8),(15,12),(16,11),(17,2),(18,11),(19,14),(20,15)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,8,15,12],.previous 0,.previous 0,.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 0,.ring 9 19 [9,10,12,15,8,7,14,19],.ring 9 20 [9,8,15,20]]⟩,
   [[9,10,1],[2,3,4,5,6,7,8,9,1],[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,7,9,10,1],[],[],[],[11,9,10,1],[],[2,3,4,13,9,10,1],[2,3,4,5,6,14,9,10,1],[],[11,16,9,10,1],[2,17,9,10,1],[11,18,9,10,1],[],[]])

private def row62 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,6),(14,7),(15,12),(16,11),(17,2),(18,11),(19,14),(20,15)],15,[12,20],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 61,.ring 15 9 [15,12,10,9],.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 19 [15,12,10,9,8,7,14,19],.previous 0]⟩,
   [[15,12,1],[],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[2,3,4,5,6,14,15,12,1],[],[11,16,15,12,1],[2,17,15,12,1],[11,18,15,12,1],[],[]])

private def row63 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,6),(14,7),(15,12),(16,11),(17,2),(18,11),(19,14)],15,[8,12],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 [15,12,10,9],.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 19 [15,12,10,9,8,7,14,19],.previous 62]⟩,
   [[15,12,1],[],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[2,3,4,5,6,14,15,12,1],[],[11,16,15,12,1],[2,17,15,12,1],[11,18,15,12,1],[],[]])

private def row64 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,6),(14,7),(15,12),(16,11),(17,2),(18,11),(19,14),(20,10)],12,[1,15],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.copy 63 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 20 [12,1,10,20]]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],[2,3,4,5,12,1],[2,3,4,5,6,12,1],[2,3,4,5,6,7,12,1],[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,4,13,12,1],[2,3,4,5,6,14,12,1],[],[11,16,12,1],[2,17,12,1],[11,18,12,1],[2,3,4,5,6,14,19,12,1],[]])

private def row65 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,6),(14,7),(15,12),(16,11),(17,2),(18,11),(19,14)],10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 63,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 64]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],[2,3,4,5,10,1],[2,3,4,5,6,10,1],[2,3,4,5,6,7,10,1],[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,4,13,10,1],[2,3,4,5,6,14,10,1],[],[11,16,10,1],[2,17,10,1],[11,18,10,1],[2,3,4,5,6,14,19,10,1],[]])

private def row66 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,5),(14,6),(14,7),(15,12),(16,11),(17,2),(18,11)],14,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 0,.previous 0,.ring 14 8 [14,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 13 [14,6,5,13],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 65]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,14,1],[2,14,7,8,9,10,1],[2,3,14,7,8,9,10,1],[2,3,4,14,7,8,9,10,1],[],[],[],[],[2,3,4,5,6,14,9,10,1],[2,3,4,5,6,14,10,1],[11,14,7,8,9,10,1],[2,3,4,5,6,14,12,1],[],[],[2,3,4,5,6,14,15,12,1],[11,16,14,7,8,9,10,1],[2,17,14,7,8,9,10,1],[11,18,14,7,8,9,10,1],[]])

private def row67 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,5),(14,7),(15,12),(16,11),(17,2),(18,11),(19,6),(20,9),(20,19)],19,[6,20],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 66 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,19,15,16,17,18],.ring 19 8 [19,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 14 [19,6,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[19,20,9,10,1],[2,3,4,5,6,19,1],[2,19,20,9,10,1],[2,3,19,20,9,10,1],[2,3,4,19,20,9,10,1],[2,3,4,5,19,20,9,10,1],[],[],[],[2,3,4,5,6,19,9,10,1],[2,3,4,5,6,19,10,1],[11,19,20,9,10,1],[2,3,4,5,6,19,12,1],[2,3,4,13,19,20,9,10,1],[],[2,3,4,5,6,19,15,12,1],[11,16,19,20,9,10,1],[2,17,19,20,9,10,1],[11,18,19,20,9,10,1],[],[]])

private def row68 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(13,5),(14,7),(15,12),(16,11),(17,2),(18,11),(19,6),(20,19)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 67]⟩,
   [[9,10,1],[2,3,4,5,6,7,8,9,1],[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,7,9,10,1],[],[],[],[11,9,10,1],[],[2,3,4,13,9,10,1],[],[],[11,16,9,10,1],[2,17,9,10,1],[11,18,9,10,1],[2,3,4,5,6,19,9,10,1],[]])

private def row69 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,5),(14,7),(15,12),(16,11),(17,2),(18,11),(19,6),(20,19)],10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 68,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],[2,3,4,5,10,1],[2,3,4,5,6,10,1],[2,3,4,5,6,7,10,1],[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,4,13,10,1],[2,3,4,5,6,7,14,10,1],[],[11,16,10,1],[2,17,10,1],[11,18,10,1],[2,3,4,5,6,19,10,1],[2,3,4,5,6,19,20,10,1]])

private def row70 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,5),(14,7),(15,12),(16,11),(17,2),(18,11),(19,6)],19,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 4 [19,6,5,4],.previous 0,.previous 0,.copy 66 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,19,15,16,17,18],.ring 19 8 [19,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 13 [19,6,5,13],.ring 19 14 [19,6,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 69]⟩,
   [[19,6,7,8,9,10,1],[2,3,4,5,6,19,1],[2,19,6,7,8,9,10,1],[2,3,19,6,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,6,19,9,10,1],[2,3,4,5,6,19,10,1],[11,19,6,7,8,9,10,1],[2,3,4,5,6,19,12,1],[],[],[2,3,4,5,6,19,15,12,1],[11,16,19,6,7,8,9,10,1],[2,17,19,6,7,8,9,10,1],[11,18,19,6,7,8,9,10,1],[],[]])

private def row71 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,5),(14,7),(15,12),(16,11),(17,2),(18,11)],6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 13 [6,5,4,13],.previous 66,.previous 0,.previous 0,.previous 0,.previous 0,.previous 70]⟩,
   [[6,7,8,9,10,1],[2,3,4,5,6,1],[2,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,4,6,7,8,9,10,1],[],[],[],[2,3,4,5,6,8,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,10,1],[11,6,7,8,9,10,1],[2,3,4,5,6,12,1],[],[],[2,3,4,5,6,15,12,1],[11,16,6,7,8,9,10,1],[2,17,6,7,8,9,10,1],[11,18,6,7,8,9,10,1],[]])

private def row72 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,5),(14,7),(15,12),(16,11),(17,2)],11,[0,16],[.previous 0,.previous 0,.copy 60 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 17 [11,0,2,17],.previous 71]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[11,13,5,6,7,8,9,10,1],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[]])

private def row73 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(18,6),(19,9),(20,15)],18,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.copy 72 [0,1,2,3,4,5,6,7,8,9,10,11,12,18,14,15,13,17],.previous 0,.previous 0,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 14 [18,6,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[18,6,7,8,9,10,1],[2,3,4,5,18,1],[2,18,6,7,8,9,10,1],[2,3,18,6,7,8,9,10,1],[],[],[],[],[2,3,4,5,18,8,9,10,1],[2,3,4,5,18,9,10,1],[2,3,4,5,18,10,1],[11,18,6,7,8,9,10,1],[2,3,4,5,18,12,1],[11,13,18,6,7,8,9,10,1],[],[2,3,4,5,18,15,12,1],[11,16,18,6,7,8,9,10,1],[2,17,18,6,7,8,9,10,1],[],[2,3,4,5,18,19,9,10,1],[2,3,4,5,18,20,15,12,1]])

private def row74 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(19,9),(20,15)],18,[5,14],[.previous 0,.previous 0,.previous 0,.ring 18 3 [18,5,4,3],.copy 72 [0,1,2,3,4,5,6,7,8,9,10,11,12,18,14,15,13,17],.previous 0,.previous 73,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 13 [18,5,4,3,2,0,11,13],.previous 0,.previous 0,.ring 18 16 [18,5,4,3,2,0,11,16],.ring 18 17 [18,5,4,13,11,0,2,17],.previous 0,.previous 0,.previous 0]⟩,
   [[18,5,6,7,8,9,10,1],[2,3,4,5,18,1],[2,18,5,6,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,18,8,9,10,1],[2,3,4,5,18,9,10,1],[2,3,4,5,18,10,1],[11,18,5,6,7,8,9,10,1],[2,3,4,5,18,12,1],[],[],[2,3,4,5,18,15,12,1],[],[],[],[2,3,4,5,18,19,9,10,1],[2,3,4,5,18,20,15,12,1]])

private def row75 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(13,11),(14,7),(15,8),(15,12),(16,11),(17,2),(18,5),(19,9)],15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 [15,12,10,9],.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 19 [15,8,9,19],.previous 74]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[11,13,15,12,1],[],[],[11,16,15,12,1],[2,17,15,12,1],[2,3,4,5,18,15,12,1],[],[]])

private def row76 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(19,9)],15,[12,19],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 75,.ring 15 9 [15,12,10,9],.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,12,1,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 74]⟩,
   [[15,12,1],[],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[11,13,15,12,1],[],[],[11,16,15,12,1],[2,17,15,12,1],[2,3,4,5,18,15,12,1],[],[]])

private def row77 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,8),(15,12),(16,11),(17,2),(18,5),(19,9),(20,11)],15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 [15,12,10,9],.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 19 [15,8,9,19],.previous 0]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[],[],[11,16,15,12,1],[2,17,15,12,1],[2,3,4,5,18,15,12,1],[],[11,20,15,12,1]])

private def row78 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,11),(17,2),(18,5),(19,9),(20,11)],15,[12,19],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 77,.ring 15 9 [15,12,10,9],.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,12,1,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[15,12,1],[],[2,15,12,1],[2,3,15,12,1],[2,3,4,15,12,1],[2,3,4,5,15,12,1],[2,3,4,5,6,15,12,1],[2,3,4,5,6,7,15,12,1],[],[],[],[11,15,12,1],[],[2,3,4,13,15,12,1],[],[],[11,16,15,12,1],[2,17,15,12,1],[2,3,4,5,18,15,12,1],[],[11,20,15,12,1]])

private def row79 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,11),(17,2),(18,5),(19,9)],11,[0,16],[.previous 0,.previous 0,.copy 60 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 76,.previous 0,.previous 0,.previous 0,.ring 11 17 [11,0,2,17],.previous 0,.previous 0,.previous 78]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[11,18,5,6,7,8,9,10,1],[11,19,9,10,1],[]])

private def row80 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,11),(17,2),(18,5)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 0,.previous 79]⟩,
   [[9,10,1],[2,3,4,5,6,7,8,9,1],[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,6,9,10,1],[2,3,4,5,6,7,9,10,1],[],[],[],[11,9,10,1],[],[2,3,4,13,9,10,1],[],[],[11,16,9,10,1],[2,17,9,10,1],[2,3,4,5,18,9,10,1],[]])

private def row81 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(18,6),(19,10),(20,12)],18,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.copy 72 [0,1,2,3,4,5,6,7,8,9,10,11,12,18,14,15,13,17],.previous 0,.previous 0,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 14 [18,6,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[18,6,7,8,9,10,1],[2,3,4,5,18,1],[2,18,6,7,8,9,10,1],[2,3,18,6,7,8,9,10,1],[],[],[],[],[2,3,4,5,18,8,9,10,1],[2,3,4,5,18,9,10,1],[2,3,4,5,18,10,1],[11,18,6,7,8,9,10,1],[2,3,4,5,18,12,1],[11,13,18,6,7,8,9,10,1],[],[2,3,4,5,18,15,12,1],[11,16,18,6,7,8,9,10,1],[2,17,18,6,7,8,9,10,1],[],[2,3,4,5,18,19,10,1],[2,3,4,5,18,20,12,1]])

private def row82 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(19,10),(20,12)],18,[5,14],[.previous 0,.previous 0,.previous 0,.ring 18 3 [18,5,4,3],.copy 72 [0,1,2,3,4,5,6,7,8,9,10,11,12,18,14,15,13,17],.previous 0,.previous 81,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 13 [18,5,4,3,2,0,11,13],.previous 0,.previous 0,.ring 18 16 [18,5,4,3,2,0,11,16],.ring 18 17 [18,5,4,13,11,0,2,17],.previous 0,.previous 0,.previous 0]⟩,
   [[18,5,6,7,8,9,10,1],[2,3,4,5,18,1],[2,18,5,6,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,18,8,9,10,1],[2,3,4,5,18,9,10,1],[2,3,4,5,18,10,1],[11,18,5,6,7,8,9,10,1],[2,3,4,5,18,12,1],[],[],[2,3,4,5,18,15,12,1],[],[],[],[2,3,4,5,18,19,10,1],[2,3,4,5,18,20,12,1]])

private def row83 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,12),(16,11),(17,2),(18,5),(19,10),(20,12)],11,[0,16],[.previous 0,.previous 0,.copy 60 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 82,.previous 0,.previous 0,.previous 0,.ring 11 17 [11,0,2,17],.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[],[],[11,18,5,6,7,8,9,10,1],[11,19,10,1],[11,20,12,1]])

private def row84 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,12),(16,11),(17,2),(18,5),(19,10)],12,[1,15],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.copy 80 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 19 [12,1,10,19],.previous 83]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],[2,3,4,5,12,1],[2,3,4,5,6,12,1],[2,3,4,5,6,7,12,1],[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,4,13,12,1],[2,3,4,5,6,7,14,12,1],[],[11,16,12,1],[2,17,12,1],[2,3,4,5,18,12,1],[],[]])

private def row85 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,12),(16,11),(17,2),(18,5)],10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 80,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 0,.previous 84]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],[2,3,4,5,10,1],[2,3,4,5,6,10,1],[2,3,4,5,6,7,10,1],[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,4,13,10,1],[2,3,4,5,6,7,14,10,1],[],[11,16,10,1],[2,17,10,1],[2,3,4,5,18,10,1],[]])

private def row86 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,12),(16,11),(17,2)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 72,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.previous 0,.previous 85]⟩,
   [[5,6,7,8,9,10,1],[2,3,4,5,1],[2,5,6,7,8,9,10,1],[2,3,5,6,7,8,9,10,1],[],[],[],[2,3,4,5,7,8,9,10,1],[2,3,4,5,8,9,10,1],[2,3,4,5,9,10,1],[2,3,4,5,10,1],[11,5,6,7,8,9,10,1],[2,3,4,5,12,1],[],[],[2,3,4,5,15,12,1],[11,16,5,6,7,8,9,10,1],[2,17,5,6,7,8,9,10,1],[]])

private def row87 : SearchRow × List (List ℕ) :=
  (⟨17,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,12),(16,11)],2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 60 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],.previous 0,.ring 2 13 [2,3,4,13],.previous 0,.previous 0,.ring 2 16 [2,0,11,16],.previous 86]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,1],[2,5,6,7,8,9,10,1],[2,6,7,8,9,10,1],[2,7,8,9,10,1],[2,8,9,10,1],[2,9,10,1],[2,10,1],[],[2,12,1],[],[2,14,7,8,9,10,1],[2,15,12,1],[],[]])

private def row88 : SearchRow × List (List ℕ) :=
  (⟨16,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(15,12)],11,[0,13],[.previous 0,.previous 0,.previous 60,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 87]⟩,
   [[],[11,1],[],[],[11,4,5,6,7,8,9,10,1],[11,5,6,7,8,9,10,1],[11,6,7,8,9,10,1],[11,7,8,9,10,1],[11,8,9,10,1],[11,9,10,1],[11,10,1],[],[11,12,1],[],[11,14,7,8,9,10,1],[11,15,12,1],[]])

private def row89 : SearchRow × List (List ℕ) :=
  (⟨15,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7)],12,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 88]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],[2,3,4,5,12,1],[2,3,4,5,6,12,1],[2,3,4,5,6,7,12,1],[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,4,13,12,1],[2,3,4,5,6,7,14,12,1],[]])

private def row90 : SearchRow × List (List ℕ) :=
  (⟨14,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4)],7,[6,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 89]⟩,
   [[7,8,9,10,1],[2,3,4,5,6,7,1],[2,7,8,9,10,1],[2,3,7,8,9,10,1],[2,3,4,7,8,9,10,1],[2,3,4,5,7,8,9,10,1],[],[],[],[2,3,4,5,6,7,9,10,1],[2,3,4,5,6,7,10,1],[11,7,8,9,10,1],[2,3,4,5,6,7,12,1],[2,3,4,13,7,8,9,10,1],[]])

private def row91 : SearchRow × List (List ℕ) :=
  (⟨13,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1)],4,[3,5],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 90]⟩,
   [[4,5,6,7,8,9,10,1],[2,3,4,1],[2,4,5,6,7,8,9,10,1],[],[],[],[2,3,4,6,7,8,9,10,1],[2,3,4,7,8,9,10,1],[2,3,4,8,9,10,1],[2,3,4,9,10,1],[2,3,4,10,1],[11,4,5,6,7,8,9,10,1],[2,3,4,12,1],[]])

private def row92 : SearchRow × List (List ℕ) :=
  (⟨12,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0)],1,[10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 91]⟩,
   [[1],[],[2,1],[2,3,1],[2,3,4,1],[2,3,4,5,1],[2,3,4,5,6,1],[2,3,4,5,6,7,1],[2,3,4,5,6,7,8,1],[2,3,4,5,6,7,8,9,1],[],[11,1],[]])

private def row93 : SearchRow × List (List ℕ) :=
  (⟨11,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9)],0,[2],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 92]⟩,
   [[],[1],[],[3,4,5,6,7,8,9,10,1],[4,5,6,7,8,9,10,1],[5,6,7,8,9,10,1],[6,7,8,9,10,1],[7,8,9,10,1],[8,9,10,1],[9,10,1],[10,1],[]])

private def entry (i : ℕ) : SearchRow × List (List ℕ) :=
  (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then row0 else row1) else (if i < 3 then row2 else (if i < 4 then row3 else row4))) else (if i < 8 then (if i < 6 then row5 else (if i < 7 then row6 else row7)) else (if i < 9 then row8 else (if i < 10 then row9 else row10)))) else (if i < 17 then (if i < 14 then (if i < 12 then row11 else (if i < 13 then row12 else row13)) else (if i < 15 then row14 else (if i < 16 then row15 else row16))) else (if i < 20 then (if i < 18 then row17 else (if i < 19 then row18 else row19)) else (if i < 21 then row20 else (if i < 22 then row21 else row22))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then row23 else (if i < 25 then row24 else row25)) else (if i < 27 then row26 else (if i < 28 then row27 else row28))) else (if i < 32 then (if i < 30 then row29 else (if i < 31 then row30 else row31)) else (if i < 33 then row32 else (if i < 34 then row33 else row34)))) else (if i < 41 then (if i < 38 then (if i < 36 then row35 else (if i < 37 then row36 else row37)) else (if i < 39 then row38 else (if i < 40 then row39 else row40))) else (if i < 44 then (if i < 42 then row41 else (if i < 43 then row42 else row43)) else (if i < 45 then row44 else (if i < 46 then row45 else row46)))))) else (if i < 70 then (if i < 58 then (if i < 52 then (if i < 49 then (if i < 48 then row47 else row48) else (if i < 50 then row49 else (if i < 51 then row50 else row51))) else (if i < 55 then (if i < 53 then row52 else (if i < 54 then row53 else row54)) else (if i < 56 then row55 else (if i < 57 then row56 else row57)))) else (if i < 64 then (if i < 61 then (if i < 59 then row58 else (if i < 60 then row59 else row60)) else (if i < 62 then row61 else (if i < 63 then row62 else row63))) else (if i < 67 then (if i < 65 then row64 else (if i < 66 then row65 else row66)) else (if i < 68 then row67 else (if i < 69 then row68 else row69))))) else (if i < 82 then (if i < 76 then (if i < 73 then (if i < 71 then row70 else (if i < 72 then row71 else row72)) else (if i < 74 then row73 else (if i < 75 then row74 else row75))) else (if i < 79 then (if i < 77 then row76 else (if i < 78 then row77 else row78)) else (if i < 80 then row79 else (if i < 81 then row80 else row81)))) else (if i < 88 then (if i < 85 then (if i < 83 then row82 else (if i < 84 then row83 else row84)) else (if i < 86 then row85 else (if i < 87 then row86 else row87))) else (if i < 91 then (if i < 89 then row88 else (if i < 90 then row89 else row90)) else (if i < 92 then row91 else (if i < 93 then row92 else row93)))))))

private def db (i : ℕ) : SearchRow := (entry i).1
private def routes (i j : ℕ) : List ℕ := (entry i).2[j]?.getD []
private def guard (i j _k : ℕ) (E : EdgeList) : Bool :=
  shortcutOK E 10 (routes i j)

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch5 : ∀ j : Fin 2, guardedRowValid db guard 21 (0+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch6 : ∀ j : Fin 3, guardedRowValid db guard 21 (2+j.val) = true :=
  by decide +kernel

private theorem batch4 : ∀ j : Fin 5, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 2) (right := 3) batch5 batch6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch8 : ∀ j : Fin 3, guardedRowValid db guard 21 (5+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch9 : ∀ j : Fin 3, guardedRowValid db guard 21 (8+j.val) = true :=
  by decide +kernel

private theorem batch7 : ∀ j : Fin 6, guardedRowValid db guard 21 (5+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 5) (left := 3) (right := 3) batch8 batch9

private theorem batch3 : ∀ j : Fin 11, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 5) (right := 6) batch4 batch7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch12 : ∀ j : Fin 3, guardedRowValid db guard 21 (11+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch13 : ∀ j : Fin 3, guardedRowValid db guard 21 (14+j.val) = true :=
  by decide +kernel

private theorem batch11 : ∀ j : Fin 6, guardedRowValid db guard 21 (11+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 11) (left := 3) (right := 3) batch12 batch13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch15 : ∀ j : Fin 3, guardedRowValid db guard 21 (17+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch16 : ∀ j : Fin 3, guardedRowValid db guard 21 (20+j.val) = true :=
  by decide +kernel

private theorem batch14 : ∀ j : Fin 6, guardedRowValid db guard 21 (17+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 17) (left := 3) (right := 3) batch15 batch16

private theorem batch10 : ∀ j : Fin 12, guardedRowValid db guard 21 (11+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 11) (left := 6) (right := 6) batch11 batch14

private theorem batch2 : ∀ j : Fin 23, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 11) (right := 12) batch3 batch10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch20 : ∀ j : Fin 3, guardedRowValid db guard 21 (23+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch21 : ∀ j : Fin 3, guardedRowValid db guard 21 (26+j.val) = true :=
  by decide +kernel

private theorem batch19 : ∀ j : Fin 6, guardedRowValid db guard 21 (23+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 23) (left := 3) (right := 3) batch20 batch21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch23 : ∀ j : Fin 3, guardedRowValid db guard 21 (29+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch24 : ∀ j : Fin 3, guardedRowValid db guard 21 (32+j.val) = true :=
  by decide +kernel

private theorem batch22 : ∀ j : Fin 6, guardedRowValid db guard 21 (29+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 29) (left := 3) (right := 3) batch23 batch24

private theorem batch18 : ∀ j : Fin 12, guardedRowValid db guard 21 (23+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 23) (left := 6) (right := 6) batch19 batch22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch27 : ∀ j : Fin 3, guardedRowValid db guard 21 (35+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch28 : ∀ j : Fin 3, guardedRowValid db guard 21 (38+j.val) = true :=
  by decide +kernel

private theorem batch26 : ∀ j : Fin 6, guardedRowValid db guard 21 (35+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 35) (left := 3) (right := 3) batch27 batch28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch30 : ∀ j : Fin 3, guardedRowValid db guard 21 (41+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch31 : ∀ j : Fin 3, guardedRowValid db guard 21 (44+j.val) = true :=
  by decide +kernel

private theorem batch29 : ∀ j : Fin 6, guardedRowValid db guard 21 (41+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 41) (left := 3) (right := 3) batch30 batch31

private theorem batch25 : ∀ j : Fin 12, guardedRowValid db guard 21 (35+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 35) (left := 6) (right := 6) batch26 batch29

private theorem batch17 : ∀ j : Fin 24, guardedRowValid db guard 21 (23+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 23) (left := 12) (right := 12) batch18 batch25

private theorem batch1 : ∀ j : Fin 47, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 23) (right := 24) batch2 batch17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch36 : ∀ j : Fin 2, guardedRowValid db guard 21 (47+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch37 : ∀ j : Fin 3, guardedRowValid db guard 21 (49+j.val) = true :=
  by decide +kernel

private theorem batch35 : ∀ j : Fin 5, guardedRowValid db guard 21 (47+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 47) (left := 2) (right := 3) batch36 batch37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch39 : ∀ j : Fin 3, guardedRowValid db guard 21 (52+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch40 : ∀ j : Fin 3, guardedRowValid db guard 21 (55+j.val) = true :=
  by decide +kernel

private theorem batch38 : ∀ j : Fin 6, guardedRowValid db guard 21 (52+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 52) (left := 3) (right := 3) batch39 batch40

private theorem batch34 : ∀ j : Fin 11, guardedRowValid db guard 21 (47+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 47) (left := 5) (right := 6) batch35 batch38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch43 : ∀ j : Fin 3, guardedRowValid db guard 21 (58+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch44 : ∀ j : Fin 3, guardedRowValid db guard 21 (61+j.val) = true :=
  by decide +kernel

private theorem batch42 : ∀ j : Fin 6, guardedRowValid db guard 21 (58+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 58) (left := 3) (right := 3) batch43 batch44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch46 : ∀ j : Fin 3, guardedRowValid db guard 21 (64+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch47 : ∀ j : Fin 3, guardedRowValid db guard 21 (67+j.val) = true :=
  by decide +kernel

private theorem batch45 : ∀ j : Fin 6, guardedRowValid db guard 21 (64+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 64) (left := 3) (right := 3) batch46 batch47

private theorem batch41 : ∀ j : Fin 12, guardedRowValid db guard 21 (58+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 58) (left := 6) (right := 6) batch42 batch45

private theorem batch33 : ∀ j : Fin 23, guardedRowValid db guard 21 (47+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 47) (left := 11) (right := 12) batch34 batch41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch51 : ∀ j : Fin 3, guardedRowValid db guard 21 (70+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch52 : ∀ j : Fin 3, guardedRowValid db guard 21 (73+j.val) = true :=
  by decide +kernel

private theorem batch50 : ∀ j : Fin 6, guardedRowValid db guard 21 (70+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 70) (left := 3) (right := 3) batch51 batch52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch54 : ∀ j : Fin 3, guardedRowValid db guard 21 (76+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch55 : ∀ j : Fin 3, guardedRowValid db guard 21 (79+j.val) = true :=
  by decide +kernel

private theorem batch53 : ∀ j : Fin 6, guardedRowValid db guard 21 (76+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 76) (left := 3) (right := 3) batch54 batch55

private theorem batch49 : ∀ j : Fin 12, guardedRowValid db guard 21 (70+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 70) (left := 6) (right := 6) batch50 batch53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch58 : ∀ j : Fin 3, guardedRowValid db guard 21 (82+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch59 : ∀ j : Fin 3, guardedRowValid db guard 21 (85+j.val) = true :=
  by decide +kernel

private theorem batch57 : ∀ j : Fin 6, guardedRowValid db guard 21 (82+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 82) (left := 3) (right := 3) batch58 batch59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch61 : ∀ j : Fin 3, guardedRowValid db guard 21 (88+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch62 : ∀ j : Fin 3, guardedRowValid db guard 21 (91+j.val) = true :=
  by decide +kernel

private theorem batch60 : ∀ j : Fin 6, guardedRowValid db guard 21 (88+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 88) (left := 3) (right := 3) batch61 batch62

private theorem batch56 : ∀ j : Fin 12, guardedRowValid db guard 21 (82+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 82) (left := 6) (right := 6) batch57 batch60

private theorem batch48 : ∀ j : Fin 24, guardedRowValid db guard 21 (70+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 70) (left := 12) (right := 12) batch49 batch56

private theorem batch32 : ∀ j : Fin 47, guardedRowValid db guard 21 (47+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 47) (left := 23) (right := 24) batch33 batch48

private theorem batch0 : ∀ j : Fin 94, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 47) (right := 47) batch1 batch32

private theorem allRows (i : Fin 94) : guardedRowValid db guard 21 i = true := by
  simpa using batch0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected) (distance : G.dist a b = 10)
    (cap : Fintype.card V ≤ 21) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) : Dyadic G :=
  geodesic_conclude (total := 94) (root := 93) G connected (by decide) distance cap floor ordinary
    db routes [0,1,2,3,4,5,6,7,8,9,10] (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.Distance10

namespace Erdos64BoundedCycles.Distance11

open SimpleGraph

private def row0 : SearchRow × List (List ℕ) :=
  (⟨21,[(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,3),(14,4),(15,8),(16,13),(17,6),(18,15),(19,4),(19,12),(20,16)],19,[4,12],[.previous 0,.previous 0,.ring 19 2 [19,4,3,2],.ring 19 3 [19,4,14,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 14 [19,4,3,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[19,4,5,6,7,8,9,10,11,1],[12,19,1],[],[],[],[12,19,5,6,7,8,9,10,11,1],[12,19,6,7,8,9,10,11,1],[12,19,7,8,9,10,11,1],[12,19,8,9,10,11,1],[12,19,9,10,11,1],[12,19,10,11,1],[12,19,11,1],[],[12,19,13,1],[],[12,19,15,8,9,10,11,1],[12,19,16,13,1],[12,19,17,6,7,8,9,10,11,1],[12,19,18,15,8,9,10,11,1],[],[12,19,20,16,13,1]])

private def row1 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,3),(14,4),(15,8),(16,13),(17,6),(18,15),(19,12),(20,16)],19,[12,14],[.ring 19 0 [19,12,2,0],.previous 0,.ring 19 2 [19,12,0,2],.ring 19 3 [19,12,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[12,19,1],[],[],[],[12,19,5,6,7,8,9,10,11,1],[12,19,6,7,8,9,10,11,1],[12,19,7,8,9,10,11,1],[12,19,8,9,10,11,1],[12,19,9,10,11,1],[12,19,10,11,1],[12,19,11,1],[],[12,19,13,1],[],[12,19,15,8,9,10,11,1],[12,19,16,13,1],[12,19,17,6,7,8,9,10,11,1],[12,19,18,15,8,9,10,11,1],[],[12,19,20,16,13,1]])

private def row2 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(13,11),(14,3),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12)],16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 18 [16,13,11,10,9,8,15,18],.previous 0,.previous 1]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],[2,3,4,5,16,13,1],[2,3,4,5,6,16,13,1],[2,3,4,5,6,7,16,13,1],[2,3,4,5,6,7,8,16,13,1],[],[],[],[12,16,13,1],[],[2,3,14,16,13,1],[2,3,4,5,6,7,15,16,13,1],[],[2,3,4,5,6,17,16,13,1],[],[12,19,16,13,1],[]])

private def row3 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,3),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12),(20,11)],13,[1,16],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 20 [13,1,11,20]]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],[2,3,4,5,6,7,13,1],[2,3,4,5,6,7,8,13,1],[2,3,4,5,6,7,8,9,13,1],[],[],[12,13,1],[],[2,3,14,13,1],[2,3,4,5,6,7,15,13,1],[],[2,3,4,5,6,17,13,1],[2,3,4,5,6,7,15,18,13,1],[12,19,13,1],[]])

private def row4 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,3),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12)],11,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 2,.previous 0,.previous 0,.ring 11 16 [11,1,13,16],.previous 0,.previous 0,.previous 0,.previous 3]⟩,
   [[11,1],[],[2,11,1],[2,3,11,1],[2,3,4,11,1],[2,3,4,5,11,1],[2,3,4,5,6,11,1],[2,3,4,5,6,7,11,1],[2,3,4,5,6,7,8,11,1],[2,3,4,5,6,7,8,9,11,1],[],[],[12,11,1],[],[2,3,14,11,1],[2,3,4,5,6,7,15,11,1],[],[2,3,4,5,6,17,11,1],[2,3,4,5,6,7,15,18,11,1],[12,19,11,1],[]])

private def row5 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,3),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15)],12,[0,2],[.previous 0,.previous 0,.previous 0,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 14 [12,2,3,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 4]⟩,
   [[],[12,1],[],[],[12,4,5,6,7,8,9,10,11,1],[12,5,6,7,8,9,10,11,1],[12,6,7,8,9,10,11,1],[12,7,8,9,10,11,1],[12,8,9,10,11,1],[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,8,9,10,11,1],[12,16,13,1],[12,17,6,7,8,9,10,11,1],[12,18,15,8,9,10,11,1],[]])

private def row6 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,4),(14,12),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3),(20,16)],14,[4,12],[.previous 0,.previous 0,.ring 14 2 [14,4,3,2],.copy 5 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 19 [14,4,3,19],.previous 0]⟩,
   [[14,4,5,6,7,8,9,10,11,1],[12,14,1],[],[],[],[12,14,5,6,7,8,9,10,11,1],[12,14,6,7,8,9,10,11,1],[12,14,7,8,9,10,11,1],[12,14,8,9,10,11,1],[12,14,9,10,11,1],[12,14,10,11,1],[12,14,11,1],[],[12,14,13,1],[],[12,14,15,8,9,10,11,1],[12,14,16,13,1],[12,14,17,6,7,8,9,10,11,1],[12,14,18,15,8,9,10,11,1],[],[12,14,20,16,13,1]])

private def row7 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3),(20,16)],12,[0,2],[.previous 0,.previous 0,.previous 0,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 6,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 19 [12,2,3,19],.previous 0]⟩,
   [[],[12,1],[],[],[12,4,5,6,7,8,9,10,11,1],[12,5,6,7,8,9,10,11,1],[12,6,7,8,9,10,11,1],[12,7,8,9,10,11,1],[12,8,9,10,11,1],[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,8,9,10,11,1],[12,16,13,1],[12,17,6,7,8,9,10,11,1],[12,18,15,8,9,10,11,1],[],[12,20,16,13,1]])

private def row8 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(13,11),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3)],16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 18 [16,13,11,10,9,8,15,18],.previous 0,.previous 7]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],[2,3,4,5,16,13,1],[2,3,4,5,6,16,13,1],[2,3,4,5,6,7,16,13,1],[2,3,4,5,6,7,8,16,13,1],[],[],[],[12,16,13,1],[],[2,3,4,14,16,13,1],[2,3,4,5,6,7,15,16,13,1],[],[2,3,4,5,6,17,16,13,1],[],[2,3,19,16,13,1],[]])

private def row9 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3),(20,11)],13,[1,16],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.copy 8 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 20 [13,1,11,20]]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],[2,3,4,5,6,7,13,1],[2,3,4,5,6,7,8,13,1],[2,3,4,5,6,7,8,9,13,1],[],[],[12,13,1],[],[2,3,4,14,13,1],[2,3,4,5,6,7,15,13,1],[],[2,3,4,5,6,17,13,1],[2,3,4,5,6,7,15,18,13,1],[2,3,19,13,1],[]])

private def row10 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3)],11,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 8,.previous 0,.previous 0,.ring 11 16 [11,1,13,16],.previous 0,.previous 0,.previous 0,.previous 9]⟩,
   [[11,1],[],[2,11,1],[2,3,11,1],[2,3,4,11,1],[2,3,4,5,11,1],[2,3,4,5,6,11,1],[2,3,4,5,6,7,11,1],[2,3,4,5,6,7,8,11,1],[2,3,4,5,6,7,8,9,11,1],[],[],[12,11,1],[],[2,3,4,14,11,1],[2,3,4,5,6,7,15,11,1],[],[2,3,4,5,6,17,11,1],[2,3,4,5,6,7,15,18,11,1],[2,3,19,11,1],[]])

private def row11 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15)],3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 12 [3,2,0,12],.previous 0,.previous 5,.previous 0,.previous 0,.previous 0,.previous 0,.previous 10]⟩,
   [[3,4,5,6,7,8,9,10,11,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,11,1],[2,3,6,7,8,9,10,11,1],[2,3,7,8,9,10,11,1],[2,3,8,9,10,11,1],[2,3,9,10,11,1],[2,3,10,11,1],[2,3,11,1],[],[2,3,13,1],[],[2,3,15,8,9,10,11,1],[2,3,16,13,1],[2,3,17,6,7,8,9,10,11,1],[2,3,18,15,8,9,10,11,1],[]])

private def row12 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(13,11),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12),(20,2)],16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 18 [16,13,11,10,9,8,15,18],.previous 0,.previous 0]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],[2,3,4,5,16,13,1],[2,3,4,5,6,16,13,1],[2,3,4,5,6,7,16,13,1],[2,3,4,5,6,7,8,16,13,1],[],[],[],[12,16,13,1],[],[2,3,4,14,16,13,1],[2,3,4,5,6,7,15,16,13,1],[],[2,3,4,5,6,17,16,13,1],[],[12,19,16,13,1],[2,20,16,13,1]])

private def row13 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12),(20,2)],11,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 12,.previous 0,.previous 0,.ring 11 16 [11,1,13,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[11,1],[],[2,11,1],[2,3,11,1],[2,3,4,11,1],[2,3,4,5,11,1],[2,3,4,5,6,11,1],[2,3,4,5,6,7,11,1],[2,3,4,5,6,7,8,11,1],[2,3,4,5,6,7,8,9,11,1],[],[],[12,11,1],[],[2,3,4,14,11,1],[2,3,4,5,6,7,15,11,1],[],[2,3,4,5,6,17,11,1],[2,3,4,5,6,7,15,18,11,1],[12,19,11,1],[2,20,11,1]])

private def row14 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12)],2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 11 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],.previous 0,.ring 2 14 [2,3,4,14],.previous 0,.previous 0,.previous 0,.previous 0,.ring 2 19 [2,0,12,19],.previous 13]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,11,1],[2,5,6,7,8,9,10,11,1],[2,6,7,8,9,10,11,1],[2,7,8,9,10,11,1],[2,8,9,10,11,1],[2,9,10,11,1],[2,10,11,1],[2,11,1],[],[2,13,1],[],[2,15,8,9,10,11,1],[2,16,13,1],[2,17,6,7,8,9,10,11,1],[2,18,15,8,9,10,11,1],[],[]])

private def row15 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15)],12,[0,14],[.previous 0,.previous 0,.previous 11,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 14]⟩,
   [[],[12,1],[],[],[12,4,5,6,7,8,9,10,11,1],[12,5,6,7,8,9,10,11,1],[12,6,7,8,9,10,11,1],[12,7,8,9,10,11,1],[12,8,9,10,11,1],[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,8,9,10,11,1],[12,16,13,1],[12,17,6,7,8,9,10,11,1],[12,18,15,8,9,10,11,1],[]])

private def row16 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(15,8),(16,13),(17,6)],15,[7,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 6 [15,8,7,6],.previous 0,.previous 0,.ring 15 9 [15,7,8,9],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 17 [15,7,6,17],.previous 15]⟩,
   [[15,8,9,10,11,1],[2,3,4,5,6,7,15,1],[2,15,8,9,10,11,1],[2,3,15,8,9,10,11,1],[2,3,4,15,8,9,10,11,1],[2,3,4,5,15,8,9,10,11,1],[],[],[],[],[2,3,4,5,6,7,15,10,11,1],[2,3,4,5,6,7,15,11,1],[12,15,8,9,10,11,1],[2,3,4,5,6,7,15,13,1],[2,3,4,14,15,8,9,10,11,1],[],[2,3,4,5,6,7,15,16,13,1],[],[]])

private def row17 : SearchRow × List (List ℕ) :=
  (⟨17,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(15,8),(16,13)],6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 14 [6,5,4,14],.ring 6 15 [6,7,8,15],.previous 0,.previous 16]⟩,
   [[6,7,8,9,10,11,1],[2,3,4,5,6,1],[2,6,7,8,9,10,11,1],[2,3,6,7,8,9,10,11,1],[2,3,4,6,7,8,9,10,11,1],[],[],[],[2,3,4,5,6,8,9,10,11,1],[2,3,4,5,6,9,10,11,1],[2,3,4,5,6,10,11,1],[2,3,4,5,6,11,1],[12,6,7,8,9,10,11,1],[2,3,4,5,6,13,1],[],[],[2,3,4,5,6,16,13,1],[]])

private def row18 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(11,1),(11,10),(12,0),(13,1),(14,3),(15,7),(16,10),(16,13),(18,5),(18,17),(19,12),(20,17)],11,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 13 [11,10,16,13],.previous 0,.previous 0,.ring 11 16 [11,1,13,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[11,1],[],[2,11,1],[2,3,11,1],[2,3,4,11,1],[2,3,4,5,11,1],[2,3,4,5,6,11,1],[2,3,4,5,6,7,11,1],[2,3,4,5,6,7,8,11,1],[2,3,4,5,6,7,8,9,11,1],[],[],[12,11,1],[],[2,3,14,11,1],[2,3,4,5,6,7,15,11,1],[],[2,3,4,5,18,17,11,1],[2,3,4,5,18,11,1],[12,19,11,1],[2,3,4,5,18,17,20,11,1]])

private def row19 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,3),(15,7),(16,13),(18,5),(18,17),(19,12),(20,17)],10,[9,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 10 13 [10,11,1,13],.previous 0,.previous 0,.previous 18,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[10,11,1],[2,3,4,5,6,7,8,9,10,1],[2,10,11,1],[2,3,10,11,1],[2,3,4,10,11,1],[2,3,4,5,10,11,1],[2,3,4,5,6,10,11,1],[2,3,4,5,6,7,10,11,1],[2,3,4,5,6,7,8,10,11,1],[],[],[],[12,10,11,1],[],[2,3,14,10,11,1],[2,3,4,5,6,7,15,10,11,1],[],[2,3,4,5,18,17,10,11,1],[2,3,4,5,18,10,11,1],[12,19,10,11,1],[2,3,4,5,18,17,20,10,11,1]])

private def row20 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,3),(14,4),(15,7),(16,13),(17,8),(18,5),(18,17),(19,12)],17,[8,18],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 6 [17,8,7,6],.copy 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,16],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 15 [17,8,7,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 19]⟩,
   [[17,8,9,10,11,1],[2,3,4,5,18,17,1],[2,17,8,9,10,11,1],[2,3,17,8,9,10,11,1],[2,3,4,17,8,9,10,11,1],[2,3,4,5,17,8,9,10,11,1],[],[],[],[2,3,4,5,18,17,9,10,11,1],[2,3,4,5,18,17,10,11,1],[2,3,4,5,18,17,11,1],[12,17,8,9,10,11,1],[2,3,4,5,18,17,13,1],[2,3,14,17,8,9,10,11,1],[],[2,3,4,5,18,17,16,13,1],[],[],[12,19,17,8,9,10,11,1],[]])

private def row21 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(13,11),(14,3),(15,7),(16,13),(17,8),(18,17),(19,12),(20,5)],16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 17 [16,13,1,11,10,9,8,17],.ring 16 18 [16,13,11,10,9,8,17,18],.previous 0,.previous 0]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],[2,3,4,5,16,13,1],[2,3,4,5,6,16,13,1],[2,3,4,5,6,7,16,13,1],[2,3,4,5,6,7,8,16,13,1],[],[],[],[12,16,13,1],[],[2,3,14,16,13,1],[2,3,4,5,6,7,15,16,13,1],[],[],[],[12,19,16,13,1],[2,3,4,5,20,16,13,1]])

private def row22 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,3),(15,7),(16,13),(17,8),(18,17),(19,12),(20,5)],13,[1,16],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.previous 21,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 18 [13,1,11,10,9,8,17,18],.previous 0,.previous 0]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],[2,3,4,5,6,7,13,1],[2,3,4,5,6,7,8,13,1],[2,3,4,5,6,7,8,9,13,1],[],[],[12,13,1],[],[2,3,14,13,1],[2,3,4,5,6,7,15,13,1],[],[2,3,4,5,6,7,8,17,13,1],[],[12,19,13,1],[2,3,4,5,20,13,1]])

private def row23 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,3),(14,4),(15,7),(16,13),(17,8),(18,17),(19,12)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,4,3,14],.ring 5 15 [5,6,7,15],.previous 0,.previous 0,.previous 20,.previous 0,.previous 22]⟩,
   [[5,6,7,8,9,10,11,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,1],[2,3,5,6,7,8,9,10,11,1],[],[],[],[2,3,4,5,7,8,9,10,11,1],[2,3,4,5,8,9,10,11,1],[2,3,4,5,9,10,11,1],[2,3,4,5,10,11,1],[2,3,4,5,11,1],[12,5,6,7,8,9,10,11,1],[2,3,4,5,13,1],[],[],[2,3,4,5,16,13,1],[2,3,4,5,17,8,9,10,11,1],[],[12,19,5,6,7,8,9,10,11,1],[]])

private def row24 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,3),(14,4),(15,7),(16,13),(17,8),(18,17)],12,[0,2],[.previous 0,.previous 0,.previous 0,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 14 [12,2,3,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 23]⟩,
   [[],[12,1],[],[],[12,4,5,6,7,8,9,10,11,1],[12,5,6,7,8,9,10,11,1],[12,6,7,8,9,10,11,1],[12,7,8,9,10,11,1],[12,8,9,10,11,1],[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,7,8,9,10,11,1],[12,16,13,1],[12,17,8,9,10,11,1],[12,18,17,8,9,10,11,1],[]])

private def row25 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(13,11),(14,4),(15,7),(16,13),(17,8),(18,17),(19,3),(20,19)],16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 17 [16,13,1,11,10,9,8,17],.ring 16 18 [16,13,11,10,9,8,17,18],.previous 0,.previous 0]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],[2,3,4,5,16,13,1],[2,3,4,5,6,16,13,1],[2,3,4,5,6,7,16,13,1],[2,3,4,5,6,7,8,16,13,1],[],[],[],[12,16,13,1],[],[2,3,4,14,16,13,1],[2,3,4,5,6,7,15,16,13,1],[],[],[],[2,3,19,16,13,1],[2,3,19,20,16,13,1]])

private def row26 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(16,13),(17,8),(18,17),(19,3),(20,19)],13,[1,16],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.previous 25,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 18 [13,1,11,10,9,8,17,18],.previous 0,.previous 0]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],[2,3,4,5,6,7,13,1],[2,3,4,5,6,7,8,13,1],[2,3,4,5,6,7,8,9,13,1],[],[],[12,13,1],[],[2,3,4,14,13,1],[2,3,4,5,6,7,15,13,1],[],[2,3,4,5,6,7,8,17,13,1],[],[2,3,19,13,1],[2,3,19,20,13,1]])

private def row27 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,4),(15,7),(16,13),(17,8),(18,17),(19,3)],19,[2,3],[.ring 19 0 [19,3,2,0],.previous 0,.previous 0,.previous 0,.copy 24 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,19,15,16,17,18],.ring 19 5 [19,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 12 [19,3,2,12],.previous 0,.ring 19 14 [19,3,4,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 26]⟩,
   [[],[2,3,19,1],[],[],[],[],[2,3,19,6,7,8,9,10,11,1],[2,3,19,7,8,9,10,11,1],[2,3,19,8,9,10,11,1],[2,3,19,9,10,11,1],[2,3,19,10,11,1],[2,3,19,11,1],[],[2,3,19,13,1],[],[2,3,19,15,7,8,9,10,11,1],[2,3,19,16,13,1],[2,3,19,17,8,9,10,11,1],[2,3,19,18,17,8,9,10,11,1],[],[]])

private def row28 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1),(14,4),(15,7),(16,13),(17,8),(18,17)],3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 12 [3,2,0,12],.previous 0,.previous 24,.previous 0,.previous 0,.previous 0,.previous 0,.previous 27]⟩,
   [[3,4,5,6,7,8,9,10,11,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,11,1],[2,3,6,7,8,9,10,11,1],[2,3,7,8,9,10,11,1],[2,3,8,9,10,11,1],[2,3,9,10,11,1],[2,3,10,11,1],[2,3,11,1],[],[2,3,13,1],[],[2,3,15,7,8,9,10,11,1],[2,3,16,13,1],[2,3,17,8,9,10,11,1],[2,3,18,17,8,9,10,11,1],[]])

private def row29 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(14,12),(15,7),(16,13),(17,8),(18,5),(18,17),(19,12),(20,2)],17,[8,18],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 6 [17,8,7,6],.copy 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,16],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 15 [17,8,7,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[17,8,9,10,11,1],[2,3,4,5,18,17,1],[2,17,8,9,10,11,1],[2,3,17,8,9,10,11,1],[2,3,4,17,8,9,10,11,1],[2,3,4,5,17,8,9,10,11,1],[],[],[],[2,3,4,5,18,17,9,10,11,1],[2,3,4,5,18,17,10,11,1],[2,3,4,5,18,17,11,1],[12,17,8,9,10,11,1],[2,3,4,5,18,17,13,1],[12,14,17,8,9,10,11,1],[],[2,3,4,5,18,17,16,13,1],[],[],[12,19,17,8,9,10,11,1],[2,20,17,8,9,10,11,1]])

private def row30 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(14,12),(15,7),(16,13),(17,8),(18,17),(19,12),(20,2)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 15 [5,6,7,15],.previous 0,.previous 0,.previous 29,.previous 0,.previous 0]⟩,
   [[5,6,7,8,9,10,11,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,1],[2,3,5,6,7,8,9,10,11,1],[],[],[],[2,3,4,5,7,8,9,10,11,1],[2,3,4,5,8,9,10,11,1],[2,3,4,5,9,10,11,1],[2,3,4,5,10,11,1],[2,3,4,5,11,1],[12,5,6,7,8,9,10,11,1],[2,3,4,5,13,1],[12,14,5,6,7,8,9,10,11,1],[],[2,3,4,5,16,13,1],[2,3,4,5,17,8,9,10,11,1],[],[12,19,5,6,7,8,9,10,11,1],[2,20,5,6,7,8,9,10,11,1]])

private def row31 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(16,13),(17,8),(18,17),(19,12),(20,2)],12,[0,19],[.previous 0,.previous 0,.copy 28 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 30,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 20 [12,0,2,20]]⟩,
   [[],[12,1],[],[],[12,4,5,6,7,8,9,10,11,1],[12,5,6,7,8,9,10,11,1],[12,6,7,8,9,10,11,1],[12,7,8,9,10,11,1],[12,8,9,10,11,1],[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,7,8,9,10,11,1],[12,16,13,1],[12,17,8,9,10,11,1],[12,18,17,8,9,10,11,1],[],[]])

private def row32 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(16,13),(17,8),(18,17),(19,12)],2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 28 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],.previous 0,.ring 2 14 [2,3,4,14],.previous 0,.previous 0,.previous 0,.previous 0,.ring 2 19 [2,0,12,19],.previous 31]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,11,1],[2,5,6,7,8,9,10,11,1],[2,6,7,8,9,10,11,1],[2,7,8,9,10,11,1],[2,8,9,10,11,1],[2,9,10,11,1],[2,10,11,1],[2,11,1],[],[2,13,1],[],[2,15,7,8,9,10,11,1],[2,16,13,1],[2,17,8,9,10,11,1],[2,18,17,8,9,10,11,1],[],[]])

private def row33 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(16,13),(17,8),(18,17)],12,[0,14],[.previous 0,.previous 0,.previous 28,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 32]⟩,
   [[],[12,1],[],[],[12,4,5,6,7,8,9,10,11,1],[12,5,6,7,8,9,10,11,1],[12,6,7,8,9,10,11,1],[12,7,8,9,10,11,1],[12,8,9,10,11,1],[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,7,8,9,10,11,1],[12,16,13,1],[12,17,8,9,10,11,1],[12,18,17,8,9,10,11,1],[]])

private def row34 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(16,13),(17,8)],17,[8,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 6 [17,8,7,6],.copy 17 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,16],.previous 0,.previous 0,.ring 17 10 [17,8,9,10],.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 15 [17,8,7,15],.ring 17 16 [17,8,9,10,11,1,13,16],.previous 0,.previous 33]⟩,
   [[17,8,9,10,11,1],[2,3,4,5,6,7,8,17,1],[2,17,8,9,10,11,1],[2,3,17,8,9,10,11,1],[2,3,4,17,8,9,10,11,1],[2,3,4,5,17,8,9,10,11,1],[],[],[],[],[],[2,3,4,5,6,7,8,17,11,1],[12,17,8,9,10,11,1],[2,3,4,5,6,7,8,17,13,1],[2,3,4,14,17,8,9,10,11,1],[],[],[],[]])

private def row35 : SearchRow × List (List ℕ) :=
  (⟨17,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7),(16,13)],8,[7,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 17,.previous 0,.previous 34]⟩,
   [[8,9,10,11,1],[2,3,4,5,6,7,8,1],[2,8,9,10,11,1],[2,3,8,9,10,11,1],[2,3,4,8,9,10,11,1],[2,3,4,5,8,9,10,11,1],[2,3,4,5,6,8,9,10,11,1],[],[],[],[2,3,4,5,6,7,8,10,11,1],[2,3,4,5,6,7,8,11,1],[12,8,9,10,11,1],[2,3,4,5,6,7,8,13,1],[2,3,4,14,8,9,10,11,1],[],[2,3,4,5,6,7,8,16,13,1],[]])

private def row36 : SearchRow × List (List ℕ) :=
  (⟨16,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7)],13,[1,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 35]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],[2,3,4,5,6,7,13,1],[2,3,4,5,6,7,8,13,1],[2,3,4,5,6,7,8,9,13,1],[],[],[12,13,1],[],[2,3,4,14,13,1],[2,3,4,5,6,7,15,13,1],[]])

private def row37 : SearchRow × List (List ℕ) :=
  (⟨15,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4)],7,[6,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 36]⟩,
   [[7,8,9,10,11,1],[2,3,4,5,6,7,1],[2,7,8,9,10,11,1],[2,3,7,8,9,10,11,1],[2,3,4,7,8,9,10,11,1],[2,3,4,5,7,8,9,10,11,1],[],[],[],[2,3,4,5,6,7,9,10,11,1],[2,3,4,5,6,7,10,11,1],[2,3,4,5,6,7,11,1],[12,7,8,9,10,11,1],[2,3,4,5,6,7,13,1],[2,3,4,14,7,8,9,10,11,1],[]])

private def row38 : SearchRow × List (List ℕ) :=
  (⟨14,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1)],4,[3,5],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 37]⟩,
   [[4,5,6,7,8,9,10,11,1],[2,3,4,1],[2,4,5,6,7,8,9,10,11,1],[],[],[],[2,3,4,6,7,8,9,10,11,1],[2,3,4,7,8,9,10,11,1],[2,3,4,8,9,10,11,1],[2,3,4,9,10,11,1],[2,3,4,10,11,1],[2,3,4,11,1],[12,4,5,6,7,8,9,10,11,1],[2,3,4,13,1],[]])

private def row39 : SearchRow × List (List ℕ) :=
  (⟨13,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0)],1,[11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 38]⟩,
   [[1],[],[2,1],[2,3,1],[2,3,4,1],[2,3,4,5,1],[2,3,4,5,6,1],[2,3,4,5,6,7,1],[2,3,4,5,6,7,8,1],[2,3,4,5,6,7,8,9,1],[2,3,4,5,6,7,8,9,10,1],[],[12,1],[]])

private def row40 : SearchRow × List (List ℕ) :=
  (⟨12,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10)],0,[2],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 39]⟩,
   [[],[1],[],[3,4,5,6,7,8,9,10,11,1],[4,5,6,7,8,9,10,11,1],[5,6,7,8,9,10,11,1],[6,7,8,9,10,11,1],[7,8,9,10,11,1],[8,9,10,11,1],[9,10,11,1],[10,11,1],[11,1],[]])

private def entry (i : ℕ) : SearchRow × List (List ℕ) :=
  (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then row0 else row1) else (if i < 3 then row2 else (if i < 4 then row3 else row4))) else (if i < 7 then (if i < 6 then row5 else row6) else (if i < 8 then row7 else (if i < 9 then row8 else row9)))) else (if i < 15 then (if i < 12 then (if i < 11 then row10 else row11) else (if i < 13 then row12 else (if i < 14 then row13 else row14))) else (if i < 17 then (if i < 16 then row15 else row16) else (if i < 18 then row17 else (if i < 19 then row18 else row19))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then row20 else row21) else (if i < 23 then row22 else (if i < 24 then row23 else row24))) else (if i < 27 then (if i < 26 then row25 else row26) else (if i < 28 then row27 else (if i < 29 then row28 else row29)))) else (if i < 35 then (if i < 32 then (if i < 31 then row30 else row31) else (if i < 33 then row32 else (if i < 34 then row33 else row34))) else (if i < 38 then (if i < 36 then row35 else (if i < 37 then row36 else row37)) else (if i < 39 then row38 else (if i < 40 then row39 else row40))))))

private def db (i : ℕ) : SearchRow := (entry i).1
private def routes (i j : ℕ) : List ℕ := (entry i).2[j]?.getD []
private def guard (i j _k : ℕ) (E : EdgeList) : Bool :=
  shortcutOK E 11 (routes i j)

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch4 : ∀ j : Fin 2, guardedRowValid db guard 21 (0+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch5 : ∀ j : Fin 3, guardedRowValid db guard 21 (2+j.val) = true :=
  by decide +kernel

private theorem batch3 : ∀ j : Fin 5, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 2) (right := 3) batch4 batch5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch7 : ∀ j : Fin 2, guardedRowValid db guard 21 (5+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch8 : ∀ j : Fin 3, guardedRowValid db guard 21 (7+j.val) = true :=
  by decide +kernel

private theorem batch6 : ∀ j : Fin 5, guardedRowValid db guard 21 (5+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 5) (left := 2) (right := 3) batch7 batch8

private theorem batch2 : ∀ j : Fin 10, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 5) (right := 5) batch3 batch6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch11 : ∀ j : Fin 2, guardedRowValid db guard 21 (10+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch12 : ∀ j : Fin 3, guardedRowValid db guard 21 (12+j.val) = true :=
  by decide +kernel

private theorem batch10 : ∀ j : Fin 5, guardedRowValid db guard 21 (10+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 10) (left := 2) (right := 3) batch11 batch12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch14 : ∀ j : Fin 2, guardedRowValid db guard 21 (15+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch15 : ∀ j : Fin 3, guardedRowValid db guard 21 (17+j.val) = true :=
  by decide +kernel

private theorem batch13 : ∀ j : Fin 5, guardedRowValid db guard 21 (15+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 15) (left := 2) (right := 3) batch14 batch15

private theorem batch9 : ∀ j : Fin 10, guardedRowValid db guard 21 (10+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 10) (left := 5) (right := 5) batch10 batch13

private theorem batch1 : ∀ j : Fin 20, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 10) (right := 10) batch2 batch9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch19 : ∀ j : Fin 2, guardedRowValid db guard 21 (20+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch20 : ∀ j : Fin 3, guardedRowValid db guard 21 (22+j.val) = true :=
  by decide +kernel

private theorem batch18 : ∀ j : Fin 5, guardedRowValid db guard 21 (20+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 20) (left := 2) (right := 3) batch19 batch20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch22 : ∀ j : Fin 2, guardedRowValid db guard 21 (25+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch23 : ∀ j : Fin 3, guardedRowValid db guard 21 (27+j.val) = true :=
  by decide +kernel

private theorem batch21 : ∀ j : Fin 5, guardedRowValid db guard 21 (25+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 25) (left := 2) (right := 3) batch22 batch23

private theorem batch17 : ∀ j : Fin 10, guardedRowValid db guard 21 (20+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 20) (left := 5) (right := 5) batch18 batch21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch26 : ∀ j : Fin 2, guardedRowValid db guard 21 (30+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch27 : ∀ j : Fin 3, guardedRowValid db guard 21 (32+j.val) = true :=
  by decide +kernel

private theorem batch25 : ∀ j : Fin 5, guardedRowValid db guard 21 (30+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 30) (left := 2) (right := 3) batch26 batch27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch29 : ∀ j : Fin 3, guardedRowValid db guard 21 (35+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch30 : ∀ j : Fin 3, guardedRowValid db guard 21 (38+j.val) = true :=
  by decide +kernel

private theorem batch28 : ∀ j : Fin 6, guardedRowValid db guard 21 (35+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 35) (left := 3) (right := 3) batch29 batch30

private theorem batch24 : ∀ j : Fin 11, guardedRowValid db guard 21 (30+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 30) (left := 5) (right := 6) batch25 batch28

private theorem batch16 : ∀ j : Fin 21, guardedRowValid db guard 21 (20+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 20) (left := 10) (right := 11) batch17 batch24

private theorem batch0 : ∀ j : Fin 41, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 20) (right := 21) batch1 batch16

private theorem allRows (i : Fin 41) : guardedRowValid db guard 21 i = true := by
  simpa using batch0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected) (distance : G.dist a b = 11)
    (cap : Fintype.card V ≤ 21) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) : Dyadic G :=
  geodesic_conclude (total := 41) (root := 40) G connected (by decide) distance cap floor ordinary
    db routes [0,1,2,3,4,5,6,7,8,9,10,11] (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.Distance11

namespace Erdos64BoundedCycles.Distance12

open SimpleGraph

private def row0 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(12,1),(12,11),(13,0),(14,1),(15,3),(16,7),(17,9),(18,5),(19,13),(20,18)],14,[1,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 11 [14,1,12,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[14,1],[],[2,14,1],[2,3,14,1],[2,3,4,14,1],[2,3,4,5,14,1],[2,3,4,5,6,14,1],[2,3,4,5,6,7,14,1],[2,3,4,5,6,7,8,14,1],[2,3,4,5,6,7,8,9,14,1],[2,3,4,5,6,7,8,9,10,14,1],[],[],[13,14,1],[],[2,3,15,14,1],[2,3,4,5,6,7,16,14,1],[2,3,4,5,6,7,8,9,17,14,1],[2,3,4,5,18,14,1],[13,19,14,1],[2,3,4,5,18,20,14,1]])

private def row1 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,3),(16,7),(18,5),(19,13),(20,18)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 16 [9,8,7,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[9,10,11,12,1],[2,3,4,5,6,7,8,9,1],[2,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,4,9,10,11,12,1],[2,3,4,5,9,10,11,12,1],[2,3,4,5,6,9,10,11,12,1],[2,3,4,5,6,7,9,10,11,12,1],[],[],[],[2,3,4,5,6,7,8,9,11,12,1],[2,3,4,5,6,7,8,9,12,1],[13,9,10,11,12,1],[2,3,4,5,6,7,8,9,14,1],[2,3,15,9,10,11,12,1],[],[],[2,3,4,5,18,9,10,11,12,1],[13,19,9,10,11,12,1],[2,3,4,5,18,20,9,10,11,12,1]])

private def row2 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,3),(15,4),(16,7),(17,10),(18,5),(18,6),(19,13)],18,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 4 [18,6,5,4],.previous 0,.previous 0,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 15 [18,5,4,15],.ring 18 16 [18,6,7,16],.previous 0,.previous 0,.previous 0,.previous 1]⟩,
   [[18,6,7,8,9,10,11,12,1],[2,3,4,5,18,1],[2,18,6,7,8,9,10,11,12,1],[2,3,18,6,7,8,9,10,11,12,1],[],[],[],[],[2,3,4,5,18,8,9,10,11,12,1],[2,3,4,5,18,9,10,11,12,1],[2,3,4,5,18,10,11,12,1],[2,3,4,5,18,11,12,1],[2,3,4,5,18,12,1],[13,18,6,7,8,9,10,11,12,1],[2,3,4,5,18,14,1],[],[],[2,3,4,5,18,17,10,11,12,1],[],[13,19,18,6,7,8,9,10,11,12,1],[]])

private def row3 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,3),(15,4),(16,7),(16,8),(17,10),(18,5),(19,13),(20,6)],18,[4,5],[.previous 0,.previous 0,.previous 0,.ring 18 3 [18,5,4,3],.previous 0,.previous 0,.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.copy 1 [0,1,2,3,4,5,18,7,8,9,10,11,12,13,14,15,16,17,6,19,20],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 15 [18,5,4,15],.copy 1 [0,1,2,3,4,5,18,16,8,9,10,11,12,13,14,15,7,17,6,19,20],.previous 0,.previous 0,.ring 18 19 [18,5,4,3,2,0,13,19],.previous 1]⟩,
   [[18,5,6,7,8,9,10,11,12,1],[2,3,4,5,18,1],[2,18,5,6,7,8,9,10,11,12,1],[],[],[],[],[],[2,3,4,5,18,8,9,10,11,12,1],[2,3,4,5,18,9,10,11,12,1],[2,3,4,5,18,10,11,12,1],[2,3,4,5,18,11,12,1],[2,3,4,5,18,12,1],[13,18,5,6,7,8,9,10,11,12,1],[2,3,4,5,18,14,1],[],[],[2,3,4,5,18,17,10,11,12,1],[],[],[]])

private def row4 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,3),(15,4),(16,7),(16,8),(17,10),(18,5),(19,13)],6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 16 [6,7,8,16],.previous 0,.previous 2,.previous 0,.previous 3]⟩,
   [[6,7,8,9,10,11,12,1],[2,3,4,5,6,1],[2,6,7,8,9,10,11,12,1],[2,3,6,7,8,9,10,11,12,1],[2,3,4,6,7,8,9,10,11,12,1],[],[],[],[2,3,4,5,6,8,9,10,11,12,1],[2,3,4,5,6,9,10,11,12,1],[2,3,4,5,6,10,11,12,1],[2,3,4,5,6,11,12,1],[2,3,4,5,6,12,1],[13,6,7,8,9,10,11,12,1],[2,3,4,5,6,14,1],[2,3,15,6,7,8,9,10,11,12,1],[],[2,3,4,5,6,17,10,11,12,1],[],[13,19,6,7,8,9,10,11,12,1],[]])

private def row5 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,3),(15,4),(16,6),(16,7),(17,10),(18,5),(19,13),(20,8)],16,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 5 [16,7,6,5],.previous 0,.previous 0,.copy 4 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 18 [16,6,5,18],.previous 0,.ring 16 20 [16,7,8,20]]⟩,
   [[16,7,8,9,10,11,12,1],[2,3,4,5,6,16,1],[2,16,7,8,9,10,11,12,1],[2,3,16,7,8,9,10,11,12,1],[2,3,4,16,7,8,9,10,11,12,1],[],[],[],[],[2,3,4,5,6,16,9,10,11,12,1],[2,3,4,5,6,16,10,11,12,1],[2,3,4,5,6,16,11,12,1],[2,3,4,5,6,16,12,1],[13,16,7,8,9,10,11,12,1],[2,3,4,5,6,16,14,1],[2,3,15,16,7,8,9,10,11,12,1],[],[2,3,4,5,6,16,17,10,11,12,1],[],[13,19,16,7,8,9,10,11,12,1],[]])

private def row6 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,3),(15,4),(16,7),(17,10),(18,5),(19,13),(20,8)],6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 5,.previous 0,.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.ring 6 20 [6,7,8,20]]⟩,
   [[6,7,8,9,10,11,12,1],[2,3,4,5,6,1],[2,6,7,8,9,10,11,12,1],[2,3,6,7,8,9,10,11,12,1],[2,3,4,6,7,8,9,10,11,12,1],[],[],[],[2,3,4,5,6,8,9,10,11,12,1],[2,3,4,5,6,9,10,11,12,1],[2,3,4,5,6,10,11,12,1],[2,3,4,5,6,11,12,1],[2,3,4,5,6,12,1],[13,6,7,8,9,10,11,12,1],[2,3,4,5,6,14,1],[2,3,15,6,7,8,9,10,11,12,1],[],[2,3,4,5,6,17,10,11,12,1],[],[13,19,6,7,8,9,10,11,12,1],[]])

private def row7 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,3),(15,4),(16,7),(17,10),(18,5),(19,13)],8,[7,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 4,.ring 8 17 [8,9,10,17],.previous 0,.previous 0,.previous 6]⟩,
   [[8,9,10,11,12,1],[2,3,4,5,6,7,8,1],[2,8,9,10,11,12,1],[2,3,8,9,10,11,12,1],[2,3,4,8,9,10,11,12,1],[2,3,4,5,8,9,10,11,12,1],[2,3,4,5,6,8,9,10,11,12,1],[],[],[],[2,3,4,5,6,7,8,10,11,12,1],[2,3,4,5,6,7,8,11,12,1],[2,3,4,5,6,7,8,12,1],[13,8,9,10,11,12,1],[2,3,4,5,6,7,8,14,1],[2,3,15,8,9,10,11,12,1],[],[],[2,3,4,5,18,8,9,10,11,12,1],[13,19,8,9,10,11,12,1],[]])

private def row8 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(13,2),(14,1),(15,3),(15,4),(16,7),(17,10),(18,5)],13,[0,2],[.previous 0,.previous 0,.previous 0,.ring 13 3 [13,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 15 [13,2,3,15],.previous 0,.previous 0,.previous 0,.previous 7]⟩,
   [[],[13,1],[],[],[13,4,5,6,7,8,9,10,11,12,1],[13,5,6,7,8,9,10,11,12,1],[13,6,7,8,9,10,11,12,1],[13,7,8,9,10,11,12,1],[13,8,9,10,11,12,1],[13,9,10,11,12,1],[13,10,11,12,1],[13,11,12,1],[13,12,1],[],[13,14,1],[],[13,16,7,8,9,10,11,12,1],[13,17,10,11,12,1],[13,18,5,6,7,8,9,10,11,12,1],[]])

private def row9 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(13,2),(14,1),(15,3),(15,4),(16,7),(17,10)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 15 [5,4,3,15],.ring 5 16 [5,6,7,16],.previous 0,.previous 8]⟩,
   [[5,6,7,8,9,10,11,12,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,12,1],[2,3,5,6,7,8,9,10,11,12,1],[],[],[],[2,3,4,5,7,8,9,10,11,12,1],[2,3,4,5,8,9,10,11,12,1],[2,3,4,5,9,10,11,12,1],[2,3,4,5,10,11,12,1],[2,3,4,5,11,12,1],[2,3,4,5,12,1],[13,5,6,7,8,9,10,11,12,1],[2,3,4,5,14,1],[],[],[2,3,4,5,17,10,11,12,1],[]])

private def row10 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(14,12),(15,4),(16,7),(17,9),(18,3),(19,18),(20,14)],11,[10,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 14 [11,12,1,14],.previous 0,.previous 0,.ring 11 17 [11,10,9,17],.previous 0,.previous 0,.ring 11 20 [11,12,14,20]]⟩,
   [[11,12,1],[2,3,4,5,6,7,8,9,10,11,1],[2,11,12,1],[2,3,11,12,1],[2,3,4,11,12,1],[2,3,4,5,11,12,1],[2,3,4,5,6,11,12,1],[2,3,4,5,6,7,11,12,1],[2,3,4,5,6,7,8,11,12,1],[2,3,4,5,6,7,8,9,11,12,1],[],[],[],[13,11,12,1],[],[2,3,4,15,11,12,1],[2,3,4,5,6,7,16,11,12,1],[],[2,3,18,11,12,1],[2,3,18,19,11,12,1],[]])

private def row11 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(14,12),(15,4),(16,7),(17,9),(18,3),(19,18)],14,[1,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 11 [14,1,12,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 10]⟩,
   [[14,1],[],[2,14,1],[2,3,14,1],[2,3,4,14,1],[2,3,4,5,14,1],[2,3,4,5,6,14,1],[2,3,4,5,6,7,14,1],[2,3,4,5,6,7,8,14,1],[2,3,4,5,6,7,8,9,14,1],[2,3,4,5,6,7,8,9,10,14,1],[],[],[13,14,1],[],[2,3,4,15,14,1],[2,3,4,5,6,7,16,14,1],[2,3,4,5,6,7,8,9,17,14,1],[2,3,18,14,1],[2,3,18,19,14,1],[]])

private def row12 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(14,12),(15,4),(16,7),(18,3),(19,18)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 16 [9,8,7,16],.previous 11,.previous 0,.previous 0,.copy 11 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,18,19]]⟩,
   [[9,10,11,12,1],[2,3,4,5,6,7,8,9,1],[2,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,4,9,10,11,12,1],[2,3,4,5,9,10,11,12,1],[2,3,4,5,6,9,10,11,12,1],[2,3,4,5,6,7,9,10,11,12,1],[],[],[],[2,3,4,5,6,7,8,9,11,12,1],[2,3,4,5,6,7,8,9,12,1],[13,9,10,11,12,1],[2,3,4,5,6,7,8,9,14,1],[2,3,4,15,9,10,11,12,1],[],[],[2,3,18,9,10,11,12,1],[2,3,18,19,9,10,11,12,1],[]])

private def row13 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(13,2),(14,1),(14,12),(15,4),(16,7),(17,10),(18,3)],18,[2,3],[.ring 18 0 [18,3,2,0],.previous 0,.previous 0,.previous 0,.copy 9 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,16,17],.ring 18 5 [18,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 13 [18,3,2,13],.previous 0,.ring 18 15 [18,3,4,15],.previous 0,.previous 0,.previous 0,.previous 12]⟩,
   [[],[2,3,18,1],[],[],[],[],[2,3,18,6,7,8,9,10,11,12,1],[2,3,18,7,8,9,10,11,12,1],[2,3,18,8,9,10,11,12,1],[2,3,18,9,10,11,12,1],[2,3,18,10,11,12,1],[2,3,18,11,12,1],[2,3,18,12,1],[],[2,3,18,14,1],[],[2,3,18,16,7,8,9,10,11,12,1],[2,3,18,17,10,11,12,1],[],[]])

private def row14 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(13,2),(14,1),(14,12),(15,4),(16,7),(17,10)],3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 13 [3,2,0,13],.previous 0,.previous 9,.previous 0,.previous 0,.previous 13]⟩,
   [[3,4,5,6,7,8,9,10,11,12,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,11,12,1],[2,3,6,7,8,9,10,11,12,1],[2,3,7,8,9,10,11,12,1],[2,3,8,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,10,11,12,1],[2,3,11,12,1],[2,3,12,1],[],[2,3,14,1],[],[2,3,16,7,8,9,10,11,12,1],[2,3,17,10,11,12,1],[]])

private def row15 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(13,2),(14,1),(15,4),(16,7),(17,10),(18,14),(19,3),(20,12)],19,[2,3],[.ring 19 0 [19,3,2,0],.previous 0,.previous 0,.previous 0,.copy 9 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,19,16,17],.ring 19 5 [19,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 13 [19,3,2,13],.previous 0,.ring 19 15 [19,3,4,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[2,3,19,1],[],[],[],[],[2,3,19,6,7,8,9,10,11,12,1],[2,3,19,7,8,9,10,11,12,1],[2,3,19,8,9,10,11,12,1],[2,3,19,9,10,11,12,1],[2,3,19,10,11,12,1],[2,3,19,11,12,1],[2,3,19,12,1],[],[2,3,19,14,1],[],[2,3,19,16,7,8,9,10,11,12,1],[2,3,19,17,10,11,12,1],[2,3,19,18,14,1],[],[2,3,19,20,12,1]])

private def row16 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(13,2),(14,1),(15,4),(16,7),(17,10),(18,14),(19,3)],12,[1,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 14 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.previous 0,.previous 0,.ring 12 17 [12,11,10,17],.ring 12 18 [12,1,14,18],.previous 0,.previous 15]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],[2,3,4,5,12,1],[2,3,4,5,6,12,1],[2,3,4,5,6,7,12,1],[2,3,4,5,6,7,8,12,1],[2,3,4,5,6,7,8,9,12,1],[2,3,4,5,6,7,8,9,10,12,1],[],[],[13,12,1],[],[2,3,4,15,12,1],[2,3,4,5,6,7,16,12,1],[],[],[2,3,19,12,1],[]])

private def row17 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(13,2),(14,1),(15,4),(16,7),(17,10),(18,14)],3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 13 [3,2,0,13],.previous 0,.copy 9 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.previous 0,.previous 0,.previous 0,.previous 16]⟩,
   [[3,4,5,6,7,8,9,10,11,12,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,11,12,1],[2,3,6,7,8,9,10,11,12,1],[2,3,7,8,9,10,11,12,1],[2,3,8,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,10,11,12,1],[2,3,11,12,1],[2,3,12,1],[],[2,3,14,1],[],[2,3,16,7,8,9,10,11,12,1],[2,3,17,10,11,12,1],[2,3,18,14,1],[]])

private def row18 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(13,2),(14,1),(15,4),(16,7),(17,10)],14,[1,17],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 11 [14,1,12,11],.previous 14,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 17]⟩,
   [[14,1],[],[2,14,1],[2,3,14,1],[2,3,4,14,1],[2,3,4,5,14,1],[2,3,4,5,6,14,1],[2,3,4,5,6,7,14,1],[2,3,4,5,6,7,8,14,1],[2,3,4,5,6,7,8,9,14,1],[2,3,4,5,6,7,8,9,10,14,1],[],[],[13,14,1],[],[2,3,4,15,14,1],[2,3,4,5,6,7,16,14,1],[],[]])

private def row19 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4),(16,6),(17,10),(18,13),(19,2),(20,13)],8,[7,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 8 16 [8,7,6,16],.ring 8 17 [8,9,10,17],.previous 0,.previous 0,.previous 0]⟩,
   [[8,9,10,11,12,1],[2,3,4,5,6,7,8,1],[2,8,9,10,11,12,1],[2,3,8,9,10,11,12,1],[2,3,4,8,9,10,11,12,1],[2,3,4,5,8,9,10,11,12,1],[2,3,4,5,6,8,9,10,11,12,1],[],[],[],[2,3,4,5,6,7,8,10,11,12,1],[2,3,4,5,6,7,8,11,12,1],[2,3,4,5,6,7,8,12,1],[13,8,9,10,11,12,1],[2,3,4,5,6,7,8,14,1],[2,3,4,15,8,9,10,11,12,1],[],[],[13,18,8,9,10,11,12,1],[2,19,8,9,10,11,12,1],[13,20,8,9,10,11,12,1]])

private def row20 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4),(17,10),(18,13),(19,2),(20,13)],6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 15 [6,5,4,15],.previous 19,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[6,7,8,9,10,11,12,1],[2,3,4,5,6,1],[2,6,7,8,9,10,11,12,1],[2,3,6,7,8,9,10,11,12,1],[2,3,4,6,7,8,9,10,11,12,1],[],[],[],[2,3,4,5,6,8,9,10,11,12,1],[2,3,4,5,6,9,10,11,12,1],[2,3,4,5,6,10,11,12,1],[2,3,4,5,6,11,12,1],[2,3,4,5,6,12,1],[13,6,7,8,9,10,11,12,1],[2,3,4,5,6,14,1],[],[],[2,3,4,5,6,17,10,11,12,1],[13,18,6,7,8,9,10,11,12,1],[2,19,6,7,8,9,10,11,12,1],[13,20,6,7,8,9,10,11,12,1]])

private def row21 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4),(15,5),(16,7),(17,10),(18,13),(19,2)],13,[0,18],[.previous 0,.previous 0,.copy 18 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.ring 13 3 [13,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 19 [13,0,2,19],.previous 20]⟩,
   [[],[13,1],[],[],[13,4,5,6,7,8,9,10,11,12,1],[13,5,6,7,8,9,10,11,12,1],[13,6,7,8,9,10,11,12,1],[13,7,8,9,10,11,12,1],[13,8,9,10,11,12,1],[13,9,10,11,12,1],[13,10,11,12,1],[13,11,12,1],[13,12,1],[],[13,14,1],[13,15,5,6,7,8,9,10,11,12,1],[13,16,7,8,9,10,11,12,1],[13,17,10,11,12,1],[],[],[]])

private def row22 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(12,1),(12,11),(13,0),(14,1),(15,4),(16,7),(17,9),(18,13),(19,2),(20,5)],14,[1,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 11 [14,1,12,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[14,1],[],[2,14,1],[2,3,14,1],[2,3,4,14,1],[2,3,4,5,14,1],[2,3,4,5,6,14,1],[2,3,4,5,6,7,14,1],[2,3,4,5,6,7,8,14,1],[2,3,4,5,6,7,8,9,14,1],[2,3,4,5,6,7,8,9,10,14,1],[],[],[13,14,1],[],[2,3,4,15,14,1],[2,3,4,5,6,7,16,14,1],[2,3,4,5,6,7,8,9,17,14,1],[13,18,14,1],[2,19,14,1],[2,3,4,5,20,14,1]])

private def row23 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4),(16,7),(18,13),(19,2),(20,5)],9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 16 [9,8,7,16],.previous 22,.previous 0,.previous 0,.previous 0]⟩,
   [[9,10,11,12,1],[2,3,4,5,6,7,8,9,1],[2,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,4,9,10,11,12,1],[2,3,4,5,9,10,11,12,1],[2,3,4,5,6,9,10,11,12,1],[2,3,4,5,6,7,9,10,11,12,1],[],[],[],[2,3,4,5,6,7,8,9,11,12,1],[2,3,4,5,6,7,8,9,12,1],[13,9,10,11,12,1],[2,3,4,5,6,7,8,9,14,1],[2,3,4,15,9,10,11,12,1],[],[],[13,18,9,10,11,12,1],[2,19,9,10,11,12,1],[2,3,4,5,20,9,10,11,12,1]])

private def row24 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4),(16,7),(17,10),(18,13),(19,2)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 21,.ring 5 16 [5,6,7,16],.previous 0,.previous 0,.previous 0,.previous 23]⟩,
   [[5,6,7,8,9,10,11,12,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,12,1],[2,3,5,6,7,8,9,10,11,12,1],[],[],[],[2,3,4,5,7,8,9,10,11,12,1],[2,3,4,5,8,9,10,11,12,1],[2,3,4,5,9,10,11,12,1],[2,3,4,5,10,11,12,1],[2,3,4,5,11,12,1],[2,3,4,5,12,1],[13,5,6,7,8,9,10,11,12,1],[2,3,4,5,14,1],[],[],[2,3,4,5,17,10,11,12,1],[13,18,5,6,7,8,9,10,11,12,1],[2,19,5,6,7,8,9,10,11,12,1],[]])

private def row25 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4),(16,7),(17,10),(18,13)],2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 18 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.previous 0,.ring 2 15 [2,3,4,15],.previous 0,.previous 0,.ring 2 18 [2,0,13,18],.previous 24]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,11,12,1],[2,5,6,7,8,9,10,11,12,1],[2,6,7,8,9,10,11,12,1],[2,7,8,9,10,11,12,1],[2,8,9,10,11,12,1],[2,9,10,11,12,1],[2,10,11,12,1],[2,11,12,1],[2,12,1],[],[2,14,1],[],[2,16,7,8,9,10,11,12,1],[2,17,10,11,12,1],[],[]])

private def row26 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4),(16,7),(17,10)],13,[0,15],[.previous 0,.previous 0,.previous 18,.ring 13 3 [13,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 25]⟩,
   [[],[13,1],[],[],[13,4,5,6,7,8,9,10,11,12,1],[13,5,6,7,8,9,10,11,12,1],[13,6,7,8,9,10,11,12,1],[13,7,8,9,10,11,12,1],[13,8,9,10,11,12,1],[13,9,10,11,12,1],[13,10,11,12,1],[13,11,12,1],[13,12,1],[],[13,14,1],[],[13,16,7,8,9,10,11,12,1],[13,17,10,11,12,1],[]])

private def row27 : SearchRow × List (List ℕ) :=
  (⟨17,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4),(16,7)],10,[9,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 26]⟩,
   [[10,11,12,1],[2,3,4,5,6,7,8,9,10,1],[2,10,11,12,1],[2,3,10,11,12,1],[2,3,4,10,11,12,1],[2,3,4,5,10,11,12,1],[2,3,4,5,6,10,11,12,1],[2,3,4,5,6,7,10,11,12,1],[2,3,4,5,6,7,8,10,11,12,1],[],[],[],[2,3,4,5,6,7,8,9,10,12,1],[13,10,11,12,1],[2,3,4,5,6,7,8,9,10,14,1],[2,3,4,15,10,11,12,1],[2,3,4,5,6,7,16,10,11,12,1],[]])

private def row28 : SearchRow × List (List ℕ) :=
  (⟨16,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1),(15,4)],7,[6,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 27]⟩,
   [[7,8,9,10,11,12,1],[2,3,4,5,6,7,1],[2,7,8,9,10,11,12,1],[2,3,7,8,9,10,11,12,1],[2,3,4,7,8,9,10,11,12,1],[2,3,4,5,7,8,9,10,11,12,1],[],[],[],[2,3,4,5,6,7,9,10,11,12,1],[2,3,4,5,6,7,10,11,12,1],[2,3,4,5,6,7,11,12,1],[2,3,4,5,6,7,12,1],[13,7,8,9,10,11,12,1],[2,3,4,5,6,7,14,1],[2,3,4,15,7,8,9,10,11,12,1],[]])

private def row29 : SearchRow × List (List ℕ) :=
  (⟨15,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0),(14,1)],4,[3,5],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 28]⟩,
   [[4,5,6,7,8,9,10,11,12,1],[2,3,4,1],[2,4,5,6,7,8,9,10,11,12,1],[],[],[],[2,3,4,6,7,8,9,10,11,12,1],[2,3,4,7,8,9,10,11,12,1],[2,3,4,8,9,10,11,12,1],[2,3,4,9,10,11,12,1],[2,3,4,10,11,12,1],[2,3,4,11,12,1],[2,3,4,12,1],[13,4,5,6,7,8,9,10,11,12,1],[2,3,4,14,1],[]])

private def row30 : SearchRow × List (List ℕ) :=
  (⟨14,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0)],1,[12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 29]⟩,
   [[1],[],[2,1],[2,3,1],[2,3,4,1],[2,3,4,5,1],[2,3,4,5,6,1],[2,3,4,5,6,7,1],[2,3,4,5,6,7,8,1],[2,3,4,5,6,7,8,9,1],[2,3,4,5,6,7,8,9,10,1],[2,3,4,5,6,7,8,9,10,11,1],[],[13,1],[]])

private def row31 : SearchRow × List (List ℕ) :=
  (⟨13,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11)],0,[2],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 30]⟩,
   [[],[1],[],[3,4,5,6,7,8,9,10,11,12,1],[4,5,6,7,8,9,10,11,12,1],[5,6,7,8,9,10,11,12,1],[6,7,8,9,10,11,12,1],[7,8,9,10,11,12,1],[8,9,10,11,12,1],[9,10,11,12,1],[10,11,12,1],[11,12,1],[12,1],[]])

private def entry (i : ℕ) : SearchRow × List (List ℕ) :=
  (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then row0 else row1) else (if i < 3 then row2 else row3)) else (if i < 6 then (if i < 5 then row4 else row5) else (if i < 7 then row6 else row7))) else (if i < 12 then (if i < 10 then (if i < 9 then row8 else row9) else (if i < 11 then row10 else row11)) else (if i < 14 then (if i < 13 then row12 else row13) else (if i < 15 then row14 else row15)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then row16 else row17) else (if i < 19 then row18 else row19)) else (if i < 22 then (if i < 21 then row20 else row21) else (if i < 23 then row22 else row23))) else (if i < 28 then (if i < 26 then (if i < 25 then row24 else row25) else (if i < 27 then row26 else row27)) else (if i < 30 then (if i < 29 then row28 else row29) else (if i < 31 then row30 else row31)))))

private def db (i : ℕ) : SearchRow := (entry i).1
private def routes (i j : ℕ) : List ℕ := (entry i).2[j]?.getD []
private def guard (i j _k : ℕ) (E : EdgeList) : Bool :=
  shortcutOK E 12 (routes i j)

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch3 : ∀ j : Fin 4, guardedRowValid db guard 21 (0+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch4 : ∀ j : Fin 4, guardedRowValid db guard 21 (4+j.val) = true :=
  by decide +kernel

private theorem batch2 : ∀ j : Fin 8, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 4) (right := 4) batch3 batch4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch6 : ∀ j : Fin 4, guardedRowValid db guard 21 (8+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch7 : ∀ j : Fin 4, guardedRowValid db guard 21 (12+j.val) = true :=
  by decide +kernel

private theorem batch5 : ∀ j : Fin 8, guardedRowValid db guard 21 (8+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 8) (left := 4) (right := 4) batch6 batch7

private theorem batch1 : ∀ j : Fin 16, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 8) (right := 8) batch2 batch5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch10 : ∀ j : Fin 4, guardedRowValid db guard 21 (16+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch11 : ∀ j : Fin 4, guardedRowValid db guard 21 (20+j.val) = true :=
  by decide +kernel

private theorem batch9 : ∀ j : Fin 8, guardedRowValid db guard 21 (16+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 16) (left := 4) (right := 4) batch10 batch11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch13 : ∀ j : Fin 4, guardedRowValid db guard 21 (24+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch14 : ∀ j : Fin 4, guardedRowValid db guard 21 (28+j.val) = true :=
  by decide +kernel

private theorem batch12 : ∀ j : Fin 8, guardedRowValid db guard 21 (24+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 24) (left := 4) (right := 4) batch13 batch14

private theorem batch8 : ∀ j : Fin 16, guardedRowValid db guard 21 (16+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 16) (left := 8) (right := 8) batch9 batch12

private theorem batch0 : ∀ j : Fin 32, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 16) (right := 16) batch1 batch8

private theorem allRows (i : Fin 32) : guardedRowValid db guard 21 i = true := by
  simpa using batch0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected) (distance : G.dist a b = 12)
    (cap : Fintype.card V ≤ 21) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) : Dyadic G :=
  geodesic_conclude (total := 32) (root := 31) G connected (by decide) distance cap floor ordinary
    db routes [0,1,2,3,4,5,6,7,8,9,10,11,12] (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.Distance12

namespace Erdos64BoundedCycles.Distance13

open SimpleGraph

private def row0 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(14,2),(15,1),(16,3),(17,7),(18,10),(19,15),(20,5)],14,[0,2],[.previous 0,.previous 0,.previous 0,.ring 14 3 [14,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 16 [14,2,3,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[14,1],[],[],[14,4,5,6,7,8,9,10,11,12,13,1],[14,5,6,7,8,9,10,11,12,13,1],[14,6,7,8,9,10,11,12,13,1],[14,7,8,9,10,11,12,13,1],[14,8,9,10,11,12,13,1],[14,9,10,11,12,13,1],[14,10,11,12,13,1],[14,11,12,13,1],[14,12,13,1],[14,13,1],[],[14,15,1],[],[14,17,7,8,9,10,11,12,13,1],[14,18,10,11,12,13,1],[14,19,15,1],[14,20,5,6,7,8,9,10,11,12,13,1]])

private def row1 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(14,2),(15,1),(16,3),(17,7),(18,10),(19,15)],5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 16 [5,4,3,16],.ring 5 17 [5,6,7,17],.previous 0,.previous 0,.previous 0]⟩,
   [[5,6,7,8,9,10,11,12,13,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,12,13,1],[2,3,5,6,7,8,9,10,11,12,13,1],[],[],[],[2,3,4,5,7,8,9,10,11,12,13,1],[2,3,4,5,8,9,10,11,12,13,1],[2,3,4,5,9,10,11,12,13,1],[2,3,4,5,10,11,12,13,1],[2,3,4,5,11,12,13,1],[2,3,4,5,12,13,1],[2,3,4,5,13,1],[14,5,6,7,8,9,10,11,12,13,1],[2,3,4,5,15,1],[],[],[2,3,4,5,18,10,11,12,13,1],[2,3,4,5,19,15,1],[]])

private def row2 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(14,2),(15,1),(17,7),(18,10),(19,15)],3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 14 [3,2,0,14],.previous 0,.previous 1,.previous 0,.previous 0,.previous 0,.copy 1 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,17,18,19]]⟩,
   [[3,4,5,6,7,8,9,10,11,12,13,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,11,12,13,1],[2,3,6,7,8,9,10,11,12,13,1],[2,3,7,8,9,10,11,12,13,1],[2,3,8,9,10,11,12,13,1],[2,3,9,10,11,12,13,1],[2,3,10,11,12,13,1],[2,3,11,12,13,1],[2,3,12,13,1],[2,3,13,1],[],[2,3,15,1],[],[2,3,17,7,8,9,10,11,12,13,1],[2,3,18,10,11,12,13,1],[2,3,19,15,1],[]])

private def row3 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(15,1),(16,4),(17,7),(18,10),(19,15),(20,14)],2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.ring 2 16 [2,3,4,16],.previous 0,.previous 0,.previous 0,.ring 2 20 [2,0,14,20]]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,11,12,13,1],[2,5,6,7,8,9,10,11,12,13,1],[2,6,7,8,9,10,11,12,13,1],[2,7,8,9,10,11,12,13,1],[2,8,9,10,11,12,13,1],[2,9,10,11,12,13,1],[2,10,11,12,13,1],[2,11,12,13,1],[2,12,13,1],[2,13,1],[],[2,15,1],[],[2,17,7,8,9,10,11,12,13,1],[2,18,10,11,12,13,1],[2,19,15,1],[]])

private def row4 : SearchRow × List (List ℕ) :=
  (⟨20,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(15,1),(16,4),(17,7),(18,10),(19,15)],14,[0,16],[.previous 0,.previous 0,.previous 2,.ring 14 3 [14,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 3]⟩,
   [[],[14,1],[],[],[14,4,5,6,7,8,9,10,11,12,13,1],[14,5,6,7,8,9,10,11,12,13,1],[14,6,7,8,9,10,11,12,13,1],[14,7,8,9,10,11,12,13,1],[14,8,9,10,11,12,13,1],[14,9,10,11,12,13,1],[14,10,11,12,13,1],[14,11,12,13,1],[14,12,13,1],[14,13,1],[],[14,15,1],[],[14,17,7,8,9,10,11,12,13,1],[14,18,10,11,12,13,1],[14,19,15,1],[]])

private def row5 : SearchRow × List (List ℕ) :=
  (⟨19,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(15,1),(16,4),(17,7),(18,10)],15,[1,13],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 12 [15,1,13,12],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 4]⟩,
   [[15,1],[],[2,15,1],[2,3,15,1],[2,3,4,15,1],[2,3,4,5,15,1],[2,3,4,5,6,15,1],[2,3,4,5,6,7,15,1],[2,3,4,5,6,7,8,15,1],[2,3,4,5,6,7,8,9,15,1],[2,3,4,5,6,7,8,9,10,15,1],[2,3,4,5,6,7,8,9,10,11,15,1],[],[],[14,15,1],[],[2,3,4,16,15,1],[2,3,4,5,6,7,17,15,1],[2,3,4,5,6,7,8,9,10,18,15,1],[]])

private def row6 : SearchRow × List (List ℕ) :=
  (⟨18,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(15,1),(16,4),(17,7)],10,[9,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 5]⟩,
   [[10,11,12,13,1],[2,3,4,5,6,7,8,9,10,1],[2,10,11,12,13,1],[2,3,10,11,12,13,1],[2,3,4,10,11,12,13,1],[2,3,4,5,10,11,12,13,1],[2,3,4,5,6,10,11,12,13,1],[2,3,4,5,6,7,10,11,12,13,1],[2,3,4,5,6,7,8,10,11,12,13,1],[],[],[],[2,3,4,5,6,7,8,9,10,12,13,1],[2,3,4,5,6,7,8,9,10,13,1],[14,10,11,12,13,1],[2,3,4,5,6,7,8,9,10,15,1],[2,3,4,16,10,11,12,13,1],[2,3,4,5,6,7,17,10,11,12,13,1],[]])

private def row7 : SearchRow × List (List ℕ) :=
  (⟨17,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(15,1),(16,4)],7,[6,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 6]⟩,
   [[7,8,9,10,11,12,13,1],[2,3,4,5,6,7,1],[2,7,8,9,10,11,12,13,1],[2,3,7,8,9,10,11,12,13,1],[2,3,4,7,8,9,10,11,12,13,1],[2,3,4,5,7,8,9,10,11,12,13,1],[],[],[],[2,3,4,5,6,7,9,10,11,12,13,1],[2,3,4,5,6,7,10,11,12,13,1],[2,3,4,5,6,7,11,12,13,1],[2,3,4,5,6,7,12,13,1],[2,3,4,5,6,7,13,1],[14,7,8,9,10,11,12,13,1],[2,3,4,5,6,7,15,1],[2,3,4,16,7,8,9,10,11,12,13,1],[]])

private def row8 : SearchRow × List (List ℕ) :=
  (⟨16,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(15,1)],4,[3,5],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 7]⟩,
   [[4,5,6,7,8,9,10,11,12,13,1],[2,3,4,1],[2,4,5,6,7,8,9,10,11,12,13,1],[],[],[],[2,3,4,6,7,8,9,10,11,12,13,1],[2,3,4,7,8,9,10,11,12,13,1],[2,3,4,8,9,10,11,12,13,1],[2,3,4,9,10,11,12,13,1],[2,3,4,10,11,12,13,1],[2,3,4,11,12,13,1],[2,3,4,12,13,1],[2,3,4,13,1],[14,4,5,6,7,8,9,10,11,12,13,1],[2,3,4,15,1],[]])

private def row9 : SearchRow × List (List ℕ) :=
  (⟨15,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0)],1,[13],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 8]⟩,
   [[1],[],[2,1],[2,3,1],[2,3,4,1],[2,3,4,5,1],[2,3,4,5,6,1],[2,3,4,5,6,7,1],[2,3,4,5,6,7,8,1],[2,3,4,5,6,7,8,9,1],[2,3,4,5,6,7,8,9,10,1],[2,3,4,5,6,7,8,9,10,11,1],[2,3,4,5,6,7,8,9,10,11,12,1],[],[14,1],[]])

private def row10 : SearchRow × List (List ℕ) :=
  (⟨14,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12)],0,[2],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 9]⟩,
   [[],[1],[],[3,4,5,6,7,8,9,10,11,12,13,1],[4,5,6,7,8,9,10,11,12,13,1],[5,6,7,8,9,10,11,12,13,1],[6,7,8,9,10,11,12,13,1],[7,8,9,10,11,12,13,1],[8,9,10,11,12,13,1],[9,10,11,12,13,1],[10,11,12,13,1],[11,12,13,1],[12,13,1],[13,1],[]])

private def entry (i : ℕ) : SearchRow × List (List ℕ) :=
  (if i < 5 then (if i < 2 then (if i < 1 then row0 else row1) else (if i < 3 then row2 else (if i < 4 then row3 else row4))) else (if i < 8 then (if i < 6 then row5 else (if i < 7 then row6 else row7)) else (if i < 9 then row8 else (if i < 10 then row9 else row10))))

private def db (i : ℕ) : SearchRow := (entry i).1
private def routes (i j : ℕ) : List ℕ := (entry i).2[j]?.getD []
private def guard (i j _k : ℕ) (E : EdgeList) : Bool :=
  shortcutOK E 13 (routes i j)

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch2 : ∀ j : Fin 2, guardedRowValid db guard 21 (0+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch3 : ∀ j : Fin 3, guardedRowValid db guard 21 (2+j.val) = true :=
  by decide +kernel

private theorem batch1 : ∀ j : Fin 5, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 2) (right := 3) batch2 batch3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch5 : ∀ j : Fin 3, guardedRowValid db guard 21 (5+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch6 : ∀ j : Fin 3, guardedRowValid db guard 21 (8+j.val) = true :=
  by decide +kernel

private theorem batch4 : ∀ j : Fin 6, guardedRowValid db guard 21 (5+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 5) (left := 3) (right := 3) batch5 batch6

private theorem batch0 : ∀ j : Fin 11, guardedRowValid db guard 21 (0+j.val) = true :=
  join (P := fun i => guardedRowValid db guard 21 i = true) (offset := 0) (left := 5) (right := 6) batch1 batch4

private theorem allRows (i : Fin 11) : guardedRowValid db guard 21 i = true := by
  simpa using batch0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected) (distance : G.dist a b = 13)
    (cap : Fintype.card V ≤ 21) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) : Dyadic G :=
  geodesic_conclude (total := 11) (root := 10) G connected (by decide) distance cap floor ordinary
    db routes [0,1,2,3,4,5,6,7,8,9,10,11,12,13] (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.Distance13

namespace Erdos64BoundedCycles

open SimpleGraph

/-- The four explicit full-order certificates, together with the breadth
bound, prove every case with marked distance at least ten. -/
theorem long_mark_distance {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (conn : G.Connected) (far : 10 ≤ G.dist a b) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) :
    Dyadic G := by
  by_cases square : cycleGraph 4 ⊑ G
  · exact ⟨2,by decide,square⟩
  have bound := distance_at_most_thirteen G conn (uniqueCommon_of_no_square square) cap floor ordinary
  have four : G.dist a b = 10 ∨ G.dist a b = 11 ∨ G.dist a b = 12 ∨ G.dist a b = 13 := by omega
  rcases four with ten | eleven | twelve | thirteen
  · exact Distance10.complete G conn ten cap floor ordinary
  · exact Distance11.complete G conn eleven cap floor ordinary
  · exact Distance12.complete G conn twelve cap floor ordinary
  · exact Distance13.complete G conn thirteen cap floor ordinary

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

open SimpleGraph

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

def forcedLocal (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := insertNeighbor v (old[u]?.getD [])
  let nv := insertNeighbor u (old[v]?.getD [])
  saturatedMark u nu <|> saturatedMark v nv <|>
    saturatedNeighbor u nu <|> saturatedNeighbor v nv <|> squareAcross old u v

def maskAdj (n mask u v : ℕ) : Bool :=
  if u < v then decide (v < n) && mask.testBit (triangularIndex v u)
  else if v < u then decide (u < n) && mask.testBit (triangularIndex u v)
  else false

def maskNeighborhoods (n mask : ℕ) : Array (List ℕ) :=
  ((List.range n).map fun u => (List.range n).filter (maskAdj n mask u)).toArray

def rankedNeighborPath (neighbors : ℕ → List ℕ) (last : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, reversed => reversed.reverse ++ [last]
  | steps+1, rank, u, reversed =>
    let choices := (neighbors u).filter fun v => decide (v ≠ last ∧ v ∉ reversed)
    let next := choices[rank % choices.length]?.getD 0
    rankedNeighborPath neighbors last steps (rank / choices.length) next (next::reversed)

def extendedNeighbors (old : ℕ → List ℕ) (u v w : ℕ) : List ℕ :=
  if w = u then insertNeighbor v (old w)
  else if w = v then insertNeighbor u (old w)
  else old w

def neighborResidual (idx pivot j : ℕ) (old : ℕ → List ℕ) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then
    let (rank, rest) := variableField (bits/2)
    ((.ring pivot j (rankedNeighborPath old j 6 rank pivot [pivot]),.ordinary .none),rest)
  else
    let payload := bits/8
    if bits%8 = 3 then
      let (rank, rest) := variableField payload
      ((.ring pivot j (rankedNeighborPath old j 14 rank pivot [pivot]),.ordinary .none),rest)
    else if bits%8 = 7 then
      let length := payload%32
      let (rank, rest) := variableField (payload/32)
      let route := rankedNeighborPath (extendedNeighbors old pivot j) 1 (length-2) rank 0 [0]
      ((.previous 0,.ordinary (.route route.tail)),rest)
    else
      let (delta, rest) := variableField payload
      let child := idx-1-delta
      if bits%8 = 5 then ((.previous child,.ordinary .none),rest)
      else
        let count := rest%32
        let changes := (rest/32)%(2^count)
        let digits := (rest/32)/(2^count)
        let names := unpackImages count 0 changes digits
        let used := (belowMask changes count).length
        ((.copy child names,.ordinary .none),digits/(2^(5*used)))

def closingLayers (old : Array (List ℕ)) (last : ℕ) : ℕ → Array ℕ
  | 0 => #[2^last]
  | depth+1 =>
    let layers := closingLayers old last depth
    let previous := layers[depth]?.getD 0
    let next := (List.range old.size).foldl (fun mask u =>
      if u ≠ last ∧ (old[u]?.getD []).any (fun v => previous.testBit v) then mask + 2^u else mask) 0
    layers.push next

def findClosingPath (old : Array (List ℕ)) (layers : Array ℕ) (last : ℕ) :
    ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, u, reversed =>
    if (old[u]?.getD []).contains last then some (reversed.reverse ++ [last]) else none
  | left+1, u, reversed =>
    let reachable := layers[left+1]?.getD 0
    (old[u]?.getD []).findSome? fun v =>
      if v ≠ last ∧ v ∉ reversed ∧ reachable.testBit v then
        findClosingPath old layers last left v (v::reversed)
      else none

def searchClosingCycle (old : Array (List ℕ)) (pivot last steps : ℕ) : Outcome × LocalWitness :=
  let path := findClosingPath old (closingLayers old last steps) last steps pivot [pivot]
  (.ring pivot last (path.getD []),.ordinary .none)

def ranklessResidual (idx pivot j : ℕ) (old : Array (List ℕ)) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then (searchClosingCycle old pivot j 6,bits/2)
  else if bits%8 = 3 then (searchClosingCycle old pivot j 14,bits/8)
  else neighborResidual idx pivot j (fun u => old[u]?.getD []) bits

def ranklessActions (idx pivot : ℕ) (old : Array (List ℕ)) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::ranklessActions idx pivot old seen count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some act => act::ranklessActions idx pivot old seen count (j+1) bits
      | none =>
        let (act,rest) := ranklessResidual idx pivot j old bits
        act::ranklessActions idx pivot old seen count (j+1) rest

def decodeRanklessCell (bound idx basis : ℕ) (text : String) : SearchRow × List LocalWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let fields := compactGraphField basis (n*(n-1)/2) (tail/2^(5*count))
  let actions := ranklessActions idx pivot (maskNeighborhoods n fields.1) seen
    (n+(if n < bound then 1 else 0)) 0 fields.2
  (⟨n,unpackEdges fields.1 n,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles.LocalDistance6

open SimpleGraph

private def cells : Array String := #[
  "DZssJ4D8KcBj6Mp1.NbMsJ4D8KcBj3Mp0.DQCBuJ4D8KcBjTkmT.bNgINxBuKCkTwGoBChk5sqV.0BIN5BuKRPAagcBj5nmV.Bs2BthPAagcBjaMp1.DWzYFhPAagcBjWDp0.aAEG4g3ZRPAagcBi0nmT.0PAagcBiYroS.GgagcBh1qoR.DQagcBhyklw.BoagcBh3Kmv.acBg1Emu.bbYCDcQbvKeEUwWEChk3MqV.GttgQvIXqeEUwWEChkUnmU.ElPCKYDABj0lqV.DQFVPCKYDABjSDk0.GgPCKYDABi4tnz.GgCKYDABiYLnS.DQKYDABh2jnx.0DABg1jnQ.BmAOHL7QBoBjZNn1.DQHL7QBoBi3spU.+JQABSXRg9bSmQo+1gpIAABSYRc9bSmQo+1gpI17QBoBiaMpV.NPiUAAURdGD1tKZCj7WCiKo17QBoBiXMpU.Gh7QBoBhyDkz.DQCBuEDfQBoBhTkmS.KeekCRwBjVlnV.Kee8BhwBjVqnV.DSpTzxgBwBi4LnV.GgDzxgBwBiZspU.GgDxgBwBh2EpT",
  "vxmhXDoVBvGBm6Nn1.D4igACsujB62lMhQ+1grOjxmhXDoVBvGBmXJqV.BoAAACeJmhXDoVBvGBlyDk0.0CQbksg3AAAkYOhXDoVBvGBlZHmT.NAEG4g3UVXDoVBvGBk0nmS.BoAACAwK2lMhVrA6YFXDoVBvGBk3qmx.0UKAAHVAjoVBvGBj3Flw.Gi2lMhVrA64EVBvGBi1qmv.DWQpvGBh2llu.NEG5vGBh0ElN.bMDhgBAcBiaOoV.BrYDhgBAcBiXNoU.NbBgBAcBh3Dnz.2waAgGAcBiZvqV.a2EggGAcBiXMn0.1sAgGAcBh3NoT.NtsOOaHAecBjXlp1.b1gAAJogAAAmwuOKAAcBiZun1.DW2+BgACeIPgYAAnQuKAAcBh3uoU.DW2ShyqAAcBhYOnz.GtgcBg4qmy.1gcBg3qmx.BsEhjyADABi4tpV.1sBjyADABiYup0.NuU8AACkgcMEADABiZRp1.1tqgMEADABh5xpU.GtgEADABhZNoz.NYDABg3toy.DQDABg1qmx.bAp8jswBwBj6Sp1.DTAp8jswBwBj5Pp0.NB8jswBwBjYppT",
  "wAgK7AABiaSp1.DQAgK7AABiZRp0.ChgtQCgBi1Em1.BQwX9gABi4Km1.DQVKGC7AABiXqm1.0AAACdCSmC7AABh5xpU.BoOW7AABhYjpT.BehAIAYBBjZtqV.GgGhAIAYBBi5NqV.GgEAgCgBh1Em0.GzYNCC1gABiWqqV.NACC1gABh4Km0.Ul8BgACkgAAIhAgAACmIQOAABhaKm1.0VAAARGBEoQOAABhXqm0.NCIgAIlAhFOAABg5Loz.0IiAAicCOAABg1loy.GhIVcKAVFlx.NAAXsnQ.NAAWEnP.NBBuAUnmO.DZjXhI8pmzoBk3tqV.Gg8JApmzoBj1Em0.NmDXhI8qrToBk3tqV.GgAACiLXhIFEToBj6Km1.NANXhIFEToBjVqm0.0BIFEToBi5Moz.aBIFEToBi2Eoy.BoEG4QN1EToBiTkmR.G22xgXODIFNpwBlVqp1.GY2tmJODIFNpwBk1lp1.1m25ODIFNpwBkYwpU.YAABSXwGAAKSAIDIFNpwBj6RpV",
  "GtUATygFABiYvpU.02zygFABh1Flz.DbYGigmAFABi4sqV.SpQAAKzpsaKKAFABiVFl1.aAAAE8QKKAFABh5Mo0.0lAKAFABhWKmz.NAFABg2soy.GAwHAABhaSp1.DQAwHAABhZNp0.GgHAABg4spT.GAnRjqHAABjZNqV.NADhjqHAABi5Km1.J4jQOGaHAABiaMpV.BoAACZCAGaHAABh2spU.NZQaHAABhWDoz.Bm2zt4WAABh1Fl1.DQx4WAABhYqm0.aAWAABg4spT.BwwACgBh1Em1.BuMsAAE0QAAE0QAABKwWnJAAABhVqm1.GiMsAAE8UggAJaCIywAAToZAAABg4spU.aCVKMQAEvBHKAZMoz.E5CQQAEggRGWAACYgmSWAABh6MpV.BNEalGIACQwIAAATMFwxQAABh5so1.BoAACeISCAAkUCIywAATUExQAABhWspU.NJQlGIACRwIcVQAABg2soz.DQkKIbgADjwGQbgAAj8CAYnmS.0CG4AA5EBEG4IKAWnmR.GgAXpnQ.DQAVJnP.GlwUASDku.BsDQQXCJ4RBrcBmaKm1",
  "BoYBliAAcBiXKm0.BoFiAAcBh5Loz.NAcBg1poy.GgcBgyklx.GwFhqADABiaNpV.DWwFhqADABiXNpU.NAxqADABh1joz.GgDABg1qmy.2NgR4AEABh3joV.GjB4AEABhWsp0.aAEABg3Kmz.DGoCAAnIOKBIBABiXuqV.0AoFgABhXqnU.2AoYGgABh3uoV.GgAAJkIFBAAABhXqnV.DTUAABNhAAASEEBAAABg5qm0.aUoAACRggAYKmz.NCigAAI6CAYlly.DQeKAWllx.GgAXMnw.DbXMABCQ5tAA5oEUsHcOAcBjXKm1.aAsHcOAcBi5rpU.GgHcOAcBiVppT.DQAADpgXcOAcBiSkly.2AMHcCaABi6Op1.DWAMHcCaABi4Op0.NAOIAHZAncCaABiVqnT.DQAAHbAncCaABiXFly.HNoAHdA2aHcSCgBjVEm1.NAAAASROIAHfA6HcSCgBi1DnU.NcwAEHBYLND2t4ABjYKm1.GgAAQkFgAAJEJxAA4MBND2t4ABi4qnU",
  "EItcbAAUlrgYACkgABCwQAAEmE4gAcKAtcDAAUxSGOEwE9BwBk2qnV.DSETAACiKrXMABDQTXDAASoTm0ADhwElGOEwE9BwBkXKm0.BoAAAlwtcMABLhAADiQEAACTguEwE9BwBj5Flz.BoEUAAOLAZFEwE9BwBjWlly.0AAIDAtcwAEBgQE9BwBiYMnx.DShQE9BwBiWsnw.0CDdwBg0nmP.BsHLMFJZgABj5qqV.DQ2LMFJZgABjZMp0.GwAACkiXglBgABi5Dp1.GqhsQ3kG/glBgABiZHmU.DZTxwUBoBi3ll1.DZiU8AACiKlmOBgABi5Mp1.BOmAAArOhsQ3AAD+GQbqqeOBgABiZHmV.GhswS+OBgABh5spU.BobMOBgABhWDpT.GhsQ3AAD1BEG5gABgzkmS.aBgABg3poR.CVgTgABiaRpV.0CVgTgABiYkpU.NBsQ3AAD9BEG9gTgABhzkmT.WM0JAWBBjWEqV.DQBBuEDczQkBoBiTkmU.Dbbbbc2gAdmAtaZaDgABi3Km1.GjYhukG6ZaDgABiZnmU.KTKeAABSQ2IbgAB5wIg3AAAKYmaDgABh6HmV.GqhsQ3AAD0gRBuSmaDgABh5HmU.NDlaDgABhZQoz.0DgABg4Eoy.G222ZDdiDdydeADABizkmV.GmCdeADABiZNp0.BSYyYAAKSYNeADABh6Np1",
  "1UwHJ5CoKDABkYtp0.Ggc2gAcHAJ5CoKDABjVqmz.g8hULBoBj2EqV.BoAg3CBu8hULBoBjTkmU.MNmGAAni28hUJeABjaLp1.aAQ3SDc8hUJeABjXHmU.CktcDAAUkQ3AADwQEQbgAAFMXkKhIABi6HmV.0CohuAAHhgIg3JXkKhIABi2nmU.GgAASkFrgwAE+HlHkKhIABi3llz.aLFAAAjECKhIABh4voS.GhMLIABg3roR.D4YAAjJTZAUBoBi3poV.bMIwhABFFTRA0BoBi3toV.2IwhABHFTbBgBoBi4voV.DWuAwAFUVTWMIQARIVN8ABoBiXroV.NAN8ABoBh5spU.0BoBg2EpT.aAg3CBvoBgzkmS.DbAwADgcBh6Lp1.02DgcBhXrp0.02DgcBhSklz.wxQSADABh6Lp1.BowSADABhVpp0.KIAAFJBYOADABh5NqV.aVA5tAA5qAVjABhVqm0.G222HAJA+ABiXMpV.EIjAACs6AIAA+ABh3Km1.MPAeABh3MpV.GhUBgAeABhWKnV.GmwAAROBMoAAc/AIAACZg+ABg5ll0.BpsAAEUgQAAdBAKi+ABg2llz.BoEN0g3eABg3HmS",
  "2w7S4kAABiXFl1.BoYS4kAABh5qm0.ZtAYACkhwQkAABh5tqV.aGuBgAKIqgQkAABhZMp0.UkJiAASYRpIkAABh3Mp1.CiI1MQACVCHAkAABhWsp1.N1AkAABg2DpU.JUm13GAAqECbbciCAaABiXFl0.NsAAApMptdjAAUkAAOqgFyJ4AABh6Fl1.aNtUAAOrgFyJ4AABh2ll0.lSbXcYACpwJtt2CAaABh3Fl1.zpTpxAAKyPdZ4AABiZrqV.Bo21QAA66AW5Z4AABh2ll1.GglCU8AACnDZ4AABhZMp0.UkJCAAS8EDB4AABhXMpV.BqoTEAAkECJTwAAKGD4AABg2sp0.JTwAAKTKbXYwAFJTEAAkMCJTwAAKKCIAAABg5Mp1.BoVa4GAAoikIABIoEOKAZspU.NAAAEjgWuGAAkcCIbgAB5kAyDcAACQYCAZHmT.GhIUQ3AADzYBEG4oKAWnmS.aFQUAYJnx.GgAVpnw.0QgUASDkv.DSG/MCgADZ0ATBuAWolO.NIbp8BTBuAVolN.0QbkLxBeARAjs.DRBeATEir.NsG5CdheATBkK.5NnFygshdOr6nsvPhrZDqV.DQExzygFIPCY3q6LlwBLYLpU.BsOSbnkoLIXTYr6nsvPhr4qp1.blOEfAACiOg5NnkoLIXTYr6nsvPhraRp1",
  "1vUFDDAdCwBjYKpU.DQDDAdCwBi4Poz.DQDAdCwBiYvoS.YLjhodCwBkZvpV.BoBkjhodCwBj6Qo1.BoEjhodCwBjZwo0.BKAACRCRhOXgABSQEkUAdCwBjZvpV.NlAABJhFQkUAdCwBi4voU.NlAABKhAUAdCwBiXspT.BvKAdCwBh4Mny.0AdCwBh3soR.NAdCwBh2Enw.NCwBg1qmP.DZZwHhYBiaMp1.DQZZwHhYBiWsp0.aBwHhYBh1DmT.NgSWcBegBBjSkm1.DQZZwF+ABiWJnU.1sBwF+ABh3KmT.DZtaTQsABiaMp1.BoZtaTQsABiWsp0.abCTQsABh4qmT.BQ3OAsABi2Kp1.RngAAmib2YQACbDNxTISGNgmwlLOAsABiaMp1.bGWAACeIAACeIAABOha4pkJDGwToQAA+QQAABMwbOAsABh5qmU.DYywAATISVygAB9giiuAsABhWqmT.GgsABg4voS.DQsABg3koR.LDkJgBYBjaSp1.NALDkJgBYBjZEp0.DQDkJgBYBi3MpT.YCnkhkAlYBj0knV",
  "NcUyEhjYJogap4ABYBh3Fm1.NAAACeLXFMhIY2CeJ4ABYBhZspU.0EpYBg2spT.GhYBg1DmS.MARYACgBh2JnV.aACAEigBh2lp0.BoEigBhSkmz.DMDwQNA+ABi4Np1.GmAQNA+ABiYMpU.bBQTwGgBBi3MpV.GiETAACiIoIAeABh2JnV.DQ1AAACbCIAeABhZlm0.0BS+ABg3Fmz.NAeABg3KmS.GwAABKRIACgBhaJnV.BrAAAEkRIACgBhZJnU.GJoAABhaJnV.aDXFMhIxsEiEqJoAABhZFm0.lNrimQnGNgpLXFMhIMbBSQAABJhGuKZCQY2CmLngAABhWpnV.DZTwAAKIqhrimQkY2CVCEvgAABg3Fm0.DQAACXC1xTISMbBLhAAD0QEAAAkMCAZKmT.aCKAAHpgIUKAWqmS.0eQAHqgJcKAYLnx.0eQAHrgIAVknw.GjILIN5BuAVHlv.GygyHwqoug0Bl6Op1.aAygyHwqoug0Bl3Fp0.GjAyHwqoug0BlYJnT.0MHwqoug0BkSkmy.0Aqoug0BjXLoR.BSzyHzqKoc0BmSkm1.GuKZCTGwRRYNroKWUwkJef/9kUTVLPIfOoug0Bl3Fm1",
  "GjBwUsTz5yMjiwbXQUsphIS8//7I4h4H1IABiZqmU.GjBwUsTz5yMiQsG10FLKYSEvP/+yJCH1IABh1DmT.0AACLC1xTISY2CLCH1IABh4roS.DVKH1IABh2roR.DRIABg3qlw.GSGaAABiYjqV.NASGaAABh4Oo0.BoGaAABhYPpT.NKOaAABiZJp1.DQKOaAABh4pnU.pIApoaAABh4Oo1.GqgAAJkIE4SHACHDoaAABhZwpU.aygDjKAnnnIyAg6AABg4wpT.EJx4AATmE4tcUyE9jYJyBIeAABhaRp1.2MsAAE0Yya4pkJzGwTRBIeAABhYKpU.DQeAABg4Poz.QkFi1DlGAnn85GTIWLUNrpRgUwkJef//ZMhGLUOUYCefzkZOXJAAABhWKl1.2MsAAE2GMmuKZCcxsE2EAxQAABhYwpU.NpWuKZCQxsE6EBQAABg5Qoz.1AAATmMsAAEyGMsAAE+GMmuKZCcxsE+EBxlATzzkZDwZAAABg4FpU.1VlEUA5RgJ55yMgECAYNoz.BoLgMAEBgYCeejFNQCAYvoS.BoLgMAECgYCeejFNwCAXpoR.NWwYAIHAnChA3CBuATknw.G2NihkufR+6ABk1qpV.0MJvgcAHhgJkufR+6ABkZvoU.aGEufR+6ABj3joT.NAfR+6ABi3Kly.8lLn831CgBlSkm1.2w3yUufzfsABk3Fm1.0CEAKjgGUufzfsABkXkoU.FJo+BwAeeA+Slz6PsABkaPoV",
  "BoAqZ7RYABiXjoU.0AABKha4pkJGNglQh7RYABh5Klz.BrlDRYABhWqly.0BT2HAB64DYABg3qmR.Bot5gAeyAyDeQb2LYABg2Hnw.SfA4APbAYvgcAHtgI+AwAe2AwEACEwgBVUA6CQBhXjoS.bgiiiQABjaQp1.DQDgiiiQABi5Qp1.GgiIAECEhHAACWIiiiQABiZPo0.BoAAAJEKiiQABh3koT.NBEQAIUKEcAAJMKiQABhXloy.2AcUPQ+AABjZOqV.aAUPQ+AABi4OpU.pLXFMhIMbBSQDigg+AABi6QpV.DVQCgg+AABiYNpU.CkhEQAIOCQjgABJhhHAACSgmKGeAABiZvo1.BqoQEACEggAAEqEAACTgqGeAABh5PoU.GhEQAIWCQjgABLhhHAACUgmeAABhYPoz.aEBAAhoIIti+AABg4voS.0AACHgrYMAEPBW8wAP3AZBvINwAAhkCAYHnx.GgQq3mAB/ICINxBvsKAVnnw.GiDcQbrYYAH9gPYKILxBeARAjv.GggvGBuAUEku.GggvGBuATEit.DBJpwP3cQrejJBnaMpV.BoBJpwP3cQrejJBnXspU.0BpwP3cQrejJBm4Jnz.GmBwP3cQrejJBmVqmS.DQP3cQrejJBl2lnR.GMyWggfiriFZDJBnaMp1.axiWggfiriFZDJBnWKp0.NMGggfiriFZDJBm3KmT",
  "E1o70mCABkXsqV.0Y1o70mCABj1DmU.ZgJrR3jUxRYBlWKqV.HoAACZCAABHhAAACiImtHekxRYBk6KmV.BowAAE2EAACIgmutHekxRYBkXqmU.GilNHekxRYBj2lnT.GhEIAEVBHekxRYBjVkoy.aBBu4qQb+kxRYBi1Hlx.DQkxRYBiWJnw.GhRYBhWkkv.2wDFhFFhhYBj3Fn1.NGFhFFhhYBjWJp0.DWwBFFhhYBi3KmT.aYFFhhYBiYloS.BoFhhYBh3FoR.1gAB9CkG4YG5hYBhTEiw.2wOGSJYwDtANk4lp1.1sDJEtYAIBjYspU.20p4AAFJGcMstYAIBjZRp1.DW2VGMstYAIBi5xpU.DWwstYAIBiZMoz.awtYAIBh3soy.BszeeVWgABi6Rp1.NNmeeVWgABi4pp0.BoeVWgABiWJoz.Y/PbugABi6Rp1.0DPPbugABi4lp0.CnmitIADBj1kpV.Cik+tIADBj4LpV.DQKqeetIADBjXrpV.2AAAToQAAEjB0p562gABi2kk1.DQAAAJ8LL562gABiZso0",
  "GgEUdABYBh2Foz.0CDeRZBvYBg1Hly.GhYBg1DmR.BtmOGSACwBiYlp1.DWwGSACwBh4spU.NtKeAABSWxwyfACwBi5Rp1.1tlWwyfACwBiZxpU.a2CfACwBh5Moz.DWCwBg3soy.OALAIBh6Pp1.aAOALAIBh3jp0.NALAIBhXFnz.2wOAWAIBh6Pp1.DWwOAWAIBh3MoU.BrYWAIBhXNnz.NtsOKBoAIBiXrp1.N6AAAmi0HyABAMBAAATYRwwAAIBh5un1.DW3wMAATxaAgAQFAXwMAAToQwAAIBhXuoU.1slaD5AAgOA8oIBg4Onz.G2NiY3wAABiaMpV.NAKNsAADBiZxqV.BoNsAADBh1kp0.pOEACWggC4AADBh1qp0.NtgWTIAADBiZrqV.NATIAADBh4Lp0.FJfAYAApIAAAUxAAAChDIAADBhaLp1.GioSjLIAADBhXrp0.NswRIGAABh2spV.02xIGAABhWJo0.2xomgAABh4JqV.G9RowAAURAmgAABhXpqV.NRkwAAUx1AAAE7BZWgAABg2kk0",
  "DQINwAAJRA6LIN5PbUn4w0Bk1Hlz.aAABCUBTCgAAI/AvbUn4w0BkYqmS.0AACE4CAQXUn4w0BjVqmR.bSCgAAP1AUn4w0Bi3tnQ.0bgow0BhWsnP.G222acRQ1IABjXNpV.M1s9P5w1IABjXFpV.BrYP5w1IABi5qmU.BSXGdAABSWBxw1IABiaKmV.aq2Bxw1IABiYqmU.azBw1IABh4roT.aY1IABhWlnS.Gg1IABhXLoR.NBIABg3qlw.BiRhIAUBiaLp1.BoCRhIAUBiXKmU.BoBhIAUBh1Dlz.GPBgIaABiZqmV.NAyxgIaABiXKl0.GgBgIaABh1qmT.YWwYAIcK2AYAJyFsAwATIbJGHgABiVqmV.Gti1DLGUCGEhqXn9/+TRYtQyyjAhhIal5/f/k0S2AYAJogAAJopGHgABh2lnU.0AABAwdRSmHgABhWKlz.0LgMAEFBHgABg4voS.aFwGACDgngABg3joR.Bog3WwYAISDIoAUnnw.wG7PCCoupsABk6Po1.DWA/CCoupsABkXqo0.GHPCCoupCwBk2Kl1.HPPIVF0oABk3ql1.aFQ54QVF0oABkYKmV.NYIbmt5gAfcCkG5L4QVF0oABj4nn0",
  "aAKkgABh2lnT.NAKkgABh2JoS.0Ibmt5gAf0CEG8gABgzknx.G2OKBwsABiaQpV.Bo2KBwsABh4LpU.BrZwsABhYJoz.MGOGSAsABiYjp1.DRuIQAIsIAACaI5oAsABh5wo1.0bkEACNDGWAACeJoAsABhYwpU.GjcQgAR4SUsABg5Qoz.DbAZIBYABh3Kl1.DQNIBYABhWlnU.DQEG63mAB6ICAAEDgZBvrYABg2Hnz.Bgo4AaABh1DmV.tgBgArOlFAAABhWlnV.GgQ3AAATxWwDABPFbzAA9cBAACDQMg3AAAToVAAABg5nn0.NAhuSreYAHsgIAAQeBEG/KAVnnz.aAAAj4K2BgAj4IAYpoS.GgQoAVpoR.DahQAWkkw.DbDFFFCX+2iABk5Kl1.aGwpNiX+2iABk5wo0.DQxNiX+2iABkYKoz.NsNsdlpsS9miABk3jqV.a2CG4AACaLYg3dpsS9miABkUnn0.1qJsS9miABj3KmT.0wS9miABi4qly.22MaeCdK0R4BkXqqV.DW2EG6DhsKqayGEhqXn//8kieCdK0R4Bj0nn0.a2zOdK0R4BjXqlz.IsEmNEWYBkVpp1.NNhDcAAATREG6wSY0R4BjVnn0",
  "BpqB6Dx4BiWkkz.pPAACXCMEPDELeABjaFp1.BoDPDELeABi3Fp0.pPAACRggC8PQeABi3Fp1.GgY8PQeABi1lp1.aagAACbC8PQeABiXKmU.0AAAlIIg3AACBwNKDA3PQeABhzEiz.DQsUPQeABh4uoS.GgeABg3FoR.0NC+ABg2snQ.GbYOSBiwABiaQpV.azYSBiwABh4LpU.VNAesABi2kk1.DRsFNAesABiZwpV.DbbWwYAIMIU9ZwAeVAKmgBGoABi3ql1.BsAAAUIQg3WwAwAVnVvMADy4BKaAUoABiUnn1.bAAAFGEEG63mAB5kA7IN9VNAfYABiWHn1.DYAAApQhDfVvMADzYBVEG5KpoCwABh1nn1.BrlERAAgYJoCwABhZuo0.0IiABBQSwABg3uoz.GkEAAgGAkBAAg4KwABg3FoS.QNzbGBuZjghlgABjTEi1.PQDjghlgABi5PqV.egOSBlgABiaQpV.1gSBlgABh4PpU.BgGDoFgABiZwpV.E6YAACs6ApoFgABh4PpV.bqBoFgABhZuo0.BoFgABg3uoz.NAxVgABg3NoS.2bY1nheQngABj4Pp1.0bfheQngABjYspU",
  "DWzkG7F7HgABiYHnz.BthigmCYKKADBkXql1.2tgBgArOkg3KCYJhYADBj4Hn1.BswooJhIoABjZRp1.DW22xqCYJhIoABj6Sp1.G3pvUoJgmHgABjWkk1.DQAAE6FbAMAE6EwJgmHgABi5xpU.N5TAmHgABh4rpT.BoHgABg4Ooy.BsBQOAADBh4sp1.DQOAADBhYMpU.BgAAFJWwBgApINAAADBhaQpV.NaoDBg4LpU.DbbNYALAkBh6QpV.Gtts7AkBhYDpU.WwYAIGgJ4ACAkBh1Fl1.DcI4AASEEAACQgiG+gAABRGQbhAAAkBhaHn1.NbhHAACRggAASMEQ3NRBukBg2Hn0.UQACCYCugDABSWuAAABhWFqV.hTAACXwNEAAgBAOroAwAUROAAABg1lqV.GgINwAAgDAK2AMAFMdRFGBuATEi0.2EcAAJWCAAYOoz.G6KAAYuoS.IUkOAEHQGE5DgBB0BDw4ngABiYDpV.DcoAAJIgboAngABh4PpV.BoAAEsYRwAAlkCIRwAAkWAgngABhZuo0.JEMpwj4AAUmEcAAJbAkRAAhGAwjgABI0BLAEAABhZuo1.BoAAEmFUAACXQJAQAISgIAAEjwEEAABg5OoU.GgAASoYRwAAl8CREACE4DCOAAEkQEEAABg3uoz.3lBBSAgAQpAUwUEAABg3uoS.0AAEKwFbBgAhWAgAAQLgEAYNnR.GrQUMgUAWrnQ",
  "GkNyF62GAB/kA+QKINxBe4HBhRAjv.DbYxRQ/DmIAIBkXKmV.NbZhQ/DmIAIBj5wo0.BrbA/DmIAIBjYLoz.BrYDmIAIBiWsnS.aDmIAIBiXroR.DbYHggB9CUcAxDwIBjXNn1.DbbnsAAiixz4KWMST96MiiNe6EAP4SjgGIAIBi3tnV.GjIKWMSTx6Mjixz4KWMST96MjiDgGIAIBiZqmU.DRkFLGJJ49GRIWOfBSxiSfvRkSEGIAIBh1DmT.aAACLC57AAIsIGIAIBh4roS.G0oGIAIBh3LoR.GgIBg1Jlw.KAaCABh6Pp1.aAKAaCABh3jp0.2BRwAtSwBi1qmV.0KOAFiABiXKl1.MWqMoDEk5x6MrLFqlGAxJOcejKyAAAKYrYAYAKzp7oQA8YFQwACABh2lnV.aCUHggB5QIwACABhZtn0.0A8EAPOBCABg3Nnz.NH6GAABiYPpV.GS0GAABiZwpV.aqBo0GAABh4OpV.aA0GAABhYJo0.Bs5FqeAABiXFp1.NMOeMAAnQlqeAABh4tn0.GSEeAABiZwpV.0AAAoiEZMAAFCFGUBiScejIeDoEeAABh4OpV.1qAEeAABhYPo0.BGTAABSQAACki2KlGAxJO49GUli1SjAYkncejKSOeMAAmoLwQA/YFQQgAABh2jn1.BsZOe2AAURc8MAAoiLYpz5RgMSTvvRlEWLU58owGJJ33oyiIAAAm4IQgAABhZtnU.BzwwACkxkwAAUxAAAKYlsVKMBiSdx6MpixapRgMSTuPRlMRzxgAE5BeCAH/AnAgAABhXNn1",
  "Gqxk57YABQhc8MAAoQlsU58owGJJ33oyhCxanPlGAxJO+9GUIQAABOwXuhADwQF4AA1HBiXtnU.DRzxgAE9B0USBuMDc1HBhzEiz.BoFwGACDQMBJPRimeAE1HBh4poS.0FwGACDwMBJPRimiAE1HBh1poR.aCDdbBgAhEDEKEDc1HBhzkkw.NmBQDTQYBiaPp1.1sBQDTQYBiXsp0.bMKG8ACABiXlp1.KH4ACABiXtp1.DbWFRQwACABh6Pp1.BoJQeCAHqgIwACABhZtn0.DQDwQA9cBCABg3Nnz.bMOeMAAnI4EB4ABh3Nn1.DTZgAABNEEB4ABhXtnU.NthoMaAABh4qqV.NMwMaAABhYOo0.EZOe2AAUlzwwACkgc8YABNheCAHwgJQQgAABh2sn1.DYyYAAKIqgAAAJ0IQgAABhZtnU.BzwwACkxk57YABTFzwwACmIAAAowhzxgAE+F4IAfKAnAgAABhWsn1.arGTAABQhJVKAAAExBe6EAPnAQgAABg2snU.DRzxgAEzBMUGBuATEiz.aAAYpoS.NAAUkoR.0AAD7wEAVkkw.2EjBkNASIBj2rqV.BsjBkHANDBj4KmV.BobEG5INzBkHANDBjVHl0.GgBkHANDBi5Qoz.DQHANDBh4Doy.NiSmiwEtDBj2sqV.BobCmiwEtDBjVqmU.2AAAKSOU0KANDBjVDmV",
  "0NiDdVIN1BE23AABjVHl0.BoBE23AABi4wpT.Dimm23AABj5DqV.E0QNcUE23AABjaQpV.NAAATxAUE23AABi4JpU.NJRKMIAEjBE23AABiYDoz.BCceAAE5UEEAABh6Rp1.BoIywAATRUEEAABh4LpU.NAEEAABhYJoz.NhgcUE0weABjWrn1.OeDAAKzocUE1wCwBjVqmV.G2254MAAqi0cUE1QaABjVDmV.c8GAAVnRBuqkG7igmmAABi1Hl1.0EgQAJDAxlgAAmwxlgAAmIKgmmAABiYwpU.GglGEACRQNKYommAABh5Qoz.0HCmmAABhYpoS.NAAWJoR.UkcDjQDBjUkoV.BCIwAArKkjhLTQDBj4Jo1.0VUkEDTQDBjYpoV.0AkEDTQDBi5vpU.aAEDTQDBiXjpT.GxlhjyA3QDBj3KmV.GtsBjyA3QDBjXrpU.G25UwAAKSFAIAgGA6MEA3QDBjVqqV.2U8AACiKoEG4AAICgMg3MEA3QDBi1Hl0.GAMkkAUcDBjXspV.EpsAACs6AMM8AUcDBjVqmV.GlMdwDQDBj5Pp1.aAMMdwDQDBjXrpV.BKbAAArOgIN9QAAgeAyDcwzwDQDBi1Hl1.DQAABNQaUe6EAPfgEzwDQDBiWlnU",
  "DRxQeCAHwQCNYBSwBiZNnz.0B4IAfDAJSwBhXNny.2A7FAPeABiaFpV.GmwFAPeABhykpU.GgPeABhXNnz.M2PJAJeABiWrn1.DAAAE0dB4YAeABh5Nn1.aJiAAJ4gYAeABhXMp0.aCUeABg2snT.YdMYABOQovgAABh3sp1.BobnjAAJogvgAABhZtn0.KS54YABSXTGAATxHgAABg6Mp1.BoVdMYABMhHgAABg3Mp0.Boc8YABNhZQAVqmT.CciFG8wkNcs/r/I9AgAgiwBh3Nnz.JiAAJymYSGuWf/FWkAIKAAiwBh6Op1.0TEAATRTMJDXLP/irWAEKAAiwBh3Ep0.aNQ90IAfjAIiwBhWrnT.DRzAaCwBi0koV.Bhm6OIACwBiYpoV.DQ6YwACeMwIAE+EOIACwBh3rp0.KS54YABSXTGAATIZgQAJiCTAgCHoCIACwBhaLp1.aFXTGAATYZgQAJmCTAgCH4CIACwBhXLp0.NDnjAAJ0NKIN1FAACAEAyDewBg1Hlz.1zzAAJPAvCpBuAACKICMDewBgzEiy.aAAB/MAgAAgFAKYKACr6AGwBg4Ekx.0AAD+oBBwKACr+AGwBgykkw.CSzRnfHoA5DBmZEqV.0CzRnfHoA5DBl2EpU.BtgSKLt74/0A5DBm3tnV.G3oCRRdvfHoA5DBmaNnV.0BRdvfHoA5DBl3spU",
  "pLnhgAFJAAAChCJMpNwCwBj6MpV.0KjKJMpNwCwBj3MpU.GmyG4SDdMpNwCwBjYnoT.BoJNwCwBiVqmS.1kNwEG6wBg3HoR.BsCHokAABiWqmV.BpshuEg3HokAABh5noU.UgAAKSNkN2KXSMuHACkgQbnAkAABhZnoV.GqhokAABhYjpU.NkNwkG5Q3AAABh5noV.DQAAAFEZHAAABhaRpV.BoNXAAABg5xpU.GjZDcCDcAWHoT.G2zCygUcgABi4NnV.1tjagUcgABiYKmU.DYAABSRtmKBWgABiXqmV.DQQ3VEg3KBWgABh3HoU.BsKgwcAIPAmKCUgABiYKmV.BzwwACiIAABREhvokG4xQGAABh6HoV.NDnhgAFMdSG4EG5QGAABhWHoU.DQiEACIQIimAABg5Loz.NCIQAIjAmAABg1poy.GgUKAVJlx.KRmHACMyjMOAEZCMwYARlcZhwAjKozDgBGbPpoAofCBkYjp1.GmSIKgAIBjaRp1.BobIblwGACHwIQbwAgCGsAmSIKgAIBjVnoU.0C4hgAiQyIKgAIBi2Joz.aBbAwARYVRYHACLCKgAIBh4qmS.CU2AABVhnGQcAI0IRkDACNDIEACUi0AcIBiYjpU.lPAAApLhjSgAIBi4rp1.aBIEACWJjSgAIBiYppU.CYIAEiGU8AACkyngAAUxcECgAIBiZRp1",
  "BoEgQAJMKpKYNgAMDBi5xpU.GgAABKhWwGACVCuIYAIuCNgAMDBiZJoz.NDlXEMAEZBMDBhVpoy.BoAAD0cAVsDABGwbFMDBhSkkx.MGYgYgrgABi5po1.NZg4YgrgABi1JmU.GbKAEAFJAjhiGgABi4DqV.BrENypINzhiGgABiXHoU.DWwBiGgABh4upT.aYHuhAD1MAWgABg4NnS.MGAjgABiWJo1.NAwoDgABh1JmV.DTbpGAASxAoDgABhYEpU.DRsKgscAITgLgABg4Klz.FvDZAABiVJmV.DQPDZAABh4ql0.FACACkuaBQAYBiYrqV.aAroJAABhUko0.2YHuhAD2UARmWAAEkBi3tnV.DYFzQ0AEkBjZRqV.CU2AABWdKhzQ0AEkBi4uqV.BzQsBgkBi2rnV.54MAArOlXNDwAkBiVFl1.GznmAAS0EHggB7eAJxQACABh3Nn1.BA3c8GAAVnVQAARWBGBu5oSAABhzEi1.aBoSAABhWJo0.KSAAAKGDoAAkBhaJo1.IG7ngwACpCS6AACMQIwN3HAAABhTEi1.0DVxXAAABg1po0.NOeYABJIEAACSQJDcEKSDcAZHoT.ac8wACSwKwpDcCDcAVnoS.NAAAe/gDkKAWEkx",
  "GHggB8CALxn6DUaABj2sn1.aDBn6DUaABjWrnU.DYHDLMQkCQBj4sp1.02DLPQZgABjYrpU.CVMAACkm6gYABTESM/QZgABjXLqV.DZTwAAKIqueGAAUISUFQWOAEC4BM/QZgABi4Kl0.C6AMAFJlJniBgABjYDqV.Gza6AMAFEQIhniBgABjYPqV.NhdAGACmIZhniBgABjZQqV.SmwAAKzqoXQBgAoQmphniBgABi4OqV.aBButgDABRhZVwGACCEAwAgCCaAJniBgABiUnoU.GgHiBgABh5Joz.DQBgABg0koy.GgAAfNgCAAUEoAJgABg4Ekx.DoQs1MeYSGugf//kVwEORCzUx5hIa6B//+RXARxIWamPMJDXQP//yK4CEDcDWQs1MeYSGugf//kVwEAAEVwEYG8gijl4ABjTEi0.NbBUGDgBBWATl4ABh4KmT.BhbqAcgABi5Op1.BoIG4YYG7qAcgABiTEi0.UmMmAACkzMJDXQP/igvABmIAAniwKAcgABh6Op1.arMwkNdA/+KDEAGYgACZCwKAcgABh4up0.DRlB7oQA+pAEcgABhYNnT.FITHACDcAgmAgCIgyMEgABh4Dp0.2DWDYEgABiVFl1.aOmMAAniYDYEgABh4Pp0.BSXPDAAKS6YwACZCEwEARcEAAApjoEgABhaQp1.DRV0xgAE2EJgIAjIJLoEgABhYOp0.DRzxgAE6GlEG64DABCCAQAARsGQbwAgCDaAMgABg2HoT.KQmOAEIYBCYEACcpeGgABh4Dp0.e6EAPuQBWC4GgABiYNnV.GzMJDXQP/ihFABJgQAJ4gAAAojZIGgABh6Qp1.0mYSGugf/FCOACTAgATIRrIGgABhYPp0.NCG7KtgGACbCuAwAQlgFIN2gABg3HoT",
  "KQmOAEJoBBMCABOhmAgCJwMnCGCs4cCBk4Dp1.BNEApmeCGCs4cCBl6NnV.aBOmAAAqiqg+CGCs4cCBl5wqV.Bo6gwACZCUAgATMEoAgCLQM6YAACuKg+CGCs4cCBlYOqV.DXPBgAFZdMYABNhAJVUECGCs4cCBlaQp1.0VdMYABOhJgQAJuCTAQBGIFlUECGCs4cCBk4Op1.aOeMAAnwgAAJ8JDcAABOQVsAwATkFcBgAhZAIAAIzAyDeAEAQhQBECGCs4cCBkZnoU.0c8YABMQRFIb2KuAwAQtgEAAEagRBvACAIQ4AiGCs4cCBj1noT.0AAEbgQAAP0QBAABFMBWwMAEUwEAAERYBABQtgAmCs4cCBjYkky.DchQAAP0wBVBRoFABQugAis4cCBi1kkx.BpDchuQvWwYAIYQDhAsaAogvs4cCBiRAjw.Bo1wFIXtEANtIATBu4cCBh3Imv.0EL2iAG2sAJg3cCBhUomu.aMN7aAUhOwvcCBhTBkN.NYbqgBQzgAiBg1jlM.NYbqgBQ0gAiBgyjlL.Bo1gCsL7BuASChq.BsbBgJobw20ovtKhnZun1.a2wQbgwb6Jobw20ovtKhnVIm0.2YQbsZg3nRNDeGQovtKhnaIm1.DWzCDdhg3nRNDeGQovtKhnUEm0.2KQAAFJszRNDeGQovtKhn1EqV.BthSAAAojrzRNDeGQovtKhnVqqV.bqDKGDfRNDeGQovtKhm1olU.NbEgbhNDeGQovtKhmTEiz.G2xiG7Mb6E0MouGQsv9pV5o6Np1.1sEG6mgkAJosGDfQmhlFwyFl/tKhoZom0.NbBBupoJACeIMG4mhlFwyFl/tKhn1Imz.2AaCCaGWQyFl/tKhoZvqV.GhsCCaGWQyFl/tKhn3lp0.0KaCQAnjqCaGWQyFl/tKhnXLnz.MNsCDkJobwyFl/tKhoXNn1",
  "DRMQABNEHJVzKVFgIBlWrp0.TEAATxAAAKSpoEgBSRJVzKVFgIBk6Lp1.0TEAATIVRJVzKVFgIBk1qp0.BoZVNBIATcEQbuKGDdVzKVFgIBkXGlz.DQTKVFgIBjYpoS.aCVFgIBiUkoR.aFgIBhSDkw.DMUEGAABh6Sp1.DQYUEGAABh5Kp0.GgEGAABhYlpT.TgAATlQGAABhaRp1.0BOAABNFQGAABhYkp0.DdQGAABg1poz.GPEgBABiYrqV.DQPEgBABh2ro0.GwAABSRBuBg3s8WAABh5olV.aAg3Khg38WAABhYom0.Gmwg3Awb2AABg2olT.YwxQAABhaRp1.aDAxQAABhYqp0.0alNBIATxEVQAABg5Loz.CcgposAABhykpV.BtsKOHoAABiXKoV.J4vgGAAKzopZoAABh2lpV.apoCQArJRwQAABh3lpV.JsL4BgACs6VJVJAAABhVFpV.0AABOhAAACZglNBIATMEAABPQZAAABg5ro0.BvKFFeKAVqoz.DQkDcATEiy.NAAUmlx.GwxByAgAIBi4lpV.0AbhAgAIBi2rp0",
  "UkpoEgBSSS/FOAABi6Lp1.BoKi/FOAABiVqp0.NAQbgAARYVOAABhYmlz.Bm2BzdKOAABi5FqV.abAAABNHdKOAABiYtpU.GmwQbgwbqOAABhVolT.FBEDhXgkBj3Dn1.oIgsCAkBjXMn1.HpiqgiDQAkBi4On1.NhBuDBuoIgUBoYBjVIm1.GiDcYN1BEBgAYBi1olV.poCQArIg30AAEdB1UEQOAABiYml1.NAAACfCKaCQAnwgAAE1BEQOAABh5xpU.aBFDiuAABg4qpT.DbbCG4xuoABpMh5i3NqV.a2bENxC8w3xfpMh5iVIm0.DZsENzG+gABMh5iVqqV.0BUhuRew3xfMh5h1olU.PAkBhaOoV.aAPAkBhXDoU.agAAkBh1pqV.D6DAAFEQcgAAkBh2rqV.B9BgACmOlUgAAkBhVqqV.aAAAJqC+AwABQhJSmgSAFKGlkBgzFl0.CgQBBh6OoV.NACgQBBh3DoU.DZt9BgACkg8ABoKBh2rqV.BIoADABh4pp1.DAaoJADABh5Rp1.EpsAACs6JA3AAAKUOvgADABhTEi1.GgAACYwL4DAAFGFlAACGICIN3KYNzABg2ml0.BIAOABBh3DoV",
  "NAAAQ1AVVNAkAKIjFMG5ghRjpEmkBk3ml0.JpAvgMAAUkAAApIAAQ3AQAACmIg3U0CQApiAACJICAAAUUEwbmCFWJEmkBkaGl1.GgAACawL4DAAFEVQAAhyAkog3AABEsBcUwbmCFWJEmkBkVGl0.DQaFCFWJEmkBj5Joz.BoFWJEmkBjVpoy.GhEFWJEmkBiyDkx.GgIFJEmkBiXsnQ.aJEmkBiWLnP.GiDcQbiDcIG8mkBhzkmO.M2B5QyxygMYBkXtqV.NNmFDLHSAYBjXNn0.DagQABSQsoZYIAYBjWrqV.GtlRBuDBuoZYIAYBi3Im0.NbbM2ZYIAYBiYwpT.BrbBYIAYBh4Koy.BrAIAYBhVqoR.DQQbjBuYBg1olQ.Nm2DEU00oBABjYqp1.a2bDU00oBABi5On0.DRg00oBABiWKoz.BoD0oBABh1joS.BoDBuoBABhWolR.G22AYZIYKgABjYNqV.GttgZIYKgABi1qoU.NNhIYKgABiZNoz.BpgYKgABh2roy.DWIN2DBuKgABhXImx.Bm4wAAjISOa84ABi6Ko1.0zjAACKISOa84ABi2Ko0.1gAABHFua84ABiVjoT.GsQbgwb684ABh3Imy.bYDmgmpKBwBj3qp1",
  "NNg2egk6GAkBj1joU.1sAk6GAkBi3Nnz.2mIAAnIHkEkQAkBjaNp1.BraYgACaIHkEkQAkBjXtp0.NaiDcAACPghg3EkQAkBiXImz.0AAEXB5QAARCBEG4AAQWBBg3kQAkBh4olS.DZFGFEG4AAQaBBg3kBg3olR.0JA3eFkBgzFlw.G2woJlhQAYBjXDn1.NYMJlhQAYBi5xpU.GsFhQAYBh4rpT.22LGgMAYBiVjoV.1tgQbmgMAYBh1olU.BhtsOHgIAYBiXDn1.bY2gAABRFwEAAYBh6LoV.GtsY1EAAYBhVqoU.NYOlEAAYBhZFoz.GsGYBgykoy.bBvJAABhaRp1.BrYPJAABhYrp0.1sPJAABhSkoz.DMHAhggAANi5rqV.a2GCGKAABh4qp0.6QAAFJYw4GKAABh3qqV.NVbBBuwwbmKAABhYolU.YN1B4FmgBiXDn1.ZgwbqDQG4ABiXolV.0oNBYABh3Mn1.oLBoABh3Nn1.BqoJVBIAABhXKn1.GthSgAAJqDIAABg5lo0.BrYOLIAABg1Foz",
  "GgQb+KAACEwJg31VDgkBi4Gly.BoAACFQJVDgkBiTEix.aBBuuFMG7gkBhVGlw.NDgkBhWsnP.bbMcsEkBoYBjYjp1.1tgsEkBoYBi4tpU.BtyngAAUlmNzQkBoYBi5Rp1.GttVmPQkBoYBiZxpU.1tgkBoYBh5Noz.GtgkBoYBh3Noy.DWwg3DBvoYBhVImx.GwDDAggAYBi5Op1.BrYDAggAYBiZKo0.2wFBMAgAYBi5Rp1.2AAHuCINwYN1DAIgAYBi0Fm1.E6YAACqKrZoUUAgAYBiZKo1.GtsJQUAgAYBh5xpU.NbYAgAYBhYqpT.1sAgAYBhVqoy.BoMUQbjBuYBg1olR.bAINxg3UMHqBYKBjVIm1.BqQNyhg8QAKBi0FlV.NgAAecCIN1NEgBHFlNASAFZGDdQwf44ABi4Im1.Nj4BgACs6pqQAekCINwAARISowbqGD3AABiWolV.aAGD3AABh5xpU.BoD3AABhYjpT.aD3AABhVjoy.G2CQPQAKBiaRpV.a2CQPQAKBiYvpU.NGwg3Bg3PQAKBh1Imz.M22FhgYgBABi1qp1.2pqQAfkDog3AABGQQAACaIwb2GBmAABiZolV",
  "Bo2AAH7AiDdTRIARsEpoJACeIwb64GAABh1Im0.aNqakAH9AiDcAAEdBEowbmAABg2olT.DQGAABg1poy.bAN8WAABh6RpV.DTAN8WAABh4vpU.BptTUgA8UBCDcAAESgQwb2AABg0FlT.GgWAABg2roy.GwDAAAGBhWlqV.BoAg3U0SAEVgQwbmBg0Fm0.GAoABYKBh3tqV.0AQbjBvYKBhVIm0.FgAAKBhVFqV.GgVSBuSqBg0FlU.BTQkAJcKmpAB6oCwMG/gA4ABhXolV.DRgAB64CIN1NEgBG4FlNAkAKIjBu4ABg4Im0.CRgvgpo0gBSVNAkAKSAAHsgIg3U0SAEcgSmgSAFMVNAkAKcJg3EAAABg1Im1.DRTQkAJKC+AwABRFVTUgA9sBEG4AAI7AiURTBuAWolU.GgAACTglNCQAk4IAAEvBAAAk8CAZLoz.BokUELEKAVqoy.BoU0SAEQQFIG4IKATFlx.BtmYo4AAuDKBjZDqV.BrbMxqCoAAuDKBj6Sp1.DUgblB0HASDKBj0FlV.a2wB0HASDKBjZxpU.DWwHASDKBiYupT.22Y4FAAuDKBjYjp1.GtsFAAuDKBi4rpU.ClbblPAAApJmgAAuDKBi4jp1.NbbVMYuDKBiZxpU.BOmAACbDRAABNhjTAABNhbAcjNDASDKBkWrqV.G20GAASDKBiWkqV.DQAAE+FsIN9QwbyDKBh1om0",
  "a2EUDnAAKBh5Loz.GtgKBg2roy.CjwygABBi5RqV.GgPJABABhykpU.DTampAB4MAiDcAABLEYN5ABABhWolT.agPFKAABhykpV.02EG4YN/FKAABh1om0.BSTCsAABi1Fp1.bYAlNCsAABi6Kp1.abYVFNCsAABiYqp1.aU8sAABhykpV.0ytqakAHkQCAAAnwiDcAABJQRg38sAABhZolU.02pqQAeTAIiiDcAABJwRg3sAABg4olT.NsQbgwbmaCWAABiWolV.29AZpoAABh6Lo1.DTbBpoAABhWro0.aBLoAABg2lpT.zYcEI4AABiZpqV.aAEI4AABh5Jp0.DYZuaU4AABiZjqV.oi1ww4AABh6Sp1.GgGow4AABhZDp0.PU3IAPTgEp4BYABh3Mn1.YKWAJoABiXuoV.NApoBoABh3Nn1.D0wpYHgABh4On1.eqkojJsDkABWGAVLAAABhXKn1.aAAACbgqUAABPwbAAABg5lpU.DQkUEKAVFpT.DQAACKoDkKATEiy.aBBuXBTBuAWmlx.DYGllmApoKBj3NoV",
  "1gWADAKBh4vp0.DQDAKBhXDnz.NsCuSAKAKBi6OoV.DWwOSAKAKBiXtp1.DWwSAKAKBh3NoU.GgKAKBhXMnz.BsJA3dggCOAKBi0FlV.1sAgCOAKBiXuoU.1tgwbiOAKBh3omz.2wOKBIAKBiXrp1.1t8DAAE0QKBIAKBh3uoU.Nb1BIAKBhYOnz.BsJA3OOAOAKBiUFlV.NgAAJo6AAAmIIAAAJyC54AAKBh5un1.BrYAACeL4GAAJmCD4GAAJ2D4AAKBhXNoU.a2SqKGiqBg3Nnz.CkyqWZDcWsE5WopkNFrBHsBU0EgBOVJsACgBiUEm1.NAtRTIaLWCPoCIN1NEgBE4EAAAmiYN5sACgBh5olU.2MQbuyRMFgABi5olV.aAGDeRMFgABiYIm0.FJfAYAApIQbhTQSAE2EAAApiYN5HwAABh6Im1.NFQg3CmgkAJ0JKYN5HwAABh3om0.BsEN8b6cLnAAB5jZro1.NG2INwMG7hc4AABiVIm0.BTQJACmKmgSAFJNsQbgYN3OHwAABiVIm1.BpKqbYg3AwbuHwAABh2olU.EaMAAFJD4HwAABiZyqV.aCNGAACiIQHwAABh5xqV.GxkwAAUx1CmgSAFOHlHwAABhSkp0.NhBupokAI/Agwbm14gAABiWolV.NCP8ABABiZjqV.GgP8ABABh2lp0",
  "BsEG7AAAKSU0EgBMYEwb+91h1OBwBkZom1.BopqQAf9AKrBg391h1OBwBj4IlU.Ul8BgACkqakAH/wCAAAUxEG6miQAiSAgAAEzgVNAkAKDAmDf3WNOBwBjaIlV.DRVTUgA8BAElEG6miQAiWAgAAE0gVNAkAKFAmDf3WNOBwBjXolU.Rum4y1zrGnAZgGXmZro1.NAtrnWNOBwBkZlqV.ajnWNOBwBkZxqV.GgFUjnWNOBwBj5yqV.0MpTQJACjDIrnWNOBwBjYlp0.BGTAABSQAACkgAAApQlNAkAKUIAABSwXWNOBwBi6Fp1.bGTAABRFUcrRXWNOBwBi1Fp0.0KaCQAnkCAACLEA5C2NOBwBiTEiz.DQAACLoCIN1NEgBF0BKRaSjB0SAIAAIswCYN9OBwBh4mly.DQ+CiDcpFpKMHRYAtQKYN9OBwBh1Glx.DQAA8XAEpqQAeLgCOBwBhXsnQ.GjIChwBg2KnP.NjMLFH5QOyAIBk3snV.NBYoxQOyAIBkYupV.NDZDcDBuoxQOyAIBj1Im0.aGyG4GDcxQOyAIBjWolT.aBQOyAIBi4Loy.o454OyAIBkWro1.SRNFHHAOyAIBj1qo1.0EoAAJYnHAOyAIBjZwpU.DQSgAAkQnAOyAIBi4FpT.1lAOyAIBiSkoS.bRuELzDfF6ijFP+QBB5k4Im1.0bI3EXjDfF6jFP+QBB5kZolU.NGRuIvGG+LzFP+QBB5j3IlT.YDgkh/214IBk4Op1.2254MAArJDcbMG7gkh8ngIBj3olV.NiG4MG+yW0h/yAIBk6IlV",
  "DTYhuBg3cWxk2M3kAIBl5IlV.0c8GAAVx1IbiUMG7ghk2M3kAIBlYIm1.NAAAJ0LYhEpFpwowkYIhk2M3kAIBk5Lo0.DXKBk2M3kAIBkWloT.BrYhEpFpwowk4M2M3kAIBj4Loy.CESkWnCjCUgAASlshuBg3cpZ43kAIBkVIm1.GkIqK0i05cYSRU0JACSLZDcDBupZ43kAIBj2olU.DRCJSLThRhLFCKitItOXGEsYRKRacKMJaDZ43kAIBjYLoz.BoSlNCQAkQ+L43kAIBi4loS.lJCJSLThRhJhQiorSLTlxhJhhEpFpwowkEDICT43kAIBkZro1.aAAAkiAAASoSmhIASoQAAJDAqCT43kAIBkZFoU.NAAASxIRKRacKMJcMIqK0i05cYS4YRKRacKMJFAiT43kAIBj2Loz.0lBFHCz43kAIBjVFoS.aCG43kAIBiUmlx.DQEDcIBgzEiw.2jcELxhvi9wGTYAB5i5om1.NGBwybAABiXLpU.DRkNwGDcybAABh3Imz.NsQbnDfXg2SAIB5j1qpV.3pDcDBvrwbLAABi5IlV.aGyG4GDfwbLAABiVIm0.CmgSAFJU0EgBMhNkNwMG7vNLAABiVIm1.DSoAACbCbIbgYN/NLAABh2olU.BopoJACdCpdLAABhYFoz.DQQ3AABBQbAABg4Gly.BZUjgAYBiykqV.0AIG5UjgAYBiTEi0.BtiDc4bmCqSwAB5jVqp1.BOmAAArOghuAAAURFFSWAABiYGl1.0bEN9QYN1SWAABh5olU.Bo2IbgwbyWAABhVolT.NBy2AABg4Noy",
  "NgoABYKBh2sqV.DQbIbjBvYKBhVIm0.bFgAAKBhVFqV.DQKhA3KBg0FlU.NgoABoYBh2sqV.DQ2Q3DBvoYBhVIm0.2xIASAYBh2lqV.aBDdgwbyAYBhXom0.FJc8MAApJDcAAApiDBuYBg6Im1.0FSG5KDBuYBg3Im0.ZDcAAApIMG9gAWABhXIlV.0CG6mgSAFEWU0CQAoIIwb2ABg3om0.c9TQ5ACkqaBIAUkhupoEgBTEpoEgBQwRg3EAAABg1Im1.DQc8MAAoiqQ3JSijBuAWolU.bIbgwbmBIAJkBiVIm1.BoBIAJkBh4lpU.EqYAAFJAMAAJkBh2lqV.2U8AACiKoBA3JZkBhTEi0.222CDcCAB5waxJjWJn1.54MAArOkNwwbiAAODKBiVIm1.KaEgBJYEaEDdIAADKBh0FlV.SgAAlsCAoDAAkBh4lpV.JTYAAFZ0AACXQIpoCQAqiEDcAAAoYKsgAAkBhTEi1.DQpoEgBShIb0oAAQTAVFkBg4Gl0.0AAAlMCKaEgBKYEAABIEBkBg5Qoz.aVCgMFkBg4Koy.2zYCLobCxq9oYBl3qqV.0AuhsPK9oYBk2Kn0.BtgIuhsNH9oYBlXKp1.GAAAKIjRF0Ngo9oYBk6Mn1.0NqF0Ngo9oYBkWDn0.GhgNgo9oYBjWsnT",
  "223PGAATltjkmACxABi3Mn1.NtsAABNFtmuT4ABABiXsnV.DTYT4ABABh5Np0.pMZMAAFJNumMAAmQh4ABABhaNp1.NVNumMAAmwh4ABABhYtp0.Boc8YABOhpSG4YNxABg1Imz.bYQ3ZswbqAGWABh6Im1.BrbCG7MwbqAGWABh0Em0.aAGWABhXMnz.2zmIAAnIOKACWABiXKp1.E0dA44AWABh6Mn1.BoAAATxA4AWABhWsn0.0EoWABg2KnT.wAACcg49gAABh5snV.NA54wACaIKNgAABh3Mn0.Z1AwACkhQNgAABh5uqV.NDnhgAFEVQNgAABhVqp0.DDOeMAAmwhpNgAABh5sn1.aHTGAAToVRNgAABhXqp0.BSXPDAAKS6YwACfCAAAUxFgAABg6Kp1.aFXTGAATEElFgAABg3Kp0.Boc8YABMwTFCFIbjBuAVolT.yG6mgkAJyBg3MOelwAYBjXIm1.U0BIAVlphyRwAYBi4Fo1.BoByRwAYBiYJpU.50hwAYBi5EqV.2MXR0hwAYBjZPqV.0FRh0hwAYBi5OqV.BoAAABQhMCBwAYBiaQpV.0AyiBwAYBh4wpU.IUi4AAUkR6TwAYBi4tqV.NIyYAAKIiJDwAYBiYKpV",
  "NAeBIkBh4Jo0.NkNwYN7G2cBIkBjYom1.GmyG4MG+2cBIkBi5IlU.bDTgcBIkBi5DqV.GW8kcBIkBjZEqV.DY1WwkcBIkBi5KqV.0BKkcBIkBiYwpU.pIAAACigqAcBIkBiYNo1.BpUIyYAAKCCcBIkBh4KpU.BGTAABSSMlNYkAKTGTAABQwYyYAAKSDYABIkBh4wpV.aFRTQJACiKi2LIkBhZQo0.BoAABKUBFNBIATaBCBu0LIkBhTFlz.G2MIG7EfQAjgKBjUFlV.abNhg3fQAjgKBi1om0.Go8gIDtYKBkYJo1.bA9aj2ADtYKBj5Qo1.BttCBuUewAbgKBjUFlV.UIdBR/ADgKBi2LnV.aGUB/ADgKBiZsn0.2xmJ9ACaABiykqV.BoAn8AaABiZsn1.NNggbtX8AaABhzEi0.0AaABg3Mnz.NhgEGABwKBiXMn1.GwwAAE0Q0RYAAKBh3snV.Ght0xgAE8RYAAKBhWrp0.DDc8YABMhBp4AAKBh5sn1.GhumMAAmwh4AAKBhXrp0.FJc8MAApIAABTF0xgAE6ENAAAKBhaLp1.0KkrpjAAJ8IKBg3Lp0.LB6bAABiZFqV.bYJLAABh4Fo1",
  "BoCRwDABh4JpU.NkNwAABQhGDfy0hwDABi2olV.DesWEhwDABiVqp1.BoAAABTFQBwDABh6QpV.GgCVwDABhYwpU.EKRcAAKSAMDwDABh4Jo1.BHggDABiYwpV.0AAApiIEADABh5Qo1.EZMAAFCFxgADABh4KpV.0qAlAAAKMJgADABhYKo1.NjJgAApQ0oEDcAABP4GxTABgzEi0.0AAAklALnjAAJrArCkNwIKYNzABg2mlz.BsOGACaABiXLp1.DWxYACaABh6Lp1.0ACaABhXMn0.Gwo4AaABh2LnV.aAAACiIGgAaABhaMn1.0agaABg5sn0.DRykN1NBIAT4Qwb6ABg3Glz.0PAAKBh4JpV.a4BQAKBh4wpV.0DwAKBh4LpV.BsZGAACuKugAAKBhZQo1.GgoAABhYJpV.BrgLAABhYwpV.RkYAAKzopoCQAriEDcAABN0B1MAAABgzEi1.BoAABKGAXPGAATEEAABMQQAAE/BIbqaCQAn4IAAQGQBAAATfATBuAZml0.BoAABKKAXPGAATMExQhSG4AAQGwBhBTBuAVGlz.DQjgUAYpoS.NAAVpoR.aAAA9fAEhAUASDkw.DSG5DchuwgLINwABzvACAXHmP",
  "BpDchuQ3EG7xAK4ucRPhj0nmO.0hfYNzBuwvcRPhiVBkN.aQvIXkJxBfPhhRAjs.bYFBFiQBUjBj3ro1.G3rAoIUABUjBjYvoV.1tswIUABUjBi5rpU.BsCG7G6hDgDAkZ5j3qqV.Bo2ENyoiwAEjBiUolU.BrbZiwAEjBh1ppT.GtsQ3GG8jBhVGly.DbAhuY3MKKA0AZ5jVpp1.BptgQ3MbqKA0AZ5i1FpU.DTYQ3KWUyEgewSxYbmAADBhVGlz.GthDcSsNzBg1olS.bAoEOwADKBjWKp1.aAQNyhSwADKBizFl1.DQBSwADKBiVppU.BwQ/AAKBi1ppV.GthDcAAAKIsN3FPAAKBiaGl1.GmwhuasN1PAAKBh5Gl0.0AgbvAAKBhUFlT.0AgbhgbqBg0Eky.NsENzG6hQwGhMh5j2Kp1.DQBQQAJkBiVppU.BQQ7AAkBi1ppV.BoBA3AAAFEVFLAAkBiTFl1.GthDdqAAAkwsN1LAAkBh5olU.GthDcAAAlQsN7AAkBhVolT.aAQN3ijA3kBg0Eky.DYhuDDdwSRsAABi3ml1.1sIbgAACRgsN3LBsAABiaIlV.1sIbgAACSgsN7BsAABh5IlU",
  "DbENxSymQkD2CTgmG6hWaA2EABj5ml1.DW2IbgAACUgsNxWaA2EABjZIlU.CkgSmpZTITgewUxcWaA2EABjVpp1.aqAS2aA2EABi1FpU.NAIG6llMhIHsEvBUspkJA9gkIIAAEngRgb6A2EABiUEkz.BoBA3MUIWIUYG42EABhzEiy.0A2EABh4Onx.aA2EABh3Enw.DQEABg2snP.GLPCCIgsABj4KpV.NAPCCIgsABjYOo0.NACCIgsABi4snT.DDBEGtABjaOo1.NADDBEGtABjXEo0.wBDDBF4sABj4uqV.BDDBPQsABj3Mo1.mwtFLKZCQB7BVFUIYYIgsABjaOo1.Bs0AAE6GcsAAE6EAAHmCBKYYIgsABi4snU.3lAYIgsABiZPoT.NAIgsABh4voS.GgAA+QQsABg2DnR.NmHWS4B4aBjZJp1.DWbCG4Yb2S4B4aBi1Gl0.ZtmwqyXANABi1FqV.Gm2IblTDeyXANABiVolU.NCXANABh3JpT.QNylggBwKBi0FlV.GApY4SEhUjBkXto1.BtwiMAAKzoQ3MN1LBAEhUjBj1Gl1.BtSymQkB7BMhAQN2rA3UsEASFaBjTEi1.hu1SwQB4aBi0olV.BsBDcpZTISAPYKsKllMhIA9grLDdSyQcNABi1Gl1",
  "IRGAAFZ0IblaVhupoANABh1olV.0AAACYgqWUyEgPYJiDoANABhZupU.aAxdABg3FpT.0NABg2DnS.GbYFGgDwaBiVFp1.DTYGgDwaBh3FpU.02ENzwaBhUolT.GAGWAQd4KBjYOpV.0AQNwwN9ADgKBh0Ek0.MBSwCFgIBi4OpV.GwFFHAaABiXJpV.GgEDdUAABNhDA3U0AaABh0Ek1.GmwhuAAAJ0JKw30AaABhZolU.02ENzlYb6ABg0FlT.GgaABg2LnS.BKQgbtSAADKBiTFl1.BJEMN9WAgAKBiYml1.DQAAEsSG4qw31oAAKBh4Gl1.aBSymQkD2CRCEDdoAAKBhUFlU.NsCSwDAFaBi3to1.DW2CwDAFaBiXroU.DbhQwAApIHvAAFaBiYLqV.GkImAAFEVQhuMN/AAFaBh1Gl0.EjBAAAFJGG+rCQAaBiYml1.NAAASUEhuAAAKIqWUyEgHsFKEw30oAAaBh4Gl1.GgUspkJA9gk4JDdqoAAaBhUolU.BsDPaAIAYBiYrqV.KWUyEgewSsFow39oCgABh4IlV.NAyG5SymQkA9gooKllMhIB7BTFhvoCgABhVGl0.CEVLKZCTD2CkqWUyEgHsFJAAAS8EhuUspkJAPYKOCpZTISAewUIWG+jAAABhVGl1.0hEwAAoiqUspkJA9gkECQ3MsisNzAAABg1olU.NAAA+8BAAAkMCpZTISB7BIYEAAAlkCAZMnT",
  "aAAB+ICUKbCiIWvlgBjWKnS.18AAfmAg2C2vlgBiYNnx.NfAAH6gIWvlgBiWknw.buCkNyG8g3kG9gBg2Hmv.CnjA9OAKBj0FlV.NthBuFLKZCQB7BWTDdTxgevAaBj1Gl1.BBuNVYbqeMD1oABjVolV.aAeMD1oABi5snU.aAMD1oABiWDnT.DQD1oABh4toS.DQD1oABh2koR.DRoABg3smw.OKWOAABiaQpV.aAKWOAABh4FpU.aAWOAABhYLoz.KGeAABh6Rp1.NAKGeAABh4FpU.DQGeAABhYPoz.BDhc1g5RgJ5/4RkyFzWDlGCllMJCXn//2TIRzWDlGAnn/hGTlxQwAABh3Mm1.0AMEwAABh4wpU.0AEwAABhZQoz.NQAAE5jLAABMhEZYAAJ8MZKWUyE4PYJ8IcZQE8/hGQUFQwAABhYFpU.aqygRQcowE8/hGQcEwAABg4Koz.0bBgAISCJgJ52jGawCAYvoS.0bBgAIWCJgJ52jGbQCAXpoR.1rmAAhoOiiDcQbhA3CBuATknw.bbAQ3Y3k9a1BvkBB5lVpp1.GsM3rWoN8gIBkZMm0.GghuLWoN8gIBj0mlz.BjEnrWoN4gkBk1pp1.BrBnrWoN4gkBkZMm0.G22BT1rUG+3gBk1Jo1",
  "DYaStz+eQWABkZMm1.GghuAAACbDqw3tz+eQWABj5ml0.0ENwpWG7+eQWABizFlz.NAeQWABh2Jmy.DSG4WABg3IlR.NsAIABLgBh3koV.GtsQ3BhvLgBhTFl0.BsM8AA0kBh2lqV.DbEN1LKZCQewRITWG/gADgBhVGl1.aGrgBg2Fm0.G2kSADABh0lqV.aYEDc2xgbyADABhTEi0.SpgAAUkM9gADABh2pqV.3KmAABREGjAADABhWlqV.DZTwAAKY6hSymQkA9gowjABg2Lm0.BY2MfxiQABkYtpV.DQC4GCQABiWsqV.TIGCQABiZNqV.0VBIGCQABh5tqV.DbM1IKDgABh3roV.NFUhoAABhXqoV.DXKpZTISAewU4RoAABg5Mm0.CU8AACkgAAFJAAACggqWUyEgHsFBBUspkJAPYKWCAAAUsEAaMm1.DZTwAAKIqhiqWUyEgHsFNB0UAWKm0.0AAZOoz.aAAXEoy.DRSymQkHsEWgWhRj3cAB94CAXsnR.a1+AAfiAkNyG8g3kG4oKAXHnw.k+HAAfmAxfDgAPzAXwYAD8wGCAAQkTBgBhqAKh/eABiXjoS.bAkLgK6T4ABkYjpV.GhDcBhuLgK6T4ABj4ml0.0AK6T4ABi3koT",
  "NEUAAgwjSQABhXroy.GBu4zwuQABi0Ek1.BoQ3AzwuQABiYIlU.CmGWCQABi5wqV.NAGGWCQABiZQqV.0KWUyEgHsFMdQAACRgmWCQABh3koU.aIoABBwQAAJUKllMhIHsEqEhHAACSg2CQABhZPoz.DRFAAISDykI4AAScGQABg3qoy.2VMxLg8/XjE0AQDgmgYAYBi4Lp1.BgAuCXIAABi5RqV.DQDgliDgABi4rpV.MAMOXaDgABjZxpV.SpQAAKzoByXaDgABi4Lp1.lSgAAVx3UhuGUYbuCaDgABiYGl1.BpUxEuDz9eMWQBIoABA4EQjgABLhCaDgABh5Po0.NKmIlwefrxi2AJBAAIJAgAAEhBaDgABhXroT.0qYiXB5+vGLoAkUAAgsCQjgABIwTgABg3loy.McuUuEAABjYrp1.MaDikuEAABi4qp1.DQCkuEAABiYLpU.pKllMhIB7BSQcUEEAABiaQpV.aFQUEEAABh4KpU.aIRwAAlQwipZTITh7BKhEI4AASqBEEAABhYPoz.Bo5VLKZCQPYJcIuFEAABg4voS.EpIoABDYGEcAAJCDCKllMhOHsEhBIRwAAkMDCOAAEsgZAwAABhZvo1.GgAASRIIABDoEAACRgqWUyEgewSMEAAAkUCAABLYFQwAABhZPoU.0AACWJFAAIfAwjgABJQYRUspkJw9gkoKEcAAJHAwjgABLoEwAABg3loz.BpKQQACAIC4okL8KAXqoS.DQAAgGAtcwAEAwFr8AA9mASG5DeQbyDcAAIBwCAYHnx.aKCtfgAHtQCQ3IbiDcQbiQKAWnnw.GtdgAHtwC3ApC8heILxBeARAjv.NEsYAY9gCAWjmO",
  "DGxsRgDgYBiaFp1.NY2MRgDgYBiSkp0.a2wkDcYG5gDgYBhzEiz.BtjEhkgIAYBi4FqV.BowxkgIAYBiXqoU.NgdGWAAYBi1qqV.NwoYAAURaNGWAAYBiVEqV.NhEwAApjqAAATYQg3GWAAYBh1olU.NbFLINwwb2AAYBhZInT.NbEg3DBuYBg1InS.22YKLLIAABiZKqV.GtsLLIAABh3LpU.BrZgAAEsRBuYbrIAABhUFlT.bbbOQbsYN1OTIAABiVInV.GtttmIN2YbuTIAABh3IlU.BpmTIAABhYLpT.GwEg3MG6gjQCgKBi1InV.BoUEGAAKBiUFlV.DbByDdTgIgBWRg3UEGCgABiYonV.DanBEAJ8MIjAACs6AAAJKCIN1TDdQRIAABh3IlV.2EWAAE2EAABNhAAAJiCU4IgBMQQRIAABhZrpU.GwiwAAnQ0oxRIAABg1qpT.GinCIASsFYphuAWGly.NAAYNnx.GgAWlnw.DQAWJmv.DbbbZtywQHECPgBkZyqV.Gttm2ywQHECPgBj5Op0.GtsAQHECPgBjXLpT.BrYEG4YN3ECPgBi1onS.DNlOEQAlIINwwbq0/wcQfgBkVInV.NZsAABJEEG4w30/wcQfgBj3IlU",
  "CVGzjB6klcRbP/xhXegBk2kYPUkriLZf+MK70AIAQbjBvoKBhVInV.KIinARACstSBuMDdRwADABhzEi1.BoGpwADABhZtpU.GgDABg2lpT.BoU4RACXDyjABg2Lmy.MA8AHiABh5tpV.abAQbmG/iABhZolU.4AGgYBh5tpV.NjRBuMN3AAEABhZolV.GgCDfVIAEABhWonU.DTYEG4w3EABg1olT.0coEABg3Mmy.22NtRgCDgYBiykqV.1sMkDcYG5gCDgYBiTEi0.cImAAFJY+kTgACkiuKADgYBi6Po1.BvYUMAAKIgOKADgYBiYOqV.DSETAACmOoINwwbqADgYBh1InU.pIYN/GEgAYBiYonV.NAAAS4QAABREQbhg39oAAYBh4InV.Gg1CDdoAAYBhVolU.GbMCDcw3dRBAAABiUFlV.SmwAAKzooEABJQRRBAAABh3LqV.1TgIgBWTRBAAABh5LqV.EpsAACs6FaBAASOBBBAAABhVqqV.0KcCIAUYQAAJJAsog3MNxAAABg2Gl0.aAAAJaCAABJYFThEAJaCAAHggIrVsowZ3gCAZMmz.0eK0KAAHhgIrVsowZ4gCAWKmy.Bo9AAPFAR4knKMZ5gCAYJnx.Bo9AAPHAR4knKMZ6gCAUlnw.GiDckFEG4g3CBuATkkv.2xmxiQ6lw5mtIHBmUkp1.a22CQ6lw5mtIHBl3joU",
  "GsAAAz9AFTFcFhABjSkkz.NCDcFcFhABiVonS.Ntm2xwZTFdYBABkZOqV.1tmwZTFdYBABj3FpU.BrYNtTFdYBABjVkkz.DbYAACcgtpTFMB4IBkXpoV.0BpTFMB4IBj1kk0.NtgAAJUIw3tpTFMBoDBkWGl1.CiLQAGA0ANtKYpgBABj6Ek1.aA1AAMB4AdKYpgBABjSkk0.BtKINwAAEjBAwbqYpgBABi5InT.DRBuUUDBupgBABh4InS.DSG4BABg2olR.BBupxEAIyBg3MEAMAYBiVInV.BTgIgBWWjDcwQBwABh2Gl1.aAQBwABhXjoU.GxDdgAAiQm2YbqKGgABh6IlV.a2IbsAAEWE2YbqKGgABh0FlU.BtiG4DLA8AaBiUolV.22GmWBIADBiSkk1.22Q3AABEQRUYbmWBYAIBiXIlV.G2w1UABgnACZYGgABh1Ek1.DZTwAAKMLKBYGgABhXuoU.Bs22bAAYKwAmKW4AABiSkk1.1OAiAFZBBupxEAIyCbYwbma4wAABiUFnV.eqlOBEAKYkNwAARsE2zDcxQwAABh3IlV.DSUpwIgBQhBQwAABhZPoU.CU8AACkgAAFJAAAKMIpwIgBRhAAABSQZAAABg6PoV.2U8AACiKtKCxZAAABg3qoU.0AAZNoz.aAAWkoy.DSnEQAicCOFCtWyjBg7ACAXsmx",
  "DRBukhXrY6MHjgJDdIN3ggB44DoABg2nnw.YAACEm2Vq2UYMH4ATWaEAABiWLm1.DQkhWrYdGEETbAAYQQA2aEAABhykk0.GgaEAABhYupT.TkQ3DBg3UcQEAABiZonV.YYUFwEAABiZDqV.BqoU4CIAVRBSQEAABh6Sp1.DQAAEyEKcEQAmQiQEAABhZxpU.1lAEAABg4qpT.DVFgYSHRef/xhPACOLAwkKi8//jCeAEEAABg4Poy.GHDBldgABBj5JqV.BoMGV6AABi4DpU.YSQrVsOjCEgm2AAwqgBcMG5aAABjSkk1.BKAACRCNAAACiLhgqaAABi6QpV.BqUAAEmEGpgqaAABiYKpU.BoAAEqFEgAIeCIkK1bDowh4IqaAABh3uoz.ChgykAABi4DpV.FOCIATRENwGG6hgn4AABi3IlV.JQAASMHQVUMEwAABiYKpV.0AACSggAAJkKJAAQOBKcEQAmQkSFath0YQOBMEwAABh5vo0.0AACTgsqJAAQSBESFath0YQSBEwAABhXqoz.NkVAgAILAoEK1bDowgsCAXjoS.MAAAg0CGcIHKMADBjWFm1.GgMIHKMADBiykk0.eIHKUAIBjVkk1.0AgbmGBuIHKUAIBizEi0.MAAAhUCSQrVsA6MKYkkK1bAOjCklatlGDDiAFwgcpwABi2Jm1.BoJIVq2HRhC4EqJQAGHMAIgcpwABiWkk0.QyBGzkgKMADBi2Fm1.CBuYYG7kgKUAIBizEi1.NyQFOHgBi2kk1.BJCtWw6MIfAtV1AAYewAuSApwABiVEk1",
  "NUWJhIdB5//GH0AKJAAQBATKRIVq2HRhAEBhHAACTgiGD4bFCwBkZPo0.DVFiYSHQef/xh/ACgQAEAwEQIVq2HRhAMBGD4bFCwBj3uoT.DVFiYSHQef/xiBACiQAEBQERIVq2HRhAUBhHAACVgj4bFCwBjXqoy.MAcUP3tFCwBkYup1.aAUP3tFCwBj4OpU.JThHwAApIlOEVO9EAKSChntFCwBjaRp1.DVQChntFCwBjYKpU.2EcAAJMIhFTtEAJMIhHAACRQJntFCwBi4Poz.DaUKcIgBKhBwvtFCwBiYvoS.lMI4AAS4USAAgmAoRU7RACXCRIVq2HRhBMBhHAACSQMgIPtFCwBj5vo1.DQAAJIgAASEFAgAIKgJThEAJCCQIVq2HRhBUBAAAksCoIPtFCwBj5PoU.BoAAEsYRwAAkYKJAAQXAUIqdogBIwUSFath0YQXAYRwAAk0CIPtFCwBjXloz.0lUVAgAIMgIgQrVsOjCDIC8KPtFCwBi3qoS.aQ3AACDYCkhXrY6MHoQCQ3IbpIVq2HRhBsBkG7wQA9CAdFCwBh4Hnx.GkN3QVJCvWx0YPRgEhuQ3EG7wQA9GAVCwBhUnnw.NIXpIVq2OjB6UAkLyF6UCiC+wBgxAjv.DbbbNqOGA+sKBHBk3spV.DWbMOGA+sKBHBkZwo0.azYGA+sKBHBj4Koz.DbMGljAfWLLHBk4No1.BpmFjAfWLLHBkZMn0.BtmFLGA+Nw4HBk3lpV.0UsYD6w4HBkZMn1.NAxoxJOyjHiC1EG4AACbCw3sYD6w4HBj5ml0.aBjRiSdlGPMEIN6VhuYD6w4HBjVGlz.GgD6w4HBi2Kny.BoD6w4HBi3NoR.BGXwY0Ykn2UZGRwQA45AFQRw9IKyRHBlUFnV.G2wAARRfBjRiSfZRkUSQb64IAcdgCYN1BHD1iyRHBk1InV.KcBEAKyaoI4esKBHBkTFl1.BjRiSdlGP8EAAP8EQb6w3UEcPa04HBkXGl1.GsaMSTsox4QIAAeECIN1WG6gjh6w4HBj1Gl1",
  "NHwY0Ykn2UZGhHwUxrhiSf7RkaEkBzBIKBi5sn0.aPgxoxJPsoyPCPgpjXDEk/2jI8JzBIKBiWDnz.0AAERBFOIgBEQRzBIKBiYtoS.DTFBzBIKBiWqoR.NGNGJJ2UY9YFIKBhWJmw.G22wKPAA2ABiZrqV.BrZsPAA2ABh3Lp0.aAIN2G42ABhXGlz.Bs2B44AWABh5uqV.DQA4AWABhXLp0.GgaiDcwb2ABg1InT.NGEAaABiXEp1.aAGEAaABh0FlU.bMDxfADlABi5tqV.Nm2gAABRF4oAaABh6Op1.NbNjUoAaABhXLp0.bAKeAARABiXMn1.bbAAACiJRQCw4kBizFl1.G4wGJJ2UY8cBMbDdSSwWBABi5Gl1.N7GAxJOyjHkgIAAAoQgg3VYbqKAWBABiYml1.aShQQABABh2Km1.D2sjKAxJOeyjKy9rJRgMSTnsoysmvBQAFZAAATcHTlDADm0AVDAAABhUFlV.DQOUAABOQRBu4IAc3gCYNzAAABg5onU.GgWKIN3BADnEATBuAVonT.GAckskADKBjYup1.NAkskADKBi4OpU.CU4R8AAKSJThFTvRACkigkADKBiaRp1.BpUCgkADKBiYKpU.NAkADKBh4Joz.Ga+gAITAmoYFA4DKBjWKn1.0pwEQArIAAQqBPayUYDEk/soyaKhg0ADKBi3sm1.NABg0ADKBiZwpU",
  "aAOAABg4FpT.Nsz2slGAxJP7KMnLAACGwJ7WSjAYkn9lGTYVaEgAYBiXsm1.0Mwg3Yb6EgAYBh1olU.GgjLAABPhRlAYknsoyHwMgAYBhYwpT.BqcEQAnYIwbqHOaAABiYonV.NCMsAAEzBRlAYknsoyAYCo8aAABh4KpV.DQzbNkowGJJ/ZRk6E8aAABhVqp0.BrlNeyUYDEk/soyfCe1kowGJJ/ZRk+ES6AABgzFlz.B7WSjAYkn9lGTl7WSjAYkn9lGTEF7WSVGDhiSf+0ZOQAAgSAntZKMBiSf2UZOQXJAAABhXsm1.1GWAACaIjJTsiAE0QxQAABhYwpU.NahTgiAE8RQAABg5Qoz.agAAJyjLAABMhIywAATcGMlOyIATIYywAAT8GMoDEk9lGQPAZAAABg4FpU.BqplJFCFSjAYknsoyCICAYKoz.DBQ2gBIkBi3qqV.aAJGgBIkBiaMn1.NAGgBIkBh5sn0.PayNIDEk72UZSQ2gUABSQ9DABgkBi1pqV.B7WRpAYkneyjKIjaBQAFEdPayUYDEk57KMrIgwAIgkBi3LqV.DZ6EG5yhgB1OALDfwjABgkBi2olV.CiDABgkBi3LqV.GqgaiDcqlmQ4JrBPYEwbiDABgkBiVonV.a9rIygMSTvZRlKF7WSjAYkneyjKUMYDEk7KMeNALXhQAFKGlAADxoBEG4AACZgsNzABgkBh3Gl0.e1kZQGJJ3soynC9rJRgMSTvZRlOGMBiSdlGPHgFrwoACnCAAAUkAAApwgAB48AqcCIAUkQbgAAJqCw3cAAkBhaGl1.GvayMoDEk72UZQQXtZKMBiSd7KMoIMYDEk7KMeRALXhQAFBBVEUAAPIgEQbgAAJuCw3cAAkBhVGl0.0KcEQAmGApFDBUgbjA3kBgzEiz.DQ2FAAQrAYwGJJ2UY8qAUBJOUYyXgBkBg4poS.DQ2FAAQtAUBJOUYyYgBkBg1poR.a19AAQvARBveCiDcQbhA3kBgzkkw.bbMQ3GN3ABSm5Y55kaOp1.BrbYQ3GN3ABSm5Y55kXMp0.1s5BuDBvY3LHBi1InT.22MHCgAU3LHBj5qqV",
  "DWzA4HgJkBiVqp0.aGog3GG/gJkBh1olT.2AMkkMkAkBjYjqV.DTMkkMkAkBi4Lo0.NjMoYDFGAkBjWsn1.bAAAKIj0yhgMkAkBi2Dn1.DWoBgMkAkBiZwpU.aAMkAkBh4PpT.EZ4AAJyBRZAkAkBi3Lp1.GhINynBEAJiCOCAHaoAmDdZAkAkBiZonU.IzwAATxAAAFJFOBEAKSKJAkAkBiaLp1.GkZ4AAJkJUJAkAkBh1qp0.DYywAATYWUU4IgBNwUgbnFkAkBhTFlz.NAkAkBhYpoS.GgkAkBhUkoR.BokBg2kkw.DbYw4wVBdBgKBkVFqV.1tskDcMFQWQZgKBkUFlU.BgClFBZDgKBj5JqV.0FQwVBZDgKBj2kk0.1mAVBZDgKBjZQoz.GsBZDgKBiYMoy.NsFJlGpZDCQ5LT7f+Sk4MCQZgKBjaKp1.BrbAMCQZgKBi1Fp0.NbCQNyQZgKBiUFlT.ECQKgKBi6Jp1.0AECQKgKBi0kp0.0CQKgKBiWkkz.FJ4AAS4ZTwAAlwzQAAlwwngABLhYFkIYDgKBjXLp0.MkDc8M4JDgKBjUFlV.DAAACiJrywJDgKBi6Op1.NGaiwJDgKBiXEp0",
  "aAABJwUg3MoijBuIpQAKBiVonT.1yKApQAKBh4roS.1gKBg3LoR.BtjDggSwSABi6KpV.GtsAgSwSABiVqpU.NZgSwSABh1Foz.NYINwAAIkLDewSABhYolS.NsBggQsSABi2qpV.Gm2AgQsSABiVqoU.bYAAAFJHCNASABiXLoV.awAAJEKoINwAAIiCYbiNASABh5IlU.awAAAkwtASABhXloz.G0oINwAAIqCYbyABg4IlS.BmZiG5jdQ7wceLB5j1Fp1.GtmY7wcWABiYwpU.GmxBuDDfwcWABh3IlT.2YxRykhgABi4JpV.1mxBuDDdykhgABiZolU.NZiDcGG6khgABh3olT.DYxBuDDfxZeBgABi3olV.0BZeBgABiXLp0.DbBBuDDfw1+BgABi3olV.BsAAAKIpoAAJkOvPeBgABiaOp1.DTZqmgAAmwveBgABh3Ep0.BtKSDcYowb+BgABhVonT.BoBgABg1poS.ZyDczggBw3ACYN1OaoAABiVonV.Bo2xBuAAAjMCYbuaoAABh4IlU.pBgAPGwBAKNBwABh1joV.KKHGgABiXLoV.UxNAAAJMJVRQoAABh1qoV.DRKJIAASoRQoAABhZppU",
  "NCSAAEuEnV6DgKBjYJpT.DRFWFF6DgKBiWkky.GgAAhOAggoYG7gKBhTEix.aEG4AAeUgCpBWG7gKBhXGlw.bZmFLJcCClABj3LoV.DWAslwIWABi5ppU.aAlwIWABiYppT.NAIWABhWkky.QngABKRo4AWABh5Op1.D0Ap4AWABh6Sp1.NBCWAAEsR4AWABhZupU.GghLAACRCWABg3DpT.DYRwAAkwsqQbgAAgYIwb2ABg1InS.DGBYaAABhaRp1.NYBYaAABhYsp0.BowaAABg3Loz.NSDcAAELBJSjUshhIclp2/8hYJVLMhyawQsEwb6AABg4onS.DM2baCGhgABiZOp1.BrM2bCGhgABh5upU.KSwAAJYhJ4BgABh1qo1.0VB4BgABhVpoU.hQwAApJ9jAAABh4pqV.aIUMAAKIljAAABhYJqV.DSETAACmOpRqWQwkOS07f+QSBDAAABg2kk0.aAABIQYRwAAkIKQbgAAgsCAABKQSjUshhIclp2/8gsCVSzIcmsEFgTBuAZInT.0xUg3AABBoGxSjUshhIclp2/8g0CVSzIcmsEGgTBuAYInS.DGw/Rgv8ADqBkaFpV.DWbDRgv8ADqBj4FpV.NNhBvOJRuWQwkKS0+3/ksRgv8ADqBjUolU.DWkG4U4RACRCMG4v8ADqBi4onT.DYZpR4ADqBi3Ep1.BoCDecijcshhIUlp9v/JUJR4ADqBiUolU",
  "1tINwpwiAEuEwbiAAaBhZInT.I0msbikMJCktP2/8nMKTWNxSGEhSWn7f+TkEG9JlG5ZDCQpLT7f+SEEooAAaBh0olV.BoAACaIAACbDCLAACbCkG4U4RACRgjBuoAAaBhZonU.brSpBuFOEQAkoIwb6Bg4InT.M5BuAACAYCwYN/BYhgABiZonV.BrbEG4AACUgmG4hYhgABiYolU.Gs5BuAACA4CDBvYhgABh1InT.Nm2xDcxvpI0ceLB5j1Fp1.GAAAmieiDcpyIAQLAQAAEvBMN9JGhgABiZolV.1qcEQAnicg3AABA0BKcIgBIIEYN5GhgABh1InU.BrJTEG5TkQAgeAgAAJDAmG+hgABhXIlT.GNiDcpyIAQRAQAAExBAAAkUCYbyEhgABh6IlV.axiDcpyIAQTAQAAEzBAAAkcCYbyEhgABh3IlU.G2zEG4AAAmoIw3cEEBgABiXIlV.NAAATITGEEBgABh5Lo0.pIAACbCAAAKYinAiAFMRwwBgABh6Lo1.GqgAAJ0IlAwBgABhVqo0.GuUBgABg1poT.BjAAATlJ8gAABh1koV.GhCbAACaJ8gAABhYpp0.pMImAAFJEJsAAJ4kgAABg6Jp1.BpUQmwAAmQkgAABg4Jp0.BsIsAAJsLKpwRACZwI4UAWkkz.NKcIgBLoEAAIUQD0KGBuATEiy.NAABCsBEG4AAfJgCpyIAQrAQAAQpgFhuAYGlx.Bq0FEG4AAfKgCqgVhuAVGlw.Btga065cKy0CEjBm3Np1.BrZkNz065cKy0CEjBmUolU.NYDBu65cKy0CEjBl4InT.MBnLLlwrLRYDBl5Jp1.NNuKwwkKe0//jA5ABZDcwAAE0TDczrlwrLRYDBl0FlU.BoGrrlwrLRYDBlSkkz",
  "1thIADBhYLoy.wMABgfgAmSV5YAIBjVkk1.DW24rDCQp7T/+MEEAFkNwYbyV5YAIBi0olU.aBDcV5YAIBiUmlz.DQCBuGBvYAIBhTEiy.BjObOmgABjZFp1.0DObOmgABi5Ek0.2wEDcUc1w4AKBjUFlV.DZmQ3GG6jmuJAJkBj1olV.NsAgbtUc1wYAkBjTFl1.NgEDfdQAAJKCMDdRzXGgABizEi1.0BmVzXGgABiZppU.NAbXGgABh0kpT.BoAABBIExbFAAYK4AOgABg1Eky.aGgABg3uoR.2xDcAAPwQBGG4gAMEjBiaGl1.bAABFEINxrggBzjACYN/KAAEjBiZonV.DTbCG4AAfigCYbqAAEjBh1Gl0.BrYAAIkIQbhwQA5zgBMG8jBhUFnT.G2yG4AAAnIw3UGoAADBiXIlV.BqQoAADBh6Jp1.BoAoAADBhVpp0.GgpwRACZCJTBgykkz.NtkNwcoYAc8QAsN/C8AAIBiXIlV.NFOAiAFZmAIAmiI8AAIBh6Fp1.0BDc8AAIBhUml0.GgCBuGBuIBgzEiz.2ENwAA/ZAEYbyLAByABiXGl1.EG7S1FMhwTWCdDI8ASABh0onV.BoA8ASABhVpp0.BoAABAsBJRFSABg3Ekz.JgCAJzMCAIGgMwBAE2FTphGAJzMAQBMwZkAMHsAHzwAABhUkp1",
  "TpgAAKyIajAR1oABkZpqV.DSqijAR1oABj6Jp1.aAAACZCAAEEwEAABMQVOCIATIQAAE5BAAYQIAKjAR1oABjZkk0.0GUAAIKgJi2KAAwgwATAR1oABi1Ekz.NAABFoEpxEAItAgR1oABiYvoS.NeFAR1oABiXqoR.1RWGEhz2n/8YRIAJxWGEhT2n/8YRIAJoABg2snw.NmAgxxhIABi4Oo1.NbBrGosTCQ6DTt/5BExxhIABiWLn0.BBu2GDdQZ6xIABi4InV.oiosTCQ6DT/+MJEAF6FjUWJhIdBp2/8hGAqDLBIABiaQo1.GjVRYmEh0Gn/8YSYALCxqLEwkOg07f+QlATLBIABh4Ko0.awbLBIABhZEkz.awZIABg1Eky.NtsQbgYN5DDCQBUjBj4InV.NbNgM0ABUjBi4Lo0.NsENwAABSTDexhgAEjBi4ml1.NDENyphgAEjBiUolU.2MJGaAADBiVpqV.DWwKmaAADBhykk0.2AQNwwN9GeAAIBiTEi1.DQYhuGeAAIBh0ml0.NkkKNS4mEh0GnNv/KYqLEwkOg0//jCpABSQo1LiYSHQac2/8pIWNRYmEh0Gnb/yHYDIwQAABh4Lo1.DWwAACHoCqSgAMKsAEwQAABhVEk0.DQAAIFAgAAScFJCjUuJhIdBp9v/JOCLGosTCQ6DTt/5AoEQAABg5Mnz.BoAAEDgZFFjUWJhIdBp2/8gcCAWKny.NhAAEEgRACAIAwCAXNoR.bYAAIyEG4GDcRQMKBUjBj6InV.GtgAAiiEG4GDcRQMKBUjBj4onU.DbBDcAAAUkw3talAxYEjBkaGl1.BthFAxYEjBj3lp1.NAIbtRFAxYEjBjUolU",
  "NBYEjBh2Dnz.BttgMGwCQEjBjXJqV.GtsQbg4IAdRwAmDczQCQEjBi6InV.GtsQbg4IAdSQAmDfQCQEjBiZonU.DbYAAIqCINwMG6ggABUjBi3onV.UREN2qOAAEjBiUolV.NAAAQBAWoAAAnQuAAEjBh5sn0.DQAAEAwEcsjBhWKnz.DS/AFADBi5pqV.G6WoAADBiZsn1.NAWoAADBh3pp0.2pxEAIjAshuAAAJkIw3UGoAADBiXIlV.FERqQoAADBh6Jp1.0agoAADBhVpp0.GgpwRACfC5TBgykkz.DbYQbjDBu4BwDaBiaInV.NbbCDcDBu4BwDaBiVInU.Bm2INwGDfRwAqAIBi1InV.DbYQbg4IAdZwAmDcyXAOAIBi1InV.D1tqkNwAAApicoYAdaQAsN9HAOAIBiXIlV.aCnAiAFCESnAOAIBh1kk0.wAAI3AgGDcQLQADaBi5InV.NjIwAAVkAAEcgQg3AYNxHgADaBiaInV.Dz08AAIBi6Fp1.NAD08AAIBiVpqV.BoKcBEAK4tQAGHeACI8AAIBh1kk1.BopRDc8AAIBhUml0.GgCBuGBuIBgzEiz.OaA0ZgKBjXpp1.CDdpaimQ4JrBPwXPABgKBiUonV.GgBA3PABgKBh0FlU.G2ZDcAAAKStxTIUE1gmQsN78ASABh6IlV",
  "DQa8ASABh1pp1.BoBA3agAAJnAjA38ASABhTEi0.aAAAQpgHlSFSABg3Ekz.GAUEJAKgKBjYNpV.IyMAAFZ0IbjDdSwAKgKBi3Gl1.lAACK4Ckp1EAIrgIUtoAABh4NpV.0BSwICgKBi4wpV.IyMAAFZ0EG7UYN1NACgKBiVInV.CLoCIN2nBADsmAEwbqCACAKBiVonV.1UIG5yhgB2VACoYAAKBh0FlV.LBcQowhjAIoIHAABh4Do1.YbqG2RgAkBjZIlV.BqnEQAjKAmQ3NXKGAHZsALDdQzhgAkBi1olV.aEUIyMAAFcVLBgAkBiYKpV.2MjAABUwSnARACsglU8AAkBh5Qo1.KcBEAK0IQN9pQAAEwwEYG6kgAABhTEi1.aAAACeggABDeAQAAE1gVOCIAT0EAABMUBAAYjoAMgAABg5kk0.BoeKAAEOIBaFHBQAGI+ACAVEkz.0AAEcQGEAAQMgEpxEAI4gJACAIcwCAYtoS.NzBYQABA2ARACAIdQCAWqoR.GnQKINyG5DfuBZBuAWHmw.BtsQbtmbDdyg+MXD0K0aBmTEl1.BrYg3Myg+MXD0K0aBl0olU.DQw+MXD0K0aBlXNoz.DTQ+MTj0K0aBmYvqV.DTDQ+MTj0K0aBl3Fo0.G2IN2DDfTQ+NTD0K0aBmYml1.MAABMhaAAAKItND45D0K0aBl6Oo1.BoYAACbCatD45D0K0aBlXLo0.DaUDINsACBgj45D0K0aBk4Mmz.axg5D0K0aBj2Fny.KDmtjXFIYSFJgf//yUpDmtjXFIYSFJgf//yUjmtjXFIYSFJgd//yUvHNbGuKQwkKTA///kpBhvoTQzeHFaBk1Gl0",
  "a2BkG2ABCQRFMAFaBi4Mmz.G3zkOK2NcUhhIUmB///yiIGBu5YTwAaBizEi1.NYg3YAAATRY1xVmEhSYH//HccAJhvYTwAaBiYml0.ZsYyDbAAh4Kg2EWQAaBj4Mm1.DWxBuwAAAmQmG42EWQAaBjZml0.DZsZywi6LAaBj1jqV.BRGMmAAChCAAAUIRBvoAAAToWNcVZhIUmB//x3PACYbuWEWQAaBjaGl1.BusZMAAFGFlEG4AAAT4WNcVZhIUmB//x3RACYb2EWQAaBi3ml0.GiDcCKEWQAaBiUolT.GyDcDiuCAHdUAJg3WQAaBh4onS.NkG4HBADuuAEwb6Bg0FnR.BtiDdgAAEZGG/gQ2AAIBi3olV.BoAQ2AAIBiXNpU.CkinAiAFJDWAAIBh6NpV.GhUDWAAIBh2qpU.BoBgb2AAIBhTEiz.0AIBg4Mmy.0QbgIBg0mlx.GflrUUHFABj2Fn1.DRjWtRQ0ABi4rpU.FEAACkjASwhQ0ABi1qqV.0qxjDewhQ0ABiYml0.0ZghQ0ABh4Mmz.MYyzwiRIABi3kp1.0xjwiRIABiYtpU.NMwiRIABh2Lnz.TIWMMDfTx6GAABizEi1.NGDx6GAABiXqp0.GCipEGAABi3qqV.ZiiyEGAABi3sp1.pPAAApiemKqeEGAABiaPp1.GkpgAAE6FgAAEzBeEGAABh5sn0",
  "BpuVlFOAABg5Mnz.Dbo8cVkS4rDCQpsD///JyARwABABh6Mn1.DW2BwABABhXMn0.bSDdjDBvdqAB4YBi0FnV.2GenKAB4YBiXqqV.DQYYbqAB4YBh1olU.GZJQADABh1pqV.DQAABPhEG6nAiAFESpQADABhWml0.DGOG5oAABiZsn1.BpjG5oAABh4tpU.FJMxJZoAABh2Ln1.NKsxZoAABhYrp0.EqYAAFJAOpAAABh3NqV.SpgAAURaGpAAABhWqqV.GyngAAUx1KcCIAUkHlkUZBtgAQ1AZAAABg4Mm0.Gh4oAZJoz.aAAVpoy.BpTiIARPAQIKeCgAGM+ACAYEkx.JQjYAEPQEWC4hRhA3gBRAQBGdsxgABiYDoy.bkWRJ+s4ABkWqp1.bGtuTxJ+s4ABj3Np1.BoDxJ+s4ABjWKn0.DNjyeJPxgABj6Mn1.aekg5qY0rpCXGB//ryiI9JBzY0shLjA/3V5RESeJPxgABjZNp1.DRTgRACmJqeJPxgABi2Jn0.GgJPxgABiYMmz.aY0rhLjA/V44NwATGuKswkKjA//44NwAUQEARMERZPxgABiYLoy.2Gzk8HPlJADBkXNp1.ZsAAEXBGgAMbUAGTwc+U0ABj1Ek1.aDwc+U0ABjWFn0.bPSQcysapcjCQ6MD///lJG3rwc+lIABj2kp1.BpsAAEdBGzwc+lIABjXkk0",
  "Y2wjmDgoABi5Np1.BRFoAABQhCOYaAABiaMn1.aGplOYaAABh2Jn0.GhcouKwwkKbA//8fKQAjINsACB8A6AABg4Mmz.GiikQEAROBaAABg4Ooy.DALADRoDBiSkk1.GAAARWBDQAGOSADYAaBABh1kk1.aAaBABhXMn0.GxDcwAAfMwAjDdQAGBABhzFl1.URNJAABABhaMn1.GjUBABg2Jn0.BGoFjJDABhaEk1.GjABg6Mn1.NADABg2Fn0.ENwAABSTbYbuMgA0ABiZml1.3pxcAAABh2Ln1.lNgAAVnQBcAAABhXNqV.aKcBEAKyJcAAABhZNqV.CU2AABWdKgcAAABg2qqV.NFOBEAKGDSmKMg2wAIPwCAYMm0.NAAASCBAAASqBU4RACQQJEBAERwEAACQoCAZQoz.NDCrhSICAIkgI4KAYKoy.0QbthQAEIoBIbkNywWQbwAgCC3ACAWnoR.JQjYAEI4BNioACMlguIUYQXIAUSAGPWADdgABhYDoy.OZElkJcYH3V5FEMiSyEuMDzq8iiG0iSyEuMD7q8iiNhElkJcYH3V5FFKJBJgdlOPqYASDSWQlxge6vISQDZ3KJNA1j4Ekz.NESVwlxgfq8cOoAJsVAARxIlxVmEhUYH//HDqACVs5gABh4Loy.BbimQoJrBNEbFQAESHQI5gABh4Ooy.DbGbQBxDfFaBj2Lm1.BrZIG7BxDfFaBjUFnU.B7WDkucXFIYSFJgf//8pL2sHNcouKQwkKTA///5SSQNwOAOIaFaBjUFnV.GhrwoACiKoYbuIaFaBi1Gl0.GBBuzcouKswkKTA//44gQATDdRwHUAaBi1Gl1",
  "DQAAJUIKjBv4HgFaBiZonU.KTKeAABSQAAJcIg3AAAApiMG/gFaBh6InV.aqAABIQRBuBKMG/gFaBh5InU.9rBzXKLikMJCkwO///KkIEG5g5rlFxSGEhSYH//8kYOkrAaBh3ml0.Pawc1yi4pDCQpMD///lJe1g5LnFxSGEhSYH///KSAABJQRBuB7WDmuUXFIYSFJgf//8oi4IAcRYAJg3UAaBhaInV.aBBuqYOa5RcUhhIUmB///JODrKLirMJCkwP/+OI0AEw3UAaBhWml0.GBv4AIAIBhzEi1.Ggg3AIAIBhUml0.E4AAJaCJqdIgBLQSSDLMS4wPwq8mEC4wBgABh4wp1.DTDEkGWYlxgfhV5MYEVgBgABh5Rp1.lNgAAVnQFgBgABhVpqV.BopwIgBShEtKAAZCYAJgABg4Ek0.NAAASKBJIOT2lYJcYH91eTSBAAAkcCpwiAEigQAACSwJgABg5Qoz.Bo4U2KgAIvApCjQpgABg4Koy.LIS4wPV4yGQARRqSSZLIQm0CJAEASkYJg2OAABjZwpV.0shLjA9XjIbABTkVwlxgfq8cUIAJJBye0rBLjA/urybwM5OKswkKjA//44oQAUowEASRAAAlECJg2OAABi4Lo0.0shLjA9XjIdABCSDi9pWCXKB/dXk4gSQBAEsQ2OAABh4FpT.UWRhIdGB//GQ+ACUatJHFkZCmT/cJzAlzkotDCQ6MD//x+FACSAIAkQygAAlUCYJgqaAABjZwpV.BqiyMJDowP/4yIQARJBye0rBLjA/urydQIAACaJKMBAEmEJgqaAABi4Oo0.DVFkYSHRgf/xkRgAiSDi9pWCXKB/dXk7gRIAgCVDKAACWQIqaAABh4KpT.wMC4wAABiZKqV.CnARACsmgxIwAABh4rp1.Ghp4wAABh4up1.DRUNAwAABhYqp1.NRlgAAmwkZYAAJiDGSnZEAJsISQZZCXGB+FXkwQEwAABg4wpU.NUoYqnBEAJ0ISQZYiXKB+FXkwwEwAABg5Qoz.JyAAAT4SSDk9pWCXGB/dXkxQEAABNQVOCIAT4SUYCAJWCAABIcBcMEwAABiZwo1.DQAAE0UZYAAJiCSQcXtKwS5QP7q8mOAxlgAAm4MZKdkQAmIKQBAEtBlAABIkBEwAABhYFpU.BuoxSSDk9pWCXGB/dXkyQGRSUYCAJeCAABIsBEwAABhYKoz.DWvUABE8BIbgAAieAthQAEBMASG5DcIWQbwAgCEFACAYnoS.Na9QAEUQEhuiCthQAEBUASG5DcQbwAgCEHACAUnoR.DWvoACAuAJC8XAUheQvhIBRBeARAjw",
  "a0YBTCAGR6AC6T8n780qnBH2jmP.aYbmKAKQnMG7C/8n780qnBGVBkO.aYbsIAZIIAP780qnBE1jmN.NYbsN5DAFYX2Df80qnBDyChs.NABR6QAJCdhuKtV5iyhjL.aQnPWAFYbsL9V5h0hkK.bMxYAAUYBh5un1.1tgQN0g3DAAUYBh1HmU.NmEG7CDdtkAAYBh6HmV.1swg3YQbtkAAYBhzkmU.NikAABSbckAAYBiVEqV.2wbSAAAoiYkAAYBh1qqV.G6gylBukAAYBhVnlU.a2sG4YBgyChz.G2xiG5DcagAiAChiaMp1.Gtkg3UwCgBNFpBuKAC4ABh5nmU.1sEG6mAUAJ4hBuC4ABhVHmT.DYBpYBIABh5vqV.aGxYBIABhXjp0.DQpgFACeOpIABg3Lnz.BhtgwOgAABh3Mn1.NExAAE0QOgAABhWLp0.BMQABPEAAApKmAKAFJGgAABg6Lp1.DRMQABMhVGgAABg1qp0.0Mrg3UwCgBNwXFODcAXClz.NAAYpoS.GgAVJoR.GgASkkw.bAHFBk8mqVFgIBmZyqV.0DFBk8mqVFgIBl5Kp0.BoBk8mqVFgIBlYjpT.E4AAE5Uk8mqVFgIBlaRp1",
  "0BOAABNFQGAABhYlp0.DdQGAABg1poz.GBDwCQBiYrqV.DQBDwCQBh2Lo0.NlBuAAAUkUG5IISAABh5nlV.0JBuVkG4ISAABhYnmU.abUNyhuSAABg2HlT.xQAABhaRp1.GgAxQAABhYkp0.0NVMAoATxEVQAABg5Loz.CcgposAABhyDpV.2bUNyhuKOLYAABiWHlV.J4vgGAAKzoppYAABh2DpV.apgBQArJRwQAABh3jpV.JsL4BgACs6VJVJAAABhVDpV.0AABOhAAABMwVMAoATMEAABPQZAAABg5ro0.BvKCi+KAVqoz.0sG4ASChy.NAAUilx.Nm1DcRei+huGBcIEALChj2HlV.0ALhAgAIBi2Lp0.pKmAKAFJFDhAgAIBi6Lp1.DQKjhAgAIBiVqp0.NDg3AAARYRAgAIBh4ilz.GbYFKSJQgAIBj5Dp1.0bUNyhuKSJQgAIBjVnlU.BrYayJQgAIBi4spT.KKWUYFYLUBk3Fn1.opZSiwLUBkXNn1.azKlFLKEALUBj4On1.BsEDdINxRSypAFCIBkVHmV.Gg31QblFLK8ACIBj1nlV",
  "4N1MAKAFZ0AAEdB1UEQOAABiYil1.NAAABPhKYBQAnwgAAE1BEQOAABh5xpU.aAijiuAABg4qpT.DbbBBuINxYAAVvihi3MqV.1s2CBuIXkL5BuVvihiVHmU.NmxQ3obmgABvihiVqqV.NA0G6pF6L1Bvvihh1nlU.OABBhaOoV.0AOABBhXDoU.B+AAABhVpqV.D6DAAFEQOgAAUBh2LqV.B9BgACmLVWgAAUBhVqqV.aAAAJqC+AwABQhJSmAKAFKGlUBgxil0.Bs2+gwABRhA4AAkCBh2LqV.GBkGgCwBiWLqV.BvaUkGgCwBh1qqV.BKbAAArOlg3AAAKEOrgACwBhSCh1.GgAACfgvgMAAUMExQAAhaA+Dc4N2WwBg2Cl0.CYQL4DAAFFBAAAKKCAAELwHhuAAAUlTAFACkgAAiCA8NwAAClCAaCl1.aAAAJjAvgMAAUcFxQAAhiA8N1QAARDAeG/KAVCl0.NAoUAZJoz.NAAVpoy.aCQUASkkx.NcgoAXtnQ.DQAWrnP.Bog34b0N7BuAUEmu.M2DwuGqeVpBNUBmXpqV.02YFw1Tyt6RNUBmXMn0.NqBAAFJCQuGqdR6RNUBmWLqV.GtlSG6QbguGqdR6RNUBl3HmU.1ts22qdR6RNUBk4wpT.GtmGqdR6RNUBk4Koy",
  "awCIAYBh1qoR.1Q3FBuYBg1nlQ.2bYwRTSwCQBi4qp1.BrZsxTSwCQBiZOn0.NGDSwCQBh2qoz.GgOwCQBhVloS.DQoNyQBg2HlR.BttmBhlhigABi4KqV.a22BlhigABiVqoU.02FhigABh5Moz.GmBigABhWLoy.DWQ3aQbigABg3HmR.2GAACMtTRTQ4ABi1loV.azcYAARRDRTQ4ABiZqo0.azcYAARxBTQ4ABh2Koz.NZDdINzQ4ABhXHmS.DAbNzQSRYABi4LqV.abBvQSRYABiVloU.a2ASRYABh3Mnz.BtMQABOQOCKAABh6Mp1.DW0xAAE0QOCKAABh3sp0.BrUhuAABHwZBuCKAABhXHmT.BoAAIuDyo3AABEIEAAILAlBuKAABg4nlS.GyKjcYUAAINAqG4AXnlR.GnDc8KARilw.G2FFLAmANUBj3Fn1.BrA1LAmANUBjZxpU.BrA7AmANUBi4kpT.BtseDfwbuM0WcBvihkVloV.NbZQ3BmizgNUBjVnlU.G2DDNAhANUBj3Fn1.G2HoAAAoiMM0GANUBjaLoV",
  "GtsNqEAAYBhVqoU.DQOlEAAYBhZDoz.BoGYBgyDoy.bBvJAABhaRp1.BrYPJAABhYrp0.1sPJAABhSDoz.BjDgQxwAA1i5rqV.a2GCGKAABh4qp0.6QAAFJYw4GKAABh3qqV.1Vsjcyg3GKAABhYnlU.oLA0ABh3Fn1.oNBYABh3Mn1.ZlBuKCwK4ABiXnlV.0oLBoABh3Nn1.BuolFBIAABhXKn1.GthSgAAJqDIAABg5jo0.BrYOLIAABg1Doz.0xu8U4NwAAhMCAYCly.0AABCoEASChx.GmNzhvcKAVClw.DQAWsnP.bbMsJEFKuFCtUBl4lp1.NbYJEFKuFCtUBlYspU.BtuU8AACkmywsFKuFCtUBlZRp1.BrbapssFKuFCtUBk5xpU.1tgsFKuFCtUBk5Moz.GtgFKuFCtUBkXMoy.NbCDdINyuFCtUBjVHmR.DYBgmaJsq4sNUBmZOp1.1sAmaJsq4sNUBl5Ko0.G2Aop5sq4sNUBlZRp1.GwAA9wSG4INygmaDsq4sNUBmTjmV",
  "BOmAAAqiq2aFDAIgAYBi5Ko1.BrbCUDAIgAYBiZxpU.DW2AIgAYBh4qpT.NbAIgAYBh1qoy.aKG5ilBuYBg1nlR.DYBBukG6ngEAcCBi1HmV.UN9KeCQACBiTjlV.bAAA84EhupgUAI4sINymAFACsqeAw4ABiYHmV.2PgGAAKzqmFAB6QKNwAARIVDcqp4LAABh2HlV.BoB4LAABhZxpU.GgLAABg4lpT.BoLAABg1loy.2wWAgACBh6RpV.DWwWAgACBh4vpU.aNiG4INwgACBhVHmT.ZtsJHCQCQBiVqp1.NqYUAH5Ao30AAEZBKDcAAAmjI4GAABh5nlV.Bo2AAH7AkN1MCgBGwQg3KYBQAni4GAABhVHmU.aNqYUAH9Ao3AABHQVDcSmAABg2HlT.DQGAABg1poy.DYAISAABhaRpV.aYAISAABhYvpU.BptTCgA8UBRuAABEoFQ3SAABgzjlT.GgSAABg2Loy.DYhupgUAIpAgg3UAAAiBh6HmV.BoYhupgUAIrAgg3UAAAiBh3nmU.wLeAAcCBiXsqV.NAEG6Qb+AAcCBh1HmU.5wAACBh1DqV.DQUN1SVwAACBhTjlU.Q3UwKAEagQQbqYAoAUlQAAGBhaHmV.0AhupgUAI3AhBupgCgBRFQAAGBhVHmU",
  "CmAoASMFTCgA9kBYoNywgCwUUBi3nlV.NGAAHtgJDdTAoAR2BYQblMAUAKEIgCwUUBiYHmU.JOC+CmDKAFJUwBQApIAAe6AkN1MCgBHoEIN1MAUAKYqYAoAUYXaAAUUBiVHmV.NFMBQAlIL4DAAFEVVMKAD3wFG4AAI/AqG5LS6AAUUBh2HlU.NAAACVgqYCgBKwQAAJDAgAASmBUUBhZLoz.0NFKFqFUUBhVqoy.DRw3UwKAERQEUFUUBhRilx.G2xig+AAcCBi5FqV.DW2xsUEAAcCBiaSp1.ob6UEDgACBiTjlV.BrbAEDgACBh5xpU.BrYDgACBhYupT.BtsxzzwAcCBi4lp1.BrbDzwAcCBiYrpU.KVtuU8AACkmOeAAcCBiYlp1.1ttU2eAAcCBh5xpU.CdMAAE2GiAACbDGmAACbC2AdGigACBi2LqV.bbRZwAACBh2EqV.aAAAnwthBvqkG5wAACBhVnmU.BrYIoCBg5Loz.GtgCBg2Loy.FCpCLQCQBj5RqV.NAKkPgCQBiyDpU.DTamFAB4cA0Nyg3AAASxkPgCQBiWHlT.JFSExgABBjyDpV.DTYQbpBuVITKAABi1nmU.GxTXnxkAABj1Dp1.2wBKKnxkAABj6Kp1.02wKqKnxkAABjYqp1.BpRUhkAABiyDpV.NMramFAB5UAo3AAAT4Sg3AAASUFUhkAABiZnlU.Gm1MKADy4BRuIqhuAAAk4MhkAABh4nlT",
  "NtG6huGeCSAABiWHlV.22gZ5YAABh6Lo1.DTbB5YAABhWLo0.aBLYAABg2DpT.zYcEI4AABiZpqV.aAEI4AABh5Jp0.MBuSk4AABiZlqV.ojpww4AABh6Sp1.GgGow4AABhZFp0.jRbBiUfDkZOhjNbBiUfDkZOhNhBukG4gAGBhVnmV.DQtgxKOHIyJICAABJoFRwAAGBhzklV.BvUyoAPXgEKGANCQBiXKn1.BQhfAMAAVnVMKAD2IBoblBuqAABKIFQQACQBh2HlV.1MKAD2YB0oNxRQCgABh4HlV.BSh18AwABWVMKAD2oBRuqobkoAAEqgVLAAABhYnlV.BoAAAE5B5QAAEwgbAAABg5jpU.DQWKMKAVDpT.DQAACK4DsKASChy.GjhucG7IKAWClx.Fn2AQkCBjaPp1.DQFn2AQkCBjXjp0.BoH2AQkCBi3Fnz.DbArln2AgkCBkaOoV.1sDln2AgkCBj3sp1.1sFn2AgkCBjXMoU.BoH2AgkCBi3Nnz.2UNz0U+QzwkCBkTjlV.GtgU+QzwkCBj3uoU.BrbJBu+QzwkCBjXnmT.NsDlnyGAkCBj3rp1.NbfAwABNEFnyGAkCBjXuoU.1vUHyGAkCBi4Onz",
  "BsobjjhASACBizjlV.DYAACaIAACYg6AAAJyCOOsAACBiZun1.a2AAAni+BgACZgj4GAAJ2COsAACBh3MoU.a2SqKaKCBg3Mnz.KTGpYmHw5GTlahiYcORkfQFTAKAE5U0ABoBhzkmV.DQI3WoYmHDkZH8BUwKAETgSg3AAATR0ABoBhZnlU.NiN25LUEgABiZnlV.BoEg3LUEgABh4HmU.FJfAYAApIhuBBuAAAUxUwCgBNhvwAABhaHmV.NFRDcCDclUwCgBOhvwAABhXnmU.DYxvje0nCAAChi5ro1.NG2Q3BBuSc4AABh1HmU.BTAFACmKmAKAFJNshuCDcdLwAABh1HmV.Gkqpto3KG5LwAABhWHlU.jRgAApIRDwAABh5yqV.BoI0YAAKIjDwAABhZxqV.bGTAABTHUKYAoAU4eXwAABgyDp0.2RupgUAI/AqG4b3gAABh2HlV.BowoACQBh5lqV.0AoACQBhWDp0.BsIbsAAApKQbqYBQAmMCJICgABh5nmV.NFMKADwMAVWUG5ICgABhYHlU.CkvgMAAUlTCgA8FAFG4AABTFTAoARJAVDdTAFACgwIAACZwPgAABg6HlV.GiqmFAB4OAKNyVTAoARLAVDdTAFAChQIAACaQPgAABg3nlU.DG+Nw6mwAHAtJj5ro1.aB6ZAAABh5jqV.1JAAABh5xqV.NAFZJAAABhZyqV.BoMqmAKAFGGRZAAABg4jp0.IyYAAKSAAAUkAAAClCpgCgBShAAAKWCAaDp1.DYyYAAKIqhy6KAVDp0.DQpgFACeQIAAIswDkKASChz",
  "GjG4AAIugKmBQAi6AjIlZQw6PAFwbgAAi1AKnHRoIBjYily.Boxu+CjIlZQw6RAHhu3AqnHRoIBjVClx.GgAB46AJTCgA8dAEHRoIBiXtnQ.DR8BRoIBhWqnP.bGYSKPziQABjXtnV.aCRRjiQABi4upV.aGyG4INxRjiQABiVHmU.DQ2jcobhjiQABh2HlT.0DiQABhYLoy.BRyTyQABi2Lo1.kiNKOSCQABiVqo1.BoJQAASxOSCQABh5wpU.GglAABIhSCQABhYEpT.BrKCQABgyDoS.DZDcIXkL5BuUUY4YAChjYHmV.aNo3CL0XqDcUY4YAChi5nlU.Bo0bhF6L6G4Y4YAChiXHlT.DAcEsHDiQBjYOp1.22jdzwYABWShuOCWFteABjXnlV.No3FBubJ5WEgABjaHlV.02jcUNxx5WEgABi5HlV.DRzwYABXHUhuJUg3OCWEgABiYHmV.0AAAnQtiERkSvChiRgiWEgABh5Lo0.NcoWEgABhWDoT.BrYhEZErwoYk4MgABg4Loy.BCIyJXhQxKQAAJS2Q3BBuOUEEAABiVHmV.NIRUNhErx4YkipgKAEkW0blDcUEEAABh2HlU.BoQiMiV4UMSxhFQ2ESvHhiWMIjIleFDEtBEEAABhYLoz.0EqmAoASIfFEAABg4joS.EpEIjIleFDEmGEVDYRK8eGJMMIjIleFDEggZAwAABhZro1.DQAAEkQAABKhUwFACVCAABIYFQwAABhZDoU.BoAACWJCIyJXhQxLhhFQ2ESvHhiXDCIyJXhQxIoEwAABg2roz",
  "0lAinCz47UAIBjVDoS.acNw7UAIBiUilx.NGG4IBgyChw.DZDcELyF4g3HDLM0QAChj5nmV.aMEyszXAABjXLpU.0ZDcCDcszXAABiXHmT.Db4b8NzxY+aAMChj1qpV.No30UG54sfHAABi5HlV.GhshuCDcsfHAABiVHmU.FMAUAKSpgFACZCbIbgg3LFiHAABiVHmV.GlQAAE2E2jcobliHAABh2HlU.0KYBQAnQ0tiHAABh4Doz.0xuAABBQXAABg4Cly.GxOiCgAYBi2jqV.BobYbmiCgAYBiSCh0.2+G/DcdYiBgAChjVqp1.TpgAAKzoxuAAAURHaISAABiYCl1.aNo3alBuaISAABh5nlU.GjaNyhuSAABg1nlT.NByyAABg4Moy.DYWAADDCBiWsqV.BoNiDdINzDCBh1HmU.GxYAADCBh1DqV.GgobqjCBhTjlU.BsLAACtUBiWsqV.0NiDdINytUBh1HmU.G2JABwNUBiWDqV.DQIbtINxwNUBh3nmU.pLnhgAFJIbgAAFMQg3NUBhaHmV.GgqQ3JQg3NUBhXHmU.BG7AAAKSUG5IACgUBh3HlV.NAhupgCgBRFhBuUwBQAoIKgUBhXnmU",
  "c9TA1ACkqYAoAUkhupgCgBTEINymAKAFDBcYNgYAYBjVHmV.NBzwwACiKqNyVQ3KKYNgYAYBi2HlU.BsLGDIQIAUBj4jpV.DQbIbhBuGDIQIAUBjVHmU.lTAAApJsSYNgIAUBjWDqV.bKeAABRFUMNxKYNgIAUBiyCh0.NjBBuINyRg2DhQrTbqhmWsnV.BzwYABWdEG5IN5GDYaArTCBk1HmV.pgKAElgRQ31IwbAwDTCBkTjlV.SgAAlsCBIwZCDANUBkYjpV.lNgAAVnQAAJdAjDdTACgBVEAAAoYKsjBsDANUBjyCh1.NGN1MAUAKUNKAAEEwFRTBsDANUBjYCl0.NAAAEpgSmAoASmBAAASBARsDANUBi5Qoz.GioUDBTANUBh4Koy.NtthywByiQBi3pqV.BrbCwByiQBiWqn0.GGBxQBqiQBi3Mp1.MAAAURaOGACiQBiaNn1.BobUGACiQBh2ln0.aGCiQBhWsnT.bbbnjAAJy2xy9AByQBi3Nn1.NtsAABNFt6OWoACQBiXtnV.DTYWoACQBh5Mp0.pMZMAAFJNumMAAmQgoACQBhaMp1.NVNumMAAmwgoACQBhYsp0.Boc8YABOhpRBukG6QBg1HmT.bYQ3YQbtqAGWABh6HmV.BrbCG7CDdqAGWABhzjmU.aAGWABhXNnz.G25iAAJy2HHAPWABiXKp1.E0dA44AWABh6Nn1.BoAAATxA4AWABhWsn0",
  "NBKDgYBhWqnT.DAAAJyDii4AAYBi5tnV.NA54wACaIO4AAYBh3Nn0.bqBgAFJBw4AAYBh5uqV.NDnhgAFEVQ4AAYBhVqp0.MM54wACbCGji4AAYBi5tn1.BodMYABOhVDi4AAYBiXqp0.FJc8MAApLpjAAJ8IAABTEC4AAYBh6Kp1.BoVdMYABMQSUC4AAYBh3Kp0.Boc8YABMwTFobhClBuYBg1nlT.MhupgFACcgg3LB7XAABiXHmV.CmAFACs7YNHAABh4Do1.GgNHAABhYJpU.eaHAABh5EqV.ZmKoaHAABiZPqV.NArYaHAABh5OqV.aAAAAUIZAHAABhaQpV.aAZXAABg4wpU.IUi4AAUkwOGAABh4sqV.DUZMAAFEbAGAABhYKpV.NAGAABg4Jo0.GyG6QbljdSAABiYnmV.02jcoNzdSAABh5HlU.DbLeWSAABiZEqV.BsSEWSAABiZFqV.Bs1VYWSAABh5KqV.aAlWSAABhYwpU.UkAAABRQXASAABhYMo1.0qEZMAAFBBSAABg4KpU.RkwAAUlGSmMKAFJjJgAAoYMZMAAFJB8AAABg4wpV.aCpTAFACiKi2KAZQo0.GgAAEpQE4bqYBQAm0C0KARilz",
  "Nsobt+fQAlgCBjTjlV.abNpBufQAlgCBi1nmU.FHkDAJiQBj4Jo1.2B61H0ACYcCBj5Qo1.G2ob6UfQANgCBjTjlV.UIdBR/AFgCBi2rnV.aGUB/AFgCBiZtn0.bYb19ACaABiyDqV.0DX8AaABiZtn1.02YbtX8AaABhyCh0.0AaABg3Nnz.GwwGNADwCBiXNn1.GwwAAE0TQxoAACBh3tnV.Ght0xgAE8RoAACBhWLp0.GG54wACZCDQwAACBh5tn1.NDpjAAJsLAwAACBhXrp0.KS54YABSXTGAAToQAACmICAAACBhaLp1.0KumMAAnwkoCBg3Lp0.LB7XAABiZDqV.bYNHAABh4Do1.GgNHAABhYJpU.G0bqG4AAAoQiJaHAABiWHlV.NvRYaHAABh1qp1.GgAAAFMZAHAABhaQpV.aAJXAABg4wpU.QpFwAApIDwGAABhYJo1.aeKAABh4wpV.BoAABTHRQAABhZQo1.RkwAAUIbGAAABhYKpV.DSoCUAAAowmAAABg4Ko1.GxkwAAUoaUYbgAAJ/A2KASCh0.GgAAEkoBc8YABNYFYXhucG4IKAWClz",
  "2HFkIICaABj3Lp1.BrY0kIICaABjaLp1.BoAkIICaABi3Nn0.DYUeQhgaABjWrnV.NAAABREDSQhgaABi6Nn1.GjUCQhgaABiZtn0.NGN+VTAKAE+E4NwhgaABh3Clz.BSWmEAABi4JpV.NUkJJQACBjYwpV.UkJZgACBjYLpV.2MjAABXFVSQngACBi5Qo1.CVSQknAABi4wpV.jIwAAVnRhupgBQAqiAAAm2AqqSEEAABiSCh1.aAAASggFzxgAE+EAABPhxuAAAnoKmAUAJ6CAAEBcAXBuAAAm6AyEEAABh5il0.0AAAlDALnjAAJiCIuN/FAACAyAPDd8FEEAABhVClz.BoRQKEAABg4poS.NAAVpoR.aAAB66AIfAUASkkw.DSG+N0br4CgADnmAFhuAXImv.BpDfG6N3qAVhuAUomu.aQvxei9heATBkN.G6DdE9C+huAVAjs.DbAoIl4ZMOpCHalGfhpXro1.besCgiXrMOpCHalGfho4voV.DW2zAiXrMOpCHalGfhoZrpU.bAQbiDcoRL1mGwyEMRRnKhpXqqV.0bBBuVES9Zh1IQxFGfhn0nlU.NbbMS9Zh1IQxFGfhnVppT.NbbG7hu9Zh1IQxFGfhm1Cly.2wxvjcMKO9Zh1IQ3BnKhoVpp1.Gm2BDchuKO9Zh1IQ3BnKhn1DpU.DTZjdw3UsYknA6Mli71mHUhDcGfhm1Clz",
  "NbCG4lEG/hg1nlS.BsAoEPwADCBjZMqV.a2cNyhTwADCBixil1.DQBTwADCBiVppU.DghmAACBi1ppV.NbMbjg3AAAKIuKGAACBiaCl1.DTZjc4b6qGAACBh5Cl0.Gtgg3GAACBhTjlT.0KG7QbiBgzkky.DYCDcQbihQwGhvihj3qp1.DQBQQANUBiVppU.BQQ/AAUBi1ppV.BrZw3AAAFEVFPAAUBiRil1.a2EN2qQbgAASYVPAAUBh5nlU.a2ENwQbgAASofAAUBhVnlT.aFDdoN/FUBgzkky.NiG4EG5Q5UkAABi3nlV.1sxuKWMSTgdGSMFwbpJUkAABiaCl1.NbMbiljEk4HRklB4bpUkAABh5il0.BtsbiljEk4HRknB4blC8kAABiZil1.a2xDcCDcAACUgi8kAABh5HlU.BSWwlNSxiSfA6MpjI8kAABh1DpV.1UAl8kAABhVpp0.aFDdSxiScDoyXgqWMSTgdGSEHQbgAASeBkAABgzkkz.aDDcxQhYhbBuASChy.NAAYOnx.GgAXDnw.GgAWsnP.DFnhBHQIpEABlYKpV.GgHhBHQIpEABk4Oo0.GgBBHQIpEABkYsnT.Bhg6BFPiABk6Oo1",
  "BoAw/CIJCABj3Do0.bAIYfhVYsABkXMqV.IYfhPQsABkXMo1.E2FopYxJOAOjKolRDD8IgsABj6Oo1.NmgAAnQzlgAAnQgAA8wQSjD8IgsABjYsnU.G8oD8IgsABi5PoT.NAIgsABh4voS.GgAA+QQsABg2FnR.DZhygwAwaBi5Jp1.NZsxucNygwAwaBiVCl0.GbZsKUGACABiVDqV.Gm2IblRBuUGACABh1nlU.BoGACABhXJpT.BsAg3KSADwCBiTjlV.YChgFDQrXhj3to1.NuERgABWdOG5wbqSADQrXhjVCl1.G1LGJJwHRkyEMN22DdSQAaFaBiyCh1.IN2qSAAwaBiUnlV.GwY3KWMSTgDoyrDw3UsYknAHRlZUUAYCABiVCl1.BCIwAArOhDcqIN6VSQACABh1nlV.BoAAAExBUsYknAdGTEGQACABhZupU.0BiiABg3DpT.BoCABg2FnS.GbYFGgDwaBiVDp1.DTYGgDwaBh3DpU.DTYINzwaBhUnlT.BtqG7QbqNAFgCBiTkk1.BpgNAFgCBh4OpU.MBSwCFgIBi4OpV.GwFFHAaABiXJpV.GhQ3VAAATYdBuU0AaABhzkk1.abCG4AAAnQyDcl0AaABhZnlU",
  "DTYQ3OUQb6ABgzjlT.GgaABg2LnS.lPDdYAADCBhxil1.kiODdICgACBh4il1.GgAAJY43OG6vgAACBhYCl1.BoFLGJJwOjJEIg3CBgzjlU.BtgKADAFaBiXto1.NbYDAFaBh3roU.bcKGAAFJA8AAFaBh4LqV.aQiYAAURVOG5wblaBhVCl0.CRggAACknBukCQAaBh4il1.aAAAkoONwAABRFSxiScA6MpQ8NxgAAaBhYCl1.GgUsYknA6Mk4Ig3a6Bg0nlU.NgZoAIAYBh4rqV.FLGJJwOjJWC1IN2gCgABhYHlV.NA8blLGJJwDoyig8N1LGJJwDoymKgABg1Cl0.EIqWMSTmHRlJUsYknAOjKSAAAl4ONyljEk4B0ZRweG6ljEk4B0ZQhEAAABg1Cl1.aQiYAAURVKWMSTgdGSCBIbmUQbyKAVnlU.NAAA+8BAAAkMCpYxJOB0ZIYEAABLIEAZMnT.BoAAH4gJQrYUAWKnS.DXwAB+YCGwUAYNnx.18AAfqAgAWknw.G7guNyG9DdhuAWImv.DbYSB+HRuPpYCBlzjlV.NtuG4UsYknAHRlZ4bpA/Do3H08aBl1Cl1.QbjRBurIH4dG4+mgBlVnlV.aAH4dG4+mgBk5NoU.NAH4dG4+mgBk4snT.0AdG4+mgBj2joS.DQG4+mgBi2DnR.DQ+mgBh3smw.6PQiEvorgBl6Np1",
  "GgNCCBjDgBjWDnU.DQCCBjDgBi2Fmz.YCCBnDABjZsnV.NAPCCBnDABjWLm0.aACCBnDABi2DnT.CHCAAAnKljEk4DoycgAAEyE4oIIGsABjXMm1.Nc1hYygZD/4sE2EOawsZQMh/8WCaLmsLGUFLGYSHpP//smiLGUDIf4sEBBKCCBpEABjYwpU.Nc1hZRgZD/4sE6EOawsowMh/8WCeLmsLKMFLGYSHpP//sniLKMDIf4sEDBCCBpEABi5Qoz.OawsowMh5/FgriGuYACCggAAJy1wYACZC1yljEk4boyZCa4MABPh0IIGsABi2DnU.aAAAg4KrKEUIIGsABiWKmz.0bBgAISCJgZD3YGawCIGsABh4voS.NGwYACFgiYGQ92Bm0AmsABhXpoR.Na5gAIaDovDcQb6DewbmsABhUEnw.G2wcN+G6TzkgkLChj1pp1.BoMeckEgIBi5Mm0.aOG4ckEgIBiUilz.G2wcN+G6TzkgUHihj1pp1.BoGeckCgUBi5Mm0.bbYFPOSC3gBjVJo1.Bop5yQWABi5Mm1.NGNwAAATYXBvr5yQWABiZil0.GjG4UvDdyQWABhxilz.0CQWABhWJmy.NEG4WABg3HlR.DbASMcsBpgBjXkoV.1tsbhw3McsBpgBixil0.2GaMckA0UBjWjqV.bbG6ljEk4OjIkJw33RjkgBgBi1Cl1.aGpjkgBgBiWDm0.zMNzawbyMf0gDABjSCh1.DWcN2bMf0gDABi2il0.G5UwAAKSGdRjkgDABjWpqV",
  "BuVMAACiINakB0WDABjWjqV.NlPAAApjqFLGJJwDoyjCkB0WDABi2Lm0.sfD6UT4ABkYtpV.GgG1mhMT4ABkWsqV.nVmhMT4ABkZNqV.BoqDVmhMT4ABj5tqV.G2Y3VmhUd4ABj3roV.aKtWaHR4ABjXqoV.1yqWMSTgHRlOEWaHR4ABi5Mm0.Ep4AAFJAAAKSAAAFBBUsYknAOjKCCpYxJOAdGUsEAAAUsGQHR4ABiaMm1.GyngAAURVDFUsYknAOjKaC0WQHR4ABiWKm0.aAHR4ABh5Ooz.NAHR4ABh3Doy.DRSxiScHRkWgWhTHu4AD7wF4ABg3snR.a1+AAfiA43Ib0NxQVhv4ABg3Inw.DQbnGAuQABiTkk1.NCG4GAuQABh4HlU.BoigAEMQuQABhZPoz.DRFAAIEIuQABhXjoy.Cj48AB/YDN8eAA/sBk+PAAf2AwfHgAP7AXxYAD+wGKAAQYRMWAGHoAyL8eABiXlo1.BFAAIUIUUGzSQABjXro1.IoABDhAoJgyCQABjZvo1.J0wAAFZ0RQACAgqtSigyCQABi3qo1.DQCgyCQABiZwpU.BoAyCQABh4EpT.aFLGJJwOjJcPKTBgBiSAKQABg3koS.CT4cAB4kAxfDgAPEgGCAAQkE2wABg3loS.DY0zMh8F+8MTQBAOeAYAYBiYLp1.GAC5pIAABiZRqV.NAOaCDgABiYrpV.BgBhyoDgABi5xpV.CVKAABWdAOSoDgABiYLp1",
  "lSgAAVx3XG4ZTg3OCaDgABiYCl1.GjTEyHwX7wxZAEigAEDgRCOAAEhBCaDgABh5Po0.NGmJkPgv3hi2AJBAAIJAgAACRg6DgABhXroT.0aYmQ+C/eGLoAkUAAgsCIRwAAkoLgABg3joy.McuUuEAABjYrp1.MaDikuEAABi4qp1.DQCkuEAABiYLpU.pKljEk4B0ZSQcUEEAABiaQpV.aFQUEEAABh4KpU.GiEcAAJUMIqWMST4dGSoUI4AAS8EEEAABhYPoz.Bo5VLGJJwOjJcIIUEAABg4voS.EpIoABDYGEcAAJCDCKljEk+HRkhBQjgABIYGEcAAJFApAwAABhZvo1.GgAASRIIABDoEAACRgqWMSTgdGSMEAABIoEAACRwJQwAABhZPoU.0AACWJFAAIfAwjgABJQYRUsYknw6MkoKEcAAJHAwjgABJIEwAABg3joz.BpKQQACAIC4pIVYUAXqoS.DQAAgGAtcwAEAwFr8AA9mAcbkN6G4AAQDgFhuAYInx.aKCtfgAHtQDjchvQ3EgVhuAWonw.GtdgAHtwC3AuLyF9C9heATBkP.NEsYAY9gCAWlmO.Btsb0QJMaqM6QXBmaDp1.NNtj0QJMaqM6QXBmSDp0.1tiwb2DcQJMaqM6QXBlyChz.2xt2DewbyGSDpNKjOkEShnSCh1.aMob0NzGSDpNKjOkEShm3qoU.GwOjBAk0qM6QXBm1qqV.G4UMAAKItGjBAk0qM6QXBmVEqV.GwiYAAUx1AAAJsJQbjBAk0qM6QXBl1nlU.GtilkG8g3BAk0qM6QXBlZHnT.GtgQbiDck0qM6QXBk1HnS.bbMFFlsEmlRhAXBmZKqV.DW2FlsEmlRhAXBl3LpU.NbMAAAljQ3oblsEmlRhAXBlTjlT",
  "G22zEG4g3NTk2B1HgBj1HnV.a222dDehubk2B1HgBjXHlU.aZk2B1HgBi4LpT.BsBIN5BuoIsDytoCBkVHnV.aFBFgdRoCBjzjlV.2wYg3EG5TgIgBWVBBg51HgBj4nnV.NqcEQAnwwiMAAKzoAAAkoNDehuVUEWB1HgBjXHlV.NhFgABNhAAATYQAACYglOCIATEEEWB1HgBi5rpU.BsIsAAJ0NKMUWB1HgBiVqpT.0U4RACVgrFcG51HgBh2Cly.aB1HgBh4Nnx.NB1HgBh2jnw.NHgBg2Jmv.G2222zllgARABi5yqV.NbbNsdlgARABiZOp0.NbYFgARABh3LpT.a2BBuINwRABhVnnS.ZspwiAEpBBuINxWhlADABi1HnV.azYAACSJQ3obmhlADABiXHlU.NgBBuINymkgAQCBi1HnV.FERTgIgBWW2DewbqaSADABiSCh1.NAa6SADABh5tpU.NASADABhWjpT.BoU4RACXDyjABg2Lmy.DADCwBtABiZtpV.DTYUN6G6wBtABh5nlU.LCwGgYBiZtpV.bG0N6G5YWAEABh5nlV.0CQbtdWAEABh2nnU.abFDehuWAEABhVnlT.0coEABg3Mmy.BtjZiM8CDgYBjSDqV",
  "NbBYN7BuZoRyTgYBjyCh0.HCJgABSWPpE4AApIrhmpCTgYBkaPo1.b2FDAACiIDhmpCTgYBj4OqV.0hEwAApjqSDeQbhmpCTgYBjVHnU.UmQbnjNC4CAYBj4nnV.GgAAJcIAAAoiINxBueM1ICAYBjYHnV.DQalBuM1ICAYBi1nlU.ZsxQ3obnUQzUgoABjzjlV.EpsAACs6KBAASUEUQzUgoABjXLqV.NU4CIAVk0QzUgoABjZLqV.BKbAAArOhWgQAEjgQQzUgoABi1qqV.0KcCIAUYQAAJJAsrg3cG4zUgoABiWCl0.0AAAS0EAACSwKnCIAS0EAAPBARtYuhhneALUgoABh5Mmz.DR4rQoAAeGAjaxdDDPEAUgoABhWKmy.Bo9AAPFAR5kJNgZ5gCoABg4Jnx.Bo9AAPHAR5kJNgZ6gCoABg0lnw.aINyQVwb0N7BuAUEkv.BttttjEpHEqs4JBk0kp1.1tsEpHEqs4JBkXloU.azMYADP0AZHEqs4JBjyDkz.NCDcHEqs4JBjVnnS.22bY3EpHekQ4JBk5OqV.DW2bEpHekQ4JBkXDpU.GsM25HekQ4JBj1kkz.bbAAATkFjJHEiPHJBk3poV.GgDJHEiPHJBkVkk0.G2wAAEqE4N1jJHEiHBPhk2Cl1.URAAMBoAdsZI4kQ4JBkaEk1.DQGoABgPACZI4kQ4JBjyDk0.BtKQ3AAASMEkG5I4kQ4JBjZHnT.0huUUEG44kQ4JBi4HnS.NobgkQ4JBiWnlR",
  "CG6nEQAjIINwQAcAYBh1HnV.U4CIAVlpwbhACwABhWCl1.aCwABg3loU.BsjdgAAiQm6G5qGgABhaHlV.GtkbsAAEWE3Q3KGgABhTjlU.BtqG7HgHgDXhiUnlV.2w98A0AHhhyDk1.BtmG5rBv4BYAIBhyCh1.bbDQAGCcAKvgGgABhVEk1.NlPAAAowsoGgABg3uoU.bNttsABgrADIW4AABhyDk1.BqcBEAKyEN1OIgBGQTbEG4Q4wAABhzjnV.eqlOBEAKYo3AABGwTdDc5AwAABhXHlV.DSUpwIgBQhAwAABg5PoU.SngAAUkAAApIAABRhFOBEAKMIAAApIIAaPoV.GyngAAURVpRYoAXqoU.0AAZNoz.aAAWjoy.DSnEQAicCOFDaxdDDB2AEAXsmx.DSG6SDexboYeOAo3PBADxwFhuAWonw.bdhk0J+boABk2sqV.GgAAIImxtYuhhhBACxk0J+boABkWLm0.NA0J+boABjYupT.JyIbhpBuKCogJ+boABk5nnV.DDCkgJ+boABj5DqV.1UKcBEAKogoLgJ+boABkaSp1.BoAACZCFOCIATIQLgJ+boABj5xpU.BrKAJ+boABi4qpT.GqHAwkPi4//jCeAEcOBhIfFR//GE8AIJ+boABi4Poy.BiwFWiPm2ABBlZJqV.GgVaI+boABkYFpU.YAACEgmxtYuhhhVAC7AbcI+boABk2Lm1",
  "BKAACRCNAAAFETiigiwABi6QpV.BqUAAEmENSigiwABiYKpU.BoAAEqFEgAIeCRINrFnQxDwSgiwABh3uoz.CiihCwABi4FpV.BTgiAE0SNwobiihmCwABi3HlV.EoAAJGDoVKKOCwABiYKpV.aAABJQQAAEyFEgAIHAlOCIATIUSDaxZ0MQOBKOCwABh5vo0.aAABJwWVEgAIJAkSDaxZ0MQSBOCwABhXqoz.bIqBAAQWBQINrFnQxBYGwABg3loS.GzhuNwb+E8dIBgBjWCl1.aAE8dIBgBi2Dm0.G3DkYSHxUf/xhtACwyrlFQ5mEh8HH//yEQJ+E8dIDABjYqpV.DQDE8dIDABi2Lm0.bYkg2sWdDEKgSSDaxYHQxTEAAw4gBSQbWLA6GKT4Tx2gABi2kk1.DQAACFwJUNrF0MMOYASUTx2gABiWJm0.IZAjZwRw0AHhi2Dm1.IbAmzgjhYAIBi2Km1.NwRw0HgBi2kk1.BJBtYs6GIfAtVAAYewA6uCOGgABiVEk1.NUOJhIfBx//GH0AKJAAQBATKhHAACTgxINrFnQxAEBCOGgABh5Po0.DVDiYSHwcf/xh/ACgQAEAwEQINrFnQxAMBOGgABhXuoT.1Q4mEh8HH/8YgQAokABAUBIRwAAlYMSDaxZ0MQFAWgABg3qoy.BgDih6EAABi4up1.DQCh6EAABiYOpU.BKcI+AAFJEpwip3ogBSQUEEAABh6Rp1.aqAUEEAABh4KpU.GwjgABJhEIqdogBJhQjgABIoEEEAABhYPoz.bShThEAJUI4UEAABg4voS.BKYRwAAlwokABBMBQip2iAEuFCOAAEkgYkG1izoYgmApAwAABhZvo1.GgAASRAAAkIKBAAQVASnCIASEEAABJYGBBtYs6GIKgJQwAABhZPoU.DQAAJYwjgABIwUSAAguAoRU7RACRgoRwAAk0DEg2sWdDEFwEwAABg3joz.0lUVAgAIMgI8LAg2sWdDEGQEAXqoS",
  "NIbgABBsBSQb2LdDD0IB4bo3SQbWLOhiDYC8EAPQgFhufnMGEJBj4Inx.aQ3dBUkG9i3Qw9GAeG6N3ggB6MAsN3MGEJBi0onw.BpC9JBtYt0MPSgHF6L0oFYXmEJBhzBkP.NszNqSASAUBiYNpV.DWbMSASAUBh5vo0.azYSAUBhXqoz.G2YPNAWAYBiXso1.0MNAWAYBh5NoU.BtmFHAV4ABiYDpV.0U0B4ABh5NoV.0AAAPEHVwbuDcAABNh0B4ABhZil0.GgAAB5g8N+G9L4ABg1Clz.aB4ABg2qoS.Gh4ABg3Mnx.fBjSmQnZsEZAABGRwQA45AFxwASNUBizjnV.NtvgxpTITs2CKIAAIogg3EG7ggBx2AOuCAANUBiVHnV.KcBEAKya54AAUBhxil1.MaUyEs2B/ggAB/guDdwb644AaABh3Cl1.DWNKZCWbA8IEAAPCB4b8N1XFAAABhVCl1.DR8GNKZCdmwRoR8FMa4pkJ+7BGhFAAABg5NoU.DQAAI8IpxEAI8IAYsnz.Bp8GNKZCdmwREEfBTGuKZCfuwREEAWjoS.BpigAWKnx.NGNKZCWbA9YEAWJmw.BttsCiwJjqBtoCBlZrqV.a2bCwJjqBtoCBk3Lp0.aA4N3BuJjqBtoCBkXClz.bNgeCAmO4toCBk5uqV.0ACAmO4toCBkXLp0.BoGsg3kG4mO4toCBj1HnT.Bo2gmOo1oCBlXEp1.DQA2gmOo1oCBkzjlU",
  "2YHi+AHeDCBj5tqV.2baAAAFEXigA4DCBi6Op1.1s2NSgA4DCBiXLp0.BgCgAA2DCBi5sn1.bbAAACiJRQCx4CBixil1.3GBTISzYHjgJjg3aklgsWDCBj5Cl1.G9jApkJZsDyQEAAAUIThvw3VUUAsWDCBjYil1.0lCggAWDCBi2Km1.HtZGUCmQk9mwVl7WSjApkJPZsFZNeCgAKyAAAm4OnKGAHNoAqaAADCBiTjlV.GgcoAACcgyDeQbuCAHN4A6AADCBh5nnU.0CxRBuIN3BADnEATCBhVnnT.DASCAODgBiXNp1.GgCAODgBh3Mn0.HzY2LAApJ81Ma6PQApJIADgBhaNp1.aFRIADgBhWKn0.BoDgBg2Fmz.DYCnhAARABi5Qo1.NYPayUYFMhPs2CaMowKZCbNghUCUEAARABiYOo1.U4CIAVnRQQADABh2Lm1.GgAQADABhZsn0.NADABg2Dnz.Bje1kowKZCfZsE5PayUYFMhPs2CdDKMCmQmzYIdArGAGgYBiZQo1.NAKDdQbmAGgYBh1nlU.0DX0ABAEBa8UABMQWgYBhWsnz.2UDIAEABiWsn1.HtZGcCmQn2bBNhDRRYAEABh6Lp1.aPayM4FMhPs2CdCBYAEABhVqp0.DXtZGUCmQn2bBPhe1kowKZCfZsE+EcolEABgxilz.TkAABMQVOCIATkAAIFgIAACdgnJAAABhXsm1.GntZGUCmQn2bBNEe1kZQKZCfZsEzBe1kVSg4pkJ/uwTRe1kZQKZCfZsE9BjKBTITZsEDQFYBoABhYwpU.GntZKMCmQn2bBPEe1kowKZCfZsE1Be1klRg4pkJ/uwTxe1kowKZCfZsE/BlGBTITZsEDwFoABg5Qoz.HtZKMCmQk9mwVxDXigAJkIAACcteKAAm4LVPcOQAmQtfQAEEQFrxQAEwgRAAABg2Dn0",
  "aFWWRQAAgmAjCpBg2Kmz.KOkANFpBjXkqV.DQBokANFpBi6Mn1.BoAkANFpBiZsn0.B7WRpApkJezYKSG0CgAKSGI8AcFpBjVpqV.HtZGkCmQl7NgoiNoFAAUR17WSjApkJPZsFZKPABUFpBjXLqV.DZ6ob0N3KGAHVIAvK8AcFpBjWnlV.Ko8AcFpBjXLqV.aqBrIN5BuNSxOOEyMn0Co8AcFpBi1nnV.GvayMoFMhL2bBShe1kowKZCXs2ClDGBTISzYHjwC14UABShpQAA8eAXBu4NwAAEzB8AcFpBiXCl0.9rIygUyEvZsFOF7WSjApkJezYKcMYFMhLNgeRALXhQAFOEAAApIAABThAADyIBU4EQApPDfhuAAAmoLgAFpBh6Cl1.Ne1kZQKZCXs2CggvayUYFMhL2bBQQYwKZCWbA8mAWvCgAKCCqIoAAeTAPDfhuAAAm4LgAFpBh1Cl0.aFOCIATFAUiigtg3sG9pBhSChz.aGwoACFoDGBTISzYHlwCgZCTYGTEANpBhYpoS.aGwoACF4CgZCTYGTMANpBhVpoR.DWvoACGICIN8QXhvQ3sG9pBhUEkw.DbZhBuINw4AKUZNChj6Op1.NbbBBuINw4AKUZNChj3Mp0.GtmINyQbrDIYBiVHnT.G2xg4UACjIYBjZqqV.BrZgUACjIYBi1qp0.Boa0NxQbjIYBh1nlT.GMMkkcAOgBjZMn1.DTMkkcAOgBi4Lo0.BmUMEjQOgBjWsn1.KIj0yhgcAOgBi2Fn1.DWoBgcAOgBiZwpU.aAcAOgBh4PpT.EZ4AAJyBRdAAOgBi3Lp1.BoENynBEAJiCSDdwQA7XAFdAAOgBiZnnU.IzwAATxAAAFJFOBEAKSKNAAOgBiaLp1.GkZ4AAJkJUNAAOgBh1qp0",
  "2MsAAE2FlFOCIATcHhucWwNQ4DCBjRilz.NANQ4DCBi4poS.GgNQ4DCBi0koR.DQ4DCBh2kkw.ZlDehucY4GBgChjVDqV.aGobhjgYSABiTjlU.MAVYGgABh5JqV.GgqGOGgABh2kk0.GswOGgABhZQoz.NYGgABg4Moy.NtgpMZVLIYSGpcfb/yUuHSASABiaKp1.BrbYHSASABh1Dp0.GtihuSASABhTjlT.FOAWABh6Jp1.NAFOAWABh0kp0.GgOAWABhWkkz.BSeAAEuGU8AAJcM0AAJcMJ4AAS4WBbEjgABiXLp0.ahueGswAABiTjlV.BgAABRE154wAABh6Op1.GjNR4wAABhXEp0.0AACTghBuZRFkG4wAABg1nnT.1yKAAYroS.DWAAXLoR.bYw4IVe6DgCBkaKpV.BrbAIVe6DgCBj1qpU.0YVe6DgCBjVDoz.BrEblBuAACJDe6DgCBi4nlS.G2AwQqQrDgCBkWqpV.DTbAQqQrDgCBj1qoU.NsAAACkjhCpaDgCBj3LoV.DWAABIhVEblBuAABEQRCpaDgCBjZHlU.DQAAASYSpaDgCBi3joz",
  "bSiN1DcAACKgyABg4HlS.MzNQ3obih3g4sSChj1Dp1.GtmY7wcWABiYwpU.BptG4oNzwcWABh3HlT.2YxRykhgABi4JpV.NZtG4oNxykhgABiZnlU.1mjcobikhgABh3nlT.NjRuUNzxZeBgABi3nlV.0BZeBgABiXLp0.NsRuUNzw1+BgABi3nlV.BsAAAKImzQAATIfPeBgABiaOp1.DTZqTQAATYfeBgABh3Ep0.BtKCDcYsg3eBgABhVnnT.BoBgABg1poS.ZiDc0g3cEAOHIAVOaoAABiVnnV.GjbRuUNwAAIzAuaoAABh4HlU.pBgAPHQBAKJCwABh1loV.KKHGgABiXLoV.UxNAAAJMKpRQoAABh1qoV.DRKJIAASoRQoAABhZppU.aEkAAJcIoAABg4JpT.0RVhQAWkky.aAACE4CCCrBuASChx.BrG4AAeVgCcG9IKAXClw.G2ZhRRr58CowCBlXLoV.1gFGvnwMgCBkZppU.DQGvnwMgCBj4ppT.BoPnwMgCBjWkky.QngABKRoY58gMgCBkZOp1.D0ApY58gMgCBkaSp1.NBCWAAEsRY58gMgCBj5upU.aCEsAAJEI58gMgCBjXEpT",
  "2EcAAJMLKEG4AAIGCkG8gCBhVHnS.BjAkVdgACBi6Rp1.GsAkVdgACBi4sp0.DRgVdgACBiXLoz.0Q3AABCwSUZVLIYSGpcdv/IWDINxqWJx0yMhYNgACBhYnnS.GbbG9DFPoIACBj5Op1.DWbbGzFPoIACBjZupU.KSwAAJYhIYpQIACBjVqo1.0VAYpQIACBi1poU.QoYAAUk+xinAACBjYpqV.NEKGAAFESxinAACBi4JqV.BpCJgABTHUZVLIYSGpcdv/IJAhinAACBiWkk0.aAABIQYRwAAkIIhuAACCwIAAEpBGVSyGEhqXHb/yCwMg3GpYnHTIyCwKnAACBh5HnT.DTFENwAAQaBsUZVLIYSGpcdv/INAiDcalicdMjINAiBg4HnS.MWlDwAaBi6Op1.GjbGlDwAaBiZKqV.Gm1DecRlcshhIalR9v/JYlDwAaBh0nlU.axDcSDcpwiAEiHwAaBhYnnT.bDNGCAAaBiXEp1.DQobzkMrlkMJDUqPt/5KhGCAAaBh0nlU.NbENxIN1OEQAlwiAAaBhZHnT.CNJrK4ZDCQ1Kj9v/JzCk1lcMhhIalR+3/k5KG9JjK5ZDCQ1Kj7f+SEEooAAaBh0nlV.aAAAmiAAAmwwiwAAmwiG4kG5ThEAJGCoAAaBhZnnU.G60ohuBBuU4RACSg6Bg4HnT.DMhuAACAYCwg3PBYhgABiZnnV.a20blBuAAAlIIhYhgABiYnlU.BrMhuAACA4CEG5YhgABh1HnT.Bs22ob0NzSRo4sSChj1Dp1.BgAAJonqNynIgBAsBKDcAABLwdJGhgABiZnlV.NanBEAJ4mQ3AABA0BCDcpwiAEggZGhgABh1HnU.GslNG5TkQAgeAqG4AACQwOhgABhXHlT.Y2jcpyIAQRAQAAExBobgAAJFAyEhgABh6HlV",
  "axo3KciAEEwEAABMwaG4AACRwOhzVwqatHgBl3HlU.DbZo3AAAE1BobjglnlwqatHgBmXHlV.BoAACZCYwlnlwqatHgBl5Lo0.FJAAATYQAABTEU4EQApiOaHlwqatHgBl6Lo1.1UAABOhEoaHlwqatHgBlVqo0.NcoHlwqatHgBk1poT.MYAACcpP8eXCstHgBl1koV.0ITYAATRP8eXCstHgBlYpp0.FJhEwAApIhNgABPE8eXCstHgBk6Jp1.NKiE2AAEyE8eXCstHgBk4Jp0.2EWAAE2FlU4IgBM4EcKeXCstHgBkWkkz.GlOEQAl0CAAEKIB6FWDeXCstHgBjyChy.0AAEKwHG4AAfKgCpyIAQrATg3AACFMAistHgBi4Clx.1aC43AAD5cAXDeqBdHgBhVClw.DbA1pwADXhi3Np1.DWzobnpwADXhiUnlU.axINxwADXhh4HnT.2ckAAHhh5Jp1.NNuGwwkNeo//jA7ABaNzAAATRobjKAAHhhzjlU.GgaqAAHhhSDkz.DW2Hhg4Loy.G3DYYSGvUf/xgggAtG46G4oOAAIBh5nlV.0wMABghgAiOAAIBh1kk0.GtuGwwkNeo//jBFABaNyhuOAAIBhUnlT.0OG4IBg0ily.BtjKJsAABiZFp1.0DKJsAABh5Ek0.DbFDcUUGAACBiTjlV.NmdDcUG6igQANUBi1nlV.bYcN2qKPAAUBiRil1.Ngw33UAACSg2DdRQoAABhyCh1.NBtmVQoAABhZppU",
  "DQbbXGgABh0kpT.BoAABBIExQAGCyADYugABg1Eky.aGgABg3uoR.DbY3AAD8MAXDcoAPDXhiaCl1.DYAAIoiG4kG7ggBzlADvlAADXhiZnnV.abZjcAAPxwB4blAADXhh1Cl0.NbAABEhENwIN3BADnSAHXhhTjnT.22jcAAATmhuKDkAAHhiXHlV.1IkAAHhh6Jp1.0AkAAHhhVpp0.DQU4IgBMhEvhgyDkz.DbaNxQ3coYAc8wAvKsAAIBiXHlV.NFOAiAFZmAIAmiosAAIBh6Dp1.0HDcsAAIBhUil0.GgYbrBuIBgyChz.2Y3AAD9sATg3SLAByABiXCl1.EG7S1DE44TIydDI8ASABh0nnV.BoA8ASABhVpp0.BoAABAsBJQiyABg3Ekz.JgCAJzMCAIGgMwBAE2FTphGAJzMgBg+gAzAEATMHzwAABhUkp1.TpgAAKyIcgAABh5pqV.DSqkgAABhaJp1.aAAACZCAAEEwEAABMQVOCIATIQAGEGACAAAnIMgAABg5kk0.GgygABBUBMUABhCgA2KAVEkz.GgAAi0CU4iAEWgQAYvoS.GvCgAXqoR.1Q2GEhr3H/8YRYAJw2GEhr1H/8YRYAIAWsnw.GzAQrXaEdHIABlYOo1.Gtg1lUOJhIbBx2/8girXaEdHIABk2Ln0.hu3INxQrfKEdHIABlYHnV.oiocTCQ2Dj/+MJMAF6WVQ4mEhsHHb/yEYCKFaoEdHIABk6Qo1.GjVQ4mEhsHH/8YSoALLKocTCQ2Djt/5CUBFaoEdHIABkYKo0",
  "BrBs1wZYDXhjZEkz.awYZYDXhiVEky.G22Q3BBuWA6AAYBiYHnV.a2bAJhIAYBiYLo0.NsY3AAAFJ4btAmGgABiYil1.NDUNyomGgABh0nlU.GxhYEw8AaBi1pqV.GtgVEw8AaBiSDk0.Ngw3WDfwJhYAbXhjyCh1.NBuG4JhYAbXhjUil0.BskgyqXEwkNg45t/5TFQ4mEhsHH/8YVYAKSDKpcTCQ2Djm3/lJLKocTCQ2Djt/5DsBLAmHgDXhjYLo1.GtgAAEPQFUABhWgAkomHgDXhi1Ek0.GgAAQKBAAAk4KSDKpcTCQ2Dj7f+ScEsqhxMJDYOO3/kCgQmHgDXhi5Mnz.GgAAQOBkUsqhxMJDYOO3/kDgXgDXhh2Kny.2EAAQSBIAQBAGAXgDXhh3NoR.bYAAIyIbgg3JAYBhaHnV.GtgAAiiIbgg3JAYBhYnnU.NsQ3GINzlgGgHhiTjnV.BpgA0ABhXjp1.0Chu10ABg0nlU.Gg0ABg2Fnz.DbbApYA4ABh3JqV.GtshuJBu4IAdSQAhAA4ABhaHnV.1tkNwIN3BADqWAE4ABg5nnU.BtsAAEVBIbgg3HAAAYBhXnnV.oiobtsAAABg0nlV.0AABAEBagAAE6EAZsn0.0AABAMBOUAWKnz.JFgHgaBiZpqV.bIsAAaBh5sn1.aAsAAaBhXpp0.2pxEAIjAtG4AAAmQ0NzRzsAAaBi3HlV",
  "URGjAAAHhhaJp1.DRqHhg1pp0.DQU4IgBPhcvhgyDkz.NtiG4xBuWYBwDaBi6HnV.1tsQ3BBuWYBwDaBi1HnU.GbZDcCDcUswAqAIBjVHnV.NtiG4EG7ggB1pACMGzAOAIBjVHnV.PW2qjcAAAKY0N3KGAHWsAJSzAOAIBi3HlV.GgpwIgBQhEqzAOAIBiVkk0.DAAAjcCEg3JL3QADaBjZHnV.bGRgAArIAAI5AiG4EG5JdgADaBi6HnV.Nto3FDc81LsAAIBjXHlV.DQA1LsAAIBi1pqV.NBTgIgBXFqAAw8QAZLsAAIBiVkk1.aKVw3LsAAIBh0il0.GgYbrBuIBgyChz.BQA0bgCBi3pp1.QbtLUMTjhMjJ+C4ADgCBh0nnV.NAobjgCBhTjlU.Ns0blDdbhiUcJkZMhAAAKTYASABhaHlV.aCQASABhVpp1.0GG7UAABM4GwbyABgyCh0.aAAAQpgHlJCyABg3Ekz.YBwJAMgCBi4NpV.BGRgAArOmNxwbiAAMgCBiXCl1.EoAARXAUlOogBFcBAhoAABhYNpV.GgCAIEgCBiYwpV.BGRgAArOgg3apBuYAEgCBh1HnV.CLoCQ3aEG7ggB2VAC4AKACBh1nnV.NVobnKGAHZcAOgAACBhTjlV.cIrChiGMAhgLAABhYFo1.UG5I2TgAUBi5HlV",
  "GqcRACMoCaNyhu5QwA7OgB1UMIhz4TA4UBl1nlV.GhFIyMAAFcRRQhz4TA4UBlYKpV.NjIwAAVMEpwEQArIlFFCb4TA4UBk5Qo1.BTgIgBWhYb7SgAAJhgNg3UUJvhMGgBkSCh1.DQAAAT0EAAIbwCAAAmsCpwRACeggAMR8AEAABMUBUJvhMGgBj5kk0.BoeKAAEOIBaFAAYkIAI4KJvhMGgBjVEkz.0AAEcQGEAAQMgEpxEAI4gKAEAQ5gFvhMGgBi4toS.BuYLCAAIGwCQAgCHUAhMGgBh2qoR.GnQKQ3xujfuBWG+gBg2Imw.GzbNyc0DaBABjYpp1.DWeNwOG7ggaBABiRil0.bMlN5YrIlw2GEiDVH///KSCOeABABiZpo1.DW1QOeABABh5Mn0.DWYeABABhVpoz.NYBABg3Mny.NAiypcNhhIg1R//8hwhABg4Ekx.DbYsZIYAQCBjVpo1.NFDcwZIYAQCBizjlU.xpkhgDABi1DqV.DQpwIgBREqsG5khgDABiSCh0.0zEhgDABh5Mnz.2ChmaADABi3qpV.0AAAJohmaADABiZpo0.CkAABSZUwAAKSAAACeJIaADABh5po1.NVAm8sSJGwyINX7t4mQuaADABh5Mn0.aDKaADABhZJoz.DQDABg2Dny.DQDABg4Ekx.23jdjhu/FOC4gACBj3il1.NbMFOC4gACBjWLn0.NUNwOC4gACBizjlT.GbBjnBdQAaBj2Dn1",
  "a3Q3bNfjwAaBiUnlU.NY3YbGjcoyIJX+8O74AeG7wAaBhZClz.NtttuTdCg4ABi4jpV.BrYxvdCg4ABiWqp0.DYAAAKS7dBgkABi2Dn1.2222dujR4ABi4rpV.HrAAAKYirt0aAABiWLn1.GtG5KwAARiBMAABOhUG4AABMwd0aAABh5nlU.1o3YAAIzAny0Nyi6AABg3nlT.DQaAABg3Noy.DbNsKAAMgCBiXLqV.1t8N2HBuMgCBh3Cl0.NsBoAEgCBh3LqV.1sINwqkG8gCBhVHnU.bbDg3GAAbgCBiXCl1.2AABKhEG5o4ADgCBh0nnV.bAAAlwkNwAAAUx0QbuCAHf0APgAACBhVnnV.BopwiAEhBobiUcoYAd/wAiBgzjlU.bAAAkYJDcAg3cEAOAEAFTgRACk6Bg6HnV.GsAACSgkNwCDdwQA4AwAVOBEAKI6Bg5HnU.bbhuHBu/ABjgYBiVCl1.1sYxjgYBh4Ek0.G2YNAAcNUBiXuqV.bcN2xwb7oADgYBh1Cl1.GtsQb6qcRACKYCSDdwQA4DQAVOBEAKcLgYBhVHnU.NtjdTgRACkh8N2IALWABh3il1.a2xBupxEAIrgKnAiAFEUg3LWABhVHnU.DbEG6nAiAFJU4iAEWQEpwIgBTFIN3BADgTABU4EQAooKgAWABhVHnV.GtuhuqAACLYCJSg3coYAcCoALi2ABg3HlU.BtThEAJJA0NwAACkhyhgBwLgAhAA4ABhXnlV.BrYAAElgSG6nEQAi+AlQg3cEAOBkAE4ABg1nnU.GwAAJNAkN1OBEAKSpxEAIwgIAAApipwIgBSQRBu4IAcDYAKnAiAFNBEAAABg1nnV",
  "1tThEAJPAo3VJQAARjAVi0N3KGAHA6AD4rgrhgABiVnlU.0AABKIEU4RACUQIrhgABh5Noz.NTCgrhgABh2qoy.DSnEQAjSAogtIKZBtgAQ3ARgABg4Mmx.JQjYAEOQEOEVhQxA1gBRAQBGbAABg4Foy.BuRTDw4ABi2qp1.Bsa25JDw4ABiXNp1.GgJDw4ABh2Kn0.DMPJIOAABiaMn1.Bp6SFmpjRukZEIr//eKIj0kLNjRyMiEV/dvFERJIOAABh5Np1.NFOBEAKYmpIOAABhWJn0.NAOAABg4Mmz.DTGjcZEIr7eHBqACY0blGRCK/3hwagAhFiAgCJguAABg4Loy.YbaQwMEgHhi3Np1.NsAACLgjAAY2YAOyGBgkABiVEk1.DQGBgkABh2Dn0.DZ6SFmNjVLkYSIRcf//8pI29GBhIABiWjp1.NbAAAjoI2GBhIABh3kk0.BjZyGDgoABiZNp1.FEWgAAChDIYaAABh6Mn1.BoajKYaAABhWJn0.GhcouGwwkQao//8fJwAmQbYAEDYBaAABg4Mmz.GiikQEAROBaAABg4Ooy.2wg3GYSQDQIHhi3nnV.G2AABFYEzAAY44AOiSAaBABiVkk1.aASAaBABh3Mn0.bY3MAAHzEAJw3EMAGBABiRil1.FETQRwABABh6Mn1.Bo1BwABABhWJn0.CNQLGeAFDABh6Ek1.1QADABhaMn1.DQBQADABhWDn0",
  "MbgAACkm+G7cbAHkkABjZil1.BtrjYA5gABi2Ln1.BKbAAArOgDYA5gABiXNqV.0U4CIAVkTYA5gABiZNqV.EpsAACs6VBYA5gABh2qqV.NFOBEAKGDSmKZBtgAQdgE5gABhYMm0.NAAASCBAAASqBU4RACQQIAACQoDEBAERwE5gABhZQoz.NDCrhQ4LEBAESQE5gABhYKoy.NIbthQAEIIBxujcsFgBAEFmAFhu5gABhWooR.ShGwAIQwCbFQAEZHCKwoYgtQAokAMekAFxgABhYFoy.WZEjkZEIr3bxFEUiRyMiEVzt4iiK0iRyMiEV7t4iiVhEjkZEIr3bxFEQqRyMiEV3bxCKAZRIZEEs3B9RADYUKWANi4Ekz.aIkbjIhFfbw4cwATYqAAjiRI3KMiEV/vDhzABKuAABg4Loy.W4YlHCZGTRGxUABEh0aAABg4Ooy.MMHYACfFaBi2Dn1.a2EG7CfFaBiTjnU.Pawslzi4ZDCRBKj///lJe1hZrlFwyGEiCVH///KSEG4FAASFaBiTjnV.aGvCgAKIqjg3SFaBh1Cl0.xjdm5RG5RkQSv94cP4APDcooAAaBh1Cl1.aAABKhCQblfAAFaBh5nnU.FJlPAAApIAAEuEhuAg3AAAFMVaBhaHnV.NVAAAkIJDcBBuJVaBhZHnU.e1hZrlFwyGEiCVHf//lSEcNzCzXKLhkMJEEqP//5IwdLAaBhXil0.B7WFmuUXDIYSIJUf//8pL2sLJc4uGQwkQSo///5SQAAJKCQ3AIN3BADiJABe1hZrlFwyGEiCVH///KI6Bg6HnV.DRjdUws1yi4ZDCRBKj//+ScHWURuUZEEr/eHEWADw3aBg2il0.BYNxAAAIBhSCh1.Bpw3AIBg0il0.TgAAloImp0iAEtBSQo5mRCK+FvEwgTnAAABhYwp1.NMNJCjmZEIr4W8TGBBeAAABhZRp1.CU2AABWdAeAAABg1pqV.aKcCIAUoRLSgAMhEAEAYEk0.DQAAEigSSFk9o2GRCK/dvE0gQAAJHAqcIgBIoEAABJYEAZQoz.aOFNioACLwKQpoUAYKoy",
  "ByMiEV28MhcAEUakkmSyEJtAiQBAEpGOWOAABiZwpV.0cjIhFdvDIZABTkNxkQivt4cT4AJJCye0bDIhFfu3ibwM5DcoyIRX+8OJ8AEAABKIGUYCAJIuWOAABh4Lo0.DRyMiEV28MhsAEJIWL2jYZEJL928TiBEgCAJY2OAABhYDpT.ChyMJEIuP/4yHQARJCxe0bDIhJfu3icwJdIuHMwkQko//8fgwApQAASqBkAQBIhGOKaAABiZwpV.aocjCRCLj/+Mh8AESQsntGwyIRX7t4nUCAAAmiSjAQBJhOKaAABh4Oo0.NUORhIhFx//GRCACJIWL2jYZEJL928TuBJQAASyBkAQBKhKaAABhYKpT.Bg5YqEwAABjZKqV.FOAiAFZNDluEwAABi4rp1.aDi6EwAABi4up1.NFQcMEwAABiYqp1.DUZYAAJsJGWAACYgxkp2RACbCSQo5GRCK+FvEwQEMEwAABh4wpU.DVKGKpwRACdCSQo4mRCS+FvEwwEEwAABhZQoz.CcgAAE+EkhZPaNhkQiv3bxMUBAAATUFTgiAE+EAABIcBlGAgCVgtAwAABhZwo1.NAAATRRlgAAmIJJCxe0bDIhJfu3iY4DGWAACbgxkp2RACYgpQAASJAZAEAS0FQwAABhYDpU.G6jFJIWT2jYZEIr928TJAZFAAASLAZRgIAl4IwAABg4Koz.DWvUABE8BIbgAAieAthQAEA8Acbo3CFgBAEICAFhuAYooS.Na9QAEUQEhuiCthQAEBEAcbo3gBAEIGAFhuAUooR.DWvoACAmAJC8TAXF6L4KAVheATBkQ.a0IBTCAGR2ACAWlmP.DUg3MMAVE9C+huAVAju.aEG7CAGR+ACAVlmN.G8NyG8ggC0L7BuATEis.bD4biDehu7Bv4GBiIz8P2ZZGkShpZmm1.0wKGBiIz8P2ZZGkShpXKn0.a2Hw3EG9DewbmBiIz8P2ZZGkShozFmz.ab4biDehuWDdkjfB5mUhhEoBIYomS.Ns3w3EG9DcsG8hhihio/D9iJZGkShqWomV.NjRQN1gbyGGKGKj8P2ZZGkShpzEi1.a2wGGKGKj8P2ZZGkShpYOo0.pJjgUACkgZIGKj8P2ZZGkSho6Qo1.BoVAZIGKj8P2ZZGkSho4Mo0.NAAAJUJjhQAJUJIGKj8P2ZZGkShoZKnz",
  "aconzgABh2Kny.aDgABg1poR.DbDLWAlgABiVDn1.NbN8NxBvQ3awb2AlgABh2omU.BoAlgABhXLoz.wKOUFgABiYsqV.BmKWIFgABiYrp1.DPRUpoFgABh6Rp1.aAAAEyExwUACZDGAAEeFoFgABhZro0.GhlRgABEQVgABg2Loz.G2A5IaAABh1Dn1.0BIaAABhXLo0.BSTHAoAFJjAACLgnAAABg6Lo1.GgqjAACMgnAAABg2Lo0.DQygAARsEAZJoT.0AAAR0EAWpoS.3xeG/DfhuARilx.ZgJIIoIAUBjYOpV.3rDYlgoIAUBi4MpV.1szFgoIAUBiWKn0.aAoIAUBh3Loz.CggHSAUBi3Kn1.DQUEAIAUBiWKn1.DQAABPExwUACeIEAIAUBh5ro0.BoSgIAUBhWLoz.aAIAUBhVpoS.DZsbiDehuMNzDqdAjABANk3ImV.GbMbiDehuGDf11OgWqAUBk2InV.CdCMK5sMuBhVE21jcQb0Nwwb+up0CMAUBkXImV.NascBQAK4hWp0CMAUBj6Np1.DQeDcYG+p0CMAUBjTEi0.GgxuIN50CMAUBi4Gmz",
  "BhpYCQABh5sqV.0BYCQABhYPp0.2YCLWCQABiZLo1.0zSjgABJQQQ4CQABh3ro1.UxaJACQABhaQp1.DQlCQABg4Np0.DQ5SQABg0koT.NmCG5oBY8OHBi3LqV.BsbjcQb0Nxg30AsB4Bh6InV.GmxjcQb0Nxg3sB4BhWInU.BsLACDFABiVDn1.NthtsAoFABh3Kn1.GNmCrSFgABiZLo1.2SQAAkkCOUoFgABiWLpV.BpUzSjgABJYEUoFgABh3ro1.DQxwFAAqQkuNxBvQ3GDewFgABhYGm1.NBjgUACnC5fBuUDcYG9gABgzEi0.MbiDehuYN7AAkd4BiWonV.LJAAd4BiYNp1.E6YAACs6Cvg3SBuoAAd4BhzFm1.LJAHB4BiYPqV.TpgAAKzoAAAUYWNxBvQ3VMG+gAB4BhXGm1.GJIAAS2BPAcBrgBiYrpV.BsNvg3SBv4CgDgBhzFm1.ZhoDgDgBh1jpV.aqY4CgAVRSjgABIEBFAADgBhZLo1.DHAUACrDrL4NygbjA30AAABgzEi1.Gg4oAACQoCAAAmsCAZpoU.aAAACQ4C0KAWpoT.GkgrG+N8bnBuAACLYCAYily.BrG+N8buG7oKAYClx.2hvQ3obtBuATkkw",
  "0QbiDcQbqsXhiTjlP.bbbDSWGbYB4BjZxqV.Gtsxt2GbYB4Bi4sp0.GtmNmbYB4BiWFoz.a2fDeQb6Dcwb7YB4BhzFmy.0OBvEDd4Bg0FmR.DbMAlimmAkaBj4PqV.GtswsU0wDgBi3roU.GtgU0wDgBiXNpT.DWfDfQbhg30wDgBh3onS.DW+G8g30G7KMG7gBg2omR.zkG+g3GDeywRtgABi4Gm1.DPT4byDfQbswb2WCJAABiXGm1.NYwWCJAABh4Pp0.DWbYCJAABhXtoT.1t8N5BvoNwAARUEYN5AABg4omS.G22227WSAABh6Np1.GttvhvIN9BuAACPCYN7WSAABh5mm0.Gtt8N5BvoNwAAREEwb2SAABhWGmz.20g30G4wb2MMAEABiXGm1.NbbhvIN9Buxg3MMAEABh3ImU.DbZ8N5BvoNwwbmSFgABh6ImV.NbbcN5BvoNwwbmSFgABh2omU.bYxvRigElABi2jqV.BttvDeQb6DcYN9GeAFABiWomV.GwAACmIAAAow7w3kG+g3AABHwTBvoxQAABh6Gm1.BrZKpeG8g30G4AAIhAmDcxQAABhWGm0.0GKAAASkFQAABg5Foz.DQWKAWFoy.aDhYhfBuATEix.GgAXLnw.G2NsblnjWakd4Bk5yqV",
  "Gts2Fg2AEABiZOp0.GtsA2AEABh3NpT.GtuG8g30G5g3EABg2onS.G2weAYAYBh6Qp1.a2weAYAYBh3so0.a2DgABg3roT.2wOKBgAaBiYMp1.etsAABNEHHAAABhZvoV.NbbhFgABPEHAAABg4Po0.a22SgAYvoT.NAinA3iBuATFmy.G2bCzQEjgBiaSp1.a2zCzQEjgBiZKp0.BtwgACHguDHaABDwQpYDqBcd4BkXroV.Ntt6CkgALjgBi4voV.KYtveG8g30G4wbqSAEjgBiWonV.DW2SgSAEjgBh5tpU.NbYEjgBhXNpT.NsCyQPAYYBi3to1.DW4QABBYEJA8DgBh3roU.DbYLPEgDgBiYMqV.BrbYPEgDgBh4voU.2AAAUloRMAAKYhZIADgBh3uo1.GtqsShIADgBhXuoU.a25eG8g30G4AAEtBMG7gBg5Gmz.NbcN5BvoN/FMG7gBg3Gmy.BmAVFFUHAWYBkaQpV.DWYHFFUHAWYBj5vo1.DWYFFUHAWYBjZwpU.awFUHAWYBi3soz.BrMcB4BhXroS.Bttnw3kG+g3bMG7j6WwgB4Bj3ImV",
  "9YFBUVcgDgBj6Rp1.BrYBUVcgDgBjYNpU.Cks4RwAAkQgIKilADgBjZvo1.aqzAAAkwgKilADgBi5PoU.azhHAACVCClADgBh4Poz.DWfKDgBg4voS.NjhvIN9BuAABKwTBvZ3FgPABi5ImV.NgABBMBOG8g30G7HCgAS0HTBvZ3PsAABi5onV.NNtw3kG+g3GDd3PsAABiWGm0.NbAACC4CcN5BvoN2OFAAkECYN/sAABhUEnT.E5bbhvIN9BuGDcQosAABh3ImV.aHAsAABhaSp1.aAsAABg5Np0.NDHBQAJkJKsAABgykpT.Btmw4aAEABh3NqV.NbfDeQb6Dcwb6AEABhXGm0.DbcN5BvoNzBuYJ4AABh5mm1.NNs4byDfQbjBuJ4AABhUEmU.bZtnDwElABiWjqV.NveG8g30G5XNMhg4sEqgTBu4SAFABh2omV.BTFtgAAFGHeG8g30G4AAEvBMG7h4AABhaGm1.GkrbpeG8g30G4AAEggTBv4AABg2Gm0.DQGL4AABg3FpT.Btw3kG+g3AAAkUCYN/AAEABhXGm1.bZscoAENQF8N5BvoN2zBvIC1gABh3ImV.0FAFgABhYPo1.BCIwAArOjhvIN9BuYN/BAAABhZmm1.E6YAACs7CIwAAqiqJeG8g30G4AAEmgTBuIAAABg2Gm1.NAAACdCxwUACdCAAAJ+CAZlpU.0coEKAWFpT.0McKABIsBmFLBfBuATEiy.GgABAGATHKABAGAQAYLnx",
  "BoUCgYBg2Lnw.DbBsMOEnBrgBjYrn1.GtmAQHBrgBiWsp0.DQxuIN9BuYN3BrgBh2omT.J0jwAAmeA0iwAAmeAhtjgYIoDgBi3ro1.BphtggIoDgBiYrn0.YAAApI2SGAoDgBiWLo1.01Q2GAoDgBh2Ln0.DQMvg3SBuoDgBhTFmz.MDFGA4FABiSkqV.3G4g30G4AACaJg3UYGgABh5mm1.DQAAAJ4vBuYGgABhTEi0.NBjcQb6DclMG+gABg2Gmz.0GgABg3KoS.G22ARwAlrgBi3LqV.NbZ43EG+g3GDdwAlrgBiWInU.G2YNCABrgBiWsqV.NArjcQb6DcwbiABrgBh2omU.a3AAABh2jqV.Hd4ADgBiWpqV.B94ADgBiXNqV.0V194ADgBh2sqV.GgY4FAAowsvg3SBv4ADgBhTFm0.NswPKAAh4BiXNqV.BRHfBv5QAEABhzEi1.BoMbiDfQb6mDdQAEABhXGm0.FJY4FAApONxBvoNwAAChCYN3AAABg6Gm1.aBXG4g30G7KYN3AAABg2Gm0.DQAACXgmOFAAl4IAZKoT.NAhQAWKoS.NY3xvjcAAIdAuDcAXilx.GhBuINxBv8KAUnlQ",
  "DMwOPYwAABiYvqV.a2bYPYwAABh3to0.DTN8N5BuoNzDcwAABg0FmT.GgAVDoS.bNsPezgqgABjXro1.NbY34NygbjA3ezgqgABizEi0.a2fDeQbqDdmG7gqgABh2omT.NsxwN4gbjDQUB4BiUFmV.1ts+G8g3UG7DfQUB4BhzFm0.GYLDQ0DgBiYvqV.1szDQ0DgBh3ro0.bNsBEaCgABiXto1.bMNMaCgABh2FqV.GtjVl8G5QNxgb6CgABhTEi0.GgRQAAEnBaCgABhZDoT.NCRSgABg2joS.0CgABg3Lnx.NswOAgakd4BjXNqV.02cN5BuoN2G4gakd4Bi2onU.BsBQEBwd4Bi3NqV.BoFTgb5A3EBwd4BiTFm0.DbMzNQEDQh4Bi3NqV.DZ7w3kG6g3AAAKIsN1AQPB4BiaGm1.Bps+G8g3UG+rDcQPB4Bh3Gm0.DbbYOAgelrgBjXKqV.a2z4byDdQbmG4gelrgBi2InU.BtmAwECRrgBi2sqV.GmxXhvIN1Buw3ECRrgBiWomU.BjHAoAFJcN5BuoN2OBQAKMLDdQEBwloBi4onV.G2McCgAUR4byDdQbjDdzQgODgBi2InV.NmxwKABTFw3kG6g3Y4FAApwmG4mAgODgBi4onV.aq2YAABQh4byDdQbgAAFBB1YbqAgODgBiXImV",
  "NAxwKABRhZTgb5A30DgBhTFm0.bAAAiMCcN5BuoN2OBQAKKCw3/wCgABh0EnV.DHAUACs6HwCgABhykqV.0QgCgABh3FqV.GiogCgABhWFqV.GgxwKABTQWXRfBuUDcYG6gABgzEi0.0CgABg1DoT.2YGgFjx4BiXMqV.bNvDeQbqDcw30AsB4Bh6InV.Bps3DeQbqDcw3sB4BhWInU.2zBoBYlrgBi3KqV.Nm8N5BuoN9AFBrgBiWomV.abPhvIN1BuMN1BrgBh2InU.G0UAAR2BRY5oAEdgQ4HsoFABi3ro1.Dbb0zsAoFABh5Po1.aDXwblA3GBuoFABhTEi0.bMcUACIIC4byDdQbgAAFOFIYFgABh5omV.NZscCgAURcN5BuoNxhuYFgABhYonU.Y4FAApLYAAERQFjgUACmPDeQbqDdjgUAChgmG8gFgABhWInV.GqtmOKABEcBJeG8g3UG6imG9gABg3ImU.BwN2gbjA30AB54Bh0EnV.Bs4byDdQbsN7AAkd4BiWonV.BsAACJoDvDeQbqDdVhuoAAd4Bh2InV.GzfDeQbqDfVhvYIAB4Bh2onV.TpgAAKzrYAABRhcN5BuoN1WG+gAB4BhXGm1.BFAAEUwFFjmgARTARoDuAABh3ro1.BmAwQADgBh6PpV.nTAAAVnTNUFAADgBhZPo1.BthYtQAABh5Po1.2AbAgAABh3tpV.NKm2ULAgAABhXto1.nTAAAVnQxwFAArwkvL4NygbjA30AAABgzEi1",
  "BoWKAAATqBKCOIIAYBjZjoU.GguFCOIIAYBi2joT.0AACMoCY4oAEZQEOIIAYBiYrny.1OCgIAYBhWLnx.BmEghjgDgBi3jp1.GmYSCWADgBiZrn1.NGYCWADgBh3ro0.NGYWADgBhYrnz.BjbCTSrAEABi3ro1.1jbDSrAEABiYrn0.BjAAAApLQgAh4BiaQpV.BREAAATId8G5QNxgb+aEAEABiTEi1.BrA1aEAEABh4MpU.NDG4g3UG9Kw3EAEABhXGmz.BmAAAnONxBuoNxhupp90AABi2InV.BjgKABWdFNK0AABiYFpV.aAAAEzBeDcoG4wN1NH4AABiTEi1.GhUpowAABh4MpV.GgAAAmwscFAAmw43EG6g3AAATcFhvowAABhZmm0.NClxuIN1BvIrDcwAABg2Gmz.NAAVDoS.bM22Ylj+sqgABj4rn1.DbQAAEkQljiCgABi6DoV.aNgAAEsVjiCgABiWjoU.DQDiCgABh3KpT.GxBuoNzDdQwYY11wABkYGm1.DNooYcGqgABjXro1.NChhxKgABi3joV.B8RQABWdAAAJCCUMCCgABiWjoV.DQAAAmwmOCgATYSSAAEjBMCCgABh5qpU.BopRJAACSgiCgABhWKpT.DTihBuINxBuAACOQKgABg0nlS",
  "3G+N8b7CqWMSTjox+CALg3fomArXhj3ilx.1huw3YbooFsG4mArXhiyChw.3G+N8bqWMSTjox+KAPDcrXhh1Clv.GxsG4Al4ABh5vo1.DWzYPAl4ABh4JpU.BrGwl4ABhXjoz.bbHw3EG6g3MG+nAPB4BiTFm1.0BwN0gbnAPB4Bh0FmU.NsYg3UG4YN9OAODgBiXonV.NbYAACZC+G4g3UG6owbuAODgBh2omU.BtgAAJsLfDcQbqDcAAApiMG464B4ABiaImV.G+4B4ABh2FqV.Ggasvg3CBu4B4ABhTEi0.NAih4ABg5LoT.0B4ABg2LoS.NB4ABg3Knx.Bts4biDdQbmDdwwAkd4Bi2onV.04G6QN3NAAd4BiTFm1.NtnDcQbqDfTBu4oAB4Bh3Gm1.223w3EG6g3GDdxQAlrgBi2InV.Bts3huIN1BuYN3PABrgBiWomV.xwFAArOnA3SBu5oADgBhzFm1.BjgKABUh0l8G4QN3FAAABhTEi1.Bo+CljEk+OjIiCfBjlLGJJ+9GREEFAAABg5LoU.BoAAETBMcUACJggAYqnz.GnwUsYknx0ZFQT4McpYxJP3oyKggAVjoS.DXFAAWKnx.DM4bigiG8hIApJk6LoV.BoY4bigiG8hIApJk2LoU.KKCJajEgHhk3LoV.NAooIlyEgHhkWLoV.0NQoIlyEgHhj5po0",
  "NAWDIGaYYBj2poz.DQDIGaYYBjVDny.GqG9DehuAAHggOg3GaYYBiTkkx.MwsM33gaYYBkYqn1.aGAzVTogaYYBk4Mp0.CkmYSCFTogaYYBk5roV.NFQCFTogaYYBkWppU.DTMFTogaYYBj5LoT.CMnwUsYkn8dGTkHyUsYknx0ZGhGJLogaYYBkaJpV.mi1FAAEeE4Y9ogaYYBkZjo1.BpGT4KWMST+OjJ4h8lLGJJ8dGREEY9ogaYYBj2ppU.0JSKAAImC9ogaYYBjWjoz.Br4KWMST46MioNDehvQ3AAD1QHQbgAAiUDogaYYBizkky.a4rDdhuw3UsYknHRj1wE4Wwb6YYBhyChx.xthZIAnwHhi5LoV.GsYJPAnwHhi3qo0.BrbY3IbqDcYN/AnwHhiWInT.YGIJB7wHhi5qo1.aYPJB7wHhi3Kn0.0A5B7wHhiXqoz.x8VAAE5A+KgACZCZZIDwHhi3qo1.a4wfJSxiSfx0ZNF8VAAE0YyfBSxiSfx0ZNEAABNHG5DdQbjBvZIDwHhiWInU.DTUFLIDwHhh4qnz.Nsw894E+ABi3KqV.022NyG9Dcw394E+ABiWInU.DShvQ3UsYknHRjxmAEAAPvAdBvr4E+ABhzkkz.DbYGINIPeABi3qo1.E6Rg+SljEk/46MrL4igACszpGT4KWMST/joys7jchvQ3MNxBpAeABiWInV.DYwfJSxiSfx0ZPGMnwUsYkn8dGTxob0N1LGJJx0Y8cgBAAD9QHQbgAAJ0JpAeABhzkk0.Br4qAAJkJKw3YbqWMSTjox+4CAAHjsAPLYN5AeABhSChz.BsbYGFAEgHhiZLoV.NbZgp4EgHhiWsp0",
  "DAPiUAAUlwfHiQoHhj3qo1.0eN1BuGDcfHiQoHhjXonU.MfEoAApIHxKAAKYyD4kAoHhjXqo1.GsVASj4kAoHhi4qn0.GAkMZAAoHhjZqn1.aMDMZAAoHhi3Ko0.Bxg+SljEk7x0ZSXxKAAKTGT4KWMSTvHRlJAAAKSCQZAAoHhi2sp1.BqolAEUZAAoHhiXKn0.NsDQqADFABi2sp1.Boob0N1LGJJx0Y8pgBAADx4B0G6oqADFABiTkk0.IwfJSxiSd46MpMZPgpYxJO8dGUmhvQ3UsYknHRjyqAEAAPIgHQbgAAFMRDIAFABiTkk1.DT4lAAFEVWG7DdSxiScdGPJgEAAPK4ASWwbjIAFABhyCh0.0PFxuQ3obsN1ABg2omT.DMCYaAAHhiZyqV.BoAoaAAHhh5wqV.bbMQ3MoOBDAKBJjYqn1.BmxwUACZDjchvQ3Y4CgAVkw3UBOBgABiWInV.1mAAAmw43Ib0N1TDdQkBgABh3ImV.DbbG5DehuYbmEaAB4BiWInV.NtgAAJ8ONyG9DfTDcwjQAABh3ImV.NhIoAAVx1ob0NwAAelAOg3pVDQAABhTkk1.BoDQAABg2jp0.DbAPLAHAHhiZvqV.2wAABNwcbkN6G5hv5IAkABh0FmV.EYPkpYxJOeOjKzGT4KWMSTnjoys0N6G6ljEk46MecQAgAB60A6Dd7zAAABhzkk1.0+IoAAqiqw3YbqWMSTjox68AgAB5zADrYN/DAAABhSCh1.NADAAABg3Np0.UljgUACkkZPgpYxJO8dGUoQAAClCAaNp1.0FSMnwUsYkneOjKcPKAWsp0.GgxwUACYwIwvg3CBuATFmz.2wAgAVI4dHhj3tp1.NA1xTIYHFgmjjchuoNzBvI4dHhi2onU",
  "bbNgYADwHhh5tqV.a22DwHhhXNp0.1wAAHhh2FqV.DSgAAHhhZsqV.NBr4Nwgbsvhg0FmU.2zYUAE+ABh3Np1.Ntvg3CButIAkABh0FmV.DW2VxuQ3obmG6gAkABhWonV.0UN6G6ljEk46MekQAgAB80A6DclkABgzkk0.BGD5KWMSTvHRlJjJ8FLGJJ3joyk0N6G6ljEk46MekwAgAB88A6DcAAAowmAAABgzkk1.NPiUAAURVYbsN1LGJJx0Y+iAQAA9KgBpbBuASCh0.BtsbkN1BuGDcQqAAPHhi3omV.NAqAAPHhiSkqV.DROAAPHhiXFqV.aKuAAPHhh2FqV.bbZh694Eh4Bi5LoV.GlDehvQ3UsYknHRj1CAEAAPugHQbq6AEh4Bhzkk1.BGD5KWMSTnjoysxk+CljEk546MrNDehvQ3UsYknHRj1GAEAAPvgHQb6yaAB4Bhzkk1.18RQABVFVhuw3YbqWMSTjox+EAgAB6lACS2DdwAB4BhSCh1.GgAAAm0CYvg3CBvoN7Bv4BgzEi0.aGNyG9Dd4Vhv4Bg3Gmz.nLXFMhgcWCcQONyG9DdhuoABhoBh3onV.GwBBuaABxkKHhjXqo1.DYBDc1QABkKHhi4qn1.G2243IbqDcYN3NAAgHhiaInV.TpgAAKzoK+DcIG5KoAAgHhh0FmV.G22Zjc9PeA7gBJjZLoV.CdMAABWdKG9DdSxiScdGPW4AQAA/mAdBuroAHEABhzkk1.CMHyUsYknPHRlZjJ8FLGJJzx0ZWaG9DdSxiScdGPXIAQAA/qAdBvrIsAEABhzkk1.TpgAAKzr4igACqKrDdhupYxJOOjH9wCAAHrsAJLYN1AAEABhSCh1.xwFAArIAACYYDvg3CBvoN7BuoAAh4BhzEi1.GgAAAm4LHBQAJuDjchvQ3AAATFAWG4h4BhZmm0",
  "BoSLjchvQ3HBWG5in0MhMTAcXBm2Gmz.GmN8b43AABFSAVLGJJx0Y9hgBcG6ljEk46Mf/AKn0MhMTAcXBmYCly.BohuQ3IbqwKAAHgIAyDcAAPYoAX0MhMTAcXBl3nlR.NY3xvjdSxiScdGPY4AeG6ljEk46MeBgCMhMTAcXBk1Clw.NIbkNyG4KAog3ZIBRMTAcXBj1nlP.BuLyF9C9huwvcXBh2BkO.MSBufg3YwN1KCat4ABjUEk1.1skDc/BuxgbqCat4ABizEi0.BodDdswbiat4ABiYGmz.DSQbvG9Ddswb6t4ABh4omS.0kG7xvQ3Zg3t4ABhUFmR.bNigg+AABiaRp1.DTZigg+AABiYFpU.DWwEHx4ABiYPoz.HF0Igh4ABj4up1.DWzY4YIgh4ABjYrp1.NAAATxbNjiggh4ABi5wo1.NjLAABMhbNiggh4ABiYwpU.1lbNggh4ABh5Qoz.GgAAiYLGlMhIzYImCAh4ABhYvoS.Bqih4ABg3soR.Ntmwc01IAQDBjZyqV.2kG+43obmDdzTVgADBi0omV.Gttmw004AMDBi5Np0.a22Y04AMDBiWppT.GtuQb43objBu4AMDBh2Gmy.SpPgAAVIZTYAAFSFtgeCFgADBiWpp1.NNsBS1gADBiWFpU.BptIN8b0N2NKZCQzYJYmDe1gADBh2Gmz.NbSDfG9DclMG9gADBhWomS.YAIEdXnAd4BkZQqV.DREDfwblA3ESKcAd4BjTFm1",
  "BoBJoAd4BiWppU.BwR1AB4Bi2ppV.a2kG+N6G4AAAoiYN3JFAB4BiaGm1.abSDfG9DdqYN5FAB4Bh5Gm0.0RA38G5QN1AB4BhUFmT.NAQN3g3GBv4Bg0Eky.bAhuCJPAfrgBjXsp1.BoBJ4BrgBiWppU.BQR9ADgBi2ppV.BoiBuAAAUR8G5QN1JNADgBiTFm1.a2kG+uN6G4AACTCYN5NADgBh5omU.a2kG+N6G4AACVCYN9ADgBhWomT.NAQN3g38UYG7gBg0Eky.G5BuxvQ3DBvZrRsAABi3mm1.DW0g3Y3obgAAJGCYN7LBsAABiaImV.DW0g3Y3obgAAJKCYN7BsAABh5ImU.bcg3Y3obsaUyEhmwScEYN5Cs0AABiZmm1.a25BuxvQ3AAASkEwbis0AABh5ImU.FJAlNjSmQnDNgpi4s0AABh2pp1.1UAls0AABhWFpU.BoCBuxpTISGbBLwWNKZCQzYJCD4NwAAJPAjA30AABg0Ekz.BoCBuYoQvg3iFGBuATEiy.0UFAAYLnx.NAAXLnw.G43xu4N3BuAXClv.Gw204I5mFsoEUBl4pp1.DWzCDfhvQ3LBu4I5mFsoEUBlWGm0.2bYyzgjmYWzgUBlWFqV.DTbEG/DehuqsG7gjmYWzgUBk2omU.0AjmYWzgUBkVpoz.fDehuWDdRwR7WWzgUBlYGm1.bBRwR5aWzgUBlXjpV",
  "NVY0pkJAZsFUQKOWAAUBiZPoV.BoAAACZCxpTISDNgmQuWAAUBh5ro0.aAy2AAUBhVloz.aAUBg4Ony.DThvw3UBgxilx.NnDyxIABiZxpV.aGBTyxIABiXsoU.GgbyxIABh4lpT.DZscMuQpIABjYwp1.0Ay/BIABiYrpU.GzYIJgyBIABjZRp1.NNgJgyBIABi5PoU.FBAACkmzYoJigpIABjZQqV.aqbNgmWBIABiZxpU.BSTcp4AAFGE2OGWBIABiYwp1.Gqm6U2GWBIABh4wpU.BoMUWBIABhZLoz.aBIABg1qoy.M2CBu8G7GBv6zQoFABizEi1.BoCDfG9DdmDezQoFABiWomU.GAQbvG9DcSzQYBwBi0omV.MAg3AAAKI43ob6YNxLNFgABiUFmV.NGuN6G4YN7NFgABh4Gm0.CE5AACkwmxpTITJmwUkHLLGgABiXjp1.NALLGgABh3uoU.BCcgABSYTkAAKYwmxpTITJmwUxA5ZIAABh4Pp1.aKkrGlMhIGbBQhBZIAABhZvoU.GgAABJQRIAABg4Onz.NOKAAHkgON8buDdwbgAAjECAYily.NAAB5YDjfG/DfhvMKAXilx.NAAXLnw.Bog3EG54LIN5BuAVHnP",
  "BsCDdw3obmGGoCCBwBj0omV.NgQbuG9DfbBuYYagJIABjUFmV.0AYagJIABi2qoU.CksaUyEgZsFJBhuBIABiaKoV.DQVBhuBIABiWKoU.DQBuBIABh5Poz.0BIABg3joy.NsxBvw3Ruxg3s0QHgoCBjWomV.BsEG/Dehu2wb2aIBwABiWGm1.DQaIBwABh4Jp0.FJY0pkJAzYKT4BwABhaQp1.aAr4BwABhYFp0.aBwABg1DoT.NWAYBwBiYFp1.02CDdw3ob2AYBwBh0omU.IG5YG+rAsB4BiUEk1.GwQbuG9DcAAAojtg31YFgABh6ImV.abBBu4b0N9bBvYFgABhUFmU.BoFgABg2qoT.oQAAnNGNKZCSZsE5KEAAJ8MnAAABhYKqV.DRRQgAABh5wqV.E6YAACqLGlMhIDNgrOlHAAABhaQp1.GgAABMhY0pkJBmwTIQAABNQXAAABg5qoU.NDKOKAWKoT.aChQAYuny.aAAXLnx.2YIN2N6G6igqAggEUBkUomV.GzBBuxvQ30wbqKCoCGAUBj0FmV.NY2bKCoCGAUBjZvo0.BrGzCoCGAUBi3koz.GgCGAUBh2qoS.bZhBu8b0N2YN/GCoIGAUBj0FmV",
  "0HQ3DBuYYYhIABi4mm0.KSxpTISBmwUkBhihIABiaPo1.GhUBhihIABiXso0.GgAAEmFjSmQkM2CTCBihIABh5KoT.GlKChIABhWKoS.aBIABg3Lnx.BgUHRkuAABjXsqV.a2BTxkuAABi6Pp1.NGwAARxDxkuAABiZun0.NGAACJCBkuAABh3Mnz.aozTxwABjYJqV.0wzTxwABi4FqV.0AzTxwABiVDoU.CDdjehuGGaW8sABjYGm1.YAAAiYJowzS1gABi3Mn1.GgAACdCAzS1gABiWqoU.T4QAABSWNKZCQM2CkgAAAoQmaOAABh6KoV.GgAACYglQymaOAABh2KoU.DTFigACNggaOAABhZLoz.NigACOggOAABg4Loy.DXi43xu4N3BvcKAXClx.tJXDaYSGQUf/+PtAVsK4bTCQmCj//x9oCUkMEEs4DBBk2qoV.aFJDDCzgUBj2KoV.aAJDDCzgUBjZvpU.aADDCzgUBi3jpT.DQDCzgUBiXLny.QQblEjgUBkYMqV.aAQblEjgUBj1DoU.DbMhu+G9Dd2DcQQbhNDgUBkUomV.0AAAFERBBu8DgUBj6KoV.GgNRBu8DgUBjWqoU.0Bu8DgUBi1ppT",
  "BUuU2Gxg43AFJXKMhkN3BxuALCuUZCYbuDjcAUuVBYQcbgCoYAIAYY1jVDoV.LSVw2mEhkFH//jwoBWwrhtMJCYKP//HhQDqngKADBBi2qoV.DRVRQAAUBh2KoV.ND5UAASUEAAATIWNKZCQZsEyFQAAUBhZrpU.0PlQABJwRlUBg1lpT.GvjQABKQZFAABEYHhvw3UBgxily.KEgxI3Teudo4oFQA0JBrCjcZE3rn7eKBUANCQako3GRN65+3igVADQkGFSN03rn6OKBUAJIJIhpwAY1kaOo1.DQwEkQ1IABi3Mo0.aAkQ1IABiXLnz.bBRSwssABi3En1.BobBSwssABiZuo0.NDCwssABh3Moz.bGSKDjgABiXlp1.GmwAAE2EAAATRSCWDgABiZun1.0bfFQABOhHxUAATxCWDgABh3uo0.0b5QlWDgABhYunz.oNUiDgABjYFpV.DU4AAE0QNUiDgABi1pp0.TgAATxPmoAAmoIAAAUljSmQkDNgpKUiDgABiaLp1.DU4AAEyE+agACbgiqUiDgABiVlp0.DWV8VAAE5BkVjfG7g3cG8iDgABh4Clz.BoDgABg1qoS.w2SPIOAABiVFoV.aAPIOAABh4tp0.KSxpTISBmwUkAQOAABhaRp1.DRUAQOAABhYsp0.aAOAABg3Loz.G0oAAIngON8buDdwbtCuAABg4ily.Bm2Q3xvQ3Mwb6nfFABwBjWGm1.IG7fBuGBvqd80AABi0Ek1.GnN80AABiZtqV.DROAACRCTQAAkoIo80AABh6Lp1",
  "GicAAEmEmgABJwQy/1LhHDTCBl5Lp0.mgABKQZTY0pkJwzYKTKeAABSSmmW1LhHDTCBmZLp1.aBJAACVgsaUyEgZsFEVWmW1LhHDTCBl5rpU.KSTgAAkIJNAACWgymxpTIThmwUxlPAAApiMGW1LhHDTCBl4Lp1.aqSgAAkYJJAACXgsaUyEgZsFCElGW1LhHDTCBlYLpU.aAABJQQAAJBAvjQABJQQAARjAcb43cG7g3AAAkCA21LhHDTCBk5Clz.NcUYUAAEZQHG+N+G/DcMF1LhHDTCBkXily.DSG5DecFAAD6IBkG8g3S5IAdCgDLhHDTCBj3nnR.DQAA+mAaG9DdLlLADocARHDTCBizjlQ.BpDchvVAog3EG6XJADokAXDTCBiVnnP.DbMa8UAQYBi6PoV.0bYa8UAQYBi3poU.GgQN3oN2MDfxQFABh0Ekz.DWcG9DdmDdQFABhWomS.DQQN2g3YwN1ABgzEix.22GaKEkdgABjXtoV.GgQNz0G7GBuoTVgABiUEk0.DWwgbnoN2MDcTVgABhzEiz.awg3bg3obtmDfVgABhYomS.GsIN24N6G7MG9gABg0FmR.Btgg3bg3obtmDcyTWgABiaImV.GtsEG7cG9DdmDcyTWgABiUFmU.DbNmGGSWAABiYPqV.DW1QAARIQGSWAABh3soU.NjAACLCGSWAABhZNoz.BsYAARoQWAABg2poy.N5RBvIrg3DBuAXmmx.GgAXNnw.DbZsHNNCDgQDBj5yqV.NsaUyEmbBBEQb64N6G5g3c00ISADBjUomV.BrbZsNNCCgMDBjZNp0.a22bNCCgMDBi2ppT",
  "1tiDdwb0Nxg3MDBhWGmy.JUnwAAKkMpsAACpC25wABChB5oAADBh2pp1.NNuTGlMhNmwQ4QKOAADBh2FpU.DTYAAQEEQbuDehuxpTISGbBLEwbuAADBhWGmz.GtsaUyEmbBAwRBu4N6G5KYNzBg2omS.G2IN3BvQ3GDcxtlAB4BizFm1.NsNGJFAB4BiaMp1.abYJFAB4Bh2Fp0.1skDd4G5QN1AB4BhUFmT.NAQN2g3GBv4Bg0Eky.bbBJ4BrgBiaMp1.DTbBJ4BrgBiXsp0.bBQR9ADgBi2ppV.BrZIG4AABRF4G5QN1JNADgBiTFm1.a2xpTISZsEDgRBvq4N6G4AACTCYN5NADgBh5omU.a2xpTISZsEEgRBu4N6G4AACVCYN9ADgBhWomT.NAQN2g3kUYG7gBg0Eky.BsaUyEmbBBoFuDehu2YN9LDEgABiYImV.DWAABB4EQbuDehu2YN7DEgABh2Gm0.bBprXAFABi2FpV.bYg31wb0N2NKZCQzYJEIAAEnBMG+mt0AABiZImV.BptiDdwb0N2NKZCQzYJSCAABJhMG+t0AABh2Gm0.CU2NKZCcM2CkynCLGlMhPmbBQhlNjSmQnDNgoQgABC4EQbuDehuxpTISGbBKwQAAJUJg3ss0AABh2Gm1.1WETAACjCysaUyEmbBDIEQbuDehuxpTISGbBLhAAAloJg3s0AABhWomU.BoCBuxpTISGbBLwWNKZCQzYJCDoNwAAJJAjA30AABg0Ekz.BoCBuYoQug3WFGBuATEiy.GgABD4FjSmQkzYIfAgAYOnx.aCCgAXMnw.0QbiDeQbyDcAVHnP.2zYg3fDdG7Zg3McEczCNhUwJJBnUomV.1mOCO4RsKmAYBmZro1.0GOCO4RsKmAYBl3NoU",
  "Y2NuwkkYyNbgUBlZro1.GAAAKI6AxySSyNbgUBlaOoV.NNqBySSyNbgUBk3MoU.NAOSSyNbgUBkVpoz.0CSyNbgUBj2qny.bbYUEyQ1LpbgUBl1po1.1QTJJLpbgUBlVlo1.02ATJJLpbgUBk5uoU.BSAAApMqYAAFJPgpziAEiF8FMa4pkJfdgkQgkJJLpbgUBkZuoV.NVAAASYWNKZCQzYJMIFJJLpbgUBkZKn0.DT4Kc4gBKhfBTGuKZCX3YJUIJJLpbgUBj5OoT.NcoJLpbgUBjWKny.GinRAB4QPDfhuAAHhArpbgUBixilx.NEG4g3U6IAPGBkG8g3KdEAHiQDbgUBh1HnQ.NRujcoVQbqDcLArgUBhXHlP.BsyQyZeAABi4Fp1.BoAyZeAABiYLpU.NyngAAUk2SGGeAABiZQp1.DRtU2GGeAABh5wpU.aAGeAABhZLoT.aAeAABg1joS.GgAVDnx.BsCDd43Ru2w39Iqh7WABj6ImV.aNIG5+DfQbsYG/pFUO4ABjTEi0.0JFUO4ABi3Dnz.Yz0i6LsABjaPp1.0Yz0i6LsABjXlp0.DZgU9IrlJAA1kXLoV.DY9BT0i6JAA1j1poV.aAAAE2Ea+kXQ4ABi5jn0.0UokXQ4ABiSDnz.NAXQ4ABh2qoy",
  "Ee0mCIYTR4Bl1poV.CPaTBdoTR4Bl3LoV.GioR7SYKgTR4BlVloV.aB7SYKgTR4Bk3Dn0.KI9pMGQ3R4Bl5PqV.EpsAACs6AI9pMGQ3R4BlYPqV.BTEAABEYHRHtJguDR4Bk6Dn1.DQJQAAESgXtJguDR4BkSDn0.BoAABIwWNKZCQzYJGCIoAAicDJguDR4BjZKoz.BoooigACKQIuDR4BiWKoy.NWFRujdQbqDdLlLADiWAEAAPhgHR4BhXHlR.3G+N3Bu4NwAA/YHR4BhXClw.NswgbhA3AACEyDeQblOiAD44B0AsDgBh1HnV.BrbNQbqDdTkQAgioN1BuAAD5IBsDgBhXHlU.BmSPABDgBiXspV.0AIADgBhWpp0.CFDAACmJ7gADgBh4pqV.0pAAAURhQwAAoQjgADgBhYJqV.3WETAACjCyyDfwbqDcYG7gBg0Ek0.Btgg3CBukG8g3GAJE4ABiVHnV.Btgg3CBvIN5BuCAEmQABiVHnV.DbBBukG8g3PAwmQABiVHnV.N6q1RuoNyg3UG4YAmQABh3HlV.NsaN1BupyIAQkFQbqDcAAH3QCoGhgABh3HlV.0FTABgABhVpoV.BjhEYAAVk9sgAABh6Lo1.IRGAAFZ0GkgAABhWpp1.TpgAAKzsIjAACuOsg3eDdQbjA3cAAABg0Ek1.NAQb43RuUVhuAZmm0.0BBvjdG5huATFmz.BoCBv4N1BuAUFmS.ZhJgmIA09gRBlaSp1",
  "BoYDBgAARBiZKp0.NAGAADBhWqpT.bAaKEAADBiYtpV.02xBuIN2kDeQbtqEAADBh1HnU.abaN0bsoG6g3bEAADBhXHlT.BtTgiAEyEEG4g3AACFQKQN5BulyQA5AgBUMAGADBiVHnV.G2AUUAIADBiVqoV.2AAAnQwiMAAKzqqN0bqciAEMgSgbqDdLlLADkKAEAAP+gFRwAADBh3HlV.GgAAJkMIsAAJkJTgiAE+EAAAT4RwAADBhZtpU.GspTgiAExBBFDBg4NpT.GxjNDCywABiYtpV.DWzEG4g3AACAIDIN5BuU6IAPBQB8CwABhVHnU.DWzRujdTkQAgGAqDdQbgAA8HAGwABg3HlT.DZG6N1ORACAoCoN1BuTJogAABiXHlV.NAxogAABh5qqV.aBogAABhWFp0.YxQgAABhaNpV.aDBQgAABhWqpU.IUMAAKSsIwgAABiZlqV.BChgABRE3QwgAABh5vqV.QiYAAUxAAAKY6AAAKMMJsAAJiCCAgAABhaFp1.1CJgABQhJVLCbAACZgggAABg3lp0.2EWAAE1BUWQbvBuoN7FGBuATEiz.Ngg3EG4AAQZAZBvIN0uSAHKUAIhpACFABi1HnV.U4CIAVk0RdsAFABi5jn1.aHNsAFABiWFp1.OGoAFABiWKp1.U4CIAVk1U5IAFABh3sp1.BoCDcAABOhxujdjSmQkM2CXQJhvIAFABhZGm0.GgIN+XG6N1ABg0omT.GgQb43RuxpTISGbBIEBMN1ABg2Gmy.BhmPDBPwAMDBj5FqV",
  "aAGAADBhWKpU.zbEG4g3aQN5Bu3YEAADBh1HnV.DWbaN0bsoG6g3bEAADBhXHlU.EpsaUyE4ZsFJlOEWNKZCfM2CkpTUxrimQnHdgpiSmxpTIThmwUxNAAADBhWjp1.aqU4EQAoQhKDBg4MpU.NmINxBu5BvINzc0CwABh1HnV.DTZo3Ru1BuoNz0CwABhXHlU.GzEG6QbyDcM8CwABh1HnV.GtmjdG6nIgBDsBUG6g3AAB5+AJgCwABhXHlV.DdUg3AAAk4Pg3UG7KMDewABg0Ek0.VY0AABh2FpV.BpjAg0AABhYNp1.BqU4RY0pkJ8zYKYymxpTIThmwUxkG4AAEtB8G6g3DA30AABg0Ek0.lNjSmQnDNgpMpwixpTIT5mwUIZTY0pkJwzYKEMg3AAAl4Pg3UG4AABQwRgbuAAABg0Ek1.BqsImAAFGFlkG7GlMhIZsEggfBuoN1FGBuATEi0.BBuAAAUnG6N2NKZCQzYJRgLGlMhIZsEhgWG/gAFABhZmm1.DQEG6uN0bgAASKBAAAlKAsN1ABg5ImU.DQEG+N0bsaUyEhmwSnAWNKZCQzYJHAsN1ABg2Gmz.GgQb43RukLSCsN1ABg2omS.0AAIEQDjfG6nIgBAiAXBu4NwAA+WAVABg4Clx.0mBcb434b8NwAA+aAVABg1Clw.DVOiAD1kAWG7DeeBVkBbBvYN1ABgyChv.wUU/LpZLod1QjRDBpZMqV.abBSfLpZLod1QjRDBo6Sp1.DQCfLpZLod1QjRDBoZvpU.aALpZLod1QjRDBnXjpT.2wHD8ulkJ+3TBtUBoXLo1.NbbA/LpZCft0wbRDBoXNoU.bbhQwAApIBD8ulkvt0wbRDBoXtqV.NbhEwAAoiqIbuDehuYNz8ulkvt0wbRDBn2Gm0.2IbgAAFJcG9DcYN/H5dCcl9uq0bRDBpYmm1.a2CG6rg3obn5dCcl9uq0bRDBo0omU",
  "GwAACkwiYAAUkQ3AAAKYuDehuMG5kgAEUBiaGm1.BraohuSuDehuMG5kgAEUBiYGm0.GzMYIYYYYAUBjYtqV.BrYIbuDehuxpTISBmwURMG5jgYAUBiWGm0.GNiG7cG9DdmDfxiqAAUBi0mm1.2ETAACiKohu3BuMG5iqAAUBiZImU.lNjSmQnDNgpLGlMhIGbBSYRY0pkJMzYKYsaUyEgZsFMRDdwb0N2NKZCQM2CjCYN/GWAAUBiWGm1.NlPAAAoirCJgABQhJRDdwb0N6UwbmWAAUBh2omU.DQ8UWAAUBhZKnz.aAUBg1qny.Nts2GIc0ARBwBjZtqV.1tmYc0ARBwBi2pp0.BrbEN+G9Dcw30ARBwBiWGmz.BtmBxTQBkABi2Fp1.Bo2Ib8N6G7GlMhIM2CaLDdTQBkABiWGm0.02Ib8N6G+rDfQBkABh2omT.22ZgSzwBBwBi2pqV.NNsQ34b0NzDezwBBwBiWGm0.2Ib8N6G7GlMhIGbBSWG/rPAkABiWGm1.GjYhvw3obqsN7PAkABh2omU.DQZfAkABhVDnz.NOG/Dc4G7g3kABg1Cly.YRSzxwABi4FpV.aGBSzxwABiWKn0.RnQAAUkBS5WBwABi4rp1.BOmAAArOgAACiLhvw3OBu4NwAAJBAqKWBwABiVCl1.NDUKWBwABh5uo0.NAWBwABhXLoz.aBwABg3DoS.eBkAABh6Sp1.aAeBkAABh5Jp0.NAkQABJQRkAABhSDpT",
  "zYhvw3obmG/pLsQAMDBj2Gm1.BsQ34b0N9Yb+ku1AADBjWomV.GgAAAErBku1AADBi5Kn0.UUX4KADBjVqn1.CiJvQoosQYADBjVEn1.CERgABWdV4b8NzgbuDcAACWQKii1AADBi1Cl1.DQlhLAACSgkiAAJDAgAAJ8Ki1AADBiZjpU.BpCWAAEnBJEAASKBEW1AADBh3jpT.GwjgABKQZFOFU6IAPvwBYbsN/hTBgyChy.DbbZgTwJASUBi3qqV.YanRAB+GALDfbBvYNxPAkB4BiSCh1.NbZg/AkB4Bh1qn0.DQwkB4BhYOoz.GBx9EAB4Bi5uoV.DTIRYAATRB9EAB4BiXLo0.3ChgABSQGNEAB4BiZvqV.1CJgABRFUNEAB4Bh2Fp0.GQiwAAmwsH8AB4Bh6Oo1.0yEWAAE6EH8AB4Bh3Lo0.G3DfwbuDdwbtF8AB4BiVCl1.CETAACiIAABRHYTYAATEEAAAFCEY8AB4Bh6Mp1.1CJgABTHWE2AAEzBDK8AB4BhXsp0.BsIsAAJqCooIG/g3KBv4Bg0FmT.aAgbnBvoN7Bv4Bg0Eky.YY2QBRrgBiyDqV.Bps2G6wb2DeQBRrgBiSCh0.BoBRrgBh2Knz.Bm2BzQDBrgBi4Lp1.1jDQDBrgBiZOo0.aYDBrgBh3MoT.GzYbuwb2DfRZABrgBiyCh1.b2E2AAE0SYgACbCGJABrgBiaMp1",
  "BpuE2AAE8SYgACdCSO4BrgBi3sp0.2EWAAEyEl5SG/DehuYbu4BrgBiWomT.GYYbrBvYNxFjmNGDgBjyCh1.BpDcAABNHhvQ3AAASkFhuIscwIDgBjYImV.BozGscwIDgBi4tp0.BrAQNyXwblA3cwIDgBiTFmz.DYIG4AACbCcDcoG5lDcQGDgBjzFm1.DW3g3cG7g3GkcQGDgBjVCl1.DTZTogA//AFhusG9g3kcQGDgBiyCh0.NmAAAFJDUkcQYDgBjVqn1.bbOk4gACiIUEd1ADgBjaMp1.2ERgABVFUEDcAABNQfBuUDdSR1ADgBizFm1.2EWAAE+EAABPhJSG4AACbg8N6G4AACSwLDeR1ADgBiZomU.DYRYAATEERSG8i8N6G4AACTQLDd1ADgBh3omT.GgIG5wb6Dc0FsG7gBg0Eky.BsQ3cN6G4w314PsABiaGm1.NMQ3cN6G4w314PsABiYGm0.GyG6hu49oPsABi3omV.FEdHGgPsABiaFpV.BoamgPsABh1lpU.Bghu+G9DdthuYAXYABh5mm1.2IbuG9DdjSmQkM2CXQIAAEuFhu5wBYABh5mm1.bCIwAAqiqU6IAPDYAWG7DdYN7BuI0BYABhyCh1.DQBK0BYABhWKn0.NsSnRjSmQnLNgpLNPAYFABiYtqV.1kpsaUyE4ZsFEeG9DcAACTgsN/AYFABh2Gm0.JTY0pkJwzYKYkNwAACk8N6G7GlMhIZsEhwFsN9CEgABh6Gm1.NAAAKEJDcAAAojw3obsaUyEhmwSsEAACRICw308EgABh4ImV.GkpsaUyE4ZsFGEhvrw3obsaUyEhmwSLAQAAJaCw38EgABhZmm0.bZKdGNKZCcs2ClCNNKAFABiXtqV.QiYAAURAAAKIgAAFOEhvvDehuxpTISGbBIIEAACR4Cw301YAABh5ImV.DUpwixpTIT5mwUxlNjSmQnDNgpjKbGlMhOGbBQQSG/DehuxpTISGbBJEBAAAkMCw31YAABhWGm0",
  "BKbGlMhOGbBSZThFjSmQnzNgoQymxpTIThmwUIZTY0pkJwzYKGCQ34b0N2NKZCQzYJJgIAAEigWG9khe+jAPDBk2Gm1.1WETAACjCyqKQ34b0N2NKZCQzYJHAgAASVAWG8he+jAPDBkWomU.DQEDdjSmQkM2CS4CxpTISGbBJIFwb6DcAACWoDYNxe+jAPDBj0Ekz.DQEDdYVkFcG+g33BbBu+jAPDBizEiy.BpDchuAAH3wDIN5BulyQA7fgBU6IAPG4ATAPDBh4HnR.DQNGAUBiaPp1.NADQNGAUBiXjp0.GgNGAUBh1qnz.FBiAIAUBi5pqV.DQBiAIAUBiVpp0.EYPmp3xACeI+agACeIAABSWNKZCQM2CkqAIAUBh6Lp1.aEYPmp3xACZCPmoAAmQqqAIAUBh1lp0.BsYPkp3xACbC+KgACbDGT4Kd8QAmwsr4KdxACIg8N+G4AAIiCIAUBhRilz.GbY2SGBABwBiWpqV.GszIb43RuYbmBABwBh2Gm0.zIb43RuxpTISBmwUlhu4YkAABh2Gm1.DRmQ3xujdVhuYkAABhWomU.DR8FO4gBGwcb43AABGwTgbuDdlkAABg4Clz.Nts2SDACBwBiWpqV.02EN8bo3MNzACBwBh2Gm0.BsIb43RuxpTISBmwUlhu4MBIABh2Gm1.BpsIb43Ruqw3MBIABhWomU.Ztgo9wBpwBiyDp1.2syG+N0bsN1DgBpwBiWGm1.MzIb7jdG5huoUABwBh5Gm1.wQ3eN0bthuoEBYABh0mm1.GZDfG6N2NKZCQGbBVFhuoFYAABh2Gm1.DXxFAAFUSpDfG6N9WG6jQAABhWomV.Br4lAAFOHlfBTuIARiBxvjcAAEYgTgbuDcAABMIHQAABg4Cl0.BsiinRAB5pACw3YbjCgAB5pACASChz.BtsBQQD0kABi4OpV.3CRQAArLRDfG6NzDdRQNBBwBi2Gm1",
  "QkxpTISUzYKomNKZCQGbBVEQ3xujfWG6h6AFIWDBj2omV.EYPkpx8QArL4igACsxk+CnHxACs6p0QAecQAsN2G4AACawIAAecQAqHoCwWDBjSCh1.BsJUAAJsL5Rgp3xACbCAAAmwxk+CnfEAJsL4KdxACPQON8bgAAj0CcDdwbgAAJtAnoCwWDBi5il0.NhKgABOhfKMFO+IAToaV8FO4gBH4HG+NwAAR+BcG/Dd4WwWDBh3ilz.MAI4JAABh2pp1.02Y34buG/Dc4JAABhYil0.zGG4AAPPYAbBvYN1GgAABhSCh1.FEdJAJAABhaJp1.DQ1JAABg1pp0.DYHgeAABhYuqV.GmweAABg3qo0.GG4AAPQoAbBvYN3AOAABhSCh1.bAAAKItAAAChC8AAABg6Ko1.03qGUAVqo0.2Z434buG/DddcBhYABixil1.b0+JQABREF2wBYABiVqo1.Rg+SnHxACsviKAAKzGT4KcfEAKzo2wBYABh2FqV.2b4KdxACLYDjfhu+G/DduIOBYABiZCl1.9aMHyU58QAowg8gBYABh3LpV.hIoAAVl8owU4+IAVnYwfRTnxAClCPoUAAUodUgBYABhXsqV.bGD5Kc+IAU4XxKAAKcMZPgpz4gBTh5Qgb8N9BvYABg0FmU.NAIG7hvoN7BvYABg0Ekz.G22BQADXSUBi3qqV.DTbDXSUBiWKn0.DM+CncQAjSAuDfG4AAI0gLg3cG7U4ANd4Bi5il1.GszYbtYN7Bu4ANd4BiSCh0.2G4AABTFYN7BvYAgNd4BiyCh1.CiL1nwU7iAEbwFwb43AABG8BcG7g3AAAKEOgANd4BiaCl1.G6tnwU7iAEcQHhvjcAAEcQHhvw3Zdd4Bh4il0.ww3Owb2Dd9ALKNd4BjyCh1.G9b4KdxACOoDw3xu+G/DdvIAKNd4BjZCl1.BCRQAArL5Rgpx8QArOxg+inPiAFMR9CgACmJIAKNd4Bi3sqV",
  "2MHyU58QAoQviUAAUIYyfBTnxAChCSkN8bo3MNzABrgBh2omU.bGzaeDRgIUBjWpqV.BrbAgbq+DfQb+DRgIUBizFm0.Bj4b43fDfhuxP4NGDgBjYil1.1sCBuAAAUIeG+g3l4NGDgBizFm1.NBTogA9cgBYb6gAB65ADYN7Bv4NGDgBiSCh0.Btj4KdxACIUA43xuAACIUA8N+G9ngtoABiRil1.Bs+IoAArLQgbgAAFOHwb6DezwCAIUBizFm1.Bs+G+N3w34b7Z4PBDgBi4il1.B8RQABWWqdEAHsEALDdUAAPYIAbBvYN7PAIDgBiSCh1.NfEoAAowspDdRcbo3AAAJrAsN/AIDgBh4ImU.BCSgABSXyjBTnxACkgAAFJjJ8FOfEAKSQ3AAAKODjdG4AABNoFhuIADgBhaImV.NhJQAAoi+UYKc+IAURVIbyLjdG4AABN4FhuIADgBhXomU.DQCBu4b6DdUFsG7gBg0Ekz.Ntj4KdxACJUA43xuAACJUA8N+G+ig9YABiRil1.4SKAAFZaIb8NwAAE0TBvooBR4UBi2Gm1.CEigABVEqIb7w3RuxpTISDNgncCAAAniYN9FAKAUBiaGm1.Ns+CncQAibAON8bgAAibAPDfhvukgXYABiZil1.hIoAAVlpTogA9pgBYbsN1QAA9pgBsG9g30UBYABhyCh1.J0jB8lMa4pkJ/7sFZnR8WNKZCdWbBWZ0jJ8FMa4pkJ/7sFZnRjSmQnBmwVkhvjdG7GlMhIM2CfQIAACdCw39ogAABh2Gm1.BsYPkpx8QAqi+IoAAqjGT4KcfEAKoqkN8bo3Y0pkJBmwT4QAAE/gWG+ggAABhWomV.BoBA3Y0pkJBmwTBAWNKZCQZsExB4b6DcAABOUBsG4gAABg0Ek0.aAQNzFDBeG+g3nBbBuATEiz.0huQ3fBTuIARTgEAAPhQBkG8g3S5IAcMoAKnRAB7dACAYHnS.GgAB8OAKN0bqQKoN1BulylgBwzgAgAB7fACAXnlR.DSG5DcAAPiQBEG4g3S5IAcNIAKnRAB7hACAVnnQ.GxYCo3RvQ3obpcpYAcNYALjAKAVnlP.NttsWeGyrqxmoZAdTBoWFp1.G3lG4yGQX28OG8AHZBu8b0N23sJAD0TBvZ4bKuvGoZAdTBn5omV.GtsKNxkPgvt4cOIAMg3fDdQbtvBAD8TBv4bKuvGoZAdTBnWIn0.BrbyjcZDIL7eHDmADIN3jehu29hIAeQmDcbKuvGoZAdTBm3omT.NtuQbvG9DdtmDdyQhsq68ahkB5Bn3omV",
  "DRmTAEATREDCWAABiaFp1.0ZkwBAE8TCWAABh5Fp0.DTSBufg3JRgbiWAABhTEiz.NN0Nwwb2AABg4mmy.M2FG4yHwX28OH8AEUG7GDeRbTgBwBi4on1.GbyjcZDIL7eHECAC5Bu8b0N9a8pkMLFgkiYN5FteAABiUFmV.DWDFteAABh0kp0.BrBm9eAABhWEkz.GsqQbvG9Ddswb+AABg3mmy.DMDhgqGgABi4tp1.DXKAACXCwMEwAABh4wpU.BsAACWKQbvhuoN22YN7GPoAABiWIn1.GtseSABIhSDd43obtswbmPoAABh3omU.ByngAAUlgUExQAABiZRp1.GtVgExQAABh5xpU.BSZTwAAKMLlPAAApiBwxQAABh4sp1.BqtK2AxQAABhYtpU.aAABIwQAAJaCx5IAEjBBQAABg5Qoz.aovigAYMoy.BrCjcZD4L7eHE6ACeUbjIZBfbw4nQAQAXLoR.225Bu8b0N2MG9lJLDIADBj0FmV.aSDd0N2YN1JLDIADBjYmm0.G23IN8b0N2MG9lFAfSADBj0FmV.GAAAKItkG7xvQ3Zg3sooDIADBjaGm1.NbVIN3jehuzBuooDIADBi3mm0.GjAoDIADBiYwpT.a2wDIADBh4Noy.CSFUxo3SMh8F/+8SkwaEB0B4Bi6PpV.BpJCqY0bpGQ+C//eJIgaEB0B4Bi3tpU.DSIG/g3KBuEB0B4BiUFmT.DUkKpjRuiZD4L/94kQtw3UG4YNx0B4Bh4Iny.b0ICoDgBi6Ek1",
  "GgDsIg4DgBiyDk0.1uQb43obgAAJYjBuIg4DgBiWomT.NZ8N1BuDBu4DgBhYIny.G2SQqmNG6JkPgv/3iTDIN2N6G4wbyURWngABjUmm1.DW0g3Y3obgAASoRg3URWngABi0omU.pKSFUxo3TMh8F/+8ScECwRWngABi3tp1.DVQJAEASkERWngABiWFpU.0khVMaN0TIfBf/vErBSQqmNG6JkPgv/3iRgpIVTGjdEyHwX/7xJh4bqDcGDdWngABh4Inz.GgIG9Kovg30UYG/gABgzEiy.a0KHgABg3roR.25Buxujcw3cAKCjTBi6Gm1.GwAARRkG5w3UG+vBAD4wEwbiaAAMDBiZon1.Gm2kG+N6G4wb6AAMDBh2Gm0.BrYAAIkMg3OG6g3eCAHzgJg3MDBhUFnz.G3IN2N6G4AACchg3EOoAADBiXomV.GiQoAADBh6Jp1.BoAoAADBhWpp0.GhjxIAEyESjBgykkz.bcg3xujcw3kWAGwaCBjXmm1.DQBYAbB4BiUkp0.2wBGgLB4BiXtqV.DTaQbq8N1BuMG+gLB4Bh2In0.aAZbB4BhSDkz.FngAPHhiSDk1.a2AACPgyDcAABNHhuoNzwQA/0BsG/gAPHhh2on0.kAFB4Bh5pqV.aAAAEzBAAAKI+8AB4Bh6Ek1.GgAAAE1B18AB4BhXkk0.GiliBv4NygbvYSAHhQD4Bg0FmT.22ARoBRrgBi3uqV.NtkG+N6G4wbiDABrgBiWomV.GmwAARaBkG/DdQbmPEgATxeCAHiwCYNzABrgBh2In0",
  "2AACLwMg3Y8JAApPDdQbmPEgATIXggB40AmDexxLhWQoIUBlWIn1.NNsekACMQMg3VxvQ3AAAJsL2EgB48AmDdxLhWQoIUBk3omU.0AMLLhWQoIUBkSDkz.25BvjehuAAATkwb6G8lwrId4UBl2Gm1.BtyDfG9DcewkAPKgEwb6G8lwrLzgUBl3omV.G2kG7G9Dc9hIAeXAJg3sQ3kuFZDgUBl0omV.a21ZBvrjehuAAAmQmDfQ3kuFZDgUBlUmm1.aBMAQBNoE3kuFZDgUBk3lp0.Ukx4SABSSYAgCbwPkuFZDgUBkaFp1.0KiYAgCcQPkuFZDgUBkWFp0.GhjxIAE9BCBuIui+DeYUYG8uFZDgUBjzEiz.GgAAiKAgAAjiAmPSABEUBEuFZDgUBj4roS.0cFzBQFZDgUBi2LoR.N4b43xucG7gUBhXClw.MGOOULAABiVkk1.Bo2wOULAABh4NpU.bA7WILAABiYrp1.DTeNkVmhh68AsQbvhvQ3awb2ILAABh0FmU.BsINz4biwbySYLAABiYIn1.GHoAABREwAAChDJoLAABh6Rp1.DWHqbLoLAABhYsp0.BoPGyKzQw9uAbAABg1loz.GAAATkSBu21gbiSKSAABiTEi1.a24biwbyKSAABh4In0.DbbbM54SAABh5QqV.DWVYx4SAABhYPpU.NgAAE2ECBuzWBupoBYABhzEi1.DhvQ3LBupYBoABh3mm1.2aIN3w3obt2DdRwQAABh5Gm1.BoQbq68NxYN1JAAABhYIn1.1gysAABMwZAAABg5ro0.BrBqKAWLoz",
  "BoHgABg3uoS.CSAAEpSY9kACUg4YZgwDgBjYOpV.D0wOWAwDgBiZwpV.bCDfhvQ3bYN3LBpoABiXmm1.b4b0NywbuSCLAABiZGm1.BKbAAArOlRBvw3obtbBu5YLAABh2Gm1.0DfFYoYfZAJ42RWaGH2QDYLAABhVlo0.CSAAEuFJj2QAJcIOGH4AABiYOpV.DAAAkILfDdQbiwbuKOSAABiZIn1.M2MGHoSAABiZwpV.PSuow5oSAABh4NpV.BoDLoSAABhWLo0.BtgMMwGAABiZwpV.DTpWBwwGAABh4NpV.DHhIAFMQAAApjoAABQQXHAAABhaLo1.DQx4SABQhCUxXAAABg1po0.BoAACQQJjyQAJBAgAZOoT.aGFAAXMoS.GuG/DfhuARilx.DYcdY0IAUBjYlp1.MzThg0IAUBi4pp1.DTMBg0IAUBiYNpU.GsKNyjIfFf7w5YwATyjcoyGRX+8OWMAE0IAUBh1qoz.BtjEG+N6G4wb2kHHASUBjTFm1.NBIG/g3KBukHHASUBi0FmU.2xiDd43obswb20s4IAUBjTFm1.NbyjcZDIL7eHLWAC3Q3Bg30s4IAUBi5ImU.GDCBu/Buxgb2kHPAEUBjTEi1.GAAAUReUbjIZBfbw5bwAWIN3jehvoAABQhGDe0g4IAUBi6ImV.GvV5RuMhkF9vDlxABYg3eN6G7KMG8g4IAUBiUomU.DQRQ4IAUBh3roz.bbCDfG9DcYN1BASGwSUBj3mm1",
  "G2CDfcbqDcYN1BMmQ9rB4Bk2In1.MeJAAni1IG/g3KBu9hIAeHgCoJkyHcB4BkUFmV.bbYUbjIfBfbw5ewARBvjdQbmPBIAFZeCAHiIAmDdQTJkOIFABkWIn1.Btt5RuMhkF9vDl9ABEG+43oblXsJADxMATBuoJkyHtYABkXomV.DYAACdCwo3GQ+C+3hy/gAiDdvG6g3Y8EgAVxeCAHioAmDdQTHGQ7gABkUon1.b1jxIAE+F5RuMhkF9vDmBABVEG+uN6G5K9hIAeLgCYN1BMmQ7gABj0omV.BoAABMQTHiQAJiCAAAmECBMmQ7gABjZro0.BoxQwomQ7gABiWLoz.DTCjcZD4L7eHMOACeUbjIZBfbw5hwAQ7gABhXLoS.bDHpIBYABhyDk1.a2BIBYABhYPp0.GzMHABYABhZwqV.BoqBYABg4Op0.MbiOACAAXiYPp1.ZoEgBoABhYOp1.BoxvQ3DBvoABg3mm0.2wg3eN6G7GDcQxAAABh0FmV.NHjehuGDcxAAABhZmm0.2YNFAAABhZqqV.GioFAAABg4Pp0.DZjJBAAABhXqqV.xuDBu4fgAABh5omV.0HDAAABhYOp1.KEO6gsAAABg4Mp1.BrKCDcxZFxuDBuAYIn0.NAAAEhgQAXuoT.FCAAE5UY8yABOaIAASKBEgHgABhYOqV.aBYIHgABh5wqV.GgQbvG9Ddswbq4oHgABiXmm1.BpqA4oHgABh4MqV.2dMAABUh1Y8EgAVkGgHgABhaQp1.DQAABOhMeJAAnQgAASeBHgABg5uoU",
  "NOUAABKIEXYdwIyABj3MoT.2YXG4AAQUgHG+Nzg3AABF8BdwIyABi4ily.3G4AAQVgHG+N3DeEFdwIyABi4Clx.NEG4g3EG60CpBuIyABh1HnQ.ZjGvGaAABiUlqV.axm/GaAABh3Ek0.aOQbvG9DdswbmaAABhXmmz.srhvE2Cj7rx62AK3lcNphIZBR//49bAEKaAlgABiWqoV.0FNDXgABiXqoV.GqgpoaAABh2KoV.BoAABMhMeJAAmQhoaAABhZxpU.aZQaAABg4spT.NMKNxkPivt4c54AJ5RuMhkV9vDnPABaAABg3Loy.BtnIN3jehvCLRvKpZDCQxLj//+SkYN3ODhwABiUFmV.ayERlUsgmpcfbrySMItG8qlkMJDEuP//5JEODhwABh3Ek0.DQzhwABhVDoT.DbEG543objwQA9tAEwb+cFLCjgBjYon1.NmnBuGBv5wUsaABizEi1.BrZsQbvG9DdmDdwUsaABiTFm0.YKODgBwBiYtpV.2G+KxQw91AEeDdQb2DdRw8BoCBizEi1.DVQo4eAABh3Ek1.1jJWYAACfC4eAABhZqoU.NY2Yi+AABg2KoT.1IoeAABg3roy.BCLRsKpZDCQ9Lj//+SsGERlUsgmpcfbryVgwi0byqWQwkMS4///krBQiNSyCS4+nTkrBGCASAA1iXEk1.DQwrlGQ+G7g56wASuU2Exg56wAXlcoyGQ3cHPWAC5UBhBz1gAiASAA1h1DoU.BCLRsKpZDCQ9Lj//+SxQi0byqWQwkMS4///ksQZoFgABh3Ek1.GhZXDeJsFH3Xj4UAVvK4bTCQyCj//x8KAIroFgABhWqoU.whEZVLIJqXH268kwgZIHgABh3Ek1.0KhIHgABhXqoU.UkAAApix4SABSQAAAUYZAAABg6KoV",
  "aFSUUtgYBgUBiWKoU.BoAACRggAASWBMeSABIwQYBgUBh5Loz.DSitCgYBgUBh2Loy.1w3xvjc4NxgUBhXClx.YwaQQAABh0kqV.GgNuQQAABhWEk0.0AQAABg4vpT.WVw6CbBR268gSArK4cxNgo7deQJAVlcOQmwUduvIEgJZXDeJsFH3Xj5sAVvK4bTCQyCj//x82AKyuGJsFHbLyBICVymwmMHQKAC4JIABBiWqoV.Bq2FcOhhIfBR//8gWAtWwrhzMJD4KP//kCwFq2FcORhIfBR//8gWAtathXDMJD4KP+/kCwEc1oABBiXqoV.aqFLAAABhWKoV.NAAAJkJjxIAEyELAAABg5xpU.BplAAYspT.BphRuMh8V9vDoPABPKNxkMivt4dB4AIAXLoy.DRsKpcjCQ+Lj//5BUBNDuAABhXuoy.ZgyRzxwABi4upV.b4b0NywbmWKOAABiZGm1.Bq6wGCDxwABiZxpV.DQK5TYTGDoZABCDxwABh1DoU.srh0E2Cjt15B8BCyuG8TYKPuvH2IAreVw2mEhkFH//j7EAWiC1gABh2qoU.athXDoYSHwUf//IQgI0CB3gABh3qoU.pIAABRFjwkACkgAABTEwQOAABh6KoV.BoV1CUQOAABhWKoU.GgAAJGCY8kACRggAASUEOAABg5Ooz.NKKcUOAABg3Moy.N5RuMhkV9vDonABbEG7xvQ3bMG5iigoAUBi0FmV.NMKNxkPivt4dFIAI6G4MG6igoAUBiZIn0.Ukx4SABSQWAoAUBh6RpV.aKgWAoAUBh4spU.GiyuG8TYKPuvH4oAreVw2mEhkFH//j8UAQoAUBhWqoT.NsxBu8b0N2zBv6TRIAUBi0FmV.Gg6G7GDeTRIAUBiZGm0.DAAACkpIVbGuHMwkPgo8//5SWzOBIAUBh6RpV",
  "NYq2YTR3gABiYspU.DRlDR3gABh3qoT.DdDcMG6gjqOAABi5Gm1.3oAABPhEG7xvQ3bMG6ghyOAABi3mm1.DVQKCaOAABiYspV.GgAACZCAAAmYLHiQAJkICaOAABh5qoU.GjKooaOAABhWKoT.0wo3GQ+K+3h0igAnlG4yGRX28OkUAEOAABg3Loy.jVsK4cjCQ+Cj//8iWApQAASkwZ5q3gABi1ppV.GiNWwrhyMJD4KP//yJoCB5q3gABiXqoU.TAkhlUuYmxcf268pImBJMGV6lzE2Lj//XlJAxSdWAABi4LpV.0VMeEgAURBSdWAABiZKoU.BSQAABTEx4SABTEQkMqlzE2Lj7deSYfNWAABh6KoV.aVEoQkMqlzE2Lj7deSofNWAABh2KoU.NLKobxNi4+68f0gCt5VDaYSGRcf/+P6QBIgIAiuAtWAABhXNoz.DSgAAkIIDPJeAABiWLpV.aYEJNGwqlzMJD4uP//5IwfJeAABh2qoU.DWoAAElBIgIAi6ApeAABhXuoz.RaphRugZD5L/7xF8BlAABJwQKOPIAABiXrpV.Box4JAArIKKTIAABiYLpV.1WUAAErBAp5IAABh2LpV.GgAAEyEAABPhY8SABMhAAAloJEBAEZQF5IAABhZuo0.aZRFAAAl4JEBAEZwFIAABg3Moz.aEK4b43xucG4IKAXCly.GiDcQbiDcAAIKwDWCyDcAVnnR.2ZtQ3Mw45JAZhQBkWKoV.awDjkkByABjYvpU.pIx4SABSQO0kByABi6RpV.aVAO0kByABi4spU.BpjcAAEWHG+N3Bu0kByABiYilz.0wo3GQ+K+3h05gAnlG4yGRX28OnMAEkByABh3Loy.DMDHJEJByABj5Np1",
  "BobDZWDgABiXNo0.GmMWDgABhYLpT.YCSfFDgABi4Mp1.mixtSSoDgABiaLpV.DQAACeLGSoDgABh1lpU.GkphRuUZD4L/eHUCACeUblGQyC/3h1AgAjgABg1qoT.bBBuY3objBu4B4BwBh0Fn1.DHgkACstHAHAABhXEk1.BoK5sYjB1DgAnAABg3Do0.DAWAABhXEk1.aFlUN4mxcfdePEIAVvKobTCQyLj//x4hACK2AABg3No0.NtmZ4DgDgBh1DoV.Bsa8G4YG/geAABhTEi1.0agAAS8EeAABg3uo0.CkgAAFCFjwkACkgAASCBAAAClCAaOo1.BoVZQAAJDAnKAXMo0.DQAAJFAuLjcAAEYgcb43ODcAZClz.GnC43AABGYHG+N3DcAYCly.LK4dBNgo7deQvgEsrhyE2Cjt15C+ARrK4YmwUdsvIXwCVymwmMHU2ACbmWWwgYDBBlWqoV.DWSG+lE0BgUBk2KoV.aAG+lE0BgUBkYvp0.CkjHhIAFJBelE0BgUBj6Rp1.BpUBelE0BgUBj4sp0.aMKNxkPivt4dUoAJ5RuMhkV9vDqlABFE0BgUBi3Loz.wrlGQ+G7g6pwATyuUZDIbuDqnABAgJRBoYBANkVDoV.BogJZCgYBANkXqoV.DQqICXwBgUBjWKoV.0DfNYoYeQwAnjZNZoYeQwAiXwBgUBi1lp0.YVyjIfDdwdV4AJXKbCYwdV4ALyuUZDIbuDqvABcqAwg6rwATAog0MDg1j1DoV.NMeXwBgUBjWqoV.DRGeAACfCa+XwBgUBi2Lp0.srhvE2Cj7rx5LACW4bxQUedOPJYAdTAshQMDg1j3qoV",
  "NTOUXsdJAFV/ABCWQYAAUBh2KoV.BjwkACmMZ4AAJqCAAAKY6AAAUodAAAUBhaLp1.GhjwkAChDGeAACbgiXlUBg1pp0.BsZYAAJyDIvDcAAEVwHhvw3UBgxilz.DaaSi9lpIAqvoAIMtQ8oABBjXNpV.Bowo3KMh8F/vDrBABPKNyjIZBf7w6wQAS1DzgABiVqoU.GGMk4ioOAABjVJoV.GPBIAFZaCTmoOAABi4tp1.0CRuoOAABi4vp1.GlQJWoOAABiYsp1.GmXG4AAIygON8bnBuAAAnw2oOAABh4il0.Bowo3GQ+K+3h1mgAnlG4yGRX28Os0AEOAABg3Loz.2DwkhjgABi4upV.DRvG9DcMG4khjgABiYmm0.4yYAAKSwOCaDgABiYupV.NGqwCaDgABh5Oo0.pJuMsAAE2EkAQBL4E54DgABh3NpV.aVNgAAJ0JKMBAEgQF4DgABhXNo0.Ukb5rFDDziAE8bJrNDDziAFYkDgABh1lp1.FEYzwAATEE1o4DgABh2Lp1.FMWPBIAFZjPAABMwWqlADgABhVpp1.NJRhRuUZD4L/eHXCACeUblGQyC/3h1wgAjgABg1qoU.G22xtokxZYABi6Lp1.BbyuG0wkMgo//8eewAhokxsgABi2KoV.1VjehuNEmHAABiZImV.Y8EgAVlo0aHAABh4upV.GiubGIwddYAKUYCAJJgNgHAABhXDo1.IywAATCBJAEASVATgWAABhYupV.GN6G4MG+ibeAABiZImV.DQjIwAAVx0KeAABh4upV.NagAAJnAkowEASbARgeAABhXuo1.BpKx4JAArIAACaQJKMBAEnQFlMAAABg5Oo1",
  "bGWAACawIAACawLi43AABEiAcb43ODcAABPYHWj8KyHDTCBl5il0.2MsAAE2gWhcbgAAiTAON8buG/Quj8KyHDTCBlYClz.BpDchuQ3AABEqAQAAgfgDGCyDdwQA6+wAT8KyHDTCBk4nnS.NIbkNyG5cCgABBBAEQbuCAHX6ACKyHDTCBj0nnR.DaG6GAtDehu5QwA6/wAXDTCBiTjlQ.Btg0WAFABh5wo1.BpgNuWAFABh2Ek0.02wWAFABhYKoz.1rKobxNg4+68enQAiDduDdQbnggB6dACYN1ABg0Fny.NjbNJJ7xYABi2EpV.BtbyqG0wkMg4//8eoQA6IN24N6G7b2EgB6hACYN5JPWAABiZImV.1tsJPWAABh4No0.a1lUN4mwcfdePUoARBu3BuoN23ggB6lACYN/WAABhWInz.1reVQ2mEhkHH//j1OAEQbtwb0N23sJAD1OAEwb2AABg3omS.bbEG5wbqDdmYN5SNoAABiWIn1.GttiDc4N6G7MwbyNoAABh3omU.G22INwAAJCC4N6G7SQZVLiJsHH268kIIwb+DOoAABiXomV.CiMoAAJELZp4NoAABh6NpV.DdZQAASYWwNoAABhWppU.BpJGDK9S4ibBx/+vJOCEDckgyqXETYOPt15JwdBukgyqXETYOPt15KhGBvoAABgzEiz.byseSABKQRBvIrg3DBuAYGmy.asqhvE2Dj7rx63ACt5VDaYSGQcf/+PW4AQAXNoR.bbEG7cG9DdtrymQxYsEZMG9pLG4ADBjaImV.GttiDduDehu2vKZDFiwRRMG9pLG4ADBjUFmU.DQAAI4twb0N2YN5LG4ADBi4mmz.DA2llA9SADBjykk1.BNEAAEWHRBu3BvQ3Zg30soG4ADBjZmm1.BpsAABPFgsoG4ADBi5Qo0.0SgAAjwiDduDehuzBuoG4ADBiXmmz.a2wG4ADBh4Noy.DbbbbNuWaDsB4BjZNqV.BrbZjWaDsB4Bi2jpU",
  "GtJCjY1S4mEh8HH//8liwNAB4BhYOoz.1gAAjILEG7g3objBv4BgzFmy.G9SADgBh6Ek1.BoA9SADgBhyDk0.GtiDdwb0NwAAEsWvKZDFiwR8EwbyADgBhWomT.NYg3SQo2NUuJhIfBx///JELcG4MG7gBg4Iny.Ntwb0N2GDe0hjSAABi4omV.BrbCDc4N6G7MG8hjSAABiUmm0.NtpIUbGqXEwkPg4///kuEQbuDehukhRsapcTCQ+Djn//lJAAAliYN5SG0AABiWGm1.NaqSFGxqlxMJD4OP//5IhEG7g3obsAACQgswbyG0AABh2omU.BoG0AABhXlpT.DpJYUMQPARzksKGIHgIL0AABhVlpU.DbaSFGxqlxMJD4OP//5JwRBucG9DcYN5K40AABiUmm1.GthBucG9DcAACUgswbq40AABh0omU.UlJCjY1S5mEh8HH//8kMClNJCjY1S4mEh8HH///KYpwAAJkJY40AABh3tp1.aqAAAJsIlSAIAkUC40AABhWFpU.bSpIUbGqXEwkPg4///kjgRBukhRsapcTCQ+Dj//+S8FJCjY1S4mEh8HH//8k4Lg3Bg30AABg4Inz.BoCBvIoQug3SFGBuATEiy.G7CgAXuoR.BtiDc4N6G4wbiGAhQMDBjaGm1.BsAAEURBuODdQb68EAPeoATBuIIYOAMDBjZon1.Gm2EG7g3objBuIYOAMDBi2Gm0.NbAABEhEG44N1Bu8EAPfIATBuYOAMDBiUFnz.G22xoowEGwWDBkXtqV.BptiDdwb0NzBuowEGwWDBj3mm0.DbYBCjAywWDBj3tqV.abYg3VcG6g3MG6jAywWDBjWIn0.DYAAImCINwAACkuDdQbseJAAmwvBAD4GAEwb2KMPAWDBjWon1.BrZVIG7wNygbqMPAWDBi0FmU.BttsCFGBigQDBj3lqV.BptiDdwbqDcx4SABREYN1GBigQDBjWIn0.2xBux4SABSXBuoNzHhIAFMRg3sUYGOADBjWIn1",
  "DTbEG6rg3obiUYN9AOADBh3omU.BsAAEfBEG4AABSXBuoN2PEgATcFjwkACjC8EAPh4ATBvYoAADBh2on1.DTbHpAAiECqIN3BvQ3AAATkGlewkAPiIATBuoAADBhWomU.BoY8SABOwVijBgykkz.NsARoAwd4Bi4PqV.NNsQbuDdQbjBvoAwd4BiWIn0.NgAAikCINwAACkuDdQbnggB8ZACYN7BAAd4BiWon1.GmyqQN3gblA3ewkAPjYARAAd4Bh0FmU.0Bld4BhSDkz.G2zDQzANB4Bi5qqV.NvZwAAjWAgCDANB4BiaNp1.Nbc4AARtAQDANB4Bh3tp0.DcYAARqBYFPB6APHhjYOo1.G3rYFBAAPHhiZQo1.DVHkAB4BiZkk1.BOmAAArOgAAAJyCqoIAB4Bh3kk1.NbAABHcBZRBu4N6G4AABMQTBuIAB4BhZmm0.DWwAAR5ARBu4N6G4xTBv4Bg3mmz.DbbARoBRrgBi3qqV.bY9IAEQwHRBu4N6G4wbiDABrgBiWomV.abAABEUBEG7g3UG5jxIAE8XggB81ACYNzABrgBh2In0.BsAAERwEQbseEgAUlwbqDcx4kACZC8EAPm4ATBvYIADgBh2In1.Bptj0gARJARBuq4N6G4AABNhewkAPnIATBuIADgBhXomU.DQCQrgBgyDkz.BtiDc4N1BuLBu5ogA8Hhi2In1.CdCkanBEYVnW2PSABE8BEG5wb0NxYN1AgA8HhiXomV.NAQbqG4gA8Hhh0mm0.Ngg3ODehuAAAUm30EAAHhi6Gm1.aG0EAAHhiZpqV.aA0EAAHhh2pqV.0BKEAAHhhSDk0.Bttj0gARbARBu3BvQ3Z7CQA+lgBMG+iiwHgBiXomV",
  "0ZmiKbgJCnhkWkk0.G2INxwbqDcMG+iS4BwinhkaIn1.NsQbnBuoNx4IAfUQAmDf26JLgJCnhk2In1.GtsekACMYCINzg3obqnsJAD6mAEwb6aJLgJCnhkXomV.aGPBIAFcWoAAApQ6JLgJCnhj2kk1.NjJgAAowsoINzg3ob6JLgJCnhj0mm0.GwAARRgEQbuDehuGDfTRJkP4Cnhk3mm1.bAABFKAdEG5wb0NwAACiIwb6aJIh4CnhkaGm1.aGoAABMsBaJIh4Cnhj3kk0.CkgAAChCx4SABSQAACZoCAAAUcHRJEACnhjaEk1.BoVMoAABM8BkXRJEACnhjWEk0.0MeJAAnUCEDdIWoXQbogowNxJEACnhizEiz.0AAEdQEAAEV4BY9IAEdQEJEACnhiYuoS.buCsQKCnhhXMoR.GDQw5QHgBi4sqV.DRhRuUZD4r/eHeqACeUblGQyK/3h3qgAgw5QHgBiVqo0.DWFHQyHxXdvELIBDQY3wHgBiXro0.FJMeEgAUkAAAoiNDGgHgBiaLo1.GhVqDGgHgBh2Lo0.NAg3cN6G+gHgBhUmmz.NAQN3g30G/gBgzEiy.GMGGeoAABiYkp1.NDYGeoAABh3NoU.NNYUcjIfFd28QzgE15RyMhkV3bxDOAQcorChiGcA+oAABhZLoz.GAzR/KAABi4sqV.0ZjR/KAABiVqo0.J4mYAABSQ6RWFDENoBGaOoAABiaLo1.NAAAJkJmqaOoAABh1lo0.MKNyjIfFf7w77wATyjcoyGRX+8O+8AEKKPKAABiVqo1.CdCZ6KKNADgBiVlo1.NZVDeJsHH3Xj8SAFbyqG0wkMg4//8fiQAhXNhEYO/MAFRRI1oABi3NoV.ChC0Qb8N6G5UwbqKHBoABiXmm1",
  "CjC0QbseCQAKzw3obgAASkHUwbqKFAAHhiYGm1.GgAAJqCKUKFAAHhh5ppU.1xQFAAHhhWppT.aHinhgyDky.GsKOZkPiu7eIAIAtYUcjIfFd28QAQBMKNxkPivt4d/4AJRvbFao4flQAmsKMyHxXcvEAEARvisUMPyoAWsKMhkPiu7eIAIAuLJAGJNjXroz.DbBBvw3obmG6ilgkbB4Bj3mm1.DYEG+8N1BuYbqKWC7B4BjWIn1.G2EG+8N1Bu3ggB+bACw3UUcwOB4BjWon1.1jxIAEyEqkDc4G5QN3sJAD86AFRSwOB4Bi0FmV.bBBvw3obtsN1FBkFqFABj2Gm1.BvWEG/DdQbmPBIAFUXggB+hACw3UUsFqFABjWIn1.NsIN94bqDcx4JAAri8EAP0YAWG6ilgEFABi5In1.2AAAmIIQbseCQAKzw3UG48EAP0oAWG6ijmBwABi2In1.DesIN1eG9DcyvYSAH6cALDdRSwXYABi3omV.G1WPEgATUFog314b0N6V7CQA/UgBYbqKWBwABiUomV.NAAAE3BMeJAAm4IKWBwABh5ro0.DSRQWBwABhWLoz.BoVzYRGDgMgARwABg3DoS.DMEMbo4ADBjSkk1.wgbn4Nygb6MDcQxulgABizEi1.0WVQ3ibBx914/agBW8qhtMJDIOP//H7UAIAABLExulgABiXNoU.wxsQxsngABi2Ek1.0VAxsngABiXuoU.KSAAAUxY8JAApIAAAlQmNkAABh6OoV.aKkoAAAlwmNkAABh3MoU.BorlNlMYOBSABNkAABhVDpT.NjNsTQ0ngABi1qo1.DQDQ0ngABiXuoU.pJjwkACkgAACTg6GkAABh6OoV.BoVAAACUg6GkAABh3MoU.sqhvE2Dj7rx/JACt5VDaYSGQcf/+P5IAQAACVgqCGlgABiXNoV.BoKCEngABiXuoV",
  "NVAAAEvBUlz7WwaDXhlXMoV.NEkAAJBAkoAABMQZAEAS6Blz7WwaDXhk5jpU.NEkAAJDAjFkAQBL4H7WwaDXhj2jpT.BpQrDdTkQAgfgCw3YbgAAjaAggtg3WwaDXhiyChy.3hvw34bnBveC6DXhh1Clx.Bttg0NQBRrgBjaPp1.GttgNQBRrgBi3rp0.BrbIb8N1BuGDdRrgBh2Inz.bZsAgZABrgBi5sqV.a22AZABrgBiWsp0.Gm9SG/DdQbjBvrgBhWomT.2wPAAwd4BiXuqV.aNkN+G6g3GDcwd4Bh2In0.Ng0AAd4Bh2FqV.0KhA3OBu0Dd7CQA/0gBd4BhUFmU.NeUdDIZJd28QVwBa8o5mQyS7t4grgC15RxMhkl3bxBXAFryjgZDJLu3iCuAJ5RtMhklu3h/rAC8o3KMhkl/vDgqgAXjZJZoYf6wAteUZDIZJd28QVwBU16wAGJNj2LpU.pLYhuAAAnQ8N1BuewkAP9oATBvY4ADgBh5omV.GtkN2PEgAT4XDdQbmPCQAKYjBu4ADgBhYIn0.BjwkACkseEgAUxbIbseJAAmIPDdQbmPCQAKELwQA/4gBMG+gADgBhWIn1.DVSVshuAAAmYPDdQbmV7CQA/5gBMG7gBg3omU.BoY8SABNQQgbqKcDdoG7gBgzFmz.G2wNHANB4BiZrqV.NvWAoANB4Bh6Np1.DW2wNB4BhXtp0.EqYAAFDBNkADYABiWFqV.GgAAFFBbIb8N1BuAAAKIteUyGCxYJsJg3kADYABh3omV.DbIb7w3UG54IAeAIAJg32QBoABh2on1.GgAAFJBbVIb8N1BuAAAKEL2EgB4BgAmDeQBoABhZomV.DWvKZDAsWClggQNwAAExBZfBvoABgzEi0.Bpshvw3UG4xTBvoABg3mmz.BssqhvE2Dj7rx4EgAkN3w3UG5vBADwJABMG8gFgABhWIn1.DWy3lUNphIZBx//48CwASG74bqDc3sJADwLABMG9gABg3omU",
  "NMhu+G6g3DBvosAHhh4Gmz.GPCQAKFAgAAChQJRwXAAHhi1qpV.2wFLXIAPHhjYrpV.DeseEgAUSBCrXlMhgWLBRIEo5IAPHhi4LpV.NeUyGBYsFFgRjwSABWQgbgAAJhA74N1HJAAHhiTEi1.1CLAACbCAAAmwgAAJiCQ3Y8SABMQeG6g3GVyyCalR268hBgCAAAmMCYN3JAAHhh5mm0.NQiwAAnQ0pikN+G6g3GVyyCalR268hCgCUKYN5AAHhhWGmz.GnDfhvw3cG/hg1Cly.CNMAAExIBRo15TIZrFgmJAMaMfpAAmJAKNCvaZDNYsExIBWEOUSAA1jYrqV.Bpw34b8Nzg3CNBwABh1Cl0.NBXNhEYOEWABNBwABhXDoT.4b8N+G5wbuNcoAABiVCl1.DQVymzmMHCPAAtcoAABh1Dp0.B8N+G/Dc4Nwgz+oAABi1Cl1.NAEGcoAABiYJpV.EJsAAJsOgAACmJQcoAABh6Dp1.0ITYAAToRKcoAABhWjp0.2EWAAE+HlYbqciAEJsAWG7DcAABJQbBuoAABgyChz.DRo2FcshhIelR//8hOgCMrlkE1Kjt15CdAFo3lcshhIYlR//8hOgCOKAVEky.EGVS6CbBx7deRfASDKpcxNg49uvIvgIgyqXETYOPbryL4CsqhvE2Dj7rx4ZgAsQZVLE2Dj2y8i+AtrpIRQA9hBkXNoV.aRo3lUuJhIZBx//+RhAWNuLYKjcAD6Bk4uoV.aVY24tgycAD6BkXMoV.GgFsEQAD6BjZPp0.pIx4SABSQ4IEQAD6BjaSp1.0VAIEQAD6Bi5Mp0.GjCjcoyHyX+8OFSABPKNyjIZJf7w4VIAEEQAD6BiVqpT.NGwrlzMJD5KP//kK0ARokQAD6BiXqpT.22Q3ODehuGDdQwIA0I8jBkYIn1.W8qhtMJDIuP//HiKACEN9cG9DdQxYwAI8jBkUomV.20Q3VcG9DcYN1DHgAI8jBj4Gm1.MeCQAKy0oYEAA8jBjSkk1.ChhwASfXhjyDk1",
  "CuqWAASUBiXkk1.1UMAAIUBiSDk1.DHgkACqIQN9V0G5KMDdRQAAUBhzEi1.NAAAEzBMeJAAmYIAACaghQAAUBhZqpU.0UU4oUBg2KpT.GwOeOkcAHhjYsp1.DTMeOkcAHhi1qpU.ZgUFwkcAHhjZMqV.BppKN7VLgYSGOOP/2UzAWAAAURBxwkcAHhi6KpV.00lG9qlwMJDHHH/7KagL1BwkcAHhiZqpU.DTSQZVLgJsXH268lECwkcAHhh4Ooz.DSUb2qXAwkMccf/spyAsAiFkjgABi6KpV.DWwCFkjgABiYtqV.DSZGjYVS4GEh8XH//8lcDMgyqXATYuPt15K4GZGjeVS4GEhkXH//8lcCFkjgABh4Oo0.Bow3MN2G4lsG8jgABhSChz.nLYSaCDgABiXNo1.lg3qXATjjvRlAYBSUb2qXAwkMccf/soDAKRqXATjinRlAYB0kAQBLoFJ4DgABh6KpV.GiWDepcBOOO9GUCgFJRvapcDCQxxx/+ygUApGpcBOOKdGUCgEkAQBL4F4DgABhVqpU.GkrCjcZD4L7eHDbAAnlG4yGQX28OG2ABDgABg3LoT.BDdw3obsN7ESAPBYNjUmm1.aAIG7wb6DcRIA8HhiTEi0.NYAAHhh2pqV.aAqAAAkSAiJAAHhhyDk0.FcptJjBw5QAKgAQBSdcRIAABiVDqV.NoAEAURcRIAABh2jqV.NDDeJJFU9o3QMhiV//eJ6wCw3YbgAAJrA62DcRIAABhSCh0.aMKNyjIfJf7w4dYAE8o3KMhkl/vDh1gARIAABg1qpT.SI0bCqXMwkPg4///kkwGRBlUuYmwcfbrySYDIjRvKpczCQyDj//+STAQSSYkAABiZuoV.IRGAAFZ2M4JY+XyQBQ2ASM4Jl4EAUNgGcAACaMZwS15ZGQz7NgobAIwYkAABh1pp1.aCuU2Uxg4eIAFIAgCS4CYkAABhVDpU.ZXLoJslHbryHqAIsrhvE2Sj7rx5EgAreVw2mEhklH//jyJABJAEASZAd9oAABhWqpU.0bCuXQwkPko//+Q9wBNAAATYSQBAEmwFYQAABhXqpU",
  "BSQAACiLHhIAFJAAAToSQBAEnQEAAApiYUkPIcNUBkaKpV.0V1AAAT4SQBAEnwElUkPIcNUBj2KpU.BoiwiwAAmECELw34b8Nzg36FkPIcNUBjVClz.NobgAAi/ANDehvGCqDcbliUdMjIf4AvIcNUBi1nlS.aQ3IbkN4IFSDdwQA4f4AFTkQAgAQAvIcNUBi4HnR.DSG5DchuEG7ggBxAQAKnIgBABgBcNUBh1HnQ.zOaWL1gABjVlpV.BuWDr1gABjWLpV.Y8EgAVk0q5pr1gABi1ppV.NNhpr1gABiXNo0.DJjIiyuHMTYKP7deUlzSRlgABi1ppV.1mDSRlgABiXuo0.KSAAAUxY8JAApIJNNFgABiZuo1.aExkRZXDmJsFH9uvKIiYyIxZXuHMTYKP/9eURJjIiyuHMTYKP7deUIdNFgABh1ppU.DSyuG8TYKPuvHlSACt5XDaYSGQUf/+PKkAENFgABhWqoT.BEkmjYVy5mEh8FH//+Tk3NJHgABiVlpV.DWhFTmiAE0QNJHgABh3uo0.DWoJHgABhXqoT.BwipzRACZCwCppIAABiaOo1.aAAATRAAATYWPEgATRA5pIAABh5qoV.ahFTmiAE8YRU5ogBOhhFinueoATxBpIAABhZuo0.GiXlBIAABg2KoT.DThupyIAQGB4b8NwAAgMCARily.CG7G6N9Us9YtIUBkUmm1.NBIN3g3UG6lnrFpCnhkTEi0.NSlnhACnhkVpqV.BpSlnhACnhj2pqV.GgailnhACnhjSDk0.azFnhACnhi3Loz.DZhRuUZD4L/eHExAAiDdvG9DczBuIk/jBACnhkUFn1.3q3lUNphIZFx//48yQAXlG5RkMgv94cTMACIN3jdG5vYSAHmSACYNxEnDBACnhj3omV.DRZVDeJsXH3XjzLABW8qhtMJDIuP//HmWACEnDBACnhjXNo0",
  "GxiDd43Rua8pkMCxYKSYNxHzMnFABHhk0FmV.NFWHzMnFABHhkXuo0.BSQAACmLHhIAFJAAAToQ+ZEFABHhj6Oo1.DRUlAAAT4Q+ZEFABHhj3Mo0.aEXG+N8bgABD4FwbpEFABHhi4Clz.bBBuHDpENA4IBj3No1.NCuU2cxg4oYAEdIgoAIBi1Dp0.MKNxkPivt4cUUACUbmxXUcOKKABeUbjIZFfbw4ooAEN0VlDDiigAXhInlADA1j3Lo1.DbjfG+NwAAgOAtwbhGpk4oAIBj4Cl1.NKgI1IgoAIBjXMo1.0AAAUIZgCAJ0PhIgoAIBi6Dp1.DQGWYAgCfDIgoAIBiWjp0.NGG5Cqe0bomQxK1/vE1EAWG7DcAAECiAERbBvIgoAIBiSChz.GsKNyjIfBf7w4qIAE8o3KMhkF/vDiogAQoAIBhVqoS.GwlMZErYFDFeGSTtBwABi3No1.DQCTtBwABiVppU.DpJYFDEsQN8lihh52gAnjZJZoYedoAKXlBwABiVlpV.DWFHQyHyWXbxIhBJAACRC2VyBwABiXrpV.aSQAAkwgAAFMVXSUBwABiWLpV.BolNYUZDIelZdvEqEa8oyGQxKy7eJUIZErAoYlQyUBwABh1kk0.0K5TYTGDivgARwABg1DoT.IbuG6N1CMAWABiZmm1.GhINyg3CMAWABhzEi0.2AABJQQAAAnipbwAABh2qoV.0BbwAABhZrpU.BRAAApIRDwAABh5yqV.DQUQAAKIjDwAABhZtqV.DdQZTwAABgyDp0.BsAACXggAABMQXLAAABhWqoV.GgFbAAABg5Dp0.DAAASGBAAACagiBAAABhWKoV.CiIhNTmiAE3B1MgABNwQAAChCYAAABg6Dp1",
  "bqITU5ogBOQUyAAE5BZfsAAIBh2jp0.bCKnNEAJ2DYrDcw3YbrBuIBgyChz.6SWBQxJYEM05QCAJyoOAHhh1lpV.GNKbAAArMwBAE0XBoOAHhiZLp1.DHJAACTwOqzlAIAnioAOAHhh5rpV.GgrlNhMYOMCABOAHhhVDoU.2bEG7xujc2YN3BIsAHhiXomV.JTYAAFZ0AIAsAHhhyDk1.NFlcN4mwUfdePR0AFbyuG0wkMgo//8ejoAI1sAHhhWqoU.BtwipxogBSUIqdogBLIEQipxogBQh0A8AHhh3uo1.GioAAEtgQ8AHhhXqoU.EIqcaIAUmEVONEAKYwixT3HqAFJhFTtEAJdAiEVONEAKUPhg6Oo1.GipKAABL4Ecvhg2KoU.K5sYjBxkQAIoB5wABh3Do1.FlUN4mxcfdePSkAFbyqG0wkMi4//8elIAI0QBhwABh3No1.NBoDhwABh3uo1.1UNVABwABhXMo1.BoK5TYTGDjMgARwABg1DoU.EyybSERhMYEoAEAUodGAAABhZDqV.JTYAAFZ0QopxogBRFQQAAojQAIApwmAAABg2jqV.GwipxogBTHVhupyIAQUIAWG7DcAACXoCAAEFCAERbBuASCh0.NhFTtEAJIgIAAEkQHG6nIgBBCAcb43AACCEApCuDcAACX4CAZClz.2EVO0QAkmApguN1ORACCMA43xuAAEEYB4bgQKAUily.DRBuINxBupyIAQSgFIN3BADjSgAVORACCnACAVHnR.BtDdG6N04FKDdyhgBxpwAKpAKAXHlQ.GEDcwwN3BV0YskDaBkzEi1.HrA4KogskDaBkZOo1.bAZIogskDaBkXNpV.BqpsGgogskDaBj3No1.0CuU2Exg42IAEogskDaBjVDoU.04buG/DcogskDaBjUilz.ZhZP6olgkDaBlZsqV",
  "BGRgAArO8N3Dfhusn1CgAIBjUil1.NAmQAAnin1CgAIBi4Dp0.DCBuYYG4g/sAAIBizEi1.CMjAABWd4buG/DcIP1CgAIBjUil1.UxNTIAAToSj1CgAIBi6Dp1.GhKJkAAJ8L1CgAIBiWjp0.DQRWG5huw3sG6gAIBhSChz.DMWT76DgABjZsqV.NMKNyjIfBf7w444AE8o3KMhkF/vDjjgARR76DgABi1qoV.BozZ76DgABiYDp0.BLWFgZD5mzcJkJJYNmSIwmQpa8sDIZM2bhMhJhMgQhMhOT6gkAA1jYDp1.DQCPUDgABiWjp1.NamFG4yHxX28OOeABPKNxkMivt4cc8ACPUDgABh3Lo0.aYbmG7DcsG7gABgyChz.CgkAABhWpqV.NDnJZXDIJqVHrdeTRYkAABg1Ek0.DOZAACeJLRQAABh1lp1.Nh7RQAABh2qoV.NFXRAAApizRQAABhWjqV.hKdGrYVwyGEh6VH7//lZhKdFlcMgmpUfrdeVmEp0at5XDIYSGJUfv/+VkAABOwSZAAABhVEk1.NVMKNxkPivt4cd8ACeUbjIZFfbw474AEGAAABg3Lo1.G0phuSTVPKN0TIYlbf7xSNAFhuw3LBuASCh0.0xcbsb43AACGMAhCuDcAYilz.DGPDU+cAHhjZLp1.BpmE+cAHhiYOo0.BhA3PwbuEh+cAHhjTEi1.HrA4aecAHhi5Oo1.DIkZVLmJsXHzdeTYWAwQecAHhi5uo1.NVAAAKELYFAecAHhiXNo1.NRkwAAUYWVhRuUZD4L/eHHxAAnlG5RkMgv94cfEACecAHhh1qoU.K5TaTGDj5gAW2DzgABiVDqV.JWDzgABiYDqV",
  "0KvXT+JAEjBkWjqV.DRhuQqntG6JkMStf7xP7AFhuw3Etg3XT+JAEjBjyCh0.bBtt5dOoQQAkfhlaLp1.EZGAACs6AAAKInl07gQAkfhk3qoV.GmPBIAFZAAAKYnl06jAAkfhk4qoV.BGRgAArOqgAAChCeXTyAAkfhkWKoV.rlNhMYOQGABeXT+EgEjBkVDoV.rmxiMHIFAAnlOT+SAEjBk3Do1.nTAAAVnSVJxathXDIYSHpUf//8pwypOKyuGQTUqP7deU4ZUnFq3lcMhhIYlR///ynCa+XT+SAEjBkVEk1.IyMAAFZ3VhupyIAQhYAWG7DcS2Dfy6eQAEjBjyCh1.NjLAABNIEAABNIExcbsb43AACAWAIAACZIC4Ny6eQAEjBjZil0.BsZYAAJrArC43Y3xuAAEA0ASwXhueQAEjBiYClz.0huQ3Ibkg3cEAOQeABU5EAIREAMjBhYnnS.G4AUAIBiVpqV.TYAUAIBiYLqV.DMSjCanPRACs/YAUAIBiaOp1.aVBrYAUAIBh4rqV.0cN3DfhuUAIBhUil0.JRhNQ3ESv04YpMJDIlahQxSZThFQ3ESv04YpIyJWAUMUnhu4b8NwgAAIBhUil1.bKMJqd6IAURhJQAAojKcIqd6IAURVYbmG7DcIBgyCh0.BgKAPAEUBiYPqV.NAPAEUBh1qoU.G4AAEUBiVpqV.BKMKKd6IAURIUUAAKI7YAAEUBh1lqV.2UYTU70QApjCSgABTGU4RU70QApjrw3U5EAIE4A8N+G4AAQJwBEUBhRil0.yubOIwcikACzEN8bo3MN1CjwBwBiWGm1.DTG6nIgBArAHG+NwAAgVgCcG6qjwBwBh4il0.BthRuMh8V9vDkWgAWFG5RkPgv94ci0ACQ3Mbo3eCAHuGACw3sHvAMDBi0Fn1.BCRQAArO43U5EAIF4A43xuAAEC8AQAAChguDcAAAoQ2DwBwBh4il1.Buow3JJqnlG6JkMStv94pugCw3ZSRK9o4GQxK3dvExmAHwBwBhSCh0.jOgAApMJyip3ogBSQAACkynCKneiAFJxupyIAQMwBxvjcAAIGYAgAAFHB4bgAAFKFwBg6Cl1.DYzoAAKIwnKKneiAFEVcbqciAEDUAcb43AACBqAMi8N+VwBg4Cl0",
  "MKNyjIfBf7w5G4AE8o3KMhkF/vDkbgARwEhDBiVqoV.GAAEhDBiVpqV.2UYTU56IAVRhIoAAVRlOEVOeiAFUVeG6nIgBA7AHhvw3AACB2AMhDBhxil1.MbqciAED0Acb43AACB6AJwb6ocAWDBiYil1.NGG5JNU8o3RMhiVt/vFOsAWG7DdUkSvaOBkMSt3bxMggBcAWDBhyCh1.IzUAAFZhOUVOeiAFZ2U4RU56IAVnG6nIgBBBAHG+NwAAgggCAAAUKB4b62DBhaCl1.0GPCQAKcLlOFWDBhSkk0.DgAAHhhWpqV.Gnhg1pqV.BoIRU7RACWwIAACWwPhgyDk0.DbZhusG5iADmAIBiyCh1.BrbfDd4NzmAIBh0il0.GbyjcoyGQX+8OSeABBA3OBvoN1uACGAIBi0FmV.CUYTU56IAVmEigABWZThFTnogBWd4buG/g3XIAGAIBiUil1.DQIb6uG6N2sKZDwsWCggmAIBhUon0.zYLOoABh1pqV.CG+sbo3awpkPCxYKKCYoABhUon1.CUYTU56IAVmEigABWZThFTnogBWdBA34b6DcoABg0FmV.GhCKnaIASNARKAABI0BkUoABg3kk0.KABAFJFAAgClg0ACAKKDJgAAIBh0kqV.BAAAIBhVpqV.0qIBg2pqV.UIYRU7RACSoC0AACSoCAAAUCBAAAKWCAaEk1.DQZYRU7RACS4CAAAkuAjC6KAVkk0.HgADvHhiWpqV.GjvHhh1pqV.aCEVO0QAk6AgAAJOgLvHhhyDk0.UACAKLA0ACAKTOgAHaIBi0kqV.DXaIBh1pqV.Qip2iAEowFoAAEowEAAAo8CAAAUxd4BhaEk1.NBCKnaIASlAQAAEpQGIUld4BhVkk0.Ibsbo3dwAHvHhi0mm1",
  "EIqdogBKkB0AABKkBNZLQAHhiyDk1.huV7RkMhiVhdvFFB4bo3a8pkMCxYKXAmskoAUIBjUomV.Ibsbo3Mbjh0A5wBkUmm1.9BDdjdG7XlMhgWLBTYE1jh0A5wBj0omV.IzUAAFZhOUVOeiAFZ0huY3RuMNzWS0A5wBjYIn1.BCKnaIASzAdJQAAJZgIAABT4EaySgBwBi2Ek1.DHgkACswip2iAEtQHQAAEtQGlNZLQHgBi2kk1.GPBIAFUYRU7RACW4DqoAAEtwEAAAoGA8prJaAABiVkk1.aDHhIAFBgQgbqKMLw30G4oLYN7JaAABhzEi0.NIbkNyG6nIgBCJAEAAIYwDCKnaIAS7AZBu4IAcokACpyIAQxYAZaAABhYnnT.BqNwAAhlAKN0bgABCLAH0FUG7lDADlFgAQAAhjQA6AABg4HlS.NIbkNyG6nIgBCNAEAAIZwCIN3BADlGgAVORACGPACAUnnR.DUb6QKjdG8eAtDdyhgByjwAORAKAUnlQ.NIX4vRfE4ArDdheAWBkP.DSF5C9SYAVE9C+huAVAju.DcXovAAZfUACidhuAShjN.Nxei9E99wArDdheAUhkM.G4nABT7IADifhuARghL.BqJ0TkLyG77YAKAUgjq.bjchvjfhuASjiJ.DUPzeTx8AmQo.NQ+QnIbxcAiQH"]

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
  let text := (((cells[k]?.getD "").splitOn ".")[i%32]?).getD ""
  decodeRanklessCell 21 i (bases[k]?.getD 0) text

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
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 128 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 256 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 384 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 512 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 640 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 768 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page7 : Segment 896 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page8 : Segment 1024 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page9 : Segment 1152 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page10 : Segment 1280 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page11 : Segment 1408 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page12 : Segment 1536 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page13 : Segment 1664 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page14 : Segment 1792 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page15 : Segment 1920 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page16 : Segment 2048 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page17 : Segment 2176 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page18 : Segment 2304 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page19 : Segment 2432 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page20 : Segment 2560 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page21 : Segment 2688 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page22 : Segment 2816 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page23 : Segment 2944 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page24 : Segment 3072 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page25 : Segment 3200 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page26 : Segment 3328 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page27 : Segment 3456 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page28 : Segment 3584 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page29 : Segment 3712 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page30 : Segment 3840 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page31 : Segment 3968 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page32 : Segment 4096 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page33 : Segment 4224 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page34 : Segment 4352 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page35 : Segment 4480 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page36 : Segment 4608 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page37 : Segment 4736 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page38 : Segment 4864 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page39 : Segment 4992 128 :=
  by apply eightBlocks <;> decide +kernel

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

namespace Erdos64BoundedCycles.LocalDistance7

open SimpleGraph

private def cells : Array String := #[
  "G22ZD8Mf+CABgDRiZuqV.DW26H4huMP8biABgDRh3Np0.GmyH5Dfh+QvsH7DfF5gDRhWpnT.JB+ECEABoBiTEi1.DQBAfiEABoBh2kp0.G2ED8oNzgf0Lzg34X+CYAADRiUml1.HpID8AAAURDAfiBAAABhaNp1.BocQP2qwPxAAABg3Np0.DTYID+lSBuWA/WBuATmmz.BsQfiDdrjHSsNWBObB/MD8wbiHAA8kBiWpnV.BIH+iPADkgBiTEi1.1tuQfgYP/ADkgBh3Np0.bMQfgAAFJEG7XGOlYasCZDYP5gfmDdQQoA8kBi4JnV.BIH+qCFAEgBiTEi1.Gwao4AEgBh1qpV.GmxB+SiDewfgAAJ8MwPzBu4AEgBhZnm0.abEH4g3sH4izA/MG8gBg3Hmz.DSwf2D/YH8gBgyDlS.0QfiD+IH8QP0gBg4Mnx.aIPxB+ED8IH8gBg2Enw.aINxBuEDcIH8gBg0EmP.BtmYbljqAcXoBj5yqV.a22YdjqAcXoBjZOp0.BrbkH4MH7qAcXoBi3NpT.a2IPxBusD8YH5g3cXoBh2pnS.QgP2wPzKLYgBcgiBk2kpV.BoCi2IAXoBjTEi0.abEH4QbrA/DA/MG62IAXoBi1pnT.0QP2LA/dYKuFAXoBkYLqV.0AgPyQNywH5YG9groAXoBjUml0.GxB+IN1gfjA/MG6miyAMXoBj1pnV.KItiD8AACXCIN9WB+MD8wbqaLoAXoBjUlnV",
  "1tqSA/AAAJsIYD8QAEgBhZtpU.GtogfqVYH8gBg3NpT.BoCA/UVIG7YD9YG8gBgzmmy.DaQfgYP9SADgkBiXuqV.NNiD8QbtcY6VjVgSRWB+MD8wbyADgkBh2pnU.G2zF2aAEABiZDp1.NvZB+Bg/uQAEABh5tpV.0DWQAEABhTEi0.a25B+Bg/EABg3NpT.2IPwAAE5EG7XGOlY1YEuFYH4wPzBu4AAkBhaJnV.DRiD8AABNEQbtcY6VjVgSEFYH4wPzBu4AAkBhYJnU.BkQPwsD8QTxoCABi4LqV.BKbAAArOgID8kDdMB+J4ACABh0lnV.GgCA/SBuWA/WBv4ACABhUml0.Nuh+yG4w/xuoQQDwDRi2rp1.SmwAAKzrYg/AAAT4RBusD8YH5g3UYAaABh1pnV.GxB+EG5YH4wbiU5IAABiaJnV.BrYg/CDdVYH4YH5g3U5IAABh5pnV.lNgAAVnQEB/qkDcsB+AAAUEFYG6hAAABhUml1.BoKUxRAAABgzEi0.GtiD+RRBusD8AACRQIwPzBuAZHmz.1sQfiDdYH5wowPzBuAXHmy.aIPxB/ED9ED8AYMnx.DbCD+IH8QP4gflLB1NvHc+QBl3soV.G2IfpA/SB+SB+apYOps4c+QBlYMn1.BptIPwYP7B1NnDn+kBlZupU.QgPykiogQwpN2Dpxs4c+QBl1qo1.BsQP0gfhA3LAfgAAFEVgb3YOps4c+QBlUml1.DQCB/rYOps4c+QBkzEi0.Gm5B+DB+Ops4c+QBkXNpT.BoQfkPyG9g/GB+YN5s4c+QBjWpnS.BswSOE288+QBkYNp1",
  "GsRA/SjN8PgACnIDsD+QwHkgBiXNpU.awg/iB/ED+IH4wHkgBh3soT.Nm4gfpRnwAAU9AVgfuOGAEgBiXNpV.DWEH8QP4gfogfj4GAAJouGAEgBh3soU.DWIfpA/SB+SB+amAEgBhYMnz.BqIH6QP+UIG5YD9YG8gBgzmmy.Yh+Ibhh/jfWhg4cFjRj3uqV.aCD8h+Q3a4x0rGrAkjYPxgfmDfSwDgkBiWpnU.2EH4g/iB/ED9ehgHEABi3soV.NiH5D9IH5IH5t6WAEABiYMn1.BoAgf66WAEABhzEi0.DTcg/Awf2AEABhXNpT.BswWGGAkABiYNqV.GthB+IP4gfxA/GGAkABh3soU.bCD8QfxA/RA/HwGAAKTIZoAABh3soV.GtiH5D9IH5IH4qZoAABhYMn0.GhB+Q/ZSG9g/AAAk4IwPzBvoAABg5Hmz.DQg/IfkN7B/IowPzBuAXHmy.Bsh+bg/RuYPyF9g/Yb4vU8EPHcsDRkWpnV.DYQPzYH+iDe4H4gvsG/C9TwQ88sDRjzmm1.NkPzcH6NzB+Qv2wfsN8XqeCHlgDRjXHm1.DUkAAJEIg/EH8QP0QPzwQ8kABiZspU.kgABJhEH4g/iB+iB+QfOWwABSfeCEgABiZspV.BskAAJUIh+Q/SB+SB+K+CEgABh4Mn0.akgABLhEH4g/CB+CB+CEgABhWDpT.aEUhuQ3kG4AAIjgMg3kH4AAeLAMgABg3omS.NLB/YPyQXYH8gABgyDlR.NIfkPxB+EH4AWDnw.DSG5DcQbiDcQfkQKAVImP.BpC+wbmDdheAVhku.GkL7BuMD9heATBjt.2BA/kG4YD9xwyVKajkKqfwRHBpTljV",
  "Bswg/sH+jA/MG7jhgvcw4BHBlWpl1.Gs2bbbhgvcw4BHBk5Qp0.BptjZgvcw4BHBkYKpT.bEg3WB+5gfmDcRxGC9zDgkBlVnp1.DW7B+ED8QfiC+wbzA/MG7C9xGC9zDgkBk1hk0.bW18SqACk2D8IH4g3EH4gvsG8wPzBuwvkMIwXuY8HkBl1hk1.HpED9INwAACiKwP3MD8wb6BGC9zDgkBk6Hp1.DWRA/SDfVYH7mB+YNxGC9zDgkBkYnp0.Glg/CB+INxB+IL7BvSzA/YXmC9zDgkBjzBjz.02WD+wfi9zDgkBjVGoS.DTYIH4QPxzDgkBiXDnx.DWsH9g3sG7gkBhSDlQ.2ApbfAAHBi4qpV.NG2CA/MMB/bfAAHBiZrm0.NG2kD8sD/fAAHBh1lmz.NuIH4sD9Qx4A8HBi3mo1.2JjpWirAmi2AAEGFIH7VgfqGPAAHBiYrm1.DQAAE8Q2JjpWirAniGPAAHBh5qpU.GkoPAAHBhWqpT.0HBgyDlS.2SD8GD9T1PAABiaSp1.GmSD8GD9T1PAABiZPp0.G7B/YPxYP1FErEwAkBjyDlV.CiJCA/2IG+wP1gbqKFPAABiTmo1.3UiB/IN1g/kgAbUDMD8wbqFPAABh5ppU.aRA/kG6wfyQANuBmB+YN1PAABhYppT.DQgfiD8QbhBfYN5gfsL/AABg1hky.Fg/sH7Fg/cFa3AABJjSDlV.aIgfyDewfzA/MG4rWIAABiZJp0.Sm2JjpXxVgUkiB/IN5xMdK4qwJY2D+YH5g3UE4IAABiZJp1.BpED9WQb2D+UAAEiGYH5g3E4IAABh5npU.KSRA/kG84mOlcVYEmGwfzQANDAZgfmDdw4IAABh4pp1",
  "NVIgfyDeR0rVgNFAbB/KAACVDMD8wbuSkwAkBi2npU.NigAaOAhA/EH4g3bEx0rirAlwiC+wbzA/YXykwAkBiVhkz.GiKED8QfiDdp0rVgNJARBfYN/FmB+wvkwAkBhzBjy.GwMdKyrAhEDB5jpXVYEIgQQH4ABpYCmA/kBgzljR.BsFg/sH7QiRQDgBi4qpV.BpsESKA8HBi1lm0.DYKWL4A8HBjWqpV.NhpQR4A8HBi1GpV.03EgAIbApB+1GD8R4A8HBiZro0.abiQAEOgUg/DB/4A8HBh1moz.NFg/8HBhSDlS.Buwf2D8sH9g/UUKOA0BJjSDlV.DQgfiD8QbiC+wbzA/YXqKNADgBiTBj1.bCRQAQFAYPlUAEBQGIH8g3WD+SABr4DOQoAIqDMD8wbqNADgBh5ppU.NhIoAIDgMHyqACA4DED+QbrB/JAA2EBmB+YN9ADgBhUlpT.BoIH4g/EG62igAjIIgvsG7KYN2F7gBg1hky.GzYehyQgBABiykpV.a24gfpBuWB+5gfmDdyQgBABiYnp0.hQoAIHgMH0qACB4DED+Qb0IAAKSsD8mB+YN5HLABABiZpqV.aVCB+IPxBvYPxBfMD8wbsL3LABABh1hk0.0ED8QfiDewfiC+wbpgfsL7ABABhTBjz.zYQ/GPzGghABBLRj4uqV.DbZB+bGIACXCMH5jQwAIHBi6Lo1.0bSD82MQAEhBGD/QwAIHBiWro0.bYQfgAACkgAASMHRdFAAHBi5rm1.02kH4GD9dFAAHBiWro0.BsSIACkm4kABB8BkH5sSIACmLYxAAScEYP7NFAAHBiWro1.GqmwAAhCAiD8SgAASkEYP9FAAHBh4rm0.ZtyD9dIooAJiCGD8xpJwFgBi4mqV.NXOKKACZgm4gfyDewfxQAN/AWxiAAloMwPzBvpJwFgBiVpo0.KGOmQqwI3AzMdMhVgRuBkgAaBAMTHTIVYEbgWwQH6zNOmUVYEvBTAfuqwFgBiTljU.3ED+Qb0IAAKIrA/ogAaDAMqYAAFJmB+YNzNBAFgBiZpqV",
  "G2D9XUIH4g/EG4gvsG8wPzBuwv0U4XQP3oBk1hk0.F0aRQAUlc2ooAJ2CbEH4g3sH7UADQ4BAAAkUDMD8wb+0U4WQv3oBlVpm1.oY6ZCrAj8DMx0yFWBH4GSABokAxMdMhVgR+BgY6ZFWBC8Bg8x0yqsCF4CCA/MdMgVgR+BWY6ZCrAj8CmA/fQVRP3oBkTljV.LB/rYiIACqIQPxB+IN1RBfYN5gfmDdhf7RThfH3oBk1hk1.G2D9sSIAChCED8QfiDclEF9g3MWYH7C/RThfH3oBkTBj0.GtiiAAmMCDC2D+wb2DdThfH3oBjyDlT.GtjEABJ4EeFSB+AACI4DMD+YH7hfH3oBjTEiy.2BAAQ5AYPoACHICIPxBvYPwADSYBJBRgfmDdfH3oBi2plx.b2CiD8QbiDeIH5fH3oBi3snQ.NEH4g3EG4QP33oBh2snP.0QfiDcQXiC8IH/3oBh0EmO.GA3Z5RZ4ABiyko1.BrNsIH4QPx5RZ4ABiXDoU.NAQH7yNVIYOxbYYD9RZ4ABh1mmz.DTcg/EH4g/DB/Z4ABhXLny.GhjA/GB/4ABgzEix.2waOP8KAHBjaPp1.GmwOP8KAHBi3up0.02kH4YP/8KAHBiWrnz.DQ8KAHBhzEiy.DZsCB+ED8cMMUeDgBjXGo1.GtmzB+YNzBuGA/MMUeDgBi3DoU.DbZIH6QPw4YYYIDgBjXGo1.1skH8g3kG5ID8YYYIDgBi3MoU.DbcImAAFJBA/CB+yETAACmLhhigDgBi4Oo1.GttqhB+IP2EphigDgBiYuoU.DWyQfhg/MUA8HBiZLnz.eeM8FAHBjaPpV.aAeM8FAHBi3jpU.2AACOggAASUGQfgAACkjB+rxigAHBi5Ln1.0KgAAEyHxigAHBiTEi0.0AAAlIIEB+ZQwH5igAHBh1mmz",
  "1sAAERgbFkH4YP3Bg1lny.DbkH4GD9w4JFgBiaPp1.abkH4GD9w4JFgBiXup0.DTYg/kG6wPwwPzBu4JFgBh1pnz.0JFgBhTEiy.biB/IN1gfjA/MG4hx7AoABi1npV.3ED+Qb6sD8MD8wbiPLAoABiXnpV.BpsM/LAoABh2kp0.aAQH7yNVIYO6BBgP7AoABhVmmz.NCB+IPxBuykL7BuMD9heoABgzBjy.DTadMiqwJTED8piHTKarvBwICsD/yhxAFgBi5Fp1.0PKJAFgBiTEi1.NNuQfgwfqJAFgBh2rn0.DW4gfyDeRAAEiFYH8kADb4BGB+YN5AFgBhUlpT.BuIH8g3LA/BgfmDfwwJDgBiaJpV.BAftDAf2eGAIABiVmm1.DTcQP5BvIgACXCsD8MD8wb+GAIABh0lpU.NbEH8g3WB+MD8wbmAIABhVnnz.DcQP5BvMQABOVgfhgfmDex6wCDgBi3np1.Gm4gfyDcsD+SABusAjA/MG/tADgBh0lpU.3ED+QbzEAATxWB+GB+YN7HnBoABiXnp1.Gm4gfyDcsD+SABu8AjA/MG/nBoABh0lpU.NxA/kG5YH8kADeIBGB+YNxHnA0ABiUlpV.BsAAEUQEAAAojIP2jB+I8oAABh5rn1.NNQID95GqkMHOgLKGA/8oAABhVmm0.NCB+IPxFEG8ikL7BuMD9heoAABgzBjz.DQgfiD8YUQbtQAN8gEhfYN6hRgfmDdheAVhky.1kFCD8INxBvED8AYMnR.NCD8INxBuED8AXsnQ.GaQfgwf2oOiMww6QBlaRpV.0yQfgwf2oOiMww6QBlYupU.CD8AAApJD+QblgfhgfmDeRbmiMww6QBlZHo1",
  "DRUQfkPxBuGB+YN7c5RcGBABkVpn0.BoBA/c5RcGBABjzEiz.NEH5D+QblgfhgfmDdRcGBABi3noy.BmkH4MH9qe7lGwBABk5Gp1.BoAgfqe7lGwBABkTEi0.CkhA/SD+IG6wN1FDuXQBABjzmo1.CiIg/IfyDcsD/RgfmDdRQ7lGwBABkXno1.N1EH5D+QbyIAAkwrA/BgfmDdQ7lGwBABj5ppU.GiD8h/IN5EAASoVgfgwPzBu7lGwBABjYppT.aIN+UhvsD8heMD8wbsL1GwBABiVhky.DRBuIb7A/IXhgfsLxABgzBjx.GbCzzlADgBi6RpV.0zDzlADgBiYspU.Bo2EH4MH7lADgBh1nnz.BrMkB/sD/YH7gBg1Goy.bEPxj8SwBQBLRi3sqV.0bIfiG5h/jewBQBLRiWrn0.wxB+EG8QPwJIHgABh3soV.0MQfgwfyA4AHBh4Ln0.pLoCgAFJAAAKYiD8GD8QAAHBhaLn1.DQqSiD8GD8QAAHBhXLn0.DBA/Blg/wE4GBj4PqV.02A/MH5g3DAfmWAAVgBiWDnV.NDCB+IPwg3CB+WAAVgBh3MoU.wgfiD8INwgfjoCgAFJ9oAFgBh3MoV.NDkH5D8Q3kH4roAFgBhYMnU.ULIkVKwwiEDMsiRUrDCIQIQP0g/iBussiRUrDCIQMkADTkAUwH9gfQQIBi0lpV.lMpIqcCGFZ3YH4g3IbtQANOwBIX2DcYH5g3YXiOAPAIBiVhk1.DQQfkPxBvYPxgfmDdwAIABhVnn0.QfkP5BvQIAApKwPwwPzBuIwAoABh3nqV.BJ8y0JFXoQwqQzfTEAAVIdgfiDfSG7UADUEASF9g3GB+YN2F4pAAABhVhk1.3YH4g31Ib0pC9xRgfsL5AAABgzBj0",
  "GgpIqgQwkUCSA/2B/sD93tAABh1Goz.DQcKED8YH4wP9AABgzEiy.bbAgfhA/NYa8NABiaQp1.BrbYED8IH5Ya8NABiYFp0.BtgAAFJCD9iDcQbxA/BLDQNABiZsoV.GlQwfmDcwbhgP7DQNABh2DnU.a2wg/Yg3EG4QPzQNABhXMoT.220g/kH7JHDWgABiXFp1.G9Yh+yG5DdIH4AAAmjI4WAABh5snV.DW2EH7EG4g3CB+OgUAAni4WAABhXMoU.DW2IfshuQ3kH4S2AABg4MnT.bBA/CB+DLA8NABiYNqV.0MIPxBuIN4gfrA8NABh3MoU.GzBA/GB+MD8xwAEABhzEi1.FEWmD8wbmDcMB+ZYANABh2DnV.DRqEH4QbiDcIH5YANABhXsoU.DUMQfhBuINwgfhwAEABhXsoU.GxB+EG4g3iB+OgKAAUR9YGgABh3MoV.BobIfiG5DdIH5rYGgABhYMnU.Ul0BQACmIg/CDcQbhA/HQFAAKEPpAAABhXsoV.0KkpD8Q3IbyD8ZZAAABg3snU.BocUsH9g/AAAkkCAZKoz.NBYP7B+sKAWqoy.0NgoAAQ3AbB/YN7BuASDlR.aIP0gfkN+QUheQvkG8g/AAHXQCAXImQ.0h+Q3sH4ABruAIwPzBuAWplv.GWB/IqjMdx+lQO+kBn2qp1.bJYzHcfpUDvhHBn2jp1.BoEgPwMB/YzHcfpUDvhHBnZGn0.aDID8zHcfpUDvhHBm1lmz.NEQPywP3cfpUDvhHBlzFny.DCQfhwf2efz2scqP8JLRn4Pp1",
  "NYJB+OD9z3hQBLRjYNpU.IRMAAKSSA/NeY6VlVgSxDAfiOe8oAHBjZmn1.aFQID8AABIhDAfue8oAHBi5Lm0.BoRA/NeY6VlVgSYVgf+8oAHBiWmnz.DQkD9SrA/8oAHBh3rmy.POlYrAfIJIH5TEOlbVLvB8glgf+O9YIABi6Lm1.aHnSsVgPsEkD8piHStql3g+wVgf+O9YIABi1lm0.a+SgAfoICA/edKxWA/QYgbtgP1gbu9YIABiTmnz.DQgfiD8QbiF9g3GB+wv9YIABh1hky.CR0rFYDwgQyA/EOG8oDgBjVlm1.DXzUADxgRED8pHqSGDxgVgfuG8oDgBizFn0.D5qAB5QIiB+Uj1JDB5QMpteY6V5VYFJWB/o4b2gABi2mn1.NkdKxWA84EJA/KYh0rapd4POBVWB+4b2gABiXrm0.DQgfiD96ABs+AIg3a8x0rKrAkwkL7BuMD9heb2gABh1hkz.aED8Qf0og3adK1YDaEASF9g3UUYH7C/2gABhTBjy.GkQPwg3EG8QP2gABg4MnR.BoED8INxBuED8AWEnQ.gpNvAEHBj5xpV.DQzCB+WB+opNvAEHBj1lm0.odKxWA+oECD8Q/Ib2D8wb+opNpAqQBkVpm1.WD8QbiG+kL7BuMD9hf6ik28CQBj1hk1.DQQbiG7TpWrAbXgCQvsG+owP2F6ik28CQBjTBj0.NACk28CQBi4lpT.0CmIdK4qXeD+gbB+UkVJDB/QM28CQBiXqoy.0gfiwP9GOdYQNEHBk3Gn1.BoRAfmOdYQNEHBkVlm0.G0gfmvMdKwqsCkrA/0Y51vAEHBkWmn1.0bCB+VWB+Y51vAEHBj3rm0.JTwAAKS4ZolvAEHBkYsp1.0AZolvAEHBj4qpU.m8x0rKrAlwyngAAUmZAAEuGU8AACmLhnlvAEHBj5Rp1.BoJPMdKyqwJCCrIgACQgkpnlvAEHBjZxpU",
  "B9FAA88BLB+INyG4hfYNxgfsLxDPLCo4ekBk1hk1.0BA/kH7zpWKwHogKQNywH6wNzPLCo4ekBkTmn0.CwfiDd6ABuSAJDdrzHSsKrApJC+wbjA/YXiM8sOgekBkVhk1.Glg/EG6pDdp0rVgNywBIX2DclGB+wvM8sOgekBjzBj0.GgAAJWCa8x0rKrAlYIpiHSuKl3g9cBsH9g/KSKkhg9cB8sOgekBjZKoz.BrRQpiHSuKl3g9kBsH9g/KSKkhg9kBsOgekBi2qoy.0Uj1JDB7YCKYh0rapd4PbAQAAg0DYN7BuOgekBiSDlR.aED+QfyDd4UheQvkG8g/AAHHYA+kBhXImQ.ZsIH4QPw9AxugABiZupV.0xyD8QfiD8GD9QxugABiXLoU.BoiB+9AAPjASPUIYOQQBegAbsgC2sD8xugABh2mnz.DQQfhBvED9ugABhYMnS.0wMD8YH+gABgzEix.DMwgfhA/EginAABiaOpV.aYwgfhA/EginAABiXNpU.BpmYPzBuYNwwH4inAABh3Doz.DNxA/iB+EghyAABiaRp1.NZpA/SB+EghyAABiXNpU.BrOQfyDeQbkgPwhyAABh3Moz.DOIH7NYH7hlCaAABizFn1.bZ6DhiiaAABi4vp1.NZgAAJ4xgABEwRB+IPwAAAnQuSCaAABiZuo1.1nGWAACZDKAAEVBCB+ED8RlgAAnwyCaAABh4upU.DWbLGAAEXBEH4g/AiiaAABhZOoz.NAABGQTYSAAjIIg/CDcQbxA/aAABg4snS.DbFCD8INxBuED8AWsnR.zA4YIeNEHBj6NpV.GmA4YIeNEHBj3NpU.GmYID8YIeNEHBjVGnz.DQED8AAPEgEIeNEHBi1lmy.GYg/QQADxYBDB+I4NozQEHBkWroV.GjMh+AADxoBDB+4NozQEHBj4Lm0",
  "MQ/AAB48Ahg/c0kRg4ABjYrm1.NGlgR6mkMJELEH6CAAeRALYJAASIRg/0kRg4ABi3LoU.2AkABSWlgR6mkMJMLmxgbAAUkAAApiIP0EAA8mAWwSAAkwmD8TSVA4ABi1koV.DRUlKR6iEMJUJD8AAHlQCAABKhGD/SVA4ABiXLm0.DTSwI9TSGEuEUj1EIYS4QQH6VA4ABh1Gnz.02CQAEhBCKED84ABgzEiy.GEH4GD9yXmBoABi3LoV.DYBIACstBAfgAAJIuS8QAABiZGn1.1yQQAABh6Sp1.DQCQQAABhZFp0.0CRAAEmEQAABg3qpT.MxSAABOfOKA0ABiXjqV.aAyA/OKA0ABhzFn0.ZkPwYP/OOCwABiXrm1.0AAAoiBA/AACB4D5wwAABhzEi1.GjNIH5qsD9wwAABhWmn0.BoJEAAScEwAABg4KpT.nwgyA/egAHsQCpoA0ABhzFn1.GwQH70AA9mAQMB+pYB4ABh3Gn1.EzBbBAfvQAD2oBAAAloIMB+pYHgABh4Gn1.TUF0RIABVHVUgfvQAD24BAAAl4OqwP1LAAABhWmn1.NAAAJsIAACbgmwJAATYSRAAEggbAAABg5qpU.BqlkUSIAAkMCAWqpT.NChQAAEegbB+ASDlS.SB+UkFQhhCMBU4og5o4HBkVqoV.NkQ6VwUO8HwQCIN7B+Q3IX2Ddhe4og5o4HBjzBj0.QfkP5BvYP5NUAD4YBGB+YN3HFUQA4HBj2npV.M5B/CS2qUAFEdk1QAPigEMH7jiyBo4HBj6NpV.NMxB/rBAAPjgEMH7iyBo4HBjVnoU.DQMgPyyBo4HBizFnz.BsIPxB+EG4QPwQESyAa4HBkXMo1.BmWD9YP7BuYCWWjw4HBkSDlV",
  "BvSH5D8Q3SB+KiAi8YjnngBk4snV.D1kPyH4hvIPzUQERgjnngBkXsnV.ExAAE2HRAxgjnngBj6Fp1.DQExAAE6ExgjnngBjSkp0.Bo5S2lABDsBCB+AAEOwEYH5gjnngBizEiz.0QfvaoAH2QCQ/Ib2D8AAPsgFbSgAh6AjA/MG4jnngBiVpmy.BkB+9AAPtgFRRYRwRFgBkTFn1.SB/BAAPugEoosJdjFgBkVloV.E5FABAGAWqggfgABAGAVFFhHDFgBjzEi1.Fm8xDplRTXeEiEtHmIdMpqa7wkQ2D8VrzEOlcFNd4SIdgfiweYh0raprvCRCAACMIDYP1FFhFB8ABjyDlV.INXOkulABVGDV0nLpQAVREG7YBIACqOkN1SF9g3GB+wvUUWEc8ABjTBj1.Bog/fJQAPygEh/IN2ySAAlQ2D+SABpbADORQAQEgEYH5g3UWEc8ABi5ppU.Bog/fJQAPzgEh/IN2ySAAlw2D+SABpdACMD8wb2Ec8ABiUlpT.GiDdsEgAJCC9AA0vgBIbiKQvsG7QowPzBuwvEc8ABh1hky.Bog/CB+Q/Ib1gpC8hfIN5B+AAOyQBc8ABhXImR.NegAH7QCQ/Ib2D8AA0xgBIgUYH5g38ABg2plw.0Qf7wLINwADTKAEMB+ATljP.GkPyG5C8heINxB/ngKAVImO.BpDewfmkAowPzBuAUllt.DSF5CchOILxBuARAkM.CjgQgh6VZpUOXBn2KnV.MaUcCEEMxZpUOXBnSklV.a2Q/ZID9kN0g3kH7cCEEMxZpUOXBm5opU.a2Q/aQP2Q3CDcQfiEEMxZpUOXBmUEpT.ayH5DdpA3IXhA/EF4g3EEMxZpUOXBlxAkS.bBiD8QbiDcIH70sQQzFmn0iBmaKp1.BrYCD8QbiDcIH70sQQzFmn0iBmWKp0.Ggg/aID8QbiC8QXhA/sQQzFmn0iBl0ElT.bbMQfggftNLEEMQVmmSXBnXEqV.GjIgP3IP9LEEMQVmmSXBm2InU.MQ/aQP6AgAFJIbiDcQf0AIATxE0sQQzFmmSXBm1IqV.GsQfiH5DdVIG5C8AABMhEF4g30sQQzFmmSXBmRAkU",
  "0DKAABIQQAGWDZhoABh3ElT.aBiiDcYH5hoABhTEiy.NEPxoABg3uoR.DRDdoABg2rnw.bDB+YP2UsEArwHBjYklV.GtmIP0QPzskcFOABi5upU.1sxB+CB+kcFOABiXEpT.0CB+CA/cg/cFOABh2InS.DNihgcBAWBi5MnV.BrYCD+IH7kkcBAWBi5qo0.NYCD8IH7kcBAWBiYKoz.ZIP3kD+YgAEiEhu5BvIP6TQIATmw6Rw0ABi6Ip1.BrBB+wgfzEAAkwkN2INxB+6Rw0ABiUEp0.BrYg/EG4AAEqEIG5C/UQXiDeRw0ABhxAkT.DQ5Rw0ABhYMnS.NA0ABg0ElR.bbAQPwgfijTA8BnBjaOp1.BrbAQPwgfijTA8BnBjXup0.GmwQbiDfTA8BnBi2KnT.G22ZybppgAWBjWFnV.NBxA/bppgAWBi4qp0.CkwiYAAUkTCAATxEH4QP5iUhQxgoDppgAWBiaKp1.GlRMIABMhEH4QP5iUhQxg4DppgAWBiYKp0.Ggg/ZQQH4g3CB/pgAWBh0ElT.aAAAiYIED8YH5gAWBhTEiy.NsFBjnAsKKBj5Kp1.Bth62oYc4AgKBjaSp1.1tgYc4AgKBi5qpU.a2wc4AgKBiVFpT.DWw4AgKBhyklS.G2GUaaYBuABjaFpV.BptjaaYBuABizFpU",
  "UlgACIwM5YAAiMCCB+VVAOABiVlpV.Nts2QCAEiFRxVAOABizFpV.a21AAAJMIADHwFxVAOABiZklU.a2AAAJUIADIQFVAOABh3ElT.1sAAEVgZB+5RgfuABgzEiy.bZiD8INxBuED8MUsADDXBjZEp1.a2xD8kD8KeAAKBh5Po0.0h+8gfyEAAlikG8g/eAAKBhYopT.KeACgKBiWKnV.BpRQAAKBhyklV.BoAACeMIsAAJ4kP3kD+QgAEqEhukG8g/kAgBIoFQAAKBhZopU.DSUh+wgfyEAAlwkNwg3EH8gEAJHAqBg4IpT.FGPADgBiWKqV.Gg5B+AAZqAmPADgBh5ElU.aCD9CA/CDeQbvADgBhVIpT.bZD9ED8Q3CDcQfvABjgBh6IpV.BrZD9ED8Q3CDcQfvABjgBh4IpU.2IfpB+FHWADgBiZPoV.CERgABWdIfxA/ENwAAEyEQbiD8oYADgBh3IpV.0AABNhGoAABMQQAGAQCYADgBhZklU.DaUDFAAYDALgBg3ElT.Btscg4AABhZsnV.0MIPwADA4Bk4AABhZElU.ZkPwQPxDcINxB+8UAWABh4IpV.oiNAAAE7BAAYLAPggAABhaElV.BuoAAAE9BAAYNAIgAABg3ElU.NEH4AACK4CpfFGB+ATEiz.NIfkPyG7woQNyF44KILxBuARAkS.BoAAIZgIhu2CjB+AYLnx.DWoKIbjB+AVlnw.BrD8QvGB+AWplv.GDSYdPYc4WBlaNpV",
  "GgDjeEDwWBjWrpU.abKKRzWdDB+KQPxgf+EDwWBiTEiz.a2AADyEGA/EDwWBh2Gmy.0CD/wWBhWKnR.BmZRSOazoYPoUgfjA/MGrMCgWBjTEi1.NNhmrMCgWBi4jp0.ZhD8huY3kNW4EA0kNkWrn1.NAAAKIgQH4MB/IauQAWBi2Gm1.BrZqAABFhOaxDBisA6uQAWBiZMnU.NAQfxA/auQAWBiYKoz.NjwkMCgWBi3FpV.0AACIgnNYhgxiAfCSQAWBiZMnV.GgAAE8XwMAATxIkAAiYIg/iB/ESkKGMZgGSQAWBh5qo0.BolIkAAioIg/CB/ESkKGMagGSQAWBh3qoz.BoAAAi4JzWIYMbgGQAWBhWsnS.DRB+IP5FiB+INwgf2Bg0ElR.GCD8ED8aunLcOBABkYvpV.GgQP2wYH66cvwBABjTEi0.DAcunLcGAKBkXup1.DYAAAoi0ABkEAuXTliAABjaElV.0NtQADIYBXTliAABiyklU.DQIfjmsQwZFALliAABh4snT.DRB+IP1FJFrDoYR4SG6QbyD+IEAI8NiAABhXIoy.GwIPwQPwws5QWABi5Rp1.BskIABJEh+kH6RSOawdDCSOmBhQWABiZxpV.0AYUCgKBiWKnU.EiEAAACkrBiwAKBiWFnV.BoFRiwAKBhyklU.GBjwBABiWklV.DQAACXCKKRzWA6GFETmsQwZVAJjwBABh2FnU.JCCKKRzWA6GFMVFI5rAOhhWhUUjmsB0MKS5rEMGVwDYMCAABh2LnV.aKKRzWDoYSMEVEoADLIBMCAABhXElU",
  "DSH5D8AACSgpA/UUkWsOhhEYEhuopHNYOhhJQZBvIP4gQAiMCZ8tSo0WBkZIoz.NIfkP3FkH6iki1h0MIlAkNxBuIP4gQAiUD8tSo0WBj1Ioy.0huQ3UUjmsOhhE4GQbkLzhRBeIN9So0WBixAkR.GgAA8sBYfiF6ikc1nQweWAjA/Ybyo0WBiXplw.NGgrD8QvGB+w30WBhUllv.222Q/x+Q3IX43xeI4YCXYYDRkXpl1.NEcMNLBABjTFn1.DQYcMNLBABi5MnU.BoYMNLBABiYtoT.Bg12AAewjkgCOBABi5MnV.aMMg0YlI6hj6EoYCOBABi4toU.xmQaYZxJWpH/MfwpA/GB+ooYGoBABjTEi1.DTINGJSOoY8QSihhIBABi4toV.0GPaMSkdQx5gtfgAHmDqSA/AAATYQwH6hhIBABiZmn0.DQY9oxKR1DHqC1+AAeoMQP6VYH5hIBABh1mnz.DQ12AAe4JIBABhWLnS.DQyDRiUjqGPkFIBABhWroR.NY9oxKR1DH2CEH8QPxABg2Kmw.jKBhnElakf8x+gxlAYlI6hj9BCJaesAkBjYFpV.BsJxMM4krUj/mP8GD4jEpHUMf4IJAfkgP5aesAkBi4Ko0.jKBhnElakf8x4QMZQGJSOoY8IEEOHQsAkBjYwpV.DQSjAwziStSP+Y8YGUYDEpHUMeMCOHQsAkBi5Qo0.lGBhnElakf8x5QIAABTGUYDEpHUMeUDOEXAAgwuXLQsAkBjZwo1.DQRlAwziStSP+Y84EXLQsAkBi4FpU.EZMAAFJAAAKYvjKZjpX0VgUkRlAwziStSP+Y9IGMmAACjDGUBiUjqGPSBjKAxKQ6hkOERLQsAkBi4FpV.aqSiUYGGcSVqR/zHrA0sowGJSOoY9YFKMBiUh1DICDLQsAkBiYPo0.BsZQMM4krUj/mPaBlGBhnElakf8x7QIID9rjHSvVgPaBMdKxWA9oHYH6YD/QsAkBh0llz.NA4krnFSP/GCIAwnEYlI6hj3gRTTygABiaRp1.BoGicSVygpH/jBMAYygMSkdQx8QJTTygABiYFpU.DYPiMSkdQx8wIkH5ID/TygABh4Koz.EZQGJSOoY+oEMcMkc0ABjZwpV.aAcMkc0ABi4Po0",
  "GgRlAYlI6hj8gQg0ABhYFpT.MOGOA0ABiYlp1.BoMGOA0ABh4wpU.BoMOA0ABhZQoz.OayUYDEpHdQyZC5rJRgMSkd1DJyAAEDgQAA8EBOayUYDEpHdQyfC5YA0ABh2Lm1.NAAATRjLAABNhEZYAAJiDGUBiUjqGPDAUZQGJSHUMgkDYA0ABhYLpU.ButKDFlGAxKR1DHigKUYDEpDqGQWB0ABg4Loz.BNQZRgMSkdQx44DKMBiUh1DINA+BChIABiYPo1.i+AxKR1DHkgI0AABNEMB/4EeAABh4mn1.GgRlAYlI6hjywEEeAABhZwpU.jKAxKR1DHmgIR12BIABi4wpV.0EowGJSOoY88BJF2BIABiZQo1.CL4DEpHUMeiAtcyUYDEpDuoZTFzWSjAYlId1DKYtfgAHogOggPwAAE6EMB/ItQAABh6Gn1.GkXwGJSOoY9MBa5kowGJSHdQyhC5rJRgMSkO6hlCFr8AA9MBSB+AAAnwrA/tQAABhVmn0.BSYyYAAKMIjLAABMYGMoDEpHUMeqAoygMSkOoZDYERwgAABh4LpV.DYyYAAKUNLF8BiUjqGPXAWuZKMBiUh3UMpQuayUYDEpDuoZSha/AAPXAUgfgAAJmCsD9wgAABhVmn0.BGTAABThAAAKcMXwGJSOoY9kBa5kowGJSHdQynC5rJRgMSkO6hlOFr8AA9kBSB+AAAmoKwP9AgAABhVmn1.1UlEUAAAJpAyjAYlI6hj2wFKMBiUh1DIAgIgAABg4Lo0.aSKRCpA/GB+ATEiz.Ni+AxKR1DHvgI2DAAQFARB/ED+AlIUMYggCAYqoS.Bo2DAAQHARB+ED+AlIUMYhgCAXqoR.aED9rmAAgSAkgog3CB+AUElQ.bcg/GMH+zIUcGIWBkaLpV.DTbkH4MH+zIUcGIWBkVlpU.GsBgfzIUcGIWBjzEiz.NBBuw/GB+w3UcGIWBi3ply.BgDHJl7QGIWBk4lqV.NBnJl7QGIWBkYPo0.oQAAUkM85MjQGIWBkXmqV.GmqAAASIQMB+5MjQGIWBj4Gn0.azcg/ZjB/MjQGIWBjVmpT.DSlYg3YfyD8YH7DfQGIWBiUlly",
  "NtED9iwPzAkBhaLp1.1tED9iwPzAkBhYrp0.BuZjpWRWBLFED8sCKMM4krmxqP/8hYJ8zHSuIrApKwPxAAAkBhXrp1.DWwAAJEKIH5YEUMT2NR6nkNBKrA/kBg5mn0.2RjpWRWBJhlEx0rorAkwiwIowziStzGo//yHgpA32B+mA/kBg0llz.Ns5B+Bg/8UA0ABh5rqV.BrYIN2H8g/GB+w3UA0ABhZpl1.Ns5B+2hg/0ABg6Lp1.a2zkH7Bg/0ABg1mp0.a2Yg3YfyD9lGB+w30ABg3plz.GxsQbsP5B+xgfsN9LEeAABiYpl1.NAAAlIIkB+WBFDE9jUep5BoFgAAJohgP7EeAABh4mn0.DY4gfpiAAJ4pDgJ8ABiVlp1.DZyD8GD91LcBIABi3rqV.BqoCDdh/IPxgfsN9LcBIABiXpl1.BGTAABQhAAAKEIAAEggRID8sCKGJ7Go9TyFQOgAAE6EMB/pYgAABh6Gn1.DYyYAAKMLKAABIYFED8sCKGJ7Go9TyFwIAABPhWB/YgAABhVmn0.NBFWKGB+ATEiz.NOFAAYqoS.NAAXqoR.NSD8AWklQ.BgDmPODKBj1GqV.BBHQAGQ4AmAOY84kBjaElV.aAAAEMQAGRIAuY84kBiyklU.0AgPwgb7A/TAfuY84kBi0llz.wB7O9YKBj1qqV.IULQAGR4AmAPZ3hABjaElV.DQAAAhwgAGSIAvZ3hABiyklU.KAOY9YKBjSklV.EDBaAAyVAFQBzHhABi3klV.GtmYcSVwc1H/jJcAdRB+Q3YfgAAE6EYH7DdzHhABiZpl0.GtmYcSVwc1H/jJkARB+Q3YfuUYH7DdzHhABiXplz",
  "GjMOJK4Oaj/xk2AIDIEABh4uoS.DRmHElcHNR/4ydAEDIEABh3EoR.GhB+iB+EABg2snQ.NiD8yG7D8GB+w314AAKBh6Jl1.DTYg/EN2H4MD9hv4AAKBhXJl0.eKABwKBiZqqV.FFI1zHQwhGA75oAAKBh5snV.KY6NAAAKBhaKp1.aCUKBg3Kp0.GgKBgyklT.G2xB+IbsP2GB+w3cAO4ABh3Jl1.DZD80b4/IvGD/G+L9AJADRh6Jl1.0KggPzwA4ABhVGn1.DQCB+GB+4ABgzEi0.BAfllGBhnElbmNR//kMwEIG+wP0wH7gAAkBhUll1.BRSDNI4krjBqOX/k6ENI4krjBqP/GXIAhIGiR0ABi4EpV.IyMAAFZ0QfiG7D8w3cAL0ABh3pl1.BB/sVFIZp0rcz+8IcgLD8GB+w3kCQ0ABh4pl1.BGRgAArOiD9Uhuw/EowP2G5gA0ABhXJl1.GggfsoAACagjA/EAAABgzEi1.DRygAAgCAgAAE3BAAZhgCAZklU.0AAAgGApFAAZigCAXklT.NQQACCQIg/RA/QBACAoCAYtoS.GoIABBYEQfggfwBACA4CAWloR.BoQP2hSG5ILIN5B+AWImw.BsMK6XSIcpGgBlaNp1.GtgK6XSIcpGgBlWrp0.1sIP0QPyXSIcpGgBkYMmz.0QbmIP2H8g/DA/YbyIcpGgBjYply.aINwg/YfyD8MD9hucpGgBiXJlx.OQfttmMH4qEQZ8brGgBl6Lp1.1yD9tsMH4qEQZ8brGgBl1lp0",
  "0IN2IP2H4wP2G8+tIABiXplz.BpB+22YwfqSYnygABjZrqV.0EG7EH7D+QfjA/YbyYnygABi5pl1.BpB+221jB/onygABiaLp1.DWkH7bZjB/onygABiVmp0.Ggg3ZWIP2H8g/GB+w3nygABh0llz.BthBuwg/YfyD8YH7DcQwedoABi0ll1.DQAABNEkB+YwedoABiWmn0.BhyxzygABi5FqV.Boc5SAAJkKxzygABiYtpU.lTAAApIoEAAUxNGDygABiWrqV.GyngAAURVJQg/RA/Mg1wAIHAmDygABh4Mm0.DXKIoAAj4LygABhZKoz.DQigACIQLygABhXqoy.0YUkH4ABnuAKgABg4ElR.ShFwAIPAlg+MIYQagEwfhgP4gQAjMnAABhYDoy.G2Q/Ru2j/H5F5g/xvi9z3hkABzRj0ll1.DkJ8YIU8Z+gDoBzwMgAKBi5xpV.Gg2uwADx0ATwMgAKBiWKnU.CQnxghTxgBAC5RBlmxshPjBH+p5SQBlmxshPjBH1PIsPvA+AABiZxpV.GgAAEaEKgAMAYAfA+AABh3ElU.0Ifkgfg+AABhYMmz.CIggOBhoABh6ElV.BoAABEwQOBhoABhyklU.DTgoCgKBi2KnV.NNOFgAKBiSklV.BA/AwP9OEg4ABiTEi1.RsHRUABgRADpwEAABh3ElV.DTKIfkgfmQa4AECQFwEAABhYMm0.0RQQfogfogQAj4IAAEtBEAABg5Qoz.aCD8ED9ECAEQgfFEAABg4Poy.DQgftgwAEDwEhuMLIN5B/AEAIVQCAWooR",
  "BKEXAAgiAlg+MIYQrgFsTAARkwfhgP4oAMDYAXAABg4Doy.DLMipCfGCPqeRRDKRUhPjBG1PIojK0ipCfGCPqeRRGVhFSE+MEfU8ijIP8gfyfEglQR1HHnYAlINUhPjBHqeQTAZFEpNA1jYElT.BgfiGA04ABiTEi1.NAQH4GA04ABh1Gn0.GxB+IN22w/kH4wP2G6y4wCgABi0ll1.Gge4wCgABiZKqV.EpsAACs6CgQABTE4wCgABh3qqV.NEpIPwADBSAEwCgABhYElU.3lGxMABEwRB+iB+AAAkIKgABg5Qoz.aNiYACKgiD8ED8YqgABg4Poy.DSOJK5xgj/xgvACkKcYIU8YLwAhxQwAABh4vp1.GxE+UEKeMGIAQIP0QPxRBlkJ8YI8KeTUFQwAABhYwpU.BshPjBCnjBmAEEPyQPxRBliJ8oI8KeTcEwAABg5Qoz.Tkm1RJMjoITkEQfogfpAIASIThgmeAABi6QpV.mjoogyyc1gnxgj+p5OwSH5IH6UYEAJMIAAEtBcMEwAABiZwo1.GgAAJ4iiDLFzWCfKCP6nk9BEH4IH6QCAEqGUAAEvBMEwAABh4PpU.Gkoogyyc1gnxgj+p5PwSH6QfpRgQAlwgAASCBEwAABhYPoz.NkH7XGAAiUCAACJQLYMABDMBIbiLIN5B/AEAIeQCAYooS.DRB+1xgAInAnCtgwAENQEhuINxB/AEAIewCAVIoR.0QbtcwAENwHcFIX/QKILxBuARAkQ.DWuwAD2EAWEBdgfiC8MB+ATljP.BmkD8YH6jiC7IfeKBnBmTEi1.NAaCC7IfeKBnBl6RpV.NACC7IfeKBnBlZxpU.xym6LGjEpHOoZSSwQVwfeKBnBlZsnV.aYyoQVwfeKBnBk5No0.GmMVwfeKBnBkWGnT.DWMVwfeKBnBkWmoy.22xB+w/EG7GB+w3U0alrHw6KBnBm0ll1.1jY0alrHw6KBnBmZsnU.NYwalrHw6KBnBl2LnT.wwYfl3bHw6KBnBnaMnV",
  "BgAAJoja9IHgABh5to1.DTdFjRiUhOoZPEZIHgABhWGnU.BrJRngABg2moz.NAgfrA/kG4ijA/MG/gABg4Hny.BgAASlhA/WB++BjpWxWBIwZBuMD8wbyAABkBh6JoV.BowAAJIhA/WB++BjpWxWBJQZBuMD8wbyAABkBh3JoU.bAOAQAsBh6MnV.NgOFIAAsBiaNo1.GtgqFIAAsBh4No1.NBlvOmDFYEqESpA/GB/IAAsBhTEi0.YRA/NGGgGABiYNo1.1tsQfsPxBuDA/YbmGgGABh3Jl0.BSRcBCACkgQAGABhaNo1.BoqAQAGABhWro0.GwoCAAUmIH7WB+YwEAABh1mqV.aLgEIAKydFjRiUgnUMoiN5QAABh5No1.CU2AABWdVDosaMSkE6hlMRlAAABhWro1.10WNGJSCdQyhCuAhABQQQAAJNAkoID/YH4ihgP1AAABgzljU.BoAACXgggfrA/XBCACXgyDcAACTwIwPzBuAZHnz.NBCggfrA/kG8QowPzBuAVnny.0IH4QPwg/iB+AWKmx.2Q/bcH5DcheMH7DfF+mGoutToYDRl1poV.GgSB+MD8w1F1qdBABkzEi0.2bUPyG4w/xvIw1FsToYDRlXrqV.DQQfqjD8QbjA/YbmGotidBABkXpl0.EH64CEAFJFgfhBuMD8wbiGGoqho4kBk0moV.FwCEAFZNSB+MD8Qw1FUNBABkTEi1.GgID9cBCACmI2A/1SBusDcw1FUNBABjzmn0.IPxYH74GOlYxWBSRBuMD8wbiGGoqtA4kBk3poV.BB+9ZjpgMVgURGH4g3GB+w3EMNRVGkBABk0ml1.0VSB+MD8Qw1FVoBABkTEi1.BoIPxYH4g3JRgfmDcw1FVoBABj4Hn0",
  "EH4AABSRYH64CEAFJEG4AABRhGB+YNzHHcAIWBjaHn1.Ggg/VFgfiDelGB+YNzHHcAIWBjVnn0.GiD8QfjYmAAjoIg/iB/ESkKGMT4AXHcAIWBi5Koz.DRB+IPzYmAAj4Ig/CB/ESkKGMUIAXcAIWBiWqoy.GiDcQbtcYACIQIQog3CB+IWBhUElR.IgfiilyAW4kBj4KpV.GgUESAW4kBjXqpV.LgEIAKzpYH6giQCxABizEi1.0zAiQCxABiZuo0.aZiQCxABh3Eoz.akH8g/kH6xABhWklS.Zh0wi7vBixACMw6Vxd3gxYgBZFyGDFiAFTQRoNABi3Fo1.Zh0wi7vBizACMw6Vxd3gxZgBZFyGDFmAHVNPANABiXKo1.0IPxB+EH6IH6QCAEsdPANABh5tpU.BoQfiD8IPwQP5AIASIfANABhWlpT.aINxBuQ3ZZBvIP9ABg2Imy.NWB+sD8wfhgP9ABg2DnR.CB/IN1gfjB/5mgKsBw1j1Hn1.DQBAfhA32B+M0BVgKBizljU.BxhgFgKBi3qqV.DQVBhgFgKBiSklU.esZiHEmFFNRr/yLCYZBPopqFK+RYT4DMQ4kropqNf+RYRkFRTUCU8iwuMMA84BJjVEqV.BoED8IH4QPxhgHhABiWklU.IH4AAApiMD9xmgKEABizEi1.NAAAFEQAABQhAAYywAuMMAEABiaElV.BoNTKAAxmgBMMAEABh3klU.DTMOJMIuaj/xjPACwT4uahXxjPACZhxJXFzUf+MZ4AQMAEABhZOoz.BpmHEmEXNR/4xogBYJ8XNQr4xogBMw4kri5qP/GNEAIEABg3Eoy.bbkH4GD8Rbx5oosBj4PqV.DTaQbrA/kH4wPzBvbx5oosBjXpoU.2AAAUlyDdYH7kH4wPzBvqbeBoosBj0loV.aMkDfYH5ID8MDebeBoosBjUml0",
  "NnIN1gfyD8MD8wbqUADAsBiVpoV.BtogfqQAAFEdWB/YADAsBh4PqV.BuoyogbtgPyQH6wNzAsBhTmn0.2kG6wP2GB+YN9KAYAsBiXpoV.aGSBvsD8kB+xgbqAYAsBh0ml0.M2AAAUlyDdYH7kH4wPzBupIAAsBh0loV.BrapYH8g/JTBvIAAsBhZnn0.Dbcg/KQAAFJDB/YAYAsBh4PqV.URb1IN1gfyD8AAApQjA/MG/gAAsBhaHn1.DdW0g3WB/IP+UYH5g3sBg4Hn0.G25B+wYP1AGp8ABiYKqV.GttyDdYH8g/DA/MG+p8ABh1poU.G25B+Bg/kAJ8ABh3rqV.abVCDdh/IPxgfsN58ABhXpl0.bJBusD+QflWYcCCfNTUTWvlJGB+YN9KAFAkBiVpoV.0NpA32B+TAfqAFAkBh0ll0.Ksw4EE+amomtfKS2uAhABTFyDdYH8g/Ksw4EE+amomtfKYrgIQAUkYH5g30oA8ABh1poV.BpTDIJ81NRFK+URbJWIN2H8g/KYZBPmpqIpXyhCqMD9huoA8ABhYJl0.BtcBCACjCkG6wP0g/XAQgAoYIwPzBvYAFAkBh5poV.NtcBCAClCkG6wP5B+XAIQAVkYH5g300A8ABh1poV.NrgIQAU4XIN1gfpB+uAhABRwQwPzBu5gA8ABh4poV.GqtgAAFBBYg3YfyD8AAApIOowP2G9gA8ABhYJl1.NZRcBCAChgogbtgPzFJAfrA38ABgzmn0.DZ61FIZp0wcz/eEZwGQbrA/SD9cBCACmgjA/MG9uAAABhUloV.BcAhABWUID9ouAAABhTFqV.FfAZiHElc1NQmv/KottiDdh/IPwAACgQIYH7DdTSAAABh3pl1.DQSA/UUjaMOhhG0BKhgPzSAAABhYGqV.BqIH6ikbRh0MI3gK4BCACstVgfyAAABg5mqV.DQuAhABQ4GlUUjXMOhhHEBCBvsD84UMB+ATljU.aSD+QfyD8AWklT.EH4g/pOQACQ4CIP0QP0wCAE5ELIABABiaNp1.DQQfiD8QfggfpgEAJorIABABh2sp0",
  "0QbiDcAACRYCQ31kG8g/EswGgBiWImz.GvWopDNOmDmf7wj2AjQV8FFIZp0rcz/eEewEopGuYdDCPYCAABGMBswGgBh4snS.161FIZp0wcz/eEfQE+CikM06VuZ/vCPoCUUjXMOhhH0BSgugBg2snR.Mcg/FGhFMPCABj3qp1.NGM0IpgCABi2mpU.pKwP7aEV2gABjYMnV.BoqBgf6EV2gABizEi0.Cki4CEAFJAAACmLQiqAABiaMnV.DSoErQiqAABiWLnU.DZB/IPyQfgAGS0AIiqAABh4klT.IPxB+CD9ED9MAgBOaRmcACIgyWCWAABiaRp1.DRB+IPwQfggfpgEAJo2CWAABh4jp0.0INxBu2JgAIqCQ31kG8g/iBACJEAiWAABhWooz.GiD8QfiH6QfmRacACLg2AABg4smy.kH8g/JB+AAZNwAqKeKAABiYklV.aIPxB+NkMABJEQfogfpxkcACNgqeKAABh5xpU.0QfiD8bIYACWIg/BA/eKAABhYjpT.CkZHAAj4M4yOABHwTB+YP2yGAAkQmD8MB/OUBACcmWkAABh4jpU.g/EH42YwAEmEQfggfpgEAJoyngAAUlwxQAABh5Rp1.BpD8h+NkMABKhIfpB+nKAgBPFUxQAABhZxpU.DSG5DdrhgAJcIAAEuFsTAARKBIbksg3kH8QIARQgFQAABg5Ioz.NIbkN2uGAAkIIitiYACJwJDcQbiD+IEAIowCAVIoy.DSF5C9rjAARSBSFIXpQKILxBuARAkR.bYP2H7DcwfkJxgfmDdheAVhkw.DbB+w/YbmD8JAUhOMD9heATBjv.BrD9huw3WB+xABlNACAWjmO.aw/YbsN7B+xABlPACASjmN.BrDeogFYXsL7B+ASChs.NgDNGaZxMrivTXItNLRq3jo1.NNhA/CB+xBuxBuIP9GaZxMrivTXItNLRqUDmU.azwf+D98N+G/D9maZxMrivTXItNLRp1Cmz.aNA/Uzll5GpjESmEUBJXKoS",
  "BCLnmOlflYEpQi57GmGcSVqR/+ZKZAQRF1IABj5vo1.NAAACSIxoxKQGoZJFQQRF1IABj5OoU.aCEXPMdK/KwJYwi57GmGcSVqR/+ZLEQRF1IABjXkoz.BoJQRF1IABi3DoS.BpwfyD9oH6wP11IABh3Lnx.GuD+QftA/WB/IABg3mnQ.xsbwlgKakBJj3qp1.1thA/SB+IN2INxB+EsBTRgBi2omU.DYwglgKXYBJj3qp1.BcD8OA/1wbnBu4PwAACiIglgKCABi6Cm1.aPB+OB/w3cN+H+olgKCABiWCm0.GtlgKCABh3Knz.BtsEB+RAfhA3EF4gvCBuoIIAUGHBjUDmV.bb8H44H/DdjRiUgBqGVnF+L+G/D8oIIAcEHBjWCm1.BA/JA/EG+kLyF4g3EH6qgggCQHBi2omV.BoAAAEyFjRiUgGoZMhEEACABh5un0.aBlEACABhXDnz.GnB/IP2gflgfiABg4roS.eD94P+G7F+L+G/D/ThgAGHBixim1.aAQH4EB+EDcQXiC8IG7hgAGHBiUDmU.2zOH+N8b8PzzigAEHBi2qqV.DR4P3g/4bsaMSkAahlEcX4v4b8PzigAEHBiWCm0.8H7wf8N2NGJSANQymOL8X8N+H7GjEpAGoZSdOOAAHBiWCm1.0BA/BA/EG6pC8heINxB+SuOAAHBh2omU.0hAAEDgXB/IP2gfvdGBjpX5WBLhWB/4AABg4roT.NQgACCQLg/kH7QPxFWB+AXmnS.1CAAILA8PxB/oP7B+AVloR.DWheG4g3WB+AUllw.G8PxB/oP7B+ATFnP.MIfhA/ZDdkLyF4g3EH7MLCZlisYBHBl5omV.BrUP+gfnQ3oX0L9B+xLCZlisYBHBl0ElU.NYQ/CB+yG7IXkLxBuIP7CZlisYBHBlUDmT",
  "ax+2L8XuDdwfrGvSQHBjYimy.GBwwxA16CABkYsp1.abAwxA16CABj4vpU.lPAAApLYHDFA16CABj5Rp1.DSrYDFA16CABjZxpU.GgAAJMLGjEpAahkmEFA16CABi5Poz.BqlA16CABiXsoy.NY/If0PzD816CABiXLnx.DXD8Qf6D+wf6CABhTEiw.BtszDmjgAwCBi5yqV.GyH6QP9IbiDcQfuaWAACBiVImV.1tszGhgAcCBiZNp0.NbbY/4fhgAcCBh2qpT.Nbx+cD/G/Dfh+cCBhWCmy.SpPgAAVIZTYAAFSFtmP+H554AACBh2qp1.Gm2EPxB+KSAACBh2DpU.DTePzgf434b8P2NGJSA1DJYyAACBhWCmz.1sh+kD8huSiDcQfiBg2omS.BQ/ob0N9B+YEqwAGHBjVEpV.DbBB+INxBvED9phywAGHBi6Mp1.Gm2CD8QbiDcIH5ywAGHBiWDp0.DWxB+iA/EG4QN7ABYBhUDmT.BpQ/UN9B/YBg0ElS.bYIPxBuINwgfjkgHCsHBjaMp1.DTYIPxBuINwgfjkgHCsHBjXsp0.eD94H6gimABgBi2qpV.Nb4fngPwAACiPDfwbqOGABgBiRim1.DWyH5ID/UhukG8g/AAAkwuGABgBh5omU.1sh+kD8huEG4g/AAAlQmABgBhWomT.BpQ/UN9B/IpgBg0ElS.Mx+cD943fDfh+xHkgABh6Cm1.1mPzgf43fDfh+xHkgABh2Cm0",
  "DYw/WB+s8KRsC1ABkWDpV.Bsh+SA/0huxoxKQGoZIhkG8g/AAAk4NnhSNgCABj5ImV.abx+cD/G7GjEpAahkpB4b8PwAAJMPhSNgCABjWCm0.lNjRiUjDUMpMpwixoxKR5qGUIZTY0YlIw1DKEOPzgf43Y0YlIDUMlYPDfh+AABKhkESNgCABjWCm1.1WETAACjCykP0gfkN2NGJSA1DJcIg3EH4AAEtBESNgCABi2omU.GlD9jRiUgNQyXgsaMSkBqGSEGhvoPwAAJJAyNgCABiUElT.NGH5ihCsN1hbB+NgCABhyChy.BrH5D+h+YfiABg4Lnx.bbh/w34b+D8cs4aeYEHBkWqqV.BptwfnA/PF+L3Bus4aeYEHBj4Cm0.NMED8EB+EG8g3cNDCQBiVImT.G2bbbMxZw00ABi5sqV.GtjZD8QfnZw00ABiWEp0.GmEH4QPxDfUQbiD9w00ABh0DmT.Gtj800ABhXtoS.BtgAASnh/4P8buG/D/RigBBYBixim1.a22NGJSA1DJIhA/BAfiDcIG5igBBYBiUDmU.bbogABLFsf8PzxigDCQBi2qqV.1tgAASIeH/g/xuxoxKQBqGUR4b8PxigDCQBiWCm0.JMPD/wf43Y0YlIA1DKY8N+H7GjEpAGoZSdGKA0ABiWCm1.0MaMSkBqGSoRB+ED8huqINxB+SmKA0ABh2omU.NAAAS4WNGJSA1DJcIKA0ABhZPoT.BoRQ0ABg3soS.G/B+8f+D9434b8P3bXHtAABi1Cm1.MaMSkANQys7L3HtAABi4kqV.GNGJSAGoZVHVZHHtAABiZRqV.DRwfyD9oH6wP3HtAABh3Go0.GzEH4ID8QbiC8QXhA3kcOkAGHBjUDmV.G2zJPCwCQBiZRqV.zIfiG8g3kH6fOHKAABi6ImV.azIfhA/IbqiDcQf6yOHKAABiWomV.DQoftA/OHKAABh3Ko0",
  "BGAAIYgIAABSQAAClCY0YlIA1DKTpPnJ5AhYBk6Oo1.aCMAAQzAVeVpPnJ5AhYBk3Do0.aAACGoDj8h/Q/AAAlIJh/PnJ5AhYBkYLnz.NWKAACOQPD8Qf6D+wfnJ5AhYBjTEiy.GgABDkBcH8g/aB/sKsD95AhYBiVmnR.3sFx+Q/ofmH4hYBhVlnw.B4P2QH4AAQlRwACABhzFnV.4H4ID8AAII9A/BgP1LPGgABiYGnV.DXB+kD8AAIYlA/VWB+pZoAABh3mnV.Gmwg/iB+WSABgBh5so0.BhwP0gfgABBhKB+9gfrpQABgBiXmnV.a4f0QAAKI+D9pQABgBh3tqV.Na8P+H/g/4b+DdQABgBhRim0.02EH4QPxgBg2Doz.wQfiDcQbhA/BBhgCAHBi3so1.NGcP+G/DfwfhhgCAHBiXtp0.DwH7ID8AAIOCp4ACABhzFnV.8H4AAerAJQPxgfqCCGgABiTEi1.DVwPwQH4AAQsHoH4MB+oYGgABh4GnV.a+AYAArNwPwQH4AAQ0HoH4MB+oJ4AABh5GnV.0r4P0gfgABDwSgfkqwP1BAAABhXmnV.NpWP8fuD/G5wbuD8AABMQRAAABg5im0.ax/j/h/jdw34fmKAZCmz.G0P6H+g/UN9B+AUElS.0QfiD8IH4g3CBuAUDmR.2OB+ED8AAIJAtA/LA/EM2wiSOSSCBl4GnV.BoHA/iB/B+AAQWBGbYbBy2yCBlVln0.Ntw/kH+g/ggAEGgQwfiGbYZSC2yCBl3roV.DW24fyD/QfwfgAEHgQwfmbYZSC2yCBlYLn0.G2AAAUnh/IP9B/BAAIRAvgMAAUxGD8QzbCYC2yCBlXLoV.a21eH8g/0H8H4ABCYElGD8zbCYC2yCBk3Ln0.NbOH7wPzbCYC2yCBkZNoz",
  "bOH7hvw3eB+eSewACXBjYtpV.abMfsb43OB+SewACXBi5No0.KIAAFJbOH/Dfhv4PxyRgACXBi2qqV.BpXH+P3B+AAAmQ43cG7g/SMAACBh4im0.BoIPxB+ED9lEG8g3MAACBhVImT.BrZj/h+CBg2qoy.BscH7g3cG7wPzRwYBoHBi4tp1.NyD9tA/bA/NRZHgCQBjZmnV.DesBqeDAFABi6Rp1.03qwKeDAFABiYup1.DTZw/eB+eDAFABh5to0.DTOH/g/DAFABhXtoz.Bs4fvB+aKCkAABiYtp1.abMfnB+KCkAABh5to0.EH8QP1EAACkuY4kAABiYMqV.NBB+ED9RAAAoiY4kAABh3sqV.DWoQfiD8IH4AACbCIN5Bu4kAABhVImU.bj/H7g/pcbsaMSkDUMjMC4N3B+kAABg4imz.BrD9h/YPzDexbB+ASChy.Nx/j/h/jdjRiUgahkbgeG/D8AWCmx.DYIPxBuINwgfgwCCYCziXBkZso1.0zh+4b8N/B+WCCYCziXBkXtpU.BrBB+INxBuED8CCYCziXBj3soz.M4fuG/DfwfhjQgi0MWEHBlXtpV.DTivU0wziSuEWI//5EEBcWCmmGcSVvixH//IggJh+sD9oQRCBaQBj2Do0.aof0P9B+AACNDQ30H4QRCBaQBjUElT.wQfxA/AAAE5MfZRMBaQBkYMo1.DZw/eD8dbxBMBaQBkaNpV.BqoIPwgfgAACeJjxBMBaQBj3so1.BsZMaMSkY1DJkND+h/oPwAARUGhvoPwAAE+HxBMBaQBjUElU.BrKw/Yf2D9jRiUgahkXBYbiLYPxBMBaQBiyChz.HgP0QH4AAQ1AXBBBcByQBjzFnV",
  "BcD/IH4AAQ3AWgflgf+fw2exiiOG2Bm4GnV.3wfhA/AACHIDoP1bB/5/DZ/CiOG2BmXmnV.0x/j9wfgAAJkON2NGJSBqGRVAXBu4P2NGJSBqGR8F/DZ/CiOG2Bl5Cm0.NEPyH8g/ZSG4AAIhAyDeQfgAAiuAjZ/CiOG2Bk4omT.ax/j/h/jdjRiUgahkWQHhvw/Y0YlIGoZEYF/CiOG2Bj2Cmy.GkPyH4g/IblCiDcQftgqiOG2Bi2omR.0GBcbkN6G4AAeKgCYP2G6iOG2Bi3plw.DcbkN6G4uApg/YbuG2Bh3Jlv.NthA/CDcQbiD8eACgVhpJjXuqV.a2wQH6ID+QbpBvIPygRgBh2In0.NttB+ob0N6H54AAVhpJi2sqV.az6B+qaA/UG5QbqD8RgBhWomU.MwQH6ID+QbpBvIP7ABwdYBiWIn1.GYQP0gfseEgAUR0QbhBuIP3hAB9CYAAdYBh6In1.2wgfpA/Y8JAApiINwg3EH5YOABgBh2In1.2ED9IH7HhIAFCEINwg3EH5jwSABVERAABgBh4on1.GtV6D8oH4AABRhobqG9D97CgA8wdTAABgBhXomV.Bo+B+x4SABShPAf0vg38G5gBgxim0.r3SiGD3BMP9AYBYkBiXDpV.CH7VCwBYkBiXupV.DQqIABYkBh3KpV.aPgfngP3BucG7g/JVABg2Cm0.IfivdKIYP8FQ8AOFGBi3upV.GgoAA4kBh3MpV.LgfseEgAUxHAfgAAFMXBvrg3cH4AABThcAAABg6Cm1.DR4P2PCQAKEJwPyXhvw34fiKAVCm0.NSD9wfqD8WB+AYroT.aCB/4P9B+ATFnS.DRB/w/ofrB+AVloR.OEw9GqbDRgBl4jp1.aAEw9GqbDRgBlZElU.GmwwH49GqbDRgBkXDoz",
  "Dj2AgBgBi4klV.Z6AAAJouPoABgBiZuo1.0xkZOgY6V9KwJ4voABgBh4KpU.BpmEpgBg3Koz.BtgAwoAkABh5uqV.BtnrwPzwPyQADFABh6Np1.1tn4P3g/DFABhWsp0.NthA/CDcQbhA/PABRoHBiXjqV.a2CA/BAfyDdIN5B+1gxPQLEMmwqqFABhWIn0.BvYH7YH5YP1PABaQBiSCh1.30D/oH6g31QbqD8p4AFABh2omV.a3kD/IH4AABTGQbpBvIP3hAB5ICAAAUYVAAFABhaIn1.a2ED8IH5KINwg3EH7wgA8sBpVABg5on0.NPgf/A/cG5wbuD9RVABg2Cmz.DbaD/QfqG7ob0P20BgBABh3omV.GtgfvYH7sH5gBABhSCh0.MaMnQMdK3SsCktAABABhYDpV.BozVBABg3Do0.Zm8D8oAIAUl1AAACBh4tqV.DTMFAAACBhZuo1.BXujEMHtgIMB+8BYBYBh3Do1.G2QP2kG6QftYMT0CxDJiC4BgBYBh4on1.baCtgABYBhXKo1.Btlex0ahg+EB0H+g/UN3Q3oftoQHAABh3omV.TpgAAKzor3RiGD4wEr2OjUMHxgKwP3gHAABhXDo1.Rk6BjpWdKwKzuwP2PBIAFcdgfgAAJtA60tg/cAAABgyCh1.0uB+x4kACdg3A/AAATsFwbmK4N3B+AAAm8CAZim0.NPB+x4kACeg+D/ReG/Dfh/EKAVCmz.bbBAfggP5BukG8g/SCYAigRgBj2In1.B0D/egfqDcoN1B/IJgOARgBjWomV.HwP2PBIAFZ+B/vg38G8gmBIBgBixim1.HwP/gfuDc4N3B/sgmA4FABi2Cm1",
  "DwfseCQAKz4P94b8N+H6snlWfvBgkBk1Cm1.DSQfgAAJ0Lg/UH50DHSulYESwFYH/lWfvBgkBkZLoU.DXLIP3B+oPwAAImgKwP1WfvBgkBj4mnT.GhB/w/ofnQMdK6VgRPAbB+fvBgkBi3LoS.Bog/4f0PyILYP/BgkBh4GnR.aIN+G9DdYH5gkBhUllw.BmGP5HrALCQXjZQo1.Bpw/fA/cN3dYBYKBi1Cm0.GjD9sD8w3dYBYKBiSChz.GYY/ELo4ACQXjZQo1.GjhTnAAKBi6Kp1.BoBTnAAKBiWqp0.GgSjnAAKBhyklT.BrYKBg4Noy.DwH+P2zg3cH4SwbQaABi4im1.D1gJY8AABh6Qo1.NbAZY8AABh4tqV.aNhY8AABhYNo0.NBA/8H+g/8AABgzFpT.8H+P2zg3cH4QRrQaABi4im1.HrAQRIAABh6Qo1.a2AwRIAABh4tqV.abARIAABhYNo0.aIP+H9D9IAABg1lpT.MIfmkG8g/DNNeAABiYon1.GgNNeAABh4Po0.pJjwkACkhpoAABhaQo1.0VBpoAABhYMo0.ZnnSuEWrvh6sAjeZh0rhFr74erAOPzg/FPDWgABiYNo1.aQ/SD8KWAmgABiYPo1.1UFLAAABhYMo1.DQSgAAExBAAATsGQCAEigbAAABg5lpU",
  "GgYuiyAQAkcCrywUSCBjWlpT.NCD9w/ofpC2D+wUSCBiTEiy.DSH+P0fjD+wUSCBiXLoR.3j/h+xvi/F/Dfh+sAXbmmHBj6Cm1.Bsh/kD8IbyDeQfvCAD3YB0RwAMbYBi5on1.03j94P8b8N+H5wAMbYBiWCm0.1sh+ED8IbiDcQfvCAD34BMbYBh0Dnz.CU2PZIAFU4BLNADYABiVGp1.NN8PxwH+N3Bu4P9ADYABh3im0.NsIPwg3EG4g/PPAaUBpJjXtqV.NNiD9EB+qQ3kG8g/8BYABhWIn0.Bsh+kD8AAApJDdjxIAE2EQbiD94QAfJAMlgAABhWon1.GlD9U0B/Q30G9gAABg0DmU.G2xB+EG4g3CB+eeAUSGHBjXjqV.02IP0QH5DdIN5B+Y8JAAoj4BRJYBiWIn0.bEH6ID9jwkACkkN0g3kH5jwkACmMngPBYBiWIn1.Bpuh+KA/VRuUG6g/EvgPBYBh3omU.Bsh+kD8AAApJDdjxIAE3BEG4g/eEAH1QCx4SABRhk8ABYBh2on1.DTaP1Sgfo3AAATkGhvQ/ewoAPrgGl8ABYBhWomU.aGPEgATsGxbB/YBgyDlT.Btvh+4b8N/B+WaAGQCXBjXtqV.NN8PxwH+N2L8XuDdwf6AGQCXBi3im0.BthB+EG4g3EH554DVgTpJj3tqV.GmxB+iA/VIbpBvIP/ASACBh2In0.aAyyACBhSklT.WSAABiBiSklV.NbIfpA/AAATRIbhBuIP3hAB+cAyAABiBh2on0.Bvh/cD/G7F+L3Bu4PwggCysCXBj3im1.EH6ID/Qg3kG7WDE9AsQyZgiOAKACBiVIn1.0AAAKYgAAJqCJoAACBh6ElV.aASgAAJuDoAACBhXklU.aUP+U0B/Q30G72FAB/EAiBg0DmT",
  "2xB+EG4g3EH48c4GrsVhpJlXuqV.bof6aA/RuUG6g/8cIAsRgBjWomV.NNkP0gfkNwg3EH7wgA/uAWPEgATxcIAsRgBi2In0.bIfpA/Y8JAApJDcINxB+8IAP8gFjxIAEyGRwgDRgBi2In1.BptH5QP1UbqG9D97CgA/2AQAAE2FwgDRgBiXomU.BoBQogDRgBhyklT.WjpohhAGAQr3TiGD/4BK9jp1DB/8AsPyumgGEAYBVIgDQGBi3Dp0.Bvh+eA/xucG7g/AAATR0dIgC1ABjWCm1.2j8oH6N1Deh+9hQAeBgC0dKgWCABjXomV.DaPxQPyN6G9D97CgA8FAFYjpEACABjVImV.DW8fqnA/1xvw34fgAAJsOjpEACABi1Cm1.aGVh+sD+YBACcQLpEACABiXjp0.CkgAAFKFjwkACksP1gfzAIATmBUJEACABiaDp1.NCvKw/sH8wCAE6gZEACABh2Dp0.GjD9jxIAE/BMXxWG9wtg/EACABhSChz.0h+x+j8YfiABg4roS.NK8dBOkxHqeQLgFpXjmJ0mI9TyBcAtK8cROkxHqeQLgEo3sdJvQ4eJgCj9pXjE6TEeJ5AuAVB+0rxkE6TEep5AuASvY6VQweJgCctAAUJNjXMpU.DZ0P9B+0buhvQ/bUGQzywABjXomV.0AGQzywABi5upU.FJMeEgAUxAAAFMZQAAjGAqIUZpnSuEW2XfFJkM0zpXCLZd8RjASQzywABiaOpV.DVTHhIAFCESygABGUBkM0zpXCLZd8RlASQzywABiXKpU.aGZ50rhFq74eOgCN5mHSuEWvvh46AOPwzywABh4Noz.NseEgAUoSUAAI0gLk1gzTOJK4Rejf/kaQFteMTEBYhlKGTxiwABiaOpV.1tjwkACnCSgABGsBcmsGaZxJXCL0b/8jWAteMTEBYhlOGTxiwABiXEpU.Br1IfjxiwABh4Poz.2AAATkIH4ID8QbhA3eEAHkoAqSGAQwRgBj0Dn1.2wAAE0RB+ED8huEG4g/eEAHk4A6pIYFARgBjWIn1.nQ+D9jwSABWfgf7w38G6khgcBgBixim1.J8Pg/+B/jc4N3B/qkhgUFABi2Cm1.ExB4fseCQAKz4P9xvw34fqqSGCwABiVCm1.DQAACdCAAAmYLHiQAJ0ISGCwABh5wo0.DXKooGCwABhYMoz",
  "Ga1iYfukDgKBlZEqV.M9OCYfukDgKBk5KqV.MeEgAUKBAAAFCgZQAAiBALTXjExAWIZQoFwTDckDgKBkaOpV.0Y8JAAocCOFlAACIMAjXjExAWIZQ4ETDckDgKBj3GpU.GsGQUlPQWp5JYE14yCkpiC1PJLAkkoBDCSwOiYbu6QaABk5ElV.SD9wfqD/Vgf6Jh+6QaABkXGpV.GPCQAKNAgAACjQMoAAREgHTXjExAWIZRoHRMNyQaABj3KpV.aAAAJiCIPwAAJRA8P6H5LYPxMNyQaABjTEi0.0h+AACI0A4/R+MUw/NyQaABiYroT.aAACI8AyD9wfqD9UKsD+QaABhVmnS.GkPyIFx+j8Yf6ABg1loR.xjwDEeWABi4jp1.DTMDEeWABiYNpU.SD+gAgBSQuAYiwABi3uqV.BooAIAUROAYiwABiXMqV.NJB+4P1B+AACLDqWB+YiwABh4mnU.Q/AAAKTj9H6JAAI0Jh+4CiwABh5ro1.0VEH/D+h+AACPCsH6iwABhVGnU.aIf4/R+iQACIgmH6iwABhXLoz.DQg/4f0P4woABEwSiwABhVloS.ETPOlcJTvB62AKLzMOlcJXvB62AKwP3gkAABhYDpV.Bto/R+UD9o3dDeh+3YWACABh3omV.bWFXAACABhYKpV.DQCB/4P9B+AACNgiABgzFnU.Qf8P6H4AAI6CAAAUmwfqBg6GnV.BB+AAAUR4f0PySaV44icpiG9TyiYDtg/kAAABgzEi1.GgIP+H9D8AAEQgdbB+AVGnU.0h+x+j9EgAERgRh+AYLoz.aQ/Y/R+jCgAESgRh+AYroS.kH7g/UH4AAInAlgf6AY4AKBiYGnV.hHAACTgiD9w/ofkk0rxxE5TEN6nlHQHbB/oBmgABhzEi1.DRD/H6P0SAARWBhHAACUgmH5mgABhZro0",
  "EiEh/KcI+AAFJx+j9EgAEWgYRwAAlYJh+YPgNhEHUjxnBm5ro1.BoAAEmEh+rj9H6MKAAReBAAAloJh+PgNhEHUjxnBmZLoU.0AACVCQ/x+j9EgAEYgYRwAAl4Jh+NhEHUjxnBlXLoz.bykP8fo/RhQACMwIQph+NhEHUjxnBlXLoS.BpDeoXG6NwAAQ/gEwfsNxEHUjxnBkYJlx.DSG+N0bgEBTB+w3HUjxnBjXJlw.0QbovfwFoX0N6H8jxnBiWAkP.DeG5DeheMD/xnBhzljO.Y/x+x+x+aHwBiQBJjWjqV.NGN8b43cN+H4+AMGABiRim0.BpQ/ofqH+g/MGABhVEoz.Nnj+QfqD8Yf2ABgHANiXuqV.1uh+IP8biDehuMD8wbmAsBhXJn0.bofiD9jcQb0NwwPzBuaQAAsBh1pn1.2cP4gftA/1YH+gAAsBhXuqV.DTQfggP9eG6QNygbrA3sBgzmnU.2eP5B+UH4YP5ACxwsBiXuqV.DdD8Qf7jcQb0NwAACiIwPzBuoABwsBh6HnV.Gt0PxB/jcQb0N9RgfmDdwsBhXnnU.Dbx/IP1B+DB+IALaABh4PqV.1uh+IP8biDehuGB+YN7aABhVpn0.G6H4g/xuINwAACk0N1vCIAKYjA/MG6gAaABhUln1.NbofiD9XG4g3objA/Yb6ABg3Jl0.B0PxB+t4RABScbiDdQ3W8IgAowjA/MG/gAAkBhZJn1.dD8QfreEQAURxuIN1DdbwiAClCGB+YN1MAAABhZJn1.Gt0PxB+AAAUxxuIN6G4AABThVGB+w3kAAABg3pl1.00H4ID9bwiAChDw3SBuSlA3WBuATmnU.Buh+IP8biDehuAAAUkYH5g3kAWGABh3nnV.BQ/EH7xu6G4YH5g3kWAGABh5HnV.EpsAACs7Q/EH6uNxBvQ3AAAKYjA/MG6gAGABhVnnV.BpoPwQH63hEAFJBJeG6QN5FDAfmABgzljU.DQg/EH4QfxA/LCmABg5MoT",
  "aEH4g/CD8IH65CYLbYBj2DoS.Nob0N1DfQfiYLbYBi0ElR.NEG4g3EG4QN7bYBh0DmQ.NmY0FAWHCBi6Rp1.1sw0FAWHCBi4GpU.GuD9wfjgPxwH4IAHCBh4Noz.BswcMsAHnCBjYmp1.BrYAACaLMOeAAHCBiZwo1.a3GWAACeLMeAAHCBh4wpU.DWyVmHCBhZQoz.DM4Pw0KFA8wCBjYOpV.GnB+4P3B+OA/FEgACBh4No0.Db4fvhvIN9Bu2MD8wbiDFgACBiVpn1.NbfD943EG6g3bGB+YNzFgACBh3pl0.BxkwAAUmMmAACmLBo8AACBh4wpV.01SVg8AACBhZQo0.aFvEQAT4fB/yiBgzEiz.5ammGcSX0mxH/+Q8EymjE6k2IdXyHgnPU0wziSuk2I//yHgqaMVJsQankPBBECMAABJi5yqV.NOWpphnEl9JsR//kAgTKaMTqTYh1fIBAnPU0wziSuk2I//yAQKmjFSbEGp5AIEMCMAABJiZxqV.MP2H+sP2H5QMAABJh6Dp1.0MP2H7D9h+MAABJhWDp0.NGG7Dcw3ZbB+ASChz.N4f8P3D94H4AYtoS.cP+H7h+4fgjj+UBYBJj4No1.GmP8fsfsfjj+UBYBJjYtoU.KEAAFJ4f8P3D/h+WcdQBYBJjWqqV.aK43xuAABIhxuxoxKQahkIgXBu4PzjqAFABiYCm0.BoIPxB+EH4QPzqAFABh2DpT.0EG4g3pRBvIN1ABg1ImS.G4/x+x/w/FABg2qoR.bjfG+N2NGJSDUMhkDw34flABg2Cmw.Ch/Q/UP6H7nBfCLQeBJk1EqV",
  "DRQ3obgABBGhvoPylgEFABiUElU.cP+H7h/KcIsaMSkeahlJeB+GKaAFABiZto1.GhB+IPwg/iB+KqaAFABh5MoU.Brh/w/cP/B+aAFABhWqoz.Bog/EH4QfhA/FABg2DoS.DwfhA/0H9g/kUEC0mABjTEi1.DeH4g/x+Q/xuQ3objB+w3UEC0mABi1pn0.G23B/IP6H4w/EUsAUmABjXLqV.OH4g/x+Q/xuQ3AAAKI0N9MH7DcRTQEmABi0ln1.G8PxB/j8h/rjchvQ3MH7DdTQEmABiXJl0.HD8Qf4/IfreEQAUnG5DdQ3MH7DdxRwCQkBi0mn1.C3giACs+D8IH+6D+wfuKOAGABiTEi1.3wfhA/cH8g/W8IgApj4Nwgb66DewbqOAGABhzmnU.OH4g/x+Q/xuQ3c8x0rDKwKTQ3MH7DdxTwABkBi3Jn1.DwfhA/3Qf2D9xSwGAsBizEi1.8H4QP3B/IPwAACmPg3CBvowP3FLB4ABiTljV.BvD8Qf4/If43Ib0NyUwfsN1LB4ABh3nnU.HD8Qf4/IfgAAFJxuQ3W8IgApNDcAAAowmD9hupYAABhaHnV.N4fiD/H5D9XG5DehvSmD9hupYAABhVnnU.GmN8bgAAS8HG7GjEpBqGQjAXBu4P2NGJSDUMgsDYAABg4imz.aIbkNwhSG4AAQaBkG8g/AACEoCAYImS.BrG+N8bsaMSkGoZCcB4b8P2NGJSDUMg8CAWCmx.NIbkNyG8Qog3EH9IKAWomQ.MP2H5h+w/UUMUlQHnFxJlyDlV.bfA/SBu8G6g3KKGKSo8CqBkzljV.aKKGKSoDyqBkyklV.bqooYpKgPWBkXElV.DWYcHSi1keIMLAoYpKgPWBj5xpU.BrMODpRayPEKFgYpKgPWBjYjpT.QgPz4D8XGSEqAFsiBlVqqV.DXGSEqAFsiBk1GqV.gfreCIAKz4P9cZISoD0iBkTEi1",
  "GgYH4wPxgf6EgACBhyDlU.DH5DdjdG5h/+h4dHhRw1k1HnV.08H4g3ODehu0PDo8KKBjzljU.HaCgAKBiXKqV.NAqaCgAKBhyklU.BA/eD8AAAUkYH7tDwWABiTEi1.NAAACiIAABShdoWAABh6ElV.DQGvLoWAABhXElU.2ReH/D/h+eB+WAABg5Noz.3h/w/4fvB+WAABg4Noy.G43xvjc4N3B+AYCmx.HD/h+4f+D9p/ilgABi2lp1.4f8P+H/g/3Two4BgBi2qp1.BoQfiD8IP0QPzwo4BgBiZQo0.Bpw34b8N/Buo4BgBhximz.EH4g/UUg4Si1yQ4puAiD8IPxTwoIABJi5Qo1.DSikHCUWuSHFOQEAAEaHG+N8bnBu4PwAAE0fClgABh5im0.DQAAI8ON8b43cN+H+qlgABhYimz.0QfiD8QfggfilgABhYNoy.Bog3EG5ikN0g3kH9gABg2IoR.Eg/kH6QfyD8EOHjsABJjYElV.04f8P3D/h+OHjsABJi4Np0.aY3xvjc4N3B+8agABh4Cmz.KH9D9Q/UPyxbWe8ABJj5Mo1.EH4g/0QfogfpgEAJorND0gABiaQp1.DQQfiD8QfggfpgEAJ4tD0gABh4Np0.aEG4g3AABHhIbksg3kH70gABhWooT.G0P6H6h+0H70gABhWDoy.UP6H6h+ofigqZoTsABJk6Mo1.GgAAEkcb43xu4N3B+UFTNCagABkZCm0.BrH+P8fnB+FTNCagABj4NpT.CD8QfhB+CB+WFwdCagABkaQpV",
  "E0dAAAkw43xvjc4N3B+cewiP4xAdYBl5im1.NBB+IPwAAE8RB+CB+ewiP4xAdYBlYDpU.aSgAAS4cb43xu4b8PwiP4xAdYBkYimz.JCDjfG+N3Dfh+oIgiOLVAdYBlxim1.GiwP1gfmD8MB+IgiOLVAdYBlWDo0.Dh/w/4fzLQkRwVJvyQ4qNALwPxQRBWyj5QHOGBm4NpV.h+Q/0h+kH6coCAEyEoIgiKPlAdYBl5wpV.of0P9ofmgfgAACmKgiCI/lAdYBlaMo1.BpQ/of0P2g/EoiCI/lAdYBk2so0.BpDchuAABLQQAARaBIb8sg3kH8AQAhOAiI/lAdYBj5IoT.DSG5DfxQAAReBIbiDcQfwBACFIC/lAdYBi1IoS.bELQ3ob0N9BvBgoAQrAVAdYBh0DmR.QgPzoD8bAAWHCBi1qqV.DbAAWHCBiVGqV.BA/W8EQAVnQf7YAAwCBhzEi1.BoDA/GB+MD8wCBhSDlU.2IPxBu4bo3AwPzBu4ACgKBh1pn1.GtiD8hu4bo3AwP2G6gKBhXpl0.bEH4g34bo3BgfmDcQAskDKBi3Jn1.2CA/SBvvg3UG6wN9AAkDKBiTmnV.Yg/EG/DdG7nmOlYMrArIMD8wbmAAYDKBiZJn1.BsQfiDfhujfSowPzBu4AADKBh3nnV.NiD8Qb8N0bhgfmDcQAXQFKBi3nnV.NiD8Qb7w3RuGB+YN3ADQFKBiVpn1.GwQH4QN98G6g31GBuoAAFKBh0ml1.GxB+IN+G6Ny3giACsreCIAKkIwPzBuYADgKBh1pn1.BsQfkN94bo3KsowP2G9gAAKBhXpl1.NAop4KBhSklU.QP2g/AAAFJGB+oAClABhzEi1.GgAABREAAApoNgAFABhaElV.BoDXxVABg3ElU.DRB+IPxB+iB+FABg5Qoz",
  "Dh/w/cPyUVOEo+CGFLIBeB+Ok2iQYisC0Bsb4ChQ1kaNp1.Bpw/4fuH7wfg2N8CQBi2jp0.LB/YP1g/sH8gMh4DhxJjyDlV.FEWQiABGIFhuw3AAATIWG+2D+QGQ8CQBiyCh1.NCD8QfiD9ED81GQ8CQBiZQo0.GuG/DfG5wbuD+lGQ8CQBiWCmz.GiD8QfiD8ED88CQBhYDoy.GxB+4P1B+Bg/kBwtIgCBjYvqV.N4fiD8h+Q34bqDdYH4YH5g3tIgCBiVpn0.NuQfuD9QfgwfqABIgCBiXLqV.N4fiD8h+Q3VxvQ3sH4wPzBvIgCBh3Jl0.Dh+IPyH5DdbwiACk8N1BuWB+MD8wbqAAkHCBiUmn1.DbiB+8D9oH4zqAgMFEVgfqAAcJCBiXuqV.Dh+IPyH5DdbwiACmPDdQbrA/W8EQAVkMD8wbr4AAgCBiVpn1.DeH4g/IfkNwAAChDjehvYP1dRgfmDdQAAgCBh3pl1.3wfhA/kH4QN1vCIAKMJwN2gbsrYD9YG4gCBhTmnU.bcg/cH6g/DNBpBOopiLq+RLARh/IAGAsBh3uqV.eD8IH8g/CBuAAAUR8G+g30MB/IAaACBhzljV.DeH4g/IfkN+G6g3WB/qMD8wb6ACBhXnnU.HD8QfkPyG4AABSeG6g3W8IgApKwPwAAChCMD8wbiBg6HnV.N4fiD8h+Q3V4bqDdYH7KMD8wbiBg1nnU.04b8N8buDdwfiBg2Cmz.MP2H7D9YH8IgghCCAQhTBIAA1i4Do1.0w3YbmG6wfuStgAABiSCh1.NMZoNIJ01MRdXyLYCY4NIKamImp5FsBStgAABh5Kp0.EZGAACuOrIRAAi6AsN2G5huAAAmQ2D8QtgAABhyCh1.1UNy4NMQ4kvmpiP/+RfARmg0gnTUxF1fIvgIbnwaYhxJXNTEf/8i+Ajg0gpqYiankXwEtgAABhYqp0.DRQfqD8oP1KAWElT.HLHAzDpfSbf74hNAJhwY6k2ujxCaAXPHAzDpXSbf74hNAIcGUm00OITQCGFAAeBJiZjqV.NPB/4P+H54H4oACQBhWsp0.4b8N8bnBu4PxAiMACQBi2Cm1.KH9D8AAAojQ/NA/TAIATIdECoACQBiaMp1",
  "aUP6H+tD9oP0wCAE2HQ5gFABiWDp0.BoAAErgaG9DdG9KoN1B+ODRMRMQyNoC5gFABh2omT.BpDchvkKQ3SDeQfwBACFkAshEACN4C5gFABh4ooS.NIbkNyG4QbiD+AIAQtgFkIgARxAVABg2IoR.CD8QfhB+EH5pIN8ABJi4DpV.NWD+wfsP1gfpBsgABh2Do0.0yEQAI443xuAACOON+G/D9sgABhVCmz.EH4g/CD9ED8GD4EgABiZwpV.Nof0P1D80D8D4EgABh5so0.BkIgAR9AWG7DcAACPoCw3VQpBwZOLdmhxUhAGwfuaAkgABiSCh1.pAAAURof0P9ofmgfgAACZC54EgABh5so1.DdRB+IPxB+CB+RkyHEACbD4EgABhYNpU.2h/Q/oftB+UsgABg2soz.GiDcQbshEACKgkN0g3kH8AQAhvALIRAAiFAMgABg2IoS.1G6N3FRuUG6g/gwUAIcQCHAsgABg4ImR.BA/cP9B+sH5mgFpkUGBjzEi1.GiD8h/Q/Ib43obo/MP2G+gFpkUGBjVpn0.bcg/x/Q/DD+zgAUmABi3LqV.IPyH9D8hvjehuAAAURUH+mD9hvaQAmSQBi0ln1.Bog/If0PyG+uN6G6g/MH7DeQAmSQBiXJl0.IPyH9D8hut4RABScb0Nyg/MH7DcQwASekBi0mn1.BA/W8EQAVnh/qwfiGACSQBiTEi1.DQgfyD/QfhA3W8IgApjw3KBvrUD+wbmACSQBhzmnU.QfkP6H5DfG9DdzzHSsMrApKg/MH7DcTQAGhkBi3Jn1.BA/cP9WD8RwBQasBizEi1.BA/kH+g/CBuAAAUx4b6DfRgfiOAKCQBiTljV.0QfkP6H5DfG9DdQfkpg/YbuAKCQBh3nnU.IPyH9D8huAAAUnG9DdbwiACkqD8AAAowmD9hvoACQBhaHnV.DRB+Q/ofkN1cb0N1B/SmD9hvoACQBhVnnU.BpDchuEN5BvIP4AgBAPAFkIgARSgGQBg5IoT.ED9w/0H6wf6GADmABiTEi1.g/ofkP0fkN6TjQIAU8HG6Nxg/Yb6CAEmABiXJl1",
  "QP9B/IP1B+EDdbwRABWeG+g31Wwb6Wkc0GABjTmnV.g/ofkP0fkN8bo3aYP2G+lpHBBaABj1nnV.ED/QfyD9QfhA31XhvoNxgf6WkcMaABjTljV.CD+h+Q/R+Q3W8EQAVnG6N91MH7DfS0jggABi1HnV.aQ3IbshEACIYCAACLQJDeMmQ4gAT4ZBvIP4AgBAdAFkIgARZgG0jggABiZIoU.GgAAi8CjdG4AAIigKNxFUG6g/gwUAID4AgAAi1AMjggABh4omT.DSG5DdkIgARHAQAARiBIbiDcQfwBACBCALIRAAi3ALggABhVIoS.BswqN0bkgqN6G9D+DBQAgRgC5AogABg1ImR.GkLyF6LyUBaF9Deh+AWAkQ.DcXovYfonMH7DdheAVhkv.BuL0XsP8cBUTmD9heATBju.BuL8TgAMKEAHE/C/h+ARghN.GovROicheQ3IflGAKAVAkM.BuP0TsP8b4vxOAThkr.BuNyH/D/h+ASjiK.ah+fy+Tx8AnQp.ah8hOQvIfxcAiQI"]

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
  let text := (((cells[k]?.getD "").splitOn ".")[i%32]?).getD ""
  decodeRanklessCell 21 i (bases[k]?.getD 0) text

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
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 128 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 256 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 384 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 512 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 640 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 768 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page7 : Segment 896 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page8 : Segment 1024 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page9 : Segment 1152 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page10 : Segment 1280 128 :=
  by apply eightBlocks <;> decide +kernel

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

namespace Erdos64BoundedCycles.LocalDistance8

open SimpleGraph

private def cells : Array String := #[
  "g/4fqH4sEewf6EiD9AQBjZnpV.DQECP8EfoI/kiD9AQBjXrnU.II/hHaEegIABSdgj+8kQNAQBjXkqV.Gggf+D9XQf7A/8kQNAQBi2Gn0.Bog/4f0PxYI9g/kQNAQBiXHpT.SEdwjlCODCPYYs+ADlANkXkp1.NSD9wflB+DAjrA/MWfAAQBi3npU.GyD9wflB+DAjrA/WfAAQBiZMnz.EH/D8ofnyOhTJKwEyFYI9g/kkQaAQBi6HpV.TRkH7g/1QfgAAE2EMCOsD+ySfAAQBi5sn1.aEH/D8AABPGh+fI6FMkrAToVgj2D+SfAAQBiXHpU.0lEH/D+h+5Vgj2D+fAAQBh3Mnz.NEG/DdQ3DAj2DcQBg0Gjy.Qj8R6I4MR/SBAEoDANj3uqV.aIP+H6h+sH8gQHAcBiWGn0.iORHIfkPwhuIXkLxBuIPxCOoYAIBcWBjYJo1.QjiEcQfiD8Q3ELyF8g3kH8hHU8DBgcWBjWpo1.FEeiPQ/2h+ob0L6F+g30H6qhgBgcWBi0jm1.OI/Efh/j9jdi/F7g3cH7hH1SQ0AcWBi4ioV.yPkfH+4/xuxfi/hvw/4jqqOAAcWBiXCoV.0h/j8ofqUMEcwf2ALBgBh5spU.GkP8flD8GCOYP7BgBhWHpT.BEcRHEPxDchuIPxCOWNAAMm2BjYjqV.aIRyH5D8IbiF5C8QbiD8Qj2AIBcWBi4Jo0.QjhCOEH4QbiDcIH4QR1hwYMEm2Bj4kqV.NCCOIPxB+IbiF5C+QbyD+QjuDBgcWBi2po0.EEcQfiD8QbiC8QXhA3MSAhgcWBjUko1.QjkPyH4AAAoiQ3ELyF4g3EH4hH0xYBgcWBi4Jo1.N0I9D/Wh+ob0L6F+g30H7LYBgcWBiUjm0.4j8Rzh+4b8N/B/4RyQI0AcWBi4wqV.N8I/D/H7G7F+L3Bu4P3COqI0AcWBiYioU.4RzhHOD/G+NzgfyFAIAWBiYLnV",
  "Bwj4/AAAKI4/3G7F+L3Bu4P3COAAAUIZChcNwRAJTWhmaCoV.G8R8f64/xuxfi/hvw/4jsqhcNwRAJTWhl3CoU.a+UgACdgiD/h/Yug/AAAk0CLhuCIBGGhkzljT.GkN8bqG8wR3hQwI4wP2G5uCIBGGhj3qmS.0huReUEehfQ3ofiIBGGhi2gkx.Nxuxfwv4b8RxGGhhxghQ.CwjsRzD9huw3sH7Ed4UAGdohJj6DoV.1YR2I5h+w3Yb2D9iP4UAGdohJjyDoU.NBAjhBHCB+EDcIG4ID8II6gAyghJi2kpT.QI4IH4QPwQI4RzQAkWBi5Fp1.RBH2II6IH4g3EG8QP4gjgAAJoiKAAkWBiZtpV.NWEewjrB+w3Yb2D+wjwkMTU0iDJ4qAAkWBh5DoU.DQgjhBHBA/EG4g3CB+EEclkWBhYNpT.GhA/CB+EDcIG6gBg0kmy.ECOED8IH4IEcJ488AWBi5Ep1.G7BH2COWB+w3YbrA/WCP488AWBiWjoU.0ECOCBHBAfhA3CBuCA/88AWBh2kpT.NgQI4IH4QPwQI4ccBAG2Bi6Sp1.1gQI4IH4QPwQI4ccBAG2Bi5Pp0.bEI7wjqH4QbzBHMH/DdTQMWAGhi2Gn1.0KeAKQABiXrnV.pjsEfYI5YH6wP1gj6p4FgABh2joV.BsQRyWII6IH6IH8QRwAACdD4FgABhZtpU.BoQRwgjggfggfhBHctgABg4NpT.IR6I/EcIPwg3LBHcH/DcQDxAGhiaHo1.II+hH8I+pA/CBusD/wb6CABAGhiWGn1.BohHoj8RxB+EG5YI7g/4biABAGhh3Ho0.BIR1CO4R2g/SDcMCOMD9wbyCAgAGhiXno1.GyEdQjuEdoP0g3DAj+D9wbiAgAGhh4sn0.BCPRH4jgAAFJEH4QbvidCmFKwFMVgjuD/hvIYAAGhh3Ho1.NEI9EdXiOIPwg3JVgjmD/huYAAGhhXMn0.NkH4iyD9IN0g3kH8hHAAAkUCAZJmz",
  "0QfiD8INwg3EH4hHOFnQAQBh4Jmy.G2D8INwYCOMDcQBg0Gjx.wEEcED8IH4IEcEccBQkWBjZPp1.CEfRCOEH4g3EG8QP4gjmOhTHiVwJ3AiKAAkWBiZtpV.NMR2I5h+w3Yb2D+wjwkYZ0CUx7U23zJ5AqAAkWBh5DoU.0QjiEcIPxBuINwgfhBHMdCmPErgT2BkWBhYNpT.GiD8QfiDcIG6gBg0kmy.wII4QPwgfggRwTx54QG2Bj5Pp1.bYR7COYfsN2G6wP1gj+PBAG2Bi2joU.0II4QRwgfhA3CBuCA/88AWBh2kpT.DYII4IH4QPwQI4ccBAG2Bi6Sp1.NYII4IH4QPwQI4ccBAG2Bi5Pp0.G0j5HEfiG4wjsP8bqWABAGhiWHo1.QI74igACsrBH0IH4AAIyCp4FgABhzljV.aIR9RCOEH6IH8QRwAACbD4FgABhZtpU.BohHEI4QfggfhBHUtgABg4NpT.Qj0R+I4QfiDcxHMH/DfQQeHAk81j2Gn1.BEdI+RxH4hvowjsP8b6CABAGhiaMo1.GkR0j5HEfiG4wjsP8biABAGhh2Ho0.ER0j5HI/EN3xKAAKSMI7D/G7vADAGhiXso1.CI6R8jo/ENwYR2H+N3CACAGhiXso1.RHSPkfUfiG6oAABTEYR8f43cYAAGhh4sn1.BoQR5CO+JQABQhsI5KED8AAEVgRAAABgzljU.NIfiKQ/EN0g3kH8hHAAAkMCAZJmz.BpD8h+IbhBuIPxCOUKAYJmy.DWH4hvMEeIUMCOMD9huAXqmR.+COED/YI64D/Qf3BHmCOmA/0UtymBkjhk81m2Gn1.3wjiD+wjnA/ofuEcwjrA/UtymBkjhk81mTmpU.HhHEH9hHOB/Q/cI75HQpiSsBSTCOsD9xS3K4Ejhk81mXnpV.DfCOIP7COcD+h+4R1TCOMD9S3K4Ejhk81l5Mn0.N8H7wfvBu4N7crgSGGhj1inT.JoAASTgHhuAABJOAeG+8L+F/DfiPblEAGGhjRghT",
  "aIN+H6huGBHMG/C8QBg0Gjy.DiOQ/YjuH6P8jmlRABgoQqOYP9DABggMg1j6MpV.3iOQ/YjuH6P8jqOYPzABggMg1jWHpU.HEch+xH4fo/yO+SQABSVHMH6hACggMg1j3spV.cRyH7Efh+j/I+gAAFEVHYfqcAAgMg1jZMn1.G+Ed8kgACmIg/sI+tD8AACTC4ALABhTljU.N4fuH7hu4N7ABg1inT.FEeiPQ/UP6G+g3AACAUAqKAeCgBiUkm1.RHIjkPyH4huEG4g/EI7YiIACsxIACAcAqeApQABiWpo1.kdI6P9R+Ruob0P6I6oAAQEgFRQBQABh4pm1.DSH/D8R+cgUMEcwfqAK8ABh5spU.NIf8PxH4MEcwfq8ABhWHpT.IRyH84jlSAmp+RBlXgSH4huEG4g/EI84wlQYmp+RBlXgTGgeCgBiXJo1.3Qj0P1D+hvoNwAAgRAOgeCgBh0km0.GhHofzo2UfEABWYFH5G5QbqD9Qj2HApQABiYJm1.0QjkPyH4huEG4g/EI7YkQAFEYkABAqAXApQABh2po0.CEch+2JEABSSH6dIy8AAFbgSG4g3EH4hHbEiAApjEgAIFwCY0BQABh1po1.Nojo/VR+Ruob0P6I5KAAEDIB0BQABhYpm0.DXykAAT4RB/4P+Wh+AABIoFQABgzljT.B4R/B/R8puzIAKDAiD+wj0m6EgAoMDQ/AAAkcD46wAABhzljV.DeH7h+xvMIABPQXBu4P3aGgABh3Cp0.cPyH7EdkdH5RzB+6QAiUEg1j6MpV.Bw/IfsR+I6PyjmD9R0+BIEg1j3spV.DwP9kH6wR/gjqD8qDAR9gfqOkAIABiWHn1.HhHcG75EgACsiDewf74P6G4MBHGBuo6wAABh0Gj1.G8RzLxHcP3B+6wAABhZrnU.yPj8h+xHEfgwRzB+4WA8ABh2HpV.OI7g/fIkAAVkQf2EfaH4AAErgXCwAABhTljV.bw/x/rjc4N3B+4R5kAAJqDqwAABhYip0.Fcf7j8lxvMIABN4Hhvw/4jzIAATcGwAABg2ip0.G43kXG8QuL+F/DfiOARghT.DSG+PyN7CP8KMEcwf43xeAXqmS",
  "bAgAINwCQ3IvKCPQvob0P6I54Ltv4cWBjWgkx.3H7kC434bv4cWBiSChw.0jfiOi8wjsP8b4vcWBhVGmP.MnKMPEACkUAkN8bqG5MCOGBHGB+YN9PAQBh3qoT.Q/x+UPwMEcwfuGAPAQBiYHqV.aIb43AAATRUNyYEcMCOMD8wbmAPAQBh1HoU.Bog34b6tBuzAR0wH6wN/AQBhUHnz.EPyH4h+EH4hHNGgAskBiZDqV.DRCOQ3IbhDcINxB+IR7AQCgBh4ppU.EH4g/CD8ED8II7QpRoAkBi5EqV.BoQRxBuINxDdIN5B/IR1KHAABh2ppU.CCOINxBuINwgbmHDHAABiUkpV.CEchuQ3AAAFESG4QbiD8Qj6YsHAABh4ppV.BuhH1ob0N1DfQb6D9lsHAABhUjm0.HD/h+cP3g/8I5Y1QAABh5RqV.G+EfG+N2Nzg3cH7hHV1QAABhZCo0.BwfuD84Pzgf2FEgBgBiYrnV.HCOAAAURxvjfcbnBu4P3COAAAUIbBgAABhaCo1.bxH1xvjfG7hvw/4jspgAABg3Co0.0Qf8P2QIgATsHQf2KIABgzljT.EN8bvYdCoGVgJyobzBHBgRxgfsN/KALQABiaKmV.0Q3xu9h0KgZWAmiobzBHDAjjA/YbqALQABh1HmU.UgAAKEIQf8P90H55yjB6FM+VgKawCoHgABhTljU.GkN8bqG6YEclDAjjA/MG/gABg4Inz.CkAABShAAAKUIg/4fnpKM3oVD5WApvAOg/PSUZvQpnysBTeAVFAAABhTljV.DSG+NwAAE0VDdkCIAE0UwI4AACdCGBHGB+YN1AAABg5on0.BpDfG+qhumBH5QwI4wPzBuAWInz.GkLyF5F5QR6F9Deh+AWgky.3F+L2L+F/DfiOARghR.YfsPzD+wfsR2jyYPgDJYZJl6Do1.NMP2H5h/YP2I+jyYPgDJYZJlyDo0.BoQPwgfhA/BAfhBHeTB8AVAZJk2kpT",
  "BYRwgjiD9h++LIDkACr0AhBu+MBwABV6AcwI8YEeYH7DcxTwAcGhi0Hn1.aIPxB+EH8QP4gjgAAJomKAAcGhiZtpV.DTD9h+Yf2D+wjxkMTU4iDJ4qAAcGhh5Do0.DRB+IPwg/CB+EEclcGhhYtpT.0QbiDcQbhA3cGhhUkmy.WD+wfmH6wP2I7njxABYZJj2jo1.NCCOEEcCCOCBHePEAFmhi5Ep0.DQgfhA/CB+CA//QAGhh2kpT.BBHCCOCCOCCOFJBABYpxjaSp1.DQgjhBHBBHBBHFJBABYpxjZEp0.iOkdH+PyN1gjkLwwRzB/jfF6ggNSIABi2KoV.BEdI6P8f6RvYR0XjBHMH+N8XqeASIABiXqmV.hHojiD/h+yARAArKhvrYEcQXrA/MG/C9SQAIABh0Hn1.BEdI6P8fkbrBHIX6MEcwf43xepYHgABh4In1.IjpHR/j/SN1gjkL1RgjmD/G+L1LAAABhWIn1.2lEH4g/CD9ED+II4AABMQfDQAGhh5tpU.DRB+IPwg/BA/CCOMXQAGhhYtpT.CI6R8jlD8Q3GEdh/jewQNPAQBi4FqV.0h+j/H5G5YI5C8YI5g/xvi8QNPAQBiXqoU.BD9H+PwAACkkblgjkLxgjmD/G+L5PAPAQBiVHoV.0Qf0P+H6oQbtgRxBesD8wb8L/APAQBh0Hn0.Q/R/j8jdYI5C8MEcwf43xe5wNSIABi2KoV.BD9H+P9I3sI6LxgjmD/G+L3KASIABiXqmV.EH9D/h+yARAArIQb62BHEF6wPzBvwvd4AIABh0Hn1.0Qj0R+I7ICIAFCEQfktDfhv4AIABhTljU.iOkfI6h+ENwwjsP8byCBYAwBiYPqV.h+j/H6N3wMcqFMcsd3goisEcheDBHMH+N8XyCAEqABiXqoV.JCOoR3CO0H+yDdwbyCBIKABiVnnV.BB/Q/4fgAAFCHRBvrQvDAjmDfhfIIHgABh0Gj1.0h+j/H5G6wRyF7KMEcwf43xeIHgABhYIn0.h+j/H4AABSSN2QEQAKSsEcheAAAUoRgjmD/G+LxAAABg6In1.GkP0f4/VI3WCOQv5RgjmD/G+LxAAABg2In0",
  "NCFIbkNxDdIN5B/IRwAAJZAv44AGhiZJmz.BpDchuIbhBuIPxCPsK4AGhhYpmy.OI5D9iOcH6P8jqOYP5NAuikjh0L1l4FqV.G8PyG7D/hujdj+jmD9hvoF0UkcOhJk3qoU.Bw/IbsPwAACk8N0bsf0cwfsN3NAYUkcOhJk1HoV.G+D8Qb2D9U4G9DdwfmEeYH4wN9AYUkcOhJkUHn0.PgjhA/2COfAf6D9cEdsB+KtAYUEBcBkTmqV.QjjwR6I7Vgjq0BhQwcBjTFqV.b4RxB/YR2QEQAKY0P9bgjzBH0BhQwcBizljU.cRyH7Edwfo/ZHKOYP3NApgckMg1k4PqV.8H4g3sH4AABRHwb0N9DAjjA3c0CmAwcBjUGj1.BvD8huw/4bo3cH+owRzB+w30CmAwcBi4In0.OH5Ddh+AAAUnhujdkBEACkuD8AAAoQjBHMH7DfQSAwcBiaIn1.bw/IbsP1eG6N3B+yjBHMH7DfQSAwcBiWIn0.Brhvw3cN3BvILABhVinT.Q/x+I/BhHYf+B9PAQBi6Qp1.NIf4/EfhhHYf+B9PAQBi4Fp0.GkN8bkblgjjBHMH7Dd9PAQBiXqoT.BB/w/KH4sEewfuaBR4OkBjXsp1.NEN8bgAAJokblgjjBHMH7DfQKPAQBiVHoU.0Qb8N9VDdsCOsD+wbqPAQBh0Hnz.EI8h0iJqeIgyjQJDchuIbhBuIPxCPKNBianiIMo0CY0ACgBh3JpV.DdCOob0N6G+g3AABHUB0ACgBhUkm0.NCPRssIACkQKN0bkblBuoP1CPocWAABh4pm1.BohHIbkNxDcINxB+IR2yQgAKIyEABHkBcWAABhWppU.hHbJCAApJDchupAAAUqBIbiDcQfiEdskIACmMhAAR7ATBgAABhVppV.2iOqjdG5G6hvQ/ojkoAAI+gJgAABg5Jm0.DRB/4P2QIgAT4aH/KIABgzljT.hvw3I3fA6FMMrATlMCOGBHGB+w30EAAEQBiXqoV.CD/wfqH+6KBYAwBiTljV.aQ/4fkfgMEcwfqBYAwBh4Pp0.FIAACjCEH/g/UPwqBIKABiTljV",
  "BpDfhuRvMEdUGBHGB+w3HwLIKABi4KmU.EN+G5G6YEcGBHGB+w30WQLIKABjXqoV.h/w/AAAKIkf6BgjmD/TwLIKABi6Pp1.BpD/h/qR+BgjmD/wLIKABiXsp0.BD/h+I/AwRzB+rwLoAQBi3sp1.hvw3ew6FQMrATUEjeYI4MCOMD9hurwKLQABi6KmV.BSAAApIIQf+D/aH6qvAvgABiTljV.GiDfwbgAAJyCS0NzFBgI4wN/AvgABh0Gj0.BpDfhuRumBHsUMCOMD9huvgABhYInz.hvw3AAATlG74HQphlYCegpgRzwehTDKwE5DAjjA/YbqeAwAQBiXKoV.UgAAKBAgAAFAgRB/4P2QCIAFZof6p4FAABhzljV.BpDfhuAAAniRuyBEACeKYEcAABMIEMCOMD9hv4FAABhZon0.DSG/DclI3TAjjChgRxgfsN1AABg2Inz.o2WEABR0BI3RuRuob0P6I4dHaaAABi0km1.DeH/D9w/8H/hHPHaaAABiZtqV.1w34bsbzCAATDAXBu4P3aaAABh3Cp0.OD8Qf2EebIMQAJ5A0P5oAAJ5AqOkAIABiTljV.DiPw3IbsP+H6N0wI+hgRxgfsN1HWHgABiYIn1.cR+G5Ddh/vD9G6YEdUMCOMD9huo6wAABh2In1.GiXh/w/cP3B+6wAABhZrnU.DZIQAFKwFG6NyN1Deh/RHOeVQAABiUkm1.pOWEABS0B0huQ3NkhAAUtASG6QbyD+QjzFJIiDIswC56wAABh5ppV.G43xvrjc4N3B+4R5oAAJqD6wAABhZCp0.FJxvjcAAAoQtkhAAUnG8wgAE0wHhvw/4jzQAATcGwAABg6Cp1.1XG+N2XG8wgAE1QHhvw/4jzQAATkGwAABg2ip0.bYuL8XrguL+F/DfiOARghT.BsRAARegEheQvIvKCPQvob0P6I+YKAWgky.BuN8bvwLjfhuASChx.3iOi/h+icwjsP8b4vxOAWBlQ.G8R0X8P+4FROYR8b4vxOAThkP.1xH4f6Efh+ASklu.GovEI6J0TkLyG5D8iOARAkt",
  "HEciOEH4g3MR3B/w3sBgB8k81j6HpV.BriORHCD8QbsR3B/w3sBgB8k81jzmpU.BvhHEI4QPwgb2Ed4H/g3MAIk81i2Goz.UEeQfhgjuD9wywAsGhi4kp1.DXCPIRxQP5BuAAAmiGBHGB+4N3PAAsGhiZso1.a4jiEdIPxBvGR0KZhWAnisEdwf8N/AAsGhh4npU.DeI4hHSD8QbkqwR3B/w3sGhhZMoz.sEdYI5YH7DdhusD9YI4xVAHgWBi5joV.NAgRwQI4EB+EDcIG4ID9VAHgWBiVkn0.Umwj2Ed04QACkrB+w3Yb2D+wjlAHgWBh6DoV.Gq2EewjrB+w3Yb2D+wjlAHgWBh3DoU.RAjhB+IP0QI6wQPGAWBi3tnV.a2CPsEcsD9huw3WB+sEcQPGAWBiXjoU.OfCYxLTOUGUnYI+wR3wGJaRigyklgfsN2G6wP1gjyCAYAWBiXjoV.DXThAAKIggRwQI6qIH4g3EG8QP4gjiAYAWBh4Ln0.Cwj2EcAAApJYP2G7Dewf2Ed8BiWkYoMowqGoAAWBiSjoV.BsQR4gjqogfiDcQbxA/iCPSmoAAWBh5rn0.BSQgjhBHAAAKYunCAAUkED8QbiDcIH4QRwAACnCoAAWBhaLn1.BqoQRwgjkoIH4g3EG4QPwgjiKoAAWBhXLn0.0LFagAakCAXFmz.G2D8IH5IG4MBHGBuAUGjy.MAZJLrGA4QBkYuqV.GgxHJJMGA4QBjYNnU.0QjiEcCD8IH4QR5MGA4QBi1knz.CCOEEd8BiWkxQZOQgfggP1HJUAQ4QBj1kn1.EI4hHfAYlpMUGTRCD8IH4QR9UclwA4QBjYLn1.GgAACeL4DEtJigyeIclwA4QBi5tnU.aEolwA4QBiXtnT.LBHiCOEgPwYCOGA/PRTSwAQBjWHpV.DWyII4sEfRTSwAQBi4uqV.GrCOEEdED8sD9TSwAQBiWGo0.DYFJUkywAQBj4tnV",
  "aYjiEdIP1RgjmD+VBDcQAWBj5spU.UkxHEI7pwgAFJSD8AAApiGCOYP1BDcQAWBjaMpV.NVMRxCOkH5KGCOYP1BDcQAWBjXMpU.YjiEckH8ZMAAFJDBHMH7lBDUwAWBj4spV.NgjggRyEB+2A/HZtOjOQAWBlTmqV.BrEcQjyD8DBHMH4utOjOQAWBk4spV.Gmtg/CB+SBuDARxgbutOjOQAWBkUGj1.dNCAAVliOIR9SD8lBgjmD91pEOQAWBj5Mo1.BrEcQjpB+jJgAApQhgjmD/3UEOQAWBj3MpV.BqrEcQjpB/SgAAFOEMEcwfuUEOQAWBjXMo1.bGTAABQQRFsI4QRwAAE/BAAAk0CGBHUEOQAWBizljU.NAEK1AA1kBEOQAWBiXFmz.1h+IPwQbxCjBHGB+w3OQAWBh4qmS.aw/EH4INxgjjA/Yb2Bg1GmR.LCOxHCCO2H7IbhgjmD9huooYgDe8cBkWonV.QRwQR9CCOCBHUUUAbzgBjXmpV.DTD9h+xHYfrA/WCOUUAbzgBi5joU.GmH7D9iOw/sH9hHUAbzgBiSDoT.DQgfhA/CCOED8EB+bzgBh1kny.GxHIjsPyH7ZDdjCOYP2G8ihuaDwcBj4qmV.GggRwIEcII5IEeECOUPQ4OABi3tpU.gjggjgAAFJCCOBAjnM5oMGBSSgg4OABiaPpV.DQgjggjqhBHAgRygg4OABiXmpU.MPwAACksP1gjsP1gfrBHfAYlpYoMkwmKSAOABiZjoV.aEH6og/iCOIP4gfxBHAAAlQqSAOABh5Ln0.aYfsP7COw/sH9hHfAYlpYoMlwyAOABhXjoT.Bog/EH4QRxB+ED8II4iuABg4Lny.w/YfjD+wfsRygMBhABJi5joV.DQIEcECOCCOYMBhEgBi3tnU.EEcII5QEAApIQRwQI5hhwBEgBi3mqV.0ED8IH6oQPwQH5hwBEgBiVkn0.aw/YfmH9g/sI5wBEgBh3DoT",
  "gjhBHAQRwQRzigKAIBxi3lp1.asH9g/GH6wP1gjqAoEgBh3joU.0IH4QPwQfxA/iCOoEgBhYLnz.w/Yfhh/YP7CO+AxLSYoMmQqAKEgBh6DoV.g/EH4AACaOhB/ED+II4AACbC5YAEgBh5rn1.0w/YfgAAJ4mH9g/sI74DEtJigydDYAEgBhXDoU.Bog/EH5KEH4QPwgj8sgBg3Lnz.Bh+w/MP1gfrBHGKoAsABiZjoV.GggfhA/BA/BAfqoAsABh1kn0.pLD9h+6cIABSTD+wf2EcoAsABhaDoV.NVYfsPzD+wf2EcoAsABhXDoU.EQR4gjhCOEI6wQPOABxi3tnV.GrB/YPzD9YH6wRxA94ABh3joU.DnwmMS0zlBlJsH9g/fAYlpGKDKSYfrA/WCPIIHgABh3joV.NdOEAAoiED8IH6oQfxA/iCOIHgABhYLn0.DD9h+AAAUkYf2D+wjvgMS0jFBlGFQxAAABhyjoV.NEH4g/VCD+IH8QR6UxAAABhZrn0.KSIPxB+AAAUxdOEAApIQfhA/CCOAAAU4RAAABg6Ln1.NVEH4g/JQg/CB+EEcRRAAABg3Ln0.DZCAASmBCxWoAGqQCAXFmz.NYbiDeoUYI4gvDAjmDdheAThkS.1huINwwRxBeiChgRxgfmDdheAWBlR.GmG7C9hfYN7COASChw.BoQbiC8QXhA3CCOAUklv.FEguNQuGD1WBmXFm1.2CPsEfSwP1gfrBHUSC41SGD1WBl3joV.a2ZBHyCOSC41SGD1WBlXLp0.BuQR8gjsgf5A/C41SGD1WBk3klz.DMgR4gflQI4QN/B/4N7GBcb6KhG8erWhoWGo1.ZECPED9skCPqwR7B/YwLjUKhGD1WBm5Mo1.bkEfII7IH+QPwwLjUKhGD1WBmXkl0.DYQR5B+ojiDcgxLekRQ5N2AeI/D/huoYFxqcKw75vWhn5Mo1",
  "FAQACiNJwgAFEQ1qABsMAqKHBIABiXFm1.GxBHiCPqiB+iB/EEcAAAnQqHBIABh5voU.DQgjhBHBA/BA/CCO5XBIABhXuoT.CQjqEcIH5INxgjuD9wbyeM4AsGhjYnpV.2QjqEcIH5INxgjuD9wb+M4AsGhi5Mo0.QjgAAFJojqD8IN4ymQ40CUyD0+fnJxwC4R+H/DeQw4AsGhi1npV.BohHVojqD8IN5kGKD0mKHJyQC4R+H/Dcw4AsGhiWLo0.BBHCCOBA/BA/CCOmAgAmwiGJBwABiYPp1.2CPsEcbA/2B/YJgw4AUBjSDl1.BoIEcECPED9ED+II48Jgw4AUBjYPp1.LB/YP9Vg32wb2EfwmDGgABiyCh1.B1IIABWUgjpBH0kD8kD9II4S+EwIAABiZvoV.CCOEEfQQPwQPwgjpgIAJqCUQwIAABiXup1.NVkI8hHSD9IP5COnAhABNwaUQwIAABh3uoV.0AitQANvgEwIAABhXFm0.NCB+ED8kG9iyDeQfyEd4gAfECIAABg4Jnz.Bog/kG6wjhgR7BuAUGjy.FAmhWuAQBj3Fm1.WEewj6YfrA/WCOoEMGuAQBjXjoV.NbJCPkEcEMGuAQBi3Lp0.DZCPIR0g/yB+MGuAQBiXklz.DD9h+MN1g3sI52s0GOAQBjyCh1.GgWs0GOAQBjXFm1.GyEeQjpB/kD8s0GOAQBi3kl0.BtIR1LBAsY4QBj2rnV.NUsEDw4QBjWjnV.CgIABTGk4QACmINagAb3AKlggOAQBi3Fm1.GiEcQjkoQfogfxBHAAAJ8NggOAQBiZvoU.GiEcQjhB+CB+EEcIogOAQBh3uoT.IR6I6g/CDfh/w3kkvygHGGhkWGpV.DYgjpBHBAfgYEdYH8l+UA4QBjWHo0.GRHBD8ZHx/Z6bPUAVGGhlZQqV",
  "EI+kRxB+AAACiIwjsP7JBDVwa0WBk6MpV.aIRyI4g/GowjsP5BDVwa0WBkYspU.gjiEcQjgg/BA/CCOmAgAnQqkEPTywWBkYPp1.BBHEI4hHCD8ED8II6YCACfCVIIblCwWBkYPp1.SEciORH0Q/SD+QjpwIQATEFVUgh6CwWBj5voV.DQgfxkwAAUISWQfhA3sI9g3kEPQa0WBj0Gj0.CCOSEcIH4AABSQAAJNAjBHE9Ih6CwWBkTljV.Qj6RHEH4GEdh+JIIauCwWBkWGpV.EoQP4yMAAFZ2QfhA3dSCAAVIbCOGBHsG4kgh6CwWBj0Gj1.DQCVqABoqAMgh6CwWBjXFm0.DRB+IPwhvosg3kH8hHeIAHzgIh6CwWBi4Jnz.BpD8huMR7hTCOYP2G56CwWBiYqmS.0h+Q3GI5hHMH7DewWBhVGmR.IjpHI/Rux+i+jsP2G+LzGSAA+C4ZJk2onV.0Qj0Rwg/obuH9C8wb8LzJAAQLmhjUGj0.EEdQfnCPQ3AAAKTYR+G4jJAEALmhj3Fm1.NAQRxB+qcI9Dewj8NzJAEALmhjTljU.GiD8QfxBHEH6IH8QR0gGAUBh5PoT.JCOkI6QjsgRxRKwbIABi6Lp1.akI6QjpCPkEdKwbIABiVkp0.EhHkI6QjsgRxfJSBIABi6Lp1.DZCOkI8ikOYYnNmt6WdX5WeAZCPkEeRSDFNb0sijys8AvJSBIABiZLp1.NEH4g/iCOIP0QP4gjtZSBIABh5PoU.GyD9IP5B/kD9SyBIABhXklz.Bog/EH4QRxB+CB+EEdIABg3joS.BB/SEXTffAAU4QBEH8QRxB+iB/EEdICACUmLSBwABiaPpV.GhB+IPwgjiD8ED8II6QEAEkbSBwABh4PpU.BB+IPwgjiD8ED8II6QEAEsYSUAAKT5YQAABh4PpV.Boh+Q/kI5D9IP5COlBCACRCrYQAABhZPoU.GmI4AACTCxHYj2EcAA09AEQAABgyDlz.aINyG8g/Ib0sg3kH8hHeIAHjwCAYJny.SEeQjiQjyEckUK0TwBxj6Lp1",
  "Fg/sH+mH6wP1gjqFAbIABiXjoV.DZCPIRyQj5BHFAbIABh3Lp0.Bsg/kH6Qf5A/bIABhXklz.BkEfII6QjyEcW0gGCABxjXLqV.EhHkI7ZCPIRy0gGCABxi2rqV.DZB/IP0g/yB+SAZIABh3kl0.LA/WB+GD8MB+GBHUkYDwYUBjYDp1.iB/ED8kH5ID8kCOUGwDwYUBjYPp1.IRxCPoIR4gjhVTQDwYUBi6Qp1.Mgj5BHSEdTQCxkgBi2rnV.kH8g/bIP8gflVNAPEgBiXkl1.BQEAApQ0nCAAUoZCAASsENagAasgCpoBIABh3Fm1.GiD8Qf8oQfogfxBHAAAJqDoBIABhZvoU.Bog/EH4QfggfhBHOLIABg3uoT.QfiD8EH4IH4QRwzQEjgUBi4Pp1.EPyH4Q/SD+QjmmOADgUBiZvoV.DWwR9gjlhHbAjuADgUBh2rnU.PQ0mowYFJBriUWDQYUlZN4AAUBi3Fm1.DYI+wRxIEfdgj9gR5N4AAUBiVmqV.Cwj2EcoCAAUxsI+wR914AAUBh3LqV.Bqwf2D8AAAnwktg/2B/4AAUBhSDl0.CD8Qfgg/BA/CCOmAgAmIOtASaABiYPp1.Q/IfhD9IP5COnAhABMwd04AaABh5voV.DEdiOAAATUHWI6wRwADXEAQAACmOlAAABhaEl1.NMR2I4AABNwWI9hHAANcwBJVAAABg3El0.DRBuINwhvIsg3kH8hHeIAHxQCAYJnz.0huQvyFMI7D8YI7DdheAThkS.0huQvGEdh++CjBHMH7DdheAWBlR.0IbkLyF4g3EH4hHeIAHywCAVpnw.BqQjkL5oFITkJxBeINxB+ARAkv.EPyP+H7hHBhHYfufJYTH4OKGhl5yqV.0hvxHRvw3cH7EcYI5g/Yb/JYTH4OKGhlZKp0",
  "Q34jo34buD9iOGCOYP2G8recdAAwBj2Kp1.QfqH/g/eCO1YI9g/UecdAAwBjZyqV.bqIN/CPQ38G7wP7COsD+wb+cdAAwBi0HpU.Ifkf8P3COBhHYfqf5/AAwBjZyqV.NIb8R0b8N3B+xHAAAKIjBHMH7DdR5/AAwBi6IpV.DSG/EdG/DdwfsR9RgjmD9hv5/AAwBiZopU.BpC/h+i/F/Ddh+YP2G7C9/AAwBh2BlT.GkL+H6L8X8N2H4wR2G7C8wBgzhkS.EPyP+H7hHDCOw/29FAAWBi5Mp1.GhB/Q/OCOMEe9FAAWBiTljU.FHTg9s9ABS8gBkH8BzW8jXT0DFLyAFQfvA/HAjrdOD2z0AFLyAEMCOsD+xFAAWBiWHpV.oiQ/I/4fuEdowjsP9FAAWBh6Mp1.BupD8j/h+4RwwjsP9FAAWBh2Gp0.IP6H5wRxgjjBHMWCIAABiTljV.aQ34jo34buD9iOGCOYP2G5uCIAABiWKp0.Ib8R0b8N3B+xHogAAUkYI5g/Ybvo/SIAABjWIqV.Ib8R0b8N3B/rEcMEcwfsN9HIIAABiZoqV.3Uhfw/Rfi/huw/GCOw3YXnIIAABhzhkU.CG/EdG/Ddwf0gAAKSxHoCABJwRgjmD9huJoIAABh1GqV.GqyBAAlIJC/h+i/F/Ddh/yjBHMH7DdhfoIAABhWBlU.aQ34jo3xvw/YjgAASsEwjmD9huIAABg5KmT.aII7QR3wI7wR3w/eCPBrkDDa0AWwI9glNAAQBi5toV.NkH6g/HAjvCP4RwYEdYH4lNAAQBiYHp0.QfgAAFJof+D94I6xkg1wtAxSSwR7B+poAKWBiaHp1.DRB+rQ/8H7wRywR7B+poAKWBiVnp0.CD8h+IR2yG7EG4g/EI5qBOAAWBiXpo1.2h+j+iO2jd0N6H9EcxOAAWBh4pn0.EH8pnQpmCsBSaH/g/eCPKaxkPBCmNdr7MUmUzoUzBWApisEewf2DAAKWBiZHp1.Bog/Vof+D94I6xkg1wtAxRElWCPYPzAAKWBh5spU.nSCABMwRC/h+i/F/Ddh+MEcwfsN2F9gbAAcQBi2BlV.bNCmAVgJqCIN/CPQ38G7wP7COsD+wbiYAAQBh0Hp0.UQpgFYCbgkN+I6N+G7g/ohTAVgJRAsR6QAAFJGCOYP2G9gAAQBhZoqV",
  "arJCmArASmBIX8P0X4v4bsPyUYI7DdhfKXK5UiRN2BlzhkU.BD+iAABThR/w/cI9FjJBrlaBinDSAABOwRhHYf+SkVK5UiT5cBm5sqV.EPwAACggo/4fuEdYyQa4WgYoIIAACeghhHYf35KXK5UiT5cBm6MpV.NIfgAAFDBR/w/cI6xkg1wtAxQwQAAE/BVGEdh/5KXK5UiT5cBmZspV.JyggATCBIb8R0b8N3B+xHAAATCBZJBAAoQjBHMH7DfyRq5XKkSfN2BnWKpV.JUoAAFZmCABLoHSF/D9F+L+G7D9UYI5g/YbsL/JS5XKkSfN2Bm2BlV.bOAABMoEhvxHRvjfh+xHAAAl8DSmEcwfsN5S5XKkSfN2BmZKmU.GnCiDfwj0N3BuAABIEBsI4YEewby5XKkSfN2Bl0Gjz.aQ34jo3xvw/YjhgphHMH7DdXKkSfN2Bk1GmS.GtCOi8idE9C+hvQ/ojqkSfN2Bj3gkx.1w/4bqEfhv4R2oAG64AyfN2Bi3Fmw.BwfyD8oPywR1gfuWAwEgBiaHpV.NcPxB+of2Eewf2AwEgBhzmpU.N8H4QP9B/sD8wEgBhWGoz.HCPIRwoRxhHcMsALAJNjYkp1.Brg/kH5QfgAAJorBHWB+54AEgBh5so1.1w/EH6h/GR0KZhWAnjYR7B/4AEgBhYnpU.G8PxB+ofkthHsH8gBg5Moz.PB+ED9oP7CPsD9STB4AA1i2Go1.1wfyD8oPywR1gfyYNAABh5npU.KS4P5B+6cIABSSg/LBHWB/4YNAABh6HpV.1Xh+IP1D9YR7B+YNAABhXHpU.DwR4gjmgjimfKaztQpkXd+8FOiAFsCP5ZzwAA1i4tnV.acH8g/KD9YI6wP7OaAABh4npU.OjKZ0KZyrAUlwfyD+MjoUxhWApJQfrBHWB/pZQAABh4npV.104QACiLg/kH6pQfrBHWB/ZQAABhZMo0.FJ4fiD8ofxkdCmMKwFGGwj2D9RxAAABh2HpV.NVcH8g/KD+lWCOsD9xAAABhZso0.EZHQpjCsBSQAACmPD8QfujKZ0KZyrAUmh/GR0KYwrAU4bCPYP9BAAABhWnpV.DVSXh+IP1D8RbCPYPxAAABg3Mo0.aFitQAN/wBcBg3Fmz.N4biDdoNwwI9g3cBg0Gjy",
  "BkfI4x/jfG/D/iOSSAWUsWBjYLqV.NY/x+OCPjdi/F/Dfh/xHSAWM0WBi3ioU.WEewjjD9huw3WB+sEc7zAEDBsWBkXjqV.BCOIRwIPxBuINwgfhBHNcMAQM0WBjZvqV.IfkP9JAjkNwAACmMg3kH8hHOKABkgBiaJn1.0Q/IfpBHIbkog3EH4hHKABkgBh4Jn0.G6EfQjqH5kgBhWrnT.EH4g/RBHEG4gvEF4QNwgfqSAPBsWBjUjn1.x/j8cEfG74DEtIYoMrOL8X8N+H/EcpIB40WBi3ioV.CH5D8kEchvpC8heINxB+IR1VJAA0WBiYJn1.DQAAAJkL4DEtJigyZDIAEgBhZtnU.DQMsgBg2jnT.KPittVABT+gBfFbSqACn9AC4P5B+58ZrbXQAU/oATQPwwI6wP/DNAABh2HpU.BsxqSYNAABiYtnV.NY/IfqH6phHYfyYNAABh5spU.KSx+Q/dOEAApKh+AAAUxGEdh+YNAABhaMpV.GqsfkP1D8lGEdh+YNAABhXMpU.Y/IflD+MmAACkjCOw/cIPAABh4spV.8H4QPzoH+wPx2bOaAABjTmqV.BuPyH9D8GEdh+LrOaAABi4spV.GmvDcQbtBuGBHsG7rOaAABiUGj1.dNCAAVnH5D/VD8lDCOw/dZQAABh5Mo1.BuPyH6h+jJgAApQjCOw/9xAAABh3MpV.BquPyH6h/SgAAFOEYR2H7hAAABhXMo1.GxkwAAUEEReH4g/AAATsEAACUwIwRxAAABgzljU.Gg0VqABo1ACAXFmz.G43IblDe4UwjmD9huAYqmS.KTk/IgAp0CIIABCMBTk+RABNUBagAaOQAyUwAeIBi3Fm0.aIN+G9DdYRwwI9g3UwAeIBiUGjz.UjKb29UAFAfABkH7g/UH4GBHWB/blUUA4IBj2Ho0.CI+R0jgo8kmKooAVNANlZkqV.EP9x+j8AAAFERhHYfmDFUUA4IBj6Mp1",
  "BpD/H6PxqMI7D+S0qA0WBjYsp0.IH4g/EH4kCOQ3SDeQfyEdbV2k7Q0WBk3ppV.0H9D/aH4UCOjcoN1B+oR7SWk7Q0WBkYJn1.eD/h++RIAArPD/R4Efhv4N/B/aSwjQ0WBjxioV.Hg/4f8Pw4EfG5wbuD9wj7aS0lA0WBj3ioV.4f4/fIkAAVnH+jgj434b8P+I6tpLeA0WBjVioV.NjOgAApQiDel4b0N7CPYN5LeA0WBi0Gj0.Ck5Re3qgAoGYAMg/cH6g/dOUaPb3QAUDMAEucovb1QAUDMAEMCOsD9yfWsQAWBj2Hp1.CD/h/Q/Fg/MOS1uCQWBkWGo1.BUQbuG9DfbCOGBHsG5hyWsQAWBj0Gj1.6kEAArJD9j9H+tRhHYfuSWsQAWBjWLp1.CM1AABWRB/vD+h+AAAUYQAAE/BGCO5JbQAWBizljV.BoggAEAoBKVqABpbADJbQAWBiXFm0.DSG+N0bjEcYUwjmD9hvbQAWBh4qmT.DSG5QjovSFoX0N6H9EfQAWBhXgky.NxujcYjovMI5g/Yb2Bg1GmR.hHCCOIPwg/EI4g/CB+EEc4ItYC8oIBkXjqV.aIPwgfiDcQbiD8QbhA3CB+ItYC8oIBj0jn0.DI/EfH7H+R8f8P+I5IItYE8oIBkYLqV.3H/D/G+N8f43fAYlpGKDKI8N+H/EcItYE8oIBj3ioU.DH/D/G+N8f43fAYlpGKDKY8N+H/Ed8BiWkYoMpLgi2g8oIBj3ioV.DSH4g/IbkNyH5DdUQbiD8Qjkoi2g8oIBjYJn0.axuQ3UNzB+w3toNCoIBjWonT.BrhuIN2g3sG+g04IBiUGjy.CiPoR6G6hvQ/ob6DfQf0R5BErAXlDA1k0kl1.aIRwgjiDcQbiD8QbhA3CB+IRxErAXlDA1kUjn0.Bj9j/iPj/h/xHLBErAigIBj4LqV.BvEfiPjfG/D/G74DEtIxQZRHhvw/4jhErAigIBjXioU.HEfiPjfG/D/G74DEtIxQZTHhvw/4jvgMS0jFBlJkES0CgIBjXioV.GiEcQjkNyG4g/IbqiDcQfiEclES0CgIBi4Jn0.GuH4g/AAAS4Vgjy0CgIBiXFmz.Brh+IPxFDBH0CgIBhzljS",
  "Q3xujcYjgwRzB+w3knw2A04IBkWKo1.nQ5nNwwYFZ0hvjdG4xHDCOYP2G5jw2A04IBj4qmV.GkN2N0bmI7Dfw2A04IBjWonU.DRBu4b0N1hHsG42A04IBi0Gjz.cR/CPjfG+P8bnBu4P8jmPGxkAXlDA1l5CoV.gjhBHEG+kN5B+Q3SDeQfyEcwKxkASgIBkXppV.BoR9CPtDehvoP6G+g30H8nkQAS4TGhkASgIBj0jn1.QjiEchuQ3EH5DcINxB+IR5AQASEF8iQABWTGhMOCgIBj3ppV.BoR9COjfUbqD9G5QbqD9QjyeRABIwVTArGwCgIBj5Jn1.CiPRH1G6qN6H6N6G9D+iPJ5EAElB1MaGwCgIBjVpn1.aIP3D+h+AAAT4Vgj6GwCgIBi3Fm0.DRB+4f0PxFDBHGwCgIBiTljT.GkL0X0N0X2LQvob0P6I6gIBhXgky.EH4g/Ag/CB+EEdqwB4LgBi3jp1.BtDehuUN9BvoR7AHkgBh0kl0.NEG4g3IgRxBuEDcIH/kgBhUjnz.OH/D8cP/B/4RxwFPEgBiaQp1.INxBvpECOIN5BvIP7NAPEgBiVpn1.3H+Pxj/h/xHNAPEgBh4Lp0.bjfG44I+N3wGJaTFBkyHhvw/4jvEgBhXioT.CD8QfgQfhA/CCOOKAoEgBiXjp1.BDchvokCOQ3AAATRkG8g/kI4AACdC5YAEgBh5pn1.DWN8bjgj43fAYlpMUGT4eG/D/iO+AxLSYoMnjYAEgBhXioU.BpDchuSCOQ3JRBuIPxCOIsgBg4Jnz.IH4QPwg/iB+CCAKkABiXtnV.OmhAAKyINxBvoQbhA3CB+I4AkABh0jn1.aob0NyhvoN9CO4AkABhUkl0.Bw/4fjh/4P/COWCApIABiYDqV.a4b8NzG7g3cH7hHCApIABh3ioU.CDcQbgQbyDeQfqK4BIABiVpn1.3G+NzG74DEtIxQZQhcG7g/K4BIABh5ioU.BScb43AAAKYunCAAUljd8BiWkYoMow8N+H/Ec4BIABhaCoV",
  "NVxvjclY3fAYlpGKDKUPDfh/xHP4Dw4IBi3CoU.cN+G5jdwbuD9wjvgMS0jFBlJkeQKA4IBjXioV.aEG4g3CG6sg3kH8hHeQKA4IBi4Jn0.DG+NzG74DEtIxQZQweG/D/iO+AxLSMUGUxUN/AA4IBjXCoV.GkNyG4Q3JZBvIP1FN/AA4IBi5pn0.B8BiWkYoMpON8bgAAFMXPhMYlpnKDKSxu+AxLSMUGUcHhvw/4jvgMS0jFBlGF/AA4IBiaCoV.GqkNyG5KIb0og3EH4hHkV/AA4IBiXJn0.DZCAASuBAIVqABrRAC4IBhXFmz.EP8fo/BR2H5glwgHkg1j4rqV.0hvjdG4xHDBHMH7DeXSAABh2Ko0.BD/H6PwGEdh/ISIAABh5MqV.0hurjdG4xHMI5g/YbyIAABhZKmU.BBHPCPoRxYR5DdAAANiXEqV.NCB+8H+g/Ngf6IAABhZNnU.BA/8H+g/BsCPsD8dAIAABh5RqV.BB/vD+h+oCAAURSoMABIcBWCPYP/AIAABhZMqV.0QbsiQgAUYeG9DfVlsI6wP7BuIAABg0HpU.EG4AABSXDehvYR7BvIHYAABh0Gj1.CG7IiEACs43RvIQACRoDrEcAAAoiYP2G8h4AABhXIpV.NEH7h/Q/LB/4AABg5NnU.EP8fo/AMI7D+wEAAwBh5RqV.BBuAAAUYeG9DfbCPYN7BQAABhUGj1.0hvjdG+piPSjBHMH7DdQAABg4opU.IbgAAFJxujcAAAoQyEAAkuAsiQgAUliOAAAU4RgjmD9huAaIpV.DSG6uN0bsshAAJMgLEcRRgjmD9huAWIpU.IN3DehusI4YEewbuAUA4QBiVGmV.hvjdG4xHDBHMH7DcQs8A4QBi4opV.EN2N0boyOhTDCsBVFiOMH7DedA8A4QBi6IpV.GkN1cbo3RkdCmGFYCuLEcMEcwfsN9A8A4QBiXIpV.hvjdG5rEcYI5g/YbiFgA4QBiZKo1.Q3Y3RuVYjspg/YbvoAA4QBiaKo1.aQ3VxujdqxHpRgjmD9hvoAA4QBh3Ko1",
  "g/ZEQgAVnh/Q/AAAKCDowR9FNeeoABjTljV.BqQgAEqwFBAAIF4AhitQANgoAVNeeoABi3Fm0.aQvIXlCOi+4WhfQ3of0R9eeoABiXgkz.BuL0X3gphHYfonGCOw3YX+eoABhzhkS.BuL0XjCOw/ROrAowRzB+w3YX+oABhWBlR.NNwFcI+L8TgAB8iAOJ+F/DfiOoABgxghQ.DVEdF6J0TkLyG5D8iPJgKAVgkv.aYjkR2I7UADYiAHiOATFmu.DWI8TAKw/If2EfiOATEit.DcfonYjsP8b4vxOAUBlM.3G5EfG/EfiOASjiL.DUP0eby+Tx8AoQq.1D5CcheQ3IjxcAiQJ"]

private def bases : Array ℕ := #[
  0x200002000004200040008010001820401828104222,
  0x400000800008200040008011001820405828104222,
  0x400010000008200040008010001820405828104222,
  0x200002000008200040008010001820401828104222,
  0x40000040400020040008210001800401828104222,
  0x400000080400020040008010001800401828104222,
  0x400000c0400020040008010001800401828104222,
  0x40000080400020040008010001800401828104222,
  0x10010000008100100000811010820405828104222,
  0x4000008100100000810010800405828104222,
  0x20004000008100100000810010800405828104222,
  0x10008000040100000811000820405828104222,
  0x4008000040108000810000800405828104222,
  0x20004008000040100000810000800405828104222,
  0x200002002000040100200810000800401828104222,
  0x10010000004040100000811010020401828104222,
  0x200010000004040100000810010820401828104222,
  0x4040100000810000800401828104222,
  0x20004000004040100000810010800401828104222,
  0x1000020004000004040100001810000800401828104222,
  0x100000810000800401828104222]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let text := (((cells[k]?.getD "").splitOn ".")[i%32]?).getD ""
  decodeRanklessCell 21 i (bases[k]?.getD 0) text

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 8 k E (witness i j)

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
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 128 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 256 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 384 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 512 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 640 13 := by
  decide +kernel

private theorem allRows (i : Fin 653) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append page0 (append page1 page2)) (append page3 (append page4 page5))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 653) (root := 652) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance8

namespace Erdos64BoundedCycles.LocalDistance9

open SimpleGraph

private def cells : Array String := #[
  "hPEI4g/BBHCDcQbhA/CCOIT3tC2gZHBJkaPp1.BohPEI4g/BBHCDcQbhA/CCOIT3tC2gZHBJkXkp0.BohHEH4g3BA/IXkL5BvIP5CPoW0DIIBjWKnz.RPIjkPwhHENyG4g/EI5E8sloSAZHBJkXjqV.aIjkPyG4QfgAAJokLyF4g3EH4hHEJ8tCQDIIBjVEn0.DbCfYR7B/rsEewb2DfYH+wR9CQDIIBiyDmT.DRB/sEcjAT0wI6wP3EGgBh4Ooy.DRBvGBP2B/DAT0wH6wN3EGgBh1noR.BqQ/LCOGBPGCOYPzkGgBh4Goy.BOAABMhJSH7ToNJK4Rd2vAmQrCOBgTxgjmD+wkGgBh4Ioz.GkNxgnq2D8AAEcQwJ4YEcYH5g3kGgBhYroS.BpDcYJ9g/JQwJ4YEcYH5g3kGgBhWroR.DSF4wR7BuGBHGB+YN2F+gBg0hlw.IJ4QjpgnuE+h/ME+wn8P1JDC1OFNPBkzljV.BB+Q/IbtOaMHDYMCsovYj7jdE5hHYfsN8X4nUkMLVoNPBkUhl1.hAnogT8QI4ID/RYCPAgAIYgYBPBgI4YD9STwVYABi4ooV.DYgnogR0QTwg3iB/EEeIJ6TwVYABiZvpU.0IJ8QRwQTwg3CB+EEcIJ7wVYABh3kpT.0II8QPwQRyF8g3kH8hHVYABhWKny.EQJ+IEdECfEE8QbxA/iCPEE86jhaL8CABkZvqV.DSQR8gfsgR5COQvkG8g/kI8hP0cLRYgABjZqn1.CQT8gjsgT5CeIbyD+QjyE83STRYgABi6Pp1.EhPSCO2BPSB/vYEeBAAQUEDAJ4MBHDAf6SSAgABiYooV.GhCfIRwhPENxB+IRxCeSSAgABh3jp0.NCEeQfhCOAABKhIXiDcQfiEcQnyAgABhVEnz.G7BPbAj8uwT7BvsD/YI4gABgyDmS.0Qf7BHgQAENBRgJ6YEdYH4gABg3IoR.GiDeMCf4uwP4YCeGA/GBuAUnkQ.0QniD8hOILxBuIPxCOARAlP.DRgfiEeMCeATEiu.eE9wnvBHsJ5DcYT1gjuD/hvZaXFp1D8SxRJnaRp1.GvCe4T3gj2E8huYT1gjuD/hvZaXFp1D8SxRJnYnp0",
  "DfCO4R3gf2EchfME9YH7g34XuooiA0PBj1noz.G/BPuCeeBH2CeIN2wI6wP/BuoiA0PBi0Hmy.BsYJ4wRxGAnhBPGB+MD+MCeME9QdA1EBAicIBlzEi1.h+Q/IbkL2FJB7g6BhWZCPIN9ITkJxBeINxB+IR1B0DUQEDIIBlRAlV.D4BgACs7sE8QfhgT1B0DUwGgBjzljV.2wnsT1gjjCeQ3DBPGCOYPx0DUwGgBjZxpU.CwnsT1gjmE8hu06JJXGfFcBSRgnjBHMH9nFlMAoBxj5Rp1.WE9iesEcYTyG+gwTxgjmD+xgUwGgBi5xpV.BthHYjrA/AAAKYmEcheAABLhGCeMEcYH5g3sIgUwGgBjZLo1.0JewJ9YE82Aj5gTwgbswEdMB+IgUwGgBi0Hm0.G2E9iesEcYTyG4ME8YI5g/UwGgBh4opT.G2EdiOsD8wjkL1FGCeMEcYH5g3UwGgBh2roy.2wfsP2G5g/ITjBHGB+YN2F+gBg0hlx.EP2YR2H5DdhuyF4wRzB+YN2F66DQMQXoBj0hl1.aBATwED8ECOCBPaAQCCQBiXmqV.SmwAAKzuMBPJBPGB/GBPGCf4ACCQBhzEi1.DYQJ8IE8CAjogniDeIH8QR4gniCQBhXMn0.CIJ8QTwQI59BgACkhBPEG4QPwgjhBPoJilAxyQNgACQBhXsqV.GxBHiCOCA/fAYAAoiqEEcQXhA3CB+EE+QBg1EmU.BkCeyBP5AjsgnyDfIH+QRwAA5oFQAs5NABi3kmV.CII8QRwQH8hH0hfIN5B/IR5CeoAe4ABh3Kn1.BosBPFgJ7sBHDAnmDcMB+GBHDAn+4ABhXDoU.k4UZ0g9Wn46YGbhRlSD1afjpgQICeZwm0g9Wj46YEED8ECOCBPcKkHqUPHTAtAHNABJiYEqV.NMdhSSfGcHf4eFGFpjsKSb4yg7/Dwow2wE/SwftgR2wJ7CkfBw6BhRhAAAFEVAA4ABhaOoV.BrTHYUknxnB3+HhShaY7Ckm+MoO/w8KUPYE8sH+wR9gnsKR8HDoGFKFq4ABg3uoU.iCPEEcEB++gwABSZCPB1HxwACtCQvkG8g/kI8hPoAgAU4ZEAAABhXqqV.CQjyEcIH74BgACs6+gwABREQjkLxBuIPxCOIT6AIAFBBEAAABg2KqV.bIP5B+EDd8BgACmOog/MUhOILxBuIPxCOARAlU.1sCeWBPFgI6YE+QbxEABEIFGAngwEcMB+AZIoz.N2CesE9sCPME8QbxEABEYGMCemBHWB+AUGoy.bsEdYI+wPyhZgjiC+MCeGA/GBuAUnkR.NWCew3WB+sEdYJ7kABwoCAXjnQ",
  "bYT2G9g/sI9hPcgAOHAfl/SIBjSjnP.G2EckFYX2Dewf2E9/SIBiSChu.CEcQjiEciBHOD4LeBoBjZwpV.NCD8QfiD+IH8QR4gnpPBbQABiaRp1.NCD8QfiD8IH4QRwgnvBbQABh5Rp0.0INxBuINwgbhA/CCfbQABhVEoz.BB+IPxB+CB+EEcQnvDwABJh6Rp1.NBB+IPxB+CB+EEcQnvDwABJh4kp0.OI/EfiOCBPeCOppoaAPBi4MpV.BoAABRGwf2D+wf7A/2COpYDQABhyDmV.0SBPIbkNyG+sg3kH8hHkJ4AACbDYDQABhZqo0.aSCeQ3IbkNxBuIPxCOIT6XQABg2Koz.DQgnxgT4wJ8YE/QABgzFoS.BSEySZogYUodgj7BH2CP2BPcMe1JAABjWGpV.oUk2YIGFOHbB/YP7B/sD/YI7hhlJAABiyDmV.BoIJ4g3EG4g3CBuED8IJ5hlJAABiVEo0.CQniG5DchvSeAABQwZBvIP5CPITwAACkuGG8AABiaKo1.aEJ4huQ3IbiDcQfiEcQnqmG8AABh2Ko0.GhgnjBPGCfGBPAAAlQm8AABhSkoT.aIR+UMCeGBPDAnwwE8MCeATljS.ScMABKSF4wR9sG4YE8MCOMD8wbsLzABg3Bly.DRCeQvIXiD8hOILxBuIPxCO9gBhRAlR.0YI4wRxgfiEeMCe9gBhTEiw.DwnuE94I6wnkNxhPWCO4P+G7ni5D8t6xRJl3IqV.3wjuEfwf2EchfMEdYH5g34X+LkPy3rPBk1onU.3wjuEfwfrCOQvmCesD8wb8L7kPy3rPBkVnmz.Difk9wjmJ6NynmEdh/jcwuQ30p6xRJl6Pp1.DiPkfH+sR0XmEcwf43xfoYXIainrPBlWrnV.bxPye4RzE9G4YTzCOw/xuYXIainrPBk3tp0.3iPkfH7noSto6wCZCxHReMJ5hHMH+N8X3IainrPBkXJnz.cT8nuEcxPRuU8wjsP8buCFyG5h6xRJl3Ip1.HEfI+P9AAATRYjovAAAToTCeYRzB/jfF7ghch2HrPBk5rnV",
  "DXEfI+P3PQlbR1gE+FiOi9z0JW0dYBPEwnmEcwf43xf4ADABhXJn0.DeI+R8fkrEdF4imE8wjmD/G+LzABg3rnT.4n5PcI5iejcp5hHYf43UFVADQBJjZvqV.DeI+R8fmI6LzCeYRzB/jfF4qoAOABiZpn0.Difk9wjmJ6NynmEdh/jfxVADQBJi5vqV.N4j5HcH6piOi8wnmEcwfsN8XqoAOABh3Lp0.DwnuE94I5YTyG4wnrBHcH/Dcx1ADQBJi3IqV.BxHyO4P9AAAKIsR0XzBAAToTCeYRzB+w3xfYoAOABh2rp1.DdfCO4R/B/YRyF83BgAJ8MwR1gfmDfheoAOABhVonU.Difk9wjmJ6NynmEdh/jfxdAKABJi5oqV.DiPkdwf6YjovdOEAAojMEABMwTCeYRzB+w3xeo0B4ABh6Lp1.BvEfI7g/MR0XunCAAUxmCAAmoJhPMI5g/Yb4v0B4ABhXLp0.HEfI7g/dOEAApJiOi904QAChDMEABNwTCeYRzB+w3xeougAABh3Lp1.N4j5Hx+qYjovZZuDAATkEwnmEcwf43xeugAABhZrnU.cR8juD904QACmIAABSWI6L3ThAAKUMwQAE7BMJ5hHMH7DfF9mgAABhWrp1.BqvEfI+PyViOi/lm4MABPQTCeYRzB/jfF+gAABg2rnU.N4f4/xv4rD9E5hPMI5g/Yb4vxOAXBlz.GsP2H6wT2G6wP1gjrBPgIAELgfBg4joS.BrD9h/YT2G9g/sI9hPgIAEMgfBgyjoR.aw3Yb2EfYVhfYN7B/YT/BgyChw.GsPwAB04CQnMJ5g/YbsL/Bg0Bkv.aw/IT0gphPMI5g/YbsL/Bg2hlu.IP+H9D+wnmE9YI9g/00L5eWi2RkHBJn4nqV.CD/h/Q/sJ+mE9YI9g/014peWi2RkHBJn6IpV.GiDfhvQ3sI6wP7BvrxS8tFsiI4IBnVno0.BB/w/of2E8wnrBHsH5pWHxSJotkRHHBJo4nqV.If4/R+Yn6p5hHYf6WHxSJotkRHHBJoZRqV.NIb43RuYjgAAFMRgnmEcwfsN9NeKRNFsiI4IBnaLo1.0Q3xujcxHJRgnmEcwfsN9eKRNFsiI4IBm5Lo0.aCCP4R9CPsEfxSJotkRJaIBmzmmz.GiDfhvQ32COMD+wbyJotkRJaIBl0nkS.0hfi9F8YE+wfjBHMH7DdhfotkRJaIBk0hlx",
  "Yf2D8MN2F7C+wb2D+wn+eJFUnCjIIBlyCh1.FhP2Ce1YR7B/YP9gj+eJFQgUbaIBlykmV.CQnuE9QnxEABHHVgn+eJcIF14BkZGo1.BoQb8N6G+wRwYCesD+wb+JcIF14Bj1nm0.0IN+G9DfYI4MBPGB/YN5cIF14BjUnkT.CD/h/Q/2CeWCPYP1WNQlzg14Bk5nm1.If4/R+sJ+hgnmEdh+INQlzg14BkZyqV.Ib43RvthHmCAAniGBPGCOYP2G6hQlzg14Bj6Lp1.GhDfG6N7CPMEABMhDAnjBHMH7DdQlzg14BjWrp0.0ME8hfi9F7LYPxgjmD9huwvlzg14Bi0hlz.0Qn8T6J4wT4iAAi4NhPlzg14BizFoy.NEI/EeiPIowR4wJ7g14BhzljR.2h/oT0T0L6G9D+iPRP14BhXAlQ.Bw/EH9D8xPsI9g/cAIYFmBJjZxpV.GvB+ED/Qf2E/YI+wP7AIYFmBJjUHm0.KCAAFJWE/eI4hHoj2E+wKAXoBiTljU.GUcKgAUkQfyDcQXiE/Qb7Qvob0P6I9E+wGaBoBiXAlU.3h+Q/sJ4g3JgT1gj2D8ywABhYwpT.NmCfw3Ib2EcQXxgT1gf2DcywABhVnoy.wnhjtgkGBKZgnsgoAEOFTw8ECQBizFoV.Q/IfkNyF4hPKBvtC+hvQ/oj0T1PDywABiXAlV.DWP0fmJ5DcME8wjsP/DywABh5xpU.ax+j8xPIbjBPMI7D/ywABhYmpT.BcEfII9QR6wI66sAIgXoBj4NqV.BpYT/CeEE/Qn6sAIgXoBjTFoV.NAAAE8fB+ED/oH7YEfYH9gBECQBiUHm0.cTxCfoT6CAAFJsJ/6AECQBiTmqV.BoME9XiOIRxgn6AECQBhzljU.hHBgn8R6I4wR4wJ4wT3aB+hYIBjTljV.CB+AAAJ8O+D/Qf7BPbAj7A/doCwABh0Hm1.BpDchuQvEJ+g31oX0N6H9EeifoCwABhXAlU.0wn43RuYrEcheAABKwRgnjBHMH7DewABg5Loz",
  "GmE/G6N2I5C/RRgnjBHMH7DeVMAaQBi2roy.NMI+L0XsP0TjBHMH7DdheaQBhUhlx.iCeCBHiCeCCeINxBuED8II4hPCOA0WHBJjXDp1.1oI/QP2gjtCPQvoX6DfQf6E9wGiwIBiVEmU.DYgjggP4gjhBHEF4gvCBuED8II+iwIBh1DnT.B4E+8COvATzwT+G7wP3gjvBPNFAPeABiaPp1.EQRwQH8IEfQgjkL5BvIP5CPooAeABh2KnV.NcJ/hHeCe4n434f8R+J4oAeABhXsp0.GuEfwfvBH4jueMTFDUDJkOL+G/D/iPxPeABg3Cnz.BEE8ECPEE8EE8QbiDcIH4QRxCeOOAvQHBJjXDp1.kEfIH7IEfZCOAAAmiQvkG8g/kI8hPAAAToXDAAABhZqnV.DThH8H7wR+I7njExQ1AyfDi/hvw/4j8T3PGJihqBk8TAAABg3Cn0.NkI4QP4gjiEclIXiDcQfiEcQniKAXqnT.4T3Cf4RzifjfG/D/iPk8EcFACXBJjXsqV.sEdYI+wP1hH1hewvsG9g/sJ4jgIGgIBiyCh1.a4R3CP4P3EecnPGJirqBk3Bxfi/hvw/4j8TzgIGgIBiXCn0.aCO0EfoH85OeMTFXUDJyCAAAUnQj0L6F+g30H+hPc8YmKBqBlcfOHgAIBiVEmV.NkI8hHCB+EI6pC8heINxB+IRxCfOVAACdguHgAIBh3qnU.bSuD+QftA/iIACIwIMBPDAjrA/EAABg5Ioz.Eg/OD9QfrBPDAjrA/1qQBKQBi4tpV.g31MCfw3ob2EcGAnrA/sG+nABKQBiVnm1.NEI5xHojxgT4wJ4wT3ABKQBhzljU.EN2nNSMHIMCk43RuYj0AgAKSME8YI5g/Yb64IACQBiZLqV.Q31pzUjByDAojME/G6N2I9AIACiIwTxgjmD9hu4IACQBh2rqV.BpC9pzSjByDApiYR8Xov1YfjBHMH7DdheIACQBhUhl0.B4I5wR7gfnCOxfi9wbuD9wjuE+QXkGAMcIBkZin1.EQR4gjggP2yEcQvkG8g/kI8hPseQYAyQBjXKp1.BoI+tBH6B+0I9C/Qb6D/QjzcFAAmYJiQYAyQBi1DnV.EhHkI4QPwhHELxBuIPxCOIT5gQAJqC6aEAArJiQIKCQBi3Kp1.DQRygj1A/aoRyL1BuoP1COoT5uCgATcFWx5DgCQBi5qnV.oR9UI+g/K0R0X0N6H9EeifNwUACcg6mJDgCQBiWKnV.2Qf8rg/UH6wT4iAAj0CDATwwI6wP5DgCQBh5Io0",
  "0QfyDcQn0P9FRPQvob0P6I9E8QMrkAIBjXAlT.G8PyH9hPEG8RAARBAUwJ6wR7B+MrkAIBi4Ioy.2YJ/DchuGC2EehfGBPGB/YN7kAIBh0nkR.G8TyJ94KYP6I8wT7CeIBgzEiw.OG7hvw3eEdwbuD9wj5PUpYNAA1i2Cn1.aw3MN2G6wj2Dewf2EdiepYNAA1iSCh0.BYTwg3cN6G6wRxgf2DdxSwgEgBi0nkV.BsE8ECfsE/YJ/wT+gni4poAl4BjWsqV.aCCOq8I+hH2CO4poAl4Bizmm1.bYR1hHsI5K2COpoAl4BiSkmU.BpC/F6L4wJ9g/DAnjBHMH7DdhfoAl4Bh4Blz.GG7Dcw3sG9g/sJ/gZWBw9gBjyCh1.LCPYR9WEfYI/gZGAHt4BjykmV.CQnjhPUJ7ZkgAJ46sE/xYwAZ4Bi6Gp1.GiE84n0T2zJAATIbCfYwAZ4BiTFp0.DYJ8hH2CfsE9wjqEfsCf5YQAp4Bi2Hm1.FhHWEewj0gAAKOC3YI/lnAB4BiSkmV.BowTyF+L0X62D8MCeMEcwfsN2F9nAB4Bh4Bl0.GiEcYJ4wT+I9EcRRgjxgT3AB4BhTljT.GkLyF9D/QnonoX0N6H9Eeif4Bg3AlS.cJ+N8b8N3Dfh/xH4n6sCATKQBjRin1.1EE8QbiDcIG4QNwgfhBHsCATKQBi1DnU.x/j9j/h/xH4npycynFAAq4PrAyAOKQBj3sqV.0cE/G+N+G7njExQagZRHhvw/4j8T1gdAtKQBjXCn0.OeMTFA1AyqJIJ5DchuIN9EG4g/EI4hP1sDIBKQBi3qnU.wnmE8TAnpgTwAACkskKABKh3RIBKQBi5lpV.GqjBPGCfxHEI8YE+MCeME/RIBKQBiTljU.0wnmE8mCfME9khQAJCDIBKQBhzFpT.IN4gniDcQbhBHCBuED8II5jQQAyQBi1DnV.DG7hPxvjfiO54xMUDUDKzw34f8R+J4xp4CiQBi3Cn1.IbyE8huQ3EI+iDcQfiEcQnqmNFACQBiXqnV.bME+YJ8wT/CeEE/QTACQBiTFpU",
  "wnmE8wnkwTwAACkskKABKwTAA+QBh6FpV.YJ4AABREYJ4wT+I4hH2MCeME8wYACQBhzljV.NMJ5hPMJ5ME/VkhQAJeCYACQBhWlpU.aYR8XkLxFoXjBPGCOYP2G7C+QBg4Blz.MEcYI4YI4MBHuSxQFH9YBkZMqV.BoYH4wPyYD9MB+mBHUWKAo5YBjSDmV.DCOYR0wR5gjzBPAAAkcDqixQFDABi6EmV.4E/G+N3BucG7g/cI7hP2ybLADABi5in1.acE/G+N+G8psAACuwPDfh/xH4nqqLLADABiXCn1.aEE+YJ8wT/CfoT7LADABhzFpU.wnmE9ME+YJ4AABSZAgASeB04ADABh3lpV.GiEdUYJ4wT+I9EeMCfGBPGCe4ADABhTljU.mCeEE+YJ8wT/CfoT3LFAEgBiTFpV.YTxhPMJ6YJ+yBAAlUC4IAEgBh3lpV.CYJ4QT5gnzBP8J+hPcs8AABhzFpV.wTxCPowTxgn8R6I6sYE8YJ7lgAABhTljV.GkLzCPi9F7Kw/GCeMEcwfsN2F9gAABg4Bl0.BohPIXkL6H+ionoX0N6H9EeieAXAlT.BphHMI/E8if8KYP6I8wT7CeATEiy.Nxei9h+AAEIQFE5hPMH7DdheAUBkx.Nxei9h+ieMFMJ5hHMH7DdheAWhlw.G8P8TgADgEAcT8L+G/D/ieARghP.GkP0TonIXkNyH5EcieBgKAWAlO.DeJ7E8huxPsJ/D/huAUGjt.BuNyJ+N+H/E/ieASjiM.ah+nz+by+Tx8ApQr.BqHyE5C8huQ/InxcAiQK"]

private def bases : Array ℕ := #[
  0x100000000080001002000610100b02808104222,
  0x100004000001004000800000402000410100b02808104222,
  0x2000004000020040040020000600100b02808104222,
  0x2000100000008040040002000400100302808104222,
  0x4000008000000000820006000410100302808104222,
  0x4000101000020000820002010410100302808104222,
  0x2000800000820002000400100302808104222,
  0x4002000800000820002000400100302808104222]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let text := (((cells[k]?.getD "").splitOn ".")[i%32]?).getD ""
  decodeRanklessCell 21 i (bases[k]?.getD 0) text

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 9 k E (witness i j)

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
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 128 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 144 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 160 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 176 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 192 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 208 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page7 : Segment 224 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page8 : Segment 240 11 := by
  decide +kernel

private theorem allRows (i : Fin 251) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append page0 page1) (append page2 page3)) (append (append page4 page5) (append page6 (append page7 page8)))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 9) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 251) (root := 250) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance9

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro V _ G _ a b conn lower cap floor ordinary atA atB near
  by_cases far : 10 ≤ G.dist a b
  · exact Erdos64BoundedCycles.long_mark_distance G conn far cap floor ordinary
  have alternatives : G.dist a b = 6 ∨ G.dist a b = 7 ∨ G.dist a b = 8 ∨ G.dist a b = 9 := by omega
  rcases alternatives with h | h | h | h
  · exact Erdos64BoundedCycles.LocalDistance6.complete G conn h cap floor ordinary atA atB near
  · exact Erdos64BoundedCycles.LocalDistance7.complete G conn h cap floor ordinary atA atB near
  · exact Erdos64BoundedCycles.LocalDistance8.complete G conn h cap floor ordinary atA atB near
  · exact Erdos64BoundedCycles.LocalDistance9.complete G conn h cap floor ordinary atA atB near
