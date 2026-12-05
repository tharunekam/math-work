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

/-- Follow a binary prefix tree. Values below the alphabet size are leaves. -/
def readPrefix (tree : Array (ℕ × ℕ)) (alphabet : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, bits => (0,bits)
  | left+1, node, bits =>
    let children := tree[node]?.getD (0,0)
    let target := if bits%2 = 0 then children.1 else children.2
    if target < alphabet then (target,bits/2) else readPrefix tree alphabet left (target-alphabet) (bits/2)

def copyDigits (distance : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, out => out
  | length+1, out =>
    let next := out[out.size-distance]?.getD 0
    copyDigits distance length (out.push next)

def unpackDigitBlock (items offsets : Array (ℕ × ℕ)) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, out => out
  | count+1, bits, out =>
    let (symbol,tail) := readPrefix items 321 32 0 bits
    if symbol < 65 then unpackDigitBlock items offsets count tail (out.push symbol)
    else
      let (width,rest) := readPrefix offsets 20 32 0 tail
      let scale := 2^width
      let distance := scale+rest%scale
      unpackDigitBlock items offsets count (rest/scale) (copyDigits distance (symbol-62) out)

def digitBlockRow (items offsets : Array (ℕ × ℕ)) (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let data := unpackDigitBlock items offsets block.1 block.2 #[]
  let result := data.foldl (fun (state : ℕ × ℕ) d =>
    if d = 64 then (state.1+1,state.2)
    else if state.1 = target then (state.1,64*state.2+d)
    else state) (0,0)
  result.2

def decodeRanklessBits (bound idx basis bits : ℕ) : SearchRow × List LocalWitness :=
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

private def itemTree : Array (ℕ × ℕ) := #[
  (322,342),
  (323,328),
  (324,325),
  (0,65),
  (326,327),
  (1,3),
  (6,32),
  (329,335),
  (330,332),
  (66,331),
  (2,4),
  (333,334),
  (5,8),
  (9,10),
  (336,339),
  (337,338),
  (12,13),
  (16,17),
  (340,341),
  (18,20),
  (21,24),
  (343,358),
  (344,351),
  (345,348),
  (346,347),
  (27,33),
  (34,35),
  (349,350),
  (36,37),
  (38,40),
  (352,355),
  (353,354),
  (41,48),
  (52,53),
  (356,357),
  (54,55),
  (56,64),
  (359,372),
  (360,365),
  (361,362),
  (67,68),
  (363,364),
  (7,11),
  (14,15),
  (366,369),
  (367,368),
  (19,22),
  (23,25),
  (370,371),
  (26,28),
  (30,39),
  (373,380),
  (374,377),
  (375,376),
  (42,43),
  (44,45),
  (378,379),
  (46,49),
  (50,51),
  (381,385),
  (382,383),
  (57,58),
  (69,384),
  (29,31),
  (386,389),
  (387,388),
  (47,59),
  (60,62),
  (390,391),
  (63,70),
  (392,393),
  (61,71),
  (394,395),
  (72,73),
  (396,397),
  (74,75),
  (398,399),
  (76,77),
  (78,400),
  (401,402),
  (79,81),
  (83,403),
  (80,91)]

private def offsetTree : Array (ℕ × ℕ) := #[
  (21,23),
  (4,22),
  (5,6),
  (24,25),
  (7,8),
  (9,26),
  (3,27),
  (10,28),
  (0,2)]

private def digitBlocks : Array (ℕ × ℕ) := #[
  (716,0x96e05fbbdf92bc2e63c43fc5fb188e9f88adc4a9f15f1401a709f0c335b86fce7b78f7629bdefccdaf3c7cce0562ae3e1023e07cfa9231b6b603c86b7c253ac2fdc5e6c0382ff775e44fa935c311c60df18724e40da1a716beb7643bbc88b8ce9f6267f081876f09da402305ed8740cbadec03ee73a9dafd826f9b2d7688b9184f4c332f2b20ff1cb401cd418b38a55c11c3b0266d9b34f9eb18e66b61d234fafaafb195f78f991a6f7181fd7a099c03729a1a714b61ce1925ae2ee665605ffd1e098e599b43b802721a0c0fb35392b5c43d994de97a69361af02ad2e83a701f545c0f275eafd160bdc156e2a47883c4c03aba32c321ed02bf95f4f08ef6185d4a091983383ee0972fdeb83ae39810e09ebd0ff67f13c45bc4e482b24afaaac314c07fb4ed2000e48b761a56747ff1671df185a11a93679312e9d20e22ede21cf648c1f23dcd15c2cd71ff458b91b0e70fbc2f22d7dd7d38c0229e53129395fb8b14ea6780f9c50917f389ef74bd8925d9225dbbebd3adec101f7d32b7b1f7268de1ae1c2c5740cac697f3d2294b9fc52d7d67d68c6fdae00b91e737af1b58928f522ffb7b7c440542f35dfe5664e04ffcd959c4059adff6e153da8f75eb7531ee6d7893922d3f4c9b30649eadef1d789e15f6bfbc4d86b86e5077ba7f675fde3bfbceea3dd7f9a152687097ef14b50ca295712053ee92e74e5edccfbb9cbf875750fadccf9d880c0d6a03194b96ec9df43e0ad6e897c083e97672d784b66fd1f67ab6387c93d96925bc70c898db90fac31c5c67a7731feaebd59b47b551ca5faede3acc80dc7a292c8bf2beef2e91611b217c39c86a727af33ec7b5470d873d9c81f354457d783a71e4c2913964a2c94ba2e4af355c981f45b248b22fcb9125a9eaa28d6897f1819bdd451a7e24b7d2fd1d693a7d74),
  (708,0xc130d925b8e4d9d69256b2d44e4f4b934382e9696435c34f505886b8155870d6c5ee587551c1c1321e00eb1257d399f7f024bf880785992e340e035744ad9561de89c13d6ea976f20d66ba10e5854795d6e5f7120091d53bce4438c729c7c3be15794a1858ba2a956482a6526f29a490e789219ccf3e4b5d0cdb9c1216487e5d545ac3a2641fc8161ba79237edc761050b5f22c0256f5246da0e72e5f020d183b18b62127230d7b972f447f0fc9856f984e31785384eb5e12ca4f7471c406e328becf1d7f70ae980052ddcfdcd648c16292f3c6b6b9a6984e6c2846096b72b1c9249818d8819b6335b175a4ca21e8811c3409862c5af10041f1dbd83080e13bbc8e2e3104e26d79e341b5f794327283a5127378de3d18eecf52f3c614db3134c42646b2fe50560dfba9e58603eba369c5ee2e85853ac184eef8206788b3e069ef7a4ad61ce1f73555a81ff9eec15c6e2c2ecea4c0bb4fc6c5f501dd003255677231f4dd897e22fe3cd6754229d4942fda6739bf3312c077a924a2cc555466af95cd359eecc922c80f5996759972438632373df9b406061e8e78c8aa622784bfcc132a229f8a91914c45345398123fc5c70e242a3334021e20060d2fce31da4939eec8abf542af1d74f59b3eee02e424def3f794b0e25bda7561a68af494f0756deaa167adf9a752034ada2008d4afbdf9a63f8808a8429a83952537aaa130a47ce4466c34c3ca9c2237561335aa652bf8086a00e1290708bf4ddeabee8873c6137101e5df85aa494df7767aadba21b747032003987a202f6719ebc1f3ebc484f82a085d93d162e3f670e5b3e49edc2d71f0a01b2724de90002a040756c41a4ce9e5a99e3a7708e1fd5cab13dd59cb5449c496cfc852f55176d7defd6a7ba8a71b448013fd7025),
  (796,0xf56269f0b01cdf1d7e8f9bfc712cec4dafbaf4992f44030323c376deddbe88b7d359a69a3b3c593bc6e254347c2daf3c74d264ba21f62f38b936e2a38c22d0f490e7c2541b3f741be8e5528f5201a8d58eb23877d0be9ca3deb417cf6125e1fb10cb19f70a6150deb379c196f0e1b6df806e91122e71112b77b74c8b9080743c922c125834a8d2fd17e510c019ff8a0ffc519318c44fd9efd5c738d8d9d842f8f25eedc8b6f02846fd39927bf1881ecc89ae9060504971497de3181e4848709c7c2207be74a9e15fb81f40546ec38705666fe2300e1338f94c32cc9b5036d46cd9a7e90d7ee475e7d8a69b512724ba5ae2f5d3db9927ad45e7ec26d593c21d9576283d142094f15a2483312b21ec0dac4bf9ab50b2e038fc6918d6d14353269c9ef367dabc24adf4495c5b09e5f75f087315fd8df23206b70984c0b314a8028e1bd2d882fcad614d9e7d8c8ea3bd250fc4e9797e0bfa8c964695b629b545bcf2d2d8c1b1af7a3fe9ca58680ab22f938ea158b5a86f451fa4582c0bc8e78a19a492521ff297266c3abf114b79c3ab61c7726721662549b2c12907dc8f4dc000dbcf564c544ea204bc833a015dac9a052b04ac6943d7c98c480ee7369353f884f2096dcc59629aa34473c3bc1c2d8e0c6626166327b127123ad93366837930e6626368295997e0931b47ec3bc847ec35930a9984c07619ba05fce6c6a2b39f4cc1b4ad93180d7f4127191abe0b4003340b1457b3afe33c988e3d1eebda18d4aec6227619db269eecb91e019c7ac91006560d3d97d8cac39908a9961d3b5a9eb7a69f8129f57542294d5e17c1ce6c9007371bbc6038fe481e591c44433478b8594301518010aa89680384e117b73899f7206fb77b0eadaa385720afaf072eb6112a274ceaf600972ca7bdd9eade3711bf55153cbcf193167af738db44640eedc98df5bb21f5e378e301d18eb0e70ebcd45c2ccac0bfcba7af0b31b4481400f0952b3daf492dd3c719eb7e45d789e26f7bf34c7c39c32b927aab3d2b4496c011a49f724),
  (899,0x4a3636257feae8e3346c18efc99d2083580eecd5ffc2d5d54f927d827334e4a6629fd4c92d34e787b7e4b9d4571bf7af92d45ab14d71e1e63e9fdcf8ecdbe14fc6e57b987fbd124cf10b7a43d937623a390b4f1b53d4f886c0ec95e9920b944d4f2f771117c506a9bd674f32c0b90582bae81c4863f61d4f47c9a1c1771657d97d8af6658abfb6be0b9628dee58f72c3ae5d6644fbbecd877541b702d927ac12f963a62dd1b8123c990715256c9d20bcbe6391144caa62d61d33cb9aa20e0947907b0e9b7b92155157d159d84ba425e32106d26dc7cac1e85911c542737980a8cea4ac0b692c8900c85f21c9714350325325fca612ca6fd88e9ed4ec2fdc952c971a8d84e063e584f9e496353662c38fad17a16b6fe6dfa00ae28b17bbd0ad850c19b9f3b528ad0c5b5609d4faae030c5fe3b1176798dab229e4613ad372b81d9c945c3161bf38a30a104c4deaa28c66c1246d820a59074f38b7566e6a2ac50de570f599884f2d80c09a4f240b0dad48a5eeac8c281d42edf7e5845a26eec606d6a47c0f57420c1764e22ce846b4b092907c19f5a6221f0f78fe984549418880974e9f94de4609dbc1f45bc566cb9243d11b2091e808de00b72ec80138a4f55a691fcca8e6b4ac847f6c039188cf600959ef1efa97dc3e12e858142b619db01cc6f7567ab615200d013d3a4018d597af0a32b20b1be19960d34dcfb0c873a162f0071e019c783c6e5ac4c3cc0d9fc468cac55d2140af678e5e48651c1d80396af2cc3049d1d7c0588eae3866aa49453e125be504d00d3d39927bf781f30a206b02c5c8de1785edc2a71f0e78c26e223abe040bf33d56c0b5434b16f5c504a05e5d3d78cd0a0b84045944d40cd6233b01aa1b0b28a20432d4303ebdc8b6a2ecc5c1ac5b4051f3b4f76e63dbcaf14c6859e9dc8fbb0a01a596200055337ef7a69b705e4e927bf904bc8e5127394300d1ecdb2fdab79572126005e1e5257d799273d120550f44ab18a00e02b64b4b400b5626e00a5bce4a4a504d5a17f6e875ab01bf751699bca876d3106a3ec018ccc37b73248b52fcb912b781c93d783e46e24e494ee857f9ef7643bd8b97e04ed870db7c67aa8b9fe24814eb9487b44e5bb5),
  (736,0xc5176bf67df573a6f0bb893f9ff7bb68996e97d731e6fb6da560bfc43b130d922b6f9e83f726dfb9c43638a6af1cf1e798ac2c1205f8cafa2fdb5f107f862c9ab055a61ff036d7619cfa48af0bf21e526df8dd9e8fd24de02e41f3554eac5930704bc15723811d7f74fe0eadb5c0e4c1676afa7001c075755c149dc1c246d40c5ac121893a632595a00434ccd03a62d52570cc4c5125220210fe493de413942843d5d79a05eb4a442d6580b31536496c2c96be8bb1e2c380b804615b18bc963dacca31e6a60d056b8230f923927afcc87437e46651cb4c0b316b3179397144727508d9a21d5b7444db0cf4ee3b1c721e18eef0c704d07115f55669d6846902788b55a8ee0c1ec3b0ab9a9112605e48b3d79791605864a2d6202e681beeebc196303133b2744132d2d06413892b11c4487010c539c48e40901b5f43579638907db00de9cf5638f561995446f09f0b92a54709f5e11b4ed237eaa118a574da9104c7360ab61428074537ce5afb18726f75bb5b1ec957c8a409849f697cf7606b51ef1f9588c632d605fc26d341c6f127c4e344d299a5826d6e2b260e57b1c6f1c6042297a065d14787f63b0dde3b4004adfeb0b0c871f0cd060ca311fe16df005b9172b28d122ba6e16647f5f53b31b12d80a583328e9d32b3c9987542ebcd405205be34145900e7bd98a3a3701033b56235407761ce1a40b3a302ffc918c1e909d6166f3eba354756c39c3227d7dbbdb4c501be5312f6493b12138ec96e59dc9bd16cd3586b86437eaa2a797defe218d4518da24fa1272ebd74f79b21f5e2789bd97de46c78e6f76e53db1e357d6fec6761ce1f43e4f458a9d5a0bc21e988eee47dd4585eb150b4400a66fa0ebd1dc4e4b1c40e2b670ec96c900744f55e65d605fe4246bcad3f1117924e49ebc28feb27b8b9871a7f7a7723ff678fb8bbf3cdd47baf5a9edc2f5f6249526f0a50ab87f5),
  (1001,0x5c5f1d5aca17f326069bd545ea5a97fd1ae6fdd61d1d35948c747bf9c96dc667bb7ba4da44bfac83be190ef197f91967bdfdb4eb265fe45456c2756a1fff2410b031bf646b1771d6b76f39456894f73a390baf7f2e4e572edc307f93503f886c0ec95e9d5d7dcf87f261f7d1c15add1149b17b783a4e3e4af3549547e4066d0eb17d8afec9aa5c12c512cd50f93585bcc255f964e68871f47e13185e242313bceb091cf555cc2004c8dd218aa8e3679707a3a61e8e5878363ad8e63e1020c3f05854641f2c638e6a225b90e4f75d4b08c1d899d33c38c10e16881cc56499c78509292944df00bd259ea5cd85a7d01f388d1638808d542314ae98a0f70cdd47baf0376d70cf5e3b8c6fadceeb606fadf9a55c81f435116f2eaea816c887d444db0981f5935a16246c3e7aec5f54bb038270e4f362a478c0043d1017d1bcc358d8058591451e03e9c0cc4245929e173c4e4b924194a068d301bf5733f4223cb00f30743bce01b04cd9054cd0567746e0ddd8707e73746ccafdc191476790099a2c8a8b301e5e70e94c70db14f43e1c03856a793336a870f445b384a8c55c3a3eda7f58709261ee799b905ce7f7a4edf076ec2526ff2d14b68255b17f6731e832495220ab40d09fbfbf797b9bdb292d86493a92712d6d5ff74e95ff5bd3d5a8e78c3aec738db880bf264b58e47f5c97f6b90930b7c1f68657d7850fa92409fbfb7797261466375ec7b245817225684297b027507d2cb9b32c0aac12960bf4a05f85607e085a62b17688c709900dca7c90dd137c0965cdab03dae6c3c2eca97b53b414ef2ec2d72d2ed1dc58535c996f89affdfff0d8dfa8364587a35d342c3f9008994f92169052c599f9151835ab8646e49ebdb4b5f45d91986cfafe9ea591840d2b67ac9efdeed2fae6775364236b3f3fef76d132ddcd858f35d4e5d42d83d7e5d0ca69aa2512b7bdf9e6ef23896a2fa3afbc5fb0b959dda24574db7f95c80138c6e1a363784277511bb5f627fc9bdd6f3bb9322c01daed64ee895de4113f80deaf7efd8758d38dcdfb70b2ebb23a1348099cee5512d00703b3dd6eaff9142a17dbbd8aec39e35a9eea2b5ad08367d4de8b179fd5e3e49eabcb3761cf184debc1f1faad006d8733d9690f6f1bc6d4f76e639b9e3e9ea7a7731ddb234f06fc7542ebea95348015f45b34d614a0d269bef9ff31fc8efbaa652bab13ac8a95ffedcc87d68902ad49bb0bb54f9f9faf9d5422a7b96560ca8e23371fdc5a7ba5262c),
  (702,0x7aa905c7080a671ac93f957a35ae8089dbec2155a9186d77798b63fb29d0d3b9c5c679ae6faa9a5c678eb9aa8e309cd84718655b4a9ced1a0c091d3c4ee51657314cdf91d21d23157b80c81403e0ef68af55e1b10e78c269288f251d42e5f33e0220e808c6e12e725a4193317d56fac439e3e496271c4c485804f3741340d818da24328b7e4663594e866ef09572be0cf8003e86e94fac3a0bab1a8d6e7386ac0a583806ebb1034b6cba1a9c171f150dd712edf13511060203726aa2cfe313e0ac0c589fa2e49d334f9e6528995d70fe8e4f6ee46b7baf08610aff2c2fe8bbfb295c78e601b18db9d781bb28e73cfa8a983332a1f1bc4ba1a510f8738691a6cd68b5897f2e9cfacc221e641f7b796bcb388ce1df59e636a2761ef1ca21436ba295203ab0ce727bb3344e29bb0dea2c709f0f935ecee892a28c1468fd82037dd9719eabca7d6a2fa74d7da0522118249349c23678f1552636b616e45e3d834488eac48ddbb0fd2d4ef14ddef1ef928a5ebc293896281567459f697aaa031dd7f3a2ac57f2e0f33ffb6a1a979d7f248e605740bf6669bc853d104625bceddf74e4e8613db0d70e537ef7e46d7dd78b309515c7a242f63c6cba1d46dadc8d38d6d8d1400e8aa9bedc2a7fb12541f67c9aa27d7dd45a5d2660cf497e68e6338744a8e42d410f67ceb0948fe40e6beedc956c35c35c60ee69fb3aff8dfa2d9ead4408c92cba7aa8ad4b02fec9bdd7d956f5443094542552537d1f249970b78b2897db52ebc6b53daf493d51403df0560ee97210dfadf925e52fc8f6415650b3d17ee9371117cd4a2c4340757a5fcbb3cab08c8dc8025e49ebccf53c90a112ec9e766a45bc0424c80096b4803926251d4ba49f6d5eec6dda3b5cd7edccd35c40bff95f5e0e9d59240499567f9d72),
  (854,0x7aa8ed84a0fe3a53346c69456e90cd378d815e249f4bca66724f53e5c075602f67dcd1eb0d5c4cafd1257cfcfe32e36e6c3f49e1a24d8365d0cd0686277657a6f49d9b18d37d6f487751cf1caac5dc756e202f683ebeaa5c7185fdbede7d4d7289d6246e09c07c6d404c9fce4e2d2de9e64f302d8ebe12ff5d6a7bd8948bf46616561ba6443ecac226efab48a28aa4f312924cb05a1374ffb02bc1cbfa14ec0bf054ee326837a7710d7b8b347b783a3f664476b5631c4e4c3e771ce2f084c7b443f8f427b9b03e0cb50b1825b3f807704ae640a4b2eb8bcf16adc0638fa1625802a9671c052e338cd8a06d860ef3c27bdfd93379c4471f26be532004aa9e4066d9eccb3c5c5c719e3996a00d15a251f12ad600d16d0b0fe19171ceec1c5ade2c4344bf511b4eec896ca4c9064482ae83128f8681723ea36ac71527a816a8bed4d3b18fcb420398cd837bdf96beae1eb8f51605a6ec3de33790f312c6d122625274cc64e2bfb27bb9225f66492b757eab430d575e95605cd2bc9e8ace15f7eddc78bfa63d84a56fbc383f3b20d5f4d3345f10bd6747ad568d51ac05472a94f55cf993f75a7a34924a90d464ee98e43ab22fe7e12e9eebcf39e490138a5f9492e73ec97d97dd058e6aa1c6c876f39279318da40bdf289032528dfa7723eef08110ac806e5354f98ea5a01b276cdf2811e68aef749b0f9062f2d27d8e41c19ca927fde7e3e9375430862ddbad9fed85ef9f9ffdab0f0e4c4ae653a6a8e767af12d8828e136340d42c2504e537683e037ab7507d2cbfbd16c87d61d237f42b4f4afbc75db84dd680faead06eae139b02ec535873864e75c2e95f75e9724f751699fa2e0aa1d9127b2d21ede37824deedcd3571c3e33d3bdd32e387f1bf45f31dd873864ee6fdb891802fcd0e6fd799e8db91d724b386186f62b389edcc871e880bfe8e4120a123947f33fa7d46f5e166578902ad56dad9b34d359ef3f69e5c35e39e02afab7bcf6a2a461af36a11c0fbb321dec588d5ac093b92400afa7321fed2fc7c0fea00e242c972440037ef7a49ea491595df7703cc7cd5539e1b34012cd52d4),
  (896,0x937c479617706b968ecf76f737c19729ac00a8c43db6012a5eb22bde23a0bfba5b8055838071094dace619d46b1397d30951dc920cb6497f3d1f25762e18bb9663f8446a2971322ae1d502c0d2d788ae2993b4126f1350718c05322b5114632832191382401df06cdc136319451b268c2c30a0f812c90e2a92269b746df27c9082139c6a083907955d4736ed0e321847c289d96845484e507e4c589e40cc9baaceb1278ea7a3d899fc0094b6802de46faa94dc016dc15b378c514d837a0a6912cd57181514ebb8c5231b5cd871cc7660424314d2f45885c2057054b8497505e59c40a70ba5f24902d77aafb27167049726d35ab6432d45ddc64e106606a236551168841599b126d1bec478b25db6323801daadd3d982b5404903ad7188161f114fb38a7d3e7cecb053e1b5b14c3e98cce106c4068a726e65ea1c91cd626a850f12cb6bf2c1bd0c6fabafb7093bb0fda019ac4bf437e59bbc8e2ba6058b1dd87b8602c7cc4cc571e8e0be5cbfe06004a9f9002c750cd718cb84cf1ae6e1f16d3fb11d3d00ca841eb9a6cba41a36d78c158aa16b9e654e44fa2771a23e85af92eade12ce38709cce6bed12b24940ebaf926788c39c9ef7f64fec3089cf953ec27bcba5ba13fc05ff782afbae540a22f6b3b87debf0268d313570deae131831c78ce90f3c640e0faf110940c509e9d266627e43543d045734670851639bb0e78f9a94d0fb8653638efd783f31e880be8b73f75472174d6394c3cc75972301ef32c3960a803e9dff82120c228c8967bdf92f6f04839621011a95f55e4beb5236bee006d9531c82e16aa0892e45e87b32789f770707df4856146a3ea0941396251f77f1a0ff3553e048f20336cf665930a2a807dd7dfbb8c85701be88eb7a00c3ef7b78250965dbc5aab90984fa0c521e19172c2719e81e7612eb3fdd50d507d2cb041a3144bac05e527da9eea4926e109dd84cf7b70b4dd87bc7f7737ebc2ac6d4d12a24399fc0b3d5bda7363c6fa532beedc956f1bc21a0ee4bbbde3b93ad4f7ba39778780ed0a7534a4a22de55552000afb733d2b1abf04aa386cdf78a75eebfee33dd545eb735f4b9cd8ca35452ad4405f4e49eea2946f1203ba79539e4324ad200e62fbdc9265a2476bd279038a4),
  (942,0x9f4511d1f4add5a7007f6103789e12fd20794b0939ac519f295164e466f5bf34761ae1ad4569f0b0f47bafe5f9c524de62ffbcd50f6640f24561e27712526026042726e311cd3c9f0704c4931c8d89a27832967e92e712b6096e626a8a2f9e98bca21605c8cb86277c2b7fd7471ac187b221e2449f192d474f350acb461c7ecb82c5f1d36ffaef0a9d2b7e0e870cb7b608e7c770ca177143fbafffaad01901ead5b1f37f9bc24e2177ed72502450ccf5617edf2fac74fb55f90e1c33fb3c728c2d3e0387be6304e06e61cf30350d08f2992a8b58bf0b0e3ec4e93276a23b5e0a319ff6cfe174c2d445b3ffc0e2d44b35c91e0c34535fb152c1a578cf5e3749f5c452ad12bb12fb3a1815ab84eafbdfa7d568c46d127cb0ba2c4666f65249432fcbaca99421c202df448da89c0bad91a362f96c8d54ab815dc05903b651db9b44196a240c94ae678e11cbbc3445ba0c5c875ca90ff368e84c89aac13d401d2969681097572b32743156131bf84c7cfd9bae943de3fe9e958518e15881f4f8f26b87629186460c3d81f93049d907e41cafdf61a9db9973f0629bae88b2161bde981ba793d2e143ae2e8949ae49dd897b93db8b6c03a3a9d65198a916fcdb6f5d89795f1f75397953b0f8ffb58e6c3fb8bf534792285fb7b5c006bb67ad39036e31341c2e2c0360fc16969f2cf583381e8bd93f06276a8d374ad8f463e8d44969b0b1d1e05b24c2e7f678c03eb1e8ca83e68eea8a60e449730a48a328d7923cae30a9b83120f23995e13b0a81d2b7b0019db31a6a260a56b42761ca1e9eea89afabc61dc4cdd87b87c9039baf12ebae1aa71158179fd768064f2737bdfdcd6f04823319b0be0afaafbcfad48ea58798d15c91bde629358c209562be5f05b99f17bf41f07d1fee8001bf58bbb6cdaae0ca43954e3b5303c9ca9c8c1e58deeb4f5d8c0225033e9527b01f544929d9c25d886faa8b8db9d7f146a2f39f09012361d7b2d2d6bc255c635314edcf1f2ab3d3b98eec11d49ea009f1e9534800dfa2d9a6b0990791c4ec3fde7235ce277b39756cc3fbad34ca6513b53db990face97d11c5e8ffe234fae241d58b3d7bde7b42c1b3989cef30ca7bb9914469e7f1670d2fa77bd7451004fec17235f732b9a89695c2ddc91fc9ce134b0b6e63abaebcdfa77b4f2d1ef1fc2477e69fc25f8031c9eabcca3f122fe1d60cdebccf4ac9254153343f5b6aff034f47f10da121375d92bcd574b6f8127e4061b3ca6f312c),
  (881,0x3db836e2920ff22aa44c6f8afc7dbf6d92e6d32b8f79ed3a0d53f767f3d3e8ee672105c646d241fe92b1c7196b64941e1c93eff7b77392f652496f007bf00a52139dfa053dc572727788604f8e9075f74057009ac0c7e403eb86e8e5df80c64aaeb882e41521f0e7c477efafbdc5ae38495d8c9c640717050fcf8ea6551e87498ad14d5892f744a364483f84a3283cc54cda1469724d2e00b4919eb16bab493ff37447b61b23cb7f80e2519da412fd3d6a23d860082a673d9854ac35519c38361df6e9380cb080aa0c516c2a7f5a6a24595a04bf20971d13fe74d5d1a185ec2e52e05ab168673fc1007550132ca3fef965d877ccb7484390456f2308f03807fa8fe39fa7b73132afb0a46da5e8b5cb00b6b8664217edf24930ad5238461706f3d0634fe502275c59a5c0b567117d03ceebd57de7d6a47ce6aa31f60ab9869ed84816703fcaccc81f0cdff7a2fda73791e2e48dfaa8a32b323e3ad0022d1b42261e3420f9d237ab900c9c0d186a42681ae668def75288e1d650c96f0f78e5659be828da20a71cc0a9f037d6fee6570910d053bc2a748c963dcdad124a713e9925a526093b5abed4f6ef74cbd17e5cefe6194f7771b5a6239146bb18907de5b746e0ef800b1fe6ab8ce3819c03d6a3014c00bfc8376d6398f5f0a92b78d4af58dc8d7c61827a78a84e2e59d6139f856ee02491819eaa074414bede0dc4aa00759973d229002fdc6d7d80ef711e434f06702a028eea6d170f35091475625f913e7ce45d5ae42b41be30d35d8fd631579d781bc740f8f47baf057d7b8a000e991373dae8e5a75810ba70e24f51ed98ab8187b926ec4945b1a5b26ef76e5a9609447722fd9e3489aa58c2c3e1803e7eea65b64832653c60b312fc34bfaabfe395900e535c28d02dcc95f75a49ea448996788cfb090e5c9b7b78018bf6e48a502236b4825510e0033a3cd359ebcc876e6254a5d588e7bf401476cfdd7dc7978e8772ab8e8e43359435f578c3e854dd517ec0e895bd5768d45da7c2846595c3f200776d227bdf9a7c5ebfc720a86eb66a6f6e15a7514178571600137af0ab1b825f75b996572f5e0f41fc46cb28d3d162caea3dd7f24f55a49bd89002d37226b354f37d11995),
  (915,0x3ee32961d134e1fbb0094b07459c088f8c597a94e2742fdb36173c5ac2e7c1dd656e8d2c72407d70d103e76ce6f55a938081f1d77a8a81842c1f7c76cd2d4b0c38713ce485c238e7b9f6546745ff704de58a33a06f1d7aa9058af18a5891cbb9f223b91e5c8c24bdbb8e1ef6f6630bf6ed0d4b1ee6acb82a616aed03b9f27384f254e69b8f7dd16e2929e52025a4cae9671c006747d5447373c7089d6efe088bba8b8be1e9be5f758eca36d78802556ee57d495b8cf6a242720096cec171a54c66faaf24dd090087c731c0dab311da2c7c0b10d974eb09015eab4d2d8ce1f35ae837af6c5ae83e57bde9e85c1d3e0b70b09d14e36a6c3197ca4615ce19381411688714e87a1539942bc26a5c10b10bb41c9271c2cb100dad0212e4fe37e8b14bbb0f714b9c4be6a1ab517f79aa15bcd94705380f4a263ad08c38d298b20e8160d1c35a80bdde6b9bdd79147f25147e7dcf9837b5c924ea045032b08144ef05b56801c916e89e84c821cd81b2574d268a45ac297a45ea0faa2e93d7c8a5c3d116a3d6c6892830726fba17a19a05b994531eb0a0d2cadd7b85ce3db72546e17ee6239055f248502fc82f6a59d0886c8188eeaf833b18698b41639d391430f45b0551bac98aa932414276a951ab0b33dc2f2a306dc900989d86c0d2a604c7db3df6c1280243654c346a2a46dd645718752568289e22bf827625c09415aa949a40c96906a049ac6a4d6312541ceaa3b0ac6a7b609225dfc8722f30584e53bf3d6212c3aedd3b07d28c96bc8198d8b718c2c33b75ed7a5a783abb8cf5bf22ea40618d40044def7e69bc21b28d4b5490648adce8346280e518c9d61cde33ad0e932f304e79c2262d5dd613c8fc396c368a91482597bfba00c1c930974c873a82dcbceaf98ba2188508de187ad596a3c2256a0a593a673ec76947d4f6e67af805e6f1cfafaf7b99d2e6396eee374bb9ac64609cb0b744add35e2e48ab8fe6712b9b923d31b1b30327af22a3c2d4f5e0f06d0c5ab0f6132a9405318fd051c21d9ebdcfbd624187b056e1290132e31cafa3662663ba00e5deddcfb1f0a02b059178538a4f5e643cb448004f24d24e4f76e49dbc24b3d994b313afa7321de47386d724f45f3efe52fdbe873ac6ecb3db851ad22ffd63d2bebc28d3f124a94b30a33494290003450721f74c5),
  (1223,0xe16265646bf56a2268927986f7bfba6aecbfe1f1f60b246fa5750e29b7db17fd3c3303c43f757f5a5b1e87c1b037deecd5afb0a3feeb06a9da40d72297223af844639d7cf941fd253794aa616564b427e5a0278cf55c27d498e269fc8f7853f8fa75985f9195ca78234fb11ae6b3dee52be18bfe10799192f8ba9e75660bffbe8cea81c1c203bd85ff8f09619d0e72f3165ad07ffba768a21b1d550b2bacbff85be8977975f70cd46e88d663ba4db7bb79ad382b7d9070cd4f507fe7832f015a535c3788bebf70f59c7f954d941e5ae1014e4f43c291c05c93f4d3a5ca70a9d38b7203548bf1a9c75e13ed1dd6270383f4decc4905a021f959c3701b9f98637e97679b9815a183e139ac044da792be8fb355b0d822e41615679832ceaea2a5d59ac4b886c3518ff390369c21a2df541f4b2c7d62e350293bce09d510a0d10e175b86c73b11e24b141c36e9eb7249fa897b202682013edaacc3bb201a596418acf4116579819300f10aa1d8f7ae334bd10756a81201f26dc371e62e6732a1f4683515b2c355a17edab8862d61e3fc8b42b0640ee8dc3bd483701ae19745b28917dcc27796a280eb8697da28b12f5513b664d61ba4a11ff4955308b68305c1e870b3c0379586a1895ff2b9e68219b96e066fd653b9c7357491b17ce57ff45c24e3e9e32d4d2e2ddc0c448ae56a1f27f247ab8947d17fdfe07443871d866436888a7d2a5fbb6450ca6e3b088c1244adba9d2625ec695a4ea285990121884e5a2e4ffb4b911b354572958f4e0ba409e5c733f53ec4a6d045f05471f6a8587005a40cd22b16af65540453f683ab5e3c8029c3ad02dc6880542756fd0ec584c22a09d4a59162fcc329eed815fb161d8b6d20cbe489f548270cadd7a2f9266d7d10c06e9c9440acc4fb002c0925c961d9ecca964fc05dcd10d9fda474daab10ab8d646e41caeabdb50f9858d9d07ce22803d8b7b01d8cb3c297e9e75cd8a73567108a39bb0a91fc8fb1638659c7a2929e47b8bea4ba1b2514920f219bf2a4eb0cf02dd120262ea2bd17ee6f980f20177c16e67c94ed4f5514bba257e96b4839f3032a75be7e0df31328d1cdf50a7c2841f52a3ec02a64803fc47bcbfbd0d13233376906a2f9f67df3acab924dd8663dd915b00e0c24f45b3d3b0b021612c84e51971019bd551c85dd30ed38a3c5f67d7f19006d1fff2e96e9924ef4dcfcff9acae8d0dcd9372eaafb02bdb7cfcfc93cdd508faf7774b66794af127e7fdfc2ec3be7636a9d6e69ed72727601341ce524c25c9bbc02886fc92af0866153defcb43e1ce193e33dbb9f7723b65e06d24b812864901a257b5c3b1029cce5c8437e433751f178acadca90b2be43f7af09939c85b5b97faea65206037c33411ce0bf86a5b270337dd9d5146b06447db54b4500c13d2f55a7a751425e4752c819cb58ab8eaae0063b2e1eae802517ae9ebc1e9abd233f18ec85903ee4f64948006792f6e163fc151cd6b73a74355f75153bb8916489586a7427f53dbbdc79605f9286fdd7da7371201bba93fdd7a6092f939c26c),
  (766,0x1ebc04c60cd68e061866a6c5de6fbab66a92a999e29298dc89da72fc913310b60c2e340f83ecee125e2b41a4b386f3817282310fee1b5c9b0d3b10ae8458a073547aff86c02ff093f079f5d2dc2b6bc6135985777045b897aad2577e109a59d140771939a856204a1be9076a69836fe0d48eea59b217623f91bac46a11db5b2280293d92c42eb1e0598e34734571c30361770ccdc348c73f6e3e621421284ef62f0dc4554a03a019039becef3649f5a65c0b30c07df5ed957d2af36409b7c8a6b511f08c290392f5dd624083449380eeaa5117468510da7315c7c2041f546528c4bec8a0df4977a2510da2964398d6caed48df91ad8b7952bd8f8a8b5449f1ad8c89acdf5ba22cf7566a7b127dc92e3282e4a172433090cdd44485a88f03a2293cf032bcf00927e55cfbafba5b8909e2b869910a66a27b0830e0cba50cb4570b9fe4179398b11026e2ac143ca83e9bfb90d6480870cfd0a027beda9ac02b04dfc89e017a3d7240e30d176a228fce383ce326e13b11bde3841056cc2768ec0701b92b8958af4b37004deb74721616e84ad424603bc1d3b28ae87c9c8887f0885ad6e64b4b030031f35a40442cd3c2b0414f424b4b0d3cd3d3d3a41c23b4d3b480ad7b072ecd470592e453665149b0b02d62f3dfa6a6383eeb5ebdcf4ad1023926cfa4f9c9ebc292dc8849f91796d2106298fe2827b2ae2943a4daa2b45f678c286c29bfad5e5fbd174f26b184683285bc9595a8679f8c8ede43d5bc037ebd4f38e0e5afa7b7842e4d8e328959d1cc7361cf1b5a1e0f1fe448140c7367bdf9175e570dbe91504fc64654d1e1990d116c6c40d6a4418e0bf458b4fd5e3e324d1d0feebfe5a96e83a7c240066570d4f65268742dc46fddb926e46b8691bf4ee45fb1ef18b5a9ef7a58ac0afedf46745c15b2b62c2a24cf6be499501f582ff7aa120d5f75169cf242affb1c4e65c8a7740015c580642fd5458f2e9255c29eebbbcd13ca6202c36d4),
  (779,0xcc45af70e9b37e60a0e291fc40540ed0e307439d804746671b3608f35c8724789a38b9253e788181c2f89372afaf53c89089616a07ecb1ade95fc64a749acdf3f22f900f5ce252e4202f48d883da846ecbf34514d89ec501ddf05d31261a6db2c43d19aad1c84098d49a824eaf1a7d472c47fb387cfe25a1ec6e1fa8687c80e05825b93dc313b30ec15afbc74b3fb0ec111c011ebf27cecba8a73cc84194a56c8f446fc09f831db0f84d9a7cf093dbbfec42206c82b733ebebc2163489eb865334d05388eec39c32b998b85ae3d10178df4031ee82961ad0d2d732b0d89692bbe7829dda0d2aa7447f16066ec8ca615ae9e9d4f2ec2341dbc2125b19c3acc8896c01eb615e400afbde3184648ede43ce668c75583715605ceadc3fcaee39f1b8e4b2898d91096272249d5ece8e1937defee6b51ef1827d7dba998deb00c9e4f1d9bc9a6de456e24949d0acf19a7c0fadcb2c4240a7832f01593b3d17ce2f1919728993a6c6beabcf46a97feb56c63dd5f75e7a9f550eaf9b667558804aeb24f6bb352b2034b41b3552e8acc47361ce1f053f0a6d7dd7c3acc5dc87d51117f33b321cc7e173afaad7f01a6b3dda9e65f710e319c47738eb0e70e81943ea5f75fcd8591331e888be809a6fdd450ff6240272aab76543599bd5a9e75e13e2e4c415ae98db90ef570c2391798e9d87b86406393d162cbf08bcd181066f5566ab5161797250b936a73b0ea23cb60557daf94eb1c405b86c218f732bc49f01c4e9d0a6669bd783e756493e1b8debb758790d1bd66c93de15217d953fc02b5ba22cf79fba72e3c66fd5bda757de32aa8f457268dd1017e50b3d6fc8af77bfe49ef7e5a1f8917e51b5a996863d247feeb644f91002de724837876a1ec8a00a3b4e537e4719eeb4b0d81836a5949320cb95d7790954d678445059256eb795329002c16c14542b14137000dc1f015af55a59b49212ce42e3b43c1ec18ac6ae809099e7835580026),
  (851,0x276c73ac304370bb83fcd5272b7f26b38a0104cb004335b854dc7a28f2c9c30749b1b600ff862f186624b1b50148a0e19919c1801fc33c0833250a48e41865a15798e74820d2941447751017e49c0b4f0c4cbca77e34d59b82ff23de3f238001e1897f94d36fd619823809aa4a41e5d419383a7a01892f8483d71818ea3454d6e87142ed68e7e67c0e2bd250b0eaa759514b2dfe0dced7875953cae2792615c53d6092f9256820f9bd8a9d24164a6a782eeac3b3170c9c01720bdae90b15003acc889cfe2f44f15b10250df4ba0243da82e6226b144c65c3716f48c614b8e32772da82beae274ab07701bc7138af22f07f9b25eabe36385503e7157404fad13acf4b7eeb91cda82d44ae1ccb01c3f60d2a5ccf200acf56da02561624c55830e71721cf71984151c57560af55ccb00087f8288152a8cf6c379441c830c188a1333427b20395aab00a0883d2c270c000a4a03451cde2d0b8cf45b5d8e211130b70e2706912e5f0e5c2f38a47044ef7bf17470453f2852d7e6005c98175e2d096a7a2e9e4de0d855cc6446fc802da141fc98126c3cc6fd55dd038898ecf428769035c8b927d82ad85b7d1109f74a2e48388b58e22648c34196a3685616598b61739a13de248936883eb4e8273ee4251a68def766ad61303b7846ab0cce443ff77bfd940bb1b0a43e6b246b1718c5e8f19bf45cb58af1f246063cf181b3f4732d0a02da303832f2755b00462225d82c1c59e9d20e11dc66ca121d8075def9566fa335940704d4944c9cca6d4b18b6ec66c4debd4f985d02cbfc85bccb074661998c49d7c40e4c6bade579aa007dda9e75e13e2e4c415ae1b921e301deaf1a7d7d16287fb3c7f0331f221f0891acd2740440e88a8eebb9d71fa0fc8c7d3f2f7564a5640ea0a6b37d2cd5245c9801b7e101460310a94df55e7ad605ffd1c87e8667e1073814a4acf6bb353c2087c94b792cba7adf99adcebc0a3bf330f87387a50a515f590bf9b2f67cec428d87c11adde6669b8039edbe727b70b9dd4405fccfafba8b8fd893ee484e49ed8c083ef3f69e5c3a0a6f65a58f42444fb0628b97210dfb5d1c85991b4b14c4724f5bd2c751213ca3dadbc6a5c9200eb7c15b8c),
  (825,0xf55d6b887386573e2e4e3205e25fe694dbc6bf06c3baef1880fea027914b92198dce093b48e926ce4d0acc6b5eeaf04d71a1e2ae3d2a35aa45252b132535626fad6a3769250031bca3911b168cb83285bcf810fd0a6b604845e0d9db37d4461b4501dc67a6520696164af09e6530edc33ec1a59aa35933f9c47d788f2014f8a76e782bf3649f1ee136c617fe9a55a0278ca56f162b3c2a8ecc39499384293846e4072c2e1056a8554603bda2a9ae2af845eee8c36311108f858286d9b9705618d64310f85483a5384451164ee425136b354973cd2974cdd42f6cfa3635672eb471204ed3ccc9cc95b889c9923953122f32c7e49e5dba6b961db9297bde66c7081d16741ce34dc32256251d0d0e1d1266c863b4dd8dd8fa390fec1786314c581e9376afe2aa9918b13d96c07268f0ae53060cd9c9afd9fd9e3d419a8856c2a46b2b900517f3eae688fe07513a6729bef7679b610048d758cfafb701d8eebc13eb1b60a55c84cd2e71bed0693936a06571c307b17731cc778c08f0633ab017b3965d14a19cf4408e80e2e929d8efee8ae386b6b221f7460c54097cd46189adc49d0030cd34b2618af4b32c0b9059159726730dd1c858744d39e8aa16a4a3053c1d65712b5fd1523f92081979911707e029378374474ae120ad8a6f03259009a276b1e490eefbc337619bb04fe165569844d6c39e09c8a137af725d583a396825f5f7bafb1ad523e23a2e5c17cc2ab6ee6e514d7de3e59c64e3074ff03965d51e788c788ee365f5fd4f5515a1f0e78c0d8f58175e909dab2b7f77f458b49bcae2a6437eabcc797de320394c6bcd39e1e1722eb03f9bebcdcc4f852d236c832f01593cc8c89de01082a250a5e8d402dd82c1c5d745d4f3acca3b79b2cd0231cbec001258926049b0f9db9f97d712fdc2083fc22f29ef813604753c08e6a43e07dd452b5473c274859c4f55679d4c8cfe6f9d6646abebcd42723a2b9f0dfa2e9e65f818f9beca99002dd11019d200ac9b174f6e1496f090080d73e33d783ec3d121038de5c52f5bf31cde13ae6767bdf9a63e127401ee976469b),
  (1032,0x2b9c4c14866b724c0f3c4f181b70654260d1a631f0a01eb37cb1fe6caeec54b3e26452ce28ad9cd788bc3c671dcec32cc918701dec7b1894e0e9320ba2cbe339d8f8229f022f1eca80f478896e893e0e6376b2078f863bc4044b12bc5ab2d4ea60af940dbc549bf4ac72c93e2d6870d019fcdf701a814814a6ae0ea7ba855fcc3e3a70ee89a15ddf1b4501dc652f55a2b082fefa235e2161f10a9832c71f67a216da3380fa9a9c6f1c1bc57df4f60ac9e6f7bb355b0981c21c4b313b2bd8a9ab47c4e016f291931f0f10f447903e16c94fe88fc35e9e56f137d951cbbf0955ba653661b37302bd891b4260a78c5fdd2265129553111b8d52f440a4a6feed727f8d6c79bfaab890b42c7251d1fe1c28d325c7fc550b277273fc2248a5837b461a12bc5a55532866ff1e2bd31e23f28ad0b43ebf6a9a9b14ba8c11d3df5896e389a9380c7c77e69fcf57f436d0dd5b4ab8dbe4f9315b3cf56747a48aa70ed08ba673496d430a237142bfdeb1d339d6e15bb63beb63d5455e83d44b33c27bea37758a54c69e93827ae12c52f72c93b249be878d8bc675e8ff8e4f45f34cb22fe4e95d3d579a63c912bfd5f132f32e3d8ca1fa9aad125c4cb88be02bfc26e15c88356b5de0062fdb56410fa64826d18d26bcbb703705e1f85ac1873ec10cfe1565b7df60ceb119934e39b4d98e7b5fe227d83036e8d470019d1e69b7b619ba94c3ba9a7f093ca7cc4c556e302fef4f7d8c1fa8becc9840c5ae4bfd02c55e56d40aa947153a48f2116dfe65628cf2bbe9de9e45f607d3b924ecebe9d7d16294ea2a47ed6258ac1ce8c5c2cbad4bff7f3401ce4a9101c4cbc09932a6d8e8fa296468dd1eef3eb7e69ba8e78c86fd174f32d4bfb7463ac6ec37eaacd5ae2c5f97252dd35d04814bfc22fafcfc49bd7bda7b492540dd9ac3c9954c6c66f79fbe8de125852ab167ab7b4eae80d2e53774945902b5f3f075e966a057fd2d9c3ed898dd0a50b6e88a5bef50de965d85e847f9be4a54f549a00e54989c6f6e88a94e5626d66a92e69b9854f7ba390bd233521e1953483ec13ec1648df4a8ba0ad64bfda3dbb8ad988307dd452a7a2c51ab95c15570a21d2b0a028c55300b1c40016c27aa8b4fd8e95fd54c5206961628ca910dc7e245fdc5719de2bf7bfe26fd783d3ac9328fdc7ce137baf31f5b2ad9cd61ed91fbeaddd64bed8e8e55d11ff2a897ab441cba2bfa72022f872e16f6d4f5ea6a37d41cd2edefa3214e809099ee77c803807220b22ccf6655ee2b42529f93024d872520e117e9bbdba9a9dc70bfb7848fd01ffbc160e2f24f75679d64925233d61d4ffbe0cb97c313992b71dd0004fb324e4),
  (831,0xca8ebbd1d1a46aeaa2e1bd465459f5d18b9fb1340c3a8dd523a25761ee1a2dc15963858da819121a1588a7430219815fc3b148262e7af1023d958d6662c87d70e1547db5c35f775f6c61f253a8a82d9bc22d2f55dc2b724512bc40f7c4b4bb663214376809d93137f45d3cbc05c51788a48a1728c854ffead623a72cac835651b9445ac700a3c55ee50612ef7347d3cee8dae39ab388b4256a47b3dcb3510b266c2984eb4bc5ec6376ce94c2603bca2f7a46e390fba4d3360b8f4235a125080d64ee042c281cdd546d2095d1e136422aa44fd70ef2dee5897d169b6391e39ca46c753064615c5847d820250d96c375d06f5720ba1a2a4241d33abde15864bac77f632b8f19b3e38c9552fe34fb120639158c342b13003832a7d76adf03ef7133161a26f9d61c2c2cc81f2fdbe492519fe617cac2f7a626626378470acc87864bccd14cd6358c2faa8b30f87bc7f0b4538f69d5b90407459767395328309f3cda42b5120574819271cf48bea8e769dd817ed3cbc405fc859c5149641fe1e65416c0d3d4831d3854adb1aba8f433dd45e9591064e6322ae6727aafbe8d244175cd3c25c15e8603db4f6d83f87ae903cd34beee6fadf9e96831b893c6fdefcac3f482655106ec7dd7383486a43ea3d56963bc21253c02d600e5506a84efa43cc440cc72509fafb932a1e48870ab1c8b52caf4d0aeb06442daf5e066300a720927a636c1debce762182002a6fa646f2f9a4a60df52e5fd51980220cb2cc4b38f850e8ff75f6d4bc5aae6e51e404add1234d0fb08e42d88d6d5a04e7a452005fb8dd643405d500d1401f07cbdb85a5d873c7c93dd6b984484b416865a980db18cc732c0b93144e6ad583a3c8d21ad4cb0b5e114d195bcda55bfc3c85939972297849b82a21b0e4a403d6167fb706151401a0cb555c82c92b74bc8a03b8ccf624afaf53505a025870fec1aa228f597856891f43d8714afbab354fe13e2e4a23ff016e8d0a0032fdb68af23956209b832f1be8437e453e080e0aab9ba418821f252d58dd2bffdce907edd494af09d5a10f5c0655710070a07d559a9e1043e4c41a815a9ebc1d39b093af881cf26),
  (784,0x1ef3649ab04807fb90b6e2aa7c94bc36e83d8753d949a1c1704390779fc8a87b722bc7f71e9dc8bf05dcc56a582278e8448492b16413861d0ad5f21b497f59f77f4b3ac0b9058778baa822cc5888e1df79506c383510fd20e16586cf19642d9d1cd5833a251d8c1ec68163522b302d8d18e0b25c8bcf71e3113b1dd0eda87c8e4d217d0ca58b800712870a459305fa2ef6866b4e48f14e3872d006875c3588e87a186c4e50f9ab7e860598a7832aceb4d87acc4b7db12c5758fea2e1b578a88d981f195489862b71f550dde653238c1b11e33fa1cf87b87f5797430a257c5636334e430b864d0a8ef37dd5554c251c2382517ba61492012357c358175d8ef324da29972aac28678c664a8ebe523686ba45480732175341d43052455931af2b1a1f820caa4450f4205c0940985ce13bb0a0cbe83003d8adedd645061e70de4b8cecb0b4fea0c8b7f8585452680ef011e52d3bba1bd8e4d464142ab7efa321cca235b16d586b38a92ec972494453b0d78a6d7c0d23056b45ea019e4a74514cc98eaa5f6803116393d2beea2d3361517b626ca7978328592c289485fb6d14b4256a470cac800cc978596e10f60374524231c585fb74a7aa8b1e5a8bd7f20e57573c2cc7427b6120d516caacae4012cac6a819599a25203324863defec6b78dc4afaaa39778480d5e7079c9a6f75f23b8817fdac304f6096e8900da407f699ae6faafb4fac05e4b98d68f74cd1f0a807fb11beab89d7f042577735a33e77c44b0fc480c0dc4d9fc015861af89275f67a55c5fe59eaacf3aa262fb790cc091a292aec49d73105bbf29f65431acf7bd250be0354b91221b1615126289775151c929185b5b02a66a3d31a1a585ec51bf5e1655a8c3ea1ca41fd2addc317d013f4d48c71c40016c22d474ec2c06925d007cdeab8527baf3328bc03f1148002a17db8597eeebfa22a24743d1123965ebf53bc65ae4a3257e5b3d783d3bafe0ba03edd4d43d1423df60ceb1bb2cf75679fb14056cd64fcdf4b31337aaf2d3b0909a88ec26),
  (852,0xd613a21db59b9cdf4a71c12e026c3e93f5f730386cc56e844e47f472aa221ad29da9787dd51c85a73051c1927bad08e6a85c42300581eb0f4163a31d03022a9c70dc73de20e06465cf208b3ab241a7c4391cefc283054e0a5626e2527394d25c705c356c35c34a32c12dc28bddd05d38161963130ef439815b70f2b39f5af18b54548cd07e7589032ce8c4d3fd836e91d3a593666f76f743796612dbeed619e9dc8fbb0d7112510be79ebeebc29b7dbbdc21a5fd11264980653f26eb16d93ed9855390cc1d3a3fbeaae29e24f9164b5f54cacf2b2f5035bdc4b73ef111622e6e0dd280824ad5192b02fe134a5c3337a4676644a53d17ed3ba8f75e042bcb3f80bf84cff63a745184fca924b9d367bcfda7378de206c4bef2b63862362bfb66ec70e36c37472ef0c02759f5d54baae18d2c7dc9cae728e783cdb9ef200aaa2787f0689153dc41fc9393aa11a9a67b2a09bbac624669c01cdf950f4bfb75eec0b02ea17ac564ee1296d0b5d97f5f2a2eca8cd97447087e240c8d0372ed186782d23684accb73abcd9034b74543e18039f920e917f858a6a372064a7a4c736480380d49f5574336a24004fb1d2b7d285e1fa828af26d0c51b79910831cbd08f83993ad4ad37ec5443e19030062526080ede50898910b703a653d915ee8b409c93dc1e78009f596f75f92d02cb7ba07911b88f8468592ac5163bcd9279bd6e4e4af081c1e43dc3174957770c7c1e02beab4b07c2807acc9cd97865659650c37207ccab664f501007e8de4a633c001fad2a731968eebc8b53dd692bba2406742de6580da3a3a97893aa04acf2e401f4ea79d79acc273add215b4771b07400641fab9d2bbe64dee97d5ab7c2e99682b54548c38235ab7338a4f75145788d00a875d0d6fc5e10069eb7a58f010bec65ab27cecf458a2eb0811eb063a1453cdc851904a8f2de6c8de49ebc1c3db88fd6485394867b27d892727b70b1c7a222f953e7d7d7b91ff880c2eab908f6b3dd798f6e24c6e22c89442be07d4f886d0c3cfbc95da255d43eb1bf66248f228087e52e4ef37ddf0abeb367dab8c3cf6b65dde82bcfb32b562f0dba0a4),
  (955,0x2be1a2a8e5bbecba3ea2c869b651907f92392c85a924278e910bde5897d8a59571217d32f0cf9c2ac8dac9201f0bf3732e3da3276135815ea4790848f935367f26dfad5801dea18b02e44ad08415add11459f30d49c47d4d2c0aac1258182fe5c1194d81ff81294db31355986923aa0e101552d1d3bc4b076f08e5e6dadb71b878643f92d19572c9685fc96d76ea5f171f0e99187ac65fce38fb5e508c2453c47ce58a66342daebc61ee62958d165443058d8646f0385f3157a45b213ff7ec0c0f6a859a7e7fed5a4d71d84994d25f729b93b3a7e3dae6c3f9adb86843a8e7f578d6a1d079d784d9771b4f8e276cebdefcd3fabc606edec4ec39e30371270b1b46f18672fa67ecaca7b78de36a7bb7249b5efe7739dd86b86b51b18a4bcebeacc5ed38f47baf03764627b120e9c506761c1f9e98b909ae2e6c62c1607ddf2b8b6fa0b9604c2dc888a2e48738b582538c7a6c333f863ed2f47d9263071c3fb09b78bec6f31291707d97d932d1428f93c98077cded7f737c8a823523780cf7802febe763a97893948fcba91481eae4aadf202b9c0bf636b0489a448cbea85982f463122b44bfbede186c29dc70c85de64e8a71ad592c9a1bf874791ab1942afba83830a8c77d92eaba57607542f58a933ebee620c6a0c2fa8226889bf922b605a5afaa6f6492a2278ea31f84a1649f25508d4d3d73c91a3810c7b1b84c197153a8b6389727fb65e4a4e74aec4c1f40cc474b47c1501be744e4f6e8fb16461dbe8d3a4f0fe0d122a7bb8c5043f281c63f98cba29393b4b1d5d7621e571ca44c648a2840b251f7d8c68ab26098e5eab4b358680cfe618bc2b3d977866a26d980f4fe62226c0f93a8500956841a7b7731d580bd236585a39cf689d8282929c9279b2d055d44654c25b246d095996e710dc10c76182039d6d943bac393e400b508867e2203812cff30d9344f75a4a16893aa001d9c1e2dd11e98a66f308e05222956462783f5208afa79d72476cbd34ab4fcc17865659eeb842a04add6852198801737d32e77134ad1201b0265152b0484ea24ab852529c41bd549c95849d72807f9a59665b0c2159fd893a75bd6096c067a2e9e6ece2ef3646abedc9510f78fe174f7514a79121b969c615f02cf4ef74378c42be8b14ab78406fae06fdb852faf48e88b5f73e64dee961f9f24000afaf53ceb090260e452f0bc6e906a5759400cdaa),
  (1064,0x1eb3671960970fe96709eace07f10d81d92bd3a9dc2be90a16a52d826fceccfb8f72c3a591056b74441aad5925b3930e77e74ba37ed7f64fe04a52546e8a370567741ec38193fff5c472a50c825b79c19cf4b1474603d59c2fd3279752a8120596e857c60ee8b2859734ec8c98221f5c93c3fcb9861edf2cd0fd14a1de10626a5a54e703571ce8a358afa991bae01ac01031d2bb9fb8c3ee0dd1cd0a07c55b47a0e578b91fd8b1de035f13f230cd2a0c4b9832439f619f3834a8966d8b7933ea7d2217236381f779408a2f55b6bee60dbc3787f2487a2f8ea32076ba1e50f449f845c4d891956a580e36a8da1474ec3de358a37acc2c6e40f2badac7127c8ad6317db85a7f775f1e700407751003251a1b18e988ff634cc645ee2f6c6e0629b797f02e5a8cc1a49e228890e69b07f7c7915a3f0757d16d560aa324392da01a98608d01a8d78fdeee5a6a67a9bd579e63e1428e1a60518ad93a138888b4b19d9ffbd0be55ee1491062fb08d22e0fd730bc375b5de05b83a91b46c46dc9cf7e851814e022bebc4011b56cc601842c4775108312348140418b61e8ed58a95a45c38acc0b4dd449f07dc67945815cb1567ebfca75c678d3e603dbca2196ce0076a25bd0ea800ada875639eb4a0cde1c968310e41c52c5508d4d3d5cd49129081cd46fdb918c5c06cf364db0b378c1f6ffa92a25b5f75ec099d2c4a3e0e872d8ca5edd4d5f08bc2d5b927ba9392ac9445e5eee972316988ead1688ec65e005d94de8b0f38473c604d61bb8a97e5e125ba42c3bb189dd13a2e7f5ca64803e9dce2ac3ac3b3f87a00f496082c95851864abf40fa5561df9d331df5c19a209ef93ecbec9ab0eb97584dbc5f637989047bc037f537eeded3ab049d3f902ddb8ed0cbe4bc9393d043da7ec7392b0037ef7e59eb00552d1d4b0b9524cd57f4610f5422beb688d8649eec21297d7dcc1a2454f710852727cc9bdd2c3f390344d14f0c12907d8b92c740c3f900b676e95d81d50bd62f4ae99e03ab87fd1cc371537b311ed02394eaad469643ce3e1ef191e56bc4daebc750be284f2d1ef0931d4966a8173fc3161646bf78c6fc4a345335f98c65e787f025665b9d0cffba00945ebcf072d40c31665b10019ead42814d1103a0fe3137007053bd551c85a01b70795cdb74cbe37642572d140389359eaac946f09c8ec37eeb4b1e628a070fd92c5d5b4aed64b5f54f59b2069ebc1e9e28255005f19390ed050b1043f092d593e767af724db09394c8150279bdda9aade578758753d6ecb46c35c309bdef495dd14239f64b1659b257d569647e365fdb287a02900017878cf75646d649025acef7fbe738dfd4),
  (898,0x1f4f8c6da503fd234d3695be09b99213ab3b23e5a67ac8d766b9be8f9248b02e44ade6358289b744591f62ba089f05f9382387b86be06cb1ac6ebd92eec0573003ff2476b1d4ba21da2fe1a23a57a76afbdd91b5825cb75cbca77a3d5ce13ae29f3884595f0f589236ff621fdf14b0de782af31558e53834d1031f5cb0716fa541c789ec2321199ca41b29e0e3fac0b92021e82f16fb71d322bb38b23d966ad9173dfa3d3864e72b5f8504d9bed96dd12181600d13c246df44b5e41d86ed9187c9fede420ad96d2161674e007b84330ef0c5cc987f37d50bedca0710d81bf58f966c94dc0bc8ea13a19fce2f67ca8dce06bbe1fb8639e73f40c3a2e8929070593bff345003355bf5547216a475d6bc64fab6d825bd758a4a36cf31a6d9a06b638b9b6afa2d92e38245b28d510ba7b77be65881d4f77d12e1758f239cb16cc312dc633681bdd8980ea218b58823f63346804dfaf0b9c7b14224c17c06f5bb34cc162de8aeaa1dbb9704549bc6f1c28a2cfafbc62b24ac6a9f703362812ecdf418b90ece8b6360f68d5d2383849d723e4c41582a0567fa1b7fbf5d346393773f8936aa1dab86b9ff3076b74933c98f763c931d0f1b2fed96ca32691184fae65ea1ada3bd6b729faa1ede875520b64ce99a91d639d51403b66f9d665f47204d12b12fc166c011c331f8a17f359ce8b436fac92739a59135a56f9f5820ab303ecb52c16a7b2fba658719ed7f7321d89bd6f4b25817845f8a4e705497b4521107d78c075f9556f68161195980c47d664bd6191d0edc92254286612323720ab191bebdb6bfd966fa0bd66a92e9af2627a748031a865f683227b3745a8e7e934712c22de6d2c9cab82dbe8dc80d3d79ed1de001995dc9328574c75c496c793d8301312b3d162d3fb3c6c8a40e62ab616032e0fc6cd5339f3f50bdd4f75062d9eb37c9c159982083e8ba4aba00e383251b27c8039ae393db85a76c3de34f9d88e8eb5a2400aa9d3ebe34df4ef756bc27c5c94b7992102fdd5ad00cd065966aa994085a29e758748ede2df0b0000f88a012e50b02c9e617cc6f6b803ee659bc80faf7104b637f26f6ee43ab017d797927af0729d2a80ab84c39639c9ef7472ef0a018f67d6e84ca69bf551493805e31bf4deea2946d127dca7364f5d94),
  (1012,0x71e2795c181c5c2577f236f87b3877d434f9634e1ad1a1894709b32966f37baf5afd089f67df172246488d1263e13dd846eb6f852c497d40313606d80f93a943b134638a9ae492e868d442a7c0b6f92d91c528ca739ba497bb0039452b7034f070a1a57424e0d5472ee8a8bcb918c83ccb46a65bc57571767877fd434405e37180d7054bc6e2e06e89d56d892bcf2606f4ee711bb84fc6263cb90a6c4c03c4cc48c0756441b782abfc88731083a7e0b820d5e47c7c3051911f2b0e73651c496d5e466b0d9c74480cf170e1460127c43a0d8c3c86b9e5898c70658686ac33c30fdf219ec64b365b0b06b0ccaf5e065792df90a55d60bdb08d0745712f34075e89a927750732283a91cf698baf985e2b3265618ba1110ab4f46c107e436270e96264b615b1d13dd650c350b03d835b2703ca006b3cc92c59a77a3ac77cae8a3a188a7bcc1b9df09a1f8908717149284d825639a547903b4b13f3f5f47a2650a6cd20e70d73fef77b133bee14f522d01dde571053accdc57d74468accc8316fac9b80dc4f8429d3f683d4636782a49d8060914714ef1ca55df7c49639d60e0d6b7723314b56245fa2c52ff578f8c28313787c0cd059625a217964c6ffa3cb84958cec334e5e322c8dcb160e931beb8d0ef1ace48162f65f7ef628b9a3ae939cb66a9be8d7312634ffa3ab849d6a1d7653ab04827f84c5bcbce914cd2b6882d97b9f437e49960c563bf336b00541d01ed723ae9759fa45483340ee39cfe7f8b5ac712bc43b150750dd171c34507d827d2c2fdc963a39eb623242b0e58945b8ea0822b610a12d5edd3b9b927d952889fba0c88ce90eefc98288980f43a6d9065f814bb9bfeb2811067abfa34b43b2fa6425ebe0004d35390d982ead88c9d531baf8605eba0ad16a9e0fed6907b7062ed65358ae12b449507d4403f5db2d91002d5808d669844940a892d961a6ad4737224360be14e8eb11ce5962929590ffca5e4c5601a8d37ebd4d53e48e33a0e0fc6b2b230cc37d2bb3dbb9c55d78c0d9b2237aa2522d2dba632e5939570593d7bdd5f0c7c0306435bc237a832af6413dda9e4de578758752b18a9d8500cb92975c5c9b53d17eea1e8d918706502639004b355d6727aab730e5fb7803a0035037eea4e53d8c2e0bf759e6054180b53452f75a592c925394a8ed96ab9a00e3fa15249d7102fc8afaf722ab24953a418a162e7e5b4803e0684613c45fe79be8e4f6e14ab7122fece7d7d783b3d649009f37942f5cb5cd673cde9def9791023b744a6f7b9249d890212ad942ca03ff70004ec),
  (1184,0x37a25d7de3746260db09ed3306af21e8de4306d62fae6e6f9903ac2962384bef81554bb1d4b8f09d02bee590165a3e37cdb3b4e1a761ae2fa8655e180bd2b85232cf0c0a3e224a48f81f1651ccf8635f00bfb3b724cbbc347b865d3e26661e2559f1d50094e4db061bd8e5e02e416197ba012d9aaea59958bbdf23f8042ee7162b4e2c45c9b2ccebc5ccc828a92b42e008a3c0ab340a522c9db164e8d6502c41f653cbd8f7cb639b351cfedfac5bbbb21758a7345e7c33d1b0f78059684e36550cfc5418741c1f9eb79c5b90a2b1c2520e3064fbe50e6c224b94e39be808c4b6bfa4c72baca8a2ee8909765496d9a452eab80412f3125859761df400c383023bb19819a6a19cf2a0f974ad89c1706b3315a338fe229a077d7a0c0fb75252b0e78c5e78792b7341b0cb5d02d2ec71ea0196dd1137c639095e78ef4e20a0b8f022583ae90d4e4f7be130009d61b354010c0b4ed8408d3eb8e4f5e0f1f5a24034039f529a3562565a970a9057c7ffae35a69933262ab01e59d97942e87b719fe923d96caa0e19944d984e10ce3dd259946d2fd589a7e4e545788bce69736fca7e67b45ce66d7ec271e893aa89dc84e46c9da7cb98863d7bac0e1993fc9cc542d6818e1c793d92f59aa4b2760152ced7e538b386369d8450c57bc89537cede575b287a1fe00325f4a6fc02c5250b24b1bb76ae4db7753825be9ea2ad497a123ad099359be4b8df6c2a76782b1d713b6bef9f07dfb6d7d60d67af7b2aea484f66fd547f97658a01ee8fd8d99aee37d93f2bf4aad84f76e66b73afb3b0dfdf46a39e3e33def4b1ef2fcbc2f4f9aac86e6ca5bce476c49f68a591f8955fdb2a40a5bf61996a9224f16ecdaafcd709bdd46a000e7d3e4f72ae68a5cc27659b0a2994ce727aafb1b5917f299148cb626748a29d397de18d2c181a3a2e9dc44bffbb9b3838975987f8c0cba7af0a9ed2484c9d27df06330f3020834f47f10afc24bbe92295d3ca6f4c90ba793166560d5d537b2fbf772109e06254795ab17872e6dcfe56bcb1f49a796b66259ed7f64dd86e84de091fc16967d849139837e28355ab24b724c69ff475709297d46262d58dd3301ed448a3e97d2aa8962cd3bd1d6e0d317613d752ac7314abeabf495128d08f958739b28eba5a89ce5bc3d5702b9fa1fc4e531b7c9f200e49eddcf3cabff2927240009710cadfa497fa1d18e7550700acb8a3956ba160e6391f1fb68f9d5c1963a398c624737e92b48369fbb6e419e001d73a7003b50d4fa7723ff4118fca487a272ab7d5c6e9ef7e79ba89546d2db71845c3cb38b2a1a866802de46c9475f097f59ea4546c6c2a3f70a4774191fd9bd933a6a140252708b6bdb8566ee205f81bf7514bfdbe0f3dbceeb6037adf90eaec97e3c7a8d1dd46bfe4b120a1148088c15ff17c97b7182bf20d857eb6528640b71203f86b9ff7bb5899df2253d4f55e79eb2492a4502ed188f05a4004e126410ec4cd0ef55b742c08b0035d02a4d87e7e3c8df542d4bba6),
  (1101,0x175192b017a26d932598a7a2a072b78ed229415809b8974101b4e8cbfa4c0d7514d5a421fd51257d0d3ad38f72cb4a02f8ef2d239605eb74e2bb0d15ef7249975d7aad504abdefc157a86a7d7174b24b5601981236f32c90335c3056a888bc3eac7d1bc61c1a433a49dbfdf3e2e98f592a6b1594b453aef86fc8df239e34ec1b9e2d605f8334960ad0247750b14a994343f11229ac85529708aa3e0ab9416b5a5ac50d6e84a7cfa8b5829e249d708de47a5765f81a43d11b0f63924d5826e8e1f195345f314730d8f10b020caf785625989ca9dbae97f6d9c74c645ac2c477344b183242c19b028dae8ee94a1994d15868af7f62ef57b77be75892f6fa321c9b260933491683227b6f3550b2b98a7689061af6237681ee35e42f3e39baa344be8376c62d602f2732e8c450d3a8cc0e1543b894b00afdc27961426154fb91b19bd579a6ea205f8b92163f63f4c1231248c14500cbc4408fd8cb79cb0de4d8b3e89ae13743bcba1ed887e240ae0e244c634df45fba854e09d3b7e1f250b907a7d6bce0656e1fffc0d1dc6a2b33648f1ff0f6406e2d9996ac3020fb2924bda38415adc5d8763e4d807e883fea6fddb9175b03facbfce657e7722ba6504e2b6ff5ccda25c01d7feb8d64317c11d60028d5b6ac2392a5c1368620f2e250a1418cc358ba554113c76bf973b47972ae601764f1089cafd939bfd5c9d30de1f6bd5acb235152d0db9b1f67bad2c36d6800b76ca907b2a2056222a4ad8705f7481c9457f826e69b097b483996395c27cd94b7e751319b3aff66a39fd2f65962dffb0b6bffb1eab4b2d84cc1f7993f35c3587599139af400a59d16310aba6133bff400221ae1645b8871b45d53b6b1f1670dc6f5473f9b00b13c157e0cb97dcc91da7566690f6e889be0762d06e65e8a5ebd4f269da3c65efa53067a9390b71ecca7eba45453b6285504bcaa3849c0f5aa1e1437e4502c4378d5d62dddc7842ec3b63ea05d60a25d143fac7102eba83a5989f7f45533737cfd57da71f0e78c26f75f631bef1b1a037ebc1c3da8909a89c3562515d1d7c095496130b4c652453548a6962e96a2af0b58735871886639198be007f542c2a6ece91996c5804adea8461ca1b7680386fdefcac3f880b65f52382e13737b76521c9457595c8114e2dac6a363d625b35f643d3081a56645c699041bad79fd81dc00599eb577fbce461a31ecf05655cffd3309ff27bde92bbe1229e765bea47feaed2efd283f272a7d737773531c9eaa2877b08f29e4edacfda6992f24cc0f75a9ebc2f4ec21425fe52f82eafe4ef900271929bd7bdf3f22a506d9930e0cb57dec16cad87245a25fbc0c6949b7e53d10a9da1e64ba8c78cf6ea79d613039e0fd6f25195f75653ab449f073236f7c2d949ffd93f06274b9f6a5624014fd8dd4ff36ab83294e6f74f37a2c529de1001981b),
  (847,0xdc1892f6ae68fc7cfe2d371b22b78a36ddd12e576c57dc002f6b02ebd4a25eb08d91bac1b3a8b676e7584cba6c18ae1abfa724feddf54ee991117d9a663e486698813b8917f4065d31ee0a364903d017c7f9b1fcaab63f9e8363d5fd57a3ffaece48d50433e2baaa97156b3b3817c2b24ecdbabb9cf29140dff5ba52124e1363eaa0ab1ad51019ec2a4926f0885421cb6ff7cfaa7332655a587d8566cf3302f23a88435f211d27a621aeaacee038be5630ec627f6851285a1b43815ecf191e57dd666c04986eb50fd33623ba54443e1123222391e111f9c6c48d8268cce172ec10a7832e49d694db7846a6f35f42be7e68b4dbaa1853dd89cd129d9a2fec4a9c5658ab8a5e6d2893fd9d7fc8e16c6e1b4317c4653d3bdd4ef446832d5f71e980560e9e524d0e36fa1915226e288d9200a70f038c45f5a11ec9d998969126ef074fef18a0aae50c79820779dba8c63dad560e18e209afd02fd9d781bdb087e651552d29c25f7a142e3120529256daa6533ac1f65a58ae08e59054b973b0075991bf6ba390b85889f67dcf380ce106f47adc9265a22065152cad886c0ad7d8941c527bdef22f9001c9069885d6a2fe4e00a9aeb6a3101f5c20d6d9e6866b2a26af75787c63613eba8ab18ea514a49ba024ace606817db8bec434065cb2c0d8e3a1318379b7476d0dbd06d9eb37c905b2939cef6e8df5e1d8175e471724c6a1c2360c1979fadd0eeb3906d195b0b018fcac807190fac5d1698666e0a3e63ecc9ea63916aea8184e41a3ff7f5b7464069eaa2d3579d7915f5e521084477aeb95a3fa9751cdb0981cf632dd11d730531ceb417b78d47ab330d3a351c8496fb57f8df45d355b0981f7d285c95d9644312fd66896247ccc431a8a56b88f253776e59f59bf11ec475b24eb454ef080dd6a03ad2f559d68a55901e79490e03ba9a87c3c06883f248a1a3e7ac9a1f41bf5ee69ab40413244da28003e07dbb90ef00bc0d644c20e6d1093adce113cde9d4f3f301bba5326a00966abe9bdefc95ac39e3d737b70a1de017827cecf5e17a9e8900e94ee7298e727bb734ede13ae6be9dcc7761ee1874df5f45fbe5e449d02c2d45c98a3c8d6f2e95a2001b),
  (1066,0x139824c18ef4772609c98c04eb94622c0809908a2ca372024a3719502437768292e1518cade21056cd113839d0d410f3c61ca64f0d9688e4b451bd2962e58462b53a7d9906517e989b9029809c641acfcbce26c8df7ba858e12a2f93435f0b26c778f2ac4cd0e7c3407510af8a819d789626656a1dfe7a17d23f99382cbf6c3ee6dd458cec661b7e105b49319c7c63f589ecf1872d571c39c358392bcd7d119865d5e71eebec36e6b39ac157690bec189cee3c16961056a892e38fa39f1c52cd61a030f4371c440ec34811740b1e18143e58e82c7c2418f727391ebcd56451104e39d0c368c7d81838eb1845a5e601be62f76e4bdbc3211bf5b9391d186cc1debe00281af95442016f82cb8149561ce1820af60517580bde649468472eece1315f7d9be8325d350961bfbe99700ec5250b4203e5216707809e688316b8909681a2ece33d8cb56675d096e0abb12740ecbadbbadd3294df552721e8f75f455fcc5af1d3b0cb3059e243aa1c244419c30b9125a9ef7a59b805f6e8437edd73708914612712cc494196436f9f8b9fb6314774d974f752497b12541f0f78e6439de3960697d6fcd341b140aa1cfaeb2238c3fe3b39229a0a558aff1fbdba0b572d462dd3590078627e7eabbe89965e8bcd35b221f4f11b538f2d34e9fb225dc74a87f97253e989cc57387ffbcc4eb8e708a6b59263924ab7ead8f9ea9be6727b2d2c7a087b81d2e7435194a8727b5e967c05e12b82ac59451cb286971aeffe432274898089ba390bd9b0ce95a2d754019734d968737bdc926585ced52eb0db8945ea9a7421549c8f50d3aa46b31312b2b5c291b2c353f94089751d09dac9a28019a86a740a2fc82fe6a2052859ebdc93c4c2542fb54af85893d17c8baf2b8ae2ecaa80ef29185352ac088384d8e69cf020e597618a0443da3f754425154317d579a63e142360ba85b1137af4fa1791132cadda67619003a1f737491556991ff6cc83ee6418b32bfae6eed154f320f26e0fc95c4ffa095e9c1ed4ebf999e8ba6a56141efb190a3401c077c0589163d990b68b18ba3c23a0c7cdf655544e556fa22a0400b796d1f670c5b0facc317e5ec68ff30c41fc80160a6b054dc5b7445da2c80033dd452b5c47929bbb6ad428fd7b74ae6b331b85ac32063e4a24ed52f4ecf6ea79fa88e1758cf2ec21d6640c77744942240e43f10fe6fa54be0ca82e41e3062277849e0cb572482d93328b9053a383eddef9d6b5197263cd920d9db9d61297f8a9a5405fe2a36947827af53caa1e0f9e72c8e3205d31564a9ac7b2968fecc8917bfdf3fee59d0e4c3abcd2c5f437b5f3f379e7252686251053b2ad5e8bf756b8486c011065c8be408ca2cb3559f5),
  (992,0x128a7e35c1c0bf3f327599e6b95d50baf9cee994c3d66b118e0a561123b409c20317bd1751f71cd5cbcc91da756651362b7d126f40a4271d735aa06d9fbdd1cbbf09517230b912e3318c57091dba6c2f254718e1681d4903b26c05b3bbd0644b7d724c9b0fbafa0618654fb030d7d5ef47043020f84ebcdf05bc5b96cfec12f51156260863c19102d4d60b38e05b54d44bd8b58580fd9d92450221ed236c086351933fcc9c1636de1f736d114284c4487cfae87fb3056dd3287acbe86060d685ab158839ad8efa33c1835927d3153ca1ff6e89030971da1c1ba4a474b929882b7c0f5a132e384163d2ef9db128bc67909ecf1f0daa23bc3828d60fb6456da2a56e51b2eb65a896812d10a70c77ec324b8145b61cf1df22f69f5e78aa14f60f58878f588a03fff38ee7160884f6f294327da285384e3e1a032eb7b032b12c08b3e304e701271ff30cc39b365b5d751cda2b71f393d834b354907964454c7af05fdfa42c7697e50af4740d6ef6e8c84bb37854effd0d93b61a57c0964a560dccf9d99150d86388934750ccbfdb383504d2a714db8811950e723ed861b25aec7d5c29379ed949ba06e2dd080d3dbbdf2ed97fe8a204c67638d14f71a1f432db5ba31d664decd1f024f7132b04a50a8120db8b0628566c7bea58256f9516ff95af943f38e49ef7f630fe610b2e431a9ffa693368fc7cfeeb632f76293455b3914e00aa9bc50818c9ed23c813f43070e0e9724c84e01982db14ff980f3896aa7c4db9f82216fe69750a3f62d9b5899df234c16c08302a589f9fdd37ff747e3f36131ba74dd124dfa296558448cbc3f2d4f75472168928ac3b61fe69659960366e89bc2006cf52cbcfa1bc892967618d0c6fb753cdc42f15bcd953518a5990590721aeee82ce36b12cd927982d14dd444102a37260661c43c498dc4592a507cdf701593e79bd6e156391e35ca6ff116bcf18329bf55e7a761720c5852b6ff7cfabc664cb9530f5d2a61f1c30898ac3933f6cf62c8742c6de844a740e0c857cfcd148df542d4bbb12a794193436f9fbd5fa3cfaf7baa483af3f5acdf461a5c84f55f74e5f0bf220f3fce2e93d6485a7e591c80cdeebcb3770a2a86bd7e03337b2fb4e6f10a3bdfc5f7157682adbe5f3ff66f787264bdb5f76e43ab4a5e53b9bd3b91ffa88f819ea0cab8b97250da26f7b9396a8f918b0979280746a2d73aa802e62beaa493ae6affa0a96f80083cc85aa161524cde586200652e590025ad200037eea2b53f1117a21cea7af071759240e75d83137537e803828b),
  (1072,0x3d57da71f0d9193bdf88a9e9744292c72399b723761fa65da22d058e62bda13f75edd1475ff856f70f2151496ec0a1d5f75f4609daf89b864faf217030d2ea17ef7f74cd873c634ca68cff775f8d757d479f16f1156c8cbddbfc3031870e70f9ad5afa190bddd31ae1d557b01f55038653831252ba38286d11f5ec02ab6d9e5e3b2fd81bb0c0a2775d1e9ef67b5e96558f1c05657d6e876384aa88c59162a20c1e1ecf82280e6f75f742c1cde29f0a8297468a0443da24a5edc2ccafbaf0e49a36277454006adc3f6335e51170df4452ce36f652bc24ff931172ff2704dd612ae71ef9761b03b78d05cde4c122e8d2dd1bb3d174f3710bfa4add1167d856a3f65e0fc6571447feed109d665494c89316b4e5c9db62365e5f2cb83f241cedae9cafd6f5b9a5f22c344e07c9b557454250a55864666c491b18ea40a9cf4656fad3eba510b5d97eeb195990f44a5c95e5d3dd68d18c90b4bc8de74ec2000d1bfc9f5faa8fd84a5e3f0b416ed933f3f27f1d0e4cbd5f5fb61616cc2e58982cc5dcca02517f0f2e46548b7f282337550c375b98de9993ded60021a2e400c56cb2440358490d9a38a59ad3a0a26efbac2f91f8482927e7e7e02fa2655ba2ec066263e209bc4bff120fff16e6e7e7fdfc68a3bea8a578e7669d7adfd946e202fe5737ef7646749a2ff1e11204f3554b8dd0fd14d5c87fe73690297551117ac339ede5e3dda4d9eae89a8a1188e1627d0cfd3e5e2e6628efa5372c1acf55e4ab6930ffa110f071ffb6a3c458dbeb0ba7bdf9995907fcab53dba9e55a5cbfc6b79f4726b58c85b2436af4ad158dbfc6edf4059ce0ac9f393d959272c0b93590bf7d07b1bcd574b7b67bb721e5824b37d40b488d0202df13bcde9dce7f81296dd5c435c75c2c57172e0cb694316b7042b2944f04d8dfa980b109946c9533428e9dd3d8549247f248430738fc004b86228c95161524cdee6a242077420738ed25ba1eab74365b04cf67d94adcc02c29fe65aa57a0c896faa742c3e1d2017eea789d20d83d9d2dcc68c4635a18ebe7032537ada031dd91b2a8e7544a850f759be94c13eb260ce95cd6acc875882d97b0e4328ab5e242439b1ac0e0fdeebcd37c193ab9a831865e56b64a7ebd494ac32407dca40f1a4e42dc7b2abb5e239e04090241c19720653d009ecd9aa4b9a697af7ba9eb0309b59beba7d990baff95d5a12554a7115b213ad680e73dd5723d4196a29293bd24014fbad2cb51a0394e6fa620d4aeb280066f57af0b37d893ae740d657033dee4e56f10828ea49f0558000dfaaa390ba23b4310f6d0070dda04e49eea28bac2403817cdad4),
  (1108,0xf753212c1c5c4e5d9be82c16e3aef90ba4c5e42ee5c8462a8f866a8c01861c73d22676258f09aef8d25e6ea660ce599638e1e7ebd702d7ae165eb14c4d39b4c55538efe3451df5452bb65c9a4b9f27b77b2ae32fe7d956b8eb970cd3703836577d2b916058091d87c4752c4cece60a0729891dae566510491362749110f4ef2401e84cfcfc9fd743932f57a6aafef61e4ed072cedaf87efc22578eca098272771d4266bab75d163aa1f9eef95e95a59d4382f7c73674b7f1a235d14957fc336714fe75eab11457c3f7a0c5f26e72236453d9c13fadb44d396b675061c28170df4097cd8076a1c2b5bebaa2fca46483946623b5525afdb9f72e92e2d492e04a0ad2e56f3120d44e6ac81687382b2a9563af83a76ae13502551d0c74a934d5c2dac12e6bc0652ed9013269658b6e1db881efc4448e3289a2ec4ea712f3a825378374c9d462509995348d88de281f3a6f971e0db92405ad08da6fd0644b7d1b87312b42322dede72b89a98eb0dccc3b75c5b57d0ceb454ec07062e0fc08b3881236323ba237925629bea872462c35a23710626b12b9611290f91e2ec58a487de1dd0d4db5deeb495de8135437d310946ef0096dd2bb25ac38f19bb05ac8588d87d40399b192e092f6123864a3049c8929ced40a614d4619bbcd21119ed22251459ef7f6abe782f91204f355882dd77afd7300d7312f45f9b70f231c204748ac2ca19b4495963e66942b01988ad8de863c518e79467194dfbd549255b97fdd846f4b08510a224d2a8aa92a88f6b1aa4f8c434f592c6d8a6d3b7b6b1dcc96c454bef7f476609cb510615bb7edca2d817023071845790027d75e12b249406a9e64d7c9eec36798a744bf5ed90db064b5c2067e24744ca9fa2ec1612ccebaf03834f46230c8df675fc637a1a351717876994836e0bda8a616b9abf3b2d87bd69f8634e14eafddc8d1fea45bc73f3f2315a42c757e0e3f84bb372143c43c2e6d3b6f8cd470b1d4b02fe9c90889adc488eb8b2f9d80fba8a1e59240753efb5b4b241fa8a7d38c72ba76f61160d89cb421da17529792dcf20fb159af6b9397c0906f8cc0e24efaa960e7b05488b1e61bf22bc006fdefcb5ac3976167aab233bc3a16b0d560e6726bb89a4993705495beb5aea0bdb76212296846c37b5c01c14ebb44d6a0201598345007c1f2f55163fdde3ae9fa9bc8a66801eb6ab8cd15edc2e7761ef1e2293fd09f5a2151c8f633653d569665e918a76450221ee7b328798031e062ea268a02cd6b67b753ceb085460fdf2d4f5e0e1d5811f5eddb0df5ef652a893e74801dbc7c94c5be8703eabec657de321b2e9eebec69f0900812ec0dda3f3f3fa271564a91dd3897adaff20d3defec61fc200332a978b8a4),
  (1358,0x452f11b60ffb87e52dbc410be31f88bff90e45d0fa4cbfe8ab830df5b24ab853c1d95f248513007d94924e0f03770d3ca5059702fcc93c5de949585ba33295cadcdfc71958a80faa11bd08dc0ae8c3a73f9a098d141d033d0a0df71cc80b0c4b28a72cc8d64fb157ca60cb034b8f808b8672f33c2793e3dd3b78640acddf058349f18c702e2af3c75d86f6d03e742a89f0a4fa9e8b649bd0065c90bad05c0ccf6649f5e347b43de27520e8b9052a62712959f7c139dbec431b46148244e0dae51235cd67bdde98e13e7589cd37edd4fb7888cb9296fc9ec5203ea951fc8f20be3e0194d55b8c9e4500ed82712bc2284227ba0bc15beb792a7d7d799273d0800273b7d0918c9905b8649ea8474b78accb733ebeebecb8b6f8fae7eb15c607de89855847bc7fa69c16a897cfdac6fda78c2dd11ef67e8bc2de14c2d3f627c9c278526f4903efa1aafe28283e67226f66671d72723e61555ac2a4f809992479985f9fa53ec1bdadd074c83f1bf79b389a4d96c2abf3fed7c5cf4827ecc048593e54dfb2e36561d93625508facee1b815afa4d0178f1cb585b73eee52826a4bd8a3b98a34912f0e4b5c0507f3737a773efe004b8ca26c4a0ad2eab741ec38062640b439c1da316806a22fe440b87e5d1c18ea0afd3f58377d68f662cdc29bffafc9722d3057d09183212561524cfb345d54c82c4b7f5ac675a90eb83389389fe6b0f3a5eb3abb6b1c91531dcae4757098c732eb440c18d6c96ff0c494b6812faee05524cde5a6128c96af20c315890432592e1d173b61bb4246195472950694c23f150952a827b0ff7374dedc8271c92164b4a4ab2b7c8c5696bd6b1d5276832d7ece651141b8fb5932b330c53b4dde03fddc309aed882c45dd846831616055c47761505557e329d20d83da5d963ad646107dc0d2c131d3b0e90752d2d2c1b14792e055b727dd13ff4439b135ceee362677c494f51b9866ea3b4bf2642981ba68da4d8a966f904ffc0ec54ddd0038e68d0cdd10e4a66fe6c3d33095d4b3d86eb136d6026c15bf5c82c53c82e33f24f7a43bb56cfc5b296b24a26d67377241beb330ec31bea8769777a2c529d86083593e40458ee3a4ab6f3f274ad29629fd1a1c9101bd7d7fabcd37515f2f4b2a5318d92d12f3702dcbae9f811d132a7e998f1a505bc72e7e05048eabb6e469a0aaeb6be1e8914af122c800d58ab3f8634e14eafaf0b2ebc5bac33378d7c49c1903492acad553d671c1f6d81663775e6845553f5bf3d1d83156c521407ea0e746dcea3a3bf2b0faa0e5392b4b1c4720465152b64b904385bbd4fe4feb6d7d49a2d9d4d13a3a1ec4deaa4e4ef0813c892d601d67ca1396d128bc93d7838af21194b7b78039353c46c3f80f8f65f0c3de87bf95e9fa5b09ca82e9eea2caec240e125752c995f0f2f395d386a7438e5a993953787692363161dcb815ddc304b1c67baa397784950540216183c8a5d9472e40ad4cf7cff9a321c746623d19b44682337550c375bd879b67f072e4228219b670aeb78d07db5b0a9d47947477f1a28efaa295dc5d9a4b9fd706d6ba0ee8fe8afff74c7f3576d536514185592a0aea2df5b729be7eab4b36d94047259fc4af9f9f93f8e87261d5caa638fe0f665513d1f9f9fb394949a189469f4afb9239ff8a2a1f25ff442e4d96a82a039bf5ef754f846847ec19115f80b7955be0471001df42faf6ef7ceb4486cae13747c98f555cd002d4),
  (842,0x2c31d3a4955fd9cec22b895d24cbf34d4f9f502b15b4c87ff015a7b0ea73b0ce87247b37b542c934540301e7d1ec6403da7e76e2f594af8d55d2895b24ba620af3b0ec2f2d0d1bd2ece5704af89f99505db79c93de7ee3cb062b85bde7561cf2dbe9c1249c172c91bf5bf22bda561f4e1ad61772134384f0707ec7614d8bc6a4508bb832adbba30c6790e7ec246c12a50d12ccbe092246825202805d3a461c24e5a6d3612e82c22150c89da6b7c96fa12a9b89659b33b6e9be06e197b164306303707f9de9048d866071a473a23b3cbaf3a1d2ce3afa01e88ae16b0811dc6c7dac1ac1c4a97184918665e91200e843b611cdf353895c528d7e12ea59d65d0ce6a15881286fa41daa2837060d48e5bd4d915311fc88438d8ae4460c98280293dbac42801c7be4d639a2b8e1c5d172cce0e080cfdb911885481f26b4e7942cf62a132d40740320719079b56aee562e1c61c1179c0fa64ab6212353ea7b7035a8c288fbd8f639d05c84041a29301dde1094e11c5100eb816b8f840a326a251c97dc5d8fba851ec0f516b4a3f2257625b2bb5237e48b635d1221b599df3a2d7152017d8840adadb5f61e649bc492a48a015b9db579aa6fa649c8443377125cccc754caa7aee6fbc4cafb8a544ed62f3eebecab4925d4fe2beba5f5d7a2c54eea2246dcdfd1c9edd4fb794bf0fabd5ba8a0fc4812cd1dd15f032362945d8540f6fb6f345bca4c6501de017e3d2d40ab14e7b0be853450740cf42e6314cd449507021a6ee170318c29530caab64617877d177b5ba6accded7a5106b137ade148e07589d52c603bc1d6fa29743e4e66238fe202d6b73af190c10c728c00a1669e156213d09209869e69e9e9d20e11da69da4231b62c1cbb351c16270536a4236160428bcf7e9b18e0fbad6ba09cb4508fa9b3e8ed19bebc2d1b91093f22f2da414c531fc504f655c5872033d32bee827ecf18719eea2ec6f012d5fd17493378208bc2de6b8137edccfbf8c8dd612f17234afaf53ec7818475550f65c4dc0005c94cdeabcd3361cf1ad4f5e0f1fe448b252d08cf7bf22ebcae1b7d3d545a7e87fe18b15310019915),
  (701,0xf5e671161ebfa07a12d0eb0e94ffe0c30310ccbf1e2f206b3d18e87d261fe09f583433d6cecd84ee874ed1b6692c5294c4f62846ddf4c4903343d8195897fe67a1b0c8bff99f5f0a21e4a97f4e29b050ac7aecbfa795bb24b99c2fdc5f3e05127f8cbffe06614b14bb492ece9145fa2b26938c083ef3f69e582d4b3b093c1d5b1f87bccc4715e148e0cb94b4857d6f4a5f024342c0c4cedcbe5ebaabc8b5ee1d366ecc139c623f880a81da00e1d0e7ea45d52d0ea2154f25d068a6e222ec53e55f5e51b01d62ea5498e8b5fbadc55e49b97645e0950a7cc022f8c8ede37b78a77b51a80f6a11bb2fcd1400b4ff553eb838a1b12608d871c7a3a804b5d6e5319a0ceaf1a7d492c47fb387cfe21b0f637f889a4fb181628dc8ee19c919ec535f78e966b5306863b70f4c07993e766d45336e06c546191e41918266b1cc7fc213528e68ba9f6f690b9dd16496adac19bd7ad98261447c96e5aa317065efa3b4f9f5d0292ea20473e20ae16beb12ff5099a2f655b892e98190a65146b3d9694760e97edd3db10ec7b560eb0384d245df5bc7a6ecf4ea7dbbc1211725214f3c65564645bcb7a17a803927a2f0d10465c9ae5279e0bc3716d85454f6a97eae4015d597418b034f4203a499accc80b0d2cc77f635b0e70c1598ba5180178f90136454cd917db1dde0105261926ac40fbcd537d35ccde8e8d8500c95d4bf5790fad45f4db600fadf7434734ea06875617b0bce32400c37dd99276f04102b1bb56974f5bf34e5d70c8c958430f8738651aafb7721de01790d34dfaf07e8bd01c461a612339f393dda9266f08b379b95a9e9dcd2f570d9f19ef7e439b0e70e8c9bd57db3d622fae9f5c727ba8a1dd448b2529c2f697e04df56a7debc27c5c855ab6beedc87d6127c152529b),
  (894,0xb8c7b7610a0c67490d538843d5a670eb71b316acb028e3deb3a8f1ec0c319ce8b0e3b0ee1e1c871c62a603117714376c2900078be22fc3f529aa891d4f117f5d12537398a6b88104d7f6ac5d767585aa31371d0ba9e2e4143ae059dd87a8c4840e57c8e29aa0b14b025f5ce0a1b8e379950b6e81cf11b16463c546f8962e7327a3eb0f61f8de98a9a42a452c586de399d837443f844b9a921832313c376bd84871f2439e5f60a963bc646831c7af60415c6299a30868b1bc0d4814970e194058a1161aff70337a4c68c48cdbb3e7d5085f7cd5ecd9260185fb8be77ba7a88ff00be9e361c65c7d072f7ef5d3e7843117fb3c7f472419887c20461b4715071abd8a995d3c1e51ee0e3644795c9eb9b2d8688a1e8b6d8f88d7359ed7a51d9c0eec96d8a6c72ed49db13c008a0e57454cafbdf9a7ac684464e03138a353cc4bd39a3e0fc7802c12d8b90ec5041cf3a98f60703fa801d6152db40e8679ec8a00a3b4eaa68a062a6d018c790800dabf9218feba1278ab2e49cfdbf9eec02a161ec4b73450754652df499b5edc3f7084beacba0b806a415be21bb2540b6fa35cce4c8ec4cd1456a24bae952e4ade6e7e2127fc24450c74943291150c0a32b62cb09e09085bbe5e0af18528c30016a6e0e43e0e0acb70de41d4b75ab7b76fd822378ed66b96a79148e28bb03fdbb46c42607be0ad3d9904debc1d3abbea183ba72a531eedb2ff8f65ff245fa205b08b63175bce00acd578d83a66c70f8c1b463df9c0ad58ae72520bec4b97c3890bce2919117d9efcdb322378423aa0fa8ccc0baf1484b53d1734c7091560e9e616268417a0fe5e0ecc26b419468fb0589f756f169584e2436b31213e4c00d1243f63e122230ed58b30cc5ba744d79002b6f203c985df079bdd450ef22459259226d27cfafd16c937880e59aa7588cc6eaa07ddef7f48c3c2ed3e10063812e535398a758e1f24526297791c5c62c21e78c9c90cd04cd848014dd143dba3d56c012cdd2d3c805321fbf400ce7336c85f22407650761d3a405032de6a93bb505dc14bc393abfde807d7a9c458100b24efa3fcd77af324f544895b0cb9ee7b092e427d4f76a7debc27c5c94a23d9d1bf5bf21f5cebc19bd16287761ef19b2e9edc2d7d645fdc9031c9eebcf43d127c1ca82851b343a21c0019664),
  (942,0x3dee0fbc32692a7a92913b4a6382a39c2a0bbc39ede10f51907f75d8a86c1297d57884eefb1c152a527f826e0555f0b344dead1313bc920f663226861c644b1ebef1eb282620a28f1b5ad13188fe9b0f5cf21b78a1e2d6702612b33e59b7d94daa2b60a358dc1096860aff4e08379bcdd03374805321d160e229fc1c45ce5d6366297811436fa3386b60e70ec0b03a2614052fa102e9bb66e383e4a4c48be9231ecba5bc034b50622a6e8b10f35a2ddb8486641627c1c15ba1429ec035272510a5d716542beb621f4461f32f249b35e8e8b417581c0fea0bb8297d8d3c38a37e60256eddb8390fbab898b8f02d80a915f5a91e3574c0c2b5724c9b86e3cc0e9b1b22e589c5dd770a463d9d5bce71439377602a08c1d36f3f417853ccd1530c33d32901402c93e16b2c61db38dd16ac6b26bf388e3d18526c38f6abbc47ebfc20709f62c5ecec0e9b744add362a6c34133709146e07e1989c4a5babdc0682e421786a164180ef68af6e6448e048ede65d3442422137195d4c79b32337b753ef5a547b0bc745bc3b82c2a25b88be4ce0e16a39976d451618c98b9202b74e58e80594b7793b33b7f2309ba45b07ca4d9f8560bea3d035bc225d1be839c69ba4456c2251a468d431dc79ad20e137d1f6a41a6f06c171f38ef09d9b349bb465627f3e7f8a8da455714bb0bb910070438e20f29c97e866ea20464ee1fd7684adcbf2b298928bbc19a7d11c88306379f0a6f45b3ed5997e5c8d031e6845edc44bfe676473188b0f0a5eeb6fdcaf79ae342d135a8f7105a3bb919580185849f50b427b7112fe89e318e599b2488e054531c01a7bdfd956a3de327c90bac62ac0bfad42db1ccde24489580df657b5e94a587554fb2d9787167ade148e0e93d1de92e2287744f754752de18b85c47f28103c97fe161e41f90190a42f7f4b220a6f703e401c920f21cbec4e42d1cb204a0bfac2712013a84c7125b6af372a93e020f5fc446c2a500b2c555d03a03972520f24a8da07433dede00183be1589eebefa5689164a606759715f30e5bdc3e47a609efe0825d8ae5afa84aa69bd44d9f55f99d6a7af33ede848c0e3ac24b9219a39ff3630b3d64d3bee4480ed8b5415afbc7cb38cf7514e9fc072ca2e3ce914e919271720deaa2b43e1cf181bf5e0e2ebd213b5656feefe8b1686f2b8a990dfaaf34e5f78c808ba7baf34e7c3de3e1faf869bebd4939689000e49db0bc33d99e6),
  (934,0x8f095f82eaae5e6c4a2d3e212b62712e0a5e109aea884c2e24155dd83bae4627d9768ccb042f6ad583f172866ec15bc58628016ec3450721f74c50a8f76c2408867c6706a5a9d420214d2901a37897890df8a357a97dd9ff2c534e9062c45e78c4383cf180514ce20a8fabb0168b58488ef354df446606434f2d12254a004bfa89a7030321b76e49a80e3debc1045e16f31bc594661c28465c949ba530f5a52f88911d51b27b5c98701e3e3bf425be0516ef701deec45c223f37dba1fb37cdf558523885ec83f029561e0f8d95c7ddb708b3aec005f093bc3c44b123c17afdc8a8ea91e7556f6013e3ee95a9b1c81d34961e46905153550157e8954ede701a814b5f931c14ee82e018a9130d08fa845e14f0b004c34a113ef4ee8f65ca859c439c07d70a06037bff57ef32f82e822c70c8b1c191dba24a50aa05c53578b1a15f74edf21870c5ec78e1896546a74276f1d29bd3c86ec3961486ee15ee1933e5c23723dc3966b66c38c4ea620ba7ddee97b442934451cde490b2e6a62fe8acd13fe1a788dfb52d2002a45cd08a358afb8e89279202a5ba1e88ff04e4bcc539ec47d62614a1af9c0f5fc6698ed7fadbea3d93196abfc85ca12c62ef14115df51c1c8321f257def8361aa3267ca853b2238a86968c24c7cec8d58a86b9c35cebc88c8ac234541445418958a41565939075c15127e76bc7ca19aedaa54623a88c6c6595cccb9096ac69cd1b58eabad0ab69bd4926d0dde39033a4fdccb1f2d7943f7122e692f3c7cdb9bd579a63e1e03479b05303e713b648e75bd8002a7c87a06368b797345e1b89ab0707b51010f4508ebd79aeee61542099bc52ec652c7b4097214ce8f5ea7d83d13bce54b4999784e9640fa5eedf89a6fba8acd1ec2b304d3e56c2898895b8bdd64fa73ca841565d1753ec7a302fb740ead5a695bccc78c324fec61483e77ebae2e41f4c95755ba6ba7a77346fcae2ea393d162e5f191c35100295c62e1651f0a11d7380166b920101fa8348e67d4c893eebcd335a84dc5b7d8e98e69fd1c3a2be8ba499b0981c20f36f1356a7b7324de417d79aa758dd9de052eea3dc58edb246fd7bc8c480b23df9f477cc07de7ec3cb873888bfb53d5bde7568d81e40debe1c485b413dd20719ed7a5278297870b4bc24c362a5e96f97afc93d6f4a3f624ab9d89fbe835440380ca50739f2adae9ab109e882c467ae17a801d662c),
  (888,0x3def4a3b074aa4ab20b13e0e0bb92c2e4c5114896d61d1a8f48a9d10b1527f4662217097c8ee6bfee4077c358b4793e0664e652f0c4a4ec851d3bc404421621e41d500b0321182b5b6235304dc548becf1d29c87d0f8400fe7b5ee195dd7e472722622d6141cb774c1a0a4f10f8480fbcdcdbc4d55918f7f6d84737e34821270dd9ce3969de470e6aa8ebe40300721830eea51427af0918e2526eca4575456895de5785ac0dcb9c2c6cc0c35d5701bd837de19f0bfe8e1ac8b9eb47b87cf4cebb86321f1c336efdb856beaf1f19eebcd1d85082737d3e9dc8065253a2568a7a15cf929dbce5b480adab10de8ba7da758f8b9294a1079285ca32653ffab605f71cb0d941bdc928914f3f469642de2c54bf13442d314a2c2fdb68a7212b717d1ef84319bc4912b8ffc5f18f20c61b2980ef291acf64a443ee9348582e3d08e526d31c20707d5452c42a06cea36d470e8f09b4110f5b3103a8a346ed791403b01ebc7dca7448ab1d8c191857162963f98c7c183ae837ab973a3a568b11cc099378434479a5f63dccae3c66c52e31eea2f6fa253ecd8455d453e1204b6007ce0adf5ab7c20c4d58e1169ec24b9361616741617edf249284ff30be5617bd30a2237847c5990f0c9799a2b1d1ac617d545187c3de3f85d17ac6756e4241ccb673f39533d584f9e6a211184dc807f6f5cd6f78c63ec1041f4597d88e1b0dd14526c2047703c93dd7dcc6d0891b0c666f6b96d037ba8a301061c8b572319eabec3cb017a40c72095816d448b22dc92b7873e79bd6fcf4ec220859297728b3defcac3d1128f6021d9e08c9cb16193b82e5750d0c5297c157e2f62a5cb200ea6bba0b806d6664deea4cc62c41a72629fafb958632782ec00b6fa620ded002dede8226a56917c492e982896b96a2249e900e1debd4e22e815250065ab5b56db94e41d7055645a924485c7037f5183e6a87b326f9640f8698f5ef69e5b3087045c75a1a1bcd89182e426337aac293746812f855e61ae2b62003be81f5e0f496c07d50727685000174fb70ba18bf972420d40ad4f5e17177125c152d55194d393dba9266a3c2febab5679bcc1fa4520965ee49bd79926f624f83ee4df5b250a0e8196f35590b2712e0a5e126e0e43e0e4a41a80b3fdb),
  (878,0x7bdd7cbedd21b89b3acfa348d3fd6c7c9eeb656fc758ba18314d7dd97fcbc36e843591fb8928e61d04b688d9f435bc47ebca6fade94b5660bfcbc33ec6042c515e62ff8c08337b753ed5f75505575aad61d67f3b278b9080fe188399a3af7b6c364de5633ad3db9b74441580155b88fae03ff0ee6cb2738e47dde603fe3ab47892776093d88eac587bd949b2690acc6d6ed357200d3d4f883de46fa47fc9be93d9ecc490583b84fe8bbae3eb1bf4bb3cdc643c01ed9a7b3be8293d1f66a5605e12819f740e24ec70559b7d9a76252493abd1df504f9e4ff0b6e4578ae88ee45779dc5d2db737486f294652fb7d39837032b828fe62f5248a0d8bdd30a5200d862a511f0f906dc27b2c088ac2d9321bb89ed05c0cf5cfb520bd7879c02df37b1772b9c394874b029627c1e47070e06b27cc221c1627052f0edede08b15633420b07ec9ef09325868b02f6b1cf14ac9e9606373c53ce1f35e7810a2fb1b1b0b34d1374d70c34ea85164ccb388008ad8680e599dcb7f20e805bdbf33261d30c05e95d8f050e7a2a467532d82914c256296042e42b3bbbea7aae5d84405e50c1ad0c4bf57e8e4f7511b18ea515551251337def4a52c3aa9d65b2f0abf8afa61cb0bf6c9c939142286a2383a340fda0a601fae37ca5075d71174ef1413328b22b92e4ea1547514282806aba2a09da9e8b5c2476636262c9e4c11aa25d307d3b374686f0911896950ac0c142ac3e895de4384d02258156366061ac6286a38c87407d61ee1fdb0fcc67609cb46011b6915b92f43ac0e0aacf6e15afabc7c21a2a3b0d782737c0d02284440ae7c94dfc232612e4997d800cc97e91181699b0a0c12a99a216e4580305ab3881f3a3cee96a23ab5230a69da00c45a4d6610f6226a16a25ad2095d1ec67aa8b4e5a91ecbf9072bab9e165fa33db091200e6bac2d5c8000862899595a25a04cc96567bdfdcd6f1b895f558526f0891e707e355f75e2338817d5d15f5e0f46e8900da407fd41f81f55f79f580bc97318d1ee39a2e11407fb11beab87d7f9a8a2e9e0f26b088587d145bf920549eb3c86fbaf2d3b891645a0a124caf6e67dea898bcb90598137ebd4e22f1225ca416efdfce0f29e6),
  (813,0x94a2d72474dba375bdc906a3c54270d3710c8255eec37fc2d3987ad5a1ef0ab620183604ca2ac91778449570a4a5388349433761ef1f0526609245a8b8504c1fdcc41f3e542731dc5de6abe1614be14a21ef1fc2f56c5429a1d38c2be0536c1ed1391cdb22a5bcd1b08915bab82faf88d990b637ed464af9519c734970f8af5743d3e6a83dba42ce3804b52445f09b90fe0baed74ec4c3d93f27bad9691ffac269c76fd2b134c57202181cdc7157bac29372060a360b6e5834d986c9b8b5c4ad34ca7ab3dd71d1806b501c1947b19b7cb20736c8bc922ced770ae3ad42b90a5f7af3adc43dc4b403bab7809c1ac0ad2baf1f35d6292e215232e4da906a3596323147918660197749f582b661bc82f80b8e7b1ae6373869aa0dca12f1bc3ae9eedeca3797612dbe17088ee47dd86b877cc0be798f4405fcafb3db81181abfc4e5a55f7f8ff0e9eeb7ba061998fc1e3c472a5fa536a79eb1660cdaaff0bc946e5151de35b9f711c589589427f9e87bfea801928a5b890126aa48fe50e49eebcb39e0423cca24fe424f45fb4ff097f2734ac72cdd248bf93e336d1d7d4903216a589921f6553de7ed3cb0e297dd158719ed7f6cfe00dc62148e02e4061fa15abdba50dfbdee112d088ef618c9e49cdf87e2b6fcd2da50a090d516b1de3a42ed7c98a6b84756228d3c3bce46b9d3532cb388b4c131f0c81a3cb85ec7a316e95d698f5ed06be953a47bd0ff4f9c9dcc223e1d03141749493b13749cb1a5107a2dc43e23685065286398dfc1670d2fa2f5d3ebebd4fbb512001370f587b327588cc28afb8a3f9b96fa146c418f6f381f7f30472c81dd4fb1f0c81bdf1c01c0560e6cd91a6d9116ce07cca7b22bcc2975c727d83cf0007f5e3ecbee98165bec18a1edc61447e164ab43de2dd12fa9eb7249efc2220ad3ece95f45d388b023b79ccecf55a521f0a01879e0bb6f1d62ec8491b9036745eae8002de6208c0cdebc28bae7800661e53db8515eeebc8b53dd6946ba24062e16f35b34dfaf071b5e244a812f3cb904e4f4ea7debc84fd9952eb12066),
  (990,0x59a0569b0cec26f61dd4f3170f6c43351317826cd6e5d3dd6148e54b1715ef19b8329bef30dde398a4beebc567cdc6e504e138ed6db2b44d58b3f735e0822a3e3133b8b95026d8c6d86faaf942282fb658414f9f5f5ee49572e81489ed8c70028b71493b795e1d66537add96a5c70d2fc60f3788c0dbe83ed6718b368e11d722f8e3e457f0b0089e265cd0caa8a5acdc78bc90697c34f02dc5a91ccf995f020d92fbb8959432cafe893bacafff7a51b805eeb19cbd10d50c55cc89b6ec6e4989605d71852a64f09ee2e7b37e6b729a6862caed03065774181f16e83fcd0de540f3737bb722abc04c82ac90d3faccf91e14e613269fb03eec3a0694a6d9f5a88c3491d507080aa7363a96e2fbb2ea3f4ef27cc3bba915031ab0f3200ce9b4b5b7e413b38f54b5c789756ed4998a998f8bb118fc28fc7e15ffbdf9587a23e5e4a11a30211f646bfc6e88c276468e5e48c1cf232fdb591a00ec0b2fc468c85b7474422d477d5402116539f9ff31499df10dc5cca69d9a66d296be7f08cb6b4f29b6791b92774fe9af8dfe875b6bf70c8cae8a13b2aab97726f90fdc5bd8b13543ebdabd8489a5e8ba30bbaf30615669cb02ff9e1d17b4faf12053de78fbdeec946a3dd7b145dee92f4a2989124a6d7a21669ede88fc8fe48adce7fb2b29ed8638b3c6dee86a39e359798e71371eebc1564613ba25ff37b589879222f1c6342c34314938cefbac6f749d51cb936c4159f90e921b5f549dbcd0fc0505dd780c5631bac2f9c0ac6558a4897c2f32fb13df21df034f47d9aa581785be87f63798bf27d9ecbec9961c00fdee1635f6bfb9be0ba5625f6f9025574d4b1d4b0bbe8eb35c74980455817ec6d619554c8268faa134336abfc2a43742222fefb543021bc1d37aab0c835112398dfc1f0baf46fe6180306051942b57bf9ec772edad523a4e58d2de666ed284c1dd62cf0d1b54ec4d91670d2c3d592322d78551d335eff5997f88b7e69c07482be137af524c1d1dcc70d9aad52970cdffbd11cdd1f0541cebe4c7cc7b57849e6cf18749a23d93f27bb8c3c433287a8af32fac28d3c2d9c8d738ad88012cccf924000d8f2272102c9125c9ec9bf0b9b25eab4a4f39148328f6337b6b809845637ebc1e9baa45fc2f83450033ab60fb7731ed87387f0337baf39d5a243650503ae6727b735834ade559358b395a6994cae48e425f390de07e7b19daefcd00718209d12038954df466893eeb4a35e1225400f9be9ce9f4ef74cd6f06f8cf45d38f7e102782b5cced5be174),
  (1124,0x7a2e9c45e17f83cdab634814300ccb262b6942ff365d26d1d6b9b4043b52ce49e928a18107d3bd93d4962fedd11056e4902fd93d725ff6f17d84d28e76102f8f7ad2257f82b349da451f1ad73e5f1f232d82c9eb0ffb33d5d39cf8b9d551e20fac197aa4812cec70d8c1386643ffdc4b7c7231bf758523bdc27644b3c7a98ea18dc195dd0dcf5cdf7bc2937a603fedd0d065473ebeaa2d0e50ffe39e69adec50db2456b4f1839b19a595053e727acd9a65825c3fa45c27ca6f79924160ee13fa47f29bd32e16a52d026fcecd8b8e65e10f732b561f86de345b3930e77e748737c57f757c05e12b945806c327cc4836c193f802fc72a50c825b79c18d36161fb80e1f0177cf542ba9549f625ba15f183ba2ca165558bc9cf83eb92469f2e7d86bd70d37852877d4046896442beddcf3a28d66a5623a9dc218018e2b8c42c1ba39da8aaad8e05b0c1bb12d5c53300281562fa9f18c56242fc71bfce0d2a24460d9f05d862e50b607dde502baaaab6dfde1fc90c8c5f1d4792f9d377155dc9cc6f768ac3a86b9a00b7922c428e9d87bc6b146f59858dc81e575b58ed6a91d272c69e85f6e7863baf6ab00407751003251a1b1bdd6198c48ab705ee2f6c6d5a2b785514f92562c6d5249f8017121cd363b3f4b7d667e36afa2d66c15073f9b24b680695ac11a035186d1fe7325a65937aaf3cc7c2851921c8019a5b7292745906baf2cfab949b7c85e3068a52c2336933b782f5bac576d77808e0ea44c1b119ccc1be5902ac3c90115c7801f2de1b3421dc47e207d091b660a862db9c20a851e9060d8169fc893e0f81db3022c2c65fdf297e11bbabf504a291214a6e44ae309339935314efae04ba40b6e8b4bd3b926de711d01c8938417d73b6d62cc6ae337e8b172761ce183d22165d7dd7a4b53880f6a3c4689d9c3f01205b6575ad5895569481fd6a0926fc6b9086840e6a5223abc57d077765d755727844f75e6956891ca29b70e49b0258db7cb0074c977e81f575613fcc384fbe5037be9ec6f9244e7e00ed7e6a7c7e405f77148018c55901d59540056d4ef473d6406b0d9071122b17524dd8408dd62537ba9248b9b42c5c19ec15a9ecbeeac031f85e5abcca8355ae823de01bfa9bf76f69ede014152cfd01d2e4c5c32f92c9d89db391ae76d4f40ec5b5d7cdef7e598f86b8606ded1d4b225f2d548dcd5fcaa3db291cf6dd9eeac8c6f4a35989eec2324f731bc19b55fe1524bac5987b27e4f710853fc1dd2230d1400e8b97ba061e8d0bf2674ec4f82ce1a5876fa8101d5802d899b979fa37ebdcc7b48137dc445bf1ac22338fc48bfa07e49de26d7defdef60e84f2c40c6859d59c67af0b9fe2480e8bba7d3bd3faab34cd44297a58b7e692b4d329941f1140039d337af07c65e240a4b54849b9aa4520019e2e4),
  (901,0x7bb53ee5f78f80f335a304dd4508d627c5d71785fee3d93d765f8f61390d29456add7a30abc2282fd20e60344c09b8d49c8dd9a376ad69dbc3920c01b5deea0a3e09879909ad07accee41f21738ec3854925e12ff4efa2e45b52a09f347226d625122d728812b413ae242f1e68c9d8e57145661fe09b2e9c5443f884b12ef8a2df8134d9930c4bfb744a6f7b9346f8b8bf582bce81f0ddc46e39a55907fa7cfafba8a4aa491a75387c898b962fc6f581f272b82fa8950657964c38371f714ab6473ecbf276471070d3bcb212e0fd7c99a247ec057141ff995a2ea5f91865ce946fae6f1063bac385a3bbb53deec8c3e1720e983bf70c25fecfb0139d70d8a3df528d98b254eea857d5694a5852f7596ede474e0d34e562ba8a2df520883ea8f0bd6e63902dc970b38fbe807a2302d6c5faa4bca470edd848a9abd2ff95c70013a9e9d238381726fb5e1cf2eeeb5dee968aba7d61f45aa262f2e4a4dad469a2fbc0ead46765c929611e4a0e2ab62771c61e989e84093a94d8fb05666ef6e4a38c2fe0acee8707c5ea25ca154dd0cddc60bfa5489958a14683eebcf3364f824856618f50a00ee42f396775d869227eab0a4dd810b6fb73acb927e6f889343a1d8a9a2892f8c8ebc73931d035bc8f1cdb77b14fb7888eee88a0442e3dfb3448dbf382b24afaf0147904bf87f90ab01025ff7192a54c118f63e13039ec9f35df0ba7af0b9e1916724a95029eb7669d93018b7a2b00a1f359458cbaf184c156338f87b873cd84deeb0a47450671b0e0caee86cb48b1ed914e4bd258384b2ddc83e4cdd43917b20f36acd1d38c7dddb2c7b5140a61975dc0c5c8119454fafd3bdfb78414b3545c8434d8d515b0f783e63e2215159eb217b7a7981046180ede4d01b0729a49ac1258f47d968de2789bd97de26c78e6f6bfb99d8468337eb7a52361004365b2a3f1e483676e556980ef40bee1ba99568013d454c5c2c71e8a12fcb2161524ce9e7c9002df0b0a88662070a852a3cd7f9795cf7785372480073dfa00191965f60b656c3ccd51edd4f063f8423d2c9cab82c7b32b79f4a6faf538f7c408d9bf8510aea0de2489739dbd13d5c9720f9aa22727a2c5a6ea3dd7eb37edd49356e5f825e17746f34d34dfaf7b27ae24e13d486922e6b78eb32ee69ac),
  (1158,0x114c074b5f0b304978535fab83435c03d752abd318dab93c3ca528a8d7e545491045cf35ee369fbb6e40bf000eba5a9610fe6bf6893878aca359ae752957919f35860ce68b8f6703c8662eaa26c2e36386f787af23fad177c62833cfb9ee8eac27ee12ae70cd228bb6dc1a2a2b1062342295310fee8829703eef1815ced573419422e13860c5cfe228f2e6a004b42d3143787ab285a6b4632b182c4ef75e01cdbd46d3e102165728517368a8ca2e4d2fdc349c74926267f775e92d4a7b82e527059627c28d38e7620e58bc396055fdbf1bea4337c6d512e02013ca547cbe6f57bab6be8be4bab6a8c83036dbfca5cdb85b8901f8f515b947ac2347a9eabe4710d9464c80feafafc162cc1387a160436b0d740a933738ae43738699dc183e3441c7899a45e784aefe007b3877d4c9e9fece46889614722260429888e8d441778a1c79dd9006af754e440cbc52ed2ebc435d4a686a5812fb8e0f998c32ad0c5cd4a5241d171927049a8ea5c1b5c5ba2fa64f0a72c158e271d94032175d627f24223b9d6546f969cde13f03eaad1611017d16a46301c6ac540306d2d9373f3f264d7e1c991eb154c76fe7719e1ae7fdf7572677c4d2d604dc50d47baf0dfb8f12709537afe5be0cb31787bb3d3b3ed7b3e2312bd624b580081ea07dee4d7045190e2abf241a6213d2e5828d5e47c7c3051919ac32bafe6c1d71c58e9027360dbcda1659a278d13d0e860367d74f7346345e8c860c56d01b32403ccb31cae408f058f8453a8bf98a14514bdee617108d0674b4aeb7b2a3cd56c93ba8399141f2986179175f30bce9b2653ae2e08b87855a7a2b7708f11445e454758992d84a3a36619a66852fb6084fa40f6b37fccb9d1f3ba0afbad1d46deb6436b5d24201acf3465952a2414b1cd6afea05fc987e7fb15df5424676f20769627e7eea3cc994098765fa03ba88118751fbac0b5c7e3a5fad50b14b866525ad200e56ec0a71b52bfa7cf3943a1f576ac68a0fc445e4a54a07d8f63ce97f394ba2e416106a6ed7a2c52ff63dd784deaacd396057fae901218612ff67aecd5559a2ed01d39a49039077da54985bc1f65f7ccb02f0952d7a0139dbc83377f720d77743a7b2c8aeca7561901a4a51beb9ba14cd2b68bed13ba1bf38cb0037ef7e66d600ae1407561cfdb0af6c641b70ab1cf336151115e061306543b29150a18c1377b31ecebb4731fc503856da8945b8ea50225604180fb746f172b108b79f8684ce90eef498c7b890a57567599022d66139533d66c9bf41912d875746b500ecbaa811ebc27cf9e6047982f6f101729e5e40039d3329464f1783e0ff416d2602d4041f758526f092a0f88e8f9238f632151a9346f0c24c1505f3fca6a947bb91855d384f84e7d81f3c145388b803ead5adca5e4009c1273b3d7a9266c6a38c0e3d93d959100e37e29c9eddcd36f1b88dfbad294b84812a4108328b4bc1524eddebdec9eb093e0b60b4b3555620b65ee7b12),
  (1123,0xf55d9b052bc3db92878af1ca5b2c816efceb320b33b7cdea6be62e9de7b71c8896ad6c54aec4619d8325a2efd56387e82a547070362a487fa1ffae8ebfed4a385a9f37f4708f90cb6868e0ee165f91d1c93e296a37816b271d6243fe87ff6172973ffc3170e7b3c13b9d97adaced194c76bffd87512757e761b5ef8de9096f8e155471025866f2c369dc122fdee5371c4a8a79b796fb427fe1e7842d7abd5d09ee03bd64644bed7ee8df680aa2a73e1c05f6db504e7c026fb5b45b9fb1e783a6320aa971b1a629740a5ac3102e5f364c8080aaba2a2871ef584c0d90566fa7402887ac427c7180c8e0df57ddd949b037546f8b1ff1f9d71de560c9d5de2b862a1bc6e29a5d09f5e78f58e05ac5335b2e280b2db7b782a49dbbdbbb1f210882c5c95d0fed8233897918dc89c738462beb9b9be7f4db870b0fcd38d8021f624be3deec946f1bc54d1071c678f628db108df020a93c2dce79b1b55f68500a66fddc9faabf5c439e3e303ec4df8c728cc1238289563dbd040b0cbdd0216c545c9b57495f6ef7ec7c2141cf07662672700acee8df96d398e6db4dc3d4e22fa853cc070e66260cebdb37592f437e8a187736b293ebe62e0ce973f4bd2b27f256652b99af393f7567a351005e1612a55130be328c2eb9eb651f845d570585859bd13eb7eb0189fd91b45560e5a7e5249bb798b5cc49fddcea859196d950d4876ba4b6cd229594020fbafb4e3c011a1f709731d188bce98d4fae54339e8b10ece30af2282ac1b04d6f4671f4514764c37d127f1bedd4e3dc922fe0b0058172579e16bcb36786b102fd93d71617bac26de276724ca12b10ff0576a0b8f303759b2093be4c0b9512b52fe5c96cce86c58169da4997f48134dfaf078fae9225ce7207c5a951493e7cfe56196b08f8fe20c2907306d8ea587111481d6319619c45fbf3c1760b277e59691ff6963bfb4ff07f8b2ae2d4be74c2d433a1f0c8385849fdf68915d36314bfb73b4acb791098bfb0906f424ca60a57accbf6f612b0632a97c019696bea69740a84ad6260d83aecf0656fa17e1fd058e1f90d4f937b8d8deeb4a35f41103a3cdb7e83225be98a09bcc420048bb3036b91d89f6656f39cd40157491a9c5d42c5afc1fcf37af7bc7bc53131c12d72807ba0b4bb32aa35e49f5fb5993b1277fc3035adc50b3d3b90e6f02846fdef4a5af188a67f66fccbfc1e44719eab4a3af48e1988016e85c195e27973000af1a0abc115b952f450bd00ebc04ca67393dbb9987c39e3195f75e53ab449f04b09b9fc6b3defc87575c3fbb9bf55e47c7c20463032e9ebc2cdf224b80e0383cddd3cdef3249de10a8655fc572ad39e513e1dcc6573fd9c8d1fd2149ecbef95514a0ed99380d3c9ce5b34f63b061fe55ad44fec26e237dab1bf6bfba9dc48d64c1bdf79784ae2dcc325f4bea230b3a72fbc5bc82e92a56946fa6682b1c44e420701aa6),
  (1005,0x18c636a284677c70176f8a65d827ac0aff65b223197bd0d441c610a39a76b019b152871252001b89bdbb92f4117e008ba17a03cb2f071d60eb4a06d858a7dba8c11d1a4b36e0948394721758a3ddeffe57dbae6c6245f8029662c2609225ca4f76f54ecbf02af629ab009745cb11fe00e9bebe8b0c9f1c90361256dad5ce382d23744d464afbc7b4d8b10ac385013a3f5cb66f1c1ab8ae456d70b8c3b2f09bb28a6ad120631c8124b74e36b0d5f86a8d6ca6c2fdcc2e1b61d9c4f7b924cbaf1f14844ab9c396380eb1353e3c4b06657a2f7d00465e147aa874d61023f818e3d45d1b5f080e265ee6e7e0f7db15877d5537b58c2f33cdeb7e46778941f1a395b5e78e54f41602d1dc366c0fc6790d0f8481c67cf00dedd4e22d1201df731841e592f62a3ce5638463bf7543ba53ae32c126c31c39da2255cebf8caaa2751cf184def7a51db122547569a5976cbc24ede1d8e928d3bb84e31b78870b11dcd12c60c9605846c0a39ba3ba5286653454ed8ae2c82e3bd5eddefdeb125e502b9f05a56fa1c922d0644f6de6cb9253314ed120c1bf62376801dd797a2c5e6ec35c3037edc2cbac05e4e65c908a344a3e42dd5c6ae80a13cb0212d8e435ccc94734dd440bf17451b14d471985b249186aa8a7deb0902056af32a6f9259407d51117f35c7271580faf122314a2ac72b9acf45fb26f224faaa470566f354ce767aa8a35ae1ff90106f18159cfc614a6d77740ecb3545c90eb069eca4e573d97ac3f0ab597e6a92a99640fcba7bb722bd6063597ee995f9dc8bf1944c190b67c2d2d7c4a5a7e1bff25241ccac37ef78523ac83fb13dbccfc451b80a161524cca36a08b53b2f74ed7f016ec039a83a4930d10fcb0657c0196c88be5966a611c1dcd4c73864af5b5993137bad294f85ad01ca7cb3641787be9cc505b276e254de80108b20054280064cca05a1574c3677c9a4c2f86b7e88a11bf299b4303f937bb8dea8e7ff55a52566e5e4ef9004b33a5c8ac1daf86d8140a02e7754a5c49fddcea859194a52353ab4b5f52f24eaee138809b4e118ae466e6c7d9ebdefdea8852f495f6337c99b3ae74c5c83e6aa39039b5a0f3afe7af5ea7dcb3b2fe87c2a789833ab66541e67ebcf0a9e783b881cfad6527d7cf08589d2e7f5dae002b9991e7934fd2b32912cd79c985a05782c2b60bf57fc0712558775f7776d12280bb4b9f27aafb4fafbaf0e49eebec69e8811f245a9ebc1c95789052a60259f5ef767a3784152c419e002db4b9651b),
  (1014,0x2cd04e7950793702bfc2079257c91d7c06cb054dc5b789bf33cf12b020d9cab2566620e0ef80b1380c4d4a790624c23a0f5f38f943321f04541eec365d6a609ecd979c266fbf634df2d32318f17444e04e55edbcc1fdf2d007cf8551f7ff3b1dde6541e4d35390cc2d619031ecc9276897c725122fa48ecac52018771482a9a6c0f7c188f5ff139dbc952f82368632b5825a1cfe1c906cedc5c842f0f2acf67b77bf7ad4a3498d06508b1ec25d6232b2396119656413d0c82bd13ce68e74e39cb23b7fbe7c8978feb168fece87927f6ef90318d6e9d494bbff858f5aac9535bbd476a64a8916b9046e8a416c99eb3555e6c81988d185470f43cff3f30f751a189a638c4f70795992c79d823081264d407d16d16200c9a3902328b6e875ba5737c4625610a8fe68fc7cffb526ea8614f6e9dadbba6acb1c18eb580bd8de701944dd60d84b4a658c2363c4c55c588cdf6d1a4db55c04d663ff4e436b2758b2285d18ce098f843c1f55e2a164fdfc2b2da2b09373f049ab0f0e4c6e73cc20b9071c4a95105e1aaa27dd1b7cb544d9a255bac192f841a4e4ffc98b4ab0d24291887fb86179d91400ceb274b80e2fd8924ac7b46bef937007dcadedc2670880bc1e57dd790ef301ac2fd543f35c160ee9c116b32ffba112e710c7e26455cf32a87f6020b1fd1efe8608537d08cdd5aed4b0f5e6aa92ea3f1f6fb62b0efaaa6f6bb8e95223b16acafbde898eebf9b52f2c27740bfa736316d3d12241c6f7890c49e9dec9bd0e90bec252654d88b2ea98cd199c646c9a3256c5fd5935396324a391171f8b97fb27c8025a44988838d917f141556a1d547c5f1ff73b74f8c7b5abc1f75fcf924fa0577102fd6a5383248970697d8fb0ae6a0c874912979497c7c7db68759acf65a52561d547f65b4b8f3b007591c9ed795b005c91d2492772a4b06fd6e4932c1685ed95f45a0d8e102aada941391b52b02eb517f270054d75b51880fae106b6c2f4334a4c4d5eeaf0f0c6c27d75ebdcd3aa912a4d7404589f3fa817db8aec432065c3bd4012822207167af1d425a03936cde0a89b30caddbc56dd11d7e9dc8baf238b927a2fdfb7948ede27fadd12eb3905d195b0b01f7fce08587d62e8a8c3336f51f3efa85802ddd9aba0004e4123ff7f5944834f37aa8b4d5e75e457d790832111debafde6b8bed8cd651eed8480dcd16f1675f6ea7deb417d71a0f5cdebc2b4e8d472125bed5fe37d17493b61303ef372eb338a4f6e165f91204bb72cffcce767ba8b4d71852393bbcb61441e6d5a6ee37a7524dde101bf3a4802dd35991381),
  (1058,0x302f8ebe8a3fc97243cff389affaa74c3938a180abfe34e12d3c8cbf93657497d9373f049934f0e4cbab3d2e794033436f9fe34356485dbe51e536c13babfebbe3ade77169787d57dd33490abfa3c5f3f36b901aa1699dd4ebccec401f0cca67c0544dbf236ac097c7767b2fb4f2c2aeebf5ee1cad07db7cbe7e4ed8f0e4c356d42ee03ab1281f67a7723ff209c4b4cdf0edc92a88009c1d22783a3438907a2e189713aec37e305863f90421aaf61240332e5b150b0a9266f2c743d7e49c13cf83eb06c7288de70c90e753d7838a3971ff16ea6fd007051698c125cc75dc772630b0c83b8737f84e20264228bc2b11251b8ca8121bbb40971a52632b79c508acd113836d0d390f3c6bf6002897e88e05faa8dedea16ebb95353a7d9903512bc5b0dc814ce6b31273f82d0cdf7ba5d8bbb05c91c1fb8c4a611bbbc76e84d5c2a4f8680f94590a819d650220cca988d192a65b1d0f84abf6c3ee6ddab5798d83ad436fc847f28570e35a8f7627abc60ab2d87d963ab5bab0d1dfa1d3a2f0b22c28846ea51622f0826077ba012d9aa966ca1cb8d00ba9c5296b0c9182e925afcc02de3ac137ebdefdeb028528a47e814f727393ec25d623cd486714e34246e3e8b98736ec6c0cbf6345f1831b725ede1908dfadc9cb5e5905fea0374980b57caa21192c316292ac21d70c56082b365c0a2eb023799ce4a2262c4244fb85b66fa1bc3922b38b6d979e8c528ec440073e839b35bf810c45aa24ba605b88cf6110deccd8e8c45a2434b0cbaeb74281a15a321f0e78e8ab33056b4400e13b5d639c9eb7a515784a9d63357d16d4c05465e16fbe1144df5ff9d9eaa493aa91a21c878401a557e2c7b1f092a0067cbac9eeb338739cae7fdf70fb0efbea5acf5bf34dde424cd974b46287670c39be304d18f73a0fac3b1b47d17798d9027c313f3fe5dcc4cb2b0bcd7c863e184980136cdf45fb26ec20075e6aab9b98b1eee217fb079ef2e8c0c4d6a30aba04a2ea0ed625a527a1a21bc81ddd1585b1f4721d48debed7a527515a0d1018a4916c705847582a6e2a5cebbd42889cb2095f5bc2937c42afe92ca9e4aba3a8495a6618674b3dee4932c2affd5bc9d189ca9dba928d7225e46e1434ec97fb7aa60dc91ea6f7515a9e4f97fcb9903934350a012e50ff8428bf417fec2e481752bebdc93aa5069d256ed7f98b6e9d1f0de8be45d4922ffcdb9bca03bd25ffce50b3f22ed7dd79a73caafe4cdb344505b276ec85bda16f85d543457aaf34c7d321ff2fc96bba8e49ebd49356cf8be9f74f3107926b90005bceb069edd493b692709e7361e57bbc2ce5d92007586e51880194b96408dbeade6b9b),
  (943,0x1443d125c1c166d43d970e6f82b4c1d3e42033118528f55bf5ef8630b4330b7af968bd83cbdc887a083ae4601e37c2c66ed592e69a5ebc04710d820f8b90536d0702ebfe5f968595409719642a0381221025b289ce59d3702bd8039c88b7c24ae88c11065af332cc7ec6f6702cce8f22181aa1b056bc56a0249aa49f0595b8023857ad04170dc1958e8c1b7174fb18aad84f570d648da4305f619c1f0be80b4e06d64b56ee46105be9482aa798e8e31179c5883c80a22f5b8a2280ea5bed6234388b1aea79c15972c0afcc25c0550589ef7c738e12a2e48e0fdc65b58958448ed95ee9aac75a345fac165f9400394af4d1c1649aece301782d493095873021629eabf6e855bce799d18c085c6f687f58301e1c7154740b1b3014b0b5e214c02d6d3e7b19256f1aa8a1d1c12f38bc3e50ac48c4a2f18b0c63519cd027964c19d5b32bf742cc5bc439b2f9e97f661dd832402ea4e727d9901835a13d892a00e12a7badd12b74d60b349827aa8bdeac4a563618e783a29293e7038aeeb11cf33b9c51bf211fb70f3272a76e5a9a42d790930fb53f1868dc3093923166d755a09da88107df6ef32ab32fe87599c31a832ae29beaa28aaebc606fdd7da71f090df545408718b5831c709f0a68798ea585ccc83211abed3eb0ca7b5d11b26409e15f5edf478081e51e62a3dab2c6096c13284323c79613e727b843f9046412c3d0096cd54b3139f5ef076061082c737854e972345e14f21436ad4a8743e140106884c146b717216c7ccf1a9785257dd45c55ce30a87052294622d1849f19ca7bcd532d59fec5defdfcc1fe8a2a486f3446e169b0d5bce03537a803e07ddb99ad9230601160a8870d4646fadfdf46c234257ca155ffb89233d28fbfb187e92f5b89127f6b367f51a1abc21d3e56cedfef9f671ff749c2609d2c0fcc153196a8f11f248725a931714b73c8003916b00c7322e136429913d1ca3bafe7aa6d527f6b38d0d592176c5ea87741f3df2f9f93269e1c997562858f3fce3dde4c4cb92b0edf84a727aad28dc45fbac2e41b442937226010fa16a5efa4bb65e13a09a1c02f7b99d9ebc1c5d5121b05f972fa1aecf6ea7dab0881f2de6ba937bad28c101c63219c175a28002df93cdeabcd3003aa1680134dfaf7b27f224f802784b2e425ab1a6b3d6e4e4f239c3fa537ef7272d78c2ae9f6b9754e48e4),
  (1114,0x3d781d082625289b418de0e2d854e9726cb1cc08688b5762ae4b448677a21eb312133416862631ef5e1d4640491dec6b521be8cba02983b94a08f857b86e9e257090cac0421ca729390b7346232895069a0ca1179c891609fad11a8d30e52b68b60a6c1cd25f5307b01cbc25f381d8ba5e1ceb9e53b7c3b710058c304b66a8a177970953e16962961db9a8039ecc81a6906041dbcbb228110f7d7238b4f0cb92b9a6d0ec3a0b12e9854b362148636fc73cc3b434a153b76e8c8d7c5ba3392fba415e1cf0564f9d9242d48a2618e67c196b9b35b079182f38c5d35b009be359eaa36710e7157f93eac089e449f72f6e0ff0182f0ae318f1a8aba0c88cde0941d05a56fa25268e1c5e84ecfa8273f849e4fb5c705958f70cc32b76f02dd1af89070910c3e111094fdbc3ee6ddc883c921c811945e48442330bbae3982bde4c122e0acad7b81c9898996994601f5ef7ed5421501de47b3287a8341ac5612170608032de50107dbbd9378812fb090f2cd5270a0fb87907244f3221c256c2408b9099b32fe7d77ac5357ecc70685b84f3025b6399ade15096a5e31eede4913d16f32adfd877aa1d16f3aa2221f09506df2ba189d65d0b32571c111d8dec743d99d9eeac4c225f60dab9e3a3f150a393b288f641ed8976f7e0da7068413c237cf9dd7531f5758143cb1178fd7fa3900ac62eef30ef126f165f3e7cefb6294b5c20429f63b0767d9afefab6aa6fcdbc580fd6fd30a58f7722444b8f7cc0dab5a6fdd54d1890d82cde4f7890167a2f891091bed8ba62f4539625fc6059d14a36e1301c7526651f978716fc6d36e10dbc7b0c50de3785a9b0c35af3c7d50dec22f1797599773cfab9aa6f2b1a393afb20f08218f87c0ea69da5e41dd019c5dace9cb04a5eaaf8c197fcb40a363bac07b74101b66148df7b8c22ce1e5dd5f558cb122f1ec4e1f2da62c4a2b9d8783d35d745390922d7f6ea71ee890be5b742a6570bd984960faad69fe069ed727276c8865857cfcff6d795430cd6c56e884deb7f635bc6f1f4def7e457b3c7f010afb187c2046b6b2e845605d6342076cd23ba3f3f3f26f511c986ca3163e1f352303eab4a3b2280b9c9f633966772e398145fb12010dd15b6de607bb3d959a8de139bec9642fdf897af6add2ded9eedc87361d030b89a5c0592959571a29fc5c9e9dce77514a8cae0f58ed1d704a32ae2e5c196f2862d6fc857dee4e4f095ff4ed41513f00146c9533c803a77c93d549247e3657e4b8625100bfb0c1ce3b366251524ecc784a506a00c9516000b53dd6148e249c60d08fb575d6f26e42d0070e9f07e865939570593dd79587921518291455354705b2945c8678025ab19bd785ebeb2feb6db5b280066f5150b3d7a9f7ad24b9d016ef786a1aed49c673e12ac3cbc2de6369723241b5b0ec),
  (1250,0x5ad8617722add4acdbe394662999bb7b0c32f9a1f465cd44e556c381307a2e2b90fb7b42f0cde4fe49471dc472e062881be32f832b0df03070ea7b73766dc5be8ddc1c0baf100c1be58acf15c9691b6bd037642305afcb74c8c4ce293530c67bc52a2dc5d47b17c9721f2b7d347c323f958e267c81154566ae69bfb8178095e12cd12af6f14291d092aae62bcdf09219bc21bb65a04bc89bb3f8fd362e2fb5d2c9db3b7d36dfedf54f2dcdf8ed446453f849f50d5bffc80d234025b354bebe12e9a751f070f3fe7383b9ce1661776db54d39b4c2478773551ddc70aee2ec952e7c894c22ac191536f96a1e7e7fcc3e59343130d3e95f74bbcd6f23a9f7b8546fff0a09eb704d17212dd1aa89021e9afd04cd8543c315de2de0178722f96cd8178ac73a5a28318f63f08401df482b250bb30ca621212f9c073cdba730779db74fe3e72c4ec3d9b0f65bf1afeab4a5ac2c0ade621eae83890fb0dfaf612f83b053acc8ee90826f248e4c6f2954c7d70eaedaa4fcfcff1e89b254d6ea3de94f29be7eddef1160473ecc8d375f6295f60d95de907c4c618d4cff561c88175766c2d9ad2274fcecb9833fc4d7c778683f8261f56d5b22b1701fe1612db76507bca86ac4126a37ef72727519825f577d40d8fe4b53e596bab6d61d255e2c8c3ac947fe17b38a7f3af57a451773f78e38d1bb22ab836c81878e5ae5d8d890c1d72809763013c82d9f9f732f4913d6b5050294ab5412b213bddb9e6595065e12819284a38527b7897ae4aaac8168738354ce163a172f58e9054dd5a18e95296c4b6b628e5db202654e561f454b2d3f61903df88891c004a62646fbc0f2e37bbdaf64ea3080d7b10f170c4647a7a7c9a2172505ad45e2c9782a49db95f5e0f32b617d38ce3a851751e15335b2c43d02e23e724785af163b0493006dcfb37d92402881192a8a5e78c8b53ea871c40b6a7d44042a140ed94d69926243ef19356457a90825d9616dc8a94764213006cad94fce3b93001adf81e340d6c39e303798c13988886c0e45983aee631df2f8ae20d67af7bf7948aa5a8b1df32de4a6e230cd05ecf60c96251459fcc664227d49eb00acc84ad77d3a3936b132cac2fcdb8599486047d626f91ca1cfaa446feaa90eba392f22b3c2d6551cf28c6faf127aa924db0a919b5738815583b0b197251542461fcda855f3f3fefb7b5477c4d37b199f116b9a454361cf1ad4f7527258a22784637661f1bf0063ca6900278b076a3093e6434ab1b07e82629c5065f8d25c044a84386e586d3fe92d99482afc9007213773e6e15bc582e9ef764451c4132da1a96a462b3f74191199531fa2018928f6c8a1f6f3f7b24466fb63353255c6ae9d9f9fc7ab2d6497db115928e9e2b947b18da3d50cea6b98d4f55f7d1b0e78f8c122656246d0f34da727ba8a1cdeb43b2d05ec5c816829de43a0161160d89cd42bad0bd933c9667907d8acd7b5d919de0146c16ac1cce4d7d559f9c81d882d97b3a9eb7e439b0a54690b9bdefccc3e1a03a96b920d9dbb2aba2002bedd4fb791207218fc8eed02781306756ccaa2f063b002cd3d6f21cda0ca1179f5),
  (1192,0x238e18ea26463e6a8bd7e50d8b0b852ff7d9f5ba3b5aee8a69f8c0be5c2ef40b12da73730584ace84324a8a5f7c1965995056b78ea6e43682e3271fd0c50be3d7bdd46936501e5f19ebaf7d19646302c2cb8aad266020620de1e9de618fee34fae87889ea23362e14bcf191707724fa443e1a23a9d8158f99131dc4a57e195cb51918eadb04713e71266456c35c3020b0e580bcaee9f51206751103e53f523da703e19fd892e0ab9aaa6b9afdaf4a3b1b5c77d0fd8eebdacb702cb0c95da8857d17cb5ac324fb359c3759217c15a105e32020fc60ed8a73f847747be538838c5a28390262ce27aaf7a2bc6454a116bf861d43c0d63f8469522796cabc6d4c2c78623ebf2329dd786535d7312d7c9be474c6458b69f0802e45bb6e74c0b1778ea97d324c4384ff5108ab99f528d5c53575e3ef45ccf26c320668329bb561f257997e6050ce3dd1e448757012e9d01a7a2175e37891b86fefa3446e39dfdf36e698f7d6b0a3ffff890b18b5735bd62a6c433b05ff83dc9048e169fce87fead7c2520bb98b42c798be81ffe5354ee11cbbff8ffc47ee18c6e0f35996db19bd799e65870706d227fa1ff28c28c30afb13dbf28ed4e11619e7ea89ce50c37323c9df892df496c65e09bf7bb2577e40affb20caee87f6656ca4cd37eabefa56e5fff52abeeacb3ac584e259af59bcd7fbd48918e8f927cbc2ee8882ed01f53a390b02e49fa6aa5ce2fb1bccbecf6666978aa37ca853ecc8dfa5f10784d1be91ff278061ade4c58e6cd32c8a0dd98090b254a9bf562482c1dc2f074ed39e52b016be9340c8241cb185b73cdc941b12835a0f222d069225e1c96bbc83f9b9bd3b9e7e02f0940954c871c292b7906d82fa9a1687383b47ad00d445fc88170fcba3631d3bc7a154ed215736d614ce7b414750a7451ea53a18b53b05633d9eddc9608c1ac52a7075c6b06a6687cf979bf05790e8efd354ff849c54c8ba29db63a12931ccbf51867e3c97019492dd4f51c091e0b2ae161360970d5c1b77e8a198df3d709396fe401cb697bdf95b5994794a7419c96ccba7426f3a8945e99d3d4f6e165761a28f25a5c87cadfe88181fcac7240a41b1a2935f9f24012d8d276803ed7750080ff0118d6d62a6ef05fbaf9e8d0dfba8b1dd4580cbd349b594088332bd783f5af10225c83fc3f847c63afb2a387ad306df4c26885db9bff4812d987e7f5f5988766774cd4c33761ca8e16b4a31391640012bbdbb9e7db114accfed3ac7243108dbe7f8d34b64b1b7c9ba06fe6fa66c86a22c049039c00b0a12f3bd7cfcff925626518997a9bda96df184d71a3ae935b02c4dbba7fccbd5934337852f458b4fa08337e8a8e644445af9a7fa6d65afec4da72ea6b204e00dff6a7aaf34dd854c197a9a04beb995742e8c817da66bfbeaf6a9bf36e83c694146d2fde051405576dd269a0745db7738fa2b135e62459035d541f6f2a1ab1b6afaf0b2eb44800ce5b360b901164433b59373992493776416e1197cd7b24466e4),
  (845,0x14986e3c9e1b11b978fba414f329d897dd3560dd715d1c858719c43f43437eb7e4a54b896b503ec43f8608a24e13474c57d56a18028edd19086a00760ac6ec5eb5c721e22b34739c576340b949a9309f43b659f9790703865240618268e65f49881db0ff37d5757ad31f562c4d734539711d87ebfc0fb70b5891ffedc909e6766e2dcc364194cd7fad06c5ccd56c32478270865e0826cdff20186421d9044a9bef76592f40c398cb22f1ff2ba26591fc468c709737ca19fe6a87e11fcf9d860629ec423a5cfbf06b3d399e5d92a21f37d95db004b3723e41f32fe7d546c6757de3f81974b6b13b0f78e5f8aac36f4061c252cd0654e2613705d17ce96344e9c98b3ed2b71cb1555827bbba393784e4fb06ea7d8442fb37d483bdf36c2a0942e21056efa77cba7a2c5995f75fc122e05384432c4aadc9e56b439d13b890d920cb28d203034f7664a578dd62990f919abeb705a27053e0cb6e93c159dd3bcd37ef7e4a96046cccce76169c27751223373d74f9d83362bebc7b18f8164b3a80820fbce9c45a30ab4e1fbac20d8595f65249168519c1e6b1884df6bd297c1d733ec2ec464f5bd28fc097d4e882e4f60afcdbec8fc259bb605961d2a0770957837eddc8bac124eca10972b2444c3bccb46031847580c41e3799da71e91ef1802742ba1e82dc609955f887b3c1a47c1cd8d463ae70e9cc3adacbf94e24e8fb583993d6228f851c8e4b61cc869c01534c1444ae0a2cd1bec19e126397f5c0051dfa00e0a2c42c73f91c4609a1435a0aef0d81f25c875bc1f4a7a74803e9f90a589beae2006a9c331cd3a1d6fbf44fcdf1785dd11046f55472efcc20fecfadd2e2e4ef1e97b482ee624b3432cfbc0e577465ab0f92bcc5c958380152d75a914c704797d14afb85cb40b4e5a81f3733489243ad06ae31a13051d1e0d0c023ab61023904f9e1cf37bafba3c38c1544829b945deea96c0705febb2cf5ef754f848e91382b6f2bcca82b5bc414e4b7453b5121366bff1391ec4999bd17c92ad711c3d6a03a267795c54ad4f7515637dc3068dd7b9888f69506eacb2cd103989ddd5f75e69eb47b8a5d34be37d545e7f578c8afaf074e3e1202c97c2c24),
  (835,0x7b5fdd3f8160f18413160c01e60817c239102f17792994c913d440ead8caba22961d65cdb5548e29d6096fb55e3fc574b5d26f49bc1958466060787568226511bfda0e8872a0e7d3d8d8fa7e40d4424be3219a3dadfb38e3e71524413b8e7f420ebc4052a8f63bab1aa550f93bb355ebe52d3641cdb4e88c6b48c72507f45771512fd5f708655b9c3a6c59390cde7821f1b4700aff1418e4b30d0c36c60e135b10f9addfe4d8500733942c8dcc726cd414073a5c82f81f24eef211a6563dd0efd7c2c69115394b4f79f583edcce57411972620addf46e0ba9e198d59652ce00ae1af8b93bf35bfa122256e073c196dd2782b3ba77833095c5d9af36ecace72129c12dd00fa6896816213a4ca17130fe470d4ae3ae1813361d43a03e56b7460331af9c0fcbd17ef2ba12211fcdf2592330533356aaf49d4bdd0a96156592e45edf46532bf3cd372510f4510c5ccc8326a9c1c489cf9a58d99062159c4c44887b2dc73e156eb1f20b97a20071c1fe6a87e1c66f4e3db1caf1d77b031dc34e2150349279209b887bf022e63d1617f25241ec770f8b6008e31b4454a3d55c5890097675392937a26f84bffd1c9376369f8db22b6f5c42be3ffaf3355b8e91c965cfc68d00dbcdf6136cbef3aed83b98e08c3a4b633031df3ac23dd7ca6f198975897ff9a90c7c7e245f93fa8910ab1b249f4b02771453c0c90b2c32d62328fe6e47c83e6b660c776583f84e4fb06267c80141bf1e69b5a82eac48e139387cec3f417d20c2ad70fdd000db734ddd4c1beddf688408fe06393d78381d80239973a7f034f6e02b055145f06b2f884059d728d79cf6a24fbe0e6b37493cc3944aeb87f2d3170b9c7c22461cc4ba7af7be659b830383832bb94c6ec7f3fdd0122764854c384a53f3e7bf0a3ab248eb7db207a7c2ad2d0806c9d0bf09a41c97392018eb5817fdfdc19c6d12731c96ee903e686ec942c0b911b43da21307a07fe0e1c68983e6ef140f2e715054208337af723fae10f004c9e53101dd0ed4a06f9121b0e13a6729be8be63daa51ca7785794f6f7bf9bf751569f093e0f81dca6b3d3bdf26f148b783d8adbc5f617ef02c59ad87b860247aa8acf5a240c80de146a7cec),
  (807,0x30e2a5664bc383f6a421401c1f46156083ebe0d0e6c7c19d460c96312bb9c760af285903a96bb38271868a4a267c5bbb7d31bf2fdae20b16c637ea3df2ea24e6988614d14c6e816233c26fda283902789248c52e45f6ca5c9acd50fc2aebb2d661881ec9652876f8248988d4640cc9864135386e0bbdf2287d2bc612c4ecc18f810416c3b61903b748fbe2f6fc5202988d8bd1735835993d5d7451727b09b659fd743a0c70c4b5325a6ee30341b30d45f680f0782cae422c3b4014a4c962272225c726a30074960d1fb1db3446c3e061d6f24df019f45157f74ede40257298c514c33b6491e8a9ad8a3afb84ab1b7187f61c01cf0795e6587b17e97b1cf7f4451b0f70c698604618ceaf3c248de441a44ab3dc43de3ee9f55a44af61aab529fcc67a2ef0c0233b13ec1db85f66fa7cfafaf3255c7f60972d482876696ba7994ae38039f632df40e0acee9dece85402c2322fb431078de676df8198a6c4af1abb01f9dddf34f3032e8a3d3960b6e0a57cc244b1de6edb03e65f985cba39cf6c2047f0269b72607c04e36d1f736728d4f56a7ddc1d2fd5a052e090b3daf4a2ac2dd0b837d4016f11faf6fd31ad14b05a1e2605f3d6b0a9da7ea19b3c56c51134443620bfea7d46c6ac86cd2c327f101163d84a14aa6c4dc8f92bcccc55706d15a50c57046df464618efa2208dcb658472ef368c8161e3e4ef27b13497bb08075ce54f0cc0158b231f01a1a79790ca63ee30dc2361ef1eaf2b5e26575e33f92bc0bb8860eb793228c63c083169bf6e1ba280344195ccbe38250866af04a6f94a2ef754b917b7d196b54656bbac19a2d14ede045484bb01a6b3d3b9eade0509557430de311bec1a9b749e0ad6f124deaa8e42d40d5181f75a8b47546acb23e120719f5d6f1a369003ac56de3acb7d783927224029d061541bdeec942cc0cb90eb783e3598438c420466adaaa5514e5a01830e36a14003ef55634091f399e1149eebcc7b6ea29cd5f731cf0878d1541db2012e2ab5e8b6793616056cdf1721fe6a8bd75a9eaa2a796880226b0339d9eebee3fd89391c9ef2663272034f65f74cde13ee257724),
  (921,0x7a753ed5e5784b33b20818e86090a22e8248a58931f0e23b86b617923d580e3e10a8c98823071df0b0073866f181261127c43afd21ae49269e980aa25b65f235a31b46c2eabc30a5340d12b8306cb7f73ccd452b17c49025d75fbe9606e3be821b3d162f56c39c3a2d4d2a29682f793e58e898d98e693d1115e2471a5627208b80689f44ee258701d3efe34fc69b5e707734c9b131d22369a8bb2e23d43f99622f5e94a61e5f0ceb428c7e12adb422b7f8e32b5d9598ab16d3cacb147f98b4d117452f22dd0b35c1e02749cdacd2bace6dd1d93be51506f7d057ca07d4c537cb31b8e636e61fd31ccc1fc51528d7d7999fb13433d689eb0e476cbd1fc4cc4eb2937b70a33b0811ea11f1184938920f237be0f2bccb0f62fb7d50c8b2d89e8c2c6ed6c421c5842e17180a8542a005f4071d4eceff208e70b481c49ef72f4678fb895f245de3f9937bafb8fad18a452d23be659eea2e36a2d4c73187994a315fdd3970e7171267afadfdc7fac5f92dac36e1df92e464a8a130e31351117945f80c71ce3af127c1554cd2e881c5e78ea5f29e83d311540555ede67698f932c71344b5d6132ff233ab123a771acf534d4670b46fa00103606874425b3fd0e7239516b60555174c2fdbc83702fdfaf0bce7a098816941922f50e17a82f4e76017b0719c4a2a5bb2b4609eeacb159140731bec97ada2bca2e1c188fdfad26051784235e2882af87e17bbe48fbfbdba08a8bc800e4bc2f37bad5f4e5a480200f996df61bc9009f993a02bd392fa865160790382c620f0d9a527b73355aa3447f6328cf65d6d10eda25bc96ac336738759b1c8c4507c5f633c87386dfa4c7cd9374731296db200fa98a0053bf0431cfdc465e1aebf57ed76f316d3eb9bdc21e154457d514cca00e02b37d1b82ea55542f62d8c0ca2216a0a0d0cb4290655743624731f088204fdd5041a7baf31cbd005729c9bab71bf20e47fdb10dd802e559d42361721fe062e4d66a87e1e609bf5e67996c088501fe298d7d99bea3ab512723d3f13927737dbbdd52dc0e4bfda9c527fa2a9f091d227056d96dd0382b3ba0fcc0e140cad123b5f12b8cf8df45f34d7894257d551cbbf3889ecfadd2e2e4efd95cb585db83e670e5e78f94595e0ab6b87c595f5e0e4b7423273d3a417013a7af7bc958481c4a53fb654bae816233366e4b907cd6d219100007d559285c24e515b40783c17ae1d881d4b5c26),
  (1005,0x204e13cb003745e6b06e2c3d68d3d880a806138a5c4291ce418f9bea7cc13e3027093acfbefedb3c5d344a101dd8ba222442e0da55aceabcff9d609cb6bff2b5c0ac5acca83cd722b3fece798dfff53d7b2d1b4201495e619dc2b78cfa76fce27fa36ffdd3cf308bb4e3bf583faab11dbfcda7e4ac88ec277cea9b21804dee0f2c42641c71f23780ff38f40335c4edf9b511d751b8bed96d899c3798d355f5b8eadfc38dfc9d3fafca9e65cb13b0801d32ae9fa20a63a978f931bd310f613995ae3242fe4ef6ff2aa419532358ef391ae735df2bb951065f4ab5ebe4b173adf01e1761e5faed0c07579e31e0afaacb1c775fcfe375cc07ba0e7c8d54cfbd17eea970467f37d5962aadf818e485b01ed023e6d7c9e3ce3098461272fb0ab5c39ebfb5fd8e211289e0cb2ddca5d71d89a821f9989be91dd37eb7249ee8b9474b9184b805626b6b400b561f00b137288d3ddf28e392a2c52d8bf499a803a39a57cd1bcc295fcc583b44c50d7e175a9ab15b62e9d16c1492f718eb8179ffe77277911d8d5167d78568de92fa6d3216145bf6e4c916c6f5f1cabc64836c3c44bf185d19ae059641feb144c8a38f42fca48ef99252f551467488f916f77061bf75a4609105cb6d193ca37b5c9245a360942c33e709801785dd0fec0ecf5bfba3ddefd6a131c0a6e24fbe36caa92e528b9147e225fad32a20a5881b7a6ae79098a85693093e6589b692ebaf6e4ab0a5fffb994639a73c96850aa15f623c15b03505a8a589a15d05ec62f09474df9b79b55fe16d8ce8b58ad6ad7f64fc9ee97db3defec3fc1ce34905d6c620bc80393eb1ac88e83cb2d987fdf69a653a71277a48d58b3df272c694b7f9b22898cea0118758bf4ab0dc40eb98926c2eff088391e5c875a1ed9c7002a5aefcc732e811039db37c5c9acd51786d8340da2a374188f482d5dbe8c11abed34d92196e5220e68d02fbc818fde79af90cc1004d6ccb4f63aaa222366186f242595be8c82b37d1105d4f4e8afefab5b8737a7734cd6e238605f34c7f2bc42884deaa8e42d48cb912b783e9cdf2bc0728d86b87becf5e66a36886304767bac19114002dd0382b5ba77d34ed0073392ca39361f032e0cbccff04eb37d2d69007c0cdebdef95689394660ccff37ceb2eb79f279bdb9929584c8c1e2b34a457dd59285a24749cc3defb06b793d995b293041f7bf38abce1cac8e4f6e15a7408f9fdde5d3dd791f1f0901da41aa2bb3d1fa52d61d22dd39875957fda8fd96149ba3006eb1395cf20fd6ca5e1d7daf4a36e30ab8e0cf3df6f29825bf5f9c459c34b0e94f82bf36fb2d),
  (1119,0x1eaacb3ace84eb258142cc8585ebcbb40b109d37622dfa397dd0c0dec3453fe9f7dd971547002a5aec943aa0d667c7d4da04f1e4ae1294fe4f167bc61fe228fd0748388bb1cf95e0e5ed9613d51c7c1d01c1c1d4ac1c7fcdcb821f1dc96eff592dc7343a1b726325ae77f9130e63972378327fb344ecb41df7e288ba6f97cb6066f49728b5926f8e4f83be67fb78ebaa822b8f08aeb8e87b2ab74dfeb9efd113028b025e2372470026b66fadd03842f11a6efa1a4788c11731adba13ea346fbfe89ae44c172125669517f58e73ec161c37eb9c6b5b4a5dbe42314ae9fb323865a80a179d6fc7b0d86fd551c8d6c3a3e49f9b91fb4a1fc92ac86cd8624987041cadf434e48295fb0f2df4933fe5e178a7880b6cbfa87a3a4b0dbcf0f087c3c1b03d7ff347ba607dc224b7c9ae8061ea37f26b8d28413c3f6988bf698696bda77fbc9c52cf5ee698f6eb887274ff3e1d60825b63ce197e8d8fd12bcf1b3d8468893b3af042b1721b3c5cc3bce0857c627709f3dba28ac2258045273a3fb7580477f46d7c098be7b61bdf19430260d12c52f2cd63c84bebe4fe444d1dbfe4d1d8b6c6c452fb58e719fe3e8cd83863b1c228a6db2d12fb2d0c965a7fee57e2c732e00f93d8ca05c6f1b2e8cf6ffce54c79e66c455f45bf905df7737db912c7211f4e0f2599d8e49abc27d75e27ec1d4920a363c1b58d4f912bae19a69b29b19fd28a5a07dc98106b2c46a20418f93bcdc97b3b18b3c289fd50bafa84c068cf4f626f76a90b1a08bbb250b02e44ade0fcb54bf4450f8cd284f2c3ae76cf91045872fb18e295293898d8254a51cc720367fc9253ac731a6e4e626b795c309bdd6148e720e87f37d1e81dc7b5097e7d7e71e210707eb650e8873845beaf385de126231de7dbe93c159f14c02d6ddd45814314f728553b7e71f60677fdfac59bb80a193cfec9cd052b95048543c7e11ec9f3120db96625141b2cc0fda21930a7cc25d0a8b89bcae1f240fa18d074785b78cc2976012b0516b5de0038aa19aaafc16c65b7417df43fb1bcccd7dac6633cd54bdd201bc9907e2f0bba0f6020d3d799aad874112b37d058751556bb2b27f619d7d7bdd52cd18e11992eb6525e0e24efca88ade34d6905d2d76489545f62d13a0a119f235ab0c083de251f0f70f907e61e0edf5cf30006fe486a7a2d9e4de103599383cdab17ae57357d56149bc2f41e20cb2ce077a9a171ae6c6fb67e137d27d92dec948a5d174f75172f0aa9b0c500701589f2ae60190076f8ec4fd93f27bad587e166e637afb36abfc2f39eb1851a7bade7235ce6bbe5abd549245a12fe67b1523b5e8004e0abff2b5da6994f5995079e4697900aa0075a89e6a3474acc5f76414f21c9eea2a736a97ac91c440354ec4c7c59c34be9d16c16ae0d59dad5af3e4e58d276ff2b93d579ead4405f418dfbafb0fac4830d63120cf55f61dd4488f1381e4ec9a1681812ed1bfdd00755c9d4280739778deddef956c5fdba30b93599dabeebc87b71849f2b224fbe5a6e00b91e614),
  (969,0x27718ab223363c88203eea483e05d1cb9fda5d9be92d085dfc0702bc05fc15b4a2349d2fdfac270e5e17743f66408b47b11480b9de5fcce3ceedfe04d08b14bd0ff7738a69fbc5df44b62e05113b492ecb94e5323ea75536567a3f4a4ac4a2d99d2f5ed759ecbee9abb9b157f74fe002ae57d6e8e42d7ac30a46de0fadcfcf51f7d644f42b4310e664c4b33b44864efe5cb4c80b0ea858a3e84b91638fbc7485dbc702b62c8dd445e4d4f6b327633520d15f51e81dd5c6449d84c6d979a6ddc2d7f42553a48cc656ce9598726f71b4f8476c10462a1f0e81f02eb8bfe0e7151be032539f23431abdb19d627ae15974934336ac1893ed1f58f928cc710b703d85cafe4fb3eb97ca9bf92512983c21e4a193ff733c8f8740c718485a49cc65d310e190f00e669bd1ed706305c88f241443cf1403fecb0a2bfbc11d1445ecc275789391fbc39b49178401f5b9392bc23a3e465bcb665afec0b073113839961ec5fb43657d55960f8600c7cdf076feb2f37a50c37a065356cdf23cbf587593e6fe62a1878514dcf040d76970d0008bb8b9689d163564a178c02b7d1d95a14832f7d32da924c2dac923ade1ed5b7e5507d29452dc0cfec1a9b72963be870337bdd0c20a0ddd19f9afbbac96bea636654f4e2ace290a28808f53889e6a462ca18c19493be6728e2803e17aea78718e629deb724b885c0cb931079193858b8940b1459602ff8d34dfaa8b30f22060755556a33b3d799e5544940e3c2fbb7d19079b5ddf6126faf076faf125160ab556dcace785b1ca7b795c488727a7723ff601824cd5f77aa11a9653f9100e31ed0b0f8408e6069d5dd12fce076e0e1192d14f16239947a2c086d18cc0d71600131111fe217fcefdde5b908bba548a1e54a944fdefcf36b075c9e52cba7b70a57c05feb174f751763689858dfe711981f7664ab940ede6b3ab15e7d84abe9ccf2ec2e0a7c019fd83e0ac750168be423441953b7d1bdd18551cbba30461c1e572e43fb74253ebeea4e5762407739b4bad6697eb79de5c870deb32486c2a40fca5e13fa47f29bd32e4f79d3ef5c748f6255aede721d3ac6f3120d537b2d296a4b95fa5c23b6b5fdd83bf73637db391ae737e23f5edfa6f76a7ddb4a95fd5873f7300b746e15709807528706ab562f0f24f5bd297d757ff407fde34f749cb1a67b2d93909ffe56bb4d329bc0714400b5d057e6659ef76586b24576c058d08cafb447b25909dab0fc36f1a67724),
  (840,0x2f1ff572930fe6f8d14b1a2710eb07d3b81886b87c66a5826d4445fdd91c9eaa9d7045fc137e87b0d5c4587c312e52e83832ab6ac3f5e498eec71a2b8925d973801f88cf6f38366abe37dae0a619b075f05fe05a148dfa2deac0adc7549a62887f0484ad6988f68a85cac93c10e11832c3b843620c9d2ce3ff9c065874c39a9c7d3f2cf128f87c2896db6a4a9c7488c21a3d8cbed0065d0fc93eb392d7d4cc9bd802dcfa2ca2c7238980c4576208c7c809fe654174b90809b5062a9e1661fdadbccf8f230716c42c72a75c139039c3a44e11f7d9f0f655eddf8c42a06680d5e6b99c410046184b9bd17cd35e3711b2a82becf1c7057a258db81ba2fafbbd0dc6d15eaa2b4ec39e33346acb0cc294951b34194d2f0bb946324f02716d631225cf09acaa7b795cbecb3704ae9e6ccb18db994357dee2e710e70c8b512a3a9605fbcb517ee3a379f432f091a6038e64dee369c9491980e6a3dd782a3143d1a26b86fef8b901ef31b05c15b930dd0f11bb0925cb18cff3036849393de7ec9bc05c83e6aa9ba3d995bc1db12fba6ac000ac3561d0c3f0f7d0fd9df8d3e1e40fb437a51f812cb11280656fa17057e667c2498074ce6f7befd1102d9669bc5150c7f5d119215880b2a846a591c9e8dd547357082ad63c2bd55fff4ba0917f1d1e2da4413b05ed873c602b458abaa1329d3264dd2b2d0b95a2665cc443f24bd55963b0a81cfcdf3ac9f31764da41574d470a9a9d79be9e0f36bb574c962de00debccf2aa24949f2ddceb7040f82b03e30cf32e05eee8cb7d0fecefa25251aa397713415cadde78f9193ec5f2e448d1bd6fc87d78dc5948a9ebef1dc372b4295d8488cdba7b21d9860e48d8ccdc985003a2db16713db8298420e5bb30087d34075b58d83e22d73f776495c60851da398f4405fc9a6f236d788826fc6aafbbb540b1fe6a110fdb82beea2cbf62240ab171ada7d74f458b4bb0e70c1e33dbb94eafbc62c8c37ebc2d74b40555dbd3dcded7a51af9e2d947e1174f5bfb66ef097678efcd2f670cd6e06fd5798e3e1e032eb33c9a87542c5ae96b48003927af73cf5a24b8025b3e96b8a4fac1a24557e7a6),
  (978,0x3e8a7c3607cd5c9277702d2d929f46d4b1b8cfaf3c737b78b04e4aa248fb85f6f0e3e4617277cfb2a165e276b89480577fb9e0ca35ab0fd7b5635927bd13bc1f9e24b3832b7a51c2fcccf9eea7861566ad8adccb0c0d9d427fbbafbb6fb0b637006b01a8f3fe4e8ceec39e381b0ca791ac3155cce36518df01f5e4717c31de949d840835f65bb793ecefc5e2483fc8797de9741b452f68bc3a3c0634e0defe4dfca3246299b4a5fd0bc9a8143c3a6ebf455cb201cb3ceb8b8a3817eabcd44a2f5955343b7325814afb1ce246e9b90460bfc0474ac3c1553c2b61c23ae2c8ec57270b323f31de0abeeb637140a92d23b600a19b9575c32caeb8a55b398b1a74730138b893b8ce1a5499aa0beb017901e48b57195a8b29c2794ed880fbdec2c675e06ed2e06b6d2c5aac4e52ad4b4b8666c9d7e094586a6aa68684ce78d42b31c53095a80f711b77c7cf9b665bc926d64a60b89d3b9ff71edcb5dbc528e46951f472ef2de5dd8bb6aafccbaf5bd28d7c22d947e127f656d60ad6b7444623ec64629d784ba9da56880b53cd52cb11f59146537c93ebd4b1d42dc18cae3802e1f4986286b871816367b6a0cd0d119b01d73d87a2d0933f3fe7d7c934367863cb2c9ccb89f9f9328987264d95e3a9faf6658c75fbe0a83ee52e036d6f88f17b82de342e0fc96bb8ba54c0bd7f6609846e95b4505aef2bb0db8bdc4f740baa39d7aa874312ff6983eafc5412f972136c8a0069a2679b988549a1628b7435be87f66f978460687f45ae205f848510df13de31ca90565bd6fee9abcebd6a7a2c5c6d47baf022e147f5817f0023cd1892ee774a9468a3608c073492128ea7cb2189b92e4ff5cfcff1499592160bbd277833f3df3fefb9661df1ba2b6b3fb5e94958756c7c96cce97af6ba8aba7adf9a6ef081738ccc14def7e69eb523e72648388942e9951d1ac2f6eb53cfaea37b9ea78b22666d95b9022827318592d7d4d2ced342ce8bf280f2d05e0937a544c6130a68528e6a7779796be44003ef756591424ebf2cdb185e1778b7d12f6ee68f675e19c453a8e78e5545d0d7c2e896b8befc9bf7bfb1ad84c0c8934900210afb2fad05f4afb004ac9bdd45e73d1003ae2c869bf5e0e9d5e24002e4ec4eee13dafee9dbc6f0437e9dcf52f3869754b3d17cf43e1d032242d234625664ec4a67200e33d5794eac0bfba167baf3ccdc81a30909ba56487542c5ae775eaacb2ea240aa1fbef8b9296ac4d5),
  (1109,0x237c4d6d265fec57dd798f3bbe3e067a4fb3acd266ceb8861fb234d4b743325dede56e8ae35cfb1be9dea763b9a803e09bc16e8dc159dd11056571ae0656136706fdafed9fc1c0efabeee4ba2229da12e6c4dd1c85809cf82a5dbc2eb73f3d0b02e15e89e856862c63e1a0e26e6893737f2e5123fc89724f6e3cb1941e90b9a5157c424d67ffd54f06fdba588cd81794bd7dd51d7e9d3dbc6ae3dde297a09bbf426fe90e30b73c9a9ed664ec66a6159698e61562a697b6e4a468d6c083b927f46841a5442563c491c957f0dbbf148ae16b64312b9d9df60c4f6243e2ac9afbbac96bea637ca8b5b79f03ebc4561124b00ae38b3489961b0f01cff90e56fdd21118a89e62f908c59529cd41aa7432b9ebb7f22d2bff4e3eb89566ff0262af06750f1d0b890d0a32423fc52e391f0a1063e6f921693144a220f816394c93ebc44334d912217a080a7c37a32b6a8b0eb2ad69345b0c778a01ff658808da13ab02fe2e82e5fc8e475a2020fadc9cbaac3a3e4615d86137a2e92c2904262587b1d6fa129f5f55f70bbc7f036a6218d8103170d3264fc6864a46b874814e7af6e8cb561f25b3546d0d0c32c779beea090cb936942095ea545de4d064197065ca990161d2d622f0bba172e6325ac9817468b82a88d9f4b3ab4accd08d4b05979a6f75ca88484b71c8f242910251e6a42b7309c5189e8025f7735eb76592e1522de579950656fa239f5f458a29a888bc134d37197136b3206e256517511c8d4c7370d401d52aadbb783e5914f056c8840592a30e69f4371f8928b72894d3134fae5d12fb99586c315d9655817252de47a87c9b0f9bd6fc8a6f0812dc9d47c9c9ef7e66d662f4a9821c63301d84f6c2a46b558145a8930f07e7f238d6259cc63337d3173255d45fb12be7d9927cfae866a36f614b16dedb91ffcce4f7664a578c41fd834fb27cce9b3549d94e17ce07df467383cdbc06de4a6fdeff510b81db9b07ec1e4a7e8549cae45c8785f25c8c9f62bdcec27b467578e9586f272e8db0d37dae8e5df840d6697eb786ccb0a30733ccb4036fa338e15b974f7b9392b0900a5abf7d06366e6d996e33dbb916d02ffe055f5ee79cf449f2c172f9b181a7bcfdfb78083560485434ae7b32b79c83c3f0dba0a4f56a71ee88107b05be6814e9a6df43fb0d833bf868a7bb7bf76e284be9c49bc2a1e75bc5f6124aa7d000ab6ee83d8753d6f4a2ac6afe50d6e87ecdf9b7d84d6d60962efaeb737bde948793757e68244c7a2de4fb2ddae836c31dabaf5b11f023400b2cd19306ded14fe5abfe9c927b1feadec26be9a11c1d7c1bb347fb06445000e74d7ba56611750b16bb2df92d6a266aa240382ceebdb858e3e9223fe5bd9149f5f326f71b4fc792006886fdd45a7ad952bf96cb271c40077d0bebeef2b448aafc2f5add382f551698fa4890ba13869ea7edd695a20719c99c802da2c),
  (947,0x53a0e57df1b70fea854cf1a875fa73255d13437759805313250b0207b1bf11f211bae1967584cf87aeb2b102b2f1c6b98c23a24d1686377628eede27665f218c6a4fdfa8f028bf750cb08064b15d651f8f8daa229f14e7c24b4384e7f25e17df19438fda0a97c6788eb81652a557fc859ca4b5bac716b61944ac1537171911b4f44524ed868107ceb2e6e1bcdc97db50f3e670ff9439c52f2034a2fd6672048b907cd50fd11a521bde1459340c8f30cb912b79cce51609c95e1393ecf9d0c52f7d1bb74b17a81794bb6886bea23c56e48985a1daec4b02aa456057500f93ed33068a14969d8165e020a815f5e153ab47bc10399ccd91c43a08832543e8bd704d66e51e02c48b7b073031e7183a30f944e0a91d76808b3a4159dd1be51cc5a1083c953cdecb4a5008b983f0096674b92d9b7d96fbb07d888a09f21e7fe80968d029d34dbc26c4de157054b9ae98ea5a2c0752dd241c479e79243dc75af1325f4b68911524c383bfcb5102be8955c620bfabe1cf0c2cd2ce563dd27878542fc6b393d89fd91dd8c8592417d25fe13d3a4009c5cbd783f31e242b5660c29feaebd55d18244bf926d04970607cebe3a7f6e5164b856881f2de4166f9a5ebc3661bbb0bfaa49955de5eb7e439b0d70c269f08eeebf9b9592b188f63096564ef9bc8dca76c59a3d2c624088a0590fff5232c53564ea00d531ea3fddcd6b3605a55807faa10c7337a427a73d157bfdef7f74b51cf1b4afaaa390bb21d6771429fb3e4e0addf4df1ecaa637ebccd53f1204b9f843d47fb6534bed6badf44a7d15fdd1e0e33d3b9c75e47101b7a629ebaf181b3a8947c22466dd9f6a1542dad80d8c38d26e00e7b6eb5605a7f775e1c93dd4529d44800ef5b759ba727bce926ae01470a76e81c159ee6de25f69bd5bd93d61221516449864dfd5bc5f61246730aa7dd6f1d66537b5e946ba3c071c2126005e1efa7359d206ded164131d4b02ff9b737a2f9663f132bfaae6beb559d41760b277c3d138edbe9d174f55f7d051fe554335f77592d7d4d2fe3a6a1e3a445f5cd5fc9e2c4f1bfbda24574d8c52f948e408f7179cda2803e0e30a0cc1c45f4171e4917f035512297845ed342d6d5fd02ea3e0c5a7aacdf2bbe041f5bfb0e6e3dd7a4afbdf915e12fecc26f6ee46b4932fe40f34debdcb33702f38e6f5c27d5d00033dd798fae925dc0666ff124ca5e637e),
  (1140,0x7b7004f8e78bffec1e6de479ec48d375945f0a442543973fd36d26f1e4cfe6fadd0fecb6d1505455100f83fb1ecc8fff79be2f0bba1706a0e8f3a46508330b319f4bf8fd1064a857061684107dbb999583840caae7ef4aec200419bdd79a6af925d9c82eddf689a4bafd09ca6a54f8c55fb40ff81b3d381fd6c1ffa4b5302c1d3f970fff79c405bec436b1494db15b56fe69eb1699fdd74be8fc29378707f0f901212f11dbba4fb25813ad01166f53d9694b5a0337406be0bbe516c8cabed7a5274ca1e097be543e2674b91582212763efc68b65503d8f4e679717a47532502effdcc6e1297935f0bb2861eced263ba8804c5be051fc70cd43c74c34e1d0422274742dc71d82e8b616a7bab2c929c7c3f64be43157f4f9b35f775a5688d0eb8f70d705e09eaaad77fa8bd177f39927d7542352c9f613494c28019a93f784360d082e0f36956215a0818e92045f7705e894bc18bd754d40f9a0d1945185e4d4f78f45352868ea8568532c25f267c842c44de37fb7fbafbbafb448aafdb37313d4537ddc3e06229122e0a3468c4afcf7aa9392acc627741ba9f65d6f39ba48382b9bd3d1b57fc6837c7a7d870457113d09cabdcf637e2ce763906ad718d6e8dc15a7af1c30190e08fbcdc951c5a31ceb1610c67f61ab6fbb0d10fc1389aa6660a6064e31750adc82d93b707379cc639614d589abdd2b308b2244c9c88bc6f27ed66518f5ee16292a8c77a5afa9a5e4ce968a4faddc9bdc6d38b97b73f1bffe21627dbbffd6af5866c0cc307bb4d8ea14efe1288a1f8928304bcc94e6cc24f5bb2c3780c6265510161d50b16b97dad7415b9b5619e558061ce895efcd5009c2acb3599463f0b4b2b48d1895993b173b15e16658c5ba25c91484f6c2a0aa1f76b04bebc755e3e58cfdd7698cf1cc4cdfbafbc47a8204edfb2a4bc1524eddebc27706cc7ad8161cdb1d13038bab3543e4d61ad60027b16f3937bdd1c85817230a9f9b92e41f056977135c8025e4687314dbcd05ce6be46014a9bcd42b6d43496beea294ee8c124911da26861afc53fee80ec57b803e4565207c7c2a06b5b96c40e429138a29d6560e5a939dd02058abdba86c678c943640c4c6eb86b57fa4ec152ebc6437ebc1c38f873875de2c3c55611215472d0b2e4d66e52e48d1b33d669ecd74f459331c1a860135f0460158e18067016245b7e25f63215ce8c4265092f9162730aa7dcf08aaa540f0dff7974e85784add2a4d8d76733133a0b60a212bd818a9d9edc2e7d664bdd160751be1086d7f893d4312d5230568a49dbc60e5d8ae6ff3c340744d029d34dbe81c1e1dc18ed16c3c5a0387efd000c8cab7b00037d7b90e007505d701acf5ef64de83461a06b89c01e0b37a4b907ccb74b149005bc759964df204782f393d17493570460dbc9ece5382acc6c137eddec9eb0d0187ce0acee849b3545c95cd57d785cff23dc59746c01f458a1e5c24a003026f5517ad6893600e129f724),
  (945,0xbe446f08da6240a41cf8e55e10cd07dd722c11061af6ef4308b83f77d3b1c8d6c35c3f8dde30cf5f75f4c4811537781128b7721ac9037788d86b87caba11ec38bddd0d0659e04be053c1e2a37449c8fb11637e78b82724239f9b91f27b07806ec0e0a5784747c9d5bc3f655cf290776b09ea4fa7624eaf48faa13bb7a0dca59317f68c2ce06532ffb248a027b190d2217f13db7ec5418be34844e38032b3e95c225897be96b14c2b545f94fe04593757dd79673d40d7c9a7959f6b08ac04be1f0e21523b8adad2c38eb10feb523998b1c50c4295beab356185e4d8587af8daa174f5e91b0c420c8ff5c8c75b0cfeae1ca88c2ae97108019fbd43a5885239123a4f1b15e6f87c80f7d298337c81b7b37f091c07b5f8e0e06a517cd60834f5bc2937e105c27f32707e24a3fcc2a9f714ccad6b75368c6564e318db0e81cbc89d1c019344f79209c24293db85c758d2fe97dab3405002c224f0e8229c34b058d4fac0fa3451e9697c0c5b89b8e777ab0ebcdf2cb4e36c8c164607f2c9f9e561f6914bdd7d8778685d3aaeebad110f4545e48f902930cf5e6799724006a5c9df07e3f9d55ee6619b8928302c9e98a7ec67495fdfd162d0e303d966880b12134158687e75e06ddd074f72046c3bf4ee696f1b8a2ec734d5d78c26f55e4b8f87bc77529ac5293ca51f41c08d235c4ce97233df0a9f5d1719c77cb0cb3dc451c88324b1e710b8c4b7bdbd57df52fbaf230dfaf0a53a46896bf73b6fbd6f4a5af108b793ec76dd0fd8ce6fe628f670fbf5805bf8039f99387079b651f87ec59eeb065e1ce39fb259c5141aff8183817bba779261db564f34c10c67a324bdcee6b34df459f22703efa47df0a5ea99d0c497b7d299b6262c10e7d93e65f06a37961b029495004916175c8ce727bdfdd102fb65b7a0c6fcd90217615145351117fcce7d7d116bc492936056dd4c353e79bd6fec3ebc4f06fdefefad7de3b97d6a69a39361420d9065ba7c92f6a15881c6928e8f3bcc73a66f750660cc1cb61fcdf258a468cb25afa98d9950656fa6c3149f5f326f71b4ff75f7719a24557edbe3880b2a846a594c5e4d4f6b32763353edccd5af45f66112dbf474893302f236ad0caa893fd01d1afdf465be87f65b9f623355072d11a1731aa8dae95921d50b16bad060d5f3543c1f3fd892e07e3eabe1bbb3d55967d65ff9c5e1e4dc727bab2c36892ec83848f60c5e17742ff740016ac4dc01f232929004ac),
  (1219,0xf10d7e88932db37d3bff83da9c7ea8d92b5ab7c3374367c12ad398e13e727bde148e0ae20f5f09620fd9b70028f206ded147d91115149089d43480f10ed0f9f64b77188fd7223b0545c593be927cb62a5d8ea4be0910ff2e319ec967f420c53aed6b82abab0db1cc9865726f3e1e3d3855b5f3d9df4d6c2f9e25488787972723e1aa1ddab4ae087f621ddc97847b1bf19fc0606f7572b8704a1be3599382acdbec6e9da878a8dddd029253ff3ccfac110dc8ed943852f14808dfd441811bffd390098d80fbcc35bc82bf3646aa08dfd20a1c6a7cf3023093bc22152df42e0f05cac723ea2dcac271d6652fed596370303df0f37e25ebdab33b532686256227e0bdf14f8d8236d0d45f3b71b81b2e3be36b5d06aee9d89c89b07c4a40230e37e059ef7a51db683491a84378b7c6a7c55642788e9e564165f6fe9d16ca026e8eb7d204083279fc9e8ec635c012f0eb3201cb3cd2d6d57f372e8a73e1620c39364c7f21cb3884961d8a2f837bf53b482bda2b3cfec94a057bbaf66b8ccb028fb05502242bdefec3eb0d70f8c289f18abef7e137e1c738bb8b819317a36f64dd858842ef2e142c3273be7c166f49720f9aaa4b693002f091cf897b8472ee8f91972024b6de6fb2d944bdf5908237c441c6364bc707c5399686883b0caa9f1bfa4e9c5f67fe4b45dc0a2f8a2bfaf869c3c7713004eaafffa0edd2c60181794bd7dd646c124f2b18efbb8493fb25f11023171a6beeeb552236654176d59262dd3ff5d575a311e0d96eb73c9bb97832a117ace923fc86b452ccd19ba0626ad04c9a375fec5af596e2867b8881eb136b1436a1cd4d7ba56478b2212328b7503913058628d43913a1c8755440587542c5af64621f4f4334738e54188b6b804e115ab112bac441d4d3254a46a7b696bea6637f5ac12a619d7351d141b680160a7457fe38fc393039bfd8b362762835f56d952ab64b1ec273a566197060f36cb8f206e13597403705f439f0e558c923fcc9ca961c93ebaa11a964fabd11290231313f75f7795a24557e16d67223612a0cfe64fc16943580461de4527d6ee4dee369c5275f5e0f9e11115f0739a98bc9a9fb670b6f672792b1efa97de3e88b5048c33a0d5a8b927e6f9be93ec961f5398553ee0e8870096a48132bf9251ec560bf43152cad234625664ec5c11706ac844c8f823e561e3633b7d0fecdf2f0f09edc2d3ac3dc364dc6d10a56947c6136fc8af5e634181f27f74bc33d8dd9eaacb3e71ffc69819861b44809f9bbadb2cd0addab2727adc9c95e132984e52b6e93c1947b2ae3050ed879d1d29ac2ceafd15f61db6590b00fb6ac62e679d6f4bddd29ca7270e7ccbfc666339a87981465be5563124344883d8e6fa5c5c9deb5731e5714f1039b0358d4518dc020d5bf2baa4416c3a4b3041f75f61ea83f988ba8d1458c3337aaa1308f8bede1fd89fad007e7e1ce45eb17045293d02f2596f27d96ede5b2e9eeac95deac1ad6e948f6736e96d20520075957d4f7bb250b817da14832ab6f32c11c95e8ceea222f677e49ebccd5f0d0aa96da7a8bc251270005ab0fc24e62005ba0a4f758526f8939464cce25579be1f24707ef99e8b67997e465c1f8bc2ee87ec387d3937b225e46faa8a9ed449c8e47599c937a41cf8e5fc800dc8b8a4),
  (1511,0x7af0547b20f21309b5f9e1d3c2b376fa339dbe87f60f82b1764605b3cdaccd5ff6e8cacec2a84fe69785de36cd55019a13773f4eaa6bb78b720df0efbe2a97357fe8a17e8041fce0acde223e383054cedbb9c7f9cc9af3749f3b0e2887fba28d83e5fa05dd65662a0349ed3665415f2e4d64c17d8cd7cd56b31bbaca6d6600f82a5f2416de1af966b878edd8ee5a7ce5871ce9f6f7258c6987c451f0b6c5079b561fdade52fabb3d5bdfb790a214706123e2647462cc644591e62c887b0ea7bb53ed5a5477cfd901cef29394b7a4b9359b9e960e0abe970cd7c9493e3d3bd93f81206f9f206defa0e46b6150f3ade2fb0922d0a1dc65c17b7158cbb8b562f0abef7472172670093dc5d864a15de6580dfaacfd14d09db062e664fdb899a2257c93eb58e90c08347f81392622f14b0b06ce712f87f92530e8b4b43da15fa32e30fca52fbfe21c8cc3443da0fbf4e466447fbc5c683fdb2a4de951af85bbd2346aa11a964fb1bef2e097a5649ed664ec78bfeb344aeb964065b7d4cf14b5fdbdeb293cf9fb448ae9b1a95f262ab50e6186cf0ee56de1fd89e38ba98d664e02621404c314397afdf0852786af84971f0cb8e69e1b97af0051bfb8d3ccf4236f501d0147f9be47db64f15bf7c9a914bc32fb5b2cf83507831f0f1be3248dac30d36b0eec4e791f20b5724a1f17b7151bd6561dc1ce9cd0fb6c47fe23be73449e0e6af5a5f0736fe693b5e8c709cab9bf718758ec2d4a6a256e57f75cafe9b706a7b696b8febb7d1e439ae2199607c546fe84151784ae663730dbf1a331830d63afcc44abe1ac5a26444b058f16eacea060e4887362a7612a0cfcef7c476ae9833b16f66fa0a9e5e68d1977b53040afa839cfe91c757dcc82c37d298649c9864de1e5cb225d85f92216c49844e6eeb9fa13896d035f0441a52bc1297bbba4f06526ccad1b82238a71d16c5be9c94616ca271ce7e7b3fb37e65f4f11d701561d0baa0ab1e39c921432a5eef43a00f9fc1713c11038b67f0e722c937bad50b08e9b79bec7755c3b60b9124fafbad01c624e51933bceb8f9c53bc42c3b893d5592bba3247be0addf4df0e0f0018e40f40b2f125d5736a3b37dd80bfd8e430e391c81de61ade6cce0939286b6864ef6ff55374488fad896fe6be515a8c52f699cbb848ffb0c5023cfda3bfcaecf18c3a0b1609c02db24494a18d46150fc9d0f0ae25a72ce4eaf3fb2cc1e3d42ea981fdbe86832b3b6594c0c4ec2650dfaed953af0b788fc24d6b6e4bf3cf61a511b2747c679740de393e5870bec4a8b5d0652a50720467ee97deb4d14a7e89bd01f34d1208a164921315885b0e2f2ede8fb383f774ecf751ab0dd6f981dba7d96ede53e2b536d177d0b81d89c1c109c0cf763df52f3c608ba2ba03da892e395d01621a6b3dee4e4a2f9f9b91f867d9504dedcc94afa302f60ff32f83c587c22eaec77179cf58d6c9915756edca516fa1f46035684eae0a3b9bf9bb8ac73cd2a4cd1ec5eddf2fdede79b0edd2f2bf4bc01cd50faf0b4edd20f8bfc979f2b03ee6e4c6367f7f425ac9c1b3a8bbf85be5e1efc69f536cb1826a03051b0a147cf7e97ac5be9d16ceee68e911f97b19dbfcdbdd5ca18112534acb6202cd6fabb514a35d1203da2db7b7a52bddd66f509e0b981ed34639ea7f09ff0be94295fc67aba02b00a3afecc2d4747cac8e8fd5790f6f2b8a5659ebc1cb8b8377c27f53d545175e5716ab500d0d1b520c1a6fc8a8643849fe866b37c3e4043ee7ce31133bb785f311db2a82e0bb6fc6abeea28a6c240069da806f7bd28db0dd0a5badf43f65b26fec012cdbec26e93271d6652fbc6f916156fb3286ebbe16640e750cdeab4a23d13747ec33b4dc52b7d2da4ae201c057e666b73821bfa768165de560e5640012074a2d179b0fa69da00b9a4e4f75852383c2952e49871030aa5369003ac3664e0b5b760b2a2cf4f15c9fb4b7c9ae9d20e22ed38e0b2fd7149e7f65ebccf26e24a4ba8a09f0cf64befc4bd7b56c9e202c592d7d4ccf3d7ddee3aa162d7256),
  (1081,0x3418d683ef37c94a8bfd157161cc8df7c2cdf43f6124376b44c9d58653880440a22ef57eddc4cbe82f6ac9c47d89cec1f9702f58e384768b424c0ef87c1e3799d1f2234a2c51b8255a11ea4d64127daf8040bfbf6b6193be405b627d028f0708a0242d1c9b0a142dd12722a7fdb71dc657889cdc1716e8df9cd69874b8d6bc23093e69760a73404cf8aa16bd93857dd46c3207bec1be2861c158d8b21df01f3abee2a7c6125346978888c3043e22d3143578912372b02592fcc76f2d8219be096fc262764de8ee2be30b0307c0b2f3c61cd5189a9f0e70d64534c5cab5b4625c33cade436f66e13a8697706488ab82856f1ae7726093bb793d8cede0c4d401f47208dc30d8600e78b58f7d849acff987aff2c0cd3708832e52bb4020fefb5d10f613b6ce770c00b12158178a5d05bb65b7897ae557056628f6d7113e9537eb7472ee7970b363eb95b783fcf47f655ca7b814a21f06df465ba0705d85aaf3e7fa062c9bf160b7aa179b0f37fe48f90f9ff793bea16acc6c67a125508b054b617e449db670d2cf7d4723014be54b2b6236fc588d8fa14acc4aa3c2fb79b72737a3fade2b2e853619bb120b1c4bdae6e0caeb27cc6cd5505a369f8ff3992d4f64cc8758e3587617d0a022e4a1726b32feb99fd1ccbc1797263f35c763da88158bebeaa4d1b802779527a72e2c13953a394e52a9507d6feea7612a1579be75975b2e758974fe7e4344897db117a26ea7a2c68e185e5c9d5bc3f654750c28ad02bfe54d3b3f3f4b7d660a0abf0749a149ebc2f39e891d22a4c8dca49cbfbe7e52fc231d6f35ee28e4a41899d8738729a6fd162cbf775e18a9a236c2342f2e4ee5e1778db354f0337bab2c37a51f3ca7b79aed587ebcfb09cf574fcc324afe777815257f9aab4d67aab2cfce5feb37d0456306d5e895c4940aa94daa4fec18d5fabcd37ddb9a6ac1605bdbb283de4d75620dced209e9143752289208b0df91be0e223fc9bf7bf2b0fe7022131c82a1f5d236d0112d49e0dbd467f848c0deb3872394277788e5222280073a698dd67a05eb3a5c2ae3e1023e3d9d9568db5d9096af95dca6e00e7b6ff50cf36c2041b3168ce0f36badf43a1a88073b4f9d511552f9c2e79b27e6f8d366e4bc2068ea5a109c9edc2caef10a5c869525690074ae954c67745d1c607e4341a8248ad1245be0ca9dbe87f60f82b074ecf7b9394bee19fd924720b304ab0f78e92e9ebcc9571022779ca1f37c893c2a98c48abe6cff32a0af9720f4812c89bb9fa75535dbc5b82cf75f7cba8925270583b3ba327d97640be4d9af9aae526ddd61468deb7659778241a0cb2ccacd37bdd1c85b81a20f366ade779721c2e9eaa2943e140316bf90125275abeea2946d12004b4a996c2c32016ced4),
  (1040,0x51d87c48a561c048a3854de253b103c4c47b61ee1adb2d4669e2b9297afb06ea7e418776f3e2057a683e7f2898462fb0f787d1b78aa9e5e8f8abba32155a18f9acf86b389612823e507bc9aeac41b9ded74fd8a4ac3c4157c073b70b95cb90fda6e28cea8a87a234bc8ce2d5ad4825d326ee7e9d54d73e8062a32c43753ab1509ecac3adf446b9b4161a2e2f2e4eade1fb2a24d0560a172e83809932650e1d64f9b7d99639fb6883eb0ad07900d2d9afefabd98df9b78b71612fc3e59fef2bbeac5bcdd27645d8be0179067c30c5751003e422fb8c94714fd3b70152bf37dbfa9ed7a51d80ba7583f61763c581958014c37e8be59eb943823f30df16965925285f085d5be86aebdc942b58d86b5858e699b6ca19356b2c4562c45075b03159b704e9051881ca49628ba412fdeb128c37338c580db1de3a74fc61e29b10818f9792e7736a44047d9606346f845ae3a86cfa2ef563d2c5df4ea25ad064879b43749b19d56da058dc5a28b9921b0314bc051d16349b0dcbd8d75a0d7dff73f15df4563cc38646863cb90176431f26d4b38e07963a3643d6e34348e2e0cade65417413e44ad13e60544626f813c45df44810225d68802096ce555a98159fd89394979afe7797431c1ffe385c8a184a96c17b5c8e13e492cc53961d07247ac6398e3f880b5ca35784edf9aed227b09f6e359beaf32fcf0e0adc98d86be0d69766fa1b9c1e6d96d9aa366efd15a84724f908a7508879859b1447c4e452e497dd86c646e473626b0639c9851745f3d2e8783ac3c487bb03c6041069eabeea761303bf466bed847216de11dd1c883cd4d2e43b9e87c4c734ebc620102e7f956efd37673e49fcc27f848e9821c9cb530b69f141f2d5211638972da3c724d9df45a51fc73706544177bcd527254582958468334194ddc58847c159382fcf86165e266762e8c8c47fbc0ea973e00fb70b33b0811ca6f26960925e448014ee66cd837b2d292b84c89f65b2f5ed741766f76e699a8911ac4ee55b57d3b98ee8d5fe44bb2974736411c6fe03a44038cf7ba3977c4897afb3ebbe774df44bd45c8910ff90555f185965054b80ff5adc0247a57dd4528df17fe72829703e38e201ced726ef55169b4982ff973311601886ebd0cdc357ff7d19599af2f8e3e4d7a9a6c884a910a9aca2e4dab27b78d02b7615427f2214fb09359ebcb68228e77a6457f973ae604caeedd0fecefa37ce4f756586c5a1d6faa3cb4afb27832922f2a0bc2ef11f20f37dee4d0e22ff4c6057db99e6d260afedf150bf15191b4d3b40016ac3f5dec285864809769e69bdd7dd52e925d572b4b869d7aeee8c82ae939c5750b0e65cd90566fa731401a5ffade0d2d34800d),
  (1170,0x55b14f131e1ebfae0d2b8388073b5d1141b7c1377b7271c678e1e952f07d071ebe4a4afcf349ab0ed554ded79432fb71fdc39471ea0e97ebfd424dd648582ef43ef05cee2aed2652769dd15eb859c48740622b9d6b27fb3ffad5c717ffea8c53587a83511f1af72424b87a412f993b76acc6fcdba55b70ebe46dc5ce09678fe4fb1237c531e55a808895a3a801c09333c0bf7bee9c9373a645624724fcfcfdd3862655a5876e0aa8cbc7832dff6271cb19fc72c69c72c12d147b7980b9ab5f45b3d818a2df47e37e233107d6a46977952f14b6b1d7dd692af76ef2b3d4232f4b922fcbb37d0d04577c3bc8353ff7dc75bec1e38173fc89252728cfafa00e0a1742f0bdf09f57a7d68d62472ef968369ee9478f9185c9ed99bfac5f624e629532adef832e419cfe0b4b887af10f6640d236c51eae1f75a815637a8f26879f9ff32f951a189a43afb33d431cde383df6c56789eea76c9b9b44316a310c714676cdf1276f9f9fe34ebac95358bd0fed4d21f30b8b66abdf95c37e69da8419039fbaa387aa8e3681d1f6ddce3e8f326bcdd0d37a2c54eef2b896d66fdb85afae88e15990cb1bb1c7de3a34ac1f22f03b3388a686ae9315436390e9a61d206fac8013fba7e7fb1b9c422cd6e9b7a0367d78f3f8a46e43f0c74fef7dc61c0d9e04ff666fd549cad87b867ecd7de454dc89ba0db07d98ebf56f64f586011720a92b3d995bc75994ded7a52d2fcac9dd2d0a0de0a0edf5bd28ba88d4645f28aa2de779b7d84f972c00eb15fc6a83035b8963154adff2bcaaebc8b99cdeddc971fce0447674a30b3bdc70b3b216a1530b1b4f46c244ee3d61b829819bcd4a819d8408c038b4e8659568c82e5d0e0ca9dbe87f60f82b71823443f38757c43786867f17d113e644e8e00a8db320375ffae1f9523057a2f92eac16e43979137aafbabe0ba0cad75684ba8e5c886ea8d3f27b3cba0e43e03a1354ba887882e77ba5c942f5f412bd032358eba13227799c3e5166da03e78ca9be620f5a11a905e1778939afe89584914c575add193fa4c3bb7929beaacb36f0881f252d587c898cf0cf2a1518e65cebf755a84558031a11046c219bbcae20e28883cbafb8604c6eecf55179fd9e321a6fdd49a3787218254293a03e9dcd3570a50612c24943d64944ed2066313773f4dda6bb78a42e9ef7e69cb4488f9956ae350af31f58d5fd2c99000491681644fd031003926f84ae3a4209abd2e53be43e87b27cc5f7d0f1008ced8ff2b7f20aabe3a83868e6eea8e4facc27868f9c3075de0e64bff5bc9ec1f6fa221c3f6f0dbbe96faccb799526f4803ea55a3957351f67ab065c82c06af40693aba41e6d777d99100ff4d07cfe51308c5f61f9f391ec2964900aa9992d0b59be8c854893049deb282a27364159bf11f26c12bb1f283de4efab106ef8107d7992ae3a15b26dc96b94b84dd85509fcb93ab787ecab547d8034ec6f75f751a491d2473facc8c4d66fadd03836fbe891ac),
  (1204,0x1eea2cc3fbc1b59344e83515ac385283c806f6ac77fc7ab1dffef4a3f58bcb92d9b7d84e5e5068c4526918605f83da371a2c06ab3d135f50aed703ff62406e4249c6929b51de19245a1d60d0f7651ad5b3eb37ddbdfb79bc374a5d25eaa007f8056b74deb0de117c07553acb65ebdaeb36f8c8dfbdf32e3ad389708ddc0456dacdfaaf25f5ad4652daf20264d734839c42310585ff86cc32ddf0026bdca7c2821e28123aba2e97aed85f3018bebaaa38034ed7e490688ead1bd317367d2d2b44191f045f2abcf9fd31f4d7c131e237b7bdc087c5018a13d0d1d396458974b2b8c283ef96a1fecc17f6453e895933597c6d3914b2244edae74aaa258ec276f0e6dc30c627c17442ae5445a7f3df3fefb7b30ef8dd1e1f9d2e2bdebf3f7dd466ae0f3d53989c237c5fcf87ffce4f1b4fb8d485377fc70eaf80b461c6256c85f9d0f2163f3c471bef0f5b0bc9b5c1cc9d8cf2a968a6ed02296de75706a9572562372ef4cf798334466a142f7c77dbaecfc5eea612405fb75a5c052f225cb4df16efdbe2d8a647ec2175a0430e3f5ca49c00be050968afeb18998c5d8709dec598c56dc58c2e259af9aaf66377594fb0e22ac36eff5beb32de6557d175d6008f9e7ac599d443e1028ea64b8591274fe647984b5893074892d00066d2e967a9e4336f81b78793c669ff0f32729c5a03621e036187c795cc5ba37d3d16d745dc3a522271711dc22b945b0bf8d0ff4c3cc6642233ef2cef3b0bfcf399328c4cbb017aa149484ae29eab536105eee8c9f64fe3061bfd5b0b9e3e4ee6ca585f2e4ae9e6f45999c3106b05cbe316fff97462dfe8b302c2777b87f763a365f6369f0a82096b1ce770ed726ef55f756b125f3d833ac9f5054530d0f9b0d10d2761929568380e788a23d83036ac3f5e7d990240f68f43251e887cc0b606b7b8775beba98f2e198fe702cae4138e0a17fe498d11430f6c3123b92d5ee485b453e14644b4b90b2145c1290132e256c3cc542f82b7c15a4495ab8b547e7fdf74a4cefb91aa1ed407376a39aa48cb0ca7f13f3f265130e4c9b2bcee38546931f2fcfaf85afa458488be41fae7c523725618e9fc6c5358648c81af9a305fc2c7f4b50ca2beb320e893259facc6acb35a2450cfa96c832b799505d07d7852eea24096bf7d9bf35f105d5cd845e9312e20fc0629efac9636c5e93ed454a2561503a46f7738fa23135e6eb99039f341f3fbcbf08c5f6845273309fe00a4556b02d71fc903c9be41557c5a25a6f13678eae10c29941cda784ad3c2e75b790d0b7c6a3a2b8739b1a3ffb0d0654a9127e7fcfa768d0dde18f2cbce12f8be7e7fb13bea861676ca34393d7b90f70c102a69d483a5898cccacb7792a88de983e0985dbf406afd73f3fc526eb242c177a1f78138fc55da4ca4ed3ba2bd6d732a87cbb7dd2b2b33b74bc0d2cedbe7f9e4d5edbbd4703b8bf3cdd880a53e57a5fa2c51f7791c40afaa9394bef1979b8cf5e0e4ab09001658dcbf7b5e9495982af33b6f11faf6cbafadf9a66c3151a59d13a9ef7e698f840835a5a88073b1892ce00e7364803927b773d4b4497709f733dd71c51b),
  (1195,0x1eeb71638419381a9296f6fd6358dbc9c551c01a76bf42a74f11756b63e3d8011744bc921eda541e29a3c1aa0f0fa56bbd151562b522d1a52f1028efb067593e662fd0d78787c160f1c1903444ab1137a8da7c517f7c7c9b8d34097d7741f37b7cb53012e8b14286b03c336af34bc1cc97fef5e66ad68a98f13394c5e1778bda9cd87f88938144212bb76be7e7fcf062655585db8246f0a7a240338ae4f39eb9a6cbd84c9e7fca993effd5a64fbff66a6e2057b80e6ce25ca35131cf13fb1cb19c82038d28f9d72c85804bdfec8af753f5f7e4fc5370e68ed02bf9023de942a38f049b91c78784652dcc808374d2ad761c4cf1b25a2b748029f03f2769916027234f2c2718bb42e51c331f0811ca1d932d0be295e19b499ca7743d61bbbeaacb3f30bdd60d6e87f60fec3d3c45dd443b78a1265a1a5761f1285902a9d9af9aaf66377594f71c320ebe37fa18382a4544c528bb089066cbef3182e4f60afcccf8dead6618ad90049fe02396d2d4ba221feebcbec92aacc67751603645a46f58a9c139b1d9869ec53ee19f28ba48cce338e43bdda62ef4d4e05a59f2cff79359dd89bae640247a0f9f94bf08dd5bccbc935ae265789081cafad9c6a8391f0e150b49fd138d9ba149c235fc8b651f849caf6402f703f551bb47e8d69c824c0b3271752ad1e023087484e83859eeb5671092fc4dfcdd7f13fee878e120e1770eeb1991d30c905438497007cb4b48807ef140d37a75773317307856a5835a14e02dbc3e6b9b36f7772d5c1765a414c7d78f3f09443f09624d14cd932fdf36977a5df619b0121e1afdd8d37cd0f1d794195e72048c479fc9403db200ff78ffa6dc3f9207a56d03af37cadf4efab16ef7deaa707088d468b78f5cdaf1f612acefee7e9bbe8ab32297c60e5569541d6684356207c4b5b5ce5da86f133013ee49b35c0207b0f42e0d40a626e2c25167f27d9bfdb623cbef7e69da8ad46510290f41f3fbc4c2317d87b41cdcdeee71f479935e6e8636a509dd20ffb8527458da7e302f76468a0aa1278d022147fe10ff03644746924bb84572a77d874ba53301e5d24253ee4b2e5b20a406dc4c666565bbc94aaea1f4edf74acfcef51f60df487eb9f148dc9bc31d3e5c1f59db7cff3c988deef54fd6f4a5f3916cdbec27f31dd16ba97b67bde94b585ba33b5d06df3ec802de34cb815dc484886561d7b0a3425635bc948b9666c12a40ac01123a3890189712922888252b282f6f08164be70070dabeea8e42d1c277c3f67ceb17cda727af7346a6394e51dd6ce79b39165066f49042ed73f3fc69b7592160f3d0fbc1565cddb7f7dbaecbb35d4946c4aff2c28b8c52de311ee9d1a931f938feb927ba9392b5b40130279d3a404f09d3dd7d94ac24948e91d2e4c41e6df8b9080fa2f90faf16a310e06b0da7e937599483705425713767f4dda6bb8bed08a4b3db85a758508d94dda400b53d785a66c40f938ecf5d167dd4519dd032bbce4bef458b4fe87386332cf55e665689039497ae80f24),
  (1286,0x3eef0c677899b3eb93dbcd86282a849f78fde25675819725734010c4afe977c65b1fcf876bdba074c6ffa79c25b889fd8493e7ce4161e25519230e0f1bcd2cfb2a7b5c724c22920c398dd330f0d8ed0083f2b26f70ed3c84f0c9493a78693206be3e6a8541f165fcf60d6f27b2dbcc37009b6a1111b70c5227c0d0b4c56e362faeb12f1df8b2262ceac92525cacca5e79ae6dbe10182ae2a5e0e155de0e11726b33aedbd8991e2040ec4c351a17974d3bf9ac96cf173ace840cfeaaa2e4161cbbe6192fcf5f1e267c68ba5278890945716219684188832ba3a3efc97b705d5b9cf89f1d38472179970c2ba6c175b9cab84b97bdf17b446e10d2f8b794dd2472dffca5f3b7cfcfceedff4263989fd3ffce050982a5d91a57121501d4d49daf06039bf75173dbc51fcd13bc6217ee8ff3adffcd4a4313736fe3ee6c74ddae12b0f0187d70aed7448be1c9b14a302086ef420c5b4031015c4ad399ffcd8346fb14bdc074eae13a99d2727bec1cd61aef9a169e8b169575e3e4922623618a0e4184fc59295b00357c350f3f3fe6cdda34357a43d76147073733dd8642d86ab216c48d2000d527e7fef1a6fac90bb629b4fb424985106ef11724ff0ec5cc99460e180dd50b150ab2cdd42f5f62bddfa524c19989d33311d8c2abba3142c76462a9de12ed033acb638707e7e0271df542d17ba637958eb79f4de8b67996641b746385f32b7f2d3e4377011445d44ca938a37ef17487ccf22cb7ac72711317ec14f161d1f2620909c11d8a7563850f6267f42050134a8d2be45625f22b874ed7ec526b3b20ec626a242fc75831d42e03ccb687489e86dd2e1f8069eb72531670e534dcd84af88c34e3b8c37f2e3607072a1e70b0f4585fc2b992a8e14ac4cb3acdd1f29d5b79aed587f7e864e5ccdc653211c124b76211c7f0a693429ef7659751b235eb0fd6376ac26285360ab8aaffdb69512a9afa1f34c0e010e07a874b446f12501d65314fec1b5e49feaeb32de3e76fa1fd96e7c5287b7332b3fb8765f3df3fefb6b30ef8dd1e1f9d20b67d78f3f8d0dc87e10e9cdfadd967c05c94b791ea1f26cb744039da76e0fbdd1cbbf04c21f2321e88bfe5c8df2b43f5cfcd9fc2f2561dbf09b74c9266d0fef9fd72028ba71ffaa31a8ab170a2cb523965fc777d8d6df41bb134f1b0a898175d3c9aaf032295031cab2706ce9be0cb5544afcf349934ed234ded6b1de06924d004b35469acf6ea288680db8328ca8876e88e7cecf752b40722e663839865be81c1947b32041f4e679b790506832882a0349e0a15065ce4544cf5c4fcfc993261c9935679dad22f754b720cffe8548022b4d9b92e4b4b9360e6ee6edbfbedcacbb35d4ea6fd57999d87bc69f3ebebccd5ad123358e6d0f070a1074646833ec9f33a6cd55531cbb5f3f3f7783132aac0edc1a743c2e46a240fabcfb4d4c0e337adfd94af081acdf240df3c9ce7b0566fa176fa220b7b76bf3f7dde4d5c1e7a8fafbdf9ebecf1ca6abeaa4e46811979b814c6bcca3e1201412d5e6727ab5388b47812b094fe784ab0f2f0bba67064f61ba7bb7bf6ae284bd209eac98245c15b2021081c4ad8f63798906a9bd3bdfb74982bf1612efcf05a56fa374994e77f001600eae0d62f0dba0a4f7bd297ca47f9758fd85c15f99980b440380db865f0dc80138c6faad288fa4890ba136fd2fe32c9fdcebc5ba33b5d06d82391002d751a77e1d529b48025b01),
  (1173,0xb1625760884fab238b87a0d85f05654a8e3d7be182f473ad5b6c500c7ecfeca1995c20b23debe7e7eef062655581db825462f8c55da4c9a769dd1ed69e152f22043c5375d4fd7cf61c1aff9f5d640bfbecd7f7d5ecc6fcdbc5b8b0967e7e59fef0844de6e86a28a758548c3b2d1263bc534321ff83666d84e66ca854bda7d45839df0cbad5c21f75f8eb57d10d1c2e8ff6ee0833e39a7ae683df0b6c4614a3f36d60674ae0daf1308cdf61fae5ceeb2f9ade577d58dbbbe509f177335b0f78fea138f113f223144ed8c199eb7b26234e0fd8ada66be186e3a6c57181efc99c5bb78132d4533610230ef4215bc54cdd82e329323ce3304cc18633456911c08e3b7e5a84aa9e43edeaeb936eb132b28c5c8779a97f0381ed86d3fe9bacca41b9da401dd93767f1dda6bb8bed0ed4f2b09ddbaa2587cab519eedc8cae1ef1d2c9d22e0fa7725fe0a5f9e20ec323af656d6166f573857dee8e5dd1228ebcd2f3ce41595f32ea6fa6495dec01a7632a168ca5d17eac922f838319ee654c591b421064d6c4edc85125ceb8f0b1d7b61dae942979a094bd55cce3172fc89c6279a14ac66cc8386a0643a91cab13c55ede1d143762f7534b87709de64b5b0befa30b288bf5d8e6c636261350fcbf9397f29e5e500e1ac4d2c3371275fac28609c4bb650544e6c37de0d8afcdcf065c8199f40693fb0fca62ef0971f0cdf61da7cecf643f28e9b53cdefa320b5dde153b5ef8c5edf6c56088dd908ca474e5211cd0ebcd51acda8265930fb49ae03d22ceb54090d82c13951477d831394ef82c94feb7c30cb91b6c5731e70ab037719e3e88ae711b0e78c0d9d58175e75ec37eeacb27b540064adacdcfd60bc2ee8cede7263ea25612037581c15833ec25a16a30d66fabcca8328f80617f228b8e66cbf6f7d913d9b2526f495c1a7d85f0e723cb9299726b33b6e88e724dd137e5da16496a081895b9462061fb98a1c335237e1d71135b0715c738bb0c4d4740a842e36442c3d62170ed7b740e0cb4dc1d70ed382b652ec2661c1d11b0b107dd6a8b55aa256bef515f11ecbade4ffdd8bb2c708dfaf49d802110288832b95f93956c82a3ffc0d022b512723ec450b00834f7bb2cdbc23b2b62b8d5f80fd911897b68659d6451a35858690a1cf99d2e4db592d9381b00cd80ad870155c8749bb4144c338e4d619664f75249d66610124dea090b6b44482460afa3da04c72cfec6127cc2793995f103a91f5ba7aa8b9ed8588d60cfb0dd8b60cdeea2cc6dc8e897025e30e8d63e008838fea824c1dd6a77359fe8a1d1c549150c60a561020f60fb11043b4290796ccb076ecb0a9129060049f9be4835af939cf6241929004b354913468e4deabeea9722f1f2620acdf42e0ac9e69bd783f375123adf2873b0279bdee492df84c517a56640397fee67c1cb7a8cbc14548f3b28774b09160016ac3e4b66a83a5922002934f47bafbe4dc21073f0f90583b0f30c97d2c520265c4ab62c39973366e4b9159c400759913bf2004e4f6e679b612501981fe6fae441e6de479ecc81174),
  (1306,0x38d8e2a0ff342a72ceef0e147873ec3825497dd3f3fae4d75422cd7536b796cd57f19c15c5f664dc352d0083e50876cc4bb5877b6eff4e833e2797c38299b15d897c3f98938ab560af7c704a07c9dfac95ed6e25996e7294a5a70a6be87e59983d6c51bba321c0863991b4f23b5fef02468dc1bb0f11a051c916340a02f7c3b0a9d1e8dbc53e7514359e1c2d51dbc693b5f57498dceec55d0d302d77e428a9ede2a7a29654bc54ba3150a00f83e5b7633abce20a89740b389a7c2007c84b1f99d2c47d698bc530139a55a9f1dd92bbe01f2df4b61c3e38b2d29625ffb921658e7bee393e9421e11be3728fe64390d3bc73d4271e1e907cdf60c4e3a03625a79491ffceae4b0d3bad8af72143b4e967193b117c55197263f038f10d8f8d5bbc7619b3139f8ac31fd8c525c7c3e4161c9ff9965c3b23a1adef7ac1787ea62cf58a669aef1211add26bff5dcef384b3fbfee75b5af1561c0fca0f9fd25ebc56f2be90473f86d2fa0b3ec3da02e923697a6d535f316f1ca0564ae0db4922f8afb0fd52e47e3b9e7ce6eb323f95f36495e2cde26b5d546fb9d8ed864abb01138abe586df454b919da10f4a914159c30057937aab984c0add196f27b37e6266aa117579970df2807394df45b3ccbba10f931ad38ce3fb2cc284f2c05e069b47603a71e842206be027d60fbdd78e2172136e198561835031c9eaa2c7b5111791174702f33789391f622d32bccf9c9ed7a52d616227a4ec7c9ec17604e21b7d6f0a4dd14a8ede67e700de20cbc5f2d5c73bf80b122dbe91d6149b0c626e3c2f26ed3cab824ac428551ef9c623c92abf9279d4d71ad6189708808d4da3280432ba61574372cb9fef4dc41fc96c299b18ebfc92e88c2da6fd8907e3d250b0543f9ef9ff7db59877c6e8f0fce90347f5e3cfe343721f843a79f06a5fdc94da062c4f8ff64fe0b4a58e094809971685b307dd7d1668b1c87d5dc1aab0b4f3633389c51e823201c467f0d4cd4c7e4945035aa2f9541724f46fd7b9673e11b413332b521e502bc30bff57b9e983baf20babeebc1e55dd191a00bda7aeb27af2fb77332b9a5f953207ed8ba7c99f9ff367551a1b3c21d7e59386cfddd4ff5c80a36acf4b57dd51cbbd5a39497aeb5ba0d3c1e3799df60f25f752493b12501de411b21a9e9dcd2de311b0706e519b7dddee491b629cbef1adb1d4f55e638f86c8ea7594061d8c4b72ef44cb42b8fc19850c9cb8fdad13ef4f99505dd6de7255c2c3997397ab1d98e6d228f95bb30df4a616e79303be1f6f6e87f63bd55d0ee8c42358a252338b141058620dd65d596ffaaa64000d4210f450a329e43961f2bcc325f4638034ed7b740e0ba7f9aa4f30c21a5469ead1c35612bb8a0a89cd90566fa1fb32963e431a237120141ca24856b327cfe6bff5e64a5513a0ced8a09ebf40693db32c3d8edba121f26f90555f1d44a39120d9cb6eebad9520077c9ce5b45f9b38c7baa5d029f4a5cd31f1726b32fefb32fa8d0c336e24748093ca519ec65c910f9080d3defcc7578ccd301aa65d0c7fc3044b0e5bf31ae4e88fec190643f6d5d726dc6e93b20b53deef26ca047f6681d3f6f7738fe915e6e8622c0b2f9ade577d58dbbbece15054ee7cba3cc9d6cfa4ecf5b9346fc87da24cdfa2c5165e78d6afafb70a28f8548eee920ed390cf75659f23093002ba0e0cb71324e00e03cdb2f7e81649da7056552c52),
  (1543,0x5a1588f8f0b8f8a959c808b1df0bf3b11253fad0cc724e730b2b2e903b561c28f8cfede1ace43b0f33e1a6f8a49c529270c9b2bcee3f58f81ea5bc47296f1474f50072640c13a53b5cd3574562a3de4693a725c0a8a0a9dbbcaf71b71748dcd9c0bac2160e5a801e7934ff7599ac7ea74bac63692f2f867269461da6bc1c06ac459babdff9a7463759400cdaa221e2d6cc889f8e3960167118f8c68dd64bb9b6f81fdb1aa9f1c5d3e3bedcacfc3d3e09b325279ce0fdde732651958748156a3bd169f71c5a0c39ac341f3fa49846eade57f20f9bf7cc3efdf30c637eaadf6306433678479d9e1fd6ca94b3da767e7ef2308cb5bc9fee29a69dd2860b13613230738c8399a6a28963c4061379c58c718ee07ca4c5ace2db2bd5538e1d07c6881c4ee580e06d52c0a6c358245f08d3e1f37c6be156d6e93c1967d9501b453866ec66f89cc0eca7e64e0f36cadf421acf8a76f148440358cd7cd56b31bbaca5637c03426ee7e9bb4d6f6711c967b7321c07a329d130790109bfa020d8285dc6fbe7f5ebd7592a5b14d8fecd15c4ae61fd9b3664b62bba4b458f88708784eb45734c8b012a8107ed1020f6e829cab37fe4f829d87f1c56c2b794fbab79c5785448d9df53f7676239c0d7d89e97586cc35b2f3d071b6109978d2f246a376350c77a87b8e65fe160c6621a96e976b826ad7e1c98e9cf7d8b359d434633fc02f4a59748b075571cc4929104e0dc54e7fdf6ed8c4ca0ac39a0dc7369c72cdd8788d2ca9025f04d5a76b84462385d0390c497935a7c37d4f9f93264cb6c4b4873fb2955579b8ea7a2851d726d702a301dee34ff9b366c3bee537a7e6e85a7b0c6d6051ca55dcd7edc303c402f185d16ac27fb1beb8b64b376ce566d31d1bc25dcbb75cafb70a1f581470f0d9d1c55f338470ec6277cb0ae26da3177849703e586fa0dd0f62af1fe65aa0e9012868d047678aa02e2ed781133171c04701cbf7151be30abef38258614bdd4924e6040197dcaadf9cc4ec6f75e738c6c0f84e9acdf5b904f5ab2b9770cf37250612fd5d2a0fecb67f9b2483a449e9417ab4a33c21d7e5fbafbabe2498afd4a8552acdf461785dd19dab1a68109581464f3b02bd127e7fcfa1f4686ef4c795937a2c50ef352fc82a79d967fbdad7562de6eb9c5414cd7f7d5b726df9b78a58b0ea061e880bc1e37a238db8bea75638dae1daf50a17639ebc4012d9272b8c320656646df99dd37e78a845dd2493e816f1ebea65e69610edbe7e7f5c9aea85a2f771a3637ebdcccac92427f05b6a858f9c37d15f6e6802a6f6b5938735bb5e3cfe343721f843a749da6de383cd9fc2f2561dbf2ae0fd43e5cfeef26af6c5ea87077ecedbe7eb9014a79cf332f5b9393c1d330abffc141d36f25037a43f5cf8f5ae44d31c64b8ce15f3f3fda9775430a7b651bced4f7bc2937e2908b90159a0a8b749f64bf210236c383f524f7f202a60d5b4632d48fadb91601f0ba95f751693c1d1acd338344cd39dd84ed64e361af80d1b3209bdd5ed1141eff7e4b33b6e87ee4227aa8b4d61903ce01cd226333dd96ef2d4f75a52791200736e62e0ca3d9bea42f45f3456e464097933fb28665642a613d10902524c95bcef32f82edb28a4f5e0e23635003ae6794b2a127fa6a6b363e94dd03586817bc6363034cf0a8faea163f5e762555f2001a64bd6f4a5af213f65bb651f87be9ef790e5c1063e6fbab92e25547fef90e62511555bd804a8ad37aab2c8f844c1db37c90c841f090afcf376a4da4ddbbcc5444ed61a8a17feb564911a14ac800240eba29a5afbaa390b7f06d13d66767c2169dd00f1696403a5c76e14527f88c6f73b988a29ba891063f9caad894e5f211a9571d221d70732769ddd0088ff63093e6152ba654a6faf0a1f547080572ecd2d0a401c02ba0592e6cf7bb2c761849827e47c94b793d9be5e11a6),
  (1299,0x3061f507f250a413f3e2674b81b525a5a3c39a1a9148ea3a3a80e24786d2bf8230e6f143a10fe6710257b589087861e8a6ad618990c715f8309c859626fcee217ad66f4059f5a11e357555172d4d8b86e3cc0e9b5428aef14a4f147d75e322a17bc46c24c2b008a8fb01a6166bd4e0dcc317784c8ede379aa8599d623c5e2960325ae7dc1706add38a6bc62360e0fa3460bf858fe959638275866836eb53f7211f235b0d3b9f6fdcc31bf2be6f20f90fb7eba5dd4ea71f4d4f2440de1d01dc72b78629837c4a4fcd11b1288eac4836ef1a96c96cd8243557055cb6e4dbac4cae438d6839b38e8396f77f73adad78fb0e1a3e1851a57e6593e4550d0bec61bddd7a4b50ce87517129338b398ecaa15f47cb58d4cacf4ee43bd0ad08b97c728d07cfca2611bab797b38a83bb2cff790ca7c379ba4ecf7bc291d14bc7c80ecd570964016e93ec96196b90f9febd57599e4155d87487b19323318cb617d3bd2e07d2d8b15a05a4f1a57c3cd56812e6bab26c4ac140caf1cf47ad5cebcd03cc631613a48ac8419738330eb10e31df88294c4f58c750a053eea85587114694a5e5596e39e5d941ef47b188373b2075d33b772baec83724175d6ddce3e8f326bcdd0deaa2d260e2a0e79537e41f72ef2bdb36e2e94c4689adc4953a13642d09972101eeb13a8e918a0ca53b42715c2fcdbec5791bd281ad80fff6b0e9bb6a6b514fc4483cb5efadf967fd9fcb8d3ac320ff9654cb6829526126402bd8ddc9aba0eebeae90c48abe6cbed6ba44c57625187157f4825b24cfcff997aa8d0d9e10ebf2c814fbe2aed26ad3b4ee8f6bda26c33cdb88983a7bcabcdf5b5864981df0f8f637e28cc24030bb6e9fc7f8313b0f652ac166ebee9f9fd72b5d508b35d4da1edf75f655cde0c989f93517277b743fb07dbe8ba715f226ecfe9bb4d7717da1d74f7bf34ed47bc657737eaa4d0e12fd137c600237102fc5f8b01c57bb8821f749d37aaa390b261f690a547f74cf65d6f2d9aa24deeacb37271c559fe3fa7b8ff34f64fb12f5bd28ec090dc2bb824b1118b054dc52f08ba5da3a379dc44a55a2cf5515b085192b8b0e5d97f68950c2cc9ce47ddb7cbede5e6fd7b90e3e1f031f1e11ec7397f3f8b60a314e22666faa02a1454a54b5a41b77151946c1abcf1f32e90c8ad85c8d65720459165432e81d4322444da9ad245ef9f9f93297e1c991eddefb1649c89e8be43cb728f2027ae7be7fdf72cc3be374563f3a407524c7cbd825f6176fccc5d668842c1b7d56e7ffdae767f3f732f57aebd4dfe46ae87cb9fc9949da668af5ec4d7c8dfbaf25f5d822a699aa8558b0bff57b8b2c1dd3941757dd7d19d5caff4ec777a6e76df3fcfaf858c4cbb746ac5aa7aaf332beebe19a66205d5160314787549783992ffdde29cbee1c7a4b2e4966290e6039ad3966d9f7f56f64f584a844e1009cabdf5c45727393ecc8bc36e83d8753ddbd93752afd60e02c48b280a1d05a56fa1c554ecc48355ab1bf4ea7dea8a9063e0ef7d588cdf7234836e81d260fc2ee9301fa201c0799bdef4a4f155f953ede77997c176d969e4964c804a8ca8f24f6e17a371f2fe9ca5228dd2216af2bebc2f46c925d35bab99377c88b5e325bde40458ee45800345055093a68a400b1c4),
  (1267,0xae2fabc72ce6786f05d8bbd0d961c1e803c46c5acaf1161c43442f4632efb6e9fc7dea7c6c3d94c01c57264dd9fd3769aee2fb42f4bfae00949d8eb786ad88c0afa9e5d0018af831de2f17ad284bf926c7726ad3b4cd37b59355274c43ca83766e78efc591470e45c1979da109116c33f91ee1e4c8a4771e1e2883e2defdd4e6ca28d8beccb0e101999971a706dd7575eefe9ea5114131d5e7fbc1a7ea85aa1761e167178455762c6831cf1b0dfec4fbb283de56bab106e7768c37da21f326bb8d8790178b278ad1a683a567ce13dbe7e3fdf734c3bee740fce6d517265e9f477dc2b3c18cd7c211ae93f3f9f26f4f87263795efa3b1bfa868cc52d48fba22cfdc6caca9b1911b9e39f87cd088bc4491b1b5369dae1c6b662d609cb5e602fb616edbe393783b55515eb6bdd29910b2e12378491e2f8d089f62760b1320fc6fd579a76c2c4bc17eddb7738fd39c579bae64076cd9af9aaeb936eeb0a64d91585c609c1ddcd2586b7c69463aa731c9e2d98785b8342d4234209a36baa89d7cd8ab332d473337cd344b56fbb23e9af854ba648845f00bf5f7e7318e43ea8b947b23dc638d07cfca2611bab795fc81d75d967fbc9df562de6e8699c10f1207293e7c5cb1a9ef7dfb10b829ec4f6ca5e11ec97b2d4081e296c2fa6bed0012d750b36ce293c9cbf13b9172b605cd5ee1f1ffe756b97b7cbbbb188c93e21a3d6619ff1d67df172254e0b8a3a8a8bd1f73d6190feb0f42d638e25afb4e5e1efa5b32fb3aab8e6cc234584fae9205ca799fcf5c3afdef14c297f6e87ec2e0baab818745fe4151aef2be46dc5d2568287898bf8c4e2872329c4cac4bfab5803ab45ac88f9cf4e84727eea8e5dc921ba129fe55eea895eee3267ab524d587402f4128b5c9c85bb7d3a29d5669ec6fa7f58dbd9378120f7841bc1c3b1a00ddc54570e1a63257994ee36a7ade946e0e96e02e93ec84d05ebdae80c751b33d662fc141924165526c1bef7a52d6093a068cba4286495545ae836c12213957b9ec26b138455ca87aaf9bd56148e02e4076c81228dec25cabeab16e93ec96155cb054dc52f0bc4c5a155ec428c4de2109994504c631e401658ad83e87cacbd4ff0f4d7092e2c31bf9b8320e7273b1b64702ddbe4b545af1c8d838363460bf858feb92778195f71101e9aed5791678e9c9267a899e83848b2b50554c82275190430f208893a4115baf20c5d494a514b61204a3c9cd40b135c98fc9c7f4468e8de423f6f27699003a148c1b39fc879dd82f441bceac6716542d1401c9da2eba32fdd145866f64cdc151bb61eacb884acc0d6e67c8151867baf25ed4a12f82b0ac446b655530f0de1eab8e03b15c5465ce47340796e41eb50738bb5f3f3fe783132aac2edc12815db9bb6fefba565d9add254deea4d1bc2a089d0aeb2803e16d7af33cab37093d44b66f8db7897af3ecc8137dbb9a3ce064048667f0d0cd4c7e610a38fc20c3947d85414f70ece516900344e9eea2d3d68d81915ab901251a380003d4ccf5e169d61849833e5bb4092c3d51b2f9aaeb1259d3fdef0a4df84a8b92383f5b2dba47fa86b4194defa481f55171361254009fbf5907e400dee599939c8fb85d41c1),
  (1377,0x1b2f865542444c256fb79a61f151b21f02a6ea98b0b906af152275792634444970eb7d73c435fe426d7c7fc3edc152f2c27068a8ac068dbc2ba252287a2364f36e05ffc3fef8a6788aebca1d82a7c66d5318a79246be158e1237dcc6de31b8b1a30931fa0709f184f0753d2c40b93e09d32bfd6b521a788d8252fa721255f45ff0c36154b93982c7f5572711a46be03aa5a61c7887b095444aa51be36a9d7417e71ca52e454f865b820747f456f02b8922b52f6f8eb6098e0a8dac5c42c4843e3545ba1a5852637dffff54a8c05f25d75f574b9922ca6e10e13efb128645a8701cb3a7f77f55f7cddae0f9c4a5a7969afa4e6cd3d85e78352d4f8b0e0830aa207c1fb0b82eb7cb16b8f62ff4c52e9ae11c996cb7f4bd799295d2131202facdc8f919da04141f07335fdf56b31bf36f16e0b14ac4ac260bbcceb7d3bc18e43443f4313340447b139787582e42a37e43ce5962d3c52cbe8b86a38ab98230f5e43ed9ec8a5c30936bb14f55249397c2299d34edf40b25cd8aa3d11b0b41b3d2ec75763584b9c1bbbf90858c7ed490cf2c46eb1a63b99c3aca46b8ef57fd870e1064e706ae0dac5444666c7ce26e6ffa30d3b3287cff3bc8c236c3cc5d3343d8c98885f41a2585be67832b413cb1bfaa58af18a68abc3c50301bc60e51f84984fd0d5eedebb7c266f64ce9d9edf4550ecf001c0fe1a18018ab86036045786f0b588729768341bd83f289846eade57f28bb03e59fef277d58b79ba18a2c24ed543ced6111803920ae3b617532046d8706dbd97147d7b96268b9eff500184a7f09295d07102e909951501f32ad74623f5c928cf171d768a045dfbea06e098708e2739b4545bebd8acb0cf173a23ae83260cd7c87dbedeabacc7793ff5b1daddd1c2e2d9a388d7d3ec3b4d5b2f25eca33d7f4356e5c6e2dd0bf214a4805f482ce3741d29498dd671ca2c6c913dd7d94aa24a0c03e4d3db2a40c2e4c1276d681ad5920551b6e9fc7f9cc9d87b0a961c964d07cfef2fc2317da1cfa9437612a0c3cf65b4b8f700259b7d84c23813957b9ec174f756592d124a49714b5986b79057e6cbba404a36e5a99825dbee22db684495a596c2df997c1dc8e2876cb1c45fb3b7305903872588a0b2b3f70bfae37c8a588344b13e7462baea84d1f5d0dd12e10e80ee115dc87d61af1cc30c736a62ec839875c216987c2549144c83f3c22faadf58f200b350ed70553dbc3b43740fbafd4799625997c174bc3eee1ae096d37a9cbf9508bd67575a1374d5468617e7551f3b2b569a1d9a404571019787be96cd6d54a88eec20471c8f1bb9b0ccdc8bcfe96c6dcfd9b4b1386e0a2a7f578fe17a76057912541703acf4ef7efe84988c196d50643ee203b5998656ede120d56d15857def4a5f2285197855ca702a190017af6fd6ba94708ed007dad393d569475cd5fe6752ab5ffc5412c2d18b5d053836ebdfc7955310029e337ba8e5bf59dcf6fdf434eb749f64b0fa1582a6e29785eb6018019bd5eea4e4f25a3b346f9b4bdb73f3f3fda9faa8611add36872bdddaddb9db7cff30f70b5985dbf4cc56f28abe7e7fdf70a4cefaaa2b8739baed3c77b7a9d02fdfbaf34b6610cedf16ce9f6005544c646bb340a8f3222e65bf441018b33f86866a63f11d4be236e2d5bb4a14afe03b38e01cd984d04ee818633f48fb416b282a273659ebdc87b49d03e4fab4fbaba0009e9d20066bcbdd45a66e987bc90596e59b78fcf9c80faac2937c58afede67cad94bc2504ff3af3fdf9ce1896a7b33fb0eb17876a7af07c65924c7206b7c5ab1fe95),
  (566,0xf49ac885bae0d5ed6df5a6f7959905fae2ddf7e6b8c348e270d0b11f86de20fa1f1e7d85f4fcfb1bd3245aad6c314e1e6c951de8d02a9fa2b1edd67a3130dc0e5f29fcff91fd1775e6f66c6139886f4520bbbf5800ff2aedd3d2f883c05e1df48ff93c1f1c7f48794753de6492583b85be91c1dcbbf61f755a1a16a42a3a2a809716e4e42ddbe99c1dafc3d8e969e0dd4f76f7eee04839b2c1866f07191504b66a92975df839afc7fe7524dde4944f05b1862980e154d0294cfb2e2952614d220701566e8298402598393d17efdfdd41eb0fabac153714e18e6d854e9726b09f6657d25faa274034913957b9ec6f3120d537aaa397784a839f9bea7cbac56d9698dd07078b708e51093a1b6a13c8bba0db51c55f067200194a742e43d1d96906d3f76df5c50544e6c32824ca384eb9152cff85a826b67c8113454654e9013c2746263235124a4e1cdcde4e8b6262ae6b6801669bc3b9c151bf7d244f75f757c8519d2fbcc317dadf8bc2aa7845db37ae670eb2802eef641ab8852fd72f85929cbe42352ae7d8df8b7d087ff75659b8924a3c15871046f2138357af33cdd892ab839253b20afafaba43122af9bb7905d21450fb7c2f2308c4ed3ef1787dd49a37461260b53d737f88015213d139cb787ab2)]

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
  let block := digitBlocks[i/64]?.getD (0,0)
  let bits := digitBlockRow itemTree offsetTree block (i%64)
  decodeRanklessBits 21 i (bases[k]?.getD 0) bits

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

private def itemTree : Array (ℕ × ℕ) := #[
  (322,342),
  (323,328),
  (324,325),
  (0,65),
  (326,327),
  (1,3),
  (16,32),
  (329,335),
  (330,332),
  (66,331),
  (2,4),
  (333,334),
  (6,7),
  (8,12),
  (336,339),
  (337,338),
  (13,15),
  (18,20),
  (340,341),
  (24,27),
  (31,33),
  (343,359),
  (344,351),
  (345,348),
  (346,347),
  (34,35),
  (36,38),
  (349,350),
  (40,41),
  (48,52),
  (352,355),
  (353,354),
  (55,56),
  (60,62),
  (356,357),
  (63,64),
  (67,358),
  (5,9),
  (360,375),
  (361,368),
  (362,365),
  (363,364),
  (10,11),
  (14,17),
  (366,367),
  (19,21),
  (22,23),
  (369,372),
  (370,371),
  (25,26),
  (28,30),
  (373,374),
  (37,39),
  (42,43),
  (376,383),
  (377,380),
  (378,379),
  (44,46),
  (47,49),
  (381,382),
  (50,51),
  (53,54),
  (384,387),
  (385,386),
  (57,58),
  (61,68),
  (388,390),
  (69,389),
  (29,45),
  (391,392),
  (59,70),
  (393,394),
  (71,72),
  (395,396),
  (73,74),
  (397,398),
  (75,76),
  (77,399),
  (78,400),
  (82,401),
  (84,402),
  (79,81)]

private def offsetTree : Array (ℕ × ℕ) := #[
  (21,23),
  (8,22),
  (4,5),
  (24,25),
  (6,7),
  (9,26),
  (10,27),
  (3,28),
  (1,2)]

private def digitBlocks : Array (ℕ × ℕ) := #[
  (999,0x318e239f84aabdf246b33698592b788756f1e31da90a36cce0bcc8bcc71bdfcd91ff525094e31e177a2a8ffecd224ca6baeb26fe2ddca79144ee843143e7bf6c41e9a0976de98fe7a69dc6a5967090512f577089711c59b223adba5bb683f98ecd237e925639a393b287a519d4cbbf1a9502a5e6bbd0b048714d919aaba938cdc90cdbdc9722cfa5752fcc4705bdc2fa646db1bbf2455cdd6f259acc094fbdbded88580c8eb4cc6337026efc7a8b1c14b40ab886eee3cfb03248303ba23bbbf4f2b65811dc5a903aba22ecd264cb74eb2e06376c21ff6a76db7cb3c42fd12d6112757418161a1fb03725a21e565bc0b0477fa2581db13ddff1ca4dec170ef75c1b5b18ada6c7bee1ac33463098f9cd66528bebf471a7c7656f4f7d77e32470a4505cfdca025fba93a5fa239571c47ec908b81920c1359c70b19c9b374866662242b63e9cacfff22b4ffc8620582abb84bb14bacc01599f96a39ec7c8e6e9977e3f2006630829778a816747f73d37e7ef674e4fc8df1eef701ec473784d482d38cdb714160c51c04beef6bf78cc18822e74bfe6ff1adca70d39e72bdfb99d9818698b17303b8e50165e316ecba5a5f1c6bcc8e9cbe871f94d53d8d09563cd75bcdf4ddbdc277cab76a77e20dec5687341fe929c1a0b3bdf6e4d06c127e1cb77fc3ba919af19a4b9a44462077da076d338c6a17405c1c4c2ec2f71b8cd6cb04470267069749f7c5e51c3ea64b8cc2f37039316219c8b213d8e0ce5f3421ed11c8d189b838b7cfbf454343ddccc14f8810a11035dc148911239c84480f15938743073ac779b8cb56b74f7fa5085e0fa8e5681e3c6447d04c3480556f3faba96a46ef64f16118b257ebe777ef2f9482e3e1213cd583b84ddc763be4b66c72e516f574ca39338c8a19b7977450ea168884c4cd4bb73dbea5451cccc56a6b5c145cdab1ba17242a8e369dde656a4fb1565b1c54ae8d0ae0cb5071792d595d2ede71b62c3b7c7257999e95fa91133ae80ada93399114e976dfeef14a4cb64a40dfe40f5276813ff6540ba4b18bf4c5ee0f98ea0b483cb38da32b99f9597d7a006a3abb3dde89d3663b8f323efb7514ff11a04c0eb5344b69a7b009115402a06e655a74692e464663075aa87dafd017981c96d7c712611c8ccd0671c8b1bd68d1c4e81ebbc442cf332efbccc56492d6f48d2fe227c12fa298f6000568d5355adcde3b646000e4b5e728bcaf0f97b95c6255a65df9848f7f853a0bc04652d6e0e44c121240c92cb527db49dba59da10f7af50fea0e9d9afcf507d45f12ade69185fa13a0dcacdd47fa5aa7f7674b69bb8e2c1c74e1012d5ee95a0befdca),
  (1179,0x38c532b36f657e1ac42c292ec7060ac723a9ab368f1955835d581c0b16c7fc2dbc79d28158236d51731999189677886bf972d85e0fa8ed69dcefacbb941aff59c799aea3b729e7e6320b15a1d8fb0ebad33f729a9baf33ae85dee34ba3c3a110fd6502cb7aaefe0fd74c4f6d2e0271c20d4f10c3981c0c73c4fae1db805e105e1258a4efb42ed20e9238c0c2ef333ca46808709c548ff839d774a3b4dae9338378dc668d678d8565444e99d7a0ddddc6f333a94d77ab63e8295b4ffa02c80672f793d6f31c5f3c719c1602985a23ff8947042d2c126a86e4d7d0a568b77b5636376ae6d4876cf3f792894f070ec7fdab7836d5afd8ad2863c98bd9c6176629d9b8f07f534f4ac803b83887b059d30fdef6b7271153a150973b17d03be6238d3a706dbfc89d35aee288b21738fb16c8f9a4ebfd84bb94312dc3b94125400f5d4877b586e8b7c6a0fca0e2f17d41ed319edd398289dcf3313583adee1624aa688f82f33ad19f7e6dbf15e12e3f8f338fd85939d10d35903356a3a6ca9962d9db1bf8c76a4c4fea3a9bd4101c5e176a9eb13f927dccab4e85999060a5e3703352e714d56b78e85cc54a9d1f9b2d748a7646edd57d8851042f0cee15a77452076b2add9dd6f28fcdd1363faf4aa2ed75b4409898a4583f670a4536e99b6f31575e9159f1ab6d310fd48cc5e65767b00ce347f170efe8639a583d1547fbaebbb872ad6e6e9666c95125655a7e7d09f95d1a10eb507a1b8bb4509b27492ac6cbcec1a30cb074cbb39d5ee3f306813bdbbf09098a85f4ea390fe1a255b1d1fa986bf97e98dccea9524b66c5aa600d88bcff00dcc5741e52d4b59b74660b98d499e637206b719ba1754256a3b9b02083490c6b56c491784d1d043d6df15222f3ae42d004a5222b23fdb652e0c8a33d4edf16a44863be18c452c1414bf7a775061467f2086b614896d8a66c2c51925ade5880cb346f32fc6afa1ffbe903888fdc07162208230998e7c874de3596e908ed4b5bd0605a386ea4b5bbe6a8c1de67ba70d62b8d3ea575e6446b5bba9108f42aab1926bd234a0e9c788975d01d6a3abccc3a94814211c740eaea9b25764f2dc77743d2f31d1f19bcbb5f8390bc8ab9847c4225a3487e322f346f194b6be350fe0709392bcccb52a201d985e52c2cd62060ab790d6256f77287b7fc617ade048b6898310219a9b48542626b1771bbe56f3433f8a26b527dbe50db0357091028a66c8725a4f45834ef77990378ac9d2de41cabfc4b7cf7b80492d6e2ac4a10339fbf7e07d4d2fa0fa811ada62ac0240caae7dad7c9a7e5ab2ef6ed6e9660911e51959ea62f733cc742887b2bdf39e5962b35f95a252eda6ee38b0e385eab979f337a137efae6b5f8eb4be38d7e138a9472fa1c3ca6b6d6664fa9a764b6bdbe8e94ee32efc6a4dcc52f340d1b7b0819d8e4fd002a585ee123d13315ab2674b69db6fc80a471dee5305fb00336f1d2f725c46b49921c5fa13b2d4d6b4c8d2026f19976ed48dcc12711a9966b40f46ada41c9951a158d0c61ca),
  (1335,0x8937d2747d4cb05ea4c9a68dd11c1390257088fd45f27500c9978b70c997135ef19fdea4849c73e56c1638b88dc31ddd17884507bcf8222f1c69f7aaf5af5c0b10e4b7dfb746f3e7985d9f30a39d08fd3977365c5f3bdfc0ba8e6a77780fdf43c6ac827917b0c1a04813162d2b8e77a141a47d5a343ca457271221dbcb1f4ede0e38e9599993ea682b786d442836b7829c151c8b06ed7c77ef4c457384e978d7b75d2b8d2051780e2e969700c7d5eeb1b316fdb335bcd98ec337460788e28208fb38b1114cd2e1893806acc8e5b3dedce0e4dc3c282e228d087e175e2dc3e6e9d4bde036c41670ac9d2daf8a2ef189d5f438ebb3a33a27782e7f53007d78269cd91f2323a080e37b2325c006f0b33c0bc63c58a055a8f1cb974236a695481e6c895de6d9ad87eff2a89922a48751d1ad65b0e2cade3ea6b5d0687de977badce6e9ee0bf3aa6bb8c9f4872d406678cfa4d5490120cbc0f61011ded2e0e44cd8f9463506225690ee3522cf75e52fd20650834133742f0831f5fa776538a774a89758d5100ef956f2aa70ec7f3523fa8e67d0bc5ef7236ad4ccfa5f790ef2b1a2449a7ea7be278cfdef9d2f7914eeb719ad520e18d3bc32013bd9a4876d3e360d5771d363c18b88537ecc39de0741a09252bd483bb2e85784552a504d1c26b8e9fce08931271264119bd2fce7ea8ac21ed2173ce26148a699bd684ec67ad1ab71efd9100024aca06dae70133bb725df55177566f66f3897cbdd31d44848b3339cbb729d98e5289525b14a5267f6e6be9dcacc1d7610106af983bf5e801cefa0a77412687b6afcbf8b6ed09b261175dc77809913f7c6d8a31abcfa98cb3e5d3c70d13a89f404976ac123e3e53fba5feab80ad32ed98a32819eb14d38e3e9c95e667a24d80039d981a30333bcce21c40118f05a400c1a3e6354b18af989eb3f69ce7270903f40925a84c17df169171ee5f839d5e2d08c644b7d10097c00ce2ecab5bbf1f94b83f98ec95826339d0f114e8fa9122be18465c518cc2c1c90cea23ebe854b523defa31f63f14003d5fc7574b3fc22d471c79875dac099da3e6d0a27d7e475dd5a2d7736b7261cf0485ac32c847d5d25cd2068abb520bba8b988f2c38e19081f70aaf3146b0eaf6d72a2019d3f861dee52583af33ac36cff36f202c7c2ce8b0c3d1aebcff072726799ad4895334c3ba45c30821d43c05755a075818035c80a7c802c7202c54668beb79a6d9da8fafd317b83f52338e4a5ee4bde58b1089704804e30bfdaceaee6423f37e1387ef7b8c7033f283a7e34d43644779e5646d010d124b49d26f67e7578c727904cbb807d349eee66b4ca928240ecbd5d7292a1af9e41523febe75dbd1bddb404b11d25f6405b5a33178ad4d14c2641b1b98e07ac06634aeb5bc2426ae880606ec48bfdcc577d8e3296d3a510fd27208c1edb1bc5f507569dde66392d58dd16af170606b6b938b7fa53a69286f36e23c8180dd2ede49f62ed1f568537d49485cd07321790505370413b8d94fc303099c20852c3660cea5bce26db824a95006b641e925b4e9772824e5198c161fd41cde3d0e4b71c26ebf0889a18a47524096a6338d64753e74c23c94cbe0f65c1aff4c956978495fe56753b3a9317a68c73c4c61f5d2ed2bf405e62b4c818255b5d1fa9bf6f2fcce342bdccea902c9b0f60fbe73e570bc96ac8d0f811cb0e0235bb536fb82444194568f732ad3aa53480019a4b81e8dca7ef9c7ae85dee354c6),
  (1099,0x16f25062e421f0c3b5dc675e953cdcd374377f244e988622995ef7a73745e2f7ab065b50363f2967bcd12fb54cb2e09bd5d8ed9613ce41782eafd20b116c573ddd65a8f1efc1d25570c2cde290ade4b37bf6468ddcf31c9de2f78082d2225a0260460f33a0d11cae9df9b44651d99bad0bc96a38516f4a495bb6a9e8ddb4fbce01234c63dc5f533b0224f7ce3a347f04de01379cccc698d254f7b63043f54c81659074d16a1ed6ece6710b7fb1138158ad9108df0b940f4ee92bc15df087c0cd3a5bacdbb13d0bf4ade1f02f1979376835b4edd19dab14c019e209bc0bc1f5525c770d4534b090a97264de1b2739149e173557faced946738872f90818ad0a0220e07fa47d7a1c489874a744397e25412817fc1de9ba090e29fdc72a6beb3330cae3526767c4c4cdd1fd709bf0f28179ab8a30ec38a0e38646119595873cd95c6441468bc70fea3a9d83488f5ec911626ff2274fc2c165dc92766039dde7e95e1476782aa62375eba57156e7d837e7861f7d8e6d1a07f74cdc63a4c8e83e9d6f0c3b09bbafe6db84ff6da8cd4b8938a4e26bf035dde211c12b6d903fc4e3e7920a022291f09b5fafb419ff6ca200d170f4fb7185a2df3f6bf66329379bae6f68de340a456c6321759ce3d1eb71b4ae1ad68b1a1f2295bcb15c22bfbdc8d229482878e44c946cff5bb5f5758b71892d2e4e891ab7afa46ff1f564d1700e55e1357e681092159c534d12010a578c7ab5c37a85891799b63e1209a85975fe3763802fcda102fb4d2b1fd1e6c4739d3ff97e6058c72cd9193d967a05193dfe0765956b2d87e64851c96f68c63b7d1c00b709c99c6695a24f516f69747ea61afe5f0f058fe9e31cf7d97151819bf7336395a02f7180c4721bf8cbfc154ac9ef097fc9111cb79a050387c475748bb287afa34c6f056fd8f04c012ad9910f799a849094c33635b179b02a4086390b75671337b5ac4cde3c14e033a1a7c59d0c9f5432fffe2c3e4b751fcfaec66339300cabc31bde3bc5a037cd881d00f1c80b6b40eadad7712abd8b62e4449333f3ebc48be7b94d19019d6f6fa34916e9d2771b4eea4669116570d6ed49be7e167750d3797b1cd20e349c83e662b4561bbfb1aac34056beef0537de0ad45f520153eb2cbd4c5ee10d0862f15a9a8e4b49d26f63e7478c76a42892dd40455a8e7a09b118f5d0bbdc959f1b16fdf7f913aede678f3238c35addbd8cf77e839b9c761e8f9f4419fe2e6d03a4d3244fee583275034ab4c89fd65d83d2fcb273ac424afcd51afe5f4ea390fe1a25e3933ccd6a4486b6be38d3f872ecdc2127a339aa63173fa9812ee308f7f813a6f41e9262173c4ec3981b99569d2b40f3ee66b4c85b69d36db8240240ff3fd295d1a10bdc6e3346901bad2e0e44dbdde6daf6e96ff5a76392bcccb33333ca44de1c4e96f34c7e68affcbb5bd334b049c7bf65657d0aef8ba9697b66dbf082cc74b522f6ee63c8003b7),
  (1236,0x798ce2c7afe9478c4838d7b492facbb2e1ec4df40d77718f663f6fe878a55871b151f2271e31da4b78b65d937781fc6d4e1dcb082bf0e6dee039cddbcd922e5a231324fedbcb49c42eafe9017fb17736b767b8474d75b8f3b95bb84520eed906bfd27c57a0ab79eb2111ff17972c5084142a2d6c0cc397d194fabc2211d56ef326dfd30d7e229a2fc45dcd69af9bb941af81ef1cda4e937283dfbd201ade5d58463fbdef3324ea5074ec4b9cee0f6ce9267fe84c66211f8430c495ee8833de714ffa94f63acd188a69a2463b0a49841538bbdcd1bf984b22759d5d260c75d5f9292c090f15d9ec714e71e087190271a9e5acb793300f805de063dde106c58c28713214cc5494713333112ad2f0909a73a6a47f51db6dba8960ca5d0e6e0d7d3a09e5e623b12edaf1a89f9dd7f2fa749e710d16510f60fdf39d5962f1a0d439027af6b77ddb1ef9a71fd48ce9911cd2afd32fdf3f1c0cd0fb94aaaaaea232802efe762ef74a4819c7d7a7531e2c0b7e9ea3e29f5bc3b349c34c1e40763e96f2ea4024dbe385b11f052ceeaa41478c7ccf40dabf3a09b06e9c24e50954a4791a05d9c66873df7ce34ad2e8fcdfee4ea765c4e05e2f7a0dc19700bdc17779346df1eee379b9bf770e61a0cf3835fd66824d12f0716d4748072118fc444cebc14dbbdf5aa0695688e41e6e530eb5bab4318c39ea170d1cbd1eb41be2a44f0e9dc6d1e44f7c8fad3c1ece368e6b4be3ec5f913a687b597d11bb315bc59f2dfabdca676f1ff8c98bb8c618f06d6f8f8a3e6928805618f65dadede22e125404abad182f0533adca66e9cf3b58d3370b2111d636adda918e871c3233e16bafa3891f4e1a23134b6f1c3faacced587ef5ded7dde65d884a9697b6f6b9b747f16664bcccc9dd8c4db7c591fead1aa4bb79b650bb57ff063a666e6449d98a145157c9e9b52f2baab9df6ee721df7b6447546c37ae75fea176d1a46655a9cdd2cf3a2bcccb411fd92c880e2b35fb9b598b5cc12673a862254a453b35fdb3351917b9cccd4bb719ba2c11c87e31c692e0158004f06e6d2e4bb6600c3ea43f98e20c17700c58248a26a0de2fa83ecac927f4071792842c5ab42f7342b15a52883b361e2e96114cd903007acaae08830491bc6b148184e4dec9447474adfec7821bc179ab8925b4c151021051cbf1ec000e2d10316bba9339529d30ef642198c8be799d6c3a883f394e99021622e64b564ef195b1829f0385ea4eb158b995698b3c9edadca4875190339d5a75a90a6e8ae508442fd09df6f72519a8e4cf335d736d37634fbbc21d23a0d025d693b7d4b9a8bbad2d488ac8ff0779a0616c99806de0db00db88f52242f09307f565dd9d2da76c38f8944ce56a1c40025a9a5fa0f28bebf1cbcaecc3de6318e33a55f4fea44de73dfbda4c9eb9c276bccc94ac85e1c6f19ef2eddadd3bfd29d3f9b9f5ccaba62f32c3655b4c90e2fd09948643433dcc574057d12faf4039be4b79a5e9cc8f8fa9a5e83aef64b5bd2c96090065659c31a1f3dc0baeb4b83957e3285f3332d472b4c81ab652dae494dfe2006f8abe81cd27734164b6459671db54f0a),
  (1276,0x2da7cec4a1330b36691cf43c4c72fa33c4830bc75cdfd14b02eb64c665c45074f19e6683c1af03db8896f2f373a651dee2dd3d57fc9d866e963d9a4cfd0d8c6e965d2170613fabacb80cc0c6e8afe4f43677dd648d20feacce2df72e103367b50a31cf83c10e9681b0c3e6393907cc8bcc731f7a75febf97dd0710acd5317869263352a8f6669cf62235510ee9b01c4a48fe132ec4e92fbe63d476fe38b563e5e03525dcd792011f243198266097489742db226ddf2189d8f4d6000c5c200505701d70ce3cba158683fd6f81338295d6f886de665da39559d955b7f36a755320358f97bb131e14bf762a879d6893612c109ee2f709fad8b895f2b9442918221d4ea4e9818af84c1fd4c6413179bf2694981eae838a0c719b7d98072f0d0b256b2411f492210e266ab7afa07763ea68684c2780727684f38647d252250440679c0f11cb10226132923466cc7333222ede53ae3e15bcd02e11370ee15745c80346f23257b19fab49d2ec5e121658819c634b9b79a5e8bcfde93284770b4f50c27105db92dc1415719370aad1da13313c04df0e903443b630d2ef2498f32f18716640f90b66265050403489f640c4bbf24009bfc3cecfa98c95639acaa8e328f914b135ed32b13a2da2e69c7cda15f0325e6186eabd45f76fbd640cfc60cded8e882c22dfd8414d626ad31651212196618822f19733340d2de423b005dccf8c3ea3afd9ac40443b9958850598f9bcc6d2c01f4e8618f580253eaca1e5f7a4719f8e8ce0f48c7d9d09025e63479566f3e0565217dc33ab79c61cb0e2bfd42275406bf750b0609f6cd1d50cae48d2e8b1421d9e80c61bc38ab4be26db82eb7e5cca60fe1528e954cd1f7f21a3b1280010a2aff8948e40d3e125590dada3a50af6e3b61d983e6239338cd2b449edd449203cbc16166b17315d12378d350802c7136149f0310b08c5fd49df2a44b5644e63d0543b99d06d88f2fc8ce9766deb41bc6ad02584894f20007416900332adb7b5b931c5db6f5a3b2d800333239c636727d633cbba0952ea79453a083f5278bbad6f6ded77e14b48dfc7f51c31fd4d230c8ba17e94eb33711b99ac30123f619deaafeb1a148b1ad6f4e30cba5fee6456c1a19c6a1c91417e94ecb532c8c74725798ec69e4c52373557fce97e98472e43016c1e64687cf719ea96e7072afc151ad472b4e99e6d5adf4722757d324e4f9e63296d7b78f7f959d5681fba5c0f70735918c46735b4cb0433002fd480924b76261f395bd8be852a504315a17cfcdb4e98e2c120723e705ecccc96a6838bb598b5cfe223a81d554006f152914ecd7f6d2afd0bbccd6994bb719ba2ccdbe390fc63a9cf0018174d2afd32fdf3f1c0d238fc94fade1db9b4b92efb82acee7c2f1ff457afecc7ec96d72418bcebfcf17c8835819bc5f50722b5fc14d838eb540d2d1c6d531ef9ceacb499fd00e156f3092bc2cd7e9d9d4851b574efcda22c6394fdf34afd299e5646f0d94c11538e17118757a0799c6843733aa5f690f60c3ad557f6bf4fa0b47204f5fa02f3295bcdbc499f1feb8cccfa992e3301f09a9906ce9ae7f52268139b5ba3f374488eb9494a1cd4cf0c3bdcce31cf7d2945c66b524322aa803d5e4),
  (1183,0x1fd0f6b8228fc3bf4f9914bdf68045e0e972f62b8d858da25fecf759674f921ed3ef3ece69bb5e4023fcdf6e6a16966a3812ab389ef3fedf8b3747c24060c385b848f4383def742029c4ad3268e040025ab5bbf4a74d224267153182d6cefce1ebf9478ff03375aeb19b2964dd4e3f42799d9f6c08f9992d40970693c13476003816514b1a1dca0923e686720c0643d670d9b1ca69b8b8befdfcae1fae0145bde27313388c98a3f374fffa1751cb8496c8a81384178c4cc0e3231f191c6f8019ad8e8ecfde3d4378262971f0f3bae80f366c6a502c9da08f129591bc3bda14f029702c7f55cb17719165100cabbdce4382630eb53f731cb38e7b389510c273d117820f8ff02ef01c3b5a222ccd0bb6b920ce45bd50a2410d6f24bb647d145bc8d5d07418e3ace8660457cf811a96adbac7ca9d378acd0481473200b9a23e8d71a933876f3844776b1237aad10f5e66733358ef955008e849533ec320fb7798ed494bad66dfbef5e25fa63a5b8c98e2f2be33cd90d6970722669dfb222300925a2a2141ae09f85d19940c635ca01d39b7677215affd15dfba2004a026a9e5a2ef6038a44d375e74153f967260d0736e8bc08faf43813eb577ab76b6d77c691febe66859b8d4255b4dde5cefd85b1c69b3a310c6df6c38799d5d75a4cde5c9b16bfc844c5520e75a966f385505c0367e9fff48ef649c38072f1203cdbc5ed76303f27f534ae80dd6770092eb5644339b1ebf8bc95ee4687dcda14295fa2b82f2cfc8cb6063fc1798ae890acef33258b09448247e22d7f9fd488bce46457d1a166b3bcba42115951fcfd65924af697d2d9c03ef6c9cd1ed48ba73fee3390a56f488633519e1b48fe5690f7ab52ddf366f6033778238bcceba524b51e2d53007cb669338cd6b74c0f28fae0ab6684d9320c75900327406466a1b27ff6099374f7e1b432aeedc64c67e7483fcfea0e6b1adc78b5ccf9d230ba3da043c669ef954a9e37aa059444261f8847e6ff3f3a9d98e4af3324b0fca0e9d80c1b9a2713f2ac42497d0e641d7e8095693a4ded2dbfbdccab455617f78fb3bd7fd7debfed4d23c1de3e2a50ef3260331a3a05d49016d44d83600b17ee3346fd970bcc0cfaf1bc3521bc2427ac257933db64ecea4285e2f7ab3719146ed2068871f95963a60ca61dbe69d0aa7f2c47451f319ab699ba178480a91ea661bcc751ae92004b1a49fdd32fdf3f1dad905ee2fb4b4abe33d566d1e55fdd3236188b27f2ddd3d2fb58d5bf90396be64f19ba699d5c5edadc2d8845a2957cf5ed36f778f738ed98140407a3d95824dd3942857fe87249cb91e5410d22d6b7b6f4999b0f71b38cec78def37c7a17ea4449697c69a70dbe52ba342109ff0716b9ef03cc00ad3bdcd1ac499dea0265a7799cdb5c1cab823dbc7d4764ca3068d489103d0806fbac3c925bcd28accaff29f09d652d6f4bd9f0b2df9c31d5df200cf962173c5bf98f266d5e6693fd2d45e645bd2da76c3ca89396edc272a08020f522c2b15a0fa964e4),
  (1106,0x6898b9fade46a1d009ca9e5d2ddac533b2f7310fbd3a24ba3a8cd32bacbd8f581f5c939d8db6f99fdf230f63da7b4fa0ebfa5f5630f7bfc5cefd0a716ba4f27a54f053b752e69144f14321c4cc1f545090ab762edc5deee37a4974e27acc19b619049ed14805e78072b76295eff63a107738b2677e2628d64a8bec8298a7d48ebf65f480d221c81ac631e0be1c307876599991270c9569725ae68ce8cab41935ad0bdcc9e52d2e3389a7b7bf5eb73d4f93b61e5fa13b0c1e8b6581f185e698f470083c02c8f90e22de19be372736ec24e4026c9f38e195f47209205dbc502a788fcd1d6b828f84ac296f2920994329d5cf9f51ccf7999443a9ce4480446ae1db8f2deee15a2455b8cde5cf09ddeaab8ff805e8f99ad498e96ad6c3b3a4e95cbba39a675feca084f02e8c3b147afe58f5fa43d048f3a6c92611c3b1ff373a5705f4503456c8d2026f1a38097845ace4c03a679ab2e40502eebf5927801cfcf8e1adf1a480ee368c42e077a2cc2804120ce863e05626021916fa17ab7cf00e09299e5a3f9e9990ec38c4dee311d00c8f2da349d4b5338d032320fa2dfb6688c8f2194acc64453a3fcad3e176f34c32820b7e3f0c35adc230f98e25d7b2ba34217b9b1331c4d7968d6c62f125b8ce6e2bc46d12e6d2f895dfe5426820ac8bd1b0c436ba0ea7757b96ec03d4945f675f1830774b6123db3848cd9a65ae1a70a53606966c8ce55674cbe72d42ad4e6e96679127482130866d9ba7de2b9a064b3a5b9edc33a3a214bbc7f9ae0b6b48756443180a1c43681cb2bd2e330964fca2f322f3435b5c1c89a41053d7a94a50693462ac86b76c48a509a01a9097e4012c47870594ba61739304354c10ff201b818126da6a2c528661b2bade82574cf3319991176a8956f44928501999aeb94c2038bf9fa25e2b0fbe4ac233582721850e007b4da5d2c47796f498050319d101082be18801ca8442dc5d3895322e6645d8c8646c8d0cef34becc81cc79256d326617a9759d4f75252f35deddaf3169fffec8b24353e9442404ef315d12159c2c2fa0bbb5854dd3a9ee66ba246824be890702c87fcc9dc41d8b00d483f855b4dde245ca04c53dc4c352f08ec2afa19715ab2178c8c8b3593ecebf6cb52dda9245cb6f7a4b44e02231763fd93bc838cd6888b3232fd0961aeb5a4004e7c1b44bda7598e925b4ed83660901f12468b49d249d8b79bc54a44136019177b8aebf736f24cc3fe20300d60d5a22ad339461bd390b849ce9400fb74ad328e4ce334ad011775a5c1cabf0811dee631fa905f29e4001dbda4cde42fd09d7ac6a546d2854a363688ba47deb35501aebe80037ef2dd43daeeb7e7c6f41c8126770fbe35b4e9374c120230a74f52249740801c3fa65a48386f6),
  (1387,0x5a5ffa7806d3af50fea395a1778e17871b5a80f3c634d95f9a4845abb15e5cd9054b0d2bfd49d31a58b08778947d18f365be1e87abd23b7d104996ee8a3fdb4e8a6ecdcbcceb0fcdfdaa9953c173748a0bade2b2be8998e4220aed784d5fbdc20728c4e0dd3757fcb523713561d97e3bc3452bd9aafad5d146f15dd6b0de5b406121784f1105b84e3c034f194b745e1df3e51f723febca2ae4ec29c2c4bb3812e70eeb668d86b4c8d26307ac00a776b89c20cffab71103c0450fbd2c60d6976f225626e135c0f0bbfb3dee48531d2e14fd951b646f66f6b74cdf82f999064e35a9f46b5de8eb53ff6eb53fe8d6a7fe95fa18be0b5c44ca09779e77afa074b1fa152c7361e8509e25fcb59a2f00fc7653d6c2af9bc5c7661cea03eabd8636d4dbc1371430e221078671e47505928cfadd241d9ea7c9e8a3ba821d6ba06e6417396218ae2a631de687b66d8146f04587a25a78f6f5237f4f470a1ffe5f05797511f2c9d2e9dff3449d1153fe22711bed13a29e9243337388f848feee9c0cf4898c5adc33aef498b263d05cdeaf7c018ab3f2c34ad6e62452def7e91554b2eff2129e09484c889ddbe36b98eb1fa338d940895bf264b9407f948f18cbf37c6bca5349d64268b96b888e4fea0a1dc4d8689af9226a037087fa4b2e7610bbc5b0621db10e5e1b4119b0a77480ba0f80ccd8ba4828dbda03df8e168a19d7dbe88f088e2657760a6617f07e801c2f2f861838870e3aeb101cf18c3ee0174e1e93c6d7f9325408178a64005fed1bb2aee3fbec7a42cbb17f98de5e5a3b0c305e7efef8f0c332fddfbfa2b5d3671b0811948fab49be63e851c67151377a611c2add14a0f79f0979c085bedc72ad1e95f5913ae707ce48afb847dc9d368d0fa91699947c198ea5bb76108c7feb15483dfc2e70744857ce385cf5804a7eb86f4e3965571c2e4c9e3e0b8a6fcadb20d2451b32cf6d846034ce0d9be7e18ba6d0e9f51d512bc19e706bfd628e534eb550fb5f469a61fe9b7f925ac17f60b0e4b36263ad8fd126a8dfe08c740de9cbfcddec921f90f7557371bba6b2b28a3b605676367089bfe3c91a3f4f603ce00e122caa6f26c55219db8c7a29a5f4d7fa3b729f3ce9845838539c0df88faf403a1795bb52f650791fca5749fe6f1fe0225916e9df0f9c767801cf2474d99afe4c800d307a26fe51b44c307829c7d2eb5ae5da1db1472a76b32dbeb035d90856651630cac77b2a47964d0907d82fa64aa93ffc920e505db78f9b88bc1f5a95eeb6aa9ca196852b3626c3b7b465ebacff4392da74bd3a122201f5cbfa9117f9bbc0de7e6b9d5791966f2b7f101c36b3883efc2067998ad5925dcf27f1adc64fb75bdea3314ee1d81c742e6a16b70d99a77ecafeba6d15ede2dfe36747d47539f333a25258d5ba4eeaa37c60f392bdc51736f116cc7e7d4cb0e26000682cee98d41c7b7f83f3b17d15ba97315cdb4fb8fb5f7c0acc54e251adf4a19a27918072c8ba49471249cb0a2432f746d54b3fb9c59d2d98e7b76277e5a5bce2729f0fd3da36773ceba976d32e3e8d2e230b3ac03bb7e12d264ef9dde7ce2496ed6fa1e0823e73296b7b6f49c2402431ba5790d6b7a68471d0e3b9a474ad6bce2cbcda159ae7359dfbf7b539b37b7cca056752149d8ad3df0a1ad64dd3ccd9d2f71c68420cf5b2cb6dd5b061e82f1c40ea8070ab71a219c13e7578cd6b263fabc346e6152ca5dc61db61591fee6d2e4b4de17e3f4da18fc7267191036d75cfcdc14419f522f4599179a1adae4b42d1233e495b7d516974083392ccd2720b67daf8386aa9263fd91d97df230ecd1db63429e2c9002b41f52d4),
  (1113,0x2c1b6f2aff87df515e1babaeece45eee545b32772d5d63bfbef311db9c1c806d3b1ccac4aa30e2378c8cd4bb4b9c4f10eade5ee38d0a272eeccd637339b6be3d1c8b2bf2f333999a0eddc77133347ff37cad0206966c9c2a956d2dce783e8392d671699812af03350da1e52df779984903ee0db304a5a4266c30f332389ef704942071be702448240461a18cde34c492063065e05cd54022e7ee2902a5437def175f1f0b0020a396204b9bd05f1e6b156ba884646843c969249194703e4375e204f77783ff58649c8d663fdb2fa028fdfe631d7def94d84c491560fc3e2b695d6babf7cd22da7b4c39a42cc729c00ee286ca88cc102f33916f403a2e1f714e5283ad718c129af81ae651b367dfe53d1379a3764846e78686a2d8ddcc46f6111e1e483fa99e6667529ac99e9134188c6e3795bfad2e0dbc0293c03957e0a80cc6a44987a6ed36e10335e6e701f26aefc740fa0be1ea51b4293b46cb772ad05fc5d51452a3057f177bbfdc35a933f72ad267e427c70a863806f3700f64a26c40e5f7c3018a79c0eda76c38f2e7491e7e057ccb2aaedda7af4cc130b00d92003d68ec7de74b7a7f97d3a95e6e32378713a025c7dcf2304895ba5d8848e0fca2ead011ad65b0fdf80a35203a93e29448c85b5bf205f2f29b8c6a959bcaac71d0f888e0d62c9aa341dd1ce6c32d1ca0fea3ea11d38a92138ffda3b71f045d9fff24e70edbd7e87f51c8a6f06b866a4c6be0afec26d4dd5b34d656763be53a10a5c2aab918f42997016094c8fa115bd9df4c035cef94ea706962838cfcb98651627c3e145ccb11730a1ecd2c61dac4472f467e467ac7651f78099a07f77199b81cdbb1b44b8309d8e0d63a51d64dec4bb699bca5c2446554e461884ac28195121d114de1203a239b1a7096b0da2cc15a2c35b8c977cfdd12c4bb3801ea378201c89809100d9bd20cde8a9d36f348cfe98869866d8ff981f39a3500e1f55d07173ab316ca9ff11be0ea4d27594fc815846c7a5c9af24a3ffa54b0eb58f9cc801ac81f863e62a609944d48b9e2dfa93f3346fcbf44897732ba2aa8688ae1b75f4295a17164a08dd310c2bf794a65a500d2f7253a9a68a5f999d3f9b9f13dec71e9241f4ebda15f951e919ea445a68dedb0c974e04801af286bc60ef733846260f7303e72ab3148b285fce9b5f42ef1c2f0eef2f1d8c5b9210260fea46bf7978e8a7f0941bcfbbbb6f6e6e9174b78acea428de2b57719a3bd92da6efd8ff881c86ca9bc26a41e1c6b6b9b37cdb3b8ea4ee2853ca8b9a692557df581aec92d320b2887b27df39f237f7d68efc7dede6de23f8444d0f60c83236e7e31bb93eb6c8e1f5340f2fa00cb3a1263df3be1006799907487b6a3ad55757e9df2a6ccef3e3ed197ae81a41d5a64f61919e3674c22e392de69f6712bfdbdade9872fe22215e66415f4cb7c6),
  (1236,0x11b1d4bb688fdc29b78e65964c43ee6cd5fd9386b76a8c22bfe78e1eadd355d9ecd5ecdcbe76949dda91e0d65e8e3bf72e38c451fe72c13b6533147feb168b82461e89a3f925ce960fbc07f57ecd3632b2c2c9475539425439f897cf6ec2ebc123fc0652231cf3668fe94b45b3f892d901eb79a3f481867b3ce247125b3426c9f611d2a91cdc2f932661977149c4df3c3110c611c99e1b40d86f369eaba99f4257bf73396eb86a9824ca71fce334df70c19bedd4ad85b68399dbcc114b562493ae31ad68efe0dcd13aa401074367dac212d81002b9a92f033db1368aeb01092c99864dc2918e97993e73134e5ffa2538b134bf576f227b68d8a779119c5b44b56445e8db9f3240de499d77b0e808328d4f09c08964582c177a56597bfafa191db4fa9a1f52cca393b88672e38dd5972fc2498717cb864f7cb16bc79f1369606829163772449b44c3d7dc6df144997bbd78592b6674957e82cdbcbcd96418921b69301ba4ea3864e66def7627ac1aafb6eae9c67999cccd301a2bad60f2db5cb3941b3c27972c132ccff0330ce66b12b068a409f99cd8799c783fa8d66d1d83b75d9caba020780d2038119b4deee6eb48802dc101d498f941759ca362dbb01b0eb7e40b10aee266a9c86b50ec5fad6fc8990ec84a78748003d393f9c0317de7f5f0a23b75dec49332979fdf624638359efde71a933950f70537f856f96a600c5e1ff902817b84b499bc8e85b80d4e4f4581366b7756f3a3346c0eb7554df1b0df3278bbdc5666a1055d9ecbad7259efd4cab47ff20e125848298416d8c1d31e3d6ee648a792a41ea1d310122605a00ea7404e19bd1c649701def3dde97e0f0039e40c96e32496609329b41901a41e3350fa8ff64cd320679bfdf14732269653af5ee33204b25f4c95a252ea4860fe721137df586a55422fc709798cc7cdbc86b18b7bd625904b2d98fa5d06318a7d976bc8669a0633d236c7507c76b70722609b91cc91af99903421848ac8ebaf518c35b4ed83ee56c7122784e95d0897447d8ce56a1f411bca7fd1847c447ce3495b5f1e8e14ef1ee22f35cdbb1bc85fa93af01c1d43b194bc800f3bc5822ec6a09e60ed4cdfbefec587d3ad44866f83e7c4d9318f4809cce4fee67b6c4addad8366e8f930e73d0198fdf90ec539f9d8061ce99ae4269cd45abb3472bf51fd77c38eb9011f85aebc14f9cde0f7a3ea361ef1f19acee573450efa958b7d420ce4b373e799cb92d8735d6bc36132061efcb5b8cde52f1540308f6c812d48ec77369725df335bd8d241c04758ae4831689d872c2004b40f9d2de71ea5f899dc42a68196fce8d0c66f19f69e3551cb65cab744ce93b4286cfb00644b5480013376ed4ef9cc8f8347e802c3d59245761e8ebbebe72ff12de6de2cdd1f3b522390c40062463d473412bfad962bbcc1cad0bbc71bc66393edff488df3f6a7456752146f15ec8998b179c2ade69c69b2bf8bb8fea459d2d6f4c396cb79269216f4c7db9ba4783ab797b8e3421799ad0feac8fcacb9b69bbf62e12070bdb39676f32777efa92925b5cdd3cc12035bfaaa57799996aef335dc66b9),
  (1255,0xa178c76b57fae9d2b4687d473d447a97fa706f916749aee761d7e02bc2fd0b9bd817978941e29e7aafd39c2e296a38dc57325933a053249c072491f9eec6ad0a96a46ebad2e3771ca68683218a366763c1bb619ea3ddf6c1b9abf4e2709cf29b8c6e795fb18d2401b8462edb7b02517d6af6d5def3fb9fe171eef3fa5c7949b2904d0e7361971daebea3e89d0e2217e75bc93d0000c98c7111bca5fa11e440c973803e6170e2c9eb281ad0bfc95d8cebe9d034896f04a2dd9b48045778aac31ea62b7632248a98ca9c3f492aa1d751d9055d92d89e37a8e3050f0c0a3da32b3aa4a4cec7a837aee926620b392865cdf78c67af71caa04587d76ec6d15811f25395b75d8b9e27bcfb3f11badec03e532723a71dc50f9e02329a409bc2dd920707cc479a485ee3719a6122dc76e8a9dcab8788ce03800f035a5f16914712f99a4e4162c5605cf03352ed2749b67a9d79a581a01f331999a55b0865298a9421e353abe1f204993ea68dce3524e91cbb403e6ec20986a75062ed7e2dd8ffaeec7f98387a29c606271b09bd005ed0a2ef45938767e0abf9e9cf67a48338244e7e0b3cfc2ed58da2cc90a7d489bc56a4659db190bf67ef172e7ae238bef3e15ca880b38b6b8ce9301e5cb14d77dbde0a1df305bd6cb602b1520e584a486605cd8226c356e33796df119e74242f09634c6920395efdcc568911725db346dfcc1ad93afd24e89539daf335a931d370e018f053b7f30949f4503456c8dbf04d1308062742f7a60142b8b823d5ff37ae8088914cde54a2b754b848cda0575555c63a431f631422b2e36fcec6b5d112e9a2953887d3a12bb8bdcc7f6da272e924134fe4d3136ff4f9b5b9bc79c88912a9e31bac856752142f25a8ac7b729f5ca6116bf5212e510b41106fd06ffc6b1d5c1c6d19529fd476799ab79b78d7849afd5d03c722cdcd0eed63703abe8d7020e388804886da030ce8ef1858b0997ba18c794488ca4fcec928a0418cffcf71efd7a19252cfab275229e79ce83be4b9021e38b98ad2176f31941923df396de1ed4349f39acca5179b6bbbb402af6a4117ddb77adec816a45b8563914b7378e87124f7e392563abd7a87f575afe5741f52bb8d677b73e20d986a404de333325a9ae6f48b74e56f258a948936f4897c45ba8584725799969926aa15d0bf39baa2e7383bce7348009a4221375f91c26f373e065a8e368d12880df7fa18c207c11d2f8bb17d25be94333e4d586cc07080de3e8dfd3f2456ea5872694d7d9c7c77d9224887830983c6049eb6b7c523797060d65c872eda6ef16ff37b1932747b07f5358ec00912c956f24fb67de21961d924bcbaa840ce2290244578d625bc9bdcc5a771b8e34291c99e60ef303efb77e11c0900ae1450c68633ade41c89f2de690a34295b27791cf698a34e6c830214bf02deef9be534b034b07be01a7a8f835b4edf59d01c1808c2eb7627e8abcffd9f57affb406c32492da64fd9ff11120017b99569d4720b65a233cece9849aea466687c6d6588ad2f6ea96908d2ba3421065291343dbdc01adae4e3df99f16f1fdf64b76b6533a5bc5e530b251fdb038e17abe4e96b7277c7fc40e54d2f97093f40384),
  (1414,0x5ab120f9fd26d962b650d250f366eb942f034be23849bd23d7ff15f434ad46557d35799ae09bc634d8d9ffd7ccd5f88e408c24687c33c5c1308aef1c31b7dae64d383eface2e594353835a1fe4960b510c3f339ef09d6fc21b185675133ade7e3078614bb51e30b3048063640cfacecf0ca9ee2b21e13c24261ad437123fb60fa0a45c71b1f3c52af0ca3f530d7f6718bc6f1f5179957dc71b6c5d6e3443184a910da06ca79b4f5622c89887daf487bd74c1725aa713704b41935ab61895d3eb3f6dd8077c169a4d451fb8d6a063121a1fc9e13de331834c00205e0746e6880f180130ef63e50b3c2bfa1cfbdafd0794b510510b2edfb3d992c8076c167135f034377fcad2920f02ecc394f19d937b75dc5b2fe69ff6318e40c9dde5a85ae2ddab53e8b3c55b0b1b23349273c62c4400a2fde6305e09b3510119797a96100a8596104e984ed5bcd021bc699a40735702dbbc9a119c7fc6cebbe0dfd08e7a5e77879997d207488c8eba4fbc1b44ef4881eb06ec191858035c264eea3697c43990f0a63c721ca625e3c5e64fa81ab1d702092599f3a0865f520202d41fddb41cfbde39338cd3482865fb93bdda43fc4ee3526369058d12eb349997e34902bc71cb464e074be992fa25a93eae1a414bf5a75a0e56280a482e1db8888e36b70d98a3fef2256a3b0a5828ac3b0590f149ac8139e324a50514ade41cab826b7cf7b84764b5116fa385a39de9e52cfe6641d36ed4e3dc1051ca5ae7a2869161d8b090129ba7bf14f40778eadc76c3f7e1391f8b139df4fe9133249cd171e9cfe7a4414b5c98f4c07fdbdab5b0f2fc01749d1546c2474c9517ce8e5524e4ceb6b1df6d63af55a6c843bc2c9fbd8d31463529259a72adaf8b4cc1270a643e43270522dc5624763b7615d01b99cdbcd21fbfdc9df64fd0cb918471e62b405e620a2a4696e870406a1e43f20499e6667333494ac48188e93792d595a4cda2cca011a5896976ed09b261a93ada5afb75226551645ccb306ca958483aca174623f85c26538a7be1c8d14a0f82b5d73f63b91067d4d3bacb1147036f4163e064e4afbe47d4b876d8d05994396291659d589afd1a2e1a67120067dcde0efef920cd4f8b066eacde55022c1e7bce43d26eb792be8d6cccad12b413776f890188ebc5cdde638ceafa2c687bb985322f2d66d756cf348b69eb79e2e8a462afc0e8143dbc1f5ed751bdfcfbc2ee31635add2d846debcdec44a36b68bf385e1c423dc1237dd94ac29559de0f03b758ce3a55dd494d80ef39525de30bb7fe45d3f4c5d80e64442b6f36adbc688887a8bbce4f6809a3890e30399bce7987528520488af7c9f18fa7636f8ff2fa74ed2f8bf3a5a774e331059c0177b8cd33fa5a46a0dee319babf5aa13a5488694f813ce0aea3b031ae7b3bd5ff3b6fde93207c11fbac0dedfc49c65eb9652b21c1826030874ebb7809ea4ee2852372fc1f441e9817ff4da7664f62633c924ace666de66b40f1c9f6ed9629e72843c60ef733ba63e5fa254ee96fd1ec5442fa089bc2436fd89a5bfd685a964540b6105777f7ca44c03381202b4940de6399d483fb94b18aa5e1038bc1f51db6b3355ec0bce59afd2d6f6ea97ccef0d2ba3421652e98b36fdbdd8f6415d4cba828a9f50d103378aeea5862d8b85bd3909fd378ad47532fd89a2361ce8354c725799996a44fea397e85cdec001dfab79378f3f5275dddccfa9115681d39162a59c45cce223801af18ed485779999e523dede6de24e90ab8cccfa985e6e6fddc24b931ed43b9a5fad3a71a466bf93d0063b7b84ef92da64d34c12070a06ceee655a74ad0bbdc6e3356c6),
  (1127,0x4ce2ef2aff7f37e2dd607743ae388d59ecc13c2cabec8174e29fe52d36b7f92cfe74bac37e9d636050bfecd371f073b1d94480e0de2a5231fed8da343ea2ece800b8b1f274a46eee65ea4c78befe5b7a5b864d6358c50971883c9f57b589e301f9da7ff93a3a452f8301d2ab88c2f71919a8f0ac3475d6ac2a71c21c6c8636359493d877e21c403f1992b918812f619d32d8a33a47c7d4d76a2202120177f53c1b4e97fa95f4c939338fce225d06714e54e18f3132ef23b3c81b9b89358533c1d5c7080aeaead1fe5688ebf076f6d760c0b3a5cefb46e937bd4ec42caf72bcdac9d3a58a22deb03d7008cbbe255adf1b7ff903c7d5acd8efbd59e801c4c5b54e0589a95ad2e2770c85afcf2e1c1b457ae7bb208a5df7f8d6f7a534ebae1ade691858a8566e705374372d21aa6092f0e19cb8ef189c03734be664fa8b942a705cb309321c871a578d31320e44fe542799d693de62b4e74d2312a3ead2bcdcbcd1ad2c17243f3ef3e6dde9d8a61e0f23f9628fd2e18761f5f40385274671648fe77b5a88d18c7ba3ef6951d0e916b898ddbb529e58455f85d2da8e039c8f8113db867659215697c413a105b859395ede657e91c9c8efae79769375207afe7f3351c99e1a3cda3f28bea448d61c35bb1bcb9163ff3ea45f0f9e648acb6f7359b6f75a3a3cd92a21c1c1362d287d1fd507f5fa0b37c086bab66b6f498b1fe55ac9b37b230a0082b5fcce96e324dd37507f3126933cca843680126f6ad6f1e61a919bdcf330fea44de436249071835a4fadde128b1c7d0c8cc7f3a61214be9f453fcf940d23ee75c77e0e763adae3bafe552a679595f80f239b5bc36f00468d7d69f6029ca128fd7c8579ab0d1e25d8302df4a1bb8cabcc9fd4a9c0ea31f4e14a9e5e6af237f4b0456ea587ba53782cd2e3a5b4ddbbee0b6b01c06bd7995b951b5a91d7ef6ed22c7a3e7e534aa40f362ba6536c4b5303a51039c1536039f1334053e7e56b34abe9ad908f729c100bdc36f73bcc6045b28cd8a73cfde6c92ede6dc71e2e8832cbee9f8824baf4be4fc419914e4d76a625ce71dcfab214b305e1a3a9591a1f4d02f61a30ad192b5612b434ad61eaf6dd329d939b038e15fa1b54b2d4add75b4f1a6d092a2b6069a2639124fc95ee4287cf063d49907df8d62d8317ecfdfbe55bce2933b47c9d6ad46562b26911ea49a5dadf14a78db090f09a069d866696392ddccb73411ab456476bf3b9bb47193a96ed893dc1273193207cb526719aee335a916343edf6f6b7a5d8b0fd2232c1f0db3707cf6b2de22f1541a466686fbccd691cab73db862fce84de6667d44afa17799a496ac4d050411ffa492dae4a3cd7aff28659bfec9df59066835fea6e79252edd8947e8fec7bf45925301e7273b4b2400035adc94e3e12034ddee3600b062f5371bba6b2b2b128fc782ca7238dbc6d1e36e1a44),
  (1242,0x55c0c2d95fe664fea4770c9910a8971fcda0de472449b05572d062d6dfbcb48c43e6edbce4aeaed870567da2ce389c3191b16185f334873c6d46c77d2b862b826bfe25c2a8ba1c0861b9a712f7661a704fb1479d4961675d3d70cb385641ce544489acefa62f02b71ea0bf72e4b8eb8a2337f6356e2e880a89243ae9b224b2c8d6059efd6468435fb80fbcac71dba8fbdb8df8e0239121792d4d2a1e0b9b564f9e03522f1b6379ad53e6e4ab6be290bc43878ef785f84df8d84dcf2fbd10fe030b1b3a21fa28f7323dd2788ef2b333a46080414bc761046f332ed3978599a0407e5f7c9708208cf8fa5d7fc971fc6f600706b2c5414bf7a11c4ea4ea5a89a83959bd9999a74b5baf11daba924ede748be87bd616095f16ff2d2923c3779fd4cd378e37f9c23ff3ccbd7271accac48786e7870092a0b9e3e24fd8ae64d1898cdb5c9a77e1397b7bfbf2cc700e395bd7fbac4d962d665658d4046f8bf42de2170d03382397a5973c2e60fa1329f6f717ea407f1023014b899f8841071ff13f48599ea404de33895ca310d1d245d262bc53340d9dc9d475273a6a828e05e229a1b79b89270bdaad6120765b69db7b5ecec40ce336cd8b133bcd292d66d9ba7f2a896ac5e24d66b9de8716dc76f1a60fa757d03830e692585ef152b223411b82ad2e0e44e1f5bdbae35a4f46314cc469686198d6d7b70ce1e3f9bf7d68dfb98986fcac3424ace896298a0b4aff4f5d30aec00e92ed209473d121df00ffb6e6a49b207f48dc65c316150d70e6800a2706018bf1ade686fbc4b29aa0967a8f979ef32288777351444a8ac3767c0440ea46f4fa91fe040bcd5720ba260994a6fb5fba261188f320a0451ab4450fb9b15481baa486a488af2441250bf476f9999f512be85de671d25463172b7d42e9d54cdd860baec0919616f1619f870cb80acbb6113704b2e37eae770b32b5244abe9abcaea434a032038bcaf8663249693266178b7ff17f672ac967036b0efc6cee2b6a4ce334ee3fcad0908c64d197fd73c60aed740194beb1a1c0f1efab5195381dc6380bf64da04dc00dba9d7e0962c7b2c90357bf39bc36ad6d3a5d6f928bbaeaef01cf5e655e0ef6190384dd71f914d898f8f29a57405e021a1f347e1ffbcb4e201ce090e21380e33686951ee56694dfadac01cdf25ab13bfcf3dd561df0c8a9cfd69d5f406e66cf533cccd56312ade69c99aa3f6de62b4170ef944980e3c7d8e79645e7eaebaeee55a4f16a982462541958abc465a93256997430982961d57f1c82c3d5ecc685b799dfa534876ed348ab23b5cb943ab569add28ac9bf5d75b9edc39784005e3b5fb5a0fabd92d2ff245fe94eea4bbe6e3074be047d450d6933796cfdbcb87d635d253fc564b14ec88add4b0fce65d83701d12fa1b2addb127b833c7c9bf9004b5642f1a57f68dc16fa50ddc645ee733225d285200279336f6b738dff247e06400d7e7a931c6d5a053a2caf72bcc8f20746ecb46cee4e262dad8a763f1b8440b34f54f5b521d81c708c6ede71499ab5fcdd7d0066656e9494a3f4b0a7284a3f28da2bd73dd2eda78b43e12025c196fad8d2a20006f15291f9a16494c079c9cf1fee4d05b5f8392da74d19a2406e907c60d50fa9199ac9d4),
  (1254,0xcb78a734515fcb532ce25719885923fc1b1714329bd622973b297b3923b71926e98a8f6f126b2693fa16b6f49840eeca69124b3827d9c08bc33a521cee28b2bdbb4c0182f4b4238b997999fb903062532c1c63db38c529fc2701c2bf89cdaeb88f1ed3939f4f4bac415672a2fe1e7c75fc294009e140115f1053d460ab1eab31cd035f4e0bcd5bcf291798a7f5b97763b80f1cb6f7267d5c40c5fbbc40d3b66c18a382deca54cfea4a2ee29cc1222710e05f3744168502b0bed687167e1383ca545e27e5e09be580312e7d49a925371893cd1b7935f6550e247ebe8bca77713f6320b58895693e9efe6444ca9c20b1e32a640599845aff249e835f547f53409bc0b419aeeddc23387d590b6b6206900faa9c68526b71dd1853fe468003925e40f859a92e3eb99ce3d83996b0ef7399987156b7b6d3304872fb2403f34dffeaeee09673c2568eee60f2b63425bbd493ebcbbeb177069859181f54f1b9b89d49bfbfa6c5b6bbfc4e63e1799a4e4a6e66b46a7d4c67bcba4b88fce1fb4fd4f8906b99b8b913090711be35a9cdfd17e9511ee38de5211f91fa5ac9ba4506df3caef31c9701ebe08a78c8dcac85736e3c49ee0fa75df37de62ba0291bb9a3792b66112ad2f8a5de1863ef4ec85925346cee4e342278a98cc9adffe5e1dc132a2bd7f08470482266ba170f9a0b60a5859bc56a2f36435ddc243cde75fdeaa08ff34b1ef314f194ec8b7d286ee32347ed5a2657f491cb898b98f6f48d1743479a4b9bcc4d1aa92c744a040a4d054b893b948c1073ebeecbdabdc36f71980acf71d368ac89b70f6b8460b9159084e60dd9b8099ccdcaadaff245c13e756083a18371c4e6c25fafa7778e35906180bd311d7f56b927ba9fe2b6c600ccc49bf6b4191fb46e73082e85f010de051623f0fdd6818e3446970ec826c0d2d96f267b97d5a6982a43b1d1c8d21758c5bdd0fc94c83433bcc66d266f2dbd5fcb5722b2832439625f372f132d388a77bd225912c6c257d03ebf7de71a34dab3829e9acacac4358564cb21e69ad33ca3ac0d7679d93824f1d8b68364ab267d720f190fcf32f3e623bd2f440407161b57ead32ce819a8f62931b53bfce91fd9ea434656e975fab9110487168939835d2392499e3dc6466a3b9823a96e7c52660ad0d2b5f2e47e97cd81c70afc269d106e71ad2ff24b3391767d74af31c6fcbe9ece58402384c24e206952ea1eb6a22b752c3dcae937958361badd804806df1c83c6692baba25a9a5680bcc259d2540717e95bc1240c8c782ba418108e97b7ca747460d8c9bccc56acb3b79adfa92d8782d08b58408a40e5ea44ef4bd18ae4eff325bcde4cb04e946c6f8ff913bae88d64593a0a88e70a3e0d9762f29d18e782407a14d6ec81f5d2da76f1170918972a178c6342e3437d7d0b8d6b7a77e50495124399c75e664222e1fd4ac392d2e4bbefc225afc6c22fd92d278b54ed6f178a9591b5f4cb526799a2496f38832fc44803a58de1f94ac595988006a4166d6ae7492da6eddf7e4ef3197cf34a9fe7a86df47d7a00d03b792461e0c23fa9118b2dc1deeae976d3a77ce849cd20675adaf526b1594ff1fd48ee),
  (1113,0x1c478363eccddbb80e40930aa0b7499f231385985241c45466286f766e6a2634ee20cc1ab458d622b016c03a470ce933d3795e6461ef5ca7fedefdef9f85eb8403cff93fb679475addbf23174767ef253e6722968844d3f22ab70cc3f69b689a5fb3f7f0aaa311c0b28d630d432377179ae96306dbf09097d17d5accd4b5cbb9fbc2e5cefefdec87796b93fb58d9cac2e6ffef1b1737fdf1693a5ed7e1a12f9895340834d5c0c767eff8697106ef7ef16170d0114f2db12a77de37a3d029578896cb995a5a958bcafde6d6a4520b9234bc28c7b25a4cda25feef7615b85006f0ed9f79f2124019e01cf04826716c9fd095dc7f09498791a71c55b5d98e155fb2ad03afa4255bcc2b00901945c2f8a33a9c3c6b348318982e1e6c4a187ba87cc5624b59366f6442a3385fa2f2b519a976e3b654bf4211b31d0da2f372f4a6f094e162618a08b6fd49704d8f94e7919baf126b2693e2ad276f19610e3edd70162d0033313a914ee21f3a5bb130c5af1fcda8e7acad91c6e3ad55391f52d910f9fb5d62c4ceb74488f089de666ed879f56a32b74abe694688625ac3bccd2d6e017008edc4a18f039a52895d23bdc34184df1073c6d89a262098545e27349a8b4d6feab744cf50811f3eb4691b8c4aba3b7b9ac52e09c40bbc24e63e020724b1bc54a463907cdce10dc5d74482a600f237e7a8695af19b4d79ad38fc202c4116092b8f7c6a4146941e3732f4393850680bc5f4811973ea48fce1822fc247b0acde6ff33c37fe8061ee2fab7a0d126ef3331eb83641afb3a6124f471fc45cd39deb21907ccf575b428fbfbc999685038c5f64d70601ca49cfbbd1d8a984efbc48ac146d8de6b5724cb5e7d2f9cfacdef92440f9f78b1c84a5ddc2c1328741bb12a40fda674b927d1dbef327948f7999dcab5bff47c7e0e22ba93a6b9bf5759431f992c877bf7bde89d0a88df892125b61b9bd81a0255a2b88bb792682f2be29d725208a6874a839637d1483ac2835fe996fa97d5bcb1b0a9d1f5076d44f737ca03442aa60d48e7bcdcdc49f94ede61b497752daf8a5de50b1afa47b991e52b340d7b930df9824782914e92075438c9fd590bc6466818fa9a569903b0dedb52d99d0a676df6c24d0f207c2ccd27253730a2640096a68da222ae63127bcb0825a55a3bb98dc5e4fa89369c8b6b7f925812325f743798e1f51c7f51c9c96f36dafe75dbb671eb286c9b3f1bea41e334bf42ef010d04bbcb08c43cc12544e3204c1f17315d12343edf1ade690ecc93a6f059a5b7beded6f48d3d943da030bcccd7999f76c1453771c7fc4044096439be4b6b920c5ee8a72c6925bb520e5fa93a9e5fac835f4e79dc462d1cfcdadc98e2d108099a393f400278bb699b465049c2703bc34),
  (1478,0x186c74702de4920f9d2de49647fc0dbdae7e8301aa19d8b7b092fa57a4507854e1512432c3b7dbdf8c3c57060c4b5877a5267c9a6c5dc1175e36d50ecdbf9e255709a4d4de4cafd299c59f06e08af9f233ca54564fdee3ccdaa78825c5ab2de298bc4dd07a7354cf0951659cff1fe569f6718f9a63865a6e2c978dcb1331570b3b02515b5c4287d7315a352d4d272eef70762697e14ec2f34dfd90ed8cb9e75fa3ce3f83385536ee4958fb9c5cb283e2ac81ca26ddc256f68777db91a7f073932819bf8e2644fad7bef592d135e875e3941fd464ebf1ba30f9cb401b2c496aebdaf15c91a5f979d6664613e5f93a7908aac478c9711eb94fddbdfbdf23c5952ec300f9b71fcdb75fe4d8a2070bad924e3bc7d513a7184528e5ff1f5821c6aaf8b86973a6bf3d23f5ebdcfbb3ca3ad6e917b34ec0a8432e05f4f6b88cfb195c6bebebd6688e3c1ef7760e39612fd92f5d856d77d98a3dcdd0be6e45d2dda9eb9c237dd8037d5af0996539e7275850a914ea39fdf3a92984701ff75e44e7e4bd0be14b9f75cac4ff57c38a4e5a8ff8d5aa0f7c1590b935ed63cfdc61e74bde4366b77567451917d50635ab13ee5109e0178e561d55078e6daff24b033bb071becaf299e7e7d10d6a05d071095968bbfd69d17c9f9024cab507359069d221dc54967dbfeec4c4983415dee37983e49ef7a0dec3422923b10f3b47e1b15a4043b5a196f14ca97391370458fa30f3e09e945653e76e685b76f2acc784d531e10654c273d07aaaeb7f3c62f3333cd2e96d311605a1267c06bfca5c26b067cbf5fb5d1b8d3ea25587b8a2e2cd601ba5c697f9b537f0fca571f39a1af5881da69fe414ca71aa6438322b98c72f307054d251bd30af06494da1409317db00a0fbe269861874bfc09d258424c8dde68c7dec21c06af1dd93091fafa2f29dddb379983eadf2cb13f1fa719c65170d375ef15981a57130334ac1ce0d6dd1137960e829c7f3ce0eb308e687193fa9c6c4322f7399915905893b571cc61c1a56af187cd0973de26e03223f337f69fa987f654aad596ac85acff6931737410c8d203dee7e2977facdb1a106d1e68b7d23aa12c12c0d8ca78ea2027ea4efefb107038cc73020a983b180608c1e0b2ec0e0bf2a333f29f4861b0a3b6b72f61b51072e9738c8e1bb0f57a7e51b4566fc9f731b688d9d2e0af5207c2ccd4727d7358e2511a14bcd5d818af80480bd90b33f4c22b5788b970964c096d848160366693929b9ac5601472312b5842d2904f94e928f1f564581ffb7c9483a0fadf3de657e91f9ab0fbcf87dacdfcac73498504b67a90dd4225d7e4fbe4b499ba17e10e349767283930e653152dc22668dbcd95cf73012ceb3589fe291277d0292f7166f34b2749b45de9840aa3f63202d2e7498dea0cb5840e9058b7fff82b048bf6a753e46f2795b47c74cd007afd1e96a211b7926e5beb1cf747d488bce4645148116615f46a7d595c02881817dc649612403eaa76a41e334bf41f533999aefcf2621e640414b6c1af5ea4485d88b5267ee55bb634e78e84bcae4561a4e765f43654ba2661070df41f5e064abca58665df206b3c2bf4fb480042b1ac2a2e6db4ceb84454de2a5222b1dea4c97d01a68a6ef7f9c3f6926d2c2698de4a5642f1999a0e32260117ea4eaf9a58e4146d6a673cca8c35ade92a982403a8034324bb3d0685cddf64adaf6e9cfde8449798faba03cc2cb5f83b7b79c526728f8fab5195b959a55f08bcdaded923c121d7740ce3e4870b40493bccd742f734ad1137e0e4b5be294f8495638ddcc03ebf3d435e9a0a7cfafc6c22db8c987cd55fc2f7336b52d4b4b839130613bad3ba54bc49acafa2435a4e936ce1224b6cc97f692b441805c18e770a),
  (1289,0x26278e87ba1250cd0cef325ab2579e290884d920e2c5e0a3d1ffa3bf49bc7197c2cfa98ccc4d23174bedd240febbb8856272671a3cf1e11f871b203d393a021f8840cf16f90c47ce7f5646b052715b1432c4cc231c1f51c89e44005fe471044c239198a06d68e4585669f105d5f46a5ab939de0dd22f91ef23b1180f04c9817054f5e167f537765debdbf76c5d37335d48da400b372fd1bec45bf70ccb5fbc95d1cc7d6f38446083472eb24871a5598ac5f9cc2b58818e5dfd4ad136106fe8a76b8ae3bd45c48bc94ae6106f1b4d837b2708393cdc8084e060d249db8dca39175a8f9cde58dc157ac525ebba7e3082f055eafff34a50b8a1835a92815b89a373dd464c5be7a84bf4c5ee635e4dbcd2679b9df28dae2a9ff13461dc5e5d681a522a27cfde62b45f9e77d4e03b39d201f31c4f71a907cdafbed58926e038a1eeee171993cad6be6e71e613a245d84ed660e6e686fbdc96657ded6f6e96fca11d78971c95e66591b9b98ae1dc21e26eb79b7f620e03863732ad3a8fa1806e5666b5fa3b7bd31730460a844e3bea9c70dc33586d8d42c654fe542379ad4ee3c8618b1ce20e39c382ba0d65ab51958b2dca8c54818a1670fd230123354b3e26560eb51c26ebfc8a0da75ac72e0795ae96cc8833065095aa78dcf325eb2f2726e6736b26fef386d6f159d484c9972ee46d4a5a96e737f4e4458fe7183bcce5c3581981a795cc9d74a496ac3cffe9634cf42871f6610f2b3225ee06374daf1fdba25709f39c37e6b12a7a18f7609862ddaff7e824df258b5b8601f40a62f7afd9639411c13a077125bcf0ed565f0dc98ee220e36bf718cee33496ffebdc761a560cdfb2072b7927d8b16747c011b733a466b670b7334fa8da63a10aeeeb1cc4849a4baa6546edcf1b2263f2cf9fdf28a2f126875c03c26e2c55f0da2cc20184a70245c1b0b632bbb1bc3fa91f363dbadeb3a84a17360e3592fe511c44463e63c9e8e17d911e04000eeb45cbfc66400ad17d5accd70ab5b8390c4426c1bcdfa1c09726bca069560cb2d396b174f445243309f316ca9fc23e118ed9ac253ebd896a813d7289ed742201e0d8ababe694d224ca4f8266111b1cdeb3bada78922ea848199c2ebf6ba2f8a4afa6ce98277c8e6450e56804782ccce7efe79e2eabc3061de791393faacda3989e56ac49ba6deb33910096659b97a5378ca5b5c987ce91fc796ac301d544f352f5a0aa769d9f5074a6b75dd686d5953e6d6e4fb1fe9d4a5292396a3089f52f84983b960d65bb5bc65fb53ba919bba433f4446f34ba93e8caa3ae6a8fa3c7b03404924832238aca1904e08ec589c0e6b45840818eef3fd13a5ade986508c33d79519873db8c936df8409ef1cac3ae77ad179912ad5ade34fee42d681c1ecbc9dde5c156920888993ece0756f359dbad719b2873168b5fb9b79072265d7f9e63a18faa7cca8630f866669207ed3b12e1a018b0c308b8dd63a89c6aa9feae658c009e990ec63803030625315c982b9d2dfafdf67bdca66d1dbccafa2d6d337910b012d93e3dc7028d9592a109451087f666e9034a291795be477d1f4b364c6f66141cab76a4a16166bfca56e3fc21d349001b7a8d2564807d54ee6da74a3971dbd5d09b2f4960b699867ca1e64e181010060be24f400080f60e65ac90818f4495fa48d7f56d37790b36407ca231de3816f2ca),
  (1304,0xceddb51c8bb0d0b56be696b8306924638e0a829ba22aff410dc54cd9010e00bc64b15cd5a4b5e6e33d6e213ad5ff1e83ca62f2f1d3447d7b23eaf19c7c38afc21f4d6b45b82b54ace674151973448ce6e03a4e24976dc244b8a82f415be59c82ae891da4a92b032818350dc4ac722c683d75b4cdd0b9bfb9dedba986f6eb6d8d675f87840e27d9e096600da5f53f4f04b1528b8e4435b9f1499824a966feadd2915a42c92942ddb957b38f6484b11c0913953b0804148925b0025296f99191b9a976d7c419791c2a07e2f1dfc39ba10b0a764a7284a3f2aa55603738546c4a488a98b1feb27fb59311cd7d07d46d017a5e8b8b754bf88783c531eb6e3164952215d06777790a270b173dd3f8bb16c5f859d6e307799d8ba52f0d0b2dab7e9c96d384d92a29490de8b3324a72242f26c52f5381a1d22b12b6b7d1b80481c0a656cebe9dde60a726fccc7d1733040649e66fc983641d3df39d556e6dffdade35fe4e75ddcceba4f9f771929b8a438d2accde2b52bcb5d1665747305023071de675a4fd487716a1d200782a4518c4a308b12671e73e3ebf41e55bda16e35fb79a365798ad2a97b8fbcc58faf8f085627f95c3ecdf9584d752152a56e0df209164c278d5839c74bc6e5a06001bd7fa3b3621f3e686b380fb646b32d8b0d1a417b956f36e96e08b1f159d490a7a28f9cd66b9fb2c5ae96b70722709031e52cb644de2fab9ef1334d3b11da268b8f9ec5446f0997b13b66cb7ea4366567ec7dec82a4743fe94ebb07a901378cccd6a4f84c16f8b6d5d960cad49afe9bfa5eb456ea58769583341c3fb1bcb62545970d979894ff1442072e245663a1fb193747e935b21a4f12d9fd53e6d8d61bf256b38a5c846de9456688fdd6d45be943771b529e86eb7192efbf0fa0d64dcfae73652ad5b169bf080dfbc8263a55edde6d274d3bfd09daf33198e3526799a265c8c52381203d0770d79a58e4e7c691fa5b01e7273c7cff35f988f9c5941cb3561db3d4eb17d5b3d7e3453bfebd00c81dbb3f43a3f9f80ef2b36255adddc887e90e26dac30f1e975f8fead66563871be704b519102ccabd28d6d7f92583525c2c5655d0fca286b79a68cd56fd7e5f43f742e6308a4ff993ac1eff01f5abbcdd166338b2c9feb26807d256572cf61c41b00b2ffc08d3cdfe389bb27d4b064f8089a6e30ff579bcadfd4d2cd18d6d3765c783f4801d2591093236e5b03fda7d4b762a0d345447581aecf3b4d6f9517e6bed77467e50e25f2559a9b567c79e6b2b2b1c658fb6b83957e1012e691e94983324ef65dbc94b00b7f29acdf9b6992ae87c2a4921e24ac63d63b00328e725bc9ba45fb93b5c63b521570bc9f8ec4abe8f5c35adedd34c1f427b406e655a75de39178cd27f93bd2dd4b79d8ef0e64f4d047a9059a5d496cab69d28cd2265507a0f966697aa166182f3c58d32ece8a98665f996fea1eb750cca165dadc9645827c20d68fa872d2003bd933a313a12256ea00fd2b64392dae48d2fd0a01a96a673cdc85e657d23956ed495282bf643b7b5bd38e78244aa660f793b11ad6634e7e5507e331fe05e4a56435b8cde5c82c9d05e63d46e37371235ab134ef090eba19c90f9f534ad123792d594b),
  (1129,0x7e9e18fd38b7ce01d6841571c51fb710a61bc53cfce908271c52e143d0e0c4d2087bc6326d98a30779ee0da4048eb1f5ed35c0dd898ff3896af896925d7710e10f8b8875782bba0b01c1ffa25e3227e88603fd00e035d691060d25afd874801e0a5c69e56a31a9c67d506f1e7ed500066bc14dc5976155e3325a98cd1aed3d4ed00518ed5623e31593fd57ff489eb39fa4ffd77246bc56188610c5b17ee5005e9f2567a18ff3d3d620e4088859b08e00c6e1f44d7b0f7d1c6d1e36cfca5fa1a522907286f1893c4225b85e3333cad85e274e458d04bbdf47d150178a221c18ae941125090a7123b1c9ba79d214f2bbeabff984e37e148b74b72ede389027c579990149bb12e360e3b9dce2591095a75a90a3428490717157369e190038fde65ba60cc9566393c67c154f3efe839bc3b9684aa660172b426bcdc65b8f1a73f7dae87b6013c22722f1b9b891590f2bad58969b827dbd269ea40465e62ba02ad1ad5859dea0f296a6c10d0f85d8f8208fe0602b9c3aadcd125e35c38643c8223fcae9186e87ee8e23f9391bcee4c23594918014b06de6b4903c078a4c6c3dcc5e257cdcbc48b4332aef37303ac8b22f90244ab04b8d7ee4d66bf5b4f358c48523a983e12ecc98d9ca710c06767c709fed3671a2c875df6f7891c0591aaff418e95a62f71bccc8356c16dc7b3b4e1a3078d56b0f50504b87a1a25f734751063fccadc629f95631616976ed4d0e0e3fc42ee356fc75ad4845eb8a820d90e5f0cf2cc0b3ad59399feca29b70bfce56d379625b7afb2f484e12d49f1ea24ad2612c430aff525b7959b5abd91488485a302892189bdd9e5763e730215a288470a11453d16f444c916ef80bc4a2dfb67b14557fcebf4faa7cdc9569324967c9d3f71441d1b9afaab82094e0acab3bfee4eefcbe9d5b6feca2590c96c40b9a0dec9fa197297b8493b1fabb66c743c622575b3bb3979b6358be8bea07b184a5808a5aa7c5fce976f348d282e8f8d0217fd172c208e849d80f0d48f25685de64fa9137995b8c96bbf2542fa91179c8c8823cac85e124eb4477d32baf738f30f5779c088ec4ebbd6ad46562ca0d08d56803ed8e71047fc6a8927b9050ccd2c725bb951b52aa9790064c46f6a5a3b3d92a91056a5adc960f07e901a50c67ee7423d32b0bb7056979b6c6879195b5f1073fcc9d8e434656e94566925bc92c1728fd7999cccd2b405e6124750edd4709292c9314de1b56b32af4b6b7a4df7ecc70d826d2be9abd2e30aab73e291c1a9051a5570a7ce2ca55a5c91a5447d3bd29ac9bf0b6d72461fc642d49af5f8da1b56bc7dc23197305be1a72994b699bca7fc1f0cc95ff96200340a4009d0dc1c89824066cd37cfea391d80015a6b340879844bfddfbdd80d6d3760f9824061c4a5d56ed09baf090183549a4dcc7fb5d118bc96a579b69dba9ba2dd9c7f54bf2fda9bf0f297e15fa0faa96ec6e85fe2241cca7bdccf3332d4770a),
  (1511,0x5adeb4846103cf13db51672ab8a95d81a6424e7be63999b22e208ee782a0153d5e78ab93595f4cad264b43f84615c5ac6f784c04e04b361ef03c6ca3e2dba991531e3fd6348dc8813719113b1119c516a714bf63de963acee5883e78abdf79b0ad8a45da9fd19710bf0b3b1ee38de535f1393ffcad2e2275e620608c1781e1ea4fba5ceb4b9ff5a91650663a0903cb6119c6ad199b1189dff45c4c7c50309e24f9bcf1efa0eb555ebb6d89e749e279bce253dc55fe56771b872e36f69c80c56612c1cf80f5c1b42ef719491444c422480a139e1d9bf5b5e1f7c5b0d7b88b308eb581962b3ede5c6e6e563a3c63977e3946fdb171731e3faff8e3a41453c68fa8a2f1c8e0e224888bc1be4cee16c4192d3fcbe98eb56c393ef38de13fc65708c38988710be6c63b072beb4a0b4671fdc4c4bba2c7c3878cdb8349b89165b9afc89b9775b8395784856c8d2f7988fa83ea45f2bbc012dc78b529c5d0a926125c6ccf0dd7b8da3e37a28d3ca6eb6434dcef40f5acdd8609fe0602b5222f39191e03471db98ad5277490fdf8ee8b6d49bef126b0dfbbdbb5231db93f70d11517471ea4490c78119e098d7c1378589fc7a42d205b87b98bc4af408adadda52cdd2c8910969670507db67fb15f868c5b24a594c565226644c2ba1f94cc178fae90f301c7fceb7ab4e55a379b97893c899160c28ca5a1464bba93b98b234b15306757d0d6b38468d2dc2338b2cad61dc17e49178a7845c0e4a5e355e03bcceb4660045349400805466a91f565a93e1e9ddb7192d069c0530cf8cb4e117b0c411b1ad01b98587032373435ab124ca9c7e51920cbe0e08bd4808cbccd74585603453fcae842bc13c49eff2b3a9123176758fac7447ad11c120d794bf45e54be7bc8009234628cdb487bc1ecabbe40933cccfe71bfad53e6da587af1d4b0799d4b25ff5b868099a031ac849df615a2fa81dadd8880650ba0433cd2c725b5c37dc603b3b0b10132d528fab59a534933d58a1160fd26b00feb8613691f3ce3b14adad57fcf53b373096967863f74679ccfdf406fa53f7ae59ea695c2a8755a4cde4cc01b7989568ede663a7461d9c79df933cd1b72c139dd21d1086a0aa6bd9131b9d15c1d2d9b7735c4ed3cddee7d89dbe73cc7183d8f5366069c53a32b3a1a52e36cdddadd5edf86c77662300be1e57718384f04031b5ed1c75760a179405c031ff2f6f2077a3e9c5ac658368694e48e865f9afe3e9bf3f5a18917d25dbab021ec737d68ef333cac6e385679b5b9349416e00d109fcc0492fb8c98ab2d83fabbcdd0b98bba287995f18b854656e9794089b875f833fca0fc707fedd53f840639d4a9d766641d21c69536775ac4ad60a2f323920aab8c5be62c29f12baecd2331793cad4fd3fd0b109bae6180965d04eb9179a94ae3db6488e448df021a569ad5d1206038140d1bf630878f5770c1a49464a48350de4fa959bc5775bb5bc49a70a528e5f43bd87bb9dc667ef40c1a493b71992d489a1f3cc8b6b73748bf2b3bcd18bdcc6bf18427fb5c34f920064645e68de4b56b4cc37a7c025f699751a60cc9566687bb98bf49b130bffb4c47b48beab0b4c729e4f7ae03baf2d44afa2ba901ba96b7b78ec598a910077732ad3ad48ce391b8caa29002cdcbf41f51799ad7ea5bc9bfa2fc1c24e4af3332d41c5627cf4f78ffc3e729d203b799e3cc5f48ef3238d6f36e9a608b3a2f07d474b51cbf47774a2b35f9b8528d6d3769ce848971adf64889bc26a46f34ba9339569726877cc853d0acf6f04ab6be2933a47cdeb48f7323ca7a86951cab792582e51f6ead325f405e62b4486b5bfc917fe7585335a77d4a66d130001598ff3d68a2002c6793db699ba1787ee7fa92fdd715a839bc6f31c6921dbcd30f7048c4951bbf1e64fea8ef4a6b3492d6f48d2d16ecf9296e0e4e520e09cc07ba28f526b2350de9496a4e48e9ec5e6566b26fd4),
  (473,0xb5a6020af3bcd27623f95cf8a596c15ce4f52ef6bf4bb41830adac2a1b51718d47b47e2608f3a796e18c13e667e8e910a600c0a36f1691afe560a3c69c92ad1bee6314c1a91b9541903e8384d57428f0909ba85f4c49ec456acc1f9f30e392d4e8fd4c35fcbfee8ad92f1c9c9e6ae96b110661afdae8bdecb26c5e1cf7a5e1a255b8f169bf09a0901e9731f0184a6b45e54f19df11bb919db21c96ac4b54e99d8602d74636a182444808cbcc57406e6880e300605469757e83ca5a9693c4997e9e77a06e0d1bd1468366786f2795b3dce303e02d004a52fc292a08070ab7625a17ec7cae0bc61c6917a0be04e04b3349c82e5261c9598f5ae9f590d20048e6920cbe0f7342b259a62a6e09039c87959ea1fd5d375e34f2add30664ab3159ae3359afdad12b69c26c9930ba1889ee671894ff736e287cf317d0bbcc36990b45b6e2d12c84aa937a95de63a58a4dca8c8bdccc8bc49bcb69dbc49c2402b9568b39f732cdb8bcd4ad6cc818d9b97e996a46f3346917ccc)]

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
  let block := digitBlocks[i/64]?.getD (0,0)
  let bits := digitBlockRow itemTree offsetTree block (i%64)
  decodeRanklessBits 21 i (bases[k]?.getD 0) bits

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

private def itemTree : Array (ℕ × ℕ) := #[
  (322,340),
  (323,329),
  (324,326),
  (65,325),
  (0,1),
  (327,328),
  (3,7),
  (8,16),
  (330,333),
  (331,332),
  (32,33),
  (35,66),
  (334,337),
  (335,336),
  (2,4),
  (6,13),
  (338,339),
  (15,17),
  (20,24),
  (341,359),
  (342,349),
  (343,346),
  (344,345),
  (31,34),
  (36,40),
  (347,348),
  (48,52),
  (55,56),
  (350,353),
  (351,352),
  (60,62),
  (63,64),
  (354,356),
  (67,355),
  (5,9),
  (357,358),
  (10,11),
  (12,14),
  (360,375),
  (361,368),
  (362,365),
  (363,364),
  (18,19),
  (21,22),
  (366,367),
  (23,25),
  (26,27),
  (369,372),
  (370,371),
  (28,29),
  (30,37),
  (373,374),
  (38,39),
  (41,42),
  (376,383),
  (377,380),
  (378,379),
  (44,46),
  (47,49),
  (381,382),
  (50,51),
  (53,54),
  (384,387),
  (385,386),
  (57,58),
  (59,61),
  (388,389),
  (68,69),
  (390,391),
  (43,45),
  (392,393),
  (70,71),
  (394,395),
  (72,74),
  (396,398),
  (73,397),
  (75,76),
  (399,400),
  (77,82),
  (401,402),
  (78,81),
  (83,403),
  (79,80)]

private def offsetTree : Array (ℕ × ℕ) := #[
  (21,23),
  (9,22),
  (5,6),
  (24,25),
  (7,8),
  (10,26),
  (4,27),
  (3,28),
  (1,2)]

private def digitBlocks : Array (ℕ × ℕ) := #[
  (1373,0x1ad737b69a067afe69dc66e583665ecc21e688ec8e07a4c48fc71a036341b6b902858424e5cdbd93060c34d7d1f313d0c08f13b07ab493ab4d8d2e14e4ab376ad181ae6971c35e2f41f9909685c04decc1df7a1527632e60e984b98bad260b64c4da12062fce6c60f61b602c80d5177bb9fa337b99801185199051b0f3e60860cf87ad3012c2fa063493781baa0f529241034fe64aa40f1d46e9dcac1692958cbd8146620eb39382c490a70bac8893982e6553d60c2abae456e17e2cde85f0044df415c23060f2b50123e42c80826ee0b7c1729b8cbddc0f8b4a0a0241025bcbb9ea1373899f4f87b3e0660ea768400fc01608e1d42b3b4a62c16bdba4637bc872cf460f698afcf917b0512bd9373d697670fb77ffb7670034658775918162fa1bfc5b7226cb9f4c7b01a3e0661000dbb43690536e056302be70c80bd6d8fc90038417ac6c84c3f8ae85179da2e667346041a204da97368d390027a527f551258310dbef7d6b173113a4702d32a8c093a170824e87c908df7ced2434bd0dea24a899409bf83f527cc31ec25b0bfa6641e481d871da17b050b93b82adc7435c1883bd317100c168f47a08a395ee2f024e171ae59c3d008f7876c845d029ec2200ce560b0134b81a9892918d9a90217f7bf9d0ef277e7f324cb21ecef77cdde1024f56d9632d643dccb997d03b24c796f257b83a891b5e4859e4ae19ee14a09c90275b6b9d1177869cd841c59e0325733caee8e1c0019bf6ca84af8f5bb9c4f2c279266e2455bdf3176e0a10d5aeba32596c3068f2ba3528c7b428ff2b254908a58c813d2b3cb00cceb323ffd87d0bbff3c116e156aeba666e58e1ed45c4ec2e435363cae0165ff655e58751905795138d51dbbb6fa4310b4b822afb4ab2a4fb4f20e757b187e12bfefe8cc9dcc7c337655abd65f4548ab0558744b15bece17bb9570aec2f3e659570301ceb49b53c257eeaf69abff8d526f652bc00690231ffb3d3496b819172d54fc38a108e685ce45a29a8bc854d9201bd651227360879a353fcc2e077de122a7e3ab9290bf3e4a2e3f2e1bc1f461b64f1ae44da99efc4c9bdc1e0c178fae6937d1a407429c76f3081d3fdd5a8eb9f05187ad879b0520fa17b8729aac043b9b7a846d8f01d67202c99ce9a970b9b007358ddf4bcefbe8cb0a4d608a72375741c7cb02c5d4770491733d7bdc2d00b05224031312351f7dfb572a929e4ac20e78f9d5e65a0289c5f5478c3c916914f01b7a497d05b225eb55865ab7a9590332acfbab736aa61223452f73e94b22956cfbb4f3c65977578742ae65a640ef199685820af5242d116442ad2f76667829210782e6854c0df1dbf2b18c5e188fb1fa3673991f19eea24d91e449c882ca5df613bbac70e05a29c10b40f2ca7d25398ccfa847655b2098cc8c0356e7bcb27dc2ab9a9752d48b1c164ee94833c9645569b61674ccadcdc73e3e594aa5ad74eaf4120957e52775091e30d07e8bd5b3d80cb258ec21046359eaded871e3e3e0cbca40ff467b3779908103c6ea897d11ba1df2149e45a67c474c7d6979893bb61cbe97b60e22915a4dad7b6f69dbdfc75ff2eb6af3bb6cd96900e37aaa0fd4824b8d6093bc80f6d5bbb449a3b235911287fbe38627d1b5a8997303d61bba13a7bea8b7b3ece75366d638d69b6b77869efaa85e0f09ef24a0884b6a8fda3ce6edc4459542960f086095ccce92558cd5eb67e4e1efa2ab3106614e1a6e13546eedd356388de48669e092ae60fcd3d83caa2),
  (1486,0x35069f3d2bcecf2d20d3a29c32fd8b9d2ac0c81db351f44277e3fa6c09a2cf2b1d6bb88eb4b0b8685da0ae55253ca9cec414feb154bc116b402843f051bec9ef6b900fbb96706dc8b51fab9d5279ea8e200038d189e26c2347a660cddc1e228cbe8301544bd9f7fc14ee33348c7c9f3a244bd30ce5a3051c5f57ad9fd3773421064e174cf76bdc2b6c0b600989fc63e16a61ef2870395e092ac908718f101ebd617f4016403a8c2bc0847efb045bee413d8a4f6a12b7133e88ef38922cc379f4cc4b4ddbc86d45ce9e9db00e0b15270da0ff33d0a393e5c57b87d25a32e65fdc80b64d80cca6af4b3364e94004f87610c7a9f3ca10015913677c2e84fe482fe2695e11ee37609e6e9bc06a08750caf1dd8b72b856ee71ac3f11a0205b8b17804b2c729dcab8bb98684225c99189077f0d1fc309305cc079e53fd1804c31d8f2e9b8c5369f86256b102994ed08866e7213d3eaf478039ad84a05d92e7d01834306def9f7437b8077de4b469347bf4008fd0943888153ffac2f4de0805627e9dd5cde4f7cf83d61f45bf63c22605eef8d7071a4871607f309739bf61c0024c36c5388806e7770064810da4de9344b43a73ffdcd64f229027fc1889ebc5d2bb36807ad5c8bfc8335864b41df52e7c3a81c2a8c00ea01c7e380a751ec10700f5e10b96e16c400322381df32220c72e5a29b8b134c9e753cf18f74b76f3a7b25a2ab01de385b1076857ed02d0fe19f120321f97b26545cad34703005ce454c3f1a368bd0e0432b41df68791140c8a55a79cf2bc3a15732d08a685201b7525f48e0f2020d870402ea391a18c02357f2b03aa261b918088b2e695668a0f69911a840bf60fd44732d42052b1554b20665f42f70b1700764c8f8c894f42008c1e050072fd2eae2096c09642e6f0754c7ee7fae05a42bfd95241ecf53713d13781379df7df7cc59a85dacda853a7d23abe579f6119a1e90f8a32ab55805a3ca7d25d8b004390ae4ad226d7cce87f282d96e8b2acad1f76e113c85050c1a5d0dbac3b70b7549658188fc5afdb98f84e092be82edad36de8fd6747f9e20840deee6594a416a200e67d18124880b64e08fcdc9d641e7de40ff46860f01c1c2ef941ebd82d5e2b8b101be93d4293f40dc332bfd541fa89173470715516d866a1512c9f534d9f509291c1b2f7ef52aa0dfd18dd30c83c549ccf67ca91b284badc6fd9344796f749a7af315ccf7b9d632394d7c83af7d1b39c45025cd92c8523bc6b5cdeda6819ea36e1490b44591532e0e1d84166dabc454053408b848e64210801d1ec0f2e611cdb2fd187ddcc511d07e65da47c2d9e4116efa687842319efe078144e074bb9efe3206676969deef89220c542dd3d8305803930b68884ebd6548bd8f419de3a19d9da6559ae6cdad38d3bcb9cd85d13ffb9158d907accd93e34f364fe29c02067ba564b9b1ab7b6b775371514515f380915a3da671ca14fa96ea55c19bae454e17ef115d6b20d084d49638d5e53a0047c9cc6420d10168c9ebf4ddf7319ea8d5aebcb0812de5d8c5d88401829a60fc38c8143caf67356f8d31c32e70463f7cc5383a89e568419a83d54adad3960b77ffecbe0073f08d05a1cb38de003a1ce1f12bc08f7af020515540d1f03328bb6aed2d6bb4aef0fb823074aa1373899eb77d8383f7d197ddf735c743d58eeb7391f9e193708544077396309864115c4053d660b9e752882dac377b7c75ac778623f98e3634b7b4c48154751f19ce60b9a15729d5ec483e4d46fb40fdb5d9eef2fcef0d4d3f912544ca4efcfe6499643d9dee7bb6a8dddfd385681083b0a19da4a38690e5f4da85c9dc1563701183e8d70330dab7767535631a3cc0b165e0ce690e130b9a6275cea5a916382c8f7e8df5b9bdd6d4b9bdbccb1c472dadfb49734999113b3052420f29),
  (1455,0x576bb911ff8f4f99b0c6cb11abc8349c8ac42353ccc66e72197fc5fb7a2a4d06751c9b9df6060c0e6848d47a0cf868f935bf9d5eb4bdc4cf93b7da1052d484c358c048903670b04fc3f4f8ba832db9005930e2b8c35ec2da3d703ac376899642f2d2961185d8fd1b6bd20689bee640c5c401fc8ae05601e1c44ccb0e2deadf62de92ced3c7a9a3f40e5898128fb0317bed9f27697984f6021c006f66891f4f20497e883c9865bee018bd92dd4ab94c253ff9969c94f8ae61016cd4c77595832129ffbe934353fe759ab1ff3d81d966fbf1b116ff24788dbfdd8d96a176908958522941e867d5ba2bccf41d5e029617fcf98cfa4a75225b041a1446f433e70f4a4ff9d31d6be68a234e003da1bc8ce3d7b26357c5853e7544fe028c3d9f0f587d1554b2a47860b796759bb70956a5652e659929d86b50b74f60d254db7349abec0ce86242dfcb1617e3c5a9a4078f70b234c94936f331dfd7df56e6e01721b75bdd9565486d42b9b9c27c1aaa56ea3b53356ed001dc1bf3b579d9e51a66cf26ca60ff9a28e3fb45364c408e03de329834fc9f15001fa791d3f422e417e200e9431a49da07b26546a15fb262ed2d1ed30a274ddf27ba78229d3d92e6dc0189def0bc0007b0853d682a5715ee249ba8a84df62e74b4968fd84ddaa76f7fbe01404f41525a6eec1b356776660c6d5b7cd72d531dc9f370238aaa81a0c1ec9bc8b03bd101236b466618480d7e0060b5000374aeeac84308ceab6bf310e9806ff1d63d4b9b45e47d328973e0b891aa4b10bffa5f551409c032a7885b40b8870e87c868df7ced243cbd0dea39d4d887707e576a1918205fd30235074de3b65a8285c9dc16934b003b20037b74a6192c2d04c3ce2c8be9f2b9be15848b44f47841387b2c7c49149f8c8448cbb2cb2de4854226efb1ac3768f7476d342340b886ae989028c2a8902224ee63eb7442fae7fe56773be5643e9dce7bb4cd024fd7b69fdb4823be2eaef7070499495ce0e0fdadd215c8a6004556cb77bdd956b3a97ac008964ac9bd6cfbb83d68f5a5eea2b073ac688f8ae712941c1f4c1b8f2f727408edda85bc4789eb4dda21fc6963211cb0978bc183232c88e99908258a8031780d6356816a342b8780e5edbbe27a6f0339517d427768c63c88f165e9d776c1e55131e3b908481bb2088c0c019c8b9c1559e918feb15013ccc1f5b5795ae1a100a988c4b33a2472bd5b3f0a2e3c7d29df86d3263bae07b578df1d04237df3f95429482251b09b463a623b4cb7c7cec858119b3acc4e872ea0eabb070459ee16298afcf12fb448d6c4697f27eda136b0d5aebd3830ef707940f0d02673b9c283ca5bda6458fa761d5caa4a792f586b4de99f9eadf1199fd6858e6c373ec9dcc7c5be62c1527cf73c2887d1a9aa3b67eb5405814cb7b822ae7722914a8635a711a9eb9f47492fa0b6455f6efb4ab0334ab122170f97d71bfc3d82aa264e172c952535a4da9ed73faf7927f3e0246fb3b506f49477306f83a8d0ff4f5705243cf9cac0e65b38eb91e42e61b546ed17a1a7d1286f9889020436be8c3696bbcb08450eb7b98ae07ecc964aa08f8cf7731c6504c3f28118dcef8bd8c14930a419514106af3b77ccb021b885f7325c67d982c92e7a487d1ae2358094e1c221d025b6a3f84d2cb9a173a6d6bdba3dafa576267d09a6e4578f8bf9e3880b1c6af6346f22234df324523dfa01737c5f67ae8684219e79b19ea8fdd3e865f485a38248b99e9273d2e7579ac3c7db32c71076fdbe970b530b7d19e8f5bdf3176450f22322639e9db6f7538dac8e50e09f9e629c1d448b0fd841553a932181c28e6f3e59e46457d19d73a22c6ac6317ca7bfbbc8f64f3a9e78a7e1c31d4ec678313b3102473),
  (1514,0x1adfa2820742d3d02f751874ed9ec993e2b6b1f5a20d12c34c2783cd33b7d4e4650e9efddf7db96f329c293a6ef098735e31a3ee74fcf314e0ea245c356021fb0b3ae790c0c8e6957494ec1b08f8d4ba22c683bf4ba74fa7e1c31d4ec4fc572984ac5b617075ed8485723ec209155b2dd8e23f262dd8ff7367043dce8fa2757ff1b9d1f27df695626dd8e00d3c525a585c30642bab954500509a664089156b6a636fdb1613b4149f3ed5a0575cebe4f7789b772b7bd722d47e9f3b3cadb6343d8c7c78c487612166d5b5d5c9485f9f27ac0d17ef68804766791e54e29060f75f5deadc076128eb88d5fda5cac9591bec5d1960b493ab51c65326af5b3fa6ee7cff6070b2e1a277f41bce212c480c27e2f76ff2cb46b7913aa88302980bcb06eaf4266ea98e894dfe56134ed3e92970c18001d091ce9f5f80847efb2f06b803cea503f6a38f59cd5cddc16d987dada03332f73593b98f826824378815f987e7cb24b73b585fd3a7be7524ad05549de4568ac8fe011a611a066ce92f964f3a5205521732cc5373100c7df15e75dcae69bac2c059ee1486db043659ac591558193e00634e08fa71c6fccc7a040d140eab04de8bc7ba1b70e07ca7feda02934b79773c1c69ad4306ebb7c485b7e08c1dd303c2740ecd434942bf7cfe5411668f9893a4872564d7b84ec4ac6fb5c9df29caf5b5c3870083a5200cfbdcd8b1fde0f4c1b8ff89f06414b5321a3551a1830585b5f6a418c5d441a4824856b64fe24e84fee7d19aa4941e318efbc00df103675edae5d3a49fc71dd83d0aa1cb3e56a99e04bae2d9e4ab06ba2d9a64706b1ba49fcc4350ab029c17e01040b7bf8e7e5bbdab2560c02600e9ff57e1aa0db01627828b0e8dd010812144d5011bcc624dfc5cdf4b3a9769b578d9de428dba4d2ac7f7a5ccf53dd1e40830c28afa0ec62049cf2a256930cacb00c5bc740ee652e6fbbd0133d102883cabc67aa356b870e0947d83b3e5a7b04954836a8e629f990898a21ab530b7d19eeb8683f7af56cf402cb346eb58694029c18755a33e61a04ce773b9571711490da3c425ada295884628ab15789e53d61eb4b57bfb0f74a41dc1500aa188685f721127a6eac08a3c0841e0b243cd98f77b74ece935da1036de7496af3b778d68fe114304c5d87502e17ef7325c67d982e5a1fa4b1afa06ddf326a0c62f13866e7631f05c820803bc5aa0c0e1ee386db5a4da2f739fc3d497a0c8a55a7c4d0c7e8d2c9aa377b5996043229f86a717ac86d83d0d8ea78dffdbc5171315fbdb0d3215936b5edd29963ebdf3265207fa30796447bf6179f290a01447e469de03d57fe269005841323b41c9ab08fde6ec338e092ae60fcd0eaa4ab8c6b0f1f64f5cfcb935f50b5f34798bb22b6b4bb5bccbdff2066579059b6adddf27c38e20edf8941fa92c2ac973abcd61db851cb08bac4e0402d9253c8ff0b6d63223ff2f2e19da7acadba7d3fcf56f6d8ce48d07c048be8f69857312701491c9e84d84512eadbc8422594b20fa7d9a419cc2457d9265c57b89c65a0b671e7caa4c790a44f8d5ba967acda41b1a916ca14a4137ed4f326976108e681d91734146c07728b713d44589dab21dc81da53571044265f42f70bd5e56baf0955fa62ba85cf79d4fc751c9b9deef95c67bb9e6c0ea1ab02c9e4b14fb5091af64fb8952b85c81b868e05e262a0bf3b2e03cb985ef24f0500fd1bbaa8928476b4dba3c857fdfb13cd3e5731b049964deb72f6f277e7c149297831a3742bff2366760e0922e9043f3a761511bac0707e6c549c6af63ed9476cbe8b45ea56e29e5bc86d52aa5aa3c9522f58b9c2adaa3f6b79d6deed325230c746c3cefbefb50a74fa0bfb0ef20f67dd4b9b77f4b1f47439c3673991f12e6c8f2164778d6b9bdb4e192c8e794e8a7b50826e62b81fb325933ec8f362d1b6),
  (1287,0xd61cb2f50e68f607545be86c1f842050acda7be3e9c40d836210ed530f35ee6e099487b2e2e988a026e0c5366d5e7bd82d509a1c3eca43e1002a1c24a8cfedc22587a9880705ec60a07e549d4ba80c058447872200b103d67bb939404c18d61a9ac088d2e4eb271fc129fc65e70707e662cbd0f90d1bef9ac9666e704f860cfa51b01633e93332bdea9ad6900ce9b2512bd864c3f83f05ff47a3d0744427a39eeaf53216f7c760092f5ece804560e0e8e665468840c1e167b88f7b6d48c3d836b2dd281a686001e0f48fbcf0edb04cae660f6305ccc1d985dcd1bf7e1405924671e508ab77079a54b2535f42e70753299d6d4bc0c0953eae680a48a1a55127f804d61e24076f7e92df40ea93f61de89305da0f1eef5af7fe8d8d541f83f533caf410c8068db4202afcd0f3c2080c5408500690e6a18e34702c556417d8e21430764de6c5f4ee9c0299fe8d775b8dacdc5810582a852859f66308c15259ea0cdfbe65ae6b249d6cd50d36009001849bad8359efe116e84373b30a2c1e56baf0ad5f2ed80d4a269430accc83477b00eb6ee73084435b991b44c88ff1c1245ccf66fab48801aa557fde319d32457de65521b231871dccd0daa970ee2c7c4360f47a888d99db7df9ceb1ae110df733ec3ad19840da5eadfce8011ffcc59ee4123e01cb819515f9b5b68d479cff1f9d234521753bc03fc4c206e1ebfad7d57dbfa74551debc0174400a101b41f912d12f131ad7d1ed3041f021ed316888b8b686c0f49f3eff9d1f447e8d9ee7a8f60a41eb3423fb73befa32d0818d4ec0dab50225dafdd019d17a680071ea55a16d4308e521b50ae6f3f0ffc5d0de40c1660117b6adf89ad38ad8e5ef8d8057a0b09a7f609bcc2cf7c1983f2c617c64be9ac65e04120e1dc72a85be8df1270bac10d31775876efc9f7dfc66660c85f8f879efb15d3d0db7f3139baaf19012d44ea5c7c9d62dede463fdd0d679ebbd7f201a49d006adc883eb5c43db68dce1081173ed3e67f26fcdf461b5af6d16f0db9f1e2c9acd00593c0e53abd6f6f944e6bddbb699c52743dc7f91c73942c7f776d343dd4ba967911c6a69ed5501f460a4eeb6b5cdad2681916681335b7694e744c88f9d8544c0d4c6fe28a84ce18fbc6adeddd67247c6b632104ddc0c422825eea645e4206b71fe3a9e0a6a202e03c2380fc7c868d360ce1a15519f9f059210458fb0705dc0f85f681afb48c56f64e2f71f91c70e05d6401255917addcefb6bb80a02ed1d0d6c85de64946c2a17277055a6dfba67b9f649a261d42250d76823aabff2062ea1373899eb77d83822d6897143733dab137084acfadbcb3df61ddcff0c0fdca051302bf5e12e31b24c7917202e60e70ddd9ea8eddfb2ee042c77099ece527325c4948bb57b1233ef7ff512ae6efed6170127c8a8dd6a265277e7f324cb83f4464739a6d905126ded69b68a302bfbc8ce5660b24d2e26e59c26e1236d51e2a1f0e318a88479f967dbc81e3ca5917d3e1ecfa0801907b4f5c141be4fb4531d03a4b962b206216f99211aaec2824cb983c36d18e54ced372c9f19ce64b9a1572cf56f887a6646a0e676e65c2d4c2d09b42111f03cee67b9870c4c9ab7768f30c960e824b93bc91d42903c5733dad7c56ef08103104e0569ccb9bbf3112773964d4927c6af3b375c08ffc3f3e0a41a977d84ff1aa37749ea6e2a22e0580ec92ae19b9eb22e6937d845cd4),
  (1296,0x6a8fdf29ebc2046878ee73e9ab9e94c5262972c8a028709a87a5d62d3e9737c2905877d37e226005b1a32596a08ba7451649564090df613d93ee66b0db2eb1cdc5862b3f2e24257de97a0257f6176bbc07e0008b14bd822ae0b9a17b1a2e3e216b3a8679a04cf661b7b01ca2b43c21d01bbc158fbf449260ef6ca6b03feec41cfc1d18badee65fe650b2810cbdf37a0a9c50e2b98ba483e0e7fc6258b29a46d7d5a90fdc7b03b226fb3d22dea4202e8087bf2e0baa2a6e61de7024a699855cf915044e1b6f30d99a4f1cd59eba0c07e77e7a89573630f1a6558e223e391b18805d4b3c88f85f5c0144cf59149d821af5b7910d68698140b99731704fe817877adbe0c11adb5a75e849cc7c49f6472fe14523e08ecc88afb3276c2248b7f461e779003a4856228f69304726347f8f0def6a1827653bd262f5c0669881034809e9c3130184cd2830706f2222911a69876a13d8c92831bed04862f0de805886c9066efcc9eec891efe41abb946fb9fc52459fb3a7c5ccca3037d6406ac3dd402db2143baa8e62c1e1a67303be01a04e36ad0926d0241b786fecc853188305dc6c57c5b55fe17db43a6e9900088f92be8e92c70a6d37a23e4f15915a4b7723139f6db065a485de1a9e786cbf3b3180f6ac76ade800ae6b4a1210811f942bfffefaa3776fe54960e8e5eab2fcc9de48ea167d983e8c1737b5706d61e31c9e39a4c7fbdd46c340a66f12e6938f9091bef96ece80b9af20432e2120421a633ac1d4d859e062877da1e87c23db7e4cb502276ed08c8e2169f8db72c69c7af24e8bf79d6fd8c792a4558ad1df61fcb91577738859215632e07ddcf91686b449f3dfebb025a317b180cc8f31a07a3ce934881e55d241002fb89f670c887de498e1a6a7ab7c56c78cb19fab15691d9fcc5e165fb72ae15db9cb39ac1efa027a4d6beb459471cfffc80f0441d4216ee47c6b4bbba4e1cfffd18bd314fbb358a6eb02341b7e4606f01cd2f4d030660e70ddf56f9e0378c6dc8b47e6d1c532dd53eb45e3e74ca244f828d0f3e7c50264303414c0dbe065bc65eb1b5b5bb5e31f39f0459ee1486855e08e813b323c9bea0d194342b94b21b52089c5cb3e7b1564879fdb6b5cdad2681b9ed64638f38d8360d081a98c20f7435cfdc2e69a5c0ca8b9b48c6a3da7e85d9e25ad5dca3ebe8c3155d718ef1c6e71b1b8ce73019d1301fd3c73ef4fbb82d1da80c8d5115502b1a5e58970cfc5ab6bc2d5418049d48c87707e45e4210ece89ad2ed4048fbad3fe33e8c1493438a1137d97de07a3e2a31870d8d541f83f033a43ab3bd7f20163a6edd78d75e906f4d936c87d4d9a0e77a33dc8343ede4ae114307f560b77e7d748fa77099ec9be8c85439bb930526cbaffd738383f23d9b9d33f73e2e6ee093292183c2182e7cb2de4baef5a6da2de52e6fb06feb0aa240884b7f8154e1c203a313ab5307e0b620f5526596039d322c0838aa10d208e03a3cddac701881099d1f24b2e2876dfcc4e57b03823a37ced42043ed53ab7b67e3c8b48f878dcf3f4c64a4995c4beb31908e6932a2d51e249e25a3a8f7c36f71f81ddce897e8cbcef959481f95275af6eefd2e6fd1a15519c1e127739a329d5ec54ccb029b147b509b9c4cfa2ca8b7d03b3d5bbbd6cc39f0c41d1435eee1377114c4942),
  (1348,0x2d001da6547fabcfe5443d9f0b997d05b24a7ba99d3ca952a05c7eb92c77ef3487f6d06383f5258a497d253b06e93a28bb6d7ad98af19f6a30d8b711f751570628136dda3aa805d1dab9d8522c1cad2f751e6ca75bb5e31e3e98e7a93180d2c56cd970625e9194342b94b7f0f8522f63d5a5d3f23ae0c2bc103799e085fec64d86cc8ec9b01442664425a47b7048bd9aa84b7b3193b620a6bbdcf7693a13339621c35fd363370044c4c8826e267b31d1e86ee0fb0cb99f767e40408e69964bdc2248b6db2fc8162bc95a69200660d17ff586e2567fee9d3f4c2ba8101f39f571dd515fa24dbb6405277049f78e70f1a1ce6b7de85a0f9f69d62553448d1540da3d7be3ee16f50a5833333dc4cacf88a49b94034036a7adefb84c6f427f8dab7e271374f0ed5e964252e6c75239d25ad42df7138cd281f829f4447d366d2d67d5c0b9d36adc2402e20254dcae4ddc33187340d1a079460239c836efda624088409cc3fdd504f4c28f93dedb7814c17ac3107988b280fd1c34a41b8bb1841d9a04cf698383bf0a78bc0db0b74f1da2b281aec271097098e46c8f582214e884045342900022181239c6e43973038e7427b4e1c9f0d39bc868e41002e66270d9ee60d0f5af7c959efa35f8307d111492374c4813e561ef8927c8bd4c5f83d148b4b8c6aa2eeb4eb461c6d34039705d515fd05714c92e07fde197be6e3ebff6eae207bba4e3c08185a0638f6b21d03322b74fb39aaa0783c9f4455107c66d0bacca1cfd303d5c081842d0c79a513b5a6a16fb509b9c4cfa1b9681d512d81a6ab3e098749d7911731757215715e0402f6f6fc8189523c3fe5d418a88558becc6764810b880b53237d2840b9bbabea671a18cf10186e893698d1f3f1aebf0635fd19a9347b115414016208d28d5e01f0f92ba781fc1c4afff14000ee64346f346644dc7c87f9201ff4d92c4600e660081380774dbcd500cb4ae21320e8753639c9fc0041864e606ab240078a9915b8135097037a26e502a2c64286b449c39a5c1ef222ab40066f2177c4109d739b4efd42d0a149ccfa342a8b7a86d95aa7957d3a050e5d5087a79ecb480ee561ed5342bc63c9cbc73efcded6fefbea308a5ed532455ff00f683157fa48790768a387bf2e644e19dbb9acfa285d9f0e10ce649dbb3dc20eae4f623f46dbac3c4e1f2c3c85854ddc168c9f45aa19c1e0a4856d5e42a1ee7c1c1b0aaf306f60bf61c35c46dab736b5912d22646d572b4b77d0cefed067870d6c1e4b9a626ba795237778846daf745e648a36fa47e78aa226ea55ca75476f1ee8eda7c8d2a100d6af7655bbcb50961973c7b95651da99adc6d64728705645f47b490f62ccf25953a8337efed73e3d6ee77df468725f73d8f2148ef1ad7b7b798441be2af44315d242d11900f8a79127325c5c4d6936b49c39fdea3de3847b4631520df0c0549fd1e560f4c2df46e6c46840c0e5cb8def4d6a10f4bf277319ba105b1e39b1d9b19b6594b996e69352e9eae6a8d5ae1a2563ecde108291b6d42380f08473461d80490d6952d4a8b1d731c0c8b7b03b28903cc60d8f2104a39c11709aa3c538f5196a7c84f235b34347184bb57252035794d2efb08b981995fc6d7cd8c463023206fa7b1829261483525cb26a631ab7767156892f0ce991f7cb68120dfd186551854425705cd0a85abcec3fdaf7f1fcfac56545cb0bdcc67aa376f67a38c74b3251931b579c1d44b21190844b8cf7232b26),
  (1517,0x1a977300ce0cc54f44ed8cb243cf9db5ae6d69380bc12aec8e5fc2b599a3a644ce375cdb852fb7c1a321f3a8c9ea9606f355eb9f31e04fd354f9b4a4ff8e0f0521c6c65701fcf4a77ca53981c01e9e39fde233026184a40df47994db6182240cf76f277512b2cb493af4d8d2d1ce0ec21083ced5bad38bda6147c48feee7a25d5d8464739a47107a35ce05376a8f5341e6d77e08677b153d9531d6b7907e5f490a6755f409d7236d33fbba027b05c075550405d800b77fcc2ddd8057a63ce183ad443f568b2cb268bbe5fd766741370a84b030e6e249b8bd13973f2873ade46e7098c09b7f0753c48ff2a903abaa881cc4c182e7cb81e7720ce99b57601d187c5eb9bfd4c6adde16e84738860f79039d18031de49a5c1d9607a3c50bb0a07a4afd1144f8ab6382dfc247d5f001f2ada31ca99da6e59594fa4c84867400e3f2b48e47cb8c74c1fe3b7d81a3e88aa23f909a47e56db517501de8ba4b3dd893730e1a9ad7c56c6ce68a40eae379dce682ecc900dd794b9af30dee0e32e339c2e1685cc3453128c71c1137aa00762290b824e3524dad661e7d174733d6463deee53c819bdf3e5525beb9d1132af73fed58abc4f2946df34b84587e8d7eb6a0cdacdd12a3fed03f27629640dffaea5a9d6b57f2fccb207dcb03e266790474042951209211adadabc6ced39a3fe3f729f360c82ebcb1f902a4f7533a794d8bdc1240aaa7cddd5fc1ed56e87e3868a50de450a17655bbe7e803a63769281ba7960c5ee20df016f090041a27498ff771705ec5fe6304036d33703f59fff034340845f6dd007a7757fb100996478566a0409e2bdbfdd8fe08190d2fdeb460591b763e3d9b2d484ac6669ac7e163e59f0bfd8d0fe2210c841274d4600e3cde058f8785a4688394857ab89fb0e00c96e1c33d67f8daa5bbd82d5255ba50c060432930720d1e436ba17879d26742a1acf9e2e707e7ca7e49d270a4d98360d07f1e0da7eccc61b840db437ab8bec175c9f70745dd5a872c5512f5a5da7b25d911731be5a277c7b5a40561242bafa1019dff8def6891a0d8db7f80aa0031405a11cc5bd6f7feb7e9e5ff712f68e803b7490038f9251b5cef8e1b1eb9ae844ffe8d5163834754dcc0e9409dc1255cc1e1768c78aef635de36f3d5e7f2f636360e473b33a764c3ecc1e038c6ddf2dbb16936b4db77ccb5cdce2e6df49fb532d5dfec32aa5977d5be2ec983c37ee3d8f64ca8b95a65eb17ef732590a4188c16d1f3dfe5f6c14155e1fcb8b896b428cf4681d462ee5c2fb89060f3a2fc96e2473cf673bc92838ed5b2e007867429f055fe69f4b9be6da070c9ebae853e88a180c6ff8e87108db5b200271a296642227f8398005f812bd84b37717b18cf5866ce8f111691c7c9983836702be5494f9f293fbdaf18d68f8320787f2eae453ffb59ad08c17f6b1d8166ed46e3b63e0dbe4edc206c70033b4e0a6da9fe36af2bd09051b6c9fcc936605498f256106e549064f322418d32b1aca6fd9ee80b99e8b98fd5423fe728331a90b40d5c53f3f9510f67c8bc840b173b7ff168ee3123f1c7e9dbff67aa32e4d42183632fba50b3dc48fa4f399ad2ed6ef8e7fc9bb9a8414291dc7c73b53e50e3e7075138cb9a383caac5790e36085318b8fe71fa6bd995f48a6bf727d967ea4515427078b505eead2530c9a85c75f02d11c08507846f0fbc50e8b75795ae1c3df5733dfa37d578ae24b00507a3e1c634216efeea93f462524be929c5ce9b5068cab8b048a05ab89e69df61498b767d25ba8adac3d78ef2023778cbe49d4b22a05aac32c9519de27c18d31abe9e5bc86d42bb7dc1c12659155a5ccaac0c9aa376c9f0a11fba5917d1ed30a61d42114cf2e19d85e74dc2f366df47faa3c1f60fd4963e8cc9c282882cd5e774a611a3f2f3265207fa32f3895eb0acf0e195d99ef9ea8fd97a7ce7f79516f67cdfe8cad512b4f60f356eecef7560942258b567e2addcefbe8cb7d877923f3e59c55cb3c),
  (1481,0x6a0d5c0499cda608b7d161290504619b4e7cba848f906973bf1f5467e132bfad1c015c75ec9a8638c0bec1d405cd0b1ac2aaf8d483991dbaf0b554837a24eb57e1ad5ffd07ee89b11fe4ae55253ca9753e67a75dfe419b6e00cc9f03d75cff805089b57699cca028e85556f5635a67c60757fcf70fd7ffd4226e1fa0df5a34a2dd04d64d07f3607dd483c0493f9e2af13ca7ad3eec4e846d4beb8d5300a452ac1d9177ab1848ff0d130c71cbe86db1bf6499715f6799e47cf9a01740191ff1454aceaca84b159817da2c60dc35f4823aa3f8bbc22baedb9608e38702cb5a3ff2d5ffa74c02a6968febd3bec3a43ab3bd7f2016790457c426b614665666898d9808183d92fa5016e968be80ccab08c7b0552a223fa10328973e0a4879c6a1040b4cdd077d988a37d7ece45cd34b8183a03030012735cc06a4b5b8dacdc58efcfe5443d8f79c3e16a8f9f6d4ba2227afa48586fa4fda9278ad069f15707f3ea19bf7ccb9cd4ea02ffc2e6573a76956064d694f01cf7c88e6ed3068ee3144c810b16c809102152d73da3fe8cb61599da07d9a0fca44eae2ec67301bbd6b6aee30abe0e3ca536fe5a6f56f26d3f2e008cfd5bfb832af9790f6606fd1b983a3423f3e3c8e34b63e04383476e0febd544b55e2b5c80dab7b4813604703e304bef207fa33dafbedf9a7c45c7990f495c019e67337a1600a7d05aa27a8f96c502f6cabb87a25d414b530891f1fb7c70cbf6a79f3ad59210406fd56c75a46746abbaeefe7b25385e7cb3ca84a94181a8b01579079b3069126eba41b35ea277923f3247ac04049c283caa2a50cd6751d69448366ae15db94f2066e6e54871fa10cba5964a915be0346afe306beec65c37db116afa33dcd19ab9d4295ba0ed9448838bd1ee8f9cb98b83c56406cf3e8c8c9c00dba66b4bb0ff29626bdd20e522f63df79ce9f4548ecf283b7b3f2afad21b021aba65b1480aa973ef3a672a08d3d7b236468c713a6d117112a9ba560dad38d3bab0ce50f3daf9ab8c643439a3ca897d19a00285a87b7f7e6754f6b5fd10c7bec8b7e750bbe964deb4bb319eb49b5a3c018ad04bc5d1cfacd026787b6c22e9518787a3610c60d4bb4098aa30ceea0cdfbf90e3346d44bdcab26be6c6795b5ae6d69340c86f8e11ed1d225b5795aeb888c6dc4b0978617a01e1cb8054d2bba699e2c808e7580da26046c97d3bddf4df56810035428ffbc473a6658a4433ef1e4de4d202daa9653d6c7dbe2f65904fa14e5dfb4418411aac942da34206da5eadd4b3d8f7d7ac1e985a3e2ff9f059139b5a68d869cd3fba7e34526fa173a3f65d1b86a97067f79f7ce7132d31ae7739a0b8401f9e7d1cc16a93f465232340dbd949ad6daf207a4e9cffeb148ddee807f6b6a8ddbd66447e594b996cef1c212c8ebb4226fb2d5e4b9c19d4a00e3e52e69707ea49dcfa7b059414db77ff420faf81fbce1f1abcee9de58423622a7133d84927721a3155e4709f33fa628f9703cee4646fb6323d83e6b41c0a5878423bfbf84e3a6882bb8b020ef75c1eb77f4c710990c2532e28769bb5751da8423844475f116908da8dbdcc9719f662b90a33b4f2173222907d06d51e537f9c31d8b995a4bb0a4c5bbf4fdee3f32fe6272bd6066162f420a6053ca34747201fbf36b9cad9938b95a6a62e544341ac3b67f8c9f43e9ed5c0669eb6b4dbdbccbdcfd25cd266458a3cd94c3b058af29d5bdbdace1c091c20efda485a22c89e9b19082764548dbbce441609027a6a0f6b887a2f6a6240889d991f19ce613733e8d80b0289a2160c1264575e2e60f2e31b24c796f22944ab9b1eaf630b30e31d2f428299d59024556ab0cb51c37d973abf6daa3f777e5631877b1a0183fb0aa4556054ae7e580a38),
  (1403,0xb4cc80afda37ddd33fb9625411b3c678fa678e0de0314f8fa761d5f238f733f33cf51ea9eb9a25b08f03ff31501f5e35129a957f7ec1c1c3d83d044238df2d58d8d2d1b99c798b6f030001d4f2a3e8962a0dfb0ad4780e3121cbe97c73f66cdaa31c435cd143f058143ffc8d82dae039ca1e447c05737dcb03ad4f4cecaed331895fee1735d13dda00300e1ee6611e7ac0c86ce99a23cb790da85772c6d7d875e827d11d15f017e083abfdeb689c358c4863c8b5f52dea9f5033a1772bc53fbed3c5ed730bf66e4399737c5c11e01bf92844c4cb2fb07a85ba7e19d0f7b687961755e2b01026d97260c272ead485935ea1c5d101731f931b8647189ee6790e3226858bd646583d6c00dafa949417ddf30af44c1c787650d5e774a44341310179c4cf607d68c135582bf9e40b9087e7c1a4da6747d53be386c78166bb07b883b8386b121de93ab8c4905d363e89629039c307c339aaa30c1b0d9e8fcf045b2a29682a1c0da8826270edbd425907ddf67bb13863a98d6a06ced3c734bf3f9510f63daa3e7f1e88d7a3e1f4c06c5652e65893a7d1523a2189deee54100c9ab22fa3da613c67feed03fe54decc0089d621f4ef7615c4114e9b5ae6d69395b80c8b8ff08f68d88c47068f429b726930abe8d1a4b909980b1a79b0e8f9f6bdac034d275f5ab3527f3c07f16b6bfc7ce0e210b71083d91c4dead42040103ebbaa4feb343e2843af7d6b73a9aa75143958b8c4c0d9d1d8fa15d9ecef5cd0a8b7f92f49ffb9405da10f3dfa485a22c883cf5862e86d420bb43f6690778ad1dbaf0b554837a24ea277923f3265802c25d85af80667766892727675d02439e3a43ab1fd3ff6b16a4f9d1ed7034ce08f8b995a4bb0a4e213411c70e0596ad6f21035b8ff1d34bae798b07809a3e4247d50700b9729f33b2fe627345a9566da7eab58e4efb7e9a2fcf82e7c1641921d332b73f492fa0b644bd6afb0bcf967aa3f64f93c0c7681b1fd1953b9564a07910c37dd3d0e7c7a06ccc817da728333386c828071074a0ca25cf9884d34b9d42246feea8eddf8f20844ea061a5c42a8893b9cd1807436f22c083d7219ce62a40daced038ed60778d5ed30411f55b7b8fc0eee744bf61548aacaf986b3cf5debf900b3ca84ae62ed8c9fed0f13691f0f1a58c8472c45510ab23718dd33cfa323b74059201349adb58a0efdfa30caa240f040f0520dac3c612645a4eae55253ca85d1c2d86cf6ac4b3b4ace79e8a1cf5a5ddde64ee7e99d592aace74b466c1375cd46cbce62795a0cfa34ced39b5d1b838ccdc131cb49cf772ae153858a4569f75af6d4f5be95a08d09a3e33dc26322e569b6d69d68d32c091a217dd8a7c6fd9e8e39758d5bbb523805779c13ee5cd34b8195121517349b52e8889cb5c27b279d4f3c53f2ef7274ed493a6eb35086ad70e5efd3045b9cea41e6534baa4dad661d73f3d4247cc342112ca52327319ad03b46b57d9bd6f8d732261fb4e86526f5a7ed3e93f6f73d66f4b8e8467b06d1ed4692b1fa21a3259845cacbab9ffae0f5b793df378157d6f5fd98ad0df5ec5063c23908ab6652040fb992e33ecc1641f4999e4790b9a157356f6d54a948fc9687c834711b62d296452ad3cec53c9592fce1b7dd8e3546edd934c4040ce80e922e62e0f15901b3c9703f64655a6a624a16a8f1187eb6e826b268473ac71b50a71505be629d2ac0a8e195b85eb5d4b530d39fe560f4937da9e7cc7c5c4d5eb78e3973f8245ec37ce9dbbec8adaa337ef95255f50f5bb9df7d1894cfcad2d49e54d35bf124ed6c7f2deadf13b8d1c339a51dc9b68b24cb8af712257c2d51f3b3c),
  (309,0x6bb790a05e75319e2b90b18791bebef98a05cf0e52fcd5d273c4d6ec2a06646aab0330f599d5eebc3c8fb9d3f3cc5383abe46405935bf8668682f04ddc162a49d4431598c9ac736b61a3ec34443f110f2f677b9157ccf54e8891a0e8b69d08a41eb17ba8c3a76cf5b2e6464d79216710907d84122ab65dbf5108b840a18b76560b5a4edb6b76bc6312d0d1b2e2b852083ffb72aee0a023e0d19579016a527f324fd196b7883f524ec4c93a6ec7c6b5d1113023fbeea41c59e032c7ccb0fd1b593627e33d6936b5984c8fa34622d91cbf8648e56b108c2d27dcc241ef1aa356b86ac23156af65bbee27120c750842bc5656d1a05c9a9aa2)]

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
  let block := digitBlocks[i/64]?.getD (0,0)
  let bits := digitBlockRow itemTree offsetTree block (i%64)
  decodeRanklessBits 21 i (bases[k]?.getD 0) bits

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

private def itemTree : Array (ℕ × ℕ) := #[
  (322,342),
  (323,329),
  (324,326),
  (65,325),
  (0,1),
  (327,328),
  (2,4),
  (8,32),
  (330,335),
  (331,332),
  (33,48),
  (333,334),
  (3,6),
  (7,9),
  (336,339),
  (337,338),
  (15,16),
  (17,19),
  (340,341),
  (24,28),
  (30,31),
  (343,358),
  (344,351),
  (345,348),
  (346,347),
  (34,35),
  (36,39),
  (349,350),
  (40,44),
  (49,52),
  (352,355),
  (353,354),
  (54,56),
  (60,62),
  (356,357),
  (63,64),
  (66,67),
  (359,374),
  (360,367),
  (361,364),
  (362,363),
  (5,10),
  (11,12),
  (365,366),
  (13,14),
  (18,20),
  (368,371),
  (369,370),
  (21,23),
  (25,26),
  (372,373),
  (27,37),
  (38,41),
  (375,382),
  (376,379),
  (377,378),
  (42,46),
  (47,50),
  (380,381),
  (51,53),
  (55,57),
  (383,386),
  (384,385),
  (58,59),
  (61,68),
  (387,390),
  (388,389),
  (22,29),
  (43,45),
  (391,392),
  (69,70),
  (393,394),
  (71,73),
  (395,397),
  (72,396),
  (74,76),
  (398,399),
  (85,95),
  (400,401),
  (78,79),
  (80,83)]

private def offsetTree : Array (ℕ × ℕ) := #[
  (21,23),
  (9,22),
  (5,6),
  (24,25),
  (7,8),
  (10,26),
  (4,27),
  (3,28),
  (2,29),
  (1,11)]

private def digitBlocks : Array (ℕ × ℕ) := #[
  (1781,0x5b3630cb410996108cfe909d7a06f27883e4ed59a067f970dd2030f158b38d2d58d5b0a4d82dfeef32a01f6b0ec986151c647f45006252be94962c09fb2dd5689aaed25c1f980365308a4dec354da0c90ae8fbc4a6bdbcd1c67ffcf19bc269bbba7559f2b168093fe06ee8218bcbaf7180686207ecc39ddfac409a8b01bd1fb737cf6997364dd242201c2e801214572f3499812df3bffcec088932d57c6a8067844080d714b9c57ed2211dbf01c01c1c307512534aad0e9c79c93f69458037386ac8da64e3d5dbd01dac4cc4d6adf18b38a3cce6b65fc1eec29eb225d4205d01a1c012d480258f9124fea42adcdffa4ccda485913228d9fccf29b670e987d83a81bd2fcd5d57ccd98a7f193c6428703d1220d237d1b343730ed230ee51a7fa638438eebb92b788c99fb61f6bae533b6b08dd470f9711f5fce55f3951b799254b2a7758f07b185b50b8a7788badda67f5c0636292704930861137657904bc503061b8ee4d9f0b9345ba7c30361802202dda2dc1c604fbd2898193dd0837d86ad33e2b3e224b04771b19de2238b79bba57e626d4b67bd02973156c03824a10723e3503c802d619ab8c14c93b6e04e6ceca2d83d12de10f2434b8c283f011e1aeafeec9a5b0ecdd2446c31cb1a75bc2518d834c79ce0709840061462bd4c715d97d10d3a897e77a0d303d2bbd0d8c71cbf721276cf9803b960e26212646b1b04a64a2a5525b231aedae7410e099736398a1e3c2b7975a4e0b08e29f2bbb42ac70a352d64957bff010d99a4150a353f48541582f8a55befd7f075d1a30c952a9a60cf85062802651057a6f3bb0e5698e5ef5fc5aade53682f8ff890c73f49526ed2073bc28155a1cbfa93dd736d7251ab862b7b29089eff45da848c8203c8b41d9d0d0841a85f873a06fed40f6cf7052def190dd9fcb9ad59f6389960f02be83e8f5def0b382518ed83c57b58dac438f16678b81fd54beba1fc8bd75d8d1f91c0032ac6afd904d9f94de67890ea2ed38c85a01ec38002415eedc17c5f0299f4911cc4a3a003e85b09dbb49b995ce2bd0df61c1867a47662f26c188ac8000fe4fc740c5468ba4f56e00342f6f0cb8146295d13f32781d10d4ac7ae32000b1454cc000e8ea6e403b6b9048b7c7c1ba63d149c75015ac3cf1238d837c10b4010e06e500924c7972b7e4f68e5f4c7f0aea0bf71bad2d327c5772189ca47fe3895a0b0f1bed2bc44f50cd05b5e3d2ccb354aafec1cbd6ad388d2a3c3cafb22c0efd52d613e325f47ad8e0d3643d6400c871fa00d6d0b0520c8cc8f8651b29895281c74826471e688f8a8d454f10e94694797e26378a06a0f80c6fee16d00e9fa1c3fae2d827444dc6b13fe9b9b59b180e6117600e34aa53e27ed28eac2836362789c0668055ee7c418003f5200065b050c703a417d33d42138e010b717bef788caccd70c9395012599f10557e2e9c0e046833663fe414d631cbd20aa739908c3d43939b8663605a646630a8f81d1e0917bb336ead33c336a56736c789df6e530f15da625b5f10eae1c23872c8eee4612ac44de2b5229e6a64eeb729fb8aad3332878027568e104551eb1423dbc062026a193732b4a7c4a4fd19af5352dce39035fd684ab5ec82a0f3ad348699560106ded16e202f67f4cba94d7040af64b4caf4ce6de7ed3ab123f1fd31ea50dc02df92da6e567a0e1c55a2c92650708385cb666bca3a56730360ee1cc4710310e58d2992b26576e138a056d7b62e734e922d1e3479e32cb549d3f1cd0bbd27e19f09c9c9a498ce29ac7ae9ef9b61b36b8c5a2e1b65d1c0c4c1d3ae42baae32b8cb5a63345ad23e3cf70cd2f4cb656c5cf31cd418a4ced715358aa3ea212941b3286905f1f02bffe8de2fe8eb8af78b5992be7117adf9dda3aea1d2f529aea210a94287c78c9346ab4b92c7adf2d4a770f19db98a645f99da138b3eb4b0fa264ed3da67d0b1e108a78c20ab0bd44b8c7532541414c88cd983e2d589c6bf3ef2721ed73ba51b8146c549edddce4d39458e5546e3487b25cec886ea526e162add9d959c122debd696ad1df1429b93d4a57cdc4f58ef886cab79c682cfdecc4df57ab206f02d801e746893d211cfa6e701a775da2c3c24ede8664dba55a776514c156726a41219185832d697c618fc38630ae47c9189dc6627c77468cb61a8c37e4ad51a42779f68cb42bfe4e2dafec6d68f58695f0526fb7d994c8435023735c511ac60de4aca0c2),
  (1511,0xb59b62e5122bff853e423dc43e4b0d898035e0fc2e6d668e3cdb023fe73653431f44c2c9bf5b983b2fae1afabb1ffd4a4622f5a51884d21ba8fbbb32bf9d5ffa699ba18ecb79b9951823d7a6bf26b43789afab97fc5b1837aa109d1d66f29b65547565635bfc7e54de3f13b5590e832dde92460696477c9e99b2d0ffbeed52e402120202c093646e30dfb0c45e3864ac06907beab3657d3c5ec10a614b7993960006a8c58307951ffee5ae547fd7aa4d98d11a510020632e3d61a4561411f7bba3e79db030e5e6f428460bdad4665b1ed885b7f4993ffbe73b30dba04e8e39c70474f19d944173612f33cb0733b2112dc0dd8e6558133be10b3bea0a6ce6f2d76ac4c39c09dc604ee2ed7f9a2d2066dbb0cbcc7dc47443383617e1e571a43ef66121ed0a35355a5ede25a29b3b0dffbd1794bf2a764d97e949cf9d178c4eeab02ff30c263095ddb34c90179c6d671743e12aba3fb5ebb5e0fe2a7b543fc4fa226963e69d405b37d6a03ecddc18ed7dbca8f0aab5d9082fab5adef038bfa22140a8ead5982e87d595caeaf6c0e287c87791e7dbfc9cf9d284444d2f3bd5debdb9bd7a0090e80d765c16f4f29b38de77663185d12ee7c1db3cd082631d390c66f27d9504f8f70231e960971c92f7baff2c784531c24a114a73f5b5d1ff4a7c060045749ee098cc21a27e21fff398e8b5adef0be29dfc814258d5e91cc37541e75b7801ab2200fa7ffebabe2a9b79df884b538b7fc17d6aeb219bd74b2067699c0fcf49dbebb37146c90617f194b567d8eee422fd8e8236e2176f37a14aa27eab421ec7b5735de1949899dee089b7b3f4557ff9b3bed5acc0a68243ca7c9fe5d18f63b0f1fd9504eae1eb13148160f98580e9e43ddd0bc0f765c377c65b76c57fc6efd6a34a7638851d832839fa2fa3f2ab6ac78ab7914401e014897093f03a12a0d83a7f91feb92ebc1a6083d69caeb1bb730cde2bd965262ef7533ad0a2b85c9e0fe84dc1758e789b125eea7261396db0282f1b567d468d1009a7e2ef5670648e6d51a9864af38eb0ccdc1d415daeb4be3d4b72bf6f2d527ab58dae6a18de59a648ac921e4efb32719e46f5bb0c0df6e8911fe3b26ca990bec2b417d0bad2bd9c664dda2f15f1fb6460c41d6c96713f32de5fa5751dcbe56a756be44604a4c0030fbf7bef939a12ba13453f4778e7263fa770c97a3f03b141de22caafe7a35531769788ed3cd4c8be647fe78935d1c0cbedf38c8a3d65cadf9dda3a7e98fe15cc91dfa91e1937b4587637b7d2cc8fdf54aee0e33ead46969907c6143d0c643d92afa47c6455b2069b43bad6078c10e3206061dcdab5b42c2c717a8dbf46ca620f812d89d3282c55b9ede1b8b502e8e937254ac74eddd3a5aa95eb4a506ce1e118ee676b386dec8af0569296282adc1e263e7aaccd76ec4a2cf5fd7735b4210362af8950d8871e0aab79a040415ebb0e9d5da8a17140d02ec714bd535db5c987ada9d56aaa3a33484b660c4ee3313e15ca6570799a715c577a81c6625bc9d500a3fefd2d50a47c117c2aa37e4bd309c263e8254edb10a7b0e34aa4dc4f18e3706daa60ea61c2a3cc94242a1f84b10eabbd8ee1b028c415ac4f8793e4f33b84ab679e8cf16b3241977774da1caf52976e338f2629c10862f3dc258fd994c8c8cecba84eb799e233d76f24875665bca3644225e91684ab48b7e53ad59c9a26d83619f368b76567cf3a51c14029a89ff4b52ac10a96c2104e1490c72838191ac9f7ee991e1b04a60fd43594d4c08cbae7fd4de8f1758448a4f8f5829ae09ae19199ae316972682edfdf884350237c913647c324d9cdbcfb5bb8b5fd4f8f24b4d2b4c579cff5fdadac1c2263781bde3c956995699a940fd32a5109da2fdc95c38270f2394aa6d601ba80c335d425b1c44660d3babe82fd278a1659c0d1ba82d568d8c2ce1c3199b6fe4354d1cb8612f6526f17d42ec71b),
  (1708,0x16f2180049ede34a0b612d90513987977bc7b5ccde2fabf4c2fb0747d6b7f4ec7f2e2239c89a04cffe56e619bcd59cd7ac4c8c77bb93bc2bbb23e0eed91c247efb134c95c6263e2ba3ceb13acd4578799d698a773adc2ebb0d9240bf1f4358f207e91373becca646466030c11d1a149207ad0a968bd4800ad6f07a39da08801784a5603e2d6045ece75c0f6b1bfab09c3180872e1c4d9d074cf529b2fe320338b7e007204c8f71072b60cbb1a2a465cdad23c325e5473725f41429931fb93d697764b80e73c0316fce07ffc7574e4cb556381f735eb32fed790b17eaf8a292df32bbfda4c044810bf1c1fe38494159f10f32feebb799ca82356660344251e6ce379dd87162c19c34711cc3823d4498d8d63664f1149d3c06fd7f7841f9d0c14d60cf771984f0dd1624143031d6aa4083145466b749335bb8ea602a4c37e578010f1307af6f7ebff4cbcaa66f28f6019dca6bb4350bf0a0a9658324c221809a8dffa6d4a8eccddbcf10edc4e5ec7e4f9108174fe25600d4ce7a2549ec7b291701a23aed5500b9bd1c6a9fd75bc07c437672b70c2d5ae58a0033c1843363cd133033a5d096975da7dd5689fa9cd326b305d97047e5d013ffe670dc4905f125dc6e7a8dc69462375a5d70d3f6a2872a6721fa0038b0aa94f27855da157115fb3f4a56c05298bb2c880775154649dff43f025d697e237da53ca01fe40038ccde1f4c2c84b65bba809fd766958893b79165daa776551c07103d54337d958653649c468257d9d15e66690e33d9aad29ed2ad0b628f100eac58df02a593b0b80c255889bc56a453cc0bb4206682b24427b48101101a7f993a29d3788cad34ad32e2813732b49f74663014a62d2f891bf2bceb23026946d5aa3a68f4573281ed8de8f0cad613fd2fa91eaf5814cbf7df2f5aacafd2945095e23cd08deaedda18c31443408249189dc6627c77468c3c9bea3156a692d352ec036b1380f0c8064c6c27878dc694fab5da45f6427a64575a4b954312ab88a9dd4fc7e44fc941d1ac0a1e4a37390f0e2ade6ee82c1c3240d525f41ff4df143e59800189bf0f051a63584d7b18054b4400d0ff28a6418d803152a91f0c9363c49f75ac11e2036b36c5cc5ce0f0a2c5fedc8d4cbe51eacc6b41d5f16510d68c62c2afeb1a4eec15f401b47755a5c947df8640f358bfe2d2878421e15d45f3a3bf40c65cd75f48b7fc57017b43c9f32c9aedf9af544f34715c57bc3e006b99c5d2133e6a27c28363627eb5775a6af5c60d7156021b7b6061c2d71adb8a80019ecac1eb2b8f30d0ade7d35d97df8f195994c196be98c95f3aef6c7f503cdea964be8fd89f88ced72edf5a1f71c5ed1df50e9ed12c17df95a2108264cbbb539ff1f6428f10dd8ef7812804e5840e87188a478f6487ad32f633ea5d83e41d9f3bcd2a7b318d884db096843ab3aede7ed9ee2d7f4d1a98651742e2bbf4efee461f2ad1610ba3e74a1abedcc249b32716a4df4f88630a5079c9a3f30d9ad16357d9894565b03a74413ca71e2b878a91e6fc22c65e48622c0bdb8c60013ac8f82829b63797c4764eddbdc8e16112ce43021e57db9d37e4bd526cda89bdbcc390620c6ba98817b078dc9b253cd3cdcc6d019735c567fa6479a390eee755bce1b7b038265a21cb5a0b092d0a563c6d07fa07e884362a0d73f7bf9e34b561c6d05fa634aa6b84f55a2fdb2ae1eb0ec19cc45c6f17b2919954a5ed50d962d9ada25dbba32c303a88d01e8f9db9d893442dab436cb8a9dd9fd4a55a44b0605ea1aca13b73920cbfb9f8c22728284032ed297a1fb2b8cdcda5ed8b9046b7a794712f29dc3c646391cf06bc1f84ad31af21ed7c7d0afe7ca9ed636b10e282858e590c63127931f57c50aab6bfb463e1423f10fa8518ea648f0540e28411db42df4eb3794db2d161f3ab023fb3514fd1de3c16bd53aac6cbf32daeef1ef0e7785edcc4c7eb8c70c41f1040d98d11a512dd91c79811ff7274e0a86c6395877c52fab526ce6de5de35e1123fd4dcf829788749696b50f26a9b989c5b5c9a95a3896b8365c267782da6b08a338ccbe91f198968b768893bacdf3e4c24ec3c5e31c6e27ac75778828c2076d71133dbc3190931e60fa7b5c65a9429b96a49e0c5278d5285f8e),
  (1361,0xb61cc0a2e67161b541d277a67683e2d5f9bda15676d739bd4be3a8b5db8c18598d9da1ad6a4eb0ce4e3e2ddf86ae688e234a66d80ccc58767f4f156d3b681f443e61e06ea776b3932c431276e466e4061716d301a51b56a8d5dae45385239b2b5037656c43e8796b67e451d078de079efd9471cd0f29cfd140ed01ccca211a89782f324edce0d36440aefeafc0ab43598da17bc490fd43df617f83ab43f0e8306112c3b0a2ae913a0ab3fca903650e7835e08c42e8d13a43ade844c2dcfe8e5687523d83d6571e33f8006233b4ad1674ba2482b4dc30b5e9503a18f3bed335808f6dfceeb25273b684633ebd1c3d7ebaced0b429e81ccdd40346de1d7f9caebb1a9e8d6f788a2bf498deaa07fe73f404687adc4bd979c3ccd1c42b66575d64beaf45bbf4abb4fecfd89f91a9fe884049010b7a30e1d725f8d28e09429f6a92cbfd6911dee14ea119bce2ad5065c6f27d5747c37149eca2414a9008282c00872ae450840d82f0f3bad2e5633014d200a670e0eee4a218ff36b0ef5c635e51d9c694ad1c4e3a6863568e0e5ed03999671dac63bf0958721c0a69ef24c049f50a31d4cf2fb2c906ca3465aab1dae6c16c7fdf791ee67d1615417c06177eb193b45c36cb887ce9d25791f50004a120fe8b61080501bc8031ebc86a846d2e057fc91c65c49f9480b7f7698da51e21bb487406b4c66cfc01e59101100c9bb0f8cd7b43e573bab28de68e25699cdb2803ac8ba0925f6ccbd6ab2bf4ade45e195ccae78d997bd307e853b234d402ad160777e744d343dd8c54aa47c13d10379c014a04a4d96edec197149b793a44c2457d31fc4763ef79b7990d0123f351efbad0e5594699f89010210f55a2fddbee45bd66e2878443469448844b6e7bc51b2b4778cbcc01dbf99dc30aa6b8c295943792d545e4d8c71defd33a0f9d15d00f6c6f53b79c492d49ddf44ff2becac329a6801a595f35cccd21c67d5a93d6a369773af5d6e36769a33a17c6943a100f1cf767f7b5bcd857c26b36f3c4aae0851fb5817dc9139a5a9971409b42014afe34015a1c4d0f641291f8cad3268be29b9354daa4f5eaeb59db437e625f817a8bda1e4f9964e24e331a52f079d1a235021b7b017adf6e330f165ae18009b425e8eb821779b65d32f5783149d3f4aea637898d52851f2f947a83cfb4892da168efc231b6008372538684739864f507da103a841a14283da263bbfc4a7ea074aa1bc8492eabd1c55bcfb07b739ffc436cd908e8b8bb738caad01aadafeea1fe6056891ccb8203e5e91c455cfeb98c287198968b768e71e437da4554e0c3bea0faf58e1888edae2267871c5f2c0fabe1bd52441552de57153eaaad2f6f1288abdf853e54f6b1b588714146f17f529518f06693de2de6ed1672e7f4e10fbb296855d638ddb5ddbb2e0d39fd320ad0b562a1e9909aed161e91f8712db413ee5071e6bb492903694fc4a2b4a7168beb0038e539266ccf942fdc6561a01e4ee6fc96c762de44466047ef033f417e93c50b0c87d4293c6de5aedaf890506ba104cef7cc6ef0c97951cdca7e8f3792714faa9db20685f9863c49fb4959301d0e55fd67d88c0b238f22127679338dc54362af84f5052551c57146f470b6e725928265bf5c4f5a43fa9734616421656aa0c25ed67195aaddada25c3862115fc732b45ec1e3726c94f30cb035e3738cd7159fe9b9)]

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
  let block := digitBlocks[i/64]?.getD (0,0)
  let bits := digitBlockRow itemTree offsetTree block (i%64)
  decodeRanklessBits 21 i (bases[k]?.getD 0) bits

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
