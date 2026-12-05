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

/-- Number of subsets of size k in an n-element set. Each multiplication is exact
before the division by the next cardinality. -/
def subsetWeight (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => subsetWeight n k * (n-k) / (k+1)

def widthFor (choices : ℕ) : ℕ :=
  if choices ≤ 1 then 0 else (choices-1).log2 + 1

/-- Recover an edge subset in colexicographic order. The last argument is the
number of subsets that skip the current highest position. -/
def unrankGraph : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | p+1, count, rank, skip =>
    if count = 0 then 0
    else if skip ≤ rank then
      2^p + unrankGraph p (count-1) (rank-skip) (skip*count/p)
    else unrankGraph p count rank (skip*(p-count)/p)

/-- Packed bit lengths give random access to the sixteen rows in one block. -/
def finiteRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let width := block.1%16
  let sizes := block.1/16
  let count := fun i => (sizes/2^(width*i))%2^width
  let offset := (List.range target).foldl (fun pos i => pos + count i) 0
  (block.2/2^offset)%2^(count target)

def subsetRowFields (bound basis bits : ℕ) : ℕ × ℕ × ℕ × List ℕ × Array (List ℕ) × ℕ :=
  let gap := leadingZeroBits 22 bits
  let n := bound-gap
  let (changes,tail) := variableField (bits/2^(gap+1))
  let width := n*(n-1)/2
  let total := subsetWeight width changes
  let modulus := 2^(widthFor total)
  let delta := unrankGraph width changes (tail%modulus) (total*(width-changes)/width)
  let mask := Nat.xor (basis%2^width) delta
  let old := maskNeighborhoods n mask
  let eligible := (List.range n).filter fun v =>
    (old[v]?.getD []).length < (if v < 2 then 2 else 3)
  let radix := 2^(widthFor eligible.length)
  let pivot := eligible[(tail/modulus)%radix]?.getD 0
  let rest := (tail/modulus)/radix
  let known := old[pivot]?.getD []
  let slots := if pivot < 2 then 0 else 2-known.length
  let extras := (List.range slots).map fun i => (rest/2^(5*i))%32
  let seen := (List.range n).filter fun v => known.contains v || extras.contains v
  (n,mask,pivot,seen,old,rest/2^(5*slots))

def decodeSubsetRow (bound idx basis bits : ℕ) : SearchRow × List LocalWitness :=
  let (n,mask,pivot,seen,old,rest) := subsetRowFields bound basis bits
  let actions := ranklessActions idx pivot old seen
    (n+(if n < bound then 1 else 0)) 0 rest
  (⟨n,unpackEdges mask n,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles.LocalDistance6

open SimpleGraph

private def rowBlocks : Array (ℕ × ℕ) := #[
  (0x75a3a1e4ea16adc12a4dee91e5487,0x16c1b77f6a20623adb6042f217a71516a7f5218c5b6d80837106e7695f6284a49840a3a26ed4068edbb2240d056dd9120d0545b76448684a4800a323400837106eca93072aa32a935b3600f5b7fa0e0af2d9b036996dfe8382bce80906f20dca465eaa223423b36020dc41b938958e99c74947ea3a010373c24afe463935b31d64379f5dd4a22d9b29521bcfaeea511),
  (0x188c4742e171084eb1868cc781f170bc6a3e9,0x1a0024b62f724d004c7489599695405dad4793523199a5a66fc8c666968a6f3a01037081b9ad634680b62f224d3e250001445d183d6d2990a3ed60a22a874a43235d97c4a000292e8c1eb694c851f6b0524000029308b9eb694c851f6b052452290c8d7674096ac7de029660071684b0751ce80eb2a0d00de1d3024340543ac67646804f7ff4d5293405464ade742972),
  (0x3232362b383734367265a174936ece4f8,0xd6c0d6e1cc4935b017e2413b2db04e44dd04c675b05c1a0926b6034bb0a8bd96cc140bb0a8bd9d106ec4058900d642b5880b120345b4a642ad6075c0add79adfaa40d142800075409dd4c8372411068000080c0ada532156b03a60570a23d88d6d144340106e20dd454938511ec46b68a2340906e4b20dc0000918256655b1276d958e268000002788810b1c05fa78bda45f114000565d183d6d2990a1f6b056743b28d890490da05caf5896fc4a9d77dc3983d7d1),
  (0x3747441c22253b5d373323203c8772448,0x682758f6b44de4d303e5abfed3532445b0522d5ff69a99223a00b2a1ac0f96546b60b876d35b6a82743668896dca78000149049c94dd8e675b03bc36698d96c0aff3c2c7e9d607876a1ad803b51adb250e581add69adb7c0c0004f107c0c0004e85e609f844b7ac00004d100000136111a0bf6d9db6c165d8307ceef9),
  (0x474c56902a3a283a2e2c5038292933328,0xd08880022702179351a11100044a04229c9a9a2a000022302253c453dd525f018000a480000884080000298a8229eee8010cb9c25b36054851b12cce80432da496804ad2fcc01dd3736f54f267ce83947d4f1a68000004e8495c441389682a7892a2874c8bb573d4ba45dab9e8c53a023e36c446cb0146c6d888d9),
  (0x864d58544c3935465a513e4f201812288,0x180000525f018000a48144899b647e4388eb36dcbefa23789ac98b31b5b2d8516b2c2ab725476db69e3e1ac1f25f5f5c740837081b945f95c643402484dd61b291a022137586ca4d00d4b3a9aa2b341cb40000144465c693753da11d981f6741bfdc11e8b28e80d6644f1e50c45b30fd3a0dfee076da9474106ee03404b034160d090ab8530),
  (0x62a283b6cdce28448d549b4fd73b7,0x66db3153c0027594138a8d3400004c8401b21b3a84a788d04929bb80ce800dda583b2d38098ff71919be74048b53401b22f8eb05245f1dd006c5a51a4a00ea69a68000013c40df95f84a54a00005674d811f64f059db60325b4e24e7d3a6d85b183126b5407d5719c0b2),
  (0x5b1f1612617b609983874d93901e1d248,0xd8140502df94293ba48bf63a5c1460342bc0d07834086e00039101106e082b4e1a12144370001c780c837000047e04e34942518800247021c56caa53400004f109040012281119600009a82db155353446a51880024302000004cc196d3c4267212080024102232c00013106921b3bc4e8254a310004bc11cb3344658000278a410004b41119600009d0cbc56e32c000134400004d1000004ac16966a6a69b69b613a012554d0c18bf7a),
  (0xc4fd4a2ac6d4b338c1d3536814b97,0x1a6a000026c20000242080b856800009908050cfdd802a709e4e801092758d4040013907e87976d2ce801a14d1819c22cd6c6c0c5c92d09d002ca8d030eba10324d6c039e197e6ccb6028d865f9b33a00ed43404e76a34078f59249a180e186cc7e32),
  (0x9f5e7b564d553c3a4d35348911203b408,0x1a0000424160000244271000e0c0489be3a009f4b5cc001070580580c2cc72f9d0000004913880077c08cdf1cf94da5cda001dd022c06165593ce80000ed810a2ca89b23403880076408a8b2a26c9ac0426732e855a5b0148ce65d0ab4e8000074c08a2ca74323402628b29d0c9a0272d63da3a5b6b98002121cda001cd0238633127272f9d0f0683c5698685140000474118d294000048c1080c),
  (0x180ed305e17950a63e218a47a793831df92b9,0x1a1b303baade9a1b304b6236624a74c000056743621b80007f0c83754c951f1d6766253c0000a232ed7ad9169d85dad4227d3aa86c437906e71d26b465b00000a481ca20a2b50a743636fe79d44272d82b5c9fbffb93823a041bb2d40d28506fd45d45906800040605ae600080c083751751643408a0001c580c8ad1e069cd537234000012e16b86000970800071202000049c110a704ebe8c2269089800051155ae600086826b860009509cda001c380929c17c0c87392d431422d71b000525ae06000a4800042c1000012613880070a02d70300053134ce17521d344c351),
  (0x5c31651f287cb84f774e336c33291b5f8,0x2931930000524c148fcd95274c13218cf465b6db66437620dc82ff8bf6c29d0138351a1ca7c5069aa86c4370000f481106e4b210d9cc254994f00002921b10dc0003ce0441b80000531a086ce613a3621ba41b8621571ccb6db6db73680076602ce143fb60554e8020dc206e30d8614644b4d2a6653ce741b10dc0003f41106e431b374934023af946f1951abe51bc674240a8686c4370000f50441b90c0a8),
  (0x2b8d575c4d2c548384bc5666583a65528,0xd00b1267325ad7018002a8aa6b1842002242b7254a97d9d88c210011c5ddaf36d6d3b308c21001145ddaf3191d3f0c000464eed7984669d09855c7450d16280001188191dc3248d00002520b5c180027c3ca084a1c55949a0544370000f0c0441b92b44250e2aca5496b8180029221b80007820220dc0000298d02128715653a010dd20dc1c7682117f961b30c0013c5ba538ed0422ff3a00837081b871da0843ee44b20ebbade3b08e81cda001c1c023c768211479355304634fa516af51862),
  (0x38728c281e5040554a2a28262b2a3a218,0x6810dd20dc59d469b0000452040001d0402a2b433a9a6c0001138132800073f0080000998219d5a15019dd7ae91d804c2230000ace8028db0e4edb6d8727e9f956ce95039b40039a8040a6f6a8800014904b54ace09d18135aec6b0cb71860274d8053034d360fa53035b616dee904e80837081b94651a0095194),
  (0x7b4d555f5c6d60a07220555250502d378,0x35509880012081129e000050c16ea755242420004bc10b563f741284a7800014e1b18375a36d50000eba016d172895273a53a710002b22caf309d66549b5dc6000a9c09b6d888e3093a36d50000eae016d11284125b6000014994daec6000a4800075500ba089420932a4daee300054204db6cc862ec996ea059c55111a9880012a10db52d369213100024c22db46209d0d7030005115458c05acda0300052436dca2289d0c0c4a0d896d86e10a4d4c19),
  (0xb57b75753c213c446122171f6fc477c58,0x6e53847c000288e851b9418361af8531c810d8acaf678761b9d60811e23e940d51910e99a710e82b8ebb46f45a97d49ced03d10f0871ca0c1f7246b4385b1d8ffdfe3c3b60dc84ec2fb001a20bcc00d106e42f105e600d21ba7c05306eb700d21bf3028000d9d004c1b9c068840a181a0b98342a0a986848510dc0003cd80441b8a0ad38d0000048e05ae18002470221b800079900c8370000241809cd0ab5c0c00144521000245021c59dd29e0000526536bb18002929880012181129e0000514196d05),
  (0x2836301b2d2e31585d893d3f3a2e33468,0xd00c262724d063657c160ccb6522be0b0667409aa06812824fa4834067049f490de5024127d246ca000095080c8f6522db26ca00009308a82e6fa9a2d4a5000048848c272f0000a483bb4d4b8a0f3a04d6ecff89b972d01569b7e7a68a22a1e0218a328098e8150686d191a05070d29aa935bd4156b6eea5cf72),
  (0x210d07e330f86d0b0a600a45c3b1b0bc623e9,0x6010d98f96aa42023a047d16c16949a0049bb269d8e1ca91bb269d8e1ce8136d50d036d51b196000099092b940003ec114568df874d8cb00004f1000013c400002742d714c84863609d080007c820000099821f19384a33c0001344decc20004d866e299090c6c136152412f2de6650d6fb0f53a6c061ce7926866cd95f0f5732d9b522be1eae675b0061324926830d7c1650cb6010d8198063db9),
  (0x8d04ea99141936748582b349fd687,0x358000024889182bfad800002522860afee800cea34052b833a9a1a800001361108af5a21130000a220a9c1813b094b7ab6314e9820ec76d5065981097609b4414e8014d7d3400b1f553e4b0186e493c4e804551a0946c45534000009e2d714c84863609e248b57ad714c84863609a206b85b506c9),
  (0xed4b36494e59523c3d444db092fc631d8,0xd714c8498d8228b06d7414b298484bcfffec8a26b831338cefed623a9c8861ddf489d5412192b1d07d45a36d9e434308d9df5d2f63d311a309910193319e53ae2680c5923c8d27febef92c8b6a424791a4ffd7df2591d1905906f20dcc0d1e4001eb8084f068f2000f5404b8578682280007a602142b4634000025c2d714c848c6c12e10000f440400002430233653c0000a22a86b8a6424636095084ae16ea94dae29909c6360a4b5c532120c6c1490000049846b8a642418d8298b4d0cedd06b8a6424636091095106cf5d0c1b3d),
  (0x1a93956a732f28291f2a29193482d7d48,0x6824ba9b19600009a31935c5321398d826881522a0ea138f00009cc2716b8a6427b1b04e40a58a83baca00e32809e79c8c80831b2ca6aa0000264204e121c00870d8bf9aa4804b6a3613a0711e8924970f886219d0bbb169a024474e090ec7ee5fd6741d141aa50df200d121a00004585ae2990931b0458436401a2468c1c14b13cf9c8c890b06d7414b298484bcfffec8908186401a24d1838296279f39191c5836ba0a594c2425e7fff6471015c127cb2),
  (0x3a1a0a6431a120f255339d0dc718c985273c9,0x5268f81c0079e02a06b123fe0d618e81080151c0297e1d4628662316d86b85924f04f94544510db745912724086e3a009b7ac56e91a180d53220ac5ff889a184df03800f0c053b42415bd02c62db1b14ecc0728a2537c28ead830010381385081b840de60d05c060020503013cf4629b805330d05c060020303013cf4629a806635565114039460279e72320102d99a800009cc658000264319600009f0c64d714c84e63609f080e32809e79c8c87825b78ada56b8a642431b04e840954a6c65800026c31935c5321398d826c2048aa9a8482c5a8728c04f3f9c8c990b16a1b5d28c0a61212f3fffec9908c5a8728c04f3f9c8c9cb054d4d),
  (0xab3a74343f724778392eea6d4e2e843b8,0x29211100083824238000498611c00024a0c8d172a0ceaa01b30d5a8265496b8a642418d8292025da563a953a02708fc3dca5b00eb8ca035004e74111000850a11c00024c25b65ce8d00000122198e62249a088800408484700009632fd340765a0256db33604a9b9c87dd10ae64f81c007b60317c0e003db011f01800f6c0602001098400aaa01cecde8d16f3000f640641bc837b167550680a7b0e003d7012eaa1ae5068abcf4680000950b5c5321231b04a8405972b926802a3556ff6932),
  (0x5a65654b5457615f33328577c2599e938,0x698045e1890a2509cd52689ac615245f7817ed2e74740de2c66520917de05fb4b9d1d0378e8227f60b8d66426910d301338786906f5426588d002f4a9e50be67cd60689a00fad6a1e3edcf6346f79e2c1442d6a1e3edcf6346f79e3a082f181b8c034105e3037380d106e20dd6c3000fec07b05105e20bc606810ab798007f20220dc41bec2ae60d000021e0ad830010f056f3000fdc0641bc83700008640cc342020010d04116c58c9751a111000858242380004b8611c0002520c2f017a6aa1010008482000012a1000024e0c86c9b92),
  (0x5e2f323a404820315a624691a452413f8,0x6b0000fa148370c0dc532b41a03a4ee002434c129624c4c8d6c050732ec62934609b6dfec5cc7cb6c02ab89c40989ec4741215d03419fce7f4641a041bb8a906e2a4e43d34868442001150424c19d8171791a29435494f450ba2268c00004d84000088826af0d9b2a05507018bd00001321000023c20000051112ba4ceef461e94730545a66f25f9c695f71d18138b4edba19113eb790269af46e31),
  (0xabda1356af1aad7ef17b391a5e507,0x68000004f85966189936cb6000013a100001230746db6fc29a9d02af5815f6f20ae5568e0a7d24422ab466f3b8ba11d030b38298704d2c748e0a61c134e8370e16ed934d9899c14c410e96ccd48e0a620874eb07f06e0648d6c1c115fbac9adb2a34df0983a65a5b694f000029234a63282f1a379d6c1eb82f4b6072db016e1b6d76e0897951),
  (0x74959b044bd1a35d1732e6e6e0b77,0x36db0b71a076d99d6c0b66fa6b606181a9f92db05240d4fc9d0017abd34007c0c6cc951c0c6cc9d607c4d51ad8263dbf926b6cab64e61b3364cb6d29e0000525b256ed2c1a0a9d6c121b32c4b6cc2c929bb04ce834550d020de45906e9154680452cb6c1524),
  (0x71512928313c8f2a3a5028343463a6988,0xd464c00014c75000004ec1651b656f51a300005110fd36af76c6b1b2b93a6d8703a35b6635d9f03c9d15094657c8101aa4be0300014900000298800001421a48101ba024276f496db017255980cb349c20012d0408f542f25a08f500625a023254f13133b637658b0e933ad92b41f200101c07948140535b7c0c0004f1680800405017c0c0004e847a86ebade800009a2d07c80040301000013610d8b0849),
  (0x342e1b26222d3d6436444935626d938f8,0xd00e157817732c522af02ee67407450681d436fa1a6186df46b306f0ea893556c112fc84a06549719d000052582817e425033ad81b971c86e966b66569a0da683bcedb6d8e54d06cfe9ee746e0a64907681b48280000fd4052d30c48e9068000109c04020ab7b72378c4e434000084a02985000011f81765104e4eaccc468106e00004a20745906eaee2458a6759d44),
  (0x49128864327930a2492294e94a8178c85c299,0x1ac10dcd6f3000fb814837255387ac29fa511685417cfbbe1d9a8862f15616945d0a5fd4702ac2bfbe7120328eb01a93660570725c662c06d5d55c813871b851d106eb60c004241914f0685c060020e083e1d4342e03001050438751a00002060ea295837fbd35b16a19632810c24352f3fbffc9a2c5a865946043090d4bcfefff26896c0300134400004d127a62f92c2d830010e15b00c004e42d806002642b30f13d799d005b8653e49a060af85df996261fda056b3a00c327324),
  (0xe742298a24304f756d3422322e6929298,0x34086e0000278ad80600278ade6001eb80800041a0641b800009d0bba55b00300159d2a4d1b80cd76a649d0106eb798007a20200010381906fab755340ca1d56b6c0e1589c62746e210008f092928daa68dc820011a18cb00004f123628beb46e210008b0800009a24b69c393830724a6ed133ada526ba68d8b90ca6125b649299c9ace843735bcc003fa0420dc8e11434123b8a491a028ee2924),
  (0x7d3f47c2523c438f5c4b4e531d225a8d8,0x69b086e000009a220dcb3461c36191c975f2139773f6098eb6ccde1bca79cd7e4d6d841ba0e1b0aa9ac86121a979ffffc922188d01241b388b6d8c2a3e570470b10631d3044a9266c8348d6a15318e50872889ad821b800009a2d8837694c78d2c9958198b6c36c63d55865c776f11947430a7a65ba505f3862686c39aa3a9105e98145b619237644c288f8175476a140c1a0428b986800008f82b6060023e0931a0437255bcc003d901000083c08837e55bc),
  (0xb694392936342622349153365a3d5e358,0x3600000a10841bad801800aceade6001e5c0251fa22a59db6d6c1800830853d67001e54022db56d7d29d1b09c8fd1148c8bcbbf574a759b05c866f312cdb0925347499d0d0b33a83402d6750d0b14b1daec48d00000948220dc000207034a0c0dc476bb1269a8000026c252b31b532d05da1436806a693c0002460819a10edab29d018eb42106ffe952780004b8465cb11a8a7bf3a6a014ea2b264),
  (0x3d4f252027552c31303b5667444da8a38,0x346dcc9c32f695e5b36c684b2d0f2e7a144740c558551a03ec2a9ba816297ea74c0000567407db402b138163f79e533ac07d866f712f40b25347699f403edda547eed303736c606e3217f0e64fce904000806024040020e0a3ea8d08880041411f1f54d7288880040c124527d6c000014a1086fab7980079b00aa20dc956ed009c4ec00001461041bade6001e6403b20df571fa22b19),
  (0x98cd8a7c28171c6ffa45575e24c57,0xb60c0040d010d6c6f09d6db663665975b6d99da9f549d6a816ca55800005256c01800a481d441dd036a07ad80c76c3732740b0ea3794c2ee3f29926800009d0ad80600274262f49e4541a5b7a6f51c6708e8b4f3adb6d8e8eccb2de69b911d9878cd10e068e76b6006002b3a48372b32cb79a5c0476c308cce9448a4b463ad9c837720cbd1f64),
  (0x35866bc1aedd99548d1c3c8c996691aa8,0x356828640a5cc1a000085602b60c0042b010000205c02986f2820a4040021480a60a3ecc28d0000254308e00012f8122200109c0611c000248808fd30a680001261540000974090100084a02000048f011661522194e11f0000a4c2380004b6048880042301847000091a022d313dd0000258c2380004b204423800048b012ad5bd6e50000491035f6cd1044c2921c0083a0309c870020e808330ac3da6774502e3611c000256081734041b80004018056c01800a63a88a30371a14c00025f034400080100eae803001444bd86b4400082602ba00c00525a8086eb708e000123040000918221b9a8837319e2b708e000121040000908221be80000144641b9d1ead),
  (0x3330231b356ec3c0db652d3a444951948,0xd80570c694b53a0039035d52549035d52740c0506d283a5b6c12434000116173d800116108b6d8248d19052c6249e3d19121639f052c6249fbd19121032b6d8249a320a58c493c7a3238b1cf82963124fde8c8e206b79ba065b6dcf6000451639f052c6249fbd191446bdd0801fc279a1a4a03ca76d81e0801f4271a61a1931df3a133e861190d6c06267d0c23235b60b9c82e484d7935b6625766d7501f445b6c638c3accc43fc1831d21b90bd6c3000ff201f205106e20bcbb2340),
  (0xc0552b4295c090ac32110cc482423942682b9,0x39e18001498c98000298800005312d8a94603124ee3d194c58b54a301892771e8ca6239e30002720bc1003fe04e7464b763273db000288b9e180014445b14e7ca30189277de8ca22c5a9cf94603124efbd19444000013704a1966a3260000a4800005245b1528c06249dc7a3292c5aa5180c493b8f4652473c60004d41782007ec08d5625209d6a023cbfd68000051108c9800028428ca03124e3d190f05d2cefcc4c8fdd6b4ce9873c60004e846dd9c425b3748a045bece808f2e75aa80e9677e02647eeb546647ba13267403c1003ce04e6c0a682507820079409c395d62d519406249ce3d195962d528c06249ce3d1959000005315b00300159d3dd0801e302abb5264e81149de899),
  (0x138c89252249487624180e46e7e47a2cff9f9,0xd3306f2fb5b6c156cefca4e9b30000026885e4feb661cf18001390d60aec9d00f0400f5c04e4c0a68250782007aa0250e575b6b0a9495da9326452a547676624529fab675b0196e4e69a65b3052ae4e69a674106eb60c0042206214206e45527120d05c060020f030124f4629a2005745527121a05c060020d030124f46299e00685527123473c60004f41d14481b8c0dc05527126ab1939ed800142173c300028425b14e7ca30189277de8ca10b16a73e5180c493bef465084000013b05ee8400f0404f527102132),
  (0x2c0f4822f1a96c72431985c245656c50e2d29,0x6c00001490628755547efce86c1bbc07fd33cb61bc912fb26da223a00e2dfc692340488e0785f49a1b106e48371ae1147ac7cb4468c699544e23b06e8d18d32ae204740000fbc0470680930d0263473c60004cc1314181b8cd563260000a1092a94000009882f742007ce0261b0573c30002931939ed80014c5cf0c000a6200000a30873c60004f85e0801f28098a8c96ec64c000144550000004e8461966a3273db000292e7860005240e78c0009b0bc1003e10130d625209),
  (0x2d6cb079725c4321554e5f56433a33608,0xd070a4b5974682518400245034a62ca61e2492682408004860632c00013618cb00004c418dc3569f1973c1800159d106eaa41b8bb4ac74ca76db73c18001545a0c632801acf39e7830002b3a0632801ac8f9d8605bc6500359ef3a04e0334d04658000268ae4364e094271e000139a586c9c13a4a25184002460c7f552c593400004f101338466f9cd29a206cc650035b0f23b660af18c2e88e824473675da4d0d88375520dc6ef8e798cf2),
  (0x84a03935613ca191404135353f622e178,0x34000013506947ba1003df8055d921feca53600005674041bea000103c0641b8a9f508d7a7403b074ffdadf2e72223f16731194d8000159d002c1d2e3f6bce01eec1ce9b369ceca7800014455020dc00010140641b8d552f29d4b6dca980001490a01004030155a18de226173adb03c9814391be5b182cb3face10b11d0038f668b9326804e6faf45b4b4562b199e20cabcc2230000acc1d99032fd0f2233199e3284dce81930),
  (0x948a434f6f4d4c234a4e3021343251638,0x262000272998486b967ff156900214afebf826722146f3090d72cfebfc8f408014420724d0e78c0009b0b2819a1574c60004c843adbaa92e786000525d3180013c452dbae86e78c0009a2061f66b0e98c0009c895daea2741280cea689880009e20c90b8f580000268e8242e4ad64e6c095508bace801bd4d34d804a06bb84b6035250e7219d01e0801f0c02734877468e283c1003e0804df27b5764),
  (0x50635c505076949497a4c6763729559d8,0x340749798ba8a66090c8b6f4050460a6cf889f167f6d8ed8041f76d1e16b8e6b59e8e80e907505e0e249d7911246092defd1bc2c51d8e80001fd4020e0500157f002533541a00007f3008000201402982800abe80129aa1ae79800127817854837000045101181b84d51a1cf180013a1a5106ea2800040080641b84d5342ae98c0009b0cc08004cc12604010fc05da0526a92e786000525d31800132198100098824c08021e80d340a4dd0e98c0009e33020013e11a0b5584b0cd8b955da10cbbfb14a25a746a1ee8400fc6012a3669a262000268a66121ae59ffc55ac008257f5fc12),
  (0x56393c38243e4425a04b313f2e5a518d8,0x6c000029236de2345549b3adb1b1846cb732db660287d7782a9d1b21b8106e63cd06b3976ad0000005119534f764370906e76d491275509122f5480000a48d90dd8a5d232e1c00a48106e9ba969ba6c86e120dce254c24b61a234853d33ac86e020dced35434029c6f00c8d364370906e5d7886424f9342a32b9d446129e0e4454973c30002920000050868d51184a783911),
  (0x4e940aaca3f16d6637838748c4a39224b84c9,0x260800488653c0000a4ca7800014c65a4a67a1b3a048100096370be53e6529e000052576ed25483a994d800015619c641c008d084640c008d0c8100094bae45d8ccb40b6060022c2a8b03801161307c3e48d02e21800890c8889395149a1b21b970180087c0841bc008021ac02b7ae0bd3bb9cb695ae0bd3bb9cd2330e0046651987002321198300232b8cc38011954661c008cc1f1143ebc39a31d0285186844200111814c9151a1108004420445922a6873c3000298ea437020dcc714ef5cf0c000a220000144486fa241b9d8b79c9d854183801078111a2aa459d043754483738653d12),
  (0x2924525326245035525e383b7a579f6a8,0x3403087b4245ffcae133a3615058e0042701306a69b748c00096202581b5ad036cf4a25c934351674c0f742007a980270ca35b011d88b1e49ac4372a48374c7813b9966ca004005240fd94ae47053acc17390d7f6a58339ba0ed33d7a7400007a3802b606002360d8a0b00d0d0e55c43001190574b00d1a000004a856c06002542b8860022e0d8324af9934090200126154967784e0ea352),
  (0x426b882f8f48219084562964366d274c8,0x1a00003dfc01c853869cf300024b02b0a437020dcbb8d39e6000492040000924090dc10a48375cd03571576ed503773c1800152125d000046204606e1501369200000a1834910af7409120f503773c1800159d5400011581181b8b3fd513b39e60004b410782007b780273b3fbb13cf060005674a88fca178c8b6c88d50a653600005674a874b6c8849fa7626440f0431f9d981ee8400f65004f17044ac1b4e80ad88f7aa00400525711f931159),
  (0x1863119c220acc8258611985431c8a0f0450f06ba,0xd6c15060e0041580530ee892742166a63cc2435d03ffff22b808722166a63cc2435d03ffff22b808e242cd4c798486ba07fffe45701081b81ac859a98f3090d740ffffc8ae0200008ae02303716c69fb8f1cb40000f9b004000a094004c0a8680268151a01b1e72893408375b0060028c2cab80c004108060040104d006e1b2ffaca5360000567550ba00c005084d5deca156fbe9d85d006002989f217f1d02fcecdae8030014447bd2379b7ff37401800a4fbbbbbeddc73b29e000051155cf0c000a109282a0b1c00817009e135840d4a54c0000a49ba8180014c43b50deb635eb9d3626b82b0d7ef2d818f660bf760da88e830b5c0ee9a3f961e0801f020098a718d1f676711),
  (0x969fb75479e283be55367d5aa8cb522f8,0x3421bb2ad8060026c2b80c0042580520dd6194d266121ae81ffc508e0024c08004c846aff11d75b33090d740ffe2845001260400278800000a22f726fd27dd0801f72009cab3354669098e00421804260400272f0988e25a39e300027434a20dd7018008410080002360c8378010041b401b08a68aba6300026c21301004641257788e7aa4b9e180014974c60004c842602008b82000014c68f11cf7474c60004f130f0a0f625b062995666a4cd2131c008370082602008883e131184b46507ba1003ea40138d4f4d5666121ae81ffc5062003310001321608e7fd6f92a4c64c000149998486ba07ff1417800cc40004f160a67fd6f93a081b86181b8c86e8f99616207f373a9),
  (0x2b948b86d40ac155198cdc9a8a87a9ecb4c49,0x6b0dd50028690012cc1400d61baa0050ce003182803461bdb402909d85ead4b403410bda2006dac0098374db52d01a35c05217b4400db4801306f6d2aa240d21b90dc85eb60c0043080708163405105e7bf54ab20dc8500003f4c01541468140050ba002b2f9f2f74a43400011b8100003f44010000453015b0300114c0400011160100142d8009b11f4263391a39e3000262088a437b1570180085b0080002350220de0040108700575e58a5250b044d1cf180013e1000013e121b800009c82b6018009c82b80c0042c80400011981906f00200842802aeba1f96782198b455d3180013a126040026e09301004620595cf65f85bf0ebc95475cf06000565d3180013610095e0ad30fb44591f5c7475060004c84a01000998250040116819d3000015c5d0dc90ca6f5112f2e3a04e980000aa3e516c0261b8222c6466880394871ef2141be8091a426380109a0104c08004e866020089c0c250f348ed1a7851),
  (0x72876c6eb0b29367758d8288888168468,0x30db0d72d669b3a598a004408c861d0a6824009e3a8ed4e4c6c3c8782395f89a1b05b05cda5940b7d58e8db085b007e96ec87a781a3e934116030eb6083753412004f1060dd49d3c2a3f1aba762f4a8426b6083753412004d160c1ba92817d77f60b44de726185b6c621bb31bd1c5a6d96e365787eed7bd42875b1206e1593ae4f7e215741626ea0ca18370736a70cf3b2852f868b6c29000014474ba81b77591676253b521e3b1480000a4d686362b697abd92440010eb66106ec306e40ff0835a4e96825bf8f16cc20dd8cc1bd007f841ad274b412dfc78eb6c106e0c1b854211c73b29056f4278b6362653f606db3ef17251db3c746b005617d8371800),
  (0x632929204a3c20322b2133379e78ad6f8,0x1b0000052441b8183715363c27404f002c24b91f323c59dd412454d013800013449629dea700002734b14ef74138aed34185488f4212cca488f4213a068bfa0d012e4ac67321a0bde42094f723432a9a090026e08837714306eb45a89d2ddecc4d1310001321542b39c81bb168dbea29880009e200001495340900292298e7206ec5a36fa8e89880009a234784bd5e15c6eee2),
  (0x3439122130a8634b57372b512b2444468,0x1a02e5db5983a5b0e36fe479f0a9d02c34240dc31bca14578aa99a00002742000004cc129a09002660800009e832f153617c03000159d2a4aa95017754d012005652d00f24cf17c03000159d25a01dc9db614e3f50b1b339096806e2746a53412004f11165529a0c1562aa6b194b155374d841b818376895534041b950c1b9806fa),
  (0x6a593495844c55402e3a4a513f4d3a5c8,0x35b3621b885e61be2f4122349b2db6c21b8c6eed462962e34e811438aad26a68000013e114d048013e1000009a83a256264a9a02400ac8837d00004741d54952eff67441b8c1b9bb5ff787a76106e0c1b9c6706a62a73e98ac15daffbc152b19c1aafbbcb9d9963e5d7c223a6c106e0c1bacec25a69b000001347620520ecb36c05f769b2baf4e80837000022c27106d34150ab8831ceb2a494d02400a496ff4751669),
  (0x24b77c301e5b31249f4f491e291b60528,0x1ad1c9a89d000004c605f018000a30b2800043101106ee5306e965529b00002b3a240dc00002943a89dbbb80d95a448013a92ef64ecdbe83000149037519ec89d000e8fb62095147db104e8000026a0be0300014212529a048014a1a5278afa0c000531d2a569d81bf418000a2235513149d4a5652740036692b546692b7405486e45ec37c5e8163424b66c10dcc6ebef6ed4dd9),
  (0x148d88a5b2f9009c63190f0803c2543ecab19,0xd605d081686b6c0ae389a891adb666e12095b4464d6ca8837060dc739a03ffa5b5020002920bb57497ca9de74d981bbcd6a705cb360373eb055208e7931d106e20dc41b840de445c0901a17639d6f320680814b1ceb7990684414685b0b49486817ac90b5fbce468342b550687c12a089a000009ac0be03000144550000872024a20dc000112c05c5306ea4f7751e8630898a6902f80c000524000029200010dc04000029888375340900298800022480800005141306f423ddd47a18c2263a000021a80aaa68120051118a60dd4d5c689eaa488a2),
  (0x911ea5fb50d8347b1d8316f164b77,0xdb01569c9a59213511d620dc18371f899891ac000008e2c6bb2cbbac9a6718000451062daf05edf4b3718000464289b5e0bdbe9d620dd8306ec38ba1a60be180dc91a6c1c11b222c9adb60b84c31ccd2db6c06cbb36243e273a0306e4337a1a031afc49648d18193f89882c9ad9b0e43845eb64d2d9b60d52d7705003bce820dc60dc82a0),
  (0x37513d40323038413673b071665f384e8,0x1adb18d54dc2f6b6c6d00000288bb10851386db0331911dcd9d6d8106e0631f412db613e7677e67581731b26c935834e93c67134b6d81ac6708dfd8f3a1206ef0abc506c8a30a20dc00020d020c1bbc3c50d000045c1e500004420441b80004160418370fcef448d6a20dc00008f8218370dc3011326b69880009a207cd90fe7afee5b4c40004e4148d90fe7afee75b00db535276934d83632c6126c11c622),
  (0x5d2181e46f18cca4c5c2556a12ad7,0x1ad838aa948a6b614a000026a0ca456aa0954a9f6e9b37e993a566fd2273060dc478e71e6706ee3c7188b3aab60837618370d3235d20000292c61f687e804eb6191e13144b305ebf60993ba75b09a6169ad8175a616b60d4ad30b7583244151ac1d2ce17b4),
  (0xc7c9bb3730d9b08fa5d43434277b7,0x13a600002a8aad9a1c95135c6760001ee08837060dca2ed5cff4a9db01ddaffb7ad3ad81e397194cb6039db762e6ad3ad841b860dc3cd7435b03a84da7246b6c1426d3926b6d56639d84b5ed32db94f0000292cc727768db1554eb6c170695ba6a5b6cc1d8c9dce7cee744a94681a041bae14c1ba954a341a0000215021933530c868106fe280002130260dcb51bceff48),
  (0xb54152383621272bcac63f57422b2f3a8,0x1b5352003f207441b80002320800004d11837109c30e19cdb60b74b18f3814e8d841b8306ea30260649ad81f2c94c9d65b60a4592993ace8254eda3400e54eda68048882612d8f8060002b3aa6a4007a40883700004484a8c1bb44951438676000079c0883753448011c594d0120056460de06ed5cf08a9d481b85dab9df0d3b00837183718cc27dc32e7418a20dc60dc4150d6c0be99ad1adb015299ad35b61284887b812),
  (0x9e2e100380d900566b1307120341806d28c29,0x9182f829a348014953409002920001ec80883753448011c8129a048014c54d02400a70983751c85d180007ae0220dd4d120046e0594d02400a22306f02e6aa6848012e15352003d5016060dc508add02a903725064a2d9bddba00837183703c9b580f95052b2740106ea6890022b021837293156c02ea091ba049551a6d4d4800f140420dc000112810c1b944aa9a600f90e16325b00a4870b193a0922a346d4d4800fe81106e00008e8225183768915346c0003f60441ba9a24008d8253412004f1183751870af92),
  (0x7039be476f394339414b54445d379fea8,0x6800009f0b6106fa860dc870ae096db412c19cfb26674c0001361a200009b0c69800026c2d833ac68df39f2d31d6db54c73826f55e654adb729e0000524c1bb864622ea75b613790047ea5b6cc1d8910390a6e75b01da5d53f2c9adb01f0533e01ef2d481b85996400d05a23adb331d1d9961f1672423b6660fc65959520f3a14d120044101481b820a70d1228216215531a0000093825342400938200004bc1000024f0333453424009282f80c000511554d4800f6c0441b800023b0225114c1bb46),
  (0x2f2f529ab9234237294b2b8d2a2f27398,0xd36c0d718335b7a0768133276c41b8306ed11fb92bd9d36a6a4007930088a20dc000049c11837889d534cada9a9001e4402000027c220dc000049411837100ff5a944ab7274db0a916fa839d19db01e055bf9852e671317769d36106e18370f052a25a808f052a274da9a9001e0c0220dc00004b11837181769a01bc13c09462eb6ce88a9d6c06c3251ad84504c76fd24),
  (0x8af5fabcbc15a755457ae70a9aa17,0x6c06ab8e46cb797447408372e0a60dd61a0000115407214634245042aae68000009b82a5000013f06deabd5494464d81c8002b0c02a553577d30ada8ba4e80db51309c0c950d8d67d4dc800f4e012b6a2593a01a876304ea88b6dca2449d8663b2aece819d01624ace4b3613655dbe1b3a04b2994),
  (0x40a08d3e2c56363e33452133383621318,0x1ad92a8a1a2b51929ad800009e2f81800099820f8180009d82d70d9f5b00001347400004c41000001390558b04c9d8481b8468154a675bd40a387d35b7c0c0004d10281ec792db02e4681da8675b60c1b96398c24d6c06c7732665b0903762c8fcdc629d013569a6b606a81a5e12d6c0db1a053559db02c1298591a7404b6269ac08d8186612),
  (0x2a2e7c80564c62a45a4f84be3f45d3d08,0x34057e92412d0ecaa64a4676106ea6890023f020c1bb44ae92536763260000a63a8534090029c3cb9e6beb411a30000511475c7d7c98d18000292d2c5768d9d2554db106e060dda21bc064a9a048014c54d02400a49b620dc0c1ba8bebe1996746d88370306ea3877dafb2d821be376ab8f4302df3a2a106e14d048013a125306ef2f119925497c06000292106e14d0480136100000a6260de85e23324e801837350ec63b2d8c41bb14b24874b4e816a2990d16b047d01106ea689002270200001344c1b87889e12a4caa5990dc5ac1395a8a64345ac11ec054d04801390fa853499),
  (0x191d942f6461ddca73260e888608bd4108ae9,0x1a320285496a06800078b8025352003c5c0126ee341a1f05106e522d25183a2c016a05306ea585d3090d000008ba0220dd4d120045d012916928c1d1200800022cc0260dd30ba6123429a09002790200008b100e4287057f159363260000a22a8e568aad43db4bd69464c00014900000a4800000a5094d02400a508000052c1a650f6d2f5a743294d02400a30c8bb5f44350a79680552d723f0e842088d94d2b2f36eb463a0692fd08309aee631ba6f13504e52c0c854dc963a2aa6a4007808024a20dd4d120044b01000009a40a9a048014281306ef17bf34f613ca92f80c0005254d4800ffe0100000a6220dd4d1200449010000099c0a9a048014181306f40bdf9a7b09e745352003fe805560c1b89775cf259b88b608376000014929a09002630260dc334ba7b6848031),
  (0x63914b767976365d5a4d3a33606748558,0x6c437060dc5ed9e9dd2c46151db6e7830002b24371b306ef15a02d4873408e03add7d01d6efbdf51d191b88bc61be2f72aaf3aa7c8511346c8dc45e30df17a5b845621bfacc5b46e10bcc37c5ea21f8611bf055a8eb282262dc7591a094000122116c11a5fd3a4d04a0000962bbb787d71fca489a2a59906b926fe2323306fbaef1418e824c9d0b4b48d0d90dc0c1bb4749fd871fe4d0d90dc0c1ba8c32e1af1d1c45a074733dc7dc73a863b1983d4e0988a248f7e51),
  (0x348b0745891b2a206c7ab497286252ad40789,0x6d1b82178c37c5f33ba009c9ea74040dc20283410dc6e0ef9990d250451c2aa778e5eb6dc8d000012c4844a45a70a30970c22a2b48b4e5c612e1844a45a70a309140b2d20ea4dfc5089a0000248800004a84a6848012a10000243031ee8b40b0347314a4844a45a70a30930a11515a45a72e30930c22522d385184820672031a133efbe98e84a5342400910f8b208cb1b2a468844a45a70a309628454569169cb8c258c22522d385184b419c0ee829db9348454569169cb8c248a9a12004916c86e060dda2bafcbc537c22844a45a70a309480001296c86e060dd459bd1d3b318398eb621129169c28c24e0c2ce4b16961b111ae509b3ca9d5ade8626800004e85b108948b4e1461230649bfe7ed78b42a2d1cf06000571d486e250c1b973b439e06901b471d3621b8183790818f2dc336327e291),
  (0x2348518155402e465076a056525b4e378,0xd072e9551a3621b8306eb3c5969a3621bea0c1b9786ba129d30000159d043700000a2217d42214ced8837386ef39067aa04e740081b8540dac8c8961e7a03d29d04370000414131aa3453412004e854b34c3d34a800009b09b21b818376886af792a6812005254d04801321364370306ea2faf66159d0d90dc0c1ba8e18ab6ecb7a4370306e297f302569db106e70de4b90241193e23a321b80c1bb8d96a51268c0e966337232),
  (0x2b4d72df94544a82412e422c3123422c8,0xd0089dfb825b21b8306ea32378e919d073c3000288aa4372528a306ed1b9ea6872005254d02400a490dd4d02400a62534090028608c1ba8e42e810dd4d02400a22ca6812005041183779655643700000a48306e283e6e82a43725060ddc50554973c300029243700000a620c1bd0a0ae810dd8306e4d9c6b6c16d444f49d0d90dc306e079aeb60c95053a2740a840dc0c95b05b37bb741b21b8c1b81e4dad8325414ac9),
  (0x3b526753485f3a8f84cb4c636d5867508,0x1a181d9399237793436a063efad8873b0c62c0000144468ab94a711c5d92a3b60a9a49ceeb82355d5c74013c4b0502506628b6cd82aba45941e2d286d148e950a0305563c51a00001298114d090025302000024080e3c53429a048014a121bd28000413015151e2a53600005674000097408a6809002a8840dc00002860aa27606ca000096c0812911c64d34240092c08d081b8517d409e7830002b3a4370c1b87e183a4cedb6c106e12e799644f0fceca78000144550081b92810b9a95300002920374a66f49),
  (0x5059412446325a225553685b802e646d8,0xcea060005243adc8e509d039e3000268839406260960000139035da2f274128165534000009e206985c3a9a3a035d9df276ce620002720a7148f00d9d005bd2d35b610dd9983721035da25b610dd9b306f41035da27439e300027434a4370c1b858535536e98c0009b0846421cd5263260000a49b74c60004c8429210e6e9b09127f225b6d800009a2db35e255dd2733b6db9e3000272db1c6ff8b5d3a9),
  (0x585a374f3d3a2e2f557b6d59905155508,0xd23260000a22a91f418c998522e0001496eb67e0a03a74032c6bceccc968000001421b24cfc7d9d054eb75d954e54ec65c83ac2250f32d0888ae854e80b56ca1532a6809002b2d975d601f54e43753412004e40c1bb8e2e3e2cef79d0e78c00099826284290dc60dc66855d3180013104943adaaa92e786000525d3180013e100000a62296d5743a630002742a8b0fab58673c60004d8415c99c89d0e7860005115458219a),
  (0x4d3b4c4f8f68d761553640323253522a8,0xd81eb91433b57a17408e3e8db504a31831d366c306e75b29a85d2db1840dd8ab6317dd4f3a000012940453412004da04206ed0a4f88d342a29a0480144545b16507c46a3260000a491929ac4801498c980002860c64c0001490636c955e4e9508c98000282095509bf44a92000000a28324628f333a02548231b5196c6aaab748c67494e5c6e88b64e73b0f773969b54e9b21b8306e22176ca752d90dc183713741eb1cae74043d3b812),
  (0x222958934f554f543923432e3f393e4d8,0x1b2d83dc496c8ecab26742a4ae98c0009f083b192a92e7860005240000298ba6300027421aa8d6e86e98c0009b08686cfac373c60004c840ee4bde4e86dd3180013c4583edad86000026886bcdc91f89d8607295472d2ce801d1994d36081bb5105ac525a0371739eaced8cc961fb7aad69d0ca03bbf3e8d95087415712a53d53b6d081b85ad969e0739),
  (0x2624302ca388544e4124512f4738722a8,0x6c3aed4c93a0066f4f5ad8a5ad96893b16291e3d33a0000124a0173c60004d60561486e0414c1ba595363260000a50d281037000013f81b142cab4a8094000028c2a928f363260000a10aada158c9d00000a632593ae4c70f6474cc29170000a48092ba82274012c6a6e7d680000014c6dad55c9deb0a9241c4ad9d90dc00001421183768bb0b13a9a7405561e392),
  (0x3f1282e21664e54a1f0b93c46270f1a050439,0x3486e43721bb080b20dc00073bc00cc0d00001ebe009080a38340bd8684702b6340000251402e78c00099826284290dc000203600c20a60dd4b340000250c02e78c000988200002620800009f8243753412004fc1000080c802000026f8098372d19180002b3a29a02400ae21037000013740750c95d8d9e23ad3c9b763230000571565275b6ae5206fc9d8da3f7a136916ae4e8e521ba9a090027c218374cca68d409c6656800000a22025214d),
  (0x433c457f5b5a463b465d3f46465662868,0x1a010370badc0c85a760658b67ce132e75b086e2561bac2951a6c21b94b2990903d8258b0dd473bcd34db021b98dcb17e2a9e6696d810dcc6e99c5c7f19e0f3adb10dc61ba9170346b6d984cb092424d1b086e546399106cb604376377cc432a57798223adb662e69943294b6f5822633300b6f39db02db31e9bf896c47485e42f213882f27b3a00d217d837306ec2f316c316403486e43721b8837788054cedb009958880),
  (0xddba947c7b2ea96981eb1a7ad4b57,0xd6c21b8000024a0b0de41d8dc84b5b086e000009182c370fa729e99d886e0c377899b359bea740206ef14606e0f146b610dc00002542c3758ccb74d6c21bb50000126161b8783f792d0081b8000028887d4170aca99c22542a7401753d41eacb6c10dcc6ec7b254403905c4740206e181b83251a010370cc8f4d3610dcd586f20f07e525ad843700000288b0dc3fe15f3654ece946753a00b74f4fdab2),
  (0x35423f33353a3f1c2e296cf046897f9f8,0x49c47c9b135847023a711f26c0e611d0024d0242f06fe548d0242f06fe740483a11caf49a0130ce81404f96152b335950fe611d09a140d024891f4483412247d121a01037314216214606e1123e891a0103752ca64240f609782a594c8481ec12104000093c08c0dc303444ec9aa804aa968fe935e9524094d4b29909c0f60a62bb8b3b330ffe75b621b800002520b0de437d3a4c24f96d886e2965321207b049c130de6621b7bbc4db11),
  (0xcf399b864637275a445b3f3f2e36a78c8,0x6c04372965321200f60ab0a965321200f60acb0dd4eed6bbd06986ed376b5bed74ed4b2990901ec1321010376ac0dc63338ce3039db8446000159d086e61b8b31fcb64c584701ac660535dfdc63181b8ddad6fb3d3a16f5508934db10dca986eb38eca50b2cdb360ba69021e669d66c21b861ba9737846cfa5b309b43a8b1243e740001f2080e36a868236304fc91bca0afe959ab26cd00004e8672c00013a10000798204b36cdfa63d29b0b452ca642401ec1545552584628990f9),
  (0x3f1c47686f2f364b3e33353a1a29827a8,0x94840dc5f5711f33a046651a6c21b9cac372a66534d8437000004e849586ea0046b40206ea800009b08606e6895004ec08fa82ebd9c08499bd2173a74010370c0dc3ba44c96010697c5216bd73a6c21b85455d34d8058ee917259b602d925da06ce845e51a0314b9794d0000009882a594c8480f609883a2e26a1118000567421b95a561bad5b50d09),
  (0x5c2e6b2c1388e0e6c3301c8bc361e1bcce3f9,0x1a00007de020000486054b2990903d824302000012c8199a4226000144552965321207b04820486e6591586eb572a8454b2990930f60a4a965321201ec149000012f0486e52ca642403d828e0a965321201ec142161ba8e73aee8190dca594c84807b0514152ca642403d8298b0dd4e17f6a965321207b04ac168c372a4d9913b03239ff834e33a052ca64240f6093824376a61596b40000494121b80000288a965321201ec14a130de0689a544c8c10000052461b97d60a86ce908980005115421b8c372fdfe225b70a180005240857fddbe0ceb6c06d66df965b6034d92718f5d3a052ca64240f60910840dc61576b400004b121b8ab0de0689a4c4c910c372fac14fd9),
  (0x242330251a2f2a353559a2355e5962758,0x51e1b26e4e806e01f4d002e86c99926929ba3ece89d941a012e412324340ac824648d0038fd558cb26804cfcffcb74a0dc6aac375ab05eb17ebf3b6c20dc2965321200f60ac986ea538280285420899c140142a0047770521b90de41bc83795540d7c0007ea0204be2a639906be0003f30106c16bc54c7321a00007e20250a6c2aa781ae59c7c8),
  (0x2b1289a4c261c50279399e6422315d0c402f9,0x1b6d812a3b7c6dd96b70a8eb0615f31cbacb2f4c58c264e180cc4adeac51d043706438a7be4cc44d6198af98e5d6598262db6021bb1ba72f578c4abaa98a38eb5cc0010d0745106e20dc206e1037d8346c1800216089809e768c66d00a761a360c00109044c04f3b46335807635565022839460279fc2320e0ab54a9a800009cc6580002642232c00013e18c94b29909c1ec13e10e32809e7f08c8282578aa7ad00dc6369a01a1b3e44a1c2e6b0728c04f3ff08c990b9ac1ca3052ca61212f3fffec9908e6b0728c04f3ff08c9cb92da7864e837017a6802e86c9b92),
  (0x4086534c4d2c1e80304832282f5c80498,0x22f28632419ee4cc7653c0000a63a852ca642403d828c28b2adca9800014441a2fa0e1b2a6000052436aa1a993a6040dcdb181b86bb1adb274b1ce49d0d5a9ab6c43752ca64241ec11213586ea541ab76185d5038c275b621b830dca87a3eb6c011d19dec9d21b826550d012e24d0891a086e14ac372a88a052cb49a086e0000026c3ab0dd5863d195ea845b0d135920e31253b31),
  (0x1a96c9501402382e124b468be28188d0482d9,0x680c96d5b53a93421b80c3776360d4c438116c01d6b27bf7f23926327c38003f3018be1c001f980be0c001f980c1000212260c00c35006273bf48c8d6bf0003f10121b90de41bc837141760d14b2990907b045a05a1463ddc001f780dc34026c680d9b29e0000511543154b2990900f60a683a29534a7800014900000a480000141054b2990900f60a082a594c84807b052c100000a582a27ae552ca642403d829c22532b454a942f776ccd4a960393a2a09fa960013a4c97f633a0f0b3a6b59),
  (0xb3c4805c3834348577cc8d352a3b37448,0x1a54c44b83cfd78c5b0048200041204000024209b8a0d34a98897079faf18b20091400081c0884700009709a12bba4a54a0000571dd486e19461b9c7e5ea26654a0000567406b6cfb205a700b81a349ed2e7405b6cce012a7008bcbbcb93a7654cc4b83cfd78c4d00402f5b66666ed3a22800109079484700009382aef8a344500020e0800012a152ca64240f60950908e00012505f899d342965321201ec14c75000009182d0d9c525a02511a2e77998c12a2a9aa7421b82c3617219606e668c1e3029d1140008308f533e8),
  (0x1fa152ee833cbe131d36af86a6d178ec64bc9,0xd12c60063d803701ad760007b700b70290bc85e20bc4179c0d1415afc000f6a0121b90dc41b883712056ec1a000100c05ae600080602d7e0007b30090dc86f20de41b800040380761a4a4100020080b8a242fc2ab63400009624500021f0308e000125061152ca64270f609282847000091c0c2380004ba04af52a6800012448200043a0400009182a594c8481ec1230400002450200004b605a2a9ea524500021b0308e000121061152ca64270f60908242380004860611c0002590336a649ba3954b2990903d825c22e174c28d108e00012a18454b29909c3d82542211c00025503b80cd342a0ad0d938254952ca642403d82920d25374919d01b0d61e5658d056bb4aceb5a72e32ac8ab779d2a6225c1e7ebc62e8024500020b02423800048c117c1a8),
  (0x255e6066303c444c845f31343e503c3b8,0x34ccbc0c69adb6d98837661bb8c477b896db6ce41bb1837527d84308ceb66000012c441b986e53b64e9adb0af0b8b25b6cc15a4987bbb3ad8906e1837524151ad8a5906e18375b3369b0898000531d4000026c2106e300df225b850c000288b412beb11886762cf74840b53a30c6dc925765b6305964a8ac934eb6c240dc606e5daf7126b1b193964af8996363746964af899),
  (0x86905c46595d121712525ab7c57f2b538,0x359b00001244106e30ddc2d4040be49a22cd94e110025208370c1ba8b386be1e2b9631d6c08370c1bad15aaaf8348d6d80bb9cab5cb03935b6cdb63b5a865ae4cf045b6db6cdcbc91ef3dfb69a31d0f0340b3068261a29c22004ac158a61bac6c22c00027434a3142ad229b08b00009b0800009b0800004c4129c11002620963056b6a7044009f0c2230000ace8000024a0883754c3771b6a3d13b60e41ba9c04400ac8c1bc54951e7a674092a3c54cec04837306e2ed690dfe9),
  (0x30a14ae44121086e45119205a4b108a0f5249,0x1bd850c000288810b0f2b3099e1130000a4b1f489c00052457018a19b4eb619206e3037163a494b2db636c921f1572e69d1ca1b428d36041b8c3759685340106fa9c00ad6c68837186f33452b672ab6924e9b0106e61bcc154cd6013941fc427429c22004b879496546802d595340d562dfea888a7011002b2d481b8c0dc5b50bc9951b38c1ea495c45b3ffc615de8019369183d492b88b65ff8c2bbd0020041b8c1ba88f7ed),
  (0x60655b756f84d78a7a4c755637873e768,0xd6db00d3605080c36caab522db19b12bde01c7112d0c86ed8e8837241441b8837081b9c0d1e8001e3808f124e518cf5004b7068f4000f14047892728c67980370d1e2b428000786022b56ca30678802a78d000004b41000024b02a7088012d040003c10115ab651833bc0179a14e04400a3080001248165106e61bab854a6c0000ace8568100048e04579e79baa7011002b27b6ed61329b00002b3a28100049413d655609cd98106e61b94c9999446741a841b8c205d6800009708000028888370c1bc0d131f49a4860dcbeac546674844c000298ea08370c1b97d4e192),
  (0x4167629adeb56ae9035caa365ee47,0x3416292ea9c04400acb461bbb16e89306ea71100232060dd4e344f6ab3a437025850d106e5140c1bc1c341192369441b800009182060ddc45b6abaa4d01a800180f0025386c5658edca88b400180d00260d5c69952711db60000254230dc31546815c0f931d00671a477e0f022db6000027204962a8d02b822063ad836d67b0cff9bff26b6cd82d8159dec7f788b6d9b6c778bf1cd3216ba63a106e0a6978d0c8d6000019fa0094f619fe4cfe4),
  (0x8217125fcd539ea867546178373f726f8,0x694e220044e0470a15ab6518307600661a01363406cd94f0000288ab4a0b1556f1529e000052400002920000146114e04400a30800000a48345bc5d2529c088014210b154f5eaa538110029890dc00011b04db30ddcac5bfe4ea7011002b2083753888011904db18372c8d18320cecdb66c00182b002531a2e5719d94f000028c2ca058a61adb61aa800304e00546c5bb84edb21b800022208a8c37728d148a8cedb0d11a290f59db10dc0a34522533ad886ec00011613661b9543649896c437600008909b661bd14364989),
  (0xa75d76a43040c8286b5e345321938aaa8,0x340000950a240010f0444856ad874610f0763f31126a5000049841aab61b392aca5000048846800001445aed2c25969c24856ad874610904db00061540094e3283f4a5f9d1b84e210b52c262cc1826c9e111d51606121d179fff184f00238b03090a8bcfff8c2780134c28d65015a614d000013210a7044009908d17fb5aa85380880154429ada8dc4e181f92a5e08cce44370c1837b254b3599d036d7ba68490ad5b0e8c2089b6000c208012988e4992c0000424db2b56ca3060fc00ae3d862a667441ba4857ad8e8c1e38090dd20dde0801e380eeca0),
  (0x4f0b0984852c24b02e1b984fab27c178ee2a9,0x9215ab61d1843e05aaea000c3d80150c7e494c671b6c67e3ba606e6181b8b6c67e24a61902362bb6c67e0da741242b56c3a3085c0951280030e6005a6f8a4f0658000042a049215ab601d1853124856ad807461492b56ca3061c400a52595147569d0081b98606e365d05a4d210e027cc19e74061b2e82cca960000106810c553094e36c9e76454080020b02810ad5b0e8c20b03b1a000049c16544800209022242b56c3a308240ab718da680001250400004c851200081c094e088013212242b56c3a3081c0b4367c894a00009183a0aa9a3f515bb34e088013444370186ee2b6dd40b1a5adb75029a9),
  (0x5034652bea74ce746c5e9114e4024c99ff369,0x690bd242b56c7460f4a0121790bd281441799aa0690ddd05490af5b1d183d180486e437106ef0400f46014ec4ae83486e000106c05242bd6c7460f420121b90dd242b56c3a308360320dde0801e8403b1b7c121a4aa2a040010640440856ad8746106405e155a6f994b7a46800012c611c0002460a2400105c0508a9da20048c144856ad8746105c0611c00024d0257e144ddaf7c9a000049100002420a0400105404a7088012104810ad5b0e8c20a808000125816aec265866188a5308e00012e14480020980a1153b440097091215ab61d184130184700009240cda9715ef892311da50a7088012a1070ba878c5ec8d847000093088454ed10024c2211c00024503a0e2b772d26aa015b5b77dc06794a708f80005244a708a9de8801490a3b5b77dc0679d01abb37a2ca5022c01da329e756704b18ea8b13090e83cfff8c4080144800202808890ad5b0e8c20280c2380004ac157f04ba090791aa2c4c243a0f3ffe30fe00502000806022042b56c3a30806026ab0532a4d911354589848741e7ffc61f400a2400100404ca44856ad874610040611c00024e0b3b4bc39601e062),
  (0xbeb367fcba32399dbd40524a544c4f5e8,0xd6346249d9463c2040003c20441baac3752a19674b335c471a3124eca31fe080007f8220df586e9f44dec0ad9898d38088015934be89bd8052d531db600008a2f831a3124fb28c8a24837d70400e3b004c1ba8d59874a1c3b07518cbe0c68c493eca32323820071c8025a38059c9479dd5c742d2a19e5690d01514a86795a46818d189276518f30420de9586ea5ae4f2a6079340c68c493b28c7882d441b800009b0b0dd45a72e6404445a36a8e3748bb4463b660b23b81ba656a85a8e99835f5c3003f85cc5b6606baa9fdb0971eb4a3acd82a4dbdda64a9889acd988f70093b068818b6db6cdb25d90c682aebe551),
  (0x37513d2b243f29353d393f5e3c77c9c98,0x1ad9b1a97a1716b66da000005116b92b513b301bafe85a3ee9d0010136b255f58b80b3a06a20dcc1ba6553400bb0b875b3603b5c95a49d0041bb0dc2909a6b66c1d1e51d04b6db605d9537688ce8c68c493b28c7ac09bb3f41a6282ae1bcfa321a0000888229c44008882561bcfa32347c18d18927d94647847c14c6b86249fed191e10e186f3e8c9a3e0c68c493eca323423e0a635c3124ff68c8d0934c0ce4c52),
  (0x18b34ca291ca68663c34232682d5c210ac359,0x3401719b08465a5380880159000085409ed64a3018927f6519345e6ed5c75529cd7d00042604d4f19847d937ce815e7c10934a815708bd376529c23e000149129c22a77a200524a66117a6ece81783a0cbbd2c03ae3279e967f9d02c5106ee0801ce20098375bcd039400004e41106ee0801cde009837772af6b23280c4939eca32b2f6b25180c4939eca32b26bc14001590000137074e50c00e6d004519bdd2506b11e04ef630189276518f240400001421041baac3788879ebb4cee30189276518f1c04c6c37153c8cbdb4edb00000288854eeb48753b00e30f3a8bd9),
  (0x188c8687e9b124f78d669f93c624a129f6229,0x340138db09825a00489ff366ce0af5c47a4bb4eaa652450854a3018927b28c82202ab9a800009ca32c0001321232c000137063253b22004c8632c00013f063280c493d94640f012ebc56b50a7044009e25aa53519600009a223253b22004d12c554d7b5928c06249fd9464e5ed64a3018927f65193105ed649518386249ffb464e4000204809ed64a3018927f65193905e5535375ca6bd928c06249fd9464f84f6b25180c493fb28c9f0894cb29a19b66c94603124feca327422b40edd6846580002660a3280c493d9464030155b91ba93a9c110027608c1ba953bee6ce8232c00013e1465018927b28c87c0c6d7d1a6866106ec371111be25b667b5928c06249fd9464e5800043604f6b25180c493fb28c9b0bc3ec155467400b64d4),
  (0x27160d86b482198483d5fd7409a14a21fca39,0xdb63057b85e373e160475b3906e0c1b8137088b6935b6c21b8c6eced481916bc7498b6d9886e31bd1cd481916bc7498eb5f40010bc0441bde0a20dc41b840dcbc50686c280021680a0249ca31931002bc78a1a1b0a00085603180c493b28c79500a0249ca3192f0038f146853822004c30148a182a40dc606e0f14d7b5919406249deca32820bdac94603124ef6519410630189276518f22016bc28002820aa22800079100883700001370586ea2f1935ed64650189277b28ca70bdac94603124ef65194e18c06249d9463c7805af0a000a7080000524000029c20001e3c02a70220052441b800009a82c37a0bc64dd7b5919406249deca32942f6b25180c493bd946528630189276518f1a016bc280029434a0001e340220dc00004cc161b96dab592d540d441b954b321c135827b0260dd3fcc3796755829da8d3b3d08373943003a9c0161bb44eee3dadd3ed64690189277b28ca22368140014474f6b25180c4939eca32b2ed3a9c3e594fb591a406249deca32921b40a000a49e7b4bc8329),
  (0x1a2722975f95a3542f35603d373f4b3c8,0x680f141a02481f34340903e68d8cb00004d859453822004dc1481b9c5303e69a4678000264254155e69c04a33c00013c4000014914e04400a49654e39e33a120dca70440098823820076a80260dcdc00884ca33c00013904a9e87c1aa7403e40542926b50263393c8cb6000014447a61abb5736b4a76332c6613474d73a663e7028a3d4b600730324a5a77ce86a20dc61b855d9c24d6cc0b94cacaab2),
  (0x3d5344d52e392e44409d363e45445d528,0x68cd412dacf3e8cb000002889ab7f2fd5614e481b872f3c80e53cd2780004b8653c00025c33400025c309e00012e160d8a348cb73cb400b57ac064d002765cdf5c2951acb9beb853ad8481b816af4b8c9adb00bdbf8e2f1a5b60a4ca352c86121c969f6ffc949e5b6a76fa79d603364cce0b235981f64fa43f1e4d05415ddf9e6339116012b0749d1d62e08eb6d9206e0f796947421d98b6d8c16337a9bb69bb931),
  (0x493c6462478b54363b5b2c3a3925377d8,0x1a6c41b830dcc2f8924d6ccc8d5015a132cccc43731b95ec95dd388a911da5041b800011504c3780c8a358000012613de7efa6b00002442a820dc0000888261b886a9192db000000a48e2faf62e59d36c0e181e52cb6c0d56507a6374eb041b8000112161b94dee8d662af98e24d6d8176182f82cb6c615da4c248d3ac0743250d7228123a0a091a000049c148373288a306e9fd521e64),
  (0x9b71255e9e4e4fbdd6c2eb13a93e7,0x1a25124000254258c11aa626800004984aa9db51e09525474e59a418003c6c0100e232844e8db106e00002330261bc04477b096720dcce0801c3700260dcbec21826740702a3694906e31460dcefeba69b354d00004d844900f8125b00000288a680002643a92aa87759db041b830dde2fe7f76aa9d025c03776cb63106e0c3778bfa18c77a7598837061bbcc3b0c24d66c41b830dc5406d8acb66312a670ca6f69),
  (0x1f2b28874a4a304b203437486f6142618,0x346092ca6b00658a81ac6052c540dd8470000930b2a41b800020608c1b96551a084b0000910838caa68212c00025889172f5e80a4b6a1d9309e00012912b6d15127404669a3404779ebffd935807cde162ea96d9987664055230488e841b8000794802a41586ee8a3a0d000042701041430370a28e8688ab0a048fdfcd91a12400025c242e9d0ecda2e4),
  (0x508ecfaad261220555521348e28280f87cf59,0x34041bce451b9643090a4b4fb7fe4a842daac8765b0c2499fd9f7fa75a41b853844009108c1b97c83decf49a6c20de7128dcb21848525a7dbff258861808d891f2d66c20e1ff2e4456b11c6c1c71625bfc0d931d31520dc00010681b14a352c86121c969dbff20d02552cc8726b041a04c1bc16340000908308e0001210520dc0001058100002520946a590c24392d3b7fe41604aa5990e4d6082c0983759a422600014c7528d4b21848725a76ffc824082e55a21430000a22434daed850c0002926b446a93a2a050bf7549600004b1052b15d493accd9b4dc013849666cda524a0466b3a906e000085824a51a9643090e4b4edff90b04aa5990e4d60858260dd4b28),
  (0x4a134f4c05ea7990b9341cce0773b346ca6c9,0x149000013610000053114e04400a623b3fcb93a0000264263384aed92db6620dc00001350461bb847e5ea06758c41b94e4400826020000266080001238130ddc2112ca4b1b106e53910020880800009882000048a04c37a0844b293ac94c41b94e440081e0200002430261bb85aaba6b53822004f13906e000081a02538440090408c1ba8bc085c9600002689e883729c880102c0400004bc130dc43c05166766db10dcc6e579bae14b1d8c4759c837000040701060dd4c75a1126b6c41b80000948261b8b66ea9196720dc000100c058306f30f8fbb619dd69520dc29c220049411837813653400004d10000136184580004d8520dc29c220048c1183730acb51a4d63714861214969fb7fe4e6149ac6e290c24292d3f6ffc9c820de9328dcb21848525a7dbff242085623389d6d20dc29c22004b84c1b9d96f4),
  (0x52ef5860696275c67d794f71494723538,0x681a87c8c2cceb2b42b89a6dc56184853da7ffc6072002c86e60000268986e50d933a021adb586c8b01a555f539a47415c3d247580c1bae2a6ed952a1e9d9135b321b9884eac83d81a21146c5b6035a7580fdbe8ed03d48e8ead05106e0001f2a00aa81586ea783400010ac0441b80007c9802a7220042b01000042980586ef0d29c22004ba04000214403d0a181b8c6c22c00026c2caa70440099c08e14334a884d80004c8486b455261130000a4884d80004f129ad17421360001344d157b58c00004e447727e6275ca0702a6aa000027422505388e1a),
  (0x741b7b323a7f505e4c3636433cb55f2e8,0xdb10dc0003f0401186f42b4c0d099d0b0ca1a000010481316c500060ae002a30ca340626c425b24d0199763c0374cb601037dd4000092823037176b6dd154ed8040ddab19a06bd89ceccc86e30dcd9908df783423b60206e1c6681af5d73a063ce3f7fb6962d9881205c273a010370c0dc461fa34086e27f99185935b6e2b0c2429ed3ffe30410016437061ba4dfd5c8afa581800303f001138fc5a12be75b60b917c68),
  (0x8413c526e368f45e7441930502337248ea979,0x1300401399810040d019802009b0a9d308c01399802009983320060f6002979b49ba0000102c04944516453400bcfd4b506ed2d45321c13582742ee43b44ec21b80007ec80230dd4a93cb3674010370c0dc2029a021b89e346b453808801599802009a34b4949c276d90dc1ca1801cf1002c37717fe4404ce829c1100264225052a6802ebf17d6adc867c9db6437000004e461bb84a9e5d7675b0000448420dc38200739c0098372a17034d36c21b80007e280261ba8bf753096c000114420dc6b8200738c0098374ffbad699),
  (0x221a84e2a77bc8988c1b3307c7b4ec388a679,0x35b3605ad54ec9c54b6db106e060de06b3990f8b3811d60c517451ac1b0e6cba68d54589848741a7ffc6126002c2c6a2c4c243a0d3b7fe42501557649c92a22a2c4c243a0d3ffe30910017a16351626121d069dbff21180ac7c91fe660ddb0c1bbb65fd09da75b06b1a8b13090e834edff9045d205dc0cb660eb716a6de9d51586121cf69fff18448009c56184853da7ffc61120025eca0d785055d0091764340001168129c44008b408ad00917646832800041501316c50006106002a30546c736934000004c8400020980800009882a704400990800009c82000c204004d2ed12ac2f2d2b4d05c1f05f1b08ce980000accfb135d6f90cad31),
  (0x260f906833f9813b1f416b474501a0dc86729,0xd0086ed464c82e80ff2d2c8816f61919c476c10dc000014930de819b23e0eb56518eb600008a2106e060de2688b3a3d91222db000046420dc0c1bd0a88b3a3d91223b08000824088010040180761a000040e064516351626121d069dbff20702ab8d000020502000049c1490a352e26121d069f6ffc93822c6a2c4c243a0d3b7fe40a06d429ad8000043d015494001855800a8c3ddd6c92146a5c4c243a0d39b7fe53151626121d069fff1854800a4851a9713090e834e6dff9490b1a8b13090e834edff90ec056b401602741886e38288a12d8040dc30370ffd7c899d6c0a88287e92d8c179ebcb8833a1886e545d9098ccb6c10dc000014930de22683ddefa9),
  (0x5a4c2d319b2a282e5172427b848446288,0x1b6c20dc61837a14a2b83cce829c110027c2e5052a68d4179f8bea888d6b90cf93b538880111816437000004c8461bb84a9e5d76740682c8f92d72abaded94dbfb0c439a740000403011caa62e069a000020080b5000004e85c07f20951110dda2293471b3b6c0001150441b8183779ae16d225a75b620dc1c1003a92004c1bccdc8e24ecb5b620dc1c1003a8e004c1b9a9ece8ffa76db026583e03b6ef9d033233c24),
  (0xa73c76333d367e30299b635cab885d5c8,0xdb321b800001495b8a642826b04c8586f4182cad13a0040dc0ea95c2506ed2d45321c135827e097d359e4cbece2486b4c79d0040dc3037080a68a510dc4f1a35a0a7011002b8b500061de0022929384e8068060ff2cdc0c478b5a76323000056400011c81083701837a17f96e68ce000046e040306e6755c5a2e9d0538110028422506ddaf12f5b6a90dc00000a6272860075a400b0ddc1ea80b8b3b6c20dc1c1003ace004c1ba8cafeb1fe539b620dc060dd4656b46b229d6db08370306ea328ae0f32),
  (0x968966b73a586b8c78387f733c536c2c8,0x29c04400ad0840df69400004c301181b84da9dd8c8c00015304a7011002b2096527f95a4e84508c8c00015c555eb03e533aa7110023280990dcd5ca1801d9b002c375895ed8505a70dc4bdd768b579b05c428c218c022cff3f09d54206e72860076540089fe51931740441bb4e0801d9300260dd65eafada3319180002b3a08376a306e5eaf7e9b3a045caf4c81d532800045701494ea200457010d3fd17263230000567421b8c3712bc78ad54e01aa5ece39457ce80000429807952145914d0081bb5000013381181b87ea5ad02f4b42cc9),
  (0xfb924f87a479d8a450269a10a663bad508fd9,0x2839ad8d714861214981ffffc94a439ad8d714861214981ffffc948e6b635c521848526077fff252f1cd6c6b8a43090a4c0ffffe4a4186e5fdad90b5381d516b182b9d5633b1ac2236940c836c002060aef559fc3e0305134300001361352dc5c6e6e286f990e2c00004c85a00000a22702388ec51984a0b23b620dd830dcc1dd936c84d163f1d8e9838a08405554a87b244fb07764db0c0c010f763a19bc2e1eaa3f9901c4d6c41b998577f8bf0172fce922db620ddb3361b902bbf6fb439f7df9258e9d02883721b90dfb81641bcc1b982c2000206c022004010ea0156c3400011c406100010320129c44008e2024008021cc03b1a1e28000438805a14705000623e002a39a0000027a0800043780400004d6054e088013d0400004c501000623a002368a),
  (0x188d4ae2f3a1acfa46874b0987b39b3d76679,0x680606e35bfd342a0a8dd6cf254914e04400a4948dd6cf27404965369996d883760000119186ef1752d74ed4ec837038200775c0098372c3650d906e0715c1003baa004c1bc893a524688370228bcb0720c9bac64c000146165106e000004f858d715661214981fffc774400986ef374a3b09695118c98000284200001421106fa000004e858d715661214981fffc773c00986e6848776f33cecd8c3d18d2e5320c88eb620dd80000132130dcd96bd7d9172cd8c641b60010f04c64407acfcc23ac41bb00000268b1ae2acc2429303fff8ee380130dcd3f9312cb6f9c8715b1ae290c2429303ffffe5110303713b3b802f4eb60641b600109053df93effa4),
  (0xef998b46f4163978ba35970ed51d7,0x1a4a6000013a1600001330560a56c4a93c0000a627a62b4d14a6f459ccd5c4b5e5d4e0af5c4780154e8c0ad769251b2990b18606e2feba557e9d334c6f9424d3186cbb45a09963184b765506a54e8cc58df1c49a558c61b9b36a4a1951000029230559dcb9fb6a74633ca6f7e394b39653d3aad6b08e88370480a1a012028),
  (0x1bb74d4a31372d2d7d2b3a3d5c2e9c368,0x343c5366ca7800014c7529c08801490796451906d80043501778a9530000288b415e869eca9800014907acb7793a55985e8aa1aa49985cb93ec13a6358728392c64929d1e6ce8000027c220dd4e04400a2254a281eb313a93a6e4e830c3730b0b925b0cf4fafaed13d9da41bb1860dca66a7276869d6d81d22816b6e8f1c5644b8ac3090a6c0fffff272095dc00274dcaca2a564d4),
  (0x3430c6e9128c58606789104724f1fad502179,0xd3600008e82363cddacb2a75f2d9e920e656354b9184874607ffffca48db23c19b7a97b3823a0976b2ca9cbcb3600008b82340018da800a850aecd08e7223b0d9babe6f0680f19931d31a57097181fabc706e002635c55984854607fff1c1b800a20200898222fa71bda323404538ded193453811002989a89b91e94572969e920e6a634ae9097181fffaf2888f49073634b212e303fdd5e511127b57b87d58739b16edb07d2ec811d016ed5f861ef96c6b6dda8576500acf11dd7cebc45b5a8c632846c0021e808b05c428c206f00288080233e9bc484c8d29c440089e020414f05000319f00138680bd8),
  (0x2d69211a36262a7223792e4cb73c573c8,0x1bd2edb8074986e00000a49b6c379a933351ace8016acab5455958d40b19405f13746a09ab0aa2268b481b7621b980003e6600461b95d6c1fc9d00a6f1758000045604340018e4800acd6cb0c9c0044685d36745148808022702f2ca342e51715861214d81fffe3e52004641b600103e0192ca686a6526c38e1895116800005084b14cb2859c6da5ab9196bae9),
  (0x2fc6f4c85111c8c43a1f370b0190d12084d12049a,0x3020dd9b945c55984852607fff1c40800986ea553be81f54e86bc2800288aa186e09e9345bd2f6b0725ce2e290c2429303ffffe525ed60e6b945c52184852607ffffca49206e033dae5342be75b240dd811a94b457ae5b633099718bc194846dc5321413582688d8a8002243a3c462792344495c25c607eaf1c3a8009b15000471225c55984854607fff1c3a80095f019a848e64496425c607dd5e4510c892c84b8c0f3abc8a21b4892c84b8c0fbabc8a23611259097181f757914528904981d94e3ea600483496425c607babc8490099e77a8903e8892846c00211c026c54001192c1710a3082e400a2400c7ac00625fcd1a20ddb0a0008450090dc86e582c83780100416e007e1a1855c2910100449011c155f1a000024102000025502a708801208122020088e020000485017cd14e04400a1834a628c836c0020fc029a53600005674a815196ba29c04400ac88a9c7b29b00002b3a0451add),
  (0xf2b80df153d93d14cf188b247f4921e968619,0x696425c607abc64360029c8ae12e303f578e284004920e4f695825c607f757937819c9c55984854607fff1c50800a5180802488000128817e93c8a9b4ac84b8c0f578c86400451a924992c8426d022401004a4f81a422d6ae7470a6c5400117814851a155e05468000091409241c9ed2b04b8c0feeaf26902000048e054e1100245020000125817815345381100294225a5000321300118154a6c0000ace805c4d76dd30c490659897181f855e4c6064f6dbe626700004b411353a44009682490659897181f855e4c205e803e64e820dc090406b0371478b4274083754c1cd728b8a43090a4c0ffffe49c1d651715661214981fffc711a00261bb52076d7b5839ae51714861214981fffff292f6b0725ce2e290c2429303ffffe5240000928220dc0f6b0735ca2e290c2429303ffffe51170400e22c004c1bd1103b6fb5839ae51714861214981dffff9521020dcc1cd728b8a43090a4c0ffffe48c1d115be1096aa00004841106e04a306f2655d96254994f000029200004b8441b8000005311837a32aecb13a00004a8415183776b167c32),
  (0x4db8e00f6c3d6960fd1609c9e2f9c4e343009,0xd6be800202e0090bc5c0521790be120144179c1ad7a8002288090dd1056c2800202a0090dc86e20de004010838014fc35af500044f0121b800022780b61400101300486e437085906f00200841400be37518a490727b4ac12e303fbabc9920322928c04012f04000091602a7e31b4d0000134519600009882490717b4ac12e503fbabc98e0319600009b831929d91002620a401004b4194000122404b0e31b539000009f09241c9ed2b04b8c0feeaf26280800009a82a7044009f0928c04012b04000090e0337929bbbccea943154e088013a10920cb112e503f0abc98602f52a6a32c0001361232c000131063253b22004d8424832c84b8c0fc2af26080bd4ab45414f5307741eda32a4d380880159343db3dc09c15e49ac4db3aa2c8c243a303ffe32230011241c5ed2b04b940feeaf277022401004a86500004b205518fcc449aa2c8c243a303ffe32210011241c9ed2b04b8c0feeaf275020000268928c04012613f49e4550a5459184874607ffc643e00251ab491c59190a64ff709cc0973928b43090e8c0ffff1f85002480200910ca00009540be06908b5b79d2c84b8c0f578c87400424838bda56097281fdd5e4e2049004012c458c7e5f24),
  (0x775a2d3e584e565351336a6e827c94948,0x1ad920dd4c02801345a41b89ede784b6d8c43721b8e8ead772c19d6d60dc082a6ea0ca506e0ec335b60da400005115da22c213b1480000a4d7db0dc4ceb66106ec20dc40f0fce25b308376106ed40f0fce275b6040dd20dc0d362f25b331334b21b27484e7ac00ac37617a657d84800d00147a400242761bac05c9a9003586ec3790c01585f60dc38b589bc2200d30dd8400c904005798a946839f5100d30dcc50052139837617a88b346b5e518d880d68c0298400c8f4006f89423820613f050840),
  (0xd32ecdd24588ec95fa23490b18717,0x9c00009cd2959ee0ed02462938e823fef623a81b845c4d03152e7409b370ec093916c02565325bac948aacebec740e0d055c34171a195c1ba98050026e0b8a706e59a2620002642a856b654c40004f100000a4a98028014914d6cba2620002688d070f586d863b922593a14c028013c751ba29a1b03b0ea75b007eb931893ad820dd4c028013c420dc526a074),
  (0xa8634b57542b51291b4046632929204a8,0x3400004e84000004cc15300a004cc1000013d065e2a6c2f8060002b3a549552a02eea9801400aca5a01e499e2f8060002b3a4b403b13b36a1b94371823f50b13339096806e274355300a004f11165529a00258aa9aa58aa9ba6d437286e304a29a120dcac8370c036d6ca0dc000029228370539bb89d013bfe3092e47cc8516775049153404e00004d12d8a77a),
  (0xb18e6ba86faf4baaeadb4f648fb07,0x341bea8371b3218a87fec476081ba41b8633094ad72ba18eb32a82b3218a87ed4454661295de5363173c39846971ca64a3ad86ba222ffeed268da86e50dc59ddeef8b99e59b601e88687087f8447438370000116138dec049a05455abcff6d95254c01400a496fdc2c25e9d017194ba5252d9b50dc45e8be86e315c51e2a48ea23a0586960dc18de50517c554c),
  (0x36295f9f4f49172a1c6454725f3495848,0xded28ad487bb27160bf6feb3b36fa0c00051840cd463d2274000013505f018000a109294c01400a50d293a57d06000298b552b4ebedfa0c0005111a9eaec4c4f4bdd000d8d1b6a8c68db740d06ea917a2f506e81626e4b66c50de86e2fbdbb4cd675b36081b885e42f906e40a226b32db6c106e20dc3b4f80a4b953a0228e2ab49a9a0000027c25300a004f84000026a0e8958992e0dd4c00a00567400011d0755254bbfd9),
  (0x29974ec7c2e17890170f87c2c1c6dcc9727a9,0x6b660aec821ddaabd2288d6db36d08b208776aaf48a26b65486e906e0c07c6c6d9a191d245b5020002920bac5b003ab6b87858963a6cc0b356fa6d29f679eec59b0273afadde1ee19dadad8e8837e1bd0dec1bdc0685dc0d720a5c1a09051c340bd8d02856cd000004c605f018000a382e2800043101e1baa000088603c37e552d30817c0600028a0800005141000085e03c3700000a4a980280149000044101e1b80000528685e8000027e0be0300014304c5000085a03e0dce0dd9526aa53600005674b06e00001421d44ed1d),
  (0x7b5abd676a173888a94b18111ab07,0x3590dd20dc29ccd1acdc600011c4195b0b3126b371800045105863fccb2d8600008cb29b6dc23a4a7590dda41b8c1286982fac03469b078e2b049adb60b0d8f8b65b6d982a5942a9bed3a141b82628680cad34ba34606d8711249ad9b32430d56bc65b36c62a572168c9d3aa1b8a0dc82a0d605d6dd0c90),
  (0x61454d663e3d4529639e61574f2d3d408,0xdb0f400001444eecd85bd99ced829a75ed059f30475b650dc0d6f782fdae5b6c7837f06f19bd397b8aaf98eb032486cd667549ac0e6ef081f7b72db0556642d4737308e9c373c2b8364546e30a0001068150dc7986800022e0f2a3700004420400020b02506e09251ad486e000047c1906e0d0974d6d3100013440f8f88e025b4c40004e4148f88e0275b015f33e49a6c1b2975d046b2c06cd72c98d91fe9),
  (0x90c11bc3c7a45262e12ab508d5b77,0x6b614a000026a0ca456ea2514a9f6ee959bf4c9cca0dc11e39e4d9366fd22559bf2c9d55b2373283706991ae90000149630fb43f40275b0c8f098a258c2f5fb04ca053ad84d30b4d6c0bad30b5b06a56985ba064882a340e9670bda6b6c36a5370bda),
  (0x9251555b584c4e6183535c123b32552e8,0x360001ee090dc106e188c84736fd26495ddb1db01bcd4c8feb78a69b8eb6078148fccfe6b78fc8b6039c24acbe8556d6ad758eb6106e906e37bb1cf25c86b60751c808691578c46b6c17a0959836a50289adb6a9b271e825660da940a2db729e0000524d926f028f35371df10e3adb047e6342ef5a20fb8b6d985a1c04e96d9c4a1be4744c0d31b9c37b8552c1a00002150218698dde29c1b800042604e35b071552914),
  (0x3c4833301b2123bebf36524033373f688,0xcdb60b704990619d1b10dc106e51a3e34d6c0f8f7db325b60a47bed993a091aa3401646a9a0122f9eb63e018000acea985001e9028dc000112150dcab05b518c9d80001e70243753028011c5841b94c00a00566064a8861b3437d092a2100cec020dd20dc5dab18efd3a286e62941b882a1ad817c09d19235b602a409d1926b6c25098ce981329d30000154556cd0eed5cff4a9),
  (0x988a3b23483179731c8a2c281b8eb8ab8,0x68043753028011b8108375300500288a8c4dbd43753028011a81041ba980280149a189b7ba0a1baa4a226d687689ea44e8020dd20dc42b1f89603e41412c0674310dd4c0a0045604106ef10a5f425b10dd4c0a0045204106f410a5f42740928a34da985001e280a37000022502a1b862514d3007c806dad80524036dd049151a36a614007f40a370000474150dc4ac122a68d80007ec090dd4c0a0046c108372980500278a8c033d6d4c2800fc8146fa00008c82506e00001344539bac9),
  (0x211a8683e158c86c431f9a48eb17dd3d98959,0x6b6daa6c9d0ac7e254adb729e0000524c2b92960d4ceb6c2c30b3a596db30b5da4ccdcd3ad80eeaaed35b6038884212a1be84951470675b6c6ca3929ea28cedb185eed7f62b69d1c3753028011140450525d4686868a50b50aa85d468d000002560a980a004ac100002430200004a6061751a68a6028012905f018000a22aa985001ef80a37000047e0543725a5608566a129382f8298328014953005002920001ee8090dd4c0a0047a0420dd4c01400a62a600a00518545f5d83533a30000f6c0486ea6050023b02c20dca600a0050860704ee54654c05002460a985001ec80b141b8287c7cbc29),
  (0xa2c22e4c433c553599343a272b6833ad8,0xd36a6140079700a37115437000012706231db28934cada985001e54028dc00004f84a0dc000049411503941b2d499c3657ba74db02b1738d3f21f7e76c07754725ab0788ec70f4257cc6c08e9b083748370ba9b71834a48ae5ae898023a6d4c2800f0e01a1b941b8000096220a4fe664d00eea6dc3dd28db25826ad4b8475b0190c146b608a10c14d000013e16c20df54837189b5adb6825a75c9133a600009b0d100004d8634c00013616c1a8ba20c769),
  (0x67cc64cb5c8acd2f2e342a35212f2f4c8,0xd0000009c83ca0000261036f554a1d7c03000159530a003da8051baaa1b92800012a8188a9abba985001ecc03a506e0b6a2c134217c03000159d530a003d880686e506ea80001288116d422277a995001ebc02049503a96742d83128e1c8c89202000049a045b501c98d16c18947c39193a18cd6c18947c39193a136106e906e14c56e806a2d8c13aa23ab72891270196cabb4fd67405892b392cd84d9576f86ce812ca5534db031c60bd6db41da04c89db46ea1b8c11fb90259),
  (0x7f963cd8949a42931da3e66edfab7,0x35bd409c6cb93e526b6f8180009a2059212d0ef5cb6c0b94e4e2f919108eb6c906e37a0c66eef935b01904e0048a408b650dcc40dfc11eb13b31d0138d766bda4d6c0c592128f777cb5b032d3938ba2ec623b6052945db44eb04c7404e35a7c9693400ee4849da11f2a564849da11f3a386e706ec82ac34000022b80ec28c682c518555c),
  (0x4e46549c53487ab43a3cc7ca40a8933f8,0x3411a30000511475597d8d18000292d7374f27495536d1b94371822acea98028014c54c01400a49b6437041b8a344fd12746d90dc106e28c3752096c637c6ed43f778374e8a886e041b92a9805002742f301475497c0600029221b8106e000014c54c02801361a180a3ba048370bc42fc96c46ed8824ee02ce811bad43130e1c8c8fe02a6050022702506e000026887fd1aa4c6a58987c3919395a86261c39191f4054c0280139144a60275b25514d146230535b000013c5f03000133047c0c0004ec118e0aa064b60000268800009883a000009c8228d06a38ceca1b82c996c17a9),
  (0x37151825516878504d79cb4d090110a0e0799,0x685300a004f204000116601c8519b1930000511543974556d193000052400002920000014a153005002942000014b069bd065530050028c322ebc56802b2d56936dcda349d035cae909c6f8dd177ede0480608e8aa985001e0e00a3725530280112c05437530050028502000026902f16eaa4be03000149530a003c140146e000014c54c0a004490150dd4c01400a0c08000099c0d05bae8a61400781802ab28370418fd6c21bb00000a4a41ba9805002630228980e4e80b05675a2db91f093b23753028011f8150dc60b981a13b1930000531d4298028014e1e5d5ea),
  (0x351b0464a258f05221269586e451c20953009,0x346d1b845e8bd41b8aea6625fd2d90dc21790be41b94e34f274ef9d65047c51a094000122112efe1a682500004b1588ee31292234a925486c99976b6cc1b4e825aa1a34368dca1b8c18e75049a1b21b820dc51a81bd859681d28635cff69d8cc1ea97ec151b3ce8f80a151dbba06800078e802530a003c740127d4c10641a31bbe0a3225650c3a4401e1bb702a96e4d6424f90d18dc0001174054c0a0045d011912b2861d1e00b837000045a8053726b2127c8),
  (0xffa7ec54deb8a363288c815651823b668,0x1a00002589088c895e14312e1845436112bc78625c3088c895e143122816da95340000491000004a854c050025420000486064553d4a442232257850c49861150d844af1e18930c2232257850c48206729926e8255301400910f8b26146842232257850c4b1845436112bc786258c2232257850c4b419c0669a422a1b0895e3c312454c0500248b68dca1b8c10d93825088c895e1431290000252d90dc106e28bebdcce675b1088c895e14312706161146b9427143a6800004e85b1088c895e14312306425778968e7830002b8ea43712a41b8c7e5ea3674da371437242db3fc9769da37141b8307f8e52cfcedb46ee7830002b250dc78c09a47eb5f380eb81348f745e7468dc22f45f4371ca095c2a64),
  (0x534036445872a056505954417b283a588,0xdbe1bf0dc79d0989970f3a1b61b83101db465b0db029c7a894e98dc0000828262d4685300a004e869663d8c9269500001361368dca1b8c0c7b19254c01400a4a98050026426c86e0837145f3bf57b3a1b21b820dc5182ec17196d1be8a0dc141f169f14edf0df86e49085a91ee8c4746437020dc7182e98899346074d8e9fdc1fe5b21b821790bc41b933b305fafaa4847461b8202834e1b86e0ebbd90d250229c2aa778e5e97fc8),
  (0x9b5a518949344c32342b4c32233e4f7f8,0x34086ea600a005116106e53005002820bc93f4d46ec0000292506e0a5d5613a0a90dc9420dc7110b5aa4b9e180014921b80000531083728442d6e810dda41b84800f84b6c0ec0766be6743620dd20dc0235ec4b60d901204e19d050dd500d4bad81da088e93a0d8837483701194125b06c808ff06ce83974a28d1b46e50dc59945346d1bb528370c3858894e980000ace8c6e000014442faf93e19),
  (0x344148a8a0e6687b89787564603e91fe8,0x1adb02d4a8ac65b6db09eb8288e0e9d150a060aacb3d3648d000004a604a6028012981000012040744701b3da4d18dd4c01400a50d28000413015156b8450e38f294d8000159d000025d0230dd4c00a0055100000a182a88d18d3224d446500004b60408d6397cbdbbfcc6980a004960450df41ac72f39883718f3c1800159d106e483711f87ce22ef1994763041b8837117385fdbd95e5b85ec7653c0000a22a861b894709c33c3a52a60000524d8667f21b5db1f3a0d90dc20dc51d708e179fe5b09241531a7eb88e839e18001445546e4aa1b94560e13867954b9ea606a005254c01400a490dd4c01400a62106e53005002860a8ce8230311b9),
  (0x46325e2255536a5b802e646d24374d3a8,0x34000009e206185c3a9a3a035d9df276dcc40004e5b0a7148ee399d005bd2d35b610dd841bb19035da25b610dd841bb741035da27439e300027434a20dd20dc1314d54dba6300026c211905675498c980002926dd3180013210a482b3ba6c2449cbc96db60000268b6f4789577316cedb6e78c0009cb6c71bfe296f2a743014d1d3436a0a3fb1749600000a22d04523578670c0cab826a85a9),
  (0x32302322497177689f5e605050594c2a8,0xd02aeb6c71827332c99d392665a501d04e80acdf354c00a0056765b07b09c86ea6014009c820dc7191d9560ce873c60004cc131686e10a506e1054d0aba630002620928757aa2392a4b9e180014974c60004f8400002988a57aa2393a1d3180013a1545bbfecd59619cf18001361057f62d7e34e873c3000288aa2bfe3d6ea060005241d6e44d64e81cf180013441ca02ede4b000009c81ae159e80a7412814fef4),
  (0x7b57c7524729352c2e47481b494f28418,0x1a0000129404e1ba98050026d02d0a734152980280144545b1653464c000149464a630a005263260000a183193000052418dcf5d2a1193000050412aca2a92000000a2832a566e80951c58eb66aa55b639093b164b66ff33b6592d09bace9b46e506e063d3f92d90dd20dc0f9df8559d012455a8c98000288aa53dad8522e00014966b384913a0196362d5a0000005086d4a3d),
  (0x9f567d4728dfae7ee5f499ad664b7,0xd0e98c0009b0b0d0d97586e78c00099081dc97b49d0dba630002788b04f75b0c00004d13479b91e293b0c0e52a7e45d9d003a3329a6cc376a20b58a4b406d9d53559db0d92c096fb5ad3a1940777e7d0b2a10e82ae254a78a76d437d0b5b2d31caf3b03d7228676ac8c41115433bbb61c508e9b36906e3ad94d42696d94376c5335d7dc2f9),
  (0x997a4d46391e49283f326922222958938,0xd0000092500b9e300026b02b0bc373837041566c64c00014a1a5186e000027f03628da5404a0000146154c158c980002842ab502b740000298c9215b24711e4c29170000a480923c774012c6c5ab4000000a636a51eede854b638c13b46ea1b800002842c124e453d9d0159be6b65b07b091d91d9560ce855d3180013e125076305525cf0c000a4ba630002742000014c435518d),
  (0x15b5a98b61a1886637151d078561b0d8803d9,0xd08a0569851a000012860173c60004c411171bf8a000101900786ef82a97019a6800004a0805cf180013e1000013e1c6e000027a0a98050027a08000405c01706e000026e8093d31c0946460000ace8c375300280154400004db01541ff2d3f332c6ced681a653b19180002b8ab293b5a05e34ae509b9e12a79d8da1373c063f2d3b5a12ed4e8c6fcaa6014009f09c1b961e0f1268d409cabc326596800000a220256f243b853b0ed6cc7b123ce801dfd4ab7fa5ad8a5b5565aa69f3b168612765f8f11),
  (0xb38a86786c7b91707774464159784a178,0x69b31bb86ea58c49381d192c5454367e522dccff41b44d36c086e43707973af4f184d8bc61b6c10b6c31be3712f15ddbea22a83347cc4ec61d6db1bb86e52e3ca473c3d8bb86688d6db3098ec17c96de51cc06f3c4d1b041b9514c6688dadfd4cec654085b0106e20dcf93fd3f426db76fde5e501c0e1d6db3170dce3546badd636a5e0c2dbd60898b3c73e0896bf72f7e3e143b605b05ec41f48c15f03f058891c3ba0dd13d0be86e700690bf17a2f6179c03486f8dd1bbd402b0dd3701a437c6e8dd7c050001cf3002c37b81a00007ae8021f014706817b0),
  (0x839775d52d323767475a96b0df477,0x34286ed06fe283a51ad8437041b800012a158ccaf4d6c21bb54837000024c21e0fda4b5b386e00000a221f505c1b2a670895029d005d4f5079b2d80837106e3dec95100e3ad11d0a1bb41b83051ad820dc3321d34d98dce1beb20f07e325ad98dc706e000014443fe15f1654ece946653a00b74f4f9f32d6ce1b85d6e060753b00cf16cf9c177ceb610dc4a20dd613a8),
  (0x43444a4d1317124ed6347d728c8a8c548,0x5224d5bc17dc1aa51d0133fa284cad9cc4d0090b8af86b8c1128b0a8e6faa123a8a86ae3a13034073068261a0c37314216216c1b8c6850dd4b1892703a325e0a963124e07464841d06e000049e044e29aa804abafe2b5496c25352c6249f03a3298aa5c88489d6d886e041b8000129064224ac04b6d8dc52c6249c0e8c9383c374cbec28f6675b31b8a58c49381d19250786e99768f492d6cc6e2963124e074648c1706e2ff77fdd9d886e041b9e276be63ca9),
  (0x81413e1f573f543a3f2e3bac933a49458,0x36e11180005674e1b9c1b8c659bcad4f380d6cc5432a2d211d8041b8c94fbc26742e6a3a69b621b95106e5988c9392cdb36079f60e5eb3acd98dce1b94b1c6e4565b309b3c34c9a74e80003e4102c6d50d046c609f92379416133acf0526cd00004e8672c00013a100007982095340b8a460b94d85a2963124e00e8caa25692711fc6525a118f0c88b03df10c7606678644581e57a63a0072a1b6b0eee022),
  (0x6a692f36334a35353a1a29827cc835908,0x69b086e000009d0c83725500235a14375400004d8741b8d12a009d811f505d7b38109337a42e74e980847748892db50dda0dc492ecfd674d820dc2a2ae9a6c01c7748b92cdb00ec92ed0367423028d018a3cc0a68000004c4152c6249c07464c41d171b5088c0002b3a10dca8837a55ab6a1b13b06372963124e00e8cab0f0dd4b18927007465654e4a8571b306ed3253ef219da963124e03a32642186edb06e2ed458a969),
  (0xb86b326eb95c6c583137665d3b351c498,0xd03c6e52c6249c03a328a0f0dd4b1892700e8ca62a704aa58c49381d192b05a906e29e0dbb0323a8f26c4e814b1892703a324e088376a4d95a000024a0e370000051152c6249c03a32943c3740cdf2d918200000a49c1b8d0d2649d21130000a22a9c373837110adadb850c000292042d182289d6d80967a5c96d80d3175fac19d02963124e0746488441b8982b400004b1c6e70dd5819bd9b244706e3434932653c371a088e93a046651a6c21b9ca20dc69994),
  (0x268a0704424128e0b22b13c7c4627ae163509,0x28e4bbd8f140654d4d23a23a9ec241a01cab5fce3521a00ecb381021a0111a02775f6c27de08a89a010eebed84fbc115141b8d106eaad366d46245b1ca138edb70dc2963124e00e8cacf0dca4f23e9e2362e6cf323b6c0bc8fa788d8b9b39c8eee0b8dc86f43761bcc0d7c0007ea0204b835f0001f98086c1570d00003f1012856c29531a00007de020000486054b1892703a32430200002590299a4226000144552963124e07464820486e65106f22ad68454b1892730e8ca4a963124e01d1949000012f071b94b1892700e8ca383c3752c6249c03a32842a3c85),
  (0x1e0dcca8a44a2cd565c563d723b1d8d0663e9,0x3470dc176560859341837ec2f1be96db070df86e4e968a0e9a0f4475ae60008683a2f0dc41be837b06fb7b5a0d1b060008582260643dd819b4029cded6868d830004241130321eec0cd601d1ba8448d00001070556508a547f51ce1939ac2ca30321e7f160ae21ae600082820000272d706000990b5ca58c49386e8c9909ae0c0013e11ae52960e0a5ae6b0b28c0c87ff1609d08735859460643ff8b04f1735859460a58cc243d27fffd93c459460643fc582060a5a0e6090cd26b9ac2c650321ffc5826c21cd616328190ffe2c1345cd61632829633090f49ffff64d116328190ff16080828beb6f309a6f2870800009ca963124e03a32720000132139319400bbd1ce800ec1cc120aa4d004c339bd3c6e534aa164ec5473a090730481293400e5e837dd0c72),
  (0x61495932914058422a274f6f2f4637658,0xdca980001490dab2ece081dceb386ecdbe13737ad4b330dcdac1b8a1bd733a573a1abc36420d96db1ba963124e0e8c8909c37d52a5fdfb61a76183d571964066e75b6c6e1c371ae130f8574b6c011d0dead1e7f9d106e099543404ba6fb468c6e14bc371ab963224d18dc000004d85c1beaaae66ad65a29dac5d3ba76db025509b0e1feb9d030dfb0bc69a5b6c1c37e1b93a5a283a66d211),
  (0x1a20d302f152d2727820120963a219013e6b9,0x683717d78bfeceb5f8001f880e3721bd0dc50561beeea0d14b18927074645a05a14c7bb8003ef0157750d007a3052491a03460a4926ca78000144550c552c6249c03a329a0b4554c277df194a7800014900000a480000141054b1892700e8ca082a58c4938074652c10000052c1a2309df7c675caa58c4938074653844e0d39e914b454a95716795e6e76cc6c97210c2e5644745413f2e42185af008e8ea56e18629c63a0eeb69368999acc62f286272eca4a4c7653c0000a63a852c6249c03a328c29bf567c2696e54c0000a220d0fd5c34d969f9),
  (0x2b8cc5e2f402891a2e18240ac54b312484369,0x254a00005674068fccdb8ce016dbc806069d0163f2d5db380449a83a667634ccc87c17ef0c4d00402f47e4786664f8700078900c5f0e000f1201820004241373ea8d0a58c49381d192e1e5260c00c490059f146804f8fc9049a01f1e3da7653a600002b3a228001010556a535dadd53bd31400087081b19c23a2bdcc500021421b19a21ce11cd1f1e000fec066f8f0007f60327c78003fb0183e3c001fd80be2c001fd80c500020c2262c00c3d006503cb7a33a22800102103d09ee8d1140008621a13dd3421b828613492),
  (0x7119e5f098e9b57835368bc76325e2cd8c809,0x3400020180b5cc00100c05afc000f6601c6e437a1b800040380586fb0d2520800100405c5242ac295b1a00004b12280010f818470000928308a963124f87464941423800048e0611c0002490237a953400009224100021d02000048c152c6249c0e8c9182000024502000048e04d154f5292280010d818470000908308a963124f8746484142380004860611c000245029b5324dd1caa58c49381d192e10429a614688470000950c22a58c493e1d192a142380004bc137019a685415a1b2704a92a58c493807465241a4a6e9233a0361ac3cacb1a0ad76959d6b4e5c6559156ef3a34c4c87c17ef0c5d0048a00041604423800049411f8351a34c4c87c17ef0c5b0048200041204000012305b8a0d34698990f82fde18b20091400081c0884700009082684aee92952800015c775c6e194e0dc71f97a899),
  (0x8f57636f77ab865778847264633f7f918,0x6b66000012c686f4370cb4e66265e0218dc4d6d8572ca4cead4a189e45b6cc15a2d344035b7a253cec75b020dc41b8a42276d65ee421446b629641bc83713255ea59c5b331c4d844c000298ea000013612837191e7c4bf2f1655245b850c000288b412ab85410df7f94d0258ec557594ae92a060d0f4d1d19437a1b99b6f1f35d9ac76859fa2db1b760dec1b863cef45afcedac9ce8f1d6d8b06f60dcb37e9cad0af69d9134db63267eb7f9ec7fcd92258b6d8dd187eb7f9ec7fcd92258e89630031ec01b80d6bb0003db805b8171790be85ec2f381a282b5f8001ed4038dc86f437120561bb760),
  (0x37484c1b2e296c6ec9d3903c64386b718,0x6b6c05dbb19724d6db36c6ed8eb87b32db6db6da5eff7b86ca9d0eba81a0390b0909068242c24243453844009582b15c1b921612123611600013a1a518a155bf749d64d84580004d8400004d840000262094e088013104bcd40756296d4e088013e18446000159d000004941a1bd0dcab8e3330ea6039db0620dc41b94e022005662acc7a5cc19011d02cc7a2414d411d80906f20dc465fa0cfd35b31d332c2411d53a4d6db6ce86f437371ddceaa90fe5b6db3106e20dcd4a219fbd3d5711),
  (0x8e9233f96a6733969d87cb3cffca7,0xdb1b3247ec4f1a2773a39436851a6c50de86e2cebcfa68120ddab7855492d8da1bd0dc99abe0193390e212819d361437a1ba617037c4b009c7cd0aa8ce85384400970f292ca8d003baec69a035b11bae2544453808801596d837b06e24a8fcd33b0020dc41b946ed6aa07e9d66c0000491286f4371c31d5b66659b29c22004a4106e20dc519a404e5ea75b020dc41b8b47d268),
  (0x7e7994efa08d5c856549974f857296628,0x68f4000f1c047990936067a8025bc941a3d0003c5011e6424d819e600d7250d1e2b4280007860236b17430cf1004a7657e8d000004b41000024b02a7088012d040003c1011b58ba1867780277324649a14e04400a3080001248165706ee0dcaccd2bd6529b00002b3a15a04001238115e772b252e9d53808801593e3dcf955cf994d8000159d14080024a09ec8371f58fce6cc50de86e19b53a5468adc4741a941b8e5064bb4a5a000025c200000a2220dc41b903394f62430e69320dc30fc6d378fb88e90898000531d4906f20dc37959f3419cb7b0a1800051102166fe7b35ae411e1130000a4b1f489c000524512fc626859fcc75b05837b06e258684b9c5822),
  (0x777be71dfea2efa35aec6e352f577,0x6d0dc09e2e68d90d21b945041b906f9c036dd2369486e00002460920dc7a1c40876b93406a000603c008ccdfdeb0cb1845444000c06801d2c54e36180d78c76d800009509c1b8418165231c6fb51d005b223b5c2b06316db0000139024c18165231cb2e51d619b6b32c76b20fec226b6cd81d57442c657bb0c5b6cdb1bbe124c91b4f95c51d0837056eb11f5d7235998c0019fa008ccb18e655d1889adb602a574406340a64c5b6db6d896c81f1911e0bda8e88372415c1bd0dec1b9c0),
  (0x55c34c94a0634d5948304068651953658,0x6ca7800014455a51628aba53c0000a480000524000028c229c0880146100000524128be9294e04400a1085a957aa94e04400a628dc00011b04dd0dcdca9926ea7011002b210dd4e2200464136c41b872c51ee4ecdb6db00060ac008cd8830c9d94f000028c2ca058656db0d000609c00aaa34c0776cc3735837160bbb276c3d160ba2276d4376045de16b675b237600008b09ba1b869bfd6b646ec0001121374373a26ff5ba0afaaa7011002b2d38373a5f1b0dd4e2200464106e29d81ccc9),
  (0xaa414ee041897a456d38a44b9b8217128,0xc000042413636b17430c2a8016b9829c6768f869d474637d4895f27b8c584c3c0e8f14b9247738ea8703090f8b8fff8c278011c3818487c547ffc613c009a6fbbaeda46b280ac9beeebb693400004c8429c1100264235c3e74f727445aa85380880154429a3339657ac0598e181fb31a4f7ba64467221b86906e5c3af256e132cca3a06d1da7abd9c9a00002089b1b58ba18610400b5c83e06b7560e4c5b6cf3aab1d0f428a147486e920dec5ba1878e028dcf0400f1c0586fb0694e220044e0470a1b58ba1860ec00a61a00f63406c),
  (0x2426e2e37818d0ac87593e0bc751529cba769,0x21902361bb6ccce4fa740000217025436b17430c39801254cbf4c4b596d8920dac59d0c42a04920dac581d0c53100030e2005241b58b03a18a4b4697b6702e9d00deda72644a5b70e46121f151fff186d002c32ae5150e66121f071ffff211026a956ea4ece2e7403db4e4c794b670dc6e0dd55ba93b36b9d9150200082c0a041b58b3a1882c0e7d51a000049c165448002090244836b16743104812b6fe3a680001250400004c851200081c094e0880132144836b1674310381343647494a00009183a1529a3f50f1334e088013448dc286e38adb741f1296b6dd0212a740000950a240010f048906d62ce8621e0b61d84126a500004984352b61ab276ca5000048846800002889aed2b182e9),
  (0x4e4c62b1b2caa86a97178e214e18da7858479,0x3495454080020c808f0b020dac59d0c419012b634000096308e000123051200082e028454ed1002460a11c00024d03120dac59d0c417011bd4a9a000049100002420a0400105404a7088012104000049606041b58b3a1882a0268aa7a94c2380004b8512000826028454ed10025c284700009240c4836b16743104c0536a649bb4a14e1100254238534c28d847000093088454ed10024c2847000091409b80cd35500ad0d9382529c23e000149129c22a77a20052428f0d93827406c358f519600ed7695a1494ea8713090f838fff8c408014480020280908e00012b06241b58b3a1880a02578651aa1c4c243e0e3ffe30fe00502000806022041b58b3a18806026e28f4d50e26121f071fff187d002890004010132a11c00024e0c4836b16743100404d095e025241b58b3a1887c0b5500061ec00eaa18fcbd4ace36d999cff4c3604d94edb3339a29),
  (0x712c036213020c4838168e85c342029dbd3a9,0x1b6df0634a642766c11440001144106e20ddc10038ec01d518d004f6cfc18d29909d9b04640001191c10038e401364b4fdad4e847750d0151dd46800001e60f0df86f4aa4eea6800001e20eae0ddc1b800009b0a819dad1d264089db3038ff90ea99d0c1bcc04896d9818e338815b3acd82a374fa6b366242f34c96d999b6c8fd0b30ce90bd241b58b7430f4a01c5e8bd281585e5a9a5240d21bba0a920dec5ba187a300f0dd1bbc1003d180586e9d4c1083d483486e000106c05241bd8b7430f4201e1ba374906d62ce8620d80bc1003d080586fa1de4769ff110),
  (0x4a43634c5561585e4f20af56b09d994b8,0x1a0021b449d566c8f51551de566606efaf71d035906f20dd2768940919889a005d6b6b6ae22ad8c5b3603b65c4c942fa09451d01c1bb8370b3b95a60464626b66c1d1c6c805e99196516db6c0bafdc755066e8ddce3a31a53212cd81eb027834c5054c34f831a53213b36088823e0a635c53213f76088821dc6800011e114e2200478499a3e0c694c84ecd823423e0a635c53213f7608d092e95ac694c84b360784080007840f0df86eaa95335dc694c84b3607f820001fe0b837706faac588e4d38088015934d8b06c9),
  (0xd8b11229191e137421c30124561c110b8499,0x1a02535342a14e10bebe6c6c5800524f9a98d747a00524a6842fba037d8c412c03ac51faa36740b1441b883770400e710056c6a5d340e500001390641bc83770400e6f005bf78c497b591940a6424f66c1597b5928c0a6424f66c15935e0a000ac800009b83a72860073680221e709833a4a0d4ed7d43d3bd8c0a64259b03c901000005084e1bf0dd588b052927fb73b8c0a64259b03c70131c1bb1382349ae7608edb00000288854eeb48153804d5397b65fd3ad9b1a97ad374bb65b36d00000288b5fca72bbd3b301bae350f6039611),
  (0xb56db78b3669e8f22f3f9222c221212d92349,0x1ed64a30299093d9b05710d78a000990800009cb5e280026e0b54f70e400990b5f400104405af1400130811cb8569ed64a3029909f66c13c47b5928c0a6427d9b04d417b5925460e29909feec13c5ed64a3029909f66c13f0651814c84d9b040f014abb29a7b591940a6427d9b04d11ed6465029909f66c13305ed64552838a6427fbb04d17b591940a6427d9b04f418ca05321366c1034051d14835390000131054e0880139000081602000027609e5535375ed6465029909f66c13e17b5928c0a6427d9b04f8472894b429a3dac8ce053213ecd8274202b40bfd7b5919c0a6427d9b04d8434d723472766b953cd94ce81afa00080202d78a00098826b54b74d00a0dd41b88179a92c6f6b251814c84fb3609c9ed64a3029909f66c13a194605321366c10e8149beb32cb674006d654d003871daa7011002b3a1aed4613ac1ed64a3029909f66c134651814c84d9b042a04e5149cb1d9d80ab889df069),
  (0x482319085d8fef4e9f1722e06a81b0dc66659,0xd6be800218808837c41786f437b06e4d43a0d0d8500042f0140c849b03266005786a1d0d0d8500042d018c0a64259b03cb805032126c0c98801c350e8d0a70440098a02914505b06f60dc0d43a6bdac8ca053212f66c14105ed64a30299097b360a0831814c84b36079300b5e14001410551140003c980786fc3700001370545a62da4bdac8ca053212f66c14e17b5928c0a6425ecd829c31814c84b36079100b5e140014e100000a48000053840003c88054e04400a4f0df86e000026a0d05a62da4ebdac8ca053212f66c14a17b5928c0a6425ecd829431814c84b36078f00b5e140014a1a50000f1e01706ee0dc00004cc131ac57332d540d641bc8371a96271c26464fa054e99c0ba53ac824365e1cecf5437a1bb943003aa4013450bcd6a6739f6b234814c84bd9b05111b40a000a23af6b251814c849ecd82b276a090c591c73ed64690299097b360a486d028002927a2e52019ff3a009c8d29f39968012b5a88a96927b5af4b9e373a1565914000209808c2948b14),
  (0x5f95a1542f35473537374b4147536d6c8,0x348cf00004c84a82abc8d5c946780002788000029229c08801492ca9b5b3674086e53822004c41241bb820076b8026dff2b96519e00009c8254f43548d3a01f1fe3f0935a81319b85b654447a62abb57252ba732c66129fdf73a663e702672b4b18b0324a3765ce86b437141b81ac9324d6cc0bd6db0497a96db182be5b4742d5b9d6cc41b920dc07ff300c9adb60837106e19e637dd09e7a22db66106e20dc51d31bee84f3d11),
  (0x202f2332389523272f2d3d56283834aa8,0xd00df674d0026ecdad2546ecdad275b14370df634d6db00f7864d12db60a4c6552c86121a971f6ffc94b9533decceb019c328d6607c51e9a0a821b39e4b0095a015993a1a86e186c3df32cca1bd0dc3b3a085eaeae74054ab24834049267b119a43408933d88cd23632c00013616514e08801370786e714ef59509dde4),
  (0x589865474c6b394b4a1b1f69304836cb8,0x1a0000024c27b6e0afa8b49ac0000910aa2372837000022208d631f7e79e5b6000001491c62125f212c111d36c0d709fa8ae6045b606a82369a10971663ac46e506e00008909368dcc3d23462b5af267bfc9adb02eae140ea99388b6c6146525af8ce9531d603a61ae450263400009382106e6511641b954a9a33504b0c975800001444d5b92d693a86e19554c14cd2780004b8653c00025c33400025c309e00012e160d70088eb2),
  (0xe1e4e4fbdd6a2ea92a83e8ef335e7,0xd1b68dca1b8000119818088ef612cc41b9a41bb820070e40097d84304ce80e0546d2820dc62c8371dfd74d366a4d00004d849201f024b6000005113668000264325550eeb3b6237286e3c5fcfeed553a04b806eed96c68dca1b8f17f4318ef4eb346e50dc798761849acda37141b82a036c565b318953386537b4e9b46e28370c2f8924d6ccc8d5015a132cccd437a1b837b25774e24fc4769446ea1b80001150603228),
  (0xcfa26676d12456bd3d2c49b712557,0x341096000122109344493ee9f268212c000258896a2f509e4f117a029233031160cde98c2780004a44ac62e2c0a0a2d31d018506576bf23404779a8243977113580700a5cc4ce3e18b6ccc379a53efcc077e371d6370000f2b004e0de9057834000109c04105583718688ab0a06342480004b8485a25344a2480004a84b182354c4d00000930aa53b6a3c12a4a8e9cb348300078e80201c465109),
  (0x1d8ae156b5c180ae3a3013ca2f9198f4768d9,0x1a36c4abeb06ff6798158ef774e98a21b800020d03628caa590c24352e3b7fe41a0441b8d4b138e99190681823051a000048418470000908221b800020b0200004a411954b218486a5c76ffc82c0c8371a96271d32320b02af4574934844c000298ea32a9643090d4b8edff9048105b9417ecb4428600014448696384da4a61430000a49b077b86b83ce8a8167d3dbe9a549600004b1052baf00000a73acdb6373785ffe07b9cb36d8dca595af2f579823a21b80002160928caa590c24352e3b7fe42c1906e352c4e3a64642c155ebe8d1823cd281cc9ac019783b0f4b52c6052b83b0f4b53b08e0001261650837000040c1483729f568),
  (0x5ca698cb7351c4dc753a33ec66a4d0d8d09c9,0x31b46e53910020880800009883437000012281a0844b293ac94d1b94e440081e02a1b8000090c0b85aaba6b53822004f1321b800020680841b94e110024102a2f021725800009a27a8dca7220040b012837000012f0443c05166766db50de86e0de6eb852c7f911d66437000040701083714c75a1126b6d1b941b8000094822d9baa465990dc000100c05841b930f8fbb619dd694437020dca708801250604d94d0000134400004d86116000136110dc483729c220048c130acb51a4d6570c86121a951fb7fe4e6149acae190c24352a3f6ffc9c9437a4c6572c86121a951f6ffc90821588ce275b10dc483753844009709d96f4d0a1bce432b9643090d4a8fb7fe4a84201bce4b61848fac45f59d621b8906e53844009109af774d36a1bce232b9643090d4a8fb7fe4b10801b492),
  (0x433c80e5a8ab7da074704f7ebd749de38,0x35b3a1b98b746de196d80d734001ce14ead05c6e0001f2e00b86f540aa7b4ed06800021580e370000f950054e440085602706e00010a6017573dab3a434a7088012e81000085100f42ac1b89c9954000e223611600013616553822004ce0470a0dcbed92fe4062695109b000099090cce4fa020e21428a930898000524426c00027894c6727d010710a147421360001344d5f84509433f3b38b1800009c88e40d60b986f9f6ba475ca06e3f443a71f84a26aa0000274225053a21610265d6d8dc549000013610000053114e04400a6238176686c12003a091d00001321319d28c2932e33f0c522db668dc00001350686e384213b3905113af78d8eb1a3729c880104c0400004cc1a1b8000091c0b8516e26a1287d08522),
  (0x316e42543e2c32299e56a32827c6293a8,0x1a0db32e8c11ad830df75000024a0d83716d478276c386ed525473b59d99d0dc506e6ed6745a69db14370c951ce36740c6232c84b6c5af617ddd9d0e1b8d0146b6e1b0c2435ea3ffe304500168dca1b895a3b69a606000c10c004bc24e096dc3618486bd47ffc6082002d1b8e86e4ccfc7e49d6d82e13a8d0351c2269a6dc3618486bd47ffc6076002d1b9800009a34370c3b386096d2b4498d2758906e2c4c1624),
  (0x6d372f74814c28236c907395721b7b368,0x1b31b80007ed802706e52a4f2cd9d030dd60dc2029a0e1b89d85eb453808801599802009a34b4933f276da37143772860073cc009c5ff9052b3a0a70440099089413a9a00bafc575ab7219d276da37000004e686e384a9e5d5675b00004484437020ddc10039d2004685bed34db31b80007e3803c3728bf752896c0001144437120ddc10039ca00753feeb58676d8dc0003f0c0170dd42b4b82f19d0b0ca1a00001048131400182c800d8aa30ca341b626c425b24),
  (0x85430caa62830c445e3d3c04c4b8413c526e9,0x1a3550e26121b071fff184a800b2caa1c4c24360e3b7fe425011555e0989ffe4b3151150e26121b071fff1849800bd2caa1c4c24360e3b7fe4230116e806772a6e9028c376e41b8dcc24746638dcf5c75b06b2a8713090d838edff9045b45c5f4589f36a2d9836851889e483b8971d50d86121af71fff18458009c3618486bd47ffc61160025c1af0a0ab86800022d0253888011681171a0ca000105404c5000610a00362a8e68000009908000413010000131054e088013210006106002000027209b45695a69b53b3a600002b33f3fe8e26600802733020081a0330040136153a61180273320060fa00330040133052f369374000020580928452c8a680179fa96a0dda5a86271c26464e85dc87689),
  (0x2f1dd6b384a6f4925b1c8f07c6b1f95c74419,0x36c00011910dc106e5097acdd840004120480100401805b00a9121a000040e06452caa1c4c24360e3b7fe40e04aac02a448d000020502000049c14906552e26121b071f6ffc938259543898486c1c76ffc8140ac2703be6a4d6c000021e80aa000c2b400495461381df352d9241954b898486c1c736ffca62a1c4c24360e3ffe30ab0014906552e26121b071cdbff29259543898486c1c76ffc876022d65be08cefbce8370dc6e45160e93cb60c3758371170aa6ba0688eb6054400ca26cb6305e955c11f8a74350dca86231b12db18dc0000149e1ba21f3a4e633ad9b02d400ca3ccb6db21b820dc818f41d6cceb0628b1f4c0591ac1b0f1807e675e4),
  (0x9e22222941592d666e6f361a2e1f54638,0x1b5388801118168dc00001321a1b8e17f62d6654e80cfc935aee43584a6ca93fd1674000040301394a79a000020080b5000009d09ea22a1bb466aedb0000454121b820dc79a3dfbadb21b8106ee0801d4b002997356b6c86e241bb82007524008d155ddb6c0995890b2740db94d0286ed4372b4727156ed886e3106e1a7d361f8ceb600008a221b820dc892f59a),
  (0x373e84355b9e6861ae8b605f5d4c26298,0xd030dd60dc2029a295c3713b437c96829c04400ae2d400187880087fbbddace8069ed40d80a76da3714371c33610a0cf1cec6460000ac80002390221b8106e50cec847aad3800011b810906e1a1107aedf73a0a70220050844a149557fb2f5b6aa3700000298d0ddca1801d6b0027095ee57e4a76d886e041bb820075a4009465f4d47e57ce6d90dc08371465ef12178fceb6d886e0837146d7a6735d2db621b8c41b942b5e99cd74e829c110027c2e504ea68d41789d54446b550fd),
  (0x394f5f847233776e37535f249d30702e8,0x141b82559c85c69e115850c43180459b05baad0dce50c00ecb8011349762e8090dda106ee0801d95002b33d74e2632300005674106ed520dccf45b49d022de7e1c0b32800045701494ea200457010d366f632300005674c6e38370f27e2c59c0354a3da463d3a000010a601e5242964534186ed400004ce06c1b86456817a4626ed9a37286eb70c4a384c8c99080000526830e67740a1b809c36a0dda5a86271c26464fc1341dfe25f65e5b13ee9),
  (0x3f88c56345414894674735d57225a2a50ad39,0x6811654b86c309106a8ffff90e115850d60745851acc177724d35b54121b0a04b664a6f2c5644b86c309106a8fffff9492453216b6759e370386e3586890832d9b66d314379058dfe74e81486f8dd1bf702b0de56506e60b0800081b009002008750095abaab121a00008e203080008190094e2200471014008021cc02d3646a4552343c5000087100b4280031210011c154784fb16a77268000009e8200010de0100001358153822004f41000623e0020000262808c09704f26f8454e02200568586fb4a000026180d8370623be3db34ac63b19180002a6094e022005644a4a412d301b202e351d08a46460000ae22aa6b46aae60e4bfb8ea9c44008ca0268dca1bb943003b3a00755853205666a90044591),
  (0x464145661d212e90904b372e6b33443c8,0xcd81b87b5b610c504754370187673f9349ad982dd5c612318f2db78dd8e1bb79a11e650e21447402b2a1a00e2ca8d065257725d355026f2c4891b0c88357eede264321b0a24a900001499530000292000002789395ce23274000009a24c45bd8196c152db844dae9d330f0097093429c08801444aac1b8bb2a5299615604ab236a9d14373035575703d2db60ce6a7a1a0f9),
  (0x59424a324e3e1b71b459464e40489c468,0x3600004a8441b9a1a0eff13b6c383707bb6ba0ceb6106e15483744fab5b60176ab40c4eb6f86ec383722b29e25b66d8747e38158ce834b28d68dd8000233027cb43728af52ca6b46e4ac000118813000013a1506e00001330543859097ac00002988aae3ebe4fa676db6d97268cc482e9d800000a4b9a331200a75b18db76203e1ecb6db6db1dbfd18fcba758dd86c68dca322095fef0eef801e1ba4abddd35ba1bb663882f3a32),
  (0xab30d54aa8ba70e8d1260e8684f5aac114ad9,0x36000049a0486ea7022005254e2200461010000053153811002920883770400e06c0054e04400a682b4c85d6c000092c090dd4e220045f012a106ee0801c0c800971cd5b53844009240d0dc00002921ca1801c0b8008a8aaeeb6e86ea800022d80894a0ddca1801c0a800b8a9955b620dd4e04400a4a9c44008b2025381100298a41bb82007026002a70220051417388775b620dd4e2200457015381100288a41b8cd006b6d8dd4e04400a487c376f55601c275b620df5538880114c04906ee0801c06800a9c088014e164fef5b70ddb1c1beaaad0b93b6607c85f2ca6ceb631891065896db86e1c1bb2f2e1ea59d60000494121b8041bb82007006002a702200511933656c000091824370083770400e0040054e04400a4d19b2e8a708801210686e251ca1801dff0024c15b000025c24370000014c7441bb820077f400ad4decd),
  (0x142087af90e156042e150f85ca24b0e8f0f29,0x6823f076c96d8000117046000c6cc00754229057b3386d9d6b7fcd2ba9d31a3719108afb78706a0026346e519108aff78706a002116202008983e4d4680926a68a7022005313513612beb4f490b3531a3748c88457ffef14447a4859b1a3919108afeede288893d765549cc2cb06bb1674057e01312d8d6dbb45209416776b816ce469942360010e40438456143103580144040119f1aa34a7110023480a20b4829906d8004370148150d4c282b4767d923400004a204538440094409a3b3ec935b538440093c0a375494000118c0562d0ddca1801c0e800f8ab585059732),
  (0x28203e2d32762b874b4cb734513759b28,0x340076281eb68b140f63502c65042e05c9d1a826c502d511345aee0013b637300007cc4009c371b8a60790ce80585e7892db000022b0266000c71c00756629830633b6106e333ae3ad5c0a745148808022702f2ca342e5170d861220d51fffe3e4e004c836c00206c0292ca686a32a6c25ad5116800002842b5d958271b3968a415f8ceb6000047411b1e5f83c64b67a48598d8d52e461221171fffff29236c6ef5c1fd99),
  (0x498450f47e3da15370b81d0e124c5c158570e073a,0x1ed6164b9c5c32184882547ffffca4bdac2cd728b864309104a8fffff9490837017e24400ceb6106ec0860981ecb0c18cd39c61f3d36e18947099193446c54001121d1e59468891b8c88457dbc3873001362a0008e2448dca322115fef0e1cc004af935166448e464422bddbc45114891c8c884573b788a22b4891c8c88457bb788a2561123919108af76f114442a472322115ddbc42280651219104b3707d44009a0476a3ba49423600108601362a0008c8e115850c416a005120063d20031387e8d21bb61400108201c6e8dcb0580100416600586fe2cbd0d0c2ae14382c4040112404af165e8d000012081000012a81538440090408000090a0310100447013c597a68a70220050c1a5314c836c0020ec0244597a94d8000159d2a0545463409d14e0220056444991cbc665360000567408884379ecedabb78ff113f4e3700000524df0ddcd6412682bc39),
  (0x32c2ce2484131c5025877ae3470551714c679,0x1a385362a0008bc0a429a14af8d000012281248593da3619108afddbc4d204000091c0a9c220048a04000049604f9a29c088014a112d280032110010e94d8000159d00b8c75d30d2428e664422be16f1318124f537f6700004b411353a44009682921473322115f0b7898409e6d86e9c3702405583713b137463754c2cd728b864309104a8ffffe49c1d6511b9464412bfde1c45800f0dcd46caf6b0b35ca2e190c24412a3ffffe525ed6164b9c5c32184882547ffffca480001250486e0106ee0801c44800bdac2cd728b864309104a8fffff9446886cbed6166b945c321848825477fffe548470dcc2cd728b864309104a8ffffe48c1d11a44d6aa0000484121b8083712c98856d52653c0000a4800012e121b8083700000531a310adba00004a84241b956fdfe2258c6ecdca23728c88257fbc387f001e1b94ab119c4e86bc2800288aa38370109f912),
  (0x7d3c30f4c5b43074322d0e6612ece3e3a2d59,0x35af500044f0121b800022780b61400100f0071ba3708580100420200586ef8dd4629242c9ed1b0c88457eede26480c8a000024580ca301004bc129ea54d0000134519600009882490b17b46c322125fbb7898e0319600009b831929d91002620a50000489019004012d0471154f539000009f09242c9ed1b0c88457eede26280800009a82a7044009f08000090e0328c04012b0537a983baa50c553822004e84921471322125f0b78986023f18da6a32c0001361232c000131063253b22004d84921472322115f0b78982023c367c8968a829e4a6eef33a0f769d36ab4d380880159343dda6ec16d382be32ad3d2cf9d50e461221171fff1910800892162f68d864424bf76f13b812500004b206401004a84a8e02b4d50e461221171fff190f800892164f68d864422bf76f13a810000134494602009309e23bc04a872309108b8fff8c874004490b17b46c322125fbb789cc09748b87330910928ffff1f830029400012a819004012213c7ee6a567472322115dbc321b001092162f68d864424bf76f138811200802588e3807d3472322115dbc32190014e43719108afb78713e002490b27b46c322115fbb789bc0ce43728c88457fbc389f0010000128819460200922f11ddd25c8c884576f0c85c00451a924992c8426d022401004a4f1fb9a899),
  (0xaa75997395b7a1a96eae5e525b5195dd8,0x6800004a84c70a0012a123e884a3b773b84f1f1e309a1503236719d668a06972b07f4942a498e05000a48520d9c6759a281a5cac1fd250eb6c11fedb4b0847673acacc5f9c2d8d140dd606e250cadb1acffe3aafd498e690ed9be1b8837a1b960dda2b7f76835f59286faa7ac85961d37c37106f4372c1bc48869e0c7db91ff2c5b1846b61f0dc41bd0dec1b9532a8b67ed371f62a5264a134c119fa138e62418c587d3029c2d87c37106f437760de6988b1de1ffcf705f395421387786e43790401685f60dce00d08376100323f0015ec03520dcc300544f42fa1b9c06b42014c20064760037035afa00080980242f1301717a2f828056179c1ad7a8002288090dd1056c2800202200e3746f00200840c00b0dd3f0),
  (0x36384a6c22314c8d362c302171391b368,0x34000011d04db8d0ca000046c15cd05518000464132ddaa9263814002931800045c1516ed7405890badb0072cff584e8654600011104cb0aa680000132131c140026431800047856297eb3d15535a01589ccd1faab359c0cd1fa9a799d02d859a6b66f86e20de86ed60dda619ab04b6c30720a19cd33a160d434e50c91d7ac48),
  (0x4d5772cc8683222e6f3129293e43383e8,0xd0637106ea121743ed2683c1b8c0dc5e8734848f2d6ac7014002b88a571ff5e79a044674230ae6c32e061544db58dc41bd0dc306ee0a86e8a576efcc736637106f4370c1bb0b6d58347d107851d9b1b8837a1b8c37716d5d2c2ea314ca3a0585f74684a0cb0bee9a000009e263828004f116185524b41923f45b7332db59d09a9d02c4580926b66619309a93465bd61b65ae3f240ba73096bb6baec8e77c5e1bf0df86e70),
  (0x88665a36392d61614923272a5d3122298,0xd0c7014002a424b8dc41bd0dc60dcca68dd2a66947000092c08f72d3aa27649000092408c920271bd9c6cc1b8b109a676d86d7295a0293b04e04c9999d3631b8837a1b8c1bb12291d6c6e37106f43718375568ad2766086e2fd3e4a53853a1ca57c5342506f7c5531687aac9ba66947000092823edc93209d985954c17ace80f0ec75833dc98e49),
  (0x455070466378822d4e58a72a74245a7d8,0x6d0de86f437683738358df1be3770ddd0581c34905637c6f8dce0dc000116c04e3400000487016856dcd07140000485010000135815d8e028005587597c1b940dc606e19cbaa98e028005514a38000481012529676e603b6153c2761b7c1ba40dcd852989c49000096c0919181665599d30000159d0000028c2c6e20de86ea983771a585af88cf1f86cce980000ace82be0dd206e6bec7c4d8cf06e6ce37106f437306e62d5a81b3a0c7028005385cbe0dca06e303710aa),
  (0xfec5af4bb92c39872ddec812a5d77,0xd6df0de41be837000045411837888c51acdb06bd59b4d6303f424a8c967a7c37906fa0dd98377195649fece720df41b8c1b9bfbd8fd3a75be1bc837d06eca306ed14d4359f0df41b860dd41d6a9235b0363ca5580c9adb305ae6eba6f74b6cc0ff4ef22d14be88e87037881b84750d6cf86f20df41b9837290759248d6cc6cadd9be4064d6d98db65e0d291914b6db61a3b304348381ce8837106e20dd0aba23640),
  (0x5b1237204593c26f42716e705b868a408,0x1b636c72b9868ec3d4db7d474260d070b10be0dc61a0b15931a0c50000094832a94d6c954bc37906fa0dc00011081306ec315535b00000a6200000a30ef0de41be837000047c1306e6a76b24edb6f0de41be837183710a39a759db18d8fa5fde448a75b6dc37906fa0dc306ed10d9ce25b6cf86f20df41b860de821b39c4eb6dc37906fa0dd8c1bb84366c496da41be83718373050ffcd9d6dbe1bc837d06e0000888260dd878b1d35b6df0de41be83700004784c1b97e73c92db6db6dd2bf39e49),
  (0x77469f3d3c3b285147361f36335635418,0x298b6f786f20df41b8c1b9929fe02cedb6f4225da9042fd3b7080008782e0c7680043c10f7196ead749a10c75b660af1d769165b66c28d8ebb48b3a045381bc40dce35b6c9422b35b6e11600013c420eed5eb6c00004d105501376c0c91f94c319d6c141a9adb031c1fb0496db052c1fb049d6dc37906fa0dcc1bad0a35b606f7afb449adb360e98ecb9cb2),
  (0x8c253c434545667f3c763439533c2f3a8,0x36db3e1bc837d06ed983770b30e37b194447598e18ad1ac06484b198c949acc13badce59b31cb59825982c16eb102398247aaa34308d931d6dc37906fa0dfc5306ee2a6a35b72f0de41be837000025a098372a6a6b6ab128394217d6c0000292d0898000531073b156193adb604fc2ef25b6c0cb19e8c219d6e10001058104fb75e25b6035d91f50acd3adb01d153fd35b64a0487d8a92),
  (0x5e354b201d72b273bc912e5c5d6b42488,0x6b6f86f20df41b98372da375b66c3a54b2489d0c70500099092acea9a01b6755a2d585d9cb6dc37906fa0dc306ee1724e9275b000082e0270de41be83763850009040983722d5df4d36dc37906fa0dc60dd8721cc6265b00008260270de41be83763850009683a60dd53091ba053b1c37906fa0dc0000958260de429848c7fa9d67ca116a6a359c2380004a842130fea8935566000049841f49e0698a5496708e00012210776aca2ac3e75b035f059bc25ef2f58292ccb2d02cad11),
  (0x6567297bd67f239f79248faaa53b67618,0x1a00010060131ca00100601130d0c70a00122c06614b05f06e31a39408565cd000002742c7050009d08000027e0dd3a600002b3b088c0002a8aa25e1bc837d06e000049a04c1bb0e82c2230000ace8e1bc837d06e60dcd4d0dd084a93bbb66c72800435017c37906fa0ddb306ee16b8e0276e1bc837d06e000048a04c1b9a901ba0316d3a9a4adba5e1bc837d06e000048204c1bb0d3aa98b6c000028c3bc37906fa0dc0000978260dcd0beddbde1bc837d06e5734c860e2c12a81306e2a59084ed9b61f08f0f319d36ce1bc837d06e306e4109af5b6e1bc837d06e60dcd3a48c9),
  (0x6e411b5f4e7835483d533a9c5f3c47308,0xd6d9e37106fa0dc60dc5e70782cb6db02e54fdfdccd3a0b0ca3418dc41be83725306ec50ca68000004f178371092b5b8dc41be83700001344c1b9969d5938184ce2bec859d032f837481b98c8b4d35436313ee3a89600000a48d8c714808159d30db1593e3ceca748f000099e0348b000099e021b64ad329d1aa7431b8837d06e60dc305c6126b6606cadfc1ad96d8364565cd388a479d0a0506482a0),
  (0x4860225c649e5e3c3b733524241f663a8,0xd0837106e20dfe14e0d637c6f8dc00021d02e0dc70d021432e34000025e098e140025e097340ae37106fa0dd94c1bb15daa92c7028005271b8837d06e00001421306f42bb5d0637106fa0df5306ea22bea88ef837153a5c276cc076850fed4ce818e05000a30b2f837481b98885ad15d59aa748e4e8847a8cce8581d7ecc54fc809d02b8dc41be837306e20da6a4b6cc0db04f4ddd9),
  (0x552f1b478e9a70a9bb7c62179e387,0x6848a6c8251a04500001270537f6d35b1ab2f837281b8c0dc37f6d6cc359a592ae4ecdb06b71b84ccceb6660b6c2ff825981fa3cfc5eb3adb67c37906ea0dd86e52c2fec25b66381bc40dc2121e7333ad9f0de41ba837661bb4e18d8126b6c6fc1b940dc606e372e7010d2d9b60b70e1caa0f1e742634cdf0de41ba83730dca6a54d6cdb06c84f7992ccc0ff1f99ee19),
  (0xbfc59bbd6f3f724771884655396e441c8,0x3556cc00002843c37906ea0dc00002820eac377084801a4cecd8e05000a62e1bc837506ec7028005384c3789a6ffc4f8a76c6381400288f0de41ba837186ec34b5c872b4e31c0a0014970de41ba837638140028c2c3789a4dd37e8a74d8af0de41ba83761b87b33dc596d981b2836750369d6d9f0de41ba83730dc7e2a08654b6db60aebc6066b5dce9b3e1bc837506fab0ddc57e7984b67bc37906ea0dc0000288b0dcc2400c6676ccccdd69374fe2a9d02a7037c81b97b3342d96c075a4dd37e9a74d9c37906ea0dd86e5f8a8b28d2db3036578c0d1f379d048250),
  (0x573d906d5a3e6565381a8827224ab2758,0x6835f06e5037181b84549adb6f4ce4a5680a4ed14000476051639a0011d810f70c875ee94e9b3e1bc837506e30dd84bd2844b66f0de41ba83710cbb1059db302ba7c95088a74d9b86f20dd41b986ec48a475b36f0de41ba83730dd55a2b49d980c90cbc4559d048253418e05000a682cba2f837281b8c0dc412b4559a532eeeac840938e028005675a5b6084ec000088c09c37906ea0dd8e05000a282c3723a782d93a0638140028c2ca7037c81b94229a),
  (0xab392d2a592e84ad6d8f634f9ffb8ba08,0x274c0000567431c05000af092f2f837281b8c0dc672e9536ca0d74caf7606cb472913b60ec4afc4ce980000ace99aa1274b3b7305258b6a498a00022980a2c734002298087ad855f099d30000159d6c000028c2e1bc837506eab0ddc69616ecdf0de41ba837d586ed562ab7276000044d01de1bc837506eab0dd8abec7c4ece1bc837506ec37316ad40d9e06ed037181baafd3213aab6638a00111c049786f20dd41ba8a61bb8c2ab1c0a001496c000088a02c702800531e1bc837506ec70280050c130dd8e7e96eb36381400288b86f20dd41b8c378b8325ad98e28004410170de41ba83700000a708d61eb89),
  (0x51885d3886523f3f2d353438358045668,0x31c05000ace9213ed6a339800009ce37106ea0dc61bb0d2def46a53a18dc41ba837a561badf734d606a657e6d212a2200000990ef837281b8c0dc493d19067180000052548b3576c59d636c22acd7959658db07bae02f430a7466117be3e9a3307c828e792d33071f86a519cc072daf219b69d4e0a0c90816868000119404c714002328089459a4264682e14d8ff7ac46a9342c5000009d40a6802cf45e72),
  (0x71549a7931406c2a5553551166c1317f8,0xd38a106e20dc41b800023902609468a512400024a0b3e82ba680000136131c140026c24900009182f119eb25f1140005674000024209ab254775d9d0b76b43faf4e6d1f719975dd75cec41ba83730dce32fbf615c0b98e80f7ac1049a36000012c4db8ecab3b2db400004912d94aacacd3b336d9c569de4e6d3ce11d05c6852e37106ea0de4561bb154a9a0000026c2c7050009b0e37106ea0dc00004dc161ba84dbad0a996a70e44e8000013305e0dca06e3037109f6b759),
  (0x1c22264f27b195604b732f3a379d75ba8,0x3411dd4340323ba8d02284775340d597c1b840dc4466d6b34b571c9db000013616f86e20dd41b800005311837a071b9dacceb6c00004c85f0dc41ba8375460dda20f1fa4b6c620dd41b860dd413df3f67407037481b841e3c496db1f0dc41ba837306e5104f7ccd9d63603911ee9ad9b026c30da496c6c1ce5ac2b49dc6f8df1ba963124e3a31f8a00f0dca6582f1206b0dd86ec374502d83713f30e1548371be37c6fb0aa58c4938e8c7e0802e0dc9b0332585c110),
  (0x46483e5f5b21b15bb56d6b6f756e4a708,0xd0d45aeced7e65e08b40c90eb33a5a215cc65d918176d109c51d0c70dc659aaa31bb8c7894599c3728a9aaa31bb8c789475c503261a7c14b18927c74645413e0c72963124fde8c8a8203b8d0000226098e280044c1099a3e0a58c493e3a322209f06394b18927ef4644410974ac7014002a43a4be0dc206e299aee380a00159d381ba40dcd8b0d09db66f0dc41ba837306e234050cb3b6dbe1b8837506e306e2c96cb6ae9db670dc41ba837d306ee362c28274e06e903731a01ecd9db670dc41ba837306e6c96cff2a9),
  (0x3f3fb0f069dd70d94a5154524a8337458,0x6b181eb3d5e6f1d2c6d8495b51d2cad3ae2b0dd86ec3752c6249c7463d701385b06e0ec3a121af82963124f8e8c8a83437a1bd0dc0003d501d06e0000894097e91805a91a1291400044c137572391fbee4d2327c14b18927f1d193c43e4a58c493e3a322209af5becdd3f06114d16a280008f09a3290fdc5d3a18c64f82963124fe3a32720f92963124f8e8c8d0a8c7afa1a479cacc74cc255e8d4a7bda444d15035dd7511c24b8031524cc170cf84c2ef2f828e860679362b22a1546d4598456482d67a0fc018ea86f437a1b800078203a0dc54e79ad90d04bc253c66f91a01b672b35de60c44),
  (0x1f0f5cd749b90578661f0f690871b8d8706a9,0xd6d9836d79fdf8cb636c24e54fee833af8a800099092b0dd86ea58c4938e8c7ee020001e3b003cb60dc693ba6c60f92963124fe3a3278c64f82963124fe3a3278d0de86ea58c4938e8c78e40080007ea03a0dc00004e84357da494e9183e4a58c493fe3a32b2f88a0002b33a464f82963124ff8e8cacee3721bd0dcc370f5295f19db606f52b33635d4e9437a1ba963124e3a31e330020001f780e837d458d2e9269b6c6e437a1b986e290804265b660ab5331f0354e9a829626c6040935c60f92963124fe3a3268be2a000268c64f82963124fe3a3268800009a38dc86ea0dc60dc5d77dfccb1f1500013903e2a0002642f553e86dad4e806f9bf8ac064d300e09e2a914b0399acf50597a75b6c6e437506e306e1be7aa164),
  (0x2b0bc5a55775d1883c2645c7e3722a1cc4659,0x1b6cc43734532bb1bfbafce80435c75e89cc6962b77cce878b8dc86f43761ba5a534f8940005115586ec3752c6249c7463c98040003cae00496c1b87eb97928c1f252c6249de3a3293193e0a58c493bc74652686f43752c6249c7463caa0040003c880741b800005310d9b44fd9d1437a1ba963124e3a31e530020001e3c03a0dd516852a0b2db01b658b1489a9d544a008ae3684f10b2e307c94b1892778e8ca4be250001498c9f052c6249de3a32920000149036d7030c7c53a30373d71d818b4b0070226551c5ceb150129cbcd46fd4b1f128000a481f128000a62ad61ba99a5ce8f1ba8370c1b8bf05fa97be5807c4a0002926700d436a5311),
  (0x52124d47758875cb52410e436a0429a10eb49,0x1a06b8a643038b04d1c6e437506e60dc05982fa5a5b601f664ca320ae111d063828004c604617c1b840dcf34152327c14b1892778e8ca70f2b235258e05000a49193e0a58c493bc74652840000294348f4022e55a7c450001545561bb0dd4b189271d18f5e010000f39801d6c1b855a1d8c1f252c6249cf1d19598c9f052c6249cf1d1959a1bd0dd4b189271d18f388010000f5a01d06e172ba1276c0000137071b90de86e61b94dc95c09db007f9550754ce80f5cad848a00015c75a1bd0dc0001e9403a0de945596ddb6000027c38dc86f437d30ddc2e60564edb63721bd0dcc376195d15e2ceb300001361c6e437a1baa61bb85c77509cd8e0a001321c6e437a1bb1c05000ac986ec329fca0d9),
  (0x238bc502b37b5ac4b22e9306a471007862399,0x6db661c921e3a4eca9d156794d9e93ba1fcf1e33a3b8d944c676d8dc86ea0dc306ef1552c18494e9f128000a22ab0dd86ea58c4938e8c7d10080007a5400d2d8370d183e4a58c493bc746526327c14b1892778e8ca4d0de86ea58c4938e8c7a4c0080007cf00e83700000a30860ae8a1bd0dd4b189271d18f488010000f9a01d06e4a1b15adb2b8dc86f43730dccd61ddb6f837081b85001ac9db361d27a8f84e835f06e10376504ead4f4f74dd4f0c2275b6c0e852b35b6cd836dbdcd09),
  (0x632ba1d587315cf87026941425842bcecacb9,0x1a0000026e0b1c140026e0e3721bd0dc00004c50161ba1533d6380a001590000130c077c1b840df41bd8371a859c133a600002b3af88a0002a8aac3761ba963124e3a31fdc020001ebb0024b60dc283fec60f92963124e78e8cacc64f82963124e78e8cacd0de86ea58c4938e8c7ae40080007f500e837d42a62704ce980000ace9437a1ba963124e3a31eb70020001fcc03a0dd50a867f93b6d998dce4d55b7a4443e674c0000567415f06e103725150b18276db71b90dd41b8c1bd042776c8676010dcd89d19ca8e9d3b0041b8f5a83f5c805f3396b8a643038b04e2071b90de86ec3779542cdc9d0c6e437a1bbc2b0dd11d4d0000013681317c1b840df41bd83714756be228000aa2ab0dd86ec3752c6249c7463f08040003d4a00496c1b84a2ad8c1f252c6249cf1d19598c9f052c6249cf1d1959a1bd0de86ea58c4938e8c7a8c0080007df00e837d42598e64e9437a1bd0dd4b189271d18f508010000fba01d06ea84aa0e89),
  (0x230d4663a1b980ca51361a8c8997fb7a5aa59,0x6b66c5cc6507e5dcf32cc3bacb16f11d6c23fab024c9a6cc2cc356a0996cd94ac356a099d241bbc6f437660dcaa2c1d0d241bbc6f4376cc1ba836b5246874376cc1ba73a0a49935b240dcfc1bb181b8c9f538754b1206e7e0dd8c0dc4361a1742b9dc5e42fa17b0dd85e88eda480d21b90dc86e0a028837648055b9397856ba2206b1be37c6ea58c4938e8c7b1c00f0dd4b189271d18f0300548efaabe7288ea20d10dc86e43756050000f0100641b80007b14009c3cfb233350c1e4434c6f8df1b800022a402a58c4938e8c7b0c00b83752c6249c7463ff804dc63d0ed737086bb11a122e3721bd0dc70561bb115ac4aa26306ccf2f44),
  (0x664965a13d956841496e492a7e3f665a8,0x68881bf837281b8c5dce1fbb738042461748ee5e6031d6d20df1bd0dc94c1bb4b19b469b4837c6f437634a6424336096260dd86d9000934db00b2cc9d9a652a4f8000152194d800015216d809b24f18699d6dc837c6f4371837631405648d6db3098ed11d1326b6d9b06de6d598bb4b6906fb8de86e60dd22ff7b23d69db66c25730a379447cea8a0c8eea1a00008982c694c848cd8226084b52f46b2b66c94c3c2f24d8cb00004c85b3646e1ab4c4cb400004f16cd92ed2b1cca9),
  (0x88886c557d867b29344b4b4f6d8529358,0x1ada41bb1bd0dc00004941306f20ec6e425ada41bb1bd0dc000048c1306e209169333b906ec6f4370c1bbc50bee995d3a0206ef06fe28c0dc29a8d6d20df1bd0dc00004a84c1bb46689a6b6906fae37a1b8000093098370f87ff25a2206e00001447c1b940dc412ee416550d54499d3a00dabc91b765b021b8fb8bb95fed1e74040dde0dc606e11d468881bf837281b8cce34d36906f8de86ed4c1bc83e1fcc96b6906f8de86e00000a2260dc42794ed6552d6f7b4d3a00d75e47a8b2),
  (0x517042905e905b43182062ea34798aa88,0x3603ae79fee51f9fcaee3f0de86e58376e79fee507dd0e4e3a098c19563d28c6269b620df86f4375560dda669bc91cb340a516cdb185cb57214dfe5a3e6e3ad9841bf0de86e583762acc041dfdc749dc5b0d935a239e58d7a5fd424771be37706ee0dd60681d3068a0a09868081b98a10be0de214606e31a0206ec694c84866c12f058d299090cd82420f837000024f02303713ca6aa012b23f8cd524094d8d29909c3360a62db6cdfc275b720dd8de86e00002520983790892b112db906ec6f437634a642433609382306f330522e919),
  (0x466d3e65383c2e4131382f331d2e87768,0xd54dd29b2161b37a4a926e53c0000a309b21a4a6ed4b3aa9b365c8a647195040002926cd90f8ce11bd37e74d84e93c8a5d4b66c976aca6959e740b86cc9ab2d9b21b1941d6d6fce818b71c094934303263c5f08cb69d8c8a07cce9c37e1ba3a50d010e94680ca5bb8369a000000990b1a532120cd8264361b0644b55634a6424066c15441291fa83dd9),
  (0x5918718f3d74c02b9955895a6568212b8,0x68837106e782c837906f70340bb8340001e580e37c6fc37e1bcc2bd61a7140003c901c6f8ddc1bb83700004620563400000928225229a2a4ac694c84819b050841390f67509c80005261390000a6309b1a53213266c14c4107b164293a01209d884a1390000a4c26c694c84c99b052407a34176eb3a35c6f4370c1bb8276192c020dc0000288e37a1be98372a850b77ace0106ef1bd0dcd2ee1be2d3a020df1bd0dd9837575e67b32cd8206ef06ec606e28763464a9d0155d14683145e2474),
  (0x875949a597d46df28953ae0d3c677,0x206e581b8827cc20ce9b041bb86f437307fd2245904f98519d047b534054ba2356a92c694c84819b05269a2356e82c2729896c106fc37a1bb6c1bb14ab2f02676cc41bf0dd1bb183769cbfecea03f3a0075d14680b8fb3049a0a864c366f2d95258d2990903360a48a461b3796ce809c26ff8e296c083770de86fb60dcaaecd9044c7cec083770de86e69d7c47350911),
  (0x832a4345806d181e27998629a31b68818,0x36cc20dde37a1bb306e552e0f69e29508e8117ce4891ac6cc4909c0b89a9358d9b4d6e8a2f5ae5b3041bb1bd0df4c1b95568e0fdde5a23b3041bb1bd0dcc3acce13498931d01730d050a2634328e2b266800001321634a642419b04c840000135065daa74c0000551634a6424066c159d535336dd27ac5a964d080004e68c694c84933609c94200013e1844e77dd0242a9a6c106ee1bd0df5b06e5511d35b041bb86f43700000a23b60dd53acb09),
  (0x4f5b552e322e4f503d3a1d2f853b72528,0x68000027420b86c77db2c000011304d325942a976d306ec6f4371dd9b10d1379d02e1b1de2cb4beca154b8e9d78c956001e7460000890832639df9268d800023884bb46ab596b60a6ae229584a7033dada483c679d023a28694a0c9658e8d00000930b1a5321219b04984261dca9268540c97e7e45b2a4b1a53212066c1490522fcfc8b6741d0dc306ef6cdfa1cd2),
  (0x19910b6871f0fc5e3c1d9060a5823140bcae9,0xd06722ed18b49a0356cdd3c0f481e5a00000288ca777e2640a4476cc86ef86f437760dd260945ec50fa298e825a661ab109444cd04a2f6239060c740939182064680079fe9177c5268036ed3ddd5a72d0c966410a315208da4ae1b4c24320a3fffc7da02b615c3698484c147fff8fb404b872cef01a3165475e2e37c6ee0ddc1bdc2ac36280008e8204349a8d316280008d8206e2c34d000004c412a195961b3b84a7c200000a4b1a53212066c149000001421a2c367709),
  (0x1da14e235190d464301e7710e52550c1ef439,0xd1be509519bfbe9a36f8a80009d08f8a80009e27d828ff92d36000026c2000009a248fc3588cec61747e0f8d6743065c309424d0d85c353b1d96c25b6e796953a023ff1e22c9a18326abdb1b5a54241891ba6f5ced1c502a00684835851b8c89bd73f6f140a801a120d4946e3226f5cfdbc502a00684830a91ba6f5cfd1c502a004587275d3f3eea63af8d000129064500004460786fc37474a343e5400049c1194bce94d0f950001250400001321634a642419b04c85e2d06b4558b6d41026d2570da61219051fffe3c28056c2b86d30909828ffff1e1403ad76aa182d4d4b94d86c60e3700525728c864377071b802c2b9464261bb838dc014b9505841c6e00b632e3cdfaf9),
  (0x742e5c77821d2e662b361c9689d555338,0x1a27000048849a000125047b91be93a6e957724ecc0ddbe0dc30371807722ef4e6d90df1bd0dccc1bb0e6599c5c679da5000044f01c6f8ddc1bb837685526a340349a9a2a033c53dd5258d2990903360a481478a7bba01e1c7064b0d85b2add77d9d0341a8d657c540004e419158df1bb837706eb10e749353800013213e6a00026e08a8beaf1418653800013c4f9a80009a82000005258d2990903360a4a8eabc50619d4e00004d10d81a43742916e5c8681b239),
  (0x231309a5b208f54ca0692ea5cea8baedbea09,0x6db0c79976cc113973a081bb41bb181b8b4a1ace0de86ecc1bb37468d0206ef41bb181b96bd0449a36c12ad45ac68d2db3144b516b1a34e90dc86f540a20dc41ba5c9003a24015e7dfc64c81a0001f4c03437a1ba5ca5801d0e00aaacb920a41a43721bce0a0001f440320de41ba5c9003a1401b0d4ab7f308886b8a30a00008ca038df1bf0df86e182bd4e9b38ef28b311a00004941000024102f8d00012504000118c071be37706ee0dc000090202561e38566c4f6a26aa4a000091824900009782c694c84819b0508495077c2dfe36e6b2f5c54927000048412680004b4194d8d29909c3360a6329e00005314221fd4af398fe443647409200012b058d2990903360a22a9ef650423627ff3f914d0000948329b1a53213866c14994f000029278c78371bf8be0e0bb1d13800024c24d000093824bbcb111c0f7ff69322),
  (0x484eaf50124e4346573e78765f6361628,0x35b6cd898f0b14146935b6cd836eeb6aee06f2db1a5321266c104441beb837a1b983748cc28deabaf3b6cd84adc9afc429e623a1306f28837915c1b860dde1b1800046840992aa36300008b0864e2cb4d6d5000044840c70d9de25b66cc7e8d173eeceb6c106edc1bd0dd98372ac36408d96d820ddb837a1bb660de8986c811b3ac20ddb837a1bb306e5a15435841bb706f4376cc1baac0f46b610373d06ec606e2d8a74934081b9e8376303712c6c48b2),
  (0xbfc881323b394b553735719fbb77b0648,0xd6d8d29909336082408837706f437000012a1306ed19a269adb1a5321266c10381106fab837a1b8000093098370f87ff25ad9206e00001445e06e5037104bb9059d82a1aa8933a74db03faf246dd96db051abc91b7674040dda0dc606e11d46b6481bbc0dca06e3338d34db0163e1fcc96d86a4aa1a4f676c41bb837a1b8c1b945fc094f1d3adb1a5321266c1030441bb837a1b9298376852a34d80004041106ee0de86ec694c84866c12c4c1bb0ea07a69b72634a6426cd821c202c7e565929527c0000a90ca6c0000a90b6e700010a1026db41749d6d8837706f43718376258068),
  (0x299494c4c129c4c4ea986f594c819a3932559,0x6831d753aea4a5c7c3522d6df32ab85ba465e676c76cd88377c3746ed98374b6437b68f6caa0f3218f1d106e20de41bc8374c0d041419306800043e058d29909336087c084c34040dcc5085d06eb0a303718d01037634a642433609782c694c84866c1210741b800012481181b89e5355844c00028c2cac694c8499b04320441bb837a1bb1a5321219b04b840000968260dda1fc66a53634a64270cd829329c22c694c84f99b0508653634a64270cd8284200010b81106ee0de86ec694c84866c12b040000950983761a732213a6d8837706f437634a64243360948200004984c1bb0bb2d3096d8837d706f437634a64243360910800012704c1b884db08ccec0a9604e4aa9d6000041e0441bb837a1bb660dd85d8d964b634a6424cd820d02dc1bd0ddb306e21369e2b3a0206ed06f228c0dc29a8),
  (0x1c9bd749422b214f1327130b03f2615cde5d9,0x1b30b6ece9c5de9d46e8dca1541ba8370b02aa2ce81a20dc41ba9d1001e30320de41b94e8800f1201acc7549068a744007840f0df86e0001e102a9388977486b940c982f5944bf234f829ce2004a85f0531ae299097dd825420959cc22db07f1135500001261634a64243360930811d979ec60c96315200002932a60000524f829ce2004885f0531ae299097dd8244209a3de22679de1e31d36092e5d936d944da8b4b1b922225d069731c76db0deb4e6da6cdb153e47408f40f4fecd44468069b8a5e11dd4a46269b50324d35d6f506a2ca2c00001447408dcaaf8501d648ee38d8db9c6cc6d5f890869f71),
  (0x54f2ccd930de32fdf88a346fef2f7,0x1a068683e2468a504904708c3268000013611acd58e07794b63d04ad0cb873b73023b302be8a0d9871ef31d18c2ec9b67e9a3e58ca664db3f4d1f3a121d56b3ed268d206e7e0df41bb181b8c9b67eb7be5b020dde3746edb0de86a254a53b5708e84c3400725d46804e02f4d1b54d93b0954825b94f00002926c969293268ce80b7e8253b2),
  (0x2231aeb271b764be73727a47475547478,0x1a033f41d663f4a93f15675b66a0dd41ba9c880104541ba83700007c90084127adb3081b840dc00021320de41b94e8800f8e01142b0b2771be37706ee0dc0003f605d19b41ab0a8dd1ba837506e9729600712c0080007c300a519b434514450001148166925f2d323400002460b1a5321219b048c111400044e0775df8176de4d025000011281247dc75ac71008c54c400004460752ae4cd17e2aa2a8ca6c0000ace810ed24c29d70edf72e3e325b5491035502647412776f476c7d585168a8b1a49853ae21a519c63a44c83016aa784c8b748990602b95d3a91),
  (0x523e474cab475424b16f5e6e6e8b72498,0x198529756bd03356505b8e8081bf837506eb1a020df1ba3730dcab34041be3746e51586e5a74c000056761118000571d641bbc1ba837181b865ac2230000ace8350cbdc7088c0002b25254eaa09d055d098ddb1a37506ea722004241506ea0dc0001f74022a46b44ef556a8dd41b941ba8370545b049db041ba41bc8370422fd87676c106e1037906f20dc107fb9999db041b840dd20de41b841d80776775844c00028c2cb20dfc1ba837181b853569480000a230a180005084879a91b0a180005313da21bc9),
  (0x108ad1aa75a8e8bab4980cdca643a0c044389,0x340d06f75a0ad7244527646e8dd4e440080a02a0dd41b82580d1ab3ad9a3746ea7220040301506ea0dc0001e0e0087d535b3106e20dc00020080c837906e53a2003c14011007f5b18c8c8780452ceb294e088013104114852953400004c86116000132129c110027c2000009f0962c7eb600002743088c0002b3aaa3746ea7220043204a06ea0dd2e52c00e428010000ffa0116d3ff276c0292a1558ced4e08801321041b883700008540a40de41ba5c90039020044950386674db46e8dd940dd41bb63846d34db106e20dda40de41bb61e1a104b601c3c100767404cef34d0c0ab8e494632),
  (0x499447b458242b56c08a84b2524c2b248,0x30cc16d94e5f0345023a041be3746ec694c84866c120404c37635a51a020df971ba3725a534041b800009d0e3746ec694c84866c12e8130dca0b3ea9c04400ac9aa9ef5376c27427a1b1674684f3c6ecd3808801593552f05184d3b041b883700008320320de41ba5c900394a004d2ef6668d3b08b00009a82a2c8377837506f628c0dc66a1130000a1092a96136000133047eb05422600014c40000298e8000028c309b000098826ab31b0a1800051135fae4cda4c286000149695acf44ce83055893fac652c49fd),
  (0x73b36e70d1587904ac2b984d458a619ce2239,0x83700000a4e3746ec694c84866c128c058d299090cd824302c3739f4fbaac226000146165906ec694c84866c12081f06ea0dd45181b8694d8d29909c3360a4ca708b1a53213e66c142194d8d29909c3360a10c837000025e0f837506e000014304606e186ba94e11634a6427ccd8298ca6c694c84e19b0531906e00004b41f06ea0dc303713cad318869b27b6805964eea906e000049c1f06ea0dd94606e1f55ad9a3746ea7220043b01506ea0dc0001e7e0089ae5bb3106e906f20dc13fda2274d9a3746ed41ba83730fdaf5b3106e20ddc837906e62893c64eaa53811002842128852954a6c694c84e19b0526538458d29909f3360a4a53531ae29909c7760a624a6c694c84e19b053107aa20eeb36d1ba3765037506ed8708dacdb106e20dda40de41bb628857c4e8046779a),
  (0x9abfc9986d6f6166736ea280c46bd5998,0x1ad821baae0de86e1d053391c0663b5aab494a16c43700000a4b837a1b8c1b84c1354356095979f0445c4e1d6e1130000a22a886ee0de86e60dc44ee55be71e4a7f6b5c216db850c00029207c5deab3c216e9f9190ea630eb6d8171eaec521d8e26161b430b6c05977402c8cd41c60e540a430e800e57434ebabaf4032fbf1340276a4a944c90f52aa3c00c2d361498b98f03f8f420ef6b7a0143832c18f80cff28ac07d0c966a70ea9d1001eb200b0dd86f3c0ab202d837b06e2d281a4c0b8df1bf0df86e0001f3402a76941a000102201c6f8dd4e440081100b837706e0001f2c026b4a1a041be3746e90b482b0dda6b4a34041be3746ec694c84866c129c058d299090cd824702c37622d29a020dd5c6e8dc00009140800012940586e6b4a),
  (0x352987e6d23138442c65e950e775591cf6cb9,0xd3621bf0de86fab0dda2c6b389346c437e1bd0dd8d29909066c134586ec35e7fd6b2db3016d2d6b545d3adb10df86f43730dd85be936464d6d9984dc9d55a194b6db361b765da6e98139d00b474a343c50b706d3653c0000a22ac22600014212510ddc1bd0de94c1bb441443894a6c694c84e19b05258d2990903360a4c22c694c84999b0531634a64240cd8298886ee0de86ec694c84819b05184c1bb0c13b7506761130000a22a886edc1b8c1b8bb2d069963621bb706f437660dd228766e2da9d6c10ddc1bd0dd8d2990903360a2260dd86eca10665b33191f56bad06a4e75b5443725706f437183781bb2285d96c0000293089800052443700000a62e0de86e306f42bb2285d9),
  (0x4730231b2730ce56383152276b9e6d448,0xd02440004941d83969a009d11648254d1164827411ed46805cdfbf4d0d4486c8d929d30000159d0000051170df86e7037706e00004820447ea1e06633a0000a4812db803a469d0c0c586abbeb2c575c85a4a94e9c37e1b9c0ddc1b86c51a0cab4a2d346c437e1bd0dd561bb4413aa896c437e1bd0dd8d2990903360a4b0dd8609da7633a6d886fc37a1b986ec375e097b2db66613a9770b0369),
  (0x5a5f302a3c8c46ad89a7b84c2e5671798,0xdc28600014903fcaa2386674c84580004d105dc01488196096d9fec574e8610b106e9adb306b70c3392586a744007e1802c37db06f60dc229862a33b6db30ad5c78b4fb4ec2380004a41914e154e8800fbf00586ec37f85052a3484b00009382488000914088afd5988649a12c25800049412440004860400004f876391744ca111800056755e1bf0dce06ee0dc000096408bb59f872a6889bd0458ccb3aa63e56332ce8cbb9d0000002560be7080db94b621bf0de86fac3769b5f3d5818739b10df86f43730dd8a879bc3f3fc11),
  (0x7e602c393f2a5f39587d88bc655c59578,0x37b09b00009a24c40004d84d2a7dc3d9d9b0ddd837b06e2fec5f1769d3035c77c24d63093bda21c9966d8176db18b1f69d00902068934d9b0dd60dec1b8b92bc219618258122ce98a74040dce0df41bd83728ea361160001350545040dfc1b940dd23a9a844c000298eb09b00009982194ff05535089800051100000a23b09b000098820000028427b91ee13b70dfc1bb837706e32abb6e19d3211600013a105d84f4892c84580004d85851613d224ea1130000a22a877c89512),
  (0x6666c0f5b26e6191678e6841a76a988a8,0xd886ee1bd0dc61bd1290b86e674040dce0df41b9a0b60dca9a8d84580004c4111486f22f0de86e000024d02c377aacda624d84580004f8400004f849486e000026e0f0de86e000024b02c372af2ca1596c2230000aa2a8206e000026a0f837281b950d4db90d3b6ce9388000a2229a988ce8fd1cecc00000a486b54c43acc8ce74d94e8800fff00586eb06f60dc622a02c2a5adbc1bb837706e0fd5c48a62e76081b800009b09c0dca06e1a82e62778411d60206e4be0dca06edafd53d64d198d1f936fbb969690dc00004d1e1bd0dc00004a4161b965da339f779cc30dd60dec1b8b8b15170988476116000132125e521bf0de86e61ba6bf0c71934dc26c00027893100013a11fb114fbf2d2),
  (0xcfc99090a7dc096e83162fd7e661a0d892699,0x3529c22c694c84f99b053194d8d29909c3360a6329b1a53213866c1410486fc37a1bb1a5321219b049101000024302c3761bf93d42260001444000028880000538486fbc37a1bb1a5321219b048204000091e02c372a9acc13b64a74634a64272cd829421fe136c0133a4a6c694c84e19b0518486faf0de86ec694c84866c122c0400009682c3799bf72d680000508486e0000144786f437634a64243360958200004890161b954d5dc994d8d29909c3360a6243700000a4f0de86ec694c84866c121c05b0de84ecb32275929b1a53213866c144786f437000024e0b0dd3adfd096d894e8c694c84e59b052591f09b13b99d004a47ec7ad84460001545529d1001e1b002c3761bac1bd8370aeb3093b10ddc37a1bb1a5321219b04ba040000970b0de675dfd32704377c37a1bb6c3799d6d3089d0d45e7586192a23a3492b4af67643750dcdd66f88453a621bb86f437186f05485c3732),
  (0x250640fd37270e10bc2e0a8370a4e4261244860aa,0x1990df1ba37634a64240cd8292c3761a73d593accc86f8dd1b986ec2f43e9259b63627c2750e3676307c94ef88013617c540004d86327c14ef8801361657c14ee2004441e1bf0dc0001110442fba68460f9a9df10026423e6a0002642a973cd7849460f9a9df1002788f9a80009e20000149634a64240cd82934cf35e127406ac61f319275fb97c4453a012d8449268003b732bbbb2a55ccaeeece90dc86e0001f7c0320de41ba5c9003b7e0054e8800f1b8016b3d144868081bac2b20ae0df41bee0b60dc645de0bca468081bb1a5321219b049701634a642433609240b837d06e00004b501b06e330157e9568226ab08980005185954521bf0de86ec694c84866c12381000024a80b0dda4ae96d3fd0d518a53634a64270cd829329c22c694c84f99b0508653634a64270cd8284329b1a53213866c1430486fc37a1bb1a5321219b049301000024502c3761ca92fc232194451),
  (0x923f97f986975e62623e5f956240a95f8,0xdc2450000acb4437c6e8dcc37619da67427a76d810b3b4d84054ec8a29d1001e69002c3761b8c2800079a4008cd7c4a00029c3caf829dc4008c40e37c6e00008c409c0ddc1b8000098408ae56be228000aa25486f8dd1beac37689e65b990df1ba37634a6424066c154586ec3493a427043778dd1bb61ba4d24dd09ccc86fb8dd1b986f234934a276b321be3746ec370ff123299cdb0249d3c5883a74d8437c6e8dd561bb43b3fd6c21be3746ec694c84819b052586ec34e1f7274d8437c6e8dcc37616a29292db6cd89f095487d9d1f053b88011b071be37000046c1381bb83765138a68cc86f8dd1baac376881e7a),
  (0x301b8505d348804c25141c8ba289769ad6f69,0x6f4f89400051105d8ae7456ceccf1bf0ddc37e1b8cd7a5cf9653a6f50ca5ddb00000a22d0000028425cf5c3700007a1400d837b06e29ee6e9b049756c076a7c1ba1a8bf18aa23a3d574dcc61b80003cf6006c1bd8371567b74d98df86ee1bf0dd1309435807a4d4213b09500009d0be51829df10027434af829dc4008fc0e37c6e00008fc0b837e1bbc2bca0100126c25400026c2f9460a77c4009b0800009b0c64f829df10026c2f829dc4008f40e37c6e00008f409c0ddc1b800009b408e060cc33a5183e4a71f1002b2f88a0002b3193e0a71f1002b3aa7440079c400b0dd86e000026b020001e7100214277397a7e612634a6424a66c1544c694c8480cd82a8886f8dd1beb0dda2321c46c59411),
  (0x802bcd2cb779d8c4c71b104aef37b9c544c69,0x21228000565f28c14e3e2005676307d14e7c400a623e8500014c47f9f5ffcdfa77adf053b88011d40786f8ddf0df86ee46f2b184215ce186e760dec1b8a920025913447756cf829dc4008e203c37c6e00008e203c37e1bb2c48761e895117acf829dc4008de02e0df1b800023780b837706e000014212fc39a219d86e000014c560dec1b89c1cb84ca7599b0ddac1bd837152547ab2ccf829dc4008d202e0df1b800023480b837706ec40716442d3a6d810a1b83996db6055ab5de8e5a740206ee1be837b06e2eaa6c60f929cf88014e17c4a00029c3193e0a73e200538794206fc37d06e4eaa848a0001597ca30538f880159d8c1f4539f10029423e8500014a1d4f89f85beb460f929cf880146105b58e1b89d9be0a7710022d80e37e1bbe1bf0ddc8c6cbeba66307c94e3e200565f114000566327c14e3e2005674453c4409),
  (0x5031ccaeca72d9b870563116e83391b48b059,0x709140002b2d10df86e0000268983732b5a55b54edb1f053b880112a01c6f8dc000112a01e1bf0dc62f5427899d0081bb86fa0dd505b06e2a6a6c24a0001445f28c14e7c400a22a90de45c6e8dc000026f02c37793f41d424a0001497ca30539f10029200001498c9f0539f10029243700000a3838dd1b800004da0586f427e83baf89400051859486ea2e3746e00001358161b93adfb497c450001596a9d1001ec1002c37540003d82006c1bd83708243c5ececf86f8ddf0df86fb1142f071d54ecf88a0002b2d081b800005387c1be837342f05f154ed8f829dc40088500e37c6e000088500f0df86e328243ca4ce829d1001eb9002c37d40003d72006c1bd8371459c1f32d6c081b80000508786fa0dcc064abe7538f86f8ddf0df86ee21fb2a3b30dceb6c081babe0df41b9b2f4cd714b63664eaad3c16ab73b183e4a73e2005085f128000a10c64f829cf88014212521be3746e61ba752e612),
  (0x2b5174611a1e0a235cd8428723fd5e850e531cf4a,0xdb6e41bbc6f4376d983779c817ad73cded185303210eb6f28dc64320bede1c39800c83778de86edbd84801e4260dde5d49dec39517f042b44d6d851b8c87c17dbc3871001906ef86ea0ddb782007e260dd8a43240e9e1430cc0d9e2dbca37190c82fb7870de003b20dde37a1bb6f612007a260dcc9e3e2b98faaa52520c0876db6c15b6cc07e59e11830fd2a418762c0546e8de86f4374b94b00386b001718055bc0d21b90dc0003e2401106e20dd2e4801c34800a9d1001ee1002b7c1a0001f0e00a3746ea40aa0dd41ba5ca5801c3380080007b7c009e1a43721bbe0a77100229c020001f0a00c837906e972400e1940054e8800f6e8016c68040dcc50c1786fa0de705b06e39a01037634a642419b04c101634a642419b04c41e1be8370000139406c1b8d82b6307c94e3e2005517c450001546327c14e3e2005515486f8dd1bb1a532120cd827c2000027f02c37694da5d9d2307c94c6b8a6427feec1599d1f1634a6427566c1599d2327c14c6b8a6427feec1599d18d29909c19b056486f8dd1bb1a532120cd827d0200002742c3761cffd009848a000159694e8800f6980161bb0dd50000f69801b06f60dc27f4404ed9f053b880113601c6f8dc000113601e1bf0df660f54139d9848a0001544a886fbc3746ec694c84833609dc0800009e260de84f54077d9),
  (0x440d0aa9a491447263188d602a91d970ac569,0x14994f000028c2e53c0000a62066b69e213ad560b12b2a25ca7800014960b254bc599d6d8f24002442906ef1bd0ddb660ddea1b3de4b600004b148377c37506edb306ec905100c59d72800025c2c2c367c896606dbb4b0955a759520dde37a1bb660ddee5d46b066d87616d358304eecbea259bca37190c82fb787102002e41bbc6f437d6bca6430b16092260dca52a579199cd851b8c87c17dbc387f001141bb183777ea4df3b4e9ba1b860ddcaa8d3481b9f83725181b8d8534d1993004013c655bae484b4664c01004d1b2a1a6019),
  (0x33ba5d9c9737387991826585bd2986398,0x6e8189a420b29d490aa6346e8990f82fff78910b70dd41b860ddb20bc9234881bf837281b8bdda6aec9a490aa6346e9190f82fff78922035e2690820a5242a98d1ba4643e0bffde25260a362690820a75b606c6415b2468c10b035d1ab26b6a906ef1bd0dd98377ae72ec5e14b000005116c83778de86ecc1baaba4a94c773b6dc837c6f4376306e532e7ceacd0c88e920ddd0dd98375bbca58e09cb6db906ef1bd0dd8c1b94cb9f471827c23ac28dc643e0bede1c4e8009e51b8c86417dbc389d001170d517c5065c680001230400009682c79200123042d529aad2b606d8aa9a),
  (0x12a194e6a561a84e66c297d48906c945123d9,0x68b7219f276e41bb1bd0dc00004e4306ef12a99ced9d6c0001121906e70dd41bbc1003e701306e5458069a6da41be37a1b8c1bb0c0942096c000114641b9c37506faf0400f8c04c1ba8506404cedc83763746e61bd1b48ba33dd3ad0a161d434040de9545f06fa28c0dc43a8d2485531a3744c87c17ffbc4ac1490aa6346e8990f82fff78918292154c68dd1321f05ffef1261e1ba837060dde1fef126aa04802009482c976736632a4a485531a374cc87c17ffbc49c101b6eca94e729d6d20dd8de86e00004a8460dd27a3ec7c3d2db2485531a3744c87c17ffbc498641bb1bd0dc60dd2a9ad1ca313ceb3e1ba837060ddc751a35b906f8de86e00002588c1bb4c00cb6cc9a00c6313d4d3fd2),
  (0xdd653e7f4f6623ce242f6c3736694c288,0x34d800022d0320df86ea0dcc7890009e2f0400f1601306ec4ea5cc25b6c837c6f43718373143bb9d9db6074adbee8d6a7452c40dfc1b940ddec2400f0a0128ea68000001350757882a9ad0000026608000051113fed7267a7ade64eb600008f8320dc00004d1e1ba8373c1003fd01b06ed4f5e9724228d3d933a019461ac9d34da41babc37506e306e9d613a4b6c06d8a1f370ce8009289935265b720df1ba3730dde5aba0566b9d0c7890009908940a54d006d7e2fa),
  (0x1c0d0a05359ae4f09b38add76ba511560b249,0x68db036437784960c58929c39acef0df1be3738375459d068e0b982832d5cf4efa90d00004450100004710131e900088a022ce4ca9f912111a18f120013d04206e22e8be0de614606e13932a7e44844d0a89802009c40b323f4aac5100862a498f09000a493004013781a623f4aac5100863a04c01004da0746d3b8b6dda84a2d6dab20df5c6f43700001321306e94fea70086094534e3b6906ec6f4373d84801e5c0260dd264da03b36b2407f6476e41be37a1b8f61200795009837798fea5fcd6937c4891db906f8de86e0000139306ea3fa97f35a480f7a47400c28c2c8b69017cc989a6d8f48004620641bab8de86e000013617b09003c7804c1bbcb36956d30e942a2d800022f0320dd8f09000a4f0dd41b98f120013217820078d0098376359ea9894c0128a71),
  (0x2448556f496f353c4970563b6e5cab318,0x1ac1a8acb9ac1958000099836f15a106eaebc37160de5405dd9a20ddf0de86edd83793b403c93c37a1b960ddda011c9d800004d84081bb3581b8b402313acab187d8a7dadb6db343db4eb89d6dc37160de435f949600001391206edb581b88a64200ce83c6c8acd0c3db80646a9ac3d4d959629beb0f400002889800005086dc9efc9d841b9f0dc583772add4899d378d9159a187af00b106ef86f4376b06e530e21025b03b05121499),
  (0x5b873b31293e357b819495546738821c8,0xd0c78480050842531536ed58f09000a6200000531d00000a082b501374e9581b6cff4e4ed82c7ef31b674065b120f5e95d461b6cff544e6c62c7ef31e6700002420b7c37506e2c1bc8fcbac4cc90000970a4c7b20012e1083c7e5e1d6740df158a187d9009e364566861f6403223e6a53600005674a8837e1bd0ddad83762b3fd193be1bd0dcb06ea3f2e0733b0837e1bd0ddb60dd47e4d0667d304e47e4ce366480004a5263d900094842e04d0b91e79d02c3a8),
  (0x3c0c9a302372acf8633bb70743b1b0d446619,0xdb6106f8de86e306e6b44044e96311d045162daa0935eaf28dc64320bede1cb8800b106ef1bd0dd9460dd2b09d4db65800005117946e321905f6f0e5bc005883778de86fa000014211837543edb2ef4e0c206efc1bb181b8a68f1be89f3ade51b8c86417dbc396b0016e86e0c1bae0bd1a1b4b6c620dde37a1bb306e554d26f4f0fe741206fe0dca06e3bf4ae7be96d8c41be37a1b8c1b94d3478defc79d6146e5190f8aff7872c60027946e5190c8aff7872c600257e22d24d33036e1200c0cb3349d768cda614ec5c652c3768f3ae1bf0df86eb0d0c281971a00002410263c9000904085c),
  (0x200a460271609c66cd24aa67b4d864b18e859,0x68c6f4370c1bb7656680eb423771bbc2841fe674540767556ccc21eaaeeeb6068755ad86319b931913a6146e321f05f6f0e61c004f28dc64320bede1cc38008b1ec68d18a1850caffc899326800004c4131e240026208000098408bb3370b7f1cb7ac7890009f0bca37190c82fb787302002a8837d71bd0dc95ec2400f17004c1ba5569375a379623b000013a16146e321f05f6f0e5fc00441bb78dd41bb1e09000ae2f0400f15004c1ba643b2ae592e5431db6f28dc64320bede1cbe8008837dc6f4372af6120078980260dd43b2ae4943cf31db6c28dc643e0bede1cbd8008837c6ea0dcc7824002b2f0400f11004c1bb243b2ae4943b431c7890009e2d481bf837281bbd84801e1e00987655c92874263b60837dc6ea0dc60dd5d9c1c2050de951),
  (0x887f366f2e943454301e3b2b212949698,0x34000013a131e24002742000049e042c3ab674c00005487563c1200159051e9816e9a80c8b163413a041bbc6f4376cc1bbdcb0bec467409c58abdc9a100009ca8c7990009cd100009140884d169dd00000486045cd65041b98b22e37060de6a10eea066cd5d0d499f71b8306eabb4624ecc62bd266dd1506ba56cc0ad568b7478de86e183770fb75b6106ef1bd0dd8c1b9554e7c89),
  (0x22f1dac5286b312ce56432377295b46f8,0x3435b2e34d642232a9641352e3edd792461168de552c861218971ffffc9220c227d496d9c83778de86f08b46f2a9643090c4b8ffffe4a460dca5ebe80433a6146e321f15f6f0e73c004f28dc64322bede1ce7800b4b28d32819a594d0000099098f120013210d17f35aa832db51b09d0b25457c19b2b86f1360a3eebc7ad802b795c36984864147fff8f5b004592a2bdcce8e41bbc6f4376cc1bbdeec5a6b19b2fcd2a2598c17bd7133d67441b8837106eb40a906f55969120dc6e000105601c6f8ddc3784160a92ca071486cc2e37000082900e37c6e706e00008be0294965038a469ca000025102196b453ea0e8044),
  (0x440a106e57e50f722519948569a179dcae9d9,0x14900000a62c7848005240000051868b78ba150b14c75842232a9641352e3edd792610362ddd2742cae1bc4d828fbaf1f0a00ade570da61219051fffe3e140115b14bf508b46c2a9643090f4b8ffffe4b1422d1bcaa590c24312e3ffff92c41b16ed93a185728c87c377073d60025729b098c1cf5800bcae5190c86ee0e7ac005ca80c20e7ac005a17d124a1168d8552c86121e971ffffc9583088caa5904d4b8fb75e4ac1845a37954b21848625c7ffff2560a111a964125c7d3a725608a344f5133a91434ba8d636622b2cba9ac64acc00004f86c486d6aa0d8b4c89d86f8ac50c3dd4011e0dd41bd8371b27128e0a706c8d0d3bcceb66c41bbc6f437660dca97cbc26b2d9a706e181b852f4f195d3b620dcf1bd0dc782007b680260de55b77fad779),
  (0x15432224bc078640a1ca9d41b0bc2d1484425c49a,0x37c37a1b960dce345babb398b65095cfd4e8d8552e46121f171ffff20a809a359a1a34c28dc643e2bede1d078009e51b8c86457dbc3a0f0013634ca066cd0000099098f120013210d7aad5432d4d5dd5b0ae1d0c243e0a3fffe40b016ad8570e66121f051ffff20580b56c2b8723090f828ffff902c05ad5b0ae198487c147fdfc816023a0905db66cae1d04d828edd79024056570e626c1476ebc81202b2b8721360a3b75e409012cae1bc4d828fbaf1f3600ade570da61219051fffe3e6c01595c31360a3b65e409012b94d84c60e814005d04826833a06a853406db0c60ed6304f40391275c37c6f8dce0dc9390d0d28ad0a0cd0fa2848d000012304000092c098f240024608d0fa2849a152514acb84cda3b2),
  (0x5e13cf2df1b16546cb1a21c728f48ce8d43d9,0x180000149490ab635c3998487c1479fffca4b66a58406613a0e86ec60dddf8a1f2cb6cc41bbc6f4376cc1b9552f65debd3a2cae1bc4d828fbaf1f8a00ade570da61219051fffe3f140116284d345406583fe092a498f09000a482960ff824e9851b8c87c57dbc3a290011d0dc183797e5dc932de51b8c86457dbc3a270016c41bbc6f4376cc1b9557191b34d3a514e28669351a0000246098f240024608000125046935342ba84acb14f754900000a22c78480052400000a62b62de92756c2b8743090f828ffff90840468b0cb9e256570e826c1476ebc83e0216570de26c147dd78fb10056f2b86d3090c828ffff1f6200b6c32e7096815ca6c26307432002b0cb9225abac13b1a2aead9),
  (0x2c41d2ed52f3f93cc3638e12a384b93062439,0x694000121040c68d16c24ce96550de26c5c7dd78fe90056f2a86d3090c8b8ffff1fd200910100457016d32f4d2a2508486552e626c5c7dbaf2542cb0d5f725490000053131e120014c442432a9731362e3edd79261a2c357dc9d1531e120014442e1ac3c4ca60490caa5cc4d8b8fedd7949130249832bd4b989b171fffaf29216ca1497529d11ab615c3918487c147fffe44d0102e189a60ca356c2b8723090f828ffffc8960294000129309b650822454e9851b8c87c57dbc3a450013ca37190c8afb78748a002349a8d19545065e2c34d000004c8400004cc163c48004c842c257b496aa0658d0ec0ccef4000027c220dde37a1bb660ddeec9d40a7e9dd0dc306eec9d4054a9d1942e3865126b156cccb7e98e032),
  (0x44d47a40663c627d5a7ad45957b56fa38,0x3306ead37b839e08474c28dc643e2bede1d398009e51b8c86457dbc3a730013bff461234c6e00008b0e37c6ee0dca08776664d2a019afefedda52a48c7848005241465fdfdbb4a7580d629716427cb666d437363460d79c015e831d106e20dc41b8000415806b05906eb86842b86f8df1b9c1b820ab1a651140000978244040119c04cd48a6800004c8400004f858f12001321000025a0910100465013454ed6ab280002560818d6807527463c1200159068fd4412cc5aa6146e8190f92ffef117c065000049c10347ea161675a8000125048808022e80b699ba698109346c2a9733090f8b8ffffe48c16d86afc92),
  (0x4ea2424538e317564563d7513e37273a8,0x1a156500002430272b1b52400002842c784800524000090408000014a1a37a35000025e0869756c6bc1b8606e14f8376d99839667b72742caa1bc4d8b8fbaf1e21002b7954369848645c7fff8f108011569550d3dedd0573631183a87001345ab1e09000acb41a7a9bb041b98de86e306e57660e927494c28dca321f05fef0ea04004f28dca321905fef0ea04004b06a6800004f1630ba13c2e4a68b1b4d252880d9c032dd9eb99053a631b7f7d34360db9085dd32),
  (0x7318c7151571007ee06f930e4462662cde8d9,0x16570de26c147dd78f258012dc378a0a3ce9c792c00ead6ed08ce39088e88cf00004f84d631311dd452d6ae5d04cd2839c2b94643e1bb83aaf0012b94d84c60eabc005e5728c8643770755e002e540610755e002d6ed06d31e208e81be6b1430f218013c6c9acd0c3c86007d11d7a0fa5a1564cb1673983f3ab224689376dc8c70ae5190f86ee0ea9c004f2b9464321bb83aa70010b22468839e054c746146e321f15f6f0ea94004f28dc64322bede1d5280099f3fb67fd269500cf6189759b441152463c24002920a3ac312eb368823a01df8d07fe9261316b197307f60bad41fa8d95c3a09b051dbaf217c02595c3909b051dbaf217c023595c31360a3b65e42f804ae53613183a9b00172c904ebef90cc171d385c6e00008cc0e37c6ee1ba0b1a000048a05c5c6e00008c40e37c6e706e2c),
  (0x36555933c8a23b345b42e38a9785b0808,0x346ab0584aee92e3260000a4b058fcbd44ce8de37a1b860dddfa65c6cb6094bdb3b834e8c28dc643e2bede1d668009e51b8c86457dbc3acd0010f26a69971b800023280e37c6e706e000027c250e21625a54063bfff024674079e0f6fb3a71e09000acb40f3c1dd6e74e18c4da1c39929df3a30a3728c87c17fbc3ac10013ca3728c86417fbc3ac10012e20ba0acb69a4a2f65a4802abe80086b5d9d9a2a8b9d8cb00004e4191786e00008ae03c37e1b91d29a18f09000a10c67800026e0897953074ac7848005318cf00004d4100000531d00000a50c5522dd4ce517b1d240155fc0042562dc86c09),
  (0xa678514e77894e4a9548d8875da680898,0x1a4ac7824002b20000269024a3010049d01659364aeb5000013381251808024d809a78dee846460000ae2d490e8271bd0dc18374fee275d98cb00004c20490040125405179e33ba2b9b188c1d75800a51808024980b4f0fdc7824002b2d0d490dc2755637a1b84fee272d9b795c36984864147fff8f3d801093a1399fb4edb6c6d4b3a1399dd4e928c28dca321f05fef0eb84004f28dca321905fef0eb84004583553163c12001598cf00004cc16aa4bd2feda2319e0000988269ec54784d246f9ac50c3ce2004f1b26b3430f388016b12ab93a54d800009d0928c040120404db11cb5493719600009b092008025f026b59fe649),
  (0x3b1e1f8ef19c2c86e5178e060956cc05cf229,0x35b6c41b9c1bd0dd99837798915212db620dce0dd41bb3306ec505223999d6b7954369848641c7fff8f53801106edc1bd0ddb7b09003d4e004c1bbd4aa8d6b2a86f1360e3eebc7a940088376e0dd41bb6f0400f52801306ec7ab7e9adb61209eee4b6b7954369848641c7fff8f50801d106edc1bd0ddb7b09003d42004c1ba8fc3078cec6d988adaeeb86a9d6b2a86f1360e3eebc7a740088376e0dd41b9e0801e9d00260dcad69469b6054dc9b4d301b6186c2912db04e4fd2a49da1ba180b437a1bb943003aff0014fbf8c990690dc86e4372e05000082080220ddc1003afd0014d80e57960c8443486e43721b8000225402000103f006305906ee0801d7d800ada2d738e764c511b19600009b40b42e3700004498071be3770dfa1604ce70a54682a10713632c000135810000135817171b80002244038df1b9c1b800009ec093cf0c7e3020ac3122),
  (0x241506e952d26c807c5eae5a678b3950b6f39,0x6b6d98c3bc19d3bce96db6db66dbf193b5b637ceb6c0d8c81ac48d12800023c220ddb837a1bb306ef5035cd83269b000013c5826532d358a53440001161d106edc1bd0dd9837580ad6bb75e7030acb4f79670047400008e2dc1bd0dd983750ea4eb0e935b6c41bb706f4376d794c862c58228983729bd24ce2d7e5b6c41bb706f4376daf2990c58b0464c1bd0af49338b5f9d59543789b071f75e3d6e0056f2a86d3090c838ffff1eb70022e1bcac792001290441bc8ae0dc306ef1a491832bd4b889b071ffebc9382103724832a9711360e3edd79270741ba4832a9711360e3edd792a1181b8a653759400012616c131e676a88ca0000910b6692d967c4edb620dc00009082e0de86ed241954b889b071f6ebc9082306ef32476c759),
  (0x3d5051ce14387e03673a98576bc198a0f8999,0x1aa8000026c2254802009140b243d3d5252428d8d52e66121f071ffffc90c0a53490a36354b898487c1c7ffffca629c00009908db6d243275b08373837a1b800012905983749894d492db692146c6a9713090f838ffffe49c1106e706f43718374a8291fd6cf492c286207808e725850c40f010569a9ad09bb569ad5490a36354b898487c1c7ffff244220ddc1bd0dd80001210598376988ea012db692146c6a9713090f838ffffe4b8441bb837a1ba4851b1aa5c4c243e0e39fffe524000096260dd8a0a41c133adb08373837a1bb306e958ee43f32db706f4376183734c1c66b94eb106e92146c6a9713090f838ffffe4885b837060dda9a8d6c41bb837a1b80000962d794c862c5823e0983769dc7f4d00630f8bda25ba07c5ed13ac000119058837706f43718372a4751ad2428d8d52e26121f071ffffc962c074d71b4),
  (0x6228c9c6d841f8947c292f4f0be3b874c5a29,0x6d883763c2400292e0dd41b98f09000a62306e697992cf6dce9b620ddc1ba83731e1200144460dcd2ed01f90f2db6d82ca1079c8c5d4475b2a9037781b940dc5ab894e7a5b000044c1106e0000149706ea0dd8f12001361782007c0c00983769a5e64ab74f3a6d883755c1ba837306e697680e4c796db0365083ce4570a23a6d8837706f437306e40929b9245045b6db0fdcca3af85dd098eb6000089088371c1ba837782007be40098372a7ea4d65934db0837706f437183761d5716bfb4b600008a220dc706ea0df5e0801ef500260dd55aed9f26f9db106e706f4371837a164c85ff41f3bb0a170d0103791421741ba428c0dc636952428d8d52e26121f071ffffc91c08837490a36354b898487c1c7ffff25e0a4851b1aa5c4c243e0e3ffff92705c1b8306ee794),
  (0x3e8a080673017c822e4b35cde3c283be4a779,0x13a600002b3a0000009c82abc54e0409d109f87dd9dbd6c12709eb2799dc600011a816084ab2bc3c0473adb9c0002368080fafb10625b7b3800046b0102caa4362676d982a5fd8e45853a0328c1b25a69b2a9037781b940ddec2400f8d8012ea36625b00004520441b80000525c1ba8373c1003e32004c1bb541209a8674db106ee0dd41b8c1baa25ae6596d810b5b7dcce14e863c48004ec158a052a69b63d200110815441bb837a1b800009c834af612007c44009837687e2fad800023e0883700000a4b837506ec7890009b82c7848005185e0801f0f00260ddaa9cb9e4e9b620dd5706f437128c1b87583f92),
  (0x6a8a45c2a3c911b67616ba20ee54b10112aa9,0x36db1e90008b60220ddb837a1bb3d84801f4b00260dde1ea894633a0250789fad00dd3f9d2274d2ba30b99d820dce0de86e0000149381daef114e8083750dcb6bf5094e85235382230aceb6c7a4002278088373837a1b8b06ef1096f3399db106e706ea0dc583761a5afff91a7402428c29a9a6d8f480044901106eab837a1b800004d85ec2400f9c801306ef2fd075b000044701106ec784800525c1ba83731e24002642f0400f9b801306ec74e5f9274d8000222808837706ea0dcc7890009e2f0400f9a801306ec4ea5cc25b63d200110c07441bb837a1b8c1b98a1ddcecedb60a95b7dd1ad4eb600008f20220ddc1bd0dc6298377a47535b00004770165106ee0de86e000013104c1ba8417a),
  (0xe43544a5b67acf6bc9a59a8febb787498,0x1a30a3728c87c57fbc3bd50013ca3728c86457fbc3bd50010ecb3aa6658196da6b7ac69ddc15881419469cd0d00004750100004578058f4800475010b4e1507646863c48004ea04206e90b50ba0dd105181b8839f7b7b49a1532800004cf019158244d0c425795240000142163c24002920000133404000028e0d0244d0c42579d0d40000265808374c73f9e3045b0000452807441b9c1bd0dc00002888c1bd0b0f8c7a9b82431d8000228c0220ddc1bd0dc306e607a21e4c3e4aa8ec64c000146165041b9c1bd0dd374c737691c45a18f048005716a00000a508374c737691c475b63d200118c0441b9c1bd0dd53d84801f5300260dde187c63d3d56f98ed88373837506e3c1003ea2004c1bb14161cbc6c948d51db106e3837506e1837a224a04ada2fbc63a33024a05154ba2462),
  (0x3acb488dd2ca3c6835830d46649240ecee859,0x2842d106fc37a1b95306ea4a8e94b3acaa1bc4d838fbaf1f89002b7954369848641c7fff8fc48010ae6c223077e6002eed67af3e99d099e85925474199c28dca321f15fef0efbc004f28dca321915fef0efbc004592a3a8ace800004c84cd50b6237ee4a7899800005243a45614310da0158fdc978ce8cc5c757d5996066b6ed0361a74d61472321f15ddbc433804d79472321915ddbc4338041ca2b0a1886700de2ff4d0d8364367ac96304d1a2e8119d010377837d06e15d468106ee1bd0dce195a6855a8637e34912a498f09000a4800005110e3ec7abb3ac28e8643e2bbb78859008687659ec532),
  (0x1e0db2b4e532ccb1e0c32a0731da670983014cc2a,0x1a000009b8263c48004dc10b0d91b25b558f120013505a20df5e1bd0de95ec2400fd480161ba547ea1e0677ac20dd5e1bd0dccaf612007e9c00b0dd5b6e777353b00001310420dd8f0480056786ea0dc782007e9400b0dd92db7419de9db0837de1ba83731e09000ae2f0400fd180161bca5b6e7765d3bd6106fc37506e63c12001545e0801fa1002c3778162c9594e760837e1bd0ddb61baad1c1f6d2504758f120013212a9037381b940ddec2400fce80136db9dd714ed841bef0dd41bb782007e6c00b0ddab02c666397cec0837de1ba83730dd6058b256079db041bf0de86e61b9ad1bc7c7a40475851ccc87c5776f1001005ac28e4643e2bbb788008026146e321f15f6f0effc004a37b62b5470fca80135851990f8aee5e2002008df158a187e5400b585190c87c5776f10010069c246babf726878a12751ae280dd98c69a000026a08a51a231dc4a8c2d106ec7824002b3c37a1b8000129075306f0525473699),
  (0x16c28ac7918108c45a4a8d07d0c3a8d8b2319,0xd0592a3306cd9543789b071f75e3f920056f2a86d3090c838ffff1fc9002000012b0564a8cc0b3a15000002520b2c46fc49524c7848005240000127068b11bf127402e3ab728cb6336d56ca547e1a9d15ca6ca63070290009f42fd345494000012e16588d0292a48000053163c240029200000950d162340a4e8a85c72fbc59618db0d94a4171d3a2caa1bc4d838fbaf1fb5002b7954369848641c7fff8fda8010000096371cbeef65840dcfc1b940df4606e2ca520b869cc176976e04de742b9b088c1c06400257b51a48a065dfbf4),
  (0xb98890b4640dc610f842194421046934c9c30477a,0xd79474321925ddbc415c016bca39990c92eede20ae00b5e51c4c8649776f1057005af28e064324bbb7882b8027946d321925bb787fac00bca3728c86497fbc382a8005e364966861feb002d79464321925ddbc415c01a95fce45c4888b42a1037381bb40ddec2400ff48010364b5b016d2d1289d1b21bf0dd41b8c1b8202da12db01d2232767b3a6f521bf0dd41b8c1b83fe34d6db0365a13c9acb6cd8196fe483c269d6d90df86ea0dc306e2040d126b6d817eb836458a5b6d81e5f4d175439de1bf0df86e706f782b52170486942b0dd4e440081f802c3761b800023680820b60dc48c5273548d12400024302316401004be05be1758ef8c7844d124000241024a000013106401004ba05e958c5bae814a516aa000009782c579b5f352609c3271),
  (0x7f3acbea16e249c253190cc7481614b568b99,0x6b65bcaa1b4c24320e3fffc78160024377c37506e6f61200781600260dde6155b2caa1bc4d838fbaf1e0480090ddf0dd41b9bc1003c09001306ec53f4b74d90df86ea0dc6298374eca6b5e53218162c14b04081b800009882cbe0dc3b2b400002920b6a90df86ea0dc000014217b09003c03001306f31296776c86fbc37506e78200780200260dcd3c4449d00000a282d90df86ea0dc00001445af2990c162c1361306e25599a4ca980001430490584c3d9d6db01f4d9f6b6f5816dfb8c4edb01725563d133a18f120013504206ea29c0dda06e54d4d5495b21b800009983c37506e657b09003fe6004c1bbc29ab1e120014963c2400298b643763c48004c41e1ba83731e12001421782007fc4009837619f41bad90dd8f120013e170dd41b98f09000a62306f0305835496c437000013a1e1ba8373d84801fed00260dc5761789),
  (0x370d0c86c2e17cbb45273eae2d8598f0fc649,0x109b00009b0e80000298a2e3bea4e8107954c722cfc37e1bf0dce0dc37f201bc34e82b94d9cc60e11e00143c40bc970df86fc37383719534516ce82b9b088c1c22c0025cdb34d386fc37e1b9c1b8c242a4946980002624028d1af2990cd62c1312018d18fd20013120146857b4c866b16098900a334345ff7afe74e1bf0df86ee0dc93a8d422c00027434a6290df86ea0dc6572c826a5476ebc84280250a60dd8b45dd3508b00009b0800009b080000988243763c48004c41e1ba837195cb209a951dbaf2106008000098c098374fca2525af2990c0b160a2c08c7824002b21037000013081df06e213eb8fb3bd63c240028902156bca64302c582890284a5bcb1b8a76c09566356660e71e1200142810000050a05696f36e5a9d321bbe1ba8370c1bab25d524),
  (0xd45b210d32149b3a03f19039158bd81d4e34459a,0x2cc780a1bdd11c7824002b2d0c665a95e9f3b6886eab837a1b8c1bc0d98f01ba88c236f2a86d3090c8b8ffff1e228008437d706f4371197e09a94b04c76d90dce0de86e1837818cbec5e57a7063a3615cb998487c947fffc8568023477cda1699346146e5190f92ff7870a90009e51b9464324bfde1c2a400277187bd5934540cfcd5b1ec2952463c24002921f30a0f8151ce80fc0a5b9aabcb4ab1b634925121150cf31d2346f2a9713090c838ffffc8c202c6db31281057c3b228c1954ba09b071edd7917c04832a9731360e3dbaf22f808832a9711360e3dbaf22f80acaa1bc4d838fbaf1e19800b106552c4d838f6cbc8be02dba0de1e7a5dcf31d1a3615cb218487a547fffc84e80232b9641352a3b75e42740168de572c861218951ffff213a008e2963611600013e1e561ba9c880109b00586ec37000012506c1b85129a109b00009d0894d876dba),
  (0x1e976dc385023556c41f0e07a344922c5e329,0x1396c1ad25257899d186e61bb0dc4b60dc5aafa6932346c2a9703090f8b8ffffe4ae06641954b809b171f6ebc95c0cc8d1bcaa5c0c24322e3ffff92b810ad582325ad81be3d907433a4a37b54b81848638e3ffd94e40582de5c46dc53a6920caa5c04d8b8fb75e4a205858e2d224d34946f6a9703090c71c7ffb29a80bd42770a010565a6928ded52e061218e38fff6533016000014442dda3b6ead39819b19c1c6bd1ce998bc14ed74e96c0cb8c9c741fbe74514e28673a534000013304c7890009982000026a0878b41ac7824002a8840df55d06e4a30370b6a0813a8c494f74766baf1253cec59),
  (0x6bd9d1d64bab59e44c45154485d3134ad3689,0x346c2b9743090f928ffff90f7004d0000136124010049b01440ffd6572e826c9476ebc87a8022cae1bc4d928fbaf1e44800ade570da61219251fffe3c8900124010049901d881fbad05729b298c1c3c400290040125c05e079ea11180005676338258f97c90050d8048ce0997810050d80670000268c6704b5e59190cfb360a1b0092f6cf63264468d8552e66121f071ffffc92603220caa5cc4d838fb75e49301911a37954b99848641c7ffff249808164a510e33a30a3728c87c97fbc38758004f28dca321925fef0e1d60011148a6861bc4922a9ed1ba064312bffef13d60161bb0dc00004d6075b06e1182b5b400200a22d8922f5135ca6d263070e5000a8004014987da9300ce80a800009120262346649b340310274010377837d06e31cd187650ddc37a1bb0dce1cd76a5fbce92b0a37190f82fb7870db0009e51b8c86417dbc386d8004341a9a25837a970138e3bd1940a014946f6a9703090c71c7ffb28140291a970138e29d1940a012401004be04b788e5a960dea5c04e38ef46501805251bdaa5c0c2431c71ffeca0300a46a5c04e38a74650180749004012e813db4b889),
  (0x4fb9ed27e1a2506662180d58ad96f2e942f59,0x449268d8572e66121f051ffffe4e4cad1f96afd9d2cae1bc4d828fbaf1e54800ade570da61219051fffe3ca90010ba5de9a1319116570e626c147f6ebca222632231657b8731360a3fff5e511263222cae1cc4d828fedd794214e848fc12a48000053163c240029209ac9495e4675982df7e238cb263222cae1cc4d828fedd79494db6cb9527a74d84befbfc5963c120015934aa65b65c9fe53cc098a1643f399e04c1ff46f9d21b90dc86e106ee0801c404002a7220040060054ea4d5090690dc86e4378205483770400e1fe0015391002001002f49630baa43686e00008bf00d0de86f182a8371b96251d32321fe009a92c617548d11611600013081085e1bf0df86e706fd0a766cf6ac4b934575000013e124010049f012564455faea4688454900000a22c78480052400004e84900401274040000298c460bb1960d1031),
  (0x7fde9c438200fc74712ea0460c94798c4e649,0x1a2caa1bc4d8b8fbaf1e65800ade550da61219171fffe3ccb0010b6240c77a3cb7ab7954369848645c7fff8f324005e51b9464320bfde1c4cc00220dde3746e6f61200799200260ddeab213fafba411d9851b94643e0bfde1c4c400220ddbc6f4373306e590d98c79f5a98c7598b0690bb5e9340d43adb7c6017cb4dd0749fe4c5e08e6c7e25cecc9a63a0906ef06ea0dc3dcff5c7e2c26286ec6e8dd1511caf0d9a898e9c3753910020303c37e1b8000406056344bca065a453508a9cd100278c22a7344009d0c22c53dcf500278826d124f5a0000134400004d858f120013440b67fba278454e68801321605907ec08ceb505d2f74d68454e6880134407d848fd12),
  (0x181ddb701309d48694b79d8a88b392b89ac09,0x1a016fe1f2e65b094c644ad814315e16cbb3b8bfea75851b94643e0bfde1c5440027946e5190c82ff78715100087860f468c372154f68dd1321895aff789a8802c3761b8000205100222d83707fe3b759340659802009f0b61ff8edd65a00000a10cc01004e862fb03fe669d2a0c6cbb6e50bef3b71be37c6e000101c05b83715c5a3eb081223851b8c87c57dbc38a28004a37362ba8e1c514002f28dc64322bede1c5140021ba2b2861c5140026b7873148dbc4742b94d9cc60e28600122ea17bb952d820dc35ee1b85d6fce11d08b8df1be37000087c0b837284851eef49a2a4a000027c20cb185f7ae8ca115240000298b1e1200149000013a10a2a30bef5d19423a2ac2b0102b71167262d8c41bbc6e8dcd794c86058b0524c1b955d2346b6d6a0e51),
  (0x5099c446714928842235120925d829e146d89,0xa22213539a2004dc1d4c80004dc100000a10c68ae000024302000004d4162d5a0dd00ac5eab600004bc1000002620b56ad2eeea0ca457ab41440000a226c5597da2000052517374f274078c2bad800012504000009e2db6d485274241b941b81fa34c4a1bb86e8dcdc589eb33a15ca6c2630715f00095ed4d129ac28c8643d2b2ede254235e5190c862565dbc4a8432256050c4a84c2620c9692400024c2000014c55657afbd2cceb0a3a190f92cbb7891082480004885acbf88c259e925814312c40df258a1879da00278d9259a1879da002abf872c19),
  (0x143b0bc589192d9aee291ccc8853e2111c989,0x6816c2ac84d9543789b171f75e3d290015bcaa1b4c24322e3fffc7a52002356c28724d736311838c880045b074f13a2a4a00004be0472b149d508a9c68801498454e34400a6308b14f71ea005261153b4400974088454e34400a50d189d7454000096c082a37cd6dc22a71a20052508a9da2004b204422a71a2005085eb60c28274595c3789b051f75e3d1d0015bcae1b4c24320a3fffc7a3a00235544e3a94d8000159d00360b1d2766c41bbc6e8dcd9837798c53ed4ce82b94d84c60e30200129d76d639200012781d5672804013c66d60622271a536000056660080268cb4629a6f67a496050c49604334e50080272c9f4d227611539a2004ec1b1586e61bb0dd60dc1014dd4426a7344009c829900009c82cad87a7b792),
  (0x29174f65024920ce9b6ebae3f05611f0bc309,0x19833bfbaa58107202738e9c3770df86e3a7f3912579340ae536131838d880051a7f39125796aa6c0d94b55cb701e88ec0db0470fe420f40c7d60901b423c21c80c7081b98606e2c42b36ec6523a8ed0dd1ba374e05283772860071a7000aa4029e0d106e20dc41ba9c880104a01483770400e34a00153910020a7002d86c22a76880124c05305c6ea722004118071be37000082300f0dc0815278d8454ed1002488080001244071ba9c880104201c6f8dc00020840290ae0dc000097e0279b08a9c688014c7561ba9c880105080161bb0dc000097a020001050801116c1b8694d8000159d10a29c68801445410000a23400200a70b67056659369088c263025000802943353677415ca6c263071990008af6ad543562d2f6d),
  (0x3d870a0e019ccc76ec1e17cc26242148b0849,0xd0e72595c3209a951eb75e4d1606714d89b23ba61b986ec372c1b841a9ad4c28dc643e2bede1c73c0027946e321915f6f0e39e0010cf4fb225a06bc7d1877665ac2c0c87ccd9b84c8492c1b3244613214b5e58190c99b3709909309902109909f027e59c8fce8cd90f5819f3b2d30a3728c87c17fbc38e38004f28dca321905fef0e38e00116fdc6928e9cc3365ffffd9c79d04561b986ec37b06e1515e9a1289900009f09b15812b932a626a6400027428bf71962ea63230000567786ee1bf0dc39778d3812e7081b98606e2fe47e7169d0264000278a37277782528c8c000159de1bb86fc370e5ffff9ff39),
  (0x129a2285f478dca8341e9e57acfc79505a4f9,0x446a0a6766b94da4c60e3e60014bed2de46751930000518595851b94643e0bfde1c7c40027946e5190c82ff7871f100091016e64b5500000a10b606c8bfd718ce448caa5cc4d8b8f9baf26c2c12ca03b6629f58258c0241fd3840dcfc1b8b9ceb94c5f3a66114e2fd5658c4b5f8eb8fb7f9d3171bb1be37000086300842b8371e6d2986e49354f28dd1321895b7fbc52340161bb0dcb06e1b5530a37190f8afb7871df0009e51b8c86457dbc38ef8004360ac253a356c2b8643090f4a8fdfffcacc253a2cae1904d4a8fd6ebcacc253a356f2b8643090c4a8fdfffcac800009d820c91cdd157440000a62c6c490add8356e57244e73200013c42bd8c6d89),
  (0x3489048b867439b5ce3f1f92c8d46979cc4e9,0x6625184d4e7a2005674af081f6746c55dc67c02e92067486e43721b920ddc100390780054e4400844400b0b81a3632c00013581585c6ec6f8dc000201a00960bc3740de7c57c64d8cb00004d20400004d204c5c6ec6f8dc0002016008000099202e0dc78a31dd70dca32300005677561ba9c880108580161bb0dc4b60dc2334451584a119d30000159d2549c5ab615c3218487a547ffffca70ca938acae1904d4a8fedd794e1952716ade570c861218951fffff29c26a2d5b3f93106d0c6b9b188c1c8140022c7ad2b099010e51ae536131839018004ad5b3f928c3b0c632300005675500000508462356cfe45f14e31d31e09000ac80000531123d677a56219a28c6460000ace80000288891eb3bd0c026554760db6a656120d6e0218f471d186e42a9ed1ba264312b5fef13fb00586ec3712d83709e3fb02dbf88b42a6ca6b9950be92731),
  (0x8f6663f17a52d1474347890563173d288e399,0x1b19d000051184e5153bd100288ab8dd4e440081a8038df1b800040d40191786fcb014b5467400014984e5153bd100292000014994e1153bd1002938dd4e44008198038df1b800040cc0100000a383c3700000a50d052d775186e49354f28dd1321895b7fbc53740161bb292257b470321895bbb7898cc0082a36d42450000acee37539100205e00e37c6e000102f00400002860b83700000a10848a8589db0a37190f8afb78722d000b0a3728c87c17fbc3916800486e63746ef0400f70c00586e547f60aa15a74c6ea7220040ac01c6f8dc0002056009c1baa1aaa044b2b9b388c1c8a4002cc437c6e8dcc37617f8c620ceca309a9de88014c61250000a6329c22a77a200531d786ea72200409c01e1bf0dc000204e0081623a9461453bd10028890a28000511d2fa31a293e016b5133a00cb42a44b01fa2ec0b5b3b28c26a77a2005118494000288ca708a9de8801445561b986ec370202a5184d437112bf4e18a4c2432256a14314994e1150dc44afd386292322560143149e1bb86fc37048a0dd1c3770df86e0763f5a541ac7d1d70c9),
  (0x18a35e8bf26948ea1b0b986e32b5953848e09,0xcd817cba5da4e810df570dd1bb585321e162c141050cb4ea5184d4e7a2005661228000566538454e7a200567786ee1bf8370c5620076737946e5190c82ff78724f0008206e7037d06e35e04e1294eb6df0dde0dc48581a4b6d986eb06e27b25a2ba9d0422a7688012d81000012d81027568b82758a07dba0c7848005385ca70a113bda8cd400015984e51539e880159d94e11539e880159c6ea72200410401c6f8dc0002082008000050a0786fad044ef6e8c37249aa7946e8990c4adbfde29d600b0dd86ea92257b470321895bbb7899040081fcf9c9c6ea7220040f401c6f8dc000207a009c1be823ad9786765184d4e7a200551848a0001546538454e7a2005515786ea7220040ec01e1bf0dc00020760080397849efbfcfbd9c28dca321f05fef0e46e0013ca3728c86417fbc391b800462ceb8059),
  (0x4c99be287b882a2491be2017998be37e8,0x43763746e52db12df94e821153b440094a02000025280c4292ac46c96a1153b440094602d0000251808000051e04000029888d92dd5c85c3789a0010051606800401494d4b630bd9d3a08454ed10024e808000093a020170c525a2e02e18a4f832fb7ece832c22a76880125c04000049701185d1563a84308a9da2004950168000125404000028102000014b047d2ad940589d89b400200a48a0010052c1a0010051414d501b909d08454ed10024680894000091a032285c9528c26a73d1002b309140002b329c22a73d1002b3a081bf0df41b89c961beb1ba376b0a643c2c5828a09a238d),
  (0x349a0c6ad813fe88b7752f174d053175d48d9,0x6e2f45e000cbea00144ec372c03485e42f52600544f42fa1b9603485f8bd17c4e00ac376179606a37d20546e8de3c05a1bb9430039478007220152783486e43721ba9c880108d004000219c0220ddc100394680054e4400863c00a5f0d46e00010ca0146e8dc000211600fa0aa0ddca1801ca2c00200010c680139651a43721b90dd4e440084480200010c6018454ed10025d80c83770400e512001539100218b002da14e9a0c78480050604206ea28c2f0df41b8a0b60dc60176a4b1e09000aa308a9da2004b701d54000096e020000140c079562e2d37959c7824002b308a9da2004b501d000012d4069461f677b0698454ed10025980e92800012cc04000029f02187d9deb5a63350000566139454e7a200567486e63746e30de090db140526e7d043763746ed794c86058b0536049c85561b5c71186ec6e8dc950176a542ed18c372bda32190c4ac2ede28a0f0dd1bb5e53218162c14b81286d8a00aaf308a9da2004a901d000012a40421f677a469),
  (0x22bc8b8efea7,0x350f909c86f1718001a87e6f278f8c001b8dc86f8df86eb000d44e89c85e4377db001533001b89c0053ec800389f86e3003717a2f44f7dc00ac37617a6600)]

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
  let block := rowBlocks[i/16]?.getD (0,0)
  let bits := finiteRowWord block (i%16)
  decodeSubsetRow 21 i (bases[k]?.getD 0) bits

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

private def rowBlocks : Array (ℕ × ℕ) := #[
  (0x973138df5638b5624862893a347d69588,0x69b107e4a20dec1f800009f0cc0fcc1ba8431ad83576a703a4c81fe884fa84ececc41f8000052441bb5c63a561ab0264360fe607e60de0296eee8869d6db907e060fdd9f56104a40ff44aa3d6467620fc41bb5c63a561ab027360fe607e60dda6551aff33a6c101fd2a40dcb01fac0dd6687103f6ab03f76b857a480fc00001444301feab41bb6103f2837381fd0bce0df85e72aaaf299d00407fdfa30e4a41f84aa63e3674d90fc86fc3f217d83f61be2f8a8569adb743f10dc61fe376f7f64b12db6cc87e18fdd12a9fbc99),
  (0xb6897f698b3864795d4d50585c5847788,0xa22d883f000025c220df5607e303f306e558cce09393e7620fc41bac0fc607e60dcd98fdbff3cc23a0101f9206e580fcb0373bb28422b3cb440fd8b03f866b3594449dea63a6c41f841bac0fc303f306eb4f2933c329340185ce92191ca101fb607ecda93cfb288f45475b107e20dd607e303f306e8b4b0091adb907e0c1fb63e6f7255a4d6db30dd776463f84796d99872d726d12991488e8837106e1037081fba8a06883f107e103f081f92d4506883f107f103f881faaa286960fec1fec0fcaa28d3620fc41bd83f116607e60ddc9514),
  (0xbf6d678457d1c845274c3bb4516a4c6f8,0x94d8000159d6c41f800009f08837581f8c0fcc1b8969c593b743f6437187f8dd761f2c0d6a9d00407e90372c07eb03710893529b00002b3a0203f240dd301f8a4d2c139103f0b03f859dcaf5d0a74620fc00004d1106ed718e958d5812105607e303f306f0108035b107e000027220ddae31d2b1ab025c2b03f181f9837a08401badb907e060fdd5a14d0351173b5b7b20fc0c1fc96b9793b6cc0db8c5e93674d883f106ed718e958d581245607e303f306e21f5fc4b6907e060fdf21efefeb3a0203f515206ed80fd606e95146b6881fa95607eeaa8a6b6d4901f800004d84301fd8b75a),
  (0x4d8b6a5dbd8b6f93934f728d2bb5846a8,0xd981b6321c1f69f6318e841f90fc86f60fc607e60dd72dd10b1dc8d3720fc183f6dc1356b5fd2231340207fa8a1eced2422e8d45b103f481f840dcb01f80000511581b840156a493e227b718407e52454408614948717feabec46f2d23a6d20fc183f76c3efa06ac5ddb8b6c43f481fa40fc903f353cd40d55a15345b8ed841fc40fe207f103f288dcf1c9968624491d107e20fe207e881fa61ad883f106eb03f385181f983772c6b620fe45106eb03f000024502303f306eb3414a628b854a6c0000ace8080ff5481b9603f00000a082b03712a6f75b107e106eaac0fc303f306f312d3c927620fc20dcb03f183710ff5b219),
  (0x678e6b37493f6d70bd747668948e6a968,0x1ad887e43f481f9207e2ae1356b6107e20fe207e881f8f80c000525d765a09d6c20fc41fc40fe207e6fcbb325b3037467abcc674dc83f0307eedaf3e9a0081fea22377a4b621f90fd207e481f9a9c62ef6b3b083f107f103f881f9440dab2ed3a083f21f90ddae31d2b1ab0248d83f181f983718ea07db2c43f10dc30ff1bbe271f3331ccb11d440fd207fca10372c07eb0374a8a35887e903f481f9207e6af5d3d35841fc40fe207e881f8f8180009a2e09fb64b66e207e9467c00014f405607ee91a0bfd19d6107f103f881fc40fcee0d689358881fa519be1f00014e407607ee97e222832),
  (0x9e4b486b4e56b0888ebd90abaeae74978,0x1b0207f20dc301f8478d8039da55f3ca8ca98270e90bec1b8c0fd85e700d217d837306ec2f380d21b90dc41b8837107e440aa781a43f21f883f083f07b06960fec1f920bb03f308a1a11486e437906e000088e0320de41f800078b00a8451a9200012e1107e20fc207e081f83faaf69b24000254221f90fd207e481f8aa446cd09490000930883f107f103f440fc83e72d8000a4b453644f67524000244220fc41fc40fd103f363a3256cb643f3707e8dcc1f90bf6c1fb0df17b93199a09de9cec207e6c0ff441bdc0fc417d837e17a598f84429bc23b21f9b83f46e60fc85f60fd86f8bd232ff01396b298e841f90fc86f60fe45181f983772c6841f90fd9486f60fc00009382303f306ea994),
  (0x2d158ba3427168bebe522ee18c347950c4909,0x1b7103f1607ef776b412ed4e8db481f9607e518f42c49a36c101f98603f166d9d832d80e96f87a3a9d6b07f60dec1bca946834d8207e103f07b25e75d90d36583fb07e67e4bb2247391a583f081f8837107e20bec1bd2cc0fd85e547e786a5e0226b2207e906faac0fdcc0fcc1bc654051d877eda317a440fd20dc0000288ac0fdcc0fcc1bce5576d6fe94b851dadaf895400526c1f840fc41b883f105f60de607e60dd85eb29033697eb61fac991d6ec1f840fc41f882fb06f303f306ec2f2754bd627838f945b120dd607ee607e60ddd366d3429e3c4d9c74db1b57cf9eddd90f831359b36db845113497703ef2a2d9841fd83fd181f983727fa57cc905d4d171),
  (0xdf9ef57a6182959e7b6b54511a2d82ae8,0xa49103f906f3898e95c5581261b07f340034301981f98378eb66ff13a440fd5906f60fe500004886607e60dec4959094a6d898e95f1560524881fc8379c4c74ae2ac096360fe607e60dec952950674440fe41bd83f981f9837b9045a932b07f60fd8b07eb30ba54ba1ce840fc41f8837082fb06f303f61788f51a440fe41bac1fc9000db81981f98378dce034dd4881fc837583f92001b503303f306f6232ac4a889080ff6206fb03f581bc92a3a84ceec1fd83f160fcacc778944fb11d3241f8307ef98f1c9bb2d920fc183fa463c726ece802b51a4a06ccefb4d000013c436263a568ab027892233284b6263a568ab0268b60001061481fb5607f1125476019),
  (0x593d24494390b8ec7c1e0dc6c576b35dece19,0x34103f107e20dd6d14004641105f60dd94c1bb0bd29a8d848a0020380c1f2a80080e03103f906eb07f240036101981f98372fcd134d848a0020280c1f2a80080a03103f906eb07f240035f019c850011506607e60dde232344b4207e20fc41b882fb06f303f6178c951d0667760fec1f960fec1f96332c598479d160fc9aeda34dc480021d02907e183f34add4724d371200086c0a41fb5183f985fdbd32d868d2db6e7e169d83c0b07e9b1f3a6c1c11cc64a96c160fec1fa3297f201429d818e959560422060f31d2baac084408203f00034b014c07e0f143445081f883f106ed3a56ac06920220bec1bf8b303f617881160246c5000d1c04207e20fc41bb6263a5715604b84417d837981fb0bc3329370c9aa9103f906f23a56ac068a0360fe500004a86607e60ddb6d2ba63452),
  (0x78da1fe8b50bc8ae80409f0c097523f518409,0x37103f906f420000a22b03fa2001a0c032a60000526607e60de7deb25ceb3431d32156046e06663a642ac08dc0c9000d0201898e990ab023702d8203f599a74ca2ac09782980fc1afdd6465ab9c514004cc137103f906f60fe28006fe02d8c40012d06607e60de53bf864cb36e41fae91450013104307e6d6cdb407b4eaa6c00021080883f1280001290460fe25e0ac04b624400149371200083e0320fcd8910005316c620009382307ed909c49699d36907e060fdb2d03efa65b6107e00000a4800012304db4ff182d3a36907e6c620009082307ed74ef06f32db641f9b1880025c2307eed9b613a69cd843f18fddab1a6134cbf11d040fc41f8837b07e20bec1ba607ec2f3865e9a54207e20fc41bd83f105f303f306ec2f2e4adb250a140040f0183e9500103c06207f20de84000149581f9303f306f3ef5643b99d6dc40fd20dcb03f7303f306f1d397a5c32d9b0c96fcd195d29),
  (0xfc612045f0f0721a47c404c528cf63f2274f4d7a,0x1a18c0fc607e1dd434dc83f107e20fc307ee705d1a0203f791aa90c1d8b6c301fabff1d24d66d840fc207e06acd38b76580d91d9227e54d3a20fc41b882f105e103fd7f9c2406883f106e20dc207e6f5fe709037b05107e20dc41bc40fcf6a328554836040010e4060fa0008720220fc41bd83f000349804905181f983755a8ca15521ad8c400127811e15207e000088e03303f981f85f940f00dc8d6c510004c604185b07f60dec1b9b31cc9d2ef089b60fdb122000a10840fc41f883725105f60dcc5981fb0bc569c5b71994431583fd6c444001544207e20fc41baa20bec1bcc0fcc1bb0bc5dc8a88d256ee28d0c74c855811f81998e990ab023f032400344806263a642ac08fc0c0c74c8ab021780c1e63a6555810bc04101f98e9902b023f02b31d32156047e05301f8095e4c870c7531ba348a00292b9b514004ec13620fc41bd83f6a001a1c02000048a06607e60dca303af5ba82c2eb8ed83f575081f883f106e20bec1bcc0fcc1bb0bcb6502abe6ba6ea2),
  (0x7652ac392e506bb176647a6527503d3b8,0x6800004a410203f328603f3807d449a15000009908b34f61196c00011d040000928320fc0000149183f10f96a2294e800eca3a59414962fa42e3239d6c907e183f1f108d864d6db5420fc41fb0962aecab0065b6e1130000a48207e103f6422600014c60ec991bbca9d6c907f20de41b9203f2d55e803f4b6d9207e903f065760db644ae75b3660fcc1b98370c07eb5579dd452d9b0207e103f0caec1b6bfa7ce811094c48d36907e183f185ddd364d36077a91001de96d81e5efd3e5bf9),
  (0x4a82c2532cd0877839847f1f7955536d8,0x101fb4301f9928a2aacee207f20dcb03f0607e60de8975ae34b3adc40fe41bc88000910ac0fe48006df008c0fcc1b96668da69b720fc183f6988c8e12d0114d88dd9d369d322ab0253103f298874ca6abbc1c080ac0fcaeb9481f7a9d081f883f106eca42fb06e303f61797251a0101fbc8d54860ee810603f391169a6c33257e3f512dc40fe41beac0fc303f306ef92a969199dc40fe41bac0fc607e60de5fc6efee53a032fda34d883f906eb03f0c0fcc1b93e1b449a6e41f8183f77754be432db907e060fe8d754be433ad80002230362c83f0c1f9515a8),
  (0xbb7170545cc392878fa7a8a3a8a670a58,0x83f00000a490fe41b9607e181f98374d00c3ab86194d6e3a6483f060fdd2cf3d0f23afb50e2cd20fc183fa21679e8791d7da871d083f0837106e103f3e60d641420fc20dc41bc40fd30d081f883f185106ed40037c80485f60dea14607e60dd85eb1a103f107e22883791485f60dc607ec2f344a69a8101fbc8d54860e740594301f97c57ad80002288080000511907ed183f99a9a1813b881fc8372c0fe48006f1008c0fcc1b95c265a69674dc40fe41b9607f2400377804607e60dcb1c9aee4b7103f906f3100013c5607e181f98377d924a2c6ce9b881fc8372c0fe48006eb008c0fcc1b95b9355096e207f20de62000272b03f0c0fcc1bbedd588c26d3ad883f906eb03f181f983759b0e9a6e207f20de440004b85607e181f98372c826b492),
  (0x4f525239367198b9c1ab81546b914e928,0x1b10fc63f66ae3aaf53a7599203fd81fec0fea9a8d1b083f060fcef1dc78934cc196ed1e0c659b0b765515b94e883710df607e42f0c0fd85e56143441bf290df607e42f181f983761798e4c07323441f90fe41bc88000950ac0fc181f98378db0325be41c9ba883f21fc837910001261581f8303f306f6d250a1ff3822a2220fc87f20dcb03fd181f98377c8cbeb658f6146349081fa41fc40dd606f2cc77da303a11d0040fc408fadf8c97a62cd20fc183f346def0631eb8aaa3a20fc87f20dcb03f0c0fcc1bbe3f8ac13548d0081f8abf5c0804111345441f90fc41b8607e60dca4affcf21e6662),
  (0x424d13e7784560ce8f389b4a25245928b2649,0x6ec0fc41bea437a5217b8a303f6178bc549f32d09157a10c2a4337d310001521d81f8837d21bb5000d4100485f60dc607e60dd85e26136c1f90fe41bd02000292b03f0c0fcc1bbf4dac189d041f90fc41bd83f181f98377146b529949153810c2b3bb03f106e4376a001a760090bec1b8c0fcc1bb0bd62298167b342c89152b0c2210332c89152b0c22102103f483f881bacb22454ac308840c9000d39005301fb9a41c320d3a1c83f21f886f20fc560627feb081f883f0837081f8e80a000525ceb16364e86103f107e106e103f1ce165284b4d80fcc1f98370c07e6344956b38207e1fe9d535db05c11d0a92883f060fdca26aea92e80a0005240000298883f060fe8a26aee8620fc183f50c4ac258620fc20de207e25770bc9d1b21f886e61fe377829a3e32),
  (0x6c6f5c69546795875b6d6c8d5f5d58928,0x346a107e106e20dc207e3da2846a88b4c1f9837306e180fd2c5b684ecc103f181f8c0fc2c5b7c4e86107e20dc41bc40fd6188b24b6081f840fc37c68a472675b621fb21b90de41f84b072aa6b6c20fd8837106e103f1d0280013c5d6188eb7ac43f643721ba40fc00001344ec577a4edb6907f20fd85b19f8cf59d6d841fb106e20dc207e3ad6e1a6950c1f9837306e180fdc222b496d8000052420fd8837106f103f243d8bac675b6c081f840fc2dbe48a5596db0207e103f352af922956741c2840fc607e303f11ca34149154086122812407fb03fd81fec775924),
  (0x84736881616c7ca46e405c6cba668e6a8,0x6120fc383f86b938e69d5b367ba6d3210e8881f9607e55c1190713a62b0488d06407e24fa1497b7a0478e344d02407e0603f13abc8a0148f5fa090f168dc9fd0d3c41e982b92300872c0feca089d68468292553c7087487e437b07e0006bb802303f306f303441fa40fc86fc8290bc85f20de41f8000eba019834360a00010dc06c1fd837b06ef0d0583fb07eb0adf8d0e2960fec1f8000124817cd0a9290fc43721bc83f195e978aa4ba0280014c441f841b8837081f8e80a0005085ed467b743643f10dc86e903f3548a61ad883f0837106f103f1d014000a22b58b4c2750c41f841b8837081f87d8a25a),
  (0x5bcff2d4f5b5788ecdd0c956927db75f8,0x1a440fc20dc41bc40fce19434207e20fe9441bb4e95ab01b420090bec1ba8a303f6178b0b746840fc41fbd000d9f00441bb5e63a565560498485f60dc607ec2f14ca1a49b23a562b01e7021207e5310e95b54bbc1e702aac0fde28fcaf265f35000f2811103f291ea4860f28194daf31d2bcaac0a4ac0fda69600d7429d7cd4003c604440fca47a92183c605607e53695f1eba948e958ac0784086407e2d4a9ce205ce840fc41f883710bec1b8c0fd85e22330c91af928007e820203f79d2b1580fd06206ed80fd606e5ae688b64d0f3a562b01f609207e5310e95b54bbc1f60ac0fca35364597d2f3a562b01f209207e5310e95b54bbc1f209607f40d4d9165f4e8481fa95607ef2231f891a1103f35e63a5655604985607ed2ed07fab26854080fc00004884301f8d53065334a1130000a49203f35e63a5655604b10c07e2ad72bf26fceb0483f1c1fc2e49f07a3872),
  (0xafeb40666fa25469b83cc99fb96b3a578,0x6824f31d2b2ab02420ab22000242092ce6b7d57fa2f29bcc74acaac0970ca780001499900012e194f0000298cad982e874e6a23a02577549a8a7c4529e00005259232a04010f0698e8d840fcaac0fde2bb9a9f272222da40fcd798e9585560525607ed4e7bfe3481878c742203f0f78461ac09998b481f8b03f719d149cb2a6644a3a05310e95c54bbc1fd0360fca48a92183fa07515c7e591a002e8777094b49a083710dda74ad580daf00485f60df5181fb0bc6ef328830f2b07e20dc437d217d837181fb0bc3d6eda3f7022343a562b01f502041f887e437b07e60dc2db9d41b208031d0cc207e581f945abc00132b045392b3294133508e8103f0837106e103f11e0),
  (0x3596cb24027b5ce05a5aba9bd337340d98d19,0x1a6660fcc1b98370c07faf3894934c6103f081f86ec33b1619666103f081f8a330cec58674c0c0fc607e219434107e106f103f39c53468881fbd0003e30123d42183904017a001bb200b6b03f6bbc90724d31c83f107e20fc183f97637fab2cd840fc207e1cec63a920674207f20fe41bbc290bc85f20de41f8000e3b005ad7b41a291ea4860f6c045310e95b54bbc1ed80800041a06c1bd83757c0000c86b450a621d2b8a97783d901b07f60fca48a92183d9016e7df534e291a000025609af31d2b2ab025608a621d2b8a97783d701b07f60fca48a92183d701dd0cb13acb934b07e20dd521bb4e95ab01b960090bec1b928c0fd85e2bb7ba0dbf422b07e20dde8006e48024376bcc74ac2ab029242fb06e303f61785b5943d67c6463a0207f20fde74ac5603d101481b9603f581bb7bbb01ec851cc5f45000f3c04b07e20dc86e217d837181fb0bc55c168cc5b28a51),
  (0x858a674e48455da17fceb4425e6b5a598,0x346643f000078d00860fc508585851c8459883f410003c5804307e5cea20cc437f98e8081f800078900842b89d0548d330407e393927182f934c073a1d85acc5988b3051a87616b316623b62841f841b8837081f9b30d0000464136120008c8220fc20dc41bc40fd25946b3658c00022e0883f107e04596daef4d671960000990ca00011504207e103f119600009f0c5e1afce4b59800009e31800044c1107e20fc000009d0b494dbd3676cf41faed2c205a9ce207ecd607e53bb4cdbcea759c83f906f20dc901fb5e717126b3481fa40fc1bb0cec61659b881fc40fc28ec33b1859),
  (0x299dc9c3d298fc50224094cbea968d49cc749,0x3466903f35581fb5c60fd6800005110207e000103c045774349cc87e0c1fbc45366e267406407e511db82598a400009c8ec5366d36740910001261d50a68017460ed6eb944b13b009000565a080fc000049152aed4099c20fc0c1fb95ff08436d3a6c120009082114207e0e6a34d2c08f5348612e1148f5108612e10407e56016e49a2a4a523d442184a8487e0000f2a0100002542307ee175d3d2b2d809000525a5811ea690c24c2e6c606c0014900000a6220fd04000f26016c12000930983f22a5dc1283a74696047a9a430910b107e8200079100b609000488460fdcb53c4f16d2c43f000078f00860fc5d829309639),
  (0x7186478ec5bbd4814d4eacd0a4746b408,0x66583f583fb06e5222386872200c76107e20fc20dc207e3ac893c35b6ef531d03203f3793cebe549a6620ff5820007c700860fcef2516e2bc396720fe125b54a00288ec9aa001f1402183fa5a7280909a60460fc87f20dec1fc9aa001f0c02303f306ed4e50158a3608ec8874ae0a1de0f8201106f60fc86e42fb06ec2f143c5c28d1d11481f949054218423012b64aa7757554c74285000011e81b07e71aa591448800090c0b766800004d8400004dc1360480026c24880009040ebd54d417444800154755481fbd0003db80400009783aac0fdaea6aeccc16c101fbd0003da804000096820c07eeda8ba4ec101fbd0003d98040c07eeda89a4cf841901fbd0003d88055b51109d04880009383aa54),
  (0x6030ded0b9ccd79aa73a1d600ac3197d0e889,0xd7a0007ed0090fc86f60fc000d318012205181f98374dea0d107e103f21f90deb0521790be41bc83f0001d9200a4365a1a20ddb048002420bd000d2f80121b88a42fb06ed0a303f306ec2f2835a6246883f7c94003f380487f20ddb2480025c360fe48006974008c0fcc1b961ae116e64d107ef928007e50090fe41bb6490004a86c1fc9000d2d8019c8a00202402303f306f1ccfae8a6941ab9d25d2800aa306ae93974a002a888376c024001547486ea90bec1b8c0fd85e38ccb24651e6cde621d32a29aef0910968f310e994d4d7784886c1f8ad798874ae0a6bbc2443b03f160f310e95b54d7784884000118406c1f8d98eefee14223391400401805aa8207e0001006010b31ddfdc0604640fe08001f74029197d375dd098c7203f7a0007db00b8cbe9babf9f263a20fded5000fb20121f90dec1f80007d900ada50010f404607e60ddcaa06f991a394b6940043b01081f800043b01181f8782a4a6949a026200027424f21b10f019ca6200026c3af70074a561208fac87e43f10de41f9abd4893c2d35da731de90fc87e21ba40fc55653f1b6d8ecc051),
  (0xdde87d89ae9e9db6a8ad5d58576679778,0x1ac41f887e43755206e42f00001321105e20dc3223999836466beb62c43f6903fa0200052486e20dc41fd002004f1564484d2586a9ffeb85d1d19101fb907e5459f4c3ef19c9cded16db3107e081f89559d029099490d39afbc74107ed101f8837105e20bc207e9917edd2385051a44d6c041f8837106e103f6ccc88e6660d919b7a58b60c41f8837106e103f74c3223999836466de963ac87e43769037217840fc41788370fbaf1c6b6f969a446b643f6903f64370837107e48c0a09b222f6cbdd626b643f6480fd90dd20de41fb921e2a6d2c7cbf9bee8b1a0e620a9588e5d602dabe22e7a80e1ba26850aac7043a42f213909c41788377803486f60fcd2014607e60dcb700d21f90dc85e42f106e20ff3c0556c06883fde05906e0006994008603f1c0),
  (0x212fa8a7c8575a395b595c5c262d4a718,0x68085b943439482a71f46b620fc41b800012a1081b90bf5105e20dc5e5dd126b041fb081fcc400093090dd8837107e4b416d0332c907ef207f310002442437720de41fd2681002736fd112b0a9d6020fc207ee13c99076c9ad8083f881fb5c1d14b0e966c90b6d89a8ea74081f8203f720fd7d87e246b6620fc103f1379321a5935b3107e881f9be6eae2494b6183f307ed158cce482f8e744374eca0d10fc3a3b286818a20dc607e2d4ad1a0650000242080032c171a04a624),
  (0x413d2c3a3a4b46626fafd246495567658,0x1a6d8c6ae64b58552db0cb16c79ee65ceb608a850246b6c0bb7241f0c9adb07cd2726ce96d87add1e332f5576f9db096b254e7f8850474000044c10207e303f163968d041fb28203f106e103f14079c49a544c20004c8441f840fe625214318380c253bff0eca9308980005244c20004f1107e103f9894850c60a0348a77fe1d9d07103f4e25b141f4b6db3328cc16f4183f3a6c106e20dd2f21a728a4d6d8081f840fc7dc20f168e4e5b6c040fc207e52b083c5a3939),
  (0x78605929bbfa23247e4f81676f75668f8,0xdb21fa207e21b841b883f51bba33c9d041fa101f841bc8374cf9b4d0720fc000cd4044466f09323ec1d526749487ec207f2100025c24370837107f20100247030864a6800009e308b00009e243f7903f9080012a121ba41bc83f9008012281916635a16d40824494fdae67487ef207f21000258a41bc83f4e13f4d6d887e481f8711e2525b6620fc20dc41b840fc23e064da0b6b9d6c00011581907ee5181f86351ad800002542000c8405c2a6d98935b6a0000126100063e0229e971f65b6d9b201002442673383142f4d25800088c0ce5800088c08207e87178f7d9),
  (0x4d3b405d8964676d76532b5188ba4a7b8,0x31462c9c5676acbe4ce3ac3f10bc607ef035a82886e307e5983400010cc044376c1460fe61a43f21f90dde14206e42f1c14417883738d107e000022b80a97c5181f8cdd40000027a0800306805c2c1544468000027608003058044e6cdcc87e081f886e106e20fd07447052743083f0003038043ccbd6db1ccce5fdda5031400180c02e0a6a6800009b08d4000026208003008043ff5d42230000ace90fe207e21b800009908837107e73a253693b10fd20fc17d4203eceb643f440fc4370837107e837746792),
  (0x7076ade67a364e86746a41952f5b8b3f8,0x1a20fc41fc8b103f106e103f26aa1a000008b827358860c6e016aa63b468948900022a0883f081fc44a428631a805f6f2e049340000278be0600027891200044c1107f103f8894850c63300d5e5c092d000022209cd621831880547994466760aed6d1a71e9d0107f103f57976b85935b35000022c27358860c56014f2ed70b2d00000a220407e0c07e6a3b94ae69cc21f90dcc6eaede15bb78054c74d860e3e0a2120a599945239ace860fa1481f8c0fc653eec68639d020fd27dfa1ad80003c84180fcc3eb99234d945239ace860fc5207e303f0ed0075326802debe94baa772),
  (0x49c757224179605eaf2cb14cc643c91cbc679,0x68a291cd60e8612304544a000cb20171715ba908228a473580e8614c545239ac03a18568545239ac07430a4b9ac43065700ace8864a4e800004b845148e6b01d0c2889cd621832a804a98ddd048c3971e76740a831bb089488400000292297cee4b0ce80303fe3b32d92100024890fd20fd2291cd60e8612476761cb8fa33b020fc103f25aa44a466e9d107e20fd45245ac3a18478486e906f20fe204008f0eb0df46810fc7358860c8a0178e51e49a1b6a0006430094f16ccc79a5b000005116800320804ce857293d79c07d66fed87db93863a040fdb0607e3650417d9396083f040fc3e2a28c7ad070131),
  (0x272fdc270559d4b8321b8c9266b62b3a075a9,0x686bb0003dc116a2a2d1a0c7b462523a863d416bf0003d41881fd2ac0fd6ef125493418f68c4a4750c7982d7e0007983a9203f000013610c07eeec6b8365a641a31291d431e209d710f32d538cc834c33892b523fe63f85207e303f16b597b6c8e74619068c4a4750c7d09eaa1063fa5835d8001ec249592f2f4853a186f1707c32683076c0d54552d36116fdc06e76db643fc7e437217e37c5e9e18be81201018e8d0561f885e303f61b95b74f40d000079602c3f10bd45239ace860f2c04607ec377c2c7fd90690dc86ea291cd61d0c2270320dc85e70a20bc41b9916e02fd21a43f21fb8b20fd45245ac3a1844a0486e20dc41fc408011281569be08e80be223487e43f000024a0a40fd45245ac3a184460486ea291cd60e861250641bc83f8810022303b677e86e04e0c4),
  (0x1a1cd16ca60dea47c148c4d9cca76328f2679,0x1a01f38dc90ba5194062523a863ea04781931b128e760f88c4a4750c7cc08907e480fee1c5f92681a27125728291ff8c130063280c4a4750c7c408b70d56f265a07125738a91ff8c110061388c4a4750c7bc094cc355bc99d8ca0619c495a91ff31ed0328c0c33892b523fe63da04101fb5c63a57ab01ed0263a562b01ed03b03f4c07e30bf84935525128c0c33892b523fe63d606965180c4a4750c7ac0a5180c4a43a8640417babc01719464c00014900000a62f8ca663a57d15814911940c33892b523fe63d2063260000a30c65018948ea18f4818ca031290ea190e12cb67ea467a7411940c33892b523fe63ce0416713e8ae4a528c0c33892b523fe63ca040000298ca3018948ea18f2819c22e00106178cab2170ce74128c0c33892b523fe63c6065180c4a4750c78c08eff20684d28ca0619c495a91ff31e103194062523a863c204780587f526e7613898671256a47fcc7f8307c462523a863fc10480fc901fbbfa75fe34a32818671256a47fcc7e83194062523a863f4115e015de603b9d63da31291d431f60841fc40fd585068641a31291d431f209722a2d0),
  (0xd744af77b3a1bcda9b5e2fe4358128b45c6a9,0x6c64c00014a1a58be031291d431eb80b5cc946031290eea194a1735928c062521dd432942d7e0007ae02903f000013305607eb7156b5498c9800028c2232c000131818ca031291d431ea80a3280c4a43a864360576bb8b04e917c062523a863d3016b9928c062521dd432842e6b25180c4a43ba865085afc000f4c05207e000027c2b03f5b79a5a8be031291d431e880b5cc946031290eea194c5cd64a30189487750ca62d7e0007a203a080fc00004e84301fbae9e813a0946031291d431e7808e28115e33194062523a863cd013ae4472aba7408ca031291d431e58093af2ff517c062523a863c9011a00002688603f76cb2f266a0ca3018948ea18f1c065180c4a43a8641a05c91d1ad6775a5062ca3018948ea18f140528c062521d4320b02b8dca6800009a319600009b088cb00004c418ca031291d431e180a3280c4a43a86412057628c6b9ac946031291dd432642e6b25180c4a47750c9c800040e040003c10139ac946031291dd4327c2b36d388274189c45e9a0c486cdb92c16494dda367408ca031291d431f9022cb2af4),
  (0x4219cf26923130d250369acf4986b91dc9c29,0x34a5620dd87f20fc607ec372965d2f3b2359b907ecc60fcd78db106e5f269aa000012210301fbb56110172388a840001490c367d604cd8b7cc63a0ce04153e022e131600b6ed36d4ca80db28e820dd87e303f61baa8c9b67523580c0fca6325011721134db907e0c1f964948ec228190c5b720fc6307f444948ec228190c74207ed7300040901241441b840fce0d1b0600080e0220fc207f01290a18c43005f70d8be031291d431ef808d8300040501107f103f8094850c62080371a48a442a40fc607e335525114000009a40ca3018948ea18f6c0528c062521d4320080ae582a3260000a708000053862f80c4a4750c7b202d7325180c4a43ba865385cd64a30189487750ca70b5f8001ec80a40fc00004d41581fadd3f9d),
  (0x961eca6646fa08ea4a241aca3255cc689c4b9,0x464c000142100000a108000120811203f2c08a189ec6a3d4f21503a000013a10c07eabb00a4eaa020dd87f20fc607ec371146686d9d9c83f060fe5799ecf2d3b1c40fd3100013c5628025433a00004a411203f2c08a189ec6a3d4f20d02c00004d10c07e9ea2464b63620dd87f20fd8c0fd86f1114668f99d6cc41bb0fe41fb28c0fd86ef0dca6b6ce41fb060fcd5b95b6720fdb4307f4adcbad820dd87f20fc607ec370f51b76ce41f8183f9da4abd13b231d2b22b024c32898e95d15812611604518671256e6351fff90f05206fb03f4c07e0f14d6c0000910a207e58114313d8d47a9e43412ab03f993c56e663a5645604b1440fcb0228c33892b9b1a8fffc85827ccc74ae22b0292b03f7ca3d5bada207ec581fc617a7d6da207ec581fd217a7d),
  (0x6cbc4ca2e3c98c74793b180741f0b874690d9,0xd6ccc3892b839a8ffc64c80220fc86ec3f728c0fd86ef464bcf9b26b6661c495c1cd47fe325c01d441f90dd87e000013a1181fb0dd192f3e6ca060b400192a00bccde3b840d227b7527eb1ce8000010e100032440129292f217d4a142d00064780266890ed275cae42b00535fb823a0101f840df607e980fc949673eea4d0000021880032240128292ce7dd4a08e800321c011344864c6ae4d215800174db11d483f1c1a07cc34e14131a08ab14303f19b1930000518594000090c0a207e58114313d8d47a9e42e04000027c2b03f5a820fa),
  (0xeec23b38827a1b2728622971703a827e8,0x51483348e24ae306a397fe4e84348e24ae306a3ff1972008124c21e94bd301f9651818671256e6351fff90cc04206fb03f4c07e26fc6e8040fc303f0e6ad0a8203f14a56dd90fcd1be3f22f183fc6f8be87033c1276d883f10dd87ec303f61bb84ab5049d001929a0943a992a98e8b546b68a46b98e86108c074dc94d8954954f65ace9b107e21bb0fc181fb0ddc21b3eb620fcc86ec3f0607ec37149b9b27420fd103f3d0a0d1987125707351ff8c9d0041261e462434661c495c1cd47fe326c0108c3c8c48),
  (0x7e7d888f67575664827d657f609db5828,0x1ae41fb6d860fcb1f84b6dac27167a91720fdb6cc60fe907e12db6b09c59ea47441b841fb0fe41f8607ec3771b2a211643441b9883f61fc83f0c0fd86e7bc6d5be1e46b6107e881f874d372fa5e18c4d6c05d8eb11b1ddb4071c5b0c5291d62363bb680e38e840fda1486e482c837907ef06a080010581107e081fc01002038096e1a820004120441fa207e8020040501b8d000008060291400198a00bce68e5000040101000009b82000cc3004ed040fd9400004d41181f8c858c8c000159d107ea90dd87e25181fb0ddc27156c1fec545219a74adccfef087202c3f0607ec371434d1263230000567441f886ec3f30dc5093d09),
  (0xc2584d4dad79593360938d605f8a65768,0x2508b80041e04b07c610c20d40260fc301fc4080119d6afe8d185241f80019ee0098250d08a000221027da76f46b944500011f0569dbd3653c0000a22a92841fa207e641ae001038150cb07252a600005245020002988bd0a360059d0e72900013214c32d209960b6ed28854a9d000004d12407e6784800d32db08376107ec3f907e303f61b94d71f3d78d3a083765620fd87f20fc607ec37298bf0624d6907edb66307e6d55c7c0b2d20fdb6dac60fe9955c7c0b3a0837620fd87f20fc607ec372c07674b14e907edb66307f3d4274e05cce7420dd883f61f8c0fd86e545711c64),
  (0x561c11277319145429280e07c7795198f8a79,0x6840fdb0600081e02437185906f20fe008010aa01d86820fc103f4408011081f15fa614688a083f440fd1020047c1000025a0e98534ca21f9207e641ae00102405c542d46c1d15000604400b8d4ed1c981f8181f8851b6dace82146d9632697e979969d0000089820298673b128882050c339d89d087e481f8ed6bd340000234215000600c00b8bf0ccc9484f8c10a78c00801728832cd8d909f1823fd4f29200cb3636427c608fa9e458675f56364b3a0daec000f1d00452b289dc597213e30429e33f401d013953a53e934ed90fd1bb68ff1f917983fc6f8bcae6feb6f3e3811),
  (0x461032f0d0360bf1cc8c16c790b8940f0328dceda,0x1a00002788a20cb1735827ca08fea793d0441f8207e9008012a19400012f05ef0d9f225347451065939ac13e3047f53c9d8243f240fd28c0801261000025a0b494ddde66724daa24991d042720883f440fd2010024426bb4b0966a76427c60853c60cc00821f9207e28832c44f9411e14f26e0ea9536227ca0853c60c4008107e881f8a20cb213e3047853c9a83a2a9eb48e24ae71823ff182f00290a718214f182f0021fada7864e8d8980022a0883f040fc62bf4128de51b1300044c1107e881f800009083a094d12920fc000c14801314b3529b00002b3a0a040005313fd13e909d03c98539067620fc41bb6d87f20fc607ec3729bc94058fa740407e12184c04b03f114c2ded9cb322a427c608fa9e4510ca45484f8c11b53c8a232b48a909f1823ea79144656115213e3047d4f228c83fc81fc9f1209504751c79d802520d5213e3047a9e41301371186165dc92845c0020880960f8c21842b805b13000464c1f8603f8a003036007c5a8),
  (0x63595cae4c4d539b5252738493dbf5f78,0x30c510d5543aa7edd1bcd0878eb185be8d5aed44dee8c91358d870a070684fc62a2058b6db107ec3f106ec607ec372a65fa12dd4c36c9a00d1d630d6cb7f349e88188d31864b2dfcd27a2062698caac1f5cca5a5396a2c729ba2c68c4a473a865244e6ebd20c54cbbce3a027643ecaada3df2b71680b1090c100c5386f7239a40fc607e231f5a99c62a101e6c75aec000f610058405d81f882f0c07e703441bb5cc0010dc07705217fd02882f106e706883f6b8c00113813856c180021a8090dc41b883f8020043d8055b0d907ed718002250200008940b60c0010cc0486e22c837907f0040087900ec6928a20cb2735827c608fea793f0487e907e94604009708000120817ee31b4),
  (0x95732d507f3d86382f2fdad3732c714a8,0xd17008400564e8b1a312904ea19445263e464ec280800149881fb581fafcc7c449d1502e4396d5245c042002922921cb6eb6d883f61f88370607ec37718239e92c2207e47feaa96ce832de74c18ac0950895207e303f10dcb5ad82a8396a6993b01c809d98676028a082c04e8c0000922103f581fbe063a56c5604941906e303f306ee30216a2580001296103f581fbe063a56c56048c1906e303f306f430216a274081fac0fe41b88a303f306f21d46b25186b0ea69ba2c68c4a42750c9e230ce298eb000013446d2d62d349),
  (0x9569c8c7b489b9918a69b0507ccdf6988,0x34107e2c0fc41b928c0fcc1bad7778840ce045a2a903f181f83ea3426d30d73183f7acc74c062b02888c3f106e303f61b98d5c1a6ed5d1765183f1607ef818e958c56052441b8c0fcc1bcab834ddab8410a3a0203f5c042002988d80ff5481bac0de5777883def0457008400564d481f8c0fc3ea3426d255b3183f5c042002922c0fc20dc607e60dcceae0d3769830e28e820fd5187e20dc607ec372f7951447cbb98b66d43f21b8c3fc6ef8565b6a53d4c09371d0240fc607e26b48debad7da516c87edb83f21b90bc60fd86f8be21b43fdc7f6c397c8e840fc207e107f103f7868214103f581fc837885181f98375cc6800009782081fac0fd70420025e0c837000024f02303f306f335d1634625209d432842b8084005041000024d024a080ff607e228603f374a94d8000159d543a2c68c4a413a865312e4b60d),
  (0x678588f1ec4b3333663c4893d0d299e78,0x1a20dc41b90dd9641bc83f8bca3420fc41f841f8207f2010024425faeee9a107e20fc20fd103f480400962f11bb3259874c22eef062cc008cc3a57177783166005917218316600754d2547e7d9cc3a61177783162004661d2b8bbbc18b1002c8b90c18b10036ed6afe3e9d483f907f20fc916bd1a66096b84f0934cc5c2ffdbd95c02100159d2c0fc5b6dd1bd53a07cc0af3030cf3103f2568e085fa6223a20dc41bb5c600088408428837081fa39f343441f883f36260008f8220fc207f11290a18c508016f9e7a6fb23441f883f1b130004741107f103f8894850c627c00bc3b3078ba4d041faa2c0fc41bd28c0fcc1bad75bf3422ff941f80000524581fae02100149106e00001461181f9837a2b5bf3422ff9),
  (0x3fac512678a454c2903397afa351719ce45b9,0x68c9037d81f9203f0c0dce5a706f9372d80000525c837581fb907e303f306e5319d3d1a5f508e9b4837581fc83f181f98375565305381cb6dc83f0307efb4d5f3062b408e9987126117351ff8c68801609f17350af8c68801330e24ae2e6a3ff18d1002099a1469987126117351ff8c67801609f17350af8c67801330e24ae2e6a3ff18cf0021b885d341a9940018cd002f50d9b125a00000a2200000a1080031960049f5eea3b303f00000531181f89a307186a74081f840fc207e586bce7b2f58cc438930a29a8d7fe4584c3209f45350a57c8b09f019887125745351affc8b08c82a29a8129e45849e74105647dce82a0e1af352c9fa68c1b2869d00407e1037d81f87093dcf9a503f906eb03f183f6ed077eba0588eac0fd607e60fc301fd5e50),
  (0x62d872507f587d9c725f9e736e7477828,0x1a1b481bec0fc980fc40c87496c906eb03f907e559870209f3535135af949181f9837587fe8056ce9b5420dd87f20fc607ec37269f75b6e41f8183f7da395893adb720dd607f20fc303f306e4b617c4b6dc83f60c1faa45d90d767756d20dd607f20ff94607e60de08f55445bd4837581fc83f00000a508c0fcc1baa3d7bb6e41f9480000a4860fe1ab75204eb6a9607f20fc94c1ba86e5acd80000525c837581fb907e303f306e555da702743240df607e480fd8c0dcc0f66896d20dd607ec303f306e5ffa5d433ba8ca881bb603f2407eb0374605b5b6881fa9000014475607f0d5af14276720dd607f20fc303f306eb5152a5c59),
  (0x472c876c75623204567f27986d467b46497d9,0x34107e20fc41f8207e9804009a2c87eae11283f107f49c800121c0441fa207e9804009cc4aa681e674907f20fe41f96685c04200287034aa291ae61d0c23880840df607e70a180fced440fd452368c3a1846f015c021001596ab03f9fc45d0480fd452368c3a1846d012a180ffd33fdaf80cc43892b9a9a84d7fe5516db106ec3f907e0000140810c0fd86ef3735c726e010800aca101fb74b69dd9eb5148669d30733fde119c0641bac0fd20fd7010800a682303f306e573d1f75945c042002860a206ed80fcc52407eb0374dead55b00000a082c41bb0fe41f800005241d4607ec3781a43bbb5c0420029c2e41bac0fd20fd7010800a382181f98378aaf2f893b6b808400528520dd607f20fcb8042002b2303f306eb55d7c4276b808400518520dd607e907eb80840050c1181f983799ad78993a530c827cd4d4452be5116c95883761fc83f2986413e6a6a2295f2842a8c0fd86f030e9355661c0827cd4d44d6be525b5c04200298b906eb03f907e559870209f3535135af94c57010800a48c0fcc1bad526f609),
  (0x5e1e906c1472d0f0413f124903e29cbeb89e9,0x3441f883f1b21800248883f440fd38c8e0011b06223d0a4a41fc83f241f8001937002525489c59d107e20fc43f483f322d380045c149551a106e20ddb13000454121beb20de41fc40801122017d8534d107e20fc107e081fa601002688e21ae804a0fc41f820fd103f4c02004e69199c002220c4ab699c67641fc83f241f800192d002ae6060934a81296e9f93d1654917010800a48000014c54353f27a2ce8a8181f8ba3aa8bb4a92b03f50d08b152de74630d6e8eaa1bd2c720fc7bd92b18d64ce23af5a8a4334e98399fef08fa027c145219a74adccff7847d0128a46b9874308fa029415b559435eb5148669d30733fde11ec04682be0a290cd3a56e67fbc23d80945235cc3a1847b01000023180ac4909123441b883700002458090df5906f20fd1e581fd64),
  (0x3aaed987e2e1d8e68540a6dc7025935a1a8a9,0xd1a07e7454660a40359ad95a453846b3c1ff83f7c37e1bf0fda95290de55772314ce3e79d484d36103f081fb106ec41b883f1975d240a693e2a97cd971c9ac2d801b389d1d20d98a5df34b428ac3687586f5100ac2f617d83f1803587ec3761bd83f6200329e004bf00d61fb0dd86eb03f6200329a005f01b60fd87ec37307e1202909c607ec2f2c0db07ec3f61b983f2138c0fcc1bb0bcf0690bc85ed718002290290a42f4a05105e20dcb0d21b90ddae1800242088ad8980022702437106e20fe204008a300aa31a43721bb5c30004b840000970b626000894090dc9641bc83f88100228403154a690fc87e36430004a8487e907e9ca02004f156711553507e20fc6cc6000930883f040fd30080134653c0000a4ca6da7884d232380047c19c6470008f8260fcc1fb6430004884c1f8603f9ca02004e621b3ca4b441f883f1b21800258883f040fc38e2bf4),
  (0x869fdaa12b7f9f458e4a576540e497df8,0xd000000990b1a312900d43264320a3b84a07e481f8837d21790bc41b883f55a95c4485494edbf07e381ff0dd8d1894801a8656717e2fe1bf0fcc4b5ad5b7adf3b6c101f9101f840dc417882f081b9dad6adb58f9d6c7851be49a3c1f8e07fc3770df87fab15d99f9acae07e1c07fae0dce0ddc1f8000051154bba75574ec65596ed241cc0c475b6103f481f8837620dc41f9a355b319a52c6c65591d49feb810475c1fc83f681fac0fe745069c1fc83f681fac0fe61d4b24341283937cbd855234108b9e63a57e5604b1845cf634c33892b523ffcc9624bc289b4f3b9340000092231a312901a8649195d84caf31611422e798e95f958129422e7b1a619c495a91ffe64a6729715ef6f7611),
  (0xb9aabd4e47737dc4a4fecb6f938c582d8,0x1ac21f840fd90dd90bc85e20dc41f8e309c3939b9865dc4d6a1ff40fce86f42fa17e83f670290686e8e6bf0c8b087e103f6437642f2178837107ee66adbb825e0515daf23bc3f107fa0fec1f96e06b42f0dc41bac0fd60d4200020b03c3f107fa0fec1f9761a8400041205c1fc83f681f88ab03f98d2100010381707f20fda07ef746063a57e5604b85607f69d4d0103f040fc41baa42f2178837107e4ad4849c692f07ef07fc37634625200d43298e2fc5fc37e1fb1a3129006a194962c13f9cf674783f783fe1bb1a3129006a1944717e2fe1bf0fcc4bf1b8d996d99c3fc6f8df87e2a697b364529d0080fc080fc206e20bc417840dcefc6c3e65e0fde0ff86ec5f8bf86fc3f19d0f4b86d53a707f20fda07e581fd6051a0651cdf534),
  (0x52a5684f447b44585d3b8f496c4446778,0x34db087e20fc1c7e569129527c0000a90ca6c0000a90b6cc7fc3f156da0c84eb78fce07f8df86fc3f312d4b46b6db1ff0fc54b77c624d6db330db8e9b92b2d90fd207fa437106e20fd4255d6f0b3b6ccc4adfef563253ae1f883fd07f60fcef3741ac7e43fa1f987f33b7f1990d52832b3b7f1991a000024c2c68c4a406a192610b0d13c9ca934ab609dd6f5ef3a6e529e0000525b04b5982def372c23a6c2d7776ec5d8045819632a084b496718eb1fb62fc5ee0ddc1fae8eae2665c8),
  (0x74714c8f9a8949807e426378766971a38,0x3598fce07f8ddf0df87ed85e09004b31f9c0fde377c37e1fba17824013a50fd437d07f2285151ad90fd207e4370837107e00004a85a33e4d35b21f9203fd486e906f20fc000093087c44f92d6f87e780fc0000288f0dfc1b8825ddc2cf83f781faa1aa89d3a74d820fc41b8837081f8ff6c84972cbcb6c107e20dc41b840fca3ad9092e5979d287ea1be83f08aa35b107e880fc41b840dc67b1a69b6083f106e20dc207e1eaf2f81596d820fc41b8837881fb75fbf1760d343fa1bd0df41f92e5d1a3b1e39d6c87e903f21b928837107ed0c1469bc7e703fc6fc37e1fb1a312901a864b161d42b4),
  (0x498b4fe5b269c51681259c5eb12d9b75ce609,0x36c000094f0ffc1fe3770df87e3343d3d84d4eb63f24571a34c20fc207e21bea20dc41f8d618ce126b63643f107e64d5f0b3db2db36db66cf7eff0e6f4e98207e080fc20de41b97e96bdd934db83f381f9e2fc5ee0dc921aa7f44b4116db87fc37e1bf83f150e6cf5806dd04c758fc87f43f30fe302868c3f31421586eb0b60fc460991234a1fb1a312901a864bc163462520350c9083437d07e0000492042e5f51ac9aac22600014616521fa40fc86ec68c4a406a192e1106e20fc00009682d172d98c8a94a6c68c4a461a86526538458d18948f350ca10ca6c68c4a461a8650871f9c0ff1bb1a312901a864ac1e1bf0fc0000950b0d2fb1c94939d378fce07f8dd8d189480d432520f0df87e0000498586abe97e23b96c87e480ff486ec68c4a406a19221906f20fc00009382259cb8bf2c811d8c3f581f9399dba0379f231),
  (0x4689693a976570688a2a7cc1efd479b08,0x6850fda07e904b0d25acc87e103f21baa20dc41fead31f84f499cc87e21bc837907e36fc6aab54edb325e3f063933b3107e080fc41b882f105e1037580fe72df3e74707f20fda07eb03fb04b09258d1894801a86551d565e3f09e7338d1894801a865677dba4748253bf07ef1ff83f78df86fc3f6a56e6dd2494e8450646e51a000025c2c68c4a406a192e109bf169a18d189480d43254220fc207e4375441b883f256a84a8f92930f0ffc1fe37634625200d43298f0df87ec68c4a401a865258e09fdb0b3adb00002443c3ff07f8dd8d189480350ca23c37e1f98afce79165b6e880004b16c7fc3f15a97b549be9d6db1a312901a86491081f8203f106e103737e73c532),
  (0x6d73436769914d8a8659639899b583e68,0xd19c3fe1bf0dfc1f8f9b33011d96083f106e20dc207e3defe38c40e9d36107e103f0ea8a9ad787fc3ff07fc37f06e627deb5c3fa20000511f07e7fa9d80138703f481f80004184a07ef607ef31b46c659d36107f103f2435bf096b83f481f8000431281faab03f7ab403b93c0fc101f8000411e81f8301fa8fd3feccf83f6407e000109368031277b05c7e43fa1f987e5d464d06800043901707f20fda07fb0ab03fb9f2ad0c86ac500004720787e20ff41fd83f3baf5efc6f23400010d4071f90fe87e00004a4130fe4ebc3ff5af0989a08c0004330157943b173d7c298d8fa8a300010c4040000292000014a131a3129006a1949a2a2e7af8531b1f51),
  (0x65c4f7b7b298b85c52648e8fb28b79618,0x6b670fde07e4dcf4daebc153135b6af0fe41fe83f83f000213024a307ee535958a64036ca8b6c0000293c3f907fa0fe0800108817c060002988c1fb9b48ce85c71f963b8eb6dc3f907fa0fe0fc00083c0860fd569a818d006f9ae2db70fe41fe83f8200041a04307e9d1e4f41a619dbae4740e07f103f83f00020b0235a6a05c90c4dd38b6381f840fc00020902d03f2c0fe09d1e4f419b2c77b647441f883f081f8837081bac3687f43fd07ea1be83f38d63fc7fc3fc6ee1bf0fcc591cda563fc7ee0ff1b9c1bb83f000013104dc2b4af83f481f800043c1281f92ac0fde6867eebe018000acdc0fc101f80004341e81f8301f9a9c3813ab81f8203f00008583d03f0603f35384f27c1f80007ab00940fc607e213ecb6b3e03f6407e0001070454e0a49),
  (0x6e644e4f444c423a69763d7299916c718,0xd041f840fd440000a22ff4e918260fe207ea20000527c6cc931674d98fce0fc9c7e59f12d9c3f783f23a3eca01b3a670ffc1f8f97ca69a6ce1fbc0fc90d0c025a6f560758fd330acef582e0a00520d3b907eda07ed81fa67224709239d8e0fdc1bb837781f918b69a65c1a75b31ff0fc563051a083f107e103f65106f20dcf09ba695c7f8fdc1f80000990e37706ee0fc5f1a104a880001496ce1ff0df86fe0fc54d2d74d5453a6cc7ec6f8dce07e362861eaaa5b387ee1bf0dde07e36020a81b1f9),
  (0x3eb0dfe86329f12f384321106884d97158909,0x1e03f4407e00010d404a5a862f1e4c11d6561fb0fec1fb1a31290350c8b82c37116c1f8783f5d3949b1931a312918d43264343fa1fe83f00004541a1be83f000013e130ebb642bfcb55041f840fc000013c5f21c38adb5a711d9c3f783f2959bdd64bbcf818e083f881f8000027319743cc1a66418ea87f43fd07e00008d0d0df41f8e502f3c09e4d38af534c33892b84588fffe441017160a698671256f8b11fffc8820261fac0fd2177d3af86222ce1fb86fc37f07e3ddcc71a273326275c75820fc41b8837081f87e907aab218d1134ce1fb86fc37f07e3dded5116c654a316c107e20dc41b840fc4da2c356c34e7d98ee3fc7fc3fc6ec68c4a40d4323703c37e1f98f0d61fb0fec1f986f62d83f18dc7f8fdc1fd2e37634625206a191981706ee0fca714d6a107e20fc207e000026c220de41b984c1a),
  (0x67a998e7e3d1d102803ea95430a72ced78b89,0x36103f481fb1e1200142108370837107e63c120015462aa8b464ed840fd207ec784800531106e106e20fc62a9598139840fd207ec784800511d106e106e20fde1001f4345502f22730407e880fe41ba41bc83f307048259d67d03f54d01fa8372837507e47fb6b6db41fa86f437a1f8d89f1552b5a75b6080fd101fc8374837907e24081825b6c207e106e20dc41f877b2a8dc94973b8dc86f43717014c1fb0ddce353f240d0605c6e437a1b800078a80260fd86ee7cf380e90690fc87e20fc86e50a20dc41fb60ad69f3ce03a4358ff1ff0ff1bb1a31290350c8b203c37e1fb1a31290350c88c0b127307f3491888d10fc87f20fd9486e00008840c837907e00008ae027ad38a96b39c6a2698ff1fb83f00001321c6ec68c4a40d4322a80b837707ec68c4a40d4323e09d4b9f449270863922df07e103f000087203a0fd5b07ef3688147fe285e65acb1b81fe40fc00021b80b40fcb03f35ff7d2460aeb2f755d1),
  (0x58524c4b3c4c96ce2c68713135628cc28,0xd36180fd351af5ea26bcc4d0121650c93d201955388756395a5c6fe9ffaa47441ff0fe87eb07e5d868207fe0ff41fcc6a41fb83f507e2c0fee68f07ec7848005084e07e4bc37e1bf0fc4553d703f63c24002988e03f00000a62e0df5c1bb83f00000a709e5ae831aa0a6a4c3f15ee944307f82f49b560ff4e8f81f9e03f706e706ee0fc95ad2b42aa6a82f3130fdad08fd3cd9af74a2183dc130fec2195276747c0fd8f09000a509e03fa5f06fe0dd28ab5aaf41f940fc000028c343750de87ef614007983abcd068d),
  (0x537971a6d7775db9774e53342c794e298,0x6b607ef607eec1f85363adb683fd07ea1bba1bd0fd9e2453224e9f03ff81fb8373837707ea2b5a535b081f840fc9441b841b883f78400796034b36b4ad6f207f903f00000a6320dd20de41fbc2003c90100000a30ba411bbe81ff40fd41bea837507e55da8d277b03f6c0fcb07e229398a33ad8203f0407f20dd20de41fb58313d02c4326c2aa35b9adb6103f0837106e103f07e232886b3adb3f07ef07e3296ecd6d9ebc0fcf03f2dbe5d09db003b5c90049d3309551454d319193a063a57d2b0278aac38d04967a000009a324a7396b22ed3929d69),
  (0x7e95829599d7e6c6b32f98672b5d2a698,0x3e07ff03f706e706ee0ff4ec96131169f81fb1e09000acfc0ff7c1bf837564b098794f40ff7a07ea0dca0dd41f9baf705e48f3b6c101f8203f906e906f20fc69c618c6e5311d3c1fb1e240027a0f83fd1786fc37e1fc42a9e69703f63c48004ec1b81f800009d82e0dcc5706ee0fc00004de05e8c9d031d2b3a5605677607ec7824002b8ec0fc00004da075a5b07e32d674c0000567457ba310c1f18095ec746a183e301581f9d0a2ddb2bd8e8d4307c203a0ff41fa86ee86f43f679a9d9d13b682aa7417376c81fb4837483f6b0627a058864c4155228726bdd18860f6c04180fcea37824e9984dd047dccde07e500100293ad16dc4e8cd50716158d193a063a56e9581490ed3a1d),
  (0x306c2531342f48585c485770afa6e2bb8,0x3d614b62eb127c07f8fdb3837707e4b293b698a75b06d3251a04a1c76fd24d00dd50395b32d35fb0f1b9539863f95cbbbd7541f3a30fdb03f30dc414beb8c9a70fdf03f70dcccccdc9ea59863f94aa69fa741f3a20df86f437581faa2de83441ff0fe87e4416c1fc260fef243420ff87f43f3a063a574ac089e0360fdda6f1042aa46b9641fb83f507e000044d01581fa528cdf6586889a483f000013a1707ea0fce818e95d2b022580ac0fd5b31234f439031783f63c1200159f07fbc37e1bf0fd551d959e53e6027251),
  (0x8c2949e62d502a5a3f2b32306a452c328,0x3412800004c41000013b064020048a075eab55065a9abba43f483f0f2545a159ccf3a5708b577c3d58046f330e95c22d7df0f5601c7e707e3c95155a674540cb183354931e12001490a58c19ba02c46fb09610fcd20de41f923f7258b3a20ff87f43f6a4534d836c60ad6b606fb409893eb0a5b175b13e0ff1fb6706ee0fc76529645b4e8207fe0ff41fe9f5346c1b6302eb5b037da04b09),
  (0xc8a77f58d9757c7268a275a7955b6f778,0x3620fd101fb1e120014921ba41bc83f31e120014c4c1255cb674d883f4407e4374837907e63c24002889a600f1596db107e106e20dc207e0f5a9ab417bf9d287ea9a03fa1be83716aad90fd207e000014921bb1e240026c220dc41fbc2003e4805a68016e9b107e880fd521bc837907e600beb6c20fc20dc41b883f1b56a6add401e74df0fc701fe37706ee0fc778171294d8f648005538043509bf4a19d6c87e103f086e20dc41fbc2003df80470aa86c934de3f783fc6fc37e1f98ae3510965b21fe40fc21bc837907ef0800f7601d4a5d3bbe7a778ff87ec6f8bf17f0df87ea2a7bb34a244623a43fc7e8fc61fec626a9643420fdc3fa1fa42d83f2c626a9646818ba2c8040091c0b7711d506d7e4),
  (0x44940caa64d2fc482e3f20d28772eb1a1c839,0x6943fe53407f437d06ef614007f100930534025000013705e209eeb400000a62000026a08a25da9307e880ff420de41bb58313d02c43266097d4e438cef87f703fc6ec5f8bdc1bb83f1c3df7abc60823ad90fd207e000026890dc20dc41fbc2003f3805a9eb36848451a2cf674065286acb4d3620fd101faa4374837907e9ddee84b6c20fc20dc41b883f1b742200f297988e9be1f8e03fc6ec5f8bdc1bb83f76ef1f4d696dbe1fb86fc37f07e3f5572e90f4f9d0c7890009d8362d83f08aa69b47ea940fd1b800009c83437a1fbd85001f5c034ad0ff9f5b21fa40fc000029243763c48004dc1106e20fde1001f5402c7848005185aa9cd3e4e9ba1f8a03f551b941ba83f128777c492),
  (0x24a48fcbc3d29558ab4dc6074ca7bb5102919,0x690fd8fd1f8c3fac0a3461fb1e240027e098be2b0dee16c1f8df534d0af2b0fec1fcc02004ea0599ac5404a92000014a163c2400292c3f581fcc02004e6074a7f4fc67432b0fd607f3008013881d7704c732d6f1faa703fd71bf0df87e000026c2a57f5ef4954ed1f8a07e46f437a1fbd85001e0a0094736f1edac9ced1f940fd1ba86f43f7b0a003c0c013ce5f2b8ada39df0fcf01fe373837707e0000268acbe57111df368e9a2184018042bdd38860ffe012bd8e9d4307ff00b0fcae9a018401807e82c59b8a5a014294610829269b47e503f551ba86f43f7b0a003fd80400004d85e6a01cbe65b21fa40fd8f09000a490dc20dc41fbc2003fc8058f1200132163a18d215aa74d90fd207e4370837107ef0800fee0163c48004f162ba7421434b743fd3407e8dca0dd41f9b54185cfaf3b620fc20dc41b883f0ea6866554675116b71),
  (0xdc942ac84278d43183c4d533370e9558352267ea,0x1ae55141976a2d340000274200002660b1e24002742161af9c4a620f0fd8f04800567c1fee37e1bf0fd5538fd4126ccf87c1ffc0ff1b9c1bb83fd76db905a34ce87c1fb1e09000acfc0ff786fe0dd5b6e416453b60000268883f081f90dc20dc41fbc2003c9c01d62c0b0aa5de73b000009c840fc101f8837081bbc2003c940155a35b0fb2a88ebd487e2de756926b6c78480053849400023580b9358334ce24ae117a37ff91ac05af189880b10ca7092e19d9c0cb6c78480052849400023480b9358334ce24ae117a37ff91a405b5e31310162194a1a5619d9c0ce86679d2b845abbe1e3a008de661d2b845afbe1e3a00e3f2de6c1126aa63c24002842259400023280c86699d2b845b2ef88ca022ae19d76aca9263c240029880000298ca000118c054428cd33a5708b6cbbe293219a674ae116cbbe2318094ac33aed59d00bd27651c296ce87fa0fda377437a1fb6f58ce112098e74af1d04e9311ea7902e01695e3989d2623d4f205c02d2bc7113a4c47a9e40b804a37b1d26f4387898028fda578c4e9311e27902e01507ed2bc6413a4c47a9e40b804af63a550c1e2600cb51216fab72),
  (0x44154b6391c1791c8c5d408fb107640c9c4a9,0x1a483f707ea0fc0001161d4b03f88ed8c25a2800801444cf0d7c22d9907f400400a4bd7b5b5b153a660daa75648b2c607ae63065869d21f9102e3f47e30fcbd99434000111e01907ee0fd41faa15607eb528e8d21f80002234038fd1f8c530fda00363a64d000004c41107e00004a20787f43f25b07e3b33720201cb1e1200146810000051a065000088900e9af189880b10ca340a99c9c64c56f011907ee0fd41feac0fd9514ca87429998eb0641494f416a79258135e320a4a620b53c92c0924a010c24b025b762e690a6ba28e8c78480050e0470b280004418046bc626202c43287026d637d85ede51163c24002850200000a140ca00011020169af189880b10ca140b4659b061695331cf4af87043e3f9d19d47377a6812e6dc37af71),
  (0xa1ea866d6774cb87672e83cb7178808f8,0x3443fc7e8fd120004560611c0002520987eeb56b508e0001270441fb87f43f249a578e22729886f53ca3a03b60fc6cd1024c83f707ea0fc000113812c0fd23b569733a43f63f47e8c280011281187ef8d21fb1fa3f4480011181187ef9a020ff87f43f0000442075b07ea5d07e0000144787f43f249a578e22729886f53ca2603b60fc73160ff87f43f0000474100000a4d83fa2192e8040ffc1fe83f000046c18c0adac2aab450b76d1fa3f281fb46ee86f43f6deaaf7f64c4cf3a57094ef07ad8028bccc3a57095ef07ad802b03f3517edd083fe1fd0fe30a00044c16b54746887f8fd1fa24000888261fbb5aa3a68a883fe1fd0fc00011e1583f522d51d43f00000a4e3f47e89000234261fb55cdb49),
  (0x3f1991a8435964da642e9f512af5ebbde7129,0x1a683f0407faf0dd206e5037581bb3d56ce1fc40fda07fab03f7fa23fbba1f883f637106f4370c0fcc1badd63de89d6e87e20ff1b8837a1b8c0fcc1bb3755ad9e3f907ea0fc61fba2233ef2b3a50fe87ea1fe83f2676c34d18df1be3770df87e33c466481963fc7ec7ec7e0e6ae50584fbcef0dc86f42f181fa691b9203441ba2f7f01685f437a1fa6fe15ec81a437c6e8dc0202983f61bb9d3c5e5dff20d21bd42e3746e000087f00983f61b9b8ec0e9975e621bca43fc7e8fd1850002330210a61fb9dce0db7bd3cb2b88d0000254243fc7e8fd120004620611c00025e0987ee81ce0db7bd3cb2b89a0000498487eae3f47e8c280011781000025a0987ef4ffacec7a62e57bd8a44243f94e11f0000a4e3f47e8900022d0308e00012b04c3f77478ca0d0d6a391d5d1),
  (0x63a9d07aa4a1c5d6d381c985668faa6d8,0xd083f107e107f103f2c2b30a9a683f0407eb784400524125e1ba40de450c07e2c2a94d8000159da1f883f571b8837a1b80000531181f983759cb07da1f883f78ddd0dc303f306e7311ca27743f107f8dc41bd0dc0000292303f306e72f712274d07e080fd6f08800a10f0dd206e4a5037581bbdadd0fc41f80000531c6e20de86e000014e154607ec3779cc5e87e20fd6f08800a238dc41ba86eb7844005284303f306f2746af7a1f883f5bc22002938dc41ba86eb7844005184607e60de4a88f6eb743f107eae37106f437181fb0dcb32b743f107f8dc41b8000052686eb784400531181f98372a9dd5badd0fc41fe37106f4370c0fcc1ba34e9adbc7f20fd41f8307f0b5b172275ba1f883fc6e20de86fa8c0fcc1bbd926dd6e87e20ff71b8837a1b80000511181f98373aac4493b3c7f20fca0fc307eff0c50c1d9),
  (0x3a7d9092664e3860564069403e63657f8,0x1a6a92b04a3c58d719300005263260000a62c11b6777f275b7c3f78dc41ba8376c607e60dde5b99ce4b6f87ef86f20df41bb6303f306eb6ff36bd59d383f707ee0fc701f91b98a44b3383f0735fd822920f9d6c9598941c6b4d6e32c00013c5988d8542312d6c00004d1662494ac32676606b8ca04a940e75c1fb83f1c07e380fc908b1849ad981aefbe43cba5b3314cdf7c87974e8837106e20dc206f0eb27920da1bd0dd437d07ea7c4d323486841f883f083f081f87a7162ca0d6888),
  (0x3ca5c9c5d35b3d1a653711c98582be6f1a599,0xa1fd0fd43fa1f92225d167a8f5a128ee37c6f8dd8d18948350c8640f0df87e65b4a0dc7f8fd8ff87e2a169434106e20de9441bc83745a51a083f107e107e103f0e711060934571be37000024438dd8d18948350c8440b837707e4c780ddd9508000293c3fe1fb87fc3f1555748e20a2e74c7f8fd8fd8fc6ddcf9ce7ae5c3fe1fb87ee1f8d4ef461351108ef0ff87ee1fbc0fcd8d186ec3730dd96c1f8cd0c3f61fb0fd87e6775bfac3f61feb0fd87e7b8eb393a72d4d30ce24be93623fff201026534627526c43abe40204e7a9a619c495d26c47ffe402054d18a93620d4f2010247caa21f66796a69867125f49b11fff90f04ca68c4ea4d88757c878273d4d30ce24ae93623fff21e0a9a31526c41a9e43c13e0aa822153a16f110013e1f07fca0c14),
  (0xb76cdfcf8ecca4c779a36c5d5b6caf7e8,0x783f081fb83f907e000014c7c1b840df4607e50f338619f07e103fdd07f60fc6a75412da9e1f883fc7e43fc6e43773cc74ac32b0293437307ec3771d4ea783753be0fc207ee0fe41fade110014c7c1b840df5d06f60dd1f96064ade08800acf83f081fee83fb07e30f338099e1f883fc7e43f5bc22002938dc86ea1b983f61b98ea753ede29de1f883fc7e43fd71b90de86e60fd86e76642da32e1f883fc7e43fc6e43700000a23437d307ec3729cee53e2153b6dc1fc83fa1f8c3f7450b0229fc39de1f883fc7e43fc6e437a1b8c1fb0dde4f65819a5e0fc207fa0fec1f9b57f680b6f3a20fc41f841f840fc1bad28d70ff87ee1ff83f151be769a107e20fc20fe207e2af0d8fa25c3fe1fb87f29c22c68c4a479a86525e07e3c68b91367450de86e000104686fa0fc586a56032),
  (0x82476a81844944868173cfa3f8a4f6a18,0x81fade08800acf83fd0cde9b8dca420c74da25fe97fb4e4428c203f3e03fab0783d4aad20d0e3acc383a516b23c428580f74a2824c6e4d661c1d28b591e20c2c1ad5e1cc8a8422dd5ca33091e0e05818e870e60c5db998828edf03f481bbc1ba8371c39831771e2c0a387ec3f30fd87e4388ded973077720191d21b90dc86f10a20dc41fd20ad5c1ac6f8df1bb1a312906a1909c0786fc3f63462520d4320f02c6c3443721b84290dc00020d0320de41f8000425015c698df1b800012f071bb1a312906a1908c05c1bb83f63462520d4320b02b4aa6f0fc41fe3f21fab8dc86f437a5307ec375ac269d70fc41fe3f21f800005271b90dd6f08800a4d0dc000028c260fd86f4584d3bbc3f107f8fc87f8dc86f43725307ec3757e58c92),
  (0xb55c6c69624d545a3565703029787c598,0x41f883f5148384a2d72438a6e0220fc20fc6a5ba883ea74e1bf0df86fe0dd23900c93420fc41f841fa207e35943b3acb87fc3fe1ff83fd53db4ce0d453c3fe1fb87fe0fcf6d3d581d4ee37c6f8dce0ddc1fcc3787fc3fe1fbc1f90d2aa3645e1ff0ff87e781f9a554d01af2b9453fd680000144400002942544fb72607ef07e00000a48c0fc3ebd0396740a86198e049d9f5e80333a783f106e706f4370d67026ffe60458fc86ec6e8dcc3f672cfbf8e47f06a3a0607e303f181fa8663712),
  (0x7f6d9e7c5b8d8f8a73676c6e6b6282f08,0x20fc41f841f8207e51cd0a3905462198eb1fe3fc7e707e8ae6346edb111340000248e37c6f8ddc1bb83f24092e958a16c62a1fd0fd43f50fca3a899717285e0551da1fd0fd43f683f0e2b02d1a106e20dc00011e121b92c837907e7ac0b4d041f883f107e081fa601002789b30883f2507e20ff441fa207e9804009a299563536cd0fe87ea1fa87e49ae426bc340a11d31be37c6e706ee0fc906c7849a70ff87ee1ff0fc846456c54ea520fe41fa41fc83f0b2ec0f7c8dce8837106e6290dd20de41ff8550d107e20fc41f8207e37dab3a3400008f0e37c6f8ddc37e1feb14b5674d28a41c2516b921c53901000046871be37c6e706ee0fc00004d147e19092),
  (0x52662d5094cdf28aa1b2e68d98a7acb78,0x340607e303f181fa1faba81fade08800ace83fd141a4d274d9ee6acc33080fce80fecf6d661353b10b437a1bd0df41bc1828010ac052e238921a43721bf8a00008bc090dc41b883f802004290153cdc0cc8d48d21b90dc0000968200008b4090df9641bc83f80200427017ae4e11e1a21134a1fd0fe87ed07e256bcf609e38710faa2a1fd0ff687e681f80000298bb9f09fc960624838c3f21fe90fd20fd3940400990a6f03706853c40d40923c3fe1ff0fe65a122382a4df921c546805e07e3be0d48ac6e22f51aae8e8b03f581f983f0c07ef6511ff298aacbb8a420e37c6f8ddc37e1f8d206e0d0a72e7f752474940000970e37c6f8ddc37e1fa29be850811d1e626820fc41f800009e220fc103f0e2c529039b125ed714d1d000024c38df1be373837707e488c99cd92370a3d91),
  (0x57305f6a2c86d48084858abf80867c838,0x1a20fc41f883f440fc65a53406be2b92d2b400000a22000014d04a70b6c0fda0fc0000149181f8a0f4613a051423f5f5b107e437de1ba372aca303f61bbc66f76ec41f8837e1ba372de08800acade08800a908c0fcc1bad683d924ec101f840df7c1ba837d4606e2823a04ec41f8837de1ba370c0fcc1bb7bdd204cec41f8837e1ba370c0fcc1ba97a002f3a7620fc41bf0dd1be95181f98377a5046509c41f8837e1ba3773cc74ac19581590607e60de51eed4b333b0407e9037df06ea0dd606edeea55133b107e20df86e8dc181f983772f3cc9274eb620fc86ee1ba370303f61bbc93ecd6c41f883770dd1b8181f98375ad1b0809),
  (0xd4d1fea4d4a670ac78637771bb736ef78,0x6f83f081fc83f081bade11001461381bb40dd95b01fac0dd1260d6f0fc41f90fc86e00001421c6f437b07eaea303f306ef35587c2787e20fc87e4375bc2200298f0dd41bac0fd6f04400564303f306eb5105b64d9db881fbc0fda07e33a8080c1445607efd0bd29159e1f883f21f90dd6f08800a4f0dd41b9607e303f306e630bd28259de1f883f21f90dd5c6f437b07e303f306e4562284b6e41fb83f507e0c1fbabf1bf2267787e20fc87e437e1ba837581f8607e60dc8dfe592cb620fdc1fa83f0307f1b6711c6aa5e7441f883f107e081f838884b46b86fc37c6e706ee0fe9560ca9d064d083f107e20fd103f357832a74195116422001188161bb0dc00004c8586fb60fc2d771376e9b07f60fd60fec1f955ccdbdbef823a70ff87ee1fbc1f83f11c53666970ff87ee1f928a9c251f0430a5900bc0fc749b448311581448631a563d8b31),
  (0x539b8bb7e22ed1a8d931244b4aa7ea9164c49,0xa1fd0fc0000288d0fcd03f4c02004c876a5534beb3c37e1be373837707e97f2474514e9e0ffc1ff0fcf03f260aceb963819874be936ff7c426804c3831d49b5d1e213402e78e0661d2ba4dbfdf109a010e0ca4da687109a010732a7c9359d141fa83f283f529e6aa1b97069887125f35311fffc8be023341a413a6a622eaf917c04373e0d310e24ae6a623fff917c0470690535311353c8be028cc279d46460000ae3ab2110008ba02c3761b986e0000264360fc2e4a024e98cd06904e9a988babe45b0131c1a414d4c44d4f22d80a62509e4b4c3761b986eb07e12aeeaad9c3f61fb0fd607f088208420804f7f23493b4e9c37e1be37706ee0fd9829bc3f107e43f21babc37506eb03f65181f98375b30570fc41f90fc86e0000149e1ba8375bc2200292b03f00000a108c0fcc1bd0cc17787e20fc87e437e1ba837581fea303f306ecdceebc1f840fe41f840dc0000288f837d06fa180fcd586e49db907ee0fd41f866834827514c45d5f225808c3f7c5587189),
  (0x38285ca5c4e28a166132a80c46c5db3da8939,0x81fb87fa0fd60fca868b1fa69011d46e8ddc546e506ea0fe0c1400871008702ac22868837106ec8440022a090dd20de41fc010021bc02c84400221403108a3687f43fa1fb41f94ad8845375107e20fc41f8207e464c8710009b0b662976a90000144687f43fda1f9a07e00000990c5b4e789c8440023e80b0dd86e000047d0161baa8520e0c9c5bb3438a9080360fc24a685733b43fa1fa87e681f88895821283f107e107e881f888fde792ce9908800471c6f8dc00011c71bf0df87e524bf7a6ac1fd83f61fac0fcefbbc32507e20fc20fc20fc1bdb4bd73253a43721b90dc20dc41fc0100216c02c8440023880b256943486e437c8521ba41bc83f8020042c80590880046f0198ec40246800012b81a1bd0dd1bd2a837507e38344c44c4323680ac7620126943fa1feb43f683f4c02004d84755d688fb2),
  (0xc85fb9a8f7a5b159e0d17bcda8c86ea78,0x83fa1f90fd1f90de938d020053c1c6e8dc60fd86e719d2551981fb87fa0fd60fc633a477b3a43721b8437906f20fe0080100f0059088004528061314d107e43fa1f90dd5c6f437507f4a60fd86eb68877a83f21fd0fc86e0000149c6f4375bc2200292a0fc000028c260fd86f468877ba20fc87f43f21be37a1ba83f25307ec37683c7b1281fc83fd07e103700000a63c37d06fa303f287af7eacc0fdc3fd583f1a9fd71c8a60fc87f43f21be37a1bb9e63a561958149507e60fd86ee4a9fa52cca74207f20ff41f840dd6f08800a63c37281beb503fb06eb06fb92503f5bc1100159e1feac1f8c3d72b8660fc87f43f21bade1100149c6f437283f307ec373254fdc20e53a20fc87f43f21beb8de86ea0fcc1fb0dcef372266507e43fa1f90df1bd0dc0000288a83fd307ec372a4ef8b45a53b720ff1fd0fc30fdd33be45cf74e883f21fd0fc86f8de86e8fcc3f61bae6526da1e72),
  (0x22118b8763a1b4ce6d59c4e154e68ac556d79,0x6a1f9fcbe4f1f18006e3721ff0ff87eb001b8fd13b0ff1be2fc4e7d801a8bd13a2721790dc87e51802a97006e2fc4e000c28400713f0bf87e1806e2f45ec3fc701513983f6179e03717a2f61fa27307ec37617a60690bc85e8bc9405a17d0de87e78366151ba3724151bd0de87f060a00408c01720552c028690dc86ec8440022380800023102437106e20fe0080102100590880045b8055357f68d000045e051ba3700004450146e22a837507f060a00407c01000045a80570e78893486e437642200110c040001168121bc64c8710009f0c837907f0040080e802c8440022cc0315f0f60b283fa1f90fd1f90dd6f044005671ba37dd4c1fb0dd4d646bc5674c0ff41fc83f507e1037d5786fa0dc607e5758a2f704e60fe87e43f47e437c6e8dda60fd86eb4dbdceec5a88c0ff41fc83f507e10375bc1100159e1be837d56c1badd628bdbff9),
  (0x517,0x1a87c84e42f21fc5c6000)]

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
  let block := rowBlocks[i/16]?.getD (0,0)
  let bits := finiteRowWord block (i%16)
  decodeSubsetRow 21 i (bases[k]?.getD 0) bits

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

private def rowBlocks : Array (ℕ × ℕ) := #[
  (0xbd63726282d4abb57c8180797492697c8,0x44722390fc87e10dc42f2178837107e211e0f8cb902316e7441ff0fd43f583f5c70414d9423f11e88e0c477450f197f2e5223a20df86ea1b86047b06e5214692883fe1fd0fdcab047b07ee76d32449a107fc3f000013c687e7c8e85324ac04e85608f60fddaec10806534641fb83fd507e000013610c08eb03f3bb297d50a60ff87e50fcf91d0a649580990ac11ec1fd2b547618b53b20fdc1f941f83023ac0fdbe7f6e0c9a907ee0fca0fc1811d607f75590f0a52908ee11ca11c184724463a74920fde31d107fc3fa1f8b047b07eece84e6f3268207fe0fd5d07fb03f7cd8516669411fc23b423d01000293b04727b5f2bf776f3a02047f823f411d6eab1b0b4f283fe1fa87e2c11ec1fce577aa01ca79),
  (0x7aa693a6ce98b3a9b3966974a9b0aebe8,0x38473847383fc6f8dce07eb19781559df08fc3fc7ec6ec5f8bdc1bb83f708eab4c7ca92cb88fc47387ee1bf0dfc1ff84723363b752774ee847a1feb43f50de85f42fd06fa0fd94e5fc1fe6508e43f21f8000028890dc42f2178837107e211f60d4aa059b94c11c41f883f106e20bc417840ddaaa6de8817ce8411c41f883f10dc42f217c837907f211da95a3dafd28470847083f0837106e103f082389558229fca0288e884721f90fc21b885e42f106e20fc423c1a9076babd288e223887e21b90dc41f88470777f742d5ece7487f8fca1f83047307e7cc1569a43fc7e50fd4a1823983fd0fe002591f23e3fdc7f8dd8bf17f0df87fc4755cf253da7d9e23f11f87f8fd8dd8bf17b837707ee11f5eed5fe9d29a23d11e87fb43f50de85f42fd06fa0fd54bb53d729a611c423883f107e21b885e42f906f20fe423be330d71c7b9),
  (0x4c1c8b49c65aece6aa50270c67f56b1595039,0xdd823ec11cb03f61bb0dd607eb04798dc4b232811c207e103f0408e25b2934d56a74207e103f081b840dc2928d08238411c103f106e20dc207e1047258634bb4d5847b08eb07ec3761bd83fb08f090c4d4d220c9e3290f304251047d8823a207e20dc41bc40fe208e0000268b468d31d66047040fc207e0811c5b652b3ec74e820470823840fc206e10370407e104795912e8eb49ab08ec4730fd86ec37b07ec47245a037df73e045611d88e61fb0dd86f60fd88ea42d01befb9f023b8dd8bf85fc37e2382aed4483486e45e5047a17d0de87e9ad0b4d548690df1ba86f30477850c08e303f61ba70908f821e2235f2900013b0441ff0fec5d07e000049a046584cbbbc945a89bc47c7fae3fc6ec5f8bf86fc3fe23b2b9966ca5350240ca391708f8fc0000288e3fdc6ec5f8bdc1bb83f708e0000142167b76daf5140f4826b1),
  (0x94a3f0a1a49e969d7a9b83309e8281918,0x6c83f11641fa41ba41bc83f908e000048a04668847a23abc47107e106e4ab047307fc377383d5a847a23f11c000029220fc20ddf13a14c29580a62b047707fc3772d763a09d908ea11dc23b41fa41b86047f07ee0ddbf08ac94847508ee11da0fd20dc30238c0fdc1bc8a4168cce8847a23f11c41f841b9608ee0ff86eeafadc725047d08fe11f5207e1037581ff83738faed18cc23d11f88e107e106e5823b83fe1bd22c57f34674208e1047040fc103f0823b9612154d882392c411d103f440fe208e000013a1917af54c7608fb0472c0fd607eb047d56d45b2743c4950c88676211de11d43f08379823983fe1b992ed5ece8e9d60408e081f840fc102387fe715e6354b60408e081f840fc10238a3b9c5798d53a0811c10238203f081b840dc101fe9ca0524),
  (0x74939a88817f8c968754d1ead6825c918,0x344238847083f040fc208ea58685534423ea211c20fd103f8823800004d8745ebd408ef88a0002b2b047d081f800023208b6a2d93b48f91c47e21b8c23b0ff1b9de4a80e0b3ac1047040fc207e0811c3e79c5798d52d8208e081f840fc10238a4b9c5798d53a10470823840fc206e10370407f13940a49b611ec23987ec3761bac0fd608f1cc28eb2e960411c207e103f0408e3ea9dd3a2124d11d107e20fc41b840dd2928d108e211c20fc41b8837081f8411cc74298f12b813d81841a5da6988ec4730fd86ec37b07f611e1230ce81298f6a6dbe64f2064d0f3042508fa211c20fc41b8837881fc411cc74298f12b813b8188d1a63ace0208e081f840fc10238f8bb4da9e1673b60fc20dc1808e3037090a1a20fc41f841b841b883f108e70b01077ca48),
  (0x699dda10667368ec73472a55a8e5a23d1aa59,0x9a000124e01e1b8000124e01e1bef0bf85fc37e238cbdfffc01c9be0fde0fde0ddc1b99238b54f341137c23883fb08e703fa1fb84754c238c0fe4923b1c466231ab7c8bc23883fb08e703fa1fb8477c8e85312560292611d607ef7753b2d9aed2b31d4b1df08e20fec239c0fe87ee11cc23ac0fccf083dcbea431e1c758be08e103fd823ae03fd07f70479823a603f483a3816edf93a2c7ed1d61f886f30478850c08e303f61bac3487e43f10dc20dc41f884728582c690fc4521f886e906f20fe42380001218159a1047908ef8940005086c2392840fc00011581170a88e91f23ea3f10dd500000a62308f8ff1bc5263a5c4c4748f91d1f886e0c23b0ff1bbd9cec2763311d23e4723f10ddf128000a48c23b0ff1bbd5cec0e3b3a44748f91c47e21b8c23b0ff1b9d9f5b8e4a23a47c8e23f10df4611d87f8dda3ebb463308f447e23841f8837311cc1ff0ddab2aca10ed911),
  (0x703111d31349f164e94d93546b862a71946f9,0xd108e43f21f886e106e20fc423b62440014462400102a016c6fffe12d08f43f9d1b28f88002b3028fc8dca0dd41fa84731ef23059dd08f43f50fe86fa0dc0002044025bf4be4a11c87f388e54809a9f910655e0487e21b841b883f108f38c254189a9f910655e05d21303acb3a43fe1f88fc1823983f3e75134d21ff0fc47e72050c11cc1fe8818d1291d23a3fd47e46ea1bd0fe88ea8000404806256d4502623911c87e43f10dc20dc41f88476c4440015989000403805b64a864333447a23d0fd43fa1be837000080500949506e967787ee1fb86ee0ddaea9be11df248000a6220fec23eb43f000024c2216ceb88e43f623f0fd1fe47d00000a22a3b0fe4b15e864142e788e43f623f0fd1fe477c92000292a3983f7bbb133f9f01823bc4721fb11dc3f47f91d47307e78bf9a07ebfe5c4721fb11dc3f47f91cd2a20030508547307f165509c935788e8837e1fa86e1811cc1bf0bca428),
  (0x411a97e9a56a0cb8c952a3d268f7ea5555399,0x1a437c7e46f611fe14608e60ff1be2f3c6e379171bc42e2fe17f0df88e195c7fb8fc971bcc20004de0786fc3fe23cc80004dc16c56ab787f8ff5c6e706ee0fdc23cc80004d4188aafae23b83f7c89000159107f611f687e00004ae042acaee47c7e43f62388fc1823983f3b5c74549de2399788ee1fb83f38653af08ee0ddf22400056441bd83fdf07f437060238c0dc6b128a4f81fec83f5823fc11d41f9506023ec0fd43d15196787e43f623f11d1f947307ef382c9e0eef08f0fc87ec4764747e51cc1fd1d396a18093e11de1fb87ec6f3080013d05c1bb83ff0123025e11fc1fd1f29bb32002830220fec23d26e84800a0c0d0fc000091c085c96c49d7ca40004f8441ff83fe5a1f8000122810f4a6d11d1faa8fc8dd437a1fd11c9400020640312f54b508e43f6c4880029243f4e919780002b702437106e20fc423b62440014c62400102e015ad4cd5c9),
  (0x816e7fa9708e7e8e7186b471cd795dc98,0x1be11f1be376373837707ee11d567b05ae1ff0fce1fbc1ff847251678a9277423eb437a1ba86fa0df41fb293d63d42390dc86e00000a224370837107e211f62d533682608e20dc41b8837081bb4261a93674208e20dc41b886e906f20fe423e709a11283f107e107e081f8411c49baa415fba7442390dc86e10dc20dc41f88478e701809287e43f10fc20fc42383a923dcb2ce8837e1bead06ecc0474c07eb0376c4869a21be3700001345437260470c08e303f306e7703298250ff1f943f03047307e7f1a04ac59c9ca30f1000a450090df1ba86e4c08e1811c607e60ddb1b7992691bf11d17984761fe37c5e6acddd0371fb902e37e1b8f4bf3e641b020008370090dc8bca08f42fa1bd0fe88e7829dc320b90390),
  (0x4ca55225735a2dcf35453119ac53b1f970639,0x6840fc207e103f0407e10478c9be4ef34f495134c3f61f987f60fd88e48b8ec7d5f1b0d0da4587ec3f30fec1fb11d482e3b1f57c6c343691dc5f8bd8bf85fc37e23861a42f2179179411e85f437a1f963486f8df550dd3023f286047181f983762e690df1b800009a2a1bb204400268a6047000013a10c08e303f306eb74aa4000052840000294220ff87e7a4a337a150f9580a6f00e83f3d2519bd0a67cac053780429346e90df1ba86e9811c9430238c0fcc1bac3a9480000a10841ff0ff741f9e728c1e8533e56029ac0210ef35a21be377b0e8540cac04d150de608e1811c607ec373981eed9286f8ddec3a15032b013950de608e0c08e303f61b9827483ace883fe1fb2044002760e83fb143829bc47d71be37c6ee1bf0ff88ecae6b15708e000014471be37dc6e706ee0fdc23800005085a9fd6f07ee0fce0fce07e91ef47d59),
  (0x502c95edd58add0079349f1005a3c2b12f359,0x369441f883f083f440fe208e000013105e2221c4a23a4747f8ff48dd608e42f54608e60ff1be2f63d4d5d88e91d1fe3f237582390bf4608e60ff1be2f7b6a2e9308f447107fc3f640220015950df5b023882f581f9837e17b5b5118988e91d1fe3fd237b08e8bc608e60ff1be2f392a0968cc4748e8ff1f91bac11c85e1823983fc6f8bd6ed53fa969d08238411c10470411c246ef268717f28238411c10470411c521bbc9a1c5fce840fc207e103f0407fe74af8934208e10470208e0811c49e6193fc94ac1fd83f30fd607ec478b932544155c47441b8837106e1037668fe8d107e20fc20fc207e1047258f347f4d30fd87e61fd83fb08f190c4d4e220c9e3268797a92d107e20fc20fe207f104700001345e3f5ddd33611c208e20fd87ef8b2039000abd00841bbe301c00055e8073023c6047981fb0dcf2dbb6db869),
  (0xabfba7bb84fd91a1d0a6abb2c9ac947c8,0x690fd1fe3f548dd608e42fe51823983fc6f8bd8d70a87e8ff1f800005248dd9011000a4ac11c85e000014a11823983fc6f8be8d70ba43f47f8fc8dd608e42f651823983fc6f8bda125ea0fe87fc3f00000a10e8837d685e1811cc1bf0bcabb2924c847508ee11da0ff641bb83748a40534cc3f47f8fd1bbe063950a63963bbc1445608e42f0608e60ff1be2f7ac51f3ca6623a47c8ea1f84370c23b0ff1bc26290140b3a211e88fc476404400284220fc9686fc3718469a83fa1ff0fd900880056420df5b023882f581f9837e17a4c75e0987e8ff1fe91bd84745e3047307f8df17939d844b661fa3fc7e46eb0472178608e60ff1be2f71680c3a14e883fa1ff0fd508376c08e20bd607e60df85e8fae58250fd1fe3f00000a491b9608e42f1823983fc6f8bce9147ddcd9d21fa3fc7e46e582390bc608e60ff1be2f963b846b288e91f23943f10dc611d87f8dcbec8fcd1fe9d107e20fc20fc103f08238c58face34),
  (0x381516f0a57afd56b93b2d9a0d159acd06af9,0x87f8fc47e0c23b0fe99b220ebbe9d70df86ee1bb8374952b4de1f90dd87eaf0dd1bb83f651823983f61bb1ad76a4b65c3f21bb0fc0000293c3746ec808800525c1f800005084608e60fd86f465aed496cef0fc86ec3fe1ba37707fa8c11cc1fb0ddb368198452f07e20dec1f80000511f06f437d0c08e30372b58e36e2e73c4721fb11dc1fa3f64728e60fe1555f6d47efb03d477c23883fb08ec808800531a1feb704798238e6cd8ef5a508e3c11e88ed58239662be72c6abcfc11c207fb0473e03fd07eb823b603fa5c4f1acdd0fe63be0fc41bd83f54e06f437707e611e607e303766ac952307aacc5c3f21bb0fc0000293c3746ec7f47307ec373b557da20d6afee51de1f90dd87fc3746ec7f47307ec37683287b3177ea545c4721fb11ce0fd1fe4751cc1f965e9bfbad49ed63fa47486e43710dc20dc41f8847d858b944f4684290dc86e21ba41bc83f908e00004b204ddc456a64),
  (0x3c1c8a4cb3928e40d75921a2c86579f918759,0x1480000a30841ff83f50fc1807f5ab3a43fe1f91f80c11cc1fc3c0f698941ff83f50ff42556801330df86e46ef81d0a6195809ca60470c08e303f61bbdcaab6f067441ff83f64088004f8687fca1c14da23aa8dd1b91ba86f43fa2392800023e80c8ac5508ed92100052486e43752000029502437106e20fc423b64840014c6420008f602b7a191ba211c86e43710dc20dc41f88476c90800288c840011e405b9eb6eb423d1b2c2000a440a3746e46e506ea0fd42395b2f749dd08ea1bd0de86fa0dc00011d4049e956a11e43a444d4f110651a0486e43710dc20dc41f8847946831353c441946817354ccbc9d106fc37d54376c08eb03fb06f1b1dd4934437c6e000026891b9608e3047307ec373cb9db98d941ff0fca1f8b047b07ec9bafe882e0f3a437c6e46e58238c11cc1fb0de1d2e2bac9a43fc7e23f0c23b0fcbb6441d77d2),
  (0x4a1d96299783164e9054a0daa763e2512ea19,0x6b86fc3763798400098602e0ddc1fc40490096f0ff87ee1ff83ff08e36255524e3346cb080028e8091ba3723750de87f44710f05561ba29d21bf0dc948dd30238c286047181fb0dd8b14a690df86e000027891bb204400278a60470000130810c08e303f61bac3bfd52000028102000014081107fe0fd900880056687fa15dabd261bf0dc00004e51bbe074298656027a0a60473c1e8530cac04e430238c0fd86ee48a510b0ce90df86e46e9811ec50c08e303f61bacae9a68837f06e0000272092d0dcc5060238c0dc607ef84a900001490420ffc1fed0fd50761dca2cc37e1bbd8742a0656026a091bcc11c1811c607ec37a08eee7e0aa61ff0fc47e0608e60fd9a3bb9f7529d21ff0ff523f03047307ecf73aa4eb287fc3f00000a2247fa0608e60fdefea31566986fc372374c08e0c08e303f61bccbe93d71573a437e1b91bcc11d506047181fb0de077430f17d2),
  (0x3d921007c262c4d8c28026234a52e2f972ba9,0x3517884744e89c85e43721f911c4b806b88fc3fd08fc3f7c06f11d17f0ffb815139847c6f8bf13a606f11d17f0fd13984761fe37c5f89d706e37c6efc0b8df86e386c4400117a0121790bc8bca08f42fa1bd0fe88f9829e36c5c5f8bd705c5fc2fe1bf11c3355c6f8dd971bcc20004d501e1bf0ff88f3400013905b35aaa4e37c6e000014216c908002938de6100026980f0df87fc479a00009b8349ad5dc6f8df5c6e706ee0fdc23cd00004d4198c27aa4e5840014b407486e437364840014b40486e906f20fe423cc524888322cc0317289b2764840014ac051ba3723750de87f44710e55d97d33a25e1ff0fdc3f707e90ca75c47e1b90dd87fbc3f46e9811d50c08e303f61bb12b128a4f11f86e43761ff0fd1ba6047d0c08e303f61ba43d15306783f107f611e6c8310009e40d0fe680002790210f454659),
  (0x7632a26993725576984ca419ab936a79449e9,0x2c23d84700000a4960fd86ec37b07f611df01896918a0ca3095c52a51c675d384000a220811c1023aa881f8837106f103f8823b7dca912e7c26312d33941949d823ec11df01896918a0ca49607ec3761bac0fd608ee290136b3ad823ec11cb03f61bb0dd607eb047763b9cfb28811c20fc41fa20472b23f3791a755b08f611d60fd86ec37b07f611ce8facfb2549b08f611dd384000a4ac1fb0dd86f60fec23a88facfb2740811c10238101f840dc206e080fde00dbe2cac11d608e581fb0dd86eb03f58239d71af46453bc47108e907e20dc95608ee0ff86f2a6e269ae238847483f106f191d0a6615809e2b047707fc378e8577812d708f211c503f906e000026886047181fb837592965b8cd047907e1823b83f25bb4adf1fa77c238847081f840dec23bc0ffc1bc1ad2fd79a4d711c88e107e20dd88ee0ff86e69ac6f34173888b88e447083f106e623b83fe1bd2558de682e7111),
  (0x221b4bc8c1da3180b14291490641e2b200a59,0x36089b329cfbe5d0475611c208e881f9607eecc989765ad910471608eeb6d3879454d823c411c2407e0c0470c07ef3909a6b35ce84a1e5d092a364d000004f17c0625a4c5064f1073def2f2d2847108ef80c4b498a0c9a2107e103f0823ec0d82eb05d8798238411df0189693141939081f8203f33824b62a3c88e8847108e041f840fc208e44eaee65ae934188e1c9278ae69e5808f78499f5c9a8c63b60fc207e481b83011c606e31a162b5000d48119aa8411c208e4a081f8837106e103f082388ae707e754908238411c0000298ba70800149040fc41b8837081f8411c000029c34383f3bb10478823aa881f8837106f103f8823d2b82e0092),
  (0x7bb6788c5fdcb3b7b69e908fae93d08c8,0x208e0823e8411c102399eec76d8ddfcd8476238411db0fd90dc3047307ec376821f7e3a854a63ac3f107e083718238c0fd86e646aa1ac3f107e083788518238c0fd86ea0f60891a00856a001ac80a73a257d9363260000a08222d8470823800009f82000049a0430238c9f5460f4b556238847483fa500000a708608e60fdd22bacceecfceb11c423a41fa3260000a508608e60fdd5da3115bafb11e9a10002b2c47108fa907e4a0c11cc1fc761cba56b7c474d6c1f840fc9037060238c0dc2baf8422de9831d6238847907e0608e60fdbce283a55f33051d823820472101fb603f88fdb3849c399aae388e211c907f19300005243047307f18ec347ae92408eaa6238847483f250c11cc1fbade47a5d7d72a4988e211dd384000a4a41f800005310c11cc1fd2af23d2ebeb9d311c423a41faa3047307f6dedf65b6ec22),
  (0x6f7594667485b3aad87cbd8cb37c82868,0xd61fb0fcc3fb07f611ce9503c449a081f840fd5081f8203f77da16c328238411ca02000524208e0811cdeb8c2f6be9d020470408e0823ada7cff6f4b0fd87e30fec1fb11d35a8a82dbda7441f883f0823883f081f8411c45856351a61fb0fec23b0fec1fd8477c0625a58a0c970bdb72fd3420fd5107f1047107f103f8823800012a1584a3612c3f00000a4b0fd608ec3f581fac11df018969628324c2b14b761d9d08238208ea8411c0811c6d7e5e63328238208e00001490823810239cce683060525465f9798cce82047020470823920478408ebb64bae7296c47223b0fc87ed90dd8c23983f61bc56cba8864dbf11d081f840fc208e103f0407ec68ea848d30fd87ec4761fd83fb08e467af64c9934c3f61fb11d87eb03f58239b6c5516252),
  (0xc69fec726c6e936c6f7ac3aea87073738,0xc3f61f8000052461fd83fb08ef80c4b48c5065184a95daeb275d384000a22103f081faa107f103f8823a424bd73e13189699ca0ca4d83fb07ef80c4b48c506524c3f581fac11d2bb2924eac1fd83f30fd607eb0478fb9942510478823842384239d91f9bbbd3aab0fd87e61fd83fb08e72c231d52587ec3f74e100029261fd83fb08ea2c231dd040fc207e081f8203f484fb712c3f61f987eb03f582392297444b3a20fc41f92841f840fc208fcae6a8a6987ec3f000013c4c3fb07f611df018969314193a1748713a83f107e0000268e841fc40fe208e000026c2762c35270fd87e187f60fec23be0312d26283264347035c9274207e103f041fc40fe208ee3a9d3560fec1f8c3f581fac11dc0f6c49411c208e0208e08238bac97a5bf29),
  (0x86a5570c7439dd424b30155328434a09aa7a9,0x6c208f20fd447106e41896f488a1c9bb00f11f87fc37934fffeca746d09fced7e0877208f9047640ff207e195c275a06bbd38fec591023c40fdb2408fab047b07f26a87f593bd96bb0a5fa399023c40fca811c206fe0ffc1baa8044d22280103c9ae6b1877208f9047640ff207e132e325e19a34a26b66411f208e3abde7febbee2eb8e2d823ec11f4b03f581fac11d47b2dd1d6978b4a48893c5f7fb34569becb1d0837105e20bc206e10475c0d30dd85ec2fb06f611c306b0dc41b8608e20bd1050c08e303f306ec2f3c3586e20dea14608e20bc302398376179636420004a6042c56a001aa40279aa883f107e4a107e103f082388ae4b8552441f883f00000a62e9c200052420fc207e104700000a70d12e17441f883f5420fe207f1047a5487dba),
  (0x521455ea9581fd1e7551b8e2c9d4f20142a09,0xd081f840fc906f62c837907f211de2001f1032814d008ad40036f80543d5d6ab211e423a41fa41fc8474e0420026e0d2b9d4e76898238411f4103f040fc208e9808009a82768da33e6cf5208001594823a411f4903f240fd208e12b8515c18cd83fb07faac1bed837b08e297c5e04a9d0408e0811e207e881fc411c4ab7c3c983f3b047d8238d81fec0fc6600eb158798238411c081f8207e10474c04004d8616142c96b3a211d5a23a83f08379906283d26287272402e11f87fc375b5d5db24ca11c0000293447507e106f194c871a04a641e9f3f3938e01708fc3fe1badedaea46769d908ea11c207e48371823b83f706edab23888a94847508e103f241b8c11dc1fb8376c0836651ff3a104708238207e081f8411dcae991269b10478823ea881fa207f1047000009d0c847b092a02000511a4e100028886b5000d860151a1bde99),
  (0x818d8d85a3a7374a6f397c695c81355c8,0x3223821f8c8f8fe14f2a5c86bba5cf2e3b104748238203f03023ac0fe64937f986f2847a23a83f0837e1ff0dda1c95bbd730a98e8847108e107e081f8411c22b9ad47c0934423884725083f440fe208e000013e16bf04b999501000298d27080014c41ad40037b8052c9cf5b629d1bbb1ca92ca73b484754e82ec0c9908ec847908e907f903f0f6b595acd2d00e868fbed9bce1fb0fc61bac1bd847131a831f88388ec847908e907f903f272c1141935b2423e411c77bf44d13d4ac23d847d30fd607eb0474cb8a9b0cb72ae20b4b425011d107f20dd611c3023d83738),
  (0xa8a3b1778aba6af68cbbbbc8c5c594a98,0x823a83f3847a1b80000526c23f0dd9d9a16bbe6511d108f447083fa1bb87f42f306fc2f2d011ad70de511d2391fa3763f45f4761fb0df17c3c0140d9f19d851d21f90dc6239847307ec37322651a1a43f21b8c47b85308e60fd86e92ca725646883f107e10df45906f20fe423bc4003e701674a1fd7d49a012b5000d150053248384ef394a103f8c8c000159d907e103775208001521b08e1811ec1b94b75be81bec2308fa447107e0611d87e6673ab478a8ff0630472423840fc0000292000049a04608e2e75bafb915b4c74207f193000050849641f840dec23d837343783decc0114847223911f443f483f908e9c084004c41566af5153d7f6e08c11c4238847083f040fc208e9808009f0a10b649717164c0c608e211c423820fc103f0823a602002743075b24b8b5f77263a211c88e20fc6a308ec3f8d711f7b1144e0c508fa447107e000002888c23b0fee18c3655feba851),
  (0x3e28d2ca7662b9da7e32232606d379b90a959,0x1211e4238908f211ca3a2a301e401c23a20dc86f20fc86f4b20de41fc8477880078f00be34c4700001261623b11ec238001a7a008cea14d10fc87f211c87e907f211d2821001221564f03ff507e20fc208e20fc103f0823a404004b1849400029309b14d593a107e20fc208e20fc103f0823a40400491843d2eac941fd21174df7c0014e100441fc411c41fa207f104748080094c4934f9767441f883f0823883f040fc208e1bba28d907e907f20ff207ea53dfa34d107e20fe208e20fd103f8823b567a62612d908e908f2290e6189cd9ade96757e567806423e411e4520c535bd2c8a3cacf00a5119cb1959908f211d211d90239182513a434ea423a423a423e411c4f577e9132908e908e908ec811c7bf706ddea7441f883f8823883f440fe208eb8525849a0208e20fd53847a1bd847e1b9680b553d2f2),
  (0x76807798c76f5b7888866572725c6b778,0x43f21f843f483f908e6cd21e98b03307e20fc107e081f8411c83d4f6e89e53a20fc41f841f8207e104738ae77453441f883fe5083f440fe208e000013505e231ea8080014a1a4e1000294321000256086b5000d590056c5a1e4c83f907ed907f903f2a51a15ee19c823e411d211dd9363bb7d308e211f4108f10470ad2d936386a53103f881f920fc901f920475bb257c04bf3607eb03f0c1f8603f0c08f6ec8037e75cec83f907e907f903f0e101004a423c8476c847908e36677d335069c823e411d211e42391641e2febde7641fc83f483fc81f89dc3d36423c8472423e411c743cc89c9583fb07fa61fac0fd608eb2a7120d9),
  (0xc29f84938d7a99a0b89ba1848c83976b8,0x1a437e23a37e1bb83f6238c11cc1fb0de2e64921a61ef2e7143f23fe1fb8470611d87f28905cc366999ee6691d4847217cd02909c84e20bc41b883f4c0d086e42f2178837107e211de2001f2c02b9c1a4372178c23b0fdf051823983f61bb0bd30d21b90bf214c23b0fc608ec376179e3441b8837086f22c837907f211de2001f1402f9a623b11c000026e0b11ec238001ae60092b8ee9588ec47000009a83ac4758238001ae2008000053139e7db0fc87e10fd20fe423a7021001330766d49bcf260fc41f820fc103f0823a602002620c21ffa2e5b3ab07f60fc000027c24b60ff607e50dbf5611ec239404000a63611f608fae9a4dd193b047d82389023eec11fb023c4022cc167d0d26a30605241ae25160d061495561549334eb608fb0472c23b604748173092),
  (0x65290e282435d8ce7a4625d5ec843ab926b59,0x10df88e8df86ee0fd88f440000a48c11cc1fb0de69e8f31287ce90df88e8df86ee0fd88e1823983f61bfb03b245941fd0fce08e304718238caa1a07677521f91ff0fdc238611d87e687c35012a2243f23fe1fb84768c23b0fe90f86a0268e9c1ed9e800a5e400c83f80e6b791ae9e818a5e400a83f781f8e0475ba707b67a0029790021811d607ecaffcff19d083fa1f9c11c608e72145ff650fc8ff87ee11c308ec3fd1735377f4e90bf87e8bf17f0dd87e304761bb0bc9254690bf87e8bf17f0dd87e60fd86ec2f2b6a3324d21bf11d1bf0ddc1fb11f51823983f61bce29f65ec65a437e23a37e1bb83f623800005111823983f61bc5d6e695e530fc8ff87ee11c0c23b0fe738cda39acfe775106fe11e86fe0dde07f611d607f60de2e8a287dd283f50ffc1fbc11dab047b07f39c5b43ee91f30df88e8df86ee0fd88e1823983f61bb22cf781ab9bb11),
  (0x93351c0cfaa23532906e279b4ac6a3953ea89,0x510a6015809b82437e23a37e1bb83fa214c056025102c47a40000524608e60fd86f3a98efbb34298056026a08837f08f437f06ef03fb08eb03fb06f0e956a253a410009982217f0fd17e2fe1bb0fc608e60fd86ec2f60dfa3524153a20fd5a1ff83f7823ac64835c2d03144495608f60fe79c48824a0fe533a14cc1580a4d0ffc1fbc11e5358c878214c6bb5f66293299d0a660ac05315823d83f93c92282d67687e8fe88eda377437a1fd11ce2ae51b92507e43f108ed90dd8837107e211cdef1426b519d107ead0ffc1fbc11cb047b07ebf39831e3283f00000a4d0ffc1fbc11d63241ae16818a49608f60fe8e9cc18f19d907ea0fc7023bc23f84706047581fcdfe18becb4411da08ef811de08ef87ef047835c8186d6802d811daff01f46e9d21bf11d1be37e1fb11c00009582611cc1fb0dd6814d56408004a41217f0fd17e2fe1bb0ff94608e60fd86ec2f3835ba86fc4746fc37707f480000a4b11e8080049c11823983f61b9aa8984a4eea42fe1fa2fc5fc3761f8c11d86ec2f27ca7e9286fc4746fc37707fac470c11cc1fb0de72f0da6f19),
  (0x489ccb6713aa7940ca734625d4c9949a6b059,0x6b83f907e507e0000268ac11d607ed6d36e27847908e14238c2391f1940a0845cef83f081fe83fd81fe9dbf4d70fc41fa87f611ec1f9b43226c9707f20fca0fcb047581fb494cc87675c3fe1ba847e1bf8476a001bae00c194b096d20d684745e44e89e85f437a1fd11d1deac8a5db110d21bf11d1be37e1fb11c305308e60fd86e668cbca5565f32a234e1441bf847a1bb837000024080d8470c08f60dca925fb15d91230644d9c0000994090df88e8df1bf0fd88e00004be0694c23983f61baa969be26f157f77b6295280001599820012e81d217f0fd17e2fe1bb0fd51823983f61bb0bcd6358e8e5ef82b0277467282001308121bf11d1bf0ddc1fb11c00004c2059241000a108c11cc1fb0de12b973c9bbd8c086207c7487e0000143051ff0fdc23ac64835c2d031430400004fc154611d87f376152c709c7cb1180b187e0000141051ff0fdc23ac64835c2d031410400004f410c23b0fde1ea0c91e9e285e9c3461fd1000029c28ff87ee11e8b1920d72b40c53869000027608c23b0fe70b1ac7c5fa3c366ccfa3aac90a602b012981217f0fd17e2fe1bb0fc94608ec376178af96dcb90ded78322),
  (0x32130f5413d2d536ee3a37ce0a03a9e8d4a69,0x1bc37106ed06e1811ec1b93b51a162b5000dff0051da9aa92f0fc41fa87e22d847b07ee6b8546474298c2b014900000a63c3f107ee8ca674299cab0149a1fc6474298c2b014e1b08f60fdaf5007755707f20fca0fe95608eb03f68ac5aa4f0fc41f943f8c8e8531856028c3611ec1fb1ad01124eba708001445c1fc83f54a0fd608eb03f684ddae8ca674299cab0149707f20fe323a14c61580a4941fac11d607ed67d95274e0fe41f941fac11d607f9f9cf64bc11e208e68238a67ca6b3b50a645ddfbc14e88016c08e9761630ef4eabc3f107ea1fac23d83f73c252d525c1fc83f74e1000292507e5823ac0fdeda1844eb83f907e507e5823ac0fde250504bc1f840fda0fec23ec0fdeed7ba4829de1f883f50fc96c23d83f9654535c3f107ea1fc64742998560278d847b07f1789fda),
  (0x579b47145139fd64dc5591d2ead53a954c8a9,0x5258fc87ee9c200052543f00000a62308ec3fa3c252dd63f21fa87ea984761fbc4a0a096cc71392a5828cd1f15b6aa0029fd002f8ada550014fe801707f20fdcf8cd6dae800a7f4009a07e1811d607f9f900c4b40ca36a8a68000004c85f01896931419321385a1a87e43f2411c86fa42f2178837107e211d582c3ce85e671fe3f1c11f1bbe0312d218a0cace2fc5fc37e1ff11cf5a9dd3321a60fc41fa208e20dc417882f081b840fdac145d98d3cee847d08ea1fa51cf4d10fc87e904721b928837107e211d04febff250fc87fa4811c86e000014c641bc83f908e5148d4699847108e041f8837106e103f08239b38b58d849f073611ec238c3f61bb0dd607eb0474beee3228aa0b31d63fc7e3823e3762fc5fc37e1ff11cf5ccba82fd4b23e4718ff1be37e1ff11c5e5d7225955b9),
  (0x9a78d585ef6b46be9297967f71728f738,0x10ff71fa3f000001444611d87ef713503985488c47c8e91c14724bfc98b2d2228ee38d2329bdbd5001407c00641fb83f507e06047581fd9207a4a26d88b441bf0de86eb08e1811ec1b8ba1e5f2c949c9f910014e81104000846029c9f220026a80b5000d1c8012ab5de6434b71b90dca1bdc29847307ec374c683456a001a3500299b1930000504111787e20fc00004ec100002530230471b856ab8fc87ea1fd2800005384611d87ee696bdbb8fc87ea1fa3260000a508c23b0fdcf320a627a684000ace3f21fea87e4a184761fb4c76c89d35e1b883768370c08f60dc5ced10633b8fc87f43f0611d87f63e932d769f07e103f3a07fb03fd20c800dbae71f90fca1fc64c000149184761fc5a63b2e4eaac7e43f50fc94611d87ee784a5a),
  (0x3c2151a8b69a9d3472ba2a19ab064ad172809,0x371ba37188e8bcc23983f61b994d543486e508e8bd21685f437a1fd11ceab3d1a437c6e8dc6238c29847307ec374ac79324d1040008050094ad40034b60052bcac726519a80002b220ff787f43f00000a30800009f8230471a5ad1750a7a904000ac90fd8fd1feb5184761fae2ac64c24e7cd441bb86f437db08e1811ec1b8cb6dfbc0f962307fc3fa1f8b07f1ce77fc35c3998d2728bdbd500140cc00641fb83f507ee9ca347b7ba002819800973945edea800a0660021811d607ef2d4fcdc25c88ec67400014a1106f4bc37a1bd847b06e388a0c962970ff1fbe448000ace3fd1c11f1bf0df87fc4755691e30d5c78e7c1ff0ff87e1c08f8dce0ddc1fb847d47a3ef50627847c1ff0fdf22400056787fa3c08fc37f06fe0fdbd1f7a530b023a0fe87fb43f0a04746e506ea0fd423a5ade187cf6606303f107e20fc4811c86e906f20fe4239bbb635a936c0951d21fe3f47e35184761fc7db1b42b9172),
  (0x2f1e1851b72a1998bb329d9871e7428570bd9,0x6b87e20fc450c11c5f4f8c91ae1f883f000012e15823a31e08d8c9a211c42390dc86e20fc86ea8837107e211c960b92ec78529711f88f8df1bf0ff1bbe0312d2314194c786fc3fe23be0312d231419497b5abec71da39de23f11f1be37e1fe377c0625a46283288f0df87fc473d6efc6e8a1b963f63fe23e3fe1ff11c5cd3795c87c5c23a211c208e20dc41b883f106e1037081f8847767433fc64c74c5447d08f43750de87f437d06fa0fe88e755be270f09181475c37106ed06f60dcc5e6c8d91ac6e43750dcc1fb0dd68718d24ff2690fc41f90dc86e43f21baa20dc41f88472583611e6b6d672c7fc3fc6f8df1fe377c0625a46283298f0df87fc477c0625a46283292f7a17927d80004771ff0ff1be37c7f8ddf01896918a0ca23c37e1ff11cf69b3f813b9288b23f11f1fb1fe47c7fc3fe238ba81eb48412e3063a20fc207e20dc41b883f106e1037081facd9fb9bed9c4508e1047107e107e211c41f840fc208e1cbe7be333290631),
  (0x3f1a8fe8b38229bce78435586ba3c1c9b49f9,0x3441b883722047106e1037081fc5b9b4da1bd0dca1be837d08e6061dc4a0fc41f8107e103f08238713bc391d34e90bd17d0dd17d8b42fa1bd0fe88e6999e8d107ee1fd0fc450c11c5b0598b64d107ee1fd0fc000027c2b0474a666855f4a88f447d46eaa37a1fa37a1bd0fe88f2791001250755ad550c425379d08fa11d1bea37507e8dca0dd41fa84793c88009182aacb0f9b0614a2308e211c86e437107e4370837107e211e4040048417c890001597c4b0e4863b8023a11f423ed0de86fa0fe86fa0df41fc9e44004b8525872401cd9118238411c41be90de41f90dd20de41fc847672effe0f11f063c47f08f8df1be3fc6e706ee0ff23bb3abaeea95807e148e883770de86eb08f60dc5ad84f3bd2690dd8dd1b988ec3739a7dc4da3e53a1cce6e18302b3a437c6e8dc6238611cc1fb0de2536e260073d88c37c6e8dc62383047307ec3762bc05a313aff731),
  (0xf4a5707a74649a6693f6c77bb96985738,0xa4e37c6e000014c5d384000a4b1bbe0312d231419461e1bf0ff88ea34238ddc6f8dcc6ef80c4b48c5065085c1bb83f3427dd4941b8837020de41bc83f58d0ff1cceb86fc3731bb837707ee11cafb99125c3fe1f8e1ff83ff08e0e233ccd533aa1bd0dca1be837d08e508c35d34200056441b8837d0837081b840fd2934c84c0fc207e107f103f0dff5fd7b3a43721b9208e43725106e20fc42388b05545358df1b8e08f8ddf018969314193e1e1bf0ff88ef80c4b498a0c9e2f68713a86e437d1204721b800009a320de41fc847000013a15b161a9307e20fc083f081f8411c1bc681dca6771be371c11f1bbe0312d262832643c37e1ff11cfad3169b8ff1f8c7fc3fe238b883bcf92837106fa4408e20de41bc83f495613f6cf0ff87e387fe0ffc2394cbdbe6ed9),
  (0x5d9c8bc693f19506773fa8f22877e23d7cca9,0x20ff787f43f501000288a54180024380ac11ec1fb22a5c6c0ffc1fe83f06c08fb03f8b712c93a103f783fd07e6c0fdb6c5d411cf08fa11c584724438d6ab67486eae3746e311cc23983f61ba6af5a87f8fd1f80c23b0fe5e9b8644e90df1ba37188e1823983f61bd5b4ef1287f8fd1f828ec3f5cd5a4f9463ac23b2100025702010ad40035a20054dded35521b90dc94437a5106e20fc423c8ae6b3f753197c0625a462832938df1b8000053173e13189699ca0ca4b1bbe0312d231419470786fc3fe23be0312d231419461a3acfdd4c67486e437086e4b20de41fa8adae37ffc29637c6e6377c0625a462832860f0df87fc477c0625a46283298b9ad6d095289ce841b8837086eac837907f211db2dbd5e752e1bf0dcc6ee0ddc1fb8477c0625a46283292d6b0ae5522e755c6f8dc958ddf01896918a0ca50f0df87fc4739b2dab5bfd2),
  (0x4d1fd0cd15aa20fcaf8b20500672835902a69,0x1a437571ba376ac47a51823983f61bb9ea07d64c3763746e5588eca60fd86ef20b32c1986f8dd1b9ac471823983f61bbc24613867486eae3746e8c8e8530c2b015c588e1823983f61bb9e10176a330dd8dd1ba323a14c30ac05516238c1fb0ddef1766e92986f8dd1b8c470c11cc1fb0dda93e4164a983770de86eb08e1811ec1b941f62e767486eae3746ecb2100024c80b11c451823983f61bb2343700000a4e3746e0000142190800125c059121000a4b11c000029c23047307ec37a47a437c6e8df5311e94608e60fd86f154a83700000a30f0de86fb611ec1b8d4c2d87f8fd1f80611d87f18b636b13a20fdc3fa1f960fd29d50dd91108005671ba3790800123407588e00001444c1fb0dde8c4ec1b80000525c37a1bd847b06e357ce627441bb2242001461e1bd0df565b08eb03fb06ef40a),
  (0x5e4d516969768aa7a69b9fbdb58,0x6a1f21390bc86e4478b86001a87e8f3797c9e3e1800dc6e447c6fc47e2396006e3f44ec4761fe37c5f89d0f803588f1300ac3f21fd847e239601a623911d88ed400362200788e69c06a88e8bd13a2721790dc87e447930156b81a6e02b847c5f89c0003e4401c4fc2fe1bf11c39283717a2f184761fa2756051823983f61bb0bd5d47d0dc5e8bef05308ec3f44e304761bb0bcdf77dc91a42f2179423a2fb85a17d0de87f447368d3cbd9352100025580a0800102f004315a8006c1400ada6151dfa507ec8884002b3c3fa1f800005041d18238d56d7c61f79)]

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
  let block := rowBlocks[i/16]?.getD (0,0)
  let bits := finiteRowWord block (i%16)
  decodeSubsetRow 21 i (bases[k]?.getD 0) bits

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

private def rowBlocks : Array (ℕ × ℕ) := #[
  (0x76c396e844eac5ea7c4820d66e45eae5a8cd9,0x21027a204fc408e080ff45808f0200086206013c1808e180fe5dad923e5307e43f21bb4e68c1c360c0aca2f623ee3744e611d87ec37c5f89d2330495d791e18c13c211d304f709f43f9827d84fe1f961cb21052a88151d2178c11ec1b86047181f98376179aca0d21b8c13ec1f928604f0c08e303f306edb0cce8690dc609ead83f00004710c09e1811c607e60dec333a27000026424a43f69d06925708bbb5e04c85611c0c09e3047307e8b860fa49a90fcb08e1813c608e60fcd17eb8c91a20de3027ec0fe1809e980fd606f6daec121a20ff608e46027a6047581fbaadaec1236c27d847b07faec11ec1bd837d81fec11d21953c61526888e43f21b841f800009a242f2178837107e211c42791adc54fb037944f22390fc211c43721b883f108e44f078f99d36a48fbcc74423883f106e081f90bc85f20de41fc8476e6bbd9b33c9a213c423883f0411c20dc41b840fc208e213c4a7198f34597d4c509e211c41f8208e106e20dc207e1047109ea51c663cd165f531),
  (0xe3e14376849984b795e3aec0c68aa0a28,0x1af09ee13de08f613c86e613d608ee0ff86e78d3ecbfe6bc3eea285f8bc27b84f7823d84f21b8c27ac11dc1ff0de9034fb2ff9af0fba8a17e3a303f108f1813c6034427883f213882f106e20fc423ac0d106f1813fc5d81fc3013c301f8c0dce0d107fb04781000434146027a6047581fbb40286ec13db023f2ec13ec1bec0ff608ea01468423c83f08470000254242f106e20fc423884f24d56b4d084f908e109e21b883f108e213c1c413d889484f4823b604f481fef604781000414103009e0c0470c07eb2ab86f99904fc823b204f909e21bc83f908f213cd7bfad7293a749047c81fb2047908e42f906f20fe423c84f997cad5c16e6204fc408e8813e209e20de207f10478827bca3b3f920f8331d0823c40fc1047217c837907f211e406ba34209f10470413c20dc207e1047082789afe134936209e8811d104f0837881fc411e209ed8edbd632),
  (0x531f58c9a5f2997efc55bd55c93953756ec39,0x94d8000159dc60279209e303f8c09e304f15b1cc2740809e0207e0811c10278da261da2b30fd984761f90dd86ec85e3047307e60dd85e56a9077036388ed83f61fb0dcc1f909c608e303f306ec2f6aca1b611d88eb03f308e42f514609e3047181f98376f81297246d84f627ac11c613c86e0c13c608e60fd110252e49a12f604fac09e6c047cc09e103766023a603f4e933b30b4b6c23b11d607e000014c4c2390bc00009708c13c608e303f306ed57597a023e6c27b13d608e309e437d0609e3047307ed4c1479a94d84f627ac11cc2790dda74492b8cf8ae0292304f1823983f7973a8acdb10476c27b13d608e309e4370c13c608e60ff70537080e72f8060002b3bb04f107e1813cd99640d7018230fc87e437217b0a483dc1d030acc847906fa427213882f106e20fc4239bcdd4820ef8306b8ec609e304711809e104f181f8c0fe30278c13c223d6a9182eb043a477e09f704f3c08fb04f106ed811d607fe0dd60e1ed45a46f847708ef03fb08e42f9827ac0fdc1bf0bdeb6474e1d9844),
  (0x432918acd65c664f60bfe4d6cb062b31feaa9,0x1ab04f61bac0fd608eb04f72000e1405f06ec11d608fb03f2859823882f8c09e180fc606e586ec13d609ed811e609e20de2200088c0c604f4c08eb03f34635b0279604f16023a604f906f11000442051809e0c0470c07f19b20fe41f840ddf018000a63a883f31484e20bc41b883f108e5a423c847081fbe018000acebe83000144442390bc41b883f108e213e80200141059390b104788238203f7d06000293211e0ea3e380015a1217c837907f211e427d0040029c3349db75a63b0a493e3383bfc3c2942d31d8524df1941dfe1e14a1ec09e583fd823ec13d8523e0e1d030a50b57b39ab4c7614927c67077f8785185a63b0a49be3283bfc3c28c36c04fd2c1fb60476c09ec291f070e818518400001445a9776c9c28ce907ab4fc74c0cdc28ca907ab4fc74c081013cce136907ab47c74c08207e0811c1027b85483d4a1e3a6044f17860ad9d160278b013dd808e1813cc1b8603f0c08e1813d8ee16a208f10470407f211f485f20de41fc847909eb6066e27204f6409fc811d904f906f903fc823800073409d8032eb9d3b104788238203f7c06000288aa1047105e1037081f8413cd315104f8827820473e8300014908278837081f8411c209f41314a0639205f13e67761027c204f02023a209e20de207f10478827c359da),
  (0x9bb7b46097b991758b817c8a8b6d81a68,0x1a08278837106e20dc206e103f0827bdfa02eeca8524d9820614e1db07f60fec1fec0ff608e56d994b054d2132499a20614a1d823ec11f608fd813db0268509b9ce8413e3027c604f8c09f9f9469209e43721b90dc41b883f108e213e9599f94d1204f21b90dc86fac837907f211e427800009b0b4528d680000511b07f60fec1fec0ff608e56804f2788fc47e238204f7823bdb6e0c6553a083f107e20fc103f0823884f1261977c4a0fc41f883f040fc208e213d49865df13a106e20dc41b840dc207e104fd34069a107e20fc41f840fc208e104f4bc31eb096841f883f107f103f8823c413cf2ad68219847108e211c8811db30c936697ced847241585f60dec1fd84f13666b32036c27b0dec1fd847b09ee4001c38097d3af1299e40),
  (0x7fafe00c05bafd8cca6b1cd3ebc42a1d46e29,0x1c47c8f8ff400004d1623a2f000013a1309e611cc1fe37c5ef56007f36278f94789f93dc23989e8dca7984761fe3744ba042462763d5e1c8ef11f23e3f73d095b475804c8588e8bc613cc23983fc6f8bdceb1bd5ea798c626f13f27b847313d1b8613cc23b0ff1bb6a2a315b49a20451711f23e3fd623a2f308e60ff1be2f67f4713d897575c71e27e4f708e627a3729e611d87f8de904c7db4e998afbe523be11dc23f83f5847217cc13d607e60df85eab1bd5d107e0626f847708fe0fec2390be608eb03f306fc2f57d8fca851840145e13dc27bc11d613c86e309eb047707fc3744b6e73bdf4e147d848e8c11c608e303f108f1813c1f43a0d109e42f217883f213882f106e20fc42391f43a1270c001292178c11f6c1b8604f0c08e303f306ec2f35951a211f9430278604f0c09f0c04f0c09e18d0c13c609e304f8c09e00004a848dc09e9a109e21b90dc86e20dc41f8847109eab1e12aa04a427886e43721bd2780001430641bc83f908f213c0000292f1f978559),
  (0x6d4e1ab1d7b3e142d3782e55ea154299571a9,0x355e23e47c7e4ac4745fcb37060009e82613cc23983fc6f8bdaf6cae23e47707ee9c200053100000a4b11d17ba7080014a19820009d82613cc23983f61be2f6dd198dde23e47c7ea988e8bd966e0c0013904c279847307f8df17bc332d711f23b83f74e1000292623a2f74e100028433040013704c279847307ec37c5f55894e27788f91dc1f988e8bdd384000a633040013504c279847307ec37c5eeb819dae23e47707fa623a2f74e1000288cc10004cc1309e611cc1fb0df17ddc8d589e27e4f708e627a3729e611d87f8dd157f42e0074eebe11dc23f83fb08e42f9b830004f86608eb03f306fc2f68175ae23e47707fa0000144588e8be608002742613cc23983f61be2f6cd61b589f09ee13de08e584f21b8c27ac11dc1ff0dd1553f08c634ef11f23b83f54c4745e613cc23983f61be2f980c2312e27e4f708e627a3729e611d87f8ddf37f42cf134ef11f23e3f311d17984f308e60ff1be2f6bc2fcd19713f27b847313d1b94f308ec3fc6f38b5b4a6162f3bc47c8f8fc9588e8bc45309e611cc1fe37c5ef759535c47c8f8fdcf4256d1d6013e1623a2f73d095b475804f1309e611cc1fe37c5ee885aba),
  (0xbfa392cee4bbc4aec6c28e8c87a6a8a18,0x690bf17a2f8c09f60fc608e60fd86ec2f54fff450a651510d106fc37a1bec11c607f60dcc0f178c3993b4b911a0823f847d08fb04750ac00798939716f7a26886f8dd1b988e4a304f308e60fd86f2666cd010ef49b189c745a437c6e8dcc4700000a62304f308e60fd86ecd5a04c1687977706d1e30ff1fa3f313f54f308ec3f94c052e270eda3045311ee1860ff87f43fb09e613d608f60fe6e5a352dcaa4e43ead15a287441bf0de86f611d607f60dda73a80dd0cacf2c8ede283fe1fd0fec27e984f5823d83fa455d467b95cacd2f39e50860ff87f43fb09e613d608f60fcf75751835aa53f6574a1421d61f909e905309e611cc1fb0dd85ed65ea03587e0003a701213984f307ec37617a2f503586ec37b08fb0ac2fb06f60fec2782f506b0fd87f613d86f60fec23d84f8080043204b25ea1ac3f61fac13d86eb03f5823ac13e020010b8192f51bc3fc7f8dfc561fa27309e611cc1fb0df17e275c),
  (0x939489867ca2b5d1cda397a3aa9eacba8,0x282000149584fde238847a23d84f3c644b3996bc1f840ff41fd84fd823ec0fd76dbc0926f970fc41fd0fcc4fb08f60fe7151d445f7de7687fa13d13d0be86f43fa23d13cdd1da0d108fc47a23c8a30478c09e36103890d109fc4fa278c13e220008b83613cb1068d8f1d234304f217e2f45ecb60fc608e60fd86ec2f241a363c749a10df1ba37b08f3040013210c09e3047307ec376cd7891e0707286f8dd1bed8479820009e21813c608e60fd86f370f917fa7c08c3fc7e8fd613f4304f308ec3f94c8e5ad904d163183fe1fd0ff609e5823d83f2ce19e1235f5dca3a106fc37a1bec11c1809e303fb06e2c32cc2ce393420df86f437d82383013d607f60dc9e9318df0a822909ee13d427c440011c75609eae61b1125ab84c6c27ec13dab08f60fec1fec11d19de471245d5e392470fec1f861bb0bd85f60dec1fd84f067791c498fda57591),
  (0xbea8a59d6a869d737b7f84bca4998de08,0xd309f8dd1b98ac47217800012b04609e3047307ec3787d53486e437217884fd06fad0be86f43fa23d13ca293ea07e000009f0ef83fd07fb04f6c08fb03f3a27cf9308e0c13f88f4471823c604f18278ce7d09829b9d0609eaf11c4238c13c617f7c4b89e213f427d04000293613cf0e7a4d3d9d000004f1f07e103fe81fb6047d81fac18d105969613fc278413f427ad5c0abbfa79b823e411ea08f5811fd4af7e7172223ac7e8fcc4f21b8c13cc23b0fcdeb8fd358fd1f989e4370c13cc23b0fde222ca4a1f90fc86e42f109e5037da17d0de87f447a27949515516709e18ed824181299827b20a0010e135bb578933a76609fc3721bd847105f1813d607f60de2826d1bc3f21fd84f106e4c09eb047b07f08a09b4ca38540029220fe41b882f109fa0df685f437a1fd11e89e78c92f932),
  (0x7f2dd58ac8839598d44929562bb59b2d2abb9,0x6b847708fe0fdc479c9cf1898aba819370717e2fe1bf0ff88fc4f39b09f46065608eb047d81fac23eb0bd85f60dec1fd84f0ae3f6f37a784f709fe11ce27e37c6fc3fe23e4f1956bacd2cdce76423840fe208e211c9485e20dc41f8847109e22bd734e11fc1fbc11f88ee78c4c50d40c9f0e2fe1bf0ff88fc4f73c626286a064f1735caa411f207ec811f6423800009a242f906f20fe423c84f000013a15a4cfb104f0408f104f0413c41b8837081f8411c427839b58be098a73ae11fc1fbc11f88ee78c4c50d40c990e2fe1bf0ff88fc4f3ab3a9ae13fc23bc13dc4fc6fc3fe23f13c64439cd4411c101fc2047d082390be41bc83f908e97262427c09f7811d7809e7827f0dde07ef04778279a55641c33b10470407f10470823882f105e1037081f8411d93aa24935a08fd03f6823b423d0be85fa0df41fe84f4b56e7ad94413c1023c413c104f106e20dc207e1047109e1c532250270f9d308f8bd17b0fd138c11cc1fb0dd85e6749e86984fc6e8dd88e42fd14609e3047307ec376c4db46c1f48),
  (0x6537dd5076b309a0d8833bd0ca6462b5e1529,0x3641ff2b83f507eb04f8880023d020c04f0c08eb03f8780f112a11f5423e83f2b44745f437a1fd11e89f37050009c83ab163e6553b3a08e5047a81fb5423917a837507ea11d427cdc140026e0aab6d5eea9f4c847908e103f084710bc41b883f108e213e6040026a0ba684000acba6d9b1f3969d047d6823f40fda11e85fa0df41fe8479b828004cc14b66c728ba6208f10470407ed908e217c837907f211e427be038b8277f9f0473823dc0fce11d8bf17b837707ee11dc27ac398e1adf3f431d217b4e69460e41814c4c23e2f45fab0fc608e60fd86ec2f27fdda86fad39a918390605119827e3746ec47a0100051118278c11cc1fb0ddb349822261bb4e6a460e418149c6e8dcc47a01000524609e3047307ec379931381cce8847388f4478c09f1813c609e2ee45a2506fa9813f86f437b08e0c04f581fd83727396fd6cc83f383f507eb04f0c08eb03fb16319b0b4ed2b83f907ed03f88800223020c04f0c08eb03f898536423c847081f8423aa42f2178837107e211c427ce540002760bda19c804b411da08fd03f9c9cf1898aba81939040000293a11e85f42fd06fa0ff427b9e313140d40cae290f744fd9),
  (0x9d9296798ab6717697959b9a7cadc8c38,0x3609f211f609fb04f708ea11fb02794eb1f6a7d3a213ce27d13db324001321b09e59997d9a19484f1c27a84f6cc90004f1d5827cdf93b39253611ec23eac23ec11cee0729cafcd11c3761b986f60dec1fd84f0b81ca7bb6ec47485f8bd17c604fb07e1813c608e60fd86ec2f2addb624db08eb08f611c95b0472ab6b8c5968208eabc23e847d823950cd5966d3b04f0409fb04fd827fc13fa09f15a298796be6c27841bb86f43758238c0fec1b950cd682753ac3730dd86eb08f60dec1fd847627855b75b8cb86ee1bf0dde11dc1bb83f708f93de03af69b29de27913ef05307f4479827d84f180a0d9827f0dc86e182d847a17c604f181fd8372b698e486f0fc87f613c41bc44001104053027ac11ec1fc25ebd924fa46883f906e213e87fa2a27a17d0de87f447a2797426c93c9e4),
  (0x7cb3dda996a4b4eddec2a29a9995ba918,0x1b304f9827cc13fc278413e2ad0909650de42790dc86e211f441b883f108e213d57ac9349ad671bb84fc6f8df88ee78c4c5035032b3c37e1ff11f89e72dd752cf5d306f104f106e20dc208e1037081f8411d2eba959e69d309e613c9827cc13d92140024209a679bd0935518278c13f88e211e3027c604f18278e374ca6cb09e613c4c09e9813c0000292c90a0012a188b94fc13a79e313140d40caa2482790dc86e20df441b883f108e213f57a7321c038a5a3827e37c6fc3773c626283503288f0df87fc47e279d372e221faf963fc7ec7fc3fe23f13d393994e280055c16550f18b3035c23a88278837106e1037081b840fc208e9cc67d1e29709f8df1bf0ddc37e1ff11f89e34b0b8412fa73a42f217d0ff427a27a17d0de87f447a279a3a8d108e304f1827f11e88e228c11e30278e7b5a68c13c85f8bd17eb60fc30278c11cc1fb0dd85e4e111225611d611ec23d2000028e0b7608e4ff47c819),
  (0x9e818e87a4a875cca0a690819f92b2aa8,0x18278847d18278c13f88f4475630278c13c679cecc13c209f304f9827f84fd09f1498752709e309e613d304fd9020012a817c5260a8998278413e609f304ff09fa13e1ff0a1ab3a211d518278c13f88f4478c09f1813c609e2ffef584f309e9827cc13c00002932040024f02f898d9f93a104f9827cc13fc27e84f87831612d3827e37c6fc3794d800015d81e1bf0ff88fc4f55cb24c28619e04fc6f8ddc1b9c1bb83f708ee13f56ecb467aa9c2398474c11e608f304f000024703b41badb8743a74303f181f9301fa603f4c08e38b6415253e704718238608e0c04788e7722e394de63a611f1790bc45a178c13c608e60fd86ec2f34c534c27984f309e4c13f564850009782d98147ac13c00002888c13c609fc47108fb1813c609e36cf132709e613cc279304f00000a4b2428004ac1a43c89389),
  (0x6a555d6f8c8c97978d98a78,0x1a87c84e42f21b90fc89f170c006a1fa7cfe6f2f93c7c300371b913f1bf0ff89fc4f2c01bc4f62790dd89f613f87fc374c03487e89d1390bc86e43f223913c0c0563603787f89c00070080389f85fc37e1ff13c303717a2f61fa278c14c279847307ec37617b5b06e2f45ec3f00008420289cc27983f61bb0bd30d308e611f89e44ff85307f4479827d84f1c6884f21790be87fa2a27a17d0de87f447a279e690bcc23e2f45ecac3f18278c11cc1fb0dd85e76aa)]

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
  let block := rowBlocks[i/16]?.getD (0,0)
  let bits := finiteRowWord block (i%16)
  decodeSubsetRow 21 i (bases[k]?.getD 0) bits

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
