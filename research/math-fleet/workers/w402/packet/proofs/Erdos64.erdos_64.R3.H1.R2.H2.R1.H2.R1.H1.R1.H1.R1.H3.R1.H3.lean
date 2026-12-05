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

namespace Erdos64BoundedCycles.LocalDistance8

open SimpleGraph

private def bank0 : Array String := #[
  "sBB/w/oofiEsEewf6EiD9AQBjZnpV", "N2B0AECP8EfoI/kiD9AQBjXrnU", "IDwBBH8I5QaEegIABSdgj+8kQNAQBjXkqV", "14Agf+D9XQf7A/8kQNAQBi2Gn0",
  "GiD/h/Q/EJYI9g/kQNAQBiXHpT", "JIR3CPKEfE8DCPYYs+ADlANkXkp1", "a4SD9wfigKD/wDAjrA/MWfAAQBi3npU", "Bsg/cH5QKD/wDAjrA/WfAAQBiZMnz",
  "WAg/4fgAAJzRQ/EHyOhTJKwEyFYI9g/kkQaAQBi6HpV", "DgAAAmjIP3B/qg/8AAAE2EMCOsD+ySfAAQBi5sn1", "bQIP+H4AACeND8QfI6FMkrAToVgj2D+SfAAQBiXHpU", "BpKIP+H9D8Q5Vgj2D+fAAQBh3Mnz",
  "Bog34bxBQ3DAj2DcQBg0Gjy", "DoBCPxHojoREMR/SBAEoDANj3uqV", "aIP+H6QUP0sH8gQHAcBiWGn0", "RHIjkPyH9ghDeIXkLxBuIPxCOoYAIBcWBjYJo1",
  "EI4hHEH4g/mAhvELyF8g3kH8hHU8DBgcWBjWpo1", "oj0R6H+0Pygob0L6F+g30H6qhgBgcWBi0jm1", "DiPxH4f4/CDG9i/F7g3cH7hH1SQ0AcWBi4ioV", "BkfI+P9x/jexfi/hvw/4jqqOAAcWBiXCoV",
  "0h/j+OCh/YUsMEcwf2ALBgBh5spU", "aQ/x/KFD/iGCOYP7BgBhWHpT", "QIjkER9Ah/ENyG4g/EI9WNAAMm2BjYjqV", "NEI5D8h/YIQ3iF5C8QbiD8Qj2AIBcWBi4Jo0",
  "oEI5AhHOAQfwg3EG4QPwgj1hwYMEm2Bj4kqV", "DQgjiD8QfzAQ3iF5C+QbyD+QjuDBgcWBi2po0", "EEcQfiD8QbiC8QXhA3MSAhgcWBjUko1", "BCOQ/If2AAABREhvELyF4g3EH4hH0xYBgcWBi4Jo1",
  "BuhHof60Pygob0L6F+g30H7LYBgcWBiUjm0", "BnEfiOcCcPxDhvw38H/hHEKQI0AcWBi4wqV", "DfCPw/x+EGN7F+L3Bu4P3COqI0AcWBiYioU", "OFDhHnCPOD/G+NzgfyFAIAWBiYLnV"]

private def bank1 : Array String := #[
  "DhHx+AAAURx/uN7F+L3Bu4P3COAAAUIZChcNwRAJTWhmaCoV", "N4j4/1x/jexfi/hvw/4jsqhcNwRAJTWhl3CoU", "a+UgACdgiD/h/Yug/AAAk0CLhuCIBGGhkzljT", "NIb438KG8wR3hQwI4wP2G5uCIBGGhj3qmS",
  "GkNxgReUEehfQ3ofiIBGGhi2gkx", "BuN8xfwv4b8RxGGhhxghQ", "YsI7Ed4GH7DdhvYP2I94UAGdohJj6DoV", "DWLCOxHeBh+w3Yb2D9iP4UAGdohJjyDoU",
  "NBAjhBHCB+EDcIG4ID8II6gAyghJi2kpT", "BhNg6CBAj+AQPwgfggR9ARzQAkWBi5Fp1", "cIgj7EEd8CIH4g3EG8QP4gjgAAJoiKAAkWBiZtpV", "1iwj2Ed4LB+w3Yb2D+wjwkMTU0iDJ4qAAkWBh5DoU",
  "aEEcII8QBA/EG4g3CB+EEclkWBhYNpT", "GhA/CB+EDcIG6gBg0kmy", "dAwMGQQIEcIH4QPwQI8gJ488AWBi5Ep1", "3YI+wR+gWB+w3YbrA/WCP488AWBiWjoU",
  "0ECOCBHBAfhA3CBuCA/88AWBh2kpT", "MDvwBAj2AQPwgfggR+LCccBAG2Bi6Sp1", "DQwPwBAj2AQPwgfggR+LCccBAG2Bi5Pp0", "HgZ4GIRzDwj0UPxAQbzBHMH/DdTQMWAGhi2Gn1",
  "HAcBYG0hIKeAKQABiXrnV", "FMdgj7BH6BYH6wP1gj6p4FgABh2joV", "DYgjksQR2wIgf0QP4gjwAACdD4FgABhZtpU", "0II4QR3gCB/BA/CCPctgABg4NpT",
  "Qj0R+I9Ag/EBBvLBHcH/DcQDxAGhiaHo1", "eAII+hH8I+pA/CBusD/wb6CABAGhiWGn1", "GiEeiPxHEH4gIN5YI7g/4biABAGhh3Ho0", "DhIR1CO4RxQNB/4SDcMCOMD9wbyCAgAGhiXno1",
  "BshHUI7hHKDQf+Eg3DAj+D9wbiAgAGhh4sn0", "UCEeiPxHAAAKSIPxAQbvidCmFKwFMVgjuD/hvIYAAGhh3Ho1", "aIR6I6vEcQfiAg3JVgjmD/huYAAGhhXMn0", "2QfiLIPzCQb0g3kH8hHAAAkUCAZJmz"]

private def bank2 : Array String := #[
  "0QfiD9gQbwg3EH4hHOFnQAQBh4Jmy", "2wfxAINwYCOMDcQBg0Gjx", "DNOgggj+AQPwgfggR9DwEccBQkWBjZPp1", "cBCPohHfAEH4g3EG8QP4gjmOhTHiVwJ3AiKAAkWBiZtpV",
  "1hiOxHeBh+w3Yb2D+wjwkYZ0CUx7U23zJ5AqAAkWBh5DoU", "GiEcQjxAIPxBuINwgfhBHMdCmPErgT2BkWBhYNpT", "GiD8QfiDcIG6gBg0kmy", "DoE8gggjhA/CB+CBHkITx54QG2Bj5Pp1",
  "DbCPYR+gYfsN2G6wP1gj+PBAG2Bi2joU", "0II4QRwgfhA3CBuCA/88AWBh2kpT", "C78Agj2AQPwgfggR+LCccBAG2Bi6Sp1", "Db8Agj2AQPwgfggR+LCccBAG2Bi5Pp0",
  "C7SPkeUEf8EN4wjsP8bqWABAGhiWHo1", "mCYAQI74igACsrBH0IH4AAIyCp4FgABhzljV", "0Qj6iEdsAQf0QP4gjwAACbD4FgABhZtpU", "0QjiEd4BB/BA/CCPUtgABg4NpT",
  "BCPRH4jkCD8QboxHMH/DfQQeHAk81j2Gn1", "BEdI+R44Ef2BDfYwjsP8b6CABAGhiaMo1", "aRHSPkeUEf8EN4wjsP8biABAGhh2Ho0", "CIjpHyOoI/4IbviUAAUmMI7D/G7vADAGhiXso1",
  "BER0j5HR/wQ3fEUAAVl8SgACiMYR2H+N3CACAGhiXso1", "ERHSPkfUf8EN1QAACmMYR8f43cYAAGhh4sn1", "BoQR5CO+JQABQhsI5KED8AAEVgRAAABgzljU", "0h+IpD8wIb0g3kH8hHAAAkMCAZJmz",
  "BpD8h+wQ3hBuIPxCOUKAYJmy", "GsP/AhvMEeIUMCOMD9huAXqmR", "Hg+COED/YI64D/Qf3BHmCOmA/0UtymBkjhk81m2Gn1", "3wjiD+wjnA/ofuEcwjrA/UtymBkjhk81mTmpU",
  "FHhHEH9hHOB/Q/cI75HQpiSsBSTCOsD9xS3K4Ejhk81mXnpV", "DfCOIP7COcD+h+4R1TCOMD9S3K4Ejhk81l5Mn0", "G+D8cSLc0DEMwHwfjItyQMQzAfBu4N7crgSGGhj1inT", "JoAASTgHhuAABJOAeG+8L+F/DfiPblEAGGhjRghT"]

private def bank3 : Array String := #[
  "DRBvw/iChuGBHMG/C8QBg0Gjy", "OI5D9iPcP0f5HNKiADBQhqOYP9DABggMg1j6MpV", "DeI5D9iPcP0f5HqOYPzABggMg1jWHpU", "uI5D9iPw/R/kd8kgACk1HMH6hACggMg1j3spV",
  "C4jkP2I/D9H+R9AAAKI1HYfqcAAgMg1jZMn1", "G+Ed8kgACmIg/sI+tD8AACTC4ALABhTljU", "BvD8cSLc0DEAYB4fjItyQMQBgHhu4N7ABg1inT", "CiPRHof8UP6G+g3AACAUAqKAeCgBiUkm1",
  "BEciOQ/IfmBDeEG4g/EI7YiIACsxIACAcAqeApQABiWpo1", "CR0jo/1H5gjeob0P6I6oAAQEgFRQBQABh4pm1", "DSH/D+OBH9g5AsMEcwfqAK8ABh5spU", "0h/w/lBH/EMEcwfq8ABhWHpT",
  "BCOQ/nEcqQE1PyIMq8CQ/nSMvAABV4EhvCkRialsQZOhEG4g/EI84wlQYmp+RBlXgTGgeCgBiXJo1", "boR6H/FD+hvoNwAAgRAOgeCgBh0km0", "aEeh/OjZR8QAFZgUfjAjccCCW1LUOQJgFQbqD9Qj2HApQABiYJm1", "DRCOQ/IfmBDeEG4g/EI7YkQAFEYkABAqAXApQABh2po0",
  "EI5D9sSIACkkPzCdIy8AAFbgSG4g3EH4hHbEiAApjEgAIFwCY0BQABh1po1", "2iOj9VH5gjeob0P6I5KAAEDIB0BQABhYpm0", "DXykAAT4RB/4P+Wh+AABIoFQABgzljT", "B4R/B/R8puzIAKDAiD+wj0m6EgAoMDQ/AAAkcD46wAABhzljV",
  "3h+Rw/IxvMIABPQXBu4P3aGgABh3Cp0", "4fkP2I9kdH/FRzB+6QAiUEg1j6MpV", "nD8h+xH4jo/McqFMksg7wVkx0KZIgrgVmjmD9R0+BIEg1j3spV", "DB4H+yD9YI/wR1B/IxXrMhgk8CqDAR9gfqOkAIABiWHn1",
  "HhHcG75EgACsiDewf74P6G4MBHGBuo6wAABh0Gj1", "bxHmXiPcP3B+6wAABhZrnU", "DI+PyH7EeUEf8QwRzB+4WA8ABh2HpV", "OI7g/fIkAAVkQf2EfaH4AAErgXCwAABhTljV",
  "G8P8f643mEAAm0C4N3B+4R5kAAJqDqwAABhYip0", "Fcf7j8lxvMIABN4Hhvw/4jzIAATcGwAABg2ip0", "G43kXG8QuL+F/DfiOARghT", "GkN8f+CN7CP8KMEcwf43xeAXqmS"]

private def bank4 : Array String := #[
  "2BAAQbgEhuYIvKCPQvob0P6I54Ltv4cWBjWgkx", "3H7kC434bv4cWBiSChw", "BogjfiOi8wjsP8b4vcWBhVGmP", "MnKMPEACkUAkN8bnBQ3xMCOGBHGB+YN9PAQBh3qoT",
  "YIf4/PSUZvQpnysBSOAaKH6UnKJ3oUz5WApHAMMEcwfuGAPAQBiYHqV", "NkCG+NwAAE0VChuiYEcMCOMD8wbmAPAQBh1HoU", "NEG/DfVINBuzAR0wH6wN/AQBhUHnz", "CBBD8h/oEP4QfiEetGgAskBiZDqV",
  "BohHIbkN7BCG8INxB+IR7AQCgBh4ppU", "UECD8QfnAIP4IH4QR7QpRoAkBi5EqV", "aEEcQbiDeYCG9IN5B/IR1KHAABh2ppU", "CCOINxBuINwgbmHDHAABiUkpV",
  "IRyG5DewAAAKIkN4QbiD8Qj6YsHAABh4ppV", "N0I+tDehuUFDfQb6D9lsHAABhUjm0", "M4f8PzgTh+IeD/wjiFY1QAABh5RqV", "BvhHxvjcIMbzg3cH7hHV1QAABhZCo0",
  "4UTg/cH84Pzgf2FEgBgBiYrnV", "OEcAAAojjfG+43nBu4P3COAAAUIbBgAABhaCo1", "3iPrjfG+N7hvw/4jspgAABg3Co0", "0Qf8P2QIgATsHQf2KIABgzljT",
  "QpKM/gACmcAkN8bvYdCoGVgJyOBQ3mCPBgRxgfsN/KALQABiaKmV", "N0CG+N3sOhUDKwE0SgobzBHDAjjA/YbqALQABh1HmU", "pAAAUISUQf8P90H55yjB6FM+VgKawCoHgABhTljU", "NIb43cKG6YEclDAjjA/MG/gABg4Inz",
  "CkAABShAAAKUIg/4fnpKM3oVD5WApvAOg/PSUZvQpnysBTeAVFAAABhTljV", "GkN8bgAAJouFDdkCIAE0UwI4AACdCGBHGB+YN1AAABg5on0", "0hvjfWihumBH5QwI4wPzBuAWInz", "0heQvGBF5QR6F9Deh+AWgky",
  "G4vxfmL+F/DfiOARghR", "GGH7D94GH9g/Yj2jyYPgDJYZJl6Do1", "1hh+w/eBh/YP2I+jyYPgDJYZJlyDo0", "BoQPwgfhA/BAfhBHeTB8AVAZJk2kpT"]

private def bank5 : Array String := #[
  "sI4QRxB+w/fFkByABV6AaBBu+MBwABV6AcwI8YEeYH7DcxTwAcGhi0Hn1", "cNEH4g/fAEH8QP4gjgAAJomKAAcGhiZtpV", "NYYfsP3gYf2D+wjxkMTU4iDJ4qAAcGhh5Do0", "aIPxB/EAg/CB+EEclcGhhYtpT",
  "0QbiDcQbhA3cGhhUkmy", "2Cwf2D/oGH6wP2I7njxABYZJj2jo1", "GhBHCCOEEEEcECOIePEAFmhi5Ep0", "DQgfhA/CB+CA//QAGhh2kpT",
  "II4QR/AII9gEEfiwlJBABYpxjaSp1", "NCCOEEfwCCPYBBH4sFJBABYpxjZEp0", "CI6R0f4/SBG6wRyF9AwRzB/jfF6ggNSIABi2KoV", "IjpHR/j/SgRvYR0XjBHMH+N8XqeASIABiXqmV",
  "BCPRHEH/D9kAiABWZChvrYEcQXrA/MG/C9SQAIABh0Hn1", "CI6R0f4/cEbrBHIX6MEcwf43xepYHgABh4In1", "ER0jo/x/tCN1gjkL1RgjmD/G+L1LAAABhWIn1", "BtKIPxB+2AIP6IH8QR4AABMQfDQAGhh5tpU",
  "Bog/EH7wCD+CB+EEeMXQAGhhYtpT", "IjpHyOQ4UP8IbsGEdh/jewQNPAQBi4FqV", "0h+j/H5wI3xYI5C8YI5g/xvi8QNPAQBiXqoU", "EgQ/R/j8AAApKgjdFgjkLxgjmD/G+L5PAPAQBiVHoV",
  "GiD+h/w/VSAQbtgRxBesD8wb8L/APAQBh0Hn0", "Bgh+j/H5ICN1gjkL2QEQAKSMEcwf43xe5wNSIABi2KoV", "Bgh+j/H+igI3sI6LxgjmD/G+L3KASIABiXqmV", "g/of8P2QCIAFZSAQb62BHEF6wPzBvwvd4AIABh0Hn1",
  "0Qj0R+I7ICIAFCEQfktDfhv4AIABhTljU", "BEdI+R3Ch+mEN4gwjsP8byCBYAwBiYPqV", "0CH6P8fo3fAxyoUxyx3eCiKwRyF4hIDBHMH+N8XyCAEqABiXqoV", "DhIR1CO4Rwg0H+yDdwbyCBIKABiVnnV",
  "BB/Q/4fgAAFCHRBvrQvDAjmDfhfIIHgABh0Gj1", "BpD9H+P3BG6wRyF7KMEcwf43xeIHgABhYIn0", "Q/R/j8AAApNCN2QEQAKSsEcheAAAUoRgjmD/G+LxAAABg6In1", "DSH6P8fq0I3WCOQv5RgjmD/G+LxAAABg2In0"]

private def bank6 : Array String := #[
  "0IUhuQ3MCG9IN5B/IRwAAJZAv44AGhiZJmz", "BpDchuwQ3hBuIPxCPsK4AGhhYpmy", "4jkP2I6OD9H+R2KOYP5NAuikjh0L1l4FqV", "3h+Q3Yf8N0b5j+jmD9hvoF0UkcOhJk3qoU",
  "KOH5Ddh+AAAUnhujdMf0cwfsN3NAYUkcOhJk1HoV", "G+D8Qb2D9U4G9DdwfmEeYH4wN9AYUkcOhJkUHn0", "D4I4QP9gjshQRBApL4D/Qf0AAQKTcEdsB+KtAYUEBcBkTmqV", "BgIR3Ah4I9EcjVgjq0BhQwcBjTFqV",
  "b4RxB/YR2QEQAKY0P9bgjzBH0BhQwcBizljU", "DiOQ/YjuD9H6ZHiKOYP3NApgckMg1k4PqV", "8H4g3sH4AABRHwb0N9DAjjA3c0CmAwcBjUGj1", "BvD8huw/4bo3cH+owRzB+w30CmAwcBi4In0",
  "OH5Ddh+AAAUnhujdkBEACkuD8AAAoQjBHMH7DfQSAwcBiaIn1", "bw/IbsP1eG6N3B+yjBHMH7DfQSAwcBiWIn0", "DRyItxoGIygPDfhuMi3EgYjKA8N3BvILABhVinT", "CH+PyHBH+MRhHYf+B9PAQBi6Qp1",
  "0h/j8hwR/jBhHYf+B9PAQBi4Fp0", "GkN8bnAjfFgjjBHMH7Dd9PAQBiXqoT", "LAQf8PxAwofkIsEewfuaBR4OkBjXsp1", "GyBDfG4AACaKgjdFgjjBHMH7DfQKPAQBiVHoU",
  "GiDfhvqkFDdsCOsD+wbqPAQBh0Hnz", "CEeQ6RE1PEQZRoEhuQ3pAAAUaBIbxpIYmpzEGT4RBuIPxCPKNBianiIMo0CY0ACgBh3JpV", "BuhH4ob0N6G+g3AABHUB0ACgBhUkm0", "aEejZYQAFIgUbo3GBG44kEtqTUOR3AVBuoP1CPocWAABh4pm1",
  "GiEchuQ3MCG8INxB+IR2yQgAKIyEABHkBcWAABhWppU", "BCO2SEABSSG5DcwpAAAUqBIbiDcQfiEdskIACmMhAAR7ATBgAABhVppV", "DaI6qN0bmCN6hvQ/ojkoAAI+gJgAABg5Jm0", "DRB/4P2QIgAT4aH/KIABgzljT",
  "BBoEN+G5QI3fA6FMMrATlMCOGBHGB+w30EAAEQBiXqoV", "UgAAKYgAAFMRB/4PyKH+6KBYAwBiTljV", "0h/w/cEfphKQMEcwfqBYAwBh4Pp0", "BSAAAowgAAFGEQf+D/wof6AqBIKABiTljV"]

private def bank7 : Array String := #[
  "GkN+G4gjeYI6ogGBHGB+w3HwLIKABi4KmU", "Q34buCN0wI7gGBHGB+w30WQLIKABjXqoV", "BD/h+AAAURMVywSGCggo/2hzFfNcZHBQQQAACgg0O+cQGBQQRgjmD/TwLIKABi6Pp1", "0h/w/1MVywSGChgo/wxeBgjmD/wLIKABiXsp0",
  "IQ/4f0HAj/AAACigwwRzB+rwLoAQBi3sp1", "NAQ34bvYdCoGVgJqCUCN5gjgAAFOEMCOMD9hurwKLQABi6KmV", "UgAAKSCAAAUkEQf+D/aH6qvAvgABiTljV", "GiDfwbgAAJyCS0NzFBgI4wN/AvgABh0Gj0",
  "DSG/DdwRumBHsUMCOMD9huvgABhYInz", "EBAhvw3AAATlG74HQphlYCegpgRzwehTDKwE5DAjjA/YbqeAwAQBiXKoV", "UgAAKBAgAAFAgRB/4P2QCIAFZof6p4FAABhzljV", "DSG/DcAABPFwRuyBEACeKYEcAABMIEMCOMD9hv4FAABhZon0",
  "BpDfhuS0I3TAjjChgRxgfsN1AABg2Inz", "yjZYQAFHQGhG6NzBG9Q3of0RwAARRgEdHaaAABi0km1", "bw/4fqHD/wf+Ed06QkAFAwHPHaaAABiZtqV", "NI4b8NyMbzCAATDAXBu4P3aaAABh3Cp0",
  "wOD8Qf2EebIMQAJ5A0P5oAAJ5AqOkAIABiTljV", "DiPw3IbsP+H6N0wI+hgRxgfsN1HWHgABiYIn1", "cR+G5Ddh/vD9G6YEdUMCOMD9huo6wAABh2In1", "bEvD/h/cP3B+6wAABhZrnU",
  "UGyQgAKVgKN0bmCN6hvQ/ojxbJiAApWAueVQAABiUkm1", "FJywgAKWgOkNyG4wNkhAAUtASG45kEuSTUORZgGQbyD+QjzFJIiDIswC56wAABh5ppV", "G43xvrjeYQACaIC4N3B+4R5oAAJqD6wAABhZCp0", "FJxvjcAAAoQtkhAAUnG8wgAE0wHhvw/4jzQAATcGwAABg6Cp1",
  "1XG+N2XG8wgAE1QHhvw/4jzQAATkGwAABg2ip0", "bYuL8XrguL+F/DfiOARghT", "DYiAAi9AJC8heYIvKCPQvob0P6I+YKAWgky", "BuN8bvwLjfhuASChx",
  "3iOi/h+icwjsP8b4vxOAWBlQ", "G8R0X8P+4FROYR8b4vxOAThkP", "GpxH4f6Efh+ASklu", "GovEI6J0TkLyG5D8iOARAkt"]

private def bank8 : Array String := #[
  "BRxHIjxAIPxBvMR3B/w3sBgB8k81j6HpV", "G0cRyI8QCD8QbsR3B/w3sBgB8k81jzmpU", "BvhHEI4QPwgb2Ed4H/g3MAIk81i2Goz", "EpgqDwwoI8g/8BgjuD9wywAsGhi4kp1",
  "DhrhHkI74BQP5BuAAAmiGBHGB+4N3PAAsGhiZso1", "BtHEcQjxBIPxBvGR0KZhWAnisEdwf8N/AAsGhh4npU", "bxHEI8QSD8QbkqwR3B/w3sGhhZMoz", "GCwR1gj2CwP2G7DdYH6wR4xVAHgWBi5joV",
  "DXgBAjggR1AEB+EDcIG4ID9VAHgWBiVkn0", "Umwj2Ed04QACk8WD9huw3sH9hHlAHgWBh6DoV", "Gq2Eewj8WD9huw3sH9hHlAHgWBh3DoU", "BkBQVAIRAjjAIPxB+iBH6CwQPGAWBi3tnV",
  "BvhsEfYI5gsD9huw3WB+sEcQPGAWBiXjoU", "wc+ExiWmcoMpOwR9gjvgMS0jFBlJsFgfsN2G6wP1gjyCAYAWBiXjoV", "GunCAAURBAjggR1fCIH4g3EG8QP4gjiAYAWBh4Ln0", "Bhiwj2EcAAApIhxYP2G7Dewf2Ed8BiWkYoMowqGoAAWBiSjoV",
  "DYgjxBHV8IgfiDcQbxA/iCPSmoAAWBh5rn0", "CkhBHCCOAAAUxdOEAApIgED8QbiDcIH4QRwAACnCoAAWBhaLn1", "DVQgjhBHJRAIH4g3EG4QPwgjiKoAAWBhXLn0", "DbwJwKwIwLFagAakCAXFmz",
  "2wfhA/iBIG4MBHGBuAUGjy", "TBCgGjgnghAgZJLrGA4QBkYuqV", "G3B8HwIxHGAYJJMGA4QBjYNnU", "BohHEI7hQICD8IH4QR5MGA4QBi1knz",
  "BoGgCCOEEd8BiWkxQZOQgfggP1HJUAQ4QBj1kn1", "ODgIRxCO+AxLSYoMmiICD8IH4QR9UclwA4QBjYLn1", "N+D4AAAE8XwGJaTFBk8bAYBgclwA4QBi5tnU", "0IAgJeDAwlwA4QBiXtnT",
  "fAsEeII9hoEgPwYCOGA/PRTSwAQBjWHpV", "0UDTISII8QsEfRTSwAQBi4uqV", "DZCwjhBHkIgfosD9TSwAQBiWGo0", "PAQrUAONQA3AwUMMFJUkywAQBj4tnV"]

private def bank9 : Array String := #[
  "BsxHEI9hIP1RgjmD+VBDcQAWBj5spU", "pMxHEI7pwgAFJ4kH4AABTGGCOYP1BDcQAWBjaMpV", "arMRxCPxIPyWGCOYP1BDcQAWBjXMpU", "SgxHEI6hxIP4yYAAKTDBHMH7lBDUwAWBj4spV",
  "BYMWGwRwQI9hGjAABRGEB+2A/HZtOjOQAWBlTmqV", "BaxHEI8g/jIwAAVRjJgAApjDBHMH4utOjOQAWBk4spV", "DRCMjAABXHWwfhA/oSBuDARxgbutOjOQAWBkUGj1", "nTQgAFZYjiEfbCQfkoAABRhhgjmD91pEOQAWBj5Mo1",
  "LWI4hH4kH8ZGAACrDGTAABShhgjmD/3UEOQAWBj3MpV", "FqrEcQj8SD+lAAAKcMMEcwfuUEOQAWBjXMo1", "bGTAABQQRFsI4QRwAAE/BAAAk0CGBHUEOQAWBizljU", "Bvh4VgRgYEK1AA1kBEOQAWBiXFmz",
  "DWH4g/8IQbxCjBHGB+w3OQAWBh4qmS", "BrD8QfiEINxgjjA/Yb2Bg1GmR", "FhHYjhBHCDYfhBkN6BgjmD9huooYgDe8cBkWonV", "BABACCO8AQR9CCOCBHUUUAbzgBjXmpV",
  "NMGH7D9iOw/WB+sEeUUAbzgBi5joU", "DWGH7D9iOw/sH9hHUAbzgBiSDoT", "DQgfhA/CCOED8EB+bzgBh1kny", "WxHIjsPyH9h2Q30NDCOYP2G8ihuaDwcBj4qmV",
  "DQQI73NlBHg2sBBAjhBHJAjwgR+gUPQ4OABi3tpU", "QR0CCOAAAUkII8CBHOZzQYMCk+Cgg4OABiaPpV", "BoQR0CCOqEEeBAj+Cgg4OABiXmpU", "BgYMPwAACksP1gjsP1gfrBHfAYlpYoMkwmKSAOABiZjoV",
  "1wEH6og/iCOIP4gfxBHAAAlQqSAOABh5Ln0", "NYYfsP7COw/sH9hHfAYlpYoMlwyAOABhXjoT", "Bog/EH4QRxB+ED8II4iuABg4Lny", "PgYfsP2OGH9g/YjygMBhABJi5joV",
  "NuAECOCBHdACCOYMBhEgBi3tnU", "CAEEcII7wNBQEAApIQRwQI5hhwBEgBi3mqV", "GvAED8IH6oQPwQH5hwBEgBiVkn0", "aw/Yf8MP7B/YR5wBEgBh3DoT"]

private def bank10 : Array String := #[
  "BBHCCOjFAQR4II9DigKAIBxi3lp1", "0wsH9g/VAsGH6wP1gjqAoEgBh3joU", "NCB+ED9IPAQfxA/iCOoEgBhYLnz", "Bhh+w/AAATljhh/YP7CO+AxLSYoMmQqAKEgBh6DoV",
  "cBB+IPwAAE0d8BB/ED+II4AACbC5YAEgBh5rn1", "NYYfsPwAAE8eGH9g/sI74DEtJigydDYAEgBhXDoU", "DRB+IPyUQEH4QPwgj8sgBg3Lnz", "MGH7D+wYfrA/WCPGKoAsABiZjoV",
  "BrwBA/CB+oBA/BAfqoAsABh1kn0", "pLD9h+6cIABSeGH9g/sI8oAsABhaDoV", "NVYfsP+GH9g/sI8oAsABhXDoU", "BkCII8QRyBCOMAhH6CwQPOABxi3tnV",
  "b4WD+wfmDD9YH6wRxA94ABh3joU", "MHPhMYlpnKDKTYP7B++AxLSMUGUmwYfrA/WCPIIHgABh3joV", "a6cIABREIH4QP1fAQfxA/iCOIHgABhYLn0", "DDDD9h+AAAUkQ4Yf2D+wjvgMS0jFBlGFQxAAABhyjoV",
  "aIPxB+r4CD+IH8QR6UxAAABhZrn0", "UkQfiD8AAApi6cIABSRAQfhA/CCOAAAU4RAAABg6Ln1", "aqIPxB+SiAg/CB+EEcRRAAABg3Ln0", "2QgAEpgcrAjAyxWoAGqQCAXFmz",
  "NYbiDeoUYI4gvDAjmDdheAThkS", "GsNxBvgwRxBeiChgRxgfmDdheAWBlR", "14GG7C9hfYN7COASChw", "NCAQbiC8QXhA3CCOAUklv",
  "B0GYF4E4EwRA1AA1mAVEguNQuGD1WBmXFm1", "bBsEfYI+6CwP1gfrBHUSC41SGD1WBl3joV", "aKBpwhkEfII4hSC41SGD1WBlXLp0", "BuQR8gjhBkD/IH4ABrkAi41SGD1WBk3klz",
  "I+wGQI8QP+wFQI4QN/B/4N7GBcb6KhG8erWhoWGo1", "E2EQI8QPwoDygMkCPqwR7B/YwLjUKhGD1WBm5Mo1", "Dcgj5BHsgf5A/AANfgEgwLjUKhGD1WBmXkl0", "BQMUDCCPIP4gojiDcgxLekRQ5N2AeI/D/huoYFxqcKw75vWhn5Mo1"]

private def bank11 : Array String := #[
  "UBAAKI0nCAAURvAnAmC1qABsMAqKHBIABiXFm1", "2II8QR9bCIH9ED+II8AAAnQqHBIABh5voU", "GhBHCCPwED+CB+EEe5XBIABhXuoT", "cJCOoRwgfvgFBINxgjuD9wbyeM4AsGhjYnpV",
  "2QjqEcIH74ChINxgjuD9wb+M4AsGhi5Mo0", "UCEcAAApNEdQfxAIN4ymQ40CUyD0+fnJxwC4R+H/DeQw4AsGhi1npV", "NEI6tEdQfxAIN5kGKD0mKHJyQC4R+H/Dcw4AsGhiWLo0", "EgEEcII8hwED+CB+EEemAgAmwiGJBwABiYPp1",
  "YWwR9gjwAACdDbA/2B/YJgw4AUBjSDl1", "DQQI4IEeIH9ED+II9MBABPhhNIAAVR8Jgw4AUBjYPp1", "HEJpAACuNg/sH+rFg32wb2EfwmDGgABiyCh1", "dSCAAVlII6QR9sEgfyQP0gj04EIAJmCS+EwIAABiZvoV",
  "II4QR94CB/BA/CCPTAQATUGE0gABVhUQwIAABiXup1", "arIR5CPxIP6QfyEenAhABNwaUQwIAABh3uoV", "bMF4E4EwQitQANvgEwIAABhXFm0", "DQgfhA/eCkG9iyDeQfyEd4gAfECIAABg4Jnz",
  "NEH8g3iCwjhgR7BuAUGjy", "HQZgeHhMGRA1AA3KAVAmhWuAQBj3Fm1", "NgsI9hH3QYfrA/WCOoEMGuAQBjXjoV", "DU04QkI+QRxCEMGuAQBi3Lp0",
  "DZCPIRwgkH+QPwADdYBMGuAQBiXklz", "CBh+w/AAATl4GG5Fg3sI52s0GOAQBjyCh1", "N8PCYMaBqABu8A2s0GOAQBjXFm1", "2QjyEekH+QPwADeIBIs0GOAQBi3kl0",
  "VBUGedIR1LBAsY4QBj2rnV", "BYWAQBAAAAURMONUsEDw4QBjWjnV", "UBAAKY0nCAAUx8PCYLNagAb3AKlggOAQBi3Fm1", "0QjiEclsBB/RA/iCPAAAJ8NggOAQBiZvoU",
  "NEI4hH4EH8ED8II8IogOAQBh3uoT", "EI9EdQfkCDfh/w3kkvygHGGhkWGpV", "2II6QRwQH/QSAYEdYH8l+UA4QBjWHo0", "FkR3CwQh/WGZHx/Z6bPUAVGGhlZQqV"]

private def bank12 : Array String := #[
  "BCPpEcQftgWAAAFEYwjsP7JBDVwa0WBk6MpV", "BohHIjiD94JNYwjsP5BDVwa0WBkYspU", "CCOIRxCPIcCD+CB+EEemAgAnQqkEPTywWBkYPp1", "QRxCOIR+BB/BA/CCPTAQAT4YTSAAFZVIIblCwWBkYPp1",
  "kI5EciPvBD+kH8hHpwIQATEFVUgh6CwWBj5voV", "DQgfxkwAAUISWQfhA3sI9g3kEPQa0WBj0Gj0", "CCOiSEcIH4AABSQAAJNAjBHE9Ih6CwWBkTljV", "KBCPpEcQf0cJGEdh+JIIauCwWBkWGpV",
  "EoQP4yMAAFZ2QfhA3dSCAAVIbCOGBHsG4kgh6CwWBj0Gj1", "DZg8PCYLCVqABoqAMgh6CwWBjXFm0", "0QfiD94Ihvosg3kH8hHeIAHzgIh6CwWBi4Jnz", "GkPyG/hMR7hTCOYP2G56CwWBiYqmS",
  "DSH5DcQmI5hHMH7DewWBhVGmR", "IjpHRH6N0x+i+jsP2G+LzGSAA+C4ZJk2onV", "NEI9EfgQf0N+OH9C8wb8LzJAAQLmhjUGj0", "sLDAgjqD/HCPQ3AAAKTYR+G4jJAEALmhj3Fm1",
  "2wsMCCOIP1ccI9Dewj8NzJAEALmhjTljU", "aIPxB/EEcQf0QP4gj0gGAUBh5PoT", "bgSEei5w0IAKIyEeU1vZEAFX4BkI7IEeU1nM9zWdGBV+AZRKwbIABi6Lp1", "b0EhHpCPISEfII8hKwbIABiVkp0",
  "JCPIR5FIcwxObNb0s6vys0AyEdkCPIpBimt6WRR5WaAZfJSBIABi6Lp1", "NkI9IR5FIcwxObNb0s6vys8AyEfII8ikGKa3pZFHlZ4BvJSBIABiZLp1", "0QfiD+II4g/ogfxBHtZSBIABh5PoU", "GyD+kH8g/yB+AAaYgDSyBIABhXklz",
  "GiD8QfhBHEH8ED8II9IABg3joS", "pOUNCAChgiD+kIum++AApwgCIP4gjiD+i5Q0IAKGDED+II9ICACUmLSBwABiaPpV", "DXgEH4g/CCOIP4IH4QR6QEAEkbSBwABh4PpU", "DwEH4g/CCOIP4IH4QR6QEAEsYSUAAKT5YQAABh4PpV",
  "N8CH5D+QjkP6QfyEelBCACRCrYQAABhZPoU", "bMR4AACTCxHYj2EcAA09AEQAABgyDlz", "aINyG8g/Ib0sg3kH8hHeIAHjwCAYJny", "kI8hHugkJCPIR5CkUK0TwBxj6Lp1"]

private def bank13 : Array String := #[
  "DYLB/YP90GH6wP1gjqFAbIABiXjoV", "2QjyEeEJCPkEcQlAbIABh3Lp0", "GyD+QfhBIP8gfgAGo4A7IABhXklz", "DII+QR9CQjyEfiW0gGCABxjXLqV",
  "OJCPIR7ZCPIRyK0gGCABxi2rqV", "Bsg/kH9IP8gfgAGpoAkSAZIABh3kl0", "sFgfrA/2Ck4QACkmD8MB+GBHUkYDwYUBjYDp1", "EQP4gfwnIAAURpOEAAojIPyQH5IEeUGwDwYUBjYPp1",
  "CEcQj78FJwgAFMRCPEEdwsJVTQDwYUBi6Qp1", "BUFQZBHyCPSEdTQCxkgBi2rnV", "kH8g/tkH+QPwADVcAVVNAPEgBiXkl1", "UBAAKUNJwgAFKGQgAErByYLNagAasgCpoBIABh3Fm1",
  "0QfiD/lsBB/RA/iCPAAAJqDoBIABhZvoU", "DRB+IP+BB/BA/CCPOLIABg3uoT", "DwBB+IP2OBB/BA/CCPTAQATkzQEjgUBi4Pp1", "+Ah+Q/Y4If0g/kI9OBCACaOmOADgUBiZvoV",
  "BtsEfYI9lhHbAjuADgUBh2rnU", "CMA9DSajBgUlkqGOhUWs64FJjAoyoY6FMazrgUlriUWDQYUlZN4AAUBi3Fm1", "CbBH2COhIEfdgj9gR5N4AAUBiVmqV", "CsI9hHkoCAAUxsI+wR914AAUBh3LqV",
  "BqWD+wfoAAAnwktg/2B/4AAUBhSDl0", "8Ag/EH7wcCD+CB+EEemAgAmIOtASaABiYPp1", "eBD8h/4cEP6QfyEenAhABMwd04AaABh5voV", "mI7EeAAATUHWI6wRwADXEAQAACmOlAAABhaEl1",
  "2YjsR4AABNwWI9hHAANcwBJVAAABg3El0", "0QbiDd4IhvIsg3kH8hHeIAHxQCAYJnz", "0huQvyFMI7D8YI7DdheAThkS", "GkNyF+GEdh++CjBHMH7DdheAWBlR",
  "DZCIbkLyF4g3EH4hHeIAHywCAVpnw", "1iQjkL5oFITkJxBeINxB+ARAkv", "BD/QR/w/cI6MRhHYfufJYTH4OKGhl5yqV", "0hvxHRvw3cH7EcYI5g/Yb/JYTH4OKGhlZKp0"]

private def bank14 : Array String := #[
  "BAAAFJIb8R0b8N3B+xH4GCOYP2G8recdAAwBj2Kp1", "QfyFD/wfvBHI1YI9g/UecdAAwBjZyqV", "bqIN/CPQ38G7wP7COsD+wb+cdAAwBi0HpU", "Q/cEf8P3COmRBhHYfqf5/AAwBjZyqV",
  "NIb8R0b8N3B+xHAAAKIjBHMH7DdR5/AAwBi6IpV", "DSG/EdG/DdwfsR9RgjmD9hv5/AAwBiZopU", "BpC/h+i/F/Ddh+YP2G7C9/AAwBh2BlT", "GkL+H6L8X8N2H4wR2G7C8wBgzhkS",
  "CIfnAj/h+4R8jCOw/29FAAWBi5Mp1", "1BB/Q/OCOMEe9FAAWBiTljU", "FHTg9s9ABS8gBkH8BzW8jXT0DFLyAFQfvA/HAjrdOD2z0AFLyAEMCOsD+xFAAWBiWHpV", "FESH9CP+H7hHTYwjsP9FAAWBh6Mp1",
  "N1If0I/4fuEdIwjsP9FAAWBh2Gp0", "CgQIP6H5wRxgjjBHMWCIAABiTljV", "NIb8R0b8N3B+xHoGCOYP2G5uCIAABiWKp0", "Ib8R0b8N3B+xHogAAUkYI5g/Ybvo/SIAABjWIqV",
  "BDfiOjfhu4P9YjoMEcwfsN9HIIAABiZoqV", "3Uhfw/Rfi/huw/GCOw3YXnIIAABhzhkU", "CG/EdG/Ddwf0gAAKSxHoCABJwRgjmD9huJoIAABh1GqV", "GqyBAAlIJC/h+i/F/Ddh/yjBHMH7DdhfoIAABhWBlU",
  "aQ34jo3xvw/YjgAASsEwjmD9huIAABg5KmT", "B4HREEdoI74Ed4I/oHw/eCPBrkDDa0AWwI9glNAAQBi5toV", "2QfqD8cCOIeEfwjwYEdYH4lNAAQBiYHp0", "g/AAAKTQ/8H7wR1jJBrhaBikywR7B+poAKWBiaHp1",
  "GiD9Wh/4P3gjywR7B+poAKWBiVnp0", "EH5D8QjxgdkN/gxBuIPxCPnhqBOAAWBiXpo1", "BtD9H9EeMDtG/wdDeh/RHzwxOAAWBh4pn0", "oEH8pnQpmCsBSaH/g/eCPKaxkPBCmNdr7MUmUzoUzBWApisEewf2DAAKWBiZHp1",
  "Bog/Vof+D94I6xkg1wtAxRElWCPYPzAAKWBh5spU", "TpBAAmYNBC/h+i/F/Ddh+MEcwfsN2F9gbAAcQBi2BlV", "bNCmAVgJqCIN/CPQ38G7wP7COsD+wbiYAAQBh0Hp0", "UQpgFYCbgkN+I6N+G7g/ohTAVgJRAsR6QAAFJGCOYP2G9gAAQBhZoqV"]

private def bank15 : Array String := #[
  "arJCmArASmBIX8P0X4v4bsPyUYI7DdhfKXK5UiRN2BlzhkU", "iH9EAACnCj/h+4R6LGSDXK0DFOGkAACdgxhHYf+SkVK5UiT5cBm5sqV", "hD8AAAoIKP+H7hHWMkGuFoGKCCAAAnoOxhHYf35KXK5UiT5cBm6MpV", "aQ/AAAKGCj/h+4R1jJBrhaBihggAAJ+CrGEdh/5KXK5UiT5cBmZspV",
  "JyggATCBIb8R0b8N3B+xHAAATCBZJBAAoQjBHMH7DfyRq5XKkSfN2BnWKpV", "JUoAAFZmCABLoHSF/D9F+L+G7D9UYI5g/YbsL/JS5XKkSfN2Bm2BlV", "bOAABMoEhvxHRvjfh+xHAAAl8DSmEcwfsN5S5XKkSfN2BmZKmU", "GnCiDfwj0N3BuAABIEBsI4YEewby5XKkSfN2Bl0Gjz",
  "aQ34jo3xvw/YjhgphHMH7DdXKkSfN2Bk1GmS", "BphoR0X4idE9C+hvQ/ojqkSfN2Bj3gkx", "Btw/4bqEfhv4R2oAG64AyfN2Bi3Fmw", "HBwfyD98BQfywR1gfuWAwEgBiaHpV",
  "2jh+IP4gof2Eewf2AwEgBhzmpU", "N8H4QP9B/sD8wEgBhWGoz", "EcI8hHTwxQj+BhHcMsALAJNjYkp1", "Bw1wfyD98BQfgAAJorBHWB+54AEgBh5so1",
  "DaOH4g/iCh/GR0KZhWAnjYR7B/4AEgBhYnpU", "3h+IP4gofkthHsH8gBg5Moz", "8DweD8IH+hoP7CPsD9STB4AA1i2Go1", "DXB/IP/BQfywR1gfyYNAABh5npU",
  "pLg/kH7pwgAFJ8FB/LBHWB/4YNAABh6HpV", "DVeH4g/EKH9YR7B+YNAABhXHpU", "BTPkRZ5oUyLmu/fCvTACQ8EeII5g0EfoCmfKaztQpkXd+8FOiAFsCP5ZzwAA1i4tnV", "Btg4P5B+4KD9YI6wP7OaAABh4npU",
  "cHRlM6FM5VgKS4P5B/GR0KYwrAUkpnxIucmud0OFeuAFQfrBHWB/pZQAABh4npV", "BrpwgAFEXB/IP1fBQfrBHWB/ZQAABhZMo0", "BYUAAAFJ4fiD/gQofxkdCmMKwFGGwj2D9RxAAABh2HpV", "aq4P5B/4KD+lWCOsD9xAAABhZso0",
  "FEZHQpjCsBSQAACmPD8QfujKZ0KZyrAUmh/GR0KYwrAU4bCPYP9BAAABhWnpV", "GqkvD8QfiFD8RbCPYPxAAABg3Mo0", "28CcCCAAQSBg8YlpygyCQNitQAN/wBcBg3Fmz", "BvDcQbxBoNwwI9g3cBg0Gjy"]

private def bank16 : Array String := #[
  "MZHyORjGP8b434f8R4UYACDQOSSAWUsWBjYLqV", "DeMf4/UDgj43EMX4v4b8P+I6SAWM0WBi3ioU", "YLCPYR7Ab6TE1y09R5CIFh+w3YbrA/WCPw7zAEDBsWBkXjqV", "CEcQjp4DfSYmuWnqPITAiD8QbiDcIH4QR4PoMS09QZCYHNcMAQM0WBjZvqV",
  "G0g6LxzEtO+oMrQQAkPyH+kgRyG4AABTGQbyD+Qj8OKABkgBiaJn1", "DegIfkP0gjkNyUQbiD8QjkKABkgBh4Jn0", "DdCPoRyKH5kgBhWrnT", "4OAg/EH4QRBHEG4gvEF4QNwgfqSAPBsWBjUjn1",
  "DQ0Mf4/UDgj43fAYlpDFBlZxfi/hvw/4jopIB40WBi3ioV", "EAQEPyH8gkEchvpC8heINxB+IR1VJAA0WBiYJn1", "BvwfBjhYAAAJkL4DEtJigyZDIAEgBhZtnU", "GhAECUcMsgBg2jnT",
  "UfFbaqACn9AC+K2lUAFP6AFwfyD9z4zW2ugAp/QA6DQPwwI6wP/DNAABh2HpU", "HgINQHUG4VBqGVBqSYNAABiYtnV", "2x+Q/sKH6phHYfyYNAABh5spU", "Umx+Q/dOEAApPFD8AAApjGEdh+YNAABhaMpV",
  "NVsfkP+KH5LGEdh+YNAABhXMpU", "JQx+Q/UOKH8ZMAAFJjCOw/cIPAABh4spV", "FgxYeD8IH9hGjAABRHoH+wPx2bOaAABjTmqV", "Bbj8h/Q/jIwAAVRjJgAApjGEdh+LrOaAABi4spV",
  "DRCMjAABXHXhuIN6NBuGBHsG7rOaAABiUGj1", "nTQgAFZx+Q/2wofkoAABRhjCOw/dZQAABh5Mo1", "LcfkP+KH8ZGAACrDGTAABShjCOw/9xAAABh3MpV", "FquPyH/FD+lAAAKcMYR2H7hAAABhXMo1",
  "GxkwAAUEEReH4g/AAATsEAACUwIwRxAAABgzljU", "G+HhBAAIPgMHjEtOUGQfAc0VqABo1ACAXFmz", "bjchv4VDe4UwjmD9huAYqmS", "KTk/IgAp0DeBTgQQACEYDTk+RABNUBagAaOQAyUwAeIBi3Fm0",
  "DRBvw3obxBYRwwI9g3UwAeIBiUGjz", "pGU3t6oAKA+ADIP3B+oP+gXGU3t6oAKA+ACGBHWB/blUUA4IBj2Ho0", "ER8jpHcLBKwo8kmKooAVNANlZkqV", "BD/cfo/bAsAAAKIxhHYfmDFUUA4IBj6Mp1"]

private def bank17 : Array String := #[
  "GkP8fo/eCTWMI7D+S0qA0WBjYsp0", "BA/EH4g/hAJAjkN2JBvIP5CPICACXDbV2k7Q0WBk3ppV", "DQf0P9oftAKBHRuwoN1B+oR7SWk7Q0WBkYJn1", "Dwf8P3yJAAFZ4f6cB4Efhv4N/B/aSwjQ0WBjxioV",
  "Hg/4f8PzgHAj43RwbuD9wj7aS0lA0WBj3ioV", "Bw/x++RIAArOP9UDgj434b8P+I6tpLeA0WBjVioV", "NjOgAApQiDel4b0N7CPYN5LeA0WBi0Gj0", "FJyi9vVABQMwAZB+4P1B+6co0e3ugAoGYAOgucovb1QAUDMAEMCOsD9yfWsQAWBj2Hp1",
  "OgwQf8P6H/Eglg/MOS1uCQWBkWGo1", "cKiDfOG9DfbCOGBHsG5hyWsQAWBj0Gj1", "B1IIABWSH9j9H+8axhHYfuSWsQAWBjWLp1", "CM1AABWRB/vD+h+AAAUYQAAE/BGCO5JbQAWBizljV",
  "DfC8IIABAKAbKVqABpbADJbQAWBiXFm0", "NIb43Rv4TEcYUwjmD9hvbQAWBh4qmT", "GkNzBQjovSFoX0N6H9EfQAWBhXgky", "3G6NxCYjovMI5g/Yb2Bg1GmR",
  "IRwgjiD8gQfiEcQfhA/CCPB9BiWnqDIDQC4ItYC8oIBkXjqV", "aIPwgfiDcQbiD8QbhA3CB+ItYC8oIBj0jn0", "DI/EfH5GP8j4/4f8R4UYACBEA5IItYE8oIBkYLqV", "G4/4f43xvj/G74DEtIxQZRHhvw/4joItYE8oIBj3ioU",
  "BDH/D/G+N8f43fAYlpGKDKY8N+H/Ed8BiWkYoMpLgi2g8oIBj3ioV", "DSH4g/IbkNyH5DdUQbiD8Qjkoi2g8oIBjYJn0", "GkY3IbkUNzB+w3toNCoIBjWonT", "bxw3EG/Gg3sG+g04IBiUGjy",
  "UR9CPQ3yhvQ/ob6DfQf0R5BErAXlDA1k0kl1", "aIRwgjiDcQbiD8QbhA3CB+IRxErAXlDA1kUjn0", "UJj8jH/EfH/D/iPCjAAQQgHLBErAigIBj4LqV", "N4j8R8b434f43fAYlpGKDKI8N+H/EdBErAigIBjXioU",
  "CHEfiPjfG/D/G74DEtIxQZTHhvw/4jvgMS0jFBlJkES0CgIBjXioV", "GiEcQjkNyG4g/IbqiDcQfiEclES0CgIBi4Jn0", "G5w/EH+AAAS4Vgjy0CgIBiXFmz", "BucPxB+IuDBH0CgIBhzljS"]

private def bank18 : Array String := #[
  "CBDfG6N2JiOxgwRzB+w3knw2A04IBkWKo1", "CdDmc3DBgVnSG+N0bsTEdjDCOYP2G5jw2A04IBj4qmV", "aQ3EMbo3EGI7Dfw2A04IBjWonU", "0Qb8cN6G/FhHsG42A04IBi0Gjz",
  "4j+EfG+N8f43nBu4P8jmPGxkAXlDA1l5CoV", "QRwgjiDfSG8g/IbkSDeQfyEcwKxkASgIBkXppV", "BoR9CPtDehvoP6G+g30H8nkQAS4TGhkASgIBj0jn1", "IRxCOQ3IbiD8huQINxB+IR5AQASEF8iQABWTGhMOCgIBj3ppV",
  "NCPoR0b6jdQfo3RQbqD9QjyeRABIwVTArGwCgIBj5Jn1", "CiPRH1G6qN6H6N6G9D+iPJ5EAElB1MaGwCgIBjVpn1", "aIP84f0P8AAAT4Vgj6GwCgIBi3Fm0", "DRB/nD+h+IuDBHGwCgIBiTljT",
  "GkL0X0N0X2LQvob0P6I6gIBhXgky", "CEH4g/IcJAQfhA/CCPB8xiWnqDIRwDqwB4LgBi3jp1", "G0N6G7GQUN9BvoR7AHkgBh0kl0", "Bog3EG8QIgRxBuEDcIH/kgBhUjnz",
  "OH/D8hwzh/4P/CPCbAAQmgFhwFPEgBiaQp1", "BQcBBuIN9eBECOIN5BvIP7NAPEgBiVpn1", "Dcf4/IoTH/D/iPCbAAQogHNAPEgBh4Lp0", "G43xuoHBHxu+AxLSYoMmQ8N+H/EdPEgBhXioT",
  "BB+IP08OBB+ED8II8HzGJaeoMhVAKOKAoEgBiXjp1", "BwIbkN9eAkCOQ3AAATRkG8g/kI4AACdC5YAEgBh5pn1", "NEMb43UDgj43fAYlpMUGT4eG/D/iO+AxLSYoMnjYAEgBhXioU", "DSG5DeQSCOQ3JRBuIPxCOIsgBg4Jnz",
  "CYgBA/CB+ICD+IH8HuGJaeoMhdAIwCCAKkABiXtnV", "OmhAAKyINxBvsHjEtOUGQvgEQbhA3CB+I4AkABh0jn1", "NCChvQ3YCChvoN9CO4AkABhUkl0", "4cP+H5DhocP/B/4R4UYACGMAsWCApIABiYDqV",
  "BvQcN+G/QQQACGUA43cG7g/cI+CApIABh3ioU", "cHAQbiDcAAApLEHjEtOUGQzgEQbyDeQfqK4BIABiVpn1", "BuN8bqwQACGkA43fAYlpGKDKELg3cH+K4BIABh5ioU", "FJxvjcAAApi6cIABSYIABDWAcbvgMS0jFBlGHhvw/4jo4BIABhaCoV"]

private def bank19 : Array String := #[
  "1XG+NyWCAAQ2gHG74DEtIxQZSh4b8P+I6P4Dw4IBi3CoU", "B4dBw34b9BBAAIbwDjdwbuD9wjvgMS0jFBlJkeQKA4IBjXioV", "BsgINxBvIQeMS05QZDiASG6sg3kH8hHeQKA4IBi4Jn0", "gIY3xuAAAUmCAAQ5gHG74DEtIxQZQweG/D/iO+AxLSMUGUxUN/AA4IBjXCoV",
  "DSG5DdWDxiWnKDIdQCQ3JZBvIP1FN/AA4IBi5pn0", "+AxLSMUGUnG+NwAACmLnwmMS0zlBlJggAEO4Bxu+AxLSMUGUcHhvw/4jvgMS0jFBlGF/AA4IBiaCoV", "GqkNyG5LB4xLTlBkPIBIb0og3EH4hHkV/AA4IBiXJn0", "BshAAJXA5BAAIewDB4xLTlBkPYBwIVqABrRAC4IBhXFmz",
  "If4/R+kEjFR2H5glwgHkg1j4rqV", "GkN8bo3GCYj0DBHMH7DeXSAABh2Ko0", "CH+P0flBIxGEdh/ISIAABh5MqV", "NIbq43RuMExHMI5g/YbyIAABhZKmU",
  "II+UeEfQjkUJYR5DdAAANiXEqV", "GhA/48H+g/4UNgf6IAABhZNnU", "gf+D/QfxBQEAApKhKgwAEhQFsCPsD8dAIAABh5RqV", "BB/vD+h/IUBAAKIsSoMABIcBWCPYP/AIAABhZMqV",
  "0QbsiQgAUYeG9DfVlsI6wP7BuIAABg0HpU", "gg3AAAKS8HDehvYR7BvIHYAABh0Gj1", "cCG7IiEACs43RvIQACRoDrEcAAAoiYP2G8h4AABhXIpV", "Bog/44f0P+CLB/4AABg5NnU",
  "CH+P0fnBQEAApKZSoMABJEBMI7D+wEAAwBh5RqV", "BBuAAAUYeG9DfbCPYN7BQAABhUGj1", "aQ3xujfWQgAElQFiPSjBHMH7DdQAABg4opU", "IbgAAFJxujcAAAoQyEAAkuAsiQgAUliOAAAU4RgjmD9huAaIpV",
  "DSG6uN0bsshAAJMgLEcRRgjmD9huAWIpU", "EgIN+OG9DeQsI4YEewbuAUA4QBiVGmV", "NAQ3xujdoJCAASdAWI+DBHMH7DcQs8A4QBi4opV", "CG+43RvIQACT4DGR0KYYVgKosR8MH7DedA8A4QBi6IpV",
  "aQ3VxujeQgAEoQGMjoUwwrAVxYjoMEcwfsN9A8A4QBiXIpV", "SBDfG6N5CUToUyVYCUYDrEcYI5g/YbiFgA4QBiZKo1", "CG+43RvKJ0KZKsBKUBVYjspg/YbvoAA4QBiaKo1", "aQ3VxujeUToUyVYCU4DqxHpRgjmD9hvoAA4QBh3Ko1"]

private def bank20 : Array String := #[
  "g/ZEQgAVnh/Q/AAAKCDowR9FNeeoABjTljV", "G0hAAJVgOQQACBeANhitQANgoAVNeeoABi3Fm0", "0heQvMFCOi+4WhfQ3of0R9eeoABiXgkz", "BuL0X3gphHYfonGCOw3YX+eoABhzhkS",
  "Nxei/DCOw/ROrAowRzB+w3YX+oABhWBlR", "NNwFcI+L8TgAB8iAOJ+F/DfiOoABgxghQ", "blEdF6J0TkLyG5D8iPJgKAVgkv", "DUYjkR2I7UADYiAHiOATFmu",
  "DWI8TAKw/If2EfiOATEit", "DcfonYjsP8b4vxOAUBlM", "3G5EfG/EfiOASjiL", "DUP0eby+Tx8AoQq",
  "1D5CcheQ3IjxcAiQJ"]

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
  let text := (if k < 10 then (if k < 5 then (if k < 2 then (if k < 1 then bank0 else bank1) else (if k < 3 then bank2 else (if k < 4 then bank3 else bank4))) else (if k < 7 then (if k < 6 then bank5 else bank6) else (if k < 8 then bank7 else (if k < 9 then bank8 else bank9)))) else (if k < 15 then (if k < 12 then (if k < 11 then bank10 else bank11) else (if k < 13 then bank12 else (if k < 14 then bank13 else bank14))) else (if k < 18 then (if k < 16 then bank15 else (if k < 17 then bank16 else bank17)) else (if k < 19 then bank18 else (if k < 20 then bank19 else bank20)))))[i%32]?.getD ""
  decodeSaturatedCell 21 i (bases[k]?.getD 0) text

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

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance8.complete G conn distance cap floor ordinary atA atB near
