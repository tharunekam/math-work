import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Minimal
import Mathlib.Tactic
import Mathlib.Tactic.Push

/-! The finite and geometric arguments for marked vertices at distance at least six. -/

namespace W402

open SimpleGraph

abbrev EdgeList := List (ℕ × ℕ)

def name {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V := (xs[i]?).getD fallback

theorem name_at {V : Type*} (xs : List V) (a : V) {i : ℕ} (hi : i < xs.length) :
    name xs a i = xs[i] := by
  have eq : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun o : Option V => o.getD a) eq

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

end W402

namespace W402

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

end W402

namespace W402

open SimpleGraph Finset

/-- The common-neighbor consequence of excluding a square. -/
def UniqueCommon {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ {a b v w : V}, a ≠ b → G.Adj a v → G.Adj b v → G.Adj a w → G.Adj b w → v = w

end W402

namespace W402

open SimpleGraph

theorem uniqueCommon_of_no_square {V : Type*} {G : SimpleGraph V}
    (h : ¬ cycleGraph 4 ⊑ G) : UniqueCommon G := by
  intro a b v w ab av bv aw bw
  by_contra vw
  exact h (square_of_four av bv.symm bw aw.symm ab vw)

end W402

namespace W402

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

end W402

namespace W402

open SimpleGraph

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

end W402

namespace W402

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

end W402

namespace W402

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

end W402

namespace W402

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

end W402

namespace W402

open SimpleGraph

theorem pathLabel_le {d j : ℕ} (bound : j ≤ d) : pathLabel d j ≤ d := by
  unfold pathLabel
  split <;> first | omega | split <;> omega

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

end W402

namespace W402.BitParallelReach

private def units : Nat := 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001

private def highBits : Nat := 0x20000080000200000800002000008000020000080000200000800002000008000020000080000200000800002000008000020000080000200000

private def lowBits : Nat := 0x1fffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff7ffffdfffff

private def gather : Nat := 0x1000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001

/-- Bit u is set exactly when row u meets the frontier, for graphs on at most 21 vertices. -/
def step (packed frontier : Nat) : Nat :=
  let hits := packed &&& ((frontier &&& 2097151) * units)
  let flags := ((hits + lowBits) &&& highBits) >>> 21
  ((flags * gather) >>> 420) &&& 2097151

/-- Each 21-bit field records the previous recurrence at one exact path length. -/
def extend (packed allowed : Nat) : Nat → Nat → Nat
  | 0, frontier => frontier
  | remaining+1, frontier =>
    frontier ||| (extend packed allowed remaining (step packed frontier &&& allowed) <<< 21)

def layers (packed pivot depth : Nat) : Nat :=
  let origin := 1 <<< pivot
  extend packed (2097151 ^^^ origin) depth origin

def layer (table depth : Nat) : Nat :=
  (table >>> (21 * depth)) &&& 2097151

/-- Visit selected vertices in increasing order, returning the first witness. -/
private def firstVertex (visit : Nat → Option (List Nat)) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | fuel+1, candidates =>
    if candidates = 0 then none
    else
      let rest := candidates &&& (candidates-1)
      let vertex := (candidates-rest).log2
      match visit vertex with
      | some answer => some answer
      | none => firstVertex visit fuel rest

structure Cache where
  rows : Nat
  reach : Nat

/-- Search through admissible unvisited neighbors in increasing order. The list in
the accumulator is already oriented from the latest vertex toward the start. -/
def seek (cache : Cache) (pivot : Nat) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, u, _, reversed =>
    if ((cache.rows >>> (22*u)) &&& 2097151).testBit pivot then some (pivot::reversed) else none
  | remaining+1, u, used, reversed =>
    let neighbors := (cache.rows >>> (22*u)) &&& 2097151
    let candidates := neighbors &&& layer cache.reach (remaining+1) &&& (2097151 ^^^ used)
    firstVertex (fun v => seek cache pivot remaining v (used ||| (1 <<< v)) (v::reversed))
      21 candidates

def search (cache : Cache) (pivot neighbor steps : Nat) : Option (List Nat) :=
  seek cache pivot steps neighbor (1 <<< neighbor) [neighbor]

end W402.BitParallelReach

namespace W402.BitTriangle

private def units : Nat := 0x100000400001000004000010000040000100000400001000004000010000040000100000400001000004000010000040000100000400001

private def copies : Nat := 0x1000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001

/-- Reflect the triangular edge field into its full symmetric adjacency matrix. -/
def adjacency (graph : Nat) : Nat → Nat
  | 0 => 0
  | u+1 =>
    let row := (graph >>> (u*(u-1)/2)) &&& ((1 <<< u)-1)
    let column := (row * copies) &&& units
    adjacency graph u ||| (row <<< (22*u)) ||| (column <<< u)

/-- List the selected bits in increasing order. The graph representation uses at
most 21 bits in each row, so 21 steps suffice. -/
def vertices : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, mask =>
    if mask = 0 then []
    else
      let rest := mask &&& (mask-1)
      (mask-rest).log2 :: vertices fuel rest

def neighbors (rows u : Nat) : List Nat :=
  vertices 21 ((rows >>> (22*u)) &&& 2097151)

def neighborhoods (order rows : Nat) : Array (List Nat) :=
  ((List.range order).map (neighbors rows)).toArray

def cache (rows pivot depth : Nat) : BitParallelReach.Cache :=
  ⟨rows,BitParallelReach.layers rows pivot depth⟩

end W402.BitTriangle

namespace Erdos64BoundedCycles

open SimpleGraph

abbrev EdgeList := List (ℕ × ℕ)

def name {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V := (xs[i]?).getD fallback

theorem name_at {V : Type*} (xs : List V) (a : V) {i : ℕ} (hi : i < xs.length) :
    name xs a i = xs[i] := by
  have eq : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun o : Option V => o.getD a) eq

theorem index_of_mem {V : Type*} (xs : List V) (a : V) {w : V} (hw : w ∈ xs) :
    ∃ i < xs.length, name xs a i = w := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, (name_at xs a hi).trans eq⟩

def required (i : ℕ) : ℕ := if i < 2 then 2 else 3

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

theorem pathLabel_le {d j : ℕ} (bound : j ≤ d) : pathLabel d j ≤ d := by
  unfold pathLabel
  split <;> first | omega | split <;> omega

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

def widthFor (choices : ℕ) : ℕ :=
  if choices ≤ 1 then 0 else (choices-1).log2 + 1

/-- Packed bit lengths give random access to the sixteen rows in one block. -/
def finiteRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let width := block.1%16
  let sizes := block.1/16
  let count := fun i => (sizes/2^(width*i))%2^width
  let offset := (List.range target).foldl (fun pos i => pos + count i) 0
  (block.2/2^offset)%2^(count target)

structure DecodedGraph where
  order : ℕ
  edgeMask : ℕ
  pivot : ℕ
  seen : List ℕ
  neighborhoods : Array (List ℕ)
  residual : ℕ
  matrix : ℕ

def explicitChanges : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count+1, fields => (1 <<< (fields &&& 255)) ||| explicitChanges count (fields >>> 8)

def subsetRowFields (bound basis bits : ℕ) : DecodedGraph :=
  let gap := leadingZeroBits 22 bits
  let n := bound-gap
  let (changes,tail) := variableField (bits/2^(gap+1))
  let width := n*(n-1)/2
  let modulus := 1 <<< (8*changes)
  let delta := explicitChanges changes tail
  let mask := Nat.xor (basis%2^width) delta
  let matrix := W402.BitTriangle.adjacency mask n
  let old := W402.BitTriangle.neighborhoods n matrix
  let eligible := (List.range n).filter fun v =>
    (old[v]?.getD []).length < (if v < 2 then 2 else 3)
  let radix := 2^(widthFor eligible.length)
  let pivot := eligible[(tail/modulus)%radix]?.getD 0
  let rest := (tail/modulus)/radix
  let known := old[pivot]?.getD []
  let slots := if pivot < 2 then 0 else 2-known.length
  let extras := (List.range slots).map fun i => (rest/2^(5*i))%32
  let seen := (List.range n).filter fun v => known.contains v || extras.contains v
  ⟨n,mask,pivot,seen,old,rest/2^(5*slots),matrix⟩

/-- Search from the proposed neighbor toward the fixed pivot. In an undirected
graph the reversed result goes from the pivot to the neighbor, as the cycle
checker requires. All extensions of the current row use the same layers. -/
def reversedClosingPath (layers : W402.BitParallelReach.Cache)
    (pivot neighbor steps : ℕ) : Option (List ℕ) :=
  W402.BitParallelReach.search layers pivot neighbor steps

def sharedRanklessResidual (idx pivot neighbor : ℕ) (old : Array (List ℕ))
    (layers : W402.BitParallelReach.Cache) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then
    ((.ring pivot neighbor ((reversedClosingPath layers pivot neighbor 6).getD []),.ordinary .none),bits/2)
  else if bits%8 = 3 then
    ((.ring pivot neighbor ((reversedClosingPath layers pivot neighbor 14).getD []),.ordinary .none),bits/8)
  else neighborResidual idx pivot neighbor (fun u => old[u]?.getD []) bits

def actionsWithResidual (old : Array (List ℕ)) (pivot : ℕ) (seen : List ℕ)
    (residual : ℕ → ℕ → (Outcome × LocalWitness) × ℕ) : ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::actionsWithResidual old pivot seen residual count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some action => action::actionsWithResidual old pivot seen residual count (j+1) bits
      | none =>
        let (action,rest) := residual j bits
        action::actionsWithResidual old pivot seen residual count (j+1) rest

def sharedRanklessActions (idx pivot : ℕ) (old : Array (List ℕ))
    (matrix : ℕ) (seen : List ℕ) (count bits : ℕ) : List (Outcome × LocalWitness) :=
  let layers := W402.BitTriangle.cache matrix pivot (if old.size < 16 then 6 else 14)
  actionsWithResidual old pivot seen (fun j => sharedRanklessResidual idx pivot j old layers) count 0 bits

theorem mem_unpacked_edges (mask n a b : ℕ) :
    (a,b) ∈ unpackEdges mask n ↔ a < n ∧ b < a ∧ mask.testBit (triangularIndex a b) = true := by
  unfold unpackEdges
  constructor
  · intro h
    obtain ⟨x,hx,inner⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,equal⟩ := List.mem_map.mp inner
    cases equal
    obtain ⟨range,bit⟩ := List.mem_filter.mp hy
    exact ⟨List.mem_range.mp hx,List.mem_range.mp range,bit⟩
  · rintro ⟨upper,lower,bit⟩
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr upper,
      List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr lower,bit⟩,rfl⟩⟩

theorem edgeBit_unpacked (n mask u v : ℕ) :
    edgeBit (unpackEdges mask n) u v = maskAdj n mask u v := by
  apply sameBool
  by_cases uv : u < v
  · have vu : ¬ v < u := by omega
    simp [edgeBit,maskAdj,mem_unpacked_edges,uv,vu]
  · by_cases vu : v < u
    · simp [edgeBit,maskAdj,mem_unpacked_edges,uv,vu]
    · simp [edgeBit,maskAdj,mem_unpacked_edges,uv,vu]

def augmentedMask (n mask p q u v : ℕ) : Bool :=
  decide ((u,v) = (p,q) ∨ (v,u) = (p,q)) || maskAdj n mask u v

theorem augmentedMask_edges (n mask p q : ℕ) :
    augmentedMask n mask p q = edgeBit ((p,q)::unpackEdges mask n) := by
  funext u v
  apply sameBool
  rw [augmentedMask,← edgeBit_unpacked]
  simp [edgeBit,or_assoc,or_left_comm,or_comm]

def closedWith (k : ℕ) (adj : ℕ → ℕ → Bool) (i j : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = 4 ∨ p.length = 8 ∨ p.length = 16) && decide p.Nodup &&
  p.all (fun t => decide (t < k)) && decide (p.IsChain (fun u v => adj u v = true)) &&
  decide (p.head? = some i) && decide (p.getLast? = some j) && adj j i

def copyWith (k : ℕ) (adj : ℕ → ℕ → Bool) (child : SearchRow) (names : List ℕ) : Bool :=
  decide (names.length = child.order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun i => decide (i < k)) && child.edges.all fun e =>
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      adj (name names 0 e.1) (name names 0 e.2)

def actionWith (db : ℕ → SearchRow) (idx k : ℕ) (adj : ℕ → ℕ → Bool) : Outcome → Bool
  | .ring i j p => closedWith k adj i j p
  | .copy c names => decide (c < idx) && copyWith k adj (db c) names
  | .previous c =>
    decide (c < idx ∧ (db c).order = k) && (db c).edges.all fun e =>
      decide (e.1 < k ∧ e.2 < k) && adj e.1 e.2

def crowdWith (adj : ℕ → ℕ → Bool) (k m u v w : ℕ) : Bool :=
  decide (m < 2 ∧ u < k ∧ v < k ∧ w < k ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) &&
    adj m u && adj m v && adj m w

def followsWith (adj : ℕ → ℕ → Bool) (last : ℕ) : ℕ → List ℕ → Bool
  | u, [] => u == last
  | u, v :: tail => adj u v && followsWith adj last v tail

def shortcutWith (adj : ℕ → ℕ → Bool) (d : ℕ) (tail : List ℕ) : Bool :=
  decide (tail.length < d) && followsWith adj 1 0 tail

def metricWith (d k : ℕ) (adj : ℕ → ℕ → Bool) : MetricWitness → Bool
  | .none => false
  | .route tail => shortcutWith adj d tail
  | .crowd m u v w => crowdWith adj k m u v w

def fullWith (adj : ℕ → ℕ → Bool) (k m center u v w z : ℕ) : Bool :=
  decide (m < 2 ∧ center < k ∧ u < v ∧ v < w ∧ w < z ∧ z < k) &&
    adj m center && adj center u && adj center v &&
    adj center w && adj center z

def localWith (d k : ℕ) (adj : ℕ → ℕ → Bool) : LocalWitness → Bool
  | .ordinary w => metricWith d k adj w
  | .full m c u v w z => fullWith adj k m c u v w z

theorem actionWith_edges (db : ℕ → SearchRow) (idx k : ℕ) (E : EdgeList) (action : Outcome) :
    actionWith db idx k (edgeBit E) action = actionValid db idx k E action := by
  cases action <;> rfl

theorem followsWith_edges (E : EdgeList) (last start : ℕ) (tail : List ℕ) :
    followsWith (edgeBit E) last start tail = followsTo E last start tail := by
  induction tail generalizing start with
  | nil => rfl
  | cons v vs ih => simp only [followsWith,followsTo,ih]

theorem metricWith_edges (d k : ℕ) (E : EdgeList) (w : MetricWitness) :
    metricWith d k (edgeBit E) w = metricOK d k E w := by
  cases w with
  | none => rfl
  | crowd => rfl
  | route tail => simp only [metricWith,metricOK,shortcutWith,shortcutOK,followsWith_edges]

theorem localWith_edges (d k : ℕ) (E : EdgeList) (w : LocalWitness) :
    localWith d k (edgeBit E) w = localOK d k E w := by
  cases w with
  | ordinary w => exact metricWith_edges d k E w
  | full => rfl

private theorem triangularBase_succ (a : ℕ) :
    triangularIndex (a+1) 0 = triangularIndex a 0 + a := by
  simp only [triangularIndex,Nat.add_zero,← Nat.choose_two_right]
  change (a+1).choose (1+1) = a.choose 2 + a
  rw [Nat.choose_succ_succ]
  simp [Nat.add_comm]

private theorem triangularBase_mono {a b : ℕ} (h : a ≤ b) :
    triangularIndex a 0 ≤ triangularIndex b 0 := by
  have product := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
  simp only [triangularIndex,Nat.add_zero]
  omega

private theorem edge_index_lt {a b c : ℕ} (d : ℕ) (lower : b < a) (upper : a < c) :
    triangularIndex a b < triangularIndex c d := by
  have bound := triangularBase_mono (show a+1 ≤ c by omega)
  rw [triangularBase_succ] at bound
  simp only [triangularIndex,Nat.add_zero] at bound ⊢
  omega

theorem edge_index_injective {a b c d : ℕ} (left : b < a) (right : d < c)
    (eq : triangularIndex a b = triangularIndex c d) : a = c ∧ b = d := by
  have first : a = c := by
    rcases lt_trichotomy a c with ac | same | ca
    · exact ((Nat.ne_of_lt (edge_index_lt d left ac)) eq).elim
    · exact same
    · exact ((Nat.ne_of_lt (edge_index_lt b right ca)) eq.symm).elim
  exact ⟨first,by simpa [triangularIndex,first] using eq⟩

def extendedEdgeMask (n mask p q : ℕ) : ℕ :=
  (mask % 2^(triangularIndex n 0)) ||| 2^(triangularIndex (max p q) (min p q))

theorem edge_subset_in_extension {n source child k p q a b : ℕ} (different : p ≠ q)
    (subset : child &&& extendedEdgeMask n source p q = child)
    (edge : (a,b) ∈ unpackEdges child k) :
    edgeBit ((p,q)::unpackEdges source n) a b = true := by
  obtain ⟨_,lower,selected⟩ := (mem_unpacked_edges _ _ _ _).mp edge
  have present : (extendedEdgeMask n source p q).testBit (triangularIndex a b) = true := by
    have point := congrArg (fun w : ℕ => w.testBit (triangularIndex a b)) subset
    simpa only [Nat.testBit_and,selected,Bool.true_and] using point
  have choice : (triangularIndex a b < triangularIndex n 0 ∧
      source.testBit (triangularIndex a b) = true) ∨
      triangularIndex (max p q) (min p q) = triangularIndex a b := by
    simpa [extendedEdgeMask,Nat.testBit_two_pow] using present
  rcases choice with ⟨range,bit⟩ | added
  · have original : a < n := by
      by_contra h
      have cmp := triangularBase_mono (show n ≤ a by omega)
      have step : triangularIndex a 0 ≤ triangularIndex a b := by simp [triangularIndex]
      omega
    have mem := (mem_unpacked_edges source n a b).mpr ⟨original,lower,bit⟩
    simp [edgeBit,mem]
  · by_cases pq : p < q
    · have same := edge_index_injective pq lower (by
        simpa only [max_eq_right pq.le,min_eq_left pq.le] using added)
      rcases same with ⟨rfl,rfl⟩
      simp [edgeBit]
    · have qp : q < p := by omega
      have same := edge_index_injective qp lower (by
        simpa only [max_eq_left qp.le,min_eq_right qp.le] using added)
      rcases same with ⟨rfl,rfl⟩
      simp [edgeBit]

theorem previous_valid_of_masks {db : ℕ → SearchRow} {idx k n source child p q c : ℕ}
    (earlier : c < idx) (order : (db c).order = k) (edges : (db c).edges = unpackEdges child k)
    (different : p ≠ q) (subset : child &&& extendedEdgeMask n source p q = child) :
    actionValid db idx k ((p,q)::unpackEdges source n) (.previous c) = true := by
  simp only [actionValid,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨earlier,order⟩,?_⟩
  rintro ⟨a,b⟩ edge
  rw [edges] at edge
  obtain ⟨upper,lower,_⟩ := (mem_unpacked_edges _ _ _ _).mp edge
  exact ⟨⟨upper,by omega⟩,edge_subset_in_extension different subset edge⟩

/-- Visit exactly the remaining set bits, from largest to smallest. At zero
fuel the check succeeds only when the mask is already empty. -/
def allSelected (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, mask => decide (mask = 0)
  | fuel+1, mask =>
    if mask = 0 then true
    else test mask.log2 && allSelected test fuel (mask % 2^mask.log2)

theorem allSelected_sound (test : ℕ → Bool) (fuel mask i : ℕ)
    (checked : allSelected test fuel mask = true) (bit : mask.testBit i = true) : test i = true := by
  induction fuel generalizing mask with
  | zero =>
    have empty : mask = 0 := by simpa only [allSelected,decide_eq_true_eq] using checked
    simp [empty] at bit
  | succ fuel ih =>
    by_cases empty : mask = 0
    · simp [empty] at bit
    have valid : test mask.log2 = true ∧ allSelected test fuel (mask % 2^mask.log2) = true := by
      simpa only [allSelected,if_neg empty,Bool.and_eq_true] using checked
    by_cases highest : i = mask.log2
    · simpa only [highest] using valid.1
    have below : i < mask.log2 := by
      have le := (Nat.le_log2 empty).mpr (Nat.ge_two_pow_of_testBit bit)
      omega
    exact ih _ valid.2 (by simp [Nat.testBit_mod_two_pow,below,bit])

def edgeCoordinateWord : ℕ := 0xa4e92a4690a3e8ea368ca2e8aa2688a1e86a1684a0e82a06809ca719c26f9ba6d9b26b9aa699a26799a659926398a61982519424f93a4d9324b92a499224791a459124390a41902308be2e8b62c8ae2a8a62889e268962488e228862083e0e8360c82e0a8260881e068160480e02806007b9ed7b1eb7a9e97a1e7799e5791e3789e1781cd731cb729c9721c7719c5711c3709c1701ac6adaa6a5a869da6695a468da2685a062d8a6258861d866158460d82605805a9695a16759965591635896158149521475194551143509415012849d264952448d224852041d064150440d0240500398e5390e3388e1380c5310c3308c1300a428ca2284a020c8220480188611804110020

def edgeAt (i : ℕ) : ℕ × ℕ :=
  let entry := (edgeCoordinateWord >>> (10*i)) &&& 1023
  (entry >>> 5,entry &&& 31)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coordinates_at_index : ∀ a : Fin 21, ∀ b : Fin a.val,
    edgeAt (triangularIndex a b) = (a.val,b.val) := by
  decide +kernel

def sparseCopy (k : ℕ) (adj : ℕ → ℕ → Bool) (order mask : ℕ) (names : List ℕ) : Bool :=
  decide (order ≤ 21 ∧ names.length = order ∧ names.take 2 = [0,1] ∧ names.Nodup) &&
  names.all (fun v => decide (v < k)) &&
  allSelected (fun i =>
    let e := edgeAt i
    decide (e.1 < names.length ∧ e.2 < names.length) &&
      adj (name names 0 e.1) (name names 0 e.2)) 210 mask

theorem sparseCopy_sound (k mask : ℕ) (adj : ℕ → ℕ → Bool) (child : SearchRow) (names : List ℕ)
    (encoded : child.edges = unpackEdges mask child.order)
    (checked : sparseCopy k adj child.order mask names = true) :
    copyWith k adj child names = true := by
  simp only [sparseCopy,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨size,length,marks,distinct⟩,inside⟩,selected⟩ := checked
  simp only [copyWith,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨length,marks,distinct⟩,?_⟩,?_⟩
  · simpa only [List.all_eq_true,decide_eq_true_eq] using inside
  · rintro ⟨a,b⟩ member
    rw [encoded] at member
    obtain ⟨bound,ordered,bit⟩ := (mem_unpacked_edges _ _ _ _).mp member
    have coordinate : edgeAt (triangularIndex a b) = (a,b) :=
      coordinates_at_index ⟨a,by omega⟩ ⟨b,ordered⟩
    have atEdge := allSelected_sound _ _ _ _ selected bit
    simpa only [coordinate,Bool.and_eq_true,decide_eq_true_eq] using atEdge

/-- Identity copies use one subset operation. Other witnesses use the existing
checks with direct access to the extended graph's adjacency relation. -/
def maskedAction (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (idx current k parent pivot neighbor : ℕ) : Outcome → Bool
  | .previous c =>
    decide (c < idx ∧ (db c).order = k ∧ pivot ≠ neighbor) &&
      decide ((masks c &&& extendedEdgeMask current parent pivot neighbor) = masks c)
  | .copy c labels =>
    decide (c < idx) && sparseCopy k (augmentedMask current parent pivot neighbor) (db c).order (masks c) labels
  | action => actionWith db idx k (augmentedMask current parent pivot neighbor) action

theorem maskedAction_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (idx current k parent pivot neighbor : ℕ) (action : Outcome)
    (checked : maskedAction db masks idx current k parent pivot neighbor action = true) :
    actionValid db idx k ((pivot,neighbor)::unpackEdges parent current) action = true := by
  cases action with
  | previous c =>
    simp only [maskedAction,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨earlier,order,different⟩,subset⟩ := checked
    refine previous_valid_of_masks earlier order ?_ different subset
    simpa only [order] using encoded c
  | ring u v path =>
    simpa only [maskedAction,augmentedMask_edges,actionWith_edges] using checked
  | copy c labels =>
    simp only [maskedAction,Bool.and_eq_true,decide_eq_true_eq] at checked
    simp only [actionValid,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨checked.1,?_⟩
    have copied := sparseCopy_sound k (masks c) _ (db c) labels (encoded c) checked.2
    simpa only [augmentedMask_edges,copyWith,checkedCopy] using copied

/-- The row shape and the full range of old- and fresh-neighbor extensions do
not depend on how the positive tests for one extension are evaluated. -/
def rowSatisfied (row : SearchRow) (bound : ℕ) (branch : ℕ → ℕ → Bool) : Bool :=
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
  (List.range row.order).all (fun j => decide (j = row.pivot ∨ j ∈ row.seen) || branch j row.order) &&
  (decide (bound ≤ row.order) || branch row.order (row.order+1))

theorem rowSatisfied_mono (row : SearchRow) (bound : ℕ) {first second : ℕ → ℕ → Bool}
    (step : ∀ j k, first j k = true → second j k = true) :
    rowSatisfied row bound first = true → rowSatisfied row bound second = true := by
  simp only [rowSatisfied,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true]
  rintro ⟨⟨shape,old⟩,fresh⟩
  refine ⟨⟨shape,?_⟩,fresh.imp id (step _ _)⟩
  intro j member
  exact (old j member).imp id (step _ _)

def maskedRow (db : ℕ → SearchRow) (masks : ℕ → ℕ) (witness : ℕ → ℕ → LocalWitness)
    (distance bound idx : ℕ) : Bool :=
  let row := db idx
  rowSatisfied row bound fun j k =>
    localWith distance k (augmentedMask row.order (masks idx) row.pivot j) (witness idx j) ||
      maskedAction db masks idx row.order k (masks idx) row.pivot j (row.action j)

theorem maskedRow_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ) (witness : ℕ → ℕ → LocalWitness)
    (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (distance bound idx : ℕ) (checked : maskedRow db masks witness distance bound idx = true) :
    guardedRowValid db (fun i j k E => localOK distance k E (witness i j)) bound idx = true := by
  change rowSatisfied (db idx) bound (fun j k =>
    localOK distance k (((db idx).pivot,j)::(db idx).edges) (witness idx j) ||
      actionValid db idx k (((db idx).pivot,j)::(db idx).edges) ((db idx).action j)) = true
  dsimp only [maskedRow] at checked
  refine rowSatisfied_mono _ _ ?_ checked
  intro j k
  rw [encoded idx]
  simp only [Bool.or_eq_true]
  rintro (localTest | actionTest)
  · exact Or.inl (by simpa only [augmentedMask_edges,localWith_edges] using localTest)
  · exact Or.inr (maskedAction_sound db masks encoded _ _ _ _ _ _ _ actionTest)

/-- Check entries in their list order without looking each entry up again. -/
def indexedAll {α : Type*} (test : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | first, value::tail => test first value && indexedAll test (first+1) tail

theorem indexedAll_get {α : Type*} (test : ℕ → α → Bool) (first : ℕ)
    (values : List α) (checked : indexedAll test first values = true)
    {j : ℕ} {value : α} (atIndex : values[j]? = some value) :
    test (first+j) value = true := by
  induction values generalizing first j with
  | nil => simp at atIndex
  | cons head tail ih =>
    simp only [indexedAll,Bool.and_eq_true] at checked
    cases j with
    | zero =>
      change some head = some value at atIndex
      have same : head = value := Option.some.inj atIndex
      simpa only [Nat.add_zero,same] using checked.1
    | succ j =>
      change tail[j]? = some value at atIndex
      have next := ih (first := first+1) (j := j) checked.2 atIndex
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using next

def pairedBranch (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance idx current parent pivot neighbor order : ℕ)
    (entry : Outcome × LocalWitness) : Bool :=
  localWith distance order (augmentedMask current parent pivot neighbor) entry.2 ||
    maskedAction db masks idx current order parent pivot neighbor entry.1

def pairedRow (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness)) : Bool :=
  let row := db idx
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
  decide (row.order+(if row.order < bound then 1 else 0) ≤ entries.length) &&
  indexedAll (fun j entry =>
    if j < row.order then
      decide (j = row.pivot ∨ j ∈ row.seen) ||
        pairedBranch db masks distance idx row.order (masks idx) row.pivot j row.order entry
    else if j = row.order then
      pairedBranch db masks distance idx row.order (masks idx) row.pivot j (row.order+1) entry
    else true) 0 entries

theorem pairedRow_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (witness : ℕ → ℕ → LocalWitness) (distance bound idx : ℕ)
    (entries : List (Outcome × LocalWitness))
    (outcomes : (db idx).outcomes = entries.map Prod.fst)
    (witnesses : ∀ j, witness idx j = ((entries.map Prod.snd)[j]?).getD (.ordinary .none))
    (checked : pairedRow db masks distance bound idx entries = true) :
    maskedRow db masks witness distance bound idx = true := by
  have components {j : ℕ} {entry : Outcome × LocalWitness}
      (atIndex : entries[j]? = some entry) :
      witness idx j = entry.2 ∧ (db idx).action j = entry.1 := by
    constructor
    · rw [witnesses j]
      simp only [List.getElem?_map,atIndex,Option.map_some,Option.getD_some]
    · simp only [SearchRow.action,outcomes,List.getElem?_map,atIndex,
        Option.map_some,Option.getD_some]
  simp only [pairedRow,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨shape,count⟩,verified⟩ := checked
  simp only [maskedRow,rowSatisfied,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨shape,?_⟩,?_⟩
  · intro j member
    have old : j < (db idx).order := List.mem_range.mp member
    have inside : j < entries.length := by omega
    have atIndex : entries[j]? = some entries[j] :=
      List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
    have branch := indexedAll_get _ _ _ verified atIndex
    have equalities := components atIndex
    simpa only [Nat.zero_add,if_pos old,pairedBranch,equalities.1,equalities.2] using branch
  · simp only [Bool.or_eq_true,decide_eq_true_eq]
    by_cases full : bound ≤ (db idx).order
    · exact Or.inl full
    · have smaller : (db idx).order < bound := by omega
      have inside : (db idx).order < entries.length := by
        rw [if_pos smaller] at count
        omega
      have atIndex : entries[(db idx).order]? = some entries[(db idx).order] :=
        List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
      have branch := indexedAll_get _ _ _ verified atIndex
      have equalities := components atIndex
      right
      simpa only [Nat.zero_add,if_neg (Nat.lt_irrefl _),if_pos rfl,if_pos True.intro,pairedBranch,
        equalities.1,equalities.2,Bool.or_eq_true] using branch

end Erdos64BoundedCycles

namespace W402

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

end W402

namespace W402.Distance10

open SimpleGraph

private def route0 : List ℕ := [11,5,6,7,8,9,10,1]

private def route1 : List ℕ := [2,3,4,5,15,12,1]

private def route2 : List ℕ := [2,3,4,5,6,15,12,1]

private def route3 : List ℕ := [2,3,4,5,6,7,15,12,1]

private def route4 : List ℕ := [11,14,7,8,9,10,1]

private def route5 : List ℕ := [11,4,5,6,7,8,9,10,1]

private def route6 : List ℕ := [11,6,7,8,9,10,1]

private def route7 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

private def route8 : List ℕ := [2,3,4,5,18,9,10,1]

private def route9 : List ℕ := [2,3,4,5,9,10,1]

private def route10 : List ℕ := [11,15,12,1]

private def route11 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,18,14,15,13,17]

private def route12 : List ℕ := [2,3,4,5,6,14,15,12,1]

private def route13 : List ℕ := [2,3,5,6,7,8,9,10,1]

private def route14 : List ℕ := [2,3,4,5,7,8,9,10,1]

private def route15 : List ℕ := [2,3,4,5,6,9,10,1]

private def route16 : List ℕ := [2,3,4,15,12,1]

private def route17 : List ℕ := [2,3,4,5,18,15,12,1]

private def route18 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

private def route19 : List ℕ := [11,7,8,9,10,1]

private def route20 : List ℕ := [2,5,6,7,8,9,10,1]

private def route21 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,20,14,15,16,17,18,19]

private def route22 : List ℕ := [2,3,4,13,15,12,1]

private def route23 : List ℕ := [2,3,4,5,12,1]

private def route24 : List ℕ := [2,3,4,5,10,1]

private def route25 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

private def route26 : List ℕ := [2,3,4,5,18,10,1]

private def route27 : List ℕ := [2,3,15,12,1]

private def route28 : List ℕ := [2,3,4,5,6,7,9,10,1]

private def route29 : List ℕ := [2,3,4,5,8,9,10,1]

private def route30 : List ℕ := [11,13,5,6,7,8,9,10,1]

private def route31 : List ℕ := [2,3,4,5,6,7,8,9,1]

private def route32 : List ℕ := [2,3,4,5,6,12,1]

private def route33 : List ℕ := [2,3,4,5,6,10,1]

private def route34 : List ℕ := [5,6,7,8,9,10,1]

private def route35 : List ℕ := [2,3,4,5,6,7,14,12,1]

private def route36 : List ℕ := [2,3,4,5,6,7,14,10,1]

private def route37 : List ℕ := [11,9,10,1]

private def route38 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,16,14,15]

private def route39 : List ℕ := [15,12,10,9]

private def route40 : List ℕ := [11,8,9,10,1]

private def route41 : List ℕ := [2,3,14,7,8,9,10,1]

private def route42 : List ℕ := [2,3,16,14,7,8,9,10,1]

private def route43 : List ℕ := [15,12,1,10,9,8,7,14]

private def route44 : List ℕ := [2,3,4,14,7,8,9,10,1]

private def route45 : List ℕ := [2,3,4,5,6,14,9,10,1]

private def route46 : List ℕ := [2,16,5,6,7,8,9,10,1]

private def route47 : List ℕ := [11,20,15,12,1]

private def route48 : List ℕ := [2,3,4,5,6,7,12,1]

private def route49 : List ℕ := [2,3,4,5,6,7,10,1]

private def pathEdges0 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0)]

private def pathEdges1 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1)]

private def pathEdges2 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4)]

private def pathEdges3 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4)]

private def pathEdges4 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11)]

private def pathEdges5 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(17,13),(18,9),(19,17)]

private def pathEdges6 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(14,7),(15,12)]

private def pathEdges7 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(12,10),(13,4)]

private def pathEdges8 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(13,5),(14,7),(15,12),(16,11),(17,2)]

private def row0 : SearchRow × List (List ℕ) :=
  (⟨21,pathEdges5,19,[17,20],[.ring 19 0 [19,17,11,0],.previous 0,.ring 19 2 [19,17,11,2],.ring 19 3 [19,17,13,3],.ring 19 4 [19,17,11,0,2,3,13,4],.ring 19 5 [19,17,11,0,2,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 11 [19,17,13,4,3,2,0,11],.previous 0,.ring 19 13 [19,17,11,0,2,3,4,13],.previous 0,.previous 0,.ring 19 16 [19,17,11,2,3,4,5,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,17,19,1],[],[],[],[],[11,17,19,6,7,8,9,10,1],[11,17,19,7,8,9,10,1],[11,17,19,8,9,10,1],[11,17,19,9,10,1],[11,17,19,10,1],[],[11,17,19,12,1],[],[11,17,19,14,7,8,9,10,1],[11,17,19,15,12,1],[],[],[11,17,19,18,9,10,1],[],[]])

private def row1 : SearchRow × List (List ℕ) :=
  (⟨20,pathEdges5,19,[4,17],[.ring 19 0 [19,17,11,0],.previous 0,.ring 19 2 [19,17,11,2],.ring 19 3 [19,17,13,3],.previous 0,.ring 19 5 [19,17,11,0,2,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 11 [19,17,13,4,3,2,0,11],.previous 0,.ring 19 13 [19,17,11,0,2,3,4,13],.previous 0,.previous 0,.ring 19 16 [19,17,11,2,3,4,5,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,17,19,1],[],[],[],[],[11,17,19,6,7,8,9,10,1],[11,17,19,7,8,9,10,1],[11,17,19,8,9,10,1],[11,17,19,9,10,1],[11,17,19,10,1],[],[11,17,19,12,1],[],[11,17,19,14,7,8,9,10,1],[11,17,19,15,12,1],[],[],[11,17,19,18,9,10,1],[],[]])

private def row2 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges4 ++ [(17,13),(18,9)]),17,[11,13],[.ring 17 0 [17,11,2,0],.previous 0,.ring 17 2 [17,11,0,2],.ring 17 3 [17,11,2,3],.ring 17 4 [17,13,3,4],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 16 [17,11,0,2,3,4,5,16],.previous 0,.previous 0,.previous 1]⟩,
   [[],[11,17,1],[],[],[],[11,17,5,6,7,8,9,10,1],[11,17,6,7,8,9,10,1],[11,17,7,8,9,10,1],[11,17,8,9,10,1],[11,17,9,10,1],[11,17,10,1],[],[11,17,12,1],[],[11,17,14,7,8,9,10,1],[11,17,15,12,1],[],[],[11,17,18,9,10,1],[]])

private def row3 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,0),(12,1),(12,10),(13,3),(14,7),(15,8),(15,12),(16,5),(17,11),(18,9),(19,13),(20,17)],15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 route39,.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,8,7,14],.previous 0,.previous 0,.previous 0,.ring 15 18 [15,8,9,18],.previous 0,.previous 0]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],[2,3,13,15,12,1],[],[],[2,3,4,5,16,15,12,1],[11,17,15,12,1],[],[2,3,13,19,15,12,1],[11,17,20,15,12,1]])

private def row4 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(12,1),(12,10),(13,3),(14,7),(15,12),(16,5),(17,11),(18,9),(19,13),(20,17)]),15,[12,18],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 3,.ring 15 9 route39,.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 route43,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[15,12,1],[],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],[2,3,13,15,12,1],[],[],[2,3,4,5,16,15,12,1],[11,17,15,12,1],[],[2,3,13,19,15,12,1],[11,17,20,15,12,1]])

private def row5 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges1 ++ [(12,10),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(18,9),(19,13)]),17,[4,11],[.ring 17 0 [17,11,2,0],.previous 0,.ring 17 2 [17,11,0,2],.ring 17 3 [17,11,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 2 route25,.previous 0,.previous 0,.ring 17 16 [17,11,0,2,3,4,5,16],.previous 0,.previous 0,.ring 17 19 [17,11,0,2,3,4,13,19],.previous 4]⟩,
   [[],[11,17,1],[],[],[],[11,17,5,6,7,8,9,10,1],[11,17,6,7,8,9,10,1],[11,17,7,8,9,10,1],[11,17,8,9,10,1],[11,17,9,10,1],[11,17,10,1],[],[11,17,12,1],[],[11,17,14,7,8,9,10,1],[11,17,15,12,1],[],[],[11,17,18,9,10,1],[],[]])

private def row6 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges1 ++ [(12,10),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11),(18,9)]),13,[3,4],[.previous 0,.previous 0,.ring 13 2 [13,4,3,2],.previous 0,.previous 0,.ring 13 5 [13,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 11 [13,3,2,11],.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 16 [13,4,5,16],.previous 2,.previous 0,.previous 5]⟩,
   [[13,4,5,6,7,8,9,10,1],[2,3,13,1],[],[],[],[],[2,3,13,6,7,8,9,10,1],[2,3,13,7,8,9,10,1],[2,3,13,8,9,10,1],[2,3,13,9,10,1],[2,3,13,10,1],[],[2,3,13,12,1],[],[2,3,13,14,7,8,9,10,1],[2,3,13,15,12,1],[],[],[2,3,13,18,9,10,1],[]])

private def row7 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges1 ++ [(12,10),(13,3),(13,4),(14,7),(15,12),(16,5),(17,11)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 6]⟩,
   [[9,10,1],route31,[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],route9,route15,route28,[],[],[],route37,[],[2,3,13,9,10,1],[],[],[2,3,4,5,16,9,10,1],[11,17,9,10,1],[]])

private def row8 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges4 ++ [(17,13),(19,12)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,19,16,17,15],.previous 0,.previous 0,.copy 2 route25,.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19],.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,20]]⟩,
   [[9,10,1],route31,[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],route9,route15,route28,[],[],[],route37,[],[2,3,13,9,10,1],[],[],[2,3,4,5,16,9,10,1],[11,17,9,10,1],[],[],[]])

private def row9 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges4 ++ [(18,10),(19,12),(20,13)]),17,[4,11],[.ring 17 0 [17,11,2,0],.previous 0,.ring 17 2 [17,11,0,2],.ring 17 3 [17,11,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 8 route18,.previous 0,.previous 0,.ring 17 16 [17,11,0,2,3,4,5,16],.previous 0,.previous 0,.previous 0,.ring 17 20 [17,11,0,2,3,4,13,20]]⟩,
   [[],[11,17,1],[],[],[],[11,17,5,6,7,8,9,10,1],[11,17,6,7,8,9,10,1],[11,17,7,8,9,10,1],[11,17,8,9,10,1],[11,17,9,10,1],[11,17,10,1],[],[11,17,12,1],[],[11,17,14,7,8,9,10,1],[11,17,15,12,1],[],[],[11,17,18,10,1],[11,17,19,12,1],[]])

private def row10 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges4 ++ [(18,10),(19,12)]),13,[3,4],[.previous 0,.previous 0,.ring 13 2 [13,4,3,2],.previous 0,.previous 0,.ring 13 5 [13,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 11 [13,3,2,11],.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 16 [13,4,5,16],.previous 8,.previous 0,.previous 0,.previous 9]⟩,
   [[13,4,5,6,7,8,9,10,1],[2,3,13,1],[],[],[],[],[2,3,13,6,7,8,9,10,1],[2,3,13,7,8,9,10,1],[2,3,13,8,9,10,1],[2,3,13,9,10,1],[2,3,13,10,1],[],[2,3,13,12,1],[],[2,3,13,14,7,8,9,10,1],[2,3,13,15,12,1],[],[],[2,3,13,18,10,1],[2,3,13,19,12,1],[]])

private def row11 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges4 ++ [(18,10)]),12,[1,15],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.copy 7 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 18 [12,1,10,18],.previous 10]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],route23,route32,route48,[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,13,12,1],route35,[],[2,3,4,5,16,12,1],[11,17,12,1],[],[]])

private def row12 : SearchRow × List (List ℕ) :=
  (⟨18,pathEdges4,10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 7,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 11]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],route24,route33,route49,[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,13,10,1],route36,[],[2,3,4,5,16,10,1],[11,17,10,1],[]])

private def row13 : SearchRow × List (List ℕ) :=
  (⟨17,(pathEdges1 ++ [(13,3),(13,4),(14,7),(15,12),(16,5)]),11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 13 [11,2,3,13],.previous 0,.previous 0,.previous 0,.previous 12]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[11,16,5,6,7,8,9,10,1],[]])

private def row14 : SearchRow × List (List ℕ) :=
  (⟨16,(pathEdges1 ++ [(13,3),(13,4),(14,7),(15,12)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 13 [5,4,3,13],.ring 5 14 [5,6,7,14],.previous 0,.previous 13]⟩,
   [route34,[2,3,4,5,1],route20,route13,[],[],[],route14,route29,route9,route24,route0,route23,[],[],route1,[]])

private def row15 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(12,1),(12,10),(13,11),(14,6),(14,7),(15,8),(15,12),(16,2),(17,16),(18,9),(19,15),(20,5)]),14,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 0,.previous 0,.ring 14 8 [14,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 18 [14,7,8,15,12,10,9,18],.ring 14 19 [14,7,8,9,10,12,15,19],.ring 14 20 [14,6,5,20]]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,14,1],[2,14,7,8,9,10,1],route41,route44,[],[],[],[],route45,[2,3,4,5,6,14,10,1],route4,[2,3,4,5,6,14,12,1],[11,13,14,7,8,9,10,1],[],route12,[2,16,14,7,8,9,10,1],[2,16,17,14,7,8,9,10,1],[],[],[]])

private def row16 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges3 ++ [(13,11),(14,6),(14,7),(15,8),(15,12),(16,2),(17,16),(18,9),(19,15)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.ring 5 17 [5,4,13,11,0,2,16,17],.previous 0,.previous 0,.previous 15]⟩,
   [route34,[2,3,4,5,1],route20,route13,[],[],[],route14,route29,route9,route24,route0,route23,route30,[],route1,route46,[],route8,[2,3,4,5,19,15,12,1],[]])

private def row17 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges7 ++ [(14,6),(14,7),(15,8),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15),(20,11)]),20,[11,17],[.ring 20 0 [20,11,2,0],.previous 0,.ring 20 2 [20,11,0,2],.ring 20 3 [20,11,2,3],.copy 16 route21,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 13 [20,11,0,2,16,3,4,13],.previous 0,.previous 0,.ring 20 16 [20,11,2,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,20,1],[],[],[],[11,20,5,6,7,8,9,10,1],[11,20,6,7,8,9,10,1],[11,20,7,8,9,10,1],[11,20,8,9,10,1],[11,20,9,10,1],[11,20,10,1],[],[11,20,12,1],[],[11,20,14,7,8,9,10,1],route47,[],[],[11,20,18,9,10,1],[11,20,19,15,12,1],[]])

private def row18 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges7 ++ [(14,6),(14,7),(15,8),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15)]),11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 16,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 17]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[],[],[11,18,9,10,1],[11,19,15,12,1],[]])

private def row19 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges7 ++ [(14,6),(14,7),(15,8),(15,12),(16,2),(16,3),(17,16),(18,9)]),15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 route39,.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 18 [15,8,9,18],.previous 18]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,route12,[],[2,16,15,12,1],[2,16,17,15,12,1],[],[]])

private def row20 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(7,6),(8,7),(9,8),(10,1),(10,9),(11,0),(11,2),(12,1),(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15),(20,5)],17,[13,16],[.ring 17 0 [17,16,2,0],.previous 0,.ring 17 2 [17,16,3,2],.ring 17 3 [17,16,2,0,11,13,4,3],.ring 17 4 [17,16,3,2,0,11,13,4],.ring 17 5 [17,16,2,0,11,13,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 11 [17,16,2,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 20 [17,16,2,11,13,4,5,20]]⟩,
   [[],[2,16,17,1],[],[],[],[],[2,16,17,6,7,8,9,10,1],[2,16,17,7,8,9,10,1],[2,16,17,8,9,10,1],[2,16,17,9,10,1],[2,16,17,10,1],[],[2,16,17,12,1],[],[2,16,17,14,7,8,9,10,1],[2,16,17,15,12,1],[],[],[2,16,17,18,9,10,1],[2,16,17,19,15,12,1],[]])

private def row21 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges1 ++ [(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,15)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.ring 5 17 [5,4,13,11,0,2,16,17],.previous 0,.previous 0,.previous 20]⟩,
   [route34,[2,3,4,5,1],route20,route13,[],[],[],route14,route29,route9,route24,route0,route23,route30,[],route1,route46,[],route8,[2,3,4,5,19,15,12,1],[]])

private def row22 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges6 ++ [(16,2),(16,3),(17,16),(18,9),(19,15),(20,11)]),20,[11,17],[.ring 20 0 [20,11,2,0],.previous 0,.ring 20 2 [20,11,0,2],.ring 20 3 [20,11,2,3],.copy 21 route21,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 13 [20,11,0,2,16,3,4,13],.previous 0,.previous 0,.ring 20 16 [20,11,2,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,20,1],[],[],[],[11,20,5,6,7,8,9,10,1],[11,20,6,7,8,9,10,1],[11,20,7,8,9,10,1],[11,20,8,9,10,1],[11,20,9,10,1],[11,20,10,1],[],[11,20,12,1],[],[11,20,14,7,8,9,10,1],route47,[],[],[11,20,18,9,10,1],[11,20,19,15,12,1],[]])

private def row23 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges6 ++ [(16,2),(16,3),(17,16),(18,9),(19,15)]),11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 21,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 22]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[],[],[11,18,9,10,1],[11,19,15,12,1],[]])

private def row24 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges7 ++ [(14,6),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9)]),15,[12,18],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 19,.ring 15 9 route39,.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 23]⟩,
   [[15,12,1],[],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,route12,[],[2,16,15,12,1],[2,16,17,15,12,1],[],[]])

private def row25 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges7 ++ [(13,11),(14,7),(15,12),(16,2),(16,3),(17,13),(18,9),(20,17)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.ring 5 17 [5,4,3,2,0,11,13,17],.previous 0,.copy 4 [0,1,11,13,4,5,6,7,8,9,10,2,12,17,14,15,19,3,18,20,16],.ring 5 20 [5,4,3,2,11,13,17,20]]⟩,
   [route34,[2,3,4,5,1],route20,route13,[],[],[],route14,route29,route9,route24,route0,route23,route30,[],route1,route46,[],route8,[],[]])

private def row26 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges7 ++ [(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,6),(20,17)]),13,[4,11],[.previous 0,.previous 0,.ring 13 2 [13,4,3,2],.copy 14 route7,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 16 [13,4,3,16],.previous 25,.previous 0,.previous 0,.ring 13 20 [13,11,0,2,3,16,17,20]]⟩,
   [[13,4,5,6,7,8,9,10,1],[11,13,1],[],[],[],route30,[11,13,6,7,8,9,10,1],[11,13,7,8,9,10,1],[11,13,8,9,10,1],[11,13,9,10,1],[11,13,10,1],[],[11,13,12,1],[],[11,13,14,7,8,9,10,1],[11,13,15,12,1],[],[],[11,13,18,9,10,1],[11,13,19,6,7,8,9,10,1],[]])

private def row27 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges7 ++ [(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,6)]),17,[13,16],[.ring 17 0 [17,16,2,0],.previous 0,.ring 17 2 [17,16,3,2],.ring 17 3 [17,16,2,0,11,13,4,3],.ring 17 4 [17,16,3,2,0,11,13,4],.ring 17 5 [17,16,2,0,11,13,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 11 [17,16,2,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 19 [17,16,2,3,4,5,6,19],.previous 26]⟩,
   [[],[2,16,17,1],[],[],[],[],[2,16,17,6,7,8,9,10,1],[2,16,17,7,8,9,10,1],[2,16,17,8,9,10,1],[2,16,17,9,10,1],[2,16,17,10,1],[],[2,16,17,12,1],[],[2,16,17,14,7,8,9,10,1],[2,16,17,15,12,1],[],[],[2,16,17,18,9,10,1],[],[]])

private def row28 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges7 ++ [(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,6),(20,11)]),20,[11,17],[.ring 20 0 [20,11,2,0],.previous 0,.ring 20 2 [20,11,0,2],.ring 20 3 [20,11,2,3],.copy 27 route21,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 13 [20,11,0,2,16,3,4,13],.previous 0,.previous 0,.ring 20 16 [20,11,2,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,20,1],[],[],[],[11,20,5,6,7,8,9,10,1],[11,20,6,7,8,9,10,1],[11,20,7,8,9,10,1],[11,20,8,9,10,1],[11,20,9,10,1],[11,20,10,1],[],[11,20,12,1],[],[11,20,14,7,8,9,10,1],route47,[],[],[11,20,18,9,10,1],[11,20,19,6,7,8,9,10,1],[]])

private def row29 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges7 ++ [(14,7),(15,12),(16,2),(16,3),(17,16),(18,9),(19,6)]),11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 27,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 28]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[],[],[11,18,9,10,1],[11,19,6,7,8,9,10,1],[]])

private def row30 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges7 ++ [(14,7),(15,12),(16,2),(16,3),(17,16),(18,9)]),6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 13 [6,5,4,13],.previous 24,.previous 0,.previous 0,.previous 0,.previous 0,.previous 29]⟩,
   [[6,7,8,9,10,1],[2,3,4,5,6,1],[2,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,4,6,7,8,9,10,1],[],[],[],[2,3,4,5,6,8,9,10,1],route15,route33,route6,route32,[],[],route2,[2,16,6,7,8,9,10,1],[2,16,17,6,7,8,9,10,1],[2,3,4,5,6,18,9,10,1],[]])

private def row31 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,7),(15,8),(15,12),(16,3),(17,16),(18,8),(18,9),(19,16),(20,15)]),18,[8,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 7 [18,9,8,7],.previous 0,.previous 0,.ring 18 10 [18,8,9,10],.previous 0,.ring 18 12 [18,8,15,12],.previous 0,.ring 18 14 [18,8,7,14],.ring 18 15 [18,9,8,15],.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 20 [18,8,9,10,1,12,15,20]]⟩,
   [[18,9,10,1],[2,3,4,5,6,7,8,18,1],[2,18,9,10,1],[2,3,18,9,10,1],[2,3,4,18,9,10,1],route8,[2,3,4,5,6,18,9,10,1],[],[],[],[],[11,18,9,10,1],[],[2,3,4,13,18,9,10,1],[],[],[2,3,16,18,9,10,1],[2,3,16,17,18,9,10,1],[],[2,3,16,19,18,9,10,1],[]])

private def row32 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges3 ++ [(14,7),(15,8),(15,12),(16,3),(17,16),(18,9),(18,10),(19,16),(20,15)]),20,[15,18],[.previous 0,.ring 20 1 [20,15,8,9,18,10,12,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 7 [20,15,8,7],.copy 31 [0,1,2,3,4,5,6,7,8,15,12,11,10,13,14,9,16,17,20,19,18],.ring 20 9 [20,15,8,9],.ring 20 10 [20,15,12,10],.previous 0,.ring 20 12 [20,15,8,9,18,10,1,12],.previous 0,.ring 20 14 [20,15,12,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[20,15,12,1],[],[2,20,15,12,1],[2,3,20,15,12,1],[2,3,4,20,15,12,1],[2,3,4,5,20,15,12,1],[2,3,4,5,6,20,15,12,1],[],[],[],[],route47,[],[2,3,4,13,20,15,12,1],[],[],[2,3,16,20,15,12,1],[2,3,16,17,20,15,12,1],[],[2,3,16,19,20,15,12,1],[]])

private def row33 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges3 ++ [(14,7),(15,8),(15,12),(16,3),(17,16),(18,9),(19,16),(20,15)]),18,[9,20],[.previous 0,.ring 18 1 [18,9,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 7 [18,9,8,7],.previous 31,.previous 0,.previous 32,.previous 0,.ring 18 12 [18,9,10,12],.previous 0,.ring 18 14 [18,9,10,12,15,8,7,14],.ring 18 15 [18,9,8,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[18,9,10,1],[],[2,18,9,10,1],[2,3,18,9,10,1],[2,3,4,18,9,10,1],route8,[2,3,4,5,6,18,9,10,1],[],[],[],[],[11,18,9,10,1],[],[2,3,4,13,18,9,10,1],[],[],[2,3,16,18,9,10,1],[2,3,16,17,18,9,10,1],[],[2,3,16,19,18,9,10,1],[]])

private def row34 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges3 ++ [(14,7),(15,8),(15,12),(16,3),(17,16),(18,9),(19,16)]),15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 route39,.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,8,7,14],.previous 0,.previous 0,.previous 0,.ring 15 18 [15,8,9,18],.previous 0,.previous 33]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,[],[],[2,3,16,15,12,1],[2,3,16,17,15,12,1],[],[2,3,16,19,15,12,1],[]])

private def row35 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(8,7),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16),(18,8),(18,9),(18,15),(19,16),(20,15)],20,[7,15],[.previous 0,.ring 20 1 [20,15,12,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 8 [20,15,12,1,10,9,18,8],.ring 20 9 [20,15,18,9],.ring 20 10 [20,15,12,10],.previous 0,.ring 20 12 [20,15,18,8,9,10,1,12],.previous 0,.ring 20 14 [20,15,12,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.ring 20 18 [20,15,12,1,10,9,8,18],.previous 0,.previous 0]⟩,
   [[20,15,12,1],[],[2,20,15,12,1],[2,3,20,15,12,1],[2,3,4,20,15,12,1],[2,3,4,5,20,15,12,1],[2,3,4,5,6,20,15,12,1],[],[],[],[],route47,[],[2,3,4,13,20,15,12,1],[],[],[2,3,16,20,15,12,1],[2,3,16,17,20,15,12,1],[],[2,3,16,19,20,15,12,1],[]])

private def row36 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(9,8),(10,1),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,12),(16,3),(17,16),(18,9),(18,15),(19,16),(20,15),(20,18)],20,[15,18],[.previous 0,.ring 20 1 [20,15,12,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 35 [0,1,2,3,4,5,6,7,20,15,12,11,10,13,14,9,16,17,18,19,8],.ring 20 8 [20,18,9,8],.ring 20 9 [20,15,18,9],.ring 20 10 [20,15,12,10],.previous 0,.ring 20 12 [20,18,15,12],.previous 0,.copy 35 [0,1,2,3,4,5,6,14,20,15,12,11,10,13,7,9,16,17,18,19,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[20,15,12,1],[],[2,20,15,12,1],[2,3,20,15,12,1],[2,3,4,20,15,12,1],[2,3,4,5,20,15,12,1],[2,3,4,5,6,20,15,12,1],[],[],[],[],route47,[],[2,3,4,13,20,15,12,1],[],[],[2,3,16,20,15,12,1],[2,3,16,17,20,15,12,1],[],[2,3,16,19,20,15,12,1],[]])

private def row37 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges3 ++ [(14,7),(15,12),(16,3),(17,16),(18,9),(18,15),(19,16),(20,15)]),18,[9,15],[.previous 0,.ring 18 1 [18,9,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 34 [0,1,2,3,4,5,6,7,18,9,10,11,12,13,14,15,16,17,8,19],.previous 35,.previous 0,.ring 18 10 [18,15,12,10],.previous 0,.ring 18 12 [18,9,10,12],.previous 0,.ring 18 14 [18,15,12,10,9,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 36]⟩,
   [[18,9,10,1],[],[2,18,9,10,1],[2,3,18,9,10,1],[2,3,4,18,9,10,1],route8,[2,3,4,5,6,18,9,10,1],[],[],[],[],[11,18,9,10,1],[],[2,3,4,13,18,9,10,1],[],[],[2,3,16,18,9,10,1],[2,3,16,17,18,9,10,1],[],[2,3,16,19,18,9,10,1],[]])

private def row38 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges3 ++ [(14,7),(15,12),(16,3),(17,16),(18,9),(19,16),(20,15)]),15,[12,20],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 34 route18,.ring 15 9 route39,.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 route43,.previous 0,.previous 0,.previous 0,.previous 37,.previous 0,.previous 0]⟩,
   [[15,12,1],[],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,[],[],[2,3,16,15,12,1],[2,3,16,17,15,12,1],[],[2,3,16,19,15,12,1],[]])

private def row39 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges3 ++ [(14,7),(15,12),(16,3),(17,16),(18,9),(19,16)]),15,[12,18],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 34,.ring 15 9 route39,.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 route43,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 38]⟩,
   [[15,12,1],[],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,[],[],[2,3,16,15,12,1],[2,3,16,17,15,12,1],[],[2,3,16,19,15,12,1],[]])

private def row40 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges7 ++ [(14,7),(15,12),(16,3),(17,16),(18,9)]),16,[3,17],[.ring 16 0 [16,3,2,0],.previous 0,.previous 30,.previous 0,.copy 14 route38,.ring 16 5 [16,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 11 [16,3,2,11],.previous 0,.ring 16 13 [16,3,4,13],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 39]⟩,
   [[],[2,3,16,1],[],[],[],[],[2,3,16,6,7,8,9,10,1],[2,3,16,7,8,9,10,1],[2,3,16,8,9,10,1],[2,3,16,9,10,1],[2,3,16,10,1],[],[2,3,16,12,1],[],route42,[2,3,16,15,12,1],[],[],[2,3,16,18,9,10,1],[]])

private def row41 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges7 ++ [(14,7),(15,12),(16,3),(17,16)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 40]⟩,
   [[9,10,1],route31,[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],route9,route15,route28,[],[],[],route37,[],[2,3,4,13,9,10,1],[],[],[2,3,16,9,10,1],[2,3,16,17,9,10,1],[]])

private def row42 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,6),(14,13),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12),(20,11)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 13 [5,6,14,13],.ring 5 14 [5,4,13,14],.previous 0,.previous 0,.ring 5 17 [5,6,14,13,4,3,16,17],.previous 0,.previous 0,.previous 0]⟩,
   [route34,[2,3,4,5,1],route20,route13,[],[],[],route14,route29,route9,route24,route0,route23,[],[],route1,route46,[],route26,[2,3,4,5,19,12,1],[11,20,5,6,7,8,9,10,1]])

private def row43 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges1 ++ [(13,4),(14,6),(14,7),(14,13),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12)]),11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 42]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[11,13,14,7,8,9,10,1],route4,route10,[],[],[11,18,10,1],[11,19,12,1],[]])

private def row44 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(13,11),(14,6),(14,7),(15,12),(16,2),(17,16),(18,10),(19,12),(20,14)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.ring 5 17 [5,4,13,11,0,2,16,17],.previous 0,.previous 0,.ring 5 20 [5,6,14,20]]⟩,
   [route34,[2,3,4,5,1],route20,route13,[],[],[],route14,route29,route9,route24,route0,route23,route30,[],route1,route46,[],route26,[2,3,4,5,19,12,1],[]])

private def row45 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges1 ++ [(13,4),(14,6),(14,7),(15,12),(16,2),(17,16),(18,10),(19,12),(20,14)]),11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 44,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[],[],[11,18,10,1],[11,19,12,1],[11,20,14,7,8,9,10,1]])

private def row46 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges1 ++ [(13,4),(14,6),(14,7),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12)]),14,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 0,.previous 0,.ring 14 8 [14,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 43,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 45]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,14,1],[2,14,7,8,9,10,1],route41,route44,[],[],[],[],route45,[2,3,4,5,6,14,10,1],route4,[2,3,4,5,6,14,12,1],[],[],route12,[2,16,14,7,8,9,10,1],[2,16,17,14,7,8,9,10,1],[2,3,4,5,6,14,18,10,1],[2,3,4,5,6,14,19,12,1],[]])

private def row47 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges1 ++ [(13,4),(13,11),(14,7),(15,12),(16,2),(16,3),(17,16),(18,10),(19,12),(20,6)]),20,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 4 [20,6,5,4],.previous 0,.previous 0,.copy 46 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,20,15,16,17,18,19],.ring 20 8 [20,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 20 14 [20,6,7,14],.previous 0,.previous 0,.ring 20 17 [20,6,5,4,3,2,16,17],.previous 0,.previous 0,.previous 0]⟩,
   [[20,6,7,8,9,10,1],[2,3,4,5,6,20,1],[2,20,6,7,8,9,10,1],[2,3,20,6,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,6,20,9,10,1],[2,3,4,5,6,20,10,1],[11,20,6,7,8,9,10,1],[2,3,4,5,6,20,12,1],[11,13,20,6,7,8,9,10,1],[],[2,3,4,5,6,20,15,12,1],[2,16,20,6,7,8,9,10,1],[],[2,3,4,5,6,20,18,10,1],[2,3,4,5,6,20,19,12,1],[]])

private def row48 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges6 ++ [(16,2),(16,3),(17,16),(18,10),(19,12),(20,6)]),11,[0,2],[.previous 0,.previous 0,.previous 0,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 47,.previous 0,.previous 0,.ring 11 16 [11,0,2,16],.ring 11 17 [11,2,16,17],.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[],[],[11,18,10,1],[11,19,12,1],[11,20,6,7,8,9,10,1]])

private def row49 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges6 ++ [(16,2),(16,3),(17,16),(18,10),(19,12)]),6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 13 [6,5,4,13],.previous 46,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 48]⟩,
   [[6,7,8,9,10,1],[2,3,4,5,6,1],[2,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,4,6,7,8,9,10,1],[],[],[],[2,3,4,5,6,8,9,10,1],route15,route33,route6,route32,[],[],route2,[2,16,6,7,8,9,10,1],[2,16,17,6,7,8,9,10,1],[2,3,4,5,6,18,10,1],[2,3,4,5,6,19,12,1],[]])

private def row50 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,6),(14,13),(15,12),(16,3),(17,16),(18,10),(19,12),(20,16)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 13 [5,6,14,13],.ring 5 14 [5,4,13,14],.previous 0,.ring 5 16 [5,4,3,16],.ring 5 17 [5,6,14,13,4,3,16,17],.previous 0,.previous 0,.ring 5 20 [5,6,14,13,4,3,16,20]]⟩,
   [route34,[2,3,4,5,1],route20,route13,[],[],[],route14,route29,route9,route24,route0,route23,[],[],route1,[],[],route26,[2,3,4,5,19,12,1],[]])

private def row51 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,6),(14,7),(15,12),(16,3),(17,16),(18,10),(19,12),(20,16)]),14,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 0,.previous 0,.ring 14 8 [14,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 50,.previous 0,.previous 0,.previous 0,.ring 14 17 [14,7,6,5,4,3,16,17],.previous 0,.previous 0,.ring 14 20 [14,7,6,5,4,3,16,20]]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,14,1],[2,14,7,8,9,10,1],route41,route44,[],[],[],[],route45,[2,3,4,5,6,14,10,1],route4,[2,3,4,5,6,14,12,1],[],[],route12,route42,[],[2,3,4,5,6,14,18,10,1],[2,3,4,5,6,14,19,12,1],[]])

private def row52 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(9,8),(10,1),(10,9),(11,0),(12,1),(13,4),(14,7),(14,8),(15,12),(16,3),(17,16),(18,10),(18,14),(19,12),(20,16)],18,[10,14],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 8 [18,10,9,8],.ring 18 9 [18,14,8,9],.previous 0,.previous 0,.ring 18 12 [18,10,1,12],.previous 0,.previous 0,.ring 18 15 [18,14,8,9,10,1,12,15],.previous 0,.previous 0,.previous 0,.ring 18 19 [18,14,8,9,10,1,12,19],.previous 0]⟩,
   [[18,10,1],[2,3,4,5,6,7,14,18,1],[2,18,10,1],[2,3,18,10,1],[2,3,4,18,10,1],route26,[2,3,4,5,6,18,10,1],[2,3,4,5,6,7,18,10,1],[],[],[],[11,18,10,1],[],[2,3,4,13,18,10,1],[],[],[2,3,16,18,10,1],[2,3,16,17,18,10,1],[],[],[2,3,16,20,18,10,1]])

private def row53 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,7),(14,8),(15,12),(16,3),(17,16),(18,10),(19,12),(20,16)]),14,[7,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 51,.previous 0,.previous 0,.ring 14 9 [14,7,8,9],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 15 [14,7,8,9,10,1,12,15],.previous 0,.previous 0,.previous 52,.ring 14 19 [14,7,8,9,10,1,12,19],.previous 0]⟩,
   [[14,8,9,10,1],[2,3,4,5,6,7,14,1],[2,14,8,9,10,1],[2,3,14,8,9,10,1],[2,3,4,14,8,9,10,1],[2,3,4,5,14,8,9,10,1],[],[],[],[],route36,[11,14,8,9,10,1],route35,[2,3,4,13,14,8,9,10,1],[],[],[2,3,16,14,8,9,10,1],[2,3,16,17,14,8,9,10,1],[],[],[2,3,16,20,14,8,9,10,1]])

private def row54 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,7),(15,12),(16,3),(17,6),(17,16),(18,10),(19,12),(20,16)]),14,[7,18],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 51,.previous 0,.previous 53,.ring 14 9 [14,7,8,9],.previous 0,.previous 0,.previous 0,.ring 14 13 [14,7,6,17,16,3,4,13],.previous 0,.ring 14 15 [14,7,8,9,10,1,12,15],.previous 0,.ring 14 17 [14,7,6,5,4,3,16,17],.previous 0,.ring 14 19 [14,7,8,9,10,1,12,19],.ring 14 20 [14,7,6,5,4,3,16,20]]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,7,14,1],[2,14,7,8,9,10,1],route41,route44,[],[],[],[],[],route36,route4,route35,[],[],[],route42,[],[],[],[]])

private def row55 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,7),(15,12),(16,3),(17,16),(18,10),(19,12),(20,16)]),6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 13 [6,5,4,13],.previous 51,.previous 0,.previous 0,.previous 54,.previous 0,.previous 0,.copy 54 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,18,19,17]]⟩,
   [[6,7,8,9,10,1],[2,3,4,5,6,1],[2,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,4,6,7,8,9,10,1],[],[],[],[2,3,4,5,6,8,9,10,1],route15,route33,route6,route32,[],[],route2,[2,3,16,6,7,8,9,10,1],[],[2,3,4,5,6,18,10,1],[2,3,4,5,6,19,12,1],[]])

private def row56 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges6 ++ [(16,3),(17,16),(18,10),(19,12)]),16,[3,17],[.ring 16 0 [16,3,2,0],.previous 0,.previous 49,.previous 0,.copy 14 route38,.ring 16 5 [16,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 11 [16,3,2,11],.previous 0,.ring 16 13 [16,3,4,13],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 55]⟩,
   [[],[2,3,16,1],[],[],[],[],[2,3,16,6,7,8,9,10,1],[2,3,16,7,8,9,10,1],[2,3,16,8,9,10,1],[2,3,16,9,10,1],[2,3,16,10,1],[],[2,3,16,12,1],[],route42,[2,3,16,15,12,1],[],[],[2,3,16,18,10,1],[2,3,16,19,12,1],[]])

private def row57 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges6 ++ [(16,3),(17,16),(18,10)]),12,[1,15],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.copy 41 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 18 [12,1,10,18],.previous 56]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],route23,route32,route48,[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,4,13,12,1],route35,[],[2,3,16,12,1],[2,3,16,17,12,1],[],[]])

private def row58 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges6 ++ [(16,3),(17,16)]),10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 41,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 57]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],route24,route33,route49,[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,4,13,10,1],route36,[],[2,3,16,10,1],[2,3,16,17,10,1],[]])

private def row59 : SearchRow × List (List ℕ) :=
  (⟨17,(pathEdges6 ++ [(16,3)]),16,[2,3],[.ring 16 0 [16,3,2,0],.previous 0,.previous 0,.previous 0,.copy 14 route38,.ring 16 5 [16,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 11 [16,3,2,11],.previous 0,.ring 16 13 [16,3,4,13],.previous 0,.previous 0,.previous 0,.previous 58]⟩,
   [[],[2,3,16,1],[],[],[],[],[2,3,16,6,7,8,9,10,1],[2,3,16,7,8,9,10,1],[2,3,16,8,9,10,1],[2,3,16,9,10,1],[2,3,16,10,1],[],[2,3,16,12,1],[],route42,[2,3,16,15,12,1],[],[]])

private def row60 : SearchRow × List (List ℕ) :=
  (⟨16,pathEdges6,3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 11 [3,2,0,11],.previous 0,.previous 14,.previous 0,.previous 0,.previous 59]⟩,
   [[3,4,5,6,7,8,9,10,1],[2,3,1],[],[],[],route13,[2,3,6,7,8,9,10,1],[2,3,7,8,9,10,1],[2,3,8,9,10,1],[2,3,9,10,1],[2,3,10,1],[],[2,3,12,1],[],route41,route27,[]])

private def row61 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(12,10),(13,4),(14,6),(14,7),(15,8),(15,12),(16,11),(17,2),(18,11),(19,14),(20,15)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,8,15,12],.previous 0,.previous 0,.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 0,.ring 9 19 [9,10,12,15,8,7,14,19],.ring 9 20 [9,8,15,20]]⟩,
   [[9,10,1],route31,[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],route9,route15,route28,[],[],[],route37,[],[2,3,4,13,9,10,1],route45,[],[11,16,9,10,1],[2,17,9,10,1],[11,18,9,10,1],[],[]])

private def row62 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges3 ++ [(14,6),(14,7),(15,12),(16,11),(17,2),(18,11),(19,14),(20,15)]),15,[12,20],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 61,.ring 15 9 route39,.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 19 [15,12,10,9,8,7,14,19],.previous 0]⟩,
   [[15,12,1],[],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,route12,[],[11,16,15,12,1],[2,17,15,12,1],[11,18,15,12,1],[],[]])

private def row63 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges3 ++ [(14,6),(14,7),(15,12),(16,11),(17,2),(18,11),(19,14)]),15,[8,12],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 route39,.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 19 [15,12,10,9,8,7,14,19],.previous 62]⟩,
   [[15,12,1],[],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,route12,[],[11,16,15,12,1],[2,17,15,12,1],[11,18,15,12,1],[],[]])

private def row64 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,6),(14,7),(15,12),(16,11),(17,2),(18,11),(19,14),(20,10)]),12,[1,15],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.copy 63 route18,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 20 [12,1,10,20]]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],route23,route32,route48,[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,4,13,12,1],[2,3,4,5,6,14,12,1],[],[11,16,12,1],[2,17,12,1],[11,18,12,1],[2,3,4,5,6,14,19,12,1],[]])

private def row65 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges2 ++ [(14,6),(14,7),(15,12),(16,11),(17,2),(18,11),(19,14)]),10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 63,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 64]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],route24,route33,route49,[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,4,13,10,1],[2,3,4,5,6,14,10,1],[],[11,16,10,1],[2,17,10,1],[11,18,10,1],[2,3,4,5,6,14,19,10,1],[]])

private def row66 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges2 ++ [(13,5),(14,6),(14,7),(15,12),(16,11),(17,2),(18,11)]),14,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 5 [14,7,6,5],.previous 0,.previous 0,.ring 14 8 [14,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 13 [14,6,5,13],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 65]⟩,
   [[14,7,8,9,10,1],[2,3,4,5,6,14,1],[2,14,7,8,9,10,1],route41,route44,[],[],[],[],route45,[2,3,4,5,6,14,10,1],route4,[2,3,4,5,6,14,12,1],[],[],route12,[11,16,14,7,8,9,10,1],[2,17,14,7,8,9,10,1],[11,18,14,7,8,9,10,1],[]])

private def row67 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges8 ++ [(18,11),(19,6),(20,9),(20,19)]),19,[6,20],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 66 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,19,15,16,17,18],.ring 19 8 [19,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 14 [19,6,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[19,20,9,10,1],[2,3,4,5,6,19,1],[2,19,20,9,10,1],[2,3,19,20,9,10,1],[2,3,4,19,20,9,10,1],[2,3,4,5,19,20,9,10,1],[],[],[],[2,3,4,5,6,19,9,10,1],[2,3,4,5,6,19,10,1],[11,19,20,9,10,1],[2,3,4,5,6,19,12,1],[2,3,4,13,19,20,9,10,1],[],[2,3,4,5,6,19,15,12,1],[11,16,19,20,9,10,1],[2,17,19,20,9,10,1],[11,18,19,20,9,10,1],[],[]])

private def row68 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges3 ++ [(13,5),(14,7),(15,12),(16,11),(17,2),(18,11),(19,6),(20,19)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 67]⟩,
   [[9,10,1],route31,[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],route9,route15,route28,[],[],[],route37,[],[2,3,4,13,9,10,1],[],[],[11,16,9,10,1],[2,17,9,10,1],[11,18,9,10,1],[2,3,4,5,6,19,9,10,1],[]])

private def row69 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges8 ++ [(18,11),(19,6),(20,19)]),10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 68,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],route24,route33,route49,[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,4,13,10,1],route36,[],[11,16,10,1],[2,17,10,1],[11,18,10,1],[2,3,4,5,6,19,10,1],[2,3,4,5,6,19,20,10,1]])

private def row70 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges8 ++ [(18,11),(19,6)]),19,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 4 [19,6,5,4],.previous 0,.previous 0,.copy 66 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,19,15,16,17,18],.ring 19 8 [19,6,7,8],.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 13 [19,6,5,13],.ring 19 14 [19,6,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 69]⟩,
   [[19,6,7,8,9,10,1],[2,3,4,5,6,19,1],[2,19,6,7,8,9,10,1],[2,3,19,6,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,6,19,9,10,1],[2,3,4,5,6,19,10,1],[11,19,6,7,8,9,10,1],[2,3,4,5,6,19,12,1],[],[],[2,3,4,5,6,19,15,12,1],[11,16,19,6,7,8,9,10,1],[2,17,19,6,7,8,9,10,1],[11,18,19,6,7,8,9,10,1],[],[]])

private def row71 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges8 ++ [(18,11)]),6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 13 [6,5,4,13],.previous 66,.previous 0,.previous 0,.previous 0,.previous 0,.previous 70]⟩,
   [[6,7,8,9,10,1],[2,3,4,5,6,1],[2,6,7,8,9,10,1],[2,3,6,7,8,9,10,1],[2,3,4,6,7,8,9,10,1],[],[],[],[2,3,4,5,6,8,9,10,1],route15,route33,route6,route32,[],[],route2,[11,16,6,7,8,9,10,1],[2,17,6,7,8,9,10,1],[11,18,6,7,8,9,10,1],[]])

private def row72 : SearchRow × List (List ℕ) :=
  (⟨18,pathEdges8,11,[0,16],[.previous 0,.previous 0,.copy 60 route7,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 17 [11,0,2,17],.previous 71]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],route30,route4,route10,[],[],[]])

private def row73 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(12,1),(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(18,6),(19,9),(20,15)]),18,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.copy 72 route11,.previous 0,.previous 0,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 14 [18,6,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[18,6,7,8,9,10,1],[2,3,4,5,18,1],[2,18,6,7,8,9,10,1],[2,3,18,6,7,8,9,10,1],[],[],[],[],[2,3,4,5,18,8,9,10,1],route8,route26,[11,18,6,7,8,9,10,1],[2,3,4,5,18,12,1],[11,13,18,6,7,8,9,10,1],[],route17,[11,16,18,6,7,8,9,10,1],[2,17,18,6,7,8,9,10,1],[],[2,3,4,5,18,19,9,10,1],[2,3,4,5,18,20,15,12,1]])

private def row74 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(19,9),(20,15)]),18,[5,14],[.previous 0,.previous 0,.previous 0,.ring 18 3 [18,5,4,3],.copy 72 route11,.previous 0,.previous 73,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 13 [18,5,4,3,2,0,11,13],.previous 0,.previous 0,.ring 18 16 [18,5,4,3,2,0,11,16],.ring 18 17 [18,5,4,13,11,0,2,17],.previous 0,.previous 0,.previous 0]⟩,
   [[18,5,6,7,8,9,10,1],[2,3,4,5,18,1],[2,18,5,6,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,18,8,9,10,1],route8,route26,[11,18,5,6,7,8,9,10,1],[2,3,4,5,18,12,1],[],[],route17,[],[],[],[2,3,4,5,18,19,9,10,1],[2,3,4,5,18,20,15,12,1]])

private def row75 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges3 ++ [(13,11),(14,7),(15,8),(15,12),(16,11),(17,2),(18,5),(19,9)]),15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 route39,.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 19 [15,8,9,19],.previous 74]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],[11,13,15,12,1],[],[],[11,16,15,12,1],[2,17,15,12,1],route17,[],[]])

private def row76 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges3 ++ [(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(19,9)]),15,[12,19],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 75,.ring 15 9 route39,.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 route43,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 74]⟩,
   [[15,12,1],[],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],[11,13,15,12,1],[],[],[11,16,15,12,1],[2,17,15,12,1],route17,[],[]])

private def row77 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,0),(12,1),(12,10),(13,4),(14,7),(15,8),(15,12),(16,11),(17,2),(18,5),(19,9),(20,11)],15,[8,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 9 route39,.ring 15 10 [15,8,9,10],.previous 0,.previous 0,.previous 0,.ring 15 14 [15,8,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 19 [15,8,9,19],.previous 0]⟩,
   [[15,12,1],[2,3,4,5,6,7,8,15,1],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,[],[],[11,16,15,12,1],[2,17,15,12,1],route17,[],route47])

private def row78 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges3 ++ [(14,7),(15,12),(16,11),(17,2),(18,5),(19,9),(20,11)]),15,[12,19],[.previous 0,.ring 15 1 [15,12,10,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 77,.ring 15 9 route39,.ring 15 10 [15,12,1,10],.previous 0,.previous 0,.previous 0,.ring 15 14 route43,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[15,12,1],[],[2,15,12,1],route27,route16,route1,route2,route3,[],[],[],route10,[],route22,[],[],[11,16,15,12,1],[2,17,15,12,1],route17,[],route47])

private def row79 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges3 ++ [(14,7),(15,12),(16,11),(17,2),(18,5),(19,9)]),11,[0,16],[.previous 0,.previous 0,.copy 60 route7,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 76,.previous 0,.previous 0,.previous 0,.ring 11 17 [11,0,2,17],.previous 0,.previous 0,.previous 78]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[],[],[11,18,5,6,7,8,9,10,1],[11,19,9,10,1],[]])

private def row80 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges3 ++ [(14,7),(15,12),(16,11),(17,2),(18,5)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 12 [9,10,1,12],.previous 0,.ring 9 14 [9,8,7,14],.ring 9 15 [9,10,12,15],.previous 0,.previous 0,.previous 0,.previous 79]⟩,
   [[9,10,1],route31,[2,9,10,1],[2,3,9,10,1],[2,3,4,9,10,1],route9,route15,route28,[],[],[],route37,[],[2,3,4,13,9,10,1],[],[],[11,16,9,10,1],[2,17,9,10,1],route8,[]])

private def row81 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(12,1),(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(18,6),(19,10),(20,12)]),18,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.copy 72 route11,.previous 0,.previous 0,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 14 [18,6,7,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[18,6,7,8,9,10,1],[2,3,4,5,18,1],[2,18,6,7,8,9,10,1],[2,3,18,6,7,8,9,10,1],[],[],[],[],[2,3,4,5,18,8,9,10,1],route8,route26,[11,18,6,7,8,9,10,1],[2,3,4,5,18,12,1],[11,13,18,6,7,8,9,10,1],[],route17,[11,16,18,6,7,8,9,10,1],[2,17,18,6,7,8,9,10,1],[],[2,3,4,5,18,19,10,1],[2,3,4,5,18,20,12,1]])

private def row82 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(13,11),(14,7),(15,12),(16,11),(17,2),(18,5),(19,10),(20,12)]),18,[5,14],[.previous 0,.previous 0,.previous 0,.ring 18 3 [18,5,4,3],.copy 72 route11,.previous 0,.previous 81,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 13 [18,5,4,3,2,0,11,13],.previous 0,.previous 0,.ring 18 16 [18,5,4,3,2,0,11,16],.ring 18 17 [18,5,4,13,11,0,2,17],.previous 0,.previous 0,.previous 0]⟩,
   [[18,5,6,7,8,9,10,1],[2,3,4,5,18,1],[2,18,5,6,7,8,9,10,1],[],[],[],[],[],[2,3,4,5,18,8,9,10,1],route8,route26,[11,18,5,6,7,8,9,10,1],[2,3,4,5,18,12,1],[],[],route17,[],[],[],[2,3,4,5,18,19,10,1],[2,3,4,5,18,20,12,1]])

private def row83 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,7),(15,12),(16,11),(17,2),(18,5),(19,10),(20,12)]),11,[0,16],[.previous 0,.previous 0,.copy 60 route7,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 82,.previous 0,.previous 0,.previous 0,.ring 11 17 [11,0,2,17],.previous 0,.previous 0,.previous 0]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[],[],[11,18,5,6,7,8,9,10,1],[11,19,10,1],[11,20,12,1]])

private def row84 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges2 ++ [(14,7),(15,12),(16,11),(17,2),(18,5),(19,10)]),12,[1,15],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.copy 80 route25,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 19 [12,1,10,19],.previous 83]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],route23,route32,route48,[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,4,13,12,1],route35,[],[11,16,12,1],[2,17,12,1],[2,3,4,5,18,12,1],[],[]])

private def row85 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges2 ++ [(14,7),(15,12),(16,11),(17,2),(18,5)]),10,[1,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 80,.previous 0,.previous 0,.ring 10 15 [10,1,12,15],.previous 0,.previous 0,.previous 0,.previous 84]⟩,
   [[10,1],[],[2,10,1],[2,3,10,1],[2,3,4,10,1],route24,route33,route49,[2,3,4,5,6,7,8,10,1],[],[],[11,10,1],[],[2,3,4,13,10,1],route36,[],[11,16,10,1],[2,17,10,1],route26,[]])

private def row86 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges2 ++ [(14,7),(15,12),(16,11),(17,2)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 72,.ring 5 14 [5,6,7,14],.previous 0,.previous 0,.previous 0,.previous 85]⟩,
   [route34,[2,3,4,5,1],route20,route13,[],[],[],route14,route29,route9,route24,route0,route23,[],[],route1,[11,16,5,6,7,8,9,10,1],[2,17,5,6,7,8,9,10,1],[]])

private def row87 : SearchRow × List (List ℕ) :=
  (⟨17,(pathEdges2 ++ [(14,7),(15,12),(16,11)]),2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 60 route7,.previous 0,.ring 2 13 [2,3,4,13],.previous 0,.previous 0,.ring 2 16 [2,0,11,16],.previous 86]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,1],route20,[2,6,7,8,9,10,1],[2,7,8,9,10,1],[2,8,9,10,1],[2,9,10,1],[2,10,1],[],[2,12,1],[],[2,14,7,8,9,10,1],[2,15,12,1],[],[]])

private def row88 : SearchRow × List (List ℕ) :=
  (⟨16,(pathEdges2 ++ [(14,7),(15,12)]),11,[0,13],[.previous 0,.previous 0,.previous 60,.ring 11 3 [11,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 87]⟩,
   [[],[11,1],[],[],route5,route0,route6,route19,route40,route37,[11,10,1],[],[11,12,1],[],route4,route10,[]])

private def row89 : SearchRow × List (List ℕ) :=
  (⟨15,(pathEdges2 ++ [(14,7)]),12,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 9 [12,1,10,9],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 88]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],route23,route32,route48,[2,3,4,5,6,7,8,12,1],[],[],[11,12,1],[],[2,3,4,13,12,1],route35,[]])

private def row90 : SearchRow × List (List ℕ) :=
  (⟨14,pathEdges2,7,[6,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 89]⟩,
   [[7,8,9,10,1],[2,3,4,5,6,7,1],[2,7,8,9,10,1],[2,3,7,8,9,10,1],[2,3,4,7,8,9,10,1],route14,[],[],[],route28,route49,route19,route48,[2,3,4,13,7,8,9,10,1],[]])

private def row91 : SearchRow × List (List ℕ) :=
  (⟨13,(pathEdges0 ++ [(12,1)]),4,[3,5],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 90]⟩,
   [[4,5,6,7,8,9,10,1],[2,3,4,1],[2,4,5,6,7,8,9,10,1],[],[],[],[2,3,4,6,7,8,9,10,1],[2,3,4,7,8,9,10,1],[2,3,4,8,9,10,1],[2,3,4,9,10,1],[2,3,4,10,1],route5,[2,3,4,12,1],[]])

private def row92 : SearchRow × List (List ℕ) :=
  (⟨12,pathEdges0,1,[10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 91]⟩,
   [[1],[],[2,1],[2,3,1],[2,3,4,1],[2,3,4,5,1],[2,3,4,5,6,1],[2,3,4,5,6,7,1],[2,3,4,5,6,7,8,1],route31,[],[11,1],[]])

private def row93 : SearchRow × List (List ℕ) :=
  (⟨11,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,1),(10,9)],0,[2],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 92]⟩,
   [[],[1],[],[3,4,5,6,7,8,9,10,1],[4,5,6,7,8,9,10,1],route34,[6,7,8,9,10,1],[7,8,9,10,1],[8,9,10,1],[9,10,1],[10,1],[]])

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

private abbrev rowHolds (i : ℕ) := guardedRowValid db guard 21 i = true

private abbrev ValidRange (start size : ℕ) := ∀ j : Fin size, rowHolds (start+j.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch5 : ValidRange 0 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch6 : ValidRange 2 3 :=
  by decide +kernel

private theorem batch4 : ValidRange 0 5 :=
  join (P := rowHolds) (offset := 0) (left := 2) (right := 3) batch5 batch6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch8 : ValidRange 5 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch9 : ValidRange 8 3 :=
  by decide +kernel

private theorem batch7 : ValidRange 5 6 :=
  join (P := rowHolds) (offset := 5) (left := 3) (right := 3) batch8 batch9

private theorem batch3 : ValidRange 0 11 :=
  join (P := rowHolds) (offset := 0) (left := 5) (right := 6) batch4 batch7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch12 : ValidRange 11 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch13 : ValidRange 14 3 :=
  by decide +kernel

private theorem batch11 : ValidRange 11 6 :=
  join (P := rowHolds) (offset := 11) (left := 3) (right := 3) batch12 batch13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch15 : ValidRange 17 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch16 : ValidRange 20 3 :=
  by decide +kernel

private theorem batch14 : ValidRange 17 6 :=
  join (P := rowHolds) (offset := 17) (left := 3) (right := 3) batch15 batch16

private theorem batch10 : ValidRange 11 12 :=
  join (P := rowHolds) (offset := 11) (left := 6) (right := 6) batch11 batch14

private theorem batch2 : ValidRange 0 23 :=
  join (P := rowHolds) (offset := 0) (left := 11) (right := 12) batch3 batch10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch20 : ValidRange 23 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch21 : ValidRange 26 3 :=
  by decide +kernel

private theorem batch19 : ValidRange 23 6 :=
  join (P := rowHolds) (offset := 23) (left := 3) (right := 3) batch20 batch21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch23 : ValidRange 29 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch24 : ValidRange 32 3 :=
  by decide +kernel

private theorem batch22 : ValidRange 29 6 :=
  join (P := rowHolds) (offset := 29) (left := 3) (right := 3) batch23 batch24

private theorem batch18 : ValidRange 23 12 :=
  join (P := rowHolds) (offset := 23) (left := 6) (right := 6) batch19 batch22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch27 : ValidRange 35 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch28 : ValidRange 38 3 :=
  by decide +kernel

private theorem batch26 : ValidRange 35 6 :=
  join (P := rowHolds) (offset := 35) (left := 3) (right := 3) batch27 batch28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch30 : ValidRange 41 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch31 : ValidRange 44 3 :=
  by decide +kernel

private theorem batch29 : ValidRange 41 6 :=
  join (P := rowHolds) (offset := 41) (left := 3) (right := 3) batch30 batch31

private theorem batch25 : ValidRange 35 12 :=
  join (P := rowHolds) (offset := 35) (left := 6) (right := 6) batch26 batch29

private theorem batch17 : ValidRange 23 24 :=
  join (P := rowHolds) (offset := 23) (left := 12) (right := 12) batch18 batch25

private theorem batch1 : ValidRange 0 47 :=
  join (P := rowHolds) (offset := 0) (left := 23) (right := 24) batch2 batch17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch36 : ValidRange 47 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch37 : ValidRange 49 3 :=
  by decide +kernel

private theorem batch35 : ValidRange 47 5 :=
  join (P := rowHolds) (offset := 47) (left := 2) (right := 3) batch36 batch37

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch39 : ValidRange 52 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch40 : ValidRange 55 3 :=
  by decide +kernel

private theorem batch38 : ValidRange 52 6 :=
  join (P := rowHolds) (offset := 52) (left := 3) (right := 3) batch39 batch40

private theorem batch34 : ValidRange 47 11 :=
  join (P := rowHolds) (offset := 47) (left := 5) (right := 6) batch35 batch38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch43 : ValidRange 58 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch44 : ValidRange 61 3 :=
  by decide +kernel

private theorem batch42 : ValidRange 58 6 :=
  join (P := rowHolds) (offset := 58) (left := 3) (right := 3) batch43 batch44

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch46 : ValidRange 64 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch47 : ValidRange 67 3 :=
  by decide +kernel

private theorem batch45 : ValidRange 64 6 :=
  join (P := rowHolds) (offset := 64) (left := 3) (right := 3) batch46 batch47

private theorem batch41 : ValidRange 58 12 :=
  join (P := rowHolds) (offset := 58) (left := 6) (right := 6) batch42 batch45

private theorem batch33 : ValidRange 47 23 :=
  join (P := rowHolds) (offset := 47) (left := 11) (right := 12) batch34 batch41

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch51 : ValidRange 70 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch52 : ValidRange 73 3 :=
  by decide +kernel

private theorem batch50 : ValidRange 70 6 :=
  join (P := rowHolds) (offset := 70) (left := 3) (right := 3) batch51 batch52

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch54 : ValidRange 76 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch55 : ValidRange 79 3 :=
  by decide +kernel

private theorem batch53 : ValidRange 76 6 :=
  join (P := rowHolds) (offset := 76) (left := 3) (right := 3) batch54 batch55

private theorem batch49 : ValidRange 70 12 :=
  join (P := rowHolds) (offset := 70) (left := 6) (right := 6) batch50 batch53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch58 : ValidRange 82 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch59 : ValidRange 85 3 :=
  by decide +kernel

private theorem batch57 : ValidRange 82 6 :=
  join (P := rowHolds) (offset := 82) (left := 3) (right := 3) batch58 batch59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch61 : ValidRange 88 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch62 : ValidRange 91 3 :=
  by decide +kernel

private theorem batch60 : ValidRange 88 6 :=
  join (P := rowHolds) (offset := 88) (left := 3) (right := 3) batch61 batch62

private theorem batch56 : ValidRange 82 12 :=
  join (P := rowHolds) (offset := 82) (left := 6) (right := 6) batch57 batch60

private theorem batch48 : ValidRange 70 24 :=
  join (P := rowHolds) (offset := 70) (left := 12) (right := 12) batch49 batch56

private theorem batch32 : ValidRange 47 47 :=
  join (P := rowHolds) (offset := 47) (left := 23) (right := 24) batch33 batch48

private theorem batch0 : ValidRange 0 94 :=
  join (P := rowHolds) (offset := 0) (left := 47) (right := 47) batch1 batch32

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

end W402.Distance10

namespace W402.Distance11

open SimpleGraph

private def route0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

private def route1 : List ℕ := [12,5,6,7,8,9,10,11,1]

private def route2 : List ℕ := [12,4,5,6,7,8,9,10,11,1]

private def route3 : List ℕ := [2,3,4,5,6,7,15,16,13,1]

private def route4 : List ℕ := [2,3,4,5,6,7,8,16,13,1]

private def route5 : List ℕ := [12,6,7,8,9,10,11,1]

private def route6 : List ℕ := [2,3,4,5,6,7,15,13,1]

private def route7 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,16]

private def route8 : List ℕ := [2,3,4,5,17,8,9,10,11,1]

private def route9 : List ℕ := [12,7,8,9,10,11,1]

private def route10 : List ℕ := [2,3,4,5,6,7,8,13,1]

private def route11 : List ℕ := [2,3,4,5,16,13,1]

private def route12 : List ℕ := [2,3,4,5,6,16,13,1]

private def route13 : List ℕ := [2,3,4,5,6,7,8,9,13,1]

private def route14 : List ℕ := [12,17,8,9,10,11,1]

private def route15 : List ℕ := [2,3,4,5,6,7,16,13,1]

private def route16 : List ℕ := [2,3,4,5,6,7,15,11,1]

private def route17 : List ℕ := [2,3,4,5,6,7,13,1]

private def route18 : List ℕ := [12,19,5,6,7,8,9,10,11,1]

private def route19 : List ℕ := [12,8,9,10,11,1]

private def pathEdges0 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0)]

private def pathEdges1 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,4),(15,7)]

private def pathEdges2 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(12,2),(13,1)]

private def row0 : SearchRow × List (List ℕ) :=
  (⟨21,[(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,1),(11,10),(12,0),(13,1),(14,3),(14,4),(15,8),(16,13),(17,6),(18,15),(19,4),(19,12),(20,16)],19,[4,12],[.previous 0,.previous 0,.ring 19 2 [19,4,3,2],.ring 19 3 [19,4,14,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 14 [19,4,3,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[19,4,5,6,7,8,9,10,11,1],[12,19,1],[],[],[],route18,[12,19,6,7,8,9,10,11,1],[12,19,7,8,9,10,11,1],[12,19,8,9,10,11,1],[12,19,9,10,11,1],[12,19,10,11,1],[12,19,11,1],[],[12,19,13,1],[],[12,19,15,8,9,10,11,1],[12,19,16,13,1],[12,19,17,6,7,8,9,10,11,1],[12,19,18,15,8,9,10,11,1],[],[12,19,20,16,13,1]])

private def row1 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,3),(14,4),(15,8),(16,13),(17,6),(18,15),(19,12),(20,16)]),19,[12,14],[.ring 19 0 [19,12,2,0],.previous 0,.ring 19 2 [19,12,0,2],.ring 19 3 [19,12,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[12,19,1],[],[],[],route18,[12,19,6,7,8,9,10,11,1],[12,19,7,8,9,10,11,1],[12,19,8,9,10,11,1],[12,19,9,10,11,1],[12,19,10,11,1],[12,19,11,1],[],[12,19,13,1],[],[12,19,15,8,9,10,11,1],[12,19,16,13,1],[12,19,17,6,7,8,9,10,11,1],[12,19,18,15,8,9,10,11,1],[],[12,19,20,16,13,1]])

private def row2 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges2 ++ [(13,11),(14,3),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12)]),16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 18 [16,13,11,10,9,8,15,18],.previous 0,.previous 1]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],route11,route12,route15,route4,[],[],[],[12,16,13,1],[],[2,3,14,16,13,1],route3,[],[2,3,4,5,6,17,16,13,1],[],[12,19,16,13,1],[]])

private def row3 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,3),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12),(20,11)]),13,[1,16],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 20 [13,1,11,20]]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],route17,route10,route13,[],[],[12,13,1],[],[2,3,14,13,1],route6,[],[2,3,4,5,6,17,13,1],[2,3,4,5,6,7,15,18,13,1],[12,19,13,1],[]])

private def row4 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges2 ++ [(14,3),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12)]),11,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 2,.previous 0,.previous 0,.ring 11 16 [11,1,13,16],.previous 0,.previous 0,.previous 0,.previous 3]⟩,
   [[11,1],[],[2,11,1],[2,3,11,1],[2,3,4,11,1],[2,3,4,5,11,1],[2,3,4,5,6,11,1],[2,3,4,5,6,7,11,1],[2,3,4,5,6,7,8,11,1],[2,3,4,5,6,7,8,9,11,1],[],[],[12,11,1],[],[2,3,14,11,1],route16,[],[2,3,4,5,6,17,11,1],[2,3,4,5,6,7,15,18,11,1],[12,19,11,1],[]])

private def row5 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges2 ++ [(14,3),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15)]),12,[0,2],[.previous 0,.previous 0,.previous 0,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 14 [12,2,3,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 4]⟩,
   [[],[12,1],[],[],route2,route1,route5,route9,route19,[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,8,9,10,11,1],[12,16,13,1],[12,17,6,7,8,9,10,11,1],[12,18,15,8,9,10,11,1],[]])

private def row6 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,4),(14,12),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3),(20,16)]),14,[4,12],[.previous 0,.previous 0,.ring 14 2 [14,4,3,2],.copy 5 route0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 19 [14,4,3,19],.previous 0]⟩,
   [[14,4,5,6,7,8,9,10,11,1],[12,14,1],[],[],[],[12,14,5,6,7,8,9,10,11,1],[12,14,6,7,8,9,10,11,1],[12,14,7,8,9,10,11,1],[12,14,8,9,10,11,1],[12,14,9,10,11,1],[12,14,10,11,1],[12,14,11,1],[],[12,14,13,1],[],[12,14,15,8,9,10,11,1],[12,14,16,13,1],[12,14,17,6,7,8,9,10,11,1],[12,14,18,15,8,9,10,11,1],[],[12,14,20,16,13,1]])

private def row7 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3),(20,16)]),12,[0,2],[.previous 0,.previous 0,.previous 0,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 6,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 19 [12,2,3,19],.previous 0]⟩,
   [[],[12,1],[],[],route2,route1,route5,route9,route19,[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,8,9,10,11,1],[12,16,13,1],[12,17,6,7,8,9,10,11,1],[12,18,15,8,9,10,11,1],[],[12,20,16,13,1]])

private def row8 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges2 ++ [(13,11),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3)]),16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 18 [16,13,11,10,9,8,15,18],.previous 0,.previous 7]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],route11,route12,route15,route4,[],[],[],[12,16,13,1],[],[2,3,4,14,16,13,1],route3,[],[2,3,4,5,6,17,16,13,1],[],[2,3,19,16,13,1],[]])

private def row9 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges2 ++ [(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3),(20,11)]),13,[1,16],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.copy 8 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 20 [13,1,11,20]]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],route17,route10,route13,[],[],[12,13,1],[],[2,3,4,14,13,1],route6,[],[2,3,4,5,6,17,13,1],[2,3,4,5,6,7,15,18,13,1],[2,3,19,13,1],[]])

private def row10 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges2 ++ [(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,3)]),11,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 8,.previous 0,.previous 0,.ring 11 16 [11,1,13,16],.previous 0,.previous 0,.previous 0,.previous 9]⟩,
   [[11,1],[],[2,11,1],[2,3,11,1],[2,3,4,11,1],[2,3,4,5,11,1],[2,3,4,5,6,11,1],[2,3,4,5,6,7,11,1],[2,3,4,5,6,7,8,11,1],[2,3,4,5,6,7,8,9,11,1],[],[],[12,11,1],[],[2,3,4,14,11,1],route16,[],[2,3,4,5,6,17,11,1],[2,3,4,5,6,7,15,18,11,1],[2,3,19,11,1],[]])

private def row11 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges2 ++ [(14,4),(15,7),(15,8),(16,13),(17,6),(18,15)]),3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 12 [3,2,0,12],.previous 0,.previous 5,.previous 0,.previous 0,.previous 0,.previous 0,.previous 10]⟩,
   [[3,4,5,6,7,8,9,10,11,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,11,1],[2,3,6,7,8,9,10,11,1],[2,3,7,8,9,10,11,1],[2,3,8,9,10,11,1],[2,3,9,10,11,1],[2,3,10,11,1],[2,3,11,1],[],[2,3,13,1],[],[2,3,15,8,9,10,11,1],[2,3,16,13,1],[2,3,17,6,7,8,9,10,11,1],[2,3,18,15,8,9,10,11,1],[]])

private def row12 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(13,1),(13,11),(14,4),(15,7),(15,8),(16,13),(17,6),(18,15),(19,12),(20,2)]),16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 18 [16,13,11,10,9,8,15,18],.previous 0,.previous 0]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],route11,route12,route15,route4,[],[],[],[12,16,13,1],[],[2,3,4,14,16,13,1],route3,[],[2,3,4,5,6,17,16,13,1],[],[12,19,16,13,1],[2,20,16,13,1]])

private def row13 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges1 ++ [(15,8),(16,13),(17,6),(18,15),(19,12),(20,2)]),11,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 12,.previous 0,.previous 0,.ring 11 16 [11,1,13,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[11,1],[],[2,11,1],[2,3,11,1],[2,3,4,11,1],[2,3,4,5,11,1],[2,3,4,5,6,11,1],[2,3,4,5,6,7,11,1],[2,3,4,5,6,7,8,11,1],[2,3,4,5,6,7,8,9,11,1],[],[],[12,11,1],[],[2,3,4,14,11,1],route16,[],[2,3,4,5,6,17,11,1],[2,3,4,5,6,7,15,18,11,1],[12,19,11,1],[2,20,11,1]])

private def row14 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges1 ++ [(15,8),(16,13),(17,6),(18,15),(19,12)]),2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 11 route0,.previous 0,.ring 2 14 [2,3,4,14],.previous 0,.previous 0,.previous 0,.previous 0,.ring 2 19 [2,0,12,19],.previous 13]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,11,1],[2,5,6,7,8,9,10,11,1],[2,6,7,8,9,10,11,1],[2,7,8,9,10,11,1],[2,8,9,10,11,1],[2,9,10,11,1],[2,10,11,1],[2,11,1],[],[2,13,1],[],[2,15,8,9,10,11,1],[2,16,13,1],[2,17,6,7,8,9,10,11,1],[2,18,15,8,9,10,11,1],[],[]])

private def row15 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges1 ++ [(15,8),(16,13),(17,6),(18,15)]),12,[0,14],[.previous 0,.previous 0,.previous 11,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 14]⟩,
   [[],[12,1],[],[],route2,route1,route5,route9,route19,[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,8,9,10,11,1],[12,16,13,1],[12,17,6,7,8,9,10,11,1],[12,18,15,8,9,10,11,1],[]])

private def row16 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges1 ++ [(15,8),(16,13),(17,6)]),15,[7,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 6 [15,8,7,6],.previous 0,.previous 0,.ring 15 9 [15,7,8,9],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 17 [15,7,6,17],.previous 15]⟩,
   [[15,8,9,10,11,1],[2,3,4,5,6,7,15,1],[2,15,8,9,10,11,1],[2,3,15,8,9,10,11,1],[2,3,4,15,8,9,10,11,1],[2,3,4,5,15,8,9,10,11,1],[],[],[],[],[2,3,4,5,6,7,15,10,11,1],route16,[12,15,8,9,10,11,1],route6,[2,3,4,14,15,8,9,10,11,1],[],route3,[],[]])

private def row17 : SearchRow × List (List ℕ) :=
  (⟨17,(pathEdges1 ++ [(15,8),(16,13)]),6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 14 [6,5,4,14],.ring 6 15 [6,7,8,15],.previous 0,.previous 16]⟩,
   [[6,7,8,9,10,11,1],[2,3,4,5,6,1],[2,6,7,8,9,10,11,1],[2,3,6,7,8,9,10,11,1],[2,3,4,6,7,8,9,10,11,1],[],[],[],[2,3,4,5,6,8,9,10,11,1],[2,3,4,5,6,9,10,11,1],[2,3,4,5,6,10,11,1],[2,3,4,5,6,11,1],route5,[2,3,4,5,6,13,1],[],[],route12,[]])

private def row18 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(11,1),(11,10),(12,0),(13,1),(14,3),(15,7),(16,10),(16,13),(18,5),(18,17),(19,12),(20,17)],11,[1,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 13 [11,10,16,13],.previous 0,.previous 0,.ring 11 16 [11,1,13,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[11,1],[],[2,11,1],[2,3,11,1],[2,3,4,11,1],[2,3,4,5,11,1],[2,3,4,5,6,11,1],[2,3,4,5,6,7,11,1],[2,3,4,5,6,7,8,11,1],[2,3,4,5,6,7,8,9,11,1],[],[],[12,11,1],[],[2,3,14,11,1],route16,[],[2,3,4,5,18,17,11,1],[2,3,4,5,18,11,1],[12,19,11,1],[2,3,4,5,18,17,20,11,1]])

private def row19 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(13,1),(14,3),(15,7),(16,13),(18,5),(18,17),(19,12),(20,17)]),10,[9,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 10 13 [10,11,1,13],.previous 0,.previous 0,.previous 18,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[10,11,1],[2,3,4,5,6,7,8,9,10,1],[2,10,11,1],[2,3,10,11,1],[2,3,4,10,11,1],[2,3,4,5,10,11,1],[2,3,4,5,6,10,11,1],[2,3,4,5,6,7,10,11,1],[2,3,4,5,6,7,8,10,11,1],[],[],[],[12,10,11,1],[],[2,3,14,10,11,1],[2,3,4,5,6,7,15,10,11,1],[],[2,3,4,5,18,17,10,11,1],[2,3,4,5,18,10,11,1],[12,19,10,11,1],[2,3,4,5,18,17,20,10,11,1]])

private def row20 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(13,1),(14,3),(14,4),(15,7),(16,13),(17,8),(18,5),(18,17),(19,12)]),17,[8,18],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 6 [17,8,7,6],.copy 17 route7,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 15 [17,8,7,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 19]⟩,
   [[17,8,9,10,11,1],[2,3,4,5,18,17,1],[2,17,8,9,10,11,1],[2,3,17,8,9,10,11,1],[2,3,4,17,8,9,10,11,1],route8,[],[],[],[2,3,4,5,18,17,9,10,11,1],[2,3,4,5,18,17,10,11,1],[2,3,4,5,18,17,11,1],route14,[2,3,4,5,18,17,13,1],[2,3,14,17,8,9,10,11,1],[],[2,3,4,5,18,17,16,13,1],[],[],[12,19,17,8,9,10,11,1],[]])

private def row21 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(13,1),(13,11),(14,3),(15,7),(16,13),(17,8),(18,17),(19,12),(20,5)]),16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 17 [16,13,1,11,10,9,8,17],.ring 16 18 [16,13,11,10,9,8,17,18],.previous 0,.previous 0]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],route11,route12,route15,route4,[],[],[],[12,16,13,1],[],[2,3,14,16,13,1],route3,[],[],[],[12,19,16,13,1],[2,3,4,5,20,16,13,1]])

private def row22 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(13,1),(14,3),(15,7),(16,13),(17,8),(18,17),(19,12),(20,5)]),13,[1,16],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.previous 21,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 18 [13,1,11,10,9,8,17,18],.previous 0,.previous 0]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],route17,route10,route13,[],[],[12,13,1],[],[2,3,14,13,1],route6,[],[2,3,4,5,6,7,8,17,13,1],[],[12,19,13,1],[2,3,4,5,20,13,1]])

private def row23 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(13,1),(14,3),(14,4),(15,7),(16,13),(17,8),(18,17),(19,12)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 14 [5,4,3,14],.ring 5 15 [5,6,7,15],.previous 0,.previous 0,.previous 20,.previous 0,.previous 22]⟩,
   [[5,6,7,8,9,10,11,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,1],[2,3,5,6,7,8,9,10,11,1],[],[],[],[2,3,4,5,7,8,9,10,11,1],[2,3,4,5,8,9,10,11,1],[2,3,4,5,9,10,11,1],[2,3,4,5,10,11,1],[2,3,4,5,11,1],route1,[2,3,4,5,13,1],[],[],route11,route8,[],route18,[]])

private def row24 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges2 ++ [(14,3),(14,4),(15,7),(16,13),(17,8),(18,17)]),12,[0,2],[.previous 0,.previous 0,.previous 0,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 14 [12,2,3,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 23]⟩,
   [[],[12,1],[],[],route2,route1,route5,route9,route19,[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,7,8,9,10,11,1],[12,16,13,1],route14,[12,18,17,8,9,10,11,1],[]])

private def row25 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(13,1),(13,11),(14,4),(15,7),(16,13),(17,8),(18,17),(19,3),(20,19)]),16,[9,13],[.previous 0,.ring 16 1 [16,13,11,1],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 10 [16,13,11,10],.ring 16 11 [16,13,1,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 17 [16,13,1,11,10,9,8,17],.ring 16 18 [16,13,11,10,9,8,17,18],.previous 0,.previous 0]⟩,
   [[16,13,1],[],[2,16,13,1],[2,3,16,13,1],[2,3,4,16,13,1],route11,route12,route15,route4,[],[],[],[12,16,13,1],[],[2,3,4,14,16,13,1],route3,[],[],[],[2,3,19,16,13,1],[2,3,19,20,16,13,1]])

private def row26 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges1 ++ [(16,13),(17,8),(18,17),(19,3),(20,19)]),13,[1,16],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.previous 25,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 18 [13,1,11,10,9,8,17,18],.previous 0,.previous 0]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],route17,route10,route13,[],[],[12,13,1],[],[2,3,4,14,13,1],route6,[],[2,3,4,5,6,7,8,17,13,1],[],[2,3,19,13,1],[2,3,19,20,13,1]])

private def row27 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges2 ++ [(14,4),(15,7),(16,13),(17,8),(18,17),(19,3)]),19,[2,3],[.ring 19 0 [19,3,2,0],.previous 0,.previous 0,.previous 0,.copy 24 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,19,15,16,17,18],.ring 19 5 [19,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 12 [19,3,2,12],.previous 0,.ring 19 14 [19,3,4,14],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 26]⟩,
   [[],[2,3,19,1],[],[],[],[],[2,3,19,6,7,8,9,10,11,1],[2,3,19,7,8,9,10,11,1],[2,3,19,8,9,10,11,1],[2,3,19,9,10,11,1],[2,3,19,10,11,1],[2,3,19,11,1],[],[2,3,19,13,1],[],[2,3,19,15,7,8,9,10,11,1],[2,3,19,16,13,1],[2,3,19,17,8,9,10,11,1],[2,3,19,18,17,8,9,10,11,1],[],[]])

private def row28 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges2 ++ [(14,4),(15,7),(16,13),(17,8),(18,17)]),3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 12 [3,2,0,12],.previous 0,.previous 24,.previous 0,.previous 0,.previous 0,.previous 0,.previous 27]⟩,
   [[3,4,5,6,7,8,9,10,11,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,11,1],[2,3,6,7,8,9,10,11,1],[2,3,7,8,9,10,11,1],[2,3,8,9,10,11,1],[2,3,9,10,11,1],[2,3,10,11,1],[2,3,11,1],[],[2,3,13,1],[],[2,3,15,7,8,9,10,11,1],[2,3,16,13,1],[2,3,17,8,9,10,11,1],[2,3,18,17,8,9,10,11,1],[]])

private def row29 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(13,1),(14,4),(14,12),(15,7),(16,13),(17,8),(18,5),(18,17),(19,12),(20,2)]),17,[8,18],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 6 [17,8,7,6],.copy 17 route7,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 15 [17,8,7,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[17,8,9,10,11,1],[2,3,4,5,18,17,1],[2,17,8,9,10,11,1],[2,3,17,8,9,10,11,1],[2,3,4,17,8,9,10,11,1],route8,[],[],[],[2,3,4,5,18,17,9,10,11,1],[2,3,4,5,18,17,10,11,1],[2,3,4,5,18,17,11,1],route14,[2,3,4,5,18,17,13,1],[12,14,17,8,9,10,11,1],[],[2,3,4,5,18,17,16,13,1],[],[],[12,19,17,8,9,10,11,1],[2,20,17,8,9,10,11,1]])

private def row30 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(13,1),(14,4),(14,12),(15,7),(16,13),(17,8),(18,17),(19,12),(20,2)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 15 [5,6,7,15],.previous 0,.previous 0,.previous 29,.previous 0,.previous 0]⟩,
   [[5,6,7,8,9,10,11,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,1],[2,3,5,6,7,8,9,10,11,1],[],[],[],[2,3,4,5,7,8,9,10,11,1],[2,3,4,5,8,9,10,11,1],[2,3,4,5,9,10,11,1],[2,3,4,5,10,11,1],[2,3,4,5,11,1],route1,[2,3,4,5,13,1],[12,14,5,6,7,8,9,10,11,1],[],route11,route8,[],route18,[2,20,5,6,7,8,9,10,11,1]])

private def row31 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges1 ++ [(16,13),(17,8),(18,17),(19,12),(20,2)]),12,[0,19],[.previous 0,.previous 0,.copy 28 route0,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 30,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 12 20 [12,0,2,20]]⟩,
   [[],[12,1],[],[],route2,route1,route5,route9,route19,[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,7,8,9,10,11,1],[12,16,13,1],route14,[12,18,17,8,9,10,11,1],[],[]])

private def row32 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges1 ++ [(16,13),(17,8),(18,17),(19,12)]),2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 28 route0,.previous 0,.ring 2 14 [2,3,4,14],.previous 0,.previous 0,.previous 0,.previous 0,.ring 2 19 [2,0,12,19],.previous 31]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,11,1],[2,5,6,7,8,9,10,11,1],[2,6,7,8,9,10,11,1],[2,7,8,9,10,11,1],[2,8,9,10,11,1],[2,9,10,11,1],[2,10,11,1],[2,11,1],[],[2,13,1],[],[2,15,7,8,9,10,11,1],[2,16,13,1],[2,17,8,9,10,11,1],[2,18,17,8,9,10,11,1],[],[]])

private def row33 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges1 ++ [(16,13),(17,8),(18,17)]),12,[0,14],[.previous 0,.previous 0,.previous 28,.ring 12 3 [12,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 32]⟩,
   [[],[12,1],[],[],route2,route1,route5,route9,route19,[12,9,10,11,1],[12,10,11,1],[12,11,1],[],[12,13,1],[],[12,15,7,8,9,10,11,1],[12,16,13,1],route14,[12,18,17,8,9,10,11,1],[]])

private def row34 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges1 ++ [(16,13),(17,8)]),17,[8,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 6 [17,8,7,6],.copy 17 route7,.previous 0,.previous 0,.ring 17 10 [17,8,9,10],.previous 0,.previous 0,.previous 0,.previous 0,.ring 17 15 [17,8,7,15],.ring 17 16 [17,8,9,10,11,1,13,16],.previous 0,.previous 33]⟩,
   [[17,8,9,10,11,1],[2,3,4,5,6,7,8,17,1],[2,17,8,9,10,11,1],[2,3,17,8,9,10,11,1],[2,3,4,17,8,9,10,11,1],route8,[],[],[],[],[],[2,3,4,5,6,7,8,17,11,1],route14,[2,3,4,5,6,7,8,17,13,1],[2,3,4,14,17,8,9,10,11,1],[],[],[],[]])

private def row35 : SearchRow × List (List ℕ) :=
  (⟨17,(pathEdges1 ++ [(16,13)]),8,[7,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 17,.previous 0,.previous 34]⟩,
   [[8,9,10,11,1],[2,3,4,5,6,7,8,1],[2,8,9,10,11,1],[2,3,8,9,10,11,1],[2,3,4,8,9,10,11,1],[2,3,4,5,8,9,10,11,1],[2,3,4,5,6,8,9,10,11,1],[],[],[],[2,3,4,5,6,7,8,10,11,1],[2,3,4,5,6,7,8,11,1],route19,route10,[2,3,4,14,8,9,10,11,1],[],route4,[]])

private def row36 : SearchRow × List (List ℕ) :=
  (⟨16,pathEdges1,13,[1,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 10 [13,1,11,10],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 35]⟩,
   [[13,1],[],[2,13,1],[2,3,13,1],[2,3,4,13,1],[2,3,4,5,13,1],[2,3,4,5,6,13,1],route17,route10,route13,[],[],[12,13,1],[],[2,3,4,14,13,1],route6,[]])

private def row37 : SearchRow × List (List ℕ) :=
  (⟨15,(pathEdges0 ++ [(13,1),(14,4)]),7,[6,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 36]⟩,
   [[7,8,9,10,11,1],[2,3,4,5,6,7,1],[2,7,8,9,10,11,1],[2,3,7,8,9,10,11,1],[2,3,4,7,8,9,10,11,1],[2,3,4,5,7,8,9,10,11,1],[],[],[],[2,3,4,5,6,7,9,10,11,1],[2,3,4,5,6,7,10,11,1],[2,3,4,5,6,7,11,1],route9,route17,[2,3,4,14,7,8,9,10,11,1],[]])

private def row38 : SearchRow × List (List ℕ) :=
  (⟨14,(pathEdges0 ++ [(13,1)]),4,[3,5],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 37]⟩,
   [[4,5,6,7,8,9,10,11,1],[2,3,4,1],[2,4,5,6,7,8,9,10,11,1],[],[],[],[2,3,4,6,7,8,9,10,11,1],[2,3,4,7,8,9,10,11,1],[2,3,4,8,9,10,11,1],[2,3,4,9,10,11,1],[2,3,4,10,11,1],[2,3,4,11,1],route2,[2,3,4,13,1],[]])

private def row39 : SearchRow × List (List ℕ) :=
  (⟨13,pathEdges0,1,[11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 38]⟩,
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

private abbrev rowHolds (i : ℕ) := guardedRowValid db guard 21 i = true

private abbrev ValidRange (start size : ℕ) := ∀ j : Fin size, rowHolds (start+j.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch4 : ValidRange 0 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch5 : ValidRange 2 3 :=
  by decide +kernel

private theorem batch3 : ValidRange 0 5 :=
  join (P := rowHolds) (offset := 0) (left := 2) (right := 3) batch4 batch5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch7 : ValidRange 5 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch8 : ValidRange 7 3 :=
  by decide +kernel

private theorem batch6 : ValidRange 5 5 :=
  join (P := rowHolds) (offset := 5) (left := 2) (right := 3) batch7 batch8

private theorem batch2 : ValidRange 0 10 :=
  join (P := rowHolds) (offset := 0) (left := 5) (right := 5) batch3 batch6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch11 : ValidRange 10 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch12 : ValidRange 12 3 :=
  by decide +kernel

private theorem batch10 : ValidRange 10 5 :=
  join (P := rowHolds) (offset := 10) (left := 2) (right := 3) batch11 batch12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch14 : ValidRange 15 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch15 : ValidRange 17 3 :=
  by decide +kernel

private theorem batch13 : ValidRange 15 5 :=
  join (P := rowHolds) (offset := 15) (left := 2) (right := 3) batch14 batch15

private theorem batch9 : ValidRange 10 10 :=
  join (P := rowHolds) (offset := 10) (left := 5) (right := 5) batch10 batch13

private theorem batch1 : ValidRange 0 20 :=
  join (P := rowHolds) (offset := 0) (left := 10) (right := 10) batch2 batch9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch19 : ValidRange 20 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch20 : ValidRange 22 3 :=
  by decide +kernel

private theorem batch18 : ValidRange 20 5 :=
  join (P := rowHolds) (offset := 20) (left := 2) (right := 3) batch19 batch20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch22 : ValidRange 25 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch23 : ValidRange 27 3 :=
  by decide +kernel

private theorem batch21 : ValidRange 25 5 :=
  join (P := rowHolds) (offset := 25) (left := 2) (right := 3) batch22 batch23

private theorem batch17 : ValidRange 20 10 :=
  join (P := rowHolds) (offset := 20) (left := 5) (right := 5) batch18 batch21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch26 : ValidRange 30 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch27 : ValidRange 32 3 :=
  by decide +kernel

private theorem batch25 : ValidRange 30 5 :=
  join (P := rowHolds) (offset := 30) (left := 2) (right := 3) batch26 batch27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch29 : ValidRange 35 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch30 : ValidRange 38 3 :=
  by decide +kernel

private theorem batch28 : ValidRange 35 6 :=
  join (P := rowHolds) (offset := 35) (left := 3) (right := 3) batch29 batch30

private theorem batch24 : ValidRange 30 11 :=
  join (P := rowHolds) (offset := 30) (left := 5) (right := 6) batch25 batch28

private theorem batch16 : ValidRange 20 21 :=
  join (P := rowHolds) (offset := 20) (left := 10) (right := 11) batch17 batch24

private theorem batch0 : ValidRange 0 41 :=
  join (P := rowHolds) (offset := 0) (left := 20) (right := 21) batch1 batch16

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

end W402.Distance11

namespace W402.Distance12

open SimpleGraph

private def route0 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

private def route1 : List ℕ := [2,3,4,5,6,7,8,9,14,1]

private def route2 : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]

private def route3 : List ℕ := [2,3,4,5,6,9,10,11,12,1]

private def route4 : List ℕ := [13,6,7,8,9,10,11,12,1]

private def route5 : List ℕ := [2,3,4,5,6,8,9,10,11,12,1]

private def route6 : List ℕ := [2,3,4,5,6,7,8,9,10,14,1]

private def route7 : List ℕ := [13,5,6,7,8,9,10,11,12,1]

private def route8 : List ℕ := [2,3,6,7,8,9,10,11,12,1]

private def route9 : List ℕ := [2,3,4,5,6,7,8,14,1]

private def route10 : List ℕ := [2,3,4,5,9,10,11,12,1]

private def route11 : List ℕ := [13,4,5,6,7,8,9,10,11,12,1]

private def route12 : List ℕ := [2,3,4,5,6,7,9,10,11,12,1]

private def route13 : List ℕ := [2,3,4,6,7,8,9,10,11,12,1]

private def route14 : List ℕ := [2,3,5,6,7,8,9,10,11,12,1]

private def route15 : List ℕ := [2,3,4,5,6,14,1]

private def route16 : List ℕ := [2,3,4,5,6,7,8,9,11,12,1]

private def pathEdges0 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,1),(12,11),(13,0)]

private def row0 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(12,1),(12,11),(13,0),(14,1),(15,3),(16,7),(17,9),(18,5),(19,13),(20,18)],14,[1,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 11 [14,1,12,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[14,1],[],[2,14,1],[2,3,14,1],[2,3,4,14,1],[2,3,4,5,14,1],route15,[2,3,4,5,6,7,14,1],route9,route1,route6,[],[],[13,14,1],[],[2,3,15,14,1],[2,3,4,5,6,7,16,14,1],[2,3,4,5,6,7,8,9,17,14,1],[2,3,4,5,18,14,1],[13,19,14,1],[2,3,4,5,18,20,14,1]])

private def row1 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,1),(15,3),(16,7),(18,5),(19,13),(20,18)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 16 [9,8,7,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[9,10,11,12,1],[2,3,4,5,6,7,8,9,1],[2,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,4,9,10,11,12,1],route10,route3,route12,[],[],[],route16,[2,3,4,5,6,7,8,9,12,1],[13,9,10,11,12,1],route1,[2,3,15,9,10,11,12,1],[],[],[2,3,4,5,18,9,10,11,12,1],[13,19,9,10,11,12,1],[2,3,4,5,18,20,9,10,11,12,1]])

private def row2 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,1),(15,3),(15,4),(16,7),(17,10),(18,5),(18,6),(19,13)]),18,[5,6],[.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 4 [18,6,5,4],.previous 0,.previous 0,.ring 18 7 [18,5,6,7],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 15 [18,5,4,15],.ring 18 16 [18,6,7,16],.previous 0,.previous 0,.previous 0,.previous 1]⟩,
   [[18,6,7,8,9,10,11,12,1],[2,3,4,5,18,1],[2,18,6,7,8,9,10,11,12,1],[2,3,18,6,7,8,9,10,11,12,1],[],[],[],[],[2,3,4,5,18,8,9,10,11,12,1],[2,3,4,5,18,9,10,11,12,1],[2,3,4,5,18,10,11,12,1],[2,3,4,5,18,11,12,1],[2,3,4,5,18,12,1],[13,18,6,7,8,9,10,11,12,1],[2,3,4,5,18,14,1],[],[],[2,3,4,5,18,17,10,11,12,1],[],[13,19,18,6,7,8,9,10,11,12,1],[]])

private def row3 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,1),(15,3),(15,4),(16,7),(16,8),(17,10),(18,5),(19,13),(20,6)]),18,[4,5],[.previous 0,.previous 0,.previous 0,.ring 18 3 [18,5,4,3],.previous 0,.previous 0,.copy 2 route2,.copy 1 [0,1,2,3,4,5,18,7,8,9,10,11,12,13,14,15,16,17,6,19,20],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 15 [18,5,4,15],.copy 1 [0,1,2,3,4,5,18,16,8,9,10,11,12,13,14,15,7,17,6,19,20],.previous 0,.previous 0,.ring 18 19 [18,5,4,3,2,0,13,19],.previous 1]⟩,
   [[18,5,6,7,8,9,10,11,12,1],[2,3,4,5,18,1],[2,18,5,6,7,8,9,10,11,12,1],[],[],[],[],[],[2,3,4,5,18,8,9,10,11,12,1],[2,3,4,5,18,9,10,11,12,1],[2,3,4,5,18,10,11,12,1],[2,3,4,5,18,11,12,1],[2,3,4,5,18,12,1],[13,18,5,6,7,8,9,10,11,12,1],[2,3,4,5,18,14,1],[],[],[2,3,4,5,18,17,10,11,12,1],[],[],[]])

private def row4 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,1),(15,3),(15,4),(16,7),(16,8),(17,10),(18,5),(19,13)]),6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 16 [6,7,8,16],.previous 0,.previous 2,.previous 0,.previous 3]⟩,
   [[6,7,8,9,10,11,12,1],[2,3,4,5,6,1],[2,6,7,8,9,10,11,12,1],route8,route13,[],[],[],route5,route3,[2,3,4,5,6,10,11,12,1],[2,3,4,5,6,11,12,1],[2,3,4,5,6,12,1],route4,route15,[2,3,15,6,7,8,9,10,11,12,1],[],[2,3,4,5,6,17,10,11,12,1],[],[13,19,6,7,8,9,10,11,12,1],[]])

private def row5 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,1),(15,3),(15,4),(16,6),(16,7),(17,10),(18,5),(19,13),(20,8)]),16,[6,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 5 [16,7,6,5],.previous 0,.previous 0,.copy 4 route2,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 16 18 [16,6,5,18],.previous 0,.ring 16 20 [16,7,8,20]]⟩,
   [[16,7,8,9,10,11,12,1],[2,3,4,5,6,16,1],[2,16,7,8,9,10,11,12,1],[2,3,16,7,8,9,10,11,12,1],[2,3,4,16,7,8,9,10,11,12,1],[],[],[],[],[2,3,4,5,6,16,9,10,11,12,1],[2,3,4,5,6,16,10,11,12,1],[2,3,4,5,6,16,11,12,1],[2,3,4,5,6,16,12,1],[13,16,7,8,9,10,11,12,1],[2,3,4,5,6,16,14,1],[2,3,15,16,7,8,9,10,11,12,1],[],[2,3,4,5,6,16,17,10,11,12,1],[],[13,19,16,7,8,9,10,11,12,1],[]])

private def row6 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,1),(15,3),(15,4),(16,7),(17,10),(18,5),(19,13),(20,8)]),6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 5,.previous 0,.copy 2 route2,.previous 0,.ring 6 20 [6,7,8,20]]⟩,
   [[6,7,8,9,10,11,12,1],[2,3,4,5,6,1],[2,6,7,8,9,10,11,12,1],route8,route13,[],[],[],route5,route3,[2,3,4,5,6,10,11,12,1],[2,3,4,5,6,11,12,1],[2,3,4,5,6,12,1],route4,route15,[2,3,15,6,7,8,9,10,11,12,1],[],[2,3,4,5,6,17,10,11,12,1],[],[13,19,6,7,8,9,10,11,12,1],[]])

private def row7 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,1),(15,3),(15,4),(16,7),(17,10),(18,5),(19,13)]),8,[7,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 4,.ring 8 17 [8,9,10,17],.previous 0,.previous 0,.previous 6]⟩,
   [[8,9,10,11,12,1],[2,3,4,5,6,7,8,1],[2,8,9,10,11,12,1],[2,3,8,9,10,11,12,1],[2,3,4,8,9,10,11,12,1],[2,3,4,5,8,9,10,11,12,1],route5,[],[],[],[2,3,4,5,6,7,8,10,11,12,1],[2,3,4,5,6,7,8,11,12,1],[2,3,4,5,6,7,8,12,1],[13,8,9,10,11,12,1],route9,[2,3,15,8,9,10,11,12,1],[],[],[2,3,4,5,18,8,9,10,11,12,1],[13,19,8,9,10,11,12,1],[]])

private def row8 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges0 ++ [(13,2),(14,1),(15,3),(15,4),(16,7),(17,10),(18,5)]),13,[0,2],[.previous 0,.previous 0,.previous 0,.ring 13 3 [13,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 15 [13,2,3,15],.previous 0,.previous 0,.previous 0,.previous 7]⟩,
   [[],[13,1],[],[],route11,route7,route4,[13,7,8,9,10,11,12,1],[13,8,9,10,11,12,1],[13,9,10,11,12,1],[13,10,11,12,1],[13,11,12,1],[13,12,1],[],[13,14,1],[],[13,16,7,8,9,10,11,12,1],[13,17,10,11,12,1],[13,18,5,6,7,8,9,10,11,12,1],[]])

private def row9 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges0 ++ [(13,2),(14,1),(15,3),(15,4),(16,7),(17,10)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 15 [5,4,3,15],.ring 5 16 [5,6,7,16],.previous 0,.previous 8]⟩,
   [[5,6,7,8,9,10,11,12,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,12,1],route14,[],[],[],[2,3,4,5,7,8,9,10,11,12,1],[2,3,4,5,8,9,10,11,12,1],route10,[2,3,4,5,10,11,12,1],[2,3,4,5,11,12,1],[2,3,4,5,12,1],route7,[2,3,4,5,14,1],[],[],[2,3,4,5,17,10,11,12,1],[]])

private def row10 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,1),(14,12),(15,4),(16,7),(17,9),(18,3),(19,18),(20,14)]),11,[10,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 11 14 [11,12,1,14],.previous 0,.previous 0,.ring 11 17 [11,10,9,17],.previous 0,.previous 0,.ring 11 20 [11,12,14,20]]⟩,
   [[11,12,1],[2,3,4,5,6,7,8,9,10,11,1],[2,11,12,1],[2,3,11,12,1],[2,3,4,11,12,1],[2,3,4,5,11,12,1],[2,3,4,5,6,11,12,1],[2,3,4,5,6,7,11,12,1],[2,3,4,5,6,7,8,11,12,1],route16,[],[],[],[13,11,12,1],[],[2,3,4,15,11,12,1],[2,3,4,5,6,7,16,11,12,1],[],[2,3,18,11,12,1],[2,3,18,19,11,12,1],[]])

private def row11 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,1),(14,12),(15,4),(16,7),(17,9),(18,3),(19,18)]),14,[1,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 11 [14,1,12,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 10]⟩,
   [[14,1],[],[2,14,1],[2,3,14,1],[2,3,4,14,1],[2,3,4,5,14,1],route15,[2,3,4,5,6,7,14,1],route9,route1,route6,[],[],[13,14,1],[],[2,3,4,15,14,1],[2,3,4,5,6,7,16,14,1],[2,3,4,5,6,7,8,9,17,14,1],[2,3,18,14,1],[2,3,18,19,14,1],[]])

private def row12 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,1),(14,12),(15,4),(16,7),(18,3),(19,18)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 16 [9,8,7,16],.previous 11,.previous 0,.previous 0,.copy 11 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,18,19]]⟩,
   [[9,10,11,12,1],[2,3,4,5,6,7,8,9,1],[2,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,4,9,10,11,12,1],route10,route3,route12,[],[],[],route16,[2,3,4,5,6,7,8,9,12,1],[13,9,10,11,12,1],route1,[2,3,4,15,9,10,11,12,1],[],[],[2,3,18,9,10,11,12,1],[2,3,18,19,9,10,11,12,1],[]])

private def row13 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges0 ++ [(13,2),(14,1),(14,12),(15,4),(16,7),(17,10),(18,3)]),18,[2,3],[.ring 18 0 [18,3,2,0],.previous 0,.previous 0,.previous 0,.copy 9 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,18,16,17],.ring 18 5 [18,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 18 13 [18,3,2,13],.previous 0,.ring 18 15 [18,3,4,15],.previous 0,.previous 0,.previous 0,.previous 12]⟩,
   [[],[2,3,18,1],[],[],[],[],[2,3,18,6,7,8,9,10,11,12,1],[2,3,18,7,8,9,10,11,12,1],[2,3,18,8,9,10,11,12,1],[2,3,18,9,10,11,12,1],[2,3,18,10,11,12,1],[2,3,18,11,12,1],[2,3,18,12,1],[],[2,3,18,14,1],[],[2,3,18,16,7,8,9,10,11,12,1],[2,3,18,17,10,11,12,1],[],[]])

private def row14 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges0 ++ [(13,2),(14,1),(14,12),(15,4),(16,7),(17,10)]),3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 13 [3,2,0,13],.previous 0,.previous 9,.previous 0,.previous 0,.previous 13]⟩,
   [[3,4,5,6,7,8,9,10,11,12,1],[2,3,1],[],[],[],route14,route8,[2,3,7,8,9,10,11,12,1],[2,3,8,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,10,11,12,1],[2,3,11,12,1],[2,3,12,1],[],[2,3,14,1],[],[2,3,16,7,8,9,10,11,12,1],[2,3,17,10,11,12,1],[]])

private def row15 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(13,2),(14,1),(15,4),(16,7),(17,10),(18,14),(19,3),(20,12)]),19,[2,3],[.ring 19 0 [19,3,2,0],.previous 0,.previous 0,.previous 0,.copy 9 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,19,16,17],.ring 19 5 [19,3,4,5],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 19 13 [19,3,2,13],.previous 0,.ring 19 15 [19,3,4,15],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[2,3,19,1],[],[],[],[],[2,3,19,6,7,8,9,10,11,12,1],[2,3,19,7,8,9,10,11,12,1],[2,3,19,8,9,10,11,12,1],[2,3,19,9,10,11,12,1],[2,3,19,10,11,12,1],[2,3,19,11,12,1],[2,3,19,12,1],[],[2,3,19,14,1],[],[2,3,19,16,7,8,9,10,11,12,1],[2,3,19,17,10,11,12,1],[2,3,19,18,14,1],[],[2,3,19,20,12,1]])

private def row16 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(13,2),(14,1),(15,4),(16,7),(17,10),(18,14),(19,3)]),12,[1,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 14 route0,.previous 0,.previous 0,.ring 12 17 [12,11,10,17],.ring 12 18 [12,1,14,18],.previous 0,.previous 15]⟩,
   [[12,1],[],[2,12,1],[2,3,12,1],[2,3,4,12,1],[2,3,4,5,12,1],[2,3,4,5,6,12,1],[2,3,4,5,6,7,12,1],[2,3,4,5,6,7,8,12,1],[2,3,4,5,6,7,8,9,12,1],[2,3,4,5,6,7,8,9,10,12,1],[],[],[13,12,1],[],[2,3,4,15,12,1],[2,3,4,5,6,7,16,12,1],[],[],[2,3,19,12,1],[]])

private def row17 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges0 ++ [(13,2),(14,1),(15,4),(16,7),(17,10),(18,14)]),3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 13 [3,2,0,13],.previous 0,.copy 9 route0,.previous 0,.previous 0,.previous 0,.previous 16]⟩,
   [[3,4,5,6,7,8,9,10,11,12,1],[2,3,1],[],[],[],route14,route8,[2,3,7,8,9,10,11,12,1],[2,3,8,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,10,11,12,1],[2,3,11,12,1],[2,3,12,1],[],[2,3,14,1],[],[2,3,16,7,8,9,10,11,12,1],[2,3,17,10,11,12,1],[2,3,18,14,1],[]])

private def row18 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges0 ++ [(13,2),(14,1),(15,4),(16,7),(17,10)]),14,[1,17],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 11 [14,1,12,11],.previous 14,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 17]⟩,
   [[14,1],[],[2,14,1],[2,3,14,1],[2,3,4,14,1],[2,3,4,5,14,1],route15,[2,3,4,5,6,7,14,1],route9,route1,route6,[],[],[13,14,1],[],[2,3,4,15,14,1],[2,3,4,5,6,7,16,14,1],[],[]])

private def row19 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,1),(15,4),(16,6),(17,10),(18,13),(19,2),(20,13)]),8,[7,9],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 8 16 [8,7,6,16],.ring 8 17 [8,9,10,17],.previous 0,.previous 0,.previous 0]⟩,
   [[8,9,10,11,12,1],[2,3,4,5,6,7,8,1],[2,8,9,10,11,12,1],[2,3,8,9,10,11,12,1],[2,3,4,8,9,10,11,12,1],[2,3,4,5,8,9,10,11,12,1],route5,[],[],[],[2,3,4,5,6,7,8,10,11,12,1],[2,3,4,5,6,7,8,11,12,1],[2,3,4,5,6,7,8,12,1],[13,8,9,10,11,12,1],route9,[2,3,4,15,8,9,10,11,12,1],[],[],[13,18,8,9,10,11,12,1],[2,19,8,9,10,11,12,1],[13,20,8,9,10,11,12,1]])

private def row20 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,1),(15,4),(17,10),(18,13),(19,2),(20,13)]),6,[5,7],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 6 15 [6,5,4,15],.previous 19,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[6,7,8,9,10,11,12,1],[2,3,4,5,6,1],[2,6,7,8,9,10,11,12,1],route8,route13,[],[],[],route5,route3,[2,3,4,5,6,10,11,12,1],[2,3,4,5,6,11,12,1],[2,3,4,5,6,12,1],route4,route15,[],[],[2,3,4,5,6,17,10,11,12,1],[13,18,6,7,8,9,10,11,12,1],[2,19,6,7,8,9,10,11,12,1],[13,20,6,7,8,9,10,11,12,1]])

private def row21 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,1),(15,4),(15,5),(16,7),(17,10),(18,13),(19,2)]),13,[0,18],[.previous 0,.previous 0,.copy 18 route0,.ring 13 3 [13,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 13 19 [13,0,2,19],.previous 20]⟩,
   [[],[13,1],[],[],route11,route7,route4,[13,7,8,9,10,11,12,1],[13,8,9,10,11,12,1],[13,9,10,11,12,1],[13,10,11,12,1],[13,11,12,1],[13,12,1],[],[13,14,1],[13,15,5,6,7,8,9,10,11,12,1],[13,16,7,8,9,10,11,12,1],[13,17,10,11,12,1],[],[],[]])

private def row22 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(12,1),(12,11),(13,0),(14,1),(15,4),(16,7),(17,9),(18,13),(19,2),(20,5)],14,[1,12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 11 [14,1,12,11],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[14,1],[],[2,14,1],[2,3,14,1],[2,3,4,14,1],[2,3,4,5,14,1],route15,[2,3,4,5,6,7,14,1],route9,route1,route6,[],[],[13,14,1],[],[2,3,4,15,14,1],[2,3,4,5,6,7,16,14,1],[2,3,4,5,6,7,8,9,17,14,1],[13,18,14,1],[2,19,14,1],[2,3,4,5,20,14,1]])

private def row23 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,1),(15,4),(16,7),(18,13),(19,2),(20,5)]),9,[8,10],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 9 16 [9,8,7,16],.previous 22,.previous 0,.previous 0,.previous 0]⟩,
   [[9,10,11,12,1],[2,3,4,5,6,7,8,9,1],[2,9,10,11,12,1],[2,3,9,10,11,12,1],[2,3,4,9,10,11,12,1],route10,route3,route12,[],[],[],route16,[2,3,4,5,6,7,8,9,12,1],[13,9,10,11,12,1],route1,[2,3,4,15,9,10,11,12,1],[],[],[13,18,9,10,11,12,1],[2,19,9,10,11,12,1],[2,3,4,5,20,9,10,11,12,1]])

private def row24 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,1),(15,4),(16,7),(17,10),(18,13),(19,2)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 21,.ring 5 16 [5,6,7,16],.previous 0,.previous 0,.previous 0,.previous 23]⟩,
   [[5,6,7,8,9,10,11,12,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,12,1],route14,[],[],[],[2,3,4,5,7,8,9,10,11,12,1],[2,3,4,5,8,9,10,11,12,1],route10,[2,3,4,5,10,11,12,1],[2,3,4,5,11,12,1],[2,3,4,5,12,1],route7,[2,3,4,5,14,1],[],[],[2,3,4,5,17,10,11,12,1],[13,18,5,6,7,8,9,10,11,12,1],[2,19,5,6,7,8,9,10,11,12,1],[]])

private def row25 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges0 ++ [(14,1),(15,4),(16,7),(17,10),(18,13)]),2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 18 route0,.previous 0,.ring 2 15 [2,3,4,15],.previous 0,.previous 0,.ring 2 18 [2,0,13,18],.previous 24]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,11,12,1],[2,5,6,7,8,9,10,11,12,1],[2,6,7,8,9,10,11,12,1],[2,7,8,9,10,11,12,1],[2,8,9,10,11,12,1],[2,9,10,11,12,1],[2,10,11,12,1],[2,11,12,1],[2,12,1],[],[2,14,1],[],[2,16,7,8,9,10,11,12,1],[2,17,10,11,12,1],[],[]])

private def row26 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges0 ++ [(14,1),(15,4),(16,7),(17,10)]),13,[0,15],[.previous 0,.previous 0,.previous 18,.ring 13 3 [13,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 25]⟩,
   [[],[13,1],[],[],route11,route7,route4,[13,7,8,9,10,11,12,1],[13,8,9,10,11,12,1],[13,9,10,11,12,1],[13,10,11,12,1],[13,11,12,1],[13,12,1],[],[13,14,1],[],[13,16,7,8,9,10,11,12,1],[13,17,10,11,12,1],[]])

private def row27 : SearchRow × List (List ℕ) :=
  (⟨17,(pathEdges0 ++ [(14,1),(15,4),(16,7)]),10,[9,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 26]⟩,
   [[10,11,12,1],[2,3,4,5,6,7,8,9,10,1],[2,10,11,12,1],[2,3,10,11,12,1],[2,3,4,10,11,12,1],[2,3,4,5,10,11,12,1],[2,3,4,5,6,10,11,12,1],[2,3,4,5,6,7,10,11,12,1],[2,3,4,5,6,7,8,10,11,12,1],[],[],[],[2,3,4,5,6,7,8,9,10,12,1],[13,10,11,12,1],route6,[2,3,4,15,10,11,12,1],[2,3,4,5,6,7,16,10,11,12,1],[]])

private def row28 : SearchRow × List (List ℕ) :=
  (⟨16,(pathEdges0 ++ [(14,1),(15,4)]),7,[6,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 27]⟩,
   [[7,8,9,10,11,12,1],[2,3,4,5,6,7,1],[2,7,8,9,10,11,12,1],[2,3,7,8,9,10,11,12,1],[2,3,4,7,8,9,10,11,12,1],[2,3,4,5,7,8,9,10,11,12,1],[],[],[],route12,[2,3,4,5,6,7,10,11,12,1],[2,3,4,5,6,7,11,12,1],[2,3,4,5,6,7,12,1],[13,7,8,9,10,11,12,1],[2,3,4,5,6,7,14,1],[2,3,4,15,7,8,9,10,11,12,1],[]])

private def row29 : SearchRow × List (List ℕ) :=
  (⟨15,(pathEdges0 ++ [(14,1)]),4,[3,5],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 28]⟩,
   [[4,5,6,7,8,9,10,11,12,1],[2,3,4,1],[2,4,5,6,7,8,9,10,11,12,1],[],[],[],route13,[2,3,4,7,8,9,10,11,12,1],[2,3,4,8,9,10,11,12,1],[2,3,4,9,10,11,12,1],[2,3,4,10,11,12,1],[2,3,4,11,12,1],[2,3,4,12,1],route11,[2,3,4,14,1],[]])

private def row30 : SearchRow × List (List ℕ) :=
  (⟨14,pathEdges0,1,[12],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 29]⟩,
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

private abbrev rowHolds (i : ℕ) := guardedRowValid db guard 21 i = true

private abbrev ValidRange (start size : ℕ) := ∀ j : Fin size, rowHolds (start+j.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch3 : ValidRange 0 4 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch4 : ValidRange 4 4 :=
  by decide +kernel

private theorem batch2 : ValidRange 0 8 :=
  join (P := rowHolds) (offset := 0) (left := 4) (right := 4) batch3 batch4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch6 : ValidRange 8 4 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch7 : ValidRange 12 4 :=
  by decide +kernel

private theorem batch5 : ValidRange 8 8 :=
  join (P := rowHolds) (offset := 8) (left := 4) (right := 4) batch6 batch7

private theorem batch1 : ValidRange 0 16 :=
  join (P := rowHolds) (offset := 0) (left := 8) (right := 8) batch2 batch5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch10 : ValidRange 16 4 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch11 : ValidRange 20 4 :=
  by decide +kernel

private theorem batch9 : ValidRange 16 8 :=
  join (P := rowHolds) (offset := 16) (left := 4) (right := 4) batch10 batch11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch13 : ValidRange 24 4 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch14 : ValidRange 28 4 :=
  by decide +kernel

private theorem batch12 : ValidRange 24 8 :=
  join (P := rowHolds) (offset := 24) (left := 4) (right := 4) batch13 batch14

private theorem batch8 : ValidRange 16 16 :=
  join (P := rowHolds) (offset := 16) (left := 8) (right := 8) batch9 batch12

private theorem batch0 : ValidRange 0 32 :=
  join (P := rowHolds) (offset := 0) (left := 16) (right := 16) batch1 batch8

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

end W402.Distance12

namespace W402.Distance13

open SimpleGraph

private def pathEdges0 : EdgeList := [(2,0),(3,2),(4,3),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12)]

private def row0 : SearchRow × List (List ℕ) :=
  (⟨21,[(2,0),(3,2),(5,4),(6,5),(7,6),(8,7),(9,8),(10,9),(11,10),(12,11),(13,1),(13,12),(14,0),(14,2),(15,1),(16,3),(17,7),(18,10),(19,15),(20,5)],14,[0,2],[.previous 0,.previous 0,.previous 0,.ring 14 3 [14,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 14 16 [14,2,3,16],.previous 0,.previous 0,.previous 0,.previous 0]⟩,
   [[],[14,1],[],[],[14,4,5,6,7,8,9,10,11,12,13,1],[14,5,6,7,8,9,10,11,12,13,1],[14,6,7,8,9,10,11,12,13,1],[14,7,8,9,10,11,12,13,1],[14,8,9,10,11,12,13,1],[14,9,10,11,12,13,1],[14,10,11,12,13,1],[14,11,12,13,1],[14,12,13,1],[14,13,1],[],[14,15,1],[],[14,17,7,8,9,10,11,12,13,1],[14,18,10,11,12,13,1],[14,19,15,1],[14,20,5,6,7,8,9,10,11,12,13,1]])

private def row1 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,0),(14,2),(15,1),(16,3),(17,7),(18,10),(19,15)]),5,[4,6],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 5 16 [5,4,3,16],.ring 5 17 [5,6,7,17],.previous 0,.previous 0,.previous 0]⟩,
   [[5,6,7,8,9,10,11,12,13,1],[2,3,4,5,1],[2,5,6,7,8,9,10,11,12,13,1],[2,3,5,6,7,8,9,10,11,12,13,1],[],[],[],[2,3,4,5,7,8,9,10,11,12,13,1],[2,3,4,5,8,9,10,11,12,13,1],[2,3,4,5,9,10,11,12,13,1],[2,3,4,5,10,11,12,13,1],[2,3,4,5,11,12,13,1],[2,3,4,5,12,13,1],[2,3,4,5,13,1],[14,5,6,7,8,9,10,11,12,13,1],[2,3,4,5,15,1],[],[],[2,3,4,5,18,10,11,12,13,1],[2,3,4,5,19,15,1],[]])

private def row2 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,0),(14,2),(15,1),(17,7),(18,10),(19,15)]),3,[2,4],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 3 14 [3,2,0,14],.previous 0,.previous 1,.previous 0,.previous 0,.previous 0,.copy 1 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,17,18,19]]⟩,
   [[3,4,5,6,7,8,9,10,11,12,13,1],[2,3,1],[],[],[],[2,3,5,6,7,8,9,10,11,12,13,1],[2,3,6,7,8,9,10,11,12,13,1],[2,3,7,8,9,10,11,12,13,1],[2,3,8,9,10,11,12,13,1],[2,3,9,10,11,12,13,1],[2,3,10,11,12,13,1],[2,3,11,12,13,1],[2,3,12,13,1],[2,3,13,1],[],[2,3,15,1],[],[2,3,17,7,8,9,10,11,12,13,1],[2,3,18,10,11,12,13,1],[2,3,19,15,1],[]])

private def row3 : SearchRow × List (List ℕ) :=
  (⟨21,(pathEdges0 ++ [(14,0),(15,1),(16,4),(17,7),(18,10),(19,15),(20,14)]),2,[0,3],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.copy 2 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],.previous 0,.ring 2 16 [2,3,4,16],.previous 0,.previous 0,.previous 0,.ring 2 20 [2,0,14,20]]⟩,
   [[],[2,1],[],[],[2,4,5,6,7,8,9,10,11,12,13,1],[2,5,6,7,8,9,10,11,12,13,1],[2,6,7,8,9,10,11,12,13,1],[2,7,8,9,10,11,12,13,1],[2,8,9,10,11,12,13,1],[2,9,10,11,12,13,1],[2,10,11,12,13,1],[2,11,12,13,1],[2,12,13,1],[2,13,1],[],[2,15,1],[],[2,17,7,8,9,10,11,12,13,1],[2,18,10,11,12,13,1],[2,19,15,1],[]])

private def row4 : SearchRow × List (List ℕ) :=
  (⟨20,(pathEdges0 ++ [(14,0),(15,1),(16,4),(17,7),(18,10),(19,15)]),14,[0,16],[.previous 0,.previous 0,.previous 2,.ring 14 3 [14,0,2,3],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 3]⟩,
   [[],[14,1],[],[],[14,4,5,6,7,8,9,10,11,12,13,1],[14,5,6,7,8,9,10,11,12,13,1],[14,6,7,8,9,10,11,12,13,1],[14,7,8,9,10,11,12,13,1],[14,8,9,10,11,12,13,1],[14,9,10,11,12,13,1],[14,10,11,12,13,1],[14,11,12,13,1],[14,12,13,1],[14,13,1],[],[14,15,1],[],[14,17,7,8,9,10,11,12,13,1],[14,18,10,11,12,13,1],[14,19,15,1],[]])

private def row5 : SearchRow × List (List ℕ) :=
  (⟨19,(pathEdges0 ++ [(14,0),(15,1),(16,4),(17,7),(18,10)]),15,[1,13],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.ring 15 12 [15,1,13,12],.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 4]⟩,
   [[15,1],[],[2,15,1],[2,3,15,1],[2,3,4,15,1],[2,3,4,5,15,1],[2,3,4,5,6,15,1],[2,3,4,5,6,7,15,1],[2,3,4,5,6,7,8,15,1],[2,3,4,5,6,7,8,9,15,1],[2,3,4,5,6,7,8,9,10,15,1],[2,3,4,5,6,7,8,9,10,11,15,1],[],[],[14,15,1],[],[2,3,4,16,15,1],[2,3,4,5,6,7,17,15,1],[2,3,4,5,6,7,8,9,10,18,15,1],[]])

private def row6 : SearchRow × List (List ℕ) :=
  (⟨18,(pathEdges0 ++ [(14,0),(15,1),(16,4),(17,7)]),10,[9,11],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 5]⟩,
   [[10,11,12,13,1],[2,3,4,5,6,7,8,9,10,1],[2,10,11,12,13,1],[2,3,10,11,12,13,1],[2,3,4,10,11,12,13,1],[2,3,4,5,10,11,12,13,1],[2,3,4,5,6,10,11,12,13,1],[2,3,4,5,6,7,10,11,12,13,1],[2,3,4,5,6,7,8,10,11,12,13,1],[],[],[],[2,3,4,5,6,7,8,9,10,12,13,1],[2,3,4,5,6,7,8,9,10,13,1],[14,10,11,12,13,1],[2,3,4,5,6,7,8,9,10,15,1],[2,3,4,16,10,11,12,13,1],[2,3,4,5,6,7,17,10,11,12,13,1],[]])

private def row7 : SearchRow × List (List ℕ) :=
  (⟨17,(pathEdges0 ++ [(14,0),(15,1),(16,4)]),7,[6,8],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 6]⟩,
   [[7,8,9,10,11,12,13,1],[2,3,4,5,6,7,1],[2,7,8,9,10,11,12,13,1],[2,3,7,8,9,10,11,12,13,1],[2,3,4,7,8,9,10,11,12,13,1],[2,3,4,5,7,8,9,10,11,12,13,1],[],[],[],[2,3,4,5,6,7,9,10,11,12,13,1],[2,3,4,5,6,7,10,11,12,13,1],[2,3,4,5,6,7,11,12,13,1],[2,3,4,5,6,7,12,13,1],[2,3,4,5,6,7,13,1],[14,7,8,9,10,11,12,13,1],[2,3,4,5,6,7,15,1],[2,3,4,16,7,8,9,10,11,12,13,1],[]])

private def row8 : SearchRow × List (List ℕ) :=
  (⟨16,(pathEdges0 ++ [(14,0),(15,1)]),4,[3,5],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 7]⟩,
   [[4,5,6,7,8,9,10,11,12,13,1],[2,3,4,1],[2,4,5,6,7,8,9,10,11,12,13,1],[],[],[],[2,3,4,6,7,8,9,10,11,12,13,1],[2,3,4,7,8,9,10,11,12,13,1],[2,3,4,8,9,10,11,12,13,1],[2,3,4,9,10,11,12,13,1],[2,3,4,10,11,12,13,1],[2,3,4,11,12,13,1],[2,3,4,12,13,1],[2,3,4,13,1],[14,4,5,6,7,8,9,10,11,12,13,1],[2,3,4,15,1],[]])

private def row9 : SearchRow × List (List ℕ) :=
  (⟨15,(pathEdges0 ++ [(14,0)]),1,[13],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 8]⟩,
   [[1],[],[2,1],[2,3,1],[2,3,4,1],[2,3,4,5,1],[2,3,4,5,6,1],[2,3,4,5,6,7,1],[2,3,4,5,6,7,8,1],[2,3,4,5,6,7,8,9,1],[2,3,4,5,6,7,8,9,10,1],[2,3,4,5,6,7,8,9,10,11,1],[2,3,4,5,6,7,8,9,10,11,12,1],[],[14,1],[]])

private def row10 : SearchRow × List (List ℕ) :=
  (⟨14,pathEdges0,0,[2],[.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 0,.previous 9]⟩,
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

private abbrev rowHolds (i : ℕ) := guardedRowValid db guard 21 i = true

private abbrev ValidRange (start size : ℕ) := ∀ j : Fin size, rowHolds (start+j.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch2 : ValidRange 0 2 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch3 : ValidRange 2 3 :=
  by decide +kernel

private theorem batch1 : ValidRange 0 5 :=
  join (P := rowHolds) (offset := 0) (left := 2) (right := 3) batch2 batch3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch5 : ValidRange 5 3 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem batch6 : ValidRange 8 3 :=
  by decide +kernel

private theorem batch4 : ValidRange 5 6 :=
  join (P := rowHolds) (offset := 5) (left := 3) (right := 3) batch5 batch6

private theorem batch0 : ValidRange 0 11 :=
  join (P := rowHolds) (offset := 0) (left := 5) (right := 6) batch1 batch4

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

end W402.Distance13

namespace W402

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

end W402

namespace Erdos64BoundedCycles.LocalDistance6

open SimpleGraph

private def rowDataPage (i : ℕ) : ℕ :=
  if i < 81 then
    if i < 40 then
      if i < 20 then
        if i < 10 then
          if i < 5 then
            if i < 2 then
              if i < 1 then
                0xd043d90cb0c5ce4d303e14fc8d630b808b60a429f91ac617011d006650d607ccca35b0484cda6b6d504e8e133096dca78000149049cf1c26633ad81dc63b26632d815318ec9994eb03ceea1ad80eea35b64a1cb02abbe9adb7c0c0004f107c0c0004e85e67546e25bd600002688000009b089e7546e676db0593cfeee7f773ad81ac2cdb8935b014c2cdb996d8270d42cdb99d6c19a16e24d6c0693e685b996cc1413e685b99d106ea6fc62403590ad537e3120345b4a642ad6075c0ad83aa6fc6a40d1428000754090f4354fe30220d0000101815b4a642ad6074c0a2dc3d0d53f8c28868020dc41ba8a925b87a1aa7f18511a0483725906e000048c13d16e1e86a9fc61c4d0000004f103745b87a1aa7f18917c450001597460f5b4a64287dac159d0ede3342b8742a0de302c77e3342b8742a0de3034740048fa62e1268025efa62e32d2a8096f7d3172996f7df66b9ccb7bf4a95ce740206e103727435a3403ee86849a7c4a000288ba307ada532147dac144550e8ebee868cbe250001497460f5b4a6428fb582920000149845cf5b4a6428fb58292291d7dd0d19d022e2bee8694b3003bae2bee869ce80e66506806c54d9848680a1153663234027e11536652680a895f8454d99cadc95f08b326011d6db021790bd15f08b33710a18b6db0106e20dcedf2be11666e21451d13eea03461aadc481a086ab7120d0540d56e243423e0d56e64680106e20dd952617c1aadd49ad9b0079b85f06ab772d9b03699b85f06ab773a0241bc83731485f0752e04766c041b8837270545217c1d488a28e8040dcc2f83fd5ddc9ad98ebb0be0feadc08b66ca5d85f07f56e0465d4ef349612500000003c4a461c22273c5e3935221f3d887345800019999b961c9b9b1c3b3452bb4ab8e8a8466331e0b45a4414ace1c361f88060311b90640000000eb5763ca54ae5f8a6cbbfde54b90ed91
              else
                0xd8141a082e113c220d6e02c74b828c0685781a0f06810dc0007220220dc10569c34242886e00038f01906e00008fc09c69284a3100048e0438ad95453400004f109040012281119600009a82da8ea9a9a23528c40012181000002660c9e35404ce42410004820446580002620d2474d604e8254a310004bc11cb3344658000278a410004b41119600009d0cf22b719600009a20000268800002560b4b29fc9b9d31284e8045629a1833d59acdb661b3d5813aca08f4b9a680000990803647eae04a788d049e3f57067400678c7d570a701097631f55c39d010b8a68036632e6b052632e6e80363528d25004a9ab4d0000027881caa9a84a54a00005674d816caa9a8cedb0192d9414cd4a74db07f56a126b5407d0bfab519600001497c06000292051040e42cfb7011d66dbb27072167db818b31b5b2d364e0e42cfb7051db6da983738390b3edc1c740837081b917124d190d009190b8926948d01190b8926949a01a964f3217124d396800002888f5e642c496808ecc0fbd7997cb5da5a0a3a02f321466a5a022d987eebccbe519a96828e820ddc0680960682c1a121570a61a11100044e042e9c51a11100044a04229a714d15000011181129e28a735497c0600029200002210200000a62a0a29cdd0011365812d9b02a3a89b2c19d004409284b40255d4408991534b751022645ce839478b3669a0000013a125698b6c09682a7895316d8332a62cf2c2995317aa529d011c1225b60cb01460912db0661ecb9a41a8fcc000bc3e2c24c2f6c3350b109b29223c3c4b00000cd55178e1d1d528d1ac956e0af78f0e9cb4ac9c786e94b8a482a2403024510909aaf225878547a645ca47452506c690d84
            else
              if i < 3 then
                0x2931930000524c148ebe6613a6084baf998cb6db6cc86ec41b904e4baf9994e809871468729cd0e69aa86c4370000f481106e4b2119a1c0952653c0000a486c4370000f381106e000014c6823343813a3621ba41b812c9a1c196db6db6e6d000ecc059c1b259343853a00837081b88cd7234652b719ae5da2e741b10dc0003f41106e43b447024d008d9ed11c1951b3da23833a1018a1a1b10dc0003d41106e420c51a1b303b1c19a686cc12dbc70604a74c000056743621b80007f0c83754cb78e0c19d9894f0000288c94b8c70614ec25bc76a34a7550d886f20dcde8ea1832d800005240e337a3a8614e86c62e34692c30e5b056396345258c0047408374b940d28506e0866971906800040605ae600080c08304334b8c86811400038b01915a010c086697391a00000970b5c30004b8400038901000024e08b846046d2e02269089800051155ae600086826b860009509cda001c380929c06b846046d2e062845ae36000a4b5c0c0014900008582000024c271000e1405ae06000a6269486b846046d2e0a3a0000424160000244271000e0c0489f476dbbc52d7300041c16015fa3b6dde39d0000004913880077c08cfa3ee4a52973680077408afd1f72529ce80000ed8101f784d0c8d00e2001d90223ef09a193580840c3ef09a296c052061f784d14e8000074c081f7ddb991a01307df76e64d010b0fbeedd4b6d7300042439b40039a047094b0fbeeddce878341e2b4c3428a000023a08c694a00002460840669a800009b08000090820388ad00001321004bc4dd80258c6813a0065166b1a808002720fd3ca6588ce802894d18199f516b63606317c4413a006651a061c1aa66126b601ceb0d533196c051d61aa6633a03ba86809fba8d019688dc49a180e119688dcca878f2b4038c840000005d3367202a7eba527a50336e352a1c608c87a9a308c4ac552111c54413e1d994ff97c80028581f5613d58fcf138d4da2c4480ed02000000018e02b475cdaa6a7193c6c68fab76ed91
              else
                if i < 4 then
                  0x6e53847c000288e851b93679282c85d362bea7b2f3e0f0ec3724dcf250590ba6c57d4f65e7c221d0536717282c85d362bea7b2f3e0f0b8e4d9c5ca0b2174eafa9ecbcf83c3b60dc84ec2fb001a20bcc00d106e42f105e600d21ba7c05306eb700d21bf3028000d9d004c1b9c068840a181a0b98342a0a986848510dc0003cd80441b8a0ad38d0000048e05ae18002470221b800079900c8370000241809cd0ab5c0c00144521000245021c59dd29e0000526536bb18002929880012181129e000051419642175509880012081129e000050c16e9e2a9212100025e085a73cdd04a129e00005386ab9e6b46daa0001d7402da27acf0139d29d3880015914f5eb3c0cca936bb8c001538136db15821a09d1b6a800075700b682613c04b6c000029329b5d8c001490000eaa017404c278099526d7718002a1026db6130821a196ea05722a888d4c400095086dcee4da484c40009308b6f3c813a1ae06000a22a8b05c9acda0300052436ce0b902743024efc812db0dc1b277e419d021ba41b8cf28d3600008a4080003a080545689e534d800022702650000e7e010000133044f2b42a030d3db86fc782611180005674000804f04edb6d8721ce413c33a540e6d000e6a01036cdaa2000052412c5973309d18134c99b586554c9984e9b015fbe9a6c1f6bf7d6d854c2edc4e80837081b91a51a0094694d00a6be0d096b5c06000aa2a9ac610800890adca6be0d19d88c210011c5ca6f718694ecc2308400451729b0bd1a53f0c000464e53696a34a742615734943458a000046206022a9048d00002520b5c180027c3ca01d90455229340a886e0001e180883725681d90455229525ae06000a4886e0001e080883700000a63403b208aa453a010dd20dc0764114c9e3961b30c0013c5ba51d90453278e740106e103703b208a6c69ca5087c84a6c6808e81cda001c1c0223b208ad733935530460f27c84a553018ab9afa0503189800170fef4ea78427888c2442e3edf88ef8f0f89cacc2bcdec544ea42aca6a2a45c71070e518523ea684aa9856544c5458744305b1eb2bc9e58ad0d0f7cb4d2b876d2a90d84
                else
                  0x1ae2990931b045160dae829653090979fffd9144d702b67c87e728bd3a24696790f9d4550e680b1d0608b28aebd721a18443f094a2f4e8311a308390fc2528bd3a1c4d018b0a0e43f094a2f4e8916d4850721f84a517a7448e8c82c837906e6068f2000f5c0427834790007aa025c2bc341140003d3010a15a31a000012e16b8a6424636097080007a20200001218119b29e00005115435c5321231b04a842570de2a536b8a642718d8292d714c84831b0524000012611ae2990906360a62d29f79ba0d714c848c6c12212a10cd35d0a19a6eb000004911232495ad80000252286492b74009e51a0295c2794d0d4000009b08429ed68844c000288825843c13b092c3fbd22a74c1070bd04f0cb30212f85e8278a7400a52b4d002c84a65096030e2589427400b28d04a360b29a000004f16b8a642431b04f126f0b6b5c5321218d826881ae12de0b09c02129ec852195808e81036418c2ca4d0024ac36418c2ce549586c831859ce813b650d03b651b196000099092b940003ec114568ef6da6c658000278800009e2000013a16b8a642431b04e840003e41000004cc10dee6c128cf00004d137b3080013619b8a642431b04d85492b7b9b0cc9435f73629d3602934d824d0cd9b1ba4d36196cda91ba4d3619d6c01b8b3c126830b7b8b3c32d80434b7b8bf48b9d00dc78b093418d8dee3c58cb65237b8f1633a01b281a048134d8483406609a6c24379408134d848d9400012a1019250269b19365000049845415328134d94a5000048848c272f0000a4838699409a6ce7409aa473a09a6ce5a0219239d0b4d808c304e39d0b4d818e810604d3632340a30c09a6ca4d6f50552c618134d9ca65eca14750fd800000077a51da628aeaa1e1ea226d849feb20f4000000011e11d532693370f11315a693fbd4f146e431b07c368685b0456301e8dc62332048000547062385e6064b4c118828478626c950d92
          else
            if i < 7 then
              if i < 6 then
                0x1a601a081f8ab885643241a26b1854968207e2ae21590c9078b199492d040fc55c42b21920f1d046f39e212afa364910d300e07eee215bd1920b11a00d381fbb8856f4648344d007d269c0fddc42b7a3241e2c145269c0fddc42b7a3241e3a082f181b8c034105e3037380d106e20dd6c3000fec07b05105e20bc606810ab798007f20220dc41bec2ae60d000021e0ad830010f056f3000fdc0641bc83700008640cc342020010d04116c58c5e28d08880042c1211c00025c308e00012906151af34d54202001090400002542000049c192c77812a484440020e0908e00012618470000928323963bc19d540364b0837832a4b5c532120c6c149012796106f0a7404943741bc296c03acf286e837873a088800428508e00012612d6be5a340000048864baf20934111000810908e00012c6432ebc865a02567865d7914d0e7865d791cc9f03800f6c062f81c007b6023e03001ed80c0400213080155403ae9968d16f3000f640641bc837b166b2834053d87001eb809d650d728343dd6d1a00002542d714c848c6c12a100ffb5824d00546a37fdac32a4d1f03800f3c053d94dcfd3f6018e81080151c02b29b9de6bf6018b6c35c1eca6e779afd80a3eca6e779afa8a071d000fe9e69a291a180d26e7e9ed68022686137c0e003c3014326e7e9ed68062db1b14ca19373f4f6b4051d5b06002070270a1037081bcc1a0b80c0040a060279e8c53700a661a0b80c00406060279e8c53500cc6aaca2280728c04f3ce4640205b33500001398cb00004c8632c00013e18c9ae29909cc6c13e101c65013cf39190f04b7c8ada56b8a642431b04e84095453632c00013618c9ae29909cc6c13610223aa6a120b16a1ca3013cfe7232642c5a86d74a30298484bcffffb2642316a1ca3013cfe723272c09fc9ba08bc53632c0001346326b8a642731b04d102a495e6a138f00009cc2716b8a6427b1b04e40a592bcdd6500719404f3ce4640418d5a29aa8000099081384870021c366ad354900929ab409d03967b4094b7659ed06742a35a69a02531da04bb1d31da0ce834941aa50dc77690486800011616b8a6424c6c11610c7769048d1838296279f391912160dae829653090979fffd91210303bb4824d1838296279f39191c5836ba0a594c2425e7fff647100f877690cb42f3766b5166c0000002f34b3282bacb22f999942bbe12d504a400015878ec6e84e690f27461d6dc9c5f0a791d4d255208dc947b2c19ce86e38c68c4949ec800037292cd6e862525242564e346d07b1ad0d92
              else
                0x1a8c98000298ea000009d82ca3b456f51a300005110fc8769bb631b0da0274db0e4a335b6635e24a302745425195f0c94f5497c06000292000005310000028434864a7ba0212c82625b6c05cac964133349c20012d04080ae09896821a582625a0233534b04cced8dd07335f033ad92b41f200101c07948102535b7c0c0004f1680800405017c0c0004e847ae602d6f400004d1683e40020180800009b0867cc0213b6d85b9e51a0233ad81d605a6b60611cac084b6c1483958109d002d8169a003d71b0212a35c6c084eb03e1b28d6c109bc6c24d6d956c9c8c9bc6c65b694f0000292d92b3c64de3653ad8247c8d84b6cc2c9e3e46c67418b2868106f22c83742ca340229603e85849a0000013e16597bed9a0cb6000013a1000012307465bdf6cd0a740abd4b7bedf226e628a4ff7904c118a79b1de41304740c2cbdf34d342963a4bdf34d3429d06f8aa9a0c9a6cc4cbdf15534296ccd497be2aa6853ac1fb6580848d6c1d6d9602326b6ca8d371d6d960252db4a780001491a5278eb6cb0139d6c1c64c2d960272db0169c3242dcc5da26a3ac0003e8520dc303710c5b41a03a5618b090d304d6b0c58c8d6c050eb5862ca4d1826b70eb5862ce5b60154db0aa5862c04740d45b40d0664c7a96320d020ddc548370f931ea5948684420011504245df263d4b391a2942d5fe91aa58089a300001361000022209abc75abfd2354b0317a000026420000478400000a2202eb57fa46a960a3982a05d6aff1946a960e3a303ad5fe9182008be85d6aff48c100c633ec934a993fc001c948aca4ccf640b0f148a8d8d98e9e6a00003c4cd592362951b08fa17b83705cb8000afe22366cfdbaf84f98b597b20537c062687886964468bacc91254ca886810d83
            else
              if i < 8 then
                0x69b086e000009a220dcb2d89ccdc4f395d8b62666c4b1818eb6ccde12eaa6e279c9adb083741c361553590c24352f3ffff92443f13dab627808b6d8c2a35f13dab627818e9822491eb341148d6a127649d668401135b043700001345b106ed2b69d92759a100c5b61b631e5b69d92759a10147430a69d9277eda100c4d0d86527649dfb6840516d86489451449dfb684051da850306810a2e61a000023e0ad818008f824c6810dc956f3000f640400020f0220df956f34086e0000278ad80600278ade6001eb80800041a0641b800009d0bea2ad801800ace925ea6e0332ce1a09d0106eb798007a20200010381906fabd65340c84b5b5b60708c92b04e8dc420011e125252d94d1b90400234319600009e2469d5b6b46e210008b0800009a249dd1b04e0c1c9e3e4d8675b48f6da68d8b8a8736096d9275439b0ce843735bcc003fa0420dc8c48a1a080ca481234040ca48126b043735bcc003ee0520dc957c20945e94008b42a09df082517a50063e0ef9f2128bd28051c03be104a2f526c147580d4be104a2f53b00c580da5be104a2f53b0147441bad830010906453c1a170180083820f1e28685c060020a0863c51a00002060ea2958218f34d6c5a8658ca043090d4bcfefff268b16a19651810c24352f3fbffc9a25b00c004d100001344990c7812c2d830010e15b00c004e42d806002642b35b218f067401686046824d030361811a196263f0c08d0ce8003326a24d00e0c8664d4cb148c8664d4ce80d250681d1dd2d0d309dd2d1acc11ced2093556c11271ced219525c67400014960a09c73b48675b0077c73b48a59ad9957477c73b48e76db6c727478453b48e746e0a6487f740da41400007ea028486f86f54834000084e0201055b7490df0deb90d000021280a614000047e059f7d48fe33a0c468106e00004a20745906eb27df523f8ce8512a62f8054c9278000000201012b0d4cfd1a457d39455c74896a360000742195c5129927bb379a919a18351595c4a9348a462893ca24a2315698aa190d4602b900006c5e384e465e7eca728e986ccce52b230d93
              else
                if i < 9 then
                  0x1ab41432052e60d000042b015b0600215808000102e014c37941052020010a4053051f588a340000950c2380004be0488800427018470000922023f3114d000024c2a800012e8120200109404000091e022b11522194e11f0000a4c2380004b6048880042301847000091a022eb626e800012c611c00025902211c000245809508f35b9400012440d7db509e04c2921c0083a0309c870020e80837e3c27833ba28171b08e00012b040b9a020dc000200c02b600c00531d445181b8d0a600012f81a200040080757401800a225e0e168800104c057401800a4b0d0e375b84700009182000048c110dcd441b98fcab708e000121040000908221be80000144641b9a13cedb06002068086f3172275b6d98debf3adb6ccfb2b72275aa05ba6ac0000292b600c005240e694f740fba9eb6031aadc262740a3c51bca617410c78126800009d0ad806002742628318218f0a5b7a6f519418c10c7873adb6d8e8ca08c118914008ecc39650435328e76b6006002b3a4837228230466c130476c30282304615509863ad9c8377011fb3c19346dc7c11d984f0e5b36c6845be13e4278008e818aa2c51a03e8b14dd40bb459a9d30000159d01f65b45813816306d160ceb01f49465812f40b3928cb067d00fb3cf0c6585303736c606e038e78632c39d20800100c048080041c14f651a11100082823e7b29ae511100081824fbedad80000294210df56f3000f36015441b92adcbebb04ec00001461041bade6001e6403b20df572fa3eb0cec0000142108375b00300159d5bcc003cb804a5f4aca19db6d6c1800830853d67001e540225f488728a746c2725f4fb619cbe9f6c53acd82e12cfb04b36c24e4b3ec33a1a164f283402d9e50d0b14a1ba3c1234000025208837000081c0d28303701ba3c1269a8000026c25786e8f0cb41773bc37478a693c00024608191bc37478a74063ade1826cf14a93c00025c23282bc304d9e39d35001bafcf192c36e054d813a40006b0cd9855fbd34ad1c38791936d1215709a64644cc440603a750498b47af89a8f082a44c4250ae5c66647ab2ce889b534916f2c74466e6a4e446d26aa70b880c46d0d84
                else
                  0x3600000a4830bcbeaa5a9b9d0d825f7b336a6e5b0df2575b196a608e8038396a62468080921cb5352686c41b920dc460921cb5372d1918290e0d4c11d8376460a4e848404740000fbc0470680930d0263473c60004cc1314181b8cd563260000a1092a94000009882f742007ce0261c22b9e18001498c9cf6c000a62e78600053100000518439e300027c2f0400f9404c4df09bb1930000511540000013a112384d464e7b6000525cf0c000a481cf18001361782007c202619518404e998366b4d6db055f73b409d366000004d10f1ded6cc39e30002721df15e09d00f0400f5c04e504a68250782007aa024cd05adb5854a49730104c943bc0433b31254df010ceb60328a5be8632d9829452df4319d041bad830010881885081b90e55c4834170180083c0c0493d18a688015d0e55c486817018008340c0493d18a67801a1cab891a39e300027a0e8a240dc606e03957126ab1939ed800142173c300028425b14e7ca30189277de8ca10b16a73e5180c493bef465084000013b05ee8400f0404f4f80e55ccb9e18001498c98000298800005312d8a94603124ee3d194c58b54a301892771e8ca6239e30002720bc1003fe04e6df09bb1939ed8001445cf0c000a222d8a73e5180c493bef4651162d4e7ca30189277de8ca22000009b8244709a8c98000292000014916c54a301892771e8ca4b16a94603124ee3d19491cf180013505e0801fb02352a30809d6a02315e6b400002888464c00014214650189271e8c8782e9ee3781323671bc19d30e78c0009d08cb96f025b374e4b96f0674047a8cd6aa03a7bec604c8d9f630667a7db1833a01e0801e70273825341283c1003ca04d9a0b58b546501892738f465658b54a301892738f46564000014c56c00c005674f7420078c0a9730104e812ce1608676012ce172b653a00382968209520a5a082740812836941d0304042434000116173d8001161081820212346414b189278f4644858e7c14b18927ef4644840c86080849a320a58c493c7a3238b1cf82963124fde8c8e2067060808cb6db9ec0008a2c73e0a58c493f7a32288d7ba1003f84f32ce0c10129db60782007d09c659c182fc139d083860808c86b60310e182023235b60b81fe3860809c9adb310a1fc718402022db631c4a287f1c6100818e90dc85eb618007f900f9028837105e6bd7d035394bd73618300005a1f90860382f8f08c330b848acae8a9c9a922819924a649298f44c321d8e0fc8f451fb43381aad7054b91295c66231a0944a4728cd85b200006a644a3870e18b87bcd0627a929aab2b0d94
        else
          if i < 15 then
            if i < 12 then
              if i < 11 then
                0x680ca2b56df8fa0694c916de80a09145dbdf1e80390c163b601228bb7be3fd00e43068e80d66852df8fa0694c9149259a33be3d0072182c740000fea010702800abf801293650680001fcc02000080500a60a002afa0049b286b9e600049e05e1520dc000114404606e0d946873c60004e869441ba8a000100201906e0d94d0aba6300026c330200133049810043f0176a236d525cf0c000a4ba63000264330200131049810043d01a6a236dd0e98c0009e33020013e1187443612c3362ed1d10d8cf68f99d3653a350f742007e3009626da689880009a2998486b967ff156b0020965316c25310001394cc2435cb3ff8ab48010a594c5b099c8851bcc2435cb3faff23d020061c5b093439e300026c2ca066855d3180013210ebbc5525cf0c000a4ba630002788a5de2e86e78c0009a2042ef35874c60004e44945bc04e82502794d13100013c41911a7b580000268e8242f8c3c139b02f2464f0ce800fcf69a6c02428f9e096c06ab147cf0ce80f0400f860139a536d1a38a0f0400f820134fb4ad8c9a000009a834a3dd0801efc02a33cb49994a6c0000ace80837d400020780c83711c67969353a01c718e3969373f4a31ce0d1304653600005674008e33c94726e700f71d24928e4dceca7800014455020dc00010140641b88c10db49a96db953000029214020080602aaec6086da4dceb6c0e31f91b69372d8c0b0c7c86b44c11d00390adb49993402530adb49a968ac54b4c2b6d26e611180005660ca48e65a68982325a576f69373a064c341c2906a334682518400245034a62ca426c6049a090200121818cb00004d8632c0001310636584d8c1973c1800159d106eaa41b89e584d8c29db6dcf0600055168313cb09aa8d1cf3c1800159d0279613471b39d8605b9e584d4c78e74088589a68232c000134572587102509c780004e69658710274944a3080048c1909a5ae0c9a000027880992c2696b8529a206c9e584d2d70e7a714d9b5770011d0406134b5c29343620dd54837128309a5ae1cadeafc756b9600000a8ccbca8a2ef29292f4b8ef07254ad3d12b1486a0e09c9c4696a064446c68a4c910d44786ec87f492886886c6e82ca602f05edd64f6eabe8c46ac9ec2b28c746cc90d84
              else
                0xd00001efe00e429c34e798001258158521b8106e5dc69cf30002490200004920486e085241bae681ab8abbdc540ddcf06000548497400011881181b827ee6d2400001430693ebcee8126a93503773c1800159d5400011581181b89cd5204ece7980012d041e0801ede009ce7d40413cf060005674a89cd5e7266734d9372a653600005674a8749cd1a43ca9d880ce68d21e5cecc0f742007b2802780e36c43ca9d015b74c9aa00400525713ba540c6740278d64095b3c6b20ce8d85416380109c048714d36e9180012c404b9439ad039ca1c09f30d08e0ce981ee8400f53004c68a35b011c182340935886e54906e938608d0659b28010014903f0ce1823429d660a70c10a3852c19cd820c10a3853a00003d1c015b030011b06c510e9e86872ae218008c82bb0e9e8d000002542b6030012a15c43001170683d8193326812040024c2a92cec60f6064d4a60800488653c0000a4ca7800014c65a7452808ce8120400258dcdd94046529e0000525767cdd9404a653600005586719070023421190300234320400252e89a2e08cb40b6060022c2a8b0380116120ca0212340b886002243098419404a4d0d90dcb80c0043e0420de004010d6015b8c98419404e5b4b1930832809cd2330e0046651987002321198300232b8cc38011954661c008cc6ced342a1f8418e81428c3422100088c0a623146844200110811162314d0e786000531d486e041b98eaa335cf0c000a220000144486fa241b9c6aa3027615060e0041e0446a992419d0437544837354a9a04b600001491b6f11aa54d0675b636152a1920cb6d9806d52a19214e8d90dc083731e68359cee2b400000144629ee6ec86e120dce50f7013aa847ae4d52000029236437629748cb8700292041ba6f3b9374d90dc241b987ef204b61a210fde419d64370106e766ca1a0048638d8c8d364370906e44b248638d9c9a15195cc24e523386c0454973c30002920000050868c24e523386c046c8d0cc5f812b0000000109ae20c241208a4a195ca198e5bca13a0000159229aa1412a89c2ab09e1fbd2bd0b6c4f948aecc401796e3a840748e4b39a2cbc4e90000b0787e704a7e8c4d4298647e62bea91f0d93
            else
              if i < 13 then
                0x186d86b1072134378642cbfda54061d0a6824009e3a8c4d0cb2190b2ff6950f134360b4413432c8642cbfda540216c01fb4104d0cb2190b2ff69501875b041ba9a09002788306ea426865170c8597fb4a80426b6083753412004d160c1bad09a1945c32165fed2a030b6d8c4376637a3e84d0ca2e190b2ff6957850eb6240dc04d0de190a2fb4a8589ba832860dc689a1bc32145f6950d16d8520000288e977cd1343786428bed2a1e3b1480000a4db3344d0de190a2fb4a8043ad9841bb0c1b904e89a1bc32145f6950f16cc20dd8cc1bd04e89a1bc32145f6950f1d6d820dc18371a2686f0db4a2fb4a878b636264c04d0de1b6945f6950f1d1ac01585f60dc6003586ea80143480096615003586ea801433800cc2a00d186f6d00a427617a6f87403410bda2006dac0098374d6f874068d701485ed10036d2004c1bddf784481a43721b90bd6c180086100e102c680a20bcb7bef09906e4280001fa600aa0a340a00285d0015945bdf78548680002370200007e880200008a602b60600229808000222c0200285b00131a2defbc2e468e78c00098822290dec55c0600216c0200008d40883780100421c015d0868eeeb82044d1cf180013e1000013e121b800009c82b6018009c82b80c0042c80400011981906f00200842802b104347775c1062d1574c60004e849810009b824c04011881657395104347775c10a3ae7830002b2e98c0009b0804ae52a20868eeeb821c7475060004c84a01000998250040116819d3000015c5d0505e0868eeeb821c7409d30000154794a0bc10d1ddd70448cd1006518cf04347775c1123484c70021340209810009d0cc040113818cdc21a3bbae0851d086ecab6018009b0ae0300109601483751a29a4cc2435d03ff8a11c0049810009908d5ff48d35b33090d740ffe2845001260400278800000a22f5d23409f742007dc802758338d0669098e00421804260400272ec9e340968e78c0009d0d288375c060021040200008d8320de0040106d0068914d1574c60004d842602008c824aefb449aa4b9e180014974c60004c842602008b82000014c68fb449ba3a6300027898706b1204b60c535835890669098e0041b8041301004441eca6240968ca0f742007d480260c49a6ab33090d740ffe2831001988000990b0474a0c9025498c9800029333090d740ffe282f0019880009e2c14d2832409d040dc30c0dc0f2832419614b1e5064853ad82a0c1c0082b00a0d9bc12742166a63cc2435d03ffff22b808722166a63cc2435d03ffff22b808e242cd4c798486ba07fffe45701081b81ac859a98f3090d740ffffc8ae0200008ae02303714c2a86cde39680001f3600800141280090628680260628d00c7820c093408375b0060028c2cab80c004108060040104d006c67820c194a6c0000aceaa17401800a109abbc719e0830a7617401800a6270e38cf041873b36ba00c005111c18633c1061cdd00600293d92633c1061ceca780001445573c300028424a0a82c700205c02633fd0c30a52a60000524dd40c000a621d998cff430c39d36246587e861872d818e70cb18448c808e830a33fd0f53472c3c1003e0401317c67f43a9a008c7c4de9a16a43300000000000758a6f71b3b5936a768e848a87826a468000160a45e37a0964ac8e46ee8d755be0fe5e62c800000025e82e559ef8e12fd5ce1fd72ab3554ca3146834046171964c8ca350b06511a200921f8db4ea1
              else
                if i < 14 then
                  0x1ad22e222740000131817c0600028c2ca00010c40441bb94c1ba6654a6c0000ace8903700000a50ea2f99b701b2aa893309d4ea6613b36fa0c0005240dcf835289d000eeb09112a2eb09113a000009a82f80c000508494a681200528694f957d06000298e952b193cefd060002888c1b21c89c1aa1c89d000deff3aa3dfe77405486e45ec37c5e8925792d9b043731baf9a0492bd9d6cd886e217986f8bd5a492bd96db610dc63776945a492be9d02287155938a68000013e114d048013e1000009a8381453812a6809002b220df400011d07552828a7067441b8c1b99414518194ec20dc183732828b55a19cfa62b052828ad39534a0a2ef172e7994189757e6408e9b041b8306eb29539a69b0000013471aecb3832cdb017ce6bb2ce14e80837000022c24aa734d0542a977ab3832a494d02400a49692ef5670a74050d7c6101296c38dc432508094e8161a1206e18de50a2bc554cd000013a100000266094d04801330400004f419e454d85f00c0005674a92aa25f26ea9a02400aca4b3a202678be018000ace925acd013b6c29cb38668199c8497dec09d1a94d048013c445954534182aa3aa6b194a8ea9ba6c20dc0c1bb42b14d0106e54306e5fab35b0000052441b8183715ff5813a02ff96212b99ffcb119dd41118a6809c00009a24b5519a9c00009cd2d5466e82314669a0c2a4b8c604b32925c6302740cb02d0680949d4b02321a0a4b24ea581391a1954d04801370441bb8a1837555a729a96040c4d1310001321542b66ab4e5352c0828a62000278800005254d02400a48a6cd569ca6a581051d131000134461e6ab4e5352c0838a546dfe46612bc0008eddf4c87d74c08e79412c80a069795234ad9acbc327ac21179da629a0a79e2f4373c122130a9644d59392c522c2545478c8525042967a446658466c7942f55ce50d83
                else
                  0x35b07155248a6b614a000026a0c922b5504aa55649b54dad04e92a7558273060dc2a741ce19c1bb557abb467556c106ec306e11a535d20000292c61f47472813ad8648639409660bdbc31a209d3ad845e64d35b02eaf326b60d4abcc9bac1920328d60e96510369adb18d54e881b5b6368000014458e44061386db03238f020633adb020dc0eb30612db6176eb30633ac0b9daa06126b0680c7daa0652db606a5063ed50339d090377857ca83645185106e00010681060dde7950d000045c1e500004420441b800041604183704c272246b5106e000047c10c1b884984e4c9ada6200026881f07a612613972da620002720a41e984984e5ceb602126dcdca934d836306d0496a632045b602a9cd05dcd4b808eb106e0c1b8ebf38246b00000238b1b3bafce1934ce300008a20c54ceebf38a59b8c0002321454ceebf38a75883760c1ba0429a1a60be304502469b074c608a0c9adb60a3a630450a5b6d80d91c74c608a1ce80c1b9558b4340635d558848d18195aeaac464d6cd87212daeaac4a5b36c1aa432daeaac4e74106e306e0328358170103686b6c0aeb040c246b6d99b848eb040c64d6ca8837060dc4b1d608194b6a04000524175b963ac10339d36604b1d6bd20ce59b01bbe50cb5ea4c6063a20dc41b8837081bc253e4480d0bbc929f2640d0102979253e4c834220a3df24a7ca90d02f2bdf24a7cb91a0d0ad1576c933c811340000135817c06000288aa00010e4049441b800022580b8a60dd4868abb6499e418a6902f80c000524000029200010dc04000029888375340900298800022480800005141306f421a2aed92679063a000021a80aaa68120051118a60dd0d1546be499e428a6a10175839b2000000000005f2589e4af994da8c9d2758a52af70001c2a202099991da21b3958b934b09ca8c00000002548ab86dc564da04a62c9c4796e1eb1c11cbc6221940ca341f1087e4b88595672d91
          else
            if i < 17 then
              if i < 16 then
                0x6800009f0b6106fa860dcf29ca25b6d04b18e5394cce9800026c34400013618d300004d85b061e466a63299418eb6daa639c0ee9ca654adb729e0000524c1bb403ba72a9d6d84a80ee9caa5b6cc1cb9501dd395ceb603bddca729935b60304d6ee5395cb5206e0505a5c6532811d6d998e8ca09400dd32811db3307ca380774e573a14d120044101481b820a70d1228216215531a0000093825342400938200004bc1000024f0333453424009282f80c000511554d4800f6c0441b800023b0225114c1bb469182f829a348014953409002920001ec80883753448011c8129a048014c54d02400a709837512217460001eb80883753448011b81653409002888c1bc0e72a9a12004b854d4800f5405818370bd9dba055206e4a32aad5665dd0041b8c1b89797580f9282d289d0041ba9a24008ac0860dca71ab60173331ee81158a34da9a9001e280841b8000225021837285629a600f86ff5812d80521bfd604e82231468da9a9001fd0220dc00011d044a306ed08c5346c0003f60441ba9a24008d8253412004f11837513474604b6a6a4007e40e883700004641000009a2306e2b0c1c60ce6db05bac3078b129d1b0837060dd443f49449ad81f0907e92996d8290907e9299d041e5cd1a007079734d00898f5c096c7c03000159d5352003d20441b800022425460dda254c7ae0cec0000f381106ea68900238b29a02400ac8c1bc0ca98fbe714ea40dc254c7e24aa760106e306e254c7ca2d2b9d06288371837019435b02f4206d1adb0151081b4d6d84a1154206129d30000154556cd0e5550818cec0003dc1106e0c1b944a981840ca76c072829a10329d6c0f386103196c0738f38610329d6c20dc306e2d06d0d6c0eb95a1848d6d82e5686126b6d56639c6b95a18cb6e53c0000a4b31c9ce6b95a194eb6c1570f2b43296db3074f5c3cad0ce744afe740d020dd70a60dd4abf9d0680000854080baaee4c868106fe280002130260dc9a2eabb9522cb30324f212880000000dc75808ce2768c72889cb08eba6f3fd513e5c2046e1a1f8b4d4270ea446a310e25589200016e86a6746e46525b999082b4845a627900000000197aba6aee23463275bc8a8a8d0faed94
              else
                0x680a7de6212d0ee27de6233b083753448011f81060dda1374f840cec64c00014c750a68120053879701be6b411a30000511470205f0131a3000052581fc17c0ce92aa6d88370306ed0b82f8095340900298a9a048014936c41b81837515d705f033a36c41b81837515c15c7032d821be3767570575c2fe745420dc29a090027424a60dde4905f012a4be0300014908370a6824009b080000531306f42482f809d00306e49053160cb63106ec5648298b0a740b514c868b5823e80883753448011381000009a260dc13d9284a932a96643716b04e56a2990d16b047b0153412004e44a4f64a33ad92a8a1a2b565535b000013c5f03000133041f0300013b05ac79975b00001347400004c4100000139054e784a2761206e138e0e4a675bd4094b2e9adbe06000268814aa4944b6c0b93caa494ceb6c1837308e4a24d6c06142392996c240dd8ae142392a9d010565d35b035120a4a25ad81b67241494ced810b3920a4aa7405cf2e9ac08d6ccd2896c06a69658c14d0a047408372e0a60dd61a0000115407214634245042aae68000009b82a5000013f06fb15eaa4a2326c0e400158601524becdf4c296b1e04e80ca696827032d686d0cfa9b9001e9c02529e5609d00d43ace39aa22db3e63809d8663b3baa8e0674054611c04b3613674611c0ce812c9a29a6d81ad6cd35b7a071da6809db106e0c1bb4476c35833a6d4d4800f260111441b800009382306f10ec534cada9a9001e4402000027c220dc0000494118370bdd9ad496fec09d36c2a45caea3d833b603465751ec29e525347b0a74d841b860dc5eaca04b5012f5650274da9a9001e0c0220dc00004b11837024c5a680779262128c6b7a6a8454eb60366551ad845045d712892782c93428925c001597bf40aca732532ea9436021246a68c7f431e805aae6e7e6a8e446a747242650000497afd5e6e2b54aba6c183a58dd13e062a737744886725498591e56624c770d82
            else
              if i < 18 then
                0x1a0e5cac51a3621b8306eb2a559a68d886fa8306e55a6b0253a600002b3a086e0000144432ab4d60ced8837386ef182ad3d8bf9d00206e0ad33818ca56d5a670329d04370000414126c51a29a09002742a58b4d9a69500001361364370306ed17dad812a6812005254d04801321364370306ea2bdf6b60ce86c86e060dd46f06b6c196f486e060dc3b7835b614ed8837386f3af05648083c23a321b80c1bb8c64b6049a303a4f192d832da37042f186f8be66ba326b17d3a0206e004a0d043710c7e408c86928228e155097c31f902723400004b121129169c28c25c308a8ad22d397184b861129169c28c24502ca127e33e404044d0000124400002542534240095080001218185049f8cf9010314a4844a45a70a30930a11515a45a72e30930c22522d3851848206712049f8cf901031d094a684801221f163e18fc81291a21129169c28c258a11515a45a72e3096308948b4e14612d0656f863f204e4d211515a45a72e30922a684801245b21b8183768296f8cf901011422522d385184a4000094b64370306ea37296f8cf901031d6c422522d3851849c1854ec633e4040446b9420c9d8c67c808189a000013a16c422522d3851848c1810c9d8c67c80828b473c180015c7521b894306e4e0864ec633e4041c74d886e060de40e2ec64ec633e404247621b8306e1b92ed23de901051db6e7830002b24371b306ef070491e93c0808e03a9c1247bf7d7820a3a32371178c37c5ee4314f7a4447844d1b2371178c37c5eaa314f7a44478c5b46e10bcc37c5e8aa8c53de9111e51d650404da408c8d04a00009108b57026d204a4d04a0000962b3ae04da409ca489a2a1475c0b52020230a38e782d480818e826a09b481291a1b21b81837688f504da409c9a1b21b8183751a8d505a901011681d16a8d505a901031d8cc1e96a8ff505a901051d190142a17281a0001e2e0094d4800f1700495cbb41a1f05106e522d25183a2c016a05306ea4eae5c2434000022e808837534480117404a45a4a3074480200008b30098374eae5c246853412004f204000116201c851dbab9719363260000a22a8e568aacbf6eae5ca51930000524000029200000294253409002942000014b06997edd5cb94e86529a048014619172ebf6eae5ce5a0154b257beddb97011a32af7dbb72e063a06db6f7dbb72e0631ba6f032d73ac69c066019763a2aa6a4007808024a20dd4d120044b01000009a40a9a048014281306ef07afdbab9739525f018000a4a9a9001ffc02000014c441ba9a24008920200001338153409002830260de80f5fb7572e73a29a9001ff402ab060dc3efb1eb72e022d820dd80000524a68240098c098371f7df63d6e5c0c7cf792e7ac25d8000000122529412ba11723a93bd0ac2a2f281cc6b168f4bb2666c4cdef96aaed124e57a90f92000334aa73cbdbc9c302f289f1b323525ac4333c28dee8d3cb98ec4d1d910c91aa92155d2d92
              else
                if i < 19 then
                  0x1a464c000144553124f818cc29170000a4b762fd2f8194e80658d44b8184b4000000a10dcd12e0633a0a9d735f95c0ca76328b6afcae06732cbafcae0653a02cf4ae0632a6809002b2d99cf4ae065390dd4d04801390306ee39cef92b819ce873c60004cc131421486e306e3342ae98c00098824a1d758aa4b9e180014974c60004f8400002988a5d62e874c60004e855144eb358673c60004d8415a4d6027439e180014455140eb359d40c000a4875d41ac04e81cf180013441c8506b012c00002720671eb013a0940cb29a000004f1034a74b6a68e80cf3858276ce620002720a738a425867401472da6b6c21bb3306e405232c12db086ecd9837a0148cb04e873c60004e869486e18370c4a6aa6dd31800136108c7e62d5263260000a49b74c60004c84291f98b74d8427f31096db60000268b6cd789c9fcc4676db73c60004e5b638ce4e617894e860025b57ed0ce4d0da8185e85655f686062c000014446808bd0acabed0c1476c15045e856347fb43071d0017a159fafda1828b6cd82a845e8566c75fb43091d2a14060aade546800004a604534240094c08000090203bca9a14d02400a5090de9400020980a8abcaa53600005674000097408a6809002a8840dc00002860aa0c9e76500004b60408a831c89a68480125811a103706413944f3c1800159d21b860dc42374e533b6db041b84b043fba7dd3ceca78000144550081b92813e752a6000052406e0c09e44e804e427912d90dc1837518dc84f26741cf0c000a22a90dc94a28c1bb46e7a9a1c801495340900292437534090029894d02400a182306ea2442e810dd4d02400a22ca6812005041183779965643700000a48306e25a5b741521b928306ee20caa4b9e180014921b80000531060de841974086ec18373a41b5b60b69290613a1b21b860dc2d06d6c1925168613a054206e1955b05aaccbba0d90dc60dc4bcbad8324a0b4a26b6706f5b694940016970e544fcf4c0c55df9b56a45495d46292da192239a2e11abaab42e4097b2b7c3f546a564a62398e83cc4e656e5a66528569ce5c328aa95048260845c6048825d0d83
                else
                  0x3486e43721bb080b20dc00073bc00cc0d00001ebe009080a38340bd8684702b6340000251402e78c00099826284290dc000203600c20a60dd4b340000250c02e78c000988200002620800009f8243753412004fc1000080c802000026f8098372d19180002b3a29a02400ae210370000137407502617637b9b374d8a6ec6460000ae2aca2d32edcb5f9289d8ddda9289a69f1289d1ca43753412004f84306ea694d1a813934ad000001444049a9add872ce1a09d0034335ad6c52d642682762ce1909a19d0000092500b9e300026b02b0a437020a60dd3329b1930000528694081b800009fc0d8a1995a5404a0000146154a666d8c980002842aaba63309d00000a633184cc26637e2cc66148b8000524048d7b309d004b1b9d9b5a000000531a293b309deb0a85b99d98cec86e00000a108c1bb45edf33b329d01699d984b636a5b026d6cf92d833a152574c60004f841db2aa92e7860005240000298ba63000274219e99774374c60004d8430f32eb0dcf1800132103b4f0944e86dd3180013c451665d6c30000134435e712c2513b0c0e58e62e94ce801d2694d36081bb503be1a09680d11df0d0ced8cc9511fd4268a743280c77c9d2995087414a3be4e954edb4206e128ed81ce95cec0f5c828fb01ed61408e14749107b585063a6cd860dc8fea19d2a96d8c206ec423fa8674ae740000252808a6824009b40840dda14b9f3a68545340900288a8b62ca39f3a8c98000292464a6b12005263260000a183193000052418dac73c89d2a1193000050412aeee7912a480000028a0cd5bb9e4ce809529ddcf265b1aaaa96a7773ca9caddf4eee7973b0eeaeddcf2a74d90dc183706b7bb9e54b6437060dc766b7bb9e5ce8097b9e44a768e424e01574001f8941710b3272a71005ca02314080d02822480005048645d4710aaa08448a45e9272e65500001214abca282ba82b1d11a298209da02840000a07c9ca31ecfb0c0aa6c826666a8a6530d92
      else
        if i < 30 then
          if i < 25 then
            if i < 22 then
              if i < 21 then
                0x36021b94b29909007b055854b29909007b056586ea72d64877a530dda65ad10f5aa76a594c8480f609908081bb5606e25ad13956d73b7088c0002b3a10dcc37052d10cab9982380d4a58e24cab99863037196b445d2a9d0a48e7a1269b621b9530dd66b2473d1966d9b05cad648e7a53acd84370c3752ac91c3d6a96cc26af592387ad73a0000f904072d943411a0a26c12379416305136193668000274339600009d080003cc102591c60a26c529b0b452ca642401ec1545552431c60a26c730218608da6c011c08e0861831fb6008e80124718289df4e5491c60a277d39d012104144d8a4d008fc208289b1cb0a8b7c208626c011d0944a0681202da209068202da2090d0081b98a10b10a303700b6882468040dd4b2990903d825e0a965321207b04841000024f02303706816d10c9aa804aa959a05b4452a48129a965321381ec14c5777acd02da239d6d886e000009482c379046b340b688e5b621b8a594c8481ec12704c3799ac56681dc4011d6c21b8000024a0b0de42b07b025ad84370000048c161b89eb07b067621b830dde2784907b0a740206ef14606e3ca8d6c21b800004a8586eb12de74d6c21bb50000126161b894b1c8968040dc000014444b29639334b08658e54e802e94104f265b6086e63763d454c344a4784740206e181b8caa340206e17d974d3610dcd586f212be2512d6c21b80000144586e2795f1299a78437c4aa74016e52c2729968040dc3594b09caa76065ac21961395ceb610dc4ac37594d469b086e52ca64240f60962c3751e6a7a69b6043731b9625d5ea3be96d810dcc6e99ce5d5ea3bf9d6d886e30dd499a7a35b6cc2636194c49a3610dca8c5b0ca665b021bb1bbe6b15c0c64678475b6cc588a1565352dbd60892e2285594dced8169516c90ae6608e90bc85e427105e44cfd00690bec1b983761791f124f3201a43721b90dc41bbc402a61c373c49782202b70fbb51f1514001a2773b10907252b88cbc847e6071551f0728a846a707c843a6056dbe49319074300001bf7d48d936de54db1bc655362a6ee8a7e8900b8b68c7a90be849290b0cd170d84
              else
                0xdb6c09457f6baa6fdbc0a3ac187fb5d537c4c8316309897f6baa6f8990a3a086e0ed754de9020226b0cc7fb5d537a40818b6d8086ec6e9c97f6baa6f4911e71d6b980021a0e8a20dc41b840dc206fb068d8300042c113013ced18cda014ec346c1800212089809e768c66b00ec6aaca0450728c04f3f84641c156a629a800009cc6580002642232c00013e18c94b29909c1ec13e10e32809e7f08c8282574b4cd6806034cd3403460a60250e1735839460279ff8464c85cd60e51829653090979ffff64c84735839460279ff8464e5c93ca9809d0646bcd340174b1de04a8f2c77813a0195a734d002e96b9c0969e5ae706744da506804a1bb6824340a1bb68246801c0c1bb6864d008f860ddb4528371aab0dd6a57c306eda39db6106e14b29909007b0564c37522be307df8681195f183e9c0a047770521b90de41bc8378aca06be0003f5010252c5beb1906be0003f30106c16962df58c8680001f8809429b0aa80822c5beb391a00007de020000486054b2990903d824302000012c8199a4226000144552965321207b04820486e6591586eb5cc5422a594c84987b05254b2990900f60a48000097824372965321201ec147054b2990900f60a10b0dd467799ba064372965321201ec145054b2990900f60a62c3753da14d52ca64240f609582d186e4fda1409d8191cfda040c6740a594c8481ec1270486ed48536eb40000494121b80000288a965321201ec14a130de05d142d1323040000149186e5d2dc9699d21130000a22a8437186e6f0ada25b70a180005240857ef0ada675b60358315b4cb6c069a6b062b6a9d02965321207b04884206e234cbad000012c486e2ac378174d0944c910c372e96044a66521037177909ca6740934a34d843739586e5534a69b086e000009d092b0dd1d4d6b40206ea800009b08606e65743413b024b2ee343381092b60458129d0040dc30370e93a512c020d1b604b9e95ce9b086e1bfb74d360163a3eb44b36c05baba3eb4ce847a51a0314b9e94d0000009882a594c8480f6098839e9eb5088c0002b3a10dcad2b0dd6a5f4f426fa50e46479160000ae4a271389a72409e4e67a910945b45110c24000129298928d98959b9c2e521b2fae323d45c2eab4c2398e8e8c5309ccbe381f1c0d2419000080388ed2e260729882666c76345306f70d93
            else
              if i < 23 then
                0x1a258c00c7b006e035aec000f6e016e0521790bc417882f381a282b5f8001ed40243721b8837106e240add83400020180b5cc00100c05afc000f660121b90de41bc837000080700ec34948200040101714485f8556c6800012c48a00043e0611c00024a0c22a594c84e1ec1250508e000123818470000974095e98a6800012448200043a0400009182a594c8481ec1230400002450200004b60592d335292280010d818470000908308a965321387b04841211c0002430308e00012c819b49a66e8e552ca64240f609708b85cc451a211c000254308a965321387b04a8442380004aa07216269a15056961c4095254b2990900f60a4834f2c38833a034a4af8832c682b4f292be214e59cb6495f10e74a98897079faf18ba0091400082c0908e000123045e1c51a54c44b83cfd78c5b0048200041204000024209a68734d2a6225c1e7ebc62c8024500020702211c00025c2684d0e04a54a0000571dd486e19461b9cf09a1c199528000159d01a72573438538058c3257343873a02cf0960870a700806784b2414eca99897079faf189a00805e9e13418194e88a0004241e5211c00024e0abf928d114000838200004a854b2990903d82542423800049417b7e5a6852ca642403d8298ea000012305a36dc825a02511c6db90cc0b1c6db914e84370519e2f90cb0372bc678be453a2280010611d6f968d018116d26f149a10dc061bb09c095a4bc008b600ee427025692f006327c38003f3018be1c001f980be0c001f980c1000212260c00c35006351df3c3235afc000fc40486e437906f20dc505d83452ca64241ec1168168518f770007de0370d009b1a0366ca78000144550c552ca642403d829a0e8a54d29e0000524000029200000504152ca642403d82820a965321201ec14b0400002960a89eb954b2990900f60a708934568a9524cd376ccd42428702745413e4937209c4924dc86741c11c9b90cc5d61d8c7fcd90063b29e0000531d42965321201ec146146656e54c0000a220d17e3336ca980001490d876c6613a6040dcdb181b83266d6d93b964cc2743569cadb10dd4b2990907b04484d61ba96f276ec30baf16f2275b621b830dca84a76b6c011c2099c27486e0a5943404b1d916091a086e14ac372a1df1d916293410dc000004d87561ba5dcff3e458022d868b2bb9fe7c8b00c74f714756512d4001fa152ee833cc2151e373006c6e188f46abd90005ae3412f9e1b9bc43be6c71b161e9ca2c6e5f26c0d008e0b8492d1a300a46836130be4000850ca89c9c5a3d026290685062bf04950d91
              else
                if i < 24 then
                  0x35b6c03590f5371c73de4b922db19b129890ea5c399ad207058e8837241441b8837081b9c0d1e8001e3808f124e518cf5004b7068f4000f14047892728c67980370d1e2b428000786022b56ca30678802a78d000004b41000024b02a7088012d040003c10115ab651833bc0179a14e04400a3080001248165106e61bae22a536000056742b40800247022ba1e26ea9c04400ac9cd87101329b00002b3a281000494138b0e2027366041b986e5238b0e206741a841b8ed036b400004b840000144441b860de05fb40613490c1b97c3520633a422600014c75041b860dcca0e0c25bd850c000288810b3ca0e0c67844c000292c7d22700014910b3ca0e0ca75b0c9037181b88c0870632db636c9158c0870653a3943a251a6c0837186eb344a68020df5332a2d6c68837186f331d45b383834184e9b0106e61bcc0f82d60139f878209d0a7088012e1e526651a00b5994d03558e66d51114e02200565a9037181b89471984ca8d9c60f524ae22d9ffe30aef400c9b48c1ea495c45b2ffc615de8010020dc60dd466e5dd66c0000491041b8c377069ef0f10de01166ca70880129041b860dd46ad3de1e21bc063ad8106e18375a1f1041bca46b6c05d843e208379c9adb66db1d96083c410bc022db6db66e5ce5820f1042f018e8781a059834130d14e11002560ac530dd63611600013a1a518a15648a6c22c00026c2000026c2000013104a704400988256324d6d4e088013e18446000159d000004941106ea986ee32e24809db0720dd4e0220056460de2a5c430a0ce812e31894cec04837306e25c7d4a954e99944c934d6db6cc41bb30ddc67249012db6d9c8376306ea4ace4920675b30000096220dcc37290b24d35b615b149012db660adab62920675b120dc306ea40ca35b14b20dc306ea581b4d844c000298ea00001361083718cb0184b70a1800051168257632c0633b1417632c0653a30c63240818cb6c60b298c9020653adb09037181b81838309358d8c9a2183831963637468860e0c66dc0fdf54f12d40000003134adbab7c26bc5bda73bac1c44a03c463441688e24210e08c26240bc9621149f247200044c92f252eb0890b89292ddc63c0962a400004ec0c4d0647c889d0cc2686e82a67e7b0d92
                else
                  0x490ad5b0e8c21f02d57500061ec00a867a4aee19c67a4a8ebca606e6181b89e92ba812986408d8ae7a4ac626a741242b56c3a3085c0951280030e6005a512eaee196000010a8124856ad8074614c49215ab601d18524ad5b28c1871002945d12eaee29d0081b98606e112eaea04a5e8975750273a03044bab189a960000106810c54ba25d58c4dcec8a81000416050215ab61d184160763400009382ca890004120444856ad87461048156034cd3400009282000026428900040e04a70440099091215ab61d1840e05a30530129400012307415534b1829819a7044009a221b80c37714b18219e0a74b182cf214e800012a14480021e08890ad5b0e8c21e0e065b409352800024c20d55a3065b4194a00009108d00000288b4f1832da14e1242b56c3a3084826d80030aa004a678c12d9b439d1a30592ed0a584c1c3072bd81104754581848745e7ffc613c008e2c0c242a2f3ffe309e004cc451aca02b3114d000013210a7044009908d2589ad5429c04400aa214d292c409c303f2823b10667221b860c1bd947058833a063ac4d3424856ad87461044db00061040094d6ee204b000010936cad5b28c183f002b89d6ee20ce8837490af5b1d183c70121ba41bbc1003c701db4a0d29c440089c08e142b56ca3060ec00cc34026c680d9b29e00005115694162aaf91529e000052400002920000146114e04400a30800000a48345f22e9294e04400a10854b4cd7aa94e04400a62437000046c136cc37728e54c04ea7011002b2083753888011904db18372c8cd5d3033b36d9b00060ac0094c72963819d94f000028c2ca05d634d6db0d54001827002a31d63409db64370000444115186ee51d62c04676d8688eb7226676c437028eb3e5a675b10dd800022c26cc372a9451a04b621bb00004484db30de8a5146813a0a05ddaa7011002b2d186ee304dc1306ea71100232060dd4e304cc18ce90dc098943441b9450306f062e6c4246d288370000123040c1bb1631736252680d4000c07801297458c5cd89ca88b400180d00277d28c598880476d800009508c371be9462cc749863a00f4a31661e0808b6d800009c81277d28c598782063ad836d6458c55db62726b6cd82d99462df644022db66db1dee99462df644063a106e0855cde232358000067e802522c62ae6f139346b2c95fb161c0013e2e271294f0b2d8b074643ead1f4603d0ae400054afbc5399a1e494b6301b2a91ca45d5c000082171260ce54a0aa6955637a3840747180000000086dee535fe6dd9d61ed9d4edbfd0ed93
          else
            if i < 27 then
              if i < 26 then
                0x6802a6b44e532d29c04400ac800042a04f6b25180c493fb28c9a2f32a6b44e5539afa00084c09a9ca9952e4e573a05a44e51269502aaaa44e53294e11f0000a4894e1153bd100292532aa44e533a05a6ba44e552c03acf4d7489cae740b1441bb820073880260dd6f340e500001390441bb820073780260ddf315ed64650189273d946565ed64a30189273d946564d7828002b2000026e0e9ca1801cda0084bccdd25065046213bd8c06249d9463c901000005084106eab0de22514ef119dc603124eca31e38098d86e25a5b77894edb0000028884a29defca9d807197f01c4675b36352f254d6b66da000005116be50d04ecc06ebc57c5f529d0009a21a095753443433a06a20dcc1ba9653400ba9d2dad9b01daf9c2c13a0083761b8032da6b66c1d1f012c12db6d817757c04b0ce8c68c493b28c7ac09c9cba0d31415474c4a5321a0000888229c4400888251d31294c8d1f06346249f65191e11f0531ae18927fb464784383a625299347c18d18927d94646847c14c6b86249fed191a12521d312954b58d189276518f0810000f081106eab0dd48a08e7f6b970471a3124eca31fe080007f8220df586e8a08e7fbdb970c69c04400ac9a4a08e7f6a82b863b6c0001145f06346249f6519144906fae0801c760098375128239fd96485714632f831a3124fb28c8c8e0801c7200928239f4a2b242b8e3a1417fb5cba90d015017fb5cba91a06346249d9463cc10837a561ba90605fed72ee4d031a3124eca31e20b5106e000026c2c375b181fed72e08b4656c607fb5cb863b660b0ad8c0fc775cb8a3a660f6303fd965ae18b6cc0d6d6c607fb2cb5c51d66c150607fb5415c11359b310e181fed50570c5b6db66d90a38607fb5415c51d217a4856ad8e8c1e940242f217a502882f26ca0690ddd05490af5b1d183d180486e437106ef0400f46014e8a6da0d21b800041b01490af5b1d183d080486e437490ad5b0e8c20d80c837782007a100eb4536121a4aa2a040010640440856ad8746106405e155817ed14d948d0000258c23800048c14480020b80a1153b44009182890ad5b0e8c20b80c23800049a04af082fda29b39340000922000048414080020a8094e1100242090215ab61d1841501000024b02c5041fb453602294c2380004b8512000826028454ed10025c244856ad8746104c0611c000249033648107ed14d808ed2853844009508385cfda29b191b08e0001261108a9da2004984423800048a0746fda29b2935500ad2c6fda29b394a708f80005244a708a9de8801490a3cb1bf68a6ce7406287ffb4536022c01d8e287ffb4536063aa2c4c243a0f3ffe31020051200080a022242b56c3a3080a0308e00012b055c17c1ac53672354589848741e7ffc61fc00a0400100c0440856ad8746100c04c307e158a6c044d51626121d079fff187d00289000401013291215ab61d184010184700009382c10c1f85629b03141f0cfba9a669a800066cf340a8769b1a8f8d08d9a8bd72852b8da40001c299f96931f951b9f1da0af9fbce56640000c0b469ffbd353ba1be41544b564e51618a169cad83529b4f4dcbf23aa4844b95c0a732e93
              else
                0x68cd412d6e674a65800001444d5beb733a5539206e1bd35dcce95cd2780004b8653c00025c33400025c309e00012e160c2b30c69d2b9680720ca94c9a004e1720ca954a8e1720ca954eb61206e1c871a5326b6c02f1b90e34aa5b60a4ca352c86121c969f6ffc949ef1b90e34ae7580cc5e674a646b3030450bcce95c9a0a8060942e4705022c0256a5142e4705023adb6481b80c1285c86305062db63059718250bd0c1418e81e541a02412f3a1a0412f3a3632c00013616514e088013705206e7148979d348cf00004c84a82ad224e44a33c00013c4000014914e04400a4975a449c99d0906e53822004c411c1003b5401306e45a449c9946780002720928b4893953a01f2324e449ad4089a324e4cb6000014447a61a9534649ca9d8cca54d1ab9b973a663a698c93952d801c8e9a6324e5ce86a20dc61b8fc4f224d6cc0b93bf13c996db182bdd5014672d70475b3906e0c1b8d873d6ba935b6c21b8c6ece7054a339639e316db310dc637a39c1528ce58e78c75afa00085e0220def05106e20dc206e7ca83436140010b4050124e518c988015ef2a1a1b0a00085603180c493b28c79500a0249ca3192f003bca8d0a70440098602914305481b8c0dc79535ed64650189277b28ca082f6b25180c493bd94650418c06249d9463c8805af0a000a082a88a0001e440220dc00004dc161ba8e779d7b5919406249deca329c2f6b25180c493bd946538630189276518f1e016bc280029c2000014900000a70800078f00a9c0880149106e000026a0b0de839de775ed64650189277b28ca50bdac94603124ef65194a18c06249d9463c6805af0a000a50d2800078d00883700001330586e53137225aa81a88372a96643826b04f604c1bac531372670b8a626e54ecf420dce50c00ea700586ed0fa2989b953ed64690189277b28ca22368140014474f6b25180c4939eca32b2ed8a6028b953ed64690189277b28ca486d0280029270ed4c4dca9d004e5a73c89680139b4e793382bca9da73ca9d54ca48a10a94603124f6519044055735000013946580002642465800026e0c64a764400990c65800027e0c65018927b28c81e025de456b50a7044009e25aa29a8cb00004d111929d9100268951d535ed64a3018927f6519397b5928c06249fd9464c417b5925460e18927fed19390000812027b5928c06249fd9464e417927f26eb94d7b25180c493fb28c9f09ed64a3018927f65193e11295a29a19b66c94603124feca327422b3f5a6b4232c0001330519406249eca320180aaebfda04ea7044009d82306eb55e7b419d0465800027c28ca03124f65190f818d5206d3433083761b83548184b6ccf6b25180c493fb28c9cb000086c09ed64a3018927f65193617854d520633a005a9c53e539fda82a3c80000001f2a236c171d97a2214f9ba124a3b0aac000034504730c12d4aac606ec47e7282967b144b06f36a410ac1416afeba14d8ad150052cb1190d4fd37251f31cce3fa7cc696263f4472d92
            else
              if i < 28 then
                0x6808379c8a372c861214969f6ffc95086a781e532d86123ba9e07954eb48370a7088012211837289ff83caa4d36106f38946e590c24292d3edff92c42344ffc1e572d66c20fa345ff01ca0471b06fe8d17fc072831d31520dc00010681b14a352c86121c969dbff20d02552cc8726b041a04c1bc16340000908308e0001210520dc0001058100002520946a590c24392d3b7fe41604aa5990e4d6082c0983759a422600014c7528d4b21848725a76ffc82408398ad10a18000511218df3361430000a498f6f3013a2a05bc19aa4b000025882953783027599b369b0568604b3366d29682b43067520dc00010b0494a352c86121c969dbff2160954b321c9ac10b04c1ba5a28d1822d14d600cb2d69ac6052cb5a6ec23800049859520dc0001030460dccb28d0425800048841c96534109600012c445e96d7a02925bc2c1309e00012912b6ce1609d01065b46808e4ee08b0c9ac03ac9dc116296d998652c9b8256a011d08370000f29005482b0dde7cba0d0000427010414303719f2e8688ab0a0166a74a646849000097090a4ba59a9d2b9344a2480004a84ad629aa626800004984aa9cba8a026975dcd066906000f1b00403d4d6e09d1b620dc000046604c37809cd1404b3906e670400e1b801306e559cd140ce80c18a3694906e31460dccf0669a6cd5340001361123e783025b00000288a680002643a97be7830676c106e0c3778bd32cf0614e810564f060cb63106e0c3778bc564f0614eb3106e0c37792d218126b3620dc186e179690c196cc6254abcb48614e9b106e0c370f6e5824d6ccc8cb9edcb0cb33310dcc6e57aaef2efb63c23b4a0837000022a0986f024946b0000024c27bfb25a6b00002442a820dc0000888261b8c7d12096d800000524715f1f448674db03882ec90cb6c0d51e20bb2453ac106e0000448586e5b92d1acc50b624126b6c0bb185b12196d8c29f185b1229d603a6550d7228115d49448d000024e0a41b99445183750aba92992d02e564f81324001463d3fac09c4a815554a4e248a4a440203da4000101614c3a5259926909b1d25b830a232c000000009d79256edeced1c1dedb1b742a4070000967ccac49118aa707ab85c78764870fd0d93
              else
                if i < 29 then
                  0x2600802733020081a0330040136153a6118027330040133066400c1ec0052ebef9ba0000102c04944519253400bc7d25a837696a2990e09ac13a17cbe1209d84370000fd900461bae5b032433a0081b8606e0094d010dc57c05ad14e0220056660080268d2e2f804276d90dc1ca1801cf1002c37717d17c0233a0a704400990894535340174a94f5abcaa0989db6437000004e461bb86a1aa0999d6c000112108370e0801ce700260dca8cd3d34db086e0001f8a00986ea228329896c000114420dc6b8200738c0098374f8a0ca6676c4370000fc100461bd0e22665333a1468a1a000010481316c500060ae002a23451a03131bb9a049a0332e9cddcd065b0081beea00004941181b89673773429db0081bb54b39bba672e7666437186e4a39b724139023b60206e19673779c95ce818ce69369a14b16a739a4da6873a010370c0dc0b0168d021b895bcb011935b6e2b0c2429ed3ffe30410016437061ba4b2ade58094b03000607e00223655bcb0139d6d82e3953d1a06a2eb4dc25cf5b26389a6dc56184853da7ffc6072002c86e60000268986e513bad370973d6c9922c06953965a6e12e7ad93247580c1babad370973d04ccc9135b321b98d3ae5c2b2d02123058b6c06bd69d72e1596810918347568288370000f95005540ac3753c1a00008560220dc0003e4c01539100215808000214c02c3778694e110025d0200010a201e850c0dc63611600013616553822004ce0470a19a54426c000264243691549844c000292213600013c4a6d22e8426c000268987e9358c00004e44749f4809d72818314d5400004e844a0a7cc19aa4800009b0800002988a7022005311cf983027400004c84c670a20c096db3106e000009a8230ddc27851060ceb1883729c880104c0400004cc100002470261bb812a430258d883729c88010440400004c4100002450261bd012a430275929883729c880103c04000048604c37705a0cd35a9c11002789c837000040d0129c22004820460dd479b43025800009a27a20dca7220040b01000012f04c3716f36860cecdb621b98dcaed64d5df6c784759c837000040701060dd497086049adb106e00002520986e01170860cb3906e000080602c1837987c5c21833bad2a41b853844009282306f03b54d0000134400004d86116000136148370a708801230460dc8536ea349ac6e290c24292d3f6ffc9cc29358dc521848525a7edff939041bd2651b9643090a4b4fb7fe484109450b44eb6906e14e110025c260dce16dd38d95f885da7a800109278a8e06f1e8c0ec85258a44a70491dd3320000ea38f8687902a4c29c72728a7d70c45f00000a9e2b4c8d8c8eb8cfaf2a0e4949248a9096279f184bf5032574693a9ccf2756959cdb2d94
                else
                  0x6d990dc00000a4adc5321413582642c37a096f8482740081b81f234a2506ed2d45321c135827e099df234a67ecfe9d0e34ae74010370c0dc0129a29443715f016b414e022005716a000c3bc00462f80427403076be0119a7876be0129d8c8c00015900004720420dc060de8717c27699c00008dc08060dce289a13b54e829c088014211286e9c084bd6daa437000002989ca1801d69002c3770b774e04676d841b838200759c009837518c9dd38129cdb106e0306ea36ee0650253adb6106e060dd4774e4ed32db6106e30c1bd0ee9c9da67414e088013e1728a6a68d4178a94f54446b72a826276a7110022302c86e000009908c3770d43541333a0316a82625aed2d504cccdb4b3c144d4e80000806023954ccd3d340000401016a000009d0b1c194c4a88886ed128e0ca6676d800022a088370306ef32e21565353adb106e0e0801d4900260de64d39329996b6c41b838200751c009837319a7265353b6d8132304b39329b9d03acca624d0086ed4422b3acca6e5a59b08a4cb199823b6086e00000a4986f41b5d4a4cb199863ad8000228841b818378908a4d52b99822db000046420dc0c1bd084526a95ccc11d840004120440080200c03b0d000020703228b1a8b13090e834edff9038155c6800010281000024e0a4851a9713090e834fb7fe49c116351626121d069dbff20503688a6b6000010f4055250006156002a28e89ad92428d4b89848741a736ffca62a2c4c243a0d3ffe30a9001490a352e26121d069cdbff29216351626121d069dbff21d80ad598d1013a0c4371c6780425b0081b8606e1d8cf008ceb605447e84c4b6305e663f426674310dca88e30ca665b6086e00000a4986f10dc71865353ad9b02d46685594d4b6db106e060de052186242b99823ac18a3a4a358361b7a5a68d54589848741a7ffc6126002c2c6a2c4c243a0d3b7fe42501558db520951151626121d069fff1848800bd0b1a8b13090e834edff908c05758db52198376c306ef58dfee914eb60d6351626121d069dbff208b8d70d4865b3078c6b86a453aa2b0c2439ed3ffe308900138ac3090a7b4fff8c224004bb4a0d78505504176d0c86800022d025388801168114105db4323419400020a8098b628003083001510c082eda2934000004c8400020980800009882a704400990800009c82000c204004aa18105db472d2b4c5546043d680119d300001599f08751810f5a00c76cb5328031fac000000549ebb9a1e9bc019164e32aed6452faec0000b4965c673a585460a2e888fb0d0c925113c808442a00c09d9020f5e3c290d470453a4c73689c56f0799351c3866904faa089120d52d92
        else
          if i < 35 then
            if i < 32 then
              if i < 31 then
                0xd253000009d0b000009982afe31812a4f00002989e98ad34afe3183399a5159c630a70579552718c29d18159f0ed8c194c858c303716be1db1853a6698f34824d3186c7f1e690cb18c25adfc79a453a3316229d049a558c61b96f114e865440000a48c15616f114e8a746336cb9453a29671edaca28754023a20dc10128680404a340303712c05a685415132c0212a48a702200524a44cb0084e808882580465b620dd8000046461bbc7e8825804a7641b81c1003bae004c1b966d50d906e0715c1003baa004c1bc1792d123441b8114611792d326eb193000051859441b8000013e1635c55984852607fff1dd100261bbcb708bc96a95118c98000284200001421106fa000004e858d715661214981fffc773c00986e676e11792d73b3630f1db08bd6c3408eb620dd80000132130dc82dc22f25ae59b18c836c0021e09283b08b903408eb106ec000009a2c6b8ab3090a4c0fffe3b8e004c372dc3f96996df390e2b635c52184852607ffffca220606e276e1fcb54eb60641b60010905422c62b6a92839ad8d714861214981ffffc94a439ad8d714861214981ffffc948e6b635c521848526077fff252f1cd6c6b8a43090a4c0ffffe4a4186e7a13439fc755a145ac60ac690faaf4d02236940c836c002060a0fc690faaf4d0a2686000026c26a5be87e3487d57a6871600002642d0000051136ba1f8d21f55e9a2476c41bb061b9d343e3530f42b468163a60fa1f8e371f55e9a245f74d0f8c4e3d0ad1a058e8661f8c270faaf4d0e26b620dccc0a0fc61387d57a68916db106ed99b0dc81ca0f8c5c3d0ad1a058e9d02883721b90dfb81641bcc1b982c2000206c022004010ea0156c3400011c406100010320129c44008e2024008021cc03b1a1e28000438805a14705000623e002a39a0000027a0800043780400004d6054e088013d0400004c501000623a0023a45538088015a1081bed28000098602303704ba4dd8c8c00015304a7011002b2096525bc7227422846460000ae2ab2f799c99d538880119404c86e6ae50c00ecd80161bac4a9cf99ca9c3712a66b399cb9b05c428c218c022ca89702755081b9ca1801d95002250c25131740441bb4e0801d9300260dd665040494cc6460000ace820dda8c1b995d254a67408b97b852a5532800045701494ea200457010d2b668098c8c000159d086e30dc4ad80ca954e01aa504c81952b9d0000085300f2a428c929a010376a000026702303707d25ad02f3af8482780d7fc7f61a9400000000001e33b36ce692d74f5848b6edf2a3ae331b9646477351f88f1097138fc76682f0d33f9259fcf8913c950a45036220cc775aa11fd200012f14cd7078b4db1cf27302ea7ea6da5d0d94
              else
                0xc083766e51715661214981fffc710200261ba94b38754b54e86bc2800288aa186e0705eab6a97b58392e71714861214981fffff292f6b0735ca2e290c2429303ffffe5249037011c1c17aadae75b240dd811c11b7ab6b96d8cc1a0708d7aad0236e2990a09ac13446c54001121d1e11c302468892b84b8c0fd5e3875001362a0008e244b8ab3090a8c0fffe38750012bdb1c302473224b212e303eeaf228864496425c6079d5e4510da4496425c607dd5e4511b0892c84b8c0fbabc8a2944824c0eca71f5300241a4b212e303dd5e424804f67bd493474449423600108e01362a0008c960b885184172005120063d600302c59a3441bb61400108a0121b90dcb05906f0020082dc00fc3430ab8522020089202382abe3400004820400004aa054e11002410244040111c04000090a02f9a29c08801430694c51906d80041f80534a6c0000ace9502a0b85d14e022005644092e365360000567408025c6ef4ba382b804c3700000524db61bcd0e0f23a19d002d6656a8accb1a81632814b36e8d4135895444d17498b7621b980003e6600461b95ea67884e8057ac5ac000022b021a000c72400566b3dc42700159eba4cce8a291010044e05d68a342e51715861214d81fffe3e52004641b600103e018b4534353293470d6812a22d00000a109611c35a0ce36d2d08e1874a29d3600008e82363cfe192fb348e5b3d241ccac6a9723090e8c0fffff9491b647efc34ff290023a09f864bf2ba3966c00011704680031b5001504be1a7e574011d86cdd52f869f94909863a634ae12e303f578e0dc004c6b8ab3090a8c0fffe3837001440401130445e486f860c8d01090df0c193453811002989a89bf921be1852d3d241cd4c695d212e303fff5e5111e920e6c696425c607fbabca2224f4fe486f861ce6c53a5f247f18008e80bf921bedce396c6b6dd92f923fece00477522e491ff6700632846c0021e808b05c428c206f00288080233cd2d30c191a538880113c040829e0a000633e00270d017b1a1e29b3653c0000a63a94e04400a483cb228c836c0021a80bf22a54c0000a22d0573be4d95300002920e0bbc809d2acc2f2b9a6a92661729acd013a6350e73404b19270e7340ce8000027c220dd4e04400a2254a299b5989cc8a3309d06186e45178612d867a7d5c5178633b4837630c1b949658a2f0ca75b60748e62d6dd1e38ac89715861214d81ffffe4e41211c6213a6e565152a9c537350b161d12fc001823826a29894472210f9bc580c8689042789425d0000000060d642346c4c56e646f45e9b707cb27f00001ad883a4994e323235454883c2890570810bc8000000037709c9864725e5efc5a787ebe5f3c6f0da2
            else
              if i < 33 then
                0x9c00009cd29593a4754d4b020e3a081c9d23aa6a581071340c5428393a4754d4b02122d804ab8a0c9e4d52a2c0402c740e0d055c34171a195c1ba98050026e0b8a706e59a2620002642a856da2a62000278800005254c01400a48a6da2e89880009a2301da6b0db0c79836809d0a6014009e3a8f494d0d81d16d2d6c01fad2ca413ad820dd4c028013c420dc52039da6b648375300a004d16906e21406704b6d8c43721b8e8e280c20a675b583700329ba832941b859036b6c1b480000a22bb9b20309d8a40000526973b20319d6cc20dd841b880d640612d9841bb08376a03590184eb6c081ba41b8030a8612d99899ec2a184e909cf5801586ec2f4c355bc9001a0028f4800484ec3740aa6ab7d2006b0dd86f21802b0bec1b839c356d5e11006986ec2006482002bc779ce1ab6af28806986e62802909cc1bb0bd3b89fddc55aaf2c406b46014c200647a0034d44ee27f77156abc0840d6be800202e0090bc5c0521790be120144179c1ad7a8002288090dd1056c2800202a0090dc86e20de004010838014fc35af500044f0121b800022780b61400101300486e437085906f00200841400be37518a490727b4ac12e303fbabc9920322928c04012f04000091602a7034cd3400004d1465800026209241c5ed2b04b940feeaf26380c65800026e0c64a76440098829004012d0650000489012c01a66a72000013e1248393da56097181fdd5e4c5010000135054e088013e1251808025608000121c066f3c60a606754a18aa7044009d08490658897281f855e4c3017a629a8cb00004d848cb00004c418c94ec88013610920cb212e303f0abc98202f4c568a829e6d33741ed7d30134e02200564d0f9b29809c15f30574c0cea8b23090e8c0fff8c88c004490717b4ac12e503fbabc9dc089004012a19400012c8154032da049aa2c8c243a303ffe32210011241c9ed2b04b8c0feeaf275020000268928c04012613831832da14a8b23090e8c0fff8c87c004a3569238b23214c9fee139812e7251686121d181fffe3f0a0049004012219400012a8178c18c196d0e74b212e303d5e321d0010920e2f695825ca07f757938812401004b11601ae7024d2c84b8c0f578c86c0053915c25c607eaf1c508009241c9ed2b04b8c0feeaf26f033938ab3090a8c0fffe38a10014a30100491000025102e0c60d73852b212e303d5e3219001146a49264b2109b408900401293c60c60d73873a385362a0008bc0a428d0aae0c51a000024502490727b4ac12e303fbabc9a40800012381538440091408000049605c18a68a70220052844b4a000642600220c54a6c0000ace805c0b03374c3124196625c607e1579318193a25818133800025a089a9d22004b4124832cc4b8c0fc2af26102ebe60c09d041b8101016b03707808084e8106ea9839ae51714861214981ffffc9383aca2e2acc2429303fff8e234004c376a2adbaf6b0735ca2e290c2429303ffffe525ed60e4b9c5c52184852607ffffca480001250441b81ed60e6b945c52184852607ffffca22e0801c458009837a2156ddf6b0735ca2e290c2429303bffff2a42041b9839ae51714861214981ffffc9183a267b5a25aa80001210441b8128c1bc9fe56d12a4ca78000149000025c220dc000002988c1bd1fe56d13a00004a8415183777bf2b6994ac30723542652800000000001ae7dec448b11d92ffc56d216b2e4e0000f2b85a7eb4a0b0aaa66adced1109313709b71c01f188ae2c5fc2d14944633a9de92053e8719c22c7c28a35a23217c8fe9233caccc52e94
              else
                if i < 34 then
                  0x1ad982b6d4f57d2136a1446b6d9b6846d4f57d2136a144d6ca90dd20dc0138da9eafa426d448b6a0400052417642e1aa751e91354058e9b3005c354f2b7a44d50162cd813bc2e1aa795a41354058e8837e1bd0dec1bdc0685dc0d720a5c1a09051c340bd8d02856cd000004c605f018000a382e2800043101e1baa000088603c37e552d30817c0600028a0800005141000085e03c3700000a4a980280149000044101e1b80000528685e8000027e0be0300014304c5000085a03e0dce0dd951b2a53600005674b06e00001421d4771b6ef6945664e8d84e282c9d1b19d9b7d0600028c2066dc73089d000004d417c0600028424a530050029434a7aabe8300014c5aa958e9d77e830001444605d0d44c031e37400362ea3aa31751dd0341baa45e8bd41ba36f144b66c50de86e2f9a06de299d6cd8206e21790be41b92a6de2996db60837106e1dbb0a9b78aa740451c5564e29a0000027c25300a004f84000026a0e0514e04b8375300280159d00004741d54a0a29c19d06faa0dc4a2b75f8042023b040dd20dc2515baa42a10818eb32a8228add4205d408c515bad4b0ba831e6515bacd1d8ba851d6c35c4a2ac2025268da86e50dc599494558404e59b601ea9498d4200808e8706e000022c271840424d02a2aaf8c20232a4a9802801492eabe308094e80a0af8c20252d9b50dc45e8be86e314c1bc4106c504740b0d2c1b831bca0a2f8aa99a00002742000002660a9805002660800009e833c8a9b0be018000ace9525544be4dd530028015949674404cf17c03000159d24b69602766d437286e304b38a58199c8497dec09d0d54c028013c445954534004a8ea9aa54754dd36a1b943718148a6848372b20dc30549ad941b80000524506e0a415204e80811e3212b99823c646775044629a027000026896d5466a96ee3948111ec00158be7a3f97cc2480b87c3e160e36e64b93dc80007056c13ca096325438c4ace2c26b2f0d000000005bcd41dc4838a7577975bfe247d83800152c89ab2ac58a45438828eca565442970d92
                else
                  0xd80007b82437041b861413341d957161aa02c76c06514f3525b9636a1c75b0308cd09a92dcb1b5122d80e66099a26cab8b0d50163ad841ba41b8177d55375721ad81d4525baaab6a0c46b6c12d1496eaaada85135b6d5364e5a292dd555b50a2db729e0000524d926b168a4b75556d438eb6c12428a4b75556d438b6d985962428a4b75556d448e8981a637386f70aa5834000042a0430d31bbc53837000084c09c6b60e2aa4914d6c29400004d4192456ea2514aac93749536b4139941b815361670cd53aac132aace827556c8dcca0dc11a535d20000292c61f47472813ad8648639409630bdbc318e0ed3ad845e64d35b02eaf326b60d4abcc9ba06480ca340e96510369adb0da94e881b5b61e800002889c71fa986eae76c148c37510836a0475b650dc08fd6f71bab96db1e0dfc1bcb8dd6ee1af1431d60649d82986eaa4d60725ec14c37572db054515b0660da811d386e785706c8a8dc61400020d02a1b8f30d000045c1e546e00008840800041604a0dc09451ad486e000047c1906e04294d35b4c40004d103e4f0ca04b69880009c829278650275b010f35824d360d94b61e6b0cb01b35c9ed879ac53ac86e906e0f73b46b37180004710652fb3824d66e300008a20ad97d9c32d8600008cb2996d97d9c53ac86ed20dc428a1a60bd1853469b075c628126b6d828eb8c5065b6d982a471d718a14e8506e064a1a032a2c65a34606d69632126b66cc9096d2c6465b36c62a432da58c94ea86e283701941ac0b81040c242284c0646f8f4c0012ca8b4beb89ca2c50aaabe247664aa5f00001258a57c78fc9a8c9d2758a51ad70ec6909ece80809052c73ec6b0a05c7c8300000fabd8aef1530751952b670a33666ed84
          else
            if i < 37 then
              if i < 36 then
                0x69b530a003cb8051b88aa1b80000938310c83c8126995b530a003ca8051b800009f0941b80000928215641e4196a4aab20f214e9b60562e55493c1e439db01c4aaa5e1c800476329a74bc390008e9b083748370559053942944ab90ce604411d36a6140078700d0dca0dc00004b10c82f8c8c9a01aac82f8c94a36aae43168640475b01930a8d6c11426153400004f85b0837d520dc4b9875b6d04adae10899d300004d868800026c31a600009b0b60c0fb68a2153adb6a9b273e37844a95b6e53c0000a498573be3784ceb6c2bef3784cb6d985a7bef37854eb603b8ec3a6b6c06887108950df425443884ceb6d8d9472c23784cedb185e505f1bc2a7470dd4c0a00445011414a5eba1a1a2942d42aa25eba34000009582a6028012b04000090c0800012981897ae9a2980a004a417c06000288aaa614007be028dc00011f8150dc969581d12ea252705f05306500292a600a005240003dd0121ba9814008f40841ba98028014c54c01400a30a8aee897533a30000f6c0486ea6050023b02c20dca600a0050860510b4ba9953014009182a614007b202c506e06d10b4baa9d0086ea6050023702106ea600a00511512a63d43753028011a81041ba980280149a12a63dd050dd52505cc3aeaeb8422740106e906e1f1bc22580f8dbe3784ce8621ba9814008ac0820dde15006112d886ea60500229020837a05401844e81148a34da985001e280a37000022502a1b86148a69803e41526b601490549ba088c51a36a614007f40a370000474150dc4ac08c5346c0003f60486ea605002360841b94c028013c5463a335b530a003f2051be80002320941b800004d1148e8c09cdb60b748e24646746c437041b9460b0e9ad81f0b022112db05216044227410d8a340161b14d0097cd9ad8f8060002b3aa614007a40a37000044854372ac12be6c09d80001e70243753028011c5841b94c00a005660657d9ce19a1be84afb92133b00837483712be04de153a286e62941b80ca1ad81783081848d6d80a80c206126b6c2508981840c653a600002a8aad9a1ca981840ca6f5320355912d800000052621827a31fac1bcd9b9e1315349ad7c43358d47e2c1a0e088413491d62fca83392f20004cc59e1124993dba8ec596948e47dcd6c00007c926a6438444981806ea8806a7284d70d92
              else
                0x3429805002790200008b300e428cd8c98000288aa1cba2ab68c980002920000149000000a50a98028014a100000a5834de832a98028014619177915a00acb29f26d0e5e404e819f2790138df1ba03d4ac038da423a2aa614007838028dc954c0a0044b0150dd4c01400a140800009a40bc6f15497c06000292a614007828028dc0000298a98140089202a1ba98028014181000013381a0de2e8a61400781802ab28370690a6b610dd8000052520dd4c02801318110d21409d016a8cb5a2dcd50c84ec8dd4c0a0047e0543718137ef013b1930000531d4298028014e1e5d7c56823460000a228e877cd8d18000292c0827c04e92aa6da37286e3019be6a98028014c54c01400a49b6437041b8a2bb2f809d1b6437041b8a2cae38096c637c6ecdb2b8202a9d1510dc0837255300a004e85e45df35497c0600029221b8106e000014c54c02801361a1177cdd0241b84b544812d88ddb1496a89067408dd6a189870e4647f01530280113812837000013445d0d6a931a96261f0e464e56a189870e4647d015300a004e44ae834275b25514d1462c2a6b60000278be0600026608f8180009d8231afd8844b60000268800009883a000009c8229d7ec4267650dc13af8892153adea047d39b98549adbe0600026881567d39b985cb6c0b872cf4a6320811d6d920dc4fa633dcc2e4d6c04a7a433cc82045b286e61a29e90cf320831d011e591730a935b0315679645cc2e5ad8194e59eb22641023b60453967ac8990418e808f6c0b98549a0076b3db02e6172a5acf6c0b985ce8e1b9c1bb20ab0d000008ae03b0a31a0b146155734000002720f2800009840df62a943af8060002b2a614007b500a3755437250000255031097d9ba985001ecc03a506e09750a04d085f00c00056754c2800f6201a1b941baa00004a2044b0864277a995001ebc0204a9869919d0b60c4a387232248080001268112ae11898d16c18947c39193a18cd6c18947c39193a136106e906e20b1ee806a2d671cd511d59f31c04e032d9d9647033a02a308e0259b09b3a308e06740964b14d36c0c6be59adb6838ef2c04eda3750dc608ef86906708914d51397a0001b8a8c12b0b8402a283d25c694908c54723d480009e92ab3caa96f76a787d91987f5328830000000040cf2a847aada2cc94da0b576fd5b8000d19acd9abd199a60606c586e4460629b0d92
            else
              if i < 38 then
                0x34086ea600a005116106e53005002820bcd5eba8dd80000524a0dc04855a89d05486e4a106e388debaa4b9e180014921b8000053108372846f5dd021bb48370ce37512db03b4938dd4ce86c41ba41b82a6ea25b06cec2a6ea67414375409e1d6c0eb609c22741b106e906e234e112d83676234e133a0e5ca451a368dca1b8b2a45346d1bb5283709a0a90253a600002b3a31b800005110ae682a419dbe1bf0dc75cb041460573a1b61b80d052818cb61b493414a0653a637000020a092e28d0a6014009d0d2c2f15c0934a800009b09b46e50dc602f15c095300500292a6014009909b21b820dc51ecbc57067436437041b8a25837ae0cb68df4506e0fcb06f5c29dbe1bf0dc9f2c2f744c2823a321b8106e389719ab83268c0e84b25c66ae1cb6437042f217883726670cb19b100a08e8c370012834e1b8432f502321a4a0453855425f0cbd409c8d000012c4844644af0a18970c22a1b0895e3c312e1844644af0a189140b6d314d00001244000012a1530140095080001218189699a948844644af0a18930c22a1b0895e3c31261844644af0a189040ce49a66e8255301400910f8b188a342111912bc286258c22a1b0895e3c312c6111912bc28625a0c42c4d34845436112bc786248a980a004916d1b94371825871025088c895e1431290000252d90dc106e28af2c38833ad8844644af0a1893830a2451ae5092c49a6800004e85b1088c895e1431230642589025a39e0c000ae3a90dc4a906e33c25890674da37143724271d92c4853b46e283701ac8ec962439db68ddcf06000564a1b8f13c259b74f1ce03acf096df764e7468dc22f45f4371ca39c30299346d1b845e8bd41b8958e70c0aa5b21b842f217c83729558e70c0ae759413c946825000048844b67cb4d04a0000962b3b2e41292234a92cecb90cc967a6fe453a08dfcb4686d1b94371823df9049a1b21b820dc51563df90cb40e94ab1efc8a763307aa550dfdf91ce8f80a151681681a0001e3a0094c2800f1d00480fb682320d18ddf051912b2861d2200f0ddb8154951c1f6d04e434637000045d01530280117404644aca18747802e0dc000116a014a8e0fb6827231293ba72916d0000000134b8a110906a9466665a9466487ea30300000ae86728ab4e742b0a4b6ac8afe527abb100543b4aae05ca90c82a4720cb255428f4d126d3788c964c1e8a8444e2b8e08e3a42aba092d94
              else
                if i < 39 then
                  0x1a0000129404e1ba98050026d02d0a734152980280144545b1653464c000149464a630a005263260000a183193000052418d3e174a8464c00014104aaa45524000001450677526e809515a935b3552a96ae902762b38d74833b656efae90674da37283701aed204b643748370766bb4833a022315a8c98000288aa7b466c29170000a4b3269e30274032c69715a000000508689173740aba96f570273328a2bd5c1996bfd5c09d015697354c00a00567636b5702721ba98050027208371c5b3e6ae0ce873c60004cc131686e10a506e0194d0aba630002620928750670184a92e786000525d3180013e100000a6229419c0613a1d3180013a15451c19c0632c339e300026c20ad1c19c0653a1cf0c000a22a8b9c0dadd40c000a483aef380c2740e78c0009a20e43ce0309600001390338a0ce0329d04a0638369a000004f1030a74b6a68e80cf3858276dcc40004e5b0a738e3e5867401472da6b6c21bb08376305232c12db086ec20ddba0148cb04e873c60004e869441ba41b81929aa9b74c60004d84232a8cb5498c980002926dd3180013210a4aa32dd3610b543212db6c00004d16de8f1396a864676db73c60004e5b638ce5da4ec94e8603532d3436a0a466ac84b0000051168278cd5919c30329d50dd5929d6d8058beac8cb6db613ce58beac94e8a850305560c37512340000129812980a004a604000048101c0960c3755268c6ea600a0052869400020980a8aa304b061bab94a6c0000ace800012e81186ea6005002a88000050c1546460ac1836a046500004b60409918398860da831a60280125811437d0c8c158306cc20c79e0c000ace8837241b8c8c158d156cc214763041b883712460d83850ad36ea858eca78000144550c371288c12c89aa94a980001493619898c12c89ab9d06c86e106e28c60b38a26ae5b09b18398a215023a0e786000511551b92a86e51582304b060652e7a981a8014953005002924375300500298841b94c01400a182a2bc60960c0ce6d5f20866fa0080000007b57c953482a372d2f48491c4a51294380001a191211a5b9bbb550b0b1a8a92da795c00011cd1808d5d55a97204c199bc94e138f2362192556a4749a8fc8c3d9e0ce6320256052d91
                else
                  0x1a6cc6ee1ba963124e07464b15177acc3a9086e0cfc344d36c086e437079477acc3a9086e0ce540216d8637c6e25cc28ef59875210dc19ca80c3adb63770dca7d661d484311467e1a235b6cc264bd661d484311467e1e268d820dca8112f59875210c4519f8042d80837106e7ca844bd661b0c843114672a070eb6d98844bd661d4843b528cfc0616deb0445044bd661d4843b528cfc0a1db02d5044bc3261d4843b528cfc0e1dd06e89e85f4373803485f8bd17b0bce01a437c6e8ddea01586e9b80d21be3746ebe028000e7980161bdc0d00003d74010f80a38340bd8684502b31146800004a1805cf18001310445c6fe28000406401e1bbe0aa48589a6800004a0805cf180013e1000013e1c6e000027a0a98050027a08000405c01706e000026e809330e204a3230000567461ba9801400aa2000026d80aa12b30e20ccb1b2b30b2b853b19180002b8ab292b309e21537256612c310b9d8d959859d485ce959353c429d18df954c028013e1383728631a09346a04e330c63432d00000144404b598631a29d8728ecc318d1ce801b308284d14b5b14b6b308284d1cec538b908204d004740000249402e78c0009ac0ac2f0dce0dc10559b193000052869461b800009fc0d8a3695012800005185501858c980002842aa6c18dd00000a6316d5365b7ca04c29170000a48097d19ba009634b8ad000000298d122e6ede8542deae04ed1ba86e00000a10b062cfab833a02ad2e6b636b57027ad9f35706742ae98c0009f09283b615525cf0c000a4ba630002742000014c434130ee874c60004d85862661d61b9e30002642076a61089d0dba630002788a34c3ad8600002689a3ce66842276181cb3b47d099d003a4d29a6cc376a077c3412d019a3be1a19db0d929a3fa84d14e865018ef95a132a10e829477cad0a9db50df4251dd01ad0b9d81eb9051fa019ae08118a3a49819b2023a6cda41b88fea1ad0a96d94376c3e3fa86b42e6c36f3147a1114000000b58d8a7b6f7f95747b78464159784a178b1b14d5b8d8c8351c8acec3e2c0e4724320c800265e93d20e87d28a504d1a88c90a15e520000000142bd0ace91c16105dc09941bce9aed91
    else
      if i < 60 then
        if i < 50 then
          if i < 45 then
            if i < 42 then
              if i < 41 then
                0xd3610dc000013a1906e4a8ea6b5a14375400004d8741b8cae86827604965dc6867021256c08b0253a60211d2b4225b6a1bb41b8d5d2b42674d820dc37f6e9a6c01c747d68966d80775747d699d0904a340628f4129a00000131054b1892701d19310739416a1118000567421b95106f4ab52f20209d831b94b1892700746558786ea58c493803a32b2a72ea0c08660dda65e44d699da963124e03a32642186edb06e25e4f55b54edc2230000ace9c37383712f27aaba7b9c06a54c14eabd7823b0083719791f426742834169a6d886e5441b96750c0412cdb360795d43010ceb36637386e52d43135a65b309abea189ad53a0000f9040b2d943411a0a26c1237941437c144d8a4d9a00009d0ce5800027420000f30412a461be0a26c729b0b452c6249c01d19544ad20430fe189b00460430fe11b4d8063b0330430fe1aedb00c7400e0c3f862642008a906183d0629784051d0102087a0c53100c4d009f0821e8314c405161516f8410f418a62038e84c0d01cc1a0986830dcc5085885b06e31a143752c6249c0e8c9782a58c49381d19210741b8000127810e453550095757b935496c25352c6249f03a3298aa737f204eb6c437020dc00009483208dfc812db63714b1892703a324e0f0dd32aa37f20ceb663714b1892703a324a0f0dd324cbc812d6cc6e2963124e074648c1706e34932f20cec437020dcf12864cbc853a14376837f147551ad8437041b800012a1589eeba6b610ddaa41b80001261129e3512d6ce1b8000028889653c6a669610cf1aa9d005d2820dd4cb6020dc41b8f7a8a9868d78a08e850dda0dc6151ad820dc31b0e9a6cc6e70df59096310896b66371c1b8000051113cb1884cd3c21c62153a00b729e1384cb5b386e1aca784e153b00cf58433c270b9d6c21b89441bac9ea2914f5151e123c000d6d6607268966a6c76345306fd946d23106867e42b282ac787e607d612c7a969108c909aa0262e249dae6afce71b171aad000010336fbca9b676cd296c54de2c18ced84
              else
                0x1b95300002921b0eac73f2cce759c3766dc63bfcb3296661b9b58370cc63bfcb339d0d5c73924632db63752c6249c1d19121386faa4ec73924653b0c1e7639c92dd5ceb6d8dc386e351cfd8d8ca5b6008d98e7ec6c673a20dc14b2868097665b468c6e14bc371a9d9160934637000001361706faa7e7645865a295f9d91629db6c0952bf3b26ef39d030bf3b255aa96db070df86e4e4be764a8f1411d1c37067644811934182fcec890252db60e1bf0dc9c97cec89362823ad730004341d1786e20df41bd837c4edb41a360c0010b044c0c87bb0336805389db6868d830004241130321eec0cd601c0936c1234000041c15594229521049b61939ac2ca30321e7f160ae21ae600082820000272d706000990b5ca58c49386e8c9909ae0c0013e11abb0824db14b5cd616518190ffe2c13a10e6b0b28c0c87ff1609e2e6b0b28c14b198487a4ffffb2788b28c0c87f8b040c14b42093251149ae6b0b1940c87ff1609b08735858ca0643ff8b04d1735858ca0a58cc243d27fffd934458ca0643fc582020a2f2c20932511ca1c20000272a58c49380e8c9c800004c84e49e584126d8e7400761049cf9949a008fc20939f3394d03420939f339d04841279ce526801c761049e739ca8e1e8fa10893b4538247441edb4241a01c0e71edb4a43401d0f4671da6804468083f87a338ed340a268041fc3d19c769a05141b8d106eaad241fc3d19c769a071db6e1b852c6249c01d1959e1b94920fe1e8ce3b5f3448edb02907f0f4671da581123bb82e3721bd0dd86f3035f0001fa80812e0d7c0007e6021b055c340000fc404a15b0a54c680001f78080001218152c6249c0e8c90c0800009640a669089800051154a58c49381d19208121b99441bc8ab5a1152c6249cc3a3292a58c4938074652400004bc1c6e52c6249c03a328e0f0dd4b1892700e8ca10a8c885d03c6e52c6249c03a328a0f0dd4b1892700e8ca62a614552c6249c0e8c9582d483710d0537606471a020613a052c6249c0e8c938220dda9daad0000125071b80000288a963124e01d194a1e1ba0519b7646080000292706e34b92d13a422600014455386e706e2576eb6e1430000a4810a782b689d6d80862b6896d80d2a818ada6740a58c49381d19221106e3855a0000258e37386eac0af30ec911c1b8d214422653c3716c13844e81269469b086e7288371a9a535a75f664e16a800000031a5ad9a49a12d22151428b898a41cb3c3e1d19d188a469b2d18dc9af07a3e1b8d483340523b2393098735a9689e3e2313d70b1a94800172da6adb74bad6b46272cabc7a6e38930d92
            else
              if i < 43 then
                0xd6cc0000258d0de86e192ec4cd359840dc7135b61765d899a6b3081b922db660aca2cb60934a8c202e0b1d6c0837106e292669acee906e288d6c52c837906e2084cd359dd20dc71361130000a63a800004d84a0dc46084cd359dd20dc916e1430000a22d04ba3040934a8ce905c163b14746081269519d20b83474650de86e666483a4d2a33a4112868b6c6dd837b06e243241d269519d208943c75b62c1bd83702133196b3ba41b92269b6c64f440931aa8ce905c162db63747a20498d5467482e0b1d12c60063d803701ad760007b700b702e2f217d0bd85e70345056bf0003da8071b90de86e240ac376ec1a000100c05ae600080602d7e0007b300e3721bd0dc000201c02c37d869290400080202e29215614ad8d000025891400087c0c23800049418454b18927c3a324a0a11c0002470308e000124811bd314d000024890400087408000123054b1892703a32460800009140800012381325a66a524500021b0308e000121061152c6249f0e8c9082847000090c0c23800048a0536934cdd1caa58c49381d192e10429988a3442380004a861152c6249f0e8c950a11c00025e0990b134d0a82b4b0e204a92a58c493807465241a7961c419d01a5257c41963415a79495f10a72ce5b24af8873a34c4c87c17ef0c5d0048a00041604423800049411f0e28d1a62643e0bf7862d8024100020902000009182d3439a68d31321f05fbc3164012280010381108e00012104d09a1c094a940000ae3bae370ca706e39e13438332a500002b3a034e4ca1c19c02c61932870a74059ed043833804033da4819d8d33321f05fbc31340100bd3de0c0c664f8700078900c5f0e000f1201820004241377b28d0a58c49381d192e1e5260c00c49005bc946804e0b2e412680794165c8653a600002b3a228001010556a534b282cb914c500021c2069418c165c8e6280010a10d2ca0d76f239a3e3c001fd80cdf1e000fec064f8f0007f60307c78003fb017c58003fb018a00041844c580187a00cf25fe786744500020420785f968d114000862185f969a10dc1662f904b41b8af98be433ad7e0007e2038dc86f437141586fb7941a2963124e0e8c8b40b4298f770007de02bbca1a00f03ede091a0303ede093653c0000a22a862a963124e01d194d05a2aa1207dbc3294f00002920000149000002820a963124e01d1941054b1892700e8ca58200000a58344240fb78675caa58c4938074653844add07dbc52d152a3b5ba0fb78e76cc6ceadd095778011d1504ff56e8664bc008e4f56e8664bc018e83876b743325e00c62eb0fc7ed4978031d94f0000298ea14b1892700e8ca30a1207def3296e54c0000a220d0fba481f7bcce7ccd6ff6979b0000000024969a1c1eabe296df221dd9d90fdfe46388cf3085478dcbe1b1b8623d1aaf56ac8414ac8d86231412891a3019248b256b3128863793542260602b5b4e8f44225134784521284db2d93
              else
                if i < 44 then
                  0x1b437022715cc990d21b945041b907b938ae6548da521b80000918248371d3b938ae65c9a035000301e0046464ae4c573208a88800180d003a763257262b990c76d800009509c1b86c64ae4c5712f147401192b9313c764316db0000139024ec64ae4c4f1d91475866daca57fa62b99044d6d9b03b94aff4c573218b6d9b6377bb295fe98ae6451d083705b92ab6b997235998c0019fa008ca5726bbb99044d6db015652b935ddcc862db6db6c4b3652b935ddcc8a3a20dc905706f437b06e70347a00078e023cc849b033d4012dca5068f4000f14047990936067980372943478ad0a0001e1808dac5d0c33c40129c9cad1a0000096820000496054e110025a080007820236b17430cef004dd252824d0a702200518400009240b2b837706e51ba4a50ca536000056742b40800247022bc31ba4a514ea9c04400ac9cd8637494a3994d8000159d14080024a09c58637494a39cd98a1bd0dc327284375214008e835283718dd2508329680000970800002888837106e40bf1ba4a1067349906e1f8dd09c081808e90898000531d4906f20dc31ba4991c19cb7b0a180005110214e1ba932706023c22600014963e9138000a488a70dd499383031d6c160dec1b81ba11d93830116d8d992231fe0870673a3943a251a6c50de86e2cfba2d340906ed5bbd9104b63686f437264b764413385bb1a0c674d850de86e98ec9fa12c02703764fd19d0a7088012e1e526651a0074c99b4d01adb59330951114e02200565b60dec1b896d64cc6760041b883728cb6b222854eb3600002489437a1b8e16a62998cb36538440094820dc41b8a2ada98a6653ad8106e20dc5a02c5a35b602eb6038849adb66d8ddab6c071196db6db6d2f3d6d80e253a1af281a0383eb784834107d6f090d14e11002560ac5706e43eb7848d84580004e8694628556c3eb78c9b08b00009b0800009b0800004c4129c110026209716c3eb794b6a7044009f0c2230000ace8000024a0d0de86e55c65c5b0fade73b60c41b883729c04400acc51510cb9ea78047402a2d87a9a0408ec04837906e0a8b61f3b681063a66525b0fade526b6db67437a1b9b8ce4b61f5bce5b6db3106e20dcd4aa72761ea780471e72f456098500000001ee0ffcf87c8fc6956bd2b954bf5dffbccaf8d147afc434a64d2944baccb2c4a2447404d2b4e344b29317d5b75814b872949c385e54d8df97ab267ecc74dce70d83
                else
                  0x692a8a81000419011e16041b58b3a188320256c6800012c611c0002460a2400105c0508a9da20048c1423800049a06241b58b3a1882e0237a629a000049100002420a0400105404a7088012104000049606041b58b3a1882a0264b4cd4a611c00025c28900041301422a7688012e1423800049206241b58b3a18826029b49a66ed2853844009508e14cc451b08e0001261108a9da200498508e000122813216269aa8056961c4094a708f80005244a708a9de8801490a3cb0e204e80d286ee20cb00769e50ddc429d50e26121f071fff18810028900040501211c0002560c4836b16743101404ae3451aa1c4c243e0e3ffe30fe00502000806022041b58b3a188060268e34d3543898487c1c7ffc61f400a2400100404ca84700009383120dac59d0c4010134238d025241b58b3a1887c0b5500061ec00eaa19e11c68338cf08e75794c3604d94e78471602530c811b0dcf08ef43d4e8000042e04a86d62e8618730024a990deb9a0cb6c4906d62ce86215024906d62c0e862988001871002920dac581d0c525a2fc37ae6853a01b86f5d96652db8723090f8a8fff8c368016195728a8733090f838ffff908813547e1bd76599ce8070debd28ca5b386e3706e9f86f5e94673b22a04001058140836b1674310581deca3400009382ca89000412048906d62ce862090256afeda680001250400004c851200081c094e0880132144836b167431038134abbb04a5000048c1d0a94d2cabbb0cd3822004d12370a1b8e29650d37629d2caa82ec53a00004a8512000878244836b1674310f05a5c7b049a9400012610d4ad2cb8f6194a00009108d0000051134f2cb8f629c000042413636b17430c2a8016b8b02bb842f35a0147460d5a10bcd680316130b0356842f376111c7543818487c5c7ffc613c008e1c0c243e2a3ffe309e004c08779b68a46b280ac08779b68a4d000013210a7044009908c13811bcd680116aa14e022005510a6282702379ad00638607ca4811bcd680119c886e1a41b94a0942046f35a014740ce821de6da393400004113636b17430c208016b814ba11bcd680316db3ec29742379ad00a3a4374906f62dd0c3c70146e7820078e02c37d834a71100227023850dac5d0c307600530d007b1a0366ca7800014455a51628aba53c0000a480000524000028c229c0880146100000524128be9294e04400a1085a62bd54a70220053146e00008d826e86e6e52699ba9c04400ac843753888011904db106e1cc574c04ecdb6db00060ac008c922c7013b29e00005185940a3456db0d000609c00aaa23c34ddb30dcd60dc1e160213b61e83cf43c4eda86ec03c7c74f33ad91bb00004584dd0dc351469ad91bb00004484dd0dce8a28d37417d954e02200565a706e685edb0dd4e2200464106e29c26e0c27f2352f659183400139328b470b4ac1b260623a85b8e3aa01712a5293b191cc146c5843acdf25f3b8ad505e3bc8000ae4351e3438d7e49723ca74e9b82171280000ab869b2b44cc9cb6966484d2cc32a8cf0d93
          else
            if i < 47 then
              if i < 46 then
                0x3dac9460532127b360ae21af1400132100001396bc50004dc16a9ee1c8013216be80020880b5e28002610239c4569ed64a3029909f66c13c47b5928c0a6427d9b04d417b5925460e29909feec13c5ed64a3029909f66c13f0651814c84d9b040f014aed29a7b591940a6427d9b04d11ed6465029909f66c13305ed64552838a6427fbb04d17b591940a6427d9b04f418ca05321366c1034051c2db5a9c800009882a7044009c800040b01000013b04f24fe4dd7b591940a6427d9b04f85ed64a3029909f66c13e11ca25344a68f6b233814c84fb3609d080ac6d45af6b233814c84fb3609b0869b56c4413b35ea0b22219d035f400100405af140013104d7341b4d00a0dd41b88c34184b1bdac946053213ecd82727b5928c0a6427d9b04e8651814c84d9b043a0526dc61a0c674006d994d0038266d5380880159d0ca08cc27583dac946053213ecd8268ca3029909b36085409ca5040388cec052bf080e253a024e5342a14e493b5f36362c002927cd4c6ba3d002925349276e80c1074e12c03ad2083a719d02c5106e20ddc10039c4015b27874d039400004e41906f20ddc10039bc017e84e112f6b232814c849ecd82b2f6b251814c849ecd82b26bc14001590000137074e50c00e6d0044be84e133a4a0ca08ed3854ef6302990966c0f240400001421386fc375622514efb4e173b8c0a64259b03c70131c1bb0525b36da61023b6c00000a22128a767a153804d4a01ed3854eb66c6a5e945c9c265b36d00000288b5f28b93854ecc06e78bf0bfd30811d001368231eaeb408515ecda08c7abad021c740d641bc8374118f76da04089a005d08118f76da0418b66c0767820463ddb6810a3a03837706e0231ea0eda04189ad9b074d8231ea0eda0428b6db605dab608c7a83b6810e3a31a53212cd81eb027834c5054c34f831a53213b36088823e0a635c53213f76088821dc6800011e114e2200478499a3e0c694c84ecd823423e0a635c53213f7608d093a8ad634a64259b03c2040003c20786fc3755493f5371a53212cd81fe080007f82e0ddc1bea9e70d04d38088015934cff8d44edb7c18d29909d9b04510000451041b883770400e3b0075467c41ba99f831a53213b3608c80002323820071c80267dce4dd54e84de50d01537946800001e60f0df86f4aa5bca6800001e20eae0ddc1b800009b0afbbdad1cbeaf04ed981c9672b78674307eab0612db3031dfeab0633acd82a79eba6b36621272d44b6cccdb64a49cb533a42f4906d62dd0c3d280717a2f4a0561794c132240d21bba0a920dec5ba187a300f0dd1bbc1003d180586e9c3e698265483486e000106c05241bd8b7430f4201e1ba374906d62ce8620d80bc1003d080586f87f3cd30990443dc93e76a71b940016bdb6f568cd3d9ec628025460442526b2c6d21b16a2856343c272863a61250b03a2317897200009a8aca9eb2c8b6c29e415ead633d36990e35886c426041894722e1d8b86a4154b8a792d94
              else
                0x1a0000024c27b559353a1526b00002442a88dca0dc0000888231559353a172db000000a48e378ab968701023a6d818ab98ec701022db0350d15731d8e020c7588dca0dc00011210b34d4e8548d18952cd353a1726b6c0ba2aadad0e02045b6308e8aab6b4380831d603a61ae450263400009382106e6511641b95314d19a8253f4cd600000511356f7d3013a86e1bd32d303349e00012e194f0000970cd0000970c2780004b85830bdd23832d000e96d34009aa38582546a8e1609d6c50dc04a4b4d6db00f5c90904b6d82931954b218486a5c7dbff252f75c9090ceb0198d146b3038e34d341504638d025804aab58d0274350dc231c1890cb3286f4370eaf18e0c182b9d017270890680903d57270a90d0207aae4e1523632c00013616514e08801370786e714960f55c9c2e4d233c00013212a0abe80da128cf00004f10000052453811002925d7d01b4674086e53822004c41241bb820076b80245f406d1946780002720928be80da53a01f37036849ad4089b70368ca888f4c552a6dc0da53994a9b9f41b4e74cc74d3b81b4a58c51d34ee06d39d0d686e283700d21849ad9817b5050690ca5b6c60afbea0a0d219ceb6620dc906e1b0690c64d6db041b88370ce7054a14ba2822db66106e20dc51ce0a94297450475afa0008620220df105e1bd0dec1b9376741a1b0a00085e028190936064cc00af1bb3a1a1b0a00085a031814c84b36079700a06424d819310038dd9d1a14e0880131405228a0b60dec1b837674d7b591940a6425ecd82820bdac946053212f66c14106302990966c0f26016bc28002820aa22800079300f0df86e000026e0a8ce1b644bdac8ca053212f66c14e17b5928c0a6425ecd829c31814c84b36079100b5e140014e100000a48000053840003c88054e04400a4f0df86e000026a0d0670db2275ed64650299097b360a50bdac946053212f66c14a18c0a64259b03c7805af0a000a50d2800078f00b837706e0000266093c5cdb265aa81ac837906e352c4e384c8c9f40ad4f1736ca9c2ea78b9b65cecf5437a1bb943003aa401343ea9e2e6d973ed64690299097b360a22368140014475ed64a30299093d9b0564eda9e02a9b65cfb591a40a6425ecd82921b40a000a49c3c4f1736cb9d004e527adb265a004f693d6d9533cabd27adb2e742acb228000413011852959535275368952f6000000016a6d9d2539b8f539346c7da8c528e33600001118929a1d4b92149897a02d149d9b57400006096a3563037493739394b444a53706e891463210bb2fe6a542314741956371c0ccc92d93
            else
              if i < 48 then
                0x31b46e53910020880800009883437000012281a02548604eb25346e53910020780a86e000024302e0b419a6b53822004f1321b800020680841b94e110024102a3cda1812c00004d13d46e53910020580941b8000097822de6d0c19d9b6d437a1b8376b26aed921411d6643700004070108371497086049adb46e506e000025208045c21832cc86e000080602c20dc987c5c21833bad2886e041b94e110024a0c0ed53400004d10000136184580004d84437120dca70880123048536ea349acae190c24352a3f6ffc9cc293595c3218486a547edff939286f498cae590c24352a3edff9210425142d13ad886e241ba9c22004b84e16dd34286f390cae590c24352a3edff92a108e116896c3091d8e11699d621b8906e538440091097edba69b50de71195cb218486a547dbff25880afcb44b46d8957457e5a6788ba2bf2d53a62886e00008340d8a32a9643090d4b8edff90681106e352c4e3a64641a060b0a8d00002420c238000484110dc00010581000025208caa590c24352e3b7fe4160641b8d4b138e991905814aae2112690898000531d46552c86121a971dbff2090208d55c4265a21430000a2243371aab8854c28600014931edc6aae2173a2a051abac242a549600004b1052a635758485ceb36d8dcdc6a8f6c242e59b6c6e51a1aa768200811d10dc00010b04946552c86121a971dbff2160c8371a96271d3232160a96c3a34608a965884c9ac0196954b2c42a58c0a5a552cb10a9d8470000930b2841b80002060a41b9d387468212c0002442124e79206942e4d042580004b111639e902901022f405214b1cf48148083184f00009489568639e902901063a00f27f06942e46808fd7a7e0a404089ac03abaf4fc14808316d9986555d7a7e0d660438eb1b8000795802706f482bc1a000084e02082ac1b8c3445585031a12400025c242c514d1289200012a12b58a6a989a0000126154a72ea2809a5d773419a418003c740100f525d82746da37286e000046606027345012cc41b9a41bb820070e4009567345033a030628da5041b8c5906e33c19a69b3526800026c248f9e0c096c00000a226cd00004c865ef9e0c19db11b94371e2f4cb3c1853a041593c1832d8d1b94371e2f1593c1853acd1b94371e4b486049acda37141b8179690c196cc6254abcb48614e9b46e283703db960935b33232e7b72c32cccd437a1b837aaef2ed921411da511ba86e000045418124a371120051694f0001769c63ae0d873389dce6d0b29ad363734a764f05b09b6ae8c45a1e188a4557d0d4803d46c80000000d7b286b751a558bd3d2c59d79256700000001cbd9da383bd7635e6528125f68bced93
              else
                if i < 49 then
                  0xd1aa8713090d838fff8c25400596550e26121b071dbff212808ab56d410f4690062a22a1c4c24360e3ffe30930017a59543898486c1c76ffc846022d556d410f46900a30ddb906e3aaadfd421e8d201c75b06b2a8713090d838edff9045d5b7e843d1a4028b660e2ab6fd087a348071d50d86121af71fff18458009c3618486bd47ffc61160025c1af0a0ab86800022d0253888011681171a0ca000105404c5000610a00362a8e68000009908000413010000131054e088013210006106002000027209d22b4ad325d26ce980000accfc21d2026600802733020081a0330040136153a61180273320060fa00330040133052ebef9ba0000102c04942299253400bc7d25a837696a189c7099193a17cbe1209d98dc0003f6c0138372e5b032433a061bac1b8025341c3715b016b453808801599802009a34bab60109db68dc50ddca1801cf3002717d56c0233a0a7044009908944f5340174c93f5abcb20789db68dc0000139a1b8e1a86c81e675b00004484437020ddc10039d200468ecfd34db31b80007e3803c37288a0e9e25b000045110dc483770400e72801d4f8a0e9e676d8dc0003f0c0170dd43a879d3cce851a2868000041204c500060b200362a88d146836c4c6ee68126836ccb9ac535b061beea00004941b06e25d45013b61c376a9753c6a67667437141b9975041baa9db14370cbac62133a063a93d812db16a7a93d833a1c3718128d6dc3618486bd47ffc608a002d1b943712a380b4d3030006086002611c0212db86c3090d7a8fff8c104005a371d0dc99143804275b60b93d4681a80a4fd34db86c3090d7a8fff8c0ec005a3730000134686e184c503c4b6959d903c4eb120dc53874f126b6743730ece1d3ccb6c06b75d9c3a7a9d5a0b8dc0003e5c0170dea8154deaf683400010ac071b80007ca802a7220042b013837000085300b04567dbca434a7088012e81000085100f42ac1b84dc25cf4f0088d84580004d85954e0880133811c281d370973d3c062695109b000099090cf1d370973d3c0a2a4c226000149109b00009e2533c74dc25cf4f028e8426c00026899ef1d370973d3c0e2c600002722349ef1d370973d3c123ae5033a6e128ebd3c0a26aa0000274225053e8e9b84a3af4f038a92000026c200000a6229c088014c4677474dc251d7a78247400004c84c6616ce9b84a3af4f048b6d9a37000004d41a1b8e0e0967970a9ab4780163ac68dca722004130100001330686e000024702e1d1c65b84a3af4f048b88d3b6700a3840010c8799d505261888bc7a7889c9b09278a8e120000de6e60ed0696524add20eb2ee638f8710000064e086ac7e5a665340b14c4e53905679000008a7d05d1555aff42eee6a50380f143cf0d94
                else
                  0xa0dc1c9acee6aa7845614310c6011799b3755a1b9ca1801d970021698762e8090dda106ee0801d95002b338290898c8c000159d041bb54837218a5089d022e142a50999400022b80a4a7510022b80868334d8c8c000159d31b8e0dc0201a5099c0354e640d2854e800004298079490a6494d061bb5000013381b06e2495a05e7292ddb346e50dd6e189470991932100000a4d055a4b740a1b833e1d41bb4b50c4e384c8c9f824713a113f651d0e742a740c375837004a68a570dc45b601096829c04400ae2d40018788008a4b6c0233a018394b6c0253b6d1b8a1b8e0787296d804e76323000056400011c8110dc083728692db09daa7000023702120dc349669a13b5ce829c08801421128179a70232f5b6aa3700000298d0ddca1801d6b0027094bcd38129db621b8106ee0801d69002518c12f34e04e736c86e041b8a32979819409ceb6d886e0837144bcd393b54b6d886e3106e50979a7276a9d053822004f85ca27a9a3505e9eaa2235a993f76a7110022302d1b8000026434371c2d1c3ec5aa7406f6dbad7cf62d133792cbd699d0000100c04e529e68000080202d4000027427a88a86ed06c2edb0000454121b820dc792e036eb6c86e041bb8200752c00a67395adb21b8906ee0801d490022c59dbb6d813252c9c13a0774a6814376a2e95a38cd75bb621b8c41b86a72c343cceb600008a221b820dc89b20dadb0000464437041b943641b761000104812004010060167c74f121a000040e06452caa1c4c24360e3b7fe40e04aaf8e9e246800010281000024e0a4832a9713090d838fb7fe49c12caa1c4c24360e3b7fe40a05410cf8e9ea4d6c000021e80aa000c2b4004954410cf8e9ea5b24832a9713090d838e6dff94c543898486c1c7ffc6156002920caa5c4c24360e39b7fe524b2a8713090d838edff90ec045af60867c74f73a0dc3718218b1374f72d830dd60dc7c118b09f5e08eb60540219f2d32d8c17bb0433e5aa74350dca80431a04b6c6370000052786e88f410c6833ad9b02d0218903196db6437041b902581340633ac18a31f674f323583613778fb3a7b92ff527c64020280000001d2830433a1a3c381ca9af92cf17b917c00006e810c70bf40d6c7611cc6c2bc964a55000050111194a0ac97b437381c0d17102b31c5e3cada7697e0134ba3b1f100da422d0ec892d92
        else
          if i < 55 then
            if i < 52 then
              if i < 51 then
                0x1b000024d024375381100292a711002308080000298a9c08801490441bb82007036002a70220053415a110bad80001258121ba9c44008be025420ddc10038190012e672b6a7088012481a1b800005243943003817001131676eb6e86ea800022d80894a0ddca1801c0a800b8aa595b620dd4e04400a4a9c44008b2025381100298a41bb82007026002a70220051417152dbadb106ea7110022b80a9c0880144520dc66e5b5b6c6ea7022005243e1bb7ac46cb04eb6c41beaa7110022980920ddc100380d001538110029c2e3836b6e1bb63837d4681c184ed981f0d038dd4ceb6318c6383096db86e1c1bb2f918e0c67580001250486e0106ee0801c01800a9c088014464f6ab6000048c121b8041bb82007002002a7022005268f6ae8a708801210686e251ca1801dff00270ab600004b8486e00000298e883770400efe8015a5e61dd800012a1106e684713a113b6c383700c073a133ad841b85520dd69c3adb00ba68a5089d6df0dd8706e41a50896d9b61d0500d284ce832d146b46ec000119813e5a1b9457a5a29ad1b92b000046204c00004e8541b800004cc146fb6812f580000531155c5cdf6d0676db6d971737df6f14ec00000525ae6fa99914eb631b6e37d153865b6db6d8ed26fa2a714eb1bb0d8d1b9464412bfde1ddf003c37493f6dd35ba1bb6625fff969966c0d8d73827a81a0475437019c11c110a935b305b5670470442e5b6f1bb1c376f2f54e09c200408e8059943401c6651a0ca4a9d3369aa8137962448d86441abf76f132193ba6612a4000052654c0000a48000009e24e1274cc274000009a240e374cc65b0549438dd3329d330e9cd9849a14e04400a225560dc474e6cc65855363a736653a286e60474e6450a96db05b8e9cc8a173a045952e1b0c2441aa3fffe438458943581d18946b305d3e62d35b541277cc425b32537962b225c36184883547ffffca49219df3119d678dc0e1b8d4f0bdc465b36cda6199cd27ee273a740a437c6e8dfb81586f16941b982c2000206c024008021d402560535a121a00008e203080008190094e2200471014008021cc02c6be0a6b4a46878a00010e2016850006242002382a8c26be0a6b4e4d0000013d0400021bc02000026b02a7044009e82000c47c00400004c5011a84df86634022a7011002b42c37da50000130c06c1b815509bf0cc680c76323000054c129c04400ac894942aa137e19975428e84523230000571154aa8434fc332ea871d538880119404d1b9437728600767400eab054c210d3f0ccbaa2479772a66aca2bc0015861aad55184e1d9a24f1e0d0a2b457a255d20000b68892689a8038e56ab48ea084953a8f00000928892d43a426123249a725ed8688c7d07f118b46aa929930d0906d2be48b655a1dad2d94
              else
                0xd1c29b1500045e05214d0a57c68000091409242c9ed1b0c88457eede26902000048e054e110024502000024b027cd14e04400a5089694001908800874a6c0000ace805c0f0ba61a4851ccc88457c2de2630249c88f1b3800025a089a9d22004b41490a3999108af85bc4c204e5fb9ba70dc0809560dc1100b7463754c2cd728b864309104a8ffffe49c1d6511b9464412bfde1c45800f0dcd5b55ed6166b945c32184882547ffffca4bdac2c9738b864309104a8fffff949000024a090dc020ddc10038890017b5859ae5170c861220951fffff288d136afb5859ae5170c861220951dffff95211c3730b35ca2e190c24412a3ffff9230745ef6eb550000242090dc041b8964caedd52653c0000a4800012e121b8083700000531a32bb7740000950848372aef0ada258c6ecdca23728c88257fbc387f001e1b94a5142d13a1af0a000a22a8e0dc3956d12f6b0b25ce2e190c24412a3ffffe525ed6166b945c32184882547ffffca4841b80aa3956d33ad841bb024deada65860c65b04deadaa6dc3128e13232688d8a8002243a3ad1468891b8c88457dbc3873001362a0008e2448dca322115fef0e1cc004af4e28b322472322115eede2288a448e464422b9dbc45115a448e464422bddbc4512b0891c8c88457bb788a221523919108aeede2114032890c88259b83ea2004fbd65ec9d24a11b000843009b15000464708ac28620b5002890031e900182e0cd1a4376c28002104038dd1b960b0020082cc00b0df8706686861570a1c162020089202570e0cd1a000024102000025502a708801208100001214062020088e0270e0cd3453811002860d298a641b600107601207066a53600005674a81505838604e8a7011002b22092c1c3066536000056740804b070c19db574704b070c29c6e00000a49be1bb9a1c12c1e96473a003b14cdada2c5336c6a058ca07c97309d1a826c7316a889a2c238c4276c6e60000f98801386e370a66788ce80524f71096d80001158133000638e003ab30927b88ced841b8cce124f611ea745148808022702eb451a1728b86c309106a8ffff1f27002641b60010360145a29a1a8ca9b0d69aa22d000005085690d68138d9cb521874a19d6c00008e82363c860d4825b3d242cc6c6a972309108b8fffff9491b63774306a433a0819332096d8000117046000c6cc00754290c9990ce1b675a4326243d4e98d1b8c88457dbc383500131a3728c88457fbc383500108b1010044c1e9c51a022714d14e04400a626a26c94e6b4f490b3531a3748c88457ffef14447a4859b1a3919108afeede288893d24a702730a3d24a706740525fce096c6b6dda925fce19dda450dfce29942360010e40438456143103580144040119e6c51a53888011a405105a414c836c0021b80a03143530a0ac2ce18123400004a204538440094409859c3024d6d4e110024f028dd52500004630158b437728600703a003e2ad0e1670c19423ab62988c38700000000cb0b3892908c81409e1bea8c9bd525d5419664e2207e3f9ef0a9bc5d0ec719282f8b22d0783bd0000000029213f2e34772c884d4db83553395bb4800002a42101f41d2b410602b1f8c146971e1e9eb2ea3
            else
              if i < 53 then
                0xd0637106e89f510cd549a0f06e30370e93ea219ab96b56380a0015c452d7a9ea230a8119d08c2b9b0cb81855136d637106f4370c1bb83cbd4f51185418e6cc6e20de86e183761797a9ea2da8a851d9b1b8837a1b8c3771987a9ea230089a8e8148bae8d0941948bae9a000009e263828004f1171226a25a0c92e244d4cc9712fcb553a0595135126b666190b4a89a996f586d9612d2a26aa73090d30ca89ab9df1786fc37e1b9c34000011d04db8d0ca000046c15cd05518000464132f7154931c0a001498c00022e0a8bdc5d0164ad35b600e4e4ad027432a300008882651629a000004c84c705000990c600011e15da2cd67a2aa696d1604e6694b845833819a55d5160ce81508b34d6cdf0dc41bd0ddac1bb49684b025b61838d9684b06742871434e50c84be3812340000254263850009509240c547e1fb32c8d2250184d0a8190c903151f87eccb2348940a1524c702800524290c903151f87eccb2348940a1d6d821862862a3f0fd9964691281c2d8d140dd606e2430c50c547e1fb32c8d22504876cdf0dc41bd0dcb06ed121862862a3f0fd88964691282c3a6f86e20de86e58378931119f87eccb2348940611ad87c37106f437b06e546062233f0fd9964691281426982286062233f0fd9964691281c2d87c37106f437760de6bc0c0c4467e1fb32c8d2250387786e43790401685f60dce00d08376100323f0015ec03520dcc300544f42fa1b9c06b42014c20064760037035afa00080980242f1301717a2f828056179c1ad7a8002288090dd1056c2800202200e3746f00200840c00b0dd3f0d6bd400113c0486e000089e02d85000403c01c6e8dc2160040108080161bbe37518a490b27b46c322115fbb789920322800009160328c04012f04a7a629a0000268a32c0001310492162f68d864424bf76f131c0632c000137063253b22004c414a0000912032008025a08e12d33539000009f09242c9ed1b0c88457eede26280800009a82a7044009f08000090e0328c04012b05379b4cdd52862a9c11002742490a38991092f85bc4c3011c0d334d465800026c246580002620c64a7644009b092428e464422be16f13040478c14c04b45414f3c60a606741e715d0530534e02200564d0f396b829829c15e72c15414c1cea872309108b8fff8c884004490b17b46c322125fbb789dc09280002590320080254254255a69aa1c8c24422e3ffe321f0011242c9ed1b0c88457eede275020000268928c04012613cf2da04a872309108b8fff8c874004490b17b46c322125fbb789cc09748b87330910928ffff1f830029400012a819004012213c73cb6833a3919108aede190d8008490b17b46c322125fbb789c4089004012c470ad39a68e464422bb7864320029c86e322115f6f0e27c00492164f68d864422bf76f137819c86e519108aff78713e00200002510328c0401245e7ae7025c8c884576f0c85c00451a924992c8426d022401004a4f1cf5ce0cc2aae0db00e798800000013d69cf361e148cbdc0c8a8a90114e8fa00001b1c25b69199a6c71c171911b99d8e1c40000ae799b789abda4ae73b25e525b5195dd8fa78e229ab8870f06a5d1ecca5f9d7d749ad2e93
              else
                if i < 54 then
                  0x36c6d8e54e5bf35ba95de0a3a13068385885f06e30d058ac98d062800004a41954535b2552f0de41be837000044204c1bb0a3aa6b6000014c400001461de1bc837d06e00008f8260dcbb1aa0276db786f20df41b8c1b87637cd4676c6363dd8c519d4a75b6dc37906fa0dc306ed11922c096db3e1bc837d06e1837a08c91604eb6dc37906fa0dd8c1bb846188825b6906fa0dc60dcb71862219d6dbe1bc837d06e0000888260dd855a934d6db7c37906fa0dc00011e1306e5bae9025b6db6dba56eba409d6df0de41be837000045411837883228d66d835b13269ac607eaf1640967a7c37906fa0dd983771aebc590673906fa0dc60dcd75e269614eb7c37906fa0dd9460dda27286b3e1be8370c1ba3734e1235b0364a6e69c64d6d982d5729b9a7296d981fc258a6cc64d023a1c0de206e079435b3e1bc837d06e60dca1a587848d6cc6cae334b0f1935b6636d96b8cd2c3ca5b6db0d1d4d719a5879ce8837106e20dd2a5a279903686f437a1bb41b9c1ac6f8df1bb86ee82c0e1a482b1be37c6e706e00008b60271a0000024380b42b6e6838a000024280800009ac0aec7014002ac3acbe0dca06e303703a175531c05000aa29470000902024a75276e603b6872709d86df06e903737852709c49000096c09197b71b38cce980000ace800001461637106f43754c1bb88d07b7e2b245c78cce980000ace82be0dd206e750b9e136b242e78ce37106f437306e4b14ae78ce831c0a0014e172f837281b8c0dc0b15a18e028005484971b8837a1b8c1b9f62cdd2a66947000092c08f6aca2c09d92400024902322eaca2c19c6cc1aad922c19db61b5cbb2ad42760bb631ea33a6c637106f437183762f63dad8dc6e20de86e306e8d3b1e13b3043717cd3bff75d4e87297c94d0941bfc954c5a1d4bcb74cd28e000125047dc777209d985c5b6dc867407f7e5ac19ededc826ab8f3e50c112c000ba246e408d2988e088e6e0e4bb111683100666ceabec8b2748a9c76dc849a9cb308aa0e08cc6f5065ea0b35256ec4cb8fd112d0b870745ac2c694464e56bc6444550d84
                else
                  0x1a00010060131ca00100601130d0c70a00122c06614b05f06e31a39408565cd000002742c7050009d08000027e0dd3a600002b3b088c0002a8aa25e1bc837d06e000049a04c1bb0a10b088c0002b3a386f20df41b98372bf89ba108542cddb363940021a80be1bc837d06ed983770e4d9604edc37906fa0dc00009140983733d45ba0316cf14d256dd2f0de41be83700002410260dd8678aa62db00000a30ef0de41be837000025e0983731e79bb7bc37906fa0dcae6990c1c582550260dc0e64d4276cdb0f1df99d4674db386f20df41b8c1b90219e6b6dc37906fa0dcc1b98e13c04eb6f86f20df41b98373f68b5b66c3a0ef48827431c140026424aaec534036bb15a2e7766ce5b6e1bc837d06e183770c75ec09d6c00020b809c37906fa0dd8e14002410260dc887bb34d36dc37906fa0dc60dd8479cfec196c000209809c37906fa0dd8e140025a0e98374d8f39fd853b1c37906fa0dc0000958260de41b1f7edf94eb3e508b4e51ace11c0002542108aaa4e126aacc00009308306555527295259c23800048841c20caaaa4e73ad81ac19552c927397ac148504aaad207008edb67c37906fa0ddb306ee071fa5d840f011d663ee3da3580c828adc586526b304eca28adc58672d660871452970b1808e608128a294b858c0c75b70de41be837f14c1bb8a728d6dcbc37906fa0dc0000968260dca729adaac4a0e5249dad80000525a1130000a620e75922709d6db02fc927096db032d7f924e33adc200020b020a93e9c25b6035d749f46194eb6c074529da6b6c9409494ce12a62dbde1bc837d06e306e65a4a6719db6de844969019e729db8400043c17063b40021e087b2960f504ebbc0c75b660aebf54ce32db361475faa6719d0229c0de206e71adb64a1159adb708b00009e2107dc57adb00001344127ee6ed819271418b4ceb60838a6b6c0c778303096db052de0c0c275b70de41be837306ed128d6d81b83d91049adb360e9583d910cac9ef394a091b8000cace52f7b1004b42f44b21574e78d0c70bc6e98423ce768eb7d245cbcc0dc8c9911e4c7e8e9292ccfe7af06a74a87c60770f091447c787650a4907040706aac6e870d84
          else
            if i < 57 then
              if i < 56 then
                0xd55b300000a10f0de41ba83700000a083ab0ddc05421d38cecd8e05000a62e1bc837506ec7028005384c3789043421d394ed8c702800511e1bc837506e30dd8677610e9ca718e05000a4b86f20dd41bb1c0a00146161bc48a8439934a74d8af0de41ba83761b885c9b38cb6cc0d81a1726ce53adb3e1bc837506e61b909f64d9ca5b6db0563a13ec9b39ce9b3e1bc837506fab0ddc613e3c25b3de1bc837506e0000144586e45427c78ced9999ba8a84e823ca740a9c0df206e610e5cf196c075150872e794e9b386f20dd41bb0dcc27695cf296d981b07427695cf39d040a286848a6c0a28d02280000938293429a6b63565f06e5037181b89a14d6cc359b3342813b36c1ac1c4d0a0ceb6660b669d4e12cc0fc58d3a9c675b6cf86f20dd41bb0dca4d6a3c25b66381bc40dc031ad478ceb67c37906ea0dd986ed2385140935b637e0dca06e303703b638514296cdb05b3c76c70a2873a131a66f86f20dd41b986e534c535b36c1b076d3012ccc0ff38eda6067420dc41b8837f8538358df1be3700008740b8371c340850cb8d000009782638500097825cd02b8dc41be83765306ec5dc55258e05000a4e37106fa0dc0000284260de85dc5d0637106fa0df5306e92a8b54477c1b87e51104ed980ecfca023c6740c702800518597c1ba40dccf276b4575667cf1384e05f3c4e33875cf138cc265ee02740ae37106fa0dcc1b8041b384b6cc0dae820d9c675b678dc41be8371837138c9b38cb6db02e4338c9b394e828d146831b8837d06e4a60dd8868a68000004f1783718c69adc6e20df41b800009a260dcab18d0270309958cbb519d032f837481b9ca9da69aa1b18a34a9c25800002923631d31a54e33a61b62050ca9c653a4780004cf01a4580004cf010db20e8e195394e8637106fa0dcc1b85c6ce126b6606c84b8d9c65b60d91598e6571b39ce850283203282ab4e594de13f000183913b80e082e894e51492ae78e08e3b00000ae6e46cf9db6e35b8f39442fbe74e90c044b8cb3ebe7c7ae86e4c4c42d0790e08638c09ef46c927ca8793cc07c94630d84
              else
                0xd38a106e20dc41b800023902428a3452892000125059e08534d0000026c263828004d849200012305f3042812f88a0002b3a000012104d5973042833a165cf72450a7368fb2e7b8628a1cec41ba83730dcca98698cadb8031d01c704281268d800004b136d638214196da0000248961ac7042853b336d9c54258ffd94a0023a0b8d0a5c6e20dd41bc8ac3762a629a0000026c2c7050009b0e37106ea0dc00004dc161ba3b4cd6854cb2ba9809d000002660bc1b940dc606e257433c0ce380a00159d24aeabe8339800009ce37106ea0dc61bb0cae8e6fa14e8637106ea0de9586e80a8b4d606a657411104a88800002643be0dca06e303717ba088867180000052548e82023c6758db08a755ac88658db07ba5d56b2229d19845ab2769a3307c86b270969983a61ac9c67301ca618c72729d4e0a0c8040da1a00004650131c50008ca0220f082063234170a6c8478410329342c5000009d40a4b08f08206729d30000159d0c7014002bc24bcbe0dca06e30370742e9536ca0d6ef09bb03603dc20276c1f65aa02674c00005674cd5093ea4edcc1491a227098a00022980a2c734002298087ada1e702674c00005675b00000a30b86f20dd41baac37711a0f6ecdf0de41ba837d586ed55c20f09d8000113407786f20dd41baac3762d42e784ece1bc837506ec37258a573c6781bb40dc606e9d179e13aab6638a00111c049786f20dd41ba8a61bb88b158e05000a4b60000445016381400298f0de41ba83763814002860986ec6242cdd66c70280051170de41ba837186f178c59ad98e28004410170de41ba83700000a708d318b02741af837281b8c0dc556ad6db7a6725d956a13b4500011d81458e6800476043dae1db55a94e9b3e1bc837506e30dd8551b384b66f0de41ba837068a8d9c676cc0acd3b64d9ca74d9b86f20dd41b986ec5ec7b5b36f0de41ba83730dd1a763c27660321a77f9e33a081453418e05000a682cba2f837281b8c0dc0515a2acc0414ddc8820a04e380a00159d607f0a04ec000088c09c37906ea0dd8e05000a282c37233ff0a04e818e05000a30b29c0df206e6ea76b02d23168f1670000e4ad38f66686de5ab0acb022cf8467030a514be7510a882825e6c6a746f0690d515a745e58b4610d5edf22caa341fb19450ae7d24dab880cace723712524a9968eb0d84
            else
              if i < 58 then
                0x1adb306d96f121e65b1b61279aa121e675f1500013212561bb0dd4b189271d18fdc040003c7600796c1b8f33da6c60f92963124fe3a3278c64f82963124fe3a3278d0de86ea58c4938e8c78e40080007ea03a0dc00004e8427c8f04a748c1f252c6249ff1d19597c450001599d2327c14b18927fc74656771b90de86e61b8c53e478676d81bd629b27cf14e9437a1ba963124e3a31e330020001f780e837d45e24f049a6db1b90de86e61b87ef127865b660ab7bf7893c53a6a0a589e5f8f126b8c1f252c6249fc7464d17c540004d18c9f052c6249fc7464d1000013471b90dd41b8c1b8af97e3ccb1f1500013903e2a0002642f51d7cbf1ea74037cc9ffc79934c02f64ffe3d4b039944c9ffc7a9d6db1b90dd41b8c1b8bc4fe3cc9ac607aa6f13f8f52c6d84956c84fe3d4eb8ac3761bb0dd4b189271d18f5c04e16c1b83630c2435f052c6249f1d19150686f437a1b80007aa03a0dc0001128126c23630ca4684a4500011304dcf9b08d8c339348c9f052c6249fc7464f10f92963124f8e8c88826bcdf6843461808a68b5140004784c74df6843461818c64f82963124fe3a32720f92963124f8e8c8d0a8d364ad0868c3031d33095aa5a10d18602268a81af1552d0868c3031524cc1528aa96843461828e8606719b54b421a30c14598455619bf7868c3031d50de86f4370000f040741b8c66c618c8682024a33630ce46806d58290668c3011343514a084b48907822d0321450425a4483c318514109759920f147431c37194a08433a44814928b3386e514a08433a44814928eb8a064c34f82963124f8e8c8a827c18e52c6249fbd1915040771a000044c131c5000898213347c14b18927c74644413e0c72963124fde8c888213a8ac7014002a43a4be0dc206e13f5371c05000ace9c0dd206e67344e13b6cde1b8837506e60dc4ff86ce33b6dbe1b8837506e306e279464d9ca76d9c37106ea0df4c1bb8cf283c274e06e9037339a173c676d9c37106ea0dcc1b99e3295cf29d04de50d00c9bca3408a13794d03565f06e103701dbdad663c72f04ed800009b0b7c37106ea0dc00002988c1bd00268e5e19d6d80000990be1b8837506ea8c1bb40e0e9c25b63106ea0dc306e9d1c1d38ce80e06e903701c7c784b6d8f86e20dd41b9837287471f1e33ac6c070cef69ad9b026de66f04b6360e71719bc13b8df1be3752c6249c7463f1401e1b94d574f1206b0dd86ec374502d83700c655d3d48371be37c6fb0aa58c4938e8c7e0802e0dc9ed08c57af04438ef3976181708001007ee7bace086be341007d49440e0703a35c8000828363e6dbc0e7b69aa8b0ac9b0a78930000252621322f90d8addb3736b83bb826394000038444ca053672ec49aea6076733cf3790d92
              else
                if i < 59 then
                  0x1a0000026e0b1c140026e0e3721bd0dc00004c50161ba411ed6380a001590000130c077c1b840df41bd837114023c2674c00005675f1140005515586ec3752c6249c7463fb8040003d7600496c1b845516c60f92963124e78e8cacc64f82963124e78e8cacd0de86ea58c4938e8c7ae40080007f500e837d4392c44133a600002b3a50de86ea58c4938e8c7adc0080007f300e837543d074413b6d998dce4d6bf7879ca799d30000159d057c1b840dc940a010f13b6db8dc86ea0dc60de82774043ccec021b9b131403c8a3d4ec0106e3d7d07079147b99cb5c532181c58271038dc86f43761bbc85018d09d0c6e437a1bbc2b0dd0794d0000013681317c1b840df41bd83711e56be228000aa2ab0dd86ec3752c6249c7463f08040003d4a00496c1b8770f6c60f92963124e78e8cacc64f82963124e78e8cacd0de86f43752c6249c7463d460040003ef80741bea149a0f09d286f437a1ba963124e3a31ea10020001f7403a0dd50b424784edb661c91d7ef123ca74559f71f9e27723b8fcf33a383a8fcf33b6c6e437506e183778441d47e7a9d3e250001445561bb0dd4b189271d18fa2010000f4a801a5b06e1a307c94b1892778e8ca4c64f82963124ef1d1949a1bd0dd4b189271d18f498010000f9e01d06e0000146100617450de86ea58c4938e8c7a440080007cd00e83725164ad6d95c6e437a1b986e5aacb76dbe0dc206e0db23209db361d35093c13a0d7c1b840dd944f56a7a293f71bb81e275b6c0e9fe7eb6d9b06d4c7e3c4e81ae2990c0e2c13471b90dd41b983714ae0fa7a96d807d882a95c3d3c11d063828004c604617c1b840dcf34152327c14b1892778e8ca70f2b235258e05000a49193e0a58c493bc74652840000294348f402398ad3e228000aa2ab0dd86ea58c4938e8c7af00800079cc00eb60dc17f336307c94b189273c746566327c14b189273c74656686f43752c6249c7463ce20040003d680741b83e7e60276c0000137071b90de86e61b94dec8c8276c01fef2c5c3cce80f7456c2450000ae3ad0de86e0000f4a01d06f4a22dd376d800009f0e3721bd0df4c37704f17404edb63721bd0dcc37614f1341e33acc00004d871b90de86ea986ee02990604e6c705000990e3721bd0dd8e02800564c37611488e0c19db6621b9a282b78734aa79d008614681e2731810c681e6743c5c6e437a1bb0dd3529a7c4a000288aac3761ba963124e3a31e4c020001e570024b60dc03c9a84a307c94b1892778e8ca4c64f82963124ef1d1949a1bd0dd4b189271d18f2a8010000f2201d06e000014c4220f26a33a286f43752c6249c7463ca60040003c780741baa01548f5196d80dae82a91ea53aa8940115c41e4947997183e4a58c493bc746525f128000a4c64f82963124ef1d194900000a481b69079251ea74606e6183c928f52c01a43079251ee758a809483ff2947a963e2500014903e2500014c5520ffca51ee7478dd41b860dc03fffcca3dcb00f8940005249c1fbec8a1e08c3b4b3e20f83fa80018cb187d69d0593f9c8a053521610af4b3b365246029161c5ad64591789c372308440301dcd212cd47758879cd54420ec38a1439a914b7958190c0aaefbab187c4e8c908744744990cf2e93
                else
                  0x6c074a3823e7a5ddca871f86f4372c1bb28e08fbd97772a1c7410238e62eee54189a6d8837e1bd0dd558376938238e62eee5428b66d8c2ed9c11c7317772a1c75b30837e1bd0dcb06ec470471cc5dd415438b61b26f4e08e398bba82a891dc6f8ddc1bb837581a074c1a2828261a0206e62842f837885181b8c68081bb1a5321219b04bc1634a642433609083e0dc000093c08c0dc3d14d540256456f4d524094d8d29909c3360a62dbbd7e813adb906ec6f437000012904c1bc8235fa04b6e41bb1bd0dd8d299090cd824e08c1bccb28d7e833ada41bb1bd0dc00004941306f21583d812d6d20dd8de86e00002460983715d60f60cee41bb1bd0dc306ef15ba683d853a0206ef06fe28c0dc2728d6d20df1bd0dc00004a84c1bb41d2769ada41beb8de86e000024c260dc52e9384b4440dc0000288f837281b8969749c669611dd2729d006d49e1b38cb604371f71a7f1e6ce73a0206ef06e303703ca34440dfc1b940dc350f69a6d20df1bd0dda983790a750f096b6906f8de86e00000a2260dc4f4ea1e334f08fa8794e8035d2e8b9e32d11037f06e503718d2a8e2e79ce01091047afce2ef031d6d20df1bd0dc94c1bb4b6a7a34da41be37a1bb1a5321219b04b1306ec2db6131269b60164adb613329527c0000a90ca6c0000a90b6c04dbc1361333adb906f8de86e306ec570326246b6d984c757032664d6db360db6bab819352da41bee37a1b9837489ed75b09a9db66c2567b5de509373aa28326f28680002260b1a5321233608982120ef68d656cd929082bc126c6580002642d9b23658415e196800009e2d9b24f2c20af14eb66c5c9e30610578e61c5e84208f0023ad84841fef0c9a6cc2c96106f065b3652cb0837833a483778de86ecc1b951bded0d241bbc6f4376cc1ba75bbc12343a1bb660dd42eb77864d6c90373f06ec606e2585d6ef14b1206e7e0dd8c0dc2b2c2eb778e771790be85ec37617a1c15c480d21b90dc86e0a028837648055b08c23070dc110358df1be3752c6249c7463d8e00786ea58c4938e8c781802a40e42308c1c371441a21b90dc86eac0a0001e0200c8370000f6280133f43908c23070dc910d31be37c6e00008a900a963124e3a31ec3002e0dd4b189271d18ffe01353e8642626038b82c46848b8dc86f4371c1586ec4314fa19098980e2e0d134d33cf6ed1f9400000029b922c9b04a2f218c1031759abd45d4c00011312dcaaff0ef8546c9a96a2dd0c546f000034a5b3519fcbb521a63825953fa0b42e4491c8d0783830998a46e361993d0572cc5532d92
      else
        if i < 70 then
          if i < 65 then
            if i < 62 then
              if i < 61 then
                0xdb3083778de86ecc1b957c60941262a0474090e6d448d636624045439b5526b1b3692822a1cdab96cc106ec6f437d306e5451412814c5408ecc106ec6f43725141281440aa0c7405cc34142898d0ca38ac99a000004c858d29909066c1321000004d419dc54e980000aa2c694c8480cd82b3aa64bdcdd27a556101342000139a31a532124cd82725080004f861067b9ba041629a6c106ee1bd0df5b06e55ac59ad820ddc37a1b80000511db06e9dac58130372c0dc3b5bb1e33a6c106ee1bd0dcd6ccb84ac76b665c67413b94d0152effddaa4b1a53212066c149a6ffddba0a6e2dc12d820df86f4376d83762acdc5b8676cc41bf0dd1bb183769acdc478542e7400ee928d01439d4824d05432461cea432a4b1a53212066c1491491873a90ce8091862a1a452d8106ee1bd0df6c1b95471862a1a473b020ddc37a1b91861940a25c047441b88373c1641bc837b81a05dc1a0000f2c071be37e1bf0de615eb0d38a0001e480e37c6ee0ddc1b800023102b1a0000049411248a68a92b1a53212066c142104e2b926a1390000a4c27200014c613634a64264cd8298820f3d64809d0095f6681284e400029309b1a53213266c14901e9ebecd06746b8de86e183775fa5812c020dc0000288e37a1be98372a86bf4b0670083778de86e61afdccb94e80837c6f437660dd57eaad4659b040dde0dd8c0dc3f5faab529d0157494683145d7a5a6aa6e94d90b1d6a412a49b94f000028c26c869e3ad486755366ca0c75a90ca82000149366c879418c54b48e74d8406306952296cd9210630695239d02c65bea432d9b21a78cbe65a473a062dbfba41268606496fee90cb69d1d7f748674e1bf0dd7550d013aa8d0194b6dbae9a000000990b1a532120cd82643676c6a25aab1a5321203360aa20949676c6a668fcef753211840010c548a9108e2303c4f350e574838d3070000112ba834b2fa9ddf112c79c5bfbd6eb230e31e7ceb845934ad14b6ccd2425908edc80d0767e608664726064385f10ef0d84
              else
                0x344e000091093400024a08fadfe813a6e9cdbfd06606edf06e181b874936ff429cdb21be37a1b998376174936f945ce7694000113c071be37706ee0dda15271468064e29a2a033d14e6a92c694c84819b05240a3d14e6e8071c94e04b0d85b48e4a706740c1c51acaf8a80009c8322b1be37706ee0dd12087024d4e00004c84f9a80009b822a2f6490438329c00009e27cd40004d4100000292c694c84819b052547649043833a9c00009a2183549043852b750d52410e1ce8df284a8c961cd346df1500013a11f1500013c4fb0961c0969b00001361000004d12530961c19d8c2ea454e3833a183296adb049a1b0b296adb0cb612594b56d8a74042413b4864d0c19212413b48a54241891ba6f5ced1c502a00684835851b8c89bd73f6f140a801a120d4946e3226f5cfdbc502a00684830a91ba6f5cfd1c502a0045482484edc26e98ebe340004a4191400011181e1bf0dd7551a1f2a00024e08ca5fd54d0f950001250400001321634a642419b04c85c29d75a2ac59450d44da4ae1b4c24320a3fffc78500ad8570da61213051fffe3c28075a5bca91a2a6a5ca6c363071b80292b9464321bb838dc01615ca32130ddc1c6e00a5ca82c20e37005a50c048f3779d060d77cbb552680d5b310d77cbb572d0000014460510eff2e5408ed990ddf0de86eec1ba48510ee17572a0c741221dea4ae5408b30510ef52572a0c740819b5da991a001e8c336bb5526803531866d76ae5a190a48619bb95023692b86d3090c828ffff1f680ad8570da61213051fffe3ed0129490c105bb834451d78b8df1bb837706f70ab0d8a00023a0810c9c51a62c500011b040cb539a6800002620950cacb1db38129f080000292c694c84819b05240000050868b1db3813a000009d082c76b65832c000011304d32471dad9614c1bb1bd0dc71c76b77b639d02c76dfb865a5f1c76dfb8a71aac76dfb8e7460000890832464ce049a3600008e211f8c99c196b60a695f8c99c29c0cf282ec64ce1ce81349434a50648ba5a34000024c2c694c84866c12610918aa41268540c91c62a90ca92c694c84819b05241491c62a90ce83a1b860ddc71860a914b0f12b9535123c000000752f5e7a831e2f672d381d998cd759358f50e731b8d06e34190ffbc8628aac64f9a34ea472ea248040188f87c44849608e522fabe4000a2baae5e6660a2a47e7a3a610e7ae6ab0d91
            else
              if i < 63 then
                0x1a0c67047b843b094606122d6cc7047708d854c0300b1db3620ddf0dd1bb660dd2cc70473308d854c09241e3a20dc41bc837906e981a08283260d000087c0b1a5321266c10f8109868081b98a10ba0dd614606e31a0206ec694c84866c12f058d299090cd82420e83700002490230370f45355844c00028c2cac694c8499b04320441bb837a1bb1a5321219b04b840000968260dda15bd3529b1a53213866c14994e11634a6427ccd8284329b1a53213866c1421000085c08837706f437634a64243360958200004a84c1bb0d75fa04e9b620ddc1bd0dd8d299090cd8252080001261306ec2e9be812db106fae0de86ec694c84866c1221000024e0983716ba6fa0cec0ad74d1cd4a75800010781106ee0de86ed983761af324096c694c8499b041a05b837a1bb660dc5b5e64833a0206ed06f228c0dc2728d6d8d29909336082408837706f437000012a1306ed0749da6b6c694c8499b040e0441beae0de86e000024c260dc52e9384b5b240dc0000288bc0dca06e25a5d2719d829611dd2729d36c0fe93c367196db051d2786ce33a0206ed06e303703ca35b240dde06e50370d43da69b602ca750f096d86a674ea1e33b620ddc1bd0dc60dca3335bd43ca75b634a6424cd820608837706f43725306ed29a8d360001010441bb837a1bb1a5321219b04b1306ec3dd4f4d36e4c694c84d9b043840592ee13129527c0000a90ca6c0000a90b6e700010a1026dee826275b620ddc1bd0dc60dd8c3a7a35b6cd898e8254193526b6d9b06db5d04a8326e5b634a6424cd82088837d706f437306e913dae82644dcedb3612a735d097044c11d098379441bc8ae0dc306ef0d8c000234204c5628d8c00022c21914ab34d6d5000044840c71d35812db3663f471d35833adb041bb706f437660dcaa3a5d34196d820ddb837a1bb660de8a3a5d3419d6106edc1bd0dd98372c2c50d6106edc1bd0ddb306e8e8b346b610373d06ec606e2174b024d0206e7a0dd8c0dc2b0ba5832db618f36ab0b21961ce8206ed06ec606e35286b3837a1bb306ee56ad1a040dde837630372f95a849a36c129dbe562194b6cc513b7cac4329d21b90dea81441b88374b9200744802bc38d4e1320680007d300d0de86e9729600743802a11c6a70a90690dc86f38280007d100c837906e972400e85006a6e11c6cc204435c5185000046501c6f8df86fc370c15eba9b8471b308311a00004941000024102f8d00012504000118c071be37706ee0dc0000902025bea6e11c6cc2144d5494000123049200012f058d2990903360a1092a0e36fa9b8471b308715249c000121049a00012d0653634a64270cd8298ca7800014c508986df53708e3661123a04900009582c694c84819b051154ed1b7d4dc238d98448a680004a4194d8d29909c3360a4ca780001493a9a65b52e11c34c2058e89c000126126800049c125c65bfa9b8471b308914144b709f7e50e800164b0ab26094e26275cc77ccb648d51e9a2ac8001839304687a7496ae706ce73d78f164c9000025a95929892722242c1fbd3bb032b1b244926138b8431f2a548d55ecc5db1a5fb8d492e92
              else
                if i < 64 then
                  0x330a548c11c43a7d8311c74040dfc1ba83758d0106f8dd1b986e559a020df1ba3728ac372d3a600002b3b088c0002b8eb20dde0dd41b8c0dc0b858446000159d065ba4dc7088c0002b2523e6d202741564c0cddb1a37506ea722004241506ea0dc0001f7402255a1813bd55aa37506e506ea0dc0984f209db041ba41bc83701e0c4f219db041b840de41bc837062849e433b60837081ba41bc83704c2519c33bac226000146165906fe0dd41b8c0dc272b4a40000511850c000284243e7276c28600014c4e7ce2709d01a093b598fdc9e6338ceb6cd41ba837539100208a837506e0000f920116d3b5b661037081b800042641bc83729d1001f1c020d1b4e13b8df1bb837706e0001fb02de8f68356151ba37506ea0dd2e52c00e258010000f86014f47b4345144500011481660577a78c8d000009182c694c84866c123044500011381c4c60aef4f3934094000044a0490fb48c1b9d3c0c54c40000446075023ed2306e74f05194d8000159d021c23ed2305237a7838f2847da460a46f4f091d043ed2306a0ba7828b4545811f69183505d3c1c6047da460dfa174f091c23ed23042985d3c24740c2fb382468a504948bece1934000009b08d63f48bece296c7a0952be917a481d11d9814afa45b94903a63a3185cfd22fa5b63963299fa45f4b6c73a1291751e7149a3481b9f837d06ec606e1fa45d479c72d8106ef1ba376d86f43fa45a8fb58023a130d001c5e28d0088d79a68daa6c9d8e3bc096e53c0000a49b25a98e3bc19d0163259bc196cc2da63259bc29d46e8dca1541ba8370b02aafd740d106e20dd4e8800f181906f20dca7440078900d2d76a241a29d1001e103c37e1b80007840a16d2d76aa435ca064645b4b5dab91a7c14e71002542f8298d714c84beec12a104aa592b4bb950226aa000024c2c694c84866c12610214964ad2ee5418a9000014995300002927c14e71002442f8298d714c84beec122104d122592b4bb95063a6c10232592b4bb950a2d2c28232592b4bb950e3b6d86504648752b4bb95123a04c97335dca8111a01a6a592e66bb9506269b50321c964b99aee5428b00000511d020c72592e66bb950e38d8db9c5896461ccd772a1c71e92b25e01e04000000543e474cad485626b371606f708b734b80001199575a39dc33613ababea5a52c252540000acf56d3d2d18f8d205fc449095017cc63b382ed2e49652a62a5127970804e2c9c4bf2d91
                else
                  0x1ad821baae0de86e0fcba1392fb755a368860285b10dc0000292e0de86e306e3c7e5d09c97dbaad1b44301c3adc2260001445510ddc1bd0dcc1b83f2e964bedd306d10c010b6dc28600014903e087e5d2c97dba60da218061d6db00fcba5909fb74c1b44300c2db0165c3f2e96427edd306d50030e800e2e964ba1dd508d10c1e268049f2e964ba1dd508d10c030b4d852293e5d2c9743baa11a2180a1c195453f2e964ba1dd508d10c070ea9d1001eb200b0dd86f3c0ab202d837b06e1a940d2605c6f8df86fc370000f9a01536a50680004088071be37539100204402e0ddc1b80007cb009b52868106f8dd1ba42d20ac3769b528d0106f8dd1bb1a5321219b04a701634a6424336091c0b0dd88d4a680837571ba3700002450200004a50161b9b52a0dc00002938dd1bb1a5321219b04a301634a6424336090c0b0dcef9ab755844c00028c2cb20dd8d299090cd824103e0dd41ba8a30370d29b1a53213866c14994e11634a6427ccd8284329b1a53213866c1421906e00004bc1f06ea0dc000028608c0dc0385d4a708b1a53213e66c14c653634a64270cd8298c837000025a0f837506e181b87a2b4c621a8bd36abdfa04eea906e000049c1f06ea0dd94606e3d95ad9a3746ea7220043b01506ea0dc0001e7e00826f6dd988374837906e08ef7609d3668dd1bb506ea0dcc6df6d6cc41b8837720de41b989ed7609d54a70220050842510b4d529b1a53213866c14994e11634a6427ccd829294d4c6b8a64271dd8298929b1a53213866c14c41e9a53dd66da3746eca06ea0ddb004a7acdb106e20dda40de41bb63b041313a0139a9eb0cc16bc3046f00c9823a041be3746ec694c84866c120404c37636a51a020df971ba3726a534041b800009d0e3746ec694c84866c12e8130dc9c9ab54e02200564d54f79f93509d387a9a8ce8d39b59a8cd380880159354229b59a94ec106e20dc00020c80c837906e972400e5280130a7cb1d4a761160001350545906ef06ea0dec5181b8cd422600014212552c26c00026608fd845422600014c40000298e8000028c309b0000988268384d850c0002889afd6a70809850c000292cda29c20674182a95c26b194a5709ba061b84d682b666c2027646e8dd4e440080a02a0dd41b809a4d840ceb668dd1ba9c880100c0541ba83700007838023d94d6cc41b883700008020320de41b94e8800f050046ff6d6c63232d0d5f619d6529c1100262082290b4d4d0000132184580004c84a7044009f08000027c254e53d6c00004e8611180005675546e8dd4e44008640940dd41ba5ca5801c850020001ff402259c1313b6014bab11333b53822004c84106e20dc000215029037906e972400e4080112a62626674db46e8dd940dd41bb60094f4d36c41b883769037906ed854104c4b601daa820999d0139a9e9a181573cc028994044b859b2639f0000000273032e69c1c591a5d9c68e0711af56663a19b75870b03e8256960c26b2bd34d07311c80004d9447b559252c58c18a85b3544e2c2582216a3d4eb51d9716b321a39ccc761908c752e93
          else
            if i < 67 then
              if i < 66 then
                0xdec26c0002689310001361367c86ce33b361bbb06f60dc5a2f21b394e981a636709358c24ed263671966d81767b498d9ca7402d4d9c24d366c375837b06e093536719618253493536729d010373837d06f60dc8f28d84580004d415141037f06e503743ca6a1130000a63ac26c00026608653fdf0f6a1130000a2200001447613600013104000005084f9be0f09db86fe0ddc1bb8371b457c1e33a6422c00027420ba3be0f096422c00026c2c28a3be0f09d4226000144550e6a20f096e1430000a481ff3351078ce9908b00009a20ba39a883c65824e39a883ca743085f23da6b6cc1addee4784b0d4e8800fc300586fb60dec1b8437b91e33b6db30ad0dee4ceaa7611c0002520c8a70aa744007df802c3761bfc28a6a3484b00009382488000914088afc5ca1312684b096000125049100012181000013e1da97284cca111800056755e1bf0dce06ee0dc0000964089752e509a9a226f4114ba978e626e69752cf2a26e740000009582e92cb9426a5b10df86f437d61bb4bf4965ca13739b10df86f43730dd8be92d6100c9823a0488000928380b934d004efc1e409537e0f204e827728d00b96fbb4d0d4495b6e094e980000ace80000288b86fc37381bb8370000241022595b6e198ce80002920494b65b6e29d0c0c52d77ee1962b865aefdc53a70df86e7037706e2c946832adf65a68d886fc37a1baac3768aef32096c437e1bd0dd8d2990903360a4b0dd85faef3219d36c437e1bd0dcc3761aef025c65b6ccc27435de04b94e9b10df86f437d586ed1681641268d886fc37a1bb1a532120cd8268b0dd865b40b2196d980b6796d02c8a75b621bf0de86e61bb0da0412e326b6ccc26cf68104b94b6db361b7633da0412e73a016baa8d0f142b6eba6ca7800014455844c00028424a21bb837a1bd29837688db1a894a6c694c84e19b05258d2990903360a4c22c694c84999b0531634a64240cd8298886ee0de86ec694c84819b05184c1bb0bf1b63533b0898000511544376e0dc60dc462aa3532c6c4376e0de86ecc1ba43f18aa8d54eb6086ee0de86ec694c84819b0511306ec318e4cd4cb666323e18e38d33573adaa21b92b837a1b8c1bc0c7c90ea65b00000a4c22600014910dc0000298b837a1b8c1bd0c7c90ea6735d3c969da1740000003fb1169da095309dac3ec4df33af2dacc0000b8c466567b1a8f591753749c60b2e8f900002498920d9418e7ac1c992914364fb7a346c54104de49288845accd3224f2ad249f1972d92
              else
                0x1b848a0001596886f8dd1b986ec32cab412e53b6c085961076b229d91453a2003cd200586ec371850000f3480119af894000538795f053b88011881c6f8dc00011881381bb83700001308117456be228000aa25486f8dd1beac37686b74dcc86f8dd1bb1a5321203360aa2c3761d512c04e086ef1ba376c3749d715609ccc86fb8dd1b986f23a8a1709dacc86f8dd1bb0dc6b38eae339b6049a9eb8eae53a6c21be3746eab0dda39e96b610df1ba37634a64240cd8292c3761df35209d3610df1ba3730dd873225c25b6d9b13f9cc89719d1f053b88011b071be37000046c1381bb837650e453466437c6e8dd561bb433726b321be3746ec694c84819b052586ec33e7c813accc86f8dd1b986ec39c22e12cdb1b13e9ce11719d8c1f253be2004d85f1500013618c9f053be2004d8595f053b8801110786fc3700004441045d74d08c1f353be2004c847cd40004c8552e9489a89460f9a9df1002788f9a80009e20000149634a64240cd82934d2913513a030709135329da870913553a013b9b51268003b69dcda9952da7736a67486e4370000fbe01906f20dd2e4801dbf002a7440078dc00b065e9890d010375856415c1be837dc16c1b88ee865e9a91a0206ec694c84866c125c058d299090cd824902e0df41b800012d406c1b8c5e7e8c1e98226ab08980005185954521bf0de86ec694c84866c12381000024a80b0dda598bcfd183d30c529b1a53213866c14994e11634a6427ccd8284329b1a53213866c142194d8d29909c3360a182437e1bd0dd8d299090cd82498080001228161bb0d6cc5e7e8c1e98a3a94e11634a6427ccd8298ca6c694c84e19b053194d8d29909c3360a082437e1bd0dd8d299090cd82488080001218161bb0cecb35089800051100000a22000014e121bef0de86ec694c84866c12081000024780b0dcad74b013b64a74634a64272cd829421fed7553519d253634a64270cd828c2437d786f437634a642433609160200004b4161bccef8935a0000142121b80000511e1bd0dd8d299090cd82560800012240586e56be240994d8d29909c3360a6243700000a4f0de86ec694c84866c121c05b0de84e822409d64a6c694c84e19b0511e1bd0dc00009382c374f936a12db129d18d29909cb360a4b23ed7c9b519d004a4fbadad84460001545529d1001e1b002c3761bac1bd8370c7d5609d886ee1bd0dd8d299090cd825d0200004b8586f335d72b04e086ef86f4376d86f338c2eb04e86a2f7a3db04a88e8dbfa3db0cec86ea1b9ddf747b629d310ddc37a1b8c378275f1ed865b10ddc37a1b8c37a275f1ed8674040dce0df41b9a0b60dca728d84580004c4111486f22f0de86e000024d02c377a1d527093611600013e1000013e12521b800009b83c37a1b8000092c0b0dca91d527196c2230000aa2a8206e000026a0f837281b94b48ea9394edb3a4e20002888a69611c7549ce7660000052435a9691f18d39ce9b29d1001ffe00b0dd60dec1b8a47441a7296b6f06ee0ddc1b82748e8834e73b040dc00004d84e06e50371328678830e011d60206e4be0dca06ec7ce14e3268cc68fac7ce14e52d21b800009a3c37a1b800009482c372c6b1f38539ce6186eb06f60dc44b1e6e8c380476116000132125e521bf0de86e61ba1c70d9c64d3709b00009e24c40004e847ea471c367294b24f01a6a4443000000000004a20cbfd43ccafb231a02fcb31a0d53044a8ca202704e9c41885e15070149cc4da4c914194000682508585bf608b8420b180c1340d46e4b35c80000000cecd85ef68e2c728d522d28752db351b0ea2
            else
              if i < 68 then
                0x36db906ef1bd0ddb660dde5c9086cabaf1a8640790043adbca37190c82fb7870e600320dde37a1bb6f612007909837791b2aebc6a1901d4c1a26b6c28dc643e0bede1c38800c8377c37506edbc1003f1306ec5e1b2aebc6a1901d4c1e2dbca37190c82fb7870de003b20dde37a1bb6f612007a260dcd9e1b2aebc6a1901d4c010edb6d82bb3c3655d58cd43203a98061d8b0151ba37a1bd0dd2e52c00e1ac005c60156f03486e4370000f8900441b88374b920070d2002a744007b8400adf0680007c38028dd1ba902a837506e972960070ce0020001edf00278690dc86ef829dc4008a70080007c280320de41ba5c900386500153a2003dba005b1a01037314305e1be8379c16c1b8e68040dd8d29909066c1304058d29909066c1310786fa0dc00004e501b06e38456c60f929c7c400aa2f88a0002a8c64f829c7c400aa2a90df1ba37634a642419b04f8400004fe0586ed25b84d9d2307c94c6b8a6427feec1599d1f1634a6427566c1599d2327c14c6b8a6427feec1599d18d29909c19b056486f8dd1bb1a532120cd827d0200002742c3761be6c20261228000565a53a2003da600586ec37540003da6006c1bd8370b755609db3e0a77100226c038df1b8000226c03c37e1becc2da45d619848a0001544a886fbc3746ec694c84833609dc0800009e260de856ead5a99e1228000565a21bf0dc00004d1306e6dd5affaa9db63e0a771002254038df1b8000225403c37e1b8c6d54fd619d0081bb86fa0dd505b06e29ca6c24a0001445f28c14e7c400a22a90de45c6e8dc000026f02c377941276a1250000a4be51829cf88014900000a4c64f829cf88014921b8000051c1c6e8dc000026d02c37a141276ebe2500014616521ba8b8dd1b800004d60586e4fa14e12f88a0002b2d53a2003d8200586ea80007b0400d837b06e15be8538cecf86f8ddf0df86fb115bebf19ca767c450001596840dc000029c3e0df41b9adf42c7553b63e0a771002214038df1b8000221403c37e1b8cab7cdda19d053a2003d7200586fa80007ae400d837b06e1f3a1a7196b6040dc00002843c37d06e597ce869ca71f0df1bbe1bf0ddc4223be7434e73adb0206eaf837d06e5f3a1b1d54b63664eb5f3a1b1d5cec60f929cf88014217c4a0002843193e0a73e20050849486f8dd1b986eb30d9c2509140002b2f9460a71f1002b3b183e8a73e2005311f428000a623fd26a6ae794ef5be0a7710023a80f0df1bbe1bf0ddc88f49a9ab9e73861b9d837b06e0ed0dd4dbbc047756cf829dc4008e203c37c6e00008e203c37e1bb2c49ab9e12a22f59f053b88011bc05c1be37000046f01706ee0dc000028425d06ae78cec3700000a62b06f60dc56c46ae794eb3361bb5837b06e370d5cf19667c14ee20046901706f8dc00011a405c1bb837615dc3573ca74db026aecea65b6d8156506aeceaa740206ee1be837b06e3aca6c60f929cf88014e17c4a00029c3193e0a73e200538794206fc37d06e5aca848a0001597ca30538f880159d8c1f4539f10029423e8500014a1d4f852d6df5a307c94e7c400a3082d87a4ac13b37c14ee20045b01c6fc377c37e1bb911c14eac33183e4a71f1002b2f88a0002b3193e0a71f1002b3a20d6cac13bd3e250001444174535b2b0ceccf1bf0ddc37e1b8c8a6ae0d58a74dea194bbb600001445a000005084a7c2e1b80003d0a006c1bd8371dd39ba6c1178ad80edbd79ba1a8be645511d1c48c9b98c37000079ec00d837b06e1aed374d98df86ee1bf0dd135cc9ac03c2b99027612a00013a17ca3053be2004e8695f053b88011f81c6f8dc00011f81706fc37785796dda624d84a80004d85f28c14ef8801361000013618c9f053be2004d85f053b88011e81c6f8dc00011e81381bb83700001368110fd36ed3528c1f2538f8801597c450001598c9f0538f880159d53a2003ce200586ec370000135810000f388010943f4dbb4dcc24c694c8494cd82a898d29909019b055110df1ba37d61bb4143e88a4da608d9f6ecca5544490001628d2368e8f6511ae6c21439200afc2c731907a50000a064195db4f5bb74e2ad62ae50a753791e0d2000409646b653c4f064648d4865779be0e6a4644800062388a0be6a1089c4c2a39978552ed45b5f12ea2
              else
                if i < 69 then
                  0x69b000045a0641bf0dd41b98f120013c5e0801e2c0260dd8b30d9c25b6c837c6f437183738e61b38cedb03a63eb536729d14b1037f06e50377b09003c28048f29a0000004d41d5e2f87b5a000004cc100000a221f7c1e133d48a8f09d6c00011f0641b800009a3c37506e782007fa0360dda9f1f9e255be3f3cce806518b63da69b48375786ea0dc60dd7a6c784b6c06dc7d363c6740049d816c78cb6e41be3746e61bbe7b02dad85ce863c48004c844a14d4d006d2a53d68bcaa0989db906ec6f43700001390c1bbc623aa0999d6c0001121906e70dd41bbc1003e701306e550e9e9a6da41be37a1b8c1bb0ba032625b0000451906e70dd41bebc1003e301306ea174064ccedc83763746e61bd1ae0ad4d4d4eb42851e2868081bd2a8be0df45181b81e28d2485531a3744c87c17ffbc4ac1490aa6346e8990f82fff78918292154c68dd1321f05ffef1261e1ba837060ddab69e049aa81200802520b242ada7832a4a485531a374cc87c17ffbc49c101b6b855b4f0a75b4837637a1b800012a118374916156d3c296d9242a98d1ba2643e0bffde24c320dd8de86e306e94c8b0ab69e1ceb3e1ba837060dde74ed1adc837c6f437000012c460dda41053a71934018c360829d394b740e820654e53a92154c68dd1321f05ffef12216e1ba8370c1bb07d1e1234881bf837281b88207d1e3269242a98d1ba4643e0bffde24880d6e8207d1e5292154c68dd2321f05ffef1293051ba081f4794eb6c0d80f2262468c10a281e44cc9adaa41bbc6f437660ddea5140f226a580000288b641bbc6f437660dd3728a0791373b6dc837c6f4376306e53b28a07f909823a48377437660dd4b4b60f226e5b6dc83778de86ec60dca76525b0e4130475851b8c87c17dbc389d0013ca37190c82fb78713a0022e1aa2f8a0cb8d00002460800012d058f2400246085aa29aad2b606d4754d52653c0000a30b94f0000298819a78d5013ad560a0c6a809729e000052582ca0c6a819d6d8f24002442906ef1bd0ddb660ddea31cd012d800012c520ddf0dd41bb6cc1bb23718e6819d72800025c2c2c60a6025981b678c1146853aca906ef1bd0ddb306ef6bc51ac19b613abcd358304edbb7812cde51b8c86417dbc3881001720dde37a1beb5e5321858b0491306e52e5b76f06736146e321f05f6f0e1fc004506ec60ddf2dbab8b94e9ba1b860ddab1469a40dcfc1b928c0dc215669a33260080278caa70d604b4664c01004d1a09386b0677fb6416de1a6400000037998fdfd41a0973c88c1b4e0e1ad2ca609d10a7362b8d82833e1cc2a649b70a48b204800035bb5f9f99383a7c94846887bd29873a88a1b15d3894298f0c8331b409563c2f15cb12d93
                else
                  0x1b6c20df1bd0dc60dc951190eccd408e8228b3a26a24d7abca37190c82fb7872e2002c41bbc6f4376518374a253a26a65800005117946e321905f6f0e5bc005883778de86fa0000142118374d929d1355383081bbf06ec606e1b253de87573ade51b8c86417dbc396b0016e86e0c1bab5b9d13552db1883778de86ecc1b95376b73a26ae741206fe0dca06e24a7dcceaa5b63106f8de86e306e52d929f733ab9d6146e5190f8aff7872c60027946e5190c8aff7872c60025751351269981b533a89a9966693a74cea26aa762cebf6ea26ae75c37e1bf0dd61a185032e34000048204c79200120810b9a18f09000a1084a62a6f7158f09000a6200000531d00000a082a9fb9ba74ac0db3a68c09db058c34d1833a032d9aa4d7a575186d9cd5204e6c62c619aa419c00009082df0dd41b8b06f27967a4199200012e1498f640025c21079e30cf033a06f8ac50c3ec804f1b22b3430fb20196cd9a94d8000159d2a20df86f4376b60dd8a76cd813be1bd0dcb06ea7a716c19d841bf0de86edb06ea76d6da19f4c1393b6cd38cc9000094a4c7b2001290859e30f3cd39ce81478a35835159735832b000013306f915a106eaebc37160de25f26ecd106ef86f4376ec1bc9cb3a202786f4372c1bb94b2d04ec000026c2040dd9ac0dc4a695827595630fb3d49adb6db343ce7a90275b70dc583794cb4812c0000272240ddb6b03710d32d20ce83c6c8acd0c3db8061b14d61ea6cacb74d9ac3d00000a22600001421b4ba6c09d841b9f0dc5837749299b0674de364566861ebc02c41bbe1bd0ddac1b949689b025b03ad9689b06746d81b1714d812c18b13ae29b067786f8df1b9c1baafd741a382e60a0ca08bcaed548680002228080002388098f48004450115370972b950223431e240027a0840dc45d17c1bcc28c0dc26e12e572a044d0a89802009c40b33c9b84b95ca831524c7848005249802009bc0d33c9b84b95ca831d026008026d03a6f26e12e572a145adb5641beb8de86e0000264260dd29a9bc9b84b95ca871db4837637a1b9ec2400f2e01306e92b0a6f26e12e572a2476e41be37a1b8f61200795009837796a6f26e12e7f72a2476e41be37a1b800004e4c1ba6a6f26e12e57faa247400c28c26e12e4545506269b63d20011881906eae37a1b800004d85ec2400f1e01306ef3726e12e454550a2d800022f0320dd8f09000a4f0dd41b98f120013217820078d009837635ae4dc25c8a8aa1c778747f76425a0001e866d3821c15a7e329e5ba3c1e8e06a2330c8000b9107a6654806ef9072b2eaad073083b00001224ab38a5b89b1f2538ab9e382f5699c3a1b144acb55d1e536735caf978a42bc1e4d2d92
        else
          if i < 75 then
            if i < 72 then
              if i < 71 then
                0x14900000a62c7848005240000051868be45d0a85d23cd61088caa5904d4b8fb75e49840c748f02742cae1bc4d828fbaf1f0a00ade570da61219051fffe3e140115bb459a845a36154b218487a5c7ffff258a1168de552c861218971ffffc9620c768b027430ae5190f86ee0e7ac004ae536131839eb001795ca32190ddc1cf5800b9501841cf5800b02321d2508b46c2a9643090f4b8ffffe4ac18446552c826a5c7dbaf2560c22d1bcaa590c24312e3ffff92b05088d4b2092e3e9d392b045182321d67522865e28d636622b2af14d632566000027c363af35aa8328ebc09d86f8ac50c3dd4011e0dd41bd83719477e350a9c1b251cb8b8ceb66c41bbc6f437660dca83a5ecd0cb669c1b8606e0f8e97b3453b620dcf1bd0dc782007b680260de3e3a5ee59ce74356fdda6b2111954b209a971f6ebc92308b46f2a9643090c4b8ffffe4910476fb825b6720dde37a1bc22d1bcaa590c24312e3ffff9291837295c76fb8674c28dc643e2bede1ce78009e51b8c86457dbc39cf00165a28d32819968a6800004c84c789000990869ab4d6aa0cb29ab409d0b29a74f066cae1bc4d828fbaf1eb600ade570da61219051fffe3d6c01165350960ce8e41bbc6f4376cc1bbda35a69ac66cbf1da04b3182f75f8ed067441b8837106eb40a906f41049048371b80004158071be3770de105821f704124521b30b8dc00020a4038df1b9c1b800022f80a1f7041245234e50000128810cabd8f704290044d000004e84c7890009d08000127810a3c56ce980000a90eac7824002b20a38d0f374d40644f28f0274083778de86ed98377b167947833a04e2b84781342000139518f3200139a200012281109121e6e80000243022e6b2820dcc59171b8306f35087750331b0ba193f3371b8306ea70ef013b318aea789ba2a0dd456cc0acb7a9ba3c6f4370c1bb07c4d6d841bbc6f4376306e550878809d18de86e18377b4acd01d54b6b71bbc239082d9d1501db595b330876ed6dd6c0c25adad86319b492b04e9851b8c87c17dbc39870013ca37190c82fb78730e0022870e68d18a1850ca4f238e0c9a000013104c7890009882000026102283193c8e3872deb1e240027c2f28dc64320bede1cc0800aa20df5c6f437257b09003c5c01306e9450464e4738008ec00004e85851b8c87c17dbc397f001106ede37506ec7824002b8bc1003c5401306e985046387239c00c76dbca37190c82fb7872fa00220df71bd0dcabd84801e26009837450464e47dac018edb6146e321f05f6f0e5ec00441be37506e63c12001597820078880260dd90a08c9c8f12a031c7890009e2d481bf837281bbd84801e1e00928232723dc3c0c76c106fb8dd41b8c1ba28232723ef63c147d7f58c6f924d8001122942b99fd45dd898685316a7062792ca7e400011f96de314b6199773b3199c3a4cdbb9400008981387130963454321f3d2c222a4a6b840150c84e2d140d59e4b56d06a30f97b29112d93
              else
                0x3306e18e484c86900474c28dc643e2bede1d398009e51b8c86457dbc3a730013b20c9048d31b800022c38df1bb8372b59064864d2a01997b590648a54918f09000a4828cbdac832453ac065c3a590648e5b336a1b9b1a6b8d2c839aa063a20dc41b8837000082b00d60b20dd70d08570df1be3738370415634ca22800012f04880802338099a48a6800004c8400004f858f12001321000025a09101004650132f926b559400012b040c696f2404e8c7824002b20d2ca4920662d530a3740c87c97ff788be032800024e081a59c7240ceb5000024a091010045d01632bcd34c0849a36154b998487c5c7ffff2460b6decde04b4a00009082063477b37833a59543789b171f75e3fa4015bcaa1b4c24322e3fffc7f480244040115c058eab34d2a2508486552e626c5c7dbaf2542cb7bb5812a48000029898f09000a622121954b989b171f6ebc930d16f76b027454c7848005110b292ed60ca60490caa5cc4d8b8fedd7949130249832bd4b989b171fffaf29216394976b0a7446ad8570e46121f051ffff9134040b7bad9e0ca356c2b8723090f828ffffc8960294000129309b1deeb67853a6146e321f15f6f0e914004f28dc64322bede1d228008c9c51a32a8a0cab539a680000264200002660b1e24002642161b67025aa8196586d9c19de800004f8441bbc6f4376cc1bbdcb0874ce14ee86e183772c23cb3853a3285b573c09358ab666586d5cf06580000149490ab635c3998487c1479fffca4b66a59cc9a89d074376306ee9f593532db3106ef1bd0ddb306e54fd3eb26aa74595c3789b051f75e3f14015bcae1b4c24320a3fffc7e280229575d3454065aca9a89524c78480052414b5953513a6146e321f15f6f0e8a40047437060de4a2953532de51b8c86457dbc3a270016c41bbc6f4376cc1b954728a54d54e94538a19938a34000048c131e480048c1000024a08c9c5342ba84acb4539aa48000051163c24002920000053158d14e04ead8570e86121f051ffff210808d1512e7812b2b8741360a3b75e41f010b2b86f1360a3eebc7d8802b795c36984864147fff8fb1005b51365812d02b94d84c60e864005515fb825abac13b1a2bf70cef86f4372c1b9c75cb383398b1d33dfb8a746c2a9723090f8b8ffff905404d183a73469851b8c87c57dbc3a0f0013ca37190c8afb78741e0026c69940cd9a0000132131e240026421bd8ad5432a5f66ead8570e86121f051ffff20580b56c2b8733090f828ffff902c05ab615c3918487c147fffc81602d6ad8570cc243e0a3fefe40b011e777d11336570e826c1476ebc81202b2b8731360a3b75e40901595c3909b051dbaf2048096570de26c147dd78f9b0056f2b86d3090c828ffff1f3600acae189b051db2f2048095ca6c2630740a002f3c3c8899d035114d01b6c2a689ac609d3a51013ae1be37c6e706e54fae869456850668c9b51234000048c1000024b0263c900091823464da89342a4a29594b464da9942decefa2344580000000000048d67c436840647d5a7bd55b59b771a4800016612986b18200a062b2074961ca649c3322c80017a503d3806e5a52b346a881d245273c358fa6b066459780f0ca14b953a8381805e2908a4c0974ea1
            else
              if i < 73 then
                0x1a4ac7824002b20000269024a3010049d016593130bad400004ce049460200936026c6bcdd08c8c00015c5bd96f0271bd0dc18375e92dde0cc6580002610248020092a028be7566e8ae6c623075d6002946020092602decb9b8f04800565a1bdf5702755637a1b85e939ae0cdbcae1b4c24320a3fffc79ec0084f49ccd2429db6d8da97d273aeb14e928c28dca321f05fef0eb84004f28dca321905fef0eb8400450e2a98b1e09000acc6780002660b5525ca839b44633c00013104d3db3870269237cd62861e7100278d9359a1879c400b76c870274a9b000013a12518080240809b778735493719600009b092008025f026b4f78702746ab0584d0e04b8c98000292c16784d0e0ce8de37a1b860ddc34c63832d823f0d318e14e8c28dc643e2bede1d668009e51b8c86457dbc3acd0010e9c534cb8dc0001194071be373837000013e122c54e04b4a80c764b153833a03b218e2a70a71e09000acb40ec8e18a9c29c3189ac8e0822a70e746146e5190f82ff7875820027946e5190c82ff78758200252c53e3832da6928bd969200aafa0021ad19629fd445cec6580002720c8bc37000045701e1bf0dcbaa9a18f09000a10c67800026e08979531d558f09000a6319e00009a8200000a63a000014a185a75dd4ce517b1d240155fc0042562f398d44d95c3789b051f75e3c96004b70de2828f3a71e4b003ab4c2e45265ce88e88cf00004f84d61f17f26d54b5ab9be2fe4dab9c2b94643e1bb83aaf0012b94d84c60eabc005e5728c8643770755e002e540610755e002d30b11a9973a23a06f9ac50c3c86004f1b26b3430f21801e88bf936aa5a15640488bf936ae754244b9149811331c2b94643e1bb83aa70013cae5190c86ee0ea9c0042848962353022663a30a37190f8afb78754a0027946e321915f6f0ea94004c2c2e936aa4d2a019d7d285d265408a9231e1200149051d7d285d265408e80719fa50ba4ca8316b195219fa50ba4ca851b2b8741360a3b75e42f804b2b8721360a3b75e42f8046b2b8626c1476cbc85f0095ca6c26307536002e338db2ec24c1a238e9c2e370000466071be3770dd058d000024502e2e370000462071be37383716685594000090c09cac6d4900000a10b1e12001490000241020000052868de8d4000097821978ad8d78370c0dc37af376d998397872709d0b2a86f1362e3eebc788400ade550da61219171fffe3c4200455958af3566e82b9b188c1d4380098b8ac7824002b2d0438b9bb041b98de86e306e5639f9709d2530a3728c87c17fbc3a810013ca3728c86417fbc3a8100128714d000009e2c617132870253458da6a499438338065a49bf51c29d318d2c39a686c1b4d64b0e0cbd076d07b696e40000002a1e5493de2293d2e5d2766257ea2062e00001c2bad9ae4d21e9baf237346cb4258c0c7419475535810c84e370938e64827e34de8d900009d44868c75c82aae8ecbb0a68072527b0d93
              else
                if i < 74 then
                  0x6d883763c2400292e0dd41b98f09000a62306e6b54346b89b9d36c41bb837506e63c24002888c1b954347ac24dcb6db60b22a8c1aa089823ad95481bbc0dca06e150dfbb4d4b60000898220dc0000292e0dd41bb1e240026c2f0400f81801306ed35aa1bf769b9d36c41baae0dd41b98372a868db769b96db0364551836cda608e9b620ddc1bd0dcc1b951810766d3045b6db0fdaa8c083b369863ad8000224220dc706ea0dde0801ef900260dca836e0c99934db0837706f4371837618436e0c9a96c000114441b8e0dd41bebc1003dea004c1ba8610db8326e76c41b9c1bd0dc60de8610d88a0c9b9dd850b868081bc8a10ba0dd214606e31b4a92146c6a9713090f838ffffe48e0441ba4851b1aa5c4c243e0e3ffff92f052428d8d52e26121f071ffffc9382e0dc18376f45355000004d844a9004012281646ef4d5252428d8d52e66121f071ffffc90c0a53490a36354b898487c1c7ffffca629c00009908db5efe813ad841b9c1bd0dc00009482cc1ba48bbfa04b6da4851b1aa5c4c243e0e3ffff9270441b9c1bd0dc60dd299177f419e925850c40f011ce4b0a1881e020a2de9ad084de9a6b552428d8d52e26121f071ffffc9108837706f437600004841660dda694fd025b6d2428d8d52e26121f071ffffc9708837706f437490a36354b898487c1c73fffca4800012c4c1bb1334a7e833adb08373837a1bb306e954a69d20cb6dc1bd0dd860dcb74a69d214eb106e92146c6a9713090f838ffffe4885b837060dda728d6c41bb837a1b80000962d794c862c5823e0983769524ed34018c3b49384b740ed24e13ac000119058837706f43718372a1e51ad2428d8d52e26121f071ffffc962c0747a1ed35b6cc61dafd0fb1e52db6db6cdb7cf5fa1f63ce75b606c0f71312344a00008f088376e0de86ecc1bbd0a0f7133269b000013c58236283dc4d4a68800022c3a20ddb837a1bb306ead6c507b89b9c0c1ad941f7213047400008e2dc1bd0dd983754b61ee26a4d6db106edc1bd0ddb5e53218b1608a260dca5ba5b0f71372db620ddb837a1bb6d794c862c5823260de85ba5b0f71373ab2a86f1360e3eebc7adc00ade550da61219071fffe3d6e0045c37958f240025208837915c1b860dde349230657a9711360e3ffd792704206e4906552e226c1c7dbaf24e0e8374906552e226c1c7dbaf2542303713453759400012616c1309cd35446500004885b349fa66809db6c41b800012105c1bd0dda4832a9711360e3edd79210460dde7f4c7140ceb6d88373837a1bb3306ef2ca668096db106e706ea0dd99837626594cd033ad6f2a86d3090c838ffff1ea700220ddb837a1bb6f612007a9c0098377a5628d6b2a86f1360e3eebc7a940088376e0dd41bb6f0400f52801306ec67d59a6b6d84a5fac096d6f2a86d3090c838ffff1ea1003a20ddb837a1bb6f612007a8400983754d2fd60cec6d988a9a5ffeb14eb59543789b071f75e3d3a00441bb706ea0dcf0400f4e801306e56d4a34db02a1b3569a6036c33b66a12db04e7ad9a84ed0dd0c05a1bd0ddca1801d7f800a1c6a70990690dc86e4372e05000082080220ddc1003afd0014d097238d984088690dc86e437000044a804000207e00c60b20ddc1003afb00151fc25c8e36610a23632c00013681685c6e000089300e37c6ee1bf42c0ba3f84b91c6cc21c4d8cb00004d60400004d605c5c6e000089100e37c6e706e000027b025de8fe12e471b308914dc0eb9a6d653600018ea6289be1481261f8a8bf3db04f41d3168e5ee848f712204302b41dcc6bb5f0d0527c4dca515870972ea78847e602eda678b4154baf59783d3f5e23486111ca311c8c530dc82baa4b2e93
                else
                  0x5085a20df86f4372a60dd4baaeb433acaa1bc4d838fbaf1f89002b7954369848641c7fff8fc48010ae6c223077e6002e5d7976d14ce84cf42c975749c670a3728c87c57fbc3bef0013ca3728c86457fbc3bef001165d5f9419d0000099099aa16da38a0253c4cc00002921d22b0a1886d00ac768e2819d198b68efca0cb0334768efca14e9ac28e4643e2bbb78867009af28e464322bbb788670083945614310ce01a3e29a686c1b233c5012c609a38cf140ce8081bbc1be8370bca34083770de86e4697b4d0ab50c799a5e12a498f09000a4800005110edccd2f19d61474321f15ddbc42c804343ccdfd78cb46146e5190f8aff7877aa0027946e5190c8aff7877aa0021e6beabc658196dcd7d5794eee0ac40a0ca967e86800023a80800022bc02c7a40023a8085271253cc8d0c7890009d40840dd216a1741ba20a303710938929ea4d0a994000026780c8ac06c24e24a7b95240000142163c24002920000133404000028e0d01b0938929ee743500000996020d09211e0a7822d8000229403a20dce0de86e0000144460de85a684908f053c31d8000228c0220ddc1bd0dc306e5a6849c8ef053c51d8c9800028c2ca08373837a1ba6849b8c8a7822d0c7824002b8b50000052843424dc6453c11d6d8f480046301106e706f43754f612007d4c0098377869a126e3229e18ed88373837506e3c1003ea2004c1bb17dad09371914f1476c41b8e0dd41b860de89a126e2e114f0c7466068451dc6453c316db63d200116c0441bb706f43767b09003e96004c1bbc5baf6bc67404a0449fad00dd6a20789d3276a20799d820dce0de86e0000149258f6a207a9d0106ea1b9c47c7894e85235382230aceb6c7a4002278088373837a1b8b06ef1ae23e3cced88373837506e2c1bb0ce6e23e3d4e80485184e534db1e90008920220dd5706f437000009b0bd84801f3900260dde6093b5b000044701106ec784800525c1ba83731e24002642f0400f9b801306ec75822709d36000088a0220ddc1ba83731e2400278bc1003e6a004c1bb1661b384b6c7a40022180e8837706f437183738e61b38cedb60a98fad4d9ca75b000047901106ee0de86e314c1bbd0f29ad800023b80b28837706f43700000988260dd610f6a74c0000567400000139055789610784e8947641e33b7ad824e5847e799dc600011a81608497f0dd3f3dceb6e700008da0203e863a3c25b7b3800046b0102e218e8f19db660a968618e8f29d019460b8f69a6caa40dde06e50377b09003e3600482173c25b00004520441b80000525c1ba8373c1003e32004c1bb556085cf19d36c41bb837506e306ebd065cf196d810b8fa0cb9e53a18f120013b0562853534db1e90008840aa20ddc1bd0dc00004e41a57b09003e22004c1bb41529eb600008f8220dc0000292e0dd41bb1e240026e0b1e12001461782007c3c0098376aad504c4e9b620dd5706f437128c1b8f4b898941f8ccda0103c38000ed2e22b78b6911b0de10371a924943c3c21a4000729b2253dc3ee8b766544e4876dcc425c6a8a8602c3e115b87816ba612e64b90512ab97f15104d262309105e986c9c47c4f7849cf12e93
          else
            if i < 78 then
              if i < 76 then
                0x6b65bcaa1b4c24320e3fffc78160024377c37506e6f61200781600260dde458ad96550de26c1c7dd78f02400486ef86ea0dcde0801e0480098376212166e9b21bf0dd41b8c5306eb694d6bca64302c5829608103700001310597c1b8da568000052416d521bf0dd41b800002842f61200780600260de60cb6b76c86fbc37506e78200780200260dc9ac968274000028a0b6437e1ba837000005116bca643058b04d84c1b86406b04ca980001430486b20358675b6c07dba3dadbd605d474784edb0172d1c7478ce863c48004d41081ba8a7037681b94e5355256c86e00002660f0dd41b995ec2400ff9801306ef09cac7848005258f09000a62d90dd8f12001310786ea0dcc7848005085e0801ff100260dd87693b75b21bb1e240027c2e1ba83731e120014c460de06393b5496c437000013a1e1ba8373d84801fed00260dc56389c275e51d0c8649776f1057005af28e664324bbb7882b802d79471321925ddbc415c016bca38190c92eede20ae009e51b4c86496ede1feb002f28dca321925fef0e0aa00178d9259a187fac00b5e5190c8649776f10570068aeff609933116854206e7037681bbd84801fe90020b8f6b602db42e784e8d90df86ea0dc60dc065cf096d80e9781973c674dea437e1ba83718370353b4d6db03603c86ce32db36065c41e436729d6d90df86ea0dc306e6a6ce126b6d8178629a9b394b6db03b4314d4d9ce7786fc37e1b9c1bde0add3a7890d28561ba9c880103f00586ec37000046d010416c1b815b3a74f523449000090c08c59004012f816f7acbb3a75e089a248000482049400002620c802009740ba4e7acbb3a75e28b55000004bc16294939eb2ece9d78e3a0b282a4f066caa1bc4d838fbaf1fc9002b7954369848641c7fff8fe4801000009582b282b4b06742a000004a4165b53e409524c7848005240000127068b6a7c813a016d4e93c196c66daac36a749e14e8ae536531838148004e35c9a68a928000025c2cb99bc812a48000053163c240029200000950d1733790274542e66d27832c31b618733693c29d16550de26c1c7dd78fda8015bcaa1b4c24320e3fffc7ed400800004b1b99b6960cb081b9f837281be8c0dc4399b69614e6087336ddc4dce857361118380c8004bdca349140cb6fbb4d000004dc131e240026e08595b6e096d563c48004d4168837d786f437a57b09003f5200586e952cadb70cef5841babc37a1b995ec2400fd380161ba9656c5d629d800009882106ec7824002b3c37506e3c1003f4a00586ec92ca3a6dc53b6106fbc37506e63c120015c5e0801fa3002c37949656c0b529deb0837e1ba83731e09000aa2f0400fd080161bb9656c5eba9cec106fc37a1bb6c3745141c8baaa011d63c48004c84aa40dce06e50377b09003f3a004cb2b69c794ed841bef0dd41bb782007e6c00b0ddaa59474d38f39d8106fbc37506e61ba9656c5b63ce76c106fc37a1b986e4a2b6243b1e023ac28e6643e2bbb78800802d61472321f15ddbc40040130a37190f8afb7877fe00251bdb15aa387e54009ac28cc87c5772f10010046f8ac50c3f2a005ac28c8643e2bbb788008035bd7cb3253e4d0f1433d46b8a037754fd3400004d4114a36ba83c4a8c2d106ec7824002b3c37a1b8000129075306f052eba83ccca18d79a39459a80000000ff7697d42dd4a38caa321a8f102c2972d577373912178c81c8c4200883288a220d46b13a618f3400002f8615cf43222190b6961b1021c771c1646523c9b8579ce6699a3d98a558ec3ccd2128622a1874ea4
              else
                if i < 77 then
                  0x346c2b9743090f928ffff90f7004d0000136124010049b0141ba26b2b9741364a3b75e43d40116570de26c947dd78f2240056f2b86d3090c928ffff1e4480092008024c80ec1f9a6b415ca6ca63070f1000a4010049701766e4d42230000acec6704b1f2f9200a1b00919c132f0200a1b00ce00004d18ce096bcb23219f66c14360125f3cf90264468d8552e66121f071ffffc92603220caa5cc4d838fb75e49301911a37954b99848641c7ffff249808169273e419d1851b94643e4bfde1c3ac0027946e5190c92ff7870eb000889229a186f1248aa7b46e8190c4afffbc4f580586ec37000013581d6c1b831926b6800401445b03e24809ae536931838728005400200a4c1a3e24819d0150000122404e3c83c4b653ac0f13a0081bbc1be83718b23e3cca1bb86f43761b9978b23eed3e7495851b8c87c17dbc386d8004f28dc64320bede1c36c0021838a68960dea5c04e38ef46502805251bdaa5c0c2431c71ffeca0500a46a5c04e38a7465028049004012f812df787352c1bd4b809c71de8ca0300a4a37b54b81848638e3ffd94060148d4b809c714e8ca0300e92008025d027a6f0e04ce5b06b536821c19d186e61bb0dc4b60dc290e69a4c8d1b0aa5c0c243e2e3ffff92b819906552e026c5c7dbaf2570332346f2a9703090c8b8ffffe4ae042d748e04b5b03782ae91c19d251bdaa5c0c2431c71ffeca7202c141055d23853a6920caa5c04d8b8fb75e4a20585a770f1269a4a37b54b81848638e3ffd94d405ea13a3a9dc3ccb4d251bdaa5c0c2431c71ffeca6602c0000288859c753b87a9cc0cd2823a9dc3dce998b7af4ee1ea5b032cf7af4ee1ee74514e2867eaa680000266098f12001330400004d410e14ebac7824002a8840df55d06e4a303709450d44ea312a631d4cd75e25ac33a99a9ae0c9faf0471e09000acb425cd103b29b9db443755c1bd0dc60de04a99e008f998236f2a86d3090c8b8ffff1e228008437d706f437054db98047ccc31db64373837a1b860de04a9a21d08f99863a3615cb998487c947fffc85680234725103da64d1851b94643e4bfde1c2a40027946e5190c92ff7870a90009c1440f69934540cf882881ed52a48c7848005243cf882881ed73a038b582881ed72d2ac6d8c71560e6e03b418e91a37954b89848641c7fffe46101636c71560d47701da1460caa5d04d838f6ebc8be0241954b989b071edd7917c0441954b889b071edd7917c056550de26c1c7dd78f0cc0058832a9626c1c7b65e45f016dcad642a81f710c7468d8572c86121e951ffff213a008cae5904d4a8edd7909d005a3795cb2184862547fffc84e80238a58d84580004f879586ea72200426c0161bb0dc00004941b06e114534213600013a1129b05e29a84d80004d874000014c502971404e8107c535c5033f0df86fc3738370e298e78a0a7415ca6ce630708f000a0d5c5012e1bf0df86e706e3b9ab8a067415cd84460e1160012cdeed34e1bf0df86e706e389adc128d300004c48051a35e53219ac582624031a31fa4002624028d0af6990cd62c131201465bc57d590ef3a70df86fc37706e67a8d422c00027434a6290df86ea0dc6572c826a5476ebc84280250a60dd8bca7e9a84580004d8400004d8400004c4121bb1e24002620f0dd41b8cae5904d4a8edd7908300400004c604c1ba9f907896bca64302c5828b0231e09000ac840dc00004c2077c1b8967e41e677ac784800512042ad794c86058b051205092cfc9f9ea76c092b65f27e7b9c78480050a04000014281596707707a9d321bbe1ba8370c1baf7b0f1250a6d90278a4a48000000d8b423ecb766bbcc9c8c2b094be6469daad520003f2fdbc74a3472b58c411d0fc6693468c067390bc439aa4393a750843387a2c9830429c690b54000711b19cdc5e3017a8e4d7ddc9b2b41f200cb2ea0
                else
                  0x288884d4e688013707532000137040000284308c2e000024302000004d4162b1e26e80563d8ad800012f04000009882d54fecddd41948be2b41440000a226c43be6d1000029280413e027407377cd6c00009282000004f16d95b7c04e8483728370229858250ddc3746e6aa298586742b94d84c60e2be0012f729a253585190c87a565dbc4a846bca32190c4acbb789508644ac0a1895096656e09692400024c2000014c55655d995b8675851d0c87c965dbc48841240002442d664b65b867a496050c4b1037c962861e768009e364966861e76800ab2f8adc33a01595cd6e196c2531912b6050c5785b2965735b8a75851b94643e0bfde1c5440027946e5190c82ff787151000870a02d1a30dc8553da3744c86256bfde26a200b0dd86e000081440088b60dc09042808c9a032cc01004f85b0482140465a00000a10cc01004e860f120850129d2a0c6c5d2410a0273b71be37c6e000101c05b837145d4e4e28040470a37190f8afb787145000946e6c5751c38a28005e51b8c86457dbc38a280043745650c38a28004cf1217ca031d11d0ae536731838a1800485c90428094b608370d7bae909d0e0808e845c6f8df1b800043e05c1b912085313d49a2a4a000027c20caf4a4214227822a48000053163c2400292000027421457a5210a113c11d15615e94e4e2844f0c5b1883778dd1b9af2990c0b160a498372a89e94e4e2844f147459543789b171f75e3ccb0015bcaa1b4c24322e3fffc79960021599e34494f72deade550da61219171fffe3cc90017946e5190c82ff787133000883778dd1b9bd84801e6480098377a8b270d1029e08ecc28dca321f05fef0e262001106ede37a1b998372c8b27f8d1029e18eb316b7d1253d49a06a196b7d1253dcb4dd5296fc40a7823875296fc40a7863a0906ef06ea0dc14b7f6de453c3143763746e8d296fedbcaa0c74e1ba9c88010181e1bf0dc00020302b1a25e5032c914d422a7344009e308a9cd100274308b14f73d4009e209b2d926b40000268800009b0b1e24002688167b49013c22a734400990b02832da4819d6a0ae479a6b422a7344009a203edbc9e04a249346c2b9733090f828fffff2726569ede4f0674b2b86f1360a3eebc7952002b795c36984864147fff8f2a40042bd1669a1319116570e626c147f6ebca222632231657b8731360a3fff5e511263222cae1cc4d828fedd794214eb7d2c095240000298b1e120014904d69b7d2c19d660b6b31960cb263222cae1cc4d828fedd79494d9ed6632c29d3612d75f2c1963c120015934aa64f6baf9614f27ac175f2c39cce7b4b45f2c39d21b90dc86e106ee0801c404002a7220040060054e38dd4483486e43721bc102a41bb820070ff000a9c880100080171f91c6eaa43686e00008bf00d0de86f182a8371b96251d32321fe0098fc8e37552344584580004c20421786fc37e1b9c1bf429f23f238dd5c9a2ba800009f092008024f8092b20ac8f91c6d408a92000014458f09000a4800009d092008024e8080000531898ac8f91c6d418c4c6dcb248e50d8000a33408cd02a25914466c2512cbb063ca91b32323cb7608643c91d2f723d15d1c755813d87302beb907443208f0e45d408c59491328a4cb2a074da8fe364b0d4c8331c319b8e05ea8def2e94
            else
              if i < 79 then
                0x865b3e38335ca6d263071f3000a4d6cf8e0cea3260000a30b2b0a3728c87c17fbc38f88004f28dca321905fef0e3e200123fb87896aa000014216c0d9a9fdc3cce448caa5cc4d8b8f9baf26c2c12344fee1ea7d6083ad7f70f53840dcfc1b81d486fee1ee74cc212fee1e658c4b1e7497f70f73a62e37637c6e00010c601085706e3cda530dc926a9e51ba264312b6ff78a46802c3761b960dc36aa6146e321f15f6f0e3be0013ca37190c8afb7871df000860616129d1ab615c3218487a547efffe566129d16570c826a547eb75e566129d1ab795c32184862547efffe56400004ec1044f937455d10000298b1b0b6a9bb06abf6aa02739900009e215d9b55013a1ce4b2b8641352a3d6ebc9a2c0b915b155c9ba61b986ec372c1b80714d6a6146e321f15f6f0e39e0013ca37190c8afb7871cf000863d50e04b40d7c4f5438332d6160643e66cdc26424960d992230990a5af2c0c864cd9b84c84984c81084c84f3927aaa43bce8cd90e78e687065a6146e5190f82ff7871c70009e51b9464320bfde1c71c0022ea78e6870a730cd59278e6870e7411586e61bb0dec1b8250169a1289900009f09b07eb2808ca989a9900009d0a353f59404a63230000567786ee1bf0dc38867eb2809ce103730c0dc6219ed804a7409900009e2824fd65012946460000acef0ddc37e1b86b24fd650139cc19d64bda50b6249b438e9c3770df86e22a2ac9276b9340ae536131838d8800505455924ed72d54d81b1a1622c926d023b0368c91622c926d063eb043852c45924da0c7081b98606e0e14bd9964936851da1ba3746e9c0a506ee50c00e34e001548053c1a20dc41b8837539100209402906ee0801c694002a72200414e005b0d8454ed10024980a60b8dd4e440082300e37c6e000104601e1b8102a4f1b08a9da20049101000024880e375391002084038df1b8000410805215c1b800012fc04f3611538d100298eac3753910020a1002c3761b800012f40400020a100222d8370d29b00002b3a214538d100288a8200014468004014e16c830b32c9b484461318128004014a193a0c6e82b94d84c60e33200117b95aa86ac54aeedd02dadf704d9543789b171f75e3d290015bcaa1b4c24322e3fffc7a52002357167b826b9b188c1c64400228a3fb82745494000097c08e562cf5422a71a20052611538d100298c22c53dc7a801498454ed10025d02211538d1002943469eba2a00004b60415fa7eb6e11538d1002928454ed10025902211538d1002842f534fc3c4e8b2b86f1360a3eebc7a3a002b795c36984864147fff8f4740046aaed3f529b00002b3a00513b0f13b3620dde3746e6cc1bbcaee7b0f33a0ae536131838c08004a9d3f58e4800049e07559ca01004f19b4a4e1e271a536000056660080268cb2e3538799e9258143125810cd39402009cb0a9c3c4ec22a7344009d8362b0dcc3761bac1b80129ba884d4e688013905320001390595b07b60109428ac9f236a46a80009cd5143024472571a900f2bd68e40aa2f28cfc0e145c4359b0f9de403098cc8872a96d0f354c27e29930966a4db75d71f82b10fc5e18ca976980af2225b3ddc543a1910e7e42a39352e92
              else
                if i < 80 then
                  0x10dd8dd1b90eb87ff3d4e821153b440094a02000025280c4292ac4b8f6a1153b440094602d0000251808000051e0400002988971edd5cae68213400200a2c0d000802929a25d0b9a094e821153b440093a02000024e8082ff9e25a2e17fcf13ef0bfe799d0658454ed10024b808000092e0230ba2ac750861153b440092a02d000024a808000050204000029608fa55b204b04402da001005245000802960d0008028a0a6890c0109d08454ed10024680894000091a03228729528c26a73d1002b309140002b329c22a73d1002b3a081bf0df41b8b2961beb1ba376b0a643c2c5828a09a3cadcd817db1e504e810df570dd1bb585321e162c1410531816a5184d4e7a2005661228000566538454e7a200567786ee1bf8370974918119cde51b9464320bfde1c93c002081b9c0df41b896390c604a75b6f86ef06e23c60425b6cc37583701c20f18129d0422a7688012d81000012d8109ead1713d62393f7418f09000a70b94e142ee9ea3350000566139454e7a2005676538454e7a2005671ba9c88010410071be370000820802000014281e1beb41774f7461b924d53ca3744c86256dfef14eb00586ec3754912bda38190c4adddbc4c82004173b4c4e37539100207a00e37c6e000103d004e0df4355ced333b28c26a73d1002a8c2450000aa329c22a73d1002a8abc37539100207600f0df86e000103b0041985313c306614cce146e5190f82ff7872370009e51b9464320bfde1c8dc0023dccc2999d8ce8000288c2728a9de88014455c6ea7220040d401c6f8dc000206a00c8bc37e580972a33a0000a4c2728a9de88014900000a4ca708a9de880149c6ea7220040cc01c6f8dc0002066008000051c1e1b800005286825cbba8c37249aa7946e8990c4adbfde29ba00b0dd94912bda38190c4adddbc4c66004078bb509140002b3b8dd4e44008178038df1b800040bc0100000a182e0dc000028420d8f1709db0a37190f8afb78722d000b0a3728c87c17fbc3916800486e63746ef0400f70c00586e546cfde0c9a9d31ba9c880102b0071be370000815802706ea8d4f1709657367118391480059886f8dd1b986ec3aea78b8ceca309a9de88014c61250000a6329c22a77a200531d786ea72200409c01e1bf0dc000204e00843d7528c28a77a20051121450000a23a5fd887513c3dc43a99d0077a1d44b01f952f43a99d9461353bd100288c24a0001446538454ef4400a22ab0dcc3761b8009528c26a1b8895fa70c526121912b50a18a4ca708a86e2257e9c31491912b00a18a4f0ddc37e1b800805ba386ee1bf0dc3a816b4a8358f6cd4084e625184d4e7a2005671ed9a8119c4b66a046786b9a8119d21b90dc86e483770400e41e0015391002111002c669e8d8cb00004d6056171bb1be370000806802582f0dd031d90ca664d8cb00004d20400004d204c5c6ec6f8dc0002016008000099202e0dc62ba3b2194dca32300005677561ba9c880108580161bb0dc4b60dc3e5e9f2066608ce980000ace92a4e2d5b0ae190c243d2a3ffffe5386549c56570c826a547f6ebca70ca938b56f2b8643090c4a8fffff94e1351f97a77920ccc31ae6c623072050008bf28f277920ccc51ae536131839018004bf2f4ef1219986319180002b3aa800002842313e5e9f20646f0c74c7824002b2000014c44f97a7a8c0c8de28c6460000ace8000028889f2f4f704191bc51d836da9be5e9ea104191bc71d186e42a9ed1ba264312b5fef13fb00586ec3712d83702f4ff64333045a15365e5e9fec866618cf9504eadc2522000000009d337c4efd0c504b237c40333917c6fd03146bd9844d2a9d03418305c256b2a6099bf31eccc82334c5aa928490128a864e7a611c7726b1309970d08936f9e803fa5d1e8f3039c9d2e94
                else
                  0x6a1f21390de2e3000350fcde4f1f1800371b90df1bf0dd6001a89d1390bc86efb6002a66003713800a7d9000713f0dc6006e2f45e89efb801586ec2f4cc01b8bd1780032fa800513b0dcb00d21790bd49801513d0be86e580d217e2f45f13802b0dd85e581a8df48151ba378f01686ee50c00e51e001c880549e0d21b90dc86ea72200423401000086700883770400e51a001539100218f00297c351b80004328051ba370000845803e82a837728600728b0008000431a004d68a3486e43721ba9c8801089004000218c0308a9da2004bb01906ee0801ca24002a7220043160058cad34d063c240028302103751461786fa0dc505b06e35b36812c7824002a8c22a7688012dc0755000025b808000050301e558a75b368338f048005661153b440096a03a000025a80d28a75b3eaf298454ed10025980e92800012cc04000029f0214eb65517298cd400015984e51539e880159d21b98dd1b8c3782275b3e975ce7d043763746ed794c86058b053604a6b5c3d17b808c3763746e5319d70f45ee0630dcaf68c864312b0bb78a283c3746ed794c86058b052e0493ad954541398454ed10025480e800009520209d6cba0f53b15b15b157300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000115e45c77f53e93418d5b028051970eb5eaf1a4a72f3b51f2c92
  else 0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let page := rowDataPage (i/4)
  let slot := i%4
  let sizeWidth := page % 256
  let offWidth := (page >>> 8) % 32
  let sizes := page >>> 13
  let offsets := sizes >>> (sizeWidth*4)
  let first := (offsets >>> (offWidth*slot)) % 2^offWidth
  let next := (offsets >>> (offWidth*(slot+1))) % 2^offWidth
  let body := offsets >>> (offWidth*5)
  ((sizes >>> (sizeWidth*slot)) % 2^sizeWidth, (body >>> first) % 2^(next-first))

/-- Add the earlier length fields in parallel. Pairing adjacent lanes leaves
at least four carry bits for the sum across all sixteen row lengths. -/
private def indexedRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let w := block.1 % 16
  let sizes := block.1 >>> 4
  let unit := 1 <<< w
  let double := unit*unit
  let copies := ((1 <<< (16*w))-1)/(double-1)
  let filter := (unit-1)*copies
  let sizesBefore := sizes % 2^(w*target)
  let pairs := (sizesBefore &&& filter) + ((sizesBefore >>> w) &&& filter)
  let offset := ((pairs*copies) >>> (14*w)) % double
  let count := (sizes >>> (w*target)) % unit
  (block.2 >>> offset) % 2^count

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def basePage (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        if i < 1 then
          0x1533102e0d0c0aeac986130e4e0d0c0aeac98614b290ceed0aeac987c60eed0aeac988a7c610ee0c8a698605953310ee0dac8a69860594b2f0ee8c8a6987c6059310ee8c8a6987c60596f4b2f0ee4cab09282786a4f6d4b2f0ee4cab09282786a4f310ee8e4cab09282786a4f49270eeeeacab0969282786a4f554b290ceec8b092786a4f550ceeceb09692786a4f2b0ceeceb09692786a4f06ecccb09282786a624f45311f0afaecd8c4b29a826c523c281400000000000000000000000000000000000400000208416284448
        else
          0x17955270ceed0ce989692827a786a604e45550ceed0ce989692827a786a604e45791b06eece989692827a6a604e44eece989692827a786a604e457955230ceed0ce98928c827a6a604e453d270ceed0ce98928c82807a6a604e44d098614522feed5322feec97552722feec80533d2302ec9a7d2302ec7c53533102ec807d533102ec577953312d0ce0af532d0ce0af1efcdec2aa8a6a645c5244382e22180a00000000000000000000000002000080200400020208416284448
      else
        if i < 3 then
          0x14d2f0ee4cec6b49a8a572f0eeccec6b4ae9a8a572f0ee0b48a5979552d0eeee0b48a59310ee0dab48a594f2f0eecb4aa8a592f0eecb4aa8a592f0eeed0b4aa8a596d533102eaac924f6d533102eab2ac924f533102eaac9282784f7955310702eaac92784f310702eaac924f26ac924f49270ceeac96924f3d270ceeb2ac96924f02eedacebcae9e9080705e4c382a221200000000000000000000000001000000000040400200416284448
        else
          if i < 4 then
            0xbcaa857faa989185817f989385817fa98555a98555868555a98776559e9893835755a7989383575532988d83665755a95755a9813c2ba981322b75aa9897877b75704daa9895877675704d971e0bc72d99af5288e192a4480800000000000002000000004000100800004040400200416284447
          else
            0x817776b6a9988177764db6a9988177763aa998817776413abcaa9883817776937b777640aea49386579c9386574daa9386574daa9386573abc8b8367578367573abcaa9186529c93865240a998816652bcaa987f777568635a5649453d393534292217c782cd29711fba6ac15a64474c1300000000000000000000010002000080040004200608406284447
    else
      if i < 8 then
        if i < 6 then
          0x9c9387837557568b8783756657569887837566575630a9988781753aa9988781753a2ca997878575572c97714dbcaa9576714d4d2c97724d2c977167622baa977167622b777167622bb9a797766762562ba797766762562b9777686762562bbf628c986f1ab258a9321365870700000000000000000100000000080800010004200208406284447
        else
          if i < 7 then
            0x1772f04f6eeeae8c6c4b4a8948e826c5645532704eae8c6c4b4a8948e6c564e457b3d2f0eeae8c6c4b4a8948e826c564e454d2f0eeae8c6c4b4a8a694826c564e451b0eeeeae8c6c4b4a8948e826c564e4577492702eae6c6c4b4a8948e605645532702eae6c6c4b4a8948e746056453101795531030155310b0179552b0b0301230b03016953310aad7553310aac6c4f53310eecad310f0cecad3512f4d2b2927456524840342c22140a00000000000000000000004000080800010004200208406284448
          else
            0xb8a593836c654783736c666597877765413a87777665413aa49682773082776630a8978277663a3093877765309787746665308774666530b8a4928373686362472c2bb8a49283736362532c2b92837363625a532c2ba99783736362412c2b2793827b746362362c2bbba8977b74636241362c2be9b7462b95e9cc8f05e314e78a0b00000000000000000000000000080020080004202200406284447
      else
        if i < 9 then
          0x968682716630aa9693868271663a30aa93868271666430bba49387716530a99371653a30a9938771653a30a998868371666530988371666530a792732cb4a7927573472ca79283732c299e9673412ca29673412c9673412c29b8a59386836c655a2ca69386836c655a4b2cd796e549b1e03864b93a1385c90900000000000000000080000000080020080004200200406284447
        else
          if i < 10 then
            0xc7b9a38247b9a38229b6a7938236b6a48265aea482654082653aa38641864136b8a4864136279693866541969386654127a998968665413a9896878665413a9896868565413ab6a78230b6a48264309f2a3417ae1ab25ea521e2e4048500000000000000800000000400080020080004200200406284447
          else
            0x8000400080020080004200200406284441
  else 0

private def base (i : ℕ) : ℕ :=
  let page := basePage (i/16)
  let slot := i%16
  let width := page % 32
  let center := (page >>> 5) % 0x100000000000000000000000000000000000000000000000000
  let offsets := page >>> 205
  let first := (offsets >>> (width*slot)) % 2^width
  let past := (offsets >>> (width*(slot+1))) % 2^width
  let changes := offsets >>> (width*17)
  Nat.xor center (explicitChanges (past-first) (changes >>> (8*first)))

/-- Restore the increasing eight-bit edge labels of one row. The quotient
counts complete intervals and the following low bits select the position. -/
private def restoreLabels (width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bits => bits
  | count+1, first, bits =>
      let quotient := leadingZeroBits 211 bits
      let low := bits >>> (quotient+1)
      let label := first + (quotient <<< width) + low % 2^width
      label ||| (restoreLabels width count (label+1) (low >>> width) <<< 8)

private def restoreWord (bits : ℕ) : ℕ :=
  let gap := leadingZeroBits 22 bits
  let part := bits >>> (gap+1)
  let width := leadingZeroBits 64 part
  let count := (variableField part).1
  let prefixSize := gap + 2*width + 2
  let labelWidth := (0x6c36db6db92496dbb0 >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (restoreWord (indexedRowWord block (i%16)))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 6 k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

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

private abbrev Good (i : ℕ) := pairedRow db mask 6 21 i (rowActions i) = true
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

private theorem eightPages {a : ℕ}
    (h0 : Segment a 128)
    (h1 : Segment (a+128) 128)
    (h2 : Segment (a+256) 128)
    (h3 : Segment (a+384) 128)
    (h4 : Segment (a+512) 128)
    (h5 : Segment (a+640) 128)
    (h6 : Segment (a+768) 128)
    (h7 : Segment (a+896) 128)
    : Segment a 1024 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment 0 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 1024 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 2048 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 3072 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 4096 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 5120 22 :=
  by decide +kernel

private theorem allRows (i : Fin 5142) : guardedRowValid db guard 21 i = true := by
  apply maskedRow_sound db mask witness encoded 6 21 i
  apply pairedRow_sound db mask witness 6 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 (append page1 page2)) (append page3 (append page4 page5))) i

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

private def rowDataPage (i : ℕ) : ℕ :=
  if i < 23 then
    if i < 11 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            0x36606d48e276f3cfc818e841f90fc86f60fc607e60dd12def39ec9c8d3720fc183f6d0f53bb8e7e40c4d0081fea160f53bb8e7e4145b103f481f840dcb01f80000511581b85ac1ea7771cfc838c203f2922a20430a4a5ac1e9c3bb8e7e42474da41f8307ed60f53bb8e7ff21c5b621fa40fd207e481f9a8a583d4eee39f9071db083f881fc40fe207e452c1ea76f1ce7e4247441f883f881fa207e986b620fc41bac0fce14607e60ddcb1ad883f91441bac0fc000091408c0fcc1bacd05298a388a94d8000159d0101fea90372c07e000014105606e0af1375b107e106eaac0fc303f306f30ace4809d883f08372c0fc60dc22ace481994d8000159d6c41f800009f08837581f8c0fcc1b85630d04edd0fd90dc61fe375d561043cf69d00407e90372c07eb0370bd05a94d8000159d0101f9206e980fc437808272207e1607f0b0c3f9a0453a3107e000026888376b8c74ac6ac09082b03f181f983780eef3ad883f0000139106ed718e958d5812e1581f8c0fcc1bd07779dd6dc83f0307eeb44a681a852a2d6dec83f0307f0ba44413b6cc0d975fa4433a6c41f88376b8c74ac6ac0922b03f181f9837148bb912da41f8183f7c76917726740407ea2a40ddb01fac0dd2928d6d103f52ac0fdd5494d6da9203f000009b08603fb44a5aa22d883f000025c220df5607e303f306e552da2da1669cec41f8837581f8c0fcc1b929a2e44cb6808e80407e481b9603f2c0dcd608b6859a72d103f62c0fe1aeb04b7542da063a6c41f841bac0fc303f306eb42970859a526802514b842cd394203f6c0fda65156102d208428eb620fc41bac0fc607e60dd6e59a1235b720fc183f6c1f56e59a526b6d986eb58fab72cd396d99872c72c7a8b96d011d106e20dc206e103f6a4a06883f107e103f081f92a9283441f883f881fc40fd549434b07f60ff607e549469b107e20dec1f88b303f306ee4a4a69b107e4a20dec1f800009f0cc0fcc1ba8e52d6c1abb28e2909903fd12e2a948cecc41f8000052441bb5c63a561ab0264360fe607e60de025c552fe54eb6dc83f0307eecf93d212903fd18be4f48cec41f88376b8c74ac35604e6c1fcc0fcc1bb4e238bf933a6c101fd2a40dcb01fac0dd6687103f6ab03f76e22bd2407e00000a22180ff31e26ed840fca0dce07f42f3837e179de0e61eb3a0080ffa288342520fc31451068ce9b21f90df87e42fb07ec37c5f099ee9adb743f10dc61fe376f844cf496db6643f0c7ee8be1133d6781145669119d40009f1ed8bf7d1ae32b2c9ee51a596d0cd9182ded10cb3a3908a509c796aa4d498e11731906d71c78d0f2bea0a6b2bab08ef11306673c0ae736cc492c714786cfcd4b30d84
          else
            0x1492207f20de7131d2b8ab024c360fe680068603303f306f1dbce0809d2207eac837b07f280002443303f306f519c101294db131d2be2ac0a49103f906f3898e95c55812c6c1fcc0fcc1bd9519c1033a2207f20dec1fcc0fcc1bd45b2c1032b07f60fd8b07ea745b2d70a79d081f883f106e105f60de607ec2f07c51a440fe41bac1fc9000db81981f98378d4a7cd3752207f20dd60fe48006d40cc0fcc1bdd657c095112101fec40df607eb03792eb2be0ceec1fd83f160fc8aab2b08c19023a6483f060fdf253e57c196c907e0c1fd24a7caf833a02ba8d250366f57d3400004f10d898e95a2ac09e24cef0b896c4c74ad15604d16c00020c2903f6ac0fe225cef0b99db881f8b03f7b9737c3cba9d1b6903f2c0fca0dbc2e24d1b6080fcc301f86cdbc2e65b01cad9b785d4eb583fb06f60de57f3a0d36081f840fc1e1f35dc990d36583fb07e6744f1f35dcb91a583f081f8837107e20bec1bd2cc0fd85e4345e79ae64089ac881fa41beab03f7303f306f1988d179e6b99062f4881fa41b80000511581fb981f98379ea2345e79ae6428ed6d7c4aa0029360fc207e20dc41f882fb06f303f306ec2f5925388d179e6787c891d6ec1f840fc41f882fb06f303f306ec2f23c468bcf35cc8516c4837581fb981f9837708f11a2f3cd7321c74db1b571a2f3cd702b8626b366db7083868bcf35c0ae28b66107f60ff4607e60dc8e3868bcf35c0ae38ec081fc8370c07e0e3864a94d4721553f822380e1d217d837181fb0bce01a42fb06e60dd85e701a43721b8837106e20fc88154f03487e43f107e107e0f60d2c1fd83f2417607e448a1a11486e437906e000088e0320de41f800078b00a1228d490000970883f107e103f040fc1f8224d36480004a8443f21fa40fc903f154bc11204a48000498441f883f881fa207e41f396c0005259fbc1120cea48000488441f883f881fa207e6bc15ec865b21f9b83f46e60fc85fb60fd86f8bdc92de0af6cf79d840fcd81fe8837b81f882fb06fc2f429e08f3cb1d08ec87e6e0fd1b983f217d83f61be2f429e08f1ce58e8c7420fc87e437b07f228c0fcc1bb963420fc87eca437b07e000049c1181f9837534535b10fc87e903f240fc55a39a6b6107e20fe207e881f8f80c000525d319a0275b083f107f103f881f9c799904b6606eae3ccc8674dc83f0307eedee8b4d0040ff516f64412d887e43f481f9207e6a2edec88676107e20fe207f103f22edcc3a229d041f90fc86ed718e958d581246c1f8c0fcc1b8b7b2ee4cb10fc4370c3fc6ef8eb432eb9b7423a881fa40ff94206e580fd606e94946b10fd207e903f240fcd5a32969ac20fe207f103f440fc7c0c0004d173c65212d9b881fa519f000053d01581fba4f3c65233ac20fe207f103f881f9e6be909358881fa519be1f00014e407607ee94e6be919400cbf49f7839f800000070d07bbeb241cbcfbe372b290c9741d7c5c2c17c6c4f2e18d80a55ec3d8a912b99527200051a5a435a72bd8c5485fc956d8d8ba4c40000d120d8709480dce57ceaecd52b1ed72f0e92
        else
          if i < 3 then
            0x34000025208101f994301f98d50b89342a000013210fc6a85ccb600008e8200004941907e00000a48c1f855f8d50ba9d001cfc67851752af7e33c28bb9d6c907e183f23143cb9935b6d5083f107ec258a8e3149c65b6e1130000a48207e103f6422600014c60e78e3149ca75b241fc837906e480fca38e385394b6d9207e903f0653c71c70a739d6cd983f306e60dc301fa8e3d4f4e52d9b0207e103f0ca78e3d4f4e73a07ea8b891a6d20fc307e1ffaa2e64d36077b9ffaa2ea5b6076ee7fea8bb9d0c607e303f1bca1a6e41f883f107e183f6af7b468080fde46aa430762db0c07eb5aef049acdb081f840fc0d3fad7786580d91d6feb5de29d107e20dc417882f081fe3cb342406883f106e20dc207e6f3cb34240dec1441f8837106f103f38bf9e59a520d810004390183e80021c80883f106f60fc000d26012414607e60dd45fcf2cd290d6c6200093c08f0a903f000044701981fcc0fc3717f3cb34e46b628800263020c2d83fb06f60dceb717e7ada0226d83f6c488002842103f107e20dc94417d837316607ec2f16ab717e7ada062b07fad8888002a8840fc41f883754417d837981f98376178fdaadc5f9eb6828d0c74c855811f81998e990ab023f032400344806263a642ac08fc0c0c74c8ab021780c1e63a6555810bc04101f98e9902b023f02b31d32156047e05301f81da16a4bd6d031ba348a00292b9b514004ec13620fc41bd83f6a001a1c02000048a06607e60dcfdaadc5c8af5b41c76c1faba840fc41f8837105f60de607e60dd85e5aadc5e82f5b4145b881fc837a10000511581fd1000d06019530000293303f306f3f1da8958cd0c74c855811b81998e990ab0237032400340806263a642ac08dc0b6080fd6669d328ab025e0a603f01d5ed58cb5738a280099826e207f20dec1fc5000dfc05b1880025a0cc0fcc1bcb59dd58cb36e41fae91450013104307e6d9daceeaca7553600010840441f89400009482307f136ca1712d891000524dc480020f80c83f362440014c5b1880024e08c1fb6576ca1733a6d20fc0c1fb60b6ca1732db083f00000524000091826d16d942ea746d20fcd8c4001210460fdaed4c44b996db20fcd8c40012e1183f79da98897539b087e31fbb4cd4421133d08e8207e20fc41bd83f105f60dd303f61791662d34a840fc41f8837b07e20be607e60dd85e672cc4250a140040f0183e9500103c06207f20de84000149581f9303f306f3f4ce5988ceb6e207e906e581fb981f98378e9d9c588cb66c325f676716253a081f883f106eb68a002320882fb06eca60dd85e93946c24500101c060f9540040701881fc837583f92001b080cc0fcc1b979d2769b0914004050183e5500101406207f20dd60fe48006be03390a0022a0cc0fcc1bbeae9384b4207e20fc41b882fb06f303f6178cbaba4e33bb07f60fcb07f60fca5d65ddea9e74583f33ebe8d37120008740a41f860fcd1f0f2e24d371200086c0a41fb5183f98be1e5ccb61a349717c3cba9d8396b15f0f2ee74d831a751e5d4b60b07f60fd18ee34ea9ca76063a565581088183cc74aeab021102080fc000d2c05301f8f2a1a22840fc41f883769d2b56034901105f60dfc5981fb0bc1319c891b140034701081f883f106ed898e95c55812e1105f60de607ec2f0c9319c993552207f20de474ad580d1406c1fca0000950cc0fcc1bb6cec9319ca94c37006a8944c300000000000f0a95c7860a4db66f0ccf8ce50a27e7b1f8c4410c01e8ea3590082192521ee7ec4e9f1b34000f2b4c0118a27996504833f18932a57f234832000b27b48d2a73171e0fc3e1d0e0b0d56c3ddc72ea0
          else
            if i < 4 then
              0x1bb03f106fa90de9485ee28c0fd85e3c8a93e65a122af421854866fa620002a43b03f106fa4376a001a820090bec1b8c0fcc1bb0bc11f26c1f90fe41bd02000292b03f0c0fcc1bbf229928274107e43f106f60fc607e60dd97616a532922a702185677607e20dc86ed40034ec01217d837181f9837617ac42b8f8119a16448a958611081996448a958611081081fa41fc40dd659122a561844206480069c802980fddb0f6e2094e8720fc87e21bc83f15819a56d6103f107e106e103f1d014000a4b9be68ac2743081f883f0837081f8e7d88d612d3603f307e60dc301f98fb11ac67040fc3f8db1ef2270604742a4a20fc183f724257d525d014000a480000531107e0c1fd1212bee8620fc183f54b71712c3107e106f103f121a47813a3643f10dcc3fc6ecb1519f596c43f18fd9a12c5467da7599203fd81fec0fea728d1b083f060fced7549c24d330657d7549c659b0b5bebaa4e53a20dc437d81f90bc303f61796250d106fca437d81f90bc607e60dd85e4506b62323441f90fe41bc88000950ac0fc181f98378d1d7141ad89c9ba883f21fc837910001261581f8303f306f6a3dca1588804544441f90fe41b9607fa303f306ef85547b942b11018d24207e907f1037581bc2aa3dcad11008e80207e0a79ee50ac44062cd20fc183f34594f3dca15888147441f90fe41b9607e181f98377c141df3c4a468040fc5ee50dd34402268a883f21f88370c0fcc1b95dee50dd34406283f00000a490fe41b9607e181f9837592ce6c4634d7c838e9920fc183f74b282d88c69af907166907e0c1fd12ca0b6231a6be41c7420fc20dc41b840fcf9835905083f0837106f103f4c34207e20fc61441bb5000df201217d837a85181f9837617ac6840fc41f88a20de45217d837181fb0bcc514d350203f791aa90c1ce80b28603f27e29ad80002288080000511907ed183f99c5f1404ee207f20dcb03f92001bc402303f306e578bf39d0ce9b881fc8372c0fe48006ef008c0fcc1b963ebad04b7103f906f3100013c5607e181f98377dedf5d68674dc40fe41b9607f2400375804607e60dcadf749c25b881fc8379880009cac0fc303f306efbdbed814e53ad883f906eb03f181f983758f0b4d37103f906f2200025c2b03f0c0fcc1b965f1a104a03f68603f35df1a10cee207f20dcb03f0607e60de8af8dcce33adc40fe41bc88000910ac0fe48006df008c0fcc1b96192b69a6dc83f060fda7564ac25a01fd592b19d369d322ab0253103f298874ca6abbc1c080ac0fcadfd4744aca74207e20fc41bb290bec1b8c0fd85e7294680407ef23552183ba04180fcdbcad34d8664b7b69412dc40fe41beac0fc303f306ef98deda50cee207f20dd607e303f306f319c76d28a74072ada34d883f906eb03f0c0fcc1b8bb9ac24d3720fc0c1fbbdd77358cb6e41f8183fa3dd77358ceb6000088c0d8b20fc307e555d44144baa1fe236980010b35509e2155934244e46e2a14d184b2d99a400028a92a1d9c38cd5ee257422bb749a849c0000bd7471545cc3938891a8a9a4a9a871a680000970588a85ba50ef2750b0240f4aca6d90e93
            else
              0x1a093cc74acaac09082ac8800090824b391dedde04bb94de63a5655604b8653c0000a4cc8000970ca7800014c654e19edbc04b823a020cd0b6f012e08a53c0000a4b21c3342dbc04b863a36103f2ab03f781af7dbc04b822da40fcd798e9585560525607ed5d1af7dbc04b863a1101f81af7d843425c316903f1607ee3d1af7d843425c51d0298874ae2a5de0fe81b07e5245490c1fd03896ef323234005d292dde64a4d041b886ed3a56ac06d780242fb06fa8c0fd85e259496ef3272b07e20dc437d217d837181fb0bc3ca293b78c808d0e958ac07d408107e21f90dec1f98370f28a4ef2572063a19840fcb03f2828a4ede025c114e04293b780970474081f841b8837081f88f069103f0837106f103f31a286840fc41fd2883769d2b560368401217d837514607ec2f07c69a34207e20fde8006cf80220ddaf31d2b2ab024c242fb06e303f61784df340936474ac5603ce04240fca621d2b6a97783ce055581fbc4e9be6832f9a80079408881f948f524307940ca6d798e95e5560525607ed36ce9be6853af9a80078c08881f948f5243078c0ac0fca674df95394a474ac5603c2043203f18ce9bf2a739d081f883f106e217d837181fb0bc3f5c2091af928007e820203f79d2b1580fd06206ed80fd606e577eb84326879d2b1580fb04903f298874adaa5de0fb05607e517aefd708a5e74ac5603e41240fca621d2b6a97783e412c0fe82f5dfae114e8481fa95607ef1fd45c48d0881f9af31d2b2ab024c2b03f697dfd45cc9a150203f000012210c07e277dfd45d4a1130000a49203f35e63a5655604b10c07e219df7f51773ac120fc707f0b3bffaa33ef2c241f8707f0d679fcf6b1ca8ff092d010e8881f9607e54f71fd3505bf0ae488d06407e0cc771fa540ef8470689a0480fc0c07e2c663b8fd2a077c2383c5a37258cc771fa540ef84700439607f6455198ee3f4a81df480087487e437b07e0006bb802303f306f303441fa40fc86fc8290bc85f20de41f8000eba019834360a00010dc06c1fd837b06ef0d0583fb07eb0adf8d0e2960fec1f8000124817cd0a9290fc43721bc83f195e9e45525d014000a6220fc20dc41b840fc74050002842f63fe4dd0d90fc43721ba40fcd5358d35b107e106e20de207e3a0280014455fac6813a8620fc20dc41b840fc3ea7516b46a107e106e20dc207e3d9d9eb5445a60fcc1b98370c07e91f67a13b3040fc607e303f08e71104e86107e20dc41bc40fd6b1ef425b040fc207e1be3ac7bd19d6d887ec86e437907e12c1ab14d6d841fb106e20dc207e3a05000278bac7566b7ac43f643721ba40fc00001344e91d5813b6da41fc83f616d239d3419d6d841fb106e20dc207e3aed7ad34a860fcc1b98370c07ecb5af425b60000149083f620dc41bc40fc9096b5e8ceb6d8103f081f85a59d3de8cb6d8103f081f9a94b3a7bd19d070a103f181f8c0fc1d14682922a810c24502480ff607fb03fcbbee8124284c801cca379800165dc86d2e346acd7747d994374dc7aaf0b9a3e9adef6ef51f9da594af26ff72c310aeed708c8def948dc80b8db76cf20d70dae0bcd4aad12d12badcdb1cc2bcb3290e84
      else
        if i < 8 then
          if i < 6 then
            0x332c1fac1fd83721912e7afae5c31d841f883f0837081f8ea10312a41b72e18e81901f98b4ad5cba934cc41feb04000f8e010c1f9dce2d2b572ee59c83f8496d52800a23b26a8007c500860fe94e38a90d5cb82307e43f906f60fe4d5000f8601181f9837638e2962172e08ec8874ae0a1de0f8201106f60fc86e42fb06ec2f071421cd5cb822903f2920a8430846026a71421cd5cb863a142800008f40d83f38d52c8a24400048605bb34000026c2000026e09b024001361244000482077b153505d112000551d55207ef4000f6e01000025e0eab03f6b4becd9982d8203f7a0007b500800012d04180fdcb58f0276080fde8001ecc020603f72965e099f083203f7a0007b100a95d1d04e824400049c1d4c53466903f35581fb5a7a66b400002888103f000081e021f9d3013990fc183f787e75dd867406407e53ea7412cc5200004e475f9f53a19d024400049875114d002e5344d6e9e94404ec0240015968203f000012454ec9e8819c20fc0c1fb94ec9f1ad14e9b048002420845081f86728d34b023d4d2184b84523d442184b84101f912aa7049a2a4a523d442184a8487e0000f2a0100002542307ee1692aa70cb602400149696047a9a430930b9b181b0005240000298883f410003c9805b0480024c260fc8a1b495538a74696047a9a430910b107e8200079100b609000488460fdcad2510d38a5887e0000f1e010c1f89ed2510d38e746643f000078d00860fc5d3e8cd025c116620fd04000f16010c1f90ae9f466812e18e8081f800078900802fcd04ba91a66080fc6305f9a097726980e670c13e684b822cc14670c13e684b823b62841f841b8837081f9b30d0000464136120008c8220fc20dc41bc40fd168a359b2c60001170441f883f022cb215a69ace32c00013219400022a0840fc207e232c00013e18bd30da04b59800009e31800044c1107e20fc000009d0b4f4c36833b67a0fd3c62c368539c40fd9ac0fca73a6ac36853ace41fc837906e480fda10e9024d66903f481f837530874832cdc40fe207e147a610e90674ccc1f9837306e180ff42aae049a63081f840fc37530aab832ccc207e103f146a615570674c0c0fc607e068a1a083f0837881f98d1a68d1103f7a0007c60247a8430720802f4003764016d607ed799a6812698e41f883f107e0c1fc97334d0659b081f840fc39d3599a6833a103f907f20dde1485e42f906f20fc00071d802cff9d068a47a92183db0114c43a56d52ef07b60200010681b06f60dd0369fe4c86b450a621d2b8a97783d901b07f60fca48a92183d9016e6c1b4ff2a468000095826bcc74acaac09582298874ae2a5de0f5c06c1fd83f2922a4860f5c075ed8369fe5c9a583f106ea90dda74ad580dcb00485f60dc94607ec2f033db0b47f204560fc41bbd000dc900486ed798e958556052485f60dc607ec2f1119ed85a3f9063a0207f20fde74ac5603d101481b9603f581bb19ed84a39fc8317d14003cf012c1f883721b885f60dc607ec2f010cf6c251cfe428c416cb9a39e55180000003944a4c8e45f6bc1a6a756e8d33b36a0c543c93c7c54200a448832a97d56d3aa3a4ef200043c6352925a3aed140e7daa23036ae2d46d2e96882516c9c8b8b6763826ce882339a92e92
          else
            if i < 7 then
              0xd36c63569b1831c52db0cb5b4d8c18e39d6c13a14a246b6c0baf3a14a64d6d83cd79d0a552db0f5ba39735e74295ced84b5435ce3628a0474000044c10207e303f10daf46820fd94101f8837081f8343158934a8984000990883f081fcc4a42863070184b4d0c566549844c000292261000278883f081fcc4a428630501a4b4d0c566741c40fd0db4d0c56a5b6d9994526da6862b73a6c106e20dd1b19f26ba935b60207e103f1f753633e4d772db60207e103f29753633e4d773a021ba50d0e520a3dd68d6c41f8837000025421037217ea20bc41b8a473a0935820fd840fe62000498486ec41b883f255e91ce865920fde40fe62000488486ee41bc83fa4d02004e6f6bd239d14eb0107e103f70a91d8ab326b6020fe207ed5348ec55a966c909530ec55a9d0207e080fdc83f472a38246b6620fc103f13a472a3864d6cc41fa207e6eba472a38a5b0c1f983f68a96bc4ade5dce886e9b4a0d10fc3a6d286818a20dc607e21ed68d032800012104001960b8961ad049ac41f887e43755206e42f00001321105e20dc696208662cd324b82c5887ed207f404000a490dc41b883fa004009e2ac2696208662cd324b8347464407ee41f9d2c410c4159a6497068b6d9883f040fc4ba696208620acd324b83c74107ed101f8837105e20bc207e96104399734fd211226b6020fc41b8837081fb66d2c410cc59a7d22058b60c41f8837106e103f74da5882198b34fa440b1d643f21bb481b90bc207e20bc41b80821ccb9a4a1a6e488d6c87ed207ec86e106e20fc904208662cd2a1cb82c4d6c87ec901fb21ba41bc83f71c08410cc59a54397068b1a0a381082198b34a872e0f1a3810821e9566950e5c010e90bc84e427105e20dde00d21bd83f34805181f98372dc03487e43721790bc41b883fcf0155b01a20ff781641b8001a65002180fc7035e8001fb40243f21bd83f00034c60048814607e60dd2f941a20fc207e43f21bd60a42f217c837907e0003b240144f7da1a20ddb048002420bd000d2f80121b88a42fb06ed0a303f306ec2f28677c123441fbe4a001f9c0243f906ed9240012e1b07f240034ba004607e60dcb0dc33be193441fbe4a001f940243f906ed9240012a1b07f240034b6006722800809008c0fcc1bc6adc33be2941ab9d25d2800aa306ae93974a002a888376c024001547486ea90bec1b8c0fd85e32eadc33be39b3798874ca8a6bbc24425a3cc43a653535de1221b07e2b5e621d2b829aef0910ec0fc583cc43a56d535de1221000046101b07e2555b08a0fc0119c8a00200c02d54103f00008030081556c23a65804640fe08001f74028555b097b996031c80fde8001f6c02caab611c1896031d107ef6a8007d90090fc86f60fc0003ec8056d280087a02303f306ee19efbc6468e52da50010ec04207e00010ec04607e23867bef293404c40004e849d38e19efbce5310001361d709318239e78047d643f21f886f20fcd5e8206230473cf018ef487e43f10dd207e2a82063f18473cf028c3e2e0f2c74677800000011100b4ecf135258dc6c74d25315da99e000010985554e52c2e1daeadafaf1396a5b9c0000e0eb808cb3a19ebcacb26259576679778c1623de193b9bf4154763c4055a6531a2d192e93
            else
              0x345148e6b0743091822a2500065900b8b3426a4208a291cd603a185315148e6b00e8615a15148e6b01d0c292e6b10c195c02b3ef38409d000009708a291cd603a1851139ac4306550095677b10943677b119d02a19f64a25221000000a48a7bcfb2533a00e6aa54a65b24200049121fa41fa45239ac1d0c248ece86cd51619d8107e081f92c19b5d51629d107e20fd45245ac3a18478486e906f20fe204008f0e1684d1a043f1cd6218322805ce5c2049a1b6a00064300948aece5c214b600000a22d0006410095c57672e10e701f6e5e9cbb8605063a040fdb0607e057672ef6272c107e081f87c697a72eeba2031d107e20fe45881f8837081f9d6a1a000008b827358860c6e016a72d7a344a448001150441f840fe225214318d402fb4f25624d000009e2f8180009e2448001130441fc40fe225214318cc0369e4ac4b4000088827358860c620147a9e4accec159ea534aad4e8083f881faba5f25664d6cd400008b09cd62183158053a5f25665a00001444080fc180fc9274be4ad4e610fc86e637549d5dc10692998e9b0c1c74b4d2ab52ccca291cd674307d0a40fc607e133a5a6955b9d020fd5fd7a1ad80003c84180fcc27d5891a6ca291cd674307e2903f181f87e13eacc9a00b6ba6fc27d5b9628e69987a7dae7161c7587e2178c0fde06b50510dc60fcb306800021980886ed828c1fcc3487e43f21bbc2840dc85e382882f106e71a20fc00004570152f8a303f19ba8000004f4100060d00b8611544468000027608003058042fc26e643f040fc4370837107e83bd50b04e86107e000607008331cd6db1ccc98e6ed2818a000c0601704e53400004d846a000013104001804022193b5088c0002b3a43f881f886e0000264220dc41f9ce50c4e13b10fd20fc1957ac9c675b21fa207e21b841b883f41be47384b6c87e881f886e106e20fd46f91ce13a083f4203f0837906e87c9da683907e00066a02337c9c25915cdf2719d2521fb081fc8400097090dc20dc41fc8040091c0c26553400004f184580004f121fbc81fc8400095090dd20de41fc804009140c2a65d684aa84a265bc95299d21fbc81fc84000962906f20fd37b2e9adb10fc903f0e5bc4a25b6620fc20dc41b840fc23c72d60635773ad800022b0320fdca303f11ca35b000004a840019080b80ba87049adb50000093080031f01138ba870cb6db36402004884ce59c5d438a692c0004460672c00044604103f4145d4386778144a6989bd0001291e5c88c5e58182c4b8c73419cf849309a2400037bbd7733d9c27c3bb3621cc17ae4621400004d3b405d8964686e78542c5189bc4b7c80000f2c4b45375f64a44fea108cee2eed1210d93
        else
          if i < 9 then
            0x694ac41bb0fe41f8c0fd86e52e83055991acdc83f66307e6a4f2e83055b934d5000009108180fd9c9cba0c22c08a840001490c36f9c9cba0c22c18e8333939ff41845831600b463939ff41845851d041bb0fc607ec3765dc3055a91ac0607e2722ae184581134db907e0c1f966a722ae18458316dc83f18c1fd135391570c22c18e840fdae6000812024828837081f9c1a360c00101c0441f840fe0252143188600bee1b17c062523a863df011b0600080a0220fe207f01290a18c41006e34914885481f8c0fc66aa4a228000013481946031291d431ed80a5180c4a43a86401015cc22a3260000a708000053862f80c4a4750c7b202d7325180c4a43ba865385cd64a30189487750ca70b5f8001ec80a40fc00004d41581fadbdc26ec64c00014a1a58be031291d431eb80b5cc946031290eea194a1735928c062521dd432942d7e0007ae02903f000013305607eb65f09aa4c64c00014611196000098c0c65018948ea18f5405194062521d4321b02bb0af0809d22f80c4a4750c7a602d7325180c4a43ba865085cd64a30189487750ca10b5f8001e980a40fc00004f85607eb62ea9a8be031291d431e880b5cc946031290eea194c5cd64a30189487750ca62d7e0007a203a080fc00004e84301fbe4b5404e825180c4a4750c79e023e4bad48663280c4a4750c79a0270ae5d6a453a0465018948ea18f2c049d62bcd45f018948ea18f24046800009a2180fdff8de04cd41946031291d431e380ca3018948750c8340bff115486775a5062ca3018948ea18f140528c062521d4320b02b974a6800009a319600009b088cb00004c418ca031291d431e180a3280c4a43a864120574daeb5cd64a3018948eea19321735928c062523ba864e4000207020001e0809cd64a3018948eea193e1599db1d04e8313bdd69a0c48f73a0960b278f73a19d023280c4a4750c7e408b28dd69a01cf1d33ba29465018948ea18fa811c73c74cee8e760f88c4a4750c7cc08907e480fedaf8a049a0689c495ca0a47fe304c018ca031291d431f1022d96d7c5065a07125738a91ff8c110061388c4a4750c7bc094d2daf8a0cec65030ce24ad48ff98f6819460619c495a91ff31ed02080fdae31d2bd580f68131d2b1580f681d81fa603f068b39126aa4a251818671256a47fcc7ac0d2ca3018948ea18f5814a3018948750c8082f6c9a2ce4ca3260000a4800005317c65331d2be8ac0a488ca0619c495a91ff31e903193000051863280c4a4750c7a40c65018948750c8709662c9a2ce54e8232818671256a47fcc79c082c2d93459ca94a3030ce24ad48ff98f28100000a6328c062523a863ca06708b8004185ce5b268b3973a09460619c495a91ff31e30328c062523a863c6046b8268b39528ca0619c495a91ff31e103194062523a863c20478ae09a2ce5cec27130ce24ad48ff98ff060f88c4a4750c7f820901f9203f6cdaf9672a51940c33892b523fe63f418ca031291d431fa08af166d7cb3973ac7b462523a863ec1083f881fa625068641a31291d431f20972cb168686bb0003dc116acb168d063da31291d431ea0b5f8001ea0c40fe95607eb619962126831ed18948ea18f305afc000f30752407e000026c2180fdca1996232d320d18948ea18f104e594332c4a71990698671256a47fcc7f0a40fc607e2594306ab139d18641a31291d431f427286877c4a5835d8001ec2494f4a1df129d0c30d6d788c9a0c19c35b5e252d30ce1adaf139db6d90ff1f90dc85f8df17a08e1812d698e8c74682b0fc42f181fb0dcadeebd0340001e580b0fc42f5148e6b3a183cb01181fb0dd93afb5990690dc86ea291cd61d0c2270320dc85e70a20bc41b9749d7dad48690fc87ee2c83f514916b0e861128121b8837107f1020044a0559f9ea6ae96044690fc87e00004941481fa8a48b58743088c090dd45239ac1d0c24a0c837907f10200446070cfcf53574b06258011902d1c4c0000086359f0d648279aca66f361e930d723b97873af8a5f2fa75389b938bd5fc8ab426170bcd72363aa3598c2be49786948b3459aee661e8d124f60b8ce4ae3b97466391a258d8c768412b92e94
          else
            if i < 10 then
              0x1ae41fb6d860fcb03508414fc77d9a091720fdb6cc60fe903508414fc77d9a091d106e107ec3f907e181fb0ddc43679b4643441b9883f61fc83f0c0fd86e49843679b4e46b6107e881f85374843ce4d0189ad80ba5ba6e90879c9a0716c314a5ba6e90879c9a071d081fb4290dc905906f20fde0d4100020b0220fc103f80200407012dc35040008240883f440fd0040080a0371a0000100c052280033140179cd1ca000080202000013704001986009da081fb2800009a82303f0442c6460000ace883f5486ec3f128c0fd86ee0cd75b07fb15148669d2b733fbc21c80b0fc181fb0dc5224e8263230000567441f886ec3f30dc4e16e8268a419a47125718351cbff27421a47125718351ff8cb900409297a482e8a603f2ca3030ce24adcc6a3fff21980840df607e980fc173cee8040fc303f19cad0a8203f11f676ec87e68df1f9178c1fe37c5f4334a4f49db620fc43761fb0c0fd86ee0b83ce09d006553412875caaa63a2bd32ed148d731d0c21180e9bcd0944d4bf5174a674d883f10dd87e0c0fd86ee03ccbad883f321bb0fc181fb0dc3a784a27420fd103f3a25068cc3892b839a8ffc64e8020901e5104868cc3892b839a8ffc64d802101e51048d6ccc3892b839a8ffc64c80220fc86ec3f728c0fd86ef43e6fe2326b6661c495c1cd47fe325c01d441f90dd87e000013a1181fb0dd0f9bf88ca060b400192a00bc8a0f9bf894d07cdf2d2b9d0000021c2000648802523b6bbf894a142d00064780243076d77f139b8303eeff585023a0101f840df607e980fc8f9bfbf2a4d00000218800322401281f37f7e54a08e800321c010183e6fefcb9d06079bf74ca047520fc70681f30d38504c6822ac50c0fc66c64c000146165000024302881f960450c4f6351ea790b81000009f0ac0fd685e1351930000508400002842000048204480fcb0228627b1a8f53c8540e800004e84301fab4b8404eaa020dd87f20fc607ec371697ba90cece41f8307f0794bdd48a763881fa62000278af3b897c33a00004a411203f2c08a189ec6a3d4f20d02c00004d10c07e8bc6f025b1b106ec3f907ec607ec3788b4bc6f0675b3106ec3f907eca303f61bbc5d29adb3907ec183f35ba56d9c83f6d0c1fd2dd2eb6083761fc83f181fb0dc055d6ed9c83f0307f3b78a3a09d918e9591581261944c74ae8ac09308b0228c33892b731a8fffc87829037d81fa603f1e54d6c0000910a207e58114313d8d47a9e43412ab03f99f2adccc74ac8ac0962881f960451867125736351fff90b04f998e95c4560525607ef884f3bada207ec581fc663f3adb440fd8b03fa4c7e77b575f07d9246c000000104ff1526d4b4aec904facafec53d6f0900001e186767306f8344c52c852e4e47708ff0d97899c567a330ecf276310e83e170e8d21d32e3e154cae0419d494483614e48b88d934952d94
            else
              0x618a230fcbbb63e1d140ce0f1d630b632b6b0fc2d149dc91358d87a352d63e1d140ce0b16db620fd87e20dd8c0fd86e54a68d4b58f8745033834758c3529c1fbc52770c4698c3229c1fbc52770c4d31955085383f78a4ee28b1ca6e8b1a31291cea194912c10a707ef149dc71d013a10adc87ef149dc71680ad042b721fbc52772473481f8c0fc28e20bb21f78a067058eb5d8001ec200b080bb03f105e180fce0688376b980021b80ee0a42ffa05105e20dce0d107ed718002270270ad830004350121b8837107f0040087b00ab61b20fdae300044a04000112816c18002198090dc45906f20fe008010f201d8d251441964e6b04f8c11fd4f27e090fd20fd28c08012e1000024102fc0699a6800009e228832c5cd609f2823fa9e4f41107e081fa402004a86500004bc17bc60a6025347451065939ac13e3047f53c9d8243f240fd28c0801261000025a0b4f18298199c936a8926474109c8220fd103f4804009109a78c18ef0a76427c60853c60cc00821f9207e28832c44f9411e14f26e0ea629b113e50429e3062004083f440fc51065909f1823c29e4d41c9699ad23892b9c608ffc60bc00a429c60853c60bc0087e9e54c04e8d8980022a0883f040fc62bf05146f28d898002260883f440fc00004841c145344a483f0003052004f30a6a536000056741408000a627f5f30a04e81cf5f30a0cec41f88376db0fe41f8c0fd86e52292be61429d0101f84ccece09607e21ccece19cb322a427c608fa9e4510ca45484f8c11b53c8a232b48a909f1823ea79144656115213e3047d4f228c83fc81fc9f1209504751c79d802520d5213e3047a9e413013a75669b4ef24a11700082202583e308610ae016c4c00119307e180fe2800c0d801e5c51a103f6c18002078090dc61641bc83f8020042a80761a083f040fd1020044207c57e6228d114107e881fa204008f8200004b41cc4534ca21f9207e641ae00102405c7626a360e8a8003022005c5d1d881303f0303f0e8e25386740e8e2c4a66e8e952a553a0000113040523835a0944410284706b413a10fc903f1815e69a000011a10a8003006005c7f06f025213e30429e3002005ca20cb3636427c608ff53ca48032cd8d909f1823ea791619d7ff06f06741b5d8001e3a008a5f824894cb909f18214f19fa00e809c9ff04912a9db21fa376d1fe3f22f307f8df17959dff85201dd08ca11700083c0960f8c21841a804c1f8603f881002338c973468c2920fc000cf700485143422800088409f4f85346b944500011f054f8534d94f0000288aa4a107e881f9906b80040e05267c50252a600005245020002988bcea67c5067439ca40004c852b9df141960b67ae77c50a7400001344901f99a67d7b432db08376107ec3f907e303f61b94c299f5ed14e820dd95883f61fc83f181fb0dca497c5024d6907edb66307e6de92f8a0cb483f6db6b183fa6f497c50674106ec41fb0fe41f8c0fd86e49cc97c50a7483f6db3183f9e949cc97c50e7420dd883f61f8c0fd86e497dba4324450ce21c8c3940000000000018d797ec53d3d5a795555de124f6fd7e62348297c689b2608e8468b83d8604b87a19c727750000561c514783291c5829290e88078959a0fca990000000188b29e9f5ef6b66ac52b1ec4c118d0ef0ea3
    else
      if i < 17 then
        if i < 14 then
          if i < 12 then
            0x1a3240df607e480fc303724b77add7b72d80000525c837581fb907e303f306e53d4ede1aab60474da41bac0fe41f8c0fcc1ba6ffbedd7b72db720fc0c1fbec5bf9e6aad811d330e24c22e6a3ff18d1002c13e2e6a15f18d1002661c495c5cd47fe31a2004135128d330e24c22e6a3ff18cf002c13e2e6a15f18cf002661c495c5cd47fe319e0043035169a0d4ca000c668017a8c31104b40000144400001421000632c0092f186221981f800002988c0fc2f1da55114e8103f081f840fca30c7f1197ac6621c498514d46bff22c261904fa29a852be4584f80cc43892ba29a8d7fe4584641514d4094f22c24ebc618f8e53ce82a0c6195a532fcbc6195a553a0080fc206fb03f08ed2b5a55281fc837581f8c1fb78cd155839d11d581fac0fcc1f8603faf4a1a20dc41b90dd9641bc83f8f4a3420fc41f841f8207f2010024425e3cf5a6841f883f083f440fd20100258bda79e84b30e9845dde0c5980119874ae2eef062cc00b22e43062cc00ea9a5b4f3d19cc3a61177783162004661d2b8bbbc18b1002c8b90c18b100365b7175e94ea41fc83f907e42d8b4699825242f10934cc5c490bc46570084005674b03f12e2485e253a07c971242f7e5cc40fc8514b482eec811d106e20ddae30004420421441b840fd41d7a1a20fc41f9b1300047c1107e103f8894850c628400b78fb8156646883f107e36260008e8220fe207f11290a18c4f80179c7dc0ab526820fd51607e20de94607e60dd6b1ce3ee055b941f80000524581fae02100149106e00001461181f9837a2c738fb8156e74107e2c0fc41b928c0fcc1ba8c328b5e91008b455207e303f00861945af4880c60fdeb31d3018ac0a2230fc41b8c0fd86e6210c328b59a4881460fc581fbe063a563158149106e303f306f02186516bd2ec851d0101fae0210014c46c07faa40dd606f06194528d44022b8042002b26a40fc607e02186514a351018c1fae021001491607e106e303f306e6610c328a51abb21474107ea8c3f106e303f61b918651764b51018b66d43f21b8c3fc6ef8c8c328bb25a98e9c740903f181f8186517bd4b51028b643f6dc1f90dc85e307ec37c5f1a30ca2f7a96a63a91d081f840fc20fe207ef0d0428207eb03f906f10a303f306eb98d000012f04103f581fae084004bc1906e000049e04607e60de66ba2c68c4a413a8650857010800a082000049a0494101fec0fc450c07e7a8a94d8000159d543a2c68c4a413a865312e13ea6e8b8042002b27458d189482750ca2289bea809d8501000293103f6b03f5f4c36204e8a81718a1b54917010800a48a46286dd6db107ec3f106e0c0fd86ee21ad060961103f23a1ad0619d065bce98315812a112a40fc607e3cbdeb5b055068f23b13b01ae8f23b33b0144ba13b13a30000248840fd607ef818e95b1581250641b8c0fcc1bb8f201e44b0000252c207eb03f7c0c74ad8ac0918320dc607e60de87900f2274081fac0fe41b88a303f306f078a35928c351e29a6e8b1a312909d432788c33d23cd600002688da57e91e04c4c4c9b20f633c000102b2451a2291731a48d260c00dc5e693a16e400033c3c4f976a61a9ab41f25c9e96a4e74c0000986ccccab88dbd948c6cb2507ccdf799800012eea5ca3027f0c726061b7a8e85ae4990e93
          else
            if i < 13 then
              0xd1a07e7a67132b8af4d722d34b41c2359e0ffc1fbe1bf0df87ed48cd338995c57a6b9169a5a12134d840fc207ec41bb106e20fc6746699c4cae2bd35c8b4d2d0b0b6006ccd19a67132b8af4d722d34b4343ac37a8805617b0bec1f8c01ac3f61bb0dec1fb100194f0025f806b0fd86ec37581fb100194d002f80db07ec3f61b983f0901484e303f6179606d83f61fb0dcc1f909c607e60dd85e783485e42f6b8c0011481485217a502882f106e58690dc86ed70c0012104456c4c001138121b8837107f10200451805518d21b90ddae180025c200004b85b1300044a0486e4b20de41fc40801142018aa29a43f21f8d90c0012a121fa41fa72808013c559c23aa6a0fc41f8d98c001261107e081fa60100268ca7800014994cf1aa0269191c0023e0ce32380047c1307e60fdb21800244260fc301fce5010027311b7c812d107e20fc6c8600096220fc103f0e17a534d107e20fc6c8600092220fd103f4e32380046c1896f9409483f907e483f000326e004a596f9419d107e20fc43f483f322d380045c145628d0837106ed8980022a090df5906f20fe2040089100ba15669a20fc41f820fc103f4c02004d11c570d604a0fc41f820fd103f4c02004e69199c002220c535c35833b20fe41f920fc000c96801508b28126950252dbb08b2832a48b80840052400000a62a1bb08b2833a2a0607e1d8455cd0a549581fa6dd8455cd0e74630d5d8458c08a58e41f8f7aba11467c2008ebd6a290cd3a60e67fbc23e809f05148669d2b733fde11f404a291ae61d0c23e80a5056d5a50d7ad45219a74c1ccff7847b011a0af828a4334e95b99fef08f6025148d730e8611ec0400008c602a5e6b42468837106e000048b0121beb20de41fa425e6b464d041f883f107e081fa60100268b205e4c42507e20fe93900024380883f440fd300801398c45e4c4674907f20fe41f96685c04200287034aa291ae61d0c23880840df607e70a180fced440fd452368c3a1846f015c021001596ab03f9f121741203f5148da30e8611b404a8603fe4c48daf80cc43892b9a9a84d7fe5516db106ec3f907e0000140810c0fd86ef22a64804dc021001594203f6e021c6ecf5a8a4334e98399fef08ce0320dd607e907eb8084005341181f98372b161c6eb28b80840050c1440ddb01f98a480fd606eaf95aab6000014105883761fc83f00000a483a8c0fd86f02ed7dbb5c0420029c2e41bac0fd20fd7010800a382181f98378a1f31f04edae0210014a14837581fc83f2e010800ac8c0fcc1bad5a68f8276b808400518520dd607e907eb80840050c1181f983799ec95c89d2986413e6a6a2295f288b64ac41bb0fe41f94c3209f3535114af942154607ec37812abed559870209f3535135af9496d7010800a62e41bac0fe41f95661c0827cd4d44d6be5315c04200292303f306eb4eaa3e09d0da40df607e4c07e15257225b241bac0fe41f95661c0827cd4d44d6be524607e60dd61d5495c99d36a841bb0fe41f8c0fd86e44df6b6dc83f0307efb484be09d6db906eb03f907e181f98372e92f825b6e41fb060fd5151d25f0ceeada41bac0fe41ff28c0fcc1bc17b55116f520dd607f20fc00002942303f306e8f9ef76dc83f2900001490c1fc3162676275b54b03f907e4a60dd797bd66c0000292e41bac0fdc83f181f98372a9791d89d0c9037d81f9203f6303732933b12da41bac0fd8607e60dcbb2933b33ba8ca881bb603f2407eb03758fdeb6d103f520000288eac0fe1bb2376276720dd607f20fc303f306eb4aca46ecccfcaeb4a8223da8000f4c068204b87639a15029b71c0d66d8872326f4f68461a3d6a7a219fc984b2095a5f5d4fcc7acc76c75723a0a588027988d668b4a4b7f90000c7b2e4a4feb4f93ae8bf3ee8dee6f1070e93
            else
              0xd663f381fe377c37e1fb61c6f2409663f381fbc6ef86fc3f7438de4813a50fd437d07f2284651ad90fd207e4370837107e00004a85a1191b4d6c87e480ff521ba41bc83f000024c2278c8c25adf0fcf01f80000511e1bf83712cf1918cf83f781fa9611632329d36083f106e20dc207e3fcfc9744b2ee5b6083f106e20dc207e51e7e4ba259773a50fd437d07e05946b620fd101f8837081b87616d34db041f8837106e103f0f4fd99ae65b6083f106e20de207edd9cfd99aea687f437a1be83f25cd157b335dceb643f481f90dc9441b883f6985469bc7e703fc6fc37e1fb1a312901a864b161d2c3a69b610fc41f8392d221129527c0000a90ca6c0000a90b6cc7fc3f156f3c2113ade3f381fe37e1bf0fcc5be1d1adb6c7fc3f1533378449adb6661b6dccde132d90fd207fa437106e20fd427b6b1099db6662567b571342a75c3f107fa0fec1f95b05a0d63f21fd0fcc3f8997682190d52832a65da0864680000930b1a312901a86498428a4cbb41149a55b04ec62932ed047294f0000292d8258e18a4d6d04011d361461849ada08022c0ca70c30935b4100c758fdb17e2f706ee0fd5b4cbb692ee46b087e103f6437642f2178837107e39b08c65c77302b8e26b50ffa07e7437a17d0bf41fb30b6118cb8ee6057245843f081fb21bb21790bc41b883f73319b08c65c77302b923bc3f107fa0fec1f96e06b42f0dc41bac0fd60d4200020b03c3f107fa0fec1f9761a8400041205c1fc83f681f88ab03f98d2100010381707f20fda07ef746063a57e5604b85607f678a68081f8207e20dd521790bc41b883f256a4fb85c4bc1fbc1ff0dd8d189480350ca638bf17f0df87ec68c4a401a865258aecfb85cce8f07ef07fc37634625200d43288e2fc5fc37e1f9893ea025ccb6cce1fe37c6fc3f152fcfa809753a0101f8101f840dc417882f081b9ce18cd732f07ef07fc3762fc5fc37e1f8cdd9c319aea74e0fe41fb40fcb03fb04a340ca384505a68000004c858d1894806a1932190a2020940fc903f106fa42f2178837107eab525851292ea76df83f1c0ff86ec68c4a400d432b38bf17f0df87e624b0a24e09773b6c101f9101f840dc417882f081b9cb0a26b9aee75b1d6941049a3c1f8e07fc3770df87fab1435a50432b81f8701feb8373837707e00001445430d694114ec65508258296b048475b6103f481f8837620dc41f9a21ad2bb194b1b1957e12c15dc848475c1fc83f681fac0fe692834e0fe41fb40fd607f0576904868250701845769148d0422e798e95f95812c61173d8d30ce24ad48fff325892c20c22bb48e4d000002488c68c4a406a192461410422f52004508b9e63a57e5604a508b9ec698671256a47ff99299c4810422f520047dbd7918c2a214000eae49923371497070084caf2eed6e1490a74ed0a08af88cb4c07b249ae09094f71795d809c8ee6fb8b4bff9ae32b1cb05f11143bb465b0342932098b0ce87d137c70d84
        else
          if i < 15 then
            0x6b670fde07e46ec331b6a410626b6d5e1fc83fd07f07e000426049460fdc866ec331b6a410a2db00000a4f0fe41fe83f8200042205f018000a62307ee610cdd86636d4821c75b6e1fc83fd07f07e00041e04307e866ec39c9b6a410e2db70fe41fe83f8200041a04307e8219bb0e726da90448e81c0fe207f07e00041604466ec2b0edb5208716c703f081f800041205a07e581fc10433761092392482247441f883f081f8837081bac3687f43fd07ea1be83f38d63fc7fc3fc6ee1bf0fcc591cda563fc7ee0ff1b9c1bb83f000013104f115a57c1fa40fc00021e0940fc95607ef29789baf8060002b3703f0407e00010d07a07e0c07e6584f013ab81f8203f00008583d03f0603f32c63409f07e0001eac02503f181f8961046833e03f6407e000107044b7808274670ff86fc37f07e3e638c88b996083f106e20dc207e3df18e3222ea74d841f840fc3a8ca6b5e1ff0ffc1ff0dfc1b9aa46d6b87f440000a23e0fcfeeaa2309c381fa40fc00020c2503f7b03f7915d544633a6c20fe207e4ae923096b83f481f8000431281faab03f7a96b3404f03f0407e0001047a07e0c07ea5aff3419f07ec80fc00021265dc0413bd82e3f21fd0fcc3f2e822da0d000087202e0fe41fb40ff615607f47e4116321ab1400011c81e1f883fd07f60fc86c8fc822ce46800021a80e3f21fd0fc0000948261fc4bc793e4116062682300010cc055e50eb4978f27c822c1451800086202000014900000a5098d189480350ca4d15a4bc793e41160a3a143f681fa6ebca04b5990fc207e4375441b883fd5a69dd79419cc87e21bc837907e24bfbaf2853b6cc97a4f163233b3107e080fc41b882f105e103754eebb266bb9d1c1fc83f681fac0feeefba04b1a312900350caa3aacbd3bbee8338d1894801a865677b27eefba14efc1fbc7fe0fde37e1bf0fda9366eefba14e845064ba51a000025c2c68c4a406a192e109d6eb4d0c68c4a406a192a1107e103f21baa20dc41f92b547a9d04a4c3c3ff07f8dd8d189480350ca63c37e1fb1a3129006a194963763d4e8675b60000488787fe0ff1bb1a3129006a1944786fc3f3147a833232db744000258b63fe1f8acfc7a833253adb63462520350c922103f0407e20dc206e63d488b196d8000129e1ff83fc6ee1bf0fc65d8f5222ca75b1f916dd68d3083f081f886fa8837107e343ad74126b63643f107e64cd8eb5d0cb6cdb6d9b3e6d8eb5d14e98207e080fc20de41b91d6866464d36e0fce07e78bf17b83726ce34f9825c116db87fc37e1bf83f15076ce34f9825c31d63f21fd0fcc3f904a1a30fcc508561bac2d83f00d6041234a1fb1a312901a864bc163462520350c9083437d07e000049204120d604326ab089800051859487e903f21bb1a312901a864b8441b883f000025a0b46248358114a53634625230d4329329c22c68c4a479a86508653634625230d4328438fce07f8dd8d189480d432560f0df87e00004a85869c4906b0239d378fce07f8dd8d189480d432520f0df87e0000498585f44906b02396c87e480ff486ec68c4a406a19221906f20fc0000938216fc5215808023b187eb03f25bf14856175018c750d33a4b451000000001a31feaead672f57149923e42d235ed8e000037baa1b435c9a74643adb2cdcf5c437440000478a6b3c9966716a8c2a7dc2f0d67bb289517204ba4f39a35064b39bde2bb670ba8c52e93
          else
            if i < 16 then
              0x34d8603f41f4754ace8c0626809008c3e8ea959d181c5db8461f4754ace8c123a20ff87f43f583f2ec34103ff07fa0fe63520fdc1fa83f1607f734783f63c24002842703f25e1bf0df87e22a9eb81fb1e120014c4701f80000531706fae0ddc1f800005384cb85d0634a37e44c3f15ee944307f82e29f3756353a3e07e780fdc1b9c1bb83f256d4ad0aa9a11df2261fb5853677c99af74a2183dc130feba0cef933a3e07ec7848005284f01fd2f837f06e9195ad57a0fca07e00001461a1ba86f43f7b0a003cc1d5e7991b76103f481fb1e1200142108370837107e63c12001546281c44613b6103f481fb1e120014c441b841b883f188b4e46139840fd207ec784800511d106e106e20fde1001f4345985cb09cc101fa203f906e906f20fcd60e5cb19d67d03f54d01fa8372837507e48a36b6db41fa86f437a1f8d87c225ada69d6d8203f4407f20dd20de41f8ea8c612db6103f0837106e20fc3bde6a896b69e771b90de86e2e02983f61bb98e36b12068302e3721bd0dc0003c5401307ec3762c238dad483487e43f107e437285106e20fdb056b1611c6d6a4358ff1ff0ff1bb1a31290350c8b203c37e1fb1a31290350c88c0b10ff14238d58111a21f90fe41fb290dc00011081906f20fc000115c04c3b3fc508e356144d31fe3f707e000026438dd8d189481a8645501706ee0fd8d189481a8647c133fc3b3fc508e356245be0fc207e00010e40741fab60fde7e7f0d9fc288e1b6058dc0ff207e00010dc05a07e581f9f9fc367b18a2386d81a3e03f4407e00010d4048e08209c1d9011d6561fb0fec1fb1a31290350c8b82c37116c1f8841ccdb2526c64c68c4a46350c990d0fe87fa0fc0001150686fa0fc00004f849f08399b64e5aa820fc207e000009e2f933c20cc6f2023b387ef07e52df6f08331bc818e083f881f80000273267eca198de40c7543fa1fe83f0000468686fa0fc6105184db27269c57a9a619c495c22c47fff22080b8b0534c33892b7c588fffe4410130fd607e9d083108de40459c3f70df86fe0fc7bcdd08316a6d84b8e3ac107e20dc41b840fc3f04198ddc9b822699c3f70df86fe0fc7bac106637726e18b6083f106e20dc207e26d3020cc6ee4dc31dc7f8ff87f8dd8d189481a8646e0786fc3f31e1ac3f61fd83f30dec5b07e31b8ff1fb83fa5c6ec68c4a40d4323302e0ddc1f93914d6a107e20fc207e000026c220de41b96ee4d6820fc207ea200005117f8f7e40983f881fa88000149e3c7bf20ce9b31f9c1f9392a3c812d9c3f783f23ad951e419d3387fe0fc7c066ad34d9c3f781f93f0cd425a6f5607597f0cd4677ac14397f0cd4a7720fdb40fdb03f40e51797c64e76383f706ee0dde07e462ddc31d2ea75b31ff0fc56c2a34107e20fc207eca20de41b9e6c3a695c7f8fdc1f80000990e37706ee0fc59cc4225440000a4b670ff86fc37f07e2a6767304aea74d98fd8df1b9c0fc6647ac12ba96ce1fb86fc37781f8d7b23d6095dcc30ed97a004314000000016d59312cf1325b40b5a9c4c8d98e330e34550c9401e8ec80411fd52a486ba67ebe5d4c0b160488331f5373a442190a8a4d9715a9190000deca9ea08c9a8678d8f078e73526dee90e93
            else
              0xd04a00001310400004ec19008012281dec56aa0ca97d9ba43f483f0f29684d06733ce95c22d5df0f56011bccc3a5708b5f7c3d58071f9c1f8f29e74d0674540cab669aa498f09000a4852ad9a6e80b6bb7812c21f9a41bc83f2476bb7833a20ff87f43f69229a6c1b58c935ad81be3c49013eb0a58712404f83fc7ed9c1bb83f1c38bae8d14e8207fe0ff41fe7e29a360daedf9ad6c0df1f7f813eb0a587bfc09f01fe3f6ce0ddc1f921ed37468a75b06dcaa340942bae25126806e5575c4a65a6dd55d712a9cc31fcae22dab8645f3a30fdb03f30dc2e585a53269c3f7c0fdc3723ae585a552cc31fca72f9616645f3a20df86f437581faa7e741a20ff87f43f220b60fe13f4dc890d083fe1fd0fce818e95d2b022780d83f760dffd372a46b9641fb83f507e000044d01581fa5563ffd332044d241f800009d0b83f507e740c74ae958112c05607ebfaac7ffa66418bc1fb1e09000acf83fde1bf0df87eaa8d2fd563ffd332147e07ff03f706e706ee0ff4e90632ed4a7e07ec7824002b3f03fdf06fe0dd520c6a5194f40ff7a07ea0dca0dd41f9a418cb918ce76d8203f0407f20dd20de41f8a41180aa88c023a783f63c48004f41f07fa2f0df86fc3f88553cd2e07ec7890009d83703f000013b05c1b98ae0ddc1f800009bc0bd193a063a5674ac0aceec0fd8f04800571d81f800009b40eb4b60fc170b3a600002b3a2bdd18860f8c04af63a350c1f180ac0fcff97376caf63a350c1f080e83fd07ea1bba1bd0fd9e5d84b813b682aa62c16ddb207ed20dd20fdac189e81621931054e8c2c26bdd18860f6c04180fcff161613a66136d4c3b99bc0fca002005270fa84227466a838c4ac68c9d031d2b74ac0a4877698b75b03f7b03f760fc7362d6db41fe83f50ddd0de87ecf0eb36213a7c0ffe07ee0dce0ddc1fa8ada94d6c207e103f25106e106e20fde1001e580d2cdb52b5bc81fe40fc0000298c8374837907ef0800f2404000028c2f29ab77d03fe81fa837d506ea0fca5fcd4277b03f6c0fcb07e25fc6d919d6c101f8203f906e906f20fdac189e81621936155356ad6db081f841b8837081f83f79aba5cceb6cfc1fbc1f8ca8dab5b67af03f3c0fca488f509db003b66a8c8274cc255446534c6464e818e95f4ac09e2aa39a230967a000009a3271cd118cce396048ca74ad58378c1af00011a5497d05ca256b680586864d88c5a67062dc48666c6296b4be96b0e3634fc5791012f0b3333afd18f6a6334d258be54d50a6f4e34db0f0bd72f09caa6c58f6a0530d84
      else
        if i < 20 then
          if i < 18 then
            0x6b9545065a7eda6800004e8400004cc163c48004e842d29bb04a620f0fd8f04800567c1fee37e1bf0fd5539694dd8667c3e0ffe07f8dce0ddc1feb9694c2b5299d0f83f63c1200159f81fef0dfc1ba9694cba329db0000134441f840fc86e106e20fde1001e4e00eb14b4a6148c673b000009c840fc101f8837081bbc2003c940145253021a23008ebd487e2bf9f60935b63c240029c24a00011ac05c9ac19a67125708bd1bffc8d602d78c4c40588653849697f3ec32db1e120014a12500008d202e4d60cd33892b845e8dffe469016d78c4c40588652869697f3ec33a199e74ae116aef878e8023799874ae116bef878e8038fcb1dfd824d54c78480050844b280004650190cd33a5708b65df11940455a63bfb0ca9263c240029880000298ca000118c054428cd33a5708b6cbbe293219a674ae116cbbe2318094b4c77f619d00a0d31dfd8a5b3a1fe83f68ddd0de87edbd4a0d31dfd8e74af1d04e9311ea7902e01695e3989d2623d4f205c02d2bc7113a4c47a9e40b804a37b1d26f4387898028fda578c4e9311e27902e01507ed2bc6413a4c47a9e40b804af63a550c1e2600c86c9a05129f2d21fb1fa3f187f609468c3f63c48004fc1317c561bdc2d83f04505a68579587f60fe6010027502cc4a2020952400002942c78480052587eb03f9804009cc0e144a20219d0cac3f581fcc02004e2072e4a202196b78fd5381feb8df86fc3f0000136152b572510114ed1f8a07e46f437a1fbd85001e0a00944b857251011ced1f940fd1ba86f43f7b0a003c0c013cdab932ab0473be1f9e03fc6e706ee0fc00004d156ae4a217a9cda3a68861006010af74e2183ff804af63a750c1ffc02c3f2ba6806100601ea9288ea352d00a14a111d8c24d368fca07eaa3750de87ef614007fb00800009b0bcae88ec632d90fd207ec78480052486e106e20fde1001fe402c789000990b1d2ba23b194e9b21fa40fc86e106e20fde1001fdc02c7890009e2c4ba2168c652dd0ff4d01fa372837507e6f5d10b46339db107e106e20dc41f8753d738ead7158d24e3a50ff94d01fd0df41bbd85001fc40270a9a012800009b82f034c3ad00000298800009a822134211307e880ff420de41bb58313d02c4326609847052133be1fdc0ff1bb17e2f706ee0fc61040b9584dc11d6c87e903f0000134486e106e20fde1001f9c02d44807089564807099d0194a04b0e9a6c41fa203f5486e906f20fd7e24844b6c20fc20dc41b883f1b6f7c75612d2423a6f87e380ff1bb17e2f706ee0fdfa049095d4b6df0fdc37e1bf83f1fabf409212bb9d0c7890009d8362d83f02ca69b47ea940fd1b800009c83437a1fbd85001f5c034ad17c2dad90fd207e000014921bb1e240026e08837107ef0800faa0163c240028c2d54be0b09d3743f1407eaa372837507e251f9f1612d883f4407ec78480052486e906f20fcc78480053134fe7c58ce9b107e880fc86e906f20fcc7848005113fb5a4b196db107e106e20dc207e0f5ffb5a735dce943f54d01fd0df41b8d62b643f481f8000052486ec7890009b08837107ef0800f92016953acdd3620fd101faa437906f20fcffd6d6d841f841b8837107e36affceeab69e74df0fc701fe37706ee0fcf40d6094a6c7b24002a9c021aafd0358675b21f840fc21b8837107ef0800f7e011cccd2c24d378fde0ff1bf0df87e629cccd2c65b21fe40fc21bc837907ef0800f7601d48673334b29de3fe1fb1be2fc5fc37e1fa8bb05ace6cd7047487f8fd1f8c3fc5b5a61321a107ee1fd0fd216c1f92dad30991a062e8b2010024702dcade5b5a61725108d9ea1ec4488001c12a5610c501ae6507a9b2666e9d4ab06e45d054000494a2017e7d542c15c9e8d8f198f96ba11272000882899d509d6088c5e7f42a5cf45d63c410920000001935100b3b4eafae6d344ef532cbae0f50ea0
          else
            if i < 19 then
              0x1a107e20fc20fe207e585686534d07e080fd6f08800a4824bc37481bc8a180fc619529b00002b3b43f107eae37106f43700000a62303f306eb38a86da1f883f78ddd0dc303f306e7c960609dd0fc41fe37106f43700000a48c0fcc1b9b25618274d07e080fd6f08800a10f0dd206e4a5037581bbdadd0fc41f80000531c6e20de86e000014e154607ec37793217a1f883f5bc2200288e37106ea1bade110014a10c0fcc1bc9852637a1f883f5bc22002938dc41ba86eb7844005184607e60de48f9e775ba1f883f571b8837a1b8c0fd86e6695ba1f883fc6e20dc00002934375bc22002988c0fcc1b95454d6eb743f107f8dc41bd0dc303f306e8dcd6b6f1fc83f507e0c1fc2e23668275ba1f883fc6e20de86fa8c0fcc1bbdc7f7add0fc41fee37106f43700000a22303f306e6a81dd89d9e3f907e507e183f7fa4ac776674d07e080ff5e1ba40dca06eb0377ed5b387f103f681feac0fdfce9ef7743f107ec6e20de86e181f98375b4c90ec4eb743f107f8dc41bd0dc607e60ddf3f7ad9e3f907ea0fc61fba2b334e4d9d287f43f50ff41f933386d34637c6f8ddc37e1f8cc1fd9861963fc7ec7ec7e0e5d07f66c94f3bc3721bd0bc607e9f4d71203441ba2f7f01685f437a1fae5f4d7320690df1ba370080a60fd86ee60bbcbe9aee41a437a85c6e8dc00010fe01307ec3730841ee5f9dc310de521fe3f47e8c28001198108530fdce1d8420f72fcee388d0000254243fc7e8fd120004620611c00025e0987ee80ec2107b97e771c4d000024c243f571fa3f46140008bc0800012d04c3f71f01b0883a91e3382c522121fca708f80005271fa3f44800116818470000958261fb983e0361107523c67068e887f8fd1fa240008ac0c2380004a4130fdd18d3508e0001270441fb87f43f249a578e22729886f53ca3a03b60fc6d46681320fdc1fa83f000044e04b03f4b51ce4a67487ec7e8fd1850002250230fdf1a43f63f47e890002230230fdf34041ff0fe87e00008840eb60fd4ba0fc0000288f0fe87e4934af1c44e5310dea7944c076c1f8990b07fc3fa1f800023a080000526c1fd132ae8040ffc1fe83f000046c1904adac2aab5d05bb68fd1f940fda377437a1fb6f458b0104c4cf3a57094ef07ad8028bccc3a57095ef07ad802b03f35f726e841ff0fe87f1850002260b35f6d1a21fe3f47e890002220987eecd7db4d15107fc3fa1f800023c2b07ea46beda87e0000149c7e8fd120004684c3f69daf609d241fb83f507e00008b0ea581fc0f1ec12d1400400a22679c1e3d86641fd00100292e0ce0f1ec53a660da1e3796196303d783c6f2c53a43f2205c7e8fc61f97cd2868000223c0320fdc1fa83f542ac0fd6ccd68d21f80002234038fd1f8c530fd839d91a193400001310441f800012881e1fd0fc96c1f8831873b23472c78480051a0400001468194000222403a6bc626202c4328d02a6684619d91a008c83f707ea0ff5607ecd08c37df234031d60c82929e82d4f24b026bc641494c416a7925812494021849604b4230ce7be4680a3a31e1200143811c2ca0001106011af189880b10ca1c09b04619d90e0a0458f09000a140800002850328000440805a6bc626202c4328502c704619d90e0a0c73d2b9c1186fbe4382851cdf6b08c37df21c1438ca0cd89a35048a800000018ea745f29a871f6352072a15a23ab1ba1f4ce8f419b0b46f3317cfe8e58b01e0f78b48000a2ec876d6774cd86672f86cc727980908882b174743a2f23d1cbe829fe26f0839489b2e93
            else
              0x40fd6f04400567c1fe8b8c91351f48418e9b5c6489a88b5210a3080fcf80fe86e3244d445a90871d661c1d28b591e2142c07a3949d4fd6e4d661c1d28b591e20c2c18a18a4d47d6045bab91450c526a3eb063a128a18a4d47ca50a3b7c0fd206ef06ea0dc4a28629357c29428e1fb0fcc3f61f90ca28629351f386e4a47486e43721bc428837107f482b5706b1be37c6ec68c4a41a8642701e1bf0fd8d18948350c83c0b1b0d10dc86e10a43700008340c837907e00010940571a637c6e00004bc1c6ec68c4a41a8642301706ee0fd8d18948350c82c0acb14de1f883fc7e43f571b90de86f4a60fd86eb54b2cd70fc41fe3f21f800005271b90dd6f08800a4d0dc000028c260fd86f454b2cdde1f883fc7e43fc6e437a1b92983f61bacadaf04bc1f840fdc1fc83f00000a63e0dc206fa303f29e56d7867c1f840ff741fd83f19e56d9bb53c3f107f8fc87f8dc86ee798e958656052686e60fd86ee39e53c03ca9df07e103f707f20fd6f08800a63e0dc206fae837b06e928e06095bc1100159f07e103fdd07f60fc67947030cf0fc41fe3f21fade1100149c6e43750dcc1fb0dcc73ca384b953bc3f107f8fc87fae3721bd0dcc1fb0dce5f44861970fc41fe3f21fe3721b80000511a1be983f61b94e197d1218a76db83f907f43f187ee8865ac89218e7787e20ff1f90ff1b90de86e307ec3772c26c90c52f07e103fd07f60fcd32c26c90c73a20fc41f841f840fc1bb528d70ff87ee1ff83f15074d5a6841f883f083f881f8abcae9a84b87fc3f70fe538458d18948f350ca4bc0fc78e574d467450de86e000104686fa0fc52b605a8ca87f43f50fe87e48b9c2fc31e8f0928ee37c6f8dd8d18948350c8640f0df87e656a506e3fc7ec7fc3f150d4a1a0837106f4a20de41ba3528d041f883f083f081f8723aa6a1268ae37c6e000048871bb1a312906a190881706ee0fc938ea9a8ca84000149e1ff0fdc3fe1f8aa6e71d50b29e74c7f8fd8fd8fc69c77f51653cb87fc3f70fdc3f18238ffa8582423bc3fe1fb87ef03f363461bb0dcc3765b07e33430fd87ec3f61f99d98a7587ec3fd61fb0fce2b30a49d396a69867125f49b11fff90081329a313a93621d5f2010273d4d30ce24ae93623fff20102a68c549b106a79008123f34730a59e5a9a619c497d26c47ffe43c1329a313a93621d5f21e09cf534c33892ba4d88fffc8782a68c549b106a790f04e0e28e614d3a16f110013e1f07fca30a9a6a92b04a7f61d719300005263260000a62c11befe2113adbe1fbc6e20dd41bb6303f306ef39962112dbe1fbe1bc837d06ed8c0fcc1bade39962133a707ee0fdc1f8e03f26a48844b3383f0737baca3d342e75b2566250be1d35b8cb00004f166237f0bc225ad800009a2cc49ff0bc2676606b3c7d8faf0b9d707ee0fc701f8e03f2622f08935b303535abb5e152d998a635abb5e153a20dc41b8837081bc6cd2c241b437a1ba86fa0fd0299b34b290d083f107e107e103f0f2f2199b6ac0444378c5b9e562ff0000000422536c243a6244542b9e7d1fcd2fbd14000170dbc3a3219d4d92f94cdebabadb61011ed304e2e9b5a290341c48e4c2c967398f2c4800074fd2326cea070c2ae84d4847ec8d3030e92
        else
          if i < 21 then
            0x6883f107e20fd103f19a94d01af8ae4d4ad000002888000053412b66ad81fb41f80000292303f02857509d028a19f975b107e437de1ba372aca303f61bbc559977620fc41bf0dd1b96f044005656f044005484607e60dd6a189d289d8203f081bef837506fa8c0dc2a0aca27620fc41bef0dd1b8607e60ddce5a56533b107e20df86e8dc303f306ea105b4acaa7620fc41bf0dd1be95181f98377a2e09ca27107e20df86e8ddcf31d2b06560564181f9837940c264e533b0407e9037df06ea0dd606ecd049394cec41f8837e1ba370607e60ddc256493954eb620fc86ee1ba370303f61bbce5cbad883f106ee1ba370303f306eb51c4a944e80c0fc607e303f54f0ea07eb7822002b3a0ff4361342274d9b1daf0998407e7407f416c76bc2a7621686f437a1be83783050021580a4a5cb090d21b90dfc5000045e0486e20dc41fc010021480a9c77e52e5948d21b90dc0000968200008b4090df9641bc83f802004270170847f945d60226943fa1fd0fda0fc4ad7084108ff28bac14543fa1fed0fcd03f00000531728210423fca2eb07187e43fd21fa41fa72808013214dca084108a1f945d6123c3fe1ff0fe65a122382a4df921c546805e07e3a8220ad947ca039c303474581fac0fcc1f8603f7084108f16945d60e290838df1be3770df87e3428210423c5a5175848e92800012e1c6f8df1bb86fc3f450211fe308bac0c4d041f883f000013c441f8207e1c1f6108ff1845d60e29a3a000049871be37c6e706ee0fc871f6108ff1845d612307e20fc20fc103f28fb09c1e84650031d63fc7f8fce0fd0128dd08ca0022680000491c6f8df1bb837707e428251ba119400c543fa1fa87ea1f94728251ba11ec04947687f43f50fda0fc383e24d1a106e20dc00011e121b92c837907e73e24d34107e20fc41f8207e9804009e26c9a7c902507e20ff441fa207e9804009a29acd3e483343fa1fa87ea1f92658bb5bff01211d31be37c6e706ee0fc8f86281269c3fe1fb87fc3f21039f0db14d2907f20fd20fe41f8588e7c36c53ce8837106e6290dd20de41ff16286883f107e20fc103f1bd28b346800011e1c6f8df1bb86fc3fd6289459a694520e128b5c90e29c80800023438df1be373837707e0000268a7f29604a0fc41fa8a41c2516b921c53701107e107e34bfcb08a69d386fc37e1bf837496746126841f883f083f440fc6fe59d18cb87fc3fe1ff83fd53dbfcb3a329e1ff0fdc3ff07e7b4fbe52c29dc6f8df1b9c1bb83f986f0ff87fc3f783f21958a3645e1ff0ff87e781f9958a680d795ca6ab35a0000051100000a5092e6ab02607ef07e00000a48c0fc2e69f1619d02a13428944bb2e6851299d3c1f88373837a1b85a7c3d7c51408b1f90dd8dd1b987ecf69f0f5f1473aa3a0607e303f181fa3448844bf2b7d57139820000ae60c0d8570fad050b0f19830510f70b0a2d05ca52da1eb1d4b6fd7253b576177102e344febb1f2318ead2dee2d8c909e316cbadad4c89aaab66ccee46454f4fab70d84
          else
            if i < 22 then
              0x41fd0fc87e8fc86f49c6810029e0e3746e307ec373b61090c3303f70ff41fac1f8db1838619d21b90dc21bc837907f00400807802c84400229403064a6883f21fd0fc86eae37a1ba83fa5307ec375b5d196a0fc87f43f21b800005271bd0dd6f08800a4a83f00000a30983f61bd1ae8cb7441f90fe87e437c6f437507e4a60fd86ec38a990940fe41fe83f081b80000531e1be837d181f94238a991981fb87fab07e308e2a77b5307e43fa1f90df1bd0ddcf31d2b0cac0a4a83f307ec377242e8741e54e840fe41fe83f081bade110014c786e5037d6a07f60dd7329642503f5bc1100159e1feac1f8c3994b23307e43fa1f90dd6f08800a4e37a1b941f983f61b9921cca5fe54e883f21fd0fc86fae37a1ba83f307ec373a4269646507e43fa1f90df1bd0dc0000288a83fd307ec372a37484d2c94edc83fc7f43f0c3f74b6b889218a7441f90fe87e437c6f43747e61fb0dd4d1b269d637281fb87fa0fd60fc86686d29543023a8dd1bb8a8dca0dd41fc1828010e2010e055122868837106ec8440022a090dd20de41fc010021bc02c8440022140302451b43fa1fd0fda0fca56c0914dd441f883f107e081f919321c40026c2d9de24d520000288d0fe87fb43f340fc0000132189ef1204e4220011f40586ec37000023e80b0dd542907064e2dd9a1c548401b07e139a849067687f43f50fcd03f100de240941f883f083f440fc4460de2419d32110008e38df1b8000238e37e1bf0fca41a24d3560fec1fb0fd607e76469204a0fc41f841f841f837b591af8a69d21b90dc86e106e20fe008010b60164220011c40592d4a1a43721be4290dd20de41fc0100216402c8440023780c8f9b5091a00004ae0686f43746f4aa0dd41f8e0d1311310c8da02a3e6d424d287f43fd687ed07e9804009b08ebd1f36a32a1fd0fc0000288d0fcd03f4c02004c876b10550c8cf0df86f8dce0ddc1fa620a21864a74f07fe0ff87e781f935465ae58e0661d2fa4dbfdf109a0130e0c7526d747884d00b9e3819874ae936ff7c42680438329369a1c4268041ce6a8bd4b3a283f507e507ea53cd54372e0d310e24be6a623fff917c04668348274d4c45d5f22f8086e7c1a621c495cd4c47fff22f808e0d20a6a6226a7917c05190bacd46460000ae3ab2110008ba02c3761b986e0000264360fc3116b013a63341a413a6a622eaf916c04c70690535311353c8b6029245ac04b4c3761b986eb07e13922d60670fd87ec3f581fc220821082013e22a6e43b4e9c37e1be37706ee0fde153787e20fc87e4375786ea0dd607eca303f306eb7855c3f107e43f21b8000052786ea0dd6f08800a4ac0fc00002842303f306f43c2bbc3f107e43f21bf0dd41bac0ff5181f9837635875e0fc207f20fc206e00001447c1be837d0c07e690d2113b720fdc1fa83f0cd06904ea2988babe44b01187ef8a4cdd89df07e103f907e10375bc220028c27037681bb2b603f581bac3875bc3f107e43f21b8000050871bd0dec1faba8c0fcc1bbcaa21422787e20fc87e4375bc2200298f0dd41bac0fd6f04400564303f306eb429e2142676e207ef03f681f8cea02030511581fbf2a0733099e1f883f21f90dd6f08800a4f0dd41b9607e303f306e62a824bc267787e20fc87e437571bd0dec1f8c0fcc1b92614225b720fdc1fa83f060fdd4504c284cef0fc41f90fc86fc37506eb03f0c0fcc1b96c9850996c41fb83f507e060fe3690e6c9850b9d107e20fc41f8207e0e379968d70df86f8dce0ddc1fd2a824af32326841f883f107e881f9ab824af3232a22c8440023102c3761b80000990b0df6c1f8120495e64a6c1fd83f583fb07e490291e2eb9211d387fc3f70fde0fc1f07b36f3252e1ff0fdc3f2515384a3e08614b201781f8e936890622b028681d9af1514e98d540fecac02526800000032986e6a7e29ecd6f8b49f33aab29c6aa1cd44e62ea75490d3199d4464372eda0d54a4d49c4bd7f22ed5acdb3224cb2a97e29168c59d369c014cd6529c9587b321e4e6be3b1c1f32e93
            else
              0x1a87c84e42f21fc5c6000d43f3f97c9e3e3000dc6e43fe1ff0fd600371fa2761fe37c5f89cfb003517a2744e42f21b90fca300552e00dc5f89c001850800e27e17f0fc300dc5e8bd87f8e02a27307ec2f3c06e2f45ec3f44e60fd86ec2f4c0d21790bd179280b42fa1bd0fcf06cc2a3746e482a37a1bd0fe0c1400811802e40aa50228690dc86ec8440022380800023102437106e20fe0080102100590880045b805529c09a340001178146e8dc0001114051b88aa0dd41fc18280101f004000116a015a6704093486e437642200110c040001168121bc64c8710009f0c837907f0040080e802c8440022cc030dd33820ca0fe87e43f47e4375bc1100159c6e8df75307ec37535add338214c0ff41fc83f507e1037d5786fa0dc607e56b74cf99a3983fa1f90fd1f90df1ba376983f61bab5b48e0a2d004607fa0fe41fa83f081bade08800acf0df41beab60dd6d6e99fd0c73529529529486000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028bc423170ec743699cdab48ac32a0d359ab9b32c92
  else 0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let page := rowDataPage (i/4)
  let slot := i%4
  let sizeWidth := page % 256
  let offWidth := (page >>> 8) % 32
  let sizes := page >>> 13
  let offsets := sizes >>> (sizeWidth*4)
  let first := (offsets >>> (offWidth*slot)) % 2^offWidth
  let next := (offsets >>> (offWidth*(slot+1))) % 2^offWidth
  let body := offsets >>> (offWidth*5)
  ((sizes >>> (sizeWidth*slot)) % 2^sizeWidth, (body >>> first) % 2^(next-first))

/-- Add the earlier length fields in parallel. Pairing adjacent lanes leaves
at least four carry bits for the sum across all sixteen row lengths. -/
private def indexedRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let w := block.1 % 16
  let sizes := block.1 >>> 4
  let unit := 1 <<< w
  let double := unit*unit
  let copies := ((1 <<< (16*w))-1)/(double-1)
  let filter := (unit-1)*copies
  let sizesBefore := sizes % 2^(w*target)
  let pairs := (sizesBefore &&& filter) + ((sizesBefore >>> w) &&& filter)
  let offset := ((pairs*copies) >>> (14*w)) % double
  let count := (sizes >>> (w*target)) % unit
  (block.2 >>> offset) % 2^count

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def basePage (i : ℕ) : ℕ :=
  if i < 3 then
    if i < 1 then
      0x17906e8b4b2a8948a6057432f0ee8b4a8948a60570ee8b4a8948a6057472906de5706de98de9879552508e8a93d251d08e8a92d0ce8a8990ce8a899270cee8d1d0cee8c79250f08eacec8b2aa7b4d2f0eeacec8b2aa987b472f0eeacec8b2aaa88c7b8ac4e8d1a0be76d982b4e8cf151600000000000000000000001000400080200060040b0a084447
    else
      if i < 2 then
        0x1774f3106e2cec2c0b4a0948a783d2b06e8cec2b4a098948a6a3d472906e8cec2b4a0946a3d2d0ee8ceccc2b4a0948a6a3d2f0ee8ceccc2c0b4a0948a6a3d3106eecec2b4a0948a786a3d2102e0576b4f2d02e0b0ac572d02e0ac57512b02e0b06a57553100df550b00df6b53310adead6d533104deb0ad533104de6b30de6bff8e5b53a0b562a521d32547880600000000000000000000001000800004200041040b0a084447
      else
        0x153313129017100b4997955530900a35553310b09008b53312b086b0ab4986b77312508c28a6b792706e4e2c4c2575306e4e2ccc4c25706e4e2ccc4c2c08a6057533d0d06e4e2ccc4c25771312d0d06e4e2c4c2785756ad5ab4e84c8cfdd365e9cf95160000004000200000000080008000208020004004030a084447
  else 0

private def base (i : ℕ) : ℕ :=
  let page := basePage (i/16)
  let slot := i%16
  let width := page % 32
  let center := (page >>> 5) % 0x200000000000000000000000000000000000000000000000
  let offsets := page >>> 194
  let first := (offsets >>> (width*slot)) % 2^width
  let past := (offsets >>> (width*(slot+1))) % 2^width
  let changes := offsets >>> (width*17)
  Nat.xor center (explicitChanges (past-first) (changes >>> (8*first)))

/-- Restore the increasing eight-bit edge labels of one row. The quotient
counts complete intervals and the following low bits select the position. -/
private def restoreLabels (width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bits => bits
  | count+1, first, bits =>
      let quotient := leadingZeroBits 211 bits
      let low := bits >>> (quotient+1)
      let label := first + (quotient <<< width) + low % 2^width
      label ||| (restoreLabels width count (label+1) (low >>> width) <<< 8)

private def restoreWord (bits : ℕ) : ℕ :=
  let gap := leadingZeroBits 22 bits
  let part := bits >>> (gap+1)
  let width := leadingZeroBits 64 part
  let count := (variableField part).1
  let prefixSize := gap + 2*width + 2
  let labelWidth := (0x1b6c06db92496dbb0 >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (restoreWord (indexedRowWord block (i%16)))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 7 k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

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

private abbrev Good (i : ℕ) := pairedRow db mask 7 21 i (rowActions i) = true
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

private theorem eightPages {a : ℕ}
    (h0 : Segment a 128)
    (h1 : Segment (a+128) 128)
    (h2 : Segment (a+256) 128)
    (h3 : Segment (a+384) 128)
    (h4 : Segment (a+512) 128)
    (h5 : Segment (a+640) 128)
    (h6 : Segment (a+768) 128)
    (h7 : Segment (a+896) 128)
    : Segment a 1024 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment 0 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 1024 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 1152 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 1280 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 1408 17 :=
  by decide +kernel

private theorem allRows (i : Fin 1425) : guardedRowValid db guard 21 i = true := by
  apply maskedRow_sound db mask witness encoded 7 21 i
  apply pairedRow_sound db mask witness 7 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 page1) (append page2 (append page3 page4))) i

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

private def rowDataPage (i : ℕ) : ℕ :=
  if i < 11 then
    if i < 5 then
      if i < 2 then
        if i < 1 then
          0x3641f88b20fd20dd20de41fc847000024502334423d11d5e23883f0837255823983fe1bb9a326ea11e88fc4700000a4883f08377c4e8530a560298ac11dc1ff0ddcb4c60689d908ea11dc23b41fa41b86047f07ee0dd82841a25211d423b847683f48370c08e303f706f29050834ce8847a23f11c41f841b9608ee0ff86eea8888689411f423f847d481f840dd607fe0dced444434cc23d11f88e107e106e5823b83fe1bd2021e88699d08238411c103f040fc208ee5841629b1047258823a207e881fc411c00002743378b354c7608fb0472c0fd607eb047d52de2c09d0f12de4790cec423bc23a87e106f3047307fc37324a6b3ac354eb02047040fc207e0811c3fce3910dad4b60408e081f840fc10238a3ce3910dad4e820470408e080fc206e10370407faf7cac49bb047d8239607ec3761bac0fd608f3fbdf2b32811c207e103f0408e2587fbdf2b53a103f081f840dc206e129468411c208e081f8837106e103f082392c339d7a6ac23d847583f61bb0dec1fd847848626a691064f19454735894411f6208e881f8837106f103f8823800009a2d0aa39accc08e081f840fc10238b619ed39ad4e820470823840fc206e10370407e10479544e5054d26ac23b11cc3f61bb0dec1fb11c91f542776844845611d88e61fb0dd86f60fd88ea47d509dda11211dc6ec5fc2fe1bf11c2218d120d21b9179411e85f437a1fa0512218d521a437c6ea1bcc11de1430238c0fd86e86706244634111af9480009d8220ff87f62e83f000024d020270ce0c488c68a26f11f1feb8ff1bb17e2fe1bf0ff88ecae650b86e08804a6b4245c23e3f00000a238ff71bb17e2f706ee0fdc23800005085a4285c3704402535a163c239c239c1fe37c6e703f5e554256677c23f0ff1fb1bb17e2f706ee0fdc23aad89a6f599711f88e70fdc37e1bf83ff08e4679c4d37ad4ee847a1feb43f50de85f42fd06fa0fd94eb26deb3284721f90fc0000144486e21790bc41b883f108fb06ceb26deb53047107e20fc41b882f105e10376cc9429b7adce8411c41f883f10dc42f217c837907f211db7cd36f5a94238423841f841b8837081f8411c4adae9a624d5811d108e43f21f843710bc85e20dc41f88478356440ef5a9447111c43f10dc86e20fc42383befd01a4dadce90ff1f943f0608e60fcf9da369a43fc7e50fd4a1823983fcd9dc612c8f91f1fee3fc6ec5f8bf86fc3fe23aae79571bd66788fc47e1fe3f63762fc5ee0ddc1fb847d79491a6f5a9a23d11e87fb43f50de85f42fd06fa0fd54943136f5a9847108e20fc41f886e21790be41bc83f908ef29ecd36f5b988e44721f90fc21b885e42f106e20fc423c1e50c440ef5b9d107fc3f50fd60fd79853b732847e23d11c188ee8fe4111a831311d106fc3750dc3023d837244a349441ff0fe87ee55823d83f7326f11093420ff87e0000278d0fcf91d0a6495809d0ac11ec1fbb524de22329a320fdc1fea83f000009b086047581f9d749378894c1ff0fca1f9f23a14c92b013215823d83fa5a4944e9129d907ee0fca0fc1811d607ec526f11193520fdc1f941f83023ac0fec629378894a423b84728470611c90b0c54bc1728998e883fe1fd0fc5823d83f762611a4464d040ffc1faba0ff607eef2611a44a5047f08ed08f404000a4ec11c9dfbc98469139d01023fc11fa08eaf2511e6913941ff0fd43f1608f60fe70d1288f3489ccc7ee77259c458800000025293ca8e9a82627dee7214c682160e4a264e65a4e3317874562893a6441ac194ce84480007ba794a7cf9ab4abb5986a75aab2b0c08000180c8e8c509ad5b6efd0906f6ef2adb010e93
        else
          0x3486f8fc8dec23fc28c11cc1fe37c5e78dc6f22e37885c5fc2fe1bf11c32b8ff71f92e379840009bc0f0df87fc479900009b82d8b62b787f8ff5c6e706ee0fdc23cc80004d4183b6cd711dc1fbe448000ac883fb08fb43f00002570211ed9b91f1f90fd88e23f0608e60fcec3bb3e09de2399788ee1fb83f32f6cd7847706ef9120002b220dec1fef83fa1b83011c606e32aed809f03fd907eb047f823a83f2a0c047d81fa957e5086787e43f623f11d1f947307ee55d2f09193a23c3f21fb11d91d1f947307f47be40635327447787ee1fb1bcc20004f41706ee0ffae68d025e11fc1fd1f29bb32002830220fec23d26e84800a0c0d0fc000091c085ebb60275f2900013e1107fe0ff9687e000048a047529b44747eaa3f23750de87f44725000081900c4edead42390fdb122000a490fd3a465e0000adc090dc41b883f108ed8910005318900040b8056b9dad413a211c87e43f10dc20dc41f88476c48800288c4800205402d8b95d412d08f43f9d1b28f88002b3028fc8dca0dd41fa8473dae5750cee847a1fa87f437d06e000102201368f4a1284721fce23952026a7e4419578121f886e106e20fc423ce30950626a7e4419578174ced1e9467487fc3f11f83047307e7c56fb4d21ff0fc47e72050c11cc1fe1455f04a4748e8ff51f91ba86f43fa23aa000101201894a29a82623911c87e43f10dc20dc41f88476c4440015989000403805b65bcaea19a23d11e87ea1fd0df41b8000402804a5143d28cef0fdc3f70ddc1bb76537c23be4900014c441fd847d687e00004984373b6b88e43f623f0fd1fe47d00000a22a3b0fe4aaee020593bcf11c87ec47e1fa3fc8ef92400052547307ef7ac40a081c9d11de2390fd88ee1fa3fc8ea3983f3c264608164ef2e2390fd88ee1fa3fc8e695100182842a3983f86a603040e4e88e8837e1fa86e1811cc1bf0bc91289a000124e01e1b8000124e01e1bef0bf85fc37e2382d7151031ae4df07ef07ef06ee0dcaee538486341137c23883fb08e703fa1fb84754c238c0fe48a5b95c091c3279a917847107f611ce07f43f708ef91d0a624ac0524c23ac0fdeee296e5702470c9e6ac77c23883fb08e703fa1fb847308eb03f33a96e53032470c9e6ac5f047081fec11d701fe83fb823cc11d301fa68a5b94c0c91c3279ad1d61f886f30478850c08e303f61bac3487e43f10dc20dc41f884728582c690fc4521f886e906f20fe42380001218159a1047908ef8940005086c2392840fc000115811c4544748f91f51f886ea800005311847c7f8de28bc6068988e91f23a3f10dc184761fe377b2e090869988e91f2391f886ef894000524611d87f8ddeab9e261a67488e91f2388fc437184761fe373b22221a2511d23e4711f886fa308ec3fc6ed6a2221a6611e88fc47083f106e623983fe1bb3513e3849ee88e8847108e107e081f8411d4b0c2c534423ea211c20fd103f8823800004d876f166a0477c450001595823e840fc000119044b78b027691f2388fc437184761fe373bcad888699d608238207e103f0408e1f338e4436b52d8208e081f840fc10238a4ce3910dad4e8411c208e103f081b840dc101fc5ef958936c23d84730fd86ec37581fac11e3fbd10dad4b0208e103f081f820471f417cf7e21ab023a20fc41f8837081ba4a51a211c423841f8837106e103f082398e8531e257027b030873af4d311d88e61fb0dd86f60fec23c24619d02531ed4db7cc9e40c9951cd62508fa211c20fc41b8837881fc411cc74298f12b813b8188551cd66701047040fc207e0811c7c433ce15cd6e76c1f841b83011c606e08943441f883f08370837107e211ce160093444245286f6727ea49e0001046a6026d5c852eb2d4c9149a45fe95554ea7858a8f991a8fcb4752749aa45db1d40cd37cec1e9a70968b74ec73472a95e905b2451ea790000eb29391509031b3112a9a3d7af08b9270e93
      else
        if i < 3 then
          0xd21fa3fc7ea91bac11c85fca3047307f8df17b1b88a87e8ff1f800005248dd9011000a4ac11c85e000014a11823983fc6f8be8dc45d21fa3fc7e46eb047217b28c11cc1fe37c5ed8479a83fa1ff0fc00002843a20df5a1786047306fc2f2a611e04c847508ee11da0ff641bb8374a611214330fd1fe3f46ef818e54298e58eef0511582390bc1823983fc6f8bdeb4c212286623a47c8ea1f84370c23b0ff1bc26985d9319d108f447e23b2022001421107e4b437e1b88f616a0fe87fc3f64022001590837d6c08e20bd607e60df85e8b9e420987e8ff1fe91bd84745e3047307f8df1792e284c21987e8ff1f91bac11c85e1823983fc6f8bdaf39d26114e883fa1ff0fd508376c08e20bd607e60df85e8787910943f47f8fc000029246e582390bc608e60ff1be2f3a527879119d21fa3fc7e46e582390bc608e60ff1be2f90ad3c88ca23a47c8e50fc437184761fe372fae15a79129d107e20fc20fc103f08238c58fba9ba6d2883f107e107e881fc411c00002620b9e741a2511d23a3fc7fa46eb047217aa3047307f8df17b1d2fb3623a4747f8fc8dd608e42fd1823983fc6f8bde5ac781308f447107fc3f640220015950df5b023882f581f9837e17b4ac9082623a4747f8ff48dec23a2f1823983fc6f8bce53c2610cc4748e8ff1f91bac11c85e1823983fc6f8bd65c4e9308a74208e10470411c10470912d3895abbf28238411c10470411c5225a712b577e74207e103f081f8203fe7ba0d1268411c208e0411c1023893f9f8959aa560fec1f987eb03f623c1df3e205864847441b8837106e103775e6e8d107e20fc20fc207e1047258faf374d30fd87e61fd83fb08f190c4d4e220c9e326542e344b441f883f083f881fc411c00004d178d50b8d33611c208e20fd87ef8b2039000abd00841bbe301c00055e8073023c6047981fb0dcf2396f171aa74207e103f081f8203f0823c1d2305e035064944d30fd87e61fd83f623923479307c0192c3249161fb0fcc3fb07ec47523479307c0192c32491dc5f8bd8bf85fc37e23861a42f2179179411e85f437a1f963486f8df550dd3023f286047181f983762e690df1b800009a2a1bb204400268a6047000013a10c08e303f306ebd455200002942000014a1107fc3f3d2519bd0a87cac053780741f9e928cde8533e56029bc02097a9ba437c6ea1ba6047250c08e303f306ea3c52900001421083fe1fee83f3ce5183d0a67cac0535804328f35a21be377b0e8540cac04d150de608e1811c607ec3739948fa09437c6ef61d0a8195809ca86f304706047181fb0dcbf291f433a20ff87ec8110009d83a0fec5184a6f11f5c6f8df1bb86fc3fe23b2b9b18ae11c0000288e37c6fb8dce0ddc1fb84700000a10b3bc66f07ee0fce0fce07e9dea4918cef847c6f8dd8dce0ddc1fb8475586d535c3fe1f9c3f783ff08e4a3b355013ba11f5a1bd0dd437d06fa0fd94a5973508e43721b8000028890dc20dc41f8847d8b6659702608e20dc41b8837081bb673c6b833a1047106e20dc4374837907f211f2baae04a0fc41f841f8207e1047127d57574e54e884721b90dc21b841b883f108f1c5b14a1287e43f10fc20fc42383af7d2be4ce8837e1bead06ecc0474c07eb03773c8b4d10df1b800009a2a1b9302386047181f98373b4c3c884a1fe3f287e0608e60fcfe74c3c88ce4e5187880052280486f8dd437260470c08e303f306eed3c8849a46fc4745e611d87f8df179ab7d7a06e3f7205c6fc3711ffdeb320d8100041b80486e45e5047a17d0de87f4473c14cd2c7ff7adc85042e7a25d646000000002b3f2a2f61bfe4a8b4aa2b6d32eba59f628966b16facd72823d1acfc832d1e15c999bccf265265735a2dd13645b159cc63b1fd72649000104e10156e31eff1ee30f6ce79cf4bf9b0e93
        else
          if i < 4 then
            0x6a2f108e89d1390bc86e43f22389700d711f87fa11f87ef80de23a2fe1ff702a27308f8df17e274c0de23a2fe1fa27308ec3fc6f8bf13ae0dc6f8ddf8171bf0dc70d8880022f40242f2179179411e85f437a1fd11f3053c6d8b8bf17ae0b8bf85fc37e23866ab8df1bb2e379840009aa03c37e1ff11e680002720b66d8aa4e37c6e000014216c908002938de6100026980f0df87fc479a00009b8349b62ee37c6fae373837707ee11e6800026a0c9fb66a9396100052d01d21b90dcd92100052d0121ba41bc83f908f31492220c8b300c4efb602764840014ac051ba3723750de87f44710e77c5540ce89787fc3f70fdc1fa17b66b88fc3721bb0ff787e8dd3023aa1811c607ec37624abb602788fc3721bb0ff87e8dd3023e86047181fb0dd255cb1e0cf07e20fec23cd90620013c81a1fcd00004f204255f94219d70df86ec6f30800130c05c1bb83f85edb4096f0ff87ee1ff83ff08e362f5edb419a36584001474048dd1b91ba86f43fa238860dabdb6853a437e1b9291ba60471850c08e303f61bb14a8a690df86e000027891bb204400278a60470000130810c08e303f61badf2a6a900001408100000a040883ff07ec8044002b343fd095f2a04c37e1b800009ca377c0e8530cac04f414c08e783d0a6195809c86047181fb0ddc92be0c4467486fc372374c08f6286047181fb0dd428f34d106fe0dc00004e4125a1b98a0c047181b8be14f025480000a482107fe0ff687ea82af853c1986fc377b0e8540cac04d412379823830238c0fd86f40abe151f4530ff87e23f03047307eccabe17d2253a43fe1fea47e0608e60fd9df0a4850ca1ff0fc000028891fe81823983f7b5f0a48514c37e1b91ba604706047181fb0de5a2b21490a39d21bf0dc8de608ea830238c0fd86f020be1490a2952000028c2107fe0fd43f0065121433a43fe1f91f80c11cc1fc3caec984a0ffc1fa87fa16caec98cc37e1b91bbe07429865602729811c30238c0fd86ef76c2014467441ff83f64088004f8687fca3094da23aa8dd1b91ba86f43fa2392800023e80c8b18a8476c9080029243721ba9000014a8121b8837107e211db242000a632100047b015bb3c66e884721b90dc4370837107e211db242000a2321000479016e6eacd6847a36584001488146e8dc8dca0dd41fa8472f77ac09dd08ea1bd0de86fa0dc00011d4049e92b508f21d2226a7888328d0243721b886e106e20fc423ca34189a9e220ca340b9b3f49427441bf0df550ddb023ac0fec1bcd4f22126886f8dc00004d12372c11c608e60fd86e78eb53c88ca0ff87e50fc5823d83f64ceeb53cbf2e7486f8dc8dcb0471823983f61bc1ed3c88c9a43fc7e23f0c23b0fcb9f0f69e44a50ff1f88fc184761fd33e1ed3c894eb86fc3770ddc1ba5976d3787e43761fabc3746ee0fd94608e60fd86ec674c836e65c3f21bb0fc0000293c3746ec808800525c1f800005084608e60fd86f4674c836e67787e43761ff0dd1bb83fd4608e60fd86ece854c1b752f07e20dec1f80000511f06f437d0c08e303729dd0a9836ee788e43f623b83f47ec8e51cc1fc28ee8598764393aa3be11c41fd8476404400298d0ff5b823cc11c5d67286dd4a11c7823d11dab0472caaeb39436ee7e08e103fd8239f01fe83f5c11db01fd06bd2628206e0c77c1f8837b07ea9c0de86ee0fcc23cc0fc606edd26292b85a2462e1f90dd87e0000149e1ba3763fa3983f61b9d8ee931495c2d1251de1f90dd87fc3746ec7f47307ec376e8568a4ae168928b88e43f6239c1fa3fc8ea3983f2cc9a05d1491c3a17a91d21b90dc4370837107e211f6162e3a6e8d08521b90dc4374837907f211c0000964098f78e0d325308fd4aa1056f0000f648401f098b13630e02998e29cbac05daee654eeb34d3c58f29492ad0ad73c1fd2e9b52cbd1cca6cd3929242d859a1e2e8758a011a789722aae616b2612b576785c349a8b65b211632e93
          else
            0x6b0fd87e61fd83fb08e749d8d21268207e103f54207e080fde73b1a46504708239404000a48411c10239bc79cec6929d020470408e0823acd3278d252c3f61f8c3fb07ec474d55264f129a7441f883f0823883f081f8411c45858e51a61fb0fec23b0fec1fd8477c0625a58a0c970bd84a3b4d083f5441fc411c41fc40fe208e00004a8565241c12c3f00000a4b0fd608ec3f581fac11df018969628324c2b1ca4838674208e0823aa1047020471b4a0870e19411c104700000a48411c0811ce67341830292a34a0870e19d0408e0408e10472408f0811d650fd1c38a5b11c88ec3f21fb64376308e60fd86f1548a19dd1e5c08e840fc207e1047081f8203f64df9c246987ec3f623b0fec1fd847236a4df9c64d30fd87ec4761fac0fd608e697526fce528238208fa10470408e67965d49bf39cd8476238411db0fd90dc3047307ec37628a1c44fef5c18eb0fc41f820dc608e303f61b996b50d61f883f041bc428c11c607ec3741f25624680215a8006b202a10f92b326c64c0001410445b08e1047000013f04000093408604712c21f256a5aab11c423a41fd28000053843047307ee8bcb087c95b9d6238847483f464c00014a10c11cc1fbabce5043c816047a684000acb11c423ea41f9283047307f2fb4843c8160474d6c1f840fc9037060238c0dc5f69e8c7902c18eb11c423c83f03047307ec37da7a31e40b0a3b0470408e4203f6c07f02d4ed3d18f205871c47108e483f8c980002921823983f8cb9410cb302c08eaa6238847483f250c11cc1fbacb0863e256e549311c423ba70800149483f00000a621823983fa59610c7c4adce988e211d20fd51823983fa928219e2058116c112524a48cb08808eac238411d103f2c0fdcb6962232d6c88238b04775b65b4b1129b04788238480fc1808e180fd876cb6962273a12879257174464d000004f17c0625a4c5064f10672571744a508e211df0189693141934420fc207e1047d819672571744e608e10477c0625a4c5064e4207e080fc94724a22bc404744238847020fc207e1047222738cba25268311c34939c65d1396023c64937d8c5e2063b60fc207e481b83011c606e31a162b5000d48119aa8411c208e4a081f8837106e103f082388ae614d7aa48411c208e000014c5d384000a48207e20dc41b840fc208e000014e1a18535eec411e208eaa207e20dc41bc40fe208f4ac3142b12b08f611c0000292583f61bb0dec1fd8477c0625a4628328c2572862856675d384000a220811c1023aa881f8837106f103f8823b851958973e13189699ca0ca4ec11f608ef80c4b48c506524b03f61bb0dd607eb04774c28cacceb608fb0472c0fd86ec37581fac11dc27c32b328811c20fc41fa20472ae13e195a9d56c23d847583f61bb0dec1fd8473a2a5eac4a93611ec23ba70800149583f61bb0dec1fd84751152f562740811c10238101f840dc206e080fd8aa97ab32b04758239607ec3761bac0fd608e718aa97ab53bc47108e907e20dc95608ee0ff86f2b6e6e9ae238847483f106f191d0a6615809e2b047707fc378e3c36344b5c23c847140fe41b800009a21811c607ee0dd673c3634cd047907e1823b83f259e3ac6c6a9df08e211c207e1037b08ef03ff06f19b1a6f76935c47223841f8837623b83fe1b9a764c05e49ee88b88e447083f106e623b83fe1bd2764c05e49ee88cbd8e64a58056480000001c1da55a1da16d6b369fefe3ed9f20e2200003edc3bc6b06f5add5c4fc948d8cb69484241bcc08f1ea3d86b44392094641e2b602a79ee65c5136704b2f1349b4833d766f4f2913f2e93
    else
      if i < 8 then
        if i < 6 then
          0xc88e087e323e3f852df4acf280d463471d8823a411c101f81811d607f292dfd4ba272847a23a83f0837e1ff0dd92497fa8b8c6863a211c423841f8207e104708ae684b910934423884725083f440fe208e000013e16ae12e4465404000a6349c200053106b5000dee01496b84b9129d1b96b85fae89ced211d14b046c6bc40476423c847483fc81f875fb1ae44a5a01b75fb1ae44e70fd87e30dd60dec2381ed6e86b91011d908f211d20ff207e498d5c88c9ad9211f208e3bc298d5c894ac23d847d30fd607eb0474d614c6ae44e6a82eaadb91011d107f20dd611c3023d83738d081f840fc906f62c837907f211de2001f103208a680456a001b7c0299c135aac847908e907e907f211d38108009b834ae70e608098238411f4103f040fc208e9808009a8276161cc1033d482000565208e9047d240fc903f482384adf073040cd83fb07faac1bed837b08e1f073ccd0a74102382047881fa207f104711f073cd73573b047d8238d81fec0fc560e79ae6ae608e10470207e081f8411d3010013618587325b8674423ab447507e106f320c507a4c50e4e4805c23f0ff86eb6cd71b1a6508e0000149a23a83f08378ca6438d025320f4f9f9c9c700b847e1ff0dd6f4e6b8d8d53b211d423840fc906e3047707ee0dd9f4d71b1aa5211d423840fc906e3047707ee0dda97d35c6c6b9d08238411c103f040fc208ee574afa5a6c411e208faa207e881fc411c00002743355d4825404000a2349c20005110d6a001b0c02a5d575219d8411e41fa88e20dc8312de91143937601e23f0ff86f2650c0b8d4e15877cdeb4021dc823e411d903fc81f84c0b8d42a1183d56058b22047881fb64811f5608f60fe4ec605c6a1508c1eab034732047881f95023840dfc1ff8375b18171be8a846f1ead680c3b9047c823b207f903f00dc754a63eab0a26b66411f208e3aa41b8ea94c7d561c5b047d823e9607eb03f5823a5120b8d52183d56048d120b8d42e183d56058e841b882f105e10370823ae06986ec2f617d837b08e183586e20dc3047105e88286047181f98376179e1ac37106f50a3047105e1811cc1bb0bcb1b2100025302162b5000d52013cd5441f883f25083f081f8411c4572711549107e20fc0000298ba70800149083f081f8411c000029c344e22e883f107ea841fc40fe208f4a80f89ac3f61f8000052461fd83fb08ef80c4b48c5065184a92878809d74e1000288840fc207ea841fc40fe208e98479ae7c26312d33941949b07f60fdf01896918a0ca4987eb03f5823a5308f027560fec1f987eb03f5823c84fde094411e208e108e108e75c27f737a75561fb0fcc3fb07f611ce52ab6d52587ec3f74e100029261fd83fb08ea2955b6e8207e103f040fc101fa0aa8d82587ec3f30fd607eb0472462aa3619d107e20fc9420fc207e1047e57352534c3f61f800009e261fd83fb08ef80c4b498a0c9d0ba4b296a0fc41f800009a3a107f103f8823800009b09ce58a4270fd87e187f60fec23be0312d26283264346282a909d081f840fc107f103f8823bcaa5a6ac1fd83f187eb03f5823b952a909411c208e0208e08238ba7952b16f4c6f2e38a47a4848000000109211f0f4b52729ae276fcd6bf086cb90a5292c556b240a44eea472c6140a140a89433104d2f1928a3d29898602aa65086941b58f7200019141dce6dadf28dce2f5896154e2e8e90e94
        else
          if i < 7 then
            0x690df88e8df86ee0fd88e3047307ec3787a5b0cc6f0e28d1c50fc8ff87ee11c184761fca1cf92c263f0714342475211c85f340a427213882f106e20fd303421b90bc85e20dc41f8847788007cb00ae70690dc85e308ec3f7c14608e60fd86ec2f4c3486e42fc85308ec3f1823b0dd85e78d106e20dc21bc8b20de41fc847788007c500be6988ec47000009b82c47b08e0006b98024ae3ea2b11d88e000013507588eb04700035c40100000a62677a9b0fc87e10fd20fe423a7021001330766cece1a0983f107e083f040fc208e98080098830877d526867560fec1f800004f8496c1fec0fcbfbaeac23d84728080014c6c23ec11f5d2efe3513b047d82389023eec11fb023c129fe3533e8693518302920d7128b06830a4a1494ff1aa9d6c11f608e58476c08e938bb51287e43f087e907f211cd9a4738bb53307e20fc107e081f8411c83c7ea95daa9d107e20fc20fc103f08239c573e929a20fc41ff2841fa207f1047000009a82e35a5aa0200052869384000a50c8400095821ad400356401594d2904c83f907ed907f903f2a529a7f48ce411f208e908ee5346e3a4a611c423e8211e208e15a594d3fcf553103f881f920fc901f9204759412cff3d5cd81fac0fc307e180fc3023d959cdfe7ab9d907f20fd20ff207e1d28e904a423c8476c847908e365ba51e26f4e411f208e908f211c815ba51e26fcec83f907e907f903f10dd2d36423c8472423e411c746a36904ac1fd83fd30fd607eb0475d751b4866423c8471211e4239474aaab42785c23a20dc86f20fc86f4b20de41fc8477880078f00be34c4700001261623b11ec238001a7a008ce88a6887e43f908e43f483f908e9410800910ab273744d41f883f0823883f040fc208e9010012c61250000a4c26f6d1013a107e20fc208e20fc103f0823a404004918436cb704a0fe908ba6fbe000a7080220fe208e20fd103f8823a404004a6336d96e19d107e20fc208e20fc103f082386fa4a3641fa41fc83fc81fa94f4e969a20fc41fc411c41fa207f10476accd2a412d908e908f2290e6189cd9ade96757e567806423e411e4520c535bd2c8a3cacf00a517b34a90cc847908e908ec811c816f6695229d484748474847c82389d96c6d2194847484748476408e3eacb636914e883f107f1047107e881fc411d6966d449a0208e20fd53847a1bd847e1b9474b10339ae5047507e708f43700000a4d847e1bb446488809cd0474423d11c20fe86ee1fd0bcc1bf0bca3a4c419cd7288e91c8fd1bb1fa2fa3b0fd86f8be263240178270c928e90fc86e311cc23983f61b992debd0d21f90dc623dc29847307ec3740dd36acc8d107e20fc21be8b20de41fc847788007ce02d086e9b56a4d0095a80068a80294c21ba6d5b94a103f8c8c000159d907e103775208001521b08e1811ec1b9049043e9b1604611f488e20fc0c23b0fccc12410cb7362c18c11c908e103f00000a48000126811823885f4843e9b160c74207f193000050849641f840dec23d83729043e9de96045211c88e447d10fd20fe423a7021001310559ad52087d362c08c11c4238847083f040fc208e9808009f0a1154821dca6c58318238847108e083f040fc208e9808009d0c1ea904369ed8b063a211c88e20fc6a308ec3f8d482196e77a5831423e911c41f800000a22308ec3fab2410cb73bd2c28cb60e2ea94e56700000006351c249c6bd4cd0dcced14246c24cb640000ef02ef3392e0baf3150ecce6e8bad8f11f54697543395eee3f1951b31379c4e0864c48001574d6aef1978dbf31f7b7b958f8f2d590e92
          else
            0x1bc37106ed06e1811ec1b9eea342c56a001bfe00aeea6aa4bc3f107ea1f88b611ec1fb9b88a8c8e85318560292000014c787e20fdd194ce8533956029343f8c8e8531856029c3611ec1fb5d6f13755707f20fca0fe95608eb03f60fc4d52787e20fca1fc6474298c2b01461b08f60fd8d28f8809d74e1000288b83f907ea941fac11d607ec6ea9ae8ca674299cab0149707f20fe323a14c61580a4941fac11d607ed6b6a809d383f907e507eb047581fe6e7b4097823c411cd04714cf94d676a14c8bbbf7829d1002d811d2f6e73c1da755e1f883f50fd611ec1fb9e99d3549707f20fdd384000a4941f9608eb03f7bd33a04eb83f907e507e5823ac0fdc94ce812f07e103f683fb08fb03f79494df8769de1f883f50fc96c23d83f9652535c3f107ea1fc64742998560278d847b07f179e52d6b83f907e507e0000268ac11d607ed39e2909e11e4238508e308e479e3ac2c253e77c1f840ff41fec0ff7352d35c3f107ea1fd847b07e6cdb35212e0fe41f941f9608eb03f69db66a4675c3fe1ba847e1bf8476a001bae00c527925d6a41ad08e8bc89d13d0be86f43fa23a57249e95ac088690df88e8df1bf0fd88e1829847307ec373316f5c927a56b0a234e1441bf847a1bb837000024080d8470c08f60dca5cae54893e6ec091367000026502437e23a37c6fc3f623800012f81a5308e60fd86eb2972b95224f9bb02c52a500002b33040025d03a42fe1fa2fc5fc3761faa3047307ec376179f92972b95224f9bb03467282001308121bf11d1bf0ddc1fb11c00004c2059241000a108c11cc1fb0de3c91ab95ca9127cdd81e3a43f00000a1828ff87ee11d63241ae16818a182000027e0aa308ec3f9bf92972b95224f9701630fc00002820a3fe1fb84758c906b85a062820800009e82184761fbdf92972b95224f9701a30fe8800014e147fc3f708f458c906b95a0629c34800013b04611d87f38f2522a572a449f2e0347559214c05602530242fe1fa2fc5fc3761f928c11d86ec2f194b95ca91226ec091510a6015809b82437e23a37e1bb83fa214c056025102c47a40000524608e60fd86f3af622dd9a14c02b01350441bf847a1bf837781fd847581fd83780530884a7482001330442fe1fa2fc5fc3761f8c11cc1fb0dd85ec1ec12c0e894e883f5687fe0fde08eb1920d70b40c511255823d83f9e4c4b58941fca67429982b0149a1ff83f7823ca6b190f04298d76becc526533a14cc1580a62b047b07f27ed312d667687e8fe88eda377437a1fd11ce2a8ce2b1283f21f88476c86ec41b883f108e6f7d519c5667441fab43ff07ef0472c11ec1fafcb692d66507e0000149a1ff83f7823ac64835c2d031492c11ec1fd1e5b496b33b20fd41f8e0477847f08e0c08eb03f9465b44465a208ed0477c08ef0477c3f7823c1ae40c36b4016c08ed5a32da2253a437e23a37c6fc3f623800012b04c23983f61bac114d56408004a41217f0fd17e2fe1bb0ff94608e60fd86ec2f35b04d437e23a37e1bb83fa4000052588f4040024e08c11cc1fb0dcd50da0809dd485fc3f45f8bf86ec3f1823b0dd85e41d20809437e23a37e1bb83fd6238608e60fd86f39743a410330df88e8df86ee0fd88f440000a48c11cc1fb0de477437c9041ce90df88e8df86ee0fd88e1823983f61bf0e704103283fa1f9c11c608e30471ceb041033ba90fc8ff87ee11c308ec3f345aa8ac4a8890fc8ff87ee11da308ec3fa45aa8ac4d1d383db3d0014bc801907f01cd6f235d3d0314bc801507ef03f1c08eb74e0f6cf40052f20043023ac0fd8b8551599d083fa1f9c11c608e4bb55159943f23fe1fb8470c23b0ff1a5daa8ad4e90bf87e8bf17f0dd87e304761bb0bc8994690bf87e8bf17f0dd87e60fd86ec2f21ef13093486fc4746fc37707ec47d4608e60fd86f387c7bc4c65a437e23a37e1bb83f623800005111823983f61bc6af8f78994c3f23fe1fb8470308ec3f9cca7be3de2673ba8837f08f437f06ef03fb08eb03fb06f0f8e0da265283f50ffc1fbc11dab047b07f39d5f1c1b44ce61bf11d1bf0ddc1fb11c3047307ec3764677f385a09808dc9525a2e8053b000063259ee847b5ba71e075709c544773e1a94f2933b170e47650a899ae88ccbe9b34944de0f3276b38da1554726922dc503715ad573a85552ce539cd0687bb9a4f88c4cac5948a58a596f2e94
      else
        if i < 9 then
          0x35c3f107e228608e2e85021235c3f107e000025c2b047465d0a0464d108e211c86e437107e4375441b883f108e4b05c597428129711f88f8df1bf0ff1bbe0312d2314194c786fc3fe23be0312d231419497b538b2e850273bc47e23e37c6fc3fc6ef80c4b48c506511e1bf0ff88e7ae2cf708a04e58fd8ff88f8ff87fc47172b459d82281011d108e1047106e20dc41f8837081b840fc423bc59591f9431d31511f423d0dd437a1fd0df41be83fa239a5165647e50c75475c37106ed06f60dcba76704646b1b90dd437307ec3756dd3a0ca09c9a43f107e43721b90fc86ea8837107e211c960d8b6e9f9413963fe1fe37c6f8ff1bbe0312d2314194c786fc3fe23be0312d231419497b9d16fa7ca0808ee3fe1fe37c6f8ff1bbe0312d23141944786fc3fe239ed16f60be50404591f88f8fd8ff23e3fe1ff11c5d2516f60be5040c7441f840fc41b8837107e20dc206e103f58b6b23f2820228470823883f083f108e20fc207e10470e4e8b6b23f282063b8dd1b8c4745e611cc1fb0dccbad43486e508e8bd21685f437a1fd11cdeb5e8d21be3746e311c614c23983f61ba37e9589344100020140252b5000d2d8014a5bf4acca335000056441fef0fe87e00001461000013f04608e33d2dfa56a7a904000ac90fd8fd1feb5184761fae27a5b2f12b735106ee1bd0df6c2386047b06e230d2dae20581183fe1fd0fc583f830d2daee645831a4e517b7aa002819800c83f707ea0fdd39468f6f740050330012e728bdbd500140cc0043023ac0fdce4ff6b8816047633a0000a508837a5e1bd0dec23d8371a5bfded6a5c3fc7ef9120002b38ff47047c6fc37e1ff11d55a374b7fbdadcf83fe1ff0fc3811f1b9c1bb83f708fa9b4b7928e96047c1ff0fdf22400056787fa3c08fc37f06fe0fded2dc4d3a5811d07f43fda1f85023a372837507ea11d6d2de6ed3a583181f883f107e2408e4374837907f211cf7d5ef3769d2c28e90ff1fa3f1a8c23b0fe3e96c9d5ed6e50ff71fa3f000001444611d87ef30c52aa0e0808c47c8e91c14724a4918a55404a689b8d2329bdbd5001407c00641fb83f507e06047581fd5dca5541c101168837e1bd0dd611c3023d83711730f0464a4e4fc8800a740882000423014e4f9100135405a80068e4009322e61e094b71b90dca1bdc29847307ec374c683456a001a3500299b1930000504111787e20fc00004ec100002530230471e22b55c7e43f50fe94000029c2308ec3f7317e26ee3f21fa87e8c980002942308ec3f739e3e2027a684000ace3f21fea87e4a184761fb2edaa0274d786e20dda0dc3023d83715db9ed06771f90fe87e0c23b0fe82bb73da14f83f081f9d03fd81fe04d25b9ed0e71f90fca1fc64c000149184761fc59744f813aab1f90fd43f25184761fb9e99d354963f21fba7080014950fc00002988c23b0fe8f4ce9bac7e43f50fd5308ec3f72533a04b66389ca4a67419a3e2b6d540053fa005f15b4aa0029fd002e0fe41fb9f19adb5d0014fe801340fc3023ac0ff5f1ba04b40ca36a4a68000004c85f0189693141932139252d43f21f9208e437d21790bc41b883f108eac165247b599c7f8fc7047c6ef80c4b4862832b38bf17f0df87fc473d6524ffdad4c1f883f4411c41b882f105e1037081fb4ac9783dd6e77423e84750fd2352d3443f21fa411c86e4a20dc41f8847414a47484a1f90ff4902390dc0000298c837907f211ca7948e919847108e041f8837106e103f08239b389e3028fdadcd847b08e30fd86ec37581fac11d3778c04183b2c18eb1fe3f1c11f1bb17e2fe1bf0ff88e7a92371fb5a9647c8e31fe37c6fc3fe238bca491b97badcd246ecf25444cb0000c07a62c79d08966af4ce7a63481d4a35d2fe5dd0c8e46351529d3a5d952ce58b2968b941480009e7cd887f26b46bf93999880737591748b0378ea8c27402cdbaad242615ca9542a1192e93
        else
          if i < 10 then
            0xd21bab8dd1bb5623d28c11cc1fb0ddcf685d10986ec6e8dcab11d94c1fb0ddc7b42e88cc37c6e8dcd6238c11cc1fb0ddc1562e88ce90dd5c6e8dd191d0a6185602b8b11c3047307ec3773dafcba2330dd8dd1ba323a14c30ac05516238c1fb0ddc9b5f9744a61be3746e311c3047307ec376055fe5d12983770de86eb08e1811ec1b96ed4ba233a437571ba37659080012640588e228c11cc1fb0dd91a1b800005271ba3700000a10c8400092e02c89080052588e000014e11823983f61bd23d21be3746fa988f4a3047307ec378aa2a0dc000028c3c37a1bed847b06e32ea9b0ff1fa3f00c23b0fe305810984e883f70fe87e583f49e2a1bb2221000ace3746f2100024680eb11c0000288983f61bbc99e6c1b80000525c37a1bd847b06e24832c04e8837644840028c3c37a1beacb611d607f60dde08a83fde1fd0fd404000a22950600090e02b047b07ec8bf04d81ff83fd07e0d811f607f00ba0404e840fde0ff41f9b03f63609a8239e11f4238b08e48246da09b3a437571ba37188e611cc1fb0dd09826a1fe3f47e0308ec3f9724482027486f8dd1b8c470c11cc1fb0de92bd204a1fe3f47e0a3b0fd733137083d93a23b2100025702010ad40035a2005538169aa90dc86e4a21bd28837107e211e45730ff938232f80c4b48c5065271be3700000a62e7c26312d339419496377c0625a4628328e0f0df87fc477c0625a4628328c3471ff270467486e437086e4b20de41fa8ac18ff938252c6f8dcc6ef80c4b48c50650c1e1bf0ff88ef80c4b48c506531734a18ff938273a106e20dc21bab20de41fc84761d94a9c12970df86e637706ee0fdc23be0312d231419496a47652a704e755c6f8dc958ddf01896918a0ca50f0df87fc473987fdfce094a938df1b8000053174e1000292c6ef80c4b48c506518786fc3fe23a8c1da5bb8df1b98ddf01896918a0ca10b837707e61472904a0dc41b8106f20de41faca28e5219d70df86e637706ee0fdc239614b4825c3fe1f8e1ff83ff08e0e2b852d219d50de86e50df41be84722eb2d74d0800159106e20df420dc206e103f48571904c0fc207e107f103f0e1045590ce90dc86e482390dc9441b883f108e22c15494d637c6e3823e377c0625a4c5064f8786fc3fe23be0312d26283278bda594b50dc86fa2408e4370000134641bc83f908e00002742b396290983f107e041f840fc208e0de7952a919dc6f8dc7047c6ef80c4b498a0c990f0df87fc473ebf52d371fe3f18ff87fc4717069fd212837106fa4408e20de41bc83f4acd3fa46787fc3f1c3ff07fe11ca69d2ff48ce8837106e4408e20dc206e103f8bd4b4da1bd0dca1be837d08e5b2fa42507e20fc083f081f8411c3875b2f06729d217a2fa1ba2fb1685f437a1fd11ce28168d107ee1fd0fc450c11c41ec281193441fb87f43f000009f0ac11d1d07b0a04a5447a23ea37551bd0fd1bd0de87f44793c88009283aad73741ec28139d08fa11d1bea37507e8dca0dd41fa84793c88009182aacd158760a0404611c42390dc86e20fc86e106e20fc423c808009082f9120002b2f89ba198e140808e847d08fb437a1be83fa1be837d07f27910012e149ba1488940808c11c208e20df486f20fc86e906f20fe423b4d1585222502063c47f08f8df1be3fc6e706ee0ff23b98f1b19005e50c0d48e883770de86eb08f60dc41ecece0949a43763746e623b0dcdf07b3b382729d0e67370c18159d21be3746e311c308e60fd86f129be1d8e9c101186f8dd1b8c470608e60fd86ec5493f0ec74e0818cfc2f12a7ce54a00013881443496e8a3fabe2c82409a8a2d74229e6f0ea5f359fcd0843ca014b92453fd24c16648000f5a7727b75659c6893f7c97cba6a867387f35a05187246b85d50b6c3197c7a3ab71432e93
          else
            0x6a1f21390bc86e4478b86001a87e8f3797c9e3e1800dc6e447c6fc47e2396006e3f44ec4761fe37c5f89d0f803588f1300ac3f21fd847e239601a623911d88ed400362200788e69c06a88e8bd13a2721790dc87e447930156b81a6e02b847c5f89c0003e4401c4fc2fe1bf11c32941b8bd178c23b0fd13ab028c11cc1fb0dd85ea3f2b43717a2fbc14c23b0fd138c11d86ec2f3bcf94123485e42f284745f70b42fa1bd0fe88e6ede7ca19352100025580a0800102f004315a8006c1400acaede7ca2941fb2221000acf0fe87e0000141074608e36caede7ca39d9fb3f67ecf00000000000000000000000000000000000000000000000000000000000000000000000000000000000bc9aa2d2d2ed15514f39417f6f0b6b
  else 0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let page := rowDataPage (i/4)
  let slot := i%4
  let sizeWidth := page % 256
  let offWidth := (page >>> 8) % 32
  let sizes := page >>> 13
  let offsets := sizes >>> (sizeWidth*4)
  let first := (offsets >>> (offWidth*slot)) % 2^offWidth
  let next := (offsets >>> (offWidth*(slot+1))) % 2^offWidth
  let body := offsets >>> (offWidth*5)
  ((sizes >>> (sizeWidth*slot)) % 2^sizeWidth, (body >>> first) % 2^(next-first))

/-- Add the earlier length fields in parallel. Pairing adjacent lanes leaves
at least four carry bits for the sum across all sixteen row lengths. -/
private def indexedRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let w := block.1 % 16
  let sizes := block.1 >>> 4
  let unit := 1 <<< w
  let double := unit*unit
  let copies := ((1 <<< (16*w))-1)/(double-1)
  let filter := (unit-1)*copies
  let sizesBefore := sizes % 2^(w*target)
  let pairs := (sizesBefore &&& filter) + ((sizesBefore >>> w) &&& filter)
  let offset := ((pairs*copies) >>> (14*w)) % double
  let count := (sizes >>> (w*target)) % unit
  (block.2 >>> offset) % 2^count

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def basePage (i : ℕ) : ℕ :=
  if i < 2 then
    if i < 1 then
      0x28251e9c9a14d2100ecd6964615c9a1754e864a1dc9a14c9a4a1dc9a18d4c9a521dc9a14d20d49a8649edd1a14d009a49edd1a14d009a8251edd1a14d2100d49a8a2e09c5995cf28a2e2a09c5995cf29a2e09c5995cf28a2a09c5995d44f29645edd5995cf0d69a51edd5995cf0d49a9a3dedd5995d20f0d49a9645e9d5995cf0d605ddc1a58969492d04e8c8ac8c6c4820000000000000000000000000000200010008030502084448
    else
      0x1e9cad2864952864902965100d7777777777776dd1000000000000000080802000010200010008030502084444
  else 0

private def base (i : ℕ) : ℕ :=
  let page := basePage (i/16)
  let slot := i%16
  let width := page % 32
  let center := (page >>> 5) % 0x2000000000000000000000000000000000000000000000
  let offsets := page >>> 186
  let first := (offsets >>> (width*slot)) % 2^width
  let past := (offsets >>> (width*(slot+1))) % 2^width
  let changes := offsets >>> (width*17)
  Nat.xor center (explicitChanges (past-first) (changes >>> (8*first)))

/-- Restore the increasing eight-bit edge labels of one row. The quotient
counts complete intervals and the following low bits select the position. -/
private def restoreLabels (width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bits => bits
  | count+1, first, bits =>
      let quotient := leadingZeroBits 211 bits
      let low := bits >>> (quotient+1)
      let label := first + (quotient <<< width) + low % 2^width
      label ||| (restoreLabels width count (label+1) (low >>> width) <<< 8)

private def restoreWord (bits : ℕ) : ℕ :=
  let gap := leadingZeroBits 22 bits
  let part := bits >>> (gap+1)
  let width := leadingZeroBits 64 part
  let count := (variableField part).1
  let prefixSize := gap + 2*width + 2
  let labelWidth := (0x36db72496dbb0 >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (restoreWord (indexedRowWord block (i%16)))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 8 k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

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

private abbrev Good (i : ℕ) := pairedRow db mask 8 21 i (rowActions i) = true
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

private theorem eightPages {a : ℕ}
    (h0 : Segment a 128)
    (h1 : Segment (a+128) 128)
    (h2 : Segment (a+256) 128)
    (h3 : Segment (a+384) 128)
    (h4 : Segment (a+512) 128)
    (h5 : Segment (a+640) 128)
    (h6 : Segment (a+768) 128)
    (h7 : Segment (a+896) 128)
    : Segment a 1024 :=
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
private theorem page5 : Segment 640 13 :=
  by decide +kernel

private theorem allRows (i : Fin 653) : guardedRowValid db guard 21 i = true := by
  apply maskedRow_sound db mask witness encoded 8 21 i
  apply pairedRow_sound db mask witness 8 21 i (rowActions i) rfl (fun _ => rfl)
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

private def rowDataPage (i : ℕ) : ℕ :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        0x6ac13d86eb03f5823ac13dc800385017c1bb0475823ec0fca16608e20be30278603f181b961bb04f5827b60479827883788800223031813d3023ac0fcd18d6c09e5813c5808e9813e41bc4400110814602783011c301fc66c83f907e10377c06000298ea20fcc5213882f106e20fc42396908f211c207ef8060002b3afa0c000511108e42f106e20fc423884fa00800504164e42c411e208e080fdf418000a4c84783a8f8e000568485f20de41fc847909f401000a70ce6e46eb4c7614927c67077f8785285a63b0a49be3283bfc3c2943d813cb07fb047d827b0a47c1c3a0614a16af6735698ec2924f8ce0eff0f0a30b4c7614937c65077f8785186d809fa583f6c08ed813d8523e0e1d030a3080000288b6739ec9c28ce907ab4fc74c0cdc28ca907ab4fc74c081013cce136907ab47c74c08207e0811c1027b85483d4a1e3a6044f9d0ee628ce8b013c5809eec0470c09e60dc301f860470c09ecf6e7a8823c411c101fc847d217c837907f211e427ae73db9939027b204fe408ec827c837c81fe411c00039a04f39edd5cd7a9d8823c411c101fbe03000144550823882f081b840fc209e698a8827c413c10239f418000a48413c41b840fc208e104fa098a5031c902f8ca4cdd8409f0813c0808e88278837881fc411e209f1d533529b00002b3b8c04f2413c607f1813c609e335d5309d020278081f820470409e36cd9e754c661fb308ec3f21bb0dd90bc608e60fcc1bb0bcb433679ddd53118476c1fb0fd86e60fc84e3047181f9837617b5650db08ec47581f9847217a8a304f18238c0fcc1bb7c9c82b1236c27b13d608e309e4370609e3047307e8893905624d097b027d604f36023e604f081bb3011d301fa5ede49c82b52db08ec47581f80000531308e42f000025c2304f18238c0fcc1bb65dede49c82b73613d89eb047184f21be8304f1823983f6cbbd939056a6c27b13d608e613c86ed3a2495c67c57014918278c11cc1fbe5ded0c9c82b0d88ed84f627ac11c613c86e18278c11cc1febdbc95939056e5f00c0005677609e20fc30279d0bdbc959390561187e43f21b90bd85241ee0e818566423c837d213909c4178837107e211cf42f6f2564e41bd595501c76304f182388c04f08278c0fc607f1813c609e1a17b792b2720deacaa988123bf04fb8279e047d82788376c08eb03ff06eb27211eac5f48df08ee11de07f611c85f304f581fb837e17bd55349c847ab17889af09ee13de08f613c86e613d608ee0ff86e78bca698938f867773605e56452f14f1784f709ef047b09e437184f5823b83fe1bd22f29a624e3e19ddcd81795914bc53c74607e211e30278c06884f107e427105e20dc41f8847581a20de3027f8bb03f860278603f181b9c1a20ff608f0200086828c04f4c08eb03f768050dd827b6047e5d827d837d81fec11d4028d0847907e108e00004a8485e20dc41f8847109e494b01a68427c847084f10dc41f8847109e0e2ea96009484f4823b604f481fef604781000414103009e0c0470c07eba3754b00cc827e411d9027c84f10de41fc847909e6be8dd52c34053a4823e40fd9023c847217c837907f211e427cd1baaea58680e6204fc408e8813e209e20de207f10478827be8e6dd5752c3403018e8411e207e082390be41bc83f908f201d7468413e208e0827841b840fc208e104f1354403a926c413d1023a209e106f103f8823c413daf6a201d594204f4409f8811c101fe8b011e040010c40c02783011c301fcd0bda88075a60fc87e43769cd18386c1815945ec47dc6e89cc23b0fd86f8bf13a685ed443403aa31798c13c211d304f709f43f9827d84fe1f9685ed443403aaca317a8e90bc608f60dc30238c0fcc1bb0bcab283486e304fb07e4a1813c30238c0fcc1bb6c1ab68690dc609ead83f00004710c09e1811c607e60dec1ab689c00009909290fda741a495c22eed7813215847030278c11cc1fa2d4c1ab126a43f2c238604f1823983f3485835624688378c09fb03f86027a603f581bd837f56243441fec11c8c04f4c08eb03f75837f56246d84fb08f60ff5d823d837b06fb03fd823a5541ab2aa0526888e43f21b841f800009a242f2178837107e211c42791adeaa0d595503944f22390fc211c43721b883f108e44f0799b6f5506acaa802863a211c41f8837040fc85e42f906f20fe423b5541baab2aa0726884f108e20fc10470837106e103f0823884f12aeaaa0dd559550050c509e211c41f8208e106e20dc207e1047109ea55d5541baab2aa00a18e5991ef2e54628000086523159acb8cca2c180cc2dd66cd66401572a94135134c2553220eb381ae943427cb05a730e8490cec844ca117298742d996d746291512f58fb310a9f59be5009543af1e0ce63399bd2e94
      else
        0xd217e2f45f1813ec1f8c11cc1fb0dd85ea09edc9ad9995511d01443441bf0de86fb047181fd8373312704f6e4d6cccaa88e8122341047f08fa11f608eaa686624e09edc9ad9995511d0344d10df1ba37311c94609e611cc1fb0de4d715343312704f6e4d6cccaa881a2d21be3746e6238000053118279847307ec376cfb8a9a19893827b726b66655440f187f8fd1f989faa7984761fca73ee2aaa686624e09edc9ad99955100506183fe1fd0fec27984f5823d83f9cfc5b8aaa9a19893827b726b6665544014287441bf0de86f611d607f60ddae2a686624e3e09edc9ad99955103c507fc3fa1fd84fd309eb047b07f48cfb8a9a198938f827b726b666540140860ff87f43fb09e613d608f60fcf79f71534131271f04f6e4d6ccca802810eb0fc84f482984f308e60fd86ec2f6b17a80d61f8000e9c0484e613cc1fb0dd85e85ea06b0dd86f611f61585f60dec1fd84f02f506b0fd87f613d86f60fec23d84f8080043204b25ea1ac3f61fac13d86eb03f5823ac13e020010b8192f51bc3fc7f8dfc561fa27309e611cc1fb0df17e275cd5788f91f1f92b11d17f2cdc180027a0984f308e60ff1be2f6bdb2b88f91dc1fba7080014c40000292c4745ee9c20005286608002760984f308e60fd86f8bdb7996dbbc47c8f8fd5311d17b2cdc18002720984f308e60ff1be2f7b9b6d711f23b83f74e1000292623a2f74e100028433040013704c279847307ec37c5f599736c4ef11f23b83f311d17ba7080014c66080026a0984f308e60fd86f8bdd76cefae23e47707fa623a2f74e1000288cc10004cc1309e611cc1fb0df17de8db3b93c4fc9ee11cc4f46e53cc23b0ff1ba2b46e6d9dc529dd7c23b847f07f611c85f37060009f0cc11d607e60df85ed6cc7ae23e47707fa0000144588e8be608002742613cc23983f61be2f6ce65b3193e13dc27bc11cb09e437184f5823b83fe1ba2b32ead98c529de23e47707ea988e8bcc279847307ec37c5f3736cc64b89f93dc23989e8dca7984761fe377ce8dcdb318a53bc47c8f8fcc4745e613cc23983fc6f8bdaeae6d98d9713f27b847313d1b94f308ec3fc6f38cdbab9b66314e7788f91f1f92b11d1788a613cc23983fc6f8bdeeb2a6b88f91f1fb9e84ada3ac027c2c4745ee7a12b68eb009e2613cc23983fc6f8bdd172b3ae23e47c7fa0000268b11d17800009d0984f308e60ff1be2f7cdb998927d7b55452f51e27e4f708e627a3729e611d87f8dd139b733124faf6eeaa8a5e2923bc47c8f8fdcf4256d1d601321623a2f184f308e60ff1be2f73cc493ebdb42aa297989bc4fc9ee11cc4f46e184f308ec3fc6edaba98927d7b6855452f51711f23e3fd623a2f308e60ff1be2f6d1ba98927d7b6855452f71e27e4f708e627a3729e611d87f8de91753124faf6eed0aa8a5e2923be11dc23f83f5847217cc13d607e60df85eb3124faf6c6aa8a5e626f847708fe0fec2390be608eb03f306fc2f5b898927d7b6355452f51784f709ef047584f21b8c27ac11dc1ff0dd1399713124faf6c6aa8a5e2923a304718238c0fc423c604f05955d06884f21790bc41f909c4178837107e211c96557424e180025242f1823ed8370c09e1811c607e60dd85e6b2a34423f28604f0c09e1813e1809e1813c31a18278c13c609f1813c000095091aa67f4d084f10dc86e437106e20fc423884f558f77533e4a427886e43721bd2780001430641bc83f908f213c0000292f9f77533ece8209e20dc41b8837081b840fc209ef77533f18ca8524d9820614e1db07f60fec1fec0ff608e59f77533f194d2132499a20614a1d823ec11f608fd813db3eeea6967e339d0827c604f8c09f1813f3f28d2413c86e43721b8837107e211c427d2b33f29a2409e43721b90df5906f20fe423c84f000013616bc7ed680000511b07f60fec1fec0ff608e59f78fc4f11f88fc470409ef0477cfbca57e2fa74107e20fc41f8207e1047109e24de4a0a1283f107e20fc103f0823884f526f250509d0837106e20dc206e103f0827e8c7ed3420fc41f883f081f8411c209e97bc8c7e25a107e20fc41fc40fe208f104f3e8de463f3308e211c42391023b68dede463f2373b611c905617d837b07f613c2caaa2a032036c27b0dec1fd847b09ee4001c38097b32f2caaa2a0720603b1c8abca4a40000da622e9e90c763e9b2f377a3d1a88532a1432da9cb5a40f77daa5a8f360ac952ae58aae373146dc51accf6db69c0f23b285788544a99cf20001437f7ec12f7528fb1d08fd1b20f1176f0e94
    else
      if i < 3 then
        0x1b20ff95c1fa83f5827c440011e810602786047581fc5acc2612a11f5423e83f2b44745f437a1fd11e89f37050009c83ab173ed661319d0472823d40fdaa11c8bd41ba83f508ea13e6e0a001370555cfb9b5984ca6423c847081f8423885e20dc41f8847109f3020013505d342000565d39f6b30ee994e823eb411fa07ed08f42fd06fa0ff423cdc14002660a67dacc2f2653104788238203f6c84710be41bc83f908f213df3ee6d66179339f0473823dc0fce11d8bf17b837707ee11dc27ae7dd5cdacc2f262018e90bda734a30720c0a62611f17a2fd587e3047307ec3761795aa66a1beb4e6a460e4181446609f8dd1bb11e804001444609e3047307ec376ce4daa6130dda735230720c0a4e3746e623d00800292304f1823983f61bce864daa633a211ce23d11e3027c604f18278daaca612837d4c09fc37a1bd84706027ac0fec1b9625aaca63320fce0fd41fac13c3023ac0fee25ad32ca653b4ae0fe41fb40fe2200088c083013c3023ac0fe2614d908f211c207e108ea90bc85e20dc41f8847109f39500009d82f6bc984025a08ed047e81fce4e78c4c55d40c9c820000149d08f42fa17e837d07fa13dcf1898a06a065714ccbc9840675c23b847f07ee23ce4e78c4c55d40c9b838bf17f0df87fc47e279cd7930ce80cac11d608fb03f5847d617b0bec1bd83fb09e19b7930ce814f09ee13fc239c4fc6f8df87fc47c9e32b36f2611500539d908e103f88238847252178837107e211c42788af5cd3847f07ef047e23b9e31314350327c38bf86fc3fe23f13dcf1898a1a8193c5cd72a9047c81fb2047d908e000026890be41bc83f908f213c00004e85736e76209e0811e209e08278837106e103f0823884f0739b72faee8029ceb847f07ef047e23b9e31314350326438bf86fc3fe23f13ceacea6b84ff08ef04f713f1bf0ff88fc4f19174cfa88238203f8408fa1047217c837907f211d346e99c9f027de0475e0279e09fc37781fbc11de09e6d1ba7767676208e080fe208e1047105e20bc206e103f0823b3eaf20126b411fa07ed0476847a17d0bf41be83fd09e972fabc80ca209e0811e209e08278837106e103f0823884f0e32ae5f57900539d308f8bd17b0fd138c11cc1fb0dd85e6ac99a1a613f1ba3762390bf4518278c11cc1fb0ddb1312720ac9948d309f8dd1b98ac47217800012b04609e3047307ec3787d53486e437217884fd06fad0be86f43fa23d13caf1f7503f000004f877c1fe83fd827b6047d81f9e45e3e9308e0c13f88f4471823c604f18278e45e42beab2073a0c13d5e23884718278de3ea612e27884fd09f410000a4d84f3c625e3ea633a000009e3e0fc207fd03f6c08fb03f578fcfa98cb4b09fe13c209fa13d72ef1f9f5311b9b823e411ea08f5811fe765de3f3ea62308eb1fa3f313c86e304f308ec3f37957dd358fd1f989e4370c13cc23b0fdef655f4943f21f90dc85e213ca06fb42fa1bd0fe88f44f2d0bd957d6709e18ed824181299827b20a0010e135d0bd957d4ca76609fc3721bd847105f1813d607f60de23df746f0fc87f613c41b93027ac11ec1fc223df74ca38540029220fe41b882f109fa0df685f437a1fd11e89e77b1efa8cca82000149584fde238847a23d84f3bd8f4c4665af07e103fd07f613f608fb03f5bd8f7e4c4614e5c3f107f43f313ec23d83f9c65c7bf26230a73b43fd09e89e85f437a1fd11e89e6ac8fa0d108fc47a23c8a30478c09e304ac8e486884fe27d13c609f1100045c1b09e58938e825647a468609e42fc5e8bd96c1f8c11cc1fb0dd85e5271d04ac8f49a10df1ba37b08f3040013210c09e3047307ec376cdb49c7412b23f286f8dd1bed8479820009e21813c608e60fd86f3a36d271d04ac8e230ff1fa3f584fd0c13cc23b0fe53a3716d271d04ac8e6307fc3fa1fec13cb047b07e5a38d716d271d04ac8ea3a106fc37a1bec11c1809e303fb06e3271d04b2ac8fc9a106fc37a1bec11c1809eb03fb06e567271d04b2ac8e22909ee13d427c440011c75609eb9767271d04b2ac8e63613f609ed5847b07f60ff608e99767271d1b04b2acaa8e812387f60fc30dd85ec2fb06f60fec27865d9c9c746c13aacab2aa048de450a7a9da5878000cd723ca1ede66b85b3097a225569456bceaf3045fadd59107335da893542d97eb96b25d8b200017d535150db1746fd13030f8359371fcd000013341291303597dbbb7695961735f91ad0e94
      else
        0x6a1f21390bc86e43f227c5c3001a87e9f3f9bcbe4f1f0c00dc6e44fc6fc3fe27f13cb006f13d89e437627d84fe1ff0dd300d21fa2744e42f21b90fc88e44f030158d80de1fe270001c0200e27e17f0df87fc4f0c0dc5e8bd87e89e305309e611cc1fb0dd85ed6c1b8bd17b0fc00021080a27309e60fd86ec2f4c34c239847e27913fe14c1fd11e609f613c71a213c85e42fa1fe8a89e85f437a1fd11e89e79a42f308f8bd17b2b0fc609e3047307ec376179daab04f108fa304f1827f11e88eac604f18278e4daecc13c209f304f9827f84fd09f1936b3e4e13c613cc27a609fb2040025502f8c9b55426609e104f9827cc13fc27e84f8c9b59f54674423aa304f1827f11e88f1813e30278c13c6d567584f309e9827cc13c00002932040024f02f8c4b559274209f304f9827f84fd09f16b3eb24b4e09f8df1bf0de53600005760786fc3fe23f13d572e85acfacb3c09f8df1bb8373837707ee11dc27eae85d5acfacd3847308e9823cc11e609e000048e07683a16b3ed8b34e8607e303f2603f4c07e9811c742d67db165179c11c608e182383011e3432ad67db1655514c74c23e2f21788b42f18278c11cc1fb0dd85e698a6984f309e613c9827eac90a0012f05b36c99ac13c00002888c13c609fc47108fb1813c609e3a16c984e13cc27984f2609e00001496485000958348b6544c276609f304f9827f84f0827c5b4fcf263286f213c86e437108fa20dc41f8847109eabd742da7d319c6ee13f1be37e23b9e313140d40cacf0df87fc47e279cba16d3ece994c1bc413c41b88370823840dc207e10474d0b69f5e4ca74c27984f2609f304f64850009082699e594c24d54609e304fe2388478c09f1813c609e37b3cb298cb09e613c4c09e9813c0000292c90a0012a18c4bd9e594ca79e313140d40caa2482790dc86e20df441b883f108e213f57a5ecfcf2ca652d1c13f1be37e1bb9e313141a81944786fc3fe23f13ce97b3f3cceb299cb1fe3f63fe1ff11f89e9c9cca714002ae0b2b36f67e79655530475104f106e20dc206e1037081f8411d2f67d7965329709f8df1bf0ddc37e1ff11f89e34ccbd9f5e594ce7485e42fa1fe84f44f42fa1bd0fe88f44f34751a211c609e304fe23d11c451823c604f1a347d34609e42fc5e8bf5b07e1813c608e60fd86ec2f2b1a34725611d611ec23d2000028e0b7608e59363468ecec13e423ec13f609ee11d423f604f2c9b1a35a47a744279c4fa27b6648002643613cb36346b28eca4278e13d427b664800278eac13e746c68d651e9b08f611f5611f608e7a3636146b2aa8e2386ec3730dec1bd83fb09e1a3636146eab2aa23a42fc5e8be3027d83f0c09e3047307ec37617951aa23926d8475847b08e4ad82395b51aa23b2d0411d57847d08fb0472cab6a35447a7609e0813f609fb04ff827f413e32f2ada8d511f9b09e106ee1bd0dd608e303fb06e5956d472aa94eb0dcc3761bac23d837b07f611d89e16d46ea1ccb86ee1bf0dde11dc1bb83f708f93df06da8dd43a9de27913ef05307f4479827d84f140506cc13f86e4370c16c23d0be30278c0fec1b941bea0121bc3f21fd84f106f11000441014c09eb047b07f099190837d40a46883f906e213e87fa2a27a17d0de87f447a2795548c841bea07249b8f9faa9e4fe00000000000000d4aabadf19192f2f1b314f13f0923194b56f1a3515d37253f276b5b10571cb63355579edd5a1574b332f7b2d14b313d0f3174eefd453b4344fb65a5a10e84
  else 0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let page := rowDataPage (i/4)
  let slot := i%4
  let sizeWidth := page % 256
  let offWidth := (page >>> 8) % 32
  let sizes := page >>> 13
  let offsets := sizes >>> (sizeWidth*4)
  let first := (offsets >>> (offWidth*slot)) % 2^offWidth
  let next := (offsets >>> (offWidth*(slot+1))) % 2^offWidth
  let body := offsets >>> (offWidth*5)
  ((sizes >>> (sizeWidth*slot)) % 2^sizeWidth, (body >>> first) % 2^(next-first))

/-- Add the earlier length fields in parallel. Pairing adjacent lanes leaves
at least four carry bits for the sum across all sixteen row lengths. -/
private def indexedRowWord (block : ℕ × ℕ) (target : ℕ) : ℕ :=
  let w := block.1 % 16
  let sizes := block.1 >>> 4
  let unit := 1 <<< w
  let double := unit*unit
  let copies := ((1 <<< (16*w))-1)/(double-1)
  let filter := (unit-1)*copies
  let sizesBefore := sizes % 2^(w*target)
  let pairs := (sizesBefore &&& filter) + ((sizesBefore >>> w) &&& filter)
  let offset := ((pairs*copies) >>> (14*w)) % double
  let count := (sizes >>> (w*target)) % unit
  (block.2 >>> offset) % 2^count

private def baseData : ℕ := 0x2001000400000410001000200080181404082111000000000008002000002080008001000400c0a020410888000080002020000400010400040208202006050102084440000400000800000000082000600041010030280810422200001000080000004020020001000200080181404082111000008000010000080100100080001800402c0a02041088a0000800000200800100000080400082020160501020844400000000100000000080001002000610100b02808104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (189*i)) % 0x200000000000000000000000000000000000000000000000

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (indexedRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 9 k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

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

private abbrev Good (i : ℕ) := pairedRow db mask 9 21 i (rowActions i) = true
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

private theorem eightPages {a : ℕ}
    (h0 : Segment a 128)
    (h1 : Segment (a+128) 128)
    (h2 : Segment (a+256) 128)
    (h3 : Segment (a+384) 128)
    (h4 : Segment (a+512) 128)
    (h5 : Segment (a+640) 128)
    (h6 : Segment (a+768) 128)
    (h7 : Segment (a+896) 128)
    : Segment a 1024 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment 0 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page1 : Segment 128 123 :=
  by decide +kernel

private theorem allRows (i : Fin 251) : guardedRowValid db guard 21 i = true := by
  apply maskedRow_sound db mask witness encoded 9 21 i
  apply pairedRow_sound db mask witness 9 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append page0 page1) i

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
  · exact W402.long_mark_distance G conn far cap floor ordinary
  have cases : G.dist a b = 6 ∨ G.dist a b = 7 ∨ G.dist a b = 8 ∨ G.dist a b = 9 := by omega
  rcases cases with eq|eq|eq|eq
  · exact Erdos64BoundedCycles.LocalDistance6.complete G conn eq cap floor ordinary atA atB near
  · exact Erdos64BoundedCycles.LocalDistance7.complete G conn eq cap floor ordinary atA atB near
  · exact Erdos64BoundedCycles.LocalDistance8.complete G conn eq cap floor ordinary atA atB near
  · exact Erdos64BoundedCycles.LocalDistance9.complete G conn eq cap floor ordinary atA atB near
