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

private def blockSizes : ℕ := 0x22bc8b8efea70000349a0c6ad814028cb875af578d253979da8f9000000004e99be277e86282591be20199c8be37e8000018a35ecc226954e81a0c182e12b595304cdf900008f6664119a62d5494248094543273d308e3b90000358984cb868449b7cf401fd2e8f47981ce4e90000139aa2860488e4ae35201e57ad1c81545e51900003e070a2e21acd87cef20184c66443954b687900002a984fc532612cd49b6ebae3f05621f8bc319000014bb4c0579112d9eee2a1d0c8873f2151c9a90000519a046681512c8a2336128965d831e548d990000191e5bb04321e48e97b91e8ae8e3aac09ec390000815f5c83a2190478722ea0462ca48994526590000503a6d47f1b2586a64198e18cdc702f546f7900006c5a11f65bb35de64e461584a5f3234ed56a900001f97ede3a51a395ac6208e87e3349a34603390c85e21cd521c9d3a84219c3d164c18214e3485aa0000388d8ce6e2f180bd4726beee4d95a0f90065900007fbb4bea16ea51c655190d47881614b96abb9b9c890bc640e46210044194451106a3589d30c79a000017c30ae7a19110c85b4b0d8810e3b8e0b23291e4dc2bce7334cd1ecc52ac761e66909431150c3a00003b4b88ade2da446c37840dc6a49250f0f086900000000e53644a7b87dd16ecca89c90edb9884b800006a8a8602c3e115b87816ba612e64b90512ab900003f8a8826931184882f4c364e23e27bc24e789000063a98a26f85204987e2a2fcf6c13d074c5a3900003dd091ee24408605683b98d76be1a0a4f89b900002515870972ea78847e602eda678b4154baf5900003c1e9faf11a43088e5188e462986e415d525900000000a879524f788a4f4b9749d9895fa8818b80000000038575b35c9a43d375e46e68d9684b181800007419475535810c84e370938e64827e34de8d9000000004ea243463ae415574765d8534039293d80000000048d67c436840647d5a7bd55b59b771a4800002cc2530d63040140c5640e92c394c9386645900005e940f4e01b9694acd1aa20749149cf0d63e91583322cbc078650a5ca9d41c0c02f148452604ba0000448a50ae67f51776261a14c5a9c189e4b29f90000000023f2dbc6296c332ee76633387499b7728000000008981387130963454321f3d2c222a4a6b80000200a86427168a06acf25ab6835187cbd9488900003d0cda704382b4fc653cb74783d1c0d446619000000005c883d332a40377c839597556839841d800000000244956714b71363e4a71573c705ead33800001d0d8a2565aae8f29b39ae57cbc5215e0f26900000000de663f7f506825cf22306d38386b4b298000013a214e6c571b05067c39854c936e149164090000000035bb5f9f99383a7c94846887bd29873a80000450d8ae9c4a14c7864198da04ab1e178ae5892c51a46d1d1eca235cd8428724015f858e6320f4a000050320caeda7addba7156b1572853a9bc8f0690000812c8d6ca789e0c8c91a90caef37c1cd48c890000311c4505f350844e26151ccbc2a976a2daf8900000000944197fa87995f6463405f966341aa6082546510138274e20c42f0a8380a4e626d2648a0ca0000d04a10b0b7ec1170841630182681a8dc966b9000000006766c2f7b47163946a916943a96d9a8d8000000007f622d3b412a613b587d89be675e5b598000000005c62332b3d8d47ac8ba9ba4e3059747c8000000004931241b2831cf58393252286c9f6f4680000362a0826f24944422d66699127956924f8cb9000000009cc0cb9a707164697671a381c46bd5998000074336eb0e1607d04ad2c184d657a69a0e6239000000004d9447b559252c58c18a85b3544e2c2580000110b51ea75a8ecb8b5990d1ce663b0c8463a900000000543e474cad485626b371606f708b734b8000000002332aeb473b866c275757d4b4a584a4a8000000002b3d5b4f4b463e34817f112425405f31800001d9c1769724b2953152893cb84027164e25f900002c961564c129c4c4eb98ef996c91aa3d3455900000000c1c982343d3a4b573836739ebc78b2648000000004b52b253124e4448583f7a776065636480000249309c5c218f952a46aaf662ed8d2fdc6a4900000000752f5e7a831e2f672d381d998cd75935800001ea1ce6371a0dc68321ff790c51558c9f346900001a91cba8920100623e1f112125823948beaf900000000515d572f333051523f3d1d30873d7355800000000862a45488471181e279a872ba41c69838000000000000895d41a597d4eef88963ce2dfdeb7000000005918718f3e75c22c9a568a5b6669212c800000000476e40683b3f3043323930321c2f88778000000005372459360945e43182062eb357a8ba980000000089896e557f877c2a364d4b516e862a37800000000694b66a33f976a434c704b2a7f41685c80000248e4683c1c184cc52371b0cc9e82b9662a990000632c61f5a74164fe722814d485842bd2cecd90000248c0522c38b5ac8b22f1386e4610880603b900005212cd47758879cd54420ec38a1439a914b7900002c0c8605577dd58c3e27464843a23a24c86790000200fdcf759c10d7c68200fa92881c0e0746b9000000004141b1f36de073db4d5458564d853c498000000004a4c42645f21b15bb66e6d7077704c728000000001c22265029b397624d75303b399e79bc80000000072569c7b33436f2d5856581167c23381800000000528a5f3a885441412f36353a3783486a800000000ad3a2f2c5a3086af6f916551a0fd8ca2800000000573e926d5c406567391b8929254cb475800000000c1c89dc07041744a728a49573c70471d800000000000057372367cedb71adc79ca217df3a7000000004860225c659f5f3e3d7437262621683c80000000070431c604f7a36493e543c9e603e4a318000000006567297bd88025a17a2590aba73c68638000000005e374c211e73b475be922e5e606e464c8000000008f263f474949667f3d78353a543e303b8000000007848a23e3c3b285248382038355637438000000005d1237204694c470447370725d888b41800000000803336755f64593a454e3b6e424d4e5980000000045507046637a832f5059a92b76265c7e80000000089685c383a2d61634a23272b5e32222a8000000004f5a73cd8785232f70322a2a40453a3e80000000036384b6d23334d8e382e3223733b1c38800000000ae799b789abda4ae73b25e525b5195dd800007d3c7114d5c43878352e8f6652fcebeba4d69000032c2ce24a42320502786faa326f549755065949c440fc7f3de15378ba1d8e32505f1645a0f077a0000000029213f2e34772c884d4db83553395bb4800001521080fa0e95a0830158fc60a34b8f0f4f590000ac30d56aa8c270ecd1278f068515a2bd12ae9000000005b4449344d401c72b55a4750424a9d478000000004944496a1d213091924d392f6c34463e800003f88c5a355494c9868483695f245b2ad0ed69000000003a5060867434787039535f259e2f722f800000000374086385fa06b63b08e63615e4b252a800000000a022232941592f686e70381a2e205663800002f1e56d3b4bf009a5d1d8f8806d211687644900008643ccea82930c445e3d3c44e4d8493c54709000000006f373076834b29256e907597731c7c38800000000327043563f2d3329a058a62729c82b3c800000000453e82e8aaad7fa177735281c078a1e7800005da718eb8361cce27739b42ca6b4d8dcd29d900001e0b6136d5d188b43c31148aafa1a9007a8d9000000000000d7b286b751a558bd3d2c59d792567000000000000e5eced1c1debb1af3294092fb45e7000000005a9b67494e6e3d4e4d1b1f6a314a38cd800000000223125343a972429312f405a293b36ae8000000006096a3563037493739394b444a53706e8000048a319085d97f352a118a3a0cab1b8e0666490000b5edb7ab4669ecf6314012a3022129359636900000d8b5142b1a1e139431d30928581d118bc4b9000000004d45654f59645b614f20af56b19e9b4c8000071ac436213020c4a39170ec5c3520aa5c53c900004e4ca2d1c2d2b06c98188ea16e38ea805c4a90000252763239828d8b08759be4be7715aa0bc77900000000ae4351e3438d7e49723ca74e9b82171280000000055c34d95a2664e5b4b3242696619546780000000000007b83ff3e1f23f1a55af4ae552fd77000000007f7995f1a28f5f88694c9a52897599658000000004a2447404d2b4e344b29317d5b75814b800000000394a4e1c2f2a6c6fcbd5933f663a6e73800000000925a68707aaf8a5b7c887767643f7f91800007119e610a8f1b97c36370c47a355ead59082900002c8d86231412891a3019248b256b31288637900001aa11303015ada747a211289a3c22909426d900000000634b5b3493425a442a28517131483967800001f0e8ce8c45234d968c6e4d783d1f0dc6a4190000280a4764726130e6b52d13c7c4627ae16352900000000b96d356dba5d6b5a3139655e3d371c498000000006b6b3039344b35363b1a29837eca369180000000083433f215941563c3f303eb0963d4b4880000000046484d501317124ed7357e738d8b8d568000000000000819b7de54db3b6694b62a6f160c6700000000b58d8a7b6f7f95747b78464159784a1780000163629ab71b1906a39159d87c581c8e48641900000000997a4f483a1f4a2941346a23242857948000000000000a15e856748e0b082ee04ca0de74d7000000007b57c953482a372d2f48491c4a512943800000000343224234b73776aa1616351525b4f2b8000000004734602357556a5c8130666f25384e3c800001b10c92ab523a4d47e461ecf067319012b029000000009a5c508848354a33332d4a33243f5181800000000574339455a73a158525b56457f293d5d80000802a1da55702e548641523906592aa147a6890000369bc464b260f454222715c70471d2155d04900003715182561708054507a4b8d292118a8e47a9000000004f49559e554b7bb53c3ec8cc3fa994418000000000000819e5508f55b459929b416aedfab70000000068cd66cd5e8ccd3030362c372230314d800000000a4c4304f463f58379b373c262a6935af80000219ac6a3f160d07044209a48eb17e5419c97900000000998b3c2249327b751d8b2d291c8fb9ad8000000003e4935321c2224c0c03754403539426b80000000096545a5f5c4e516285555f123b32552f800000000000092c52be3c7e4d464e93ac528d6b870000000063484f6740404829639f6358502e3e4180000000000007d5ec5778a983a8ca95b38519b33700002b17cf47f2f98490170f87c2c1c6dcc9727b900000000382b609e504b192a1c625671613597868000000000000b79a83b890714eaef2eb7fc48fb0700000000a9644d59562c522a1c4147652b2a214b8000000000000d73ef6224588ec97fe2b690b5972700000000795c2d3f5a50585553356e768884989b800004db8e00f8c457162fe168a4a2319d4ef490290000f438ce1163e1451ad1190be47f4919e566629304704d4531288e4421f378b0190d12084f1284ba00000000306b211a36262b73237a2f4db83e593f8000035b10749329c64646a8a910785120ae102179000000001bb84e4c32392f2f7e2d3c3f5f2f9e378000000000000f19d9b673496ba7ac245b76f951d70000198dcb2323b9a8fc47884b89c7e3b341786990000fc92cfe7c489e4a852281b110663bad508fe900000000978a66b83c5a6d8e793981753f536d2e800000000a93d77343d3780322c9c655dac8a5f5d8000000005a4b2e339d2c2a305174447d8686492880000279010885401813b2041ebc78521a8e08a7490000239b44e2b783cc9a8e1c334827d50448906a900008493c5470378f460764292c522538248ee99900000000751c7c343c8152614e3939453eb8622f80000000054f15a646c6475c67d7950724a492454800004b13cf8c25fa8192ba349d4e6793ab4ace6d90000518f4feb02712a05555293892292910080f6900000000202c29874a4b324d21363a4b7061446580000000000009d79256edeced1c1dedb1b742a407000000004b3e6562488c55383d5c2e3c3b24387e8000000003e5446d82e3b2f44429f3742494761558000000001a2823986096a5563037623f39414b3d8000028960de6d482158282d5fd7429b15a2a00a590000188c86a7e9b928f98e671fd3e634b131fa239000019b3cd02a1da6c6a3e342366a2f5ca14ae3690000000038533f2d263f2a373e3b415f3f79cacc800000000c0b469ffbd353ba1be41544b564e51618000050b4e56c1a94da7a6e5f91d524225cae0539900004f8b89c4a53c2cb62c1d190fab47d180f42b900000000a95f78a73343c9296c60365523948bab80000000082171260ce54a0aa6955637a384074718000000000000436f729aff36eceb0f6cea76dfe870000000062695b756f84d78b7b4e7758388940788000031a20b447121087046131205e4b108a4f92390000000089925e4a5d61121712525bb8c7812c5480000000027606268323e444e8661343741533f3d800001fa152ee833cc2151e373006c6e188f46abd900000000b5c6825f3c37378877cd8e362c3d3945800001b97c9b03402382e124b468c0291a0d84c2f9000000004286544e4e2d1e8131483428315f824a800002b9289c4e269c90279399ea442516d144430900000000252531251b312b37385ca4365f5c647a800005c2eab4c2398e8e8c5309ccbe381f1c0d241900000000401c47697130394c4133363b1a29837b800000000d13b9d884839295c465e423f3038aa8f80000000039454235383e421d302b6df2498c83a18000000000000dfbea46c9b6f2a6d8de32a9b1537700000000453f44805c5b463d485f42494858668b800003f1282e21664e54e200b9404628101a050449000000002824322ea38855504224522f4939732a80000000024295794505750563a234530413b4050800000000503e4e518f67d86055364133335453298000000005a5c39513f3d3031577e6d5a91525751800000000525b432447345c235755685c812f656f8000000003f546a564a62398e83cc4e656e5a66528000000002b4e72e194554a824130422e3024412e800000000244a528257422e475277a158545e503980000358b47a5d93336266f7cb557689272bd487c90000000066954e797b7938605e513e36646a4b5880000199e146f7469e5cc76268ec88648d5490aae9000000002b2f7e81594e64a65d5286c04248d4d18000000003fa18f402d57373f354722353a392132800000000000092f5fabcdc56a9574d83074b1ba27000000003031539bba2443392a4c2c8f2b31263b8000000006e3ac046713b4639444e58475d379fea800009f2e102370d0fc5a6a138752235188712ac4900000000b743533a3723292dccc8415a422d313c8000000000000cbd5d357711a3193ade45454687d70000000000005f2589e4af994da8c9d2758a52af7000000003854404133323b443672b1726961395180000000000009522ae1b71593681298b2711e5b870000158e08e5e3110ca0651a0f8843f25c42cab390000000023b77d321f5d30239e504b20281a5e54800000000695b3597864f58422f3b4c53414f3c5e800000000373c122130a9644d59392c522c254547800000000642928214b3d22332c23363ca17aae72800000000758a6f71b3b5936a768e848a87826a46800002c148bc6f412c9591c8ddd1aeab7c1fcbcc590000000097a0b9567be384bf57387f5caacd5532818a341a0230b8cb264651a8583288d100490fc6da00000000426b88309048229286572866396f284e8000000002b2453542825513855613c3f7a57a16d800004f948aecc401796e3a840748e4b39a2cbc4e900000000583c3f38253f4626a14c323f315f548f80000000054665e545177949497a5c778392a569e800000000958a4350704e4e234b5032223634526480000000086a23c37643fa49443443637416530178000000002f6eb27b755f4623564f6159463a3664800002d0fc84301c17c78461985c245657454e4d490000140cc92532494c7a26190ec707e47a28fda190000c0d56b82a5c894ae33118d04a25239466c2d9000000003532251c3870c5c3de68313d494d559580000000035866cc2afde9a568e1c3c8c9b6890ab8000000004d3232266220301d3a824c5a3d7c4d478000000004152262128572e33323d5967444da9a4800000000b7963a2337352722369355385c40623680000000080404ac3533f46915f4e51571d225a8d800000000e8432b8a25324f766f352334306a2b2b800004a9348a462893ca24a2315698aa190d4602b900000000362f1c27232f3f6539474c366672959180000000072522b29333d902c3c522a363663a79a80000000000007899ab246c52a3611f42f706e0b97000000000000afe22366cfdbaf84f98b597b20537000000006031343c434b22345d664892a65443408000000005e6966505759645f33328577c25aa094800000000ac3c7637427348793a30eb6e4e2f853c800003a9a4aa411b928f658339d0dc718d189293d9000000001b94966b74312929212b271a3683d8d6800000000ef4a3b4c515d543c3d444db093fd641e80000000000008f08ea993499b878898ad349fdea70000228dc86360f86d0d0b608ac603d1b8c466409000000002a38311c2f30325a608c41423c31364a800000000b87f7a753c213c446122171f6fc477c78000000007c4e56615e6f62a27521565351522e3880000000038728c291f5342554c2b2a262a2c3a218000000002d8f595e4f2c568687be5a695c3b69548000000005d3367202a7eba527a50336e352a1c6080000190f5346118958aa42238a8827c3b329ff2f900000000a1607d584f563f3c4e35368b11203b408000000000000c7015a3ae6d53538c9e36347d5bb7000000005e1f1612617b619a85884d94911e1e25800000000000066aa8bc70e8ea9468d64ab7057bc700000000874e5a564e3c374a5c52415120181228800000000484d57912c3c2a3d322e523a292836348000000003c4a461c22273c5e3935221f3d8873458000000003333372c393736387668a5769571d15080000198cc782d1691052b3870d87e20180c46e41900000000000075abb1e52a572fc5365dfef2a5c87

private def blockOffsets : ℕ := 0x873ad871bb8662385ef68553a8489d83e598365282ec9825e981d148164780cf8804cc7fab17ed7e7e6237dba77d25e7c8457bf1c7b8877ad527a5f179c5e793dd78c56782e9778e176fe27657675dc37566074cac746f373f637369e72e347258471c51714b770ffb706c56ff816f9ca6f46a6eb026e5466dcc16d59e6cf056bfa36b4b46aa9c6a20a69a7b68fca684fe67c78676936700566b27662ca659b36503b649e6642a863c666357463135629b461ff3618d16132f60912603535fb045f5295f09a5eb135e6805e07d5dc1c5d5825cf8d5c9985c1b35b6555b0555a7ce59fd9596f958f92589245836257d7d5786a570e856b4c5644b55fae55aee555f254edc548e45441153fa3539855345f52e9252a475250d520f951823508f24fe9a4f41b4eee34e7d54ddc04d8734d3c94cb1a4c59c4bfa04bb2a4b3204aa904a4db49fbb496da48d524857f4808e47b52475f5471e946c97460bf455c244f29448c0441db4377942efc428574224a41c4b4141840f6b40957401f03f8203f1b13eaf13e6143dcba3d5c83d01e3cae53c5d03c0233bb943b4aa3ae6d3a9be3a5793a0d239ba9396cc38eca389f03848837bea3763636f3f36819363da35df23584c350fb34aff346493410d33de6338da3350732e8932952324cb3205031bd331590307942faef2f0062eb8f2e4142df552db4b2d33b2c9f42c34f2bd1c2b7f02afd52a7ea2a17629c392956828b7e2835327eed279c6274fd26fd126ad925ec6255d424ed3249af24211234dc22d702269d2202e21aa7213a620e652087c203c71fa931f4161ee011e94c1e25e1de091d5d21d17a1cb7d1c6001c1071bbc21b6501b1ce1ad6b1a80e1a2ca19dc8197801925b18d0e1833817d56173e016cb216870164b61601f159f8153aa14e68149c61468d1417d13d3e13676131d112c9f12882123d311bc4110a6108570fff10fa770f59b0ee570e9ab0e27d0dd8d0d8360d2b60ccd70c6860be260b81a0b0040abaf0a6e80a1ff09c4e097670916c08cce087c2084820802e07b2f0748e06e82066b30611805a8a056d3051df04de9047bc0422203e420381c0330b02be702701023e001e8401b1f016dd012ea00ef30092c0049400000

private def blockData : ℕ := 0x1a87c84e4378b8c000d43f3793c7c6000dc6e437c6fc3758006a2744e42f21bbed800a99800dc4e0029f64001c4fc371801b8bd17a27bee00561bb0bd33006e2f45e000cbea00144ec372c03485e42f52600544f42fa1b9603485f8bd17c4e00ac376179606a37d20546e8de3c05a1bb9430039478007220152783486e43721ba9c880108d004000219c0220ddc100394680054e4400863c00a5f0d46e00010ca0146e8dc000211600fa0aa0ddca1801ca2c00200010c680135a28d21b90dc86ea72200422401000086300c22a7688012ec0641bb82007289000a9c88010c5801632b4d3418f09000a0c0840dd45185e1be8371416c1b8d6cda04b1e09000aa308a9da2004b701d54000096e020000140c0795629d6cda0ce3c12001598454ed10025a80e8000096a034a29d6cfabca61153b440096603a4a00004b30100000a7c0853ad9545ca63350000566139454e7a200567486e63746e30de089d6cfa5d739f410dd8dd1bb5e53218162c14d8129ad70f45ee0230dd8dd1b94c675c3d17b818c372bda32190c4ac2ede28a0f0dd1bb5e53218162c14b8124eb6551504e61153b440095203a0000254808275b2e83d4c3763746e43ae1ffcf53a08454ed100252808000094a0310a4ab12e3da8454ed10025180b400009460200001478100000a6225c7b7572b9a084d0008028b03400200a4a689742e68253a08454ed10024e808000093a020bfe78968b85ff3c4fbc2ff9e6741961153b440092e02000024b808c2e8ab1d4218454ed10024a80b4000092a0200001408100000a5823e956c812c1100b6800401491400200a583400200a2829a24300427421153b440091a0225000024680c8a1ca54a309a9cf4400acc2450000acca708a9cf4400ace8206fc37d06e2ca586fac6e8ddac2990f0b160a28268f2b73605f6c79413a0437d5c3746ed614c87858b050414c605a94613539e880159848a00015994e11539e880159de1bb86fe0dc25d246046737946e5190c82ff78724f0008206e7037d06e258e4318129d6dbe1bbc1b88f181096db30dd60dc07083c604a74108a9da2004b60400004b60427ab45c4f588e4fdd063c240029c2e53850bba7a8cd400015984e51539e880159d94e11539e880159c6ea72200410401c6f8dc0002082008000050a0786fad05dd3dd186e49354f28dd1321895b7fbc53ac0161bb0dd5244af68e064312b776f132080105ced3138dd4e440081e8038df1b800040f4013837d0d573b4cceca309a9cf4400aa309140002a8ca708a9cf4400aa2af0dd4e440081d803c37e1b800040ec0106614c4f0c1985333851b94643e0bfde1c8dc0027946e5190c82ff7872370008f7330a667633a0000a2309ca2a77a200511571ba9c88010350071be37000081a80322f0df96025ca8ce800029309ca2a77a200524000029329c22a77a2005271ba9c88010330071be37000081980200001470786e000014a1a0972eea30dc926a9e51ba264312b6ff78a6e802c3765244af68e064312b776f131980101e2ed42450000acee37539100205e00e37c6e000102f00400002860b83700000a108363c5c276c28dc643e2bede1c8b4002c28dca321f05fef0e45a00121b98dd1bbc1003dc300161b951b3f78326a74c6ea7220040ac01c6f8dc0002056009c1baa353c5c2595cd9c460e4520016621be3746e61bb0eba9e2e33b28c26a77a2005318494000298ca708a9de88014c75e1ba9c880102700786fc37000081380210f5d4a30a29de88014448514000288e97f621d44f0f710ea67401de87512c07e54bd0ea6765184d4ef4400a23092800051194e1153bd100288aac3730dd86e00254a309a86e2257e9c3149848644ad428629329c22a1b8895fa70c524644ac0286293c3770df86e002016e8e1bb86fc370ea05ad2a0d63db3502139894613539e880159c7b66a046712d9a8119e1ae6a0467486e43721b920ddc100390780054e4400844400b19a7a3632c00013581585c6ec6f8dc000201a00960bc3740c764329993632c000134810000134813171bb1be370000805802000026480b83718ae8ec8653728c8c000159dd586ea72200421600586ec3712d8370f97a7c81998233a600002b3a4a938b56c2b8643090f4a8fffff94e195271595c3209a951fdbaf29c32a4e2d5bcae190c24312a3ffffe5384d47e5e9de483330c6b9b188c1c8140022fca3c9de48333146b94d84c60e4060012fcbd3bc4866618c6460000aceaa00000a108c4f97a7c8191bc31d31e09000ac8000053113e5e9ea3032378a319180002b3a00000a2227cbd3dc10646f14760db6a6f97a7a8410646f1c7461b90aa7b46e8990c4ad7fbc4fec0161bb0dc4b60dc0bd3fd90ccc116854d9797a7fb21998630cb67c7066b94da4c60e3e600149ad9f1c19d464c0001461656146e5190f82ff7871f10009e51b9464320bfde1c7c400247f70f12d5400002842d81b353fb8799c891954b989b171f375e4d85824689fdc3d4fac1075afee1ea7081b9f83703a90dfdc3dce998425fdc3ccb18963ce92fee1ee74c5c6ec6f8dc000218c0210ae0dc79b4a61b924d53ca3744c86256dfef148d00586ec372c1b86d54c28dc643e2bede1c77c0027946e321915f6f0e3be0010c0c2c253a356c2b8643090f4a8fdfffcacc253a2cae1904d4a8fd6ebcacc253a356f2b8643090c4a8fdfffcac800009d82089f26e8aba2000053163616d53760d57ed5404e73200013c42bb36aa027439c96570c826a547add7934581722b62ab9374c3730dd86e583700e29ad4c28dc643e2bede1c73c0027946e321915f6f0e39e0010c7aa1c09681af89ea870665ac2c0c87ccd9b84c8492c1b3244613214b5e58190c99b3709909309902109909e724f5548779d19b21cf1cd0e0cb4c28dca321f05fef0e38e0013ca3728c86417fbc38e380045d4f1cd0e14e619ab24f1cd0e1ce822b0dcc3761bd83704a02d342513200013e1360fd650119531353200013a146a7eb28094c6460000acef0ddc37e1b8710cfd650139c206e6181b8c433db0094e813200013c5049faca02528c8c000159de1bb86fc370d649faca02739833ac97b4a16c4936871d386ee1bf0dc45455924ed726815ca6c263071b1000a0a8ab249dae5aa9b036342c45924da047606d1922c45924da0c7d60870a588b249b418e103730c0dc1c297b32c926d0a3b43746e8dd3814a0ddca1801c69c002a900a783441b8837106ea7220041280520ddc10038d280054e4400829c00b61b08a9da200493014c171ba9c880104601c6f8dc000208c03c37020549e361153b440092202000049101c6ea722004108071be37000082100a42b837000025f809e6c22a71a200531d586ea72200414200586ec37000025e808000414200445b06e1a53600005674428a71a200511504000288d0008029c2d90616659369088c26302500080294327418dd05729b098c1c6640022f72b550d58a95ddba05b5bee09b2a86f1362e3eebc7a52002b7954369848645c7fff8f4a40046ae2cf704d736311838c880045147f704e8a92800012f811cac59ea8454e34400a4c22a71a2005318458a7b8f50029308a9da2004ba04422a71a20052868d3d7454000096c082bf4fd6dc22a71a20052508a9da2004b204422a71a2005085ea69f8789d16570de26c147dd78f4740056f2b86d3090c828ffff1e8e8008d55da7ea5360000567400a2761e2766c41bbc6e8dcd9837795dcf61e67415ca6c26307181000953a7eb1c9000093c0eab39402009e336949c3c4e34a6c0000accc01004d1965c6a70f33d24b028624b0219a72804013961538789d8454e688013b06c561b986ec3758370025375109a9cd1002720a640002720b2b60f6c0212a22213539a2004dc1d4c80004dc100000a10c230b8000090c080000135058ac789ba0158f62b600004bc1000002620b553fb377506522f8ad05100002889b10ef9b440000a4a0104f809d01cddf35b000024a08000013c5b656df013a120dca0dc08a6160943770dd1b9aa8a61619d0ae536131838af8004bdca6894d61464321e95976f12a11af28c864312b2ede25421912b028625425995b825a49000093080000531559576656e19d61474321f25976f12210490000910b5992d96e19e925814312c40df258a1879da00278d9259a1879da002acbe2b70ce80565735b865b094c644ad814315e16ca595cd6e29d6146e5190f82ff7871510009e51b9464320bfde1c5440021c280b468c372154f68dd1321895aff789a8802c3761b8000205100222d83702410a0232680cb3004013e16c12085011968000028433004013a183c4821404a74a831b1749042809cedc6f8df1b8000407016e0dc51753938a01011c28dc643e2bede1c51400251b9b15d470e28a0017946e321915f6f0e28a0010dd159430e28a00133c485f280c744742b94d9cc60e2860012172410a0252d820dc35eeba4274382023a1171be37c6e00010f81706e448214c4f5268a92800009f0832bd29085089e08a92000014c58f09000a4800009d08515e94842844f047455857a53938a113c316c620dde3746e6bca64302c5829260dcaa27a53938a113c51d16550de26c5c7dd78f32c0056f2a86d3090c8b8ffff1e65800856678d1253dcb7ab7954369848645c7fff8f324005e51b9464320bfde1c4cc00220dde3746e6f61200799200260ddea2c9c3440a7823b30a3728c87c17fbc3898800441bb78de86e660dcb22c9fe3440a7863acc5adf4494f52681a865adf4494f72d3754a5bf1029e08e1d4a5bf1029e18e8241bbc1ba837052dfdb7914f0c50dd8dd1ba34a5bfb6f2a831d386ea722004060786fc37000080c0ac6897940cb2453508a9cd100278c22a7344009d0c22c53dcf500278826cb649ad000009a2000026c2c7890009a2059ed2404f08a9cd1002642c0a0cb6920675a82b91e69ad08a9cd10026880fb6f278128924d1b0ae5ccc243e0a3ffffc9c995a7b793c19d2cae1bc4d828fbaf1e54800ade570da61219051fffe3ca90010af459a684c644595c3989b051fdbaf288898c88c595ee1cc4d828fffd7944498c88b2b8731360a3fb75e50853adf4b0254900000a62c784800524135a6df4b0675982dacc65832c98c88b2b8731360a3fb75e525367b598cb0a74d84b5d7cb0658f04800564d2a993daebe5853c9eb05d7cb0e7339ed2d17cb0e7486e43721b841bb82007101000a9c8801001801538e375120d21b90dc86f040a906ee0801c3fc002a722004002005c7e471baa90da1b800022fc03437a1bc60aa0dc6e589474c8c87f80263f238dd548d11611600013081085e1bf0df86e706fd0a7c8fc8e3757268aea000027c248020093e024ac82b23e471b5022a48000051163c24002920000274248020093a02000014c6262b23e471b5063a3615cba18487c947fffc87b8026800009b092008024d80a0dd13595cba09b251dbaf21ea008b2b86f1364a3eebc7912002b795c36984864947fff8f2240049004012640760fcd35a0ae5365318387880052008024b80bb3726a11180005676338258f97c90050d8048ce0997810050d80670000268c6704b5e59190cfb360a1b0092f9e7c81322346c2a9733090f838ffffe493019106552e626c1c7dbaf24980c88d1bcaa5ccc24320e3ffff924c040b4939f20ce8c28dca321f25fef0e1d60013ca3728c86497fbc3875800444914d0c378924553da3740c86257ffde27ac02c3761b800009ac0eb60dc18c935b400200a22d81f12404d729b498c1c394002a001005260d1f1240ce80a800009120271e41e25b29d60789d0040dde0df41b8c591f1e650ddc37a1bb0dccbc591f769f3a4ac28dc643e0bede1c36c0027946e321905f6f0e1b60010c1c5344b06f52e0271c77a3281402928ded52e061218e38fff65028052352e0271c53a328140248020097c096fbc39a960dea5c04e38ef46501805251bdaa5c0c2431c71ffeca0300a46a5c04e38a74650180749004012e813d378702672d835a9b410e0ce8c3730dd86e25b06e148734d26468d8552e06121f171ffffc95c0cc832a9701362e3edd792b81991a37954b81848645c7ffff2570216ba47025ad81bc15748e0ce928ded52e061218e38fff65390160a082ae91c29d34906552e026c5c7dbaf25102c2d3b878934d251bdaa5c0c2431c71ffeca6a02f509d1d4ee1e65a6928ded52e061218e38fff6533016000014442ce3a9dc3d4e60669411d4ee1ee74cc5bd7a770f52d81967bd7a770f73a28a71433f5534000013304c7890009982000026a0870a75d63c12001544206faae83725181b84a286a2751895318ea66baf12d619d4cd4d7064fd78238f04800565a12e6881d94dceda21baae0de86e306f0254cf0047ccc11b7954369848645c7fff8f11400421beb837a1b82a6dcc023e6618edb21b9c1bd0dc306f0254d10e847ccc31d1b0ae5ccc243e4a3fffe42b4011a392881ed3268c28dca321f25fef0e1520013ca3728c86497fbc38548004e0a207b4c9a2a067c41440f6a952463c24002921e7c41440f6b9d01c5ac1440f6b9695636c638ab073701da0c748d1bcaa5c4c24320e3ffff23080b1b638ab06a3b80ed0a306552e826c1c7b75e45f0120caa5cc4d838f6ebc8be0220caa5c44d838f6ebc8be02b2a86f1360e3eebc7866002c41954b1360e3db2f22f80b6e56b21540fb8863a346c2b9643090f4a8ffff909d0046572c826a5476ebc84e802d1bcae590c24312a3fffe4274011c52c6c22c00027c3cac37539100213600b0dd86e000024a0d83708a29a109b00009d0894d82f14d426c00026c3a00000a62814b8a0274083e29ae2819f86fc37e1b9c1b8714c73c5053a0ae53673183847800506ae280970df86fc3738371dcd5c5033a0ae6c2230708b000966f769a70df86fc3738371c4d6e0946980002624028d1af2990cd62c1312018d18fd20013120146857b4c866b16098900a32de2beac8779d386fc37e1bb83733d46a11600013a1a531486fc37506e32b9641352a3b75e421401285306ec5e53f4d422c00026c2000026c20000262090dd8f12001310786ea0dc6572c826a5476ebc84180200002630260dd4fc83c4b5e53218162c1458118f04800564206e000026103be0dc4b3f20f33bd63c240028902156bca64302c582890284967e4fcf53b60495b2f93f3dce3c24002850200000a140acb383b83d4e990ddf0dd41b860dd7bd878935b2de550da61219071fffe3c0b00121bbe1ba83737b09003c0b001306ef22c56cb2a86f1360e3eebc78120024377c37506e6f0400f024004c1bb1090b374d90df86ea0dc6298375b4a6b5e53218162c14b04081b800009882cbe0dc6d2b400002920b6a90df86ea0dc000014217b09003c03001306f3065b5bb6437de1ba8373c1003c01001306e4d64b413a000014505b21bf0dd41b80000288b5e532182c5826c260dc3203582654c0000a182435901ac33adb603edd1ed6deb02ea3a3c276d80b968e3a3c67431e240026a0840dd45381bb40dca729aa92b643700001330786ea0dccaf612007fcc009837784e563c2400292c7848005316c86ec7890009883c37506e63c24002842f0400ff8801306ec3b49dbad90dd8f120013e170dd41b98f09000a62306f031c9daa4b621b800009d0f0dd41b9ec2400ff6801306e2b1c4e13af28e864324bbb7882b802d79473321925ddbc415c016bca38990c92eede20ae00b5e51c0c8649776f1057004f28da64324b76f0ff58017946e5190c92ff787055000bc6c92cd0c3fd6005af28c864324bbb7882b8034577fb04c9988b42a1037381bb40ddec2400ff480105c7b5b016da173c2746c86fc37506e306e032e784b6c074bc0cb9e33a6f521bf0dd41b8c1b81a9da6b6d81b01e4367196d9b032e20f21b394eb6c86fc37506e1837353670935b6c0bc314d4d9ca5b6d81da18a6a6ce73bc37e1bf0dce0def056e9d3c486942b0dd4e440081f802c3761b800023680820b60dc0ad9d3a7a91a2480004860462c8020097c0b7bd65d9d3af044d124000241024a000013106401004ba05d273d65d9d3af145aa8000025e0b14a49cf597674ebc71d059415278336550de26c1c7dd78fe48015bcaa1b4c24320e3fffc7f2400800004ac159415a5833a15000002520b2da9f204a9263c240029200000938345b53e409d00b6a749e0cb6336d561b53a4f0a745729b298c1c0a400271ae4d345494000012e165ccde4095240000298b1e1200149000004a868b99bc813a2a1733693c19618db0c399b49e14e8b2a86f1360e3eebc7ed400ade550da61219071fffe3f6a0040000258dccdb4b065840dcfc1b940df4606e21ccdb4b0a7304399b6ee26e742b9b088c1c0640025ee51a48a065b7dda68000026e098f1200137042cadb704b6ab1e240026a0b441bebc37a1bd2bd84801fa9002c374a9656db8677ac20dd5e1bd0dccaf612007e9c00b0dd4b2b62eb14ec00004c41083763c1200159e1ba8371e0801fa5002c37649651d36e29db0837de1ba83731e09000ae2f0400fd180161bca4b2b605a94ef5841bf0dd41b98f04800551782007e8400b0ddcb2b62f5d4e760837e1bd0ddb61ba28a0e45d55008eb1e2400264255206e7037281bbd84801f9d0026595b4e3ca76c20df786ea0ddbc1003f3600586ed52ca3a69c79cec0837de1ba83730dd4b2b62db1e73b60837e1bd0dcc372515b121d8f011d61473321f15ddbc4004016b0a39190f8aeede2002009851b8c87c57dbc3bff00128ded8ad51c3f2a004d6146643e2bb97880080237c562861f95002d61464321f15ddbc400401adebe59929f26878a19ea35c501bbaa7e9a000026a08a51b5d41e254616883763c1200159e1bd0dc00009483a983782975d41e66842d106fc37a1b95306ea5d575a19d6550de26c1c7dd78fc48015bcaa1b4c24320e3fffc7e24008573611183bf300172ebcbb68a674267a164baba4e33851b94643e2bfde1df78009e51b9464322bfde1df78008b2eafca0ce800004c84cd50b6d1c50129e26600001490e915850c43680563b47140ce8cc5b477e5065819a3b477e50a74d61472321f15ddbc433804d79472321915ddbc4338041ca2b0a1886700d1f14d34360d919e28096304d1c678a0674040dde0df41b85e51a041bb86f437234bda6855a863ccd2f09524c7848005240000288876e66978ceb0a3a190f8aeede2164021a1e66febc65a30a3728c87c57fbc3bd50013ca3728c86457fbc3bd50010f35f55e32c0cb6e6beabca7770562050654b3f43400011d404000115e0163d20011d4042938929e646863c48004ea04206e90b50ba0dd105181b8849c494f526854ca0000133c064560361271253dca9200000a10b1e12001490000099a0200001470680d849c494f73a1a800004cb010684908f053c116c000114a01d106e706f43700000a22306f42d3424847829e18ec000114601106ee0de86e18372d3424e477829e28ec64c000146165041b9c1bd0dd3424dc6453c116863c120015c5a8000029421a126e3229e08eb6c7a4002318088373837a1baa7b09003ea6004c1bbc34d09371914f0c76c41b9c1ba8371e0801f5100260dd8bed6849b8c8a78a3b620dc706ea0dc306f44d09371708a7863a33034228ee3229e18b6db1e90008b60220ddb837a1bb3d84801f4b00260dde2dd7b5e33a0250224fd6806eb5103c4e993b5103ccec106e706f43700000a492c7b5103d4e8083750dce23e3c4a74291a9c11185675b63d200113c0441b9c1bd0dc583778d711f1e676c41b9c1ba837160dd8673711f1ea7402428c2729a6d8f480044901106eab837a1b800004d85ec2400f9c801306ef3049dad800022380883763c2400292e0dd41b98f12001321782007cdc00983763ac11384e9b000044501106ee0dd41b98f120013c5e0801f3500260dd8b30d9c25b63d200110c07441bb837a1b8c1b9c730d9c676db054c7d6a6ce53ad800023c808837706f43718a60dde8794d6c00011dc059441bb837a1b800004c41306eb087b53a600002b3a0000009c82abc4b083c2744a3b20f19dbd6c1272c23f3ccee300008d40b0424bf86e9f9ee75b73800046d0101f431d1e12dbd9c0002358081710c7478cedb3054b430c74794e80ca305c7b4d3655206ef037281bbd84801f1b002410b9e12d80002290220dc0000292e0dd41b9e0801f1900260ddaab042e78ce9b620ddc1ba83718375e832e78cb6c085c7d065cf29d0c7890009d82b1429a9a6d8f4800442055106ee0de86e00002720d2bd84801f1100260dda0a94f5b000047c1106e0000149706ea0dd8f1200137058f09000a30bc1003e1e004c1bb556a826274db106eab837a1b89460dc7a5c4c4b6c41bb1e1200149706ea0dcc784800531183735aa1a35c4dce9b620ddc1ba83731e1200144460dcaa1a3d6126e5b6db05915460d5044c11d6caa40dde06e50370a86fdda6a5b000044c1106e0000149706ea0dd8f12001361782007c0c00983769ad50dfbb4dce9b620dd5706ea0dcc1b954346dbb4dcb6d81b22a8c1b66d30474db106ee0de86e60dca8c083b369822db6d87ed546041d9b4c31d6c0001121106e3837506ef0400f7c801306e541b7064cc9a6d841bb837a1b8c1bb0c21b7064d4b600008a220dc706ea0df5e0801ef500260dd43086dc19373b620dce0de86e306f43086c45064dceec285c34040de45085d06e90a303718da5490a36354b898487c1c7ffff2470220dd2428d8d52e26121f071ffffc978292146c6a9713090f838ffffe49c1706e0c1bb7a29aa8000026c2254802009140b2377a6a9292146c6a9733090f838ffffe4860529a4851b1aa5c4c243e0e3ffffe5314e00004c846daf7f409d6c20dce0de86e00004a41660dd245dfd025b6d2428d8d52e26121f071ffffc938220dce0de86e306e94c8bbfa0cf492c286207808e725850c40f010516f4d68426f4d35aa92146c6a9713090f838ffffe488441bb837a1bb00002420b306ed34a7e812db692146c6a9713090f838ffffe4b8441bb837a1ba4851b1aa5c4c243e0e39fffe524000096260dd899a53f419d6d841b9c1bd0dd98374aa534e9065b6e0de86ec306e5ba534e90a758837490a36354b898487c1c7ffff2442dc1b8306ed3946b620ddc1bd0dc00004b16bca643162c11f04c1bb4a92769a00c61da49c25ba07692709d600008c82c41bb837a1b8c1b950f28d692146c6a9713090f838ffffe4b1603a3d0f69adb6630ed7e87d8f296db6db66dbe7afd0fb1e73adb03607b89891a250000478441bb706f437660dde8507b899934d800009e2c11b141ee26a53440001161d106edc1bd0dd983756b6283dc4dce060d6ca0fb909823a00004716e0de86ecc1baa5b0f713526b6d88376e0de86edaf2990c58b0451306e52dd2d87b89b96db106edc1bd0ddb6bca643162c119306f42dd2d87b89b9d59543789b071f75e3d6e0056f2a86d3090c838ffff1eb70022e1bcac792001290441bc8ae0dc306ef1a491832bd4b889b071ffebc9382103724832a9711360e3edd79270741ba4832a9711360e3edd792a1181b89a29baca0000930b60984e69aa23280002442d9a4fd33404edb620dc00009082e0de86ed241954b889b071f6ebc9082306ef3fa638a0675b6c41b9c1bd0dd99837796533404b6d88373837506eccc1bb132ca66819d6b7954369848641c7fff8f53801106edc1bd0ddb7b09003d4e004c1bbd2b146b59543789b071f75e3d4a00441bb706ea0ddb782007a94009837633eacd35b6c252fd604b6b7954369848641c7fff8f50801d106edc1bd0ddb7b09003d42004c1baa697eb067636cc454d2fff58a75acaa1bc4d838fbaf1e9d00220ddb837506e782007a740098372b6a51a6d8150d9ab4d301b619db35096d8273d6cd427686e8602d0de86ee50c00ebfc0050e35384c83486e43721b97028000410401106ee0801d7e800a684b91c6cc20443486e43721b8000225402000103f006305906ee0801d7d800a8fe12e471b308511b19600009b40b42e3700004498071be3770dfa1605d1fc25c8e36610e26c65800026b02000026b02e2e3700004488071be373837000013d812ef47f097238d98448b4958f0480056400004d204946020093a02cb2626175a8000099c0928c040126c04d8d79ba119180002b8b7b2de04e37a1b8306ebd25bbc198cb00004c2049004012540517ceacdd15cd8c460ebac00528c040124c05bd97371e09000acb437beae04eaac6f4370bd2735c19b795c36984864147fff8f3d80109e9399a4853b6db1b52fa4e75d629d251851b94643e0bfde1d708009e51b9464320bfde1d708008a1c553163c12001598cf00004cc16aa4b95073688c67800026209a7b670e04d246f9ac50c3ce2004f1b26b3430f388016ed90e04e9536000027424a301004810136ef0e6a926e32c00013612401004be04d69ef0e04e8d560b09a1c097193000052582cf09a1c19d1bc6f4370c1bb8698c7065b047e1a631c29d1851b8c87c57dbc3acd0013ca37190c8afb78759a0021d38a69971b800023280e37c6e706e000027c2458a9c09695018ec962a70674076431c54e14e3c1200159681d91c315385386313591c10454e1ce8c28dca321f05fef0eb04004f28dca321905fef0eb04004a58a7c7065b4d2517b2d240155f400435a32c53fa88b9d8cb00004e4191786e00008ae03c37e1b97553431e120014218cf00004dc112f2a63aab1e120014c633c00013504000014c74000029430b4ebba99ca2f63a4802abf80084ac5e731a89b2b86f1360a3eebc792c0096e1bc5051e74e3c9600756985c8a4cb9d11d119e00009f09ac3e2fe4daa96b5737c5fc9b57385728c87c3770755e0025729b098c1d57800bcae5190c86ee0eabc005ca80c20eabc005a61623532e744740df358a18790c009e364d66861e43003d117f26d54b42ac809117f26d5cea84897229302266385728c87c3770754e002795ca32190ddc1d53800850912c46a6044cc746146e321f15f6f0ea94004f28dc64322bede1d5280098585d26d549a54033afa50ba4ca81152463c24002920a3afa50ba4ca811d00e33f4a174995062d632a433f4a1749950a36570e826c1476ebc85f0096570e426c1476ebc85f008d6570c4d828ed9790be012b94d84c60ea6c005c671b65d849834471d385c6e00008cc0e37c6ee1ba0b1a000048a05c5c6e00008c40e37c6e706e2cd0ab28000121813958da920000142163c240029200004820400000a50d1bd1a800012f0432f15b1af06e181b86f5e6edb33072f0e4e13a16550de26c5c7dd78f108015bcaa1b4c24322e3fffc7884008ab2b15e6acdd0573631183a87001317158f04800565a08717376083731bd0dc60dcac73f2e13a4a6146e5190f82ff7875020027946e5190c82ff78750200250e29a000013c58c2e2650e04a68b1b4d49328706700cb4937ea3853a631a58734d0d8369ac961c19660dc31c90990d2008e9851b8c87c57dbc3a730013ca37190c8afb7874e6002764192091a637000045871be37706e56b20c90c9a540332f6b20c914a9231e120014905197b590648a7580cb874b20c91cb666d4373634d71a59073540c7441b8837106e000105601ac1641bae1a10ae1be37c6e706e082ac699445000025e091010046701334914d00000990800009f0b1e2400264200004b412202008ca0265f24d6ab280002560818d2de4809d18f048005641a5949240cc5aa6146e8190f92ffef117c065000049c1034b38e4819d6a000049412202008ba02c6579a698109346c2a9733090f8b8ffffe48c16dbd9bc09694000121040c68ef66f0674b2a86f1362e3eebc7f4802b7954369848645c7fff8fe90048808022b80b1d5669a544a1090caa5cc4d8b8fb75e4a8596f76b025490000053131e120014c442432a9731362e3edd79261a2deed604e8a98f09000a2216525dac194c0921954b989b171fdbaf2922604930657a9731362e3fff5e5242c7292ed614e88d5b0ae1c8c243e0a3ffff22680816f75b3c1946ad8570e46121f051ffff912c052800025261363bdd6cf0a74c28dc643e2bede1d228009e51b8c86457dbc3a450011938a34655141956a734d000004c8400004cc163c48004c842c36ce04b55032cb0db3833bd000009f0883778de86ed98377b9610e99c29dd0dc306ee58479670a74650b6ae78126b156cccb0dab9e0cb0000029292156c6b8733090f828f3fff9496cd4b3993513a0e86ec60ddd3eb26a65b6620dde37a1bb660dca9fa7d64d54e8b2b86f1360a3eebc7e2802b795c36984864147fff8fc500452aeba68a80cb5953512a498f09000a48296b2a6a274c28dc643e2bede1d148008e86e0c1bc9452a6a65bca37190c8afb78744e002d883778de86ed98372a8e514a9aa9d28a714332714680000918263c90009182000049411938a68575095968a7354900000a22c78480052400000a62b1a29c09d5b0ae1d0c243e0a3fffe421011a2a25cf0256570e826c1476ebc83e0216570de26c147dd78fb10056f2b86d3090c828ffff1f6200b6a26cb025a05729b098c1d0c800aa2bf704b57582763457ee19df0de86e583738eb9670673163a67bf714e8d8552e46121f171ffff20a809a3074e68d30a37190f8afb78741e0027946e321915f6f0e83c004d8d32819b340000264263c48004c8437b15aa8654becdd5b0ae1d0c243e0a3fffe40b016ad8570e66121f051ffff20580b56c2b8723090f828ffff902c05ad5b0ae198487c147fdfc816023ceefa2266cae1d04d828edd79024056570e626c1476ebc81202b2b8721360a3b75e409012cae1bc4d828fbaf1f3600ade570da61219051fffe3e6c01595c31360a3b65e409012b94d84c60e814005e78791133a06a229a036d854d1358c13a74a20275c37c6f8dce0dca9f5d0d28ad0a0cd1936a246800009182000049604c792001230468c9b51268549452b2968c9b532a48000053163c24002920000028c345f22e8542e91e6b08446552c826a5c7dbaf24c2063a47813a16570de26c147dd78f850056f2b86d3090c828ffff1f0a008adda2cd422d1b0aa590c243d2e3ffff92c508b46f2a9643090c4b8ffffe4b1063b45813a185728c87c377073d60025729b098c1cf5800bcae5190c86ee0e7ac005ca80c20e7ac00581190e92845a36154b218487a5c7ffff2560c2232a9641352e3edd792b061168de552c861218971ffffc95828446a5904971f4e9c958228c1190eb3a91432f146b1b31159578a6b192b3000013e1b1d79ad5419475e04ec37c562861eea008f06ea0dec1b8ca3bf1a854e0d928e5c5c675b3620dde37a1bb306e541d2f66865b34e0dc303707c74bd9a29db106e78de86e3c1003db401306f1f1d2f72ce73a1ab7eed359088caa5904d4b8fb75e491845a37954b21848625c7ffff248823b7dc12db3906ef1bd0de1168de552c861218971ffffc948c1b94ae3b7dc33a6146e321f15f6f0e73c004f28dc64322bede1ce7800b2d1469940ccb45340000264263c48004c8434d5a6b5506594d5a04e8594d3a78336570de26c147dd78f5b0056f2b86d3090c828ffff1eb6008b29a84b0674720dde37a1bb660dded1ad34d63365f8ed02598c17bafc76833a20dc41b88375a054837a08248241b8dc00020ac038df1bb86f082c10fb82092290d985c6e000105201c6f8dce0dc000117c050fb82092291a728000094408655ec7b82148022680000274263c48004e84000093c0851e2b674c00005487563c1200159051c6879ba6a03227947813a041bbc6f4376cc1bbd8b3ca3c19d02715c23c09a100009ca8c7990009cd100009140884890f374000012181173594106e62c8b8dc18379a843ba8198d85d0c9f99b8dc183753877809d98c5753c4dd1506ea2b660565bd4dd1e37a1b860dd83e26b6c20dde37a1bb18372a843c404e8c6f4370c1bbda56680eaa5b5b8dde11c8416ce8a80edacad99843b76b6eb60612d6d6c318cda4958274c28dc643e0bede1cc38009e51b8c86417dbc3987001143873468c50c28652791c7064d00000988263c48004c410000130811418c9e471c396f58f120013e17946e321905f6f0e6040055106fae37a1b92bd84801e2e0098374a282327239c0047600002742c28dc643e0bede1cbf80088376f1ba83763c120015c5e0801e2a0098374c28231c391ce0063b6de51b8c86417dbc397d001106fb8de86e55ec2400f13004c1ba28232723ed600c76db0a37190f82fb7872f600220df1ba83731e09000acbc1003c4401306ec850464e47895018e3c48004f16a40dfc1b940ddec2400f0f00494119391ee1e063b60837dc6ea0dc60dd14119391f7b1e0a3b6c20df1bd0dc60dc951190eccd408e8228b3a26a24d7abca37190c82fb7872e2002c41bbc6f4376518374a253a26a65800005117946e321905f6f0e5bc005883778de86fa0000142118374d929d1355383081bbf06ec606e1b253de87573ade51b8c86417dbc396b0016e86e0c1bab5b9d13552db1883778de86ecc1b95376b73a26ae741206fe0dca06e24a7dcceaa5b63106f8de86e306e52d929f733ab9d6146e5190f8aff7872c60027946e5190c8aff7872c60025751351269981b533a89a9966693a74cea26aa762cebf6ea26ae75c37e1bf0dd61a185032e34000048204c79200120810b9a18f09000a1084a62a6f7158f09000a6200000531d00000a082a9fb9ba74ac0db3a68c09db058c34d1833a032d9aa4d7a575186d9cd5204e6c62c619aa419c00009082df0dd41b8b06f27967a4199200012e1498f640025c21079e30cf033a06f8ac50c3ec804f1b22b3430fb20196cd9a94d8000159d2a20df86f4376b60dd8a76cd813be1bd0dcb06ea7a716c19d841bf0de86edb06ea76d6da19f4c1393b6cd38cc9000094a4c7b2001290859e30f3cd39ce81478a35835159735832b000013306f915a106eaebc37160de25f26ecd106ef86f4376ec1bc9cb3a202786f4372c1bb94b2d04ec000026c2040dd9ac0dc4a695827595630fb3d49adb6db343ce7a90275b70dc583794cb4812c0000272240ddb6b03710d32d20ce83c6c8acd0c3db8061b14d61ea6cacb74d9ac3d00000a22600001421b4ba6c09d841b9f0dc5837749299b0674de364566861ebc02c41bbe1bd0ddac1b949689b025b03ad9689b06746d81b1714d812c18b13ae29b067786f8df1b9c1baafd741a382e60a0ca08bcaed548680002228080002388098f48004450115370972b950223431e240027a0840dc45d17c1bcc28c0dc26e12e572a044d0a89802009c40b33c9b84b95ca831524c7848005249802009bc0d33c9b84b95ca831d026008026d03a6f26e12e572a145adb5641beb8de86e0000264260dd29a9bc9b84b95ca871db4837637a1b9ec2400f2e01306e92b0a6f26e12e572a2476e41be37a1b8f61200795009837796a6f26e12e7f72a2476e41be37a1b800004e4c1ba6a6f26e12e57faa247400c28c26e12e4545506269b63d20011881906eae37a1b800004d85ec2400f1e01306ef3726e12e454550a2d800022f0320dd8f09000a4f0dd41b98f120013217820078d009837635ae4dc25c8a8aa1c74d800022d0320df86ea0dcc7890009e2f0400f1601306ec5986ce12db641be37a1b8c1b9c730d9c676d81d31f5a9b394e8a5881bf837281bbd84801e14024794d00000026a0eaf17c3dad000002660800005110fbe0f099ea454784eb600008f8320dc00004d1e1ba8373c1003fd01b06ed4f8fcf12adf1f9e6740328c5b1ed34da41babc37506e306ebd363c25b6036e3e9b1e33a0024ec0b63c65b720df1ba3730ddf3d816d6c2e7431e24002642250a6a680369529eb45e5504c4edc837637a1b800009c860dde311d504cceb60000890c837386ea0dde0801f38098372a874f4d36d20df1bd0dc60dd85d019312d8000228c837386ea0df5e0801f180983750ba0326676e41bb1ba3730de8d7056a6a6a75a1428f1434040de9545f06fa28c0dc0f1469242a98d1ba2643e0bffde2560a485531a3744c87c17ffbc48c1490aa6346e8990f82fff78930f0dd41b8306ed5b4f024d540900401290592156d3c19525242a98d1ba6643e0bffde24e080db5c2ada7853ada41bb1bd0dc00009508c1ba48b0ab69e14b6c92154c68dd1321f05ffef1261906ec6f43718374a645855b4f0e759f0dd41b8306ef3a768d6e41be37a1b80000962306ed20829d38c9a00c61b0414e9ca5ba0741032a729d490aa6346e8990f82fff78910b70dd41b860dd83e8f091a440dfc1b940dc4103e8f193492154c68dd2321f05ffef124406b74103e8f29490aa6346e9190f82fff78949828dd040fa3ca75b606c0791312346085140f22664d6d520dde37a1bb306ef528a0791352c00001445b20dde37a1bb306e9b94503c89b9db6e41be37a1bb183729d94503fc84c11d241bba1bb306ea5a5b0791372db6e41bbc6f4376306e53b292d87209823ac28dc643e0bede1c4e8009e51b8c86417dbc389d001170d517c5065c680001230400009682c79200123042d514d5695b036a3aa6a9329e00005185ca7800014c40cd3c6a809d6ab050635404b94f0000292c165063540ceb6c792001221483778de86edb306ef518e68096c0000962906ef86ea0ddb660dd91b8c7340ceb9400012e16163053012cc0db3c608a3429d65483778de86ed98377b5e28d60cdb09d5e69ac18276ddbc0966f28dc64320bede1c40800b906ef1bd0df5af2990c2c5824898372972dbb78339b0a37190f82fb7870fe00228376306ef96dd5c5ca74dd0dc306ed58a34d206e7e0dc94606e10ab34d1993004013c655386b025a33260080268d049c35833b6dc83778de86edb306ef2e4843655d78d43203c8021d6de51b8c86417dbc3873001906ef1bd0ddb7b09003c84c1bbc8d9575e350c80ea60d135b6146e321f05f6f0e1c400641bbe1ba8376de0801f8983762f0d9575e350c80ea60f16de51b8c86417dbc386f001d906ef1bd0ddb7b09003d1306e6cf0d9575e350c80ea600876db6c15d9e1b2aeac66a1901d4c030ec580a8dd1bd0de86e972960070d6002e300ab781a43721b80007c480220dc41ba5c900386900153a2003dc20056f8340003e1c0146e8dd481541ba8374b94b0038670010000f6f8013c3486e4377c14ee2004538040003e1401906f20dd2e4801c32800a9d1001edd002d8d0081b98a182f0df41bce0b60dc7340206ec694c848336098202c694c84833609883c37d06e000027280d8371c22b6307c94e3e2005517c450001546327c14e3e2005515486f8dd1bb1a532120cd827c2000027f02c37692dc26ce9183e4a635c53213ff760acce8f8b1a53213ab360acce9193e0a635c53213ff760acce8c694c84e0cd82b2437c6e8dd8d29909066c13e81000013a161bb0df36101309140002b2d29d1001ed3002c3761baa0001ed300360dec1b85baab04ed9f053b880113601c6f8dc000113601e1bf0df6616d22eb0cc2450000aa254437de1ba37634a642419b04ee0400004f1306f42b756ad4cf09140002b2d10df86e0000268983736ead7fd54edb1f053b880112a01c6f8dc000112a01e1bf0dc636aa7eb0ce8040ddc37d06ea82d83714e5361250000a22f9460a73e2005115486f22e3746e00001378161bbca093b50928000525f28c14e7c400a480000526327c14e7c400a490dc000028e0e3746e00001368161bd0a093b75f128000a30b290dd45c6e8dc000026b02c3727d0a7097c450001596a9d1001ec1002c37540003d82006c1bd8370adf429c6767c37c6ef86fc37d88adf5f8ce53b3e228000acb4206e000014e1f06fa0dcd6fa163aa9db1f053b880110a01c6f8dc000110a01e1bf0dc655be6ed0ce829d1001eb9002c37d40003d72006c1bd8370f9d0d38cb5b0206e00001421e1be8372cbe7434e538f86f8ddf0df86ee2111df3a1a739d6d8103757c1be8372f9d0d8eaa5b1b3275af9d0d8eae76307c94e7c400a10be2500014218c9f0539f10028424a437c6e8dcc375986ce12848a0001597ca30538f880159d8c1f4539f1002988fa140005311fe9353573ca77adf053b88011d40786f8ddf0df86ee447a4d4d5cf39c30dcec1bd83707686ea6dde023bab67c14ee20047101e1be37000047101e1bf0dd9624d5cf095117acf829dc4008de02e0df1b800023780b837706e000014212e83573c6761b800005315837b06e2b623573ca7599b0ddac1bd8371b86ae78cb33e0a7710023480b837c6e00008d202e0ddc1bb0aee1ab9e53a6d8135767532db6c0ab2835767553a0103770df41bd8371d6536307c94e7c400a70be2500014e18c9f0539f10029c3ca1037e1be8372d6542450000acbe51829c7c400acec60fa29cf88014a11f428000a50ea7c296b6fad183e4a73e200518416c3d25609d9be0a7710022d80e37e1bbe1bf0ddc88e0a756198c1f2538f8801597c450001598c9f0538f880159d106b65609de9f128000a220ba29ad958676678df86ee1bf0dc64535706ac53a6f50ca5ddb00000a22d00000284253e170dc0001e8500360dec1b8ee9cdd3608bc56c076debcdd0d45f322a88e8e2464dcc61b80003cf6006c1bd8370d769ba6cc6fc3770df86e89ae64d601e15cc813b09500009d0be51829df10027434af829dc4008fc0e37c6e00008fc0b837e1bbc2bcb6ed3126c25400026c2f9460a77c4009b0800009b0c64f829df10026c2f829dc4008f40e37c6e00008f409c0ddc1b800009b40887e9b769a9460f929c7c400acbe228000acc64f829c7c400acea9d1001e71002c3761b800009ac0800079c40084a1fa6dda6e612634a6424a66c1544c694c8480cd82a8886f8dd1beb0dda0a1f44526d3047709140002b2d10df1ba3730dd865956825ca76d810b2c20ed6453b228a7440079a400b0dd86e30a0001e69002335f128000a70f2be0a77100231038df1b8000231027037706e0000261022e8ad7c450001544a90df1ba37d586ed0d6e9b990df1ba37634a6424066c154586ec3aa25809c10dde3746ed86e93ae2ac139990df71ba3730de475142e13b5990df1ba3761b8d671d5c6736c09353d71d5ca74d8437c6e8dd561bb473d2d6c21be3746ec694c84819b052586ec3be6a413a6c21be3746e61bb0e644b84b6db3627f39912e33a3e0a771002360e37c6e00008d827037706eca1c8a68cc86f8dd1baac376866e4d66437c6e8dd8d2990903360a4b0dd867cf902759990df1ba3730dd873845c259b63627d39c22e33b183e4a77c4009b0be2a00026c3193e0a77c4009b0b2be0a771002220f0df86e0000888208bae9a1183e6a77c4009908f9a8000990aa5d29135128c1f353be2004f11f3500013c40000292c694c84819b05269a5226a274060e1226a653b50e1226aa74027736a24d00076d3b9b532a5b4ee6d4ce90dc86e0001f7c0320de41ba5c9003b7e0054e8800f1b80160cbd3121a0206eb0ac82b837d06fb82d83711dd0cbd35234040dd8d299090cd824b80b1a5321219b049205c1be837000025a80d83718bcfd183d3044d561130000a30b2a8a437e1bd0dd8d299090cd82470200004950161bb4b3179fa307a618a53634a64270cd829329c22c694c84f99b0508653634a64270cd8284329b1a53213866c1430486fc37a1bb1a5321219b049301000024502c3761ad98bcfd183d3147529c22c694c84f99b053194d8d29909c3360a6329b1a53213866c1410486fc37a1bb1a5321219b049101000024302c37619d966a1130000a2200001444000029c2437de1bd0dd8d299090cd824102000048f0161b95ae960276c94e8c694c84e59b052843fdaeaa6a33a4a6c694c84e19b0518486faf0de86ec694c84866c122c0400009682c3799df126b40000284243700000a23c37a1bb1a5321219b04ac1000024480b0dcad7c481329b1a53213866c14c486e0000149e1bd0dd8d299090cd824380b61bd09d044813ac94d8d29909c3360a23c37a1b80001270586e9f26d425b6253a31a53213966c149647daf936a33a00949f75b5b088c0002a8aa53a2003c3600586ec375837b06e18faac13b10ddc37a1bb1a5321219b04ba040000970b0de66bae5609c10ddf0de86edb0de67185d609d0d45ef47b609511d1b7f47b619d90dd4373bbee8f6c53a621bb86f437186f04ebe3db0cb621bb86f437186f44ebe3db0ce8081b9c1be8373416c1b94e51b08b000098822290de45e1bd0dc000049a0586ef43aa4e126c22c00027c2000027c24a43700001370786f43700001258161b9523aa4e32d844600015455040dc00004d41f06e503729691d52729db6749c400051114d2c238ea939cecc00000a486b52d23e31a739d3653a2003ffc0161bac1bd837148e8834e52d6de0ddc1bb83704e91d1069ce76081b800009b09c0dca06e2650cf1061c023ac040dc97c1b940dd8f9c29c64d198d1f58f9c29ca5a4370000134786f43700001290586e58d63e70a739cc30dd60dec1b88963cdd187008ec22c00026424bca437e1bd0dcc37438e1b38c9a6e13600013c49880009d08fd48e386ce52dec26c0002689310001361367c86ce33b361bbb06f60dc5a2f21b394e981a636709358c24ed263671966d81767b498d9ca7402d4d9c24d366c375837b06e093536719618253493536729d010373837d06f60dc8f28d84580004d415141037f06e503743ca6a1130000a63ac26c00026608653fdf0f6a1130000a2200001447613600013104000005084f9be0f09db86fe0ddc1bb8371b457c1e33a6422c00027420ba3be0f096422c00026c2c28a3be0f09d4226000144550e6a20f096e1430000a481ff3351078ce9908b00009a20ba39a883c65824e39a883ca743085f23da6b6cc1addee4784b0d4e8800fc300586fb60dec1b8437b91e33b6db30ad0dee4ceaa7611c0002520c8a70aa744007df802c3761bfc28a6a3484b00009382488000914088afc5ca1312684b096000125049100012181000013e1da97284cca111800056755e1bf0dce06ee0dc0000964089752e509a9a226f4114ba978e626e69752cf2a26e740000009582e92cb9426a5b10df86f437d61bb4bf4965ca13739b10df86f43730dd8be92d6100c9823a0488000928380b934d004efc1e409537e0f204e827728d00b96fbb4d0d4495b6e094e980000ace80000288b86fc37381bb8370000241022595b6e198ce80002920494b65b6e29d0c0c52d77ee1962b865aefdc53a70df86e7037706e2c946832adf65a68d886fc37a1baac3768aef32096c437e1bd0dd8d2990903360a4b0dd85faef3219d36c437e1bd0dcc3761aef025c65b6ccc27435de04b94e9b10df86f437d586ed1681641268d886fc37a1bb1a532120cd8268b0dd865b40b2196d980b6796d02c8a75b621bf0de86e61bb0da0412e326b6ccc26cf68104b94b6db361b7633da0412e73a016baa8d0f142b6eba6ca7800014455844c00028424a21bb837a1bd29837688db1a894a6c694c84e19b05258d2990903360a4c22c694c84999b0531634a64240cd8298886ee0de86ec694c84819b05184c1bb0bf1b63533b0898000511544376e0dc60dc462aa3532c6c4376e0de86ecc1ba43f18aa8d54eb6086ee0de86ec694c84819b0511306ec318e4cd4cb666323e18e38d33573adaa21b92b837a1b8c1bc0c7c90ea65b00000a4c22600014910dc0000298b837a1b8c1bd0c7c90ea675b043755c1bd0dc1f9742725f6eab46d10c050b621b80000525c1bd0dc60dc78fcba1392fb755a3688603875b844c000288aa21bb837a1b983707e5d2c97dba60da2180216db850c00029207c10fcba592fb74c1b44300c3adb601f974b213f6e98368860185b602cb87e5d2c84fdba60daa0061d001c5d2c9743baa11a2183c4d0093e5d2c9743baa11a21806169b0a4527cba592e87754234430143832a8a7e5d2c9743baa11a2180e1d53a2003d640161bb0de78156405b06f60dc35281a4c0b8df1bf0df86e0001f3402a6d4a0d000081100e37c6ea72200408805c1bb8370000f960136a50d020df1ba37485a41586ed36a51a020df1ba37634a6424336094e02c694c84866c1238161bb11a94d0106eae3746e000048a04000094a02c3736a541b800005271ba37634a6424336094602c694c84866c1218161b9df356eab089800051859641bb1a5321219b048207c1ba837514606e1a53634a64270cd829329c22c694c84f99b0508653634a64270cd8284320dc00009783e0dd41b8000050c1181b8070ba94e11634a6427ccd8298ca6c694c84e19b0531906e00004b41f06ea0dc30370f45698c43517a6d57bf409dd520dc00009383e0dd41bb28c0dc7b2b5b346e8dd4e440087602a0dd41b80003cfc0104dedbb3106e906f20dc11deec13a6cd1ba376a0dd41b98dbedad98837106ee41bc837313daec13aa94e04400a1084a2169aa53634a64270cd829329c22c694c84f99b052529a98d714c84e3bb0531253634a64270cd829883d34a7bacdb46e8dd940dd41bb60094f59b620dc41bb481bc8376c760826274027353d61982d78608de019304740837c6e8dd8d299090cd824080986ec6d4a34041bf2e3746e4d4a680837000013a1c6e8dd8d299090cd825d0261b939356a9c04400ac9aa9ef3f26a13a70f53519d1a736b3519a7011002b26a84536b3529d820dc41b800041901906f20dd2e4801ca5002614f963a94ec22c00026a0a8b20dde0dd41bd8a303719a844c00028424aa584d80004cc11fb08a844c00029880000531d00000518613600013104d0709b0a1800051135fad4e10130a180005259b453840ce830552b84d63294ae13740c3709ad056ccd8404ec8dd1ba9c88010140541ba83701349b0819d6cd1ba3753910020180a837506e0000f070047b29ad98837106e00010040641bc83729d1001e0a008dfedad8c6465a1abec33aca53822004c410452169a9a0000264308b000099094e088013e1000004f84a9ca7ad800009d0c2230000aceaa8dd1ba9c88010c81281ba8374b94b00390a0040003fe8044b3826276c029756226676a704400990820dc41b800042a05206f20dd2e4801c81002254c4c4cce9b68dd1bb281ba8376c0129e9a6d8837106ed206f20ddb0a8209896c03b55041333a027353d34302ae79805132cc2952304710e9f60c471d01037f06ea0dd634041be3746e61b956680837c6e8dca2b0dcb4e980000acec2230000ae3ac8377837506e303702e1611180005674196e9371c2230000ac948f9b4809d0559303376c68dd41ba9c8801090541ba83700007dd0089568604ef556a8dd41b941ba83702613c8276c106e906f20dc078313c8676c106e1037906f20dc18a12790ced820dc206e906f20dc13094670ceeb089800051859641bf837506e303709cad29000014461430000a1090f9c9db0a1800053139f389c27406824ed663f72798ce33adb3506ea0dd4e4400822a0dd41b80003e48045b4ed6d9840dc206e000109906f20dca744007c7008346d384ee37c6ee0ddc1b80007ec0b7a3da0d58546e8dd41ba8374b94b0038960040003e18053d1ed0d145114000452059815de9e323400002460b1a5321219b048c111400044e0713182bbd3ce4d025000011281243ed2306e74f031531000011181d408fb48c1b9d3c1465360000567408708fb48c148de9e0e3ca11f6918291bd3c247410fb48c1a82e9e0a2d1516047da460d4174f071811f691837e85d3c24708fb48c10a6174f091d030bece091a29412522fb3864d0000026c2358fd22fb38a5b1e8254afa45e920744766052be916e5240e98e8c6173f48be96d8e58ca67e917d2db1ce84a45d479c5268d206e7e0df41bb181b87e91751e71cb6041bbc6e8ddb61bd0fe916a3ed6008e84c34007178a3402235e69a36a9b27638ef025b94f00002926c96a638ef0674058c966f065b30b698c966f0a751ba37285506ea0dc2c0aabf5d03441b883753a2003c60641bc83729d1001e24034b5da89068a744007840f0df86e0001e10285b4b5daa90d728191916d2d76ae469f0539c400950be0a635c53212fbb04a8412a964ad2ee54089aa80000930b1a5321219b049840852592b4bb95062a4000052654c0000a49f0539c400910be0a635c53212fbb0488413448964ad2ee5418e9b0408c964ad2ee5428b4b0a08c964ad2ee5438edb619411921d4ad2ee5448e81325ccd772a04468069a964b99aee54189a6d40c872592e66bb950a2c0000144740831c964b99aee5438e3636e716259187335dca871d0633823dc21d84a3030916b663823b846c2a6018058ed9b106ef86e8ddb306e966382399846c2a604920f1d106e20de41bc8374c0d041419306800043e058d29909336087c084c34040dcc5085d06eb0a303718d01037634a642433609782c694c84866c1210741b800012481181b87a29aac226000146165634a6424cd82190220ddc1bd0dd8d299090cd825c200004b41306ed0ade9a94d8d29909c3360a4ca708b1a53213e66c142194d8d29909c3360a10800042e0441bb837a1bb1a5321219b04ac10000254260dd86bafd0274db106ee0de86ec694c84866c12904000093098376174df4096d8837d706f437634a64243360910800012704c1b8b5d37d0676056ba68e6a53ac000083c08837706f4376cc1bb0d799204b634a6424cd820d02dc1bd0ddb306e2daf32419d010376837914606e13946b6c694c8499b04120441bb837a1b800009509837683a4ed35b634a6424cd82070220df5706f43700001261306e29749c25ad9206e00001445e06e503712d2e938cec14b08ee9394e9b607f49e1b38cb6d828e93c36719d010376837181b81e51ad9206ef037281b86a1ed34db01653a8784b6c3533a750f19db106ee0de86e306e5199adea1e53adb1a5321266c1030441bb837a1b929837694d469b0000808220ddc1bd0dd8d299090cd8258983761eea7a69b72634a6426cd821c202c97709894a93e0000548653600005485b7380008508136f741313adb106ee0de86e306ec61d3d1adb66c4c7412a0c9a935b6cd836dae825419372db1a5321266c104441beb837a1b9837489ed7413226e76d9b09539ae84b822608e84c1bca20de45706e1837786c600011a10262b146c600011610c8a559a6b6a800022420638e9ac096d9b31fa38e9ac19d6d820ddb837a1bb306e551d2e9a0cb6c106edc1bd0ddb306f451d2e9a0ceb08376e0de86ecc1b9616286b08376e0de86ed983747459a35b081b9e8376303710ba58126810373d06ec606e1585d2c196db0c79b558590cb0e7410376837630371a94359c1bd0dd983772b568d0206ef41bb181b97cad424d1b6094edf2b10ca5b66289dbe562194e90dc86f540a20dc41ba5c9003a24015e1c6a70990340003e980686f4374b94b003a1c01508e35385483486e4379c140003e880641bc8374b920074280353708e36610221ae28c2800023280e37c6fc37e1b860af5d4dc238d984188d000024a08000120817c68000928200008c6038df1bb837706e0000481012df53708e36610a26aa4a000091824900009782c694c84819b0508495071b7d4dc238d98438a924e000090824d0000968329b1a53213866c14c653c0000a62844c36fa9b8471b30891d02480004ac1634a64240cd8288aa768dbea6e11c6cc2245340002520ca6c694c84e19b052653c0000a49d4d32da9708e1a6102c744e000093093400024e092e32dfd4dc238d98448b44e000091093400024a08fadfe813a6e9cdbfd06606edf06e181b874936ff429cdb21be37a1b998376174936f945ce7694000113c071be37706ee0dda15271468064e29a2a033d14e6a92c694c84819b05240a3d14e6e8071c94e04b0d85b48e4a706740c1c51acaf8a80009c8322b1be37706ee0dd12087024d4e00004c84f9a80009b822a2f6490438329c00009e27cd40004d4100000292c694c84819b052547649043833a9c00009a2183549043852b750d52410e1ce8df284a8c961cd346df1500013a11f1500013c4fb0961c0969b00001361000004d12530961c19d8c2ea454e3833a183296adb049a1b0b296adb0cb612594b56d8a74042413b4864d0c19212413b48a54241891ba6f5ced1c502a00684835851b8c89bd73f6f140a801a120d4946e3226f5cfdbc502a00684830a91ba6f5cfd1c502a0045482484edc26e98ebe340004a4191400011181e1bf0dd7551a1f2a00024e08ca5fd54d0f950001250400001321634a642419b04c85c29d75a2ac59450d44da4ae1b4c24320a3fffc78500ad8570da61213051fffe3c28075a5bca91a2a6a5ca6c363071b80292b9464321bb838dc01615ca32130ddc1c6e00a5ca82c20e37005a50c048f3779d060d77cbb552680d5b310d77cbb572d0000014460510eff2e5408ed990ddf0de86eec1ba48510ee17572a0c741221dea4ae5408b30510ef52572a0c740819b5da991a001e8c336bb5526803531866d76ae5a190a48619bb95023692b86d3090c828ffff1f680ad8570da61213051fffe3ed0129490c105bb834451d78b8df1bb837706f70ab0d8a00023a0810c9c51a62c500011b040cb539a6800002620950cacb1db38129f080000292c694c84819b05240000050868b1db3813a000009d082c76b65832c000011304d32471dad9614c1bb1bd0dc71c76b77b639d02c76dfb865a5f1c76dfb8a71aac76dfb8e7460000890832464ce049a3600008e211f8c99c196b60a695f8c99c29c0cf282ec64ce1ce81349434a50648ba5a34000024c2c694c84866c12610918aa41268540c91c62a90ca92c694c84819b05241491c62a90ce83a1b860ddc71860a914b6cc20dde37a1bb306e55f18250498a811d02439b512358d98901150e6d549ac6cda4a08a8736ae5b3041bb1bd0df4c1b9514504a05315023b3041bb1bd0dc94504a05102a831d01730d050a2634328e2b266800001321634a642419b04c8400001350677153a600002a8b1a5321203360acea992f73749e9558404d080004e68c694c84933609c94200013e18419ee6e81058a69b041bb86f437d6c1b956b166b6083770de86e000014476c1ba76b1604c0dcb0370ed6ec78ce9b041bb86f43735b32e12b1dad99719d04ee534054bbff76a92c694c84819b05269bff76e829b8b704b60837e1bd0ddb60dd8ab3716e19db3106fc3746ec60dda6b3711e150b9d003ba4a34050e7520934150c91873a90ca92c694c84819b052452461cea433a024618a86914b6041bb86f437db06e551c618a8691cec083770de86e46186502897011d106e20dcf05906f20dee0681770680003cb01c6f8df86fc379857ac34e28000792038df1bb837706e00008c40ac6800001250449229a2a4ac694c84819b05084138ae49a84e400029309c800053184d8d2990993360a62083cf59202740257d9a04a1390000a4c26c694c84c99b052407a7afb3419d1ae37a1b860ddd7e9604b0083700000a238de86fa60dcaa1afd2c19c020dde37a1b986bf732e53a020df1bd0dd983755faab51966c10377837630370fd7eaad4a74055d251a0c5175e969aa9ba53642c75a904a926e53c0000a309b21a78eb5219d54d9b2831d6a432a08000524d9b21e5063152d239d361018c1a548a5b3648418c1a548e740b196fa90cb66c869e32f99691ce818b6fee9049a181925bfba432da7475fdd219d386fc375d543404eaa340652db6eba68000002642c694c8483360990d9db1a896aac694c8480cd82a8825259db1a99d80e947047cf4bbb950e3f0de86e5837651c11f7b2eee5438e820471cc5ddca83134db106fc37a1baab06ed270471cc5ddca8516cdb185db38238e62eee5438eb66106fc37a1b960dd88e08e398bba82a8716c364de9c11c731775055123b8df1bb837706eb0340e983450504c34040dcc5085f06f10a303718d01037634a642433609782c694c84866c12107c1b800012781181b87a29aa804ac8ade9aa48129b1a53213866c14c5b77afd0275b720dd8de86e0000252098379046bf4096dc837637a1bb1a5321219b049c1183799651afd0675b4837637a1b80000928260de42b07b025ada41bb1bd0dc000048c1306e2bac1ec19dc837637a1b860dde2b74d07b0a74040dde0dfc5181b84e51ada41be37a1b800009509837683a4ed35b4837d71bd0dc00004984c1b8a5d270968881b80000511f06e503712d2e938cd2c23ba4e53a00da93c367196c086e3ee34fe3cd9ce74040dde0dc606e079468881bf837281b86a1ed34da41be37a1bb5306f214ea1e12d6d20df1bd0dc00001444c1b89e9d43c669e11f50f29d006ba5d173c65a2206fe0dca06e31a551c5cf39c0212208f5f9c5de063ada41be37a1b929837696d4f469b4837c6f437634a6424336096260dd85b6c2624d36c02c95b6c26652a4f8000152194d800015216d809b7826c26675b720df1bd0dc60dd8ae064c48d6db3098eae064cc9adb66c1b6d7570326a5b4837dc6f437306e913daeb61353b6cd84acf6bbca126e7545064de50d000044c1634a642466c11304241ded1acad9b2521057824d8cb00004c85b3646cb082bc32d000013c5b3649e58415e29d6cd8b93c60c20af1cc38bd08411e00475b09083fde1934d98592c20de0cb66ca596106f0674906ef1bd0dd98372a37bda1a483778de86ed98374eb778246874376cc1ba85d6ef0c9ad9206e7e0dd8c0dc4b0badde296240dcfc1bb181b856585d6ef1cee2f217d0bd86ec2f4382b8901a43721b90dc1405106ec900ab6118460e1b82206b1be37c6ea58c4938e8c7b1c00f0dd4b189271d18f03005481c846118386e2883443721b90dd58140003c0401906e0001ec500267e872118460e1b9221a637c6f8dc00011520152c6249c7463d86005c1ba963124e3a31ffc026a7d0c84c4c07170588d09171b90de86e382b0dd88629f432131301c5c1a268000009b82c7050009b838dc86f437000013140586e9047b58e0280056400004c301df06e1037d06f60dc45008f099d30000159d7c450001545561bb0dd4b189271d18fee010000f5d80125b06e11545b183e4a58c4939e3a32b3193e0a58c4939e3a32b3437a1ba963124e3a31eb90020001fd403a0df50e4b1104ce980000ace9437a1ba963124e3a31eb70020001fcc03a0dd50f41d104edb666373935afde1e729e674c0000567415f06e103725028043c4edb6e3721ba8371837a09dd010f33b0086e6c4c500f228f53b0041b8f5f41c1e451ee672d714c86071609c40e3721bd0dd86ef214063427431b90de86ef0ac3741e534000004da04c5f06e1037d06f60dc4795af88a0002a8aac3761bb0dd4b189271d18fc2010000f5280125b06e1dc3db183e4a58c4939e3a32b3193e0a58c4939e3a32b3437a1bd0dd4b189271d18f518010000fbe01d06fa852683c274a1bd0de86ea58c4938e8c7a840080007dd00e837542d091e13b6d9872475fbc48f29d1567dc7e789dc8ee3f3cce8e0ea3f3ccedb1b90dd41b860dde110751f9ea74f8940005115586ec3752c6249c7463e88040003d2a00696c1b868c1f252c6249de3a3293193e0a58c493bc74652686f43752c6249c7463d260040003e780741b8000051840185d1437a1ba963124e3a31e910020001f3403a0dc94592b5b6571b90de86e61b96ab2ddb6f837081b836c8c8276cd874d424f04e835f06e10376513d5a9e8a4fdc6ee0789d6db03a7f9fadb66c1b531f8f13a06b8a643038b04d1c6e437506e60dc52b83e9ea5b601f620aa570f4f047418e0a0013181185f06e10373cd0548c9f052c6249de3a329c3cac8d496381400292464f82963124ef1d194a100000a50d23d008e62b4f88a0002a8aac3761ba963124e3a31ebc020001e73003ad83705fccd8c1f252c6249cf1d19598c9f052c6249cf1d1959a1bd0dd4b189271d18f388010000f5a01d06e0f9f9809db000004dc1c6e437a1b986e537b23209db007fbcb170f33a03dd15b09140002b8eb437a1b80003d280741bd288b74ddb6000027c38dc86f437d30ddc13c5d013b6d8dc86f43730dd853c4d078ceb300001361c6e437a1baa61bb80a6418139b1c140026438dc86f4376380a0015930dd845223830676d9886e68a0ade1cd2a9e74021851a0789cc60431a0799d0f171b90de86ec374d4a69f128000a22ab0dd86ea58c4938e8c793008000795c0092d83700f26a128c1f252c6249de3a3293193e0a58c493bc74652686f43752c6249c7463caa0040003c880741b800005310883c9a8ce8a1bd0dd4b189271d18f298010000f1e01d06ea805523d465b6036ba0aa47a94eaa25004571079251e65c60f92963124ef1d19497c4a000293193e0a58c493bc746524000029206da41e4947a9d181b9860f24a3d4b00690c1e4947b9d62a02520ffca51ea58f8940005240f8940005315483ff2947b9d1e37506e183700ffff328f72c03e250001492707efb2287823adb306d96f121e65b1b61279aa121e675f1500013212561bb0dd4b189271d18fdc040003c7600796c1b8f33da6c60f92963124fe3a3278c64f82963124fe3a3278d0de86ea58c4938e8c78e40080007ea03a0dc00004e8427c8f04a748c1f252c6249ff1d19597c450001599d2327c14b18927fc74656771b90de86e61b8c53e478676d81bd629b27cf14e9437a1ba963124e3a31e330020001f780e837d45e24f049a6db1b90de86e61b87ef127865b660ab7bf7893c53a6a0a589e5f8f126b8c1f252c6249fc7464d17c540004d18c9f052c6249fc7464d1000013471b90dd41b8c1b8af97e3ccb1f1500013903e2a0002642f51d7cbf1ea74037cc9ffc79934c02f64ffe3d4b039944c9ffc7a9d6db1b90dd41b8c1b8bc4fe3cc9ac607aa6f13f8f52c6d84956c84fe3d4eb8ac3761bb0dd4b189271d18f5c04e16c1b83630c2435f052c6249f1d19150686f437a1b80007aa03a0dc0001128126c23630ca4684a4500011304dcf9b08d8c339348c9f052c6249fc7464f10f92963124f8e8c88826bcdf6843461808a68b5140004784c74df6843461818c64f82963124fe3a32720f92963124f8e8c8d0a8d364ad0868c3031d33095aa5a10d18602268a81af1552d0868c3031524cc1528aa96843461828e8606719b54b421a30c14598455619bf7868c3031d50de86f4370000f040741b8c66c618c8682024a33630ce46806d58290668c3011343514a084b48907822d0321450425a4483c318514109759920f147431c37194a08433a44814928b3386e514a08433a44814928eb8a064c34f82963124f8e8c8a827c18e52c6249fbd1915040771a000044c131c5000898213347c14b18927c74644413e0c72963124fde8c888213a8ac7014002a43a4be0dc206e13f5371c05000ace9c0dd206e67344e13b6cde1b8837506e60dc4ff86ce33b6dbe1b8837506e306e279464d9ca76d9c37106ea0df4c1bb8cf283c274e06e9037339a173c676d9c37106ea0dcc1b99e3295cf29d04de50d00c9bca3408a13794d03565f06e103701dbdad663c72f04ed800009b0b7c37106ea0dc00002988c1bd00268e5e19d6d80000990be1b8837506ea8c1bb40e0e9c25b63106ea0dc306e9d1c1d38ce80e06e903701c7c784b6d8f86e20dd41b9837287471f1e33ac6c070cef69ad9b026de66f04b6360e71719bc13b8df1be3752c6249c7463f1401e1b94d574f1206b0dd86ec374502d83700c655d3d48371be37c6fb0aa58c4938e8c7e0802e0dc9ed08c57af04434e2841b8837106e00008e4090a28d14a2480004941678214d34000009b098e0a00136124800048c17cc10a04be228000ace8000048413565cc10a0ce85973dc91429cda3ecb9ee18a2873b106ea0dcc3732a61a632b6e00c74071c10a049a36000012c4db58e085065b680000922586b1c10a14eccdb67150963ff6528008e82e342971b8837506f22b0dd8a98a68000009b0b1c140026c38dc41ba83700001370586e8ed335a1532caea60274000009982f06e5037181b895d0cf0338e02800567492baafa0ce600002738dc41ba837186ec32ba39be853a18dc41ba837a561ba02a2d3581a995d044412a2200000990ef837281b8c0dc5ee822219c600000149523a0808f19d636c229d56b2219636c1ee9755ac88a7466116ac9da68cc1f21ac9c25a660e986b2719cc07298631c9ca7538283201036868000119404c7140023280883c20818c8d05c29b211e1040ca4d0b1400002750292c23c20819ca74c0000567431c05000af092f2f837281b8c0dc1d0ba54db2835bbc26ec0d80f70809db07d96a8099d30000159d335424fa93b7305246889c26280008a6028b1cd0008a6021eb6879c099d30000159d6c000028c2e1bc837506eab0ddc4683dbb37c37906ea0df561bb557083c276000044d01de1bc837506eab0dd8b50b9e13b386f20dd41bb0dc96295cf19e06ed037181ba745e784eaad98e28004470125e1bc837506ea2986ee22c56381400292d80001114058e05000a63c37906ea0dd8e05000a18261bb1890b3759b1c0a001445c37906ea0dc61bc5e3166b6638a00110405c37906ea0dc000029c234c62c09d06be0dca06e3037155ab5b6de99c97655a84ed14000476051639a0011d810f6b876d56a53a6cf86f20dd41b8c3761546ce12d9bc37906ea0dc1a2a36719db302b34ed936729d366e1bc837506e61bb17b1ed6cdbc37906ea0dcc37469d8f09d980c869dfe78ce820514d0638140029a0b2e8be0dca06e3037014568ab30105377220828138e02800567581fc2813b00002230270de41ba837638140028a0b0dc8cffc2813a0638140028c2ca7037c81b9ba9dad55b300000a10f0de41ba83700000a083ab0ddc05421d38cecd8e05000a62e1bc837506ec7028005384c3789043421d394ed8c702800511e1bc837506e30dd8677610e9ca718e05000a4b86f20dd41bb1c0a00146161bc48a8439934a74d8af0de41ba83761b885c9b38cb6cc0d81a1726ce53adb3e1bc837506e61b909f64d9ca5b6db0563a13ec9b39ce9b3e1bc837506fab0ddc613e3c25b3de1bc837506e0000144586e45427c78ced9999ba8a84e823ca740a9c0df206e610e5cf196c075150872e794e9b386f20dd41bb0dcc27695cf296d981b07427695cf39d040a286848a6c0a28d02280000938293429a6b63565f06e5037181b89a14d6cc359b3342813b36c1ac1c4d0a0ceb6660b669d4e12cc0fc58d3a9c675b6cf86f20dd41bb0dca4d6a3c25b66381bc40dc031ad478ceb67c37906ea0dd986ed2385140935b637e0dca06e303703b638514296cdb05b3c76c70a2873a131a66f86f20dd41b986e534c535b36c1b076d3012ccc0ff38eda6067420dc41b8837f8538358df1be3700008740b8371c340850cb8d000009782638500097825cd02b8dc41be83765306ec5dc55258e05000a4e37106fa0dc0000284260de85dc5d0637106fa0df5306e92a8b54477c1b87e51104ed980ecfca023c6740c702800518597c1ba40dccf276b4575667cf1384e05f3c4e33875cf138cc265ee02740ae37106fa0dcc1b8041b384b6cc0dae820d9c675b678dc41be8371837138c9b38cb6db02e4338c9b394e828d146831b8837d06e4a60dd8868a68000004f1783718c69adc6e20df41b800009a260dcab18d0270309958cbb519d032f837481b9ca9da69aa1b18a34a9c25800002923631d31a54e33a61b62050ca9c653a4780004cf01a4580004cf010db20e8e195394e8637106fa0dcc1b85c6ce126b6606c84b8d9c65b60d91598e6571b39ce8502832032834000200c02639400200c02261a18e140024580cc2960be0dc63472810acb9a000004e858e0a0013a1000004fc1ba74c000056761118000551544bc37906fa0dc0000934098376142161118000567470de41be837306e57f1374210a859bb66c72800435017c37906fa0ddb306ee1c9b2c09db86f20df41b800012281306e67a8b74062d9e29a4adba5e1bc837d06e000048204c1bb0cf154c5b600001461de1bc837d06e00004bc1306e63cf376f786f20df41b95cd321838b04aa04c1b81cc9a84ed9b61e3bf33a8ce9b670de41be837183720433cd6db86f20df41b983731c27809d6df0de41be837306e7ed16b6cd8741de9104e863828004c84955d8a6806d762b45ceecd9cb6dc37906fa0dc306ee18ebd813ad800041701386f20df41bb1c280048204c1b910f7669a6db86f20df41b8c1bb08f39fd832d800041301386f20df41bb1c28004b41d306e9b1e73fb0a76386f20df41b800012b04c1bc8363efdbf29d67ca1169ca359c2380004a842115549c24d55980001261060caaaa4e52a4b3847000091083841955549ce75b035832aa5924e72f58290a09555a40e011db6cf86f20df41bb660ddc0e3f4bb081e023acc7dc7b46b0190515b8b0ca4d6609d94515b8b0ce5acc10e28a52e163011cc10251452970b1818eb6e1bc837d06fe29837714e51adb9786f20df41b800012d04c1b94e535b558941ca493b5b00000a4b422600014c41ceb244e13adb605f924e12db6065aff249c675b84000416041527d384b6c06bae93e8c329d6d80e8a53b4d6d928129299c254c5b7bc37906fa0dc60dccb494ce33b6dbd0892d2033ce53b7080008782e0c7680043c10f652c1ea09d77818eb6cc15d7ea99c65b66c28ebf54ce33a045381bc40dce35b6c9422b35b6e11600013c420fb8af5b60000268824fdcddb0324e2831699d6c10714d6d818ef060612db60a5bc18184eb6e1bc837d06e60dda251adb03707b220935b66c1d2b07b22196d8db1ca9cb7e6b752bbc1474260d070b10be0dc61a0b15931a0c50000094832a8a6b64aa5e1bc837d06e000088409837614754d6c00002988000028c3bc37906fa0dc00011f04c1b97635404edb6f0de41be83718370ec6f9a8ced8c6c7bb18a33a94eb6db86f20df41b860dda23245812db67c37906fa0dc306f411922c09d6db86f20df41bb1837708c31104b6d20df41b8c1b96e30c4433adb7c37906fa0dc00011104c1bb0ab5269adb6f86f20df41b800023c260dcb75d204b6db6db74add74813adbe1bc837d06e00008a82306f106451acdb06b6264d358c0fd5e2c812cf4f86f20df41bb306ee35d78b20ce720df41b8c1b9aebc4d2c29d6f86f20df41bb28c1bb44e50d67c37d06e183746e69c246b606c94dcd38c9adb305aae53734e52db303f84b14d98c9a0474381bc40dc0f286b67c37906fa0dcc1b9434b0f091ad98d95c66961e326b6cc6db2d719a58794b6db61a3a9ae334b0f39d106e20dc41ba54b44f3206d0de86f437683738358df1be3770ddd0581c34905637c6f8dce0dc000116c04e3400000487016856dcd07140000485010000135815d8e028005587597c1b940dc606e0742eaa6380a00154528e00012040494ea4edcc076d0e4e13b0dbe0dd206e6f0a4e1389200012d81232f6e367199d30000159d0000028c2c6e20de86ea9837711a0f6fc5648b8f199d30000159d057c1ba40dcea173c26d6485cf19c6e20de86e60dc96295cf19d0638140029c2e5f06e5037181b8162b431c05000a9092e37106f43718373ec59ba54cd28e000125811ed5945813b24800049204645d59458338d98355b245833b6c36b97655a84ec176c63d4674d8c6e20de86e306ec5ec7b5b1b8dc41bd0dc60dd1a763c2766086e2f9a77feeba9d0e52f929a12837f92a98b43a9796e99a51c00024a08fb8eee413b30b8b6db90ce80fefcb5833dbdb904e831b883744fa8866aa4d07837181b8749f510cd5cb5ab1c05000ae2296bd4f51185408ce84615cd865c0c2a89b6b1b8837a1b860ddc1e5ea7a88c2a0c736637106f4370c1bb0bcbd4f516d45428ecd8dc41bd0dc61bb8cc3d4f5118044d4740a45d74684a0ca45d74d000004f131c14002788b8913512d064971226a664b897e5aa9d02ca89a8935b330c85a544d4cb7ac36cb096951355398486986544d5cef8bc37e1bf0dce1a000008e826dc686500002360ae682a8c0002320997b8aa498e05000a4c60001170545ee2e80b2569adb00727256813a195180004441328b14d00000264263828004c86300008f0aed166b3d15534b68b027334a5c22c19c0cd2aea8b06740a8459a6b66f86e20de86ed60dda4b425812db0c1c6cb425833a1438a1a7286425f1c091a000012a131c28004a8492062a3f0fd9964691280c268540c864818a8fc3f66591a44a050a92638140029214864818a8fc3f66591a44a050eb6c10c3143151f87eccb2348940e16c68a06eb037121862862a3f0fd996469128243b66f86e20de86e58376890c3143151f87ec44b234894161d37c37106f4372c1bc49888cfc3f66591a44a0308d6c3e1b8837a1bd8372a3031119f87eccb2348940a134c1143031119f87eccb2348940e16c3e1b8837a1bbb06f35e06062233f0fd9964691281c3bc3721bc8200b42fb06e7006841bb080191f800af601a906e61802a27a17d0dce035a100a6100323b001b81ad7d000404c012178980b8bd17c1402b0bce0d6bd40011440486e882b6140010110071ba3780100420600586e9f86b5ea00089e02437000044f016c2800201e00e3746e10b00200840400b0ddf1ba8c5248593da3619108afddbc4c901914000048b019460200978253d314d0000134519600009882490b17b46c322125fbb7898e0319600009b831929d91002620a50000489019004012d04709699a9c800004f8492164f68d864422bf76f13140400004d4153822004f84000048701946020095829bcda66ea943154e088013a124851c4c88497c2de261808e0699a6a32c0001361232c000131063253b22004d84921472322115f0b78982023c60a6025a2a0a79e3053033a0f38ae829829a7011002b26879cb5c14c14e0af3960aa0a60e754391848845c7ffc644200224858bda36191092fddbc4ee049400012c819004012a12a12ad34d50e461221171fff190f800892164f68d864422bf76f13a810000134494602009309e796d0254391848845c7ffc643a00224858bda36191092fddbc4e604ba45c39984884947fff8fc18014a00009540c802009109e39e5b419d1c8c884576f0c86c00424858bda36191092fddbc4e20448020096238569cd3472322115dbc32190014e43719108afb78713e002490b27b46c322115fbb789bc0ce43728c88457fbc389f0010000128819460200922f3d73812e464422bb78642e00228d4924c96421368112008025278e7ae7067470a6c54001178148534295f1a000024502490b27b46c322115fbb789a40800012381538440091408000092c09f345381100294225a500064220021d29b00002b3a01703c2e986921473322115f0b7898c0927223c6ce0000968226a7488012d052428e664422be16f13081397ee6e9c3702025583704402dd18dd530b35ca2e190c24412a3ffff9270759446e519104aff787116003c37356d57b5859ae5170c861220951fffff292f6b0b25ce2e190c24412a3ffffe524000092824370083770400e224005ed6166b945c32184882547ffffca2344dabed6166b945c321848825477fffe548470dcc2cd728b864309104a8ffffe48c1d17bdbad54000090824370106e25932bb754994f000029200004b8486e020dc000014c68caeddd00002542120dcabbc2b689631bb37288dca322095fef0e1fc00786e529450b44e86bc2800288aa38370e55b44bdac2c9738b864309104a8fffff9497b5859ae5170c861220951fffff292106e02a8e55b4ceb6106ec0937ab6996183196c137ab6a9b70c4a384c8c9a2362a000890e8eb451a2246e322115f6f0e1cc004d8a8002389123728c88457fbc38730012bd38a2cc891c8c88457bb788a229123919108ae76f1144569123919108af76f1144ac22472322115eede22888548e464422bbb7884500ca243220966e0fa88013ef597b27492846c00210c026c54001191c22b0a1882d400a2400c7a40060b8334690ddb0a00084100e3746e582c008020b3002c37e1c19a1a1855c28705880802248095c383346800009040800009540a9c22004820400004850188080223809c38334d14e04400a1834a629906d80041d80481c19a94d8000159d2a054160e1813a29c04400ac8824b070c1994d8000159d02012c1c30676d5d1c12c1c30a71b800002926f86ee68704b07a591ce800ec5336b68b14cdb1a8163281f25cc2746a09b1cc5aa2268b08e3109db1b980003e62004e1b8dc2999e233a01493dc425b6000045604cc0018e3800eacc249ee233b6106e3338493d847a9d14522020089c0bad14685ca2e1b0c2441aa3fffc7c9c009906d80040d805168a686a32a6c35a6a88b4000014215a435a04e3672d4861d28675b000023a08d8f218352096cf490b31b1aa5c8c24422e3ffffe5246d8ddd0c1a90ce82064cc825b6000045c1180031b3001d50a4326643386d9d690c9890f53a6346e322115f6f0e0d4004c68dca322115fef0e0d400422c404011307a71468089c53453811002989a89b2539ad3d242cd4c68dd2322115fffbc5111e92166c68e464422bfbb78a2224f4929c09cc28f4929c19d01497f3825b1adb76a497f38677691437f38a6508d800439010e115850c40d6005101004679b14694e2200469014416905320db00086e0280c50d4c282b0b386048d00001288114e11002510261670c0935b538440093c0a375494000118c0562d0ddca1801c0e800f8ab43859c3065b000024d024375381100292a711002308080000298a9c08801490441bb82007036002a70220053415a110bad80001258121ba9c44008be025420ddc10038190012e672b6a7088012481a1b800005243943003817001131676eb6e86ea800022d80894a0ddca1801c0a800b8aa595b620dd4e04400a4a9c44008b2025381100298a41bb82007026002a70220051417152dbadb106ea7110022b80a9c0880144520dc66e5b5b6c6ea7022005243e1bb7ac46cb04eb6c41beaa7110022980920ddc100380d001538110029c2e3836b6e1bb63837d4681c184ed981f0d038dd4ceb6318c6383096db86e1c1bb2f918e0c67580001250486e0106ee0801c01800a9c088014464f6ab6000048c121b8041bb82007002002a7022005268f6ae8a708801210686e251ca1801dff00270ab600004b8486e00000298e883770400efe8015a5e61dd800012a1106e684713a113b6c383700c073a133ad841b85520dd69c3adb00ba68a5089d6df0dd8706e41a50896d9b61d0500d284ce832d146b46ec000119813e5a1b9457a5a29ad1b92b000046204c00004e8541b800004cc146fb6812f580000531155c5cdf6d0676db6d971737df6f14ec00000525ae6fa99914eb631b6e37d153865b6db6d8ed26fa2a714eb1bb0d8d1b9464412bfde1ddf003c37493f6dd35ba1bb6625fff969966c0d8d73827a81a0475437019c11c110a935b305b5670470442e5b6f1bb1c376f2f54e09c200408e8059943401c6651a0ca4a9d3369aa8137962448d86441abf76f132193ba6612a4000052654c0000a48000009e24e1274cc274000009a240e374cc65b0549438dd3329d330e9cd9849a14e04400a225560dc474e6cc65855363a736653a286e60474e6450a96db05b8e9cc8a173a045952e1b0c2441aa3fffe438458943581d18946b305d3e62d35b541277cc425b32537962b225c36184883547ffffca49219df3119d678dc0e1b8d4f0bdc465b36cda6199cd27ee273a740a437c6e8dfb81586f16941b982c2000206c024008021d402560535a121a00008e203080008190094e2200471014008021cc02c6be0a6b4a46878a00010e2016850006242002382a8c26be0a6b4e4d0000013d0400021bc02000026b02a7044009e82000c47c00400004c5011a84df86634022a7011002b42c37da50000130c06c1b815509bf0cc680c76323000054c129c04400ac894942aa137e19975428e84523230000571154aa8434fc332ea871d538880119404d1b9437728600767400eab054c210d3f0ccbaa2468370726b3b9aa9e115850c4318045e66cdd5686e728600765c0085a61d8ba024376841bb8200765400acce0a422632300005674106ed520dc86294227408b850a94266500008ae02929d44008ae021a0cd3632300005674c6e3837008069426700d5399034a153a000010a601e5242992534186ed400004ce06c1b892568179ca4b76cd1b94375b86251c26464c840000293415692dd0286e0cf87506ed2d43138e132327e091c4e844fd947439d0a9d030dd60dc0129a295c37116d80425a0a7011002b8b500061e2002292db008ce8060e52db0094edb46e286e381e1ca5b60139d8c8c000159000047204437020dca1a4b6c276a9c00008dc0848370d259a684ed73a0a70220050844a05e69c08cbd6daa8dc00000a6343772860075ac009c252f34e04a76d886e041bb820075a400946304bcd38139cdb21b8106e28ca5e60650273adb621b820dc512f34e4ed52db621b8c41b9425e69c9daa7414e088013e17289ea68d417a7aa888d6a64fdda9c440088c0b46e00000990d0dc70b470fb16a9d01bdb6eb5f3d8b44cde4b2f5a674000040301394a79a000020080b5000009d09ea22a1bb41b0bb6c0001150486e08371e4b80dbadb21b8106ee0801d4b00299ce56b6c86e241bb82007524008b1676edb604c94b2704e81dd29a050dda8ba568e335d6ed886e3106e1a9cb0d0f33ad8000228886e0837226c836b6c00011910dc106e50d906dd8400041204801004018059f1d3c486800010381914b2a8713090d838edff903812abe3a7891a000040a0400009382920caa5c4c24360e3edff92704b2a8713090d838edff9028150433e3a7a935b0000087a02a80030ad00125510433e3a7a96c920caa5c4c24360e39b7fe53150e26121b071fff1855800a4832a9713090d838e6dff9492caa1c4c24360e3b7fe43b0116bd8219f1d3dce8370dc60862c4dd3dcb60c3758371f0462c27d7823ad81500867cb4cb6305eec10cf96a9d0d4372a010c6812db18dc0000149e1ba23d0431a0ceb66c0b4086240c65b6d90dc106e409604d018ceb0628c7d9d3cc8d60d84dde3ece9ee4d1aa8713090d838fff8c25400596550e26121b071dbff212808ab56d410f4690062a22a1c4c24360e3ffe30930017a59543898486c1c76ffc846022d556d410f46900a30ddb906e3aaadfd421e8d201c75b06b2a8713090d838edff9045d5b7e843d1a4028b660e2ab6fd087a348071d50d86121af71fff18458009c3618486bd47ffc61160025c1af0a0ab86800022d0253888011681171a0ca000105404c5000610a00362a8e68000009908000413010000131054e088013210006106002000027209d22b4ad325d26ce980000accfc21d2026600802733020081a0330040136153a61180273320060fa00330040133052ebef9ba0000102c04942299253400bc7d25a837696a189c7099193a17cbe1209d98dc0003f6c0138372e5b032433a061bac1b8025341c3715b016b453808801599802009a34bab60109db68dc50ddca1801cf3002717d56c0233a0a7044009908944f5340174c93f5abcb20789db68dc0000139a1b8e1a86c81e675b00004484437020ddc10039d200468ecfd34db31b80007e3803c37288a0e9e25b000045110dc483770400e72801d4f8a0e9e676d8dc0003f0c0170dd43a879d3cce851a2868000041204c500060b200362a88d146836c4c6ee68126836ccb9ac535b061beea00004941b06e25d45013b61c376a9753c6a67667437141b9975041baa9db14370cbac62133a063a93d812db16a7a93d833a1c3718128d6dc3618486bd47ffc608a002d1b943712a380b4d3030006086002611c0212db86c3090d7a8fff8c104005a371d0dc99143804275b60b93d4681a80a4fd34db86c3090d7a8fff8c0ec005a3730000134686e184c503c4b6959d903c4eb120dc53874f126b6743730ece1d3ccb6c06b75d9c3a7a9d5a0b8dc0003e5c0170dea8154deaf683400010ac071b80007ca802a7220042b013837000085300b04567dbca434a7088012e81000085100f42ac1b84dc25cf4f0088d84580004d85954e0880133811c281d370973d3c062695109b000099090cf1d370973d3c0a2a4c226000149109b00009e2533c74dc25cf4f028e8426c00026899ef1d370973d3c0e2c600002722349ef1d370973d3c123ae5033a6e128ebd3c0a26aa0000274225053e8e9b84a3af4f038a92000026c200000a6229c088014c4677474dc251d7a78247400004c84c6616ce9b84a3af4f048b6d9a37000004d41a1b8e0e0967970a9ab4780163ac68dca722004130100001330686e000024702e1d1c65b84a3af4f048b1b46e53910020880800009883437000012281a02548604eb25346e53910020780a86e000024302e0b419a6b53822004f1321b800020680841b94e110024102a3cda1812c00004d13d46e53910020580941b8000097822de6d0c19d9b6d437a1b8376b26aed921411d6643700004070108371497086049adb46e506e000025208045c21832cc86e000080602c20dc987c5c21833bad2886e041b94e110024a0c0ed53400004d10000136184580004d84437120dca70880123048536ea349acae190c24352a3f6ffc9cc293595c3218486a547edff939286f498cae590c24352a3edff9210425142d13ad886e241ba9c22004b84e16dd34286f390cae590c24352a3edff92a108e116896c3091d8e11699d621b8906e538440091097edba69b50de71195cb218486a547dbff25880afcb44b46d8957457e5a6788ba2bf2d53a62886e00008340d8a32a9643090d4b8edff90681106e352c4e3a64641a060b0a8d00002420c238000484110dc00010581000025208caa590c24352e3b7fe4160641b8d4b138e991905814aae2112690898000531d46552c86121a971dbff2090208d55c4265a21430000a2243371aab8854c28600014931edc6aae2173a2a051abac242a549600004b1052a635758485ceb36d8dcdc6a8f6c242e59b6c6e51a1aa768200811d10dc00010b04946552c86121a971dbff2160c8371a96271d3232160a96c3a34608a965884c9ac0196954b2c42a58c0a5a552cb10a9d8470000930b2841b80002060a41b9d387468212c0002442124e79206942e4d042580004b111639e902901022f405214b1cf48148083184f00009489568639e902901063a00f27f06942e46808fd7a7e0a404089ac03abaf4fc14808316d9986555d7a7e0d660438eb1b8000795802706f482bc1a000084e02082ac1b8c3445585031a12400025c242c514d1289200012a12b58a6a989a0000126154a72ea2809a5d773419a418003c740100f525d82746da37286e000046606027345012cc41b9a41bb820070e4009567345033a030628da5041b8c5906e33c19a69b3526800026c248f9e0c096c00000a226cd00004c865ef9e0c19db11b94371e2f4cb3c1853a041593c1832d8d1b94371e2f1593c1853acd1b94371e4b486049acda37141b8179690c196cc6254abcb48614e9b46e283703db960935b33232e7b72c32cccd437a1b837aaef2ed921411da511ba86e000045418124a34000004984f6ab26a742a4d600004885511b941b80001110462ab26a742e5b6000001491c6f1572d0e020474db0315731d8e02045b606a1a2ae63b1c0418eb11b941b800022421669a9d0a91a312a59a6a742e4d6d8174555b5a1c0408b6c611d1556d68701063ac074c35c8a04c680001270420dcca22c8372a629a33504a7e99ac00000a226adefa602750dc37a65a606693c00025c329e00012e19a00012e184f0000970b0617ba47065a001d2da680135470b04a8d51c2c13ad8a1b8094969adb601eb9212096db052632a9643090d4b8fb7fe4a5eeb921219d60331a28d66071c69a682a08c71a04b009556b1a04e86a1b84638312196650de86e1d5e31c1830573a02e4e1120d01207aae4e1521a040f55c9c2a46c65800026c2ca29c110026e0f0dce292c1eab9385c9a4678000264254157d01b42519e00009e200000a48a702200524bafa0368ce810dca7044009882483770400ed70048be80da328cf00004e412517d01b4a7403e6e06d0935a81136e06d195111e98aa54db81b4a73295373e8369ce998e9a7703694b18a3a69dc0da73a1ad0dc506e01a430935b302f6a0a0d2194b6d8c15f7d4141a4339d6cc41b920dc360d218c9adb60837106e19ce0a9429745045b6cc20dc41b8a39c152852e8a08eb5f40010c40441be20bc37a1bd83726ece83436140010bc05032126c0c998015e376743436140010b406302990966c0f2e0140c849b032620071bb3a3429c110026280a451416c1bd83706ece9af6b232814c84bd9b050417b5928c0a6425ecd82820c6053212cd81e4c02d785000504154450000f2601e1bf0dc00004dc1519c36c897b591940a6425ecd829c2f6b251814c84bd9b05386302990966c0f22016bc280029c2000014900000a70800079100a9c0880149e1bf0dc00004d41a0ce1b644ebdac8ca053212f66c14a17b5928c0a6425ecd829431814c84b36078f00b5e140014a1a50000f1e01706ee0dc00004cc1278b9b64cb55035906f20dc6a589c7099193e815a9e2e6d95385d4f1736cb9d9ea86f437728600754802687d53c5cdb2e7dac8d2053212f66c14446d02800288ebdac9460532127b360ac9db53c05536cb9f6b234814c84bd9b0524368140014938789e2e6d973a009ca4f5b64cb4009ed27adb2a67957a4f5b65ce855964500008260230a52b2a7b5928c0a6424f66c15c435e280026420000272d78a0009b82d53dc39002642d7d000411016bc50004c2047388ad3dac946053213ecd82788f6b251814c84fb3609a82f6b24a8c1c53213fdd8278bdac946053213ecd827e0ca3029909b36081e0295da534f6b232814c84fb3609a23dac8ca053213ecd82660bdac8aa50714c84ff7609a2f6b232814c84fb3609e831940a6426cd820680a385b6b5390000131054e0880139000081602000027609e49fc9baf6b232814c84fb3609f0bdac946053213ecd827c23944a6894d1ed6467029909f66c13a10158da8b5ed6467029909f66c13610d36ad8882766bd41644433a06be80020080b5e280026209ae68369a0141ba83711868309637b5928c0a6427d9b04e4f6b251814c84fb3609d0ca3029909b3608740a4db8c3418ce800db329a00704cdaa7011002b3a19411984eb07b5928c0a6427d9b04d194605321366c10a81394a0807119d80a57e101c4a74049ca685429c9276be6c6c5800524f9a98d747a00524a6924edd01820e9c258075a41074e33a058a20dc41bb8200738802b64f0e9a072800009c8320de41bb8200737802fd09c225ed64650299093d9b0565ed64a30299093d9b0564d7828002b2000026e0e9ca1801cda00897d09c26749419411da70a9dec6053212cd81e48080000284270df86eac44a29df69c2e771814c84b36078e026383760a4b66db4c20476d8000014442514ecf42a7009a9403da70a9d6cd8d4bd28b9384cb66da000005116be517270a9d980dcf17e17fa61023a0026d0463d5d6810a2bd9b4118f575a0438e81ac837906e8231eedb408113400ba10231eedb408316cd80ecf0408c7bb6d0214740706ee0dc0463d41db4083135b360e9b0463d41db408516db6c0bb56c118f5076d021c74634a64259b03d604f0698a0a9869f0634a642766c111047c14c6b8a6427eec111043b8d000023c229c44008f093347c18d29909d9b046847c14c6b8a6427eec11a127515ac694c84b360784080007840f0df86eaa927ea6e34a64259b03fc10000ff05c1bb837d53ce1a09a7011002b2699ff1a89db6f831a53213b3608a200008a20837106ee0801c7600ea8cf8837533f0634a642766c119000046470400e39004cfb9c9baa9d09bca1a02a6f28d000003cc1e1bf0de954b794d000003c41d5c1bb837000013615f77b5a397d5e09db30392ce56f0ce860fd560c25b66063bfd560c6759b054f3d74d66cc424e5a896d999b6c949396a67485e920dac5ba187a500e2f45e940ac2f298264481a4377415241bd8b7430f4601e1ba37782007a300b0dd387cd304ca90690dc00020d80a4837b16e861e8403c3746e920dac59d0c41b01782007a100b0df0fe79a6132088692a8a81000419011e16041b58b3a188320256c6800012c611c0002460a2400105c0508a9da20048c1423800049a06241b58b3a1882e0237a629a000049100002420a0400105404a7088012104000049606041b58b3a1882a0264b4cd4a611c00025c28900041301422a7688012e1423800049206241b58b3a18826029b49a66ed2853844009508e14cc451b08e0001261108a9da200498508e000122813216269aa8056961c4094a708f80005244a708a9de8801490a3cb0e204e80d286ee20cb00769e50ddc429d50e26121f071fff18810028900040501211c0002560c4836b16743101404ae3451aa1c4c243e0e3ffe30fe00502000806022041b58b3a188060268e34d3543898487c1c7ffc61f400a2400100404ca84700009383120dac59d0c4010134238d025241b58b3a1887c0b5500061ec00eaa19e11c68338cf08e75794c3604d94e78471602530c811b0dcf08ef43d4e8000042e04a86d62e8618730024a990deb9a0cb6c4906d62ce86215024906d62c0e862988001871002920dac581d0c525a2fc37ae6853a01b86f5d96652db8723090f8a8fff8c368016195728a8733090f838ffff908813547e1bd76599ce8070debd28ca5b386e3706e9f86f5e94673b22a04001058140836b1674310581deca3400009382ca89000412048906d62ce862090256afeda680001250400004c851200081c094e0880132144836b167431038134abbb04a5000048c1d0a94d2cabbb0cd3822004d12370a1b8e29650d37629d2caa82ec53a00004a8512000878244836b1674310f05a5c7b049a9400012610d4ad2cb8f6194a00009108d0000051134f2cb8f629c000042413636b17430c2a8016b8b02bb842f35a0147460d5a10bcd680316130b0356842f376111c7543818487c5c7ffc613c008e1c0c243e2a3ffe309e004c08779b68a46b280ac08779b68a4d000013210a7044009908c13811bcd680116aa14e022005510a6282702379ad00638607ca4811bcd680119c886e1a41b94a0942046f35a014740ce821de6da393400004113636b17430c208016b814ba11bcd680316db3ec29742379ad00a3a4374906f62dd0c3c70146e7820078e02c37d834a71100227023850dac5d0c307600530d007b1a0366ca7800014455a51628aba53c0000a480000524000028c229c0880146100000524128be9294e04400a1085a62bd54a70220053146e00008d826e86e6e52699ba9c04400ac843753888011904db106e1cc574c04ecdb6db00060ac008c922c7013b29e00005185940a3456db0d000609c00aaa23c34ddb30dcd60dc1e160213b61e83cf43c4eda86ec03c7c74f33ad91bb00004584dd0dc351469ad91bb00004484dd0dce8a28d37417d954e02200565a706e685edb0dd4e2200464106e29c26e0c27686e044e2b99321a43728a083720f72715cca91b4a437000012304906e3a772715ccb93406a000603c008c8c95c98ae6411511000301a0074ec64ae4c573218edb000012a138370d8c95c98ae25e28e802325726278ec862db60000272049d8c95c989e3b228eb0cdb594aff4c5732089adb36077295fe98ae64316db36c6ef7652bfd315cc8a3a106e0b72556d732e46b33180033f401194ae4d77732089adb602aca5726bbb990c5b6db6d8966ca5726bbb99147441b920ae0de86f60dce068f4000f1c047990936067a8025b94a0d1e8001e2808f32126c0cf3006e52868f15a140003c3011b58ba18678802539395a34000012d04000092c0a9c22004b410000f04046d62e8619de009ba4a5049a14e04400a3080001248165706ee0dca37494a194a6c0000ace8568100048e04578637494a29d538088015939b0c6e92947329b00002b3a281000494138b0c6e9294739b31437a1b864e5086ea428011d06a506e31ba4a10652d000012e100000511106e20dc817e3749420ce69320dc3f1ba138103011d21130000a63a920de41b86374932383396f61430000a220429c375264e0c047844c000292c7d227000149114e1ba932706063ad82c1bd837037423b2706022db1b324463fc10e0ce74728744a34d8a1bd0dc59f745a68120ddab77b22096c6d0de86e4c96ec882670b763418ce9b0a1bd0dd31d93f425804e06ec9fa33a14e110025c3ca4cca3400e993369a035b6b26612a2229c04400acb6c1bd83712dac998cec00837106e5196d64450a9d66c0000491286f4371c2d4c5331966ca70880129041b88371455b5314cca75b020dc41b8b4058b46b6c05d6c0710935b6cdb1bb56d80e232db6db6da5e7adb01c4a7435e50340707d6f0906820fade121a29c22004ac158ae0dc87d6f091b08b00009d0d28c50aad87d6f193611600013610000136100000988253822004c412e2d87d6f296d4e088013e18446000159d000004941a1bd0dcab8cb8b61f5bce76c18837106e53808801598a2a21973d4f008e80545b0f5340811d80906f20dc1516c3e76d020c74cca4b61f5bca4d6db6ce86f4373719c96c3eb79cb6db6620dc41b9a954e4ec3d4f008eb66000012c686f4370c9762669acc206e389adb0bb2ec4cd359840dc916db30565165b049a5461017058eb6041b8837149334d67748371446b629641bc8371042669acee906e389b0898000531d4000026c2506e23042669acee906e48b70a180005116825d182049a5467482e0b1d8a3a3040934a8ce905c1a3a3286f437333241d269519d20894345b636ec1bd837121920e934a8ce9044a1e3adb160dec1b810998cb59dd20dc9134db6327a20498d5467482e0b16db1ba3d1024c6aa33a417058e89630031ec01b80d6bb0003db805b8171790be85ec2f381a282b5f8001ed4038dc86f437120561bb760d000080602d73000403016bf0003d98071b90de86e000100e0161bec3494820004010171490ab0a56c6800012c48a00043e0611c00024a0c22a58c493e1d19250508e00012381847000092408de98a6800012448200043a0400009182a58c49381d192304000048a04000091c0992d335292280010d818470000908308a963124f8746484142380004860611c000245029b49a66e8e552c6249c0e8c9708214cc451a211c000254308a963124f87464a8508e00012f04c8589a685415a58710254952c6249c03a32920d3cb0e20ce80d292be20cb1a0ad3ca4af88539672d9257c439d1a62643e0bf7862e8024500020b02211c00024a08f871468d31321f05fbc316c0120800104810000048c169a1cd34698990f82fde18b20091400081c0884700009082684d0e04a54a0000571dd71b86538371cf09a1c199528000159d01a72650e0ce01630c9943853a02cf6821c19c02019ed240cec699990f82fde189a00805e9ef06063327c38003c48062f8700078900c100021209bbd946852c6249c0e8c970f2930600624802de4a3402705972093403ca0b2e4329d30000159d1140008082ab529a594165c8a6280010e1034a0c60b2e473140008508696506bb791cd1f1e000fec066f8f0007f60327c78003fb0183e3c001fd80be2c001fd80c500020c2262c00c3d006792ff3c33a22800102103c2fcb4688a0004310c2fcb4d086e0b317c825a0dc57cc5f219d6bf0003f101c6e437a1b8a0ac37dbca0d14b18927074645a05a14c7bb8003ef015de50d00781f6f048d0181f6f049b29e0000511543154b1892700e8ca682d1550903ede194a7800014900000a480000141054b1892700e8ca082a58c4938074652c10000052c1a21207dbc33ae552c6249c03a329c2256e83ede2968a951dadd07dbc73b6636756e84abbc008e8a827fab743325e004727ab743325e00c741c3b5ba1992f006317587e3f6a4bc018eca7800014c750a58c4938074651850903ef7994b72a600005110687dd240fbde673b95300002921b0eac73f2cce759c3766dc63bfcb3296661b9b58370cc63bfcb339d0d5c73924632db63752c6249c1d19121386faa4ec73924653b0c1e7639c92dd5ceb6d8dc386e351cfd8d8ca5b6008d98e7ec6c673a20dc14b2868097665b468c6e14bc371a9d9160934637000001361706faa7e7645865a295f9d91629db6c0952bf3b26ef39d030bf3b255aa96db070df86e4e4be764a8f1411d1c37067644811934182fcec890252db60e1bf0dc9c97cec89362823ad730004341d1786e20df41bd837c4edb41a360c0010b044c0c87bb0336805389db6868d830004241130321eec0cd601c0936c1234000041c15594229521049b61939ac2ca30321e7f160ae21ae600082820000272d706000990b5ca58c49386e8c9909ae0c0013e11abb0824db14b5cd616518190ffe2c13a10e6b0b28c0c87ff1609e2e6b0b28c14b198487a4ffffb2788b28c0c87f8b040c14b42093251149ae6b0b1940c87ff1609b08735858ca0643ff8b04d1735858ca0a58cc243d27fffd934458ca0643fc582020a2f2c20932511ca1c20000272a58c49380e8c9c800004c84e49e584126d8e7400761049cf9949a008fc20939f3394d03420939f339d04841279ce526801c761049e739ca8e1e8fa10893b4538247441edb4241a01c0e71edb4a43401d0f4671da6804468083f87a338ed340a268041fc3d19c769a05141b8d106eaad241fc3d19c769a071db6e1b852c6249c01d1959e1b94920fe1e8ce3b5f3448edb02907f0f4671da581123bb82e3721bd0dd86f3035f0001fa80812e0d7c0007e6021b055c340000fc404a15b0a54c680001f78080001218152c6249c0e8c90c0800009640a669089800051154a58c49381d19208121b99441bc8ab5a1152c6249cc3a3292a58c4938074652400004bc1c6e52c6249c03a328e0f0dd4b1892700e8ca10a8c885d03c6e52c6249c03a328a0f0dd4b1892700e8ca62a614552c6249c0e8c9582d483710d0537606471a020613a052c6249c0e8c938220dda9daad0000125071b80000288a963124e01d194a1e1ba0519b7646080000292706e34b92d13a422600014455386e706e2576eb6e1430000a4810a782b689d6d80862b6896d80d2a818ada6740a58c49381d19221106e3855a0000258e37386eac0af30ec911c1b8d214422653c3716c13844e81269469b086e7288371a9a534d8437000004e8641b92a3a9ad6850dd500001361d06e32ba1a09d81259771a19c08495b022c094e9808474ad0896da86ed06e3574ad099d3608370dfdba69b0071d1f5a259b601dd5d1f5a67424128d018a3d04a68000004c4152c6249c07464c41ce505a8446000159d086e5441bd2ad4bc8082760c6e52c6249c01d19561e1ba963124e00e8caca9cba83021983769979135a676a58c49380e8c990861bb6c1b89793d56d53b7088c0002b3a70dce0dc4bc9eaae9ee701a953053aaf5e08ec020dc65e47d099d0a0d05a69b621b95106e59d430104b36cd81e5750c0433acd98dce1b94b50c4d6996cc26afa8626b54e80003e4102cb650d0468289b048de5050df05136293668000274339600009d080003cc104a9186f8289b1ca6c2d14b18927007465512b4810c3f8626c011810c3f846d36018ec0cc10c3f86bb6c031d003830fe189908022a41860f418a5e101474040821e8314c403134027c2087a0c53101458545be1043d0629880e3a13034073068261a0c37314216216c1b8c6850dd4b1892703a325e0a963124e07464841d06e000049e043914d540255d5ee4d525b094d4b18927c0e8ca62a9cdfc813adb10dc083700002520c8237f204b6d8dc52c6249c0e8c9383c374caa8dfc833ad98dc52c6249c0e8c9283c374c932f204b5b31b8a58c49381d192305c1b8d24cbc833b10dc08373c4a1932f214e850dda0dfc51d546b610dc106e00004a85627bae9ad84376a906e000049844a78d44b5b386e00000a222594f1a99a58433c6aa740174a0837532d80837106e3dea2a61a35e2823a1437683718546b608370c6c3a69b31b9c37d64258c4225ad98dc706e000014444f2c621334f08718854e802dca784e132d6ce1b86b29e13854ec033d610cf09c2e75b086e25106eb27a8d3663770dd4b1892703a3258a8bbd661d48437067e1a269b6043721b83ca3bd661d484370672a010b6c31be3712e61477acc3a9086e0ce54061d6db1bb86e53eb30ea42188a33f0d11adb661325eb30ea42188a33f0f1346c106e540897acc3a9086228cfc0216c041b88373e54225eb30d8642188a339503875b6cc4225eb30ea421da9467e030b6f582228225eb30ea421da9467e050ed816a8225e1930ea421da9467e070ee83744f42fa1b9c01a42fc5e8bd85e700d21be3746ef500ac374dc0690df1ba375f01400073cc00b0dee0680001eba0087c051c1a05ec3422815988a340000250c02e78c000988222e37f14000203200f0ddf055242c4d340000250402e78c0009f0800009f0e37000013d054c028013d04000202e00b83700001374049987102519180002b3a30dd4c00a005510000136c055095987106658d9598595c29d8c8c00015c559495984f10a9b92b30961885cec6cacc2cea42e74ac9a9e214e8c6fcaa6014009f09c1b94318d049a35027198631a196800000a22025acc318d14ec39476618c68e7400d98414268a5ad8a5b598414268e7629c5c8410268023a0000124a0173c60004d60561786e706e082acd8c9800029434a30dc00004fe06c51b4a8094000028c2a80c2c64c000142155360c6e800005318b6a9b2dbe5026148b800052404be8cdd004b1a5c5680000014c68917376f42a16f5702768dd43700000508583167d5c19d01569735b1b5ab813d6cf9ab833a1574c60004f84941db0aa92e786000525d3180013a100000a621a0987743a6300026c2c31330eb0dcf1800132103b530844e86dd3180013c451a61d6c300001344d1e73342113b0c0e59da3e84ce801d2694d3661bb503be1a09680cd1df0d0ced86c94d1fd4268a743280c77cad0995087414a3be56854eda86fa128ee80d685cec0f5c828fd00cd70408c51d24c0cd9011d366d20dc47f50d6854b6ca1bb61f1fd435a173a0000129404e1ba98050026d02d0a734152980280144545b1653464c000149464a630a005263260000a183193000052418d3e174a8464c00014104aaa45524000001450677526e809515a935b3552a96ae902762b38d74833b656efae90674da37283701aed204b643748370766bb4833a022315a8c98000288aa7b466c29170000a4b3269e30274032c69715a000000508689173740aba96f570273328a2bd5c1996bfd5c09d015697354c00a00567636b5702721ba98050027208371c5b3e6ae0ce873c60004cc131686e10a506e0194d0aba630002620928750670184a92e786000525d3180013e100000a6229419c0613a1d3180013a15451c19c0632c339e300026c20ad1c19c0653a1cf0c000a22a8b9c0dadd40c000a483aef380c2740e78c0009a20e43ce0309600001390338a0ce0329d04a0638369a000004f1030a74b6a68e80cf3858276dcc40004e5b0a738e3e5867401472da6b6c21bb08376305232c12db086ec20ddba0148cb04e873c60004e869441ba41b81929aa9b74c60004d84232a8cb5498c980002926dd3180013210a4aa32dd3610b543212db6c00004d16de8f1396a864676db73c60004e5b638ce5da4ec94e8603532d3436a0a466ac84b0000051168278cd5919c30329d50dd5929d6d8058beac8cb6db613ce58beac94e8a850305560c37512340000129812980a004a604000048101c0960c3755268c6ea600a0052869400020980a8aa304b061bab94a6c0000ace800012e81186ea6005002a88000050c1546460ac1836a046500004b60409918398860da831a60280125811437d0c8c158306cc20c79e0c000ace8837241b8c8c158d156cc214763041b883712460d83850ad36ea858eca78000144550c371288c12c89aa94a980001493619898c12c89ab9d06c86e106e28c60b38a26ae5b09b18398a215023a0e786000511551b92a86e51582304b060652e7a981a8014953005002924375300500298841b94c01400a182a2bc60960c0ce74086ea600a005116106e53005002820bcd5eba8dd80000524a0dc04855a89d05486e4a106e388debaa4b9e180014921b8000053108372846f5dd021bb48370ce37512db03b4938dd4ce86c41ba41b82a6ea25b06cec2a6ea67414375409e1d6c0eb609c22741b106e906e234e112d83676234e133a0e5ca451a368dca1b8b2a45346d1bb5283709a0a90253a600002b3a31b800005110ae682a419dbe1bf0dc75cb041460573a1b61b80d052818cb61b493414a0653a637000020a092e28d0a6014009d0d2c2f15c0934a800009b09b46e50dc602f15c095300500292a6014009909b21b820dc51ecbc57067436437041b8a25837ae0cb68df4506e0fcb06f5c29dbe1bf0dc9f2c2f744c2823a321b8106e389719ab83268c0e84b25c66ae1cb6437042f217883726670cb19b100a08e8c370012834e1b8432f502321a4a0453855425f0cbd409c8d000012c4844644af0a18970c22a1b0895e3c312e1844644af0a189140b6d314d00001244000012a1530140095080001218189699a948844644af0a18930c22a1b0895e3c31261844644af0a189040ce49a66e8255301400910f8b188a342111912bc286258c22a1b0895e3c312c6111912bc28625a0c42c4d34845436112bc786248a980a004916d1b94371825871025088c895e1431290000252d90dc106e28af2c38833ad8844644af0a1893830a2451ae5092c49a6800004e85b1088c895e1431230642589025a39e0c000ae3a90dc4a906e33c25890674da37143724271d92c4853b46e283701ac8ec962439db68ddcf06000564a1b8f13c259b74f1ce03acf096df764e7468dc22f45f4371ca39c30299346d1b845e8bd41b8958e70c0aa5b21b842f217c83729558e70c0ae759413c946825000048844b67cb4d04a0000962b3b2e41292234a92cecb90cc967a6fe453a08dfcb4686d1b94371823df9049a1b21b820dc51563df90cb40e94ab1efc8a763307aa550dfdf91ce8f80a151681681a0001e3a0094c2800f1d00480fb682320d18ddf051912b2861d2200f0ddb8154951c1f6d04e434637000045d01530280117404644aca18747802e0dc000116a014a8e0fb682723429805002790200008b300e428cd8c98000288aa1cba2ab68c980002920000149000000a50a98028014a100000a5834de832a98028014619177915a00acb29f26d0e5e404e819f2790138df1ba03d4ac038da423a2aa614007838028dc954c0a0044b0150dd4c01400a140800009a40bc6f15497c06000292a614007828028dc0000298a98140089202a1ba98028014181000013381a0de2e8a61400781802ab28370690a6b610dd8000052520dd4c02801318110d21409d016a8cb5a2dcd50c84ec8dd4c0a0047e0543718137ef013b1930000531d4298028014e1e5d7c56823460000a228e877cd8d18000292c0827c04e92aa6da37286e3019be6a98028014c54c01400a49b6437041b8a2bb2f809d1b6437041b8a2cae38096c637c6ecdb2b8202a9d1510dc0837255300a004e85e45df35497c0600029221b8106e000014c54c02801361a1177cdd0241b84b544812d88ddb1496a89067408dd6a189870e4647f01530280113812837000013445d0d6a931a96261f0e464e56a189870e4647d015300a004e44ae834275b25514d1462c2a6b60000278be0600026608f8180009d8231afd8844b60000268800009883a000009c8229d7ec4267650dc13af8892153adea047d39b98549adbe0600026881567d39b985cb6c0b872cf4a6320811d6d920dc4fa633dcc2e4d6c04a7a433cc82045b286e61a29e90cf320831d011e591730a935b0315679645cc2e5ad8194e59eb22641023b60453967ac8990418e808f6c0b98549a0076b3db02e6172a5acf6c0b985ce8e1b9c1bb20ab0d000008ae03b0a31a0b146155734000002720f2800009840df62a943af8060002b2a614007b500a3755437250000255031097d9ba985001ecc03a506e09750a04d085f00c00056754c2800f6201a1b941baa00004a2044b0864277a995001ebc0204a9869919d0b60c4a387232248080001268112ae11898d16c18947c39193a18cd6c18947c39193a136106e906e20b1ee806a2d671cd511d59f31c04e032d9d9647033a02a308e0259b09b3a308e06740964b14d36c0c6be59adb6838ef2c04eda3750dc608ef8690674da985001e5c028dc4550dc000049c188641e40934cada985001e54028dc00004f84a0dc000049410ab20f20cb5255590790a74db02b172aa49e0f21ced80e25552f0e40023b194d3a5e1c800474d841ba41b82ac829ca14a255c867302208e9b530a003c380686e506e000025886417c6464d00d56417c64a51b557218b432023ad80c98546b608a130a9a000027c2d841bea906e25cc3adb68256d70844ce9800026c34400013618d300004d85b0607db4510a9d6db54d939f1bc2254adb729e0000524c2b9df1bc2675b615f79bc265b6cc2d3df79bc2a75b01dc761d35b6034438844a86fa12a21c42675b6c6ca39611bc2676d8c2f282f8de153a386ea60500222808a0a52f5d0d0d14a16a15512f5d1a000004ac153014009582000048604000094c0c4bd74d14c05002520be0300014455530a003df0146e00008fc0a86e4b4ac0e8975129382f8298328014953005002920001ee8090dd4c0a0047a0420dd4c01400a62a600a005185457744ba99d180007b60243753028011d816106e5300500284302885a5d4ca980a0048c1530a003d90162837036885a5d54e8043753028011b8108375300500288a89531ea1ba9814008d40820dd4c01400a4d09531ee8286ea9282e61d7575c2113a0083748370f8de112c07c6df1bc2674310dd4c0a0045604106ef0a8030896c43753028011481041bd02a00c227408a451a6d4c2800f14051b80001128150dc30a4534c01f20a935b00a482a4dd044628d1b530a003fa051b800023a0a86e25604629a360001fb0243753028011b0420dca6014009e2a31d19ada985001f9028df400011904a0dc00002688a474604e6db05ba47123233a3621b820dca305874d6c0f858110896d8290b022113a086c51a00b0d8a6804be6cd6c7c03000159d530a003d2051b80002242a1b956095f3604ec0000f38121ba9814008e2c20dca6005002b3032bece70cd0df4257dc9099d8041ba41b895f026f0a9d1437314a0dc0650d6c0bc1840c246b6c054061030935b612844c0c206329d30000154556cd0e54c0c20653b0000f70486e08370c2826683b2ae2c354058ed80ca29e6a4b72c6d438eb606119a13525b9636a245b01ccc13344d957161aa02c75b0837483702efaaa6eae435b03a8a4b75556d4188d6d825a292dd555b50a26b6daa6c9cb4525baaab6a145b6e53c0000a49b24d62d1496eaaada871d6d824851496eaaada8716db30b2c4851496eaaada891d13034c6e70dee154b06800008540861a63778a706e0001098138d6c1c5549229ad852800009a83248add44a2955926e92a6d68273283702a6c2ce19aa7558265559d04eaad91b9941b8234a6ba400005258c3e8e8e50275b0c90c72812c617b78631c1da75b08bcc9a6b605d5e64d6c1a957993740c90194681d2ca206d35b61b529d1036b6c3d0000051138e3f530dd5ced829186ea2106d408eb6ca1b811fadee37572db63c1bf837971baddc35e2863ac0c93b0530dd549ac0e4bd82986eae5b60a8a2b60cc1b5023a70dcf0ae0d9151b8c2800041a054371e61a00008b83ca8dc00011081000082c0941b8128a35a90dc00008f8320dc08529a6b69880009a207c9e194096d310001390524f0ca04eb6021e6b049a6c1b296c3cd61960366b93db0f358a7590dd20dc1ee768d66e300008e20ca5f67049acdc6000114415b2fb3865b0c0001196532db2fb38a7590dda41b8851434c17a30a68d360eb8c5024d6db051d718a0cb6db30548e3ae31429d0a0dc0c9434065458cb468c0dad2c6424d6cd99212da58c8cb66d8c54865b4b1929d50dc506e032835817020818486b660adb53d5f484da8511adb66da11b53d5f484da85135b2a4374837004e36a7abe909b5122da8100014905d90b86a9d47a44d50163a6cc0170d53cade91354058b3604ef0b86a9e56904d50163a20df86f437b06f701a177035c8297068241470d02f6340a15b340000131817c0600028e0b8a00010c40786ea800022180f0df954b4c205f018000a28200001450400021780f0dc0000292a600a0052400011040786e000014a1a17a000009f82f80c00050c131400021680f83738376546ca94d8000159d2c1b80000508751dc6dbbda515993a36138a0b2746c6766df418000a30819b71cc2274000013505f018000a109294c01400a50d29eaafa0c0005316aa563a75dfa0c00051118174351300c78dd000d8ba8ea8c5d47740d06ea917a2f506e8dbc512d9b1437a1b8be681b78a675b36081b885e42f906e4a9b78a65b6d820dc41b876ec2a6de2a9d01147155938a68000009f094c028013e1000009a8381453812e0dd4c00a00567400011d07552828a706741bea837128add7e010808ec1037483709456ea90a842063accaa08a2b75081750231456eb52c2ea0c799456eb34762ea1475b0d7128ab080949a36a1b94371665251561013966d807aa526350802023a1c1b800008b09c610109340a8aabe30808ca92a600a00524baaf8c20253a0282be308094b66d437117a2fa1b8c5306f1041b1411d02c34b06e0c6f2828be2aa66800009d08000009982a6014009982000027a0cf22a6c2f8060002b3a5495512f93754c00a00565259d10133c5f00c000567492da5809d9b50dca1b8c12ce29606672125f7b0274355300a004f11165514d0012a3aa6a951d5374da86e50dc605229a120dcac8370c1526b6506e0000149141b829054813a020478c84ae6608f1919dd41118a6809c00009a25b5519a9c00009cd29593a4754d4b020e3a081c9d23aa6a581071340c5428393a4754d4b02122d804ab8a0c9e4d52a2c0402c740e0d055c34171a195c1ba98050026e0b8a706e59a2620002642a856da2a62000278800005254c01400a48a6da2e89880009a2301da6b0db0c79836809d0a6014009e3a8f494d0d81d16d2d6c01fad2ca413ad820dd4c028013c420dc52039da6b648375300a004d16906e21406704b6d8c43721b8e8e280c20a675b583700329ba832941b859036b6c1b480000a22bb9b20309d8a40000526973b20319d6cc20dd841b880d640612d9841bb08376a03590184eb6c081ba41b8030a8612d99899ec2a184e909cf5801586ec2f4c355bc9001a0028f4800484ec3740aa6ab7d2006b0dd86f21802b0bec1b839c356d5e11006986ec2006482002bc779ce1ab6af28806986e62802909cc1bb0bd3b89fddc55aaf2c406b46014c200647a0034d44ee27f77156abc0840d6be800202e0090bc5c0521790be120144179c1ad7a8002288090dd1056c2800202a0090dc86e20de004010838014fc35af500044f0121b800022780b61400101300486e437085906f00200841400be37518a490727b4ac12e303fbabc9920322928c04012f04000091602a7034cd3400004d1465800026209241c5ed2b04b940feeaf26380c65800026e0c64a76440098829004012d0650000489012c01a66a72000013e1248393da56097181fdd5e4c5010000135054e088013e1251808025608000121c066f3c60a606754a18aa7044009d08490658897281f855e4c3017a629a8cb00004d848cb00004c418c94ec88013610920cb212e303f0abc98202f4c568a829e6d33741ed7d30134e02200564d0f9b29809c15f30574c0cea8b23090e8c0fff8c88c004490717b4ac12e503fbabc9dc089004012a19400012c8154032da049aa2c8c243a303ffe32210011241c9ed2b04b8c0feeaf275020000268928c04012613831832da14a8b23090e8c0fff8c87c004a3569238b23214c9fee139812e7251686121d181fffe3f0a0049004012219400012a8178c18c196d0e74b212e303d5e321d0010920e2f695825ca07f757938812401004b11601ae7024d2c84b8c0f578c86c0053915c25c607eaf1c508009241c9ed2b04b8c0feeaf26f033938ab3090a8c0fffe38a10014a30100491000025102e0c60d73852b212e303d5e3219001146a49264b2109b408900401293c60c60d73873a385362a0008bc0a428d0aae0c51a000024502490727b4ac12e303fbabc9a40800012381538440091408000049605c18a68a70220052844b4a000642600220c54a6c0000ace805c0b03374c3124196625c607e1579318193a25818133800025a089a9d22004b4124832cc4b8c0fc2af26102ebe60c09d041b8101016b03707808084e8106ea9839ae51714861214981ffffc9383aca2e2acc2429303fff8e234004c376a2adbaf6b0735ca2e290c2429303ffffe525ed60e4b9c5c52184852607ffffca480001250441b81ed60e6b945c52184852607ffffca22e0801c458009837a2156ddf6b0735ca2e290c2429303bffff2a42041b9839ae51714861214981ffffc9183a267b5a25aa80001210441b8128c1bc9fe56d12a4ca78000149000025c220dc000002988c1bd1fe56d13a00004a8415183777bf2b6996041bb3728b8ab3090a4c0fffe388100130dd4a59c3aa5aa7435e1400144550c370382f55b54bdac1c9738b8a43090a4c0fffff9497b5839ae51714861214981fffff292481b808e0e0bd56d73ad9206ec08e08dbd5b5cb6c660d03846bd56811b714c8504d609a2362a000890e8f08e1812344495c25c607eaf1c3a8009b15000471225c55984854607fff1c3a80095ed8e18123991259097181f75791443224b212e303ceaf22886d224b212e303eeaf2288d84496425c607dd5e4514a24126076538fa980120d259097181eeaf2124027b3dea49a3a224a11b000847009b15000464b05c428c20b9002890031eb0018162cd1a20ddb0a0008450090dc86e582c83780100416e007e1a1855c2910100449011c155f1a000024102000025502a708801208122020088e020000485017cd14e04400a1834a628c836c0020fc029a53600005674a81505c2e8a7011002b2204971b29b00002b3a04012e377a5d1c15c0261b800002926db0de6870791d0ce8016b32b5456658d40b1940a59b746a09ac4aa2268ba4c5bb10dcc0001f3300230dcaf533c427402bd62d60000115810d0006392002b359ee213800acf5d266745148808022702eb451a1728b8ac3090a6c0ffff1f29002320db00081f00c5a29a1a9949a386b4095116800005084b08e1ad0671b6968470c3a514e9b000047411b1e7f0c97d9a472d9e920e656354b9184874607ffffca48db23f7e1a7f948011d04fc325f95d1cb3600008b82340018da800a825f0d3f2ba008ec366ea97c34fca484c31d31a57097181fabc706e002635c55984854607fff1c1b800a20200898222f2437c30646808486f860c9a29c088014c4d44dfc90df0c2969e920e6a634ae9097181fffaf2888f49073634b212e303fdd5e511127a7f2437c30e73629d2f923f8c0047405fc90df6e71cb635b6ec97c91ff670023ba917248ffb38031942360010f404582e2146103780144040119e6969860c8d29c440089e020414f05000319f00138680bd8d0f14d9b29e0000531d4a7022005241e5914641b60010d405f9152a60000511682b9df26ca980001490705de404e95661795cd3549330b94d66809d31a8739a0258c938739a0674000013e1106ea7022005112a514cdacc4e6451984e830c37228bc3096c33d3eae28bc319da41bb1860dca4b2c5178653adb03a47316b6e8f1c5644b8ac3090a6c0fffff2720908e3109d372b28a954e29a4a6000013a160000133055fc6302549e00005313d315a695fc63067334a2b38c614e0af2aa4e31853a302b3e1db1832990b18606e2d7c3b630a74cd31e69049a630d8fe3cd21963184b5bf8f348a74662c453a0934ab18c372de229d0ca88000149182ac2de229d14e8c66d9728a7452ce3db59450ea8047441b820250d008094680606e2580b4d0a82a265804254914e04400a49489960109d011104b008cb6c41bb000008c8c3778fd104b0094ec837038200775c0098372cdaa1b20dc0e2b8200775400983782f25a24688370228c22f25a64dd63260000a30b288370000027c2c6b8ab3090a4c0fffe3ba2004c37796e11792d52a23193000050840000284220df4000009d0b1ae2acc2429303fff8ee780130dccedc22f25ae766c61e3b6117ad86811d6c41bb00000264261b905b845e4b5cb3631906d80043c125076117206811d620dd8000013458d715661214981fffc771c00986e5b87f2d32dbe721c56c6b8a43090a4c0fffff94440c0dc4edc3f96a9d6c0c836c002120a8458c56d5250735b1ae290c2429303ffff92948735b1ae290c2429303ffff9291cd6c6b8a43090a4c0efffe4a5e39ad8d714861214981ffffc94830dcf426873f8eab428b58c158d21f55e9a0446d281906d80040c141f8d21f55e9a144d0c00004d84d4b7d0fc690faaf4d0e2c00004c85a00000a226d743f1a43eabd3448ed883760c373a687c6a61e8568d02c74c1f43f1c6e3eabd3448bee9a1f189c7a15a340b1d0cc3f184e1f55e9a1c4d6c41b998141f8c270faaf4d122db620ddb3361b903941f18b87a15a340b1d3a05106e43721bf702c83798373058400040d8044008021d402ad86800023880c200020640253888011c404801004398076343c5000087100b428e0a000c47c0054734000004f41000086f00800009ac0a9c110027a08000098a02000c474004748aa7011002b421037da50000130c04606e09749bb19180002a6094e0220056412ca4b78e44e84508c8c00015c5565ef33933aa7110023280990dcd5ca1801d9b002c37589539f3395386e254cd673397360b8851843180459512e04eaa10373943003b2a0044a184a262e80883769c1003b26004c1bacca08092998c8c000159d041bb5183732ba4a94ce81172f70a54aa6500008ae02929d44008ae021a56cd01319180002b3a10dc61b895b01952a9c0354a099032a573a000010a601e54851925340206ed400004ce04606e0fa4b5a05e75f0904ed990dc00000a4adc5321413582642c37a096f8482740081b81f234a2506ed2d45321c135827e099df234a67ecfe9d0e34ae74010370c0dc0129a29443715f016b414e022005716a000c3bc00462f80427403076be0119a7876be0129d8c8c00015900004720420dc060de8717c27699c00008dc08060dce289a13b54e829c088014211286e9c084bd6daa437000002989ca1801d69002c3770b774e04676d841b838200759c009837518c9dd38129cdb106e0306ea36ee0650253adb6106e060dd4774e4ed32db6106e30c1bd0ee9c9da67414e088013e1728a6a68d4178a94f54446b72a826276a7110022302c86e000009908c3770d43541333a0316a82625aed2d504cccdb4b3c144d4e80000806023954ccd3d340000401016a000009d0b1c194c4a88886ed128e0ca6676d800022a088370306ef32e21565353adb106e0e0801d4900260de64d39329996b6c41b838200751c009837319a7265353b6d8132304b39329b9d03acca624d0086ed4422b3acca6e5a59b08a4cb199823b6086e00000a4986f41b5d4a4cb199863ad8000228841b818378908a4d52b99822db000046420dc0c1bd084526a95ccc11d840004120440080200c03b0d000020703228b1a8b13090e834edff9038155c6800010281000024e0a4851a9713090e834fb7fe49c116351626121d069dbff20503688a6b6000010f4055250006156002a28e89ad92428d4b89848741a736ffca62a2c4c243a0d3ffe30a9001490a352e26121d069cdbff29216351626121d069dbff21d80ad598d1013a0c4371c6780425b0081b8606e1d8cf008ceb605447e84c4b6305e663f426674310dca88e30ca665b6086e00000a4986f10dc71865353ad9b02d46685594d4b6db106e060de052186242b99823ac18a3a4a358361b7a5a68d54589848741a7ffc6126002c2c6a2c4c243a0d3b7fe42501558db520951151626121d069fff1848800bd0b1a8b13090e834edff908c05758db52198376c306ef58dfee914eb60d6351626121d069dbff208b8d70d4865b3078c6b86a453aa2b0c2439ed3ffe308900138ac3090a7b4fff8c224004bb4a0d78505504176d0c86800022d025388801168114105db4323419400020a8098b628003083001510c082eda2934000004c8400020980800009882a704400990800009c82000c204004aa18105db472d2b4c5546043d680119d300001599f08751810f5a00c6600802733020081a0330040136153a6118027330040133066400c1ec0052ebef9ba0000102c04944519253400bc7d25a837696a2990e09ac13a17cbe1209d84370000fd900461bae5b032433a0081b8606e0094d010dc57c05ad14e0220056660080268d2e2f804276d90dc1ca1801cf1002c37717d17c0233a0a704400990894535340174a94f5abcaa0989db6437000004e461bb86a1aa0999d6c000112108370e0801ce700260dca8cd3d34db086e0001f8a00986ea228329896c000114420dc6b8200738c0098374f8a0ca6676c4370000fc100461bd0e22665333a1468a1a000010481316c500060ae002a23451a03131bb9a049a0332e9cddcd065b0081beea00004941181b89673773429db0081bb54b39bba672e7666437186e4a39b724139023b60206e19673779c95ce818ce69369a14b16a739a4da6873a010370c0dc0b0168d021b895bcb011935b6e2b0c2429ed3ffe30410016437061ba4b2ade58094b03000607e00223655bcb0139d6d82e3953d1a06a2eb4dc25cf5b26389a6dc56184853da7ffc6072002c86e60000268986e513bad370973d6c9922c06953965a6e12e7ad93247580c1babad370973d04ccc9135b321b98d3ae5c2b2d02123058b6c06bd69d72e1596810918347568288370000f95005540ac3753c1a00008560220dc0003e4c01539100215808000214c02c3778694e110025d0200010a201e850c0dc63611600013616553822004ce0470a19a54426c000264243691549844c000292213600013c4a6d22e8426c000268987e9358c00004e44749f4809d72818314d5400004e844a0a7cc19aa4800009b0800002988a7022005311cf983027400004c84c670a20c096db3106e000009a8230ddc27851060ceb1883729c880104c0400004cc100002470261bb812a430258d883729c88010440400004c4100002450261bd012a430275929883729c880103c04000048604c37705a0cd35a9c11002789c837000040d0129c22004820460dd479b43025800009a27a20dca7220040b01000012f04c3716f36860cecdb621b98dcaed64d5df6c784759c837000040701060dd497086049adb106e00002520986e01170860cb3906e000080602c1837987c5c21833bad2a41b853844009282306f03b54d0000134400004d86116000136148370a708801230460dc8536ea349ac6e290c24292d3f6ffc9cc29358dc521848525a7edff939041bd2651b9643090a4b4fb7fe484109450b44eb6906e14e110025c260dce16dd34041bce451b9643090a4b4fb7fe4a84353c0f2996c3091dd4f03caa75a41b853844009108c1b944ffc1e55269b08379c4a372c861214969f6ffc96211a27fe0f2b96b36107d1a2ff80e50238d837f468bfe039418e98a906e00008340d8a51a9643090e4b4edff906812a96643935820d0260de0b1a0000484184700009082906e000082c0800012904a352c86121c969dbff20b02552cc8726b041604c1bacd21130000a63a946a590c24392d3b7fe412041cc568850c00028890c6f99b0a18000524c7b79809d1502de0cd525800012c414a9bc1813accd9b4d82b4302599b3694b415a1833a906e000085824a51a9643090e4b4edff90b04aa5990e4d60858260dd2d1468c1168a6b006596b4d6302965ad37611c00024c2ca906e00008182306e659468212c00024420e4b29a084b000096222f4b6bd01492de160984f000094895b670b04e80832da34047277045864d601d64ee08b14b6ccc32964dc12b5008e841b8000794802a41586ef3e5d06800021380820a181b8cf974344558500b353a532342480004b848525d2cd4e95c9a25124000254256b14d53134000024c2554e5d450134baee683348300078d80201ea6b704e8db106e00002330261bc04e68a0259c83733820070dc0098372ace68a0674060c51b4a483718a306e678334d366a9a00009b0891f3c1812d800001445340001321d4bdf3c1833b60837061bbc5e9967830a74082b2783065b18837061bbc5e2b27830a7598837061bbc9690c09359b106e0c370bcb4860cb66312a55e5a430a74d8837061b87b72c126b666465cf6e5865999886e6372bd577977db1e11da5041b800011504c378124a358000012613dfd92d358000122154106e0000444130dc63e8904b6c0000029238af8fa2433a6d81c41764865b606a8f105d9229d6083700002242c372dc968d66285b120935b605d8c2d890cb6c614f8c2d8914eb01d32a86b91408aea4a24680001270520dcca228c1ba855d494c9a33504b5b99d299600000511356fadcce954e481b86f4d7733a57349e00012e194f0000970cd0000970c2780004b85830acc31a74ae5a01c832a5326801385c832a552a385c832a553ad8481b8721c694c9adb00bc6e438d2a96d829328d4b21848725a7dbff2527bc6e438d2b9d60331799d2991acc0c1142f33a572682a018250b91c1408b0095a9450b91c1408eb6d9206e0304a17218c1418b6d8c165c60942f4305063a07950680904bce868104bce8d8cb00004d859453822004dc1481b9c5225e74d233c00013212a0ab48939128cf00004f10000052453811002925d691272674241b94e08801310470400ed5004c1b916912726519e00009c824a2d224e54e807c8c939126b502268c93932d800005111e986a54d19272a7633295346ae6e5ce998e9a6324e54b600723a698c93973a1a8837186e3f13c8935b302e4efc4f265b6c60af7540519cb5c11d6ce41b8306e361cf5aea4d6db086e31bb39c1528ce58e78c5b6cc43718de8e7054a339639e31d6be800217808837bc1441b8837081b9f2a0d0d8500042d014049394632620057bca8686c280021580c603124eca31e54028092728c64bc00ef2a3429c110026180a450c15206e30371e54d7b5919406249deca32820bdac94603124ef6519410630189276518f22016bc28002820aa22800079100883700001370586ea39de75ed64650189277b28ca70bdac94603124ef65194e18c06249d9463c7805af0a000a7080000524000029c20001e3c02a70220052441b800009a82c37a0e779dd7b5919406249deca32942f6b25180c493bd946528630189276518f1a016bc280029434a0001e340220dc00004cc161b94c4dc896aa06a20dcaa5990e09ac13d81306eb14c4dc99c2e2989b953b3d08373943003a9c0161bb43e8a626e54fb591a406249deca32888da05000511d3dac94603124e7b28cacbb62980a2e54fb591a406249deca32921b40a000a49c3b531372a74013969cf225a004e6d39e4ce0af2a769cf2a75532922842a5180c493d9464110155cd400004e51960000990919600009b831929d9100264319600009f8319406249eca320780977915ad429c110027896a8a6a32c0001344464a7644009a254754d7b5928c06249fd9464e5ed64a3018927f65193105ed649518386249ffb464e4000204809ed64a3018927f65193905e49fc9bae535ec94603124feca327c27b5928c06249fd9464f844a568a6866d9b25180c493fb28c9d08acfd69ad08cb00004cc1465018927b28c80602abaff6813a9c110027608c1bad579ed0674119600009f0a3280c493d94643e0635481b4d0cc20dd86e0d520612db33dac94603124feca3272c00021b027b5928c06249fd9464d85e15354818ce8016a714d0054d689ca65a5380880159000085409ed64a3018927f6519345e654d689caa735f400109813539532a5c9cae740b489ca24d2a05555489ca6529c23e000149129c22a77a200524a655489ca6740b4d7489caa580759e9ae91395ce8162883770400e71004c1bade681ca00002720883770400e6f004c1bbe62bdac8ca03124e7b28cacbdac94603124e7b28cac9af0500056400004dc1d39430039b40109799ba4a0ca08c4277b180c493b28c7920200000a10820dd561bc44a29de233b8c06249d9463c70131b0dc4b4b6ef129db60000051109453bdf953b00e32fe0388ceb66c6a5e4a9ad6cdb400000a22d7ca1a09d980dd78af8bea53a0013443412aea688686740d441b983752ca6801753a5b5b3603b5f38582740106ec370065b4d6cd83a3e025825b6db02eeaf809619d18d189276518f5813939741a6282a8e9894a64340001110453888011104a3a6252991a3e0c68c493eca323c23e0a635c3124ff68c8f087074c4a53268f831a3124fb28c8d08f8298d70c493fda323424a43a6252a96b1a3124eca31e1020001e10220dd561ba91411cfed72e08e346249d9463fc10000ff0441beb0dd1411cff7b72e18d380880159349411cfed50570c76d8000228be0c68c493eca3228920df5c10038ec01306ea250473fb2c90ae28c65f06346249f6519191c10038e401250473e945648571c74282ff6b97521a02a02ff6b9752340c68c493b28c7982106f4ac37520c0bfdae5dc9a06346249d9463c416a20dc00004d8586eb6303fdae5c1168cad8c0ff6b970c76cc1615b181f8eeb971474cc1ec607fb2cb5c316d981adad8c0ff6596b8a3acd82a0c0ff6a82b8226b36621c303fdaa0ae18b6db6cdb21470c0ff6a82b8a3a42f490ad5b1d183d280485e42f4a05105e4d940d21bba0a9215eb63a307a30090dc86e20dde0801e8c029d14db41a4370000836029215eb63a307a10090dc86e9215ab61d1841b01906ef0400f4201d68a6c243495454080020c808810ad5b0e8c20c80bc2ab02fda29b291a00004b1847000091828900041701422a76880123051215ab61d18417018470000934095e105fb45367268000124400009082810004150129c220048412042b56c3a3082a020000496058a083f68a6c045298470000970a2400104c0508a9da2004b84890ad5b0e8c20980c238000492066c9020fda29b011da50a7088012a1070b9fb4536323611c00024c221153b4400930884700009140e8dfb4536526aa015a58dfb45367294e11f0000a4894e1153bd1002921479637ed14d9ce80c50fff68a6c045803b1c50fff68a6c0c754589848741e7ffc620400a240010140444856ad874610140611c0002560ab82f8358a6ce46a8b13090e83cfff8c3f80140800201808810ad5b0e8c201809860fc2b14d8089aa2c4c243a0f3ffe30fa0051200080202652242b56c3a308020308e0001270582183f0ac5360629215ab61d1843e05aaea000c3d80150cf495dc338cf4951d794c0dcc303713d257502530c811b15cf4958c4d4e824856ad874610b812a2500061cc00b4a25d5dc32c000021502490ad5b00e8c2989242b56c03a30a495ab651830e200528ba25d5dc53a0103730c0dc225d5d4094bd12eaea04e740608975631352c000020d0218a9744bab189b9d9150200082c0a042b56c3a3082c0ec6800012705951200082408890ad5b0e8c20902ac0699a680001250400004c851200081c094e088013212242b56c3a3081c0b460a6025280002460e82aa69630530334e088013444370186ee29630433c14e963059e429d000025428900043c111215ab61d1843c1c0cb68126a5000049841aab460cb68329400012211a0000051169e3065b429c24856ad874610904db00061540094cf1825b36873a3460b25da14b0983860e57b02208ea8b03090e8bcfff8c278011c581848545e7ffc613c009988a35940566229a0000264214e088013211a4b135aa85380880154429a52588138607e5047620cce44370c1837b28e0b106740c7589a68490ad5b0e8c2089b6000c2080129addc409600002126d95ab6518307e005713addc419d106e9215eb63a3078e0243748377820078e03b6941a538880113811c2856ad9460c1d801986804d8d01b3653c0000a22ad282c555f22a53c0000a480000524000028c229c0880146100000149068be45d2529c088014210a9699af5529c088014c486e00008d826d986ee51ca9809d4e02200564106ea7110023209b6306e5919aba606766db36000c15801298e52c7033b29e00005185940bac69adb61aa800304e005463ac6813b6c86e000088822a30ddca3ac5808cedb0d11d6e44cced886e051d67cb4ceb621bb00004584d986e5528a34096c437600008909b661bd14a28d0274140bbb54e02200565a30ddc609b8260dd4e22004640c1ba9c60998319d21b8131286883728a060de0c5cd8848da5106e000024608183762c62e6c4a4d01a800180f00252e8b18b9b1395116800301a004efa518b311008edb000012a1186e37d28c598e930c7401e9462cc3c10116db0000139024efa518b30f040c75b06dac8b18abb6c4e4d6d9b05b328c5bec88045b6cdb63bdd328c5bec880c7420dc10ab9bc4646b00000cfd004a458c55cde2726b6d806b21ea6e38e7bc97245b6336253121d4b87335a40e0b1d106e4828837106e1037381a3d0003c7011e249ca319ea0096e0d1e8001e2808f124e518cf3006e1a3c56850000f0c0456ad9460cf10054f1a0000096820000496054e110025a08000782022b56ca30677802f3429c08801461000024902ca20dcc375c454a6c0000ace8568100048e045743c4dd538088015939b0e20265360000567450200092827161c404e6cc083730dca47161c40ce83508371da06d6800009708000028888370c1bc0bf680c269218372f86a40c674844c000298ea08370c1b9941c184b7b0a1800051102167941c18cf08980005258fa44e0002922167941c194eb619206e303711810e0c65b6c6d922b1810e0ca74728744a34d8106e30dd66894d0041bea66545ad8d106e30de663a8b6707068309d36020dcc37981f05ac0273f0f0413a14e110025c3ca4cca34016b329a06ab1ccdaa2229c04400acb5206e3037128e3309951b38c1ea495c45b3ffc615de8019369183d492b88b65ff8c2bbd0020041b8c1ba8cdcbbacd800009220837186ee0d3de1e21bc022cd94e110025208370c1ba8d5a7bc3c43780c75b020dc306eb43e20837948d6d80bb087c4106f3935b6cdb63b2c107882178045b6db6cdcb9cb041e2085e031d0f0340b3068261a29c22004ac158a61bac6c22c00027434a3142ac914d84580004d8400004d840000262094e088013104ac649ada9c110027c3088c0002b3a00000928220dd530ddc65c49013b60e41ba9c04400ac8c1bc54b8861419d025c631299d80906e60dc4b8fa952a9d332899269adb6d98837661bb8ce492025b6db3906ec60dd4959c9240ceb66000012c441b986e521649a6b6c2b6292025b6cc15b56c5240ceb6241b860dd481946b629641b860dd4b0369b0898000531d4000026c2106e319603096e1430000a22d04aec6580c676282ec6580ca74618c648103196d8c1653192040ca75b61206e3037030706126b1b193443070632c6c6e8d10c1c18ce89630031ec01b80d6bb0003db805b81485e42f105e20bce068a0ad7e0007b50090dc86e20dc41b8902b760d000080602d73000403016bf0003d980486e437906f20dc000201c03b0d2520800100405c51217e155b1a00004b12280010f818470000928308a965321387b04941423800048e0611c00025d0257a629a00004912080010e8100002460a965321207b048c1000009140800012d8164b4cd4a48a0004360611c0002420c22a594c84e1ec12104847000090c0c2380004b2066d2699ba3954b2990903d825c22e173114688470000950c22a594c84e1ec12a1108e00012a81c8589a685415a58710254952ca642403d82920d3cb0e20ce80d292be20cb1a0ad3ca4af88539672d9257c439d2a6225c1e7ebc62e8024500020b02423800048c11787146953112e0f3f5e316c01208001048100000908269a1cd34a98897079faf18b20091400081c0884700009709a1343812952800015c77521b865186e73c268706654a00005674069c95cd0e14e01630c95cd0e1ce80b3c25821c29c02019e12c9053b2a6625c1e7ebc626802017a784d060653a22800109079484700009382afe4a344500020e0800012a152ca64240f60950908e00012505edf969a14b2990900f60a63a8000048c168db720968094471b6e43302c71b6e453a10dc14678be432c0dcaf19e2f914e88a000418475be5a3406045b49bc52684370186ec27025692f0022d803b909c095a4bc018c9f0e000fcc062f870007e602f830007e603040008489830030d4018d477cf0c8d6bf0003f10121b90de41bc837141760d14b2990907b045a05a1463ddc001f780dc34026c680d9b29e0000511543154b2990900f60a683a29534a7800014900000a480000141054b2990900f60a082a594c84807b052c100000a582a27ae552ca642403d829c224d15a2a549334ddb335090a1c09d1504f924dc827124937219d0704726e43317587631ff364018eca7800014c750a594c84807b051851995b95300002888345f8ccdb2a60000524361db1984e98103736c606e0c99b5b64ee593309d0d5a72b6c43752ca64241ec11213586ea5bc9dbb0c2ebc5bc89d6d886e0c372a129dadb00470826709d21b829650d012c76458246821b852b0dca877c76458a4d0437000001361d586e9773fcf916008b61a2caee7f9f22c031db6c09457f6baa6fdbc0a3ac187fb5d537c4c8316309897f6baa6f8990a3a086e0ed754de9020226b0cc7fb5d537a40818b6d8086ec6e9c97f6baa6f4911e71d6b980021a0e8a20dc41b840dc206fb068d8300042c113013ced18cda014ec346c1800212089809e768c66b00ec6aaca0450728c04f3f84641c156a629a800009cc6580002642232c00013e18c94b29909c1ec13e10e32809e7f08c8282574b4cd6806034cd3403460a60250e1735839460279ff8464c85cd60e51829653090979ffff64c84735839460279ff8464e5c93ca9809d0646bcd340174b1de04a8f2c77813a0195a734d002e96b9c0969e5ae706744da506804a1bb6824340a1bb68246801c0c1bb6864d008f860ddb4528371aab0dd6a57c306eda39db6106e14b29909007b0564c37522be307df8681195f183e9c0a047770521b90de41bc8378aca06be0003f5010252c5beb1906be0003f30106c16962df58c8680001f8809429b0aa80822c5beb391a00007de020000486054b2990903d824302000012c8199a4226000144552965321207b04820486e6591586eb5cc5422a594c84987b05254b2990900f60a48000097824372965321201ec147054b2990900f60a10b0dd467799ba064372965321201ec145054b2990900f60a62c3753da14d52ca64240f609582d186e4fda1409d8191cfda040c6740a594c8481ec1270486ed48536eb40000494121b80000288a965321201ec14a130de05d142d1323040000149186e5d2dc9699d21130000a22a8437186e6f0ada25b70a180005240857ef0ada675b60358315b4cb6c069a6b062b6a9d02965321207b04884206e234cbad000012c486e2ac378174d0944c910c372e96044a66521037177909ca6740934a34d843739586e5534a69b086e000009d092b0dd1d4d6b40206ea800009b08606e65743413b024b2ee343381092b60458129d0040dc30370e93a512c020d1b604b9e95ce9b086e1bfb74d360163a3eb44b36c05baba3eb4ce847a51a0314b9e94d0000009882a594c8480f6098839e9eb5088c0002b3a10dcad2b0dd6a5f4f4276021b94b29909007b055854b29909007b056586ea72d64877a530dda65ad10f5aa76a594c8480f609908081bb5606e25ad13956d73b7088c0002b3a10dcc37052d10cab9982380d4a58e24cab99863037196b445d2a9d0a48e7a1269b621b9530dd66b2473d1966d9b05cad648e7a53acd84370c3752ac91c3d6a96cc26af592387ad73a0000f904072d943411a0a26c12379416305136193668000274339600009d080003cc102591c60a26c529b0b452ca642401ec1545552431c60a26c730218608da6c011c08e0861831fb6008e80124718289df4e5491c60a277d39d012104144d8a4d008fc208289b1cb0a8b7c208626c011d0944a0681202da209068202da2090d0081b98a10b10a303700b6882468040dd4b2990903d825e0a965321207b04841000024f02303706816d10c9aa804aa959a05b4452a48129a965321381ec14c5777acd02da239d6d886e000009482c379046b340b688e5b621b8a594c8481ec12704c3799ac56681dc4011d6c21b8000024a0b0de42b07b025ad84370000048c161b89eb07b067621b830dde2784907b0a740206ef14606e3ca8d6c21b800004a8586eb12de74d6c21bb50000126161b894b1c8968040dc000014444b29639334b08658e54e802e94104f265b6086e63763d454c344a4784740206e181b8caa340206e17d974d3610dcd586f212be2512d6c21b80000144586e2795f1299a78437c4aa74016e52c2729968040dc3594b09caa76065ac21961395ceb610dc4ac37594d469b086e52ca64240f60962c3751e6a7a69b6043731b9625d5ea3be96d810dcc6e99ce5d5ea3bf9d6d886e30dd499a7a35b6cc2636194c49a3610dca8c5b0ca665b021bb1bbe6b15c0c64678475b6cc588a1565352dbd60892e2285594dced8169516c90ae6608e90bc85e427105e44cfd00690bec1b983761791f124f3201a43721b90dc41bbc402a61c373c49782203486e43721bb080b20dc00073bc00cc0d00001ebe009080a38340bd8684702b6340000251402e78c00099826284290dc000203600c20a60dd4b340000250c02e78c000988200002620800009f8243753412004fc1000080c802000026f8098372d19180002b3a29a02400ae210370000137407502617637b9b374d8a6ec6460000ae2aca2d32edcb5f9289d8ddda9289a69f1289d1ca43753412004f84306ea694d1a813934ad000001444049a9add872ce1a09d0034335ad6c52d642682762ce1909a19d0000092500b9e300026b02b0a437020a60dd3329b1930000528694081b800009fc0d8a1995a5404a0000146154a666d8c980002842aaba63309d00000a633184cc26637e2cc66148b8000524048d7b309d004b1b9d9b5a000000531a293b309deb0a85b99d98cec86e00000a108c1bb45edf33b329d01699d984b636a5b026d6cf92d833a152574c60004f841db2aa92e7860005240000298ba63000274219e99774374c60004d8430f32eb0dcf1800132103b4f0944e86dd3180013c451665d6c30000134435e712c2513b0c0e58e62e94ce801d2694d36081bb503be1a09680d11df0d0ced8cc9511fd4268a743280c77c9d2995087414a3be4e954edb4206e128ed81ce95cec0f5c828fb01ed61408e14749107b585063a6cd860dc8fea19d2a96d8c206ec423fa8674ae740000252808a6824009b40840dda14b9f3a68545340900288a8b62ca39f3a8c98000292464a6b12005263260000a183193000052418dac73c89d2a1193000050412aeee7912a480000028a0cd5bb9e4ce809529ddcf265b1aaaa96a7773ca9caddf4eee7973b0eeaeddcf2a74d90dc183706b7bb9e54b6437060dc766b7bb9e5ce8097b9e44b48c98000288aa6249f03198522e0001496ec5fa5f0329d00cb1a897030968000001421b9a25c0c674153ae6bf2b8194ec6516d5f95c0ce65975f95c0ca74059e95c0c654d01200565b339e95c0ca721ba9a0900272060ddc739df2570339d0e78c00099826284290dc60dc66855d3180013104943aeb154973c3000292e98c0009f08000053114bac5d0e98c0009d0aa289d66b0ce78c0009b082b49ac04e873c3000288aa281d66b3a818001490eba835809d039e30002688390a0d6025800004e40ce3d60274128196534000009e20694e96d4d1d019e70b04ed9cc40004e414e71484b0ce8028e5b4d6d84376660dc80a465825b610dd9b306f402919609d0e78c0009d0d290dc306e1894d54dba6300026c2118fcc5aa4c64c00014936e98c0009908523f316e9b084fe6212db6c00004d16d9af1393f988cedb6e78c0009cb6c719c9cc2f129d0c004b6afda19c9a1b5030bd0acabed0c0c5800002888d0117a15957da1828ed82a08bd0ac68ff6860e3a002f42b3f5fb430516d9b05508bd0acd8ebf686123a54280c155bca8d0000094c08a684801298100001204077953429a048014a121bd28000413015157954a6c0000ace800012e8114d01200551081b8000050c154193ceca000096c081150639134d090024b0234206e0c827289e7830002b3a4370c1b8846e9ca676db60837096087f74fba79d94f0000288aa0103725027cea54c0000a480dc1813c89d009c84f225b21b8306ea31b909e4ce839e18001445521b92945183768dcf5343900292a68120052486ea68120053129a04801430460dd44885d021ba9a0480144594d02400a082306ef32cac86e0000149060dc4b4b6e82a43725060ddc41954973c300029243700000a620c1bd0832e810dd8306e74836b6c16d2520c274364370c1b85a0dad8324a2d0c2740a840dc32ab60b55997741b21b8c1b897975b0649416944e83972b1468d886e0c1baca95669a3621bea0c1b9569ac094e980000ace821b800005110caad35833b620dce1bbc60ab4f62fe740081b82b4ce063295b5699c0ca7410dc000105049b1468a6824009d0a962d3669a5400004d84d90dc0c1bb45f6b604a9a048014953412004c84d90dc0c1ba8af7dad833a1b21b8183751bc1adb065bd21b818370ede0d6d853b620dce1bcebc1592020f08e8c86e0306ee3192d81268c0e93c64b60cb68dc10bc61be2f99ae8c9ac5f4e8081b801283410dc431f902321a4a08a3855425f0c7e409c8d000012c4844a45a70a30970c22a2b48b4e5c612e1844a45a70a309140b2849f8cf9010113400004910000095094d0900254200004860614127e33e4040c52921129169c28c24c28454569169cb8c24c308948b4e146120819c48127e33e4040c742529a12004887c58f863f204a468844a45a70a309628454569169cb8c258c22522d385184b4195be18fc8139348454569169cb8c248a9a12004916c86e060dda0a5be33e40404508948b4e1461290000252d90dc0c1ba8dca5be33e4040c75b108948b4e14612706153b18cf9010111ae5083276319f2020626800004e85b108948b4e14612306043276319f2020a2d1cf06000571d486e250c1b9382193b18cf901071d3621b818379038bb193b18cf901091d886e0c1b86e4bb48f7a4041476db9e0c000ac90dc6cc1bbc1c1247a4f0202380ea70491efdf5e0828e8c8dc45e30df17b90c53de9111e11346c8dc45e30df17aa8c53de9111e316d1b842f30df17a2aa314f7a444794759410136902323412800024422d5c09b4812934128000258aceb81369027292268a851d702d480808c28e39e0b5202063a09a826d204a4686c86e060dda23d413690272686c86e060dd46a35416a404045a0745aa35416a4040c763307a5aa3fd416a404147464050a85ca06800078b8025352003c5c012572ed0687c1441b948b49460e8b005a814c1ba93ab97090d000008ba0220dd4d120045d012916928c1d1200800022cc0260dd3ab97091a14d048013c81000045880721476eae5c64d8c98000288aa395a2ab2fdbab9729464c00014900000a4800000a5094d02400a508000052c1a65fb7572e53a194a681200518645cbafdbab9739680552c95efb76e5c0468cabdf6edcb818e81b6dbdf6edcb818c6e9bc0cb5ceb1a70198065d8e8aa9a9001e0200928837534480112c04000026902a68120050a04c1bbc1ebf6eae5ce5497c06000292a6a4007ff0080000531106ea6890022480800004ce054d02400a0c09837a03d7edd5cb9ce8a6a4007fd00aac18370fbec7adcb808b608376000014929a09002630260dc7df7d8f5b97031d014fbcc425a1dc4fbcc4676106ea6890023f020c1bb426e9f0819d8c98000298ea14d02400a70f2e037cd6823460000a228e040be0263460000a4b03f82f819d2554db106e060dda1705f012a68120053153409002926d88370306ea2bae0be06746d88370306ea2b82b8e065b0437c6eceae0aeb85fce8a841b853412004e8494c1bbc920be025497c06000292106e14d0480136100000a6260de84905f013a0060dc920a62c196c620dd8ac90531614e816a2990d16b047d01106ea689002270200001344c1b827b2509526552cc86e2d609cad45321a2d608f602a6824009c8949ec94675b255143456acaa6b60000278be06000266083e060002760b58f32eb60000268e800009882000002720a9cf0944ec240dc271c1c94ceb7a812965d35b7c0c0004d10295492896d817279549299d6d8306e611c9449ad80c28472532d8481bb15c28472553a020acba6b606a2414944b5b036ce4829299db021672414954e80b9e5d35811ad99a512d80d4d2cb1829a1408e8106e5c14c1bac34000022a80e428c6848a08555cd00000137054a000027e0df62bd5494464d81c8002b0c02a497d9be9852d63c09d0194d2d04e065ad0da19f5372003d3804a53cac13a01a8759c735445b67cc7013b0cc7677551c0ce80a8c2380966c26ce8c23819d025934534db035ad9a6b6f40e3b4d013b620dc1837688ed86b0674da9a9001e4c0222883700001270460de21d8a6995b5352003c880400004f8441b800009282306e17bb35a92dfd813a6d8548b95d47b0676c068caea3d853ca4a68f614e9b08370c1b8bd594096a025eaca04e9b5352003c180441b80000962306e0498b4d00ef24c42518d6f4d508a9d6c06ccaa35b08a08bae25126800009f0b6106fa860dcf29ca25b6d04b18e5394cce9800026c34400013618d300004d85b061e466a63299418eb6daa639c0ee9ca654adb729e0000524c1bb403ba72a9d6d84a80ee9caa5b6cc1cb9501dd395ceb603bddca729935b60304d6ee5395cb5206e0505a5c6532811d6d998e8ca09400dd32811db3307ca380774e573a14d120044101481b820a70d1228216215531a0000093825342400938200004bc1000024f0333453424009282f80c000511554d4800f6c0441b800023b0225114c1bb469182f829a348014953409002920001ec80883753448011c8129a048014c54d02400a709837512217460001eb80883753448011b81653409002888c1bc0e72a9a12004b854d4800f5405818370bd9dba055206e4a32aad5665dd0041b8c1b89797580f9282d289d0041ba9a24008ac0860dca71ab60173331ee81158a34da9a9001e280841b8000225021837285629a600f86ff5812d80521bfd604e82231468da9a9001fd0220dc00011d044a306ed08c5346c0003f60441ba9a24008d8253412004f11837513474604b6a6a4007e40e883700004641000009a2306e2b0c1c60ce6db05bac3078b129d1b0837060dd443f49449ad81f0907e92996d8290907e9299d041e5cd1a007079734d00898f5c096c7c03000159d5352003d20441b800022425460dda254c7ae0cec0000f381106ea68900238b29a02400ac8c1bc0ca98fbe714ea40dc254c7e24aa760106e306e254c7ca2d2b9d06288371837019435b02f4206d1adb0151081b4d6d84a1154206129d30000154556cd0e5550818cec0003dc1106e0c1b944a981840ca76c072829a10329d6c0f386103196c0738f38610329d6c20dc306e2d06d0d6c0eb95a1848d6d82e5686126b6d56639c6b95a18cb6e53c0000a4b31c9ce6b95a194eb6c1570f2b43296db3074f5c3cad0ce744afe740d020dd70a60dd4abf9d0680000854080baaee4c868106fe280002130260dc9a2eabb95235b07155248a6b614a000026a0c922b5504aa55649b54dad04e92a7558273060dc2a741ce19c1bb557abb467556c106ec306e11a535d20000292c61f47472813ad8648639409660bdbc31a209d3ad845e64d35b02eaf326b60d4abcc9bac1920328d60e96510369adb18d54e881b5b6368000014458e44061386db03238f020633adb020dc0eb30612db6176eb30633ac0b9daa06126b0680c7daa0652db606a5063ed50339d090377857ca83645185106e00010681060dde7950d000045c1e500004420441b800041604183704c272246b5106e000047c10c1b884984e4c9ada6200026881f07a612613972da620002720a41e984984e5ceb602126dcdca934d836306d0496a632045b602a9cd05dcd4b808eb106e0c1b8ebf38246b00000238b1b3bafce1934ce300008a20c54ceebf38a59b8c0002321454ceebf38a75883760c1ba0429a1a60be304502469b074c608a0c9adb60a3a630450a5b6d80d91c74c608a1ce80c1b9558b4340635d558848d18195aeaac464d6cd87212daeaac4a5b36c1aa432daeaac4e74106e306e0328358170103686b6c0aeb040c246b6d99b848eb040c64d6ca8837060dc4b1d608194b6a04000524175b963ac10339d36604b1d6bd20ce59b01bbe50cb5ea4c6063a20dc41b8837081bc253e4480d0bbc929f2640d0102979253e4c834220a3df24a7ca90d02f2bdf24a7cb91a0d0ad1576c933c811340000135817c06000288aa00010e4049441b800022580b8a60dd4868abb6499e418a6902f80c000524000029200010dc04000029888375340900298800022480800005141306f421a2aed92679063a000021a80aaa68120051118a60dd0d1546be499e428b5a45c444e8000026302f80c0005185940002188088377298374cca94d8000159d1206e000014a1d45f336e036555126613a9d4cc2766df418000a481b9f06a513a001dd61222545d6122274000013505f018000a109294d02400a50d29f2afa0c000531d2a563279dfa0c00051118364391383543913a001bdfe7547bfcee80a90dc8bd86f8bd124af25b36086e6375f3409257b3ad9b10dc42f30df17ab49257b2db6c21b8c6eed28b49257d3a0450e2ab2714d0000027c229a090027c2000013507028a70254d0120056441be800023a0eaa50514e0ce8837183732828a30329d841b8306e650516ab4339f4c560a50515a72a694145de2e5cf328312eafcc811d360837060dd652a734d3600000268e35d9670659b602f9cd7659c29d0106e00004584954e69a0a8552ef5670654929a04801492d25deace14e80a1af8c20252d871b8864a10129d02c34240dc31bca14578aa99a00002742000004cc129a09002660800009e833c8a9b0be018000ace9525544be4dd534048015949674404cf17c03000159d24b59a0276d8539670cd03339092fbd813a3529a090027888b2a8a6830554754d632951d5374d841b81837685629a020dca860dcbf566b600000a488370306e2bfeb027405ff2c425733ff96233ba822314d0138000134496aa33538000139a5aa8cdd04628cd3418549718c0966524b8c604e819605a0d01293a96046434149649d4b02723432a9a090026e08837714306eaab4e5352c08189a2620002642a856cd569ca6a5810514c40004f100000a4a9a048014914d9aad394d4b020a3a2620002688c3cd569ca6a58107161b61ac41c84d0de190b2ff6950187429a0900278ea313432c8642cbfda543c4d0d82d104d0cb2190b2ff6950085b007ed0413432c8642cbfda54061d6c106ea6824009e20c1ba909a1945c32165fed2a0109ad820dd4d048013458306eb426865170c8597fb4a80c2db6310dd98de8fa134328b8642cbfda55e143ad8903701343786428bed2a1626ea0ca18371a2686f0c8517da54345b61480000a23a5df344d0de190a2fb4a878ec5200002936ccd1343786428bed2a010eb66106ec306e413a2686f0c8517da543c5b3083763306f413a2686f0c8517da543c75b60837060dc689a1bc36d28bed2a1e2d8d899301343786da517da543c746b005617d8371800d61baa0050d20025985400d61baa0050ce00330a803461bdb402909d85e9be1d00d042f68801b6b00260dd35be1d01a35c05217b4400db4801306f77de1120690dc86e42f5b0600218403840b1a02882f2defbc2641b90a00007e9802a828d02800a1740056516f7de1521a00008dc080001fa200800022980ad818008a602000088b00800a16c004c68b7bef0b91a39e3000262088a437b1570180085b0080002350220de004010870057421a3bbae08113473c60004f8400004f8486e00002720ad806002720ae030010b20100004660641bc0080210a00ac410d1ddd70418b455d3180013a126040026e09301004620595ce54410d1ddd70428eb9e0c000acba6300026c2012b94a8821a3bbae0871d1d418001321280400266094010045a0674c0000571741417821a3bbae0871d0274c0000551e5282f04347775c11233440194633c10d1ddd70448d2131c0084d00826040027433010044e063370868eeeb82147421bb2ad8060026c2b80c0042580520dd468a6933090d740ffe28470012604002642357fd234d6ccc2435d03ff8a1140049810009e200000288bd748d027dd0801f72009d60ce3419a42638010860109810009cbb278d025a39e300027434a20dd7018008410080002360c8378010041b401a2453455d318001361098080232092bbed126a92e786000525d31800132109808022e080000531a3ed126e8e98c0009e261c1ac4812d8314d60d62419a426380106e0104c04011107b2989025a3283dd0801f52009831269aaccc2435d03ff8a0c4006620002642c11d28324095263260000a4ccc2435d03ff8a0bc00662000278b0534a0c9027410370c303703ca0c9065852c79419214eb60a83070020ac028366f049d0859a98f3090d740ffffc8ae021c8859a98f3090d740ffffc8ae023890b3531e6121ae81ffff915c04206e06b2166a63cc2435d03ffff22b80800022b808c0dc530aa1b378e5a00007cd802000504a002418a1a009818a34031e083024d020dd6c01800a30b2ae030010420180100413401b19e08306529b00002b3aa85d0060028426aef1c67820c29d85d006002989c38e33c1061cecdae80300144470618cf0418737401800a4f6498cf041873b29e000051155cf0c000a109282a0b1c008170098cff430c294a98000149375030002988766633fd0c30e74d891961fa1861cb60639c32c611232023a0c28cff43d4d1cb0f0400f81004c5f19fd0ea68023a00003dfc01c853869cf300024b02b0a437020dcbb8d39e6000492040000924090dc10a48375cd03571577b8a81bb9e0c000a9092e800023102303704fdcda4800002860d27d79dd024d526a06ee7830002b3aa800022b023037139aa409d9cf300025a083c1003dbc0139cfa808279e0c000ace95139abce4cce69b26e54ca6c0000ace950e939a3487953b1019cd1a43cb9d981ee8400f65004f01c6d887953a02b6e9935400800a4ae2774a818ce804f1ac812b678d6419d1b0a82c7002138090e29a6dd23000258809728735a073943813e61a11c19d303dd0801ea60098d146b6023830468126b10dca920dd270c11a0cb3650020029207e19c3046853acc14e1821470a58339b041821470a7400007a3802b606002360d8a21d3d0d0e55c430011905761d3d1a000004a856c06002542b8860022e0d07b032664d024080049855259d8c1ec0c9a94c1000910ca7800014994f0000298cb4e8a50119d02408004b1b9bb2808ca53c0000a4aecf9bb28094ca6c0000ab0ce320e00468423206004686408004a5d1345c1196816c0c004585516070022c241940424681710c00448613083280949a1b21b970180087c0841bc008021ac02b71930832809cb69632610650139a4661c008cca330e0046423306004657198700232a8cc3801198d9da68543f0831d0285186844200111814c4628d0884002210222c4629a1cf0c000a63a90dc083731d5466b9e18001444000028890df4483738d54604ec2a0c1c0083c088d5324833a086ea8906e6a9534096c000029236de2354a9a0ceb6c6c2a54324196db300daa5432429d1b21b8106e63cd06b39dc56800000288c53dcdd90dc241b9ca1ee0275508f5c9aa400005246c86ec52e91970e0052408374de7726e9b21b8483730fde4096c34421fbc833ac86e020dcecd94340090c71b191a6c86e120dc896490c71b39342a32b9849ca4670d808a92e78600052400000a10d1849ca4670d808e80ca2b56df8fa0694c916de80a09145dbdf1e80390c163b601228bb7be3fd00e43068e80d66852df8fa0694c9149259a33be3d0072182c740000fea010702800abf801293650680001fcc02000080500a60a002afa0049b286b9e600049e05e1520dc000114404606e0d946873c60004e869441ba8a000100201906e0d94d0aba6300026c330200133049810043f0176a236d525cf0c000a4ba63000264330200131049810043d01a6a236dd0e98c0009e33020013e1187443612c3362ed1d10d8cf68f99d3653a350f742007e3009626da689880009a2998486b967ff156b0020965316c25310001394cc2435cb3ff8ab48010a594c5b099c8851bcc2435cb3faff23d020061c5b093439e300026c2ca066855d3180013210ebbc5525cf0c000a4ba630002788a5de2e86e78c0009a2042ef35874c60004e44945bc04e82502794d13100013c41911a7b580000268e8242f8c3c139b02f2464f0ce800fcf69a6c02428f9e096c06ab147cf0ce80f0400f860139a536d1a38a0f0400f820134fb4ad8c9a000009a834a3dd0801efc02a33cb49994a6c0000ace80837d400020780c83711c67969353a01c718e3969373f4a31ce0d1304653600005674008e33c94726e700f71d24928e4dceca7800014455020dc00010140641b88c10db49a96db953000029214020080602aaec6086da4dceb6c0e31f91b69372d8c0b0c7c86b44c11d00390adb49993402530adb49a968ac54b4c2b6d26e611180005660ca48e65a68982325a576f69373a064c341c2906a334682518400245034a62ca426c6049a090200121818cb00004d8632c0001310636584d8c1973c1800159d106eaa41b89e584d8c29db6dcf0600055168313cb09aa8d1cf3c1800159d0279613471b39d8605b9e584d4c78e74088589a68232c000134572587102509c780004e69658710274944a3080048c1909a5ae0c9a000027880992c2696b8529a206c9e584d2d70e7a714d9b5770011d0406134b5c29343620dd54837128309a5ae1cb600000a4830bcbeaa5a9b9d0d825f7b336a6e5b0df2575b196a608e8038396a62468080921cb5352686c41b920dc460921cb5372d1918290e0d4c11d8376460a4e848404740000fbc0470680930d0263473c60004cc1314181b8cd563260000a1092a94000009882f742007ce0261c22b9e18001498c9cf6c000a62e78600053100000518439e300027c2f0400f9404c4df09bb1930000511540000013a112384d464e7b6000525cf0c000a481cf18001361782007c202619518404e998366b4d6db055f73b409d366000004d10f1ded6cc39e30002721df15e09d00f0400f5c04e504a68250782007aa024cd05adb5854a49730104c943bc0433b31254df010ceb60328a5be8632d9829452df4319d041bad830010881885081b90e55c4834170180083c0c0493d18a688015d0e55c486817018008340c0493d18a67801a1cab891a39e300027a0e8a240dc606e03957126ab1939ed800142173c300028425b14e7ca30189277de8ca10b16a73e5180c493bef465084000013b05ee8400f0404f4f80e55ccb9e18001498c98000298800005312d8a94603124ee3d194c58b54a301892771e8ca6239e30002720bc1003fe04e6df09bb1939ed8001445cf0c000a222d8a73e5180c493bef4651162d4e7ca30189277de8ca22000009b8244709a8c98000292000014916c54a301892771e8ca4b16a94603124ee3d19491cf180013505e0801fb02352a30809d6a02315e6b400002888464c00014214650189271e8c8782e9ee3781323671bc19d30e78c0009d08cb96f025b374e4b96f0674047a8cd6aa03a7bec604c8d9f630667a7db1833a01e0801e70273825341283c1003ca04d9a0b58b546501892738f465658b54a301892738f46564000014c56c00c005674f7420078c0a9730104e812ce1608676012ce172b653a00382968209520a5a082740812836941d0304042434000116173d8001161081820212346414b189278f4644858e7c14b18927ef4644840c86080849a320a58c493c7a3238b1cf82963124fde8c8e2067060808cb6db9ec0008a2c73e0a58c493f7a32288d7ba1003f84f32ce0c10129db60782007d09c659c182fc139d083860808c86b60310e182023235b60b81fe3860809c9adb310a1fc718402022db631c4a287f1c6100818e90dc85eb618007f900f9028837105e6bd7d0356828640a5cc1a000085602b60c0042b010000205c02986f2820a4040021480a60a3eb1146800012a1847000097c091100084e0308e0001244047e6229a000049855000025d0240400212808000123c045622a44329c23e000149847000096c09110008460308e0001234045d6c4dd0000258c2380004b204423800048b012a11e6b72800024881afb6a13c0985243801074061390e0041d0106fc784f06774502e3611c000256081734041b80004018056c01800a63a88a30371a14c00025f034400080100eae803001444bc1c2d100020980ae8030014961a1c6eb708e000123040000918221b9a883731f956e11c0002420800012104437d00000288c83734279db60c0040d010de62e44eb6db31bd7e75b6d99f656e44eb540b74d5800005256c01800a481cd29ee81f753d6c06355b84c4e81478a3794c2e8218f024d000013a15b00c004e84c50630431e14b6f4dea328318218f0e75b6db1d194118231228011d9872ca086a651ced6c00c005674906e4504608cd82608ed860504608c2aa130c75b3906ee023f6783268db8f823b309e1cb66d8d08b7c27c84f0011d0315458a3407d1629ba81768b353a600002b3a03ecb68b02702c60da2c19d603e928cb025e8167251960cfa01f679e18cb0a606e6d8c0dc071cf0c65873a410002018090100083829eca3422200105047cf6535ca22200103049f7db5b00000528421beade6001e6c02a8837255b97d7609d8000028c208375bcc003cc807641beae5f47d619d800002842106eb6006002b3ab798007970094be959433b6dad830010610a7ace003ca8044be910e514e8d84e4be9f6c3397d3ed8a759b05c259f60966d849c967d8674342c9e506805b3ca1a1629437478246800004a41106e00010381a50606e03747824d35000004d84af0dd1e19682ee7786e8f14d27800048c10323786e8f14e80c75bc304d9e2952780004b84650578609b3c73a6a00375f9e3269b086e000009a220dcb2d89ccdc4f395d8b62666c4b1818eb6ccde12eaa6e279c9adb083741c361553590c24352f3ffff92443f13dab627808b6d8c2a35f13dab627818e9822491eb341148d6a127649d668401135b043700001345b106ed2b69d92759a100c5b61b631e5b69d92759a10147430a69d9277eda100c4d0d86527649dfb6840516d86489451449dfb684051da850306810a2e61a000023e0ad818008f824c6810dc956f3000f640400020f0220df956f34086e0000278ad80600278ade6001eb80800041a0641b800009d0bea2ad801800ace925ea6e0332ce1a09d0106eb798007a20200010381906fabd65340c84b5b5b60708c92b04e8dc420011e125252d94d1b90400234319600009e2469d5b6b46e210008b0800009a249dd1b04e0c1c9e3e4d8675b48f6da68d8b8a8736096d9275439b0ce843735bcc003fa0420dc8c48a1a080ca481234040ca48126b043735bcc003ee0520dc957c20945e94008b42a09df082517a50063e0ef9f2128bd28051c03be104a2f526c147580d4be104a2f53b00c580da5be104a2f53b0147441bad830010906453c1a170180083820f1e28685c060020a0863c51a00002060ea2958218f34d6c5a8658ca043090d4bcfefff268b16a19651810c24352f3fbffc9a25b00c004d100001344990c7812c2d830010e15b00c004e42d806002642b35b218f067401686046824d030361811a196263f0c08d0ce8003326a24d00e0c8664d4cb148c8664d4ce80d250681d1dd2d0d309dd2d1acc11ced2093556c11271ced219525c67400014960a09c73b48675b0077c73b48a59ad9957477c73b48e76db6c727478453b48e746e0a6487f740da41400007ea028486f86f54834000084e0201055b7490df0deb90d000021280a614000047e059f7d48fe33a0c468106e00004a20745906eb27df523f8ce851351930000531d4000013b0594768adea3460000a221f90ed376c6361b404e9b61c9466b6cc6bc494604e8a84a32be1929ea92f80c00052400000a6200000508690c94f740425904c4b6d80b9592c8266693840025a081015c1312d0434b04c4b40466a6960999db1ba0e66be0675b25683e40020380f290204a6b6f8180009e2d0100080a02f8180009d08f5cc05ade800009a2d07c80040301000013610cf9804276db0b73ca3404675b03ac0b4d6c0c239581096d829072b0213a005b02d34007ae36042546b8d8109d607c3651ad821378d849adb2ad93919378d8cb6d29e0000525b25678c9bc6ca75b048f91b096d98593c7c8d8ce831650d020de45906e8594680452c07d0b09340000027c2cb2f7db34196c0000274200002460e8cb7bed9a14e8157a96f7dbe44dcc5149fef20982314f363bc82608e818597be69a6852c7497be69a6853a0df155341934d98997be2aa6852d99a92f7c554d0a7583f6cb01091ad83adb2c0464d6d951a6e3adb2c04a5b694f000029234a4f1d6d960273ad838c985b2c04e5b602d386485b98bb44d47580007d0a41b8606e218b6834074ac316121a609ad618b191ad80a1d6b0c5949a304d6e1d6b0c59cb6c02a9b6154b0c5808e81a8b681a0cc98f52c641a041bb8a906e1f263d4b290d08840022a0848bbe4c7a9672345285abfd2354b011346000026c2000044413578eb57fa46a96062f400004c8400008f080000144405d6aff48d52c14730540bad5fe328d52c1c746075abfd23040117d0bad5fe9182018e98068207e2ae21590c90689ac61525a081f8ab885643241e2c66524b4103f15710ac86483c7411bce7884abe8d924434c0381fbb8856f46482c468034e07eee215bd1920d13401f49a703f7710ade8c9078b05149a703f7710ade8c9078e820bc606e300d04178c0dce03441b88375b0c003fb01ec14417882f181a042ade6001fc808837106fb0ab983400008782b60c0043c15bcc003f701906f20dc0002190330d0808004341045b163178a342220010b048470000970c2380004a418546bcd3550808004241000009508000127064b1de04a9211100083824238000498611c00024a0c8e58ef0675500d92c20de0ca92d714c84831b0524049e5841bc29d01250dd06f0a5b00eb3ca1ba0de1ce82220010a142380004984b5af968d00000122192ebc824d044400204242380004b190cbaf219680959e1975e453439e1975e47327c0e003db018be07001ed808f80c007b6030100084c20055500eba65a345bcc003d901906f20dec59aca0d014f61c007ae02759435ca0d0f75b4680000950b5c5321231b04a8403fed609340151a8dff6b0ca9347c0e003cf014f65373f4fd8063a0420054700aca6e779afd8062db0d707b29b9de6bf6028fb29b9de6bea281c74003fa79a68a46860349b9fa7b5a0089a184df03800f0c050c9b9fa7b5a018b6c6c532864dcfd3dad014756c180081c09c2840dc206f30682e030010281809e7a314dc02998682e030010181809e7a314d40331aab288a01ca3013cf391900816ccd400004e632c00013218cb00004f86326b8a642731b04f840719404f3ce4643c12df22b695ae299090c6c13a1025514d8cb00004d86326b8a642731b04d84088ea9a8482c5a8728c04f3f9c8c990b16a1b5d28c0a61212f3fffec9908c5a8728c04f3f9c8c9cb027f26e822f14d8cb00004d18c9ae29909cc6c13440a92579a84e3c00027309c5ae29909ec6c13902964af3759401c65013cf391901063568a6aa0000264204e121c00870d9ab4d524024a6ad02740e59ed0252dd967b419d0a8d69a68094c76812ec74c76833a0d2506a94371dda4121a00004585ae2990931b0458431dda4123460e0a589e7ce464485836ba0a594c2425e7fff644840c0eed2093460e0a589e7ce4647160dae829653090979fffd91c403e1dda432d714c8498d8228b06d7414b298484bcfffec8a26b815b3e43f3945e9d1234b3c87cea2a8734058e8304594575eb90d0c221f84a517a74188d1841c87e12945e9d0e2680c5850721f84a517a7448b6a428390fc2528bd3a2474641641bc8373034790007ae0213c1a3c8003d5012e15e1a08a0001e980850ad18d00000970b5c5321231b04b840003d1010000090c08cd94f0000288aa1ae2990918d8254212b86f1529b5c532138c6c1496b8a642418d8292000009308d714c84831b0531694fbcdd06b8a642463609109508669ae850cd37580000248891924ad6c00001291432495ba004f28d014ae13ca686a000004d84214f6b44226000144412c21e09d84961fde9153a608385e827865981097c2f413c53a005295a680164253284b018712c4a13a0059468251b0594d00000278b5c5321218d827893785b5ae299090c6c13440d7096f0584e01094f64290cac0474081b20c6165268012561b20c61672a4ac36418c2ce7409db28681db28d8cb00004c8495ca0001f608a2b477b6d3632c00013c400004f1000009d0b5c5321218d827420001f2080000266086f7360946780002689bd9840009b0cdc5321218d826c2a495bdcd8664a1afb9b14e9b0149a6c126866cd8dd269b0cb66d48dd269b0ceb600dc59e0934185bdc59e196c021a5bdc5fa45ce806e3c5849a0c6c6f71e2c65b291bdc78b19d00d940d02409a6c241a03304d36121bca0409a6c246ca000095080c928134d8c9b2800024c22a0a99409a6ca528000244246139780005241c34ca04d3673a04d5239d04d3672d010c91ce85a6c04618271ce85a6c0c740830269b191a0518604d36526b7a82a9630c09a6ce5b94e11f0000a23a146e4d9e4a0b2174d8afa9ecbcf83c3b0dc9373c941642e9b15f53d979f0887414d9c5ca0b2174d8afa9ecbcf83c2e3936717282c85d3abea7b2f3e0f0ed837213b0bec006882f3003441b90bc4179803486e9f014c1badc03486fcc0a000367401306e701a2102860682e60d0a82a61a12144370000f3601106e282b4e340000123816b8600091c0886e0001e640320dc0000906027342ad70300051148400091408716774a7800014994daec6000a4a62000486044a780001450659085d54262000482044a7800014305ba78aa484840009782169cf3741284a7800014e1aae79ad1b6a800075d00b689eb3c04e74a74e200056453d7acf0332a4daee300054e04db6c5608682746daa0001d5c02da0984f012db00000a4ca6d7630005240003aa805d01309e026549b5dc6000a8409b6d84c2086865ba815c8aa22353100025421b73b9369213100024c22dbcf204e86b81800288aa2c1726b3680c001490db382e409d0c093bf204b6c3706c9df90674086e906e33ca34d8000229020000e8201515a2794d36000089c099400039f80400004cc113cad0a80c34f6e1bf1e098446000159d0002013c13b6db61c873904f0ce95039b40039a8040db36a8800014904b165ccc274604d3266d61955326613a6c057efa69b07dafdf5b61530bb713a020dc206e4694680251a534029af83425ad7018002a8aa6b1842002242b729af8346762308400471729bdc61a53b308c21001145ca6c2f4694fc3000119394da5a8d29d09855cd250d162800011881808aa4123400009482d7060009f0f28076411548a4d02a21b80007860220dc95a076411548a5496b8180029221b80007820220dc0000298d00ec822a914e80437483701d90453278e586cc30004f16e94764114c9e39d0041b840dc0ec8229b1a729421f2129b1a023a07368007070088ec822b5cce4d54c1183c9f212954c062a4c64c00014930523af9984e98212ebe6632db6db321bb106e41392ebe6653a0261c51a1ca73439a6aa1b10dc0003d20441b92c8466870254994f00002921b10dc0003ce0441b80000531a08cd0e04e8d886e906e04b2687065b6db6db9b4003b3016706c964d0e14e8020dc206e2335c8d194adc66b9768b9d06c4370000fd0441b90ed11c093402367b44706546cf688e0ce840628686c4370000f50441b908314686cc0ec70669a1b304b6f1c18129d30000159d0d886e0001fc320dd532de38306766253c0000a23252e31c1853b096f1da8d29d543621bc83737a3a860cb60000149038cde8ea1853a1b18b8d1a4b0c396c158e58d149630011d020dd2e5034a141b8219a5c641a000101816b9800203020c10cd2e321a0450000e2c0645680430219a5ce468000025c2d70c0012e10000e2404000093822e11811b4b8089a4226000144556b980021a09ae1800254273680070e024a701ae11811b4b818a116b8d800292d7030005240002160800009309c400385016b818002989a521ae11811b4b828e800010905800009109c40038301227d1db6ef14b5cc00107058057e8edb778e74000001244e2001df0233e8fb9294a5cda001dd022bf47dc94a73a00003b60407de1343234038800764088fbc26864d6021030fbc268a5b0148187de13453a00001d30207df76e646804c1f7ddb9934042c3efbb752db5cc001090e6d000e6811c252c3efbb773a1e0d078ad30d0a2800008e8231a528000091821019a6a000026c20000242080e22b400004c84012f1376009631a04e8019459ac6a020009c83f4f2996233a00a253460667d45ad8d818c5f1104e8019946818706a99849ad8073ac354cc65b0147586a998ce80eea1a027eea34065a23712686038465a23732d8141a082e113c220d6e02c74b828c0685781a0f06810dc0007220220dc10569c34242886e00038f01906e00008fc09c69284a3100048e0438ad95453400004f109040012281119600009a82da8ea9a9a23528c40012181000002660c9e35404ce42410004820446580002620d2474d604e8254a310004bc11cb3344658000278a410004b41119600009d0cf22b719600009a20000268800002560b4b29fc9b9d31284e8045629a1833d59acdb661b3d5813aca08f4b9a680000990803647eae04a788d049e3f57067400678c7d570a701097631f55c39d010b8a68036632e6b052632e6e80363528d25004a9ab4d0000027881caa9a84a54a00005674d816caa9a8cedb0192d9414cd4a74db07f56a126b5407d0bfab519600001497c06000292051040e42cfb7011d66dbb27072167db818b31b5b2d364e0e42cfb7051db6da983738390b3edc1c740837081b917124d190d009190b8926948d01190b8926949a01a964f3217124d396800002888f5e642c496808ecc0fbd7997cb5da5a0a3a02f321466a5a022d987eebccbe519a96828e820ddc0680960682c1a121570a61a11100044e042e9c51a11100044a04229a714d15000011181129e28a735497c0600029200002210200000a62a0a29cdd0011365812d9b02a3a89b2c19d004409284b40255d4408991534b751022645ce839478b3669a0000013a125698b6c09682a7895316d8332a62cf2c2995317aa529d011c1225b60cb01460912db067410f6432c3173934c0f853f2358c2e022d8290a7e46b185c0474019943581f3328d6c1213369adb5413a384cc25b729e00005241273c70998ceb607718ec998cb6054c63b26653ac0f3ba86b603ba8d6d92872c0aaefa6b6df0300013c41f0300013a1799d51b896f5800009a20000026c2279d51b99db6c164f3fbb9fddceb606b0b36e24d6c0530b36e65b609c350b36e675b06685b8935b01a4f9a16e65b30504f9a16e67441ba9bf18900d642b54df8c480d16d2990ab581d702b60ea9bf1a903450a0001d50243d0d53f8c088340000406056d2990ab581d3028b70f4354fe30a21a00837106ea2a496e1e86a9fc614468120dc9641b800012304f45b87a1aa7f1871340000013c40dd16e1e86a9fc6245f114000565d183d6d2990a1f6b056743b78cd0ae1d0a8378c0b1df8cd0ae1d0a8378c0d1d00123e98b849a0097be98b8cb4aa025bdf4c5ca65bdf7d9ae732defd2a5739d0081b840dc9d0d68d00fba1a1269f128000a22e8c1eb694c851f6b0511543a3afba1a32f894000525d183d6d2990a3ed60a4800005261173d6d2990a3ed60a48a475f743467408b8afba1a52cc00eeb8afba1a73a0399941a01b15366121a028454d98c8d009f8454d9949a02a257e11536672b7257c22cc980475b6c085e42f457c22ccdc42862db6c041b88373b7caf84599b88514744fba80d186ab71206821aadc4834150355b890d08f8355b991a0041b8837654985f06ab7526b66c01e6e17c1aaddcb66c0da66e17c1aaddce80906f20dcc5217c1d4b811d9b0106e20dc9c151485f0752228a3a0103730be0ff577726b663aec2f83fab7022d9b297617c1fd5b811

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := (blockOffsets >>> (20*i)) % 0x100000
  let next := (blockOffsets >>> (20*(i+1))) % 0x100000
  ((blockSizes >>> (164*i)) % 0x100000000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x40002000400100400021001002031422200000000000040000000020004001004000210010020314222000000000000000040000000040010040002100100203142220000000000000000000000000400100400021011002031422200000000000000000000200004040000800210010420314222000000000000000080000000040400008002100104203142220000000000000000000080010000400200021003042031422200000000000100000000200008040000202020010020b1422200000000000000000000000080000000002020010020b1422200000000000000000000000100004010020001010420b1422200000000000000000000000000000000020000010420b14222

private def baseStarts : ℕ := 0x243c879051fa3cc758e11b6354678c31722b44f8911061ec388650a610c1a82903602bff7f6fd1f73e97c8f7deb3cd78cf05ddbb5760eb1d2ba0734e55c53806eedb5b2359690ce594318610be5752e85c6b7d6cad55a0b25622bf570ac554aa3538a554928c514a1940a7b4ec9b933a604ba95927a484828f11ba3245a8a111a1f434855081fd3f27ccf71eb3d0794f09db3a8738e59c7386708dd1b2350678cc18f310600bc9712d2580ab94d28c5089d131240444818f71ce35c6a0d01963105f0b91662b8538a213023c4287d0ec1b03105909a1041b02903c05005000

private def baseChanges : ℕ := 0xc7b9a38247b9a38229b6a7938236b6a48265aea482654082653aa38641864136b8a4864136279693866541969386654127a998968665413a9896878665413a9896868565413ab6a78230b6a4826430968682716630aa9693868271663a30aa93868271666430bba49387716530a99371653a30a9938771653a30a998868371666530988371666530a792732cb4a7927573472ca79283732c299e9673412ca29673412c9673412c29b8a59386836c655a2ca69386836c655a4b2cb8a593836c654783736c666597877765413a87777665413aa49682773082776630a8978277663a3093877765309787746665308774666530b8a4928373686362472c2bb8a49283736362532c2b92837363625a532c2ba99783736362412c2b2793827b746362362c2bbba8977b74636241362c2bbb97827b77757463625a544a4741362b22a99382757463625a544a47362b2722bd9e9787757463625a544a4741362b2722a69787757463625a54534a41362b27228d8777757463625a544a4741362b2722bba49381757363625a544a47302b22a99381757363625a544a473a302b229880bcaa988180aa988580bcaa9585818091858180b4a9988556baa99885563627a99887765698878676569c9387837557568b8783756657569887837566575630a9988781753aa9988781753a2ca997878575572c97714dbcaa9576714d4d2c97724d2c977167622baa977167622b777167622bb9a797766762562ba797766762562b9777686762562b817776b6a9988177764db6a9988177763aa998817776413abcaa9883817776937b777640aea49386579c9386574daa9386574daa9386573abc8b8367578367573abcaa9186529c93865240a998816652bcaa987f777568635a5649453d393534292217bcaa857faa989185817f989385817fa98555a98555868555a98776559e9893835755a7989383575532988d83665755a95755a9813c2ba981322b75aa9897877b75704daa9895877675704da697877267635a4d452b97877667635a574d452b9787705a452cbcaa968777705a452c9887706d5a452ca79787765a55452c9787765a55452c978777685a55452cb6a9988175564927b6a998817559564927a99881755649413c27bcaa9883817556493c279883817556492793564927a4938677564b49279e93867759564b4927bcaa93867768674c4b49413d3c35302722aa867768674c4b49413d3c35302722bc8d8377674c4b49413d3530272277674c4b49413d3c35302722bcaa91867768674c4946413d353027229e93867768674c494641403d35302722684c30a2917f76a9917f764baa93917f7640299e9181764d3e9181763e29a9988176403ea99881762bbca99896867057a996867057a9988170686057564c30987270686057564c30a59486776857564c3e30776857564c453e30877064534c302ca99887706d64534c302ca597877464534c3e302c98877464534c3e302cb7a5978772655849413c3527b6a5978772655849413c352798877472655849413c3527a49387777565584b49413c3527aaa59486776458493c3527aa867767584b493c352795867767584b493c35278376665849413c353127

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (11*i)) % 0x800
  let past := (baseStarts >>> (11*(i+1))) % 0x800
  let center := (baseCenters >>> (200*(i/16))) % 0x100000000000000000000000000000000000000000000000000
  Nat.xor center (explicitChanges (past-first) (baseChanges >>> (8*first)))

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
  subsetRowFields 21 (base (i/32)) (restoreWord (finiteRowWord block (i%16)))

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

private def blockSizes : ℕ := 0x28b800022118b8763a1b4ce6d5a456195069acd5cd990000000194c37353f14f66b7c5a4f99d5594e35500000e6a2731753aa48698ccea2321b976d06aa5240002a4e25ebf9176ad66d991265954bf148b462c800069b4e00a66b294e4ac3d990f2735f1d8e0f9900000000ae60c0d8570fad050b0f19830510f70b00000000145a0b94a5b43d63a96dfae4a76aec2ee0000000040b8d13faec7c8c63ab4b7b8b6324278c00000000b65d6d6a644d555b366772322a7a7d5b8000000010894db090e9891150ae79f47f34bef45000000002e1b78746433a9b25f299bd7575b6c20200001ed304e2e9b5a290341c48e4c2c967398f2c4800000003a7e91936750386157426a423f646981800000000c753a2f94d438fb1a903950ad11d58dd00000fa6747a0cd85a37998be7f472c580f07bc5a40000000517643b6b3ba66c33397c366393cc0484000044158ba3a1d1791e8e5f414ff137841ca44d91c12a5610c501ae6507a9b2666e9d4ab06e45d05400009294402fcfaa8582b93d1b1e331f2d74224e4000220a267542758223179fd0a973d1758f1042480000000c9a88059da757d7369a277a9965d707a8000000011a5497d05ca256b680586864d88c5a67000000000c5b890ccd8c52d697d2d61c6c69f8af200000000404bc2ccccebf463da98cd34962f9535400000000537a71a6d8785eb9784e55362c7b5029800000000b6ac989678992da05ad4e2646cc7198700001a2a864a00f47640208fea952435d33f5f2ea40002058b0244198fa9b9d2210c854526cb8ad48c800000006f654f50464d433c6c783c739a936f74800000000d18ff5756b397ab8a4c91f21691af6c7000000001bdd50da1ae4d3a321d6d966e7ae21ba20000000023c5359e4cb338b546153ee1786b3dd9400004a8b9025d279cd1a83259cdef15db385d462900000000eae49923371497070084caf2eed6e1490000000014e9da14115f1196980f64935c12129ee000000005e57602723b9bee2d2ffe6b8cac72c17c0000000088a1dda32d81a149904c586743e89be3800007a60341025c3b1cd0a814db8e06b36c43919200017a7b4230d1eb53d10cfe4c25904ad2faea7e400023d663b63ab91d052c4013cc46b345a525bfc8000000063d972527f5a7c9d745f9f746f737883800008159228d1148b98d2469306006e2f349d0b72000000019e1e27cbb530d4d5a0f92e4f4b5273a6000000004c3666655c46deca463659283e66fbccc0000000097752e51813f86393030dbd4742d724c800000000c6bcbf629e9ead3caaaaef0927b7ebf311a414be344d9304742345c1ec3025c3d0ce393ba80002b0e28a3c1948e2c1494874403c4acd07e54c80000000c4594f4faf7b5b3562958f62608c687780000000104ff1526d4b4aec904facafec53d6f09000000003c30cece60df06898a590a5c9c8ee11fe0000365e267159e8cc3b3c9d8c43a0f85c3a348748000971f0aa657020cea4a241b0a7245c46c9a4a9000086359f0d648279aca66f361e930d723b9787200035f14be5f4ea71372717abf915684c2e179ae40000d8ea8d6630af925e1a522cd166bb9987a344800027b05c672571dcba331c8d12c6c63b42095c90000948f2e4462f2c0c1625c639a0ce7c24984d1200000001bddebb99ece13e1dd9b10e60bd72310a00000000269da02ec4b234373c2a1628c4de25be40000000079625a29bafb25227f5084677177689080000000088805a76789a92c6e363a69298aed4cf00000000084c2aaa7296170ed756d7d789cb52dce000000007075c04659d0cf5e5659312cabb33cbbc000060b11ef0c9dcdfa0aa3b1e202ad3298d168c900000000e5129323917daf069a9d5ba34cecda8300000a879278f8a8401489106552faada754749de4000000043c6352925a3aed140e7daa23036ae2d4000036974b44128b64e45c5b3b1c136744119cd490000000165dc86d2e346acd7747d994374dc7aaf0000000017347d35bdeddea3f3b4b295e4dfee5860000000042bbb5c23237be5237202e36ddb3c835c000000006d705e6a556896895d6e6d8e615e599480000859aa84f10aac9a1227237150a68c2596ccd200000001454950ece1c66af712ba115dba4d424e000000005eba38aa2e61c9c448d454d254d438d34000000004b82c4542dd287793a8581207a56536c800000000f0a95c7860a4db66f0ccf8ce50a27e7b03f188821803d1d46b20104324a43dcfd89d3e36680003cad30046289e6594120cfc624ca95fc8d20c8000593da4695398b8f07e1f0e870586ab61eee3900000001c341eefac9072f3ef8dcaca4325d075f00000b8582f8d89e5c31b014abd87b15225732a4e4000000051a5a435a72bd8c5485fc956d8d8ba4c40000000068906c384a406e72be75766a958f6b978000000009f1ed8bf7d1ae32b2c9ee51a596d0cd900000000305bda21967472114a138f2d549a931c2000000005cc641b5c71e343cafa829acaeac23bc400000000983339e05739b66249638a3c367e6a598

private def blockOffsets : ℕ := 0x2fc55bf012f1c1b9beadd22b45bac721afd86b5b3ab652a78ca7a1e94fba2f3a85d09ef7672729a77e60ca94e0e493c9035e38468cdce2d08892b21df085e620c6b80a45fc697cca1eb1b78b85d8c1745d1cb68709a1b9e36bd9da60f666cd91fe6234980175d8516f9c59ce15bba552714d74516e53f7b4e3912fc949ba51a574352503c93f14cf53a3bbf4e809388d8dc5234c1cc6182f600b5dc2bac0a40d26f2c9130226f882cb1e5f4721a1a3f062291706c5058116503c0e0cfc42bc408d1c1c08051580d22019d40000

private def blockData : ℕ := 0x1a87c84e42f21fc5c6000d43f3f97c9e3e3000dc6e43fe1ff0fd600371fa2761fe37c5f89cfb003517a2744e42f21b90fca300552e00dc5f89c001850800e27e17f0fc300dc5e8bd87f8e02a27307ec2f3c06e2f45ec3f44e60fd86ec2f4c0d21790bd179280b42fa1bd0fcf06cc2a3746e482a37a1bd0fe0c1400811802e40aa50228690dc86ec8440022380800023102437106e20fe0080102100590880045b805529c09a340001178146e8dc0001114051b88aa0dd41fc18280101f004000116a015a6704093486e437642200110c040001168121bc64c8710009f0c837907f0040080e802c8440022cc030dd33820ca0fe87e43f47e4375bc1100159c6e8df75307ec37535add338214c0ff41fc83f507e1037d5786fa0dc607e56b74cf99a3983fa1f90fd1f90df1ba376983f61bab5b48e0a2d004607fa0fe41fa83f081bade08800acf0df41beab60dd6d6e99fd0c7307f43f21fa3f21bd271a0400a7838dd1b8c1fb0dced842430cc0fdc3fd07eb07e36c60e1867486e437086f20de41fc0100201e00b2110008a500c1929a20fc87f43f21bab8de86ea0fe94c1fb0dd6d7465a83f21fd0fc86e0000149c6f4375bc2200292a0fc000028c260fd86f46ba32dd107e43fa1f90df1bd0dd41f92983f61bb0e2a642503f907fa0fc206e000014c786fa0df4607e508e2a646607ee1feac1f8c238a9ded4c1f90fe87e437c6f43773cc74ac32b0292a0fcc1fb0ddc90ba1d07953a103f907fa0fc206eb784400531e1b940df5a81fd8375cca590940fd6f0440056787fab07e30e652c8cc1f90fe87e4375bc22002938de86e507e60fd86e64873297f953a20fc87f43f21beb8de86ea0fcc1fb0dce909a591941f90fe87e437c6f43700000a22a0ff4c1fb0dca8dd2134b253b720ff1fd0fc30fdd2dae2248629d107e43fa1f90df1bd0dd1f987ec375346c9a758dca07ee1fe83f583f219a1b4a550c08ea3746ee2a372837507f060a004388043815448a1a20dc41bb2110008a824374837907f0040086f00b21100088500c09146d0fe87f43f683f295b0245375107e20fc41f8207e464c8710009b0b6778935480000a2343fa1fed0fcd03f000004c8627bc481390880047d0161bb0dc00008fa02c37550a41c1938b766871521006c1f84e6a12419da1fd0fd43f340fc40378902507e20fc20fd103f111837890674c84400238e37c6e00008e38df86fc3f29068934d583fb07ec3f581f9d91a481283f107e107e107e0ded646be29a7486e43721b841b883f8020042d8059088004710164b528690dc86f90a4374837907f0040085900b2110008de0323e6d4246800012b81a1bd0dd1bd2a837507e38344c44c4323680a8f9b50934a1fd0ff5a1fb41fa6010026c23af47cda8ca87f43f00000a2343f340fd300801321dac41543233c37e1be373837707e98828861929d3c1ff83fe1f9e07e4d5196b963819874be936ff7c426804c3831d49b5d1e213402e78e0661d2ba4dbfdf109a010e0ca4da687109a010739aa2f52ce8a0fd41f941fa94f3550dcb834c43892f9a988fffe45f0119a0d209d35311757c8be021b9f069887125735311fffc8be023834829a9889a9e45f014642eb3519180002b8eac8440022e80b0dd86e61b80000990d83f0c45ac04e98cd06904e9a988babe45b0131c1a414d4c44d4f22d80a4916b012d30dd86e61bac1f84e48b5819c3f61fb0fd607f088208420804f88a9b90ed3a70df86f8ddc1bb83f7854de1f883f21f90dd5e1ba837581fb28c0fcc1bade1570fc41f90fc86e0000149e1ba8375bc2200292b03f00000a108c0fcc1bd0f0aef0fc41f90fc86fc37506eb03fd4607e60dd8d61d783f081fc83f081b80000511f06fa0df4301f9a434844edc83f707ea0fc3341a413a8a622eaf912c0461fbe293376277c1f840fe41f840dd6f08800a309c0dda06ecad80fd606eb0e1d6f0fc41f90fc86e00001421c6f437b07eaea303f306ef2a885089e1f883f21f90dd6f08800a63c37506eb03f5bc11001590c0fcc1bad0a7885099db881fbc0fda07e33a8080c1445607efca81ccc26787e20fc87e4375bc2200293c37506e581f8c0fcc1b98aa092f099de1f883f21f90dd5c6f437b07e303f306e49850896dc83f707ea0fc183f7514130a133bc3f107e43f21bf0dd41bac0fc303f306e5b2614265b107ee0fd41f8183f8da439b26142e7441f883f107e081f838de65a35c37e1be373837707f4aa092bcc8c9a107e20fc41fa207e6ae092bcc8ca88b2110008c40b0dd86e00002642c37db07e04812579929b07f60fd60fec1f9240a478bae48474e1ff0fdc3f783f07c1ecdbcc94b87fc3f70fc9454e128f821852c805e07e3a4da24188ac0a1a0766bc5453a63a20fc41f883f440fc66a53406be2b9352b400000a22000014d04ad9ab607ed07e00000a48c0fc0a15d42740a2867e5d6c41f90df786e8dcab28c0fd86ef15665dd883f106fc3746e5bc11001595bc11001521181f98375a86274a276080fc206fbe0dd41bea30370a82b289d883f106fbc3746e181f983773969594cec41f8837e1ba370c0fcc1ba8416d2b2a9d883f106fc3746fa54607e60dde8b827289c41f8837e1ba3773cc74ac19581590607e60de503099394cec101fa40df7c1ba837581bb34124e533b107e20df86e8dc181f98377095924e553ad883f21bb86e8dc0c0fd86ef3972eb620fc41bb86e8dc0c0fcc1bad4712a513a0303f181f8c0fd53c3a81fade08800ace83fd0d84d089d366c76bc266101f9d01fd05b1daf0a9d885a1bd0de86fa0de0c14008560292972c243486e437f140001178121b8837107f0040085202a71df94b96523486e437000025a0800022d02437e5906f20fe0080109c05c211fe51758089a50fe87f43f683f12b5c210423fca2eb05150fe87fb43f340fc000014c5ca084108ff28bac1c61f90ff487e907e9ca02004c85372821042287e5175848f0ff87fc3f9968488e0a937e487151a01781f8ea0882b651f280e70c0d1d1607eb03f307e180fdc210423c5a5175838a420e37c6f8ddc37e1f8d0a084108f16945d6123a4a00004b871be37c6ee1bf0fd140847f8c22eb03134107e20fc00004f1107e081f8707d8423fc61175838a68e80001261c6f8df1b9c1bb83f21c7d8423fc61175848c1f883f083f040fca3ec2707a119400c758ff1fe3f383f404a37423280089a000012471be37c6ee0ddc1f90a0946e8465003150fe87ea1fa87e51ca0946e847b01251da1fd0fd43f683f0e0f89346841b88370000478486e4b20de41f9cf8934d041f883f107e081fa601002789b269f240941f883fd107e881fa60100268a6b34f920cd0fe87ea1fa87e49962ed6ffc048474c6f8df1b9c1bb83f23e18a049a70ff87ee1ff0fc840e7c36c534a41fc83f483f907e16239f0db14f3a20dc41b98a4374837907fc58a1a20fc41f883f040fc6f4a2cd1a000047871be37c6ee1bf0ff58a251669a5148384a2d72438a720200008d0e37c6f8dce0ddc1f800009a29fca581283f107ea29070945ae48714dc0441f841f8d2ff2c229a74e1bf0df86fe0dd259d1849a107e20fc20fd103f1bf9674632e1ff0ff87fe0ff54f6ff2ce8ca787fc3f70ffc1f9ed3ef94b0a771be37c6e706ee0fe61bc3fe1ff0fde0fc865628d91787fc3fe1f9e07e65629a035e5729aacd6800001444000029424b9aac0981fbc1f80000292303f0b9a7c586740a84d0a2512ecb9a144a674f07e20dce0de86e169f0f5f145022c7e43763746e61fb3da7c3d7c51cea8e8181f8c0fc607e8d12211281fade08800acf83fd1719226a3e90831d36b8c9135116a42146101f9f01fd0dc6489a88b5210e3acc383a516b23c428580f47293a9fadc9acc383a516b23c418583143149a8fac08b757228a18a4d47d60c7425143149a8f94a1476f81fa40dde0dd41b89450c526af852851c3f61f987ec3f219450c526a3e70dc948e90dc86e437885106e20fe9056ae0d637c6f8dd8d18948350c84e03c37e1fb1a312906a1907816361a21b90dc21486e00010681906f20fc00021280ae34c6f8dc000097838dd8d18948350c84602e0ddc1fb1a312906a19058159629bc3f107f8fc87eae3721bd0de94c1fb0dd6a9659ae1f883fc7e43f00000a4e3721bade1100149a1b800005184c1fb0de8a9659bbc3f107f8fc87f8dc86f43725307ec37595b5e09783f081fb83f907e000014c7c1b840df4607e53cadaf0cf83f081fee83fb07e33cadb376a787e20ff1f90ff1b90ddcf31d2b0cac0a4d0dcc1fb0ddc73ca7807953be0fc207ee0fe41fade110014c7c1b840df5d06f60dd251c0c12b7822002b3e0fc207fba0fec1f8cf28e0619e1f883fc7e43f5bc22002938dc86ea1b983f61b98e79470972a7787e20ff1f90ff5c6e437a1b983f61b9cbe890c32e1f883fc7e43fc6e43700000a23437d307ec3729c32fa24314edb707f20fe87e30fdd10cb5912431cef0fc41fe3f21fe3721bd0dc60fd86ee584d9218a5e0fc207fa0fec1f9a6584d9218e7441f883f083f081f8376a51ae1ff0fdc3ff07e2a0e9ab4d083f107e107f103f15795d350970ff87ee1fca708b1a31291e6a1949781f8f1cae9a8ce8a1bd0dc000208d0df41f8a56c0b51950fe87ea1fd0fc917385f863d1e1251dc6f8df1bb1a312906a190c81e1bf0fccad4a0dc7f8fd8ff87e2a1a9434106e20de9441bc83746a51a083f107e107e103f0e4754d424d15c6f8dc0000910e3763462520d4321102e0ddc1f9271d53519508000293c3fe1fb87fc3f154dce3aa1653ce98ff1fb1fb1f8d38efea2ca7970ff87ee1fb87e30471ff50b04847787fc3f70fde07e6c68c3761b986ecb60fc66861fb0fd87ec3f33b314eb0fd87fac3f61f9c5661493a72d4d30ce24be93623fff201026534627526c43abe40204e7a9a619c495d26c47ffe402054d18a93620d4f2010247e68e614b3cb534c33892fa4d88fffc87826534627526c43abe43c139ea69867125749b11fff90f054d18a93620d4f21e09c1c51cc29a742de220027c3e0ff9461534d5256094fec3ae3260000a4c64c00014c58237dfc42275b7c3f78dc41ba8376c607e60dde732c4225b7c3f7c37906fa0ddb181f98375bc732c42674e0fdc1fb83f1c07e4d49108966707e0e6f75947a685ceb64acc4a17c3a6b719600009e2cc46fe17844b5b000013459893fe1784cecc0d678fb1f5e173ae0fdc1f8e03f1c07e4c45e1126b6606a6b576bc2a5b3314c6b576bc2a7441b8837106e10378d9a58483686f43750df41fa05336696521a107e20fc20fc207e1e5e43336d58088d083f107e107f103f2c2b4329a683f0407eb784400524125e1ba40de450c07e30ca94d8000159da1f883f571b8837a1b80000531181f983759c5436d0fc41fbc6ee86e181f98373e4b0304ee87e20ff1b8837a1b80000524607e60dcd92b0c13a683f0407eb784400508786e903725281bac0dded6e87e20fc0000298e37106f43700000a70aa303f61bbc990bd0fc41fade110014471b883750dd6f08800a508607e60de4c2931bd0fc41fade1100149c6e20dd4375bc220028c2303f306f247cf3badd0fc41fab8dc41bd0dc607ec37334add0fc41fe37106e0000149a1bade110014c4607e60dcaa2a6b75ba1f883fc6e20de86e181f983746e6b5b78fe41fa83f060fe1711b3413add0fc41fe37106f437d4607e60ddee3fbd6e87e20ff71b8837a1b80000511181f98373540eec4ecf1fc83f283f0c1fbfd2563bb33a683f0407faf0dd206e5037581bbf6ad9c3f881fb40ff5607efe74f7bba1f883f637106f4370c0fcc1bada64876275ba1f883fc6e20de86e303f306ef9fbd6cf1fc83f507e30fdd1599a726ce943fa1fa87fa0fc999c369a31be37c6ee1bf0fc660fecc30cb1fe3f63f63f072e83fb364a79de1b90de85e303f4fa6b8901a20dd17bf80b42fa1bd0fd72fa6b9903486f8dd1b80405307ec377305de5f4d7720d21bd42e3746e000087f00983f61b98420f72fcee1886f290ff1fa3f46140008cc0842987ee70ec2107b97e771c46800012a121fe3f47e890002310308e00012f04c3f740761083dcbf3b8e268000126121fab8fd1fa30a00045e040000968261fb8f80d8441d48f19c16291090fe53847c0002938fd1fa240008b40c2380004ac130fdcc1f01b0883a91e338347443fc7e8fd120004560611c0002520987ee8c69a8470000938220fdc3fa1f924d2bc711394c437a9e51d01db07e36a33409907ee0fd41f800022702581fa5a8e72533a43f63f47e8c280011281187ef8d21fb1fa3f4480011181187ef9a020ff87f43f0000442075b07ea5d07e0000144787f43f249a578e22729886f53ca2603b60fc4c8583fe1fd0fc00011d04000029360fe8995740207fe0ff41f80002360c8256d61555ae82ddb47e8fca07ed1bba1bd0fdb7a2c5808262679d2b84a7783d6c0145e661d2b84af783d6c01581f9afb937420ff87f43f8c2800113059afb68d10ff1fa3f4480011104c3f766beda68a883fe1fd0fc00011e1583f5235f6d43f00000a4e3f47e89000234261fb4ed7b04e920fdc1fa83f0000458752c0fe078f60968a0020051133ce0f1ec3320fe800801497067078f629d3306d0f1bcb0cb181ebc1e379629d21f9102e3f47e30fcbe69434000111e01907ee0fd41faa15607eb666b4690fc000111a01c7e8fc62987ec1cec8d0c9a00000988220fc00009440f0fe87e4b60fc418c39d91a3963c240028d0200000a340ca000111201d35e313101621946815334230cec8d004641fb83f507fab03f668461bef91a018eb0641494f416a79258135e320a4a620b53c92c0924a010c24b025a118673df234051d18f09000a1c08e1650000883008d78c4c40588650e04d8230cec8705022c78480050a0400001428194000220402d35e31310162194281638230cec87050639e95ce08c37df21c1428e6fb58461bef90e0a1c75caa2832d3f6d340000274200002660b1e240027421694dd825310787ec7824002b3e0ff71bf0df87eaa9cb4a6ec333e1f07ff03fc6e706ee0ff5cb4a615a94ce87c1fb1e09000acfc0ff786fe0dd4b4a65d194ed800009a220fc207e4370837107ef0800f2700758a5a530a46339d800004e4207e080fc41b840dde1001e4a00a2929810d1180475ea43f15fcfb049adb1e120014e12500008d602e4d60cd33892b845e8dffe46b016bc626202c4329c24b4bf9f6196d8f09000a5092800046901726b06699c495c22f46fff23480b6bc626202c4329434b4bf9f619d0ccf3a5708b577c3c74011bccc3a5708b5f7c3c7401c7e58efec126aa63c24002842259400023280c86699d2b845b2ef88ca022ad31dfd8654931e120014c4000014c6500008c602a2146699d2b845b65df14990cd33a5708b65df118c04a5a63bfb0ce8050698efec52d9d0ff41fb46ee86f43f6dea50698efec73a578e8274988f53c81700b4af1cc4e9311ea7902e01695e3889d2623d4f205c0251bd8e937a1c3c4c0147ed2bc6274988f13c81700a83f695e3209d2623d4f205c0257b1d2a860f130064364d02894f9690fd8fd1f8c3fb04a3461fb1e240027e098be2b0dee16c1f82282d342bcac3fb07f3008013a81662510104a92000014a163c2400292c3f581fcc02004e6070a251010ce86561fac0fe601002710397251010cb5bc7ea9c0ff5c6fc37e1f800009b0a95ab928808a768fc503f237a1bd0fdec2800f05004a25c2b928808e768fca07e8dd437a1fbd85001e06009e6d5c99558239df0fcf01fe373837707e0000268ab572510bd4e6d1d3443080300857ba710c1ffc0257b1d3a860ffe0161f95d3403080300f54944751a968050a5088ec61269b47e503f551ba86f43f7b0a003fd80400004d85e5744763196c87e903f63c24002924370837107ef0800ff20163c48004c858e95d11d8ca74d90fd207e4370837107ef0800fee0163c48004f1625d10b463296e87fa680fd1b941ba83f37ae885a319ced883f0837106e20fc3a9eb9c756b8ac69271d287fca680fe86fa0ddec2800fe2013854d009400004dc1781a61d68000014c400004d41109a108983f4407fa106f20ddac189e8162193304c23829099df0fee07f8dd8bf17b837707e308205cac26e08eb643f481f800009a24370837107ef0800fce016a2403844ab240384ce80ca5025874d3620fd101faa4374837907ebf124225b6107e106e20dc41f8db7be3ab0969211d37c3f1c07f8dd8bf17b837707efd02484aea5b6f87ee1bf0dfc1f8fd5fa049095dce863c48004ec1b16c1f816534da3f54a07e8dc00004e41a1bd0fdec2800fae01a568be16d6c87e903f00000a490dd8f12001370441b883f784007d500b1e120014616aa5f0584e9ba1f8a03f551b941ba83f128fcf8b096c41fa203f63c24002924374837907e63c24002989a7f3e2c674d883f4407e4374837907e63c24002889fdad258cb6d883f0837106e103f07affdad39aee74a1faa680fe86fa0dc6b15b21fa40fc000029243763c48004d8441b883f784007c900b4a9d66e9b107e880fd521bc837907e7feb6b6c20fc20dc41b883f1b57fe7755b4f3a6f87e380ff1bb837707e7a06b04a5363d9200154e010d57e81ac33ad90fc207e10dc41b883f784007bf008e666961269bc7ef07f8df86fc3f314e6669632d90ff207e10de41bc83f784007bb00ea433999a594ef1ff0fd8df17e2fe1bf0fd45d82d67366b823a43fc7e8fc61fe2dad30990d083f70fe87e90b60fc96d6984c8d03174590080123816e56f2dad30b93412800004c41000013b064020048a077b15aa832a5f66e90fd20fc3ca5a13419ccf3a5708b577c3d58046f330e95c22d7df0f5601c7e707e3ca79d3419d15032ad9a6a9263c240029214ab669ba02daede04b087e6906f20fc91daede0ce883fe1fd0fda48a69b06d6324d6b606f8f12404fac2961c49013e0ff1fb6706ee0fc70e2eba3453a081ff83fd07f9f8a68d836bb7e6b5b037c7dfe04fac2961eff027c07f8fdb3837707e487b4dd1a29d6c1b72a8d0250aeb89449a01b955d7129969b75575c4aa730c7f2b88b6ae1917ce8c3f6c0fcc370b961694c9a70fdf03f70dc8eb9616954b30c7f29cbe5859917ce8837e1bd0dd607ea9f9d06883fe1fd0fc882d83f84fd372243420ff87f43f3a063a574ac089e0360fdd837ff4dca91ae5907ee0fd41f8000113405607e9558fff4cc81134907e00002742e0fd41f9d031d2ba56044b01581fafeab1ffe999062f07ec7824002b3e0ff786fc37e1faaa34bf558fff4cc851f81ffc0fdc1b9c1bb83fd3a418cbb529f81fb1e09000acfc0ff7c1bf83754831a94653d03fde81fa8372837507e690632e46339db6080fc101fc8374837907e2904602aa23008e9e0fd8f120013d07c1fe8bc37e1bf0fe2154f34b81fb1e24002760dc0fc00004ec1706e62b837707e000026f02f464e818e959d2b02b3bb03f63c120015c7607e000026d03ad2d83f05c2ce980000ace8af7462183e3012bd8e8d4307c602b03f3fe5cddb2bd8e8d4307c203a0ff41fa86ee86f43f6797612e04eda0aa98b05b76c81fb4837483f6b0627a058864c4153a30b09af7462183db010603f3fc58584e9984db530ee66f03f280080149c3ea1089d19aa0e312b1a32740c74add2b02921dda62dd6c0fdec0fdd83f1cd8b5b6d07fa0fd4377437a1fb3c3acd884e9f03ff81fb8373837707ea2b6a535b081f840fc9441b841b883f78400796034b36d4ad6f207f903f00000a6320dd20de41fbc2003c90100000a30bca6addf40ffa07ea0df541ba83f297f3509dec0fdb03f2c1f897f1b64675b0407e080fe41ba41bc83f6b0627a058864d8554d5ab5b6c207e106e20dc207e0fde6ae9733adb3f07ef07e32a36ad6d9ebc0fcf03f29223d4276c00ed9aa3209d3309551194d319193a063a57d2b0278aa8e688c259e80000268c9c734463338e5812329d36180fd07d1d52b3a30189a0240230fa3aa5674607176e1187d1d52b3a3048e883fe1fd0fd60fcbb0d040ffc1fe83f98d483f707ea0fc581fdcd1e0fd8f09000a109c0fc9786fc37e1f88aa7ae07ec7848005311c07e000014c5c1beb837707e000014e132e17418d28df9130fc57ba510c1fe0b8a7cdd58d4e8f81f9e03f706e706ee0fc95b52b42aa68477c8987ed614d9df266bdd28860f704c3fae833be4ce8f81fb1e120014a13c07f4be0dfc1ba4656b55e83f281f80000518686ea1bd0fdec2800f307579e646dd840fd207ec784800508420dc20dc41f98f048005518a0711184ed840fd207ec784800531106e106e20fc622d39184e6103f481fb1e12001447441b841b883f784007d0d166172c2730407e880fe41ba41bc83f3583972c6759f40fd53407ea0dca0dd41f9228dadb6d07ea1bd0de87e361f0896b69a75b6080fd101fc8374837907e3aa3184b6d840fc20dc41b883f0ef79aa25ada79dc6e437a1b8b80a60fd86ee638dac481a0c0b8dc86f4370000f15004c1fb0dd8b08e36b520d21f90fc41f90dca1441b883f6c15ac58471b5a90d63fc7fc3fc6ec68c4a40d4322c80f0df87ec68c4a40d4322302c43fc508e3560446887e43f907eca43700004420641bc83f00004570130ecff14238d585134c7f8fdc1f80000990e37634625206a1915405c1bb83f634625206a191f04cff0ecff14238d58916f83f081f800043901d07ead83f79f9fc367f0a2386d8163703fc81f800043701681f9607e7e7f0d9ec6288e1b6068f80fd101f80004350123820827076404759587ec3fb07ec68c4a40d4322e0b0dc45b07e2107336c949b1931a312918d43264343fa1fe83f00004541a1be83f000013e127c20e66d9396aa083f081f80000278be4cf08331bc808ece1fbc1f94b7dbc20cc6f2063820fe207e000009cc99fb2866379031d50fe87fa0fc00011a1a1be83f184146136c9c9a715ea69867125708b11fffc88202e2c14d30ce24adf1623fff910404c3f581fa7420c42379011670fdc37e1bf83f1ef37420c5a9b612e38eb041f8837106e103f0fc106637726e089a670fdc37e1bf83f1eeb04198ddc9b862d820fc41b8837081f89b4c08331bb9370c771fe3fe1fe37634625206a191b81e1bf0fcc786b0fd87f60fcc37b16c1f8c6e3fc7ee0fe971bb1a31290350c8cc0b837707e4e4535a841f883f081f800009b08837906e5bb935a083f081fa880001445fe3df90260fe207ea200005278f1efc833a6cc7e707e4e4a8f204b670fde0fc8eb654790674ce1ff83f1f019ab4d3670fde07e4fc3350969bd581d65fc33519deb050e5fc33529dc83f6d03f6c0fd03945e5f1939d8e0fdc1bb837781f918b770c74ba9d6cc7fc3f15b0a8d041f883f081fb28837906e79b0e9a571fe3f707e000026438ddc1bb83f16731089510000292d9c3fe1bf0dfc1f8a99d9cc12ba9d3663f637c6e703f1991eb04aea5b387ee1bf0dde07e35ec8f5825773ad9c3f781f91bb0cc6da904189adb5787f20ff41fc1f8001098125183f7219bb0cc6da90428b6c0000293c3f907fa0fe0800108817c060002988c1fb9843376198db520871d6db87f20ff41fc1f800107810c1fa19bb0e726da90438b6dc3f907fa0fe0800106810c1fa0866ec39c9b6a41123a0703f881fc1f80010581119bb0ac3b6d4821c5b1c0fc207e00010481681f9607f0410cdd84248e4920891d107e20fc207e20dc206eb0da1fd0ff41fa86fa0fce358ff1ff0ff1bb86fc3f3164736958ff1fb83fc6e706ee0fc00004c413c45695f07e903f00008782503f25581fbca5e26ebe018000acdc0fc101f80004341e81f8301f99613c04eae07e080fc0002160f40fc180fccb18d027c1f80007ab00940fc607e258411a0cf80fd901f800041c112de0209d19c3fe1bf0dfc1f8f98e3222e65820fc41b8837081f8f7c638c88ba9d36107e103f0ea329ad787fc3ff07fc37f06e6a91b5ae1fd10000288f83f3fbaa88c270e07e903f0000830940fdec0fde45755118ce9b083f881f92ba48c25ae0fd207e00010c4a07eaac0fdea5acd013c0fc101f8000411e81f8301fa96bfcd067c1fb203f00008499770104ef60b8fc87f43f30fcba08b683400021c80b83f907ed03fd85581fd1f90458c86ac500004720787e20ff41fd83f21b23f208b391a000086a038fc87f43f00002520987f12f1e4f90458189a08c0004330157943ad25e3c9f208b05146000218808000052400002942634625200d4329345692f1e4f9045828e850fda07e9baf2812d6643f081f90dd5106e20ff569a775e5067321f886f20de41f892feebca14edb325e93c58c8cecc41f8203f106e20bc417840dd53baec99aee74707f20fda07eb03fbbbee812c68c4a400d432a8eab2f4eefba0ce346252006a1959dec9fbbee853bf07ef1ff83f78df86fc3f6a4d9bbbee853a114192e94680000970b1a312901a864b84275bad3431a312901a864a8441f840fc86ea8837107e4ad51ea7412930f0ffc1fe37634625200d43298f0df87ec68c4a401a865258dd8f53a19d6d80001221e1ff83fc6ec68c4a401a86511e1bf0fcc51ea0cc8cb6dd10000962d8ff87e2b3f1ea0cc94eb6d8d189480d43248840fc101f8837081b98f5222c65b600004a787fe0ff1bb86fc3f19763d488b29d6c7e45b75a34c20fc207e21bea20dc41f8d0eb5d049ad8d90fc41f993363ad7432db36db66cf9b63ad7453a6081f8203f0837906e475a1991934db83f381f9e2fc5ee0dc9b38d3e6097045b6e1ff0df86fe0fc541db38d3e60970c758fc87f43f30fe412868c3f31421586eb0b60fc03581048d287ec68c4a406a192f058d189480d432420d0df41f80001248104835810c9aac22600014616521fa40fc86ec68c4a406a192e1106e20fc00009682d18920d6045294d8d18948c350ca4ca708b1a31291e6a1942194d8d18948c350ca10e3f381fe3763462520350c9583c37e1f800012a161a71241ac08e74de3f381fe3763462520350c9483c37e1f80001261617d1241ac08e5b21f9203fd21bb1a312901a86488641bc83f000024e085bf1485602008ec61fac0fc96fc521585d4063acc7e703fc6ef86fc3f6c38de4812cc7e703f78ddf0df87ee871bc90274a1fa86fa0fe4508ca35b21fa40fc86e106e20fc0000950b4232369ad90fc901fea4374837907e000049844f19184b5be1f9e03f00000a23c37f06e259e32319f07ef03f52c22c64653a6c107e20dc41b840fc7f9f92e8965dcb6c107e20dc41b840fca3cfc9744b2ee74a1fa86fa0fc0b28d6c41fa203f106e10370ec2da69b6083f106e20dc207e1e9fb335ccb6c107e20dc41bc40fdbb39fb335d4d0fe86f437d07e4b9a2af666bb9d6c87e903f21b928837107ed30a8d378fce07f8df86fc3f63462520350c962c3a5874d36c21f883f0725a442252a4f8000152194d800015216d98ff87e2ade7842275bc7e703fc6fc37e1f98b7c3a35b6d8ff87e2a666f08935b6ccc36db99bc265b21fa40ff486e20dc41fa84f6d62133b6ccc4acf6ae26854eb87e20ff41fd83f2b60b41ac7e43fa1f987f132ed04321aa50654cbb410c8d0000126163462520350c93085149976822934ab609d8c5265da08e529e0000525b04b1c3149ada08023a6c28c30935b4100458194e186126b682018eb1fb62fc5ee0ddc1fab69976d25dc8d610fc207ec86ec85e42f106e20fc736118cb8ee60571c4d6a1ff40fce86f42fa17e83f6616c231971dcc0ae48b087e103f6437642f2178837107ee66336118cb8ee6057247787e20ff41fd83f2dc0d685e1b8837581fac1a840004160787e20ff41fd83f2ec35080008240b83f907ed03f115607f31a4200020702e0fe41fb40fdee8c0c74afcac0970ac0fecf14d0103f040fc41baa42f2178837107e4ad49f70b89783f783fe1bb1a3129006a194c717e2fe1bf0fd8d189480350ca4b15d9f70b99d1e0fde0ff86ec68c4a401a86511c5f8bf86fc3f3127d404b996d99c3fc6f8df87e2a5f9f5012ea740203f0203f081b882f105e103739c319ae65e0fde0ff86ec5f8bf86fc3f19bb386335d4e9c1fc83f681f9607f609468194708a0b4d000000990b1a312900d4326432144041281f9207e20df485e42f106e20fd56a4b0a2525d4edbf07e381ff0dd8d1894801a8656717e2fe1bf0fcc4961449c12ee76d8203f2203f081b882f105e1037396144d735dceb63ad2820934783f1c0ff86ee1bf0ff56286b4a0865703f0e03fd706e706ee0fc0000288a861ad28229d8caa104b052d60908eb6c207e903f106ec41b883f34435a57632963632afc2582bb90908eb83f907ed03f581fcd25069c1fc83f681fac0fe0aed2090d04a0e0308aed2291a0845cf31d2bf2b0258c22e7b1a619c495a91ffe64b1258418457691c9a0000049118d189480d43248c2820845ea4008a1173cc74afcac094a1173d8d30ce24ad48fff3253389020845ea4008e8d03f3d338995c57a6b9169a5a0e11acf07fe0fdf0df86fc3f6a46699c4cae2bd35c8b4d2d0909a6c207e103f620dd8837107e33a334ce265715e9ae45a6968585b0036668cd338995c57a6b9169a5a1a1d61bd4402b0bd85f60fc600d61fb0dd86f60fd8800ca78012fc03587ec3761bac0fd8800ca68017c06d83f61fb0dcc1f8480a427181fb0bcb036c1fb0fd86e60fc84e303f306ec2f3c1a42f217b5c60008a40a4290bd281441788372c3486e4376b86000908222b62600089c090dc41b883f88100228c02a8c690dc86ed70c0012e1000025c2d898002250243725906f20fe204008a100c5514d21f90fc6c8600095090fd20fd39404009e2ace11d53507e20fc6cc6000930883f040fd30080134653c0000a4ca678d501348c8e0011f067191c0023e0983f307ed90c001221307e180fe72808013988dbe4096883f107e36430004b1107e081f870bd29a6883f107e3643000491107e881fa7191c002360c4b7ca04a41fc83f241f800193700252cb7ca0ce883f107e21fa41f99169c0022e0a2b146841b88376c4c001150486fac837907f10200448805d0ab34d107e20fc107e081fa601002688e2b86b02507e20fc107e881fa6010027348cce001110629ae1ac19d907f20fc907e00064b400a845940934a81296dd84594195245c042002920000053150dd8459419d150303f0ec22ae6852a4ac0fd36ec22ae6873a3186aec22c60452c720fc7bd5d08a33e100475eb5148669d30733fde11f404f828a4334e95b99fef08fa025148d730e8611f405282b6ad286bd6a290cd3a60e67fbc23d808d057c145219a74adccff7847b0128a46b9874308f60200004630152f35a123441b883700002458090df5906f20fd212f35a326820fc41f883f040fd300801345902f2621283f107f49c800121c0441fa207e9804009cc622f26233a483f907f20fcb342e0210014381a55148d730e8611c404206fb03f3850c07e76a207ea291b461d0c23780ae010800acb5581fcf890ba0901fa8a46d1874308da0254301ff26246d7c06621c495cd4d426bff2a8b6d883761fc83f00000a0408607ec377915324026e010800aca101fb7010e3767ad45219a74c1ccff7846701906eb03f483f5c0420029a08c0fcc1b958b0e375945c042002860a206ed80fcc52407eb03757cad55b00000a082c41bb0fe41f800005241d4607ec378176beddae0210014e1720dd607e907eb80840051c10c0fcc1bc50f98f8276d7010800a50a41bac0fe41f97008400564607e60dd6ad347c13b5c0420028c2906eb03f483f5c0420028608c0fcc1bccf64ae44e94c3209f3535114af9445b25620dd87f20fca61904f9a9a88a57ca10aa303f61bc0955f6aacc38104f9a9a89ad7ca4b6b808400531720dd607f20fcab30e0413e6a6a26b5f298ae02100149181f98375a7551f04e86d206fb03f2603f0a92b912d920dd607f20fcab30e0413e6a6a26b5f292303f306eb0eaa4ae4ce9b5420dd87f20fc607ec37226fb5b6e41f8183f7da425f04eb6dc837581fc83f0c0fcc1b97497c12db720fd8307ea8a8e92f867756d20dd607f20ff94607e60de0bdaa88b7a906eb03f907e000014a1181f983747cf7bb6e41f9480000a4860fe18b133b13adaa581fc83f25306ebcbdeb360000149720dd607ee41f8c0fcc1b954bc8ec4e86481bec0fc901fb181b99499d896d20dd607ec303f306e5d9499d99dd465440ddb01f9203f581bac7ef5b6881fa9000014475607f0dd91bb13b3906eb03f907e181f98375a56523766746481bec0fc901f8606e496ef5baf6e5b00000a4b906eb03f720fc607e60dca7a9dbc3556c08e9b4837581fc83f181f98374dff7dbaf6e5b6e41f8183f7d8b7f3cd55b023a661c49845cd47fe31a2005827c5cd42be31a2004cc3892b8b9a8ffc634400826a251a661c49845cd47fe319e005827c5cd42be319e004cc3892b8b9a8ffc633c008606a2d341a9940018cd002f51862209680000288800002842000c6580125e30c443303f00000531181f85e3b4aa229d0207e103f081f94618fe232f58cc438930a29a8d7fe4584c3209f45350a57c8b09f019887125745351affc8b08c82a29a8129e45849d78c31f1ca79d05418c32b4a65f978c32b4aa740101f840df607e11da56b4aa503f906eb03f183f6f19a2ab073a23ab03f581f983f0c07f5e943441b883721bb2c837907f1e946841f883f083f040fe402004884bc79eb4d083f107e107e881fa402004b17b4f3d09661d308bbbc18b3002330e95c5dde0c59801645c860c59801d534b69e7a339874c22eef062c4008cc3a571777831620059172183162006cb6e2ebd29d483f907f20fc85b168d3304a485e2126998b8921788cae010800ace9607e25c490bc4a740f92e2485efcb9881f90a296905dd9023a20dc41bb5c600088408428837081fa83af43441f883f36260008f8220fc207f11290a18c508016f1f702acc8d107e20fc6c4c0011d0441fc40fe2252143189f002f38fb8156a4d041faa2c0fc41bd28c0fcc1bad639c7dc0ab7283f00000a48b03f5c0420029220dc000028c2303f306f458e71f702adce820fc581f883725181f98375186516bd2201168aa40fc607e010c328b5e91018c1fbd663a603158144461f8837181fb0dcc42186516b3491028c1f8b03f7c0c74ac62b029220dc607e60de0430ca2d7a5d90a3a0203f5c042002988d80ff5481bac0de0c328a51a880457008400564d481f8c0fc0430ca2946a203183f5c042002922c0fc20dc607e60dccc2186514a3576428e820fd5187e20dc607ec37230ca2ec96a20316cda87e437187f8ddf1918651764b531d38e81207e303f030ca2f7a96a20516c87edb83f21b90bc60fd86f8be3461945ef52d4c7523a103f081f841fc40fde1a085040fd607f20de214607e60dd731a000025e08207eb03f5c10800978320dc000093c08c0fcc1bccd7458d189482750ca10ae021001410400009340928203fd81f88a180fcf51529b00002b3aa87458d189482750ca625c27d4dd17008400564e8b1a312904ea19445137d5013b0a02000526207ed607ebe986c409d1502e31436a922e02100149148c50dbadb620fd87e20dc181fb0ddc435a0c12c2207e47435a0c33a0cb79d3062b0254225481f8c0fc797bd6b60aa0d1e476276035d1e47667602897427627460000491081fac0fdf031d2b62b024a0c837181f983771e403c89600004a5840fd607ef818e95b1581230641b8c0fcc1bd0f201e44e8103f581fc837114607e60de0f146b25186a3c534dd1634625213a864f11867a479ac00004d11b4afd23c09c314461f9776c7c3a2819c1e3ac616c656d61f85a293b9226b1b0f46a5ac7c3a2819c162db6c41fb0fc41bb181fb0dca94d1a96b1f0e8a067068eb186a5383f78a4ee188d318645383f78a4ee189a632aa10a707ef149dc516394dd1634625239d43292258214e0fde293b8e3a0274215b90fde293b8e2d015a0856e43f78a4ee48e6903f181f851c417643ef140ce0b1d6bb0003d840161017607e20bc301f9c0d106ed7300043701dc1485ff40a20bc41b9c1a20fdae300044e04e15b0600086a02437106e20fe008010f60156c3641fb5c60008940800022502d830004330121b88b20de41fc010021e403b1a4a28832c9cd609f1823fa9e4fc121fa41fa51810025c2000048205f80d334d000013c4510658b9ac13e5047f53c9e8220fc103f480400950ca00009782f78c14c04a68e8a20cb2735827c608fea793b0487e481fa51810024c200004b4169e30530333926d5124c8e821390441fa207e90080122134f1831de14ec84f8c10a78c19801043f240fc51065889f2823c29e4dc1d4c536227ca0853c60c4008107e881f8a20cb213e3047853c9a8392d335a47125738c11ff8c1780148538c10a78c178010fd3ca9809d1b130004541107e081f8c57e0a28de51b1300044c1107e881f800009083828a6894907e00060a4009e614d4a6c0000ace828100014c4febe61409d039ebe61419d883f106edb61fc83f181fb0dca45257cc2853a0203f0999d9c12c0fc4399d9c3396645484f8c11f53c8a21948a909f18236a79144656915213e3047d4f2288cac22a427c608fa9e451907f903f93e2412a08ea38f3b004a41aa427c608f53c8260274eacd369de49422e00104404b07c610c215c02d8980023260fc301fc500181b003cb8a34207ed8300040f0121b8c2c837907f0040085500ec34107e081fa204008840f8afcc451a22820fd103f4408011f0400009683988a699443f240fcc835c0020480b8ec4d46c1d15000604400b8ba3b102607e0607e1d1c4a70ce81d1c5894cdd1d2a54aa740000226080a4706b41288820508e0d6827421f9207e302bcd340000234215000600c00b8fe0de04a427c60853c600400b9441966c6c84f8c11fea794900659b1b213e3047d4f22c33affe0de0ce836bb0003c740114bf04912997213e30429e33f401d01393fe0922553b643f46eda3fc7e45e60ff1be2f2b3bff0a403ba119422e00107812c1f1843083500983f0c07f10200467192e68d185241f80019ee0090a286845000110813e9f0a68d7288a00023e0a9f0a69b29e0000511549420fd103f320d700081c0a4cf8a04a54c0000a48a04000531179d4cf8a0ce873948000990a573be2832c16cf5cef8a14e800002689203f334cfaf6865b6106ec20fd87f20fc607ec37298533ebda29d041bb2b107ec3f907e303f61b9492f8a049ad20fdb6cc60fcdbd25f14196907edb6d6307f4de92f8a0ce820dd883f61fc83f181fb0dc93992f8a14e907edb66307f3d293992f8a1ce841bb107ec3f181fb0dc92fb74864d720fdb6c307e581a8420a7e3becd048b907edb66307f481a8420a7e3becd048e8837083f61fc83f0c0fd86ee21b3cda321a20dcc41fb0fe41f8607ec3724c21b3cda7235b083f440fc29ba421e72680c4d6c05d2dd374843ce4d038b618a52dd374843ce4d038e840fda1486e482c837907ef06a080010581107e081fc01002038096e1a820004120441fa207e8020040501b8d000008060291400198a00bce68e5000040101000009b82000cc3004ed040fd9400004d41181f822163230000567441faa43761f894607ec377066bad83fd8a8a4334e95b99fde10e40587e0c0fd86e2912741319180002b3a20fc43761f986e270b74134520cd23892b8c1a8e5ff93a10d23892b8c1a8ffc65c8020494bd241745301f9651818671256e6351fff90cc04206fb03f4c07e0b9e7740207e181f8ce56854101f88fb3b7643f346f8fc8bc60ff1be2fa19a527a4edb107e21bb0fd8607ec37705c1e704e8032a9a0943ae55531d15e99768a46b98e86108c074de684a26a5fa8ba533a6c41f886ec3f0607ec37701e65d6c41f990dd87e0c0fd86e1d3c2513a107e881f9d12834661c495c1cd47fe3274010480f2882434661c495c1cd47fe326c01080f288246b6661c495c1cd47fe326401107e43761fb94607ec377a1f37f11935b330e24ae0e6a3ff192e00ea20fc86ec3f000009d08c0fd86e87cdfc4650305a000c95005e4507cdfc4a683e6f9695ce8000010e1000324401291db5dfc4a50a16800323c012183b6bbf89cdc181f77fac2811d0080fc206fb03f4c07e47cdfdf95268000010c400191200940f9bfbf2a5047400190e0080c1f37f7e5ce8303cdfba65023a907e38340f9869c282634115628607e3363260000a30b2800012181440fcb0228627b1a8f53c85c0800004f85607eb42f09a8c980002842000014210000241022407e58114313d8d47a9e42a07400002742180fd5a5c2027550106ec3f907e303f61b8b4bdd48676720fc183f83ca5eea453b1c40fd3100013c579dc4be19d000025208901f960450c4f6351ea790681600002688603f45e37812d8d883761fc83f6303f61bc45a5e37833ad9883761fc83f65181fb0dde2e94d6d9c83f60c1f9add2b6ce41fb6860fe96e975b041bb0fe41f8c0fd86e02aeb76ce41f8183f9dbc51d04ec8c74ac8ac0930ca263a574560498458114619c495b98d47ffe43c1481bec0fd301f8f2a6b600004885103f2c08a189ec6a3d4f21a095581fccf956e663a5645604b1440fcb0228c33892b9b1a8fffc85827ccc74ae22b0292b03f7c4279dd6d103f62c0fe331f9d6da207ec581fd263f3ba52b106ec3f907e303f61b94ba0c156646b3720fd98c1f9a93cba0c156e4d354000024420603f67272e8308b022a1000052430dbe7272e8308b063a0cce4e7fd061160c5802d18e4e7fd061161474106ec3f181fb0dd9770c156a46b0181f89c8ab86116044d36e41f8307e59a9c8ab861160c5b720fc6307f44d4e455c308b063a103f6b980020480920a20dc207e7068d8300040701107e103f8094850c621802fb86c5f018948ea18f7c046c180020280883f881fc04a4286310401b8d2452215207e303f19aa9288a000004d2065180c4a4750c7b602946031290ea19004057308a8c9800029c2000014e18be031291d431ec80b5cc946031290eea194e1735928c062521dd4329c2d7e0007b202903f000013505607eb6f709bb19300005286962f80c4a4750c7ae02d7325180c4a43ba865285cd64a30189487750ca50b5f8001eb80a40fc00004cc1581fad97c26a9319300005184465800026303194062523a863d501465018948750c86c0aec2bc202748be031291d431e980b5cc946031290eea19421735928c062521dd432842d7e0007a602903f000013e1581fad8baa6a2f80c4a4750c7a202d7325180c4a43ba86531735928c062521dd43298b5f8001e880e8203f000013a10c07ef92d5013a0946031291d431e7808f92eb52198ca031291d431e6809c2b975a914e81194062523a863cb012758af3517c062523a863c9011a00002688603f7fe3781335065180c4a4750c78e0328c062521d4320d02ffc455219dd69418b28c062523a863c5014a3018948750c82c0ae5d29a0000268c65800026c2232c000131063280c4a4750c786028ca031290ea1904815d36bad735928c062523ba864c85cd64a3018948eea1939000081c0800078202735928c062523ba864f856676c7413a0c4ef75a683123dce82582c9e3dce867408ca031291d431f9022ca375a68073c74cee8a5194062523a863ea0471cf1d33ba39d83e231291d431f302241f9203fb6be2812681a27125728291ff8c130063280c4a4750c7c408b65b5f1419681c495ce2a47fe30440184e231291d431ef02534b6be2833b1940c33892b523fe63da0651818671256a47fcc7b408203f6b8c74af5603da04c74ac5603da07607e980fc1a2ce449aa9289460619c495a91ff31eb034b28c062523a863d60528c062521d432020bdb268b39328c98000292000014c5f194cc74afa2b0292232818671256a47fcc7a40c64c00014618ca031291d431e903194062521d4321c2598b268b3953a08ca0619c495a91ff31e7020b0b64d1672a528c0c33892b523fe63ca040000298ca3018948ea18f2819c22e0010617396c9a2ce5ce8251818671256a47fcc78c0ca3018948ea18f1811ae09a2ce54a32818671256a47fcc7840c65018948ea18f0811e2b8268b3973b09c4c33892b523fe63fc183e231291d431fe082407e480fdb36be59ca9465030ce24ad48ff98fd063280c4a4750c7e822bc59b5f2ce5ceb1ed18948ea18fb0420fe207e98941a19068c4a4750c7c825cb2c5a1a1aec000f7045ab2c5a3418f68c4a4750c7a82d7e0007a83103fa5581fad86658849a0c7b462523a863cc16bf0003cc1d4901f800009b08603f72866588cb4c83462523a863c4139650ccb129c6641a619c495a91ff31fc2903f181f89650c1aac4e74619068c4a4750c7d09ca1a1df12960d760007b09253d2877c4a7430c35b5e2326830670d6d7894b4c3386b6bc4e76db643fc7e437217e37c5e8238604b5a63a31d1a0ac3f10bc607ec372b7baf40d000079602c3f10bd45239ace860f2c04607ec3764ebed6641a43721ba8a47358743089c0c8372179c2882f106e5d275f6b521a43f21fb8b20fd45245ac3a1844a0486e20dc41fc408011281567e7a9aba58111a43f21f800012505207ea2922d61d0c223024375148e6b07430928320de41fc408011181c33f3d4d5d2c189a28a473583a1848c1151280032c805c59a13521045148e6b01d0c298a8a4735807430ad0a8a473580e861497358860cae0159f79c204e800004b845148e6b01d0c2889cd621832a804ab3bd884a1b3bd88ce8150cfb251291080000052453de7d9299d0073552a532d92100024890fd20fd2291cd60e861247674366a8b0cec083f040fc960cdaea8b14e883f107ea2922d61d0c23c24374837907f1020047870b4268d021f8e6b10c191402e72e1024d0db5000321804a457672e10a5b000005116800320804ae2bb397087380fb72f4e5dc302831d0207ed8303f02bb3977b1396083f040fc3e34bd39775d1018e883f107f22c40fc41b840fceb50d0000045c139ac43063700b5396bd1a252240008a8220fc207f11290a18c6a017da792b126800004f17c0c0004f1224000898220fe207f11290a18c6601b4f25625a0000444139ac43063100a3d4f2566760acf529a556a74041fc40fd5d2f92b326b66a00004584e6b10c18ac029d2f92b32d00000a220407e0c07e493a5f256a73087e43731baa4eaee083494cc74d860e3a5a6955a96665148e6b3a183e85207e303f099d2d34aadce8107eafebd0d6c0001e420c07e613eac48d365148e6b3a183f1481f8c0fc3f09f5664d005b5d37e13eadcb14734cc3d3ed738b0e3ac3f10bc607ef035a82886e307e5983400010cc044376c1460fe61a43f21f90dde14206e42f1c14417883738d107e000022b80a97c5181f8cdd40000027a0800306805c308aa2234000013b0400182c0217e137321f8207e21b841b883f41dea8582743083f000303804198e6b6d8e664c7376940c500060300b82729a000026c235000009882000c020110c9da8446000159d21fc40fc43700001321106e20fce72862709d887e907e0cabd64e33ad90fd103f10dc20dc41fa0df239c25b643f440fc4370837107ea37c8e709d041fa101f841bc83743e4ed341c83f0003350119be4e12c8ae6f938ce9290fd840fe420004b8486e106e20fe4020048e06132a9a0000278c22c00027890fde40fe420004a8486e906f20fe4020048a061532eb4255425132de4a94ce90fde40fe420004b14837907e9bd974d6d887e481f872de2512db3107e106e20dc207e11e396b031abb9d6c00011581907ee5181f88e51ad800002542000c8405c05d43824d6da8000049840018f8089c5d43865b6d9b201002442672ce2ea1c534960002230339600022302081fa0a2ea1c33a6d8c6ad3630638a5b6196b69b1831c73ad827429448d6d8175e74294c9adb079af3a14aa5b61eb7472e6bce852b9db096a86b9c6c51408e800008982040fc607e21b5e8d041fb28203f106e103f06862b126951308001321107e103f9894850c60e030969a18acca9308980005244c20004f1107e103f9894850c60a034969a18acce83881fa1b69a18ad4b6db3328a4db4d0c56e74d820dc41ba3633e4d7526b6c040fc207e3eea6c67c9aee5b6c040fc207e52ea6c67c9aee7404374a1a1ca4147bad1ad883f106e00004a84206e42fd44178837148e74126b041fb081fcc400093090dd8837107e4abd239d0cb241fbc81fcc400091090ddc837907f49a04009cded7a473a29d6020fc207ee1523b15664d6c041fc40fdaa691d8ab52cd9212a61d8ab53a040fc101fb907e8e547048d6cc41f8207e2748e5470c9ad9883f440fcdd748e54714b6183f307ed152d7895bcbb9d10dd36941a21f874da50d031441b8c0fc43dad1a0650000242080032c1712c35a0935883f10fc86eaa40dc85e0000264220bc41b8d2c410cc59a6497058b10fda40fe8080014921b8837107f4008013c5584d2c410cc59a6497068e8c880fdc83f3a58821882b34c92e0d16db3107e081f8974d2c410c4159a6497078e820fda203f106e20bc417840fd2c208732e69fa42244d6c041f8837106e103f6cda5882198b34fa440b16c1883f106e20dc207ee9b4b104331669f488163ac87e43769037217840fc417883701043997349434dc911ad90fda40fd90dc20dc41f9208410cc59a543970589ad90fd9203f64374837907ee381082198b34a872e0d16341470210433166950e5c1e347021043d2acd2a1cb8021d217909c84e20bc41bbc01a437b07e6900a303f306e5b80690fc86e42f2178837107f9e02ab603441fef02c83700034ca004301f8e06bd0003f680487e437b07e000698c0091028c0fcc1ba5f283441f840fc87e437ac1485e42f906f20fc00076480289efb43441bb60900048417a001a5f00243711485f60dda14607e60dd85e50cef8246883f7c94003f380487f20ddb2480025c360fe48006974008c0fcc1b961b8677c326883f7c94003f280487f20ddb24800254360fe4800696c00ce4500101201181f98378d5b8677c5283573a4ba50015460d5d272e9400551106ed8048002a8e90dd5217d837181fb0bc65d5b8677c7366f310e99514d7784884b4798874ca6a6bbc244360fc56bcc43a570535de1221d81f8b0798874adaa6bbc244200008c20360fc4aab61141f8023391400401805aa8207e00010060102aad8474cb008c81fc10003ee8050aab612f732c063901fbd0003ed8059556c238312c063a20fded5000fb20121f90dec1f80007d900ada50010f404607e60ddc33df78c8d1ca5b4a0021d80840fc00021d808c0fc470cf7de526809880009d093a71c33df79ca6200026c3ae12630473cf008fac87e43f10de41f9abd040c4608e79e031de90fc87e21ba40fc55040c7e308e79e051ccb07eb07f60dc8644b9ebeb970c76107e20fc20dc207e3a840c4a906dcb863a06407e62d2b572ea4d33107fac10003e3804307e7738b4ad5cbb96720fe125b54a00288ec9aa001f1402183fa538e2a43572e08c1f90fe41bd83f9354003e1804607e60dd8e38a5885cb823b221d2b8287783e080441bd83f21b90bec1bb0bc1c50873572e08a40fca482a10c211809a9c50873572e18e850a000023d0360fce354b22891000121816ecd000009b0800009b826c090004d849100012081dec54d417444800154755481fbd0003db80400009783aac0fdad2fb36660b6080fde8001ed40200004b410603f72d63c09d8203f7a0007b3008180fdca5978267c20c80fde8001ec402a5747413a091000127075314d19a40fcd5607ed69e99ad00000a22040fc0002078087e74c04e643f060fde1f9d77619d01901f94fa9d04b31480001391d7e7d4e86740910001261d4453400b94d135ba7a51013b009000565a080fc000049153b27a2067083f0307ee53b27c6b453a6c120009082114207e19ca34d2c08f5348612e1148f5108612e10407e44aa9c1268a92948f5108612a121f80003ca80400009508c1fb85a4aa9c32d809000525a5811ea690c24c2e6c606c0014900000a6220fd04000f26016c12000930983f2286d2554e29d1a5811ea690c2442c41fa08001e4402d824001221183f72b494434e29621f80003c7804307e27b494434e39d1990fc0001e3402183f174fa3340970459883f410003c5804307e42ba7d19a04b863a0207e0001e240200bf3412ea46998203f18c17e6825dc9a60399c304f9a12e08b30519c304f9a12e08ed8a107e106e20dc207e6cc3400011904d848002320883f0837106f103f45a28d66cb1800045c1107e20fc08b2c8569a6b38cb00004c86500008a82103f081f88cb00004f862f4c36812d660000278c60001130441f883f000002742d3d30da0ced9e83f4f18b0da14e7103f66b03f29ce9ab0da14eb3907f20de41b9203f6843a409359a40fd207e0dd4c21d20cb37103f881f851e9843a419d33307e60dcc1b8603fd0aab812698c207e103f0dd4c2aae0cb33081f840fc51a98555c19d30303f181f81a286820fc20de207e63469a34440fde8001f18091ea10c1c8200bd000dd9005b581fb5e669a049a63907e20fc41f8307f25ccd341966c207e103f0e74d6669a0ce840fe41fc83778521790be41bc83f0001c7600b3fe741a291ea4860f6c045310e95b54bbc1ed80800041a06c1bd83740da7f9321ad14298874ae2a5de0f6406c1fd83f2922a4860f6405b9b06d3fca91a000025609af31d2b2ab025608a621d2b8a97783d701b07f60fca48a92183d701d7b60da7f9726960fc41baa43769d2b560372c01217d83725181fb0bc0cf6c2d1fc811583f106ef40037240121bb5e63a561558149217d837181fb0bc4467b6168fe418e8081fc83f79d2b1580f4405206e580fd606ec67b6128e7f20c5f45000f3c04b07e20dc86e217d837181fb0bc0433db09473f90a3a093cc74acaac09082ac8800090824b391dedde04bb94de63a5655604b8653c0000a4cc8000970ca7800014c654e19edbc04b823a020cd0b6f012e08a53c0000a4b21c3342dbc04b863a36103f2ab03f781af7dbc04b822da40fcd798e9585560525607ed5d1af7dbc04b863a1101f81af7d843425c316903f1607ee3d1af7d843425c51d0298874ae2a5de0fe81b07e5245490c1fd03896ef323234005d292dde64a4d041b886ed3a56ac06d780242fb06fa8c0fd85e259496ef3272b07e20dc437d217d837181fb0bc3ca293b78c808d0e958ac07d408107e21f90dec1f98370f28a4ef2572063a19840fcb03f2828a4ede025c114e04293b780970474081f841b8837081f88f069103f0837106f103f31a286840fc41fd2883769d2b560368401217d837514607ec2f07c69a34207e20fde8006cf80220ddaf31d2b2ab024c242fb06e303f61784df340936474ac5603ce04240fca621d2b6a97783ce055581fbc4e9be6832f9a80079408881f948f524307940ca6d798e95e5560525607ed36ce9be6853af9a80078c08881f948f5243078c0ac0fca674df95394a474ac5603c2043203f18ce9bf2a739d081f883f106e217d837181fb0bc3f5c2091af928007e820203f79d2b1580fd06206ed80fd606e577eb84326879d2b1580fb04903f298874adaa5de0fb05607e517aefd708a5e74ac5603e41240fca621d2b6a97783e412c0fe82f5dfae114e8481fa95607ef1fd45c48d0881f9af31d2b2ab024c2b03f697dfd45cc9a150203f000012210c07e277dfd45d4a1130000a49203f35e63a5655604b10c07e219df7f51773ac120fc707f0b3bffaa33ef2c241f8707f0d679fcf6b1ca8ff092d010e8881f9607e54f71fd3505bf0ae488d06407e0cc771fa540ef8470689a0480fc0c07e2c663b8fd2a077c2383c5a37258cc771fa540ef84700439607f6455198ee3f4a81df480087487e437b07e0006bb802303f306f303441fa40fc86fc8290bc85f20de41f8000eba019834360a00010dc06c1fd837b06ef0d0583fb07eb0adf8d0e2960fec1f8000124817cd0a9290fc43721bc83f195e9e45525d014000a6220fc20dc41b840fc74050002842f63fe4dd0d90fc43721ba40fcd5358d35b107e106e20de207e3a0280014455fac6813a8620fc20dc41b840fc3ea7516b46a107e106e20dc207e3d9d9eb5445a60fcc1b98370c07e91f67a13b3040fc607e303f08e71104e86107e20dc41bc40fd6b1ef425b040fc207e1be3ac7bd19d6d887ec86e437907e12c1ab14d6d841fb106e20dc207e3a05000278bac7566b7ac43f643721ba40fc00001344e91d5813b6da41fc83f616d239d3419d6d841fb106e20dc207e3aed7ad34a860fcc1b98370c07ecb5af425b60000149083f620dc41bc40fc9096b5e8ceb6d8103f081f85a59d3de8cb6d8103f081f9a94b3a7bd19d070a103f181f8c0fc1d14682922a810c24502480ff607fb03fcbbee8126ec0fc41bea437a5217b8a303f6178f22a4f996848abd08615219be988000a90ec0fc41be90dda8006a080242fb06e303f306ec2f047c9b07e43f906f408000a4ac0fc303f306efc8a64a09d041f90fc41bd83f181f983765d85a94ca48a9c086159dd81f883721bb5000d3b00485f60dc607e60dd85eb10ae3e0466859122a561844206659122a561844204207e907f1037596448a95861108192001a7200a603f76c3db88253a1c83f21f886f20fc5606695b5840fc41f841b840fc7405000292e6f9a2b09d0c207e20fc20dc207e39f623584b4d80fcc1f98370c07e63ec46b19c103f0fe36c7bc89c1811d0a92883f060fdc9095f5497405000292000014c441f8307f4484afba1883f060fd52dc5c4b0c41f841bc40fc48691e04e8d90fc43730ff1bb2c5467d65b10fc63f6684b1519f69d66480ff607fb03fa9ca346c20fc183f3b5d5270934cc195f5d5271966c2d6faea9394e883710df607e42f0c0fd85e58943441bf290df607e42f181f98376179141ad88c8d107e43f906f220002542b03f0607e60de3475c506b62726ea20fc87f20de440004985607e0c0fcc1bda8f7285622011511107e43f906e581fe8c0fcc1bbe1551ee50ac4406349081fa41fc40dd606f0aa8f72b444023a0081f829e7b942b11018b3483f060fcd1653cf7285622051d107e43f906e581f8607e60ddf05077cf1291a0103f17b94374d10089a2a20fc87e20dc303f306e577b94374d1018a0fc000029243f906e581f8607e60dd64b39b118d35f20e3a6483f060fdd2ca0b6231a6be41c59a41f8307f44b282d88c69af9071d083f0837106e103f3e60d641420fc20dc41bc40fd30d081f883f185106ed40037c80485f60dea14607e60dd85eb1a103f107e22883791485f60dc607ec2f314534d4080fde46aa43073a02ca180fc9f8a6b600008a2020000144641fb460fe6717c5013b881fc8372c0fe48006f1008c0fcc1b95e2fce7433a6e207f20dcb03f92001bbc02303f306e58faeb412dc40fe41bcc40004f1581f8607e60ddf7b7d75a19d37103f906e581fc9000dd601181f98372b7dd27096e207f20de62000272b03f0c0fcc1bbef6fb605394eb620fe41bac0fc607e60dd63c2d34dc40fe41bc88000970ac0fc303f306e597c6841280fda180fcd77c68433b881fc8372c0fc181f9837a2be37338ceb7103f906f220002442b03f92001b7c02303f306e5864ada69b720fc183f69d592b096807f564ac674da74c8aac094c40fca621d329aaef070202b03f2b7f51d12b29d081f883f106eca42fb06e303f6179ca51a0101fbc8d54860ee810603f36f2b4d361992deda504b7103f906fab03f0c0fcc1bbe637b69433b881fc837581f8c0fcc1bcc671db4a29d01cab68d3620fe41bac0fc303f306e2ee6b0934dc83f0307eef75dcd632db907e060fe8f75dcd633ad80002230362c83f0c1f955751a000012904080fcca180fcc6a85c49a150000099087e3542e65b00004741000024a0c83f0000052460fc2afc6a85d4e800e7e33c28ba957bf19e145dceb6483f0c1f918a1e5cc9adb6a841f883f612c54718a4e32db70898000524103f081fb21130000a63073c718a4e53ad920fe41bc8372407e51c71c29ca5b6c903f481f8329e38e38539ceb66cc1f9837306e180fd471ea7a7296cd8103f081f8653c71ea7a739d03f545c48d36907e183f0ffd5173269b03bdcffd51752db03b773ff545dce86303f181f8de50d3720fc41f883f0c1fb57bda340407ef23552183b16d8603f5ad77824d66d840fc207e069fd6bbc32c06c8eb7f5aef14e883f106e20bc417840ff1e59a1203441f8837106e103f379e59a1206f60a20fc41b8837881f9c5fcf2cd2906c080021c80c1f40010e40441f8837b07e00069300920a303f306ea2fe79669486b63100049e04785481f800022380cc0fe607e1b8bf9e59a7235b14400131810616c1fd837b06e75b8bf3d6d01136c1fb6244001421081f883f106e4a20bec1b98b303f6178b55b8bf3d6d031583fd6c444001544207e20fc41baa20bec1bcc0fcc1bb0bc7ed56e2fcf5b4146863a642ac08fc0ccc74c855811f8192001a2403131d32156047e06063a6455810bc060f31d32aac085e02080fcc74c815811f81598e990ab023f02980fc0ed0b525eb6818dd1a45001495cda8a0027609b107e20dec1fb5000d0e01000024503303f306e7ed56e2e457ada0e3b60fd5d4207e20fc41b882fb06f303f306ec2f2d56e2f417ada0a2dc40fe41bd08000288ac0fe880068300ca98000149981f98379f8ed44ac66863a642ac08dc0ccc74c855811b8192001a0403131d32156046e05b0407eb334e99455812f05301f80eaf6ac65ab9c514004cc137103f906f60fe28006fe02d8c40012d06607e60de5aceeac659b720fd748a28009882183f36ced6775653aa9b00008420220fc4a00004a41183f89b650b896c488002926e2400107c0641f9b122000a62d8c4001270460fdb2bb650b99d36907e060fdb05b650b996d841f80000292000048c1368b6ca1753a36907e6c620009082307ed76a6225ccb6d907e6c620009708c1fbced4c44ba9cd843f18fdda66a210899e8474103f107e20dec1f882fb06e981fb0bc8b3169a54207e20fc41bd83f105f303f306ec2f33966212850a0020780c1f4a80081e03103f906f420000a4ac0fc981f98379fa672cc4675b7103f48372c0fdcc0fcc1bc74ece2c465b36192fb3b38b129d040fc41f88375b450011904417d83765306ec2f49ca3612280080e0307caa0020380c40fe41bac1fc9000d8406607e60dcbce93b4d848a0020280c1f2a80080a03103f906eb07f240035f019c850011506607e60ddf5749c25a103f107e20dc417d837981fb0bc65d5d2719dd83fb07e583fb07e52eb2eef54f3a2c1f99f5f469b8900043a0520fc307e68f87971269b890004360520fda8c1fcc5f0f2e65b0d1a4b8be1e5d4ec1cb58af879773a6c18d3a8f2ea5b0583fb07e8c771a754e53b031d2b2ac08440c1e63a57558108810407e00069602980fc7950d114207e20fc41bb4e95ab01a480882fb06fe2cc0fd85e098ce448d8a001a380840fc41f88376c4c74ae2ac0970882fb06f303f61786498ce4c9aa9103f906f23a56ac068a0360fe500004a86607e60ddb676498ce54a92440fe41bce263a5715604986c1fcd000d0c06607e60de3b79c1013a440fd5906f60fe500004886607e60dea338202529b6263a57c5581492207f20de7131d2b8ab0258d83f981f9837b2a33820674440fe41bd83f981f9837a8b658206560fec1fb160fd4e8b65ae14f3a103f107e20dc20bec1bcc0fd85e0f8a34881fc837583f92001b703303f306f1a94f9a6ea440fe41bac1fc9000da81981f9837bacaf812a224203fd881bec0fd606f25d657c19dd83fb07e2c1f9155656118320474c907e0c1fbe4a7caf832d920fc183fa494f95f067405751a4a06cdeafa6800009e21b131d2b455813c499de1712d898e95a2ac09a2d80004185207ed581fc44b9de1733b7103f1607ef72e6f879753a36d207e581f941b785c49a36c101f98603f0d9b785ccb60395b36f0ba9d6b07f60dec1bcafe741a6c103f081f83c3e6bb9321a6cb07f60fcce89e3e6bb97234b07e103f106e20fc417d837a5981fb0bc868bcf35cc811359103f4837d5607ee607e60de3311a2f3cd7320c5e9103f483700000a22b03f7303f306f3d4468bcf35cc851dadaf895400526c1f840fc41b883f105f60de607e60dd85eb24a711a2f3ccf0f9123add83f081f883f105f60de607e60dd85e4788d179e6b990a2d8906eb03f7303f306ee11e2345e79ae6438e9b636ae345e79ae0570c4d66cdb6e1070d179e6b815c516cc20fec1fe8c0fcc1b91c70d179e6b815c71d8103f906e180fc1c70c9529a8e42aa7f044701c3a42fb06e303f6179c03485f60dcc1bb0bce03486e437106e20dc41f9102a9e0690fc87e20fc20fc1ec1a583fb07e482ec0fc8914342290dc86f20dc000111c0641bc83f0000f160142451a9200012e1107e20fc207e081f83f0449a6c90000950887e43f481f9207e2a97822409490000930883f107f103f440fc83e72d8000a4b3f7822419d490000910883f107f103f440fcd782bd90cb643f3707e8dcc1f90bf6c1fb0df17b925bc15ed9ef3b081f9b03fd106f703f105f60df85e853c11e7963a11d90fcdc1fa37307e42fb07ec37c5e853c11e39cb1d18e841f90fc86f60fe45181f983772c6841f90fd9486f60fc00009382303f306ea68a6b621f90fd207e481f8ab4734d6c20fc41fc40fd103f1f018000a4ba633404eb6107e20fe207f103f38f332096cc0dd5c79990ce9b907e060fddbdd169a0081fea2dec8825b10fc87e903f240fcd45dbd910cec20fc41fc40fe207e45db9874453a083f21f90ddae31d2b1ab0248d83f181f983716f65dc99621f886e187f8ddf1d6865d736e8475103f481ff2840dcb01fac0dd2928d621fa40fd207e481f9ab4652d35841fc40fe207e881f8f8180009a2e78ca425b37103f4a33e0000a7a02b03f749e78ca4675841fc40fe207f103f3cd7d2126b1103f4a337c3e00029c80ec0fdd29cd7d232d981b52389dbcf3f2063a107e43f21bd83f181f983744b7bce7b27234dc83f060fdb43d4eee39f9031340207fa8583d4eee39f90516c40fd207e10372c07e00001445606e16b07a9ddc73f20e3080fca48a8810c29296b07a70eee39f9091d36907e0c1fb583d4eee39ffc8716d887e903f481f9207e6a2960f53bb8e7e41c76c20fe207f103f881f914b07a9dbc739f9091d107e20fe207e881fa61ad883f106eb03f385181f983772c6b620fe45106eb03f000024502303f306eb3414a628e22a536000056740407faa40dcb01f800005041581b82bc4dd6c41f841baab03f0c0fcc1bcc2b392027620fc20dcb03f183708ab39206653600005675b107e000027c220dd607e303f306e158c3413b743f6437187f8dd7558410f3da740101fa40dcb01fac0dc2f416a536000056740407e481ba603f10de0209c881f8581fc2c30fe68114e8c41f800009a220ddae31d2b1ab02420ac0fc607e60de03bbceb620fc00004e441bb5c63a5635604b85607e303f306f41dde775b720fc0c1fbad129a06a14a8b5b7b20fc0c1fc2e91104edb30365d7e910ce9b107e20ddae31d2b1ab0248ac0fc607e60dc522ee44b6907e060fdf1da45dc99d0101fa8a90376c07eb0374a4a35b440fd4ab03f7552535b6a480fc000026c2180fed1296a88b620fc00009708837d581f8c0fcc1b954b68b6859a73b107e20dd607e303f306e4a68b9132da023a0101f9206e580fcb03735822da1669cb440fd8b03f86bac12dd50b6818e9b107e106eb03f0c0fcc1bad0a5c2166949a009452e10b34e5080fdb03f699455840b48210a3ad883f106eb03f181f98375b966848d6dc83f060fdb07d5b966949adb661bad63eadcb34e5b6661cb1cb1ea2e5b4047441b8837081b840fda9281a20fc41f840fc207e4aa4a0d107e20fe207f103f55250d2c1fd83fd81f95251a6c41f8837b07e22cc0fcc1bb92929a6c41f928837b07e000027c3303f306ea394b5b06aeca38a42640ff44b8aa5233b3107e0000149106ed718e9586ac0990d83f981f98378097154bf953adb720fc0c1fbb3e4f484a40ff462f93d233b107e20ddae31d2b0d58139b07f303f306ed388e2fe4ce9b0407f4a90372c07eb03759a1c40fdaac0fddb88af4901f800002888603fcc789bb6103f2837381fd0bce0df85e7783987ace80203fe8a20d09483f0c51441a33a6c87e437e1f90bec1fb0df17c267ba6b6dd0fc437187f8ddbe1133d25b6d990fc31fba2f844cf59

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := (blockOffsets >>> (18*i)) % 0x40000
  let next := (blockOffsets >>> (18*(i+1))) % 0x40000
  ((blockSizes >>> (163*i)) % 0x80000000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x8000400000000100010000410040008008061410888000000000000000000001000800004200041040b0a0844400000000000000000000080020004010003002058504222

private def baseStarts : ℕ := 0x26d3498cb64f208dc5e2108803d9d8e169b1d78b051a5d268b431fcf677389a8ca622c1388c46208f87636180ac4e230f0541600

private def baseChanges : ℕ := 0xa998989480b8805a4cbcaaa9848051aaa99885848045a998958435855a4c35bb989284614535bc9383727162612ba98372716662612b8372716662616045302ba99e868372716662612bb898968683727162613c2bbba79883716761605a504a453c1e95837467615a504c4a45351ea394837467615a504a351e9687746766615a504a45351e978774676661605a504a45351e98837767615a504a453c351e9081702bb5a796817058562b968170562ba895817058352baa98806faa85806fb5a998856f56b6a998826f5856a998826f35986f35bc83745a59544a45302ba19787745a544a45302b87745a544a45302ba394836f2b836f4c6f4c3caa928474549e928e847454968674544c8674544c938677468e8677463c92878475676459553da6978775676459554c3da39787756764595554463d

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (9*i)) % 0x200
  let past := (baseStarts >>> (9*(i+1))) % 0x200
  let center := (baseCenters >>> (189*(i/16))) % 0x200000000000000000000000000000000000000000000000
  Nat.xor center (explicitChanges (past-first) (baseChanges >>> (8*first)))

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
  subsetRowFields 21 (base (i/32)) (restoreWord (finiteRowWord block (i%16)))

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

private def blockSizes : ℕ := 0x5e4d516969768aa8a79ca0bfb784e20510d25ba28feaf8b209026a28b5d08a795e1d4be6b3f9a1087940297248a7fa4982cc90000f5a7727b75659c6893f7c97cba6a867383f9ad028c39235c2ea85b618cbe3d1d5b8a19301e98b1e742259abd339e98d207528d74bf93ba191c8c6a2a53a74bb2a59cb1652d17282900009e7cd887f26b46bf93999880737591748581bc754613a0166dd5692130ae54aa1508c93192cf7423dadd38f03ab84e2a23b9f0d4a79499d8b8723b28544cd744665f4d9a4a26f07993b59c6d0aaa3934916e281b8ad6ab9d42aa96729ce68343ddcd27c4626562ca452c52cb790000c6a384938d7a99a1b99da2848d84996c8000077817799c9705d798a876673745d6c7883ea8d2ea8672bddc7e32a36626f389c10c9890000aba6b5778cbc6df98fbdbdcac7c796ac8000084908f87a5a9394d713b7e6b5f84365c85294962ab5920522775239630a050a0544a198826978c9451e94c4c30155328434a0dac7b90000c8a0ee736d6f946e717ac4b0aa71747480000707695687685b5acda7fbf8fb67c8388800007db8778d60deb5bab89f9291b196d2908241bcc08f1ea3d86b44392094641e2b602a797732e289b38259789a4da419ebb37a79489f93d921007c262c4d8c380a6638a72eb0176bb94a9dd669a78b1e529255a15ae783fa5d36a593d1cca6cd3929242d859a1e2e8758a011a78939155730b593095abb3c2e1a4d45b2d908b190000acfca8bd86ff92a2d2a8adb4cbae967d8512cd62df59ae5047a359f9065a3c2b9333794f265265735a2dd13645b159cc63b1fd726490000827080ab718f7f8f7187b673ce7a5fcd8411a9809b57214bacb5324526917fa55553a970b151f32351f968ea4e93548bb63a819a6f96c1e9a70968b74ec73472a95e905b2451ea79000075949c8a84818d988954d1ebd7845c938000094a4f2a3a6a0989f7b9c8531a085839284c9ccb49c662f0e8ac51274c883583299d08900007ba794a7cf9ab4abb5986a75aab2b0c080000c064746284d6adb77e84837b77956d808

private def blockOffsets : ℕ := 0x32cb38f8ac2e75ee42e47b67a9ae12544a290393e869a7849df23565103c8374bfccdeab4ea8c71c236541a038c7135ef82cf9d57e0a1274ba6232ad050277a3363b189b4b0844f8222868e8d05ef6263f0e7704b3811620000

private def blockData : ℕ := 0x1a87c84e42f21b911e2e18006a1fa3cde5f278f8600371b911f1bf11f88e5801b8fd13b11d87f8df17e2743e00d623c4c02b0fc87f611f88e5806988e447623b5000d88801e239a701aa23a2f44e89c85e43721f911e4c055ae069b80ae11f17e270000f9100713f0bf86fc470ca506e2f45e308ec3f44eac0a3047307ec37617a8fcad0dc5e8bef05308ec3f44e304761bb0bcef3e5048d21790bca11d17dc2d0be86f43fa239bb79f2864d484000956028200040bc010c56a001b05002b2bb79f28a507ec8884002b3c3fa1f800005041d18238db2bb79f28e7486eae3746ed588f4a3047307ec3773da1744261bb1ba372ac4765307ec3771ed0ba2330df1ba373588e3047307ec3770558ba233a437571ba374647429861580ae2c470c11cc1fb0ddcf6bf2e88cc3763746e8c8e8530c2b0154588e307ec37726d7e5d12986f8dd1b8c470c11cc1fb0dd8157f9744a60ddc37a1bac2386047b06e5bb52e88ce90dd5c6e8dd96420004990162388a3047307ec3764686e0000149c6e8dc000028432100024b80b224200149623800005384608e60fd86f48f486f8dd1bea623d28c11cc1fb0de2a8a83700000a30f0de86fb611ec1b8cbaa6c3fc7e8fc0308ec3f8c16042613a20fdc3fa1f960fd278a86ec8884002b38dd1bc8400091a03ac4700000a2260fd86ef2679b06e000014970de86f611ec1b8920cb013a20dd9121000a30f0de86fab2d847581fd8377822a0ff787f43f501000288a54180024380ac11ec1fb22fc13607fe0ff41f836047d81fc02e81013a103f783fd07e6c0fd8d826a08e7847d08e2c2392091b6826ce90dd5c6e8dc6239847307ec3742609a87f8fd1f80c23b0fe5c9120809d21be3746e311c3047307ec37a4af481287f8fd1f828ec3f5ccc4dc20f64e88ec8400095c08042b5000d6880154e05a6aa43721b92886f4a20dc41f8847915cc3fe4e08cbe0312d23141949c6f8dc0000298b9f098c4b4ce5065258ddf01896918a0ca383c37e1ff11df01896918a0ca30d1c7fc9c119d21b90dc21b92c837907ea2b063fe4e094b1be3731bbe0312d231419430786fc3fe23be0312d2314194c5cd2863fe4e09ce841b8837086eac837907f211d87652a704a5c37e1b98ddc1bb83f708ef80c4b48c506525a91d94a9c139d571be37256377c0625a462832943c37e1ff11ce61ff7f38252a4e37c6e000014c5d384000a4b1bbe0312d231419461e1bf0ff88ea307696ee37c6e6377c0625a462832842e0ddc1f9851ca412837106e041bc837907eb28a3948675c37e1b98ddc1bb83f708e5852d20970ff87e387fe0ffc23838ae14b48675437a1b9437d06fa11c8bacb5d34200056441b8837d0837081b840fd215c641303f081f841fc40fc3841156433a43721b9208e43725106e20fc42388b05525358df1b8e08f8ddf018969314193e1e1bf0ff88ef80c4b498a0c9e2f69652d43721be8902390dc00004d1906f20fe423800009d0ace58a4260fc41f8107e103f08238379e54aa46771be371c11f1bbe0312d262832643c37e1ff11cfafd4b4dc7f8fc63fe1ff11c5c1a7f484a0dc41be910238837906f20fd2b34fe919e1ff0fc70ffc1ff84729a74bfd233a20dc41b910238837081b840fe2f52d3686f437286fa0df42396cbe90941f883f020fc207e10470e1d6cbc19ca7485e8be86e8bec5a17d0de87f44738a05a3441fb87f43f1143047107b0a0464d107ee1fd0fc000027c2b0474741ec28129511e88fa8dd546f43f46f437a1fd11e4f220024a0eab5cdd07b0a04e7423e84746fa8dd41fa372837507ea11e4f22002460aab34561d8281011847108e43721b883f21b841b883f108f202002420be448000acbe26e86638502023a11f423ed0de86fa0fe86fa0df41fc9e44004b8526e8522250202304708238837d21bc83f21ba41bc83f908ed34561488940818f11fc23e37c6f8ff1b9c1bb83fc8ee63c6c6401794303523a20ddc37a1bac23d837107b3b38252690dd8dd1b988ec3737c1ecece09ca74399cdc3060567486f8dd1b8c470c23983f61bc4a6f8763a7040461be3746e311c1823983f61bb1524fc3b1d382063ae1f883f1143047174281091ae1f883f000012e15823a32e85023268847108e43721b883f21baa20dc41f88472582e2cba14094b88fc47c6f8df87f8ddf01896918a0ca63c37e1ff11df01896918a0ca4bda9c597428139de23f11f1be37e1fe377c0625a46283288f0df87fc473d7167b8450272c7ec7fc47c7fc3fe238b95a2cec1140808e884708238837106e20fc41b840dc207e211de2cac8fca18e98a88fa11e86ea1bd0fe86fa0df41fd11cd28b2b23f2863aa3ae1b88376837b06e5d3b38232358dc86ea1b983f61bab6e9d06504e4d21f883f21b90dc87e4375441b883f108e4b06c5b74fca09cb1ff0ff1be37c7f8ddf01896918a0ca63c37e1ff11df01896918a0ca4bdce8b7d3e50404771ff0ff1be37c7f8ddf01896918a0ca23c37e1ff11cf68b7b05f282022c8fc47c7ec7f91f1ff0ff88e2e928b7b05f282063a20fc207e20dc41b883f106e1037081fac5b591f9410114238411c41f841f8847107e103f0823872745b591f941031dc6e8dc623a2f308e60fd86e65d6a1a437284745e90b42fa1bd0fe88e6f5af4690df1ba37188e30a611cc1fb0dd1bf4ac49a20800100a01295a800696c00a52dfa566519a80002b220ff787f43f00000a30800009f82304719e96fd2b53d48200056487ec7e8ff5a8c23b0fd713d2d97895b9a883770de86fb611c3023d837118696d7102c08c1ff0fe87e2c1fc18696d77322c18d2728bdbd500140cc00641fb83f507ee9ca347b7ba002819800973945edea800a0660021811d607ee727fb5c40b023b19d0000528441bd2f0de86f611ec1b8d2dfef6b52e1fe3f7c89000159c7fa3823e37e1bf0ff88eaad1ba5bfded6e7c1ff0ff87e1c08f8dce0ddc1fb847d4da5bc9474b023e0ff87ef9120002b3c3fd1e047e1bf837f07ef696e269d2c08e83fa1fed0fc2811d1b941ba83f508eb696f3769d2c18c0fc41f883f1204721ba41bc83f908e7beaf79bb4e96147487f8fd1f8d4611d87f1f4b64eaf6b7287fb8fd1f800000a22308ec3f79862955070404623e4748e0a3925248c52aa025344dc69194dedea800a03e00320fdc1fa83f03023ac0feaee52aa0e0808b441bf0de86eb08e1811ec1b88b987823252727e440053a044100021180a727c88009aa02d4003472004991730f04a5b8dc86e50dee14c23983f61ba6341a2b5000d1a8014cd8c98000282088bc3f107e0000276080001298118238f115aae3f21fa87f4a000014e1184761fb98bf13771f90fd43f464c00014a1184761fb9cf1f1013d3420005671f90ff543f250c23b0fd976d5013a6bc37106ed06e1811ec1b8aedcf6833b8fc87f43f0611d87f415db9ed0a7c1f840fce81fec0ff02692dcf68738fc87e50fe3260000a48c23b0fe2cba27c09d558fc87ea1f928c23b0fdcf4ce9aa4b1f90fdd384000a4a87e000014c4611d87f47a674dd63f21fa87ea984761fb9299d025b31c4e52533a0cd1f15b6aa0029fd002f8ada550014fe801707f20fdcf8cd6dae800a7f4009a07e1811d607faf8dd025a0651b52534000002642f80c4b498a0c9909c9296a1f90fc904721be90bc85e20dc41f8847560b2923dacce3fc7e3823e377c0625a43141959c5f8bf86fc3fe239eb2927fed6a60fc41fa208e20dc417882f081b840fda564bc1eeb73ba11f423a87e91a969a21f90fd208e43725106e20fc423a0a523a4250fc87fa4811c86e000014c641bc83f908e53ca4748cc238847020fc41b8837081f8411cd9c4f18147ed6e6c23d847187ec3761bac0fd608e9bbc6020c1d960c758ff1f8e08f8dd8bf17f0df87fc473d491b8fdad4b23e4718ff1be37e1ff11c5e5248dcbdd6e7786e20dda0dc3023d8373dd46858ad40037fc015dd4d549787e20fd43f116c23d83f737115191d0a630ac05240000298f0fc41fba3299d0a672ac052687f191d0a630ac05386c23d83f6bade26eaae0fe41f941fd2ac11d607ec1f89aa4f0fc41f943f8c8e8531856028c3611ec1fb1a51f1013ae9c2000511707f20fd5283f5823ac0fd8dd535d194ce85339560292e0fe41fc6474298c2b0149283f5823ac0fdad6d5013a707f20fca0fd608eb03fcdcf6812f04788239a08e299f29aced42991777ef053a2005b023a5edce783b4eabc3f107ea1fac23d83f73d33a6a92e0fe41fba70800149283f2c11d607ef7a67409d707f20fca0fcb047581fb9299d025e0fc207ed07f611f607ef2929bf0ed3bc3f107ea1f92d847b07f2ca4a6b87e20fd43f8c8e85330ac04f1b08f60fe2f3ca5ad707f20fca0fc00004d15823ac0fda73c5213c23c8470a11c611c8f3c758584a7cef83f081fe83fd81fee6a5a6b87e20fd43fb08f60fcd9b66a425c1fc83f283f2c11d607ed3b6cd48ceb87fc37508fc37f08ed400375c018a4f24bad4835a11d17913a27a17d0de87f4474ae493d2b58110d21bf11d1be37e1fb11c305308e60fd86e662deb924f4ad614469c28837f08f437706e000048101b08e1811ec1b94b95ca9127cdd81226ce00004ca0486fc4746f8df87ec47000025f034a611cc1fb0dd652e572a449f376058a54a0000566608004ba07485fc3f45f8bf86ec3f54608e60fd86ec2f3f252e572a449f376068ce5040026102437e23a37e1bb83f623800009840b24820014211823983f61bc7923572b95224f9bb03c7487e0000143051ff0fdc23ac64835c2d031430400004fc154611d87f37f252e572a449f2e02c61f80000504147fc3f708eb1920d70b40c5041000013d04308ec3f7bf252e572a449f2e03461fd1000029c28ff87ee11e8b1920d72b40c53869000027608c23b0fe71e4a454ae54893e5c068eab242980ac04a60485fc3f45f8bf86ec3f251823b0dd85e32972b952244dd8122a214c02b01370486fc4746fc37707f442980ac04a20588f480000a48c11cc1fb0de75ec45bb34298056026a08837f08f437f06ef03fb08eb03fb06f00a611094e904002660885fc3f45f8bf86ec3f1823983f61bb0bd83d82581d129d107ead0ffc1fbc11d63241ae16818a224ab047b07f3c9896b1283f94ce8533056029343ff07ef04794d6321e08531aed7d98a4ca67429982b014c5608f60fe4fda625acced0fd1fd11db46ee86f43fa239c5519c562507e43f108ed90dd8837107e211cdefaa338acce883f5687fe0fde08e5823d83f5f96d25acca0fc000029343ff07ef04758c906b85a062925823d83fa3cb692d667641fa83f1c08ef08fe11c1811d607f28cb6888cb4411da08ef811de08ef87ef047835c8186d6802d811dab465b444a7486fc4746f8df87ec47000025609847307ec3758229aac81000948242fe1fa2fc5fc3761ff28c11cc1fb0dd85e6b609a86fc4746fc37707f480000a4b11e8080049c11823983f61b9aa1b41013ba90bf87e8bf17f0dd87e304761bb0bc83a4101286fc4746fc37707fac470c11cc1fb0de72e874820661bf11d1bf0ddc1fb11e880001491823983f61bc8ee86f920839d21bf11d1bf0ddc1fb11c3047307ec37e1ce08206507f43f38238c11c608e39d60820677521f91ff0fdc238611d87e68b55158951121f91ff0fdc23b4611d87f48b551589a3a707b67a00297900320fe039ade46ba7a062979002a0fde07e3811d6e9c1ed9e800a5e40086047581fb170aa2b33a107f43f38238c11c976aa2b3287e47fc3f708e184761fe34bb5515a9d217f0fd17e2fe1bb0fc608ec3761791328d217f0fd17e2fe1bb0fcc1fb0dd85e43de2612690df88e8df86ee0fd88fa8c11cc1fb0de70f8f7898cb486fc4746fc37707ec4700000a223047307ec378d5f1ef132987e47fc3f708e0611d87f3994f7c7bc4ce775106fe11e86fe0dde07f611d607f60de1f1c1b44ca507ea1ff83f7823b5608f60fe73abe3836899cc37e23a37e1bb83f6238608e60fd86ec8cefe70b413011d21bf11d1bf0ddc1fb11c608e60fd86f0f4b6198de1c51a38a1f91ff0fdc238308ec3f9439f2584c7e0e286848ea42390be681484e427105e20dc41fa606843721790bc41b883f108ef1000f96015ce0d21b90bc611d87ef828c11cc1fb0dd85e98690dc85f90a611d87e304761bb0bcf1a20dc41b843791641bc83f908ef1000f8a017cd311d88e00001370588f611c000d7300495c7d45623b11c000026a0eb11d608e0006b8802000014c4cef5361f90fc21fa41fc8474e042002660ecd9d9c341307e20fc107e081f8411d301001310610efaa4d0ceac1fd83f000009f092d83fd81f97f75d5847b08e501000298d847d823eba5dfc6a27608fb04712047dd823f60478253fc6a67d0d26a30605241ae25160d0614942929fe3553ad823ec11cb08ed811d27176a250fc87e10fd20fe4239b348e7176a660fc41f820fc103f08239078fd52bb553a20fc41f841f8207e104738ae7d253441f883fe5083f440fe208e000013505c6b4b5404000a50d27080014a19080012b0435a8006ac802b29a5209907f20fdb20ff207e54a534fe919c823e411d211dca68dc7494c238847d0423c411c2b4b29a7f9eaa6207f103f241f9203f2408eb28259fe7ab9b03f581f860fc301f86047b2b39bfcf573b20fe41fa41fe40fc3a51d2094847908ed908f211c6cb74a3c4de9c823e411d211e423902b74a3c4df9d907f20fd20ff207e21ba5a6c847908e4847c8238e8d46d209583fb07fa61fac0fd608ebaea3690cc847908e2423c84728e9555684f0b847441b90de41f90de9641bc83f908ef1000f1e017c6988e000024c2c47623d84700034f40119d114d10fc87f211c87e907f211d2821001221564e6e89a83f107e1047107e081f8411d20200258c24a00014984deda2027420fc41f8411c41f8207e1047480800923086d96e0941fd21174df7c0014e100441fc411c41fa207f104748080094c66db2dc33a20fc41f8411c41f8207e10470df4946c83f483f907f903f529e9d2d3441f883f8823883f440fe208ed599a54825b211d211e4521cc3139b35bd2ceafcacf00c847c823c8a418a6b7a59147959e014a2f6695219908f211d211d9023902decd2a453a908e908e908f904713b2d8da432908e908e908ec811c7d596c6d229d107e20fe208e20fd103f8823ad2cda89340411c41faa708f437b08fc3728e96206735ca08ea0fce11e86e0000149b08fc37688c9110139a08e8847a23841fd0ddc3fa179837e179474988339ae511d2391fa3763f45f4761fb0df17c4c64802f04e19251d21f90dc6239847307ec37325bd7a1a43f21b8c47b85308e60fd86e81ba6d5991a20fc41f8437d1641bc83f908ef1000f9c05a10dd36ad49a012b5000d150052984374dab7294207f19180002b3b20fc206eea410002a43611c3023d8372092087d362c08c23e911c41f8184761f9982482196e6c58318239211c207e0000149000024d02304710be9087d362c18e840fe3260000a1092c83f081bd847b06e52087d3bd2c08a423911c88fa21fa41fc8474e042002620ab35aa410fa6c58118238847108e107e081f8411d3010013e1422a9043b94d8b063047108e211c107e081f8411d3010013a183d52086d3db160c74423911c41f8d4611d87f1a90432dcef4b062847d223883f000001444611d87f56482196e77a5851c88e087e323e3f852df4acf280d463471d8823a411c101f81811d607f292dfd4ba272847a23a83f0837e1ff0dd92497fa8b8c6863a211c423841f8207e104708ae684b910934423884725083f440fe208e000013e16ae12e4465404000a6349c200053106b5000dee01496b84b9129d1b96b85fae89ced211d14b046c6bc40476423c847483fc81f875fb1ae44a5a01b75fb1ae44e70fd87e30dd60dec2381ed6e86b91011d908f211d20ff207e498d5c88c9ad9211f208e3bc298d5c894ac23d847d30fd607eb0474d614c6ae44e6a82eaadb91011d107f20dd611c3023d83738d081f840fc906f62c837907f211de2001f103208a680456a001b7c0299c135aac847908e907e907f211d38108009b834ae70e608098238411f4103f040fc208e9808009a8276161cc1033d482000565208e9047d240fc903f482384adf073040cd83fb07faac1bed837b08e1f073ccd0a74102382047881fa207f104711f073cd73573b047d8238d81fec0fc560e79ae6ae608e10470207e081f8411d3010013618587325b8674423ab447507e106f320c507a4c50e4e4805c23f0ff86eb6cd71b1a6508e0000149a23a83f08378ca6438d025320f4f9f9c9c700b847e1ff0dd6f4e6b8d8d53b211d423840fc906e3047707ee0dd9f4d71b1aa5211d423840fc906e3047707ee0dda97d35c6c6b9d08238411c103f040fc208ee574afa5a6c411e208faa207e881fc411c00002743355d4825404000a2349c20005110d6a001b0c02a5d575219d8411e41fa88e20dc8312de91143937601e23f0ff86f2650c0b8d4e15877cdeb4021dc823e411d903fc81f84c0b8d42a1183d56058b22047881fb64811f5608f60fe4ec605c6a1508c1eab034732047881f95023840dfc1ff8375b18171be8a846f1ead680c3b9047c823b207f903f00dc754a63eab0a26b66411f208e3aa41b8ea94c7d561c5b047d823e9607eb03f5823a5120b8d52183d56048d120b8d42e183d56058e841b882f105e10370823ae06986ec2f617d837b08e183586e20dc3047105e88286047181f98376179e1ac37106f50a3047105e1811cc1bb0bcb1b2100025302162b5000d52013cd5441f883f25083f081f8411c4572711549107e20fc0000298ba70800149083f081f8411c000029c344e22e883f107ea841fc40fe208f4a80f89ac3f61f8000052461fd83fb08ef80c4b48c5065184a92878809d74e1000288840fc207ea841fc40fe208e98479ae7c26312d33941949b07f60fdf01896918a0ca4987eb03f5823a5308f027560fec1f987eb03f5823c84fde094411e208e108e108e75c27f737a75561fb0fcc3fb07f611ce52ab6d52587ec3f74e100029261fd83fb08ea2955b6e8207e103f040fc101fa0aa8d82587ec3f30fd607eb0472462aa3619d107e20fc9420fc207e1047e57352534c3f61f800009e261fd83fb08ef80c4b498a0c9d0ba4b296a0fc41f800009a3a107f103f8823800009b09ce58a4270fd87e187f60fec23be0312d26283264346282a909d081f840fc107f103f8823bcaa5a6ac1fd83f187eb03f5823b952a909411c208e0208e08238ba7952b16f4eb0fd87e61fd83fb08e749d8d21268207e103f54207e080fde73b1a46504708239404000a48411c10239bc79cec6929d020470408e0823acd3278d252c3f61f8c3fb07ec474d55264f129a7441f883f0823883f081f8411c45858e51a61fb0fec23b0fec1fd8477c0625a58a0c970bd84a3b4d083f5441fc411c41fc40fe208e00004a8565241c12c3f00000a4b0fd608ec3f581fac11df018969628324c2b1ca4838674208e0823aa1047020471b4a0870e19411c104700000a48411c0811ce67341830292a34a0870e19d0408e0408e10472408f0811d650fd1c38a5b11c88ec3f21fb64376308e60fd86f1548a19dd1e5c08e840fc207e1047081f8203f64df9c246987ec3f623b0fec1fd847236a4df9c64d30fd87ec4761fac0fd608e697526fce528238208fa10470408e67965d49bf39cd8476238411db0fd90dc3047307ec37628a1c44fef5c18eb0fc41f820dc608e303f61b996b50d61f883f041bc428c11c607ec3741f25624680215a8006b202a10f92b326c64c0001410445b08e1047000013f04000093408604712c21f256a5aab11c423a41fd28000053843047307ee8bcb087c95b9d6238847483f464c00014a10c11cc1fbabce5043c816047a684000acb11c423ea41f9283047307f2fb4843c8160474d6c1f840fc9037060238c0dc5f69e8c7902c18eb11c423c83f03047307ec37da7a31e40b0a3b0470408e4203f6c07f02d4ed3d18f205871c47108e483f8c980002921823983f8cb9410cb302c08eaa6238847483f250c11cc1fbacb0863e256e549311c423ba70800149483f00000a621823983fa59610c7c4adce988e211d20fd51823983fa928219e2058116c112524a48cb08808eac238411d103f2c0fdcb6962232d6c88238b04775b65b4b1129b04788238480fc1808e180fd876cb6962273a12879257174464d000004f17c0625a4c5064f10672571744a508e211df0189693141934420fc207e1047d819672571744e608e10477c0625a4c5064e4207e080fc94724a22bc404744238847020fc207e1047222738cba25268311c34939c65d1396023c64937d8c5e2063b60fc207e481b83011c606e31a162b5000d48119aa8411c208e4a081f8837106e103f082388ae614d7aa48411c208e000014c5d384000a48207e20dc41b840fc208e000014e1a18535eec411e208eaa207e20dc41bc40fe208f4ac3142b12b08f611c0000292583f61bb0dec1fd8477c0625a4628328c2572862856675d384000a220811c1023aa881f8837106f103f8823b851958973e13189699ca0ca4ec11f608ef80c4b48c506524b03f61bb0dd607eb04774c28cacceb608fb0472c0fd86ec37581fac11dc27c32b328811c20fc41fa20472ae13e195a9d56c23d847583f61bb0dec1fd8473a2a5eac4a93611ec23ba70800149583f61bb0dec1fd84751152f562740811c10238101f840dc206e080fd8aa97ab32b04758239607ec3761bac0fd608e718aa97ab53bc47108e907e20dc95608ee0ff86f2b6e6e9ae238847483f106f191d0a6615809e2b047707fc378e3c36344b5c23c847140fe41b800009a21811c607ee0dd673c3634cd047907e1823b83f259e3ac6c6a9df08e211c207e1037b08ef03ff06f19b1a6f76935c47223841f8837623b83fe1b9a764c05e49ee88b88e447083f106e623b83fe1bd2764c05e49ee88ea2f108e89d1390bc86e43f22389700d711f87fa11f87ef80de23a2fe1ff702a27308f8df17e274c0de23a2fe1fa27308ec3fc6f8bf13ae0dc6f8ddf8171bf0dc70d8880022f40242f2179179411e85f437a1fd11f3053c6d8b8bf17ae0b8bf85fc37e23866ab8df1bb2e379840009aa03c37e1ff11e680002720b66d8aa4e37c6e000014216c908002938de6100026980f0df87fc479a00009b8349b62ee37c6fae373837707ee11e6800026a0c9fb66a9396100052d01d21b90dcd92100052d0121ba41bc83f908f31492220c8b300c4efb602764840014ac051ba3723750de87f44710e77c5540ce89787fc3f70fdc1fa17b66b88fc3721bb0ff787e8dd3023aa1811c607ec37624abb602788fc3721bb0ff87e8dd3023e86047181fb0dd255cb1e0cf07e20fec23cd90620013c81a1fcd00004f204255f94219d70df86ec6f30800130c05c1bb83f85edb4096f0ff87ee1ff83ff08e362f5edb419a36584001474048dd1b91ba86f43fa238860dabdb6853a437e1b9291ba60471850c08e303f61bb14a8a690df86e000027891bb204400278a60470000130810c08e303f61badf2a6a900001408100000a040883ff07ec8044002b343fd095f2a04c37e1b800009ca377c0e8530cac04f414c08e783d0a6195809c86047181fb0ddc92be0c4467486fc372374c08f6286047181fb0dd428f34d106fe0dc00004e4125a1b98a0c047181b8be14f025480000a482107fe0ff687ea82af853c1986fc377b0e8540cac04d412379823830238c0fd86f40abe151f4530ff87e23f03047307eccabe17d2253a43fe1fea47e0608e60fd9df0a4850ca1ff0fc000028891fe81823983f7b5f0a48514c37e1b91ba604706047181fb0de5a2b21490a39d21bf0dc8de608ea830238c0fd86f020be1490a2952000028c2107fe0fd43f0065121433a43fe1f91f80c11cc1fc3caec984a0ffc1fa87fa16caec98cc37e1b91bbe07429865602729811c30238c0fd86ef76c2014467441ff83f64088004f8687fca3094da23aa8dd1b91ba86f43fa2392800023e80c8b18a8476c9080029243721ba9000014a8121b8837107e211db242000a632100047b015bb3c66e884721b90dc4370837107e211db242000a2321000479016e6eacd6847a36584001488146e8dc8dca0dd41fa8472f77ac09dd08ea1bd0de86fa0dc00011d4049e92b508f21d2226a7888328d0243721b886e106e20fc423ca34189a9e220ca340b9b3f49427441bf0df550ddb023ac0fec1bcd4f22126886f8dc00004d12372c11c608e60fd86e78eb53c88ca0ff87e50fc5823d83f64ceeb53cbf2e7486f8dc8dcb0471823983f61bc1ed3c88c9a43fc7e23f0c23b0fcb9f0f69e44a50ff1f88fc184761fd33e1ed3c894eb86fc3770ddc1ba5976d3787e43761fabc3746ee0fd94608e60fd86ec674c836e65c3f21bb0fc0000293c3746ec808800525c1f800005084608e60fd86f4674c836e67787e43761ff0dd1bb83fd4608e60fd86ece854c1b752f07e20dec1f80000511f06f437d0c08e303729dd0a9836ee788e43f623b83f47ec8e51cc1fc28ee8598764393aa3be11c41fd8476404400298d0ff5b823cc11c5d67286dd4a11c7823d11dab0472caaeb39436ee7e08e103fd8239f01fe83f5c11db01fd06bd2628206e0c77c1f8837b07ea9c0de86ee0fcc23cc0fc606edd26292b85a2462e1f90dd87e0000149e1ba3763fa3983f61b9d8ee931495c2d1251de1f90dd87fc3746ec7f47307ec376e8568a4ae168928b88e43f6239c1fa3fc8ea3983f2cc9a05d1491c3a17a91d21b90dc4370837107e211f6162e3a6e8d08521b90dc4374837907f211c0000964098f78e0d32690fd1fe3f548dd608e42fe51823983fc6f8bd8dc4543f47f8fc000029246ec808800525608e42f00000a508c11cc1fe37c5f46e22e90fd1fe3f237582390bd94608e60ff1be2f6c23cd41fd0ff87e00001421d106fad0bc30239837e1795308f026423a847708ed07fb20ddc1ba530890a1987e8ff1fa377c0c72a14c72c7778288ac11c85e0c11cc1fe37c5ef5a6109143311d23e4750fc21b8611d87f8de134c2ec98ce8847a23f11d9011000a10883f25a1bf0dc47b0b507f43fe1fb2011000ac841beb6047105eb03f306fc2f45cf2104c3f47f8ff48dec23a2f1823983fc6f8bc97142610cc3f47f8fc8dd608e42f0c11cc1fe37c5ed79ce9308a7441fd0ff87ea841bb6047105eb03f306fc2f43c3c884a1fa3fc7e00001492372c11c85e3047307f8df179d293c3c88ce90fd1fe3f2372c11c85e3047307f8df17c8569e446511d23e47287e21b8c23b0ff1b97d70ad3c894e883f107e107e081f8411c62c7dd4dd369441f883f083f440fe208e000013105cf3a0d1288e91d1fe3fd237582390bd51823983fc6f8bd8e97d9b11d23a3fc7e46eb047217e8c11cc1fe37c5ef2d63c09847a23883fe1fb2011000aca86fad811c417ac0fcc1bf0bda564841311d23a3fc7fa46f611d178c11cc1fe37c5e729e13086623a4747f8fc8dd608e42f0c11cc1fe37c5eb2e27498453a104708238208e0823848969c4ad5df9411c208e08238208e2912d3895abbf3a103f081f840fc101ff3dd068934208e10470208e0811c49fcfc4acd52b07f60fcc3f581fb11e0ef9f102c32423a20dc41b8837081bbaf3746883f107e107e103f082392c7d79ba6987ec3f30fec1fd8478c8626a711064f1932a171a25a20fc41f841fc40fe208e0000268bc6a85c699b08e1047107ec3f7c5901c80055e80420ddf180e0002af4039811e3023cc0fd86e791cb78b8d53a103f081f840fc101f8411e0e9182f01a8324a26987ec3f30fec1fb11c91a3c983e00c9619248b0fd87e61fd83f623a91a3c983e00c9619248ee2fc5ec5fc2fe1bf11c30d21790bc8bca08f42fa1bd0fcb1a437c6faa86e9811f9430238c0fcc1bb173486f8dc00004d150dd90220013453023800009d086047181f98375ea2a9000014a100000a50883fe1f9e928cde8543e56029bc03a0fcf49466f4299f2b014de0104bd4dd21be3750dd30239286047181f983751e29480000a10841ff0ff741f9e728c1e8533e56029ac0219479ad10df1bbd8742a06560268a86f30470c08e303f61b9cca47d04a1be377b0e8540cac04e54379823830238c0fd86e5f948fa19d107fc3f64088004ec1d07f628c253788fae37c6f8ddc37e1ff11d95cd8c5708e000014471be37dc6e706ee0fdc238000050859de33783f707e707e703f4ef5248c677c23e37c6ec6e706ee0fdc23aac36a9ae1ff0fce1fbc1ff847251d9aa809dd08fad0de86ea1be837d07eca52cb9a84721b90dc0000144486e106e20fc423ec5b32cb813047106e20dc41b840ddb39e35c19d08238837106e21ba41bc83f908f95d5702507e20fc20fc103f0823893eababa72a7442390dc86e10dc20dc41f88478e2d8a50943f21f887e107e211c1d7be95f267441bf0df5683766023a603f581bb9e45a6886f8dc00004d150dc9811c30238c0fcc1b9da61e44250ff1f943f03047307e7f3a61e44672728c3c400291402437c6ea1b9302386047181f9837769e4424d237e23a2f308ec3fc6f8bcd5bebd0371fb902e37e1b88ffef59906c080020dc0243722f2823d0be86f43fa239e0a66963ffbd6e43486f8fc8dec23fc28c11cc1fe37c5e78dc6f22e37885c5fc2fe1bf11c32b8ff71f92e379840009bc0f0df87fc479900009b82d8b62b787f8ff5c6e706ee0fdc23cc80004d4183b6cd711dc1fbe448000ac883fb08fb43f00002570211ed9b91f1f90fd88e23f0608e60fcec3bb3e09de2399788ee1fb83f32f6cd7847706ef9120002b220dec1fef83fa1b83011c606e32aed809f03fd907eb047f823a83f2a0c047d81fa957e5086787e43f623f11d1f947307ee55d2f09193a23c3f21fb11d91d1f947307f47be40635327447787ee1fb1bcc20004f41706ee0ffae68d025e11fc1fd1f29bb32002830220fec23d26e84800a0c0d0fc000091c085ebb60275f2900013e1107fe0ff9687e000048a047529b44747eaa3f23750de87f44725000081900c4edead42390fdb122000a490fd3a465e0000adc090dc41b883f108ed8910005318900040b8056b9dad413a211c87e43f10dc20dc41f88476c48800288c4800205402d8b95d412d08f43f9d1b28f88002b3028fc8dca0dd41fa8473dae5750cee847a1fa87f437d06e000102201368f4a1284721fce23952026a7e4419578121f886e106e20fc423ce30950626a7e4419578174ced1e9467487fc3f11f83047307e7c56fb4d21ff0fc47e72050c11cc1fe1455f04a4748e8ff51f91ba86f43fa23aa000101201894a29a82623911c87e43f10dc20dc41f88476c4440015989000403805b65bcaea19a23d11e87ea1fd0df41b8000402804a5143d28cef0fdc3f70ddc1bb76537c23be4900014c441fd847d687e00004984373b6b88e43f623f0fd1fe47d00000a22a3b0fe4aaee020593bcf11c87ec47e1fa3fc8ef92400052547307ef7ac40a081c9d11de2390fd88ee1fa3fc8ea3983f3c264608164ef2e2390fd88ee1fa3fc8e695100182842a3983f86a603040e4e88e8837e1fa86e1811cc1bf0bc91289a000124e01e1b8000124e01e1bef0bf85fc37e2382d7151031ae4df07ef07ef06ee0dcaee538486341137c23883fb08e703fa1fb84754c238c0fe48a5b95c091c3279a917847107f611ce07f43f708ef91d0a624ac0524c23ac0fdeee296e5702470c9e6ac77c23883fb08e703fa1fb847308eb03f33a96e53032470c9e6ac5f047081fec11d701fe83fb823cc11d301fa68a5b94c0c91c3279ad1d61f886f30478850c08e303f61bac3487e43f10dc20dc41f884728582c690fc4521f886e906f20fe42380001218159a1047908ef8940005086c2392840fc000115811c4544748f91f51f886ea800005311847c7f8de28bc6068988e91f23a3f10dc184761fe377b2e090869988e91f2391f886ef894000524611d87f8ddeab9e261a67488e91f2388fc437184761fe373b22221a2511d23e4711f886fa308ec3fc6ed6a2221a6611e88fc47083f106e623983fe1bb3513e3849ee88e8847108e107e081f8411d4b0c2c534423ea211c20fd103f8823800004d876f166a0477c450001595823e840fc000119044b78b027691f2388fc437184761fe373bcad888699d608238207e103f0408e1f338e4436b52d8208e081f840fc10238a4ce3910dad4e8411c208e103f081b840dc101fc5ef958936c23d84730fd86ec37581fac11e3fbd10dad4b0208e103f081f820471f417cf7e21ab023a20fc41f8837081ba4a51a211c423841f8837106e103f082398e8531e257027b030873af4d311d88e61fb0dd86f60fec23c24619d02531ed4db7cc9e40c9951cd62508fa211c20fc41b8837881fc411cc74298f12b813b8188551cd66701047040fc207e0811c7c433ce15cd6e76c1f841b83011c606e08943441f883f08370837107e211ce160093444246c83f11641fa41ba41bc83f908e000048a04668847a23abc47107e106e4ab047307fc3773464dd423d11f88e0000149107e106ef89d0a614ac05315823b83fe1bb9698c0d13b211d423b847683f48370c08fe0fdc1bb0508344a423a847708ed07e906e1811c607ee0de520a10699d108f447e23883f08372c11dc1ff0ddd51110d12823e847f08fa903f081bac0ffc1b9da8888699847a23f11c20fc20dcb047707fc37a4043d10d33a104708238207e081f8411dcb082c536208e4b1047440fd103f8823800004e866f166a98ec11f608e581fac0fd608faa5bc5813a1e25bc8f219d8847784750fc20de608e60ff86e6494d67586a9d60408e081f840fc102387f9c7221b5a96c0811c103f081f820471479c7221b5a9d0408e0811c101f840dc206e080ff5ef958937608fb0472c0fd86ec37581fac11e7f7be5665023840fc207e0811c4b0ff7be56a74207e103f081b840dc2528d08238411c103f106e20dc207e1047258673af4d5847b08eb07ec3761bd83fb08f090c4d4d220c9e328a8e6b128823ec411d103f106e20de207f104700001345a15473599811c103f081f8204716c33da735a9d0408e1047081f840dc206e080fc208f2a89ca0a9a4d5847623987ec3761bd83f623923ea84eed08908ac23b11cc3f61bb0dec1fb11d48faa13bb422423b8dd8bf85fc37e2384431a241a43722f2823d0be86f43f40a24431aa43486f8dd4379823bc286047181fb0dd0ce0c488c682235f2900013b0441ff0fec5d07e000049a0404e19c189118d144de23e3fd71fe3762fc5fc37e1ff11d95cca170dc110094d6848b847c7e000014471fee3762fc5ee0ddc1fb84700000a10b4850b86e08804a6b42c78473847383fc6f8dce07ebcaa84accef847e1fe3f63762fc5ee0ddc1fb84755b134deb32e23f11ce1fb86fc37f07fe11c8cf389a6f5a9dd08f43fd687ea1bd0be85fa0df41fb29d64dbd66508e43f21f8000028890dc42f2178837107e211f60d9d64dbd6a608e20fc41f8837105e20bc206ed9928536f5b9d0823883f107e21b885e42f906f20fe423b6f9a6deb528470847083f0837106e103f0823895b5d34c49ab023a211c87e43f086e21790bc41b883f108f06ac881deb5288e223887e21b90dc41f8847077dfa0349b5b9d21fe3f287e0c11cc1f9f3b46d3487f8fca1fa943047307f9b3b8c2591f23e3fdc7f8dd8bf17f0df87fc4755cf2ae37accf11f88fc3fc7ec6ec5f8bdc1bb83f708faf29234deb53447a23d0ff687ea1bd0be85fa0df41faa928626deb5308e211c41f883f10dc42f217c837907f211de53d9a6deb7311c88e43f21f843710bc85e20dc41f884783ca18881deb73a20ff87ea1fac1faf30a76e6508fc47a238311dd1fc82235062623a20df86ea1b86047b06e4894692883fe1fd0fdcab047b07ee64de22126841ff0fc00004f1a1f9f23a14c92b013a15823d83f76a49bc446534641fb83fd507e000013610c08eb03f3ae926f112983fe1f943f3e47429925602642b047b07f4b49289d2253b20fdc1f941f83023ac0fd8a4de22326a41fb83f283f06047581fd8c526f11294847708e508e0c23921618a9782e51331d107fc3fa1f8b047b07eec4c23488c9a081ff83f5741fec0fdde4c234894a08fe11da11e80800149d82393bf79308d2273a02047f823f411d5e4a23cd227283fe1fa87e2c11ec1fce1a2511e69139

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := (blockOffsets >>> (17*i)) % 0x20000
  let next := (blockOffsets >>> (17*(i+1))) % 0x20000
  ((blockSizes >>> (148*i)) % 0x10000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x8080200001020001000803050208444000000000000000000000000010000800401828104222

private def baseStarts : ℕ := 0x8e8c88858581777069625a524b413a322b231b120800

private def baseChanges : ℕ := 0x7a72b4a19254a19240a5944035a0947a72685348403b35a5918572685d53a1928772685326928772686353269487726853483526a1927b7468534026927b7468534026a0947b74685348403526a28b827166573ca28b8a827166573ca68b827166573ca28a82716657513ca5917b7566573c35a6947b7566573c3526a68f7b756657483c3526a5917a7566573c35

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (8*i)) % 0x100
  let past := (baseStarts >>> (8*(i+1))) % 0x100
  let center := (baseCenters >>> (181*(i/16))) % 0x2000000000000000000000000000000000000000000000
  Nat.xor center (explicitChanges (past-first) (baseChanges >>> (8*first)))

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
  subsetRowFields 21 (base (i/32)) (restoreWord (finiteRowWord block (i%16)))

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

private def blockSizes : ℕ := 0x6a555d6f8c8c97978d98a7800009f84918ca5ab78d1a8ae9b929f93b5ad8000082b8e5b19aaabcf6ead0aba59997bd9680000a5989e8798ba777ea29da1a27db2d2d0866b91e50f6f335c2d984bd112ab4a2b5e7579822fd6eac88399aed449aa16cbf5cb592ec590000bea9a8a86d8ba37e898187c1ac9b8fe68000099a0948981acbedddbb4acb0b9afc8d686d31174f4863b1f4d979bbd1e8d4429950a196d4e5ad207bbed52d479b0564a9572c5571b98a36e28d667b6db4e0791d942bc42a254ce790000a1bfbf6097ba947d8e847e8d90788bb78432918acd65c665160c06616eb366b3200ab954a09a89a612a9910759c0d74a1a13e582d398742486764226508b94c3a16ccb6ba3148a897ac7d98854facdf2804aa1d78f067319ccde9

private def blockOffsets : ℕ := 0xb6e7b14aa75a9c07920b843877d66df862e9565d48b13c1432cc23de172a0c500000

private def blockData : ℕ := 0x6a1f21390bc86e43f227c5c3001a87e9f3f9bcbe4f1f0c00dc6e44fc6fc3fe27f13cb006f13d89e437627d84fe1ff0dd300d21fa2744e42f21b90fc88e44f030158d80de1fe270001c0200e27e17f0df87fc4f0c0dc5e8bd87e89e305309e611cc1fb0dd85ed6c1b8bd17b0fc00021080a27309e60fd86ec2f4c34c239847e27913fe14c1fd11e609f613c71a213c85e42fa1fe8a89e85f437a1fd11e89e79a42f308f8bd17b2b0fc609e3047307ec376179daab04f108fa304f1827f11e88eac604f18278e4daecc13c209f304f9827f84fd09f1936b3e4e13c613cc27a609fb2040025502f8c9b55426609e104f9827cc13fc27e84f8c9b59f54674423aa304f1827f11e88f1813e30278c13c6d567584f309e9827cc13c00002932040024f02f8c4b559274209f304f9827f84fd09f16b3eb24b4e09f8df1bf0de53600005760786fc3fe23f13d572e85acfacb3c09f8df1bb8373837707ee11dc27eae85d5acfacd3847308e9823cc11e609e000048e07683a16b3ed8b34e8607e303f2603f4c07e9811c742d67db165179c11c608e182383011e3432ad67db1655514c74c23e2f21788b42f18278c11cc1fb0dd85e698a6984f309e613c9827eac90a0012f05b36c99ac13c00002888c13c609fc47108fb1813c609e3a16c984e13cc27984f2609e00001496485000958348b6544c276609f304f9827f84f0827c5b4fcf263286f213c86e437108fa20dc41f8847109eabd742da7d319c6ee13f1be37e23b9e313140d40cacf0df87fc47e279cba16d3ece994c1bc413c41b88370823840dc207e10474d0b69f5e4ca74c27984f2609f304f64850009082699e594c24d54609e304fe2388478c09f1813c609e37b3cb298cb09e613c4c09e9813c0000292c90a0012a18c4bd9e594ca79e313140d40caa2482790dc86e20df441b883f108e213f57a5ecfcf2ca652d1c13f1be37e1bb9e313141a81944786fc3fe23f13ce97b3f3cceb299cb1fe3f63fe1ff11f89e9c9cca714002ae0b2b36f67e79655530475104f106e20dc206e1037081f8411d2f67d7965329709f8df1bf0ddc37e1ff11f89e34ccbd9f5e594ce7485e42fa1fe84f44f42fa1bd0fe88f44f34751a211c609e304fe23d11c451823c604f1a347d34609e42fc5e8bf5b07e1813c608e60fd86ec2f2b1a34725611d611ec23d2000028e0b7608e59363468ecec13e423ec13f609ee11d423f604f2c9b1a35a47a744279c4fa27b6648002643613cb36346b28eca4278e13d427b664800278eac13e746c68d651e9b08f611f5611f608e7a3636146b2aa8e2386ec3730dec1bd83fb09e1a3636146eab2aa23a42fc5e8be3027d83f0c09e3047307ec37617951aa23926d8475847b08e4ad82395b51aa23b2d0411d57847d08fb0472cab6a35447a7609e0813f609fb04ff827f413e32f2ada8d511f9b09e106ee1bd0dd608e303fb06e5956d472aa94eb0dcc3761bac23d837b07f611d89e16d46ea1ccb86ee1bf0dde11dc1bb83f708f93df06da8dd43a9de27913ef05307f4479827d84f140506cc13f86e4370c16c23d0be30278c0fec1b941bea0121bc3f21fd84f106f11000441014c09eb047b07f099190837d40a46883f906e213e87fa2a27a17d0de87f447a2795548c841bea0726c83fe5707ea0fd609f1100047a041809e1811d607f16b30984a847d508fa0fcad11d17d0de87f447a27cdc14002720eac5cfb5984c67411ca08f503f6a84722f506ea0fd423a84f9b828004dc15573ee6d661329908f211c207e108e2178837107e211c427cc08004d4174d080015974e7dacc3ba653a08fad047e81fb423d0bf41be83fd08f3705000998299f6b30bc994c411e208e080fdb211c42f906f20fe423c84f7cfb9b5985e4ce7c11ce08f703f384762fc5ee0ddc1fb847709eb9f75736b30bc988063a42f69cd28c1c8302989847c5e8bf561f8c11cc1fb0dd85e56a99a86fad39a918390605119827e3746ec47a0100051118278c11cc1fb0ddb3936a984c3769cd48c1c8302938dd1b988f402000a48c13c608e60fd86f3a1936a98ce8847388f4478c09f1813c609e36ab2984a0df53027f0de86f611c1809eb03fb06e5896ab298cc83f383f507eb04f0c08eb03fb896b4cb2994ed2b83f907ed03f88800223020c04f0c08eb03f898536423c847081f8423aa42f2178837107e211c427ce540002760bdaf2610096823b411fa07f3939e313157503272080000527423d0be85fa0df41fe84f73c626281a8195c5332f261019d708ee11fc1fb88f3939e31315750326e0e2fc5fc37e1ff11f89e735e4c33a032b0475823ec0fd611f585ec2fb06f60fec27866de4c33a053c27b84ff08e713f1be37e1ff11f278cacdbc98454014e76423840fe208e211c9485e20dc41f8847109e22bd734e11fc1fbc11f88ee78c4c50d40c9f0e2fe1bf0ff88fc4f73c626286a064f1735caa411f207ec811f6423800009a242f906f20fe423c84f000013a15cdb9d88278204788278209e20dc41b840fc208e213c1ce6dcbebba00a73ae11fc1fbc11f88ee78c4c50d40c990e2fe1bf0ff88fc4f3ab3a9ae13fc23bc13dc4fc6fc3fe23f13c645d33ea208e080fe1023e8411c85f20de41fc8474d1ba6727c09f7811d7809e7827f0dde07ef04778279b46e9dd9d9d88238203f88238411c417882f081b840fc208ecfabc8049ad047e81fb411da11e85f42fd06fa0ff427a5cbeaf203288278204788278209e20dc41b840fc208e213c38cab97d5e4014e74c23e2f45ec3f44e3047307ec376179ab26686984fc6e8dd88e42fd14609e3047307ec376c4c49c82b265234c27e3746e62b11c85e00004ac118278c11cc1fb0de1f54d21b90dc85e213f41beb42fa1bd0fe88f44f2bc7dd40fc000013e1df07fa0ff609ed811f607e79178fa4c238304fe23d11c608f1813c609e391790afaac81ce8304f5788e211c609e378fa984b89e213f427d04000293613cf18978fa98ce80000278f83f081ff40fdb023ec0fd5e3f3ea632d2c27f84f0827e84f5cbbc7e7d4c46e6e08f9047a823d6047f9d9778fcfa988c23ac7e8fcc4f21b8c13cc23b0fcde55f74d63f47e62790dc304f308ec3f7bd957d250fc87e437217884f281bed0be86f43fa23d13cb42f655f59c27863b6090604a6609ec828004384d742f655f5329d9827f0dc86f611c417c604f581fd83788f7dd1bc3f21fd84f106e4c09eb047b07f088f7dd328e15000a4883f906e20bc427e837da17d0de87f447a279dec7bea332a08000525613f788e211e88f613cef63d311996bc1f840ff41fd84fd823ec0fd6f63df9311853970fc41fd0fcc4fb08f60fe71971efc988c29ced0ff427a27a17d0de87f447a279ab23e834423f11e88f228c11e30278c12b23921a213f89f44f1827c440011706c279624e3a09591e91a182790bf17a2f65b07e3047307ec37617949c7412b23d268437c6e8dec23cc10004c8430278c11cc1fb0ddb36d271d04ac8fca1be3746fb611e608002788604f1823983f61bce8db49c7412b2388c3fc7e8fd613f4304f308ec3f94e8dc5b49c7412b2398c1ff0fe87fb04f2c11ec1f968e35c5b49c7412b23a8e841bf0de86fb047060278c0fec1b8c9c7412cab23f26841bf0de86fb04706027ac0fec1b959c9c7412cab2388a427b84f509f11000471d5827ae5d9c9c7412cab2398d84fd827b5611ec1fd83fd823a65d9c9c746c12cab2aa3a048e1fd83f0c37617b0bec1bd83fb09e19767271d1b04eab2acaa8123a42fc5e8be3027d83f1823983f61bb0bd413db935b332aa23a028868837e1bd0df608e303fb06e6624e09edc9ad9995511d024468208fe11f423ec11d54d0cc49c13db935b332aa23a0689a21be3746e623928c13cc23983f61bc9ae2a686624e09edc9ad9995510345a437c6e8dcc4700000a62304f308e60fd86ed9f715343312704f6e4d6cccaa881e30ff1fa3f313f54f308ec3f94e7dc5554d0cc49c13db935b332aa200a0c307fc3fa1fd84f309eb047b07f39f8b71555343312704f6e4d6cccaa8802850e8837e1bd0dec23ac0fec1bb5c54d0cc49c7c13db935b332aa2078a0ff87f43fb09fa613d608f60fe919f71534331271f04f6e4d6ccca802810c1ff0fe87f613cc27ac11ec1f9ef3ee2a682624e3e09edc9ad9995005021d61f909e905309e611cc1fb0dd85ed62f501ac3f0001d380909cc27983f61bb0bd0bd40d61bb0dec23ec2b0bec1bd83fb09e05ea0d61fb0fec27b0dec1fd847b09f010008640964bd43587ec3f5827b0dd607eb0475827c04002170325ea3787f8ff1bf8ac3f44e613cc23983f61be2fc4eb9aaf11f23e3f25623a2fe59b830004f41309e611cc1fe37c5ed7b65711f23b83f74e10002988000052588e8bdd384000a50cc10004ec1309e611cc1fb0df17b6f32db7788f91f1faa623a2f659b830004e41309e611cc1fe37c5ef736dae23e47707ee9c2000524c4745ee9c200050866080026e0984f308e60fd86f8beb32e6d89de23e47707e623a2f74e1000298cc10004d41309e611cc1fb0df17baed9df5c47c8ee0ff4c4745ee9c20005119820009982613cc23983f61be2fbd1b6772789f93dc23989e8dca7984761fe374568dcdb3b8a53baf847708fe0fec2390be6e0c0013e19823ac0fcc1bf0bdad98f5c47c8ee0ff40000288b11d17cc10004e84c279847307ec37c5ed9ccb66327c27b84f78239613c86e309eb047707fc3745665d5b318a53bc47c8ee0fd5311d17984f308e60fd86f8be6e6d98c9713f27b847313d1b94f308ec3fc6ef9d1b9b66314a7788f91f1f988e8bcc279847307f8df17b5d5cdb31b2e27e4f708e627a3729e611d87f8de719b75736cc629cef11f23e3f25623a2f114c279847307f8df17bdd654d711f23e3f73d095b475804f8588e8bdcf4256d1d6013c4c279847307f8df17ba2e5675c47c8f8ff400004d1623a2f000013a1309e611cc1fe37c5ef9b733124faf6aa8a5ea3c4fc9ee11cc4f46e53cc23b0ff1ba2736e66249f5eddd5514bc5247788f91f1fb9e84ada3ac02642c4745e309e611cc1fe37c5ee798927d7b6855452f313789f93dc23989e8dc309e611d87f8ddb5753124faf6d0aa8a5ea2e23e47c7fac4745e611cc1fe37c5eda3753124faf6d0aa8a5ee3c4fc9ee11cc4f46e53cc23b0ff1bd22ea6249f5eddda15514bc52477c23b847f07eb08e42f9827ac0fcc1bf0bd66249f5ed8d5514bcc4df08ee11fc1fd847217cc11d607e60df85eb713124faf6c6aa8a5ea2f09ee13de08eb09e437184f5823b83fe1ba2732e26249f5ed8d5514bc52474608e3047181f88478c09e0b2aba0d109e42f217883f213882f106e20fc42392caae849c30004a485e3047db06e1813c30238c0fcc1bb0bcd65468847e50c09e1813c3027c3013c30278634304f18278c13e3027800012a12354cfe9a109e21b90dc86e20dc41f8847109eab1eeea67c9484f10dc86e437a4f00002860c837907f211e42780000525f3eeea67d9d0413c41b8837106e1037081f8413deeea67e31950a49b3040c29c3b60fec1fd83fd81fec11cb3eeea67e329a4264933440c2943b047d823ec11fb027b67ddd4d2cfc673a104f8c09f1813e3027e7e51a482790dc86e437106e20fc423884fa5667e5344813c86e43721beb20de41fc847909e000026c2d78fdad00000a2360fec1fd83fd81fec11cb3ef1f89e23f11f88e0813de08ef9f794afc5f4e820fc41f883f040fc208e213c49bc94142507e20fc41f8207e1047109ea4de4a0a13a106e20dc41b840dc207e104fd18fda6841f883f107e103f08238413d2f7918fc4b420fc41f883f881fc411e209e7d1bc8c7e6611c4238847220476d1bdbc8c7e46e76c23920ac2fb06f60fec278595545406406d84f61bd83fb08f613dc800387012f665e59554540e40d5827b0dd607eb0475827b900070a02f837608eb047d81f942cc11c417c604f0c07e30372c37609eb04f6c08f304f106f11000446063027a6047581f9a31ad813cb0278b011d3027c83788800221028c04f060238603f8cd907f20fc206ef80c000531d441f98a427105e20dc41f88472d211e423840fdf00c0005675f418000a22211c85e20dc41f8847109f401000a082c9c858823c411c101fbe83000149908f0751f1c000ad090be41bc83f908f213e8020014e19cdc8dd698ec2924f8ce0eff0f0a50b4c7614937c65077f8785287b027960ff608fb04f6148f838740c2942d5ece6ad31d85249f19c1dfe1e1461698ec2926f8ca0eff0f0a30db013f4b07ed811db027b0a47c1c3a061461000005116ce73d938519d20f569f8e9819b8519520f569f8e9810202799c26d20f568f8e981040fc10238204f70a907a943c74c089f3a1dcc519d160278b013dd808e1813cc1b8603f0c08e1813d9edcf5104788238203f908fa42f906f20fe423c84f5ce7b7327204f6409fc811d904f906f903fc823800073409e73dbab9af53b104788238203f7c06000288aa1047105e1037081f8413cd315104f8827820473e8300014908278837081f8411c209f41314a0639205f19499bb0813e102781011d104f106f103f8823c413e3aa66a536000056771809e48278c0fe30278c13c66baa613a0404f0103f0408e0813c6d9b3cea98cc3f6611d87e43761bb2178c11cc1f983761796866cf3bbaa62308ed83f61fb0dcc1f909c608e303f306ec2f6aca1b611d88eb03f308e42f514609e3047181f98376f939056246d84f627ac11c613c86e0c13c608e60fd112720ac49a12f604fac09e6c047cc09e103766023a603f4bdbc939056a5b611d88eb03f00000a62611c85e00004b84609e3047181f98376cbbdbc939056e6c27b13d608e309e437d0609e3047307ed977b2720ad4d84f627ac11cc2790dda74492b8cf8ae0292304f1823983f7cbbda19390561b11db09ec4f58238c2790dc304f1823983fd7b792b2720adcbe018000aceec13c41f8604f3a17b792b2720ac230fc87e437217b0a483dc1d030acc847906fa427213882f106e20fc4239e85ede4ac9c837ab2aa038ec609e304711809e104f181f8c0fe30278c13c342f6f2564e41bd59553102477e09f704f3c08fb04f106ed811d607fe0dd64e423d58be91be11dc23bc0fec2390be609eb03f706fc2f7aaa693908f562f1135e13dc27bc11ec2790dcc27ac11dc1ff0dcf1794d31271f0ceee6c0bcac8a5e29e2f09ee13de08f613c86e309eb047707fc37a45e534c49c7c33bb9b02f2b22978a78e8c0fc423c604f180d109e20fc84e20bc41b883f108eb03441bc604ff17607f0c04f0c07e3037383441fec11e040010d051809e9811d607eed00a1bb04f6c08fcbb04fb06fb03fd823a8051a108f20fc211c000095090bc41b883f108e213c9296034d084f908e109e21b883f108e213c1c5d52c012909e90476c09e903fdec08f02000828206013c1808e180fd746ea96019904fc823b204f909e21bc83f908f213cd7d1baa58680a749047c81fb2047908e42f906f20fe423c84f9a3755d4b0d01cc409f8811d1027c413c41bc40fe208f104f7d1cdbaaea586806031d0823c40fc1047217c837907f211e403ae8d0827c411c104f0837081f8411c209e26a8807524d8827a20474413c20de207f10478827b5ed4403ab28409e8813f10238203fd16023c080021881804f060238603f9a17b5100eb4c1f90fc86ed39a3070d8302b28bd88fb8dd13984761fb0df17e274d0bda8868075462f318278423a609ee13e87f304fb09fc3f2d0bda886807559462f51d2178c11ec1b86047181f983761795650690dc609f60fc94302786047181f98376d8356d0d21b8c13d5b07e00008e21813c30238c0fcc1bd8356d13800013212521fb4e83492b845ddaf02642b08e0604f1823983f45a9835624d487e58470c09e3047307e690b06ac48d106f1813f607f0c04f4c07eb037b06feac486883fd82391809e9811d607eeb06feac48db09f611ec1febb047b06f60df607fb0474aa83565540a4d111c87e437083f0000134485e42f106e20fc423884f235bd541ab2aa07289e44721f8423886e437107e211c89e0f336deaa0d59550050c74423883f106e081f90bc85f20de41fc8476aa8375565540e4d109e211c41f8208e106e20dc207e1047109e255d5541baab2aa00a18a13c423883f0411c20dc41b840fc208e213d4abaaa83755655401431

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := (blockOffsets >>> (16*i)) % 0x10000
  let next := (blockOffsets >>> (16*(i+1))) % 0x10000
  ((blockSizes >>> (148*i)) % 0x10000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

private def baseData : ℕ := 0x2001000400000410001000200080181404082111000000000008002000002080008001000400c0a020410888000080002020000400010400040208202006050102084440000400000800000000082000600041010030280810422200001000080000004020020001000200080181404082111000008000010000080100100080001800402c0a02041088a0000800000200800100000080400082020160501020844400000000100000000080001002000610100b02808104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (189*i)) % 0x200000000000000000000000000000000000000000000000

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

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
