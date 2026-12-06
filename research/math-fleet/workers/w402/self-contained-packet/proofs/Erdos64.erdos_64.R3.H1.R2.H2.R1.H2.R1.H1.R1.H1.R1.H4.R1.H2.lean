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

/-! The growth certificates and the long-distance argument for marked distances at least six. -/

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

namespace W402

open SimpleGraph

theorem placement_name_injective {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (hi : i < k) (hj : j < k)
    (eq : name xs a i = name xs a j) : i = j := by
  have ib : i < xs.length := s.size.symm ▸ hi
  have jb : j < xs.length := s.size.symm ▸ hj
  have same : xs.get ⟨i,ib⟩ = xs.get ⟨j,jb⟩ := by
    simpa only [name_at xs a ib,name_at xs a jb,List.get_eq_getElem] using eq
  exact congrArg Fin.val (s.distinct.injective_get same)

end W402

namespace W402.EdgeMinimal

open SimpleGraph

/-- The finite graph records only the named positive edges of a certificate. -/
def patternGraph (n : ℕ) (E : EdgeList) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈ E

instance (n : ℕ) (E : EdgeList) : DecidableRel (patternGraph n E).Adj := fun i j => by
  change Decidable (i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E))
  infer_instance

/-- The certificate labels act by an embedding on the named vertices. -/
def labelEmbedding {V : Type} {G : SimpleGraph V} {a b : V} {xs : List V} {n : ℕ} {E : EdgeList}
    (p : Placement G a b xs n E) : Fin n ↪ V :=
  ⟨fun i => name xs a i.val, fun {i j} eq => Fin.ext (placement_name_injective p i.isLt j.isLt eq)⟩

theorem pattern_edge_holds {V : Type} {G : SimpleGraph V} {a b : V} {xs : List V} {n : ℕ}
    {E : EdgeList} (p : Placement G a b xs n E) {i j : Fin n} (edge : (patternGraph n E).Adj i j) :
    G.Adj (labelEmbedding p i) (labelEmbedding p j) := by
  change i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E) at edge
  rcases edge.2 with forward | backward
  · exact (p.edges_hold _ forward).2.2
  · exact (p.edges_hold _ backward).2.2.symm

def highEdgeOK (n : ℕ) (E : EdgeList) (x y : ℕ) : Bool :=
  if hx : x < n then
    if hy : y < n then
      let F := patternGraph n E
      let u : Fin n := ⟨x,hx⟩
      let v : Fin n := ⟨y,hy⟩
      decide (F.Adj u v ∧ 4 ≤ F.degree u ∧ 4 ≤ F.degree v)
    else false
  else false

theorem highEdgeOK_impossible {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n x y : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (ok : highEdgeOK n E x y = true) : False := by
  by_cases hx : x < n
  · by_cases hy : y < n
    · have facts : (patternGraph n E).Adj ⟨x,hx⟩ ⟨y,hy⟩ ∧
          4 ≤ (patternGraph n E).degree ⟨x,hx⟩ ∧ 4 ≤ (patternGraph n E).degree ⟨y,hy⟩ := by
        simpa only [highEdgeOK,dif_pos hx,dif_pos hy,decide_eq_true_eq] using ok
      let f := labelEmbedding p
      have cover {i j : Fin n} (e : (patternGraph n E).Adj i j) : G.Adj (f i) (f j) :=
        pattern_edge_holds p e
      exact independent _ _ (cover facts.1)
        (facts.2.1.trans (degree_of_embedding _ G f (fun e => cover e) _))
        (facts.2.2.trans (degree_of_embedding _ G f (fun e => cover e) _))
    · simp only [highEdgeOK,dif_pos hx,dif_neg hy,Bool.false_eq_true] at ok
  · simp only [highEdgeOK,dif_neg hx,Bool.false_eq_true] at ok

def maskSet (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => mask.testBit i.val

def deletionOK (n : ℕ) (E : EdgeList) (cutMask markMask : ℕ) : Bool :=
  let F := patternGraph n E
  let cut := maskSet n cutMask
  let marked := maskSet n markMask
  decide (cut.Nonempty ∧ (∃ v, v ∉ cut) ∧ marked.card ≤ 2 ∧
    (∀ x ∈ cut, (x.val < 2 ∧ 2 ≤ F.degree x) ∨
      (3 ≤ F.degree x ∧ ∃ y, F.Adj x y ∧ (y.val < 2 ∨ 4 ≤ F.degree y))) ∧
    ∀ y ∉ cut, (if y ∈ marked then 2 else 3) + (F.neighborFinset y ∩ cut).card
      ≤ max (required y.val) (F.degree y))

/-- Ordinary virtual-machine computation proposes a deletion mask. Its Boolean
verifier admits every completion only through this ordinary-kernel implication. -/
theorem deletionOK_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n cutMask markMask : ℕ} {E : EdgeList}
    (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ z, G.Adj a z ∨ G.Adj b z → G.degree z = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (ok : deletionOK n E cutMask markMask = true) : Dyadic G := by
  classical
  let F := patternGraph n E
  let cut := maskSet n cutMask
  let marked := maskSet n markMask
  let f := labelEmbedding p
  have edges {i j : Fin n} (edge : F.Adj i j) : G.Adj (f i) (f j) := pattern_edge_holds p edge
  have labels := placement_names p
  have pairSize := congrArg List.length p.pair
  simp only [List.length_take, List.length_cons, List.length_nil] at pairSize
  rw [p.size] at pairSize
  have size : 2 ≤ n := by omega
  have namedSmall (i : Fin n) (small : i.val < 2) : f i = a ∨ f i = b := by
    change name xs a i.val = a ∨ name xs a i.val = b
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · rw [h]
      exact Or.inl labels.1
    · rw [h]
      exact Or.inr labels.2
  have checks : cut.Nonempty ∧ (∃ v, v ∉ cut) ∧ marked.card ≤ 2 ∧
      (∀ x ∈ cut, (x.val < 2 ∧ 2 ≤ F.degree x) ∨
        (3 ≤ F.degree x ∧ ∃ y, F.Adj x y ∧ (y.val < 2 ∨ 4 ≤ F.degree y))) ∧
      ∀ y ∉ cut, (if y ∈ marked then 2 else 3) + (F.neighborFinset y ∩ cut).card
        ≤ max (required y.val) (F.degree y) := by
    simpa only [deletionOK, decide_eq_true_eq] using ok
  obtain ⟨nonempty, proper, few, saturation, numeric⟩ := checks
  apply delete_certified_pattern F G f edges cut marked nonempty proper few _ (fun y => required y.val) _ _ numeric smaller
  · intro x hx
    rcases saturation x hx with ⟨small, lower⟩ | ⟨lower, y, adj, markOrHigh⟩
    · rcases namedSmall x small with ha | hb
      · rw [ha]
        exact atA.trans lower
      · rw [hb]
        exact atB.trans lower
    · rcases markOrHigh with small | large
      · have incident : G.Adj a (f x) ∨ G.Adj b (f x) := by
          rcases namedSmall y small with ha | hb
          · exact Or.inl (ha ▸ (edges adj).symm)
          · exact Or.inr (hb ▸ (edges adj).symm)
        exact (near _ incident).le.trans lower
      · have high := large.trans (degree_of_embedding F G f edges y)
        have notHigh : ¬ 4 ≤ G.degree (f x) := fun bigger => independent _ _ (edges adj) bigger high
        omega
  · intro y
    exact placement_degree G floor ordinary p y.val y.isLt
  · intro z fresh
    have zA : z ≠ a := fun eq => fresh ⟨0, by omega⟩ (labels.1.trans eq.symm)
    have zB : z ≠ b := fun eq => fresh ⟨1, by omega⟩ (labels.2.trans eq.symm)
    exact ordinary z zA zB

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

/-- An edge that closes a checked ring is unavailable in any counterexample. -/
theorem hypothetical_ring {V : Type} {G : SimpleGraph V} {a b : V} {xs : List V}
    {n : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x y : Fin n) (path : List ℕ)
    (ok : closed n ((x.val,y.val)::E) x.val y.val path = true)
    (edge : G.Adj (labelEmbedding p x) (labelEmbedding p y)) : Dyadic G := by
  have enlarged : Placement G a b xs n ((x.val,y.val)::E) := by
    refine ⟨p.size,p.distinct,p.pair,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · exact ⟨x.isLt,y.isLt,edge⟩
    · exact p.edges_hold e old
  exact closed_sound enlarged path ok

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

/-- An entry records how a proposed named neighbor is excluded. -/
inductive Exclusion where
  | possible
  | loop
  | saturated
  | ring (path : List ℕ)
  deriving Inhabited

def nominallySaturated (n : ℕ) (E : EdgeList) (y : Fin n) : Prop :=
  let F := patternGraph n E
  (y.val < 2 ∧ 2 ≤ F.degree y) ∨
    (3 ≤ F.degree y ∧ ∃ t, F.Adj y t ∧ (t.val < 2 ∨ 4 ≤ F.degree t))

instance (n : ℕ) (E : EdgeList) (y : Fin n) : Decidable (nominallySaturated n E y) := by
  unfold nominallySaturated
  infer_instance

def ruledOut (n : ℕ) (E : EdgeList) (x y : Fin n) : Exclusion → Bool
  | .possible => false
  | .loop => decide (x = y)
  | .saturated => decide (nominallySaturated n E y ∧ ¬ (patternGraph n E).Adj x y)
  | .ring path => closed n ((x.val,y.val)::E) x.val y.val path

def possibleNeighbors (n : ℕ) (E : EdgeList) (x : Fin n)
    (why : Fin n → Exclusion) : Finset (Fin n) :=
  Finset.univ.filter fun y => ruledOut n E x y (why y) = false

theorem small_label {V : Type} {G : SimpleGraph V} {a b : V} {xs : List V}
    {n : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (y : Fin n) (h : y.val < 2) : labelEmbedding p y = a ∨ labelEmbedding p y = b := by
  have labels := placement_names p
  change name xs a y.val = a ∨ name xs a y.val = b
  rcases (show y.val = 0 ∨ y.val = 1 by omega) with hzero | hone
  · rw [hzero]
    exact Or.inl labels.1
  · rw [hone]
    exact Or.inr labels.2

theorem nominal_saturation_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (y : Fin n)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (saturated : nominallySaturated n E y) :
    G.degree (labelEmbedding p y) ≤ (patternGraph n E).degree y := by
  rcases saturated with ⟨small, lower⟩ | ⟨lower, t, adj, markedOrHigh⟩
  · rcases small_label p y small with eq | eq
    · rw [eq]
      exact atA.trans lower
    · rw [eq]
      exact atB.trans lower
  · have edge := pattern_edge_holds p adj
    rcases markedOrHigh with small | large
    · have incident : G.Adj a (labelEmbedding p y) ∨ G.Adj b (labelEmbedding p y) := by
        rcases small_label p t small with eq | eq
        · exact Or.inl (eq ▸ edge.symm)
        · exact Or.inr (eq ▸ edge.symm)
      exact (near _ incident).le.trans lower
    · have high := large.trans (degree_of_embedding (patternGraph n E) G (labelEmbedding p)
          (fun e => pattern_edge_holds p e) t)
      have notHigh : ¬ 4 ≤ G.degree (labelEmbedding p y) := fun h => independent _ _ edge h high
      omega

theorem exclusion_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x y : Fin n)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (reason : Exclusion) (ruled : ruledOut n E x y reason = true)
    (edge : G.Adj (labelEmbedding p x) (labelEmbedding p y)) : Dyadic G := by
  cases reason with
  | possible => simp only [ruledOut,Bool.false_eq_true] at ruled
  | loop =>
    have equal : x = y := of_decide_eq_true ruled
    subst y
    exact False.elim (edge.ne rfl)
  | saturated =>
    have both : nominallySaturated n E y ∧ ¬ (patternGraph n E).Adj x y := of_decide_eq_true ruled
    have upper := nominal_saturation_sound G p y atA atB near independent both.1
    exact False.elim (nonedge_of_saturation _ G (labelEmbedding p) (fun e => pattern_edge_holds p e)
      upper both.2 edge)
  | ring path => exact hypothetical_ring p x y path ruled edge

theorem ruledOut_of_omitted {n : ℕ} (E : EdgeList) (x y : Fin n) (why : Fin n → Exclusion)
    (outside : y ∉ possibleNeighbors n E x why) : ruledOut n E x y (why y) = true := by
  cases checked : ruledOut n E x y (why y) with
  | false => exact False.elim (outside (Finset.mem_filter.mpr ⟨Finset.mem_univ y,checked⟩))
  | true => rfl

theorem omitted_neighbor_forces_cycle {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : (possibleNeighbors n E x why).card + (bound - n) < required x.val) : Dyadic G := by
  apply degree_shortage (bad := Dyadic G) G (labelEmbedding p) x (possibleNeighbors n E x why)
    (placement_degree G floor ordinary p x.val x.isLt) cap _ (by simpa only [Fintype.card_fin] using short)
  intro y outside edge
  have test := ruledOut_of_omitted E x y why outside
  exact exclusion_sound G p x y atA atB near independent (why y) test edge

theorem forced_named_placement {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x y : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : ((possibleNeighbors n E x why).erase y).card + (bound - n) < required x.val)
    (noCycle : ¬ Dyadic G) : Placement G a b xs n ((x.val,y.val)::E) := by
  have forced : G.Adj (labelEmbedding p x) (labelEmbedding p y) := by
    apply forced_neighbor (bad := Dyadic G) G (labelEmbedding p) x y (possibleNeighbors n E x why)
      (placement_degree G floor ordinary p x.val x.isLt) cap _ (by simpa only [Fintype.card_fin] using short) noCycle
    intro z outside edge
    exact exclusion_sound G p x z atA atB near independent (why z) (ruledOut_of_omitted E x z why outside) edge
  refine ⟨p.size,p.distinct,p.pair,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | old
  · exact ⟨x.isLt,y.isLt,forced⟩
  · exact p.edges_hold e old

/-- Branch only on the admissible missing named edges at a vertex whose
known neighbors and all unnamed vertices cannot meet its degree floor. -/
theorem exhaust_named_neighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : (patternGraph n E).degree x + (bound - n) < required x.val)
    (branch : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
      Placement G a b xs n ((x.val,y.val)::E) → Dyadic G) : Dyadic G := by
  let F := patternGraph n E
  apply degree_shortage (bad := Dyadic G) G (labelEmbedding p) x (F.neighborFinset x)
    (placement_degree G floor ordinary p x.val x.isLt) cap _
    (by simpa only [Fintype.card_fin, card_neighborFinset_eq_degree, F] using short)
  intro y outside edge
  by_cases permitted : y ∈ possibleNeighbors n E x why
  · apply branch y permitted (fun link => outside ((F.mem_neighborFinset _ _).mpr link))
    refine ⟨p.size,p.distinct,p.pair,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · exact ⟨x.isLt,y.isLt,edge⟩
    · exact p.edges_hold e old
  · exact exclusion_sound G p x y atA atB near independent (why y) (ruledOut_of_omitted E x y why permitted) edge

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

structure ForcedEdge (n : ℕ) where
  first : Fin n
  last : Fin n
  why : Fin n → Exclusion

inductive CapacityLeaf (n : ℕ) where
  | shortage (vertex : Fin n) (why : Fin n → Exclusion)
  | deletion (cutMask markMask : ℕ)
  | high (x y : Fin n)
  | ring (x y : Fin n) (path : List ℕ)

def stepOK (n bound : ℕ) (E : EdgeList) (step : ForcedEdge n) : Bool :=
  decide (((possibleNeighbors n E step.first step.why).erase step.last).card + (bound - n) < required step.first.val)

def leafOK (n bound : ℕ) (E : EdgeList) : CapacityLeaf n → Bool
  | .shortage v why => decide ((possibleNeighbors n E v why).card + (bound - n) < required v.val)
  | .deletion cut marked => deletionOK n E cut marked
  | .high x y => highEdgeOK n E x.val y.val
  | .ring x y path => closed n E x.val y.val path

def propagationOK (n bound : ℕ) (E : EdgeList) (steps : List (ForcedEdge n)) (last : CapacityLeaf n) : Bool :=
  match steps with
  | [] => leafOK n bound E last
  | first :: tail =>
    stepOK n bound E first &&
      propagationOK n bound ((first.first.val,first.last.val)::E) tail last

/-- Each forced edge holds in every cycle-free completion of the same named graph.
The final witness covers all remaining completions, including smaller ambient orders. -/
theorem propagation_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (steps : List (ForcedEdge n)) (last : CapacityLeaf n) (ok : propagationOK n bound E steps last = true) :
    Dyadic G := by
  by_contra noCycle
  induction steps generalizing E with
  | nil =>
    change leafOK n bound E last = true at ok
    cases last with
    | shortage x why =>
      exact noCycle (omitted_neighbor_forces_cycle G p x floor ordinary atA atB near independent cap why
        (of_decide_eq_true ok))
    | deletion cut marked =>
      exact noCycle (deletionOK_sound G p floor ordinary atA atB near independent smaller ok)
    | high x y => exact highEdgeOK_impossible G p independent ok
    | ring x y path => exact noCycle (closed_sound p path ok)
  | cons first tail ih =>
    obtain ⟨forced, rest⟩ := Bool.and_eq_true_iff.mp ok
    have expanded := forced_named_placement G p first.first first.last floor ordinary atA atB near independent
      cap first.why (of_decide_eq_true forced) noCycle
    exact ih expanded rest

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

/-- If every possible named neighbor still falls short of the vertex's
degree, some neighbor must receive a fresh name. -/
theorem force_fresh_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (few : (possibleNeighbors n E x why).card < required x.val)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((x.val,n)::E) → Dyadic G) : Dyadic G := by
  classical
  by_contra none
  let permitted := possibleNeighbors n E x why
  let seen := permitted.toList.map Fin.val
  apply resolve_row G floor ordinary cap p x.isLt seen (by simpa [seen,permitted] using few)
  · intro j inside _ unused additional
    let y : Fin n := ⟨j,inside⟩
    have outside : y ∉ permitted := by
      intro allowed
      apply unused
      exact List.mem_map.mpr ⟨y, by simpa using allowed, rfl⟩
    have edge := (additional.edges_hold (x.val,j) (by simp)).2.2
    exact none (exclusion_sound G p x y atA atB near independent (why y)
      (ruledOut_of_omitted E x y why outside) edge)
  · intro room ys additional
    exact none (fresh room ys additional)

/-- A general deficient vertex branches over admissible named neighbors
and one genuinely fresh neighbor, regardless of the ambient order. -/
theorem cover_neighbor_cases {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (few : (patternGraph n E).degree x < required x.val)
    (existing : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
      Placement G a b xs n ((x.val,y.val)::E) → Dyadic G)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((x.val,n)::E) → Dyadic G) : Dyadic G := by
  classical
  by_contra none
  let F := patternGraph n E
  let seen := (F.neighborFinset x).toList.map Fin.val
  apply resolve_row G floor ordinary cap p x.isLt seen (by simpa [seen,F] using few)
  · intro j inside _ unused additional
    let y : Fin n := ⟨j,inside⟩
    by_cases permitted : y ∈ possibleNeighbors n E x why
    · have missing : ¬ F.Adj x y := by
        intro adj
        apply unused
        exact List.mem_map.mpr ⟨y, by simpa using (F.mem_neighborFinset x y).mpr adj, rfl⟩
      exact none (existing y permitted missing additional)
    · have edge := (additional.edges_hold (x.val,j) (by simp)).2.2
      exact none (exclusion_sound G p x y atA atB near independent (why y)
        (ruledOut_of_omitted E x y why permitted) edge)
  · intro room ys additional
    exact none (fresh room ys additional)

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

/-- Local instructions may grow the list of named vertices by one.
Every possible fresh vertex shares the same child, through the placement
predicate's quantification over all names of that extended list. -/
inductive GrowthNode (n : ℕ) where
  | invalid
  | terminal (leaf : CapacityLeaf n)
  | known (step : ForcedEdge n) (child : ℕ)
  | grow (x : Fin n) (why : Fin n → Exclusion) (child : ℕ)
  | named (x : Fin n) (why : Fin n → Exclusion) (child : Fin n → ℕ)
  | branch (x : Fin n) (why : Fin n → Exclusion) (child : Fin n → ℕ) (fresh : ℕ)

def growthOK (bound : ℕ) (db : ∀ n, EdgeList → ℕ → GrowthNode n) :
    ℕ → (n : ℕ) → ℕ → EdgeList → Bool
  | 0,_,_,_ => false
  | fuel+1,n,idx,E =>
    match db n E idx with
    | .invalid => false
    | .terminal leaf => leafOK n bound E leaf
    | .known step child =>
        stepOK n bound E step &&
          growthOK bound db fuel n child ((step.first.val,step.last.val)::E)
    | .grow x why child =>
        decide ((possibleNeighbors n E x why).card < required x.val) &&
          growthOK bound db fuel (n+1) child ((x.val,n)::E)
    | .named x why child =>
        decide ((patternGraph n E).degree x + (bound - n) < required x.val) &&
          decide (∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
            growthOK bound db fuel n (child y) ((x.val,y.val)::E) = true)
    | .branch x why child fresh =>
        decide ((patternGraph n E).degree x < required x.val) &&
          (decide (∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
            growthOK bound db fuel n (child y) ((x.val,y.val)::E) = true) &&
           decide (n < bound → growthOK bound db fuel (n+1) fresh ((x.val,n)::E) = true))

theorem growth_tree_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (db : ∀ k, EdgeList → ℕ → GrowthNode k) (fuel idx : ℕ)
    (ok : growthOK bound db fuel n idx E = true) : Dyadic G := by
  induction fuel generalizing n xs idx E with
  | zero => simp only [growthOK,Bool.false_eq_true] at ok
  | succ fuel ih =>
    cases item : db n E idx with
    | invalid => simp only [growthOK,item,Bool.false_eq_true] at ok
    | terminal leaf =>
      have term : leafOK n bound E leaf = true := by simpa only [growthOK,item] using ok
      exact propagation_sound G p floor ordinary atA atB near independent cap smaller [] leaf term
    | known step child =>
      rw [growthOK,item] at ok
      obtain ⟨needed,checked⟩ := Bool.and_eq_true_iff.mp ok
      by_contra noCycle
      have extended := forced_named_placement G p step.first step.last floor ordinary atA atB near independent
        cap step.why (of_decide_eq_true needed) noCycle
      exact noCycle (ih (p := extended) (idx := child) checked)
    | grow x why child =>
      rw [growthOK,item] at ok
      obtain ⟨few,checked⟩ := Bool.and_eq_true_iff.mp ok
      apply force_fresh_neighbor G p x floor ordinary atA atB near independent cap why (of_decide_eq_true few)
      intro _ ys extended
      exact ih (p := extended) (idx := child) checked
    | named x why child =>
      rw [growthOK,item] at ok
      obtain ⟨few,checked⟩ := Bool.and_eq_true_iff.mp ok
      have every : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
          growthOK bound db fuel n (child y) ((x.val,y.val)::E) = true := of_decide_eq_true checked
      apply exhaust_named_neighbors G p x floor ordinary atA atB near independent cap why (of_decide_eq_true few)
      intro y possible missing extended
      exact ih (p := extended) (idx := child y) (every y possible missing)
    | branch x why child fresh =>
      rw [growthOK,item] at ok
      obtain ⟨few,both⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨oldOK,freshOK⟩ := Bool.and_eq_true_iff.mp both
      have every : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
          growthOK bound db fuel n (child y) ((x.val,y.val)::E) = true := of_decide_eq_true oldOK
      have grow : n < bound → growthOK bound db fuel (n+1) fresh ((x.val,n)::E) = true := of_decide_eq_true freshOK
      apply cover_neighbor_cases G p x floor ordinary atA atB near independent cap why (of_decide_eq_true few)
      · intro y possible missing extended
        exact ih (p := extended) (idx := child y) (every y possible missing)
      · intro room ys extended
        exact ih (p := extended) (idx := fresh) (grow room)

end W402.EdgeMinimal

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

namespace W402.EdgeMinimal

open SimpleGraph

/-- Produce candidate exclusions from the current named edge list. The generic
checker separately validates every saturation or cycle certificate it uses. -/
def automaticReasons (n : ℕ) (E : EdgeList) (x : Fin n) : Fin n → Exclusion :=
  let graph := E.foldl (fun graph e =>
    let a := max e.1 e.2
    let b := min e.1 e.2
    graph ||| (1 <<< (a*(a-1)/2+b))) 0
  let matrix := W402.BitTriangle.adjacency graph n
  let row := fun v => (matrix >>> (22*v)) &&& 2097151
  let degree := fun v => (W402.BitTriangle.vertices 21 (row v)).length
  let candidates := W402.BitTriangle.cache matrix x.val (if n < 16 then 6 else 14)
  fun y =>
    if x = y then .loop
    else if (row x.val).testBit y.val then .possible
    else if decide (y.val < 2 ∧ 2 ≤ degree y.val) ||
        (decide (3 ≤ degree y.val) && (W402.BitTriangle.vertices 21 (row y.val)).any
          (fun z => decide (z < 2 ∨ 4 ≤ degree z))) then .saturated
    else match W402.BitParallelReach.search candidates x.val y.val 2 with
      | some path => .ring path
      | none => match W402.BitParallelReach.search candidates x.val y.val 6 with
        | some path => .ring path
        | none =>
          if n < 16 then .possible else
            match W402.BitParallelReach.search candidates x.val y.val 14 with
            | some path => .ring path
            | none => .possible

end W402.EdgeMinimal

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

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

def enhancedMaskedRow (extra : ℕ → ℕ → ℕ → EdgeList → Bool) (db : ℕ → SearchRow)
    (masks : ℕ → ℕ) (witness : ℕ → ℕ → LocalWitness) (distance bound idx : ℕ) : Bool :=
  let row := db idx
  rowSatisfied row bound fun j k =>
    extra idx j k ((row.pivot,j)::row.edges) ||
      (localWith distance k (augmentedMask row.order (masks idx) row.pivot j) (witness idx j) ||
       maskedAction db masks idx row.order k (masks idx) row.pivot j (row.action j))

theorem enhancedMaskedRow_sound (extra : ℕ → ℕ → ℕ → EdgeList → Bool) (db : ℕ → SearchRow)
    (masks : ℕ → ℕ) (witness : ℕ → ℕ → LocalWitness)
    (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (distance bound idx : ℕ) (checked : enhancedMaskedRow extra db masks witness distance bound idx = true) :
    guardedRowValid db (fun i j k E => extra i j k E || localOK distance k E (witness i j)) bound idx = true := by
  change rowSatisfied (db idx) bound (fun j k =>
    (extra idx j k (((db idx).pivot,j)::(db idx).edges) ||
     localOK distance k (((db idx).pivot,j)::(db idx).edges) (witness idx j)) ||
      actionValid db idx k (((db idx).pivot,j)::(db idx).edges) ((db idx).action j)) = true
  dsimp only [enhancedMaskedRow] at checked
  refine rowSatisfied_mono _ _ ?_ checked
  intro j k
  rw [encoded idx]
  simp only [Bool.or_eq_true]
  rintro (added | (localTest | actionTest))
  · exact Or.inl (Or.inl added)
  · exact Or.inl (Or.inr (by simpa only [augmentedMask_edges,localWith_edges] using localTest))
  · exact Or.inr (maskedAction_sound db masks encoded _ _ _ _ _ _ _ actionTest)

def enhancedPairedBranch (extra : ℕ → ℕ → ℕ → EdgeList → Bool) (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance idx current parent pivot neighbor order : ℕ) (entry : Outcome × LocalWitness) : Bool :=
  extra idx neighbor order ((pivot,neighbor)::(db idx).edges) ||
    pairedBranch db masks distance idx current parent pivot neighbor order entry

def enhancedPairedRow (extra : ℕ → ℕ → ℕ → EdgeList → Bool) (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness)) : Bool :=
  let row := db idx
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
  decide (row.order+(if row.order < bound then 1 else 0) ≤ entries.length) &&
  indexedAll (fun j entry =>
    if j < row.order then
      decide (j = row.pivot ∨ j ∈ row.seen) ||
        enhancedPairedBranch extra db masks distance idx row.order (masks idx) row.pivot j row.order entry
    else if j = row.order then
      enhancedPairedBranch extra db masks distance idx row.order (masks idx) row.pivot j (row.order+1) entry
    else true) 0 entries

theorem enhancedPairedRow_sound (extra : ℕ → ℕ → ℕ → EdgeList → Bool) (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (witness : ℕ → ℕ → LocalWitness) (distance bound idx : ℕ)
    (entries : List (Outcome × LocalWitness))
    (outcomes : (db idx).outcomes = entries.map Prod.fst)
    (witnesses : ∀ j, witness idx j = ((entries.map Prod.snd)[j]?).getD (.ordinary .none))
    (checked : enhancedPairedRow extra db masks distance bound idx entries = true) :
    enhancedMaskedRow extra db masks witness distance bound idx = true := by
  have components {j : ℕ} {entry : Outcome × LocalWitness}
      (atIndex : entries[j]? = some entry) :
      witness idx j = entry.2 ∧ (db idx).action j = entry.1 := by
    constructor
    · rw [witnesses j]
      simp only [List.getElem?_map,atIndex,Option.map_some,Option.getD_some]
    · simp only [SearchRow.action,outcomes,List.getElem?_map,atIndex,
        Option.map_some,Option.getD_some]
  simp only [enhancedPairedRow,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨shape,count⟩,verified⟩ := checked
  simp only [enhancedMaskedRow,rowSatisfied,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨shape,?_⟩,?_⟩
  · intro j member
    have old : j < (db idx).order := List.mem_range.mp member
    have inside : j < entries.length := by omega
    have atIndex : entries[j]? = some entries[j] :=
      List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
    have branch := indexedAll_get _ _ _ verified atIndex
    have equalities := components atIndex
    simpa only [Nat.zero_add,if_pos old,enhancedPairedBranch,pairedBranch,equalities.1,equalities.2] using branch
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
      simpa only [Nat.zero_add,if_neg (Nat.lt_irrefl _),if_pos rfl,if_pos True.intro,enhancedPairedBranch,pairedBranch,
        equalities.1,equalities.2,Bool.or_eq_true] using branch

end Erdos64BoundedCycles

namespace W402.EdgeMinimal

/-- Find a branch in the increasing list of labels present in a 22-bit mask. -/
def growthChild (data label : ℕ) : ℕ :=
  let mask := (data >>> 5) &&& 4194303
  if mask.testBit label then
    let before := (W402.BitTriangle.vertices 22 (mask &&& ((1 <<< label) - 1))).length
    (data >>> (27 + 20*before)) &&& 1048575
  else 0

/-- The theorem checker validates every inferred edge after decoding its labels.
The zero address is reserved for absent lookup entries. -/
def decodeGrowth (bank : ℕ → ℕ) (n : ℕ) (E : EdgeList) (i : ℕ) : GrowthNode n :=
  if i = 0 then .invalid else
    let word := bank i
    let tag := word % 8
    let data := word / 8
    if tag = 1 then .terminal (.deletion (data &&& 2097151) ((data >>> 21) &&& 2097151))
    else
      let x := data % 32
      let y := (data / 32) % 32
      if hx : x < n then
        let v : Fin n := ⟨x,hx⟩
        let why := automaticReasons n E v
        if tag = 0 then
          if hy : y < n then .terminal (.high v ⟨y,hy⟩) else .invalid
        else if tag = 2 then .terminal (.shortage v why)
        else if tag = 3 then
          if hy : y < n then .known ⟨v,⟨y,hy⟩,why⟩ (data >>> 10) else .invalid
        else if tag = 4 then .grow v why (data >>> 5)
        else if tag = 5 then .named v why (fun w => growthChild data w.val)
        else if tag = 6 then .branch v why (fun w => growthChild data w.val) (growthChild data n)
        else .invalid
      else .invalid

end W402.EdgeMinimal

namespace Erdos64BoundedCycles

open SimpleGraph

def growthGuard (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel bound i j k : ℕ) (E : EdgeList) : Bool :=
  W402.EdgeMinimal.growthOK bound (W402.EdgeMinimal.decodeGrowth bank) fuel k (program i j) E

theorem growthGuard_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k bound i j : ℕ} {E : EdgeList} (p : Placement G a b xs k E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (ok : growthGuard program bank fuel bound i j k E = true) : Dyadic G := by
  let q : W402.Placement G a b xs k E := ⟨p.size,p.distinct,p.pair,p.edges_hold⟩
  exact W402.EdgeMinimal.growth_tree_sound G q floor ordinary atA atB near independent cap smaller
    (W402.EdgeMinimal.decodeGrowth bank) fuel (program i j) ok

theorem growth_search_conclude {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => growthGuard program bank fuel bound row j k E || localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  rcases Bool.or_eq_true_iff.mp pass with removed | pass
  · exact none (growthGuard_sound G state floor ordinary atA atB near independent cap smaller program bank fuel removed)
  · cases thing : advice i j with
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

end W402.Distance10

namespace W402.Distance11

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

end W402.Distance11

namespace W402.Distance12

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

end W402.Distance12

namespace W402.Distance13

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

namespace Erdos64BoundedCycles.GrowthDistance6

open SimpleGraph

private def blockLengthData : ℕ := 0x8af22dfb799c000194c85f4ebc9c7224a3492ea2621f114aa3ec800045b18ee92369629d0e96c4b23067e4a9cea890000ae6c2c102c13db1cca674ab5db7117eb30b120001289966b45b6871d37158c4672bd28f470dae400021684ca6eaa27d422d8b9028c412d290c72b4800075569bc972c2ed14623197c9e9172b08744e9000064758a8f48b272ec5ad36a205424c0f95b25200017a72afa51a2fe74459c704743c17aaf66a6a4000000041b94169daa54faf1d47afbe4b28cd4f400005a905230e288dcea41172312a293830c829694a192631f0351eaaec186316a309c2a3946611f140001fa5775be6317d9d3a0f6eb4ac7592868b40640007131d2031299b2a245160f28561214de2a19480006368d36936b27e22d99344f86d247b59528c9000000010b19d6fd6edac56b269ed06f0af112ed000014c8b7d3121a364d198b4530c1ad1249268d240001d1744f3330d2ae12cab540ef9f32ca8796d4800058312aa6c40b3c4ace11a5cb2d5b2332ca95900000001f4fd2a7f92f726c3410edd4e5ac26cb90000000032539a8f9f07d7d64bdff60c870e4f96e000048914a35c38188e5864a216ae5c2d8b44e2ac800024a0d9ae86b59a889876c1213706b668ab05937927131402a1663808c688ec1f0e86227e520a540000dea53638ca2604cc7582403b2087a7735b32400025d4f1a3119caa84452bc5a331722d067e554800038e13af7749c189e66434d0962c639c994b49000089593f8fd197f4609aa6752ddd0853da5ce9200000000ccb9af64c5696de5cdeb5c90ecd9b1da00003c0767743b48af0972420baa85028d6a853bc800010090fc703f0cc7cb49b1e4e27d2b14ca04e90000938244772472e9a13c462094cd8360b86d39200021a9b2f1fcec5537965a26b1621d0cd04641a400020886522d495947a48968465b352e8d45a67c800000007f383b372f67cfd24f2b97da1c414673800000001bd735d1b3b5aa49cb498ae931ba7ddad166510983b5044256b359a4155051dc818a0a815280003151450729d48649669d5066089968ca9b2d4800064914b09185b04706e390d4de6f632452b12900006c3897518925b8d476364b9fce8a035dfba320002d68b7f1a8bc7c961546c6a5fb095ca16d4da40001fa22f48713538ea5fbc91a8d4e9d0663639c80000000e1315c5f79737acf243b366a6ec64da1800008b6c15e26ec8817560a04cab4fa673b1f867200006cac971fce27d40964a04e28ae98b6f128ee40001e1684824964e4360b86d41054b980fe7225c8000399458e6b1621d20dc4c440902d1d14a26c2900000000f522b446b6e17cd4b58afe707a6e5ecf000000001d54cae5f80711d19dd48dd80a49c9d4a0000124864a2d98d1a5f61b6e3c9545330e8471148000000025b896b83c65823191672c98624b877080000000076d0c27ae2a6d5213eb2524e765248b9000012f00369a8ca6db5d928e472bd18483e3931e40003d21c7d159e0aead4834850482f91888960fc80000000222823367297f7575d61632a4a506c7f8000000016aaec9026664faeb808f3528cc98d2e5000000000f115211ea23be0c4f66d3915c1f2960a000000000b8cadd93be11c3012263b1ca044951d4000000007150a5d8353e23323e8baf9a323c465e8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (163*i)) &&& 11692013098647223345629478661730264157247460343807

private def blockStartData : ℕ := 0x875621b728449a03207e085ec1d78159d6cd737f5c07c6e1cdb11e68b69946e626217b2a5cbe16b43583895558535e147c04ef612d0b48a5119e6447bd05763e824f3ca3a628e2d1369f0d18d3264cc3322e830aa7528810991823dfc84461e8a873071a50060ac16790515112bd845be0f6e836db0c6c026db07d14197b049c40b84018a80000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (18*i)) &&& 262143

private def blockData : ℕ := 0xd43e42721bc5c60006a1f9bc9e3e30006e3721be37e1bac003513a2721790dc530054cc006e27001428800e27e1b8c00dc5e8bd13a7402b0dd85e99803717a2f000626c00a2761b9601a42f21780c02a27a17d0dcb01a42fc5e8bcf40561bb0bcb0351b9a0a8dd1bd60b43772860077f803840a93c1a43721b90dd4e440085202000102c0441bb820077e802a7220042f8052f86a370000812028dd1b800042701a85506ee50c00efb00400021740278d21b90dc86ea7220042501000080e0308a9da2004a60641bb820077c802a7220042d805b3418f09000a1821037a531786fa0df45b06e3818f048005518454ed10024f03aa80001278100000a5824ab1c35063c12001598454ed100253a0000253a386afa108a9da2004960774000092c08000051c10e1a5ea3350000566139454e7a200567486e63746e30de0986ae964821153b440091c0e8000091c086193ee821153b4400914080000914088aaac54d408454ed100252d0000252000014e100000a48e3a9ee821153b4400904080000904082993eb4158454ed10025e0800009782ca4ab14750000005261153b440094b4000094800005084000029238e8fba108a9da2004a5a00004a750b923eb4086fae1ba376b0a643c2c58288a3923a012d0422a76880129000012904727d6831e120014211298a1295466a0000acc2728a9cf4400aceca708a9cf4400ace375391002138df1b80004240000293c3756838e53ba30dc926a9e51ba264312b6ff78a4b0dd86fa4895ed1c0c86256eede27218f26524eca309a9cf4400acc2450000acca708a9cf4400acef0dd4e440084f0df86e0001090c73a2927633a0000a4c2728a9de880149dc6ea7220043e071be37000087c0b2f0dc96029653a8ce800029309ca2a77a200524000029329c22a77a2005271ba9c88010e81c6f8dc00021d0200001421e1b80000531a0a594eee8c37249aa7946e8990c4adbfde292c37d244af68e064312b776f1390934b292509140002b3b8dd4e440084e37c6e00010900000a4b83700000a4860c9a594b3b28c26a77a2005261250000a4ca708a9de880149de1ba9c880109e1bf0dc00021212ce8a496ca309a9de880149849400029329c22a77a200527586e61bb0dc08053ad21b90dc86e483770400ec70054e440082900b1b28d8cb00004d85971bb1be3700008440f2f0dd03a736d3632c000132100001321d71bb1be37000084800009d0b8371d39b6a32300005677586ea7220042586ec376d8370c9a736248c8c000159dd000005246264d39b13b3a30dc8553da3744c86256bfde272c3761bb6c1b853c19b12ddc6ec6f8dc000213ae0dc74f266c49ba61b924d53ca3744c86256dfef14961bb0dcb06e14f266c4b4d61b986ec37b06e14e806c49a689900009c9b16d5d4e806d4b686e8dd1bf8a506ee50c00eb3004a814d9541a20dc41b883753910021a0a41bb8200758802a722004098059954361153b4400908222e375391002160e37c6e00010b0786ea2a4d9546c22a7688012e1000025c38dd4e440084838df1b8000424125706e000048c13a465d3611538d100293ac37539100203402c3761b8000129000080d00ab60dc29197529b00002b3a214538d100292a08000526800401496ce0d23293a6e80001291ac5a4652725b08a9cd100273ac3730dd86eb06e148ca8049ba213539a2004e532000139d6c5b575232a05200000a4884d4e6880139d4c80004e400002931a36d5d48ca81ceb0a3728c87c17fbc3a7c013ca3728c86417fbc3a7c010f06cba3461b90aa7b46e8990c4ad7fbc4e586ec3700004276c1b854c1b29269c37539100218f0df86e00010c5329d68d6e81969194e893508a9cd10027308a9cd10027308b14f73d4009c826d776d48ca754b486e43721b841bb820074a802a722004370153a0a83486e43721bdc2a41bb8200749802a72200435017868241243686e00008d40d0de86e70aa0dc6e589474c8c8660270d048248de584580004cc131786fc37e1b9c1bd8a7470d0482c9a2ba800009d0920080243024ac8a386824164000005240000288b1e120014900001392401004a40000298c6851c34120d2d1b0ae5d0c243e4a3fffe42b013400004e49004012945451c34120d2195cba09b251dbaf214808b2b86f1364a3eebc7c300ade570da61219251fffe3e180490040129d8a6a3868241a5a0ae53653183a14014802009582f6d39a42230000acec6704b1f2f9200a4919c132f0200a4ce00004e633825af2c8c867d9b052497d0b69c2746146e5190f92ff787408027946e5190c92ff7874080222914d0c378924553da3740c86257ffde272c3761b800009ced8370bda4d6eac28dc643e0bede1d27946e321905f6f0e90d06a68960dea5c04e38ef46525251bdaa5c0c2431c71ffeca4a46a5c04e38a746524900401292deee0f425837a970138e3bd19494946f6a9703090c71c7ffb29291a970138e29d1949d2401004a4fa177064e8c3730dd86edb06e2620f4d35128673a534000013931e240027200002721ef4eb4063c1200159081beee837d181b8685e9d12d1b0ae5ccc243e4a3fffe42468f5075a68c28dca321f25fef0e93ca3728c86497fbc3a4f4875a68d1b0ae590c243d2a3fffe40d01195cb209a951dbaf20680b46f2b9643090c4a8ffff903404548d946c22c000273ac37539100212c3761b8000094d8370a3a23624d386fc37e1bb83726c4fa3508b00009cee90df86ea0dc6572c826a5476ebc84e983762a4a3362764d422c0002720000272000027243763c48004e786ea0dc6572c826a5476ebc84800009c983757149466c4f49af2990c0b160a48c7824002b210370000139df06e32ee2928cd89f9d0c7890009c840df4e06ed03734946a66c4f49bc37e1bf0dce0df456caa1a4ac3753910021d02c3761b8000236098b60dc4b49b2923449000094b64010048416fa39c969365a4d15ca6ca630749e725a4d95934dd000004a596f6725a4d96968573611183a4b2d26f6cac8d340cb53472d26f6cbc9a000009c98f12001390b7953472d26f6ca226f58f120013968837de1bd0df5ec2400f961ba567de54d1cb49bdb298b7ac20df786f4376bd84801f2c3759f7953472d26f6eacaa3a1a196936527646e80dd47452d26ca4fc9a0000272346bda298933a27e400000525a20dd8f0480056786f4370000253a60de0b42f68a624ce89c475c5d141970d00004541000046c163d200115042e3431e240027421037d69741b88a3037152a68d6800004e7582c2a740000029200000a4b1e1200149000009c8000052682c2a774068c54a9e9a6d8f480046441beb837a1b800004e5ec2400f9306ef36952a64b4d800023220ddc1ba83731e2400272f0400f9306ec56952b4a6cb5b000046441bb837a1bb4c1bbd54a3e9ad8000233a20ddc1bd0dc000027260dd5c54a392d0c7890009cb42a4a74dd0b0ea1a0206fbba0df4606e21d46ea4851b1aa5c4c243e0e3ffff929106e92146c6a9713090f838ffffe4a52428d8d52e26121f071ffffc94b837060ddcf43e9ab2a86f1360e3eebc7cade550da61219071fffe3e458550dd63c9000948837d706e183770aa349230657a9711360e3ffd7929081b9241954b889b071f6ebc94e8374906552e226c1c7dbaf252303714d0ba6d0dde1686f43772860070f80299504e8c190690dc86e43791400020d0220ddc1003874014d868265413a30e43486e43721b800022e080004160445906ee0801c3600acc4b434132a09d18188d8cb00004d85971b800022a0e37c6ee1bd2c0a9e625a1a099504e8c144d8cb00004e400004e55c6e000089838df1b9c1b800009c95b53cc4b434132a09d183886eb1e09000ac800009c928c040129d9364db53cc4b434132a09d1848ee8c28dca321f05fef0e93ca3728c86417fbc3a45b6a7989686838265413a30910000014963c12001598cf00004e5ba4be75b53cc4b4341c132a09d1858e8c28dc643e2bede1d27946e321915f6f0e90f4f312d270d04ca827460e26c658000273bc37000046786fc372a798968682654130313771b8000238e37c6ee1ba0a625a1a09959104e8c14468000129dc6e00008ce37c6e706e2a4989686826564413a3071346e8000129358d6d49312d0d04cac882746122d106e20dc41b80004141e5906eb04cba1bab86f8df1b9c1b92a96938265646b74000094910100464cd492d2704cb49a0000139000013963c48004e4000094910100464d492d2704cb4b4c28dc643e2bede1d27946e321915f6f0e91a5a099491ad6866969382653aa46800009498f240025200004a46aa969382653ae4d70df1be37383728265642435ba0cd04cac848d0000129000025263c9000948d5504cac8c9a20dc41b8837b1520deb328371b80004241c6f8ddc373160a199b434971b800041c1c6f8dce0dc00011105433368d3400004a432d243331268000027263c48004e400009485bcbba48666a46ce980000aceb1e09000ac828f9d7977490ccdce9851b8c87c17dbc3a4f28dc64320bede1d22c341b31235ad0cb530d06ccc9a000013931e240027200002722d4c341b3326f58f12001397946e321905f6f0e9d106fb8de86faf612007c98374acfa9868366a75c37e1bf0dd43331d121ad032c3331d123400004a4c792001290b530ccc74c9bc37c6f8dce0dd60dd5941960d4340001144000112131e90008a22cc49c1923431e24002721037ddf06fa3037153312706c9aa858783d0d01037ddf06fa3037131270f06c8d6146e321f05f6f0e96013ca37190c82fb7874b008b0d07a1bba0cb31270d06c8d000025200004a58f240025216aa624e1a0e93650546e8de86f4374b94b003a2804e8156f03486e4370000f8c0441b88374b920074300a9d1001e6c02b7c1a0001f080a3746f50aa0dd41ba5ca5801d04020001e640278690dc86ef829dc4008cc080007be0320de41ba5c90039f8054e8800f2e016c68040de96c5e1be837085b06e39a01037634a642419b04e41634a642419b04d8786fa0dc00004fc1b06e360ad8c1f2538f8801545f1140005518c9f0538f8801545521be3746ec694c8483360990800009b82c376963d86a748c1f2531ae29909ffbb0566747c58d29909d59b0566748c9f0531ae29909ffbb056674634a6427066c15921be3746ec694c84833609c800009cb0dd878f6f604c2450000acb4a744007cb0dd86fa0001f360dec1b863d83a92db3e0a771002338df1b8000233c37e1becc31ec1edd59d0081bb86fa0dd45b06e2a6a6c24a0001497ca30539f100293a43725c6e8dc00002742c37795a29ea1250000a4be51829cf88014900000a4c64f829cf88014921b80000531c6e8dc000026c2c37a15a29eebe25000149d21bee3746e000013961b95a4229921f114000565aa744007cb0df40003e6c1bd8370cab48453676307c94e7c400a4be250001498c9f0539f100293a437c6e8dcc37568b4a64a1228000565f28c14e3e2005676307d14e7c400a48fa140005247fcab45a536740206ee1be837b06e28ea6c60f929cf8801497c4a000293193e0a73e2005274206fc37d06e5688fa42450000acbe51829c7c400acec60fa29cf8801491f428000a4e9f195688e4ec2540002642f9460a77c40099092be0a771002220e37c6e00008882e0df86fcaf252a6c254000278be51829df100278800009e3193e0a77c4009e2f829dc4008f0e37c6e00008f09c0ddc1b800009c8db14ea307c94e3e200565f114000566327c14e3e20056754e8800f961bb0dc00004d840003e4326d8a49212634a6424a66c15931a5321203360ac886f8dd1beb0dda326d9b0a59dd14e8800f961bb0df40003e44194e9af8940005275f053b880119c6f8dc000119381bb837000013915d065248d7c45000159690df1ba37d61bb464d74194b3b183e4a77c4009cbe2a000273193e0a77c4009cebe0a77100233c37e1b80002320e8a74d21b90dc0003da0641bc8374b920070d00a9d1001f280b20a868081bd2b8ae0df41bf8b60dc65a490491a0206ec694c84866c125058d299090cd824c2e0df41b800012d06c1b8d3cf4b4920d26ab08980005277486fc37a1bb1a5321219b04a4000094b0dda5694f3d2d2483ca53634a64270cd829329c22c694c84f99b052653634a64270cd829329b1a53213866c14921bf0de86ec694c84866c1290000252c3761da4f6ea538458d29909f3360a4ca6c694c84e19b052653634a64270cd8292437e1bd0dd8d299090cd825200004a586ec3b4a59e24844c000292000014900000a490df786f437634a6424336094800012961b965e55a52cf53a0206e706fa0dcc5b06e54d46c22c000273a437d786f4370000122161bbd5129e9b08b00009c800009ce90dc00004e786f437000012961b95bd12992361118000567410370000139f06e50372b7a253276116000139dd21bf0de86e61baa25a5324d010373837d06f60dca3a8d84580004e741037f06e50375448fa6a1130000a4ec26c00027234ff6f448e4908980005240000293b09b00009c800000a49f472ade891e9d847000094eea9d1001f2c3761baa0a54690960001292440004a75fa70a74d00b47453a34342a83a2924d94f0000293b08980005274437706f437d306ed175507452c929b1a53213866c149634a64240cd829308b1a53212666c149634a64240cd829221bb837a1bb1a53212066c149306ec375507452cea9d1001f902c3761ba42e42d837b06e1950740d085c6f8df86fc370000f38153736c6541641a00010f071be3753910021e0b837706e0001f270d06e6d8ca83c868106f8dd1bd2a8ac3769cb49c341b9b632a0988d0106f8dd1bb1a5321219b048c1634a64243360930b0dd894b2d270d06e6d8ca82a2680837571ba3700002520000484161b9dc52cb49c341b9b632a0b88020dc00002938dd1bb1a5321219b04b858d299090cd8252c373b8a596938683736c654171dd844c000293b20dd8d299090cd8253e0dd41be8c0dc2e2965a4e1a0dcdb19569064529b1a53213866c14994e11634a6427ccd829329b1a53213866c149906e00004a7c1ba83700000a48c0dc32b0ee2965a4e1a0dcdb19569074740837c6e8dd8d299090cd8244261bb1cb49c341b9b632a5a0a88d0106fb8dd1b9534b49c341b9b632a5a0b89b08b00009cec8377837506fa303714d2d270d06e6d8cab49683226e94e08801393485a696938683736c655a4b4129b134040dfc1ba83752d270d06e6d8ca8e82a234041be3746e61b9552c9c1bbb62398089a020df1ba376b0dcae2964e0dddb11cc0c53a600002b3b088c0002b3b20dde0dd41b8c0dc32ee2964e0dddb11cc14771be37706ee0dc0003e5bbb63318320dd46e8dd41ba8374b94b003ba040003e541bbb63318521a688a000232cd2506eed8cc61c8d46e8dc9541ba8376a3a30d03441b883753a2003f1906f20dca744007cd77733a30641a29d1001e8f0df86e0001e8a8677733a30a435a064938677733a30e468837106f20de41ba209d181206e832209d18120d000084b1a5321266c109090e827460c868081beee837d181b89787413a30a4690dc86ee28837106e972400e4815e6550340003d41a1bd0dd2e52c00e94caa0d21b90df940003cc1906f20dd2e4801c5036099743749400011a1c6f8df86fc37d7a96826524680001290000258be340004a40001161c6f8ddc1bb83700002525492d04cac9ba4a000094924000252c694c84819b0527507b6a4968265a400001492700004a49a00012994d8d29909c3360a4ca7800014942342da925a09979d034b41c132b2375f15000139d637c6ee0ddc1baa996838265a4d6e37c6ee0ddc1bea8266652436280008c810d2704cccac8d106e20dd9641bc837b81a05dc1a0000fc71be37e1bf0df5ea1d435a0001f38df1bb837706e00008ca9387d1a000004a44a4938724dc6f8ddc1bb8374cca0681d1ddd198906e8243c1ba39b332b1b1181615c8868081beef837d181b897928783747366656362302c2bd11b8bc85f42f61bb0bd603486e43721b8e0a20dfd055bc0d637c6f8dd4b189271d18fec0786ea58c4938e8c78a02a4c1a21b90dc86f50a0001e180c8370000fe404f0d31be37c6e00008cc0a963124e3a31fb80b83752c6249c7463c1013c6852e3721bd0de4561bb1334000004d858e0a001361c6e437a1b800009b82c374c0c7014002b2000026a0ef837081be837b06e396b3a600002b3af88a0002a8aac3761ba963124e3a31f20001f3b60dc32d1f5183e4a58c4939e3a32b3193e0a58c4939e3a32b3437a1ba963124e3a31f20001f3a0df432eb91c99d30000159d286f43752c6249c7463e40003e741be865b62393a18dc86f437a561ba3429a00000273af837081be837b06e2d0ad7c45000159d61bb0dd86ea58c4938e8c7c80007ca03b60dc30da374a1bd0de86ea58c4938e8c7c80007ce837d0c36c68274f894000527586ec3752c6249c7463e40003e76c1b83423e9183e4a58c493bc746526327c14b1892778e8ca4d0de86ea58c4938e8c7c80007ce83700000a4860b42393a0c7050009f0f2f837081b9a9a9a0a9193e0a58c493bc74650849590a6a000000a4b1c0a001492327c14b1892778e8ca62000014c690a6ba01172a7ad3e228000aceb0dd86ea58c4938e8c7c80007ced8370d1b95327407ae53d6c2450000aced0de86e0000f9d06fa346b94c9d0d71b90de86ec374b4a7a69f128000a4eb0dd86ea58c4938e8c7c80007ced8371716eb4a6c9183e4a58c493bc746526327c14b1892778e8ca4d0de86ea58c4938e8c7c80007ce83700000a48c1b8b75a53a75f15000139d61bb0dd4b189271d18f90000f9db06e19d694c936307c94b18927f1d19398c9f052c6249fc7464e686f43752c6249c7463e40003e741b800009c8b8ae675a53a5bab0dd86ec3752c6249c7463f8496c1b84150d7c14b18927c74646686f437a1b80007d0e837000047132f1706e8e66c4e2234d2280008c9ba8a5e2e0dd1ccd89cc4d50de86f4370000f21d06e306e8e6d86c4fc86e81920dd1ccd990d3e0a58c493e3a32327c18e52c6249fbd191901d83747336646800011931c50008c84a983747336a4dc6f8df1ba963124e3a31f703c3729a093e81ac3761bb0dca2d8370824fa0dc6f8df1b92a963124e3a31f302e0dc9ed049c90d6841b8837106e00008e265e4ded049e91a3449000094b3d1cbc9bda093f268000013931c140027249000094bd1cbc9bda093f2d68323d93e86800011931c50008c88f64fa341a6ca87b2724d0d000009ca5eddd43d93d29d30000159d0c7014002b3bbe0dca06e303719d7b7750f64fce841b8837106e4a50541ac6f8df1b8000425c1b8c120e869a1965e4e090591a000012931c28004a4b532f27048349bca0c983400021426394002142243a86863850009492ef83710ea3469acb3d0fa68000013963828004e40000139b3d0fa9d30000159d8446000159d6f0de41be837000025260dd87427a1c9d67a1170ea7a3423ba8346ef83710eefa1a0d64978d87776468d0000094caa978d8777a4d6f5bc37906fa0dc000119306ec3795553311b0f00eeeae8c6c4b4a8948e826c564e44d0b441b8837106e98d896951291cc0ac89440da1bd0de86ed06e5d5cd8d896951291cc0ac8a441ac6f8df1bb86fcb030300eae6c6c4b4a8948e605645a21bac6f8df1b9c1b800023426624e0601d5cd8d896951291cc0ac88211a00000253adb534931270300eae6c6c4b4a8948e605644509a1a8000094800009caddd4d24c49c0c03ab9b1b12d2a25239815911c2031c05000aceef837281b8c0dc33aeea692624e0601d5cd8d896951291cc0ac89219d30000159d00000292c6e20de86fa60ddc73aeea692624e0601d5cd8d89695128c0ac88e1d06381400292df06e5037181b8bba9a49893858180757363625a544a47302b22485bbc37e1bf0dcc0c03ab9b1b12d2a25239d1815917886800002326d98938180757363625a544a473a302b2218468d0000232b31270300eae6c6c4b4a8948e74605644309bc3721b9b80b42fb06e7006841bb080186a00af601a906f940a89e85f437380d210298400c31006e06b5f40010e81217f42e2f45fc82b0bce0d6bd4001118121b8c2b6140010d81c6e8de004010dc0586e9f86b5ea000884090dc000110816c2800219038dd1bb8b0020086a02c377c6ea65248593da3619108afddbc4f4111400004a651808024a094f9a0000268a32c000132124858bda36191092fddbc4ec18cb00004f863253b22004c85280002532008025238bc5000009c800004f1248593da3619108afddbc4e41000013a153822004f10000129946020090829be82eb4d53822004e4921471322125f0b789c8f54a6a32c000139232c0001398c94ec88013924851c8c88457c2de2723de556b54391848845c7ffc64892162f68d864424bf76f1392500004a6401004a4a8965354391848845c7ffc64892164f68d864422bf76f139000013449460200949ef65b4a1c8c24422e3ffe324490b17b46c322125fbb789c9748b87330910928ffff1e2c0294000129900401293e7decb13a3919108aede1921242c5ed1b0c88497eede2722401004a47126a68e464422bb7864a721b8c88457dbc3a480492164f68d864422bf76f1399c86e519108aff78749008000094ca301004a5ef64f5ad4d8a80022c3ad2bc0a8d0000124492164f68d864422bf76f13c4000094a9c220049100001293d554c09268a702200525ba000c90c2c0ab125b86251c26464e46c5400119d1e5a16055990599123919108af76f11914891c8c884573b788c8ad22472322115eede232561123919108af76f11910a91c8c8845776f10b0651219104b3707fa027270b02eab4ac8e1262690ddb0a00084838dd1bd2c008020a80b0dfab286b512b6202008b095d594680000948000094a9c22004a400004a6202008909d594d14e04400a4ee9906d8004248acad3488080232f2cada34c68dc64422bede1d26346e519108aff7874b6202008cf9356d1a538880119dd320db00084a40ab686b415a6256055991a000025229c22004a4d312b02acc9ada9c22004a51beaa00008cb686ee50c00e9d5a9895815664d800012921ba9c0880149538880119000005254e04400a4883770400e95381100292b498958156675b7437d0000465a506ee50c00e9d5312b02caad4b4c521be3746fe2b0de60d658400040412004010d04ad00a1a0000890c200021c25388801121400802160b4028d0d000084aa000c9d51aaa98024d00000139000084800009ca9c1100272000c900001391bcb4aaa980a5a061bac1b8aaa9804064d840004312004010968680d0d0000213a59543898486c1c76ffc849561a034680001090000252920caa5c4c24360e3edff9292caa1c4c24360e3b7fe4256aaa21a0193543618486bdc7ffc661009c3618486bd47ffc6610095d941ba82ac3c2c03b321a00008a25388801144587858076646868000427400193aa355530f0b00edc9a161e1a1601da90d0000084e8003275461e1a1601da91a65c6e0001e280b86ee2a9aba8340001021c6e0001e180a9c88010213837000084b858380576434a708801244000212aac1b898938381562ce46c22c000273aa7044009cb42a672624e0e0558b0c4dd10dc000109d1954b218486a5c76ffc8488371a96271d3232130531270702ac605822358dc0003e4e0df5b32b16120d0000427560dc41c0b32b16521bba04c45c1c0b32b16088d092000129216a68a622e0e059958b144d68920001292ded4d14c45c1c0b32b1638800000a49a0000129d29e85ed4d14c45c1c0b32b1648e80ac74584834048ac745848681158e8b091b19600009ce8a7044009cf0dda558e8b0935afa000858220dec5e1bd0dec1b95750686c28002120a06424d818d402bcaea1a1b0a00083831814c84b36078c0a06424d819395d46853822004f854bcb60dec1b857535ed64650299097b360a4bdac946053212f66c1498c0a64259b03fc16bc2800292ae80007f83c37e1b800009b0a8d72be9ed64650299097b360a4bdac946053212f66c1498c0a64259b03f416bc2800292000014900000a480007e82a70220052786fc3700001321a0d72beebdac8ca053212f66c1497b5928c0a6425ecd82931814c84b3607cb5e1400149d0000f9706ee0dc00004e4d7332b92dd03641bc8371a96271c26464e564d7332bb21ed64690299097b360a48da050005275ed64a30299093d9b0564ed935ccccaaf4e8ddd000084e9495ceb4d03441b883770400e95b5730d340d0000139906f20ddc1003a5dcab98127b591940a6424f66c1597b5928c0a6424f66c15935e0a000ac800009ce9ca1801d2332e55cc19d18d2990966c0fa13c1ba0a90b03a1a7c18d29909d9b04647c14c6b8a6427eec1190ecc4bc2c0b23400008c8a7110023249897858164d1f0634a642766c1191f0531ae29909fbb0464975312f0b03480d634a64259b03e40003e786fc37d52ceba98978581e7485e920dac5ba187b40e2f45ed0ac2f381a437b15241bd8b7430f581e1ba37782007ac0b0dd3b0690dc0002120a4837b16e861e903c3746e920dac59d0c4241782007a40b0df61a4b4a81000424d8106d62ce8621256c6800012c611c00024c28900042508a9da200498508e0001298906d62ce8621237aaa9d34000094800012214080021253844009108000094c0836b1674310935e555492000025308e00012c51200084a1153b4400962847000094c4836b167431094db3aaaa49d5429c220049169a6146c2380004a4422a7688012942380004a4d55533049aa1c4c243e0e3ffe33f014480021242380004a6241b58b3a188495e1946a8713090f838fff8c9408002122041b58b3a18849a194d50e26121f071fff19289000424aa11c000253120dac59d0c424d770da024836b167431096e8003275439f770c4e80000425a1b58ba1864ea65dc94312d21ba4837b16e861f28dcf0400f10586f9d941a53888011613286d62e861928eca1a00f4bcabb12340697957624d94f0000293ba3455bc9795766529e00005240000292000014914e04400a480000292516f25e55d99da1b813b2c68690dda083720e5e49d96191a20dd95c1bd0dec1b92c50347a0007c8f32126c0c92d72712c241a3d0003e47990936064d72712c24346e80007c8dac5d0c324a6e4e25848d000004a4000094a9c22004a40003e46d62e861927554ce4e25949a1ab96681a038ece2ae58c83411d9c55cb190d14e1100252d706e4ece2ae58c8d84580004e75a156aa91d9c55cb39361160001390000139000009c94e08801392ded4d23b38b3b12ba69615c8b44b18018780dc06b5d8001f70370b8bc85f42f6179c0d0856bf0003ea071b90de86ed0ac376ec1a00010f05ae60008782d7e0007cc0e3721bd0dc00020b02c37d869290400086834ad514ad8d000025891400084c23800049861152c6249f0e8c930a11c00025308e0001291be680001292080010900002442a58c49381d19221000012900002526bc5000012922800109847000096308a963124f87464b142380004a611c0002529b672e8d52c6249c0e8c94b4d30a3442380004a61152c6249f0e8c94a11c000252698534698990f82fde19245000212211c0002523f06a34698990f82fde192410002120000094b5554c19268d31321f05fbc3248a00042442380004a4d77555306ca54a0000567771b8d38371e7ddd554c1d3a14b1892703a3253a4c180192cf8a340277c53403debe6a74c0000567445000213ad29b42f5f09d6bf0003e71b90de86fac37ceea0d14b1892707464674c7bb8003e55dd43401e97967724680d55532f2cef49b29e00005274d52c6249c03a3292d54bcaaa9979677e529e00005240000292000005254b1892700e8ca4a963124e01d194900000526897955532f2cefceb5cc00109de1b8837d06f60df36a8346c1800212260643dd81929cdaa1a360c00109130321eec0c9d312eda48d0000109dd6952625db4937971b90de86ec378aca06be0003e4095d9c558906be0003e46abb38ab121a00007ceb4a9312f0f02d0ceb4928e565322340000f90000252a58c49381d192900001294a9a79897878168675a49472b29d134844c000293a52c6249c0e8c9490dda20df56ae6a69e625e1e05a19d69251caca7c421152c6249cc3a3292a58c4938074652400004a71b94b1892700e8ca4f0dd4b1892700e8ca4a8f22e6a69e625e1e05a19d69251caca421d08ceb4928e5653c81a038eeecceb4928e5652620d0487817776675a49472b29710d061beeed8371312f0f02eeecceb4928e5653623741ba27a17d0dce00d217e2f45ec2f380690df1ba37c41586e9b80d21be3746fd0a0003af0161bdc0d00003e4b0a38340bd86848ad8d0000094b9e3000278eb8dc94000213c37e552cd0000094b9e300027200002738dc00004f15300a004f1000084b837000013a12b6546460000ace8c3753002801590000139d0c9b6dd18df54c028013938372665340000252e78c0009cef0dce0df549aa6c64c000149d186e0000273a2d9375ad06800005255306d9349d00000949c375300a004f1d49d29a1a5300500293bb296c75a08c980002928c94c61400a4c64c0001498c980002931b9f6c744e873c60004e7686fa506e104eb4d1a52ab41a8d000004a4a602801290000129d55530649a31ba980280149d000084aaaf2aaa60d94a6c0000ace8000129186ea6005002b20000149d193795553074e839e1800149d46faa1bb582f2aaa60cea9039ea606a005254c01400a490dd4c01400a4841b94c01400a4a8e45e5554c19d73a63700002126624e2e1a0e05ddd95d4468c3703bbb2ba0320d386e1867b77765740e437504baa90cf6eeecae81c8d00001292111912bc286258c22a1b0895e3c312c6111912bc286252db530cf6eeecae80226800009480000252a6028012900002532f2a619edddd95d00c5a354c0500253b26219edddd95d00446b62111912bc2862530b0d08f6eeecae802235a12aa1a11edddd95d00c4d3850a981a0001e502530a003ca049834637e51912b2861d3c37b154b0d18dc00011a153028011a11912b2861d2e0dc000119056342980500264200008b824a2914d8c98000293a1aaab57526a3260000a48000052400000292a600a0052400002934da15d484ec64c000149d0a600a00527757d75212d6f74d18a90c34d1c373837d49aa1a0000119d09aa341baab389ba68000004e7400004e6dece269200000293af8060002b2a614007ca37d50df4000094c45ece269200000525f00c00056754c2800f9a1b941be800012917b389a98ce8e1ba9814008ce93a50d0ddd543a51a000004a54c050025200004a4000094caa3ad34530140094be03000149d530a003e51b8000232a1beeb05e551d12d119d40d31b9c37255267506800008484341b3921a63769c1b8000424c9c5c341b3d235b0d54a9a4988b837f77756867635a575649453d393534292217884d386ed5ddd5a19d8d695d592514f4e8e4d4d0a4885ce1068837e1bd0dec1bd5a565249453d393534292217b101a175a18d6959492514f4e4d4d0a4885fc40d695ddd5a18d6959492514f4e4d4d0a4885c61068d1867f777568635a565249453d3935342922173843484f6602b0dd85e99800d00156200909d86eb003586ec373501585f60dc600d30dd8400c330057b00d30df481484e60dd85eb01a4a053080185e00dc0d6be8002008090bc10521790bfd05105e706b5ea00088c090dc615b0a00087c090dc86e20de004010ec053f0d6bd4001108121b800022102d8500043a0486e43771641bc008021c80be375329241c9ed2b04b8c0feeaf27a088a4a3010049410000252a7cd0000134519600009909241c5ed2b04b940feeaf2760c65800027c31929d9100264290040129940001292c5e2800004e400002789241c9ed2b04b8c0feeaf2720800009d0a9c1100278928c04012104000094cdf4175a6a9c1100272124196225ca07e1579397aa53519600009c919600009cc64a7644009c8490659097181f855e4e5ef2ab5aa2c8c243a303ffe324490717b4ac12e503fbabc9c89004012994000129544b29aa2c8c243a303ffe324490727b4ac12e303fbabc9c800009a24a301004a4f7b2da51646121d181fff19251ab491c59190a64ff709c973928b43090e8c0ffff1e3c0248020094ca000094be7decb13a59097181eaf1921241c5ed2b04b940feeaf272480200948b126a696425c607abc64a722b84b8c0fd5e3a6804920e4f695825c607f7579399c9c55984854607fff1d340294602009480001297bd93d6b5362a0008b0e9aaf02a340000491248393da56097181fdd5e4f10000252a7088012440000252f55530249a29c08801496e800192379555302c96e2990a09ac1391b15000467479681d03991259097181f7579190c892c84b8c0f3abc8c86d224b212e303eeaf2323611259097181f7579194a24126076538f020120d259097181eeaf21e09d554c9c0baad2287189a20ddb0a000868243721bd2c8378010041901f0aa1ad44a440401161d578551a00002520000252a7088012922020089080001297aa7f5524d14e04400a4ee8c836c0021297954feaacb4d2202008cbcb3faa9234c695c25c607eaf1d2635c55984854607fff1d288080233be4dfd5491a5388801121692800192605fd5490d017a624605fd5691a1a6aa9891817f55e4d94f0000293a5381100293ba320db00084bbcaa9891817f55116c8370382007498372c817f5536643641b835c1003a4c1bc9896817f5536e4688371a34f312d02feaa6c226ec64c000149d106e000004e58d715661214981fffc74986ef36b4f312d02feaa6c62d31441b90dc86fe2c8379835961000101044008021a0ab61a0000890c200021c253888011212004010b0763434000212ae80032546a54d00000139000084800009ca9c11002720000272000c91b4a9d680206e181b8a940d36100010c440080213a19434000084e8b1a8b13090e834edff909558651a0000424000094a4851a9713090e834fb7fe4a458d4589848741a76ffc84da886d35456184873da7ffc65b009c56184853da7ffc65b0095d941ba82ac3c2bb121a00008a2538880114458785762468680004277400192a3530f0aecc9a161e1a15d990d0000084ee800325461e1a15d991a65106e0001e2809c561ba9aba8340001021106e0001e180a9c8801021000042586ee160d5c90d29c2200491000084aa181b89893858357a46c22c000273aa7044009cb427a624e160d5f937520dc000109d28d4b21848725a76ffc84954b321c9ac109306f0531270b06ae65c8d08370000f96b0ddb32baa95b20d00004274303710702ccaeaa57c86ee81311b0702ccaeaa5662342480004a485a9a2988d83816657552b7135a2480004a4b7b5345311b0702ccaeaa5722000002926800004a5aa7a17b5345311b0702ccaeaa5763a02baa9e15b20d0122baa9e15b21a0457553c2b646c658000273a29c110027290376957553c2b64d6be80021608837b1441b8837081b9c1a1b0a00084828092728c62f00af61a1b0a0008383180c493b28c78c0a0249ca3193b1a14e088013e152f2a40dc606e335ed64650189277b28ca4bdac94603124ef6519498c06249d9463fc16bc2800292ae80007f8220dc00004d8586ea360a7b5919406249deca3292f6b25180c493bd94652630189276518fd05af0a000a48000052400002920001fa0a9c0880149106e00002642c37a0d82ebdac8ca03124ef6519497b5928c06249deca3293180c493b28c7cb5e1400149d0000f9106e0000272c37360cdadd03441b954b321c135827260dd64d833121ed64690189277b28ca48da050005274f6b25180c4939eca32b2ed9360cccaceeb4dd4a3018927b28c84aa9e29a06883770400e9306eb664a681a000027220ddc1003a4c1bbb932d3dac8ca03124e7b28cacbdac94603124e7b28cac9af0500056400004e74e50c00e919972644e8c68c493b28c7d09aba837415616055c90d00004645388801192c2c0ab92347c18d18927d9464647c14c6b86249fed19190e42c0ab9268f831a3124fb28c8c8f8298d70c493fda32324ba8581576406b1a3124eca31f20001f220df586ea59b750b02af4e90bd242b56c7460f68121790bda1441794d2bd03486f62a4857ad8e8c1eb0243721b8837782007ac0a73ab82695b20d21b80004241490af5b1d183d20486e437490ad5b0e8c2120c837782007a40e878175704d2be434969502000848810ad5b0e8c213aad8d0000258c23800049851200084a1153b4400930a242b56c3a3084c2380004a4af52a680001290000244281000424a7088012212042b56c3a308480001296bca9d000012984700009628900042508a9da2004b12242b56c3a3084c2380004a66d9d53baa85384400922374c28d84700009488454ed100252211c000253aa6634d51626121d079fff19c80a240010911215ab61d1842611c000252af0ca354589848741e7ffc64a040010910215ab61d18424d550da6a8b13090e83cfff8c94480021254890ad5b0e8c21308e0001296bbaa86240490ad5b0e8c212ddd00064a873eeeaa199d0490ad5b0e8c212d6800325a6eeaa4a19968837490af5b1d183e486e906ef0400f1073b2834a7110022c2650ad5b28c1931d943402697957624680d552f2aecc9b29e0000527741aab79552f2aed4a53c0000a480000524000029229c088014900000149a2de554bcabb53a437027658d0d106ed0306f072f24ecb0c8d106eca20dc41b840dc95a81a3d0003e47892728c6496b93815920d1e8001f23c493946326b93815921a3740003e456ad9460c95372702b2468000025200004a54e11002520001f22b56ca3064ba672702b64d0d5caf40d02c7670572b641a08ece0ae56c868a708801296986e9d9c15cad91b08b00009ceb42ad23b382b95d26c22c0002720000272000013929c11002725bda47670572be5a258c00c2406a696680d6bb0003e20621485e42f105e20bcb3b1a6963206d8ad7e0007bc090dc86e20dc41b9c2b760d00008482d7300042416bf0003da0486e437906f20dc00020503b0d2520800107069451755b1a00004b1228001098470000930c22a594c84e1ec126142380004a611c00025257a9534000094904000848000122152ca64240f60910800004a4000094b5e54e800009491400084c2380004b18454b29909c3d8258908e000129847000094cdb3aa7746a965321207b04a46e9851a211c00025308a965321387b04a442380004a754cc69a54c44b83cfd78c922800109211c0002522f8351a54c44b83cfd78c92080010900000949aaa0f4d2a6225c1e7ebc649140008488470000949aeeaa0c94a940000acee90dc68c373cfbbaa8367445000213a42380004a55df146b5f8001f243721bc837906fb9dd41a296532120f608ce8c7bb8003e6bba86804d2f2cee48d01aaa5e59dd93653c0000a4e9aa594c84807b05274a979552f2cef4a53c0000a48000052400000a4a965321201ec14952ca642403d82920000149512f2aa5e59de9d6b9800213a20dc41b840dc206f9b541a360c0010913013ced18c94e6d50d1b060008489809e768c64e98976d246ee8d0728c04f3f8464255aa6625db59379486e437906f20de2aa81af8000f9025767055241af8000f90daece0aa48680001f3a6aa3b382a92340000f90000252a594c8481ec1290000094ca776705564d21130000a4e94b2990903d82524376eb0dd6ae69dd9c156908454b2990930f60a4a965321201ec149000012921b94b2990900f60a4a965321201ec14961ba8f22e69dd9c1579d08d0aba068123bb8342ab20d0487817775685a565549452c27b10d0081beee8c0dc4c4bc3c0bbbab42d2b2aa4a29613f88d21790bc84e20bce00d217d837306ec2f380690dc86e437106f782a6603486e43721bf42c8370001d680cc0d00001f2b0a38340bd86848ad8d0000094b9e3000278ea4a437000084f2983752cd0000094b9e30002720000272000027890dd4d048013c40002120000274260dcb46460000ace8a6809002b210370000139d0c95d1a43753412004e4306e9994d0000094b9e3000273a4376a60dd2ca9b19300005274081b800009ce85956b41a000014954c359dd00000948a6824009e21037d49e29a345340900293bb2878a119300005248c94d62400a4c64c0001498c980002931b9e79ba1cf1800139dd21b8c1b8413cd34d14aad06a34000025229a12004a400004a75554c192685340900292437d000084aaaf2daaaa60e94a6c0000ace800012914d01200564206e0000149d193796d555307ce839e1800149d21beb460dda2f2daaaa60cf39039ea6872005254d02400a490dd4d02400a494d02400a48c1ba8e45e5b5554c19e08e821b80002126360f468081b820283410dc605f50090dd4256aa4c49c0bea0523400004a4844a45a70a3096308a8ad22d397184b1844a45a70a3094b2cc49c0bea05268000094800004a4a6848012900002532f2da624e05f50045a694d0900253b26219f5ddd52d00446b621129169c28c2530b0d0afaeeea96802235a12aa1a15f5ddd52d00c4d2850a981a0001e3025352003c60498347288372916928c1d322983752c340000234220dd4d12004684a45a4a3074800022e0983758d0a682400990800022a0928a45363260000a4e8d2aad6149a8c9800029200001490000014929a048014900000a4d358526ec64c000149d0a68120052775857d212d6f7435aa90cb4d020dda60dd2ca868000046742ca8d0d6aacf2ce9a00000272d0000139b7b3cb24bddd11936072000aca9685ecf2cb3a14d1200465206fa4f14346b7550f14680000252534240094800012900002532a8f34d14d0900252f80c00052754d4800f9106e00008cb74c1bb45e551e12d11a140d020dc4a60dd49a141a000021210d06d04868106fa00008498373271b0d06d148d6c3552924e361a0da3934240df5683cd068837106e20dc206f12d1b40685d4b46d035a54b46d068d14b46d0dee05617d83704e45a003586ea8015d40259801ac375400ae6019803461bc502909d85eb00d042f68801b0c0260dd3701a3d05217b4400d8201306f703486e437217ad83001004041056c144179c1a2280001f3a2b42800a959c3400011e100003e400011b056c0c0046c100004560400549c68e78c0009e3a90dc9570180086c0800023220de004010540576894d1cf1800139000013921b800009e2b6018009e2b80c0043204000119906f0020084ad12b4d74c60004e49810009c9301004675cf9d45ba10df56c03001395c0600212906eb450da68e78c0009ce88375c060021200008cc8378010040d01b4509a69ae98c0009c84c040119d77a284d680001f20005498150d004d02a34035540e9a041bad80300144555c0600209030020084dbcbbaa816529b00002b3ba17401800a49aef9d797755034eca78000149d73c3000293a0a82c7002126f2eeaa0e069680000f9114a5a869cf3000253a437020dcba96a34e7980012900002524376920dd6a52f4d035d5da94bd0081bb9e0c000acee800023230370cfa94b24000000a480000293495296784e812a6512c90081bb9e0c000acee8000232303719f532896ce80000f95b0300112125052a1a0aae218008e2ba52a340000094ad80c004a5710c00451b5453a6816c0c004655160700232650a74682a205fd00a590d08840023299312702fe8053c8d64370106e7702fe9a80534868040bfa6a014d234d90dc241b954d2c0bfa6a014889a00007cb940054949f28340000f90000428494005493e50d73cc000922aa41b80002323037131227c48d0e78c0009ce8837d000084c8371533d31227d49a03c1003e4e73122c07cc8d0321f14e868d21f14e8d00003e4500fb41a024403ed0d02201f68d1cf1800139d0606e100fb4dd8c98000293ad00000272f742007c98500fb4e7860005263273db000292e78600052400001490e78c0009cbc1003e4c4807dba08375b060020a0a8a1037256a0d05c06002130124f462a574ad4340b80c004260249e8c54d2b51a39e300026424a240dc606e0ad4d563273db000292e786000524b629cf94603124efbd194962d4e7ca30189277de8ca480000272f742007c9e8ad4e7860005263260000a480000524b62a5180c493b8f465258b54a301892771e8ca48e78c0009cbc1003e4e656bb1939ed80014973c30002922d8a73e5180c493bef465258b539f28c06249df7a3292000009c95c95eb403c1003e4e6c057a68d0782007c9dd583015b262d519406249ce3d195962d528c06249ce3d1959000005256c00c005674f742007cacdccbab0602be740a015e83741d20e0500ad90d0000465cf6000464241c0a015b2346414b189278f464658e7c14b18927ef464640cc1c0a015b268c82963124f1e8c8cb1cf82963124fde8c8c81bcb7988683767057402b7136db9ec0008cb1cf82963124fde8c8c8d7ba1003e4f395796f310d06ece0ae805723a437217ad86001f30330a20dc4179c0d48a78a5cc1a00008382b60c0041c1000021a0a61a4ba4040020a0d28fb2ca34000096308e000129222001030611c00024c23f4b29a00004a7400009490100084800012211659400004a653847c00029308e0001292220010984700009622e74b6ee816625b46c2380004a40b312da69040008490100084a4b3ee8d0888004247c967dd35a2220010924b3ee9b0000052421beade6001f3a20df56f3e59f49d1b19d41a016b3a868696619f46b280c0a0d345c868160243400004656c0c004649310d02c0c8d021beade6001f2000109106fab7310d02c0c9a043700001395b00c004e56f3000f9000084c837000013977975310d02c1cb441bad8300109d37260d0685c06002120f8786726064342e03001090e621e19c98291a0000213a3582621e19c98293452990f940dd00001f28eee07c48340000848d5b77703e2434000084b40000465ca3bb81f323408370000253b20dd54d2ca3bb81f726b7ad07c80042748197948786776864575653403e2cd1340d0c8c0aeaca67c586206833726864605756533e2c51068106fa906e1c9a191815d594cf8b14434105e30371806820bc606e701a20dc41bad86001ea0a8a20bc4178c0d1956f3000f30441b8837e55c70506800010215b06002042b79800788320de41b80004286382868404002126ec63828d088800424847000094c2380004a616a695c0937420200109000009480001299796f534ae14b45bcc003e641bc837d8eae1a0d014f61c007c97570d0d5b0600213a1037081bc706dd0682e0300109809e7a315298e0dba1a6c837906e1f281a3c8003e426e87da0d1e4001f232b743ed0d340003e4d68743ed1a00001296b8a642463609480007c800004a43a1f69b29e0000527435c5321231b04a4d70743ed2536b8a642718d8292d714c84831b052400001291ae2990906360a4b4ba1f6e813746d3e24340e625dd1b4fa91b19600009ceb40003e4d68a9a59897746d3e1136c1b909d85f1613e800d105e1a981613b20068837217882f104f0d4c0b09f900690dda60dd6a624a09e1a9816139880690de2140006c98372b0a6989282786a60584ee2034f1419591614d312504f0d4c0b09ec40d05cc1a39530d04a21b80007c8220df5a71a00000962d70c0012c44370000f70641b800012934aa68d6b81800292908001291b3b6f4ba129e0000526536bb180029298800129129e00005265ade9774086e906e2cea34d80002320000e9d68a567d343571d14342a00004664c4bba1234000094b5c1800273a0a998977464d01398978374646869d54c4bc1ba526e86c4370000f9106fb217955312f06e9cb4083752d40d6506eeae49648340002042d7300040841bab925921a340003a75a1d5c92c91a0000094b5c30004a40003a40000948a475724b64d21130000a4eb5cc0010935c30004a4e6d000e9d385b523ab925d2d0dddd5c92d906835a3bbab925b21aa5082a0342b656441240d06eee4cac8834834086e0003a441beb4c3c33bb932b22088868d10dc00074c8370000464cbca43c33bb932b220a88dd09462000948d6ca59794878677726564417134106ea5a0e80d01267654b41640d04eee4ceca9683c8346b48786777267654b41310

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x4200200406284440000020000080040000400020004001004000210010020314222000000200000002000020001000200080200010800801018a11100000000000200100010000080010004010080840040080c508880000000000000200008000040048002008040c200200406284440000100000000008000000020064001004000211010020314222000000000040000200200004000200080200010808801018a11101000000000000100010000200010004010080840440080c5088800000000000000000000010000480020080004222200406284440000010000100004000800080008001004000210090020314222000010000000004000000008000400080201012804c01018a11100000000008000400000400800010100002000840041080c5088802002000080002000042004000080880010004200208406284440000000002000100000200200004048000800210110420314222000000000200004000400001000202001040010800821018a11100000000008000200020000080200100002000840241080c508880000000004000200000400800200008004000420060840628445000000000000000800400080010000c002000210030420314222000000000100008000004010000402000010101000801058a11100000000000000400008000800020108000808080040082c5088800000000040002000004004000100800004040401200416284440000000000000080008000010008040020202020010020b14222000000000000004000400000804002000010101008801058a11100000010008000400000800800200010008008080060082c5088800000000000000100080010001000080140040400300416284440000080000000002000080400100004010020001010420b14222080000008100008000010020008000200801000080821058a11100000400008000000010000040400030040080004041082c5088810000100004001000100000000200010200400022208416284450000000000000080008000040020010002001020018420b14222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (209*i)) &&& 822752278660603021077484591278675252491367932816789931674304511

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

private def groupPresenceData : ℕ := 0x7b7bde7f87eb075f7af3ffc7ffe1ff3ec7f62b01d7b7f1ef7dc9ee7f5d7b9cc03be15efc7fb9f78ff80fffcffe3f15ff897fdf1fff35e387ff39fbf109ffff9f9bfff3cc01fff9fbf1f8affc4bfef8fff9af1c3ffe7efc427fffe7e6fff9e603fe7fdb4fd9dbf7c7ff5fef907ffe463dec7471

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0xa066f96e428a61580dec759c66b597605685493b4910b3e0e132cb426c841b0560fc2504800

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (10*i)) &&& 1023

private def guardPresenceData : ℕ := 0x4408004003800000400004c088000003302208801020008220001180109801f440070000213000a8c11f4400f8000001000e800068800821000418028800010000882000c2001888210a808180001110408c820846000500042c0000102000810000080e508209400090000580802e04100400098000590020200112000b42001c1100e4880920008900042000008002140100200004000024000c4060420300100008000044000492200501402c0a000041100308801804008230040890000100000c801c60000900014800224800c00100b8184480007408112000e4000100000d0002150100a81085c0812400011000898000600023400011000098000780002400010800094003d018020001120008b20021900028001160000022002600011020e00002a020166001e0000e8800780003a2100000200880050200226000b1020d0400fc4001c1100e0880704403a220180000e8080e2000b8000180000d0080780403c00042208002001e0400f00200000400080000040722005881020000160000a4400000106c000000010080082100400002000010420000100000c0008640000010100040a002108c40446207400002002088000000080600420200008000432000070014302301810020004050020302051c0050c089470054102051c0050c08147005430202000088400100000100000a00085000080000100220a01004000028000010000480187000002000100010a00005000020080140436804040800018000000400202114020080000020400102002000c8010414000200000080041400000080000600002002610413080420604101010818084042820600082000410413080030000002002610413080810204443002610010000088002a2181530c42a0600c05106c28400000000400504082c204341410a0a000010008005a2001838400201000c000a000002000210004422072200000040d40006a0003d804600040224408ca2000208003040dc02004000022000110000880007008008180040c042060110300001021108002060210100881802a0a21105001000000103100818884040800008080040400944084e20022000d00026880000020008180840c02206000c20406100440404202011010e020000308303040010100061030282181c10060000080800404119040010000080800a08005840342081a10410380004000102000e100187001028001c00030600500820200000160800b04234000020000140800b00387000190100c80820100000040204012141020a08000801400000020000100184000c28016140049010000020018000101000a08170060b8030014000091000588279030008000020420004020800008001040000002000030000080260441302042030410101080c084042820300080800404413020030000000802604413020810204441800404002003898100001000018002003c0c00060288361420000000020028084160421a0a08505000020004002d1000c1c200102000600050000010001080022104391000000206a000350001ec083000201120862504001040018206e0100200001100008800044000381000406002030210180880c00002108810010181080804406015051088280080000002188010c4408204000040400202004a084270401100068001344000000400406042030110180060420302022020210100880870100083010010100060430288181c40060000080800404191010010000080800a02005810342201a11010380002000102000e10018b001048001c0003060050088020000026200131023800004000024200130038b000190400c82020100000040204012241021208000801400000020000100188000c4801624004880400008001800020100120804c0200480002208013044f20c0010000042040008041000010002080001004008020004000c2108520c20700018c010a0180100400004190811cc00801000030000190000001006100004040194000200040c00100820808008000001004008020004008d20020008104000040000c000740183900c0008200041030c181860c2c304000010020081a6040100000c000060000300002206002000010000a9000348000800044000009000008000840010b08000080800400100000c0000584203c20018000020000100118010010200200401202102000824201080000106000831204180020808002003000204100080000100000800048080340430404182020e4808000080000400002000010032040190211082000200001002580000002180210022080190427106020010001080088418081022010

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x7d4fa7f43e7fcbf95f17e17c0f7beebdb7aff59ea3d179bf2de57c8f8df15e1fc2783f01df7bc773ee3db7b4764ec5d7bae75aeb3d4fa7f4de93d13a173fe77ce79b731e59c9b91f20e3dc778cf18e2fc578870ce17c2b84703dffbeb7cef5de3bbf75ee8dcfb936fedddb5b5b69ecdd95b17616bed7baeb5aeb1d57aa3536a2d41a734d697d27a4747e8cd0ba1340e7ccf19db39670cdb9ab33e63cbd96b2ae51c9792b24645c838f31c631c5989f1161cc3585708e0dc1781f015febf57e6fa5efbdd7b6f65e7bc5786ef5dabb3756ea5d2b9f73ae6dcbb95722e25c3b836fadcdb4b616bad65abb5169ad2da1b3d666ca593b21632c3d82af95deb956dad158ab0d5eabb572ad557aad552a854fa9b532a5545a8950ea053ea794e699d31a5f4ba96528a4f49691d22a3d46e8d519a2d45689d12a1d42682d029fd3ee7b4f49e53b675cea9cd3866f4d99ab352694cc98b2fe5dcb49672ca57caa94927e4f49d93124a4848e91922e44c859011fe3dc778e11b634c638c317a2c4578ab14e28c4d89511e21c3f87d0ea1bc348610ae134258490820dc1982f05608c0b81301a00c007fafe5fabf27dcfadf43e57c2f79ecbd77a8f3de4bc778af0ddf3bd776ee1da3af754e99d2ba373ee69cbb94720e31c5b87706dfdbf37b6f0dc9b736a6d0d9db2b606b8d6dacb586aed51a834b68ed19a234267ece599b3165cca99132163ec758db1a630c5d8ab14620c2d83b04600bf57c2f65e8bbd76aec5d0b8d702db5b2b6168ad059cb3563ac3578aed5d2b7564ab153aa654aa814d29852ca5149a9151aa2143a834fe9e13aa714d69a5332604be9752da594aa94927a4b48e9192123f4788e119a2e45a8b11422344287d0ea1942684507209410815009fd3f47d8f99f03da7a4f29e33c076cea9d33a273ce51c938e710e01bb36c6c8d89af356698d19a0338660cb99331e62cc51873085f8bd1762e85ccb896c2d059cb29642c6580ae1572a6548a814e29651ca294227c4d89a9332624bc9712c2544a09392323a4648a91021c434841022023fc7e0fb1f03d8790f11dc3ac748e81cc390718de1b83686c8d71a232c648c71822ec5a8b41642b0558a914e294508a013e26c4b8961282484888f114224438861082003d0780ee1d8390700dc1ac348650c61802e8580ac1502904f09c1342604908a1041e83706c0d41a03305e0ac1382604a0841001c0320540700c01401c01800

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (11*i)) &&& 2047

private def guardWordData : ℕ := 0x423e11c029620423611908a014cc8c1b332220e107263f3218444c8083931f902c81263c77020e4c7663931b98d10726323ed60d0de004ab9360db06983307d83e4c6262f316754305498849220810408ee41517c809262a5832b71310b84c14609cc5135e9ae4d6a6b261f30e98692260e9072838c1c20df06e901ce1dd3f3869004c31cdd06a74bc1a1d2ce95748ba420c6c0160091c889f06282f39ba3fd1fd746ba31d14e897443a1e3f705782c8e020b105682a4e16708e8274047e6610e7f9c1b9f60a30508fc2fd97ea0260122fd17e8445224413e09cbeb8fbce0a702bf28fb2fc67004405f8110004843f9bfb9c66053035f5c12c4f504a5f6cc09cdabeb736b9ae08ae6573226093029804bfb9852fd1f3730397e6fb37e4be4bf66012ff97f4bf5cbae5c97e39623de3ed1df395c7e91ee4bac03600e07181d4be65f1039015c0e01f44224ba25cc04503781b4bde5ec02981a47ae6f71ea72ac0c65eb030817af552e0bd44b739490acbd342b145d0ac96d72a4bc4826bd1729cbc12d49698f1a59e3d0964977a58d2c51e54b0c78e3c49584aaa54a05094f4a739263c11df974cbba04d2ed5e140957832ec975cba87f3023066c08e0450218eec7725d31db8ed4dea3b11d78eb4de65cce3749ec755c6d1d39bc474a6ef2e55cf4b917490161efcdd9254929491801a5c71cd8e70019c3f1cc9bac72a3931cb70d47225bf2e0807c03972636a8074716386e1348bc01e01a3b8015c03201700a804c0225bc91696ec6fe3830058df46f63791bb8dd242120e905481a40570e90047fa3f804b2d75c1cb597040270120e765ab2d4969c6d6368ffe5bf400a00439b800808a000fff7ff3ff473239a1cccb4a5a2ffc7fdbfe9ff2ff87fbbfda5a12cf9674b2a59b2cc01300a1fe71b347c15751eeb7b5bda3d9bde55d01100a40532cb96512e0ab655d25b23d11e52c99ba37b5fdcfed963cb116ed2c6962ada16d08ed0113fac6ec3761bd808804ab748d946c63611b06f53fa1fd43740f607b1fd2fe847596cd1d48e84738db06d83667f3809804802a0130da91cc8e4471a38a5828dd6f2378c9700290148d886c3373011808c04a02508ba36657f2be5b72db56d8fe295e8d6069634b7f0bf825792bb46b23565748d146823426e0b695b42d9d6cc8cf46523266de8c4461a2fd1751a845922be3471a79b6b7511571a6450226e6d889544d4dae56c8968d0c68233efd00112d616aeb5795ac678b6a512443a21a33688543ba1d90ea86e959465a3291936e221aa322fca9584abc04e0271920c905b80260130c8c04e31c8c84ab6558fc70130c741b631c5a0ad01f8cfc58c7bf11f86fc27e08b69f80244122009404a02559fbefdf7c31718a84cc26718e7de4aac0440220ea3eedf7456f2b7c63231736995515b4adab3d59e2ced0a6fb9428a14109e84d426212e314db76dc2125090847954acc9666fb741f460a30883c9543ec9f68fb3953ca9a54a00541cbec5b5edb16d6b6ad064003951ca900062cd1758ba85d22e8595c5f5060828413000c9a20037d6808c5b4da8412a091b4eb275914a8804402516bbeb1f56b246d3207000cfa88bd801803a01d7d380762ee4b88bc8075e942c30110b1c03b1776d08075b402c37d33e94044f4700e81c497080f4063d14044b1500ea02901201d4028075f473653b84d9003a80738100762e46f88b98076534b0f156ac3403b1723ffa004df07ff3fe8074ff67f93fb1fd403a7f19b0cd8e53117015345be52f36294b2c1c5452945844a55f332943f79fb1b1cd8d5834d8001000f8b64a456000086c5ac0401eaff6c51f900106de007ca3c0107e03ef003d5fd1670041f6801f11a3ec8020fb000f3eb9f58d92f2a6bfb5fa6bf35e9ae9f399f11118b21f2cf946ae3559f24f9110c67a07014fe261013009801ef8a3511a859e0cef3e306e83721b80db86d83681b30d886c01391610d606ae2beceb01283d05140330d300200352888ad4564f8800800d3390d32a7309449254e4a7053701c54d802a3e09f00f7ed726b9be15f08f8353529a94d315800cc5562a40198a82970502019140ca19f000197bf80654b87b23da8064f680193419ec9ad8d6b0a3857403215d00400b8044019014ca1401027e00c89f8f600198a7453a29a0197bcbde5ef0f7700cc530f586743d499c8f50d6a8a48020034f753d19e88f4800800d1e84f4079f3cf12e2502d646b180880440198a40064f3aa4e0b900644e527f7b98065ee07943cd806549c7983cb0064f287933261e41abe78e014057405026b575056c0e278e3c600084d426a00c09a800478a3c19e1cf0a019524a921ed2cc46aebda1ed127e93ea91d5d07833bf0060c5c018316bd9800877d26b0008eee7763b98020ee400f004451228c00f572ab915c71456ad28f947c2640a528f6286d583b645040113533b349ed472a368a0049027d27a93cc9e146c7603b19d88ec276056e2b6debf277048ab68264f5e2fec4fe27c75c517ab615ae02851649d9a92d489a9351ceaa7576a24d466a0d42124091ddd4ad19192b4227913b50f34bc0f411508a08a627474c69fc4dda7d27350c44e627010d89b9d48ea074c3a7c4d0b7e7493a3c9ba4db26c935c9aa4d32677722b1d58cac55622b0da70008007b4d22667423a0b4d8458ac2117ab0404e026116817c048024013809804802401234d1a6473a2e3003ce6e739898803e4ca09c698b4c269ed2f115027225e732398c4c0ab712f3979ca0e4e7260093d2c02401289512e22580127a5085404421900944a9a42d200090855e92f480113d1c0e201225c1c34e14f450112ac8e100123838048e060127a14d1ca3f3460091c14e040128929be224c01292caa803f6a9e0094494dee6fd37c1bdcdea6f30091bc002534579b2a6152e1f079a87bc0246eb3751775a272570f5809c04f122013cd1000f12000ac95951e0076882a4151c0156879b8400e6de00ac95000e6dc36d005551911b0039b56234015367801cd9c6cd00a9b30d92f2a67f33f26873429a09af19f11118881ad0d646ae3559aa4d5110c67a07014fe16e013009802af203511a859e0cef35006e83721b80db86d83681b30d886c01391080d606ae20cceb01283d034e0330d3001c02324a880c400d38007008b390d32a7309449254e4a7053701c54d802a34b9a48d2a694349bc65e30f1753529a94d30ff87e003a1f30f7007297032e197007491de28f1300700394b86813430038d0a6830071a059b0cd70a385742ba00e00380b0044029007491800e67f33f8038cfc00e87a43d21e600e786bc35e18f0b00743c8cf067433999c8cdccd5877001c022f08332198ccca0070089978cba65c32d92e2484ccd666008804400e876996801ca4e0b905c401d2407833c0c01c65032c003949c6553298038ca064f3261929990647014057405015c526056c0e2645006991000264131a18ecc7200e524a921df8cc4661bbeddf723e91ea91d48c6343178034c5c00d316bbe4c560042628004c4a62430e001cc36015003c3a21d6015520a90147f0ea65f28f947c0e30a528f61cecbb30ac39000f33630548e5472a36871849027d23891bc8d946c6023031810c06602519a8c9de5235095a8c4264ef12fec38a1c25fb517a8b945a02851648d1954ca999ab2a0bd85ee652ccd2666ca308e046ddd4a2391928821bf0de50f32340f411508a039a1ba5df650436993f23050c43721b610d86d1794bc65df2f1435cb7e5dc2ed48ae455229914489e44d2247722845420a0f507283192e007005324e1ac5d32e932541d4a0b07683401a4007005324d9225c72e30028b825c486a002a44409c647b23a664c8d04e039e1a45bc2ddc34cab70d22dc16b4b585ab00400480100122cbbb69db4050501487419200850081c8024eda866433d9050cd866432cb2eed706080218f80120040049d980be05e82f243801204c82ec1745952ca80480105942c893ac9d6c7b63d27e93f29f805a82d016608676b02c801121a2c716358ec58c0094324b12ed3004003001000c86348621850c085f95fe17a57c99595cc0110bb85d31a4adc4c4634003cada072014009004a00f01395acad50b92b1b19d8ccc65632003cac29e64f2a7913c600f013822c11408924e930c01e5600113b1c110087011020410002a2af9570a2a49c24e0088044027013821804e008004485216e008631c8553c0008762156a4290b500415498c202803b80a00ec07576181d4a9f0b22a51520a8c54229fc2b61570aa4eb00a80469d58543b00a7a53829b94ce42400727d0038a565262910030a4251e0064844a34ebf0041320990c5928a1440a1c00e286142c01d2104e731580b000e284140a14c00e28113fe14600d27f13c89e24f0276801c01909e84f801c018021010a71c094029014812404a9c5275935c9d40070009399882c4f270c26e134008005270d38400800542649c6008271137e12d20a84bb1358984d7904b12c93a0416248021890c44623802097120862331166504a9004935a12a4d426713349984ca261481e64e008005424c97c4bd

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (13*i)) &&& 8191

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 8191) ||| (unpackChildren k (bits >>> 13) <<< 20)

private def growthGroup0Data : ℕ := 0x2c749f24914883

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (9*i)) &&& 511

private def growthGroup1Data : ℕ := 0x3000204010400805800080058a0002001420041000014040200162010080050900020014240008005880202000420101000234400400085100100023600040008d80010002140404000851000800588400200142400100021500040008d040100021410040008d08010002140802001420010800508001400085

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (38*i)) &&& 274877906943

private def growthGroup2Data : ℕ := 0x6a2a56d93e148b26e

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (5*i)) &&& 31

private def growthGroup3Data : ℕ := 0xba340174280265b40531580a60b014c9602450c04ce1809db42081260237c804d1a008df30164680265c4048348099720140d30736c090eb800b190242ae002c7c004ed280ad540119280268c8048c8009db0011cca0296ac059180099ab0140e105f6c08eed8808df11debe247464404ed88d09910123680256c4058ca00adb482fb62ba194d773392155b142b3620297c0052c80090700122e00297c404699149ca90141520238aca4ed880aded015b1a4c56cc048c9156db101424a0285d0748d91158b213d3e43aa2c88a65909e9924ca1643bd2c8684590099b422636844b6d00570180ae230172e00236c0056ca1a24a90102920246c0ab6e98092110171246772a4058a490f9b401715255b6cc74ada2fb1895f6152bec7a40563290d9b342b1524346cccfe54809a0b0134560267b004cd6008e1327d366026848856d980a16c214b660285bc048c880ad31014a620276cc0573680adf2015c8a0269440f0f61079ed1d6cd812563404aba1069ed2754d92f2a3482eda00a6740144680276b0052c8809e69013b5e0237b404ec680920d0124e20231b4058f49029b00164d24085c8052c68699720163600227b00569a148db2015ae00222b0d12e98088af267b6694664928cf9007c70012b60025650052d800adb0011b2002b2d0048d980a20d011c1a02583404f06928470014ada0256d0bd6f8165590014d0a52374804c998ee9f21f2b24027624a46f900815310b3a43dc7c804cd824b5b3291b243dc648044e480add20143243d86d0056b60f59b4015ade558724058c480adac013b648562b10aa5780adb2011b640298b004d1600a60d2cab640266cc684d980adcc1e2a4a023a24056ea008e6f2ac31202b73c77ad9808db3014b1202b7b00445480b1b2011bd20297a49a2d900ae33344b5202563c04af6160df326029a01c5c521cd9808d2c17aa9a029a30756c980a469014b243a694c046d780adb342b35202b24ca2ef6215a490153e802a85004717808e91014ce20269ac044d580a67001742602e7cc0552800aa2f0154240275c0052c580a570014ade0295c8052b880b9715beb58b7c6b09d45993a93301112402765004e3923ce12478be202884c050e6809e111c0c220275b404c3800a9c301751e029a3c0464780ba6b01392802e23c04c4980909301492802793405ca9809e4b2644a07ec63c04eb90db6301b6c220285b4053379314ad014ba80265bc04e39809deb2642de4ea6b0980c692a58d014c60029844943182a6533016c2602253c05b0a14448f01411ea997cc05b0900860a010c5402d7c0970f900b5f10141640292c006339145d2c0134d84c59b4970a900a1330118e64c89bc04cca0099540119580dc6c004ea98d0990015b1e5956c10acc800989404aba632974c04e998c99d326015a0227c4046c480a5a90118e00291c096ce980acac0123a20232a40529600a214196ca2022a441b128808d310149620292b064ea993a92d011a5a2de2b4042c7009d900130de0231bc04698008dd0013d200219bc04d17808d9342b45e8567c40425a0c5a50011d20023850042e82155732a5b1e54b73c61ed9009e120133204eb1c49409900a09401415a4d74c860e56808d8d18295a0297309aa3880b12f25b45e0274bc5fed800b13126445e02263c044e8956df1010b620296b0052d700a1f101131c0245c4046d88090ad01436202764c5dee99358ad011ba44ea64c970c9808cb4011ae00235c45ce56808d8e0113982e44cc938d6008a5425c3644b86cc5be9995bdae0132e00247cc042e6008d6c013398b2663964ae6008c6e0138de0277c404f17809d6e01432202874404ec780a1cf01431e0232cc0425994486f014b1e0272cc05691a051d300e94602b1b44f4ba20415300441e01e62d016b98af92300f32401d2b403c450074af00f11c01d2d1f40ba00a87400441a0271ac566b98074b2155aa602e5c8f62c580846f0168de2ab1bc556e98022090044146421c8fe4391909eb150b9e02152c04e37009df301729c6421ac03cca00a86e272b9629ca4c05cba00b9f40172e602e7a805cf717f86a0158e602d48c5272980a86a00e0d401c1b8fa9391f4e7203541406a8a8b063980b9cd00db2859c1a8c3ae78a1954010b9a022650c3aa792d873016cde7b69c805cd48064ad0043d20221a80443709ea900158d21841c8302398068aa0128e60084a80109700b46e3ce4e402a1ac0553189b96a03d8d626c5a80fc358021f200c32202e24004c3580b47301725461d1cc04a3a149c6b00832602d1a828a35896c723b2aa4765648ec91908f18a0be4a20281c4248a604918f1252a40221c8b06c9808d5309231c02364805a390084721268e67199284503912714c0114d85bf62846b0988d612016b284f37300463a13cdec0890e40086b005126135d4c2f48e60086a80473500b58a0140e60a61cc14c3908d98a011c542286280484600a08c118b140239289d6a608ba332e8b1400f2c4456c880898a38cad802553004745009dec00436202e53c05cc7808d52013a9802762843e399c658a015ad402b5380569280adc9015ba671574c0565688597401595270e54c00f07804d8b016a5a7095cc41e92804d920090da01322802437804c8e0090e802272de7cba3cf57401516802852c00f06809cab057ae61f654c058b900a1522ac3160212bc05a5787d8af016b9602a4bc96d2987d9d3003c1202b54c00f05004869015bd20218d03dca787b9cf30e95602d8d004eb79300af2a5aa602a52c044a580b5f30f2d2602c5d0058fa00b1730163d402224c04b4980b1ee0114e802a2280551597f8aa01145602b2cc056c980b525015ce20255cc0444a1b5173012a680247c439f2980a8aa00b9540172b80509800a131361ce46c19c8044a7008a120e24141c48a802a37808a11003b5e0252d09ab3899aa132c196602d5cc042b980b1cd2624e256e9c895336954e6f0dace2025a442b73906ca6d012d1a0c49bcab73880b6712e8b940289c49a33692da6f016cda59c72804f36805994014bda61d748346ea00b62a3351541a05500431719a8ae01142861d5489705980b54b2603da58374c043299a1e72015a5a02b524058d480a12d016ca600e1b4044b48088aa01115c1815cc316e500868a0c452002d72401c3480b5490159281842c8a4f0880896e0c096666a7280223519a9b201296602264c05ac912e153003a540074b804d0992e1d3016a9c02d2b8042e5010653020ce46599c804b3900a65301695402a2ac0533580aa65016cd21685a80f65585992a03f2d41645a80fc558089532aeca61604a80f6b50089ae006b2202d9c800ef9009692014b9a55b94c04d4900968a015128025a2c0584800992a0129200262ac05a5980b12a014464021744c3a599875330143965272ac028c98089520a295602674028059182552304b646088c8216d50089f301426412d9441f72880a0b1010a64124534248a70095ee09235e11f54804459160db3010d2202954c04ae78491ae2fe46402d548052d900286e016964025750b06b98084b2011364027a34048988488b32ce4940f12c89a2a6808a6d016aa85bf6a81fd0983fa12010ce40279c805ada00a4b426b3da0215d0042490448b20114d40076340512693154d2f49665e85c804eea00a66a003b1402d73c050598298b30531640277b80511980a173016c6002d9401fed500a62a078b5402d53c0484500b5b2014b5e0242340504500a08d07ab540299280524500916d251a9a029a280143883b892016cd40ec8ccba2d5009094074b620226a805b2a16716d012a9a0277b4a472800b494013ba60285c4990a7801d9101241402c53c058d7809a8f0144e40252500454900a552250be002882804ea693220f013b540225a805ad78338b32ce3540296c4054928325ee064b9e024244042e7803cb40090ca028a4404b4780897225c4645962ac0551a00ad910112a8028550058aa135e4c26bcd802a72c054b880a88e01511eed6a441634880848e0152dc0255b09d7198048720090e602695001e56148e530090d802363ca22e7809dcf24fbdc0217b89cac8960d53011926022644ab708808a51015322028638971390092300153200086d000eb7001d6f0060d85128bc054f280a9c52893e600f2b8a22f980a9eb2a23e60237b0a2ef9809554288c5e51293c0491900a25101091e06a4c804eb6009d8b0113a602a5b0046c580a1d20114260228bc050a9808a33013ae80279ac04f3601a93300795602a62c04f298092050043660225cc04eb980896f0070e254492ca8915945e2c00795e00d250048c580a18b00796651f4c404e928180a902f9520228c804b1a0021af003ad800c1c804cc7942a53006aa04d69b8a13390089b326b4da00d5440452980348d028aa64e292c94d2880896c27d31600b234096a992724c26b31c02974894d3880a48d00429600a1c80143980a48c0042984d6734012568095ed24f3a04cf6c0010aa00896d014d1602595000ec780a1b30133a6024848049098092510113e04a1740046460089cf

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (23*i)) &&& 8388607

private def growthGroup4Data : ℕ := 0x8423e106f83fbe0fcf24aac928b0130c04cb989ae624b988ae620b83c2491c933f95d3c934495d3a923f25805082fc20bf1745c1d0d104f25d069230c88c09208a482091dfc484b14cb148b8d22d344f5298245cf5173cc4894d162b1ce922a9b5ce5209344884925194870d823cc99e98234d7cd30e3c1cc7273149cc0d72fb52fa5821360805213cd2f3005fc077f0212c094e9806c52e4572b42064d9793605a920b4c82a94b624828920925ca2d728345e924b3257989183c5c9b15e549c9c94b02481c9726452ba9275b1c9714ad24938940b263c31046a579094aa252a71206452a294a8447a9117ba45a4901844438d72241c87010c40804d1facc7f721fbcdc7b071e407ed301315c7311fa25c7111f6a4add125c41273071ac126f071a407d295d5487d1113d4c7cf01f341c6301f241c5b280acc7bd01ed41c4d0712c1738d493487a724924868528e6c4795049041c39048f41c3701a13478ef1e334782c2622496cd7094a37f0803444a8d42b2426691d9b4cfe91d8a475f34863075cc4853c75cf17a24cee948330759248245c03248125c0126fe35bfe95c349bfc91ca4872911ca40728f1c5b56f721c54071301984870f016ec870cf1c2c56f0f5bbbc700f1be2dbd8f1b93c96c31b80c6def1b73d1cb06f4451b706f02d1c306f3c46cf37f34dfcb35b948660f6f0c4661346c3e6e2f5b7b5bb726ed486b131abbc6acf24fa8adcf4672919af8d7be35b08d641182f4643d18ef6ec406a0f5b1be357141d3c69c546041415045f2d17ae45e4235505a2bd172b45c3e352f5a2c1fb517ecc56c1119541162f5afc465708d1bd15b16ebc96bb245531ba724544069914534114b119844695245145ba5242da513eb44f3d13af44e41fb108d1456aaf7eac1fa900e0c069125aac4674c19cbc5d720e0c96a704474511b2191c9112f4453db9b14444861d28ccbd0f8f8cd4461cf19a3d101043f410ff110c450fb1199c66d4f5a74066535a6c169904372db8f143a3db951197cc65d0196403b105a3c232af5a2c49b29194310d2c6e1b50c52433350cb216f49068c5a24864b243045f97142f150b6c275250b65267b099e59574c64331904c0469013a404c94294167316ddc166f24273d66b14253db7506dcc1b6f09b44166527dbc814f0168405fb1017c5082f11d44142f17e3e304f17d41f65017a4094306d7c012ae04ab0970c172c85d92415b654721714505d0171c505b106d45652d170c85c125944904f06d4c094ec8be4164f016acd04257d4b459f11693c5a2f167462f50166c459911654563b240b34a24d94f39639394f296353162cd633358c4962f358b4c58127d24c57eb40425b37240325623215a25b34f5873d614f8b8b5b32f3ff35b30f3fe35b2ef3fd2db2cd6cabcfeee154c4fd696c93cfe6a1544404299b0c5612f012a4a8832b72c04e36c63d60aa14ccc53136c4a9b10e0354cfc696c3bc3b4314b48fbe912824fbb112845b08a1312db06b6c148a9236c0c4faa96c0444e72130c8fa3214748f9f2146c8f9b13e6480d5239fa4d6236bdc22c5014629af516bcc8f84f141395f2f3df3daeb06ba41ae5012cae2aee8ab28f732943ca2a8e8a9a95e926b7c9add00c98dadb20158cf5ed3d7426b5013d40f54e13ca55dd03d43cf4f09acc141c35298dad126b3c9acd26b2a9ac4e6b249ac726b0484d523cd44f3327b7c8f2f27b748f2b27b6c8f2113c944f2327b648f1f27b5c8f1a31352cf16913528f12e3c4426ad03c32dabcd3c229ab8d3c134f02d3c038eff27b2c8ef6d3be344cee3bd38ef2e3bc41ecb03bb3ceeb09aac04caa3b7ba288e0140c05436acc04c4a11d28ed6a6abaced12570c84c127b10e280b11e0c4b726aa3dec036a939a9af129c44a7212549eb31127c55a6f56938b7e36a2c805a36a0c80463120a8ea2a2adb09b6a3a7404731565c8e96e5663c938a3a40e696b9a70ca2ca3a228e872116c9a6b169bc4e7ea02fa8e7b2115c8e771699c8e6f139c49ea5239b49ea32399c4a3cc69749a571696c5a551395a8e5aa3963c44cf39540e531694c8e3a969444e4a39a72c443211149a4f2693481a6c110c4445138e4269305020d57a3011a8044392f38435255e4e4bca0fac9573310c4d57110944956d355ac95693559cc42327a34c420b38325a37238225549210124e029551c9a32f54fbd536f892343f490fca5a30f0fabde6ed37b35a2ef37a35a2cf3792da2ad0b1bcdde53772d532d0933da28d31aa9a24f54a283c530efcda1ca686a951ae68638389337025a16f0ed14db090ecc8db6909524db310954543c968328290b682ac3a53369280d0a368380d0e68148a925680c4d969680459ff288ca4a4700e628396a0e638396e0bac8390a0b748d7f20e348d7b20e2c8d77135d48389235c28387067bc8942e291b8d6690e128d62535824d5f167b44d5a9356419e10355259eb1679c221502aea8942a351c437ca679459e31677499db153bc99d9267428d35225c394ed2924b8332b34b3d9c50670bde32f78c3d9c0f09dac94d187f3a1faa3464a491287dba1f4a01124b7e9531499b9266dc0326566d40aa0966cc8c849014a4cfad33e4267b052cad4b0b0c440ceae0122430a952b40ce4f3373cce30878c14a8d66b34cdb099e4141c552994042a09328206a333299a8a668c99a12667c8cc2a0bdc8cbee0bbc999ca665b999b26664999320af48caf132b49e05232a49e03232949e0120b1c8c95132744c9b277fc8c96b0b144c93277f482bed323142bcb663c8c86b0acc005a932038c7f099cc0066d0a73598c931d2d98ad31b281b0d0ac35984d268acc66d31934c62e31849df12314b4c5b031645df31315442a1231438c4ee31341df103123cc47099c40066e0a738298a66024296b01528c32e87438050965ec0290a08428c22a30a29974b307c8c22b3064947520a348c1ab65bc828b277a961c6b08594281209fb996af0413dde65659b995cf098c4263208fc804aa097441c52776442532052c824f1092389acd0923c980d513cd450f512b944d32df9594d201695945201494222a0864c219264f3993cf2f228ab6d253a8bc30083c542b22ef3942cf268a8bb659972e66250132899ea2ada8baaa2ea481e1264a4592d101228b9ea01c28b9b2074c8b97164948b92a2e44541312e0c4b8af64840b8727714804b02e049dc3201428b7b1645c991116454590f12dba8b60a291bcb64a2893cab70250bcb62f06fbcb5f02d74590d22d02590b12d516662b069481a92642499072013a81a6d069441a91069a8b3f099641408550194052a01128044563f2d8fab06144154b01194b26c2c94417312c830b1f1047c58f1263bc8b17163ac8156b86444156c639c8ae3026aac1451012cc14304f638adac050413d8f2a9b0af4f2bcc98db2766c93d0e4f43caeae04c3c12ee2b92cae1102ec412d10113804b2012b896ce85cc0ac702b444acf204a48acb12b24812722b145d99190b39d8ef2af30abae011409aac0114616910141405652ab480fd22aa480f72012bcaa3163144050b2a72ca9ab630318beb013958bcb0122ca8ee8584215ee2a22c04eb0352e15ce28bb00d4c272ac9f4b29e2ca76b29d313a8e03348a5eb29b2ca6ac29a380d102992ca62c033b93a6c29730a5ac4e9380cd029530a52f2943d8b9001524a4a962dc0a46c01440a42c2903c0cb001514a3110324c0c730314c0c310304d3a11013b004cc28930a26c28938048f0143ca1f062b44a1b002c458af102dc40b5302ac8a0ec2834214f04e62c940b023c2148c629c49ecb850ac9f90028309f7175e44046b629449a0c27b3093cd268b09e6c010b09d2c2783c9df085041392c84f30940e01230052c2743e13af25035882a010add6f2022b8044b2704a417284b40087326e45d6d2253318952262b09acc01430042d012389a0b2693407700113499ed01334994c26131886b4de44992d6214404cf4ddcc98ab0143404b1012ac98314dd4404ed014ac974d25bb4072d01c3497314dcc40452848b4044f25a30966e25938962f9933c06b301a4895ac2563a120e255453711012b494eb2533405112522c946d01234064f01240050e013b804ce012b0044c

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (18*i)) &&& 262143

private def growthGroup5Data : ℕ := 0x1325992004020c01700a002800a00b804c014005005c02e140002802e0110050014017009002800a00b805c500005005402800a002802a013005001461b009c08800600b805c280003c050026140002802a0110050014015009002800a30c404e044003005c02e280001e022012140001401500a850000680a8054500003404a38f008041e025225004020f0128a680201078094562010083c04802614000260280130a00011755bab8080206809804c50000480500242800020eab755010040d22500b802800a0ac405c01400508942b114000280260140a000031c780b802800a0a6805c014005071e29a280002802401114000030128094090009009404a048004404a025024002051601380600112ad8088810008945804e0180041360027014001aea7014910001175300a4480008009804c048004404802402400242f12461040005247923082000280a40520480024048024024000a0a9113812000d275145c0a0006009004830000405f2023004041e0fa014810020c4a29204120009960c04c090004c04a02a0410026bdb23e024001301480a4090002929805021000447002de0080428517013810800c2c1a158020088160d0ac01004449704b80080824e845fd82400132ac267c02020480a08b0014004dcf6452028002202e017012000d226112c30000a1ec40524080024ab07ef2000812449012800841373b008822000800a4b3400a002405259a021001202b015800c00501480a001400480a405004200260930480240012029014860000c4c2a61c0900099560044010102404c0220480016024011044000b2c1a61004400980a8054048001485c02204800240260130120005011809c09000590c00b8048002c85c02208800244a10120400110262008c0060088e912f6110004c98802700180223ba1f28120011012009009000800ac056408004005602b220002002425090001100120098044007809004c022003083041940800121c102b800050901290140002849a252d6000142494c02811000220252090000509011009482000915b8748120004897096809000249654b2980001142b1a24200109960cb06040104d2ae7ef0000a123a41d20008412262253406000880ac048014004004c026024002840a015810011020500ac0100880b785bc04800457800281080022bbf5df0120012203008811000790180440c0003005655d00c002061a2ac00005092ae80ac0a000800ac050014004004c02602400260500118084013028009c04200980ac03e010044128494502400263eb1f6012001301180a5020007808c7e4810003c05202940800180291f8204000c1f70098010084808c04e048002497059a0880026bab71980a00122cd00a4050004b8c805202800247484a1100022027a13d012001101580ac09000699fd0a8010102574002605000243dc1f080401105cfae800900092e7c04c0a0004804c02602400240230158140010015808c0300080f707ba0100440c340290140012023011812001001498680c000480a404e050004805602b02400245531e9010041301195600a0004956004e018002497001f210002449d1e7002041301280940900098ef877a0900048772342048002402b015812001101580ac08020980ac056008103405602b020081a02b015802041325300a04080088090048000142404602300a001e02301180201056fe8ea48200091fbd0ac00014247483a31000426517013810020c01200902001078090048c00003ca460281040020027013830001101400904800080e70a88084004804e0260a0001a0270138a0000d6f70d8c0220060e10050008083c046023202002202a015208000301700b8c0000580a9fd8800083c0520290060024027013860001246e0d94400107b7886c801100311b48da001022649e24f0060013011008804400799a8cd4180004ccd4022080082466a011020041201680b418000880b405a140004004e0270c0002802701386000131aabf781001088d4dfba1000840cd466a0a000200230148060013018956c500009970869e021004116c8b500088224a14598060010458128403000800a40580900030044022004081a029011090000c2622294140008808c056088003412a58301100263230130a0001319f80945000098bf85fc018004004c02600c0026512012041000f0110088002209133ca2c018004004602900c0024023014806001143d21e800220980889a2001103493802200088184a600f888001143921c460000980b0056018004c058029008081202b011802400501280898000090ca464c001104c0460230008826862176002040d42c215c002089808c046140004c63458309000263192c1818001301300a050000a148c050201004093e56f0010426512012040010f29180a044000836f493c002044ca24512014001e02201301080111890c440500081320990028003c9424a1014002030317f850001017f21180240080bf908a01200405e62fa010042402825318000111798bd0010109009404a028004ca24024090001e512012042000f1738b70050006931105e08400449704b8204001c4a1012041001025b12d8050007809c04e300003004e027180001c4eb279808010c011808c60000a0141046050004d03a8200140022245012100010f01200900100878090048020043c94c4a601400222ab015809000a409204404400980a403c00408440562ab003001c80e406808801301200ac0060018090056021000db382ab020021a2bc00e802041115d0074010208be81e7a6000051a342b5021001a2af15798000144018ac000600780ac05c80200390045a5010801e2ae15780880141570ab8c0000a00ac05c820002805c02e0120012027149841000e0170074008204930c9ca020042c9ca583002022629c14d811001314d80b90001098781f2a440002cb067e902200265833f401100133f29f94088009b619b0a004084c01000f008081e4a02b700101122b699a800808717f8cd400404294eaa74011001a02e01730000113d897f84040089ec49862200044c847b1018001202e017008801113d3e0480400709e9f02420002832c0292008006280015904000b3d89908024004806404800014244ee17f01100264bf25f800410b2ce167000208500b805ca00004cbfc5fe0008214152134200800d01700b800c008130c986001042cb8400808800204c400402400113b8130c002085966cb060000c4ced0cb80010216025012802800e09685f0014008896027002800284ae023004041475f05308040113af029820200900a005000204444a40230040414f5a01104001127ad8088200089008804400804480465f7024001c0232fa80a000f011003c004207008801e002103c05aa220810018023567842000a01080840c0006008c0460600048046023030002600838c806000a0110088014008809446a900004804a23550000224a6007880041111834ec21000508c1a74208002894c02d10400224a6011880801169c9764050009809001e001104c046024084001421f0110900010013803c00420800a8138048004094c02710400221f6015809000a01280940440099c48e22022004c05201300204224c0013810400d32119080a000480ac3ec0060038e1870b0110026024015800c00501200ac042002b4703ec040103441a012004022220b009002011179f3cf4c0000a00b4050a00004c05a022600002402d016814000b26180a4050005930c04e028002c054028500002602a011300001201480a40a000580a498600a002c04e4c30050016d1a101810800d2df99a8048005009c04444000343fa1fd30000286ff0ff000c00f01580b10040071bf8b4a021003c3f81fd01100281fc0fe180001401580b104000500a00540420024050028011001e511014081000f28880888080079874a92102002cb0602701400164e52c180104130f287900880098790058800084c3c0f30220001658337401100132c19b9c0880099b88dc4044004c0480281800016d08683801021301680b408800712e0044440004805a02d011002055b2ad80042112ad80a0104008801c02a010043cab6028050002255d2ae800421025c06044800099280adc0041048a22022022002402d262010801101699a804400815b4cd4004103805a02d01100244a601409000112ff19a800820500b405a022004405409c009001e09c01500c000f260009c084006a9d54e8022004405a02d600001c021010b00000a2c1966c008109a9c4048104004805402a6000022a6f014081001101500a980000929b4052014003c05402a600001aa6b013811000d01500a980000780b4042022002c2ec1740110016024011000c00d012008804200680b0058c000044ab05fe10100225582618880011321156006000480b00580220044310f15201001c18878a908000a0cb00a48020028654056410002c32802b20800164b825c00880120c819080060069560c84012002494c02b10100224a6015888001101580ac044008009001c000142405a021011001a59c01100c000a25300a444000886002fe022004c05a0210110028026012060001325f92fc0022059944ca20060048b3859c000881402c016280001331f18f460000697f8bfc001102898a63821000244d131b88800130a9054d00800685482a2802003405802c00300204c3261800440b3111884600007160c9c4001084cb8400708800204c4003824001128f930c00220580a004a022002c05602501100165832cd80006132508090240008183d970002102c93e607220001c025012804800e09683ec024008927cc0a420003c2721380180014136014804020a3008298402008980014c1010048050028001082212f014804020a2fd17e42020093bb40441001049ddc02208008241290528804011011008802020900a4bee05000380525f5018001e022005000810e01280a14000088094048900004804400a001021e0210108180012016a88820400680840420600028042027030002402950f844000a01080840c000692e0044400084805a02d0300024029014818001201480a40c0009927c044440003893e022210001e4b825c018001201680b40c0009967000e0180028044022009002202507f240001201283f9400008929801420004441e4c9a08800140f264c884000a25300b4420008929805220200440500241800028c982ec80c0013012002800208992e0044404004897002220100240ce0110900010013802800408800a8138042004005409c02800204a60138808011253009c420008804ca32002084c1980cc03000269ff004014001327993cc08020627f4010030004ca884e501008169fb0040140013272939408020582cc16e104003010c0b608200180b2015041000c013803d0002073b540240010431da801200082160760098008213056004c00410993cca2e0a000309e64f30600018028007880040f0510088410008960c942002084c01000700a002602202f002021225080902001080258ada048003812c553014001e007006001010c004003c02020980900449000048050022500002202a011201000c0118089010005801cab6060004c94c4a60300024ec504101004092ac12e0a00007809c04e00c00480464fa024001607903c003001203981bc08020601b40da082004c0d806c041002606b0358208013027003c00420980a804600c003809c00d001042653929c8600012012009060000714b0a58300004004605e00104244b80111020012011817800410881580b203000480a4c5508200244d6006808020d281803800018801318a210800489ac00b010041a028014004020e250135802010713149ac02200489d600b04100264a0250004020e75c0020404009bae8010202004c0500280c0001a4dc2530400212011808c60000980f4010042004c9884a61080022008004800841201480a4020105930097e004083497002220800244a9254801020d

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (53*i)) &&& 9007199254740991

private def growthGroup6Data : ℕ := 0x6148091040005b0a0044820002c700553420001ac26013200800b61280a10040058094aa680010345bc553420001a0250112100011249809d020006123c05284000449220294200020c103f7a0400106079fbd020008303935481000406ec4a9420001802524ea02000f01292a5020007ba61352410000c892029404000a480014a10000574d93a8810002912404c810003dd32516220000a47f013204000c01b97ad020004ba49348410002e086e934010026c0474a204000b601b009100009af6d804810002e0ccb30408002130b8322040011984c18502000811e08ec81000408ea473408002105c8fe204001082d26848200089190b3480004420aa9a02080021057432a00021382c919d020009c1608cc810004c8c859a40002223a5015a010011012918d020009118933a80100157f499720800124594caa0400135fca6488200081151cfc81000446a4451420002045773e20400111a9114101000811548a281000446a4451420002235222820200112231119010002911888c840001404a02240800200224c790200112211275100008808931a4400044884553440002243d4c490400090881a250020028094052801001404a5eb4080012437736102000f5f5261882000610d5cd444000317d4986208001ebe973420400122198089020002afa1ccc8100048864022408000abe54c190400115f0946882000841123ea81000497c51f4408002537d72e900040d82095b9400002c0f4adca00001404a028600002042c24e102000f21512d888000640f17be8100042078bdd40800204285ee20400105eda5e88200091090cee801001479c3a440800204184b8a0400095e912d88800060cc8aa684000317a05534200018332011a10000d199009d0100068f38050810004605802840400131e430d10400118152158800108c0a50aa40008445e80224000812bc724e180000981200a1000086809480a810004404a4c04080022025015a0400111fba5250200060fdd292810003e040bb840800210205dba040010973c07d0200080ff4d1260000447f868930000223f7011202000f1fb80890800060094052808002404a02942000120251f9a0200090128fcd080004aebc7de810001575c7ef40800223b52a9a0400051da12750200028f6c7b8800044077c023600000aba808420001101f114490100080f889d6840004174c558204001eba7015a0800125d315608800060c3804488000487c0022440002427a011200400503f95b94000082e6924a41000423a261a20800211d030d10400105a8a49c8200084b8972c81000425c2b97408002007f42b20001058092e55020008472924222000460223cc408001f01018e204000c19c21590200028ee90ac81000165bf1c6202002002528ba100013012809d800006009404e810004c04a51740400263c31e1202000d012808d020009c01d0ac40200457203bc40800243b733f900040f5c79344880008cb7171c80010465b6b8d40008223b733f900040c5c613448100088094938800102404a49c404001213348a104000c96c80ad00010980947648001024266911208001e0251d921000095c5a434820007ae2d216410003171467f2000424b8901122000125c400890001090ea005280800245f202942000123a71d320400125c2b7ec802002ae10938600002404a49c480001e02524e280001001280890080080094044804003c04a022402002402501120100110129dc10080080094ee0804003c04a77040200240253b8201001101113448020060e211eaa00004004a4a940080192c35baa00020f0129321010006809404e80800346e60284100006375260280000b961009d008008009005090000406d08e040100243441b320080125b992d88800058088938402004804a4c040080192c0013a0100115b892708001078d711ae8001049fc68d7420002435c37720004137ef9bb9080009adac04488000496d40224800024353335240001095c2d910400082d78044801004947667f2000424b5c24e10400098d22190400204851469a80004256b4022400082433f1a0a00801319f8d010040098b2467a804004867833b4020024024014240000f19b16550001078cd50ac800083e566fcd4100022b48011202000d5a480890200063f30a4640200442f055d4400024b2833f9000212414a1904002048b79b84800103404a0286000012868433880400c01295750400090094970c00004004456f200021e025012200010f59c01f51000090c40044a0000423104a6204001f187253108000f8c49298840008461894c408004004a02240800222f16da300001201280a50100028389b64c00004804a029410000a2f06d81040005596a0e08400068bb5b5c4100015658837204001b17f6d6082000e41a20cc42000645f9b542200030cbe833108001cfae24e102000d0129275010006ac8904441000405ac050600001b2a0004220001394f80211000098ab003a400104856401d2000824b1b38810080126cf9c3c8040070b1156e802004804a2ab401001a027155a10000d01280ad000086ca766cc804004a536028400801f299014200400f7ce00b5002007be6c042801003c3e40224008006d943fc08100036c9807480020486f4044802003db227f41020006d9000e90004090de00890400078a8c96c840004a52656d40002162a0293a1000037cb9468800087ac0801e800100e52116b420001606a011220000a03500891000070a5cfc4402002651c7b140004260253b820100090e893890000853cb001e800100e51a022400042429430e90080097c91b28900008ca322cc48000465171652800020f8c3e912000117c59f40a000084d70d4a220004249b35b202002228b08b208000a14292d9080006b5d8ad8400042804a49f4100016f853de900800f7c21ef4840007be18f7a4200041f047bd2010020196014a0040030cc1ecc840008bdf804482000483247b32010022f7c011200801252d99fc802001abbcd00410002e29466711000062762c1a0001121278085000085094005a800043a504a5040002253583b8908000a01280891000018094044900000e6ae771201001caec324180000a94000210800092bacc90600002d5d25d1200021a152134200800d573152480200684a0ee84000425ec6263410001535425014000108a1185840400585144aa800042ced4612100801425f3b22000111098354d010001ab78e32820003c26ed514010006add38ca10000e12b1d750040088088b06c0000304aa4b840002221306a6200800356c9c65040007bd6ce328080049eb47194010024ad527a108000f56a15048800073518eb0202002c49c5bf200022224c3ab202000b93ac4d48020058928938c00002817aacc48000062423aa200800b120135d4000051d34e98300004047d135240002210210fa40000f080887d40000780949d6900002804a4eb5000014025013202000f0111d1881000783bc044808004445e740204002513239f102001139e17282040063b8c0448080048e6a73408400140e800420400100740021020007809493a8080029ea00224010024f4f2cd900801111383918000052afc9904000845e9c51121000220252a9a10000c9314d308080088894b4a80200304485174040015260003a20001392f801d10000987dc02440004484020122000224aba388100801268f9c3c804007085d56e802004804a1f6401001a0270fb210000d01280ad000206c976690804004804a02a401001b25a014200400f92c00a1002007bce405a801003de70021400801e1f20112004005012808940000587a8024400043552c4e2200081e1e7016a0100095488055000082c95623e840002c3b802a40004141c4011220000a0e20089100007076cdbe40200243b002460000241d8015b00001292995610001098094a3e80400243a24e24000814f2c00aa00010553e1b4c80800729f0da2404002a4a402240004241d030e90080097959b28900008aa24044840004a4a111724000220250c0a400010927444ca0000800943028800045e486c02400022f2135f14000108891ae4440004bc88044804004804a5a5401001d10d2df920001153f97449000094d00d4a220004004a5bf4100012a7d01121000110de966c80400706f0ade42000294f4022420002524d99f90100110dd84590400050094bfc802003833c4b850000220252dfa00800b04380890080050088b36402002d9ca69b2000814025250208000b0941a608080070094054c000035e36691201001ef1a348908000f78b1a44804007865805280100143306842100022198344108001178900890400090648d0840200443246822010022f10011200801252d99fc802002a968d00410002c042022410001b0ef3338880005012a82900800685f8b0680010482fa5836000024127010a00040a09500b5000207490d4a0800104a676559210001402501122000050128089200002cce8ab2402003949e6483000015241003a1000125269920c00005c8fc00e840004819a02a4080014a4a2e8900040d0a9054d00800685482a28020035488549200801a12831010004090a680a904000500889c44010029dec1494100015337250140001051d949c8001094394c2c202002c28a1344000816613309080400a01298310040058094c188040028288608400082213065a204000551a967104000784dd964802001546859c420001c1352ffa008011011160d80000684d09708001044260cad401000aa302ce208000f77716710200093bb4b3880200494545f6210001ea292fa110000e65397bc404005848cb7e40010442425ed408001723386c100400b08f934580000502f542c90000142265eb4010016110262a80000a2f0177c600008043a1b0480004421256e420001c102067240000f08083394000078094bb2802003c04a4a34800014025251a80000a01280990200078088bb0410003c1de02240800220ed2e8104001286a97388200089730b941020035dc602240800245be25f044000a019018510000783a000e80800401d0007404001e025254a04000a011166cc00007bb800448020049dbe59b20100220e5072300000a5039320800108bb74a22420004404a553420001b21f997901001106e969500400683709808100029db251a200800a023013a02000b0118089010005830c04480400440420224100016027011210000b060002102000982c0024400042c1704c440200180ae00920001124fb004900008927d4024800044815d0ca2010022ed5009200011205680490000863b50024800044813e02250000209eb250108000f4f594448800070278a92808004013600f400081609d279a02000b02e8031000088a7a8af0420003d3d2577220001c0250042040013012803d0002073b2c1249000049d940905000022ec9047201000c7640231010005bb1810a80010440f49dd42000129dc2a8110000903a1444880004a76c0e4840002d8ba540280001606e012210000c012949d040002b168a48208002d3a24eb2040020c5828a882000e4e79458810007baf801a8000841d7c00d4000422053253300000b0291388808008c83c01a402004641c00d201002204d253300000c02612708100089384010202003004a00840100169bf004900040e4df802480020681000108020031d6a0084010024c44004080800b25c00204040058088012400103404a03e420001a025250a10000d011002480020726f49965000035d6802250000224b525700a0009

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (53*i)) &&& 9007199254740991

private def growthGroup7Data : ℕ := 0x9324990100a0800307983cc040520000c93249a844841020c079926e116084083004a025017141000d24c926a112404083004a0250170a1000d015009404a014085210d0856178a4000f0130098054580000c04c02a0131c0000301500a8054380000c05402a0151a00003840c20185c510003c04c02a0130e00003015009804c680000c05402a015160000301500a8054700000d834025012912001160c809404a2480040ee09b1072148000f3b826c4360282003d362770072148000f24802a444e448001491802b246016001024500ac914058004004c02901301a0005244009890c0580024044025606b010009011008805004c0040044022012013001001100889083040041812c0c6040160005012920c8de09200509043760820120214751133d81600a10340480280130c040130112694044058004004c02c0130160012833b0160ce058001404a47b23e824801301980cc06605800148f4470237a12000d291948d3460480441d1f1ff747016001016f0b78052610005094c4a64d1012011112c91c08de8480034050025012a12000d23691b07d4610002404a02582d8120110012809405861000240480240120120111234affc8d0058004c72039001301300111c98e4c04804c004004a0261fc005011001300945bc21400508cabfe20a0160013829916dd02012084dd0ae855fe813001122f91796a604c004489ebf8227816001422711357ee19000507921861e4816001373c111dcee058004c9a24a622200502120120088886500043487443b015802050921d10e40560401424822411011864000f208104004e190003005602b012814400501580ac04a0190015cd2e675f3864001202e2f90862058002c04a02501281600052168b685fa848004c0460240119c000102168b685fa44800500460260131400110011809804c90004400460260119a000110120090048003104465642605f812011001580ac0500111030044022015a01401301600ac04e0a0103404c4c426888084110118090052202104404ebd7012038000c013009084220210440460245eb02a000f013009a3d804a00448382e620fa04040920e00bc83a81010265e841f20ea120009011809004870000512de5192c18c1001301480a4046c100044046023011982000942b008c04600814250ac02701381005091d20121c94481004861cbc51fb816001401400a0050104084880e028204816001101580ac050421001404a02b202028041301290108080c8004d77b1de5dd81600130110088044021104c7743e526881240131ff2ed976c14800492827ef4a0816001171d8089c740580045766bb35d918200055d8aec5760640001404c02600e013001149a24cd752301004dc603e371781a00121d3b8adc540c8004805602b014a0440055cea4a173605800487a2e211e801600091e7807c052430004804c3cd011840060c0130f2c052100183c77c91b1dc81600130158094788830004c050022014112000901580b0056058004805602b014894000c1dd8eec046c100048056027113801840d01483e80521400830050028011112000901400a00464300049c10e081db0120213705b82921e0081425c0ee05487810050901500a805440c003405402a013052000d291b7e012a6040040a24df7072141000f291b7d812a4840048a24df507211100112e123f5be82040840aa68fc6f9841020f2b723edbe408408489888fa6f8811021105c809873020c00403d20271cb843000f05c809872c08c004804e0265be850400c013809d6f828100300520297f90a4000c01300a004c2a0003404e027013888800d2e113a805200c083c9884ea014803020f478154d1dc014043d1de553477005010f01300980541a0000ce30511262803010f01412d9bd2404043c04e0275ba06100120140dc51d2062004c0504b61b5805010f01280a8052860004804a02a011a180012013009804a1a0003405a02d01287000131ad0d691a8023004c04e02701400884121af0c3c04e244005005a02d0128700012016809c04e062004005a027013818801101300906a418400506403510130060111013009804c610004004c026013182001001580adfae019001404a022011b08000b291948c69201c004004e023011800c41201380a4052003104868e34610c10600101a2008868a222004c6880221a188880131918cfc67e003104ca24024012041020f2b7224912202110490e6dbf29198800106e321bc9704840049b804b86df9280012013009804c20900400440220110024113013009804ca01004004402518d80a0214291948c5fc20900405fc0952c18a800130138098044a20004c04e02801122800130118b40044402085004e027013842010f01580ac04614008380460260118700012014008c0463400040628027013088401042aa154b06290004c190026013848010f0138c5004e62000405fcdbc59b02500121842cac60c03800146042fb8c285400100138088044428001508284442181a00110110bd45ea428005004a2f517aa0a001325336d8bd66100046300db56d990a001225080a404810c0040942029012049001001113ac04401410300462db01301840140108084042c200035f542d616b10a000d591809c04e828004c5a808416990a00141658b2d0320290044010da56d202880136cf3674560043003456c2c21608148009017007805c02a0044570207589181001401680b405a1000c2804a02515b981000e016802003a480104804a02515b981000a15907e0de2005043c5581f837c801410f13d099803a022102c55427a00e808840b01380a854a1000c38054025015040820e25c002004e180084c0500228b718100118b6b44552a062004c04800800788404110ee802001e030103c0100b7007804840f5452be95f612200415fa511149091001357e9444522244004c044008007884040f01400a1f1a184004c010028007804840f004009801e012103c010024007804840f53e2be95f60a2004c0441ad00d180041101106a0010441003450828401380a80130120090048028042c050028014004810b01400a0050030042c05a02d0bb006010b012009004800a042c4fe019014900050902a2bc55e242200440a8a5e578108801101580adefac20002805627f13d081010e01580adef6c02003805627f13d081010a13e89f004402204254ae18c13da00410b94180ac056e00004250802b015b8000100120064cee0041425ad24b8669102011201700b805c04408502def727b89018011130802021644200244e20080b6111000302a09c02d4406004401002d137811010900400b42ce043000c01002d136811010900400ac04c043000c01002d0b0810c0032c1a92c030012084cb385fe2ce020410a7b380b405480600344d226957380182103be13589ac01600384cc02e016801410a2c1a90c020022084c05402a00798004092531298e3260800455c013709b812800e2531298e326020045aa0d4f253080c01104880b401e048103825a091014040c012128824405010900480440210078024413011008401e003104c4a025005280281122f817cc010310004c05a02d11d802c011012809046e30004502f80c5016a8200111118314046a0200440500251190c00114011808c05a024043005a02d016809010a0110088046c040044a2e49d013832000a07000b401e0031040990028014022800f068808809e00e003c00ed2569202880130eaaaec3aa026004da3cd1d0ff010c00d10208504260520024424022012a088013016004c05802a0044044f4401104202127a18088044822002c05602b015a088013104081d55e604005005a02d016840060a012809440c604003805402a015002c00b016801c024480044805a02d0109088012012809440c60400284021f8378801440f0fb87e0df2005103c3e614f009008810b0fa07cc024022042cde26f1011008c00f52887b43e21220050050022891980040f0c092d8352108084e242d1154a818801301680b434644008380420210d0110020a012001c02a21004443ba00700a80c010f00382dc02a012043c94c028015090801101587580486400045514a7b53f04880105422a22228184004d50c5110e70910013543144439a244004c04400700a884010f01400a1e4a184004c00e02800a804810f003809802a012043c0484a10120c80010013009804c184003800e02400a804810f53e29ed4fc0a2004c980028014018800d01106b402260004440441a8003910400d0cd80940540a20050050028014004840b0120090048030102c044022011002840b0110088044028102c05a02d0bb006040b0120090048012102c322029007100050902a297d4be42200440a8a5e52e908801101580ade22c2000280561910c4081040e01580ade1ec0200380561910c4081040a0c7863804402210254ae18c0c5200440b92200ac056e00004248a02b015b80001001219dc01c00414241a20220c1809800d66992e19a4408104805802c01601102140b7bc15e0840600442dc00708591080090b6801c2d844400140a816b0b5101801100380b42d2044102400e02d0b3810c00500380b42ca044102400e02b013010c00500380b42c20430014b06a4b00680482132ce17f8b380811029df402d015201800d0aa055148a00608409ac021010809800d0a780b005a0051028b06a4300a008821301500a802a600042494c4a62ce184001151c04dc26e052003894c4a62ce1808011658b2c094c203004425602d005014010e09684ac050103004825812b01404440120110084014011044c044021005000c11309504a814a0121048be05f30038c20013512009404a460004805a02d085004c011012809020030010501f60c5016a84001106b8314052a02004405002507b0c00414014009141a3040050044022016b01001101480a405a024103405a02d016809040a0110088052c0400449804a9013834000a013809c04c28400281c002d005000c11026400a0050092003c1a202201d805800f25300a00502020845902c80867112000b63f8088026204084405402a009018010c0108086436068002c05402a015038000b011808c0460e000301510c7007890040e012009004808808449e6028003889000c28b80a000e2440030044c722508c00210637b1b89421080840134076013042021027d13e89f4068002c122024012838001404880a004a0e000500540250478188014011809411a062005004602327d10a000b01380a00541600014050081040023000501380880540e00014050028007300011201500400540a8002c04402a0079008414011808c9f40a8002c96c007264009401301500a8054038002c0a005001100d000c011808c9f4038002d89c4c300400c800b01500a80541840034986c4e00400c800b01500a80541840038044008011004820b011808c044038004c04602300480c041101480a40500d0002c04c4c8013120400f263931c0100c2004c94202a0148450010

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (66*i)) &&& 73786976294838206463

private def growthGroup8Data : ℕ := 0x843a6dd36cd0000321049b54da2a0000c1fc81400a084800420d6ea1694a12000d6053a80334840083180ce9c74d112000398511d88e684800420bac00600380000982e11a88d684800420b63a41d2380000982b2194bd6a10004c8ba99b4cd1120011982a64932244800407b29905f9a06000f01297ad7e6812002609802b4c5200c0055f193e86c0c100016602022011212000b97eb975cb8448003404a42b24eb02000f01290a4aa6c400032076e575ef20082129be25e12ee44800363da9764bb092001197d1868c34448004404a026013212001120e0b9883681010265e841b1b221200095e792e0adcc1000463ce85d42e88005098f313a89d4400142404a024014a10020c5e599dccee400142605640d42b20c000f4afa56d2bc10900152b895b4ac85040055e492712ac601001604ebc65e32120012813aee977484800457724035de228000b5dd2521296418003d77494a4a4114000c5daa511286448004976a9444a191200111ff1a24d1244800463a893a49c09200115da1b20d90448004603a93c2ae92004121a4009804c848004575a93b49d91200125d624d926a410044202c92c49791200111ec8ef47aa818003c7ae3d5260214000c5cca49d24a448004173068934490401105ca1a24d12410044239292148f892001101ba4890b4450002406e85a49110600091e49a24d12448004a01f1c68e391200101e4242123a450003078049c484106000f8e21365210218003d72490848c90280118e12421230250003172290848c91080115c7b845c2044010465b4b8e5c6a1200115c63835c184081046008e09489902020f5c59a252244001426006e06488110020c1d83811c064480026372e02484902021296c2e28044808084804a49c01130100100129270044c04003c04a49c01130100125c012e0044b0000416fe55b011260000f1c637c11f241100306f04d147610900031bb93451d8424000c6ec0226f5a0900038d7233119641800425731ad8d620600100128088046809001404a022014a0404095b1230896c420083d68c8bb45d900440f5a322dd16e40110416c28b145a106000f45721709f0110102634a8a94538c800105ada2a114c52000406968a424e182000d451a2850bc1090015fac6c836410600127e9ad58abac800049fa4dd15acb2000127e8b7416b2c800049f9f19d8ce10044125aa224d12841800156a849c449906000995a220e3344a000456a25b72db90600108cc220510421800416a087e44010600105a5008c052818004169659533f90600105a321b50da40110450c285f43604600108c937150d6408084a562b28011a020212431b7050662110031f928595a1b02000e18c06640448200831f7a2fe17f2a0000901280881c8820043d67c49e2501a00009189a150c346800039f711888c3a0a00100758bcc61a830001461630c27520600051858c2861283000141d630427520600057db13449a294000423064e741d08c0005598928507a412004230283a27a88600055979285076412004165cdb46d920a00127d820d906a4101049f5e82c415104041259520c505c504004164281f40f10a000f9b3a06d034428001503081740b88a000f8bc368ce2c424002825281500ea0804128bb1c4db44406003811681300ea0084127d08528412e000029f3e2050f4380000e7cf201003a4201035f3a80000e900840d54d1bf0df6442000c04a77000ea0104097cd0a7c548904002804a02d010a0880030128a4c054822004d5ff16a8b490880097ca80b40428220025f286e63f3911000e7c99b90fcc444002804a024015a0801127969f70fb64040839f1e59b36113000127c7966cd84540004a2c66b535a8e0000a57e002001e410103df165bf2cd940800e94506ba2c0c020039f12050028214000a94486a62bcc020039f1019a0cd2c0000a1230a24b4a842002c04a284144208800d14392a493e860002c506ce76bb908800d7c3b39cf864440034f747bc3dd888801053419dccfe601000d4ce67733f98040033dd1ee0f6e22200415ee68933b904800957b19dcd1243000262a2d6e6b8108801001cb5c5ae2822004629ecda66e908801001cabbd5ea82200454ae1813d6a00410b94180ac056e000041eec7ab3d5121000e13c166cade42200355da669334104800b3d11988cc022200342e6d5f6b09018011132b2fcc3c4050029484771271100410b93e1dc21d282400295c459b30d100410a87332f0edc402084947659b3b6901010a3b4b558c1c2050029ec20a60532c000037aeb52847aa000445eb8d4b120a80011156b12e00448080444488008122a05000a1220020486814002a4e85bf3a99028011939008847288100464e202211ca20401189b179cbcc4600049eaea1a50ca18001211d0020e94418002a4de02811c220401125c175ce8a30200301c65bf505240800c560166d918680003e4c8d2c011200821139816e4e5c142003004a02a015202800f110166c93840a003e256d2338b109000a0949c5c024820044a252713691101800e0459c500248020449e8014a104b80000a79e08143d0e000039e76700009108010d79d1be802440204355346fc37d910800501280b4042822002c04a54b009300010d012873c054822004d51d11e88e908800979800b40428220025e5e6e6372911000e7971b90dc6444002804a024015a0804127969b5cdac40408383a6d04681908800988c1b20d20580004a4a20260122600012793966cd844c0004950e5b42e8940801054296d09aa520004249e0260122600013793966cd845400049e465d92e8960001235b9ad4d6c380002621e6b535a8e0000a541001c02a410043d502523291960000a01280b404c882003a2166a7353088801054016fcba24220041e425bf2cd940800e01280a805482200364981ae883b00800e78f01400a0850002a4961a9882b00800e78e8668334b00002804a19d0d2a0880110d20688b7ea02002c34219f250288000b0ce339d9cc422004667c4e234e900840e3469a3cd1c22200414d067733f980400553399dccfe6010014d1a68b34508880105329a24cee41200254c867734490c000987c336d9bc4220040072cdf66fa08801187b33699ba4220040072a5a531a0880110c6966cade42200254ae18133ca00440b92200ac056e000041e1467633a921000e52a99c0cde422002c30459b2b7908800d52919a4cd0412002ccc6662330088800d0b9b3219944060044298cbf30f101400a52115649c4401102e47851f874a09000a0128098048980002d47859b30d100440a87332f0c30402084a474a3b016a00821251d966cc2e4041028c20cb9307081400a77a029814cb000015de0cab0852800411777b2b0222a0010454564b8011204041108b801c08280c002822e00708b203000a91896fcbd4412004645e022083a204011917008820e88100461b25e72f31180012774a86943286000482105dd003906000a91600a020c88100449705d72eb0c0800d07196fd414902003541059b6461a0000f910b2240448020844b745b92db050800d01280a8054812003c19e59b268904800f5001504024440042c18e027011310000b4ff14fc02442004313f8545009110010c76c1664b3046000313e80082c5105001090cc320b0e40300453e60082c410600104f8144401ea00103a18a5862c28c2001005215c4a925080041da4584051a4200104f79610ab6a0800413da581860908020f76896009ae60800393da57e85f110020e767b1c58e04600031da057d26b982000f76715ecaf4420083c0e45762ba118000c4f395bcade44008393ce4b62b6108020f85c15a4acc2600045d985682b29180011012a7893c284010253bc027013a030005011155e1664401024044555859910040903e1540aa040c003e65454c2a59110009012809c0548c000153b45452a1981000c4ec9514a8650400313b05412a0142000b85614f89f440c00380d202a011a03000f4eb94f89f440c003a15253e27d103000e76100a804680c003dd8202a011a03000e4e6b150a0a604004614a4c628208c000b4e59314940430002ca024d428004c000b99480349f820208400444ea27990c000b27c93e09ee1300031394c5027718200114e413b0940620003538c4c5262908020d84e139c9ce22008353884a0250108020d906bae4010c02004a41aebb00430080129061392130a100039382008014200820b4e013749b660008449b44d926c08c000b84a129c9a0210082d37c4d3267924000e8490020012202104640c008004900841101b12d800e488003c9564a8252844020b

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (66*i)) &&& 73786976294838206463

private def growthGroup9Data : ℕ := 0x24c125c2d84963c0000602a01500a8054780000d87ec3e61eb0d452800a30f1876c3a618145001461cb0e186ec3514a0028c34619b0c9860514005185ac2c615b0a8f00006009404a0250129e000037583abd84e1b02940016ead756039184828a002d846c22610b08052800a307d83cc1d60e1450014012809404a0253480028b814d941ed83012a003582ec1683d26cc154006ae0536507975490a800d012809404a02501188293139894c46620780002c04a0256090095700009809404a0255edb600012012aee404a0257400022025012b04404af000041d4a9ab7523a8c0b0088123491b07783ab240012245922e0ed0756480022bb98348b785bc64800447f50651fd11e40b008800900480240122160011238c1808e246e02c02222f222a4c188ae85800400500281a90d4989000880a0051304014116001125312993264a622c002202801400a00500491049cde98871d39b80a0284a621cdee3b7370060509046808885e02222c000b03f81f0e00700c4800480480260138098610088009004c0230130d001101d20091cbc0243800220e5b8f83969cb2058044004c02b015809889008812e00448561d210144120158f5079e423028882427a01403e8052340083005802401240cc54020680b004802481a8a8040d9798b9805e419424021233203f908004a314005205c1e10f080956080068090048024012388001101200ac05002b1340022bcd8f4b93d79c63000445e840f17a0bd0030284902d7880261fb81501105e1902c04c3f700e0220e45724129879e2140845c8e94c25300a0428108b9192984a601408502117214ba1c82e4002c022094720090007fe458002404a0250110a14092209c06c7e301a80c81601095d1ae89742ba50740024e2971438a12562480441c45013711b8800b0088009c0fe07f1df206400501181fc0fe3ba428800a91c70cb861c2e078004dc28e1670aa4680f000980a40460291dd0164005707b83922b1c0024882202b015808c056809103c05602b01480ad08220600ac056025015812441401200ac05602812600220290118ce066e01814247443a11d10e847800098e8004e39f1cf31100116fcc6e1658df43020420dfa8dbae05be6504083dbf31b659637c890810900a8054025010051800301500a804002515200060261ca8e50050a04084004e3691ca00912081078e4c7243911c80f000140138099fea38e0a88018027013bfd071a2910030052029014bfc46a0006160cb065832c1808c4131b301bdfe0b7a3820020027013ade46f2684004404c0260130de9d00008ada004e027013961000d0140dfc6fc37d406021e02401200906f4f00004004a02801480a4f0000580a004a027013aa0010b6f3237d1bcde50018a26022012809c04ed00042dbbe35b1adb7780c42090d7c04e0271ac818c01325c12e06ba02f0d10024ddd1ad8d6dbb8062104ccd466a0110088344009234d1a44b625b068800f01100b005602540d002602201600ac03881c004c9420240120090270008226513052344b807011019f12e1b9edce0038824dcc6e5a2116a401c083c66202319800a4032082c65d0e0dc96e410e0010013008c05602608e0020027013809c04e388003c5ec2f6191008584010600b805c02e0170f0001418f809c5dc0241e00026b421870c79f906a0002499118d0720390a40087809804e0280120f0000e1808c016680260a90020245253091405061400445ea2f517c808d8101070090048024012381001117a8bd45f002961004184a1014928404812c00409424a10148090258008008804a2d916c30a000d013809c04e024214802221e0ca8b20056826004843a02b164086d04c009002058c01d015821050915eac50576b130390006fa25572ab5558e0400385620080ff89e85480052c31618b0b588188801401580ac05c07f710001456d24f807454e0411439b1e7f025c009c8a2009009404e01d015010450a013809c05402a3030012027013808403a60410240420270138075c0020480a00500b900e98804095820a7560629a42204261de7993cc401e82210262d0d0a3f0b42485008900ac1c202414aa9100110cd80b551600f0038806cfd5418a3c52032200419f6a831478a40544008808835e02400d180841101106a8052008221801b15d8ae456daf002a044d5e8af457c2be1844008858d5e6af200c9088411015809405601900a880627a13d0624032025100c4f427a0c3806400e20189d44ea27400d088840301300902ec1740d1000615a0ad00b8056c0600442c61700b8006480c208838c1e2157078a20410a0ab00e8074155440821602601200b804a1880451aaa25e12e8970414088896405002409d082411156f84f44b4024105802225901400902742030445a9c0282530950406088c4f425075b011082411112580a0010d4328c001423f0140021a80318002810526f9380088116008a874190105014098800c567032020a0281340014acd0640414044468002942e0c808280888c4006087da7a008007864040f10fb4f001000f148081ec9b0042b2001e092103deac0fc11a2b29014109bd4c1f0233564a02821393403f01f0f5558004260fd00408b401e092103e4cc234119bd5160010982a401022d007826040f012802004a02801a022802d016809ddbc2c200301ad34d3921c8c314007c4b940c02655f023800f06b4d28e3e71e145001e21e0ca8870056826004843a02b10e086d04c009001c18c02b00902105091072ac4418ab0039000af415572ab5558e040039e7eaa95542a9dc08005080000e1ff0f98a9000a54eaa75538aa1311002802b01580b00fee20002804e0220110048e00086aa4c3cca920f1a1102130ef3cc9e62015411021311c6851b75a1242810480560e1012075d488008866c05aa8b00a801c10501200980480241910020cfd5418724394322004004c026013009864400833ed5061c90e50a88011884a9e404ea78033001a0220d7809002260204440441aa014801c886006c412207102675028841330eb38cb38027223001aa6253129994ccc2200442c6a61530003884408880a404a02900700541050c4062031200e012820a1880c4061c01c00704142f417a0bc804444408280980481760ba06880050ad056805802b60300221630b805c001c40604442b415a01600ad80c008038c1e2157078a20440a0ab00e8074155440881602601200b004a188105005002401400a084c009009804c02d015849801065b050c284141109082213b0140090274211104546e13d09e009042600884ec05002409d080c41165780a094c13310188230e009417e00442111044240028652001ca300052884234119014118021208780a194200718c001408291648b4044093004543a0c808280a04c4006a87019010501409c000a50d832020a0222380014a170640414044462003419cc9d003802831008783399380070050a2010f64d801d42400a045021eee807e03e5428812084ddca0f807ba84d024109c8941f80f8773ac0021307e801c1e000a045021f22307c83dddccb00084c1f40f00038028130087809400e02501400b041401680b404eede161001a0d699816a4b50192003e1a2a06013281412c007835a65a5a32d10a4800f065032c010012038022602201400b0058660005004e9f7007808508030731e40440ae009100c1124f927c4010c7403c00210c4861a7b8b0430808418d80282530030406088808c054027015312000b0140210106070026800a5594efa77e16c04d004804a02201500881d0002801c9f4530007019010c28e9474a3851b061042605775f015001c0820c440424d6010808414810680849ac02101082a020d023011801004601904160290220020044052082c04c026013009826800813780100090050108513020010008400a380022803f003802001204a1051d64eb30040028224089009c04c4bc25d831020d

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (79*i)) &&& 604462909807314587353087

private def growthGroup10Data : ℕ := 0x20db06c90148050b0002b01d3509a74d311600035fe267133c99c22c00250528fd2665330548002e60e4524c991490b00084135cea98e4c59220111826b9cd31898b26002220250111104044858000c878bef7382fb90b0008cbfd7c02548f8a94000597f2f823e43b350c000b2fb5ed2f657b084900165e62e6017a5c5090084c07a3b2e3f71f192001180e250127e93e22c000b01849924c5260448043602ee2e49738b08b00084051c491cf7139160010012b878bd6e1d42c00132c81c18e09fdef000041fc8029014cdc9320006009404c0241b0268000d5b815bcade56f20c0214fdc1aa2d95bb2d8000266dc8c62642314844107bf6c6a00265b1a08820f95bb759158dd5206042536b447a231116360002df9c87943da2408300882d3d0f287b43c106011059d36f8a2456f290021efb5421210107e528003e542b2058fac794500068ae405aaa2010a0a801194e2aad555175429000725b55345d154a870000df307ee24f9fb480a0894a48054b0614f248020a7cc1fb8b4a7ed2028224f960041faa2d4413000df226c73634458b080073e40d8a6c488a961000a7c735f5af910e2d000121bf2e896fcf8e7200025e3e69f3e29314844085bde8cf667a87a908c0037849e9a2967a52190016f740130090ee29820039ee80260121dc53400053da9ab663c8a3901c0037b2356cc3f147203800723b0120090010e10003a4f67623b397f4814085bd60eb475900411c000c08f0924492a1e702000624611f88fd43ce04000c04a5c22a99275190005498c9445a1390142801201292841bc719485001ef4d3911c84a2240a042e4c24a22d09c80c1400880949420d538ca82800f7a644b4e3671a225001620a016aa8804282a00464b8aab55544a10a4002c96d54d127552a1c000579a1b08dda6ec302081ef330039ba623c4130015e526c73634458b080073ca0d8a6c488a961000a79333e99f310e2d000121bf2e896fcd487200025e3e69f34f1314844205bc7033ace90aeb81001178719eccf50f5211800af0933643c0cd6432002de0e02601215653040073c1c04c0242aca68000a77eb304c790ec203800aef7660987e1d84070016476024012001dc2000748e4c0860b2fe904840b77597c8be2007234001a11e08e847543ce04001423010f087a879c080028094b84553254a34000a9101288b425a428900240252508378b38912003ddb85a72d31444824205c8789445a12d2184801101292841aa59c509001eedb8681678b3a452002e42ec6b63542f08d0005c84e16202a038310040c75e93f49fb0a221c001603c01f128493c9a00035d644c6004002882408880949604af758b80020c

private def growthGroup10 (i : ℕ) : ℕ :=
  (growthGroup10Data >>> (79*i)) &&& 604462909807314587353087

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 5000 ≤ i then 7 else
    if i < 2488 then
      if i < 33 then
        if i < 7 then
          (growthGroup0 (i-1)) * 8 + 0
        else
          (growthGroup1 (i-7)) * 8 + 1
      else
        if i < 47 then
          (growthGroup2 (i-33)) * 8 + 2
        else
          if i < 1180 then
            (growthGroup3 (i-47)) * 8 + 3
          else
            (growthGroup4 (i-1180)) * 8 + 4
    else
      if i < 4240 then
        if i < 3137 then
          ((let z := growthGroup5 (i-2488); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          if i < 3761 then
            ((let z := growthGroup6 (i-3137); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
          else
            ((let z := growthGroup7 (i-3761); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 4614 then
          ((let z := growthGroup8 (i-4240); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 4902 then
            ((let z := growthGroup9 (i-4614); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup10 (i-4902); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

private def before : ℕ → ℕ → ℕ
  | _,0 => 0
  | m,k+1 => before m k + (if m.testBit k then 1 else 0)

private def programs (i j : ℕ) : ℕ :=
  let group := i/32
  let offset := i%32
  let rows := groupPresence group
  if !rows.testBit offset then 0 else
    let row := firstGuardRow group + before rows offset
    let neighbors := guardPresence row
    if !neighbors.testBit j then 0 else
      guardWord (firstGuard row + before neighbors j)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 11 21 i j k E || localOK 6 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 11 21) db mask 6 21 i (rowActions i) = true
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
private theorem page5 : Segment 640 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 768 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page7 : Segment 896 38 :=
  by decide +kernel

private theorem allRows (i : Fin 934) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 11 21) db mask witness encoded 6 21 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 11 21) db mask witness 6 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append (append page0 page1) (append page2 page3)) (append (append page4 page5) (append page6 page7))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 6) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 934) (root := 933) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 11 db witness [0,1,2,3,4,5,6]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthDistance6

namespace Erdos64BoundedCycles.GrowthDistance7

open SimpleGraph

private def blockLengthData : ℕ := 0x51722118b872381acce694fbe5cd305d27934c29632a54f0352341669b6e9713aa77d1913cb595eb1116702fe74e86f41a15a6812e1e56ed0900006c7f75898967a3a8695c8a685f6e7e8380000cd9dea93ed90a0c07ebb98c59c5d677d84a180fa7f709ed1c56271b8fad784b7df2c2988120bc613da317cb975279d86f349d19c77900007e855a8080ac4393c6d4d951827dd47c85ba6ca26630148be9b47311609254ba6005d92c1c0da974a3e5a721562b988b7423296e679371b904a6591690c874b8f920d22e99ddf0f9d696cb05b47a6dc4cb939d13cad67b7df3479812bdac9663a157e8f5b46674964fb08bedd96b3d9f2855fb0516dd43294c48c6ec118487900007c87cbe3d3edef698ea262894a5967b88332310e6321a04f8cd188ec724e8a4d6727c95d3dce6f0e7357012b4b214ec58512bdad3094b4d5927238114805d498cc7e69422cd56f7955b69e71e9436d1a532c2c1c4655698d3a7b924289acce8c35e00b7402d918704927a109f90000729e8ba37076d3ba675d6ae4ad89d8e380000d6d55b55648f8282d6ca95b88391948b8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (148*i)) &&& 356811923176489970264571492362373784095686655

private def blockStartData : ℕ := 0xdfd8df87d622cb1cc109b960af29a5469bad92bb89837ef575df697a5d875214486e3f9431f229531e63132609720000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (16*i)) &&& 65535

private def blockData : ℕ := 0xd43e42721790fe2e30006a1f9fcbe4f1f18006e3721ff0ff87eb001b8fd13b0ff1be2fc4e7d801a8bd13a2721790dc87eda02a97006e2fc4e000c6b00713f0bf87e1806e2f45ec3f720544e60fd85e780dc5e8bd87e89cc1fb0dd85e981a42f217a2fc41685f437a1f9e0df151ba3778546f437a1fc1828010bc04b0552e1a43721bb2110008b40800023a090dc41b883f8020042d01642200112405538d000046c146e8dc0001158146fcaa0dd41fc1828010ac04000111c0573486e437642200114810000464121bc64c8710009d0c837907f0040085202c8440022280c5ba841fd0fc87e8fc86eb7822002b38dd1beea60fd86ea6b75081fe83f907ea0fc206faaf0df41b8c0fcadd9b441fd0fc87e8fc86f8dd1bb4c1fb0dd6ddbd989081fe83f907ea0fc206eb7822002b3c37d06fbb60dd6dd8760fe87e43f47e437a4e3408014a1c6e8dc60fd86e76eccc24e90dc86e10de41bc83f8020041d0164220011984c53441f90fe87e437571bd0dd41fea60fd86eb6bb4cd083f21fd0fc86e0000149c6f4375bc2200292a0fc0000288983f61bd1b3aed309d107e43fa1f90df1bd0dd41fe983f61bb5dbba612d081fc83fd07e10375bc2200293c37281bed40fec1baddb0a612d107e43fa1f90df1bd0dd1f987ec375bb7466614c31e5a8dd1b88a8dca0dd41fc18280104405a1561143441b883764220011e121ba41bc83f8020040f016422001158188451b43fa1fd0fda0fc656c4229ba883f107e20fc103f23264388004c85b37909aa4000052687f43fda1f9a07e000009cc68675e4232190880046586ec370000232c37550a41c1938b76687159b07e1a19d792b094ed0fe87ea1f9a07e22f6f2109699088004671be3700004671bf0df87e5245c269a43721b90dc20dc41fc010020080b2110008e82c95a50d21b90df9486e906f20fe008010f8164220011b065691746800012a1a1bd0dd1beaa0dd41f8e0d1311310c8c82ab48ba6943fa1fed0fda0fd300801391d5bad2292d3c1ff83fe1f9e07e4dc5bad22b2d141fa83f283f2a6b4988a49ba1b97069887125f35311fffc8c8cd06904e9a988babe464373e0d310e24ae6a623fff9191c1a414d4c44d4f2328cdaad2622b2d386fc37c6ee0ddc1fb5a4c453064d107e20fc41f8207e0e211691491ae1bf0df1b9c1bb83fd56aaa611691693420fc41f883f440fcd7b8aaa9845a45e40000052590880046586ec37000013961bed83f0b8aaa9845a45e7441f883f107e881f8d555308b4a28bc9a0375caf2aaa61169451445ae2d0de86f437d06f060a0040a0530d21b90df940001150486e20dc41fc010020302a79894d1a43721b800012a1000044c121bb2c837907f004008040bcc4a69a50fe87f43f683f2ad7bb98942450fe87fb43f340fc00001497bb9894274581fac0fcc1f8603f7bb98948b640000094e37c6f8ddc37e1f8d2ee62522d9dd00002538df1be3770df87e8a4c4a41126d0fe87ea1fb41f87131290a48d0837106e00008a2437d906f20fcf555331290b49a083f107e20fc103f4c02004e4d9bbaaa9989485e5a20dc41b9290dd20de41ff8450d107e20fc41f8207e37c228d0000228e37c6f8ddc37e1fec52aaa610934e1bf0df86fe0dd2aaa611459371be37c6e706ee0fe42c2686f0ff87fc3f783f21a6256161191bbc3fe1ff0fcf03f35554cc4ac2c272690dc86e437185106e20fe215aa8a6ba0d637c6f8dd8d18948350c83c0f0df87ec68c4a41a86402058d86886e43791486e00010f0641bc83f00008340ae34c6f8dc000093838dd8d18948350c82c0b837707ec68c4a41a8643415cde1f883fc7e43f571b90de86e4a60fd86eb5dc3f107f8fc87e0000149c6e4375bc220029343700000a6260fd86f45cc5de1f883fc7e43fc6e437a1baa60fd86eaeeaf07e103f707f20fc0000293e0dc206fa303f2775df07e103f707f20fd6f08800a63e0dc206fae837b06e8c2a05bc1100159f07e103fdd07f60fc5855c3f107f8fc87eb7844005271b90dd437307ec3731b09e6ef0fc41fe3f21fab8dc86f437307ec3736661d70fc41fe3f21fe3721b8000052686fa60fd86e53ccc9666167787e20ff1f90ff1b90de86e307ec376e8ccc24b441f883f083f081f8375a51ae1ff0fdc3ff07e2a2a6956893420fc41f841fc40fcd7bcb8a9a55aa5b8df1be3763462520d4321c3c37e1f9953141b8ff1fb1ff0fc5442c226121a0837106fa8837906e9312b0b089948d041f883f083f081f873312b0b089949a6e37c6e00004a71bb1a312906a1909706ee0fc97b71312b0b089822de1ff0fdc3f781f9a62561611693391a30dd86e61bed83f1534b312b0b08b4986268837106e20dc206f11541b437a1ba86fa0fd22a86841f883f083f081f87a56491491a107e20fc20fe207ed6a9a5959245a4d341f8203f5bc22002842af0dd206e4a180fc6eee2a6965649144529b00002b3b43f107fb8dc41bd0dc0000292303f306eb3ccc4bbb8a9a595924551d341f8203f5bc2200293c37481be940dd606eeeee2a69656498514c5add0fc41f800005271b8837a1b800005274607ec3779bbb8a9a59592614531d6e87e20ff1b8837a1be8c0fcc1bbddddc54d2cac9229e98b743f107fb8dc41bd0dc0000292303f306e799797731250906e4e2c4c28a7a6a5610ef0dc86f42f181fac06883745f082d0be86f43f581a437c6e8dc282983f61bb9e0d21be8b8dd1b800020180983f61b9e1b4a43fc7e8fd185000232a2987ee79893d1a0000498487f8fd1fa240008cc23800048c130fdd13127a68000122121fab8fd1fa30a0004640000908261fbcc49e8000096243f94e11f0000a4e3f47e8900023308e00012e130fdf3a624c9d10ff1fa3f44800119847000094987ef31270c484238000498441fb87f43f249a578e22729886f53ca4ed83f1cf98938667487ec7e8fd18500023230fde4d4690fd8fd1fa240008c8c3f793534041ff0fe87e00008ced83f52c9a8041f8000052787f43f249a578e22729886f53ca4ed83f1cc93dd083fe1fd0fe30a000465a624df491a21fe3f47e8900023261fbb4c49be9269a20ff87f43f000046560fd493126fa4b487e10b8fd1f8c3f2f6650d000047c1907ee0fd41f845581fab328d21f800023a0e3f47e54c3f6a9a76624d000004e441f8000129e1fd0ff6c1f8de5dd4d3b352d6ea0cb534efaccc9a0000139000013458f12001390b534efaccc8000009cf0fd8f04800567c1fee37e1bf0ff54f3ea69df59a9d0ccf3a5708b577c3e46f330e95c22d7df0f9c7e5a9a7957d66a4dd31e12001496ca00011990cd33a5708b65df119156a69e55f59a9690fd8fd1f8c3faccc1a3461fb1e240026c3acac37db07e199834d0aeb0fec1fcc02004e59af2b999819000000a4800005258f09000a4b0fd607f30080139da3795cccc14e8d61fac0fe60100273af2eab9998296b78ff4e07fb8df86fc3f000013952d1baaea998666011d287fa680fe86fa0ddec2800f935330ccc08b49a43fc7e8fc61fe8666d0d083f70fe87fb60fccc43331234376402004a5ba7a62199993441bf0de86eb03f478a0d107fc3fa1f8c5b07f0878a1a107fc3fa1f9d031d2ba5604441b07eed2c79a344b20fdc1fa83f000023c2b03f4a9963c24d241f800009cb83f507e740c74ae958119581fadcd4cb1e320f07ec7824002b3e0ff786fc37e1fea8f3ae6a658f290f81ffc0fdc1b9c1bb83fd3ceb9a9965a3ce74f07ec7890009cf83fde1bf0df87faa7532d0c78c9a5c0fd8f1200139b81f800009cb837d706ee0fc00004e5dc54cb431e528c9d031d2b3a5605677607ec7824002b3b03f0000139ddb07e32ee2a65a18f39d107fc3fa1fac1f97301e6868207fe0ff41fc98603c246a41fb83f507e2c0fed3cc301e326e3721bd0dc105307ec3773355034a171b90de86e0001ff0260fd86edd1c4d490690fc87e20fc86fca20dc41fc8ad6e8e26a486b1fe3fe1fe37634625206a19170786fc3f634625206a191a1624a3a389ab23443f21fc83f2521b800022c320de41f800022a09d34a3a389ad2698ff1fb83f0000139c6ec68c4a40d432260b837707ec68c4a40d4323276f4d28e8e26bc837c1f840fc000213a0ff6c1fbcf2ede9a51d1c4d4442e07f903f000084b40fcb03f3cbb7a6948674713531dd61fb0fec1fb1a31290350c8cb0df6c1f8a69474715a35e4dc7f8ff87f8dd8d189481a8646786fc3f31ba38a61ab21ac3f61fd83f30df5b07e255d1c530d691b8ff1fb83fdc6ec68c4a40d43232e0ddc1f94e4aba38a61af26b420fc41f840fc00004e441bc837371392ae8e2986a22d6cc7fc3f15a55d1c530d4c391a20fc41f840fc41b840dd41a2e86d0fe87fa0fd437d07e6520d1491ac7f8ff87f8ddc37e1fec8d1ca41a2b26eb1fe3f707f8dce0ddc1f800009c9b8a3948345a46b7c1fa40fc000212503fd581fbce5e55c51ca41a288ec8b8fc87f43f30fcb99941a00010705c1fc83f681fd2ac0fec3b3686950000458787e20ff41fd83f32d0ecc48d00004271f90fe87e00004a4c3f93d2d0eccc9ad06496876e666468000094b1a312901a864a4254cb43b733526863462520350c94883f081f90df441b883fd6abba996876e66e5ac7e43fa1f987f21d998090d187fbac37db07e25e1d998191a50fd8d189480d43252c68c4a406a1929a1be83f00002522725e1d998293761130000a4e90fd207e43763462520350c948837107e00004a5a2d6725e1d998394a6c68c4a461a86526538458d18948f350ca4ca6c68c4a461a865271f9c0ff1bb1a312901a864a786fc3f0000252c36b392f0eccc1ceb87e20ff41fd83f2eecda0de1f883fd07f60fcb4f140dde1b8837581fa77743c241a8400042787e20ff41fd83f2e8377743c64350800084b83f907ed03fd581fc988377743ca4690800084b83f907ed03f7ba3031d2bf2b0252b03fb4f3106eee879c9a0207e081f8837d21790bc41b883fd6a5dd3cc41bbba1e159883c1fbc1ff0dd8d189480350ca4e2fc5fc37e1fb1a3129006a194962ddd3cc41bbba1e1598eb0de281585ec2fb07e0d4ac789006b0fd86ec37b07ec4006430097a5229a958f5201ac3f61bb0dd607ec40064100bad2825229a958f0880db07ec3f61b983f241484e303f617933b0ad2825229a958f2881b60fd87ec37307e427181f98376179ba3833b0ad2825229a958f4883485e42f6b8c0011705c5217ac2882f106e502e8e0cec2b4a0948a6a563d621a43721bb5c30004a8695b13000454121b8837107f1020045205512102e8e0cec2b4a0948a6a563da23486e4376b86000930800012616c4c001130486fac837907f1020044e062aa434d21f90fc6c8600091090fd20fd39404009cece2aa43420fc41f8d98c00129107e081fa6010027329e000052653a155204e883f107e3643000491107e081f87155252049a20fc41f8d90c00129107e881fa7191c0023317b795525214b441f883f10fd20fcc8b4e0011949590d1a106e20ddb1300046486fb20de41fc408011b05e9a564093441f883f041f8207e9804009c8e29a56409083f107e083f440fd30080139a46670008cc68d34ac833af5a8a4334e98399fef08a827c145219a74adccff78454128a46b9874308a82d6d5650d7ad45219a74c1ccff7844c172be0a290cd3a56e67fbc2260945235cc3a1844c10000232b2cada3441b883700002542437d641bc83f4a7965624d041f883f107e081fa60100272c8bcb8a79656a4083f107f49c800129107e881fa601002731a379714f2cadce920fe41fc83f2a796585664d0b808400527545235cc3a18464206fb03fd0c07e6f2d69e59615b96a207ea291b461d0c232b8042002b2d581fcfe25e5ad3cb2c2b08e9987126117351ff8c9609f17350af8c9330e24ae2e6a3ff19209a59a15891a661c49845cd47fe325827c5cd42be324cc3892b8b9a8ffc6486aa96685664d106e20ddae300047879441b840fd1aa86883f107e6c4c0011a1107e103f8894850c60f00b7c91ae8d107e20fc6c4c00119107f103f8894850c60d00bd5491a926820fd51607e20df5181f98375ad5491a92041f80000524581fae02100149106e00001444607e60de8b55246a4e820fc581f8837d181f98375aa92873565a0203f5c042002923603fd481bac0de5549379ab2d081f840fc20fe207ed60d74344a081fac0fe41be8c0fcc1bae4aac1a923400004a4103f581fae084004a641b8000129181f98379512ab06ac9ae8b1a312904ea19495c0420029200004a74101fec0ff4301f9bcbaa8955835e494d8000159dd0e8b1a312904ea19492e625e5d544aac1a88e8103f581fc837d181f983792b0eb06ac8d6bb0003d7015c17607e20bc301f9c0d106ed7300043c1f1485fd0a20bc41b9c1a20fdae3000478795b060008682437106e20fe008010d8156c3641fb5c60008d080002342d8300042c121b92c837907f004008640ec6e8a20cb2735827c608fea793921fa41fa51810025880001297ecd00001391441962e6b04f9411fd4f27220fc103f48040094ca000094bdf000009ce8a20cb2735827c608fea793921f9207e94604009480001296d05d1b13000451107e081fb5fa0946e8d8980023220fd103f0000129d55530449a103f6c1800212437d641bc83f8020041a0742a86820fc103f44080119d7e8551ba083f440fd10200464000094eaaa98524dd241f8001926160b4342280008c9f6624a160991ad1140004656aaa6624a160b93653c0000a4ee841fa207e641ae001095555331250b05cb4207e4a43711641bc83f6aca0d4100021220fc103f80200424b616015890d4100021220fd103f40100213616015891a00001096800325e616015893420fd103f36856d068cc3892b839a8ffc64824868068566434661c495c1cd47fe32424340342b3235b330e24ae0e6a3ff19220fc86ec3f68c0fd86ef50d00d0acc9a907e2b0ada0d03e41402c2b321ba090500b0acc8d35a8607e20a0161599363260000a4e8000129440fcb0228627b1a8f53c84800004e5607eb579610500b0adca3260000a4800005240000948901f960450c4f6351ea7909d000009c8603f59b79610500b0ac23b231d2b22b02532898e95d1581291604518671256e6351fff909481bec0fd301f8828058563ca4d081fb5cc0010304c5106e103f26aa0d1b06000808220fc207f01290a18cb817d82746f5435a4362f80c4a4750c7a82360c00109107f103f8094850c6540d9882746f5435e469a84a903f181f89882746f5435e4dddd0000027328c062523a863e528c062521d43212b9613104e8dea86a22464c00014900000a4c5f018948ea18f96b9928c062521dd43292e6b25180c4a43ba86525afc000f9481f800009cac0fd6f3ec26209d1bd50d4c77746ca3018948ea18f94a3018948750c84ae4c413a37b72a1a889b1940c33892b523fe63e651818671256a47fcc7c8203f6b8c74af5603e4c74ac5603e7607e980fc4c413a37aa1e1a889bba251818671256a47fcc7ceca3018948ea18f94a3018948750c84bddb4c413a37aa1e1a98b58f68c4a4750c7c841fc40fd3a37ac2a1ad20d0c83462523a863e4b90ae8deb0a86bc8686bb0003e45a9885746f585435111a51587e2178c0fd86e5781a0000f30587e217a8a47359d0c1e608c0fd86ef0690dc86ea291cd61d0c234320dc85f4a20bc41b98350d21f90fc9641fa8a48b5874308c90dc41b883f88100232ad2107a3487e43f0000252903f514916b0e8611921ba8a473583a184a641bc83f88100233aaaa6420d9345148e6b07430949ad00064b8de5554c841d2000004a45148e6b01d0c292a291cd601d0c2b2a291cd603a18525cd621832567917955532107ce883f107ea2922d61d0c2324374837907f102004674b4841923441f883fd881f8837081f98335d0d00000464e6b10c192d525066a48d61f885e303f6b2a06b4437183f2c59506800021221baa307f21d6743487e43f21be840dc85fa20bc41b997875924680861db96490d0d20a4a1db96591a42f213909c417883766057a00d21bd83fbc14607e60dcb52914c0ad900d21f90dc85e42f106e20fd705565a59544a45302b1101a20fea1641b8001b5808603f15a59544a45302b11035e8001f30243f21bd83f00036901285181f98374746f5a59544a45302b5106883f081f90fc86f6290bc85f20de41f8000e440530d106ed8240012217a001b28090dc9485f60de94607e60dd85e528a3441fbe4a001ed0243f906ed9240012c6c1fc9000d8c04607e60dcb14529a6883f7c94003d60487f20ddb2480025360fe48006c2033914004341181f98378bda2942506ae74974a002b306ae93974a002b220ddb009000567486fa42fb06e303f6178e85ed14a33a20fded5000f921f90dec1f800079c0ada500109181f9837728afa34696d280084840fc000212303f14d28ae49a12800008cd83f32857a35ba2440004a5ba8e50ac934000027200002726c090004e491000129d7b472856c800001397444800159dd481fbd0003e4000094eac0fdaf42f68e50ae9d36090004a5a103f094732b2469a5811ea690c252291ea210c252080fca7a51ccad9375083f0837106e103f362628680002326c2400119107e106e20de207e92c99a359ec6000119107e20fc6cb53cb2612698181f8c0fc4326686840fe41fc837d21790be41bc83f0001cf02cf141a291ea4860fa114c43a56d52ef07d08000426c1bd8375090678486894298874ae2a5de0f61b07f60fca48a92183e5ba4a120cf191a00002526bcc74acaac0948a621d2b8a97783e6c1fd83f2922a4860f9d552509067949a583f106fa43769d2b56036485f60df4607ec2f1795525090679c8b07e20dde8006c90ddaf31d2b0aac0a490bec1b8c0fd85e316f2aa4a120cf04740a621d2b8a97783e6c1f9491524307ce979284833ca4690fc86f60fc000db81181f98378a8a06883f481f90ddc521790be41bc83f0001de0c746f54241a045000084d83fb06f60ddc241ba37aa521a0b07f60fd95be4a120dd1bd5391a352c1fd83f00002442f55250906e8dea82268dd21f886e437907e6bd2f2aa4a120dd1bd50c400000292e80a00052441f841b8837081f8e80a000525ed997955250906e8dea8a3adb10fd90dc86f20fcd83aa95928483746f5431346840fc607e303f1251d08e8a948d05245502184a4901fec0ff607fa4a3a11d15293441b886fb03f2178607ec2f308e8b0a8c868837d21bec0fc85e303f306ec2f31f08e8b0a948d083f0837106e103f3e3a2a26120dd083f0837106f103f48674544c6434207e20ff441bb5000d9217d837d181f9837617a968674544ca46840fc41fe8837d217d837181fb0bcd14f4b433a2a26089a20fc41b882f105e103fc8ca03441f8837106e103f37a3281a22883f106e20de207e77746d06c080021c307d000438441f8837b07e0006882ca303f306eb0cee8c486b6310004a4d481f80002243303f981f849c33ba33235b1440013936c1fd837b06e7270cee8cc9b60fdb122000a4840fc41f8837d105f60df6607ec2f1938677466560ff5b111000564207e20fc41be882fb06f303f306ec2f193867746676063a5655810983cc74aeab0212080fc000d94c07e219dd18f190dd081f883f106ed3a56ac06c882fb06fb303f61788e8677463ca46b583fb06f60de3bb423120d217d837181fb0bc9ea80690bec1b9837617959553d240690dc86e20dc41b883fe553676459553da40d21f90fc41f841f83ceacec8b2aa7bc834b07f60ff5d81f98775676459553d110d690dc86f20dc000114641bc83f0000f215250eeacec8b2aa7a62352400025220fc41f840fc103f07e967a4a1dd59d916554f5c4d107e20fe207e881fa43bab3b22caaa61e9886b620fc41bac0ff4607e60ddca5e1dd59d91655530f54468837106e1037081fb67645955463de40d107e20fc207e103f257567645955463d1106883f107f103f881fac3bab3b22caaa31e9886960fec1fec0fccbc3bab3b22caaa31ea88

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x850422240000000020000100001000400040001040100020020185042228000000002000100000100040004000104210002002018504222100001000020002000100004000400010401002200201850422200001000020001000008000200020001040100020820185042220000000000000000000800020002000104010002082018504222040000000000000000000010000200010401002208201850422200001000000000000002000100800400002100020020585042220000100002000100000100008080040000210002082058504222000000000200000000000010008004100021000208205850422200000000000000000008000080800200040100030020585042220020002000004000000000000080020004010003002058504222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (208*i)) &&& 411376139330301510538742295639337626245683966408394965837152255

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

private def groupPresenceData : ℕ := 0x14e1e36685b3202590a2f87ffc7efd87e41f738f7df806fede4df0fff773e5fe3fba01ffbff27d70fe0d1

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0xccc3b4a8907d6b543d291100

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (8*i)) &&& 255

private def guardPresenceData : ℕ := 0x200000022000810880080000400020228010000048000400042000014c84040000000020648010002801000040001a00000040080008200001000009000000400010000010810000080004485001008000000864020022002080c000040040200001000008000040000200001800180000040000200020800980000040000204820022880008000048000a4020120018984001200010040080200401084804220040008008085002010000020000100900804a041ad001000000100800410002001448000040000a005080008000000008200041420810804002000018004410200680003008382042c102020000080000200004008008040004080020400006002031010080000400500000020000180000400002000020010100e4000460803100098800008004001022100000040084200f2001a0080400402080408406092030000084480400400000030880180400400010010081c8008008080040410405000800004002400801000008000388101c6081c800001000642241dc0819089066000e06240200000008040040008080150404405022428208080100008081002000010001110008020000800cd00002008115000010000c020068100e98401200049000048001030102000000200004000000800a84005100028000810800100009004018021000100200041000120000100000a08045000088000440002220031000062000c440010000080002200008008040000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0xf5fabd1e5f278bbfdeee76bb3d3e97479bcae4f238bc4e170781bedeef375b9dbecf63b0d66ab4da5d1e8b43a0cfe77379acce5f2993c963f178ac4613057cbd5e2ed74b85b6d968b3596c961aed5ead54a95469b4ca551e8d45a1cfe793b9ccd6652f954964923914823d1c8d4622b1288c3e1d0c85c2a130781bfdf8f87bbd5e4f1773a5cae370371aed6693459ecb64b218cc15faf572b85bad166b256a9d46a24e2551e8b4220d04803f1e8ec71371b4d46934194c6622e96cae562993c9046219047a3c1d8e87235190c05a2c1489848231087c3c1b0c05828110702c0e060280c0200

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (9*i)) &&& 511

private def guardWordData : ℕ := 0xa5b66a95d98a51662cb52178d7a80799f33cf1af3d93bccf028c517b25646c858fb1d83ddb8eba25444c0d0f8e71caf0827b18c4237c6ebc0ebaefbaba0cc26ef5dd2cc598b33a48cb7730739f73d626c4586736e66edcfa8bd171cbb96bb33e2c2ddabb201002004008012ec00529201002005b093dc02948008012ebdd400b74ee95d18a5146e65d0b9f73ae6cf4b056067913403606c02804b015fe78933b9606dc601b26405c989309df13d7c2f29d6014022f0b95722e4914c1b832bece99cae25bdce89cf3900b4e6237722e360b00a1e002dc45dabad752e95c5822e1b847075eb03b459b242ae10050f136170ae05bd5e2bcdc17010f21dc3a5b75dd6b576aeb3580b817ae90de6a81e03c04c7aacc58ab12b8d6fadb5b30356b6ef34a1a8096e83b404b7186802404d68accdba6480901402a16dbfb7d6f702d64b7b311b5cc36d4ac157aad982aa9562aac096e6125b884908d53d5fac0a85b1b6202ad85b035f6bc33065d5f53b80eaf00b96f5760f00b96d2ea5ccb801602eae29452602e0e41b01780948d5b016a3c05804c020105d3556a906805c19512a2142db4004a08052814ff2b53fc1081f569a734d696d31a58b116204408cac0236ccf89ce4e1566ac600692008020066902aa5507d1492a6543474e87bc0100400d55eab555aa96c453d5300a008020064de012a8804a9f53605265818994012648160240109f13c05404c0a4c49852f5ff0040192ca4abfd52e044054997eed5daab52cfad4402a90ced1ed46a88009ffbfe0092483d4930081f99cda56720159c3374708ded23fc7f68d519da30048c001a2f45800aa12254557e2fbdf6a8368596da044a89111002be6ca401c8c65000ea000343767d0c3e842a84df2a0ba7b7c903a067c2f829dd3a90b212ce84c06e12ded3d93d94e5eb1e43c54de9a31d38b4ce98d30

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (11*i)) &&& 2047

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 2047) ||| (unpackChildren k (bits >>> 11) <<< 20)

private def growthGroup0Data : ℕ := 0x20400005400040010d200040010d20004001050400400105400040010580004001050800400105008040010500082002820100200282020040010500014001050001401105

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (40*i)) &&& 1099511627775

private def growthGroup1Data : ℕ := 0x836212a3bccd8ba1492cb3

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x365369241c8d48e4055ed3f23901f5500fd140657402f0581288c0895406cb302ee501b75007b94045ab788a28181a928b5406cd360ce99bb1c8c90d5465ca03f471926280b366641b4030e98166280c386045d302f4981374c0a9a6065d3022f68157cc08b8605472036430182cc07967441ca2fef581582cb748c045b4032f58128480b8e404471026ea04a928b63a6061450303697274c08b4c05612026e91f9848080d406dd20363500e6c80c394041ca026328135140db2804543030a18c568c62b140428602b4315e1c80b520041d10232181274408b6405a51022e91567493d3d604a1302ce98172c8a8d0a0446d0234294c7aca6ade041ab020d78106d00f4dae4daa0243901f7a80bb2406c7303ec50177c80f364b8dec03d2680f1d00f3d40658a036d993650c9cb6807a5403c3601e1bc0f466066335bad51df6a80f51e04cb425e3781e6b096ca206e913f328a166cd0b3e60157103ca60128d00bc1e065af02ab680f1cc0db6403c6a3ded98176280bbd406d5203cd98169c40cb6691e4a01e389161b40f31e4506d032f601b544092a4049cf024e828e74d71ca604c7402cd901074c249240519002e4981b250fb31a06c6d00ab801254c0b966b287301e369f494c07b64048731f63680f64c078e46ed933df098f624cf8c9e05c743df389ce93c0b8d80794d01e5500d64c0a95a3b1f301ac901034c0852604686022b90187c80abe4946720226900d61928bd4048ae1be678117ac09c68370cf033058107a80c3d40460f028b78112c00dbe6aae0b508f90195cc0cc26308b3188688105c4082dc8d8d102aba0155b80842204570022658108380931604a7201f2980c248d939a045450374980b1c80dbdc00a0a02ab98119c8021a82e1f14fc55011594083e8041f3022f90026ac0da8a0448b022578025480cae404e51024458129ac021a404a71023389ce63c021a60408b008670112ac02ada6edb24a8d709c5384e35c04d94026fa0055940219e0560e024c9a569b8040d4951d3496e900f54c0e9260099306e698373504349e0b0cd0b93a05ca4c2e3601720d0d8680865bc013147e5d13c1278193a8f7ba2711d10286901234009966010cd008680031d11c96600c7100ab70055c80ba66051333b6e90164cc07ca26ee32024999bb5c8fcae404e8f004c686a74cedc1a7bd33025370135d001328041ed0351a1bb4cd0cc1c0456f004c781c3bcfac5e065e50063700f3b4099286edf33eab98195c1024de048d20253780f2c8091260694d377198128b409362050cf02c6681634409b6605a3302e689c46c402ade0f573002e68174c0f549a0652f032678176d007be07820f39e999d54cc0a19a0e0d10063681733409ae205205006380031bc16d24709d2376d980f348ddba60548e004c81bb9c807d240a16e01ed980f74800bd66c97301f088155c8d7c60040d0

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (21*i)) &&& 2097151

private def growthGroup3Data : ℕ := 0x35110c2a2f8a33721d7232ea02e52fd3a1c561f1741121856185a14d2eb32d518cd22d652c05022602c503052b853e8d0265294328030363276d5baa256a716a254d3bca252a251389ad898d24f38951246d89713ba323125d9270d221f10ef1c1435ccf5cd05cb1137187f102ac87d170325bf22132af1003ca02435b4c872d59d25aed3732206d2052200c1fec01ec59ac1fcc6f921f921f32ae4f594a02ec86d258c303c3028c576eae303eac582f1f11388c388d6f516f3102e3ad4f398d398c024c1d2502a6860e1c8f05ef1c72164f858a55c6984f852a84c6028b1a8a384b385054ce845118b119ee545119d119ae194e02cb5351538e8431191118f1186a184b182f6b1214d217ea83b251ab960d4a8a51a502a5364b516b514e172e50b08311146a036582f1022a82ca6a0a500a398a48ea032a3e2b02ab026b032b81d24e0d147301eb68d33771388f384f4e0e032e4dce81ae36254d6a4d4e144e4d0a142e4cca46ce140a0b4a138e35aa4c0a4bea136e4b6e683168514b518131494f4aea132a12ce432e02aa498a4a0a024a49f21272370a054e432a028a4930809101e802cab58f67b210ae484f803001e71087a8ef92b3b4cfb4f302500f6f92337f8f7f6f02ce7f510e8d7f110e9092137e727e3145b091f143ee3d277e1202697def07097dcf7d92446701e94427658f0267beae3f300cb002a943110327028e42f20bf2027342857cf17cd042320a3239cd0b720592024740477c8f0b323ead402f7c4f0b0f026f0aaf03250a4d910f07ad3fd10a123d473f6d06127bcd02517bd109b3026d01ef024d3e493e2d02cf3ded01f13da935ed3d677b1102e902497a697aad3ca901ed3c6a7a92a70a07cf028f01ea02ea02cd3b6d032d7a4f3a0f3ae50270077003453a7204323a26028735f00225024f075301f0072b392b391106f138d2069279d00271064d027279ab639237cb05ed378e05d201f205320512024e024536b204d20490026e02ad024b044e02d001e501ee

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (16*i)) &&& 65535

private def growthGroup4Data : ℕ := 0x91ac00802227e40b804011102669402008501102e900000c100200080807478ce008081202206c02400181f03e0300028cc9980100224658cb011000532664c088002c7b8f402010280c013200101c0580b0c0000301e03c088002bbb3160042034088111800006c193b010080b77062c08040681502a300000d891ae010102630407808040a30860c80400297da1a002041408811300001c5ecbd811000502c0586000069b736e020204c09012022001ac2d85008040a2e85cc0402054698d60a0004a34baa0500024a1142000050a37603c82000916b2d604400140c01b001020aa1143000050a03e06c03000a503a040440014b1162022000a040ae80009121f4580a00002812024044001630303210002203c0780804113f20484200088194f40c0002dcd153001041c03c08a800005730408004107012022c00001408010001022804ca6210000b03604804400180f3bc03000280b81760000066ec9a000811203603c0440018123bc03000289f38d08400264f5c685000135fcb7402008501e02e040042896004010102605c0b804020f02404800408881b03600804340d81b020021a0408580a000a42c6ec2002099ef0084002044f78052020022858f7880041303c05c0300082bc5ba00204356380f00102243fc80802010d594794400089ace1f20080434fc9f900102227380f080010f39c07840400781702e00420500b019050001a3c87880081131e43c4004088b736e4084004c7700d00204243b80682002126e00240800854cf99c03000155ba160201026ac871010081203606004400281302604010280c819042002828c6b8210014026045000408013028800202c0d81b110002606c0d9008005030060210005a195480042044d99b3042001c0580b001080e38871010800881602c08020380a81510008260540a900041218ca80100408b5b008004204d431df020081429859201000f1802c880800781b008004204c5f004100102606c0200108143660444800071b3022440003801004040102604543810040a022a100802050b34ee060004cfc81211000229e80b080020b4f4048200105a7c4f8040102d3da7a020081600802004081337601080040900f0084002044f7a75040082604809280001100a0100084089b346c11000392fa36088001c0500c828000d0320640c00068943be010084c35003001021f26e4d08100053ae780000c081cc482004084d1e23e000142620c0a010100e00a00c00808787c0fa090003c07805102001e05801a00010e7fa00c20008723600a1040038011db004101a008ed80208100041b00120088190320404024341e0050001e6c801800810d02e05c1400079bb7da20100340b817008800e80c01006000f7d68700880080150280014015f5003040021c868ed804100f41e8380005091bb01e40400490280f008081e0700b80408110380582004069ea084004204c028040021026734e608008137a0f3c0084089ba0600140038091b3028001c6ccd9005000e

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (49*i)) &&& 562949953421311

private def growthGroup5Data : ℕ := 0xf298c900010a02605d10000781302e880002c0980f410001412007a08000a036ad900400299156c8200028c6a16400101a34d0b201000d31485900040698942c80020345e216420001a61d0b201000dbc56350400053b26228200028a4470600000a5e409200080e760c3884000558b61a4200029d6c6c41000223c10b20080052e27d98000051702de8200028099b8410002204d5b208000a750c2104000550574c8200049d1b07410002204c07a0800109fb18980000281360c8200040aeb05410002004d8220800102b055904000894b8ba804003c09816408001652e2da10000b02605902000781360280008448e216408001ce54a0a40000d026c010200051423848100039c8941440001a04d7fa04000a27804902000893a578810002ae65822080022e280ba00010a256be482000792502e840002a7681e420001b3b00ca02000d2444850200089205de41000288e2d2204001e468fa910000c9c6e210000894e270e80004482ec44410000604d2a210000506b1090400018134a8880001409816420000a04c0b220000521c014808002cdb00a804004485a8e410002404c83200800320a05d1000065735a2200042a6b8fa400021ab656c080800c02403d4000064d401e840004a680ef4200025335b7a10000a046049004002c3156c402001411812400081532c72a00080e994acc8400028e10248200016df56542000270acdb910000a0260450800088bb036c000046141b7220001404c0a21000111ac06d0800094c084aa00003db30d5600002404d3da01001002675d1000058d054a800203864a9b400101d07cdd910000b02602d0000894bb52e840004a5a8044001024a2146041000dab6a484800088b102282000154428c0820020d494310100116a2a0c8800088b702280010280981142000152b802200081316a6b90800050b43628400044599df401000ad3d3f100020bab49f4408002db23de800104aa926d102001f28c04900010a13a98d0400054a201240004384d005402001b0192709000051306e08400055ad370420002aa5219200401500d241008005124921040008d4948620400140a012440000e03c01102001092401080040907a00840020483c803400021c03c02100081001e0108004068767f2400401599a3420080221d5fb90010056648c88020088737ea800401439071401001e1c037a004011026fc9000802b310d6801004834a2e202001ccc114a0004120706c90200048383b68100024099bb500001acad102000412026871000802834006800043807862600002522ce7110000591403d080008a1242020040169fa0c120000b4f905100100f0260498000078530248001036f89ff10800157c0fe0c0000a01e7f48080090133b6a000019910124080026c840924000130267110004069f03e61100028f81ee0880014114f2904000a6407a48200089e73cc210002820812480001a04c00a08000d0800492000069d43a4200102ce3803100021e04ce2201000506c711008002c8336e800204241027400101ac6cd6908000b

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (49*i)) &&& 562949953421311

private def growthGroup6Data : ℕ := 0x3606c0d8220105356048d5015001134d4a9e483100051be69e94844020602204408a04010a03748e9103100050b468ef600c010a03e07c0b9a0000f0b468ef580c010a03e07c0b9a0000b190f204e204010a080f2033a04010a07ef1c1f826001402e680b4808050a0300600d804810533a37de280c02063df1f63e008050a2d85b00d81101121d606c7581900120374640d802810502e650ca2c0000631eefcc78190014a2d796f2a11000531c639df0c0080d02c048c60e000033f20480908801110247e409180011103606c0d819001376ced4c1108040a300060c03800005769789d9008050a1c80480992008122b00480992800127625e8bd111000560a05982815001201e05809980080e2f004c0800c02131ea3d4bb8118005b14a194303100127531a233808050a74e5a8b4808050a74a07c0d81600142c8594b180980112ca590b1818801102c5840820808102bf3fe7f111000502c0600aa09001002c0440c21800100220580c81900102b65680908c00118bee70ab88c00119f2538a7851000e02604c09815001402605c0ca20080b02650809004811220e41c09012021400a0100b8010a149e64588a052000d03606c0db80000a03c0480f04802142584b096012010a02c0140208108118a0bde27010050a5e6bd80200c081303c0780f020030c0320640cb04000c23ebc48f01600114a291d23944000a03691c8c810811103606c0b012801103606c09012801203606c0d810811103691c8c802811103606c0d802811102c06c0b902011102c06c0f11001110261e00202088120261e00201088120240480b034000e3de0140910101110240103c02009140240103c010091421604007a0c001387aa38dd90c001200a010e2001091100a010e10010a1202404882300040a35e01402041081002801402041081000a0100a0010a101ea3d5bc001091402c0640982a000d02604c0980109141e003478023001300404404848010d0220440a829000d1d60407521008131d039c0902180051c03146e831000601e03d5a021040e6da0480a818040a85d0b817821040e02604c0c0c080051c03786e831000603606c0c0c080050200645190204140200646b90204141aa6de15100841284ed9c6b1180012022294091180012030d940c062000b0260080302081140260080300181146b204c06011021101e03009813001101ed640784202126b403c06011021202603007813001252c2f40201108136b006c02011081301e04c08310000a02e05c02005080e02a05402009080d03206409990001402006c05810050a17a04402001880e82a00805014010e16c04451a10040a825044fc898001102603c07b00020b026048022010813150048558c1000f02e0545780d000f15c2a456920041401e00803080811101e00803040811201e00803008810d01e00803004810e01e04804804050e02403c04804050a00a011288010a1200400801008880802c05801a00110e02600809812081301e0080781208140280080a012080d11822c01302000a11422401026000a02e0080b812081000475cf00021810a8a05001840110ea8604801840110e67420c0a050100e01e04c0190011113c08e801820050f3b68e801804050f02ccd801a40010e0da0700c811400501e03c0e280101302a05001828010f3f20080182201110ca1800180141100241790b0010a130b805401830010e02403c0900c040f35e0080184201103c00500b821100f3c00500a021100f3ee049ee88408133ee049ee0c0081302204001809011202404816280020e0034bd8d018080d

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (60*i)) &&& 1152921504606846975

private def growthGroup7Data : ℕ := 0xb33202401110005bdaf2e96208010aa4ec62cba210005a4c8163fa04010aa4ac5ecaa300005a489ee3f204010aa38c598b2110011786c518a111000d77a70989a4800037791e63ba110005a2aeea3c21100057731de3b2110005bc91d63a211000576604807b800006a191c685a08010a75e794f2a110005026a194321100119f8e75cea1100059f761ec391100052aa7bcfc98400112a8c09811110012bb316902a50000e9eee4802a05000e27e4f89ea12001126cb757e114000326abf13f1060003afcbed7d100050a9dcbd57a112000a9e04adc5a00050a6f712624112000db8ee21c3a1200129be4448823000059b40155c1018011210b70fa100810c6feb7128900810c59f0e0fe084800c1fab54f2984000c6fcb5169984000c02603cfb284000c6fab4968104010c592b21658860011ae0b0d04880810f6eaae0fa100810fadcb0961080810f6f6b0560900810f1eeb015f90081116ecaf95e90081119a23d079a28000cad2ae55d08081106eaae0fa1008110acf0c95a910040a9990cc73210040a9910bc04910010ab80ac558a2100060263646c221000502603c07a2100121a2aa53912008121a2aa13910108126c86bd51901080e6baa7d4f120080e6b8a654c11100119782f4612110012b6e80c05a10010a6aea4143111000d6949d93b110040b4f29e00208108119569dc56290001194e9ccf8950001294c9c8e7190001194a770f2914000e9489c4d6918000d02601402201081114c6dcd8910040baa073802101080eb60064022010810a9c9b1348c0040a6889ad34140040aa98939338c0040a6866e133140040abf894d2909080059400480a220200e930915221000a12bf48fc01092000a0587311d920040792e73801900810f02605001a00110e92c78001900810f02604801a00110ebee8891589400110ce0640ca28000d0c883409284000564a83506908040f0b40ad922041005a788250409400059127d4e7110040d09e7d0fd104020909c7e4fc1400209b38f5cf4144000a63e770ee9440012a6c768ec840500fa6af48e8080500f078760eb1001810bde729e88890005bdc704e0109000502670818a84000e7986fcde88900059026da971090005026004d9a10080d04a6d0d8108080d

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (60*i)) &&& 1152921504606846975

private def growthGroup8Data : ℕ := 0x5200914806e05404440881102e690d0800781702e05c931b0000ba417a6905e80320224688079a1036410142a8f8eb3325a406028551db29477080190112a34f08cabc10140a14058090172b2382000cc31862486206880098122b66140b188011102604c0981331800285b49e00f01e430084a84d09a105d8088488c6da0eeb235108050aa085a0b396602c081607c0d81f036780003e80ba2742e806440018132a4538a8040890e0260400981040a041e04c098100260420c522cc588aee508240895d69ed7540201a081124451ca294602c0224514a2122286058044a2b4558a8e40424089cf500a0101f8050a14b06e3c07b8e22c002314c8fafd23c45800440d80500806c01848913826e06e79812810d270078021160c0121a4dc0c80422818024340d80500806c08848901b02c05897212010a23e478e14ea02502244748b1132280e8003623c465dd5f009408911722a05c89812050d88b10c028f406300253867011200a0e4001620c4000a05818c0094dd9b84340283900050f80143e07c023020a04c0201720e0402c500d81b03606d604002b6c6d931e630d0040a1b636e628da1a008147e4fc8123f260810440b0126d2da07080028123f204809182041138434c6956324210252fc0980200c08604165f4bd00401810c082db69692ce5901d000502604c098043201028d59ab4b1008604205257c1400904c0c05099f501e05407922040f02228c58002123000ad14028040260843050518a314a28c038207a5d4b8710e2032021112e0484a8081100a149340900200c21204380b49f02c00d20088709010c23a4f191000511e2184749d522000b2704388d10c25400164c88810e2185880028330fe2000180099101057e440803280221c1702e04600ac1400159a805008cd08085093f67e81b918818501302e05c0b8030a1021afa80b8190060d00438330150320551c0006b2764c18df49004a120a815c0c8030210a1a059ed80108e5202034f004308810c10a40781402c0080184a0110

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (71*i)) &&& 2361183241434822606847

private def growthGroup9Data : ℕ := 0x146d8a99a62a8640046f1d14a2744d888002d008c918e30a8880039d201402449202121b394028048904042436e2b84af73794400856095d0b9d720b8000d70a014dd8042031024e08029ef0084062045c10050087bc808488cd31e83ccfb22c000cb796ee12423642001f6eab156100448600165ba9584002c888088db517a05405a11010d6a69f14727c228081604d3b80f008c042046d79bc0040188240875ae4b17f603914800568095528808310021528528a5100e42014282d24667e245088802b3c0050012010218109287bce2003600221ccbd1422744c4e0001e471e93b87a49c0003da202e05d972280409be8878010031840221234fc80200650804424621d65400d00a08759e646f8c2b294000590ef7d00200388000d219ef9e13c271000198f1cb37000c848087d9b3874c809288040b

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (71*i)) &&& 2361183241434822606847

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 1553 ≤ i then 7 else
    if i < 972 then
      if i < 33 then
        if i < 15 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-15)) * 8 + 2
      else
        if i < 429 then
          (growthGroup2 (i-33)) * 8 + 3
        else
          if i < 794 then
            (growthGroup3 (i-429)) * 8 + 4
          else
            ((let z := growthGroup4 (i-794); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 1326 then
        if i < 1153 then
          ((let z := growthGroup5 (i-972); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-1153); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 1435 then
          ((let z := growthGroup7 (i-1326); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 1518 then
            ((let z := growthGroup8 (i-1435); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-1518); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

private def before : ℕ → ℕ → ℕ
  | _,0 => 0
  | m,k+1 => before m k + (if m.testBit k then 1 else 0)

private def programs (i j : ℕ) : ℕ :=
  let group := i/32
  let offset := i%32
  let rows := groupPresence group
  if !rows.testBit offset then 0 else
    let row := firstGuardRow group + before rows offset
    let neighbors := guardPresence row
    if !neighbors.testBit j then 0 else
      guardWord (firstGuard row + before neighbors j)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 8 21 i j k E || localOK 7 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 8 21) db mask 7 21 i (rowActions i) = true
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
private theorem page2 : Segment 256 97 :=
  by decide +kernel

private theorem allRows (i : Fin 353) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 8 21) db mask witness encoded 7 21 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 8 21) db mask witness 7 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append page0 (append page1 page2)) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 7) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 353) (root := 352) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 8 db witness [0,1,2,3,4,5,6,7]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthDistance7

namespace Erdos64BoundedCycles.GrowthDistance8

open SimpleGraph

private def blockLengthData : ℕ := 0x2f4d7289a4ce744426928813fa492a8b652d63c87946161b0a85ea1ce299c4a3983153ba45828593a24dcef189b7d027e741b128e19fc255c6e9000073736db99993bebd7271cc735cc2a6af8553f8beb471a8108cecdbd197113e1d126a296d3d20cfc823363ad16556d20a864b91189b90000dddf82918b789d9cb987967b99b668a78462b10c6c4ac94e2875a979e8b86224d628090000d27ce0eca06a5f9f9e8394ffb687c2948000099cbc96e723dad93a0772b89c66e40af8cbd36347b241f8f84a56999809b28ad522f19461c95f326f13956fd542e160b23ab41aeb996ba0d4ebd86ae196ac73228cc88309f54afb950210e85c662d948f667b892b0660b56c689900009cc4d4a8d66fa6c4ffc8d77c8ba4c3c780000d66e6497b27c567a989fc6feccb674868

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (148*i)) &&& 356811923176489970264571492362373784095686655

private def blockStartData : ℕ := 0xac8dabe2a2c197d78bda8292767268b25ef854d54a6c41f4370d2bc320ed150f09b10000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (16*i)) &&& 65535

private def blockData : ℕ := 0x1a87c84e42f21b911e2e18006a1fa3cde5f278f8600371b911f1bf11f88e5801b8fd13b11d87f8df17e2743e00d623a180ac3f21fd847e239601a623911d88ed400350401e239a701aa23a2f44e89c85e43721f911de8156b81a3c0ae11f17e270000f7601c4fc2fe1bf11c306e2f45e308ec3f44e9828c11cc1fb0dd85eb86e2f45f10a611d87e89c608ec376179e3485e42f284745fa2d0be86f43fa239e6a4200049a05040008070084ad40034d4015c20fd911080056787f43f00000a63a30471cb5d21bee3746ed623e8c11cc1fb0ddcf9691ba437dc6e8dd191d0a6185602b2c470c11cc1fb0ddcf9728904e90dd5c6e8dc964200048a0588f4a3047307ec37642a2886e0000149c6e8dc0000298c8400090c0b224200149623800005184608e60fd86f48545d21be3746fa623928c11cc1fb0de2a953506e000014c786f437db08f60dc742a9509d107ee1fd0fcb07e94ea9a10dd91108005671ba3790800129d62380000524c1fb0ddf329d509d106ec890800511e1bd0df55b08eb03fb06ef40a9a107fbc3fa1fa808001494a830004a5608f60fd91a140a84e90df71ba37188e611cc1fb0dd52d02a12d9080012304395a80068d802a80a6e90dc86ea886fa8837107e211d95cd71688049f01896918a0ca4e37c6e000014973e13189699ca0ca4b1bbe0312d231419421e1bf0ff88ef80c4b48c506511a3dc5a2013a106e20dc21bec837907f211dae2d21d0196ee37c6fac6ef80c4b48c50652786fc3fe239cd7168e880c800002938df1b80000525d384000a4b1bbe0312d23141949e1bf0ff88ea35c5a3a2033aa1bd0dca1be837d08e57168d880cb486e4372411c86fa20dc41f8847d82aa2069b8df1b8e08f8ddf0189693141939e1bf0ff88e7d74544024d217a2fa1ba2f51685f437a1fd11cd8d46883f70fe87f4a18238ca49319ab26883f70fe87e000013615823a58ca49319ad2a23d11f51baa8de87e8de86f43fa23c9e44004b8755ae5d8ca49319af3a11f423a37d46ea0fd1b941ba83f508f27910012a1d5cbb1a89492633511108e211c86e437107e4370837107e211e404004a5f224000565f1976329250ec66a23a11f423ed0de86fa0fe86fa0df41fc9e44004a532ec65249b18cd447441bb86f4375847b06e32924c6a86b49a43763746e623b0dceca52498d50d794e87339b860c0ace90df1ba37188e1847307ec378966594a4931aa1a88eb87e20ff4304719492634035a46b87e20fc00004a5608e9453f2924c6806a2268847108e43721b883f21baa20dc41f8847d82dc514fca4931a01a989c47e23e37c6fc3fc6ef80c4b48c50652786fc3fe23be0312d231419497b66dc514fca4931a01aa8ef11f88f8df1bf0ff1bbe0312d23141949e1bf0ff88e7adc514fca493a31a01aa88c7ec7fc47c7fc3fe238b9ceb8a29f94927463403571dc6e8dc623a2f308e60fd86e65c3486e508e8bdc5a17d0de87f4473c690df1ba37188e229847307ec374cd10400085409ab5000dc6014b75466a0000ac883fde1fd0fc0000288800009c8c11c72edf5d48200056487ec7e8ff5a308ec3f5c65dbc713b19d0000531106faf0de86f611ec1b8dbaa6b87f8fdf2240005671fe8e08f8df86fc3fe23ead316dd509f07fc3f7c89000159e1fe8f023f0dfc1bf83f78b6ef6a8ce90ff1fa3f1a308ec3f8fb78f5425a20df86f43758470c08f60dc5214a4e4fc8800a58220800102814e4f91001396a001b4c0256491adc6e437286ea29847307ec3744051a0a56a001b3c0294b448049b1930000531d787e20fc00004e40000948c11c6e296890193771f90fd43fd00000a22308ec3f73625c52d1205274d0800159c7e43fd50ff4308ec3f6c4b8aaa5a240e7758fc87ea1fe8c23b0fdcf7129231d0af4ba806aa200000a4b1f90fdd384000a4a87e0000149184761fd1ee252463a15e97500d54741a3729230af4baa8806a6268000004e5f01896931419393b99491857a5d54403551043f21f9208e437d21790bc41b883f108fb05ccb99491857a5d544051de1b883768370c08f60dcca48c2bd2ea4201a988d0d6a001b2a9682524615e9752100d5c4dd5787e20fd43fd6c23d83f735c52d04a48c2bd2ea4201d9ad89191d0a630ac05240000293c3f107ee8ca674299cab0149a1fc6474298c2b01446c23d83f6be7dc52d04a48c2bd2ea4201d9ae8eba70800149707f20ff4a0fd608eb03f6b8aaa5a09491857a5d48403b35d16ef0fc41fa87eb08f60fdcf714b4129231d0af4ba9080766ba200000a4b83f907ee9c2000524a0fcb047581fbe85c52d04a48c742bd2ea4201d9af8eb87fc37508fc37f08ed400357806306b423a2f22744f42fa1bd0fe88e98690df88e8df1bf0fd88e10a611cc1fb0dccd8d91441bf847a1bb837000025e0d8470c08f60dcb367000026e090df88e8df1bf0fd88e00004b4165308e60fd86eb64a95280001599820012b07485fc3f45f8bf86ec3f54608e60fd86ec2f3cab2d9ca08004e486fc4746fc37707ec47000013964904002923047307ec378cab2a327487e000014e147fc3f708eb1920d70b40c538400004e74611d87f37cab2352443fa200005251ff0fdc23d163241ae56818a4d200004e4611d87f38cab29f3567559214c056025242fe1fa2fc5fc3761fea304761bb0bc6c923544298056026c2437e23a37e1bb83fa214c0560252c47a40000524608e60fd86f3ac648dd9a14c02b0139106fe11e86fe0dde07f611d607f60de2cec92096883fda1ff83f7823ac64835c2d03149d5823d83f9eb2483524107f299d0a660ac052687fe0fde08f29ac643c10a635dafb314994ce85330560292b047b07f27d0b2483567687e8fe88eda377437a1fd11ce2b65526a4b486fc4746f8df87ec4700002589847307ec375a05376408004a485fc3f45f8bf86ec3fd1823983f61bb0bcede834437e23a37e1bb83fa4000052588f404002523047307ec3735645bd013a42fe1fa2fc5fc3761f8c11d86ec2f24951a42fe1fa2fc5fc3761f983f61bb0bca96852493486fc4746fc37707ec47d1823983f61bce2d6864a461e1575249945ba20dfc23d0dfc1bbc0fec23ac0fec1bc5ad0d04948c3c2aea49338b5211c85e382909c84e20bc41b883f4c0d086e42f2178837107e211de2001e280ae70690dc85e308ec3f2851823983f61bb0bd30d21b90bd45308ec3f1823b0dd85e78d106e20dc21bb2c837907f211de2001ff02f42a6988ec47000009cb11ec238001bc80aae3baa1d188ec47000009ceb11d608e0006ee0200001493c9baa127560fec1f800004e76c1fec0fcaea84e892c23d847280800149b08fb047d74e4dd509d33a20fc41f841f8207e10476ae7a174d3441f883fd083f440fe208e00001397bba17425404000a4d270800149908001290d6a001b2b9d7742e8cec83f907e907f903f150bdba126883721bc83f21beb20de41fc847788007b40bb1a8d311c00004a588ec47b08e0006c8cea18f4d10fc87f211c87e907f211d282100129d93db543192d107e20fc208e20fc103f082386ee8c7a3641fa41fc83fc81fb4ea5d18c93441f883f8823883f440fe208ed6b6a9746365b211d211e4521cc3139b35bd2ceafcacc847c823c8a418a6b7a591479594a33adaa5d18e9d21f90dc6239847307ec37321aa8690fc86e311c45308e60fd86e929246a48d107e20fc21bb2c837907f211de2001f60b52ca491ab2680ab5000d94baa5949235a5a103f8c8c000159d907e10377520800159b08e1811ec1b965dd52ca491af3a103f8c98000293b20fc206f611ec1b9baa594925435e5211c88e447d10fd20fe423a702100139d9ae2dd52ca491af3a211c423841f8207e10476b9a965249d0d69344238847d083f440fe208e00001396bba594927435e5a20fe41bac2386047b06e6524920d591a103f081f920dc9641bc83f908ef1000f619410ef6e8e49080226835a8006cabab8a0877b74724840516ec847908e907e907f211d38108009ceb9e5dd5c5043bdba39242038ba904000aca411d208fa481f9207e904735e5dddd5c5043bdba39242048e8411c208e081f8207e10476ba5043bdb92420726841b882f105e10370823a9aa81a61bb0bd85f60dec2381aa83586e20dc3047105f2286047181f983761799aa86b0dc41b88a3047105e1811cc1bb0bca5248d491b2100025c214ad40036a04e865248d5937441f883f5420fc207e1047d5c94329246ac8000029220fc41f80000525d384000a4841f840fc208e00001446894329246aceba70800149081f840ff420fe207f10474a194928735a5bac3f61f987f60fec239cb432924da6b480000292c3f61fba7080014930fec1fd847516865249b4d69d107e20ff420fc207e1047d73a194925435a4d107e20fc208e20fc207e1047d8594926335646987ec3fb08ec3fb07f611df0189696283252f6a894926335a4d083fd107f1047107f103f882380001295bbb8a894926335116b0fc41f820dc608e303f61b9961ac3f107e0837314608e303f61bac68195a8006caa55363260000a63ad8470823800009c80001290c08e2954dd6238847483fd00000a48608e60fdd312974e9a10002b2c47108fa907fa0c11cc1fcc4aaa52774c47108e907fa1823983f75a58ed69a1e695534d000004e5f018969314193906e6e2955190211c423be0312d26283272107e103f0823ec0e65cdc52aa53b60fc207e481b83011c606e1214686b5000d914091a6e8411c208ea8207e20dc41b840fc208fab9d0241a92a48411c208e000014974e1000292081f8837106e103f082380000511a1dcdc51504a45c13dba38b4332ba9a4201e131c3ae9c2000524102382047d440fc41b8837881fc411ddcdc51504a45c3c13dba38b4332ba9a4201e13242ddb08f611d60fd86ec37b07f611ce973714541291704f6e8e2dad0ccaea69080784c90b517884744e89c85e43721f911c4b806b88fc3fd08fc3f7c06f11d17f0fdb0544e611f1be2fc4e981bc4745fc3f44e611d87f8df17e275c1b8df1b960b8df86e386c440011240485e42f22f2823d0be86f43fa23cc29e359717e2f91717f0bf86fc470cddc6f8dd5c6f308001370786fc3fe23cd00004c85b3735badc6f8df71b9c1bb83f708f340001399bdb9ad25ade1ff0fdc3f707e95aae23f0dc86ec3fde1fa374c08fa1811c607ec37626656ee90df86ea91ba6047d430238c0fd86ec58a53486fc37000013923764088004e53023800009a21811c607ec375bab98a25a437e1b91ba6047d0c08e303f61bac543e9a20ffc1fb20440027343fd114e1a6d11d546e8dc8dd437a1fd11f400011a81915cd8c512108ed92100052486e43752000028102437106e20fc423b6484001499080023302b7cbb9b18a67442390dc86e21b841b883f108ed921000526420008cb75cd8cac532d70df86ee1bb83745d53787e43761fabc3746ee0fd94608e60fd86ec65d3bd70fc86ec3f00000a4f0dd1bb202200149707e000014211823983f61bd1974ef7787e43761ff0dd1bb83fd4608e60fd86ed0eba764bc1f8837b07e0000149f06f437d0c08e30372cd875d3b6788e43f623b83f47ec8e51cc1fc2b361d7524f0ec38477c23883fb08ec808800511a1fab704798238b82e9d9208471e08f4476ac11cb388e0ba76cef83f106f60fd5381bd0ddc1f9847981f8c0dd9c17520f0ec539387e43761f8000052786e8dd8fe8e60fd86e76cd705d483c3b1411de1f90dd87fc3746ec7f47307ec37687705d483c3b1411711c87ec47383f47f91d47307e59ceb9a28b87705d483c3b140eb1d21b90dc4370837107e211cc58b8b26d1bca43721b886e906f20fe423800012104e9a2c9893487e8ff1faa46eb047217928c11cc1fe37c5ec6b8a68b2443f47f8fc000029246ec808800525608e42f00000a623047307f8df17d1ae29a2c9d21fa3fc7e46eb047217aa3047307f8df17b5c5345c3b2107f43fe1f80000527441bed0bc30239837e17966dc5345c3d3a211e88fc47640440029220ff686fc371b8a68b706420fe87fc3f64022001590837d6c08e20bd607e60df85e989714d16e14e883f107e107e081f8411db1f4d2b164cc9a20dc41b8837081bb8b5226246883f107e107e103f0823ec7d345a913326e2fc5ec5fc2fe1bf11c14543485e42f22f2823d0be86f43f28a51d1a437c6eaa86e9811f50c08e303f306ec5a28a5124d21be37000013950dd9022001394c08e000026886047181f98375baa28a5165a437c6ea1ba6047d0c08e303f306eb45150ea2c9a20ff87ec8110009ce83fd14514e0a2c9a46fc4745e611d87f8df179a9aa81b8fc705c6fc371757135241b0200080a0243722f2823d0be86f43fa23bc29c13dbab89ad21a437c7e46f611c214608e60ff1be2f391827b757135e46e37a5c6e62e2fe17f0df88e14b2304f6eae26a222b8ff71feb8de610002620f0df87fc479900009b0b62b6964609edd5c4d4c5bc3fc7fb8dce0ddc1fb8479900009cc5e56d2c8c13dbab89aa8b88ee0fdf22400056441fd847da1f80001290d1ada591827b75713551de23b788ee1fb83f3b9ada591827b757135517847706ef9120002b220dec1fef83fa1b83011c606e399735b4b2304f6eae26ae3af9480009c883ff07fb43f00002522964609ede9d5c4d4c4da23a3fd47e46ea1bd0fe88fa00010989b1a591827b7a75713551084721fb62440014921fa748cbc00015921b8837107e211db122000a4c4800212b5cbb1a591827b7a75713571de1fb87ee1bb83774b2304f6eae2ba6a626f8477c9200029220fec23ed0fc0000948a55dd388e43f623f0fd1fe47d00000a22a3b0fe4b894aba78761dcb88e43f623f0fd1fe477c92000292a3983f7be252b82e9e1d8708ef11c87ec4770fd1fe4751cc1f9e295bd74f0ec3b9711c87ec4770fd1fe4734a8800c14c547307f1a14adeba78761c23a20df87ea1b86047306fc2f290a2680004a786e00004a786fbc2fe17f0df88e281234df08e20fec239c0fe87ee11d5308e303f92502ea41e1d87727847107f611ce07f43f708ef91d0a624ac0524c23ac0fdef9b40ba9078761c23be11c41fd847381fd0fdc239847581f99e81bd7520f0ec3844f823840ff608eb80ff41fdc11e608e980fd34281bd7520f0ec38c7587e21bcc11f9430238c0fd86e89943487e43f10dc20dc41f8847658294912624690ff487e21ba41bc83f908e00004a5534a48933268411e423be25000149b08fa103f00004645cdc534a489372111d23e47d47e21be80000524611f1fe378a625cdc534a48f311d23e4723f10ddf128000a48c23b0ff1bbd712e6e29a5245c047441f883f106e103752922a44cc8db07e106e0c047181b84826d0d107e20fc20dc20dc41f88475602463d209991b20ff641fa41ba41bc83f908e00004a45348c7a413526840fc207e1037081b8918f524826a46e3762fe17f0df88e14541a43722f2823d0be86f43f4f6f4a248690df1ba86f3047a50c08e303f61ba7b7a51246be5200027220ff87fba0fc0000948a57b7a5164de23e3f571fe3762fc5fc37e1ff11f5735cd8d2bdbd289a889c23e3f00000a4e3fdc6ec5f8bdc1bb83f708e00001496ceb9b1a57b7a513531df08fc3fc7ec6ec5f8bdc1bb83f708fad73634b30f6f4a26a62dd08f43fda1fa86f42fa17e837d07fa773634af4a26bcb441bf0dd4370c08f60dcbdbd241237441ff0fe87ed5823d83f73a07b7a4864

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x1828104222040000800100000101004000020400020010060a04108880000040010000004040100000810000820401828104222000008000080080001004008020400020010060a04108880000000004008000040100000810000800405828104222400000000400000204004000020400420810160a041088a0000040000080400020040008010001800401828104222000000000000010000801000200400060010060a041088a0000000002000008200040008010001820401828104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (186*i)) &&& 98079714615416886934934209737619787751599303819750539263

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

private def groupPresenceData : ℕ := 0x19bdfe1cfc1ba7fbf03fecc1eedc7e783fe7fbe03df84803d1c0fe8207cc5d

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x8f7f6d57432c1d0e00

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (8*i)) &&& 255

private def guardPresenceData : ℕ := 0x50020242000040000080008c2000800022020900002000010800100800444002320020000080008404000000200002040010c000000800000080000080040000200002001040802400012000200080000400180020020108100800804204000200001010008080002820000148001840004000021000100181000800844010000002001400000842004210200000c0100008404000030000008000060000300000408004008e00282000001004100018000040000220408000010b200018000008030000088200400014200031040084000420000108001840004000021000120020000100000844004000020030004006021020300100100000c000010040000a0800004200061000300001000008200408000020101110004000004400000020200108000c020000001000d0000880004400100020800108880020020122001040082480004000090000490000800c0480609200094000080080a400008080000402000024004080000490001200440002240020c0040

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x49e49239147a3b1a8c45e2b1388432170983c1a0b0380c01fefe7ebf1f6f87b3d1e4f177bb5d4e872b91c4e06f375b4d76b351a2cf6632d94c862b0982be5e2ed72b85b2d164b055aa950a55228d409f4da652c95492411a8a4421d0a82409fcf87b3d1dcec74389b8d66a34198c86330978b85b2c15caa522893c9c4c249208e44211007c3c1c8dc6831170b45628128843c1b0c85828130903c1c0b040180600

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (9*i)) &&& 511

private def guardWordData : ℕ := 0x22a4538a4ab5cfb9e4025d0b9b9c2e65bdf09715505c0b73027c0e69ccc4d8d0c06344675451314ec4b890e38fda963f2e29c5b8a7122cc881f73ed19a21bde008a45483868810fd45a8a87c7ce1eb800090f21d945288a082f3dc1542a5bf9ee6f8df9bea7a7b6f65bcb786ecdddbb12d25e9d49712e6eadc61cc380064a8710038cb0da1a3d67aaf5219a684cf0ca18c646c70c1b042f8590a9e600700e98c03bcb850d51724634be97a1334d4b9180039de84317e2f3c94a8034748e8690d1e1041e68ad0da124a682d01e3c1a39ef1a0c24648b05e0b0d51a80362ebc467704e093380da3011d239470cdcc4bc1780efa072347791719a00446302a048ac0a802e0405e77662c0680d01a29ddd3b880d0160189f32e62a009b4800ff4e045b76cca5943f964ac9992ad55a8fe1fb80e7ecb3d673f5440fd190bf37e51699031e7646c98d1b07dec5d8c317762fb9d7bae7da699d6bec7d60118ab14626688d080475884588a107d40398830f61c011f4c5833715a2aa0c4160118630b07515584ba9750ea1d33a5008c1c163e460eaedf1ab9002c14beba3

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (11*i)) &&& 2047

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 2047) ||| (unpackChildren k (bits >>> 11) <<< 20)

private def growthGroup0Data : ℕ := 0x83

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (8*i)) &&& 255

private def growthGroup1Data : ℕ := 0x1000400205080200106840100081400280040a4004002050202080028040801408400400a04200200582

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (37*i)) &&& 137438953471

private def growthGroup2Data : ℕ := 0x8b4b0513bd4640db0a4dd2

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (5*i)) &&& 31

private def growthGroup3Data : ℕ := 0x396e0319105d8e06e03056130321403a47065f303e14a9e14065f433e147aa0b06e140316f0556e6296e03c6e0307058c6e0547358c730568e03a920665105e4c578ec0568c0662c0564e0316e0661406470066307d22c7499106dcb395ee451ee5464e03e4f4524e5368f53692031d40e06e01194498705207002e4f6e1d305e6e431d350e6e02e930568306c6f06c709f1500457003c70038706e1736e07365df003d6f4da0e7a9eb0707302da4031a4070b00706e0461479c73070717a06e0707206d9306dd203d7306e1303c6b055f205e3206df206e32045f40566b03e6b06d737922f0558b03d8b03d0b0118f04e8f06ca3038740568b06c9406c6b06db4045ec0462c035b406df303494431a602e8e98a8e426470659141e4705e2c416470664c40e2c02e4c402474022c0287003a14031d00658705e27039942224e064f1064f20287305cf2044eb3ce4e0666e0589202c6b06c9205c6c3b68d06c9302ceb02dcb03c92059a6058cd01df100cf200cf12827001df206c723808634d630119304e6e03473030ae03c93045cb01df3011867546b7506b05cd10368e0328b0456e7456e034700306e0322e0468d2c64e2f8ee3264e3222c0328c055a62f0f303e8f05686031a604cb205a5468cf304cef0328604cf303e86064f00206c2e0d36289072a5071e2c71d91064d3034d37162c6a22c7122c64e515fa3202cf10548f05a2e2a22e2a23303287054f0048f305193048ae050ae03e8e2809003690038d403a8fc9e2ec9e6e041b10418d031ed041ec258ef0406d05db105d9105cf105a0c040ed03cef0659003e0c064ec03e0f02e8d04d94041940668e20613205932023302e6d02e51604ee62e2e69e4d070cc0722c06e6c041b202e4d0653404e141aa141d8f005c4e0684c06850061b11c53403cf0038540dcee06626648ee64e6e04dd304cee19cee19e0e0360c05dac1907418db205c715edb217cee17d8e035906122e02db20362e15a13164ee6a20c031f4159935fa2e0566e02e6e14a2d00cef03cf102e0e5fa0e0d8d4130d40320e038f40423005db00119000cf00547202cd201daf01db164e0e10131055b1038900f5310584f0ed310304f0e52f061b000cf401873030ee6062f64df1034ee04cf0054cf62a6e05e0e610d00560e0590e031110326d0415403114032340395109074014d008991051c76060e0407200ced074935f8d2

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (20*i)) &&& 1048575

private def growthGroup4Data : ℕ := 0x2e6e228e02ac88ae71ae718e5f2e2b733f0e2b903ea75f0e882e016c2971704e02a302ab01e36f8e4f2e4f0e258e018b25ce0184016401cb01a302ef1f6e01a61f0d1ecd1e905c4b1d6d4acd3b4d1c7001663aed02f031cd01eb01ab67ce0171018319d019ab064e17ee175216ee02a731472f4d02c6032702ec01ec66ae4671465265ee12ee12ae0f8e128e126e0206032601d310ac10b0108e01cf06ee42f101b159310cee0bee0cac588e0bae016d01ac018c018d428e0a460a6601e6582f5812097101cd070f071202ed7cce088e086e02e601b0614e410f40f102ee018601e7062e01d2017001d101ce01ae01ee310e01ef30ce05ef05ce0187304e05b202ae01d003f0016e2f8e016f01b201af

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (16*i)) &&& 65535

private def growthGroup5Data : ℕ := 0x380b822000e034ba8201012054460201012ac0bb011001103c06020020fab8bb101001102c07801010f03005828000706c08811001206c0890100120640c91000142c859120000f56cad91000140640c91000105b500080010e0340a881000e03407880010e718ff840100ce545e200100f58550201000358405a0200065814f201000358005a400006e505e200100f038afa001010038af2001010e404f2020010e3c4f240001003006042000f03c07842000f7e8bd081001304408842001006c0d842001002c05842001003c07842001403006828001103007220001106c08811001306c0888100133948a200010e5448a200010e53c02012001253802082000f0e01c090000e054f3080010b03cf3010010b498a409000106c40690008110380700101130540704008120540a83000120380703000127c4f8001010f7bcea80101105048b2000112500a120100129ec0900110030580680808080589e802800f4ec9c821000f4e89c821000f7acf4100010e0300588008117a4f4100010e04c0985000149c938980000a02c0a89000140340d91000149bd37180000a02c0a8c000140340d94000140340d91000110340d940000f06c0d850001404406008010b0440d808011003c06080081306c08880081306c0d850000804c09850001306c0d850001343485880080d4288404200140300500801103f47e042001404c07088000b04c06888000b0306c880010b0d81b042000603009a80000d0580b0420010610c204200133c077a00080d01c75010100b01c75018000b01c0501001126e8dd042001305c02082000602c02042000605c058c0000e01c26010010b13003a10000b06c0d920001106c0d920001201c72010010b01c72018000b3846fa00080d03406900021004c6c800110b01c05010010b630c60c0000e91006808011403c0d901000e06c0d8c00013628c5001010e738c9100100e8fc65204000603007820020f1a85f20010108f062a04000603407820020f2f4622001010734c9100100e1a85f200100f2f45e200100f034048a0000e0580c80402060580800402065ecbd804081264cc9880100e5f8bf040100e8c005808101302c0ba80000e05407830001203007908000f24808012001004048830000c6a8058c0000d06447801100f23c47022000f04008022001189512822000e89409840100e0580b300000604033840100e0402f840100e0700e08400140640c80102061f03d88400140303c808009104c350400094600c001010100301b00800910300600408110dc1b822000e6ccd9820100e6ccd9802100e6480381400130300602200060640c88200100400200600110540a810081202c05880080f63402022001112c0200600116700b860000d01cc0804100f01cc9804101101c10804100f01c2100410110f41d8041011010018021013604c0840100e64cc9810100e63cc702002120115e00210130340600208100115b8021013008068a0000e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (48*i)) &&& 281474976710655

private def growthGroup6Data : ℕ := 0x5c859300000fe6d532200011e54d1a00100f5857fa01000358405a0200065817ea01000358005a400006038ffa001010e40da2020010e3cda2400010a5cc4280000ee2179a800007038e2202000f038e2240000f03805a02001003805a400010038593000012e1144200010ee0d43a00010e038c0a00010b038c5200010b038c0201000f03806a00010b4f0c0201000f03806a0100039d89ba040004038f22100012038f224000120e00da1000120e00da400012d5cc6204000696cf1280000bd4006300000d0412ca0400063a0d5208000b3a8c2200080d94ccc200100e948eca00100e340e8200010b8fc662040006038c7a80000e8dcbd108001029807a00040e29407a00040e228dd220000e224dd202000e21cdb902000f218db120000f20d68a00100e20d68200100e0380ca00100d0380aa00100d03841210000d0382d210000d1c10da00400c0390da02000f038da200400c1c10da004010c64c920010111a4c5a2000061a0d7a200006184c5a020006180d7202000685431240000e160c7a000111144d2a00100dc4827a00100fc1810a00101203824300000e0c507b00000e03823b00000e03801a00100f0395d200801103806300000d0395c200801103806200081003801a001012038c0220000e808bd1080012

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (48*i)) &&& 281474976710655

private def growthGroup7Data : ℕ := 0x3606c05910101001803a28a08011103603c0d93000122ea03c461300012558e7555930000703606c0ba0801125540380731000070185b007021011489e598b3242000689c590b2242000601c03807082011001c038070c0011001c03807042011001804c07a88000301a03009b80000389403e248460006722a714da4200060320640a908101002c06407206000602c0380624400063fc7f4fe081010e01a03406a80011301c03c07005011452a06c0d8c2000f228a508a06200124b406c0d8c2001001602c05901011202e05ce29c0000c51ee15470b0001103606caaa08011302a2308a2a0000f22803c8a08101102945254309001105e0bbd42890010b7ba51ca3901010e8749f93ea3000115dc05576810051027e03c9f022800f5d8bac07821040f2702300a821010f27003c0a821010f25a9dd7504009120184c499880091101a4d49a08009112644c49802402146e8dcdb9006020601e05407021201301c06c0da50000803606c07021201303606d3a050201401c00c07008111201a00c0a801111201a05401828101286a498928d0000a21e9b536150000a01e9a80a88108130369a40a8a0081303603c06b0008126ced9933050081302a06c09010141402e06c09040141401e05407021201203606c07021201223646de605020130264680d91008120264640d94008126be03406a04020601a06c0d950000801c03405906001403606c06852001401c02c06902021403244888a50001301c41882240100e01c40880a02100e01e03c7f842100e01c0640ca42000e4c20340510801101fc0640618800106a6981a90800a0d0320300c84a001401803006242000e01805806904020611a3e40604202061ee0640c8800a0d1ee030060800a0d01803006081010e1e43c4769000a0d0a003005aa000071d8030761000a0d1d40312b9000a0d5beb79e40c0100e1b8371a30c002064a001d27a10010b1cc395a20c0020600e93125818010b31a01ce9090081131e01ce905008121bc3746ea000a0d67f0720da000a0d1b8370060c0020602e02c05881081103606c052080110018030069000a0d0dab7120810121001830c35010121001a31c5e81012101841a8608840814784b6c5c8b0000e01a5e8068b0000e01e05407920020f31603406930000e01803001908101202a03c07828020f02e02c05888081101803006122000e02e26c4d922000637a6fcdf862000e37a6f8dd860100e37a6f0dd842100e01803006062000e45a8b114023001345406448122000645223446122000601622c082c0000d5aeed563860100e5aced162842100e03205406822100d0b00300711010140fc8843e80106140180300618200060eac7df88064010438c718d840408c63a1d1f8824400c438c718d840409001803006208020201803006240100e0da63036018081303203c3582210122fcb2163860100e2fcb1962842100e31e6a8c78540012584670d2060100d426054059900006424054059900006018030060a0100e31a63402026001101c03802062000d310620cf044100f094124ce844101231e010c7022021202e1041f820108e07c8281e004501101603c059800210318640c6070000e02a05c0b848080f05003813840a01401803006030100e56ce900f0b0000e2f4034068b0000e

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (60*i)) &&& 1152921504606846975

private def growthGroup8Data : ℕ := 0x2deaa581b10000e8a05a4b4a420006722a8d7e2420006884bd57a24200035086e0dc201010e874a013fa3000117b47b4f6101010e6f69e53c201010e7b062cc59c0000e6f403406ac0000e24449c93a50001285c48490250000a6d6600c5b0008126d4798f2b00081285c4748e25000086ca03c07a5000136c806c0da5000136c406d73a8008136c206d73280081385ab9d7325000134c86e0dc204020601c06c0da500013852b94f1a80080d844644cba0402064aa724ed90402064a264cbf2c0000678a760eb1c0000b678670d52c0000b8320c0cba000a0d786670d51c0000b8280c006a000a0d82263ce6230000e66c5e96d108101077e724e4084020682072cbd1000a0d77a6e4cc142000f81e2d85aa42001081a0640ba42001080e05407a30001177262cc5930000e66403406a30000e76e62cc59c0000e66203406ac0000e6548ad15a220006448200c5a600006446200c5a420006648b4568222000e7e08650c22200067606b0cb942000601c198d6a8200100b6670d4982000f0ae670cb9a0000f01c67c02206001101c68002242000d41c604cd140100e41a64ccc910100e40c62cc5950000e74e62cc5950000e61003406a50000e40a624c3940100f406614c194010127c4600bfa90000e6085e95a9080112

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (60*i)) &&& 1152921504606846975

private def growthGroup9Data : ℕ := 0x5e4bc2b42ee08c043959ba2564e7c990008ab1742abdd0130040c03606c0d81b6300016a946a16b2d4a044039520d42d059d40088716501a034068c3000e73045dcbb9608c040c038b12a153eb080041c9b92534a6561000180c02a0300a94810100180300a815214202111d4c44652e11808180600e01a038a4080780c01a0380710a100f2ba0380c817584000e568ad15927a708003d4908f2b003921020181502a0640a9c2001070e55cab2f328410245514680c2a68440438a928c01854140808714c29803144891010e5e4bc4f9381122021c02d18146018e00103941283506a0438040900c0180380710901124d64ac959224a01010dc1b78046dc41808188a1292284a038800936d4e69c1b6150040703606c0d81b0e200289ac9212324494020280d91e03647838800981b02a06c0a871001223e035b480d304040cf35e83cf79c340204d3280e01c04868040991823006c0d854021203606c0d81b0e200250adaf35d6b841808188a11522844c38800635b22043c8710602066b4031acb5808c040cd58073566aa1180818063511f4038c005068f51ea0592eb04020684803e11a5a08c040c0300680c01a92040400600c01a03505080800c0320300624a0010698961a58ee608040c05d270e783e31008180b80702e39d0c0085a4d01638e0e8c4020601601c058e343002160300d80c01488404386da494920116100030da1b433d243000a0d018030020d8414202035c6b1d348e4840438068d01a003564000581b036035218e0021300e3480db3d02812260300600400682840419d0cb4808f908090833918c8f51da10121001e02c058bb050241e2c05801902e70800400b00c02c05823040a2361688d606052021002c0300b01608c10240580601602c118204ce18af15c824e0080700b02e05d1787008120162b45680b27000282ac0233302e01848500600c00e02084808918a5b2b60079c0040e808288058174142026030520a301e700103a010a101605d81080700f02405007810a21002a0540aa2e2181028cc195bff7fc58800184e89c018030b0080709d13803006142100e018cadfe3fb2c4000c0300600c01858040380600c018030a1080709a02a2644c036001244e899132160c4201c6d569ad27664884038198156460cc1b0009323066054198b2000d4441fc3fb2250c00201e80700e01c81900410fa1e0dc1e030204a2cd368b3165814500c01805c3980c0802a280303786f43488840380606a0d48583108072c33561718b088091101c05c0700e08a08280b40605501868040382805401803098080704e0961340712011118b2afd5f2bd360001c0540681501e220243c0a80d08c11444048797c01e03c058c4080f32c0d41a2092a0201c0ac0702a05210610501320404a08c11500880b01e08007888090f

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (71*i)) &&& 2361183241434822606847

private def growthGroup10Data : ℕ := 0x1c63d802fe5840020e4defafb5f4b08000e222f75eca4d210205c375d2ba1eba50080a6d0f4de93d1608040d09d71c628c2b08002da781903278583000334e02e78006344000684af28ef997500141ad29709843bac100819a4ae03087718201034151a29096eb000a0d816708e0804384000cfe99732d6589880018392ca0ee875122007be809083c23ab0000e8ae62cc598b360001cf9c0680d01aac0003986bab754010a900033e532a650021520006

private def growthGroup10 (i : ℕ) : ℕ :=
  (growthGroup10Data >>> (71*i)) &&& 2361183241434822606847

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 1129 ≤ i then 7 else
    if i < 514 then
      if i < 11 then
        if i < 2 then
          (growthGroup0 (i-1)) * 8 + 0
        else
          (growthGroup1 (i-2)) * 8 + 1
      else
        if i < 29 then
          (growthGroup2 (i-11)) * 8 + 2
        else
          if i < 378 then
            (growthGroup3 (i-29)) * 8 + 3
          else
            (growthGroup4 (i-378)) * 8 + 4
    else
      if i < 931 then
        if i < 693 then
          ((let z := growthGroup5 (i-514); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          if i < 772 then
            ((let z := growthGroup6 (i-693); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
          else
            ((let z := growthGroup7 (i-772); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 994 then
          ((let z := growthGroup8 (i-931); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 1109 then
            ((let z := growthGroup9 (i-994); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup10 (i-1109); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

private def before : ℕ → ℕ → ℕ
  | _,0 => 0
  | m,k+1 => before m k + (if m.testBit k then 1 else 0)

private def programs (i j : ℕ) : ℕ :=
  let group := i/32
  let offset := i%32
  let rows := groupPresence group
  if !rows.testBit offset then 0 else
    let row := firstGuardRow group + before rows offset
    let neighbors := guardPresence row
    if !neighbors.testBit j then 0 else
      guardWord (firstGuard row + before neighbors j)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 7 21 i j k E || localOK 8 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 7 21) db mask 8 21 i (rowActions i) = true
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
private theorem page2 : Segment 256 2 :=
  by decide +kernel

private theorem allRows (i : Fin 258) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 7 21) db mask witness encoded 8 21 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 7 21) db mask witness 8 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append page0 (append page1 page2)) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 258) (root := 257) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 7 db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthDistance8

namespace Erdos64BoundedCycles.GrowthDistance9

open SimpleGraph

private def blockLengthData : ℕ := 0x6a555d6f8a8a95958d989d80000a2848ba5a678c8a99d93b67ac1bd8ca08592653ec54c271847b421f560d06d3de1b1797cb257ad583aade7528130170b48e3d1d2cf90000c9e98fb3cab9b89397d3ada1817faabc886c35d4fb6d311748f46a214ca850b4262ce98b3bde2a1663a572a850a9952ab92bad62e096330596c86838cdca16b2c556c88230dba8a963ba18c6f4eac1ad0188c5ec770d16ffc50198a51168d26133a20ce622b698d36dbd9e44d94025966a66bb0a18ae6330a1b2a42a9d829d9

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (148*i)) &&& 356811923176489970264571492362373784095686655

private def blockStartData : ℕ := 0x85107f8575996a055bc450e4442b37422b3e19f70c0b0000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (16*i)) &&& 65535

private def blockData : ℕ := 0xd43e42721790dc87e44f8b8600350fd3e7f3797c9e3e1801b8dc89f8df87fc4fe279600de27b13c86ec4fb09fc3fe1ba601a43f44e89c85e43721f911c89e740ac6c06f0ff138000e3601c4fc2fe1bf0ff89e181b8bd17b0fd13f42984f308e60fd86ec2f6b60dc5e8bd87e00010d8144e613cc1fb0dd85e9869847308fc4f227a42983fa23cc13ec278e3442790bc85f43f51513d0be86f43fa23d13cf3485e611f17a2f2561f8c13c608e60fd86ec2f3d8278847d18278c13f88f4475630278c13c726d76609e104f9827cc13fc27e84f8c9b59f24c278c27984f4c13f6408004a5f1936aa84e884754609e304fe23d11e3027c604f18278daace8613cc27a609f304f00000a4c8100094be312d5649d0827cc13e609fe13f427c5acfac9269c13f1be37e1bca6c0000acf0df87fc47e27eb9742d67d6591847308e9823cc11e609e00004a7683a16b3ed8b34e9847c5e42fa5a178c13c608e60fd86ec2f34c534c27984f309e4c13d564850009082d9b64cd0c13c0000292304f1827f11c423ec604f18278e85b2613b304f9827cc13fc278413e2da7d309086f213c86e437108fa20dc41f8847109faf5d0b69f9e4ca420de209e20dc41b8411c206e103f0823a685b4fcf2f2673a613cc279304f9827b2428004b134aca669ba304f1827f11c423c604f8c09e304f1bd594c2584f309e2604f4c09e0000149648500094c625eaca633a42f217d0ff427a27a17d0de87f447a279a3a8d108e304f1827f11e88e4a30478c09e3473c8e49a304f217e2f45ead83f0c09e3047307ec37617958d1cf23b2b08eb08f611e900001496ec11cb26c68e791e9d109e713e89ed9920009cd84f2cd8d1cf2ca3d2d217e2f45f1813ec1f8604f1823983f61bb0bca8e79511d936c23ac23d847d6c11cada8e79511e968208faf08fa11f608e5956d473ca88fcef13c89e382983fa23cc13ec278a02836609fc3721bc42d847a17c604f181fd8372837d40243787e43fb09e20de220008bc0a604f5823d83f84c8c841bea0523441fc837109f43f31513d0be86f43fa23d13caaa7a46420df50044d907f4ae0fd41fac13e220008ac083013c3023ac0fe2d6aa7a46420df500c4a11f5423e83f2b44745f437a1fd11e89f37050009f0eac5cfb5aa9e9190837d405168239411ea07ed508e45ea0dd41fa847509f37050009caab9f736b553d232106fa80e3211e423840fc211c42f106e20fc423884f9810009cba684000acba73ed5dc96823eb411fa07ed08f42fd06fa0ff423cdc140027299f6abc4c411e208e080fdb211c42f906f20fe423c84f7cfb9b55e67485ed39a51839060524c23e2f45fac3f1823983f61bb0bcad6634437d69cd48c1c830293304fc6e8dd88f402000a48c13c608e60fd86ed9c9b59827695c1fc83f681fc440011b041809e1811d607f098a6c847908e103f08475485e42f106e20fc423884f9ca80004cc17b5e2620126823b411fa07f3939e3131575032720000149d08f42fa17e837d07fa13dcf1898a06a065714ccbc4c40675c23b847f07ee23ce4e78c4c55d40c9f0e2fc5fc37e1ff11f89e735e33a620325823ac11f607eb08fac2f617d837b07f613c336f19d31029709ee13fc239c4fc6f8df87fc47c9e32b36f1311500539d908e103f88238847d2178837107e211c427ebd661334d3847f07ef047e23b9e3131435032738bf86fc3fe23f13dcf1898a1a81939735ccc26122411f207ec811f6423800009c90be41bc83f908f213c00004e5736e66131988278204788278209e20dc41b840fc208e213c1ce6dccc3ebba6200a18ec411c101fc411c208e20bc417840dc207e10476987d5e4c40a4d6823f40fda08ed08f42fa17e837d07fa13d2e661f579310392209e0811e209e08278837106e103f0823884f0e32ae661f579310050c74c23e2f45ec3f44e3047307ec376179ab286984fc6e8dd88e42fe518278c11cc1fb0ddb12720ac48d309f8dd1beac47217800012a118278c11cc1fb0de24e415893486e437217884fd06fb42fa1bd0fe88f44f2bc93905664103f000004e77c1fe83fd827b6047d81f9e45e49c82b53ac7e8fcc4f21b8c13cc23b0fcde564e41599358fd1f989e4370c13cc23b0fdef6564e415a910fc87e437217884f281bed0be86f43fa23d13cb42f6564e415b9d9827f0dc86f611c417c604f581fd837893908f56646f0fc87f613c41b93027ac11ec1fc224e423d5993687fa13d13d0be86f43fa23d13cd1d41a211f88f447e51823c604f1827d472434427f13e89e304f888002343613cb1211d04fa8f48d0c13c85f8bd17eb60fc608e60fd86ec2f2908e827d47a4d086f8dd1bd8479820009a21813c608e60fd86ed9aaa9988e827b726b66654740b10437c6e8df6c23cc10004e430278c11cc1fb0de746aaa6623a09edc9ad99951d0347420df86f437d82383013c607f60dc6aaa6623a09edc9ad9995651d0344d0837e1bd0df608e0c04f581fd8372b6b3aaa9988e827b726b6665594740085a42fc5e8be3027d83f1823983f61bb0bd413db935b332aa23a028868837e1bd0df608e303fb06e6624e09edc9ad9995511d024468208fe11f423ec11d54d0cc49c13db935b332aa23a0689ac3f213b20a613cc23983f61bb0bdac5ea03587e00039701213984f307ec37617a17a81ac3761bd847d85617d837b07f613c0bd41ac3f61fd84f61bd83fb08f613e020010c812c97a86b0fd87eb04f61bac0fd608eb04f8080042e064bd46f0ff1fe37f1587e89cc279847307ec37c5f89d7355e23e47c7e4ac4745fcb37060009e82613cc23983fc6f8bdafb88f91dc1fba7080014c40000292c4745ee9c20005286608002760984f308e60fd86f8bdb798bbc47c8f8fd5311d17b2cdc18002720984f308e60ff1be2f7b95711f23b83f74e1000292623a2f74e100028433040013704c279847307ec37c5f59973bbc47c8ee0fcc4745ee9c20005319820009a82613cc23983f61be2f75bbab88f91dc1fe988e8bdd384000a233040013304c279847307ec37c5f7a2efbc4fc9ee11cc4f46e53cc23b0ff1ba2b46e5dc519dd7c23b847f07f611c85f37060009f0cc11d607e60df85ecc6ae23e47707fa0000144588e8be608002742613cc23983f61be2f6ce631ef84f709ef0472c2790dc613d608ee0ff86e8accba631467788f91dc1faa623a2f309e611cc1fb0df17cdcb1eb89f93dc23989e8dca7984761fe377ce8dcb18a33bc47c8f8fcc4745e613cc23983fc6f8bdaeae58c9713f27b847313d1b94f308ec3fc6f38cdbab96314a7788f91f1f92b11d1788a613cc23983fc6f8bdeeb2a6b88f91f1fb9e84ada3ac027c2c4745ee7a12b68eb009e2613cc23983fc6f8bdd1736cb249c47c8f8ff400004d1623a2f000013a1309e611cc1fe37c5ef9b736cb2cf13f27b847313d1b94f308ec3fc6e89cdb9b6775914e7788f91f1fb9e84ada3ac02642c4745e309e611cc1fe37c5ee76859d3789f93dc23989e8dc309e611d87f8ddb5755330f6d0b25e22388f91f1feb11d179847307f8df17b68dd54cc3db42c9798f13f27b847313d1b94f308ec3fc6f48baa9987b7768592f1451df08ee11fc1fac2390be609eb03f306fc2f5a9987b63592fe4df08ee11fc1fd847217cc11d607e60df85eb715330f6c6b25e22784f709ef047584f21b8c27ac11dc1ff0dd1399715330f6c6b25e28a3a304718238c0fc423c604f045506884f21790bc41f909c4178837107e211c9f517424e180025242f1823ed8370c09e1811c607e60dd85e724faaa8ac8d108f4a1813c30278604f860278604f0927d595545a468609e304f1827c604f000024c2469f927d595545e4d084f10dc86e437106e20fc423884f558f773f24fab2aa8a22484f10dc86e437a4f000029320de41fc847909e00001497cfbb9f927d59554531d0413c41b8837106e1037081f8413deee7e4a31f5655514c542926cc1030a4ed83fb07f60ff607fb0472cfbb9f928c7d59554551d0827c604f8c09f1813f493f3eacaaa2f234904f21b90dc86e20dc41f8847109facd5324fcfab2aa8a2268902790dc86e437d906f20fe423c84f00001396bca9927e7d595545311a0000149b07f60fec1fec0ff608e59f795324fcfab2aa8aa3b611f21585f60dec1fd84f080a036c27b0dec1fd847b09ee4001d7025eccbc80481ab04f61bac0fd608eb04f72000ea8177772665e40a41bb0475823ec0fe459823882f8c09e180fc606e50ceee4ccbc81c86ec13d609ed811e609e20de220008b831813d3023ac0fcd1210ceee4ccbc802235b0279604f16023a604f906f1100045414602783011c301fc5548433bb9332f20189b20fe41f840ddf018000a63a883fe5213882f106e20fc42395e5548433bb9332f2028a423c847081fbe018000acebe83000144442390bc41b883f108e213e8020014a164e45e5548433bb9332f2038c411e208e080fdf418000a4c84783a8f8e000548485f20de41fc847909f401000a4ce6e45e5548433bb9332f2048eb4c7614927c67077f878525a63b0a49be3283bfc3c293d813cb07fb047d827b0a47c1c3a0614216bdaf2aa4219ddcdc9997901c4d31d85249f19c1dfe1e149698ec2926f8ca0eff0f0a4db013f4b07ed811db027b0a47c1c3a0614900000525b3af2aa4219ddcdc9997902464e1467483d5a7e386066e1465483d5a7e386040809e6709b483d5a3e38604103f0408e0813dc2a41ea50f1c30227cebcaa908786777372665e4014d13204f6409fc811d904f906f903fc8238000749e75e5548433dbbbab9b9332058ec411e208e080fdf018000a4e8411c417840dc207e104f3bdbcaa9077605e564c45714413e209e0811cfa0c000524209e20dc207e10470827d04c52818e97c655ede55483bb02f2b2622c8ed83f61fb0dcc1f909c608e303f306ec2f6eec0bc8ac86d847623ac0fcc2390bc4518278c11c607e60ddbe4ddd81791691b613d89eb047184f21b8304f1823983f445549bbb02f22f269af604fac09e6c047cc09e103766023a603f4aa9377605e45e4db08ec47581f80000524c2390bc00009308c13c608e303f306ed975526eec0bc8a22b09ec4f58238c2790df418278c11cc1fb65de5549bbb02f2298ed84f627ac11c613c86e18278c11cc1feaa959377605e451107c03000159dd827883f0c09e742aa564ddd817914c487e43f21b90bd85241ee0e818566423c837d213909c4178837107e211cf42aa564dddbd8179551502477e09f704f3c08fb04f106ed811d607fe0dd64e3ddd817914bc446f847708ef03fb08e42f9827ac0fdc1bf0bde9a4e3ddd817914bcc4d784f709ef047b09e437309eb047707fc373c5ede5349c7bbb02f22978a489e13dc27bc11ec2790dc613d608ee0ff86f48bdbca6938f77605e452f1491d181f88478c09e159406884f107e427105e20dc41f88474aca0688378c09ee2ec0fe1809e180fc606e5cd5b41a20ff608f0200082828c04f4c08eb03f76868073566437609ed811c97609f60df607fb0475310d00e6ad48d0847907e108e00004a485e20dc41f8847109e494b310d00e6adc9a109f211c213c437107e211c427838bdbaa5988680735631484f4823b604f481fef6047810004240c02783011c301fae8dedd52cc434039ab28e8411e207e082390be41bc83f908f2621a01d5cd5b91a104f88238209e106e103f08238413c4d51310d00eae6ac226c413d1023a209e106f103f8823c413daa2621a01d5cd58450813d1027e20470407fa2c047810004240c02783011c301fcd0a898868075735631107e43f21bb4e68c1c360c0aca2f623ee3744e611d87ec37c5f89d342a26201d5cd5918bd47485e3047b06e1811c607e60dd85e5cd41a4371827d83f54302786047181f98376d868373243486e304fdb07e00008c8604f0c08e303f306f6621a0dcd91a20de3027ec0fe1809e980fd606f61a0dfdcd90

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x8000010008002000002080008001000400c0a02041088800000004002000800000820002000400100302808104222000010000004000080002080008001040400c0a02041088804002000100000008040040002000400100302808104222000000000000000000100100008001000402c0a02041088a00000000000004000000001006000610100b02808104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (190*i)) &&& 1569275433846670190958947355801916604025588861116008628223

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

private def groupPresenceData : ℕ := 0x2b298d81f91c065052000000000ae01dc3200a33

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0xc645d42c0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (6*i)) &&& 63

private def guardPresenceData : ℕ := 0x5000028204000000500200000800100000000a00a0008004002000240000000100000800004010000420003004002000002010010080080400400060000010004000000820200000800000080030000000020010103000001004180010c0048000040600000802002000000800440000200004080000400880008410020000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x4f9b2e4c88f1a24280fdebc76e9cb768cd8af5ab152950992a4468501e3868b93244070d18284870c10080

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (7*i)) &&& 127

private def guardWordData : ℕ := 0x85a81f2391b8d37dbd4f8cd34ed4c6c44e97549683da74aa4d228f53a951a190ba2caddaec94cfe052800b29933d7ecf2775107b1474e71cc9988079cce24b240230d86c2020126b3499bea64067cbe246f498cc1e6f2912664120

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (9*i)) &&& 511

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 511) ||| (unpackChildren k (bits >>> 9) <<< 20)

private def growthGroup0Data : ℕ := 0x2000080280a0000200a02020008028080001400405100008028080200400405040010010140400200a02080008028080020200a02

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (42*i)) &&& 4398046511103

private def growthGroup1Data : ℕ := 0x81c0ab309f164dd4924ed

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x847cb8e2d123b065830f60dfdd3147b9f66e147cc3df21074c3e2f0b90c6df10b8bc3c741174ed2308d8446e2d706b05a2c196b051ac6c6b06606176c849b20b3b2c5ecb0248488d0e44845130b440348d0ba2c351417942764d165ce386f0b64c5cd4116382d6e0b1cd406c1734c446f0b5bc04ab5060c5ccd11250648d112344654064402e50a894048e31a7c0486c1a7d03d0c136b0486d401c439f4118d04e340f750ee2f0ea4445f4967cc38f3122ac64ac89248cdac1689410708924c616d051d058ab0b3945e251795061460b3382ccd243c858f224938528e103c82e2e206d0408e1224451ec123d21e33

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3Data : ℕ := 0x8bce2d38ace2930a0c230393d9ed08301cd553cb6f2b4c50e28cc50f7f4032d08b47b31dbd467073057017ac2c515bdeb00b981eb4d497f24a465ce0a301f308b97910fbd2310f4426e8f3822f08c51110ebc1ef073c39208c81d1

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (14*i)) &&& 16383

private def growthGroup4Data : ℕ := 0x120910800081241802010d8240a20000f803f108000d0f07804200c0f1ea00100c0e0700201140f080000a120f0a0000a12133d050000e0f078042013140a22000031108804201419078001413130780014137239120000f130988800081936040100c1436040100c0100810040b0f0790800120e0908002100b0908002105f0b003000e0807000280d190c810020619258200206190c804100e0e0900801110e0902001110e0881008100c0600c00120109020040b3009042000f120900082060b148010812280b00810108a458021013974b01002138a45002020f8a49802020f8a47002020f

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (44*i)) &&& 17592186044415

private def growthGroup5Data : ℕ := 0x19c68500001a0f00a00040b80ac0808007b2d5e408000e54ae202001d042ba01000f142b10000861294e88000181e12401001a3c52a400003932908010088ad40800404056a0400201e2108a00020f

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (45*i)) &&& 35184372088831

private def growthGroup6Data : ℕ := 0x5b88165200020280f07814201224048f6200243c24120900424036d53a303004014f0783b930000e0c86426910002020100a21200030c84c328808034201408208010c89444ea88080348e19098240108228442681004201e0f0791010140b84824100c030d40a058102210231182443000499a0b0581402063302c16050081a120e84988000d071182824008401d0732843000e058341c804800c1d0532043000e0583422804800cb4592c1002403058395a210804caa5429a00240c0583956210804e4ea7031202012270181e08088481e0126240020d211108424080501c1307882020d070e070430001c5a14160043014090342400c40141a12028011105603d816184004c269d4e084080e08a753821020381c0e070090812058541601208182a0305800a206

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (54*i)) &&& 18014398509481983

private def growthGroup7Data : ℕ := 0x6a2cd66c80000e1a0a34a002210a1bbddc444003a825c29a00240ca040dd6824003e7ca980220020627aa00c8808049f61107280100c9b8d424880102e6c3109220040b7ba7936504003e5e989090802065e8052a4a000363e8f4608802065da49204200835748d43180020d

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (54*i)) &&& 18014398509481983

private def growthGroup8Data : ℕ := 0x11d8eb85c08c08049ba1b6e36d21008682cf20b0a1b0000e5cae16eb600c4226d90783c1e810c04dae1a6b3550a100605e1e1238844300337b48246d08860186e68848da110c031a0d03593960800782c120b0b0202a0d8441a88cc302201e6331184c0811100de00b78508108489a25148a2f04a100f0882c225d0421226520882ca408c2050a40b2903c108489bfc9a0607920221275321d2490600c26c7633f0860b00420261307069c800061047e0f1f05410141b8dc6c19382001e190c85830604403c6832090104a008a0d0641202114011450a85cca2380101ea150b953e70020405c2e0b060c0880a305822a090388012138984a230123024220802c200340819c88a012f8031107a29140245806220f

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (63*i)) &&& 9223372036854775807

private def growthGroup9Data : ℕ := 0x882d4e87342840190e962c816850081a14f10199d0811034e94ce803310200c

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (63*i)) &&& 9223372036854775807

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 341 ≤ i then 7 else
    if i < 228 then
      if i < 28 then
        if i < 11 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-11)) * 8 + 2
      else
        if i < 134 then
          (growthGroup2 (i-28)) * 8 + 3
        else
          if i < 186 then
            (growthGroup3 (i-134)) * 8 + 4
          else
            ((let z := growthGroup4 (i-186); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 286 then
        if i < 242 then
          ((let z := growthGroup5 (i-228); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-242); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 302 then
          ((let z := growthGroup7 (i-286); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 337 then
            ((let z := growthGroup8 (i-302); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-337); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

private def before : ℕ → ℕ → ℕ
  | _,0 => 0
  | m,k+1 => before m k + (if m.testBit k then 1 else 0)

private def programs (i j : ℕ) : ℕ :=
  let group := i/32
  let offset := i%32
  let rows := groupPresence group
  if !rows.testBit offset then 0 else
    let row := firstGuardRow group + before rows offset
    let neighbors := guardPresence row
    if !neighbors.testBit j then 0 else
      guardWord (firstGuard row + before neighbors j)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 7 21 i j k E || localOK 9 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 7 21) db mask 9 21 i (rowActions i) = true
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
private theorem page1 : Segment 128 43 :=
  by decide +kernel

private theorem allRows (i : Fin 171) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 7 21) db mask witness encoded 9 21 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 7 21) db mask witness 9 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append page0 page1) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 9) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 171) (root := 170) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 7 db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthDistance9

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro V _ G _ a b conn lower cap floor ordinary atA atB near independent smaller
  by_cases far : 10 ≤ G.dist a b
  · exact W402.long_mark_distance G conn far cap floor ordinary
  have cases : G.dist a b = 6 ∨ G.dist a b = 7 ∨ G.dist a b = 8 ∨ G.dist a b = 9 := by omega
  rcases cases with eq|eq|eq|eq
  · exact Erdos64BoundedCycles.GrowthDistance6.complete G conn eq cap floor ordinary atA atB near independent smaller
  · exact Erdos64BoundedCycles.GrowthDistance7.complete G conn eq cap floor ordinary atA atB near independent smaller
  · exact Erdos64BoundedCycles.GrowthDistance8.complete G conn eq cap floor ordinary atA atB near independent smaller
  · exact Erdos64BoundedCycles.GrowthDistance9.complete G conn eq cap floor ordinary atA atB near independent smaller
