import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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

/-! The finite certificate for marked vertices at distance 5. -/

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

namespace Erdos64BoundedCycles

open SimpleGraph

/-- A certificate row only needs its Boolean verdict when the graph contains
the marked configuration of that row. In a geometric case excluding a fixed
configuration, its row can therefore serve as an induction boundary. -/
theorem guarded_rows_of_realizable_checks {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    {bound : ℕ} (cap : Fintype.card V ≤ bound) (db : ℕ → SearchRow) (guard : ℕ → ℕ → ℕ → EdgeList → Bool) (total : ℕ)
    (impossible : ∀ i j k E xs, Placement G a b xs k E → guard i j k E = true → False)
    (checked : ∀ i : Fin total, (∃ xs, Placement G a b xs (db i).order (db i).edges) →
      guardedRowValid db guard bound i = true) (none : ¬ Dyadic G) :
    ∀ i < total, ∀ xs, Placement G a b xs (db i).order (db i).edges → False := by
  intro i
  refine Nat.strong_induction_on i ?_
  intro i ih hi xs place
  let r := db i
  have good := checked ⟨i,hi⟩ ⟨xs,place⟩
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

/-- The graph-theoretic case predicate needs only a marked nodup list and its
specified adjacencies. The endpoint bounds depend solely on the finite diagram. -/
theorem diagram_iff_marked_list {V : Type*} {G : SimpleGraph V} {a b : V} {n : ℕ}
    {edges : EdgeList} (bounds : ∀ e ∈ edges, e.1 < n ∧ e.2 < n) :
    (∃ xs, Placement G a b xs n edges) ↔
      ∃ xs : List V, xs.length = n ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
        ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a) := by
  constructor
  · rintro ⟨xs, placed⟩
    exact ⟨xs, placed.size, placed.distinct, placed.pair,
      fun e he => (placed.edges_hold e he).2.2⟩
  · rintro ⟨xs, size, distinct, pair, adj⟩
    exact ⟨xs, size, distinct, pair,
      fun e he => ⟨(bounds e he).1, (bounds e he).2, adj e he⟩⟩

theorem local_search_from_marked_row {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ}
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (within : root < total)
    (realized : ∃ xs, Placement G a b xs (db root).order (db root).edges)
    (verified : ∀ i : Fin total, (∃ xs, Placement G a b xs (db i).order (db i).edges) →
      guardedRowValid db (fun row j k E => localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨ys, ready⟩ := realized
  by_contra none
  apply guarded_rows_of_realizable_checks G floor ordinary cap db _ total _ verified none root within ys ready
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

theorem marked_root_of_distance {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d : ℕ} (connected : G.Connected) (positive : 0 < d) (distance : G.dist a b = d)
    (root : SearchRow) (labels : List ℕ)
    (start : checkedCopy (d+1) (namedPathEdges d) root labels = true) :
    ∃ xs, Placement G a b xs root.order root.edges := by
  obtain ⟨p, _, geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs, placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  exact checkedCopy_sound placed root labels start

theorem marked_order_zero_impossible {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {n : ℕ} {edges : EdgeList} (place : Placement G a b xs n edges) (empty : n = 0) : False := by
  have size : xs.length = 0 := place.size.trans empty
  cases xs with
  | nil => simpa using place.pair
  | cons head tail => simp at size

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles.LocalDistance5Region1

open SimpleGraph

private def blockSizes : ℕ := 0x39343e4655435e4167d2dccc80000aa36347596ad4d12d3411bc62b01f0d93c6f90000359e8a0b1aab56b42d408b53468dc8a49426900002c99d1636191290c224d9ee48b775bed2a64900000000632b433f6f624442d1c08a525b35874e80000000084472b3e481d8ca34d5c21546237667380000000055a392f8592d434847333db52749582d800000000402e56316b322d319a2623381b2126248000027b116b216dca1f4f59cbac7185ae7129514900006beea53212c3b8b54f9dc49da6725934e830900000000522c48213b47c63e84304c285034423780000000033403f3b387c93e5905b8545868e74408000000003b556a8f7cde4b2d60612d4a27268b4680000158cd342f1d25a1c972c9e61a72330f0cc5b900002c8a4b2932123da74b40bfd008f498d56838900004926c9431af269f4601c8bc685b1e0f4703e900000000354e873d8bb6947c50601e377d2f582980000421490e372f4b0fcbe31a846684251649432900000000315b3757557533302e495f6c6f8e1c35800000000942e2833772b3622462b342e3e3b463080000379d4402f21950e2291d8d47267590e0a70e90000298d4a62623624446f5e2f4ba1e1e94c6a37900000000527f62b9a47d4f763382792d2ec87ed2800003b8bd0eba5dcfe10352daac9464508f0684990f05a0ec311b07ac741e0882c334b20ac3620431a00001f0fc9661812f8cabb89af57e96bcbd4949d900000000845f852638451f782422a9bd277f2729800000000312f429881cba858385a2c34384445438000000005388489aa55bb2a6fd842c22217d52228000000004e2431522d3d759c53512c2f25252b8e800000000343e613947348f3a38555b2e36312e338000000003b3d314667de923f33325fb93c3537d68000000000000b8ef6af66a9bac70b5930ccb9e3a7000000005a2b2b29233b37362f3530847581c6968000000005b2c324e74331d512d263b3286ab3434800000000504c5a282c30c32d2b357986cf1c1c64800002b9f0602038a4e1e3b2a2310e35282707a4590000160c05aa45c2ea9f046eaa1aad265a48c2c6900000000a99886a8604c68714a4781ee7a5250e48000000007c81522e5a354e2a244e253b683959368000000003d3a41dd7e7b7a2d725da3fef8f53e3680000440dd245f4a191106d2c9444c2b351119f0590000151e1be3b1fccadd269b4baf9802bb00ae2c900000000000042a15d7a7292266f3b0b769e66c771308f110321ecb70e43e0da173bd7e408935ec39a000059de72eb61d2c074d1491992cf332a2cde86900000000662b3044613a35415e3567e033ad762b800000000efd54c4a493a502a592d3038363d1b34800003b9c0da5d4ca5900965ac2082d1258c8728e900001b0e876c3f2980dacf389c52a6e371760af190000b3208503b30160b24b49980c084389445a45900000000000082b69af8d46e7a74a6a4860be5307000000003d404952745f5e954d8e2b634a50512f80000000046282154623f4b544d502f62a5853e3c800000000405469696a3d4a55386c313e3a415694800000000413db0a93435323b23565f6c7a73283080000000047573d346180d96648433d4c313e3b2780000000054b02d5b2a3444615e322462333a4d548000000005f3d61313d4051509c6139433b4b3a9e8000000009dc77b53356431524875733623373a3080000000049906f5c4f5b234d2e282d346d2a2e478000000003d653433563b243546272c336ddd988080000000089f3806b2e3332555b57b2b7d16ba83a8000000005f83d87d3331373737388964855d5e4e80000490d11e941a8c06840b06f5d4442e96c72379000023d3d8e9b2a0d4c49d2b10c623a1d8d878379000016594ac624c16cbe4c1f90514553b18a24359000031cc66434140b87a3a202cd2293839e898e8900000000744f28254d354ee32bf0c05342241f4e8000018ab6b4354e1e13c9a251547a5d1c17c5a539000000007e89cacee34d545b26573638757fc83880000000086377dda7b3a2a41445d3539445857388000000001f6f54747d37353766423132b5393a988000000002bab4a5b3d23335450b9b2b531493d3680000000000008352f58b67e1ff5fae8ad52bdb5f7000000005a3c2b4b4ea54b3f2f35443693694b708000018954a033c992c462c188d86c24150c09e3a900001d1205e3b2010ca49e86b47776357c08feb290000408d61adf8e93c502d11944e881272597caf918ce1392a916454330bc0b0360bc352486b29868a0000000000006f67d2472add34d9a5f256ccd4287000000003833292338352bd065f65890562f6c468000000006b7f74446a282543efc1b82f4e77698880000462d576c418bfe41002d0e0606b150b56c279000000004455a52c2a45502e58303a353b262b3380000000000004c8d8f4badd933d52d7395ee61517000000001a446a26317d2b26235d8f1c291c1c2a80000300dc603f1d904947145b4da1264f3c8a54890000340e46e5c393f74a462b944bc4d322093c3190000180ec521c130cc982e160b8a4322aa3c7367900000000262824396d232724314a296585532ffb800000000276195392b395b32257dde87352a5e398000036c609a45160acc8b31c8fc648412114f629900000000000058e94ac906d750c4d53ae62dd9a970000000000006739e586ad1fb77ebf0ba5eea544700000eb290238420b51e414036702fc5bb2a944a900003b8e05c2b8551968545ab8a1a7b5b90ca22690000110ac641c159e0fa5a898946c39151294293900007195caa37198b64170421517b191a92086279000000002c702d4f2e441c2b756761edb25a31238000000004048315d665f3948404e56ab7b4d4860800000000af652f8ac64e332b3050284f5035373e80000000047ab44353026314040bff9bc5957377c80fc441003a2dc8d0c83f0ed11625696b9a7a9daaa0000bfca98b0012cd52ed09de146249340d5db379000019900fc4f131b84aeb1b88de7411d120d528900007829e00db4d8c09260499e04a563fa2d6c319000000002c1d77a98f851c81da304f2b24853e29800002aa50ba5c43978b0502d9450aff5238b42be9000000008dab266f6771be599f522551ae5866338000000006d4047376b30423e299b724e22323b328000000000000756ee75d4a59ae52b974ca33dd27700000000000084ede2f93511a844c12b29b5982970000160e068c9f4ceffc4b270ec784a270b170ba900000000351d6cc4536e6e40253b3a272d333632800000000303b44293e4150475f56b27f4d73474c8000000000000934ac3780da02658ddb2b80e99277000000006d373e61a83d424a4d4747243630404380000322f16f0f584d96ad267160a45b3b88cb02290000000000009d630d45ced85262ae2ec6eb952a7000000002a282a7146245a9525304e274c506c73800000000000048c1330eed9cab71011a886ad3237000000003638433882f990f9d5bd375d3964313b80000000000005cb57cfb2ba1365ee15bb78fdc3c7000000000000a0753336c712a772b959f5ccce267000000000000514d89e56a12a54ed55c55d3543c700002c198b983eca9626b37fa250c542d0b4b2999000000003a3b44555344554d613880645e982b2f8000000004c4e8c4e525a8b2b426f68626b4d7f7a800000000bc9d7a2f7a382b37303e4d3230414d6180000000000009f416b6d6fd9bbc98dcf4eb369b97000000003d3734853a52512c2a9473d2eea87141800000000455689a93a422b3733361b6bae4d2c56800000000623329335a557c7b87332e2b3139325880000159c0752a161805e2c151345828130a868f690000140a07830128fe350f1d0e8763a1f8fee4669000000000000478b9427a8a6345bf55b9f13dcb87000000003b29e154518626221d47565242333ce78000000000000e94ac49f78984da4c153446c1448700000000362b323d242a3427223538e6a258463580000000076603641545d7166795391a39dea974e8000000009b81883629292f60602b3cd09b55893f80000000060205c6a6672222e2b282f377a359430800000000394380646b2a558b6980339395313d318000000003b413f3e1f9ebd32242a5e6d61613e348000000002b53595d3231559758393d2b434424378000000000000b366a43a35fdd7853a04ab342d2f700003697c6c6f1a1955a3a2c8ad1e422433a8cb2900000000a1de65903e344048384947263365bb358000000000000648da2760e55bf88af5365efe2a3700000000000050b26df7eddfb8b76193c7abd4347000000007e53463d451c2f3f442f5266507083518000000000000fefa0c18ea5b5fb4a1c3f86998c0700002511c944b2a0904a331990c76c2614b375a695f533bc9b8774a14b8733847d6409e15958688a3a000019a50482212d45269a20890422ab5c5eb86e9000033bcd630365e8ad2984390cf87a6fa95ea2e90000238e45625762020a3e190bda030340a5185d9000000009940354735623037463b6591cd61463b8000000003a697f5c89403c5daee43d7d38347d3d80000000036413f44517eba565934527f202b36268000000004e59352b37347492cf84694463463768800000000b076685164514e686f92697145544f4b8280fe49557835be354b33e86416dbe714b51d46da00000000364e4637614741c9ebed388d5370ac2b8000000006e992c5353592c628395bf9759625c3281cc6518cb7736429e8642704d2601c4291340063a000000009f33bd3f3f244d3c3c2b28323543a475800000000f386f952962534c3ad3e6b4c485952308000000000000c3e5cb46ab9a5e7d062c8c2a98be70000000000006ebcea991893337089cb538cea4a70000000000006ac1dc250e68395cf52a766e2031700002d8fc984b1c914964919914a0571e11c8b9790000d5a121ad8aba716083149187c414029990859000000003bc6c78fd23b4eba413f4889e4532a2d8000000006fd9683896c150362f44c95d3e42932d800006a1e4f07f39254de7e4211944968d259a0a292d0871cc780bca526846a10912885f1545f31847a00009e18518c73c9514263308c7145b3c0d86650908c5c130a0190611609f0bc74aa8561705209431a00001f1796e5a1d0f8b0c48ec729b97402215c7f900001d1687e3b2b3a86436cfa9d46a51b8d4e63e90000000094552c262579443b2b5f443732373b39800004328a451e8d8f46e832c961523c2b0dc6c42900002219c744367400aa5228954a035388b0582b90000150e8865552cb0f64b200f0c2624d90c78a1900000000bc4b5c6829465a767338597d5662273980000795592c54393a470a12da10d23c361988a5890000371009c5758200f6799c0c68a5d128b86c51900002da4caba38f8ac4a512e1dcaa292b1a06030900002f9047c6124930b46c6cd3dfea52ca492e679000000003d202726d17c33808bf622712c29c77b8000000004f6536313d5dd74d558f583b4e2a5e3380000291d4603417974564b2fbfcb0331116c7b1c90000ab97cfa971e188be3c6097c8a311e91184779000000009c713b5a4b4852283c39467457cac75680000000077ce5f575f6b645d50595440343a5eb6800002d164683e2b0cc803b5f0c076371734a56859000000003935c55ca2b04d393434609378502e5d8000000004d39358c5b995f3c524642293e4a6945800000000232166d573594a2f31361c1f2e207591800000000564a2f54724f234d3d2d4d2a823b8d3180000299915b561890c4a312f0dc5037310e04e4590000000000009d77e4d92a4930a2d99bc60713a570000000048442458892f392e3b29393a403e242e800000000322e923329272f573f423f253d5b363e800005bad97cbd26918945a2b97a645356211123890000000042352e3f5952262e3782413633b470d18000000009ab77e84d64234256b56872f2b393d458000000002c6c373e332d38562a36738c3d42494280000000042695a883a9ca09d3381707f38382548800000000375e44343740262a3e371c3e6caf5a968000000005f38373a446a65433a5759b0ad3c3f4e80000768ac60627d39096ae559f10ec453b2a247f9000000002152817d8386344b42505863324b463e80000ff8f0a0251396d1634515d4fc801f0ecdca69000000006d50352e333c34574c2129592f33689880000186484c301a894645d17138ba351816050389000022c6e9c5f4b0e06a341b194fa3a1bd9cf09790000000000008e8382240ae434779922079faa40700003d9287c3c1ca8d84381e0dc8a9b1e8ec9d0e90000948c07a281747c5035160cca23125890582a9000000002e3c2fa3dda92b2b562426342d75544c800000000303f3c277acd7a394f8d7150523fcf47800000000263734283a65303a313e3c3335937173800001e0c84e391e100922d201006243409f15fdd9000028154442e1a0cd18321c92847018c24cb30d9000000004f5231352e2dbe339f4f7755473f422480000000000008729bbf7cfdf45578a14494f2255700000000524393bc803b55ae367e44255e753f7e800000000a0232d48422d39285b5351343e1f2b2e800000000342e596b9d403e4a5b3f383b4f22423f80000000046976b749a2c5c404520235845402e388000000006b355b84636362463c4944373c4d4d4680000000000006556ed8691e09c6cc9fda8ad1abd7000000002b3539573937916f8969745e4d4f4d4480000000000007af9db678d613f46c5c3d94f651e7000000002e3c7662a9a66a3b41353844411c222d8000000006c9c9c515961494f5246484e5b3a6e9e8000096a41fc8940230c486310e8cc43238e8807e900000000893bae5d613851342e28323a3c383cec800000000415c9770a3c6355d3261402b613d48e280000368d480938bcedb64e26949be6135ac89d37900001721afd4f2d09c3d9f65370aceb1f9ccac7190000238c4905e2610c98d25f60502c7778dc7c3b9000000003b2330696fc5873a6481455138453f5e800000000413a414a473f7d43853c3e4f223d506a80000000000008ea1a2b468552d70e5ab1787102f700000000455020254336a072592e512a492f2d4780000000035302cef7b4e4c2d4e2e2c2935333ffa8000000000000859ddba3eeb5cb413aab264c122e700000000000060f8e2248ad0b0d96d8ab7306145700000000334455561e171b5da397542d4830232f80000000025292b251e2a30543b452e776b498bf2800000000d22f6e3528233633242e3b3a3628373b80000000047461d26303882854440484448532238800002e19cd2966f24cacbe50c19182b109f112b2900000000636234277b3148865f357d2b7e235450800000000447d8132423a404b8f729c5e373139318000000004c242e39341d3233aed06c7041398aab8000000008aba3226785f4f262e39412327315e2d800000000000048a971d5d3a72d60f91b2569dc7e7000000008aa0445d44314350602b7c569e8d3a238000000000000609254d487122770d4da048d9fbc7000000003e51a84d2b422e2c40372b252a42913680000000000007ed5e244492a7464f9138794bac77000035048609849480da94279fc485212a1ca04e9000000003e225a9651312b2835743f3d494b1d2280000000000005b0b2b87c71741a329d266d5132d700000000333a8544b556bd94db47b3536a464b5e80000000000003a92345a8bef1da5a1daf548d76b700000000000060b5ac55aedcb1c17754786a9e4170000000000008af89214cca9b960cdf326b38f2a7000000002d3b3823282c3e948c34a34b483751748000000005c525c88436982665a32231f2f26314c80000000000006badaaf60f283ab509ebb7e894b770000000000009d5ef1826757ece8d96ac66b5ba070000000033361d344e3d2c2e253260643d416ee08000000005eb586829d6c95fb502b244f25b75838827e4d1f4ec2f0305ec8434c5a27e29178c817434a0000000020292b57544b2422989a787a4e4f3f84800001d8c0c29d170d058222e2598c3b1c4545a2c90bc1e0d870314c11645429a7c0d87516c2f0b457a00000000373138362234393868b9ad535770b6cd8000000000000ad45da360c1d2a99429bc68b51b370000000000005eba73248a9a418099ab1c2c9d467000000007c434b504d4d7157b6aedf6ba0a14851800000000334d46312f74893947a7debd45765023800000000000082e1b4070953bcc8d5ad76d630b770000000000007111fd899c6040c5059c1aad9dbf700000000875d50143084445a5220365c52213a3d800008a4b46a502e890a0262e1bcba352808080989000000000000a70d5ba7cd61b73a651ced0ce2b0700000000765450484e873b2457584349273c5c42800000000383f52515c5c50364d6c54547c9934518130451ec1f0bc480a82e0c84d2d05cc903b0c88ca0000000000007b0156565f124656711b6a0a79287000000007394244138322c692b2967cb9794373f8000000005a535c3533b15641632f371f2b343736800000000000042a16bb75a1c7c99268cefd2f245700000000000048c17af8f56bc9496699d50b5db37000000001b2425366132394b4c542f50345f7aaa80000000000006ced9bb5b11e2e69051d2731e42d700000000000055720bf82f9f357d42df39f4ef2670000000013213b442f4532ca25323b212538421c800000000222337383d32364fab7c5b9fb4b958808000009281b84d291489e2b1c35e50a23d8bc462a9000000003253301d283a5e35823d3029449366a980000000000006779a3c54c1d4056c9b4588fea6d7000000000000ed79a3a50f9ca562f9aa058a60e37000000000000bf9901f307a252d6d55ba3ca596a7000000008848302e362236333d28353a5e51481d800000000000042ed2cfa2cd3b566a56b3707532a7000000003351342f363c417e5c9a62a47e606a5880000201148a4b2812874462392496222e919511c900000000e439a87aa92e3e503854353a6a299137800000000000083069d1368a466a50283d8c918b2700000000000078998376ef6851a8c20ccaa8d8c37000000006d707a7a7a2759666eda87d257281257800000000a82420253540306925263524342c724780000000000009cad9b08b537bdab1dedf4ac21a97000000001c2c50522b26373428313782293c6e638000000003f443ad8f1ab68865d48463b44434748800000000538e5b782d5c4e2c392e3f38352e3b54800000000000076e59cd7d0df2b90a9ab16e91cb670000000000004685630688d9447c7dd5f89be5cd70000000041504d4347535437215d5987222131268000000005f63322f551d25295b326cae79d8a7a3800000000395faa8329832747513f5e50523b253680000000035a429316b3c381d28685e8a23383b398000000000000f0b3150ad33fdc84a17b5c35a0677000000001c22222a5353292c313a4fb4da4149508000000005354444d2f393c413b3f2324343ea21e80000000029373a66542b3f414e535ba699d5d3f78000000000000f56e5c449c175756f4f295f02bef70000000059793a1c283c3241232c499a5f3d40318000000002f9d603a422745402a2f3a383d32323c80000000000004f51b3bc921bc98e95138773269e700000000181e31865751472f2c1d342c30202c31800000000000044a19af78b1f4c8f2133f8555cfa70000000086445d6a66453a263922253e4e221e2280000000000004ae5a235ad20d98111eb5872e022700000000000048d1c3782f9ea248f6dbf74f9eb4700000000403c31596b3f664d3e535c9456614149800000000395f953c482834374a6d42493a292c3780000000034202c323f413e481c7c313be8614156800000000a7787f6c7d7866707d795dc3cb76e5a580000c84e112dd2da4cf62e8d39a5052160c8545992548c168a0314b81b8e439a961e89f260690fd07a0000000095813d6b5f5150332838312a5756573d8000000003cc12c3c363ade6afb5c979861346b7f80000000074456a262d43f1324f5b5573668a8eb98000000005dab865a38314e492e3e40306b2a2d2780000000055384f63b95e38463a583a4d4c2d3a3f800000000000062715649cb12a5bcf532b58c5c46700000000254f6a2730782d26235d8b2331252330800003b14096532a95cba6138af56309449685a2c90000289a100d31da75aa2c1d8a876dfc7144ce5f90000000069576b8fa8313c47382b2d324c2c2b2d8000000004a2965814d30f3275d92392c3b57334b80000000032558b39bf2ea5362f40772b352f3a1a8000000006eca702a234e2e43f42d261d2b64b23980000000040328424457d292b40292c491b2e4f618000000000000689d73170cd4acb1aeac37eea14770000000050583f75733c43495733e29148933e7880000169b18b6d74281cd029698cbe725cce0728390000170b858b674434f6b7219404a2215894382b900000000787d5b4d25363929499e94fe6c61318e800000000715a5520699c352f312d334743262e6c80000000000005b397c53b26dd44cf9b9c57d73e1700000000675267463641474e56ab7b4d4960af658000000002f84c04e332c2150284b4c35373e349f80000000044353026314043b9f3ba5a58387d404580000208ed628b1990078f8b828d06dc762e8f24c9000000005f567fa340442b3731361b75b8575926800000000703335365b5a81808c332d2b3139315780000159c07529159805e2b15134582f128a468f690000138a07c31120fe350f1d0e876391f0f9a65090000000047527eba5b2f4131373f303c361c2b318000000006158403a46404348c53743fcacd97f4680000000033543c5234554f57993643363641232e800000000638733a6365f673d3b303a438498d5708000000009f5947583e462c383b432126323d3a868000000002d363d8873af5af0bb78a55b85466ea48000000009350565c655f3a323d3a383e3e3c3255800000000975c393d2b4445162a343735363b4163800000000574850394d504849215b268144941c7280000000000005c6d5a4e0b194192a5a36710243b7000000000000a945fc8a74e9347cf1f4a851a75470000000065555d61c2876a396e4e5b5634382f39800000000644943242c2455ae6e22242f3846385d800000000323e2a336da64341605840312a3e44538000000006d5d3b2a3224392b3a286a61873b3422800001d9008c44100ac78423290ca0251b20d154c900000000e889e4605aba92c56b6863a320356431800000000262429378cc5a1728f3f2c3330292e3480000419aa14aa3e25d2c37090bcbe67391245052900000000262f7c5d3040215c3f1d222f6525769e80000000082675e638a6f735b5a6f7429923a6e9a80000901f9de79429f0a677298b0b2371d8b8847e9000000008d3ba6546033512b2427373f423d41ec800000000b0368c5e584e2b2162367e302224354e800000000413740e739528563342eb92a5024563380000000052343e414b8943283626834045374643800000000f62ebdc33a3a46512b364247b335579b800001409d3829178e86cbbbfa058eee1b0f4743b900000000191f4b5ab273284a745c565b24342d48800000000000058915b86aa74b3e4a1c325b6327e70000000000009aa1a2c468552d70e582f687102f7000000002436313e5c5ed1997a4d764b707aa3738000000004c2d4e2e372936333f2d2d4835302d8d8000000003f48fe254a22232954866437676c4d4a800000000000068a9b35848942c5e6d566a6a93337000000003b3c40263146452f282c72b7ad3f5a41800000000000085321489109e4897b6b5e497a32b7000000006cd6d22e6e3427233633232d3b3a36278000000000000913ad582670ca6dfd19ae6ac9dbd700000d0d47a482791d5c812b26d65558944d248c900000f3e25ea53f934422918a71ac4e2a1449c2a900000000371d2838ae73592f28439265a8335f34800000000000078aaebf84ad9368b11dd0d3daf35700000000000076a9cb54ae1bb642b14c1c6d9ee37000000002d672432333e9725454655389a302c2f800000000000058c102968d1a238ce5b3d8d8a4387000000006921181e869f3b2c282a4a2e34433330800000000000078aae7d82a5cb73c7962eb0b20c970000000000008e4cc133cc28aea515c4d6ed122c7000000002d242e3430374e656b78969d9e4d57658000000000000c0a58a9695db43534e6b356f213970000000000006886b3b82e91adbff7d368af64bc7000000000000df9a4559c689a352b18b662d563c700000000372a39473a3c2529384e6d66bf4b4f4d8000000000000a4ca3526882c726aad1a14cae850700001792c92251e9349c6928928ba321c9ae72da9000088a6606663c978ba3d1aa186a57710c0623c9000000002f602e8b46659b3f553f744b374768488000000006248496eb92f2a2b3e5d39451c4d474f80000000090355d2b3d5d37341c221c33a873578a800000000614d4c465368525c52816252565256638000000005d4b9d9272b58af77f724a48635b5c48800000000241c4c46274022234d241d2b778362418000020894b25e268ac94a17e611c0ca35985b0c590000000061827331212c3662541d2b70602b24bd8000000005f933f7d85302f3a1d86bd4b314b59258000000004f5c4b504f7c635170582f6e5c92806c8000000007c312a60812e2b4e3f39223c301c494c8000000005da6364b3e462b4a473b73353c2e3741800001f08c5035210d456301ba0630f188aaccecb9000000009c40605d466c7976d25efe593a37435380000000000005ae1b3eab49c4746b217b751d5307000000005c7c383e4c30488c84755942575412268000000006252a7507535262a505d593a85393d3180000000000006ec9dbb847a72bc8959396afe2257000000000000dba8e20497193384b2d40958aac77000046964d6752897ce879128e1104e1720dbb4e9000061a5990a98a9609a742a92c462f27128341d9000000003740b4732d65642c38775d495f3b5e1f80000000065935ba2395a383f57372a7c592f3c4680000000034454c52455031454f5a52734b5054878000000009880a37a56255150293640272d3d35258000000002e44873b343645333744452127293835800000000202c2a313647693c4d2a394768a2d76f8000000002b46311d2b3b242c2a603f4939bc28358000000000000b195ed73a897e2c334e39a4c7bde70000000000008d4ed357d0a7b6892a86f9f58e2e7000000006a3f9a65683e5d3e613432562f2c3c498000000000000a3095bd6b095d1aec98b17b1cda0700000000000048cfca354e214bcb2a3d08142b57700001217c946166bf6acfa508c45c321a950ae619000000005b20578986363a3b21952f2b1d2324a280000000069504f525ca1383856397736331d2926800000000693d3c4c4943653940222f4b82bbf0a3800000000000062c1b44670143c8b3163e766932a7000000000000bb6ce62a4ddda565e2de09ad20457000000006540404b4f718a557d565250563046458000000004a6f493b3a4647228c3f61313c272d3d8000000000000db72bd9d9a57b6a1062d7b844b1370000000026283145883c35374733363b37292f4480000551f5006131b24aec180afe32bac2bb9e0b49

private def blockOffsets : ℕ := 0xacacbac5c2ab9c3ab02aaa7b5aa17ca9c24a9630a929fa8265a75bea712ca6a96a64e5a5d95a54f5a4e15a484ba4117a3c40a3867a32a8a2c57a24e4a1cb8a14b5a0a32a04ee9ff729f87c9f40a9efdc9e9dc9e6189e10a9dc959d7619d0e69c6449be509b9ca9b1c49aaaa99def999df98ee29840e97e9d979969718d967f89614695d11957b0952bb94d97948619434d93e9a93977933ff92f7e92a5d922d591ce2914ad90e45906e08fe4d8f8898f1808ea238e4b58df748d9b58d5298d00b8cb318c0f48b8d78af008ab0f8a57689e8d8961c8920f88e1188a6e881b387a1d87538870a786b63865a38625785e638545784b678460383db88385d8330282dd282789818f380bc9804437fbe67f6387ecf47e6327e1a77dd7b7da067d03d7cbc37c69c7c2ff7be637b5297b11d7ac927a95d7a24179ead79bf5798e378e27789137831177def779137729276d7b768dd763b275d2a758cc7537074f0c74aa97436873d5e738c47330c72e1a729bc724ad71d59717757140d7103770b557073e6fe876eb8f6e2e36d7006d0a66cb2d6c4db6bffd6ba3d6b3e56a3a569cbb69644688486833c67c01677bf6745b670fc66b3b660a065955652b76495b63faa6374162f73624e061d7f619456113060b74604e75ff445f6eb5ef8f5e87a5e02b5d9d65d47d5ce915c73e5c1225badd5b4a45ae8f5a9805a4c65a01659a98596e25931458f28586de581a357b825771e570fe56c50566e255ced557a654f1354aa8545b153d6e5397b5333f52e3152903522f351ea75186a5119850c9f5086a5021b4fe2a4f9a04f4b74efae4ebae4e65d4e2c74ddf34d7dd4d0214cad64c4714bb004b0e14a8f04a36f49ebc49bd5497824924e48e7848b08486b4481f447e05479c14714446c29466e14614b45cb54595a453a2450af44c6a44874441ef43dd243a254331242f3e42b3d428054232a41e6441a95416f54126f40b613fe753f9413f38f3eb8e3e5863e1db3de5c3d7183d1053cd0b3c89f3c4173bdb53ba163b5443aff13a84b3a47439ee239a75395c83922a38da338a0a38590381ff37bf1375283706336c72368af364f73612035e0f3585b352c834cce348d1344f633e3c33a60336463325832bfd32776323f63204831c0a315e5310e030c6a3076b302c42feb42f7db2f37a2ef3c2eb402e7702e40f2e0332dc292d8932d50a2cfe52cb992c6fd2be472b4272a8612a37429c52295cd2912028c41288db2850427e12276092716126c0d267312619f25d98259c12539c248532427d23c1e2379a2337722d7f228b2222dd219a12145f20f9220a6520494200371f96e1f51a1eed51ea621e2be1de0b1d9f91d51a1d19c1cd181c7731c3161be8a1ba5c1b4e21acff1a8091a14c19ce61963b18f32189f41852317fcf17b67174f416de9169271650f1623015bbb157fd152bc14f8b14abf1463a1418113da8134d412dc6128991243c120af11c5b118dd114ed1113010e071087d104b8100740fcda0f8360f4670ee5d0e7130e1c50dd0f0d8340d2a30cb3f0c76b0be580b9740b4030adff0a9e90a56009e21097590937308e5e0894d085c40817c07a0a0735106e25068e8063e205f0705b53056430526a04dee049850449f0410703ca2034e70304502ba30259f0224d01dc30186e0141e00fa800bf600000

private def blockData : ℕ := 0x6a1f217c5c6000350fcbe3e30003513a272178a6000d45e89f17e272dc003717e2762d4001785e3001a42f44e89e85ef003485f8bd17eecc002b0bd600d217e2f45ec2f58068c7c0055fb0014b3d000a8980d0000e31d000400072fc800242c90072fc800200039676000530352d220084d7000a1612010f560010001cb39000335c00beac00a18354a015cf600046d6006d60148b0050000e319000464400a94c34000115180173d80011b4801000046d20040001122400400038c5c0014b4440112240040000898f000a637538512d044013c2015415d1600046ce0070816300008a8400a233400004d18cb00004ca051925b8880277c0319600009a602e93000236500319600009df00c6485e09009a60328000453e005d3e454e400004c6044b411004ee80400004d10174580011b1801000013ba0142c04804d1018c000229d00338421742144b411004ed804f055b02a16024026780c6000114d8018aa29b19600009f8246496e22009d900c65800026680a32c00013b2018c90bc120133406500008a6400c23aa6b9e0c000ace951966400027a0a2278d50133a465e0000ac93a46485f82402b33a465e0000a909d338aeaa0679e0c000ace8d6640002720c4e5aea819d09d232f00005512e271455d5053cff296f50039e7830002b3a42c01201521096640002660bcec92a819d1523ce2a64aa0a75db92cd3500399d23242fc1201592748cbc00015943658aeaa0a740ac654e0001361779d11c95414ec654e0001321e5f86276a20011dbd0000084b1000aced2189da8800476da19da4313b410780c766c6a904194474acdffe3961e0004cb690c6a7802023a46496e22009bb00c65800026f02e93000234100319600009bb00c6485e09009bc0ca000113d8018cd514d54000009b40ba2c0008cfc0090b0120136818c000227900315455248c92dc440136e018cb00004d605d26000467a00632c000136e018c90bc12013581940002277003126a9ba1539745446a48858048052400002942000014b0691e8196458da2a32c000135e011bd4b444011154004d4826bb4dda5a220088a60026aa2d7d2f09c000027e0a1600900ac82db1aa5906511d2837ff8e2df0004000396ec0016354b20ca23a506fff1cafd000242c24021dbc00332cc2a644ec36ad822274216012014c4d5ef8ad01de1df361600900a88211587edf013a8cb00004d08046d502c87be6a324b711004cf8046c00000a485b9c77c04e8366047bcbc25b30538f7978ce842c0240288953dd1508ca685f848052508ca7e0001493bfba6e81ed81353c4d0000e5a30005521612010eae00149a101379684001d21612010eaa00138435984e254820ca23b566fff1cae100020001cb3e000b1aa4106511d2b37ff8e570800128404fc4e9c2c20a46496e220098d00a32c000131a012263267024d0000132810000137c048c92dc4401316014658000262c0322a632670253181d12d0440131201745800118780100001312018c000224900305a326706674c000056744b4044015a112d2f29cb5b3813a545080004d9014c530db3833b0742000135c06097e18f10a79adc31e214d284d024968e91c19a308025a3a595a531925b888027d80801685a3b4306698b9e0c000ace80968ef0419d8d63252d1dfc8e29d8c68b067a271c0e7400004e863242f04804c70112d044013cc04000027980a08c335b39217824026c2a92d0110056754c80004c501a4124430133921782402642132000130c062d6d10c0ccc80004c1017c57443033a026400027f02fba288606719c3dd1443053a2324b711004e701465800027380942a334e786000531d418a446e78600051100000a223400002820a1185ea06000524170ef39ba04b4a8e62a98b4ca98f15fccdcdb66db6da57e20409df98fc4e9800009ae02d99b60001088e0016a179cd696822009aa02d99b69691004222800528d973809d73c300029434a0f7c56951d40c000a309abbc3be6f0413e0273a8180014c5b78fdbe0276f40000210ec00282ecaf809db0ccbb2de5e33a8cb00004c701361b369277cd46496e220098a026c36696da6f809d39e300026c2ca020699a6a3273d0bd92013218c90bc120132102451053032d2ae7830002a89d3180013c453328a20a60a6748c90bf0480566748c9cf42fd920159464ea217b24026889fb86310cc00e7a630002723646d88660073a0102583824dd403b16b825838a5444d0649770ac0e073984b48a5b8560700474032e0960e19666236ab825838a7425a088026d02e8b00022b3002d0b1800047b40188629a038a8862b42bab52b1150b7619bcf06000564c6430ea83013accaeb53409d6d5aacaae935e09c6575abb786739e0c000acb2ba4d38e19cf4e575a8d04ec00002760b6db36693a7ca9a19d6342ba0cfc271a3a4d7fe33a0cab65e57aece786000525b9e1800142173c30002942e632174198eb34ad6c93535b8db3116b213413a02472b099451dba0c6757e56b325b3f6e18c3c538fd8e67be031da4142160240260a00ba2c0008a1c008280b180004704018cd0000139c055345885749800114280194000237e00a234e50100000a48000014b04000028f02e930002283002858048051e06500008de803484217400004e3010d0ae930002281002858048051a06500008dd80314c56a16012014581000013fa0155cf06000571d694859200e50900044551400021af4002b1a62d12050b012013f601360000e50700050b004805784858480435d8005064e99b438142c04804fc80442c012015210000e505000442c24021ae400283a204dc00002850285809009f700b42c012015c40003940c00142c01201561d21612010d6e001798b476e42c04804fa805ea1600900aa242c0120152121612010d6a00122c1df89d8db694a11df99a78285809009f100eb9e0c000ac8000727e800285802402a8b12a5906511da837ff8e51f800121612010d6200181a52d6d34142c04804f78058000727d800285802402b2c4a964194476a0dffe3947a000485848043578004e977684d2c142c04804f6805ae7830002b2c6a964194474a0dffe388740010000e4f900058d52c83288e941bffc728ec00090b090086ad000ccbcacec2c02402920800009eb00b6c6a964194474a0dffe3947200050b2401c9ee000800021aac002348f191347050b012013d20100000e4f500054b189063531ca37000285848043548005244483ba0000265808515d2600044d20050b00900a28328000468c0189a2a748c92df110056750b00900a18348c9286af8ac02860aae7830002a424b3a46496f88802b4242c900727880034a2280004352800563345a08348c92de2200a08285802402b2d8000393bc00142c0120156121612010d4600141999a6c2c024029c348c9286af8ac029c2e7830002a8aa6a16480393b400100004350800465813760c000119b00598b027e27600001461a46496f11005184c000393a40017a42c24021a74002f30a8edd83000044ba005905077e2740000298d2324b78880298b60000e4e500058d52c83288e941bffc7289c00090b09008699000c0b9aced11a46496f1100511360001c9c6000b1aa5906511d2837ff8e512800121612010d2e00127f30c89a4d2324b788802920000393840012963120c6a63944600050b09008695000c0859077400004ee05c52324a1abc56013a601749800112a80194000231e00c4915a1565e518aa08000514144c916945040002860cd9926ea6a820001410666c9376324a1abc560139601004243120276024b7392066896a22009ac0b522ca8dd804b1cd009d01410000a6303498de09a9804d0400029304478dd6355896954542d3158c0000292ce78600053173c300028c2e78600050c14345a66eb1b09588ab8f7b58d8e7860005316e78600053854546bc13ac661142a6b58600000a30a0e143413a15104a4b58c0000292c220a242413acd8d234a4825b36c1a047469490ceb192b08a4cfdaa62d107267e13b3d60481c286fe33b3618075e54dfca75b6302446bff096d8c328235ff84ef8a020a8580900981008081502e49a69cf0c000a22ab949900009e82880632c9032e786000524000029200000a5090b00900a50a640002760d2018cb240ce8ca42c024028c29900009c83008ae9648294dc168cd56b9c12f56900399dc0800008cd400b19043825eaf278008e8cf1c12f56f3200467302000011988016086704bd5e55c8031d39e180014616513200013e1804b5cb2414b43575030002842110705775a400e74809415dd690004760219c5b99801cf50300029239eb9aca60a740000260c02db18691c5653032c000026502c00008c8c008641111c5653053a39e300027c3ca00008c8400a8a0899a39e300027420000274200008c7c008000099822160240266089c4542c01201596aa24bc4dd8d09570644eb9e0c000acaacca595f0444e274c000056598ed086f8226735941741133a3510b012013c4944a68cc47d45acc3af88827418d52c83288e941bffc70cd80024a4cca68d8000013c41a99b5b355bd4cc270182dce3598ce8d9b6354b20ca23a506fff1c326000901868e9ac016642444b03319afcc84899d1cf180013e1e50000223200c8a385470b34d3473c60004e8400004e84000088b802000026e090b01201370400004ca05e314d01298c0b9e0c000ace885802402b8b5096314d0330b00480565a196314d3f29da160240279026c31c4a18ad028c9ce8000027c200003917c0012963120c6a63934200050b09008613000cd4b18a5802a67420000391740011276315600139d065216024026c322f17f34093454cc518bf9a0ca324b588802926635e317f3429d00001330433118bfcf28a599420001310518da53ca19d36128838a69b2324b711004f11e10e6b9e0c000ace800011fa01000009b0db610e04edb18621b5b0a3833a18d52c83288e941bffc7262c000b0ad59d346c6c6a964194474a0dffe3931200050b090085fb00097d68c8973a418d52c83288e941bfff91ea019d20c6a964194474a0dfffc8dd802d800022db002091ad91568ca9d39e300026424a858090098821143e4a6a3273d2ddc4013c6324b711004f18c9286af15804f851925b888027c22dfe5ad73c18001596e98c0009a2ca5b6f7209e3273d2ddc40139373c60004e59c25dee433a464943578ac026428c92dc440132112f92d34331d775e4825b000013e136e324b711004d13000013475ac63baf243386018eebc70153a85809009b09b1b21612010bce001813eb3a6a160240264255b1b21612010bca001399f1912d8000029249733e3267400946be326549c18d52c83288e941bfff91b6011b00004582004a4e0c6a964194474a0dfffc8f8e00248fee708c6fc3218ec6496e22009e834ae2800022bf00203a098669b1925b88802760800009b0800009a82e78c0009a8200008af400809192180969b000013211aada58c90c0ceda34ae8a4860a6574a9d8e01cec2cb1924b914e9b00004566004109dcb024d0d953464ee5832d8c2fd7193b9614e8018c9dc31c296c616c64dc338073a602230e76864d336cc264ee214cd01cb8c92d3110055e804c003093b885334018efc2ae0a720a2e33400004fa0400004d501000004f701485234e980000ace8254b4440114f80191410a000082e9000973cc075573c18001544000114e801a5050f48b800009e202d8000229b002ca077459b800009de02c4a03f7b5b3b404e7830002b3ba9946bcba0d0af6edb01909d86f09a48273c1800159d0000e3fb00041b32ecc08a09966d9d30000159d1b0aae094add841c13284ec000028209b000071f98002104913284d384e7830002b3ad4404bac4a964194476a0dffe3844c001032c0b76c19a0552c084c293947e00015ca010009efb4c7556354b20ca23a506fff1c21a000800071f48002c6a964194474a0dffe39256000471b2b4475cf060005640001c7ce000856aceed98000227b002c6a964194474a0dffe384240010821eb3ba00001368136255288ad7922a6b026f4000014c40000146100000a70b86989013b6801a6f4b066548a90312cdcd4c88d0080305dea66e67400004ca04d8d0439aa4000098c082b869810e0ce800004c204d9a3813582b86987020ce86c3127b904b6a400009d8215c9127b90ce8d85a5200d334d0d400004156800480d335cf06000567416fc8298099d40b0000225f002d840db7414c0ce981dc1440212d828e0a20109d004092480934361ab7229824920a5bd000000a22c146614a400e760000894c00818519853d2c004746000089440080e519852f320394e919250d5f8ac02b3808d836ca0a5e64073a162919ac5495822b5aec73c3000292000014c58e7860005385ad8c85d62ac35e1a2a92c28d0d3758ab312b5de5639e18001496673c3000298b552dedd6663a777b5b636233476f04eb0a92395800000a4b1ae51476eb199c4f1dac66c3d5938e09d1b336fb245346ccdb987a49012f599b57c7a490339b66d8f3e3d2caf14ee428101669a6b287152d11004452004e1510a16a4000050874e7830002b8ea1703c2e881e3c6e3608b0cf009a4000052462048f1baab9e180014212501e915b3a8180014c4e82000149975ba4dd1b1dba2cd6db6d84d9ba2c09d6c378a12ea2d66c3320c6b8882746f50000e37d0004cbca825e56b60000144400038dec0010000050840000294258cbdb9b1b114b175e13a3600038ddc001081af6a938b12a4106511dab37fff23ac0348458952083288ed59bfff91d6016c02f80ef09d0d800071b9800215fff58d83438c5ff89844600015a404c006fdf5ad5b0102573c1800159d045805bb61d48b1aa4106511d2b37fff2382800b12a5906511da837ff8e08d0005d4891aa4306511d2b37fff23fe00a47ffc58119d007f816b64293947e000157c040516fc08ce8d800038d8c0016354b20ca23a506fff1c8a5000240d956b60000e36100058d52c83288e941bffc7228c00085c9677600008fa802091142ad1933a00aa8a686c355e4535404b66800001445a1453540ce00c28a66870a74361514db7219636319c67ec295df90063ae7b000231c031c0a0000e07500044c34b0521053a2c0008c5009318d0000244808000049f013a2c0008c300a5a110049f014668000121c044b4088028a0a16012014481515215f73c1800159d52000090a02a8ca893a17442c012015925906646ca6c0000ace842c012015a1004931be8c9392bbb02670000493012696c440124c0504c7780994d8000159d085802402b8b50320c6e843b23bb02719d9571ec19858048051c100001c672000a963120c6a6390f6000492b641dd94f0000288aa0000489010ca084062a53c0000a480000524000090e02000002842216012014212880c5d0000242809a885804805311248335a08724483027000005285b42c02402926c48697c9060ce8e786000531d431aa5906511d2837ff8e051000453d9b5cf0600056746254820ca23b566fff1c86d00021161ecc27618952083288ed59bffc721ac000a1648038ca40016354b20ca23a506fff1c09a0008f259ab398ceb60c4a904194476acdffe390d20004c6a964194474a0dffe3812c0011e79573096db0024e55cc67653c0000a082228b1400454a6c0000ace85400038c84001d4000029209240c04da8000051c11763810278c740010000051411061acc26536000056740000718d800200000a18243013f13a15026f63813f338caef63813f53238136014e71c09fa9d06354f9ef20812c6e786000524e57fde41067418ce9ef3c8e196870fbcf238a70000e30b00058990baca271c0e74052062598d4c7212c00081b8937129d20a40c4b3735323e80ca905206259b9a991f406348290312cdcd4c8fa02fa414818966e6a647d017520a40c4b3735323e80d209521a312cdde9903ce001a406850966cd4c84bb000d20a40c4b366a640f3800548189663531c84900022b96393f171ce80ec451a009d88a68025792c4d4e54e00005686536000056840000298842c0120159684a4b1027400000e2fd0004a58c4831a98e41f80014d4a4af00998d5c95e0153aa8026fc9c409524052728c3e00028cb6000e9ff27106740607d271065a11ce08d94c401ce6efb846ca620011d07458001194050ac51a35000023180d8bf0a42ab14d000002689cf60004610173c60004e4173c60004fa05cf42c64804e412347566a72000045f0100001370400004f6050b01201370535deacdd028b90a85809009a82577bda681cf180013305cf180013b8173d0b192013304a3bbbc12d2ae7a1632402620a1602402620ea2542c90071718003ca0001092e00148ce3bbbc330b00480565b42c0120154400038b84001d449cf7afdde29e7a163240274285809009d08a800010926001338ea51bc53cf42c64804d850b01201361d128ce3bb05694e9518952c83288ed41bffc7207400090b2401c5b6000b1aa5906511d2837ff8e40e8001d40002123c002338eeef7ea61600900ac8c4a904194476acdffe39036000400038b6400108e7afb3c7c73b36663a71c4a2f1f1cf16a800252c62418d4c7205c000a0a71ddda02a74329cf60004490173c60004ca0486de5340000099080000263025de54f139ec00088a02e78c0009840e954b7b74b485c609d81992a265c619d039e3000276092ae6b33337ec00001347442c900716280022451859c81ea5add0a55c6534000026c2e78c000988200002620ea664902891825a00002642e78c0009f0800009f0800005113312e0a24619b837c28c53a39e300026c2000026c2cc40a26778cae0a267794e81991fc6d34002e53f186589e3f13f186743296290d0864824d000002642000009c8285809009c82684324129e200008840a1600900ace96b210c90ced8000026a0b0000e2a900074858480422e8005075908608e29db342c04804cc1621648038a9c0011c35908638129d008a85809009882a0e4b4d3536656f0725aa23a6c00001421754064827398c6064867436aea40c904a50b04b6c1a40e75b36636593c0c904b66cc6c83bcf032433a36cd8902b619219346d9b680b40bf92a4011636b312429da32b08e28505a05fc952018e88505a05fc972f028ed9b342c90071468002671282d02c9725cbc0e3ab40a4202800077af000a5a220089080289c01530df851d052300008ab00a631a00004ba04000024d8092d088024d80a300008a900c66800004b604aa5a04401408100004538069421487d2c81000005252d02200a78200008a500800005184000029e0a160120146151fd12d02200a68225d150b00900a109868ad055f03c34d80cb0d02619d46813a00001278132a5a044014504a29c38aa400012681d1544950736092c1c09a4000124816cb3d87026793d8706740a8124287354909681100524a0850e6e8004565684b6d9a127e1595a33b6c696888023f402348fe15deed29d0000095826500004438050b00900a70f29c18ad2900004a4154224c819ba21600900aca415c0c09d02493c0c09d8608e781833a0042419afe0848604e8940a0409ad825a22008eb00e80001026a001254041027405fd40fe04a76c07f501e840439d6c000090c0802e5624104196c013b5890410a7408c00023680c3114692818a21988a6800009e200000262090b012013104d0d89a9a3a04bca1b1026726679676f106743290b0120136131f6269a25a044014442a3c6fe204b9ae37dd04e9d06c51969e20cb30cc65a78853a618f88fa5a69501890ea412a4b0c77c90ea433a00714be39509d2a452f8e54274e823000089e030ac51a245000022680ac2e4290eac534000009b82000044b01000013481000013b8142c04804d204f2d59ad000022e1800a1600900a9834a6284a5ab027556625a52c79b0ce6596984f3629d1a5adf3cd8a61600900acb4252c5cbcd81cedb6d8c6a964194474a0dffe38ebe0004712a2cbc0864e745410d29664226718d2cb2b21153b01a5b5d6422a7000004d41014b189063531c757000285848041e48006658a90089d062842a1602402660b0d14d094ce95ff48d35a000014c4cc000028c2f5d23409f58ac19c68338ceb0677622a741c3946812942c3ea5d68073a03b278d0258df15b27a59c53a094e538714d031b646f0e6b58dc577870270180001075e00148d63ce1c19d018490a1cd359b604e6428e04b36c628cc851c09d094968880222402cc40c53400f8ca0cd6811cca0c09e2d2e5060ce80ae64b4d1ab19fb3724825ac057af372486719e165cdc9229d061eb724865fd63ac6fa9039d038288c2450d0000088a0242c120111404c182f920c8d12d04401348124294610c3f480726d28216012014f05e2874610c3f48008a9000014614b4044015474aa1600900aca711e8c2187e90031a4000050852d01100565a86c7a30861fa401474000026102a80494537c0ce2514db0614e6e4a29de5e53a0968110050844a9cc54b4044015942c01201545aab29e66cdc1034934809a4b9c04e842c02402989ab6f066b409afbc18138996f060ceb6601a8b8c1812d800f971830674a8052c62418d4c71bf4000a293740112a4c64c00014900a58c4831a98e37d80015093740113a0049aa3802658c1f4d51c0153a085809009a825144929b19300005286941249519180002b3a156a21d3496d43c508904ec034c2b984ed6a54c33784edb6c2164803869c00100000990800041ad80056337c66f19d033276792d6d6d8a71209c00dbcef3890ceb00a58c4831a98e3708001450741d35b00a58c4831a98e36f80012355070132a58c4831a98e36e8001526a58c48366a6403d800425355070153a0da4a1a00d251a12d0440131810c2aaa8a9049aca25a044014705c54ee2b5500000284296808802b89a9150f73698828f0ee026ba1ee0276000027208000029c2c061c45013ad56000026e0a944a600008069000b4a79e6b4b40880292d2d044013504968110051849681100531325a440100ce0014b5e73c04eb60310e7245012d8000014c598bf3922819d6696822009f092d02200a22312a7340212cd2d044013a125a04401491b28a7340213adb50c9ab525ad800002888d6b4da1209cc642c90070bc8002000041968005629c7b1219d6d818b738a12096db666ccefce284867466d88a0c53466db2f5066b7a125d41813b6c66859200e16d000400010642001489692c1833a73d80011e4801e48050000ed1e00120e00a8fb2cea321a0e0290202ef80ae8b00023c70031300a4417ffce6a0e4680001205004000024fe00800012dd005d16000478a0040000944400a1604804b740146565fff39a80c4d000024fa009c288580480533804c82e702a5a4401008a00141b2b2fff9cd40a2e7830002b3b4800024f600aa116820001428144f46cacbffe735038e90b0048056796820001418190f46cacbffe735048f3c1800159da400012770054b410000a040c8f236565fff39a82461604804b4c01d5750859200e15d00044889c8c95afbd292800b185812012d1007550859200e15b00041139192b5f3ba525001a3b6c00000a1a0231084e464ad7de534940068ecd062723256bef49c4a003470ea31aa5906511d2835fff23b30021139192b5f48712800b1e7830002b3a85802402bc2e5a08000514184791604cb7804000014305a42c0120159d5f41479160cf0a78002d42c24020c0c00281479063853b018d52c83288e941bffc71a3c0008063903387c73a85802402a895a0a3c91e453b7a062c0635038e40730b2401c28e00080639093e40732c60173c1800159d02e923f22c19961009a2923ee04b0a76c317127b808ce01ceca7800014455000024e900229522905a53c0000a4800005240000939c00800000a3090b00900a308000051c150bd000024e50020948580480508428a2b9e0c000ace950879314dd21600900ac8edda280985812012ab004d8000051b804da160120149000041748006430ce2809d94f0000298ea000049ba004294404a95300002888a4000126d801d0881a016d20000952802386680213a360478602d4a00009354009a33a0c02138d81740820119d010b00900a3099468ab415777a51dde5fa0889e7830002b3a393982226249cc1133aa9ba560ba1e8ea926e53c0000a30b05e1c03a2274daac2c203a225b94f0000292c2cb080e899d36038de0744cb360378bad953273ad82fed950e8a96d82ed4fb6543c4e7439e180014d074542c02402828085054c158d214e9195844a90012dcf060005675575030002960d29103c2eba81800149050b004805659502478de7830002b3aea0600051c1254031e374a98a19e013b30859200e10300043c8a1820d0cecc0000280c020450c7038679e0c000acea1600900a90ba8180014e125712146eada16048049cc01d54000014fc04859200e0fd0004000082b1000ac1248a0130b004805516d8858048053d010000e0fb000442c24020abc002824921808330b00480565b6216012014ec04000383e400110b090082ad000a0924c24619d6daa05d047140276d8282393d819940001269005242e0900934802a4f25809d0af29629124954900000a5080000149050b00900a482a2492e8651c542c024028e0c8b25adbd42c024028a0aa0000028303a964b051209db010b0048055121161bb9219d8000014104216012014f04422c1408e19db9e0c000a8e020348960a1c04ce8d54a85804805284d2c96b428200014461ab252413839c9490ce8037e52412db642c0240288834b268fca48676c03489a3f28e02a75b42c0900926802d442c900706b8003ca0000828b000ac9f92d6d0b0240249600800002889a859200e0d5000400002942000082890008c63e48268c7c95a8a9d6c2a859200e0d10004942f83a9132d80000e0cf00050b00900a62000014921612010506001318f83a9153ad982f823ad454b6c01107c271a89ce854950b00900a16020001c192000b1aa5906511d2837ff8e3058001216120104fa001720f4754900000a62e78600053142c024028480800070638002c6a964194474a0dffe38c120004858480413d8006841e8ee855cf0c000a220000e0c500058d52c83288e941bffc7181c000a16120104f20015683a2258d52c83288e941bffc71814000d20c68d64514474a0dfff904ee00142c0120150c044b2d0744ce8550b00900a06020001c182000b1aa5906511d2837ff8e3018001216120104ea0014783a225d47b1aa5906511d2837fff222d800b1aa5906511d2837ff8e3008001a3d8d1ac8a288e941bfff209cc0021a43c1d133483d8d52c83288e941bfff9116400418d52c83288e941bffc717fc000c1ec68d64514474a0dfff904e20010ba783a265a1cf0c000a22a9ca30a89b9e180014900000a48000014a142c02402942000014081a4f40ca85804805187c5834568157e1e1a6d0cb0d0274333a8d02602bea75794e873c300028c2ca28b038ad750300028425518a839bd40c000a62a4960e04ee67b0e04f93d975e53adb03510050e6b6c000000a23aa00a1cd85802402be0b6c021750f04ceb6c05b16d1912db011a0b68c99d0e786000531d50b00900a70f2cf256875030002889d91bcb7a8180014960613904eb6c95500b0992748996da16012014c50b00900a48041fc992748a9d6d8020a6ae6e9152d808289ab186755002542c240208fc003223927489952653c0000a4800000053142c240208f40034239274899d001ac392748a96c6c14b0749d2273a000725bca8a94e9052062599cd4c97832a414818966735325e0842c0240293480d0a12cd9a99046a001a414818966cd4c86c2002a40c4b31a98e2e1800142c240208d40024b116fb99d0e786000538794c4a964194476a0dffe38b82000562800041198004569529b00002b3a00004b98055d4000381f40016254b20ca23b506fff1d684002c4a964194476a0dffe38b7e0004715f2d6cb8804ab9e0c000aa2000381ec001312a5906511da837ff8e2de8001083365a132de01d73c18001590000e079000410a32b42653600005674000096d00aa0001c0ee000b12a5906511da837ff8eb360016254b20ca23b506fff1c5b9000214677684e6604e0cfbbb4676ce907b12a5906511da837fff22078008cf228ef768ceca7800014c750000259c020000e07100058952c83288ed41bffc7595000b12a5906511da837ff8e2d980011e8cad6a53c0000a2200001444000096500b4000381bc0016254b20ca23b506fff1d64c002c4a964194476a0dffe38b62000422c33684edb6751ec4a964194476a0dfffc881200233cd242cda33adb18770466d094af805a312a5906511da837ff8e2d58001099023368cec634c9f42cda53d82800004ad8040000e0650004a58c4831a98e2d3800140eb83ad1640ae8b00022c100242c090095900a188a34216024026e808e15d0523114d5473c300028c2ca000026502628410ffe204a9239e1800142100000a108000098c0800005041216012014104a10ffe204e87290b00900a70843d69e20cb9e0c000aceca0000900c00832a3d69e214d20000900400b31fea7093388039d0000027609290b00900a10843ff3890cb6900004bf401153e1d9c66f19e4bb38cde53b44a738cde53ad5b6504b822d0425445b00000a109a3de08b4119c011efad52d04a74d867632d0465b63627bdd8cb4129d09400012ed004f2b65a08cb5117cad968253b000047b600740ec4ad83410e690312cc6a638afe00050b2401c07a000800040f88006615365a4eea76954528503be6800009b0800009982e78c000998200002630207f62b9e0c000acea1600900aa25424becdd9d25c42413cf0600056758d52c83288e941bffc715d4000a16480380cc0010cb08322761a16024026d026c6a964194474a0dffe38ae6000590cb9969933a4ae78c00099086a629a13100013c4264f4cd4c40004d1374f3a602700ed3b658e1629d000008a1400b3425114d6a03a1a26b400004502005992d8510139a5b0863419d02b5f051012a48cc4ef828819d0336f83a9b0cb60cc32be0ea6c53a0f2c5345412a3af966a92216012014900000531a3ded9784e90b0240241c026c6164d85b2f1942c0900905009b1b1413616cbc67442c02402889567516cbc6508ca685f848052508ca7e000149685d45b2f29d0000097e020c42c240206f4002877924578ca5e8083321612010376001a3bc922bc6746c456254b20ca23b506fff1d4a4002249694dd46c00004f858952c83288ed41bffc752700082765ad73c1800159d312a5906511da837ff8e2a18001000005141000081b50008cbd9684ed98db7396119b467455b0000effa001312a5906511da837ff8e29f800126a35cb425b000005245a635cb46740063f595a32cdb0638fd65694e8db12a5906511da837ff8ea32001080ad69a1b1a8e406d096c66cbb7c80da33b0294167901b4a7400004a30100001dfb400252c62418d4c714bc000a675c1d526952da3120dde990b2c006924a96d18906ef4c859600200004a101a412a5b46241bbd3216580080001dfac00252c62418d4c714b400087d8c32b02a743e0a42c090093e02e1559a34e78c0009bc0bc2fc2823855669a73c60004da0400004da0400004fa0442c04804fa047242d604b9e0c000aceabca314829490b5833b4a42c012015a111452921611229e7830002b3aca42c01201561e514a485ed794e9aa1600900ae28429214232f073a550b0048055132921762b2f008edb6cc32c9490bbf959780c76d0b02402468086859200efae00142c0120159000040c58005c4a48509fcbc023cf0600056740003bea80058d52083288e959bffc7145c000872921690129d8d8952c83288ed41bffc74f700098d52083288e959bffc71454000a164803be980040001030e001794c1604279e0c000aceea85802402aa094519e51dd04b8dc889d81b3de24bb9133cf06000567454951310e9113a85802402b3ac4c74e9133cf06000567456322e74899db60128813055ce9153a55cf060005516e98c0009b0994b3849d22675cf060005659967fc49d22a79e300027898ccebec49d22a79e0c000ace8859200ef7a00101c03a227630216120102de00178645a1d133a11442c04804c413cf14d019eafd3c5686600001445a6cf37336d8d964d7e7813a1519dabe5ae8100014937f34a919c33a0673f57904b336d8d960b7eaf219d39e30002720c8a1e48a6ea04574c60004dc108f2455110000014e174c60004d4168f6649b2904d83edd2404e8353af926b9e0c000ace823d379202736db1b6b24bf7920674d8145d2404b609345d240ce874c60004f1191c935a319b58c901397b48c6e8ce0031d31b64515d0e7064d31b6d46117a3380396c6199294308bd19c0023a5c0a5502ba2c0008f48026a02a31a00004a9805a14260bf8293340954558a9200012260143ea62000014304000014907524000244402e842ec00004ce05a11aec3368a08000122b004d8000099602044ebb1c09d031753cb15212016c00004c2046a1aacb376000027e08aa917209d0d800009e8204c1e19ad800009d821ac8870c04ec0221c97219d012400025f80e922b4011ebc93782b89013a128000242e008ca3c5152dc05b000013e1695435b8a6cb5016cdadbd1c09d800009b0e95b16e413b00000a4801036f4de433a00004834010040619ad800009a2d0949021809c01240f63833a0000481c016d229e2a4858a6d280001205005b000009b82000009e8221dd1604b4940000146149000094a0286747745833421d33a3bbf9614ec6de9fa7b9601cec015d3dd148f008c9000093a03657fd6d794e8dca0000979009ea68f96d78cb73800025dc027a46de3e5b5e53b00000a4b6c6c20b939cb63c1ceb6c0630776d794b36cd894618376c7839d000025bc02d826d68212680115d36b41196373800025ac026236ee9b5a094e8d80b67488934363133a6ce9132d8dbb974d9d22a70615b24ccd9d2273a14538512400024180a3e6800001330400004ca046549000090202fec54be05b34aa192fb365d02d9b65cc3813b00000a226c00004ca04859200ee5e0016962504e413b00000a4b600002630242c900772d00084a09b8099d0d8a84cde19aa4b6038770c04e86c0b7ec702586cc264f7ec70674295e58a68000049a05b0d5197cb3525816c340000288b43796026742010b090080d10009c3c810275800009a26c00004c4130b17a2e412c00004e4d800009f09b1417a2e413a6c0878669a6c136386025b0122d149e21078047409200012d0716b825e32680234a5ae09794b29a52d704bca7408a12400024e0afc6196849a000004f8594248000494179630cb465421d73c180015c7518952c83288ed41bffc742b000839658c32d299d30000159d00251432591a0e70d9815388c9646804766c04a28618fb41ce80234a5ae19694b6c36d2e714bb8c1a0e740e4b21968c9a60779496432d296c1479496432d29d0f1661531a52800012d05450729a29a000009b0b9e300026c200004ac100001330408dcd35ad4b2b66809d000004960409995b1438330636c50e14cd84a56cb020ce80000484102cf95a686e7000048780413b73a504b73800024340269f96e74a19c6f92519d28a74029602d346e70000483804119b2c0212c0d4e5b2c0233b360f2d96fc094e9cf300025434a04bca346748c0009308762a5ed346ce9180012211890bdaf196da5565242f6bca7000004a84099292146b8f0731490a9447839d603408b099bc646b1861894232f0726b36321b41894232f008b3319839a0c4a119780c746d8952c83288ed41bffc73e700086a17d5a12346e500004ab01309c5f56849a05431217d5a32c60748490bf3ad073ac009216365694b6303bc52146dbad008e84518500829cb1a000025c2e7980012e10000241020000097c09668ab9e180014465000049d0148800095089ed22a53c0000a4ca6e7e60005267000049b014c8000930893b7d26eaa4e0000932029900012210ee5e89aa484880009621b95d1013a3318915d1012cd8dcf3000252dcd2e8ae8819d18a2214b29468cb280002478083b6529a000026422a10ab2b598a020005269000027888efaa4a09d000004d19400012240429613282586c9252c2650ce80baf2b4d6619ee9ad28259b308aed35a50ce9b05151979469b0a500002460e5e53400009082e786000531d4000025608472f6b9e0c000ace800004a4113471784ecc14400025428c6da3378ce8c0000092823b87de12d8d480002530203ebee7e13a01d15ed346c000025c22b22bc25b08d5eb0204e9b0b257b469b02ac95ed34d8650425784b7a42c900767b000858941095e339410903694e9b0e2a2d151a6c72800012506d15355361895152947549361a53c0000a628d4ca0889d361943941112d865943941133a6c4254000268df6708896c0a7a7d35908a9d004bd474d1b08dad788896cdb36dbd6b5af1133a6c54ea3a34d82aa751d34d86a09388896f4859200ecb60010b12824e226760001d9640026254b20ca23b506fff1c39b0002448a98d0c3ec8823a10b024025680ba2c0008b500da0a80c38c091a30a21602402698093052033861c6149a39e180014455e57149900009840a2388ae7860005240000292000014a100000a28242c024028a0a6400027e0d2388ba0c52160120143053200013d0600f135a2a73d8001156016682de0e2027328f3838819d334bc104bc339a5e0c27ef14e82521601201421401de6b9e0c000aceaa088c41bc04e885802402b2413383781985804805246c00004fa04d800010fcc006027c20de06746c00004f605aa164803b1e8004000087e20030107b4d6b600002790200000a22859200ec76001000021f78008b61da0276cd8000225c026dbcdb0eb020ce9b6c00011d300548189663531c379000200ed1f8966c1a2261da3f33aa2885809009ac0961442c5367000026609cf0c000a22ab2847ba2cd4e00004c4139e180014900000a480000508485804805084a3dd166ece00004f85a90b00900a62725d1604b4662f25d160ce6ef25d5ed8a74361501ba2c096c623ae1ba2c19d01821ba240265b18250dd120153a39e300026c2ca42c04804c4108a1c8b34d15374c60004c84ceccf25812a4b9e1800149374c60004f135333c9604e86073c60004d16ab3c960cb0dd31800139359556792c29d6db6628f52c725bf0935b6da16024026208d0b0120134482d8b7e12d86d2b6c5bf19d216048048a0419a1612010f0c005c64a0e9a42c090090c0819a1612010f04004c2240225b361cb0890099d1b01ce23224d36119e711932c6cc2efacf388ca9d21604804a41253140003b0180058952c83288ed41bffc7327000b12a5906511da837ff8e1a280011ccb96b4d216048049c1000013c400004c4173c60004c410000ec020016254b20ca23b506fff1cc94002c4a964194476a0dffe38686000439d72d0973c1800159d312a5906511da837ff8e1a08001000021d98008cb3ae5a33b663673967f4cda53a42c09009082d987eb2b424d0000010eb4004cfeb2b465a6c0bf3facad29d63603f2995a339b6c461ef76991a0e7485812012c5800075f1000b12a5906511da837ff8e62a0016254b20ca23b506fff1c333000236ddda1268cc4a964194476a0dffe38662000400008746002676ddda32c6c4a964194476a0dffe3988800417e76ddda53a0685000040cb00148451a229628d9a134d152509900009f0bbb79c204a92e786000524000029884c80004e868ede70813a026400026c3c36f384196cc6642b436f38429d01c16738419680ef882ce70853b087483998200e746da83354b024d1b02b139aa5832d8c53139aa5833a00394cdc4949c54818966e6a645e04f9c54818966e6a645e05d38a90312cdcd4c8bc0a711a14259b35321c28008109a3712d1cf1800136165022266d358a9d3180013210ed3a26612c00000a4b9e18001493a630002788a69d13309d61d31800134461e744cc65b31cf18001390ed1e744cca75b000004b10ee67309358c36e50ee6731961b60479c3b99cca754518d52c83288e941bffc72e30008aca8d1b000024608a55ce6b3a68d800012105a8000026c329cc322532173c1800159d012d39864cedb31aa5906511d2837ff8e5b600118d52c83288e941bffc70be40008f12d26929953a360522ad1932cd9b2840002732a6d22ad1953acd8d52c83288e941bffc72d5000800075b1000b1aa5906511d2837ff8e17980011c133e3224d1b6354b20ca23a506fff1cb4c0020001d6bc002c6a964194474a0dffe385e200040fa67c64cb60a57d33e32a74d8062b3a35b077e23224d66c0a9ddf88c9966c6293bbf11933a088156c0a8d3ca1a0000111e01216090088f008000236402c28a0a23c523661442c04804f1015c17105508a50c4781c9aa8000009aa034ae2821482082294311e008a920000026980800005184000028a090b00900a282000014f0542082294311e008e8000009a202345126e114a188f00c5a01ed3708a50c4780a3b6f5800009ce022164803aca8004c00021a4800aced3708a50d76780e3b6c0685848043470012295d120833a0652160120146112f2b4a91ef97b75c37c5e130b00480565ac4aa2f09db00011d5178ce8000004fe075328809519180002b3a000045e80400011210050b00900a2820000142100d00b7362d4b8084e9b42c12011bc0431aa4106511d2b37ff8e16180010000219a800c0ad02d6c18d52083288e959bffc70b04000a16012014e12745a084eaa042c02402842251a2aa4000052409de94774031728eae570444e8000004c7010a80f475b010d980e889d36052c62418d4c70acc000a1612010c9400604bc1d526a58c48366a6404f0016e9052c6241b3532027800814b189063531c2b10002858480432300117d905c133a0a5714210d14d0000009b0800009a8242c04804d410896c68128c8c000159d0000026421b64b63419dbd550b048045501000013c810d965b27d74d0a76c00008a60285809009dc086c45b4f499b4039db01b116d3d756100e7419485809009b08aeaf69a0542312d9d5e32a490b00900a494c4b67578ce8061436ceaf296d8000004e589e28f6747839d012842c05a6b6000009e2325b160232d80001116010000477807416b62c04676052062598d4c70a4c0009116b62c27753ac85824023d0218d52083288e959bffc70a4400088975682126b642c12011d810c6a904194474acdffe3851e0004164ead04658d52083288e959bffc70a34000d26a40c4b366a6402b00119772d04674216024027c2e514929b19300005084940cfa4b51a30000531d5423daf84827835be1219da3460000a4870e97c2433a18c85f611209606c4dbfb0890ce800008a4080001d4ec00220b7d9d34d40001138100003a9c800428cbcc8946460000ace800002642a4d4b18906cd4c802e00232c65e64ced80ca5975e654eb627052c6241b35320098008caf6f32659b02fcaf6f32a769400008e820000ea5e00128a45c729a000026c319600009b0800011b040001d4b400200001330434a8ed46460000ace8000118c045412ca0e099e210b2a644386746594d4899db603ccb29687454e80001110406051da6b669a00023c2c778c10704bd0c1d63041c33b3329231dc8e19d6c0000890828fff4d6cd340004710dd283bf12d9ea680008a236b283bf3380ab887283bf53a0582ec340000449010000456807454850c6824800088e022291dd8a6824800088a02000027c24a77eecd6c00004e846aa0000121812065ffb027600b92ff8890cecc6d97f2cbc67418c57dc7ec096842c9007503000b04fb8fd8339b06344fb8f98714e86cc6e12ecd34054f993d812c0000292c342c90074fb000800010abc005c13e64f60ceb60659823f60cb60c0673047ec29d052062598d4c708dc000800010aa400623ba8d301165bbe9ad5052062598d4c708cc000800010a940046a58dc4b00000052513d4b1b99d6c300000491386b0d26e659860eabac349ba9d07165151a4a0728fd51d3427000027881333e8444a7000026886ee59f422676000025c22164803a7080040000852a002b1c927fa1153a6000025422164803a6f800400008526002b04e6111269800009308d0b2401d374002000042910010b939844ca9574bc062273a0000096203503a224d3601757d40e8996c052afa81d133a01b0611b3a889c8d63303cda8c23675110c4d331b38739b51846cea2228b6034271cda8c23675111c73601e0e39b51bc9b41e238e83428f0d000008ac0b8a1071a000011481000024a090b024024a087342a12889a4552400000a6242c0240298a89a45d05485804805113b634d6631e6d8d02746a1308735e82267087027602e7fc28b529d6c042c09009224436147025b6021604804a4a06c28e04e80000454104094694ac110094d000004d858d53a80b5b000009909a29750084ed831aa4106511d2b37ff8e0f580011112d21604674000013441ad5f81096d8c6c9a1d5f8119d06c228b0169a0d996d160212db36cd8e4b68b0119d5140851157943400011304000047c121609008f82a2f6bc2468216024026c26509a98bdaf293550cc8eab665d878395263260000a48665355b32ec3c1ce80da4554c04b1d2000112126751553033ad80002260831e7cace9ad86033c8644a93931aa5906511d2837fff2270349c58d52c83288e941bfff9138100004786937b1aa5906511d2837fff227020c0ff6b864cea94858240234283450d0cc23451a0c22371a69a0cc9aee6812d331b975dcd06610aaa63fb4039de50a1c50d618c7438a3586c869a1cd34000022422a729a1c0961861f765343833ad8186535c9a196db6cc242729ae4d14eb0c240a1cd0d61980f4c51c191ad830227a628e149ac0d92a2f994e01cb6cc6c4911517cca70011d73d800111e011e052080a1f805472d916134a435cf6000446804000111a010000227e0090b048044fc010000447a005cb64584d291bab9e3000266098ab851c15d16000445805e82a1ee179284d0e4d000013463273f60004c418cb00004c41465800027503196000098a02e9300022240319217824026280c65800027d80a60ab85e4a1340453973c60004f8400004f84000027302000026180ba2c0008870090b0120130c0400004f9019bb4b85e4a1340475cf180013a1a54429d1600044280470dc2f2509a0226c64e7ec0009b0c65800026c28cb00004de04e93000220c0238c1b85e4a1340c5a3a630002642552e70c1b85e4a1341463275360004f12748cbc0001596c1c7d86e179284d07196808802b274c60004d1d3cec933da14ce73d2939a00e769519600009940c65800027502e9300023c80a3242f04804ea0632c00013ac05f19a000026c2000009cc0ba2c0008ee0242c04804e60400004e9017f62a643a8cb00004c20632c0001388174980011d4051921782402710319600009ce02e8fd9b2d01100564d1c74a202740c7185c27328cb0bae33aca0f54534a931000132113d2d53549262000278a5a044014928e96a9ba00001345cf6000467010d93896d5012e62000272cef92daa06740c859200e87200164a000107b4005601d134d030000e86e001685809009e285848041eb001424434404b6a164803a1a8005800009a2000107a40042b443440ce69a170900887802a7ae71f89d030000e86200152c62418d4c705cc000a16120107940052833c01126818000742f000b52c62418d4c705c4000a161201078c0052e19e009946485e0900998285809009982fa4d4b18906e6a64424017526a58c4837353221200d26952da3120dde9908680152c62418d4c705bc000d2635a848366a641e1001a4d4b18906cd4c843400800041e1001097fac02674941d16000455013035269b3800013c4033960e9025347519600009d091921782402743196000098602e6a4b07483319600009b0919217824026c3196000098202d4cf1874853a034e1d2049a009a59c3a4196e9e59c3a42998eda4e1a401ce9cf180013705c51d16000445015c2b854e69a15653a6300026a08982c2ce04a92000014213a630002660a5a04401492905859c09d37a9d318001310481c30b3832cdb421e91f1013d26000476047a479639c29d096811005113a6300026c2ab89de6a3d24de027436031922d2025a2e922d20671b02e9229e0ca9d08a91423ad14d000009f0800004dc1094f3569aa62684b4044015954f094d5a04d1130d04a6bf5a334a6ab0099d0c633eeada04bd18f3eeada0cfe72eb0c0ce98ce8d69a6818620a63b40961e811a63b419a34c758054e818ead34d0618f17bb6812d00cc8deeda0ce443addb429d8b9fc0008f0c600011e146000118201450b8480460805c79734d544a74980011a11ce88f5c094a708f800052653845cffc000a4a53847c000298a2e9f00022c252111eb813a1d26000448479e93d706529c23e00014945d3e0004711ef3cf49eb853a0e930002289ad8cf5c19479ed8cf5c29d330290b0480459806c405e3450d941400c0afe6469a3410500002518080000090100be6800012840695a2a160120149814c2aea4000127c074a040005184aa60c85a040005085b004b8d96808802b2a04000531d4130a3743249140272493c6a33a0385544aa5246f2a1601201428142c02402924a1ab02b00a48000053142c024028c2611d6f6e810b00900a0c098952c83288ed41bffc70e5000b18a0ad6a1601201408118952c83288ed41bffc70e3000b285056b740635437ffd6342c02402922e97bf13a0052c62418d4c703ec0009296a0ea963120c6a6381f20005425a83b0b004805510858240224403ad54a122795a042c02402888943560560144594444e7b50b04804468040000149000005084968110052478869edd0000088b0086254b20ca23b506fff1c34c003a8f4856b511201d0c4a964194476a0dffe38688004000028888310da13490291986d19d054c4a964194476a0dffe381d600046354b20ca23a506fff1c0eb000209fff50b00900a498952083288ed59bffc703a40008c6a904194474acdffe381d200043e87bf13a06254820ca23b566fff1c0e700026354820ca23a566fff1c0e7000214cf7e2529b00002b3a3657899efcce63102b499efd4e82a4a04a8e55240000298896811005311428e5d063090c76b31fe9211c13a21609008e60218d52c83288e941bffc70bb00081366d602284f309d10b012013b0562dcd4e00009040aa3289fcc54e0000978200001490000028429681100524a3f31743d5b81e26b40b7838809cd9b0d962f05f440ce92d02200a626a70facd6813ef1eb0132d02200a480c42e31eb033aa828e0d202549021671c1a40ce8cd47057440cb0085b470574414e830254729a0c6125476b58c7d9650704d9592c1c33a0c0569a3422827015a69a000013e112d044013e131606d025a96808802b89a9ca581b419d11252c0ba3c530a581199781ce8329605517299d30000159d033229607a2f70e763044292103d17b808e8db3a0da049a00a9dae8368329ccdae836853a0036ba0aa2e52d1991cdae86a170e761986589b5d0f572e023ba287c694548800095823fe6d2800004cc148800094823fb15ad42a5f66e3d2c4a59782714b189063531c08b00024a94b2d0133a224b5878264a88c9e19d0154d1350b0480474118f4b0ed288098d82314b189063531c08100024a7693c0133a069629a008cbe59aa65f2cdd055e28d0515fbc093412d02200a626a6f8afde0cb4273ef8afde14e0ffe5fbc01ce80a82f8afae2e52cccb9f97f70b873a0332f97ff17b872d8308817cbff8bdc0475cf60004538053814fe05e1439a1a05058c15d16000452804040a8e48a3812340000120c04000094202e8b000228c02d14000097e02e48a381268000027608a9950b2401cc7c002e2800040d300148422451c194e410000029200000a10a16480398e80052d02200a4800005141000081a2003408448a3833a000009b823542c900731b00098a08448acad294990173c1800159d0000e6320010000051142c24020668008cc2125c8d073b36c643cc2125cbed008e8312a5906511da837ff8e02b8001216480398a80058d52c83288e941bffc7015c000d288448a39fa94a6c0000ace8546a9e9ae84fcce32bd34d7427ea7603929ae84fd4ca6c0000ace83924ae84fd4ca885e120126810d34a6e2571f023a00004890100001cc2400252c62418d4c7012c000a16120102f4004973e01129c948254b68c48377a6439c0152c62418d4c70124000d2035a848366a640bb001a414b18906cd4c873802000102ec004195cf804ceb9e30002760d8a059a12d02200a308caa28da2b5525a02200ac93a7f69bb9c00012f816cc6e7df3404cb404401596a3f0960274e000096c0b6cc98fc228a0676700004b205b1d3180013e1d52c4cb3ad9c00012b816c74c60004e840000288b6a9832270659cd4c1933a3628678322598d8a9a8678326740115590754aac83ba198cd34a68336aeab535ad6600000a22afda1a09c60f964268674047c34d04b183af869a19d0745800118404c1d09a354501983a134d000013304328c887840973c1800159d0aa16120102340054a8878419cc749510e98d14ce980000ace86254b20ca23b506fff1c017000242c90072d5000b1aa5906511d2837ff8e00b800109510f09fa9ef3ed27e67400f21526b72e86902758c76148c348339a1648039658004481fd461a429d03295269a01329526b71ea6902704e0c5d34833a0e8b00022180b2714694a09c9c5340000136112d04401361327153a600002b3a151a8000406f00148f29cdc30000406d0011cff3813b0343972b426304a96d18906ef4c84a802460a58c48366a6425401000080d200239321604ceb6192a734d1a83280004065001984a9cd6800000a22000001421000080c60023f9670276c3134accb3833a0025e5684b363133f9795a33a3600001016c0044b28044b030bf9650099d091797146800009382128e5000080aa002905c53400004941000004f1096822009e2000027420001014c004133cb812e7830002b3a0000e53a0010914cf121a538d19bc49f3439d01a8695ad35b0000e52e0010a67a95a32d832ae99ea5694e80000e5260011462f4a5600411344e0952da3120dde990710049c14b18906cd4c838802000101140045e317a52b00218b41dff78c5e94ac008a3dbfbc62f4a5600471d003249a048d00b249a049a1512d02200a229ded924d06529c2285f848052494e114a1abf2b00a4a5b3ed924d0a75815f6d924d0a580614dfde52d00e7458506829230d00001148109688802290200008960218d3174501cd065000013b047b4550852d011005640003b9b001d157b4dd6ead50b84e9935d50b8cec3001457542e53a0134753dad0056ba1e09d310001396d28f6809d01e929a1504e12d2d5244b408802925309696eb61896888023c23002394825b61b3608e5219d0c64a4d29a18c8d569ad686324f586827d319278c70d0ce69396b8e1a29d00c282d286891413b9ad68d0000049c10453735ad35bd5940aecd684b1800000a22d4c65766b4670c6cae156da53a331aedfbb465b0369cfaedfbb4a7581897267ed196cdb4a757267ed29d60001cd6849a025a440101f0050a0735a32db602d140e6b4a75b024e6b4246b010b749cd6949ac1988a32fa998683960cca5197d4cc341ce805054348c12a5b46241bbd32022009182963120d9a9901100432a0e8d025182963120dcd4c890c722dca013268039516e500a968128c14b18906e6a6451bd2a3b28009cf5dddb9402a744b44401134040003b4b0013414c53790486990a13db14de4323400002570225a11004ae04ed8a6f219344b4220095409cf0c000a22a92800022380b8a285204f3629bc8a5298139e96871005252d02200a4a5a220088a029681100514100000a62943560560145052d02200a0c0947579b2b72039d00000944092d1100443014b408802860954a1ab02b00a1823cde6cad792072a480000282090b00900a082000014f043d79b2b5e48023a0e7860005115400011f81e5216012014e1d142f3656a4783973d2d0e200a4a5a04401494b444011e814b4088029424a1ab02b00a50a5a044014b045579b2b523c023a1a813cd95af65e0116d02000288a1600900ac8fe6866f09d8ccf864866f19d03671b3784b65691b378ce800004bc12a96888023102256254b20ca23b506fff1d97800a5a044014e138c0952d04000014973c300029296888022f0200000a62c4a964194476a0dffe3b2d0014b408802942a1812e806254b20ca23b506fff1d95800a5a044014611eb02d4b422009482601a4ac084e80968880229026254b20ca23b506fff1d93800896816b9e0c000ace80007201000b1aa4106511d2b37ff8ef430004338b4109db36254b20ca23b506fff1d9180098d52083288e959bffc77a08002cde090eda08ce800004841096888022302a99483a2a97084b44401108100000a4800002842858048052543a2ba000012a1007868ea90000498742223109113c37c4244ce802bb475a23ce1d2227603871874899d075628d0328475629a00000132110b012013213826ab0252d110046850b00480564d1ca09aac19e7830002b3a16504d7ab4a76c0c4a964194476a0dffe3b070016254b20ca23b506fff1de4a0008f4505a77e341ce8073aacd346c3037bb5832d82bc20deed614e8d82825ca1a2614b0511852c5c2468000025102000048901216048048901614b17093439e180014455e5000022a80e8a4214b170973c3000292000014900000a508000114c050b00900a508000052c150bd0ca21601201461914a89529b00002b3a2a07f8aa2dc3363b12284413a668204508827320671d4433a21604804b205525312a4106511dab37ff8ef0900050b2401c71c002000042f6005c19950b024025702000014900000a62e786000531312a4106511dab37ff8ef0700050b2401c714002000042f200680ccba1573c300028890b2401c70c0021359b5b19408000a49d8b0d6613ad8c00038df80058952083288ed59bffc7780800215ecda85812012781d312a4106511dab37ff8eeff00050b2401c6f4002000042e20045e5f984ed8c24476fcc67473c3000288aa1252ba8180014913f1256e81aa5695ad08c38ae509db021648038d880043c0a08ae519d0a8d16650950200029212961166519d017a8b328cb6d80160b3d45994a741948a3404511948a68000009f090b012013e1604f5204b9e0c000aceaa1290a504f520ce885802402b3a94a09e5c88a79e0c000ace8000719d000b12a4106511dab37ff8eedf000432827b56653b198952083288ed59bffc776e8002c6f0505e6cccc1cf3c1800159d0a504f064a53141797162839d031f5269a362c5d09661e0e5b615828ba12cc3c023a060c3cd78c8d1cf180013c751430f35e3268c74c60004d11d8b061e6bca5b1d31800139298b061e6bca7460c30d5757949a066221c18ebd1e0e59b290e0c75e8f073a10b048044101020a5869cf300025e0f8af0a1171a73cc000968200004b41000024d0242c09009340973439e180014c75216012014e1e59e4568ea060005111d91f937a818001493030f20275b64aa800011a8102c6b1a6b6d0b00900a628580480524858240233020414eb1a04eb6c42c12011881020d6a6304b604cd6a630ceaa00004b41004a858480424200647b81354994f000029200004ac100000014c50b0900847c00d0f7026e8000129040097581025b360c97581067401dc49b896c00cee24dcce845216048048412ad14684a37168a6839880009e26fb2569ad1cc40004d13b592b409c01d6b0475a0ce9b6c1960e8f34d36d8320f2e9e04b619b5a27047778008e92b60000888242c900715100080001082801585628d1b000009630bab34d1b056cd7ac096c65366bd604e8015204d1ad8c1da41024d66c1c5baed20832d8d854e5d7690429d38a0001c5040026254b20ca23b506fff1dd060008e2b4a1a0000454173d80011504000389f8004c4a964194476a0dffe3ba040010ad28d39e300026c2cac4a964194476a0dffe3b9fc00100d96b4d0e78600051154275b2d0963a818001491d7575b2d19d36c03bdbeb465b6000022c273c60004e5cc9eedf5a33a6d9b3930466d0934db367197823368cb7a31c67bc119b4a7604e7b23996839d0000712b00098952c83288ed41bffc77368002176b5a1a6c4a964194476a0dffe3b9ac00101dad68d6cc0b2eed0934c6cc398b2eed1963667498b2eed19d73f000208c028c0a216480389080058d214e932b0868803a202b5402acae4fa79906b9e85e4804108050b0900821008000388f80058d411653a4eec219e00a1612010cf0050b0900834c00a0ce13974f4f04435cfc00081f00800040f8041c150b2401c474002c690a749958433401000086680200010688011384e5d3d3c111ae7a17920103a0142c2402074020000e23600163504594e93bb086580200004850142c240219600a161201067801208709cba7a78626ca309a17e12014461250000a2329c2285f84805115597950b090081b00b1a429d2065614581000081b00ac2b11208709cba7a78a29461373d0bfc900a4c24e7ae00052653845cf42ff240292e78600052400002842e7860005285cf634853a43cac2942e7a1792010320173d8d214e90f2b0a240b9f80010320173c3000289023559208709cba7a78e3a1cf0c000a30b9ec690a74879585185cf42f240205c02e7b1a429d21e561438173f000205c02e78600050e064a954b384e5d3d3c7168e7860005085cf634853a43cac2842e7a17920102a0173d8d214e90f2b0a140b9f800102a0173c300028502a69da209a62c690a748195853142c240204c02c690a748195850604000204c020000141818212fc88274042c240204402c690a74819585020400020440210a8768b5cf42f240203c02e7b1a429d21e5614f05cfc00080f00b9e180014f05291d4413a0094a29e8cd400015984e5142de120159d1cf42f240202c02e7b1a429d21e5614b05cfc00080b00a085c2e82161201012010000809008000052413cebcde7a17920100e0173d8d214e90f2b0a382e7e0004038051347ccdd8ce8000288c2728a17e120144551cf42f240201402e7b1a429d21e5614505cfc00080500a0d79519d0000526139450bf0900a480000526538450bf0900a48e7a1792010060173d8d214e90f2b0a182e7e000401805435e5d5401157f5ed52000029209e97ebc275b1cf42f24021e809906fd784b318c4e1bf5e33b19d000051184e5142fc240288aa39e85e4804390139f80010e4050694a8ce800029309ca285f8480524000029329c2285f848052473d0bc90086e0273f00021b80a8694bacd81cc89256b6d9b365c4a2494274352542c24021880800043101322fdaa040005116a60708fe1309e623f8cfce51741f80015ca01003751fc25a00944fca8cd400015984e5142de120159d1cf42f240213809cfc00084e03055cfdbb30366675efc273af6268cec6740001446139450bf0900a22a8e7a17920108404e7e00042101811ebda8ce800029309ca285f8480524000029329c2285f848052473d0bc90083e0273f00020f8096c1f784eb360d3178fbc25b6d9b6daf4abc7de33a08ae8600041901030566a3ff46908a1784804b861163504594e9ceec25c2e8a17920105c048450bc24024080c9cfc48bf324e980000aa3a000012a1634853a432b0950ba1800105404000025f02c2c56908a17848049861163504594e9ceec24c20dac59ad634853a4065615942c24020880b1a429d2032b0aa200010440557a4a0d62c19e7a17920103c05cf634853a41e5615973f0002078098b2835b94453a73d0bc90081a0273f00020680b12506b16fca7282b1b7be0e743a180010240530bb1aa29e2ba285e480407010cd9a000026608000027a0b2ba285e480405010db4858480403015400020180eac43e1732a8bdbdb9cf42f24021f023255496ee7a1792010e8139f80010e8174be7edd631ca708b1a822ca74f9dd85116abe29158c729c22e7b1a822ca74ffdd8525b9e180014972ef526eb1b0d334bf6b630f152fc27406aa29a068584804220580004220557caa2b73d0bc90083c0b73f00020f02e786000525cb0ea9ba0cdcf42f24020d02dcfc00083408e153f6b373d0bc90082c0b73f00020b034854fdba055629a0a90b090081c092800040e06958d58aa49cf42f24020502e78600053173f00020502e7860005185936ab3740cc4addef6b339e180014c5daeef04e83063c325acc51e192dd0373d0bc900858273f0002160b9eb7ed6db6d8c437ab7e13a007c9f768d01caeb08b92a5e39f0a26831a429d2065614c751865845c952f1cf8716804a06196117254bc73e24703194c32c4592cf8e1e02c74042c24020760080cb08b70952f1cf8916c6b7d99622b8567c70f0163b38c99622b8567c70f01a3a0658454bca978e7c389a0278258454bca978e7c48a50904b08b92a5e39f123a0000e0fe0015d0290b090080cc00bde0d0000216c02859200e0fa001634853a4cac205a00800040b401000080c4008e1a3c0a0000e0f6001000042c804858480405e004b1b09500009e8262e8ab0b70a00004868058d214e9065613ac06b0562e6c254000276080000988200002760800009a40800009d40b1a429d20cac2750200004858058d214e9065613a40400004e9015ea2a13a0001390758d214e9019585519a00009f0aa4b484bd4d84e80004dc1634853a40656159d8949ac04e8427400026a0cc40004e3019a00009b0aaf2aaf809e3caabe0675531a429d2032b0aa3399577404eb1a429d2032b0acc92daee819a31a429d22cac26d80a0b657740cec25400026c2ca50ac690a74832b09940800012ec0455e29a084e80004c84a8911579a84e80004f1000005258d214e9032b0a4a911579ba109d00009a272f9bc095b4be6f06746e440004b1010e81e29ad400002720b1a429d20cac2720800012bc045d63cd6b72200025680877eb1e04c64e8217d240264223f5fe7833a1b072cf9e04b1a429d2032b0ace892967e1b453b31814b3e175e073a000004a301201dad340544e280da095258d214e9032b0a4a8e280da09d0317c81b432d366192d2f90368a76620d25e405a039d01451c29e6a1250000a50eb4a000012540400004e605388a851400028c2da100005111214f1361450000a108e5bb8809d01c15e6b01a4d382bc09ccc0394e9db7833a619b7dc23cd6da6c4dad847813986c0000861008b61fcf067612a00013a1d694042b5e534109d00009b0a6800026887a297b509d0000990a6800027253452f6eb3007f5ed340c36dffaf096c186bff5e33a61817d7b4d1811e7d784b607d3cfaf19d84a80004c844a01294d04274000278866864ad6c2740002688dc862509db603198a1894674c62ba95a698308989547594a58314989547594a740450000243033340d4ca9fd45511d000005085d6f5376c00004d84044da5d202740713acd7ed25f0b0ce81cadf359819ed55f013a0528b694d6c1ac7036d6bd6000000a23b10cb413b6d800009e20291c32d0ceb3004ef5a095e753bd6867580403d5ed35b6039827b784b66026313dbc2761173d0bf24025434b08b9e85f9201250545345442b50db6d1a845cf63504594e9feec24c2c690a7486561261845cf63504594e9feec2460b1a429d2195848c118d214e90cac24f02634853a432b09582c305f1ad864d422e7a17e48048840000910c22e7a17e480484100002420aa000012904000049a04a505f1ad8a508b9ec6a08b29d3fdd84b1634853a432b096308b9ec6a08b29d3fdd84b858d214e90cac25c2000014918d214e90cac24b02634853a432b0938243141f8dd81ceb619938a0fc6955072d86623bc507e34aa804758c66c6f9ad824686020ff7cd6c52698d8cc821fdf6ec0e5b6c04b9c10fefb76008e8046967824680634853a432b09582634853a432b0963040be34b3c5268c0c690a74865612904c690a7486561245141f8d5bc0e5b6c09b2c21e09d004b9469ba518d214e90cac24608e25ca69b00001361845cf42de4804d84634853a432b090821b22ed6aba80000990852b21709db422e7a16f240278832825c5c676c845cf42de4804d106585b9719db308a94f62b9729d301aa5da6b6c0d303152e12db0c4b7862a5c674045046946b604a4e1a535b0c667da1ad6c6b19e7b41a13b01a72e1068ce9b0042e435a69b0cc4f4f21a12db6d9b3d31a790d19d6c029c6b46b6188a0aa4e68c9ad866b682a939a52db7ac65294d06a073439d866967860d40e6873b70a0858480415c015a7fe83562c20002150219b4ffd0d00002320b1a429d232b08c830800084c08c7ef4bf323431a429d20cac26c2ca43e5f7247c726aa011ff3e5f7247c08a931930000524028ff3e5f7247c08e8073fcf97dc91f062c0ca71fe7cbee48f851d0000040e04480d3da68000020502d642187825b000044841a239610c3c33b00a58431fbca74db00950ee2cf0cb601861dc59e29d2100010b04c2c50d0229058a34608e862cd349460d5862c0968a8396b0c583325ae37cb0a7606d2e5ac32ad4a7599839450c5832c23728a18b0a75806ee7b469831a429d265610181105d9e09358c01b05d9e196d8046db60bb3c53ac690a7499584041114ba4a0d73d8d411653a7eec21c2e7a1792010e120eed2090d010a1ba3bb48a4680460c3e9fa901c9a54050861f4fd4801152404382187d3f5200c746cc4811dd3f520396d84a904774fd48011d0203a5a0d02602d834864340c16c1a43235806d140b60d2293598156281d8520396d8645a965db436111c340858e80000ed440054b189063531d926000a1612010050052b0680000ed3c004a58c4831a98ec9100050b0900801802b0d73cc00090300830294b189063531d91e000c6035a848366a6400401000080080231b22c22c0002650250ae78c000986021828882da0ad39a000026e0c22c00026302000026302e78c00098202000026080d28000026780800009d6023bc56821360001308174c60004fe0559c00009a83ad1d2ef3614600013f05d4180013e815200004cc19d30000154670c97780985180004f4175060004f606900002620ce980000accfca2d2027a8300027903a944a8ba026136000139070afa2e819d0426c00026e0b525dc9ab5a084d80004d41000005111f3e4d427397c9a8ce821360001310461733509662e66a33b08b00009d0d280658a6ea084d80004d844f472cd5110426c0002642d3e7196027a460004a301b98ae960674018b8cb012db60269cb8cb033a360c51e1229a36000004c41a56de24d69a80cb789027525b41120cecdb0244b6821430a76d6ce91800124c046d96f26d467600cb2924da94e800c23490259478469204e8d408f1269a00971e24d600a38f126e814f4da849adb1d230002418090a4aa3d36a52db606e39351f32a0e740e519e534541cf300025d024b073caa4c226000149073cc00096c080000531a1cf2e80cefcf6b138aff7c78674073cc0009540b173dac0147173dba1cf180013e1e501729a03a630002743aa58b95a03a6300026c2000014458585dbb6000026420000125813ccf185c2740351176b404372885c2707aa21719d128104dcbb4d000009e308b00009e20215f375c65a00ca2be6eb94ec1945ffc5d70e74027dbae126b008bfbedd7296004518bf7cbae1ce87284694d004b2e34ad00000014c5ca835ba034f683427032da0d19d01ad86b52f317a30c9a1ce8011fb2339a52680078a3ec44e6872d1147d889cd011d84700009340b42ec2860a2a0b282b4e3611c00024b0200004960400009640800012040745000009260200004a30139ad884b00009240c8800095c0aacaa2cf6f15b109e000123819900012a8194f000029329e0000508653c0000a1832763bcdd6c427800048a06640004a60653c0000a6329e00005041965314d68425800048606440004a2040000288800005386e748a0276017672e9140ceead884f0000978227ab866a88b635b3ac3013496c42780004ac12969043013ad818bac3012d998269cbac3033a6c04f6ae4d6c35b3d790276052d25f204eb6212c00025c2139a94d6c42580004a844a68a6ad6c3465146a13b6f582925140b78cec09297c82de53ad806a79a84b6c05d6f53cd46759b19209146b6d8130a089024d635019c5044832cd8f4db9c5044853816ce2846b6073ac60a714126d4a5b60cc7fa138a12654023a00eb28d6c04ed6535b6db368cd656db6cda0ac5adba019e51ad8136794d6c1956795b6ab4d48ba29edd800aa76782760244fcf04ce999e09d366267acf6b6c07c55a8f04e800b946b60269729ad80954b95088c0002b3aa835090bb76cc0d1372e13c45cb84eb010ab45dad80a55a2edd022846946b604e1a535b012e1a56c6b15531306b7606c610684e6db36715e7f6434675b00fadc35adb000012902075b8684eb6029c6b46b602e82a939a326b618ab083b323ba687e716dbd60a5296107664774d0fd23b18aa488836090e68d1f163a6e02b1234114511dab37ff8e9340040003a4d00163468228a23a566fff1d26800e580a34284b31a98e934005cd3c76834000206a00b9f8001035005891a08a288ed59bffc74960020001d25800b1a34114511d2b37ff8e92c0040002192008d0a12cc6a63a4b00134f1da1a39e60004b6076153050000eb68012902a4d3c768d1cf30002590200004b2040000922020001d6b0029684401244040000493804d3c769a0a800012b8173f000205e00a5a04401445c53d13c76b9e180014973cc0009540800040b40173d2d0e200a4b9e180014504e5a49c704e82a0000815802e78600050c1255d24704a9200004a205cfc0008148022563a48e19d03573c300029c24131da94d8000159d00982412382710292091c33b29e000051154024c91c1294dcf4b73880292e7a5a1c4014900a9132470ceb6c327c9923865b6c2227c99238a74350000120811ef2a88e8000202e00926a5bdb4900004054011d2036827412d02200a709ca7a536000056745425279b0ba25a02200aceae14d8ddbd638400040340164b065c6edb19b30e56204ca6c0000ace8d08000804802c8a2a146e346000200e00b271555b4c0ceb6a884000401401129af295b00000a488c000400c01422600014c4d8dd95bad8c0e5e56b6303ac5a504eb631881a84a7b1a8396c0250e1a2253d8d4063a48a0001d33002968440129057829996ad1a000008770084532d5a68000021d40216519d4252d01100565a4a92ca33a8cce980000ace80000210a00aa1965054f529f29ab8cea53b00d8514059ecc9ceaa6a840004358044b9650747529d1800086900b0e1410c0f1a839d12d01100564650c083c6a0e7d118000865008985246c78d41cec618e1430ad8f1a8047473cc00097c0fc28000746c0097053c6825000012e8173f000217c03e29299a000004f139e60004b604000217402e78c0009e824af31534400004b205cfc00085b00e800009d8244fccd9c800010b20173c60004e415114a4b740e57149bca680e78c0009d0b9e300026a0901b7b59a1525e70cbc13ad3820978670349f3a77af0ceb2a8a77af14e33056294bc3c073a039e300026428964b4d006f1494904b40f68a4a486760d9b6d0c1252453a094000084100932394d0000027880000968235a8ed4d1000020f403a39b2cdd8a080009c88e6a54a09d00453b7bda6b351949d6f7b5800001444d00000a10b2e6d78276c6cc8bcbadaf0ceb62ab2b6bc12a4b618632b6bc33a6370800082d00b22936d78258dc600020ac02c83f536d78675b0636b6265049adb3708000827009a2c5a5b1328a5b66e3000104a013420454b624a039d000008230084a1e3b46800004108042820e3824d06b4a80838e096c1a2607020e38676072fb041c714e801020a08e194a6c0000ace8000040ac010fa0828238a7013a6cc1427039d94f0000288aa00014f6a54c0000a4813b3043c13a0115ac7825d4f2b58f0ceb9e600048604614000101f0046828467342469ca3a460004820522bbf64673464d000004e85cf180013a11d2300025e0800004dc172c5b1139a1cb9e300026c2692b9f800100a014b40440159000025a09e65162d889cd0119909a000080300b9e60004ac1250a2c510989cd031d73cc00094826516299d4c4e6828d1629899a627341c61e808472ef9871c53a0e9180012304e6f61c12682a73f00021c808000121049749bd870ca9273f00021b80a5a0440149000025c2a1d26f61c33a063a4dc448e296c03f7526c424e073a072710e0934019f72710e196879f72710e298c72d64c41c0e747143c68000049416500004270125cf14d00000918200002642000084a0296822009909a59e6a5a02200ac9a6594f013a04b2ee2e3322000254221cb2be2eb94e800004984000107404f0ed69a0054cb0ad04a73f2c2b433a0012c254b8cb62440004a44366584a9729d1a1000104c05d2a3379468d1800082202e11c00024c285c7bda6aa34200020780b0000244292c6bc12a48d1800081a02e11c000258a472c6bc33a3026cb0e204b18a6961c409d0c2689ded1a18cdb137824d0c139f6c4de196676bed89bc53a096844012b04b148541d1a06289d2c534000004c4112d0440131072f966b55194952de5809f7460a58c4830f3532b23dd18254b68c4830fbd32b27ba3052c6241879a995218c96f6d78674196fe48867473c18001544952dfca1bca653db3a13c1ce8a5bc3070cd2deda71c53a096844012c4040cb34d016304b012f5f1825819d011405ca34019568bb4d0250bada2e12f7460a58c4830f3532b2f7422a58c4830f3532b3a000012612a70975b45c665d572a5ca65d5f0d5ca74007ef16d177f4a8f78b68bbfa7400172ed1ba814a78745d70935ee8454b1890679a99345ee8c14b1890679a99345cf1800134400004d104e4ae8bae32dee8454b1890679a99397ba3052c62419e6a64e5cf180013900001390524ae8bae33a033882e8bae3268c02505d175ca5834c1205d175ca758071145d75c64d318c8c9c517bc658c641679c517bca75891a08a288ed59bffc722e0020001c8b800b1a34114511d2b37ff8e45c004a81468509663531c8b800b6c581120d12d110044901120acd8b02243621404fc68000127810968440127810f9a354b4088029e08000203403e2876a808001444640d0b404000a4902c68dd072a472a5a02200ae3ad428a3b746649a239342731c379c9a33b6c000014c4000384a005ad288d4889d0a239ed133b30144233f68a9d04b408802988000707c00ea20f1da96808802b2680a071c13b60350a07d4899d6cc0250f7ae12db184b1c0f7ae33a150940b2ae831aa5906511d2830bffe524e831aa5906511d2830bffe53102b2ceeb600003822004389f59d6c60000e078011427d677406354b20ca23a506fff1c0d00214bb3ad0620b3227106fac99d03ab14684a000041f010ab14d069840009e233a3dd604b6cc20004d11e947bac19cc36db69247eeb0a75b36c66c71da680da8026a30e196b600008909b63468228a23a566fff1c6a800800001445004826a30e29d86c000005242525656308ce9c071d60182b2b184676a2228b6cc64e65958c233b51114740000778802242b5e1a0000089c08d0a12cc6a638cb001063418a0001dda00800008940acd128529af78aa6234000014611a9de6ec00000a2235b69744413b02d3ace4433ad8c03f3cd66336b75f3c04e8049d1dacc0d54ce0e09d0295b1a94d0d400001361904d5ad98d49ca08d42760396f0704e9b302b2ad42598db1555acab519d60105ab4d01de05a84b181cd6f02d467438a10d286806d1a51a528059b43424d0d4226cda1a32a23a00008f0b1234114511dab37ff8e274004000026421c754d9b434a7662468228a23b566fff1c4d80098354f2f743439d3000022c2029b27ba1a52c0115a9e5e136340474608c964268c9ad9800020208060847f87504df8716d8c156630423fc3a826fc48e8043be737f521a016e4378e6fc088d6c0345db721bc737e144d6d80c83176dc86f1cdf8716340001044090c5db721bc737e2476c028c862db641c8c4e6f80d1d73f000213403340a0000e20c004b069a829d0c00084b0093b0d000011cc04e860004248052d1100473016c6812d0440133407c534154b189063531d37e0008cd0e78600051154940003a7c01000009e82937c573c3000292000014900000a620001d3a00a5a044014c400002760d06f8ba150000e9b0052d02200a220000139048f4f6b9f800107e011348a9edd0e7860005387940003a5c01000009a82549ab5a1500000528400020ec02ca4ad693509d39e1800146139e0c000a9092e14e93519d01516b7b9d466853bdcea536b7a54f529a496ab88ea33a073f00020bc0226cf19d425a073f00020b4021f678cea336554f19d4a77504514284d1a53400004d1232c00013e14658000263028c92dc44013e10f6b0d6a72000009d0800004c20496822009d0935260d6e8ca25a088026c258e1ad348cb00004c848c92dc44013212c6383425ac6a8eb3c63834671ce919780002b23f4e1ea026ce8ce027494465800026a084e52acd3400004f10000026608b2d358129a2232c00013105a58e5a6b0679c92dc4401396d8c4d8e53d9ac29d0d4aac535b188b3d59ad8d94b3d59bad80195669ad80c6cd604b61b016c6cd60ce91800045e048a5b22008bc0aad4e69a2a09b1db381294e11f0000a4929c2296f9100524a68ed9c09d02c63cb3832c036cf18f2ce14e928d141b471da224d000013c4465800027608374638ed1329a26800004e41059e31c768a99c88cb00004dc10a58e974ed153a7282bba3a6919600009d082d63b444b61cf0600056740003924012ad33d63b44ce073f0002168089a161405da2a7719600009e200002788d0aa54f382227600670c4644ce254b20ca23b506fff1d2be000a9d50af68a9d18c4a964194476a0dffe3a574001274ed112680829d3b44cb6c08b78a74ed153a02dac9da264d00db2d6df222a5a01b8e296de41139c142714b6f208823a1d0c00082e02d868061418d1cf18001390645000071680200002410292ec53473c60004dc10000137040001c5600d280000978259bb35a54264b9f604f2e67d60cea4b9a738333a600002b3a004b9a61c614ec0ea0c0009d08da515a98c600e741a9d31800136113b38c5c25444e98c000990e9b3ce31719cd8097316d8c5ca758000e718b8ca3a0e718b94e839f80010d81129ae7b4d60e7e000432044e6b1e09708803a00002489979ac7867014bcd6dd729d3141a2886946ca00009082ca0757e1ad36500004b8400004c85cf1800132105b7f0d096c00002542d0992dbf868cec3525b656434a760029a287506873a050ff0d0935b6d818290ff0d196ccdb3127487f8694e810e86b46b631129743424d6cdb11a504ee8479340316b66d8a71413ba11e4d01476310e08c13ba11e4d01c74e505c043e5dbca46b6364284a047975e0113756c6ca504a047975e0316db9e0c000ace8014504a047975e051db00051412811e43cbc0e3a0428e047975e0116c6220c51c08f2ebc063a3607a11e5d78391a6c19ffd08f2ebc062686c611947ff423cbaf028b6328ca3ffa11e5d78147496910040b8045c0a834a0d841409a34a1a00008be0212d110045f0128d28d025a088027502e2d4280d29a054a54ea21ad5244b4088029200001461a6a21add004b91441a12d6db2a000004f85271451068cedb60c6a964194474a0dffe3a3a40010c1b1a28834a76d81c51a49cd29d025a044014455c09e0d09660c09e0d19d6c000112c04025a08802630234482783465b6c049b4904f0694e812d044013304314e6aada5a220088a024a00010e40400004c410000027a0d2b46f152d02200a4b600008860296811005314b488021b80a5a088027c212d044013b052d02200a30a49fde6eb6d2d220086a0296822009d0825a08802720a242e935b4b444011f810000026c20000029889c56c768a9d6d800023d02969100431014b411004c8412d02200a229248bbb44cb696888023b02c013922eed153a6c4b411004d104b411004c4179847609e65b3026cf08ec13d4eb635009ed1126b6d8191104f68996db66c26f28827b454eb6d805c9ed1326b6db615821727b454b6db6c51821727b454e804534519adb506565d22b600000a22d000001421ae749bb60000026c2c4a964194476a0dffe3a2e40013ce62d20275b0c6c645e935b0c6dd08bd26e80a26f9ac023b926dc419d6c6a0af29adb0192097b5b6d80db8822f09d6db002af69adb6db1bf20b784b6db6cc64cf905bc675b035689ea69b031a429d20cac268984f93f5b6c04d9df03c4eb660617b3f4d6db1b09631e9e25b6d9b31bb18c7a799d0572a3a1a0d1561431a00c54d7629a029400004c41afdd9ade956a000009382932ffd813b6d806097f4690676da032fe7ab0ced9a19e25fc53519d98197f1416f29d6db3000004a8527527b025b6cc6000024c343a93d813a6db0c805c9a699b6c86f41e4096d03369a7d0790670d3e827d214eb6c1306946b36d90b1c35a6b6c0002060bd4000012613c4a383425e800000051129ca3834676db60dd016c8e0d19d6db3025f424d196db66155397d0934a7400a2a3599824e6a3a6b619b69bae61112db6d8ce5a7d730899d01215aa4941a0000207020041fc90c869a28000040a04dd610fc90391a0314d59bac21f920089a04a00001310492cdd610fc900c53a600002b3ad8156b292cdd610fc90147603086966eb087e480e3b6600001490000246081265a710570a75b354029c6bb432d9b61d59a71aed14eb6c01b4e35fb794b6c604892512dd3c1ce8163ac6093402369c758c32cd800009226889b69c758c5399800009480d2515533c1ce80858dab46b60c6bde36a126b6c60725de36a32cd9b0279e5de36a53a22801a506b0762ea342435b3613271751a3235b66d90b1ce2ea34a4d6054028638b50d0e5b006ec9431c5a86808eb6c00a18e2b439a022db6c103650c715a1cd031d004235a0d30108d68698047b426848d3019fb4268c9a19b09639fb42694b3628639fb42694e883629418737400c0f800a2206b629d18737400867ffc901a0001cdb00242c900736c008000e81d0005842b1b3f7c2206b9e41b15a83102404905270146500a859200e6c80111035b14e8c39b2005242158d9fbe1106b9e440d6c56e8c4070142c24020380a16120102500400039ae005286acac0204a00800040c600483629418735c0090cf3042b1b3f7ca21ae7906c56a0c40501000080a020001023004000103080142c900735400a5a4401023004440d6c53a30e6a8011e9e60856367ef9c46b9e440d6c56e8c4030142c24020180a16120102100400039a6005286acac0204200800040be00441b14a0c39a6004b365184d0bf0900a23092800051194e1142fc240288ab4a22842a1612010040400020080b42a534a309b9e440d6c57ee8c5261273c83629750629329c22e791035b15fba314973c8362835062920000146173c83628350629c2e7906c506a0c51605cf2206b62b74621f02e7a4836b141ec314e173c8362b50621f02e7906c506a0c53c1a2faa873c8362835062942e7906c506a0c51205cf2206b62b74621d02e7a4836b141ec314a173c8362b50621d02e7906c506a0c53418a8d154946740001491cf20d8a0d418a30b9e41b141a831438173c881ad8add1886c0b9e920dac507b0c5185cf20d8ad41886c0b9e41b141a8314b068a345d04a42c2402190296811005084000219024ce34d73c8362835062989cf2206b62b74621702e7a4836b141ec314c5cf20d8ad41885c09239c6813a042c2402150200008540842a6f2b9e41b141a8314f05cf2206b62b7462130273c8362b506213028a5bdba02542c240201e008000100f004744a8cd400015984e5142de120159d1cf20d8a0d418a582e791035b15ba31078139e41b15a831078173c83628350629c3048aa2de891035b15ba3106816c50b49008340b4e7488268c2000082c094e5472219d8ce8000288c2728a17e1201445539e41b141a8314505cf2206b62b7462090273c8362b506209028336d5a8ce800029309ca285f8480524000029329c2285f8480524e7906c506a0c50c173c881ad8add1881c09cf20d8ad41881c0a866dab740e891035b15ba3102812285a48040a06ba6f5096c013379d2209d04b40880298a1612010081d40002010273cad038929ed80c5078274002164b519a80002b309ca285bc2402b3a73c836283506288b9e440d6c56e8c424139e41b15a831090505f829209cc42c24021d402600010ea012650faf852453a0aa5a0440142142c24020a0928000414137e5502000292322c9fb7400d7bf6bf597fe13a02a0097ed467400014c6139450bf0900a62000014c6538450bf0900a621cf2206b62b74620c273c8362b50620c2442827f09d8ce8000288c2728a17e120144550e791035b15ba3102173c8362b5062042812675c2519d0000526139450bf0900a480000526538450bf0900a4873c881ad8add18862e7906c56a0c43150933ae13a0744881ad8add188222ca27f096d806fd0cc533ac95c0bf800d1d21612010be010000e488014a1ab2b0085f0087402906c52830e4880123c1a0000201b002859200e4780111035b14e8c391e00470d21612010b6010000e468014a1ab2b0085b008000403200441b14a0c391a004b1b0950000984088a10a682ba0b382a50d5958042c8044a0534736124b691004fc14b411004f852d044013f052d0440132c052d0440136c052d04401394050b090085700896822009a3009261f49a84a80004f41000013a1000013d0400004c9010000136407400004e3014a1ab2b0085500800002684021947a404eaa6b09d00009d829a00009b092a0f28fc978ce884e80004e414d00004c8476c91f92f29db60d86e8e3f25e5309d00009a829a00009a2d2822f25e5309d000099829a00009cb4a39379794e896822009f40a5a088026680a5a088026b80a16120109201049a314d84a80004f8400004f84a9286acac0211c02028c54b411004f2052d04401324052d0440134c050b090084500800002920b5a33740d467e6bdad000002888ffb35e13b6db0732d9af19d014366bc25b70d9af19d696822009b4092d0440131c050b09008390094525a0880261402918314d65000004cc1250d5958041b8040418ad696822009a4092d0440130c050b090083500800004c4125a0880260402216066fad8a82382241813b0193b49060ce033f0920c19d25a0880261024b411004f6050b090082d00800004c84647c19ad150599f0c09d896822009e82d9910eadf0c19c034c4ef04e88ac4b411004e6044b411004f1012a6bda6b359c00009f09b2a5e9af6b58000014467000027426000014213e36935e339b33353936935e53a61b035935e32db6cd8458835935e53a31b22d935e32cdb60000272cc77145b26bca758c4249af0935b3169249af196c7a6c494d24935e53819492fa531e0e74094356560101a0119050e529aa9292d0440139050b090080b0082040d95aa48000053184940002924b411004dc142c2402024020a103656eaa216120100e0101373a504b6c66d08b5b150ca29d6d83323d152825b668d1cfa2a50ced9a1612010fc0411398a192867410b090087a0212d04401324051724a681286acac021d80814e92d6842c24021c8084b411004c50113b3848276ccd044e8a8448676cc05d15fc248a742c54a1ab2b008660209729b092800052875a521612010c40400002720879a22ed424a000146100000a2200001461d21612010bc04000026e081b510b84edb1827b7b2a5c6761250000a63a9800004cc107d4c5c259b4395bea62e33982b7dfd32e53ba885848042501000009d082eb32e12db358e56baccb8cec32b5d3fdde53ad8cd99bd7db5e32db66d0e7d7db5e53b6d8cf2ebfb026873b09500009b8222b8a01cd549484e80004d414d00004f8486e22a92000014c61250000a4909d000099829a00009d094dc45d5484e80004c413309e26b6d800009f086dee7271013a6db0d883f135b6f400004d164847c404ed909d0000990a68000272d1b486b409d6c22b14d330626ab35b660612cd5604e92b031629ac00004f16c374d62cd6da9c00009a2646d358b0276619a45945833a66198e2cd34cd9b0f8e2c096cc6917c7160ce8314615286acac02150202e291126aa3290b090084c0800004c20481e45c5226549424a00014900000508485848042204000027e0941e45c52267410b090083c0800004f410b6e8b8a454b66f400001361189adf42e52273b3016b7d3eb948823a0858480412040ae42b8a454b6c3599ab805729139d1ddc02b948823aca10b090080c0840eab8a44c9a0000264284a80004c8442c2402010205e642ed444e5b66ce00004f1155314f32176a2208e13800013445282d32176a2218ed8627ca8f590bb5110c74216120109040ad90bb5113935b6304c32d90bb511045b631a9865b2176a2208ec25400026c26500b3faee91526aa109d0000990886799fafd2272a4a1250000a4884e80004f114cf33f5fa44e74213a000134464bccfd7e91045b6d09500009c85392f33f5fa4431d6cc216a3fafd22726b6d9b1d32547f5fa44116f59851b2547f5fa4431ccc463a2a8febf488a3a0fc0542c9007598022206b629d1875980256941ae7906c53506226c026c0a0001d6200800040f401106c52830eb10052a9ad686b9e41b14d4188990080002264020001d5e00c60a000103b00441b14a0c3abc0129535a1234944573c836286a0c4d205216215cf20d8a1a83133405d120d8a6a0c44b804d0589000225c02979535a126800009e319600009f0c64e7906c56d41899c0c6580002670319600009bc0c64e7906c56d41899602e9106c535062254031960000996032200044a805308a54d68ca68800009d0b9e41b14350626502000026502000026d02e7906c50d41899202e8906c53506224c03a000026480c480011260179d14a9ad29dc65800026b0274883629a8311220148800112201a3a20e14d694e92890a74483629a83111e0122400088f00bdb2a6b464d8cb00004f1232c000133813a441b14d41888d00922000446805e3b654d694b44c80004d120e70cd1531a0e664000272638fb68a98d008ec64e7906c56d4189c8319600009c8319600009840c64e7906c56d4189f40ba441b14d41888700a32c00013e8191000221c03182654d68c9a4b1939e41b15b50626e0c65800026e0c65800027e0c64e7906c56d4189ec0ba441b14d41888500a32c00013d819100022140304899535a52a621d120d8a6a0c441807512000441805ca4892a6341ce3d600008810084429224614c680473600008fe02329224613c334063a0d46f963c4096800000a223cf2c78833836db11ce4b71e214e8a83268c7883284653f0000a483429a31e214e8336c469a31ca5852db36bd9c4629601ce839e41b14350626502e8906c5350623780a240008de02eb4534e32c00013c4e9106c5350623680b8cb00004c606440008da030796b4d6b8cb00004d13a441b14d4188d602e32c000130819100023580bce5ad027600d79e596d0677943a241b14d4188ce028900023380e5629a6a9c00009d0843cd566b400000a229c00009b083d26ab0266426ce9106c5350623080a440008c2029d4825ab06740e38aac0973c836281a83159d04fa47155833800009cb63a441b14d4188b602c439338aac19d250194ab34d04c80004f121a5a6b025a09900009a269e5a6b06700001396cc6b3870d35853a02833d6049a0cc000113c0588e1067ac1960ce7906c5350622680b364861067ac29d72b1d220d8a6a0c44b0148800112c05dcc8a6800004e85e7028e9106c5350622480a4400089202f84c9ad3a241b14d41888e03ac4800111c05a584c8139a000088a0225ca5956419d8cc00004a84384a5952478a76d0000441010f72ae259067052ae2491e29d31d220d8a6a0c47a04e4deb808c9ac6600008ec08973937ae0252c6600008e40b2873937ae0253b08a50d5e560122125845286af2b00948222a45142be63508b9e92206d5b15ff8c4b173c83628d41896308b9e92206d5b15ff8c49c173c83628d41890c09cf20d8a350624e09cf20d8a350625c2e59e29a39e41b146a0c4910000248bdd18112a5b06511da837fff920817ba302254b60ca23b506ffff24a09ee8c08952d83288ed41bfffc950b9f1831235914511da837fff92505164b3cd422e7a4881b56c57fe3129845286af2b0094bdd0891aa4306511d2b37fff92617ba112354860ca23a566ffff24609ee8448d52183288e959bfffc9782e7c22c68d04514474acdfffe48c141e794f013a199cf20d8a350624431a3451a1ee8448d52183288e959bfffc962cc7bc31a69a0000012a11270c6812f746044a96c194476a0dfffe49842bf3863419d01cf28d33dd18112a5b06511da837fff923046e7c60c48d64514476a0dfffe4b13e7f9ed34663dd0891aa4306511d2b37fff92105cf8458d1a08a288e959bfffc9227d9ff1e0973e1163468228a23a566ffff252e7c60c48d64514476a0dfffe4a4013cff8f0ceb639e41b146a0c4a84124928d36f746044a96c194476a0dfffe498583a874969a2a039470904b600001497ba302254b60ca23b506ffff258b048651c2433a1b19b250c1890cb60c569e50c18914e8ca0df94682440004884661e7ed35b6c33bd679f84b6f58679eb3cfc674e3c679f94eb606bdfb468311615ff849a0c769857fe32d98cc6b969857fe53a0000e1700400010460120d8a5061c2e00a9605a1ad0bd0a382b60bb82898153e58168d000024b0200004b604000090a02000049901000025a80bc50000244402f9aaa9462c880009640a480004920522c1f52529e0000518529e000050419900012b814d000091c0a53c0000a3830842175512892000122811fd8a94f000029294f000029889a000121811d2fb374c1d3d3358cd91e79d3013ac94f0000298cc80009340a680004b414a7800014a1979a2b400000a232200024b032400025608000028c2d5669bb6662227947340ceca00009382940001214041e48ad13400024a0907af24d9a00012304d7ce4809d6c7174990002804028e45614800024902cc717dc9bacdb66254629ada992400024c241c3451812f400001444c9200012211e70d1460ce60c670e1be30a7580c1cf4c60cb0333873d31853a6d99b2b11468094e1bf88126b000009e2db6334437f10259b7a66bc86fe20ced80c7790df1558a75999b6ae1be6c60c9acd86608c3fb4600e5b6db6cdbe0208c3fb5219031d02e0bd78a359b6d8215e29acdb6c613f9bc096da6106979bc09d81cadbb7833a065a28d52821968a6ea00001361069ab4d6b61d2720001445a9a5356813a504b5a0ce8cccb3cb6812db189619e5b419d053eb4d34d99896d7ed025b336a5b5fb409d065628d67cac6715629acc9400004e858c5eab35aa8000029894bed604ecc3397d74d0676194bef778675b63625f6112096db19b2773ec22433accc7daf69a6d4c5df7b5e12c00001445acbbfbdaf19c611b77dded794e82b70f6bc65b6c336edc3daf29d0517291468c5282914d1a8cd39aa9354447a7836b48139b6c313724eb4833a063caeb4812cdb6d8cc0d552b6cfb5f063a300adb3ed351393580c3bb5b67da6a208b030e45b5b67da6a218e9b18aa9fb7f52340cc74a2d4fb5f1c9adb301628b53ed7c08b3300958a2d4fb5f063ad8659fb7f323435663da967edfd49adb6ccddd6a967daf8e5b636db4a0e5aa59f6be0474c315e59f6be39358c0aeb15e586be396318a3ac57961af8e75cf20d8ad41886c0ec2b12a5906511da837ff8e5b70004859200ed4058d52c83288e941bffc72db80022206b629d1876a02706b9e440d6c56e8c432050b09008640b12a4106511dab37ff8e5b500040003b3016354820ca23a566fff1cb6a00088362941876602b0d1c53a041b15a8310b8141000217029d8d21142f09009282744881ad8add188540c229435795804941450b49008540c9e98a6aa000012304e8106c56a0c426052d08802460a08001098164b4cd5200002932a600005248450bc24024209d12206b62b7462110308a50d5e56012105142d2402110336934cdd21142f0900970908a50d5e56012e11818d3012d550b09008340a5a02200ac800041a0757a4a0c69819d42c24020b020001058155250630444532831861e29d18d529650634cfca70270c108d30f839c325ca08cf187c1ce87408362b5062010282000402070b1468229d12206b62b74621e09142d24021e0cb471669aca000009f09d12206b62b74621a09142d24021a0b4a38b025a550b0900858200010b0754a4b28e2c19d162df2c4e38023b9e440d6c56e8c41c173c8362b50620e0b4c58b7cb11ce008e39e440d6c56e8c41416e7906c56a0c41412458b7cb91fe011d06685848040c1600010304902b7cb91c0e58339e440d6c56e8c40416e7906c56a0c40416c51815be5c8e008e814e1fcb91c0e4d1504a4e9c3f972381ca538450bf0900a4a538450bf0900a6212cd0e1fcb91c011d029421fcb91c01175a1421fcb91c031d004b3ee3f97238022c19a161201096000109223c7efe5c8e008e98952083288ed59bffc72be800231aa4106511d2b37ff8e57d0004b0692d11004460430a82c50d003c8459a34034f096049b29e000051154250a2a6cf09604a53c0000a48000052400000a6225a044014c40000143068b3c25813a2a25a0440144422d06584b065813c7032c25853a0312a4106511dab37ff8e56d00044a34eb4d6c00000a63ac6a904194474acdffe395ac001153c829ed027600000511020a7545c676d80029db0899d6c093fabc25b6cccdb18e9fd5e33b29e000051154e8250d5dac022427410ba480448567853dc32953000029200f8e9e14f714e8609c0cb0a7b8a58022ef0a0a79741ce86254820ca23b566fff1cab2000811c192d0d005f044824686254820ca23b566fff1caaa0008a52990f87dba232628fc0042681a822112643e1f6e88c98a3f0050a888d4e089321f0fb74464c51f803876d81edc112643e1f58e88c98a3f0090e800889321f0d8f74464c51f80385b6c0000139038224c87c363dd1193147e0121d300c3321f0fb74465d6a3f00309adb601a132643e1f6e88cbad47e00e16d8c36aae099321f0fb74465d6a3f0090e86e40052a1800b301a96a20079f30008000e5410004f98016548014606bac02f940293a00a0001c36a000bc50054cc1a00010748010000878c008000409b0010000e1b300052d220081360020000878600298684b4220095980200010f08016b016cc052171a12d0880256200800043be004000093480200004ac4010b014b9a1c2800012670052d02200a6e02dc1498175814f42230000aceaacaa0800126500545a0400050a05324c2e92896808802a4262d020002830322498d8446000159d0a040005020643931b2d01100564000014c601d0023a601387011c10226611180005674a0800125b005968100014b0641931bba800012a10049691004087001152242869804ca7c013442867818333a31aa5906511d2837ffe4396006546354b20ca23a506fffc872c00c68c6a964194474a0dfff90e58018518d52c83288e941bfff21cb00200000280403452c6241a6a63ceb80040003e46800443e41913b6cc00000a7e020000f916001208a1da4a198446000159d4b40440152112d020002820c0d0a3744b404401544548649a2804cb4044015934649aaaf0676000001e7340024935f250ccb42200948802000101dc0052d02200a3202d5753d0648a01301d4005a2192a8bc66746254b20ca23b506fffc86ec00ca8c4a964194476a0dfff90dd801000001f1f40020325b3bb4a65a11004a2c0108325b034a53a422600014304c54b4088028902485f854d29b00002b3a000014e8125a02200ae200010e540075e50361761118000564850c00029c213f7dd9b8000029380b26037dd813088c0002b3a00004a040154000079bb00099251dda5a044014f0435a257311113ad800000a420255215874889d8019ee3a44cc5ea58c48366a6415a0060f52c6241b35320ad0027a54b68c4836f4c79b30008000051d017a963120d3531e6cc00216483ba1292d02200a5094a451e2a9892d02200a30800001461d28f0f3766809fe913c09d8301f5227833a12d02200a2255108f3535a84f0275bd4384000413e006131e6b6000014446a724cf02768bd8952c83288ed41bfff209b00203c8144f0675b18000404b0010219a99e04b630000809200219466a67813a42260001445503290f29508980005240000292000000a620000142150f297402ba9a5cad6d800001490000053e04212c96504d1ec4a964194476a0dfff90c38019bd8952c83288ed41bfff218700327b12a5906511da837ffe430e0062f6254b20ca23b506fffc861c00c1ec4a964194476a0dfff90c38013a15e952da3120dbd31e64c0022dd6b5a4226000142125013f4ad690a180005310ac3627f284c286000144430f89fca33917cfe519d6c0c65fe5096c0d0419087fca53b29e000051154328240db6d4a7800014900000a4800000a108968110050841186b609d1a8968110053103235b04b4c64292646b619c632493d591ad8a7653c0000a22a8006db684a54c0000a4947b12a5906511da837ffe40e60046e8c36db4675c9ec4a964194476a0dfff9038801727b12a5906511da837ffe42d6004d8403236db465c9ec4a964194476a0dfff90378016e4f6254b20ca23b506fffc85a4009b005991b6da53b29e00005084961130000a182628000099300b12a5906511da837ff8e1370005a280003e148005e204a94f000029880000531844c0002820800005041d00001322016254b20ca23b506fff1c26a00080000296080003e13800445805b2a60000511850c00029c3a36292102132a600005268968c40123300480e9210233b08980005185975000013160100000f84200118202d66c0000818c00b4000028890c9020109a5202049d46046759b000040be0046fa10212db660275cfa10233adea230503f816b6c1a000014450619f8109d800004fd016254b20ca23b506fff1c24200080000f826001018dc604675b6039590212cc0cec92b204674844c00029c3cb10ac4a964194476a0dffe3929400131aa5906511d2837ff8e4a500054b189063531c94a00080007c0d0008ff542230000ace8ac28600014a150200028f02981a7fdd850c00028c296808802b2a0400051a060f343f13088c0002b3a4286000142150200028b03049a1f89d5402149343f33b041498559fa9db12d220087dc0081e452410b3f53a2aca31426817fd5240000284200000a08225a04401410545022e87292d02200a70a2f026b4135abc1027170af0419d0055a04d4b40440159d84000406e0065eb4102766da37397ab041067661c5cbd608214e84a0aa409aa626c2000202f00333520813b36d1b9ccd38208338c22e6e70410a7402a42d20812d8025942d20833ad803c1696d28cb6602805a5b4a33a096811005041000085f600290a228c6542230000ace92d011005484000201f0024a4858dbadaad4000096900a5a44010e78016354820ca23a566fff1c8e20008000014a1346aae304ec4b4044015458000439a0058952083288ed59bffc7237800225a044014612493aab8c33b25a02200acb0000872c00b12a4106511dab37ff8e46d00044b40880284249849d71867d6c541b1f018c13b66084aa0318664968c4012be0148400095f00afb1a304e90898000531d422888a8eb4850c0002888436e222227660000437e004112c29da65610df801490f7111133ad81a9135a22225bd0000002888472b4444cec00acdd6888a9d6c00579ba44cb6c604c1caf3748a9d6c6ab1384c6b5132d8e53c0000a4b12b984c6b5153ad82322635a8a96c613326448c35139d94f000028424b0898000538794290312cc6a6391340011e3baa53c0000a62000014c61130000a508000052874290312cc6a63912c00100a9df761430000a3089f495b7130a180005084e4d256dccec22600014c750025bbeb61430000a2213c91637130a180005247249163733a151284d12efaa480000298896811005315144bbee802da49b896697ad24dcce805a493712d4cd4926e677a00cd38249ba9db3004c1c1eac5c73a12d044013d816c28e394d422600014455a57153100024e809429302ca0e09422600014900000a4800005184000028a0a6200049b014b4088028a08000050605481650704e894c512d02200a18210a80c5941c32a782d3182b0c5941c53a3335865884ce0738c65865e8e0e073a844c000298ea08045941c32d850c00028884c5a08b2838a76cd800009a4080000f19e001792c2094a0381ce8631f81045941c52c60382129407039d36d52d220085d4008000098c08ca79021ca0e196f4000014452d220085cc0080000984080000142111de26ec000005184ee964a09d3625a44010b78010504bda9880012f8100000a62ce822f09d36013e51d6c000005259d7c1113a4a12d02200a08211417c542230000acea8800014c5509eb6f9b440000a23a4b4044015939f6be02736cc25136be0274a9800042b4013208dc33549844c000292600010ab004ca2370cdd1800042a40131369de04b198d18000853802fb6d3bc19d361829675b6cc1a830a0c89d3292d088025680800042a600422b12a5906511da837ff8e06b000483025340000264308b000099092d088025580800042a2004000027c2c4a964194476a0dffe381a40010c3ac0212d93400013c766968c4012a404aa8f28758046765100004d109c4b78042763512d18802528093f2866ba0129d12d08802518080004292005ab12a5906511da837ff8e06100046a405a6b302860a9011966d8952c83288ed41bffc702e80020da182a404a74d80001091004e5235a05a69b0000211e008000027424ac7f4b411953100002133800b4251fd2d04a740028fd034f44e76c000109d80109051d2080f44e746c000084e400823a25768252d8c13423c4166821ce9b000021350020e76821269b0000210200852d0a96ed0404583e96854b7682063a12d08802448089054c6c22c0002720c8a48504fcd84580004dc10000137040000267024b411004ce043e8446000159d2a6500007b33000a45085d12a5a02200ac80003d9880044f809b088c0002b3a6a0000f65e0011e65addb60c4a964194476a0d7ff90710044b48802123002c4a964194476a0dffe380ec0010f2f89ad09d80bea14d68cc2230000ace98952c83288ed41bffc71e080026354b20ca23a506fff1c78200080003d948004509ff74a896808802a8a15f013f13715a09f99d05d54827e6734bbc2d209fa9d08a4b411004c411e98a68151280003d8e80052698aa480000298a5a044014900007b1b000d0698ba02a0000f632001294b5aa312a5906511da835ffe416c011b518952c83288ed41afff211a800a5a44010868016a112a5b06511da835ffe421a00503cca5a13a0c4a964194476a0dffe38eb400131aa5906511d2837ff8e3ad00040001ec5400269bfeb427f298fc4f2794c7e6761160001390645079a29a351161360001370427cd15444000029c309b00009a83a1eacd3764b4220094820f96cd013a1a8e9669a8446000159d027df29a0276637180008238030c2d329a0675b0225b3404b604d92d9a0674426c0002788c486f8192296b0ac7247f01a40e70cfba47f01a4011d3000003d7b80056450324126b19b67e153140c914b331b14f1166501a40e740000405e00598176814b8d3a14000093100e20a1e051cd14d559645000041c600400004ef013428c490a769958405600607345524000028420000147061130000a3820000838400800009da0200000a2c08c490a769958405200687345dd545844c00028a0800020df002000027580a428c490a769958404e004d1cd35b088c0002b2a20000511a1000050c132512c66809ca1000050413207963340ce92f2c22600014e10312429da65610108013db088c0002b2a1000052869000014c551282e16840001461a40000511080e5c6d2000029240522374066e22bd037afe26e1c79f1013a4b4a0000832c00800009ae02514624853b4cac201300268559ac0000298b4acc40004c2060e4a1ac09a223d6ec35833b30000202600800009e82216e8c35833ad98000013b40580007acd000a4c70d604b66000004eb01a4d8d52c83288e941bfff2009002c0003d6580045b8e1ac19d1505562b000005243708000805802f9cd59bad86d02ab35b69585ac09dd61130000a30b2800020b7002189214ed32b087f8028e97b50a18000508690000144744b9274bc269000014938b18673794e826968c4012f404c1867378ca5e21f4a327839d0070a1e6f196c0c8d7c2879bca7795c5000041520041851079a00002742000026a0c22c00026a0800020a700200000984083e22a111800056742a69789bb000004c410d092c23c09db508b00009f08ab840004378062a5546c13b3000009d0821cb0b36c33b0c68296d4ed867496116000132101cd14d6c31239a6b5b30000098202c42ec66809d981763243033a61b84000430805f558a6bd40001048801000004d841cb566b30d2be5ab0276306f962610674c35a61ac096c370800085700ce2286b027429589cbca68000009b0eacd2cbdadb6c000009b40e88652c5e1347b1aa5906511d2837ffe41a90019bd8d52c83288e941bfff20d4800801ab6775b000040fe00416aa9784b008adeaa978ce83172f69adb000040f2004166b9784b6d8610b79ae5e33a84580004cc1314000097602f158d52c83288e941bffc778d00080003d3f8005e5ab369a84580004c4100001310594000097202000013d058d52c83288e941bffc778b00080003d3e80047333fc4b55000020cc8008097333fcce000041e80400000a63b052d6399fea76c709b00009b0eb527100014469a52c9f3fd4ec0210d6074df1ce9b109b00009e22b865f9fe65a000020c780081d865f9fea76316cb5c7a6f8e75a86354b20ca23a506fff1ddec0020000f4da00126b3fc49adb18c00004d123946b3fccb666c638ce51acff53a608edf9fe64d3600753b7e7fa966c335dea3af4df1cea11600013a1a59142963120c6a638be40010000f4c200139a54426c00026c24c40004dc187ce2a930898000524426c00026424c40004d41a3e7174213600013c49880009983c8e735b31bd11d28ce02731908b00009ca528824a19d6a10800081900c0229a0000134581b3a813587340001390469f50204e9988bc09a6b66c63a3af04096cd8dd28ebc10274000020b380083194d4226000144550000202c022f78dacc850c00029210ddf68c13adb00002039002c4a904194476acdffe38b6c0010493d5c6096d8000101b8016254820ca23b566fff1c5b200098a13d5c609df14000082ba00204dffa359400008010088a000012d060dd8a680000990c22c0002642000043f01000013e1000009582dcbb35a1500003d1c8006025e7b02740000f46e00112f2cc20cedb04880009282db2f3d9f99d000021b80ea0000123058b5e69a660c0003d1880056392ef025b362440004b86357e4bbc19d6c1220002542dd474b4d6da8488000930efd1520942230000ace872fe8a90cecd99625feb96914eb006d45152196c0b09da8a2a453b4a14500003d10800602d94680001261847000093080000246080001e87c00233db69a422600014455028e7360964286000149086ce39cd86746028f3cdb0cb60d8e719679b619d04a00007a1500088b6da3598c508a6c1268c6d91718453619636ce9718453619d6c00010018016254820ca23b566fff1c54a0008255bffa34d81e26df8934d80cd3e26df996c614d3e26df99d0f0a30b1da3422800021f20080001268168a312429da65610410060fb0a3824d000009f0c22c00027c2000087b802000049604000027608c490a76995840fc0139fb0a3865088c0002b3a000013904d42967ec28e29dbd307c96d0604ed98397fb430676db3400013c49c98d52c83288e941bfff21d02aa9655c1913b6a200009a209e8c15c1933b632926354b20ca23a506fffc8640a765445064ce800010e900400009682a5189214ed32b0818802d58a6b60000136135145566b66cd095d155813b3023b4b75833adb018a443225b61a1000106817ab45221933a329d26354b20ca23a506fffc820a00215e534844c000288aa000086d8020b72f6a1430000a4827afdcbc275804d9b5e12d834600020302f5ab66d78ce8000040fb0010335ed34db6099db3bc25b6c65276cef09d04531aa5906511d2837ff8edca0010b328d250488000970c30a799849a0000278c22c00027882440004a876229e6632d00002077800812e229e6653b022a229c1d3073a09100012c71629e66326b6c0d3252c53ccca5b319422965784c1ceb6015ecda35b1b12870afcc64d1b6d993b10e15f994b68000081be00203a21843d3073b00074434dc7a6011df60504c1a1440a30dc856415f82a080010ee0127634000095c08000125c0400004bd014100021d40296844012f404d9a00004950125a044014504a2f8abb54400024980b28a5741b0baa20001288108066c6e8cd03059009cf48306b5a0cec330076ad3f33bc3931ba4170637412073c3009e7aa2d19d94f0000298ea0000253808043ca54a78000144400002888000094a020d0d8b2b72880004a301047c4ded09d000012840418f3e56b22e4b3ce50ce8d4a5000079970008c654a6c0000ace85010002888eea58db8c6000014951a74918274019b8ed4b4044015968ea3638276d8049d46c50233a0542563ffaa489681100525458ffee8024517e25b6da0634853a4cac210c0341a88a2fccedb006a230dffa9d0850e0a8200041f8052d088024380b311468338ac88c45341800004d417ca4c63cd4cc14b404401596aa29631e04edb36c4a964194476a0dffe3b438005a6a12c63404674558952c83288ed41bffc710780026354b20ca23a506fff1c41e00080002234020001e5dc002258c79f99cd25bf33cfd4ecf4645cb1ab8dfa9d2cfd9e0ce83328c38704b1a81000268bd3fbf1870e19ccdcd4630e1c53a0cce0cd69a198968c08d04b6b00007965000c85f1811a19c3329a30235f99d1140ac451a04a0000970c73114d2502500004a8749626aa0da4e8000298a9a52588133a600002b20a100005114fca9eb883349d00005274a18ac419d0000124405963c409458e58f106740b8da500940d334d00001361035b28298096d64496505303399cb2822868a740234a0afb8194a9a5057dc0ca740b545340454b54d6acf2aa027365c3a711821ac00476a144100021c80b63448a70b73598000086a024bca44ea2b3000010cc040000298800005287488fa9b9869476838276c6c08ed050233acc3534e9ad6d9e8c9d1ce1a09d418670d0ceb6db0aaeab496b36330914d61209d6cd8d919d1a2412d9b1b6a33a3448274605dca5346250a4d95ad0151ca9928271925ae74a19d8952c83288ed41bffc70d88002095337b4674009a8814a09652a20528274c0c998ca69835683d8dadb00002442c35b253c8c13b63605995b6718675b3636c74f192412d9b1b6e94f192413a0a2d6228d0ca50820bf8812686000009b0b50aa0bf8832f41255417f10a7016caa87e558039d6c331aa5906511d2837ff8e195000417fa5ad882e10c58d8c6a964194474a0dffe3864c00101aff4b5b105c228eb66d98d52083288e959bffc70c880026a1f4b5a90f82089ad9b66354820ca23a566fff1c31e00098afd2d6a43e0862d8002abf4b5a90f8228e8c0594b5a70401391a31819a5ad382008226b619b218d34b5a704010c5b0cdb518d34b5a704010c74052c62418d4c70c18002b0d48b14a96d18906de98f8cc0054b189063531c302000c54b189069a98f8cc0040003c74800463594114000024e092a18a6800009908000027c225a088027c20000494125f0cd4f1d484000918296808802b28596f0c04e808a54b68c4836f4c7c5600232ca4860673336d96f5eb067400000254285c334d0609919618096329232c3013a00000258971a2d346c721000248936fc48825b1c8400094b52df89104e8c67c8e51a3192a2d1da6ea319652c1c12a20000511a4f0000288b4c692ca58386763188e59430e1c53a19a460960e196651c60960e29dec15c81400075d1000a5a44010720178402c6cd01120d185060a4200021c80a7b6680890d0000442040000882024b44401104050800086e02e4f6d9a02a46800008f824b411004c41000086a0211486a629a000023a092d044013e1000086602000013e165321a66a5a02200aa200010eb801d5412c29809a62148189663531c29e000922585b1b998dc0a5a08802642000082b009a44b0a769958415805072c20822663502029618c748a9d000710de8c12a4437a304e800008f0800021280894db72b4d04e00011a105c436a504b496910040f80400007be600256c36a50cd9b61b4d9229d02da063049a6c013f6818c32db013b6fda06314e821000105c078f143422813c78a3400004b8425a11004b8478a3cd340094718a3c096b2ac486631478339b8ecc628f0a6015e3147853a06618c51e7e65800040701322718a3cfd4eb337363cd1a18db74b678126b6d5a5a44010fc046392f4b67832d80000288eb4b488021e808c2857a5b3c29d80415d2d94481ceb66c64bd2dd328a5b6ccc982ba5b48a039d08400042e078b1434000021502d148d8d0000084c0800009582a29a88a680000865c0092d2811d135b000004c41d1500007877000a40f8d1013b601bcf8c9070cec631aa5906511d2837ff8e10b000407c688fcceb6000013610a40c4b31a98e1090004888d91b896d800004c84290312cc6a63841c0012823646e274005d8ff0889421013444b0a769958421013a63fc22676c6300003c348005c298e11d22a74c000107404625a8801ed8800cdb8da68d985d7ed46096c18737356a304e808a194a34000041c112ad5cad34c3067e554a097a4b48802088080dbcaa9433b606cb16f2a9b2453ad80daa063049a6603aaa0630cb36c06ddd550318a75803b7be8d013eb5b8934d981b2d7d6b732d98292d7d6b733a035941a0585204f36b0c86871400008a408909d85ed580e468000024a08000113814b42200928208a7617b560044d0a928260d14ec2f6ac018a92000014c44b408802989441a29d85ed58031d0a92d02200a2238db64d06598a7ac6db26853a35091b6d960cb344cd636db2c29d80b50db0e4e03011d6c04b422009224446db209614b6c04b42200949411b6c825853a0000089820f2b5a34d94098df2b424d6000013212a166df2b46585080004f127c39b7cad29d6c9458952c83288ed41bfff2145002088cdb551da52db2516254b20ca23b506fffc850c00828336d547694e833135b65f5a32683365ddb65f5a52db366d8e1576f3f1a0e746254b20ca23b506fff1c16a00098d52c83288e941bffc705a80020fea1a184d42ffa34332e709f893412d02200a10894e3ce13f32db7a000014c550c6a964194474a0dffe382b400100007abe002d10c79c27ea76d818952c83288ed41bffc705580024b51003d5d001490869ba30f8e76db009210d35c49f1ceb6d8312a5906511da837ff8e0a70004498f3ee57ea5b6c1b12a5906511da837ff8e0a50004a18f3ee57ea74b900a0001d464002948058db3a848340000416e0060405eb0148a79adb3a94868000082d400800022fe00800023d2009880a519edde6a0e468305000045f4010581518143c0530867b779a8044d095450854c800117b0056166200026080a63a10cf6ef35018a988000050c100000a7829900022f200e80000512066200027f031574219edde6a051d8504000288e84c543c8433dbbcd40e307d34809d294d53100013c818ee2b66f40000265c020000ffe400522afb9bb6000009950080003ff700135922d09d6cd800004c98040000ffd4005a46e935b37a000013220100003ff3001154da404edb00a9bd968ce8a84c40004da063a8aa080005242616f53740000027d402a801ea6b629000014104279a0ea0275b1800007fce002d00c608896c015418c1133a0659880009840fe22a38600e8aea8263c4d8e0802d16208bc26936354b20ca23a506fffc822c00ca6c6a964194474a0dfff90458018cd8d52c83288e941bfff208b00309b1aa5906511d2837ffe4116004000009f6020972cec6f40101c5f0444e8d422cc40004dc1f7c56821e1df360bddb018ceb60000236a00aa08246f9ad800008d980200001490000029894246f9bad85451bcbc25b000012ee010000014900007f9a002f0ea37978cd26c6a964194474a0dfff903c80194d8d52c83288e941bfff207900319b1aa5906511d2837ffe40f2004004450644b5b000012e601000007f92002f026f9adb4000097100800003fc70011192f809db6c64e8c9ed18674914214b859a4a6ead800009b82650c5220e194825445b00001350400001421000002820e9271c3290cec0000298800009d8219cf9810275b00001310452a01ea6b6c313e5075013a6c153d22cd6cc08d3d22c09d366c08a9120812cd80b34890419d3663000079f2002b88335b000013610c99c41813ad800f14d36039e3cd6cd0000098a02247a78f027601e9e8568ce8ca02290b694d000004c8435000013e12f7b5a8c8c000159d0000027d02000014448197b5a09c18651d9da19a3d8d52c83288e941bfff204900337b1aa5906511d2837ffe4092005b83d8d52c83288e941bfff2049002000009e40849aceb40c4576b4d3601295b412c00eadca56d0ce8009b51d340049d9b1112cd8000013681101cf66c44ceb652825db29ad8000026c26a336b6d6e323000056740244ad8d82760609550a6c33ad80b34ed825b3a100009c822bf9a76c33ad8097db69ad98112b5ed825b30ca47ec09bb3e39d8cb00004cc131400004928058952c83288ed41bffc7489000a4500007ef6002f207fe9b1960000988200002620a94000092300b12a5906511da837ff8e90e001000009b820000fde400440ffd695128000798200225803f89d86254b20ca23b506fff1d20c002248080fe676d07a745a0fe6760408dad07f5349212c01b5133ad8c15e103f896c6527200048a8047fc840fe674c000091300800007ed20025f01fc49a666191be03f896661ba1be03f89d3c50c158952c83288ed41bffc77fb00098d52c83288e941bffc77fb000a963120c6a63bfd80040003f6300139a128e2cc80004f414c40004c1014fd4c400000a2833200013b0753100013f8174616820001445a27b9d26f563a404e84c80004d41d53100013c81fdc5690eafb9bd5577013a2a008dd26b6000001491ae6d20274db003650604b618da4d365060ce84c80004f14c40004d6077115a08cc789b8b971013ad8628285230229ad8000026208000013181a566ca04096800009f0854a5365020cecd02194d6c48214ec00002988000026380e84b99dcef29d9836d19531d9ba44e760ca55f67667839d6c03ae67476c32d9814b99d1db0ceb74a0c6a964194474a0dffe3be58004429931824d6c00004d8418d52c83288e941bffc77c9000ea33932630cb61a659c99318a760028e2693ec0e74019c992888a961b02398e2698844e75b18d52c83288e941bffc77bf0008414c98c3269b004a05326314b601b280cd2301ce80000407e0056164519a4ad80001101006958d52083288e959bffc77b70008000026e0800078d2003017c55316f400008ff008000051858d52083288e959bffc77b50008000026a0800078ce00217df377ac05ed830276d98225ed95b433ad8184df35807ee497c04eead800011ea016354820ca23a566fff1deac002000009b0b1a429d265610188010bcbdad00bef2f09d80af3d5e7794e80026f2f0960273126f2f19d6ca500001e298008a2a6861ac29728eb4c00000288de570444eb357044ce80a49a08897de49341133a00cefb513268007a2677da8a951a2677da8a9d8cb00004f8795450a40c4b31a98ef1e0011e3ba9b19600009d0800009d08000099824a148189663531de340020deefad08cf00004d853200013104a4e2000298a74b78dc4e99596f1b99cac60de3753a04c80004d844e0cadb895d8656dcceb0014bbe9a061385526e2599bb1549b99d6f5148189663531ddec002012efa6804c40004d1769449b896131000139ddca24dcceb6613b5b7126b6c615733b5b732db1b14b99dadb99d0a8538e51a722f8a910002268094293c5041c1269800009b82000027a0a4400089602628000098c09eb141070ca6102d000043bc016bca12d62820e29d0ca58ad13381cedb008252c5d9199c011d350000249020000782a0024a58a10a889ceda44800115601214b14ad95110476331894b16edd95110c76d8ccd452c5085fa4411c0d452c508140273a000013104c00010df0047494b1890666a645180456287e8714b06d88c958a3e8381ce983879269a6184fa472404b0cca3d239202743560724d346c19aad0c9012c64100020c200b1b13b43240ce9998d635d9a6989598eb37b025a5565acdec19db01a659c337b0a76cc025ac327b0a740d2b34d5a194cb2cd6851c0e759462b12a5906511da837ff8e762001040946a5000048842440004841868202d35a500004b109100012e1db8201094a8760e5dc1008ce052ef3990253ac0a7c05a3466191e6f80849a330db7f37c0465b630992bf9be0253a0000215e008308168d604ba102126b6c610f95d081196d980e53cae84094e8560a8163b434f05360a09c163b4680001234040000499016c28c3828e093412a4578a0000fa0c0052631c1470ca988000028e08000029a0e80003e8100114e31c14714ce8c6a964194474a0cdffe487019518d52c83288e9419bffc90e02d7d18d52c83288e94186fff2888a31aa5906511d2835ffe427401298c702b464e76000048501018262322740e2aa0000f9ec004811588716026eb62a049d6754930895271913a1518134c644b7c18d52c83288e94186fff2924189a63267406534411932cc276c4d104654e83500007cd60025695a15af96b766518952c83288ed41afff210a00b12a5906511da837ff8e6ea00108497c5a13a5298952c83288ed41bffc76fd00098d52c83288e941bffc76fd00080003e650013fd5a0000840802a40c4b31a98edf6001d4069ff76d9a0000050849788dbf13b6cd8d52083288e959bffc76f700098d52c83288e941bffc76f7000e9a012f6df99d00001fa70020d0b5113a820001490d8e8bed44ce835308c0bfea8899ad9013f133220f2b6fd4e82a69dafc4b6d8000052418d52c83288e941bffc76e9000885b13b5f99d0c0014ed7e65b618d52c83288e941bffc76e5000801014ed7ea74a5490000918213918a68000026c292000121075181551812d0000419401025055460cecd98c89282a873629d0cc6440738630658631c0c20e70c614e80cad19a6b0371455aa0d2072ccc2438a2ad50690047418db2306482468633497e3064864d05432afc60c914b01d1757e303481ce8c02bf6d41a40e58c60f6bf6d41a4011d0574192091a000001f15800acd2e83243268d41b51a5d0648a544742e514ba0d2073b0c6cca270ba0d2008e80b128dd069039604eca251ba0d2008e8000109a010e0562055c341828000221402460a78d1450217214469229a000009982000009f820000277034a32f926a8c3a00008a9008000049d01d4940003e1700178cb7920274000024d80b00007c2a00232de3810676c19cb78e76314e0000451804d196fbc32664a80c94b189069a98fac8010000f83c0044b78e0099d60c37df3c204b4000113a0100000f82c00469be78419db6d812d37cfec629d00c6579a68c0000091603a886f66f025800001224040000288e853bd9bc19d806f89decda0153a61252c6241a6a63e920046f6550c996cc524c6a964194474a0dfff901b0045324a864ce852b2514d3507fa694d68000051107a534a04c04c0118a433d2833a0d872d2812d8d9b291cb4a0ceb5020d09a6b361310001345781070812cd84c40004e6981070813a0000100700401fb1824d660b90fd8c32c66039df21fb18a74c1518a68612d5519ad0c352aa302718cb382aa306742456276928d0000024e088acc5bea4126b6c000012d0756540c65bea432dbd000004ac100000a22000014210a7196fa914e3363319672e901ceb6c0632df1e32a5b6c366b98cbf8f0c9ce860000123041196fa70152db014c65fc380273a18452e5e690c9a199652e5e6914b6db33084a296564901ce833bd2d1adb33084b8fba432698c6e44b8fba452d9988c6517b648f8e7422c8a14b189063531d94c0020001edd8009c6849000097092200024e0c34314d1289200012a12440004941cde19ad0000429804aa963120c6a63b2680044bb86027029779cd8676db0c00009626a977c422675b61b6239cf0c04b6db6cc1f7e73c3033a3040451a039604d35b606000049122a4b0204b6db6cc1e8e92c0833a00002104020c651a0d84caf8da68d9876f5746096d98d25a8801ee700269f574619cc029f5767794e8b140000f664006066ffd0d1140000232080001ecb80092d31afcc8d0940001066010152d31afd49a013100013c5bb755cc69f1cb4262000268e19baae634f811d80228eeab98d3e0c740155651ad3e3934010b155651ad3e04580a58aab28d69f023a0116fe66bf5234187ebfccd3e3934d8c41efebfccd3e045b0610d5bfaff334f831d000007afe002669435821531afc48d35000040c80404c6bf126b304c40004d16ef531afccb3309880009cd37a98d7e67460428d35f993599b0254c28d35fa9666c29530a34d7ea740e39435b04509afc768d61b1afdf8ed35864ac6e99f0e096aa000080500809533e1c33b6c60a72a63510e29c072a62c98e29d6c1b185f0e1961b07a3c617c38a741817438246b604605d0e0935b0cc981743865a000086a0204a9817438a7032a60524ce073a44141182c96834000103c0498525a8801e9b00305e4524321a0c288c00040d015f6c5e45245234000024103ca23000102c05db179149149a00001024041295a6cb9152072d9a00008ac08a904134d9722a4011d8000109404009a6cb93c0e76d804269b2e45b88863ad802eb4d94a9952008b60c28ad3652a6548023a02950772e45481c9a1a82ebf4873832a23a16b7e90e70a709cb7d7d19c01ce815f1e10e70a5b035be708670073a0d8a430d1864d66026934861a314b30652934861a314e83815268d00bf483481269a81e5a41a4196c069659690690a76c181d28a482506039d001e94b741a429601a10e297d0e5e0023a012f2868062a735ed1ad832916dcd7849ac00004c8400010b815413db9af196db14400013c45f2e7b735e53adb000024c2148189663531d6b4002404f6e6df752db600004884290312cc6a63ad58004a09edcdbeea759b180001e88800b85a4d2bc64d3608ada4d2bca59b0c6eab49487839d6181cff3bc246b0c397ff9de326b6c18923bffcef296d836a48efff3bca742ed283405dda50d1450b0f6b468000048c10a5308213b939a022686a000009b080003cfb00149c84109dc9cd031511000004c8740001e7c8009fe42084ee4e6828ed807f2104277274d91c75b062ae42084e9e2734145b61b1af55908213a789cd071d00108213b939bf06269b05308213b939bf0a2c04d8a61042772737e1c7404c09d9ee4e68088d036304ecf727340c4d031f4609d9ee4e6828b619888b74609d9ee4e6838e85602abc0546c1a000040a4014702800042b401d86800008c5008c2860a020566050000f37c005231a0000230c02000048204000090202000025f80a5a110048101000024c4020001e6e80084314d0a92a420004bc14b408802842d166e8e19a94f000029329e00005314c4000968329a5b844014c529e000052c1947318602741a620004ac1729e00005241242e58602549484000948296811005247ed72c3033ba86988001270529e000051414c324860254446a4200049411fb6490c0ce9880012305a53c0000a083475c1243033a1a620004841653a6c92181969a8e74d9243053b7a0000095602274f2968541ced813a794d45ea011db33319d3ca660f073a000882c92182948a0434d16c90c14d2580008a500ce580008a5008204b935a0000228c0210a4b422009040910284728d0ca229a2a7c729a000004c8400004f8496822009f0800004ec17668ed4f1096808802b2d24b9838276344b4220094820971011c33b0052e202bde53a3525a0880278983a3b4d0c13ab1c1c12c653563838275b010a8ed343519f141c12a221a79be283867063066f860238a758189d045070cb661252e822838a672c00044280632c0004428064800088500be58000885008412fea88e29341c2be1710505a51a145b15210002450227ad29a000004cc10000139052100024302ca3cd2d6a6e08d1525a8801fc2009ca68b4276c6b12a5906511da837ff8e3460010c12d24768cee9393c8952d83288ed41bfffc9683a000012a81194b00da33b0296d1d06d29d0c25a8801fb200bd572d09680037aae5a339b7a00001268106d18d72d29c6c01b88d71f6839d6d80a12d69ac064b51003f3c014ec25a12c31b64d4bb0968ce82420004984c7cb5a69b000084700aa6254b20ca23b506fff1c6340020000482046d7cb425b00000292000025898853e5bf99d1b02fcfdbf9966d8114b7e7edfd4eb6312a5906511da837ff8e30a001166dfc48d03a4c4a964194476a0dfff907a016254b20ca23b506fff1c60c002114c02f666dfd49a07498952c83288ed41bfff20ec024ac4a964194476a0dffe38c08004000027c211f97632d7c08b4e9312a5906511da837ffe41c80496a2007dd802671f97632d7c18e684738fcb109cb5f0a3b0738fc23884e5af871d6d80cb1f976335bfc18b5d26254b20ca23b506fffc8310092d4400fb30041d1f976335bfc28e36db6261d1f962139adfe1c74025a8801f5e00a2ec65a6a27269b18952c83288ed41bffc7171000812717632d3510c59b009a4e2ec65a6a228e8000088a02c4a964194476a0dffe3a7b8004c6a964194474a0dffe3a7b80066140003c5f00118d01851e153b34000004c20496822009840800004da0769d30000159d4b411004fc11ab2b1aa4106511d2b37ff8e9e200131aa5906511d2837ff8e9e20013140003e8c016842167a084b4044015452d011005484d6254b20ca23b506fff1d3bc00296808802a20a5a8801f4200d137d26eda5a02200ae26a1bf25e13a2942ba4b6b866f099d30000159d000013504312a4106511dab37ff8e9ce0012ac4a964194476a0dffe3a7380052d0110054852d4400f99005c4485db330418952083288ed59bffc74e5000b52d011005711bd90b84ce980000ace8000098820312a5906511da837ff8e9c60010c42eb84e1a7000027c23bc10bae33a000027420a84ac4a964194476a0dffe3a6f80052d4400f910066a794766c21a6a448a0444ce980000ace80000990803588c889db00001f16008bfb23226674c0000567400004d100710e9113b601496a7f0f3510c7406253bcfcc9a36da8c76929de7ea5b6d00000a223eb499bc1f1ce6d8077ad267f1e7c08e9b60da4cc21a7c72cdb01eeb4998434f8119cb0001150632c00045419200022a0be580008a821c9a7565fa93611c00024424a00010d40414b189063531d314002b6a0e8d1d252c6241b35321980c92a5b46241b7a63dd40152c62418d4c74c3000c94b189069a98f750040003c2b0010cda01126827252c6241b353218808eeeb36804ca8e9c94b18906f3532529c94b18906cd4c85e023f6eb368054e904a96d18906de98f6f005052c6241a6a63dbc010000f0940044e280448d00ec9ce2804c9a0075dd39c500a96830d74ce280139f0cb2e671400823a019b19434a85069b8da3522850a0000f05c004426a3049aa81288a000013704989c26a30ca920000014c4000029c24b40880298800009a82a22709a8c33a1512d02200a2200002660a169c26a314b3094b984d06039d54094000027c289c26914452d800002924c20004e849d14c2691881ceb6c615cc2691881cb6db0c4df5cc269188023a005384d2678a5a31a356984d26f039c6b79cc269378023a12d044013c5a8c269b1c3268304e5c12408714b194cb824810e29d6c60012408502526b6c05d9852042810e5b618a59852042810e7409425824893f3268000009e225a08802789ba09224fd4b6b14a57429121f1ccc20004e49a5a1880272766aa14890f8e74061024b745fa935805b0a4ba27c72d8c098ed8525cd07f063a30a065c680001208104517346a6500007f84008f22b44b4044015900000a22a327e4dc000000524d39c4413a0cc58a3b5b0c1359c41c13a0612bcbfeb1a8bcbfee803aa4534025b4549ad2a09515204e6549513a0c714ec184a951527e674c63a823e90259e94e08fa419d8ca40479e65fa9d055e28d012af14d0319125af35b7b388462be518051c137b3886eb2be518071d02816e0d138283b8680000465010105b8d0115a2d4292334000004f8400002760a5a088027c20000273021a323000056744b4044015c4d446859d30000159d00e68cd8684e06451361a333a600002b3a0540ea2edc0246885c2760000004e41d0bae13a0a528505a535b66a1ad695b6d000005110f596b76c1894711da13ad8609c7d6b5b60d50fda13a312a5906511da837ff8e85e00131aa5906511d2837ff8e85e0019147f5351930000531d44b4088029c2728ff5468c0001444d09c54ffb1a30000524181543f13aa807452ffac0000292198777527e2746088a93f12cce54549f99d01500bffd6d8c19770bfe275b6300baff896db3311270baff99d07a54b68c4836f4c7c900a963120c6a63a0b8005ea58c4834d4c7c9008415355011c882db50152a4c64c000149014c882db50153a069c43b2a009cbc74e21d9500411d68a1d71a628000095822e6800004a4125a044014c4d4bc8aa400012704d09c6fc9b816f9013a000009b09a86bc22ed4c85a00000a221bf085c270305f9ce5719d0034566ab84b04e4eb355c674609ab4534c311d3569ad18cb39ab409c310129a7420d0e741148a340222914d0094549ac1225454813a28feed0d18a1347f768d00001210496844012104a3fbb4d025a044014c4d4b11fb825a139bc47ee19c0b788fdc53a02a0e23df2e32d86332ab88f7cb94eb618c711e3975ca586d8b3d8879cbdc39d66b1ba6b6191ad9997298dd35b149adb36db6add486eb76072d9b666dddeea4375bb00474685360d03b61ba2836379451528c80012b0496a629b19600009d091960000998290800129048ba5a66b400004d8400001310528c8001270469e54c04cb4044015934e78c14c0ce819e5ec5c664208d10e7963175ca638a2876f70e740c8d79a6808d2c77812a3cb1de04e804652a4d34059e9a4094e96a690274051a28d184d8234d34635a411a04a5a02200ac9a72d208d06761a0cb482d4b94ed833229209d2f70e7510a091a4a0d000041e044b488020f020357a4121a12d08802520a4513d1357a4523408a1372f8b6e901c9a000004f844b411004f855ecbe2dba4008a5a08802743088c0002b3a540000918225a44010381d4d053d97c5b748031c96808802b2968440121046000102814b404401545132de38306760a5bc1090ccf1d12d088025422a40cb7f2113380196f7d908a996f6c748a9d02819669ac010b68258096c014b6825809d0ca01728d6c0645a2ed35b30c4dd6d17096cc6b2cfada2e33b024e8c768b94eb6005cbb46b6608dd175c24d6cc63b5d175c65b3d1b28e5b5d175ca7663110a48dd0bdc39d005a506838a2b4a1a0260f9ad091a0a54ac7cd68c9a000009b09a800022208404758f9ad294c87400000a2200008f080a8cb1e61a0e70196a32c7ed468047400032c7880b41cb302254658f1016804759b022562839ad29359b06852c50cc341cb6ccccd4514b14330d008e802a5da1ac0660e6557191ad981a87914e15aa9e9e389ad9b1898f07914e15aa9e9e48b6c66c4593c0e42b8d8a9d1e163a4f80ac690a74b2b078fc008fc02adc02b8e069d80a00007ce802c690a74b2b078f400800078f40080007ad4009c1b0828c690a748cac2388080007cd803882ac342240008be0362860a4f8d08900022e808000129058d214e90cac25208000120405f347c06000288aaca00008b6020000819802627915f018000a48000052400002842c690a74819585084000116404000103100544f22e9ab1a429d2065614c40000817802412ded6890f925e098255e404e8f80c000508494000081480244ea2d6c000014c5b07e000409c0115823f38882767c06000288a080010250047c030001597abe68ca219d8410002046008c57df074433ad8820004084010ca48ea2096c0123247510ce8242e4628d0316c5000045301000078740084629a00cadced19ad000001421c1bb8c09cd55800023d02000080a8027ac51ee30671b00002026009628f6a9a14ed87147b4488a746c00008dc08000201e009a81e63025a6e41e630676600008cc08000201600a8910798c19d007ea569a1b0000013c5c0d7a9425bd000001344466bd4a33b60118db8a6245073a6c00008a4080002002009ab1543424d37a800011381000043f8049dc550d196812bb8aa1a53b360057626839a1ce8001dc510634a5b02685d8a20c6873aa2800008e821f0b8a3400009182f8300012304000046c108dcb9a680c690a7481958518595a3dd7025f0600025c3ac690a7480cac2b21582571eeb83383e018000acbd6b8f7a6d14e862d71efeb2298b0d72e2c81ce800931ea0ae0cb430c7a82b853b301e421aa0ccb2e023a041234d1a00bb9268126860c93ee49a0cb11a39f724d0a740934a1a0078564682468069c5646864d0558d214e9032b0a2307e000429804424738ac8d14be030001497c18d214e91b2b0a4c10002144021ea10c7172340e7410400084f0087d18e2e5f681cb483f00021340220c31c5cbed0046b0c31c5b85f68063a0105028147750d7c1800092c0ac28000047e04610eb371235f060002490200004920562800008f408650eb3732684af80c000504111400004e410a2b871154c5f018000a70800005387400004dc1000001430423e26e8025a3843c138d8e10f0ce8f80c00050849400002620808ea4d6aa03e8300014c52d18ea409fa0c00051163631d4833498c7520ce8d81642b5b5b60d8af38a5609d0000004d10c61ad4d1c60d09d36012b529a6c04ab14d5a9d30000159d0a83a4a28d427049410c6a33ca8b36a33a00fc535097467fbcaea53a00ed28d6c0a570da535b35000001361005b5ac00000a23a404a096827009411f3433a300023a7825b6d806690474f0ce8017c6b4d0075047c684b0a5047c684e891415e50de501f07cd7848d00002542f8300012a1020f08f9af29343e0300014c75000044c10708e70756a52f80c00051100000a23a0000888203631c1a8a839c07dd8c707666a011d0c00011a10031c1faaa8396180ec6383f555008e81030756a32358cc598c30756a526b6cd98f1d1861a8a8396d8db6cd4e1746186a221818ec8a0c28f70d000045c17c30001170400004420438d025e58c00022a09273c534232c00013c632c00013a1940002260918a679ad00000134400004d8630000888239e93c04edb01b9e314f033a035294d3400dd34ca04a929a6502740940002388715a334d02500008a24aeb8c0972d75c60ce811a28683138d146b00a38d34d6d819211c6812db60a48471a04e819a50d007cd28d00c3a6b4d6cd808c70d04b6d8c201b8c70d0ce81214c22ba444868714000044e0471a1280000928272bc4d14d000004f17c0c0004f1000012304000013a108669ad9900009a2a59613404cf4a2b66819d000004a8408624d3400a10c4812a3c21850319d0000012c41f86b4d002787f090c654787f090c675807c6a51ad8087cd5a6b654251e637cd425b00000525f018000a48000014c4a18df3509d6c0318e5da8cb6c02abf18e5da94eb60318e2fa8cb60235f8c717d4a7472857943400e2f28d011297b4d0a800011210f11ca5e12a4be0300014900002388a08e52f09d0011966578cb01fb632c2a67839d00157b43580fc1cc2de3235b01d20e616f2935b6a864d8c90660af072db94f0000292192870c90660af008eb606327e1982bc022db021b860bc9c45902570a083c74160d190a38289b0d000008dc0800022280b1a429d232b088a02d8d18d214e9195844301194c558a0001ff40233400004410118d214e90656131058d214e90656132131a429d2cac1fec02000027208be2b66c690a74ccac23f022b4cbef9b4800047a049d18d214e9c19585667dd45f013480004760433de0ba027400004720418d214e96560fe601094a6801864ad4e00011a813596d0c4a136d2f72519d0000118810634853a59583f5804940d29a09c00022f0219ad86b5b3800045a046e5b0684ec01fb3145151a53a7282a2a6aa0953100013a123509475498c9800029200000298a6200026c252a128ee8262000264251e10444b0659c7841133a051d90444bb78ec822675b60d5a0ea8e9a6d831a429d20cac268987f3a2225b6c664d9ff3a22675b6cc6c30bb4449adb6cdb128242ed132db6cd98dd88242ed153a0c1450d007828a34060cb0a049aa8d84f4619614194a780001491b093cf1865850a74068c104b0a14b066386085614039d0a0c50d611419018a3400004b844a30629ac64c80009508adbc19ac00004985a1df78302731814efbcbd619d0c0339ed34d80d6db33c12c00004a5892fcd3599e29d60327bda358c18c9ef69ac6c1ea4ef04b66c18e5d49de19d18d214e96560f4201420519014c7ffa069f0502051923ffd06800020e80b1a429d265610740400021f80905fc77e643438a0a0ac83f97e39f1c8d000004941634853a432b092820000120c060fe5f8e7c726815634853a40cac284225460c1fcbf1cf81142260001498458d214e9332b0a62844c000298a0a70c1fcbf1cf831d01060fe50f473e0c508b1a429d2665614942260001491c3860fe50f473e14741a884183f95b11cf8316800000a22224307f2b6239f0a381d48e7cad88e7c18e81060cf72b6239f0a2d99869290c19ee56c473e1c740f0b31b4a245079a4e00004d8404dc454e00004c843598f1374000009e22a32628be0273501bd17c0ce6cc00004f84349c516c3033a02cd14d030000136135112d9a6b0000132100000288b53369a02706cc98cdbf868ce81836ea2e12d8033185c2740254d4a69b0135c9ab5b000004d1680007ce0233e4d4276028f923222746a08d38d69a0c1f05139a12d9b66da567144e68ceb635c9cd0935b60bed5c9cd196db0a3b5727346745284693b2d1a211c00024c210c0c64d90c9aa8000024420b2831936452a4884700009620a3141189e40e74d984a507e32790396ccd4c507e3279039d055d364123401d04b2e9b2293404f1415979e40e5a014e28a3963c4011a128a28e58f100c74260d038ac9868608cbc51a05284a9579a680000026c2d4b0cb7812d8668b2c32de0ce24b0ca6c214eb00a1975e432db00f2fc32ebc8a75b60a5ac3024d6c0db96b0c196db6db6cf95b72d61853a01d9286804651b2d1a012744c824d6c0248e744c865b0352473a26433a101cd683403a0e6b4340af833412347286485f066864d000002742c690a74832b09d0890c2f833452d5548189663531c494003a814105f06d039a082f8338a011c6a904194474acdffe38908005a0a082f83f9a023ad84914105f07b11047063282087b07b110c74090866c334526b2a6c7281043363681cb464c0001493638d4820866c6d004758d83a3065cc65ab4e8238b645860cb98cb569d0491d052c62418d4c7111000ac0d0414a58c4831a98e21e0010000fdc0460d785000010f8135e1a000022d0210b0400087408cb8d000011581000025e098b0400086c0973400004520594000043204fb8a958200000a109ad5890f73698e8308e2f0984102de33428894275b004c4aa2d68a7944413b00a29486f09d60e300008c822a8914d666a04ade24d6800001444000040a046ede2409d8311d169120ce98037b74412c185bbdba219d00000434131628d0410002160a0618b024d02a0a30c3160cb600000292132fc61862c29d6c03ec618655a94b60158618ca95073a0000101058d14342080010e120d146804c1a29a0d49ac69ad86d24e5ac681388a287f0f42bdf4e048e8036143f85330af2380e2cc0d8d2287f0a6615e47024740398340986870a1e34d818b22b4e69b19400001310400004dc13bc5680000904080000508455ac0a5de6cbc160650d5813444097f2f09d8032922509d6d83255c9ab5b0d1cf93509db63147c82de13a6c01729acdb02457176b36c0993ae1709d00034a69b03561b61ad6cd000000a226d6c1a1383094b59649cd29d00430b9a12c0168617346758081a251ad8021f244126908980005115405f0f922196dc286000149042cef87c9114eb6c05f0ffe5114b6c131af8feca2073b120284c028b98054cdc683fb20680007c38020001e1100225a8801e110020000fb8801810ae1a1fb9068dc0a0001f0a008580a26e1a000022d4020001f06008000221200a5a22008b5008b8d096822009da020001f6b002b41568143359400004414014b4088029e0bc598516f8060002b3aaa84000881803480000a109304c2e896808802b3480000a6280e4c6fc03000159d50800115601a4000051140326371a5a22008a90092d4400f0080128c6a964194474a0dfff1eee008f21869804e812d02200a308ca1b4568157f3fb4dde7bf6809f8060002b3a1c956d0131a4ab6819d1f018000a63acd8d52c83288e941bffe3dac011899675a3e8300014441fb54c1913b007916f4c1933b36354b20ca23a506fff8f65005b00811d30644a6c6a964194474a0dfff1ec600d2532354b60ca23a506fffe44a80691991aa5b06511d2837fff225403484c8d52d83288e941bfff912a01a4c8d52d83288e941afff912a0100694c1913a1f018000a30b298a0000099a02204a8c8c000159d55f00c00055100004488040003fa4010000050411323402dd7c0300015900004478040003f9c0100000a70831a90109db4003090109a41ec68d04514474acdfffc88b00a507b1a34114511d2b37fff222c03183d8d1a08a288e959bfff9116016019e10213ad5600008890080007f0802251138c0b5800005263260000a4b00004438040003f7c01000005311438c0b75b0000442804a833a30212e92831a34114511d2b37fff220c0200253a30233463468228a23a566fff8f9c801931a34114511d2b37ffc7ce400c58d1a08a288e959bffe3e720060c68d04514474acdfff1f39002f63468228a23a566fff8f9c801005a05ad1f018000a22ab94f153bfabe0300014900000a480000294225a044014a100000a6834dfd7432896811005186c5dd5ff5a02b0d6ea3f1347975013a0ce9fa80982ae7ea3f53a3e03000146165022ee22b5f418000a10855398f137e8300014c452e5c404ee753c404cc94f1033ad8c18d52c83288e941bffc70450008601f135b1831aa5906511d2837ff8e08600168643c404ec0634853a59583e360049866503c4e8f80c000531d496811005387975d15a3e8300014443f45ba6fc060002920062fee809d256d5301a0bdd352d02200a62da5a04401493012595dd013a6cc0495d90604b6050aec8306755004b411004e8496245dd35498c980002920096822009b080000531a11774dd0012cf3404b66c169679a06740017c9184a52f92319d00001136010c528525b474d1f018000a63aa6400089900994de6be2d44cbe0300014440000288ea64000897008000028427d4d7c5a8a9d80c436fc06a273a01c735f16a2a5b60000f95004732254b60ca23b506fff8f9500489614ed6560f95005e9a3b7e035139d000b45a88968cfda2d44cec0b619af819d000025345404afb9405aa4be03000149000000531a5ca02dd3600007c38029b1a34114511d2b37ffc7b9c008f07ca01096cc0001f0a00a6c68d04514474acdfff1ee5002501f28042747c06000288aa292d80425f418000a4825ec96c0233a6c26c68d04514474acdfff1edf002401a4b60119525363468228a23a566fffe47901a466c68d04514474acdfffc8f203484d8d1a08a288e959bfff91e4069363468228a23a566bffe4790100007be8029b1a34114511d2b37ffc7b740081e4b4258021ce92b65141b3fa9a0000278b68cb00004cc106df2ffa9a2de800004c41093f23f13b009cd567e675bd412abfe9adc6580002688246a8fc4b6c0c93c6a8fcceb6c0d359f893580646e9acfccb60c62dd359fa9d02257fd35b0362694fc4b5b036ce9a53f33b6080ce9a53f53a02963120c6a63be500123e0e9a1352c624189a991449a54b68c4831bd3228879b03c1129a963120c4d4c8c934a96d1890637a6464a66c0f044e80001f3c02a8297fd1d0d00001eb7002020a3fd1d1b4a00002288094548524e97e44c9a3e0300014c7526400089e0338000136127ba9d2fc8a97c060002888000051126400089a03b3800013213d5d9a47c44e70fa0c0005240dfa874809d6d8c00004d131e0fb4d6db3189158f6809d36009229a363078ec935b19bbb749013b6317bb253240ce8728368129a0940000274217b80b5f00c0005674025dc0213a000014458032aa4204676d8025ae94204a74184d3548084b6294d520213a054602d34c0fc9a301096c14c9a30109d36022a6ff534d832800009f0df6ffad2a1325ec7e2794f567e675255529f99d809550319fa9d36d8db82d451f896db1b6f6fea28fcce9b15cbfe9a6c0ca0b93f12d8c5282e4fc4e814b189063531dce800982a340134de40224d0194b89bc804cb634a84c97137900a9da5a8801e1e0081a0a89afc83580431d215136b306b00863b00544da8620d6011475860658869481ac0208b0d829621a5206b00823a25a22008b202641530d12d088025f020001e63002f850c69f03000131044528504dcd3e0600027c2000027c20000263024b411004c6045f22be018000aceea4af9980009d0a5a02200a908a64be4dd4e980000aa33a600002b8be8600026c33a25b82200ae221e50f5013b36000089a02d9b6d21ca1ea0666f8380009e33400013c7496808802b234a2e60273e018000acecd00004e417ccc0004d11a51f1013b36db66199430f1033a51496822009a822af14d063d6164af35a3180000511b392bc09cdb6333699e58ef06740543f26f02584e4ff26f0675b4b411004c85b30d568fc9bcfccb60000278b661a5a04401494957f26f3f53a300fc9bcbcf52d980de2bf25e079e73ad8000231034a96a2007dd0098a00001290522ac53756c00011781000013614b51003ed80400004c410000093822f559af8060002b3a96888022d020001f6402000026420cbed604edb6db1d2cbefb686744b44401148160000268831b35812db6db6db82b636612429d013daf69a1b05d8d93fb5e52d852c6c9fdaf29d361593e90119340c2746c9f48094b629a364fa404a75b036d151adf282d153556c95836a728ea92dca7800014c58374f3822275b6c283382225b6c2ca0ce0899d6e32c0001344169f42225b60cb3d3e844ceb667c0007ac0b683b2a3a6b66840007a40b67c24c8444b5b30a724c844ce18e382382289ce80001e0d002049286b60e2b6a6789048d6dca000009283533c4824d55b30256d2c99e2432a4b66129e00005316e9cb2678914eb630a0964cf12296c614a0ac9bc481ceb68cb00004d117d3533c48a5b0194ee9b3789039d0020a27890c9a360ebd8289e2452db6c6dc1e5b062ff92008eb615304d12191ad8195304d121935b18a69304d12296c0003c78074129450c450e8b8139000b1d84a286228745c09a8c0068e8b0292d4400f1601260680f06c42890509b86800022f0200004470125a220088e025c692d044013f05e2a668654b40880286086287315a096808802a88a811e66d44b9c04cdc11a11641913b0096811005186859024f13a04b408802888a879f2d799e5c8275b360dbc9f1912d9836ed7f27c64ce80000462040001f7809ac08952d83288ed41bffe3ef01225853b59583ef01824251d6800022f020000fb40400000a2302254b60ca23b506fff8fb40489614ed6560fb405470822276c30c73b91133a000008ac080861d2225b2880008a40842c61874899d09402494d6c26400027889c5525ad00ca84827360000884081001952f32675b000023e080007ba0204a5f25a6b6734000474103b6ebc904b6d81e3baf2433a91496888023209478a1a6683c51a4ae502703f9e049a0000278800004e844b411004e846a41fcf0652d01100564d196b4368676db0364b5a14c654e8185436824d60c6328a86d0cb0631e465150da29d6cdb6f61b4126b36cd896df61b432c0d98edf61b453b10a170d3454c694a0c50cd6359900009b0896be2b5800000a233200013211a1df3730c6e9db7c04e84c80004d1291be6b0622628be0275b000012e1696a2007bc09a907c94d3371800047c104cdfe5acdc600011d04c526ff2dd64600011b04109454d6c8c0002320822728eb0000f2813444b0a76b2b07940a9670444edb06c4a4874899d32804928d6248000488436a7889049ac39200012c45ad3c4486599836965ad3c448a7301bcadbe6d0648023acc35f25a35b01b0355792193460000f304614e1aabc914b181d7670ea3c9039d0812e7b9a8390d606212e7b9a8391ad980e9d60973dcd4062680a85c75825cf735028b36332f26e3ac12e7b9a81c75b6661b8eb04b9ee462238b01ddc75825cf723112474c4050c202cc0d00003cbc01ca051370680001e5a0080004318051814b8680000f5b00508297028c688a000085f009a2bc29668d5953400085d00ce00004f849fb4551100000a10a680010b601d9c00009d09daed376cc0f6a1d20274d8c00004c84c783ed35b1800009e26e8c1f69ba09c00009a2c0f69ac600008910080000248809a710ed013a001245340357e3b24d6800000288eedd2404feb4d749033a30c4a648096066ec94c9033b08b00009d0d2800094d0d66c68d04514474acdfff1e7600800009020219405adc26c00026421afb3ca0109a4d8d1a08a288e959bfff20f40294d8d1a08a288e959bfff20f40319b1a34114511d2b37ffe41e8061363468228a23a566fffc83d00cd8d1a08a288e9599fff20f402e9b1a34114511d2b37ffe41e805363468228a23a566fff8f370044484df85f481031d6d980e82460425b603b048c08ce87063468228a23a566fff8f310040fe05a699986b9df81fccb3330bbacefc0fea740453454dcd0000013e119400004ec1bec569506b4a97d9b3a600002b209d3000015467a5175013b252710133800013c4595b7c04e8004ad629aa56b14dd052c9a29a6cf50185b34d6cc00002888684ed3404c44edf41e675b0634853a59583c4c0116ba5e128d3b5d2f19d3600008aa03ca000009282787229a6c94000114c0400004e8400001230417b935a92dfc813b33d622656d3e419d98195b4f31429d36c05e9a504b5012f4d28274d800022380800002588092f69a01de49784bfef79aac33a30a6853e0003e5804422da3a3400009040c23800048204000049604f8000f9201115ecb51326ca7800014c75000043d01194c528d5ecb5152d92a600005115100021d80b4dfd1abb035139ed78d5d81a8823ac0518edd81a89cb6e7000049c1609b5d64809d94f0000288aa003980b5b6e54c0000a480757cc0213ad98631040212db02871040233ad8000127042ac4a964194476a0dffe3a0b0011eaffadba1000125040761d47e275b6daa110517fe25b6dc2260001490819c517fe675b02bc29f896d81aa7bc29f99d308bc51ad998d8bc535b6cc2f475e6b6b19b0a475e04e6318a471b0833ad81ed28d6d8177694d6db051adad6f5b614b29a5a09db60ad28a39686740a58c4831a98e7ac0048f83a3401347dc1e0993409c94b18906a6a64712d23ee0f054b66da0945247b80784e766c04a48fb360f0823a00007bb00950a3bd1d0d010a2c291133db913234000012f0400002490222a267b72264d035651107267b722a544400002843a21c726f2e2273b30138e4ef75c4411d009bc29ad80df3de1409d0c1317e0c2585f9f17e0c674c00020d02c4a38ca6b0e68001058133689636b1ae68001048135d492304edb36c0f621923e0ca758071ffd34da640004910c70d237e25b4c80009486e90d237e27403da51ad8622ed29ad86ca35b5adb333572534b413b60496353686740f29469833194a698081656b60d8837824a09d052c62418d4c735a00260a86801c35700891a0103a4d5c02a4d6c0c6a186936e004e5b1a310430d26dc00823b618490861a4d59600863a321501c968340000fe40470a00e4b434f4504c0725a34c0000958251440430324326b66253e0003c301a525c60860648a5b3000005313e0003c101d00000a3098c304603481cecc6946eb39433b6c011bacf7b4a75b302755da096cd81763755da19d00275ac6096deb337371bad630cec36ce39f5d6314e8cc26950669a3362c2543025b366321cb0950c19d031a2cd1a63e0003d2058d43459a6b1831b6c69604b6cd9b6d9696c6960ceb1f0001e3021ae8a86b606cbaa3a35b60975474d6db53e0003f410c73a1112dbd6c27231ce844cedb0658e77dd08a9d6db02d0e04d88996db60a21c09b1133a0000f0c04092506b30389de4824359b0258d3bc90c8d66ccdc30421a6f240e4d6db6a3219410869bc90045b6c000014447a3f9410869bc900c73603f28210d3ae52028eb6d811410869ac648062db666c4df28210d358c90147402066b40d02c1a0d15d30d18a000008d8331a000012104653a229a06a2721a26b400002889af851013b00af257440cd274000488653a00024433200024427ce8000910872f72d1865a0043a4b4d6d815c70904b66c196d5c7090ce8049bca340732ef69ad8314e3957825b636d8bd1c72af0ce82592868045b251a02fbb2d34350248fb32095111a91c7d990cecc13638db3ec8a7401c64b16432d86238c962c8a74b815ec0a26b339a120680007950080003fc8052d4400f2a012969b339a520d0968880222808282b2dd73c9cd0110d130a138bb2dd73c9cd0511a000009440896844012881628bb2dd73c9cd0713400007f100a5a0440146132d8a43145d96eb9e4e6848a536000056742aa40007ef00ea4f918a2d95d66939a016357d918a2d95d66939a01a348000f0e01d73918a2d95d66939a01a3a146e8000048a0550000f06014b444011a811287a025486040000292f80c0005240003c08052d110046604000014c451012e8c0003ff012a109016ba40007fa02178b090109d0f80c00051154056816be8300014901d9c5a084e800fb68212db3062d3db4119d12d088024a0be03000144554b51003f301000044a041288ad1fd52305f04b4688029296811005240003f1014b444011181096811005314b4088029c2923cffba30000fbc052d11004420464b40880288a072ffd4b42200970a5a8801f680b00c495f89d02a1285b47529e16a2274002fb5112c07c9c5f6a267404b4440115040857cfd6c0265c2f3c4e81958a35b008cac535b009581355812d80001ef4026aa52826ab067602504d520253b4b51003d50100002388104a09aacfd4e801303aaf38194a981d579c0ca74142825ca1a22a4507d14b17091a00004b85f0600025c2000024e08514b170935b9200012a12a2513a2962e12dcd0000930a53c0000a4a53c0000a6225b70a58b8ceb012f9735e32dcd000096230f93df2e6bca75b05ce1cd78cb6c0bb3e70e6bca7414dcd7848d6c086e6bc24d6c0da28dcd78cb6c6172b146e6bca740a2e6bc246b01f45cd7849ad81510b9af196b6cc2965442e6bca76c0bc505e1661e0e740003c780468a38688c00078d008c536271468ca8c00078b0080000908289c535b000013217c06000288aa034539adb6df418000a482eba8a70275b6c0a2e6d04b666106145cda19d36001a734d1b603bd8678b8cb6c1d2f619e2e33a000d3268d01a2d9ac83268006e345b3590a54a3476d583439d6c07f50d6c0e95bfe8d6d8256ffa6b6d536271aacfc4b6e53c0000a49b12739aacfcceb6c1182b65d1b811cef0162db30a9c3056cba370239de0347528297034190af06809b868121571a00003dd015298a59ad84e0003db01d49db456c270001ec80e8000051166bb4dd9806ed43a404eb6c0036f9adb6c60f3e6be0274004094d3600ce02d61817239c0213a0000125069400020102078fea68000048c1d400004d8400021e080697fd680000264204b48fc4ec0097b5afcce8c003257e25860e96864afcce800bffe950da15f25ff896866c3e4bff32d9b184ce792ffcceb302283146b306a09e0c09342a038c13c1832d9408000a48333b1827830a74000082206304f2b68a5b6ccd8d460bcab4073a025ca0d58a0f98688a00004641098d0940a98a6b69880009e204a7699ada620002688d5c5d4c04e026e28969819d6c0b2ed69ad81090cab412db025b0cab433ad8c441e28d6cc631479a69b1897147812db03adab8a3c19d0412286b30882451acc692c49a68540a32c4812a04000524195d8cb120ce830a32cdda195c8632cdda29d342803d57090340385a21eab9483408b9ae23aae0221a12d0880242084530fd735c4755c144682504de87eb9ae23aae0e268000013c496822009e22add0fd735c4755c245acc52a96687d66b11a870058ce00004e534b611004e44b686687d66b11a870058e84b42200962610761fae6b88eab8489adb04106c3eb3588d43802c5b6d826f820d87d66b11a870068e8e5001fae6b88c715c1c46b6074643b24bf526b6d425590f949f1cb668055590f949f023b6c00aab21f33abe0c75b6c17164e43e527c08b6d8522c9c87ca4f811d6c007659bff5235b6013f87ce5ef8e4d1b007be1f397be045b604d2cf87ce5ef811d25a8801e7808782b81a98509f0680002110225a440108813c3425a11004bc178a58d2512d22008340800012d040003c7011cae2b44f14d4b411004f1000020b0296844012b052d4400f140425a0880274296822009a82926679a9a225a4401048100002520e800078602000004d8400004cc116b27809c330a76b2f978ce8d2d088024a0a5a8801ff0212d044013c4922629a689691004060400009182c04248a025a5a110048414b51003f60464b411004e531f922809d6d8367d51d35b6db0eb5fa1112c1a000009a227afd0899d8009eb7c748a9d025a8801f102043fd3f4d6002587f07896db03e630fe0f33a000040414b51003d60409649468d400692d340000850a5a8801e702000009a2036184825b00e76b618486741b099b065337949a0d89ad84a32f072db343710a6b6128cbc023b00f2535b0fcbf65e051d0f6941a011ed28680000f704729c369469a80003d41000004a842bed69adb6000004d118d75a096db6d8db7c6bad0ce92d4400fe100ba324126806cd6b9f0c914b6c19cd65ae7c69039d000da8e8d0048b9b11126804d5736226514555319fd88823a91405ca068190a6970906b36138a697090d6cca08a697091adb06c8c29a5c64d6db661d96182deab872dbd6cc6396182deab808edb609a71c6182deab818eb0054f95c646b661dc2153e572934d9b06c6820b3cae1cb366db254e6820b3cae023a0172ed035801ed75c641adb0a07e1daf70e435b6c4a221ac743baa19df1e0211adb6c3b110d63a1dd50cef8f0109adb6d80a60221ac743baa19df1e0a16deb661f94c044358fb75433be3c143b6d826f2a9a110d63edd50cef8f070eb16014180d25a8801eb10025880526069380a969100439c0139c050c1b3828f02ff029040008128029d86800023280800022340200008fd0092d110044680504000811803b1a000023180b8a96822009d40a42d42917340000461010000135052d044013981000013381000013981252ea63a552d01100564701b0b44401b4b5bb3feec64c0001445509409f8ca8c9800029200001490000029889681100531147c65d00e558dab4aa4609d0071ac6d6c1823e26918274000044d0105de534054ca246f2a9200000a10a5a0440149281bcba00082b5ad0ba02b4276c00740558233a000dfff5a1991ce97bf139b26e97bf33a000023b024b411004e86975b9ca6809c000239023f9ca9c00023702a39a0328274020418c126800140418c32aaf8a020c629d00001178128b62ae68000009c824ae50d1d454dc100000a63a00000a50802fd4d8c100e815c71684ed8000086500a5e71fb4674000004c41005a8ed45d80740af683827012d220084f8022bda2798ce8003abfeb601b97d47e2740000084c80239ca6800f01676a980b3b7412f282c6535b0261000278ab09636b61a4c20004d1da92460986d411c8c33ad832b35a6b60214f153412db014a78a9a09d6c04bd9b4d6c0134bf3096301f1d34bf319d48525a22008a40a0800107e01ca72b43402b29cad1a0628c086a650c9a04b40880288952528c10d4ca29520001122012be4608c48a039d6c00c62832404a5b008ea8c506900873a0008c50659fa96b6d2d110046415598d52083288e959bffc743c00834c62832cfd4ed800022e0a5a02200acb312a4106511dab37ff8e8680104aa8c506b0f8e76ccc4a904194476acdffe3a1600414431419451f1ce84b411004e84a5225ea865832684b411004d8400001361d51dbd50cb0a52d0110056750aebd51ac039c0086575ea8ca28011d0604eebd518c381cb309ee9418c381ceb180877aa18224526b0c076f546112072d861cfe4f546112073aa8288200040b80761a000045301685020a22e3400008a20200004960400004be0522ad114d000001370494e51211d135350400002988000014a1d0178d1013a0578f70c99db0000080b00a5e30cccca9d0000013e1008c90704b42bc64838676c0978c9050253a0008d11f896f42a13978d11f99d8364578d11fa9d8292bc688fd4e86528b6e369ac351cb376a304b58000005111ed5bb51867336d0e7349230ce8c336b0472304b331ab047230ce98000021780a1e102d35b666134f210212db63631eb4f210233a000044e0417794680a5123794d035000013612efbdad07ebdd782678b260184bc13ad803bad0212c30234fbad0233a001bffe9ad8d84ddd7bf12d8d994bbaf7e2740cb739468026ce535803f93676b60d14e99382761809d3277e674040f1b468003c20e30c9ad8c17551e10718a5b1852aa3c20e314e8063c50d03148a2b6781234000009082caa1be2b678526802a430fe5dbc0396c32900008a8256c8c3f976f0011d6c30030fe5dbc3e045b360508c3f976f0f811d18c454c463380726b0cc1dd8a988c6700116198e9762a62319c0047401c4a5a8c6700e46811f3296a319c00c4d6600fdf3296a319c01459832e7ef994b518ce00e3a10400081c0dc34b141371a0000129044b4220094825cd04b408802942d69487e454b4088028c200000a2200001461d33fe4df3f88382740d5a6b5a012cfd61a09c4bf58686743504b4880215402425e92d5110d4b4880214c024ede1209d98276f1bb467400259192094b48802134022a9646486740aac51a3022ab14d18359eacd6c1a0000422804f329eac09d80329ea404676d054b4880200402020522bf283400021580a5a44010fc0400010fc04d0551cde7f190d0000112c0562ae14480fcedcbe0e46800008920200002520800009540a5a11004a4104621f9db97c06269aa5a0440143046280001298118c621f9db97c0a28460296808802b2000014474968c621f9db97c0e3efa00815ba1209d0a9292d02200a22228ca6b508980005261130000a628452d32200a4883d590d04eb600010bc04c0003ddc011910dbd3412973b6f4d0ce8825b44010ac06100010ac044ebb3412d6aebb3433a0000104c04165016a900010440409b1940213a00002310200b4a349412d4400f690042289694d6c2700002788ad0cb5ad86ce00004d136218b4276d80b188be968ce8053e5ad35b009b6be5a12d834b3daf968cedb69c98952c83288ed41bfff21f0204e8b6f9694eb600015ad342a03901b425b00008640800002920a7901b46758304cd8e8368cb060b76c741b4a74007f51a04a137fa9a0000027892d044013c4bedff506814b40440159694bd8fc4e59d3000015613600007a380204b884bf33a02cd7fd346d8a95a68fc4b3660faeda68fcceb6c0168612fccb6c04b488021a80a42774425093e04742281371943400008f0896888023c22e328d04b411004f16a9bf1b4d04e00021208133f7a304a700010704299fbd18275b0000471025a44010a4048779924126b600003cbc0105dbcc92196db0c8cebb7992453a3654f8da1ac6c254f8da358d9a929e3049ad2d22008682541c64a78c32db0000029209d8c94f18a75b036a3253df994b6c00020e0b6083f1921cf4c1ce84de5068049bca1a01f77946928132ef69b3800013c403f432af04a70000268e8095c32af0cd2432ff78674040635e0934048c18d786586224f1831af14e96140003c24010394a0d25a8801e0e00f8a00008240a5a44010f812116eca090d25a8801e0a00800023a080002070222a5a44010e81215b2dd9452341a8b65dafa501c9a00662b65dafa50022db00eef15b2ed7d28031d60000122104412d4d049ad800004b1006496a6865b6cd0f32b24b53453b6c0612b27037eb4011d61b3e555ad1ad83114f2ab424d6c1514a7955a32db6033bf29e55694eb60094f6afda52db602653cabed073a033d9b434019ecda34c0642c7b30935986295658f6632c6c6254820ca23b566fff1d7200b1e21acb1ecca7404bca0d194edaf68680640df6d78c8d1824a1bedaf2935b0000228862006287fd8f072db63636e98c50ffb1e011d00cf9de121a0d8786dcf9de5235860243d9d33c1c9adb0cc4521ece99e0116c6c64914521ece99e031d5c16d0502c0a4396d22241a000105404000215808000080900ec29cb2da44c8688a4200020980850b04000852028b2cb69132340000970918000822024238000486062800109c051874b2da4549a00004a848400040f01150000241030400084a02a51c28a6889ca4c24600020680929c23e000149847000097831400084602a31470a29a2208e80001221042380004b415961bc1065a00010f4055065961bc10a76333110a2827b6501cec0228a2827be021ce8295455c68211c00024c308e00012305698a68541152d3354910b004805512cf2a602740929248096032f4f292280ca74050228d00bb4c09a6861654c0812db18d91cb2a60419d6504500020280a337f2d1a0000488420800100c06c7bf20935938000258813c31efc865800012441b1400087c0ad70c7bf229c02b0433cec80e740be4a34022dbf2d35b336474adb904b6d06795b7219db18214f2b6dc094e80455a50d05297ead68d000024c2009fd5a12685536254b20ca23b506fff8f0e010273fab465b628100014904d3a73fab4a75b3009ce2b7b4a5b6c0ad338a5cd073a013294d6848d032264d6849ad95418952c83288ed41bffe3fb010c69935a32db0280800149556634c9ad29d6c0634d9bf694b6db01f1a64df6839d7140f6941a082000414125da50d02080010306ed28d0ca0e5dad341535655a096011f8ab086b453a6c00565131865b60558d5944c629d0041955810935813f2ab0232d80759df9558129d314068941a4200020208251f144121a60c9c3e288246b6a02243e28864d6c4c40004d104ed921f14452d81b3622da43c51039d01921d56d1149a0097fa43d76d06022c0147fa43d76d06023a022745a0d064e8b4340458249344323580708249344526b6d810c6082927103966cc7e38608292710047404bca0d01130d0242a634728e2e8a859a000004e840000135049400004ec15cc56b64c40004d84157d4bccdd898800099085265cc04cc20004f10b2aae809d6c01f55a3b5b3014aad1dba00b794d6db00b00dbdad004c865e09d822e0865e19d06a6694d00d329535ad807c9e50d04e8021bf29a0549a9fb5808f8c362fc6740319c37f096db00f12ce1bf8ce8c32ad01146b33631d0cd02049adb6db66ed386681065b6cda25cf3866810a76c021c70da65a6404746ca0bf68d666c8819a05f8c9accd9c9c3340bf296db18c2428e1b408564047690500b8a44481bf0a3c14f8000f9c05b4fad7148a9069c2800043a04000103404f8000f9406e1a000022502b1412f1a00002230200002520b943cd000020380aa00002742251e22a900010140680800149673bc4dd000001ed80a4e92d6d80879e10a2433a0002e59d6d80876e16a326740075794d005965ed40e07454652c5e13b00003cd0132da3b78cca58bff33a0099946800eb329a00b1ccda82c08d19471984ec00251c3264ce8075da50d00c10568246d2808082b4126b61a9145020ad0cb600000144756914082b453b1824a6884234073adb010ef5410568a5b0084f54211a039d00c8185fb43268d8623ec185fb452db06d8ec5b042fb4073a1f0001e90334941a012692868091f4b468009508ea412681505d8475219524175d8475229d6c0223b08ee6f296c0ca47611dcde53a3e0003e41994a0d009329434049795a35b0a521c25a5049ad8000009b0ea6fc25a50cb6342d4afc25a514ec115f09654f073a6c007e12ce8e296036e7e12ce9c0e75b0e12cd921934c0453f0966c914b60289f84b3648a741a0a243f281a00003cb01e8500edfe120d5162140001e48089ae8edfe521a0156ede9f7f07234000008883a93576f4fbf8044d0009bad5dbd3efe0315375abb7a7dfc063ad98171abb7a78a7e03135b2a03c14d5dbd3c53f028b600000a4be030001490280a6aede9e29f81475b000a6ae34f4f14fc0e2db6c04bb29ab8d3d3c53f048e8e5037a76b7e0e435b0339b7a76b7e0111ad831331546824d6d500000890878971546865b00000a4be03000149000008e22825c551a19d6c009715fd3452db6c031b2a2bf4d039d6c01d5ed0d6c089d3b7848d6c32a5d3b78c9ad956327474ba76f296d29e00005258c933864ba75e0e75b0c86385d3af072d9822386385d3af008e8000020c20cca1a01937b368d0038decc24d004abb8decc6580295dc6f6633a01f6541a0336719121a013e6ce32646b0108fbe6ce32a4d6c045bff69c193968052dffb4e0c823b60052dffb5a64c863a03fa81a312a4106511dab37ff8e18104bfd41a0419209f890d7140719209f991b2400024a0ca38000494118952083288ed59bffc7682e50618c904fd49a15000013a103e10c9087c72a4877e10c9087c08eb6665493f0864dc93e045b33464c00014922b4d0f84c16b99644c131e8404875b01d0f87542d732c898263d08090b660a74d0f87542d732c898263d080b0e8003e1305ae6f1d5098f4201426b6c013f0f84c16b9bc754263d08070b6c051f87c260b5cde3aa131e84038746047c62d737898263d080108d66016c3e316b9bc4c131e840284d363084a5b0f8c5ae6f1304c7a100e16c6651296c3e316b9bc4c131e8403876830052e30029c680153701a0003a810010000e5c20014b620075020020001ce2c00370352d2200855c008000e71200142c24020a4800d5c02a9200a306b9ec0008fe03f829a80a11402a7e1ae7b00023e80800023e80800022660092d110044cc0100002243002f8dd5cf180013304c5b8574580011ec04d82af054be6800009a31939fb0002620c6580002620c65800027502e9300023c80a32c000136406324b711004ea0632c00013b40511e454e5cf180013e1000013e100001398174580011dc04000026b80a5a088027302000013ac066e842eb9e300027434a74580011d404a828f545363273f60004d8632c00013613a4c0008e6028cb00004d3011d1d535d318001321d1543cf1aa0263275360004f113a465e0000acae272d7540cf4c60004d142c01201596bced8ea819fce8923aa0a769632c0001328174980011a4051960000992031925b8880265028cb00004dd017c2d14d00001361000013181745800119c044b411004c604000026d80bcd5a6a643b19600009840ba4c0008ca028cb00004c5018c92dc44013081465800026c80bc66ad0261600900acb4a3a63b419d0466811599cc6335689d6a75941d3ad34d2620002642a847967b4094c40004f100000a4885804805254796706b06740000268b9ec0008ae0263231abce0d614b9880009c99fedb9c158039d025b1003a5100166000109480125690e306b064d00000e93c0059a5a44010938014b411004f14c4c38c1ac296a5b1003a4d001660001092801000013445a98c60ac01ce734b64401103004c7b7b07b5e53a00001d24800b31a429d395839a980052d2200848400a207182d83d49a00001d23800b31a429d395839a88005a5a440108f8019b18c1d80f3946496e22009ca5a0880272fa4d8d214e9f95847e805d49b1a429d3f2b08fd00b1a429d395839a7800693235853a7cac211d00349b1a822ca74fdd8410f001a4d8d214e9f2b0821e002000108e8011945360f33a73c60004d415148cb00004ca044c669cf18001330400004cc1232c000131816523d8ae7830002b3ae8b000220808000013a8174becda621a42c01201592af194d5a04d113068ca6ab01198cb00004d840000e8e4004634853a72b0734300092d2200844400c525340b60f53a8c9cf4b771004c86324b711004c840ed629ae98c0009e3aa90b00480565478f51404ec3313119b38a066327512ddc40139611e33e5140ce895d16000462059942bcf14d09880009e2cca8533cd4c40004d17a68a693c04e027d26b67819d18dcfaf34d00cc335bf7812cda29d6fde0ce9d6fbe0f53b4a1d160004420460a94d367000026c2015cd0b28129c00009908347a4d0b2833a154fa4dfc59429deb5aa16aed0011a4000233402a25b22008cd00a900008ee8031d782d5da01ce80d6ae68126801e065b5734296e382535768073e383b4b5768008ec5cfe0004686300008d0c6000118601452d9100461804e0f259a0c9aa9d2600045844a39c1e4b34194a708f800052653845cffc000a4a2e9f000224294e11f0000a625201e4b3419d3a4c0008e20e083b9668528ba7c0008a294e11f0000a48f75810dcb680734845d3bc000a230087498001191812ed2cd0a5adc0a4b4440116e016380bf0da41401c0aff8d2414000094e0200000241402f9a00004a501a54b4088029902d17214ba900004a30150200028c3a2a8832168100014213602931b408000a6285802402b2d82a0c6e91648601399164fe0319d0342aa25295077952d02200a2c092d02200a6200001494a1ab02b00a624b4088028c2a43ededd00cc4a5faf6b325a044014c5be7f784e812d02200a1408c44da05aa0c0b0000014919cb4084e8018d214e9cac1cbac002443e9fac690a74e560e5d20012887d3f65a02200aa212d110044a8075a8450832cad012d02200a70954a1ab02b00a7086cccb6a5a2200891008000029200000a5090b00900a508f32d2dba0a8ca42c024028c2136bda96811005244b4088028424a1ab02b00a108830dde13a04b408802989286ac0ac02988996ef094a6c0000ace8d96232dde338c642ab32dde53ad8d46c9205ad9a00000a2243c1204276db66db1eb48490233ad81b248109630d342d46490233b6d8c3a8cb768253a0a894112495490000053110b00900a6251249740c644725acc7fa48c904e83042acda968880237808d1342b984ed9804d0ab264cea5a088026e08e2aaf14d4e000096825594238a1af025380002560800002920000142110b00900a10a8e286bc09d3510b00900a62e287fde0cb411e9143fef0a692018df928fe78039dd58ca28bede0cb4000028881761145f6f0a71a8452e4678039d366c33691456e1bc296cd866995297613c01ce818226592d340c641c14a2432d319f5d1c14a2453769e8c509039d065a28d04508cb4534000013e110b012013e165a2b442c012015c5aae6b4dd0999a1160999bf84b0ce86604562674c000056740cc735a27599d981333fed13ad4e99b1b5a69a00551b5a6b1a30e6ed02740c61b045625ac61b0cd822b33b0c61b4066fd0cad4ee8a1cc8a352200025609451fcc8a6d2a440004a4100000998239915a6a287193736b48e53782731a429d3958393b800488394be1e674260e1a2c13072b84b0ce80adcc9a96888023a0866d691dbb204c6c10cc690a74e560e4da001220edc90799d032d3269a008f6923c12a3da48f04e82953268d0515f559064d010b00900a62d50fe5fd56158018b488b8fe5e86ab0ac01c60371fcbd0d56158048e802a03f97f5587e0b0a2ccaf31fcbfaac3b0c2c48e80cc47f2feab0ac26b0e2d8309991fcbfaac2b09ac48eb9ec0008b500b50282202fc344415d16000459805782878153f1a0000123c05d1600045880400004ad014850000121a017cd000004ce04552d8801ca180088a0000806c008c2a074ca0400000a4a5b100394100100000a7090b00900a708000403200400002810341f412d8801c9f800d290b00900a50f8a579529b00002b3a0ab523df2f6e6aba2f8bc2760386f8bc26536000056741c9545e132a25b910049d0119124b095e53a000009b826a96c400e4cc00431440952d8173c1800159d0001c988008000028892d220080240098d00b766ccc87f43c084e82a31aa4106511d2b37ff8e46e001251c16816a92e7860005246354820ca23a566fff1c8d4002000014c4a05a05ba000ced0425b6c07aa4ced04674002d56b12d8d82aba2d56b33a0000496040001c908008c690a74e560e45600125a44010f900527aa7231a429d39583914800690235853a7cac21ee00d20c6a08b29d3f7610f4801a418d214e9f2b087a400800043dc0118e4fdd73c60004ec1b141118a682160120146132a8a47351812d5485802402b29d547351833b9c000120816d85e4c99e58c2985802402b2d89934c71853a700004b416d85c9a521fc600e76700004ac16dd3180013e1354b126890c996ce00009482dba6300027420000051169c93448654e30b89a24326746c52490c48654b31b150e4a46240c9ce802292693079952926930799d06656a345a6831eaeb468b5ac6000014457722441398eecdd4433a02121d104b31d44874433a3a2c0008c60232b1468a508cac534000009b0885809009b0b2b153a600002b3a05400010c9007541eaacdcc000218e008efed604ec069d548084c60c6a08b29d3f7610da8018c18d214e9f2b086d4008000430c013a9b0789d6c31d5669a0d4000085f802cb327559ad0000005110000217a008000050848a76b0276c30f4afbb5833a005da404259b608829da4046746c0000216a00975b078960310a75b0799d0e8b000222808c9451ae280ac2cc9a6800009a8214a6545b204b9e0c000ace8a92d2200855802e5545b20ce33a4aa8b1c88a674c0000567425b10038cf00142c01201544a8caa8ba5794fe544316c853b031aa5906511d2837ff8e3aa00100aa8b48a9939d004d9c25b20cb74f9c25b214e80ec76ee12f201ce96c400e30c0058413ff7709790011d035a5b2049a00f4f696c832dd3cf696c85388c7752d2f201ce8915f1a000024e08128000211e00f2a0e68000092820000027890b012013c4000211a00800009d08e915cf0600056740007166002069749b4d2ae5e84ce806a4094d6c000715a0021e7016b60ab6ce0109d00007152002127a9a09c18d411653a7eec21710033831a429d3e5610b8801000083f8025093f5a0eeec20789e5bb081e674028c51a033e18c093415216012014453ad9f0c60ca538452df2200a4a53845286afcac029296bdb3e18c29d6056cb0e18c29600c4f1d7bada01ce82c28882a0e1a000008a4090b048045204000089e0271a62e8a079a000004ec1328f88aa10800070ed000a1600900acb4a7e26eaf4e2856275954450accecc65d14f4450ad4e804d254b6b4015328582662000272cda50f1013a03da5341508c15b5aa4885804805254c15b5bad81a1609008f08a02feb412db0d9917f5a19d0664a5129a0cc8d4ea2d683324f3888274d8a93c6188867349c76c31114e8070a40943434508c04a34000009582514c786010934350000e18a001194c678601196d000005111af19e1804a763685719f30f021ce8c0d719fc890252cc28e33f91204a75b015119e1856b52db302b4c678c0aac73adb602a5433a80cd60c58db1867b52a19d4066b0a3ac0006619d4043934085848042360044606619d404045b30e900004a44658606619d4040c74051d433a808723430451d433a8087268632cc1d433a80808b636368854c1d433a80818e8080a7387990d08c18d411653a7eec210d0031831a429d3e56108680117414e70f523409460c690a74fcac22431cfcf433381e089a00ca7e7a199c0f0c5a04a30634853a7e561146f4a7e7a199c0f1465ed59e866703c31d0000384c80050b048045101220ab0d0e8523a51468000012d8121604804b605d28a6885812012c8139e1800144552528a00008960248548534a6a570273d0b0c900a4a16012014942c0240298a1609008920294356056014c40000286090b00900a1c0b0934d2813a000012a812160120144485824022380a50d581580511114792674382549000005384968110052400001418106533a1c33a00001288139e180014c752160900886034a42c024028102924dbad0949e04e78600051100000a2242c1201104074000028c242c024029e09329b75a330b024024d0273d286ac3ac029294356056014900000508400011f8100000534168329a30119d10b024024b026004cb9fb465a216012014904534cb9fb4a737442e090091c089f39973eb0439d073c3000288aa9681100538400008dc0f294504d29f8973d0b0c900a4a1601201494a1ab02b00a5090b048046a050b00900a5090b00900a18229a694fcce86a0299d0efccb681000144496808802b23fb299d0efd4ec70cb03bf33a0cca11df896657908efcce80c6a964194474a0dffe383880048582402290214b675cf0600056758d52c83288e941bffc7119000a5b100380f001013095913b66d8d52c83288e941bffc706d00098d52c83288e941bffc7117000b3c12094ac99d00000908215216090088c0b2924fd52e10000014921609008840a5a044014900000a10a84fd740000254200b9bfd6a9000049844c3e337e4f0df19bf67400bf7fad09e987ff93c34c3ffd9d074e28d0ca04f4e29a000004c8425a088026423828a70252d011005648582402343a14a0a29c19e7830002b3a1650514a0253b6619b4141899580439d00e9539a68d8606b967065b067841ae59c29d0841435a868c850e0a4e0f52b1234000012b8100001214052d088025702c1ea5624d0e786000511569400008b602185490f52b12e78600052400002920000146125a044014610000459010000050206821ea562741292d02200a109e290d342accb496808802a89596834d0ab53b40e21021639d80000052425a44010620119681f6a0858e7439e180014212500002278085995b0d7503000298aa27df336ec1d40c000a22306f8cc2782e8cc2747ab292d8801dcf0020f0659b580000511d00000a1092d8801dcd0020010ce613b198291767319d6c01d59cc25b00533567319d18003573096c60020357319d1cf0c000a22a83d55d40c000a487ce9d7740d557ebad02716176a276c25b1003b720040f0092176a6742a33c76a25408000a4914f078ed4ce80811e3b532db600682c0478ed54e81958a3473c60004f1d455629a33a6300026887604b5604b674c60004e453025ab027460ce8d34d06311051ce9a0cb31a9451ce9a0ce83251468114272514d0000027c225a088027c2c0a6940973c1800159d5412a4ca0a69419d25a02200ac9a99414cb8d14f3c1800159d0254c08da26f811d866419530239999be0c79e0c000ace8254c08c204d408e32a6047102d1350a3a069410e13f5268d8ad1411841f1cb60cc1345046107c08e84b44401104040828e1a73cc0009783e2bc284dc69cf300025a0800012d040000934092d088024d025cd0e786000531d52d02200a70b967915a750300028887647e4dea060005246061e404eb6c955000011a81068d634d6da5a044014c52d02200a4896888023302092ad63409d6d84b444011881049ad3ca096c09dad3ca19d5400009682012d220081a024b23d419aa4ca7800014900002560804b48802058080000531a1ea0cdd000025208011ed0604b6d81d1ed060ce800d4fa3095753e8c6742292d088024209568a3425338b453426200027887d92b4d693100013445ac95a04e00eb5823ad0674db606d07479a69b6c0d27b74f025b199dbdba7833a4ada5b1003ab200400011104000084409a158a346c0000258c3a9cd346c19b1767025b314d8bb3813a005183346b6609630c09359b0d16dcb1860cb636c126edcb18614e9c50001d490026354820ca23a566fff1c14c0021c40943400008a82e7b00022a08000ea380131aa4106511d2b37ff8e0a20010409469cf18001361656354820ca23a566fff1c13c00204b0169a1cf0c000a22a84d960109675030002921d736cb008ce9b601bfcb01196d800022c239e30002727325bf2c04674db66d26183810934db66d195860e0465bd60e33d61838129d81396e8a1c0873a0001d330026354820ca23a566fff1c0f40020eb02d0d36354820ca23a566fff1c0ec00206b02d1ad9815d5810934db18497aeac08cb6c66a4bd75604675cfc00080f008f028000e9480186051c80a44b0a76e560e94801444d9444835cfc00080d008000406804000749c00800042080400010370050b090084100912c29db9583a4e006443713cc4e435cf30002430230a00010350043414c43713cc4e469cae9180012081122bbe510dc4f31044d000004e85cf180013a1748c0009782000004dc17ab2886e2798862e78c0009b08000100a01d25000025a0a1600900ac9e65559443713cc4519909ae7e000401804e7980012b04842aaca2149a4f311c79e60004a41d32aaca21384d27989234512042f6ad03484163cfc00087a0206e5d790248a74748c00091821cbec4824d0000087202a80000908243a4bec48650dc040000292000025c2858048052543a4bec48675b661d25ee0c914b6c06eea4bb81a40e740e4e224126802bea4e22432d3cfa9388914c639e526212073a38a1e34000024a0b9f800109c0594439e29a000012305cfc00084a020000264242c04804c84d2cf35220002420e9522cb29e0276da440004b84596514903365949140ceb600004985cfc00083a023cba5a6801532caa412d808cdcb2a90ce8d804b2bd5665b722000252096bcb2bd56a7474300020980b352c66f28d1d1c00082202cd08e000126185c7bda6aa3a1800103c05980000910c9635e0952474700020680b342380004b191cb1af0ce8608b2c38812c6534b0e204e831143ef68d0666e87bc1268308cfba1ef0cb676bee87bc53a021604804ac1b14f99fa3403151a38a68000002620a1602402620e671cd6953290a5cc7013ee8c18d214e91f958564f7460c6a08b29d23fbb0acbdd1831a429d23f2b0a90a325cd75e19d0cb9f23433a39e0c000aa242973e46bf532a6b8134f8e7452e7e890cd2e6ba52453a021604804b1040c734d0163047012919c60ea1153a008a35a8d0055aed7a6804a5dd715897ba30634853a47e561597ba11634853a47e56159d000004984ab84bbae2b332eecbd56a65dcd04d6a74003f986b865152a3e61ae19454e80027af46ea0a51e0909d624d7ba11634853a5f9584d17ba30634853a5f9584d173c60004d10000134413949213accb7ba11634853a5f9584e5ee8c18d214e97e5613973c60004e400004e414949213acce818e229213acc9a30094524275a96193048524275a9d601c7f124eb32698664657f897e658664167aff12fd4e8000e4d801a852b02a1612010a81225853b72b0726c00c029fa0dd1400020a4020814fd0d2280008d820fc8c51a3151400046410cc519a68000026208ab2800022e09123c630253e100000292000014210000454142c0240292a2478c604eb600002742da923c79a432d3863c79a453b600843459047039d0051e3dce1968233f1e3dce29db03172345b1c073a199ca5c6049a0c6857652e30658235aeca5c614e8265286861124e568d0cc91929412680216012014c7531c64a50ca1600900acb4998e32528a76180c8c324e9c0e74d428e325cab52d0c12a10c324c858e70548430c932160475b00461925c216396cc30d8c324b842c08e8112a4306511dab37ff8e3380142c240206200920aceb3683403707abb98c86890a0d287abb9948d000024702e78c0009982628000e30801089614edcac1c61002c228757660e4d8c9800028424a3a630002620f2847e8450eaecc0228c98000298800005311d3180013e100000a50b478ba1143abb3018ee3460000a226811e24cc22875766051eb293308a1d5d981c758d823ba980974c60004f169951dd4c0ce0d815472534c14d27800049c10386ca6025a094395015169a04c40004f111970444129880009a26edd7044433b00000132106e1a60888a75b08952183288ed59bffc711c0083c56551049a6c053acaa2196db60569d3acaa229d6c04b049558934d8042092ab32db602b2f0824aad4e80451628d028a5922cd341cf0c000a63a86551922c094a6c0000ace81d40c000a22232f1922c19c78f5e3245853adb08952183288ed59bffc70c400aa1c2325f96196c029c64bf2c53b29e000051154011927caccb72a60000524d82aa71927cad4eb360e34777cad4b63070d1bbe0b1ce8d839aa58126b0d814f354b06586ccd1674f354b0a74112a4306511dab37ff8e0f801143aa834112a4306511dab37ff8e0e801b1402966a243473cc0009082228000e0d801112c29db95838360051ec8a59aa91a4a3a460004b8421b6fc956151c9a0000278c22c0002788e9180012a10d6b67c20cb9e0c000ace812dad9f0853b3607229adbee240e74748c0009621876cf8419358d8128ed9f0852c6d8269947dbc200e740079e441234024933cf221935802bd33cf22296c01f0a7a6f791039d01535a86b6022eb51ad98c86d2d7a692b66334b48ac4a98869259691599d873c1800159d0001df20086594f3256a68a793142c73ad812506715996cc13239419c56a75cfc000852034828000ef100430f9d4483474300021380cc288a49a0f9d54868e860004250100004620485824023102a49a0f9d548dd4114e2845389683caa393400004d1232c00013e1465800026a0a3242f04804d410f14712d0795408a72000009d0800004cc12160240266093568712d0795408e811485809009882509c4b41e55022688cb00004f8519217824027c25182712d0795418b4cab1d4e182712d0795428e9d232f00005658fc70fe1389683caa1c69cf984e25a0f2a871d1a90b012013c54efa5a0f2a811344658000268a3242f04804d10e9477d2d0795418a138f00009ca138a17c240272534b386f8e14ed291800046410b2c39a6800009b09a822ca587025321000002889a59e52c3833ce00004f16c6c5d9e53fb1c29d0921709008882b28a287065805e9e51450e14e86a504b0e049ad8c459412c3832d8d94b2825870674360413fb1c1935b600a827f63852db000aa17ec700e74743000215025c34c5068a24e28d9400012105940ea8539a6ca000097080000990b9e300026420b8c33812db7a000025421125c619c19d86a4b8ba1ce14ec00545d194200e740a3c338126b66cd94a91e19c196db6c115da478670a75b098d6d989954535b6c646a5aa6b5b6c659e55404ed8c93831aa0675be561713bfe8d6d9b216d9cfc49bab6cd965b673f32db73c1800159d00965b673f53b6000a282706199273e1c75b621490619a27c08b6cc4418a4830cd13e0c7413e30cd13e391a1b0213be30cd13e0c4d0087509df186689f0a2ca3a84ef8c3344f851d042c2402050250a706848a44c3400001170485824022e0cc6812b94879a00000278800004e850b012013c4fa8a85802402b2d24bd4dd800008f0800009c885848042410832da0e09d00f494d63180004141000040301380b696b00c2b965209d01e529a0c228f656b1a947b2b7410b0900830885848043204871434064be381234013097c7024d6d83251225f1c196db366333e4897c70a74d145fad41a60642592b121ae56084b256246b6c3502592b126b6d8155712c95996db6d82376b8964ad4eb6d8012289d664d6db6c3274e827a798822db6db149d3a09e9e6208e80b85b8219989c8d60c230b70433310c4d304afc230b7043331145a606d7c230b70433311c7041a5f08c2dc10ccc491d1a7086651520d02f4a610ccc4e434c1a530866627234d424a610ccc4e4d002e0c25308666208b0a4184a610ccc411d6d814a63e8ccc41135b618e894c7d1998862db6c2aff44a63e8ccc451d73f00020c80b20a1702941506874300020b8088d0d074343a180010540404174341d1a0c5000020440258ae50d074d000002620b9e300026208000101e01000004e4129c18044b66200027c24b4044015932d1e59c1804ce804e980000a90a6210e7060153a7784338180139d800012a816c6878fa338180104766c01e3e8ce06007e31da080009a226253d70601534100013920653ee0c009ce8012a6e7011268007e737380996d1e73738099cca19eb9b9c054e8000048a044b411004e8694668e786000511541ce2ba818001490fabce6e802329ad684ac590d04d8f27cd0ce9280001c16009ca455953400004f18cb00004f10000382401000004e8445cb3ae7830002b3a000026c204ab8322659cbcc99d005cd674d0d863cc32259b30f431e61933a00001df4020d5b3a6aa011a0854c895263260000a48052821532274052410a9932d8036ce4821532a7400745bae8d00a0a22cd4c9a1500002078084ae318288b3552a4b9e18001490000206808000014c6863051166aa74015230625e62a39612b230625e62a047439e180014455063051020cba818001490f331828810a740c25c60a2ccd14a0860c499a073a006aaf5d068078540f2ab5321a038ad3f0e552a391a5281387d4fc3954a8313400001361096822009b0995cf3521052d01100565a12d67809d00acd4b5ea19330afd7a8654ec296bd5f9953a03019a69adb009ab04d012d09eb04d0339b004f58398654e8a512a39468000024c24b422009309094769a0a8968110051122a3241c12844c0002924229699100524839e3241c33a3012e3141870cb015318a0c38a74092c768d6c664546947049ad8cc839634a3865b6da0484f2c694714ec018ce2860abbc1ce8077aa8680c9c4d448d0c62eba4e26a64d0a813a9749c4d54a9212d02200a4946a5d2713553adb06483b4c4151cb6d8c139c90769882a0474051c1b41a320a136383686800008ae0225a22008ae02a4b61c18c8dd5cf180013e1e5d1428284d8496c383293400004d18c9cfd80013a18cb00004e8632c00013b051960000986031925b8880276083c5049d87061ca72e78c0009b0800009b0800009c8200001304052d0440139044d7aab375cf180013212571496822009b822a95669b1939fb000278c658000278c65800026a0a324b711004d41163a6b025add318001344c3acf1d35833ba6300027262ce1bf4d614e92c65800027c28cb00004ee06324b711004f843f015669a0000278800009d0896822009d08a681ac094d1d8cb00004d8519600009cc0c6496e22009b08b19a06b0679c9cfd800139603ec74c60d614e92d044013c4db1b6d338358126800004d136c6da5273835832dc6696e22009cb6e696c88023b026dd3273835833a3604519a1bd5b293b38ad80000511600001421d6779cdcd980e419c04e830c4e73536d267013a366c0f39acd9b23b70e7013a96888022902dd2a5b1003af01062a41fa9baa5a220089c0b6000026c296c400eb4040000098820a47fa8940b9e0c000ace8000eac040000264204b487e4edb6e696c880223023524ab889fb3a00008840b60003a701000009a2046287e4b6db61296c6287eceb14a1ef7fa6b00d848bdf92c60a4245efc9d36c0917fa68d81f047f25b612baf823fb3a460001110514b64401110541adb2c1935cf0c000a22a92826835b6583294e1173ff00029329c23e00014994e11f0000a6294e114b7c8802988a606b6cb067529c23e000144529c2296f91005110ec0873b65852c00002924b408802922b408cedac039d452d91004714b444011c5b6c08411656cb0a514b644011452d11004516db1a3904a56d601ccc8252b7904411d05c3408524284dc6800004bc10000123819145cd000025a0b9e180014c751942dba400012b075d40c000a220ec5c2ecea060005243032e375b0639d12b6db00000a4b1b1992a2dd0d8542f2b63662add2f6eb6e786000511552d8801d302037bfd6db6ea06000524171f17bf275b6c066f7e4b618c68f0cd61bfa75b024629ae700004916d8268e6a3025b19b0dd48e6a3067408ac51a013158a683101355812db6d2d8801de081a6504d560ce8515538a3400009182dd2a5b1003ac1048a714dd400009082d800009b0a5b1003a41013c14e04b4000014443a48f30bb8cedea081010f1db7241d985dc676f5040808043ad98260bb8cedea081010b166d862060bb8cedea081010d1d6da5b1003b840f985dc676f516c1010f135b6d82e7985dc676f516c1010f16d8c09ba1e617719dbd45b0404021d6c08b998cedea081010b11ad81173319dbd4102021626b6d845bb8173319dbd4102021e2d8d8137c7702e6633b7a820404021d085802dc068000e4240050b1200fca80129805ca805181a4b014d50153b068000209200b281400010d300761a0000238c0230a182d60a0000f26801a20541c6800008e100800012081000024080800012a40485812012a4040003c96004000094f008e6856420004bc12521601201421d1537d29e0000526620004b4194f0000298a5342f0240298ca7800014b0528421742620004ac16729e000052411c4f152100025208000052485804805247a73cddd43988001270529e0000514122248aa22364200049410f6649bcc40009182729e0000504151c2c937439880012104ca76324d6ea29f12404ede8000049a0433e2280c676c0cf8ee34194edb314e7c491f99d0004dd2404a4680848a20ba4829a4b0001186019cb000118601042d766b400004608049052160480489012f0299251a1944568a479253400000990800009f090b012013e1000013b04f24a9e210b00480565a4ae92dd8690b024024080817008e09d8015c023bf33a352160240278982a4b4d061182a4b5994c1525bad81ff92d34351899ff12195110d39499ff1229c0cc0524ef809c0e7581889845fc48a5b6072e908bf090399cb0001146018cb00011460192000228c02f96000228c02105bf9a248a4d00001142014852160480492040003c160047814af28d091450a465e534000004dc1216024026e08000098c0b2f2a11180005674aebca43e25edad2a1600900aa2698eaf09d21600900ac99e21bc274aa4c3b784cc3b7fe6760680003e7a0054130ef3a99d80130ede4eaa61118000567442c0120154554a86ef09f6880826ef29a80d7bc67406325ed346dea14cc97b5b600001445a33cc9784e6d8094f7a6ed04a74db07ba1b411966d8131edd0da094ce580008f60319600023d80c900011ec05f2c00047b010ebfccb3410e4d0b0a88293829c6871642000492074508f9a000004d419080012381000013b054a3e9c8234d50b1200f8f8011210bb634a8a14d35bb0004c3f684ee9393d8d1a08a288e959bfffc9783a0000242808909ff76047845f89d0c42c4803e2a004a18ad0009f0cdcdbd000012e810d71860276d835c78910ce80d0b1200f8680129e29a6d811ae9e02586c6c7db35d3c0ce84840009508d245346da800009308a72456c00020ec0200001444000049e074a7c937600000a48511b2d6e8d8177a2d66d8134f6e4413a0451249468000025c2a542c4803df200489ec4824d366a46ba4f62452c3d01edb7a9d8481ce0e5bd4ec24011d6c04237a9d8db41cb6c05237a9d8db41cf4d8d52083288e959bfff209402e931aa4106511d2b37ffe412805b0527fe9ad9ca40e4b46b000004a84e931aa4106511d2b37ffe41080450fc19209358000024c27498d52083288e959bfff207c03a819fc192197a0372b3f832453b065643d03481ceb6c6656cfe0dd56a5b6db6d889b67e07d1639d00036ed091a6c03506dda3269b184d3ea0dbb4a5b6c01ba8ea81eda0e740c6a904194474acdffe384900142c4803daa004979469b72852325ed34d800004e844a2a592f09698d52083288e959bffc708600255425a592f199696406d2996964bdfd3a018d52083288e959bffc707a0020c53e9bbc65f99a7d1619d360b7437849a6c0fb4ee86f196d82969dd0de33b08e000122125000086e0218d214e9cac1c19800a319fa347498d214e9f2b086a02c690a74e560e0c40064c6a08b29d3eec1ebd0032634853a79583d7a0040003dec01258c4f12684e4c690a74f958433010eed96313cca8e9c98d214e9fcac2533931a429d3e5610c4043f2d96313d4e8831a822ca74fbb07adc00c18d214e9e560f5b8010000f7500492627891a01db924c4f326801d75e49313d4b4186ab24844f39986593924227823a015b0d0b851b1ab14e1400007b3802735501298a0000272091348aa48000002988000050410000137050b00900a62a26917415000009a828580480511413a4d633949a404e8000004f41d4cda6b5b6000049204000028421a6d6c3413b69840009d083adad90ab33adb000024502016c7ed096c984000990b11676c7ed19d004752dad0cd1b6ba1609cd5b45d0b0ce842c04804f16a724a6818464e92d665327496eb61806d6b4d6d80dae8dda12db1852ba37684e8094435e5340000027890b012013c4e197b5ac652ca18bc26610002729a16124027276a7f2f09d00c4757b4d6c603af8ede12db02d5f1dbc6746140aa1451a000048204045504d0a049a356500003cbc013182685065a00000a2285802402b2a356304d0a14edb000000a49ab58682741992f496b60c22bb78482740621492f6b351492f6e804a94534025b5529ad5419554a04e6649552a14914ec0c429556abc67403afeaca04b40b3feaca0ced8ce3eeaca14e82af146807578a680cc992d79adae96bc09c188ae8226f06741605a1f2b41ab41409571e50486800011ac040705ab8f28246808a90a6c2a0826971e5149a0000027c200002670242c04804ce040000279026616973940728c8c000159d042c012015c5a92a61697394008ce980000ace80731530b5fb9c6010a381a71985afdce3008719d30000159d00a81530b4b9f2160c7008506216973e42c28ec0000009d82054c2d2e7289ac28e92290b01201390561485a5cf53c1c9a8c98000298ea085804805385ca6616973d4f008a3460000a221a463a616973d4f018c68c000149060611784eaa01d3aaf6b00000a486625edaaf09d1822ad5784b1b08b2aad578ce802a10f5eb6c60aae80d589d6d8c05e9d625b6ccc4c8c5e9d66742943148129adb6a0b604adb00000511d065c02ddb008a582c084eb60c234f02d6d83441e04274031aa4106511d2b37ff8ec180114168169adb60d60ee5a08cb6db0cd9ef0772d04a7418d214e9cac1d7d002f63504594e9f760f048017b1a429d3cac1e0900233d4d540474f55263260000a480a69eba06564fd4d3d60789d3451d7c94698a000012b04a0b2e4126800004a41085804805316a8f4c165c8a54800024e08691aef9872640738377cc393200474000013616a0b6f98723416394c840000144741fdf30e4682c08ed8187df30e4582160c7400b2f98721c50b022c232bfa7955a9d0c22b3f2d343191c6b3e412d0c6b39acf90ce3202534ed6e01023a08afcb46804457e5a6804555f20961065555f219d1458a1a314228b1468000090822160480484151629a010b00900a62d56d166b48cbda2c09c0af68b06740150b4f95896c319553b4f9599d6c318da2c4eb32c3666966d16275a9d66a6c59a35b36361b1669adb36db6cc59b2c096ccd9b6ef7966cb0674b0a313b2d0681d89d9686d8a0c4ecb46d2928c800129046292c0ca4d90c9b19600009b092100024e0a32c000131048bc60ca4d914a32c00013e1000013e1085802402b2d23860944f2073a03860944da16046420b412ce182513c9358318e1825133c49ac28e81820ae6bab40089a02314105735d5a00c5472820ae6bab4018e804609619aead0022680a704b0cd75680314eac09619aead0063a02b6614d5a0391a188bd6cc29ab40089a18ea5d6cc29ab4018a1600900acb514975b30a6ad00a3b0340a4bad98535082c38ed8331292eb6614d5a26b123a442841c1a000041e0485848041e04386821604804a4148a71a01148b1c5340000027c242c04804f86b38e6a1602402743088c0002b3a5400002460a16120103816ab12e63809c85802402b22160480484100008140b21600900aa3132e628106760a5cff0e199e3a085812012a12a819731c3f670032e6fce3fa65cc71fff4e8140c734d60085c411c04b600a5c411c04e819435a8d6c054aed7a6b66188bbae2b12d987a59f75c56676049d38d715a9d6c009ebd1ad982718210066b1c9ad98c710c10803358116ccf4ca32a218210066b063b33098534618210066b0a3a038340e29c34c1131a614b2a8a68000026c21a800022209008ea9a990e8000005110000478409c6a809c0554e34c0833a0008d51f896604c4e3547e6759b31699a134d366610ddce1025b0db13a97738419d01ad435981707a95891ad9829da1ea5664d6c36c4c96d0f52b52db336c8638a687502c73a540b640a1157d1d0340003c98040003eb80442c4803eb8054310dc7a2720d0216090088602182a4cc310dc7a21886826148c998621b8f44311a000002510242c09009440e38998621b8f445134000078b00a16012014f05cbe298c71330c4371e88e2d10b024024d02f8060002a8aa8589007cd00800005341000023b020000f370049563a31c4cc310dc7a248c96040000f960142c0240296090b04804720442c012015c50a4c638498442e0f0416324810000f920142c0240292090b048046e05a42c012015460b463849865c5c1e082c70de85c9007c70082d18e1261971700e820d1d8a4000781008d5fd18e126110b83c178b1a6183f27442c09009040be030001445542c4803e0804000045e040001e560092ac2f2a5e0be0858c4805250b00900a480007bf00885824022d0242c4803ca40142c0240298a0dd2f6e8c0003de80442c12011581321601201446059af6a1604804ac142c4803dd804c05e67784e80540003c8c011bdfebae8bdf93a0017fff92c07c8c5fffece800004841540003d880485824023e08947a5a54b840000292f80c0005240003d780485824023a080000298944b4ba30000f5a01151595ad520003d580586e2c65684e87c06000288aa02b7febe8300014901d945bf89d001eedfc4b6cc18c4eedfcce81938a35b009c9c535b06a60514e04be018000ace842c120112110b1200f050054a0a29c19db42c4803cc8058c7012828bda453a36000011443c039bb3832a60737716a53a02850d6a1a2289147d0f52b12340000970be0c0004b84000012704a1ea5624d6e480004a85504a4e87a95896e68000498653c0000a4894f000029892dd83d4acceb01270f52b32dcd000096218f89a70f52b53ad82ba1ea5665b606d9f58613f53a0a7c27e246b00007fe02c6dbc9f09f8934db30b7d9f09f996db0c6db7b3e13f53a050e13f123580fa1c27e24d6c0aa8384fccb5b6c14b2aa0e13f53b606e283306107c73a0001eb0268a2c348c0007a4083157158a348c00079c0b2800002420c5629ad80000990be0300014455019aacd6db6fa0c0005241b59355813adb604d02a412d9b04984d02a433a6d800d39a68db609fa1ce04b6d8747e873813a00132e68d00243d94d7064d00e53d94d70a53c91f99d4011ceb60179435b03aeebda35b60bbaf69adb6d509c8b75e12db6e53c0000a4849ce8b75e33adb057c3baf196db0653df0eebca745052162401e280a224eb1206bc28222f283400020d022161201068122f28686505794680129aa97849a00b39aa978cb58c8b9673552f2984000406048217120101811f0a39b507a3c023ae2b19178d84700009282c64266aa000048c1631f9154984700009082c6347e4ddd59598a71d89a94e11f0000a2329c23e00014217a6524e3b102719b9cde71067599d6de204b0893d6de20ceb33b59c40960893dace20ceb318d1469821bba2d34c64e56ed104b4c639eb76886718c196b7688a742395ed06b0000f3046372bda1ad8218fef378c8d6c631fde6f19340a82387f79bca5b06625b9c3f593c1ceb6d58c0007908521c3fb4865b6db18bb38e1fda453ad887061fb48a5b6d84470cf319b85151ebc00d1d0041560681170682616e1a00002310290a0000fd8100007ca0258c6800008bc08000123811280007e4080003e3010cd0000004f10e715b01aeeaf39bb1cf6e7013a04506dfea6865000013e10bedff5b1a14bd8fc4ede812d222fccec1ace24b490dffa9c1551304f7c73ac306d347e25b6c0223b69a3f33a094296ffa687490b892013c449cb1f897490b89201344000009a2d1b672c7e676cd822b676cbff53a07c917e24d6c04f7f245f996c31477f245f99d000b4a34005694d600d8fcb5ac6c033fcb427400003d840001f5023194340137d8c12358612c54cdf63149ad861d5a2cdbd0c072d8664ddc08b96c2c73a030340a98340386b1628f1ad80c574a229ada94000004c4189e89ad0944b3a202700000a10b68259e12f19db6f414a59ff43794ec61ca5b709794e00001496032ce081e675b606c9e3b4096db0524f1da04e804e4b9a68c38795c09645ae1e57067430e99ca35b0c97b73b4d6c3670da9c12d30e586d4e19c0c52c338a9c53af828040a50993c132068f8000f7404451d4232f09c8347c0007b602742d1d4232f09c86800003fb01345723fc3a8465e10c468e500003f901000009582b27f87508cbc2289a0d400004e840003d50112c6c9fe1d4232f08e2a22000026c20001e980e86b0d93fc3a8465e1246b0c93f8351e825e2163a004364ff0e2308cbc248b5b012d61927f06231025e2163827288001390384d71ee4453a003dee6b4d0353c7b1a096d771ec6867119dc4fac68a74d800022302031ec192196c008e3d832453a000023e08a28eaa3425066bae9a04c20004f10f5268d44a61000268b76b49a35333d4fcb43ea8e7402d4bb5126aa009b7ea5da995246054befd4bb553a3041efd4bb552d0a3bd5172a39d013767469b00001e70225261b6449a6c03b4a61b64cb18d09f6d2986d953b056fd2981bc9ce801cc650d01012d18246800003fa04e5718412d1864d1a80001fb02000009d0966104b46296800005110000f7044a2b210560c0732b21056462008e9b061c841595681cb452c84159568023b0012c8415951a4031d1a830825ad6aa4d04c20004d11d7230a08ef52a0c5a6100027252e461411dea5418e80430a08ea1a9506268304cf8c2823a86a5428b1949f18504750d4a851d006b0341306809a3450d003150d14681948ec69a680a85bd9a04b181595b7b3419d0036f798c996300fdbde632a7400ec90c09358c0aaef64860cb30076ef648614eb00d9775d1a61b17832e6a24d66cdb67fa432e6a6581a24f4865cd54ec00e48625a151ce814706d0340991c1b41a170a818706121ad8a1412c17c30e0ca46b600002430238a3e87e30e0c3935b55928450963743f18706022d80000525c22600014c50898000538426243743f18706063adb54c31bff187061cb6db04e486ffc61c1808e8a810dd0fc7f1c1818b7420000a480db4ce2c09d6d820529604b6db609d5828432c29d6c3e1800088409eb0e6b6cc35d35870275b0292534db9880012611aa2a7496b6e620004884d00000511b8ce1209c021b12571e0ce81534c2412c534c2433ad815128d6c07ca2535b60452a2d6c0001161d0219691104ec00011211a32d24378ce896921748a9dbd3667472961d23fd3b66cc3ca38c0e91fb9d0635e5286b0db6ca08e941235b366dbb0af823a5149ad86a130a2fc270a0396c00000288e8408a2fc270a00476182f04517e14ba50063adb08517e1282280116db661b01145f84ae8ca01474036a8204c80d06f4eea1027206e8a90a3e0a981cbd3ba8408620d000042c173c8362b5062070273c8362b50620e80b9e920dac57b0c40e051421072f4eea102388680002120800040a0496910040a04000106c060420e5e9dd4204711a000041c173c8362b5062030273c8362b50620c80b9e920dac57b0c406051f84d024d0ac200020a08952d02200a221165257e13419424a0001499400040c1424a00014c6124b54880292849400029c3069e57e13429d021250000a22274afc209614a100010e1000001461458af84158073a54840004284495f84714295100002920ae715f08e500e7405087f08e500e5c2c10fe914039d1040008082825ac4010105257e14f914aa9c57c29e4073b4a4b488021420c166f2834e7906c56a0c4184e7906c56a0c4010173d241b58af618830a1dded0d0092176f048d012385dbc326800e471c2ede2952471c2ede29d1cf20d8ad41885c08eb44a0d1c288f68b434000089408e7906c56a0c426048efa88246845058a38ddf510c9a26800027c254467e377d44529a00009d08000029242c0240292a67e377d4453ad830f6377a881cb402ba89110f6377a8802382bb1ec6ef5100c76d800009a2cd88e21ec6ef513e0c62f1887b1bbd15f2c28e809182dfa88a4d054229c3077d440e54910b00900a4a94e183bea2073adb0abd8c1df5100459b61b6b292f21f8c3927d038e801207e3d936bc0226802141f8f64daf018a1600900acb44a283f1ec9b5e051db306354b20ca23a506fff1cc808a25141f8f64db53238e8071d4fd090d023a9fa123401ba9fa12680a84104753f46549216012014928411d4fd19d00104753ec1296d832e7421d9ec10e7645098348400041c104a0469a1a4200020a08a0469a34000040c1250980469a68000080820000278896822009e292813409681292ca04d066300010a11052860fa168073a0202fda093454094940bf6865193000052408da6502fda29d01073a0bf68a522473a1fb4073a137941a0126f286813794683518a107794d012d0440131040000268a50d582b0098821bf3bda9c800004f8485809009f09329dbdba05290b012013a10bf5ed3404b411004d84943560ac026c22e5fde12d0ab3d518d54228b05b5c828e64dc6a114582dae41c738716a114582dae41c63495845160b6b9071d004a218451608d708089a0000013c40f4228b046b840c534745de8451608d70828ed83089de845160be770838e80651045160b6b708189adb00000264265543a114582dadc20a2db63361ddf4228b05b5b841c74007a114582dadc27ce2d5b60f8228b05b5b84f9c75b00045160b433b84144d6c01308a2c1686770838b6d8cd87169845160b6b70838e90b2401de200bc405434a0341602bd80a457a35a0680003c24010000f790048589007bc8035e8d68340000f070052d1100445010a0a6082f4d190d0d0a8c0007828024e64105e9a5234000012581460003c0c014b4220092c0b2d9084e9a1c9a151c54b40880288b4584196c84274d0117c060002923e0300014505f04b468802927c060002960bd42196c84274d031d0a8f80c00050c113465b21f85d340c549000000a382830cb643f0ba6828e8194832dbf85d34045a6ac6196dfc2e9a063b618f5b581865b7f0b61341476c663830cb6fe16c29b238c5e0588230cb6fe11d56828e801196da6a174d0315f8b56d0ce804ce5687c06000288a633676fc060002930f239c13a06a3edb2b400000511160adb7c699b609d00aa6db52d01100565a8b94b609ae3e4b619d032b1468294232b14d0000009b0885809009b0b026ab0252d1100444142c012015937572826ab06766c00004785a5994135ead29d9b02505a746c89cc58410ca09a1c8ca74031d5669a360000238810837bb5832d92d110045134d306f76b0a766db319a617bbd0d073a2b0504b94341c28a0a228a58b848d0000048a0400009060242c090090602a2962e126ca780001445542c0900902022162401e5a00d28000750802315c55814b17094a685e04805250b00900a4800012f8100003cac0142c024028c242c90074f80242c02402820a160120145050630a58b8ce800012e8100003ca40110b2401d3a009521601201430665914b171942c090096c08858900793802000014c4000014900f322962e53ac1242e0900964091914b17fd4b36180000525ba16452c5ff53a000012a8100003c84012164803a540110b00900a30a08ba955c65298100003c7c012164803a4c01690b00900a109a42ea55729c0a40001288125998e72dfd4e802164803a3c012160120144505b90750b2401d1a008858048052685b907740544a1c8ff5e4f90fc9d000e47ff92d8036b3c8fff674010b2401d0600841b803f92859200e81004a0dc01fc9d02a9146818a22a914d000001310485809009882b4549af8060002b3a54d4852a2a409a94a8bbb4334a8b56633b42c04804c842162401ffc020000e73005aaac4a88325198589007fd009a25441918153b00000ff60110b2401cde00b506544192bfa7fc804654589bff4e842c4803fb8040001cd6008583ea4d342162401fd4022a00039a40101d7e90254904aebf4833a0375fa4fccb0045f2ebf49fa9d02a7146d288589007eb008c50001cbe008684e29a000026c22162401fa403a800004c410001cba0080fd39ad0000004f8412ff3813b00e57619c19d0000004d841ff2b425b9c00009c818995ffcad19d0026d39a68611b70be671cc3c062db36317aab85f338e61e051d0ca00231c730f7c089ac01322118e3987be0c581a4da2118e3987be1476d800004585a319062118e3987be1c76c6621e41884638e61257c48eb603708c71cc05af831359b000011440504638e602d7c28b6cc13410231c73016be14741c2990b078687c3000112811f0c00046e05f31b4a000011181000011a8179a000026c21f0c000442047c3000119817d4542c4803e0807400038d4012baac27ea6fbf0090b2401c66008419c71684c2c90071880242c0120159419f30044edb00a7d43f274022b58f14dd41193e1e00027c339a479ada464f87c0005110000009d0b9e91e04e03065a47833ac1d7e9e04bd0000009e2a7afd3c19f4cc7d3d70b67853991c7182dbc039d030e3cd3400f421df2eb94a9a10ef975ca740f394341f0c000444143ce51a0745fc0008f0ca6729aa81f0c0004685cb18e9c32a4000052654c0000a481d17f00022c3364a31d38674060c718e9c52d558146504618e1c073b06084618e1c008e04a941187f3870023a1c51f2d943694000022a092adb68d000024c21c2a9b049a02aeb0c2a9b0ca93c000258800000526db0c2a9b14e82aa5c2a9b14ab35558551a34047403e1cdb048d03328e1cdb0c9ac18446e38736c52c19948dc70e6d8a74114db686875d2d82468046fd74b619340094efac9346872a53beb24d1a1ce847d75c240d0223ebae120d0203ebebae521a04ad1400075f008b0548f87afdee1c8d042c090096242c90075d00a50d5856012c4000095828581201224048a7f0f5fbdc044d000002488000094820003ad8052d08802488000090e02129fc3d7ef703142c09009490b2401d64029435615804a40000938242c090090a0332927f0f5fbdc0c740859200eae01514858120120c052be1ebe1adc04468000009182067e1ebe1adc0c4d02164803a9806940000908242c090097c09ee7e1ebe1adc145b8446000159d154d0b9200f74044dadd6cb7f53b68cbb7f760d7c73aa8000053108024f760d7c73a000014440093dc805af811db601b56eec2b7f8e75b634a0003d301131d6cac1fd4b6d89a172401e880b1b72eec160fc73a0968440121040003a1804453c28c68250d5856012e12164803a08050b024025c242c0900934098629b0898000511542504c530cd4a708a17e12014994d0bc0900a4929a17812014c494d286af0ac029894aa619ba544b408802889193c3012c319099b27860675b00daf9218096db3662f6af921819d0314859200e66010d951ad80d9bd674d6c65098de1912d8680971bc32676c3409716454ca9dbd61b8a2a29815a1f208edb0c6ca8b6b85687c863ac180b43bc3265b6c3310d3b43bc32a7400b3674680088c99126b6c5422ad1193265b6c94d286af0ac029216efad11932a75b6528a88c9952db6cd88b7ca2a26653a1ca07eff46801d0c7ff92681500000930926b0134fd95244b4088029200004885435809a7ece800d602ce6fe96c1b2eb007331f73b0176e1120398817c63a00826bffd91a0ca130b30169f7dc9a00000264225a088026429116602d3ef845b4b411004f16cd0a9a0a88b30169f7c63b00001345b00925445980d57fbe51d9b00925445980b46a3f28e80832cc05a7df089ad8cc263432cc05a7df18b6333291a196602d3ef8c745c0d4c1409b8340002088084b488020880970d090a0000ebc04182a4634000012381000075a029684401238100001204046680968110052854a59c54b404401592164803a901d6a56e73760d1bad94021383a65008ce89d6de37132d02200a480836de3733aa521648039f0104533c5da94d8000159d0540acf0b84ed81cad70da2e33b29b00002a8aad80000123042bdc5d719db62075ee2eb94edb0c4dad974bc675b00331b5c25b06659f31b5c6740540787f712db6032ce787f733adb600dc5dfdccb6db0225fb8bbfba9d000b4a3442c90070a026285694d00d45f96b5aa217012014b90049d3fe5a13419ff2d19d03507e2ab84b6684ac3f8aae33b05161fc55729d6d8636f40555c65b6c66d79fa02aae53a002ac0b4d6d842c02402952008da08ac1096d8c8580480529c012941158213a003f51a0079fa9a019d8ff5aa92d011005511192f61f93983b2da347ecec1365bc58fd9d00001c1020c6d28340a6a768243442c9007682a288d4ed048d014a42e66a768a4d186a4e28b3366d01cb000000a23ad314599b368011db6604698bf2ccd9b4018e9b0c308b3366d0022db00000910834c926ab92dacde13b058010e8c06e4b6b3784fcb2c0b134d8332f9ae4b6b3784fcb2c0f16db3189d279ae4b6b3784fcb2c0087401176b9fc2329558711a602acd96d66f09a82ac0b135b199b661326cb6b3784d4156078b6db3314dc1326cb6b3784d41560043a5780a180dc2052580a4cc0d0000fbe0100007a480296a2007df00a60d09688802248089052c341c2ae149b8d0000048a0400004aa052d088024502b9a25a110048605f018000a22aa5a8801f5c02ca00008860238ba2ac69040be0968d1005252d02200a480007d500a5a22008820200000a1092d02200a282968110052c15a1e174000025e080007d300a5a22008fc09a92d02200a18282ca54b42200968296a2007d10080000511680c595b2b0580007cf00a5a22008ec0800002924b4088029c2a1c605ba1f018000a22aa5a8801f340200008e409294a0bcaf825a34401494b408802920001f2c0296888023702968110053112d02200a308df2f6e863d2dc400f92011355ed6cc00000525b740d57b7400001f140296888023102056816b148000f86011f671682132d0110055841a6a28ab4006ed1d6c0bb3874889d012d110044e0408a7aa5a2200894086a8e4fd9b892b740aac51ad805d051170935b04a14f0288b8cbe018000acea5a8801ebc02000046c1152c4a781445ca7631e96e2007ad008ca78118d2e1cd3c0c40a44e746d8000115040831741445ca5b25a220089820a7174310b873a050cd17091a4a03e8668b849a0000278be0600027881510668b8cb400039ac0112654419a2e53cd20084a88388ddc39d060001cce0089348668b8c9a30eb348668b94b30001cc6009326a90cd1729d1f0a061af830001208108534285c4628d7c18000978200004bc100001258131444629ad800012d05514a3555466b6f8300012b0400002921f018000a308d70aa8c09d6daa04a933c096dbe0300014902855267833adb02549c36865b631723549c368a75b3e0003c1804255fc6096d81aa155fc619dd400068cd35b7c98000930800004d104b141c604b9c00009cb606ccc5071833ad838438c0935b606f8c21c60cb3364b1d1043b81639d6021c3cd78c8d618d47c9c730f0726b62a328f938e61e0116d8c2e9c51f271cc3c063ad9988a3e5730f072db6d8445147cae61e011d02021e6bc646b605c5fc2398783935b0944297f08e61e0116aadb02e1452fe11cc3c063b66102514bf84730f028ec94f00002922141197f08e61e051d1b602129608e61e0e5b6c6c77652c11cc3c023a0000388c01d851415a61a0428000388401000047204000110c0463632c0001361657c0c0004dc171400004bc1033556df330001350633c000132108ce22a931930000525b7ccc0004cc18cf00004f10a4e22eb6f998000988319e00009a2104f135b6d19600009c839c9c404eead84ac535b69c00009a20de6ab35800009cb6312a9355813ad8c94ab34d6d8134b4d604b6cd92b3cb4fe56a75b6043b4a6b6c30896d6b7adb328e524b413b6190948a5a09d6c0d99946b6e50b9b369adb2a25139166cc25b694f000029294f00002988939d166cc675b18777c39b3196c0a9be1cd994eb6c166ee6cc65b6c0b674dd98ddc39d6c0e83cd9849adb04783cd98cb46cd94a53c1e6cca76c09439a0e606f073a0ca7750d015af77d1a3600bddf4d66c0e84af3712cdb05212bcdc4eb607aa86b6076d5d746b6c0dabae9a01506b53512d801c64d6a6a675b6a8d938d6603a996dca780001491b24e735980eaa75b60ab87301d54b6c6219cb05300661023a242bae12068020a50aeb848342614981ef0aeb9486800002310250a830ee0af70e46800004860694c5000086c082c0421877057b8189a0000120810000136100001310400021903a8098421877057b828b4000013e104a98421877057b838ec0197b5a09d18000026c20e7016b06176d9c0213a00b294d061d45b2b5b336c3762592827419405e5343022392f6b1a4e792f09db3000039680746390772f19db3041e41dcdf753ad80001ca4020b40b4d6db02cf4b41094a349bdd063468228a23a566ffffe56bc016d8c1ac5a084eb302e03146b330809e0c0934a800020a0b02304f060cb6a0400052433f5460bc9bc073ad86518279d9452db6d86dc42182f3b388023a081450d01f028a3581013428126b6c000071100893182685065b61a0003878042cc609a1429db61b10b2305a0c021ce802e506a4507e2d65c24379400008b820c5acb848d350116b2e126b60000498400004d1020ce16b2e32db4c40004e417299c2d65ca75b02104baecab0044d6d81784104baecab00c58db1f9a0820975d966b838eb60adc452c3235b05efdb88a58a4d6cc34bed445581cb6db04a292fb51156008e83145c452c521acc2f08a588ab0391acd8630452c4558022685404618229622ac031502000292c2e74618229622ac051d06118608a5aecab0145b02f8430c114b50be2c38e885ca06920a130b941a000101c044b488020380a1728689146c2a4971768d0000049c125a110049c1000009640965717093404b4088028422518d95c5c65aa896808802a89153c6cae2e538c3670d90aa2e1cf0800086c082386c8d3170e7454940d51b37812a4c22600014c40d77c6cde0ce8c0a35c1bc196057c6b837853a42000211020a366134196abe36613429d007b36b848d00228b3d9b5c64d06a6526cacf66d729511000005087573eccc276d806ecc5d4450a9d0101eccc25b0085c417cdb329d36183dc1d5996c03fcc3f85ce2c73a06501b2ed3550000009908351b5c25b288000149064b751b5c6740136c8dae329e4cc8d92694e818d835d709341985e380d75c65b1b364a4e380d75ca7403d546801deaa68050a75d6b191728a1a8984000424825b4401093e4b5815cd54e8033b4a0d083b36824340db4c1d9b41235814a44f23b368a4d661a93b69c8f9680e59800000511d69b69c8f968011d8c14c5aa723e5a00c74d9b0ee9c8f9680116d806898774e47cb4018eb3004e47cd4b8726b6c6196a9c8f9a970116db3609d955391f352e063a96c400eba015d029fea03730509f0340003f10125a8801f8808f0684b444011f817c28e1af8300012d07452c2a614998d7c18000958200004ac10000124810000128814b422009240a668968440123817c06000288aa96a2007d20200008e408000ea2010944568f22a4502f825a34401494b408802920001f380a5a22008dc0a5b1003a78044b40880298a5a044014e1492be4dd180007ca029688802350296c400e9a01325a044014452d02200a50c093656a5a1100482052d4400f8c0580002330201d4c9413a0542509ca3ad812ab3822274360090e9112d81d1d243a44ce8968440127040a8524fd512d888024a083aad20789d0c968880225020f138027896c968880223021413802789d3345e28d6f518000e6e011b685e29ada5a08802688d2d8801cd4023692e579adb732000139734b71003cb0136e95caf375b0ccc6558334d6cd8d80558604b6199b987d58604eb61158a34da5a8801e080800011104000729008205629a6c03a3d566b6c0523d566e81128a34011128a6804aa94d6c6d2d4400fa8100004510001c740269a25552813b1b0000f98102495106d029139d7c300011906450c2830d6df1c00045c10668c51adbe380008a83ca0d18a6b6d51280001130469aa8cd6d80000524f80c0005313e1800088823542aa30275b6c615499e04b6d8c30aa4cf0675b6f8000f18102ab9a412db18d30aae690ce9b0000ff052d8801c1c020402a334d360731c2c604b6c0ef1c2c60ceb072943581349cad1ac629395a6b6c96c400eec04cdc0244a504b6d9869749129433ad80007f080bca1adc60003e841d7b5ed1adb8c0007b085ed7b4d6db6a9900d76bc25b6dbe0300014931e6135daf19d6db00d02e6f196db6124268173794e8dc97681a1b0a5c9768342853c29387bf2b8c868000088c0800011681b14e30f7e57291a00001290694000215020003a1010c53c042187765701134000024e0ea000026c2000109810001cf8080000262084c210c3bb2b818a3a0e92d8801ce80800004c84054c210c3bb2b828ec0095595686746602b6a504b0c1d2d56d4a19d00001048101197b4d0c0bd58cbc25b366c2672ac65e33ad800128e9adb63122a082225b6d999a6f2a820899d3696c400e240410628d1b08e48334d6db6052b490604b6db18a2b490604e8858a1ac3070b146b0c7491669adb660003b6046323245812db660003b2046e823245813a0c28a1a3600010210001d50208051468c96c400e98130bf0a69ad982257f8a04b6330938d7f8a0ce94501728358190b597090d12a5b100392040001010405acb848d69100012c5846185acb8c9adb00002488162d0c2d65ca5b6d9b1d7ed0c2ac5c39d66015554b8c8d6c08870aaaa5ca4d6d98091c2d6a5c3966db1f0493c2598475ad0402c75b6121bbaaa0948359b1d0ddd5504a435b66c7c107daaa10e46d2b6c03041f6aa84044d000013616d9b1f8c107daaa10316c613e0001321559b2525f1820fb55420a3acd90d2f8c107daaa10719528000159d66c120f46083ed550838ed9b04be10820fb55420e3adb311183f0fb55420626b36050c1f87daaa10516d9b271c183f0fb55420a3a0828265e501b10a0003be042bca069f0001ef0215af2834f8000f68158a35e50d1f0001eb020003b2054a0ff5ed1a0000093080efebc24d6182e36efebc6586d1396ddfd794fa6c212a1efbf0f0739b370710f7df87804740205e28d049cf63468228a23a566fffe45840faf34d6c54c71237ef025b21130000a498e0698dfbc19d00237e524196c306531bf29214e81db75ed0d6064b7bc246b61a83092def1935b000004d103a33e31d4f3a8145b6cc173bd19f18ea79d40e3adb02019f18ea7995e05135b6187c67c63a9e65781c5bd6d99b932be33e7a9e65681123b6d998da9e33de7539974040b1d1022a7a8c81a00e0454f51906800073083e822a7a9486804bbe8259d40223401f2efa096750189adb0cb6ff2efa09675028b6d8c2dd57f977d04b3a81c74301a0be06b060d6c190b14359228058a35b7ca0c31669adb0a9292270c5812db0f924000525f248000a623d473862c19d6c3214e1a59432d805338696514eb6c04e1a78c32db604a18e1875c2c73ac07a181240935b01a43024832f59225a4302485380a486046280e758203d9ad1ad8015e9a0934d566c9d18af4d0cb94f0000292cd926e1f8fd2b553c9ca76d134d8a1a1d6c11f8c752b553c9ca76d134d8a1a16cd888e1f8c752b553b83b689a6c50b0ea17200c7d70005f5c005380346b8014274005241800a858068001a354002000684d800242d200d09b0004000d48100056034c88052dc015ab802a160680001f8f0020001e5a80090b1200f2d40040003f550015835ae300044dc01370173c0542c120113a8010000fd4c004000d47b0004ea01461af8300012dc077051e815b1300044d40188400239a00a3e35f0600025a80800012d404000024ec02d89800226600a16048049d806210008e5802f9a1f018000a22a92942bc29b00068c90008000226200a0f7c1ae1e000a4b5c0c0014900000a62d70300050605ae06000a340b5c858348051a05d00068c7000b5c6000897802a42e1742ad70300050205ae06000a2c09ae42c1a4028b026b8c00112d00609b4aa48000053c100000a24090b00900a240b6000d186001000044ac01356dadd0f80c0005115470a42c024028702d80034608004744a

private def blockRank (i : ℕ) : ℕ :=
  if 515 ≤ i ∧ i ≤ 993 then 0 + (i-515) else
  0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let slot := blockRank i
  let first := (blockOffsets >>> (20*slot)) % 0x100000
  let next := (blockOffsets >>> (20*(slot+1))) % 0x100000
  ((blockSizes >>> (164*slot)) % 0x100000000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x1000080000040400100010004010004402002065110000000001080004000002020008000800200800220100103288800000000080000200000101000400840010040011008008194440000000000000000000008080020002000c0200088040040ca220000000000000004000400040010001000401000444200206511000000000000000000020002000800080020080022012010328880000000001000020002000002040004001044001100800819444000000000000000000100000102000200082200088040040ca220000000000000000004000000810001000611000440200206511000000000000001000000000000800080020880022210010328880000000000000000000000400040004001044001100900819444000000000000010000000020000040201082200088040040ca220000000000000000000008100040001000401000c402002065110000000000000040000000000820010800200800620100103288800000000000000000000010001000040010040031008008194440000000000000000000000800000002000c0202188040040ca220000000000000000000200040008004000201000440202206511000000000000000000000002000400200010880022010110328880000000000000000004000100040010010804001100808819444000000000000000000000000000000800840200088040440ca220000000000000000000000000004004000209000440202206511000000000000000000000000000800200010080022210110328880000000000000000000000000000010010004001100a08819444000000000000000000001040010000080200802008040042ca220000000000000000000000200080000401004010048200216511000000000000000000000000004001020080200802010010b28880000000000000000008001000200001804010040100800859444000000000000000000000000000000800800802008040442ca22000000000000000000000000001000000400c010040202216511000000000000000000000000002000080020010806010010b28880000000000000000000000000200001004010002100a00859444000000000000000000000000000001000200102008850042ca22

private def baseStarts : ℕ := 0xad2ad2ad0aceac9ac5ac1abfabdab8ab3aaeaabaa9aa3aa0a9ea9ba93a8ba89a87a84a83a81a80a7ea7ca7aa77a73a6fa6ea6ca67a61a5ca57a51a4ba48a45a41a3da39a35a31a2da2aa26a1ca12a0ba06a009fc9f79f29ed9e99e79e49e19dd9d79d39cf9cc9c99c59c19be9b99b69af9a89a299d99498c98597c97296595894993b92f92192091e91d91b91a91891691391190d90a9069028fd8f98f68f48f18ed8e98e58e08db8d88d58cd8c78c08b98b38b08af8ad8a98a98a58a189d89b89688e88a88487f87987386d86886385f85885284b84583f83983382f82a82682181c81781380d8067ff7f87f17ec7e77df7d77d57d27cf7ca7c87c47c17bf7bb7b47af7a97a279a79178878478077c77877477276e76976476075b75675274d74774073873472d72571d71470f70a7047006fd6f96f56f26ed6e76e16db6d46cc6c46be6b86b06ab6a26a069969268a68467f67967366e66a66465f65a65665164c64764263b63662961a61661260e60a6066035ff5fb5f75f35ef5eb5e95e45de5d85d35cf5cb5c75c35bf5bc5b95b55b15ac5a75a159c59358b57f57c57857457156d56b56756356055a55455155054c54654053953152e52952451d51851450d5064ff4f84f24ec4e54dc4d84d44cf4cd4c94c34bb4b84b24ad4a94a449e49749148e48848447f47947346e46946545f45b45a45544f44643c43643042942341d41741040a4053ff3f73ee3e63df3d73d03be3ac3aa3a83a439f39b39739338f38b38738237b37536f36936535f35935535234e34a34634233e33933633332b32331d31731230d3073002fc2f82f32ee2e92e42e02da2d52d12c92c72c42c12be2bb2b52b12ac2a629f29a29428d28728127827026725c25725124b24523f23823222c22722121b21420e2051fe1f41eb1e21d81d41d01ca1c51bf1b91b31ac1a719818b17e17216415415114b14714113d13813312d1291271161050f30e10cf0bc0b90b80b20ac0a609e09a09609108d08007406705804b03c02d02802101b01601100e00b006000

private def baseChanges : ℕ := 0xbd98bd93bcaaa9a193d0bcaa91bcaaa491a991a691d0bdaa9190bdaaa99190bdaaa69190bca584a584baa595847766bca567a567a59567afaaa8979484675aaa9d97948474675abc85bc57bc5728bc985798bd95b8939357aa9893aaa29593aaa9959391a2919491905a46b9a897675a46a897675a469774675a46a2956d675a46986d675a5746a99896a99893bcaa9886aa989786aa988b86aa989083bdaa9883a1908683aa8683bcaa947cbcaa9391837c7b4b4627aa9593837c7b574b4627837c7b574b4627b6a1838068bca98583803fa4939063a493907663a493906d63a5939074639893633fa120b7a120a56320bda56320b7a57763271fa55a271fba93635a936346934620bcaa97749d947472a9983faaa998463f98853fa998868366463fa9988683663f2898868583663f848366643fb6a1938380655e4c1fb8a49065635e4c1fa49065635e4c1fa49065635e574c4b1fa7a49484736c655e4c41a7a494938480736c655e564c41a794938480736c655e564c4140bcaaa794938480736c66655e564c41aaa794938480736c66655e564c41a794938480736c655e4c413fbca794858483736c65635e4c413fb9b974b9b93fb9b663bd66b6a6647464a794643f946664a4946463bba98c75a9988c8775a98c85759375209867988567847c7567b6a7965aa796745ab3a7965a3fa796715a3fa7965a96635abcaa968784665a46968784645a46a4968784645a46968784645a463faa8784645a46675a4697a197bda1973faa988471b3a99874aa987b74986d908780746daa938780716c462796938071a6969180713b80715a573b969580713b28a99896837163a89896837163a88676713f968671683fa9807420a7979687746320afa78475271fafa784753f271fa7847528271f9d847568271f9d847566271faa847566271fa8978367a7978376679d96865a9d96865a3fa896865a28a88c86645aa986665a97837571675abcaa9486777546aa867775574b46a998847775684698817775684b46978766463f988766463fbaa9987c655e4c1fa9987c72655e4c1f857ca8857caa837ca19897875f875f9895725f9585288528a9855728a6989787756d4b9887756d4b988075715f4ba97c675e4c4130a9957c675e4c4130bcaa867c675e4c4130bcaa867c675e4c4130bdaa9886bcaa9885bdaa9885aa988c85a2918685aa7bbcaa927bbcaa907b35aa937b3f35957b3f3595857c642895857c2827857c682898837c592898807c593a28989385837c5728a982756d685a5728a9756d5aa982756d5a3a20989383756d655a20a99583756d5a4120bcaa8583756d5a4120b4a2989787bda2989787bda29897874098978740a98772aa878272b4a98776aa8776989181766c989281766c40bcaa92865a28aa865a3f3528a99787685a5728a197877773665a2893877771665a3528978777735a20987774655a20a7978777745a41207775675f4ca998877775675f5e4c8767bcaa9486676546aa918667654b46a997866765574b46866765574b46978765463fa19787666535a19787666535bcaa948663aa86634ba4938663574baa8663574ba9988468638765634ba497876563aa9486663faa86664b3f988468663f8777756857403f98645a403fbcaa8b8277736457554735301abcaa8b82777673645957554735301abdaa978bbdaa938ba197938ba7967551aa966751bcaa45aa97754593664a45bcaa901fa497711f9387711faa933f1f824ca795827b4ca795827b594c96827b68594c9686514c41b3a9987ba9987b63aa98807baa98837ba5968651807751804d4580634d45a998801fbc98943f1fa984413f1fa987847541308475734130b8a897867573674130a6978675736741309787857573686564594b4530857365b99c95679c95675fa79545a7956645951fa4953f1faea9985abca95abdaa95857b59aa9591857b59aa94515185835651a7a58b767341a78b85766541a7968576654541bcaa90857665411f7665418776655a418776655a41a5978776655141776556514186776730b3a69586776730a1958677675930a6978777675f30a9978777675f30aa8677685a30987768665a30a9988276684530807668634b45403530a99280739280735ea997827371a77397867335978271656356aa97827671656356776556a99877655651a39286773f9286773f958777653fa8928277683f95867765633f35957765633f35978673bca89687736787777367a897867366bc9786737166aa9786757366a998777366a99780714187716341a7978771413f8677411f658476676530a9654b462720a19382746c4b462720bda19382744b4645272093827465634593868274651fbaa79786746541988674656341a89783736635a79386746530a793867465301f978674653a3086776641307768665a4130a4927b73675a572cba987b73675a57412c978773675a572c1f8773675a57302c8774675a5741302c8373685a57452caa867c77765a534b4a493f3d352f2c201a11a97c7776675a534b4a493f3d352f2c201a11a998a998bcaa9886bdaa989686bcaa9884bdaa9884b4968684bcaa867baa96867ba594817b9383817c31b9a893837c6731a893837c6531a893837c5e31a99883743128aa3a3128aa93823a312894843a363128bcaa917b967b647b77644daa947b4b987b674b9383643093834b30a998833b30948427948427bca99787766d5a28a9988776726d5a28b4a99887756dbcaa9887756d9181756d6c81756d6c40b7a796837431b4a79683744b3196837431877466319787733a31aa773a3631aa948677288b86774c2886774b28a99787776728aa7b7766289877662886776c67665a5228a591a29440aa4b28a59427aa9427b4a29787866797878667a594686457946864574d30bcaa94686457469768645745a5978786645794867b68666457866866645745aa8b6867574baa867767535249301a7b7767665352491a9783736653524c491aa7987b776653524c49411a9d93827465938274655a46938274654645978674686541aa8c8373664caa95837366524c95837366524c9883775e4c41775e594c41988782746631a99874664c31b8a49386776530938677574030b6a49787775e5740309787775e5740308c8677666557464140309575686665574140309584746665574031309485746766655740313097876d5897876d58a998876d6c58958475583b958475583b3a987567583b3a978775584d3b96876c6665584c9487655a4197877767655a554b4741403f3a2c1a97875a58554b4741403f3a2c1a74676557554746413f3a2c271a6766575547463f3a302c271a8276676657554d473f3a312c271a988576676657554d473f3a31302c271a958476a995847776649685764daa968576664d7776584d98958477689885777568a99877684d409786765a975a92827468665755534947463f3a35302c20928274686655534947463f3a35302c2820a9988274686655534947463f3a3635302c20a798827768665553494746413f3a35302c20a2928677686655534947463f3b3a35302c20aa928677686655534947463f3b3a3635302c2097867676bca896877667a98777767267bba897867665a9989786827675659777725a8772645a9787725a4b86775a287768675a58534b3f3c35302827928373665853523f3c353027928677665853523f3c3b353027978676675a58574b493f3c3530271a756858574b49463f3c3530271a988373675a584b49403f3c3530271a8273675a584b49403f3c3b3530271aa494817565bda49481756665bb978175654d9787756528978775654b7465368474689184766831988675685931

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (12*i)) % 0x1000
  let past := (baseStarts >>> (12*(i+1))) % 0x1000
  let center := (baseCenters >>> (209*(i/16))) % 0x20000000000000000000000000000000000000000000000000000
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
  let labelWidth := (0x241b6db6db92492dbb0 >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (restoreWord (finiteRowWord block (i%16)))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def active (i : ℕ) : Bool := decide ((8253 ≤ i ∧ i ≤ 15892))

private def kept (i : ℕ) : Bool := active i

private def rowOrder (i : ℕ) : ℕ := if kept i then (fields i).order else 0

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨rowOrder i,unpackEdges r.edgeMask (rowOrder i),r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 5 k E (witness i j)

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem diagram15892 {V : Type*} {G : SimpleGraph V} {a b : V} :
    (∃ xs, Placement G a b xs (db 15892).order (db 15892).edges) ↔ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,3),(5,1),(5,4),(6,0),(7,1),(8,6),(9,7),(10,2),(11,6),(12,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have size : (db 15892).order = 13 := by decide +kernel
  have edges : (db 15892).edges = ([(2,0),(3,2),(4,3),(5,1),(5,4),(6,0),(7,1),(8,6),(9,7),(10,2),(11,6),(12,5)] : List (ℕ × ℕ)) := by decide +kernel
  rw [size, edges]
  apply diagram_iff_marked_list
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private abbrev Good (i : ℕ) := (if active i then pairedRow db mask 5 21 i (rowActions i) else true) = true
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
private theorem page5 : Segment 5120 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 6144 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page7 : Segment 7168 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page8 : Segment 8192 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page9 : Segment 9216 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page10 : Segment 10240 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page11 : Segment 11264 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page12 : Segment 12288 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page13 : Segment 13312 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page14 : Segment 14336 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page15 : Segment 15360 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page16 : Segment 15488 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page17 : Segment 15616 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page18 : Segment 15744 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page19 : Segment 15872 28 :=
  by decide +kernel

private theorem allRows {V : Type*} {G : SimpleGraph V} {a b : V}
    (i : Fin 15900) (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :
    guardedRowValid db guard 21 i = true := by
  by_cases live : active i = true
  · apply maskedRow_sound db mask witness encoded 5 21 i
    apply pairedRow_sound db mask witness 5 21 i (rowActions i) rfl (fun _ => rfl)
    have ok : Good i := by simpa using (append (append (append (append page0 page1) (append page2 (append page3 page4))) (append (append page5 page6) (append page7 (append page8 page9)))) (append (append (append page10 page11) (append page12 (append page13 page14))) (append (append page15 page16) (append page17 (append page18 page19))))) i
    simpa [Good, live] using ok
  · have dead : active i = false := by cases h : active i <;> simp_all
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (_connected : G.Connected)
    (distance : G.dist a b = 5) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (yes : (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,3),(5,1),(5,4),(6,0),(7,1),(8,6),(9,7),(10,2),(11,6),(12,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply local_search_from_marked_row (total := 15900) (root := 15892) G
    distance cap floor ordinary atA atB near db witness (by decide)
  · exact diagram15892.mpr yes
  · exact allRows 

end Erdos64BoundedCycles.LocalDistance5Region1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near yes
  exact Erdos64BoundedCycles.LocalDistance5Region1.complete G conn distance cap floor ordinary atA atB near yes
