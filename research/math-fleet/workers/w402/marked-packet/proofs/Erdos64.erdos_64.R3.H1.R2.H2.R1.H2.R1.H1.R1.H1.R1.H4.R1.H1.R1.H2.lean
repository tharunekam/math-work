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

namespace Erdos64BoundedCycles.LocalDistance5Region2

open SimpleGraph

private def blockSizes : ℕ := 0x39343e4655435e4167d2dccc80000551f5006131b24aec180afe32bac2bb9e0b490000848ad183142134a88d6e8c4e2585e39a10de9000000003525b0a48b7e342e564240206b463136800001b9acb82b281845030163f866ac193765a3890000000051c04b53a82e6364baaa806d532c79538000000004cbc818c564f1c264a5927234c518a368000018938623c6826536a6332c622be5f32d064e900000000758280555859374a272e2223326747ad800007531c9638744313a4c160c4c04455314563e9000000004d62237e565622252e7b9fbf517e36338000024964ac8952b3256b6430c0d6534a95c608790000000084202920975b771e2a7723292a5da8b7800002a144d2cc9993c6897190b4a04626ba63a2f9000000002d6062382e5b40303a46594d485f9f608000000003aaa3d366d41414b313b4048504c40a78000029a34926941930ae36160a09c545c41d6ccb9000000002c8caaaf66a14a3a7d34353636202282800000000572d1d9bc3bddc83a4566064734b4fa6800000000d7845f845a633f6292adac4957635857800000000254b78a44d4051663d592f58522f3751800002d965745b5843284437221868231e8b574949000000007a575d742b2a2924462a7279312e39ae800000000304149fc9d6f731d7ca8909724628762800000000000088a8e719b3e7364d83450496dda4700000000423e514e4b6580a19f3a2e2e30245031800000000291d1f2f5e328764a797e4978c78444a800000000704f48482f78ad50402336353c2e37398000000003835385ebd72ae934032373b385d493d8000000000000bf1647cf3428d7bf1a656a128a50700004acca1939570ec6e991c22172466ea90e6ac9000000003174342939513661613b2ea640ad57be800000000476c42784e4c4b7a9555754e325634318000000008c555738247890304f2a526f40472129800000000784e3f3c293c634fd25a595c4dc8df558000000000000c4ca7d26ae4fb683c9da47b0e16e7000000004645314398987283446d4258934a97498000000009583607841344043475a6b2975582c3a80000000042212c664a856a4890904a43495f4b4f800003109d868050392a6a34ea8c9c2e2e1b1a65d900000000b2784d4d353e2f88466c8f547254554c80000000000004b1a8b047e3fd1a0ba25ba9e993970000170fc7f1433a84b6401f1f0aa85439146c43900000000773d979555191d53a156976451523b358000000002e4f2c33282e36712b2d7835509dd7ba80000000080313d96ab5453585d3c88c72e2ea2628000000002f1b87ca7b5252589d613b5a8a93bab1800000000a42a482c374d2425463428222f371c22800000000253d25435464c4f44a4b5051d0534550800000000455c8a2b6b5346252d5034222758372c8000000001d1c2b3136593c4b5d3d4c6d7ebf4d8e80000000055707744ac837e3b483c38404343235e8000058be5db133019d3a571f0ec4e8b3f1e4664090000000000008aea3c524862cead619bf7691ab97000000005f1c2a2d413c9b426579d3a5735c8b958000000002948739d313928375836364d587c575980000000000005762bc55cf5d2ae98ae488afd4387000000004d5629353d42633d61434a51444551a8800000000577f73822d5d58386e4c353536313f4c800000000000060c5c7b6efa2a864ff3687ac9be67000000004672cf7cc1b0e4ce9a4ba88755edb2b380000000062692f3934353f91adaa4a3a3968767f80000208e4743d1e2312c211b34f04ce59a517c429000000004cbb994b474b7045493b3d83744b3e27800000000396f9a365ec2aaa5313d303e44303e77800000000a89ac17c2351976676382578524d4a2c800000000000056a1ab169b5841e53b4d146b16bd70000000042673d48452b635dad2e7b6961232c3c800001e8d08828189bdacc561a4576778d9bd764a900000000cee249363c5044785b996a40364276b980000000068463c3f1f27a9de3e505c36412e35248000000009ec1606f4f5b795f63a1926465616614800000000429d61d5d4f7a6e0755b45504a9a684c80000000065603c5c483e2775cc6e1a692ed8fa52800000000a75653253c32953f20a323393d5895928000000002ea3572e522a1c592b7a2c29214b3f338000000003a30b46caa61405e45363ec56c704559800000000eeccdf6bd735c12a68298c3a8032af4380000000032319d3f443228789ae07b573a3b764c800000000882f3b343a1a314b392a3a5839383d3e8000000000000d30d54ba9e18d366a9e44ef530d3700000000517c5fb8f27cea3cbe384c553b2331248000000002586bf8c573c382e3c372d553e2e3b7f800000000564c6f404e3744373d406b498e785473800000000422853263b555e41624145293a85a1b4800000000e9572b2028657e524924225a5c347a4d800000000483f843a2f8caf2e33357d60712f5c4280000000000006adb3c954c9c37868f07866ada2570000000041412f353059565696d2ca99aaa052698000000002f91a53e7737355e5c394a2a42532f2980000000028332329251d222685523533847f2c2f800000000424237471d4a6f502a378d882d514f3e800000000213745343c5099447d3d3e687e263447800000000796860664b4c506d7d8d965caa86c5408000000002a77336a4d673a3a21237c862e6c341c80000000037796461ac4d68413c1d31724480383480000000063432b3f44424459856b79ab45423e42800000000000074c5b396cfd1b67901d3d768124070000000087734a3637313736363f5393a8a5abcb8000000008d403a42556526272c2a54523c521c2a8000000002e5633391d70c3675d59363f383738488000000002b3c312c3535403d2234d0d03c705c40800000000563d38305e966ca6376a3568436fc595800000000262937322735406e5e9c543d2a2d28528000000000000a0f57438072bda77b281c46ca265700000000444347213c468345642e3c4a4a29372380000000034301c232d352b465659649263663c3880000000000007d0ac58b3baf38833ac55f556a4e7000000000000c8d2c388b0a4c476ee261bd1e5c970000000000008b569428bd2db6c11296fb24cbbf70000000028629aee47fe64392a326765327e9e308000000000000950dbbce4d9dcf7109fb836b9c44700000000653a423a3e3753513036513692c86b32800000000463630856e6e29226a6f2d3b2d3c412480000000000006945f3b68f5d4c56cfc5d76c5eb970000000000005ce9dd0dfeaa51a9762d8ac60927700000000000054d1c4078e1a348d560cb4aeed4a7000000008e6762595c6b60555e61706736414b58800000000b78a609459bd4138765672313a5a36438000000006b23a863233437546a8d6292335c6633800000000413e293a7cbd80798562663d4d415a63800000000000052b50b188710ad507164fcd7ebb170000000040273531542f7866853b3c2a3c3d3d328000000004d505853556889635d161e2e83722920800000000202d3b31305f65873c5644353b254533800002c11a203738180804a1793c965c1d1ac562d90000000000005c8543366cd02c73ef9e692c613a700000908cbc4a161a1f73354a00b427190dc487690000000000006fe562558c1dc37b99a424ed18c47000000007c5055101e222771924e3633452c394480000000000004cd604736a97c17769d4c52af6497000000005e9ff3d15174428138253733506871288000000003123462b32345b2d2c243036475780498000000008b3e40363d2b38351c32354a71695b44811c4a12861460c8610f455a0f881555d1a35d923a000088a35ab9acd14966be2128e70c3d11d97652900002ca0592c945af53cef568a9c2de149e9f328900000000bbe039405d603b484c5b414a375b3e2980e84d0c8340cd0428c9b64cd7801372205415049a00006c558804f5b30cb2fa1d299cc6884338645390000000024242c32bc8ab35ea3a04736423440908000000004d40409296944a3d45524f8c39434e5080000451356a769437b82dc65ad0d8a530a3cd92c9000000003943e98a756f55383d1b444852703738800000000302b372b242f38341d3138489dc7d94e800000000715b59465051567823a856a845504e3480000000032a8bbb07480a75c313a3c43702b5a81800000000685b474413171b8d7a4f514e704b6175800004ea187233411a0a8291c0eca2bf3b38ccd18900000000b1bf364249485e3a4754565a575d121d8000000002e4fb7807b413b3f37473e4634424ac48000000000000ab35e4556bdbc9dad9d1a8b064e87000000000000a0d5b3342d599c528d6d6a4c203d7000000002527436d8b6c4c7146342e54ac7d4f4c8000000005a515eab733237312964647492a44f3180000000000005333fd33ac6959ad09db2bb0d93a71841d20c863eaaf2e4bd280982f06a2243912c2ea00000000425c9ebfbe38245456464b4d3d1d21268000000000000a4b62b28c78ec282d57a4b1fe66f70000000000008912eaf5e8a4b748bb43c5ef159c7000000000000413e5279ed0eb3914a44b38817cc70000000084a45460676261606412243f243e75ce8000000000000a4e53cafb8e95cacb5db948a59b37000000000000769153073d62be9310ea9575ae5f7000000002f3e452b393d4d1b202939606593474781504f150681948d0f48c201143951783a9262589a0000bcc7cc6b68b2a8bca82f281e284513220e319000000005c4d54bdac4f4a598b4fb47a1e956bef8000092ae516602886c38a3628c9341c1312c442b900001e10c886c8c86844241f9d0eca72f8cc788890000100a8eca7399f8ec801dab99ef2d0bed7878900000000000099ce3afa8d5855d99b6c353354ee700003a9406e27120c4d83e388f05a79ec4cf882390000000024281c763532201da5a0571c642d31678000000001b64271b4555bc6cd232613733405a48800000000000052ca2d25e7132a7c710a56e6d72f7000000005c452d8ca72f57239c364796b9daaf698000000000000b18693478d79527aadd3b4795fb97000000002a7f9ebebbc73e393d41495b57232f2a8000000005c5c5f248ebc578784bf99331f6a2f548000000002c4f494329a98430233b2f452a3d42b08000000004a476b233c3b679fda363a3133303c38800000000222745b5774b3c3c40323f421c2b2f3c8000028930f0170f0b11ecb8a13482833f874524990000000000000000d6ec6f86ab5c86aaa88b1e7c6000000005a4c191f8280accc53323c331d2432338000000004546382966508a442d343b2f262b2f438000000004d3b40494c4d50484b984d52609453538000017198ac8f4fbe5b51244b1888d123bc8884c9000000000000712db7ba15bcb17b1d5366ead0b070000000031376a40654a525258212b2b2f3181cf800000000c162bc5cce6865597c75595361532d7b80f0a81fcd85624641ec2251553c0a442d051504da0000453b5c95f6b58a2078852824c3818a75b8db90000000092317a9a36328b308fa5ad973124e59b800000000f6a47f934a4d4927271b472f62392337800000000263645274c252542bc70a04a424a5d3780000000000003cdebb56b01eaaaf40f2e68c9a9b70000118c8484792cd66ea25c9a0aa8b3791cf86e90000000000004b6f335932abbd44aa449595edc570c84218c3d3f41c0bc370ec4b10115291215665da0000141252851561e4502e28e0f92761b8a08e299000000003e1c6a707a65623649545f826d6146718000000005c525042494e5112233daf587b53372c80000000000006509ba15cc5d77706d2286d61cbf7000000005713522e8054edb84a7c4c77658369298000000002e2d1c2d8c2a331d25313d5e3e4f1c218000000005b8f856c60726f233c1844209458954d800000000000068ce6b3e562eaaa75d5b47ca15bb7000000003f30c9904f7d574f54415f6a2867622e8000019900362e278b0682a199ea26482110c824a9000000000000965cda6ed7a7a6717593856b9c2a700001088856391508c808240c25dd1151af5005c9000000000000bb1a63478f1f48c942fdcd32ecda700000000a33c4f48431b3876568585843942484d8000000000000af2d45789369114ab1d3c9ca15b4700001a118822920194aca14027e1d17c82d190b6900000000b952745242557573312432262436393e80000000042cc7e302b3733253934762335323a2880000000089494231453e181e3488843a24a6252c8000000000000a769c239d4573a4695de468d15bb700000000000032876caef4513292adb7050918f67000000000000d8a142c7ae99deb599f3c48cddbb7000000004d335b596ba54853404f2e3c4150561e80000000018134c8b8ad25d5032362439577f383a8000000000000834679241626f5e7fdbb644bd8bb700001906842251b8c8882e1e120aca73b2ce02869000000006e875445483b603546242a4c415945bc8000000002834384d22273660475273819a51634f8000000000000bf2acd5a562abb5ef5ca357558247000000000000d0e9ef98e95a328d9de454abd84470000000000007b36b439cb9cc097231519c6e4ae70000000034367f37933457705a5a591a1e212d4080000452a49a70548b48c997a2962498b0c4cf8ae900002e250f82e75b99f34a654a8545948210aac593bcdb1b8e038eba16079274981b903264821005ea0000000059526137602fca55b950599f3d82958f800000000466d9569633b89f9857873655e99582f8000000005555414f63b95f5c463a583a433a5b678000000004638111f5d948c4b50711e2473201f2b8000000002f2b5f682d4d4e2a5e7d2b8c912b36a9800007aa151e9c47230bc936d4c9127f2913cea269000054b4c7436370b0c62f1eb7b6e2a3b96cb840900001d87c50601e1205265561e0b31b1397d28399000000002c3f5a322628658c453f815e4324316f800000000c951511e3f5db1285a543455314d552f8000000003bf0cdd12553942d4e5c574d343d4b53800000000a0696669405b3f3c3b49b95a9452764d8000000002a53523e311e484ea6bcc687d5b62d93800000000c4a55da64c3b7e376738382122602d3080000000053331c6de7cee06270538140474f69698000000004b4f64b67450754c5831574c758335308000000002f3032292f5a86af574b5c7248683b6480000389349e6d2b9546ed44d94d3c4f1ca5d012b9000088c68f0e9abede5ec71ea1876463c104ee6a900009f9c54aab5e27d64b34bbf4aa341b1b8de5c9000000002f4288323c333d26a2ea3733263d3d2880000000040525250a56c5026677151764e321c21800000000000056d55d18185b40848594c72aaaa8700000000423f2c81957654513a2a3a361d318d528000000006c654242212f3422698f6e3b1c4a5c5f800000000494a59714c542018209b6e5028364c2e8000000000000a6f28b47ce2836e16b5f7ecf17387000000006c585e63e7e99052523b40424c493c4b80000000057627f8d9ca56ab592d1d238823d79578000000006b3a3a22237c883672351c286b5954a680000301806a300e8e8fcee98a795abe33a3c78509000000005a404666516194392c292d352c2d3330800000000391c2d3640343836212d478e7b4f3132800002e97cc459562b8bab273cfd6c4671228f0239000000003d35b8965a5029245b752f2d3226482a800000000876a457fb14f4d313d43ec9c6b6d1d59800000000d076b24d296e87621f2a2e42704e52528000000004b2d6f75593d6641462e3e4542358d84800000000a99f453c3a3b2533363c64132056353a8000000006e4c887fc751af705e56682c35482f78800000000ad50402738363e2f38392a363c61c173800000000947a27252d302c4430244623275a5c34800001a1108421148d8602b1f9a14e887044d3f0a90000000043bf3f545a402b372a1b7fb68650362f80000130e86c25279244e323d0ba10493592486339000000004a3b4542695495815a7949313f2633518000000003bf4375a3b3d283250b68c486f554d4280000000061402a393e3e124d676ac56470652535800000000567d7631253431232e8065323b3b1c1e800002d1e0e25329968a060301fcf43087c86468f900000000a855427c5e376c5e2c636b3a51525d43800000000000054c274f4b3aabf74f2e3f788dbbc7000000003f5041cf8cc973d0c2f0d2b789845a8080000000052ea5c5e2552592d602d233a4a704d47800001308848a129c38b0541910c4028231685e249000000003919144d519071284a5a40325a48534980000000032343f2969552d27323a5f365470e9898000000007f452d5a70ab5050545b78372a3e5666800003c8b45a291b0a0ca43911d936731188064749000000008e5232e376573a331b2a622e694e4c2b800000000392b3d535b5d29324d589d2b6d59402a80000531d8fa42269047847241084a6244bd9bf129000000005b6298513936207c7a752e3b3930413f80000000042995a7f3d4f32394a4d303d4151481280000000000004316756b0e9fbb48d5cdf38bdbba7000000007728464c6c5b60cd2178537575311c5380000000039382e57321d3063dc8b37293b3f2c3b8000000003bbc4f90456e8a1d265023545031263e800000000472d5f93263937a7fd555c5b2a2a313880000000000008ac1bc2396ff4388f1d6ca0c5daf700000000000076f0ea9d77ff367489bbb6a89e62700000000000062f2fdc6cf1fb46ac1eb84ccdb677000000001c28293a6d3337412f435e4297ce763b80000000000009cedaf1e7c22e965c13a45b25c3470000000000005ce5c1e7966a657ee213e64e23c470000000057354042b96a56534553501812272a2c800000000333f3733302d423d353b253c6866875680000000064554e6363623787797fd29d4625545a80000cd781c63d19934643e3aa30607b1a87c643a9000000007f71433d301f3d76cfa75f4f475a57628000000007f5c212f3b411c343e464c444441499c8000000005db55b73532f4e57372a4b31383732338000000007170a99330364340252c343c3c3d212f8000000003f498d485d43474781422a2e5eb552728000000000000ddfde6e64c9bc748b583178f2a4170000000000009513ca043325cfe5f7039b6ddc3270000000000007ea55b1a70191d56a5e47573b07e7000000000000a6edbdf6301f2b72ea3aa66e1f397000000000000b0a16daf192b3bcd3634468fa0c47000000000000266d1276976e49690e02b7f51fdf7000000004643304045213034404153456c4d94f980000bb516f4c918170543347aaa044d62250b44690000309786e8c6db2a249e622450a4d279952c489000000006a3672325730392b4d5ed9655f6662558000000006a3a9155465872af6142654737423e2480000189351a5923934ae5914b361e2b181ecd0819000000003b3b4e132c6484ce59615771283649608000000004d5649464ea081a64b33503272565c29800000000535929353f22363b3839d09756865d558000000000000d5579fd63b33b575198c2c5262217000000002578864d385a3135282c3c31223680a3800000000d07b924f2f5053613531515931503781800000000d72e292b32454e71a86361824445594780000000036413f5b594d3f5e38494644282c81568000000000000aba565afaf674a8f09bcf92ca34e7000000006d6b25388a94fe6c59914e3b264c25318000000005c9a517b3c2b3a2b205363865c825a398000000000000d72a5b8f5b37cb5ac64608d06779700000000485c7c8e5c56623a4d313b371730513d8000000000000e6f5ce58501fc68928b9bc5ce6f4700001714c4c26110a4422c2f8c8df067645546bd9000000000000bef724a92b1bb76d338dad39b8c8700000000565aa336473f3a23357f7ad56e70656280000000000006d6a5a6b1ed85a7985bbe929ed75700000000000080cdda862c5cb79285252586d1ad70000000048556d4d554e121e90aa2f4e57352e37800000000000050d592452e9fba46b5f566ef2033700000000464a2745313b4081443e3c4533403d21800000000000046b97458ab65cffdffeb37d029c7700000000487b61696c3e525d6a6d804e508b49588000052bbe4eeb3c90c4647138c14256198e4ac93900000000b4633c294c4f74ae4d7f2a362b2b3759800000000000080a1aaa40b14bfc2d9da24f175e1700000000634a54523b1d486e92b27736335a2b3880000000000008ac19d4c0e275e49a6eb236cea5f7000000007c8165606a42494e66685a6a181c31248000000000000bf3aa4f70fd2396c791a88791b3e7000000001512181c1c37c52e2a292c223129685980000188887a3a110b48046159515cd49bcb6c712900004339b231e5c9d9787f49b70ba9219aa874769000015070c52eca5b9469f5daacec9840108d26990000340ecc248471b8c2c27bd294097602814ca4900004a278ec652f8cc66372212886a07dbef6884900000000afe0949cc5a25a5c3b3c69272f4f776580000199147e35231306b49323897b387ca8544a4900000000935ad791867c546564614548554d56398000000004b4c767f377d3ba4394e42653d2d354380000441e90e9623134d4ca909c92a353693862309000000007553835c3f36338c83304f253936242e80000000041343739b36643895314306252502e2b8000000005187313628344e39292d2c313223444b8000000000000cf52b4144a60d992ee69d5fbf0b57000000002b3b3a266747918deb554e4b74494a88800006aa20ce999e180d4652f8548c1e1e1092cb5900000000504e35402b346442336e3e3e9d242d7f800000000884368595b4c53121c2d78427d3a413c80000180c508d2241088a4e311959a8563a4e4cf290000000081ae5fafbe675f785c80555d3b4ca289800000000bc39367554817931323225273a3777888000000006e338c4d5b4d234e24222a322b452723800000000639e57313132652f3f3c2a34427a6277800002a2a124bb92a28bc2c159dca04a179385c54900000000352b40ae6e28335d5e3e23242851242d8000000000000c2da42b797dbae4af1b5680a19b57000000002c39384d51935a78302d4a30312928338000000007b8db05e635b5e6317112e8399cf7e44800000000725a263f2d2127368b242c24353c202c80000000000004715ed550d5eaead4f0c0e2c5ab370000108c472391d870827c38a2e36fe841ace05c9000000000000e4e5ac28f77bddf15f25f789e6da700000000639d3746354238272b3928281c3134478000000000000f53ea417d4bd6db5262d1aa60eba700000000515cbf352b2b2b372b2330323f1c1f39800002e180bc180916d468964493729242bd1242c90000000098485d5ba937a13f2d4b617494854e73800000000372e5725524e5550689938401d30394a800000000888f292b43387a696c49323042362e3680000000079a195806a6b7775272c4a4829446f91800000000d4a9a956887f63337283c853326048378000000005237372d387f5a5e4433443f47896177800000000322f2262827c45363836222d7f679b468000000000000c6d9de7530333a951a2c12a609bd7000000006b8e6784423d515b8458403332245461800000000b284b15f616457338251525543805e38800001a0744429189e468431b8e066927837234ac9000000006b22565862354272896f6a713e5851a48000000003447413c1a22282b2f2e2c363d51948f80000000000006add5ae76e93e9c74f9f59721b397000000000000af05d9850d204fb4613ad671675b70000000047804b978aa336343c4f5b562bbc6b4d80000000000009cd2b4238c15afa78adc85d021d47000000000000d248a9a8f85343a68d87565b1f2b70000000000007f820ba4aa1c327d1d2ddf8f3dbc700000000a74d56595a445153563747535d546117800000000204653af90b2b3bd4449545e717479428000000004d563ea1b8497647445f2d585a3f403e8000000002c38291b345d644251aa56514868755080000000000008909e2262ceaa57b0a14ba1367517000000003843381a25363351a9754b49404f4d3f800003a9ccae8f422d536d547b1d32cc566709454900000b0885a7bbde90c8833b125105d159cdeea59000000006596997c7a5b59186d3c326e5892423380000000033363cf77071634e4120283a745c96408000000000000a773161a952b66b260993307d0e67000000002d8ad35f717e5832325d751c2f4177408000000000000991b8bda139f4f98f1f549c4967e70000000074a54a2d3f37404143201c20355a304580000421f4ce693a1d8d865170b07cb14c549671f90000f57e65f4bc1545d70b43b3b459d29b1d9849900005150585ab36b10b2504133d988c5f27e06c3900001b37dbe2a3dc2666cb758f090532b8d0aa5f9000000007b614e7c82694c5a6a505453a551a345800000000504f3433b1c0ce7a89ab5e353a453e758000000008c416647445f466e13171b8f7a4f51528000000008a506475a285383484514728363b51be80000000070d8a0b75c70272d363b4b2c3847474d80000251505693ba27b1adbf4cc916492b159bf5d900001f93934a2253b85e9e741f220c91f968629d900000000a2a83b7997b7436661404c49aac96a4d8000000003e2e393e266e5d5885373a43731c3137800000000342e425cc58a854e4746424f494e3b3b800000000496d602a324b53cb4c503b421a44424c800000000000097c58554aedc9d549d4d7a0b9f3b70000109f488a42ec69a1b6682f952604c958e66190000900ec8ec0431d4de541f8e83644240cca87190000000000008b0dcc494ede3e8a754ac717ede77000000004b48353740423d3b657090b782c27d4c8000000008b5c48b42b83854c44594243569d95a9800003a17e247415a68be4418900781c140d5063190000000047589b93a7775235404c2a72322c3341800000000451b2835672b302f235a626e866b464480000260f492530a0603ca7831f8ee2d1b92942309000000000000a6c2dccb369e2b64c51b88709ea8700000988882622cab89a54128c4e58b2b8ec7e309000000000000a6a1e5a82f20cb670239c695ee5d70000000061475363576a14171227413e73b16d4680000000033545e4f255f5c2459912f312837344280000000043636f9266413d4b45144b644c653a298000000002c205a7d825b255374333a313f42283c80000409dcfc8b47110d4aa168f518828a39e33d59a797b5ed7547d28460622b90e28c5d2845d290f5a00004daf1bf1e1e93c803d5a2b4823c261f484a29000054915a4ddc9bad588634a3dc6c54329cc0419000000000000b1bbc7f53976cd6891229b6e7c2f700001721b973cdd08c64381ba413431208ecac43900000000345b2b70593b2a55362a98989a7acf95800000000285a336812233031437c3886406cafc18000078c5156b8298d8401c4a2c4628d240a454339000000001c264b222b3b66bf70d4326163473948800000000000076dea6084716b160a9ebd8a711a77000000003f2e3031644b807b406a3f498c5d6165800000000514f353e4c549cb7969b4c4c4b248ec680000000068989ed2e34672385d325457513ebd9680000000041364c415a354149b54a476b233c3b678000000009fda3639312d303c38222745b7774735800000000514f424e4b2a363f4c4d4878171e2a9a800006c48cdaa65812c3828160d0541d1a958763b9000000005a584d5353464b4d515d4e191f8280ac800000000cc53323c331d243233453b302a67518b800000000000096c9dbd92b983486f90a464d9bc3700000000473072568c3e3c2835363e438375adc0800000000d5bff36eab2bac29d1293233453077488000000000000a3d17385e89930568563d7bca4ed700000000535b5b61121711171256a3743f7a307d800001f0ec5250258bc5638150e11eb56e38206b0900004f29946b67f14cba5f30a1492160b86cd96d90000cd960e8812a9347a1c2dbcd1e4024a107e4a900000000a39f187c322c67538f3c2d2c373d3c37800000000282b2f3c2f202f3f7b5f9d433a4649498000000004c5a5c6558141813181f215b2682ce598000000000000d7e2929595f79c54e78ba72cefad700000000545243524f4d505359122c776c9f443780000000000006cc5d3a78810af6be5acb89010a2700003ea250831178b85248149a8885d64b5ea0789000000008c7ab95574524255757338243226243680000000045345ea8a41774201b272421251c2123800000000301c2420412e664f252b32242a4267a280000000066575857a5365f2f2f2b31253a7d5f498000000001e243b802c33343029408c64976e3c4f800000000000092adb7050918f5caa142b74d99dd70000000059653e3c24333b3b3d255554659f453d800000000454f2f4248555b1e1713418482cd584a8000000002d311d30517932342a38351c39715b838000000008b974e4d3946485246353638404d4b1780000148a8705c442020c6c439bcd0862b8e09a68900000000843d443c3f4626323a895b454335444b800000d07c504027181330e4f164ce5e27938a477900000000000066bd871bad9635788963ef6dd5317000000002d3337402c26212d7ab8453654684a2280000000000008f12afadb76753ac651ba7ed27bd700000000000072f602048e5dce7cecd9f3899c357

private def blockOffsets : ℕ := 0xbaa79ba570b997ab9078b8b4fb84a0b7db8b7872b6f9cb6a77b628db5d0bb5521b4fdab483cb4350b3e48b3724b3172b29e6b22adb1db7b1534b104fb0943b050cb0012af9b8af51daefabaea8dae069adad4ad56ead097aca15ac5dbabfafaba5fab4faaac00aa616aa169a9b2da956aa900ea8998a826ba7ef4a78cca7498a6f82a6a17a621da5e5fa57eea530fa4ec3a49e2a44e7a40a6a36c5a30e8a28d8a233ea1d52a1702a1304a0dfba05ce9ff129fa349f34a9eae79e4599dec79daa89d47d9cc879c6af9c2d89be0b9b7499b23f9acf09a7b99a29199d31999569926b98d91989c39851a98061979359749f96f5c96a0e966b49604795c27957669527d94c3294814943f893fda93b8293648931b892d199267f9229791d7f919189150e9109890cbb906df9009f8fb118f5288f1c68ed8a8e89c8e4858df248db458d4f98d1358ccf58c93a8c2d98bf098baaf8a89189b228908788b088808c8767a8707786adb85f1e859a9854d484f1a8487e8436583c15836d68316682d3b829da8246a81e8e81a3d80ffe80ac0806ac8031f7ff887f9a47f5707f1777ed547def87d36c7cbff7c5a07bfd27b60a7b1387a8d17a46e79f3a79c5e7955a7910978b167849877fe077af2776d0770cd76e117691f7652175fc3756997527e74d9a74672736a27299b7225471cf47181e714b870c24707e26fdf96f6466f0986ebc66e8456e1df6de7a6d8b56d4a86cef16ca446c69e6bf236ba2c6b4b66b1056a77f6a2b169e6c699d969615691fb68e04689276840f67fc667a28675076701d66bf0667d06639265f116548b64a3863e536377e6305a62af8626a26216261862610e060b01606616012a5facb5f49d5edb15e8325e1405db7e5d6475cec05c3525ba065b54b5b0345ac805a7a15a2e459e5e5998a5932858b075860057e5c57a245763a56d3156884561fb55c1b557035529f54c3b5475a5436553c5e537185324952d34527755226d51e51515f35106250c81503284fdfd4f9334f4b24ef9b4ea134e4824df504daac4d33f4ce4d4c9b24c5ef4c0544bbd44b6d24b1694ad324a9344a5574a07049be1497ea4938148f4d488e0480ea47afa47685471cd46d3d467c04638845ed645b024573e4529644ed6449b443f4d436bd4312942bb64254a4200841a74415324104740ba3405fb400553fbcb3f7173f11f3ebc43e6983e1d73dd2c3d6603d15e3cb4a3c69b3c37c3beaa3bb513b7543b2bf3acb83a54939ffe39c5739715392b838d98389ba3865d37de4373743695235fc53571d34fe0346c93403633b07333a832ee532a273266e3221531c1b314b23101030b41302e22fb692f62a2f23b2ed4d2e6902e26f2dea82da7c2d3e42d04c2cc362c50a2bfd42bc052b7332b3772aa3e2a3bf29f5029a942945228d182881a2833827f61279f82739026d0d267292633225ec825b0b254f0250d324cf6248af2437a23c81237022320c22e022298921f71216ad210af20b18206ed201441fcb51f88b1effa1de111d21b1c97a1c3041bc4c1b73b1b1311ab7719eca1965818f0318aa71855a1807a17cbb172de16ca6168921627015bbb15620150b414c3e146ae142c213cee138ba133e112f8a12a981262911be110bc4103dc0f9210f43c0eb930e54e0e0020d9040d3c80d0670cb0e0c47c0bd1d0b84e0b32c0aec00a8cb0a36609ee309b6b095ad08e7a08a82085e207efe0770406fae06ab50666e061ee05d7c0586e054f204dcd048660448c040bd03bd9037300334402eae029b30259d020ef01a66015de00fc600bfa007ae0031e00000

private def blockData : ℕ := 0x1a87c85f1718000d43f2f8f8c000d44e89c85e298003517a27c5f89cb7000dc5f89d8b50005e178c00690bd13a27a17bc00d217e2f45fbb3000ac2f5803485f8bd17b0bd601a31f00157ec0052cf4002a2603400038c740010001cbf200090b2401cbf20008000e59d80014c0d4b48802135c00285848043d5800400072ce4000cd7002fab002860d5280573d80011b5801b580522c01400038c64001191002a530e53c0000a4b3649b87e3f4ad54f2729db44d36286875b047e31d4ad54f2729db44d3628685b3622387e31d4ad54ee0eda269b142c3a85c8031f5c0017d70014e00d1ae00509d0014906002a1601a00068d50008001a13600090b4803426c00100035204001580d322014b70056ae00a8581a00007e3c008000796a00242c4803cb50010000fd5400560d6b8c001137004dc05cf0150b048044ea0040003f53001000351ec0013a805186be0c0004b701dc147a056c4c001135006210008e68028f8d7c1800096a0200004b5010000093b00b62600089980285812012760188400239600be687c06000288aa4a50af0a6c001a324002000089880283df06b87800292d7030005240000298b5c0c00141816b8180028d02d72160d201468174001a31c002d71800225e00a90b85d0ab5c0c00140816b8180028b026b90b06900a2c09ae300044b401826d2a92000014f0400002890242c024028902d80034618004000112b004d5b6b743e03000144551c290b00900a1c0b6000d1820011d12be0d70f000525ae06000a49ae06000a1409ae42c1a4028502e800345f800471545ba2940cdd16a53600005675504a0000237600a15636882740234e9b443329b00002b3a318000236e00a3c6db4433b6cccc6b068136da229c000008d9802ab1bd5b19d94f0000288aa04a0000236200a13eda2094a7800014900000a480000053110b00900a6200008d780344fb688274017afb688659b6180018f52000b5825ebeda229d00000046a4014fb7ab632d8000122e0100000f22c00442e4018f4a00091c7dbd5b29d0a9ae06000a309ae42c1a4028c2e80034528005ae30004434017a352a92f80c000524d7030005084d72160d20142174001a28c002d71800221600d11a9741ae06000a626b90b06900a62e80034508005ae30004424014aed5ad01963fb83994c58b81cc6743e0300014a1a56851b000689b00080002206009ed2be018000ace800005160553a000d13200120d4b6b74d72160d20142174001a25c00239c06d04fc03000159d0e800344a8004e91d3c13bd029c05d3c33a3464174f14e8d445085c8031e340011da5040002888ee4c2e5040002927124c6e8d481c5600000288800005241d084541cdc0000052412a6e78275b0c16028735b01b71fc28e04e8d44565085a4aa22000014e100000a10b44bda5bb7c180009140818af211c13a0a9891e96b6000005241a0964748275b042c4803c59001100667b5a0a3193c13b00fe8d93c33a019466e8b529b00002b3af8060002a8aa00003e56004000d0da001000045b40142ac6d104ec311a74da219d80000f9380100034348007400011690055602ca219c06b0167b54a7653c0000a22a9280000f918010003432800400008b2802f4d92382529e00005240000292000014c5f018000a6200003e42004000d0c6001000022c600d13648e09d6c313a6c91c32d819a7642d6fa2673018eb600003e36004000d0ba001000022ba00a0a42ae4ce60116cd0190a42ae4ce6031db36064290a2a299cc0a3a0e0ad8980022fc02858120121c06210008ab803f1a30a0342c3e6a8a0000261020000009ac0be9f83a12a1600900af0b955085a56b80c00159d5485a401a02a00080031d340012c110f361600900ab0a1600900ac8000d01300058e2890ad0985a401a02200080031d24001089c9509d7018002b3a0000f838011356b6e90b0048056483d4d7509c0f51d5f519d6b80c001590000d009000440bd636e0001a00e00083e8a9a09d0858048050844b698aa62d7018002b3aa90b4803400c001000639d8002588f4cdd0b0048056400068008002c711d29684d2410b48037ff80040018e6e00081de8a84e830000dffa0010d3bf1b5b0000dff6001143bf1b740d44534a81ba88aa4b5c0c001490535117419c08003dd6005f50d1359b530a20277941dc8a69289900009d08cee45531353200013611f4b93616048048c1d3630006390800258cf5e409d8c41cf5dc1067405f491e706532000139347e923ce14e81592479c19340a50b2939c01cb5c06000aceaa42d200dfba001000638a80025808a165273800461600900ac8000dfb60016388450b293e4340630b48037ec80040018e22000808a1652788540c75f0600024580960a36260008f20310800444401f8d0f15a15f2600024480ae151f34000004f410000135817c9800090e02a5000013a817d4611ae030005675542c4803fde0050b48037e880040018e120008000236200b01085a108d42c4803fda0050b48037e780040018e0e00083996b75c06000ace90b1200ff58012963120c3531f458008427fdd800009a82f8060002b3a00007b0c0080000882802e198b7f13b6c0000f60801000011030046a7b6fe675f018000a50d280618ad7018002b3ba8000c6fd00044f866e9b00003d76004000047e805c0f2a5a138636000dfec004000118c04c75aa5a33a1b000005111067ad1509cf80c000524360e7ad1519d0d8810007acc00bed9d2d6cc63b264d8d19d03e4c00049604f2c537500cf2c55110d0f5e59bece32c04e80eb659adb442d3696027642c4803f920058b14db0a90ce81f2600025a0b4914d0a842d200df4e001000636f800200008c3802d1245525ae06000a4842d200df4a001000636e800200008c2803412962a77853a02169006fa3000ca2d72963120ded4c88a02052cb338381cb0d875894b2cce0e008e8197a249378326800004c84542169006f9d00080031b54001000045f40168951249bc294f100000292d7030005242169006f9b00080031b4c001000045ec01a04a8924de14e8042d200df320010006368800205452938381cb6063c4a8a52719340c74006c9bc09340045b26f065ad7018002b214b5a2d937853b18da3eb8ed2f0073a35c30004ac1b1442d200df1a0010006362800260c68d70c00129040000948262885a401be2c002000c6c300043349694019c568000051846af39bae0300056740afb5609d8c6b86000908240d7db5d467403be1cd6c6c86000950ce50400278a7337c3813a1b1b2180024c24e7dd2d6c6cc600091092bcfaa413a003c54a680265156b60b8fca1509d02169006f7300080031aac00105a51a74a000079a4008001bd58008000115601715a534c00004d87500003cce004000dea400400008a9009825ad6d800001321d1ca08b42718000052474001bd2800a06514eed19d6302b3e43684b186533e43684eb005cc257a42460313586c0e7573095e9091814586c3a4eae612bd2123028ebe180008de0378283a000de640059359435f0c00046d01000046d014c2874001bcb800cd651a3e0600027c3ca00004a207c50000f298010003795001216b29a3e06000274200002742000049e0400004f410000f28801000379300142c04804f411036b6b5f1c000467012542c012015994610009340a4b2865609d08c8c00015c64080049604869477758674b2b36f758a76d86c001bc5800a2b31decb01cca3080048a05652dbd619d02280007914008001bc3800a1602402620966ea3281e4001e43002f78aa220d8657bcdf8600022b8099c08003c7e0066eb3df013a1f0c000455013408003c7a0050c2ef35a716f013a004d7c79ad9be3c09d1f0300013c7500002460800078d4008a79b69a01f3300013444f0c3cd84be6600027349c80012e11f30c3cd8ce8019b29a6a01b236d7c3000110c0740000288884eb21b09bb4af3633a056ab3612c19ed566c67468af8e00023b02231b9ed1a000009582f8e0002390242c09009582c2c66cf0c9a10b00900a108000787c008001bb0800929462c66cf14a53600005675501fcdf9375f00c0005641cb6f9013188119e4001e19002863b7c809d94f0000288aa0000484125528520625986a63c2e004f38c55a94f00002920000149000025c2000014c5f018000a6200000a308520625986a63c2a005438c55ba00004a85b00df98a84b6c6066fcc54675b000024426148189661a98f078011c5895096d80338b12a33a00050eaa12d80001296c0262875519d0f8e00023e09938a340000dd1c0044524e29a6da800009f0b2a162401f2900285a401bc2c002000c6430005211d39ad6c0000144400004e84000028428589007c9c00a169006f090008003190400107474e04ec01dadb9c19d0011dcad096c42c4803e42004118ee568ce9b10b1200f8f8010074e7e25b182dba3a73f33bab6004455a6b9c00009a2d8c3bfa22a12d8cd8d1bbfd11519d6c01b445424d6db014b688a8cb6c66680a696d11529d68a1d0006e560030fcf686811080046c11e3f3da340884002320b1f9ed342a000045c16508448f9e0952400008a820000142110b00900a10a8448f9e09d0d442c024029895e65f3c32d87381b2b2eb0e6810008f0d00400292510b01900a4991706cacbac39d1a817a5873cb29699c74b0ef5873b300003df6004138e97f1deb011d18c08d95877ac39668940d95877ac0476c072281b624ef5808e809fad72c6434085e5fad72ca468334672fd6b96526950285a65f5aeb011524334282d32fad75818e801c0943e5f5aeb0315204a1f2fad75818ebe180008a82a28858240230808001b80800c20ab0d650f8e00022608fca451a00004885f0600024421f1c000444132914d0552400025893ca454a780001494d000092249fba93613945e000151cc004124000252642a4d687c30001121143a934683e380008e250611e9064d008c0c23d20cb1a0611e90a76614135943446000118811961eb68d0a151800045e04b0f5b4d0a9ae06000a30b280002238090b480375680045887ada8580480524d72160d20142142c02402842858240222808000dd56001105d06ac13a0d72160d2014c50b00900a620001baa400220daad6096b8180028880000511000044101d2169006ea70008235aad619d899dc09f99d1a90b048047a040006ea3000d28e32cb5aa22d42c12011d810001ba84002000014610b258b4275c858348052400000a1090b480374f80040cd63f68ce8352169006e9d00083132b425a85824023502000374d80040000288813c4cad19db6db66da9e2e5fb4a742a250058b7f12d86a080005268080014c43ac962dfcce83018995bf996cc2ee2656fea75b006b1fb7f32d800fd63f6fea7408aa45340b4549ad7018002b3aaa04001efe00a24a8a90273810007be8032544e960cec92a284706741078a1a1ae1800242088a2169006e7f0008b00be78123435c858d2012e142c090097080006e7d0008828a20be7852686b86000950800012a12a42d200dcf600105e310fde01cb5c858d20126142c090093080006e79000800005241fbc621fbc00475b54336c001b588009c2f1887ef0f8116dae06000a4866e80036af00134a578c43f787c18eb6198d378c423dbc3e0c5b6db6d86d6bc6211ede1f0a3a0000373780058e20bf0ad191a0c85a401b9b400205dc3f08683935b0c0c5770fc21a01161b0a8f45770fc21a031d0214290312cc3531ebe00a16090088e02d354ab434000047c16b8c0011f04290312cc3531eba00a16090088a0266946be0600027c3ca10b1200f408010f735a6aa07ccc0004e851cef63412a4c64c00014903e6600026c2a677b1a09d03e660002642c9bbd8d0cb5b54c00004f1414e9bbd8d14ec12ce9f7210d039d9f03000139259d3ef4eb40e75b251ae300047846c001b478009c252a6824d6dae0c0013c40000468474001b468009a6794a9a196c00004d169ae300045846c001b4580084f3ca54d14edb30b871c5111b40e75b000011c41a7d9d534326b6cd7180022880a7d9d53452d9800011909835ecea9a29d0290312cc3531e7e008e1adc8a0db8d6c000093822285aa29a000049417c06000298eaca091d535a29000048c17d06000288d008002842259f8d5013402000a62312fc6a819d6db540b31cabc12db60000149050c72af04eb6d8858900795400846188825b6d82aa71862219d362162401e510020a559a69b028d35812d8a400012961371469ac19d6c42c4803c96004168a35b0d185569a6b55b07bab6812c0000292d8671eeada0ceb0cc3c3554a59972567ce2c333a30d5529665c959f38ebe18000896025828a40a85a401b884002000c559000461ab0a1f1c000449016c2bf63400009240be0c000492043e3800088e02000025903b347c06000298ead70300050c13140003c7200400008a3008d0a12cc3531e39002c1be0300014440000288b5c0c001410400002820e800078dc0080001142011a1425986a63c6e0040985fa0c0005243fdc6dba35c0c0014a1a5d40003c66004000089d008d0a12cc3531e3300234952f04d7018002b3a7c300011e813229696cb41041c86904e8039a6da9482d06bc434d84e066919a6c6747c0600028424a0000f13801068509661a98f138010ccaf8300012305568000053100002310283be66df8060002b27c0600028899f2737cc27607d0600029237c677984e8c4a3e180008ac0991ab36b0000053169f0c000452053335cc274698feb98cc98c8bae653a01c7ae612cd23d7319d0f8e00023e09988a34250373114d000004f16b830004f1060476204b5c06000ace800008c825c9411d8833892823835a29d3065c3ac4d34c3340e5771065b198000781400834284b30d4c781400b8421caee214e831a4e71864680665e5a9986039343518a5e5a99860045ae0300056740003ff4010000233808d0a12cc3531ffa00b01452f2d4cc30063ff600834284b30d4c7fd8020a29796a667a6051d0d80000451421490e5a998600c5b0f860002327df9490e5a998601477614261a715ae18002410210a000022e809831a000024a0b5c30004bc1000025e0f2800008b60219a000023502d703000531d40000918231ed1519816b8180028880000511d000024208d7ed3635f1890274000045e0400004a8478459af5b12400024c2d90c00125059d2f845813b661b218002460921361160ce80001148160d66ca680076d8db54b6c6dba6b86000930b2800004470100e28d0cd90c0012211b438a686cd90c0012c4bcc39ad7018002b3a1cb98702701b84b7831c19d08a00cca3400008b82600004b84736653400008a83a9800012a11c3336b52400024c23a4a18cc2796964cc675b62480004b166ca4cb30963036229a4cb319d34810b19d603701d71d3665234183b3dcf3260e4d6c662195b3dcf3260116c666a32b67b9e64c023a6b8c0011b06c5060c34d7180023208000232088a031a36256c4c001170651840025c2949229a368cb00004f16c8c0011506408004a851abe49ad1b000009a2d898002260ca30800498527bc9013b026cf197c9e14e86636a34a69a6c4c6394096cc9c551ca04e8c1b0d94686c0006b860020e46da686c133c8d84b252d4c3613a006650d0c36651a303703e66d34631b0006b6e0022dbe6612d8529db7ccc675f0c0004760761400007cb80215c6fc4869229f1c000472046dae37e2468000049c16b8600093827c700011b8128aae37e64d156b81800288b952100024a093b18aae37ea529e0000526536bb180029294f0000294298800123049638628b0c7c73aa894f000028c298800121046e18bf2c31f1ca920000028429080012e12a4317e5863e0474360000d694005b40462fcb0c7c08b42e42317e5863e0c7603909f65f9618f851d2500004b1935d30004b10abe49ad2620004911b67bc90133100025259c5a49033a1f1c00044204ab451aca18a04b4536700002642a930400131043ec55a6a7000027880000525f018000a493040013e114b1569ba26080027422862ad025b336662ac3156833a0442b4d35b60895c36812db3493d70da0ce1b06d13a7cda0ce8d8062dd169a3505c04d9104a88b44c41364433b03985cdb64433a6c23f0b64432d81cc2285b2219d2c50000d5e4005615a349434000046416b8c0011904000357700100004520403ed2091a4a08900022e08458426107da4526800009e209100022a0a32c00013e185192107a480e5347411200044c1000009d0c3864841e92004729064e4e1e920047402420fb4864d0096c20fb48a5a38734107a480e61d1d841e9200474089000238c48416bc901c9a0110648416bc90022a5192105af24008e80001aaf80086f3567efb90d010836f3567ef8446b01161b79ab3f7c626b503a000d5640048cb0dbcd59fbe516b1410000a22257e32c36f3567ef9c702a7e32c36f3567efa475b0432db3ef3567ef9c5b6608c32db3ef3567efa4740000d53c0046de357f7dc8680441b6f1abfbe111a00cab0db78d5fdf189a0d8432961b6f1abfbe516808114b0db78d5fdf38c08232c36de357f7d23a0581ad7300042380638140c1a18bb0a6829b0006a7e002000108a0143ee50d000011105ae300047205ae300044b016b90b348044b0174001a9e800b5cc001086015467dda340000478400011b81000044901216090089202d800353b0010000841009c79ee093400004685ae300046a05ae30004470135c859a4022380ba000d4e4005ae600083f009c31e7b865ad718002330200008cc0a1600900ae2d4a7863cf714e811c10d32d60398e086ddd6b0023a085a401b3dc002000c42f00041c10d30454398e086492115011d1b0a42c12011d816c001a968009a5a2d0d0d71800239026b90b348047205d0006a5600279ca88246894228458f39510c9a8c9aecc0013c51935d980027c28c9ae42f34804f849ea63ce54452d000009a2000013a12160240274229c90d31510398c9aecc0013933284a48698a88023a464d766000990a326b90bcd2013211f9f0f3951149a0668b3a4412d000009a242c04804d123259d2219cc8c8249d2229d7285ab45a6b3507d44a9104b680000288859d12a443380d4f3d2a9114ea326bb30004f1097c2a910cb353100013458b93df0aa445380871ce0aa440e740687548824d66d721669008b8262169006ccf0008f1f8ea910cb66c171dfc75488a7435c60008982d7216690089826b9800202c02a6d4a1a06c001a81800a0756a123435c60008f09ae42cd2011e135cc00100e0140be0ead4a4d540468c1f86a2a0e5498ce8000292029460fc3515073a0538c1f86a2a0116d8300043f017af651c60fc3515018e99b28e307e1886540a39a28e307e1dd46540e3a7428000087202d99434000047605a14e80034f100121b328d000011c81000024b02915d00069de0026cca68d40000924081153f336a8100014468200048e05b0f0fe66134100024502e7a3f998ce8d408737cc25800000a221a8538e6f98ce00a7e46ef994e8028d1ef98cb6c0000132110b4803652800458a634758675b08900022702172e8ab5b1a8900022502256e854270c0855964454674a5028e53413100013619880012105ac327476b44c40004c86620004b84000014476738382700758f383867413100024c2c7ae0e0944667d66633ac2240008a82c5c471da6b61a4e42cd2011304d14d231c12db6c6374e6918e19d074001a62800a9e51a0236794dd405569ed6c00002889b51200044844496b0f04ec0000292039532e3c33acdb30589450f04b36cd8504a28782741e14744a1a18504505922091a00002410248a516105922293452818a862841c910394d41d000044e0400002820aa42d200d8ea0011e3631420e48802333059e81b18a10527a2018cc41d5406c62841c913e0c76db3358d8c508293d13e1476606c6284139189f0a3ad800009b0b000023a0ea42d200d8d600116062841fb310045b000013216000046c100000a23a42d200d8d200104c62841fb3100c7660c86631420fd989f0a3a1842d200d8ca00108ff15096cc0271fe2a33a0e4400048841d6684d341c880009623b2e70812d9a052cb9c20cec6052cb9eb58a740d2f146b6d99919b5e69adb1b663d5b77812deb190b4803629800458aeb6ef0676c60575b66c214eb01247286b1b663a1ca1c1235b6cc43461ca1c326b32a0258c39438a599ae42c1a4029202250c328381ceb36c02861a4d9c0e5b60172861a4d9c011d0191d3e309069d0a11595d3e3290d10b02402470270ad80034770016acae9f1948d0ca00008e40a1602402720a455f54aebc60e4d02620002643a8982faa575e3008a62000278800005116e982faa575e3018c699f1faa575e3028d2740008c40818bbfaa575e3018b4017d55e7af18044d2a025853beaaf3d78c062a4c226000149000000531a53beaaf3d78c063a0519df5579ebc605166d9b642d200d852001161219df5579ebc6071d02ddff5579ebc605166d800004b8442d200d84a001162d5cf8558a7402169006c2300080030d6c0010dc55a6a1130000a63a80786771509422600014440000288e8015b3b8a8ce6d81f6b6632654a74c00c8ac4a8cb318e12b6456254a74a500004541096946800001261108e96b4d02440004887512d2e9684a440004b100000a22db5d2e968cc7ae93fb06692a000458672a00045841455cb425ad80001b02c00220bd5ad1a009d7b6849a6c03b5baf6d196db037eb6b75eda53a01c9e50d0206e8f048d042c04804c41114a10dd1e19342a2508aec21ba3c52a4800002988858048053152bb086e8f14e85442c0240288a8fa10fa3c0e580461a1f4ae8548023ad80000278800030cb40013c0f210fa3c0e5b6800004d10000619580021b1e421f478023b0c0d8f210d24de018eb60083086ea1b4a4d6c0d439087d0268396800002888056421f409a011db60159086926134063a6d9883210fa04d7c08b6db00db45c953824a6a3f891d050805581ad730004398079815b4050000f4f80100037e38007a40518342f02b60c0010e2018080041ac0146c34000022b402d83000437804181602001069007634000024040262ac29d0542d200d7b60010006189800200010e3005a334000025f80800009882000026902d7060009a40800004db0142d200d7b20010006188800200010e100436aad7018002a8a6200027c3308001338152d1c685da82000274340800132819d3000015612417ea6e86a080009b0d020004c6053a600002a42d833ccdf54100013213aace602741164b39819d8000340700112c967d3529a4f00009620213080013b051745d0000095e0322b5c1800272090b48035e48004001860200086329a15254c20004dc128adf8caa4800005316b81800298a6100026a0800002860d1f19742ad7030005114c20004cc1311636b2808001491bad448c13a354c20004f84e3d8daa22344bcf2304ecc6c46bc5098c33a18304f2304b58d7060009e2d80037e2004c51827918676c6d88b182284c629a4f0000932021308001397f38dad0a2a6150b48035d8800400185d200084729a35a54c40004cc11be395444000028c3a98800098823db476e1ae600083d00bc690704e830d7300041d805ad476b53100013613476838268c3267033a09880009e26179cd6c6800004d131de5ce027602bcbf54867472898ca68000013a1251ae600082d00b22c6d680000053154d80037a6004c51a24609d80037a2004a30cd230cec001bcf00231a25f98ce80122228825b6331961444431a53ad8ca0000203600b48bc6d34d950000132107e2e304b18a01000526804002789563fc5c619d001fc5df98cb601cc4e177e633ad802c736126b6cc1c7e2c73632db00a73fe2c73653a0000122816b830004f879485a401adfc002a58c4830d4c78f4008000421c0111ffe9a0a9b30c0013a132b73e0efc4a92d703000524d9860009b08000028434cf83bf13a06cc30004c84c5be0efccb6cd18ef2df077ea76c0de5f40473e39a4f000094820d9860009cb12a83bf32d0e50000200c0259b7f1268000009d0ea74001ba900261a466dfcca6c3a00001444e800374e00467a466dfd4e6c05938203e5af8e74018c159b7f52d9a309c30172d7c7380000087100c41db084f5f7f6be1c74008623c335f1c9a6c0000dcd8010000436805e3a188f0cd7c08b7a00006e6400800021ac0202e8623c335f063b6c048174312b919af851d0066c68d141b34ca0c50000417c011e456b80c00159d540000141050b9006146800209f937665020002988ec98a3309d7018002b3a000371600400021740213743613b1874001b89002794c30cb633a1ae06000a22a80558dac6d018002923732a918275b6037054bf3096d9816d52fcc6741506bf2ffaa4b5c0c001490a3f2ffba00c92f7e25b0558492f7e6743608aa4535a80cd2d49aa22343565a90276c6db6d80036e2005b9574c34833a03434d204b61570d34833a360c00100c060200107a01a1409a1a0d0a0e850268d0000024b0268b428134d0554a85a401acac002000c2630004d18850409525ae06000a48000028c285a401aca4002000c2610005418850409d012a169006b27000c1ae52c6241bb53219021885e470cb66d0001b5f002000083100b4278838276d027895b633b6d814f11165b29d1ae06000a30b28a58c4830d4c7ee8023cbfea53600005674aea0001b57002000082900b427c8fc4ec00036aa00409da58fccec0006d4c0081334adf99d980006d4400813a43df99d6cc0000104201702c5bf896db18b6d962dfcce82510b4803588800400184920009a0b8a68000013c5ae0c0013c442d200d61e0010006123800213cb9ad0324a79702761255795c19d02169006b09000c1ae52c6241bb53216084f8ed35831b0006d0400984f1e1c12c6290f1e1c13a1538a34a510b4803580800400184720009a138a68000026c2d7060009b0885a401abfc002000c23700041fa735aa8000d9b8010000404805a25fe702740006cd400825fd71e19d7018002b3a097f2c6c6760000009c8f32ff8996ca7410b480357a80060d72963120dda990c42fc769ac18d800365a004c3fbe1c12d8d836dffbe1c33a68283a000d948016446506800040b013c2874001b27003053d346321a000022d0230a000364a0047a1fcaf9830723431400011581000024102000364600449c8fe57cc180c4d1510800080a034b1844002290244ca723f95f3060515244600020180c2260001461884002270242adde6e80a91eb135089800052496fb8813a013dbc1025b305ebfdbc10674046110008e8335833512dac1813a4a00f594d000004f1012896b6a68836d64958271af93d586740b975b4d00c69955825b601c5e99558674026ca340094d94d005be36d40205a214af86c269510d3633a00006be4008a794344200021608881b23c12344200021208c541dd0d91e2935b000009882d4ca00060f880020001082017818fd1e4781cb6000013e1d00000511000005084000c1ef000400020fc022a31fa3c8f00476601518fd1949bc031d0054463f4790268045b60107631fa3c8134063adb305a18fd1e479f022d800004d168a58c4830d4c7b5802000106a01030c7e8f23cf831db6314031fa3c8135f063ad81f0fd19d13c0e4d6cc08a51fa33a278022d986529496fbf781cef8a0000c1db00055815630680004341062800183b2000800041480461a09416508a34000009623a000d6b8016a509a6804c10009223f3d308129820012951e7a61027418519ed1a0027447824d6c00004384cb3a23c32c6dae59d11e29d00e1fd434600a5ff46831d0006b140098693f1268009678693f32d4b3c349f99d00c650681632868c1723e368d1b0948e8c12682a08e91d1865b00000149070663a474629d6c011d23873652db010bb1924ba736023a1a14000d5780122cb96120d01f4744b2e5948680850ac71e2b2eb0e468000025e0a4530c71e2b2eb0113653c0000a22af2814618e3c565d606295300002922900004ac150200029424718618e3c565d60a3a028c108e3c565d60a2a10b5c06000ace95110e18211c78acbac1c70db6d38608471e71360a3ae030005674338608471eed360a3b00000085202b071411c798da6c14740418608a728d808b5ae03000564aa169006a5d00094010c30453946c0c701a169006a5b00080218608a7c96d828ec85a401a964002008618229ca37f0a3a05197b3946c39340230432f6728d808a982197b3946c0474051df1e536523404608ff3946c3934053823fce51b0114e16047f9ca2e3031d342834c1a000082c0b5cc00105810186c2380004a8695450d7300041205b00069fc009c108a36116bb6000930b5c30004985ae180024608000081c0ba000d3e80134ab4269b08e000122100002442000048415435cc00102816c001a7b00212d70812845aed800258b5c30004b16b8600097080000524000040605d00069e4008472d70833ad9220002542c7b96b3c8865b64dae380024c2ca496b3c88675ae18002442c0000434174001a73002892a2cd1a61ae600085820b552c0935b6026c36aa5832db0652c36aa5833ad8267b5a3752946b98002060b6000d348010bf3b4126b9c00009a24c20004d84423f7e76865b9c00009c9308001321148fdf9da19d6c30ebced0c9adb0474875e768a5b6328d21ad3147039d6c05f9b648e29358cc4413d36d2703963365104f4db49c0e74060d48a08186f28000117040158a35b600004a841c90ab34d6dea000049841530d604a88e800022208096986b0676025a61eef14eb66313d30ba6832d98c75d30ba6853ac03e2cd1ad809a37cb024d6c18a98df2c196d8721000464429698df2c29d00a250d6026b345a358152c91049adb6c1ac74b24432db6c2863a592219d1882a1690069f9000800304c4001159e5bf641a05c15f6b3cb7ec86fc280000115406d2acf2dfd234000025d02228a14360490b3d67dc9a000012d81000013e16b830004f840000263022041242cf59f08a6102d7018002b3ba80002138081410490b3d67c63a36000d1380112820922777acf9476d80182820be26777acf9c75c06000ace8000d1180102820923659f08e800004d1074001a21002892820922292cf8c72cac8cb653a00001268128a26f29a000009982ab2800020c808056f6b62820002620d00800293401000a109b9d14bc13a6c0229de612d81ae108a7798cc229dce594e9b15005133612d850080029242be2899b19d360029cb2d8cb6008453965b29d0d7060009b0b287a4a6854d98600099086d16d2d525ae06000a49b30c0013c45b4b2904e86b830004d1608124a412db1b30c00139123049290ce825020f4b4d6c9840009e21f0303a412db53080013444c4303a433b01b8b43180fe9039d6c086ba20934d8018281ae8865b00e805035d10ceb940da3c51a00002542d70c0012a1050431e049a0d703000531d40460863c196b80c00159d036630431e14ed981572304604d01ceb61831460866d994b6303f1823364c1ce8300e8f346b19a12dba78326b6d9b11763cb421f1cb6366636c9b1e5bd03f831d0a4eefc48680cb393bbf3234728b5ce4eefd49a0a81b2b9c9ddfa9525ae06000a48292b9c9ddfa9d00458e49de3e396aa000085081458e49de3e047601145a23ed37c08ec154a2c724f337f063a1b00002188262777e64d0c0d6bbcc4dc7c72d82684bbcc4dc7c08e8214000370c018856983400010f05ae600087820001b8200800041e0409143410400086823162d38934682280010b0508e000121061219c9024d541040008482000025c2e19c90254904500020e0a11c0002542c9433920ce81a8dc9126a53847c000288ed21a24481329c23e0001498189244833a0d9968fe49025b336d9b0006d7802dc071fc920ce8208001061739fc824680870ce7f2193404e4339fc865a019a8673f914e15811cfc80e740001b460089e50680e8003684015ccf6868049d160c24680937458309355008b3a2c18ca900001499530000292026af3a2c18ce808124e8b0652c0305052745830e740001b260081c1b41a0230e0da1a01925070c2469280c1865070ca4d9c00009e201942084501c61ca700002688d06b04108a038c0468c20847e81c6023a01c7283863268071c72838652d7018002b3a168e186280e30e76006b386186042c39d2a050001afa0080c056b761fc90340003c9805aec000f26010001af60080003c040161ce761fe9068b857c00079100b705850e73b0ff48687c300011a818400078f009f0c000475017e18338e85f723794000023302f8000f1a01000023980a8c19c742fb93400004e843e180008c40c20003c5804f8600023880a9418338e85f08b5d8001e2403a42c01201596c001ae20092b8ce2830671d0be31d0000f0e013a000d6f0048438a0c1cd3742f94746714183af66e85f38edb7c30001148100004520404e2830754ce6e85f48f81008e80035a401421c5060c60dd0be51d09471517e30ce3a17c2269193e1e0002789193e085f89009e3193e1e00026a0cf24f8c338e85f18b40000134442c04804d10000133054e49f18671d0be518c9f0f0001392327c10bf120139509493e30ce3a17ce3a08c9f0f00013e15e1ff9c1269a88c9f0f00013a1c587fe70cb4ca587fe714ec02961fed858e74131647fe714b48d164ff1c073b0068b27fb61604741aec000fa4059b6000d5100495cd7be7049a00001f380b374001a9e00b5c1800278b6025ef9c32d6bb0003e50166d80035340100001344e704bdf38a7324e7746b9ceac4031d01888bde1a3193437432f7868ca5b6c001a8a00a2c32eb0c60c023a210001ed809f0c000441017d1e28688a210001ec809f0c00047e06a11e68d000025c2088479a68328560d09e04a842d35a1a13c19d0ab75a4f309e14e7b92327209e01cd08003cd016ba9c001e6808dd7a7209e01cd2780004a653c000253340002520e2b618f065a01c6228d00c2c061c4093653c0000a22a8256bb0003c501114d80034b4019150a3061c4194a6d763000525ae06000a4800000a620001e180b5c0c0014e16b90b06900a70ba000d2b005ae06000a382a6ec60c38853a1535c0c0014a135c85834805284d70300051419b8c115bc429525aec000ff8100000a3090b00900a308be304bb88039d94f0000288aa0cdb00069280251830be445294daec6000a4b5c0c00149066e800348c012e8c10be440e75998c60977f22072d998fc70c7da4ac4011d94f0000288aa180007d409d00068e8024318608e9a60e5b953000029219d08003e6049df18608e9a6011d6186862f423a698045b317462f423a6980c75500498c30470c183952653c0000a48028c61823860c1ce8032f4608e183008b0d97cbd1823860c063a00e46c8f3ce293404286c9ce380e5b6a1690068cf000955828a1b2738e00476000346680044128a1b273b6160c76082514364e71c1f18e87c0007d82b6ca1a055a76da3408a4b4699b049aa89c22c7f90009f08b2c699b0ca900001499530000292000004e849a928d33619d02831c699b14a1600900acb494118699b039d73f8003e85aec000fa1d1b0006f500aae33861863de16047c8003d840003d8474001bcc026a1c30c31e71c5831f2000f2100007908e8003788050a70c30c7dc3008e8163249361934011a58c924d8a54d2c64926c53a00037480473ca0681d0006e700c9e50681503e4f048683c149087c9e191a0e29b0006e100cc2a1c3087c9e2934000004d41216024026a0b6000dbe010000138817a3230000567400004890110b0048054844a4b85db5885809009882d50b480345080040019f64002aac714a6ec000009f090b00480551081c41c204e0c528fc99d30000159d01a82b35eed80001a264002aa17200cfa2001da0bfb1589db610b90067cf0008bf104d66674c00005675b0000026880b827589db02629b427599d03456cca6a3260000a10928000095408529665468c00014c4d548d74cdb1a300005110c1ba33098d18000292282e8cc275980738b36b631a8b8b36e80d423ebd6c1a4eb20756276050d903ab33ad5022669d625800005263260000a481419a7589d601f334eb32db3306127ccd3ad4e8216024027434ad800357805a329b1930000531d4086465464c00014440000288e81bf91b63460000a4809ab4c4613a0255236b18e4aa88c275b04a44a369ad98228be84c632d986dbb23f82460e76c000009c818b8751fc123008eb6010df097c32935b603e6c7f04fc61cb6d8149b1fc13f1873a0450859ca34000012e121604804b8459ca6ca78000144550942109676a53c0000a48000052400000a62216012014c544259dba33276b4e096db6ccd0b48034288004d62b76b4e19d0310b4803427800458a4fce096642d200d09a00128293f3827404cd9b46b065a66cda6b66cc753ccf3096db6853acf33cc6760eb340b3cca740001bd809c316d03411618b6834141f4316321a09410a6c001ba8090c1f43163234000012c4d70c0012f04d721634804bc174001b9808e03e862c64d00000491000012d0485812012d05b0006e20238c0fa18b294a4d70c0012b04d721634804ac174001b780a66380fa18b29d091485812012905b0006da0260f60862ca46835c300049c135c858d2012705d0006d60260f60862ca4d844c000288aa32845180ec118b0e529c22d77b000526536bb18002924a6d763000508529b5c85e34805084a6180ec118b0e75a90b00900a625f8c0ec118b0116929b5d8c00144529b5c85e3480511295af8c0ec118b031cc890fe303b0462c14741ae42c6900930a1604804984d0b48034128005aa84a1aa6632d7216348048850b024024427a85a401a08c00200000a221994354cca76d8636e4a1d40e2c73a02ca1aa66fe96c60d143a84c7dce8f1474001aa8091289468000025a083fb45a68000025609cae80035101387d220942230000ace82a6787d2219db0000014613d42d200d0260010c4f092cd114ef4553100024a08859e1f52ab53b682fce174142c73a070fbd050b1cec0670fbd1126b023ad50252169006809000821f448e194a6d72178d201496000034038004000029885b87d1238a7400003402800550c25e224714b6c0220412e2127039d1b0087d123bf52d81f3e17424e7c73a008516340a28a48a6800001330400004b41d50b48037f900172cc29926b4000009882000025608000051142d200dfdc004000014a10cd24809db61886c96e92067550000024e0852e8ac4b6da900001490546697456675b6196eba2b32db6c17de5bae8ad4e9b029243f25831ad9a490fd9d0000a3b4d94dae42f1a40288aad806a5e324e26b5c82058b6d9440000a4a546b90bc6900a4be49a978c9389ad72081a3adb6b42ef1927135ae410345b66c61f2342ef1927135ae4103c7402f8d93d76b5f421c46b0d41ff8d93d76b5f42244d1b0000013443bde324eab5de840b16d8256471e324eab5de840b1d250c85ef192755aecd220589a0000278c22c00027886567bc649d56bb34881a2dc22c0002689a64452cf78c93aad7669103c7600a59ef2ea4eab5d9a44008758cc20bef192755aecd220689ac3222fbc649d56bb34881e2c664c905f78c93aad7669103c742c034a980537200a8580d000075440090b2401d5100200039b700152ca069260281c0294a01510dcb68340000848802000100280121612010028010000828c00c8db2c121a00004142004b8150b02402436008000e6c40046c050fc6d96191ae78c00098c08c2800042340142c04804fb01760a000048a8051afc6d9629342a74c60004c2066400108b005caef537e36d6072a4b9e18001493a6300027e0cc80021120080000294347a9bf1b6b039d074c60004f4119796a6fc6dac0114ec1d2a84d16a6fc6dac031d4d16a6fc6c856028e808768b537e36d7f028ed0d22d4df8db5fc0e3a39e1800144553a630002660bbca6fc6dac01175030002929799e537e36d6018eea021bca6fc6dac031511690b004805654b49e78786742c0900900802693d5e478a740a88479ff8f0ca9242c0240292a23cffc78674db302c1e7ca64f14b60c3d7bca32f039d1e28a8559aac226000142125000013d054a216a4c22600014c40000298800009d8200000a3090b00900a30a8bd000004e411290b00900a10aa22a69344dd000009a82550b00900a2243c56327278c7813a4a000021a200a160240265808000e8c8015290b024025a4027495a54858480433c010000132404000028c2859200e8b8010000096700c029696ecc000012ca0115faa4138858480432c010000053142c900744c008316f48275b000004c30131000da5adb000004c10131400da5ba6c0e9ffad8cce72724a5f99d19411445de53400001321000004f8485809009f0a8e197825a31ab4b28e197866ca597826700002724e00004c85342e04804c852d6ab6af0ce809877b4d0311078615e196c025671e18578a7401a1604804a4804d9ded35b190b2401cf70020000128e0158163657865b19a1648039ea0040000251403402c6caf0ce84ae548a8b9a000009e2000013a121602402742000026e0df62a688d21600900acb925f66ce40a544a413a35216024027888b688a6800754d1354aa689bad885848042740102c4914d00544ec935b10b090084c80200000a480add2404e8c37491f8954e5d247e674d457629a09880009a212bf766a6200027252bf766e9b18160abb34d363020aaaf604b602ad557b067439e300027c3ca42c900733c00800199e40020fa550935525074c60004e850cb87d2a8ca92000014c61130000a620e98c0009b0a9970fa5519d01d31800132164d70fa55296010c74ee0f4aa1ce81d318001345915c3e954a586c17528dc1e95439d00751c7a5519346a0b5838f4aa52da1118000567400020ea0082160480486805e0a580e74aa1cecc00020e600802a62e39d2a808eb3600010710040f0b7c1ce9543963edd638b9ce9540c742558af0a9c1508fccb091a000012c4e7980012905cf300024d02e7a16648049a05cf300025280a5e680000491000012704000092c090b024024b0200004a3015d454a4e7980012505cf30002490273d0b324024902e7980012840668c85d0629c290b024024702f82ade51a1cf30002420b9e600048a04e7a16648048a05cf300024e80ade53550096102b7b529b9f980014994e1173ff00029204a6e7e6000531a50adedd023f2af04b0cd29b9f98001498cadf957867413b257825b21604804a4168000cc920012c57d92bc338040d7d9264a94e873cc000928273d0b324024a09ce794694a103f8f049a000009b09cf300024209cf42cc90090825083f8f0cb4ab542cf083f8f14d08a107e1e0734e1f43f0f039a4e40004e6620002723e7200027230edce5cf14e9b005805f3e7864d360082a82f9f3c52e2d50fcfbc0e745850534a34000024902d14e7980012b81429a534000024702000013b05cae7980012a8149d35a9d30000159d57500000a5084a859200e408010000092203012ce1a09d6c000028c20000024780894d643433b244000482044971d468676d9a04a9931a19d6c04dcb386bf33b00000a480000121c040b2ce1afd4eb6db2ac951488a9a096db6844c000292e1130000a62839d12304eb60589f8c12db6c214f89f8c33ad866bb2b1825b02b4fd9554694e816b29a6da8aa25adad80000288b56d24ac13b60162d27f5619d051432b04b6c02c5a2865619d6c21648038ba0043c6f28d6c60aa5a6bc1268054ab2d35e196043fd65ddb780e75b30759698b8c529d30000159d6c00a597316301cecc24e6eae62c6039d39421afda342440004a84251afda68000024c22a42b437f09488400000a490b00900a4d15a1bf84e80488d9bf8ca44000491363e88d9bf94d4ffd136df839d01426fe123400e02fa137f2934012c483f026fc1cb68446000159d00582920fc09bf008ec06912524169109bf018edb0c6d45241189884dfbe1c759b0058483548137e01166c0106295d23d32cf8c7473cc0009783e2930500032ed8004634114748c0009682715da18a68000027c2e78c0009f08e9180012b04000026a0e6f0cd42230000aceaa250001c2b0020000246808d0a12cc6a63856005c25dc3013ae7830002b20000e1480104bbf63833088c0002b3a54000709c00800009120234284b31a98e1380112eeca90ce61a265dfb76914f3c1800159d0001c230020d0a12cc6a638460044bbce36338021977d58b653a0e9180012a130d8669a6c0000093096a9343012c020eed26ee5853a0612e4d34013b72790254db93c813a58a14728d422c00027434a314000025302780e8ed3508b00009b0800009b0ea0000131040000251020e8e0e096c84d80004c8549c40005116a965747070cc26c0002788b29a78e0e29d31842bb2a11c32d8c295d9508e19d3001df8e0934d80aae8efc70cb60c6ae8efc714e8001cadb0934c00009220807472b6c65810ad7460c5b61ceb6030278ed1ad862806538e09345400010c810000131054a236538e195080021702259fd4e3bf53adb32a69de838c77ea5b6694f00002926939ba0631cf8e75b622ae0c639f1cb6d982531570631cf811d000f53f65fea5810ad046ced97f023ad81bcf5b7f9935b186593d6dfea5b360719732b6ff53a39e600048c13140001dbe008635941d23000242090b9a0000264308b000099083a460004b84bec56c2230000ac93400013c4a852a5f66e5100004d13086941e404ce00004e6708f00009c80b29b6809d0748c000962b545346c025aa6b67420008182256655404eb60429a51adb60551fb1a0934c00008508a8a47ec686586284001061133348fd8d14eaad80523f604594a900001496d813a387ec08b29d6c00e11f6022c396d81fce11f6022c04740f5fff241a320a22ebffe486800008ae0242c120115c0545d5afffd23410b012013b810001c0e800dc284dcb5157df089a1cf0c000a22ab966400100b007c5464a6e5a8abef8c5cf0c000a480000524000014a19900040240142c02402942000014d069bd06521601201461b177315a055f97f336932e6027433e7e60276c30001954c002581d73f3033a1cf0c000a30b2a6400107c0445db456ba8180014212a8cd769bd40c000a62a7cb6809dcfab6809a92ada0675b6000032a38004c01769adb1a000195140020c8b6809d980322ae1519d0e786000531d50b00900a70f2ebe2b475030002888ed0ef9bd40c000a4987edf013a4adb5402c13be6a16012014c5b68580480524020b29be0274db00829f68c12d813e9f68c33aa80217200ca6600142c04804c86243df35498c980002920085c80329880050b012013c6843df3740047549012d9b0ac7549033a4adb8a0b8fd4d000013c5b8cb00004d4105d6dd0fc94d16c00004cc1d09c0ce87e4d200002942000014a11b01ace3f275b2508547fa6b719600009e211b1d50fd96f5b0993b63aa1fd3b3262cc788fe9d1b0119338fd934dc65800026884623a9338fe961b361d3a3524e03ee74082d63f24d6c1705ac7e4b5b05dbc2d63f676c203785ac7f4e80001dc900201c50d041e1cd1a364480020d40222a20f0e69a364480020cc02ca000027c3078735ba8441c3c70275116a78e0cec0444d678e14eab13c70674db366de893c7025b66cdb9ee24f1c19d1b20278e049a360aa09e3812d8ca504f1c09d3e05000076bc0080166d0680000207402d3040e6321a3a14d8288cfa6081cca468000025b02000024c809c298277e610330089a00004b204e7860005185945150b90064eb000884efcc20660114a6c0000ace95a400012b813a8180014211dfa09df9840cc063ae7830002b275030002989dbd04efcc2066051d800009f82f590b2401c76008603f413bf30819814767480002510275030002923ff413bf39b419814740357c09df9a570cc062d000000511870277e695c33028e30834811a29d6c00004d411542c9007188021e01fd59a196c00004cc13000005250b2401c5e008a007f56686742a04ae80f23f12a4b9e1800149000000a63480f23f13a01580d23cfccb33308348f3f53a1cf0c000a22a880fee5f9963a818001491da107f72fd4e86081ac9f2fd4b0c64ae85626117f811d1ca08c84534000009d09a9908aa2273c1800159d01fd09bb6c07e643827401750a135a15f430813b023d6986106740cad09a6983b2b426b614cad09ba054e28d008a9c5340229538a9d30000159d1cf060005515412a2794e6f3c1800159d0d293d3813b31eb3c993409db01f26772a33b00000a62d2a859200ef6010e1cade413b00000a226a164803bc8040e56ab18676272b797e67750045369cd511034b3eed871853b0d0ce98db18c01ce80a0ead871852d8218e0d5b1ad70023a030ad8d39e300026e0b8a11b34e78c0009a82000026a0b94dec573c1800159d1aa2a5f66eab65b46813b1b012da2c106698800012705a550b2401d7c021c2504e413444000092826a164803ae8040941158c33b02497b1f89d03a6300027885e6f0cd6ba630002688d3ee18099509b0139b48606759b29e29a54d982c1f9e6b600000a495d7cf013a36603e586025b30c4275f2c3033a73cc000908222808451a6b9f142ee900970b6285c52012e1011861024d0a812b9ae8c30832a4b9e1800149000000a6346ba30c20ce8055ae8c289e14b0c09ebc428bc039d66ce9180012448c5d1867e452d9b35d38a1774804a46d9af108ec80e75b02cc768d3302e7643864d36a320592e76438a5a000005110592bd0a8a8de1bcc00d1d8c190d9255d0ba8de1bcc00d1d30c257a151519dc379801a2c605f64af42a2a33b86f3003c7442c24021280ca0af06b9ec00089202482858683a2c00088e0330a25c683a2c00088a0200004a20430b739e0c000aa237500002218088a217915a151cf0c000a709cf42c324029c247ac69aa4800011f8100000a5090b00900a50a090f93742a3290b00900a309096f6b9e18001491cf0c000a109cf42c324028424f925e09d073c30002989cf42c324029895676f04b6c73d0b0c900a2210b2401c5c020006441000eac4359dbc33b6004186b3b79fd3a1a82569ad68000051139ec0008c40884fd61a09a4827e9023433adb50859200e1a011004909a096800000a224992426867606859200e120114149f84d0ceb6600485aa6865b3004c90b54d14e808a6453405c264d6800011f05521600900aa27a9613204f3c180015939e85832402b273961166833a0a58458d0cecd0859200ee404404b0a984d14e8a084975681ce82a31468a5116b163024d0000026c242c04804d8565ac58c1973c1800159d54224b2d62c614e885802402b28514b16ad00e79e0c000acea16120102810000eac042514b176700e7630060a2962ef268023a362164803a7010b05be2c60c9a360a8896f8b1852d98a444b7c58c29d014f286811442bb3da34000012e121604804b84a3747824d1509421471ba3c32a48000014c442c0240298a8a38dd1e19d0051be1ba3c5294e1be3e8f039d6c21612010a1031c72ee78a5b007de8c31573c0e740833278246b0d8448c3327864d360c854c61993c52c3664e168c33278a740000e1c0420ad28340000e1404d0a10d95a121ae7980012d074500004560406c36568c8d0e78c00099826281b6c3656949a074c60004c41d4cb2ab6f63c8d072d03a6300027c20000144400001421b32dbd8f2340238086396b6f7d1a011d014a56f63c8d008bb314adec791a031d00afdef63c8d008b4085ccf6db9c29a379fbd9c01ceb6040b6b8f049adb00e2dae3c32d0025c5b5c78a76d84514bddc781ce802fc768d360718df0e0934dea034c6f870cb6c688e5a637c38a7606496f75f0e29d6017d31ef38e2960c51d31ef38e29d007ff50d00d8bfe8d025729270e27e24d08cb00004f146580002742464b0e27e65a00000268800004d8473cb0e27ea76608870c10b217f811d003909339f9934024f09339fa9651c124e0f8e74007213633f3268073c26c67ea538b026d41bf1ce83380544be18480d3380a5e80a884be18481a0000f650042b0140003eec0182f24be1948340000fb9006f050001c61003340a0792e49f8c04435e140003d84015c14000046d014b1e4b927e30311a12100024d0324000f5f004e2bb4cb1e4b927e30513472a420004960648001eba00800004d41cf4cb1e4b927e30715284f8060002b3a0000249024a214b59e0268c235d296b7d7867668196b7d38e29d9b0052c72e71c0e7e018000ace8196b043433b3000001176015896b7d09a29d6c08ef62b5b0327f66ed859c1e404e8ca3137669a0984000990a3ab4fb025a09840009e2d3d69f60ce80474e0d29f614d020004e53f2834a7d853a027629a03516eecd68088fefd8138cc00001490f0c8bbf60ce8db00dfb3f12d82319de35cfd4e8053ca3795b1c58a0007c3803a2a27b9ed3400004e85b000004d418a0007c28024a00002760cb7b1e096b73800013616056565b7b1e19dce00004c8582872dbd8f14cd00004f16c1656d1ec78a74d80db4a23c32db00d8cdb4a23c53a3602c13d8f049a6c08893d8f0cb63477449ec78a736cc25dd14ec3cf8e74d9abaf3da6b6d80b08971e096c34e4a5c78274d822c99ed346caa42247825b037470891e19d6d80784c6923c32db6028131a48f0ce80443651a072a0b98d849a000009d0be03000142125000084d008000047101708c5cc6c653617c0600029880000531d000084b008000046f0109c62e63653a3acc629c16d8730a5000423804306631460c5b6063a0000108a0102316b0e6ca5d2631562ef5c6063a000001194040b68a36326803a222da28d94b04da2568a1b0e741105108594340000113c0418292a585848d0000113404228a150b9006333000954b0b093454990002258084afbfaa5858ca92f80c00052499000224808000014c697f54b0b19d0149fd52c2ca5b33000013d046f0b27eaac161ce829f7aa58594b5b000002720888a9ef5560b0e760054fcd6ab05808ec65800026424bca03c2bd8f2c64d8cb00004f1000013c400004e85f0300013a10072af63cb296db8cf00004d19900009b086d21595761eb0e64a4821b19d6c00146da68d814c50a3612d8c518a146c275b00ca6da6b6d80ca94d84b6d811759528d34a747c0c0004f8794000011b811fd4d153e660002742095f33bfea92f80c000524f9980009b0800000a633b9c7e2743e66000264221f38fc4b6189d59e785ff53a0425d1f8977b25105fea7425031ffd344c80004f1046891bf129900009a268ed448df99c09ad3460b2ff1ceb6c15c6fc49adb3152756597fd4b6cd9493ab2cbfea74031ca34c9100022c21f05041c1269b2440008908958a083865ad804b58a0838a674c00005674db0452c53b21c0e76604d282914ec8f5c0c74066943580fe6946b6031410d049adaac13718a086865b94f0000292c1293c62821a29d6c0d812e60459f72d80e604b981167c23a0b0a00062d90008c340f15d71a38a000004b41b9a000009a82a94a1eb4cc100000a4be030001490000028c228bd000004c4109443456800005312a000047c10161a6ed800b23a413b6604a2cc4b8633a1f018000a22a819a56fa0c0005240fb2d35bad9814335adb6c172b213413a6c00b4534c03e17fda04b60290bfed027414b8a340114b8a68050612e04b407a94184b8334a0c224d0a740001f680810a7f50d0450003eb01131e13f1234114000fa405cac784fc49ad9f018000a108a8f03c27e25b3e0300014c4000029880000149280784fc4eb67c06000288aa0074c6bf32db6fa0c0005241f2f0e98d7ea75b30250f8defccb6603987c6f7ea74046b3dab0fbee4d00ca59ed587df08b6da2a3c1452cf6ac3ef8c6a01ba328a59eb0ac3ef947403568ca2967b7a69f7ca33a600002b288504659ed587df28ed9b6d960ae9d67b561f7ca3ad82cfc5fffb21adb02b87f17fff48d6db333a1c17c2fefb935b256ccd0a382f85fdf08a98b6680a28e0be17f7c633a600002b3adb04514705d045fdf28edb33328231c17c2fef9475b6309945082f85fdf18b6c08e28a105f0bfbe51d000079100800071c8020b4a0d0342aec95ad0d030a000022b0379256848d0e5143c92b464d004a21b70f24ad29531d1adb0b248d073e808d5b61653a9a011c0a55b61653a9a031d00f61651b9a0e5796d85946e68047414a20c3c9245b29340000026c2d47e164923b0e5a00001444015f0b2491d808ec002be1653aa3b031d6c03ff8593d98ec045b3028fe164f663b011d01082ba573c760626b603e7c20ae95cf1d828b660a4f8415d2b9e3b051d00b411de10ed07234607a11de10ed0089a60e68001e20897fd08ef087680c5b6c1b669bfd08ef08768147412a0821ed290d08a0007b0897350843b41c8d608b66a108768044d6c076096cd4210ed018b6114000f45b16096cd4210ed028e04eac12cf4d4210e90c24741e0682260d00003bd80761461a0f0a65c51a011628001e780c8a88e4b9a68000004f8628001e680b2800009b8327e5702509140002b200001421d0000249022a0006237000800023302e12cfcae0cc8e05b40967e550429848a00015900000a23a000048a042963120c6a63b78040001178112cfcae7ea71f0600024302128ecaa10f8e74001d9ef2570654b3de4ae0ce8095d27ae049a6d800031148004b13d27ae0cb6c68001889c00209cf49eb853b99c93ee1f1ceb3000024a09ca000023e0b86e0ae049acc000091824a000009d0800008e8215dc15c1969caaee0ae14ecf464895549a1b8073b0095549a15ac004740357704f0e2946bab70560ce008eb300002588000022208dc15cfcc9a012bb82b9fa975bab70562cf811d0714000f1811233c6d1ad8196bdce3049ac66cc3aefb9c6196d86995aefb9c629c650bbee6a9a29d037ea1ad80b5bcff46b619427ef1f926b6d561151bf78fd96dc22600014961074c6fde3fa75b028df8cb1fd2db05a486f8cb03ee75b01fbf08d3f64d6d80eb7e11a7f4b4052df08687dcedbd6c44296f8434fbe11db03c94b7fe3e9a7df28e9582b228da069e0a0e8451b41bb0a00010340421146d0d12142e48c6123400003e3017280018794002e2b837c918c64d0d40003e101000009d08001878c002000026a086dbe48c65280a03a000004d840adef22230735bd845e23008e800008020200fa3b5b60d74adf0704ec02b255070ce800007aa022963120c6a6389804947f5346c0001138100001270458ceffad800022502000024a0e8319c7e27e62c86bf33a06507ea6800008440aa000004c84138ff54800083c0a80800149096b9c3f27400190d3f25b021315c08d3fa75b6058fdfe9adb660a998fff25b6db0ceb7e63ffd9d002c4f28d009447cc7824d0000004f10211f31e196c6848fc23e63c53b027c3f3cc3c0e74d803e63df9934305738f98f7ea58c6f1c79879f1ce80000c35e0012c6f286808dc6f048d00944dc6f049a0000009e200061a900087a6e3786589c0004185a0e3fe9b8de29cc13e1d9b13c073a300dc6f7e64d181586371bdfa96614618dc6f7ea746087dda320d0137c10fbb4a4340617c23d9a0e46839442082f847b3402268000004e844a5f082f847b34062de80000298815882be105f08f66814766002bef885f08f6681c760015f082f847b347ce3adb007c20be1185968145b601273f082f846166b7091d02082f847bfb40626b6c018f8417c23dfda0516c61133f082f847bfb40e3a04781a0b06858a22450d00387449a340a51b5d2409340356edae920cb30688ab76d7490a73018eb76d8c30a74003b69e69214a1b3d69ff170e7580ad7410e1935b02a231dae821c52db619b661866ba11eb808eb6c119ae976381cb6d82f1866ba5d8e008eb0025ff434628a231927e2468c0000246099596324fcc9adb35422472c649fa96d9be2500014907930c53c720f53e3d081a3adb031314f188e3d4f8f42068b6c038629e311c7a9f1e840f1d01d29e3f90f53e3d0816268c2714f1fc87a9f1e840d17ac31494714f1fc87a9f1e840f1c24e4314f1fc87a9f1e840f1d6c3f19661f53f1f422446b60e94f1a983d4f8f420589adb09c53c6a60f53e3d081a2f5b362928e29e35307a9f1e840f1db09390c53c6a60f53e3d081e3a520294202bc068e8001c4e0089303474000e25004dc0b3068000388c011c142c0a87868000388401000044501216090088a02000088900b5628d1f0300013a1a510b012013b0562942acd341f33000136115233b0d604be66000264200000524858048052699d86b02741f3300013c4605d86b06519180002b3a042c04804cc110b90061330009d41761ac29db304b6a0fe1ce14e9281170869c126800009e319600009e203a610d38650b0048056754b4c21a714ed82160240264211252410c18c073a031610d3864d06d462c21a714b6db66d9b5818628430e039d0062843f958935503291acc3f95995263260000a4800000284252eb5d01479af5b000022102c000026c285c80308c800762273c2b13b6217200c22e001138a04d667402ff6bd6b6046eff8ac4ec60601d7f1599d8cb00004d85940027af4d55b467800026421182ce13acca931930000525b46780002788520b384eb33ada33c000134443459c275a96db46580002726ce58800272339a53809ac73bab614e275893400004d16c0991fe713ad4b6dce00004e416ce8fc704d639d6c2b6713acc9adb0444d1b673f52db19489a36ce7ea7405056cca1a050ad0a2219946e8a0000048604000092c08049e6612692be03000141044500000482050b90060f300089279984b5b000005312a000027209262893ccc67600000a22d0000137046cd649e66538fa0c000518684000149096144bf7b329d94f0000288aad8325bcd98cb6d92a6000052475444b79b329d6d818e4b79b3296db0232c3a77305340475b6d43d12cb5cc65b7a00000a2211e2596b994edb00000092821e2662aa9839d0274fd2096c1d5d3f48675b014229adb60db2d09adb6d8c5c6a5930d19d003fa8d1b00fea68d81d35bfeb6c149adff7400d6a35b1ca466b53495b00000274241e6bd6b6e93a0000a621523253c2b13b6e93a0000a22080ca78566653c0000a4b6092a7d8acce8d804b48ac4b36cdb6c5e5a456674d84b6d7a69b03a66d8ac4b6c1499b62b13a21609008b82e2b1e8da1b4a07d1e8da340000930be0c00049841513c3e319349200012215413b1a2787c6529a00012c653c0000a48258e1a2f078c1ce828c74bc1e307294e18e9783c6011d05f47c61234012a28fa3e32934029518f43c60e50a2a31e87840831d00521498c2435b0074f70b48a460111a0d49fa7b85a45230289a303f54fd3dc2d229181c5b05354fd3dc2d229181c75b019fa7b85a453f18389adb1509b18fd3dc2d229f8c245b64a7800014909470c7d3b874053e300b1d6c07431ce4ee1d014f8c02c5b0390c7393b874053e300d1d0a9834641530d02856c2a1e340000090c090b02402430200004b205e6800002298090b00900a10894f115a2a463fc4dc3bf8809c0bf8809d002500a6bd6b60a92ad8a1589d81556c50accec1436c50acceca7800014c756c01884eb12d6da54c0000a221290e213acce129e0000524da4f080029233e1c4275a9d06a25ce484eb32d0000005110f19c909d6a70608c72461a40f8e740c77c909d6a57623ff21e4d604740e2b6651a0000118810ca5994d36d4115b99b5b000005110dbbae2b26653b6012f70e7305cc1cd2780008a40ca780008a40c6780008a40cd000114817cf000114811cf71bffda601169b00159075664d54042e4018154002098ac83ab52ca2000052421169972071639d360a651d40e2c72db01fe5328ea07160474c531a311946c238000484131a15194d54000097098d2a91b549847000095098d23544613a63d4c838d23096b1ca708f800051152ce38d2319b393e9a4653a27a49a4632967f49348ca7426946d1a61134a369a634ed6a5184b4c693d6a518ce34065ad4a329d023ce50d01823a7048d03288408e9c1268000004c84858090099097e08e9c32db610b012013c5a2ab12fe08e9c53b6c000009a208257c139b0b1cedb00412be09c383ee74020476798c9a066227e08ecf32966ca4fc11d9e653a3c068a0a23c0d0000f0c0485890078602783410b04804420410a70d028a444a28d0000012304858120123062514d10b02402420be030001445542c4803f604000046c10003008800495629a5352e17c10b18900a4a1601201490000fc8110b04804641217200c01e00142c0240298a0a69a5027460001f70221609008b82642c0240288c0a60518250b024024c28589007d40980653028c33a02a000600900084d28fc97534d28fd9d0004d29ffecb01f194d29fff4e8100a53469b42c4803d204000022420c014a69a6c0327e0ca04b68589007940800004513473f832833ce7f0651fd3a03146b50d6c0adab5e8d6d8088d5af4d6d8129196a5625b6f550599596a56676db032b24632b53b67c0007a821c8ac910420b1ceb607bc3a95996c0751ae0a2062c73ad8027af435b03a9c4eb1235b60a713ac49adb5584045389d665b6f80c00052583c8430c9cfcd26b0a3adb0061939ffda4d6145b60b021864e7ff6935871d3c0d0042b8340461450d014561451a000012304a5000085821e268534d000009083a8000026c20001090404cd0a04b40000132104a99a1419d80254cd3748a746013350c61961b0555a6d0299e0e74003429f893430374cd0a7e65b36c089da66853f53a6041813468cc4e183040935b3610710c1820cb6db18427f10c18214e80d6a0d605455af435b184655af46b6db36844ca958935b2a0254ca959966c00002920d0bca9952b53a6c04a997f55a966d8277ca997d812c08e80f522da0341af4961206842c2402170370a417d7a4b2906838522543fba4b0e43400002250242c1201128198d10b048044605cf180013212500002110248ab19a000022102e7a163240278a160240278885848041e0442c04804dc141ce2a1609008f82e78c0009a200002689a00010681000004d410af39bba63000272074ae71f89d000011b0442c24020902251e6394d0000009e2025476a2e0e885848040a04000026881f941c138607c7c3211c33a1818fff4d0cd966b077e258d009eb077e676cd8118e485d2f5fe04740000458410b0900848220bf5340000448410b0900838254568ff54912da1f93a0024b47ff92a4b47ff93a0858480438410e2868192f8e048d002425f1c0934010912f8e0cb40000431157094912f8e14d244fc6180e69227e703ee7478a35a8340561aa562435b0110354ac48d6c0c520268354ad49aad2b6c0b8305a0ea0b1ca9329e00005185b605d3860b41d41604741518460b41d4160452a6000053161185380004d84758e38f10675b6060c71d62852db0328230cb14039d6c071830e20cb6c0b73c60c38853a038cf84093580e70c67c20cb60524319f0833a01fd41ac0e8504fc486b60a91413f3235b6250950d22827ea4d6da32c00013c422ca0922843e396b6c00002688238a0922843e0476d9b221c304248a109ac28eb606e127e5087c726b6047049f9421f022db04e2c093f2843e0474f38054592a930a900d690145b00a28964aa4c2a40698d1a08a288e959bffc7338027902b1a34114511d2b37ff8e2c801724bcb4d5210220681028000e6500400038ae0040003fb80425aa5e5a6a9085106c200021f80ba180010fc04c68d04514474acdffe398c0100003fa8058d1a08a288e959bffc71540092d52f2d354842886be3400048a0494a14e8600043d0174000e61005b0ad9716a97969aa421c46bdd18780012181741400090c0800012c5080008760308001cbe009d0500025902d64ae2d52f2d35484489a422e7b1a34114511d2b37fff9245d050002410200004820508b9ec68d04514474acdfffe4ae0400010e405ed1a08a288e959bffc72e802c572470aa9f2e5522058bdd18780012f061173d8d1a08a288e959bfffc94be340004bc141ee8b1a34114511d2b37fff92a814600021b80c5a34114511d2b37ff8e5b0058e639238554f972a910347694422e7b1a34114511d2b37fff929810000435017b468228a23a566fff1cb200b2dfe5aa5e5a6a908911a000024c241ee8b1a34114511d2b37fff928814600021980c5a34114511d2b37ff8e570058f63bcaa9f2e5522058929be2e8000aa2000048846c22e7b1a34114511d2b37fff927810000431017b468228a23a566fff1caa00ab963bcaa9f2e5522068b400004b120f7458d1a08a288e959bfffc9340a300010bc062d1a08a288e959bffc729802ce58ef09aa7cb954881e2f8d0001250400009283a74300021680ba000728802000024b030451cb1c2aa7cb954881a3ee8c3c0009182e8280012305080008560308001c9e009d0500024902e696507f2229d094e860004290174000e4d00470b108d3468e8280012c50800084e0308001c96009d0500024503437e1341934108b9ec68d04514474acdfffe491845cf63468228a23a566ffff24302000084a02f68d04514474acdffe3924019186fc2685283dd163468228a23a566ffff25307ba2c68d04514474acdfffe482051800084603168d04514474acdffe391c01830c3f84d00e744200021080961ed1048d06c000107c05ed1a08a288e959bffc72180321ed1049a0da30001074062d1a08a288e959bffc7208030543da219636c63b48a87b4453bca4200020c80c200071e80274140009382ddbca3400004a8483dd163468228a23a566ffff24a0a3000105c062d1a08a288e959bffc71d802c7de53400004984aa1000105406100038e4013a0a00048c1612ded488494e1173d8d1a08a288e959bffff29307ba2c68d04514474acdfffe48414600020980c5a34114511d2b37ff8e37005a324bc13a1d0c00082202000012e14b4dde0966b4600020780c5a34114511d2b37ff8e330055fb4dde19c0001034051f3ceb778a74ce8600040b0109641ded1a684000409011d05000258d0dd057864d0708b9ec68d04514474acdfffe49100004070148c37415e29707ba2c68d04514474acdfffe4a51800080a02830c3e84780e75f1a0002470270b50a84000403011b5e946be3400048a0400009140800012981115080008020257a535f128000a10800012881253a0007118026e4f5ad000024102000014c4000043a05ed1a08a288e959bffc710802c70f27a13a000043605ed1a08a288e959bffc70f802e11d8bd19e11c1adf4a747c68000958211800085c0c5a34114511d2b37ff8e1b00590731f425f1a00025209a4600021503168d04514474acdffe386401938e63e8cf39ae71f4a75f1500013e172ba00070a802735eb4d3540000918200002742000020f02f68d04514474acdffe384c01639c6bd096f8d000121040000292f8a80009b088c00041a062d1a08a288e959bffc708802c93ce35e8ce9854000082c0bda34114511d2b37ff8e0f005bf1c65832c3e2500014923000104818b468228a23a566fff1c1a00b9df8e32c29d301bf1c6fd62963632b7c61beb01ceb611800080c0b641cdde0935b19180008040b928e6ef0cb1b604b28e6ef14e8c8c00043413b0f1469aa100010b04b1479a6b19cc10004d107e1147812db366422b8451e0ce800004141414196049adb0df141960cb66460002020a4e3941960ce84200021c283451a019628d34d0350629c51a04b40000288826e7146833827030a5da8ce8006714cb319664d8614cb319d31a34114511d2b37ff8eca0100003f70163468228a23a566fff1dae0094af5a0d7418d1a08a288e959afff91f81f850a1bb2fa321b62800023d0274000ec2011c2b627e3e95d07234e831a34114511d2b35fff23b0200004a413a0c68d04514474accbffe48a05068d04514474acdffe3af80597e9f8fa574022680000938200008e40aa74000eba0100001218143be9f8fa574062e831a34114511d2b35fff23702000049414a6e831a34114511d2b36bffe525d063468228a23a5665fff2410283468228a23a566fff1d6c02811df4fc7d2ba051d3a0c68d04514474acd7ffc8d40800012304ca41a34114511d2b37ff8eb201877d3f1f633e8145b69592000121075234a3be9f8fb19f40e3b0214707a9f8fb19f4123b0e1471729f8fb19f41234a39734fc7d8cfa091d6d56e8b1a34114511d2b35fff22b028900022b026c91862b74452d80000526537418d1a08a288e959b5fff292dd163468228a23a566bffe452051200045204e9230c56e88a75b0630c60ae881cb6d8cc070c3182ba2008eb6dd163468228a23a566bffe4460512000446043c3451adb7458d1a08a288e959afff9108144800110813c08a340935b5400001221918228d065b3a0c68d04514474acc2fff9497418d1a08a288e95997ffc96247e30451a14eb61230457688a58c18d1a08a288e959bffc73d008d686182536881ceba0c68d04514474acd7ffc8b82641a34114511d2b37ff8e7601747a51ae5000045413a000739009bd29a7418d1a08a288e959afff9130400004e84c83468228a23a566fff1cdc02da9eb5eb5757458d1a08a288e959afff9110512000444112b1d3a9e84ecc1c62ea7a33988900023423a475af466a4b52f467a5b32f46758c124f7ad358c3968f7a12db6dba2c68d04514474acd7ffc8ca240008c86e5b47bd19d1a15068d04514474acdffe39280597794349140001158141a34114511d2b37ff8e4601a0ff78246800008a409288a041fef049a09c000227033040013c66040027c27eec1fef0cb49c00022503304001346604002742daf60ff78a76037b47d83f7cf008eb60103ff798c9adb0117f07fef3296a8be0fdb4c1ce0c45f07e8933008e818d1a08a288e959bffc71100841fd3363268009763ead559cd818acdb1f56aace6c147465019c354b8c523464a000111064100048844a5b9c3aac60044d6c600004b10000e0e0137258b7387558c018b1928000468641000491d5dac5b9c3aac601463ed62b5270ea10d071d30670eab7a60e46b618d1c3aade983935b36c1bf8e1d56f4c022d9b63a3f8e1d56f4c023a20d1a08a288e959bffc772030154b8c321a60e90552e3148d66610e90552e3149adb66214e241aac60396d9b09891c483558c008ea20a18d1a08a288e959bffc73080275a81a0000f3c048856cd6a0d1cf63468228a23a566fffc83c09f0001e6809950b5e86bc5000079602000041a0643095891a21173d8d1a08a288e959bfffc9682e7b1a34114511d2b37ffe41604f8000f24052184ac49b19d00005112a845cf63468228a23a566ffff25608195a85430959942728b9ec68d04514474acdffff9494a708b9ec68d04514474acdffff94900001290653845cf63468228a23a566ffffca10830df150c256a74cc000049c194e1173d8d1a08a288e959bffff2988318a15b84ad4a1173d8d1a08a288e959bfffc9282d00000144482285d840b1ce6321173e6d1a08a288e959bfffc9182a6285ddc48b1ce9500000908225082150823f5a9525092800052400004b84000014c428854208fd6a74000012a12a11dd0821f58e5b12080024c2e9280012612047742087d6047633a0000a225400281643beb1ca13945cf63468228a23a566ffffca4a53845cf63468228a23a566ffffca4803e502c877d604758052cbaa72ca599981669965742ca759cf63468228a23a566fffc870800038f40152062599a98d638011a251a0d4c68d04514474acdffe38ec010ef45a6809a000418660400268c727b9104b02680010219810009cd327b9104eb0cf8000f2812dc28b093598015ee1458cb300fafd7b851653a1bd28341f0001fa098de94343147c0007d826f4a34000012104195a499eb4d000004b8550000013212ea67a12a482ccaea67a33a008575307d4654dd4824f5073a014cc4b09340115d4cc4b195cdd4cc4b29d0056bd68d0601f5be849a6011c2fadf46580e8e17d6fa33a125940d00e0ed96090681017476cb14868008ad40ba3b658a46818d1a08a288e95983ffc970831ec1e9f6b03934000004a85563468228a23a566fff1c0e00815b07a7dac01163468228a23a5660fff24c20001c0a00800002922256c1e9f6b00c740a802b60f4fba95062d8000014900315b26abde6e4ac48eb0108ad9355ee27b92b122d80a22b64d57b89ee4ac48e8014d57bc85f58311a0089b26abde42fac289a008f6c9aaf790beb0e2d805a29ed9355d417d61c7418d1a08a288e959bffc77300b1603468140e06be0003c5805182863468228a23a566fff1dbc027068c2d429f0001e24023ae1a00008840ba1400088408000233027c00078700971a000046204195d114d02680008bc089e7e89ad9a00022d023e2fa202740ef88eba2067082d63ae8829d095d0a000454100001fd80c1ca00104c0589691b4d00001130400004f1108000fe40602001044058e1b48c25345d0a0004441680001fb80c1ca00103c05530da4633800009c84040020680d142095c633a1a80001f980c1ca00102c0506a51849a0e8140009a2420003f10180800409015086a518cb604c08004e4729843528ca74020ded718c9ad80ca1bdae3297de9433a5820808e8f8000f9c04a3c50d0c0001f280c1ca0010e81641e28d0095bf1e69a634d00011a134f87f3c0961ac0001ef80c1ca0010b813c61fcf0670d08000f7404e2d97e0baf00474300003db01217f84946526b6016fa5f82483072d86147d2fc1241839d0261a02ee3468a2e681288a63468228a23a566fff1ccc020f22a53600005674a828020014e17613e4dd850040029439d279013b02802001461cc93c809d0a800010f0438d5236a92740500029200008682286a91b74000010b041bd2a3096d810728004241816ef4a8c675b000013617405000298ea03685b5b634000028880003fa060e5000828302cda0b09db0e80a00052508000fd816e2cd2062c675b183156022c25b3031d6022c6743531a34114511d2b37ff8e320102714d19800020c2000009a2b0d539ac6613020013964df59c09d19806c2da6998c9639b0b0966364d6639b0b19d48a00007a40be5332d069cf63468228a23a566fffc83827c00079c08ea3ae999190d52800020a080001e503075d3323234000024c2e7b1a34114511d2b37ffe40c13e0003c60485087bccc8726800008082545f2843de664045cf63468228a23a566fffc87084a708b9ec68d04514474acdffff9495ff9421ef332063adb9ec68d04514474acdfff90a10257c2eaf6b0720a2db6c7518d1a08a288e959bfff20c2268457c2eaf6b0720e3a038696ed64a4680d33a125b6b21c9accc15ba125b6b2022d861cadd092db59031d1f0001e208d85a63dac9483407f5cced64390d601defd733b590111adb06ec777eb99dac8189ac654128eefd733b590516cd813ee51ddfae676b20e3ad98028eefd733ac1c838b6c03f1ca3bbf5cceb072123a2e068c85983424288a2c50d0000089c0b8a54a2cd1a35000084c0d298d1a08a288e959bffc73a0208652c0935931000134426040026c31c4c32960cb64c40004e426040026434c4c32960ceb606aa50cb8b21934d80b70cb8b22966c086d845459039d6c02865fc58c9adb63155b865fc594b7a066d8457c2c39d8604db08a0ba2c0475b0bb292081235b6c6868e5241064d256db1b4b1ca48214b6340002120aa63468228a23a566fff1c18080a286292100e76c035228a09c49d50c063b6008a282713d2eb031d6d8b29225d4652db6094629227a0c1ce828efa3090d00e8efa3091a050470efa329355009d18270ff060e529e00005240258e18270ff06011d02c64877d194bc70c90ff1e1311d48a383410100083823c38a1a080800414130e28d0000081834a1e438a68d40001010400004d841ce1cd6c680000990809670e04edb009673f38675b004939bac12db00e739bac33a01b4cb4d6c0139d699096c03a39d69909d026ca0d009b69b68680b69b68d6da80da6da6b731000134410e15a6c25b731000139051c2b4d84eb6c084b36126b6cc63ab4259b196d98dd2ad0966c67426028701ad40a1530340003d9805d829306800010e4040000e0d005d0561c34000086e0204140001c1600800022d809c6852b42800022c808001b0200866aa026040026c31d7455263260000a480981000990d35d17404c08004f1c76e9adbd0c33bae809d819dda4cc674250000f42017287916534000013c5f0300013c40003cf804000027420e50b6be060002688f4000f3a01d2065941613f030001390329a2e2c6740000f32016a0ff16d3407a000797008832bf1612f4000f2a01650cafc584e9a8f4000f2601a520938b69a3e06000268904000f22017c0c0004d847b044e584b63e060002720000272067044e58ce830f5cce5849a318449cce58cb032927339653a02be72c24d082000785008d68978719652c7cf0003c1804a644bc38cb29d1f0300013a1a50000f02010c3d54d1f030001361000013610000ffc07507dbaebe6600026426ce0003fd01a4e0400288a965ec6a27e660002788b28f98d4ce80077b3fd44a96944ff533a00007ea020596ed449a03d0003f3017c0007e6021a596ed4ca08001f8808a2a596ed4ce80064a34052c69f1969ba8000001361a09f19096c000028881ac92827c646691c00083c082025c71919d0db30832b6f8c8cb6c074b2b6f8c8ceea0002f8c849ad89a00009a212e60be3232cdb06cd9e60be3253a018279e32326b00fd04f3c64a5b0000f5c04160ee82f786439d0030a868458d1a08a288e959bffe3d3011130a8d08b1a34114511d2b37ffc7a20227361d3653c0000a22ac58d1a08a288e959bffe3cf017c0600028c2ca1cad11e6211283dd29c58d1a08a288e959bffff284307ba728b1a34114511d2b37fffe5084f83a728b1a34114511d2b37fffe5260f74e5163468228a23a566ffffca4800079a0307ba728b1a34114511d2b37fffe528430b71e62133b07ba538b1a34114511d2b37fffe5311b6c30c64d221328b1a34114511d2b37ffc79202db40000050843b19348854ed9263468228a23a566fff8f1c045d193509811ceb7163468228a23a566fff8f1404023a4490996db1c1ee9ca2c68d04514474acdffff9491c0371d224854eb663d0003c10154828c914c265b3208001ff02f80c0005247b86324530a9d0c147897530a96c31ac21a2261920811d6850324b28340001058158a18f0d0000412042280002320878d68c00040e04258c0007cc0ca308004b852b34535a500010281232c00013c650001f1032040025428e5734d6b4600020302000009a318000f7819461000930967acd013b18559e31cd033a02a94669a128000f481216ba6302584e38001e70253574c604e8230001e502856a51ac118000f18153e6ad3400000ef404637cd425b00825e314cb529d01b3286810acca35815099b4d06a0001d9808c709984b402f1c26633b60206e314d872c39d0031c232c8cb6d8103b18a6cce439d026d283407b4a1a118000f2121369468460003f1267dad35b014e39d6825b028e39d6827420596d034000039b010415842cb68344c2800039901000087c0927314b0c8680c28d65aa662ac0e4686280000482046516a998ab0044d000004c41a50ba8add400021702043d4ddb7a50040028424d8690584ec2830d20b19d01010fe3513096ccd4ceb600001068103f356b6db0129bf9a84eb60b9b4a6b625106b6b5b61e958c2200119062a534b413b60c0dcb999b433b0297927686746c31b4e2dad04b65262dad04e80f19469a858ca6b613020013450a358dadb09810009ca946b1b7404c5ad5a6b60000101040b96ea12db60075cb7519d0019286b0090df4c848d6cd983a1d66fa64a4d6db6638e286b37a321cb63409c50d66f4640476c02714359a94cc818e806150680cf0a8686196188448d6d8395a017cb0c42a4d6d84a000004e846c22f4f3147b1211228c8c000159d2a000014c4052c22e9cc29d82440b1c192b610c798a3d890891d812961174eeb29b81a440f1d1b055b08ba730a6230a910345b194b61174e614c461522068eb66084117a798a3dbe9089135b302208ba730a763d22058b663264c045d39853b1e9102c74380d1b0533c0d7c280003d9013c1a16143161a3c50000452042c68ca00010c81000025a0808af334534000013217c0c0004c840002170200004ac10000013e128669a9d0e8000dac044b09a027634404b0ae35332c32b16aa74000083c086a618934d01d0c0008340a020010681508624096083e40020b028ab618612429d1f0300013c75008216d346f9980009a207c8410584b6f9980009c82670820b19d18109f16126b6c19cf09f1632db31473c27c58ceb01f1a9469b013e6ad34609565f350968c17365f3519d819cbc9cb95073a02b2cda1ac0f9659b46b6083996612681a8118e6598cb400020c2000000a22f04c63996653021061231c1d49839d0d80463994e594b4db04a6c63990e5873b611bb18e64396023a013ca0d00b53cf686b94013cf68d39100012a10244d39e0934e4400049843597a69cf0cb6c00004885a40cb7a69cf14ca7a63eef039d302a5e7869cf14b6c08139e78c39e073a612db3c1235b01ec8b6cf0c9ad8374b22db3c52db6cd882525917b781ce8e3940d01f1ca0d01d23c7686f2818ad8e1c3236500004a840757c56c70e2936500004985501a5f2ece1c0e5280002443184e5e000149020497cbb3870047409b4be5d84a1c011680c64be5d84a1c031cc173c3ef3f9404d6f0f1d01841e9fe5033dbc711a030820f4ff2819ede489adb661b5041074fe50135bc2c5b6cce9141041d3f9404d6f0b1d411653a6ec1953002429d2560ca9801380697602b5402a0e0340001d7200a164803ae4010001cd300270346158d214e932b080e02382a10288983400020102e7b1a429d3e56101405cfc00080a02e7e00040f804e7a17920103e0125c3400021e0b1a429d2656100c0400020180800040e80485848040e80531a00010d05cf634853a7cac20080b9f800100405cfc00081b009cf42f240206c0293c5365184dcffc000a23092800051194e1173ff000288aae7a1792010320142c240206402c690a74819585185950b2401d5e0090a74958328a004001945003cab09679a9461373d0bfc900a4c2485a848052653845cf42ff2402928580480525cfc00081700800040b8058d411653a40eec284285804805084000756802822ca74dd832860050b900650c00a16012014a140af29e027473f000205402000102a0163504594e903bb0a6285804805310001d5600a08b29d3760ca0801217200ca080148ca681025a73f000204c0200010260163504594e903bb0a2285804805110001d5200a08b29d3760c9f801217200c9f8010bb29a0419e7a1792010220142c240204402c690a7481958524000029242c900753802429d2560c9e80100064f400a01d945240ce839e85e4804078050b090080f008859200ea5004853a4ac193b002000c9d80112f22a12ea217920101a010faf2f22a33a0e7e000405804000202c02a8000ea10044a6194f0fc973f00020240200010120100000a4b1a429d206561490001d3e0080000298a8329e1f93a0e7e000403804000201c020001d3a00832b666fd97530002014021f7656ccdfd3a0e7e000401804000200c020000e990044a78fff65d4c00080100899d94f1fff4eb1a429d265610281285fc1485848043f014de506b9ec690a74f95840605cfc00080c0b9f80010f404e7a1792010f405379434320429d265610081404002010239bca3439ec890a74f95843c139f1d0008783cb2b8f7b4d54320429d265610d050100086833845cff80013a192c6bc12a4000052654c0000a4873d91214e9f2b0858273e3a0010b0400004d8670946bc13a02031c6bc32d540521c30420f43dfbc071e8c3182107a1efde048c7282608f8743af780058e8e7b22429d3e5610104e7c74002020d0841a9c3dfbc05134190214e932b0870a020010e1d60420d4e1efde028b5f520420d4e1efde038df9210835387bf78123a055d02106a70d4ff780e294e1173ff000292fad02106a70d4ff78123a40dd21a9c353fde048b6214e92b06424008003212004b0d037487a1a9fef02474e7e00041b0139e85e48041b013ae0d98504c340001188139f800105c04e7a17920105c0531b0950000988222ac52856851173612a00013e1000013e1000009c82000026302000026b0242c04804c605742450000aca16024026103ae7a17920104404aea859200e67004853a4ac18fd00225583e1616024027e0b9e85e48040f010214e92b063ec0080e809bcf42f24020680810a7495831f20043896b67609cfc00081602020890ab79f80010240434d37c7fbf0fff2740ac4535b1cf42f240201809aac853a4ac18ef0026b0c456c73f000200809a1601201496822ca74dd831da004d06db1375b060326c55ad9cf42f24021d026214e92b063a4008426c5427408a45355021548aa4c24a000149029548ba05a2a4d608b3a2a409d6c252c62ef7864d6d803d3c62ef78a5b606e48e18b73c073cfc00082c08052dac62ddf7806338e00023328e00023314000465f1c000464e8e00041204e8a1792010481c3aaf8f38a4d0e2ac340245228d0115a934d00a8950a3ae902549216012014900000a63451d74813a00822ca74dd8319200431d7ab3196c73d0bc90085820429d2560c638010c331d7ab329d010b00900a22aa8eb148c65915d8eb148ca7430c23afb13194b660822ca74dd8317e0041898cb6c2460e7403c5943403e250b68d6c6a10a749583172004588e50b0935b085809009a2208b29d3760c5b80110518e50b1942c04804e4000027292ad18e50b29d60411653a6ec18b300222630c84b1935b00853a4ac18b10020bc61909652d8104594e9bb062bc00898de30c84b29d820508f8268241a000107e01634853a465611dc07705110175f04d1486800041e8058d214e9195847501000047501060a9f0f7e1681c8d8cb00004c84979400009020362842a164803844010e15802f87bf0b40113632c00013c400004f1000013a1000025f0200002720b1a429d20cac2720800009f82859200e0f004000013281150be1efc2d00c519e00009a3320001361366080026e0cda429d20cac26e0a8f50be1efc2d00c693a00025b0319e00009ccc80004c841c750be1efc2d0147750000259020f1404d887bf0b4031344c80004d102b45426a6400027252740004aa046ec54204e84200020b40220114d54023ba8135498c98000292014dd409ba366c43d40812d002e1ea0419f8d000124810d764f820ce80000247022164803bb8040b4a6831a429d232b08ae0209c96b54634853a565611540426bf92d09d00000904086a3fa9a0055ceffaa4e800096822f738fc4ed280463f53400004d8632c0001361008dc7fa8c8c000159d000012705504bb87e4fc68000928272aa847ecec1ad12ee3ffd996b05fffd3a02131fe9a05411a61f92d8000eb60100000524158d30fd9d1815688d31ffecb031a429d20656149617634c7ffd3a011318e0bfffa5f18e02fefb9d25116458400043b0104296159319468000096308b9e85f92012e1845cf63504594e9feec25c308b9e85f92012f062f42f24021c80a1173d0bf24024e0a1173d0bf24024902ea0da8c1268000092200004a858d214e90cac2542000049418400043701000012d04000048e064a0da8c3294c22e7a17e48049861173d8d411653a7fbb0930c22e7a17e4804ac18bd0bc90086a02845cf42fc9009182845cf42fc9009140ce1206d4619d024dc6d1a02216269a00710b135488589ba2307b1a822ca74feec2230220b146b66cc648e2cd35b36cc91c59acb0e2c09d01871468e1173d0bf2402588422e7a17e480484163961cd346e1173d0bf2402488422e7a17e4804b85cb0e6b642c900733008058b0e04e81811469b45e85e480419010874409a68d84e51026b46c21a440813b45e85e48041301072ce881067413b9468da2f42f24020780844b7dda6801db7ddaa5b7ddba000102404207c6d0d085242c42e4288a1f1b46800012f04000048e04000093c0800012b8148ab4878c126b56480004b41025a59da43c609729e0000526680004ac1094f0000298ca780001461962d4878c33ac143943c6196094f0000298c2960e50f18a74021993c3c6196029993c3c619d7ab04b366878c32d600001445831a6cd0f18a7186636715b687180e74183ef9025803d487df20ce8d8000e060102845353800024a08672b2d09ac6d8752d0813a0ac451ad807588a6b60764b135b6c6d8189496204e82291468108a45358128a9359b6631ca8a90274227146b6663604e29ad830e3f4e6b36e100010104cd6f9fe702748a1692010e1a9451adb66322514d68a1692010616342c900742026ad14529ad142d2402042da6859200e7c0400000a22154528138185516eb4675a285a480411004528fc9554528fd9d104594e9bb067680242e4019da00c42907ada0d00e0ab87586434050b02116e3580e468c690a74832b09b0b29453084108b71ac0189aa864c853a419584c8530200132146fc210422dc6b00a2a4c64c0001490c990a74832b09e29810009e2a5f8420845b8d601474326429d20cac268a60400268a97e1082116e3580714e85b0441c5f8420845b8d602475b0859200e1c04341bd6d35b2a2164803850101f375825b000000292332be6eb0ce9b00f9bf6d196d81b2d7cdfb694eb6012b4a3c6d34d80c690a74832b09e2c53a38c12d8d0000026899e74718676c0539e7476ea53a00c6b8b0934c044ce8d71632d80a93ce8d71653a031fdda346c859200e6811100923f70c9a1832260923f714b614898248fdc53ab14187550680002120b1a429d26561090400b75d0d0a58100041c1834853a4cac20e0a2cf7cb353234211c00024c31200082831690a7499584141421ef966a64d5400000910c08002060c1a429d265610304c71ef966aa549084700009631200080831690a7499584041318e3feb0a8e7460645cfa3cb552d829573e8f2d54e801c3db0cb3552340c213f635854089a00c2084fd8d615062d6c095382084fd8e39150e3b1cc6704109fb1c722a247401bf5d06803d36fa890d00a6df5123580642ec3f1c75fa4da891340c1716c3e1cd5e9354058b1826dc16c3e1cd5e9354058e836029c069e8290a7495832540100064a802f40ae181bd0a00007f602429d2560c930040019260080007bb008c1b22907e0004360458574c340001170482000432047c30001148175c6800022a0b2907e00042e04000044e066680002260c64f87800099090400085408f86000225033a8a8c9f0f00013c400004f1d540001098131a7ea6fde0213c62209a79c3413a20800106811f0c00047419bca6aa01281dbdaa4ca7800014900a40ededd01011cbc12d80001028139411cbc33a20fc00080c0883c50d1040008040883c51a250320f14d464f8780009e3193e0c690a74fb2b09e209dd23cd6800004d1634853a419584d1049e91e04ec1019691e0ce810d8f34d01b30d9a6cf025b3519a6cf02744100020208eb64a1a10154c8246808e05f0553229375018e0fc3532072a10000511a4e8000288b4820004084851c1f86a64011d80525f082b3a27014740850fe134e89c0316c0001e08080450fe134e89c051d098574c1b22800004220661a00008b820d78a34634853a419584f879407d79a69504ac990a74832b09d0cc08004e850aebf7812a4c2260001490000014c593214e9065613619810009b0a95d7ef02740da96ebf7832d814a92dd7ef0a740505b7ef065ea83bf8c2c0e74d807d31b0934d80f8fbe98d8cb6c0a47df4c6c675833de50d6c1c1ded1ad825395a61057824d3618d214e9065613c4634853a419584e8589b8415e196c6800009a2000009b099db8415e29db0154ed84116d54023ac038b0824cd8c9a6c01d841266ca5b00e601420933653a00c20a316326b0118dc20a31652d80b336c20830b0e740592834087b59048682747b590c8d00391ba3dac8a4d008907e1e9da89cf87168a483f0f4ed44e7c48e8429d2560c1900400183200820a606807e0d0442bc3408a50a31634000012e1634853a432b09708000121811668558d214e9032b0a224b208002542934853a432b0950a7398a94f000029329b1a429d3865614994f0000298cc2000930a6d214e90cac24c2955bccdd026100048841d4b34d4c20009622952cd3744840009232634853a472b09224571cd4c200094a6d214e90cac252396d63809d00a894685286ca25346a00001361114a8b54446832d22209d809691bd4675810edec8825b028edec8827413ad169a01cf522094cde7abd13a740534a3400e4d29a00755a9ad68167b43413d9c7943433a0075928680360a66412340106f82999149a00be3f866640e5bd09a4be5743d5a727df48f34bed543d5a727df48e8173034e8513068000436058d214e919584441115e28e1a0c890a748cac23c3108004784aa9c51a128e00042e0591214e919584686210008d0aad4e69a3e03000144550000232090a7495832780400193c0223b67025f418000a481e4e3b67067401476868c32d0095863b434629a70866860c073a003650d00051b68d0024a451b0934012fa451b1969b0566e5be9146ca700fa119e4a299b011853c9276163c11d018ad3fa8680c690a748cac2220b0a97fd1a04a000023c223a4fc49a0000013c4634853a465611a110c749f996db342027863a4fd4f0430438f8e740128f36bf9934010eb8f36bfa94d268f36bfa9d00d17ff43402f85fe2468042f85fe64d00228417c16f3ce54a105de8df1c6f3fe91d00f8411c1bfa41a03a7c209c19f721a194017c209c19f088d003b10be104e0cf8c4d00b7442f8413833e51680caba217c209c19f38f4aba2107a10561f38eaa0417c209c1fdf1888c98000298ca000094b60e9f0be104e0fef944d6c20ffe104e0fef9446b61041ffc209c1fdf389ad80ab41437fe104e0fef9c5b018d214e9032b0a4b0eca1bff082707f7d23a00286ffc20fc71fdf48b0091da4ffc20fc71fc38e8982b5e1501a18d214e9cac1c880b26dc3a06b2140001c780b76d42241a000042e04634853a72b071a02db76d4264340e5214e92b066a02000cd407c55885b76d42a468085812012a1411653a6ec19980a17200ccc050b024025a0a15c2df5a023934054000093090a74958331010006620200004ac104ae16fad010228581201221411653a6ec19780800005250b90065e02858120129047e95c2df5a020c74042c090096200004b1095c2df5e7420c5f114000565d183d8d214e91f9585674074192b85bebce8428c1b6db85bebce8438e80822ca74dd83270142e4019380a1604804841410b7d1848472340d4742df46121022680822ca74dd832301000013450b9006460285812012a11de85be8c2420c5556ef42df461210a3a0039d0b7d793484189a0098bb589d6a5b6cd0a42a2eac1358e65661bab04d639d0e5214e92b062e02000c5c046b3fd1a0000009509457ac7e49a06a000024c234af58fd94e980000ace80000051112d2bd63fa69413aeb01f73a0055a579c0dfd2db602f5495ce019f73a01acfff2468012bb59ffec9a00b8bb59fff4aa2eac1f7dce811b528340881a6d42434070869b5191a01bf0869b52934042c0240298ea4af843995072d46d95f08732a011858048052410ecaf843995018e802a0af84398916045b6c055b95f0873122c18eb6d800af8439954d60c5b6d81d3a57c21ccaa6b0a3a0e0b280d1010c58481a0c10c58483411410c5848682be04316323401290a749583020462ac42f810c5949a010b012013c504594e9bb0678242c04804c4142985f023161cb400004d1214e92b06682000013e10b14396b4891905a2163b301dac50e5941237a168858e80411653a6ec192090b01201361413b7bc921fa62d0922680a8b0e5ad2247d22d10b1411653a6ec18a08000052485809009e23d61cb5a448fa45a21a3ad981d2c396b4891b348b44345b360a4b0e5ad2246cd22d10d1d02503b7bc9214a2d0fd22680000009e25150e5ad22464168f8b16800004d11b14396b4891905a3e346ad8a1cb5a448b882d1f1e3a0172d691237a168f8b134004b61cb5a448de85a3e3454b61cb5a448de85a3e3474858051ac01a00032120054b18906d4c642400ac0345080bde02ad603414b189063531dda00a963120c6a63a7c01539650340880a0001d3a008000eeb0051d96d0680000403c012963120c6a63ba40152c62418d4c74d8029b74b0486be340004bc1f158d0c0024a80aa0aa58c4831a98e99004000773802a58c4836a631fe005f81442dba58646ba307a963120de6a64b41845cf52c6241bcd4c968308b9ec6a963120dfea649301845cf52c6241bcd4c92602a58c4831a98ee500400074b802000c7e801000024f4023310b7d581c9af894000518556574050002888f9500012b05920c0024880a8b3d3cc42df56008a53845cf52c6241bf35329329ba307a963120df9a9942194e0f7454b18906fcd4ca4ca708b9ea58c4837e6a650847466f52c6241bcd4c948308b9ec9a963120dfea648f0194e1173d4b18906fcd4ca18327ca79885beac031d03e5400049c1648300091a02cd442df56072d07466f52c6241bcd4c928308b9ec9a963120dfea648b0194e1173d4b18906fcd4ca70bf64d442df56008f466f52c6241bcd4c918308b9ec9a963120dfea64890163a2d442df56018eea0f9500012105920c0024380b4c37885beac031511687466f52c6241bcd4c970c22e7b26a58c4837fa9921404ed94c37885beac051a483a337a963120de6a64a861173d9352c6241bfd4c90602c93e61bc42df56038e830659cc37885beac0516c296730de216fab0147407ca8000962c9060012e81d18e0be6452d07466f52c6241bcd4c92308b9ec9a963120dfea64b604fd90c70fcc81cf466f52c6241bcd4c94c22e7b26a58c4837fa992c8163a231c3f32008e908b9ec6a963120dfea64ae061173d4b18906f35325702a58c4831a98ec900400073d802000c70801420518d12ba0500026608c521173d4b18906f35325502b0a00004aa05a334c6830009e2e831a5c00262098d060013104845cf6354b18906ff5325302c6830009a40b1a18004a6058778a9a2e8140009f0800004f874845cf52c6241bcd4c94408000099c080001288104fbcdda68000272e9940009d08759f93509d3a0c6970009b098d0600136121173d8d52c6241bfd4c934098d0c0024d02c2a45342a422e7a963120de6a64960400004960447526ba0c6970009e263418004f100000a4908b9ec6a963120dfea649204c6860012481118ea409d1b60483b36a12cd8378ecda8ce8314845cf52c6241bcd4c90c08000090c089e5344a000013104845cf6354b18906ff532410263430009040c01f4f6a98e800004f84845cf6354b18906ff5325e098d0c0025e089df0f04e0845cf6494b18906ff5325a0ebe4f1bb3c334e99e892f039d300001321198d0c00252080cd8f04b3421173d9252c6241bfd4c9382ac24e19b1e19cc0e77656c78a7049f33db1e29d6d8422e7b24a58c4837fa99210494cb569a3606b19d425b6108b9ec92963120dfea64a85ce1219d42740422e7b1aa58c4837fa992616343000930b08d29a054845cf6354b18906ff532442c68600122138c35aa4908b9ea58c48379a992c40000962258c1a13a003bd939a12a5ec9cd09d741400094c0cc294b189063531d26008000e450040018ab0021345b46be2a00026e0f2b8a3a4a0004a20470aed345b4d7c540004d41000013a1000013505d0280013a11d2500024f02000013281db4f88a0002b21f35000133066400026c2575a6421707d140004c41673a600002a8bfa7f26cdf1d00013e14e00004f844c80004f16739cdd05080004d11fe1dd37194200013938209d013a0e928001218135314d6600f5315981ba7d336894c04e83a4a0004ac135114d6a065475115a00000a22000000a10b51a26edb6c27533a20274054744d6d81bad8e12f19d60195a26b0c1bf35612f19d03a4a00049859d8a6aa01f9d8aa49f128000a4814cec5d0057aecd697d8c5c674c53850442bcc728d000024208000122817c6800090820000024f0249ec3824d1bd4000090c08cac64c64f61c52d80000511000024103a000005085849193b07039d805d0923272087004746c12464d450e072d805d092326a28700474000009482348c94911c0e5092325244700474015628d66652b9a15669acf53000004d85d30d604b6f404b4c35833b0c4b4c3fd629d6cc611d30ba6832d98cd474c2e9a0ce80e1c79049a04c20009227da61c790cb09840012952d30e3c8674011628d66025822cd359835b411604b635cb6822c19d80cb68247914e802528d00252569a001c9652509524b29284e9552930a62ecb7e48845cf52c62418f353298800004a5d0500024c2e831ab80049847414000944087073b2dfb26908b9ea58c48379a99221845cf6354b18906ff53244221173d4b18906f35324f03162bb2dfb23483dd152c6241bcd4c96307ba2c6a963120dfea64b1107ba2a58c48379a9926817d0c2bb2dfd268000012458d0c00248800004960505392765bfa5d05000252e831ab8004a4741400092409c9f3921b2cfb9d394741400091c09909ecb7ec8d000012a1020427b2dfd2680000498751d05000243027f0827659f72d9a9a00012210ca97c209d967c23b02241e8413b2cf8c758d2831ab8004910c9f49727659f08b634d00009486d6be92e4ecb3e31d0450e894687424d5c0025c21900a8b4d094e849ab8004a8449c11104b6681967044433b6cd6389967046f529db631bd28e38ceea0e75b0000248b60271f922196d81ad99c7e488a7401bd168d0005ba20935b6db6389282dd10cb6db6c6f34ca0b74453a3141458ed1a092000121048a0850e093412400025c2d6d60850e194a87431cb5821438a7296081187039d05431d65ea28714a92c68180052451d65ea28714e806b2ea08c381cb2746c24e8bffc0015758019d1b0939f1ff00055d60040690965ef21082380a3a038e51a1b08a168ed34360f70960e096818d4c23818e29db301a29045080ce073af0a360a6486ff41a73d4b18906cd4c8340b9ec6a963120dfa9906811cf52c6241b35320c80928206fc90d0000416058d300082c08000105c0507841037f48d1cf52c6241b35320902e7b1aa58c4837ea64120439ea58c48366a6415019f3841019f726c6740001444a9cf52c6241b35320980b1a060014a1a50001d4c02a58c4836a633ac0171415f3841019f08a13945cf52c6241bf35329294e1173d4b18906fcd4ca480004110194e1173d8d52c6241bff5328c329c22e7a963120df9a9946152c62418d4c7510080033a40100000a2821a57ce104067c63a0a8331715496340c0029214c5c5d3694e1173d8d52c6241bff532888e5164b9ad9800000149686d92e04ea1250000a62d40002038094b189063531d1c02016568851400028894400080a02470105b70654102c27598021ea2dacc4100021f02254d4584eca309b9ea58c4837e6a65118494000288ca708b9ea58c4837e6a651155cf6354b18906fd4c8082c69800404104a687ea9461373d8d52c6241bff532930931aa60014994e1173d8d52c6241bff53292c681800525cf52c6241b35321c200010e10c68180053130d51feeb6d0635c002143020008508524ff5b6d832a6123f274054135fea80400149251c0d7e4e8009cd7e4b6c085245d39afe9d0944a0d039ea58c48366a64160592894340850e7a963120d9a990481944a34352963120c6a63938054a41f48824d609a00040a048e35507d22296c13400080c094c6aa0fa4453ad8001f51da3269b6080bac3d03341cb6d8c42feeb084d86680c7400002460d282001f489fb269a80001210400004d8400bd0f4443ee5b6c00001447434fcbd0f4443e11d800001490fcbd0a49a21f18eb6005e84a5d10f845b6d402001390e8117a1297443e31d0000096207c3d131a8f844d6d9851df87a26351f18b6cd8a0efc3d131a8f8c758c2202199247148d6cc074208cca4e0726b633214104665270045b660e71204119949c011d078340c2889868000044204a2a63418d06001361650001dd80a963120da98c93004298a6aa03260c0026428d134cd5263260000a480c9830009e2a5134cdd03260c00268aba4a6025819a7749ec5ca75808a8e16d35b00a11c1612db3687492c2382c676049476470594e81f008a346c22e98134d2a08fa60409524d83a5f4c0833a0d94b18906d4c63c8020fcb6820cb6128d7e5b410a7440a2869831851469b072c29a685431c6585025496340c0029228e32c2813ad980472ca2832d980d06c72ca2853a14b189063531c7808d60340e0682963120c6a638b011c1a90a170ae986800022702e8500022702000008d40cc6ea52c600011281b1432e6800009a2465800026c31931b8c0026c3280004460632c000139041ef22a7200000990b1a0c002643180004420400004dc113542174d58d060013c42d514d232c00013463263718004d10a8ea9ad304001390cb3c6a809d252500008c8319600009f08665629a000027891800045c10b3d59a9a26ca0001150632c00013611633d5813b9c98dc6001396c1963bdfac19d1b00a559a686047a6b02589391e9ac19d02a514d15065a694d4a6f8f4000526537c58deb000a4853534a6e816b9e5025806d9eb9e506741078a1a30631e28d1b060fe7812682a0c9083f9e0ca92c681800524292107f3c19d6cc2420c6d9e14b6db6d879608236de01ce8263286803b8ca34055f3c97426a1f04881a26818d03000a22a80c5f3c97426a1f04881e2ca018005249a4c5f3c97426a1f0488010e802a0c5f3c97426a1f1e91002176c62f9e4ba1350f8f488030eb0090317cf25d09a8740fa440185b00a0317cf25d09a8740fa44018743a051c0680001c6c020ce0681130680000e2e012f0538680c82bc6800004970163418004f8794000c0f005614669506564c18004e84fd9c5524f89400052400000508593060013615367174064c18004c8588e735b6b24e9467013b09b4a3085066935000245808181e735a4a0a286b2a5340000278884a80004cc10db8455a9a26800002620874c215099c884a80004f845256d4a84e9a81bd1569a42540002688247e8a84b6c9820009c8394c7e8a8ce81076a5424d6c0ce3b52a32ccc131b9c76a54a74036ef2ad3403d5795096806f8755a05529c14a1543406a7c23ad4e5030ac59a000009a27c540004e85f163558004e847c540004c20493a8a9c8000026c2c6830009b08000013f0668f85d04ac683000990825e29a1f1500013c5f163558004f1071579ad369820009a22129157813b9820009c8918a2af06742507c540004d4164da53400002788085b6b5345a1f1500013105c25968276ce7163558004e419213ddda19d1a87076b4d6c7c66d560013443212056825b33e336ab0009c8a4240ad04eb6005eed049ad80fc5eed0cb6db04d3fe2f768a740564a682a18cdacb5496340c0029228cdacb74032489904b60bb49244c8674006c39fe8d00618e0e7ec9b29e00005115494a50628c31c1cfe94a6f8f4000525f128000a4800002989f128000a30be2c69580051840d8c30ce070fb9d0d84d8c109c0e1f72d82386084e070f84741b0430fe7070fb96c10c30fe7070f8475b30318c30828e1f72db011c30c7c8a895063a01cc341a2cc68062ba229a000002620b1a060014212504344d68156500c00298a3998510139403000a22c9b30a206706cc28819d5401030f62a12a4909c8000524050c3d8a84e80105fec5465b301182ff62a53a001a128ed3400a5241c12de8494b2920e19a59697c38a74025b251a05f765a68071f66412d36138fc7d990cc6bf3ee6433a08deba037e14330471ba990340003fa058d6000fe810cbb09c6d4720d317c54857a0007ec08632ec271b51c8680002220be180008e82f831bb0008e82f860002270304000fc81070bb09c6d4723400011e1000046c163460011b04000112817a0007dc086305d84e36a044d00004685f0c00046417c18dd80046417c300011181820007d408610c176138da8316ab180004585b4440011704499c10c176138da8519d2327c3f00015994300011216cc4e04e0860bb09c6d438ca940000aceb6618c30860bb09c6d438eb6620c3f8460bb09c6d448ca180008cb6628b1c60a60a75b7a0007a40863c50d6e08001e70219f1e68d6618e37cf024d6cc4e4b1be7832d6cc39e58df3c29d986128a1bef00e75b820007e821936943580002242f4000fb04387b5a35b0000f905827c35a0935b738000f704135f7c35a196dce0003d41314afbe1ad0cebe0003cc17b1bc001e608f49435c10003c410c7174b46b6f8e0007f08948c552093556e08001f421cb18aa432a4000052654c0000a4b6f8e0007b089b2518aa433adb0c18e31548a5aab6628ca08c314480e76098304230c512004766234e187f28901ce8e8940d1851e147b44a0d71400020102000041a0421ee8824349400021e0816c3dd10c8d6e440004b14840021a087c8db0f744526b722000248a420010b044686d8ee881cb6d8000129000047842c94d0db1dd100475b0b61b6da2291ad8333b63dee20726b6c1a476c7bdc40116c0341491db1ef7100c77adb6291491dfddd51f18ed8451463bfbbaa3e51d05dd75090d68880040843b85dd75191adb60954c2eeba949adb661b02482ed55072db6d832a4124176aa804741c1ad85a2450d6c17251268d6db0648e5240935b6d833c72920cb6db6db3847e78e52429d00e3e55a0d0264faa121ad80fb27d5191a01b7d93ea949adb01f95bfe4fd4396d814656ff93f50e74c23b22401a4080a3e11d91201a0001afe00a280aeb84764c80d07302ac843d5823e4110340001c820080003f880498141ea10f5608f91441a1d0500003f78041cf5087ab047c8e21a714d0a000045b012c14d0d1cf5087ab047c92234000049410000125816b8600092c080001164040000912020668eea11d5823c82c4d7c4a0002842a92f2b5c0c0014e190800124811240002460ce98668eea11d5823c834529be3d00014c653c0000a4ca7800014c653c0000a50ca6d76300052866200048e044d000090832c60c33477508eac11e41e3a1b98800122812680004b849a52668eea11d5823c83c5f128000a4800005241240002543544a4cd1dd423ab04790043a6dcc4000904089a00012618eb399a3ba8475608f20f16800005116b81800288c8400097822480004886eada20276c4d00009634ac828809d000002560a4c70e0012b0427679accd70c00129042664cf3740000088a0200e28d257c540004f87940c38a68270000278be6a00027420eef0e6a70000268be6a00026c26daef0e04e0d95b2a87067404961cd34009272c381293ce5870674020e1cd346c22e50e3812cd824ab9438e0ce8000022f0209a51a4bca0a2b8af734a6800009e200002742f8a80009d08000009982000026a0b529ad6d89c00009a334000136136965a43413b059593c3433a0a530a9ad35b00fb18a1a0960c0d718a1a19d603c735a686c37c1518d04b1b0348a8c686670c001dec03286000ef60106d66b4d00d5cd69ad80fbeab3412db0297d56682740000088823fa8d1280f7fd4d000009e2f8a80009e2030ad758403f811686c282b5d6100fe0c614128b758403f851d00e3840ff326830d815860807f1cb62902b0c100fe39d01730d01852636940715174c53400004d8632c00013610000004d413a62a74c0000567632c00013210a8d64e3d33678861490ca9809d43ab9c09a423c000273384780004e4211c00024e098eed702740181a269aa8d800d135420000a4b6c0efe0a202746d908e00012e140d33812db322160699c19d00f7e369a1ae06000a22a86fc6d6da030005241b7fbd18274180bd7e612db185c0d7afcc67400707146802921cd355362508b921cd524da53c0000a621187890e04eb36074921c0966c0e5a490e0ce8064fe3812cc0d8789fd16a53a02260d0020a986c2380004a869438a0000f6c0463612c00024c2022c714d84b00009108272c0004760559c735a00002420aad12e63809973e4686654225cc71f99d03e180008cc0985146b01ae68534d6c09c94d0a04b40000491000024302d13ca685066794d6e68a740c500ca3465036450369a00000990b5c180026420988a03096dae0c0013c5b1aa9c25c45018ccb8b256194cb8c642194e81051406126b60172b145018cb618525628a0319d6d4a1181ffd1ada11c00024c2106780ff126aad800009108294f01fe65496d08e00012c414729e03fd4eb60652c3681fea5b60a3961b40ff53a01857fd1ac06b3429f8935b027253429f996b6039e53429fa9d80c251432450e85f28e98a00121fc90d8c0002220803808121fd91b180004784097820487fa4d15000011a1256b19e08100bee5496b81800292000022c2000014c68c67820402fb9d6cc633d7482017c22db18248c33d7482017c63a0c6786e8402f84586f186786eb530f9f9c74384121fd90d606f5c2090ff48d6c0c65820805f726b630d030cb04100be116d8d832e46196082017c63a1214606803f0680f0d02280003c604685e28d000004b85ae180025c20000f0810195e69a156b81800288c840009508259c8d9bc094a7800014994daec6000a4cc4000930894f0000298cae71b37833a13100024421b6ba2b378329080012c44d5d159bc29d00919e4de0cb06cce33c9bc29d0030cd68d0ca0d8cc234126800009908540e2cc23432da80400149a400009e210aee2cc23453a00f165d0668a5b005459e83681ce81972503948301135b0202c5c940e520c0c5b60502c5c940e520c0c740c0db141b60d00008482d7300042410b0d208001070694232f146914000828308e000126108346bcd3552080010304000091082963bc095248a000404184700009620a3963bc19d603696106f065b014f2c20de14e824e1cd1a00e8e71c0934029639c7065a026a59639c70a609450c71c039d16f283405dbca1a30a0ef68d6d81c420af049ac05d8415e196d81f8ee84116061ce85c3c308901a0700861e185481a03486a11870820441af1400fd0d4230e1042886c480011d0517b00023a088a0d4fd0d4230e104388d0000025c200ea9fa1a8461c2089134a9f128000a224a00004641243ce29f42a13071040b1749100029273e326c000a4ba4880014c52200045c11d2cf38a7d0a84c1c410347412200045411f3de753e854260e2081a2c0000149000022608337df1e50a751718002220a2f73800222081f9d51e194880011e111d6fcea8f14e8000023420ce2cda34000011610538b30935501231d38b31952653c0000a480a18e9c598ce80438e9c5994b61826143192889839d60739650d5282c72da3580001261027e3160935b3506c95f8c5865b68000028884ae57e31629db01b16283d18581cd2540004a672a00025322000252df2a0002521477cd9619683fc65824680cddfe32c326861daeff196296cc04014d74eb8cb004758916d00d178916d01b78285c122da0680007da02582883a224b190681e140b73c44ac390d00a157525b9e2256022340628000090c0de925b9e2256062687c06000288ab4a21ba496e78895828be83000149a40007c60217ba37492dcf112b071d0086e925b84b112b0716cd5452086e925b84b112b091843344a9985441360163b600002788d906184aa768a74000042e0430a36612c0000011b064198fd8d994eb619400004641901e5cd34a8000009908431eb812e88000149603f4e18f5c19d36000004d102184f5c196db0396184f5c29d6c01e981849a6c0740c7a60632db029031e9818ce82812e68d603e812e69a1b000087821a6102b812d813bc815c09d05286150d360001090400011611a21b0e8d301f0b8c3109934d81232e30c42a5b00008183a00008a2028658c300239d8351432c688881023ad810e1d0d6c0ee3218448d6d81c64308935b6ca84da28c86132db694f00002921293a28c86153adb077c3190c2a5b606b39e086008239d18a39a50680e03e9a090d048c1f4d0c8d01a8042183d340e4d0012d72f609a296cc3663c5162b60b40e75b600010c4197b06b42a4d36006c56c15808e5b6c0441b62b60ac0408e822059cc241ac00dfc1673190d618e6afe0b39948d6db666faafe0b39949adb0542a57e0e660e5b60000002920f52bf0733008eb6d810aa57e0e620408b6d81d154afc1cc40811dd14781ad760007d82303b5a0d036e836824342321741b43234941c2e836864d9c00009e319e00009e20c542e8368a5a07140ba1680e76db6d760007f080007f08a27140ba1580408e83861741b4526b6db6f52914105d0b4072db6dbd00000a225b2820ba168011db6db01dd94105d0a40c0c75b6db60b25041742d1f022db6db046c94105d0b47c18e9b3281a0f66506876d9b435b13edb3091ad81f0965f6d9949adb04e05c3c508d0416e258f9af188c2616cd80c5f8bc6e8702e1e2846820b712c7cd79430987485e42fd07001533001b21200290bc85e002b4140019801ab400b90700056ac00b907000485e0d6002b0bde00d085ec2f5806db200a1d680153b01a0003ad700112c4801d6b800800073ab000ec0d0001cea4002960900407900152c30020890028900a3c802800acfb0004e0d73d800119406505f2051500c00821c00e180a9f86b9ec0008c60200008c60200008f700896048023dc02a80600410a00400011c1005f1bab9e3000266098ae8b00023080dc285c152f9a0000268c64e7ec000988319600009882e9300022f80c6580002750246496612009d40c65800026a80a23c8a9cb9e300027c2000027c2e8b00022e80800009cc0896012009cc0800004d3019ba10bae78c0009d0d2ba2c0008b60207aa29b1939fb00026c319600009b0ba4c0008b202074754d74c60004c85a2aa79e35404c64ea6c0009e213a465e0000acae272d7540cf4c60004d129600c00ace9a76c7540cfa734d1d5053b4ae9300022780c6580002650246496612009940a32c000131405f0b453400004d85d1600044d0100001318112c0240131810000098602f3569a990eba4c00089603196000098409192598480261028cb00004c10178cd5a04c6496612009f8296012009f8212c4801d5b800ea9600c00ac8005c7080020001016c005560c74c76833b00003ab50016c400b8df00052c120080b200252474c758094c6580002760800009d8200007566002634853a72b0738700092c120080ae002a71d31ba0f53aca0e9d69a6a620002642542bcb3da04a6200027880000292a58060052451e59ed02740000268b9ec0008f40998ac6af3da0ca62000272d8ef9abcf6853a04b1200754e002d8005c6880020001012c004958438ed024d00000ea94005b62005c67800296090040490014b009004f14c4c38ed0652c4801d51800eb6001719a00080004047001000013446b4c38ed0a76e6964480231c026ead39d51729d00000ea7c005b1a429d395839b980049609004043001530e3741e64d00000ea74005b634853a72b0737100092c12008082002d90e3741ea519259848027296012009cbe93634853a7e561182017526c690a74fcac23040349b08d29d3e56100fc0058d214e9cac1cdbc00349b1aa590a74ff58409e00693634853a7cac204f002001718a0008000403f001095f03c4e9cf180013304c5026148a69cf18001310400004c410ca451526b9e0c000aceba2c00089c08000013d05e54548134c4354b00600564002e2f40012af194d074833444c0005c5d8002d194d0738094c65800026420000751e00231a429d395839b18004960900403300189ca69d0799d464e7a59b480278c6496612009e207d5ba40974c60004d16a9600c00ac8a3c7ab74833b1813119b3b74853ad5d1600046416dcae9549a689880009a26c44532d204a620002726cd48a65a409d01b000b8ab000432f8b4812686c3b2f8b4832d8005c538002d1dd97c5a429aecfcb901e73b173f80011618c00022c31800044f8048a59120089f009cc8a6aae930002242073df326a53847c00029329c22e7fe0005262e9f00023882917cc9bae9300022881e7dd9025174f80011903de79f76419d2a0512c090044a805500c00808c00af80bc68a1a682831057f1a28d68500002458080000095e02e08a34093400009120222a58024014d04d14b18228d0654800024380d0200029c2d15543f18228d0a68100014a11b01498da040005184a5803002b3a72a0c6ec960480221c03a2a000b88b0004581cd0c027606c400b88900045b1cd749433b19a000b8870004039b585c6763021cdac2a094e8294aa9601801444002e20c00112b0ef2a580240146125802401494a96c01e00a4b1002e204001258024014c5287dbdba04b0048028426c400b87f000454da05aa62600170fa0008000029232968109d00634853a72b073250008a67d3f58d214e9cac1cc8c002519f4fdd0544a62005c3b80022a492a9200000a62a58060053131002e1d400128924ba06cc400b87300048864b5b63fd2424827418c400b86f00048b4db52c09004690134258b5b09db6cd8bc58b6db4cea58048026e08e2aaf14d4e00009682a9942b8a1af025380002560800005240000142152c0300284228e286bc09d3552c03002988e2820af065aa0040051115e914105785349030df928423c01ceeac65145f6f065a000014440bb08a2fb78538d42297233c01ce80d89428adc37852db288515b86f0a740cc400b853000454cb25a681b31002e144001213fca2432d3667dcafe08c240e6e57b182309004741b1a38a15b340000135054b0180135046d10b00752c0090057854b0060054849794210b3a600002b3a151b000b84300054ac11d65bb6db6db6aacee78c8276001707e00087616c8265801200aa3aa8000431c012fcc3b7421844e8cc0b844e8031a429d3958397080049ba24fdcb140789d3669229a6ac61d922a88b1b6d1926e09a8af3209d618d8005c1580026c3677b58636c400b8290004d30532bc13a6283933268d91000121040fe4cc9a692c8800097081c99935a05cc9b204ec002e07c0016b0e64e9bc33b1a429d39583963800453cc9d2f87a9d01634d90252c090045410d8005c0c8002d611d1a6c83313043634853a72b072c10008a63a34c907a9d0505364091a0a2be0a6c852680554b00c00a22001702200089584bf2fc33c8008a5802401494a96c01e00a4b1002e03c001258024014c532a3f97f558d200a3a01b1002e0340011507f2feab19c020a2c002e02c00100000524ec7f2feab19c020e3a00c690a74e560e56600114c7f2feab1e40f1458d214e9cac1cac4002518fe5fd563c81e28eb9ec0008fa03e828a80600423c019605f868e8b00023d80fc2874153f1a3a2c0008f20200004ba044850000126c05f3400001338112c4801cea800aa228005bff800200010bc80118550e99408962400e74c0040000292000014e152c030029c20016ffa000800042ee00400002810341f412c4801ce8800d2a96018014a178a4b9529b00002b3a0ad0020028c3a95fb8bb77400800a10aae8ee1709d85002002989c3dc2e1329b00002b3a1400800a22e4da1709a893685c6740000137044b1200738a003a8005bf780023144095248173c1800159d0001ce18008000028892c1200859c0098d00b766cd90ff868109d054251c4a816a92e78600052400000a62509502dd0013ca8212d98a5860041b4011a43ca8233a0d82982084b636c65e42608233a00004a410000736600231a429d39583943800496090042ae005cf54e4a4184694e9f2b0855400b1a429d395839428006906354b214e9feb08328034831a429d3e561065004002df6c001000085540088a4fdd0e50ae8c534000004e854b018013a10e0aa8c0952c0180159d128ca0aa8c19d000082e802a994155a96a9db608a0d4f855a39d86c287ad42e1337a4c1e275b044a8cd35ce0000922db0be5cb2c60cb66c1a72e59630a7474580011e811948a34528565229a000004d854b018013611948a9d30000159d02a0016f7e00080004272007551eea4dd8005bde8002000109b8011dffa409d80002deec00169dd38084c60c6a96429d3fd6104300630634853a7cac2086008005bdc800200010998011b990789d6c31f5269a0d4000084bc00b2cc9f526b4000001444000084b4008000050848a7e90276c60f4afbf4833a005f9c04259b615453f38ad6a746c000010928010fb20f12c18229f641e6740c573228d6503b9914d0000132173c60004c840e6454a8434002de840010000846c00aaa10e326dbcf8002d11c5c04279730010638483c4e80d8005bcd8002000108a801196e64d340001cb7800b6222beec8328f08d89a334eec833a011264d1a033e1259064d0554b00c00a224eaf2f093900e529c229678900526538452a5b3c7802924b4451a634a56d0051d01845f8e634a56d005166c0317e398d295b401c7590a170d185000046e04131a0a5000b785000522a8cb14d0000009b0a96030026c20016f06000800004dc132c568aaa43966ed9c8800095821743473813aa5803002b2248366b813b63106ceda433a0000b77900054a6480b4d60d4569202d6000000a23a65c4804269618010fa012ddf240233ac058490084b6ccd4b5849008ce82506354b214e9feb087700ca0c690a74f95843b804002ddb40010f69fa6809418d54c853a7fac21d40339418d214e9f9584620657da7eb404a0c6aa6429d3fd610e6019ca0c690a74fcac22f0357760f1327bfb0799d0a5000b765000451d651a0000049854b030024c20016ec600086ceb69a0a854b3adaa4a960180149149675b75b02960600491165deeb04b606a58180129285deeb04e80005bac80021d205a340c556548109340d9518d95204a5b062a9511b2245560474528005ba8800228cf2868000045854b06004584002dd3c0010b28ce7864683710400448494785989cf039341b9020023891af0b3139e072d06e208008a2458f0b3139e008ed8c9b02cc4e781ce8000b745000428ce681190d062a328ce681291a0d919467340949ac189946734094b666a6f1989cd2ab023ae7b00022e0b8a960480238809882aa0180108a01c3450da5745800115040ec8c69a340000930b9e60004985d1600044c1064634d355244000488413c8c69a94f00002924c8000962093de8cd02749100012441a18cd02518d4319a0ceba2c000890830309a048d39ec0008e205061340934007430c0c26852a50c30309a14eec28261b140004720410ab451a90b1400046e041568a4b002401544000022a80e9af28005b8f8002282d15a0258024014a14a96c01e00a50aac400b71d0004371f2b51440400000a48000051854b00c00a308005b8d80023c675a6e82a12a9601801421000b71900040545da96009005244b00480298a54b600f0053162005b8b8002284a8b84e812c01200a22952d803c0144588016e2a0008871a5c25b14e1c69719d096048022380ea52b1002dc4400114d580b52c09004450100000a22680000518588016e1e0008dbdc02132a5b00780292000005084002dc34001036f85c119d035000b70b0004069481094b024011f8168000051162005b848002254d290233b6db6d97553444b8253a0a84a2842a084b61408000a4ba0020053112b70854119d6cc4689950465b6db600000a4b0c426899504a75b001f00aa08cb6002ef805504a7401d6229a0592c4d6a9600c00aa2ab54c9496204ec92921558676d92922538669600c00ace92524b990ce63292246b229d04de50d012b8a0016dd20008a00fb78246812c048024a0a54b603c0125040000962c400b6e70004367aa0fb78a4d00000124400009182a5818012304002db94001065f50f4f01ca58090048414a96c07802420800012962005b7180024d64fa87a780e740d8005b708002007d5cb8c8d036c400b6df00044fa87ab970e4d0d5b623cbea1eae5c04529a5982401445b7aa48b2fa87ab97031913d2fa87ab97051d6c7939ea1eae5c0c5b635c5939ea1eae5c14740d88016da60008a60fb681191a060016da2000813b0f4d010e4d6c0c3917699b4040458363625917699b4040c740c28960900408a00490553c34000022102a5830022102258240102180100004470178d73c60004f87952c4801c4e80080cd543a63000274223b48aa4c64c0001490e98c0009b08a6d22e874c60004c84623a4d6aa6c00004f167a9d1a404ec439d1eed0676e78c0009c90e745b1a0cec65800026c2ca0524a695000009909b8820023c23da9496a928cb00004f1372040046847cae90904e81b6374b0904b6c75ba584867436c7cc725a68d866a312096c458cd462433a01c2b3650d36914553651a6c000049c1114a4de36126800012504e786000531d4ca28c9bc6c65a1d40c000a23480002460a80080142125998c9bc6ca68008014c4cfc8c978361ceb6cca8618c9f58b652db30000052450c64fac5b29d6db4b120070de0020464de2e194b6cd86da8c9782e30e74da58900386b0010099491b19346c14c99491b296c3a400012908a94d2524361ceb6962400e194004009a1d970c7234db119b09a1d970c089ad501d5b09a1d970c18b00000a49b618d56c268765c30a3ac661329fb09a1d970c28b199a8ca7ec268765c30a3a00341ad3c6a43446096a96429d9fd610618c12d214ecf2b083090f6d0ac1c30223411825aa910a767f5840851a30f6d0ac1c30626804a3c30f6d0ac1c30a2d046096aa4429d9fd61045467861eda1583861c6418a48c3db42b070c48ef50282380ae783400021cc02e7e0004398040000208a00b0628684a90ae7e000438806b052902a603146800004b173cc00091c08000437805cf300025480b9e961a401238173cc00092700a1658334d00000922000048a05cfc00086d008000129c052c048024502000024940292960c094a5cf30002430200010d60173cc00094a02e7a58690048604e798001246019a122c1813a042a3054b0120090409081613ded1a39e60004bc139e60004a10173d2c348025e09cf3000247c030b277824d21130000a22ab9e961a4012d052c048025a0a58900383d001728005b33800200010e1006456194b27786508a5862401494b00480292e7980012b0400009582000383b001258024014a162005b328002960900437c014b0048028e0a4d994b2778a7473cc000948200004a410001c1c80092c01200a30aac400b6630004960090051418b95f5e0973d2c348024e0a58090049c1000005240000142105f95f5e19d0c6e3657cb97196800038330014b00480288855caf972e5380258a2b2b970e75b06a3b2964c12d52d825373f3000288ed32c52c9841a39c055aed593083408e8d831002d94c001128a9dd3083472d92c0480258987e54ee9841a04741cf4b0d20092296024012452c4801c12800b1a429d3958387c80040016c9e00080420fcffc3c117512c348025207b21083f3ff0f0c74585000084900b9e60004830139e6000480805371a00001248173f000211c02000048101000012fc05334000024702000108a0173cc00097c0a8a73cc00097a029a54a0000565ae7980012e81000025d02a84a46c2edb258900381900160005b21800200010bd005234e39bb6c962400e05c00740016c82000800042ec014c810cb72ca940000ab0b639f3c80083d008ba0802b84ca940000aceab088c0002a88000051852c4801c09800ea0000216e00a61c98776f9240005084115462113b6da037022113ad80940c35844ec00002920000215e0088e182e13a39e600049604000092c08d5652b7a3a8600049205b21d5b2b761b736b2504eb6d9b544b140d875b6cdc226000149422600014c60f7032113ad86d36190896db3129b1b0c84ceb60da4432112d9b312a5110c84ce808a4de51a25000025c2962400efa80100016c3e000903bca6800004f184580004f100002542962400ef980100016c3a000849e57825b681d6c9e5786762364c2baf14e98059ef69a3360e922b3bc32d8c2b5a48acef14eb602272b46b604ba89a8d60726b66c739d5d44d46b0045b363958baba89a8d6018e8e2ac280004038044cc6800004941000024902000100a014b012009240933400002460a5802401461653ea2b68400048411521d1f5374e2c7a809db6960240120810358476f50138d214e9cac1c29c00200edca0799d54000025a080925692d52653c0000a4800004ac10144ad25ba000012904042ca12096cc17c5942433a03de51a0097794d009545b7b5a0554b2965e09d594514bc3329e00005241656ef5e19d66c02ac3f96bc12cd804b00480292949fe5af0ce80c0fcb3e1e659819009fe59f0f53ad800020e809359468a53d6534dea0ac1dadad8000051134d78e5609db00c378ffab0ce8302295825b60000272030de08a5619d3602864b4d6d8177d3e097e94b6c6297d3e097e94e8a2d4284cc68000048c100002530225809004a60533400002420a5802401445cfc00080a02a9f5154200025c20e7d3200201808fa3ea6e800005ae18003a85692d4a6c0000ace80335848273601219b7d1219d0056723c4b7a0201bace4799d801b2cfb91ea7403de51bca051617794d000013a184580004e84000002660d16ded4b002401596aa652cbc13b360c400b5af00044994b012d33b42230000ace80304a5869099d81a2265dc99a42a7660c4ab89dca8239d05cbbda686632cabc12c313559655e19d02cbded359b054002d67c001183f2d78259b04b00480292c400b59d00044a4ff2d786759b062005acd800224fe5812d32db0c0cfe5812d53a04d651a1cfc00081834a7aca68d41cf9e40040411e0ed6d511073e790010e1dd78e5609dcf5521fa760add038e8183d0fd3b056e8145b61899e0f43f4ec15ba071d000016b12000807e9d83f5f40626b00543f4ec1fafa0516c04d3aa1fa760fd7d038e8260af06803d8680182ec68000048101b1496012009dc0800040d015c28cd0960090051859400002720cba2b754b002401591d9edd3743568ba02718c14e1a2e819a4f000095c08071f74dd150947be56b63a020005242767ba504eb6d8049dcc96096d9800002920df73258674d814776eb44b6d8d131deedd699cdb077b8d536a9d0960120098821146c94d0544a2691596a9200000a6296009005312948acb74154b00480288947446412d2c01200a4b6d8c360bc7446433ad8000004f1000004cc1700d11904b668000013440000131043e1a23219d9860f868879229d6c01275edd35b06a0aa56b44b40000144405642125d78c1da1c76d805642125d7be61da2474db612642125d78408ed0e2db660469642125d78408ed123ac0000e8e80118d214e9cac1df880092c120084100c50424bb3053c1135b00003a36004634853a72b077de0024b048020fc02b21092ecc14f0c5a634853a72b077da002015908497660a78a3b0d45642125dfcc29e38ec12b21092ebdf30a7923a03ad279b9b552343322e93cdcdaa934a814224f6cc5472a48cc6b0449ed98a811d001c08329ed98a8115204194f6cc5408e8960900425019414e0d73d8001124049050428a1a1d1600044701261475085346874580011140400002510230b508534e7830002a88dd4450000443010948a114096855cf0c000a708e7a581a4014e10da264714195240000294200008fc092c01200a509050a284506742aca25802401461122855bc32e786000525cf0c000a108e7a581a40142113e8a156f14e873c30002989cf4b03480298891323ab78a5b639e960690051125890039e6004000040b80758028993d5e039e7a581a401494b00480292634853a72b0778a00200a2055f83ce7435048a1d4f0cb40000288b9ec0008c4084a7d143a9e29a482fc4ba6a781ceb6d52c4801ce9002040228557cf14b400000a222ac40abf781cec25890039ca005828293ef9e19d6cc0090954f0cb6600a9212a9e29d004a5c53405c65cd6aa00008f824b0024015447a9632e04f3c18001591cf4b01a401591ce58c49a0cec6829630e3c33b352c4801cd50020404b1a77cf14c450c1c9abc0e741508a342949a84534000004d852c024013615b284d73c1800159d2a264aca102752c0090056492b24cd0679e0c000ace8000e63801258240102810cac972419d80000085202789592fc9e29d1b4b1200730c0081814a134d1b06c76984096d8523b4c204e80a69434114250ac8d048d0000097092c048025c220e31591a2935b54952c048025424b120072dc00800020a0800020d80983e318b91a072da5802401494b00480298800012610000e5a801258240103049609004190124e7e318b91a008eb4b00480288b0000e598010247e318a3a8d0045b25809004b1000021c2000082a021ff8c628ea34031d6c000092212c120085089609004130144fc63146a9a008b60c00010610ffc63146a9a018eb25890039560058000081e028017b74d0c8d604fb976eb40e4d6db0257df72edd68022db63319cf5c7f1e7bf1a1c740001ca30020958340001ca10026850b0d73cc0009683a2800011581063439e3000266098a08a29a0e98c00098826acb2a9e29ad074c60004f8400000a2200001421bace2809c0434e6cfd9214e80a2c228094ba8b08a0674029eb8a025a042ea7ae2819a1e27ae2829d6c081ef35a6b6c037ee3412d0025bf71a19db614b293b8d14e80249469b038ff92d34dea035fe2412db6c346e5aff1219d81725c791219d6019d6ca52432c60a3ad94a4867401e5ca1a018e88b848d04a7292708e88b8c9a232c00013c48cb00004e848c9611d1172968000013440000136119c5047885c39d98261c30423c42ff063a00721645c24d0093c2c8b8cb504c111d642f008f2210043a00382268b85e011e4420b1340313044d170bc023c8841e29c50c11345c2f049221068e89234a766560e2e80152c3002052009480a0b00a306b9ec0008a602982b7028001690a0008000401200461a885745800114404060aed8d00001278173cc00093c0ba2c00089e020000090203b3455cf0c000a10928000e2a801514000116201248d29d995838aa0054b525cf0c000a62000014c4000714c008000050c152c03002860800022bc02491a53b32b0714c00d0bd1cf0c000a22a8000e288010491a53b32b0714400a122ba8180014904e2c24dd350001c4d0034aa5806005284000115201248d29d9958389a0054f2a4302d52c018015973d800110c04838a9edd81400800a10d040002924f58c9e09d004e67b52d04d0a479c9e09db608f1f64f0ce873c300029434a0003882004491a53b32b0710400a36573cc0009383aa80000518400008dc08a5e46dbae7860005084c531cc4d84e8a8000233022944cd84e438ea66c66948ef6c6747a8e7b00022d0229b336d600001444d73d80011581196336c2760598be6d8ce8c07fe6d84b4160b3fcdb19b3f0ef6ca74e8b000221021978a341942b2f14d00000132152c06004c84628a0a72240e5aa800023608a65145053912008ec6514505330a900c76d98000e0f8010d48a28a0a6a0d2018e998000e0e80109234a766560e0e8015a5e429c89039358c631e5790a7224011636328795e429c890047418924f12191a021a72493c48a4dd40628e4a5e240e5c11003aa5803002b200008da02491a53b32b0704400c11451c94bc48023c0f002248d29d9958381e0051451c94bc6b6063a06c00011447b2825252f12008b6e7b0002323a74a09494bc48063af850f0d18b628a14000118c0452c680000908200004a4100001218152c0c0090c08000230808a58a68a800023902000049c1251491cb3549000046e0400009282000014c54b00c00a625123966e800008d408147d9e04a7571f67833ad800011881000025c228e152097acd2200025429010012704d52b8e15219d9872020024a091f2e38548a7401091468012c11269a00b782240944a04c5296f044833a1954b030024c20000892022d651a0e40400488455bfada68372020025896f7d58254b00600567452defab0cec18053dde86359b031d04504f77b469800022e0800012e10a4efb7824d30000454100002542d454bbede19488000930e8a92d2efb78a7601949077d3c073ad9a440004b11ae52efa3ce297ac00592ef47380e76cc4593fef4738011d061f43ac1234d81a937e875864d6db025dadfa1d6296db0ca3b5bf43ac53a629a28523650d00004441000011b054b060046c10868db468256e208008c828c00023c32909a3612688cb00004f16e408008b829400023431b6c268d8cb4000009a2dc4100115051800045864f6c268d94ec229c3242ca66c04741b155f04d1b19346c97be09a3652db27133e09a3653a016d36d0d062a3f69b091a0d92b7ed3632681b1475bf69b296d500c0087a02410cb7da361ce80b0d3025228d30652c30021b8094ea4d341b149b9e90259986a38b73d20ce9cf600047607614000752802161a1d1600047206451571a1d1600046e0400009382a5818012704b9a0a92a960180142190100125049df22a53c0000a4ca7800014c65352f0300298cc080091824b27f26e82aa5806005112ad966a53c0000a4ca6a5e06005269194f82002921d9ed2c04eea128000254320200254255f24d5110d9810012611567bc9013352e0c00910967265240ce86d8a8060041d016a80de4809696106f240cec04209b0920a743a2c00088409538a35940628538a6ce00004c84a93008013104758a9cd4e00004f100000525cf0c000a493008013e12962a7374260100274251c54e04b66cd90368e2a70674d888539a69b6c4cc619c096dbd24f8c33833b6c0e4e8bf0ce14e8d808d181b4d1b06acf460612dbd16e53d1818cf2d71c60653a3600f5ba83196d811b27add4194e858aa8060042e0561552794340000119054b060046415403002150200008a40c1d91e091a4a04410011704457c0611d91e293400004f102408008a8319600009f0bea5a66a68e811040044c1000013a193ca9809d492c77813a0100d334d0091829809689278c14c0cc9cf4c14c14e81104004718ecb9a6804c97b5c0952cbdae04e82a018010d05038a1a01f038a358093439a6b5029618010704c6687025a6a04000511095663343833814f663343853ad828cd3b4865b063504334ede2073a0a806004286792868089e4a340216df969a06c4b95b72096808fcadb90cc7c18db7229d01d02a96fac2241a1d828000206c028f9f7d61521a39e60004bc1f155050000217c0213f79d754102234115d2300025a08715da69fbcebaa083134000013e173c60004f85d23000256080000135075534fde75d50428a1118000567550001c5600894000091e02491a53b32b0715802e255534fde75d50438eb9e0c000ac8000e2900409554d3d0bcebaa08918446000159d0001c4e0095000024580924694eccac1c4e0092aa9a7ef5eeea8224731912555b742481cf3c1800159d0001c460089234a766560e230044baf6bd929c00c9555415ec873a3a460004a84317d89049a6c0000126118a92fb121960107ea4beba481ce8189c44824d0046d49c448654da938890ce962858d422c00027434a18a00004aa04799e29a84580004d8400004d875000004c4100002530213f3cd6ca4e2000288c26c0002642369657cf01309b00009e2595134f033a630857e356096c0737e35619d3018a24d359b3225f144812d80db5be289067400351969a600004910403fa8c84b600004a4140fea3213ad80a3bca35b0a2836f7b4d35000004cc1000047a079446daf04b47618db5e199d210011c8195210011c818d210011c81a0200239020ba42002390280e53e39fa9d6d956673a36c3ce196da53c0000a4b3393c636c3ce29d6db330f8416c3ce296db6d4c10761ce039d0008db164665810ab0c32e54530c18e9b00da5bc15ca4d3605c96c29e0dc396c32892d853c1b873a39e600048c131400075d00838d651d230002420842cb14d0000132184580004c84748c000970855f2cd6c2230000ac85668000278852cb7960270e880002688434a0da58199c00009cce11e00013901652e32c0ce8e9180012c45132cd346c04a496025b66ca3aaca4960675b0254f28d6cd836814f69a6000008f0ea29043c12c30d1e569043c333a420022c32a420022c31a420022c34040045841748400458501ca7c73f53aa801482568cca900001496c04e8e04ad199d6c0078412b46a5b01fce104160639d0121306d0d021278986323756ca28648493c4c3293400004d168cb00004e8632c000133043a94125e1318729cb6000013610000131044e34092f098c39d6c4a20424bc2630e4d6d19600009e220c1092f098c045b6f4221c30424bc263031db10e6d42125e131828e8d8008e1784c61c9a6d19600009a2233f942f732c36c12effca17ba9d024617b8935b06445185ee65ad832ce8a30bdd4ecc409d10605dc73a0b06b9ec0008bc0bc2865c35cf600045a040001168178a5c6800004b41250001c4c02728e59a000012b0400004f173c60004f10001c4402000009d08b78ae7830002b3a000026c204bbcde7b0002250200002720e52ca1209d000009282000385804d45aca6801836b6b0047d7e8aac33adba2c0008e82251285ca6b6e930002360a32c00013c446e1176b5b745800119040000268893c21709c0993c7e8b8ceb641e2ed35b0744478b84b6c29511e2e13a007448a340282489024d39e180014c750001d980828c1244832d0ea060005110966e30491214e6ec60a448073ad8046092e4f14b6035182932781ce851a286b023451a029479a9f630bc2b178a268d4000004d842754fb185e158bc716800004c84051d53ec6178562f246514d0f6311340b917858e800ea9f630ee62b17922c601e714f631b18050bc2c740054fb185e3f58bc71358c04c3aa7d8c2f1fac5e48b6c168c38a7b18f81e50bc2c740001c98098d214e9cac1c9380094b0680003910118d214e9cac1c92800961a2aa598514b1ee8c18d214e93f2b0a62000012939e60004985cf52ccc00930b9e60004a204373c5343dd1831a429d3f9584885ee8c18d52c853a7feb09109ee8c18d214e9fcac24f028cde51a1ee8458d214e9fcac258bdd08b1aa590a74ffd612c4f7422c690a74fe561268142e3ded340000049152c0c009220000496047a4b4cd73cc00094b9ea5998012973cc00092408e37e54c04e9ca73cc00091c08a734a3400002542081a6b4d00000930b573cc00090c08a10c3412d9320002442d0ab3c21868676049c56c30d14eb24f52ccc0092261521a4c9a196c9900012930bb6c34993453a0451219ad1a0e7c9666004b84548509a0934129cf92ccc009509298509a196c6832d30a13453b6cda689292080920c39db663412925950920c0475b6000049130292574268a5b605baa49b81340e7400764d048d005c3b26864d6db6d9a24ab8764d14b6db6cd02f1570f9681ce8628524a3491000121041342a4b4d2440004b846ab58a12094a85a294b58a1219db60a5ae53e48a740a8a5593d890ca92a580600524a2ac9ec48675b065ac96cf92296cc52d64b67c914e8092c968d06c4542949049a0d8839614a4865a14c71411d3a40e76d80581c51f274e9004741aa00ba30278901a00038d300152c6003e74019d0164e01400531280026302789034340a29e3001f36008180a9c8cb1813d4834000101601190553c6003e640100008008038bb89430178221a22aa140705762e4bb89430178a2340000970a11c00025302108e000121405ce31725dc4a180bc71340000950aa000025102000004830162862e4bb8943017922930ca708f800052508e000127810847000090202c62862c96c250c01f0b1d0000244284700009340842380004be05943164276128600f858b54b00600564002c8640012ac15143164276128600f868e001642e000b45450c5909d84a18f07c3c611c0002470203514316427612860082c76450304b92ee250c05e388d84700009382060825c977128602f244d4840009282546556622a119e8001230529c23e00014994e1152fc3002924a708f800050868ec45d3094e11f0000a62be5d89ada253847c000288bb25f1026eb1af8833a00000930b56c4c0ec4d488400001445bd23e1f1027637c3ce2433a06d80007bf4009807847825b1aa1e11e19d064634d1a6c37030c66832681b548118210cd00e50a600012c5b637e42304219a0023a06d84230421aa2e022db27aa30421aa2e023a03168914680751229a25028915aa5803002b200163d200080007b9c00aae25424dc00163ce000b4aa0e021306354b214e9fd60f590060c690a74f2b07ac80200163ca00080007b8c00854e43c4e80d80058f18002194624d6c002c784001698519204e96ee58f90f53a84000403010de4a34076f253494073f92a9000014c74064ef2dd6c002c7540010c7367c8276c39b384b8ce80602f2d618270354ca0047401361a01b1a51421400007b1c009cd5404a000026608a9a455240000014c54b00c00a6200002620944d22e82aa580600511000013e1209d26b61ca4d202743500001370466d35adb6cc20004c842b56d868276db183d092d868674d804d99b212db261000272c55a5b33646742960300278ea3925340d5301801344564a92d6d5301801392992a4b75b630e4bccb4d6d8c3197b212db6cc2347197b233a02514cb94d0000009e2a580c009e23b62ed6b69808009a252cad85c2765941642e33a061352ed35b604f9aae12d8c61cadf355c67453c6003c3c01dc1685cad069b050250b95a1a00004590100c1685cad1a14a30a001632a000ae15442e569a0000026c2000026102a580c00984080058c98002000013a813e85941285a0252c0180159d00001398112fa1650ce805400004f4152c6003c0c01995a61dc00004ec110ed0844ec001610c22747154b018013704b0a4b94d0296018014616500001348105ca8c8c000159d2a6a550030028434800084202adac5dbb2a8018014c59bac2e13b2a80180144595ac2e13b30aa006005258fac2e13a0352963001fc40332d70eb40000005112963001fbc027b1ac2276db012aa3584ce800270c225b603a82394e1854e87280058b980025148129a00002068084a0000266080256cda500100298d200020580ab0100b766b22080213810cd040119d36600fe1d6d8c170f07e113a06a0a8169ad982700010f81552c50a8232db6c18b92c50a8253a0c690a74e560e024005ec6a96429d3fac1f4c02f634853a79583e9804002c57c00109ea6aa03d8d54c853a7f583e88051b3d5498c9800029203d8d54c853a7f583e78054b3d740f63553214e9fd60f9a015564fd4b3d60789d03af928de505059720934054002c54400112a89e982cb914a92a580600524002c53c00100000531a1f25d00002c5340012a7b816b315d5372b599d03d8d52c853a7f583de805ec690a74f2b07bd0080058a480020a53f5ec6aa8429d3fac1eec025554a43c4e81b000b145000432cfcb4d06c453fbcf90cb66a53fbcf90ce8a2450d08a15448a3400004b854b030025c228914d0a92854122a92000014c54b00c00a6229048ba2aa5806005112399ed6a00400524563ce4f04eb6c187735adb6c1ac72ecd04e802d1d1268d6c6321afba48326b6cdb36de5eb7fd48072d99b36dd2917adff6654063a5850a78c0079900d2365a0d01d48d9686f8a03711b2d1a00004b4138a0c46cb4d94f0000288ab4a052365a9530000293480002520a808001461047c445904e80b3916412a62d52c018015455130d4e4590cd2c0180159d19a9c89278a76cdaa9a9c89a58a74048516412d554b00600551000b10f0004a0f8c336614dd601476001621a00083e30cd98537997071c06001621600083e30cd98537480838e814629e6bbac0089a0118218a79aeeb0062a608629e6bbac018e80a15cd77580e46808c105735dd60044d014e082b9aeeb00629f58105735dd600c742c1428c1a00004090152c300204808186c2380004a8694a28a5860040701242ac6361152f0c00930a9606004984a5818012304000080a0252c0c0091c0a8c714d847000091080001221000012104554b0c008060200002450212c73508a9786004b152c0c0096252c0c009708000014900008020252c0c0090c088e51c04eb69080012a131ce50c0612d9cd4b130024c26524a180c274a5818012211800043604a5818012d062428a341a9618010c810430a69adb011610c2812db0652c21850275b052ca3750a552c300211020000246080696d35a700002689301001361211b0c2c12da700002724c04004c84a46c30b04eb618fd8b049ad8c4f58fd8b0cb63651d63f62c33ad800c1c1849adb3626743070632db36ca2743070633b4a0a290308fc2246800012618470000930800001230432c23f09934540000484108e5847e152a02000524a010012e11d1862820f8473a00062ae24f8472db0215618afdc93e1063a008708fc26469b0421c23f0a935b60388410c20f8472cd808710410c20f8408e803e02fc2646b021caf80bf0a935b01c457c03f08e5b33594654457c03f0811d812930c57c03f0811d018342452061bca000008b8204a28d6cc00004a845a4294d35b36a0000498457c32812a22d00002220825be19419db6025be15c68a75b1989ef85d1c196c663aef85d1c29d301f0a68d6c0451be28126b60c57c6f8a0cb6c690100232254b7c6f8a14e8003286b3314a10368d6cc135b081849ad99865b61031966d98b064d8c47d1b8745403a30061d0de0573c0d6e0500000fda0178343e0500008350084cc34000044e80400020cc0202052634000044d80450b90a9415e68acc80011320132845f15ff525f018000a4cc800112e01000005084000014e100000a68347f4353f715b3000013881300007bd803af2afb9bb36000026f02057381e275b6c00009660200001eee008ceb15b6c00009620200001eea00e947acdd80758db03c4e80f7c546460000ace8a92a877cdd9b30190dcca04edb0d660d88b44ec0bb2e22d33ad800004f4104406f44227600066631099d00d7456008f157da04ec65800026424bca5141e4c94d8cb00004f1000013c400004e85f0300013a10000099820453c3212db719e00009a29900009b09aa57c53c3233b02be2922864a75b00891969a6d80c51448c8cb6c05dbc51448c94eb6d41d265a6b6d810b2a93232db184d64a40ae33a3e06000266098a08500007a5802c690a74e560e7b80139a2a7ccc0004c41194fda92f80c000524f9980009f08000014216461743e66000274237715b300000994080007a700e82bee6edb67c0c0004c857381880099086b542113a01af8ad01fa1df376d800002720d0bebe0274250594a684c80004f109a5864a094c80004d1696d2c3250ce046b4f3956675b04a72b4d6d98c86b2a650cb6d9b642d66b2a6514eb7ab049ed535b8cb00004d1608c3fb168952727c7e000283200b60000272c0e73fb1699d6c1bd6dd35b02d9fefa5a65b60739fefa5aa7632c00013e1e55149690a766560e65801078162da6c65800027420000274200002660be06000266092d214eccac1cc90020058b6a323000056742a370596139196000099087ba46859633bd2a0000278892dc174c2668c985d30a9a91a174c2a75b0016165849a36c150b0b2c25b6d9825dd9ad70b29d6c00b6e2c24d36c064b6e2c65b36c32cec96dc594e80e49469b9100023609450780a4b4d3722000464100000998272ebc10904a62086eaa5bc1090cecde825cb78236b54f429ee842363408eb6012de093a1533a600002b3a6d8229e3b21c0473b182294168ec9d121063a00de8de2432d80faade8de2453a6c50fd120934d8176f0fd121966d80cf787e8914e80e794369407d9e51a00004985f0600024c2050a9ed35b5648000488413b18a1e096e53c0000a4cd00009620969e3143c33ad816317f1e196c0fb3c62fe3c53a0b867b468319463847824d360754e3847865b04dd38e11e29d00ecd283450a0cc3f268243562800022302183747e4d148d6c62848589a6ead94a35e1c4096b6ca4000051113ed5e1c419db6000013a16226d5e1c429d6d8c3af0e20cb6c68af1d78710a76c02f1ee1642e1ce8609786712196c0695e19c48a75b02857190935b604d7e15c6465b6017bf0ae3253a18d389346b0155d9c9024d618b5bb3920cb6d980003d7805b0cb5bb39214e850e2868199387346859671c0935a84bc32ce3832d46937c3e00028882d70cb38e14e19c11471c039d61876659c70a580472c7c9471c039d270535fae81a3c143a02caed4c83661400010340440595da990d02141140b2bb552343940001ef8080003ca805c570c940e6e5472686a000027420000f74040001e4c02000026a08fe4a07372a04501407400001361015fc940e6e5418d7f250370dca851d000010040403ff8904b6c34e95bff890cec02b255fc48a7400001e88080003c380494311769a3600008f8200004b84303f88b84b600008e83a00004a840bdfc45c6760433dfcbebaff023a018d214e9cac1c2b0023e53f4d0012cbc83c4b58d214e9cac1c270020ce5e41e67397f723d4e80182694681280779ad3400000278823dc6825b680ed71ee3433b0a0d71ee3453a6c0ddaae126b1837b776ab8cb1b077dbbb55ca7581de50d00115807def048d0250000025c2151f7bc3268000004f1046a8fbde2966a90001030425586a9ee780e7050ac354f73c008e8c0547dd72e5268c0ddaa9eeb970e5b051b553dd72e1ce8023eef87991ac01b1f77c3d49adb008fbb3ddf079cb6c0d47dd9eef83ce7400003cd01380c3e569906834c30f95aa4340845a631e43472359408b4c63c868e4d990000990ce5400026425400003c501048b4c63c868116180000149186a91698c790d063adb302248b4c63eec68316cc10c91698c7d4916871d30005698c790d0226b6c0b7705698c790d062db18a3b82b4c63c86831d027c0d0383458a10e2868024421cd1a0a50a10e69a03532508e04b6cc346ab2508e0ce602dd64a70419d00048f4470650cd923d93f53ac050fa4824d6cd50487a1f490cb660e909e87d2453a007a16632452d810909eee32453ac06f2ed0d74ac1125bcb848d6f8d0001261607c1c72de5ca4d558000122160030c629e2e1cb00000a4be340004b160210c318a78b808eb31b1b186104a780aa0c598dba430c413b2f8124884163ac0b87b2e6a0474c62388d600f65cd408e98c47135b04ab81d964a011c5c420b16b607a381d964a011c5c420d1d821c8e0765928047171083c760817d8142ae0680007bf0080007f900a963001fe4022e0d0000f7a0152c18011d81d85bc14986918000f7601f155106004720490aad8d230001ee40200004b4152c0c009682a8830023702000024703b347c06000288aa0000469010002f7c800594f915f418000a481395f26e80193656b602001fac0229c29928276c808007e9008e1c50ca19d83dd29c58d214e9ff2b0a2307ba728b1a429d3fe5614454b03002420be030001445574e516354b214e9ffac2420812ac2927ea0f74a716354b214e9ffeb0a4c1ee9ca2c6a96429d3ffd6149000025c2f8296318014952c0300292e9ca2c690a74fe5612e1052c0300298a8af481e275b37ce516354b214e9ffac254274e51635e429d3fd584a84488b87896db30ab0a22e1e6740150b8227895002002923abae089e674006a2144f32d981f19d44289ea748c00079d00aa20c008d8265c9c51a6c000089a0222c690a74f2b07d50094e29a36c09a0a7352441b1634853a79583e8804720a70271b00e410a2133a000b8a340094fb57024d0025b29f6ae0ca9600c00aceaa20c008b0a4bab678c94ecd1bc4003e2804822aad8d6190e7032aad8da94cc818e8022ea4a278c94a9752513c64a74030a186848a000044204e3594450000f72010000127043cc714d00001321000013e17c0c0004f840003db80400004941052c73589900009d0ce0003da8074aa68000278d2cb28e0270c9d3000015927a30651c0ccc80004c842ca2be3819d00003d780409f4e69a138000f5a0109595f9c096138000f56010a595f9c09d00007a900800012c417e1cd34c840007a700a02001e9c02297f1c096270001e94020c97cbf8e0ceb6000ca34d8047040da6b36c0933040612db6d813a7cc1018ce8030a86b60265ea42246b6c04cc4bd484c9adb02524b897a90a96cd151e0a2a25d4011cec0051512de500408ec0051512e6010408eb60653c25d4011cb60398c53c25d401023a14b0600442042158d214e9cac1c76008025da1a0a554418011f0545542e28d00000126152c0c00930aa20c008e82000048c18f4b9a680480800910ab391fab8129810012c653c0000a4cacf1fab833a024040049191b70ae0ca64f1b70ae14e8151060044c141e5cd1a00a5830022209b4f5c0934006d7b4f5c1951af69eb833a05441801161804b9a34022760ae049a008d97b057065a012797b0570a604a2b60dc039d317c502ec2a1a00008882f8600023a0816e6b0e8d0000478400011b04940a3344224d00004685f0c00046418c9f0f00013c40a18cd10996db8c9f0f000134400004d10d519e18cd10a99c10d7054239d6c0a3143909935b605a8e314390a9600c1c30c50e011ceb04b587435827ed211234d8438df3c0934d99392c6f9e0cb4d98e79637cf0a766309450df78073a10b61d0d02e04590891ac1261ff6ea8239355604901ff6ea82045480000a4ca98000149609a6807fdbaa0811d6041380ffb7541062db6c1aa2504e03fedd50428ca09c07fdbbf50871dd8552c6003f604981ab0a788007e408a983400020902a5860041204f1000fb81261a194000bc7a0011c680128d8a69a00b39a28096b680400402048b96734503348000137067000026e0800009b82da010010f0448a34dd315b4020021a09165ca3611c0002420b68840042c1210b94d540000970b68040042411e1176a9308e00012a16d10800838238e10b84eead98d639917096ca708f80005116cca49c7322e33b24e3fec8b94eb63b59645c65b1127b59645ca75b8040041847d4bb46b315068a6b664eeb1a6b5b324f58d027664065ac6833a788007f0934941ac0003e8587a4a1ae30001ec26320fed2091adb0a60c63fb48a4d6db0de5eedc85a008b4094f2f76e42d00c76da963001f23064a797bb721aae0a3bd828b81a0641460d2853c28000082e0230d68a0002230204a8c51ad14000442041c5a8c534d40003f101e500004520455519ad8d5001002942a08000511566d54604eca2973001f6809816d5460ceb6c2a354c9204b6c1400400a4936354c920ceb60054c862832d800baa6431429d6c005448c84b6cd616575448c8cd755aa664a7580ca24c9a6b0c55c4b204b4a800022208a55c4b20ced8cc19571279214ec00cb0bf3233a02ca50d0c3643cad1adb050f2b4d6d98d54b069412db66db664b4b069433a078aacb94340a2800011d05991768d00000918252878061645c64d000009083a8000026c202a0c2c8b94b40000264204abb67cb94ec0055f63625c39d00176c79e5ca582801002723a1d7d8f7970e7400d9f2618c9ac30b176cf930ca586c502ed9f26194e800d7cb848d01890235f2e32680cb1046be5ca5b3185a2a208df970e74182f97090d181602f97091a00466817cb8c9a18c0c4d02f97296605e2681f970e74634853a72b073202a7a834056e53f43428a1b94fd1a000012304a50f04b90f126800004841d40000136101725c87996db7a000014442ccab92e43d4ec00000a484aba4df41e73ad802e4a15c3d4b6d9400801391d0eba40ae0f39d0000096201214ccf326b6db0b17242999ea5b6db140b9214ccf53ad81507a87891adb02d8e0f50f326b6c614e383d43d4b6d984d121c1ea1ea740606a8a060d01f83143580d683346812830da18126b62601002788e8cc36860cb66a60100268935661b430a76c155e2e426ae0b023ad8086dfc18c9a6d8041786dfc194b6c0740bc36fe0ca745143c2e506800020608ed2ed0d64410020208ee1b4b848d66d85cb61b4b8c9ad92800010a1025b61b4b94a98b662a5341345c39d002a53412432e02328d9a8696c53ac0014d05d7970e5b01897e534174e039d01306d068022d2618486806536930c64686c2c869b498652686c05049344c61cb66de8a4514124d131808ec41c590926898c04752c4801d9a0099a02a9e99112034fc0509a0ae7a645481a0001e7a00896120079e802b5486ef9910441a2584801e76008000ec700545585000baa20012205920551ed521bbe644310d000079c802962400ec50052c0900452052a5b03c011481000044c162005d4f000a58120088f00a5812008c700be6344b09003cdc010001d860080002220800022702a58300227020017534002000088d00800023140239a000079a802962400ec10052c090044a052a5b03c011281000047858801752c002960480222c02960480230c027a457c03000159d4b024011820152c018015455000046080415e936503dd678c827e018000ae268ac1563842261560829099d03dd679ba13308000f2900482594801e52009cb5b604b06740000eb3005c552c18011704002e9e8007d0512e50d0962400eb10052c090045414a96c0f00454162005d3b000a5812008f60265ca340962080089822a9729a1192598480278c64952d98780278a64c0d00444127b08bb5a00000268a960300268c410011e1167842e13b4c981a008d09419610b8ce844100116128f1769ac09930340112117511e2e12c34993034011c4b3a23c5c676684f7c278b94ec9d2327c3f00015f8118e04e782785411ce80001e2200a589003a7401f8562005d27000a5812008ce02540250d12c2400f0f00400008f408005d250008000113a0122c20212340000f0d0052c4801d3200942800023b02c400ba460014b0240118c04c56c58404a4d0f80c00051859451400011320103176508021cbe018000acebe8300014211400400a182aabcc62eca1004047751e380014c40000014c55e6317650802063b124b29003c1401d1543318bb28401031d810331823d94200828e8d40f63176549702022d00000a2206d0c5d9525c0818ed800001350580000298bc34317659d57020a3a00c62ecb78ae040c5b124b29003fc8058a96c6c590ceaa04a23469875498ce80002920000014c4528d30ee82a296684225b04c02004c84b29668426746c04b38844b6c68ec32ce2133437659c42a747c0c0004f879401929a118000fce015494948632d6124b29003f2806324a96c61e00a6319254b630f005248d041864274249652007e300b153534642524b29003f0805b29353464274c492ca400fbe010a9b963212c492ca400fba01329372c6427588c0007db00b151f9969ad892594801f6402c5d7cfd9096cd03dcef9fb23308000faa01209652007d5009cf3d60490129d0962400e5f0064519728684408011704552e51a1cb10200454129f68b849ad8a92a72808013a127633ed17196c94f000029329e00005314c02004d84969e33ed1729d04e50100264258c916d17296307d386495a0b873adb2728080134491961da2e52db0c6438658da0b873a3600f7cd171934d80b839ef9a2e52d8629073df345ca740204bb4340258bde8991adb3510d632c2ef44e4d6db2324a96cc3c013444419632c2ef44116db66c5538658cb0bbd10c746c02fe3585de882269b608ebf8d6177a218b6d989810ebf8d6177a228e9228001730400390a4b9434026162ed1a00003d38052c4801c660092800022a092c090046a054c58bb4d00001e9402962400e3100400004f152c06004f1000044c125812008cc09962c5c25ab2962c5c662ca589045ca74000079f0084b0240116816381ae126b09c00079d00ea2b961c0d7196138000f360100000a23a3e6587035ca700a619c380ee1ceb018124381ae52db605798290e0359604740786808a2aa91468000012e152c0c009709548a682a4aa5806005086404004a849d9ea4d4a7800014994f0000298ca6a5e060053198100126125a73d4813a0aa9601801444b6c34812dd2329f04005243b3db0d20ceb07302002488ad7bf4812db2500004a6404004a4b4defd20ce9b000a73469b08d9e0ce0c9a36c6aa91b67833852db34000014461c36de138039d800e686d8bc0a05e28eb3602c34f0c5e0502f0c5b12ed3c3178140bc51d0962400efe01023c342589003be804170578d12c2400fbc04a580c009d0d28005c85000a428cd544d2ca400fb40454c06004d851da455263260000a489a594801f5808a980c00990a9b48ba02a60300278b11d26b4d8829d1a404d15380c00a48200bded6e84aa2816b6a9a000009e2f818000998205b0e6dd4d1000013105a0a71c2d13397c0c0004f8414459dad13a350485b74d0f8180009a20a5425a25b3260200272c7279509699d014bdad126b6199d2f6b4cb199871b9d2f6b54e805ff6e9a016c73f035996805e9c73f035a9c194e387c05639dd439430a54a2a6800009a2119600009d0c64a5e0c009d0a32c000130811d4e51d4e4000004d854b01801361000009f829c9e51dd02552c06004c8440651d34232c00013c63252f06004f11230c1112d1b4c04004d11f278c3044ced3010013924e0c21822a7494119600009a8255263542264d000013c4049498d508a94d10d46580002620a0c5246a81139db27252f06004e585418a48ff502208e86a48d5088935b1194d783002688a97c6a844cb6346535e0c009c9497c6a844ceb60037d5089935b00f86faa1152db6c111df1fea044e74084e23844c9a054548c9c4708a95254b00c00a494919388e1153a3602c0c90bc702272d862806485e381139d009469468022d1a53412c2400f7054b00c00a63a86b0d6b4289652007a822a8018014452cad60d09aa006005259356b068ce854079ac3f689525f018000a48143587ed13a0071727ed32d8019c5c9fb54e808a2c35a680b08b0d0968362965845868cc9e77c59e9ea745ff3f40d29050abfe7e834000084e02a5860042701141f7f1e64340000e0e013428005c11000b20a512e43d7c3ce4680001c1402000024b02a5818012581000b81e001000024b808e692c4801c0c02a58060050c1314d15e8446000159d0000052c152c018015c7502a17653600005640519d776ed8d8d826e09a586004190135a86661d94d8000159d0011086113b6c4c0800968235961443099d6c090c401844ec0139200c2674844c000298ea6500c95b6e1430000a220d5ed232ddb6060690c84eb60c0000908240dd32d6db6096d8e9909d844c000288aa0954b00c00a1089c1654a708f800052653c0000a4894f0000298ca6a5e060053112a5416dd06c46c70b6b621e1c1613adb023d0b6b0d89abbd0b09d00005be500084094692c4801cc80c8a18129bab6e59804009b826295859c0212a22d800002943b300801350400002820b662ce0119db628800014917b30c19c0253ad95980400988262c59c0232c00002926cd800009f0b0cce58b3804a74d9b612c30670094b66d99aac613800873ada60100264250439c0232db666d7330439c0253a6c31ec8601196d830ce67b21804a75b6528ab58b82126800009b0b63516b58b8232f5b000005110afad62e094edb36c44bcc1582e10e759b00d6b15041296d9800009cb735ed62a08253adb081d62e08c9adb6d8a988758b8252db6db29310eb1704a740000b7720011a2a340137351d34036b98444b5552c0180154500800862464bae61133b442002088765d77ec454ed10800848ab2ebeea22a74000386040005bad0008874941a052d9a4121a4b12007782a2885b34824680003b4100016e9c0034a3d96cd219340d40ef65b348a5b3035519eecbce5e008ecc080e7bb2f3978063ad98163bb2f33151cb6c1267645e662a39d003b2d95c4549ad860c71d9791932208b61851c765e464c8823a0016c9e64646b61b09692d93cc949acd9b0d61125e5e64396d86cda278295b4c9c2b254803c71b3089e78cada64e1592a40010ee980a0e03748151c051530340003f38040003d140152c6003d1401260d15050001d9a00b1002dc28004481558154f0d0000114c054b0600453010001d9600b1002dc18004000110e010000454805e34000008a700a960300262088a334054a980c009f0b2ab5d154952c030029254c06004e84000028434d745d00a980c009b0b0fba6b458a08ed4f7404e0733dd033a00a980c009a380dd3518302e809d01452428c2a6aa04c04004cc1658d1261d5263260000a4813010013104000028434a24c3ba04c04004f854f242112d800008e40800009d0bd889cf2421331b81139f9856153a029bd8844b42a237737b1099a0ea6f62153cbe5d013b19600009b0b28010e1d3556c8cf00004c848ca4430895263260000a4b646780002789494886113ad919e00009a2436910c265b6c00002728820022502354e6d221854eb624080088c091e3218449aab61268c86132a4b62408008f82219e196171873adb3088a48cb0b8c396336c4a9cf0cb0b8c39da5011179bc624d000013618cb00004d840086f378ccb719180002b3a351012c379bc6a77a1f00c000551122505b985c31cec3082282dfe62e1811a08a125c31ce8000da6f1993756cc26a106d378d4b40000288b6071041682e18e76cc289a105a0b8639d6cc57485a0b86396db0c3a2ba42d05c3023a0000e7900588016cc40025c15e150d000004550148a30a8d3612010024e088aab5d874d36354804009282000027c3412e2112a222963001f9c02d000009183112825c4266963001f940202505a90c2a74a8000004b84666ae2132d9420000a488eaccd79c008e74d8799a9862152db604d1a66cfe060408e9b05057108934d81d7f05710996d8297f0571099d36031ad8628938e29a4ad80000262086c639ad9b4a8819711c04ecc7c030001590f291bd1a3560811d80d23421235a1ce9b0a8ac36b84cb36dd100004f10885ab0dae153adb019d61aaab0a96d8c28eb0d555854e9b09bf5835608e4d6d81db7eb06ac11cb6d828dbf5835608e74188016bf400230af0d00971a038b734000008e82a5806005084946d52c018015955e2001ecc0241030b9c04003d88045332d2df8000f5e017a973001ebc0223acadd0a84a16b0aa923e0300014c42db930ee8304b5875822cb4844e8040d8756f5253b099d0114c8a680a0be64096f5e2001e740241ca0be6419d8e505f6728a74c578a90af1000f320114c08b686800022209f0c00047417c14bc60047417c300011381808007970087056c04b191a00008f0800011b054b060046c1000044a05e2001e5402308c5d80561c9a00008d09f0c00046417c14bc60046417c30001118180800793008c7f08c5d8056062d56300008b08dc41001170493187f08c5d80560a33a464f87e0002b3286000224236c9c08c3f8462ec02b0719528000159d1b638c3853033a36c9186f8298299430001191b6528c304678039d36f1000f0e0118f1434dc04003c280463c51a3629c31e69a36c9c9431e04b46d8e79431e0ced8c19650c7853ace02001fd808a9a4a1ac0000890bc4003f9011822a9048d6c0003f701185f045521935b64e0003f501115b7c11548a5b64e0003f301652b6f822a914ebe0003f1017a973001f8808f29434e02001f7808a794a34dbe32001f680929b72b4d54dc04003eb011cb6a504a9000014995300002926df19000fa4049b256a504e9b63063b52865aa8db28e5063b528a76220c108cd0501ced91b3c61d29453a24516d0345828a9145b41a000081202a5860040901203d8a2c6434142988016a6c003d0a5307b1458c8d00000486054b03002430262005a99000800012d813ec1ec51652680a5806005084940db07628b0e5a5500300298aaad31b60ec5160235400c00a22cf98db07628b031aa0060052706636c1d8a2c0c74012845034c3ad01400800a62acac26842268010014455184d084cd353342133a2a6e01001098122f581b50898000524dc420021102425b580c2743638448184b8840041a0454b611207fa9d55b0240b006112a4ca780001496c0a02c01844eb600049006132d80354609200c2a741880169dc00233651a6c52836534db09804009b0eaab046dadb1a98040099080000511a2810d84edb619b773410d8ce9b6141043612db609a181043633a00b8e70e9aa802f8e6112a486bbe3984ceb603fc6d3984cb6c0a3c6d3984ce818801697c002634a340128d29a017686b5a6e010010448b96d0684ec72dafc68ce89a4a0d0047a4a1ac005fe9048d0636a895db71b40e4d6c31aaafc95db71b40116c368000014469df2576dc6d00c76001d1352bb6e3680a3acc3111d052bb6e368062c630dfa0a576dc6d014744c0d2e1418340000e0e0162005a3f000f8a00010a8152c3428a000382805880168f400200008e820001098158d6c0a5539629ad86a000009b0b572cd511000012e1d0f12d65809950825ac7018ce80056285025b00c8cd62850675b01d1f2d35b0196b45c825b1852d68b904e98170c94698c47632d35b6c0a51f63212db1b1bb431f63233a0000107050d286b0120d28d60a591c35a6b6c1aa9c6383425b63400000a22e38c7068cec008e33db8d29d0362546dab1a32db1dc21b62df3439d603276586849ac0852cf09202b0116c4a28a59e124056063a58a1c2d8342008010904dc48a1acc1b2271268d67ca0e47392049a0a89418e39c9065b28100014928008014c47d6638e72429d6c18788e39dfa452d831411c73bf48a75b00471ce28194b18c48b8c31c501873a30e31df2419359811c318ef9214b307490c63be4853a01c64a0d02ea65a1ad80fea64246805dfd4c8c9adb602e9577f53252db601b98abfea321ce810a1e0d283545000021e083b8d68692800021a081fdc6848d6e440004b12408010b047f1bfb8d1935b9100012449020042411e31bfb8d296db000012900004684482a21bf70d0e75b03edb634646b60aab7db6c6949ad8c925bfbd8d0e5bd66d948a496fef63404763228a32dfdec6818e807edc238921582886b2208010211d3d27edc23892158488d6d8c42f49fb708e248561226b6d985bf0f97d384c448d8058b6d8d8a92787cbe9c262246c03474011c4909c60220d66247a823892138c14435b04b749ea08e2484e30911adb18ac4c74ba8131122e601a26b6cd814131d2ea04c448b98078b6db6db683f28263a5d4098891730008754b3001d0c030c0a780dc4154e3001d04022bc0d0000fbc054b1800fbc054e3001cfc023c1a0a5830022b02b0a30d0114a883002290210aa98d0000025c2a5818012e12a20c0089c0800012f06668a5818012a17c06000288aaa58c007ce020001cdc0225000044a0563c8a930be0a58c6005254b00c00a480007ca0252cc007350094b00c00a62a5830022302a25fc9ba000012210000f8c04a59800e6601652c0300288a960c008840c091676a9606004b152c6003e1013019449c13a0000011d041531ea55d508c4e81510600464144e28d6c06c4e29ad894129a735aa58c007aa020001c94022a00008982f12a69c09a58c007a602012a68450663c2254c188cce8db02c5b2ce04b60a5830022c255b659c19d36a58c00796020001c6c0200002242b06451a6c0003c90129660038c80452c18011c544db41d48549a00a88300228cbb5a0d4011ca34576b41a8020474061510a61ad844100110811e9451ad84410011f0445694534540003fa040000474112bc534a6a92f80c0005240003f604000046c100000531a0a694dd00003f204c099d1c096d9a10001f70301000fb810b299d1c19d0026b4dc4b4025194d69b9987b29ad3753ad8371a5cd35b1286a8d5c09680007ac082af12aa357067d20404aa8d3c70a65546be6ea74023b67357065cf6ce6ae14eb6003286b60e9181b46b6c24606d35b66a89c8a303096d9ca780001491273a28c0c675b615f0c60632db0653df0c60653ac0f31a86b6021b1e8d6c4ac201708623326b67c0c0004f160f2f970862352de800004d1600efac218031cecdb34c3960ae1aa5d5810891d6c0059aafa901083135b02c582cd57d4808428b66146b059aafa9010851d538c0072202781a0f0a60d04010020d0230aaf0d05150040082c0800022102d88a34000024608000712034a000041205e10b134d000009083a800070e02000026c2000040e042f0e204b4a59800e140400004c8412af0e20cec012af08ea453a0c0bc24a70cb05002004e4749d78494e29d0043681849a18335e1b40c65b36d854dd786d0329d66189ab0a68d6619c758a049a540000206088e3ac5065b3a040005240b8bc71d62853ad831c75bb38a5b6d855086196edcf008e9800072c08000106159e4a1a01abf2d1a30000e3816000043116d7c824d194b3001c502c0bdb5f2196229d7b6be453a030a8344500d5484486b000023c218426aa42646b4500011a10454c26aa42a4d6da800022c201c11fe1a9ef55c1122da280008909a111c11fc2a7728702058ecc1908e08eb2153b943810347598c5c11fc2a33728702058b6db3084a3823f85467a0e040b1d006a50deab820c4358261a9437aae08311ac62d035286f55c10a26b6c66a8c19a06a50deab821c5b6db1b5630cd035286f55c1123adb00cd02389437aae08916db60bcc33404c4a2e512d081a3a0ab01a70a381a0000f2810e0d6ca288b0d6c0000898317c80078408b1a3a0500026c2650288a680e9940009908241744d74ca0004f11b05168809d008c0c0968819cdb6e020812d1053a00133d69ac046c298bca32d80a58531794675b2d650d6c2fd651ad98f4eb69ad56db64dc74ab04b94f0000292db6c949e3a558675b31c61caac32db6d8873c61a206742781a030680258681850c68018ae6aa4a3a5113b8af9240005262f9cba00029200000a626f92400051842923ee6e99b1180f5358c0a41d404eb63025a26b630c72a202740035a5ad8c298cd2904e92833df253400004f17ca40004f1067ff96bd738000134586a52fee413b06a507d7219d0cdbf2d35b6c312c6880c25b6c33a58d10184e98289251a6002284824d6db60c8c1142432db4d8e6cf1822848a707a9eb0904e9be00ae4c0154a6b5d00680030dd00152f00186e80080019c8800a14f35ab201ac6e000e0d004340552f00186d8008ec02b1402ad05657b4ab901ac6a97e00382c0152cc00705802000c3640054b3001c39002a59800e618015308c1595ed2a310358dc001c12008000e09005b8154bc0061ae002000386e004000730400a2ec2305657b4a9c41ac6a97e00381c0152cc00703802000106a0100061aa002a59800e1a80152cc0072fc00ad75b09836bfa0a2c43418d0c002470270aa59800e198010001c33002002a468004c89aeb61306d7f414788d0e51920c0024502a91800e18801f159f34000004e858d060013a11920c0024302a91800e17801000013d05fd8ac6830009b0c1ee8a963cc00acba014000acc22e7a963cc00acea966003bf80400077f00b20018668008000120812568a5f66cc84d6354bf001df402c6e000efa016c0030cb00163430009782c680c002b8c0a5ac3c13a6354bf001dec02d8006192002c6860012d0465ac67519dba307a97e60049280432deed9d4a6966003bb80400077700b20018628008000129044b782c274064830009382c6aa5e003ba805e68a6be250001445d183d4b3cc00a22a80eeb669af894000525d183d4b3cc00a4800005261173d4b3cc00a481475b34dd6a031a1800484142ce68096d80000511322a5f800eda016da56c59cd033b09b167d570a7599a966003b480400076900800009308c8b3c35832cdb15916786b0a7401920c00258aa460038260073914d002341726a9a0b93741614640030ad0014c148d28d7c540004c85d183d4b7980132125000024902c6a97e003ae8058dc001d7402185713ed0d0935f1500013c5d183d4b798013c400004f1845cf52de6004f1000024702c6a97e003ad8058dc001d6c02000013081329f6868ca0f7454b1e600565d00a0005661173d4b1e600567400004fc1000024680a96600392200400072440089653ed0d29c76000eae017460f52fcc009030081453fa1e6873ae9599152fc00755008000120201254f34f8d193756000026c2cc8a97e003a9804000097e025b4f34f8d29740280015968000090a020001c890020a69ed3e3439a4b32410004ac11214d3da3cf340475b600004a416354bf001d34021192f69f1a1ca72db1ea5f800e96010ba325ed3e34047495b10f2c13e34a4d373800013c589ad3d613e34396e70000268bd2a4d3d613e340475f19ea0009c8527f7612ea80475b6125b05bea5269b4820009309ed3b097541cb6014deda7612ea8047418d52fc0073b00b1b80039d80415118c24d0063553f001ce4023b2aa2318cb1aa9f800e6e0152caa88c633b07ba2a5f98012305d050002460c22e7a97e60048c13141c6be2a00026c2e8c1ea5bcc009b0b2c1ee9297e6004841749400090823acd14d7c540004c85d183d4b7980132100001321845cf52de6004c860f7494bf30025c2e9280012e12ad9a6b6debe6a000278ba337a96f300278aa52cb69a0276dbe6a000268ba337a96f300268965263340cc28e92a7e6004884f9a80009cba337a96f30027264d93404eb707ba2a5f98012c4c8a97e003948058e80e69a6b6e1173d4bf300248c16e929fe60049114e19a025b707ba2a5f980129322a5f800e4a0164d920cd013ad990c001c8c0308b9ea5f980123c0473a251add2990c001c840308b9ea5f98012340460545a6be2500014c400004d8750c6088825b6f5f428000a222ac31822219db6fa14000525417e3044453a0011c67510cb12171c675114eb6d89c5768824d6db66424e2bb4432d1b6d987679c57688a76db6650659c11114ebe3400048605d183d4bf3002430230a0e0a45b46be3400048205d183d4bf300241020000482061173d4bf30024102017292c24d94f0000288aa4b4b08b9ea5f98012f047460f52fcc009540ac5788d7292c6529ba1a8001497405000292e80a0005317ba303c000a62000014617460f52fcc009682422e7a97e6004a605d014000a482453c6b949653adb7460f52fcc009582326a1057292ca5b708b9ea5f98012904a8c9ee5f9801290415c209a0675b845cf52cf300288b1f1a00024d02845cf52cf3002860c0c6fda04b708b9ea59e600525f1a00024a083a637ed0675b7c4a000288ab08b9ea5f98012304047f9a04b6f746078001497405000292e8c1ea5f980121040cf1fe6833adeac00002450283dd152cf30028c2f51feede196b60000144581b63fddbc53b00000a49808561beebc073adb0236e376f14b6c0486d8dd780e7407460f52fcc009582233cf425d9e33cf4675b1c51f36946ba5600001250499f6b4d000013617405000298ea0a39d6825b6daea0a0005111b618e75a19d8a3b31ceb453adb6c62d47281b432db6c65147281b433ad989e5056824d6d9b6d192ca0ad0cb36db6f65679650568a75f9ca2823407327c5798010983e2bcc0084b1aa8f800e5405513001ca80b22a5f800e5404a89800e0680186f70258c8d78563b000726023202386120d73d4bcc008340b9ec6a97f801068163d4bf001c88090a3ee0470ca4379400020b02c69800416058ec001c78090f93dc04e30111b28000254309600012a173d4bcc008240b9ec6a97f801048163d4bf001c68093e7c9ee02718189a031a06001445552cc00700c008000e01801000659a0020af9f27b809c60a2ca01800525543001c010024ed2be7c9ee0271838d2780001450400c800602a003a4af9f27b848c0c5adb73d4bcc008040800040204200af9f27080c045b6dcf52f30021e0800043c100115d0302b0e75b63d4bf001c08092dd168d031a0c0026c2caa59800ef700400077b802000cb0400446d91049a0064c18004c85533001dea0093171b64432c9830009e2a99800ef300770a2e36c88a76db6d9000c01c0074d0302b1b6440e76db6c6118158db06340474019000c00c007531b61458c9ad81533001d3028677f0a2c65b6054cc007440a99dfc28b19d6db0811b60c096526b6db01f1b60c0ac396f59564815f1b60c0ac047618d4affc7b06056063b331e8af8413a61815828eb1d80038a04983598f52fc0070c08d986804552cc0076c8020c680481000970aa46003b5c01267229a01204002542a91800ed50049741726a9883409417204ec68c800679c00800012211282ac34676c51941064e694e8d9a9660039410001ca0b20019e300220fc1e40966db64db207902740640033be004948b28d0000012c407e16d34c31533001c76009353fc2c25b6c012064ff0b19d6d854045b46b6cc42804b0935b6d82d462804b196db6db6cfae08262ad742a311162e60050ed102800339e004a59800eb9005af01a0003a78054bc006734008000e2d004b035081400074d008003396004a59800eb500560d0582800038a4011c3408880022480b215bb1a021444400111c0400004ae07668000027e0aaca62800040c805b000ce18010000445013979153d040000292000014217405000292000014104000205c02d800670400800022180a85e45d000004ec17ca000102a0116d166b4f7320a58ee0052857048008130091db45813b3133b4832c19d000004d416c000203c02216dad6400336e005a5d2cb413a00ba5908b19c81ba5908b29d0e80a000531d4000201c021866ad7505000288e8fce863509851200200c02ea0a000524e4a78916a53a0d6e4800801008671bd4252b074007e71bd4676017c1256f529d651140765629a00002642000027c2e81400099081a7ab35adb4c80004f19880009d08ad34a7ab02730d2826ab06709900009c8b2bb8d60ceb064eacd35b661da79eb025b6cc534f3d604e8049559a6b615f96b025b6d82f5efef9a529d005441c528c8d0045441c528c9a00a7910714a52d575000083e02d800662400800022c27129e443105073aa000107404253c8856505008ed84a7910a470a011e8050002b3a000106404053c88421e5008ec6c164a791094dbca031d00b0d0385060afb8d18a00000914080000902037347405000288951283c8ad81d414000a482613e4dd6c03dbb3d6b600c7d9e84eb600002642a838ed0b6b6000027880000525d014000a4850ed0b6eb6c1a418584b6cc0c34830b19d33294af14d6dea0f8fd79adeb00000a22131fef0276d82e62ec37833a090bb7812d858c2ede0ceb306e8c2da6b6c12d18584b361355a30b09d728a8c51a2440004a847d4629ad49100012612d7466b5b6d49c400051114b2cb8c60cd2710001492ca0c78c614eb0000248b6c3943b63065b6d85c7e50ed8c29d062d19a340c25c6049af56c29bb0971832c0000288b6d1e2ec25c614edb13a2ea6ebe8280475b6364384b8c296db036c59184be82804740a6451a4a0757664d3400004f13a050002788597b64096b6d3200013443a5965ed906730b2831f6c853ac5079640935b6d825079641966c363ca0f2c853a000d4ad0680540c007098024a786365190d1140028cf18d28391a01503001c1e00800012e18928cf18d28044d054958d72fc0071408f5b24a33c634a03160e7b1aa587e0053173d8d52c3f00292f2001c3023985b24a33c634a051d060e5b24a33caeb4a0516c28b64946795d6940a3a01d92519e76da5028b6c003232004016c928cf3b6d281c74022146684634a0111a010628cd08c694062682ac959000c8980100c3146684634a0516e7b1aa587e005240000298b60019110020b19a1a2ef2f9f0c02c740ab600190f0020334345cce5f3e18058b6330a1a334345cce5f3e18068eaa325635cbf001d4248334345de5ee3e18058b73d8d52c3f0029329b9ec6a979f801491b9ec6a961f8014c5e400398459f19a1a2ef2f71f0c03474d502eb4345de5ee3e18068b66d857e5d6868bbcbdc7c300f1d6c60b46687bba8fdc7c300b16c61446687bba8fdc7c300b1d00c06814e3001d9c024981a642870690200085c08db86810b020008540971a000012f0431400021302d80063d40088a98a6800004b41000004c4100008440b60018f3003a91da66a9c6003ad80754aea60276000009d08257533f19d601a976d25096d9b34493bb6928cc9c756d2529d6c03a98cca32db1404001391586ecc1e92839d00000950813a6ad34150075d3509538c00749008000052426eba6a33adb188dd4c275196d8f478ba984ea53987b551a418e9ffa0051f700112624ce609a839d187d1628d14a012459a6aa014e3001cf402000026c289245812a20000524fa24000524624f268a1cc9839d0c692f4a1cc980459bd000083087e497a50e64c063b6006be497a50e20777071d630000862118a19c5cc1c9a602276314338b98045b1b624b6314338b9be14740e0d022450d3940108934680538c0072700800012a107c248126b182a1bdcf8490658c00000292a48c000910bb773e12429d6c1da49f09214b345169a4bc248073b4d25e117e06063a010424bf091a004b092fc64d56116354b33c00a224a04e8e58497e5294f000029329c22c6a97e78014994f00002988126b0c50493e0e75b6013f8ca0927c1cb604d7c650493e011d00830460926c30116c02458608c124d86063a14b3001c2c02a4caafc6640682966003848053d39afc6390358d30008120248294bc006274008000e0e0125dbd39afc60c41a30a320600101c0475a976f4e6bf18510d000044205cf600044204640c0020280956a976f4e6bf18711baf291400047c151475096a976f4e6bf18913400004d18cb00004e863273f60004e849200023a0c6580002660879412c52dbe64af181629c800009b0b9e300026c24500011b0400004c4126ba0258a5b7cc95e302c7495cf180013212280008c8250431e049b19600009e31939fb00027892400045c12c60863c196e62000268b44b3c60863c298d26c800898317cd900113049880009c908a61a5a453a0da966003b3010001d980a96429d3d60c4480111be7812681b2a66003b10127131be7832d9aa66003af0153131be7833b1800045862e7f00022c22daa9e049aa92400044847596d54f0654973c30002924900011c4b3cb6aa7853a490001144b2835aa78528cf0001191f4e282b55e01ce8c8180040a0570d0c0001018152d8ad38d0cc6980040204c68600126163430009482c52c53435400010f04000048840000938252cb3580000524c69800434131a18004b1634300092826394b013acdb0a92aa6a12cdb6296554d4274331a60010704c6860012e1621a51acd58d0c00254203f0d69ac1cc20004d164c30009308cc7fe1a12c1cc20004e5930c002442531ff8684e801c3cbcd093402567979a32c0e5acf2f34a7430211651a0c08216d35b6c14e1041612d804dbe1041633ae7e00043c1f14a59800ef8101928341d0c0008682540c00774092126ba6464341d0c0008582540c0076c0a7728d0ca04538f729a000004c85cf180013210000027c23e7bb5cf06000567409796e09da73f0002060b8cbca73c33cfc0008082a5e49c619d0044ed69a0000010a161e44da0953f226d0ce8028a569a00dc8a509683a4fb914a33211772294a7414e3001c1029e941a01f3deb434073deb46c65800027c3ca0514f33deb4d8cb00004e8400004e844a0000026608c63de84b4000014c551132c63de8ce0657c31ef4a760963436fa53a0c119fbfd196dc678000272c0471c67eff4a7586074f7a126b6d8318674f7a32db6c28c33a7bd19d001e5e50935b0108f2f28cb603e1c1032d72839d388154bc00605c00c680a75061120343880076f008e038ea0c2a40d0e2001db4024c0b0bb0c550420441a220a0003b5805382b0e1a000022780b1a300089e020003b480400008ca0271a0c68300098408428000231808000e83004668f80c000511554a64c18004fc19820023080c8acc46f9af80c000524000029200000a30b1a060014613260c0027a0cc100117c04000028e0d311be6e8256340c00284264c18004ec13068be025a1402000a62561ad0d17c0cd1e50d17c14ce9e1a2f829d1f018000a63a818d060013304df15a3e83000144411cdef9bf418000a4862777c04eb60380e3b5ad13040046e0575c56827609d5f15a19d00c9830009e39105d012d01fb1441740ce2d6882e829d31448a061624694d00001310632c00013104000009b82000004c2048d2be018000ace800004d41350241add0158e8d09db601c8dd1a3319180002b3a352009004b09d0f8060002a89233a1012c676010539f0404b29bc6409633a00bf0d69a6c01f86b5b65010004e44a3bf0d09d0009c6b4d54046271ad5263260000a480a49d32734674084ce9939a52db60211c93a6073439d00ca2a6849a2a07d9e5153465497c060002920a59e51534674051679454d2958a714156873a0e296650d0000022a083328d360a5650e66d34d9a800001361bf8e6612a22342225fc7331997f1407329d000bcf1ccc651d979f3989839d014114cc24d301f7f0453319604b4ff8229994e8c68c0022e0b8a1dd4369432230008a823e7751a00004985f0600024c2191180044c125d77d34920001221151391ba37129a00012c494f000029225678dd1b99d02465a23732e4f19688dd4e8644600112123977d1a00723e4dc49a01258f93732e5963e4dd4e801a8fbe868010cb23dcc8d7c0c0004d859400f23d85e0435c289aab6f99800099084607e3c8f617810d7122a4c64c0001496df3300013c42903f1e47b0bc086b891d6d8963e391d87c0431c058b6d81b963e391d87c0431c068eb6c148f23d8426821ae1c4d6d813e391d844d0431c058b6c64c69e391d844d0431c058e82260d098686853615871a0000092c0b1a180049604000025902734844c00029434ac68180051c1714000095c08d088c0002b3b0a1800051855328060014506804004aa075660a161430000a10b66500c00286095c5c28dc681800504124428d8446000159d0ca0180053870106376d8c00000a509a17043009d35041f92b4000028881a5796ec072d6fc827406cfcb5b0b167c827550251cb2234aa4ca78000149000000a620000029434234ba007186b5b60258c1a13a0009c6b5ad8129089cd09c00885c20584d29d012a35ac10b9854d09d07296651a6c000025420a99b4d36c356555533096db400000511a19554cc6733d554cca74d8505354cc65fc6066b048de011d315b08beea3611c0002420b61096ddf4d540000970b60e56c6e25498470000950b60e395b1b99d6ccd54e58793732db5929c23e0001446927961e4dd4c39b70b20b8e74672b23f26ea5c38ac9f20b8e7419577d1ac18c52a6e24d6c272514a9b996b60e79452a6ea760c251452a171ce8419406de0a3304de43190340003ed016358003ed011826f218c83431a30008ac0ac2807e0b7218721a25717c57a0007d202315521f82dc860623400004b17c180009282f831ad80049417c18000968304000f9c043615521f82dc860a2680000922000048c16343000918200004ac17a0007ca022282aa43f05b90c1c5297c180009082f831ad80048417c18000948304000f8c049a4815521f82dc860e3a6de8001f0808aabf82dc8602234dc10003df0110555fc16e4303134deac43282aafe0b721828b729be1b0001445e9494ca0810d29d9127d42041a1ce81ca4ee08694b6c29a4526e083439d00007a602c0df1ad1acdc10003d101189f3e3424d6600004917a00079e021a5f3e34659118004685b628e97cf8d29d3e0003cb017b1bc001e5808ad8d68d38200079202314e6c6849a6df2c000f1c049c967363465a6e08001e2808a99673634a76c6328a38d8d0e7478a34298682220008e82263cc9a3411100046c108aeb3d9024d1500002320825788eb3d9065497c06000292000045c10000014c6823acf6419d0023acf34b0a5b660b1d1967b5601ce8023acfd5194b40253a32cfa818398be8cb3ea06011d011ab5269a01cb5d204b40abc4b2d748332cb5ba58532cb58a4653a00d4a1ac0f918da848d6c1528c6d464d6d8a8811d28c6d4a5b63e030001490f210c73a3cece6828eb600639d186fb39a0a2d8220431ce8c37d9cd071d6079d1e460561c86b603a3c8c0ac391ad8ca207dd1e460560226b63e0600026421e4efba3c8c0ac0c5bd000004f100e3bee8f2302b051db684471dd07a3c8c0ac1c6393de83d1e46056123a01f7461b8c0ac0c4d608877dd186e302b0516c14671df7461b8c0ac1c740d7037c501c1a00010d041122869f06000246098a0048a340f9300012104651c6224d340f9300012e1000004c860f8b5927b000a7ac00cff12409695a497fc490664a8db89214c95b8f12429d020f892049a0049b8f8920ca4fb8f89214e8056db68d004c75ad824d00748eb5b0cb6c034cb48eb5b14e806a5068436ad0d00c683886d46468d8b8a084f686fb8be312268036545044fd1758478c0b16d93320a089fa2eb08f18163a04301a0606b9f800103813850d829a60d73d8df0008140b1a600102810c698004190130e1ae7e0004060400020302a28000082e0218d73d8df0008040b1a60010081000024608634c0020a8084b14d94613637cc00288c24a0001446538458df3000a22ab1a60010f0400021e08954af09659a9461373d8dff000a4c24e7ae00052653845cf637fc00292e786000525cf637c0021a0b9f80010d04e78600053139e18001461719e52c04e8dcf637c002160b9f80010b04ce465f4d025b6dd0c0008482640c0021208a997d3419d5cd8d77c0041c15c9d9001070571635df0010705707640041c10250c1c12db73d8df0008282e7e00041411013ca1838674004a69e84b6ce7b1be0010105cfc0008082206794116f4a75ba180010e1074d4a35b7458df0008508499d3569aab6e86000418414ae9a84a900001499530000292dba2c6f800408426893a6a13adb040c6e9a8ca548458db98005675b68c27900104472831ba6a53b66430423742a0e752140f67941a00010381000f278243645000081408002e83c9e291ad88a89000406043d841e872781c9adb2800009f0a2400100810d6083d0e4f0045b6f69388000a1095290a5820f4393c031db085242083d0e4f0147429388000a2285472107a1c9e028ed881ca8b26829d0cc56ede04b6d440001390b8fd6ede0ceb623eb4d358c00009226195bf6812c600004a4ce82b7ed0275b39f06f80042843eda51adb4480020c21cf2ed69adaace7c1be0010210a5956825b6e53845cf637fc00292890004310a39655a19d6d80ca1a1b432db6d831cb2863c19d616a506b0b8155a8486b621db0556a5235b666d423ec352a0e4d6db5ea58560051e401001047d86a54022db6d7a9615801477004cc041047d86a54063a0318235a0d1c508235a1a000022a0808235a340a54bf408d0934138c8002220800004d85d7e811a32d848a0001591a8524b5fa04694e89d30000154421460add011a1cec0a218c15ba02340461490ba023439d03cc9023464d008ab4c9022431ca9569920448639d00e66734243408764cce6948d6d9412841f189ba2a3112f42200c26b71960000990822d4107c626e8a8c44bd088050b5b000013c409c5041f189ba2a3112f42201c3bd6099c30441f189ba2a3112f4220243b9321107c626e8a8c44bf08090e810827631374546225e8440284d6074a0827631374546225e8440385b051a8209d8c4dd1518897a1100e1d2d402ac01a0d00a31601b5e028001a0b0022c0687205000aed4004e0680040acb8346c14000021f80dc3428a000680c0080007b300f429c6800008ae02ca000048c10001d4a008d324534000045501000013216b830004c84000090820003a8c010a5926a1b80b5c06000ace8000095c080018a3002259490133a600002b3a1204002543220037ec011d25965231991001bf2009192e5948ca74000044d01000024420003a6c010f99ed358720400258c8800df5004759791e0942d0168000093408319791e19d80c65e55c653a00010a405ae180024e0b8a00d946f283643000494125000109c0614e8db4d000013a184580004e841b21800246092800084a03413a3612d7018002b3a09413a3633a09410632d94c2230000ace8050438de761ced81b065045ae6761cec049413fe9b29d06c8600096256dd1b09340d8256dd1b196c036656dd1b29d6c0c41cdb46b63285583b6126ca7800014455000002642047583b632953000029215618eb076ca741d2880013447187383b652d86223430ce03ec39d6c0fd58ed8c9adb60270feac76ca5b6c1470feac76ca7400004741a50d1d546800008d8200004985ae180024c205575d34046110008c82562a3546a251080045c1422600014983b63546a67401468833532856c68833553a00b3d7468646110008f08962bb32d449a1910800468508b00009e3075f665a9968c8c22001161000009a2a7afb32d54ed981b396c8464a8e74031a2a596a64d602b5152cb552c275122a596aa74025d650d01410d5824680001b4e0080007ae022298410d5864d35c0c001461650598410d58a5b35ae03000565599001b460094a764208c580e7669422e4208c58011d0da0300051111d387e9164538cb387d11c81ceb6cc002231ea32db619480008182aaa82231ea53a004636a24d54d84606231b532a4c64c000149361330c4636aa75b08586231b552d15311872c61118a8e76d8c252c61118a811d6c46e563088c5408ec18d395d4062a047404c1a02261a02634394000d8100419a0a800009d08000e2300468da2a92d70300052400004d8400071080204fb4dd0000013210001c3e0080ea7b5e8ab9810009e3320035e4012327743c13b6c02464d7434094ed8cc3108ae8786741ae0c00131044501b29aa8db66180027c246531b6a9319300005246db30c0013a1266986c274db66180026c242d30d84b556c145396986c67614e5b3c8d94eb6197fa6363363fa63633b19600009b0b28c0c9b69aac67800026426c8fd8cb612a4c64c0001498cf00004f13651e845b2ebc4c918e02c7633c0001345b39d08b65d7899231c068b709cb80004e5c6580002722727422d975e2648c701e3adb6c401045ebc23646b87135b6db0f84117af08d91ae245bd608aa7841175e2648c7016308a09e1175e2648fce0347650562051ae0680007c602d760007c6020001ebc021c1a35c60008882228a1430d036260008f08484cb9a340d8980023422529ae049a00aeb391d29ae0ca53c0000a4ca7800014465678e94d70a691919002388091a2ba6b852d0091b66a6b85290e1b6d9dc039d0023286b03c4651a024d591b4d5403a6b230951000029349e0000525b0484aa88c275b0118b5918cb46544e3f18b59194e19fe315601839d18458e0ab2319d8a3ab5d64653af8600022e0b8ad760007f40821530ae3aa86be0d7780022a0b5c60008a820001fb026b8c0011f04d7180023102d3d546be18000898200008982cad760007e40800011d0400008bc08b2eba6be0d778002220b5c60008882000026420001f7026b8c0011b04d7180022d0221646a25b6dae3000478400011e17c0007d40e95404f0b23533ae3000468400011a109e1a5286678733619d635d1e000f7811f7da2d35b244001ed024dd3e9104b5b1ae8f0007ac08a7a7d2219d81032d3e9114eb0000f381083b4a1adaec000f2810000448400fb68246b6df0001e302d73f8003c6042f83eda1935b66ba5c001e10229cef83eda296d9b5d2e000ff04a39df07db453b05372003f417a9b9001fa085a50d60001f60878b4a35b8a9b9001f20893425ad3556c0003dc102984b425480000a4ca980001496e2a6e4007a822689425a13ad8216384b465adb2a28a516384b4a76066304a3040d073b61195c63b25a53a023286b03c4651a00dab2369a01d359184b60909551184e9a0a367ae81a1228b3d741a009a33b2d4c8680328513b25472346b4a04228513b254089ad310001345304001361233e114289d92a0c5b4c40004e5304001321293e114289d92a0c7400c6c3f2d4c9a001d6c3f2d54abbb0f9151ce806d2b6d4c9a0131d6d2b6d54b000977615b2a39db14e141c1b0800084828100040a047c3450d8400041c1408002030243451ad800040204ca3c8a34d35b5400021e0800004c840e8a34096db0000808200001490912ba28d0675b6cc4ee94fac07e396db365374a7d603f1ceb661a8a7d6849adb544229f5a32db00000525810c229f5a53adb02a8453ffda52db0528453ffda53a77941ac103fbda1ac602b6fde191adb081b15b7ef149adb6db1fa5b2efef01cb6db6db384592d977f78011d144a0d6137345a1adb091cd168d6db00ae51049adb6db1ac62b94432db6db6da1298c57288a75aec000f581585739751206e8ad7e0007a409be0d00008582d7300042c16bf0003ce04f0d296080010905c522f1a4238000498628001070611c00024a09094c535500000910c100020a080001230469699aa4908e00012c628001030611c00024208e3953013adb04b961c4096d9873cb0e20ce9040008509891468847000091086e48934d0f94380009624e4a489025a211c0002488e7949120ce0cb292242993e19001fc317c32003f85f04800fe1820004256dd4b048d35d8001f42a7bb2003e84b7941a6bf0003d8502ede090d6c0003c840d05dbc12340c1e82ede1934d80007a2183fd05dbc52cc620e4fe83d780e7406a50340248c7a84834048c7a848686508c7a848d00000488420848c7a8c9adb48400096231cb0918f529600000922d034504446a839d80c6d141118c6a011d0088edea3235b313464476f52935b364b0c44fba8396deb66522961889f75008edb611a8e6786c062a9088e03474580d006068024c1a342b8800d5c046bc34f140001158171001aa808f1a1280278a680000004f143e79ad800004a41d187b3cf013ecf84b46759404573b6d3400004c8632c000132100a7ccd825b3412cf99b0cee32c0001344deb24659f34ba94ec6128e396155073a020f33609359b6a8230f336196db6c0000292203b18799b14eb66d8b7186c9a8cb66c49e30d93529d3321689468c000d45a698072c486220963401890c4433a601c0c48637a94ed81890eda461ba839d3c50c9286a220008e82a290a1be241235951100046c1000024609670df12193415147386f8914b000000a4800022e0883f18e1fc481ce804638770e90394c80004e672a00013900703a3141439998dca300b1d00635c58e63bd460a26b0187c6b8b1cc77a8c1c5b1e85ff1ae2c731dea3091d8c1fe31c0e6663728c02c742a458e63bd4606234038c4916398ef518289a181dc4916398ef51838b63095b8922c731dea3091d04b1def518721ac08de2c77bd46062358c83f8de2c77bd460a26b66c845be378b1def51838b40072df1bc58ef7a8c24760120e59e3d01b3739460163a2fc03470516035d000385011b25940d58574000e0c0488e5b41b020008240c1f4001048174000e0406c5102ec658643483e80020703cae7e000ef8120c17632c32348100040a05f060002542e86000ee811f0102ec658a4d2a83e8002030200004985cfc001db02328207a32c0e5494080020102f83000122174300076408c628207a32c011d6ccc492867632c52d99ea952286746581ce6db6db04aed19d196008e907d0004241182e8ed96291a24f743c0020e086c207a7dac0e4d107cac0020a093a5040f4fb58022d127ba1e00103046914103d3ed6018c1945040f4fb580a3ac00021c23d0389b090d6c000214220db071365234001d1ec311b0e4d36e0fa000810aae7e000e081205fd1ec311b0116dc0800218be0300014974300077823d74fe8f6188d818e9b05fd1ec252cd818b6a3dd0f000848d5d3fa3d84a38031d39f8003a411528941a6e7e000e704944a1ac0007282e6e000e504744a3405283dd169a6dba0007082a84fec8825b6e90003b84c4bb9fd910ceb6db26cfedab632d6db630c7f6d5b29d80015d7ec55b0e7400766da8934001c47b36d4ca911ecdb533a4c4a037e148367109035f0001fd022b05d0d9c4a41af8000fd81185182e86ce2521a048a005d0d9c4a46928072c2240f47988393400004f184580004f100000013a1811207a3cc40229b08d00282240f479880c76d80282240f46b6c40a3a0359b481e8f310089a0000268b000ada40f479880c5b60290000272f892b6903d1e62051d36db100a40f47988044d36db6326e096b432dbd6d92fdc12d68a76c0f0e60ac680e7401dfae8d000f35bb5126800ff35bb532d80007d821225fcd6ed54e84e173b435b18881042ce191a03940e820859c5269b5137a1085380e59b1e8fcde84214e00476d81efcde84214ef80c7400728de856a94e0045a003851bd0ad529c018e001c3bade856a94e01474003a08ec5aa934001e7f427222a39618fe84e445408e951281a013b45a0d310aa4ba886434d8aa4ba88646b281141c504a92ea2293400004c8632c00013210000027c20c9412a9ec40e5b9c00009e20d2b4651412a9ec4011c0230a6dc2553d88063b00655da12a9ec4031d1834212a9ec40e4d6c0c4c6084aa7b10045b033a318212a9ec4011d6c6842bd3d881c9ad81fa8229f2ae13518ba6c478142db051a8229f2ae13518ba6c478143aa5e00307804781403280354b214e9eb060d0090a749583068040328068429d2560c160100060b008e0ab0194068a590a74f583048054bc0060900a966003850151065034514853a4ac181c02000c0e010001c1808065068000103054b214e9eb060500a97800c0a0152cc00702020081b434053300180c03173f800116405a21040c24680534853a7ac180403173d8d214e9f95845701618e1040c64d02a299800cfc062e7f00022a8089638410329524534853a7ac19e80c5cf634853a7e56114c040c50c104061cebe250001445d183d4b3cc00a22a81d0a1827910c394a6f8b1a429d3d65614994dd183d8d52c853a7ffac29329b1a429d3865614994e1173d8d52c853a7ffac29208af14304f221808e9b607e51827910c045b6cc2aa5f28c13c886063a03b06820c68a1aa281211a68d940001230612c0002460813f09a049b0928000511540000908329c22e7a97f980142194e1173d8d52c853a7ffac284329c22e7a97f98014a11372bf09a0ca309cbc00029319d0000526700004b865184dcf52ff300298ca309b9ec6a96429d3ffd614c65184dcf52ff30028c2236995f84d0a75280002542d84e4ae8309a14a12c00024c2d800005310962ba109a01ce8329a429d3d60c8c04657e104b0a5b6cc418457c20ac039d9ba1a0004917414000922052bf08e285294000129618ce2be11ca01ce8102f9a048d64ac14cc0063203cad1082f9a0c9a6c690a74832b09e2c14d214e9eb062e02c690a74832b09d0b0bb082f9a14b000013459a299800c540400004d841dd083f68073b6c0e6e6841f19615081040b1d00a690a74f58311016c4208f636c27020871340c534853a7ac18780b3f0823d8db09c082245a99800c340414f0827632c2e0208163a014cc0061602020fc6d87e38410e26b6042f42086d87e38410e2db02cdd0821b61f8e10448e829c068c290a74958303010006060230340000f08106728340a2b41fced0d018d214e9195844c16185f9c12341940000444111c2fce193400000264231a429d232b08f0886385f9c52d2b00704305f380e782182ffce008f04305f4ba011d00f91c28b5193401f6b8e145a94be716c18e214e95f9585538053a3e2d831c429d3bf2b0aa700812b8e145a94e814d214e9eb062c08d3eda984c86814d214e9eb06240946fb6a6152340299800c381210dfd89047268011c2086fec4a2f0c5470821bfb128bc31d0481940d02fd60da0d018ad0fd60c24340634853a4656111058597eb0632340940000478446cbf5832934000002788c690a748cac2342021b3f581872d00704367eb03011e086485d4220d9f0881e3a020cc94a85c4b67c220589a01096192950b896cf8440d16026cc064a542e25b3e11034740329a8623427f8421c43403b4d4311a13fc2112234004b4a8441a2fe1102c4d0046104b4a8441a2fe117878a98412d2a11068bf845e1e3a0ec01a0c0341c068076068041460d58a0c986800011904c71400232088c451a01ca50b134d1531c0a001446240008a824a49bb0e204a3260000a4a3263994002932200044c18c980002989196bb0e20ce992200044416323b0876832c8900023c200001491deec21da14e9180004685163aa0011a137612e5065a440008b08c76bb0972853a004509a46126802861348c659c4800114749296184d23298c0002328b1d50008c9cb0c25ca14e841a28680b14a31a68d294628c6dc6681268000026c2d400004c411d6dc668329909a196b6e33429db600a5be096a680831d6c1586d84a300408b7440001396c2e7d61b6128c01063ad8bff0946008e4d6db040b7fe128c01022db632816ffc2518020474309d70946008e4d6d82e1475c251802045b66290a3ae128c01023a013022c2050a91a010c0942020472686615061812845c9083166c520c302508b921063a0706838a485858683e180008a827c3000113817b02bcd1aca000008982000044a05420de049a000026420f8600022209f0c00044605430837832db61a55c2786106f0a78208390a873b602267861942ca75819420be78326b609b96105f3c296b604714107ef00e7604128a083f78008e811e528680f294682db95a6aa046436a504a9319300005240a486d4a09d020b0da9432d6ab0514e2c36a514e067c2f0485e0b0a1a1f37110f2228110ec137a082282628747f7f2217992858740463a58e8fefe442f32503086825f0e963a3fbf910bcc941c234024f2f874b1d1fdfc885e64a121340149e5f0e963a3fbf910bcc942c29cb0f2f874b1d1fdfc99e64a121d10a74d60afe801617b0bc6006885e6179c01a217b0bce01bda0282d8055cc068780a0003bac0131aa5906511d2837ff8e2c801157035f0001e1a008000ee900408140000e2b801983610001e160080007858020003b9c0139ec6a964194474a0dfff90fc058d52c83288e941bffc715400930d7c680009140929428000784802d8541c90010f405731af7461e00048605d050002430200004b18400078380274140009640a010010ec056d3c534845cf6354b20ca23a506ffff248ba0a0004820400009040be0003c14013a2c6bd64194474a0dfff90e4061173d8d52c83288e941bfffc95c094a9e79af7461e0004bc1845cf6354b20ca23a506ffff252f8d00012f0630001e06009cf6362b20ca23a506fffc86e0307ba2c6a964194474a0dfffe4aa04a78e73c04ed28f8000f01004e8b1af5906511d2837ffe43501845cf6354b20ca23a506ffff25302551a28d00001261460003ff804e7b1b15906511d2837ffe4330183dd16354b20ca23a506ffff2510253c31a6929be2e8000aa2000048847c0007fd00b5d1635eb20ca23a506fffc8620308b9ec6a964194474a0dfffe49e04b38634096800009628c0007fb009cf6362b20ca23a506fffc85e0307ba2c6a964194474a0dfffe49a04d3869670cbe340004941000024a080007f900e8000092c0a0e480085a03049674404fba30f0002460ba0a00048c1840007f7009d05000249028040042b01734b3861a19d00003fa8049470a83920021480c4234d1a420003f9805d050002589d05000245028040042701afc26812683e0003f880508b9ec6a964194474a0dfffe4917458d7ac83288e941bfff21280c22e7b1aa5906511d2837fff9218149df84d06518000fde0141ee8b1aa5906511d2837fff92973d8d8ac83288e941bfff21180c1ee8b1aa5906511d2837fff9208148e77e13429d210001fb4022c3f9a091a1f0001fac026e8b1af5906511d2837ffe41f01691c3f9a1934460003f4804dcf6362b20ca23a506fffc83a02d218e1fcd14b0db625482182f9a073bca840007e5009d0500024e0a01001064057a494680000950a30001f8c0273d8d8ac83288e941bfff20b80c1ee8b1aa5906511d2837fff92504a7925340000498508000fc20154e82800123050080082a02cbd25a910a30001f7c0294e1173d8d52c83288e941bffff292e7b1b15906511d2837ffe4130183dd16354b20ca23a506ffff24209a3bc2413a00007dd0080000970898bd2412d18000fb6016b9ec6c564194474a0dfff903c0595fc5e9219f8000fb2011a3e99df4914e80003eb80589499e4b46a10001f5402ce8280012c4a1bb3890c9a1f0001f4c026845cf6354b20ca23a506ffff248a461bb38914a30001f4402683dd16354b20ca23a506ffff252830c3e9c240e75f1a0002470270b50b08000f9e010bbbca35f1a00024502000048a04000094c0c20003e68044517794d7c4a000284200004a2049483920021f02c3b7b5bd000024102000014c5f0001f24027458d7ac83288e941bfff21d0229c239782763e0003e3805ae8b1af5906511d2837ffe43604708efef0cec0708efc79c53adbe340004ac1460003e1804e7b1b15906511d2837ffe42e0454ee2b6f8d0001290518000f82016b9ec6c564194474a0dfff90a81227ee6ec0e7452813af8a80009f0b950724004220597ded34d500002460800009d0be0003dd805ba2c6bd64194474a0dfff9078114eb2f7825be34000484100000a4be2a00026c318000f72016e7b1b15906511d2837ffe41a04549eb2f78674c7c0007b700b55d1635eb20ca23a506fffc82c08c34ebde196460003da805be2500014973d8d8ac83288e941bfff2090239c34ebde29d30c61a75c79c52db06d82c30eb9ce039d6d18000f5e016c540e29ada30001eb402db2710e6b6c1b04b8870275c60003d4804c3b1fded1a420003d380751410cfde19358d89808009a29e11c1d8c3f35b0516d8c6e10b04707630fcd6c1c75b0ce0ec610f4d6c144d37c00079f00b0fa70763087a6b60e2dc60003ce805b1267140ec610f4d6c1c748400079b00881e843f35b0111a0154a0f421f9ad8189a006aa47141e843f35b05168000014455ce283d087e6b60e384e7c507a10fcd5c60e3a00138a0f421f9a1ae1c5989bf8a0f421f9a1ae1c740003c680494158d52c83288e941bffc76b8024c1a30a0001e2c0370a1f30d000044205f0c000442040003c480400011a81131a000023302329cf14d04c8001188103e7679a9900022f0235f574f013a07fd4f34f033820b79e69e0a75b257c300011505f0001fe80a0f840082a02294d0169ad800009e20000898308000fec05004008260229ca680425b00001345f0c00044417c0007f202d83e100208808a794d008cec00004e590040081e02514b3a50233ad9f0001fa80b583e100206808bf340424d6d08000fcc04f8180009a30040081602297f340465b6260100272264f2fe68094eb605fcf2811935b019ff9e50252db188793be38a021ce80007d2021068a1a3e0003e70141f08010f816541a28d1f0001f2809960f84008740b40c37e6864d6c1537c30df9a296c6a1000234207fbf18cf9a073ad8063f8c67cb021cb63051fc633e5810e74840007b6026818695934526b61b308630acb40e5b6da840008c81ed84318565a008e80f0d00971a068b73418d52c83288e941bffc74c802251143e454a6c0000ace951400400a708fc57c9bb28008014a1322af202761400400a3098d579013ad95000043c1079ee02d6c00001497c0600029200008682143dc05bad800010b040e60c0425b6c41f08010904815f3060233ad800009b0be0300014c75002cdbadb1f0001fd02d83e10020a0800005114096585a276c840007ec09be030001493c9689cad33ad98149d2d5a25b6c0c6e96ad33a18d52c83288e941bffc73f8026a03229a362601002688a93cc9ad89804009c9493cc9ba36015b6e9a361ce455968966cc24f54559699d0000f4819143e1b62d069f0001e70273d8d52c83288e941bfff20e08ea0fade2321aa50000f28100008282242ede091a000012617c00078c09cf6354b20ca23a506fffc818247e176f0c9a39ec6a964194474a0dfff901042a52bf0bb78a50e1253845cf6354b20ca23a506ffffca496caf85d780e75b0000428412be1756031cb6db5100020c2077a57c2eac06047580108d3468322e1340935818e25c26832c0c851e25c26853a7c00078821510cd683406fc26824358095d7e1343235b366769dd7e134526b18a84a3bbf09a072d9b023cca3bbf09a008eb6600a3bbf09604045b6d8159251ddf84b02063a19f55b090341050001d6c03e8280001c9200c6df55b1906b1aa5906511d2831ffe43e040007590098d52c83288e9418fff21d80b1aa5906511d2837ff8e470048db6faad9486d8b0800087408e150080087202ba16f7faec391a00002520c58d52c83288e941afff21b026362b20ca23a5063ffc86e0308b1aa5906511d28367ff922812b1c16f7faec044d000012706100010c81540000486050080086a02a51c16f7faec0c525062c6a964194474a0d7ff90b814a708b1aa5906511d28379ffe5258d8ac83288e9418fff21980c22c6a964194474a0d9ffe48204a314705bdfebb051d0000123062c6a964194474a0d7ff90a8132b1b15906511d2831ffe431012947041ceff5d828b6e500004841d546afa5147041ceff5d838d28a3fc20e77faec2476c10a293d0839dfebb091db0428abbc20e77faec2475b6354b20ca23a5063ffc82c08000416055665428e2ec39dfebb0716d8d52c83288e9418fff209020001048100000a4ca708b1aa5906511d28379ffe5259a90a38bb0e77faec1c75986504bef520396d8cd8422825f7a90023ac6a964194474a0c7ff90181000080c0b6c24c6b1aa5906511d2831ffe4020400020102db34a229adaa0000244244744d6d08b1aa5906511d28319ffe52508b1aa5906511d28367ff92c5278d1013ad848c90e04b6c66354b20ca23a5063ffc82a02311531921c19d8b1aa5906511d2835ffe41c136362b20ca23a5063ffc8260242ad0668d72c200020a09008008220323b43024d000009d0c58d52c83288e941afff20609b1b15906511d2831ffe40f012431da1832f5b1aa5906511d2831ffe404100008082aea2529cf0c768614ec619c1f8cd0c039cc00010a1067043359480e738219ae94073998d52c83288e9418fff20420ce08638a76c011d6c6a964194474a0c7ff90c4000218b6c23a20cd35b1aa5906511d2831ffe4110000822db337d10604b66310e57d1060ce98d52c83288e9418fff21d0226b28346360b20ca23a5063ffc86c0c42954176b04869e2b1b05906511d2831ffe432040001178157c176b0c8d35529277c176b149ac09808009a31c11df0f560396c09808009cd30477c3d580e75b033be1e85203935b0217277c3d0a4008b6c0a5c9df0f4290023ad8c6a964194474a0c7ff90581328b277c3d2940726b631aa5906511d2831ffe41204a8000099086e77c3d294008b6000000a484255cef87a528031d3600b9df0f4a1030316d8038caf6a10653ad81b5bad1269b0c05ed6eb4cb6c01032bdadd6a9d1299028a35b000012c400008482d88e58534d6cdb4808009224ad9614096cdb390100129a56cb0a04eb31aa5906511d2831ffe40c11b237a5a359988809ba4126b3364cc1374865b6c36c25cc13748a746360b20ca23a5063ffc830a7928680fc946b361b1d7f2d35b30549d772096cd8524ebb904e970a73cdb41a0c281d0db3cd8c86800008840871686d9e6c6468d58d52c83288e941bffc747008000211034a11c1b679b293593100013449804009b091d5383dbcd872d93100013926010026425354e0f6f361ceb6c6a349c1eca9361c9a6c0ee707b2a4d808b600f5ce0f6549b031d6c01383dbc69a3935b6036dce0f6f1a68116f405d7383dbc69a0c7618175ce0f6ff9a6851d0228679679b291a054837ade6c39355009d182b1f5010e529e00005240258e182b1f5010119d30000153040b19a3f50252d1411404243581282280848d6db668604902280949a4adb6cd8a0a4094021cb6358d52c83288e941bffc72100800020c2a84a282902500808ed81945052042180818edb600a282902509b418eb07652c08a0252db3612c729a1404a7471460d08020041413ff250d610040081827e4a35b1940000808278f2535854000026420f1f2d62810001495002004f1156bc5c8275860e22ed04b6cc30000810a6210bb413ad811d8b4d6db60c310ec425b6db0a0c43b109d6063506b03a42c7a1ad8242c7a346a010b1e9ada6200026881fd6848c4b69880009c828eb4246275b00b924624d6d8c45797248ccb6c6ca5797248cce8bc16603510518d52c83288e941bffc75a02981a0001e780a2145cc1a7c00079a0239ec6a964194474a0dfff907812ae1a0000f2c07c5000041a0498d1f0001e480a1173d8d52c83288e941bfffc968273d8d52c83288e941bfff20b0293c53633a0000a225508b9ec6a964194474a0dfffe4ac10ca2d259e6a13945cf6354b20ca23a506ffffca4a53845cf6354b20ca23a506ffffca4800009482129c22e7b1aa5906511d2837fffe508546dca7809d33000012704253845cf6354b20ca23a506ffffca62a72d32812845cf6354b20ca23a506ffff24a09a000014442765a6506730845cf6366b20ca23a506ffff2460b534b4c20633a540000242080960a5845a2549424a000149000012e1000000531a29611689d000004a8415528ad8b4cb60000e4c04000029203b28ad8b54ec6740001444a8012ae09b4ca13945cf6354b20ca23a506ffffca4a53845cf6354b20ca23a506ffffca4801b95704daa74d814b4da136a96d8311a4524d025a39d1cf6354b20ca23a506fffc8708000e2404000ae50044d28d06354b20ca23a506fff1c380b506d9ad342680010614c02004d123adb4682589a00040853008013929adb4682759f0001e502195a7d68935b63039cda7d6996cc00af9b4fad53a1c92834f8000fd0414e49434f8000fb04628724a3400caa41d25a68054000013214d8e12096c00004a8400000a48932b638486758046ec67c62830e5b00d5b19f18a0c047400433f1a2dd49ac0233633e344b8e5b302455b19f1a25c08e980227c57490c8d3181dbe2ba48a4d1802bb7cbd481cb60458abb7cbd48023a128940d00e1da2d06811f7510486d28118fba88246c23800049840850cfba8864d54000091081250cfba88a54984700009620418a19fec40e75b6d84850417fb10396db66a52820bfd881ce8074175d4432340828175d44526812c1140f7b10396811608a07bd8802346704503dec4031d03e02a9271ad01a9e05000070e802815e734640d00001f34025c0a34b20af39a520d3d0500007cb00800040a8043bc86e734390d06140000813009a0a429d3582a540109fef21b9cd0311a2284810020440243553fde43739a0a26800009f0c22c00027c212040080f009aaaa7fbc86e7341c5cf060005677500aaaa9fef21b9cd091d0255554ff7bb9cd071db3400008e20200004a41200aaaa7fef073088c0002b3a012ea782de53b61a419556550af073454582004e66a8b04009c8a8c10023580859758f15e53a063d52f09344ac000023380800012e118653d52f19531668000119404000095085b94f54bca736f4c8dd94f7815e0e760187253de057804740000117c04329ecf6bca5a0d80d94fcec3c1cedb40e4a7e761e011d1ca3dd1001e9c03e2bd63439e60004a84784007a500b9e60004b41739e29a2a000024c23dd1001e8c0200004ac149679aa49cf300024423c2003d0805cf30002520a8e53c04eb639e60004b100002588095f5e096b6750c000922215f95f5e19d8f7460c6a964194474a0dfffe4a47ba306354b20ca23a506ffff24609164bf29e06740f0800f320173cc0009082e53ca342502053da68000027887840079500b9e60004a84c20878252a500002b2d6c013c20878676d85d3821f47de0e74d80427cf049adb06237e13e7865b60c78bf09f3c53a027a51a031113d69a1513b2a27a12d80000524a3e4b7664005240572a27a33a024a19a7a32cd8016286d06f48823a0451ee8800ff404215eb1a1cf300025c23c2003fb0173cc0009782e73c5345400004a847ba2003f901000025a0a4b3cd524e7980012611e1001fb80b9e60004ac151ca7809d073cc0009108000122154257d7825d430002588dafcafaf0ceb60095f73a8cb6360c90cafb9d4a74073cc0009082e53ca3425040a7b4d000004f1073cc00095098410f04b42e4f0821e199386e821e29d6c09c27cf049adb60245309f3c32db6633e374c27cf14e813d28d018889eb4d1a89d9513d0968a3e4b7664005110ab9513d1982cb2a27a53a0494334f46516b94334f4a74017e8e8684410020e090a0e27c8991bca11040082825bc1c4f91526b60000274204a360cf0623e44e5b000013613400000a62418678311f2208f3c1800159d0030cf06f93e4431c00c33c1beddf911474020cf04279f2208b012e31413427831a0c7436001bf106b549a1b61b7217a2063472cdb30d9a6c85e8818d023a00c1a03661a24284c6f280001238124531aa5906511d2837ff8efc0489cd000013a18cb00004e84000091408000026e098d52c83288e941bffc77a021e22b5cf0600056632c0001361094934bc4dd00001321232300005711d25057813a0e56e5bc19d9832b62bf785319600009c8394b4a04e8000129046531aa5906511d2837ff8ec40433453454639a39a6a92e786000524651a39a6eb31b8ddbc096ce12c00024208ed8ddbc19d8cb00004c849401a94d6e33c00013c5b064766ad6e33c0001345bd098f66a13b6d82e620f26a33a6c15f56ad34d8c67b56a12db0529ed5a8ce8d801628d1b61b07fcb024d66cc3659c7fcb0659b6b0ecf38ff9614ecc4397b3fcb00e74190aedd0340706d42836e1b1400046605e2878d920002310200008c40b8a13355000009a821294a45771549467400014900001330400000a62000005184a2ee2e800004c41025105e26b3213600013e12be2e2027400609ab58c0caf823509d8ce8000288950000132100c72f6b7ce4e8c18d52c83288e941bffff292d29bdd1831aa5906511d2837fffe5266f7460c6a964194474a0dffff278807c71784e9b2116000134445bb5e12db6c25ce5bb5e33ac600004b1022c5358d82ee3166b1b52660004a45ce31604eb331527946b6528b42fe3c126b6000009b0ea27c5fc7865b66d6395f17f1e29d988af952a8f039d6d8257c594c9e296db60125af94a32f039d6042c66cf0c9ad8075f1633678a5b6067e6be518dbc0e7420f143594c60be781236500004884c6ba0be78126b0000258b33421205f3c197280002489e8ec64817cf0a760e14cb14d52a17100b70163ac309ea138417706234c6db509ea13841770e26b6665429b509ea1384177122d06453542ea17100b70163b6db30c8a6a85d42fe022dc068e82c06844c0d0983400828d3868685000011f81063448a000023d020cd5432800004dc100002490244eb15498ce8000292000002842000013504000091c0943ac5d1a800004cc100002450210bacd686c0000288801759bb6c37462d6027633a0000a10928035356b415469400014c48daf535098d28000288a975ea6a3341a753519d66cd202004520447fead4259b348080113816a3ff56a13aca00b129adaa24040088c08f8fcc5ad80000525f018000a489010022102523f316eb608ec26212c3017bb0988ce8d80f2c5a68db0d81b96212dbd1330dcb119c605e8823322e64e74000008982083b7468f8180009b0b280357015a64d55b7ccc0004c842359357015aa5498c98000292dbe66000278852b26ae02b54eb6f9980009a22af2db80468e580072f2db8046811d6c0035b760ad526b6c1889b6ecd823472db06526dbb3608d1ce80186be0c0004a419140d98d7c180009382000049c15284cd6c00004d8435187c8ad800009908d0000051109df26ed806674304ab33a1b0124bdad800d922f09d600ab14d55f260002442c63dc5566a92f80c000525f26000258b19471559badf06000248b6e941c0009222767ac096f930001296db6ab767ac19d38a22f146b000024a0b1f29b0af14d6000048c1612b000013a1330579adeaa065057813bd30b32bf0de0cecc32827cf0675b6db63305cb5096db66db1bb1057813a3603faf69acd83b7e4eabc659b614d25006c7a33318eb8b8cbb84161d6335540d8c43318eb8b8cbb841211acd8022a81b1886631d7171977082c268db6c120822a81b1886631d971977082c2d99b1b29810455036310cc63b2e32ee1068743d005617b0bc60034624194c507600220bc417ac00d58c483698a0e40055002839001105f2500ac2f38034417b0bc601b12028a500a9980d0001d0e008962400e87004000728c00cc0d3852c154b189060d4c86300e30289983400020502e7e0004090173d4b18906cd4c86100b9f80010c20173d2cd200812021dc3400020302000101c054b189060d4c85f00800042f8052c120080e024c6800040205cfc00080a02e7a963120d9a990ba0173f000217402e7a59a4010140493c5365184dcffc000a23092800051194e1173ff000288aae7a59a40100c052c120080602962400e7d0059794624194c505200262800a0a4005412cf3528c26e7a59fa401498492c51200a4ca708b9e967e9005252c01200a4b9f800100404000200808000e7b0052c01200a50a54b60c48300fa6528400002842c18906d31413800a580240141059002827001a1a59e6e8e7e00043e0400021f0200039e4014b0048028c2952d83120c03e99461306241b4c504a0026400a0940064e52c1812d39f80010e81000087408000e770052c01200a10a54b60c48300fa65084c18906d314118009900282300137e52c1833cf4b348021b02960900436052c4801cea0080000298a963120c01a994c4624194c5042002001410800c03f2865819d073d2cd2008640a5824010c814b12007398020c483298a07c0049400503e00225dc5c25cfc00085c0800042e04000738802306241b4c503a00296009005316400a074005332ee2e33a0e7a59a4010a814b048021502962400e6f0041890653140d800800a06c0044a680425d44b34802130207d994d008ce839f80010881000084408000e6b00552514e5f42225cfc00083c0800041e04000734802000014952c624180353292000014c4a1cbe8444e839f80010681000083408000e670041cb9849132ea6000416040fbf2e612454e839f80010481000082408000e6300452ee0a44cba98001038103cfcbb829153a50aa58c48306a641e805e8152c12008140937941ae7e00040605cf52c6241b35320ec02e7e00041d805cf4b3480203024de50d05406241835320e40300400839009242ede091a0e7aa23120d9a9906e01e573e3880106e01958e176f0c9aa82a03120c1a9906a019c22e7fc0009d0c010020d403258e176f14a9000014995300002920e7aa23120d9a99066010000136173e38801066019c251c2ede29d010230c175e0396aa0290a08c305d78011e8c108c305d780318e3861fc2ebc008e873d5118906cd4c82900b9f1c40082900d8d52ddbc5268150189060d4c82700eb0040082700c286aafaf01cb5f46286aafaf002346cac6aafaf0063a055d0a1aab9a5e004529c22e7fe000525f4e286aae6978031d21575d5734bc018b63120ca62bd2004002bd200580e2aeb0a6978031dd415cf52c6241b353206402e7e00040c8044d9e50680004330108fe7b43400021880b9ea58c48366a640a805cfc00081500fc291dfcf048d84a80004f84979400009740a5890038d401717450c2942377f3c326c25400027420000278800009d0800012d814b1200719802000026a0800009d82a58c48300d4c9d8200001308105e377f3c5284e80004d8668000268e93010013905358c48300d4c9c83475e377f3c5349b00012b8184e80004c86680002720e7b8ddf9e073b09500009e3a800012a81008c94ff3c526884e80004d10375c64cfe781ca13a000139a4d80009440836571933f9e008e8f83000127811cf5406241b35320140273e1880100a0191ba5e678a4d0db9ea90c48366a6401804e7cb100200c02ca50dd5ccf0396800012581000001310412286eae678023b60c483698ae68013200573400a48a19335ccf00c740000247022942377fdd7293400db71bbf5d70e549b0001218105a4f442e33a000009040a589003864010004a6839ea58c48366a643501027ce01097514b18906cd4c8660203ec9ec868129da50085a2a6800009b0c25400026c20168aa1228000565a000049c154134a3bf0600024a086d988889cc354470148898e0fca899d01419474d02a00651d701802d800005245c860889d0c1551f4148896db1b52c624180353292b1efa0a44ce807d1f9513289efa3f2a2a74960f4b34802130222d8a30a5852a6528d000012c6300010881845cf4b3d2009040c22e7a59e9004a41845cf4a96c18906f7d32520c22e7a59e9004b8508b9e967a40124813e835a5049a0000248c1e96690041e0400009508000127054b18906035324e0800012f04000048e0501ad2825298c00041a061173d2cf48025a0c22e7a59e9004941845cf4a96c18906f7d324a0c22e7a59e900498508b9e967a40122814e472835a514e8125e568d01017cb4a193430a80be5a50cb055340be5a514ec60002030308b9e967a4012305b0988f2b46c60002010308b9e967a4012105b0818e8e50c9a01863a39432d0d8951c18e8e514ec029c19c18a039d41e9669004241044395a35b6cc26024a19432680c8b4abde1960001d64026c264b4abde29d01d29de091a0da1173d2cf48025892e94ef049a0000ea6016c116a53bc32c2a6d6253680473a0999378246918000862d832664de093401296cc9bc32a52d99378675cf52c6241b35320502e7e00040a0545265283439ea80c48366a640605cf8620040604932943439ea80c48366a640204e7c31002010325e568d000010e14b120074100894284bcad34000042852c4801cfc02000013c54b1890601a993c40dcb4a0973d4b18906cd4c8582000004d1d519772d28672ee5ad6ea7412c4801ce40200b460424d001dcb4604659b39f800103040414ee5a30253a030682160cd0d02332586048d0106c9618126b6015513cc961832db6052c624180353292b0c9e64b0c29d0027992cb3752c1d452c6241b353212257252595ac2e0476b05042550cb0c83400021480c4284c0f5351ac0e43400021380800022f024b02401178127c3d4d46b00446c658000262088b0800084a036286144c085f0f5351ac0513632c00013e1000013e1840004230100001390400002610296012009c824d19180002b3a96012009b82960480229024b120071900aba8c483298aa2801252c1d0b2c0240135052c090044e040624194c550c0083ca33764b02401128125890038a80418906531541002a8050bb66208000223020252f36ec420468b72ca3b0a029113a046229ad896048023609b54624194c54dc00b303115b000011904da58024014960c483698a9a80164bbac4dd6c0c11436dd6c96048022a08c624194c54c4008460c5a275b8400040b010824535b60130915b60d632126c6840c32a2409d018514d5408d0a2a9319300005240a50a2e817a8535826cfa8502740002190226b286f8b0800085c09c29e144cd651a00004b418400042a0400009140800009340b8a4065560935ca00009582a8c4a22ce832ab04b9c0001290653c0000a48d29e000053194f000029c32c681955867582820c6ac32d894f00002924d340831ab14eaa940001230409682a9eac32a4b631d4d02a9eac53ac3b382a9eac52cc19911c706af16039d3304ef47ac506598ca6f47ac50674c00072e02d83ac10c0934e680004a846d2bed60860cb183622cfdac10c29d040a28d663608028a6b31b18630a6b6d90cb18502741ce18a048d6cccca138628126b61849bce18a0cb6db310dbef3862853a06c451ac098c453586492c4d6d9b6cca7292c409d030a41eb6834038e87582434090ba1d6191a258048026608c5385d0eb0c9a01512a48a85d0eb14a924b00480292000014c684542e8758a7400c18906d314d90024502e8de6c39524fca05d1bcd808e80960090051154940ba398b8e5937a502e8e62e047580c0a05d1a426e045b60306241b4c533c008832502e8d2137063a0000382040b50ba18b28a4d00001de0aa05f05d194a0396c000002921095f05d194a00475b0c361052b855cec145b007f61052b855cec1c7431d955146a41a02611f358831c86807c0fc23e6b1060c46b2808307e11f358830a26b6c150c483298a5d8011606183f08f9ac418716d800000292c18906d314b90022d546183f08f9ac41891d6d803120ca6296e004030c1f847cd7b30c48b6c060c483698a5a8010a8c307c23c95a306058e803830411f35883062680ca18208f9ac418514f1c182f84f9ac41871d07405980dec14189065314ab002ec0a002956005c30376140003f9010624194c52a40080007b900800a548011bca0d7160fc000864084853a13ded0d000045418200042e043e1800089c09d49ef68d000044c12583f0002150200001128143c9de093400011106327c3c0004f182000426043e1800088c0a42793bc328c9f0f000134400004d1d52c6241801a9959000084408c73c2793bc53f68088e09e4c2681cea0800106810f8600023a0a4f0669aa804a467830254994f0000292014919e0c09d01018cf060cb6000102811ca0c67830a7507e0004060410b4ef0486a080010081042d3bc1234128540c5a77864d1193e1e000278c64f82963120de35327889d943169de2968000013454b1890601a99344438a18b9bc073b10251432d924011d02463c7c9229340cd84650c71b2481cb36519431c6c92073a8200040410752e74490c868484b9d12452340477c259d1481c9ba80c97c259d148022a10000511a4e8000288b60800102108525f0967452018ec2292f84149d1480a3a04287f0967452018b60001e080882287f0967452028e89853a60d91400004220530d000045c106bc51a2963120c035327c3ca23ebcd34a89454c6241806a64e853008013a1857dfbc095261130000a4800002988a98c48300d4c9b0a6010026c34afbf7813a067497dfbc196c1aa925f7ef0a740505f7ef065dc417dfbc29d3601f546424d3603e36faa3232db0291b7d51919d30af79434d87077b46b604ae5518415e0934db0a58c48300d4c9e252c6241806a64e856198415e196c000004d1d000009b098d98415e29db306b1b2104581873ad81841266c64d6c043c841f8a68770316d80a3c841f8a6877031d00420fc545fb81135808cc841f8a8bf7062d80a4c841f8a8bf7063a091c570906810b6a38ae521a083d2b518ae02234012041e95a8c57031340224107a56a315c145a292083d2b518ae0e3a0c483298a1880104140050c400981a0278342214f0d022d8a29634000012e100002520a963120c06a64a4114f14d0a92a963120c01a99421480800938292c624180d4c9383388e79a94f000029329e000053194d4b18906c0d4ca629810012505358c48301a99250656d8cf013a1552c62418035328892304d012a3a53c4800a4d1d29ac6241b1353292496c609a06742420004b849010012e192c624180d4c970c8c52404a604004a84a58c52404e80a79468024ff3da6804aff1e09681492d7f8f0ccadb1fe3c33a014d28d6d4a0b80535a6b600001361d42560868254443432d60868676d8096b0424194eb021ac5cfc3d4dea291245b028d62e7e1ea6f5148923a081efc3d4dea2911c4d00ac1efc3d4dea291245e7583af0ea5ca14341b47401c1ea5230a44110d008fa1ea5230a44311a008ae87a948c291144d005f2ba1ea5230a44716b613497cae87a948c2912479a5f3b61ea5230a4491d032606f428260d000086c0a963120c0d4c888222f8a3c341511890606a64785102004785b548a34947000217022a23120c0d4c8d0a204008d0d56a4d347c06000288aa00004641189065315ce00800ae7004475d204be8300014904cac75d20ce8028eb0d2865a012b0c758694534e10cb0c280e740064a1a001232d1a003919232126802671923232d360acdcb9c648c94ec1846986486439ca9864fc6439d018ab0b9434052c624181a9911054468bb46804a00008f088cd1709340000009e2a58c48303532342218cd17196dbd0200e086bf4f039e086bffaf004740238d7f4b06526803886bf4b061cb01eca886bf7eb06063a023ed68c4868059f6b466468042cfb5a35268c1f020b3d2c0c72d85204167a5818e7403cb941a03ee5da1a1940fee5c246802455fdcb8c9a013555fdcb94b5b08a2aaafee2e1ce0a85555f86a2a0831d029549f1e68d360a58c48301a992615865f3c093402a00004884c2cbe7832d8000005254b18906035325889e165f3c29d602142cbe58194b6028a165f2c0ca7417d737123402365f5cdcc9a01e2cbeb9ba96c1e0a8b3fb85c73a260aa479a291320342963120c6a63910159086ef694882206990a0001c780a3d421bbda52228834000042e04a58c4831a98e3404dcf5086ef69488e21a1ca0c483298a89007c500151200b076e7a84377b4a44911a096024012a1183120da62a1c014b012009682c80150e00a4c514d0000024c2a83120ca62a140100002560800a8500414c5352c048024420000052583120da62a0c014b012009482c8015060083f48a027404b0120096200004b114da2e12f88a0002b2e8c1ea58c4830f3532b3a03a4f4da2e332774bb45ca74060c483698a7b0052c04802420b20053d80292bca343501b2f69a0000009a2c18906d314ee00a5809004a8590029dc010eb65e12db5bad978ce800e362eb849a0097b62eb8cb6db41492ded8bae532b8c6d8bae53a1ca3120ca629ac010014d6008a2a34000002542347351d343500000930829cc22253a600002b3a0000014444b4e611333460d398454e801b693c8c89966ce93c8c8a9d0045a3a3400773052224d005f98291329c2d9829133a0860ca0d0314303090d006c75c50c0ca4680631ee5180c393404b00480298ea8618f728c06022d13821863dca301818cb00480292021f8c31ee5180c1474054030c7a8f72cbb8516db01b7230c7a8f72cbb871d6db000c31ea3dd79aee1c5b6d81d3e30c7a8f75e6bb891d160342260689834043868071a025062800a350058238a6812c024013c425804802620b200519802928639a9a3a000004f840051880215c23809db00fd5c2b972e53a0096012009b0b200516802925cbda681509d72f0952496012009e2c8014520087e75cbc675b603e4eb8bae32db60524eb8bae33a04a1d5474d0000002788d10ea1112d000004d10570ea1133b6b8512322a740178291126800767bc1489952cf7829133a640a2882d7401a000c2e0152c6241b53185c0201b60b564034640030a804f0562c6241b53185402d8e168f612a1101a3600184c02c6e000e3405ab18906d4c61300b187a70b47b0952881ba28c800611008000e2c058b18906d4c61100a0f43d385a3d84aa441a00010b046c003078058dc001c480b563120da98c1e014721d0e9c74ec20a34434052c6241b5318340222ac2b8e43a1d38e9d84140423400003058054b18906035325c2a371f4732a0e4d00aa963120da98c1201000025420ab8fa3995008a92000c0e0152c624180d4c930818ab8fa3995018ebe250001445d183d8d3f000a22a81d4ab8fa39910c0c5f128000a4ba307b1a7e0014900000a4c22e7b1a7e001490529571f473221818e9b604e55c7d1cc8860a2db6c194a39571f473221838e80000cf404847d1cc8831c8d000019d808e47d1cc8830226802963120da98ce4040d91f473220c18a7186c8fa39910208e3a03b06820f0d5140b1b280002460c25800048c1029e29b0928000511540000908329c22e7b1bfe00142194e1173d8dff000a50ca708b9ec6a963120dffa994a11369679a8c272f0000a4c6740001499c00012e19461373d8dff000a6328c26e7b1bfe0014619461373d8d52c6241bff5328c2236994f013a9400012a1362725771025096000126100000a4b61572bb8833b37434000910ba0a00048840a51448129400012c5b08e7945120ce818003210119470e04b6db0637651c3833a04b451ac95800031b01e55146b4d34d4b1890601a993c5b6da963120da98c64054b1890601a993a1586e3b40960000268b0d00062e02000026c2636e3b419db60738db8e90329d180031301318b38126b66db6a58c4836a6311016b1b8c59c196db0618db8c59c29d00000c3404c7a9b8934db1a963120da98c2c04c16107de190c9c5380b16d8da963120da98c2405416107de190c9c5380b1d06780d28564003050162c6241b5318280ac0d0000f181058340e2ac0b1434052c624181a99150544c8b3468194000089822364b024d0000004c84a58c48303532220886364b065a55013c31b25853c10d9089039e086cacf839d00f91b23818c9a00f78c6c8e0652d020d10d9380c398c91c6c9c06023a0214ec7a1a016e72312340216e7233268012c30b7391a952c30b7391a9d039a940d0370f5d4241a031545f0f5d46434c14b1890606a64441585df0f5d4a46809400008f09fdfe3aaa0e4d18000013c4a58c483035323420afdfe3aaa01168018afdfe3aaa031c57ee1e8eaa81474041feff1d510c044d601c5fbfc75443031603e9517eff19c0c0c7413dcf50fc25a6e1c434080973b9d43e12e5c0588d30054b9dcea1f0972e0344d00433152e773a87c25cb80f15198a973b9d43e12e5c078e8300681d8068580d010c0d00829c1ab141b30d00002320b5c60008c82131a01ca298a68ab5c0c001446240008a824a24cbd3351930000526326b998002932200044c18c9800029888ccd74c04e9a440008882c362f2da04b4480011e100000a487aaf2da0ce91800046862d75800234235eb9c09722000458435e6bd73833a0045bd8f4d0050de2312dc480011474494b0de2333180004662d758002323961ae7067420d1434316281a28d294c50d6e469a68000026c3a8000098821e3c9a04a642d065c793419db6025c79ed114eb60e2dba6832dd100004e5b0c8fe2dba6853ad8997cd024d6db0491547f285a17062db662822a8fe50b42e0c7460d539285a170226b6c1916aa7250b42e0c5b6c2916aa7250b42e0c74d82e8c508c13318111a6d8518628460998c189acc0c618628460998c28b6c0cdf18618a11826630e3a0306871490a718686b8c0011504d7180022702695628d19400008982000044a0411ab34d000004c84d7180022209ae300044604218eb025b6c1aac04f0c7583344e086183180e689c10c31b9039d607d1b244126b609ba63648865ad814f4c6c9114ec082524364881ce806af28680fabda3408c7fd5e126aa00b5ff578ca900001498d2800029204d967fd5e33a031e57fd5e52d6d50511472bfd0f07380fca094aff43c023b04a3457c790f073a00d4a50d001c95a34006c36078f8e8da990d2c442281109a30f741b0d81e3e3a36a6434b1108a04c2d8a3a0d86c0f1f1d1b5321a5888450261d105e20bec006882f30bcc00d082f61798034950152e01a2880a0006c9802701a3f8145ac0d00003fe8040003934013e05183494140001fec021c34e29a14000118c044c15a31a000024a08000092c0b5c3000496040001184040000248808cd7c4a0002842a92f2b5c0c0014e14840009240c9000091824eed1529be3d00014c653c0000a4ca7800014c653c0000a50ca6d7630005285310002470334000242092ccf69ba1b4c40009140cd0000970878cd335f128000a4800005242480004a8575653013a6da62000482066800049848e3744d6800005116b81800288a420004bc19200012212eada20276ce680004b12959051013a000002560a4a70c8012b044ecf3598d70c00129044cc99e6e8000022680801c51a4af8a80009f0f2818714d07cd40004e867000027884dde1cd7cd40004d8670000268b4b5de1c09cd836566c21c19d01258734d001c9cb0e04a4f3961c19d00838734d1b08b9438e04b3609228a507c9a073a000011b81031af8a80009c8262c8be2836e6be2a00026e0800009882000026e0800009e834a177cd40004d41da4e080028c33200013e154954a842d67b4dd0527040014c66400026c2ad739cda0f33809bd06f9ba0c6459a2b6606acd375b05a629a0c07698ac14b4c5d661688a69b60688ad8db6258f44dd024f14d301e278acc1413c5d0000022208abdf468250db57be9a000004f16b830004f116af7d6cc20004d114a9855b89b9be2adcce8141156e24d000e822adc4a941156e274011b136d0d070a23056d8b63236c50000048a0444e4bb22d8726cd00004e419cb00004e410294c632725d916c0c5aace5800026e08d44a4647a66cd00004d410c23451c9809dce580002660808fce9809d34000131040460e2490130a4b80004f8612a00013e112400025209071a2809d54025233bdb6a9204a7800014c48d35b9b04eb0093ee6c12c024b3ee6c33a021b49b04a34d1aaa66c53a00d0b134d546c00c30e20ca880001496d440002588aad830c38853a36724000248983092be214b1b3624482126f10073a01071468052439a69b02a4ae12439ad81ae06000a4b5c0c0014c5a45121c09d0004995a12c088144995a33a602249468c25b01424a34613a01249a3a0d0020a85ce248990d8470000950d28e280003db0112e71244c8d84b0000930804bd9738922a4d84b00009108272c0004760546b6cb38491045a000048412ad050d6d967092218d0d6d9754492228ca841435b659c0c54451d03e180008cc0989146b01ae48934d6c09c9491204b40000922000024302d13ca48906679497668a740c506ca34650362d1b69a00000990b5c18002642098da3612d7060009e2d86aae12e368d8ccb8b622d94cb8ca0ed94e8105b46c24d3010158b68d8cb60282b16d1b19d6e941191f7d1adc2380004984107b91ee24d55b00002442052ee47b99525b8470000962051cbb91eea75b02a961548f752d9851cb0aa47ba9d00c8bbe8d60359244dc49ad813929244dccb5b01cf29244dd4ec06128a4910b8e74c5036ca1b18000444100e0a69b048d8c00023c20494534d864d1500004684256b8e514d3629525ae06000a4800022c200000531a38e514d3629d060823145dc5b03960ba3145dc5b0047418c515ee8c2910c58dc30c515eea592911c743b430a44c86b037094d0c291391ad818c129a18522089ad8c340c304a686148862db1b055c8c304a6861488a3a2428e06809e0d01e1a0450000f1810d18d000004b85ae180025c20001e10204914d0ab5c0c0014452100025424a4e23926a53c0000a4ca6d7630005253100024c329e000053125738c9013a0988001221636ba29202521000258935745240ce8048c31404b06cce30c5033a004d28d0ca0d9ee6b4d000013210a81c7b1a096ca400009e3402000a4885771ec6867401e3b833432d80971dc19a29d0317b1a0934c08158bd8d0cb6050562f63433a01b281b6283604d36120d00008482d73000424108134d848694b040008382118134d848d211c00024c314000828210738134d8c9aa80000488608001030411437e60693408a9242380004b18a00040410431437e60693418eb01b14107f30349a0c5b011c5041fcc0d26851d05f3ac0d268e4680386f9d606934089a011437ceb0349a0c5a0268a286f9d60693428c128a1be7581a4d0e3a018983a6d320d006d3074daa43407f73069347234006fee60d26811358108a1bfb98349a0c5b0288a1bfb98349a0c742ec0681a0596d0340710b2da0d121406e296090d28a000022702177714b0c8d920001230474940009182012bbb8a58a4d549474940009082a520022bb7156072e922000525074e5a800149000005319200012e13a4880014610e24115db8ab004744900009508420c22bb7156008ba4a0004984000014c40d0c22bb7156018eb33a4a00048840f84aedc558022cd240002588697c2576e2ac031d9b5cb00049135c300049102195ddd114b2480004a442530caa9114e800d83b8a58a46b6560741b61b8ab0393400004c845413c36c37156008b280800149a400009e207509e1b7d068e75803c3643d068e5b304d341b21e83473a60a078db74b549a6307ce36fa0d1cb6d822be71b7d06811d0318bb7435822b90ab448d656051f21569936680002643396000099095031c7c855aa5b000002920030c3641468e75b0088c374d9468e5b03508c374d9468e740610790ab549adb020820e41468e5b60645820839051a0474e3500d17e3501abc14f1a81a02828b418a46241a000020180803148c48684850000401010ea18a466469946280007ce02000048e0522b84fa86291a93400002642000013105cf1800131040003e501000024502000013704047543280c72848a00015969cf180013e154782823aa194060476ccdb0d9411d5f8ca03063cf1800136102823aa1f4e060c74000004b4100c3a865018e4d6c0468430ea19406045eb016a0861d43280c18ec0c892c218750ca030a3a00003d501000024a0b513ea4919934c0808615209660a08615209d2501094ddf4d000013c612a00013c404b531b896c4e00004d134a596d4c6e6760594f7531ba9d01094c6e24d06c232531b996c0263319298dd4e805c3651a1ca2391b69a05494798f91b0973c3000292e7860005311c9f8f91b19d00198c7316c654318e62d8ce8031925ed8cb2fc6497b653a603ab4b1b0934d80a1b4b1b196c1a3c4b0da58d94d04d6c7b61ce85144b941a0132e50d00cd2c5c2468250000f18100008708e109a58b8c9a000004f173c60004f10000f081000085081984d2c5ca5b68248ac84d585c39832b29156170e7400007d820426f28972935866bf0003e410e426e512e1cb60aad6426e51165831d00197683581d1721bae3b80886b608b90dd71dc04468c251e142e4375c7703134639e30002788e3f285c86eb8ee0a2f400001344077ca1721bae3b838ec662477ca16e10dd71dc247408250b90fef71dc144d6c00450b90fef71dc1c58274a142e43fbdc6b2c48e809b03408516f06822800043c11e1a0000478420d69a3406a15c3b40934000002688255c3b419618075f9570ed0a74c080b86a8b8c9a6c015ae1aa2e52d81a8a5ae3a85c39d0139a50d603a4d28d6db6cd0a1d35a6b6c0a8651c3412d8000005240cca3868675b60404a39aae32db60504a39aae33a1cb28343e4b286b125946b60874b69adb03eb2385825b6c14ac8e1609

private def blockRank (i : ℕ) : ℕ :=
  if 0 ≤ i ∧ i ≤ 515 then 0 + (i-0) else
  if 993 ≤ i ∧ i ≤ 993 then 516 + (i-993) else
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

private def active (i : ℕ) : Bool := decide (i ≤ 8252 ∨ (15893 ≤ i ∧ i ≤ 15899))

private def kept (i : ℕ) : Bool := active i || decide (i = 15892)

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
    (no0 : ¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,3),(5,1),(5,4),(6,0),(7,1),(8,6),(9,7),(10,2),(11,6),(12,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)))
    (i : Fin 15900) (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :
    guardedRowValid db guard 21 i = true := by
  by_cases live : active i = true
  · apply maskedRow_sound db mask witness encoded 5 21 i
    apply pairedRow_sound db mask witness 5 21 i (rowActions i) rfl (fun _ => rfl)
    have ok : Good i := by simpa using (append (append (append (append page0 page1) (append page2 (append page3 page4))) (append (append page5 page6) (append page7 (append page8 page9)))) (append (append (append page10 page11) (append page12 (append page13 page14))) (append (append page15 page16) (append page17 (append page18 page19))))) i
    simpa [Good, live] using ok
  · have dead : active i = false := by cases h : active i <;> simp_all
    by_cases hit0 : i.val = 15892
    · exact (no0 (diagram15892.mp (by simpa only [hit0] using present))).elim
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead, hit0])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 5) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (no0 : ¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,3),(5,1),(5,4),(6,0),(7,1),(8,6),(9,7),(10,2),(11,6),(12,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply local_search_from_marked_row (total := 15900) (root := 15899) G
    distance cap floor ordinary atA atB near db witness (by decide)
  · exact marked_root_of_distance G connected (by decide : 0 < 5) distance (db 15899) [0,1,2,3,4,5] (by decide +kernel)
  · exact allRows no0

end Erdos64BoundedCycles.LocalDistance5Region2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near no0
  exact Erdos64BoundedCycles.LocalDistance5Region2.complete G conn distance cap floor ordinary atA atB near no0
