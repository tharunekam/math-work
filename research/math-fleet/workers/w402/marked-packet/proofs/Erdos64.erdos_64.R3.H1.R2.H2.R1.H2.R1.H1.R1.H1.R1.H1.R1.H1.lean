import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

/-! The finite certificate for marked vertices at distance 2. -/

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

namespace Erdos64BoundedCycles.LocalDistance2Region1

open SimpleGraph

private def blockSizes : ℕ := 0x4cb9ad78bae54c74f215097260b2700000d8c05a2e3214cd0b47ede6779cbb6c71da790000972a6f6a77833644b286b6da31ea2d16d5d790000e6d720cf958a2da927b2369a02c3b2feaab7900002eb11842f4a9d988422f90a708db2cdebb5990000a93b1eaa84eb4224dc140dc7ecf4c8f562ac900002d1516ac6681f472c156109c90488cb6f06c90000b7a007843282f0f47688c14c4944a23590d1900000000fc373733141eaac535303026759487908000000005f6b5796855257626291e0aeb7a7ae908000000002c719b2e387c9e3c4440327468845f698000000005a5d59352632303d1b264e598730676a8000000003f29305d7c35403b3b80d981c1d4f8808000000005824addcc0723758616a42244ad8f4ab8000000008b66631d5c9ed66668d23c465653674b800002e92c94502fa31405d2e9a9630b4f0dc8c3f90000492014ca5655c116c933a1c583a2b2fdef5d900001a9c87c331d198c2431d8e872ac1c27e00e890000cd2298e5d64a953d0d4c048666a2c94060579000024980bc684698826714d251736f5ca307e38915cbd1708a0fa2f090321545f3f5161247215458a00000000623a63388bc4406e3a4a48324040481c8000000002c3eb072363437384e3d384d316e494c8000000006d7f7f90152e4a4e6a666e92474b87cd800000000545c346e38374f4f5980579360362b88800000000b742561f484a67bf5f9f6137403e664780000640904c2c362ecca432110c82271d0edf71d9000066977ee834913d2ec50a16d5882652f5b43690000000097303a23506363341d2932322c1c3886800000000598f721d2729212b2e2f232c6b40701d8000000002121296d2c3f31342a33316c76994654800000000626f6f7112523e2e635b99746f1d565b800000000904d3d3a1f1e2b6e735a54233c39222c8000000005562825a5f5c14255d4c6a648f92d82e8000000002a2f4e5423366da8e7376a6db8979f61800000000000086f1fd442a983a648942e5f88e21700000000000038e7bd8608ef667b84e4862adbce70000000091726c777414171c174b6852a74b7670800000000334f63c8212c242b91da8e2f323b212e800000000293f23334a39f751332f1a2c3d3b3c368000000003f45283564bb7c3f545a4c2f404a3d81800000000686d4c462d2b433d1a2eba70be29383980000000000008291844f9230528536039873f2cc7000000007f13191520447c49665e884a452a4b6a800000000268333382333381d211c2e572c5e5a3980000000040474a5962795e5e816066161b17444c8000000004e86d98d373d4630382d1b2fc376c52981f07e224451d08c1247212c671fd3740d3c8326fa0000c864b1934775224377a2b4684e27bc4d0f0593189231878218b9254e24066c53d6d3c8da2907da1bc7e45d57525847e6606059658cf53fc4e25898a0000a1669903d8944152b83f5978e3b27b130f2290000e4e26043a2212167347741a68e29ba0cc08190000000059517d684ea73f48e69f40815d573c708000053b1ab2fb6fe41608c6826190af1a1ed4222900000000b0313a344eba52a1352d258778a835638000000009a3535767c4b3a533834618be7cba2338000000003826239d244f4e332d312f729bc8598a800002c22ca43c258d064a0be3db34523a910a03c9000000007578472258698063396433474225496e8000000000000c0bdf357ab5b3582d633b348dabc7000030ba69328b59cd9c74190d460d1121bcea3f9000000006c458692382e403d22615841325066bf800000000f896554bca4b487e403a38665cc74e4e800000000431b338c622d48215e77425e32253f3c80000000036408fd48848495f4e465245411a20b48000072b4dfe4d40920824b1d0e48650d12747eb591ece9595b0659c761227368c11b0b0260ba37ce4a000000007d3431837e514b3555592e3a289b35278000000007fdab34c53273e5345323345332d504c800001d1cc6444d327d1fa68deb1f6ef2b22cfc679000047226625c40979c88f759ad486932ab202629000000007e836a7d52574e313432742f3f303524800000000658b3b495532464e864c2f3590446a80800000000ba7999b4ac764a653a6ab36359652a2b80000000044495d1027462743c3c9ec6e78386b57800000000745d6f63bc7d542b37295352322f3e3b800000000447a9b5924223533515a35582b3d3b4980000128c85e231a969814242241086d429b0c23d900000000000073c6ea65ee9c32d8f92b364b542c70000000035442b391834a86c352a35503a36272c80000000000009a6504495a7e7468f1f3472f91b470000000032202249af2e3839339b212b4a835142800000000484e4b40455057444d0f181e32d1b5c0800000000000044858385e9d83a84711ad60c502a70000000088afa6957785831a3518691c43246c9d80000a9c92b1cf702c1914178b225b34502d278cf9000000009c97514e6ba0f1703a7cd07920829d388000000005a3439a0a9716d52644f849d3d5d87368000000006250413e112b5d965042615a882b3480800000000851c4f8d245a303f2d1957952b362972800000000a3c3fdb691687d2d405057733b3d3b3f80000118a8f685238e8909479c39e654210d47c4590000301cc9ac04544120a6319845e342699ce87e9000000001c503249232c28211a2e99281f2b3922800002550187445a305684c2fca920958898876349000021cd0b8e034a91c8d9100dd487351151ae9e900000000bdd241303f312b3b613b472027b3b03a800000000402c313c4734716273cd73656da861788000000003e322e354238ca22a99e224857503f38800000000233b3f483b2d3e3b1a1a2f3845883f4f80000000051594e5852274b855398515b3c29532e800000000303921526a532d34244c3036529c64f5800005f424e4733fa04805029158ba7b3418832189000017a64e8af6f506416162c6676ed6a1c942cf9000073c8d82620e1e240e980359e41b211d5e095900004a608a471b3f1f081b151a914a7374ac984f90000222c19efc33198f4803dab56d4fa395cd6bb900004512c7a4d282b15ac35e45156e952274883990000000064d4976550514b5b5e635b6945333c5c80000000046745cb5224e4e52503c5e562b69893b800000000517aae40426c6a3c4d546e5154121611800000d95d627c2891c626f0d8a0665f5ec86227b90000000056686a793e8f9a96b2f67bf2edc54da58000000003759383c53ac30783331454a457a25f48000022170c849200e5cd630d164d0876b15532a59000000005c3c2e333f1b31353d472880c4629b538000000003ad24431323c484e515d873339202f38800000000383b222976a98e4a457d4c364b4733458000000005e1035304774b65f7d31383f353936478000000005056608a38412230344744213564a1778000000009885d2545156564e74664a53535b61278000018918b45d4dad9d2cda1a992c532f9812a6790000000090cb7273463ee24f4e5959394737373c80000000048453a62b86ca6614e3b754e4242491e80000000032363b674d535667b4374042402a2c3580000000046434d893b638f2e3d3b263a6859a191800000000823a6c362d39212630302a43272c413a8000000002a203543685e4d3843404933424a57bd8000000008c747611151142431c2a6c61772d602b8000000002834211f282b2543202438313049933b800000000628e2c3c3a1f292e3a42623d4b413b4280000180f07227140cc9a909ed8b4d2dbe560dd33900000000a953cc729a91565e43362f543c40223e8000000008c83a262304d32304549282d7c363220800000000222f458734613b5a3c462a352a191f3e8000000002b59541f5134455bcaee8f558fc54d4d8000000000000489114152912a1629502f653a1c5700000000363745286a3f42515cc06e4c4d1f333e800000000636a7fa179711b311b2b4d9adf92f4dc83da1f895ca1b895224d13b53a9d88a0b12943891a00006c28d30a454968b6524ecd230fc7c9f0f552900007bb2a867c80170862f2f91076777a25cd2cc90000f194a4a4b20928908f3ab55528a3c1713a8690000530f50a311b1107c5836971bce28852d6911900006a2d9646e268d83ce4fc2f580d57c14c4c52900004712d1029112853e8b47920e85e58c39684f90000000086572d38224b322d5038603b323a212e80000188707277438bc6447220f14aa3704260c5d900000000b3b44f6757c6c0be445c4c609c7b6c5c800000000000062ddfb78ca16b38fb32517136551700000000656672a3e8475553333a42444c5e4e548000000001c2231523b5ade8c41493f43ba526a45800000000502b5cac89bea54c30241f6a3756302d8000000003846366035532023718f302e3172444c8000000005c78a054513e4a50525c5f541550776d800006dc92d514dbc2d168c98b4c785f1d8d8b4669000000005cac9d32b47acfd2574c1c30303640308000000002c1e59743bb71d2f304d6b62b075474a8000000004660316a4d2997635a47527d3e25342f800000000243a4f973e3d3532633e979b5121364280000100d1de9fa208068301989050211686c4a25900000000302f336f2e3a243757be383b33abab23800002b16cc6a8309cccc270d8589875352d2a52690000ab33e1b06cfa6560341c14c5a5852af0d6839000000004d56a02d323f675c25545c942f50332580000000033498238422b26d09b905f645c474421800001dbd5534daf6953cb6198b84037541b8602c900000000323130353c35381a8a8d2b4b593831598000000003c51523f4f5c594f19201b2e86542d2180000000036c9202a20192a67308c5b242424213d8000000007755555a45bfb4374850525c50756a9083f8ce479c89661152567594cc32c380fc360d87da0000f959348a1c1f08d2741dc321c6b439c8843d900002d21d04d79564d5699538f0e24243a6674c6900000000a3224f7eb9373c353a524b6398da2d658000000003b3026448673ab586e697b7e493d4c3480000000000007701aa05b07d49a1320b5891a8cf7000040a0920bb6031a30a424924a293549306c7790000241b886501a91c924e1f920d0544cace0c92900000000383942648d4a305b3e322a6c2f3b5e36800000000504b75a13f4e4c3033444a4616232f6e800000000b5a042393c39303e3b1b2730302a2747800002d1e972698a3be337621b68b09d2a9bca06f900000000dae56071718980d335ca2c2a4b9cb9d58000000006d4d417f82546f4b47385b6f7045102d8000000009e8395b86f3b2c37383b30516eb15ca28000000000000878dd4032995357af5d215121a5d70000000037463826333541411a282f3c448bd2bd8000000000000c15ebdc9d66c4cb5870db2a40c16700000000122a527f74223a6c312d42335e8a2738800003d9acf281419e430130c090d42553c5e2de190000cc54f22a585a9502be3a98060651e1f0e433900001f8e877556d9203e251f16cfa7325140ac38900000000302f2c204f51801e252c3c353b73313a80000168e47e46390f0ae41250f0f3bea3ede3b4490000469f12ae65424cf8808e498f08236cbcf838900003ca05228b70c70703b94d308e82110f152a2900000000cb372f4a282c742a2a636e3f6758d33b80000000000007519da8a0d356a7882cd3e1e3f6f7000000000000f0dd12f6ad581b38a18716ca655a7000000001a203ae1734a4a3546292e2b382c3149800000000333c2b823e523e3a3d47803e462031348000000005b2f6891945e8f4c4a2e3137484e4b1b800000000213eb07ac8399731343b4036355a3e398000000005e5d31955eb07d8a9d2a26412a262751800000000791f2f23327cd3481f3130202b3c3d3c8000000000000cf8aba642893a96d795b958d9497700000000000032c0ab73e697d152b8c2e76f62c47000029054301a108eca47b4dafa50eaa0cbc76849000000005864c18d5c424a9297413e303e3e384d8000000008676dce39e57eb585a353939477fb24f80000000000004892f786554da864c123c6c8d7c4700000000351b16224660ae34262c282d36362c238000000002a2d3d373a293336353a87b6b4ce91e880000e721c542c11aa85ac52d0a86c301109062319000000003a3e56a237445f3a3f476e9c3849481f800000000101b272937668f373e374360383f353580000000000006089a3a7d8a7749d521be99528527

private def blockOffsets : ℕ := 0xbca6d78406e96fdc1b3b65b369bface14590c0b0d21601debc09d7241adb8f59a12af665580eaa20f5197e9ff553712a5e3d498ca908e51c73a2bcf441f2854ad040e9f3f33d76e78f24ed999d02138f7e6edd4d70d9a79d33ec2650dcc4ee981a72ee9e5b4f4b20495ac32a70e5271c9ee9924891ff1238b145ef789fe5109321dcdc2fde8539d08c860ee5415658206d032ea01983fdc17edc2fca15f66d3e4487a5f6f3849e4623bcb0765c6eb809d43fba16173670e57f9c8bd38aac70deee0c4dbf7b37a716ea2cdc949b602b5b556a742d34d9a4113438a67904cd659970cb2aec640acc5c0188b1b0b3660c5cc09c97eae2f8455e31cb911d6caf2cdbf58692ae9715a262aed9553bea8b254cb9293fc51844a1ca5413e27d794f18c9cf6936cfa64dd4bd7c964cd2a4a24f0f496d291af52124a3efe475a48bb9d147b2241d440aa866bd0b62211fb414d47e3b8f6b09e3fe3b506744c4e37a9bf133764e6cf9cd6021a7d0343b46714ccb68992613198c60280bd1a974e02dff25ac58b31d161422b33a53ba8a50314477275a04da74994112e8e2503e45fdc85010ff111f1c03cce4777e0e6541bfa236d506b5e8d295190f02ff445d460b400160d82ae70538e8a2ba1346623d70449d885770f6541c38c33bb062020b9d4165342a8b050e509772119f0207803cbd072940d978170102837040f8074180cca0135601ab402178024380000

private def blockData : ℕ := 0x3429c3af40d034fc2ac4834a50fbf0ab321a00001161026fff842c7234063ea6fff842c089a09c540011c4d6ea6fff842c18b44a5ba9bffe1030e7188a5ba9bffe9b830e91d0117df6c556a4340173efb62ab523400d653ffd9458e4d15009c28a7ffb28b022a4800e28a7ffb28b063a00250c27ffb28b0629c48309ffeca2c18e8e0473c90001a2f0003452c00578003470c014e001ac300a3cc006800a608013a180530400a60068740c0333c01cf014e00dc9014760c0333401cb0155700d000371c0152d800dc7004760c0332c01000372401b80d6bb0003e50194154b1800f030040c0531dacc60371401000664802c202a0e06b5c7461807c6027401807c602a59d03601e02009d00601e020099076b3380dc3004e81806638027401807af80275835aec000f84040003e10152c6003ff8040003ff804c76b3180dc100461400198a0080007ae802386b5c7461807be027401807be02a59d03601ff4027401807fd0099076b3380dbf004000110813a0601986009d00601eb60089f146820e66b99c701fec028399cd671c07fb00a96c006de8027401807fb0080007fb00994b3b59dc06de8022558a33e69a083994b6b99f701fe40283994b7359f701fe4020006dd802a59d03601fe402a58c007f90098ed64701b760094b018013c5453c6f8128399ae671c07f700a0e67359c701fdc02a5b001b7200e9d00601fdc020001fdc02652ced67701b7200800004d119e78df0660e66b99c701ea600a0e67359c701ea6008001b7200a96030027200002727401807a98020001ea60098ed64701b720084f3c6d8194e820e652dae67dc07f300a0e652dcd67dc07f30094b3a06c03f98054b1800fe6011463fc7c49a0296c006d9802a8652ced67701b66008298ff1f328494000298be5181d0f03014c40000298c64f81d0f03014c441cca5b66cfb80fde0114b3cc6c03f7804978e98ff1f53b09280005117ca303a1e060288aa01fa98db237d4a1250000a4be5181d0f03014900000a4c64f81d0f030149014d4c6d91bea74ab2560e80300f2c040003cb017358380caf005c44d31fe3ea5ae06000a4b6b81800298b0d71d18601e480b5d8001e480b5cc1c0656802d3fa521be0f9ce9b61ae3a30c03c7016d73070195600b4d3f48df07ce5ba4907339acf8e0471074018078a020001e280b24d3a38c03c5012093f48df07c11d36c35c74618078602d7600078602d73070194e00b5a521a6b07ce5ba4107339acf8e04643a00c03c1010000f0404412521a6b07c11d107335cce380fba0141cce6b38e03ee8054b600367c010ca59dacee0367c0118ab31d43441cca5b5ccfb80fb60141cca5b9acfb80fb6010003674010c76b2380d9d004a583002220a95d47d1a20e66b99c701f64028399cd671c07d900a96c006cd8024a194b3b59dc06cd8020000478463740e24d1073296d733ee03eb805073296e6b3ee03eb804000d9900400004f10c76b2380d99004a58300234230c6e81ccbe074060602b3a83994b7359f701f54028399cd671c07d500b5000d97004e80300fb810000fb817358380c9b00507339ace380f33005c73c31ca0cc1cca5b5ccfb80fa60141ccd7338e03e9805c8006ca802d71d18601f502d760007d40b5cc1c064c8028399ae671c0798802d43820837342e70c74107335cce380f2f00507339ace380f2f004000d950054b060047100004710c76b2380d95004420c246fa934041ccd9b38e03cb40115306004511e60601e5a00ce000d93004fa2104201be728399b3671c07958022a60c008c87981807958033800364401a688410806f9ce883994b6b99f701f2c0283994b7359f701f2c02051c3414b600362c01a50ca59dacee0362c010c6883994b6b99f701f1c0283994b7359f701f1c02000024c20238a687c0e818180a22aa0e652dcd67dc07c500874018079c0800079c0b9ac1c0645802e09639af835c740f0c0525ae06000a4a0e652dae67dc07c3008d71d18601e502d760007940b5cc1c0644802d34ca3809d041cca5b5ccfb80f82011ae3a30c03c605aec000f18134cacad04a0e652dae67dc07bf008d71d18601e102d760007840a86565682744500f80ca340000970be074303012e1012881b4d94f0000288aaf81d0c0c04a8495afc000fb043546880c2529be0746c0c0525f03a0606029200004985f03a06060298be0d71d03c3014c5b03a30c03e411471a20309d7c0e860602442ab5c0c001445afc000f7045186680c6580000962db1250c619a0329d61073296e6b3ee03d88043a00c03cc10000f305251cabc12d841cca5b9acfb80f5e010e80300f1040003c4150a39578275b6229681b46b6ac1d00601f42dcd60e031c401707ed030934dae0c00134400004d11befda0632cd7060009cb0d71d18601e42dae60e031b40169adf7ed0329d660d8c5f947031935983a00c03d1085f9470329660da6053f28e0653aa59d03601e7c0274018079f0099076b3380d610041053a06018ca009d00601ff402e45971c481a18ed66301abe0080007fc0883a965c7520d48552ce81b00f36013a00c03cd804c83b599c06ae8020001fd02740c03184013a00c03fc8048761a965ce0886841ccd7338e03cc804a5b001ab6009d00601e6402329676b3b80d5b0054ab25f8761a965ce288d083994b6b99f701e5c0200035640152ce81b00f2e0118ed64701ab20094b030024c2a2f97e1d86a59738e26841ccd7338e03ca804a5b001aae00aa740180795008ca59dacee0355c010000122112be5f8761a965ce48a0e652dae67dc0793008000d550040000292a59d03601e4c0231dac8e035540129606004b118e59410fa9d020e66b99c701fbc02296060049100002489d00601fbc020965748df528399b4671c07ed008aa01801291e80601fb4034800354c013f99457406f9ce841cca5b5ccfb80f1a0114b3a06c03c680428a1146814b600353401650ca59dacee035340104e84d3420e652dae67dc078900800002642a59d03601e24020433c204b5541cce6b38e03d205073296d733ee03c3804000045416b98380c4d005e678678419d41cce6b38e03ce05073296d733ee03c2804000044c119e16cb84299e19d33429d6c042cee81849ac9580b8cee818cb6d5507339ace380ff04000022c2d73070188600bccb8cee8194eda8399cd671c07e820000112112a2dafa030e76002a23a6901873a368399cd671c07c821b5cc1c061e802f33933ba0652db41cce6b38e03dc10dae60e030ec01a19c99dd0329d035cf461807a8275cf7f43408010079826e9d39f1235b052d800d31004329676b3b80d310044ab18e74e7cc9ad80001a5e00863b591c069780252c06004f1512f1ce9cfa96c14b60034b401d0ca59dacee034b401000009a2275c63838f9cd2c06004e400004e401d718e060df0475b0028c7387049adb620e652db367dc07ca02296798d807ca024c331ce1c32d8296c00692803a194b3b59dc06928020d598e70e29db6029998e7060ca7507335cce380f7c04a5b001a42008652ced67701a4200821568bc7d035073296d733ee03dd010001a3e00863b591c068f80252c6003fc1530c3171cc83507335cce380f6c04a5b001a3a0098a194b3b59dc068e8020000fd051ee3185ce721a83994b6b99f701ec808000d1b0040001110431dac8e0346c012963001f60ae9ee3185ce088d02541cca5b5ccfb80f5c0507335cce380f5c05c80068c802d73070183a00a0e66b99c701ed40286374f718c2e70c4d0000013c40921ba7b8c61738a29a283994b6b99f701e980a0e66b99c701e980b9000d150075ae60e030640141ccd7338e03d8804864b228270f823b6e6e3a030c04e411464b2283f38f863a0072283588f9c9a003dc8a0d623e08b6d81962ee4506b11f0c7441ccd7338e03d380452c6003d840003d8409418d1bea43407a97c0068480276f2941181be088d010800341c019459e52823037c3134041ccd8b38e03d08045446003d11e20601e84031800341c013d296794a08c0df145073362ce380f3e011511800f90f10300f3e018c001a0a00d14a59e52823037c51d41cca5b5ccfb80ff81014b03441cca5b5ecfb80fe8114b3bc6c03fa049b834296c006fd00f8a194b3b59dc06fd00887143795073296d733ee03f20400004741021c51a9200012a11073296d933ee03ee0452cf21b00fb8127410e69b2400024c21073296d7b3ee03ea05514b3bc6c03ea04f10438129200012211073296d933ee03e6060f9cb6000292296790d807cc0abf8821c19d009bc41432865a00e1c414328a604368204501ce803c6803a229ad8d5073296d733ee03ce046b98380cda01424b44d6c0000051141cca5b5ccfb80f28135ae60e0335805432a202766c0865241c33ad8025fc8825b002b2fe4433a018303686b631435cc1c066100a112e86063235b00001210432b5cc1c065f00a7c97430329361130000a22a800009708237d3d180c396e1430000a4d0400095083d186fa7a301808eb6300cf78c4750e4a5ce162db6cc20c8cf78c4750e4a5ce1a3adb07fe51f3b3b29b9c9134db938e81860248b64427bca3cace4a5ce162db988001296c77e09ef28f2b392973868eb607ca3bca3b29b9c711a6c09fca3bca3b29b9c9134db065e1bca3fa8e4a5ce162db033d3c37947f51c94b9c347431dacc60361804752d88ec0361805f05381a41ccd7338e03dd0141cce6b38e03dd01000361807c500003dd010c1a1073360ce380f6c05008008682210006c100af75286841ccd8338e03d901e5402002160884001afc039df568d00000950800035d80463b591c06bb0090a1ef5049a0000126100006b900b531dac8e035c8044cc3dea19680000511320ed66701adc023425661ef514d642d9a381ce80641dacce03598040cc3deafd4a96c006b1008ca59dacee03588047f216d51f1ce801528ea091a007e5e94750c9a0a8c83b599c06ab008d18af4a3a8a5496b81800292320ed66701aa40250315e947514e80115d28b470396c01458ae945a381ce8000351804173506b4506826e7a1a000046c16b8c0011b04032999891a011442000d3a017c8594cccc9a6a000004f8442000d360199c2ca666a5ae03000567402a60b33098e760000022608f254c166a753023a0d703000511540cf33c096c3680c0014909e673ccf0674d8000023423ce79bac465b00439e6eb129d0047e0cd3400fd9fe1812d01abcff0c19d802b560e3f8614e808e50d022811ca3592080025c211bfe3b4d25648200095085cff0e09695000012611cd60e0300805e25cff0e19c19736e30e29d9b0210006f202952e7a891c53ac307358380cec05c2537f0e1966d8626e537f0e29d00d8558b469a8268ae2126b609880009a2fae9a2b88cb149c507339acde38139093beb15c4674d80953ab88c9a31888dca9d5c4a58cd48dca9d5c4a76e140d24f37920680007d40b5d8001f502020da279be9068a583002210210a63b598c06c2023b111806c6020bd0b4272784436940a8830023e09f8372f42d09c9e511a00004985f0600024c2054418011d05a60dcbd0b427279c4d035c0c001445552d800d6c0400008d822c0d306e5e85a1393d22d72960d8014952c03002920006b20252c1801190450b8c302e5d0e81323cb1d00001ab8081c4c302e5d0f9a2647962a5b001aa8080331eb6b129d03113e68d06b830004d85954b60035101000022208b11a2f8126835ca586c00990a960300264200069e0252c18011e114558d17c196b830004f1000013c54b60034d01d0000234204eac68be14eb026a5f001a580ca9d51a3b0187336ba8d1d80c04740000d1c040e31a36b1193414b6003450100bc68dac4a58028a5f001a180ca23ed1b5894e80001a080829d2a1a003d69d1a00006f40807fd2912687c06000288aa35000dd816bb0003e84e6b07019f02e12bfe94997c1ae1e000a4b5c0c001491c8006e4080007b09ae60e033a05a6995ff4a54e85472001b7020001e426b98380cd818195fe432952a486bb0003f13d8de000fc42c57f2182473a186b9f8401e892bf96ce12396420003e437168afe5b384811d031ca069caa5b001ad02b14598e5068a586004284000d58129618010904520f91c121a14b0c00838200010704c76b3180d4811d888c035604421f238646802a418010504dd9843e47149a00a9060040c13e5908791c0e5aa586004110000822d40034604e6b07018702f22b2c843c8e008c5659086f24e018e80006f82054558b41a52d800dd0408bcab88c8680006d8202e8bcab8948d003b111806d8206e972ac41c9a60109b1ba5cab1008b601496335e046723902f963a00a627c8ca98af1883401f44f9195315e510d001dfa27c8ca98af388d6c03e0ddfa27c8ca98af489a1a839ac1c0670bc7866bc09e46a185f2c5a000014441cd60e032846bc335e04f2350c2f9a38035e19a9282791a8617cf1d001e19a5122791a8617cd16cd81aebc334a244f2350c2f9e36d6380aea012d0c7015d402760c0311dc38648fd6900d66023bb80056cc04777000a99808eee001219808eee0013b060193431431fad201ab31dc057100a8c77015c40231f011dd400270068002b78044700d1863b80ada01366036f0500056b008e06be0003ed016bf0003ed011863b80ad2013c1a028c770159c02a40159c023156448a1a02cc770159402b4015940252c1801110548d893468094a31dc056300a90056300800011e118db240934000002789663b80ac2015a00ac2012960c008d08c31b648329ca3452fc1801598cd40001599d23252fc180159d02960c008b0800022c231f011d8c002008ec600109e18db2429a883002242151c04761000c38219eb48073a014b0600471000047118f808ebe00100475f00088db140c64d002a60c008a20b918db140ca5530600464527808eb6001c72236ca030e7400a2a57f434050a01da47c48d000001218100fbb48f992ba7405000298b60f7218638f8e0531d5628364afbb48fa969d014000a22d83dc8618e3e38144557c1ae430c71f1c0a2208b2bfd483e728cdd0b4000a4c66d83dc8618f7e381498ce800029319be0d721863df8e052519d000051c108e88aff520f9ce928049430184a98eaa8ce80002860836e32860319a2202ce4ca180ca705a479430194e8940a5ca180c65eab410000a6206da4b9430194e504000288994a32ca18030e76d8e9c259430061ce9b0412650c0652d85f0a4a18030e7401256497c0ca5d00a000565b07b90c31c3e38159d036c45653f018735629594fc06023ae8280012905b07b90c31df1c094832281b168a35d0500024e0b60f721863be381270400009382f835c8618ef8e049c1044eb4d3653c0000a22abe0d721863be38125049695afc000f781022b8473da04a536bf2800292d785000525b07b90c31df1c09182d7850005317360f1e000a62000014617c0007b408d785000538529d8e7b419d6c1ee430c77c702420b6d873518efda0cbe0d721863be3812e16db5f8001e9020000051844318efda14eb6c00003ce04f31cf0960cb6e8280012610840007940bdcd8218638f8e05316fc73c25853adbe0d721863be3812211afc000f1810239ffb432db60f721863be3812c47c000784082ec73ff68a75109b9ac31df1c09228849cd618ef8e0491410dc200ff050d4200ff0408e70ca465b60f721863be381291f0001fa089174b065233a04c6a94628425514dd4000026c2000013104225aa6b600001445b0f5ce5955013b00000a4b61cb2aafc33ad8cca0a6025d200004e418c8eca0a6067419421ba7d8c1be289adb619e28a10dd3ec60df1c5b6c374451421ba7d8c1be38eb6c0003f115ec6e9f6306f8a26b19c26c31d8e03d12a757b1ba7d8c1be38b6d86e49eeaf6374fb1837c91d0781a0518ee02bb015200aec05e2ace0d02cc77015c80ad005720252c30021a0a905143404528c77015b80a90056e0200008582428a34000009709663b80ad4056802b50129618010904c10a69b28c26a5f86005118494000288ca708a97e18014455052c30020e0800041c118f808dee0010046f700089410a04a518514bf0c00a4c28a00014955030020a082f4e5042833a01500c008182150c046f3000b9411fa865b035daf9411fa8a746ae4a08fa80e76601b871c9411e504d028e80a58600418400020c231f011bac002008dd60010040da3401520c0081082dc4103093401520c00862272c046e7000d0d8820632d86b9ca1b1040ca6a907014f80aa707014f809518380a7c054f8380a7c054e8380a7c054d8380a7c054c8380a7c054b8380a7c04a441c053e02a8280a7c05468380a7c06fc49fb3ca42b1a37278e8028df5068442804ebfa1a000008bc08005d9c7cc8dd5caa28a141ae105d9c7d49a0000268800004e8400004cc16bd0c31c58e04e840000263020da083d383e729cc25400026c3095000098830935e8618f6c7026c284a80004c2041614d041e9c1f0474f9581a420f4e0f9c9a709500009d0b04192107a707c117ad988c4864841e9c1f0c76d9874487f4841e9c1f147509500009e230858d52c0c64d601e31aa58194b84a80004e46102886aac061ceb28146b9206326800004c855425400027c20d76c6b9206529e200001496bd0c31c2c7029284a80004e841a4d0d7480c39d1819471ae901872db73800013907348a38d7480c0474d8c98d7240ca4d6db0467246ba4061cb6d98a339235d2030e7401c70fe0c64d36074b6387f0652f58224d0c17c0c39c01cd238a305f03011d6c0ef0d722b036228d6d928e57842c4d34db6bd0c31c58e04f10d7a18638b1c09d0b53b0e204b6f400004d10000026c229761c419db0297610d68a75b04185f220934db02185f22196d8260342f910ceb6000048840c2394849adb034bf08e5232db409df8472929db18aa77c21830e0808e9928308c69a359af430c72c70258b075b8cd024d6cdb66d0e76e334196d9b66db2573b719a14e859d6fdc42e2e1128845314242358318ec31eb7721e78494842b0a03426b0638ec31eb7721e78494842b0a03c2db6d995a1c7618f5bb90f3c24a4215850221d4c0069e402879801a0016770037e02930068000cbd004fc0515601a00032ec0100034f401f2052c0680059c4008001a7600bf05581ab60c00423018c140001dd40270682d818008c40c4280003fb0100233b800461a05c4300117810436354502e218008b4083668ab5c0c00144408a272a000133067bc8a94f000029329b5d8c00149129e000053844c80004c4193a7f26eaa0139500009f0e533cd524013200013a16e9e93c04e8a80c0d278096d894e8ec6000a48df3834c65653a6d8408f09e065b613608f09e0a6919070023608066714d68d7060009f0f282b114d150366180027426e8ac4d525ae06000a481b30c0013616ac56204e806cc30004c8583058812d3156df00164d002f040345c016cac30588338d9e08068a803078c30588539b3ac3040af14e801d528b34d0157c00591400bc100d0f0057094a5812a4ad803001497c00590c00bc100d0d00690a1b69b84c73a021436d3fb898116c333691f286da7f713063ba2800c3404600011b04d538a3402300008c8356a734d0ab2800011704515b23b670254900000a10b5c0c001421000022a08000014306923b6702746ad703000531123b573c196cd06451f0dc063c803404000a226e8e3b573c29d8c501000292c3f8cd5de01ce8d42476b26832db40688e3b593429db0630cd642580e75b60f800b1380171dab826852db00680866ae168073484100e52019c208072900ca1040394806308201ca40217e95a00e038a1a0010873468070c238126a3260000a22a8941aab8611c19464c00014900000a480000298b5c0c0014c428ab8611c19d156b8180028882adb1611c296360d2b18e1611c29d6c01b6b8615ef14b36d0565820aef01cec0acb0415fb1004740002f3d068005a2f6173321a002ea2f6173523435c180027c3ca6429ebdc0627802f800b0380178201b4402c81545d82cc72686b830004e8400004e8494c853d7b80c4d005f001605002f040367806041545d82cc08a98ebcc85317dc06cd00aa6040312c0169282083fcc4a31b75234441504107d212ea82c68b1c55177017fe00b1535dc05ff802c54977017fe00b1515dc05ff8023214f5ee0311c01629cbb80bff0058a6aee02ffc0162975017fe008bf9896f99f762dd23a00c5c4031140101041fe52728c6dd48b6321545ee0310c0127fe083fca4e518dba91d02041fe4e928c6dd389a01e64298bee036080401041fe4e928c6dd48bcc85317dc06bf00b1545dc05fa8024c7c107f93a4a31b7523a0181ad7300041205215f050b9835ae600081c0800040e0400020e80ad83001074044c345b060020d80b5c30004841116c50c18d000020c80b5cb60f0012e15b01800970ad80c004a410b3245345b060020b80b5c30004a840000950aa000049c1012c93505405ae5b07800930ad80c0049840000292b603001250408e52404eaa02125b46c2529ad9830014994e115b3c60029202965b46c27408c9768d8cb008cc592ed1b29d00716651a2d83001024040173369a0135b260020380cb42b9984b4026b64c0040501dac2b998cec0ce6c2b9994e80004a3401c470169a013b28e01096800c651c02330b9651c0253a136941a48a1850c1b4a1a2d818008b825b0300110810b23f368246800008a82a5000047c103345b030011304000026c2b6060023a081b456ad818008882000088822b029f69b3b62209d067a40c133ba0490629d01066ca6b0139746dad601cee86c2700c195d0d8ce80299a50d0002c8d048d0125b26002120c682f82c8d149ac003c1f872340e5b0125b260020a0ce240fc391a073a000250d00e009468094025355003b80b5480000a4ca9800014901364c02dd00c9b40212d6150a3949b40233091824da0129c046df38a0119d00a00eb6834001d906b0c8680c7641ac3234d7060009b0b2802ec7c85603935503661800264285e9763e42b0022a4c22600014903661800278a97a5d8f90ac008e8153d2ec7c85600c5b6046249e9763e42b00a3ad80111ec721d50fb80751e26b604868447b1c87543ee01d4042d6c00e68447b1c87543ee01d40c3b0c139a11f3d8e43aa1f700ea0a1d0e0341c8698fb80c820113c0d07b70018fc027836c503c29d30d0000464103e180008b409d71a00008b824a000004560533400011506327c3c0004f103e180008a40a7515193e1e000268800009a2d0b69fa9b193e1e00027200002721cf2878274026f29a0b600c0050849430eded6ae8030014c454bd08e5e09db6b600c005113551803801444106e8e5e19ba00c00525913c72f0ceb63662b1c84d04b6366d463909a09d01078a1a020f14681942d8f14d000000990ad8060026421e31e6ad801800ace800455d00089631e04eb6000009a204ccb19b3333b000004e4021c319b3353a01bf9ed358d9b15c6fcf04b1b36d491bf3c13a00ae128681013508246808ef8420a4f4fc46a71340542da5f084149e9f88d522a4ad803001491434be108293d3f11aa47401c9e11064f17f0025162d183d49e11064f17f00251a384d1a9e11064f17f00251e3a1601b3828b980d0001d280ad8c003a50126068e4001d1808b051f3068f4001d0809cfc000812023ae1aa28e4001cf80800020380931a000048c11e80039d0139f80010140493c53405b180073602a98b880662024b4ac49679ae64056c01800a498100cbc056c01800a62b600c00518566eca7809d00294d0084a13b29a0119d000655472258100c9c0472ecaa8e4ce8000038f0102a95b19895f95b1999d0f1521429bca34000009682000048e05cb31ef69aa8422e7f80012b061173fc00091409965238d78254994f0000292108b9fe0004a41845cff0002430200000a10c9e38d7867406b018e35e1966db6b6006002b3a32831c6bc53b6c0604031501411411862a3239a422e7fc0009cce1173fe0004e61173de0004e4044bbdad0845cff00025c308b9fe0004a4149ba16f049a4a108b9fe0004a861173fc000938272ba16f0cb40000298aa01372cae85bc53447401832860b78a7606c25a590b78a7599b6c237c2de196db6cdb08cd1be14a025ce8423bda3460ba477b4d1b0bc91bc12d83414979237867649593e8de29d041bbda340468dded3580be8dbc12d0a4be8dbc33b1108064408fa52c8fdaf01ce848a5068052294340914a349408c04b05049a0000278c658000278812304b050cad801800ace8cb1825828a650c1582cc8e74082d15a6b316c01800a22a8ca5828259b6c5d006002921b8f94b050ceb36c0329616e4cb6d818100c904f2dca585b953a46a501a0c5c4031410935281a00a079ea120d01879ea121a018bd879ea5235b60451fcbb0e6a8044d60317100c616aaf4b60ec66265cec11c0216db34495e96c1d8cc4cb9d82380c3b0195e95c31d8cc4cb9d8238143adb01037a5b07633132e62488e030b6d80a1bd2d83b198997312447018747803401806802cc06804c0d0c800b620122055bc1a110564005af008000407805e1ad0a0000113c04f8582c6800012581847000092c08000044d01000009740acd844c00028c2ca0e29d088c0002b3aaa1430000a108ee2c2eb9e0c000aca1430000a627222c6edbd00523c58dd80000094c080f6cbc13a369400012f05548512ceff2b69c00012d0653c0000a4ca78000143814a7800014c6590bfb740b1ffb581d590efc13a008f7fb581d237bf827455cf0c000a2232515c1c60029a0d2914d5508980005261173cf000292324b8b0c0052c1844c00028c241e71aee8a8c92e2c300149061130000a108e764d7549011e3235275b6018591a92db602e528591ab3a02966bad03936163526bfdb4b1ad3a0000111810938a35940538a686cd45af539ad800001445b7bf6702763039773ab38334944002320ce510008c831944002320c82001190432510008c82865fcca8cb46c6462001170513ff69a303a229ff04b6093a29ff0ce807951a000e38e449a03516c638e3932a22dbac638e3953b012da96b9e3953a050611c71ca9683ad4108e703239db0a768211ce06408e81a149b286b8a024863612344a920001250794752431b09340000278b9e3000278a4800048c1000013a12a22431b1973c1800159d00000894089511218d94ec000a889e856c39d2480004a8459c90c6c64d06000011f045339218d94b300e05691c9ab46c04742ba486363268d845cdd2431b296db604b1d375230d873aa5074257acd8c8d0000126173cc000930845fd3758d8726b673c3000288aa38c1cd71c296db75030002920ea30c19ae700e75b300543066894e01cb66042183344a70011d30cf5c7024680cf5c7024d6db005248f5c7065b3034f923d71c29d00d5434940eb89ae8d8456c428c7c770258c22e7ad88518feee04b1049f135d3580001245cf30002488122c46a4b708ad88518f8ee04a61173d6c428c7f77025209ad588d49d04bb235246b618445d91a926b6c02597646acb6d80b93965d91ad3a02248b41a0898c4a2321a1143a3e4c6251291a000025c2e7980012e111f263128949a01ac4b4fa461310e5a0000005113b69f48c262023b1b046db40f523098818e800d3e9184df2045a0095db4fa46137c831afdb4fa46137c851d0992a461310e46b18b992a461310e4d1500a5e64a9184c4045b180000292997992a46131031d0065e06e548c262062c6362d94828b9dc46ef54d88a8320243af00340ac01a0b00d3c14380d542800071a0261c0d00007cc0b1ac001f3020001c5808e0d010af4000f8811098687c300011f0608001ef021f71a4a000011d05e8001ed02266800009e21f0c00046c1820007ac089d4569c400381010c69fa9bc4003be0473c62209d1ca0883c534000009d09284d23cd688c9f0f0001361542725a47813019691e0cd2327c3e000293193e0f00014905663cdd00222e44f02581b01ce75d0813a04263cd340098a933c096c005675499e0ce81339434014ce51a026729aa80941eced52653c0000a480939e4e09d01013c9c12cc69c4003b410c72827938673071000eb04728278aa229d000074822cca068028538a7cb239068081e94e29f2c8310d017c3d29c53e590a235b0117bf0f4a714f964389ac1a8e2d77e1e94e29f2c89163400000a221969af0e95c5791202c760271c35e1d2cb55e4480b1d6150e9af0e95c57b6a4058b6c00000a482665a6bc3a5715eda901a3ad809a6bc3a596abdb520345b6d81534d7874b2d57b6a4078e80301a005f03400f068634600119064518680c88c0022e0962714680c88c0022a0a2d4e69a1f018000a22a800011304a5688ed9c097c18d1b000a4b1a060014931a3000888231a06001461616e3b6706741563460011e118d03000a10c0c76f758654900ec76f758a75b3018edef5d4a5b300d210cd6d5541ce8023b551119683c371daa8894ec66b79110e7401b2869281e0d1b68d6c4e64298b8f70258b5f089cc85317dee04b1049c668d849ac0000922f83000124402b8cd1b196db13990a62e3dc094b5f089cc85317dee04a41344a3346c67403b79b091ad804432c36bd4bbbbe554c2e62c909adb00b86586d7a97777caa985cc59616db3075c383060b0d417fce2b587b0186874c9005c5c0150e001a746012638009d1804e2a0027b001a1d1804e26002004e260020087060011801a075e0138880096600d03af009c3c0058bc0437f000cc0341b40280125f8008c0680001c6b0027460125e8008c0d315105634c00212403240a3380550c1a97210040414b1ae720084700a5c840108e01525eec6008082000103c052e4200819400ae03143400021c20001034058d3000845008000422804a7c200438400020630021483346a5c84010a14b1ae720084300a5c840108601292f76300428400020580a5c84010308016bd218126c6740001446139452ef4200a22ab9e951d18f0102405497bb18020c2e7b1a951d1ef010820173d2a3a31e021040253e10020c2e7a547463c040be00602d5e90c19466a7d420052613945497bbf180292a78420052653845497bbf1802929721004085ca6352f3a3de020fc02e525e7463c041f805cf4a8e8c78080e0200010217292f3a31e0205d002b376d5e90c29d12e4200862e531a979d1ef0107a017292f3a31e020f40273d2a3a31e02028080004317292f3a31e0205b003376ae3c21852d12e4200822e531a979d1ef01076017292f3a31e020ec0273d2a3a31e02018080004117292f3a31e0205900267357384300e79e951d18f0100405497bb180212e7b1a951d1ef010720173d2a3a31e020e40253e10021314a1cac700848282d5ce10c00475cf4a8e8c78087c0b9ec6a54747bc041b805cf4a8e8c780837009cf4a8e8c780815400b8e52835ca6352f3a3de020d402e525e7463c041a804e7a547463c043a069fcad0d73d2a3a31e021b0230ae7b1a951d1ef010660173d2a3a31e020cc0273d2a3a31e02051002697e5048d651152c6b9c8020c40297210041880400004820400021902972100409e0060d7a5f9432680000990800009f0c25400026429635ce40105e014b908020bc02000025e0800042e052e4200813400bad7a5f9452a4a69539e747c7809d0ed2134a9cf3a3e3c04e8400021502c6980041680400020b402052d74be501ce340600159d644c0020ac0283bd311f01c4b002ca5aebefca004794c6a5e747bc04148052c6b9c8020a402e7b1a951d1ef0105201634c0020a4020c452d7297a50011dd52c6b9c80209c02972100413804000049c1000083c098ebd2fca293538492a73ce8f8f0134400020d02c69800412804000209402031ee97ca0396dcf6412a3a3de0208c0338492a73ce8f8f0139464953e1e180272a2d8c7ba5f28011d18d3000821008000410804170677e5149b09280005185952c6b9c80207c0297210040f8044b9080203d00282b84ef94072d2a9651ce40103a0185140002842a390802050266be166d06758d018005652ca39c80206c02516f859b429deb4b28e720081900c28a00014454721004020581b6166d0a76c97210040b805811050b4165a00e74373d924a8e8f7808150083242cbe6832da591739004098061373d313a3c780948f970570fda01ce88a00008482c6980040880400020440212ca3508a92f778c012e14b1ae720080f00a5c840101e01000041c15e65b4d5508a92f778c012a12573d904a8e8f78080d009d04a8e8c780828262b791609708ca69531ae79d1fef014c6309c9cf6352a3a3fde0298ca708a92c6bddfec014c58d03000a62e525e7463c04058052e420080b00b9e951d18f0101601000080b008634c002027002d14dbc8b0ceb6db94979d18f01012014b9080202402e7a547463c0404804000202402d98d3000809400b43e6f22c32db6e531a979d1ef0100e014b1ae720080700b9ec6a54747bc04038058d300080700b60000808c00b0c2f9bc8b14eb422a4bdde30049173d904a8e8f780805009d04a8e8c78085095bcfe58658373d8d4a8e8f78080300b1a6001006010000201f00269b79fcb14e92c6b9c80200402972100400804000102155e5b468dcf6412a3a3de021f80862ad716093434b24e720087a021927ad716196dcf6412a3a3de021d8089a455ae2c33ae525e7463c0439014b908021c80b9e951d18f010e4079050c69800402a005a8dc96835ca6352f3a3de021b80a58d739004370173d8d4a8e8f78086e02c698004370100001009801630df6c90c86b94979d18f010d4052e420086a0330ae7a547463c043501000086a0218d3000804400a1843fed207235ca6352f3a3de021980a58d7390043301000025102e7b1a951d1ef010cc058d3000866020000200f002b63087fda4011365184d8df3000a23092800051194e11637cc00288aa9702100514173d8d4a8e8f78086202e7a547463c04310128ae7a547463c0401e005e4ad8c21ff6900c528c26a635ff6801498494f58400a4ca708a98d7fda005254f08400a4a92f70630050c17298d4bce8f78085e02e525e7463c042f0129e108014305ca4bce8c780803400a8fe56c610ffb480a3a292f70630050417298d4bce8f78085a02e525e7463c042d016aa78420050417292f3a31e0200b0032656c610db48022d292f7063005385ca6352f3a3de021580b94979d18f010ac04000014454f08400a70b94979d18f01004801348ad8c21b6900c69297021005285cf6352a3a3de021480b9e951d18f010a40400002942e42607563c042901297cbb18436d2028eb5292f7063005185ca6352f3a3de02138094f08400a30a2b630820ed2018b510000288b94ca25e747bc04250169551e74063c0508765922b630820ed2028e1e9d4ad8c2083b480e3a1ca6492f3a3de02108089f2ec61041da40516e7b20951d1ef0107c0589ef97630820ed2038eca309b1be60014c61250000a6329c22c6f9800531d4c54b1ae720083a0297210041d011955075a6528c26c6bcc002b309140002b329c22c6bcc002b3b28c28c6f98005118514000288a5947390041b01a0400050413f4f2aa0eb54ed80000292ca414400292729303a31e020c808867155038d1ce825025f570eb54b4a800005185ca6352f3a3de020a808000014c5ca4bce8c78087980311f2bab871a39c00002842e531a979d1ef0104c0400001445c8635333bfde0209808d8caeae1c6811d800005317298d4bce8f7808220207cad8370e3408eb6c9641ce40103c05ca4c0e8c78081e02257454471a396d9899210040d0113162ba2bb338d063b28c26c6f98005118494000288ca708b1be6001445573d8d4a8e8f78081602e7a547463c040b01095b723ad52946135258d7bbfd8029309292f72e3005265384549635eeff600a4a92f706300525ca6352f3a3de020480b94979d18f01024043e56cc8e3473a0028a57238d1cb6d805a48a295c8e3408e98a97084012081085729303a31e020180a60840100c0454c6c22c6e60012106114b1aedc8025e0c22a635fda0048418458dcc0025e0b94c6a62747bc0401014b1b17200802024ad314d540000970a5c21004b4153c8400970800012d05ca4c0e8c78087c0a6084010f81225a66a90000149953000029308b1b98004a86114b1aedc802560c22a635fda004a861163730009582e531a989d1ef010e814b1b1720087409392699bb08b1b98004986114b1aedc802520c22a635fda0049861163730009482e531a989d1ef010d814b1b1720086c09018d3012f5c22c6e6001270400009382a7821002a8b1a60010c81000086409512831a60676c332826aa9829db6f5b19418e516a9db6db028230c041a39d4b84200970f2b94981d18f0108814c10802110283c51a7292f3a0c780950b73d8d4a8e8f78083c0b9e951d18f010781373d2a3a31e0219a00c8c31e69ad6114b1aedc8024c28458dcc0024c2e531a989d1ef010681128b863c096800005118452c6bb7200910a116373000910b94c6a62747bc0416044cd70c7833ca4bce831e0258b73d8d4a8e8f7808240b9e951d18f010481373d2a3a31e0218e00cc92147813a8452c6bb720092308b1b98004917298d4c4e8f78081c08d78df3c197292f3a0c78094b73d8d4a8e8f7808140b9e951d18f010281373d2a3a31e0218600cc968df3c19d29e42004ac14b1ae720080c0ac520c51a6114d5221002520964b0669a6000013e1354884009382cb2b2c1812d2a0a652c3f825ca7db838e8652c3d8c12e53edc2476a7821002b3a229619d709729f6e123b6d81254b0dc7098c8369c0163a04b0db104b94fb70716db3073d2a3a31e0216200bc04b0db104b94fb7091d083025ca7db8089ad8961812e53edc0c5b7ac0000922249728401245cf4a8e8c780855802f012c3025ca7db828edb0394979d18f010a9005442592c84b94fb7071d3004b7067db8088d3729303a31e021891ec12dc19f6e0a269b0da4587b04b7067db838b0ca86587b04b7067db848e8740509d015cf06b181400020360080000426c01786a9e42004878040002032008f028c6980042640158db1611600013381385a85000046f804a82a5c84010990054b3400004e4184580004ca0400004ca0400004e60400011ba0129e210027302000026980a5c84010970057315aa9ac26c0002630338000137064964dd72008db00cc40004e2059695592f337455380001350693900046c8054f042005519880009bc0b2e265cc04ce980000acc28c00027e0d200004cc19259475c80235c033a29f88400acd040004da0674c00005719d3000015219f747cc04e884d80004f419c000098829880009ac0abae8c1cc04edb53c42004d2040000480804d41263d404cc20004e8498400099c0c26c000272095378c40099c0e94d9404e853c108015449259375c80233c02ae9518404f9e8e98f80e890041e8e98780e89006820002630389951840cc1cd453a78f81085007485180004cc10abf4a3930819cdc3ca3930829a040009c885180004f858d5c7261053b08b00009d0d28000118a0125c840107f0054f14d00239e6b453c108015c6440010f201d552210025780a3719e0274044c78cf033b6644d31e33c14ed809afc71c04e811200045c8044d1a29a25000013a1000045b8054f108013a10000136812d634d6a240008b50091fac6813a36120008b300919258d8732009a4093ea953419cc13f2dea9a14eb00a411a04a6ff046813ada8a91000431804a910801264044ede53400002660853c840092e02d58b6f6b600002620a440010be016aa44200495012be59782760363faaabc33ad92200085b0089452c1e704a11180005674e7a54740c7809b8254ca583ce19d80cba951e714ec0252c1f95aa740000226c02000013104eaa879c32c3249651d720089900b2c775543ce29d360000897008b0ef69ad86a998615e096b60000014445d8615e19cd807476615e29d360430812d32d8548840096c093b0c204b54ea8a9100042180410aa9108012c81216494d000013306116000133052200084100800004fc1548840095c0958a4b5088c0002b3a4a000025502a573d2a3a31e0208200bc4b8848269e08400ae26d394979d18f0103f0062a5d5d9219d032ea75d2453b305296a5d9c53a096f0b04ca98d9619d29e420049204e525e7463c040d4015294d0b44e52c04b4ce94aa91080122812d514d6a600008ea02ca5aa6b1bd9d7655404e3a8972aa0674013a59ed0258028a59ed027453c42004cc1000046b01314c514d15492c9bae4011a4055310801310495556c5354952720008ce02a78420052553108013e100000a636fb45013a0a9884009d0ab41b45012c29e210026c21a26f10a01361368368a067453c21002888ad45b1404b0d5408400a4ba93e026da005d6f45b140ce86000026880392d8a065b0141d1c96c5053ad9522100258a7996d35b0366bc8b04b66127d791619d8470000908222922b42a5c840100d005e979968d422e7a547478f012e173d2a3a0c7809708e7a547418f01258173d2a3a0c7809382e525e7463c0402c01730c12f6464d42380004a840000950aa00001250400009240a5c84010090054a1825ec94a1173d2a3a3c780930b9e951d063c04984000029239e951d063c048e05cf4a8e831e02460b94979d18f010070050c50c20f6439d6c55b08a287b0a7b21cb642260001496c20ce287b0a7b2023a008a18cb94f64045b18251c50c65ca7b2063ac4ba2906bd9091ad86e7a547418f012c5b9020c4824d6cc6e7a547418f01245a941062432db6d812e5941062453a00064b46c22c00027434a1c81241269b426c00026c2d4796f20490cb684d80004c840000144752fb790248a762420004a84c6f37f901481ce9b20f2f204914b62420004884c6f1cac80a40e74c0ee08124326b6c33398ee0812452db0ce831dc10248a75b1e29cb1adf28000025a095114d21130000a63a800009d08a3a26b6da1430000a22d2ac71a2027614b5e3440ceb6db0254618d025bd60531863419db6c14230c38a0ceb660be1ded35b66a14c2bc12d98d4ad30af0cedb00695a533578a75b02a61025a65bd60ce94b4c204b54ec228a304041a39d0194a35b1c395a69b039db0a504b6c6055aed852867400010c810c6980041c80561b08a58d76e4012705c58452c6bb720097823c573d2a3a31e020e402f38d84549635eefd8024a0a9e4200494184549635eefd8025a0853c84009682e525e7463c041b8054e38a6c229635db90048c100002460ab08a58d76e4012b04000012b05cf4a8e8c7808350095b1cd422a4b1af77ec0121054f21002420c22a4b1af77ec012904000005254f21002520b94979d18f01066014dda3809d0aa60d7390041e04ca22ad7d382508a58d71b90050862400106814229635c6e401491073dafa70ce88452c6b8dc8029881056f32ce19681a6de659c53804ad21a33419d00da19b9c3284549635eefd802528900040606114b1aedc8025212e7b43060ce812885146b84549635eefd80258814a08534d708a92c6bddfb004910c568214096c6cc39cb6821419d008ae525e7463c040d8062b6a8d25000025c20c6dba69b260d739004141000013c41c998c5a25e800000930b94979d18f0102a0138b318b4cecc062cc208b54eb00965cb449ad9984a8cb2e5a65b33628a32cb9699d60f9dba34c9835ce4010c40e6972b449a3224001044254b4b95a65b6c61dcf2d2e56a9d460a08db5683441000210808e86dab43428290400083e0241d737a8c8d00000906034a00010740522a5c84010f4054a11d737a949a000012040400004d8400020d8094f108013610000137052e420087602a49519180002b3aa7821002b8800009a83a84f496e92100025d0245ea644826420004b60485830904edb000009c92a73ce818f0139394979d18f010cc0544f0dad13a000012b812952592d35b00001361d412c96b6f5d00100288d020004c84faf929209db60dbc0af929219d6db60792b6b44b6d834cc95b5a674000024b02a7884009c83229cd0a92b2aa6210026e0f2aa6a48000053100000a10a9e108014954c42004d4100000a50d27a054c42004cc1659d456d9800009882090b7a9b49e0001208104e22b409b456cc0aba821589d55b00000990839e951d18f0105405e308ac29e10801490000029317e1375b00a44e135b3000013902f261013a2942594d6da89880009b0971df0b04b600000a222620002643aef1df0b0ced866c2f1c9542c53ad83a1ca98f80e1c073e96d6d809377c2c13ad806e5b4d6d863c096365865b61b5204b1b2c33ac6132304b0246b198a24718258326b6ca8a573d2a3a31e021702f31c71825852db29e10801490a7842005185ca4bce8c7808540a9dc61860ac039d6d81ca4bce8c78084c0a90c30c1f96072db3402186183f2c011db402186183f052018edb6cd9608618608db0a4051d6d986a430c307a0d1cb6cc02186183d06811d600010c598cd5412c29346311f466d42b00e58d947d19b50ac039d05128342c68b436114b1aedc80246098a073d2a3a31e021a0bca71441236115258d7bbf6009082a79080121040e525e7463c042c151669c510c9b08a58d76e4012e1000025c2a81cf4a8e8c78084822d669c5114a115258d7bbf600950a9e42004a84000002927292f3a31e020e08db594a2881ceb6c3d4b3594b75881cb6c394d4fc8400a23b46b3594b7588023b606b4f394b7588063ace68b34b7588022db075668b34b7588063ac0d4ce0e288646980473838a229358331918e0c510396db062b7b231c18a2008c16de024a50017adbc0494a002e5b78092940058b6f01252800a96de024a50014adbc0494a002b6b012528009faf6ac6b4e251441072470074bdc91c01d21c90c01d26d76b555520d0b014c1d3c38901a951d03c03824016352a3a3780704802710cf74f0ea40dac14000703802c6e000e0700427941b0800085202e86000429014a8e81e01c0a00b1a951d1bc038140109e50d83dd14a8e8f1e024a0ba0a0004941845cf4a8e8f1e024a0a8ac6a54746f00e030058dc001c060089415a27946c1ee8b1a951d1fbc048c17418d5c002460c22e7b1a951d1fbc048c163430009182951d03c03804010001c02008634300094602c33ca6c1ee8a547478f012105d050002420c22e7a547478f01210400009082ab1a951d1bc03bf8058dc001dfc02000009420210a7b507ba2c6a54747ef012e17418d5c0025c308b9ec6a54747ef012e16343000970800005252a3a078077d008000efa010c68600127c04470878275f128000a22e8c1e951d078f01445583dd24a8e8f1e02542e9280012a1635323a378077b00b1b2c801dec023a4233a84a537c58deb000a4ca6e8c1ec6a54747fbc0526536370c0029329c22e7b1a951d1fef014983dd36352a3a3f780930ba6c6ae0012614cce81e01de40330801de40252c233a84e907ba4951d1e3c04885d2500024431928e847808360247c119d465b5583dd36352a3a3f780962e9b1ab8004b1074bdf0467529c6e9b1ab8004911122fc219a83983dd36352a3a3f78094ba6c6ae001290d61fc219a839d0e158d4a8e8de01dbc02c6e000ede01110518d0c5904001228131a991d1bc03b68058d96400eda01217354a0000131064100048604c6a64746f00ed60163659003b5804bec54f85f1140005487495d0003b4805d0c00081a02c6bb200769008a5f66ef55000025e080007670083c4b68d027618129e74d06760096d025833b6d08001d84030800080a02354a5978275b74000ebe0131aec801d7c0229e99ac5200004e584d7674c04e8742588010f8124f14d6a1946c573cd511680000142124f59e0276d800075500809c984f033a1881ce7809660c3c9c39cf033a22aa9e025cc20074d00eb0000248800074d0083c4eaca0276c604eaf35833af1400d4a3595c5490000968290400e8e011f268a680000990800009a82f8a8000990a480004ac14820074500916cd353305b00002520c200074300c200020703aab94b69a0276000049c1296d35f8676210001018152da8bb0ce8d903cd34d0cdab729473404bd3000005116a1947340ce36db65e1947fcd0a74314a39afc32db10ca39afc53a2480004b1102cd34d003a4e29a025814938a6809d6cc6bb20072b0081628d6d00801ca402618b34d62ac269c31604b64a6e831bae00149612e99c3160ceb029c3fcb065b607c48e1fc31c07325b38090d40062b670121a800c16ce024350017ad9c0486a002e5b38090d4004c6a54746f00e3e0163700071f00905bb96653c0446a54740f00e3a016352a3a378071d0082acea120d714216615d00038d8071053102eaacea521a7412a3a28f011f0400011505d04a8e8a3c046205d06352a3a2ef0118818254744f00e32017412a3a28f011bc04b0ff0f6b9a8044680001130400011d04000117816346001178174000e2e01000046d01228ff0f6b9a80c4d1d04a8e8a3c046c1000044417412a3a28f0116817418d4a8e8bbc045a060951d13c038a805d04a8e8a3c046b013f947f87b5cd40a2e82547451e0232080002320b1a03000acebe00071300ea92f947f87b5cd40e3ac6a54746f00e2201637000711009eb670121380084be51fe1b96b9a82476d8012f947f86e5abc071d158880022502d43125f28ff0f4edcd4123b888002230208c5f28fe1d3ec940058c420580c9e5057c3a7d92800b18900023e0c58d380047c124820d25171004774563460011d05d000382805b0527745a1a7412a3a28f011b05d06352a3a2ef011b060951d13c0381805d04a8e8a3c04590130dfed10c8d388800232083186ff68864d1ba124a8e8b3c045c10641c1bfda2296e220008a821377837fb4453a7412a3a28f011305d06352a3a2ef0113060951d13c03bb01173b45a1a0000444163460011105d0003b90123b45a347412a3a28f011e17418d4a8e8bbc047860951d13c03b701106f9d44326856420008d0928c7186f9d4452a4b1a06001499080022c2000014c4a38c37cea229d6dc8400112154630c3d3b10396d800011c580a430c3d3b1004744c8e81e01d680b1a991d1bc03ad013186b99d881cbdd44c8e8e3c0465eea31a991d1f7808cd1323a27807560216a430d733a50b063b50a1d04a8e8a3c047e04e986800023302b0a1d04a8e8a3c047a0531a000012481d15d0003a501000047604b3400011781000013b0495cab98ad0aa54740f00e8404000742020a7e66d00400288b6cb270710138a00800525b6d927f4d42740c6e000e6c0401dadad6c008472b04edb0a10452b0ceaa09404aaeb59480000a4d0040029882323547413ad830531d04b6c064bc14c04d94eb600549f5096182685527d4675b6a1de535b73020013440eff04e9628a5b6000013931b800385010788be09d5940e75b0004e967ea526b6cc1f7413ab7d41cb6cdb6c6737413ab7d4023a60c7d9628646b301e17636cb281c9ad981d6cbb1b65940116db64c8e81e01d70216ded97636cb28063a74000ea812f4b14121a09df4b14323401f77d2c50c9accd2a3a078073c08000e78104d3be9628a5b181736d3bd2ca073ae2b820072c0b1aec801cb02586800008a834b04a8e89e01c90231ad146800008982000049858d0c0024c304a8e89e01c70235a29a158ba2007140c600011104c72569aa4b1a06001498ba20070c0c600011e151c95a6eb6c686001244c6bb200704098dc001c1020d0481ac096d8d0c00252635d9003bc16637000778201d240d60ce80000890c12a3a278076823422cd1a64600011c4c68459a6b634a8e81e01d20812d09604b6c02eba5a12c19d6346001161657c000e5050d1435f04b1aef9004485f04bb840112183a2007182908d3468df04b24ef9004710cd08d34d1b2230008a20c45a134096df04b24ef9004644dde84d0274018a1d6d0d603b0d6091a3000ec22feaf0089acc0503b08bfabc062db6db04ab140ec22feaf028e8c068580a38c0d72050000f0900418346c140e186930a00008b202018d7c0c0004e8695450000457010000f0300495b7809c680119aa930800455017ccc0004d86610002660cc2003c040123788aa4c64c0001492610008a602f998000990cc20004c41984007ff0094bc45d1f3300013c66100027c2289e26b6c00004e8400009240bd484e4e2027600db3935828675b000012281000082700901b4a69b104000825008e415b5ade8000090408000411804148a5a09d907e00041080414ca7ed0cec65800027c3ca000040f8042894d548cf00004e85a92a310a8b5498c98000292467800026c200000a22000014c52f84441319180002bc246780002642107844412a4e100205c0210b544412d021e88882581f6f3fb2a88a74940add169a4e00004f103b2cd9104b67000026881d259b2219c0b948b0888675b053b644126b6d8269676c8865b6d8529676c88675f0600025e0f8a06349040022502f9300012d0794464d14d2524100088c0be4c0004ac1000013a1116cd35b00000a6268a8e72da6809e5b659c1996db5f067580364a39a02586093ca39a0674947c98000970a078a69ac9a00009e2546968e28096192b3da38a066929b0801221113647140cb40c71c50126b6c0ce31c7140cb6d828e31c7140ceb20fc00084a023b4a34d831ed69a60388635a09660a08635a09d0032d5a1a00828eccb568d0a14000025f02314675093653c0000a22a8000098c092d2800041701714f118a33a8ca53c0000a48000052400004c2040000298be0300014c4000028c2000105404000028a0a8231467519d000013f05b2500008260208c5fccea52c8cb00004f414e5100027a085f18bf19a839d6c00004ec1000040f01e508c77acea52d841f80010340468f8c73acd41ceca7800014c75000020580846180b3a94b72a600005111a34f8c300e6a0e674840080e022aee180735073ac0862f40735072db30653d3e910ce800002742f80c00050849433456b7aabe8300014c4b1fcc1413036f3050cec20ace60a19d6cc32124a4504b661b50925228274e51451dad14d09400004e8400001330473569ad6d8a851ca6ad0279412d6833b6c3951eed0674605d5c36812d829570da04e86a67569a6b60bddb4096c62676f76d0675b9400012c726b4d35b0e53b4096c36237794ed0674cf8a35b2518a907c535b6e4c98d8e72009e27264c6c739004c4139d33e6bd6c00004d1000009f085a99f02706135b1def833ad83b9b45a6b6a836c69104b600001496c12b634886758c115779a4432c60a7aef3488a7583fb315a69b0d990a096d84d0caaa3c8afa80c74034c1a4428061aa2e8a00008bc0831a000009182529c668a68d400009082000009b08a79a6b6d9100012e19040078e0225cb39a02692880044e0672880044e04101c9374d80fceeaf04b6d9863f5b39a0274000012c43a71b4d360993d28c12d8c0fb6cf4a30ce8784007e409da51ad863dad35b021431ad04b6c0a28635a09d00a5128d007fa2d35b0a92d293a3fc8825b129e000052653c0000a6329e0000518493ae3fc886741464ea4432c042ae32752229d3010e32f322196c2b632f32229d49b24743dc95b79f7815b14005b628cfbc8865a0166a50d010f9b5091adb94514e611f36a326b625000013a1000004cc118611f36a52db1aab28ca0823cc541cec0ca4dc23cc54023b6c0a5dc7e951c4063adb01e187c86a8e20116d8652187c86a8e2011d6f527d82a8e20e4d6d8187d82a8e20116db03c30c3ec15471018e8784007e227297a8e20e4d6c030e52f51c4022d984c30c394bd471018e8c0d01a60d0e140c3494c5b140758d0000258c2380004841845cf4a8e8f1e02420c2380004a41015e6800012440000970b9e951d063c04b840000938202f22a5308e00012a1845cf4a8e8f1e0254308e0001250409a3a175b026228d6c0988a6b6d8368ec4d6f5b0a39c76204ed8e71ffc419d6c0763c51ac020431e049adb01420863c196db018e78410c7853a041c51ac0741c535b026f88735ad80a7c43813b01032e21c19d0166a50d021f36a1235b2502510e0e86cb42584bdcf1e2501a135b8cb00004f1022e810e0e86cb42584bdcf1e2501e16b6000026880b85021c1d0d9684b097b9e3c4a0443b6db6c57c18121c1d0d978584bdcf1e250221d0221f874365a12c25ee78f1280f09ac0754087e1d0d9684b097b9e3c4a0442d81474087e1d0d9684b097b9e3c4a0443a2d800680124d002e00349f0034000924801518fc04924008c01a016601a0359808ad400660341280a3035e2001e460084bc5003c8c01383595c56b8c001138138525e2801e4200e502ac61a97a080224296b9ee2008940a5e82008940ad307e2802242f1000f1f004000115052f41004718059118a3400011c400011305ae300044604000111812e108008e2978a0078e80200008e10085a8cd352f41004514b5cf7100442052f410044204b4c1f8a008a2f1000f1b004000111052f410046f805af6c604be0942d463e3f023c2b4c1f8a008cbe0d7250b518fefc08f82f8250b518f8fc08f82b842002320001e3200be0942d463e3f0237402c18af6c60ce9f06b9285a8c7f7e047417c1285a8c7c7e04741000078b802790628692d73dc4011b052f410046c13c4003c54011711833468d7180023208000232092f1400f1300400011ae0114c6181268f5b5c9441463fbf022e0bd69441463e3f022e0901000f11005eb4a20a31f1f811aa018bd31860cb5f06b9285a8c7f7e045417c1285a8c7c7e04541000078780219af4c61853b7c1b14a16a31fdf8113048c146387c0786802a35e98d9a453a7c1ae4a16a31fdf811105f04a16a31f1f8111040000f0b005f04a16a31f1f8119e0181ca50d3d6d72510518fefc08f0bd69441463e3f023c2404003c24017ad28828c7c7e0466805760e568d0d71800234200008d08978a007838022b052824d096b9ee2008b0a5e82008b08f1000f05005ab5829432d3e0d7250b518fefc0890be0942d463e3f022420000781802f8250b518f8fc08c7008c55ac14a29d7c1b14a16a31fdf811c48c146387c0780802ab54555be114073f06c5285a8c7f7e04510413e612823f8553c123f06c5285a8c7f7e0464827cc270d730aa782475c828258de0243200561a8900023b80818287dc69616240008ea0200001204045cd000025f02b808400502049410a978a007f5008694d8000159d520000974097410800a783408000a629a3c7003f9804ec3c2e97410800a683408000a226223c6ecc6dad0e49e013b29e0000508494a29e2001fb402b29529b00002b3b2a6000053150100028608fa0c007eb00aaead595b2a600005113a0200050410a2ea4a09a9c24a09d66a837c1285a8c7c7e0454805c35e56b30000014937ad28828c7c7e0453805c81569413acca8609432825997010800a48641128650ceb304942b9a196c6c16250ae68a75b600000fb2017c1285a8c7c7e044e806004e56b6c101000fae017ad28828c7c7e044d8056a3099413ad80000990aa788007d5008e404ad80000292202001f4c027332016eb6c788007d10088680b5b661f41800f9e0136961a0213ab81080098821140bc5349c00012504b9908009f0ea4a9fcde04b49c00012304b9908009d0800005112d27f378338c04d9c13f9bc29d542e6420026434f077bc197440000a482741800f86012da4f077bc29d0202783bde14b325e820088300adc1dcb8c29d600003de8040b840424d6607237d2e1012966c1446fa5c20253a098d48a1214e99a000013705940000099c0a69d30000159d00000a10aba800022f02059421698b000022d02c056f337600001444024c34dd8000052400008a4080b16f6e8cdaa97a08023680b94f15800005313600001494bd04011ac068a78ba6ab6b4e56b18d9616a528275b6c36f8250b518f8fc08ca0302fef6b6d86deb4a20a31f1f8118c056833ebc13a04a229a2aca00008c82059a22a9200001421000045c15c04200292031e89ba00618d35a192f41004590123831a04e0ca38c31a0ce800008f081c3bdac01a1d0af04e88fc5358caa5e820089e0334fc56f426719741805258d19c9060113405f2dbf374c63e59cad60db2563329413a88502a250d3142151400045e042e023a24432340000908200004bc15c1080090828a00022d02266800004b4154000115813c4003fd01254bd0401104056bc8a95820000149000045204b808400525e2001fd80800005314bd04011f81a2f22e800004a41000044e04f1000fe40497a08023d02b48f3501000fdc05eb4a20a31f1f811d8150d23c09d0000092823c4003f50124d95aa4000123047d06003f301d648532504e3899a99286748a00023a09188a340c97a0802310294c45340daa5e82008bc0a86c4d6800005116978a007d2021286c409db30189435a1833ac6db65c3169412c6db6e8c3169413a2280008f09178a34013178a6835125af35b00000a22f5a5e2801ed8084a5af0276c61be0942d463e3f023a0c094b129433ac00011458eaade04b66309dfd55bc19d5c210011a1a50de50d5a5ae83fd4011614b5cf7100458449cef048d12d73dc40112100000890800079e02f8250b518f8fc089830038c9cef149a2d2d741fea008e217084004718080079a02f5a510518f8fc08882b3718c999e0396a5ae7b880228800004510000f2c05f04a16a31f1f811e10f5c6326678011d9b1b64f5c63277778031d00003c7011b40b43407a2ef681191acc02516e68087269807c2516e680808b6cc0a0c308290e204d2d524760848b007f4084241803fa046f2868c51e2001fb02d7bca34f8a13418048417c5ae426e300908245091600fc8195de5355000012e16b860009708f1000fb817bcaa4000052654c0000a49f14268300950be2d721371804a848a122c01f503390925e09d3e284d06012617c5ae426e3009308815bdad6b80c001592120c01f1020001f10262c0522978275b5c0210015105ae91484d0ce85b1dc04a580269b4bc268a69345fa3681ce8788007a40bc6a45114245803ce06533494000026e088a122c01e50336c3484830078c0800078c0ab007c2ec104245803c204b8042002b2b7accdb798bd13ba9943e43001fa0a55154441a3a4baa6cd00004d8426e9aa0274044b54d63029e55404e802b0b3cd628c2cf3741ad14d2a0949b5a2a537c509e8300a4894df1427a0c0298929cd69ba01510ad35a686d027418942ab4d630db46be56d02741535740d285c85560b2c0ad1834943d463c3e042e052d721ea31f9f021702943d463c3e042901000080c0a50f518f0f810920164c340001008100008540b5cc0010a810000427010000847008c68943d463c3e0426052d721ea31f9f0213024a1ea31e1f021280800043c14a1ea31e1f0211402e28a6a50f518f0f8108c05ae06000a109280002118085f14d6b680c0014c528a28c787c0842034020084202ab73b78a027680c00144528a28c787c08340d008020d02c2bb78a067680c00149c5a378a06743516c6f0121a008bd13309466a0000acc2728a50f518ef87c0acea50f518f0f81038100000a22000081c0840437a26633b4a1ea31e1f02050200001490086f5f96653ad9541000203030800087092d2a46fccee632946134a1ea31fe1f0293092800052653845287a8c7f87c0a480000524027bf33b994eb64900021e0842bf7eddcca59802cf5db7660e7406f0d7bb994b60ce473c31eecc1cd1ae4c17dc0107066d7260bee00838326b9305f70041c18b5c982fb8020e08840004265e5b3096a8ad73000414127028ca5069287a8c787c0818296b90f518fcf810304943d463c3e0412805e528692a6287a8c7c7c080820d994a340000962d70c0012c53143d463e3e0438426fcad34422943d463f0f81246114b5c87a8c7f9f0248c1000214215c77a504a114a1ea31f87c094c2296b90f518ff3e04a6080010611471de9413a047cad1a636746c74a093592d721ea31f9f0208b1ae60008221018b63a50cb6d3143d463e3e04241b78b63a514e84a1ea31e1f021302943d463c3e0409805324941ad140001088102f924121a0943d463c3e041e0400011b05287a8c787c080f00b2d32f9245235287a8c787c08340f2800020d02025cd79240e4d09820009d0a513518f0f810581981004160756d6ed8c096cc10004d85289a8c787c08240cc0802090200001446eaddb1833b6603dc436ed8c29d02967db1832cc1abba967db18537795bda18039d002dbd9849ad56007edbd98cb6d9420000a48649dfb6f6653adb05f8c9bd994b6db03ed7c64bc4c1ce81be528699425e568d12080024429449463c3e04041901004041462e5a5049ac4820009629449463c3e04386404010e14c572d2865b1a0cb8ae5a514ecc005457593881ceb005b1cc246b00d96c731935b60256cb63994b6d806c915b5914c1ce8e0a1bc702d068000405016b980020280871c0b4346b8600091c09c284a1c0848d14ad90c0012281f14d8aca1c08c9a000004d85ae0c0013616c8600090c0800009e829aab2870252d0acc20004c85a86c2aaa941c0873b9840009e2102555528381011c5020004d130da51daa941c0808ce00004e66d7460009ccc20004e485446a941c0808e86c860009482425594381293494529ae180024e082b26a507021ca98b435bb5922819d1ba8b248a0a7a93e5250039d6c18f19228196db30be71e3245053a1827ac9cc8865eaa466992fe380288bd549a64be8e00a226621cb26bfea2008e82038269a26992e3802010336b9325f7004020426ea1ae29329a64b8e00878336b9325f70043c10a5d435c526745282f28d0000049840b0e97b4d6242000488412e574bc2580000258e805b2ba5e33b6d0c76cbf9dbca761b45ffc75e0e7400857b46b625045ea1bc24d6d8c1dd7ea1bc65b634db889ebf50de53b0072c92609e0e7421774378c9ad80d562ee86f296c1a9562ee86f29d1ef28340de50d00f979de091a0e5394bcef0c9a1525018e52f3bc52da82000149a010005310213e314b99e039d6c08c52ebd780e5b60360c314baf72a80c75b000c52e6b89e2d514586cc63a314b9ae278b5471d601b29637ac20b543134360a4514b1bd6105aa28b6c288a29637ac20b5451d785037941a514000083409af7943400008982d7180022608000105813de51a195080008240b5e1ded3400000990b5c180026428400040e05cb0af04b5c06000ace84b2c2bc33a2d8de02470112cb0bbcca760028a08ef660e7400676f049a08400043414d8676f0cacbdb0cede29d000010904f0d08400041c16bc694a14c53426080026c26ada6699ad982000990800001446eaca602719a100010e192c43b404eb052cd4c04b60a7a966a60674003e66d3582100010c4baf9984b400add7ccc676c056ecbcb329d6b980020a0a8a04e568356d73d09eb008182b7a1316010305069932864344ad8300040410d834c99432348456f4278b0096308adae7a13f5804b15b62f427ac021c215960d3265149a00001245ae1800248b60c0010a108a18e0b626b3f95e91422b7a13c5804a6115b5cf427eb0094adb17a13d601061134906382d89acfe57a474000081080e02285b1359fcaf388d1800043100742285b1359fcaf489a36b980020880334228960951bcbe58b6cd83000424070cd08a2582546f2f9a3a51249acfe578c41a00d528924d67f2bca21a046ea51249acfe579c46b0115d4a249359fcaf489a1500c53520892546f2f962d800001490078c53520892546f2f9a3adb00c0c53521b524a8de5f345b602818a6a436a4951bcbe68e8bc0034d600370e016daa006a97800c1e8011e80518f8081ac004053b448034940553300183b002567829da64034000d230054b600348c0153300183900267829da6406b5d8001f080c20aa5b001a42008302800306e005881564f053b4c81ad7297b001ef80a963001ef808001a3e00a963001e0402a5e00306a0054b1800f5e01523c14ed320d6bb0003dd010000f74054b600347401e50000ffc040018330020001eb402731e0a76a90d6b94bd800f6c054b1800f6c04000d1b00400011a152c6003fd0152f001831002a58c007ab009ecc3c3368e46b5c180027d03d0aa58c007f6020001fd80806ecc3c33681135ae06000a64082963001eb8080007ae02d400345c01000013d8154e1d1bb30f0cda0c54b8106b94bd800f5405aec000f5405c80068a802d7060009e40b5c0c0014934bdd1bb30f0cda1475ae06000a54082963001e98080007a602d400344c011d1bbb2ef0cda1454981028c6a9df001e880b9946c380052604a1ee8ddd977866d0e3a1ea5f001a1e00d4295e6453b4c86884001a1a00be0a5e3002330362c64f9914ed5235943d4be00342c010000462064f8297c6004a41631d3119b4726ce00004c8633c0001321108003424017c14bc60045e0400009382fa8a9ca347c14bfc6005663350000566748c9f052ff180159d6b830004d60400004d60409fa9b9c6726bb980028702c35000d0500400004d2074e13a68409cc2963001e1808a74daa70ca740744534a9ae0c0013181000013181025a26a9000014f068d74300053c18c1ee6d3f0004c205541800f7c0528a7005d6c00caab2a20275ca6d76300053416099ad4d741f2dee00a682000027e0aa7294dfc0c65ca7800014b058266b541f2d8e00a582d7060009e82d703000524d6fca6fe0653a2537ba0c6ef8005241266e52d8d83e5bfc01490445376d870c39729e000051c104cd6a83e5b1c014705cca361c0028e0a2be536676c386063a09eca34000008b834afd94d129ae0c001330400004cc1079f6d6ab2a6000053152000029c346ba180029c3183dcda7e000988246afcbb04ca980001444dc60f7369f80027c25557e5d86772a60000524460f7369f800274254d7e5d8669090e007ee0338487003f7018c243801fb80be121c00fdc0653c0000a10ca6d7630005084a90c0079202f33973181872d1ae0c0013212501dbad34158c1ee6cff0004f11b2b3ae825484c7003f101a3e63801f88080000525ae06000a4c60f7367f800268aa63001e180d2780173f003bbaceb20ca7a9370036f805d29b801b7c02e8cdc00dbe017426e006df00b9f370036f806307b9b3fc001396b953d800ff05d3c00b9e80185cc63be3030114d8de0067980326378019e600c58de0067980306378019e600bd8de00679802e6378019e600b5000dba01431dfc921872680be50d046827c12341080036b80794a8184d04f8a4d042000daa01000013a12543042684f81cb4a9511800fa814a23c01731002d450c109a13e008eca88c007cc0a2820842684f8063d48b801b3c02e9c5c00d9e0174a2e006cf00ba117003678043a380172d002c305793ba0404746c490c109a56fe008b1b11670c109a56fe018e827b29a9da68606268a9511800f4814a23c01725002d453d94d4ed343051525ae06000a49511800f381a47002e460051c53d94d4ed343071ea45c00d860174e2e006c300ba51700361804747002e420062f29a9da686062d00036080452f0019ae009cb0354b60035f8040001e1023a4a0d0d40035e805aa5f001af40246f4b4354a0006bb008a5e00334401195ba4123400000930b9000d7201105d95ba432680000122172001adc03363b80199a008697656e914a74c0000567559b1dc00ccb0040001ee080a4ba56d2039e94dc00d66017466e006b300ba13700359805cf9b801acc02e64f80199200b973700359804894b940233b48b801ac402d9c5c00d62016ca2e006b100b611700358805af8b801ac4026ae2e006b1009897c0427439000d5e010cadb668646b0f8003568044b031cadb668a4d6c414be00355805193e0d7297fb00278bd14315bdb40e5bd0f8003548040000268938a18adeda008edb0071436d3bdb4031d302315b5bda0726b603494315b5bda008b3604338a18adaded00c75c953801a7c02d4a9c00d3e0152d800d3e0122ebd03400069d00ad2f57801a7402a58c007b40b4d4556241a3d2a70034d805ea5f001a6c0297a87003d6060dfd455664379400034c805697abc00d320152c6003d2044efea2ab5236500004a8612c00025423d2a70034b805ea5f001a5c0297a87003ce0564efd4516393406a54e0069500b5000d2a01575382d93bf51458117254e0069300b9000d26016b81800292d7030005113484b64efd45160c68c6f00329c010731bc00ca70042d93bf50c22c18b406a97c0068f00b5000d1e010b64efd45f960c50025b277ea2fcb0a3a047ffea28b1c8d251ca24be13fc3b0ec14a1c4d424b7a55638027888496f4aac7004e844215f09fe1d8760a5122d00001344000009b085229e17f0d86c02a8163806c90c1f0bf86c22241540f1d005c23fc3b0ec14a144d009208ff0ec3b0528714d2c08ff0ec3b052871d0084f84ff08721d8294489a540a4f0bf84643601540b152403124f0bf84643601540d1d02707c2fe1190d8055034581acc707c2fe11908890550021d0000dc4043052160680000f0404e0d0808007fc08b70d00006d6020001fd0290a38d1140000247021245366800027c20808007e408959d926b406a001b28095386ae920276937003630136337003630106cf002d8200712eaf8833abae958ce800000278a6dd35d825a0000009a27bba6bb0ccd00004e4092a2e9aec53a0847002d6e006274269a4a008aef9e1025b480000a620a8fb1df3c20cd2000028880a1c77cf08534b5ef9e10a74c6cd40034f012a7006d9e10658d9c80069a026b8180029269741b678429d31800db3eaaca58c163e51ee12721c3051d4e111c00f90404438f70929b81818a7088e007b8204aa938478e0094a2471ee1253703051d00a9f148407f1c8d02953e29080fe39340808007882d50c7c52101fc08b5000de8169c0e18f8a4203f831e18f8a721c3f851d004218f8a53703f8316c010a90c7c529b81fc28e824f58e007e22c7c527641fc089ac00a691f149d907f062d801f4648f8a4ec83f851d070340de0d018681c558d14ae54a23c01685002d79a000004d85ae0c001361000009d0ce3801683002fc8ad6b80c001592a35c06000ae2924be4dc1ae03000551296b1a04eb80c0015952e21c09c0d92f61da8cf4e2e006d820747002cf2005ad14d034629a00b2aa335b0046d2aa302744a655be1c01671002daf94680000962d70c0012c400004886507f0059bc00a0713e093442284adfc5804918450d7256ffac0248a114256fe2c0258a511e00b368013a8c1c4f86508a12b7f1601298450d7256ffac0252845095bf8b0092348e0059ac00a9e30713e29e941ef006b08741fc016690032dbed1a118855cb3e221da503446805ec4310ab967c443b4a00426806e588621572cf88876940185b186b51cb10c42ae59f1749da500e1d53300182e00bc035c81768152c5f0030540152f00182a00ac06ba00073700b840076b00a58b7780304c012f81ae8001cd402e1001da402962dde00c11004f06be18000882020828000ece01941400181e009502b4e1af8600023f0200008fc0bc28000eca010000463010006068020000893009c68628000e5e01000024d0210a30a79cd000004c417c0c0004c410001cb40200004960400004fc10000130811e22a74c00005675f00c000571d400004f414b17c00c0700400011740409789b6da4ee0075d00b65080004e87536369e00c050049b29338099900009b09018c99c0ceb61f0c00046604a425ee871c023302accca691827619a4594d230cee3230000567409752f18676c025059af18a7400002560822c5355250000089a020ca2cd6c520000292a010022580a514e00b1e801556e51604e9b024b62c096c2a8e82da99fdc012304eb25b160ce981125120812d8029944820ccd8de0066b00805a5344b17c00cd20101594dd40000091087656d6800000a2329b00002a609197f656131b4fb2b19a367c00cc2019367c00cc2018b67c00cc2010a6cf80198402c9f8591d3472d000008d4081ab168d36f8e00023c2076db5c424d36f8e0002342328f56dae232d3657526e5d5b6b894ec54612aad95441cec22964ecaa20e68c97003298066c97003298062c97003298046b25c00ca601a3bbece19a31b38a97fc008cc98d9c54bfe004658d9c54b7e00465ec6ce2a5ff00232e6367152ff801192c91e9f3b88045b628386b00007620200008c821ce3580003af01000045c108a33453653c0000a63ab292c5f0032480404734d69a8200014219530000288a804008e829453802c1e00655b8cd0139ca980001492aadc66819d5b672b801c6c026136365e00c8601719218095b672b801c6402db4db495c00e9404ca77c64860675b0e8600581c0098cb0204b6cc0935c65810674d812d095b4d3630eb84ac25b6d983296b84ac674031286b03f0ef621235b03bc3bd88c9ad9818ef0ef6252db6054086786f11073a48a7bd7a1bca4440011705315700314804ffdebd1a00004a85f0600025424440011505315700313804ed76ac49a1500002260928f11daed599525f018000a480001110400002989411daed599d000008f0811928fb56a5b0323b1dec9614d18de0061d00cd8de0061d00c98de0061d00c58de0061d0085695a44400112131694d1a005e32e5024d0052c65ca0cb1813219632e50a75f0c0004787941894347c700011a105bcb168d1f1c00045842a7962126b60000448550408e9e588cb67c300011c5f018000a481e618e9e5894e808e905be252c048426816f894e81db168680881778848d6020c60bbc464d60096305de252d80984a305de253a00172e8680d41651237941454a23c0177e00b5cba82ca64d000013a104a00001330671c00bbd005e32ea0b2a94e980000ace80000298aa0782a22aa0294734440051d22aa029408d240151155f814a0475b65b671b801c28082245b4d40528e5b301ed28b69a80a5023a03365d4165526b1b0380cd2aa029472c6c03a334aa80a5023a1c60ea0b2a934c07b8860d40528e5b028c41826753a8e5a0a058eac0680006360257034000319013835c54b17c00c5c04186a9400008a82c6b9c018a809e2114680000930be0c000498400008982c6b9c01898082d4269a6d592000122104dc76c204b729e0000526680004b104a5b1db0833a01c60d70832c07bb6306b8429d0000112102634d1a6c0ded4cd024d36c0ebb53341966032d76a66853af8600023c3ca2394359f1c00046843ecb1da35b3e380008b08a7943824d6d800022422a20473ca1c32db7c300011c47c060002921e618e79438a75b04738e74714b604408638e74e073ac13c7686b025fce38246b1823fe71c326b6c6d948e3fe71c52db1b6e8471ff38e29d2bc1b406821157bc3190347b1bc00c28112d4b77861c835f0c00045c1715ec6f00306040b72d4b77860621a1f1c000454119d4b72d4b77860a2343e38000898326478019e08e6af6e09f94831342a4aa5000044411c469abdb827e52145497c060002989f018000a30be180008f08e410d357b704fca438e860234d11f6e09f9487160210d3447db827e52247401c869abd0d413f290e28e2230d357a1a827e5224740469abd3bc13f290e2f86000232388434d5e9de09f94891d1ac7f0032847a96827e52044340803752d04fca4188d66097e3752d04fca4289a3003be3752d04fca438b6668023be3752d04fca448edb02c239e31d53a09f2902c7748148b006800333805c034d800665008fb1280d00033180488144567109037a140003c780417159c4641a820004360590a9443802cfc01745d7159c4a43450b040008640800011b818c3002cf4018f5ee5cc41c8d9080012181946400090c0c1000217023600196c0322884f5ee5cc402268000048205563c2400288a940002150262a67a13d7b9731018a620004bc174e1000292e64df1a001493a7080014619a00042605d384000a082753ba13d7b9731028e854e9c20005086680010881197a13d12dcb98814549000009582000002942317427a25b9731038e86043d09e896e5cc40e2d9b03c383d09e896e5cc4123a0000125041e84f5eff88045a9a00040e05d384000a22643ba13d7bfe2031e9c2000525061f427af7fc40a3a4c400097089b5d600c8e011d5d8632418a5310002542426936bbd803f30126d7580322804b17421920c0e74000024c2000021e094c31c2ac64d000009108000086822fc31c2aca5a15290af843042c1cea141e843042c02349e00012994f000094cd000094c2780004a5340008382316c8b55594eb3422c00105043c6228d410002060825146c4d34664d00020208d5b8f10259a116000870b4f16e3c4198508e2dc68be14e8000041846314ac24d009476314ac65a012f76314aca760471fa314160e6303000f5405048334346bb002c1401a3941a50a020a5cc768688a000088c0a451953c8e091a00004b840001108163c900097080000938229e9e470c9a2b1800047c1128c51cf4f238a5498c00023a0b1e12001490000053128a39e9e4714e91800046c10430c34b2381cb6c30a0e1861a591c011d0218e28d91c0e5b3634b0061300910e18e28d91c011d000044c109b3791c32358cc4d3b66f238a4d318128edb72381cb30170228edb7238023a58e3b4698194f482049a660a59e904196da3a9659e90429e84ac0011f04ca297b49e44023ac7a400226098a42c50d6c8a40022208324a2cd1adb2290008f0851ca58126b6c00011a115095e471ca5832db63d200116118f09000a48c784800531616e38e52c29d6c11c72e65ca5b0226c618a98b873adb012c71cbd8f296d8328638e5ec794e8c260449a1ac08c124091a3606e3049064d6db18cd2dc609214b6d8da8d2dc609214ea0d7700323010895943506bb8019080895460d77e007f0a0a56d1ad8d43c8452b0935b0c7890009a2185b8452b196dbd8b92551835dff80272c092adb8452b29d021144d719358111b845135ca5b028db845135ca741c8fff40d3e140308efcc834360018780ac281f4211cf8e43418ad1483d1f4211cf8111a1f0600024209f0600025608f45747d08473e0c4d2a000012e10000129042515d1f4211cf8515247c180009509f0600024e0863951013ad9a8452823c096c94df0d8000a23a28e99411e0ced8e93d5047853a14a5ea7832cc13d3297a9e14e8653a4a3402b9f4b4d01372cea412d00699675219839659d48a7431f20010f0470946802bbf0b4d0032de8412d6ca81272cb7a10ced8062cb2de8453096bb7a10ce8102b286b603707f561235b094206707f56326b63e0600027883d3f383fab296f40000134409df383f0b073b6308677ce0ec616011d6033820bdaca4d6044fce084e960e5b0293e704274b073a3d8be0061823c4ca0d602917526121ad80c60b62ea4ca46b6c036141d96a261c9af56c04e9450765a89808b748c9cd83d4962fff802888d800610e81c5141d96a2606380000525817145f1c87472911abbcfc01c3adb012827e390e8e5223d79f80285b60276404fc721d1ca447af3f0050eb80346e01a180d12877005b6029b034e857bb002d901b0685851868314d15131a1b1880024208d8c40012b04d79aa8000025c20000129043c8aa4b6310004a846c620009382477c9ba3504d3559a94db1e2000a23a14739aac09c1ce7fb5833a0b16eb0258615cf8b75833a1943328d00b3329a026e299b5a014e28cc26065146633a18d180046840a4a3401652534014f296b42a049ca78a4270030e53c52332b2930c65253a16c6f005b40ac2250d116b9095b3ec021c316b3802d60405711091ad86a40057110935b07c0c0004d11e67ffb2232db683e516b9095b3fd804e41253cfff644a741fd2891193581127fe944894b6051cffd289129d07a4941a016c592d0d6c0738b25a358114086144824d6d95809d0c2890ca3350000565a2a15ba1851229d802b752c94481cedb682656e8c2974439db0add4b252e8808eb605d0c0862452d80d49746046240e740030a5731934049361852b994b0148d8614ae653a789d5d00365d354480350575d3554806f60abcf10def3a82203400077202b63000ee405a627886f79d4510358b539ed427fc020d02c5a9ee6a13fe0106815b060020d02d0a63e022e804076989e21bde752441ac5a9ee6a12ff008b82c5a9cf6a12ff008b82c5a9d06a13fe01058171570180082c0973c6d22710b9c6505886b16a7b9a84bfc022a0b16a73da84bfc022a0b16a741a84ff8041204000115056c0c0045415c0600209028b678da44e21738ca0f11a316a8b9a84bfc0226091080044c162d4f735091fe0132125654a08b678da44e21738ca0084d18b549cd425fe011104904002220c64c5a9ee6a13bfc0278c658000278c65800026428d5045b3c6d22710b9c6500c2d18b545cd425fe011e12210008f0b16a7b9a848ff009a20000268800009e28e2822d9e36913885ce3280a1d5c30445b3c6d22710b9c6b2448716a9c2284ff8043c162d5284509ff008782c5aa2e6a12ff008b09045913c6d22710b9c6500c268c5aa2e6a12ff0089091080044860474d5210e811340548850474d5210e8314a708f8000526538458b53dcd427ffc0292a52823a6a9087418c61494700232214d99d354843a145a0000e7c04a83070020a0ad83001050440bee86862d4e83509ff008182b80c0040c1302fba34118001cd808cd3027a24d04600073202ca72a604f4cb455aaccb2a604f54d49454c7c4747328a99724e8e700000218a60b26f437aa7400a25d5d04f54b6021e4aaba10e8e747c296e0d010a00010e811c35cf3000246098ab63000e1c0400011f046341d230002420f2c96ce001c2808f248a683a460004b8400004e864b67000e0c049518c9352a139e0c000aa2d789712404e9c65c47010cf3cc00091099719518674013311c1012969f11d70a699ca20011e1080639a68396ce001d502134a34014029ad34004a086825ad8939ed427f0073c0aa9a965043433b021659410d14ec52ca7e23453a0346ca1a00ccd94683140dc8db4d6d82a25788f91b096d839e180014939e180014c5c5f8f91b19d6c046695b632d81cf0c000a4c43f19a56d94eb62a046992b632db00000524101f8d3256ca75b6023956cad94b6d80d843143456c39d02acd1b093401686b346c65470d668d8ce89728340f9728685b180071082e51a0063622ed34092d9c00391272fc45c258125b3800749497e22e13bb7fba035f0a31f0112808dfee81a0665d7bfa641a242865dad6bba390d1cae28e01f976b5aee8311a0b539a848de012a15a9cd4246f0092822d5c3f2ed6b5dd0a268000088c0ad4e6a1237804984000093080007d40ea52b87e5dad6bba1c5a00004884000090820092b87e5dad6bba246b12470f96d667383049a3a00000248800012a104ae1f976b58a8f448ad4e6a1237804a4b539a848de012614c24b87e5dad62a3d123a0150fcbb5ad9ef4288d00743f2ed6b67bd0e26800a236d43ad10d84e805a0251a00001e1024a4094d0035da02d68ced0084f9c216046740068169a00b1d068212a4741a084e81c6b28680b47eeb048d09400fdd60934000004f103d1fbac32db63440afd1fbac5398795ba3dd7758011d00923f6e9a193401243f6e9a296d81952921f6eb40e74a292265034b539a84ef007982211cd26120d602a0631cd26521ad80d60c639a4ca46b6c02e0fe08c769301135bd4c09d287f0463b49818b748c9f05a9cd427fbc028880001e43a07143f8231da4c14700000a4b0038a1fc118ed221071d6d808a18118ed26022d9813a9060463b49808e81c9b40d050e2874c641a104231ca1e61c86b0040e4208543668aadec108d6c0f081c8410a86cd155bd86135b6a81214f081c8410a86cd155bd8a16dc24a0001490209c53c20721042a1b34556f63875b01f29e334721042a1b34556f6385b058a78cd1c8410a86cd155bd921d16c001a2d400a3f000d0f3001b3d802930034002e790017d8052c01a640a9433802e77001640122b40020300aab8068001a5c02a5b001a5c02d66005cea002c8024558004000d00801b80de50415a80069500b98de00b9cc00455a250340003e85aec000ff816b94bd800ff8172001a4c02d63b802e710010f5128340003d840003fa054b1800fe816a001a4402f6b3802e6f00116894340003c85aec000fd816b94bd800fd8172001a3c030733802e6d00116cd168d44a0e67c01a340288bdacf80346805109399f0068d00a1f16b3e00d1a016b3002e6b0015a5117b59fc01f8a9288bdacfe00fc4009142001445ed67c01bee00946c91049a99a250733f803ee0533445ed67f007dc0a668849ccfe00fb814cd0f8b59fc01f70289c1ccf80345805137b59f0068b00cd288bdacfe00f45289f005cd20021c2f1b24432d74a93dc00fa818d263801f502d74293dc00fa817d263801f502ea4dc00d12016d26e0068900cd288bdacfe00f9a4f002e6700123b5e36488a766154b1800f9816a001a1c025c0d6bb0003e205ae52f6003e205c8006850097068f1000f7814bd0d8399fc01ef0250a2dc346ba1a001ed029821cf6b3f803da05f06bbc00111815151cbc51a4a3c4003d6052f4360e67f007ac080002210327c1aef8002460951af34d9c00009e319e00009e235d0d000f4814c10e7b59fc01e902f835de0008f82000048412c31de04a688835ccfe00f3814cd0f7359fc01e70299220d733f803ce053143dcd67f0079c0a60873dacfe00f3814bd0d8399fc01e702d66005cb2002a5803002b3a00488f000a1ee6b3e00de5004a7863bc19d7297b001e502a58c0079408a78630c56a7405061bc0934d741f2dc00f0810d66005ca6002a5806005115400911200143dcd67c01bbe00a8c186f06534439ed67f007f829a21b0733f803fc155003002929453802e510010fab1830de14e81ae52f6003f4152c6003f411460c218ad4b569a2b7003ec1a2d4943dcd67fc022208aa4218820d86da70b02c7435d0d000f904f835de0008f0d082f5877d980c468132441ae67f007b82238230417ac3becc0e269a84c50f7359fc01ea084a9411820bd61df6609168000028887d223801e608298a09820fd8db46002c7606518e1820bd61df66091d004504c3d0fd8db46002c53ca0987a1fb1b68c0068e8f1000f6171d8d7fc0317e00543b0b5bd9804434c6c5fe0171d80084c50f7359fc01e4317e0121c4003171d8d7fe01b8e0097041d85adecc0623528b5fe0171c80087ca23801f8c5f80486f000c5c7635ff806e2803820ec2d6f660313538c9fe0171b800a728b20e6bffc03d107ce321e00f449e48107616b7b3028a519bfc02e350014a71641cd7ff807c83e5198f007c927392041d85adecc0e3bb0ae400355016b1dc017198008ad81a0001f902d400353016c001a9809706a20b6b3e00d4406a15acc00b8bc005a95b801a880a9288359dc01f702004865000a20b6b3e00dbb00561a7c7000119814456d67c01a780c5288359dc01f5029447802e2d00121d08a34f8e000231020001f302e2b9000d3405ee67005c5600222114d3dd25262882dacffe013504f8e00022f02d945c00d2c0629441acee00f881947002e290011a8a135b660084416d67c01b6600b42b4508132a500002a8eaba800009882a5b001a380d2a9288359dc01ed03ca78ad10a0db35000013e12942b1c90a0dd33a11942bae5141ba74d689ba4374fcd1000159680b44dac3a6f9db30ad137d68e9b119a3a15a2749cdd3b902d5a55e0170b80086b45c859ba747c700011b05f16b94bf60046c18a5106b3b803f41947002e1500135596d3400001b3e0084416d67c01b3e00950b9516096cd8652000d9d004ae4ae545867653c0000a22a9ee52f6003dc125a50000454111504b955e36ca537c1ae52f7b00292f835ca58f60052508000f505f06b94b1ec00a30be0d72963d8014c5f06b94bf60044c17c1ae52c7b0029c27b0869abbe95e0da8e8294861bd5df4af06d4508000f105f06b94b1ec00a62f835ca58f600524f835ca58f6005184a82186f577d2bc1b71d00069abb2dcaf06d4571a6aecb72bc1b71d008d35767a95e0da8ac0869abb3d4af06dc7407b949441acfb8045101a6aeded2bc1b51514be0037c116dc69abb7b4af06dc61f1733e00dd050f8399f006e820001f287b99b006e8252d144121ad66005bf2002d4adc00db044396d67c01b0a00ac0d43dae67c01b20a1eb6b3e00d9040ee32835d07b801ae0b60f70035c10aaf1b434741ee006a834a47eb8c12341ae92c6c00930a24d733e00d3042e7dfae30c9a2a000048854b600344104156fbf5c6295261130000a4800012c54b6003784142adf7eb8c53a0096fa6ab0c0729008012974e4e006b09ad56fa6ab0c008e809fad72c323404bbf5ae58a4d0073855feb5d6072e5662aff5aeb004759004815000b580b4d9403788156c6f005bba0022a9736d01a0003b7804a8148daed8481bf82a9097ad9f803b680400901e00143d2b67c01aca00a65b5db1906fc2c100021e80c1097ad9f803b58052887005bae0023b2ecb6bb6521b30b04000876020003b4805aa8c1097ad9ff008f40b9ace00b7540046f5f3bbec391b280002510200008ec0ba520004a206080010e406084bd6cfc01d9c03186005ba60025dbd7ceefb0113400001aba00843d2b67c01aba008c5096debe777d818b4a9aa8c1097ad9ff008dc0800078900a9097ad9f803b1807565715a5b7af9ddf60a39b7c000ec2017840078700ca6e6aa30425eb63ffc02a89cc6831b8d546084bd6cff8046604a425eb67e00ebe01dd4bb8e6d2074255f806aa8027488800159680003c1805526ccfbae8c1097ad9ff008bc08ee469c4e8000116810aa28e99762b020469e1289a3394a274a9aa8c1097ad9ff0089c080007f202a425eb67e00ea60125115c0daa53735518212f5b3ffc0292945cd54e084bd6cfff00a4800022502f8001d4402f0800fdc0653735518212f5b3ffc0298ca6e6aa30425eb67ff805385cba86f746aa30425eb67fc0223025212f5b3f0074f00ab4a1586f52546084bd6cff8044205b28c1097ad9ff0088408c9560d93aa87c000e9601784007e20294dcd546084bd6cfff00a10c54b37aa4a33a0000a48f8001d2402f0800fbc0529b9aa8c1097ad9ffe014c68a59bdd0f8001d1c0211a059b2525340b36ceaa000045c104a8a926f5494674000149000045410000014c54524dee80001130408f024d92db84580020780c500011104214a78126d9d00b9126c9767224db3a00008b0c100020480c1097ad9f8039b80455628d06ba30425eb67fc02242000101c04298b0d6049a212600080a032400047103f06f8b0d614a116000806028a0004030169521fca12c01ce0071487f284fd8008e800072d009cd67005b3200231e2868f8001cac02685415b3c091a1140001e780a9097ad9f80394804e29c836c56cf0a4d000009f0ba2900027c20000f3405484bd6cfc01c9c020000135049791ecbb78008b7a0000347401087a56cf803474012a32bc8f65dbc00c766c2caf2399cbb78028eba224000ae3a9f0c00b634004653c0d933a600002b3a02957dc1b66ea9ebee0dd3068104aeb10db3a0d4928a680000082408551529a81c09a8a2a5375b7282172a9ac95800004e8414a9975b3181a25542513445d11200056742955024db3b6c025b53849ba759b033da2512db301b567b44a674171b2e9ad83c6312896d818718c4a6740774a344a0388399d049a000013c5d1480013c402b8399d0cb6cd74520004d10000418444cab8399d14cab8661af039d0041ac73a1935b618615c1ac73a296d8cc50ae0d639d14e8000ebc0438e506a56d83b7003cc139097ad9f803ad011864f23864340000f105484bd6cfc01d580895041d8d391c0e4687c000ea405e1001fc28454d7212f5b3ff009628b4e43b1a7238062684adb076e007d0c1b175c00e9c047aa2b4a1d06b3ff009225419390ec69c8e028a56d8bb7003d848a1d06b3f0074a0253e095b62efb802527a9c32721d8d391c071d00001e4210ec69c820a0446895b60edc00fc60d8bae007420203590ba308674a0c4d12b6c1db801e8c1b175c00e7c0409ec85d18433a50a2c04514f6dd18433a50a3a00039b017359c016a38009303462d2af00b514004614f06b9ec0008a82a2a92d61d1bc0397014292b67c01b3c02828a1a1d1600044c18a12b67600e5405288f005a820021d3614d1a1d1600044418a12b67600e4c0651c00b4fc004b9b62812681ab28723cdb141951100000a10b6471e6d8a14edb6c0aa30d36db701ce82b0800361806479b62fe29520a5f800e240614600b4d40043c30d36cbf01ce80b526283c3f8070e0248f36c7f452a2150ac035e804b861a6d9fa039d1c84ad9d803830113d8ed0d00553fa382468016473fa3864d006673c73fa38a5a431c31dd1c0e73184d2c18e3aa7039d00514caa0d600ec8b2e86b600f9449448d6d804a938794494c9adb0232c00013c5192c3ca24aa5adb0000004d1338a0b2881473b6cc10ce182165102811d0070a72a24aa4d30075282995106ae116c02a450532a20d5c63ae7e00040c13144937a0d1d0c0008082165cd23a937c868e860004384432e691d49b111adb5000021423c0865cd23a936626b673c60004d11cfc0008308e3f0865cd23a936a2db6946084ad9f6010211ee6ca304256cff60139248ef8432e691d49b71d0021973eacea4da89ac089f0865cfab3a936e2d8147f0865cfab3a936e3a128674937483408250ce926e90d603d0850cea4df235800c10a19d49b1135b000860850cea4d98b6f454261c10c10a19d49b51d8070430fa2867526dc76d8793827aa2867526d4748cca0341119940d2a0a23b66d0680000634803a2976cda1a03141ad7de612340000048410cb79afbcc64d1f018000a22a80006da0210d4ad9f006da02000045c111f35f7994b6fa0c0005241480036b012b246c96da60e743010d92d52a60e586c6210d92d52a6011d600fbb835f79949ad8052ae0adb4c1cb60001b08084352b67c01b0808000116105157056da6011d000000112105d7de632341485c76018a600c44bafbcca4d1b031fa2b5b6983963003edfe8852b4c0d98e8f15214870d000008e822280002270238d7c0c0004c84940002130200004b84009bf40044714d07ccc0004f155289f00598a0024c3f1cd7ccc0004d100000a4d270200498693c00b30c0053b7c701349e00041a0484f00020d02f9980009ca92ff26832d0e7e0004160418f1b4d00296c68c12a0b634609d0196b51a128a9096ad9fe0101812d2d7a68540811d22b12f80c000524079863a456674011ce04acca90c73812b53a0000424100ca1a0000224203740c246806d086e818c9a138e00040c10b1843740ca5d151043e80c39d0c5a55e016518009cea1a00be751a01ed67d34154e325780593a00226e3b44e2529e000052528cd5e0164d8008949e3b44e67407193189ccab9e326313a9d18a112b1bd069495b5eeee0080820863fb58db21a00d31373f4b06f91a006ea326e7e960d889a06a0e7864a6d856b7ac1454440000810e826832536c2b5bd60e329c22a4adaf77f700524026832536c2b5bfeb123a006d774a6d856b7ac1c5cf245dd29b615adeb091d0b615ade7180883401d36c2b5bce30310d006d29b615ade718288d00432536c2b5bce3071340346219218b0ddfb98058b41d2186219218b0ddfd8058f4c312dd218b0ddfd8068e80c03452cc0072100a10286034a71800e3e014a1dc016388009660694e3001c7402f760058de00298356a4be0ee70045f015a9307bb9c0117c04a5830022f80be0a21a286ad4983dce70048e056a4be0e738024702b525f17738022e808e1551060045d01154d8d346ad4983dce70048a056a4be0e738024502b525f17738022d80800009140a96060048a0551060045b012d6d9a049b29e0000511554b030024302f80c000508495c50000459010001c5403a2962b6cd02529a97818014952c0300292000048205f052c6300298a96018014c54b00c00a282a5830022b80a966003898054b00c00a58251eeb6cd067400009782f8296318014454b00c00a22a58060050c152c180115404264d75b341952c0c009682124a80e0096820f4d75b3429d14b03002560800011440755142b6e59c32d16a4be0e73802520ad4983dc39c01444b5260f7738022780ad4983dc39c014304bbadb96714d14b830024e0a5eaa1e00e120173d54f00b16c00553b2db28e039d0a80adb9630652a08000524342f4b6ca181873a00adb2fc6061ca516d97e303011d14b0300254200adb6d88cb4a297060049843f775b6db129a2970600488462d745ab129d0000096210b55805896002a59800ee404d28bf27129226a8b4abc02c4900152cc0076e022ca2fc9ccec0ca2cc5a753af83000125815855a92f8bb9c011b812a20c008dc0971a62b600008d40c8a0003b1011853466800009882db2800023302000026e08000ebc0400004c204358ad7c0300015455d54b06004620400004d414c560e008c40812eb3763e4c0004860439612404ec00009040819412904cbb9984e8db0657262d7ad806fc9884edb61ef0ae6233ad800073e0208e29a6d81951c735b6614a8e39bad800ca6b1f2600025c26a35e7036b1f260002543a000005111eb380c271b02d5d2402094da9348cb9c0115056a4ce32e70045417c980009109618ad360cea6b360ea0ccfacdb0bb861389d6db0001c480b2c2f1469b6df071c00e1c059f0d5ef024d36daa000385016109abde0ca5352d2f83b7380292db6f838e0070602cd984d5ef0a7598b525d17f380228861357ac0ca5b18c54304dbac030e742966003ba04513250d010aa59800ed810e35f0300013e1e5000012f043342a012bc6b15497c06000292000000531a0d62eb6000004c8444df166a922f7c5813a1e8741bf00c0601821cf6fc0301804041296bd0ea37e018040202dac11484eb6ca3e0e3801cb02356729a000009909508f676b74200013c40ab19e4e09d6c00004d137c1c70038a042581ce096db003094b039c33ad829f3b4d0d8373a79c12d8d473a79c13ad81f0651ad8628cb1406126aa312a946b8cb140632a48d29e00005314a7800014611b278cb140653a36060c658a03296c0ca08cb28030e75b151c6880c2581ae78d1018ce9b232c000134471963fa0652c0d670cb3f4030e75b264b89e00ec57197005f64009d974b606326b6c992e27803919ca3c017d700272974b60652d8d8064514b4b6010808e82dd7a0340341db6d6640d00581086d34b1c83407c2cc3445245585406356e4a84e00970c22b7255a7004b845b92a138024e0adc9509c01248149e6aa00004a8611c0002542000012504000091c086a4000052654c0000a4adc9509c012618456e4ab4e009308b7254270048c15b92a1380245029a3fccdd6c0b68ad6d8a8a457b4dd810ae9b6809db025ab9c5013a58a09c51ac368a4e29a180538adb30216f4e6e801b28d360c26ca69b3509b2b6d8d12fe8db76d833578d84e9b6544b666dacdb4a6b725589c0149151119b613adb1f6cdb096db025aaed9b633ad819fb51ad865314d1d8934844c000288aa014d1d896dc28600014908a2ec02f360068bc025d1001860c29a3b33adb02141167665b6009a1411676a75b00a283bb326b6c42a4ef00bc980193b009724005f0bd2940e6c72db6226bb00bc88019af00971c005f5a2f4a5039b023a00d2e9434042212ba6ad338a14588d011a2212ba6ad338a14589aa807202212ba6ad338a1468a900001498d280002920272c011095d35699c50a34740435011095d35699c50a3c5b31a6050d40442574d5a67142808700a1a80884ae9ab4cef50a061d00b014c01a017c0340780d0a58c007d6035828c0d0a78c007d202943f802eee004d306853c6003e70183f002eea00661ab526307f1c012b056a4c22fe3802560896c5088294b1ab525ae8c1ff7004a415a92d7422ffb80252080000962d70c0012905ae52c6c0094821ae18002478095e6ad498c1fc70049c15a9308bf8e00938200002488000127054b030024e08000024680973156a4b5d183fee009282b525ae845ff700494100001296b860009282d7296360049410d70c00122c05345c2ead498c1fc70048c15a9308bf8e0091823154b03002460815128d5a92d7460ffb802420ad496ba117fdc012104d70c0012105ae52c6c0090820544a6ad498c1e71c014456a4c22f38e00a22b526507f1c012e156404004b841510a8b529ad496ba307ff700526535a92d7422ffee00a4ad496ba707fdc012a194daec6000a4ca6d72978d801496ba634004a842950a8b74db5ca58d80126152c0c009309bd4a29dc8825b6b94b1b002442a581801221360000144743b4ee4433b03769dd5a553adb0c53ba94e65b4808009486ed3ba94ea7468a0536651a000009582a28182c99849b089800051859400004a410000094c09460b26632dc2230000acec2860001421a08001270550568e30593329dc28600014c5ac628c307213073b000013a16800078202301fc60e4260e76000026c200dfbc0633adb600007f40aa58ce2cd6d8dc22f1c00fd8152d308bce380292837671604e8c04e8c9c4b6c01d9d19399d6d800012c414b29adb72729636004916c2a254b6b6db988001296c2edf28582747282a251a1ae92c6c0095082a5129a356ba4b1b0024c2114a8b5b00000a22d8000122100007a40e9625a44413b01969294e675b600004916067a9104b6d80ae7a910ceb600b2da35b00fa852c326b6daa133a3ea14b14b6db94dae52f1b0029212e6e9ea0ab039d6db14ba852c32db6d87f39750a58a740056254b46800c4a969ab5261179c7005315a93183ce3802988a580600531d4bf09a425a2d49851e71c014442a801801444968ff09a466d49851e71c014915400c00a498b8ff09a4a7653c0000a63a803f011e91968953000028884abbf808f494ca980001490b1efc013a41ceb6d86515a6023d252db61ba0ad3011e929d047d7a06bc29105ac15a60d5bd2a8e008340adae7a55dc0106812de95470040f015bd2a8e0085203078688a000105816b980020b02000081a02000109c04636500004b8612c00025c2b7a551c0104815b5cf4abb80209025bd2a8e0081602b7a551c0109405079269b28c26b7a55f1c014461250000a2329c22b7a55f1c0144555b5cf4abb8020702d7300040e04094e118e48094a309adae7a55fdc0149849ae56000a4ca708adae7a55fdc01496b81800292b7a551c01028100008140835c0c0014c4d30c639206745b5cf4abb8020302dae600080c080463fa5832db709600012c60800100816ba0d00100810618c7f4b0a7400231df29195b0c63be5253ad849c51a4adbe51249c535092de9558e009e2db8496f4aac7004e84424f4e6b400004d16d800009b08549e9c09db0a98eb9c19d360dc4a734d36c2244ce04b6c26ab133813a6d842230669a55b093461812a4b6c1c29a30c19d6d8a7ae30c196c19473d718614e826941ac5bd2a8e008040ade95470043605d4d286b5145bd2a8e008782b7a551c010c81534a3452810134a69a800004d84008d35adb6c0000288e8719630d04ca85812dad4d0ceb6604af4d04b1d010004e582e4f2bd3433a0007e1e83681c9adb6c24e87e1e8368022db6025add0fc3d06d00c75b6c1c03fc268646b6db60ccbb0fc1340e4d6db6d86d871761f8268022db7a6c9271c5d87e09a018edb09c717610ba134051d07b506805fda8680fda8d04ae5357b534000009e2d7060009e2000013a12f2f7adcc20004d168a49791d89d8929378ecce80b9fbd34360a8299bb12852535bd2af8e00a230a4d6f4ab63802889b315a0820931b1ce8163f7a6800b4aafb56d547c13a0f2a0d0c286fe543400008840b5c6000884087e5468a52456af2a68000013616b830004d840000137057b79d4480011b074aea9297b1c89a53569c99a54d39c99a55529c99d0175f3a6b6d404c0a6ae44b5b0000051100020820991316bcdb8ec0010fa104c898b5e6e475b0004104eec98b5e6dc5860a8208209dd9316bcdc8e810530e262d79b31344d6f4ab1c011466b6b9e957b8022882d08298713f79b314d6f4ab1c01199adae7a55ee008c8528414c389fbcd98e877098b5e6f90d0c231ae1316bcd888d3010830d7098b5e6cc4d6c012861ae1316bcda8b6010fd2861ae131585e6e4754bc00632802ca02980354cc006318029433802ce6004d601aa66003184016b3002ce2006c06b5d8001e180860a000c5f006181798156606b5ca5ec0078202a58c0078202a5e0031740152c6003e08054b1800fe20151c1ad760007fc080007fc0842800316c010000f7e010000fde01186b5ca5ec007f40a963001fd0200008f82a5e0031640152c6003de8054b1800fda0109451b183e4a5f8c009e2f8a80009e3193e0a5f8c009e3aa963001fb020001fb02e6b38018ae00ad497359f801eec02b525cd67e007eb00b8234a69b183e4d7297fb00268be2d72e0009a3193e0d7297fb00268b5c1800268c60f9f80009c82d7297b001f902d760007e40b5cce0062a802b525ae67e007b900ad496b99f801fa402733c728128c1f252fc6004e5f150001398c9f052fc6004e400004e6307cfc0004dc152c6003ee040003ee05cd6700314c015a92e6b3f003db8056a4b9acfc00fce0113cf1ca0ce8a2b5ca5ec007d40b5d8001f502d7338018a200ad496b99f801ed402b525ae67e007e500c4c7bda0934a800004cc16b94bd800f9816bb0003e605ae6700313c015a92d733f003d98056a4b5ccfc00fc60134c7bda1942929ad497359efc0149952135a92e6b3df8029200002620a963001f1020001f102c7b78003e20412d31ef68a74000013e152c6003de040003de058f6f0007bc08296c7ded14b55d4960f6c66efc0013a135ca9ec007b40b2908325b3dcd01cc58c96cf734008ea4d9d2d9ee68011fa54b67b9a00461052d9ee6801182e2a4b9ac6fc013910cddecf734008cd6a4b9acbf004664b525cd65f8023315a92e6b2fc01195a92e6b0fc01196b94bd800f0816bb0003c2056a4b5ccfc00f42015a92d733f003e8805426d1049af82978c00888222a963001fe080007f82e6b380187600ad497359f801e7c02b525cd67e007cf00b87e306121af835ca5fb0023c2d7180023c2d7297b001fa0b5d8001fa0b5cce0061c802b525ae67e0079d00ad496b99f801f3402d31bf183191a35c60008d080002342d7e0007d821d46fc60c64d3e0a5e30022c200008b0aaa58c007c820001f20b9ace0061a802b525cd67e0079900ad497359f801f24020946fc60ca5f06b94bf6004485ae300044840000292d7297b001ee0b5d8001ee0b5cce00619802b525ae67e0079700ad496b99f801f1c02024837c6061ce81511800f5043a4837ead061cb60a5ec007983a4ca4906fd5a0c04692418f7ab41818e9ae52f6003f85aec000fe12d496b99f801e3c02b525ae67e007bf00b56458c18c868d7297b001f42d760007d096a4b5ccfc00f1a015a92d733f003de804cac8b183291a1b052f6003d84354ac8b1832934a80003c858f6f00079081215928c0c39525b052f6003f107e90ac94606023a009021e4a30301151a4087928c0c047450552f00183a008e58940d0000f0c040003ff010000f5e010dd8b41af0a0001e080a97800c190040def88486a8ba2ad497359f801ff0200008b40b5cce0060b8023cc2def88c8d00002460800012b05f1a0002460ad497359f801fd0200008ac0b5cce0060a802185bdf119367192d497359ff004a41659be4b525cd67fc0129056a4b9acfc00fd815a92e6b3f003f7015a92e6b3f003d38041685bdf12968000049c100000a10c04003f205524465816ee883992829d250525cd67fc012a1d0fc6b02ddd1008ead49a359f801f502a080005110fa32c08b5ba20118e32c08b5ba2031d04b550f00604802159b2eee8839687892cd9777440236e6aa0c4a29ff008d831f959b2eee880c74956a4b9acfc00f5810000464104585bdf1291a93e2b525cd67fc012c56a4b9acfc00f4815a92e6b3f003e5015a92e6b3f003ca8040b0b7be2526893e2b525cd67fc01246116bd4beb0024884c0c285bba20e52400025338a9724b5ccff802522112082284500e740191a68d202001e10214ac9a049a556a4c9acfc00ff044a1ee99593419525f128000a4ad499359f801fa0800002988a3a6564d06740384795934297a90472b2300908e81d22bec9a14ae4922ff3502e11d1ae7af6003cc10ea69434404003c410d7866b4684a6b9ebd800fe10a3846824d08c9f06b94bfd8013c602001f421431c234328cd4000159d8c9f06b94bfd801344b525cd67e007b08278638468a782187d1a073a2d497359f801f8847fc26864d002eec7fc268a521882fe13453a30a00ca06be0003c2043a065069450000ff05ae670032a8046a48206121a000044c17c0007e8213a48206323400004441250000fb05ae670032880431ba48206526800002788021ba9080c394a140008d0e8480c10dd4840602328500022c200c10dd384203031d08a92e6b3f003cc10a8dd4ccd061c9a11525cd67e0078821386ea66683011684828e1ba999a0c0c68e1ba70ccd060a3a00007b084956b06321a03a4ab583291a00a3eebf583293400f25fefd6061ca6267fbf581873a2483681a036c906320d52851f0db24194868f835ca5fb0022c21685f1ed20c391a006c305f1ed20c044d001cca182f8f6906062d011c50c17c7b483051e2861f7e3da41838e8f843b4830e4340585f08769060223404a0be10ed20c0c4d00506282f843b48305174186282f843b4991291d216ab00bad0054bc0061d009ac9cfa068f5a55e0175600a97800c36011939f41ad7180022e0b8af5a55e01752008544a7121a0d8980022a0a22ab00ba70062ac027ba004b1d544a732341b1300044c19452af00ba50062ac027b60065eeaa253a9343e030001445500002220b9ace0061300d29c067bb5121c72f835c3c001496b818002926b8c0011e16b99c00c22016b8180028c269e8cf76a243811d0a9ae30004685ae67003078048119eee76487022a4807c67bb9d921c18e860467bb9dfd21c18b60170219eee77f4870a3a08639be0172e00800011440cf76a1c21c08a18e6f805ca80235cce0060500923a33dda87087063a1aac027920043ecfa1b4a0791be4e246800012617c1800093080471be4e64d1503d0c3642409472a4be03000149025861b21204a0474021ba5c848128116cc090b0dd2e42409418e8075b1206552359b04c3776240947269980a437762409408b301706486eec4812831d14bc0065a025381a0e0aa5e0032b011c1ad718002210210a00010140461a0d8980023e0a8a989451a0d8980023a0ca31001004040000918317a534d0f80c0005115400008d82e6b38019180a95c23be5025f06b87800292d703000524d718002320b5cce00642026b8180028c2d2ec77ca0ce854d7180022e0b5cce0063e0240c77ef686549007e3bf7b453a1818efddb4452d805c0867aedc40e74035cce0062e02698eff538ca8b525cd67f004220400008d087e3bfd4e53a0d8980022c3049b3468089792d81268138c8e0011c64b792d832d00292596f25b0a614119e4ec039db140f58943400011905f0c000464101f6c5a3432887b621268a81f2187b6232a4be03000149052430f6c46740416187b6252d981216284177a343031d6c6a2005de891861c9ad87c0c0004d10f2505de89186022db707ca2b525cd67fe009c8124714177a2461818e80175299230c044d6044282ea532461818b605194175299230c0c74082dad0c64340e82dad0ca469b032ff43b1a187269b604b7fa1d8d0c045b01296ff43b1a1818e81ec1a01787143438a0d487346b6095cd670033c172b84348e049ad86b830004f16b99c00cd04d7060009d0b4bb0d23832d9a00001345cd670032c1000009b089dd8691c29d80833ba1255440e7580898695588c9ad802fc34aac4a5b00af849548839d00434be9c64d60221d8697d394b60281d8697d394e826228d00b1f6269a026e77f1025a014f3bf8833032cefe214e971651200db6053034571655201ac40ab6255e006d900b5c06b60ae5b12af801cbc020006d700981af8000f6405afc000f640400072d00ad8957801b540260d65715afc000f5c042162147186b5ea000890b9b07f800224200008a82f8000f5405af500047c16bd40011781152b146800023880002260ba140008e2d7e0007a60200008e8200008b40812ab34d6bd4001145cd83fc00114400011105f0001e880b5ea0008d82d7a80022b0217e5ac097c1ae5b12aff004785cd83fc001197428001190000f3c05f06b96c4abfc011905f06b96c4abfc0114811452fcb5833a0000f34041e8b143508000f2c05ee6c16c4abfc011505ee6c16c4abfc0112811a11668d0f8000f24041ca584b024d0d7e00078e0200008882000088408219612c196800078a0202186584b0a6116254f801e180848c23a16ef14e8d7e000782036286d2868f8000ff816bd400119045eed68d00000fe817c1ae5b12aff004717c1ae5b12aff0045c1204beda0934210001fb02f7360b6255fe008a2f7360b6255fe008a8238c32fb6865af8f0007e40842a6197db453b05b74003ee056d5000fb8105e50d1f0001f502d7a80023c22bed7b46915b74003e605716aa00234249cbdaf093551f0001f102d7a80022c219e5ed78ca900001499530000292456dd000f7815c5aa8008909344a5ed78ce80838e5ed794adaa001eb020001eb03af835cb6255fe008a24014318ad87839a38af9b7839d1a28d959434e50000236088195b46ba05000278800012a1d5afc000f18110865612683a65000268b5f3e000f0815b67c0174402b8fc21958cba6500027349d00012216be7c001fe0d26de00b9e0198bf0865653a0d7bb8003f41073a1b8c258044d002811ce86e3096031500473a1b8c2580c7410a8a5eb6ff007b822ed843b0960e46821514bd6dfe00f504966c21d84b0089a02a200cb3610ec2580c5d014000a4871f8cb3610ec25814740032cd843b0fd605153e32cd843b0fd6071d0ba11dc258390d1afc000f213a11dc258391a06be5c001f88d8ce8477096011340d7cb8003d136867423b84b018ba29a19d08ee12c0a3a181ab0b90a1e60d35eb62557c0104816bd6c4aaf80217021b0b1435af5b12abe0081c0800040e06c508b1468d92d8955f0040a064400102813143c862cd346c96c4aaf80203032200080c08000098824a4ac31604b40002010200010781025ac3160ce804c96b0ceda29c258675a039d1500acdd4b0654900dd66ea5853a006ab37576d14a3966d5d680e7474b002cb80617b96049a00002020800043c102b2f72c196bd6c4aaf8021c26bd6c4aaf8021a0888dacb98cb00e740000850800042c108b15a346bd6c4aaf8020c26bd6c4aaf802120802142824d05412277631428a5092800052410471dd18a140e7401dd18610a072a8e3ba30c2342e31d0a250680a7345a1a011f28824680510c7ca21934006f2c31f288a5a01ac5043651039ac5f84365b0a8c740d97941ae50bebda1a000023420b6faf091a03295b7d78c9a271c000448429e56df5e52d014715bf8f073a04828e2b692af008d1c56ca32af018e843ede121a014ec3ede3234012bb0fb7949a005062ba174f072e870c5742e8a0918e922501a059d91681a106ef688c83402574377b44a4341c507bd1f76887235b41cf67805a60212f2a042ef47dda20226b67ba0cf00b44047c0c0004f17c0c0004e84f4705de8fbb440c5bd4dee678059e02000009a2000026c2271c177a3eed1051d806b7242de1d0b8447480b1d6022b60a661b842be4389ad82b360a661b842be448b60099616064c2e111d202c7403b05710dc215f21c4d60228a015c4370857c87160469c500ae21b842be448e80d83d0dc23edf21c468058f560742e13d3a40589a026ec3d581d0b84f4e901a2d009cb0f560742e13d3a4078c2a587ab03a1709e9d20021d178068c06814e06816c1a0586804282b451af9480009e26a18a168a687ce40004d135932c0025a08590569af9c80009ca932800256089982b409d0041d6d35b35088702ac12d929b5f94001447451d63815619c1d66f20ab14e857ae0ab0cb60262cf5c2240439d6da8241d0f69ad9f2900013440f639d0f096db2327c1ae5b12affc0139089ac73a1e33a004d8f093581087026c78cb605188b63f2a7c220d6c5f4c24acb0e803f2a4743271885f4c24ac708d00a3c8fca91d0c9c6217d3092b2c26809b21c87c508d048e321f4c20430d0b4006021c87c508d048e321f4c20430f0d6810e43e28468247190fa61021888743f0034b0068b98069480a2c06ba000713802b75000e27004781a00fc1460d6bd40011a815bdca6b1097f8046a06a1429052ee1ad7a80023302b7b94d6212ff008cc080002330273d6a6b1097f8046604000023380ae3756bc50004f856f729ac4247f804f8795b15000462056f8a9ac425fe011881070a5dcd00001346326bf50004e86325bdca6b109dfe013a18cb00004e85b2500045e063273d6a6b109dfe013a15be4a6b1097f8045e044658000265025de454e5af140013615bdca6b1091fe01361000013616c54001168173d6a6b1091fe013615be2a6b1097f8045a040000098c0a6a842eb5e28002642b7b94d62123fc026424ad8a80022b02e7ad4d62123fc02642b7c54d6212ff008ac082d514d8c9afd40013c6325bdca6b109dfe013c632c00013c5b25000452063273d6a6b109dfe013c56f929ac425fe011481054754d6db662800268b5be6a6b1091fe01347422cf1aa0268f8cdac425fe0112813e33b001c2600c66600384c015be6a6b1091fe013938fd26e88a6c5400111812df1535884bfc02230248aaac53400004f855256c94001108101766ab353a100000a4800005316c940011f056e04800a62052cd566e800009b09b25000474102cf2d604b9c0000990b0d86d9e796b067460ed31d604b9c00009a2f599b3ecf4c758338cdb938f0c75853adb0001c0200b22d580044c11295669acce6f6212f803bf8043d6e9ac097a01316e9ac19db31c5d095f58073a001703aa258326800d283aa25852e6ad4f62120ff00acadc04800acb9eb53588483fc02b2d8a800238eadf1535884bfc023894a283545601cce980000ace82dd4003b98054f8adac425fe011444a282b262b0011c0d0a6dc2b262b0031d0542ae1a08500fb8d71400004bc10173412adc0900141041141e456828100014c4ba02400538456586f936810001444ba02400528466cde404dd0120028c381379013a2dc09001445504daeb582e8090014909575b1d04eb6c0796ca73096c00fb65398ceb63032fef3ad8c1d17f79dd6c12f14d7380002588c1960af35ce0000922d30b882bc09db1ce8d6213f803a78043dc41fc35629d01158a3580445629ac35127ab35b6f5b10e53d5813b6d8e53deda19d6d951af75eb025b6cf636719758005248c7f75eb0675b3dd71d1865982dbfbae3a314e8003b61b2434006ad8ed86d91a001772d8ed86e9340065c565b3ec0df29d30000159d002b4a2b2d9f606c469411b2d9f606cc74db30a528ab83b3ec0d98d28235c1d9f606d47400362ae16cfb03622a71570b67d81b31da5d156ea001c9c02d0a282fe0ad306b9eb535884ff8042c16adeee800830b5f40010610001c9402e7ad4d6213fe01058173d6a6b109ff0080602e7ad4d6213fe010f4060438a1ab724004085ab7bba002042e8001c8c02000109056e48008240adc9001004056e480087603148c39a34b7240043173d6a6b109ff00838200010c5f000390805cd5a9ec427fc020702e6ad4f6213fe010f817356a7b109ff0087203071c6381268000104400020a0b5f40010456ea001c7c02000102810000874080004370112c718e0cadc9001096adeee80084ba00071d00800040c15b920020302b72400436056e480086a0322e928c7067400038d80473d6a6b109ff0086602e74941a74000e32010b72400431016a43a5a1a2dd40038b80400021a0800042a0421869048d0f8001c5402e6ad4f6213fe010b05cd5a9ec427fc0213024dc30d219342a00038980473d6a6b109ff00856022b6e186914a92e8001c440216e480085202025b6104901ce841ec425f0070f00898b6c20af10397cdac427f0070d00883396d8415e2008e8000385805cf5a9ac427fc02020b9eb535884ff8041205cf5a9ac427fc021180bd9a5068f8001c2402e6ad4f6213fe010e17356a7b109ff0081c0b9ab53d884ff80421016b7b35a1a0b75000e0e0100008140847e9a091a0e8001c1402b7240040604598fd34326817277000e06010f29663f4d14b40001c0402e7ad4d6213fe010c5cf5a9ac427fc021e0b9eb535884ff80419010d2591ba681cc1ec425f0077e03a50349646efda008e92c8cb8fda018ebd4bb001dd80a966003bb01017de834e8001dc80adc90010704d451417b321a414bb001db80aa0b4c0082828b14505ecc8d251d0003b5015b9200206088a14505ed49b3800013c633c00013c482976003b301541698010104be50a502ec72a59800ec40400076203ae7ad4d6213fe010e173d6a6b109ff0081202f097ca14a05d81197ca1722c5d831d021842940bb1c9a052cc00756020003ab0155cf5a9ac427fc02042e7ad4d6213fe0100c05e061842940bb022f52ec0075202f8001d480b5e14001497356a7b109ff00862e6ad4f6213fe0100405a7e30c214a05d831d000c3085c8b1760c5cd5a9ec427fc021270f9c10b9162ec18e87852ec1a24500008340961ad794001261000045c1655ba80073e0200010b8118d06c8a000910ae4ee001ce80c97804b2802a9245341b22800258ce540008982b93b8007360325e012c600c6324d49168f12e248099484b8b65a33a0b6bb80072a0219946803064cda68009d933096824f6212f8038f0155352cec998cc2cb3b266534b39669994e81e084a9cbfe01c480969a50d03a6307297fc03870141be3412340651e421be3432680d78a0009908d2ec21be3452d00000278812e843f8d0399d1afc50005674f6b2488c0e95397ffe0268809097421fdf68023047e843fbed00c7400218fc41c8e4d00b3a10c7e20e408a8fa10c7e20e408e88d03c89068b75000e9810681e448680d3a340f264680b8bb80073c08aeb74681e549a02e2ee001cd02652dd1a072397328a5ba340e408ee8a0db06800042c16be800216082c346be80021209ca3cad1468000107046bca0009508d47d69a68ab5f40010504000024c219dfb40940c100000a48d7940012210c33bf6833ad893d884be00ed043b9dffed0cb61f36b109fc01d60e9495cefff68a70459f7ffcd01ce80ff5ad1a014bffad093404e4effeb465a00d73bffad29ca51dff86839d0b7941a05bca1a022bfded1a00e9dfef049ad87c5ac427f0072220e977fbc32d80919c77f786747bba6c901a00240a0367774dd2068505108288a479bba6c441a006986800c2cc6825e571470a629a0b53988485f009e2b53988485f009d0ad4e621217c026a08b46699a9a3a000026c20000266082b6530138000219022b6450d0ce87a80002170274e969a0d8b2ed2a412c00004e409dda54867403c9f3369a1817df330968257df3319d8604afd2d7329d0c16a880b4d02a0fa20109600000a482fbe8804674303e28581196c07b8df142c094e80e2a27d28d0000009282b5398848be01250657fad34198d4d71aef412f4c0000051138635de8676d86c8635c7da29d0d5671ae6e10cb6d8db0c6b9b8453a1b559246b8f2e114b0d6a7310905f00a4b641c8d71eb080e743606b8f5b53072d8db1a646b8fca60e7444bf5a34c1d3197d049a6c24b8cbe865b6cd8cd6514334a0940a8c74450e38b5d0696a731095f0087085afb16a486b5a9cc4257c02142000042841052bec5ab235b5a9cc4257c020c2000041840a395f62d693400004085500618af911572b539884af80431000005241d1862be445423ad80f4618ac8a88a845b60508c31591511508e835058b5241a608c162d590d18198c162d691ad8c151d91824455c9ad8d8248ec8c1222a116d800a48ec8c1222a31d0017c1a0063c50d6d4aa28e07c79a34d96a7310917c024c2b5398848be0123045a65f3c0934d950000244200004841052cbe7832d96a7310917c0258800005256a7310917c025c217e965f3c29d6c0a597c11a296d6aa310917c0253402002521f064b3f08d039d6082fb6cc2469b01f7db663269b0075f7db6652db0435bbffec9839d6c0b4f9a021234350fbe6808c9a6c00001344175f7cd01296c1916effed00873ad81f7c11604a4d3607c10f708cf5ac599dc8b607bf041dc267dd8584ad63a182b60a38c0d2d4e62137c01e080ad4e62137c01ec808bb069e140003fe040003d701061a2d4e62137c01fd0200008b40ad4e62137c01ea80871ab539884df007ec080007ec088ba28cd05aa6c426f803f20662001f9024a34e22ad5362137c01f70331000fb8100000a63a8c789ba44c4d8c04c4dd363033a138026d0182f29ad36625ca0262ec972819d0d4222929a0f8a80009a20f52ca5a8c9f05a9cc427ef804e4091a4b1484e80f54b4d0054d3da425a4d3da4675b6a4a111394d6cf8a80009a2f8a80009e20f5349dadb7193e0b539884fdf009a28c9f05a9cc427ef804e42469344e1338bf8001121021a769a03f4ed358104d3f9c25b00d269fce33a02d34a1a044b23412340150dd2591a293400843ea72340e5a0a087d4e468023b6695148a183f96e5d945042476c03b51ec1f95cb6514100b1d84a6a83f2b96ca2820163a0b6205a0681881683403102d0d010b102d1a005ec40b4d065031c62084a74c000056742a0ca38c4119a50c3188253a0449791ac4129ac8add10439d002f8aa6208cb3e2a988253a0bb034a28c1a000040c10e1a0658d1286000438459a150ee2bc3fdcdd0a8112694b5f128000a480f319a2909d00580a9095319602fd4d3a26941a0283e4d048680541843e4d148d003a0610f934526800d690210f2681cb4003920421e4d0046e188619604dc1c3496d1d580068fc006879801b9829600d6400331012ee01ac6e0032f011414989406b1d800cb405c400383018851b98940d71000e0406959000cac054f74c007bc0898941ab53dd980106163b0019480b880077c080007b40969b1686ad517bbb00204302000810ad4f8bbb002042c7600327015c0a002042c80064e0273a6c4246a9326b0e8fe01db0216a7bb3002188000218b1b800c9404437674d88c9a16a93ddd801045499358747f00ec8148800208b25800c8c064a4cdac3a3fc03ce043795d9d36252a4c9ac3a3f8075c085a9eecc00848000212c6e00321016a934930e8ff00f281266a9d9d36253ac760031f010b83431b800c74058e4b4e8e700f08120d14340c6c78018d8086c7469a340c6c78018c80a8a6a5d340934f80c000531d58ec0062e02e4b58747700e68138e974d065a3e8300014446530018a808976e3a5d3429fa0c0005241dbb192eb4039d6c02a63a5d86b14b6d830d9a325d096039d94f0000288aa1ee3001c3021192e84f037ca54c0000a4831f4e00616022c0864ba13c0d88e810c32ba13c0d88ba01865742781b11d03a4d3cd064d004b3349a79a14b401a6ca4d7b4039a72f2935ed0011d635dc00ce81626c5a06b1eee0066c099000cd8143dca31810e41a31eee0066408ba1b9ee518c0818869498358747f00ea131aee0065c08c6e0032e04440dcf728c6040c468c83b8019502a4c1ac3a3f807308c860032a04430c0dcf728c6041448d240001544d19000c981092181b9ee518c0838b4022476c373dca31810915260d61d1fc039131aee0063c08c6e0031e0743324d4d85cee5330100d19b686a6c2e7729bac100d1d62f0018b02c80062c0a6034640031204581a317800c381160d0f800614086986882f0018302a291b8d250f8006040c9f052f8c0091824a629b3800013c633c00013c4417800cf04000090824434cd6370019a0e8e53c29809a78652d19d0100d134d00c6e0031c154728c14404b1d800c505ae06000a48d6fc60a2067401460c65a32c760030410d3f18319694e82fd28d003d57eb4d03524eabd04b4727e755e8667e794b46740072754eea534a1863aa76a04b9d203ff401a60a60fe6403454290ec330fc7203400000e981181a00698340130d0122a9e340e5000012705cf14d561130000a22004b3a8e79a94f000029329c23e0001490094f0000298cb5b19e027400867453c04adee8a7819d00b1a3e812d6d8d1f419d360d00d2da68d830be185825a021277c30b0cc9d91430b14e8295c328d002d1686d3402d6581825b35534cb5960619c1032d6594b253b0314b5965e994eb0400f0da34c103f870c1269b0097f0e1865b04c12fc38619d34171053536a0358d4ace8ee01c5808000e2c041b28d920698d4ace8ee01c480b1a959d1dc03ad01313493651ba41a31e959d1dc0387017a000e1c05a14ac63352d2836221a31e959d1dc0385017a000e140400011581f158c66a5a506c4468114000706020003a701008319a96941b3134000004f858d4ace8ee01c080b1a959d1dc03a5010e8418cd4b4a0da8a747418d4ace8cbdc0566748c9d06352b3a3ef7015913a3a0c6a567465ee02a433a3a0c6a567465ee02b8ce8e831a959d197b80ab09433ba8809d3a684000aa2e9a10002b888c9dd04f033ee30df3c0cd4277430d0ccee8e1219a9a58e3a3f807540831c959d1dc03990113ba483867750221b3569a7418d4ace82f701346327418d4ace8ef7013440530b66a129cc65800027204c166cd427400164d424d0089082c9a8ca06984164d4a740165d28d009deeb4d05408f73a0952406e3dce8675b01023dd3ea32db00e2fc7ba7d4a740001d608000ef810be50d0c6a56747700e9058d4ace8ee01dd0202927c1234194ba2927c32680a8889dd1493e2974490002921c863ba549f039d003ba5495481caa18ee95257e0918eb635111d14902e8a4d6c3a290002688722ba5481e81cb6cd193a0c6a567477b809c848ac574a903d004740e9520669039358104ae95206690045b00ac574a903348063a1664a03430340d65068109fd6d0d00667f5b4685140c93f5824d94f0000288aa19431927eb0ca54c0000a488be9a0002620816431927eb14e80518629fac52d04c70c329f580e639b5194fac008e8150811927c78c52e80a0005241c7e324f9c6039d00649f3d5a072a7e324f9ea302463a00bd6ebf5864d00cb5bafd6294e0aadd7eb14e80526d01a188b88a98c81a069b171153290694a3fb2c4598721a000022c20177fd9622cc0c4680b7d2effb2c4598289a09c540011c4d6e977fd9622cc1c5a052dd2effb2c459848d4a59a5b7acaf22c81268e80aff65aecb30110d01fecb5d9660223400a467f65aecb303134003a1433fb2d7659828b40058a19fd96bb2cc1c6cb0c430f5955659024b1

private def blockRank (i : ℕ) : ℕ :=
  if 0 ≤ i ∧ i ≤ 218 then 0 + (i-0) else
  0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let slot := blockRank i
  let first := (blockOffsets >>> (19*slot)) % 0x80000
  let next := (blockOffsets >>> (19*(slot+1))) % 0x80000
  ((blockSizes >>> (164*slot)) % 0x100000000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x80000020100208080080101008012108380000000000000000040000400020200200404024048420e0000000000000000010002000080080080101008012108b80000000000000400080000400800401002004020058420e0000000004000000010000000000200600801008016108380000000000000000000000400200801802004020058422e0000000000000000020000100800800010200810112108380000000000000000000010000202002040802040448420e0000000000000000000000400800800100200810112108b80000000000000800000000400800100404002040048620e0000000000000100020000000080200101200810012188380000000000000000000000003000800404802040048620e0000000000000000000002000400220800202020012148380000000000000000000000000000002000000080048520e00000000000000000000020010000204010002102021283800000000000000000000000000004010040008408085a0e00000000000000000000008008008000010042102021283800000000000000000000000020000010020000008084a0e0000000000000000000000001000400400804020206128b8000000000000000000000000000200000201008080c4a0e0000000000000000000000000000400400804020203168380000000000000000000008004000001004000840810428e000000000000000000000000000000080100421020410a3800000000000000000080010020020000220080c0810628e0000000000000000000002001000000c0100401022418a380000000000000000000010004002001004010000810628e000000000000000000000200100000040100402030490a380000000000000000000000004000402004018080812628e

private def baseStarts : ℕ := 0xd15d0bd07d00cfdcfacf6cf5cf0ceace4cdecd9cd4ccfccbcc6cc3cbfcbccb9cb4caeca4c9ac8fc85c80c7cc77c72c6ec6ac65c60c5ac54c4fc49c43c3cc37c34c2fc2ac25c1fc1bc16c12c0fc08c02bfbbf7befbeabe3bd8bccbc0bb5babba6ba1b9cb97b90b89b81b7ab77b6db65b5db59b54b50b4ab45b40b3bb36b32b25b18b0eb02aeead9ad4acfacbac5ac1abdab9ab4ab0aabaa7aa2a9aa91a89a84a7da71a65a5aa51a45a42a3da38a32a2da29a25a20a1ba16a0a9ff9f69ed9e39d89cd9c99c69c49c19bc9b69b19ae9a999d99098498297d97897396e96996596295e95995594f94693b92f9239169088fb8ed8ec8e88e48de8db8d88d18cb8c58bf8ba8b28ab8a289a89388d88788086d85c84983982881780e8078017fb7f47ed7ea7e37dc7d67cf7ca7c77c17bd7b87b27a779c79178777c77276576275674c74173672d72471a7097057026fc6f86f26ed6e96e46df6db6d36cd6c66c16bb6b16a969e69368968167a67366b66866265d65664f64b64463a62f62962462061d61861160a6005f75ee5e45d95ce5c15b85ae5a459a59058757d56f56a55d55154553a52f52151750d5014f64ea4e54de4d94d54cf4cb4c54be4b74b24a949f49348847f47646d46245a45244b44443b43743042741e41541140a4054013fa3f53f13eb3e53df3d43cb3c13b63af3a839d38d38037d37737236a36736135d35834e34733e33232732031730f3083002f72ef2e72df2d82cc2bd2ad29d28d27c27426b26125a25625224d24924524123c23823322220d1f71eb1de1d41ca1c11b51b21ad1aa1a419e19518c18417c17616e16615d15314b13e13112511d11210b1020f90f30ee0e70de0d20c60b90b40ae0a80a209e09b09609208d08607f07706b05f05905205004b04704103c03602f02902101500a000

private def baseChanges : ℕ := 0x856b625751493d322a21aa958157bbaa9593817557a99840a29883a298834d82a891858056a997766b571ebba997857467bba997857467a997858174bba8988571bd97875940938772599387725935978758978758368774588271588776735857877672585735aa958581767567621e17a9988576756762571e17a298858376756762571e17918582767557555117057655511705a3958463a49584643fa4958464359584352c9584352c958440352cbaa797865aa89796865a35baa49386645aba9386645aa89386645a41a99886645a40aa988684645a40978764635a86625daa938b625da594625d30a594625d30aa94625d4730a9978717bba9977417a9977417877417bd9c9787866617938786766617a998878674661798867705baa9a79783777005a997837005a9987770665905868576706662574b4a3f05aa868376706662574b4a3f05aa868376706662574b4a3f05877776706662574b4a3f059877706662574b4a3f05b2a97b6850a97b685049a97b68503e877b776850a0837b68625049aa9886837b6850b7988f7f68503a3298877f7068503a987776aa98958677765e5a551798957776665e551797867668623a1705a7877662a79795867697867668bba99685775a978777685a977772685aa7978776599887767459877768599884757263624b45403f3e26059684726763624b45403f3e2605766362594b453f3e26059787766362594b453f3e2605aa8a867759554d4b403f3a35332a2922211a140597918a867759554d4b403f3a35332a2922211a1405a5948a865797948a865aa9978626aa9887867226a392861ea9987a65aa987a65a694847a65847a655a9881655a2685654b26a89782651eaa8477766862491ea3928477766862491e987a777568625749777264621772686459554117bba1908272686459554c4117a990827268646359554c4117a98472686459554c413517857568645955413617a897857568645a5955413617685541b4a9987a76a298867a76aa9896867a76a294847a769786762677766426a59882761ea796806b569680776b56876b686463595655413e3a0582716864595049413e3a0584755957413e3a17057559574a413e3a1705877559574a413e3a170597877559574c413e3a170587756d59574c413e3a17059485726772675a724c85764b978776684ba79787765a4b87766e5a4b8071368771634c369771646259574d48331a0d059771646259574d4835331a0d0573646259574d4833201a0d05976bbbaa97866b989793866ba998776b66aa9886776baa9886776b9771581e77711e9577711ea797743f1e74713f1e878477663f1ebaa797878674666217a99782746657554b483317a9987774666557554b483317a9987774666557554b483317aa98827774666557554b483317aa9897827774666557554b483317a998878674666557554b483317a69887868474666557554b48331786a5905d4aa5945d35b8a5945d3f355d5a2098865dbaa8988685685d93878676685da98786685d598777685d5855635958552fa79795867666581797867668665817a9978676736866581797877768665a5817777268665a5817a79787766617988776736617a9978777686617aea9987e7567594b47413f3e362b2923220d0ca9987e7567594b47413e362b2923220d0ca99583756759574b47413e3d362b2923220d0c837567594b47413e362b292322120d0ca9958375674b47413e362b292322120d0c857567594b4741403e362b292322120d0caa98858075594b4012a69883754b3d129c97876f4d4b9c97876f4d4b97876f5e574d4baa8b87776f4d4b544d4bb3a9987e75675ea9958375675e3d97876f675e4da797876f675e4d76675e544d857412a9978574591297593f129785743d1295544733312b9c95837666544733312c2ba59485767466544733312b8b85767466544b4733312ba290857263514c332b14a29087857263514c332b1495857263514c332c2b14aa978785726352514c332c2b1435271bbaa99880776f65574b35271ba9836f65574b3f35271b96836f6865574b3f35271b9883776563574b3d35271b776563574b3d35271b867761574b3532271b84776861574b3532271b77686761574b4741403635322322160c0ba4928373827458bba8978373418f7f7135bcaa7f713e35937f715535a87f71359787733523bcaa83742f74683f2fa89786766867624aa9978676684a8f86776867554a976867554a86776867564aa9987a77685f5a56470c867765594d4a320caa90867765594d4a32170ca18f87775d594d4a34320c87775d594d4a3432230ca7847562593f320ca0847465594c4a8f74655a594c4a907f7567594c4a4162553594837462553584746255359787746255413593827667553e3567553e35948375665535197067654d4c40352c230c7667654d4c403e352c230cbaa79786733ca99786733c8677733c773c34aa86773c35a0948677443c35a9987a775f3c35a99880776865595041329880776865595041328377686559504132237f745a4d4c402c2927058f84744d4c4a402c2927057667654d4c41402c2927058f847566654d4c40352c2927058f8475664c36292205988075664c49362922058f7f75665a4c362922058f7f75664c4a36292205958476674c3e36292205a776674c3e3629220576685956494136292205aa948677685a59564941362922055a59351f11958470645a59584c35322c1f11a9928474634c4b35322c1f11a9978786775e4d40392c2314a88770654d40392c272314918770654d40392c272314a98176685a594d403b392c2b2314685a594d403b392c2314978774674d4c403a1705a797877467584d4c403a170597867667594d4c403a17059786766765594d4c403a17057668675a55977668675a5536988573645585736455968374675536745a592b9674655a592b8674655a59482b8675665a59582b5a4c414028978770654c4b414028978774674c4b414034288774675a4d4b413428141205948476685541362814120566573e36352214120566573e363522141205594b3e3635221412057665594b3e363522141205594b3e3622141205a997878677605939a887706559392991877065593929a9928176685a3b392b685a3b39978774675a3c17a7978774675a583c17a7978676675a593c1797867667655a593c17984c400caa9585847364558573645a5576685536968374675a553674675955367465592b86746559482b86756659582b776659584a2ba5978770655a4c4b41402897875a554c4b4140288774675a4c4b41403428948677625a4d4c41403628675a4c49363522675a4c49363522674d492c27231413120b0798837667654d492c27231413120c0b0797674d492c27231413120c0b07807047938070472f237f7155472f9287837455472f2370473490837047393480714717715a56491a969384715a5649412f1a9375635a56491a8375635a5649412f1aaa8a7d7167625a554c41402c7d7167625a554c4140392c97876e62554c1ea59387766e62554c1ea997857663554c1a97867668554c23a997867668554c23b6a494847668504a34a494847668504a34a9847668504d4a34a99783746055493586775d55493c357162594d413936352c2b270d9782727162594d413936352c2b270d95847164625a594d413936352c2b270da595857162594d4b413936352c2b270da595857162594d4b413936352c2b270da59585716462594d4b413936352c2b270d95857371624c4b23948573716864624b23b9a998857371625a4b23737164625a4b23a59281679281675aa998827268a9827262a594825794826757aa94825a5794846557a99484585782737167645a594d44413935342c2b231abcaa9582737167645a59574d44413935342c2b231abdaa959182737167645a59574d44413935342c2b231aaa9682716857444036341a17bca891827771444036342a1a1797817344403f36341a1787736444403f36341a17978773443f36341a179781777344403f36342a1a17734036a997837349584941988274494132a89087744932a392867767664d49419286777367664d4941867767664d49413582736867594d494167655a4d41348680745a583422178674635a583422179584755a583f342217a694867768634134221795776863413422179484765a564d4c41403e2a22179884765a564d4c41403e2a2217a7978770564d4c41402a22178676674d4923110daa85776867594d4923110d67594d4923110dbba69880744923110da8958780744923110d76494123110d864923110d92867759492311bc7767635a5349451aaa9493867767635a5349451aa493867767635a534c49451ab9a497877667655a534945351aa697877145a79787715945a89783734535a9988373453583734a0da74a0d8274584a0d74584a0d83744a320d8783744a41320d84745a594c350d9775665a594c350d7567665a594c4a4140352b1aa68676664c4a41403c352b1aa9987b75650daa98857b75650d7565968675653d8675653c987d6c67580d6c67581a0da79386746758a99683776758407764582c220d97837367402c220d97876c605a594b4a3f2c220d978573675a594b4a3f2c2297685a594c4b4a3f2c22

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (12*i)) % 0x1000
  let past := (baseStarts >>> (12*(i+1))) % 0x1000
  let center := (baseCenters >>> (190*(i/16))) % 0x400000000000000000000000000000000000000000000000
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
  let labelWidth := (0x124936db6db92492dbb0 >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (restoreWord (finiteRowWord block (i%16)))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def active (i : ℕ) : Bool := decide (i ≤ 3488)

private def kept (i : ℕ) : Bool := active i

private def rowOrder (i : ℕ) : ℕ := if kept i then (fields i).order else 0

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨rowOrder i,unpackEdges r.edgeMask (rowOrder i),r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 2 k E (witness i j)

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
private theorem diagram3488 {V : Type*} {G : SimpleGraph V} {a b : V} :
    (∃ xs, Placement G a b xs (db 3488).order (db 3488).edges) ↔ (∃ xs : List V, xs.length = 6 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,1),(4,3),(5,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have size : (db 3488).order = 6 := by decide +kernel
  have edges : (db 3488).edges = ([(2,0),(2,1),(3,0),(4,1),(4,3),(5,4)] : List (ℕ × ℕ)) := by decide +kernel
  rw [size, edges]
  apply diagram_iff_marked_list
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private abbrev Good (i : ℕ) := (if active i then pairedRow db mask 2 21 i (rowActions i) else true) = true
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
private theorem page13 : Segment 13312 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page14 : Segment 13440 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page15 : Segment 13568 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page16 : Segment 13696 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page17 : Segment 13824 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page18 : Segment 13952 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page19 : Segment 14080 11 :=
  by decide +kernel

private theorem allRows {V : Type*} {G : SimpleGraph V} {a b : V}
    (i : Fin 14091) (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :
    guardedRowValid db guard 21 i = true := by
  by_cases live : active i = true
  · apply maskedRow_sound db mask witness encoded 2 21 i
    apply pairedRow_sound db mask witness 2 21 i (rowActions i) rfl (fun _ => rfl)
    have ok : Good i := by simpa using (append (append (append (append page0 page1) (append page2 (append page3 page4))) (append (append page5 page6) (append page7 (append page8 page9)))) (append (append (append page10 page11) (append page12 (append page13 page14))) (append (append page15 page16) (append page17 (append page18 page19))))) i
    simpa [Good, live] using ok
  · have dead : active i = false := by cases h : active i <;> simp_all
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (_connected : G.Connected)
    (distance : G.dist a b = 2) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (yes : (∃ xs : List V, xs.length = 6 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,1),(4,3),(5,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply local_search_from_marked_row (total := 14091) (root := 3488) G
    distance cap floor ordinary atA atB near db witness (by decide)
  · exact diagram3488.mpr yes
  · exact allRows 

end Erdos64BoundedCycles.LocalDistance2Region1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near yes
  exact Erdos64BoundedCycles.LocalDistance2Region1.complete G conn distance cap floor ordinary atA atB near yes
