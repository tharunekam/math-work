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

namespace Erdos64BoundedCycles.LocalDistance2Region2

open SimpleGraph

private def blockSizes : ℕ := 0x2013cc8d32ea39487e6232d83027e6d2fdb29000053d5e107b5731d3c61374ad9a9e5c0cb6cba900006c4e46c3a159b0ec5a128cc98691721142a39000000004f9189759793927935cd5f425e5b5b608000000005451677b7b3b37383e3e3d84b8659b918000059435a228113ecba1e0f476bea75e0ccfe36900001c40d74813c9fc6e2d46d7d63009cc534505900008b9e0acaa23308f0a02a0c4e6782e8c86a6490000331e8c8591d0c90288400f6d5137847e3d9f9000000005b7f5e8523341e2a2b5a5a64313e6a34800001f080ca921819c567b57ac224cc95c509042900002c94599a980ac0627a3d1185636330949c2a900000000658238522f3a6c3e731c252f352b3841800000000243c5542883b473c403c472f3c7148ae800000000222554bee08e51c0febd418d3a3a1d32800000000475177b654266f34254e84c45b432b3980000000032577b7a9b438435402634373f303c818000000006f4e7c76994e5531c25f5f9a3b3e5129800000000243032334d3264471d28568a6e8f7875800000000587d62d232665f413f5832373c3f4a4d800002315c84654b3a9d126765b1666b341993d349000000007b3b493d3d882e66226c66673874232280000000054471d315a31394c4c5c7532a685f1438000000004a41432b5b42403c667367c77f261ed38000000001d1d3baa3531313554839995acd59a468000000004d2b58489a27413e4583dc5b26264d348000000002624382b252a3b5128f21c6aa5455c4680000000044292c626cad7645333c53543a3d7d4280000000050233a743f815f3738b4a631383b4152800000000141921485052489939493468323b3197823c6507c3e1d4462003912a490f4710ec420b037a00002796496402b228a85f25918822d9022048a1900000000971b2f4f2e3a7f2e4e2c3b1e32613990800005e2a0c68d349c934753f14d124a28a2da3079000087cb23653190e0e2705c2e50a7b178a86c8a900003e090fc2648424b83b328f8583d0f0a4381c900000000221d25332978a8ac6d5d9e88a57453608000000000000b858e1b3f87e4ecfdd1f864e23a8700000000493b39212a4b265825275565b8c3e6528000000003e35307e7c6d5c673c1d273b5780574180000000032434645805f694455daa38ab58f8c878000000000000989db356a7d94b777dac162d603d7000000002a3236403d1d2c383e5049544ebba1bd8000056c4e9351da5fce89c93c76893b383447a46900008dacd64b81542a1f379598dd4429390870709000000006676b0439d54546d9ca1d73238c43df28000000003c33688d9181bfd27835b3674850785a8000000009a946d6f496d3a36808a98ad5c7f2c43800001f104b2bd544286c712f8e4a234208fc3a219000000005c65ac6b5e6073946c807977254b68868000060221c4a784d6dc8cc2813994aa262cd9aba900000000be701b449a9cae404e348b9f1b6dd2c1800000000f1437c3b6342413e2656543d455458718000000003e521a5a7d43833ba39138703b3e475c8000094a10a85f3421cd4683a9a89a711b91494519000000003f4a585f5d2f173b518e90ad7254244b800000000587a39222b39341b2835533c333066e6800003e24104ed69d6858d71a971be342f0e4862a9000000005d35202b765d24495297f2f0374851518000000004dc42e37373e5b9e53494e53191a9496800000000576076c647554755444d4b541a21222f8000000004c57688a545a596462111918141319488000000008750264032242f5755763d41382233368000000007a741217171d3b693992617d37353233800001f0c22e1a138d0d68b441506c431f0e0744690000000052171b3b3c84dddb5028363a4643202a80000160d09e93241007c471510d24962fa1d6906900005b3bd67333d910742632b18de23188984c449000000005d6b14703d8891504b6c475a6d5e334c80000000060373f5656576e2b9071dc31443c3e2380000000053364046707f73ce882c249c28222444800000000c34d494a4e547e88989fc98e3b491d4d800000000388a30514e5d96ee6c38385f44383648800000000353538465d36f2246aa544603c3a2224800000000636dae7643333d55563b3e424b502b4080000000083549673494cc9bb39484554501419218000000004c524d409134442ec82d362c5d5e552b80000000000009daa8d52cb6fb1d695c23a4c54347000000000000886d023608cda75f19e2b67732697000016c81102551260362f280b874273612c5637900000000222c441f323b9847918039638aa1434380000000057788672761419161c1b214c6872266e800000000502855b25a3b4b6b29372a274b2f2831800000000393b451f2d7b93414e383c313a441c2d800000000435380353d333c282e3d3a1d376069be800000000aed23e45352f7e7c6c5b673b1c263b57800004015c8232219188a4430970ccd15d359fb929000094e3a7b72b36573f829e32546b93827e00f69000091c89bc588d958883716170b66b528dd24a890000301e95eb473909aa49831aca64b2015ce8789000000006dacc26622a4573840634668623d3d5380000368e88a3f4b24144b25cb8af26b280b46e3d9000000003e381c8b9eb0c34f4b4d6e6fad4a6654800000000464a50569a556d64622439468bbb85ed800004b35a542b4a0f0a89c1c98d6abd7eabce25b9000000006d696124549385354d698d44673538458000000003d308a5c78312e292d8c87af38196053800000000584545124a646cd1ba822957622a353a80000000000007351a2c513aa566c9173d73194b5700000000715212455e376d9876222b28442f3256800000000373c1f356c8c88542b3834393b46431a8000000003b4147565a1036325fc7b5e63d77365e80000000000007b05bcd4955b9b52c58aa3525a4c717c57324843907c26cd698c5837030168370d831a00000000b73629712b337cd8d648203236403d2080000140b45e67810ecc0504a124823f24068b857900000000222f2b5b7e36515051273a3a4ad192c58000000000000c386b65b57b4fbb1931192458eea700001d0e524603e8dc6a2c268f05f041e0fcc683900000000e7e53c5159595a243d3b254051a0292a8000000003b812c37324020322d9a1a32304768398000000000000f94efdfcfd37caa357469e9f61417000000001d294b3e58ab8487bcc1c55b484949578000000004a5f495152d2f54b3915141f649c973480000000000005271857af71b38c0f5c384ad1b3a7000043a71392530c0c343a0a04860212e8d09e2f900000000000000009a7ce69a472acf7ef7d719aa6000000001b2c3c2d484c464044cfaccea222151480000000028c48829235f5f29364c58733353332a8000000005a64754c7cabd3587d5d646367fa1a148000000001814297a5eb15c6a65285d403728404980000000032556388483b5d3a522c382b1b30757080000000039522b2b2b404a2a38497bb2ae92bdb3800001c3028852279248a6d309589e3b248f0282c9000063232224f118a0b6561a0dc44271e118984a90000339a0ac76850e08243279504623180e1046a90000319b06c69399888a491e0944a391c0e0ef49900000a86c341529118808baac6ea65a5a201a4c990000331c237189fce177088340838e691b9c745b9000000006c6dc4a18663653f3ca4a727596172228000000004d39212f7b7c53557d6a622c84654768800002b170964c2c928262f602222354cf27559099000000008e213eb0733a343736513d39411a575c800000000000069aecba636d0b67d11dbe579e0c47000000002333364121335a4ba27b4b41534c3a7f800000000d86064747d55616f79707c3d705f81c8800006a396bff5e6faeb9dc7844ef11169a308c44900006733d8b4e1e8e4773d21ba07a384319e30e590000aed0ebed74d9dd50af30984bab91cb0d309f9000044a6d50662f960ca621f970ec957ec3d8bcc9000000009e7482a333565536352f7d9e7d1a78708000000006234303c3d374174bc5f896c39363c298000000006b3635e95c9d58b0afc5ae592e3a3b488000000004c10161c2b5cb581aa4e4c372a206b3880000000054302d38305a513b492024688830342880000000076464d53994e513241485150561141448000024a70e9187c46b0d7024378b89f301a4fe81900000000d0da7c8671ea803d7373837fd6c52c30800000000d2f63b752c4d97b4dc413a576c3c3c368000000000000c58dce1a9edb375ee979a7b429b67000000002f214db99eafce91e060ed584f526d538000000002f36373c4b68aa352f5798365e822d3a8000000000000607d4357d228f98b4e35692859557000000005a8265637391676a4e5759646e6b27318000022940a88957a350d427e1ed9c704f9a1467a9000000002e3d3a225ebf30635899833d3f385631800000000354332437e48889f3c42555138434a4c80000000062433e5076a9a73f4f5858581216181f8000000004c7a77442239221c336e8c37313e27398000000003b345b8e8c26353e3f411a262f3579358000000004f484421252e3d44546092bab983775e8000000002e1c2f6a882b304128383d2c5389871e800000000313a3a3c202a363c803b5346382f303c80000161b8502d178e87e42229288c6db7c5ad8f6900008f5dc804d39a70ba7e3d101204c1f9d9086f9000000003fcdd9545469ecf083d36b45446c475a80000000058acd2f86e34d1fde57741473b20244d8000000000000e5cee74a940e285ab9cbe812a6d6700000000874c4a58319d8b937ad1a565a07847428000000002db540363a3b894182d43b49411b223c8000000006194942c3b404c471f28353d475281aa80000000000009b527d9ed3a951a12c8a04ec273b7000000000000c0f1db4790a84b91016306f22f57700000000484c454044cfaccea222151428c48829800000000235f5f293669b24c4f5396565027342a800000000754c7cabd3587e5d646468fa1a141814800000000297a5eb15c6a65285d403728404932558000000006388483b5d3a522c382b1b30757039528000000002b2b2b404c2a38497bb3af93bfb461e980000a595ca84e251d0cc5b2a108a4450a0b17a8390000861183c211eaac6e331c8ec8a22100dc8246900000000636767568f4c51b080384348505824238000000003038826a62443d36697262444f3825258000020934a28dab854341a0a9488c4045d563753900002d2d100d264998e11b8c4fe70bb8441a041c900007acbde446289b0dac450a18c6651f8f148a790000000000004f670f24535ca15fefe53abf75627000021264f25e3f148b045241548c1317b01110690000a6e5528a680a2042465b1e4843a1e8f0ae439000000000000811c84da4d35d974c6da16cfa23b7000000003e2b6741442333364121335a4ba27b4b8000000005a68615394c65154626b4c525f675e6c8118801d8832bd0c5758c889fa81d7e7d929529afa0000813013034192bd88c49e8b04c2a950c9962b9000012154a8ca4029a352f72fa5728f4faf89e709000000005e3c7983a57d217e769b303c3d374174800000000bc555a6b8339363c2933702eee5c9d588000065325baab3d920a8552f940f8b76dd5e895f900000000d79b77a1a761705dc93ac2a2a560758280000000059524c595510161c2b5cb581aa4e4c37800000000000054835b8a8c16b8616a8bb9285268700000000a04740286131383e863b401e2c333c3c8000022084a254302d51b2d86cbb35832e3c4deb19000000005c63787cd0da76806be37b3873738b84800000000dbcb3335d8fd427c2c4d9fbae247405d8000000000000ccd9b2fc58dce1a9edb375ee979a7000000003d2659592f214db99eafce91e060ed5880000000030334f352f37373c4b68aa352f5798368000000005e822d3a301f28353e485179455346568000000000000805ccbb4f45a358589cc03099535700001e9006e4e339e8f8b46daed656e95299f29b900000000764180572537341a56b72a5d50917e3d800000000473e5c2b2e4332437e4e8ca340465955800000000353d414a512e293b6194932b3b444646800000000222e363d6a94905c374537354b85a34d80000000037452d3f3b345b8e8c26353e3f411a268000000002f3579354f48442125352e3f465c8eb3800000000774439232f1b2f69872a304127373c2c8000000005389871e3039393b202a363c803b53468000000000000dc88f1c63a542c68d5deedb163417000044bb6453d7247f0c6a7c3ece4ae1d91892409000000006954995c7e79408e3f3e6073673e71428000000005a53acdbf86c34dafcee7b3f453920248000000005a6d6e576f4f4b1321252c2f354fbe828000000004341454544466149523aa492987fd5ab8000000004d89613e2b22a938532f357a3676c6318000000003d361a2a486ca19f37474b55501f2936800000000353743729d444a45506d45494746411a80000000000004cb9ad78bae54c74f215097260b27

private def blockOffsets : ℕ := 0x2e1895b60db537568b3ecdd2d9573b187d5ff6ebc4a56d7cad1a1580e2ac4cd5459a9f0f5218ea16253db2a6f134ca5e96a25225ca3af745f528912d0bd4a0d61407f27e70cf7a19e66b3b13e730ece1a99b2273425665cb4c54e982132edfe5b444af499574f29a164bb0c8be4907e51f2ea3af8c70288d2a3177522b2e450de896c91123e1f9043aa5864a50b1261365c21e483b710664e0a9540fef815fb011e5fea8bf7bd7e4b8fb3ddf3183e0897b712f59d9e862bcbd178facf119ddf78bb99676a08ec2d9d6543a809744d6e67f1c40a37f496ee66dc475b484362656b764d4aada687b47c968466cfa119cf5335a165f5acb121915ab1d3962fdec499586b3307cf6044abf85d7c05af1605d6dab9ea970c42dec05b2f8b529566d22c8ee588a2af8cd5c2aab2db55a7aa9df54f67a91e351638a16693de7a770f4e5d09b885335aa5443494368fb451a6f22e954530c889810ed6a19a5429928259900619f9bf3eab87b5d0f4379e44e3bc84753cce7e69cabe38ba07060cde9a1b753366046bcf8d39e19ef232d9263b6cc51f982e82fb7a5e1f4ba1096fe52d36a592acaf1c959282a90e53688a3991429627a024e10897fd9236b234d8454e48753905dd203aa3f5487b710e2c61b38833a3064478c25216e282b94854998a5511420825598468e884e41012c1e3e83a2a06fdd0d92e189a82e81057e10a686137b824e484511082600f3081c5f82cda04d7607abc0cd10130701b20023e4021a80000

private def blockData : ℕ := 0x34c05686ce429e1cb600ba534367214b1818e98f81b26c0012921499c900049f0364c800283e06c990004c7c0d93200094f80f2cf1499d9000dd2a00558d00145812fa0006803e93000803ac580037cc00ad305724001a00eb1200090b81b24c00158600520ae982bd2001a10c00a98075870004f015d3057a4006800a0820013a1805041000a601d614001812f437986e62006a97800c08400421005007d1600151c01486612f437986ee200d14cc00603e0026f00ac807d120013d7b130ae85c617588068a6600301d00100034da004e80c034da005900fa1c0035cf62615d0b8c2ed101ad7600078602182bf057a055200a072001028053b1b339ec4c2ba17185c3081ad7297b001e080a963001e08080003fd0152c6003dd8054b3a06c03dd805680281b80054b1800f0180124750d99cf62615d0b8c2e3841ad760007fc080007fc080003fb010000f72013a00c03dc805480281a80040003c02004dcea1b339ec4c2ba17185c9086b5ca5ec007f40a963001fd020000fe4054b1800f6e0152ce81b00f6e015a00a06600152c6003ffc013d39d436673d8985742e30b9611a1aa963001fb020001fb02515a100698c00a429cf34000004d16b94bd800fc816bb0003f204d7060009982d71d018602660b8200d308016b830004ce0489c454e54b1800fb810000fb8100000988274001809882d08034be00400004ca0666642e80e53a000c04f85a1006974008e894d00d7060009d0b5c74061809d0b8200d2d80119f516a963001fe60080007f980274000602b3a008ba600109df1104c2450000acbe51829678c00ace81abf4ef9097b3f11400056740ae8457c84be9d8888007ce02d8f81047f0081ee76930e034a2005b298701a51002d8cc380d288016c261c0694400b5f30e034a2004423785e4e835c180026a0a8aa58c007f48020001fd2008008b9200105a5340aa963001e5020001e50268401a4d0024b4b5aa4b5ca5ec0078c0b5d8001e30270401a4b00272eed2d09d00d51247684a1228000565f28c14b3c6005676327c14b3c60056400002889d0180691c00a96740d80799009d00601e640274300a02a001263d248ed19d8297b001fa0c163001ec80a9701a00f2e017eb6b63b4a75183e4a5bc6005117c4a000288c64f8296f1801445500485af68ca307c9ae52ce87ed80a4be2d71d05c301498c9f06b94b3a1fb60292d71d00c301490179216bda53a00f23cb5ed296603ec87aeed073a004a3b425340000004f13a000c04f11d1216ba00030159d68401a3700252a22109d31c380d1a801128e098467400d2a169a00a9564b084a80010149278eb258467400698e1c068b4008ac6c98465b2f58d93094e8a58c007f602a59d03601fd808e8c4a0680001fc809d00601fc80a90057ea00260eb88483461452c6003f70152ce81b00fdc0460b60eb8948680000221027143c4e28d0000047c1000012504e8006024a0889d39a680e800180a50d2b4200d0f8011c73ce04ba00030159d0045970008471cf383329b00002b3aa80a580c009d602f71c73ee2fa75f114000564052c06004e901637c675c03dcca6c0000ace814b0180139c058c3753700f738d9eb1800f4816c8a1be3ea6e01e11d00011cfdab196ca6c0000ac8000024894b1800f8c040003e3011426c73f6aca6520000f840416aee76c2c1ce8000022c225f8ed1ad8200401ee8092b3be1c12680000458300084f3be1c32d68401a0700244cf3be1c53b0801007ae029bc677cdd653a052de3401ea8090b34a1a0400803d3011fb0cd68d32814b78d007a2022c708d049a000009908200401e7808b0c708d0cba00030159d00457500084f0c708d14e9c9c10c11d07b99c10c10b08bc23a00db1be08d0c9a00769637c11a29680538a1be11a07390e2861ec234011d1f0a7401807fc0a90057760026b41b40d0a58c007f40a96740d807f40ad00577200260eb686320d03c0803f6044a1d86a6861c8681e0401f902a8bdc0576a002a70761a9a18088d3140a5c06803ee06a151a11c1d86a686062680000988319600009882052e03401f5020000273025dae030005674e80c037840152ce81b00f9813a00c03e604e86015d780092b2a04e85ddf0054b1800f8810000f8810015d6800e9d000180ae271712b6e81c4461c4d43718733c638701bb200b4c70e03764013c1e83030134813c14b7a0c6c04d2074748cf775c01000574a003a73b45fb6c08de4e805a629a06b81800288aa740601ba200a96740d8078c09d00601e30274300ae7c004457150698ad71d00c301493a000602920006e7802a58c00784080007840800ae74004e800180a709d0003014504e4de99ba00003734016c005736002a9d0003014a139272b6ba0300dcb0043a1805732002000014900000a308799cac2740a819c8c3896c5010002922a83001f20a3b99c8c399d000058dc61ccb6c02d2c6e30ea740e31c380dc1005a638701b82009e0f418180988278296f418d809883a93e33d68001b7e00918190ba1f84e04f84e800180a22d3bbe1993b7a00918190ba1f84e04e84772c4ccd9d000006dd802000ae24007539462fd6dc802000ae1c007400002889e630bc9d804af2582f7b3a0028823792e80c036cc0123031d744709c09c82c08de4dce0e02b7f0015ca0e02b7f0015c60e02b7f0015be0e02b7f0011688380adfc0054b80d007ca42aa231d14e4d0000daf0040056fa0021202a8c87015be800917d7a06b5cc0010ec07b053a0300dad004e86015bd8008000783803a40a590df2f59906b5cc0010e40400021c809d01806d5803f0a74300ade40040003c140100008670089ee3f9758e43611c00025c3cae29c29e1400011e815a00addc0054b1800f43005a9f73dc7f2eb0623611c000254200004a8400009282000048a05ae180024502000024d0200008ec0ad0056ea002a58c007a080247cbee7b8fe5d61c4d048400090c0ab220002460c258000498400004ee0495379b3cbdcee3f03ac0b14c40009040ca78000149990001210613c00024433800013a8194f0000298a519c64809d0212c000258800009cc09e30c50129c00009c4084f9c618a066e927015b5800ae727015b58008000004de05035d9ad250000045e04838a340d83000427017aa303a385809783094780004d605608734d0122000248800009a4089ad043812910001290000133815d24e02b630013536821c19d0296f40d807ed00ae928d250087cfa5a6800009e308b00009e200f4cea4128446000159d0000088408a5a67521984a3c00027a0a4b49276914e9b60873a9049ac032a1cea432c1cc0800930b646d550e75229d0000022e0ad0056a2002534a34035cc00103c05c1006c08027ee6b4d006ba6c101034042f4f63412d74d820205808f7d3d8d0ce8000011e110651a01944d140da680000013215ce4e02b450016c450184a11180005674d7018002a8aa012e2280c6762c00100404882002389f25c53620ca61f0212e338e86533940202331940202332004046490401ade00c900567a002a5c903601f24027940202332008082b00a497dffc326be0a59d18d808b82e2b5c60008b40b42a963001e0e00800078380200227380047d50d06c4c00115811511800f05006280008a82f8a9674636022a089895cf448d06c4c00114811511800f03006280008982f8a967463602260a51c044e3000ed495cf4c9b29e000051154f8296740c6c0508495f052ce818d80a50d2868401ace00b947a92b9ea94a6d763000525ae06000a49f06b94b3a07b60298b5c0c0014c5f06b94b3a07b6028c2d703000518438200d65005a7d1aa4dc3a39d366c38200d630066db9535f052ce818d80a4800005240116dd5027431052cef8d808340c4fb5adb335c0c001490e0803574016b149ed04e801c6c5ad980f2091b109d012b94340096bd768d12802bd769a0264000278a58ded72e196809900009a2d49bdae5c5386cc00004e5c99c16ed72e073a6c094dab824d6d8a81c69b5704b5c0c0014900000a4827536ae19d6c014db1e632db00d13a9b63cca7400909435b020a59e31b010a1251242d1ad81052cf18d80830b6510e034f401a2485a68a807a1242d525f052ce818d80a480a21242dd004ed68425b3041ae52cf4ed80849fed3b48284a74e80c034cc011d0c02b010010000f1a01bc1456fdd06a42d42820a3c14b40157f800a963001f2c02e4b7ee8680002270200008cc0f8a00008fc08000113404b40157e800a963001f2402bb5be891a128c80012d0496280008c40c600011281e5b152c5c3dadf549a1210002560c658000278c900011781940002230319600009d0c6580002720a2e5c3dadf54b425190002520800009a31400045a06300008840800009b0800009b82658b0b61ae8e76cc107b811d31ae8e740d59610ee1ae8e4d0119600009a216be58c095ce3820027251ef963027754a320004b862802aed0018a000223031800045c1a565674d366a5c51a0110819a971468045417a26a5c746804d144d4b8d1a012a19a971468045a0400008ec0a90055d60020001edc026fadd0253909080012619c971468047206480008f832800044c18cb00004c8546beb7409d11252e346804884290055ce0020001ecc024badd024d01552eb74196d8894d4b8d9a0124410baaa5d6e853738b80ab8400411008081e02cbcc9a680e08034440139a51a0035029ad35800da9043412c051ae9582023608d3d20868676940838a1a052e03401f080a87146803f4b0e69ac36638200d030044e72c3812c7a2900559e0020001e6c022ece5870670001d9cb2ac4a7414b7a06c03d7015d250d6c08fed2091ac021571fda4326b61c810011505b2362b8fed2296d009d15cfd24073b029701a00f3404ce8ae7ff5200474099943460136651a360523a66d3415002174cc258248dfccc274db018794798cb6d8023961e51e653a014e0da1a6a2841f69c3091a656000048c107da70c24d6c054486bb4e18cb6000000525748b80aaa40052935da70ca75b04344e29c3296db03b24d131070c39d60c122f1a70c64d60c688978d38652d019512e3070c39d86c9452d718386023a0b905386323583047c829c31935831738b80aa5c004d1720a70ca5b6c0232a26410e1873ae31c380d8a01698e1c06c500acc77015498008b3506801566a1a017d99e8d6502900551a0023eccf4d054598ee02a8b0015a00aa2c0054b1800f5c05a7bec664a92d703000524598ee02a890015a00aa240054b1800f540683df6332740598ee02a870015a00aa1c0047b84c99b2e08035b804a7ee132674e8251663b80aa0c0056802a8300152c6003cf0169a51199268000013c5ae0c0013c4598ee02a810015a00aa040054b1800f3404fb4a23365b1ae0c00134434c70e0358805a1006b100eb8cbed288ce9c011257490c344dce81663b80a9ec0056802a7b0011a7764cd934d81fb4eec99d2c01137cedd933a740a3a81a01286d83890681507b80a9c400570d1ae1800242088a0851c69286c86000970a404004bc1434114d000013c611600013c436430004a852020025a0b39826a6800026881a534bc820274aac60819d0d90c0012c52020024e0b138269a000b4a9820254d2a60809d6c070401a440226aca344a05a00a9740054b1800f481814656d340000278c22c000278816802a5b00152c6003ce04bb19584b6038200d1601d52bb1958cedb003395d4c3eb29d0067ed5849a19801d9fb5632cc09bb3f6aca75b01a1006810088ae5f546b6038200dfc05ae180025c2d73df74d6ca81a1006fa0200004a854a78f44b600000a481c1006f602d70c00126151ca78f4ceb6c0a8925ec9bd32db000000525b490701bb80a5b2f64dea9d024a6da4dea96d800d14d6899d1ce80051fdd1ac0206b23f449ad80196b23f4cb60348e596b23f54e514de80dd1ce85428ecb5c71206800007cc09d00601f30260f62d71d48340e800c04741d154802a31001586801e201808d824c9451a007880602320aa51701516800e4a29a00a9d000301445a1006ba02e49456b81800292d71d00c3014970401ad80b4f8a53740a868401ac80aeeb5aa4870401ab809d62dd684e806a9347684b400002889d01806a6027401807840800023421e33268ed19a48e80300ff040cd2db1da53a1f018000a22a804c5af68cbe0d71d03c301496b8e806180a4809498b5ed29d1b0018f2d7b4a5b6007031ebbb41ce80518ee02a150011a543401ab569d1a015ab4e9a054082d5a75490216ed4a44e802a1353a912d7030005243b8d4ea4ce8009a8c35265b61acf0200f4503c8d461a953e2001f25cb94e752a740ffa81a010a5fd41a02001010f0494114fc486808004043415460e029fb001b48229f991a04a0d08035604e821241287c7268000009e20e08035204ecfb084904a1f0629a21ad08034e04be7d84248250f8519c838200d281a23ec21241c8b7c28e8012b4200d18150d6281268035c1800278b8200d0814ec358a0cb604c00404d1d7d9dd86b1429da4c380dd0435f30e037411b30a037419800809cbc5612cd02ee7401435b2ac64d0a8698e1c06c821f86b65594b1408000a488dbfc25b22c1ceb180f84b0d52c1cb6067e12c354b008e80a31dc053be00233e9d068038db3a9121a00d55db3a9323400d23aed9d4a934010e19668e12396cd009470cb34709023b6c36911470cb541239db311470cded412047453300196200d55f7c480681d0147aabef8901a000070d802940abcaafbe640d2c167050f740807a30089028f479cabff9c83400020480b9f8001094043c0403d0805cfc000807008fbe3ce55ffc110d000080e02000108c040c2bdd0201e7c02000100a01285f1e72affe188d000080a02e7e00042101108b9fe00048205e0201e7402e7e000401804bf0be3ce55ffc513421173fc000978200004bc10000f3601554bcb62a84af85f1e72affe38a1173fc000968200004b410000f320100000a4a960180149000005184000029420000149068257c2f8f3957ff1c7421173fc000958200004ac10ca12be17c79caa1efc91705803a054a784f1ca42875e0b1d6db0094a784f1ca428457e0d1db6017529e13c7290a115f83c68784e2f77e04051480400257c2f8f3957f73922d0845cff00024208000121040003c6805663b80a6cc005463b80a6cc004257c2f8f3957eb4d22e010054b006005674a8d460a4221373bea3052192e98474a95aa30520704cc23975182903826631c7a8c1481c13318e8422e7f80012440000922008c12454be95460a42a0f73a0780807fa02e7e000423015c6a8a011b9a00002660c6580002660802f715fb80a9600c00ace9ad28a5ee6ec069680299b001124a6846299d8039730cc62a9db60d518ee029970012ab52860cc9ca586f9b32ae15e6cce980000ace80094705e4e6db305994f9422be9d01698a6b06c5523a66b652000759008c6eac69809d00a88d50f49618ac9c728bfda75b6db6d8b11aa04e6cb6db6db14598d50273a741ee8100f6407e1554c568341e0201eb80b9f80010e8155315a1a2280aaa62b46c22e7f80012e1845cf52fcc00970812c0c2a450c9aa800012a152c0c0095080b2830a91452a4000052654c0000a4c22e7f8001261845cf52fcc009308135240c2a4514eb60508c10848a072d54db052ca08e3e78a760561821387de073b609728277cfbc0e740abbe78246800003c30133622bbe7824d6c0cc26e977cf0cb3032d6b74bbe78a7435d8001fd02b8341e0201fb02e7e00040204570d06ba18201f902d83b80021e0a3b1bca0f0100fb8173f00021a0973670000274319e00009d0835d0c100fa816c1dc0010b04bd456bb0003e6040003e6074aea4aa14fd4da867dc7a273da0389d760007b4080007b40acc77014a9800a8c77014a980086704199338a0bc9d01688a6aa4ad813a9689a8cdf06baf80029319be0d75f0005316c08bcf2a20274602b421a2025b02d70868819d3606965ac096c08ea6596b0674c51ee8100fb0547bf68340003878041cc86c1dc381010487bf686918001c34022264360ee1c0870a18d447fe32340000850bdb074380e160101e0466c47fc1c9a548c000e120111321b0770e04184df08cd88ff80450217b60e8701c1c0225379e264360efe1c0a48897c233623fe031d0000218bdb074380e0a01027c2105b11ff018b50af8420b623fe051a15f19e129216a6b048e82da9d6120d0000ef4040817ed4eb290d00150bc3f6a6b008883cf39450d33bf87029a0802cc1787ed4d60313570501ee0680007aa022e14b834000215020e1470d14b03002520c8a1c699528001d7808a9018012704453f4314d00000990be06000264294000eb4045480c009282000027c2cde19ad26400027882a23a5dc3013819770c0ce9538c3033a05480c00950987c334d0023a73c301293ce78606740606fcd34002fb86386eca8fb86386ece9807ad6a34d80575af4d1bd40d23745625b00000a2235318dd1599e31d7895a9a470002020ce38001010651c000808308e00040418a00040410675d0caccb402cd434450d31f0e03d6040d41ac6648d11434c7c380f481128a1a63f0e041857306b19b2680055663cc1ac674a96018014952b8d3056026e74000846983f02d372b2314d9f5e070e671d00a298ad06811fa450486814b0300246098a03f48a091aca02a4060048410859dfa450c9a0000264308b000099080a9018012e10a1a77e914529d30000159d360a8b250c3be9140e76d80a7cc77d228023430efa591604740c2bb3bf48a2935b6c66cb2574efa450396db19b2954ae9df48a008eb00827e994f991ad801e5fa653ea4d3602519f0000517017d0b2fa451f396c0246ed9f48a3e73a1cd31e1c070408cf281a108cf68343142a5689e090d0000111054b0600444112b44f048d0094481ab44f0c9a0000009e2e9c01c073829286ad13c52a5803002b3a128a18b45e07328a18b446160474040c7b689e29340f36ba1e0808a279b5ca5c3d901144162863f71781cbcdae8782023279b5ca5c3d9011914c50c7ee2f039d048c744f0c86801ec63a278646b1847463a278a4d00c913831e2f03966018d2e89c18f1cd4063a1301a024c0d0341530682960c008f83e281868054418011d0412951468054418011b042bf2a69a02aa5315423fd50254952c030029200000a30800005041a08ff5409d00e511feb9e996db4c2b048c7fae7aa75446f8e78e8e766e7e00043604ca237d974e8e740047f9a0732d012c8c7f9a0753af11be680739d01663b80a24c005463b80a24c00447fc23365aa5803002b3431dc05122002cc8c7fc233a6863b80a23c0071e237c101373a0037d4340714215622afe8d0a500000928200004bc10d8a1f1268a80257b8db143e65497c06000292000000298d1c6d8a1f33a00719e58a1f52db30650c867aca07ce6a9170143f800aa7170143f800aa5170143f800aa1170143f800a9f170143f800a9d170143f800a9b170143f800a91170143f800aa2a0287f00151a2e0287f0019bbd6acee512df72c5a6c011b738ebe64d3601538b80a1ec005eedce3afa9680055db383bf39d808a78fb383bf047400285c7123402236285c7326808745ebbdeaf9738e2d00f051d17aef7abe5ce48d1c17db944a3c0e70b1d002ef7abe2d3088d36008e2f5def57c5a65134d8054e2e028670016545ebbdeaf8b4ce2d16ca2a2f5def57c5a691c03c28a3cfdb9cbe782c31a3a14b0c0081c09c2818340540300205020930d01500c0080c084c686aa571543340e6435ee1c3813613990d7b870e04d13990a5b5ee1db813443990d7b870e04d4133ca2a72a580c009c800004c8400004cc1983617401147d5340e6435ee1c3813441cc86bdc387027c2a59df75cc86bdc387027261cc86bdc38702743459df774008ea68150a4748faa4a960180149144748fbac02ed0838966c02c6bda10733a1663b80a114005463b80a114004335340a8a4c467aa4a96018014928988cf7580bb6a664b6d8058d7b6a66ce8037d41a004cf547c486802a3070141b800b3d51f1234a500e4f547c49a000009b080e6435ee1c38136119c7aa3e65a07321af70e1c09908aeb30a48431cc2dc8a895645f0143cc86bdc38702788a87d48431cc2dc8a895645f01c3490863985b91512ac8ae7038700000139135e0431cc2dc8a895645b0c143a004431ece5b91512ac8be0184d540190863d9cb722a255917c050b652000029233a69210c7b396e4544ab22f80e1d6c36f210c7b396e4544ab22f80e16d831bd1e4218f672dc8a895645f0243aae055a00a07c004798034000caa013a060195402b40140e800a601a3a018075a03682bc0684c14ee0601d5808f703400007a2027401807a202770300ea405706874018079e021d0300c9a010001d3809d0c028150013174541c340000f340400064b009d00c03a5010014098009d00180888274006023609d1f1468740180796021d0300c92010001d1809d0c02811001250000478400011904519f34d00003c901000191c02740300e840400501e00200002789d001808d09d001808b8230c6f8129ca343a3c0301598cd40001599d2323a3c030159d00e800c045410000454104f0c6f833e201808983278632550a74005635c0e24d004f6b1ae0732e800c0468400011a104fac6b81d4e87401807f408740c031d80459a86810689e0e03f6050689e7018e4027400602242c3accf468113a20c03f2062744c031b804d138070238cb4758cc934344e01c08a201d001808a206b1d63365a8700e0464f400c0464903eb1d633a7400e14e57a86801b712fd1a01a2ecf117926ca78000144550065000044204c79e22f652a600005240228a601009c827e4fc9ba015ac3353a465e0000ace800000051109f50c04c9d3843033af80c000511544ac681800508452a71891f529be1b00014994f000029294f0000298ca6c6e1800531129e000051852b3e20389d6558d03000a22127240712cd86849e7240733a6cc2e4d7015e10026b140712db60cc8ed6280e674026bd81c4b660cb3eb3898753a004e8a6801ec93a6a9a49d374030543400d60a8d00082a68022320eb40095e630044f81f318026741d00c03a4119c80701d209172fd0343a06019e808000e704e86015c50020896dae5ec8343a06019d808000e504e86015c30020b5ebddc1ee43403b81807182618b5ebddc1e311aca020cad062d7af77079c4d0000132184580004c8403f95a0c5af5eee0f48b41518200ccc046953cba08b7eece00f2c71a03000ac8d100662023129e539045bf7670079a38200cbc0454f2e822dfbb78e079a3a032fda18b5ebddc1e913430197cbed116fdd9c01e58b605b14b37bfedc76209034740180d0024c0d0025c1a02c28c3400018f80800011481b16031a22800031d0100002270200004a4119a03588040225030b9c56800000288c40201118156f9cd9900009b0ce5400026c2007beb8813a02c14a6a64000278ce540002788035ee0a50274016e0893619d802dc12f8b629d011008045c1550229a000bb8135b1008044c18fee0409d86c257d3460833a000060a0220a8d008582a6b5015b9075b280067c0c2cbb80226cb88a0099d0369400336055475e0112e71d7804ce842804750d8c00023e0821415c0e24688b1800047410546105703a9366400027c339500009f0c600011b04035634420dc039ca148800056633c00046418cb00011905a00410d1083700e08ce0600026c33942c0004d8400004d8401f018000a4a086884189403863a002ae6344208c981c116c00fd1c798a6c53a038f39dd6c52861a63bbb039d8cb00011a18c300011a10028cf84093758c300011610000022c26ec67c20ca88c658000890835374bb19f085329e00023881a5d8c5e10073b19e000228b004a3a0c27c214b004f74213c200e741008a1a004bc09a35940118ede0812680000990aa0156ede0832e84000149a400009e2c0657eb76f0429d0000134400eb741b410a5b6c114b742d04039d00c176f041935b6023a4176f04296f40423920f5e08073b60419c907ed04039d0015490025990e02a92004958471200d16802a8e004c55558475201a3a1805514008511555611d480d0734fcb5a8470440dd85063293f2d6a11c5106c10002190307e00043205229d0c02a7e00412e46527e5ad4239221ae8c80012a1294000045c13eb23527caa508e1623401d2900024c23673d646a4f954a11c344d0074a4000910ce440808982c61cf591a93e5528470f174448001593400a1873d646a4f954a11c021d228001078107c50c39eb235245528470f18a00041a042286142f591a922a94238043a01dc40808b095396d1a0005396d34d80d9da62c12de81057698b0cec00a36d4c58a740034a8680a298ab69d1a000001230594ab69d3454007b7559489525f018000a4800eb7559499d000c137594996d8c1c2b04dd652a74c1f1132a449a6c24a44ca932d9a07896522654a9d800a2849cc891ce8092854891a607c250a91269b04944a15265b340f12ca250a953b0014509f821239d019e5068049bcf04868008b64de7864680084eda5e781c9ad800d0209db4bcf0045a001a08276d2f3c031d9981b4104eda5253c051d2205c2051e64b324803400183c02a5e0032f8054b3a360197c02230d564b33480680030680400197402740c032e804835592ccd203400182c02a5e0032d8054b3a360196c02455875cacc8881ad7d00041606956159000c120194158200cb2011d60d6be80020902000106100008240b200181c02000108c04e8018084602c10065700961ad63dde001038163940020702000102174003028058e500084202c71d0a30108405c200caa01235228d6b1eef0008140b1ca00102810000862e80060300b1ca00107c058e3a146020f80b840194c0266af48126839ac7a96747ec041d01638e8518083a02e7b1aa59d1fb0107404e8018083a02a59d1b00ca2013a0601944029400012905023357a4197358f52ff0020d80b1ca00106c05cf6354bfc0083602000106c054bc0064f0080032780523a201809382715e3357a429d6be80021e0f8a304019340253ca0d6b1eef0008682c7280043411c200c960139e50d1cd63d4b3a3f6020a809cf6354b3a3f6020a8094b3a360192402740c032480422a05d9ed1a39ac7a97f80104c04e7b1aa5fe0041301297800c8e01000647008e8006025c273767b4d1cd63d4b3a3f60208809cf6354b3a3f602088094b3a360191402740c0322804a800012a11cba3c12e6b1ea5fe0040f0139ec6a97f80103c04a5e0032180400190c0200000a49d000c0498447cba3c33aa80a91d1b00c820184e5d0e0e65299d1803014994e11638e8f5180a480a9e0031f8069797438399d008d46774383a966d8496d13ba1c0e73a39ac7a96747ec040501638e8518080a02e7b1aa59d1fb0101404e8018080a020f267a340e6b10a59a47fdc080602c41a4751c08060280f267a680e6b24a59d1fb0100405923a146020080a6fcf23325a039ac4296691ff7021f02c41a4751c087c0839e7919b393979e4674eb9ac7a96747ec0436058e3a146021b02296746c0317804e818062f008a1501a941ae6b1ea5fe00432058e500086408a5e003168040018b4023a00602030272492d42435cd63d4b3a3f6021702c71d0a3010b8114b3a36018ac02740c0315804228000402042e492d4646b9ac7a97f8010a8163940021502297800c520100062900800009709d003010f042e492d464d0546080313804052e492d4a54974003150163940021102c71d0a30108817080312804f2d14ba52541ce82a00a5d2f66a0e5497af0018880b9ac7a97f80106817358f52ce8fd808340a96fd00621009c5e2974bd9a804740014ba63dcd402288a5d31ee6a031d02a0746c030d8059172495a1d48d0151c0061900cae20bfb83a935501503a360185c030a883fb80e72a4000052654c0000a480a8e0030a806712441fdc0739d01023441fdc07045b66ba00180808e100611009e8a08d107f701c31db3401411a20fde381c51db001411a20fe3d381c71d052f00182c02000c160110b3506b9ac7a96747ec04141638e85180828202699e86839ac8a96747ec040c1644e851808182869a67a253c0000a23a0e6b10a59a27fdc08082c41a2751c08082098d1992680a8823466c9a0a80d411a336549740031e04c71d0a301061638d13a8e04184f2dea08d19d3a0a80d4162d99d2a4bd7800c58139ac7a96747ec04317358f52cd13fee043138f6a0916c26e740054127dd84dcbf5049f761308e8640030a058200cd4051f2ad06852ce8d8066602740c0333010e099f542434514a59d1b00cc404e8180662020267d5091a128000048c1708032f01356e99f5464d000004f16bc50004f1000009082e10065a0258ee99f54a5af0500056754bc0065602000cac04c320701958082a2ba67ea1cce414b7e8032901409515d30f7a808e80b76797d529342aa5e003250100064a026190380c9404457672fd4396c28040014927b315d9cbf5011d0036c576723dea022cd867a7a2bb391ef5031d0a5e0031d0100063a0200c7bea8c8d01c200c6c04f218f7d52935502a2746c03190141f820aa4c3235f04601a2a48152c0062e029cb3c105526191af82300f1d6d822b42105526191af82300f16d82564d08415498646be08c0021d4414e818062202b006a97800c3c054b3a36018780ac034608030d012580d18200c2c04b03414b3a360184809d0300c2404d0a8183414bc0060e02000c1c047400c041604e70d052ce8d8060a02740c03050108a0001048118d052f001818080030301000012e13a006020702208a682a296dd0060202704b04d525cf0c000a48a5b74019f0217ca0809d0012a6b412db7aa8505f2a6b433b6042df2a206d14edb01daf9534258a74450540e8d806540b9c751b089d180c04b861173ce8f06025c20a8e003260650591f4d540000950b9e60004a841503a36019102e52c0712a4000052654c0000a4c227460301261845cf3a3c18093082a3800c7819b24580e275b030632c0732f58a8a5b74018b02709418cb01d4eca5b74018902138ae9603a9db004f1ca941d4e8540e8d806140b8e8fa3580f6187038935b360a32861c0e65b36c0bf2861c0ea7400cd41a0303350d011821ad2271189ce0c588d250004086b489c46273831a26ce00004f18cf00004f100cc20435a44e23139c18f168382830810d691388c4e706021a0c20410da44e23139c18187403f10435a44e23139c18f1341507033c410d691388c4e706021525cf0c000a480f19e2086b489c4627383030e80033c41043691388c4e7060617ad8159af19e20821b489c4627383050e6039f841f10410da44e23139c1838736084f1810f421b489c4627383050eab40538034000cab005e40559806e1028001952008001aee008c06b5d8001e1402140ab40a0003af804c381ad7600078300800078300c60a0001eac020003ae80474941a0c2800042101b856040328c01693ba5a1a000022102d7180022102000107c0400011a81604032840130bb48246b5c180026a0a8a00008cc080007a5008430bb4864d464c000144551ae300047410000fec0400004cc173680075500d2b83f0c2ed229464d733000525ae06000a4800008d82d760007f202d7060009882e2001d4c02d7030005185a56f841752039d0a80002320b5d8001fb80b5c180027c26b81800284323ff842ea4072a4b5c60008b820001fa80800009d08000029886bff085d48011d66363effe10bb788022cd8d96effc2176f100c7523b4c1011106276982022208d7b8e00095a021f082efc9072d000011e120f3ae8e6fd1012ac06216f84177e4804634202db184177e480c75b000004be04d7e0007d20200004a70141430bbbe2526b61f0600025d026c30003e7017c1800094a027b4820bb7441cb7a0000096c09afc000f94040000946024724105dba2011de800004516bb0003e301531ae3a0eb01145133d3dbac4a6410008cc8800119338a1edd220e740cf286b280003c2804279469921000f0601904002220c820009109f7bcf69a6c9080078100c820011e19040012c573dc7825b7a000009340c1f20010b810000125405052e7b8f0cec0c49cb9aef8f14e839b4003968041d62d1ad8233d3b8849adb6d8000122810000091a0281b7d3b88cb6db6f83000121811f06000245809e9fb7d3b894e803250d71478b07c80041204382a08c946be0c00049410f8300012d060200103813e0c000485013db71969a000048c154000012b060f90008140800009060252ee3212f830001210400002921f060002520c0400203027c180009020251cbb8c8ce82a12b54a0b53232a4b5c0c0014900000298a9e505a9929d01552c6eea64a581f460002442256724eea64a74d8c539772753252db4c6915726a321cec92292d26a32023a008a8cb46820200101044942a8c849a08080043842961546465b00539658551929d06bf0003d6053294680f830001238124d795a680f8300012281496b4a0968107496ff200243029d965ad28668ca28ef84228031d0a5b11b00c430049b283403650d06bf0003f41b1514246da344506bf0003ec10000252095648d849a2aca0d51d648d8ca92000014216b8180028421451d648d8ce8d851be5923652db300003cc1298e69d1d601e60eb81c37d690d87343b4182029206bdc70004b840e196d86ec39d1828eb5f13652db6711000fa816d08e196bc46c39d1b07509248d8c9a36329612491b296c6845945049486c3983e5c0004a50a28f9986c3993e08073a0317c100e74060f8201ce80b9f04039d01296f46c03094016bf0003e4d4b2282468c539a7475807a409db04039b016cca068e2001cc8094c3d730906962800072e02436c3d73290d08a000023208f391ec754c1c8d000012e12500001170423647b1d530089a000009e2082186c8f63aa60316800009a204b0c3647b1d53028ec3880071a022b0c35c23d8ea981c76480004b10c23647b086a980c4d18070d91ec21aa60516c9200012904274e1bbb086a9814740465f0f5cca469981a2d9f8ea983934cc34296cfc754c022cccc3428a5b3f1d53018e800fc755ee30110d00a6a1f8eabdc60a235b040fd350fc755ee307134d80f657d350fc755ee30916d80e453d2a1f1a8738c02c740001d30260680de0d083e08073c09e1a2947368007340f8ac38d00000498471000e5816b860009682c53453400001221547368007240800012b04a59a6a58ca6d76300052471000e3816b8600094826394d013a000009221ae180024e0995735096c2420004a4c72cab9a8ce86506894686b8600091083ee8b4d6cc481000962472f64412de9ae18002488000124480b65ec886766c16cb1ae4453a026dab46b61e9bd424d0d846ffa6f5196c6a37fd37a8ce80a928d0185194b4dd406496329095200002888d06d9632919d981e5b2fa96929d0c11e58ca46586e8f2c65253ae82fa0ac08064900b60bf740698d52ce8f601dd80b1aa59d1ec039b0152cedd8064700b192085f4c81a6354b3a3d80732020003b9016850c1a6354b3a3d8076e0200039701000082c0861a0428000e540400076a02c080641008c68000025e0b1aa59d1ec03b3016354b3a3d8072602a59dbb00c7e0112c535f388000a70aacbca71608003b1016414b3a3d8072202724b2cd7ce20002942000014900000a10800005285d244000a48000028a0c100075e02c8296747b00e3c04ab94b013a013a396025e84a708b9ec6a96747fec05041322a59d1ec03ab016f55ba39606700a31dd1cb053af9c40005116ab0a5671025ba708c9ec6a96747fec0525ca708b9ec6a96747fec05242ae56710675aac14bd9e04b66dd080002920d6b97b3c19d6cd8a56613c1960cdb23b656613c29d029470604b5b228003b2047aae51c1833b0518f28e0c29d0223528d6040993569adb619052ce8f601d1027a95935096db2280039e04739e564d467522803283400008382018206121ad825315003743040ca46b61d05000258ba0a0004841390c3e8c2030e4d6db108b9ec6a96747fb012e1845cf6354b3a3fd80922893861f46101808b6d883dd16354b3a3fd80950c1ee8b1aa59d1fec04a4f631c30fa3080c0c7403e8fa1830e46b03d187d1f43060226b609b3861f47d0c1818b5b0148e187d1f43060a3b0219470c16ca183051941dc001098c1dc0010941cc001096c1dc0010910ccce18c8d03dbe218483581cbfbe218c86b010bfbe21948d6c07c2fdd10c3935b6a9282415f0bf74430116dc24a00014984940002988208e2be17ee886063adb01b15f087bba21818b602c57c21eee8860a3adb602be117374430316cd818ce2be1172903031d4d940681b281a31aa59d1ec03b4129676ec032901412cdb41a31aa59d1ec03ac129676ec032701232cd848683d0007482257e32cd8c8d0e57a000e70432bf1966ca4d94f0000288aa4a08018af8cb361ca53c0000a4800005240000298c22600014c4140315f1966c39d6c00608df1966c045b6d8190618237c659b031d6c006183f1966c045b6d819061860fc659b031d6c120af8c149b0e4d3607308af8c149b0116f40da08af8c149b031db017341046f8c149b051d264a0341499281a05332d0681eb2999090d3023d83b0cdb493288d0328043d83b0cdb493389acdaa0920821ec1d866da49a459b8c9800029208bd0410ec0d84c5a40c58eb304105f07619b6926716606a6820be0ec336d24d23ac11021ec1d8777da49a44d6c044a821d81b0d9d6903162db005c5043b0361b3ad2063474601a02380d052c0d00e0d00e1a22818d128000012e13c4714d000009e27c540004f1000004a8414c73534000134436965a47013652dd1c0ce80000096206d59a6800f696eb0254b4b75813ad9ca102c4a35b1d0500025420e674c5a6b558000049840cee9884b600001491d0500024420a19dd3119d6cc14e704db1196cf429299c136c4a704497b09b220e7404bb168d603d0a2f8849ad80a7145f1196b604da8e2825a4426a1511e818c143b019a8e2825a4426a1511e818c1c3a700687700d0db01a6428c0d58a0000fb810c1b0400084826c18002120801c50da50515c9087346800012613a3200049840000123054f08e049a1280002442154e473c238329c00012c44a780001494ad71cf08e14e80919ebc2385291619f708e01ce812a1611c091a00e11611c193401373c22c23852a39e11611c2993d4003fc18bd4003fc183d4003fc18b9fa001fe0bc4003fc15bd4003fc161b1c41191a09a5068213b9ad0d1140a5ecd048d1ca380004b8412b93865ecd0c9a39200012a1119600009e2e327865ecd14b4728e000126100000268b671c115b340e76cd9b2338618456cd004740709eaf668a4d18119c13ebb340e583a43827d76681ce8c09be2f6686468c6a57c5ecd149acc0b8115f2ecd039666148115f2ed7379d0a3a0c703522830680001070402450d6c4aca20211268d6ce8280012c5d0500024421ca3849024d6db422e7b1aa59d1fec04b1845cf6354b3a3fd8092222678e124196db41ee8b1aa59d1fec049183dd16354b3a3fd809487b8e78e12429941dc0010a1021ecd048d021f4b048d607b1c3e961935b019e387d2c52d6c13451c305d2c0e7604328e182e96008e81e6a506b039aed5a1ac042bb5091ad807e15da8c9adb541292257e15da94b6e1250000a488494000298904715f0ae541ceb6c06c57c21cca8396c058af843995008eb3015f09a92a0e5b6c06b38af84df80e76236b24800dd901428a36b2c801a5c005eb8022e01e490013418db18b5911006970017aa008b80791c00606e31b6316b2a201a08c051d86e31b6316b2a20340000e210055814c6f06e31b6316b322069e0a2b057ba0403d480478147aae3f05c67a21692d106800040d010e7e00042901780807a700b9f800101a011f795c7e0b8cf442d25e21a000102c040000427013857ba0403d2804000202c025c68000409010e7e00042501845cff00024502f0100f460173f0002024025cd0845cff00024302000048605500007a100d2f2f8ac1d08b9fe0004820400009040800005258d03000a480003cf804000028c2000014a100000a68341f421173fc000978200004bc10ca1565680007088020df2b6edb069bdf0aaa13c1742aa8cd0f09c5eefc080a2f0080063ab421173fc0009282000049416340c0029434a0001e4c02166ac680c002b3a0001c0e00aa35c67b5f510b3274a998d0139938b3404e6ce14d0139b3a00000efa011becf5b6c141001dec0237e43ecc9d0845cff0002488000124400bd56c5fba0780807fe02e7e0004250158a51aa2804682482824d00001330632c0001330401418c1241452c680c002b3a0000fe405ad2894118290281cec1a02650460a4229808ec01141182907853031c680c002b3a2a4a08c148442611b450460a4122844ca3b6c01a4a08c14846a13328ce980000ace8002823052150784736d98349416d429088c1e51d0141049050c9ac361541082148140e5b0741001d6c02375652c1433a01512960e7acb1866994b04ba75ceb6db6db6da252c1c273a5b6db6db6c3d2960704cdce83dd0201ed80820abbca0d0780807b202e7e00043e057794344501977946c22e7f80012e1845cf637f000970812dbca6aa00004a858d0c00254202896f6a90000149953000029308b9fe00049861173d8dfc0024c204d56b7b75b0282397825aab6c0a59411cbc33b019a30411cbc53b604bca0cefaf14e814def68d0180003c5016c44def69a6066d64dde096d861847cb26ef0ce853a2003fe0564941a0f0100fe8173f000203022b24a1a0a7422403f6055076200402051d24a34450780807e40b9f80010f04b24a6ce00004f8633c00013e1053a11201f702a83b10021a0955a4b54e8800fa81d00007d40abab2b067ac241350cf58ed6339eb0107334e8800f7816340600159d0000f7810cf58a99b39eb357d9d33d6325ece80a1d25a6aad89413b28e1209466f829d78801498cdf053af100298b6045ce18217c524011d180cc104217c5240116c0ab041085f14900c74d81860849a8a48022d811c90c1093514900c74c51ee8100fb0557bf6834000202087aa0e1701c3c021eaf7ed0d00000e1a013990a83b17021c25fdff848d0242003858064642a0ec5c0850a1d3feffc64d2a090800e12019190a83b17020c27dd3feffca50210f541c2e03838062f99e4642a0efc5c0a48855d3f9ef839d000021887aa0e1701c140221cf9fcf7c1cb53e73e7f3df008ec047e73e7525ef80c7415f941a00003bd011026bf090d001544135f8c883cf39450a33bf17029a0802e68826bf29342e0a1ee9503400007aa0370a5fba741a00010a81070a3f74e868c6860012906450efea91234ca1920c0024e0c840075e02229fa3dfd5264d00000990be0600026421920c0024a0c840075a02000027c2dbc7bfaa54b49900009e20a88e2ae1aee848e704ab86bba12047153186bba1204741920c00254231f1efea95268011c73c6bba1239438e78d7742408e80c1bfbfaa549a0017b87fbba22b84547b87f8d40bb9d300f48ee542469b00ad4772a3268d8d4691da8ee54a5b00000144751a19a8dc5439b433417dc5404691c000808338e00040419470002020c2380010106280010104185bd92a32d00d933d0d0228518f1701eb02354d919923408a1463c5c07a40ca28518f8b810615cd36466c9a02a1071e69b233a5f018000a483e0434d3c81373a018d34ca9826e530869a654c1308e80522941a049315a1a0c6860012304c500f92141235941920c002420810a3be4850c9a0000264308b0000990832418004b840a1877c90a294e980000ace9b054692861fe90a073b3014bb8ff4850046861fe91ea808e86057477c90a2935b6c66db495d3fd2140e5b6c66db164ae9fe90a008eb00827c97648c8d6c00baf92ec92935b002177e9364872db0048705dfa4d92023a1ca31c5c070408c9281a10d5c904834628323a6ae48643400008882c68c00222084f9b7e8148e46804a24185f36fd0290626800000278ba700701ce0a0430be6dfa0521458d018005674250430be6dfa0521c650430be6de64829123a020c289adbf40a4289a079a9d0e2404513cd4c6ba1f4808a20b0430a26b6fd0290e2f353a1c4808c9e6a635d0fa40464530430a26b6fd0290e3a0815dfa052390d003df82bbf40a4088d0197e0aefd0290226b6063449f0577e8148316d8c2324f82bbf40a428e82c0680930341d054c1a18d180045205214061a064460011381012951468191180044a040a545340554a62b0632a6a92c6818005240000146100000a083418ca9ba01ca2352ac25b6368ac1231a95633a918d6f7594ed0a4e513990a7bbf8b815d404dcfc0008160271183c4f2c1ce8008c681c4b404b2318d0399cba318d03a9d018d03000a109288d08cc96b28060014c4ab3231a119b39403000a2262d18d08ce9c1a31a119d3a02a01a7798413526315008002920f7634ef30826a4ca3a1b0034ef3f8126a4ca2db024e8d3bcfe049a9338e800e1a048a30ad18d0114000024e080001208119a2a0095ef28aa4be0300014900000014c68f28ba006cd89adb30660e73c409d00e59935bd0000009a278e4b3204ec01c9634b0674d802356535b6c032cd2b6b6db6db6475268ac274011d4680448ea6808cc8fad00f12e6038996f060733a0066a34d802366a6806ad91467ad0000014464e283327300fd3d6ebb33a7404cd10cc9601e67cd55e19d18d30008340b42806a25a0d0640c0020b020245f5d49190d0640c0020902043eef55490e4686aa571583340e6429ee18b81344e66350a7b87ae04d11cc853dc317026c23990a7b862e04d4133ca2a72c6830009c800004c8400004cc1983617401142b29a01cc853dc31702688e6429ee18b813e1627256d63990a7b862e04e473214f70c5c09d0d1392b6e8011d4d054188e91f5496340c00292144748fbac02dd2838966c0346bba50733a19431b353400000990b1a0c0026421c119eb1a03000ace89410664e825843ecd9d80097f217d9d3a037267a68181ce4cc96db181caa39c85cf4e80224a0d00269d6242434e280729d62424680000928203990a7b8c5c0928222864eb12526800caba5193584872d073214f718b812104575905ba5193584808f3214f718b812e1150b2e25193584818dba5193580870c7000009308492dd49358a9308e81cc853dc62e048845503a518f1ac240458000025883990a7b83170292a39e9463c6b09031d03a518f1ac5498c5a67a518f1ac54994740173596ec4e59d5503446b6366cc6a60e6b2dd89cb3aaa00426b6db6db685514c1cd65bb139675540185bd00c8a29839acb76272ceaa8050ed8672282660e6b2dd89cb3aaa01c3a7801a0fe00d00c0340126034012e06823053834070580040421017ec35e1400001114060010107c076364400049a0651a00024d020062ccd00251e62b40000014c40001064055783fccda22000082e020f9b2809a487ff0cc9d7ce200028885401757dd4a860004820651a5800120813e91000149004d1ea3d13ad8039e3000268a14bde896db00f2714bde99d0000020580b2ac3f29a05400010240400004c84253f6a9212ca7e13a006c98882f4ca9931105e99d04a0599e9a00000027884a16664b4036ca1666ceddd696674e800c0112cc934001b4c044b3a5a002b73008926e76000ad94341124c23a01078a340728bf1e69ac1800009d0800020d03ac83bf9e04bd06000026c2000082c0800005110ebbf9e0ced8c10dd74dc4f0a740000009e21dfdb19b2d000baefed8ce9db01ef43d6c09b9d6002fd13d12698046c3fa27a65b66339bc61fd13d53a1818a1a0228780628d0000009708bd0669a12800002542057e8604a8100014c54924000531006a76bf4306740176bf437e539801eadd55af839d00157ec30865b0c23aebf618453a03e857dd1ac0a8853d126b600f31a214f4cb63028634429e99d00c7506821400bc83890d4500011f041f515c5e41d48d08b1400047410a346e5c80e726cc40004f8672900013e18a0002360806a861a372e407045f48400056633600046418c980011904d002fc7abe0ccde300026c3393e60004d8400004d8401cf0c000a497e3d71b453a002ad51eafbf196c0077086a9a47e0e74051ea19bfca5086a866fe0e76326000468517b000234200653df024dd517b00022c2000008b093729ef832a2319300022421a9ba5b94f7c2994d80011c40d2dce2ff8073b19b0002289804a361c27be14b00316c613fe01ce81e1286800cdc2d1a65008c74d42093400004c855006d74d42196e84000149a400009e2032bb6ba6a114e800004d10076ba0968452db608a6ba158101ce8060ba6a10c9adb00fd60ba6a114b6d01d1cb07ad02039db01ece583f58101ce803f3c008ec5e800689807e6801342863f65d200344c03f2c00cb28cfb2f900345816f814783b59467d966200d00060900a97800cba0152ce8d8065d0088c350ed6519f65b880680030380400196c02740c032d80484a2a1b5a9bd8bb101a000c0a0152f00196402a59d1b00cb2012570945436b537b17e206b5f40010081250856400301805f05608032b80474ae570945436b537b1630835ac7bbc0021e0b1ca0010f04000218ba00180402c7280041d01638e8518083a02e10065500920b95cae128a86d6a6f62ce10d6be80021a0800041100008682c80067e02000106c04e8018083602c10065300946492d46473d8d52c3f0028c2d63dde0010b058e50008582000109740033d0163940020c80b1c7428c0419017080328804dd8c925a949ac728004241915abc0067602e7b1aa5fe004170173d8d52ce8fd8082e02a5b740193c027b32d5a0d6b1eef0008382d7d00041c17af0019c80b9ac7a97f80105405cd63d4b3a3f6020a80a96fd0064d009b4bbd9d46436958e5000828200010505abc0066e02e7b1aa5fe004130173d8d52ce8fd8082602a5b740192c0271977b3a948d6b1eef000818200004985afa0008182f5e00335017358f52ff0020880b9ac7a96747ec04110152dfa00c92014e8cb7b350726839ac7a96747ec040f01638e8518081e02e7b1aa59d1fb0103c04e8018081e02a59d1b00c8e013a060191c025500ee8cb495072e6b1ea5fe0040d0163940020680b9ec6a97f8010340400020680a97800c8a01000645008e800180a49c6a77465a4a804741cd63d4b3a3f6020580b1c7428c040b0173d8d52ce8fd80816027400c040b0101dd1969021308b9ac42966a1ff7020480b106a1d47020480a0153baf24084c23a35f400102100008108c10063f0090cb8f735072346b1eef000862c728004311c200c7a012d8cb8f7350089a0c8280041104476c65c7b9a80c590500084852db486e031c8052476c65c7b9a81475cd63d4b3a3f6021f02c71d0a3010f8114b3a36018dc02740c031b80470a81835cd63d4bfc008740b1ca0010e8114bc006350080031a8047400c040a04e70d7358f52ce8fd8086c0b1c7428c04360452ce8d80633009d0300c660118a0001018108451ae6b1ea5fe00432058e500086408a5e003188040018c402000024209d00301008107d09a682ae80063602c7280042e058e3a146021702e10062f009ea57e10254918200c5a010632bf0833a1abd7800c5c05cd63d4bfc0084c0b9ac7a96747ec0426054b7e80315804d52be88f0cb40000028881ce57d11e29a48d843115f88f039d0012bf8be78a5e2bf17de073a0540e8d8062100b25947d1a02a3800c3e0195c59038935501503a36018740325c5903995200002932a60000524054700186c03384b1640e67404063c5903a96d9ae800606023840185c027a282345900e73b66bd7800c040452dfa00c2a01351411a288703823b600504c102a9ff4bda0e1a3a0a5e003088040018440292fc2cc906b9ac7a96747ec041c1638e8518083820072cfc2ce90d07359152ce8fd808282c89d0a30105050c3967e1674894f0000288e839ac4296689ff702060b10689d470206082c3acf844dc9a02c723acf844c22682ae80064c098e3a146021c2c71a2751c08709eaac8eb3e11308a9201fab23acf844c63a1abd7800c78139ac7a96747ec04185cd63d4b344ffb81061355591e2cfc2263168000005110215591e2cfc22651a48043fab23c59f844ce3a002ac8f1fe7e11328bb56478ff3f0899c74320018502c10067202b06852ce8d8066e02740c0337010e1868a294b3a36019a809d0300cd4040c684a000012305c200ccc04d504534000013c5af140013c400002420b84019880931826b5e0a000acea97800cbc04001978098640e032f0112e208099c8296fd0065a02819714cb467405477b4d0aa97800ca404001948098640e03290118a2bc12d85008002924f338a2bc33a006dc5102b4659b0cf57e28815a53a14bc0064202000c8404114a340708031f013f62b4d540a89d1b00c7405077fa1412a48152c00636029caeff428675b608a751f42865b6095a5d47d0a29d5414e818062a02819401aa5e003130152ce8d8062602b00d18200c44049603452dba00c3c04e781be28c10061a025836100010d05d0c0008682296dd006160242450d014b3a360184809d0300c240422a0211268d014bc0060e02000c1c0474003012e139561240934052ce8d8060a02740c0305012a00004a844aac24832a5e00303010006060200000a49d000c04984472ab09214ebe250001445d183d8d52cff00288aa0a91d1b00c0405d25561040ea529be274740c0526537460f6354b3a3ff60293299d1803014994e1173d8d52ce8ffd80a482a7800cf81a595584103a9d02a4746c033a0655f508201ce59b6c16f2abea10403823a0021546648d00605615466c9a009d95585519d2d000c8aa855026e64ca2aa15409847416b28340a59d1b00c6813a06018d02b1500feb686814bc0062c08003160474006023209ca6fd6091a052ce8d8062409d0300c48132800022e088d37eb0c9a052f0018702000c381000009909d001808a82218d37eb14b6deaa10070434feb01ced811270434f6358011db60391c10d3ffd6008eb60a89d1b00cf05ee34df8c1d49af560a960033419ca869fc6039cb5d2323a38060288b0544e8d806582cea869fc603823b60612aa1a7f180e18eb152c006382ce68d3f8c07045b6d8281c73469fc603863a00077d0a4bdd3188680600efa1497ba6311a01297077d0a4bdd3289aa800aae0efa1497ba6715200002932a60000524026d25c1df4292f74ce3a00e235c1df4292f74d22d6d815a35046381b68641ce0c58ec07430446381b68641ce0c68ed8235c186606da1907383163b8a02ac01a000cc30047b00d0006608025a0296035aec000f5a015a05640032fc01e6051d606b5d8001eac020001eac02c80065e8020001fc403682960d1214000215808000e27004282ba0ad1868000089c0b5c600089c08000429010001c4a008000110c04000116c04635ae0c0013705c50000fd60100002208084114d8c98000288aaca366180026a0cc8003f4806600808fc0bf25826a3260000a48000052400002842f80c00050846cc30004cc1990007e700cc01011e81a64b04dd0323282025a1b74a000027c273608070d80270a51941033861e4b751941053a0d9860009b0b1f2820258d55a9ae300045c173608070a80270acf94103380a1acf9752c29c1a0f808082a02559f2a6b453706e80079100adedd000f22016b8c00111043b9512f19d094d7600078f00800011e1621aa5bbe803c7804f24cb5a680000278be060002789aec000f1a0100002342c4354b77d0078d008e299684b73200013475ae9f00078b0093004045854b2e29968ccc80004e53004044856516b4cb4a7435d8001e1c0261cdf5a1268cd74f8003c280467dc737d68cb66ba7c001e0c0235bf1cdf5a53a0000403010001dfc0208a50d31404528d1292080024208fbf62b4d000009e2f8180009e2482000970977f42825b34000012a1736080777009e25dfd0a19d81cbbee28514e890400122153fd0a09358c1cd8201dc402789cff428659ac5ba80076f00b808076f0096e73fd0a29db01a7673ea385039d361886a96efa00fb404975ad1ad8190917b424d6d825648bda32db01f0a5860abb41ce80000ec60111d436941457c8ea340000930be0c00049840000091830691f4d09200012210aa7233407129a00012c44a780001494acf19a0399d01234f90399493c69f20753a04b34a3e8d0071d2071268dafc000f4c0483e02020a09aa18e903996dafc000f440483e0202060a8a18e9039994680074d00c234003a6805f1a001d3402acbb183991a000010e1066a1a019a8d012444c791c08308d078cf4d0138c8004085353c3325a005654aaa31a9da3e4ca34655518d4ed1f2671a54c28c6a768f9338e81c1a204001e0c0330af986f8a204001e040200008c40cc6b625729c5736080737009c698a6b66b830004f135c180027426b830004d4170100e6a01351da66b6000013474000026c2000013305cd8201ccc0233ba9809db9880009ccc8003e6041f677673288a75b60f2ed69ad9ae0c0013a10432ad04b6d8da060009b093558655a19d0251465ed35b01e5d8cbc25ad80fb3bb1978cecc0499dd8cbca75b0b6d000e420104e56d34603a3b39584b0291d9cac27595b0c78a36500004884619208f34d600004b16c10e9047812e5000049135891d208f0673608e917b3c29d199f1e68d1b095f3c0935836233e57cf0658363f4f95f3c29d0d3c30403d843e94341a30fa091a025c28c3e864d04cf1868807a26544084e0530116c07c28a8810c6a0a60a3a160680000ef40590a81834000077602d140002170230de5000011b0431ad89080012a1910007fc09ac314d6c484000930c88003fa0672804045c1ade19ad5400009109c0403b3013ccbb860265df12219d0cbbf224332ee9a52453ad8e0201d58098e51ad867c0e8ed342a02b1c1c12c5020002920badd638386759b02b8528e196c01e3f5c294714e81fc750d1140d15c0e2469a51a00025c2095c9c28ae073269a440004a844658000278b8c96145703a969a51a00024c2000004d16ce2828dc039ced9b364670c10a3700e08e80e1a40e24d3011cb0d20732c0e9258690399d301344f1c0e646986a344f1c0ea4d6605cf8d179c039cb330a4f8d179c039ce82cd41a0340493f0b3a434091e8527c226111a00051e8527c2263135b00ab10a3d0a4f844ca2db003eea2147a149f0899c7470340000eb810860d00003aa040c34715e2a429cd8201d30270c68d70c0012504d70c0012d05ae18002470270100e88134cd14d000009182a800009582000048a04e6c100e78104b34d6b860009082000014935c30004a416b8600090c09c04039a042394d013a2a04b012f64412a4c226000149000000a63412f64413a02a2575d2219606d060009108959c33a4433ad8629cb8894432d9a6525b2e225114e11a3f62131039d035c300048c10876946800c3b5a681ae180025c20430ad04b600a93c30ad0ce802f28d004074bda6804e4ae9784b4005b2ba5e338f2cae9794e805a51a0380807109e0f96b4d1b0e32be5a12d070100e442795f2d19a6e2825aa7c46c3e73b40043ac80061500b20b7829b6034d59d1b00c26016354b3a3d8075a02c6a96747b00e5c04c781ac85640030880400072a020003ab012c1a000042e05ab3a360183c02c6a96747b00ea4058d52ce8f601c980961a31aa59d1ec0391010001d380821431a31aa59d1ec03a5010001c78080000978210453557c4a00028209288a6494b3a3d8071a0324001d180b8ae89609aa4ca708b9ec6a96747fec053194dd183d8d52ce8ffd80a70ca707ba2c6a96747fec053194e1173d8d52ce8ffd80a7099352ce8f601d080cd0007160329c22e7b1aa59d1ffb014504f79941013a54e80a00051122728202529c22e7b1aa59d1ffb01494a707ba2c6a96747fec05244953941033aa822688202598a4000052593794d1040ceb3344d3441032d814e9a68820a75b622a7820259e89a000ed8194e1173d8d52ce8ffd80a22e9caa78206730949ea9e0829d04941fc0968c9a96747b00e2c0474e6507f066527ca0fe14eb625651023a8d6ce8280012c5d0500024421c8391f4d6db422e7b1aa59d1fec04b1845cf6354b3a3fd8092222671c0712db683dd16354b3a3fd8092307ba2c6a96747fb01290f71ce380e665077000428400a8fa340068fa3581e86060e24d6c0670c0c1ccb5b04d4b386060ea7604328e180c0e73a049a941a083aed5a1ac0a15da848d6c0a15da849a84940002889504a02a15da8ca5184dcf6354b3a3ff6029294e1173d8d52ce8ffd80a4800000531054542bb529d6604542692d4a5b6d80000149038a04d495073adb5412920542bad0ea5b70928000524424a00014c48238a0571a0e73adb01b1408731a0e72d80b1408731a0e08eb301409a91a0e72db60359c5026dc0739d254a03431aa59d1ec03941112a503431aa59d1ec038c112a50680ea55a1a0104f52a1234004f52a1268a88a000e613d264f52a32a4be03000149114001c42a24c9ea54674040914f52a52db6f46734b048cea2a1cedb6311ac76633a8a808eb56746c030e043c4ca03483da6120683b05907b4ca41a0010721da61c869c505108390ed30111b2100024a0a50500024a09ab3a36019a0b9402d4420e43b4c144d6ab941400091824a089f85a8841c8769838b00000a4b90800121061250000a6208b5be16a210721da6123adb00e87c1082e14ca5d0162db0159a1f0420b8532974068e80fbc12d85c2994ba02c5b01cecf7825b0cb4a652e80f1d6080f4420dc50c6a5e8913598013c1082e1444a5d0162db6071504f0420b85112974068e8d59d1b00c21311f843716752f4388d660168fc21b8b3a97a244d6d8182960bc22e14ca5d0162db60a052c17845c2994ba02c742cc01a38068cf01b30a3c0d790007c40bdd4001f1036281834000021208fe50d528514e89ffb4680000930b9e600049840000123052d9ff049a2440004884a84e476cff86532000258a53c0000a484acf1db3fe29d0091970cff8a521c32c23be039d00879ff048d0000012c4e11e7fc32680124f08f3fe29524f08f3fe29944420213088840425f12100f905ee8d0807c8310080849e221010952491b6ec8d00003dc118faa0d00003d41016fba1ad8257ba8003cc13c7cb3d1235b0e7980012c5e4001e209c657cb3d326b6d88b20a59d1f601fc2f7460c6a96747fb0124515f2841e4375dd0a2db620c8a96747d807d0bdd08b1aa59d1fec04a50677ca10790dd77438e80790951bba0446b0402841e42546ee85135b04dfca10790951bba1c5ad802df2841e42546ee891d812a9e510390a8271a02c740414cf0366140000ff813c1a000108810c2ac35bf140f31ad800012d0438a99a1f018000a22a84a7c8a998307d230001545f48400055100000a62033e4dd62a01ed2d7144905a433adb5494103dbeeb6df018000a4be0300014c40f30f63d13ad80b2f7a25b603084b2f7a675b6c0795bd12db303142799efea9d1b01f14d66d815cd3e6b36c14734f9b28e00040418470002020c500020208aebb78246805ca1ac0fc91c5c246b60648e2e126b6cc2a9b3c48e2e32db3129e00005252939e2471729d6c3dd724717296d816dc30c20b5a3147ea176ad9d690e83a1125ea176ad9d7a20d00a9da1125ea176ad9d7e21a0247684497a85dab67584235807e47684497a85dab6758c2686c1a51f23b4224bd42ed5b3aca16c3a251f23b4224bd42ed5b3aca1de652f50bb56cebb10343a994bd42ed5b3af441a176a652f50bb56cebf10d301508ed4ca5ea176ad9d6108d3014823b53297a85dab6758c268d83932411da994bd42ed5b3aca16d9b03a30c90476a652f50bb56ceb387485c0da8c0026000d2201f970013580068b2a00343c2ece801a1500e6402b62ece803538287b996c8900d0001b28091052ccb64480d74001b1809c2add8006c6021500e4c02afccb64c81a7a00079409f0006c2021f3b7e65b2a41af4000f1810000d7c04a299dd7a65e4e434f4000f0813e000d7404d641fb0008982b93baf4cbc8223435907ec0022208000088820000e1c0440764eebd32f2189a1ac83f60011e1000011e1000070a0265099d93baf4cbc8a2d2bad1ca99d93baf4cbc8e3fe599d93baf4cbc923860ccec9dd7a65e491e5062764eebd32f248e8008f33b2775e99654ce2fd4ca0e4a115ee89a4743e000d2c04a508af7661c868000f6508af7660623400da23d9422bdd98289a00d9447b28457bb307142230000ace96e02400551151100fb580082b288f6508af766123f486801a080be70d00341017ca1a0068202f8c3400d04040db29f257a2011a4811d9445f346f0163a00001c90220c0d00f0680786a940bb8d000012615b8480093082d314aea116373000910c22b635dbc00488412a8e99ad422c6e60012c6115b1aede0025882831a6025d60b4278d30130e78df0cd9d051a28d18250628d34d0260200278b4b2628d025a04c04004d16dda628d067600000139338ce9a628d0a75819d051a7e24d6a00ca28d3f32d51000028880966651469fa9cc0cfc9451a1f1ceb00ca4f669fa9603f949d9a1f1ce8259afa0340015764b9903406a2aec97320d029722df25ce4346b86000930b2804a97ce2710dbc382c46820f7365f00048841379a54be713886de1c1e26820f7365f0004b119cf34a97ce2710dbc380217b9ac953f000922f735929fe0012441ae0300056741500f7021473cd2a5f389c436f0e0186a39e6952f9c4e2119787014326a801b316a801b306a801b2f6a801b2e6a801b2d1003642efe14425ad52b8e23408f00d08807c9c004e0340b034160d01500e90270d71406cc6800012504d794001250413342500e570ee2a989a000000528413ee6e80dc9e20a09c7a78828674000ae7cd68012c9ae7c09cba6b9f06740010c67a8c9860cc9d041e28d3180403c534c60128aa3cd6950d132aa3c09db0c484aafe7833986729553f78674c01d553633258c0a554d8cc9d82a3d0003450547a000d0de001adc8028f001a0f405298051801a05a0292600d00006158029c0b300d12a1801c980a60a180d025c300391010d70340970c00e3c04b83696a140b05328f143400011617c3000119817c18dd800466041f0c00044901130f1468000224200008c40b1a30008c4080000223809478a68000238be180008bc0be0c6ec0022f020f86000222809728f35f0c0004430100004430104a800c0159d09e51e04cf2b71733a0170d00b8d04a0c54dcd1193e1e000278c64f8255e18027888c9f0f000131067bc8ad00000268a5401802688000013e154fe4dd85065e404e8196a514d602327c3c0004c85569a5358d08c9f0f00013c6ce9a502744f8c32833b004f8c2685d4e84a803004e86954c8a68099806009b0b57ebe64d6813300c0132100000511d4be6409d825a436cc833a02660180268e6453204b60969645320ce8012893269a0007044b9bd6ab740f0b16002bfb8225cdeb55a20b7878e81f0c00045c13307a15d5ad0f0c43405083d0aead6878a234ca0f860002260a841e85756b43c51343e18000888204a80180288aa0a041e85756b43c717d300011e113400600a4a0f4e014b7800afcca041e85756b43c91d00028107a15d5a5077922c000009c8c085ca020e86d5aa03f858e86d8950823c85756b43c71341b6238e0411e42bab5a1e48b436c2b8e0209c86d5ba07858edb36d70c3041390dab740f0d18b9e3803a60e78e00e90e78600e94b9e3803a50e78e00e93fc66c48a4e70c43404580d00c0d03ae0d0030d5428223146c8400094c0ca0a0004a60416284629ae9c20005110ad28648e8cd74e100029200000292000014616340c0028c22923a337412b1a0600142127a4c604b5b1a060014c58055a33f498c19cc031a03000acb0de1fa4c614e7e92a8694eba70800142104a27e3c604bd301580cff1e306730066fbe3c614e7f8ea8694eb6c0083d0478c196cdb6c17a9f411e30a74018a85b58f4d004a00002620a86d11894e980000ace82a18e586d1199848a0001598498d2980056437c586d11a9db004014115b580639d05465849234665496340c002925be1248d1a9d66282f92468d4b36c60b8f07e90184e411d00911b4624d001ac288da332b7c288da353a01bca343943257ded34000004e858d060013a11315d7825aca93040013616a254acb8aebc33b0050e5c575e299820009e212516b5d78a6ca7c2baf14d9556d75e29d011beef049ad8333ae2df77865b66c6644a2ded3361ce812279fa01a02e83dce79901b182814b50ec73ce40d04a81802090290a56f2d43b1cf0c41a04c01802070283c380520a0023cf8ade5a87639e3886813006008140c618029030016d378afd54361cf0b11a1cf180013c75031589a6f15faa86c39e1a26874c60004d16b27c001ec80807ec269bc57eaa1b0e7878ba6300027349e0007ae020398b09a6f15faa86c39e010e801da1dfb97526a9289460e0e01445494465070700a225409611a1bd717397a9289b5d28c3f9c0292f525136ba3287f380524f9b5d1c001497cdae4aa39802920a608d0deb8b9ce9b06c3211a1def717045b06da7611a1def7170c7607611a1def70778a3a19407bb43c5aaea4d0e78c00099080e811a1c4557396800009e2019c11a1c455704766c6974e08d0de1155c31d9b29d369a1bc22ab8a3a01b437825573934006c23437825570454c11a1bc12ab823a01c1ae2808538e1aa821307008a82a73e084f1c022a0854109838047c146a51469280002260b9ec0008982000011d04528a6ce00004f18cf00004f15410983804441539f04278e0111042a084c1c02360a454a6b9e0c000ace80c454a04f1153bd19d6c110a534d073c3000288aa02f865025d40c000a4806c5df0ca0ce80037c33bd196c023a1bc93d19d194739434302f73b469b0234797d9c326b66c03338f2fb38a5b6d8c4a74e395d1c073a73d80011a1a5031a869ba2c0008b081d535490b5d48d36e8b00022420bd4ea905dce4d36d502746ea75482ee08b6e53c0000a4812c70dd4ea905dc31a464e0008cce327000465191800232e8c9c001196c64e0008c80e99a716e22ee18b40156f645aea43401f0aabd9177391a01162aaf645dc1135b3011962aaf645dc316d806df8cb1557b22ee28e80759940d08ed9b41a03f33de6121aca049d9ef3191b280002442f95000122102bb3b3de6526809500300511540ee9d9da60e53400600a486eb3ba76769804693c0000a508000ee9d9d861e08b40a1c6cf79948d02540180278ea010c6ced307268013300c013443648431b3b4c02299806009c94c90863676980474000218d9d861e089a00468847676187822dd4423b3b0c3c31d101f7d0068007df403401a23387b9901a009519c3dcc81a02f28ce1eea41ee5478801190d133b944e1ae390c422a62fc02e60a62fc02e5ea62fc02e5ca62fc02e4c59805ca18b700b93b16e01724dc53d1ae317dce21a0c00d01ac01a02780681e035aec000f0a010a0502c0d6bf0003c1804049835afc000f020104c3611c00024424ae280007fe0310a1f054ac6c22d76c0012c5ae1800258800012505aec000ff405ae180024f02d7254330049e046b8600093a02673453611c00024880001244000091820001fd808000126814a8060093408000024d80a4b34d422d76c001296b8600094800012105aec000fe405ae180024b02d725433004960435c3000499019a9334dde56bb0003f7016c22c58a3400009508000123814a8060091c08000024a80a862cd375000024c2d760007e602d828431604bd6dcd6460f4abf60090c09a54030048604000025209409062c09db7359183ff0009040980001208112a018024e0926f643160ceb6d9b0000092825086184b065b6cd89500c01230492ec30c25853ae6b2117a55fb004ac17359183d2afd8025609ae4a8660095829500c012b04114a144a35cd6422ffc002520b9ac8c1ff8004a4135c30004a410000252089500c012e124f3a2d35cd6422f4abf6009382e6b2307a55fb0049c135c950cc0127052a018024e08a800012a109732209735908bff0009282e6b2307fe0012504d70c001250400009282000005252a018024c211cb9910ceaae6b2127a55fb0048c16db24a8660091822125cd1ad3294d2ac0600a4ca708a55e0c0149735909bff0009082db663000484114b2e68d699d36dcd6460ffc0025c2e6b2307a55fb004b8439ac8c1ff8004ba05a953f346b54b6db9ac8c1ff8004a85cd6460f4abf60095087359183ff00096c0d12a7e68d6a9d002ba8d735908bff000910b9ac8c1ff8004884d70c00122100002442106d57d35cd6422f9213fb804b17359183e484fee012c4d7490919c0258c90901c025889d96d0b896b9ac845ff8004917359183ff0009226b86000922000049103596d0b99d9b10f965b42ea75b915aec000f3c0412d8946b6000049c16bb0003cd011141e6c226000142125000024a082e62b5b6000014c6307f00079202a839ac8c1ff80049206291f3376e1130000a22d839ac845ff80048e05cc58f3013b7359183ff000970b00000a4818ed0a04eb6e117f00078602c1079c59adeb845fc001e080b03ae71604ed8631c560a52c19d6c00009620a494d6db8c1fc001fb02d87359183ff0009583149d25adb708bf8003f205b0e6b2117fe00129060eb9c2413adf28544a35b6d749433004a84265129adbd5ae928660093088a545ad80000511000004884d284b4888265a4e4b99d60000092260d73220961b0544f5cc8867400792d1a009cc3921935b6e307f0007940b61c46c9cc392296db845fc001e302d870316d3307481ce8d76000784081ac5a568d1c56bb0003fc1031695a6c22600014a1a500001350420417284b61430000a30aa1ac346082e519850c00028420570f1820b94a7030820b94a6111800056761430000a223228820b94a7e9038000a4b622c6210165073adb1854a13991728cb6c612a00600a4925b9cc8b94a75b0006f821e8ea6b4b8e2db01c3637c10f47535a5c91d0069f07e3bf5a50189a0116f83f1dfad28145a6c290a5be0fc77eb4a07195686f83f1dfad281c741606b4286c15360d73d8df00082c0b9ec6a55ec0105810e7b1be001064060f0d114000209029503004120400004170158d9400012e184b0000970b9ec6f80040e05cf6352af60081c0873d8df00082a02a78a6ca309b9ec6ff8005118494000288ca708b9ec6ff80051155cf6352af6008140a540c01028104a504b3cd4a309b9ec6a55fec01498492a50600a4ca708b9ec6a55fec01494a80180292e7b1be0010181000080c084a80180298925994f013a39ec6a55ec0100814a818020102354252c1812db709600012c6095230043c18020043c10b32960c19d73d8d9a13ee010d064848380434173d8d8a13ee010d0608483804341009770b896db9ec6f80042c100008582100cca0b51753ad825a28d25e56d89246b4d350939ec6df0009e30939ec6df0009d0b6c424b1da04b400004d1000013616d854cb1da0ced8774c60c76853a3613be1da049a6d854be1da0cb6c4d167c3b419d3710400810871c6481268db1073c71920cb5b053cf1c64853b61f38a08c324039d14b2835839ec6f80041a0554b286bb141cf637c0020b02a5946814a62a0288a69a8000009b080000988205e89adb6f400002888519574404c8c1609571c4833ad8c17341812db65001004e4749d7341833a018db74d6d819af18b44b6db614395e31699d6d800012c43e55f4d6db61259e42e25b6d98d98b3c85cceb25614e728d6e1173d8dfc00258b0ab5e769adb66d8e72d69c12db6cdb1f2796b4e19d60a1ced1ad812250ce0935b074e4a19c32db630ecb39286714e885bf6834010acc5bf6869c50000047c160c62ff191a09472a5420c62ff2934000009e295006009e2000004e8504104617f072db64a803004d10d28141041185fc023b0005041046167170c75b6104139b5fc1c9adb031c04104e6d7f008b6c30e42082736bf80c740820cc7afe0e4d01373d8df8004685b0208331ebf804549b9ec6fe0012909b9ec6fc0022c33410430448a45fc5d6a065943a03661b8148bf8bad40cbf11a0330c3702917f175a8196109a1b04461861b8148bf8bad40cb185b0db0da2186186e0522fe2eb5032ca1d0cce0a45fc5d6a065e88680bcc3382917f175a8197e23436088c30ce0a45fc5d6a0658426b0db0dbe30c3382917f175a819630b1a0f4f18619c148bf8bad40cb2876184cd3c64c8ce0a45fc5d7690cb487514052380553801a956005a180295600591400a6c01a956005a0802001682008c0375054b7002cfc0141dbc02abe0057301a0003b3015b12a7801d980a5b80167a00b9b802aba0064f281af6254f003b1017312a7801d880fc280059d80200163d00227941af4001d780b900075e0200010e814ab002ce4014ab002c76004339ed0d6461000950ae3062558f004a849695c8003ad017312a7801d680bdcde00b37005ee6f0058e400ad4399e091ac73e3680049857173e0c4abde00930800012c5cf300024c308b9eb6255ef004985e8003ab017b12a7801d580b9ede00b35005cf6f0058dc0099d30e67864d6461000910ae3062558f004884000092200004886115b12ac7802442e4001d480b98953c00ea405ee6f00599802f737802c6a0054b4c399e29639f1b400258ae2e7c18957bc012c4000094b9e60004b1845cf5b12af780258bd00074e02f6254f003a70173dbc0166200b9ede00b198019a254c399e29d6461000922b8c189563c0124558456c4ab1e00922e4001d280b98953c00e9405ee6f0058c400a8537cf0c8a4a2727b9bfe010881639f1b400252b8b9f06255ef004a5cf300025308b9eb6255ef004a5e8003a3017b12a7801d180b9ede00b1780154c29be78a4d3429e8003a1017b12a7801d080b9ede00b2b005cf6f0058b400c5a10668d114000049604f4001cf80bd8953c00e7c05cf6f00594802e7b7802c56005d7086049ab84d2a449cf6fef009f08000124818b26a4a17273dbffc027c2e4001ce80b98953c00e7405d00039d0128eb843065b29b00002a8aba800009d0c5000736024ab4c548939edfbc024702ca5b8e3ae10c2994d8000159d000009b09698a91273dbf78048a0465186582180733400013213e6a00397013651be3582180733c454c61beb08601ccd1690c31c308601cc3151f00b1b0040003910110c547c02c3a0048c30493e6a0d063a000025609c80038f017312a7801c780ba00071e0255c2a969935525a57324f8fa0012904453e4a0038d01514b90d70aa5aa54900000a62000014617324f8fa0012704000029c2b8084005184f92800e2c0400002860a921ae154b54e80870960aa0d1ca1470960aa0d023a03e8d60aa0d1ca53639f1ed000a6329b1cf8f680052494d8b73e30fd800a4929b1cf8f680051848dae8d60aa0d023a0254f8560aa0d1ca53639f1ed000a4a0f9f0001261129b1cf8f68005313235f0ac1541a04740208a5055068e52c114a0aa0d023a02d315224e7b7ef00922614721541a395238003ae044ab051c85506811a4a24c7b9bfe01095251163dcdff0084a928831ee6ff80424f6254f003aa053f04b448de5f15c8003a605cc4a9e0074c0bdcde00bfa017b9bc017fe00ae9e50680004285cfc0008682e7ad8956f0043417a000e8817b12a7801d102e7b7802fd805cf6f005fe80266f67b43400020c200010b056c4a87802160b900073c0b98953c00e7817b9bc017e402f737802fec014f67b4680004085cfc0008482e7ad8956f0042417a000e6817b12a7801cd02e7b7802fb805cf6f005fc802817a7824d073d6c4ab78020e0ad8950f0041c15b12a7801cb02309417a7865cfc0008282000105040007240ea85d9417a78a79f8001030400020609e9413aea21ce8e4001c502e6254f0038a05ee6f005f88031f9ed068f4001c302f6254f0038605cf6f005f78033af9e090d05b12a7801c10230ebe7824681ca83800ef0465dbaf9e193400003b4155236f6ebe78a5ea8b800eb065362d494460f737ffc02929beb5b77ef039d00b5b77fd44397530002124514cf00bc2015329c02a02005d7ad6ddff51011d3d0007282f6254f00394139ede00be10057e0d1e80038c17b12a7801c609cf6f005ef802c78a1a16c4a9e0070823807e3e96a12cce34488d095c8003b85d0003b849c3e3d2a854ce1a0589a00000278ad8953c00ea1048e1f1e9542a670d0345cc3a1e91c3e3d2a854ce1a078d3f48e1f1e9542a630cd0021d00e1f1e954226670d0344d009ca387c7a5508999c340f1498851c3e3d2a844cce1a0043b9828005cb008603400076202956005e580230356e480082a02a82b1b8029ce00560d185b85441570480082602c837802e2804b98680002210200008d40800022780adc48008d40ae0900104405906f005c300a634000113404c54ba48545906ffc023e0a57242a2c837fe011f060c6f005e1802698a6aa00008e82000013104f9a50a8b20dff8044b0125451ba66bdcb4ce48545906fff805267000089202f5b93392151641bffe01499880009f0a67242a2c837fe011b05ee5a67242a2c837ffc029892d6da60274000119043e7242a2c837fe011681549b0510129400022e0a480008b821d6d828819d159c00022180cc40004c842eb799f04a9338000441015b812002933100013c452b799f04e80086de67c329c000223021250dbccf8a7410c53fc02d7804b3eb69a06a348675609511d4b619d586665a89f3ab14e82a0b7a5a83cfdf01198187a33ab0ca8c6cdff0008c4087d27c01694026cb4f4675629d5156e24004541320de00b460141e286823c51a4a2a2943e50637fe01158113b1e69a000013c48900023c21aa9ecf025345a8900023421534b309e14e692592ede01ce81320be78326804bb5905f3c29680349ac87ef00e6382d643f78008e800010d04300d14342280002320ae090010b0486469a345bdcc4a9bc011704992d0e5418dff8045c112aad93409342440004a8551f1fad934194141a2568549906f7e012611116be28d0668f8324ade00818223e7b6c9a14b5808aad935f8c9ac0c35b26bf296c04c82ad935f94e82b826812345bdcc4a9bc011c40c6b826832680678d704d0a511c70d70b40398545906fe00ed050a7320dfc01da0a14c8377007682b824004251fc9686b950a4b16dfc01d60866506b9eb6255bc010a1214962dbf803a4101a6cc2434000083092911d0d366323473d6c4ab780204273d6c4a8de0096240cae869b329343dd18214962dbff80491410002188f4515d1cc98397ba114254b637ff0094ba2b6255bc01044399c515d1cc98046e4973c00ee15c52e7801dc2b825cf003b8483279848d214962dbf803a841966d06800f6ce6321a010841ed9cca468006083b6660e4d002030c1076ccc022e18e03a1709a94340b1d380d0d303590a183478a90a6b86822800011d04000113811c6be0600026424a00004b8400021302c6e00a3780113c534157ccc0004f164dbc0166809310cf35497ccc0004d1a4e20020f02c9b7802cb014c613c04d2720004884202f9e025a0b7c4004160430ed69a00452c2144eca8a584289d9d0115128d04c9115398dff0080c09035169a02a2046188825f018000a48798630c4433a008ef2688650863bc9a229d0000212089650d01382f8b048d094620020a08e705f16193400001144239c17c58a5f7c6383f06038474218a77805ac0b0ca1a0238651a01914369a4e517780594082a4dc688182529c5de016302129e0000524949e3440c33a038d1fc1865e1c347e1b5073a114519941a39eb6255bc010e112f594f55b9c8680320baca7aadc111a005b182eb29eab70c4d0a808a182eb29eab714529c22e7ad8957ef005240862860baca7aadc71d002860879653d56e38a4f2860872253a15e3963a0729eab73906811b0729eab7044340442d8394f55b8623400b860b60e53d56e289a0094305b0729eab71c5be98a18258194e8578e58eb00352ac00b01004cc01a85a7802ff8058e01a0c0a956005fd00980d74000e020163b00070100a169e00bf60125940da5d158ec001df80b428a0a692ca0d63940020c2d63dde00106100008582e8001de80b1ca001058163940020180913d96d0d0000810800042416be8002042c76000eec040002090200010040423f4b048d639400218b58f7780043100008382e8001dc80b1ca001038163940021f022ec7e9619341cf6354b427fc020a0b58f778004116be8002088000edc05cf6354b427fc020502e7b1aa5a13fe010e81209dd8fd2c52c72800425cf6354b427fc020608000425f0003b5017358f52d09ff0080c0b9ac7a9684ff80436048463ba374b039d0000ecc04393f2da0d3e00076202e6b1ea5a13fe010f05cd63d4b427fc0217026fbe5824343a00075e021aa37df2c323431d8003ad01000085820001098107e37df2c5268540007560207fe37feb039524e8001d4808077fe37feb004741f05a12f803a701113ff1bf92ac0117b62b427f0074a02205affc6fe4ab00c740001d180b9ec6a9684ff80404173d8d52d09ff0082409ecf28347c000e8405cd63d4b427fc021c2e6b1ea5a13fe01038135bb9ed0d063b00073e02000102810061ecf0c8d074000e74058e500080c08b60c3d9e29340c74b800736021e1db085b3c0e5a0000e6405cf6354b427fc0218b9ec6a9684ff8043c1068ed842d9e008fc1684be00e5c074a068ed842ef5e018e8ed8425c7af01475ea66800e4c054c5001c98082a5068e8001c880b1ca00107048f32ad0d20a66800e3c055062a00414145f32ad1a4a3a00071a02c7280040c1125995093670000278c6780002789053340071602a831500202093e4b32a32a62800e240400071203ae7b1aa5a13fe010e13c52f92cca94cbe93266a1ce81062b32a326814c5001c1808000e0c05573d8d52d09ff008109e230c56654a5ea66800e0405f000381016bc2800292e6b1ea5a13fe010c4d3f1865262a1ce8006194c99a872e6b1ea5a13fe010920f9c53266a1ce878532225068e2800020d025ec8b435af280024c200008a82cac76000eb811ec8b468364500048858e97000ea815325c02b340154f7b22126836450004b19ca800111058e97000e9819c99c02b2c0197fbd911949168f12dfef644a652053dd74ec439d0639bc0039a042e8d1091a07c9684be00e5811ffd74688c9a01316feba344a5a003ed7d70688737ca77d7068808e81d304394cfe01c302553ca1a074c10e533f807040ac33da340a51e4308f049a035e280026c234bb0c23c32d0000026420a5d8611e29d07cd684be00e90552325d08675e0737d3d08675e008c92e210cebc011d008613f78c9a0083b0c27ef2951bb0c27ef29d147283463b00073091ca1a0c74780071095e18ed1a063a3c003b13ae10e0934019475c21c32eb1c75c21c53a0f91680df855c14700b2fa2320698e52d09be00fe816394b426f803d501190761cfe21c8358e52d09be00fd810000fd8158510ec39fc4390d19152d09be00fc81890007e40f8a34f83b0e7f10111a322a5a137c01f70312000fb81000025a0f2a25f0761cfe206268540003ea040003cd0100c97c1d873f8828b1ca5a137c01f30200001496394b426f803cb0106c64be0ec39fc41c7550124325f07210e7e90748be0c7296848ef80526537c18e52d09ddf00a480462192781908cbd203963a011fa4f0321197a4072c524524f8390873f483a474250093620ec39fc4144d0000013c40ca4d883b0e7f107169092ca4d883b0e7f109192cbf2de8073a0115269a3c3268052d269a3c5284a2926b4380e11d1b1c014e600c167cd1a00003e410000f8810525be049a18e52d09be00f704c729684df007bc0819a4b7c1969aa96692df0a64b33aafe01ce80001e2080007a4085250d18e52d09be00fe131ca5a137c01e7023fa968d0d4224bfa909341f1500013441ea597f52328c9f06394b427ef804e41234cb2fea4a7409417b48c9a008cb282f69295228a09d241ce825a940d007aea120d001b21eba94868097e3c8eaa8391a006657c791d550089a19406715f1e475540629d30000159d0a8251c57c791d55028c50c62be3c8eaa81c74110a38af8cb31d55038d1c57c6598c3354123a004a71fbf1e475340e71671c7efc791d4d03a4741915281a51406a95090680001030421b21aa54a4340b8c90921718864510588d128600043844a1921242e310c8a20d1342a0628648490b8c4322883c5f78c50c90921718864591c1874150443143242485fcc4322880217c4a00029207930c50c909217f310c8a201874018a1925b485fcc43228806142618a1925b485fcc4322c8e1c3a3e1c86e388522c49106808b78642e310c8a20b10d0032de190b8c432288344680202196f0c85c62191441e26800dd410cb78642e310c8a20085c358a0865bc321718864591c28765814f60068005c900b8034c800b8e01265ca01a000b8a01dc149d2ed01bf0a0003b5010abab8481a3d0003fa0483bf8050a80288aaaeae320d1e8001fb0283cc007620307e00a130065aaaaeae521a3d0003f20464005bd00b429fb55af6e1c8dd452ac50000fb8128559dfdaad7b701134365080026c20000268b5727468009b09b284001390648001f502d94200098c0a295bfb55af6e0629c8000013215b824004c84000026e080007cc0800009840ccd4dfdaad7b7031d1aadc12002789e290efed56bdb8189a1b284001345ab93a34004d11b2840013d060c1dfdaad7b705173080013905c7860efed56bdb838e825365080027c324000f5812eefed3cb5edc0c4d000013c4017b7f69e5af6e0a29a3a6ca10004d8648001e7029b7b7f69e5af6e0e38a400009cb075dbc1cfda796bdb848e86083c91049ad982a4a0f24432d9b0a4941e48867404d97b4d0a8d942000990ae4ad9784a536370c0029329ad8d763c0052464db0c00278d2cad9784e81210db2f1960326d860013974be10db2f29d024c6d80597009b5094b4d03a272637d8070e02498db00b2a015be12909744e4c6fb00e140400001fc265be12919d000003e84c46946800001ec25f86b4d0541391fe1a1294f0000292095be3fc34674048c1f43465ebc306604b439d18dc01564032b281a3c54bd6b090698a0b856cbd6b290d000044412dc4800888210ad97ad652342505a085daea583934000013c4b7048009e211410bb5d4b008b6b7048009a2b7120022c268e051410bb5d4b018d1410bb5d4b7c28e8082047b5d4b0089a6d8100a0811ed752c062db0ca0282047b5d4b018e845c85752c1c869b05e5c85752c1c8d36c1942e42ba96011358c118a17215d4b018b66054f18a0b21391f84240b1d03c3c8ffd1920441a08791ffa3240886b6094703c8ffd1920446b616e12002588b3b0791ffa324189adb72d514260f637ff00922c11496c1e47fe8c90a2db72d504262f637ff0094b041a496c1e47fe8c90e3a01e47feb6a9062358206c1e47feb6a90a26b609b4b60f23ff5b548716b600d25b0791ffadaa448ec09d492c0723f6b552058e8701a0860680af068b850f0d8470000970f2818518d84b000095087ae588008cc08492453612c00024c2272c0004620446324d6cd8d575709712404cb8b25e33b302065c5d2b199717ca46740838a35b2943d2c39a6b6464f8780009b0ea4dca587025ad80000264348c9f0f8000a2229e52c3833b01032ca5870a7583951e47065b603e4f2a3c8e14e8b1647024d1b08e5c591c196cca39633591c29d6c128e1bbbe8d6c35c30004b11a5ddcdc49adb67359183d285abff009221152bbb9b996db39ac845e942d5ff804a420e995ddcdd4e83f6fb891ac101dfdbee64d6c1372bbfb7dd4b5b0068aefc5d71cec08e515df8bae04740ce50d0127f9da34093aff9c126aa0296bfe70ca90000149953000029204d12aff9c33a02063aff9c52d55b18a228232df1c073b0118c108cb7c70023b188c3860a5f1c073b07a7400d341e9d00680e90e93201a1125e348691c80d08394bc690d20c40d0148ee1ca5e348690e20d170a0ad8dc329f390e40b10d8470000970f28185125b1b8653e721c81a23442580004a858b9460023302127a4b6370ca7ce43903c4d109600012619ca200118811047a4b6370ca7ce43900216cd8d575785047a4b6370ca7ce4390061d98102a08f496c6e1534f9c8720143411e92d8dc33f3e721c8050e9971dc8fe53a041c51a29422961cd34464c8710009b0ea26e52c3812d00000264348c990f1000a2214f2961c19819652c3853ac394fec7065b6d8449e53fb1c29d0af6c7024d60134b7b63832d8625cf2ded8e14eb604a79ed46b60e7980012c4e34def4d6db3dd1831a74297fec049108a9531d896db3dd08b1a74297fec04a420e79531d99d049f7a358201212ec49ad826e52425d996b6015ca484bb53b02294524126c73a02664a1a0073c642468118b8e78c8c9aa80b15c73c64a5480000a4c694000149026d32e39e3253a031b573bc321cb42ad8a2286d5cef0c808e119410b573bc32063b1294dabae3253a165f25920034992f92d90034542c72bc97c8034681442d4035b00068b00a9b40068b008c5a80d00c522d40d001acd0bd06802ea682c90d00235fd4d05b23400868dfd4d05d2680001437ea680be5a00439437ea680b11d241ca083faa21b2d460e72820fea886cb71de5685536800ddc0450594158606b5ca4b16747f807ac0b14e6f4007d0b1d4001f420006ea02d7292c59d1fe01e180b5ca4b16747f807c602f39ca0d5352003d858a737a003d85b0006e6020001e902a6a40078202a6a4007c20304873b434a6a400790b5ca4b16747f8079c08000790ba000dc405ac525cb3a3fc03fe05ac525cb3a3fc03df017b8619c12340000fc40003ca058ea000fc54da0036f010000fe810000f7404470c33864d14d4800f458a737a003d16c001b680800078c0a9a9001fb02a6a4007b6025b8e186714b5ca4b16747f807840b14e6f4007cb1d4001f20006d602d7292c59d1fe01f902d7292c59d1fe01ec80c056dc61a714e8000da4046b2ca069b0006ce02188fcb6834536800d94040003e6041f7cb0486874001b180b58a4b96747f807c40932fbe586468e500036101052cbef962934000009d0b6000d7c040fa59ffd6072d02a2de0035d01550477d2cffeb004748e77d2cffeb00c7435ea4b16747f807f08240efa478ffeb00c7400045fa478ffeb01473ba148f1ffd6028e83dcb3a1f00d4c0490967ffad41c9a07498b3a3f00d44047b292cfff5a8045a1379801a780816292cfff5a80c68060a59ffeb5018e800069602d7292c59d1fe01f20b5ca4b16747f807e40b962503474001a480b58a4b96747f807b82d6292e59d1fe01f702c6e58b41a0a6d001a380843ce2121a0d8003450115e1e71191a0545bc0068602349d7879c4a4d0a800068202d7292c59d1fe01fc2d7292c59d1fe01ef02163ae1651072a49d0006fc0b58a4b96747f807d0b58a4b96747f807b408dac75c2ca2011d03dcb3a1f00de81d530b1d70b7d88045a06cb000dd81a41f1929cd4b16747ffc05114d84b1d70b7d880c68f30037204050963ae16fb1028e802c75c25bfb1018b40963ae12dfd881475c955801b302951801b3026b5034d80036204c7debd068f4aac00d78141c7dab121aca36000d68118e3ed5991b28000244309600012211e955801ab024ec71f6ad49a02546006a408001a902ab5ca4b16747f807b82e077461b61639725560069c0ba000d3816381400292d6292e59d1fe01ea0b0fcee8c36c2c08d232e0000a70800ee8c34c396045a0837e3ed5a91a04a8c00d0810003420495ae5258b3a3fc03f85c021fc6d858e4d0392ab0037c174001be0b1c1400278b58a4b96747f807d0b0f421fc6d85811692a3003741000374100001345ae5258b3a3fc03d8425d087f1b6160c66e59d0f806d82344ba57c6b8c2c18e80043f8d30e58113403474af8d30e581152f4af8d30e5811d0458d40d0212c7a0d0a6d001bc21d248c48680a8b7800da124cf7f91de618311a02a2de0035851ecf7f91de6185134015380cf67bfc8ef30c38b1c0a0014930ec67b3dfe47798624740019ecf7f91dc6f0c48a0b19e4b5e91b8fc302c7462d4034162916a03400d1885e81a0131c42c90680211dc710b643400fb0bb8e21748d000060bb1440be4d2a00ce305d8a20588a9200fe38c1762881663a661ab19c6f87b1440b317a61193e0f00014469061c6f87b1440b51c0c61cfbf87b1440b71d019c6aa43d8a205a8b6604630e35521ec5102dc74905b414d301a525ab3a2f8070e02a4b56745f00eac04aa5940d525ab3a2f8070a02000385017852865b41a293059d17c03830180800e0c0468dc2582434d14000702020003a50109db84b0c8d0a4b56745f00ef8100002560a92d59d17c03a30105676e12c5268293059d17c03ba0602003ba044524aa76c2581cb4a82565a522164aa76c258023a748880015c5d2220005484458ce4aa76c2580631a480002b2d02502c11ea76c25806306b047c8db08603946a0b2553b7f0ac031b2553be481ce293271d1fc039e04292e59d17c0393010b255386140e740558a95672fd14a15a4aa72fa039d012559cd7d01ca234956735f4008e8a4c16745f00e28180800e28129d76212375022a19d7124f49a0000268c658000268808208eb8903b973d496ace81df01398c9cf525ab3a377c04e404250411d7120708e8083f3ae240ee4d0089083f3ae240e11721820fceb89038c7401a50680ee35a1ad84a204bb8d091ad8e8280012c439472ee3464d6db845cf525ab3a3ef809220899e39771a52db707ba2a4b56747df012903d8c70c55c3439d04bdf668c8d607b1cbdf66949ad809c315b6cd0e5ad8268a3862b6d9a023b0219470c56db340c7424c940680b8b21206802aa2e2c94834077a5a962c8721a00ac6e96a58b2022341450650dd2d4b1640c4d94f0000288aa1942314374b52c590514a9800014908be9a0002620824086286e96a58b20e3a010c30861ab734b0a2d02638618430d5b9a5871dc99188618a71a183963a0a8200c50c315f734b0a2e80a0005240e3f18a1862bee6961c74018a1862bc7334b0e287c628618be66343072c74012149c8d5b9a187289a0228a4e46adcd0c39c53a50a4e46adcd0c39c74701a14cf281a068ecf6834a50fba782434000022c205df74f0c8d016e75df74f149a09c540011c4d63affebc0e5a052c75ffd78023994b1d7fa4300474045f75dc4643401942fbaee2523400d6305fef620e4d15009c2860bfdec4022a4800e2860bfdec4063a00250fe17fbd880c538907f0bfdec4063b06c9648001a28364b24001a1b6c364b640035c90051b61b25b200342780a6500a276c364ba400d03f01491253b63cac4401a0000c3d0055816601a254300397015c14301a04b860072a0225c0d025c300393012e0da5c8503c14ca3c50d00004585f0c00046e05f063760011b8107c30001134044c3c51a0000890800023502c68c0023502000008960251e29a00008e2f8600023302f831bb0008cc083e18000892025ca3cd7c3000111c04000111c0412a003005674279478133cadc5cce805c3402e341283153734464f8780009e3193e095786009e22327c3c0004c419ef22b4000009a295006009a2000004f8553f9376141979013a065a94535808c9f0f000132155a694d6342327c3c0004f1b3a69409d13e30ca0cec013e309a1753a2327c12af0c01310412a71914d1193e095786009f0c64f8780009f08000013c761326a5400600aceacb09902627020200ab8949c039ce84a803004c8495509934d1193e095786009e3193e1e000278afb0b204a660180268b5f67f61641999806009cd9d98e16429d018174669a00d1a95e3025bded2bc60ce81f0c00045c13307a15d52d130c43405083d0aea96898a234ca0f860002260a841e85754b44c51343e18000888204a80180288aa0a041e85754b44c717d300011e113400600a4a0f4e014bd800afcca041e85754b44c91d00028107a15d529039922c000009c8c085ca020e86d53201982c7436c4a8411e42baa5a26389a0db11c70208f215d52d13245a1b615c70104e436a9d00c163b6cdb5c30c104e436a9d00c1a3173c70074c1cf1c01d21cf0c01d2973c70074a1cf1c01d27f8c9a912ace1886808b01a0181a075c1a0061aa85044628d9080012981941400094c082c508c535d384000a2215a50c91d19ae9c200052400000524000028c2c68180051845247466e8256340c0028424f498c096b6340c00298b00ab467e931833980634060015961bc3f498c29cfd2550d29d74e100028420944fc78c097a602b019fe3c60ce600cdf7c78c29cff1d50d29d6d80107a08f1832d9b6d82f53e823c614e8031509fb1e9a009400004c4147bf23129d30000159d05431cb0da233309140002b30931a53000ac86f8b0da2353b600802822b6b00c73a0a8cb092468cca92c681800524b7c2491a353acc505f248d1a966d8c171e0fd20309c823a0122368c49a00358511b46656f8511b46a74037946872864afbda68000009d0b1a0c002742262baf04b59526080026c2d44a959715d7867600a1cb8aebc533040013c424a2d6baf14d94f8575e29b2aadaebc53a0237dde0935b06675c5beef0cb6cd8db22516f699b0e740911d3d00d01741ee34cc80dbc140a5a8761a6720682540c0104814852b796a1d8698620d02600c01038141e1c02911001133e2b796a1d8698e21a04c01802050318600a43c005b4de2bf550d830c1623439e3000278ea062b134de2bf550d830c1a26874c60004d16b27c001f280804f6134de2bf550d830c1e2e98c0009cd278001f18080e62c269bc57eaa1b0618021d003134de2bf1350d830c1e26a9289460e0e01445494465070700a2254097e134de2bf1350d830c010bd4944dae9461fce01497a9289b5d1943f9c02927cdae8e000a4be6d72551cc01490530458437ae2e08e9b06c5211610ef7b8b862d837a3b08b0877bdc5c51d81d845843bdee0731c743280f6b0871155ce4d0e78c00099080e811610e22ab822d000013c4033822c21c45570c766c3574e08b086f08aae28ecd94e9b4b086f08aae38e806b086f04aae089a005611610de09565d5153045843782559754740383745038571c35504260e011b054e7c109e38046c1054109838044a06371a4a00008c82e7b0002320800002230273670000278c678000278aa084c1c022e0a9cf8213c7008b820a821307008840cd62b9e0c000ace8063acde34808275b048e29aab6c25138be39a8cd50426c1c0292db23354109b0700a6223a7bc7013a6c07584d1c04b6c12b84d1c0ce9b60475f2c204b5b02d71972c214ed8215208cb28200e74329ce50d0c0e728d360468f1a7049ad9b014ce3c69c32db6c6251d9c78d38a75cf600044c131415490b5cc869ba2c00088821d615490b5d48d36e8b00023c22bc15520bb9c9a150257419e0aa905dc11525cf0c000a4800000531a419e0aa905dc11d015833d55d520bb862d809c30cf5575482ee28e8a73e084f1c0228aa084c1c02288833c1256905dc316a752084f1c02320ee30cf0495d42e18e984ac338b5d486981512a8470bb9c8d3308725508e177044d6cc046392a8470bb862db301b7631c9542385dc51d00959940d08ed9b41a03f33de6121b4a049d9ef3191b2800024c2f95000126102bb3b3de6526809500300511540ee9d9da60e53400600a489de774eced3008e8000ee9d9dbe4c114d33ba7676f930c740a1c6cf79948d02540180278ea010c6ced307268013300c013444cd0863676980453300c0139299a10c6ced3008e8000431b3b7c98226b007d88431b3b7c9862ea211d9dbe4c31d101f7d0068007df40340246ac128c7b901a0094396ac128c78c40d014b70e5ab04a31e7107b951e200464344c1d2b865b60ab8a4f3c422a62fc02e60a62fc02e5ea62fc02e5ca62fc02e4c59805ca18b700b93b16e017245252ddd0ab885efe788683003409600d013c0340f01ad7600078500850281606b5f8001e0c02024c1ad7e000781008261b08e0001221257140003ff018850f82a5636116bb6000962d70c0012c400009282d760007fa02d70c00127816b92a198024f0235c300049d01339a29b08e00012440000922000048c10000fec0400009340a54030049a040000126c05259a6a116bb600094b5c30004a400009082d760007f202d70c00125816b92a198024b021ae180024c80cd499a6ef2b5d8001fb80b61162c51a00004a84000091c0a54030048e040000125405431669ba800012616bb0003f3016c14218b025eb6e6b2307a55fb0048604d2a018024302000012904a04831604edb9ac8c1ff80048204c0000904089500c012704937b218b0675b6cd80000494128430c25832db66c4a806009182497618612c29d735908bd2afd802560b9ac8c1e957ec012b04d725433004ac14a80600958208a50a251ae6b2117fe0012905cd6460ffc0025209ae180025208000129044a806009709279d169ae6b2117a55fb0049c17359183d2afd8024e09ae4a8660093829500c01270454000095084b99104b9ac845ff80049417359183ff00092826b86000928200004941000002929500c0126108e5cc8867557359093d2afd802460b6d9254330048c11092e68d6994a69560300526538452af0600a4b9ac84dff80048416db3180024208a597346b4ce9b6e6b2307fe0012e17359183d2afd8025c21cd6460ffc0025d02d4a9f9a35aa5b6dcd6460ffc002542e6b2307a55fb004a8439ac8c1ff8004b6068953f346b54e8015d46b9ac845ff8004885cd6460ffc0024426b860009108000122108094c64b9935cd6422f9213fb804b17359183e484fee012c4d7490919c0258c90901c025889d6c94c64ba96b9ac845ff8004917359183ff0009226b86000922000049102ada66192e73b3623cada66192e08eb722b5d8001e780825e35b000024e0b5d8001e68088a0f361130000a109280001250417315adb00000a63183f8003c901541cd6460ffc0024903148f99bb708980005116c1cd6422ffc0024702e62c79809db9ac8c1ff8004b85800005240c76850275b708bf8003c3016083ce2cd6f5c22fe000f040581d738b0276c318e2b052960ceb600004b10524a6b6dc60fe000fd816c39ac8c1ff8004ac18a4e92d6db845fc001f902d8735908bff0009483075ce1209d6f942a251adb6ba4a19802542132894d6dead749433004984452a2d6c000028880000244269425a444132d2725cceb00000491306b99104b0d82a27ae64433a003c968d004e61c90c9adb7183f8003ca05b0e2364e61c914b6dc22fe000f1816c3818b69983a40e746bb0003c2040d62d2b468e2b5d8001fe0818b4ad361130000a50d2800009a821020b9425b0a18000518550d61a3041728cc286000142102b878c105ca538210c07e3a9a5028c2230000acec286000144468c4603f1d4d28147e9038000a4b622c62301f8ea6940e3adb1854a03010f47534a0316d8c25400c014924ec6021e8ea6940a3ad8003010f47535a5c516d80e1b18087a3a9ad2e38e80340fc77eb4a01134022c07e3bf5a5018b4d85214b01f8efd6940a32ad0c07e3bf5a5028e82c0d6850d82a6c1ae7b1be001058173d8d4abd8020b021cf637c0020c80c1e1a228000412052a060082408000082e02b1b2800025c309600012e173d8df00081c0b9ec6a55ec0103810e7b1be0010540566ca309b9ec6ff8005118494000288ca708b9ec6ff80051155cf6352af6008140a540c01028104a50ea2a5184dcf6352aff600a4c24952830052653845cf6352aff600a4a5400c014973d8df00080c080004060425400c014c49267a9ba39ec6a55ec0100814a818020102354388335b6e12c000258c12a4600878300400878216710604eb9ec6cd09f700868324241c021a0b9ec6c509f700868304241c021a0801d2beb6dcf637c002160800042c10806676a2e675b04b451a4bcadb1240c368126a1273d8dbe0013c61273d8dbe0013a16d88494186d065a0000268800009b0b6c2a65061b429db0ed2182109a00e746c2705d0ed064d36c2a41743b4296d89a2c0ba1da14e9b88200408430618c9064d1b620e70618c90a5ad8238e186e96073b61f38a08c374b004745835839ec6f80041a05561aec5073d8df00082c0ac6814a62a0288a69a8000009b080000988205e89adb6f400002888519574404c8c1609571c4833ad8c17341812db65001004e4749d7341833a018db74d6d819af18b44b6db614395e31699d6d800012c43e55f4d6db61259e42e25b6d98d98b3c85cceb25614e728d6e1173d8dfc00258b0ab5e769adb66d8e72d69c12db6cdb1f2796b4e19d60a1ced1ad812250ce0935b074e4a19c32db630ecb39286714e885bf6834010acc5bf6869c50000047c160c62ff191a09472a5420c62ff2934000009e295006009e2000004e8504104617f072db64a803004d10d28141041185fc023b0005041046167170c75b6114f96ef486e1247a44d6d818e0450f2bbe45c2487962db0c321143caef9170921e68e8114fc56f486e1247a44d01373d8df8004685b0450f0afe45c2487962a4dcf637f0009484dcf637e0011619a08a1e15fc8b8490f347406c7bebd21b8491e711a03383df5e90dc248f489a1b0446381db5f22e1243cb16c36c36886381db5f22e1243cd1d0e6bebd21b8491e710d017cd7d7a4370923ce23436088e4d7d7a4370923d226b0db0dbe7035ebe45c2487962c683d3ce06bd7c8b8490f3476184cd3da48d7af91709e93c08750c05228055265400d4ab002d04014ab002c8600536733a00d4ab002cfc01000b3f0042f399240357814002cf401000b1f80108af39964068000e5a014ab002cec014ab002c7a0043a8af399a40d63e40021f02b7b98956f0043e07e152dc00b39005076f00aac8015aef63738cf20d63e40021d02b7b98956f0043a0400021d02e7ad8956f0043a052dc00b370060dc0155700286ef63738c888692b1e48004a856f7312a378025434ac84800436056f8312ade0086c0c60de00b35006306f0058dc00ae17e377b1b9c65446800012c61163f9000930c22b7b98957bc012618470000930c22e7ad8957bc0126164640021902b7c58956f0043206116f0059980308b7802c6a004d422fc6ef63738cb89a000049163c9000910adee62546f0048840000910b9eb62546f00488590900085c0adf06255bc010b818c1bc0166200c60de00b1980185045f8ddec6e719914a61163f900096308adee6255ef004b1847000096308b9eb6255ef004b164640021502b7c58956f0042a06116f0059780308b7802c62006712045f8ddec6e71991d63c9000922b7b98951bc01245573d6c4a8de00922c84800426056f8312ade0084c0c60de00b178019f1bbd8dce326222728c1bf8038e8061163f900094c22b7b98957bc0129847000094c22e7ad8957bc012964640021102b7c58956f0042206116f0058b400c3be377b1b9c6544d685191900083c0adf16255bc010781845bc0165200c22de00b158017d2fc2177b1b9c65c4680001258111464640020d02b7c58956f0041a06116f0059380308b7802c520068c5f842ef63738cc89a0000492056953a689422dfde013e17a92c9a172845bffc027c2c84800416056f8312ade0082c0c080020b028618be1135a139c0958b653600005515400004e87563e400209024af552689422dfbc024702ca5b47e4d94d8000159d000013611eaa4d12845bf78048a0460c3c809988000990a5444d91837fc0205026cb1ce88099e22a71925e099a2694669582618a7f8058c80200008782218a7f80586c0098d91f04e800012b0464240021a0adf06255bc010d06040010d05178a6aa4b4b28b1fc8004a41115344991835fc02160a8a5c8ebcd52400002988000051865163f90009382000014e15b8120028c2a4652801090400002860a523af0274040c75e04a4a18ebc19d01cb0de04a538458ff9000a6329c22c7fc80052494e1162deefd800a4929c22c7fc80051848e9961bc19d012a4efde04a538458ff9000a4a7000049844a708b1ff20014c4c94cefde0ce8055b77812a3adbbc19d01517ca004313dcfbc09651f60010444b1ee7de0cc4991837f0075e0287b2306fe00ebc045be2c4ab7802128c451ab72400413014c158dc0151b0029a941a10b30a782ae0900104405906f005f9009729b5686800023e0800023102000089a02b7120023102b8240040f01641bc017dc0282c29b5191a00008960262a5d242a2c837fe011d052b92151641bff008e830637802fdc012108a14ca839355000046c10000098827cd28545906ffc02248092a2b2108a14ca8045ee5a67242a2c837ffc029338000447017adc99c90a8b20dfff00a4cc40004f853392151641bff008c82f72d3392151641bffe014c4956c84228532a031d000045c10f9c90a8b20dff804520552c843f28532a0314a000115052400045410d6c843f28532a051d159c00022080cc40004c842ee421142492a80c5499c00023f02b702400526620002788a5c8422849255018e8008f2108a1249540a29c00023e084287908450924aa071d04314ff00bc6012845560934054690c22ab0ca9346a18a7cff807220296c308aac53a0a82de96a0f3f7c0466061e8c22ab14a8c6cdff0008c4087d27c0176c026c69f108a2c073a62adc48008982641bc017640283c50d0508f346ea2a2943e50637fe01158113309e049a000013448900023421aa96613c194e48a3e306fe00e0c051200045842a696613c29d026417cf064d00976b20be7852d00693590fde01cc705ac87ef0011d000021e08601a2868c5000046c15c120021a090c8d3468b7b9895378023209325a1ca831bff008c826555b268126800008483a80fd6c9a0ca440004a8747b7dfad93429a3e0c92b78020a088f9edb2685344ad0a9320defc024420049fad9c4d94b5808aad935f8c9ac0c35b26bf296c04c82ad935f94e82b826812340046b82683268b7b98953780228808635c134295821ae168073115418dfc01da0a1ca831bf803b4142d50637f007682b824004251fc9686b950a4b16dfc01d60866506b9eb6255bc010a1214962dbf803a4101a6cc2434000083092911d0d366323473d6c4ab780204273d6c4a8de009624094164b53cc251a1c4d0f746085258b6ffe01245040008623d1450592d4f309468917ba114254b637ff0094ba2b6255bc0104439b8a2824954e6150d02c64e5001dc3172800ee1839400770916a70c4251a0c4690a4b16dfc01d420b518e6128d0620d0365a8c7309468510d0080db2d463984a34388d000c36cb518e6128d1226801030c32caa3330a868162e18619655199854340d1db854b7002c7805076f00a578015d80d0001d502b6254f003aa052dc00b1a017370052b400d81bcbe2b900074c0b98953c00e9817b9bc0162c02f737802e34015d8340002142e7e000434173d6c4ab78021a0bd0007440bd8953c00e88173dbc0162402e7b7802e2c01331a286800041840002160ad8950f0042c172000e7817312a7801cf02f737802c3805ee6f005c4802908d34680004085cfc0008482e7ad8956f0042417a000e6817b12a7801cd02e7b7802c2805cf6f005c38029f84d024d073d6c4ab78020e0ad8950f0041c15b12a7801cb023095f84d065cfc0008282000105040007240ea85d95f84d0a79f8001030400020609e95f0b6221ce8e4001c502e6254f0038a05ee6f005bf8036f28347a000e1817b12a7801c302e7b7802df4018eef68682d8953c00e0811885dbc123408845cf6fe00ef0464cc2ede193400003b4155236b30bb78a51183dcdfc01d60ca6c5a9288c1ee6fff8052537d6b2175e039d00b590bbd221cba9800109228a67805de02a65380523c0092f5ac85de91011d3d0007282f6254f00394139ede00b6f0057cf28347a000e305ec4a9e00718273dbc016da00b7f3da1a16c4a9e007082383ff9e091a12b9000770ba000770932ffe7864d0000013c56c4a9e0075082965ffcf14b98743e9643d3e477dd41234fd24874f23758c10058e80c87a7c8ee3bd40e26804e2b21e9f23b8ef5048a4c42921d3c8dc6e500163a701a1a606b2143068f15214d70d045000023a080002270238d7c0c0004c849400009708000426058dc0146f002278a682af9980009e2c9b7802cd0126219e6a92f9980009a349c40041e05936f005960298c27809a4e40009108405f3c04b416f880082c0861dad34008a584289d9514b08513b3a022a251a099222a731bfe010181206a2d34054408c31104be030001490f30c61888674011de4d10ca10c77934453a0000424112ca1a02705f16091a128c40041411ce0be2c32680000228847382f8b14bef8c707e0c0708e84314ef00b5816194340138651a01914369a4e517780594082a4dc688182529c5de016302129e00005249438638a18d0cc063a031a352863433018bc3868d4a18f980c74228a35283473d6c4ab78021c225aed5a1a00ca15da848d002dc70aed464d0a80a58e15da94a53845cf5b12afde00a4810c50c15ca839d0028608732a0e527ca1821cc681c63a1b6ad06811db7a8486808c3db7a8c8d002e8e1edbd4a4d004a182db75072df462860b6db40e31d15afa006a55801602009856be80350b4f005ff00b12b5f403418152ac00bfa013d55712035d0003808058ec001c040285a7802fd8040dff555d481b4ba2b1d8003bf016851414d037fd557520d63940020c2d63dde00106100008582e8001de80b1ca00105816394002018091643ff55b9c86800040840002120b5f400102163b000776020001048100008020203643ff55b822358e5000862d63dde0010c400020e0ba00077202c7280040e058e500087c08f46c87feab70c4d073d8d52d09ff008282d63dde001045afa0008220003b70173d8d52d09ff008140b9ec6a9684ff8043a0480ee8d90ffd56e28b1ca0010973d8d52d09ff0081820001097c000ed405cd63d4b427fc020302e6b1ea5a13fe010d812118ee8d90ffd56e38e8000766021cec7feab739069f0003b1017358f52d09ff008782e6b1ea5a13fe010b813fec7feab7044343a00075e021a86fec7feab70c46863b00075a0200010b04000213021f1bfb1ffaadc51342a0003ab0101f7e37eb14a9274000ea40403bff1beb01ce83e0b425f0074e02227fe37f310397b62b427f0074a02205affc6fe62008e80003a30173d8d52d09ff008082e7b1aa5a13fe0104813d9e5068f8001d080b9ac7a9684ff804385cd63d4b427fc0207026b773da1a0c76000e7c040002050211f67824683a00073a02c72800406045b8fb3c326818e97000e6c043c9db8fb3c52d000073202e7b1aa5a13fe010c5cf6354b427fc021e083476c6d9e073f05a12f8039701d281a3b6377af0047476c65c7af00c75ea66800e4c054c5001c98082a5068e8001c880b1ca00107048f32ad0d20a66800e3c055062a00414145c7995091a4a3a00071a02c7280040c11963cca8c9b3800013c633c00013c48299a0038b015418a80101049f963cca94a98a00389010001c480eb9ec6a9684ff804384f097ca1a62a1ccbe50d9335011d020e18f32a526814c5001c1808000e0c05573d8d52d09ff008109e0618434c54397a99a00381017c000e0405af0a000a4b9ac7a9684ff8043134fc618434c5404740030c21b266a022e6b1ea5a13fe010920f9c10d9335011d0f0a6444a0d1c5000041a04bd91686b5e5000498400011505958ec001d7021fec8848d06c8a000910b1d2e001d502a64b80566802a8ebfd9119341b22800258ce540008882c74b80074c0ce4ce0159600cbdd7fb2252922d1e0a7bbfd8887329029eeffa762023a0c737800734087d74688c8d03e4b425f0072c08fbfbb509340262d7f76a32d000fdafeed4a6f94efdc541ce81d304394cfe01c302553ca1a074c10e533f807040ac33da340a51e4308f049a035e280026c234bb0c23c32d0000026420a5d8611e29d07cd684be00e90552325d08675e0737d3d08675e008c92e210cebc011d008613f78c9a0083b0c27ef2951bb0c27ef29d147283463b00073091ca1a035863b4680c74780076223a610e0934063a3c003913969843865ce59698438a741f22d01bf0ab828e0165f44640d31ca5a137c01fd02c729684df007aa02320ec39fc43906b1ca5a137c01fb020001fb02b0a21d873f88721a322a5a137c01f90312000fc81f1469f0761cfe2022346454b426f803ee0624001f70200004b41e544be0ec39fc40c4d0a80007d40800079a020192f83b0e7f10516394b426f803e6040000292c729684df00796020d8c97c1d873f8838eaa024864be0e421cfd20e917c18e52d091df00a4ca6f831ca5a13bbe0149008c4324f0321197a4072c74023f49e064232f480e58a4a524da727a74250149ae81268000009e203349ae832d2152cd26ba14c965f96f4039d002549a68f0c9a014b49a68f14a128a49ad0e0384746c700539803059f34680000f9040003e2041496f812686394b426f803dc131ca5a137c01ef0206692df065a6aa59a4b7c2992cceabf8073a000078820001e9021494346394b426f803f84c729684df0079c08fea5a34350892fea424d07c540004d107a965fd48ca327c18e52d09fbe0139048d32cbfa929d02505ed232680232ca0bda4a548a282749073a096a503401eba84834006c87aea521a025f8f23aaa0e46801995f1e475540226865019c57c791d55018a74c000056742a094715f1e475540a314318af8f23aaa071d04428e2be32cc75540e34715f196630cd5048e80129c7efc791d4d039c59c71fa34cfb41ca3a0cb034a28c1a000040c108914340b9189346894300021c229632409342a11cb1920cbef8c50c100773a0a822472c6fa9297c4a000292079186286f89073a006286ffc907284618a1bff040e31d13ca0d010ee7b434023ecf048d004218fb3c326800de5863ecf14b8658a086d8e0384765814f05a3a0068005c900a0d22a26401a64005c700930862148b104403400171403b829086e10c4291623880df850001da8081508b8444322882c40d1e8001fd0241dfc028540144d30a845c222191441e20d1e8001fb0283cc007620307e00a130067b4c2a1170888645100421a3d0003f20464005bd00b429f7b4c2a1170888645100c237514ab140003ee04a1566def6985422e1110c8a20284d0d9420009b0800009a2d5c9d1a0026c26ca10004e41920007d40b650800263028aa5bded30a845c22219144070a72000004c856e09001321000009b820001f30200002610332a0b7bda61508b8444322880e1d1aadc12002789e291b7bda61508b8444322880e1343650800268b5727468009a2365080027a0c306def6985422e1110c8a20485cc20004e4173c306def6985422e1110c8a205874129b2840013e1920007ac0976894d000013c40152a2d4d1d365080026c324000f38146e91104e290000272c1d5bc772219d0c1f745a6b660a92f64412d9b0a497b2209d015e5342a36508002642b904bda94d8dc3000a4ca6b635d8f001491936c30009e34b04bdba0485f2f0960326d860013974be17cbc6740931b60165c026d525340e89c98df601c38092636c02ca8056894b5d13931bec038501000007f099511484e800001f426234a3400000f6120fa1a12682a09c8c1f4346529e000052412b7c60fa1a53a0247f8684bdbe3d424d29d18dc01564032b281a3c54bd6b090698a0b856cbd6b290d000044412dc4800888210ad97ad652342505a2ec5daea58044d000004f12dc12002788451762ed752c062dadc1200268adc48008b09a381451762ed752c0a3451762ed752df0e3a022ec11ed752c06269b604028bb047b5d4b028b6c3280a2ec11ed752c0a3a10ac83096290d605c2b20c258a46b18430b9084b0393463046185c84258022d9815021861721096018e81e87d34241a0a1f4d090d6c128e21f4d091ad85b848009622cb687d3464d6db96a8a1307b1bff80491608aa5b43e9a52db72d504262f637ff0094b041a496c0ba6873a087d37f32358203687d37f526b609b4b605d37e396b600d25b02e9bf023b0239496c0ba6fc18e860e9d01a08460a9120680ad98c152641a2e143663054990d8470000970f281850cc60a9323612c00025421eb9620023302123e663054a93612c00024c2272c0004620448be6460891cb66c6abab81517cc8c112046a2f99f8c22418ecc0812a2f992848e6a2f99183f2418e813acc60a95235b2943cb3b918224726b6464f8780009b0ea4d94b3b91822408b5b000004c869193e1f00014444714b3b91822418ec04128a59dc8c1121475839514671c296d80f8715189c700e74519ac8e0c9a3611cb19ac8e14b6651cb19ac8e14eb609470dddf46b61ae18002588d2eee6e24d6db39ac8c1e942d5ff8049108a95ddcdccb6d9cd6422f4a16affc02521074caeee6ea741fb7dc48d6080efedf7326b609b95dfdbeea5ad8034577e2eb8e7604728aefc5d7023a0672868093fced1a049d7fce09355014b5ff3865480000a4ca980001490268957fce19d01031d7fce296aad8c51141196f8e039d808c608465be38011d8c461c3052f8e039d83d3a0069a0f4e80342a0e90e93201a01d21d26406809a521a4348e40d032e5290d21a4188345c2821e972948690d21c435b1880025c2394614643d2e5290d21a4488d0d9440012a162e438008cc0849e90e965321c8720589a1b2880024c3390c0023102231926b66c6abac0cb892027660354b8c694339719d086794b8b24db14e803328d14a11193369a23263718004d8751375b26612d00000264348c98de3000a2214f5b26633032d6c9994eb0eb24f33196db31127ac93ccca742a6f66126b009aba6f6632d8625cf5d37b329d6c4a113da8d6cd8c40012c41ae8bde9adb6108b58f71d0a5ffb01245035a23b12db60f8b59071d0a5ffb01293d435a23b33a06fef46b03e64dfb126b609bad937eccb5b029eb64dfb53b02094b642ed8e74044c943400278c848d0231d04f19193550062e8278c94a900001498d2800029204d9a7413c64a740693ba17864396855b144524ee85e19011c2328273ba178640c76253c73436d7a6415f154ad40a1d0b32a0034665400d232a00d0e05150ca8068001a1402a5b001a1402432a0340514995034009618ce834002d88619243400d0e2186591a000430e21866935193000051154010e10510c0cf28d180002920027f8e10510c0c88e8010e107f10c0c88b49461c20fe2181931bb1ce107f10c0ca8eb5d8001fe0f8aa5b001b780f42ba0ab3035ae52f6003f4152c6003f4100036d0152c6003f6054b1800f6c05473941a2963001f6080007d82d40036b015a92e6b0e8ff00fc815a92e6b0e8ff00f6405c8fe76868d7297b001f20b5d8001f20b9000da4056a4b5cc3a3fc03ee056a4b5cc3a3fc03d7016b8df9c12346bb0003dc10000f7054b60036701d40003ea040003d50111c6fce19346b94bd800f5054b1800f504000d940400004d152c6003e6054b1800f4c04371c6fce2941f28ad497358747ff809ca963001e6080007982d400363015a92e6b0e8ff00f8815a92e6b0e8ff00f44041db186f9c073a07a97c006c202328e37e3065268546a001af80ad497358747f807b40ad497358747f8079a020a186f8c0c3952472001ae80ad496b98747f807ac0ad496b98747f8079602022861be303011d042000d6c0754c9430dfab41808b40f52f800d64068f8297318014440e2861bf56830319450c37ead060a3a0250c326b56830314a71430c9ad5a6c39c74000d4404396250354b60034f0100007e820dd8b41a1c80069a022d37be2121a1a80069602b525cd61d1fe01f208cedef88c8d394000d240407e76f7c4a4d0000013a172001a38083ff3b77441cb420a5f001a280aa795bff3b7744023a2127ff3b7744063a0935cc3a3f00d0405545adff9c79dd1018e75bff38f3ba2051adf6c4e3cee8814741f0006ec0903e76f7b8839341052f800dc811e4ef9dbdee2011687c001b702038ef9dbdee2031a13bfd4ef7b880c75c953801b302d4a9c00d98135a81a00036204d3debd068f4a9c00d78141bfdab121aca0001ad0213bfdab323650000488612c00024423d2a70035604999dfed5a93406a54e006a40b5000d481556a4b9ac3a3fc03dc1705b277f616397254e0069c0b9000d3816b81800292b525ae61d1fe01ea0b484b64efec2c08d232e0000a708016c9dfdbe58116821df7fb56a4681a953801a102d40034204956a4b9ac3a3fc03f85c023fffb0b1c9a07254e006f82e40037c16b830004f15a92d730e8ff00fa169f847fff616045a6a54e006e82d4003741000013456a4b9ac3a3fc03d841df08fffec2c18cdae61d1f806d82343be97ff5285831d0008fffedf2c089a0163e97ffb7cb022a5fa5ffedf2c08e821c6a06808563d068a5b001bc21dccd724cf21a0454be00368493bdccd724c888d022a5f001ac28f77b99ae4993134015380cf77b99ae499516b8180029269e8cf77b99ae49971d00067bbdc8cfb9265c507467bbdc8cfb9266474980680614e03401241281a002ab60b41a00afda082434000fbf682191a6c25e5340efbf68229346c525ac3a01bc04f1525ac3a01bc04e84a531fff682072d9a0000268800009b081698fffb410047602d31fff69f1018e98204fffb5d0c39346c0c8fffb5d0c045b04c643ffed743011d360523ffed5458e4d015191fff6aa2c08b6000002921fe47ffdaa8b063a6c0c8fffb4f28b062db04a0591fff69e5161474905b414d0ca80d292d61d1bc038701525ac3a37807560254c46740d525ac3a378070a020003850178530e23248345260c3a37807060301001c1808d19871196434d14000702020003a5010a5987119a468525ac3a378077c0800012b05496b0e8de01d1808552c851067934149830e8de01dd0301001dd022292554b2144191169504acb4a445748e0274e9110002b8ba444000a9088b0e7a470331a480002b2d02505708e3819835823d465003846a15d3b8f0cd74fa243369549c747f00e7810a4b98746f00e4c04574820a19d015121492f412e92200052439cf492f433a01492cc90ca3392493040773a293061d1bc038a06020038a0498946ea04542124e49a0000268c65800026880a184249d973d496b0e81ef01398c9cf525ac3a37bc04e40432c308493d3a0205f092764d00898417c249e9721820fc120773a0775068004d37121ad84a200b18269ba91ad8e8280012c43974a305a171c9adb708b9ea4b58747ef01244112774a305a17022db707ba2a4b58747ef012903d8c774a305a17063a028c1da25c723581ef4a30768970226b602774a3076897062d6c13451dd28c1da25c28ec08651dd28c1da25c38e8483280d0147061206802aa28e0ca41a03b1aa683190d00571aa683191a0a283251aa683293653c0000a22a86508c906ab418729530000292117d340004c4104810c906ab41808e80430ca0d568301168263861941aad060639cbb8ca0d569b0e71d054100648315ed06022e80a0005240e3f1920c57b41818e8032418af0ac1818a1f8c9062bc2b361ce3a0091ec8d569b0e11340453d91aad361c629d28f646ab4d8718e8eb501a14e1d7a0681a7e156241a5287df855990d000008b08137ffc216391a031f537ffc216044d04e2a0008e26b7537ffc2160c5a252dd4dfff0818738c452dd4dfff4dc18748e808befb62ab521a00b9f7db155a91a006b29ffeca2c7268a804e1453ffd9458115240071453ffd945831d00128613ffd9458314e24184fff65160c7470239e48000

private def blockRank (i : ℕ) : ℕ :=
  if 218 ≤ i ∧ i ≤ 446 then 0 + (i-218) else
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

private def active (i : ℕ) : Bool := decide ((3489 ≤ i ∧ i ≤ 7147))

private def kept (i : ℕ) : Bool := active i || decide (i = 3488)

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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem diagram7147 {V : Type*} {G : SimpleGraph V} {a b : V} :
    (∃ xs, Placement G a b xs (db 7147).order (db 7147).edges) ↔ (∃ xs : List V, xs.length = 7 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,1),(5,4),(6,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have size : (db 7147).order = 7 := by decide +kernel
  have edges : (db 7147).edges = ([(2,0),(2,1),(3,0),(4,3),(5,1),(5,4),(6,4)] : List (ℕ × ℕ)) := by decide +kernel
  rw [size, edges]
  apply diagram_iff_marked_list
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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
    (no0 : ¬ (∃ xs : List V, xs.length = 6 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,1),(4,3),(5,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)))
    (i : Fin 14091) (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :
    guardedRowValid db guard 21 i = true := by
  by_cases live : active i = true
  · apply maskedRow_sound db mask witness encoded 2 21 i
    apply pairedRow_sound db mask witness 2 21 i (rowActions i) rfl (fun _ => rfl)
    have ok : Good i := by simpa using (append (append (append (append page0 page1) (append page2 (append page3 page4))) (append (append page5 page6) (append page7 (append page8 page9)))) (append (append (append page10 page11) (append page12 (append page13 page14))) (append (append page15 page16) (append page17 (append page18 page19))))) i
    simpa [Good, live] using ok
  · have dead : active i = false := by cases h : active i <;> simp_all
    by_cases hit0 : i.val = 3488
    · exact (no0 (diagram3488.mp (by simpa only [hit0] using present))).elim
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead, hit0])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (_connected : G.Connected)
    (distance : G.dist a b = 2) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (no0 : ¬ (∃ xs : List V, xs.length = 6 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,1),(4,3),(5,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)))
    (yes : (∃ xs : List V, xs.length = 7 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,1),(5,4),(6,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply local_search_from_marked_row (total := 14091) (root := 7147) G
    distance cap floor ordinary atA atB near db witness (by decide)
  · exact diagram7147.mpr yes
  · exact allRows no0

end Erdos64BoundedCycles.LocalDistance2Region2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near no0 yes
  exact Erdos64BoundedCycles.LocalDistance2Region2.complete G conn distance cap floor ordinary atA atB near no0 yes
