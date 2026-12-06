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

namespace Erdos64BoundedCycles.LocalDistance2Region3

open SimpleGraph

private def blockSizes : ℕ := 0x231e1d36656dbab5e8daff83913569200445d3669b7501e75d8d27e0a034959aa55e9489014889b0c4ad2d8310acaf7be772c4b2a000013b56d8184e0c65f2810a78a8ac588d99ecd9000059090522c51a9c4c24138804c3571327370392250c4e0f58e8d06e89d3dd5d218d81d8b427c42a00001392446ce41b7c5843248cc582c5a6550ece90000719109e582a5589a5c549514c504116c7d0a9000000005ea482842f29305135775a36b8b93a398000000006a658441b7be476d36481c4b505a4a63800001316c4a3030a20b03d130d47c7070172f6a4900000000da964052c62f7f7b3c4b8a4460337763800001f988fe3e398d0583420a109b0839bb67179900003d4e93a4e3b9f4dea683145e0e44e12512a990000331007c955130a0042413447644262d4824f900002f968d66231beeca9590bf64b454c1886e3f900002740898712a10ce8518394103023fa65451790000f50cd6438789b65281351805e323f280be619000000007a6b2d2f2e752950342a706f31853137800000000283237353ebe27992d80503f32559f6c80000161211285330a08830a8fe378d118385be73900000000c77aae742c414c422739387f268ca83e80c03f0a8391c897200be38a07a905e548d7220e0a0000000058359543482f319ec4264da022481f2580000000023d59670afb0d1f79f69a05797f18bc780000329e8a4a737188d65c1a9909962228a4c277900000f88cba56138b4f63a1919c4a2b2912ea63890000000070684b5e5b11545295802a52874c617680000000070363b393c5b6e767bcd612a33435fa1800000000313667904da95323323b2460303b3151800005714888341f8b8703251194565a3c3331b839000000006bf44ff2427f49736d55515a4f62b3528000000005498f8e589427c4ca6db5f5b247bd6598000000004a26633237a94f3075862e34442c3e39800001f10052352211d0ae0bb5c51850583788e779000000006fd7db4a4a5150653e1b475097bd508d8000000003f363c453b3c1b31738b584639462e40800000000646812122c6fb1e791753e35454666248000028144b444158d88c4b4f3c4fe72451c4f13a900000000a830727f91656e452f3548471d595c3c800002e8dc863d25144583b24954363838b359da790000eca14ce3820904921b108b4b67931160764a9000027110a2391e9288e6f42c7ef33ae86a76f6696c0922b9594dcf21f035834a61f05d0f45a33c2fa2a0f38c45a2b1202f8343f11d0cc402606f16454a000031a04ccd9399b9b0dc7430b05564a3c1262b90000000059a7cf4c577955aedc842b31363e863a800000000554911a174b3698325b94d5ea05a36588000000005a5d40482a363923484a6424335a638c8000053403347c21908ee862e870566c1b968643390000120d46c387e1895292aa56ad4c133ba9cec7900002617cad233610d00dd6cb3cba3a21140b2549838ab19c661e4914f1dc6add6395063d5846ed90a00007f5ade75de3c1ebd077e232afc4ae3f1970091b56172dad8adb43598566dc964caa1d46d230f9a00000000554f3a33937229525357447e7a5a7e84800004f100f03badf4b39eae3741c2ff6b2e12038900003c8ed445e2f0c0d44221baaa85e29988e28c900007354064361aa547a3d43a191c9b5d0f0a85290000249205e35593b8929e25129d7747a499445a900005627648a95614c6e3f1915cf0931b8e87e81916836180450d85f0f42f0bc34180cb4c52b9747ca1ccc52f4220dc3f1d8400f046104cb589069c476a00000000798bd2cb30515a73444c443a4848202f80c4422d5664a1c57b28c5a94c521517da8e9ad27a1a5b48cce93309f2a0343489d1806b39d0432489a2853c55a1478d315e54d2b577398cb3590d2288ba0000418e148479d74311da6ebd9f6542f2817ac99000000009552393b3b56844078999c3436762c358000035998a687788e150c33bc59a037362713a4f90000268792afb2d0c0ae97289e8664113cf2e6859000044a82c1da2ec2538fa45b6c66912a984c41c900001da34ca4f1d0c46e33349d5164ace8a460539000000006bb650675e4f76597c54357d53b92e358000000002635381d6aa257312e372e36332f363d800000000609088f8bfa063716d8d3b3a36a13f45800000000000042e9e788b590b96c81bb878e9c43700000000000022a6ce7df3f3a0a128f2554ddb1f7000000002d3c39564c835f9b3f692a349d752a3d80000000039444e247250e390ff383b9e25aa3f2e800000000254c5a4227393a404c4b1a2f745d84538000051a810a823f2051727b0868626a4bbfd74b59655ed9a5897715541ce2808ba2b8ad1043c2d114a00001812c703c4dd71d28c3cabd0e2530a4d76ab90000280a45c2f3d3292e904c4109067449c958ad900006e17554ca269e0ba2923c1de12d571d0b64e9000000005abcfa5a6437585b2e332e46a67a8b33800002dc84968f180ed18321b0ec66b648a005229900001a8f45e2a6314cd8773cb6ce44442b520b06900008d8f91aa07d8f5684267334665f1a11426aa9000062424b42f2390d0e382a884aca24d098663e900002c1e8d26525406b736f96ebe55e69acd1ae290000abe520367dabac6c3050c25c87b3f16c704b900000000a77b67a982d975a39a9677912925592d80000000059705a8a4b55807b6d539cd295956ce8800001799864572b1c0c83724a0dcd4c700ed0631900004e8e8882b6137208eb361b4ee5d3493490529000000002e3f3e59296962a031393628383b6e4d80000298f4f25a1c0e07670e19f4725e662b610aa9000000006f2943335e79295022302677a6837e23800000000312e44bba9324077257f454e528bb273800000000857d335538452a34324c90383836243280000218e4405c1a90490251b984dadda81d0b64f90000000028833e2f813536718365313734247867800000000593b43236a724e4a4048431950448b64800000000675575587559565170afaa4d5659624e8124ea6396f6725ba21bf664e07745d360d83e0cda000032baa0e7d4f09c48521d140a833702996e3a91d9420e03c3b93146de763e3679dc620c7b5489aa0000fea1166ee6ca1c64a93a94cee723e8f8528e9000046098f67e26908ac8b43184826b614b270df900000000a19185844f7a3f434077bfe35d4e2d2280000000000005cae5ce549dd3850e9c5cfbe9f277000000006b7284a07f8675799c6c437a9b60313280000000037354f95382c423f4a2d3a3624427dba80000879b8c06e2e12cbe342bac06a2b28114b456900000000244041573ba81e3871782f3e3c442c388000000004236424f2639431a4a8d37398d24403f800002b8f49a31161d58ec49bc0532b544ac13aae900000000658f7d40785c583145242d777347693b80000000000008535e3b84ba771ece17bf74e9f4570000000049414a383d526b5b485b534289a7dfca800000000f445432a53645c383d282d36445124b3800005a2bcf2c88f503f6b75d8843ef14c31d24bd90000000027392e38575e9a593d3769557b613b7280000000035344666353d5456882d3137602f2a30800001a0ecd0221a1894cd084b1c96be218f882899000000005a55629e565c302830a262292134302c800000000312f3631bc6a848cff4580384a5c5f41800000000f8e1227d2e9e71413c3a33431b293c5880000159208cf2a6fbd68ec348e8764f213d15cce9000000006132519b9722343449525fb9322c645680000000000009add7e780cad9b5f5e7be8345d3b71844e1244d3e1ae2a4a60ec3b0d03ba8c1e0a42ca2f1230e44b0d04211a5026cf31714b3494512ccea00000000a63b29333b213870352b303a3721684e800000000515050423b6434342a3b1d242c2d528f800000000e25cb465bc3e40574e58492c575a692f8000000006b6b61ebb579753c4551353d4525333781b06511c5116c5a19c5c0ec49134652185718e10a000029980dcae54c4d0eba529608c4524128a0569000000008f151a1e472d2b2b25564a2a6d3e3b5f80000198dc7c431f938542e36cac70451e8e880309000000004e4284534f52464d4e5a5359711fdadc800000000e6fff14d51528b1e2a3a444e593b514e81d06f0b8aa244af49e2120ca12087f1f87b1908ca000045c89df6f1f128983f2d19cbe231b92886639000000007d5d5b534ecd42474e59555d6070664d80000249f62f0493bbb8f90e77efcd7437cf5167d900000000357f7d56372f3745408189df4580b87d80000000041c286ea9343644a2a684c311f342e37800002c960a0725ba4a9708d2d51128b301356e4490000000040463f457d28303a8636387aa0bd819b80000000094865d676fb85da17b4c6762481f621d800000000000047da62d27a14b4cedd52b42524b170000000000009b36863ab451bf8b1356b6d69e397000000000000449e1e56500f256ed51b077263c470000000000009d8261999c234fbaa9c3c42e1dc7700000f89068452316c965f1f1394f16af75113079000000007e7863b5593a2f33223c735833345c31800000000000070d58b67e895b582e9c396e81ad17000000007456cb29313c49322e2a31396f3d365080000110c4703e0e90920b77fbc612522b924ac4290000000058625d32874f5665383c472a3e414c1c80000140b0763f199508c5e1c1d0889967d0184e8900000000a9b943806f6f383445443b3182833c6f8000000001913275fa9613163462c3029282c5e42800000000000079a0a184ed7a59bce184e7301fc170000140b0602899f2058402b2c97a7f3c148a27c90000421749c2c2b180c884211046c4223953d218900000f9a98ea081140a060220dc7e31301950649900000000000076db12c87727b684e532fb789a3870000190c87e5d2b9c50a806aca956f37a603757d90000c2c1dc6dc7b3a514882fca916e12b93ca65490000000028bef02e71702637583a442588aa80788000000001e4952815561526732251e67857f44318000000003c343c99f4a13838678f83bb4b454d4480000000034433137725fbd25352626257c7659938000000006a2235616126343152335ade636c8f648000000004462a0a94d5d6f671a474ea332392e2280000160d4b4391b8f0e70a77446630951c60c28c900004e0d9823245df9c0e07f0d8ec672b914944c900000000acd07a733b80ce613f4f3b3849347d4a80000210d58e212eaea4e354c965068e2c88462529000000004240342e5f283b3b4d417d8284c1a274800000000294f8488826152c1258f6a38603d6a39800002089074533b3662e6a7d445c4bb4c29d2a8c9000000003d612865625998232253735e8f3aae4b8000034190522a1e985162b2b1f4928e80a29747b90000000059ae59725a792e292533255d64686f2b800000000ab28595fb7686b9b6a63262a2e886b6d800000000226d887fb37e25392f3226372b60985480000000000006cf18b266a9f3c44c9dc698d5c337000000000000d92965bc179c34651ac4776fd024700001b8e8926b53299bd39789a090442b1f89c969000000000000bd1a3c99b76d55d3b65ea6c896567000000000000568d929808d5386ecd9693cc55b37000000004f744958421d663f798a3436365d2c6a800000000000082ad9c046a1fe4b549abf78b24ea7000000006e9ed1722b4a6a273230644b5253292b800000000000064d51b7c3a72f1b512739798641b700002b964d4a52f2f4bc6b31194da62269558506900005c4822338578b47c91f1094d840442acbc5c9000000001d6ac163355e7a343c554f296e51d68280000000023303a912c8c5a3045323c4224676d7d8000000005dce7b2650232d282361552232241f2b80000179146c5c1e46446363298d0eb61e918dc41900004a1448e572d15c9a552f98cbc5d1599d192a9000080cc1bf3a7833c847d2591522633020528939000000005fa185b24c566d65726763726b484b7780000531510c76590fa86e841c22b0a2774a1f54a900000000e34a7729284d24314348447f434d7d1c8000036ad0ca484245d9d23218f53833528f04c6c90000000039379585ce78cf4c223226361f2d32438000000002a2a4e31331a4a31331e4c2f2caa4c478000033accc0a78f14082130c134aa7b4f1d850509000000005652567e73412c56522a49878ec6adce800004b8b2337851b0c8a48158d85c3a1a994ae7f900000000547c3a2b3a624b2a4746758ac0513b36800000000791b2c992f23786623623185482a2f2d8000000003057803144492228293b458ce078736c800002e1e4fa592f20cc262259710461cb978be649000019adcaa6842b7e30ad72b18cc884593d02a29000000004c3348a1d12b25823f41312a2a38573a800000000451a4b5123202f2660c1698a552f565f80000000045422c333f3e38393484528476922b4d80000000081377f2b4484321f48505b313f43534b800000000597a3b202a2f5141225f7d6a41c4413580000000000008725e299f4e27570de1bf72a19a670000000032464c545e142d80314f3526352952578000000005b5f6134431d524c3b36293f3c1a548c800000000714958644957514b58525f8d8cc6aee0800000000232c983a82542c3229452f3a463a29438000000005555757c858b47aa4a52595a3c45492d80000000071456353333c4a4441b72227477d653e8000000000000a7666dcaf4af5b28610bc473e6d27000000000000af4693b3b4ebb15c7124fe52f1b970000000062688b6865725221456124738f3046358000000004b4f345b1d2a6f821a292a3b24373c5c80000000000008b02144824e850df592b07ab59327000000003b1f2e3348381b2831543c385c81685e8000000000000a71523672c561c5ada24f846d831700000000555d35413e345986645252885b5460368000000000000973ea64c2e2555ad7b1672a70c9c700001d9a49f33608d8ea3918904cc3c2b86c6032900000000878d815f706f19152844729a9c5f8b3980000000052373c4d322e2323357ad06b406964608000000000000d71f7eda71e5d054d5b49cd0e0247000000004a4d5a93ce613c363a3c3f4ac02b71a980000000034352023468d7848393b3d39373c4d2a800001c0ec8e6b2114c462818945829f8519cf86e900000000000060f7b4b4adefd48cb9d37349d5b9700001f0b4ac55308fc7823198ec763d1dcb1692e900000000a83a232d38394019292f3b3820264065800002d90476371f5b0aa3c1d259cacab64eae53b900009ebd2245150964b2af3896d64a365315dee590000000089c5e1df404558566a28bbc4e1e0726c800003b0dcc67a35900e0a93f26110e01f445a884900000000d238267b7eadd18a484221333c7a92438000000007b626f71808eb336835c5a686a4f3d5180000000000007cb3dfcbf8693f8aa1c41913523970000000044749a9a5fa88a316a332f1c282c5c7e80000000039352324369cf03a6c436c656b41654080000000058243f3b4b85c056312b2f2f343fc91b800000000639e3c2c202b4a917f502b38333944428000000005b353d4652764b5d12172037a367d94f8000000000000e162db5a5ef94a36811b4469585770000000060533945427b44695e4b374a4468bda8800000000df813c6261393c26263364401a29353b800000000a7605f601237672e7898a6982c372fa980000000067775c88333b4d3e394d1c2a3678bb688000000009198484b6966446f6d4041544f2d484d8000000005a90cb604136412d323f3a2a6da74f2980000000000006b338e8b12244ea8bdc3c8fae153700000d07c5040572ea065b2b104722b1e958fe3c900000000000074bd8b436a1c415d5aae17eed13870000000040414269a397c68d47444b7d4b432b358000000005558591e3b3f244c5458524f2e22629c800000000000092814b0b32d8bf78c983b7c6d7ab70000361c8f87d249289c812ca911f508456543209000082438a88152d2062ee4623960496ddea304a938079154531745f49a15779d05d8f10f46d0c836a00001c0d87e2f1f8a5d348500ac8844408e4766890fccf50151804984e031148aa270340cc440f834a00001a8dc4c58391bd30956b999bd3021b0cb29090000299d1a707ac25074350f999a89c3a95cb8619000030934ca641e21cb49017095b93e81324a72a900003c9ba58382ba28964927930aa154a3b94700900006fc21366f1a0984c1d2623c6a2f198908635900000000646484363b22397360573835557a342a800001c10a68b73bae4e7247ec71607169ac0ae6490000338f162473c26a7e2b1a8b06c24379a51a399000000003c37283440783a4825397b8a393697318000000004546488d2c3da882a43545416e3a133d8000000009b90d7857b7aa2697f483946274d7de5800000000cd516177358852344640246c633f48238000000001d2e81a13f3e353a34413139351c303d8000000009f636758867d48566a682419214fa27a800000000cc74888372575139331d5373893038328000000003a44462e3941514c33579a4e49455118800000000275bb7a06a292d5a39402e394330335480000000073944f4f4b7673416a546e14215a507580000000073813e5f3f4d22303535311c1d6a303382741c05cfd5392151a59a29c65e4ec70c452f8bea00007abc1112c482bced1831124c2621942194dd91b48b54c681c0e34a91475d76879d56d0731a941a0000467fd06b477b61f086549c4a6783697d1a899000023a713868309c94ce611944da9c85c59869c9000000008d7a804a723c3f3c7de5f1617a5e3077800000000773a2d3f3d2e403e648680432f61687380000000092747a696b90624f88a863323142415d800005223c6047221648043270445e6151c38da609000000006d5c4ab33356af352a51445a562394ac8000000003e3dab122e6b385d29323d252e2e2d3c800000000491f313b2150953e40942b9446ab41508000023084aaa74d4456ec2101a5147a2e97d0e7790000000000006dc6ad459111b5fbe2770852a9c2700000000000090d923dc39d72564b553076c1e54700000f07468501f0b078352627582fb7444cbe649000000006c765981948b62735a5a686d86158b288250d21695b395633086b15cd62420c1dc4d17946a000000003acdc896c3324a617543363f58de44bb800008614180403d9ed162632adc46401e17c64a4900000000e273493b504d363f71754f5325634a5f800000000c95435262e35545d522b503b3823a462800000000c15f31534138303371556f37223730438000000000000813e67ba5799b758a20c0a6891467000000009e707342364b4b36423f2650925f8035800002b0f4962f260f4a441281553469a0af8c44690000000047935151573047897c9b4e5636464b58800000000203d69cf9ebeb44f80a6485bc24d654680000000000007f01eabc399fb88e763c9a5b15cb7000000003d2e3a481b43459afe49302b512c5c5b800000000555b5f701552b434a19734362878722280000000000000000dfafb2fbd96dd78e7ad388a660000000042444c3c4b493297397a6d863a362553800000000615c39273b3e3a411f2631428d774a3e800000000000077120db7b1d6387915f9b4899ac17000000003c553cd9a1e77fa3d1cb525b61615c2a80000110a858321b920da43298704223180c46f2e96244a1544c114510ac341b90f3c5134c60974e14a815ef5548d4d8ab1d4601f87c158360b8361103fa000052ab6064840ae4fa40732aa1892229889a2b900003e9788a3420928ca582e1c56c91a541f4955900000000898d5f4eb8444048433e7c292f3b85378000000004b6f95ab738e6a5d2a2f3c8527673b1c800000000312f58428f607db685654ba15d6fa06980000000055514e4076854d4c4f655453c3223e468000000007998496839366b23284163333e1e2436800000000462f32404c4b4a4b5c4d194c784f865580000000044293d404c20252e3c3d5243386676ab8000070a22c05c3312cb07c2c10c6e211b9c0ba4f900000000000080beca670d98b27a8595484e9d387000000004e3f4b4f5053151a6099845151543c488000000000000a75d5ca9b0a1b26b490ae730ce41700000000708bcdc4db2e2c1c485351257f3f4756800000000000056c1b2174f669b4ac9ec16966bf6700003f0c4344319a89e68b48329b55dd9580ac8b900000000d8e69082409b85bfa1d85667365b333280000229b57e584a8c84e331b0c51b0029894ee5690000241e0aa49420c44aa5411a9c8ba99b65a09e9000000002e2a94e864c02b65b248483956397d4b800000000618679d56265559c703538304361312b800000000be54bc4d7e44434971674b595d3fc8af80000689a158391aa4c5c573f8f1b09e8f29354e090000343bc385f3f3b0ec8e381b0862265c14c67690000309d43628360c05a67a818ca4932f268f64990000000000005ac9b6070a995aad81f3e58ddbc3700001c8a8584d59418cc56319b076512190c9ec090000000000003afd3b45ea519f7f81bc144a93b270000000033384bbb1c282a5a609e545832714c4f80000000045585b6f5e132099a29769ad3a36902f80000000021264a3c773232603a37aa6d3a52605b8000000005c6b5e52959a776d6c647c4974797560800000000d68352524f51399f552d3232243224458000000005e935b373a2b313f4d587f57302b585980000220c0764130310d63b18be2786e591ccca6490000000084595d5532382b799b4e49424c51754e80000000000008de71387499cb8712ce2570d71497000000003e6dba2b1d2b2b3424255c2c9f313d1d8000011090a625ca09cc0a247ba62902621f0b8609000025138ee3b31100a253309909e49458c5dd15900004e8e84630190e07249229b8e89552b4e418e90000a92d0d265550794ef52e124a03189ca8fe2a900003694c7285430ec54602d8cc8e460ec16a3259000020278e25a2d90c9a8746408f8793c198fc5290000000061962a56512e3e3d245d475f4c3b9a238000000005e5f666681a37e764d5e63614370663b800000000b08ee25c7c5b553b35363f2a36565b318000000002d3932372f1d5e9874362e2c5f2f4634800001c8906e352691e0ecb0e0e8a65a39958743190000000038453a3d4a2b33f02a2f31413e1c272a8000000003e43492b599495cd699f65fc915afa648000016bd67a453a1985c37170e0826817958bc6290000000000005cbf2feacf662cb4fddab90b347a700006c619623b2d10d10321d95c7a353b900563f900000000431f2d538448435d43401b213340584e800000000455053575712202c2d52535b2b383c8680000178e4805128174543422991825837100931a9000000008c2f2a28442c585531413e2b53575b2e8000000003c3f493f2860a5db5c33465b57986d728000000000000d39776dc183373ed471e4e5bc99770000108c0fc6696e42b5478c9b094624e1a8869f900001e098ae5e2c8c8b0512d1509e391f8afb41f9374950d02f91c221d4d23bcf8584dd200581685ca000000004f412537292337ab363e29694d84232c800000000000051f15abaed133ae2d61ed55d1fde700000000000086fec65971601c5b5252d70a952e700000000000064c5444b97522d76f8f2848df8f5700000d130b820694c0b676190c8b036158d468249000047950828f73cf590731f3d0b67c75250545e9000000007b7185592c694231552d26355f52472b80000150dc6833403557ef25ce39866250af496a0900000000394c554f7b3f32283641411c2ea67e338000017904822d41ab2931267c0546a51f2fd8c93900003b0c07a3f4aa8a2e73399b0262d2f9086230900000000000060dad356ce5f6260f51c8973a0277000000007377887a656f98977d79868f441a1a1a800000f8dcd26c3aaf2d7c8bf93598e95e1ccb11690000000080a0991868652e2350205c8a494e2458800004153dae3e698d5b8691b190503b1c4a654d6900000000455674524e975b46554f495956af7057800007d2ee8adb69a5126b31b22480736192ca8739000000003d43467197819c37302e3a583f4f3157800000000496e3638232a3b3e6c416760599db68f8000000006b414151786e5a9aa75b619a4b7ece80800000000c4b0712c373648573d61434e444e4f398000000000000a9670e6df2e3be834155e830f42170000000000005ad6c6698d61c3936dbc49f81228700000000414651597857656687505c15266080ca800000000bff0ab51b1735f5b6532424c7f385562800000000553d774e82454e404358554a43132f5d80000000000008bcbbfa66e93b684c601c58c6f49700000000000022898bdb77a13e94ce34354a98bd700002013cc8d32ea39487e6232d83027e6d2fdb290000000000004cb9ad78bae54c74f215097260b27

private def blockOffsets : ℕ := 0xbd456bcec0bb89cba7d6b9df0b9646b8766b7fc2b7789b7188b6b8fb64d7b5e24b5594b4baab4428b3952b303eb2726b226eb1d1eb1261b0c54affbfafa8faf091ae995ae486adeb8ad8daad432acc03ac4c3abc5eab7b6aaedbaa7ffaa3bda9e0ca96aea913ba8a81a843da76f7a6ab3a5f8fa5413a4d35a46c1a4230a3aeca2fb4a2806a152ea027c9eef49e9219d9119d1929c9de9c0599b9099b0109a5f09a014988bc97bc5969d795c1f9568194dba945ad93af0934a392e5e92a7c9230f91f5591b839164390fd390b649014e8ee648e5db8ddfb8d4cd8ce628c8268bff18b7da8b19c8a22f8957188dc0885cc87e80876b087222869a28648b85e62859f3853c884ecc849f78438482eee82758815af80c2f8037c7fca37f89c7f1857eccc7e69b7e22c7ddf07d4a87cf2f7cae77c4757bf507b3027add97a9a27a27979db279773791b978753781e877dcc77497768c3764aa7609075a447546774d00745747419a73cce7369973001725b071e2871820705fc6ff706f9b26eeee6e8ee6e2756dee96da316d6bd6d2836c9716c4516c0f36bc596b5676b0c16a9866a37269f6369b5d6936f68cdf68671682556764066ac26645b65f5d658be653a864e1b6489f63eda6360962f716289f622d661cc6612fc60d53606766013a5fadf5f5855f2185eddc5e5b75e0c55dda55d8a75d49f5cf405caba5c3175b8ab5b29f5add55a9a65a3bb59d20592cc58bfe57f0e57a00571e456c88568b85621455b47553c754e73549e15446653cd55336f52e96529b6524d45201551b19517225130950ead507855036d4fd8b4f87a4f4294efe64ea684e66c4e2854de6b4db134d5c54d1584cba54c56d4c05e4bbb04b5874b1744ab324a76b4a12749d754925a4874047e4f475dc46f42468a64641c45e58458d6453e944f3644a01445bf43fe943b3f4351242fba42a29424ce4200041a50416b8410be40c15408b33fe7c3f2bf3e5a03df7b3d5253ccf33c4793bba03b3b63ae1a3a93e39e9a3982a3938738e3d3869a3813e37d483774b3717436d02368353629b35e8b34c77341c23306c3259e31c5b3152e31010309a53036e2fd692f9812f4542ec862e79a2e3ec2dcef2d6682c9a72c2402bb4d2b5a92b0b42abfc2a7da2a27829c002965328edc28a8f2858f27feb27ca9277b02735b26fbd267dc2638a2557f24a86241a5237ab2321822c57225902200421b90216cd2125720b67207d6202e61ff141f8cb1f50b1ea281e20d1dbea1d3091ccaf1c6b51bfbd1b5d51adab1a70e1a31c19cdc199cf194ae18e9f189c8182e717dcd178ee1717316c02167fc163ca15ac51541914c21142dd13b611341512f39128d51230611ee9119831158110d8b10754102b40fbee0f7c80f3820edab0e9730e36a0dd8f0d2e30ccff0c1c70bd870b9110b5340b15b0abfc0a2db09e090948608ff00861a0801607c3a075ae06a01064a905b180551f04b560462e04094039680340202f2902ae80250501de901921014dc0113a0043500000

private def blockData : ℕ := 0x362e6000068ac0001a1f0000d4b3c0015e00034a6c07b1b8001b1b800518001aae60028b54002b22c002996000d299810ae200094cc081698001299810c890002570d40034010ade000a1b00280205a20004010c87000288c3d001a5330215b4001001486400253302059e0004a66043214000a3d10c4801a05330215ac0010042b5800253e03d8b4000a15002892a7a2199006b20019f5a00080031098004a66040b2c00080205960006650052baa7a21a900d6c0033eac0010299810ace000802159c00129f01ec5200052f005380d5250b2987b03f24014282803f240152d092987b03f2401c9014a660431f400080218fa0004606b9afe00080558002b531ae4bff80209ca000ad4e6b12ffe008272800295850043b0142d492983d821d80f60a56b02058a00051706b9afe00080548002b531ae4bff80209c6000ad4e6b12ffe00827180029585004390142d492983d821c8080004390152d092983d821c8095ac08161800150628692d28958140123050b524a603d8246098a9805004370142e092983d821b80a1c18a34000096308e000126142295e140121061142d4929b0f60908308e000121061152d0929b0f6090829885004350142e292983d821a80b2013c18126800012440000910895814012e142d492980f60970800012e152d092980f60970a6014010cc050b824a60f6086602f18278306529847000096242295e14012a18450b524a6c3d8254308e00012a18454b424a6c3d825429885004310142e292983d821880cdc7027830675512b028024c285a925301ec12616552d092980f60930a6014010bc050b824a60f6085e02eb419a2728c1bb82900800611c00025242295e14012218450b524a6c3d8244308e00012218454b424a6c3d8244298850042d0142e292983d821680b830da18326908a5785004b18450b524a6c3d8258c2380004b18454b424a6c3d8258a6214010ac050b8a4a60f608560308160cd1b27c60ddc147f4002026014010a4050b824a60f6085202e2c19a4a4e4f8c1abdc1f6600c9f18377051fb000908a5785004a61142d4929b0f6094c2380004a61152d0929b0f6094a62140109c050b8a4a60f6084e02f38b0c096be0b08282621401094050b8a4a60f6084a02b8c68000127404000093e0258a262140108c050b8a4a60f608460319a000049b01082988a9ca116f2d709c82b314899a2508b797b84e414c028021080a170494c1ec108405fc8ab520a625272845bf2d70aa2b520a625272845bf2d70a90ad482989494e116fcb5c2a42000049b0131c05000acb9afe00080478003aa9288a298949ca116e5ae126c05847ad49418b06ffb84023c0014323f26da905312939422df96b85656a414c4a4e508b7e5ae15c56a414c4a4a708b7e5ae15c40000932026ebca85001402b88a625272845b96b8499013466958264b8098e02800565cd7f0004022c001d550a0028055114c4a4e508b72d7092e02d19e52099882c72968494c05f60ae2958500419010598949ca116e5ae124c04e3340690cc2d4929801ec15216380a0015942d492983d820b80e8518949ca116e5ae124c04a3449c1324405a2a14c4a4e508b72d7092202b1a21a64660d5133b4c8732b0a008220216625272845b96b848b01519e0269929916026380a00159d05312939422dcb5c24580ac69928274038cd059433c6682aa78a7400009060204c028020480a170494c1ec102405d38a6ca708a57e1401445518e05000a30b9afe000803b8002cb29c2295f850052207c588514c494d698c1b97b848301611eb525062c1bfee1007700050d3d39a94e114afc280292000014918e05000a10b9afe000803a80020000142194e114afc28028f02000014d04000028f028500280534114c494d698c1b97b848101611eb525062c1bfee1007500068d3d39ba18e05000a63a814c494d698c1b97b84be04d2d33812da400012e81028624a6b4c60dcbdc25d02c88e5a67066011d2ab0ce832ad4e6b12ffe00825380020292e2310f3160dff70825380029b6538452b78500551544a708a57e1401428100000a182000014281428014028608a624a6b4c60dcbdc2570252a17852a376514af0a0094408049c9318349dc2170361d1371b620604f013b29c2295f8500531d44a708a57e14014d059745428014028c2298929ad318372f7093c0acf2a880001446548452bf0a00a234800024d03a1400400a10d0c494d698c1b97b849a04de5a7b78a283c13a9452bc28024702012724c60d27708340d029ed6000020b026db27810f04e831c0a001461328298929ad318372f709140b03ced6d2000090c082b4312535a6306e5ee12181645e07382760d403681ce19c7014002b34800025e0e850c494d698c1b97b84b41845d039c33b085a925307b040205b28c494d698c1b97b84b414296e81ce29d0550b524a60f6087820a312535a6306e5ee12b05672ba292b76275b0066e5b5b00ed1b2c13a18e05000a63a8298929ad318372f70918342e56b6900004841050c494d698c1b97b8484167bc16504f06d059433a3500f295a02797b2b70b79282740032b3dac3365ccc54f04c93183770519b000e8b4c60ddc1466c0022171494c1ec10c793dd6091af4c60ddc1466400204c4280208a171494c1ec104607eeb0489393e116ad707a7802f4c60ddc1465c00211527c22d5ae0f4f00489921f08b57b83d3c014c028021285c125307b0425c7eeb049a5a98d725ffc01046b00056a735897ff00411ac00142814021ec03ec0b5daf68349050d056e05ee0544014021e4028e04a1a000088e02000022580800022d40200008f500a1405008b500a200a010ee0170251a00008f30092468be096af707a380258a522a468a60d97b84490129112345306cbdc2248088129b193000051154000111c044a000013904b24ca68a60d97b8478805859c05ab520a49c8d14c1be5ee14c6700008ef00ad482b08e9c8d14c1befee14c5685149391a29837cbdc292b520a49c8d14c1be5ee1499808009b82524e468a60d97b8445017c533804274000110c04ab1c0a0014442c9389a498365ee115a0120528084ad4829272345306f97b8526700008eb00ad482b08e9c8d14c1befee149d50a002805719808009982524e468a60d97b8441017bd20a50119d8c98000298ea00008fc080000262084d8581094e00011ce01d42800a01599808009f0949391a298365ee11e8163d2d858119b428a49c8d14c1be5ee1499c000229402b428ac23a72345306fbfb8524524e468a60d97b84760627067008ce84600011c81d48820023902a099160465a12040046e06404008a100923391a09697b843180597504c8b02534943ca61ec0f33004955d2c8b021ce809010022740248ce46825a5ee10be0145fc1645812948080113601a2e099183d82174036ef839160439d0c7050009f0f28b34150cfb455258e05000a48a3ed174070bb4d6da000085300aa29112345306cbdc22702000014b0542f16d01380a4548d14c1b2f70894091378a491867610a050084f008a4548d14c1b2f7088c0a1400a01470506f1570a8ce83280f66ca6800000990855c6dad000009e2028570d84e83f421899b19c0be1899b29d14a04ccdb4d36540001082010a4448d14c1b2f708a824aa1199b612a41491349306b93b852548292468a60d72770a4800023c20000264210a00500a480000292292468a60d93b8478534cc666d8ce980a4548d14c1b2f708882449e279b632a4e518250b7fc7805112004d8000107601000000a483c4f36c668a4680a2a60019a91a028a980042092345306c9dc224201be8a7e0a968009bd5ff364202268007409bd5ff3642062d8330fad04deaff9b21051d0110050083100f0e1cd092899e98357b83c040104899e98353b83c040122a267a60d5ee0f0100488899e98357b83c040121e1251234560a85014023580be1a48996f825abdc1ff402071be298e0a001314045050c489572825b2f708a700acd4d00004f412a7299f68a9a00009d8200000a4b1c0a00149000002942a3ed175340001390432b85da6b5a800009b82dc4080117c04cb78b6809ae88810022e80ade2fb7833866625e2fa2d214d171837705135000cd71837705135000925033d316af707ed00844080116405958ba55942204008ae0265138cd52400002842638140028422204008aa025c498c04eb531c0a0014c444080114c0549cef025a0a125132d306cbdc22880b3e24e77833985ac9cef0a741c9d6d025b37ea4eb6833a31c140026a0a8a2a714d544a066a29cd524000014c58e05000a620d4a29c09d2ac702800511060514e04b303f4e0a29c19d0d4648996f825abdc1f4c02c8785007d30099052d3812a22d3244cb7c12d5ee0fa201643c2803e88052114b4e0cecccb08a5bbac53a06618a5b7bc32d8000013505987208ab2e99b0e744a00011d405ba5328258d849a2500008e603ab6000026c2a8812c6c65445a052a204b1b29c9132df04b57b83e180590f0a00f86013995103726d873a0192265be096af707c100b21e1401f040273be104b1b2963198b3ef041586c39d01990f0a00f7a013a2a0963632681755412c6ca58191d6aaa1585c1823a045059a65000004f8407ade2a842d000009d08094ef37556e204008e82a3a7f5e09881002360ba4377786762500008b2026c6948edef0ce800a0ad3589400022a809b1a520ad0274a5014f29ad401f51a7b54446b7102004784b77c61e09a2e306ee0a1d200104408011a1639b1e09d0000013443190858c3c129c8666a21630f04e8008fcf69a001d051f3c12d8330fb68a3e786740c2820a88028040301e0d26c243400011f81244ca7c12d5ee0f260105220d14c1b2b70884090693612375000047c1528310349b09342d05248d14c1bcadc26c25a0ac23a468a60def6e13612d05248d14c1bcadc2689492345306cadc23a099e50349b194e400011b0400002642c70500099084c9901a4d8ce8b41492345306f2b709e25a0ac23a468a60def6e13c423a64ce049a000045c1000009a2c7050009a20b54c99c19661137aa6918019ceb280002260812718d049a15216a494c0f608bc082922851a096cbdc22f02674e31a19678e74e31a29d600000268a208008d091274c93268a58000009c9c41001161488e9a4cb40e740d99932591a19358ccdb4fd532591a29603694943ca61ec0fdc04421d54d391a073830675534fd968023a4329f04b53b83f3010438a1a3140cc6c39a340000484131c280048410d8b6381268638140028c2ca1478b63832d540c0cc78b63853a6380a001590191a2d8c301cc329f04b53b83e701d0c991a2dfc7039c032345b1b6700474085a925303d823c20c78b759b2978b8d16d6361ce81896c702468194e4b638326860302f392d8e14b48653e096a7707b202c327ee7276700e7330079fdce4efe7002313412ddc14274002146825bb8284e800506825bb8284e800510050084f05d25121af0a2214c54a1bb8284d80042d28354b424a60f6083408a5a125307b041e0462a50ddc14264002050d35a321a28a14b424a60f6082c080004160490894c84b4bdc20b0248c0c54a1a5ee10581322e2869ad291a000012304c70a001230452d092983d82090200010481242253212d2f708240923031528697b8412051ab94731a0e4d06381400298abaa0080104815cea2a116394b424a635f60a2308a968494c61ec1498454b424a630f60a22a8a125307b040e04a54fd4da16086ee0a11e00102cb043770508f000cd22cd683540100203033589354442968494c1ec100816b8cf5890268959b60508900080000149035913713a0151424a60f6086826cac08e04a868a5bb828428004545092983d82160a535811c19d02968494c1ec1070400020e0921129909697b841c1246062a50d2f7083829bca3435254010020e0ae6f29a08454b424a661ec13461152d0929987b04f1545092983d820a09543b7b56a246062a50d65ee134400008182b51230315286b2f709cc4271cbc1332c10ddc141ec0020b2c10ddc141ec0030def69a1aa008010e18677b4d000004d1052d092983d8214221b4cde094e414b424a60f60830a8959b60507500096ed33786740412b36c0a0e600120af7824d66199046057bc32cc336238c0af78a640a67a50d5ee0f28114b424a60f6084831941a4518af425abdc1e3020c54a1bb8283580046b50684504518af425abdc1e1025250f2987b03c204640552b121a00004784c7140023c211462bd096af707f825250f2987b03fc1216f82a95a91a350642df0552b526800001344c7050009a221c5fc35058e564818a943495b84e56c23a062a50d2f6e13904251c5fc3505811d01175486a0b1c9a000e2ea90d4160458018327175486a0b063a04518af425abdc1e2094943ca61ec0f10480a2195990d00c2bf8623058e46980c87cafe188c160c4d0350327439854e08869a2c5a02464e8730a9c110d3468ec198d2464e8730a9c1179a68f1d6c03327439854e09b4d3468b60014327439854e09b4d3478eb1d4001e32008c80a360283c02adcd6213ec01e64200095ac0807f80014dc0d63a8003c5c010000f170040003c64010000f068014ac5003c64016a1cc5a92fe010dc60012b58100fd00037069c28b0abe057880078b802f0800f058014ec34000112811f0c00045204f82578a008a40be180008dd00c04003c54018040078240091f1a000088c08000089c092b050044e0400011b60178800789802f0800f038016cd0000442047c3000112813e095e28022502f8600023640301000f1100601001e05002dd454e51a3e1f8000acc66a0000acce9193e1f8000ace8c7014002ac20001e03002ca22b8ace02a493f53654a000056746380a001521250ca0294e7a50274542608008f8231e7b619419d80e2cf6c328538064a2706b8650a65600a00ace893b6190995280001598d2727c3f000159d005a984725062bdbfee103070006293b6015c676ccf59c8e7975015ca7e1800089820000898234e7c406138e02800565a19f1008233fde008cee84c104a71c05000ac80007f6803a0ce4856265600a00ace94ed8b6b332a500002b31a4e4f87e0002b3af860002242000089080003fa80422676c035d6a76d8db12472cf005658e7454958280228b902bc4003f8805878a128c1eddc140740023e180008c9f04af1401197c3000116e01808007ef00b0f146b30283c4003f6805e1001fc200ed250d0000458804202001fac0300800fdf0053b4946800022bc023505404003f480601001fba00b6929b29e00005115594a50000fca01785341530516a71189418af6ffb840bac0014a0d696a5363b1400292c7028005258e05000a108c750007e3008000051858e05000a340b1c0a00142c058e05000a22022d4c23928315edff7081748002958a9eddd425009ee7b5a18ea000fbe0100000a626c70280050d0109425d8f04d110090cfd8f0ce2b18ea000fb601d638140028502c7028005030131c0a00142404496ccf6b653c0000a22af2818538a38284d29b1d8a001496381400292c702800528431c0a001408131c0a00145058e05000a0a0210a85dd40c70280050c1638140028180892c56cd80001f9200b59680a853659b8c638140029f02181a1c0613ac36daa7966b0db6b6ce5809d6c638140028a08c702800532044522b618e05000a44080007df802d548c05495e647827631c0a00147810af322c18cec31c0a001468101bcca35667653c0000a1092831c0a0014a1085cadb00003edc016951b01628085dbb608104c309d980410aeb13adb1b16e2ed6db6c0001f5e009b1301507fdc5c2743506ccdb5a00000288812c519b6134901ce759b633a6a39433656a8400014445000802942277d1b6d080002926a001005184c2fa1b09d6c02a02236d6c00003e7c01000002920602a4be446c275b002897d625b63618c897d6674d40569b6b6034028b5b09db3000a2dbeb33ad8060656b612db60340a4cad6c675b018e05000a622d4c23928315edff70814f8003156a65ad1091ab213b300b5308e4a0c57b7fdc20536000d13505709d03281b92ad4a6c0000aceaa0000028420531472a84e8000014c4062bf72a8cecc3d17e73ae5519c1c77ceb954a7653c0000a63a88a00ca9529b00002b3b2a60000511a100005384047030ab76db4ac5003c3804db401c3054277560239156b361edb02aca2e4542730000781008cf32c5203c080522e4a6b33a300007fe026cf32c5203ff0155f22a12d92b1400ff404db205ebe454675b0197156b606d102a4e25c5427601c4b94d6676327c12bf1401321253940003f3018c9f04afc5004e419152145a9c4625062bdbfee102790005519cf69b193e0c7257f680278b1c14002788c750007e20200002743193e0c7257f68026e0b1c140026e0b1c1400267022d4c23928315edff70813b8002a51eb667865193e095f8a009a200002688000026c20001f780c64f8257e28026a0e800009a820000265022d4e23128315edff70813a8002908f5b33c53b018e0a001318116a611c9418af6ffb8409cc001a20f5b3d5929d0c092e67824d631d4001f480b8c9f06392bfb4013e131c140027e08541c54b99e29631d4001f380b8c9f06392bfb4013a1663828004f411441c54b99e29d6c464f8257e28026c265b1440629ad88c9f06392bfb40132131c14002642c7050009c8221f4f6b6da327c12b3c500565aa88d4be1e09cd86000026a0b6711062bdbc2e10c56001148ac878676d80003d4c0136dc0a8549698786740940942e534000009e20ed8bb5a0000026880e16c2e13b619b6830c7b8b8ceb006dcbb4d6d80358cdd7096d834b7c66eb8cedb6c0001e86009b4e0541bcf4cdd729d0a5032a536327c12b78a00a63a800001361029d9156a327c12b78a00a220000144400000990b41d2c854276c3311a98cd5519d0c0c12e2a12db19846a412e2a33ad8037255a6b6c03ec672a84b3600003cc4016ca81506f8ce55198ae0f6ee0ada40042e0f6ae0ada4004c2c19a1a0808007e40c02003cb4017e6458c121b183db382b650010788007dc0bc2003cac01a0d6c8b18a46c60f6ce0ad8c004101000fa812165183dab9c1f50343f0ad928c0089ab524c524e5183dbf5ce14456a498a49ca307b7eb9c29a0ad493149194e0f6fd73851100003e2055d152b00a00a2270a12728c1ed5ce0f88173183f0ad928c018ad493158474e5183dbffce1495a9262b08e9ca307b7ff9c2960ad49315847465383dbffce14918ea000f7816381400292c70280052c16392b05a00a4b1c0a001428118474e5183dbf9c1ef02c4e8c1f856c946014741aa450c60fc2b64a7360a28cd40001595a9262b08e9ca307b7ff9c28e0e800000a220c23a728c1edfce0f5814be8c1f856c94e6c1c6d493158474e5183dbffce1450400000a480fa307e10a5929cd848ec67400014c5a87286307e15b259cdb071466a0000acb634a0000a220c75160b4014a11382183f0ad92ce6d848c694000149199852466d8ceaa198dd66d84b31a54b315847465383dbffce149162759b633a619b64259d66d8cb6cc6cd0d72ceb36ca7598005b5b096601fc16d6c675500c7028005184611d39460f6fe707a831864aa4a33a0000a480c7028005084611d39460f6fe70798344325d00259196a5600a00ace8e5643213996a498a49ca307b5f5ce159c04c34495900ae33a1a832a56800000511029ff156e2b91509d001b92ad4c48e5509b735884bd804081c001d2562801f2b735884fb0079048002ad4a06adcd7041418002b635c10506000f502ab3281a4d02a7815e1001fcc029cbd9b41a00004258051828000426805e1001fc403839efcc64340002124021e1491341eb6ae707ef00b0fc673d30723463828004e419400042380645480200934095cf70fc673d30189a31c140026e0ca000211402000026e0d2a4010049604e328f70fc673d3038a8c2340003f480454d056114328f70fc673d3048d0840d1286a3b87c6e39c6002c71c05000ac80007e500e854351dc3e373c70b02c7454351dc3e373c9696068ed8e0a0013a16c03ca86a3b87c6e7921b2c0f1d00001076016381400298b5244d07adab9c1f7c0200ca386a1f8ce7a60916380a00159d0082911a8e2a1f1b9e1800b1d8000226808000095820000052416011a8e2a1f1b9e4a401a3a6c000025208e2c0038898232db000009382000005141a0071130467412008024a0b82380424d0000082f00aa122683d6d5ce0fa60125002380425f440200000298d42b882047008ce800003e78042a420820a0465f34020000029310b420820a046740a80007cb008208e15acca79409c0ad6a73a6d800009622ae00fa24ad6a586db61b0c0f424aac7345a4db02afd0019ad26d8157e800c96936c0abf40062b49b6055fa00305a4db02afd001000046a041e45e88968c70a0012d07450e34128668a29a000004f163828004f11a28ac7014002b20001eec03a78a836e29b36ac642740c2629a6ea14a638500090821898a6a900001444340d89122809c286245033a0163245012db0000051100000910e852be3245033b600df19378a94eb60089d478259b60000f4e010ca82289d47867400632e51a09426e2ed34000004f10116fee2e32f3e011a82e96fee2e5345480ab5c0066a90156b800c95202ad70018aa4055ae00305480ab5c005ea90156b80084b3e16517460474d83507edd7093401300801345f2ff384add50818b0260100273497f9c256ea840c74d807ce12b756ab0626b6c01f77f384add5a9c31c5b6c02977f384add5a9c31c741e1a18e140025e0bc5742831a2942402004b6059a18a680000136131c140026c22402004b20737866b1c05000acc600021080e952acbb86027565dd9a419c7014002b3a597795d06700000f0201000004a204e1665d325ba0ce809008012781c2e19a684600020b80b6a65acb0c04a3000105407580000288ac75961819cd87ad26d8155980088eb2d9a429d054b5972ba0cb15c659655c051ce831565b25ba14b0016565e57d00e76941eb49b6055520020a946b00002428080000498439af1569ad50000241808000048843c6f1509600007d20200001290795c25c6f1519d361800009382a215884cdc682dedffdc25244002918efb95196c33000024a0b2d063bee54674ca0f69568d603a1eb4a849a66c670b39eb4a8cb1800000950eb84f39eb4a94d15202a950019aa40552a00325480aa54004058d740126d535991ac0fa4daa6b5269b30c000092240ee92d092c72d98600004a68a9015468008e9dd25a125811d52c600020b0228a65c680000930c600020902c70a001261000009182b545340c7028005112a14754d5cbc6a809d6c00c7d8c84b6d806adc7d8c8ce812aad146998f5a4db02a7d00109d69a680604e7b4096cd816e74e7b419d35158261d1469800012305a9446a74d3400004d858e05000a63a8f5a4db02a7300111eae812c7014002b3a35e3d5d0676d8018978e92dd0a746c71ea28b8cb66c2acf1ea28b94e9b1eac86049a1864975643065b1492eac860cc9307b77054c600314c1eddc15318008336f95891033d6ddc15308008287cab120d0207756241a0f0800f18183c20eead486894c50000f0810613dce106e16044680000962000048410000ff058e1400242081b9ee708370b06268524a43460b7b7ae709709492b08e3460b7b7fe70970949290d182dedeb9c24884844cb7b57383f412c1ae7b9c20dc2c28a92521a305bdbd7384a84a4958471a305bdbff384a84a494868c16f6f5ce1290908996f6ae707d83261ae7b9c20dc2c38e9958e140024c204e109e0c41c8d149290d182dedeb9c2442524ac238d182dedff9c244209971c213c188044d0026c571c213c1880c549290d182dedeb9c2489492b08e3460b7b7fe70922d10e8ae38427831028f4434ce109e0c40e3a00908996f6ae707f0a69c6bdc3107234d404a1c6bdc310089a04c80004d164b54a1c6bdc31018b6000004e431dd52871af70c40a3ac30104a1c215ee1880c4d6c0792870857b8620516d83636b250e10af70c40e3a2562801f4403440b7034dc14ac0a978a007cf00a760d000021a8092b0a0086a020001052014bc5003e680761a12b02802560d8a782ac68395320280252093e38a68000004e852b014013a14c80a0093827671cd4ac05004d844ac28021680b1c05000ac80007c500e8000125044ab19731c04cc84000085602958a007c300a56050048c1d25600a00ae2e2973bc5c6752b1400f82014ac0a00908232e778a8253b360254d9155421ccac05004e44ac28021280832e7a844ce8132028024c2e0639a684ac28021080aa0001ee4020000244230e208e0252b0a0083e0200001490000f6e0163814002920000258829e208e067425614010740407107d12196d800002570204f107d1229d028a76a8d000020b80b280000918211586bb6e9a0000415010000132131c1400264200004841000009f099d716896aa9010012e1659675c5a66404004a86cae922819b2ca08a0674000081a02000024421ef35a68d8027dc68258c0667e7dc68666959b60541200324acdb02a090010000203808bba9a18e14002520c8a204a34528658e02d34000009b098e0a0013612e2380425088c0002b3a6380a0015455025c47008cc72e23bf0253a012e39898253b3600151646530873a0514700849a362a05628e01196032a358a3804a74d80158b9898252db0032b166098439d6c00640b468c0749c6410935b36c08bbce3208cb6d8634b4fbce32094e8638500091080007fa024a0c2ac01d7a3431c958b4012c52b1400fec052b0280258895814012081495c03589345a4cc23a2583d4dff9c248ad26244b07a9bd7384bc15a4c48960f537ae709220244b07a9ab9c1fc80c64eb806b32b49984740b17a9bff384a569312058bd4deb9c25a0ad26240b17a9bd7384a4048162f5357383f70182df3ae01ad4e84ac5003f5017292b02802560b8d20d62468000012a10312906b3268d52b1400fc40400004984958140127043f894835a967ab498912c1ea6f5ce125040244b07a9ab9c1f780b925f88120ac739b0092fdf20905604758318e92c5a0092274fec549056396c313020025265bbf929ba965831d6b498912c1ea6f5ce12a10c244b07a9ab9c1f380c58a44aab5a91ad69312058bd4deb9c24c21848162f5357383e5018418a44ad5639340a8050c52256ab022d807464a18a44a840475b6c00a18a6eaad560c5b6c03650c537556ab0a325a4db029c50010015e9944c8d04bc5003d901d83458a58682202008c824e4a28d052c40401170597a534d000004d84a80007a202000045411863be5025321000005240003cf016381400292000044c10558ef9419d000004f100c77b62432958a0079603a19eb1480f2c04ab1ded8914ed801519ed8d6c39d36086bc18c09355360d2de0c60ca926608b2cb7831853a6c0ca0da0c614b3093282d04600e74076a86b940646adba3400004a84c70a0012a104bf52d12698e05000a62d433d62901f70263bf52d32c7014002b3a0371dfa96a9db1875d8cf340e68e740011de396daa5b600eb519e3834d1ceb022af96891ac6db74bd57cb4c9adb666da714f4c27d96a1a145b6cdb1b8f48a7a613ecb50d0e3a07068261a0e2898bc51a0000049414ac0a009282446bcd34256050048c131c0a0014440003f41541156238ef0252104c72560b401494ac5003ec14ac0280292256014014e1495e38ef067432562801f2095256014014a1718e35c5c652b028025420000052406e38d71729d02a0471ae2a094baec61ae150873adb000c3045550872db007461822aa840468b49b6052ee00200471ba1132d02270e68d0c0003c8418239c7024d0c0003f160158e71c196380a00159d012ab1ce385386db995518e58d873a0682a5e50340ba2879de320d0d0a14dca399e0e43414524d3728e67804468000048c12500002290211585a9a6e51ccf0189a00001210400004f163828004f1000022702000013e13b6a69b94733c0a2d6544100112813215b6a69b94733c0e310400446050ad8c99a6e51ccf048e8000049840000884085a9a6e51d7af0289a000003f6041b6a69b9475ebc0e2d4410011d04c7fdb534dca3af5e091a1a296ee0a554006668a5bb8295500191a296ee0a5540042cd14b77052aa00273cd3728e69b61466959b6052a600324acdb0295300100001290ab77d35ca06473a5a3400004a858e14002542097f34824d06381400298ea0000f7810477f348658e0280056743d2b36c0a52c0042b1dfcd229db600004b10061a8cf64d361ce80f4acdb0294700111dfca654a5b660cbb19eca65439d0c02b1d2091ad81beac74864d6d98059cdf563a452c66c1d3b37ea324073a040250d18e1400246098a01680b46831c140026c2ca09da0212682a19694ed01195258e05000a48a5a53b404674051694ed01296c0323c54a6d00439d6c03a2698c82326b6d80d1774d31904a5b6c6cda58eba730c8439d0032260848d6c0e8cb22608c9adb618bb8b2c898252db6db6672c7459c84c21ce81ad40d9141983cab120d0000838263940020e0860f2ac4868b23ca64a9b5ce105056c239e53254dfe708282080703cab3234591e53254dae708182b611cf2992a6ff3840c100c8e07956a4d8c253591e53254dfae70a23184e4b23ca64a9bf5ce14461130000a22ab1ca0010104b611cf2992a6ff384041094380d9381c858e5184a6b611cf2992a6fff38526309c96c239e53254dffe70a4c22c71a8005258e05000a480004384b23ca64a9b5ce10e118e05000a6218678d9bc19d6c0002142618e05000a22226366524196db20c7680041842ae36652429d02a046cb22a32db6022cf1b2c8a94eb6d802365f72a94b6db017161b3f32a873a1ef2834061bca1a28a01bef68d294000048c102021def049a6a000026c2000024208025877bc32db600001444d0e32cb0ef78a7600000524251410d3780e75b004b0bacde296db0c19a4505dcbc073a00000962021ddf3c326b6d8124b0eef9e296d9b03f3450577c61604759b3096e99b091acd98d57ba66c64d6d9998aa3af74cd94b6cccce8a3af74cd94e805630200e40016c0435a6df480d3101402b181006e000c4cc231a6bc220680001e5e00a56140105c050b524a60f6082e02b8295ac08d97000510b54cc231a6bca20d00003cb4014ac28020a80a16a494c1ec10540400020a80a968494c1ec105404ad6046ca800307f2d53308c69af48869284ac0a00950a16a494c07b04a8695300a008260285c125307b04130146b1f95526130d37cb11a00004b12114af0a00930c2285a925361ec12618470000930c22a5a125361ec12614c428020880a171494c1ec1044058ee58fcaa9309869be689a00004910958140122142d492980f609108000122152d092980f60910a60140103c050b824a60f6081e02ca3963f2aa4c261a6f9e29488452bc280258c2285a925361ec12c611c000258c22a5a125361ec12c5310a0081a0285c525307b040d019b483963f2aa4c261a6f9e3a12b0280248a16a494c07b0491554b424a603d8248a60140102c050b824a60f608160396c7e554984c34df3444e518377051a60022114af0a0094c2285a925361ec129847000094c22a5a125361ec1294c428020480a171494c1ec102407030da183268a0a04c428020380a171494c1ec101c057f1a0000483011a289885004050142e292983d820280be6800012040420a622a72845bcb5c2760acc5226689422de5ee13b05300a008060285c125307b0403016f22b653600005515400004e4173c18001521254ac28020080b94c5598949ca116e5ae12f8141a3f26ca6c0000ace800009b82e7830002b8ea16625272845b96b84ba04c9679013a000026a0b9e0c000aa2a80e3bc9013803b12cde4819b520a625272845bf2d70ae2b520a625253845bf2d70ae252000095c0b555a905312939422df96b8558505312939422de5ae13104899d2508b4bdc21902888eb0d04d200009540b68298949ca116f2d709f0f259ac3433905312939422de5ae13a182d7ac343336173c1800159d071ea0309db301323ac2418ccf173c1800159d0a3dc0213a0105312939422de5ae1344899d2508b4bdc20d032d1d61604676163ac2c094e80001238102601401048142e092983d820903938a6aae786000508496514af0a009140b95c5b1449c9318349dc207028d3d39aa4ca708b9e95fe50053194e114afc280298ce000090c0a538452bf0a00a48329c2295f8500514194e114afc280294329c22942d5e1e0145048994d708b4bdc2050257a4f4e04eb9e18001445503067a702529c22e7a57f94014994e114afc280292069433d3833a4e0000968294e114afc2802860b94e114afc280298b644ca6b845a5ee10f065e79e7025e800001444000029420000141050a00500a508d5cf3ce0ced8ce1cf3ce14e952538452bf0a00a50ca708a57e14014214a708a50b578780508476b619c09525cf0c000a4929c2295f85005186538452bf0a00a6294e114a16af0f00a626aed86706740741ae19c196c6db2d20d70ce14e9b9c00012e1729c2295f850051104fbdf9c096d4b424a60f6087082c2bbdf9c19d39e180014c7502c5d9c0973c1800159d08de2ece0ce31b62cd8411a66518d31e091d27000049136d93420b66518d575e0716db0370cb0416cca31aaebc12324c60ddc144680085a6306ee0a23400442e292983d8213a74d7848d00003ec8050a050082300a302cc1a32173053e054401402084028d868000046e0400011c404000113a014280a011c40510050081f00ec68000226c0224529152345306cbdc235025222468a60d97b846a04e563260000a4e8000233024a000009b8259265345306cbdc226402e5a456800023103ab9e180014c41649c4d24c1b2f708d602a0a7356a4149391a29837cbdc288ad482b9e49c8d14c1bfdee14467000089500b6602002660949391a298365ee1178143a9d26da90524e468a60df2f70a4ad482b9e49c8d14c1bfdee1499c000233808524e468a60d97b845a05e7069013b193000051859400011581000004f845ff4b5ad4000014212208008a40c4080118c04929c4d04b4bdc204402e94fea413a11040044e053326508f0a409b0ca53ad4866529ce1a914d248810022e80ca7d054867404810011081648ce46825a5ee1012017505ed2096270000885009b9808009c949391a298365ee11f05db705ed219d1cf180013e1e508094d0aba6300027421db580b54973c3000292e98c0009b08a6d602dd0e98c0009908c3d601096cd000087a02148891a298365ee11505550b47ac0233b10a050087602148a91a298365ee113050a0028056506d1e505025345234050c200335234050c2002003f83ba0039cb02d342a14e1604254900a39c2c08ce815068290960465492905248d14c1ae4ee1492905212c08ce86d0be509604a5b198b1a5d5bd5c2581051d1b0a85014023b02d8680e3795cf18001348148506244ab9412d97b84630159a5594000027424408011a813a6d154973c300029200001421000009b09102004660518ed37400000990910200462051eaf35cd00004f13a6300026102de9d71f6f026e24e7783345c60ddc1420800cd7183770508200208810022b03558ad39e300027c3ca1138a6aa4ae98c0009d081d68a7354900000a62e78600053174c60004d84169453813adba6300026420a0a29c09660759c1453833a73c60004d1601866a7025b74c60004e599210cd4e0ce9280004470137ab740a9cd35986db4d342ce04b6cdb1b72d39a1670674111167024d6605da22ce0cb22776894600673a12829a534000013c4045254d6b400002688053ca1a09d894000235026d99ce1a11a19d004866b4d00460a4268252800045e04d8ced1484d0ce8715a1510050083c0e0214d0d0000456040a441a2983656e11504810a68dd54a0001058105220d14c1b2b708982704cd8c093400004d1000009b0b9e300026c20001048105220d14c1b2b70888210a66c60cad05248d14c1bcadc2642b415cf248d14c1bfadc26422d05248d14c1bcadc2728820023c2454a26825a5ee10381449614cd8c29d360a441a2983656e11a10051363064d1b017210513630a5b317ae083168c01ceb01488345306cadc2388266ff1864d6c18a491a2983656e1145d614cdfe314b600008c863ce414dbf0c073a0438a1aa501c038a3400004985cf300024c200761cd34540748fb1c09525cf0c000a481491f63813a01234e71c19630de34e71c29d0011e368d1b02dee38c126b181efdc71865b6017f7ee38c5313412ddc15eb002146825bb82bd600506825bb82bd600510050084e05d25121a1e298a94377057a40085a506852d092983d821a08c54a1bb82bce0040a1a6b46434e798001221259148020042c15c1434d68c8d21173d4b424a6f3d8258c22a5a125361ec12c61152d0929b0f609382545092983d8212095470a1a6b4a4d16a73c91818a9437ef70922b51230315286e5ee1244000041c182891598a94372f7092831051c28e6341ca96e79211299096fdee12952c90894c84b72f70948a5a125307b041412c90299096a56e1230603728e14731a011d108a968494d87b048412a28494c1ec10304aa08a1a6b4a46812a0080101061c094731a0e4d3000013c42968494c1ec10e12c90299096a56e12a17908e04a398d008b0000134742968494c1ec10a12c90299096a56e12613b08e04a398d018edb660000830c1448acc54a1b97b8488623611c09477d9a051d0c69154a5aec1680c4d6d8cdbc0d154a5aec168145b660571a2a94b5d82d038c8b043770573400c4b0437705734008596086ee0ae6801516086ee0ae6801c9aec13851c8d0315286ee0ae58011d820ab320da503a2fd820ab521a00008b0b9ec0008b082357d82116391a2c90315286cadc2242b73c90315286fadc22420421357d82116044d164818a943656e11c56e792062a50df5b847101c84d5f608458316db73d8001144b73c90315286fadc228e81e4ac84d5f60845851db600e256426affd8422c38e822efb0422c721a000977d821160446b0c74a84bbec108b06268d8c2b9aa12efb0422c28b63351cd50977d82116147d8d704707000b98d704707000ad8d704707000a98d704707000a58d704707000a18d704707000b1a608e0e0012b1ae08e0e001231ae08e0e0019ce557c7694cd440d0299811c14002008e0a00129f01df8e00042317a01a0158c08e060016c1f3465b203402b5811c04002ca3e68cb640d7d01402b1811bfc003010f9a32e906800041ec0100ad6046fd000cd843cc0cbe4360f7458dfc002442e828001221845cf637f00091092970be82a1405008e8c00a405b0879819622360f7458d42bf500962e8214a2804b1845cf6350afd40258a1402804b121402804aa05285a80f009540800012ec0400011d0801615c2d843cc0cb31360f7458dfc00248ba0a000491845cf637f00092200004910000094c0800012e4052b028025302850140239f002075c2d843cc0cb5141ee8b1a857ea01297410a514025308b9ec6a15fa804a50a014025221402804a205285a80f009440800012dc0400011ce80198a4b85b08798196a3a08500a0127814a16a03c024f03a828000239b0030416cad9e6065988d68a10a014024d02942d4078049a0400009660200008e640096c2d95b3cc0cb5135f128000a70f280000496040000962029581401258100db0b656cf3032dc5b29b00002a8aba99452d092980f6095e02942d40780492052b028024902a4a165303d82395002f0086d85b2b6798197232b005005513e2958a2802a8a5600a00a9090a014024702a5a125301ec12b404000091c0a968494c0f608e4c00b044432c2594b398032ec74ac01401593e2958a2802b210a014024502a5a125301ec12ac0400009140a968494c0f608e4400cc4430642594b398032ec653600005674a8a5a125301ec12a405285a80f0090c0a56050048604108e8c09d08b9ec6a928594cffd82620990a014024102a5a125301ec129c0400009040a968494c0f608e3400cc432c318330a014025e0a968494c07b04a501000025e0a968494c0f608e2c00d090a4b75521173d8d3f000a10928a5a125301ec128c05285a80f00968295814012d054942ca607b04712006403b1b52b00a00a4ca695e0500524845cf6352b3fa00a62958050053121402804ac152d092980f609420200004ac152d092981ec11c380160c63918274042805009482a5a125301ec127c0400009482a5a125303d823850032208a4609422e7b1a7e0014900000a48a5a125301ec127405285a80f0093829581401270668329207a049c109c1148c33a02140280494152d092980f60936020000494152d092981ec11c0801611c64904a14028048c152d092980f6093202000048c152d092981ec11bf801338e32486740000090820000497014ac0a009082014536537410ad4500a22a9282968494c07b0495014a16a03c025c295814012e15250b2981ec11bd80178c214d4a6e8250b56a7805252b00a00a4a56014014c4f8a56514014c44280500950a968494c07b04930100002542a5a125303d82379002c19e10a04ea5601401444f8a5651401444214028049854b424a603d8248808000126152d092981ec11bb8019987f140952d092980f6091e02942d4078048852b0280244324194903d0244215c3f8a0ceb60a5a125301ec123405285a80f0096295814012c4033a281294dd0429a8a0159d06a5a125301ec122c05a968494c0f608dc400bc4e19d1419c36e48329607a04a44eecae8a14ec1ee8b1bf80049c17414000938308b9ec6fe0012705c514b424a603d824380a928594c0f608db400a8c7ffa360f7458d4254b29bff609282e8212a594ca7b04941845cf6350952ca6ffd824a0a12a594c07b04941194000090a0200008dac00c881f43bf326ab07ba2c6fe0012305d050002460c22e7b1bf80048c1000024608a5a125301ec120c0400004c854942ca607b046d20046307d0efd4a90000149953000029307ba2c6a12a594dffb048417410952ca653d82420c22e7b1a84a96537fec121050952ca603d8242080000278800012040400011b3801988e07d0efd4ec1ee8b1a84a96537fec12e17410952ca653d825c308b9ec6a12a594dffb04b850952ca603d825c2000009a200004be0421083d073e396db83dd2637f000950ba4a0004a8539404009ca18a0841e839f023b07ba2c6a50b57fe01261741285a94f00930c22e7b1a942d5ff804985285a80f009308a5a125301ec12d8140fa1c8daa4d5507ba2c6a968494dffb04885d052d092994f60910c22e7b1aa5a12537fec122152d092980f60910800004b204141e839168e529a50b5607805260f7458d4254b29bff60962e8212a594ca7b04b1845cf6350952ca6ffd8258a12a594c07b04b10000095c08f941e83916811d41ee8b1a84a96537fec1245d04254b2994f6092308b9ec6a12a594dffb04914254b2980f60922000012a8105f87a0e45a045b707ba4c6fe0012974940009487418bf0f41c8b418e86142968494c07b04a205823bf1235b3140000904082541f408efd49acad80000988200004bc102b41e809cf8e5f11400056400002843a4900009682aaa48594c07b0496054c5341e809cf811d6cd80001248109654404fc4500015968b2e618099909852ca6860674db0c4f474cd6d240002460e95242ca603d824102d5c69809cd8a5a125301ec12f0435c658e067495b041a29a6dce00004f1036d234d6dce00004d134d5d234099742750802721ad3546833a0000012504451a69a600000246080002339002f298a3409660000048410000466e006853146813a0a5a125301ec12e1087146b300000254200008ccc00c887e8e049bab30000024c200008cc4009843f47065b67a00000a22a92125301ec122122cb087e8e14edb0456ca3e8e01ceb662a48494c07b0491584107d1c29660541043d1c039d83dd1637f000950ba0a0004a861173d8dfc0025434a21402804ad01b4154942ca607b0464e005649275891b07ba2c6a57fd004985d04ad4a00930c22e7b1a95ff4012614ac0a009308942d407804ab014ac0a0095602a5a125303d82325002930fb124eb526c1ee8b1bf8004885d05000244308b9ec6fe001221000024422a8500a012a404000095202a4a165303d82323002230f6124d63941ee8b1a95ff4012c5d04ad4a0096308b9ec6a57fd004b14ac0a00962250b501e0129c040000292958140129c054b424a607b0464200482187b0926b023a41ee8b1aa5a12537fec1245d052d092994f6092308b9ec6a968494dffb049152d092980f6092225605004a5010000252808187b07033581141ee8b1a85a92537fec1297410b524a653d825308b9ec6a16a494dffb04a50b524a603d8252250b501e0128c050a0140251808f8c3d83819ac18e8250b501e0128407a152b028025080a968494c0f608c6c00c193d7a3490a1285a80f0093e0200004b6052b028024f80a968494c0f608c6400993d7a6be2500014b06c5000009640a14028049d01000024e8086d09d62529b00002b3babe228000ae2ca0000265020a243684eb33aabe228000aa24a000026302090b2984eb53b1342ccc09ac7329b00002b3aa800009f820487bc409c0d9bb42cc3883329b00002b3af88a0002b8ea000027608385f1a04ea640002720b62d859146833b5ca04004dc146c56451a14e80a17409a0cecd3740200245025b0faf826853b1bda90baf85a01cec0249f3d7c2d0011d94f0000288aa422e7b1a7e0014212512b0280241808000120c0407656a5342b01402928500280524845cf6350a3f500a6285002805311285a80f00902028500a01204043e3928275b6099014012f81b4ba9412cdb000005258e74ba9433a0250b501e012d81038e8e096db04a28a03c0259029b18e3a386740000091828500a012b8100002570221c536537412bd4a00a22abe2500014211284ac0a009540800012a8118439a94dd04a16ad4f00a4a1400a01497c50a28500a62428014029884a16a03c0253028500a01298111c21c09d6cc04bd8e04b36cca797b1c19d6d500851c6096dba10000524da514501e0125818e9e14718675b6db10cec71865b6db2c433b1c629d28a250b501e0122814ac0a009140a0251a24800048c110992ca603d8243030c04a6b5248000484110992ca603d824103bc80b5f114000565a12b028025e0800012f044bc804261173d8d52d0929bff6095084a16a03c025a084ab908119d661a9da7440212cf400000288b4f3a20119d800012c41ce3be8804a75986196a7e0e1d904598611cb53f070ec863a05e8e9d932340c77a3a76549a3e250001444a84ac0a00950800012a1071ce8e1d9397c50a28500a490a00500a484a16a03c024c28500a012611538e7470ec823a2a0071c1b270ec822d9420000a484a28a03c0258c664e38364e1d90c75b00725d1b270ec862d8018e4ba364e1d91475f1a00025a0ba307b1bf8004b41d140c1630552d092981ec115d80172c6be340004ac17460f637f000958200004ac1845cf637f00095820000120404000094202a5a125303d822b9002a48a6c1ee8b1a7e0014e1740500029c308b9ec69f800538794000024f8084724d7c450001597460f6347e00159d83dd4634fc002942ea0a00052875a0100127405de18c9013b7c68000928283dd1634fc0028c3a1f0b863240cf5050002843ae5c31cf0853b6df2a0002420ba327b1bf80048416aa9d05f8c9033b6df2a00025c2e8c9ec6fe0012e1a0bf18a1829f8ca8800950ba307b1b2fe00254320200254308b9ec6cbf80095092020025303618c9fc19d94f0000298ea0845cf635285abff0093088ff1209684a9800014461173d8d4a28affc02442fd1c7f890cca9800014963638ff1229d1b608c1f448659b01c6b8c1f448a77c501c146928d622b000012d04256de969acac00004f858000095821736d4825421d4a00009482564040048101759736d486736acb29ada914edb472e60b2a453b36854c1c85180e74dca000090824808009640d8cf6d4865b60000095c08cf19eda914eead822a2a9049a6da70000268835cd5154865b6d8c8ea735455229d3300f545521935b6000012681054f54552296cda3aafa94480e74090a2e74b4699812f34824d198e1979a432db664c080094b2670cbcd229d83dd1637f0009082e82800121061173d8dfc00242088a00651b07ba2c6a50b57fe012e1741285a94f00970c22e7b1a942d5ff804b85285a80f0097082081b4d3e250001445d183d8d3f000a22ac1ee931bf8004a85d2500025424b2020025a0ba4e080c2529be2942d5d1e014994dd183d8d4a16afff00a4ca6942d581e014994e1173d8d4a16afff00a4c1ee9b1a942d5ff804985d34a16a53c024c329a50b5607805319a16a03c02560a2e73820319d36c83dd1637f0009108436cb040632db21173d8dfc002588716cb040653a6dc1ee9b1a942d5ff8049174d285a94f009223ace0fe0632db707ba6c6a50b57fe012974d285a94f009494b383f818ce804506d1a6c072fc2830934d9280adfc283196f4159216a03c024c2f72dbf850653b0d32825fc141873b6029a0f4141873adb6033b7b0c283296db028edec30a0ca760f7458dfc002460ba0a00048c1845cf637f000918262800946a0f7458d52d0929bff609082e82968494ca7b04841845cf6354b424a6ffd82420a968494c07b048410450169a7c4a000288ba307b1a7e001445583dd2637f000970ba4a0004b84cae928a01094a6f8a968494dd1ec14994dd183d8d52d0929bffd829329a968494d81ec14994e1173d8d52d0929bffd829307ba6c6a968494dffb04a85d352d092994f60950a5352d0929b03d828428b9ca2804674db422e7b1bf800498416c9140232db41ee8b1bf8004885a26ad6c91c0cec83dd2637f00096200000525f2d9658419d6dc1ee9b1aa5a12537fec1245d352d092994f609223aca3fe04b6dc1ee9b1aa5a12537fec12974d4b424a653d825252ca3fe04eb628a1ce5946b74a00001230430e96d347c4a000298b50231c2c12f88a0002b200002643a06e31c2c33b6d80a2dc71a32c53a0000134408e93a5865b6d80f30c749d2c53adb0c8c5022c126b6db1b424e28116196db636959e71408b14e86d65b469b0116a5824d601945a96196d998575b28b52c53a9585004108050b524a60f6082100a102844cd5459320d73d8d4afe80207c02e7b1a85a92537fb040f805cf637c00207c02e7b1aa5a12537fb040f804428e64d58e4e4376152b0a0081d00a16a494c1ec103a01000081d00a968494c1ec103a01107d1cc9ab1c86236500004b20612c00025902e7b1a95fd0040d805cf6350b524a6ff6081b00b9ec6f80040d805cf6354b424a6ff6081b0089f1f47326ac72289b28c26e7b1bfe0014461250000a2329c22e7b1bfe001445573d8d52d0929bfd8206402a5a125307b040c804a57150a0280444600520af8fa399356391c528c26e7b1a857fa8052612429414029329c22e7b1a857fa805250a00500a4b9ec6a16a494dfec102e0142d492983d8205c02428014028c2942d401e0146100000a2820000888400b0ae57c7d1cc9ab1c923a39ec6a968494dfec102a0152d092983d8205402253152b00a00a1095704a0c1ec102a01057c7d19d64d58e4916aa42d492983d8204c0221400a014c5285a803c02988000050410000443a00625ca78f46f6061429058c2d492983d82044024280140288a50b50078051139ec695734a8dfec1022012e9b78f46f6061429068c2d492983d8203c024280140292942d401e014900000a5095724a8c1ec101e012e51dc7a37b030a14834765184dcf637fc00298c24a00014c653845cf637fc00298eae7b1be00101a01000080d008a5a1253007b051854942ca607b0442e00544af8fa39930671c9229461373d8d4254b29bffd8288c2484a9653287b051194e1173d8d4254b29bffd8288a12a594c01ec1445cf6350b524a6ff6080b00a16a494c1ec10160134000028420000885400d0a4a78f466030261482c65184dcf635285abffc029309250b52878052653845cf635285abffc0292942d401e014973d8d4afe8020240295850040480452d0929803d8298a968494c0f60884c00a1494f1e8cc060c229058e8e7b1be00100e0100008070094b424a600f60a22cd048520403804a9e3d1ae818130a4162db6d89905004028045d2c0cfc4eca309b9ec6ff8005118494000288ca708b9ec6ff80051155cf637c00200c0200010060110a00500a382e2a928594c0f60883400aceb54a309b9ec6a57ff401498492b50a00a4ca708b9ec6a57ff401494ac0280292e7b1a95fd004008052b0a00801008942d401e0145052b00a00a282a5a125303d8220b00293466bdd1cf637c0021f80800043f0112a1400a014304c5341214810fc04976bd6aa4ac28021e808c0000298b52d092981ec11038018a2c5cac4cac28021d8099b9ec69a6bfa4087602a1a4b959995850043901300000a4b349614810e4050a14b9599d6a0da0456b12e3350000565a73d8d52d0929bfd821a80860000142107808ad66794e1173d8d52d0929bffd829261b189d0456b53ada080010c405b21408ad665b492b4a0085e02d9a61408ad6a75b6dcf6352bfa0085a0295850042d013552d092981ec11f7005288d9d6db73d8d4afe8021580a5614010ac0400000a23aa5a125303d823ea00a9c11644edb73d8d42d4929bfd821480a16a494c1ec10a4040882a8b2675b6dcf637c002138080004270102e8b225b6dcf6352bfa0084a02958500425010160ba2c99d73d8d4afe8021180b9ec6a16a494dfec108c05cf637c0021180b9ec6a968494dfec108c0445a28d849cf636f8004e875a573d8d52d0929bfd821080a968494c1ec108404314a150a028047ac0148061b409361273d8d42afa804d850a00a013450a00a0136173d8d42d4929bfd820f80a16a494c1ec107c0485005009882942d403c026208000098c0800023d200b11aa830da14a1273d8dbe00132100001390000132173d8d52d0929bfd820e80a968494c1ec107404000013e10000130814ac05004f850a0280479c0198371830da14ec24e7b1a855f5009e285005009e210a00a013a14a16a01e013a1f1400011e500588184b841935cf6354b424a6ff6083202a5a125307b04190100001361000013d052b014013612ae294183d820c8084e4212c200e50939ec6a157d4027285005009c821401402642942d403c0264200002760800023c200ccdc6084b08039d10b524a60f6082a023722800023be00c5030d6083269cf6354b424a6ff6082602a5a125307b041301000009a2000026e0a56028026895704a0c1ec104c04272109608072c3a8c6a968494dfec104404dd004004e68010026a0c3dd39084b0400475d2b6c52d0929807b04cc15250b2981ec11d900544186d3f326b4254b29807b04d85b66a00002620800023ae00cd2ee109a0f8e5ac00004c85b62968494c03d827c2000014454942ca607b04754011daee109a0f811db6c00000a4800009d08872bb842683e0c75b6d8a5a125300f609b0a5dc21341168116db6d953424a601ec132155a6908835a9d01b715189d624d6da968494c03d8268b34521481004048e8c4eb32db6db68d18e8c4eb53b0939ec6df00099824a62b9ec6f80043a0400021d0221401402690290aa4a165303d8238e00ace6c24e7b1a95dfa0098829580a009e29580a009882e7b1a95fd00436052b0a0086c08942d403c0267029580a0099c0a968494c0f608e280297a45424e7b1b7c0027c20000268800009f0b9ec6f80043204000219026a14014026502000026502a4a165303d82386008a9d26c24e7b1aa5a12535ff609d0a968494c03d8272a5a125300f609d0b9ec6a968494dfec10b8152d092983d821702256028026302000026302299c0213b0939ec6a577e8026c29580a009b0836a5a125303d8237e00a5a314d73d8df00084c0800042605542802804fc1000013f04d14852042604c9466a1273d8d4aefd004f14ac05004f10600001496a5a125303d8237600a8494604eb00c00004ec104a10109601a140140272087c9420233a114958500416046d4b424a607b046d4014b0629a000013e1256140104811aad4b424a607b046cc017a419ae7b1be0010381000081c080000292d9a090a4081c099690604ebd608001028110b824a60f608140aa408084b580000511015f4810119cdb38cba408094eb6036776820232d80d8ff76820253a06cd04852042c128c19a692b0a008482ccd158520424140a30c096db633629051860ceb6db2954b424a607b0467c014ab2a6b6db000004d87552d092981ec119d005132cebd6e7b1be001010400020208000014444a98322760312922432674db6c1589d912db6da6b424a601ec139738eb13b2675b6d814d9d35b6d82514b225b6db7a67ab73c85740a0e1482c76db6deac54f215d02838520d1d428140208600a180a4c1ab828d415d8154b424a607b046240143c34000115404000023980800022e40285014023980a968494c0f608c3802f1a48a785c850879a000009b82000013681000013b8142802804da043d3a600002b3aa800009d40800011660142800a015e1e51361774200013304140080134814331d26ce980000aceb64a850050099c0800040d40110a028046901654280a0117d00540b819bb60000265020000119c050a0028054874000117b0068738c1813ad830ce32e566764d0a10a0130816cc9a632e56a7621405008c2022ae094183d8205a0085c041026323000056750a00a013d0400020560095104b3b844080117405721c32276000008b6022f045913a00c78a6aad9280002046008e950a028045ac01501e2a1400a01496d0a00500a624281402042008d0a00500a30800022d200a17d1e6eb6c1800011670050ab8f359b30e95c7813ad810a00500a22450d026b6000080c802c55c128307b040640100868204e9b0000405c012a1aaceb6cc60000149000045740180f5a8c89d6d831188b225b6db025824622c99d6c651e729b373d8d42d4929bfec111815584280a01104066e7b1a85a92537fd8221c024280a0115500623395373d8d42d4929bfec1108100000a4c64c000149610a028047e066e7b1a85a92537fd82214024280a01153006833975b085014023d02d22a00a411e8116f3b5982485034023b0320200476060615b4e19d1cf6350af500802802e7b1be00100500458f2b4d84dcf6367c00284319300005115495cf637c002006008000400c0110a028046e06950a0280452c0150c795a84dcf6350a9f500a6319214c0a01494280140292850028053173d8d42bd40200200a140a01001004000046a050a00500a308000229200a0868d28275b0000046605b7233f72825b73d8df00087d00800043e8044280a0118816000014c6254014823102074fdca19d6c85a925303d822208428014028891239b9412db9ec6f80043c80400021e4024280a01168115704a0c1ec10f2010387372867556c00001158125000044fc01818c58c89525b84dcf6367c00292000008a4080000531000044f401a18c58c89d6c0863163265b619cf634ab9a546ff608710088618c58ca9d3600001118111b922c996c1404004420570746e48b2a7414b424a607b044cc0161c50d010e28d650228213d0e69a00002642000004f8485005009f084f439a9e3a6e408008ba028c55e8e04e800009a2da1627d1c19d8d98a149f470a7433117e8e049a6034297e8e04b6035297e8e04eb6c0850140223e00a87afce0935b61a90a028044740106c3ebf38a5bd428140214c020000028885da175f380e76db18bb42e83d38011a39ec6a16a494dff6089203373d8d42d4929bfec1124064e7b1a85a92537fd822480c5cf6350b524a6ffb0449010d9a7dfed5a9680e0ac19434c5850860ca34c0000249032287340da6b6f532f2910050084700a2fa8adeb00000a2200000a10800005284880280422804d3f53766000047a058ce1b1027400002410200008ec0b1d624d6c74200025e0b6d599ac4813adaa00004b4118ef0a6b6c00000a4a200a01076012cde1409d55b000013210db90e20cd52653c0000a4b6000027886dd071066eb600002688db06c60c096d830b9b1830674cac49cf6354b424a6ffb0456056329a6c600002642aa187636b6369a00009e3184e4e7b1aa5a12537ffb05253731c8c13ad8335cc6096c1b0ccd73186758c7071b4d6c36098146096cc6c134c0a30ce8c594a35b6ca53150a028047380623294d7ab6c000013610000131050a028047280401656b6d800000511d529412504ec189496f28675b002bb9412ccc24522bb9433adb66a79d7a69b06641395625b06e8413956275b063316b3a6b60cda6163225b666254a9858c99d04153829100500807009f30d885000047e0400008ca0244014020140298d0ca0001006011c51854280a011960150cd08500500990a140a010020110a00a0135050a00a01308100004648050738a9e200010fc04000013307400004fc14280a0118e010a739bb8c8c000159d10a00a01310400004c4114f62b13b69880009c9b6f94ffc8256a74042802804e8400008c100a0e329a000021b808a800009b8201d8da85005009908000029200008bd0088472304eb61b6d839bab12d9a6dcdc7375667619c451cdd5a9d085028042d0110a00a013a1d4000116a0179fea68000002688d6ffaa004009caec358fc4e8009ebd35b6c049584eb12db30ccefac27599d0428140210809a800022a40283654d6d80000268a2259d6db1d002004e59a7441913a0153674d6cc32c9c52c896cc374938a5913a1b43c51a0db8c2793c0934d405393c9e0cb41b6df9c9e4f0a706be505393c039d005392cbe7852c1b6e68b12cbe7853a130d314d147cc6b2800012104000025609334000025c221400a0144555e455200009508da2800a01496533e4dd0000043a0463700fe25b10a050086c08db794f700fe6741b4bc5349c00012446d963d5e6a700004a46dba47abcdd36d38a341b174e29a0db3a69cd6d9a0852a69c09db6329537f386746d1d1469b32eb74093586c591975ba0cb0d9d2465d6e833ae28880280402060506686a280008a82090283346a28000898224b826260f608683028334d000008882569421de1430251e100000524000028c2850028052451de1430275b04acef0adce196aa4280a0117406821bc2b738a6782ece3e39c02782ef61639d6dcf6350af500870b9ec6f8004384ef0aeca196c1cf63514f500850a361bc2bb28a7431450c090d004c17c51430a468031c4f62812935b1b431c4ec5021cb6c3659918e276281011d1e142260d000020d02a5a125307b041a044c35b14ae2800022280ad634d852d092980f609282a5a125301ec126152d092981ec110c054e38a69b0a8000122100002460800022080a4b1cd6c000005254b424a603d82420a968494c07b04b152d092981ec11f8151ca3809d6d813250c0612db6045ce50c0633ac2968494c07b04984a5a125303d82390305b5469b0db6dd34d852d092980f6096252d092981ec11a8130b62d12db6c6964f0b62d33a4e0bed8b54eb6129d6a34db0000096220db6bd35b6c480800922992b62b12db6cc635ce56c56675b612faf46b6cc23142f58935b661e2285eb32db6cd0971142f5a9db37ac6a49717422ca9db36c1614d1ba047273a3ca506b0d22a1ca50d6c652d092981ec11705289fe5048d30dca00008a825927f94326b6c64a52d092981ec11304c2c93fca296dbd6d5104e0b29f8a039d80000132107020c28d83e94b5ae8497ab01434c3b000004f107020c28cc3e94b5ae8497ab01434c3adb18ac830a707d296b5d0f3ab0143342db19d190614e0fa52d6ba1e75602866875981a315e17528daa9a844aab1ab584d660d7030a707d296b5d092d180a19a16db1890a0c00a707d296b5d092d180a19a18aa4052305480a45ea90148b952029116a90148a84052265480a44cc59a844a51db06d7e2187c0c4578000acf8188af000151f03115e000293e0622bc000507c0c457800094f80ec190002eb58c4e97200d09e003496c00aa9801a93802968494dd816964002f006b2001892800a99800c494004001695c002f00d0000b4aa0015a12537605a550009780a5330204ca000401026500030500a301a072005a53000adc929bb02d298004ae604098c000a360680e400b4a20015b92537605a5100095cc081308001d835b077000428f0016bddc0010a3c0058b535092987ec11bc054c0a0046f016354b424a61fb046f01bc15ae6000867e002068a1af8300012e1e56c5dc0010a340056d0a0024902a6b168494c1fb0492052158b545092987ec11b405510a0046d018c00316240012c581114e000ab891a68d7c18000950800012a16c5dc0010a2c0056d0a0024702a6b168494c1fb048e04000091c0b1aa5a125307ec1238162d51424a61fb046b0154428011ac063000c5870004b16044528002fe9268126aaf80c0005117c9800093082e4140048a054d92d092983f609140ce51704341000b1aa5a125301fb05084966f1fa49a0ca53c0000a4ca6f86c000525f3600024420b98500121815366b424a60fd82430329c5c10cfc00329b1aa5a125361fb053194f0000298ca278fd24d0a74f9b00012c41730a0024102a6cd68494c1fb04820529b1aa5a125361fb051194f0000288be2307b24d0a5f2600024882e414004bc15364b424a60fd825e0ce5170433b0008e90c1d92d00e6919054023080ce320a8046101029b25a125307ec12d04f1af2926852d6c5dc00109fc0056d0a002560a9ac5a125307ec12b06c56354b424a60fd82560b16a8a12530fd822f80aa214008be03180062bd800258b022264001eb92681236518396cde0024e8800b28127c5c10cd4002595724d064d9c60e5b37800939e0033200013210013bf2ae49a14a718396cde0024e6800cc80004f1006bb5f2ae968073a7ad55255d2d0011ad55255d33c8031d02e414004b854d92d092983f60970a94ba55c704d0a4d02e414004a854d92d092983f60950800004d858d52d092981fb04d871455ce168072db2961d73c29d000ad294b0f7ae40734a0a43deb90023cadbc7bd5e0246393545122987ec111c042e414004a58f1d73c1935f060002410210ad8bb80021328008c5aa28494c3f6088a02a8850022280c60018ac2000962c0887f0007e34f8180009b0b2800030f100192e2e086360016255142ca61fb04430159a1f33000132103669299d8187780093ed15f3300013c4149a8030ed001d76bb4dd7c98000948205ca2e0862a001000005385fb535f013f2600024e081728b82189800470c5a6027402966929a7c98000918206a4b0a2da5ad7c98000908200000051100000a636b2ca413a3000c54f000430112831571f7062a78002a15c34bd56a728a8a24530fd823102c9aa28914c3f608c4080efc54b38c82a01178100ef45680198db6d3400c70d6c12d849470d6c3348c82a0113819c64150089c08077a2ed8a0000c34c005eb8b8217e8005895450b2987ec112814bc51a490000948206c92533b030d1001262d9bc0934920001270413928030cf001a5d296cde0ca74c00005677502df17042f700092594b66f0a63000c539000756f8b8217a8005985330217a8004010bd400269145faf25004847301145faf2f54048c674c00005674008514bcfde01ced96f8b821778005b304c1430979fbc00474a816f8b82176800492966977852a460e5b37800930e003410000a48027be52dab78039d23000c52d0004b7c5c10ba4002cc0d052dabfbc039460018a5600096aa45e977f004134800759803de0b5650bced00448e1b03ff076d47dcc090102c763000c527000437ae2e085c6001028142f794011c8d8c00314940010d8a9452ef6008263000b004c4a17bca008313401e531285ef280214529b00002b3a03ab298942f794010e386c52aa274c4a17bca00891d003c0aa78681d050000111a0178d7c0c0004f8794b68280098a02000049b0114154cc006156002a5e003146400139a2af9980009d08b98280098602ca89a9c10b4c002a64f801854800bfeb15497c06000292f9980009b08b982800982020000142144d4e085a20015327c00c29c0068fac5d1f330001321173050013f81226a7042cf000b8bd66ada02800acb400004f101dd65d602761f03000134412b2c1290cd27080048f0101c1e735a38a087a9c10b1c00279ca6ab32000135044d5073568494db7b049610010658e1aced5263260000a4cc80004cc113541cd5a12536dec1257c0040000028434c359dbb3200013104035c29a4e09636000004de04f5a6714d270ccda046d34add99d8c98000298ea0caee9c12d8d1800028882f5aaee9c33c970abba714e80206aee9c329650d5dd38a7404a08548a729f3b4d0000004f15b414004fc12da0a0026e09d3a9e704a68800004f416800009a8269753ce199cada0a00276096d05001330685d4f4bd33a00ca67cf30934016d050013212ea7cf3194e8b6e0a002b3aa90f538215280056d050013c40000278a97800c4e900041114ba9f3cca76cc367a91ea1d34c1cecc5c94f4bbf802088c00200125a23a69839d0033e7afa64d6c00853e7afaa5b6cc3573494dec0c1c40048f21074d57473a0128cf5bb126801cba9eb7665a007b4ba9eb76a72b4ba1cb1b1ce8f81800099092842d4e085220015317c00c19c0048329a0f9980009e20d9a4a676060ca0024da40daf9980009a2149a803063001ddad203099b535b018ce8040e506d3425008e4a0c25a02a1dca3928319c72b75a50653ca7b794194eb6db652f0018986000b04598a856b83130c00180950ca0c65b6db6d98d199950ca0ca74010d12b10af7060a20027a64a3400868958857b8304f001a4e23212687c06000288aa65050a7319388c8cbe0b68d4005256d02800a480000142116d02800a0c09d3319388c94e8350b681400502060a32611e64a544468f464843cc8738000014916d02800a6834232421e6fa39d55f018000a50d28d5a666912256215c7ee14b0407b192b8cb252a4ca6f86c000518653c0000a308d5a646992256215c7ee1490407c70c9b86721ce86ad2f84cd2244ac42befdc2842d5a666912256215c7ee14210548464dc3390e56d4be13348912b10afbf70a62b6a666912256215c7ee14c416d02800a49b84a0652f0e740042503298f472d806ae8929bd8181c80092ec2503298f408eaa356991a6489588571fb853840869dd1924f296c6ad2f84cd2244ac42befdc292d5a666912256215c7ee14906523ba194bc39dd405067dc24f29504000288b7a9ca914315ee0c0c4004214e09d7025e1ced963509d7025e023ad9b652f0018936000811662a15ae0c49b000560212ae04bc396cdb352f0018932000811662a15ae0c49900043c212ae04bc0474005f04a7d997c03000159d03965f04a7da9d39584c4cf639d81ee56012299ec08e80f0d7c180009282a2853300180f800a97800c48d0004e354af9300012304112538212380054c9700301d0017e1b1cd34000026c2f8180009b0be4c000484104494e0848a0015325c00c06c0074a68e025f00c00056740f6594d1c0ced965357bc29d6601e14536eff8073b0194536ef7bc00474f9300012c4112538211d8005812c70126801eca09638197c1800094824728258e0a7403dce51a6a087a9c108cc00279ca693200013444d5072e2866fa0123340040986b3b53200013913541cb8a19be8048cb0010530d676e800d3e769a0095ce9e704b40a80ee79d3ce19c62e082628809366823cd18c98000292dc105eca2024d9a08f3474d9b024104c597024d9a08f2c5b360e90413165c09366823cb1d0029f01d5c20004e0356d5000fd2015358b424a67ec0fd201d20502b9810874002e80062308002ab81ab6a8007e700a9ac5a12533f607e70080007e700b1aa5a12533f607e700815cc0843600174003117c001b834c55b450011c815358b424a61fb0472072156f5000fca01535eb424a67ec0fca0118c0aaa3c50d000044417c16dd40046e05f05358b424a6dfb046e05f0c00046e05f06354b424a6dfb046e05705000fc6015360b424a67ec0fc6011f0c0004708049878a3400011e15b450011a815358b424a61fb046a0400011a816354b424a61fb046a056f5000fc201535eb424a67ec0fc201000008df00a8f14d00004685f05b7500119817c14d62d0929b7ec119817c3000119817c18d52d0929b7ec119815c14003ef8054d82d09299fb03ef8043e180008dd00ae51e6be180008db008000236c02e800622a8002c5a9a8494c03f60aca9801400acb1aa5a125300fd82b3a13ca3c09c6a968494cfd81f6c02b680a002b8eeaa660033ca0044f2ad2133b6df0c00045a04000116810000fb2011ad13cad5bc2a76dbe180008ac0800022b0201c5151dc8473b6f829ac5a12536fd822902a6b168494c3f608a408224e29f580411ceada280089c0a9ac5a12530fd82270270ac6a968494c3f6089c0adea001f4c02a6bd68494cfd81f4c02170d7c16dd40044a05f05358b424a6dfb044a05f0c00044a05f06354b424a6dfb044a05705000fa2015360b424a67ec0fa2010b8d074003111c00162d4d424a607ec13a15300a004e858d52d092981fb04e86946683e780008cb00ada050014454d62d092980fd8288aac5aa68494c0fd826c2a9814009b0966c0876300055ae8af9e000232402b6814005254d62d092980fd829200001496354b424a603f60a4b16a9a125303f60990aa60500264259b021d84001a6ba2e83e780008e82316a9a125303f609e2a9814009e259b021d7c001c3ee9ad806976a7ba02760ccb67ba0675b7c300011704000117040003e1804ca115a70a9adbe0b6ea0022a0ada28008a82b6a8007c10096d050013212da0a0027c2b62cc3ac6a968494cfd81efc02b6828009e3a0000278a99800ce480114961089db60001ef403a000004d845298de133b6d86cd2533b0338a0048e9e4677854eb6d6d5000f720108a43874d36c1136886112d8000004e4476886133adbe180008e200008e2298be0066f400996d3309935b6f6cd2bd5004511149e8534642396db7cf00011914a9e853464239d84145bd4003d68054d7ad09299fb03d68045605b86800022f80a42920ab828007ab0081571a00008ba02000048e04000090e02a60280121c05705000f520105cd000004528044aa600a00514128a36aaa0100053155005002860968c0873b00055c185a0100051155005002820968c08739000793063680400149550050029c25a3021cdc001e4418dd02980280142112b60019a9002d195bd5500500298b574494dec0cd38018ee646dd061eb1184e38f588c674066a15a00cd08010351b5b600f836309d009694a6600333a00461568000093c08000005184ac8af30ec9a04000005085a613421133430150092c0c90c054024b0201042d844eb6c0003c580404fc3adb000024702058841e844eb6c0003c380584bd6a801e1c021be1d6d80001295b54003c2804c31e46f089d000046e045c14003c180428b14680a6014009b827140b14d01512aa6050026a0966c087150005599445812a494c01400a48000053154c0a004cc12cd810e26000d33288b027402aa981400988259b021c44001c3a288b065b606c800660c00a26c02a013e1558e8a22c29d4600011581544a09434b445832d282dba8008a40c64f82daf50014c5193e0b6bd40052411b39a5a22c29d032f17cb0659b25eb5400fc404ea5e2f9614eb032f56cb0659aa60500273352f56cb0a75c600011f05866b8a5874d6e505b750011d04c66db6a92112d81a53300197100227b549099d8019ed62de153a2e0a001f180851228d61193e0a5b1a8494defd826c23281229adb152327c14b64d0929bdfb04c8660100264259b021bd400156a624d6d800001492327c14b63509299efd8293193e0a5b268494defd8278cc02004f12cd810de6000d353126eb6c2327c14b64d0929bdfb04d19804009a259b021bc4001c9a6240966cdb1629a62419d72829ac5a12536fd822c2c36d953b0e9aa8058a72112e505358b424a6dfb047160000149038ce29c84ceb6330bc14e4265b6c3646ade0a72153b90a028f14342154c050024f02f0a000caa8014bd6a801e580902f9e048de52410004bc154814009340b649299d81953002e2a3495c17cf0a4d25000013a12410004b41548140092c0ce4a00ca88010000135054e4dc3f78072d800023102b6a80078a02c00009582db000ca7801d562ca39370fde0023b000022f026d94726e1f94240639b600194b0028a39370fd606031d6c4a115400ff8110a0a6e1fbc0045b6cdb6c6c62829b87ef0031d0f9280328a004a13dc3f780726b601a9c13dc3f78008b59838e09ee1fbc00c7066d1c704f70fd606051d1b5349c409359b01b31349c4196d6c091e2693885398000129618d1352558039d0331f59b46819b2c9810d7e000a60feb30934d5b6c003262005021fd6632a10000511d1b574494dec0c97801256c10feb329a1d843f44c1ce831021c5dd994b69c9438bbb329d0602d0368d6c19a47b40c24d6c331d47b40c65b6dadaa001ee0b314cba8f68194eb64bd6a801ea090b1435b260d5400f304cd8b346b25184b95b2c0935b8c9f05b7d4004f1184cae56cb065b00001344d61cf5cad9614e60e58a1dd601ce80cc3a3b65832698c47ba3b65852cd966c0869b00052c23fa7dac0398b9ee0826e001839ee0826e0016b9ee0826e001639ee0826e0015b9ee0826e001539ee0826e0015bd4003e54d7ad09299fb03e5418cf64321a02b98104d4002e80061bc800366940d760a0369b9ad06860a000087202058db34121a1d000c3730004a60280126814b96e0825e00168510c6d9a191a022e8a2a40a0049604b26043478002ac4c31b668a4d0000013e1000013b04a6014009d8254814009240964c0868d00070448436da07286203aa6005002ac2ca000c7f80112822421b6d0046111800056746c0031fa0056d336e812a2ecc276d987ac17a55d98ce00bd2ae352a99f0b619000c7a801349d01b7402a40a004ac12c9810cfe000e9a29a0054ba68aa4d253054024e0eab34dd03159a6b36cb7ea9a027332aa6819d00a9028012e12c9810ce6000e9629a844c00028424a0640031ca00512602a012a152c56c28600014c40ca50031c6005586932cd850c0002888329400c7080162491602763f92c04eb6cc2c41126b6ccca08224dd0000816034a070a8d728000812024820009309b2494cec0c6b801429eb88449adca0002038092080024429c94018d5002a7ae2112d540b8f5c4267660402e3c70f42a76d800022c2000025218ae3df37854eb6151c3a35b61ab924a6f60632c009226288a1326b6d866da98a2284cb6db6d992ca9314450a9d530280116816850b69436300010a812455442801158110a3f36824688b1800084c08000049c15442801148115b247e6d149a014c01400a62d4046da4f934008b45500500288968c0864900055898d50135401400a4968c086470007224c6a819d00a823cc4225b3000000a48a178f31099d6cc023ecde132db6c0d11b8fb37854e80cc236269a6017078f10258c1030f1e20ceb28a885002260aa3146b920001221115c92537b031520044ac519a698188e9718c0969818d3cb8c60cec0b3831e31853a041a8cd1a033109b1812680ccd961309b1832ccdc144c26c614eb000328698a6600312e0040f4c0c2468d85f3d3031934c622297cf4c0ca5b6d8118c97df301873a0407a5a0d038286c07a5a1b50a000011140442790e90c8d014c028013905228849e43a4526c64c0001445514a628a9814009b8259b02184c001554849c86901ca3260000a4800005240000051840000282094c01400a08254c0a004d412cd810c22000d28909390d200474332a605002660aed212721a4008b43332b2a96d212721a4018ecc20cada424e4348051eb66b6e819d6c054c0a004d84b3604303800349dd359b636d60c537404ec0314f71299d6c054c0a004d12cd810c02000d2374d6d99a9668ba0275b6e528aa5854d6d800004e849400002660a1e61d6dbd153573494dec0c3680174929e1089db64e980000ac8e76304f084ced8928e3842674db02cfc3d0896d8c507e1e844eb6151c3a6b6c3573494dec0c3080124f4450896d86d27a00c2f801731f445099d6d94c6f0030ba00547c3a6b6d99d0703a112db631b6dc4703a133a066058a34199964c085e10005b19b4b024d02566659302177c00193b36960cb6d8d6d56096766d2c29db6183128ecb59220e76c0051d968a028e75866cc9ce2a769614b0cd9d1ce2a769614e93e943414c050024e09c51f4a34958672b033dfa09354c028013c58629805002742a2bb3dfa194d161e8000026c2295d9efd14edb36d91a5125169773240cb91d618516a516977d0196a26b0d80000268839a945a5df4065b8b0cc9848d4a2d2efa032dc7512502a012c40128b4bb38a865a89ad81a224a2d2ece2a196e2d865244945a5d9c5432dc75864a116976b110cb311ac3000012c452e8b4bb588865a89acc2408004915325c00c158014b3ae8b4bb588865b8b30720400252a64b8018290034675d16976b110cb71d61845a5dcd74432d4469986368b4bb9ae8865b89a6630ada2d2ee6ba219722d9b061452c0b56c61c0832ec74014f80e90b00028180d0029f01d21200046068e0ab694004088054d62d09298fd8204402440a0573020228005530941a000101405cf5b7a00203c02e7a9ac5a12537fb0407805cfc00080f00b9ec6a968494dfec101e01057b020218004b55e16868000403015b4a00203402a6b168494c7ec101a01000080d00b1aa5a12531fb04068040ae604041000c061ae10c8d000080202e7adbd0010160173d4d62d0929bfd8202c02e7e000405805cf6354b424a6ff6080b00815ec0807e0018e830d708a4d8494000288ab29c22e7adbfd001430653845cf5358b424a6fff60a18329c22e7fe00050c194e1173d8d52d0929bffd82860b9eb8f400404805cf5362b424a6ff608090089d2ba1096080e5184e5e0001498ce800029328c26e7adbfd00141065184dcf5358b424a6fff60a08328c26e7fe00050419461373d8d52d0929bffd82820b9eb9f400403805cf5366b424a6ff608070088ba4574212c10023aac24b6a94005386125358b424a653f60a70c24a00014e18498d52d092994fd829c2b914004028054d92d09298fd820140227a57e1ae114a92b68140052854d62d092980fd82942000014a16354b424a603f60a50ae05001006015360b424a63f60803008458af84b04073bab6db9eb9f400400805cf5366b424a6ff608010088e087f096080e5a00001446125b54a0028430929ac5a125329fb050861250000a10c24c6a968494ca7ec14215c8a0021f80a9b25a12531fb043f0115a087f09608011a49b6db142b043f84b04018eb6db9eb8f40043b0173d4d8ad0929bfd821d80885087f096080116db73d73e80087202e7a9b35a12537fb0439011062843f84b04018ec67400014b0596c5170280086e02a6c168494c7ec10dc0485742114a08011466a0000ace8000050855d572280086a020aa715d084528200c698eaaa6005002a8828e053013184e4b6f940051418496d52800a282000014445c8a00218808a4853404c613929ac5a125379fb050c18494d62d092994fd828608b9140042f011490e5809d128b6940042d016db000cf7006956f53116d280085602f5b60019ea00800005185970bad80f199b721318cc274368496d52800a22668ad80000292a2cd3749934a802108086da92b69934a8020f80813694b7494e50442c4d6000014c5aab9eb9f40041b0173d4d9ad0929bfd820d808552d0e204e000014459b9ea6cd68494dfec106404ededc388338e7ae7d00105c05cf5366b424a6ff6082e024c598710675b6c1092c38812cce7adbd00104c04dbd5b9e587106773d336f500411016e7a62dea00822029834a80208808c6d00336c01531bc00cdb0059c5049744839d66c1070933812d9b0461a8499c19d5b4a0020580a9ac5a12531fb040b012c158d52d09298fd820580826f2835cf5b7a0020480b9ea6b168494dfec102405cfc00081202e7b1aa5a12537fb040901042fbda1ab68500127054d62d092983f609382e2ae0500101c054d82d09298fd8203808542fbda361173d6dfa0024a0c22e7a9ac5a12537fec125061173fc000928308b9ec6a968494dffb0494173d71e80080a02e7a9b15a12537fb04050112a397bc126aab68500123054d62d092983f609182000048c16354b424a60fd82460ae0500100c054d82d09298fd820180881ca397bc52a4000052654c0000a4c22e7adbf4004841845cf5358b424a6ffd82420c22e7f800121061173d8d52d0929bff609082e7ae3d00100405cf5362b424a6ff608020227279472f78a761173d6dfa0025c308b9ea6b168494dffb04b861173fc000970c22e7b1aa5a12537fec12e173d71e80087c0b9ea6c568494dfec10f81102128e5de0397ae1173d8d52d0929bff60950b1aa5a125307ec12a173d8d52d0929bfd821d02c6a968494c7ec10e8157553300198e00b2ac14109472ef0023836ab530028015219228214ece5de00c76db6c000cc3004c2504251cbf51018fae1173fc00096200004b173f0002170200010b81000198200b1aa5a125300fd82a8b494109472f532063b01b16a6a125300fd82b2b650427e9cbd4c828c22e7a1b45a92537fec1294366b524a60fd825286c96a494c1fb04a61173d8d52d0929bff6094b1aa5a125307ec1291a8568032f40142940197a0089ef424a6745c0a0021102a6c168494c7ec108812634e7adbd00107815b4a0020f02c456d80065c803e2c9e6b29cf5b7a0020d02b6940041a05800009f0b6c0032dc01000013d05f115baa9801400acb9eb8f40041605cf5362b424a6ff6082c08934bc4ddeb373d4d8ad0929bfd8209026e51d4813b6c32b75d20cf3d71e8008140b9ea6c568494dfec1028114a4a70274000101816c982ca802030251cd35b140400139642c319a0274e7adbd0010f05b6c0032a4014cca6b351b573494dec0ca700491e99b58000014446da4f40194a00ecc7d3309ccd985ac51accc674101f4cc25b7ace7a9b15a12537fb041410a5783e998cedb39ea6c568494dfec10304d5e08ed5994e9286da929a9c00009e24cda54010e16dcac7296b538000134499b4a802142dbb88e2909c00002726127247148ce80002042d8a32969a4c9a54010c5b37e329096db59cf5362b424a6ff6082214b37e32919db339ea6c568494dfec109359bf1fea4a77b8140573023b50018866b41a0a05036af09a090d7c1400008830082833af09a291a000088100d8aa60140099a0268280032140110675e134526c64c0001461659c00023f8093040013905530280132c05b3494cec0c83004fdb04eb84d039464c000142100000a10ece00011f4049820009b82a9814009920349a803204016ab609d709a008ed49b9eb6fd00125c07400004d416c0031fc015549a3ec13ae134031da9373d6dfa0024a809b000c7d00755a3ee03994ec6368018f600a98de0063d802ad1f909a4a75949820009f0aa605002608098be4cc25e8000123c05800009d0b7abd525f26633234075b2aa92c16ecca77173d6df40046f010092584eb29839db00bd497c84d253ad8db66418fc998cb636dba20c7e4cc67632c00013104452851b000c6b00566c64c00014c758cf00004f843573494dec0c6900595f788a8c98000288800005118cf00004e8743693d0063380200001421ac789b0a201000013f04056878809d8cf00004c858287e26b01d691f1013a05237cd62b628e62b33a4bca06ac53670000278806c9aacd4e00004d168129355813d291c5560ce9b0d4ab34d6db611cb4d604b6db628e5a6b027750206acd35b6c0ac5075812db6c146283ac09d6d8299800c470049583694d6d83200188a00a980500278a8fddad6d8d299800c4300400004d114fab413b6d86474fa4cc8ceb6001d974d6c19000c3d00602e73b93428e5b61342b40187600d25ce7726851ceb60000484165360018720098870e06126b600004b8400004c8553600186e0093a38703196c00000a499000c35004f32ba3870329d6db0d5cd2537b030cc013aba39562194b6db0da4f40186200ac5d395221873ad800012c46c0030bc0121ced20c64d9b9eb6fa0022902d800040c80404e8e7690652cd83200185600a052e9cea40c39d53014009683a2871a940002230272aa40a004ac123648a692a500008840800002742a9028012904ac649ad8000101e01d540a72e24809d8052e2dad0cec01cb8baac33ad805d94b2404b63059e52c9033ba85481400950d0714d35cd00004d1092e6929bd8182e0092e218a02580c969f10c5033a042c314049adb6c1a4658628196db6652465862819d614cc0060680200ca359834430369adb604938603096ccc4c320c0613a080c39a1b30a15051b01873468000128815140000124c0484831c093653c0000a22a8000127810000856024b4a0538c906383294f00002920000149000024d0200010a40400002988000051854c01400a30828fc8ba000049604000213809b034f44d6e9000049204d98558674404eb6000048e040002118080c5b6b5b74800024502017612cb413ad800012181018d6b6b6e9000048205a05584d2b04ed81056cd2b0ce80001064059445029ab14d000020b8080000990800009f0a98050027c2072559ad0546b9495604e8e5867ac199400012b810e5d53ac19d000040f01027bb5a6b9c0001210580bc97b6825ce0000970b305192f6d04e8037fada6b37ab05425fd609511637a1b497f586736000014961464bf44c8ceb63678a1bfac32db6db6e9373d4d62d0929bff60914093b450dfd629d01178a347cadd8af4bc53425600002742d800009c82a0af35a000014c54c00a00551540a5057813b0295f86f0676c3314ca0874e19d6d86d0c102b412db6c0a788204095a9d6adb5ed9b4d6636480bb6612db6c366dc4176cc675b60540b9cc24d6666c8e5817398cb6db6ccdca4e58173994e86d052969a1b6e1010a5212c6ccdb6dc410a5233a21d146800010904ca0533a29a000041c100000990a9805002642075ce9ad3655ae55ce813b3324a58757419c95003128054c97003128058aa82794e01ce80363ada6b37ab0545d8d60951163686d5d8d619cd80000525851aec513233adb6d98a8b1ac32db6db7ad5da2a2c6b14ceef11ff340e76f05026f2834e17e16040010b4041501157bc321a00008940800023d02a6050023d030200085602101157bc323400004460400021480d298ad80060f00d8aa611812dde0393400004420400021380800009b0800009882a6014009b0b60018340200002720bd84604b7780114e00011f0749d3000015c6604002642d5cd2537b03058055a52b611812dde00c6900008e822b4020013c49e183b08c096ef00a34800046c11adaba24a6f6060700cf151484604b778051a40002320940200139c7eec23025bbc028e800008b82000107404d80060300f2b08c096f9540226806400300805a866803008056c23025be55018a7000089821ab9a4a6f6067e02dd06d84604b7caa051d0000111046c0033d0147ccda689c00023c21ab9a4a6f606760248ebe66129c00023421b49e8033901d98baf998cec1b2262896f9994e831b400cd4054c6f00335016a4a5a683736d00333017576929096b736d0033101b8bb4948cec6f05da4a4a7481000407011058a1a00b82c51a3941248b34d6c00004e8556c00193808c648b025b60db4494cec0c94050acc648b0675b661aac2324bb3196d986a600a005254578c92ecca75b008c92e352a96c0e25c64971a1473a00010a816cad6cb024d6d811b76b65832db0c78b76b65853a8100041e044122868368ab62451a1cac00004ac170c49a6800004e849580030f0118c31204b400000a62ab200186808c31862419f4288638df2429c10c61af3253adb1831186b4d8cb6c628230d69b19d666d930cab3093599b6dda1956632d868ac44b68655994ec014d6c22ef2ce4147400a6ba0b2685023b038029a3aec9a1408e83708ad86a4a468d9d845d8c4839346adb9bfec22ec624022d000001445b6e6fec22ec624063b1b362429bfd845d8c481474d9f43b08bb189018b6d366973743b08bb189028e6cdb45e8761176312071d5305002160d8a3835cf5a9acfc008482e7adbd0010904838a1a0e7adbd001070400020e0a99800c181a5608c39a341cf5a9acfc008282a60a0041416400302054c050024c2a2dc638126839eb6f40040c1540002060a99800cf04000091089db8c7065cf5a9acfc008082a60a00404100000a4b20019a0a980a004b110cedc63853adb61929db8ed3252db61ba39db8ed3253a011c24a246819000c505c371c24a64d0248568030c19b9db8e12552d019000c1044476c6080a399651db18202811d14cc0065080650681a01036868c1182061235b30863040c64d6db0212c31820652db6d9b11ac504304061ce8f98bd0068046014a66046a08002008d4100064201402ae62d900d06a005a5e002b6a4a6ec0b4bc004ad60469f80028b80d035002d2d0015b52537605a5a00256b0234f4001b81ae7e00041ac016b014da0283601460d460574300020d200b08144200180ca000960c083830005db0d0000450805cf6000450805d0c000833802000046f8044200180c6000960c08381000763632838221d0019460e088740061000c0610005cf180013a1a5f163050225062c61ee0c061000543356a9c2496ff00419d0015aa708a5bfc0106740061000c05f0005cf1800136100001361000013d0400004e101531092980bb04f410225062c61ee0c05f000436b9e0c000acc500011360102988494c01760aa2ac945859200022640208c94c424a630bb05663230000565cd6d79ba05de6cdbaf2d813a4200180aa00098ab82a988494c05d826608112831630f70602a80022294d2a8a00022440205310929805d828424afb14aa4a4800088f0082325310929985d8298c64c00014c5ed6515ba22800088d00814c424a601760a22ad1e8ad490001116010464a62125330bb05263260000a4d247828274a82d58ad524c07d0c5428274c0bcaa1412c601316e550a19d0e78c0009940942801329a1574c60004c60694077265525cf0c000a4ba630002610200001461028e4cba1d3180013f04940f844daa621b552b610984ed8385ac81d319d8cb62140740279022d6c0a98ce800008b1008d794db136b9e0c000aceba6300026a0858db0984ed800023780980a4f86d84c674d950e0981d3096c000014973c3000292281303a613a0c293e8b3632d80cc9f459b29d36cd8d5932610184b6cd8e3260000a4c65e4c20319d0d81249703196d992c24925c0ca74000044d80408b6298a5341a800009c82caf09d15ad00000288800009b820000142111ce0a09cc23148450ce86544e56c84b0c0db1ce56c8ce80b6214074026a089c7d289613a39c7d299d60442936d35b004a52d84b5500965296c6760c025ed4d2d94edb00004450130384ad84d2d94e80208369a181aca020c25b6c00011f81601cb7940418ce873c60004ca04a14225062c61ee0cffe001057ee9a1574c60004c604228525649a1a62c61fee104ec005d910afa254973c3000292e98c00098408000029c214959268698b187fb84139001a6442be89d0e98c0009f82a50a4ac93434c58c3fdc209b800e3d10afa65a6c15d582d3d10afaa76d9a988494c01760aca988494c01760aa2a31dbe2057a39db050b4f880f2f473b0d0d3e2056e51cec034f5805adca047439e180014c7574c60004cc161d10afa65a1d40c000a2208ed479404f503000292d8c0e63ca06755000044a0425022c51e5012a4c64c00014900004460400000a620518a3ca0274000110810031474d10329200023e0b30938a3a68829d018a3f6a4329ad1fb5219d00979582294d00a621253017609e2a621253017609d0a8a5456b400004d10000136114ca0a09e94ca56c8ce804106d34c0889404184b60504a020c275b0146fe5d3402a291f4a2584e8691f4a674021292bce532c0a4a4af394ceba1800108e017c28840033e18004b0604170800388bee86c8b62822f838217d0012917dd1b2800024e0c840009482004c08244f4c9b2800024a0c84000938200cba7041227aa53a600002b3a000048c103e307042ee002a621253005d82b8eaea51c10910e8e74029412821221d023080067b70008db050025046ebc03d0634a38352e21d023a006a78706ab443a39680000144674e0d56887408cb136db373850355921ce811d04383559e04e811593021670017c60e0859c00517c1c10b380095cc0859c005b02c1dfcb5ff94f3c60004cb80419a97c61dc163680095af8c3382c6d00111fda5d4b234028a5b8d00000048c153109298176091836a8a6800cb11d535a21000cf420018be0e08574004aea0507e35404eaaa621253005d82b2006a31aa06700d8a2fc73992653b3301ebf1ae3d33a0360588d53f097ac0118d53f19d81b0b88c6a80bd53a14e8a34062373a69ba986155dddd0258000051101ec25eeeee8332f75585d0a758db6c0a03bbbba0cb1b6db003c77777429d73d800117405d05743000202402420019e14002583020a8c001a3af78243571838213f001840033c18005cf3000246098ab0b15c1c109f8008112831570f706783000a80ebde091ab54a114b7f80205f800c20019e04002e7980012104000090820000492058a9412df600817e002a62125302ec124810225062ae1ee0cf02001188ebde193455d16000457010a62125300bb0508495d23c475ef14a92e786000525d16000455010a62125300bb053100000a63491e23af78a74745800114c041068fcf7780e5364347e7bbc008e81062967bbc072d004be4314b3dd601863c790c52cf7580628ea1000cee2001914a62125302ec12904089418ab87b833b880040ebd2286468e8b000223808531092980bb04f8795f311d7a45149a253a2c00088a0214c424a602ec13a1000013a197447ba450396aa527100014c404acb284c27002872ca1319a4e2000292165063098ce86ce408004a864c424a605d825421f09362612c660a4c88e434c55c3fdc2050800a9c9362633a081c4da69812ae871309698169743898ced980ac707a1c0e58e7473cc0009683a2804528d195d23000256088a03ac529a00000990b9e30002642e918001290400004f840ad515ad2a384ba82827412a642286766e8b000227020739752b64674748c0009083a8145a2b4d00001344c634960a096c601334960a19d36c30054569acdba2c0008e82152b7c50504b0cc670d9be282867581bf6ae1432dba460004a4064ccd2e1433ad830635b29401609a6b67a800004d8423141012d00000a2200a63141033b61805318a8af14eb6c607118b88f0cb66c6636e7862bc05e073ad863242ce32126b618d622ce3232db66cc084a19b518e2c59828ec8a16e83820e50011e1b1400045c100845a28d316280008a8201168a6ca7800014455420019c8c0024ab741c106f800d2b9707041be00205096b4d4a7800014900000a4a1000ce4200100000a62b5520e4b7f80202f8008000051858aa412df60080be002a62125300bb051840112d6813a8400338f800553152825bec01017400401ba76812b54a144b7f80202d800b502000292c0554774ed0675b330f258b42096cc63d2e58b4219d6c000b322612db306044b32263336c9d187705f5c00bdb27461dc17d7002c6c9d187705f5c00adb27461dc17d7002d93a306e0beb8014b64e8c3b82fae0050d93a30ee0beb8013364e8c3b82fae004ad93a30ee0beb8011ecd4928142650a433ad13403de50d003eff7b46819437fbda6b6000026430800670b00096e83820c70015405025fde096c00004f1840033848004b5520e4b7f80202380080000524a62125300bb052401125fde19d6c00097ed93196d98c0ab149f6c39639d633007df7824d6336c37d4fbef0cb6d99b187ba9f7de29835ce08bd10005ed73822f44001635ce08bd100056d73822f44001535ce08bd100052d73822f44001435ce08bd10005d000cdfa0016b8c117a200095cc0821b00069e2aa19d63909ce20d3c14000cdf6001010c542e5c19bec002e1d541a000103405cfc00081a0200066f900080862a172e0cdf2001028e3826aa434941c538580894e708547234a62125302ec12c6115310929b176096214c424a605d824a094c424a605d82450252d3a2539c21506268000092308e000124400000918200004860465a744a73842a1454c424a605d825308a988494d8bb04a42988494c0bb048412988494c0bb04820663669d129ce10a851d078a0b129ce10a8111a02988494c0bb04a84a62125302ec12d04a1a1162539c2150a2680a62125302ec12612988494c0bb04ac110fe4a25a05484350fe4a67fcd87f2553a10d06efe4aa76041163efc051ce801dcba344a0800c3b289340000278c22c00027880061d944b40843418765333f3430ecaa7400eca3b299358c1d1d9476532c6c291d9476533b6281038d00002520c2380004a4100cb14d21130000a30b280962a1118000567550ed1659bae7830002b231628b013088c0002b3a31228b013b36c0398248a2c0ceaa6c251191429aa49b253c0000a6223550a1409d66c12f142812cd824b78a1419d020bf8a04b303aaa17fcd114e80148a34003aa4d346c421d526b5b1193b4813b6db6db1bc9a2ddeed14e80019ab40020218a85cb8335680047bcba0df1510531505bd2dfe0087a400818a811e9698a85ffb843d20058f14362400089e02a280a87c79a362400089a02000048c12988494c0bb048c10495f3c09340000464156940538e57cf06517040000292000014612988494c02ec1461051c72be7833a33038e57c1342968008618af85a01cedb6d9a503f8c57c2d0011db1b01fc62be1480c0c740000468581c72be29214b66c0651862be548073a041593c091a00004716014e51593c193400008a2c6070ca2b27852d98000235020168a08a2e5e01cecc28e1404b0d0000462040000894082c54b451a2988494c05d82742a50242b4d35b00001361315d662786d025b531092980bb04c84ca62125300bb0524a62125300bb05119966786d0668a62125340bb053854c424a601760a70b6309e1a40c65adb531092980bb04d1038cf08e2532db531092980bb04e4c0bb3c238954eb636a330ce28126b66d8698fc338a0cb6db6d9b6cb9bf0ce2853ad8cc33d26c64d366201f8511b196db6c11617e1446ca74016d7ed1a3015cb6bf093466073cb6bf196db19a50a38a6bfc6fc5ab14068edb1828e29aff1bf16b5aa03c744f7856f1acb542886802ebde15bc6b2d50e234004caebde15bc6b2d51226800dc535fe37e7658a02c5b03d2851c535fe37e7658a03476028e29aff1bf3b35aa03c74028adef2d51c86980ada8adef2d502234cc0ce6a2b7bcb54189a559b6da6c639a8adef2d50a294f0000292cdb6d2870c73515bde5aa1c74cc0c6284d456f796a87166db16386289a78dff96280b181f0302c20002f3e0605840005c7c0c0b08000b0f818161000159f0302c20002a3e060584000527c0c0b08000a0f818161000129f01c99600049a26a19d6313a4e20d0053e03932400095ea01ad80066490008f8143dafd01ad41415cc081650005b11ed79206bdae7040020020000fcc0415cc08163000623daf241a3dae7047fc00d8a182815ac08ff801533c8f6bd90d1ed73823fa004000119040001104054c424a60bb0464102b5811fd002dd3c8f6be91a00a621253017609d0d2c185d791d87b93401f053109298cbb04d85f0300013617c382ebc8ec3c22d014c424a602ec132100001321338e0baf23b0f18e802b1a71c16c2f23b0f28d08a705b0bc8ec3ce34eac42d85e4761e71d003e05d7bf1d87844d150d20baf7e3b0f18a92018c905d7bf1d879475b004a905b0bdf8ec3ca2d80a10d32c1ee7dc1c04035608fd44754023a00f0d0032e3408a05cd000013e11ab297915421d5837e4da621b4c2513a183c5d1b6b6141746dba02d885074023208be32d6c000078a02177c3213aca01f148a680000990be0600026420251526b6366aab12a2a409d9b632a2ccdb253b16c4283a011a112a20c4a674363704a549a6956c670d34812a48d8da9e1a6906746cdb71e1a593c196db6dab61a593c29d015ac08de8014059b43401700b368d051420166d3653c0000a22a812d2b00601cc2529a988494d82ec1495310929805d82920a62125300bb05315310929805d828c2a2b8601cc6741aa18a20398cb36db6a0be2880e653ad98790c0378632d9b1421806f0c675b361443009a94cb4361804d4aa76c074d8c73ece662831d6501f2d67f673293400004c85f0300013210214d67eccc1cb66daab0145359fb33008ecd8e2514d67ecbc3031d9b628945359fb2d0a0c746610415b3f6660e4d2a660be15b3f666011525b0457c2b67eccc063a66db6e3fc2b5c3f6660316b6db4d7c2b5c3f666051cdb6dc15be15ae1fb33038eadae70463c0085730203c4001f034a28c30696d73823160054c424a61760818200008182056b023160060828a1a4a5b5ce08c4801531092985d8202080002020815ac08c480141451b253109299176096328a988494d8bb04b114c424a617608708a31c29a6b64a2a62125362ec124528e000124551424a61760850c4100214225211c2812d9253109299176094a480004a552424a61760830c810020c2236f8470a0ce82208010211081429a3582208010c442428a049ad8000208b04648514196c2a08494c2ec109802004244bc64851429d01312834015d962d0d6614457d962323581a95322becb12935b1836ec964bfc91072db36d8dbfb4964bfc91008eb0592fd66a20e4d6c0332592fd66b654316c30a64b25facd6ca863a4356e08b380102b5811670025b01a4356e08b2801015ac08b2801b0364598501560d00008382e7e00042204e7a988494daec10881023c3400020a0800041e04a6212530bb041e040b1a00010305cfc00083409cf5310929b5d820d02053c53633a0000a2309ca2e7fe00051155cf5310929b5d820b02a6212530bb04160425a5804b3cd466a62125350bb052613945cf5310929bf5d8292a62125300bb052653845cf5310929bf5d8292e7e00041204000209025310929805d829894c424a601760a3094b729e0275b6c39f36212536bb040e042d96994096dc5f80010611cf8b10929b5d8205023b65a650675b6e7e000406040002030220652c0612db6e7e000402040002010228652c0613adb73f00021e0800043c108196912896db73f00021a0800043410a19691289db14a6212530bb042c105bca0d73f00021209cf5310929b5d8212082de50d6701000838306212530bb041c1e516de51acdcf8e800414173e2c424a6d760828308b9fe0004a861173d4c424a6f5d8254293c7bda6aace0200103060c424a617608182000049854c424a605d824c252c6bc12a4000052654c0000a4b373e3a0010105cf8b10929b5d82020c22e7f8001221845cf5310929bd760910a68946bc13acdb6c818e35e196db6d9a512831c6bc53b6db102504618581873a8080040861bbda35b73f0002188c6551b7824d6c6e7c74002088326d51b7865b6e7e00042467325951b7867403b9e506a8a0183e9e090d000044c10207d3c1235be50193f07d3c326b6000027424a04aff07d3c52a63088c0002b3a15252ce81c8506598edb6306452c2ae0e42832d476d810052cff41eb65065b8eb6c06ef6fa0721419662db028dedf40e42832cc672c00046632c000466480008cbe580008c817a0b61c85065989ac194e87214197c86b06caba1c85065888d0d4385574390a0cb51346c13fce155d0e42832dc5b3147f385574390a0cb71d6cd83070aae87ad94196e26b66cc0e3855743d6ca0cb916f59b6da928e388a343a2ca065d8ecd9906e28e228d0e8b2819763a014f80e3cb00028300d0053e038f240008c06ca0adc0a9a02815ac0882801538a50340003e3016bb0003da805aec000f4b005ae5310929bbb03da80415cc08818012c8a50680007c2020001ecc020001e9200a988494c5d81ecc02056b0220200582385048680007be02d760007b100b5d8001e8e00b5ca62125377607b100815cc087f8016d823850c8d84a80004f875e5485c85790007af00bd88494c5d81ebc0214db0470a19360f947c0004e85f1500013a100001345f15000133817c540004ee05f1531092994bb04ce0624001eb403162125317607ad0084a49b0470a29425400026c20000272000026c2000026502000027502a621253017609940bc8003d5805ec424a62ec0f5601133ccd8238514ebe2a00026424b193e0d77e00098c0c64f835df80027303193e0d72988494dfdd826302d7438003d4805ae8310929bbb03d48044a06d82385149b07ca3e000278c254000278c60f935df80026103183e4d77e0009c40c60f935ca6212537f7609840b5d2e000f4e016ba4c424a6eec0f4e0110c707b09c281cb5f15000134400004d18c9f06bbf0004fc18c9f06bbf0004de06327c1ae5310929bfbb04fc16ba1c001e9402d74188494ddd81e9402112383d84e1401184a80004e400004e400004f41000013681531092980bb04f41790007a300bd88494c5d81e8c021a430c3d84e14031d256f8a80009ac0b6c4aba385049a0000278800009c82000026902a621253017609c82f2000f3e017b109298bb03cf804334e8e1432d00001345be2a00026702db12134e8e145309ca3e000272db6db4a84325d385039d656db621478a6aa00002642df15000130816d89ac79aa4000052690000278b6db62e8eb1e04e800009a26db620348f025b6d8728348f0675b6d871479a6b6db0e1147812d6db6d9ce98451e0cedb6da12b7c51e0ceb6f8a80009882890007870083ec3d6d35bd5f1500013e1448003c28042920d582509140002b2000014474f2000f06017b109298bb03c180472920d58676d836512927e3ac53ad51ae5310929bbb03ff0136e006b5b5800005250928000524d72988494ddd81fe809b74035adbac6b94c424a6eec0fec04db18b6ac12db6d9898be2dab0cec25400027a0f2e8af2000fdc05ec424a62ec0fdc04a2e969b09280005115400004e84940a62855209424a00014900000a4800009b0800005315310929805d8298828c50aa413a00002642aa988494c02ec14440c3022a90cb6d805ba43022a914eb6e680002688cd7450bfd2196db6d98fd68a17fa453a064a51a4a6b02988494c05d8278b3102d2d6060000268e8a412904e035002064a2740ca0da6b00500928309602801250613adb03dbf2d20935b6cdb0da97c7b2af10045b6d3621124be3d95788063b6da2491723d957880a3a982e902a988494c5d81e98081e06b5d8001e880b5d8001f9c02d72988494ddd81e88081e0df15a15e4001e780bd88494c5d81e780853c35f06bbc0011d05f06bbc00115817c1ae5310929beec11d05ae8700079a02d74188494ddd81e68088cc6b280002360800022902a62125305d82360bc8003cb017b109298bb03cb010e98a6ce00004c8633c00013217c1aef00046417c1aef00044e05f06b94c424a6fbb046416ba1c001e480b5d06212537760792021a1a66b6dbe0d72988494df7608b82a62125305d822e0b5ca621253776078e02a621253176078e03aab04f0a60276db6bb0003c5010000f1404899e13c0633b6db6bb0003c3010000f0c04529e1b44a675be0d7780023e0b6c30344d35b6db6a92b0460a2025b6db6a62125300bb05254c424a601760a62a4cc60a20675b6db226304d018cb6db6c3b182680ca75b6db629460d62532db6cd0ec60d62553b6db63a306e098a39d3c8003e205ec424a62ec0f8811eb286836e0359469b602cb7ada6b2a1b6316d5825b6c00001496ba1c001e9020c4be2dab0ceb0d8c413358658db0ce2099ac53af2000f1817b109298bb03c605692868c535d0e000f0816ba0c424a6eec0f08111b4946b28000090826ba1c001fe0b5d062125377607f82169d2d35b1ae5310929bbb03f41354a23a54825b635d8001f6094c424a601760a4b31663a548675b35ca62125377607c8203f0ec23bee21838b6cdaec000f704140407e1d8477dc43091d6db02b087e1d8477dd40e26b6db0335011f0d84dd6500162db366ca1435011f0d84dd65001a3ad7438003f85ae8310929bbb03f8507e11dc23beea0711ad8f5281f847708efba81c4d6d8a621253017609a2cc6ec0f84dc26eb2800b16db6db36d1757607c26e137594780f1d03f08ee11df710c244d6d814bb03e13709bac20c0345b61417607c26e13758418068eb5d8001e5c02036606cc281e0d00008440b5d8001e4c0203c35b01931ad8c281335f128000a50800009840d2b8b6296d00000149055d5e0a85a382546f4a6c406df88a0002b2d00000286085e65dd80b404944eb6c397558d656d80000052874000028884ad6ddb660d25270613a00940565d6d812829289d0028365501b2eb61aec000fcc04992b6db348be465bb00771860f4795d9071d6c074183d186e880226b6c0870c1e8c37440317adaa66521470c1e8c3744051db021431860f461ba2038e0c65372307a30dd101c75b0a0bf069c28000219020f0d00001128108ba29c6b600004b8494648a69b00000278800012904a12c935b0000026880001270744329202760dca19631299d6c5b10a3a00f54045e32d35b6d9934378c84b6d8d96b0de3233ac100d946b60158db4d6d86ab73a3ac6c25b61ca780001496e4f58eb1b19d6c518738d8cb6c364b58c39c6ca75b00328d3610c0da69b606a70c0612db0cb19c3018ce8312d250d067022a9048d6dab30822a90c9adb19b26dc208aa452db199b9b6104a24073adb60c4208a34d949adb60b841f94349b0316f5b6cc9055c20fca1a4d828ec33812ae30a1a4d808ed8a58358d73fc00212090914358d73fc0020e0800041c1e5448a3400000254251f8934d000000930ea21fc9025b6f64020048848a587f2419a5843ec90a7431a787f8c94cb6d845bc3fc64aa7400a06d1ad9b0d7a281849ad9b359fa2818cb6cd8a4a9ba182061ce83c6ca0d606936d0d6d825fa4d8c8d6ccd928497e936526b666724127e91b0e5bd6db66e9149049fa46c0476d9c5146093f48d818ef60a15ac08b90066c1cc240d02f09e7b0cc1c83448283f84f3d8660110d84700009683a280007ea0370a052f84f3d8660111b08e00012b04000095820001f980800012a815310929817609540817df09e7b0cc0626c2260001445584b000094824b4aa62125300bb05086408004a6064c424a605d8253022706fbe13cf619814529c23e00014994f000029309e0001270653c0000a6329e00005186535310929b05d8298cc10009440cd88494c0bb04a2044ab437df09e7b0cc0e3ae13c00024a0b6c11bf1fdf09e7b0cc0e2e12c0002460b00000a62e4080049a064c424a605d824d0223df1fdf09e7b0cc123a6d29e000051198200125810554f2cd6d29e0000525cc10009240852a7966eaadc2780004a84940aaa649aa4b709e000126100000a62a62125300bb0531052a9926eb709e0001221041e92404b6c0364e3d24819d36207292025b6096872920675b021a28da5662b6c460d14dd400004d85800009882db1368d35b00000a23ad820e5b46813b60529e74d0675b6c29471a04ba400009c99b0f90ca38d0675eadb1c51a69a6d8154e28d025b6c14538a3409d36c0a6ec69a69b6c0efecd025b6d9b2896fecd0675b014f28d6d98324f29adb25308ad3dadb6db556096b0f04d116c196b0b0633496c0cb594a533adb60577f63c12db661477f63c13a077a4a1ae281822a9048d25e56c0e61ba08aa4526800009e319600009d0b60744b4cd4d100001361d6c1373699b088c0002a3033a423b0000a8c0800012e10000f2816c092ad374d8181a669a6c0e3053012db6c21cf1829819d8470000962068d79a69814e58ef025b0524b1de04ef280763451ad9821238d34d7ab60528e340968000122100000a22013b28e3419db3027418c71a14eb3029677cd065b6c66d949451df687c73a0d08d346b02b961340935b6052cb09a0cb6c1361a57c13429d0544a06d42815021ae88641a00010981531092985d8213020810d744321a22ac5404002110306212530bb042204460fc11de20723611c00025c2847000094828880041e062c424a6176083c0883083f0477880226aa00004a84000049c14040020d0306212530bb041a0422820fc11de2018a9308e0001261423800049414440020b0316212530bb041604218a083f0477880a3ad98d92286f823bc40116cc6f68ce286f823bc4031d06765637c11de2028ecc6e09d958df0477880e3a02085d08ef100446a11c00024420251c2681269f28700012c409b96384d065a8470000922029e58e1342982514304d00e77960200107060c424a6176083829387346800012a100ea39c7024d000024c3a8052c738e0cb7280002442d36452cb1ce3853b228a4e4e38073a00be58c19470a5b06c892286094700e7410338e048d6d8c5a30671c1935b636a58c19c70a5b6cdb28514304e38073a0b5941acdb29aca1acdb639d6d1adb18c8c3cd60935b631b37c3cd6196d04b7c3cd629db6d9eb720a782c9e6c39db335129e2aa79b0e740a7c070dd800119822f400d00106f045d200d014f80e1b70002169085e08b1100d036b4842f0459880d2daa001fb80ea0bb8282431dad210bc11722069c2960ab6940043101c4140003f30114a4d222b5c88f8217a20d000081408000409015b4a0021780800042f015391002048080007e20225949a4456b911f042c210d042000203030400080e0362a364b293488ad7223e0858c2341180008040c500020280c2380004a41434925949a4456b911f042ca135504200021e0c100020180800012704b2c23fb58a54904600021a0c500020080c238000494128c5047e96039d15032aecb4fb5865495b40a00292000000a10d9e5a7dac53a0129c23e00014c5ba5163f6b14b4094e11f0000a239228a374b01cc48fd28dd2c008e82caba3ed62968155d38abc7a580e76c14e3f6f1e9600479d95de3feac018e8147ad1ac323408c0004318a000416044b08f5a358a4d023000104628001048152823ad1580e5a9450475a2b0023a5b4a0020580960a0000f3404583401ae1a026340515288a68152da050014454ae09689aa702200524a5b5c0d8014929c08801461536654404e80a94e04400a10adcaf9884a920432be6233adb18000436040e128a3388cb6c6cc246e51467129d0012d62512d169996b12999997f56954e8034a7f5a68049d37a09696d01400564ab84b3a6f433b618124b3a62d894d1df1bd1da41428e96d280081c09c280007a408b06807868034c68122a5314d0a99458474cd524000014215b40a0028425023a66e86ab6814005310475a704a53600005674023998eb4e19c66299ecc69819d0a811c26212c000005245a66384c46743151475b5c465b6305d8e3adae253adb6063a40eb894b6d807c6480d51073a00d6afd69a016755e825a2c4b3aaf4332cea8b625350af5b1c11f80b96c7047e02a5b1c11f8080007ca16c7047e02b61823f013d4eb3d58e4272883d2c7043ca8002e4b1c10f2a000a5ac7047a0295b1c11e80a92c7043ca800284b1c10f2a000a586087950004ac6045df000b9de5ab1c84e3103402dcd02d034885031d53408c834714d0a1483b3d5a04390d00001150400008ac0a9c44008a8210fa1d9ead020623453822004c8400020b0200008a409287a3e8767ab408289a0153088013c44e0ba3e8767ab40838b55308801344d505d1f43b3d5a042466507ad1e86cead0100b1d001d1f43b3d560420e268a800011210f1fe8fa1d9eab021091525f018000a4800011c4507c2edc7861ce8000045103e16c371e1808b18108d7c2d86e3c3031d00bb6f3090d000020e0a942ef6de632340900801261135f77b6f329342a000012211e22ff76dcc1ca92f80c000524000025894117fbb6e60e740045fe96adcc022c02b17fa5ab73018e801dedbbc3291a603e77bb6de187269b024ddeedb786022d9807c2a6ef7bddbc30518ad8e082c060b63820b017ad8e082c05cb63820b0152d8e082c052b63820b0142d8e082c056c304160255b1c10580916c70416030a19d25285219935886804f068063c50d84700009382e2a6140a27c79a3611c00024a080001250400004a2045384400944082dbe781269089800051154538440093c092a95c236df3c19422a71a2005254e04400a48000049a054e04400a62538110028c2a30c6dbe7853adb6c6da7236df2450a5b6d8db4ac436fe928073a000001238112636df2c0ca522811431b6f960653a00236dfa4954b410010dbfa4051cc36c3d480a0475a294e110025a082f8a481236941210002560918dbe2920c9ba800009b082420004a4125edbe29214a643a0114f6fe548073b6c0a5bd99c90a74362949044832dd200004e4c33e432920890a7406382240935bd4c09ce38224196c0000288986b9e71c11214e319890edace10200e11d0325d1c11214b7ac107392e922429a727a704100708eb60589e51ad8650779ed34844c000288aa008f71e096db850c00029201ad31ee3c33acc047ef27865b600b63f793c53a6c01b8b061268009f7160c65b6013299f7160ca74533021c640012b16a74001a004561000a04d2e9640034299810e2a000a094e16ad211001a00455d000a4100291c425385ab494400d8cc0148f400a45379310ab8edc96200d0006462002429401918800800311d80057e4de4c42ae3b7278806b1b8003b4e0074e01400188e4002089418ac5fb8311c8004670053ff26f2621571db902101a31d8003b4a006cc0511865ff26f2621571db90a103463b000768c0080007d88028505007d8802615065ff26f2621571db912106821405008be803d40afa0294cc0870700041a0d0247713e4c86f34c40d086be0c00049605614c6860012ac06b05088814022f600c404011e6012c5810e0a000a7914d068123b89f264379a6208846be0c000492040000924098d0c0025480800012a40491488814022f200c404011e2012c5810e06000bd0229a0d0247713e4c86f34c41309af80c00051155f26000247024ac6818005085920c002538084e5008026e0a8b3761408a6834091dc4f9321bcd31054294df0d8000a4ca780001497cd80009140ca7800014c6536370c00298b2618004a50109802009a8329e000050c19427f26e9f360002430329e000051194d8dc3000a22c98600128c042600802660a109e89af930001208100000a4b1a060014904e500802620800005385e99d1013a7c06000298eaf9b00012f05930c0024f808253c0000a50b215cd35f018000a2200001445f3600025a0eb26180049d0104a7800014618a6b3404ca6f831bb60014994d8dc3000a49920c0024d808000002842f49309a06740000932020db620032150014cc39cd012d32418004970109ca01004f13b61ce6819f9b0001250401db0e114d05348c80a8116300508c82a03e54017c641501f2a009b192a0320f0016464a80c83c00477aecd692be4c00048411920c0024880872bfa314d000013c5f0300013c5f2600025c2324180048f010000013a17ae8cd69320001344028f2ae8c099900009c807941551833af93000122101af5e8cd34f8300012c4034f7c604a6867be3066719015022a600c2320a80f85005f1905407c28021cba334d31a1800481010414d1488814022a200c40401192012c5810db6000f5e28dd44500abc53670000268cc80004f84009e2af35380001399900009d0801ed157813a00c8579a682a08d4c37812a490a00500a48a6a61bc09d030aa7b30de0cb0cdb10613d986f0a74029f1e69a2ac90600126810900401221328e7cf025496340c00292c906001258109004012c5691cf9e0ce8c906001248109004012456975f3c1948e041b620031e300121d34baf9e14ea8a0171b24000246080475114da592000121040329a26a74c00005674000097085751165a51013a42800a01592ca1ca8819d0a50063ae0021825a4b0a0cc2800a0159d4969341833b06000c74c00430cb49a0410a74009a50d1012a69434404e80a3c51a06d0a50063960022550863cd340d80031c90012140140278a12618f025b4294018e3800e800004d114a618f0670db6d3294c34656a740d80c680449a06cc2986340265b6a54c31a0133a1305031458c091a00000922034a30ad4006376002436c5163064d0000048f010000136100001308142802804d85a800c6e400472b628b18529d30000159d5448200091a03a8218a2b6528c01ceda4ad94a30008d2b69d94a30008c8200090e0218a287729460011d0000048501715a800c6bc004db145c58949bad2890400120c04450462b652c4441ca8880000518448200090202000014e168678ad94b111008ec027150f3296222011d006495b2962220116c68529256ca588880c76191492b65b888047400adc60378cb600fef6ca3a0bc1ce80b4aa0378cb6027d92a0378ce8214014026a0a8ad400633200279aab289040012681e5046e22a920000142112080024b02000014a121400a014a10cbf89ba00c2789adb409f949c404f2d9271033a0053754d4f5edaa02746c00004d1214a00c6240043c298e6b6c00004e4852803187001140531cdde512080025609450acb4a6800009d08904001290494000026608d34b5aa626c0006302003aaa14a68b4265347f699d8d8a534128cce8d90a50062f6002066c9684b60162c086570006239b25a33a00a9cb5a6b007d9672d096c029659cb4274c00062e20021e4a96b4d1b012754b4259b00018b68008996ca9684ebe0c0004ac1b14111028045f806202008dc0962c086490007055ed1a10a00a01361328c95416f1934a8226014026423f364aa0b794a92f80c00052411300a013c4d16d3502bc1ce811300a01344c5da6a057839606cf2b17657cf01ce92be4c0004b8403eca096849a0000278be06000278be4c0004a840596504b465f00c00056740003f0804000c56c0044a9659412d29fbe01188a28a399341cebe4c0004b1361418c12d193586c000c554005b229418c12d296c000094b0db21d4a08c106839de502636480004a84023688a6eb2400024c20154d1353a600002b3a000048843700800fa201264b4a20276da4a1ca8819d036c9928688096629650d1013a3320f146818990c79a686a649c31e04b6000014440d20cb3863c19db00cb38684b54e8331ce6ea7832d81b16e73753c29d1143c29a0af0800f760122e79ba1a00008f087c3000116817c3000112c05f042b0a011681804007b9009326fa71a646800023420000115810000449014280a011581784007b7009694df4e3549a00008b087c3000114817c3000111c05f042b0a011481804007b5009424a7f0e1a72f8215850089c0a14050089c0a141401ecc02c680c002b3a85280312d0016aa03824a7f0e1a08fc300011281000044a040003d8804001895800b50a00280551691c1253f9f38d0c76dbe1800088202000088202003824a7f3e975a28c3e1151c2805041445440a014104d321501893800b0c8540624e002070494fe1c2c218e87429e1001eac02aca71a24341f0c0004760500800f520154c56538d52347c300011c810000472058d060013a1a5023c534a804ac96479a8c9f078000a4c64f831af60014902327c1e000298d2d91e6e801b7d6cf02583e780008c409b260c0026882edfd6cf067e910a80f3a017ce21501e7402f9442a03ce804d7c550188b800b1f1540622e002f5442a03ce8062040088828e712712d1f042b0a011e14280a011e14282803cd80442940188a80089540b94d1f0c000468400011a10000f3201000188980090a00a013c5033c5daf821585008b0a1405008b0a141401e5c02214a00c44400740000268852785c27600ba93c57599d1f042b0a011c50a028047102ac1d341ea34d185408a205078540897cd0ac28046428e7854089d03c2003c6806e72868201001e2c0245ce51a0a58040078900ae729a000004d850a0a00f0e01550a50062020021807b3b53214282803c28040000292c6818005250a50061fe0022803d9dba000004f1214a00c3f400403ce6d0978100e879941501e0402553ce6d19db000a9e729b253a2141401fe80b1a0c0026424a00ce769a00007f603193e0c6a15ed40278c64f8215e1402788194cce0968db260c0026888da653338670cc4da34ca66714e980007ea0202ca25424d36300a4ca25465b1811d26512a53a0804007de027dca50da502024a5048d000024c20804007d60280be092945269a804d183f0a4280e5444345a610c11e14cc90435d4f00e692c0002533960001299200012984b00009480c30f420b40396a8a03263400009182c6860012304099b29e00005115418d03000a1092a14a00c35c0054aa1e454a685602805250a00500a4831a8501a80531428014029880030d500121400a014614127e4dd06d9b996b0cd6340c002920000149429401868800b02fa860275b0000619e0026da718ab5b6c6860012c433100186680092f185427406990a80c32c0058642a030cb0010dc83ad830006192002604f70044e9b1158a3472b36925629a4a000004e859b286acd6c1adb554250d5813b036da0ca1bd5a33b018943520133a6628dfac0965008004e5b6ce3278dfac19d19b5d5ab4d633670c36ad425e8cd9bcc36ad4676d86dbd5158e1b56a53b6c02c7195130139d00003e604000615a0021152b87fac8680001f10200030ab00109754ae0feb91a128242bc2003de0498daaea95c1fd189a000009e20f81800099c0c02003da0495fb6abaa5707f4a29a21a000026502f0800f58121df6d5754ae0fe9c6720804007a40a89f6d575080fe8c74011441e29a03e0600027c22651e6b1a03000ace9a950c0857b00044f28f0277af8180009b0800009b082a889e57254676f818000990800009908684f7ebc9529de8260080278aacb3cad464ccc01004d1db3870b51953f4985407c8235f35406126002c7cd5018498009953da8c99d0045395a6831a060014616505430215b400113a99412d0db2806001421158e5675328676db935675328a632300005674d9853e75328a76c0895e70914073adb03500184280098a752795196c305f9d49e54a740201001f8926329a00c9b1b500800f94db7636e8c76000ef3004c34f740d0fe0593014a66042ab8002069ee83770531a30008970097028800804244018010043e8049cbd269eb21a00008ea02634600112a01000044a8046415001008478030020087b00b2ef749a1d723468a1a1470525d577ba4d0e8c4d13100013b058d03000a30b2a6004026280cc01004d6053eebaaef749a1d28a620002720b1a0600142100000a10b66004026180cc01004d205eebaeabbdd26874e34c632300005674000111a011518800c1b400485706abaaef749a1d48ec68c00222c0206d40060d600293702ab539b9d268068b18890083620030690012702ab55b9d229c068b1d052cc00804f6066008026103c775d577ba4d0e9c54610000091203aaea10661dd755dee9343a91a1080000487012a098375aadcef968068b190a0203987d978cc2940182f800b4f1986985c6730d31eb2a75b63460011ec04021860d2025b63460011e4040ca30c1a404e82542940182b800860ce534000009e2c6830009e285280305500103fe76b5cbfa704cbf819433a10a500609e0020395ad340000128813000009e23c7ee6d0949e074c0000268827fdcda33b6c00011a40418800c124004d13fe077b4a741956298ac1b54d00000132163418004c84000027208000098823cb6eb1a03000ace84bc8b44ef58d180046101011329e29b4ced8d180045f01006567529b54e804a1fedd3400e4fed12db0da2e9f93fb4ced800022b8080d00cfc9fdaa741a642a030350016190a80c0d40042b83a6801c8ac112d00004620408a9f91582662ce980000a88200008bc080918ac113aca00008b408119ad4d000013218cb00004c8400011581020935ea32c00013c6280008a40eb1a03000acb22300089202128c04012a156525242b13b648600111c04119180002b2cb292fcaccc6580002726c22a80c094005908aa0302500124adad2b33a8a00022302d84a301004b132e56bd340000884081230419456a51400047c16d91180047e0425180802529a8a041440ce864460011e810315f818a359432230008ec080000121070314d553948000990804f75066a53c0000a4a620002788049e7d41813a00d29e0c094d3ca783067402ab0669a00251558604a945561813aa7c230a810250043150668d1528461502046008098a8334d15284615020420081a12a1812a7c230a8101f00434459612a18332584ab738a74c68c002210210a20020101b0060040100e0161e28698a028f146ca0000908200ec1823c0936500004b8594034a1823c194e980000ace800012a155911800464106acb2ca1823c29db2230008b820528230c23c039d9911800454106d28a195b78073b08aa033e6005908aa033e6004a5143b92f00e746c88c00222080cb2860fe7852db2230008f0814b2860fe7853a014f8f34680129f1e69a00a59f3c096d800011c4d2ac400679c0090e52cf9e0ced986d8800cf2801394b3ecb529db319a800cf1801224a59fdcb94e808281e1a000023f02a856a0033be004878d000011e81000012981715a800cee8013cd94f0000298ebca4440011d81022f11529e000051100000a22000014a12220008e409a156f137604004021c4030020083a02969e8409d0053754d6b2a04fdadaa0270181b5b540cec052636d5033a0047ec4d68025edfe51619e1dbfca2c53a22b444001138137144aad29aca000027c2d1100044a04c00004d4116596b5a00002743a861252c5a13bd1892cb2968ceccd84b28319694ec0396942b4675b18b1ce5a12c6c24f1ce5a33a63080cb5a69b6c3288e0cb425b6c02d547065a33a04e6b5a6b030d766b425b013635d99926a740d40066ac009af28d6d1100044846215794d6db0c67925ed6dbd0c7a491784ec316927f2f19dd14200201076018010040e0570d71400046c1009588a3414a346c4d37504c00804d847e6e3c409511684c00804c84d8b71e20cd100002926c04d686dc78853a6c0425b8f1065809192dc78853ac0691865a126b6d8d4798e30cb465868000014444ac71865a53b60c2a30c9328ec0475b30471867f6a96db02630c30f9a39d1863c50d019b1e68d00d904ad9e049a01b61595b3c196db60261552b7b04ce74485460ac40065ec0090f3cdd0680001038131a600108405a800cbc801227f38d121a000040a04000107c0445620032ee004f5fe71a64680001018131a600107406116373000970b50019750026febfce3549b28c26c6f98005118494000288ca708b1be6001445525634c0020d80800041b010257eaf8e1a72a0400053194614637cc002930a28000525943000832020bfa57eaf8e1a08e82040010d04195f39bf1c34116008f58a38df8e1a08e80115fa9ef1c34116d8043a457c29bde3868a3a000041411a800cb38013d7f7c71aa46b7ad28042abef9c69c9ad931000136173200013440bb6155f7ce34116db33313f2deca115a7ea0a3ad8052d94299fa87269b003b650a67ea022db015ced94299fa818eb660b6508bd7bf503135b666114ed9422f5efd4145b6666529db2845ebdfa828eac2b1a60010d81d85038350800082408c818004320416e1a8400040e04640c0021702245b8d03940002050244a629a0000009d080004060754434cd4d8434658530132c338acce80186f46095040004d10d4f370de8c33874e1bd18a7403d79da6800961ad3825b6d86b4e19d9b0a0b552eb4e29d002df651a0086b3eda680d4449597609511691f9597619d82fcac978c53a00e5649ce196852803256004307cac939a60e740394a0d00b01765048680c1765048d0065817650c9aa80230af945fb4b808a9319d0000524014857ca2fda5c0474010657ca2fda5c0c5b36c141432be517ed2e0a3a0d40064640098f069e282c34000047411a800c8a80125228d663954521235269acc000009d08000099824a53c74812d8000053110a500643c00e95889678e90673012cf1fa56a69209678e700a9d66033c62a30cb141000139606adcf18a8c53a00c60a7049a6c42940190300222278c14e196cc189179e30538a740518694126800cf1869432c0203670dd28a039d6046d4a1ac61fb6ad1ad928649c3db50935b8cb00004f10c8c961eda8cb5b0000134431cf2c3db529db6d844386085b0f0504758c3845d5a8c9ad80ce5845d5a94b619492c22ead4a7402247fa48340305260b6891fed21a070a0000882028315a123fae46800008fc0b1a0c0026c2ca38a19a13400047a05564c18004c849802009a82cd9c54d00011d8100000a4b1a060014964c18004f12600802660d3671740c9830009a24c01004c41c2739a87c49842833a000012b042950054a69a800012904000004d84298ab5a04a98542760025cc7d519d01812ad2a12db60d400633400982b9569519d063418004c84942ca9a03260c002788851e59d683260c002688bc9e0c8996b34f064ceb00897b674d6c00b23d644b6030cac8f5933a004b94a340045a1d694126831a060014c75011875a50cb61aca018005110cc9c61d69453b06500c00292326630d60a039d6c2a350018b3002828c3ac795296c000002920f461ac3ca873ad9808c3587bf50e5b6c314f461ac3dfa808e860c81ef9ca1934361210f7ce514b1a03000ace802821dd314073b0304a08774cf2a023a0f194340210a1d429894b14c1c46f280428750a6252c53071342a250604850ea14c4a58a6122a480000298b1a060014c42812143a853129629848e80024143130c895441802c5b84d200015a16d39500009e2136a9050c4c3225510600d1d0c02414350c89555630058b6d98352a414350c89555630068eb0d8580943a8531296298489ac36c0702a1a8644aa20c0162deb608351c0a86a1912a8830068c59431f85490c8954458e0043a1a800c44801135ea80d1f053500188700257aa06906291ea7358bfee0f740546291e87358bfee0f74048f541a4a906291d07b58bffb845414a906291f07358bffb8454121405008a825141ea869289520c523a116b17ff7089820888140226089d5cf746800012c44a906291d08b58bffb8444109520c523e0e6b16ffb84b1222050088826ae7ba684900009234a12520c523e0e6b16ffb84914a906291f07358b1ff70a50cf465c7a4a680004a653c0000a3084d483148f839ac5bfee12994d2a418a47c1cd62f7fdc28c3279e32e3d6744a906291d08b58bffb8458411102804584cdae3d246802b6b8f4934150128a6d71eb2a4812a418a47c1cd62c7fdc2934a29b5c7acca906292908c98bffb84652a418a49c23262ffee1194a906291f08c98bffb84652a418a47423262ffee1194a906291b08c98bffb84640898edf6a3ae5aa8501cb0d000023302e7b00023302024a28d65002140d865024d54264000264226008027e0c7226c32832a4c64c00014909900009e226008027a0d3226c32833a02600802760e4d136194296c000013912ce9c5a11401ce80604535504a2287ba1003ee0493d409ae7860005240000053173c300029c21e0801f5024a8750204e855cf0c000a5081283c40812a480630f1020ceaa0c7ba1003de0475237825cf0c000a4831e0801ed0230ea46f0ce86043c48de196d98d093e246f0ce835d8001e7020eaccd04b1e0801e502995cccd04e8ca039d95340000132173c60004c840674b3a8c8c000159d0095d0644ed9eb9ec0008b087ba1003f4123a0f6b17ee0c228017895312193346b870004e66d70e0009c8032d26664ce806d5674d36013b51912db00555e76a326740f7420079824741ed62fdc183b003079ca1a010fece091a2503dd0801fc2d8b950183700287f67049acc0000278812c50fece196852287f6714e66c6248a1fa6864e74310ebcb3864d66043875e59c52d806071c3dca380e74138bdd0342140a0109814c2803de2f590680440140211023ecce1da23ae437c50088028041e04abdcce1da23a311a000012d059422b8a225314d00000958200002642000013e10000135050a00a013e1221a66a61000278e89804009d0aaa69614c04e9456d303340080132127953353033a0263ded3400e18d78252c70c6bc33a026bced340214a00c078010821ad38250a5006034008a086b4e09d01edcad34004b0da9412a586d4a09d0083c51a0025823cd3400b4823c09685404b392d208f0674080c74823c299d30000159d04969a573c29cd8941392bbc039a4220a81099c220a810994220a810910880a042510882a0424d0882a0424c4ce42ecf4e80727aa0df14003f73d2434145000047411ccf6cfdcf691a0000091834a03efdbee0eb9346a0000121040001190457fbf6fb83a11511d0000132108e7a5ac5fb833ac01518aff7edf7074638aff7ede73c3a51d0037fbf6f2c41d18b26400048858957ae7ede5883a31d007efdbd658742269b0000049100004684213dbc96616ea35e9148e09e5a4a612ca0df2c740b79c9f3ba8d794469802b7b79c9f3ba8d79c4d004e1cf6f393e7751af48b00521cf6f393e7751af48e81e4a189f3ba8d79c43400a5928627ceea35e911ac020dd249444f2b2837cb135b00621d249444f2b2837cd16805043a492889e56506f9e39805043a4928884b2837cd1d0360290701a000070c802850a00e190047035cfc0008783e2860ad8298800cc500485835cf637c0021a0b1a60010d0400020080b1a600106404c6a146a0106405a800cc3004462450d73f0002160800042c1000087c08000417012140a0105c058800cc10049089346b9ec6f8004241634c002120800043a058d300082a026350a350082a02d40065f8024fc248126831a6001070400020e0954280140288b840070780222bd4afc24832e7b1be0010505cfc000828273c3000292e7a1418a014978800e0d005cf0c000a70b8e795f8490a741573d8df0008182e7e00040c13c400705802e78600052850e57e1f4b14a92c6980040410000808270800e09004000028c24915f0ba581ce805515f0b232c0e5b6c1cfa2831402924c915f0b232c011d6db0057c2caeeb0045865d95f0b2bbac031d00e0801dfc02872870077f00a95f84702296bc40077d00a11c57c2381039f1001dec028e2be104504011d31a60010e8131a851a8043a047b9e506800021b0242814021b02c4006528029dcf686a8a634c00219026350a3500864089decf048d000002460994438ddecf0c9a00000484100000990a140140264239e377b3c5285001402b3ae1001dbc02451c3776781ce8000013458d30008440800042204264a386eec738023393053b386eec738063a00000488438dd8d73c526b6088200416049c386e8d7781cb5c2003b280492386e8d778023b61c410020702519c3746b9ce008e818d81a0040a048c75d74f0c8d02208010181216975d74f149a540c6c0d00201024292ef7af0395241104008782418a4bbdebc011d00742823f7bd78022c01f4e2823f7bd78063a48a4281402120b1001906009352834634c0020e098d428d4020e0b5001902009536ad0d04010020a089214da848d040100206099282a031f40193c29b519355031b134008082e5948e78536a52a4ca78000149031b13400870800002943491cf0a6d4a7402046382995072e7830002b3ac6a146a0106142814020c267b10e6a81ea8156d0050a1401d1c03aa814118e0a654023b33d8a73500f540ab58020003a280750a002805517928231c1048d4063b6021ca1c01d0c024a08c704122916147cc81501d0402e32054074100a230518280525116360a33500a4828a382993010460f8b1a3b000ab2802d9c55018da00b651540636802d8455018da008d5455018da00b1b1340084a11c49c4b400063580200039e804c8158652a031ac01264a0d73d800113404d054294018d200800040b8050a1401cec020c0ad1accb435cf600044b01000044b017854294018ce00800040a8050a1401ce40200008810086eb32123632c000135054573c60004f41d146150010081300c020073700b642dd66464d8cb00004cc1000013305cf180013b0400004ec1650000130814004020440300801cd4033385bacc94a3230000567400002842aea00002490267b1ae5201ea81559004e2742d3100000247023c559b228133d8d72900f540aaa80257b6b6430219cd5baa80470b15498c98000292014c2c5d00dbc59ad9b059ef1604e8201003918063114d06c000049c118588ade8000092821cac4dd894620009182e8b00022f0252bb6a13a080080437018345340378800e3201318d159b0667b1ae5201ea8153d004c23434dd018914d0a800004885a800c41004e0245525cf0c000a4800004b133d8d72900f540a9b802a0122e800000922d40061e8020ded6bc40070d0089a3768275ba55150010084e0300801c2c0318b4a34dc22c6a159a8048c18458d42b350093098d444d4021280a22a1c01c24030a7aa5a126956c0000910800012105001008460300801c1c03018cf54b4a5496e116350acd4025c308b1a8566a012c4c6a226a01084051150e00e0a01830467d41a0e740130233e23068396438233e230680475c22c6a159a8048846351135008360274bab5a34d8d1ddd5a3269b8458d42b350092231a889a804170134777568cb60130923bbab4a74d8edad68d66c222a1c01da80b19fcb6b464d60132f0266d1960c49ef0266d29d214a00c1d00400020580a142803af01b85186c8aca15a15001008120300801d680b663400009382c000090c088a0000496050010080e0300801d580ccd1800009f0eaca3500182e009e7b8ac00004e874000028880000508433d8d72900f540a8680227fb9b878800e94049f24b413a014aa2d6cc189f944413a300826ad6c0ccd5f046a13a6022c53418e3328b3580c35be51604eb100801ca80c6228d0db0c2c4534a8c8fd89ac00002920cd52dff102746cc1b8f1025b3318db8f1067431a28d0c78800e1c04c43453599818738d35b60124338d0274c31228d6c1a800cda013c0914d6c309338935b0c7499c49baf3205407640b8c81501d902d32150199c0202a0e868100801d702981507468080400ea81815074dd40c40066100854b8f20904e5a0508000288a728c1f4fc00056b8065bb52e3c824104684000149337b52e3c82410c75b2a34c854065b00b500196c0270687b8f20904116c000014973c300029221ec6b940f500ad10099ec6b94807aa056880540d0f71e4120823a0014b43dc77082410c504d0f71dc2090451d01c1a01261a0323054064f00c6228d1cf1800136165114188a6aa13040013e174c60004c851ad589aa4c64c00014909820009d0ba63000278a95ab137426080026c2e98c0009a2a9eb8812b674f5c419d606a0032180511a63b4d301e20038c1457f48704b603c4007082a2fe90e09d6c070800ee12579065ad35b01e2003a85cf180013c5c81065a12db40e1001cc2000026899c1065a33b60667382040ad29d003793b424d603c400723120af2768cb603c4007499c15e4ed29d06b06b12035b0bc82842ac1ac481a0000fc816358003f701086296ac1ad48340001f7020001fa80861441e9562c158110d00007d40b1ac001f9809f0637600110811743d2ac582b06234356358003f1010000fc404a2928dd0f4ab160ac389a064d8003ef019840009a330020133059ae51ba1e9562c1589164d8003ed019840009ccc00804c41a6763a409d0063745824d424a0001445f28c18d7b000a22abe0c6ec0022e0800022e0800004e8495e258dd1619424a0001497ca30635ec0029200001498c9f0635ec00292f831bb0008a8200008a820000136100000a63412c6e8b0ce81ed64360011304f931b0d88044c129639f52c52d81f06365b10088828c1f2634f600151e017b48a18ea96073adb604b2c6e890152db6d80e8be58e700a9d0023f4ac49a005acc7e95996ded98fd2b53aa1b1663740b1cec598c7151604740001ea0b1ac001e9808454a1a1958d6000f440425455a340c9300079e032100024426adaa2a1268000002588a736d515196498003cb019080012476bb9b6a8a94dbd98f3a83c2823a017daaa1235b01246fb55464d66cf4000f44106b8df6aa94b6db0375fac37caaa1ce8585135281a18d6000f48113528341e0401e702236a50d07810079409917aa032d017e5ab46831ac001e3020001e302a5515c21e5a849a1ab1ac001e1020001e102000013610000133042b0f2d465a000004c844aac3cb529d801550862b5073a002b0ce475296c1946000f681a001009ca6d2f83827400d6a6b60167b6bd6d06360c401e609f06343600154c0627bec5627003da738acce81283054d6c1936000f0819840009e26aa483ad6358003d840003d846f48022778c1404ce8db1ac001f880007e204a0e9a6c01b090112dca307a1936a9f6a0150c052f16c2404ce8c3215018480854a068239a54241a07439a542434c10e695091a3500734a849a180000134451f8734a8cb60c9b000790cc20004e4d2dfc39a54a74300ebeaa8c9adb064c7075f554a5b6c0cc1e381ef55439d09b32d034084d9968340423665a1a1e2841dcdb23234031447d0dc6f21c9aab64a296714020131048610fa1b8de404580000525c67400014c4467400014619801009f09156087d0dc6f2063adb09c500804e84ca10fa1b8de40c5b61300201361428a10fa1b8de41475b0d30020132142843fdc6f21cb6c07e29a113c22a5668f2c740e8a40009a2cafa6ff0ab95ba7a45b09801009c9f2c53d2ef08a959a3cb1d6c089f85f0833cadd3ce269aac01df0be106795ba7a45b6a10000525835739e13c209a5668f2c75b6301cf5abc209a5668f2c5b6cc2a39eb5784134acd1e68e80217c2a966b74f288d6c940020be154b35ba79c4d6ce64000278834b8417c2a966b74f48b360d81dae1040aa59add3d23947aa03085937aa03085927aa03085917aa03085907aa030858e7aa030858a7aa030858f440610b0cf5406109de72c0aa738475b00804126a154b35ba7a44d6c0050412542294d668f2c5b6cc0a282092a114a6b3479a3a02c01683280356e0140018048008225062a97ee0c024005d60148328069b0006ad4008454e0da034d8003566005ce029659c3090340b405a9014a660406b80021b9670c641ae7b00023480d20ac205100100853803002008158024e1db9670ca435cf6000467010000467010000237c020a0a800804294018010040a4016d8fb28e187234000024180b9e300026e0b8aa851842d8fb28e18089a0000120405cf18001350400004d41a5000009cc08350b63eca3860628c8c000159d000046c80412800005184822aa16c7d9470c14635c020d115508f31f651c3071d74980011740403a95508f31f655623091d800022d80b0cd14a287ce61eca284601634912aa16c7d951a8c1c742ae98c00099081dea16c7d95398c1454973c3000292e98c0009e20a3d42d8fb2a731828e874c60004d107ba2ed6060c16ba1709d000009340a8a06494d464c00014212500004628045280000998242925464c00014c400002988000230c020000028c200002620e8a5a4b74012c66a84da6133546743a4c00088a032080045e80407ebf25a8bb00818b73e2413a0000004f115e65ac3d262c5ec84e31be97b233a0060625da682a0c174c571950200029204fbc174c5729d600c1dd2e2b94b0c617441b82a2b873a01daa6800001f5200b520daafa70040000144741f36edcf856089d0001d7ad0239f006b13937c01acced2ba2c00088c080a2bb031468000126173cc000930ba2c000884080000048c1c09e0c09355244000488404f1e9827830a529e00005249900012c4049ce7cc2f0601ce922000248818f4d1060ca69cf4d10614eba2c0008b82012e560cd1adcf6000454101418eb0c193580337df5092300e5980a6fbea124601ce804b243024680118b243024d01a88508b243065445a26611648614e039085a5a2a1ce800c22c9a4c94b273b164d264a75c828a82a0020103f00600401086016c3400008a60290a7428c38d00002288080001238158a000025b021cd35000047301022800009c8242d22a88800023880800000a70800009b83a257a4dd806b4c2a13a00002368086a4fd49ad4420011ac0444040111c079657fd204ec47af916302a9d1a210008ce0244040110c053f4c542580d7f4c546740000009908cf196b5108004610108808023d02abdd6786427600abed31919eb3cc813ac9100012a103f1729adaa4400049841b18bb5b00000f5900743c4b185c2760196300aa33adb31b3053c8b84b6db6d86e8d3c8b8ce99584404011581336528d00002442021efa5049ae700004b1601bc50e9412c0000491d611010044a04b78a1d28671833bc5061a514eb0172946b6cc22e529adb36295656b6c00008d83a065549413b66c6284aa869719d017edba3400008e408a5224f5ff2d326b5000046e04000009b08593d7fcb54b600000f37005a40565f7f81a39d801597dfe00ac08e9b442001188134404011a153211154087700bcbee3d81a396185ecbee3d81a047404f5d32bb549a603e65f7982cd1cb01a4b165f7982cd023626adf7982cd063b628080c50d8a000232080855a0cd1a22c500011704055a0cd35b06aca431d68604b6000000a2200001421d36c75a1833b184d8eb6d2a53ad8043ada4c8cb6d8625363ada4c94eb630300eb6b2e32d8c0a63adacb94e80d92c18a6b0c6c41ac19acd3b58302740818a9de190d036202ec659bc072340cd0665d8cb378031340d9828332ec659bc028b6c1b248450665d8cb378071d00f0d3c51e1471c6800004b4173cc00096820000126810e69a865045d22a88800000a10b42b5d26e01d1a8e3c88674008dd89ac012fac69e20ce81aac14e6b45000402888efa829c09dc004020cc0240f1053833a39e180014c7504042c204b5d40c000a2201db3042c20cec000014961b21038821610a7460010a99a0cb6c18728c10a99a14e80394a344a61001008250093294d000009e2630b84595a9a26d3127449413819d673c0a50ce8c624bcad359b66c5a38b4a0966d9b6a51c5a504e80ed51a00001f4402a5316236a9ad400007cf00800004d8400004c411e5b75a00000a2220ca0aa5d8e670fb471ca0aa50e473387da48e86c04154a798e670fb4716c6075502295cc6630c0f6858e8054bb1cce01eb4513430ea154bb1cce01eb4716c528552ec733807ad1c7400a976399c3eb08a26860ea154bb1cce1f584716c2942a976399c3eb08e3af0a09057ba0803dc8048983400020d021cfc00080e02f0200f6e0122e1a000105810000101406c57ba0803da80531a000104810e7e00040301845cff0002520bc0803d9805278a68422e7f80012704000093820001ec403aa95812cf3508b9fe0004941000024a080007af00e800005110000051841794f0135e5e454674004b18ac4a335000056613945cf7e00056740865e58c56676c0345796315a9d0845cff00024c200004985a894d0044b6802001444cebca68026792bca6802a7400cbc898132b72f226054e81e0401e6c0291ca35b0098251da6b604a24a483825e5403a2a25949070cedb032ca498aa532ca48280a9d6d9b04594d763865b66c294a0824cca09c031d1629ee8200f1601492506873f00021209e0401e240290e4b43473f00020e0800041c1e5030862412341d2c00082829020012a105aac21890c9a0e9600040c14810009308d6eaac218914b60358caaaa10c481cfa98e855407fe02f7420a03ff0121555429bc107063acc608ea3b421890396d80460aa3b4218302863a00001fc8082084362b8c8d00000fdc04027086c572934001a610c8ae1cb010e90d3f8a8ae023a0f0200fc404e9bca0d7140cfef686800022a083c0803ed01375fbc1235b11404c8dd7ef0c9ad800009f08651278dd7ef14be701d2ac051c377ef01cd1c377e305811d051c377ed00411b051c377f30b10811c7580853864cfef01cb60294e1933fbc07338e00023328e00023314000465f1c0004640a0f60da19340663c50d603423cd1ad8528c5608613c0935b0d400004d840000262084e184f065b6d8d00000a22519538613c29db002a61057170e75b0099f64d4a98e3fa716db004a67d9352a638fea475b007d9352ba75fd289adb0c5733ec9a95d3afe9c5b6194733ec9a95d3afe9c75b0627d9352b6163e944d6d861a5cfb26a56c2c7d38b6c33525cfb26a56c2c7d38e80b06809b8683c525634062800012d04b340d49bc5511d000013e10715bbcda4800009d081b492504e873c3000298ea0758335aea0600051103b3f583027a81800149062dfac1833ad9800004b840adc92096c07b76b2b19229d0085ca6873c3000288aa017c5dac1d40c000a4823957c2e13acc03797ae12c0086f2f5c6740254a3414a32a534000009b0aa070c22ad4c840000292e7860005241418455ba000004f100443ca84b3683dd0401e20a817443ca8ce6002e3849e54a75b024ce46e08995239c1a2c4dd5b01c87237044ca91ce0d1a2d800005110d086a487237044ca91ce0d1e3b01a9218b8dc1132a473834043ac0198a7237044ca91ce0d1e2db304c70c5391b8226548e706808741f028a66046f30008c0d560a0306ec280000852024bc3400011c81070a000109c04f1a0a2e8a39a3565000024302000013b0460d62a8880000508400009040e800004e41023d66e008e8d30b84e8000012d0403383353610f11ce0c09d000002520aa002b2b53c4000029240462928274d8011434b84b604c01004d8612f1434b8ce80132534004b5465ac6800012a1000004d11e33543213800011d0403c1003fd0145660a9a4c94e8036a9a0085f6dbad0179ec5a276600c359bd8b4ce8613249468665206284824d6c2a18c3142432d9800001490f2cc618a1229d6c0025471a5bd9296cc0461860a7b21ceb6180647939490c9ad8c08e13c9ca48a5b183a384f2729229d01e1ae28010af0400f7c04f1a94000125040a565a229a940001230750000004d86a9a26b600004841d01092d2880992d32d60ce81b348a58096db00a8ad229606758036157669acc049d5ec096cd24b3abd833b06ca59c53fb0a74022f146b6026255e69ad8c24b2de04b5b6db66a496596f067630959e396f067406f946808ccf7da6aa026739f04b6000014900839739cf8674c309929b39f0cb0d8a494d9cf86740850782007cc09313c768340000878228a3c1003e2050d4671c321a000022609283007ad89c70391a0000012c5d43d6c4e380226804c02009224d6ab781298040129535aade04e801964b46b60322b289049ad8c26aaca2432d04baab28914d555287b21ce81e5286860238f95a35b00b251d2824d6cdb03ecb28e9432db6db6d90f3cb28e9453a03c1003cc14d650681d650d6d81c1ceb68d6a017f9ac1268000009a2022a5fe6b0cb69900009c805db697f9ac53ac013edbb5864d6c02662fb6ed6296c30a4c5f6ddac53a021489e66e81a0000ff04c502b9fc8d320d210001fa0a02001010416ae777e434e434000010e114825ceefc8682235b004ec84b9ddf90d0c4d02a0b590973bbf21a28b00000052400020420ddac84b9ddf90d1c75b004ad6425ceef69634716d00e6b212e777b4b1a48ecc0128e6b212e774a6b1a48e815cfbc91aa41a03e2ea0a52328d0c43580422ea0a52328d1446980f21175052919468e26b6c03e2d908ba82948ca34916db0148b6422ea0a52328d24743d852d28d39034054bcec2969468620d01063aaf3b0a5a51a388698028755e7614b4a34911ac032994355cac33aa1a1626b0c2b83286ab958675434345b30114a38906ab95867543434740601a013301a060c0d1a2960d0400802160a761a2252191053173ee1090406228d052a004010706916269a9bd11290d28298bf3ee13614e48894867c14c5f9f709b0aa44a43220a62e7dc20a08e68e204a808001490094de88a4a43520a62ff7dc2920e2ee68be4453a000734611e196800004d1000010e11e1fcd18478a7007e20c421e073a00091b43024d55b01d2d46d0c19525b74e10002920525a8da1833ad8107b51b430a59b0000424051da8b4300e740ed5068008154b4486801282a96991a74520004f13500e115ce2796ea9a3cd1340e9a40009a204b638457389e5baa68f3c5d34800139052d8e115ce2796ea9a3cf1d000708ae710acb754d1e789acc02d78e115ce21596ea9a3c085b6010b678e134e21596ea9a3c087408e01a0380d0e81442c0d00003cd804682960d6b8c0011906450000f32017429c34224001e5c02d8980022e0c402011d812d4a28d08900079500b6260008a83100804720557a534d02a00002260b95063be5025491ae3000444135c0c0014a142763be5067401518ef4c8865ae06000a48bb1de99114e8018ef4d1da52d9a3e33d3066839d9b024f8cf4c1960208e800c77fa9c6505d8eff5394e80426250d00fb62d1a03142ff6c424d6ab2529507c08041a044195fed88cb7c06000292c00002988f80c00051850010082c08853caff6c4a75b63400402090221421bfdb1296d8029043fec441ceb6c20f810081408657dd75894b6c200201018109c57fbd220e740c7c80040204657c36f894b61001008782451c50cfddba808e895b01f18257750e4d373400013c4c34cfc6095dd4045b9a00009a26d4db3f1825775031d81f361d7e3746aeea0e3a607ff5dc2577501134d81b5f5dc257750316cdb229afaee12bba828e8066a6b121a0162f9a9acc8d01335f3535a93402a4e0d35e61258e529e0000524953869af3092c08e8083442bcc24b02290e1a215e6125831d3e142260d000021d0228520f14340001118112283e3cd1a35c180027c3ca09be7812695132000f1c05b30c0013a12542ce9be7832a4c226000149132000f1405b30c00136100000a62a59d37cf06740d98600099094d9d37cf0a5801a4d3a7f78073a051df4df3c295d71ff3fa402823ad80814df7588c9adb006f4df75894b6db686653d3ff48839a4b00011a19cb00011a18cb00011a1920002342c51d13109d007cd00891a09298644aa040204345df340264d0494c32255021e0a72530c8caa04714cd77cd00a96b84b9af68054e254d7381404e7404f1943407371b46b604a72b8c26a3049ad835c18002788d7060009d0b53b09a8c32d9a000009a2000009b099dd84d4629db06cccee84d231039d601161358e2326b6007e1358e252d804c0684d63894eb011509aee7193400bf09aee7296c04e8684d77394e87b0c82a80f10469283419abd2090d306b7cd5e90c8d360e37cd5e9149a02a23186fb6e901ca927d221501f8b3861bedba4008e80c61a2d6dd20045b186e3861a2d6df278147410655a06809832ad068090560cab43438a70a88568540d5091a000009282d70c0012504000091408000093c084d5035464d0ab5c0c0014444b210002460f2a7234d50354a529e0000526536bb180029294f0000298cc4000908329e000052852b90d3a80ea1ce81cc40009708db75cea03a8729080012a100000a10cdaeb9d4075011d0d929e00005314af4b3a80ea1cb409dba2860676013274dd143053a2400804916ba4308049148c3fc094c40009497398c3fc19d058a23946b3250715ee3b4d6708b00009e20e0f3ec3825e9800009a20d4f9f61c339b6db11cf9a348714e80d72087049acc08b3e410e19660e933e410e19d00d6a3402caed7a6809bae2b12d81ae12eeb8acce0409574c71b2c73add2822e0a8d6e11c00024c20842241d3556c000091081ca880225496e11c00025881c72a20099d6db04b961bc0265b6d8524b0de0133a038e83a3581ac90e01126b609c9490e0132d6c0e79490e0153b03094524380139d52b8a085696ca1a4194c83f2a81161419ae5320ffaa04585065320fcaa045411065320fcaa047c12b34536091a00002242d7180022420000898200004741119a29b0c9a20ca641f95408e28335ca641ff5408e28329907e550222088329907e5502360a4e334536296db419ae5320ffaa045106b8c001145ae1aa78c20cedb00d53c794e53a1452394346cd3598ed1ac6c19e2c87049ad8c0cb8b21c32db06457e5c590e29d035a8698366ad7a34d82c752b126b631aa3c752b32d8d9451e3a9599d61bc150d6c3de83a3495b189386f00893632c00013c5b188c961bc0265a0000268b630e7961bc02a76c5670c109e00273ad8132106d009935b39e106d00a96c6274b420da0153875f03b3f8002a3af81d9fc00149d7c0ecfe000a0ebe0767f0004eb60767f0004ab60447c00c16b36bca738c401a0a7c0767d0004462f400d05c51c5465d200d07529ca0cbe40358dc001d2c032c0bae0290475a94e50659880d637000749008000e92010001daa00a142803b540111d6a53941966206b9f80010f07c55c14681400074700884549c3ad4a72832e441ae7b1be0010d058d300086820001054058d300080b00b1b8003a28058d428d40202c02235d2cb86a52ba8197a21ae7e00042c100008582000104c040002024020003a18050a0500809008acba5970d4a575032fc46b9ec6f8004241634c002120800041101634c00201c02c6e000e82016350a3500807008bd65d2cb86a52ba8196109a0e786000511558d428d40201402850280402804850a00ecb004455053d65d2cb86a52ba819630b9e85062805250a00500a4b1a60010060100008030080007648028500280538503b2be1e87278063a0c698004008040002004020001d8e00aa85002805285e4af87a1c8e700c58d428d4021f80a140a010fc040000149428500762802000014610f95f0f4391ce028e82a015f0f4391f62c28b6c281000149a0400ec10061be57c3d0e47d8b0e3adb604af87a10ae7d8b0e2db60122be1e842b9f62c48e83cc81501d7600b8c81501d76008057c3d0e4d00862d00003ae40170d95f0f439340228f5b8023657c3d0857680471dc85634c0021780b1b8003948058d428d40217808f78340002170200010b40400072700a140a010b404586e8a00010a81634c0021580b1b8003928058d428d40215808b1a094c6a146a010a4050a05008520242850075780262a84d14d085005009e2634c00213808000427010000ead0050a00a01310504ccd35344c6a146a01094050a050084a02d428500755802000027c214b26809d826200027289a87007548031b4b308acce831a60010840400021080800075380285005009b0a0e9c6d3431a851a8041f0142814020f8095428500752802000026421da518258d300083a020001074040003a8c0100000a4a140140278885da518675b6c34d7696eaccb6c6c356ddda5bab53a1e640a80e9d00400b20e9a0000074d802f0c96008968099902a03a64017ea592c01331a592c0153a0c6a146a0103c050a050081e0242850074a803caa1b4a3418d300081a020001034040003a4c014280500950a0d5dad3418d428d4020580a140a0102c04aa142803a4401000024c2275568258d3000812020001024040003a3c0100000a4a1402804884433aab433adb611250e00e8d00532754095996db1b30801d1600d2eb3aa04ad4edb4c2007448036a0959ef6e48b0a3a003aeef981523400001d0a00b867bdba6027268091902a03a0c019d3b3dedd301045a000007408022a3b3dedd3010c63ca3b3dedd3011475cfc0008382e280007620214f2835cf637c0020a0b1a60010504c6e000ebc042733da1a1d0c00081824020075a02490f27824687458df000808231b1c801d580a5678793c326aa1d0c000870900801d480a4b3c3c9e295200002932a600005243a2c6f800428463639003a7014e129e1e4f14e80408c70593c0e598c6980040840002042c76000e8c0750a00280565c20039bc01d5e8a08c70593c011ccd6d8fc001d080bc400736802e7830002a8a194118e0b21ac031db01c650a80e6b00494118e0b3f1ac051c69800424000212e0801cd200a1ca1c01cd200a28a382c9a1004741c10039b01783445043450d1140004784636390039701243a34d1a2280008d08c6c720072a0294ba681268000022c2c7e000e4c05578800e5f004851d2e9a0ca242c7e000e440400002928500280525e20039740151474ba6833a063f00071e02f1001cb6009474bb2ce296cd32882192e94701ced842192e9fa70023a11fdad0d332342fda091accc838e17ed0c9adb60428500727802aa84b1c2fda296db00000e4d0050a00500a4a0cca182fb4073ad80050c17d6009cb6c000039240180994305fee7770238eb9f80010f07c50000ed812c1a0e860004341402007640928914341d0c000858280400eb8154e24d1a73c60004e86940003904010c3392049aa83a6300026c298400e3f00639786724195263260000a483a63000264298400e3d0069978672419d031ebc339214b30000808200001345b5e8e7dc239201cc38400004e4aeb8471c081ce80e0801c6a00a867f4b0c9a1ab9f8001061084fc33fa58a5445cfc000810b4477c23ba581cedb010277c238abac011d005f08ed84b0396d80463be11db08a050c741c1003b4173ca0d1140bd9ed0d08a00023c310801c4a009a2fe9e091a114000468510801c4600cbd7f4f0c9a1a8000116110a3bd7f4f14a8880001121d10433d7e9e073b6c06e0867ae94f73018e80c433d7ff5e072db010010cf5dd781ce8a55cf0486981a432ae78646b6020a70cab9e2935b0c8a6a61157781cb6d820d66a6115778023a0812ed01a4c0a0e604bb40d0c140003c88041e0d5140003c78050a028044604614b0d228001e34028900022609110280442049548a348a00078b00a2400088824440a011f0555a934d02a00004741195423ae90250a00500a490a028046c110a00500a10a0a71d74833a021405008c8221400a014c5063ae10e1968178eb8438a7621ca1c01de4022e32c11b1639d0008eb9c0265c138eb9c02a740a79434024bb3da34049dd1e09340000022422aa11cee8f0ca1405008e221400a0149414e39dd1e29d0008e774680a95898c7746804e740389528680078ab46822803a78a849b19d0000511559411250e00ebe017c9dd3c546519d00005240000292000014217c0600028420892870075d00d24ee9e2a33ad8455174f15296d9b7a0000264228aab1ebc2a1cecd85558f6a655011d6c11250e00eaa018b9ee9e2a52db30000850b628aaefebc2a1ceb60892870075100c63acb55464d156c06eeb2d552966da84000149137b77725550e759b15d53e4aaa1cb3609ad9309ea3c8b5541c77e140e9834a1400021d02098680002230224578d10a00a013e1e529e29a5534000f1c044a44c02804e850a7e79aa4c2260001494d0003c50100000531226014026c2a53f3cdd011300a01321525f3c04b003a497cf033a051593c04a6cc56450914eb60205c8ab4d6d802df22a12db7ac25cadf22a33496000234339600023431960002343240004684282ebfc9529d028251a249635de401008104c1282d34492c6bbc8021e0a724b1aef90047112f240412d8d0524b792021992971920229d013de50d0183fde091a4bca6624e107fbc326c658000278c6580002742662325841fef14b400004d100001361330ce2820fcf01ced9986670c1083f3c008e80e1057824d1821cb082bc32cc524b082bc33ac050822f378a4d601994104b93c072c60a32820972780e7425ed772007882d76f50906830635dbd4a434610c18d76f5291a3318fe08d7dd4022682a0ac61fc11afba80c54928f8d2007e2670c3f8235f75028e80c61ad308d7dd40a2d8c231c30d69846bede0a48e8581a02f83407053c3458a50aa8542c6800002520800012181428050090c08000094c0acd5409794c5900801208122731549000000a62000014a100000a08285002805286402004bc145bccdd0549008012d0503f33529e00005249808012b05251f3013a0e53c0000a30b2554c935a0e53c0000a10b2df49202700849c7a49033a6c2b201002460c571cd6c000048410919402a0484136d63809d12100025c324284500970a2d8a6a602004a84b96da2809d029e51a0124f29a022b4f6b606a84b5878265ac3404ce804552ca35894668a96535a11600013c466835696d7a0000134466471df891581cedb66c5671dd0c48ac011d0327e3b512c526b0c2a3be3351581cb0cd4877c66a2b039d0e0801df02872870077c0a44d82091a12b3114fa26c10c9a422c000278b31073be89b0452d000009a2cc238efc4d840e76cc3338ee8626c2008e804fc76b608a4d0c10cef8cd6d75008b314a77c66b6ba80475c9831aff900454128a1e2a8c35c9831a87abee0113048501402260821405008e82828451ae4c18d7fc80222080001110412800011b04254269ae4c18d43d5f7008f090a02804784000004f14280a0119043f2c204b6d90a0280468400011a16b052fcb0833b66c8aa5f140433ad8688a870070c0ba9752b126b6c390400e0819bc65d4accb6d609f19752b53b149d115f2a2c73ac0d0c72868305d8ed1ac0d875d0e0935b6c4394380394113bae870cb6cc0cad9dd7438a7404150d60717d0746b309395f00893556603195f00995200002932a60000525984d48282d34ab9a92c10b1d660b4c505a69573525821a2d60534c505a69573525821e380a698a0b4d2b6bd49608043a1c0682e05fa0570c0d3c1400007950080007fb008c1a18a70a0d3868c68c002220b1a30008940831291469ab1a300088c08000223020000f1e0108d49a6819318004420661000268cc0803c68059dd8e902593180047c19840009ccc0803c58068eec74813a0146e8b049a004d2c6e8b0cb75f2c6e8b14d3a938a80f0601053a938a80fd2012e7a711ba2c0e74c68c0022a080003c08044f28683223000898310200ffc0536acf68d063460011104186f547824d60c88c0023c24b10200fec06b77aa3c32d016b77aa3c53b3435b7aa66a0e766c056d6dea8d5d4023a18256ef0531e296807b6f0663c0e71b0c98f6de0cccd4023a0064a1a01c078cb468a2804678c849aa929ca9ca20004cc10748e33c64654994f0000298929e0000528530800131041d6f8e33c64a75509ca20004f842131c678c94a53c0000a484c20004e842149186cb7238063a394f0000298a6100026c212bb38d96e470045a0122d9c6cb7238063b03393b38d96e47014746ca10004d10830ff96e4700453080013908c7861ff2dc8e018e92800365af24e07269b9c00009e209850d96bc938022c000013474116f14365af24e018ef143fe5af24e028e81846cb5e49c01135b6037582365af24e018b6c0a3582365af24e018e8b853a192834614000042a050c943400011081122b2a32d1a31a0c0027c3ca0faa32126950c9830009d092cc0803fe0615b7d519195261130000a4864c18004d840000298cc0803fa0695b7d51919d064c18004c84a6b6faa3252cdb0349bbfd4321ce814165f5464a5866b839fcc039011d301027d79a69b00617ef025b6d9a439617ef0676db3961255bc29d00b53b2123409250e5638042414c5ed4ec8c9a04e494395c7008a324a1cac7008383335ed4ec94b66c0349535da1b9c808eb06754cb435b060ff38e191adb0941a6107f9c7149adb18d060013c418b6107e38e072db3400004d10276c20fc71c011db6d8c9676c20fc746a031d6d80c420fc73590e4d6d80e841f8e6b2022db184c04083f1cd640474250e7c7007882cbc76834306d5c70c869831836ae386469b06181b571c52680a958c302d5ce072a4d1f18c00fc59c30c0b5738023a0319e985ab9c0116c6198e19e985abadb051d06b50340beb5068060af5a86811430ab0ac5ad468000025c2c6860012e1000012081000024902b1b5e9b29e0000511561130000a109298d0c0025420688e315894a6c6e18005258d03000a4c22c6998005316340c0029880000930818618e31599d6c000048840998c37c56658d0c002588047186f8ad4eb66c11318a74accb63011c629d2b53a0b1565d7a35b328243d4aac49aa80000132102ffa955996d440000a4d008004f1042ceffa955a9d6c007c1ed2ab52db60a57c1ec88a74013f4dea126803afd37a8cb6012d7e9bd4a740a594680480d2da6b600eb586160963601a67ac317cca74d94a45c128d3642380004984842282d35536000012211ca880825493642380004b11c72a20219d36d833961bc0865b6cca4961bc086740dfc168d303222fd55664d3609d9517eaab52d360871513ea8b1cec10251513ea8b023ae4c10f571c022e09c5034ba50d7260c6a1eafb80454131a30008a8206114b3a091ae4c10f571c022608000113049401d14b3a1935c9831a87abee011104c68c002220800009e2010ba2967452db663460011e100004785aa0705d2ace81cedb6228e0bb1361039d6d982ce8a5a7d4a4d06caa82dd2ac3aa0e5b393043d438e014941fadd2ac3aa011d0d852b74ab36ba8045b142b74ab36ba8047580c46cf6868c00668d3c3235b302e7c60cad18482189ad9b047be306568c241145b6608829e18195a3090451da85070343e0003e604d30687c0007c40c8b30d39405e28d02420004a85d49af34d1a8908001261bba77812a4e1000288ea965dd3bc19a4e1000293654e34ef0a74000001244ab2d3bc1958ed65a77853a059e3b4681271911501fe0a23f387049a049c6445407e833929c647150228cadf9c3865b3601a4a5be7139839d02cbe50d0e5946fb469a810a27c126809840009a25a9c289f0ca610002734a9c289f0ce80a144b8e1935808c7e144b8e296c0523f0a25c714e9831eadbe091a007756df0c9a025577756df14b1863dafdab7f039d1cb281a04c76cb048340076cb04868039e88758988cd322972fb1846b0130cd10eb13119a6452e5f6509ad8023286688758988cd322972fb385b60068c8a19a21d626a34c8a5cbece1d2998106dc0027b000690e5e0735f0004e001a224ae0836600144c006810e5e0735b0004a7c0735b00044b0034858028a66041af0009c01ac40062120024314018848008892b820d68005e01a010e5e073550004a7c073550005de014e0358a419a9215bb83d44014308803d440163506524856ee0f51004892b820d4800544052998106a40023034a814314833d242b7707a780243c8803d3c0123cae0834e0012bd81069c002bd834000204c022dc900102601260d549802296008d06b10a490b37708a58024795c1069400257b020d2800761a4b228000008a4802c6a0ca490a37708a4802bd8d0000258c23800049c12115bb480093822300008a3803163506524859bb8451c0133d314d00002488000125045b848009282000008a2802c6a0ca490a37708a2802c9699a94c23800048c12115bb48009182118000450c018b1a8329242cddc228600cda4d33744516e1200242081988a3611c00025c2422b7690012e103216269a5340900288a1ac32924281bb85112a08d2c3881294e11537c90029329c2286b0ca490be6ee1494a708f800052529c22c6a0ca490be6ee149147961c409d01a52d5c419422b7690012c56e1200258adc90010fc075510c008805510e53ca5ab885308e000124400010f4058c2e9c52ebd1307308adda4004a56e1200252604714bad4361cedc2811800044c4018b1a8329242cddc226200af8d146800012a810068e34d34000094c08a2846000112d0062c6a0ca490b3770896802d08e34094a940000ace8000050c15b920021980eaa6809002a4286b0ca490a03770a909298d4194921406ee15211329e11c6833a000014104a6809002b8a1ac32924280ddc2b8ea635065248501bb8571053c25f66853b608839375ec700a08d2854d012005650d6194921406ee159d31a832924280ddc2b21514d6ea1801100a909280030d900109b01b7d6000014212a06d168613380002450205c7b2d0c673035001869800a4437686339866a0030d100139b60bd6276515bb48009782aa9a048014a1435865248503770a5092d298d419492140ddc294227938a9c00012d06538456ef4800a6329c22b539bed80146194e115a1ae61949217dfdc28c329c22b77a400526538456ef4800a30a538456c6b90652485f7f70a30893f94e6ece0000958329c22b77a40051194e115a9cdf6c00a10ca708ad0d730ca490befee14214a708adde90014214a708ad8d720ca490befee14210993a735380002520ca708adde90014994e115a9cdf6c00a6329c22b435cc329242fbfb85314a708adde90014c529c22b635c8329242fbfb853114c9d39ba2538456a737db00288ca708ad0d730ca490befee1446538456ef4800a2294e115b1ae41949217dfdc28885e429cd534090029286b0ca490a06ee14900000a498d419492140ddc2922b286702740f56f9550fa73580000511d6c00002942879f9c09ccc43cfeac4674355b37f36612a4b6c4f3f9b319d66337f30388cb66c61327f303894e819c7ff4e12c2cc0049e7ff4e33a48a066228d0000127056e48008020253412004c850d619492141bb84c849410988a6800009282b7240043e04a6824009e286b0ca490a0ddc278800009e2635065248506ee13c4227bc4095340480159435865248501bb8565a08ad93de20cd6c9955c429d000012e1009681b4d2a4a02293dda0632a4800005310860088053114a4f76818ce81a92fb768194b188927fb68061ce863100184e800b226166d032966321d748c300c39d629066a4850ddc254286022012a163506524850ddc2542a50b1b08ad8a720cd490bbfb84986115a1ccd64024c308ad8d720ca490bbfb8498508adda400498449229a5340900288a1ac32924281bb8511558a41a492143770910b1a832924281bb85114481100910938a649a94e115a9cdf6c00a4ca708ad0d730ca490befee14994e115bbd20029308ad8a720d3490bbfb84b194e115b1ae41949217dfdc29308ad0e9eb2012c495b692404eb18a41a49214377092244811009229482380962115b1ae419492177f7094b6c6a0ca490a1bb84a5800308f00162506928850ddc2526da411c0ce836dc542fea341b7ca0000494152dff4d29a04801421000013a12543140184480084658fc4b634aa01200531551463803087001757632c7e6761457632c7ea76e86cc658fd4eb61b188632c275996c36350c6584eb33a0368f515fc49a036efd457f32d98296fd457f53a0da1bff46843140183a8008f437f126b19889b1c018398009a37e86fe658cc689b1c01838800d237e86fe674314833d242b7707bb0090f2200f760136f283690501b8158d419492146ee116e015e3bbda1a00008ce02060a000008b500b1a83292428ddc22d4038765dbc32340001194043140b18ecbb78a4d2700008c602a681200511435865248503770a22a823fc63e7af01ca700008c202a6812005250d619492140ddc292000014931a832924281bb852451fe31f3d780e74039ee31f3d7801146460000ace800012c81000013615494084f1ee31f3d7803195c0b58c278f7182ebc008c6460000ace800004f10278f718f9eed3028e33021de38cc991a41431d800012881000013902bc774c5b29d18a419a92141bb84f850c022013e1635065248506ee13e172859a14d02400a2286b0ca490a06ee14455629069a48506ee13a144c08804e8446da2a9a0480149435865248503770a4800005258a41a692141bb84d858d419492140ddc29289811009b099aed37418a41a692141bb84c848981100990b01d66abac3129a835809c6367a83fd60ccd7dbc09d012b100182480088b22a97f53400000278a9a0900278b1001823800800009f0800009b82b7bfea9a02400ac800009d0ea18a00c11400425bc7e270430014298e00c10c0044b784eb33a06200304100108a9affd34d8000181f800907935fc4b66a18a00c0f400421e4d7f33b03500181d800843c9aa75a9d018800c0e400495ffa6b6064d80181b800ba3215fc4b66864d80181a800ccd90afe6760212f0d90afea740d331501818800998280c0c40050dffa6810c500605e0022106fe25b0660a0302d0010001816800eb43b0837f33efc05f1c51ce8057335a3528000446054d0480133050d619492141bb84cc131411831dc9a193528000442054d0480131050d619492141bb84c41000013104c6a0ca490a0ddc26208d3863b93452d629066a48501bb854850c0088054858d4194921406ee1521128451c3399340e74ab66a9824009d0b436665248506ee13a1294a38677f268023b36c4528250cefe4d00c66a6c2400990cd0d619492161bb84c867000026429b1a8329242c37709908c51fe339934011db100180d800eab145145085387c08ed8800c0640049451421622bf0639b4629242837709c99b3629242837709c81a662a03017001198280c05c0059451421721a023a030a3f228e149a0dab6cb38514f914e01cb4180000288b6000014219b28a7c8a70011c666769d94f914e0063a19b6514f916a44022c06dd76514f916a44063a66308a29f22fc38045b3360db728a7c8bf0e031d00b86a9a120049c143586524850ddc24e09c5045c6a9a1200494143586524850ddc24a080000928263506524850ddc24a08b9a15534090028c286b0ca490a06ee146165042f22a92a68120050850d619492140ddc28420000142131a832924281bb8508451791745340900298a1ac32924281bb8531d4c6a0ca490a06ee14c42569ad5340480159435865248501bb856755402400a2286d0ca490a06ee14444666b0d04ec5500900292436865248503770a4b02bd61a19d0c6a0ca490a06ee14d040ba81b5a541b99d4061387675018cd057d40633a054a28d000009582a50212514d0000094820000136110c022013610a3a535a6a0d928e9409d024acdb283398656459e50a79658650674000025c204246da6b06321c48d84b0cdb50019db0025538e246c675563548240091084e561afc4a53c0000a4b1aa612004b10959eb0d7e6759824a286bf32c60a93ca286bf53a0b5e6b46d2862836d79ad3400004d875000004c410aa971a096c0000288866f552554b8d0cec000029219c9552e96729d0c615b3ae3432cccaf6ceb8d14eb66000ce18011b571a093586736a485370670400baaf6ae3432c61c775ed9419d048571a093431839c2b8d0cb0cdb2a5f38571a29c8a0cf810addc1f2635067c0856ee0f918a419f0215bb83e589419f0215bb83e5115fc1333390d5ba4003f7804de05218a00cda8012a18101640021ea81ba82821ec70066cc00ae965b27ac8340002198096e48008660210f63803362006ba596c9ed21a096c5141474156021756bc874223429a12004b1534240090602b539a36004b10000252094d090024d80a1b6a10bab5e43a513400001244000093820000481015b84800922000012640436da842ead790e9c54d0900252a6848012f815a9cd1b002520000494114d090024b80ccb66d421756bc874e3a14d090025d02628a684801254056c21756b5b43a311a00000908200fb085d5ad6d0e9c4d0a6848012c81d400009708a6848012440554fb085d5ad6d0ea45088c0002b3a534240095c082cd8a7b089abbbd00d16381b14f6110e5777a01a347454040a9ec226aeedca03458a930898000524050ba08b83894e801e8dd2e188396669342400948d929242bb8332e005712e8dd2e18804742dc2400484108a0c685a9cd1b0025c253424009708a38a6c226000144551289352429b83322005754c73529c22a6f920052653537090029294d4dc2400a6294d6a7371b002988d9a9242bb8331e006994c73740ae963809661137ba58e0674058471c04b602cdf08e3819d1ca10328d6c1b252485770660c00bac90369adb50d9c95019810036d2406128446000159d534240092820714b6b65a194e0453432e3430e7460206b049018cb60286b049018ceb601341b468c0a9b8d06126b2a02031dc68319600000a4c22600014901418ee3418ceb00317d71a0ca5b6c18d7317ee341873a000b9968d14a0b4a8bb21268000013615b824004d84152a8bb2328446000159d5b8090015c75065a551764a7408a4bab97c87314954eb97c808c020400004e42dd2001e6402244a4aa150e439d00b53ebb23268d95052bfddbb21cb603f0c95feedd9011d36c0257fbb5072022db6126a485370655400b98495feed41c818e801f924a2468250b4bfe492993436495426009e26ae4e4aa37004f127a95ff24954b4000009a25b824004d109e4aff240a39d925509802726ae4e4aa37004e4a9292bfc902811d012ffbb5a55254684ea57fbab051cb40811eff7560a045088c0002b3a02cbc95feeac1408de4ae567ab05063a0b83458a0828e82ac61a14d120047e0400011904534480116c056d28a34000022e0800023d02ca000022c8084e94d3429a24008ec0c64a6e2400990800022a08a6890022b80a76794096aaa689002390200008e40859add9e50669a24008dc0800011b810d6eced9214d3448011a81000046a0435bb3aa3c53a14d12004660400011a114d120044f0153c2061268d54d1200462041031cf0818cb40000288a9a24008bc080c71cf08194ecc18d8618ed94061ce860c73aa2c194b606428c31d5160c39d0d140c4a1a0a6890023608b9b168da518a22d490a6e0c8f8015c9f362126eb1929b890026c28c94dc48013104364a490aee0c8e8015dae7cd88ca90000144400004c84000027c2d271140646c00c39608b31107399b00a4e582186622011d6000013613102b04598883968c94dc480132131060ac116622011d046c517362526b0c6c949215dc191100308b6ca5988839663318a4e5b652cc44023a0df045cd8949a180b2b7c25988839630a15be12cc441ce809683686b06c549215dc1905002e8b41b46b30d945501903003232d0c24d6cc0718e32d0c65b6db0c6cdc71968653a016cc9434003251a0c504b465a6b64aa5126a48537063dc00aed368c84b6000014c40000146169490a031ea006df4da3233ad8c02f9c1b464a7300b42382d06439d6c15d2ed191966d837ba5da3253ad84847b46465b1b025be11ed1929d1b0298cb2126980fb3a632c8cb6052ce98cb233a00caa1a02d0bf92891a4a02ec22fe4a649d3000015619c00009e21a2483d4d4528c64a1c5acd80e2907a9a8a57a6c9448b1b630ded20ea542af8624a058e81288a1ea6a29463250e26836295226009e24d943d4d4528c64a245a5b80900159080b4107a9d8a3192871b4107a9d8b37992891d0c850f53514af4d9289135b3361a98a3a950abe18928162d99b3590c51d4a855f0c4940d1d060501c0d01130680e0a4c34915a140003fd01053c68000049c1000024b020001fd80a9a120049c1079a422600014455000012481650a3cc5422600014900000a48000091c08000050854d02400a108a1e62e8000024503aa9a048014c41d224d6d8a6848012e153409002888d688691204cd2a0980254324a8260095080109a1289d21130000a63a8000097820bd356b61430000a2204343e9a84c28600014906261f4d4675b18222926d425b60176926d467403a251a84580004e8694051a253508b00009b0800009b08d413aa2d6dc26c0002642149c0200511d52cae8882760b2968888675b6042ba6ec84b6c03374dd919d060bf2ca8a22934d860ffe5151881cb6c013bff28a8c4011d0065933c1234008af964cf0c9a0094b5be5933c52d9b342ad052df593781cecc04094b7d64eac808d2df593482811d66c5412b42cb9ac9bc0e59b14d02400a485340900298a95565cd64de008eb30102b2e6b27564045b600dacb9ac9d59031d000597359348281166040d565cfeb4d20a1474064c34d142311468653140003ea0414d0b134d0000026420000262080007cc0a9a090026420df87102519180002b3a000049c1000013e15428cafc388332505aa6809002b20cafc23d214d2bf0f6d4a7401c2f91049a6c00009708145f85f22196815617e17c88a76c628417617c88a7400e1847824d00115f8611e196d33093bdf8611e29def841f8f039d3140644e24d1a00004841194247392049a0a80003dc10531860be52d5a018a920000f5054d02400a48518c305f296ad00c7400c6182f94b11b4051630fc6182f94b11b4071d008c63e7e52d5a0189ad8c0001f420a450c7cfca5ab40516c60000f61614450c7cfca5ab4051d0207ff296ad00446860000fc414c60ffe52d5a0189a360d3a307ff296ad0145860000f96136b060ffe52d5a028e81e069e285383400008682a692004341070d040800216088a8b5228d0448002120c2380004b8508a549a6aa08100041c10000254272d34812a48224001050611c00024c271cb4d20ce82a0529611e90654929a04801490a29611e90675b6c14b08fdda296d9b364411411f6680e740d5fd68d00874d7e824d01392d35fa1968073cb4d7e8a7094524b74073a05a941a016a50d01b152485770608400c3ead5a3404953ab509358050d3ab5196c06ca2a80c0d8014a0f97c7a39299ea0437c18740116034016068a0aa692004058050d61949214ddc202c022c0a6350652485377080b0084983400020180b9ea6f200404805cf4358652485f77080900b9f80010120139ec6a0ca490beee1012010970d000080202a692004038050d61949214ddc201c02000100e0131a83292429bb84038044c6800043e05cf537900201402e7a1ac329242fbb8402805cfc000805009cf6350652485f77080500899b09280005115653845cf537f9002860ca708b9e86b0ca490bfeee143062fc0008740ca708b9ff80014305cf547900200c0329c22e7b1a8329242ffbb850c173d0d89949217ddc200c024ee8c272f0000a4c6740001499461373d4dfe400a08328c26e7a1ac329242ffbb850419bf00021b0328c26e7fe000504173d53e40080100ca309b9ec6a0ca490bfeee14105cf4366652485f770801009173e17558494d52400a70c2486b0ca490aa6ee14e194000432061250000a70aa448010fc0612635065248553770a70a1b23292429bb843f0127988aa4a9a048014a1435865248503770a5080000528550240087a02c6a0ca490a06ee14a14360652485377087a0226f626eeadcdf80010a816e7aa7c8010ec05b9e86ccca490beee10ec048e42c4d6800005118494d52400a10c2486b0ca490aa6ee142184940002842a91200439018498d419492154ddc284286c8ca490a6ee10e404a7a1c409a49b36d941350e20ceb6dcf54790021a80b73d0d89949217ddc21a80927871025b6e7aa7c8010cc05b9e86ccca490beee10cc0491cf0e20cec6740001490496454200020b02a812004310121b03292429bb84310140a2a335000056740000298ca940000ad0ab280008240aa448010bc042297053688ca940000ab0e90c0088056451c785026309c90d61949217cddc2860c2486b0ca490aa6ee143049400040a055224008560254428502744a29a48010a4059b50019e600d2a9cd0a6a988a69200427016d6d40067880200001461618d0a04e86da29242bb833bc01950c6936233184e8a6f9200518614535490028c3440000a4a900010d0554240084602382183242853a1b424a6a9200511228e14096c00001495e8a3850674993498020e80866cd3a9c25b4c9a4c0106c041031a7538ce929ca1158535800005316cdf80010105573d53e40082e02e7a1b3329242fbb841701116d56281380000511737e0004384dcf4366652485f77082a02b7fb58a0ce9bf0002142e7aa7c80104c04e7a1b3329242fbb8413014cf9ac50675b72800083098841843e84780e599cf5379002078099bd5338610fa11e004773d336f30040d016e7a62de60081a029834980206808c6b00335c0121ac70066b802ce1843ead5387028eb394000411310610faba9e0396ce6fc00084988c5821f5753c008ea9a480101c050d61949214ddc203808e0a6350652485377080e02260d73d4de40080a02e7a1ac329242fbb84050173f000202809cf6350652485f77080a0220514354d090024e0a1ac32924286ee12705c554090020180a1b03292429bb84030111028a361173d4df90024a0c22e7a1ac329242feee125061173fc0009282e7aa3c801004061173d8d41949217f7709282e7a1b1329242fbb84010125428a6aaa68480123050d6194921437709182000048c154090021f02c6a0ca490a1bb848c14360652485377087c09398535480000a4ca98000149845cf537e400908308b9e86b0ca490bfbb84841845cff0002420b9ea8f20043a061173d8d41949217f7709082e7a1b1329242fbb843a049c2e0a6ec22e7a9bf2004b861173d0d61949217f770970c22e7f80012e173d51e40086c0c22e7b1a8329242feee12e173d0d89949217ddc21b0240710a04bd708b9ec6a0ca490bfbb84a858d419492143770950b9ec6a0ca490beee10c81635065248537708640aba90c500661802caa1283885067066d543002201521929413e10a14edb6d8000cbf004c32838975a53eb845cff000258800012c5cfc00084c080004260400032f401635065248501bb855169941c579529d806c520cd490a03770aca99415943c5439845cf3368852485fddc25266cd0a490a1bb84a4cd92149214377094c22e7b1a8329242feee12963506524850ddc25234c854065c8023205019720089f1060133a54090020d02436065248537708340a634e7a9bc801058153490020b02c22b6a0032d401b164f3594e7a9bc801048153490020902c000027c2da800cb300400004e417c456eae7aa3c8010381430022015973d0d89949217ddc2070249a5e26e800020502000026c2e8a1ac32924289ddc2b5a00b260a2600814099475204edb1cf4362652485f77080c094b4bb4833cf5479002010273d0d89949217ddc2010252969409d000043c16c982898021e094734d6c5010004e4d0afc66809d39ea6f20042c166d4006528029894d606d9a9242bb8328c01747e62d6686da4d50194200cc7f3109dbd673d0d89949217ddc20a0885783f988cedb39e86c4ca490beee10304af0476ec4a749433614aa30c70726a700002789336930043859b95f82954618e0116a700002689336930042859bb17c14aa30c7018e0000139310e4fc14aa30c7028e80002042d8ec2954618e011349934980218b67dd852a8c31c062db6b39e86c4ca490beee104442abbb0a55186381476c7450d61949217ddc212ce7a1b1329242fbb84252aeec251b218e051de60504c1a8400043880408141b70d6c150800086f00800023f8085c6800023e80d8a860110099202241400190a008e6c64c0001461659c00023d80a6080027209130220131c066d490a6e0c83005fb58a8c98000284200001421d9c00023c80a6080026e09130220131406931406408039beb376a4dcf537e40092603a000013505a800c7f005542b49ac04ed49b9ea6fc801244046a0031f401d5693a9a8cec6358018f60090d638031ec015692189c675953040013e1226044027d02c3759af4000091602c00002742deaf549b580991203accaaa4dfeb0677173d4df20046b0101526ffeda29db182b526862719d6c66d95064d6025b19b6e88326b013b19600009d0d28428d4006358029894d8c98000298eb19e00009b0a6200027e08d9a9242bb831a4017d7e62d464c00014440000288c6780002643a9880009e82369354063380371fcc4261340200002760815a1fe6233b19e00009a2d310001390451ff310968cb00004e5b616523fe6233a4bca0fcb169b3800013c49880009d08361ae5884a70000268b53100013610949ae588ced85748e2b96253a6c74f2c424d6cdb0dcb4f2c465b36d9472d3cb119dd4107cb10935b6cc2c283e588cb6d99a88507cb119d6d810c5006258024ac0ed8b4d6d818800c490050c022013c507977884b6c6886280311c01000013445bcbbc4676db0d6ede5db6a94eb600eef0224d6c0c40062080301cbbbc0996d826642a030fc01a4e5dde04ceb600004841651a800c3d004c5ad4d6c000097080000990aa350018760090535eb600000524c40061c8023cca2856275b6c1b35248577061b802ebd84ab12db6c1b49aa030d401b8f612acceb600004b10d400619802405af4d9b9ea6f90022902d800040c804083012b12cd83100185e0090348602566750c044025a0b4508b146a5000088c0b9489022012b051a5f65812692a500008840800004e8489022012905672fb2c196c0000298b42a6c9672fb2c29851cbc84b00e628e5acf58073ad80559412fb2c296c30a71415ecb00e775089022012a1a583c960c9b340001344129a9242bb8306c018d29a1c8a500e5cd00004e41494c1140910d38a687229400474101e45141935b6cc2cc41e4514296db3352620f228a14eb08628030440101592b1235b03e23b8ac95a935b608546e2e416396d981a0a2a371720b023a130d9850a829b31a00004a2054500000493014cd94f0000288aa000049e040002158092d2821f91529e00005240000292000049a04000214808000053100000a3090c01100a308a3f22e800012581000084e02661a7a26b7480002490266622c33a20275b000024702000108c040c5b6b5b74800024502015612cb413ad800012181031ad6d6dd200009040b68f4358652485f77083a0208b09a5609db0415b34ac33a0000419016511410d58a68000105c0400004c8400004f8486011009f0872559ad02a6b9495604e9cb0cf583328000257020e5dd1ac19d000040f0104f76b4d7380002420b01592f6d04b9c00012e1630a325eda09d00dfeb69acdeb37a1ac329242fbb840701611097f58259b00000a2337a1ac329242fbb8405016d25a4bfac338cc2d36e1fcb01ceb636c5fc3feb14b6db6dd26e7a1ac329242feee122812ed17e1fcb01ce8131a372b762bd6684ac00002742d800009c82b88adad8a9ba44bc4dcd93a600002b269d7c5c404e6e4a3d20275b61b860db5adb6c10f10c9c14ceb56da6253598668fcc5acc3731fcc4275b6089db169acc36d1cd3bc425b6db66ce52734ef119d0cd2729a1b3709249dac6c66db71244e13a2133668d0000212099410c99b34d000020e0800004c848601100990862936c09699956b94526d833b319252c31a6d853926006290091263803148058ab9b369ca0023a01a77d609359bd66f4358652485f770850b088293beb0ca88b18d1b45277d629cd800005266f4358652485f770810b146293bd52a53adb6db17f4efac52db6db7a8da2fd37960399ed721b969a8cb01c76f0504c1a70bf0b0200085a021130d000044a0400011e818100042b0143022011e81131a00002230200010a4069462b500184c0362a1e68000088408000427010000136100000988286011009b0b50018440200002720be22a700008f83a5754c08004c85b35248577060f00d2a5e26d200011d053a600002b33a600002a8a80400278a7a3071013650ed013380004641130200139b28f4809d00001170400020e808d40060700f2b6a534031001814026998a80c0a014ecd5ac0328c00c06018e8ffeda8ce80000888235001804029894d1380004784366a490aee0cfc0571f98b5380004685a369354067a0331fcc4276021310fb3119d06358019c8090d63803390169ca68339b58019b80bac9276b59cdac00cd406e2489c2763782489c6750200080e0220b143402a0b1468e50808e2c0935b000013a155b00065602318238b065b60e8d490a6e0ca4061578c11c5853adb306ab08c11ccb1296d9834300440292833182732441ceb6001827323c04e5b01c498c13991e0208e800042a05b206d64b064d6d80db60dac9614b6c19c5b39d90a4004750200083c0930d0368aa78d072b000012b05e6800004e8495800313011e22b400000a62c40062202a89fe26fa081f1d481380fb61509d6d8c0a57196b6c61415c65baccdb36c4a6b336db9262d6c342b112923109d804a486d519d001490eb8f0139d80e04a48f8976dbc0451d0369ca346ca729a3566e6e193b5a00000288b36f50c4e13b1b18d253c3138ce9b36e727096da6c97ab73938ce6ced1db9c9ca750c11008783e28ed2835cf521acf5008682e7a9bc8010d04850d7b4321a0e7a9bc8010b0400010b050c50061c088ac0bb28eed01c8d073d486b3d40212090c11008482c4006140a1808804b8505312eca3bb40189a0e7a9bc80107055000041c1431401830200004a84049897651dda0145cf521acf500828243044020a0b10018102000014943011009308e849897651dda01c75b6c35c12625d9477b950716db68e8e209312eca3bdca848e83103239471d86c661391c7850edb08440c8e51c761b1984e471e1c3a0051c761b19964505e688d018800c505639471d86c665914179e26809190a80c3066ec728e3b0d8ccb2282f02168062003041022c728e3b0d8ccb2282f061ad4b1ca38ec36332c8a0bc287443140194207b0ec732943b9e9106b03a31d86c66550dc79621ac17863b0d8ccaa1b8f3446b603413c31d86c66550dc79e26b6301613c31d86c66550dc7810b6d98d400649e54b09e3b56332a86e3cf1d0f00680872f03e4d00094f80f9340029100a700d11c028180d4101404715c104f80095cc0827c00575d940d0000f3f004b6a80079f80204715c104e80095cc08274006bb283468b50ba82f102ac5176d0d0833124284dc2360ad0d3312428edc2360a0cc490a13708e60200008cc0a0cc490a13708ef00b9a68bb091a000008c8200008c40ada28008c8200008e20200008ed008529a2ec64d020cc490a13708b82b434cc490a3b708b82833124284dc23780800022f02833124284dc23ac024dd29a2eca56d01400565066248509b846d01d000046d0106b694e26c1cfc03000159d6a06b694e25c3011db7a01a9ada5319ab86063b6c0003cbc014198921426e11e1000011e1100d6d288466ae1828fad56a442001128125657b6b694e21de1818ee748c90662485f09b8566748c9f041989217f26e1594e91920cc490be1370aa29d23241989217c26e15c520080446063241989214c26e1521a4dc7694e21de1828f19a80002b2c600d6f2f9c43bc3051cc026b7f4ce21de1828c402011451ada437c4b86063746a22a1f80465736a22a1f80465726a22a1f8046416d44542f008c9696a22a1f80465cad8834c61ce891590502e55a1a04198921426e115c0400011705066248509b846980568b9568d01066248509b845501000045414198921426e11a20145cab4d0833124284dc22980928000229808042ea84be018000ace8835124284dc22880d00201144057e1042ea8ce9c98410baa53b630d70e108205ea1ce808840022c3a9b010ba218cb4884002242000014452f042e88653b005d786745e230e74088af2e88652d8173d11e2f11873a16d140044604615e81461a0b434cc490a3b708840a0cc490a13708840a0cc490a13708bb00ac685b414004cc1314668f80c00051154ca834d24284dc23b0330080476057b58af80c000524000029200000a10ada0500142141a6921426e11c8198040239034dac5d1aada050014c4c2759ab6814005116deb4198921426e11704000045c10d16935809db6c02cda4825219d1b5b54003fc804000027881a02eb35b5b54003fb8074000026880422d60260d3490a13708b40cc02011681908bb998ceea03e8329a0000268be06000268813a0cae324198921709b84e6327c10662485f26e1390270e80dba059e06d34d9b18599cf0184b66ccc50ce780c2740833124284dc226c02bfa8681140f09f891a250834924284dc2360c802011b05f4374784fd49a000013c5f0300013c420d2490a13708c83200804641af0e20acd6396cf8060002b3a0d853c3882b35811d8c429e1df2159ac18e814e3882b358e4d6d80aa71c710566b022db0c529c71c4159ac08eb03e36aa75991ad822721bacd639347c06000288aa0032721bacd6045b37d0600029207dc8c9c86eb35831d6cc0464845dbacd60c5b6d800864845dbacd61474460a2d61a00001184056d14004610116340b68280098c08c28cd1f018000a22ab95a2af6715f018000a480000524000014a12da050014a100000a5834d9c5d0ca5b40a0028c2c3739ad05486b4d9c04d1e5367033a1955cd9c0ce610a7ae6ce0a747c0600028c2ca309ce6be830001421d1517b1267013f418000a6214b9499c0ceb2ad933819d80000136101e2b78819d6cc02d864ce025b33028c3267013a0305c26a889a82e011f812e8d44d43f008fc088fd8a6826674250000f460118a50a0f3fd4d000004f17c0c0004f10000f4201000009882000026302077c03000159d000009f080b85db6c03cad696e80001e6c0265d1408b14d6d800004c8402c56f5b6549d0e166edb0848e1604edb0045042c09d1f0300013a1a50000f220100cca6b63e6600026c2d41a332b63e66000264200000a22d26f336ed80fbfe6ef319d0237336b6c07ddfb7798ceb60172f93126b600ca18672f9352d8c0a50c3397c9a9d1f0300013104450b129a3e0300014212501895af8060002b2fa0c00053115277098b71f418000a220a4c23109db6f9980009908520ad8c4275b6033cb762d6d8f47cccdf109c13104df119d6d80ed8b4d6d980f21feef1196de9806b0ff77894ed980bcb0fa7c3b145831d026bff43400d7fe8d32808afa39a6bf993400002642f8180009908000009f0ddd9f4a4152db9900009e2695294abb3d024139db09d30000159278a6a59e8120823b052a6367a048208e814f67d290549adb184539f9e81209cb1998138e7e7a048208e81454fd290549a011b7167d0241396014b7167d024139d0f141a943429400008e825ad6d5a3400000930ada1400498400008d8254d6d424d02a884002320aec74d6d465492da05001498840022e0d163a6b6a33a008df26b6a52884002260c086fa562a0e7400000888248451a04420011e15d5284d341a8b6984096c420011618bdb4c20ce07fbb43162780e7404420011c65b4ba0632d834364b6d2e8194c820011932cb9c6e8194e85b4500119064507cab4342d4d61903d408b82a619015408b826f3ea848d3e06000278eaa51725bcfaa3269193e0a6191e550268c64a61918550268a32530c8c2a813618c96a6b0c8c7a813610b6d96f3ea94be060002720000272000013215b414004c849c552de7d529d355b414004f12364de7d529340d858d6d2f1fa872d948d6429bdc4c0863a6d6d5000ff04000089081a3252dee26041134d82742c94b7b89810c5a6c1660b252dee260451db60029a164a5bdc4c08e3a07722081321b4a07c3eee2210272340000930be0c00049841063eee22102089adc900009109504e0c31f77110810c5b9a00012c529e000052412a70c31f77110811475b1064e4fbb888408a2d80f870c9c9f77110811c7411bdc8820548d6c0645b77110813935b304296ddc44204116ccd80b2514b6ee2210218e80b44a06ce0a5605025128361000109405e145050457345a1b080008460200008b408000221809066248509b845a0457345a3400008420204198921409b84fc1f15707728824d000020f80a9410662485026e13d0400004f41908ee510ca74c0000567400000a3080004108055d410a58477288a68426a98451f2732881cec00000a62000103a0104504732ab61cce980000ace800001444000206c0212823993418738118a3e4e64d3a2863aa895a95b64a423a15d114a3260000a4a3260000a62d19300005185b646a411c0af1039d0cdb114611c0af10396000014c5b6438611c0af100474d531023be15e2072cdb110b03282a453ad9b022035f74865b3631480d7dd219d0203a9b049bab600008050080c40ea6c12a22d8000200c03a02fc1d4d8676c1957f0757ed94eb6009907536196db011cac86a2a0539d0512286800021502602c1228d000042604c295048a6b6600010d405a8210915b300008660200000a22d084849bb0092127e275b3000085e0210a06d6db00864829e8a675b0058aeeb4d6c0681d6add0cb6c308a50d616b814e7440a286800021e0805b0a28d000043417280c28a6ca7800014455000009d0800041f0125020851529e0000524000029200001361000083a02000014c44198921404dc2988a10a2e800004c84c60c30a6b00742418502758049e936d6d80001054040b2526c27494009bd2d35a7000027880a83ce6e90cb4e00004d16825a3ce6e914e012750724dc65b8d201c7599b3247ba6e32dc6900a26b3366d1c7ba6e32dc6900e2db60db642a38ee971ab8c401c0b1d01306800020180842c4282161a00008020200008f8200008bc09066248509b847c10b1a328450439229a00000990800004f8483312428137099086b649ad65660400278b9998921409b84f12965b49013b4c5941ac9033b36c9394bac04eb606fc49a69b06833124284dc2220b20b7f24096c1a0cc490a13708f0b7416fe4813a050c29a69a8152d0c2812a226895da1850670d8c49d65ca1419d0101ac30a0cb022ac15867c0539d00004060411b286b00866ca343032371b69a1ea092ee3612db0d0e59771b19c36d4b2a294d94e86044969346c658c524b49a3633a0000818220ca1a004819468014f0369a1a8291ee79bc32951168473ccb27861ce012a70cb06ec9e1818e80490b964f0c396b30b87242e593c3011d808d092172c9e1808e94280b0524c1a000101810000040901419892144dc20480cc36959c53118bc51b08e0001261684700009282621578a6aa0000488580000918262495e6a9308e00012c5a11c0002420989192bc09d336c341c0de04b36d94a381bc09d01108d346b4238000488411108d34d67ca1c0004b1313a4a134096b423800049131272509a0ce6620329284d0a7400548534686044259a45064d0c624e4b348a14b41147272914039cc451c9b85228008e809b4a0d6615369435c8a6243dad1acac22b6c9487b5a6c6580002642d19600009f0b6c8d1c1ad04b400004f16000013a16d9271c1ad0ceb36db6e93c7186b453b310e3ec618d01cebd4c4841056864d66d8692c2082b452cdb652cb0820ad14eb84700009626dc25ef6864d0c60cb097bda296d9b0cb2504bb9a039d006b5ed048d1811af5af6864d18c3c57ad7b452db40a454575aed01ce620ca8b295da039d12e941a18a974a1a0054eeb46b00455d33a0935b3067cc574ce865b068b1e2ba67453b6db6c6e18688b199d039db15e14594efe80d20cc490a9b83a415a1a662485edc1d2080007340951258e99f520680007382000396056da001ce080794acf33e08834419892153707282b434cc490bdb839410000e48116c4794acf33e288681c80038e04950596c4794acf33e388d0410007140ba0a0004b13a1596c4794acf33e489a0422e7a0cc490be9b84913c10070c0a2dc525a2394db983c16283dd141989217d37094a208038204f531c525a2394db983c1a3a0596c47948ce799f24468056a4b4472937730782c4d013ae292d11ca4ddcc1e0d16807238a4b4472937730783c61a8e292d11ca4ddcc1e00874029a7c480d0155a503402b7ab5a0d0061f6d090d004dc3eda323400cadc3eda526aa010a115b0ba683952509280005240528456c2e9a0e740548456c2e9a0116c318a8e48456c2e9a031d015280d02e54a0681b255a0d01232c95090d024ecb2546468050cecb254a4d7ce2000288c66f74a08331242fe9b851194dee8c10662485fd370a2254250347c23b392a1cbe6b6c5400526337ba505a1a662485ffb70a4ca6f7460b434cc490bff6e1492da050014916d02800a62059ffc23b392a023adb017c23b259950116d8604c9df08ec966540c7400167e11d9c911808b4046f847672446063b600fa37c23aa7623031d0092f5fa01a010e5afbd901b182b502a480a086599d63cf720680007c202d760007b300b5d8001e8e009ae419892179b83d980424f966758f3c220d0000f7c040003d88040003d140120cc490a4dc1ec4021ffe599d63cf188680007ba02d760007af00b5d8001e86009ae419892179b83d78043effe599d63cf288d84a80004f875e54857c0007b60390af2000f5a01799892149b83d6804431bbff966758f3ce26c1f28f80009d0be2a00027420000268be2a0002670318000f6405f1500013b81890007ab00be28331242a937099c0c4cc490a4dc1eac0225286effe599d63cf48a12a00013610000139000013610000132817c0007ae02000027502f2000f52014198921409b84ca05e66248526e0f5201266f06effe599d63cf48ebe2a00026424b193e0d77e00098c0c1d8001ea80c64f835df80027302d7438003d3806327c1ae41989217f9b84c605ae819892179b83d380494f8fbff966758f3d226c1f28f80009e309500009e3183e4d77e0009840c9d8001e980c60f935df80027102d74b8003d2806307c9ae41989217f9b84c205ae919892179b83d280486ee2b5f15000134400004d18c9f06bbf0004fc183b0003d1018c9f06bbf0004de05ae870007a300c64f835c8331242ff3709f82d740cc490bcdc1e8c02229ee6c2540002720000272000027a0800009b40bc8003d08050662485026e13d05e66248526e0f42011d31a6027495c60003cd017c540004d605b64a9f1e69a0000278800009c82000026902f2000f3a014198921409b84e41799892149b83ce804649f3c096800009a2e30001e480be2a00026702db24249f3c1984e51f0001396db6dcac31caf9e14eb2b93b0003c5016db21478a6aa00002642df15000130816d9358f35480000a4d200004f16db6c9a3ac7813a000026899b6c80d23c096db63941a47833adb6c71479a6b6db1c228f025adb6db73a61147833b6db7095be28f0675b8c0007cc0be2a0002620c48003c28041f61eb69adeb18000f8817c540004f8624001e0c0214906ac12848a00015900000a23af8000f78179000781009e66248526e0f0201394906ac33b6db30892927e3ac53ad51ae419892179b83fd013370035adac000029284940002926b90662485e6e0fec04cdd00d6b6eb1ae419892179b83f90136c6abab04b6db664c4f55d5867612a00013d0797457c00078c0bc8003f501799892149b83f50151f3b4d8494000288aa000027424b18000f081043143a704a1250000a48000052400004d840000298c60003fc120cc490a026e14c4518a1d3827400004c85520cc490a026e144430c08e9c32db66053a43023a714eb6e680002688caa285053865b6db6ccfd68a1414e29d0312906729ac04198921409b84f1652bc61954452c0c0000268e86ae30cac40e73609ab8c32af00823a0230cacaad49adb0ae30ca942c72d80105d718654a160475b8c0007e261efe3d9d5881c9adb66d8da97c7b3ab10045b366db23924be3d9d588063a982e7029066248526e0f4c043c0d6bb0003d1016bb0003f2804d720cc490bcdc1e88087837c56857900079e02f331242937079e0221e1af835de0008e82f835de0008ac0b5d0e000f3405f06b90662485f9b847416ba0662485e6e0f34048cc6b280002360800022902f2000f2c05066248509b846c1799892149b83cb011d314d9c0000990c6780002642f835de0008c82f835de00089c0b5d0e000f2405f06b90662485f9b846416ba0662485e6e0f240468699adb6f835c8331242fcdc22e0a0cc490a13708b82d720cc490bcdc1e380a0cc490a4dc1e380b55609e14c04edb6d7600078a020001e2808899e19c56676db6d76000786020001e1808429e1440133adf06bbc0011f05b630344d35b6db65495823051012db6db20cc490a026e1494198921404dc298a12b1828819d6db6c44c60ca2b32db6db076306515a9d6db6d8428c13c0132f5b6d85d8c13c015380c3a305250009cebc8003e204f33124293707c409eb286833701aca34db024afada6b2a19b1aaeac12db66ba1c001e90200001490c49eabab0ceb0cc6a095ac32db6666e53c254670023af2000f181799892149b83c606c3462b5d0e000f08135d0331242f370784091b1aca00002420b5d0e000ff04d740cc490bcdc1fe08b35b1ae419892179b83f4132a41dc56d8d760007d8220cc490a026e14965257b9bad9ae419892179b83e410166bd6d9b5d8001ee08102a5856275b6c11b114d6db30e4b135b66ccc825258813ad7438003f85ae819892179b83f860a28d6d4360a29ada327c1aefc00134439f30a6b6db187c9f30a04ec7c29a6b03b4cf8a04b60a34cf8a04eb5d8001e540206c36d5a06d428304555bd4a41a000109816bb0003c88040c3b096bba804435b78503207e1d84b5dd40a235b185000024d02081f87612d7750289af894000528400004c20694e2d8a4703f0ec25aeea0716800000a48257578e9c0fc3b096bba82468e0951a701b30d85556500163a701f0d8555690b02c7e228000acb400000a1821a701f0d855563002163b00d380f86c2a62b18010d1d6d872b550381f876108ebba8245b60000014a16800005110a701f0d844d56500163b6cc1629c07c3611355a42c0d1d004a030c1e8ff97804516d80a8c307a3fe5e011c74004030c1e8f2bb2062a01860f4795d9031d6c35d8001f88088c307a3cb6a818b6db1b4c000fbc074d7230c1e8f2daa0a3b00371860f4796d5071d6c0e8307a30dd10044d6d821c307a30dd100c5eb6d563521470c1e8c3744051db0428630c1e8c3744071c1b329f7183d186e880e328600042630c00084c1000212e8600042417e31dfa3680223761415e0d3850000864083c34000044a0422b4538d14a6cb0003d9019002012b053238a68000013613658001eb80eb200402520c671cd6c0000930e8cb98e0276d8a61905501e9808973c454675b60306608a025b618a0cc11404ce580008b82940004120503c734d60403251ad80291969adb06ab9d1d23212db0729e0000525c9f31d23233ad8518728c8cb6c196e630e51929d6c0d6a34d8576bd34db02d5ae2b12db06a25a7f4b216047405a706504868350ce0ca191adb5661867065149adb0d93d8411c1280e5b61b39b6104704a00475b6c0a0411c15990e4d6db026104705664045bd6cd9a4153082382b32063b0d0254c6f9c1599031d714b06b1ae7f8004141212286b1ae7f80040c1000081826552893468000002442417949024d36db658001fa0c8010096296faf2920cb000000491d1cbebca485386325e5fb94700273a02574ac48d6cd859395d2b326b66c76e9cae95a96db3212ae9943642c08e81e32506b019ccb435b61f9cc848d6c6c95efce6464d6c6d537bf399296f5b36ce91493df38c873b6d14519ef9c64047428149b0f109034f8000f06010ac279ec710720d3e0003c08051050fe13cf63880443611c0002520c8a0001ff80d428217fe13cf63880c46c23800049c1000024e080007fa0200004a6048331242826e129810b3653c0000a22a928000125069445042e62a53847c00029308980005240000298c23800048c1844c00028c30898000538508a0cc490a626e14e108d4f3375c23800048416cc4d9fa66b000025c2000014c4055be9809d6c0000950b30a0b135b8470000930b30a9058813af9c38000910be50e00024420b38b35c2380004b16624a99c5813a300002488169126b6db042a691204eb30868a3795456624c68a692800009d0800009982cc3d634d6c0000298b556641cb58d027600001444072dfd9a0cedb666412e3c9a0ceb30a31c6812e88000272331d238c71a0ceb31231a69ad98150e8cd025b360a21d19a04eb3608c3a34d35b308f3a6812db3315613ce9a0ceb6053ca35b7ca6192794d6d92800009d0988ad3dadb6d9aab04b58782688b6065ac8d599a4b6032d61a02675b6c11dfd8f04b6d98a3587909cbbc011d6c216e1397781c9ad950ac5b84e5de008b6c07ccac5b84e5de018eb602b58b709cbd590316db60f072dd09cbd59031d07786b8a0f1a4bcae51900024a09873a629a0000278c6580002742e4200048c130e89699a9a2000026c3ae51900024209873ca9809e420004b84c51cb2da04e9ca320004a84c3034cd34e420004984c38c14c04b66d8673c60a6067611c0002588346bcd34e42000491043963bc09708cf40009498a4963bc09d1140763451a00004b8494071c69a6800009e2cc28c71a04b6d9b6903f18e3419db36098fc63a12b53ac0553be68126b3052cef9a0cb6d8ccd909451df280e39d0d08d346b314b09a049a66173b2c26832db1b0676bb2c26853a151281b10a088115544320d000083c090662485137083c08b0da538b010008340a06624851370834091b1b08e0001261423800049418880041605133124289b84160483cd540000910800009183010008240a0662485137082408bc8aa4c2380004b1423800048418880040e05133124289b840e0448fc9badb0228ec4d6d8c51c7626e810d146a11c000244204868a69f28700012c4137ac69ad4238000491029eb1a04c0cb58d06779602001070606624851370838305146800012a101d0514d000024c3a80b98535b940001221685a9730a04ed4b8821419d00acb4e2812d80b54969c5067425614d1ad811030d628326b6314a0c358a14b6d9b320514109628073a16b28358c25aca1ac63810d58246b6cd990043560935b66cd8d410d5865b412ea086ac53b6db1eba42aa08c89b1d11db6d8cb4a1c41191363a63a53e039ab0009a70029b4c16490006f3200a53e039a90008020d28005e001a4e600a35800d0970034000a9bc004ff500686540167f500d5b6800702c0082c02a520158202a6b00145fea0356da001c0900200038120040003a4e005090c01d27002c101534800dfea068b69400423018c14001533800cd029fea0d7c14b814004210114683101ac6800bbff50d000045d0173d800117404b8140041f01230600358b0017fea3473c60004c1010414424060116a801000045aa004000211c021fd4d356a8ca0e58014216ad528c1cb00284273c3000288aab6814005085090c01d1d0024a128a02783001487f56ad519410972f00a62d5aa518212e5e014c4e7a12186014942400c0292b6a12056014c4000746c00a12006014c424809e040050234ffba6ad519410972f00a22d5aa518212e5e01444b6a1205601444000746400a120060144412404efe002f18fff5090c01d17002001c0efc4ea3260000a18262850aa5c618c008a20216d8c8c000154558d1800028208a01000506059688003bd4012609858c8c000159d8d1800029c22804001408114b9b29187f0022680c0f26375328424300743c00b4945013ba80080b263763460000a308a01000534154e5f20c89db66a4e865f20c998c8c000159d8d180002988a2000eeb005c28d1bb49000110c063260000a22d274b14d009d5aa32839600514116d5465072c00a4a3260000a48d6e19bbad2b6a6ae30d60047e04c55b4a002008092938aa22000014616d4d5c61ac008f40800005041d5b4a0021f022de9cdd8251404eca0022f6ebc27756d4d5c61ac008e4082929cd6cda2865253813b6c0000292cc8929234326741b30414a9cd6cda0414b381386c11a27947015939d0549400073c400a9438d267f89525cf0c000a4800005310001cef00200000a308a0d267f89d00000e7680103bb1cff32d8297184b00227027a000e7580178eec73fd4e80052077fe657d2077fea74001499cac99686ec693395953831241315939d000011b049452e30960046c1e528a8af4a6800008c8200002788a5c612c008c820000274284803009d0800004cc156e7ad684e00011705479773d09f28b89e8ce800008982297184b00226088c5eb4d009c0002220930a63e84a700008f0a98531f427400004684297184b002342d6a77ad34013800045849cf27f425ccd00201b4f1547d29d01e8003996005e84a600e65801a7deb4d00475c7fd094b571ff4662f85800ea7005f03001d4e0097028008488bac5a1aa7aec00752802a72ec007528021fb5068b6d000ea3005a14432413b121a2a0bb001d4200b60a5cb0022b02d829684cbc022b02470b19209da91bca2db4003a7c010000452050901804520431632413b526ce00004e8633c00013a11505d800e9d005b052e580113816c14b4265e01138117e28c9086c72a72ec0074d802b75000e9b00750900180564aeaf35be28c9086c08d3d76003a64015be80074c80239e0c000aa2845be28c999a6c18f2000e5a8017212980396a004d6f8a327629b063a055e61b78cd582626de53a1b052e58011b05b052d09978046c129d2f69a251cf0c000a08222909018044c60040001131801000082a022974bc25a750300029c20abb974ba5e334f5d800e8b0056fa001d16008651e1a0014a16b974ba5e53c12e974bca740aa12006014449ca5324bc6519b60a5d9600526336c14b426cbc029246cf4a649794eb1b3024529ab9af2966d8c8daa53acc3c1ce82a0549e1b78ca810001490368693c36f29d00152eb136f296db19b128a026fd00148192e9135e0e74541760039dc0109d868a82ec0073a803e28c1559a3632c00013705c516da001ce6008c2ab34d5432a12180391e004e5071fc5ac09524000005085cf0c000a10a12180391a00400000a508507f16b02746ae7860005310093a8b5832d8a04000511684fb64ea2d614d0200029271ed3515600e74d82df400399c013d094c01c850029f8a3a30cb614e5d800e6500406e9fc51d18a74001fc5443265a13cdfe2a2195387bf8b103273a1b0000101810c45341b42430071e40081215b135b3026bebc409d021670c091a1cf180013e1e5212030088a400800021608db5326a8572682a4a24dfb6a64d50a11464d8296e5801498c9b052dcb0029888c08fdb5326a8518e80231fb48d326a8518b0d9d3180013c409463f691a64d50a51d01bf6dfcc9aa14628c23f6dfcc9aa14a3a3501db451b3542844d09880009a207c2b6d146cd50a314c40004e411e2b6d146cd50a51d6c03b6a71366a85189ad86c4276da9c4d9aa14a2db0d88491db6a71366a8538e8a29905e2052160d0000103056d280082e02b6a12560105c056d280086f0088f0d00002020800020a80a1206010540400021b4024ac51a000021c2b69400413015b5092b0082602b694004358048eab34d00aa12006014444af53bb5812e786000525cf42430c029273c3000298b8e79ddac19d0010e77611219524a99dd8448a74039000712400b9094c01c49002a77690219453ceed20453a05054240c02028093328342da500100c056d424ac020180933286831530a89dd9b4688456dca002420c22b6a1395804841422b6e50012881959f766126aa00000970a1201804b84000049e064b3eecc65480000a4ca98000149108adb94004a86115b509cac025428456dca0024d03384a7dd98ce88456dca0024c308ada84e56012612031cfbb3294a908adb72800aa3aac22b6a13958048850900c02442e7830002b8eab6a1256010b8142430070dc00a1206010b8104828231d7130732a422b6a1372b00aca1200300ac8d800070d4008104a0be675c4c023245b3000084c09899941cc3033b708adb94004a4000094ada500108810001c310020001088103ccb88382741018a3408a422b6e50012f065018a6928000013e12115b7280096833a8335ae7830002b2b6a125601048142430070a400a12060104812a2425d41813b6000026c2c00010381032ea7e30cdb5092b008140a12180384a00404baa91933a1b5b5092b0080c0b02446883025b5b5092b008040b3404e344183381b193138d15232a740cf8334d155b5092b008582848600e0d8014240c02160894382a7c30254973c3000292b6a1256010905090c01c19002848180424100000531140a9f0c09d0848600e0b8010054fbf18658051094c01c1500295994f7fe301ce8848600e0980100a9fa464cb014425300704400a56653df483273a09e4a34ca075f253400002642e78c0009908281796b4aa24a09c827624aba9e433b183101a3780081a584f8acca66f942c4076500c5f285880eca017ca06203b2804b7ca16203b28054f942c40765008a2866940b5b383134442ada50010320121b102d068000107810834d882321a000020d02e2ada500102a0121ec732208723412839508a10f63991040c4d0000027881cf180013a143f9421ec73220828a6886800004d848ef9421ec73220838d17ca10f63fa71041c7400a5def049a0052cbbde196c0474f2babc33a01c84a600eed0054b281049a00229659408654f2cb28114e8052bd795ad1a00e798001261739f95a1268a80000048854b3f2b4654901cf3000258a8e59f95a53ac0424b3ee0ad296c0458a3ae08d073a014a4ed091a00453ca4ed1934014b3ca4ed296804e1451c51368398528a38a26d008e81c1499941a150a88cca1a2c50000233033eb368d0000094824a000100405090c01d9600b943843eb30934000024e0800009e2e78c0009e200010f81424300764802000013a101387d6632d81cf18001345af32a70facca79e30002724a984f0d9839d19090c01d86008084d5f98c9a007a129803b040149c26afcca5b009a61347a60e74000024c20087d3264c9a0d4151387d32654a88b44da617464c9cecc0eb70e61046f26431a4f000094ca780004a6680004a613c0002520a4b65cc9952d6c04cc69b000081c0a940cd6cd41e7159b06daf2df39bb600ef280827400ce1a335828e1a3375b02b2a6b6c02af36b11912db00e786000525c9fb588c99d6c01b44a73265b0115f6848dc9939d081fcb43581d03f968d6c103f969a02a1dc3f2096c1755dc3f219d06c06e1df1932db6035ea77072993273274e30f101d780cdd28c3c4075e0201cda127b9b11d9147402d283406f756b4369402ead68d4a000093080b87f2ead19352800024422a0a53f975694a500004b11184e4b6a13e5601490c229f9746839d4a000092201ca7ae5a32d980000948729653d72d29d09425dd5a12342115b509cac0258881bd7756949a601cc60bd7d8268045980743860bd7d82680c740ae32b42ac5d8311a603a3a57195a1562ec389a6c08a3a57195a1562ec48b6db0db5e28a3c8e35d05b16c058ed802a28f238d7c1ac5b0163a0583428a42c34360a5cb002260b60a5a132f0089828d0aacd129e0000511d0000088828480c0222090ad8b5832686c14b96004785b052d09978047852116b024d00aa12006014444af4285ac0973c3000292e7a12186014939e180014c5c708a16b06740043142c22432a49462858448a7403900072b802e42530072b802850b4810ca28450b48114e813579434a1412f28d94000121811ca45e535995012a1472f6b3000005240e786000531438471784eb300873fbc25980508e7f78ce8039094c01c8a00ad446f096011508abc8de53a0979449d35ed342326c14be58013c6326c14be58013a1119a935e12d00000268800009b0873ea4d78cec0873c68935e53b28e00012a1038d35e126a51c00024c2008d1469af194a380004884028d1469af19d03338d99cdd7e1bca053c4d0023b0ce3667375f86f281408547619c6cce6ebf0de502810e82047b3ed6f4ff50a911a1b4243007158020489389d9ed7e1bca05344d0da1218038a4013500d2713b3dafc37940a78b6d81b5e54349c4ecf6bf0de502810ec032a1a4e2767b5e846f281418740064349c4ecf6bf0de10c2810b0521a4e2767b5f86f0861408743e02a12180387c016080a184006e035540a00050be002381a7a0007d3008a33d880dc280176c1a8c0a7a0007d100907b001b83003b0d0d051090180466804000119a010c6d2890800122c042144c2c3e6800009b0c22c00026c224200048901000013f04000009c40bfb15b088c0002a8ab34000132101ab5d2fb3668000278802ae0cbd809a200009a2008c4a1ee0268800027201389598404e89080012f810385f54537565728192d535480000a23410000a1085008002943a23c72aa0268200014c58673d3955033a01818d5012d86d3831aa0674005d2c78812a6963c409d00174b4d604a9a5a6b027448400092c0869229b0898000531d40656e6324d4226000144400002889a000001421d3e24809850c00029218469c99c9033a06c5d0ed2404b03635c61da4819d0332b92025a234ecae4819d801a134d95c9053b08b00009b0b283bb14d561360001321010efdd9aa4c22600014984d80004f100f3ffd813b09b00009a206f83ef604b6379c1f7b0674940a5dd9a6cd00004f1036968d7ec096b60001e340273ae35fb066720d8d2b8d71ccca741b55c9c409340d89655c9c4196c3623a99572710a7611c00025e0f8a4c2886f4a3611c00025a0800012d04000025102848060128811a7dbd0934d4848018050c131451a7dbd196804bc31a7dbd29ef0869ec741ceca7800014455844c00028424a212018049204094501293800a4469d63fd294a684e01805250900300a4c22849818053142400c02988000048e040920252500141d8d3587f41ceb60000122810c4c8c94ac3fa0e508980005240000292212018048604607464a561fd008eb60312404a3e0031234ee99fd072db6000024c20ba34ee99fd008eaa000004b41024634fb7bfa952653c0000a48000012b040a18dd2ffcce80000129040476dd2ffd4a8100049c10cdd3efa0f7c73a28a84806012504edaf68d06a304daf0934006d2826d78cb5f2826d794eb7ab31b251404a16002900bd76f1935b42401804d166364901284800a0b20bd76f296db6d9b6a56417aede53adb06c32089cddbca4d66306c2266ebc1cb6c1b64c7c113375e0e7416284a28093fc005231a000002520b944a28093f40044314d1b54000049c10a3866b60000052455c61809d844c000288aa00000264208f51a096db850c000292036cf1ea3433adb6047fea6865b6602f8ffd4d14eb6074ace9adb00a96d21912db0d12fb690c99d9a1be90e90ca9db6cd8b3c90ea263273a007f51a0010dff4d6d80d92863f12db18524a18fc4e821203008b40b428626de121a010a04cbcf89b7948d0000025e0808bb3551aa5c1cf1ec00a22012cf791529e000052494daa5c1cfdec00a48129e000053193a7f26e8006e9699aa3a5a66e8012eede9ad00d4f7e81388f383d9abc53a00363229a00d84c9ad575250000f704872c26409d9cb08d2c19d52e0e787b002b26d7073f6003cc12c9610e4433b1725852b319e5c04c32c2a578ce81948a3401b2914d00d4549ad424006015920e54548132545caf198080581d1c0f60800bce8e07b04005c74703d82002d3a381ec100142430071602b3a381ec1001128a024b10011fbdf36cfb90d685229281a0000f58178a1101375a4641a0000f481000043414240c021a0881e85b5241c86810900c024f9002f900a15387a16d490188d04a84818042412121803810131425140494e00291b5d4e1e85b5240e26842401804f1000083820001df02848030098821240494a002831daea70f42da920914d14240c020a09090c01dd02000027c2d128a024a300107056b538e8754480163b0f8000ff05090060139000013948b82b5a9c743aa3c241a3a000020208041daea70f4291d490489a5411ad6a71d0c9a89002c59810890d6b53f864d4480163a6c183ef5ffe9180116d8313031ebffd230023a000010c400039e040a4b7dfb5fa934003cbffda3e3942400039604131317ffb47c73a0000fa1088e4b41a3e0003d84223f192090d00001c502050bf192191a04900070c091cac2fc648a4d604900070409aaa85f192072db600d0aaaa17c648023a8483007f0f28e8940d5a9cd4277803e856a7376003e8465e8b41a041c6ba2090d62d4e6ec007909090c01ce0800079084a28091f40059a0152618d74432358b539a84ef007e20001ca0a120c01f88490123d800a12018049960050938635d1149a010900c024c9002000049920040a98435e20729f254c21af1004740d1ffa06803d145f89068075a28bf321a001fad145fa91a014fd68c4f8e4d3021324fd68c4f8116c0a4c93f5a313e047461d3c0f3b8008d4050686b8480d2daa001e9402940a44533435ca40d2da50010540550500054fc008dc66d1dc39068b814004130114683101a65002fd1dc66d1dc044362f82c0079f008b814004110123060034c60074d1dc66d1dc0c46b56a9461cb0026102d5aa32872c009840b9410ae85128a0245d001580a68ee3368ee0a26b56a9461cb0027e0b56a8ca1cb0027e0800004e84000027e0ada0a0027e0800004f6044a280916c0042614d1dc66d1dc1c5ab54a3039600565ab5465039600565ab54e30e58013d04d9880009b0ada02800accc10004f4112a8e342e8d5aa91872c009d825040004c8680800276085c1be26ead548c396004e411a3aade20276d9452c16004dc113c56f1033ab55230e580135045040004e540400135049c2bc26e8006329ad5aa518396005116ad51941cb00288854a52fe32b56a9460e5801496ad51941cb0029200000292b68140052400000a30a8f8cba22f82c007890095106b1b5400800a486f49a4609d6c00002170247058c12d806da416304ec6728212fc01e040329c6084bf00781008b9b5097600f02019a124c01e04027fb8dad5aa929c6084fbf009cb56aa46728213efc027252684893009cd1736a122ec0272002f51827632c00013104450128a0243d0010b4a68544a01695b1408000a4a8010014c49fc25add360b7a8007ee026dd6b5b6027f304ded19d117c16003f3012dea001f980839ab02d45f05800fc4074b7a8007e2020ed158213b6006d580ab04674d401cd6b4d6c73100013442f022b35a32d8e62000272c53022b35a33ad8d8fbded0935b66c2a9a2bbded296d9b62b4d29b5cd073a001654d356a9460e58014216ad51941cb00284317c16003df0154956f5000f7c042dd956ad528c1cb00298b56a8ca0e58014c62f82c007ba02000014900000a62b6814005315bd4003dd011476574d5aa518396005116ad51941cb00288c5f05800f6c0555b40a00288adea001ed8086556754d51464b6602c8a3aa85b54003d70116d28008109a8a325f10164316d8000014902d7aa28c97c40591475b60d21351464be202c8a2cdb606b093514648402c8a3aa7ad6003cf0105835b0ab6a80079a022161a30a6c14b960047205505ac007960222e36500004820400008dc0adaa001e480894b36700004bc1000025e09b052e58011a815416b001e380a326c14be58013c5388ad82972c008cc08000233020d7a57c4dd82972c008c4080001188115789f84e800012904d82972c008bc094a8b4a686c14b960045a040d5ea496b5b052e58011581d000000288a8491684ed800009e200847015a33a1b052e5801138105b88da12db31b452e58011281a0800225024e87711b4674d4014d6b4d62620002688464e4d684b62620002721493935a13ad80b7bda126b6d81be66f7b465b6d81db99bded29d0e526228d06c14b4b00254282b788126b60d9abd462b78832d9a360000051150c62b78853b6c60480862ec23c073ad80a315bc5f94b6d8da2972c008b0d040011611b8218bb88f839d04065ad1ac308a1047b3ed7147fb12268300b8209d9ed6205eb0162cc30ac670413b3dac40bd603474b6a800798211f6b6d5fd8110d095505ac007882220f67dadb57f61446800004b10454d75880e3a01430f67dadb57f61c4d61340002488477c61ecfb5b6afec48b09a0001290a6f8c3d9f6b6d5fd891d031ec25dadb57f61c46b03118c3d84bb5b6afec489a6062450c3b0adaf547ac058b0339bd030ec2b6bd51eb0163ac82800149d00230347a0007ae02519ec406e18028b8347a0007aa0241ec006e080370d91434283416131a000049c1847000093820000092c08000024580c9e29aac22600014212594000125040e56e473cd52653847c000298ca7800014c67000048c10253c0000a50b5ed8cf013a4a0000908201970f19e0253800025c20253c0000a10e9478cf033ae700004a85808f7c33c04a500004987406bdf0cf0338cd9def8609a0a746025e347d025a300f7c68fa0cec06369c78d1f429d0150b168a369580e190ad34d00001361d580f570da04bd66c0003ea04b72d70da0cece5ae106b0a75816796d02586d90e39e5b419d19b6434eb4d3466db36e7b409607256e7b419d00e6946a11600013e1e50714344d29a84580004e8400004e8425000004d4100ca6b5bd54000029880007840a465643413310412b23398cec04ac8ede33a00191fb4259b84d80004e402c9d91fb46759b02d6735a6b6d9b6d9db966682586804fcb33433b30ccfcb37ed29d000e7674d3600b19333225b0353b64ccc99db60376c5986c2ab208ec2380004915423f28f94f800094be51e000252f943800094c2580004a6126bfa0009480d2fdef9b894927c1d6203b2062f83ac407640bdb075880ec8103c36be6e2523435250352143a1bad2120dd140002070221bad2121a0000236081455b375a4246800008c8252800002460b375a424d0000013616a4286eb48cb40867c50dd6929cbf941b5241ce800c6fbe79fa96db0197637fef0f8e7580847df046864d6c04adf7c11a296cd802414b7fe11a073a037cf7e123580867ef7e12527275880e9067193ac4074833849d6203a419be4eb101d2080f5c2b7f19680443fbda1a06485fbc1234038617ef0c9ad802d7e185fbc52d8074afc30bf78a7416b2834090deb6868252dd6091ad801221a5bac3269b00224e1a5bac52db6005f14c24b6b01ce833754a480d1e0a450290914cdd52d20680001e68096d5000f8601218f319b6a0a110680003cb0116140003e0804ba3cc66da828c4340000f2404f82dba8008a40adaa001efc025be8f319b6a0a511a004568a8456fa3cc66da829c4d00000027c24a000013b051456fa3cc66da82a453a11a151452da3908daa014b18c1f25b4f5001597c450001598c9f05b4f500159d0051452da3908da20614d1db6450003fe043d28a296d1a9846d1030a78e800a8a5b4727936a8052c5183e4b69ea002b2f88a0002b3193e0b69ea002b3a016514b68e4f26d500a68e30236ca0868d4cf26d500a68e80195d12093509280005117ca305b5ea00288aaf82dba8008a8200008a820789657448650928000525f28c16d7a800a480000526327c16d7a800a4be0b6ea002260800022608282595d1219d366342cb2cbb92296db24d5000f7813611e28a2ae481cecd800011a10403c5467d12073a0032ca041268054b72ca04329af6e59408a7400372be14114b6d814adcaf850453a0000784096d5000f2e012fea1a1c50156ffa3448400092820facd67e24d09521000246085d59acfccb40000024208acccbab359fa99fb56560f8e655594809f1ceb6000004984d66692d9acfd4b5b000002442000005113d4979583e39db6d811fa70979985fe0c7400a4bca404f8e59810dd4979fa409f063a00c225f891a6c7a0007e21063844bf32698084963844bf52d80a4963844bf53a150526650342daa001e980933283436150d99434e141f05b750011c8144f6cda365000048a0432800011b8171f6cc24d9c000121810000243022327c16df50013213e0b6ea0023502fa8a9ca347c16dfd4005663350000566748c9f05b7f500159d8c9f05b7d4004f1000013c56d5000f24040003c9012a1c13f536327c16df500134400004d16b6a80078e02d0274d0813b6011338a54326758e53e0b6ea0022d02f194d6daa64ace709b1b5b729e0000524e53c0000a62ce5694c8c13ac2a4a6946096d998929a694619d6d09500009a20f37d1825b6c60aa9cdf4619d6dab3223b8da6b6e327c16df5001344cc87b9d8c12db3661f27dcec619d60a5763049adb182c8a57630cb6d9b11ce8a576314e8636228d0c60bf88126b7ab6d99438460bf8832d800005116f5b000005084056305fc429db6db02a307e907039d6d9502305f3e10a5b1800000a482a307ef08039d6c0226305f5c32a5b60143182fae1953a0ed9434074b651aa504077360935b06a87183b9b0cb61a00000a22e38c1dcd8a76d81b150c306215b039d6c18c922f6ecf811601d030c922fcbcb8728eb6cd9b0c0e0826ecf8e4d6d9b36c1138209bb3e045b6cd99195138209bb3e0c742c0d027b4a0d0315a1dad0d04a02876b468484000962093586d049a12100024884d7586d0cb6d800001290a65d7586d14e80618c9048d6021ff0c64864d66c0aff8632452db2518516df2800a54087c8adf043240e740ee145b0486b0305f8516c5235b00083f0a3b03935b660b93083f0a3b004586806d3083f0a2b780a3b6c030ed3083f0a2b2a4071d05987d8903410b5cc3ecc8372141121d730fb521b1800046e0438a50eb987da91b2800046a0400011a81108b5ea5f58012504c20554c3d8e4d00d54a847040aa987b022a23a00000a30a18e0815530f60c631c1020a730f61474004e0817eb30f60c519a80002b309ca2d7a96fac00acec22d7a97d60049840000930810031c102fd661ec28c22d7a97d6004884000091080473d6b8914e800672c0412d2cce580867338a0a08a74000110811ca6b4a343501465ad35b261000268842af19684b6c0000027214f2bc65a33ad80471bb424d6c03ec238de3da96cc0a58471bc7b53a12806ab5a3592100025884385ada126b64840009220f585ada32db6000004a42897585ada53ad8065bb4246b6c0dab32dda326b6d82aeb32dda52d9b684052cb19db41cecc114b240aa6839d0b0a43c50d0d7a96ac008a40986d9e048d6f95af52d58011381000044e04d1438421b678326b600002742d7a96ac008940ea0000894080000276080ac21b67852d00000272080aa843dbc039aa843d9448023ad9b015087b3870396db7ad93e75421ece241d31db6db394ea843d9c483aa3ad7a96ac008c824a00008c83ca0421b6682149ada61000278b6212a10f6d08072cd9b000004d16a4ed5087b68400476c036142072e96fb8aced0a043ad8c242072e93a9c567685344d6d8c237040e5d27538aced0a78b6c639af01039749d4e2b3b429e3a0010881892d38ace930a589a0011040c4969c5674985345bd00282081892d38ace930a78ede8350a082072e969c5674985021d8308d413c21cba5a7119dd2614287418c2cf4638eefd15221ac6110ec624b4662b3b429a234180a8763125a33159da14f13598c2a9943b1892d198aced0a042cc66529943b1892d198aced0a043a1c03443c068759a50349050cfcd68361000101c05d0c00080e02232f9a090d0424030090602182865f34123507ba2b6994fb1026c2e8140009b0c22e7ada653ec409b0b2a614128a027c40148c597cd0c9a83dd15b4c84a9f7a04c85d0424a1804c861173d6d3212a7de8132142401804c8484803009c40824809ef005036e2cbe68a507ba2b6994fb10278ba05000278c22e7ada653ec409e20000278800004de04d128a027b401039a8b3f681cfc450001597460f5b4ca1f62056760f74d6d329f6204d13a65000268930200136813b1cd459fcc641183dd15b4ca1f620548441ee9ada653ec409c9d328001394c08004d604ed6a2cfe63208e80228945013ce008c597c51c526825021da8b3f29c0e5a00000a6203ecd459f94e008e7a21200c0263026080a7a01912cf6a2cfda008ec182029d804967b5167a168063a0196d459f94e008b5b084803009e826080a6e0181796d459f94e018e602f2f63068c9ce94a004729ad5b0304053100c021476a88bd606080a5e0115c20e09cd3200013c41b6b7c0870ce99803a1838259b6c000027252add0c1c33acc0c10149c0320ee3b4dd598182029280456ec704be228000ace8096b7638670000838204b5939c714eb660918eec70cb33032e318eec714e802a077674a4a284b8180537019ca284f03009f6028c9cf5b4c84a9bbd029b80c251425c0c029b80be4e8ada64254dde814dc05d28c10974300a6e020a23b644b400054a6a0f7456d328fb10288ba0280014461173d6d328fb10288aa053156a0f7516d328fb10292ea0a00052425ab4c2a13a301e99395425b02899395426474703f0400c4e8e07e080181d1c0fc1002f3a381f82005c74703f0400b4e8e07e080161d1c0fc1002b3a381f82005474703f04008e8607e08014a2809b1004cc978c95d8e64e72c46883d6741a2c14420ac10142402861ba78c990d0000224808000045f01424060117c0582028380587a3ebc3272347416d328b6204ca04a14000111c0509006013981985245a1e8faf0c86268e9ada6516c4098c0a6100026302acc20011140795c5474a2d0f47d78645174d6d328b6204c205308001308100000a4a1200601499840022180800005284000028a0d1d28b43d1f5e19147474d6d328b6204fc14c20004fc198400220809d7d8b43d1f5e191c5a000027a0b5421b4bec5a1e8faf0c923e83d2f42d1b09ebc024163bd0f4bd0b4747ad0809058ec0f4bd0b46c27ad0809068e84c20011b8125e56f9a9982d5443b557c04f6aa9858667c20ed555090ce805717ba6aeb577404e80a909505d012e82da650b620525d05b4c84a85bd02922b8d505d033ad812a0a612196c610a35414c2453a04a113794d0000013c509006013c440eded4240060159d1ca397827642401804c8400008cc0808528e4e386740327bda6803bc9de096b4de4ef0ce8194945012ee00bce8e07c380138ca6800fc0d8dad01bb0c8c1319180002b3a0169a19186700ed34f6718a7400225674d1500751424644a92e82da650b62052402945091913a005345091932c00472cdf8a243273a38a8480c022e0b04057c0bd650d0a508baca3400000930a1201804984525f5609342a0276325f56194a78000149012d3c64beac53a028c90a2b4cb808ba70c90a2b4cb818e800004484042975a65ca46982410008e23aecab5a65c3934c04155b2ad69970116613b56cab5a65c0c7430e9e07ae8010c3471416375014a19629a09c00009a209dd854825380001390a3bb0a904e80615b520934004d78ada90ca9af15b5219d0046f159d340017e21912d00446fc43267352ca4e21933a25042d651a0000096210f1eb69ada480004911997678d5825b64c4000948d9ba99e35619d0c90eb68d0c40a1ac126b0615ce0a1ac32d818b299c14358a7454a800d2372a7400d1b953a00d0008f5f34d201a02514048e802905484eb6490880d0124048d802825e95213ad924a2068024c1a094144a28091700461a0000046301124048a80231a0008559a8bdd2425b0c0288ba2480014451939e84b61805115438ac1c4545ee92d884b6d80525d15b096002928c9cf5b1096db00a4ad803001490b600c00514158a1e26e83516c01800a183128d35ad0000014445b0060028208c71868269204639b1a19d09404662d84a8400014c7558e8e3316c671863558cc5b29c7a7198b653a6600e6d8b632cc29c736c5b29d000eaf7af9120002b2e945e849b0c02b2d0e10ea3b13d112000565a042297bb33b6c0738451b4dda9d7ca40004f85d28bd09d86013e1e503a2529af9480009d0ba517a13b0c02742000027431939e84ec3009d08251256be448000acba517a126c300acec64e7a126c300ac9287ce40004d85d29bd09d860136129a5444a13a4e980000ae21f49000132174a8f42761804c84979413c4a33a074a8f42761804f130b2827894a760308ca0bc02839f9cac0004e5d29c5e84fc3009ccc80004e6329b9e84fc3009c834a2962519d74520004c604614134a569aa92f2c8a1d34800130811da75294254900000a62000014a174490002988000051c10e9a40009f82534ea5284eaae8920005115143a6900027a09839d4a51973873a94a53a000009c826c1e819d4a519680000511074d20004dc133e0a22519e945e84b6180524d847410511294eba2480014c750e9a40009982504f1284ba848001444d95ac13c4a335d3413c4a53add1480013a11b07b041344a32d8d83a4e0826894a755030a589425440000a4897ac5adf2529d00618b880947c3171033ad80cac19d2b4d6c05b00c004c8565f4e9425b0d000004f113be9d28cecd9bd2c9df4e25b29b39a8b13653a004ea7b126b0221f4ea7b32d814afa753d99d00082a6ab3a1a39e84986012b06c50f0ac04a3a8c991a39eb62126d804a415b01800948216c060024d02b23ca635064e4d1cf424c3009382000049c12a000012581050f298d419045cf5b10936c024a0ad80c004941000005245b018009240818a1e531a83218e8a9d2424c300918321000246092d2ba143ca633013218a535b3060029329b9eb62139b601493a6b62126d8048419ad82c00484194d6cc1800a6329ad983001461a528794c66026431d074d6c424db009709ca6b660c005085f7a71e53198099145b6d86ccd374e3ca633013238e81d2424c300930c84000930c28678a633013228b674d6c424db00910cd6c160024422c88a19e298cc04c8e3a0428697a633013228b365b018009220000491353111434bd31980991c7604453720ad873a02d80c004941599a51a14a2d80c0048c13f66b4d35000009b0823f46825b088c0002b2000005110a18e3f468676c015471b708d14e8008e13668654c709b3453a6c059f58b6126b6c038aa7d62d8cb6c03839e9f58b653a007b51a128709af7a68c92970700278b1cf929684cdf009e22765347625a000009a2e7a1230c0268818ca68eccec42e594d1da9d01f5d5eec49ad980e2f1757bb32d980e121c5d5eed4ebc281d1294340001168173d09618045a041051494246ea22f8a2280008ac0c5e84b0c022b023a4228a4a326800009a319600009f0c64e7a13b0c027c319600009e822480008a40c9e84b0c02290212cb08a29294a7200002742e7a1230c027420000276088a0002270317a12c30089c09386a11452529d6573d091860136111400044a062f4258601128120308a292949b1960000990c64e7a13b0c0264224800088c0c9e84b0c0223024182114a05072d13100013c66f42461804f1157438608452814023195340004d113a465e0000acbe9c3f8422940a03187652108a50280c7519600009f08920002360c9e84b0c0236091b08218a4a526ea8cb00004e8449000119064f42586011904a70411940a0e5447400004d844500011704851c104650280479e84b0c022a0b608a28210faf0011d01cf0c27832c06a5bf3c309e14ec9fdac20920a011d8c0002343173d09e18046841021047b780726aa2480008b0c9e84b0c022c23a0c10823dbc004529c23e00014994e1173d09fc300a488cf00011218cde84f0c02242528c10823dbc00474233c0004710fa3043f08f6f00316846780008a22a43043f08f6f0051c490001191a43f843f08f6f0071d01e1be289850e98d000025a098a000009440899a00004ac12507e456c6855811f9376d81475868268e3d40f0b2a75b602ac1ac69adb016c01800a4acb358d0275b0226b227625b013759121654e8000126106b4535b6cdb2ac12569adb66d96c01800a4acb64ad0275b0012c4ec4b6d9b24364b13b33aca0d88a34da42000488426c453400002589b08292c4d6d210002489add25881399b0a8efe4964a53ad840d69a346c15e84746a68c9d0f45ddb214268db076684746a68c9d0f45ddb21c2f4db6ce8d4b3423a353464e87a2eed9121db094d0cd08e8d4d193a1e8bbb6448740966353420ce87a2eed90611a4a1a966353420ce87a2eed90a13400002789b092114b31a9a106743d1776c870b400004d136084114b31a9a106743d1776c890e36c21045f598d4d0833a1e8bbb645874db0ed4b308a9a106743d1776c8709a66d9918a29661153420ce87a2eed9121636db6dcab8a29661153420ce87a2eed9161d10e6e07088013000d0b600342cc00d04780341972806875014cb97680d5ba4003e78049e050b6bae1206adc90010dc04dc1414db5d719068b8240043501660a7e8536d75ca4362f84c007c9008b8240043301000023880b3c14f77b87235cb54a30e98013305cb54650e980133062f84c007c70098ac68300099e02782adf2001f1c022e84f053ddee0226b96a9461d3002620b96a8ca1d3002620c5f09800f8a010000131058d060013340400004cd015b824004c415be4003e280450827829eef703172d51940e980156172d528c0e9801561000046b015b8090015616340600159d6552e30a60046b0100a0827829eef7051d04a0827829eee77838edcb54e30e9801361639840009b0b555294104f053a96e77848d1f39800f7a0172d538c3a6004c84984000990954d309e08652b9fc02c76e5aa71874c009e2c73080013c5541789e08652b9fc02c7400004d1011650413c14f77ee438ce4065043ebc14f77ee448ec6580002630230b17c26003da8058d060013e81e855be4003da804a13d17cf77b8189a8c9800028424a31a060014e1e59140d1a3000053135400800a382ca018005284ab3870b1a300005111400800a282ca018005184e3c38de0428dd1cb54a3074c00a0826c174d8ae5aa5183a6005384de850a366e360175ad813a06a08f2b61402000a226af0507b71bb83c275b6c60001e7c02a9a128f6b6c65b920020380add2001e74024e894f09d464c0001445501f956e3460000a4804c7cf3bac06cde75a32c0001396c0578b33913a4bcad800021d020001e4c02a2a4578a696e54650e98013a15b951943a6004f16d194130021b0319426003c88056e54650e98013304bc3fb7812d0000134400004d85b0000432040003c780400004c410d63fb7833b06c0563c6cde14eadca8ca1d3002789a328260042a04b72a32874c009d09943a734d3608a2879c195b951943a6004e4da328260042204b72a32874c00990a71d143ce0ce9b05b951943a6004f13ae19ad346c1145423432da5182600416046b8a2a11a29d0d80d5e74d6c0268feea7265b032947f753933ae5aa32874c009f0b96a9461d30027c317c26003f9015b824004f87956f9000fe404a0f5b4d396a8ca0e980142172d528c1d300284200008f82b7024005085512a9718530023e0801eb6b96a8d20e98014c40ba02400531a01000526900008e824eb81d609d00218916a30ef8116c605f086245a8c187f0a3a00b83a9001170406245aac172045b0077e8c48b5fac2e428eb6d6940122d4291f1c9adb04c20004d19820009b0899e48b50a47c08b6cd98c5e11e48b50a47c18eb600916a13827c089adb00c3b245a84e09f062db0125b245a84e09f0a3adb0248b50843be044d6d9b045f922d4210ef8316d9b194bf245a8421df063181800efa013a06003be8045c12002126145bcb7ea4354f5cc007ae0214b3001dec023836453852dd2001ea808c786ba0a5d30022e0ba0a5d30022502e831aa5df002250254173001e98091ab451a4a00008a82000088c0b1a300088c096e9000f44046b453670000278c678000278ba0a5d3002260ba0a5d30022102e831aa5df002210254173001e780922ad35d052e980111040001110754f5cc0079a02b7c80079a0231d22ad027a0a5d30023c200008f0a9eb9800f2c056f9000f2c04748afed0ce9d052e98011b05d06354bbe0046c1088569a681553d73001e380adf2001e3808c73c36812a4b1a060014953d73001e280adf2001e2809473c36813a06c73c3fda1966354b3001d94020003b280411cf0ff68a76c0118e0bee8f0e77958d18004784b748007f409ef2869d052e98011a17418d52ef8011a12a0b9800fd811f1eef68d0444001161255eef69aa822200089094b7b7825491b7424a5db0023885d94b7b786746c1630633a88a5b185a70c118ec40e74a14b748007bc08f0d58a000088c094f5cc007b40863c6800009482000088408c553d73001eb021d114d6c00009383a8a82e6003d2048b4744d6f4000092820000144454173001e70239e34404ed817a78dfc419d6c0a3145812d013c628b0671b409e315d8f29db6db67ae69c314a853c39d8c11c3466d87873a668a00023c22a65d6d34c0027955825999c5000116126f595582741505cc00798283c51ac00008e229eb9800f10470c79a6b602e4218f0258d853ae10c7833a01e779434083e6f048d6c02d7c3e6f0c9a6c005af87cde2966c2a0b9800f967a5b5f1e4f01ce82c0a115107d890340000f120114294f35107da906800040604096ef6c41ec0886878a172e65bbdb107b0a234000009682944c0071d00b1cb996ef6c41ec389a4a260038d80431a060014616500639732dded883d89168ca0180050855d59f4c72ccaefd101d80b1ca018005313bda30cf997e380a3cad1867ccbf1c051e158c33e65f8e028e804a08c33e65fae7818b6d00000531543cec619f32fd73c14760000051107630cf9847f5cf071d9807dd8c33e65fa633c1c7653c0000a22a80007de0200619f32fd129e0a2dca980001496ca40007da021ae4619f32fd129e0e3ad9b0019777ccbf44a7838b36d81a7465ddf32fd129e12328e00042611c00084c50002120eb1e6e71c0e46b1a600101c047050e0d68b08000f8c0590300080a0270a64c3400008d82c68c002360c20003e101640c002018080002250298d18d1800464125000040101022b4d314d0000117058d060013c4c6980043e0431a0c0027c2c46e99ac68c0022a0800009a2d000087408000013a133b69809c6830009b0800009b0813b6e9a8ce80362cfada6b6c300eceac12c341955d9d58676d983648abb3b5d4a74331a600108810c30c3da6b6db0327430784b0dac6980041a041a5d0c1e33b66c0ce975d253ca74640c0020902ca82c50d0000103810791628d0634c002050227e2cd34c000080c08197f2c096618318e5fcb0674c68c0022a0a8a827eb434191180044c122524fa091a0c88c002220b2a47493e864d031a0600144550238e927d14b60d8ca018005244ad186493d01ceb630308c3249687872d8303a30c925a1e023a30648cf649f45268d842867e53d01cb6306428a19f94945c0c740824fa090d631a6001021055f049f43235980ae37c127d149a6180586f853d01cb6c634c002121c835e7c29e80e7406cd941a0c51f336d0d02500fe66c2469b0000012c584d7f336326b6c09040012444999afe66ca5b6cc18b9e99bf98d873ad817e716d8c8d6d808dd7e716d949adb6035df9c2f61cb6d83268e77e70bd873b07ba6003d858377866c24358c0437866c6469b03612e1bc336526b6c618926584f0cd872db61b6decf4cb0bef19fd851d08163b40d0240b1da0d040fc139ca940886807e1f82739528311a00ab3f87e09ce54a144d0128b74fe1f82739528716340600159d00aba7f0fc139ca9448e80a383787c0b9832940b1d9b0028e0de1f02faa194a068e8ab608b9873f87e09ce54a2450898000525b0420860cde1f02ee0a502c740730e7f08139ca9438b0320860cde1017b2ca502c740301a182832606800078202c6b000782021306be180008c8322b1ac001ff02050ad586be0c6ec0022e0b1a30008b820001fd020c68c0022302c6a451af8600022a0800022a0b1ac001fb034a000008840a46a4d35f0637600113058d180044c10000fc8100001361063460011f05431d204b58d18004441000044413d0003ee055d4b53c31d20cfa0007d408a786364f0a7e0c6ec002342f860002342820007cc08b53c318a8c538d1800458400011610a786324f8a7408b1bc001ef02248f36a1268128000f681276b8f36a32d022c6f0007ac0927ae3cda94c094b0d315073a0001e702041eb286b1ac001e50204ff5b4681e8001e3027b1bc001e3026fff5824d6009a97ffac32da0001fe080ada5ffeb14ec08c0007e82d296927dfac53a00007d820c61ee08f190d14a4e87b823ca4680001ee08000126105fe8ee08f0e4d005534aff477047808a92880025880000149af15fe8ee08f031d0529b1e8ee08f0315f78a6c7a3b822fa5123a0093a3bb653c391a0112e8eed94f01134360aa08c974776ca7818b61815b2325d1ddb29e0a3a01192e8eed955c8514f9192e8ee095c851d0981a50a1d0af583645000080c0800004360561b4a00010081025228d72200024c24840021e088546a4d35b9100012212420010d045b63a4096c000025880002220b552d4b6c74833b065b631518a6342296d8c93e29d6c13bdad1adb0249fbb4126b6d983ed33f76865a04f4cfdda29c6c00e48ed9a3e39d02d650d600cdfeb68d60639ffac126b6c88800411339c73ff5865b6db31b74f1cffd629d0b06806c48a1accc32271268d6c528b51ce48126b66a0000136113f1ce4832db000004c84d0257e39c90a76d800af8c7243e39d6d805f8e77e914b6c03f77e31dfe85811d6c18e79630c9adb60203f1cf2c6296db06503f1cf2c629d00b128f683413294f090d0132ca53c6468042c6cb294f2934c05686ce429e1cb600ba534367214b1818e98f81b26c0012921499c900049f0364c800283e06c990004c7c0d93200094f80f2cf1499d9000dd2a00558d00145812fa0006803e93000803ac580037cc00ad305724001a00eb1200090b81b24c00158600520ae982bd2001a10c00a98075870004f015d3057a4006800a0820013a1805041000a601d614001812f437986e62006a97800c08400421005007d1600151c01486612f437986ee200d14cc00603e0026f00ac807d120013d7b130ae85c617588068a6600301d00100034da004e80c034da005900fa1c0035cf62615d0b8c2ed101ad7600078602182bf057a055200a072001028053b1b339ec4c2ba17185c3081ad7297b001e080a963001e08080003fd0152c6003dd8054b3a06c03dd805680281b80054b1800f0180124750d99cf62615d0b8c2e3841ad760007fc080007fc080003fb010000f72013a00c03dc805480281a80040003c02004dcea1b339ec4c2ba17185c9086b5ca5ec007f40a963001fd020000fe4054b1800f6e0152ce81b00f6e015a00a06600152c6003ffc013d39d436673d8985742e30b9611a14e1d7a0681a7e156241a5287df855990d000008b08137ffc216391a031f537ffc216044d04e2a0008e26b7537ffc2160c5a252dd4dfff0818738c452dd4dfff4dc18748e808befb62ab521a00b9f7db155a91a006b29ffeca2c7268a804e1453ffd9458115240071453ffd945831d00128613ffd9458314e24184fff65160c7470239e48000

private def blockRank (i : ℕ) : ℕ :=
  if 218 ≤ i ∧ i ≤ 218 then 0 + (i-218) else
  if 446 ≤ i ∧ i ≤ 880 then 1 + (i-446) else
  0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let slot := blockRank i
  let first := (blockOffsets >>> (20*slot)) % 0x100000
  let next := (blockOffsets >>> (20*(slot+1))) % 0x100000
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

private def active (i : ℕ) : Bool := decide ((7148 ≤ i ∧ i ≤ 14090))

private def kept (i : ℕ) : Bool := active i || decide (i = 3488) || decide (i = 7147)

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
    (no1 : ¬ (∃ xs : List V, xs.length = 7 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,1),(5,4),(6,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)))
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
    by_cases hit1 : i.val = 7147
    · exact (no1 (diagram7147.mp (by simpa only [hit1] using present))).elim
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead, hit0, hit1])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 2) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (no0 : ¬ (∃ xs : List V, xs.length = 6 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,1),(4,3),(5,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)))
    (no1 : ¬ (∃ xs : List V, xs.length = 7 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(2,1),(3,0),(4,3),(5,1),(5,4),(6,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply local_search_from_marked_row (total := 14091) (root := 14090) G
    distance cap floor ordinary atA atB near db witness (by decide)
  · exact marked_root_of_distance G connected (by decide : 0 < 2) distance (db 14090) [0,1,2] (by decide +kernel)
  · exact allRows no0 no1

end Erdos64BoundedCycles.LocalDistance2Region3

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near no0 no1
  exact Erdos64BoundedCycles.LocalDistance2Region3.complete G conn distance cap floor ordinary atA atB near no0 no1
