import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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

/-! The finite certificate for marked vertices at distance 4. -/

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

def sharedAutomaticResidual (idx pivot neighbor : ℕ) (old : Array (List ℕ))
    (layers : W402.BitParallelReach.Cache) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
  let get := fun u => old[u]?.getD []
  let residual := fun _ : Unit =>
    if bits%2 = 0 then neighborResidual idx pivot neighbor get (5+8*(bits/2))
    else if bits%4 = 1 then neighborResidual idx pivot neighbor get (1+8*(bits/4))
    else neighborResidual idx pivot neighbor get (7+8*(bits/4))
  if (get neighbor).isEmpty || old.size < 8 then residual ()
  else
    match reversedClosingPath layers pivot neighbor 6 with
    | some path => ((.ring pivot neighbor path,.ordinary .none),bits)
    | none =>
      if old.size < 16 then residual ()
      else
        match reversedClosingPath layers pivot neighbor 14 with
        | some path => ((.ring pivot neighbor path,.ordinary .none),bits)
        | none => residual ()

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

def sharedAutomaticActions (idx pivot : ℕ) (old : Array (List ℕ))
    (matrix : ℕ) (seen : List ℕ) (count bits : ℕ) : List (Outcome × LocalWitness) :=
  let layers := W402.BitTriangle.cache matrix pivot (if old.size < 16 then 6 else 14)
  actionsWithResidual old pivot seen (fun j => sharedAutomaticResidual idx pivot j old layers) count 0 bits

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

namespace Erdos64BoundedCycles.LocalDistance4Region1

open SimpleGraph

private def blockSizes : ℕ := 0x2b282e2d43425e648c853d18524ab4a9d77324574de0811fc499104893fa0000389ad2028bf6031d90998743c2396426505c90000351f268f793be8a04c238f0316bf65fa5e2d9000012dc6cc23a74ba346d5d0ac6b1f94452aae8900008b8e03e1e0f078381c77c80721f0f0783a1d900007e94c70371b8dc6e351813072331861bdd5390000ae279bf90822b89225108a1b9129a074962490000d4c49b2835c20d0024388dcb44c168a8a86f9000000002926714b6e4c1faa502f7d792b27372b8000000002f164333524a8b4338423821571f194b800000c87e23accd5fe1072241229942899bca8549000078b7a8fa5a85684b0191db63d23238ac542a9000012094561d12bca242614baf05e083699203790000160c209209f94caa2f160d5f4ec162d4d2a8900000000693e378f1f33b25c2b542f32304a4f5080000000000005c8685754a56235aacd22431ab7a70c02b098230c4220c01f0b03309c290a9d19ae39a0000933992e3249f3bf9f1599ad5998915b5d048900001508c531d42a105a320d8884951c6535222a900001388c502c5d0a0562c1554156271513854ff9000083ab42e190f86440182787042920c9783c2290000000030c230512e272c272aa572902a22310f80000000040651a20141a241a22302f2af358542d800006ac99bca0249f4763e218f88b77e23ee0a7a900006399d304a129a17a9e2b8bddd38303a9286d900004b8b8612c80dca728e4409cc82d290a05d0090000504ad48692b099347524214a8512308448439000000000000888a4a93346868993384eaca2fa57000000002127212f3dd5819d7d317f3e4a4f503980000000000003f013b1a2894933d156a24e4946770000130a8442c142366af75d2546497458b0442c900000000000078bd730e3527a866c2165ce909ed7000000005326262d2b194b682323291f282822ce80000000055944d8f5830232911adfddf8423412580000268910ad4448a88c28129b171033e9f85a2e90000294e53c961e1288e78906fb0561d2e718067900001aa28fb10459c0526f38894964d19098b847900000000a02b2a8b6f273f87663f24393b24499c800000d0903424a269b05505028d982d1a4eac31d90000b722d148a2388c507811a305061388c04a2290000160ac40233386850256ac7d5f443418cbcca900000000883d4b9f67461a483f736744491f1a248000032078406e831f5362b168cc9c2d170f8942d900000000251a1f541b242f1e2d1a282d3074498a800002287c3c1b0f0b058d5b8c5d10b315b19508490000000027253a7aa3222819d268262325f3abe0800000000a5291f222c2e1e27248b489a7046393380000000000009a6a5794c99424368929a869929a7000000002129681a22cb6dfec87c3252857470838000000000000cba531b4696cfa8f3a3a9349d23c7000000001f22312e4c9e5531285334212d2d301f800001e90884489739a8484579f8b0ae25178ac2990000000026464e285028232d2a615c8286383159800000000000048651ca46ccfa8549b06966a94257000000000000348d51a50ce8f8f4e592f6eb149b700001c1d8c23d198fc7827198e0763a9221116559000000002b2d2b103c3d6f294d2f15218dce652f80000468fc643b2b8e4743e3fb6a7fc54850d74c09000000005c2936822723453a87337c2f3c28562c800002912ca65022928a850199109250300a905179000086a94f02628954e44e131b05e2a1e280e872900000000476b4919b25a589a27514c4e4d492be180000942d476571288892612eca50a263c0c0602e90000318e8801564c5ec2b528150d21b3b390882490000000042243c622262bc704b365a49321a222780000351a14627278e04e2e2d8b052bb764dcc62990000140b848453589c5a2a1089c5c1c100b278b390000378f942ab230f4884017a68c0414e094f97790000dc3bdf2f33e1143e236a49c9e46100943087900002c1509c350544f10e31309cc8486b934502790000000027272d8627272e83ddecb227914c7f4f800000000393a5f3e3c0a1632bd49752943272518800000c88c2880659189e4b1109c52239869a2778900000000aa49222a261e222884e9464b2f19884e800001335d21112c0b46c2c588b45a34440c898349000000002f3527333024906b171414181b14131a800000000141c431f281f3197ec943c36352b5128800001d8b45a371dc691090499486e36150b45a3d900000000124866972a4e291f264a28282f444c4a8000048190a642209118cf3a83a298b2581ed4a7f90000159444e2f8ea0c442531a1172b441970b238900000000662d2c2c6b764f693029681b9c282a1b800000000232d2b71f06d93d08d4e85aa616e8aaf8000000009a2d5533584f33354c215180a21f1a248000000000000aeb0a1f3a50c1abe54c9f448e8a0700000000000069fb0c076e962d5a40963f7291ca7000000001e4944222733181f28522a68282f6ec280000271f8e2e06b5418e734e2055082170d5826f900000000881f1a862d32291b209130325695552a800000000282f1a8bd12e285f5bc07fa67e5595728000021914502a0d0a04a5f4441552ae2a95d485c900000000000092a53a4c90a4a34ca136acba3d287000000002a4d29333556b0e1d0fd59a681c1ab3080000000077275130746f687254124d65858c2a488000000000000ab74a4e3d34f9cd2609193c6d4b4700000000474d8182b1b343272a444622242f3f3b8000000004019193727951f2323403d3520262625800000000373e44468320751e681a272614431e3880000000000004ea8d1f7c865aded756ae50b581b700000000000068ff8401e469e6cd193a64e9234b700000000000046aa44435061a734894c9e2d307b7000000000000511d827954142d646d12c5c560a870000168b8567c6b30a42c86497d76772ba309e4d900000000545d274c293280dc6e352849763c6f7e80000000079522d283d226e7ba569383650391c2e8000000000000717603d6197fa288dcd464679122700000000000046b8f3da3491d234a119952b57357000000003f43404022734cb7a8497ad02b1b788d800000000000058a0b1a368e7582c690279cb172b7000000000000186291f7b4dea748695d250aca9a700000000424348281a26272e6dac92b59adb958d8000000004e582c464f4b7351282f4047d5262828800000000000050f5f62c4b55de74655d250b4daf7000000006081394e3a3e393f5f3c136aa9a77b36800000000273130612784502d3441474953542d3b80000000028343943440c1012be4e6a2d3049202680000000000005ac9a19414f6555ab57274ed582e70000000018373b6387434f4d484f3646401b248d8000000000000652e5a2526942d52655d9e56d93370000000000007f02339739248c2c9f4b1b0bacc1700000000232d3345333633395761619f9fea6d6f8000000005c38486aa28e3c343a4441593a5b403a8000000004757c8234c592339232d322022302b2e8000000003e424c73994e554b54515f7c81639cd880000000099efe692325a338080b456334cafacaa8000000002e32557ceb7e2c4c48236a7847277c6a800003a10044750d090462c1488852596e4b864599000000005198703c3c3921441e1a24191e9aa04c8000000001b3d1a1ea46f12252123526e2f2d2f7b80000000068821e203cce542419a6c0554f7f364f80000000084ab582f525a7fb032315c2f4e312ab080000000000005f658d9bcc98e15a6d1623d9a3277000000002418202b27773542272f4ba64d2a251b8000022104743e22a4a027c769f0e424138a0e8549000000002753222f3c722a8229635c282a4a2a2780000000000004a6d3a75e6d129fe7b152f69931b70000140a054c57d2f214552f98d22782c0ec6c6890000000048282c2c3e98276c754b2b45292734288000000000000c2d92a54ea141a4eb151a4497f2b7000000000000b90d02b493b5454e9d2943e9d2937000000001f1c9cce87f94e89634cb98c632c36378000000005374723231232d2a2231582e303d249b8000000000000d11d2bf8298c1e8c894123c853b470000000067b6a66d6b194644214a722c762727298000000003e4646222c2421246ac16b4e26746853800000000387f5b3c2895a31a225740251c175f1a8000000002414181927266477cb731345312553798000000000000cc51469544d3a75e79ba338a8fa47000000001a1e222982e5b785823157333f59605e800000000282f621976cd44241e4d237b3c24141f800000000277b1f3d674c22271b222495474a345980000000037372732325f3a144c6da67a57557b298000000003352282b29292c1c2667a0282429291b800000000495257545d94ae4da8431f2446884677800000000424b7c22283a1e2092eeb07a80775a6180000000000004a8d52055b18a0ab714ae6a890a87000000007acf9f993b9d6d22492123743d41201d8000000000000b75a9e8719e664fc9d11f44bcd9f70000000000004690c4ecbcd0a6468ac4a4ebdb657000000009f63423d1f2a3824192a1b60192a1c45800000000000040a2eab8cbd3ae36f163356a57bb70000000000008f2542258a4dcb5158c1e93151ad700000000000055157ae6749db876a97b96c6d72e7000000004d4a21353952b27275244f6d2460262280000000000007ff8e9f3290fc69ca96aa3779516700000000286d68a762628b5b333b232d2d341c37800000000000087338ca611b34751153a79f2d3ac70000000000008089d65908d129408d19c408d1967000000001a145a99572d2b50282f513d5b999edd8000000000000a133c5558a151b8f9daa53c777f870000000024232b28608f3c2759444b434a272827800001a0845851198c08ca38725cda1a15100442790000000081714c4c1a27241a28282a6dc6696c388000000003e6450393a4c70d1712443682642413d8000000000000351f2a68a8e0ae568e4cee2b5a4f7000000002f482b2c323528322f1b22272e1c4b8e80000000053572b232d2a1b2828322e1d212e65bf80000000000009718f27ac8e7a9dded0ce4cfd49f700001f8a8a426140943627138bca6372a2e65c92900000000c32546704f68355419229b2d312c3061800000000414231285e27261b72954e6e5149294e8000000008b524e43473948456e6b847a541f1e208000000000000e0791435ce901a48f8c19465142e700000000000066d1758897a03f88a5d44822cdb5700000000657118666444834028182b253864861a800000000000092b64cb4ea4ca0aca2f3e5094aa77000000008170764a1b22591b4a25163b5683f7bd8000000008f8b1920524d7345474349487470301a80000000053586e3d37192d2a59ba4e53302c2952800000000000050c9a2367420b9c8d99b87c2cbda700003b3214a9c140a02a20138a072655ac2672e790000c0a1a0a45659f0924b142d13a8599b1448749000000007c64b63dbd843a9b451a827b255878808000000001e217e2c1b345a1a1c13609d1d212223800000000212414525a5a382e393d5bbc4fcb917480000000000003f00f94307099b3669493368d49a7000000002b42244e4f72282e2f282f2f803a3a2f8000000000000912a14e50e5dbd78fbc3fc8ed1bc700000000391f1c1d4c4c9f512928563c37362d2a800000000232d3237403d1b1d3a35a5e93c3b3731800000000283230b4101d2e79643231272d2a492d80000000041403f44494b2f393a44400d111928b680000000073ef4ca8293022a0141b68822e28421e80000000030789d513c28322f2c323a3630323c72800007dbc2847355a49007b548d4343e22940762d900000000000086b9c417f5f0e291060ad62ce09a700000000407788df4a7f5d20493030272e2227278000000003338404541354599accd49503e424746800000f9698050622f9e5609eb6488442137dcb0b9000000004b28559b4667255551236abe269d2a5e80000000000008c94d1e44a193183cb3b262fd448700000000214ca144205526262447454214451e14800000000181e23232a1c5b6369c1e7ba72907043800000000402e3e688f636e634a9a5f6b451a482380000000000007c5236b449ca9935597d66ad1e4d7000000005c658a393e33393d3442424d2b18435e8000000005f6a862625231e4c2339353c2439462b80000000000006eb9da85aca0a9cab582d5ac9b3070000000000006264f2752a1519429a8a85a8d6aa700000000000028e5ebf94a142e62a142d5a590a970000000032383b323c3c2543659982f6979a5c788000000000000512e7d5593aaa6cfb6c235aab69a700000000000087268a950d4dc358c9371c9f59307000000000000b18ac45fcc99c152b5bea72cde197000000001d439c4d311d272438456c1a2a131f1c800000000000052cd9bb2c894286d759bc50b973c700000000613a411e1d3352418067623862633a44800000000000060896316028c9e9c893a438811b1700002c0cc5a927299d00d73739afcfe66be0a2b79000000002f4ba2474a474b57285335252678282a8000000007774729c815546206e5930202fa5e56f8000000005a4b322b77fd7e6f82dd6557c3eb5a288000000007c9f9e4e51637fb74e89234c222a1729800000000302c32ad7f4a5510734691204320291d80000000050bd46461e1f234b22286d7c77772e79800000000b05b313a5e666142443c4319de9cb75480000000027274e2767272f4b663029361c7bbb6d800000000000097dd9a8569a745d68d6af85d264a70000000000005c7d3294eb0fe29cf14a89ea8d2c7000000007a312c2e3673333a0a1655924b7d222880000000024442229262471237530514d63a358398000000000000588d6ac4d9d6ac50a16aebd9e95870000298ac8a321809c4e5d1e150828857b0a0eb99000000004b4870472c332a285e6a788723281f2680000000025282a25a3d44d2f483144292d6656278000000002c2e22282b6a4d822f4724232c26472a80000000000003268eefb9158df3a994dea951ea770000000033301f32323b5185585f4c4e4a1d1c788000000004e95413f71754b28202028426a41496e800000000000038653153285fa34684d27e51539d700000000726e20312e4e7ccd784c2c2f4f4f1f288000000003b3b383f383e434a474bc2434b4d2d2b80000000000005aad150289a2b654a14bf5aa0c267000000000000e2cde34676c58f27b5f184138f46700000000000044b8f202e8914043290b5d71e3ae70000000015124ca8527b2a263e28251b2828301a8000000001b272a282f152c575c9d533c503b3333800002891ca24f1e8e0987123938da1c2d0a937249000081934a6e92413448710e86d36b62b0949226900000000372331582e373733235836313186820b8000000006a2783a3592d58292176663375b54d2f800000000683d44343b92a947453e438843451a2a8000000007f80f9554e324f393d302a2a57527f578000000004f393a5624191b6b558b282d505d4e478000000000000644d3b766b9b447f0d41857494287000000000000670b3be8a2ef7883d8f395268e187000000001f2313171e272928251d2b776ac9673980000000000003f153285d31128550a2a158a8d1b7000000001f2725285a9478d6c8a77c587648666980000000000006b5112fab55bad6ed50a550c983c7000000006fcd94499669413c37464421281829738000000000000ccedc4470f5f48326d6fac8e1e28700000000000052ad3286258aa8813e8285e896aa70000000048524c545c57abd44aa06b19c65948488000000000000972a42146a38d0329d3149f7d62e7000000002f494c57885959595b33341263a027268000000000000789e9ab269734d6e8d6515ab2adf7000000004799473d1a27335d1c3f181f241a222980000000000002aa18cca2b9a95508aa535b617bf70000000047763c613c3b603d4128322c323944a480000000000008b1e9539a9aaade75512836cb8a9700000000353342441c4b2c352d2c142053912c3c80000000000009945eaa9d51c5a78d1fbcaee9caf700000000000066e1fc12c714225aa8aa1509d6517000000002d3a1c318171c564d99f78383c8a4745800000000562d32443f41763b434848a32948234d800000000000050754d065c21a966e1a9c5ccdbe17000000005354522f29a85b5c603e3b2e393a380d80000000033855de7d6d7497d31942e35468c698380000000000004bdfea13e993a786b90ad6eecc9370000000000008c9d34fab496aa2c8b5b9ef833b97000000002d341c27272c33161a1b32a67b5486358000019928785c170e06a6e25920e2665138e3ab69000000003d436c20393f197171511e271167984c8000000004a48181d53b444293d1a2a49765aa851800000000000080d9ea0999cca43290b2e426a39c7000000000000c67d12434a8fb0aa7d1c0488929d70000000000005f39c19788d6a0d14d63364f512d7000000002a8c566f32784e121e212fa87cbb5936800000000000000008edad565e9e99e4528b32c6e600000000341c201a83772e36333738572e352836800002baea54b4290848c224c0885297390885222900000000000052fb4e334991143082ad1468949a7000000002e327f5d3936292e38351a14215aad298000000002f2930282834305a4682a5ce3d8d627c8000000006a444a2029382220ac214b2230205f1980000000000003e615184f550285e52949886942870000000000005ccad3d66f1da3515d89a46b663670000000000006cdd92f50c97c25ac9796348e7ee7000000007140426f8f42493942403a3a3f451b118000000002279b3536e553e5c4d2d2831645b375d80000000000005ccce208b418a85ab4dc292e14c9700000000000092b0fa3a959735493675beaf1a4770000000000005ab982e68fb13e888d4b97ef069d70000000037243e454a262257295d81525051541f800000000000050b569b44c253464c0aa19539eaf700000000000064bd12c5ac8b1a36ba6b96ed593370000351d0e8764239088ff5b539bf54432314a7d900004789db0879d9f11e9151a643e23e2b3042f990000bfa6090451f3e48f0fb344c8c994aaa50685900000000fd8791284d293332461b8e2f2ccb312e8000000002f82819f8597308a2e2c219a9c9b3598800000704295085ac40ee27170644a2f1309c663a9000000000000ed4d3123eda2234c897bc5cc0ca070000100ac522a160a46eab683452e97991855f0d900000000aa2230a46b7c686755306a98334c450e800000000109e484c22312d4f1496b1184c291b7c8000000009b9b3048524f284d3332361f5a87724a8000000002919262913192624361a4e4b9498a297800000000744a2a232a4d2657837e7b15632263318000000008a614b18127bb029275a2a22361b2e2d800000000403d0c7a6e70dda1452b26373b2b2839800000000b29c971b27243b267f152828585e5957800000000312e339a9a4a324341150f1398d01e2480000000000002a7921c469f2256844f256d1583070000000000008109fad6bf72e0730e2b87b0e44070000000017378bc1599fd536383a38379741529080000000064391819831714658223191f4e4120198000000005518235d57576634613cb9393e3f363480000000000007ef5eda8f2b4d8f88929b53315237000000000000508d41a50a155a9f56c34b2ed9b07000000000c3a363a798f4268181b1b382519246a80000000000003a7e51f467d429587d42d2aa173d70000339047440062b032572c600406025295d70e90000000095223c274f272415277b4d2d1f5e2a2280000198d45032178a1848863c624c1d120b866319000000004a232d2d2f1e496b72a5352d342d342d8000000002d2d34242e688930292e36232d33331880000000020262c2e28322e9bf8765ab45c8653778000000002836313123281472af3e24261f493d1e8000000002d272518222b2822291e26362922288b8000000003f5c4a484067ae8a423f495210193340800000000bf661c23241f2a2525222f181f1c1f228000000000000a0d5f3e8310eb569298f851596297000000000000b2b6f32348e931b1defde658dcb0700000000282e80705f33302328322c161a141a4e8000000000000a6e1635a69d7d8eda1d3f759a06b70000000000006ef5e666ccd9ba788d4316edd93470000000000002d55452dec9db768b9c3a50a59b370000000057583e6e424c4c565d5554595bae399580000378e4bcf651c5cd24d3911c884a65280f29b9000000003a3d585e8632562e34719b6c2e3624c28000000008e4276c42b402c2b495a575e2c202c468000000003ba6372d333e3a8030922d34a1de942680000000034259e7f505535532a4c672b2a262b458000000002a2d2a50769050505a62554f1636232e80000000000004491324267a8237ea64b1f0a2b2d7000000004241614b4a4744423b4948444b6626a18000000000000e4b29da40514f2a1691a634a79587000000005a2d342d6b31ce2d2d3212446233252880000000000004af142a811e2ad61556b342ad4a37000000000000335fa9c34f5442988e2a8ac8d34770000000000005e5d0c954865215a566ab8ae942f70000000043474748424c4e111512b47e7d2e35288000000002c332c2f181a67a9222a222c2b1f3d2480000000013895051553438232d2d2d13171f283080000150905034222950b498bce1592d3bc40d8ae900000000346b421777398a5e5e4b1d2355855022800000000000044f0ec9cd9fe1f450d02e5cc2bf17000000006c557d333629ac2c51282d392b4f282f8000000000000e54d32950c9aa2993d74f695682e70000000039184f7f4db48e45141a223c1f20141f800000000000040566cdb4e179b92a14ae5ea9abf70000229509c5621a305c35810b8683d23110801a900002b2f210f43cad118c227928a072138f02c1f900000000443d46432a3a3a486d49471761b32781800000000a238a41b4e4a1b27245445636c6c3645800000000000072fd93273011ad66e1ebb850e4fa7000000000000cced3b15e50fa74eb1b3487026707000000009e497b2e6f1d463b691a2419282b145b8000000004927255f556e782d37412d862e297c7d800000000000076692454edab2e44c97906ea13207000000000000708a5a14c793275668f2654be3ce7000000008a2549211a4922181e3522222914181a8000000001d497163814f4e724439904d2e32383a8000000000000409d5b1beb5a1a850a3ae368962d700000000341d21246c3952403e3446353d4441ae80000000000004c83fb7a29d6aa94c613178958b5700000908c9421170a8ba5247295d33c711f0f45a900000000376783299c77779c21322f212b2e21418000000000000dd397ad509d42836a144e28821f5700000000a9662f6e4f252c27343723272f4915458000000005b79b977207c4520172019232831241580000000033383e2f56a0627c452e3233394426418000000000000777b76944b17a690c2b2c627932a700000000000044b18b28264d2d9addb3c70d54327000000004115232d2d3735292126718f52573343800000000000062bd1ad686932d6b71735b6b9a99700000000000037127ad5ca16b42cb2bd7c5f674770000000000009f36b5479023cba1429cda5215797000000002264619d4d286b542d2d2f1e459bf25380000000000005fad42548b959c5cb9c356e652ca7000000009e282f23286c33294a6c967139399c47800000000462e35394343514b4a5b161a4b292cbc80000000000005cb5a295ce1b245cb99b12ebd84f700000000000032cd5783d151233e70d243f19faa700000000000034a12b750b1a33607e0af7b89cc070000000047624b5050524550505e85605a352341800000000729784c1aec961665a6459645b3853438000000002b2b23283e2349222720428d5828943080000158ac5034a3900d047249307025230a06a2d900000000312333301a2d2d5f5c60375f8537401380000000017176131284b2d1f674e25272b625c838000000000000c99bbb24cbd6293e830c5929d19f700000000234a151f5e5a251b23244a475ab0e8808000000000000828901e3c48e142f18f4646949467000000005f27251a221a2a9da23c3434292d305f8000000000000af8d3679ec51a864b4da758bcc1b7000000005254543c2d2e302963894678b8a452768000000000000547ce6c85c512a3e8d223fbc149e70000000000004490ca748651ca66b96959377d7c70000000000006cc9c2d6ed0a337d193a446b5aa17000000004828333d49292e383a2539566c96d07080000000088736a244a7a4e5c4732436a412713248000000004a266c3627282f6e6ea353326777272d80000000022272e6955521c23987d56343c4698778000000000000a0b98575ab7354a2695476f79a37700000000212d313d33333d33606aa7652a2b5228800000000000054811a8575a554f4a14a258a89a7700000000745b80393a333e3c2d3739402e383f3c800000000000036714e79ed16b274b99b86cd95347000000000000247dfab4c993a4369d244c71542c7000000000000529d42d348962e2aa56cb6ac99b37000000000f0e1e3936175322622495222f2328228000000006b3a151f5a3e231b62292266548e603e80000000000006ecd9c052be538b6c99ba80590ae7000000000000d33f93d7eb995076e1cc02a65468700007827e7a7a2489036773b09c44274eac2062d9000000006d1a2832302154232d1c418149263c2d800000000000082cdd66d0fa0b88528bb13f69fdc7000000000000369d2193ea16a82a64daca2a5a2670000000023411f3d3a8e50814f2524792e27284680000000000009f336d53cff832c3194ec4d422297000000001c718917141a173d1a2443456a412a1f8000000000000a0c512d68aa9f6f94ad5c68dd8f0700000000000074f1cc4a2e1fbb52cdbc976ea0b770000000079ec7899533845282d321b27462a27508000000000000ad99f3b5ee5f3e803c927e3d23ae7000000001a272f1b2825191a2b512d2b2c30499b800000000e24f52283f4b30464f4a232d2b1a3923800000000000050c9696346d3af50bcaa850d2d507000000004c464f4c0d1b351d2028942839682f1b800000000000000009ebb2dcaf5609ecb2f5a0e27600000000000070f53ad6ee9c0e24449be8be622d7000000002e272b712d4d3b38161c2e6483312e37800002f9f8d83e3920cc8ba22bdd92f02726c8f1f9000000004bc6923f46471f232a43524f23454b27800000000adcc48714573434752619e536f86732280000000024961f6fa6795049447d4c55491e5598800000000a5822434244649281a424c29222c29208000000002828141f1c469585b95f31613b32323c8000000002e5f44440a4b864a4a4b2a44284d4c278000000002827222d2c2a5079825a7b5e5f5c3a38800000000a2da28572f6e502c341e634983291a27800000000291418207c262a2b52282f5447ae9de4800000000a3777c759cdc585f84c0784b5528545780000000054572d522f2d6e58a9a4727c77772a208000000006e719b1f2724174a463e4a4d9768b45d80000000059272c2915305661853c3b3a3b42393a80000000000007ca5cba82ec53c91813a634bd2a470000000000004879fab4aa942534ae2aa50bd6c8700000000465287372c58314c2d2e38282d2e313580000000049822e2c2923231f2d2f4045272d2a2380000000000007d0172e70d4e285cda83566e59b370000000036305a8c70ca6f4141644341636bad478000000000000d8e16b224650764fe17284a4d3ea700000000a0869856772d2351312b537a608634428000000000000bcd1e17a6fcf683c911292a68fa27000000000000526d3a9389b04e9ea17a85ce1b9d7000000003f43755453525b203d489b478270581b800000000000087555ac57c57c27cb53af34ae92870000000039150f11196b342a692a4a8726212b52800000000000050a8c1e5a892e88d3db5b70e13ae7000000003d3b884c404d404826421b1f1f8f28528000000003d3e212c2b6fe6799a515837201a20148000000000000cce19aeab26cb25ea59b266e0aa07000000002221261615202351904c2e74552d33268000000002a244b8c5a7e553b2d2e383a3e400d1180000000000001648fe2929162f36b232750bda207000000006796666c6a6b7732852c837cef97404e800000000666f7253664c72478d1d772128224a228000000002a78686c1d4628253767184013234988800000000000085a8ca88776d9957156a85abe9d6700000000a246935275b550264f251b99da642c2b8000000007329444e48212824264d745c9c533c34800000000000054661d34cc942a287b13558a4da870000000025512035558f6c3b703f3f2c2e86aa5e8000000002c335b3d292e2f3510191e922f23581b8000000000000c73a4a258b1e9e44c2a2d7a954bc700000000519b3f683269702223194a4141442a1a80000000000005094ccd94509a358911aa32f75e6700000000000044b1748e7c69b242b16b426827d570000000000005b2a2a6933d3b15e6942c64c173870000000000009b2c69baa5e9aaf07a323607cf9970000000000004651041569d42450b5aa050a14a270000000000008f2522e775ffeb80ea1c168eadc07000000002a4e51734f595b913d3d936a6d4a6a468000000000000b6cddb6b6e1ab366ee24a810e74e70000000000006b59e1a42ae7ad769d4326e811ac700000000000064bd8b86af32db80d63c4366e0b47000000000000692623c1e28d68aa9099f384cf9c700000000232923283538913c3b5b3f4755573d0d8000000000000225922054db0b1aacdb325ecedcf7000000006a66525b584c5556616160620f1e3a9e800001caa1831d4ea5d007e2a940b034130c09c9c900000000af627c1e27283e1b1a272743151923768000000005a312e3446677e85b346541a192a5127800000000423439424892514f474719111a336180800000000000084c25f236a131937266285254a247000000000000b709f488a34db164823cd5e8b1ae70000000070835f342933331c28283232161a1b238000000004d4a3c74184341694e282e997231292e8000000000000b8690c163b973550b5b5e66f0bbf7000000003e384343442b771b3a305c4624228e2f800000000218d6cda283c3e3e1b285529161a19218000000007c613c344ab945434048201c16151b278000000002b2c37322f4a1c1b2c525888603c393e8000000007c2d613d1d242e6584322e3d29343d1c8000000002a242e2e315954333e3b383c46a7fe678000062aa562463c1866854330c4be5f189505e33900000000344d3b75582d5a2e2e69c92e302e35238000000002e4b843d33302938352329377034391480000000026946d93282e505e402e5743244d4e548000000000000c88135f4ab16ac46b53155f31d367000000002e35293336d65420222c6f532a23284480000000000005b4d9b39ecd8175ec9120407e33e70000000000004c7d4312a64d1f34ae24d676dffe7000000000000a0a91a85c8d6aa37122ad527d1ad7000000002f161a1b232d273880945eba8cf97c568000000000000ab5562d553d6f75ac1735147ace570000000000003f4549a8a511c03e8d6aa330622a7000000002e333f411c282e423d3894375e3936198000000001b7bd4c95c35432d302d465117413354800000000000081f72a65e8e02446c999a4861123700000000000042c4c2652e14466054ca9a15dab370000000000007ecd9ba3251371c9ed6aa3e8d42f7000000001f2328281722334fa143b7a0a3679854800000000f529932c332c38383335223b483a582d80000000000005abd531aab9ab7317519f44b14a27000000001c35324ea71a33481e27242c53292b238000000000000dd7511a9d38d274a565cf66bd9b17000000000000469d4b1aecd8c03148fc170b13277000000000000367ce167680d464488ea850c5be37000000002d812f312930232d2a14201a2d544a3380000138c45e37401496087963a5590b431e0a251900000000268b315f1a1e4622291a212826455a2d80000000045323c40452721241f23457a85522b2b8000000000000373106a3290cb029264a928611d770000000057366551286450a6552e282f222d30248000000000000e4cd81232814305359434267d0af700000000542b3b24343e5f6fa6b06b43434a5c5d80000000000008c85438454512c508532940b149a700000000000052a65312a6542d607cc9cb9ee0a270000000000000000cfcb36ee8cb3f0b6a0a31bed60b0ad5693a5ad0a4f5495960cedb01855e24ed19a

private def blockOffsets : ℕ := 0xab6c4ab443a9c8ca8f92a82f8a7524a7047a67cfa5d4fa54f1a503aa4c68a3f98a3176a26ada1ddea1918a15b5a0d219fcdd9f49c9eed89eaaf9e6379e2759d7429ce539c5109be6d9ba1b9b4c69b1e69ab4a9a7309a39f99d5f996d2988a59829d97d7b9711b96ae4963a295ee1959ca9567994eb194885944249413e93a66936969330d92ad0926759236b9200b91a829163d90c52908019025b8fbf88f6328ef9b8e7c98e35c8dcca8d8558d1378c82d8c10a8babd8b6d48ae638a97a8a37c8a0bc89c508970489324888d88825b87df2876348719986f1e86b198672885dd18596a852ce84c9e84882840aa83b33838378332f8302282c718294282571821a581ea98164d810bf80c0880860805657ff457fc937f9cd7f34c7eead7eb217e5b07e18b7dddf7da967d6247d2aa7cec37c9097c3fc7c0257b9877b13a7ab877a64d7a1c579de1798107923878e4778aad784467804c77cf6775a67719976ea076b90764a47608975d9d75869753af74f5d74b147484e7429573e7c73a6e7359f7324772c5c726357231471d7071944715a07121870f0a70be3708a5703e8700c56fc056f7f06f53b6efc76eb9b6e7c46e2c76de046d8ec6d5236d1de6ce346ca686c54b6c07c6bc066b7036b44e6b0b96ac2e6a8f86a34969e56699ce6966168e92684d867e1e67ac3675526736c66f9e66b74667b46636a65f9d65bca6568a6525164a466464d6417b63c186310c62b9b6281f6248f61e8f61940615df6118b60dc960a84607fa6052e5fefc5fac35f6ca5f2975ef3a5ec265e7855e51a5da905d6355cfc15c8135c2505bdd45b8c85b28a5ae0b5a9d45a6ca5a29659e2b59a835942958fd758b52587ca5840457fc157af95786d5737356efc56c30568cc565bb5624355e6f558a45527b54ea35490f5441b53e8653a34537275336252fa952cd652637522d751d8451991516bc5103350ca7507d550425500d54fd6e4f8e64f4c74f1384ed1c4ea5c4e4134df924dc114d7a24d04d4cd234c8f04c5194be394b9c84b4fa4b2184af5e4ac0c4a6ab4a4504a0ae49a8b4977c4938e48e1548a584878f4842f480f847c9d47779474444703a46d01468cd465c4462e64580844df34432443d98436d8430b042da9425b64200741b774165c4120740d5e409314043e3ff483faa13f7f83f3923ed5a3e9d43e5293e1243dd9c3d9e23d7623cfd83cc2a3c5ef3c1ec3be903b8a53b51a3b2513ad8d3aa8d3a6bb3a25b39efe39a6f396f73937438db3385823802337b41375753710a36c963695d3648f3607535c5f35936355b2352bc34e5534b14347cb33da1338dc334d73307f32c9b328aa3256a32076318fa3143a30f5430b8430806303e72ff102fc392f96b2f6af2f1b92eead2ea832e7032dfd22db042d7a82d3ae2cfa42cb3c2c7902c4812c0b32bd972b9a12b4d02af4c2ac442a72a2a2f529ff829d1b299eb294ea28dba289f3285492815e27d72279be274db2727926e8626b452658d2620025e9125b9d256b5251f924d332483d244482401123ce0238b32356d2329522fd722cc822886225302213021988215fc211e120f7d20b50206d52036c1fee51fb261f6301f2351ef161eae11e81f1e4891e2051dee21db271d2491cdb01c70e1c1581bd961b9121b4ed1b04e1ab4f1a67019f0719948193d818fe118cbe189f618623182ee17fa817987176051705416d5a16a4e165171619b15e2315ad4156a91520014e7b14afa147041443f13d2e138311340e1304312a1912594122b011d8411a34116cb1127b10f7010bbe1088710558102dd0fe780f8ca0f4b50f1aa0ee040eb570e7740e41b0dec60d7640d39f0cee00ca8f0c7900c4070c0b40bc310b8a90b49d0b09e0ac950a8b40a4c209fc8098c6094440909d08bc40889b084930817e07e5807b82075d60721006f4006b850667e0635d0606805cf605778053000500a04c9e0492004606043630403603803034a4030d202de6029a4026cf0216701eb801baa018db00000

private def blockData : ℕ := 0x884e2c6000121f26300012268989e000489e2649800244d13c0bc0007800523e800189e2630012900548f600051750001600474940307c700023e380007004b7c007770019120007ab00068a400083804748a01ab74004e914037ba8009d22806e438005075a5700deea00200069ea40013a4500dd138002d7808000d5b60020006f730010003721400200069e9c00142d200dee60020006e8940011c08e9140356c8009d22806f710013a4500dc83000a0eb4ae01bdc4004000d3d28002748a01ba230004b0434801b9800748a01ab5c004000d5ae0021cc00213080001119c00800023b88013a4500d5aa0028582402233801000356a8008000221c4005148a27b9b03a4f1404cec02d78a00099d805f06b8e93c50133b009d800000221bc0050b0120137680211001d22806e87400176800000dd0e800208549a519300005128f7360748f1405342d7850005342f835c748f1405343a000008eda006a803a4500dc7b0008001b8f60010000130780281461a409464c00014a000014af7360748f14052c2d78500052c2f835c748f14052c2000014b0800023b580100000a53013a4500dc79000a16012014a6020006e3c800400004c1a00d0518690267b9b03a478a029216bc280029217c1ae3a478a0292190000047690034401d22806e3b80050b00900a5101000371dc0020000260b00451843941948f736074878a02b96bc140015cbe0d71d21e280ae710b0480445d002858048052780a0eb4ae01bd8c0050b48037b1800800009b940158668c21ca14fb9b041d690f5c0552d7a160a900aa5f06b9075a43d70154a1600900aa40001116c0080000526809d22806f6100100037b0800a16024026e3005034928c21ca1cfb9b041d690f5c056b5e8582a402b5f06b9075a43d7015a85802402b4000111640080000525809d22806f5f00100037af800a16024026e1005039a23b21ca1cc8000088ae0040000292404e914037ae800900006f5d00142c04804dbe00bc734610f75a7311540080000523809d22806f5b001c00037ad800a16024026dd004467c421dc340230000222980100000a45013a4500deb200280006f5900142c04804db6008cd10fc770d008c2c1201114400c858048052180a0eb4ae01bd5c0050b48037ab800800009b640109a21f8f6d9a03191ee6cce93c50132500bdf307684fb9b33a4f1404c8c0393660ed199ee6d0e91e280a25b40a000a265c7660ed19c47660ed29a3260000a3c1781d014000a1301260000011d4400b900748a01b8be00142c024028e404000dc5f000800009f98047faa8c8c000154a3a014000ad878b042c1201111400a160120146e0283ad2b806f4b00142d200de96002000026cd00561fd7a085852402b2142c012015a285802402b21000044430020000146a02748a01bd24004000de9200285809009b2c0140e77fde821614900ab850b00480558a1600900ab84000111040080000519809d22806f470018000de8e00285809009b240190a17fd9d042c29201550a1600900a9142c012015509d22806f4500100037a2800a16024026c7004108b244e84d99361027a3a4c204d19180002b4000110dc0080000514809d22806f3d001c000379e800a16024026bf006638ffec0000886a0040000289c04e9140379d800a0001bcec0050b0120135e80232a37e26160900886600642c0240289405075a5700de7200285a401bce400400004d76008472a37e6646c1ee3a43c5015ce40b197a014000ad7402800154b98bc6dd73e074878a02b5d00a00056bd91a2da32300005528000088560040000287404e91403798800900006f3100142c04804d6600c063ffd88520040000286c04e91403797800e0001bcbc0050b012013588023283bf132160900884e00510b00900a190141d695c03796800a169006f2d001000013578020f877e2621280100000a17013a4500de560030001bcac0050b01201356802019b1df99931b3140013f203078e58d98a0009f7017b68edd98a0009f501ca51db0000051328951db461c13250e80a000502098040858240220c80142c0240282c05075a5700de3e00285a401bc7c00400004d4200ac12bfea16012014a8580480518ba0858a48053c285804805042858048053c20000882e0040000282404e9140378e8008001bc740050b0120134f802810e74a7e667410b14900a6850b00900a7142c024029a1000044150021c01d22806f1b001000378d800a160240269d005020a53f12858240220980190b00900a050141d695c0378c800a169006f190010000134d80200d20a53f533e8348294198c8a0efccce821629201450a16012014ca160120145080002206801fc03a4500de260020006f1300142c04804d2a00a07dc76ba0280014308000050c2858240220580190b00900a7a05075a5700de2200285a401bc4400400004d260087b8ed8eec3bf133a0280014e3c2160900880e00710b00900a7205075a5700de1a00285a401bc3400400004d1e0081b8ed40000880a004000029b813a4500de1600200001448001bc2c0050b01201346803201691b1c33100c008000053502748a01bc240040000294000de1200285809009a2c01015f246c714c8d83dc748f1405089104d8efc4ba0280014ad73e0748f140532e80a000532e416f1b1dfa99ccb6c77e657898c2db1dfb988b042c12011fc803b0216012014ac0a0eb4ae01bbfc0050b480377f800800009a04010d2000023f70040000294813a4500ddfa002000014c820006efd00142c04804cfe00c0028d1b1fa8020000149c09d22806efb00100000a5c1000377d800a160240267d004057ed013d042c524029400011f98020000149409d22806ef900100000a541000377c800a160240267b004050c4809800011f8803180748a01bbdc00660000377b800a16024026790060218a800011f78020000148409d22806ef500100000a441000377a800a1602402677004218b2610c5134ec39b2eec702637b1c09939c7026cc71c09f6bde09f6cda0984000011ef802880748a01bb94004200003772800a1602402667006431954e3000023dd0040000287813a4500ddc6002000014f08001bb8c0050b0120133280218cb2610c584de5c6dd34a8c13932a304eb9a8c13735c609bba6304c00008f3c010403a4500ddaa002200006ed500142c04804cae0081c0970c714a4c218a24e51c0970c71ce928e04b8ce008fb49c09719c011cad9612e3380231472ab5c67004628e5d2b8ce008deb4cceb8638e6c876418efcca00000a25fd320c77ea69456899063bf73228e6418efd4a947320c77ea648c9800028c587c1ae3a478a02961b042c12011da802858048050e0a0eb4ae01baec0050b480375d8008000098f401586858048052c6485b0480508a1601201422f835c83ad23d701490a1601201490800023b3004000028504e9140375c8008001bae40050b0120131d802811a167c1ae41d691eb80a3850b00900a38400011d8802301d22806eb7001000375b800a1602402639005039c5464c0001448000051285824023af00642c024028105075a5700dd6a00285a401bad400400004c6e0082bce6fd1ae41d691eb80a1868858448050c23f5ce3f13000023ab00740e91403758800e0001bac40050b0120131980321422a7c1ae3a478a029c4000029c50b048047520080000512858048052c283ad2b806eaf00142d200dd5e0020000263100438a1363a7004000029213a4500dd5a002000014a0006ead00142c04804c5e00d022a136c3a4500dd560020006eab00142c04804c5a00842ffaa88000144b7e284fc4e171427e6693c27e25f2a9e13f330000239b00683a4500dd4200380006ea100142c04804c4600cc719500002399004000028c4e9140374f800800005120006e9f00142c04804c42008af636c2c12011cb802000014a8580480508a0eb4ae01ba740050b480374e80080000987c0109492304cd98ffea000047260087246fc4d79246fccd193000050890f7360748f14050e0b5e140014382f835c748f14050e09c000008d32004e914036e9c0020006dd3800400004cec023ba014000ad6c1ee3a43c5015b468c00014cbdcda1d23c5014282da0500050a0b64885d7828002b68d180002897b9b43a478a028305b40a000a0c190e446ebc280028105af1400137c0c1011510099ee6c0e91e280a65af0a000a65f06b8e91e280a671928a9ee6d0e91e280a25b40a000a2511e529bee6d0e91e280a56d0280029603e5281367082a5353a014000ada400005132f5859409a317016b0b283321d22806e81001228594095100002947a1142ca0cce13ba2ca0ca8277459419b1af0a000a31931775a12800002896bc28002845de1775a332528bbad2990bdf768cbdcd99d278a02608194bc2f7dda533a0280014d0e681312a75050002961a0400051288ca62dea0a000524302be3109886ed8b546460000aa5000011b0802748a01b99c004da77884ecc50004ea0db7f7788cd366e7b16b29b23260000a316000011ad80249c7109468c00014235200002899e94271c4670ee84e3894d7f138e232a593d7f138e2532a724e388cb372e4945114c4282d19180002b644732167a201a00a646d38800009e7806600991b2100000279a0188965528000053319300005320000279601a0965800004f24020da5b519f802256c2c13000009e28047796d467600825b8b04d8c3dc72a00000a2400002845d5476cd070e0993f8ed6cc50004f2c8a9f8e0983d8ed439e8e09a32c00013f0f81e00000231a801dc03a4500db430008001b686001ae0102f9af8632519600009e8400004f4200002668100004633002000027a813a4500db41000a16024027a8100036d0400200002754044d2c7cd7c33946460000ad9d00a000568d12085824023270050b012013cc0a0eb4ae01b8b40050b4803716800800009d78056053561f6fc6023d042c2920156285802402ac400011928020000278813a4500dc560030001b8ac0050b012013ad00c84a6ecf3edf8c0c67410b0a480548a1600900a913a4500dc5200285809009d58040a6ecf3edf8fe147a014000aa648536673cfb7e3f8718536796bcfb7e3f89185367b5bcfb7e3f8918c8c00015b0000231b00400004e702748a01b8840070000dc4200285809009d180602535609ab7e303190b0480463200a21602402728141d695c0370f800a169006e1f001000013a100814daaa26adf8c14631700400004e302748a01b874006000370e800a160240273e01029b9dd44d5bf1838c800002790606535609ab7e3f8519dc14535a3a9ab7e3f8719d414535e369ab7e3f8718c3c010000136c09d22806e15001000370a800a160240272e0140d6dd684c00008c2e005900e914036c9400285809009b204000db25000b9003923a028001462c1c0858240230b0050b0120135c0a0eb4ae01b8440050b4803708800800009c980561a16012014ae8216292014228580480508a1601201428200008c24010000135409d22806e0f0010003707800a160240272201408d0b3a0858a480532858048053200008c1c010000134c09d22806e0d0010003706800a160240271e0140c315d014000a24000028942c120118280321602402688141d695c03705800a169006e0b0010000138d0084f866cb1e0c7e26c00004602008000099a04e91403703800c80001b81c0050b0120138900c0639544c00008bfc010000132c09d22806e0500100000a384000dc0a00285809009c380465a3b7a0858a48052a1609008bf40100000a2850b012013240a0eb4ae01b80c0050b4803701800800009c28040b3f1c1321609008bec013042c04804c70283ad2b806e0100142d200dc0200200002706010028ed400008be4010000131409d22806dff00100000a084000dbfe00285809009c080403020e0993086289a0c0bf1c331a1817e38a6ec705f8e2983333fe38a7723fe38a7025e71c530604cca38a6738fff5ce981df8980001172802000027104e914036f58008001b7ac0050b0120136d00a0ad2a1609008b8c0190b01201378283ad2b806de900142d200dbd2002000026d6010ca5ad9fa516fe27a9ea8b7f33000022f3801480e914036bd400285809009a4100036bd40022400bdced28c98000289474050002821100810b048045b600a16024026705075a5700dbc200285a401b78400400004d8c02b07b9da8c90b60900a542c0240295d042c524029c50b00900a7142c024029e1000045b2008000099413a4500dbbe0020006ddf00142c04804d8402819dece098000116b802000026304e914036ee800a0001b7740050b0120135f00c843e6704ba02800146200001462000014b0a1609008b540100000a542c04804c20a0eb4ae01b76c0050b48036ed800800009ae8042d07cce1990e914036ec800a16024026b60101f33bf32a56db41f33bf5349f98c1fea5154fcc60ff73000022cb00400004dc2748a01b7440070000dba200285809009a980602f860c25000022c900400004d42748a01b73c004000028900036e7800a16024026a2011ac7c306330b0480458e008000052a160240266141d695c036e6800a169006dcd0010000134f008163ef860ca6c0000458a0087c307f99504000289a7eb1f0c1fea67b63e183fdccdf7c307fa946547df0c1fee60000457600800009e4e914036e08008001b7040050b0120134300a0f3486128ae40100001349d22806dbf0018000db7e00285809009a08046b39a4319f5673487fa9a32c000131088020000022df8013a4500dacd000c200e484467800027c66200027f05d1a940000299740500029633c00013a33100013e8348e48cf00004d8cc40004f60c7715408000a5442bee6c0000277053a8ae8050002b68cf00004d33100013a82e97a9b4a0e60261090581c128a4000027c400004dc2e8140009b8400004d208060a50253a014000aa5080843052833610dd8e50a600001310bdc21825c68a7087a96b8d1cce90860b16653210d3b71667310e81400099107529a53200013cc7871bb2832a640002697dc38dd9429fa94637650a6a023026964e00004d8bb828c102544d380001322fd828c10677960a3042981e0a3041956cf0518214c5d8c1024a2ad76304195a6d76304298775ad200b75a12fd7c9684ce8140009a8542672930e99400099878471aced508ba650002621800002945ed349c13223da6fe9c33c794dfd38a7dd37f4e29b9219382511692181a329b9fea704ba2d3fd3a48a65c0f9da58d0383ce0951302a383ce19a8e0fcda5301c1df1c32aa383be38a68cb00004c4220f7360749e2809f416bc50004fa0be0d71d278a027d07a042c120112a802fc020eb4ae01b56c0050b48036ad800dd00b07e1844946485e09009f142c04804f8bdcd820eb49eb809ec16bd0b152013d82f835c83ad27ae027b050b012013d820000894c0142c04804de809d22806d5900100036ac800a160240276c0504187e184ca32c00013a200002745ee6c0e93c5013c82d78a0009e417c1ae3a4f1404f20800009e4142c1201128803000009bb0141d695c036ab800a169006d57001000013b20215861f86153d00a00056b60f71d21e280ada33c0001362f7366749e2809dc16cc50004ee090d7ac54204ebc140015b46780002645ee6cce93c5013a82d98a0009d4177cb15083346885e09009e67442f0120154b7be0922a10a70af8248a8439f7366749e2809bc16cc50004de0bd64f708333dcd820eb49eb809b416bd0b152013682f835c83ad27ae026d050b01201368200008914013a4500da9600340001b52c0050b0120139a0322fea4f7360749e2809ac16bc50004d60be0d71d278a026b0400004d60a160900890c0100001362000026b405075a5700da9200285a401b52400400004e58086d7fd4f736083ad27ae026905af42c54804d20be0d720eb49eb809a4142c04804d2080002241004e914036a38008000099100036a3800a1602402724045fb47e2647b9b341d693d7013382d9a162a40267068efc648fccce919217e0900ad6f44d8c91fa9f736683ad27ae026305b342c54804c60e4cb8c91fa9841ee6c1075a4f5c04c20b5e858a90098417c1ae41d693d7013082858090098413a4500da7e0020006d3f00142c04804e0809c9d014000a25b07b8e91e280a2527000027c5ee6cd075a4f5c04fc2d9a162a4027e16fda2ba0280014ad83dc748f140528000052be0d71d23c5014b3800013a2f736683ad27ae027a16cd0b152013d0d1f68b35e140014ce4e00004d8bdcd9a0eb49eb809d85b342c54804ec3c2ed35af0500056d6f16d01336f141560cd410ed012fab043b40ccf7360749e2809b16bc50004d8be0d71d278a026c583a4500da410008001b482001124527b9b33a4f1404c8b6628002645990c9353dcd99d278a02796cc50004f3b78490132b661c2481983650e19c42e605cc5a4e75cc425db3ae6233465800026905200000443200a160240260c04e9140368f800ba00001b47c0050b0120134202f2cd6fe24a32c00013382000026706c0000110b8028580900981013a4500da3a002000026d81000368e800a160240267c048b66b7f328c8c00015b3a014000af1e10b0480442a00800009b205075a5700da3600285a401b46c004252d9adfd4ce8050002a45083a4500da2b00084bf96fe66cb2b25bfa99561799c33522f338a63585545866069c55458a6323000056cf835c74878a02b9c42c04804f102159f0e09a5605d0e199eda0ba1c5335d6fdf1c33566657c714d1935e85ea9009d16bd0b152013a285824023fa01000013040a0eb4ae01b40c0050b480368180083dd2d46460000ad9d00a0005738748a01b426001095ed209a4a07ba43337b41ee914c6460000ad8caf5d2c33be17d74b14c50000023e20142c04804db02748a01b3dc006a0000367b800a16024027c812cb8740500028a15042c12011ef00800009cc141d695c0367a800a169006cf50010d3a014000a914210b0120135c09d22806d0280040685b1639b24aced9dd29c1318296d9e861609a5e18a8e9140367dc00217e19bf369c13211271caf835c748f14052be0d71d23c5014cc929a3b64963b5f06b8e91e280a592b494704ce67e3b52d47c704cbdba4f8efdcc858240239a011041d695c03669800a169006cd30011a7fe9630dfea97e254480000508cfdfaa5f99bd893ea97ea6c8faa5f997a947d52fd4c4df54bf32b09bea97ea68cb00004e8d1a000008de804e9140366180094e29467800026c6620002761c7f8a9cd519e00009919880009c8400002897d454e04efb4715383373f59c0946353f30670a662e49310001322ede4552ba0280014b3100013cd37916007b9aab83b8099af148c55e6a6422af0262f74b4912f6904a4a5a497b48667a927ff6914da4bf7da4534658000279c42c120119700a0eb4ae01b2740050b480364e8008e56a759928cf00004d27fff2b53ad4a33c00013b47ff95a9d6a6a2e6b53ad4923a028001422d83dc748f1405089085809009b85a0d25a84c3ff2a574050002996c1ee3a478a029900000a65f06b8e91e280a650b01201350d01a4b50987fe674050002896c1ee3a478a028947c1ae3a478a02890b0a4a81217c22ea0a00052b61471d23c5014b2d9585254090be31b18946a4981090be114000014480000508c19a92604242f8c736f14c08485f28cda927f04242f8c5c19a927f04242f9468d49bb821217c62a833526ee08485f28d19600009c41881ee6c0e93c5013240b5e2800264817c1ae3a4f1404c902480748a01b322001000366440025200b1ca32c00013782000026f05ee6c0e93c50131c0b5e2800263817c1ae3a4f1404c702000026381d03a4500d98f0008001b31e00100001327008e8c8c00015b3a014000aa5b07b8e90f140552800008ba804000029611068910bd00a00056b60f71d21e280ad9f06b8e90f14056800022e60100000a48781d29cd8c8c00015b1085a401b1dc00421a6b648cf00004ce0bdcd99d278a027f05b3140013f8307bc98d04fb9b33a4f1404fa0ba37931a19f7368749e2809ec16d050004f60c3aeb931a198c8c00015b01e66682652973343319180002b60000459402044ffbee6c0e90f14056b5e0a000ad7c1ae3a43c5015b4a539f8991ee6cce93c5013882d98a0009c417d941ce7e6766280026f06a32839cfd4f654f0739fa99d014000a25b07b8e91e280a251ee6cce93c5013582d98a0009ac16c032ba0280014ad83dc748f140528000052be0d71d23c5014af7366749e2809a416cc50004d20d201967c1ae3a4f1404ce0e1ef036a9193dcd99d3fc5014da0347b9b33a678a029b406000045540232de0309f7366749e28098c16cc50004c60b9d103030991ee6c0e93c5013082d7581830952b5e140014af7360749e2809f868eb15b43198461cada194a7e30e56d0ce67b9b03a4f1404e42d78a0009c85f06b8e93c501390c81d22806cb08004000d9610008f362d2421d014000a516c1ee3a478a0294687b9b33a4f1404dc2d98a0009b85b1cd8b54a000014cba028001462d83dc748f14051880000518be0d71d23c501462f7366749e2809a85b314001350d239b16ce80a000508b60f71d23c50142243e0d71d23c501422f7366749e2809985b314001330c2acd884ba8280014cb61471d23c5014c8e27559b1199ee6cce93c5013e2d98a0009f1e9b36212fd29b362333e0d71d278a026c70cd66c4252e25359b119d98a0009e5c794d66c4a6e6a71788cbfbcd4e2f129a32c000132c09603a050002634046806e00e9140365240020006ca480070801ca3260000a2528f0000044bc02000026d405e070e8c980002940000294000028c4000029a1740500028c4000112d00800009b30100000a341a0f1160e80a00050880002256010000136202b00a715410000a66810001490cf8d69cd90b480361680081eda70279ed834619a3260000a3160c0000112300800009a90110e2a48d180002846810001410ba05839b50200029c792583813467800027705d3280013e40b5c72c1c09e9940009ee070eeda1c19910b480360f80083e1cd5010002967e53e381347ff1c12f73ff8e19a3260000a31603495d00a00056c868da5bf7416904c6460000ad8461ec82674af4f643336fa5aa32c00013f0aef2de904c65800027a182b3de90cd1930000528d000008808047f5491a30000518bb933fed1a30000508f2530fc4f40280015b468c00014cf1d30fc4c00002661940454c3f3319e00009887022b3c8fd4d8c3ea77fd4000014480000508de539f8987a99cfccd259cfc4b89a59cfccd5b9cfc4bfba6c542fd4c2120704c0e29452000013e2000026e1000013282e8140009b8400004e208822a50253a014000a9142000004de084a08a94199c00009b1990000998662000261068e0ceeca0cce00004c8cc40004fc3534a08a0518a74a09bb828c73000009d1740a0004ee0cdca08a7438a66c59328229d0e3988740a0004c894694d29900009e5fc18639419532000134bea0c31ca14f68e1086c858046e1b038a44000009d14da1cd4812da1c0999112e3d8e0cf40a0004c60adcb6838263699b4129aeda66d0cd3494b00b696a00000a25b572ca4134b177eb52198e2ca904bb0e2ca90cc3fa9210edb5ff54a000014cba0280014b4db5ff64c4da3f128dac9b47e6643da3f129b251ed1f999475d51fa9a32c00013a3418000022940560f079b32da519600009b100001362000026217c1ae3a4f1404c4200008a301000013482000027a111cc8b04a7c1ae3a43c5015b19e00009919900009f19c1ae3a4f1404f8a51e51cc8b0cd080004e8d20d71d278a0274674c000056ce1b247322c533e0d71d21e280ad8d300004d33894fdd9162982653f76458e6c7c1ae3a4f1404f2000089901f03020b22c12532000134ce0d71d278a02691f140b22c32ba8a059162983bd96092c809decb0ca899af57dd8e0ca7abe5e31c19cc170fd8e0ca556b87ec706734658000279c00004438081c1fe24a33c000134bf420e0ff328cf00004ed3420e0ff3346c383fcc91ea26c383fd4a951361c1fea6740a0004dc24382c9d328001350cc40004f2afc454e994000998662000269763c4d8f88b58099ed29464c0001422400002388121db5a8d180002999279d1cb413875472d0ce3cd1cb4333b1ae415632a31ae41563350a894a3260000a671f90a8b519300005120000144daf844413683088866c2c222097d48b088866820b2da4f718296094a78c14b0ccf2bd44334658000266130a81075a5700d6ae00285a401ad5c0042d861124919e0000988688c45426a963260000a58cf00004f880000518d222a1368cf00004e8c262a1025d00a00056b60f71d21e280ad9b13a62a10668cb00004c8b92ea62a10a725d4d3c610e6827b840978ec9ee106650d923a028001422d83dc748f14050890000026105a7c8aa574050002996c1ee3a478a029900000a65f06b8e91e280a6400004fc341f22ce80a000512d83dc748f1405128f835c748f140512000027a12be49aea0a00052b61471d23c5014adecde4809b2555a6b500000512b1d61a09e39450d0cc0006c23800456fcd04b5eb7e6866740a0004c8b60f71d278a02644869aa293a050002796c1ee3a4f1404f200002797c1ae3a4f1404f24bd5353a650002696c26e3a4f1404d34d2aea809df182baa066000360ec00203a6b49b151c3412b15470d0cd196000098844000011d0942ffa4e80a000512d83dc748f140512919e00009f16f2d09f897405000295b07b8e91e280a500000a57c1ae3a478a029633c00013a3472d09f899af0a000a67233c0001363c52d09f996bc140015b0001b05a001178a5a13f5378a5af63fb980219684fd4a3f4263e3d6805b4278b19ee6c0e93c5013cb5e28002797c1ae3a4f1404f38748a01b04a0010003609400207f586fa17c224f7366749e2809a5b31400134a30feb0df42f845ee6cce93c5013ad98a0009da61fd61be85f08c07fa8aefa17c6252a5f8ff515df42f9c54a5f8ff515df42f9c63a4500d9bc008001b3780102c004c2ac07414000921016c1ee3a5e280921014203e400e91403605c0020006c0b800512006962000025481741400091f016c1ee3a5e28091f010000247c05f06b8e978a0247c04000097b804e9140360540020006c0a80040000921c012c9ee6c0e91e280a085af0a000a085f06b8e91e280a08440000110140080001242802748a01b5b30005500000dad980021a4740280015cb60f71d21e280ae71f06b8e90f1405732800025281749400091b016c24e3a5e28091b019b830b29ba0d4000aa6536c1ee3a5bc50154ca6c0000aa6537c1ae3a5bc50154ce000094605d35000246405b09b8e978a0246406507418d94dd06a00056ca6d83dc74b78a02b6536000056ca6f835c74b78a02b6700004a102e9a800122e02d84dc74bc50122e02885b54d927000049f02e9a800122a02d84dc74bc50122a0308673cd9b09b8e978a0244c061fccf01326c0cc4d27809f7368748f14052b68140014ae8269b61066462c06041d695c035788008a03811954a00001422e80a00050880000524200001408283ad2b806aef00100000a0606808cb63a0280014cb820eb4ae01abb40043ea36ba014000ad8000096f8042b7a8c275564d4c633112083ad2b806ae7001d802ea36a4000025b20100000a3840b1d4613254aea319a1000052c396674c6332000012d30087dd4612a581c4fba8c662fe74c6329400012f833b6927f3a63398000096580482251b50000053283ad2b806ad500100000a241128b7f133b62cd6fe67138b35bfa99d014000a08441c1075a5700d59e002300d29b00002b64c60000094c1741a16510637aa6d8000049e0cb6c4da5000049a0b61271d2f1404a3033b7579bb09b8e978a0250816e4dd5e04f40280015b4ca9cdfcf859c098000091415c8e5400004860cae8edadb9f0e09a53c0000a2508735a54a7800014a000014a000014cba0280014cd1ad2cd396b5d094e5a133065ad69b419684c8e80a000508b60f71d23c50142243e0d71d23c501422e9280012240b61271d2f14048903378fffc94a7800014b29ba1a80014cca6d83dc74ef14053329e000053329be0d71d3bc5014cba6a00048702d84dc74bc50121c0ca3d11fffb34a6e86a00051329b60f71d3bc50144ca78000144ca6f835c74ef140512e9a80012140b61371d2f1404850288c48fffd97405000295b07b8e91e280a500000a57c1ae3a478a0295d25000241816c24e3a5e28090605cd6247fff4d8e9a80012040b61371d2f1404810308ac8fffd95133a6a0004be0b61371d2f1404be0c26ac8fffe994dd0d4000a5749400097416c24e3a5e280974173d6988fffe99a9ac8fffe9744b4d647fffcce8280012b82d83dc74bc5012b83703e0d71d2f1404ae09d22806bd68004000d7ad00090247f8913dcd81d278a027216bc50004e42f835c749e2809c864000011ce802748a01b54b0004000daa580020091fe24908740500028216c1ee3a478a0282110749400094c16c24e3a5e28094c16b9bb8247fa95280000532e80a000538b60f71d23c5014e2000014e2f835c748f140538ba4a0004a20b61271d2f1404a20d1ee8b23a4a00049e0b61271d2f14049e0b9dba6bdcd99d278a026216cc50004c42f2bae80991d2500024b05b0938e978a024b0707aa6a9000014a8e1875404d9d1d5012f4ee8ea8198000090c17c1ae3a4f1404f263679a97b34f013d2500025e16c24e3a5e2809786f66bb883308384a232910000027c400004d429448da80000299740280015a9169511184d12d2c37918cd967a48c66b1da461291a98ed2319e1d31da4653370b236942c59184a0eb4ae01a9b400561f2c5918cce4a369270e128c254c384a309a180000046d200f4801d22806d45c001f600000da8b80021665b455035e280027e81f40000024ae013a4500d7750008001aeea001000025ce01135364586491830f06826800027305b3140013ec0b6233536458a54a0000142200001410800005342000014582d78500053433400013882d98a0009f2069119a9b22c536366280027b8183e33536458e5420000a26941cf19b3c8b00468400014b11abc66cf22c031908506bc280028a19a00009a416cc50004f10306c66a6c8b1ca8200014cd020002861a2000052ca14f93600001328380f9352400024bc07460f2026ca1af0a000a519a000098416cc50004e9031dc55420000a268100014628857dcda04000508c034ee026607b9a80000925018f83b80995b01887c18d3033631340001350b66280026e818ea2aa10000513410000a11442dea6d04000299806bd404c8000048d80ca83ea6b8c3d404cc0f5356a10750134d00004f2d98a00099e07f31523afe66f06dcc04dc38041502169006a2f001684a29000009d100001350800009f85af140013f0800009cc142d200d45a0020182940948d7828002b9c00001388210860a50666400026219880009d867000026468e1bb1ca0cf08609d1c29842182c5994f90860b7e733990b480351080083a94d28f0e37650653ee1c6eca14c3a4d18dd086002330d78a0009b108c09a4803051820ca95d48809b58e04d570e0409a85042d200d41e0023194b17b19544ccf58db3c9dae95182659d78da9d3b1d5a304d0ee36943e53b186509cf94ec629e73dd1cec6399af140013e3c21690069fb0011fd49086cc50004e8b77f55280000532d785000532d98a0009b1a6feb235e1400144eeeffa95ee3f131ef57fd52f57fd9cd6ffd25d3f92dfccbf49fc96fea6a1c020681075a5700d3ce00285a401a79c004000097a05e39b169000009b100001350800009f85f06b8e93c5013f0800009ac141d695c034f2800a1690069e5001000025d810e6c5a9f06b8e90f1405529340001330cc80004f433835c749e2809e867000026462f3b36213f06b8e90f14056d340001310bab3b362335080004e434835c749e2809c86900002698f6cb66c4672ad96cd894cc04083ad2b8069db00142d200d3b600200004b1021dcd88493e0d71d23c50144a0000129a02000027e10ee6c425f46b8e91e280a5a04000528f9e773623335c6ca904aeb1b2a4330000128a02508a4800002645f06b8e93c50132225a1354200013cd20d71d278a0279a2000052c7be5a1026b4c30812fb3a6184199d008a58000026c5075a5700d38a00285a401a7140040000936043981350000126e020000264417cc081357ac7020cc133e0812dd4cf820ccc3e0d71d278a026613041d695c034dd800a1690069bb0010000248811fd491f36b8e93c501310cc40004c43380001322dd9dff54af835c748f14052be6d71d278a027c66200027c670000279a6ceffb3e6d71d278a0274662000274670000269a5ce3f12b779738fccc790dff4a6a18fc4aa59750c7e67e949ac31fa99af1ffd21c4c8df89522646fc4c748a01ad6a00100035ad40024e0062b168b818220463410ac464800004e8800009841000013782436268215894a6c646bc140015b069713410ac4e66458a392d08522011a5247684291008c71357a456272a200009941876574204dc6aa2935e14001422434754d5100004c432368140014ca3bf1aa0278ebc6a819e4ab1aa066588c31104a9c61888662cd09a497ce10252b5f38419882b4529a00009d1867eb4d4dbaff6813756e3b41982d7fd27cda7e250bbf369f9990b48034b8800800012cac2714abf4e6bfdff9c099af280025d07a07c03a4500d67d0008001acfa001de00b73fd15060104c0d9140012d82dedcff4800004d880000988400004fc2000027105af140013f0b6450004b20b866e7e4a68000264674c00005733200013e34c40004f42947943373f665080004e8d040004ec33f2a77b73fa69c4aecadcfe9a080009b860f543373fa6c506bc50004d42d9140012783dd6e7e494c80004d33100013308fcaeb73f653200013b310001310d1e575b9fb311c35e280027c5b2280024907b6dcfc929a00009e66200027451d3d33534000134d310001362f3ce980993a69a606620699a557053012b15c14c0ccd83dc749e280998689445200001363883ad2b80694700108e89a8000093856578d1013b2280024a18bc7f910cc000048c2e11a23f12b70c688fcccb6e3692ec36a304a961b518266c8a000911d3c5246573cd5a7acf0130d3a6b960c2984060902c4a22000009716d05531092000013cbe0d71d278a027900002546de0aa6232a50000498becb782a9894d96524154c4e680b3db119294000124c25e0b3db129459ef059ed89cc40eac5a23d0dbd588c95cc36f5625292e61b7ab1399718ffd132b7632d0fef844a38a6ec65a1fdf18ac714dd8cb43fbe51f4e08cdd8cb43fbe719ee6c0e978a024b05af280024b05f06b8e978a024b05603a4500d61f0008001ac3e001220162740a0004d8b60f71d278a026c587b9b23a5e28092416c8a00092416fc9d028001322d83dc749e28099100001322f835c749e2809917b9b23a5e28091c16c8a00091c17f62a3a650002799b09b8e93c5013cd1d2fb3674c000056ba850002696c28e3a4f1404d3389539c04f4ca0004eb61371d278a0275e53eb0133e0d71d2f1404bc3439e2935e1400144a3dcd91d2f1404b42d9140012d0e473cd6d028002951ed8cf0133e0d71d278a0279518268096bca0009386828e304d0338e30733229a8450e8ed2000013639691c1c12d7828002b612d23838665a47238ca66c8a00093194dac870ca7a6d6438a6b3be1c124dd4cef870ca9a99df0e19a700e91403672a000ec018944e8140009f878f0268e6212443a6500027a19880009d146a4d1cc4654cba650002761a6200026c76349a39894c89892f9a3989cec497cd4670e674ca0004d43858cd1cc4a51b116b01330b69491d43b6b54ae80a00052d2876d6d411cb4129d90ac11cb4332d89c6d25c2c26304b2ce584c619b85044a252000013a2000026612227516a00000a65000009385e259c44132508975c48866dcb3848e1991171e4412a45c79104d2ed169224e9104a24249d2219a55a2d27544a9104a55c2944a910cce8280012182603007ea2749400090419100012108e93c8fc9274940009786440004b8b1772791fb2931d25dc9e47f4d25dc91f11ff34bb924de3fe6957263b0b1f08c7dba262fd9536e898bf6648cff4443a5a7d0c3fd240000279740a0004f329b4fa187fe54c80004d348524d1f020be118514668f8105f18d01b4fa187fe49b0e0b47c082f84548705a3e0417c2310d0c3fb22521c0d0c3fd24f938e06861ff941238e03020be1191c1050c082f8c67b9b03a5e2809716bca0009717c1ae3a5e280971e3203a4500d58f0008001ab1e0012c4a27b9b23a5e2809516c8a0009518f2a62d2c7b9b23a5e2809316c8a0009317cd531095274000144d4797354c467ca7c6a9894c7f29aa988ca8f29aa988cdc2c52800025447a68a52800024c72d9a6ba014000ad8000091144596d3404f396d7ed067a014000ada4b6cb3833ca5b5f1670a6aac517054ab34908000013a283ad2b80685d001705e9ac095280000532e80a000532000026c5075a5700d0b600340bd3581320eb4ae01a1640042e8af5832cafae8af5853000009a5075a5700d0aa00217a693d68672f7f749278d0410633e53cad0ff5259252d3cad0ff72800002895f292c8687f023f286564343f83181494439a1fc08bb1292887343f8319d0500025616c1ee3a5e2809586c1a313a0a0004a42d83dc74bc50129080001290be0d71d2f1404a42218a48e80a000508b60f71d23c50142243e0d71d23c501422e928001270b61271d2f14049c2613a8e19a94f000029653743500029994db07b8e9de280a6653c0000a66537c1ae3a778a029974d40009285b09b8e978a024a194f0000282196e630c04ce9a8001230b61371d2f14048c2ac8a218097405000295b07b8e91e280a500000a57c1ae3a478a0295d2500024216c24e3a5e2809086f68a21819b1d3500025c5b09b8e978a025c653c0000a31865cb0c04a899d350002545b09b8e978a0254653c0000a11ddae58606695d2500024c6d67ae5860a629ae58606508ea6b97f861cce92800124b61271d2f14049363279025ee63279066381d23945a0000048a0c168ed24a0423632c1c12a594f000028c653c0000a718ea632c1c33251438cb070ca53c0000a594f000028c6ca1c65838a6a1c20960e29532270e104b071cd6337d0e194a7800014b1b4c66fa1c53618cfec38654a7c2105fb0b06a10448df85b30ac160d4208918e82105fb090835082245441082fd84841a8411231e04a1458350820c4a04609428b06a10438a5b282304a145835082247814118257e20350822469ed60ab0c2e447a169d2c1a841062542305a74b06a10438ae141182d3a58350822463a4500db28020006d94014c2b40ba011188000095604000095b0142c090095606320000256405ee6c0e91e280a316bc280028c5f06b8e91e280a31610b00900a2a05500b740280015ad83dc74878a02b6a400012ae02f7368748f140508b6814001422d922175e0a000ad9ee6d0e91e280a65b40a000a6643911b35e1400144a1600900ad82822a201341167290cd29e0000524320d00312a740280015109020544c5b29b00002b6a040005120f4d11884c2c012015b525344623329fe89894ca6c0000ad8000028305aa77884c88b8c6ef119afe31bbc4a647812ab71bbc4a6536000056d2a600005329408000a5851f11fc42654c0000a26810001490f7711fc46654c0000a5a0400051c3cfc47f1199d014000a51ca139153a828001463408000a247eeb937a828001423c55dc813397b5a90b024025f04000028b05075a5700df3400ac422d6827a4500df2c00a0ae24b5a19910b024025b04e058cf45a858048052800012c82858048050a0a0a69c882641267220942c0900954107899c8866740500028e161c1592a750500028a14977ab2dea0a00050c372fd1904ca6c0000adba748c8260894e9190cd29e0000512885812012482e80a0005089083ad2b806f6e005609d96a5342f02402950b00900a5000024705d042c524029942c02402993a4500ded400a0be26c82642c090091417405000289441d695c037b30021526c82521833049526c8663a4500debc00c0a688e095289a238664440f45aa542c0240296903d16c83ad2b806f4e00562d1d104a0eb4ae01bd2801a0b4744133dcd81d23c50144b5e1400144be0d71d23c50144a20eb4ae01bd180142d200de8c008c5d7af7368748f14052b68140014a386c0aac4c420c156254a6c0000aa5000009717994060ab336c384060ab5398d2e060ab53248064ef59952ca7800014b408b5064ef5b982ca540d372c08b1e5652a069b960c6862513dcd81d278a027c5af140013e2f835c749e2809f1e0f0098949d014000a25b07b8e91e280a252700004ad02f7366749e2809d16cc50004e8b61c98b5d014000a56c1ee3a478a02940000295f06b8e91e280a59c00012ac0bdcd99d278a026c5b314001363487262d9af0a000a251ee6cce93c501322d98a00099181f931096d028002965178fc988ccd78a0009a614117931197b9b03a4f1404ebda7045e4c4a65068065380001330a1144c40004d60bbdd153800013108000052ba0280014a000014c80000518cc40004d20d1ee8b4e00004f891ccdd351eb65d0134c40004c60e2774d46c537404c00002797d1f74d483ad2b806ede005e333dd01399ee8fcccc0820eb4ae01bb580170722900000991000013e2e81400099141d695c0376900216b93524c80004f33100013a2fd2dbc8134c40004d8e565b79066645add1ede419b1075a5700dd840086e04d29880009a5faddc10253b37ddbb820ccaae3693dd54609469dd5461983ad2b806eaa005e299cf1cc4a6e141075a5700dd4c00c82762d22000004e8800009985075a5700dd44008349f109465349f119800002895b979273e2534ae56dd273e27308e94f88ca6d71d29f1299075a5700dd140089f1fc49261a4f8fe6548693e3f999ee6c0e93c5013e2d78a0009f17c1ae3a4f1404f8f035a93a02800144b60f71d23c50144a3dcd99d278a02745b3140013a2dfc5af5d014000a56c1ee3a478a02940000295f06b8e91e280a57b9b33a4f1404d8b66280026c68fc5af647c1ae3a4f1404c8b571158957955c45666aaaa36accbdbd5546d5a9a86c6faf4b000004d8c446f589740280015a0000144ca5446f5999632ddeb53268e12deb32a51c25bd66601b7ac493fc1b7acca767f836f5a9b814a6887c0a534841d3032812f736074878a02b5af0500056be0d71d21e280ad8841d695c0371900285a401b8c80158ca981941985802402b93a4500dc5c00c0006e2e005e52a60775a531d22806e2a004941997136afe0c650666db4dabf851e8050002b5b07b8e90f14056cd22833160dfac08c83ad2b806e1e0050b480370f002250665c99bf5831e2283306b9e6fd6146c1e07f4cb0d2ce544d8e0fd358356023f1c1d8d3583560636049961a594ba014000ad6c1ee3a43c5015b374e0932c34b39d7828002b6c9e849ac1ab011d890ec24d60d5818c858240227c04e914034ca009f00000699401784f062023e2000024d04000095e050b024024d05f242c090092c17b9b03a478a02896bc28002897c1ae3a478a02894000044c80a0eb4ae01b7b80142d200dbdc00982c34920bdcd820eb48f5c052b5e858548052be0d720eb48f5c052a16012014a858240225c04e914036f50020006dea0050b00900a08504342c000048e0a160900895013a4500dbcc00e0001b7980142c024029c5e4b4a914190b0480449809d22806de2004000028900036f100285804805289652d6c2c090090c100000a541d695c036ef00285a401b7780100000a310a4eed09910b0480447809d22806dda004adffaa0400052bfca2dfc4c7bb7f12ad3bb7f3300001290ba02800144b60f71d23c50144a216090088701a1a4fd5270ba0280014ad83dc748f140528000052be0d71d23c5014a858240221404000028c684fd6442d200db840080d3fd50400029471f869f931ccd3f25113334fd98bf7fae8050002b5b07b8e90f14056cde987ff93af0500056dc56514e7fff32240c8f011e621c1f7c2321c0808f3102287df18c798870742f8c6f89d0280013a2d83dc749e2809d1a000011b40a0eb4ae01b6580142d200db2c00940d193a0500026c5b07b8e93c501362000026c5f06b8e93c50136200008d605075a5700db2400a169006d9200400004c6086715ee6c0e90f14056b5e0a000ad7c1ae3a43c5015b21609008d20452e736559733309acaaba6633d228069e98004255497f366730821609008c205472935e14001422420eb4ae01b5e80142d200daf400800009b8425476b5e0a000ad955f941c1357df141c33f7c5fc38a6559466d095739466d19fb397f33694c83ad2b806d5e0050b48036af0021fc7692abefc704abcbefc70cc6e5ffff1c533a050002745b07b8e93c5013a3437bf52740a0004d8b60f71d278a026c400004d8be0d71d278a026c5dd8ff5d00a00056b60f71d21e280ad8e914034ed400200069da80071a32f61f93af0500056c748a01a76600100034ecc002832de167eccb78ce2fe983ad2b806d3a0050b480369d00212b210feccc21609008f4143c7fa4d785000512885a401b4c8010e9e1f92da0500052abbee9e1fb356f4e0dc347c2294de9c1b868f8c642d200da440089c17471fd24ad3b9c1e9c0f8454e9dce0f4e07c637c520af9000009b8441f538bdcd81d21e280ad6bc140015af835c74878a02b614217a014000a91885bcc5b3a600002b642c0120154a3ccef1098b58e7788cecfa00507309c71199f0f0fe2131b337f11987a38ab5b8e6f852a3809bcb149d014000a25b07b8e91e280a251be58ae80a00052b60f71d23c5014a000014af835c748f14052d1e58b35e140014ce14f2cd4da05000512deece5809da0500052f25d9cb03369d931094af9d93119ef9dd77894d5c002a509d0500024b05b07b8e978a024b05603a4500d974008000235404000d974009300d218658a8c89d0500024905b07b8e978a024904000092417c1ae3a5e28092413a4500d96c008000234c04000d96c0080001222024b7c30cb1539274050002896c1ee3a478a028943a4500d36b0008001a6d600150686dd7f18d6150317405000295b07b8e91e280a500000a57c1ae3a478a0294e914034da400200069b4800400002861a036ebf8c6b0a818cd785000518b0748a01a6ce00100034d9c00220259535e0a000adc848a96da428c5827b3e0631619b39d0248666432c5aa2619c427ed4e99c46674050002896c1ee3a478a0289461b70aba0280014ad83dc748f140528000052be0d71d23c5014a0000142345c2b3a0a0004b8ba4b61d4e8280012a2978b108988bcfeece15358ec3ae8050002b5b07b8e90f14056cdfa871089d7828002b6e2de1c42668368710a99af2800244812403a4500d8cc00800022ac04000d8cc00d2019a5150a0748a01a68600100034d0c00270344d29000009b100001330b5e280026613a4500d3410008001a682001000013282017434129af0500056e42460ba1a19a460f708d14c2460f20c234732304136345310d78a0009913a4500d3370008001a66e001b00de6b4990195b9a195310656e68a7ec41051ee68e6a0e914034cbc00200069978004c0199ad2c8404319343280000289988218c9a29fb107924c9a39a1a0810a42a5f4a68204290b9a01d1484492e0f59d14854a907ace8a42a66041c1b7200001322000027c5af140013e2000026a1ba6bc1400154a0001a63200107c2e6414dda62dab1149b588aedbd89b55e2905e2bec2bcdaa91491b948aa56bc28002969948b3ccb526b10961c426665a38744e14b5445099243a4500d2f90008001a5f2001a1e0b544509952be0d71d23c5014a748a01a5ee00100034bdc00200001463405aa2284cc748a01a5ea00100034bd4002402c322450a948d5d961912285cdb2f24c4881023d9632bb4408119274b54cc2529e000052cb162d53319a9629e6632f4e1a35172610231ed6d976a64acb5b65daa954b2cb5b65dab9f8a08cb6cb950233dcd81d2f14049c2d794001270be0d71d2f14049c2e0748a01ae580100035cb00259944f736474bc501250b64500049423c54cda4f736474bc501230b64500048c346c553309740280015ad83dc74878a02b621b65c553319d7828002b6b2e2df2cca6539716c1dd99cc545b0f594c02365c5fd5994cad89e2998cad3e278a6653b8e784f281d6011ac0e2740a0004e8d0a53452740a0004d8800009b1c49e69a80000289740280015a000696080064259cd0138e59c70a0cce9940009a47679538258ed9e54e19992eef6962add5e0940000144c0435babc330d62aebc531add0f386545fadd0f38a600034ab4002f08ca260000d2ab00084646d2400001322e31c64612a5740500029400004f342d1be56878c9a851800004d25a37cb1d8f19350e2e62699e51282bcc95016325fcb94cf19350624d9f2e533c64d418ab64f97299e326a1467b9b03a7c50116c0b5ea0008b605f06b8e9f14045b02d80709d0500024305b07b8e978a024304607b9b13a7c5011640b62a0008b205b713a0a0004820b60f71d2f1404820800012082f835c74bc5012082f736274f8a022b816c5400115c0daa293a02800144b60f71d23c50144a1d2280694a8004000d295000b8345515d014000a56c1ee3a478a02940000295f06b8e91e280a53a4500d2930008001a52600100000a28682a8b35e14001462c1d228069488004000d2910009801296d4f835c74bc501290a600002278100000a1178ec90b04ebc1400154b5e140014cc90bd921619d7828002b5af500044b02d785000512d5d92fcb0cfc1ae3a5e280918400002947618296199270919c42529e000052ca962467119a17e99c465b0b17e99c4a67b9b03a478a02896bc28002897c1ae3a478a028943a4500d27f0008001a4fe0011cd875ee6d0e91e280a56d028002951bbcc42261187a11296941e844c703dcd81d3e2808dc1545a288000091417b9b03a7c5011a832112ad348000090c16bc2800294687c1ae3a7c5011982818e5b4194d7828002a94a2000120838da05000518ab3e0c72da14ebc140015b36814001423457c18e5b439a6400011682417418e5b439d7828002b6c5a60c72da1ce14cc2314d0008d8f736274f8a022705c60888252ecf1822219a2c3182222986473b24432f835c74bc5012e292cc73b24453000012a2f835c74f8a023a153429a53400024c7235f342812a68000488800005136f7cd0a0cc4a457cd0a14d4b4cd0a0cbdcd89d3e2808985de5a66850a6218d14400004b2748a01a49e0010003493c002311469a4b8b8a34094dd5714683361c29a2070e281243d51c38a0ca8d51c38a0ccb02e01d228069208006d01c1994200004520800022a8174280011482748a01a47e001000046b020507166322740a0004c209804019141c59949210e9940009f8662000262175a59141c599ca95d014000a500000a65d3280013d0cc40004f8d2d2c8a0e2cce6474ca0004ec33100013a34a964a1889804536302b152c943113018c80000264400011240c48cac943113008a963260000a5000013c800022381a1195928622601180001114091ed3928622603145000110c0b1243da7250c44c0a311180004543140004410326c8a0efce672519600009e6500008986480008fc18c8b250dd94c022800004d31800044431400047a0b9e33412f68e773e2097b4534a00011a2e86bb1af68a49ca6bb1af68e528000448cd9235d8d7b473000023305a4d059a21923d7cd059a2297eb5f3416688e63a4500d2170008600c290081d310000127088000012f0cc800004f8e30f835c74f8a022705e7c8a9d100000a2600000a117c1ae3a7c50112824ff9367c92f04c758d35a5fac68133e0d71d3e2808e8427516a444bf3888262b452698ab4d4e2ad026d88a26cc45250d89af835c74f8a02345a650d8813452289a948a5032d49a9c65a902632cd9a0cc748a01a3d60010773b427c3b9da2a24a4fa290a9200001362e80a0005338a3949f452172e8050002b6010c527a280408f810c527aabc0418c0629351ca01022e8c526a394020c64f7fa29099272dfe8a42a52cb7fa290b99af0a41e2740a0004d880001270b0688a4e80a0005128748a01a39e00107e89aea0a000529ebefa20260f8a1609740a0004ecc8e142c1360ff45a532000134be33f9104a64000276919fc88260b668824884b668865ed3096cfb54e647b4a27ccfb5a4449675a094e980000ad91cb2ceb433ca0c73ad14f48a01a36200118965cf32c85cce50e35a194b8e50e35a298e914035e96000b182396ec2a402000349700200068d480050b4803497002463a84ebe8418808e914035e8e000a6250242c24020ef0078c01de000bc008c4a09af500046b035809c0208023b1284d7a8002348100004690200008a501000044fc02858240229405d8944000089e805af1400135090a000010dd009600001a33e00141312900002276016bc50004cc20000279000013308000436c0200002648142c04804c90200068ce80049c98b535e0a000ad9c0002272016cc50004c4330800134d225e4c42768280027c681000275b2d93c988cc000089a805af140013a340001a32e001232c5a493800044cc02d98a0009b16c3e33884a95af0a000a59c0002262016cc50004c8d21f19c4269b5fa0008b205b3140013cc12f8ce23292d25f19c4a63da4b20ace2730000225201300000864806e042c04804ee08001a3160012cb2700008938066100026217c6b1500000513380004494033080013e30df59bda4d6026e1759a90b00480572748a01af2100070622d60268ec4544643300de2a24f89cc6c45ac3f667072ca4434a96d46460000ad8000029900001330a21cf2858268973828c58667c5ce38e96199089880009d146048cb04a9400002999880009b142c0240296981232c130000416a008c87ea32c329b0fd4658a6c2f68cb0ca3622f68cb14cd0cb6920000415600a16900689e0048591484b04a16012014a8584804152008001a2680142c024029942645212c33210a12b96197c5095cb14c858480414600a08a4259fb2858480414200d08a4259fb3000023cc05af140013a340000424c0200068aa800496836924e00011e202d98a0009b16c725a184a95af0a000a59c00023bc05b31400132348e4b4309a6d7e80022e16cc50004f304f25a18ca000343b0025693c968653af140013b2a4d0be048056b032d27701b43399842c2402093004000d0dc00a06529880009911fd206d4c40004f33eb480c263a9ec80c66d4fbd4832996506d28a1c94184a8872506137415c021609008f41f658b42000046a80d120700001a26e00142b2c5a200004698080001262000049c2000048a0a16048048a08001a26a00122fb6588c924a00011a203220002446420004942f75cbed96252a59c000233c06640004b33100024617c6ab97db2c4e691000124b9eb97db2c4e532000255ca7dd7b6488046000046480d821604804ac20006895800547ae212294000231c05fcbee3d71292494000231405c9b3b54ab2a64e0991a9a538254d4d29c13000022f404000d11f000a96514a000117602ff2ca592800045c80baf4b6a496f0b04c94b232c3323d228582527a450b0cc00008af01a0000d111000a06514a000115a032200024c5fc194a500008ab01910001222fdc0da90b090081540100037f20094bb80c2692a24a0c672a21ea832990b0900813c0158c1b45017d18319244ac17d183296ba6b05f460ce66bd40011640b207061cd09af28002470740e0000081c804000d0fb000a1030e689af2800245040000958400009141000081b8058000343e400240c39a48d7850005132800044a80b6450004860c8400094866ef831c094a7800014b29b5f940014b3800044980b6650004820cc4000938651abe0c70666cca0009785b0c8a0c70652800044780b6450004b432100024617dd91418e14c44a000111a02d9140012b0b786d95892000013cb5e280027994000222c05b2280025217bc1b65665af0500056c000101a80285a401bd900465bc1b656a696f06c8156e694000221405b228002461ef82ab124bef82ab129af280025c5513e0aaccd1c93bb8aad4cd794001262c0001a1be0014658b452800047b02d914001222de658b4a500008f205b22800259732c5a858c013a4500d73c800302a19c42762a0008cc16d54338bf66f098842440004b428e1639a4000027c6440004ac243858e6a74600008068050000d0cf000926147013448000402e00a169006eec01194c2f62c336d30ad8accc000048c23a28618094000686380048d0a1860661612010078028d0a1ee2c5369a291d22806b984001c13454ecd669baf50004642e47ea680991468ff54a347fb000043a80b0000685b80056d288fb694b6d2a8cdb5bcc26304c40b5e8806a812b3249d54354095b97bd1e315e7bb145871bc22000034294002858518000441031400047431200045e0bfe2508c00023f06280008d86240008b417ca53c0000a2500001190800022b0580003427c0025e454a9800014b480004760d10001170d080011482f82fe4da72900013e398c7350f4f88e026e4e5ca38199000021be01234d7aa0400052cba66856260a9bab12c954dd599800011ca5e294d000114c7bb5e6a680008da3bb5e6c0006843800567284fd9ca2236729000009e691676a4f8512704ce980002768800027634c00013b04f77fb38a6458f9da54b0e9c1294b0e9c330001a0ea00152ca1460001110bf4b28a300008f1d2ca4405a96d48c9b42c139526d0b0ce4924658666bc8c392c3e1178e1791872587c6335ea00088604303e10c0d8a8002208147c400004820b62a0008fc142c090090417c9383073ea594f0000294653c0000a085d0842c9c3fb1529e000052ca7800014a2e97d9b7573cd47f3d67809e6b359e0667a62a53c0000a573cda66c44bb91500000532fa5c9b374e0b9027d8ef82e419bbd726b57ef204cd8a80023e1e9c51283ba714a800001330b828a702521ca0a29c198408050b480364a00b4ca0a26468a674c000056c8d12828b135532828ff89ab9941441ad6ae660d33ce0ca0b834cf38539e3834cf38732229cd2b98e286d961ca469a63947b58008c2d200d88802b0f1a63947b58018c8582402310620984ed8bc3658208580480524320bc8aa81000144d0100029c65cbf9368100014b404000a51e8afc80990b00900a67011676a462512704e3c9449c3320a24e7e4b651273f6694f000028946b52da953000029479fb42c134a430b04a24f486161990b048044c23434d7a8582402221a21a6bd884b4529880009e4f9ead3531000134db7f6d027db8bbda0cc22e7693bc54e0945f6f153866280000d6f802f6b4a158000022304000d6e802c3e56848a825ba1f2b4a4b26100026c5f912dd0f95a7280000289984000991db457d1e43402369aec338530000232123bb0ce0ca6a11dd8670a6c30be1c1240000269728617c38653100013a7b7c30be1c53287f7c70c91ae1fdf1c52dc75c3fbe38e64f74b445ff690490cbeffb48653317dff6914c4194200035720093a06d10ccee818490e533ba0632f6da67740ca646001332d0418118104000821014604334926c9c8400008820400011840a1609008c2060800103e038a08da92790111000023f05af140013a340c0000103a028811411b524f2062400008f416bc50004d8800009b100001308285809009841000081b014f845046d493c828a6bc140015ad98a000991c9c00023b068e57c228236a49e41c66d050004f33a600002a9a400023905b0307e11411b524f212334d1c983e11413d9034802c766f1c0013b3080013b3800046a0b94d8845046d493c848ce085809009b86045046d2869e4144b287ff845046d2869e41c50000051200001462ef7c2282369434f2123e83e11413d50c34802c6c1e845046d2869e424521600900ad6bbc17c44333620006a4c01578238ba229939a988825408000a57fbcd4c4433304d4c443290826a61628e6610b048047a0882169006a2401889a5200001323196000099142c12011d82000027c50b480350e008194d6b5e0a000ad8000d4280232b21a098b8652b23398ce5dd0b3994c858240233070759ad2910002221921709008c41d1ea3412d3d802798f51a19a32c00013ce21609008b411875e946780002699a1709008ac13e64855894678000276685c240229069992156268a17090089c189a15624a31726855994eb9342ad4d0400083e070d14230461a288000090850b02402421c08a3409242c024028c580000832064608a341942c09009516bc140015a0000142322c3f18228d0a64c50b0048056bd3f18229f5a7334bf1822a12b73f8c1283742c08c0000492351822850e294ad14608a1438a6c6469a26606b64d064914a2cec8a3872a40002396fb9453b2538008cd0514ec94603011501453b25180c0468200043e0ec26bca000934168000021d0513135e500049608000125832000010d8332ca11798aa2600000a31557ccdd21802ab4508134969cd4000027c5a2b2d38135960d1866c56cb9aa3ed97027e8895c199b64c0c25fd6dbd2a194d42ec7296000009b1ac51daa26000345a00a9710704ec8a0009516b971030633044f8704b645000488b5a689f0e19acf8ed2568478704a9847870ccdb44a22083e9104933b20fa44328b7641f488a786ec8309b447338240b4a9e4301123eaa40b4a9e430315355205a54f21818c8584804360ec0705a09036e1000023616bd40011b0800022706e26bd4001190e70854c52000045c200002696bc50004e8b5e858a9009d11c3b4cd6bd4001150800009d0000136285809009b19947a66c42160240264565dad26bc50004f2d7a162a402796ecab412d7a162a4026990b012013480004160a169006ff8056297655a19991d2a51c3333e66d240000814142d200df900bc3ef9984a1612010182000014a0006fb804b2fbe6633213ef99fe659df7ccff5351e2843a3c5148a3cd28f8a3c0942c012015b3a5f1478330b480379c02297c50e1c535122843a2451434b12696694b1204a1600900ad9cb2962419992c5810e1987a5049120ca9a5049120ccf0560d38400008c85af500046427150372452000013638d6c9351935e6a000ad84b6920262218a96d8795a531eda8b704a96d45b826727fb49236d25f8254b193000052d2da4bf04c03b497e194443b497e298e9284c0d2514820009111cb3a5a5208002599bb2a41280000926225dd95219977541d229976b5a24f3bbb4248533bbb46531ba6777694c6c00001b4a01a201ce30e9acc828c0000081901000368c02000109e02c5251874d6e426bca00093c178000011840aa0a4a30e9adc89af280024d0400009341000045f03e0810a9061a4b02248000027a1e0000dd5e002d21821520c34960c54a000027616bc280029400002944000dd5a003421821520c34960c600001390b00006eab001218217e90c3496145000040680800005088f46085fa430d2587194d800015b174b39b4666c8a00090418ecb2b9b4a6a3cb2b9b4e66bc2800299c21cd7a9b40a000a261dd1c2b13b40a000a5e6ba385666844c000289400008350100815589428600014a7c7820556665d850aacca0d3d850aad4cd9140012e23f2ca4d9140012a38ebd2daa26111800056c0001019008000414809d22806b0bc001096f0b04c9432b2c332302b4582569c15a2c333a76da2c53000023306c2512880000948787aa2522000021281000013a226545a80000928400004d88c2c888266d84315443361a592a88a6000025c400004d24711441281101128e2288663975e9243324aac4a961130000a5a66495589b1ac92ab32f526b24aad4cc2cb68b840f614b0c9210000102c097655418258e5440000a5a04000532cc174aa830ac011a753ba830ac01143b022aea775061580631e9432230ac0114e3428644615802322cbfaa18258e49b9a2bea8c2b004500004360939a2bea8c2b00c79a4efea8c2b0146f03842000008e84000dca2002d28451000012e2d7940012e200008d84000dc9e00252a1349af0a000a670000213813a4500d5f680022396102529b00002b66d028002898f5e3961066c9d5e39531a398c72fa8c653f5b1cbea329c2db1cbea339800011a20006e410012e73b44cb2f338249000020b813a4500d5ee8002319799c32a0100052cb938cbcce298e32f21a3296c7f19790d19ccd7a80023c781ad426c540011a2daadaf44d8a80022c6fb5958926bc2800289411fb595996d028002965978fdacad4c23f650aad4acf46e926ca2c08c298d3acc840b5d4c69d6e4436bb890d3581124a2b6bb890d3583178b15b5dc4869ac28cb043b85217100001270b5e2800274680000821013a4500d5db8002298a44366280026c5d84d33500000532d98a000991c2894c04d1d7aa4a60666036aa4a60a693c00025471e4a6025352f2369217ef23095298dfbc8c667d7ed276c652f37bf693b6339953b945c4bbdda4d7850005338a51badc12d7850005120000144c9f8dd6e19da0500052b6bf1baacb14ca71ba9510ca50c6ea544530c6ea514b1ccd57dbb82493b7dbb86524a4aedf6ee2984caedf6ee39eb99f7dbb8a63c05828200040d023b850400081605e0b89af14001350a8000040902a7935e2800266100001330800040703c3e62b5e0a000adb025e66ebc50004f8ca528a2d09d78a0009d1328a7f68cebc140015b09470ac4c6460000ad84a0815599829410bc8556e66cc50004d31c9d2dad98a0009da64e96d841d12963010a8b519180002b6000013a200001422f0cc222099b10c9a4c886600001322900788a2094f2000014b40788a2098424aac4a6bb092ab3320b2da48af8296094858be0a58671245452c532af7288c282db704935e140014ce29c60b6dc32d7850005120000144cdf8c16db8a768140014b2cfc60b6acb1cd8e305b4a88a507e305b4a88e7e30c93ca1842c28c0619279430ac0314d98c324f2861580a335c65ba7d268e49f465f5e9340116bc140015b02ba32faf49a018ca2ba32faf4ba1681c618240450b8685604d1000012a2d7940012a219ac102491ae366b041952b5e140014b471b35820cce35c1ac10a522000249a6f38d706b0439dd30c5885688f018c2b6670489ad9ad99c32443c59ad99c52a6649097166b6671cd4595a6538011951656c8c1804618b20d2cce396bb1642964e004600036bb800b8ee4aba9904b00001b5d4004efb92aeaa421000004520b5bfbee4abab91000012e2d7940012e2000089c1697eeb935a811246bc28002892230a00044a0c60c97eeb935a831422600014b08b5e740014b0898000533120004460c152192fdd726b50a34480011082da32554dd726b50a28c280011f0a2c32554dd726b50e34480011d08ec708edfa58e5161823efa580230000232163eb196191102118500022e16c847d632c524000027984580004f8c48001150b6cf08fac658e534c0000274630a00044c2871c11ea196008d21c11f3b196008d1d0c7d632c7250ee8cf50cb00454a9c77467a86580634ecb7a33d432c051a240008e47611db6632c7251208fbc8cb00451200046ce3408fbc8cb00466bd40011282503c26c5400111823b89b150004420b85aa294a78000144a31c3623aa6a53c0000a500000a500000a116bc2800284400002946911d53691829809400008c85ea38c14c0cebd4001170a1c63b60a60a6918a3c0944c2851c628f0669196240952d1c65890678b1c65831439875e9734acbeae04a485965f57066832cbeae14fd2831fab8533e0e62dc76f408848ff1cc5b8ede851130f67f8e62dc76f4389000009914424b67f8e62dc76f448a7900000a542c0240296892d9fe398b71dbd123292cfe3b395c3ee80b145324b3f8ece570fba03465b3e4a398b71dbd122488e59e4a6615c3ee80b152396792998570fba02c63a4500da2600306a00087804a2c000001b066001000355620009c04748a01b43c0042e800000360c4002b0266c000001ca1c006db00113040001066400eb4000003942800800042d9002984d7940012890096804480000042d7002070018c000006aaa40010c4d78a0009ae05700f809200000091580508e4526bc50004d502000026a810000133a020000271c04a00000245201472e4d42230000ad9af05000578f0e0d91400128300c840009138050f2f3c813af05000568d0a0d91400128100cf2becf20cd8b2be793c8533a600002b612be79398a1cd2e6f4cc50011d7828002b400004c880c657cf2770439830a0040000914401782bef4dcd26011844600015b10d91400127500c8400090c805e5953e41980000939804e57c54f90a692be2a66d61ccc380a2be59b5208008c2230000ad9000004d7808000417b002c3465a4fe419800004d680b5e0a000ad000082f2004819693f31429844600015b000009ab01000082ee007065a4f4538a6a7833af8e29818b0cebe38e642000481c02c7810306334226000144a08583645000498402d7d089800052800005280000538b5e140014e200001490b645000497c0347ea1af0a000a51706c8a00092e805e98aa286c29b4cda04000508d0e6ab9c09a04000533ddbeb9c1981a3c061305840080001216802394cf018cd08980005338c3645000494402f44550a18000513089f44d888269101300004159002748a01b32c005640d135055c009d22806cc9001a081a26c435e140014a340000781500112454000014ca3743926d97ac9013b378e0009886610002621d3b64809b1d926af76e92026c52365ad513244d9684ce450b9b466d5b65a12b16d6d968cc48198000004aa80a098ed2844c00028c58000013c408c0000104f400c400000481200bc44c76a1130000a1100000a11800004ef02000014082000104ec008000051e0800012038023f848e09910f48a9238661430000a25fdf245491c530a1800052be2b7cece19980000139c0c80000413300270000012ff008e9328100014234080013940be0885a0400053303c88da0400051303488da0400052f16446d8c23e72a89800002845ddb3b6eff4e09b09676b7624938267f73b5ebea704d0898000533800002678100008236007834d8b542230000ad850c000289a0400099a065cb1362130a1800052f34b136233223312a8100014aefc4c5b68662d6d0c62134226000144a1140000410d00200004b64024081b50a1800052d02000299472c040c2660ca9fa6f0184c9d8c184a99d8c184d089800053388a9ad0c2508980005120000144d5d135a18ce4ee126b4329a0f126b4319699f126b43299af14001330980000121a02f30cd04935e1400142243662800262147daf0a000a6400002996cc50004f8ce8c2c8eef39bc9c6701336628002647f115088c0002b6000081d60050e9140362e800800012b700bcb1e26ec8a00095b016ec6b0a04dbc6d0184dc2a252844c000299c000081c60040000957805e417c4412844c00028900000a26000081c20040000956804ba0be2219988000991757412455114d3100013cbb035b344328000206d8010000254e0137835b344530978359d5511ccd914001292028a6e8b490000206a8010000254201811c51b4432a5844c00029400020698010000253e01a11c51b4433000040d10024735bb688a554735bb688e66bc50004d60ac08065b4b86cc50004d20982200cb6a945b31400133830000050430a804b04c2230000ad9af050005738748a01b0e40047b6404b0ccbddc2dc12c537b4cd6e09639d78a0009f8643ed90167129bbe4f82ce27336628002761ee8096094a37c6b0258a66217012c12844600015b35e0a000aa50e914036148008fab8096198f79afb34453088c0002b647bcd4c7f129e2d26a63f89cd0898000508908b053110ca111800056c8dcf960a62229cf960a20888e73e5829fe44731d22806c190012582eb54452e960bad511cc20303c90887e22a961130000a500000a668fc459387e26a2af0040003f5b002b148f8809a4200049e0a283da6a82bc3b404d787ede0cc8ac4a5459262d4905292310994a5bd62330000053200008a7c0149895137c4668909a289be25314d8022544df1fd4cb5ba262128c7f7677625330212100024e1865a520000132308b0000991000013e32100024a1d34b5a9a00009e64a694d1684c34a7fa5a33a576f2d19b272d690f14d69c15af680c54c535a7056bda031805a7056bda01129d0b4e0ad7b4062cb9742d382b5ed028c500000406b002380748a01af74004dc0207100001218308e00012182000101a4008000121409d22806bdb0010000246a011ca1130000a2538b00000fc9c00b4358a844c000294000029400002944000029216bc280029440003f2500340d62cc3835e140014620001f918010d204d4d7828002a94000025d0421a408138434a083308691acc670d24f9cca6844c000284480000fc6400807636a4850c000299944239182615847230cebca00090a051708e4619a5276304b631a4ee7794c000049209468ed42230000ad80003f0b002278c1c13073d2e470cc0001011c009d22806bb9001130029451185843a514800004c434000009c85eaa5353e335e0a000ae71a555281359491728339491718214c000049a0a94f0b28334a785dd694c9f3db2812a3cf6ca04d97a53487a5be502569e5be506634ee8f7ca14d54a534ad34ca04a74f4d3283300004025002748a01ae5c00788020ca2a1b8194800004d8b5e280026c777036a4c40004c8d94d2ee03099d3000015b3a600002a99f9538c0633a53e7018ce95584063369a06d23ea4d0184a73d2680c669e9b4f8329a11c00024b815c00000801e004e914035c0800db00f2651b4508e00012540800012540dc000010034009d22806b7f00100002564044ca36942260001462c780000221f004a00000fb2c00b82d198c25089800050880000508c000014d08000221d0040000283040003ec900210da3318cc2230000ad8218c2598ca6850c000289778637e4b319cc22600014a96f0863e4e46011a8500000442a00d800007d820042906663194800001490800012bc084348333194c00001422330869433319cc9150d2ccf663398491109f91804612c00025f06702489fdf918046000013f0b5d2e4704a4be972386657f37f238a6fe6fe49f4e6000024e812f4b5a844600015b000023fe010000faac0089fd2d09c4f4935a33422600014ce000023f6011adff529b00002b6850c0002897786b1f89850c000297a70d63f3363cd204fc4a00000a24db4813f335b491bdfa99d2ccd7e655f1a598e2bf7308483be729000009f12000004dc2e4d9daa66441ca99382794b079c334a98c9a1993eb9d38251cf5ce9c333d739f1c536d39da48d4d29c1290e7a694e19a7a693268a67973b4acf2a704b22b9cd01300004372009d22806b2b0010a008514520103a0514800004dc2c000009f853a8a9000004d438897a9b65853013cd286ac2867e4b48b026200003e6b0031015bda800002990000f9a40082e29782600000a242e9b1bc3374d8c268a64e14bdf896b452f7e6683c521eca3cd51b6ca3c0996cfe9e0ccf6949583b6b54c1db5b42380004ae0dc0748a01ac0c005d01c615ba89142380004aa0800012a8360748a01ac04004000093604c2b7512529e00005128c18000009c85aa542b753294f0000294000029400002845af0a000a1100000a08400004dc342950add4cc000026a14d92856eaa5427800049a0cc20004cc30d6b64a15bab984f000092c1df6ed204355023000009f152952d6eaa542230000aa5212c0002470672880013a2db6ca54b5bab984b000091419ca20004d8debca2ab1aa81184b000090c1ad5da556355023295bd36eaa537db2b7a6dd5cc168a2e49aa811986bc50004c42209ccb694e00004c8b66280027c4fad7258253800013cb6628002746d7dae4b0cd0b79afb92c536f34f3dc9639a92e4b0490ed64b92c32a5ac9725866398a58249216b662961952c22600014b4b5b314b0cd47ad98a58a5d23d6cc52c731d22806acd001389810b068c800004c8800009f16bc50004f8800009c8467154d00004f33100013a294c9739b44000134cfb25ce0267e525d013635e2800279084529880009a5da2a1357b14b920ccf58ca4807b1b5420000a57764f2304d117b1825e568bd8c330fea4ed9dff56ee71f898de5ce3f33b4994bdcbff7335e50004bb03d80a40078022626bca000972040000972040000927011c00000241a014ca1130000a671af0a000a68741a03a4500d5460023a850c0002896d02800296184110b0a1800052b6814001490c0d22362205155080002994972e0a6d08000289e2ae0a04f2cb0502694f000028c588ac29ad7828002b400009150190daac502638b55a2cc675e0a000ad80003ddd0022d5629f99b55aeb7f532c4758a04bd6f1d62833422600014ce262550a180005132f94c5b0a1800052f2e51884d889658b544d13196213fa559623346596212f932cb119a53c0000a252800001390b4032a53c0000a500000a500000a3100001370b5e14001463400cb10000026a16bc280028443f036aa0400053293c4bf0309a992fc0c67a9100027c6820004aa80f04700c2694f000028448000013a22f836a9530000299486a47c184e8c4ef0d8c1808ce910002799530000297827ae36183399d28800134c1ef7cd860ce594a3bdf363060230858140df9000009f16bc50004f8800009c8400004c60be9b86111800056cd7828002a4480000f6a4008210b43e026c6f5e0813d22806a550011789941066111800056cb996b62951d5a13287a22920a22a90000279a0100052afbba26cd196b5749465a13686292f43156bf0cd9775a4301341ce90c0ccd93ce0009719080012e3e08a5089800051284365338002545be08a844c000294000029400002996bc28002996ca67000498d1e08b235e1400144b65338002447b5826abee6cd93ce00092633826bd7d002097a9b3c104c768a11600013ce70e044c769426c0002699880009d1873d9091c3284d80004ecc40004d8d1c1e73681452963e10a04a00002430400004e89acf8428334a7ff08a0ccf394a58dfd38256b4dfd386634e29bfa714dc4803291000002744032a49112036fca4184cf2252306134abf036b4befc0c260a41b48f14836a9a8a4309e1eee5218cda000008a1013c00000f53400c0039ad1000012b0c2380004ac2000089f010000246810000f52c0082f1066864a1130000a671af0a000a71e0e914034fd80082f10668654286000144b68140014a30e08bc419a29850c000295b40a000a31e6822f10668e6465fb98668a5420000a556345fb98668e665a35e619a397de2e2b4c3580831a1130000a670178836f12950a180005132c38bc41b789cc28600014b96717103dc4023014ab2c46517114ab2c4a6000044280cc00001e98801189c3c2e493200013d091380001350883779154ad78500052cc80004ec2000014cce00004cc2000014e34de45a6400027214c0fa9ad21a68419910bda6a6c40000294f1f2ed01352dd3c04a05f004e914034e88008cd25bb68854d38000134e3774d46a5b7404caa8a48a76a9aadeee62133029802748a01a71400462f75b5c42a6a1d588a58000026c6c9626a74c000056c0000144a9496204ca7800014b251c1620cceb771025c86b77106643d89a5313f1025db89f883342380004b8f000008a6040003cff00210bfe8a12c0002544790bfe94258000498e6509f894994d2b284fccce980000aa47a51d1427ea71531aa1fd7c08e2aa1543faf811a667fbf9910ea2ccff7f525674599fefee5af0500056c8a3a24cfebe04651d11e1bfaf83182098a11600013309823cf14a116000131080000988487573cd533088c0002b64000025610000f38400b425acf0134480001290800079be00425acd020cd2800079ba00425aeb4619921360001322df596180952b5e140014b09b00009e68f596180980b29618196111652e110b9b0e914034c28009073cd2875c33c04aa375c33c0ccd019603092a986580c65306832c06330828e5110dc051da400002796bc50004f3b1041c12844600015b00001262748a01a5cc004cb8820e199710de8e2988e083824ab23820e196ac8e0838a610c1b44f0ba8c212744208512699b57518424e8841122a12436da8c4097042081632433ada8c4097042081a335ea0008b5016a00f4015709af500045980800022cc04000113b008100b89af140013282500000425200aa05600001a6fb000432461b3140013183a0d8d4ad7850005280000508b6628002610400002961a476366280027e18ea2a842dea6d2557d404c84000012cc0b4ed154a000014c800012c40b5e140014cd0768b235e14001449ce14d6bc140015ce36628002661d1ce1409b000009560485676a6cc50004f8e8c52704ebd400113202d78a0009d1537c3b404da73b3825f6b39d9c333662800279f9c543eef39bd5967013465800026e170f03a4500d26e002380f28ca519600009a8400004d42000027a160e9140349a8008000098a044de48c25246780002661c9900009d869388000a117bca6f24633320001390d27100014cba329bc9194c69800027c68400026e17c3259bc9194d080004d43408000a57f7c53792329b233c0001362de6ea0d18ca898cf00004c8cfb9ba83465362481a319b1a068c259ad340d18cc8e048da4e78a048c6534c748a01a474004653c5024653653c57a1a339a8b851b4b26200026c55cb950a3195134c40004c8bd65ca85194ebaf1428c66e3872a14652d958e1ca8519cc4985184912614612f06130a319a8000024b04e91403483800b844f5520000136319600009b1000024904e91403482800800009a84f554d7828002b632c0001322d8a80022c81c943675d800004f2d9280022b818c8c000154b6c2e4d44c550323dcbc9a99d8bdc00114c0c4800114c0c65800027662a4d44c00004bc2748a01a3ec004d175d246ca2ebaa56bc2800296928baed17e4d44a997e4d44cd78a00099120e914034788009c2a4d98a0009e61f0aa6cc50004d2f04c3b2b542113629f874a640002698e1e10c64f42e53200013b4c3c218c9e85cc00008c10121bf64f42a4a640008bf01855f467d978102292fa33ecbc0831800020ab006c0000d33e800231362a0008c411056722910d8a80022f0400004f8b39154cb5e0a000ad8e9140346b8008e5726c892873109956b2c466962694d5a9272813be7049eabca6c64f9a48c64f9a9a732f813744b2f833227551362a0008b86855baeba58d8a80022a1000013636ebaea00000a24e9140345e80092ce8d44d8b446a6695b6f3512a5b6f35135ce9351248748a01a2cc004e749a895100002947bdce9353342e7a4d4caa9a2e7a4d54c2404e050b2da14c000008ca04101701e82cb68800009441280000118c0800012f8200004950259300001039802600000493021aa04000508e3e0185a8100014cf1e0c6c73c30098f6040906364000025305592a94f1eacb6946cb51f3220ca8cc841eaaa1000052d02000299864275d9b575d4366853353321efd75410000a53db4dda898c3bb512e4d21dda99800020510040000944119ca58da6ea9c12800002895ccdd538663666e21a714d4df779c32fb99beef38a6e1051440001021802028a58fc6ae140951326a6ae1419b534d1228535349342832f3534934285370000089414c4a2c000080d401054c5a531000134a32aa9884be29554c46656a7c42490edb53e232a3b6d4f88cd29b168800020270041a4d8849124d26c465420004660a2ea49a4d894c8b8545878b0e94c40004d30ebe221129880009da3af88844ceb0a422497a1ac29099534358521330000402600c809650b84654b160910fcea962c325872cea962c528000028916e59d52c58e6feca3aaf6d6008cb52cea966713943f947556662011a8a7962c322538a7962c5248adce29e58b1ca95b9c53cb16398d5eba1450ec956a644631d92ad549329f63586f061a950e2a53ec6b0de0c352a1c6d81900e14600011c823d8a300008dc1283648c1d2280681d0017069d4a00001422d7850005089d2280681b00100000a28683d8d785000532748a01a06400485153d0b5e0a000ad800021ca0102c14dd4590a309b0e91403409800d07395370c00010df0080000518852cedf7481a309800004cc200010db0083b9da9e3d3b382770aece19908000047c2d98554ad785000528000053200008e86930ac916b0ea34b4844c92b0ea7224a4226a074b8a4000026c7283097025af0500056ca50612e0ce50610a44534283fc2b832a707f8570a6aacb9a4748a01bf680118075ad70652a0eb5ae14d408a12836817fd100001230b5e500048c353027e2490e914037e3002434c69813f32a56bc2800294e914037e1002000014cd0c69813f331d22806fbe0050c69999dfa942ac02000014a178d3333bf7335e1400144a1d22806fb6004469811d854b68140014b2abc69811d85cc234c7b176172c9d1a63c8ba10235b413f1221996d04fcc93565b413f528d6ab2da09fb983015708a00000441037135e280026c5874c5246cc50004c8b71fa66a95af0a000a56cc50004f34c7e99b3662800269c0be980947da0bf0e214c00004a4343c81516900001270e000009b12b8222094000026444ab822219957e43a229800004d217acaa2195d7acaa229b0025e84494c40004d2c8b825e84ca620002766eb825e854c5656f4264876b2b7a152f12d8562a35808319415428a200002461a28514800004d8b5e140014ce1e614d6bc140015b25f30a04d7cd9a2198664d884b51399362330e1f0a69454f8a04a554f8a0cd5185344da8c29a5514628129514628335022843a04515022921d22806f06004869ee04d52b5e140014a748a01bc080100000a6687b81363a4500ddfc00a1dccce095285f733386649cdcf90894a7800014b2b3ee7c84cd2544f9099549e544f90a9800071da006661abf990402008f986afe642000047f809300f986afe64400008fd016bc50004d42a0980408a661abfb92422700008fb016cc50004cc2d8a84a130ebf022a500000a65af0a000a59c00023e405b314001310d22a1284c3afc08c8d98a0009f18279310950100029631693c988ccd7850005338d98a0009b181f931094da0500051318bc7e4c46601b47e4c4a6008bc988cb3c11793129a42a07910000027306843e22a99000013882000014631a7e26ccc30dcf4838269cd1b1c332302ded4e097826c9880009b198400099c11e469ad51331000132330800132836c630d04f14cf0d0cd857434128c622f38833680821ed29000009d8400004f8b0c2b6b519180002b6000013a200002630514a2968264f813994b736866128a5afccc9b02000014ab128a26c866000013b0a1494704a8100027479f149470cc000049502b27e6b480000926070f27cd04a52f27cd0ccbc932cd14c793e6bf32c591fdb43f8119bf6861248211fb431950200029518f847ed0ca658641dfb43294cb20efda19cd19600009984c16019464c000144a467800026212289840009a416eba2a3260000a500000a58cf00004f880000532d7850005320000146330800133834d745a33c00013a28d78500051330800132838ddd3509c780004d8800009b194b6e809997ba6b94abae0a19a6100027a1c3ee9af6a7ba0266041a0b8a40000264400004f8b5e280026444f2e6a49880009e6610002745d653cb8134c20004d8d5653cb83349e00012283873cb8130678da4ea7b38c12bb3d9c61984f8ed2753c78704a7d9e3c3867ed1f4f0e29a32c0001322400001250f0d0f4a519600009e400004f2000048c200002745af140013a2149eb519e00009a69880009b1a6527ada4f00009718cf00004ee1e93d098000095118deb49966b2be3321808a93c0002446ed3595f1990c0c60000259058a765e4339253594e9590c0459a6b29d2b21818cd7940012482902202c5c284a00011ac0b64500048e0b7e40000274400004cc2d78a0009d194000234816c8a00091417f62a49880009b1984000988722e97d9b1c197b0133100013cbca7d60269880009a66100026c74aeba027032bae819b1b228002521f44529840009a63d4d1353080013b475344da833c529a00009b1c1f2f3cd4d00004c8800005133f6b9e026f649a7819a68000269c5ae78095e5ae78199b22800259cb509a498aed7c106548aed7c1066081718945c000012f0b1d531092000025a121c23aa62328000029900002430514f08ea9894cf08efeac4e794f08ea98fee60000134c9423f26f1297ca61046f129800009085870bbc42491c70bbc465e9e385de2530d470939f12942d71c24e7c4e6109f6f11923c3613ede2528a3613ede27303ec5a2339fc4248e739fc4650ebce73f894c6001944c4840009085b5a81b4800004c8b5e28002646420004b8d05a8184a9880009e5296505a818cce980000ad9e94bd750329b2bb1ea065355f50309265a57d40c654b4afa818cc9c83689311390c24a5689c86329e65ad1390ca65ad10fa4339b03026843c0c09a22831e0c1024908500000fb900b4c678304195280000532d785000528000050c20001f6e01a0c6783041990400003ed4024ab1b5404000a5674d52304d898a3b50fb38838268440003eb402e23a3c8099e2060c2529b00002b60fe2060c6783ffea063335e14001462c00007d2804f97fd4a6c0000ad91b40a000a11764f91f899a7c8fccca6c0000adb0e9f23f3363a7c8fd4c0000269058b7f12d24962dfccdc0e9714800004e8917197352a59632e04ce980000ad9e9476cb833650612e0cc7a0a15c095282857026aecb9a4eb3f6b812acf3f6b8336271dfed70a601000001dad0058d16d04940235634b0908000114602c81ab1a58488000092e06870000087b012800003dec02d009aac696524000049502000026c400004d42d78a0009b10000879010000131820001ef20104413558d2ce524c40004c8cc20004cc39472a2168b0d5808ce980000ada080009e68100026219d30000154ce192e71f99ee8f38fcccc40004ebca4ba3f330000122c0b1200001ede0118ffe964c20004c8bb8646fc4a00000a26610002797ec3237e6762f2c333bff7349e000120c0f1c3237e6528fff49ca0efc4a000025d05af0500057380001ec20115ca0efccd8b7e5077ea6925bf283bf731ae519b7f53270e519b7f7335e28002621100000f57008c9b3140013e2ed9c54d98a0009d1cef39b2111d7973809b0369738198e914035ff002304ca5ce066652db0b14e5592e70330815a52c8c9800028c58000013e2a30cb5aa263260000a1100000a11000013a319c31684cc20004d8be4f28eda33464c000144a0000099120862d09468c00014a8b28218b4669840009a5d437eb4255310dfad19a32c00013a3429235ad28cb00004d8800009b1c4509e11e19af831513387ca13c23c335f0a34a3e509e11e19ae8438c4a13c266a335f0a2e74a13c266a335f0e327cda7866be04494ca13e6d3c335f0a2a3284f9b4f0cd7c28cd7940012a82b0540000104a023136450004a60c840009241081db2106c8a00094419080012382000027e1dac6bc140015a748a01ae8801622108590e914035cf0024072ced9dbd9c134ed54b6e0a60b04ebc140015b1d22806b8e0043f30eef07a113630ab3c55120000142359f3cd91859ea65026000024216a679a8fd27809a215a6a69e86d0266c8a00091873914a39c8ab69726d6a7fe4099c728950bec3824883497d8714a7e8a483e471cf454be3c8e008dc44069ad0914a0001150c31a0834d69496460466841cc68045000005129f08cd08398d018df08cdba4398d028cc233420efb34062efe119a1077d9a05180698b42644b66820d31685c91e8fed08398b020c54a3fb420e62c0831b610202b62000025f05e0d9000009b416bc2800296162c0e931b40a000a486808001422de442f16446ed0280028a1a02000513c4911bb40a000a1868080014bc3911b2100001f2c05a25954ad78500052800005320001f24068259640000f8e020bcb6a94522e582652ffea49b3416fc4e2870b7e67de80ac3eb45826c000086c1600003dd80b8312a89800021904000028440003dc808b662da15c42640000f6a021531c4254a1354c7119900003d88081c63f89502000295d531c63f9992a638fe65461548df9987528a4c5aa94d4e980000ad9310e5552813394735283300820001e840562554b8d0cf9f0158955322c330e824e50254a0939409b29144c08372914800004c8800009f16bc50004c8ea2a4d4a620002799840009d1a69515204ce980000ada040009b19f947254833380001323a504f520cd93a9348d33d204a0440003c480ac2b4cf483314aa4d20000f0a02b0dcb4812b0b72d20cc0a9414a03a861d654642c80000118c0d0c3aca8c8b8d03a4500d4b400ac0d00920c3aca9c9000009d1000013b0b5e28002744e9140352b002000026904542906358a808a46bc140015b9310001363308001390d31550a418d62a0633a600002a9a08000991a040009b85bcdf53674c000056d040004f3408001350a39de66d90ef37230de026e0e9140351f003a03394908946400091c174ce552c64c00014cc840009141756eceda519000243066dced484000904184ad4e09a11c00025e18e73b52100025a16cf5cce09889464000958656594a32c00013cc84000948638d7c2c12800004d328c8001270ace6be1619bb39aa921629ad596d2908001210b69a49516194233d00025c698d24a8b0ccd78a0009e70e9140350300230a936628002693ec2ad98a0009da6c2b19f874a345e43d099528bc87a13370748a01a7b80170681a28800009516bca0009513a4500d3d4008000125082f9340926bc2800299c05f26812da05000513477e5f26833463ee5f268533517cb2cc651c5f2cb3298e914034e9002404b9da21c870ce1923d9790e19c52bdacbc870ce39887390891511bd87390992c0000136371ec39c854a899d25c7b0e721730a88e98ce008118e914034d7002252fb0e72172d4a5ec33802046941f30e7215250d78f987390b947a4f1e619c010235c2106dc400004b8b5e50004b8daa29210d785000508c880009519d4754d4a7800014b29e000053329b5f940014ccc8000931969e35404d29e000051329b5f9400144cc80009111e8c14c04a53c0000a594dafca000a59900012cd3460a6026188c34404bebc61a2066abc510c255e692dab2de04beb5596f066630054271644810b8000007b08060a789c595209ae41d6935c047d03e800001ebe01b2002a29e27165c84f8300012b0d87c0d720eb48d7012f820001013008000235c050735a95e262c86227c18000948400009484000097416b9075a46b809741000080880400011aa0235cd6a57898b22894a78000144a10d720eb48d7012d83c000023b81710d5cd6a57898b238a536b9075a71ae0295ae41d6906b80a56b9075a41ae02944000096416b9075a41ae02996b9075a4d7011d40b4eb0c9c1335c83ad235c04ae080002398127654e096b9075a41ae02844000095416b9075a41ae0295ae41d6935c047102c2add953866000046f024333cc2535c83ad20d70144800012882d720eb49ae02368191ac333cc664f05ae41d6935c046b02631c333cca640000469024339b425404000a55fac339b466218ac768cbe4c0004ac9c83ad235c048e0c8400091c19dc4563b466281ae41d691ae02450400021e404000117a027111c35c83ad235c04860b8000022f8172c9ae41d690d7013cb5c83ad21ae026a1000024105ae41d690d7013a2d720eb49ae022e8169f11534c000026c5ae41d691ae025e100001330800022d8124fc4dbd3be2209800009585ae41d690d7013cb1cd149ae41d691ae0252100004550249669a9385ae41d690d7013b329334d9ae41d690d70132200004942d720eb49ae022881926652000044f025f99b535c83ad21ae0269000024216b9075a4d701134098ff3309939075a46b809719080012e3238db3319b00001124095a52000013480001262d720eb49ae02238141865ad4c20004eaf4e18b42628d6b4a4e41d691ae024990800124be4247684a4e41d691ae0256420004ad24247684cd04372da2000024b06410c77cd9619200002490400004dc341c23be6cb14a4c6c5075a4d7011b82f59611df3658e645cac4da646f4e6fc0300015b36283ad26b808c419d509b3a2671b081362aad2a00000a26956976283ad26b808a41a3325ada932d6be4cb4264cca48436283ad26b8088417c66552be0300014a000014cb6283ad26b808f869199649f59b5eb5eb30991536b36bb7eb5984cdfb5984b74fdacc66744a27c0c0004c89041ec88249f3300013cc70ad83d9114a7ccc0004d3b115b07b2239891cbb0ec44011974194aa21927c2610652a88e56c6484128ac40119e0000081901740794e8da1000022d05f0c00045a0800040b80800022d8126969e319170a1e1163c26969e3392000013a319600009d100001330800009e84c211c26ac3860317c0300015b00000988704a084709ab0e18146323000056c84a084709ad74e181c7b40a904ce980000ad865336cc7333099cf1493678a879f3cd94d292234d2bbd54d6d8da6b5ff9f4e9a199472961f472a89b5b476fff79463866c7d1da8fec13a1c33000042b02f010a284502185144000048608831c10a0492000012082c11c10a04a8100014b4100025e17f0c382141990e09ba4328961c13748a65876e56e91cc07048b31975f47048b329880382f470c94c40004f33100024217d15d1c17a38e5078bd384e8e008de2f4fb2ba3806311c13708e29246af9526c21820418a94a5f2a4d8430408519f97ab6c21820428a4a5f2f56d85758408918ef48284c895471dbd20a17240a39cb920810229cb8e72e4820408cf8600022e17038543e380008a85fb100001262f830001262f8e0002261d949000091149ef22a680004b329e000052c9d3f93692000124e631cd7d3e238099f1c000448e62289f0c000473588a47b1589aa58ac4dac267285180004642aa4fb3824400008b8484427d9c12400008a8400004f2d720eb486b809e60e27d9c328c0002261a4a389f6714f928e1d386664bafce1928c00023448638975f9c52928e71c4bafce39ce2824f7e700239dd253df9c008c963a77e70ca8c74efce19a5ede11210e4f7b784c8a1639ef6f0a928e9639ef6f0b948471431cf170408c71431c509b820c656ce50560b3942000046435ee768b8506eafd9c12400002745ae41d690d7013a20000266169ebf670ca848a00015b3a600002a466e41d690d701363308001363947967afd9c5364223067afd9c73018c1396e8e00469f95b2ebf671cc1abcf5fb38e6d18fece192879e31fd9c52a3cf18fece299c700011b28e000236280008d7c700011ae1ab18738a48770a42b1144c084aa162694658000264632c00013e31d2c38812800004f20000274567961c41995678c18710a6ce4b20c3887365841bc0926d96106f0654d2c20de0cd08e00012cc8595c0926c961657065485041bbcd1ab031981c0773cd1a59c8a1460dcf68d580894714306e7b46ac0c5211c50c1b9ed1ab051b6714306e78c4b560e34e4f346965226c8f93cd1a59c94286c9ed1ab011484514364f68d5818ca286c9e312d5828cf0255c1050170940600c0189ae41d691ae024105ae41d691ae0246100002408130c5249040012f0c840009086875530cd52cdc83ad235c04b8b6683ad235c04b4329b5c83ad38d701462dd9d2180992410004ac34da4301294dae41d69c6b80a56cd075a46b809486ca6d21819a9ae961819519cd74b0c14d692790253720eb48d7012ad9a0eb48d701210b6e7493c83318e512028ed26c9075a46b80931c6ca410704a6c9075a46b8091100000a265b4820e19c5b2860838a6949f8870ca318168b693f10e298202b4a26040b65bf89249c00009919840009f1859db2dfcca961130000a59c00009e66100027469676cb7f334c20004d8d1e76cb7f52de91ced804bf811a06d96fe64a12d0db2dfd4a92d0db2dfd4c31ba3b7f32440877476fea520dcb0ee8edfdce574770335f023258435cb7f730877476bb0b96a682b819ae8408d08e00012e3c00002208170681a3142380004a8800012a200008fc1000024a16b9075a46b809284000092c111c5284b000093146b9075a41ae0289224e41d691ae02461908001230ce238e6a13c000244653c0000a594dae41d69c6b80a594f00002999b9075a46b8090866200048432bac63809a53c0000a26620004b8b6b638e025096000124c9c83ad235c04a8c840009519bb638e06692c00046a0ce580008d4184b000095a0e39a800011982435c83ad235c0488f800a28a4e41d691ae02599080012cb2410a694e580008bc1939075a46b809264200049333042812d697304ab1f5cdc29651000012a2820d2da40000498e18430b04a41000488ca72c218586623044b09ba8b14c790863b68cb6c5d1fce6fad7c28c0e5452dfa910bb9ca9567c0890eeaee72a559f0629eeaee72a559f0a342380004a8d0074e76132284b00009313c2d71d39d85c94258000488c39773871d0811494851cbb9c38e8418c297b5dce1c74214614fbaee70e3a10a354bb39d8548a3d2ece761524cb52ece76172d629625db9e0f418cd02ae1000022b0420ac451000012f0b5c83ad21ae0274682c4524c9820009b16cd075a435c04d8b739626a9400002896b9075a41ae02899820009916cd075a435c04c8d339626d2780004a4389e710254c10004d2d9a0eb486b809a70fce204b5c83ad21ae0275de3f3883350bfb169000009b1c42fff6212a2633fffb119a5a0fff63f998ff19bc4652e7fe337894c5f3f88491edf3f88cabedf3f894c390c72d66548a16386396b32e4a38a18218a58c822908e2860862963218c7143043153b99146a286ccb59972150da1147929632088800009316b9075a46b80931a30451e4a58c862492720eb48d70122321000244674618228f252c64514a7800014b3720eb48d7012ccc400096658e18608a3c94b191c6a304208a3c94b191c5b4e18210451e4a58c92311f4a3c94b190c44ea3e94792963228915aa3e94792963238beb547d28f252c649190716d01770116004500356a39612040001fd405aec000fea020001f12010000f21802b51cb0904d801402900d3a8e5848400008b205ae3000459020000883010000453808aed472c644d7060009ac15800003c7a008000229404700615da8e594923e0300014e3c000009a416bb0003f680b5c60008aa0641c54c2bb51cb396b81800295f06b878002945ae06000a516b830004ce080007eb01000045302d70300051c2d34920ae5475808cf835c3c001462d703000518b5c1800265040003f4808000228816b8180028a1698d20ae5475808be030001422000014230000098c16b8c00113c091c3482b951d60630386904f0f51d60a31e9c3482787aa60630a10d209e1ea9828d8d7060009d840003ef808000223816b8180028c60690530d51d6022a266b830004e420001f740400011140b5c0c0014226b2414c35475818fc1ae1e000a500001370b5d8001f6c05ae300044302000014cbc9648298ca8eb0319aec000fb20285ff6b54a14feb4132300001f5405e85244612a500000a117c0600028440003e980d08524461363e0300014ca9246d7c0300015b000009b135922309b5fe2518ccf8000f9602d62bea518ca0000f9202538afa94653b5f528c6660400003e280800022d05ed994800004c8be06000264400004f880007c301000045609b32a7462ca66d8c8c00015b3e060002697c0007bf0181941f184c952ec7c63300007bb0100004460bb2cda4f8000f720317659b56e68cb30991d66d23e3acda8221dcc268887672c6674f531d9cb298bca98ece59ccc448001110caf5528cb00004c8c880011e31c2fa3512800004f312000468ace2fa35333ece2baf8d54d9c10dd7c6ae6910002391d66eba5072599a994880011b39592ccd4ccb01e01c250d06bb0003cb80bde2000024617c18000918400009585aec000f2a02793e0300014a341f1151009f89b23e8300014232d3ca0b09c4cf282c668b0ca0b19969fb1a89a10001e1c06300b7b508000f0a034402ded9aec000f0602c58a262c527c0007fe04ef38b35371e166c999452acca482299b5f9228cc260289cb095d7c513963326255a135c300049c2e045658aa3226c8600092859896c5658aa725c364300048c39a4ecb922a808a7c03000154a35d8001f3810000242121c4a693b2e48aa063f06b83c0015ad7018002b40003e502d7018002b96a29a4dc65c91541460000f8c0b5c30004a8b5c06000aa608a693b2cc5455051d760007c20625349a94b3151541c67c0300015a0001ef818929a4ecb9066d4147e0003dd02d45349d9665066d41c61e6827d972455031531493e4310afc18c41e4babfa91469c60e45ebf022480001e9817928e30722f5f83152be0300014a0001e881a128e30722f5f83180003cf024a38c1cfcbd7e145f0001e68139e9471839f97afc38cf8600022f05e00000fbe02b0841f1c00045a0e83762000025c5ae180025c5f1c0004560800012b0ec800009485ae06000a670f9155200009385b406000a25fc9f937680c0014bcf4f90130965ad7c0300015b024b1684c92cfed199f1c0004743968a22b45249c0001222fce569aa57c06000296700004b34ce569b63f9b4096eb3f9b419aa11443a8452b6509af835c1e000ad904aca1027d4acb90d194fc0300015b2384acab3533052b26d7ddab9f52b2e435bab9a10001fa13dd650a10001f6130a3fb58244d7060009b1621a5be5bf5248d9860009918ebc696f96fdca963260000a56cc30004f34d78d2df2dfb9b15e1abfacf81178e2bc357f59f063234905f2dfb922b0d487eb3e045cdac3521facf83180a396f96fdc89b33314ebfacf83128566629d7f59f0a2da515998a75ff6f7c48c54027802c0a700608302040010940bf613c00000882060400108c0ec400008fc1500000f4700d81ca60800266162700008f416fda2a982000988400002846700008ec176bb4d90e21da0263630ed033886b854664e1f29aa0100052b6351f52f199063ca0252b0b9ca18f28198000206814cca40000269887a66d4ed03d336d400007e604ff529880009b1c6edeffaa2619de3f134b4ad96656fea6a3a65873f52dd31e6b2e3df02322cdd6fcc907cb375bf52e32f966eb7ee600008541730e1cd1113d1c7024800004f200010882e5f471c194e397d1c70a78e575f1c70e63df47d510c95b7d1f544529cb6fa3ea88e729aefcf544011a0400101837080003cd03c1c4db2c52cabe59a9125bcb013c65bdbbc199ced04b01288fda0960667c2a51311f8ab49047f8a84a8040014adc9c728caa5308e717546597639c5d5299cac8a8491cbf2b22a32a17e5645466b098200008485b068a14200020e14d1a28800020a1a2451a69420002061c908a34094a78451a0ccf08adca94cbb08a2430650f5c22890c2991053f6824a4a29fb4328cb28a7ed14cb28a7ed7ee69bca0910fef685017dfbc322c7082fbf78a4955d8417dfbc72dd17420ffef00233082fbfde6724b36107ffda60116fbb083ffed3018c272590902360174d36725929057800001032036734d9c964e42000046d02d70c0012682d006029cd36725939170d90c001258360903764735a7272022400002745ae0c0013a2d90c001248200002721000013383a2c8e6b4e4e40c5088c0002b66b80c0015ce12a2c8e6b4e4e41475c18002646000024505104a8b24f5ad393907190c18951649eb4e539390919ae18002410508a8b239adcb539071cb8ee7f1299b2180025a1a3059269422600014ce1ac52404a1430000a267656b1490338356b14905300001250a0d628614196b8600091853758a1850a622003c134800004f308b00009e43a382025ae0300056c000026c6cae8e0819d70c001262d52b218e082980efc204929ba3bf0832a67477e106672c000443032800085a070f7269709994521000254574c99b480000931c42b59330948880000513276d64cc66eda289e6531b4117cc650cedbe865f33991d66d1000012cc07a7730923c5fd3b98ca566117a77319a8d08cfea2847000093184700009586169bfe920000122200004a43254c7e254b08e00012cc23800049c3239531f9995a585d13fd4a8f2c2e89fea684700009086101a5ba43222211c00025c6030834b748e4800004f2c608414b69002295461821052da4018ce980002768800027704e0414b69002337063a5ba4524e5063a5ba472b05141192da47c18d01dcda4322540773690c964e8e07736914aa464f87c000513271c0ee6d2398128e06e6a4008d31541dcda472aa74550dcd48011913fa84104fea2000025e123868fea400004b4200002796b830004f200002744677fd4d7060009a5c659c7e2675a65d4c7f33608fff4945f077e255ef83bf3335c180026c58192366180026463738aa58c98000295b30c0013cd779cda93ce6b04e99a191982d2934bd2d6a85e96b6309abd219125ab09abd229218ab09abd2394d9c5509b7480118e1282e223c2d087698e1048acb4c7086491a239698e114a95ae06000a5a08e5a63845308e5a636471cb34c62921b27004618d8f082426c6db1e10c8a66db63c22924718f36db1e11cb5c0c0014ad5d1a6dece1002331a6a976708011551869aa5d9c200c60541b4091506d04f01e5e543090800011683e125bca86322214216196f2a1949000009e632c0001330c34f0cb7950ce534c00002621538e08a78a8c0467000027618e3be129e2a3031b2870cb7950ce4a32c000134d186114f151808a6400027554e186114f151818d47f094f151808924143f84a78a8c0c541286f9e84535e75841250b3f3ac21950d3cfceb08a6833cfceb08e638a1238a5918c73535c06000ad809711c04cb8fe1c333662ae204a93157102681f0b421d0f85a2b587841248d11d61e10ca95ae06000a5a08eb0f0866828eb0ec8e29763ac3b238e6012001918003a4500dda1000a19e2a7499008000d00e00285a401a01c004000d642002748a01bb3e001678a9d26404cf8000006b1f001278a9d2640b1c000003d9d003a900220a3c54e95208000218a0142c240218a010000f66c008000434e00a0a3c54e95216700c2010a00862bc28f2cd2044400004b2808000125f00a1604804b2808000128300b0457851e59a41894a7800014e3c0000128100b5c0c0014682d00000434200a160120142602a80748a01bb2600126000608af0a3cb3485142230000ada54c0000a5146d0180028b068400049fc028968c115e14796690e32a60000518cda030005120a1600900ad9cb4608af0a3cb34891844600015b4a980001422da0300050e0d0800095d0197b4608af0a3cb34891967f4c117c143d4d2058c94c02d7018002b600000a1604cfe982289a287a9a40d1e049fd9562534226000144a30d8722a1130000a500000a500000a116b81800284690e45b1ae06000a661eb9355010002896c57ef204d010002960987de419a1130000a51a21cb935110a18000518b62fe7902681e7e790661600900ad98e1c7cf214c21c38f92cb4e7932f3c833210f9e4095008002968400048dc02dec87cf20cc83e4731194f87c8e625342260001462c216012014b0d81a32a111800056d0a18000508a223991b61430000a6642c012015b02e62309844600015b21601201450800042340241de230985a401be380100000a3e062032c8d18cc88580480528d1e073a36a8080014aee293a30997f3c61290000028c400002995834fe78c661601201422825827f3c65312684eb3c65309dbd6252fd8a9dbd6a64000083c804000ded40090858048050d0324251b54b29e000052800041dc020006f66004000029942c024028581a10946d800020ea0100037b1002bf098c250b09008398044bf8482854c0001071009263761329da504c6ec2a79ea8b5d854cd7030005129215021601201490c66845ae36000a5844c0002961130000a3861130000a4c18450b30900a3860a742c90898000514308a1661201450ba8b154a00001430a1601201430a130b36221130000a0861142cc240282189459a8450b30900a7142c024029c642c24020c201400000a54158b529604d28a16012014982836a50c386616012014882e36a57caccd08a16612014228580480508a16120105b00a3c0b01c25812844c00029900000a6400020b20142c02402950b00900a341416c1c25833216012014583221c2f9599420e17cad4d8d7030005142a1089800053428a1c5512d70300050c200001430c22600014b0ca5c1cda5845ae42cda4028218450b30900a0867a6470266b8180029c78c8a439a9b406000a516eb548e04d2a16120104900b40b3a91c199ae06000a2510b48037830020f64702508b5c859b48052c228598480528001bc08010d8f647066000377f0020f6595a32d70300052c22d72166d2014aa38996568cc93c8c39a94f00002964faa31c09b2b18e04a33e5631c19b2051544c885c14d9aa10df21ff9a561be43fd2f5aac37c87fe6844c0002844842c090092205e042d200dda40080115428600014cd10b2240247814840b01361430000a26112c0409a216448048b0304820204c6134a6c0000ad908a0000028505a4e85b1ae0300057269c936536000056c8d7018002a900000a0413d539b13433813420000a1195e7a6b79ff86826899acc80db7a90309a53c0000a2508a1a588a94f0000294000029400002996b8180029900000a31a1622c8d7030005124bb135404000a56624be204ca58e6b5ca8c682649c5a06d4a7800014b2b7ad0309a1f68184b8f8fb40c66844c00028c58000087f01205ff529b00002b64850c0002845bd1013f1335c06000ad850c000299e6a2027e66536000056d0a18000513c54404fccf87151013f530000122602d7030005338c01413f129ae0300056b680c00144d08000911018e6ed3b4bfff9da0300052e3eda3a91f7c232b4eef8ffff29a73476e8bef8466b81800299c569da4ec3ff29b406000a25b4e68ea4742f847680c0014b463347523a17c63244a40fa91d0be1152819207d48e85f18c240fb789d0be315e3240fb789d0be518f806c4100000123a02d7060009820410000020bd005500e9140372bc0021942260001462c4e00004fc2d9860009fc1445d15089800050880000508ce00004f42d9860009f41a22dd361430000a66444764ba026178c9740cc3ed92e8199b30c0013a82c419ba6a41ad97404d332169006e0e00602b6779419856ce22b33f6b65b2a56a6c00001362be792e80940000144800009917a4f25d0331a93c94c905373c96c1032d8a4f25b44bce630ee4524000013109085a401b7a8018082e4d52800009f100000a661130000a650b48036f30034082e4d800004e8a422600014484ede4095080002947d14ede4199000004c8a169006dda004025e10254b0c8825e106629dabc20ca2e9dabc214c446897269422c00027986cc9e4094000026959f327906611600013a00002744f9923e214c49dc1024a12927704194dc692770429a1160001362c34652844c000289484d80004c8a3cd236a1430000a56c62688c2684d80004d3c53446129d958a688c668bce8da48674e8c253dd9d3a31984e9dbd665e6674edeb5308377552000013e2d7060009f1c14ebad7018002b620ca286a266c64829491dea6694d76ef5539691fef553088c0002b6128a04d66697916135a9b5975d2c60d6c8d44aa010005134200024218605281c5aa9c682940e2d5cc6503af7aa9474a075ef573245ca071135a9422600014a000014a0d4a071135b991a5c1c44d6e5c68d2e1884ac08d715823e40000272142c04804e42fa03f0050b00480568c748a01b862001a01085910b004805534cfcc3b3a600002b67442f012015a3f5a61089b66584226c0e65842669be5842a6111800056d8308ff66f808fc9a17af047ecd4b087ff936bd47ffb300004052009d22806e0d80044914b3a992025088c0002b699000124a34aea648198f286ca6482990b024024504a0a36cb4508b00009984c08db2d2484d80004c42c379e186b21952b5c0c0014b09b00009f100000a11a39e186b219a13600013a3c71c30d645291e71c70c3591cf3df1d94414dc54d101291f7153440cf3e71534414c422cb0a69000009e50b012013cd9cb0a04a459672c2833659c70c2853235308a0495a6984506558e9a6114298e935b8450e600008584000d95c00a1632880002121000365500220b2e36942260001422418e5460950a180005328df1c72a30cc286000144f1e38e54629e2bb1ca8c53000009e4461a18c32a4df8c34318a74cb8c34318e61d951bf12571951bf32845ae1b00056c25c6546fd4ec2a21814cf7c08c0001fd70078c023d36d04b2011a008cf4db420000455c023e0000008c5805853deb6322b00000455402d7060009bc1783f00a8028453deb65248c4c80004e42d9860009b419a00022a6016c3308a7bd6ce54a00001422d703000508cc80004dc2d9860009ac19a00022a201a43308a7bd6ce6c6b818002999900009a85b30c00134830bc84579d6c0455010002898c565d60268080014b00d25d606649900009f16cc30004c60c07d66a8200014a88bc7ac04d88618f58095131be18f5819df0c7f4b4a6418fb998cba4500dbb700087c31f733298000116f00b5c180026c580145246cc30004c8cd000116d00a3d70a6a95b30c0013cec13400045ac02e2970a04d8f5c2812f6a7ae1419a0f0a36922b50a3094fa2428c2616971318ca66d2e263298c0a06c4a5193000050891320001310d130800131828efcc5a8c9800029900000a666400027c4000028c661000261067c7f310980002152011893a988cdbc49a42f129a610002761e3fe621284523ce5d894d32000134f179310947c45e4c46630a06ecb16900000988400004d8e39ccb10951200002688184b39962332ce658bfa65d9dca7e8cbb5f3b94fd2997219a09253b90cd0ca791390cd0cd19600009b85c0000211601d019467800026a1c611ae8a8cf00004cc2000014480000508da2dd37c764963f894d19e00009f14a3ee9ab1a9ee809b10c5dd3544cf32dd013732db020cc000026c560b543812e32d52ebca6452e292c65cd4e011736000024bc05842d200d7240087ea48000027c400004c884e3fd50400029536b9c3f263e7dabf8bfa549d000124e03bb7dabf8bfe65afdfe9326e3ffc942d7b8fff666b830004c890e1c07ed0c249b30c0013ca3163f68632d9860009a6c28b1fb43299911d9258fda19cc5f35f0c648745343f0c2a54a29a1f861530861fc921d3e310c3fd2ad67c62187fe7d59e9c80105f08cd7060009a41481f011326b830004ce08000099c1000013740c84d36c0b5c06000ad88e09d0b2081836618002630517499b7661800261068b48cc2768180027e146a7f33099d3000015b2441901b758c061397e061335c06000ad4c6cc30004dc34a74ffbb40c001350b75398fc4cdae2c001330cc80004cc309c800051396ef376618002621cc759b35c0c0014ce1022aa1000098605b406000a25b88809b46b8b0004d8b680c0014b854404099ae0c001322885359b54a570d66130bddcc2565eee6335c01041629000009d41c1022c55080004e60d010002899d83859b404000a5c7ee2c09800004e42c6343d9ad4dc30000050880000512013d3413f8fda1301a7faf7e5687f6641fd5d1a7fdb265fbfd400001448643ffc9a0c47ff933345ffe4a2117ffb330008a480f940812a1000099868080014afad9f281066000013483e5666865f3e56668a6c29ad694c80004d8cc20004d2fc9ac9ad194c80004c8cc20004ed1935935a3319bf6849220f166fda52a41e2cdfb4a66b830004cc260c18734a3260000a25086cc30004c42da0c39a8c98000294000029400002996b818002996cc30004f8d2830e6c8d703000512d9860009d1b6831c09501000296169b418e0cc8313831c096f66706baf299b30c00134d9c18e7e65ae0c0013aaf9c18e7ea6206038a4ca7be1c09576a9418c10081198f52831820106360141c719d85c93e54a0c618e8408b6d52831863e0466a50630c742f844900450630c742f8c54a0608a0c618e85f28cb822831a313a17ca2eef0450630c54e17ce30000236816b86000928540000210404e914036acc002900c4d90c001230afb914a86c860009085e0b935ae0300056d83282e4099165043988cd941336b12990e505a818cf282c4303298e27f204a8800089c19e5713f906668ca2a219491b4b000004d8eb6923095133a4b6d24633cb68a8d194c271692319519c5a48ca6000025901ca46124cac872918cbb643948ca65c7ea221b498ff4800004f2d7060009e6835838cfe9509035838cff996902b3e3183e11a8328a0e33fe480328a0e33fe54400046a76c128a0c60f846b848d8920d9000040180e1d22806d3a8005c06a880008b414706170f06364a1170aa9653c0000a31467e61d929930ea53c0000a5b2b21089aef08844b9cfbf29d0a991b7b0eaa2bc4226203f5490d347fb604b07e4d10001130a3c31fec936fdfea53c0000a594843ffc99a23ffc9429e1d69bfffe6000083a04e91403693c002108a534000472bcdf70812a680008a752df70833a4b3fbfe11ccb05c2d038a89200012b098374714800004d8b5c180026c6480004a4200002621cce39a99308001323534b98e02674c000056ce980000aa67e54df1c0cc7941c47033a53e31c0cd2400025c7078e69235638e0254d58e3809b058269236628202569f31410337274df1410530e8514567853490c67850259998cf0a0cc233c29f994d4e33c29fa98e3285a0490518245c000012b0a80649051864908000013a2d4eb24828c52a500000a65ae06000a6400004d8d13ac920a314c000026451eeb24828c72da53fb948418011800004d29d6495e98c728b57729ba43002336324c6ec629298b24c6ec63976a2892eb3353a3ec02c66a4dd6113d3d67ca24d8109375844f4f59f48a69609375844f4f59f48cd96113d3d7f02224b089e9ebf811249b08c5844f4f5fc28a53c0000a594482316113d3d7f0e330a595844f4f5fc38a5a414b2b089e9ebf89190b09008090112000003fd402f044808d84000088e050b048044703b1482417022e4000026e100001338285809009b8400004ea0ae9d3000015b2160900882050b01201350b5c06000a912000021f8142d200d14400882c0d858fc100001330b5c8581a402b942c012015ca1612010f40c85802402bc684cf39b21612010ec09ce71f899a16224027c68f5ce3f333a600002b600004720a1612010dc08001a24801442c01201522e2da5ad85809009b10b7f2d0990b090086604da2dfc4c687edfccc2c04804d321690068820042d8ff6d87ff93785d25242c1201158200010a409085a401a1d80198d254858240229040002138100000a650b480343900208da5b442e120113834fcbea904f063f5486642d200d0cc008d3ff54f4652fc4e0d4259d48f811a167e70492234259f9c32a542c02402969a12cfce19b0ec967e714a4368ec967e71cd7f4f959f38011d1f2b3e71f02312d6b209242c0240284488b96b590ca46ebd72d6b229d38eb96b591cebc544b5ac8e642c24020181000341500232b968c964528584804010200068260068572d192c8a6d84d70c00123827021612010e82b170e0db2452000013a2d7060009d100001350d5f24d4d7018002b4000217050b48034090038f12de480990b480340700225bc1070cf25be53638a642d200d00c00896f243f6796f9519fd3114dad34800020b050b48037fa008c5edda04a09050b48037f600c13bdbb419fd3bdb842dff3100001028285a401bf7005a11a534800004f2d7060009e4000203050b48037ea00876394096b80c0015b395d8e50668caeba2ca14c85a401bef0040db09728aa0224fa36c25ca2a818a6ddd1b612e51541467504534eaa522e29604534eaa7240001030a169006f940121c065812b4ed40450000404285a401be300400002991319604ad3b5031a72632c09729f6a0a326305204b94fb507180cb02569da9f18be98cb02569da9f28c00010ca169006f640118386095a76a0224cd1386095a76a062a9b44e182569da828d2c00c15a01500db8400008d605ae300046b02000089301b89c1a0000379a008000422809a034d314800004d42000026b05ae0c00135820006f2c010000843010000132c09334cd4d7018002b9ca04aca602674c000056ca566b4e199c1d1d9ad38a6000013a29352b30988ccd8c8795984c4a67e169959adae25324d4ace221330f2b388854d2b358521533835c180026e1b80e9d2d26b8180028c580cd2a41291ae0c00133080000508e3846cd2a433ae06000a65a458d9a548a67c5ae0300056c49fe26eb80c0015625196000013638d2c4a800004c8800005127398b718e1fc42622d8b59ad9eb650000374200800040c8093735a4d7180023b048e264dcd6a6b8c0011c82000014c800005289b46cd04c651c6cd0ce651c6cff4a66b8c00119838570cd04aa35d60008c417db45c334333100013cc2ed170cd14d31000134bab6de2129d52e46dbc466734a58877c3412a26998c77c34334a231df1bc4a66c1db033432ff68e18b8668e620000dc080279f5d29880009e47b9f5d4c40004d36e4cda89f8566cda99987d5491b47dc6a254ad70300052d28fb8d44d411771a995a08bb8d54c09ee33e36ae4924ae9d8678c5408a3260000a58b9ae9d8678c5418cae93a633c62a0c5aa6ba4e98cf18a851ae10001b6300400020d819069c4200006d840100008320400009384e58000027c5889da2a00000a2400004e880000508953b4dd20ab026000013224da8b51e96ced51983b316a8dd98b66c6652868a66d7b48a33098f5510ef552ca14ebaa2e51435130e54cc5a998f41063512a70418d4cd4189342481b4189344000048e0b5c300048e0d2fb0c9064918000366e00d834c65f619214a9400002845ae06000a11000366a0080000524343197d864853635c0c0014cb818cbec37e91ca79197b0fe90023fdad486660000d9680243a6b562f470d04d45f470d0ce4117d1c3453408000a575f430334333acd9a09485566cd0cc5565c3345320001b1d004df75d5020002947bd7c6a2675b36a25368aad9b533021ab66d54c32b451536b4d26d36b4d538b9bb40997362a70cc1402a7f505480000100603051c13f3210000233816b860009586c2a000be28e09fb910836430004a42e0db50fca7087c089000009f16b830004f8b64300049c2000026a1a18aa1f94e10f8516b830004e8c2230000ad88000024a161c4a0c550fca7087c38cd70c001230b5c06000a918a2831543f184e10f8919ae180024212a08850f8c5fc10780b1f8a088508882fe585780d1d70c0012a2d25062a87e53b49be2465062a87e53f41be2466c86000911a7a87e53843e0c48000096464291ea1f94e10f871656eb1419442e672c00044f034115f109921033f0e88801ae1e84c94c20004f328f86b87a152a610002699abe1ae1e85ce737e3b83c081180fb367a1524aa50fb367a172a2943ecd9e85cc3e7a11223ef9e84493a47cf426551cb48f9e854ca66d8f9e854cd70c0012d0e80c508b00009b16041b2180025616cca11600013220000264400004f8b5c180027c5b2180025219ec5426c0002799ae0300056a4c20004e8d225f66d020004d8b6ca3e60267000026466d746000991984000991929b6809b1ae0c0013cb6430004843298a530800134ae27a66a61000276913d336000024c5c278a48d70c00122250cf354a00004b22784f01350fa4412bef87d22199ab328a822aa6612508980005338000026c4462aa6632850c0002899306f8ffb11020460fff1ff6220418c7c7f1ae440811454be3f8d73b30428c8837dd3a8a1724ece1ffa7620408a671c3ff4ec40831a71fe3ff4ef6bd089187e7284e4e768981093939da519600009918cb00004f8c60e253825000009e400004e8b9c7129c331ecf1c64912a734e6d464912bf0630e023a704932408e9c329db408e9c333f27f9c124c913fce19494913f8b08e6964a085928460772ecb44c00001210b9765a4d703000512811166412da0300052b6b688b32198222d2e63288fa22d2e653096564124983a59590ca9074b2b2199a5a5a4e30275fc388a32533a5cb980bdf80b121299d2e5cc05efc058a6f894ce972e602f7e034642c4803d7402ba01ae013026b980021981cc0a6011b04d730004310200010c40800042880a1612010a203b09ae180025506a00000fd100a16048048902748a01aff200124018b86c8600094c13811f2000013a2d90c001288285809009d1000013282fb5c06000ad90b00480548902842cb798b616024027942c2402114060000f4d00a000012f82b0787f1099a4000210c0504f04ab88cce8000420809cb535ecd90c001228321e48a4d7030005089020648a9b406000a651be3c937680c00144f1c7120278a08901322197316a951e5cc4260000f3900a000012582e1b9fc4250b02402490486dcfe2331bad7a9b893a2b138524e8accc608a4858048053398fa41012a9260000a49016e94fa41033a51c7a410531c9f382081950ce08fc8fe99ae600086c144c6ff44d730004320cac8df924858048050890e3ac8dfb291b06000854142c0120154c5c71d646fe990b0048056b8e3152a37fcc2000204405c718e8d1bfe694f0000289431c2131bfa52a60000528f3b1c2131bfe6918ec84c6ff96863e41231f08c60310000402809000004842d30c52000080301000013cb5c1800279000025c4a9866a1d9690c04d969041033000043d027acd690ed3a8d04a9c00043902dd9d3a8d0cdb45a751a298ff5110db25ff4800004f2d7060009e6e248fc4b5c06000ad84b8923f333ad32e2b98fea6a2923f12482b1491f99500800294f55ac5247ea6158ab98fea5bac55cc7f7342021612010840e5a7fa0a2042c1201104082005a7fa1184480011782102362000024218900022d050b02402421000025e1d9221601201462c1f22a8080014a7e5fc9b35a96d52cfda1609a55825fb42c330000124800040f027234d7ac9a1589a240008e878c9c51614e291f434e6abee1a70262edaf480aecac4a23e2bb2b3313e288f8d9df024b21e53677c1940000144bcf29b3be14c480011c9ece1c268e0a6c7aa6cef8528f29ea9b3be1ccde9421d4d97a122a9b2f42490b00900a6719a4d97a3285802402b62f9a4d97a53f349b2455b990b0480452846933c4fa52b26933c4fa73000043c2a0e4fd42000044c2390e93f64400010b0b000008884a2df21d27fc920bc7790d20f845404000a53e1af1de43483e318de3bc87d587c62b5e3bc87d587ca3460002021748ef21eda1f08901a3bc87b687c62e5c68ef21eda1f28c43a5ffec84e9c874bffe914e43a5fff49045c874bfff97b78990d23ef8466b9800205812c0d826b8c0011482900000780804e914035ca4003700c26c4c00113827c5c513626000894170c5c526b818002844810384b9a9b406000a651bd784b813b406000a278ebc25c19e2a30970666b980021b0510e14ac4254a9f852b11980003f502800008941708429fc4650b1200fcc094e10a7f1298c2acac4be66156566621cb9a48437161d70254ad70300052800005334c5875c09b0e5875c195abc75751d70e6e29fa8f6d23943dc57d473949006335cc0010082888ca131246d135cc0010d0b7c923092432be4918cbbbb2be1854673095f24deb52ccaf926f5b983f508f709fe8886c180021c5b33847e49000009e5ae0c0013cb60c0010a321ce11fb2a4b0e708fe9f2505306a483e119b060008666699a3f649ae6000825c39a668fe942ad430e699a3fe6181e01b4a0a0800100827ab93682428200043c2a1615c9b4322ca0c30ae4da2929840009a4f978615c9b472af75c20ae9680119c30ae4c258e4a37e1057484b00454bf082ba425802300004042d70c2b92095b921f082ba420b022cfc20ae9082c18c613c726d1488f4d5711f71492b4a6ab88fb8e50e1c536b11ee00469c536b1f9c6260a337a504e6bd6848909af42452135e849299684d7a32a32d09af4660fd411e413fd0916f047e48a1af047e4921257823f65404000a58f5c95e08fe9912bf334fe979ea47a7f687c23219528142030552a1209ae30004760ec0000107c0964154a8c85a07036260008e416e6590552a522000025616b860009584000091416c4c0011b839964154a94935c0c001462c15ccb20aa54e535c300049c2f8060002a9400000a1100004660e38dee6721a950119285ae06000a65ae03000552b45bdcce4352a063ae030005680007d6042eb996d52a737b99c84e36a06361b99c872dd404500000512d7180022905e7b73390e5ba818d29edc99721cb750519272e6721cff750314a7800014b2b3c618fe25348d1c4fe252e4f1a389fc4e661b130004743968a2000046c2349d69a400008c85373da04be018000ad9ae300045c2a56e7b419f440895b9fdbc5335c3000498b1948a26c860009111e56a4d26c860009674b5d204b5c06000ad80003c902748a01ace200112cb5d20ce596b148ca66b8c001122360549a2518348124d7180022950c60d20ca78630690a6504b4a13049cd6848a420004889eb64e6b46495b36c9cd694a00004688000124bccf9b64e6b4e62c49d36d33f8d008c4954eda3227b8c954eda525394c64aa76d395253192a9db4e628d6b423c0cf4768c8956f0cf4769496596f0cf4769cbe018000ad81453c378334023694514953e8e63a6c02c65d535d2a7d38c74d8058a38a6ba54fa718e9b00d18713125fe64144c497f9909ae1800254680000f509d22806b1e80042624bfcc89b2180024c4f4f2624bfd493643000488d04793125fee5ae0300056c0a08f26257f02302823cbb695fc18d04797fed2bf85188a3492ff522818c28d24bfdc912860a352bf8115143051a95fc18c702440bc06cce504000103c0b5cc00103c0800042d03339426b98002068121432042ce51000040b0200004b2d70c001230b5c858d201230b5c30004ae09de5ced26b98002048100002490000242142c090090840000954152ca9c1280e040000956b860009716b90b1a4025c5ae1800253066894a9c135085812012a28ad1689ae180024c5ae42c69009315295441248892ca5510ca536bb1800296536b90bc6900a5a59652a886692870954452b96ca1c25511cc00010c83c21b366d135cc0010b8200004a8800012182a7679849000042a0800012638a19d9e632a6d770004260cc4000911459e19d9e653270f93319a6d7700041e0cc400092576913cc252800083419390b1a40255131a44f319b84759b4488759b4b2523b984a32d23b98ccb48ee7fa9800009246f89dcc654d1df13b994c129e61220bc44a799493a74bc44a799cb5cdd5c42673008c768ca268ca485804805338a791b54b46788c271719e2319a53c0000a6700a098c254a98000144cab228263199530000296aac8a098ca618bd5098c65417aa1318cd3794118216f284000088850b0480444283eef048884305d0fbbc524000027942c04804f2e705d0fbbc7285802402b6451c1e8f6780119d0000448a094707a3d8e380633802e871af78e48b30c6bde2976ad98635ef1cc9db3684e7df798489cfdf798c918e7efbcca549b8e7efbcce6984a0873094293f0b459421427a1049000009a5ae0c001362d72161a4026c46dd84f42194e8000099142c04804c8cd0a84f4219b10b012013ca84f1e88649ae0c00134b5c85869009a53b09e3d114a24eec278f4473108709eb73192000013ca7e13d6e6529a651bf09eb7339a040009d5d1be13ccce60118c278f7732926c6613c7bb99ca91984f1eee67346c00748a01ab3200163920848040006c640123920848085600440f11c904a409e4000003c5200c1f4711d2101105b4003802297a3e8e23a420a21000023ac05f800000441402bd2f47d1c474841c44f8180009fc1f80000093d0100008398054806885d2f47d1c474842449f0300013e82000027d04000093b0168000020e2010000134e022e134ba3d18879100b17c0300015b0000239405810d0151c269747a310f2201a33a600002b643ce5f9980009dc1c359db19180002b67c0c0004ea0b4f9dba8679c133a600002b62625f8060002b62fcc5bcdf1099d3000015b46460000ae718a0032fc0300015b3e8600026905bac81b7e06000267066bd6406134813036fdaf7bc319f836ce980000ad918000013f0c1615f8060002b5f00c000548be0600027a1a32661d91f0300013b0cd0761df8180009c85660e4227e0600026e1328e42264158769c52113230f998000988787c2d2a95f018000a500000a117ccc0004f880000528d22f96b67ccc0004e8c492d6a3555245a33322a4aaa4826329bc32d6afaad862d19a4e40009010186e5ad400004bf02780000103500d600e3297000008a901b0282601c654845040002946804001490d0800114e02d80e92304cc10004c902e887491866a08000508c0b2237f6c0205151009a82000144f12446c18a8804c00008b501420a00145500800296840008b3017ffa14d8e146d464485184c87baeb82e1e6a26c4c4afc700c3298b7928ef51307e62d4c10004d60d47f310991840caa08000508d20000295b8b80db2d71036ab3e20309ce1da031990b036b71a3eac31988305855410c934e4c3b44cc10004dc30899290899523211362d1330ea00000a254e9842279ed4a426657a3211293de8c84cc896b0ea3b5e5db4854d30400134b75c3ca42653ab1dae1e52153111694800004f2b91cb5a8e71c5a133b443826309b87856b4800011b40800009d1410a15a128a2040000294230a15a33208508b42654a218508b42a61d087645a152db1041ee0560408ca11318492a4e844c632a49d0898c667c0c0004e8d00000494200010960271ffd27ccc0004d890de191bf129f330001322000014cbf6191bf3337e248646fd4fd0c0004d3480000a59c3648646fd4d272000498f041237e653fea4ddd5ff56b751f89cf687885695308000022381f00000f67009d22806a6880041b8ed1112800025c6410004b42feaaa6c70c9000009e5f0300013cca00009519040012b0bd6aaa6c714a0000252189cb5aaa9b1c7314b56a6f2d008dc167902490e5059e41950e5059e419b17144865c52c764b9a9f6564b8130e577b5c19991952b42548ca95a13346512e8f491849658c7a48c653ecb18f49194d963045a48ce6118f2864652ed38c79432339a038ed08781c768b038ed20000f350090748a01a93e00116818e097c0300015b508001130a3936818e19bae4da0638a6d1a4936818e398842b40e542654cc9db40e542a64676d0364b42e68040014adeada06c9685cc6d034d142a515db40d3450b99902097ad0a200404312f5a2000024f0460000025f05e529e00005128c00002298100001308200010ac0a83c711529e000052800005280000508be03000142200008a20400004fc200010a408000050c340e22d8f80c000532000089e0400004f42000109c08805b0cd48e080000538c5bb43013bb4d1a998000090c16316f026a30de040988a0400004cc20001074080000533010924e099de2cd44b75778b35334a78000144a3e030001422400004170238bfea54c0000a57d06000299966f11f89a5a18fc4a2df6863f331348df896da4d237e667c0c0004f3896949f33000134cc20009317e7e5ad7ccc0004ecc2000911a67e5ad83b5ad242f5dda12ebebbb4664cca245665222c7336a998000219051e251c661344800042e0c25e46b319ca38cff331dcf3309445773ccc66e1a328919f04723192cd6be08e4652a26000044420000488bc4b6be08e46734a00008f10535f0a5d0601199ad2550472339535a4aa08e4673207d1318c88360fa2632927c75b07d1319ca91d6c1f44c6730dc7284a3945c2028ed28ce8000289421f67041c128ce8000294000029400002997c06000299a59c10704d5b2c1070cbebdb2c10714d5d241070caf5ee920838a67d048e3092b8824718cbecb8ba8e38ce6160151395682000080901a4080969d51908301d011412d3aa322000024081000024d81a8145025a754a4980000f5202e0701d22806a09800423140969d5394a6c0000ad800009741000080101400000a2849a3140ac3aa0234718fd0561d501194d800015b5010002897668c502b0eafc18d0100029775a3140ac3abf0a3000012a8200010e40a50a3140e654a54200025306840010dc0bfd53d6d089800051281effd428600014a7a98f7f1311defe25057077bf99800004f4240eaa9218b9d7722b86a267490001370d040004dc2fa480009b878ebc72b56ae649c13d7529e000052cac204ea2685827512eaa850513aa990882c2aa5844c0002940000299a2c2b296c3aeb1621132d38750e69fd284cced8ca5985448c12a9384000a269a5151230ce9572304c8596b46196e5c596b4629a6928b283a4500d3d30008d2529840009a5d97cd48253080013b4cbe6a413156f5a44904afd194648257e94ca32821c84c96186504390a942230000ad84b0ca087217324a08a4ae70081184328276942e52f211413a90102300004160a879da26e869c1246b7434e195220008141845eb7434e298bbe5ba1a71cca6c4a1383f6c5a2e10e1ed8849000009d121cb0f6c4654cc65961ed894d492cb0f6c7f730a2fc2d88be0461d961258e252a5961258e25308436f88c9229b086df129451b086df13980003de0884ce21227c2e13388c922fe5c26712952fe5c2671299b3282756650ac2fd66d100001290980dc3eb3092000024e10000131090df87d66329251900024a1942be11573a95818c2be117f73a95828f0af84fadcea560a324a320004b8c9fc229a27a95818a3260000a59080012a318b7c229a27a95828cfe117ed13d4ac1450d6f845fb44f52b07190457d7ea5602251bf08afafd4ac0c55ef8457d7ea560a322c60ae7492ce454618373a958089318618373a95818a1fc61860dcea560a30100f0245c122051e284000089e04600000fec0cc0d07c79a2000044d02000048208800007f2040000944109be7812400004bc2c29c69be783280000968400002844f18d37cf0a6000024b04631a6f862c734ac434fe32f3008c8400093866c4e31a6f9e1cc00004942e34df45e94b18d37d17a7314df8568c961a537e15a52a269080012a3394d29bf0ad39a4b00011b83611d37e15a73247c94df8569ca9000014b0b37d33f8434023435f2552d2966735f2552d3984147289d80a3b4b0000095118820e095402000a25bd1c41070cd0aa8e20838a618823368ca8ae208cda535ac50466d398407f514840009716d86ffa59210002546ee18fc4a4c6529770c7e6697714f7f53000012ca95a4863f32800009253b69218fd4f6d27716fdcd031ffe888a0efc494a78000144a18c5077e652a6000052becf18a0efd4ce1045077ea572f841141dfb986054c65094000011083012518245400007a410f824a30c94c10004d8e372ef824a314a98200099100000a2776bbe0928c73ae24dfe14830023624d7c12518e508d92df87a31c601468b05eaea8c92240bd5d5294d5205eaea94d0809fd55191416104feaa9c92118a104fd55011500800296572314209faaa063118a104fdfb503144e8c50827efda828d2d9d5090882b67546447a3b20ad9d53925b58f908d1d501151ac7c8468ea808c3023c06cc154000010340cc22814d78a2b0000024305af14800004e4394086bcd5008002899b9d0d7813855c35e0cc437ac42518480022706898c37ac467186b4f62532461200088c121a831a2112a588800221061130000a65ae90c6884cd18480023e14081344265110004742a90409a21533e180008d8506b5f213288800232172a435af90a99f31cb694adf8c5865096b7e3162996b7e32f99ccf8bd6883f8bd092c6d6dfc5e8ca00000a26eedbf8bd29db88adbf8bd39964555fc5e94ad62aafe2f4e63b4a1705ced68a480004a8a64bcda09292000126392d979b432911a2a5b65e6d14d2db2ca9da399cad1dde6d14a8ad1dde6d14d36eda0911fadb76d0c939eb6ddb452d4b3d6dbb68e69aca09d359429175b45c29422ab049000009d1213b08aac329b18caec22ab14d252bb08ad5ab98395d8c36ad5cca2ec22b9c4a5eceec22b9c4e627a5b0f85e4623354cb84e04849d2874560f0790c8dd08b84e002c2a08d1e96c3e179188cd532e1381a18be0e8f4b61f0bc8c466a3384e068642d200d926002a980124c0013f8001c0241d695c036488009d22806aa2004e914036488009d2280693e8005602c200aa00f180117026b8e9c500fbe02d71d38a01e53005ae41d69d700fbe02d71d38a01fe1005fb046800001f74040003ca200a162401f74040003fbe00ae146000112c0be3800089605ae3a71403ed80b5c74e280793c016b9075a75c03ed80b5c74e2807f74015c4d71d38a01e4d0040003c9a009020748a01aa38010003547003e082c9ae3a71403c96008000792c01000013c800009f13a4500d51400a16024027c4000d51400800009e84b58a9b33a71403c9200cd0003c9200d212eb376874e280791c01a2000791c019cc21d60266b8e9c500f228020001e45004842c04804c89192935c74e2807f44010000fe880214465a9b33a71403c8200cd0003c8200b1d74432130fae8864666b8e9c500f1e8020001e3d0070e914035370020006a6e0078206526cce9c500f1d80334000f1d802c8ce06d6b8e9c500fe38020001fc700400004d89d2280692f800693847c000293810003497c0021bce03099ae3a71403f8a0080007f14010541b49b33a71403f8600cd0003f8600af86150c2536674e2807f04019a0007f04017141854319d720eb4eb807bd0142c4803de80bc6a7de4ca8673216024026c4e91403529002c0001a94801385499c498753ee484226307c9ae3a4fc5015af88a0002b6327c1ae3a4fc5015b35c83ad3ae01ed4050b1200f6a0200002693a4500d8c60020006c6300158cc3242133ae41d69d700f66028589007b3013a4500d8c2002330c701215318013874a1250000a25f28c1ae3a5f8a028946b8e9c500f5e020001ebc05878ec13089424a00014af9460d71d2fc5014a000014b193e0d71d2fc5014ad71d38a01eb4040003d68080000508d05c20ffe0908119ae3a71403d58080007ab0117083f1ec121062a556b841f8f60908519b7dc20fc7b048438c2e107f504a420c5183e4d71d27e280ad7c4500015b193e0d71d27e280ad9956b841fd41290851f75b7083fa825210e342540002645f28c1ae3a7f1404c890d71d38a01e7c040003cf80bc041fd42490811284a80004f2f9460d71d3f8a0279000013cc64f835c74fe2809e5ae3a71403ce80800079d011d083fa8492106284e80004d2f94e0d71d3f8a02696cce9c500f360334000f36035295d083fa849210a34a7b420fea1248438cd71d38a01e5c040003cb808083f1c4249083120000452d81d38a01e54057420fc7109242145b33a71403c980cd0003c9808e3dd083f1c424908719ae3a71403c880b5c83ad3ae01e4406e118140748a01a7e80100034fd002080858800009084000090c13a4500d3ec00a16048048608001a7d801000025f04a38a48d91d38a01ffe01920007ff8058e8e39aa56cce9c500ffd00cd0003ff402c8d631c04c8e7c638094a7800014af29f18e066e7be18e0650fce7be18e0a70b09ef8638398c10b02402461464a20b465a48d91d38a01fda01920007f6806795b464254a4195b46466ca88768c8ca899b33a71403eea00a1600900ad9a0007dd401a50c88768c94dccf443b464e6aea21da3252b0291c4de153181d228069b2004000d36400e82438744d91d38a01fba01920007ee8059d0e1d2000025213a4500d201000900006900800410e1d4d91d38a01fb201920007ec805bf10c22641d695c03608800a169006c110013b8e2184cf3f7f492185ccd91d38a01fa601920007e9805c92187f650a612430ff4ccc4bc30ffcc158611226c8e9c500fac80324000fac802bc6be2b0c2a49ae41d69d700f540a162401ea818035f15861529b23a71403eaa00c90003eaa00b0a35f15861734009af8ac30b990b024024904e914034bd002900001a5e8013899b2d0dbe2d71d22e280aa646b9075a75c03c902858900792070000090c13a4500d7ee0020006bf7001e161085f8b5c83ad22eb80ad42c012015a85802402a942c0900904142c012015a2827c04df140a1604804bc285a401afcc0050b00480558c0bd636cd71d38a01e1810000f0c0a0eb4ae01afc40050b48035f8800a1600900a914116156eb8e9c500f0408000782062c9895098326257f33daa07d8bfd4c308ff6c1087ff93280641cfff672762fffe980a0dfffb3caa0369bfffe64000024456258a858048052a1604804b2820836c566642c090092504314a95997062952b53380c5c32c314800004e8a5862a940000908606ec3364980f0cd4b0e1c301301cd1a897e1c3aaddaa980000966447c334914b6cf0c0cb34e5b67860a6802a510eb3156911598ab52452ecc5426daee792a33f174e2ca8ccfc7c667099531f199c266818028e26112055c035c74e2807b9805ae3a71403e0200be8e26112084800000855016b8e9c500f7100b5c74e2807bfc01ab871309909ae3a71403dbc0320748a01a348010003469002b0212e1c4c2644d91d38a01eda01920007b680591dae1c4c2a4886c8e9c500f6b00c90003dac031dae1c4c2a53a600002b66b8e9c500f6900800012309d228068c60050000d18c008000122824cbb5c38985cca78000144bd436d70e2420475c74e2807bcc010000f7980200004820832ed722854c8d71d38a01ec60100002544e9140345d00240001a2e801000025e120fb5c38985ca9000014ada1d38a01ec201a20007b0805102a91089bbf48844be377dd1642a66b8e9c500f748020001ee9004000093843e09844b6874e2807b9c019c0f7be09854cd71d38a01ee50040003dca0086f8744d91d38a01ee30051cd7cde1324d91d38a01ee10071cd7cde1329d3000015b1b235f37854d0e735f37854cd71d38a01e9a0142192f9bc2a5b43a71403d2c0344000f4b00b3920c97cde17310c97cb4985ca0ac04341a7e0d2420463a4500d0fc0084071336461b4800004ac2748a01ade4004000d6f2003c30210bd22806b770010f58db1d22806b75001084ffb02c15fc4c91258125fe662c98892ff5304000817016e96892c6708ff6c000024c4e914035b48008001ada4005e258a8000028900002444e914035b38008001ad9c00441966d3a304c748a01ad8c0044b7fd7d04ead7e66b01ad4508b000099123800008070101ae2b12509b00009e66200027466800100a032b4da2a12a136000134cc40004d8cd000200c06eb4da2a332339b4da2a5300002330587bc4a8494500011882f78f7895194500011783478f7895199f19265424900001158277649951952b7f7649952987d26b24ca94a527a4d64995398c2c16b100001210b000004a42a88a508980005128000026440002158108e89a850c000296880010a40b6bb1a2026820004270263243812e678c90e0cc67d2d246ecea412959bb3a90cc6b288bbada48ab755825455baac130000415023094473e16949000208816bae742094900020781a3ae74209bc0e914037c6008001be3005a0426549309909b13a71403f380c50003f380b38fab2a4985c8941b13a71403f280c50003f280b9c7ab2249081121000022706800034424002031c7ab2249083159074e5179d3f85014f4c00cda16d50400028991e1b4161370376d058cd29061612cd1d20c2c663a4500d6220021c8ff53fa7c87e4ed0e9c500f308028813e4d800011c9d22806f2c01000379600a522936674e2807cf019a0007cf018f82a4d6cce9c500f9a0334000f9a034782a4d819284d89d38a01e5700518df4c84899be990926c4e9c500f29803491be9919486f246fa64a76674e2807c1019a0007c10163e628d5c19e9140357c8008bc91beadadcc748a01bb7005c0e1509970a8ae152c00004442748a01abc40068602e61d40000144800023c4e914035778008000051884d70844cb4e319c26663e43b0894748a01aba400447c876133451855d84cc17087f25f80fc9ae10fecc04e1d09f03d4261322790f50984c91f241c41042420454c9071041090811a609a03a4500dca8020006e540134042c26c4e9c500f320314000f3202cd89c1b13a71403cb80c50003cb80eca53c0000a25000011382748a01b8f0068000371e008000223815e454a9800014ada1d38a01e4c0688001e4c059cbf9368cb00004c4358c735222cf88e026ce5ca38199b1599db547033000023b040d35ea49624d0ac4d9f24d0accc54280492685666c000044c2748a01b7b006800036f6008000233052914a700002696cce9c500ffc0cd0003ff028d0549a9c00009d6cce9c500ff40cd0003fd034d0549b53aa4d21dcdda40952e6ed204c000089c10f5af4a573f4ac4ba4500d5560020006aab00102b3f4accc0c9424537d32122e29be9909294f000028448498df4c8ca54c0000a664466d31be99299530000289c0b298df4c9cca9800014b435d31be9939876537d6f0a952ca6fade153104327d6f0a926cce9c500f6c0cd0003db02cad2834f45c10229b33a71403d90334000f640d49a5069e8b820c7b492328348c66e087180c9f56930b921c94834f43490831512520d3d0d2420c6a80e13262182644000022f04e914035418008001aa0c006c1834000014c800022d04e914035408008001aa04004000029210342ccbdc55b11a9baa1360fea8e469ff78ca53ae664057fea27e15fc4c87092ff12f835c748f14052a48a0497f9984c497f994cc4d5d24bfdcc1faa659a3fde4ea1a7ecc00008f15852291000008d108fb48129291347da4199c4c91fda4298af1d61dccc4083194e2b0ee666e8418a8e2b0ee666e8418c8591c4c2642e0b6647130a914658000279c0000254442d991c4c2e4a33c000134be6c2d993890811467800027693616cc9c48408d0479993890811254d04799938908317073411e664e24214644d9976926172266b6ccf524840894614b6ccf5248418a3838a5b667a92421478a5bede7a92421c6ac4a047c067008ac4a080002074040002194050b090081d01ac4a1020216048049f02748a01a0420017c0000340840023db16894248001f0e01472fb621240000266142c04804cc324000f8500b822fb62329d3000015b000042e809085802402b46800035de008ca08bed894c9a53f12fb62738253e25ec4402322963897b11008d072822fb2ec9ce50448762f90119a6111800056c85812012340bcca08bec2ab733a4a08b2aa145811a48001ee601e797db1192c000084b01a042c0000d6e802713cbed894aa4000051344000849016722169000014bc8911b2deb1565facd85848043902748a01a84c00562b0eb01341992a8cc96844c000299c000025705e019508980005120000144c00004aa0812036fb48f830987d06d459e8309b183a4500d40600235aa90000144cfc84d7b895c2b135f6d7a8581201228321dbae8accc54ebd45fc535898000208c04000d5a8024594524000821016604db42c64a89200040f80e04db42c6521085802402a98c5c09b68594f57026d21859cd088c0002a9455c09b8f62ce61dc0b4e96c2c046080010340c1000205406085a48040d02e65c09b592187310aa0826da1652a66ab8104db42ce67dbbe10b5a05808cfaef827da167358c104db42ce5431cb387702cf8470c659c3b8167c632c000069d7001188000200c0440000d4a80232226800100202cdac55334d00021f81cdf59b000042a080001218301987580984c1000024104661869c1980002110400004f200004bc2c03f59ab2e7d602680b0eb0130800652c6197481b544c0000142375a40613773069018cd47a40612e5a3d20319a9ec80c25cd4f64063302e0da520985c30942b4c2e18cd5bba8b8653000041b0200069b4011fd4524000832059430c7e24989200041703730c31f9942230000ad904b98618fd4e19730fb1cfdcc2230000ad84b98738dfee651530f268dfc08cab7861863f52a5bc30c31fa9ae0ae000034b200ac28a00040502cd88a08a00040303b294f000028448a0e914037bf800b80d29b00002b69530000299a20007e50147061654c0000a26e7418d8d25c00014a000014b5324300996dc8adf85c9b6418b2a00000a258f05b63160616132ba2da8b88e8b09a53c0000a1120000d2fa0021faa41347fb0a0e3f2654c0000a51dc436fc99f418ff5dbe0c3f26217148a4de196a4094f4865a9066521863a90a6447bada50135ed61972304d7b58a6064a1419be9909120eb37d3252589391acde8c808a8a0007af01435b2318062c808c2093918c031640c6591840818b2022f5ac8c2040c59031a6081010b048046102748a01bcf4006100000de7a0023086045c400004820a1604804820dca53c0000a2508a1410fc8a94df06b8e9de280a57c1ae3a478a029400002997c1ae3a478a028c5f06b8e91e280a185f06b9075a47ae028611c43e4d8869e89af835c748f140532370ce8809a842c02402945e91e6be0d71d23c501462f835c83ad23d701462e1a478133e0d720eb48f5c0508a16012014228748a01a4fc004000113c0ac0d6b6be0d71d23c5014c80000532858048052a0eb4ae01a4f40050b048044d028299a56099f06b8e91e280a2510b048044b028268a950964d152a3300001263847b4b531b27948261604804b2a0cd29690cca6794bf12a33ca5f89aa714442821a714800004f2f835c749e2809985126a73534800009886739a9c099da3341a304d8cb8f349f06b8e93c50134b34b9e04a24e6973c1982f5c609248da78f5c63955169e75860046569f6d2192427ed3eda452a27ed3eda45350e0862ca1000022c5f06b8e9f1404542f835c83ad3eb808a8471185b440000891000044c2858240226171c61612400008e5f06b8e9f1404442f835c83ad3eb808885c31c61632f835c83ad3eb808f142c12011e31d22806909001000348480080002321589e18e30b29f835c74f8a0234400011a283ad2b80690700142d200d20e00285824022e1419e18d9092ce660c2da137c30b09121c6f8616324892c6f8616529b351be18594c00068fb00160ba2da11ddd16122539f77458c93b67ddd1652a5b67ddd16735401fa856000008cc160c27fa210000025210000462089e11f924f835c748f1405338c31c73c23f65f06b8e91e280a240000289800002845e31cf08fe981c637c7847fcce364d847f4b2e31b26c23fe671ce4ae3fa55718e72571ff30dce28dbf64992f9c51b194e7be7146ca6a4f7ce4f66ce6100740da222067740c249f06b8e93c5013cbd573ba0632f835c749e2809a400004d331cf5cee8194f3d73929819cc5935d0319255b26ba06528ba6b64d740ce605170c244929145c319239a69145c3296a7a69145c339a17f509ed7bfe8b04779f89265663bcfccb2eacc779fa984698dfe64971b8d31bfd4b3e6dc779fa98e80f600e914035b4020006b68050593637ec81000079b010000ff202748a01ad60142c4803fc808001ad60122b6c9b1bfe4121609008ce067019ee5de5a31f18852058087d3dcbbcb463e51100001270a16048049c2000048902c6e9ee5de5a31f389208318c374f72ef2d18fa454af80c000538b11c30cd3b96d2d303c58c8cc32c2ee5b4b4c0f162f80c00052b70c32c2ee5b4b4c0f1a338d1ba686524b531a374d14e1698d1ba68e7327c68dd34733444cd04b73a2266866981e2e2410b1200fb602000688d00160c800004e890000026e142c4803ec808001a22c00467152000009a8425ce6e395d2404cf33b9539b4a51156a900001408337442a130001a1fc00443149023866a958eb8c301332c6dce04a771b73833503fa9631e77fd5133de71f8987bfb49f999a2a8fc4aaee8aa3f334995ffa58e30afe2544c972c615fccf2df98afea6b1fe2a12fa78ff15199ae41d6935c046c2d71d262808d858f7ad110c62c20da3ed392000013cb27ca105a1ed008a698cef9420b43da0319da3f9420fcd3da0319865083b88f680449f030001322fe5083b88f680c5f0300013c800009e60000ff8288477ca107711ed028fc0c0004d2000026991df2841dc47c760e32877ce0ec2025818cca1076334f680c487422841d8cd3da051421608a1076334f0ac1230de12408d88000091c1b0d9000009c848a0791529b00002b60000f12020000146285a401a0ec0051809f937c380a16900683900109de48099861a89924318ab54b418c55b103cbfea4966791f89c7b3c8fcce3c9e47e660e86ff12fcda2166ff536242290ed1426a968a13618c6f5a40b46f425ec640af97149c7cf20a3325325726c9c887824cd372790112cb0499a6e4f2062a52c12669b93c828cf808589007be04e04580cb82b0000081206e1000023214bc51216024027c7846d79a48445cadde04a1130000a5844c00029984ae56ef06672b748a0ca1130000a53bae56e9142991a56f7dc32a695bdf70cc85a401bfd801416c12d0921a85b04b4652169006fee004d70b609694f2b85b04b7f730e6b284a122eb6890b01201362c2845560924457611558654a858048052d2bb08aac33000009a4000dfa400b806cc22ab14a74000df9c00d006cc22ab14c85a401bf2801418457b68c90d3308af6d29485a401bf080135b308af6d39dad908a74d7c08c20f9c97582450ae8bac1244595d17586522162401e504000df5c00ac4b2d2ac33e3050b48037d5002832cb4a31c530b48037d3002832cb4bdb4a63d9416c5d62952ca0b62eb14c9f2eb0489eaf975864a52bd5f2eb14b74d7abfb8a6b84a08770942b84a25c70b490b00900a671378a104a42c012015b3d3b78a10cd2cc071b78a114c82de2ced194546dc27b3b4e67403a4500dcc092a0da057032a0da09943c4a8632100004260940e01e25431917000010882000048608cc3c4a86525885a401bd480111e61e2543394d61a61c4546023e586986178a8c0c6634c3780d4602294d800015b0a86986f01a8c0c7ab67986f01a8c146a10b480379d002330c35aa867258c54a32861c52a2656d28ca1871cf4692895f18e008cd71d2c5010b096cd4650c38e55b6d89430e008d248ca1ab6ca49e28ca1ab6ce503a2894316d808e7247894316d818c252c7e48a232963f64b0668ca58fe94ccde68ca58ff9cf5cd129607c230cd196f36ff944bb9ef79b7fcc16941382169006ef2004535ad087254d6848a8000044c2f16ca9ad19200001363800008884336ca9ad294e566d9535a73c8acb4facc680468566d955f6d3952b36caafb69cc2d7474d69490c336ba3a6b4e5ca596ba798d008d09322d84842d4c8b6322846ed4c8b65252f6ed4c8b6728a9e5b496a422eee9481e353cb7b65a908bbba5200433864674d7290220485a401baa80139c8ce9ae520c4121b3919d35ca428843a30d9c8ce9ae521c4552186ce4674d72912244032430c948de552902c523d98c90c325237954a40d1fcc648619291bcaa52078e632433cd291bcaa52078c366486192171bcaa52068af186486192171bcaa52078c83ad2b806e82004e91403741002748a01b4b4005601674011f8008b808000766c0142c900766c010001d1e801b44a0485848042bc035e00090023745a0974019976d10485dc0000022b601d5aeda21910000e8d400dc085809009e6040002003004e91403690800e60086b5db44525193000051286138001d198015811c986b5db44728c980002940000294000028219c000e8c400a1601201410800005120d1c986b5db4473708580480538fda425afb88022918634b69096bee2018ce7830002a45113fda425afb880a3234b69096a877101474ff69096a877101c6c25b484b543b0bc071e8001d81005c85d200ec0802e8001d118016a25b4b4b8c900468c980002821109c000ebf80321de9096bee2008a00000a714218a116a7a425afb880631930000528c6460000a911e1c4f484b5f7101468c6ba9e3920b299ae046a7f6a8594c64c00014c8f6a7e6e8594c68c000144cbea7935b616730a45c00029611c000254c06ea7eec8594c8f659e882c65cf0c000a5747cb3d10594ccb3d33d2ca5dbe59e99e967300001292028000026c50874416129470100000a542c024029400004c8d0874416130000128a02000027943820f2c656bc7041e594c6b411c10796736284c0879000009a5cf18001330b9e300027105cf42c64804cc239cc54e80000988400004de0a1602402621999b0b7085809009f17bca4e78c0009d173d0b192013a2c1b7b53a39f8c000ad9d1cf42f192015b3a39f8c000ae59a70cbc13259c5f578666f058270c1f578a6669cdd578669eb9baaf14cc39e300027e1449a5200001322000027a169d35a9e5cf180013b0ce39c341337a16324026991634454d0cd8cf0454d14d434335a588a2909a0940000144db45213433eb4db80822cf8460000134a164803a6e00800009b8580fd50822dff2b77d4041167c2302d5045bfa486e2d5045bfe548ad70ba8459f08d60952ea1167c633a00074ac0172174803a5600bf4b7e49221d27a5bf65f36ba3800295f36b90b8e900a5a6a4f4b7eccc91ff4b7f4aece48ffa5bfe673c60004ec3600003a4200a16120103700bc0c3939e30002721000013908000e8f802c216120103500800009b413b4546460000ad800004d609d22806d7e00425da6c8e52d0813448c4abe70833394878409a3260000a316000004c609d22806d6e004511b6a74c60004e8a4e000744c01757d10d84f4c60004d8d571d10d8cc68c000144ceae82886c66794a35d06d0334e000742c01652c28d84af6a5851b19940e914036a9002269480007414012000004cc20ca6b5232d6c8682733a6b21a19b592786866c7d64c5b0940000144ded9316c66b4d2c37fa992890437f995112086ff3339e30002661307804d2939e180014ce3a630002621653e9ad73c300028900000a25d3180013e35d5f0d04f50300029537305f0d0cce98c0009b1ca2be1a0951200002650678bc57c34333cb66e1c0013c9bc57c04594cd9b870004d24305f0d0cb9e30002758a50e10d0cc20e596000009f15d4551314bd4d9b844b28782643e15bdaf968a5e09861bbaf04a80ddd7826594a5847b2b54480000991a6233c941319e322c660000134878a9e095cf9e2a786673c60004f8f0189b6921125098b6128c980002963260000a662ef84c5b199125d8b6328c980002946af24bb16ca65c349b16c65966de6f768dfdf28dc39cbd94dbfbe1122000004e890b2f6536fef8c54cc0a0b2f6536fef946a450597b20c5bfbe718a1f72f6418b7f7d231e0b2f67f36fef94534165ecfe6dfdf38ce5e1ab36fef8c4917859786acdbfbe517c682cbc3566dfdf38c1779786acdbfbe717c4b79786afe7bfbe9190b024025b04000201e01d8062e3416046c800004e8800009d850b012013b0800009a41dec54e980000ad800004d8a6108a97d9b323650790133cc85802402b64a8a902666142c090093c132a69c09b2aa9409b55149087b4b54d73c3000295cf0c000a65d1d95501339e1800144ba0eeaa025d22806c5200561f1dd540cce52c24129b0c584826e349149087b6324d73c3000295cf0c000a65d1dc490131d22806c3a005631ec6825cf0c000a5734713eb1a7fccf13ef127f4adbb89f7893fe621147e47e49000009e50b012013cddc7e47eca7b9771f91fd3d00038da00b90ba401c6d005d000390f002d42ae3bd71d21f18cc03a338fd92b28e8ce3fa5fde51d19c7fcca0b14a0000918685d96294a00009087000004d8d5f2cd4b8c892de580992df2ca0ccdb782480952de0920269400012cc0f0cd243bc70c04a04778e181980007144014152288000713c01e09f52692000009d111bf4812a54fc6fd20cc8f237c7841973c3000295c6b8df1e10a6237c75c48a5cae37c75c48e69fa4fc493bbdfa4fcca8ef7e93f33627f3f2429811b100001288285812012883b2610b00900a784e914035e1800f80d223830b71e0c6c0000144a1070636950f386c2642c02402844842ca910b00480553382416de821c16132800025e185bd0b099085c122daa594f00002995d2c092c2692824b0949650496334a000092867a12584ae9af42735d4c407ea94e4d1fec2c2402090406243f263770530fd99271fbfd4a7800014b2b087ff9344c7ff92e9a4c4ebff4d938a2a0e914035c980084e2962337ace04a00000a2752deb38333ca152893ace14d931f59c1966a531f59c2988492e42598fac18922f492e42598fac28ab37492e42598fac38e63d492e42598fac48c125c84a909fac289325492e425484fd61c5176a925c84a909fac48c3582880e1381c509500009b160000710e0040000928400020a8102e49a509d00009919c000e21400c70e59202542740002799c000e20c00e143964819a52d8e5920a6ed2d8e5bf487342168b7049238cb45b8654ae38cb45b8a6958e3e770ca4698e3e7714cc9d544213aa9000009f14200001150b8033aea7440000294000029973c3000299000044c3400cebb0bc99a8942b77933533034d5a894ead9a6ad4cc15b34d5aa98719bae9000022908b335129bad99a899c0e142380004a8d000008a8400020704014e68a12c00024c4f4f067024a12c0002446823c19c1942230000ad84a08f0670a652823c17490e62821ce1ea4004660dfb8244e74837ee19272d20dfb8a52cb4837ee398eaa123eaa264beeba44495f1a8948e52caf8d4cd2ca2993553cb2badc333949546a65d23949e4db5731b01d4021524c2241000040c80a1612010320200010e60281c54930a908873cc0009586c110018044071524c2a4400004b308b9fe0004a4308e0001290c23800048f0308e00012020308a17848048f027a481c54930b92000024973cc000938400009384000091a04000097e050b02402468185240c424908114ac22e7f8001250c238000494308e000122c0c2380004bd0308a17848048b03389120621248408ce7980012309812076021604804890327071524c2e4508b9fe000484308e0001210c2380004870308e00012e40c2285e120121c0c08e0c4249081124748c00097121d0a08e0c424908314a708f800052ca708b9ff80014b08ba7e0004a8ca708f80005334a50470621248418ce9180012630a0fce0c42490851422e9f800122329c23e00014af87141f9c18849210e348c16478cd0e50b024025b06583860e4e334004789c3072718205831bc1f71000012d0800012a8285812012a833200002561e2771521604804a20a621612010dc090c2c27ee6c9e0a1600900ae50673e7013268285802402b9419d32304c2c090092c113de0e099cb0ac4c59f70fc990b09008560508588ebcd42902858048052a16012014ca0aa3af02642c0240289711c18ac4b6383159980ebc7e4a1081505475e3f66108c451216048049c242c31148000092850b012013ca0b5626a16048048c20000269857ae204cc40004ecd0ba401c9a017baf5c4fccc83371b49766a304a440004ad2766a304cb00af344828a20de0c925d1441bc2955ae8a20de1cc5042380004a60a2850e688000090c18470000944190a1439a400004820b9e180014e3c44754d4000014a298c21471aa0279e18001462e7830002a98b0df8d503342328e39578669990c718e1a19c71ca84d14ed1c1c0014ae8001c5a01721748038b402a38cb090cc93918e34094a7800014b2b3c638d0669193e9a0cb93c64fa68530000126319a13491ea1ce1025cf0c000a573861ce106650e6b890ca1430e6b8914c859200e1900a161201018310c451490ba401c2e016522c4d249ba38812dd1ee8e20ccf744f84194f32ee89f0853aa5de13c39239a880429a2940001262aa5811409200001223224e5811419527adf0450a528000249ac73960450a7d8e72ff0450e642c90077f0158a41140910000efa02828d208a0c94a51a4114297a2cbf23246c0466c058273d80011582b07c08984e7b000229040001148200008f41d0988874580011383c28226400002797498001128319600009d18cb00004cc28be454d2e8b0002230400004d880000988689fc9b19600009f1a4ae84da5514a23aa6b93c6a809a11c000254629149d27a935273d481344a291ed34a6ad29a5026204514a00011f0b612381024a500008e864e48e04194859200ea202259c91c08533c4b3933be08739672675c48e65b1a28400008985880c2681224506134092a48184d06529490309a14ca4818450e398830960832204ae0c25821c90dcd37084b08008a8e69b8425943d60a339ec000888443ac7961213a2c0008f17758f2c244e8b0002345825ab1e5949211371825ab1e59ca53c0000a594f0000299943860ac587ac046719aac79652d73c66ab1e59cd232700046ce32700046c6460008d7464e0008d6c64e0008da16f59d8537ac1450c16b1e58c841e98b58f2ce443e2f99561eb031247f7c5f32ac3d60a2a3fbe2f99561eb05190b090086c1d816096044c200004520a1609008a419890b048044e0b9e30002644842c9007170100008541b058c800011282e7a16324027942c04804f200038a80a161201098285809009c850738a85824022305cf1800134800009a50b2401c4c0400021106000013708579cde98c0009d9a1748038880ba5738fc4c00008f8400070f0142c24020d04842c04804cc2f31ca485824023a142c90070d01000013c84a8ed46c30000e16028584804120800009a50b012013e21f941c13380004642f8f8642386672174803838098fff4910b090080c11583bf12a0400052d200070301447eb077e6609211df99463921749caa408d81fa90ea71fea36d3093d3ac54f9460127a758afdf1893a6424f4eb15fbe51526424f4eb15fbe51a022d6546427425d045aca9c8a0c9e84ab15011249c1864f42558a818a53c0000a595386193d09562a0a3368c1093d09562a0a2890c1093d09562a0e3020182b00001d081000087c1a81c610000232173d80011908000e7c0800043a0800023304626041ca48a400002645cf18001322000027c52d926a323000056ce78c0009e5cf600044c28f12da48098886465b5bb419935ce0008f18b5ce0008f173d80011e225b7f12199391e6939ec0008b148b793c0973d8001123416f2781327e24d274b7f2409525bf9204c0003870200010282692842118001c28177a4a2000025c487c000e0c09d7a5a53080013cce00009513c7eb52094c20004d33800024c696bf5a90cc88c95a7f6a4334600076c1a50b4824819a2a2548f81159f19a2a2548f831968f2af4bf522631e55e97ee49186395748f8114870c31caba47c18c0213a89087ca084ea644c56ca084eaa49721b6504275728a904d14104d408ce7e0004142a0609d0c0008185d071427430002021948734400010e243c8691c09273f0002145cf180013cb8bf0d23832800020c400004d2277e1a470a7c3be1257282408c434fa4864a03f0d3e922951bf0d3e9229934a0927f35a12d87f341222387f34324431c3f9a29532786387f3473e6786777f347328c015d24b761520231004e925bb0a902ce0194b3752be8408824a000002194068459ba95f420c420001c9b004e00000f2b009d22806987001ec018a1160001350a858236508b0000998400004cc2c000009c8769885328c421611600013e3088c0002a9853e026ce970937e180008970186c14d800004c8a46431508b00009e61130000a585b30cda3d0a6a232f4502645a62931832a6025b0e832a6066d0452000044280800012228504544180c00004b2a9c136754d58a84e035302026d041d695c036ea00c404594521000256130653ed0b092908001290b000002621a7da16129d3000015b00001270a212e3ed0b1995b49f68594d1315c7def4b2991410b8fbd99259cce809f6858ca3a4500db2802000048502e0b813ed0b29b813e3092ce6a38f6858c9000012b09d22806d7c01601c7b42c65000012909d22806d740101871ed0b29c9158a7582bf02329bff454224dffa58000026c65a1afc4a32da1afccca8896d3757f531d22806d3c011bea35f9943477d46bf534cc6bf1250bce634ad2a54bce634ad2a62062000025902e19a4f8f9618094cdf2c303328242a5100001230b01529244ba2ad422600014b034ba15098b5795096536af2a33226655a4ef133542539f1335466ce3d212fd4c372ad11e6e55a4eed375425293da6ea8cc102d97ffe488c00000978597ffe4900000988583382fffd95088c0002b400011182000014229427f99b14f92a40994d800015b07e70584fefdc2c6635c6da844600015b08570d84c38a536331e4d29645a9ad44430ccb6868265b4c5b1987398d04b1a3ce63433392510ec92956292d4b8848260000f1202d00567fa12820eb4ae01af700740af5d67ec8a4200048c34468acaf5d67fc96484000908400004d8d58b9bacb07c22971908a58b9bacb07c634a7852c5cdd60921f28c748a01aed00580a297375960f8c5162514b9bacb07ca3529e375960f844800009513a4500d7380310b14f1bacb07c62954a8ac53c6eb2c1f28c97add34fe911e2f5ba69fd24ea597add34ff97672cbadd687c2322177fd10efab9f892c12fab9f994c48cbeae7ea6100010b0bdc4ae8e9287c08c25cc95cfd4a2332e64ae7ee660bf50a2400089174ce7fa28900023996ce3f248000114a5476ce3f65b9f8ed9c7f4d0d3fd097c69f92246ebe34fd9277baf8d3fa5065bdd7c69ff351385a08744e1685451308245c1d2280689f001c8042289843244231308a26114a00000a670a261144c239a5364a422890801185d9291862420046c39308a2611ca750ba3a4228908011a8508a2551652588adc22895459ca89acdb08a26a2c046acc7984513516063000009a4e9140353a008000098c1700e42289a8b011474184163350048b69620eb4ae01a9700400004d884412584a89a62b441258cd01000294f2b74cc92ca6193724b197f164dc92ca6a12125fe24800004d8e0e824bfcca912ba092ff53045040e412baa418c8a93324bfd4babc101e64afe0463724bfcc91e94dc92ff52ef7c20608bfdcc1fa9249a71fea3260000a58cde70fc99ef78fc944df75c2ffd3028022c2a04c400000781805062fe84c822c0bc04215d0c5fd0b908000112408000236816810fa5e8cbf0106227c0c0004c4220000088e05c08fa3e97a32fc04389464c000144a1000004920800041480800009a85e323e8fa5e8cbf011228c98000294000029400002997c06000299000024704000209c0400004cc34191f47d2f465f8089191f018000a240000914100008250100001310891e8ec4ba35f002058a640008fc18cf48f47625d1af80103469900023d061647a3d2ba8d7c008162a05448f47a5751af80103466446ae9a66714c00004ac2000103603901974b480000948400020640400004d217954825e655e55219a32c000132243e0600027c7800008150113dff4a33c00013cbe6600027453173c7e2519e00009a5f3300013634ed73c7e669342cd20113c0d26859a4022b05d390573c7ea6ad84fc4922d36c22b4a952d36c22b4a98ad1bf124ee5ad1bf32a16cb5a37ea650448e5100001230d106a3b4800004d8be0300014ce08cd0704be018000ad82719a0e19f29c75a11c533d4789b1c328e3c4d8e2993e6c8704939736438652cb9b21c534c71da23ca630e09232d31870ca840008d455e5a630e2999a50ac11cd288c000009485874d69000009885000020f8121e231c34129f100000a57c0600029400020e8100000a66801c96c0000274400020d8141986482548b330df52a67c060002894000082e04064bf12fa0c00052a67e064bf330a864bf32cdc54325fa991a60c90494602b930648a52b382b930648e6d10648244fd1064824982c910648a500c0ac4a0b244192399a0584f83000120821022627c180009784000097854264000026614000044e08000436090f1a62100000a57c060002940001128200010c82000014cd07000009f100004460800042e0a0022a940b013600001362f80c0005338000109823fabe83000144ce834ffb01343f1318ffeb37237e265c422940574204a3282ba1066a5282ba13f5327fa13f1345e289627745cca94936a33ba2e654e549ed13ba598a808dda33c7995399f0c000458b00a0b1546427c1ae42fd201122d721669008910d445058aa7227c700011cbacb625091540449f26b90bf480452d6f65b12848aa0628873d96c4a122a828c8b2b78aa5212d1656f154a44861656f154e4818614adc5501142d8c30bd3ee2a828c3808e4941000040502d039250800011583c09251000040103800004a88f325a530800134ce00021f05f29e448253080013b380008741a4a7912098d41920923f7ea0c90cb15f7ea0c914c60924ffd100001210b00a12fc492448c5097e65089800052c0d318a12fd4c462bf25fa965318afc97ee6453dff49dd678fc4a527acf1f998846bf1223cfc235f992775bf08d7ea539eb7e11afdcd38e37c21a56371461d8ca15371b45c2d84d460922000004e897e13518654cc257e13518a6912bf09a8dfb9822be32c695f8118f1f84d2b1a972a47e134ac6a5ccc2699243248df84d3248a5d0f7c26913fc48318d25049abd2090973e6af486454af9abd22921b1caf9abd23950c72be6af48e60c0848b68123122da09a06245b420000456080007f4170706424b09100002290780000fd8200004942136424b19240000246111a6c849652a0200052cad71a6c84967308d385b9259ca4848869845c95808c1718d38468e7bc71a6e9114c139c38249b294e70e195fd694e73aa5cc2f7fd1274ef3f12443dd3bcfcca4899774ef3f53088c0002b60a5dd384d3f739774e524fdcc9175053bcfd4a1130000a582875053bcfdccf50539490a54e1d414e5243997e3284e6e368880000fe221351824a61000279744e13518650ed384d4629ed384d2a68e66134d8e1921f84d3638a5bbefc269b1c73054a04e00e695090504000828470ed8e695290a08001030d08ed8e69539100004042c3c0823eced2a0224800010e2000026447c208fb3b4a818a9580af8411f676950519bfc208f719da5414547f08628cf3da948224604315d7257ecc82058943f0862bae4afd99040d151f84315d7257ecc82068c5d72f6a520831047aeb97b529041884c022eb97b529042889d7c22eb97b52904389623be1175cbda9482245051cf085aa5fb320816369473c206ea97ba4102c65cf1e8b54bf664102c510c73c7a2d52f7482058c859200e3e027c04c04a81b80898100007a6040003f5028589007ea06609c32064c200004542f86000237059578a2000044c200008d4122235e69000022217c300011983193e1e00027990c7781285802402b633c31de0ccf0c618ad4c00008b17c300011683230d582490b00900a250c7186ac32f331c61ab14c238c37ead4a2158e77ead4d21078a13e180008b861f1e689f0c000454200008a840003ee091c21c6f9e0493e180008984000113080007d41000013ca160240279000013a2db8df3c1942c012015b195b8df3c29b52b61a32b533e180008d10000468e30d99b0922d86ccd8ca7bd0c781310c1858490eae1830b1952ae1830b19a23d6d087017e3ac3223182fc758a491558c17e3ac72a556305f8eb1ccf8000f90cda509936944c32e5dad29c0000991492cab412a400009e400004f329c22e7fe00052c8e595686632926ed0ca32f2926ed14d01956824a420cab432f8000fc80007e64439e10655a299cf08329136739e19d08b2986042c4803c60c9e50242c4803c208000e1c0882c4f2820000ff0a1648038502858480438a11789e09090b0900851000085123b25e278a450cb8ec9789e392d35cf95c4f00450b1200f708000ee8300004320a9ae7cae278063309535cf95c4f3e14790a9be10e7d0b405186be0c2acc8200aaf830ab7210c86bf0842c088a0cec86bf0842c189378ec86bf0842c28a47c29e3b21afc210b0e30653c76435f8421624636ee9d90d7e1085871800071c13a4500d120231811c6504fb8ca12164803820b819b8da2a12e6a304963a57351865408000a269128000a240007584e914037d033c534af8833f69a57c47f4c295e1ae314a2334af0d718e60b9a4cf0c927573499e29545abab9a4cf1cc1eaec60933c7323439b0913eba68736324eb74d0e6ca5486b74d0e6ce6483d687360232b4a021e182eda3204dd0c176d29055006003d7a30f5a01108e064c4000048a0b84c928105af22a95f018000a317c0600029c56d0f93645a479af80c00052a8691e04c294b48256694b4866931ad6d518d6b6c88b3b56a1449c131104a4527c0c0004f2f72d49a800004d2a72d48136e72cc9e0cca0e7692d16053825485814e09800011a312ac512292fd6049249497eb065fe39497fbbc733c4a4be0d214a82525f0690a6e1e1528400008d102962a12205c22962a524900c9708a58a9cbe0300014af2b65611561501186561172895011585b2b08b944a818d41de97a91aa11c5108000116283bd2f52354238a221bebbd2f52354238e2488d75de97a91aa11c914dcd346b4ba931423858f5734313ad2eb4508e1631de97a93eea11c7109d0cb5a5d4bd94238588ab065ad2ea5eca11c3449201960cb5a5d4bd9423878be0300014af221960cb5a5d4bd942380433132c1969d4ba97b28470085865832d3a9752f6508e030d270004a002c02d70055c040003b5402a2017020001da601000364200d500c7b4a08000768804c80000363e00800042980b33b5a100007a5804000d06c008e07603119dad100007a4805a0000341900200004850200004b9025fb368249cf0c000a184c00002134040000906046018ff66d0ca111800056cc000012d408000050208001aee8010863fd9b453250000014e2c30c7f9e4da39e7860005288d2c21be7a5a004600000a31210df3ce168011e7830002b972086f9e9ebc01190000029979863fd98459cf3c30002891a58437d9085808ed1c1c0014a50c7fb31923998738ff6651c52800002844ef8ff6651c7324b3c37d7094700470f7f69c714e3dfed38e2998a3a38252bc51d1c3325c08bc5151c714c8f2ac7fae78600052b95b587e4c61093f259b61093f66706732522000004d42f8465ae7830002b6000081f01000024a119610c84d13088c0002b632e65ac8ccb8815ac94ce7860005089000010320200004b89bf1190948ea8df88c8cd445a71192988ba8e232530bc32d6465f47bdd4b6b27339600078380632c000f0700c258001e0e017cb0003c1c0324000f0700b658001e0e01a75f65b86f3920000f0500f81d6a284580004d8b00006b360046b5284d80004c89f716bd426c000279b0ac45626000024e180f47c456664a11e8f9fa56a6a1905b5e9000009b1c808595894e5042cacccf338f839656661c3d89656652504f62595b9a3a2cac492e831ba2cad4a9418dd1656a60b75e88f4d7cb6b324c535f2dacca84000e6500a45b235f2dad4c2230000ad83646df7adadcd18001cc20164646f32adadcf91a788a1a58119210003974031628ef96d6a5089800052c600072d8061150a3be5b5b9a0c51efbd6d6e5d6e14ef5d734b0631c2a266c2a5c6c2ae7830002b60000822043f30ec844d3225422642a62542660000444231893ca84cce2881e54267ec0c844ce7860005338000101408d2c3aea060005133302a4422703fd221333e864a844a697064a84cc0001ed404000dc2802346ca124108001c6e011e0491b09100001238308001c6a017062df0491b2920000f5e020006dfc01102ee2b9e0c000ad8000213048133dcd988600000a51000354300219bc1c1339b37959e594d6510936332b0c19dc3f267866b05bf6666d2d6dfd34a1530ea4ea842260000f36020006dac0160f72939e1800144a0e7ddaea06000529f439b704c959af1c12df9af1c334a1561d2208a908951000095766c11521335122888761229000009e5cf180013cee224d7850100036aa00ca5c4481336b939089b4712694a471204afd23890660001dfc04b011bffa0a10003be80b29bffa14c108001dec069648dfe64519600009a85400003f5020006d140118184b246ff3251960000998400004cc20001f981e0000da1802000026104f259237fa94000027e120000d4240089792c91bfdcce980000ad80505b690c60b09c8c378099e688ff63824fc98192a7cbeb3629452409454a42000014b317529b203216d520000295d6f321613224c8584bbc93216330c2a5193000050890cb8551930000532000014cd60987693ccd0844f98e144266a5cc3ac52b84226551228a8a09224092000013620001e081c0003622008c9aa824890a53220001ff040000289000361e00c57355049121ce5bb6a148700408c4d54125799395db50a478c808c41b5b241927406d6c906594b036b6485300007c410003602008c9b2820000f7820006bfc01d038400008d84c0000d3140084a2888852694d2000013cc22c000279a093940942230000ad84a09394198394126d9214d5b4e502484ada728329e1995b4e50a732b69b624730ca7fa25c9651f924cb7cb28fd94b4f7cb28fe98fe1509cf61d1465800026448109e2112519e00009e571b84f10994678000269a66dc278854f598390be3c0408cae11c71099273c238e2152a59e11c710b999556ff12040006e8805d018c1ed56ff5208500000dcf00800041b02c350ed5dfc0885704f86a1dabbf8311080001ac900420477c350ed5dfc2893e490001462c000041502000027e13b3be1a876aefe1c5088c0002b67d12000284519c2d9df0d43b577f1239bc4b39e150d855bc058c2230000adb8face785436156f016398f05fac0cd0a1d8daa50ec6d9f290001362c000040702204c949000004c8c94d196be4900014af9480009e5f733432132e4999094267c93323342c932d2ab849909655c24c8cc47103ad4800004f308b00009e400004e89066bd42230000ad8000d1b40089430ac4fa977165666c2f5af480af4ac4a7997a56260b75e93e862dac4a94316d626449e51207f1e092400008784b20fe3c32a550b20fe3c530641ac99e295d906b2678e686ca10001a870050a58d848a884000ec82383b229636524000026c610003ae0e49c76452c6ce5f11400056c00010e24a38f92ac3602314f6521cdfc08c2f6756cdfee5ed5ecd5b37f0233663b4dfea49d6f663b4dfee54b7b31da6ff73582c142000714165c2e210003860d6228b0000d0d400842c4d27e261c40953130e204c61942c24955b8650b1979cdb841462ce67d4e24d10001a5f004c739204905639c90650a175639c90a600034210020d9410001a570041ed9b0908ba7b66c6442974f6cd94944bf4ba7b66ce571afa5d7ecd808d41c7f1202070065071fc4816b000001e0a01a0e3f8905d800006a4804a8062a6071fd48550000043380800023c817c0536454c0e3fb9100001298200010ca0200008ee0420000024e816364b30317c0890000126c0b0e0061b259818be0c5000009e84000d1f802800001423224f79b3b08001a3d00600000a64a61d6026536000056c0000272109861589d39db1599a53c0000a11208d30ea536000056c92a60000532fd09a10899530000289c7c2684267f680800023f8105c2684266000025e13b9e510894b43473ca21132000012b0bdaf1fea95f018000a500002521a35e3fd800009385fb88fc9717fb88fd981929630618cb5440000a269ecc30c84e0710c323300007d701000046902815b46425222757ab68c8cc7418b6b129020c5b599a40bd14b6b53000041980800022281f0581a914400004b42000683c0110709252296000012b08001a0d00400004f8800009a8541526a450400004cc309415204d2bdca0a91fb3000012082000027c5046ed204be08080002298100000a50bc6ed20cca37691fb2ef38dda47f4c21f4ac490461f4acca6e68c3e95a980003da80800022381108e2112538000f66023adc23884ca70001ec40695b847109980f196889e78c8493e03000144a00007ab01000047a08c4f3c6465f418000a5a40007a901558713cf19299f0001e9c046278a24c94b8bf13c51264e6000379c02322ca2000379402605d85b49f018000a2500003cf80800023104811f61612fa0c00052d20003ce808f431f616333e0003cd8098e32e2c65cdf1c65c594c8f71f616fd952be0300014b471f616fd99c6aca16fe9671ab285bfe60000f1e02000088411d94c224a70001e3405d5feca61329c00078b01a57fb2984cc346ca15001246c24400004989441246c6492371441246ca54b19d000052d2e288248d94c4fc510491b394cbe288521b0118b6ec22452778dbb0992476de36ec2a54ab72db78dbb0b99c64de36ec2e5c325e0df4204600036cc031030e168000022f04623000036bc0200008b410e45242000004c4200004a4310c5c9aa58ce80002940000299000013e2000049c340c5c9b2000009d1000024a101e3c8129b943c7906648cc5d1b0952c67400014b498ba361303f1746c65b27e2e8d94cf87c65a5013e321284a09f1919a50479e32530001b2a01000044c20594519600009b1603b0b69246780002645f27ec2c254af80c00052c67800027999cfd858cd079fb0b196b1e7ec2ca69d742c2487e2eba1632a3c5d742c6630a846161130a898000024210000252112ae68ec2a49000004c8bd472ae68ec2e54af80c00052800009e68a3957347617321b2bbb43a1022bc36577687420c6a10d734761724ada08776874204546d043bb43a10230be26dd85489f4abe26dd85c9268abc46fa1022b453455e237d083185c10b7615227d2ae085bb0b927b68ab8417d0811673455c20be8418c8b3ca09bf9ed0b88bfe7824400004a880007a870d2bfe7864800004d232ad2bfe78a5da95695ff3c731a57fe356a48334affc6adca65f295fe18581192d7ad33c32219ad7ad33c52478bd6bd699e39535d6bad3780230001a38151ca04c82c2382414c0df1611c321383c5c225114800004e89113d13522acb3a2026872ce8819b28b0a2066859ef840952cf7c204d12ab34a16796b0254b3cb5813180001a520119d651000012108001a4e0160dbd6d2400001322236d5825eaf1b6ac331c8db3e2c65fb18fb0b1987362484492c5b124265a9716c490a98a265a20d22642499e26913232eb7c4d2264a673ca10c82e8f048b02e0ba3c32400002690aae0ba3c52f99aab82e8f1cc9d705d5a85493cd705d5a85caa6b87a340408c7009602d4061c095000003f302704d000007e20461583ee2000025217c180009486e49430f9154ad720eb4835c0518b11df26c8414ea2d6b9075a41ae0295ae41d6906b80a64bb388826338dea12fcfa22adea532314d2b6a94be68ac263392d612800021b040001150bc3f392d6330c821fbdbcb594d588a2218588a4d720eb486b809e589fb135000009a4cffe204d0ffdb5098852b6900004160800022980fc52b095d8ff14ac66507116509ae41d6935c044c2d49961612260000111091634cb0b29200001322d720eb49ae023c4b62c69961672f8060002b6076ca34d60b01181db28d35be2c0c63821b69cac008cf71cb98a2ca48531cb98a2ce5f3690c576a51606335327cb0908833b27cb191000012c97e764f96524b92bf3b27cb3952520004ac68af9d93eb0119fcf9caf9652273cf9caf967240638e98afac04553631c74c57d6063032504f974cb42a1c7974c8489ae41d691ae024c5a9be5d3232480000488995be5d3252a56b9075a46b80964c72b7cba64e67d2b793eb764045f9a2b793eb7640c66ae4b22c8c8b0bbc964592920000134985de4b22c9cae9c1772591c808cf8ef32ca8b272516ee45151c808b094b77228a8e40c630a8133c2a09901ad61d0a11c00025c7890a8185fb48448a116b9075a76b809516b9075a46b80951000024e16b9075a46b8094c162ca11c00024c40000931000024a14000025104f31508b5c83ad3b5c0488b5c83ad235c048880001230ca6d720eb4e35c052b5c83ad235c049e0947ccd800009085ae41d691ae024d04bd356a420004b8cc72fa6a13cb79a6a3330458a200002445ae41d691ae0245054458a400004b2d720eb48d7012182738b35404b38b02659df8b19a85068a25100001262d720eb48d701262000048c201e48824a1130000a251ae41d691ae0244400009484420f24432845ae41d6936b80a56b9075a41ae02940000965ae41d691ae024e113c20f244531841ff94452d720eb48d7012308b6107fe511cc019ed100f204f0c90e8c1e409e2957c60f204f1cc418a2da26b9075a46b80964c516d210828b0976184154c2a6102aca222420004b8c22b29000009e611600013cc8400095193cada9a00009a6a494f1584c949145633484000966292b69374b484a132a628fb08cf920418c3010cccb5948980c8219996b392844c00028940364233252c022850c0002961121b2119929603181b21082c94b018a2b43642105f2c0631908cc95f580890e3b211992beb0316568ec84664af8c38e36833c210000046c2f110c34c526b9075a435c04f2c47699a800004d267753013ae41d690d7013b40eba6a1314e56d25c7672b09523b39584c3848a2872c49a51929624094713ca589066794b26d4a6c28a1370a289cf0a6924dc678502529e000052ca4f19e14199c609a14197278c10c48a1cc932e1120147803260247000001d1a019817500c5820000873013200e14600000438809c509500009f87c2e0000044a808001b7a0119424a0001422418325d150928000532000014cc00001410c8374d8514000289998167481391bf3a419b188ad89aa260000f3300800009ac190055e204d28055ce48331ed63d204bc2ab1e90668494000299c8f4f9aa1450000a261817af8130a2800052e0417af833000079280400004f43215a2f81284e80004ecb6e9ae8be14dc4a7729100000274601776a74c000056c000014ca324a09b82689a460826e19f1900800012d83212cadb70cc000027c642375b82579b8dd6e1980003c4c0200004aa0b1209fbb4921e9f704a8800014b2f7cb4cfb8a6000013486759f70cb959d67dc5330a10990000099184a80004c88000099866848a00015b39e0c000aa50000091c107c2c5424d9e9ed989545241545504000295b5fd53652c49af07162409a12a0001362c43e2924274000264614f8aa5849400029613a00013cd29f1684e80004d36d9f35da76c6910cd8c89f34a700002698c04522f83285a41148be14dc28be04900cb0a2f852bd90658517c398e0651e2da2d000002450697687963259c000023104000d590082ed0f2c6539e0c000ada080005130d6976879653410000a5cbda5da1e59cd29e000051280b44d8f2ca52a6000052aefe5a26c79673324144d8f2ce52c48626c7ac04642248bb46c254b29e00005280000533445da361320853141eb3e116304298a0f59f18c869aed0f59f08ba8c34d7baa7acf94600034fc022b1c51b7f49420f58e28dbfe54d143ac7286cf84628758f768d9f18d410c6dfb2285cc10c6dfd25965cc10c6dff2a261c28a98230d9f08e515306ad1b3e31a14188230d9f08aa04506208c367c63540000106c08c28470000951a14000011983a0e09c51423800049880001262000048c2e79800123080002310400009584234e69488000908612c000244527238e70253200025c613c00025994f00002965718e39c19a13c000249958c76e70652b159c63b73853000022704401d12689123749024a5f1bb88ba9721be37711773277ada274a7bac12400008d84534f75865361a9eeb0cd43c9b0b689cf300024c5ca76c2c2490000091132ba4961e59ca95cf30002592315d4ac1eb01196caea6e98f5808a90aea6e98f5808c496d79e5948a05d25b5e796725385753b1e7ac045158aea763cf5818e528aea763cf5828ccf0a41e26041e698a4e78c00099173c60004f8b91fa66a46173c60004f2000027984efa602600001362277c7058cdd3bf1a3165300d3da4e1f0c3c12cb3be199b65310e96d2617c70b04a91f1c2c13361228a9624d249d19624094a7800014b273c658906657182489065531824890a6e80b7ffe48268191bfff242f000004560c6fffc91000012d0b00001e581000085c11071dc6fffd920000256100001322e78c0009910000f240800042a0800009f126e99a9d18000d8a02256d3013cf1800134cf12b6987eccad8e167f4c0001e081c39f5b49afc000ff829b9d5825135b708aac5339e3000279c11c2da4e98c0009a5d1b1c1612e98c0009d99b6382c66030316124cdf0c0c58ca8df0c0c58cce82451000042426589349b25890250bd92c48333c5ec96247f4dec96f4b3fe680c509d018a294419a4823441812ec4c68b1445308d16e2c65b1b8d16e2ca64d9412f06b36121320359b09110f2581acd8c939e30002797274b0359b294000026933ba581acd9cf8ee8c1172198d57c48c4608bb9b6b9dfc38944f4608bb9b6b9dfc48a97a3045dcdb5cefe2461813c0b98200008341082610805e288f49af3488bba778129d3000015b200002321000024c6025dd3bc1994da53bc298a844bba63ce14c000089840000926637051bc195d5f7051bc2982f7fd1263379f892c98b379f99425c59bcfd4cb8b2f8f7ee674c4356f3f52a4c4356f3f530d2508f1be9689173de9049474b9ef486509e5cf7a4534f2e6cbb48e69bca09881de50800011221bef688f5bdef049236ed9a8c5bce52e75db68315e01188c5bff32126a316ffd489bce6a316ffdc9358e68315ef81152c73418af7c18d3010e604db82d09851800046c2dcb451460001190b113ad34a300008b860f947c0004c8d7e7b40940006ac114bf3da0cca97e7842ca697e7443cb39a527fed04924867fed0ca8800014b49e000052ca4a4bfb433484197fb4528000dd089e1065fed1cc8e08257c10b011e08257d11eb031a0d14288469a2a152384d024b2327c3c0004d8cecb1c26832a9193e1f0001448000099193cb1c26853019658e13439aca5af09a14b4884f296bde14d174aa61396b9c60af5081848000d485f2e954c272d738c15ea1070a64af974aa61396b9c60af508486d4c0025e0014b008000dd440088a000001a4b400560242c4803e0a008001a4ac0060a00144a0456000006e9a004ae0043a25040001029008001ba580142c2402052010000815401744a111f039016c021d12880000965ae180025d05ae180024dc05ae42c690097416b86000959016251290000124800012d82000049a80a1604804b60800012ae02744a956b8600096416b86000933016b90b1a4025905ae1800255406671c22209ae042c090095c1a601e26b8600095416b90b1a4025505ae1800254405e508980005128c3823694e116bbd800296536bb1800296536bb18002846536bb180028a194dae42f1a4028a1a3f61821601201430ea62a94daec6000a26536bb1800282194dae42f1a402821a69b4cd94daec6000a7194dae42f1a4029c6d31a6026844c000299cd4454286000144c8f3e89b0a1800052f341220267e0344d58f0288098b6c20a2066844c00029c78d245490a18000528908f5e49b0a18000518e705712026e49a2404f02600464924312066850c000289c6922404d04d244819b186b90b1a4025c50b090087701500f4611dc76603151200001422d721634804a8a1612010ea030c87a308ee3b3028fd90f4611dc74e2c38c8584804388080f46119cf3b3028a643d184673cecc0e335c858d2012480f46119c7bb3028b90f46119c7bb3038cd035c30004bb028988000092c10000246c04f2000024905ae180025b81503d088c0002b646b8600096a0400077e4012102642cd70c0012cc0d1824c14d844600015b35c30004b1022c59db4a285848042e8080007ad401884c76704c2230000ad9ae180025681c16e61d9a64642279d5c64266111800056c85848042a8080007ab40105a6bdd7152b13422600014ce0000ef3802c3cc72a1130000a240000289800077940100000a111928ed850c000295b4180024f817fa47c704d2721634804b8a33d8ed4c40009515bb67a3826844c000299c3970ea850c0002896d0600092e061c912a1130a1800052f34912a13349c858d20124a2fb2a1129880012abcd9eca84cd103a251422c00026a1504811a894a116000133080000998400004ce0d1897c4412a31844600015b00001258285848041b80e2825f66d0880001248285848041a80a425e40813cbc952b333f0ca52f63f134b08cbf33426c0002795e6f0cd426c000269b4fb86027339b486066e35314800004e8e4427a66a6c600000a24233a6027aa33e3083309d31f895368ce98fccc8cf0e27ea6451f0cd21994f0c04bebca786066d4452665344d5329a26d08e0001270b808e51422d7217b4804942d7216348049424bec3824a1130000a670000767c01a1e1d2fb0e194226000144800005130000ece802000014622374bec38a768300049c2fb1ba5b67c71cd81d2fdf4714a6d06000918636374bf7d1c73e563757d74700461974bed2a1528dae97da542e72b5d5a444a02046379298389488000762c01181d79298389c9469c238f2661880c5978e11c79330c40a33c5435c30004820a1cd14800004d8a16024026c5ae180025e139a2a74c000056c8869734d90b0048056b3b69a02674c000056cc5832404df76d0c903335c30004942ffcd696508dfe6b54480000518cc9bf1a09a4000052afa62751a1996edfc682533f6fe3433fb49d468a6a1f63412979307d8d0ce24907d8d14d902a0d46d1000012b827023a1b1849000012a82858048050c2606e86c612844600015b0000098c14210239d0d8c6642c012015b823892636329844600015b000009f850473a1af86534100024d047c7124c6be19cc2230000ad911039d0d050a990b0048056c0a39d0d050b99661867434142e718ca839a10204694f0000299c000085c1610b1200f07802a514b5a94f000028900000a240002150600000a1142c4803c1a0093e28b427ef8a290c66442c4803c1200aa5b2d097bbf4ceced29a53c0000a25000020d048a2dfc4a54c0000a51e7c516fe667da5b2dfccbadf18ad96fee6611e594800004c8a1602402645d7a5b50b0048056c72de16099a400021e190b1200ff700a14b78eda3396f1da4329bfd96d244c7d1609787f1f45866744a27ea2522329516a442c0120154d27100014cd34b4888274a3c222198329ad88866446a7f220952a16012014b4d4fe4413635bfc886506735bfc88a600036230025a00c39b6829809808a010c39b68400008c416b8c00112202d71800230c05101141db191000022f04000111e026000008c1013045076c64800011682d71800223406326bb30004c42d7180022fc04c502283b6529ae3000445808000222c07000074340121e29f89b35c6000889010000444808cf585026326bb30004d8800009b1589eb3b38675c600088501000044280c67b40613ae3000441808000220c060001d05004673c21132a500002b6349c9aef300056d1935d98002690000134c44f688613347180023e1969edfc86153000023a16b8c0011f40b5a52c6b8c0011ec0d000039fa00883cc52d6a899ae3000479020000146200039f600800005388ba28b4268200014ada180023b817f74b39b4668900022a145b4bad094d71800239811aed2eb4675da779b4a66b8c0011bc0a11452184b6860008da05f9d145218ccd718002358142282d0896d0c0011a40c3ba282d099968514c309944800114cf748a2986153528b3530c2e6f80980744a135c60008f416b8c00112202e894421e000039be00940f344a4000027c48000013d08000e6e80200002630499516a49900009d16ccc0011640d27100014cbf4ac888266400026c69388000a27232b22219a100009916d0c0011540bfb25b22219a640002796ccc00114c0bf062a88254c80004d2d9980022881db862a88663da4864e19882ce8b49b3300044b033100013cc3650a6a6ccc0011240cc40004d3b7942813ae300044a08000225040003e2c02b1597285066583b9da47909d9c12a584ece09b0832936660008f413dce06d6ccc0011d834b9c0db100003976009c2a4d9980023706184987536660008d41db921089d718002221000044420001eee0158acb24213310d7180023c400011e310870e9000009e6326bb30004f2d71800234400011a22310c225464d7660009a5ea58c430998c9aecc0013aa5d6d21854c87f90c2248675fc86132a1d7f2184ccd6942907d07d5a12210000024e1a2c20fab4a4800004f8e30a718b083ead394e88000051300000508b0862841e86804610c5082332680c6431420ec21a0116462841d8434063318a10622cd008af0431420c459a0319d457c107d5a7254a2fc21e868045928a3f7a7c6d018d153e1da322541e554f8769c9428e554f8da0115b28a39553e3680c66b8c00119828984f12835c60008bc17946740001422423731519d0000532000014cccb799b23db786027931de1819b1daa6a4c83b5d5404f582eaa066b5dad4866b5db53866e23a39488000013a399a3b5241cb98382794b4e1c331254c7c70cc8d29a0e09534a683826bee3b4b20b7ec3825000005129fdfb0e199fdf31c38a63bb67c70ca1bfbb67c714c880a8351b42000044f021031a8da2000044d02e0cf96b4800004d438c40caf9684a0000133080000512000014222ecaf968cc21d9472e45b3990caf94863291000221811c7657ca4329b21a57c2d09940000144b5b2be16854e6d7c57cb4a6b286d85a1529d19b650db2d2991411db42496eb0476d19430d608eda53386811d2d0a9800011782703c4000048a0f0a1033c5220000090c1000013a20000266126e79a9b18cad9e0269995b3c7e665cad9e3f5316c90a04a76c90a0cd86581b49edbb4e83197ec5bb4e832980000908583b5874800004c8a16ed10897a76ed10999e5b3c3b09950b6787613302c43089218b85f11b841022f335c2f88dc2083187613a8b6322b3c27516ca4a0e39e13a8b672a38e784ea2d9ccda9b684fadb56c245459db6ad8c9640c73b6d5b294000014495e39db6ad9cc3af1cf3e688e631cedb55c33976e31db2ab8c046459416dab6524e59416dab6729e15282db56ce63a0158b8b6823c0000081b01c2ca5cb19090b024024304000d3cc008c0df1652e5948a1160001362c0823b6f8b2972ce4a11600013220000264400004f8a16024027c5dedfca5175808a84d80004f28a729edfca5175818f094f6fe528bac14794b1b7f2945d60a362160240279e7dfca517580891f9c7dfca5175818a8e71f7f2945d606321604804842839f94a2eb01124000025c58680839f94a2eb03152b5c0c0014a00004a880000508d0020e7e528bac0c6c01073f2841aeb05146608000ecd00cd0fc208262a9cdf841084530408da1073157f4bf9c20e62aff98c062668629319bc335000012a2858900781014699770c04c65df51a19d7018002b642c4803fd0265dcd1a99a52ee79eeaa61ebc70c04a9af1c30131fea2106d92ffa4000027c5ae0c0013e371247e25088c0002b6000044c280003ab4024344b8923f33110cd7018002b40007558044b88614fd4c2230000ad800011e20003aa402825c7d16fd4fc300011a2a5c43725bf73ae0300056c0003a940225c490ec2a65c57317617351491f8920001d3e0118ac5247e6539042e62bfa9ae056a255a118000023507023912a322000024216b830004f38610472254a49b30c00134bfaf0823912a72a4f00009516cc30004ebdd70827225404670823b56d5392446e8413956ea022a542c024029699b04d26c4a6c1ae09a4d89ca3443b85a4c880463045c4000048428581201210dc90b00900a6717915231bf26c2c090093100000a518059e404c8318ab59538c2a1308c2bf894c6630afe66a9c5110938a48b1d39aae63a70266e63ff38330222ad264fd1150945eff445466c17fb42a1b82ff68800009316b86000931c17fb49ae06000a250e617f04b680c0014a8ebe617f0ccf30a6b119437730a6b129912717f04888efce2fe292475477e717f1cadd53fce2fc008d86d9682462f5276830e08859372f5276830e288800072480465374dcbd49da0c392247874ba5cba97d03070b154874ba5cba97d03070b185452e972ea5f40c1c34670a28a5d2e5d4be8183878dc402de0404000007ef0178288000021f817406ac2000045e0b5c60008bc1000087a04000116c0ac4435c60008b419052c800004f200008ac16b830004dc2a3e22a696b8c0011483000009a8493f1362705ae0c001330d09f98b610544a4d7060009f147d45a800071580508799df1104d867ad9a2199f677c95599b08af92ab53f00c00056c000388c02677cbd0998b3922b7a15330d7180022a148ca4000026454a691b53cc539a23098cf293c633f67949c142a64b51b4923a12d8c254b193000052d3425b184d8784b631971ca1dc0d2180c6681612962f05950b88a800004ec2000380c0298f29f89b390c867ac28132f3c708accfc0300015b000009a84ce78422634e48290999000004c4243cb33d6a95f018000a5000013e2000014cd0b33d6c86b0ef425fac3bd19925331b42254b29e000052d26636844c07cc6d099698f98da153473129269262d529eca48c42652c662128ecb1988ccd7180023c78000080c1337fe84d898002344766ffd136260008b1a3fe35f99249d8c7fc6bf5294f00002965a78c7fc6bf730f46387d8d7ee55218e3d869f02329339fe24222b2673fd48a37a1e96a5f6022597a1e96a5f6022a1000051349d0000513199d0f4b52fb031a57b99d0f4bd5efb051909fa1e96a5f6062a518187e87a5a97d828ccfd0f4bd5efb05164487e87a5eaf7d838cb80abfd411600000415037fa84e0bfa887a4bfe951a4bfea111800056c0001034080001210a05c48fc4f170e04fccc00039780a402e247ffb3cb4042e8e53ffe9e560217121d87fa607f27e2537063f93f338b0c7f27ea68470000951a14000072301d068c508e0001262000049880001230b5c300048c200039080800012b088e294258000488c840009085270f8c701284f0000966620004b8ca7800014b2b29f18e0669880012a32a7c6282065ae180024c5c273e31410530000e2e02028a23c8214d290429a9902140994b28800070d0100002590fc62df9923c35b7e316fdcb549adbf18b1cd445de3b08914238000498c24778ec26490000091171de3b09952c2380004b2c94778ec2a64b841bc76152a4841bc7615339491d84c89ae39491d85494e472923b0a94cd472923b0b9c2b062921d0811867284dae73b4573e670491cf99c12f7b9f3386698ca08e3284390f1b452d0d18249000073e04868b43460952b5c0c0014a00039d02000014cd05a1a304c00039b0282d0cb96197bdda1972c5335c0c00144a0000e5c08b43024265b406000a595eed0c090a985a1b13d0a96015a1b13d0b9bc18f16d021d04d36120a8269b090a80000f90b50269b09100001262d70c0012620001ee14e8134d8c948400091149e8dd0269b294c400096653c0000a593e71ba04d36734840009274679a04d3672fa619ed02d360232982de2d8c894205bc5b292977e102de2d9ca3abe101dc5b011b55f080ede16c0c639bf080ede16c1465811e60a61580c5436c314800004d8b5c180026c6b7866a0001c5051a25dc30134bbee2c3345cbbc22133f25df31c70a6a2e19a58d1596180940000144856b2c30335acb44c4a615970884caeab59708854c000384230fd447a1c7fa445bf3b8747a3f1c9fa51fc142844600015b238a97e770e8f47e393f4a3f8386294bf3b87421f8e4fd28fe0a1d4a5f9dc3a3d1f8c47fd28fe1219c6fcea21d1e8fc727e947f070b55afcea21d1e8fc727e947f090c859200e0a80200069d20042a001808b402dc0113020000f2b0080007da8050b1200f2b00cc11f01440226100002274050b048044e808000233c06628cb00004e4320d00001b030067010f28cb00004dc2000026e10000135820006c040142c04804d60800009ca04f46460000ad80003eac0285802402a448e04a859d3000015b4de94d90b0048056cb369a502663050b2401c0100482ca694199d3000015b216090088f010a4d7b3e018000ad0000f1700d05bd8ac4c69800026457ad7cd95999d3000015b000009e52519987632c000134d2b6b84227a91c80013ae9c720004ecd5e90899410b01201350b5229480000a6c10000f9500a16012014b30548a903d6bd520000296885924023e817e8de9589afbe95895defdf4accc9051d875f018000a57bc438844c830642250b10624d8cd196000099c1380000d6b803b03c2a5193000051280001f0201a0e15468c00014b44000f7f00cfaf30ec921b0ea9000014a8dc8310899113062112a44c18844c4000023081a0ea9000014cd0800117c0a3f130b84931b4200045b0387831b5da2bf6bfad04c919e00009d12237faa963260000a58cf00004d8800005334bfd68cf00004c8df6ffa8cb00004f2e9cb20004f353fb36bb5ff5fb5fd6bf3300007ae8070c761d29a0007ad804fc30469cc2a534000f5900d1c30469cc2a65852296468fed204a00000a26e23fb4833dc4746ba429a8f2af48328e23cabd214d88f2af49fb990b01201390c833e98449464c000144a308e7d3089464c00014a000014a000014228580480508d1f78b6216012014cf13bcd42c0240289000013108000e9d00cb1493780985809009f142a49bc3f66442c4803d980800009d121e00ed354af80c00052a162401ec40400004d8800005334003b4d90b1200f5e0201ac0812ce8358106642c4803d580806d0fc96741b43f6610054a480001e940400004f8a164803a2c02c3cd1156a95f018000a50000f4602000027450b2401d120100000a11a1a22ad80003d080800009b12fb12a129f6b7d89519b18efb12a53000079b0142c900740804a21fd44b2d6887f5333e06000279c257fe93e660002697d5c2bf897ccc0004ed2ae15fc4c532bf892058995fcca7e7297e269824116d0bc0000d3380317045b45c000012d08001a6500587e811632480000274487d7c3f408b2952be0300014a000026c40000299a2be1fa04594c00002646be1b318116728ef7c791808b011a3e1cab81167288bc96e5a6690522900007808050bd526a88001ffc06514b70d20cc87d1c42254a895fa3884cc1d7c7109972baf8e21532365130f86ca400002645f0300013232e8db5fbc0632ba1b09a0657473099ca984b9854d0a8db491472a3612a51ca8d84c85824022d05a083deb42661ef5a2d06727d1fe8c9000009d8787949f47fa52a5100000a086000345e00a20e5949f47fa7346200068b4018ca293d0f0b6023094527a1f12c0469942c012015b228a4f43e24820c605149e879c95818ca293d0f392bf851934a387fa32fe39470ff4a6000045428589007820516252616c7fa7285824022610000ff82858048052a0a25242d8fe80460000fe82f25242d8f88b022bcb3ca6d5b9b30b0870871494658000269d18b0870871cbe386284308380233161943864ab22c328714bfc591470714c000682c0143c2e0e28e8e2966671cd508000289a4e8000289000340600ca5cc7013e25cd92e54a6529a380942c90070280465994d1c0cc20b0a8a32c00013ce000012e234b0e946780002693d6e91089467800027695ba4422674fe42249ceda7f21329cf6d3f90a9f072434a6580408cf19e1d10ccce11249011e6670997c06000295e6d8f333854c238c7b3854acb430c3c39610234249cc24087092730905a81010c49399484b0640c800003b080b06200002490540000095c1000024b810001d7c0465800004aa0f0738a94d800015b50200028967579cd922041b5ce026844c00028940000247811f74b50a1800052d10003f9027d4faa413284dd2097584dd21987175d510003f1027d4e235131000004860f04a94a6200027966ae2ad4c40004d36d570a84c9cc15c2a332a655a4ca5899509529626542607fae94d0003df027aa87f5129a0007ba069550fea2618ca238ca58cc258daa26da924609e60924619b064918251b10c9230cdc0fea284580004f383fa9426c0002699a00079204f75bfea13600013b34000f1c0d2eb7fd97a29f89292cfd14fccaa4f9fa29fa9a11c00024c58057fe8a12c000244648001fd04f3115fc4942580004b324000fd8333c457f32844600015b0973c457f53d4b9fb995fdcd5e57f1227c6af2bf992529abcafea54a594d5e57f730d6a2a0576bd2c9880009b165a5715895133100013235d695c566799834ae2b534c40004d34da5715996ba8064273695c56a6c2cbd5624800004d2c78b2f55994e00004eba578b2f55a9b3597aacc91ca4d65eab52a0a4d65eab5332bd284ec1def42458630ef7a3251eac61def4a5475630ef7a5308c3bc8ab5250a8c61de455b94cd9447f1bc2425161c72cd88fe378484a2c48cf02f810f0400010e8285848043a0bc29043c4000049c28581201270bc9281063ea2a961130000a31844c00029c5913f536470d89a844c000295ce1b102661a724094b531bf39214c89bc29ae9bc28133ebfdac73eafc133d251182169293000002621415a5ab112514a41349618d486658496548a79657d486645144ca84a5ccc5132a33f737438c99539885745b491451d1612ae628e8b19e63fa74594c1312584932546f8c34f695828a2ed51be30d3da560e331d3c424121fe3a788c8420c90fe3a7894888000025c6470fe3a789c9000009e4000d0d00ad0c305f1e71008a698000d0b00ae8c305f1e71018c4f4629f1e75d818c86087b1e710089226c6087b1e71018a2a2d941ec79c40634847dc74f139111823dc79c402240003932191823dc79c40628afe4a1ee3ce20319f805c8ea023e0000073d018251f4080003ce80ea0310947d040001e6c06600000866056a48389080001188234fea483991000022f04a051bfa920ea480007330120c71bfa920ee529b00002b64a4000e62030e10c37ea481c11ef0861bf5240e18f68430dfa92070c694f000028c58000084a04c00c37ea78c9c114980000142309d186fd4f19386329e00005323b3e8c37ea78c9c51a2645630dfa9e32714653c0000a585ee5237ea78c9c5191e063eff53c64e18b9e180014ae34c63b658d9cc231db756b672b090c7df46b602324e4719636fe94a7800014b2b8c719636ff9a5631db2c6dff28bce31e71b7fcc3d1961f4c2a4b5f1961f4c2e5029e1960f482046a529e1960f482f8c7b94b186a953d20be718000200811806150800070501a03f61d14a000703013d97f2112528001c0406e72fe426523a4b9cbf90a9e7830002b64b9ae6fe42e7995374ef1e02046644228988cd09a48f31e70812e78600052b93f1e7083328f35d6b65282f8d367a6b602336ac78409250d63c20ca78961ac784298a0963dc6b60233a217fa143c43f922c109e21fd928d8408e7ffd2a58408e7ffd3600471d87fa487250238ec3ff2a49408e3b0ffcc43c07b16ec3ff24e78c0009e5c5203b0be85f08a0000134839203b0be85f18db392037185fdf18c07ae97d0be11281480f5d2e2b0be51522407ae971585f28cb46ca0b826ca1000023449258d84887076492c6ca4a4a3b24963672ee83028a3e52b0d808d485147ca56190418d29793e52b0d818cef09e223879c9cf180013cb9e30002745cb98a800004d2000026c4a7e66e39c32f04c6494a054a4b548a525b17a528c6a7ad52353d6c36058b4087370710904770710908f3b8388c884147cee0e2524c1a63e7707139509a40002b94c8c000e30bd8490d95c18804748490d95c1880c70bab1b2b831018c6000751612575e57062031a3121b2b8252c04504d2435c2b8252c1468c000ecbe47cda48389c9460007263c364d2431008be14f0c7090c402378087e04f79411c0b5bca122b9ded1185af9bc124942dc75f378654af80c000518ae431d7cde2991c75b2fde297c06000295c31d6cbf78e671d6cbe2d23946196cfca900232e475f20da2971c75f20da399882ac7c6f0c93e060002645edfac7c6f14a000013ca9dfac7c6f1cc96e7ac710e86cee13348a38143b92ab1c43a1b3b84cd228e070cac736b4ee13348a386892d7ac736b4ee13348a3878a93d639b5a77099a451c3c61a1b3b84cd7a51c2c427c3686cee1335e9470d114306d0d9dc266bd28e1e2484c306d0d9dc266bd28e010bb630c1b43677099af4a380c3030c1b4367709f9de9470185f6461837acee13f3bd28e030c3008c400e02e405e0348044c080003f7020001eb4050b1200fdc080007e70198290c809011058a1000022e1000046e0a1609008b84000111c0c422cd13e06000279c000046a080007a701a000071380506184b0249f03000134800009a4000119820001e940400004d88000e2500a16024026c45b8612c197ccc0004ecc8001188334000f4603486e184b066000045e080007a101c42c04804f2618639c3253200045a0cd0003cf80a3b70c31ce294c8001158334000f3a03476e18639c532160900891188611c0c6480003e3024bc308e065285824022982b5e18470339b5c208e033e11a208f66b42505087d3412200002461602b0fa6864900003c6808000e0d0080000991788d587d3452a57c060002940003c5808000e0b00800009e6806535b0000789010000134885b9a09508001150d10003c380ca298fddcd14d1d875e94ada42ac4a68ed215667bf8088e51c855a98372ad116e55a4caf9baa12aeaf9baa33dd405e3305f3754a692ca10f4b28b23b8b0493e0300014ce0000eda026347716194fa0c0005132ebc68ee2c53d15e347716399c68b66cb14bb86345b3658e642c12011b0d847a5080001190a162401eb068507a5121609008b840003d2080001262a4f4a400008a850b1200f3820000488a02f3d6a16090089840003ca0ca685e048052800012c8bf79e84c858240222199a3af5242d4803c20cd9508ab1307bff445effd2478bcf7f12a57c0600029682f3dfc4c270ef7f32971820a31899be0c652279249cca4205da724a6601114754bb4e494cc062446baa5da724a66051508000299a4e8000299895754bb4e494cc0e34e15754bb4e494bc30918263852da644cf86016312a352ed392533038b72a352ed392533048d88130218c10c0a984a0000088419880000918680001cbc05e678a5800004842000026c400072d011373cd400002644656cf013012b66a536534d0003ce0a7b73a704a939000244668001e505f76e74e198cb03694336580c25b76cb018cd0d2ca2c252da4800038c8098c90b04a8100014b0ebc648586671da6cb0cb0c769b2c5347a5083d28b1e029eb4800004d24eaf5a3121880c50838eaf622431018c2bd68c485a181893e9d5eb46242d0c1454a757ad1890b43051a604d02ae0a8000082c1b8400008b12bc5137175e694e580008e766bde04a1600900ad94b9af78336a5cd76454a65044ce5080001130a160900898649ced130870929c124000026450b01201322df8494e1942c12011a285809009e645895f8494e298b10000134a0cafc24912a730657e12539ff33849326864981f8493268a5d65f8493268e687f3b4243a5f9c1226ed2fce192608dda5f9c52db31bb4bf38e6b84a09170942b3f0b44613d082491ae1049b94af346071535c20937295e68c0e364000038702838100007dc10001c28142c4803ee09c15842e13e180008c85f978a2200001170aa35e69000009e5f0c0004542b0c7781285802402b639e18ef066786304b4a6211637cf024a327c3c0004f3193e085f89009e67a58df3c194000026942c04804d2b3cb1be7853419658df3c39ac63ae78324e58c75cf0a50b1200fd0b03b2c63ae78733f61285459f85a2000024c6be7a104922b4af9e8432a4b00009640000295a995f3d08a6d29e79e84528f4ca79e7a11cc8b0db082450d1c36c219244496386d8452a542c0240296892c70db08a672c70da99a3947d94304d4da008d01940800075122c60c2411e1e6395fab408850f31cafd5a04443830f31cafd5a0c4a1430f31cafd5a14528a18798e57ead0e3160420226020001c48142c9007120400073e06604b03e609cfc000824175c2e0000207066200002545cfc000814193c5242c0240289429679a9edca780984b18ac4a335000056c2728b9efc000ada1979631599ba8af2c62b5308226f28a1173fc000971845cf42fc90097195c7bda4800004a8a1604804a8c9635e0952000029654c0000a5845cff00024c61173d0bf24024c670946bc1340638d7865252ca0c71812d73186084618083408cb941187f020d02342fbda25c2cbde09242c90070416094b2f78654e52cbde29a45282448a50a362944441a8ad29c00009e633c00013cc863fc19c51ca1600900ad89c10df04e28023c10df076bc8b0a34061fc19c51c9211383042f82714011466f835d7c0014b19be0d75f0005331c70c10be09c500c64508210be09c500c51608210be09c50146a30421ec138a018a35218210f609c50146708cca023c665028cca093328479b368935fcd984965cdfcd98ca32e6fe6cca695374331bb808c3b982ee6cca54b982ee6cca642c9007541a82232808f119409b5194148406946121460001170b73a0d28c645180004542449dd069465251800044c307ca3e000279afcee834a33942c012015b14be7742903008c0a5f3be9172c08d293ba0be4a33924811dd0fd20c022a2000052d27800014b292c72bb0da39a433bb0da295383f800114d2cf0ceec368e628c308ee84d002340234d0a3e09a048a83c7c134092c8c9f0f00013633a49f04d06552327c3e000289000013232724f826853019493e09a1cd7745f04d0a53e75d1f84216011a2e38268324384971c13429463925ce148180461cb4a021c0dfb4240806fda1209d6f0dfb4642b7de1bf6948b05f786fda52531000134bf737de1bf69ca620002769b9bef0dfb4e677b2a86fda724aa31ecd47f680454a31ecd47f680461a800d2aae2402540c72e955772023700818e5d2aaee4080003cd403e8000068bc016601043d0ceb4ab70c41000079980400021d81000345a00a1612010ec08000418809a87a19d6956e2884414108087fa87a19d6956e38880000965cf300024305cf300024f8173d0b3240243047278a4000049200004820800012740a16048048209a59e6a55cf300025e173cc00093605cf42cc9009786672679b6821604804b42f7944e7980012b0b9e85992012b0bbfbda508980005128c0822cafaf04a53845cffc000a594dcfcc000a594dcfcc000a1194dcf42f324028465373f300029c69a57d7826c42c0240299b086faf0ca94dcfcc000a31a5ae10df5e299483086faf1cd29b9f980014caf4a2b2bc32a5373f3000289d6ca2b2bc532d1dd1595e3990b00900a252ca6a2bc32cd5ca6a2bc530cca5828af14bd7652c14578e6d073cc0009741449a51000012b0b069ad20000252173cc0009641a1c2186825088c0002b6c429e10c343329e11dd9a29990001230aecf08eef754e653c21808b299e10cdc92ce693d0b32402545089d86d2a68653200024c65373d0bcc900a665373d0bcc900a596b61b4a9a298423ca54d14b6611e52a68e6909af953452896c26be54d1cca0d0cd68a8458509a092c00001363698509a1951200004b8c8584804260b04b4c284d14c59492d504d3e04655a4d4d09a2952d26a684d14d4f4509a19256a4f450ea5dca9a93d143a977302d534122098b54d0c9231d298b54d14a5373d0bcc900a564ce94c5aa68e66d9a98b54d1cb136db3175680233925110861525a4f935d38002797c9ae42e74804f33d28a12094000026942c04804d275ca284867e4d74e0009d7c9ae42e74804ed1659450914cbd29f2412443ae53e4865480000a66afd729f24532161201022c0fd62be7c91cc5fd628db7d27c18d459653e48a50b090085589459653e48e60000f720370106505303283285a000008c41a5c206122000025615a84b840c6480000948584dc25c206529d3000015b00000508a14bbcdb28368099e65c47a27a0fe00044a0b54ae8396f54c422d31b6a99ae6986c2645cc72c36334d9472c365350510d84a75cc144363387ac1b40cc848a2a11470448124000026c72ce38224194c8c659c7044853112ce3822cf5cc671c7e490a50d79c71f92439a0e0fe483251938e0fe48529b9e71c1fc90e630c000f0a02f860007850182000785016c30003c280e55b86f19090b090080a04500a1c3a09950e1d0bc2a1c3a221c1950e1d2000013cc65800026a166d4430894d300000998567d443099a53d290c266a8886112563444309948432214f1a221854ca79495a6ca61600900ad94f292f4594c279496624b39e2924c257f02342380004b341b5b241921d8c1b5b242953460dad9214d60cb89800002521b9000009915e45488c6fc9b876f90138167901310b0a45242c04804f282f549a800004d22bf6902775fb49f999070a3e90e06840e2518cfb1e103a9aa51443a9452b5529aa5552813216b5051022996bd0800011783a14cb5e88000095870026992b324cc8826992b52a4f00009387768826992b7311c2c826af535a92000013cb9e3000274569d04d5ea6b729a600001362677fd1519a17c537546631992a1245f8cc9519773bf1992a53124cd5092597c933546548f9266a8ccc10228a5000088847248134a500008f1979204094f32de4810672de4b724533bd655a269ab2a124e11a6aca8cb6b31a6aca94d428a10e85145678534846785025382719e14199c679ba4530b00882898448100007890142c4803c480c07b144c2a4121609008da04000dee036804790ec51210221140a80fabb8f21d8a242144400004860be0c00048608000124c0d19771e43b144843894a78000144a10608430cbb8f21d8a24224529e000052800005280000532858048053200001410d10c32ee3c8762890891910b00900a251932b71c86c284881628d632656e390d85091034694f0000299c610e546c252a6000051323363951b19a0b23951b299f6d6551b1952dacaa3633216012014ce21d28584a466c74a16330b1200fac080000528c02c8e942ca64039b092c659531cd84965301cd8497fa97464736125fee6b8843c24f26000004f8800009e85f515000009d142c0120154a34bd4de58530130b048047a0cc32e60409952e604fcccd1d1354100013b1b3c6880998f14b19328f35000005132d9478135a2de02684b63c09507692d8f067b498f73c29887b4a53800013cca876d6a9c00009a6da3968262ce28e5a19986f97bda2927086f97bda394e69043faee680118870421fd7734018d429f344cb78af8124c596f15f0654232214b2de2be14d332965bc50c6ce683965bc54c2ce7e0003ca0bd0b9200f282e8514f15e0842c0c64459499457c2952a16012014b4b29328af8532c1ab9328af872a035726515f0e61ad6a127ad7a28cb00004d8b0200001ee17987d2b125196000099100001322000027c5f0300013e20001ea130c3e9599519180002b664000274670001e618cf00004f294b2c30fa56a634c000134c72e6c30fa56e63a53d187d2b7300007d13083d9599210c20f656a53c0a107b2b5321430b6566480003d2698616cad4a90001f599da6185b2b7349a50200036f02780669415c0f83ee6824268000011a83231f73432250b0000081205832000013309000002721000080e04671519180002b640000137084b9cd9a65fe70264304cbea904d8fb4455a80000289bda21509da6a21519a0e885425322331d10a8cc00010a823194803636bad6191826607f52459ceffaeb9ce3f131e56bf129d18cf95afccc15ffa48d90afe25933642bf99800021e1581e28990fccf02480002161129f99e0ca25394fccf0a69fca1327f28a880a6fc124000026c710a30537e194c8c0000144a6e30537e2994dc60a6a4a9ccc11829b31652cc618ff1966160a330473862fe29228c73862fe396d688c70cbf00230ed6a096b50a8508bd6a2847000093184700009186133b5e920000122200004842e59c56254b08e00012cc2380004b8b8e59c56661b961145665492c228accd0cdb5e899a6cac4928cd3656650638cd3656a65e55af44d32a56249469952b328e34ca95a99daa012783b7405ec037415a24091010804205f7415aa41000040f0285848040f02000103e02817dd056a90881811017dd056a91000012cc2380004820c2285e120120827b1817dd056b920000249000025e142c0900978614301ff423408a5611c00025a18450bc24025a19c48301ff423408d6085812012b0c040bee82b5c8a11c00025218450bc240252181040ffa11a044908a1d0a08207fd08d06294e11f0000a594e1173ff00029653847c00029994e11f0000a31a594b0e04d250490e0ca53847c00029653847c0002997c9e50490e14c9254791c197f3ca8f2c96b9b24ace23832a1e79593e11c39fd4959784700119625447c470a50539511f11c39ac11588a20000252188d89a4000049c3c4863c409498c214f0c78833cf0600055317386ec7885329e18c15e298cf0c718d14e78630509a39a78639458a647a8633e1065cf0c000a5738618cf842994319ea8b14a1430c67aa2c732161201010c462c90c520000134a1612010a21ac335e27a860266e8509a4f78610253ccbbc30833977855162991011b28204044c2000047e0c4131000023d06c0e4938000476090c3aed154ae78600052ce00011c82000014c80000508d2ed16a1f69a9985c2d1ed01349e000051e0d43e535651f74d4f3a9ee809ea7a21619922071dd012a58c980002968071dd01301c7643032df1c764305311c49ff528cb00004f319600009d18cf2ffa800004d2000026c5cfc8fc4f278d5013352ffa519600009a5ccf527e2509c780004ed21ea4fc4c0fbfe9360e7cfc4a7639f3f3310228a500008d13c247020494a0001163927247020ca799672470214e59c91da96398fe72474c5aa5479c91d316a9bac7961213bac79612266ab1e58c924d9aac7963294f000029650b1aac7965336025ab1e594b34096ac7967321612010382702c1382261000022a142c1201150cc544a5314a32c00013631b4c54000026464da66c8e85814c04cadf053033030e0a60668a549a478a549aa552a4da0714242c240214487144e70439a4e0873500004328e0a810e04d40a38c335021c7ecde015282663d654242441eb2a122308587aca8c9250b8587aca8ca9653c0000a315d2c587aca94c8c18d3020ca54c0000a6630a700009b1758e34c083330632c38214b9418cb0e087338c1440832b73c60a204299e6f8204939c39be0832a48737c10663fa82741dff4283bfe888785873f124e78c0009e5c5f2c39f994000026913be5873f5314ef965ef7ee60b765bf32501f2dd96fd4a8df2dd96fd4d040236492c24080003df80a162401efc0583eb24965208703d0109d07d6492ce4200004450285824022281000047b028fbe87aca560622c7c0c0004cc260b02264fbe87aca560a2400002698c9f0f0001310c65800026218cb00004d20c6485e09009a413d6b27df43d652b0714ebe0600027c400004f88000099c142c04804ce0ce54c9f7d0f594ac1c67c0c0004e8d0502160240265062727df43d652b07128c9f0f000136319600009b18cb00004c60c6485e090098c1832727df43d652b0914f9980009914c7c70c993db43a25360163f3300013cc7044993db43a253601a31c37cc9eda1d129b00d18e59e64f6d0e894d8068c442a55e69000009e400004dc285809009b864b2de04a69a472cb7833393e1e0002761239418ef0a6622f14914b5e6a8200014b18f96bc09a2cf9e04ac84b3e783348d79a5431de04ac9e18ef066e1156a734800004e8e596d9c094d8be018000ada4b2db383389659479c29800004f32545b9c195051ca8b73853cc62a3bb82d002321609008b1904e29221609008910fd39aa572ff381311b73812a38db9c09ae046ca11c0886ca2000024507422f1b69000012182f80c000518b1c1b6f1b094fa0c000508d2000090414c7d66dbc6c67e8300014cd259b6f1b29a3a36de36534f26dbc6ca6480d25510b9200f940baa3696c844dff54a7800014b29e00005332884ffb396ffae6a8b1f898417fd45ee982275d4c508a5380002593c2cb4204a700004934a4b2d0833ed258f2819b4e289da7149828a70250b1200f240c312828a7066162401e38184a0a29cfd4d0250514e7fff3e85c90078605ca504901b5fb990b04804420840878b684e0883c5b44000049428581201250c1e2da48f80c00051344e0f16d4a7800014b29be1b00014b29e0000518ca8a07961324a780001422fbb879612a587b70f2c6673ee1e58ca2433ee1e594d2f0f2c253e2abc3cb1985a6bbc3cb29a161e584890b1200f38200008e462b051151927446b0511529522358288a94c60613342289119a1348892e70812916659738419cb2e689e14fc0007a85ca5973c41b4733951861065d239518715e731fd42749dff455b39f8924811db39f997c06000295e618ed9cfd4c476f36bf52b210cd65b45f0237b925848116022dc92c2417c0881f7b925948400008f41982461f7b9259c8800009441e241e02187b5c9580890000127824000009d100001370898430f6b92b03146460000ad800011b828000026a1054c2187b5c95828c600011a828a9849c8f6b92b0719530861ff772560e3098430caadc95828baad30861955b92b0718000090c16043187d822ce49000004c8898430f608b011502000295f2b442a131e932a129f3f49951980000948681fd491933bfea9693c00024a19dce3f1342671f894b389338fccf12795afd4d8b0affd276f857f12f96be15fccc2e57f124887172bf99521c5cafe661c022890c144081251f051020ca000087154be0a2042999240a2aca94d87142581c51361fd8e04922ce7f63832969e73fb1c29820859412316509418b288000091840002161a1e059480000908700002121000013622d85b50000099112b60b0997d3a2c6609c33ca69539635a611c534a808c433e657f524dd3867ccafee513698474c57e046671eb2a32276bce3d654a49e2bce3d654e568a8ae71d62a02318264045091af0268a123bc1024916658ef0419767e58ef042984b1de9da295e58ef4ed1cd7e0017800950c472b56321d0030e80094ac60e2c80242e4018168014254b188e5fac605a00400197a014254b188e5fac64360050b90064360059417558c1c790080019760100060560052a188e56ac60560052a188e56ac643200400190c801410841ed460c4a20242e4018148014254b188e5fac6052004001972014254b188e5fac642e0050b900642e0061a984441d28c111620484a96311cbf58c09c00a54311cad58c09c00ed010a00a4ae35308883a518223c41217200c094008003025002950c4728356420c02950c472835643580a4ccae35308883a51822021090952c62397eb1811801dc04a862395ab181180100008690100008408048432b8d4c2220e946088184485c80302100200004b502000c08400a54311ca0d5907f00a54311ca0d590ce025e10cae35308883a518220a12849400028947358f42c3e4029c58e05000a7173d8d42c3e4029c7842e4019068014a8623941ab21940400020fa01000641a00510014f086571a984441d28c11070a5184d2a188e5f06aca594e114a862397c1ab29653845cd63d0952c62397ffeb2946538458e4a862397d5ab294653845cf6350952c62397ffeb2946538452a188e5f06aca514254b188e5fac64160052a188e506ac83d804000218c052a188e56ac64160040000287810729e10cae35308883a51822121a53845cd63d0952c62397ffeb28c6538458e4a862397d5ab28c653845cf6350952c62397ffeb28c6538452a188e5f06aca314254b188e5fac64120052a188e506ac83c8040002184052a188e56ac6412004d0014f096eae35308883a51822121466a0000ad931cf6350b07c80572d7828002b963dcd42c1f2015cca708b9aca212a58c472fffd6508ca708b28950c472fab56508ca38a1c106f78eb092068a3024058639ec6a160f900aa5af05000552c7b9a8583e402a994e11735944254b188e5fffaca6653845944a862397d5ab29983794f096eae35308883a518221a194e11735944254b188e5fffaca2653845944a862397d5ab289e2f29e12dd5c6a6111074a304434329c22e6b1e84a96311cbfff594ae6b1e8587c80529ff94f096eae35308883a518221a1

private def blockRank (i : ℕ) : ℕ :=
  if 608 ≤ i ∧ i ≤ 1183 then 0 + (i-608) else
  0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let slot := blockRank i
  let first := (blockOffsets >>> (20*slot)) % 0x100000
  let next := (blockOffsets >>> (20*(slot+1))) % 0x100000
  ((blockSizes >>> (164*slot)) % 0x100000000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x2000100002000100100020004020008204040106a2000000000000040000800040040008081008002081010041a88000000000000000002000100100020006020008204040106a2000000000000000000000100010020009008002081010041a88000000000000100010000400040080004060008204040106a2000000000000400004000100010020001018002081010041a88000000000000000000000800000080004060008204040106a2000000004000000004000040040020001008042081010041a88000000000000000000000100100080004020108204040106a2000000000000000000000800010020001048042081010041a88000000000000000040004000100020004020008a04040106a2000000000000000000001000400020001008042281010041a88000000000000000000000001000280004020108a04040106a2000000000000000000000000400020001008002283010041a88000000000000000000000001000000004020008a0c040106a2000000000000000000000000040020001008002081014041a88000000000000000000004000000000004020408204050106a2000000000000400000002000400060001008102281014041a880000000000000000000040008002000400a0008204060106a2000000000000000000000000100010080008002081018041a88000000000000000000000000200100040080008204040906a2000000000000400000001000400040010020102081010241a88000000000000000000000001000100040080008204040906a2000000000000000000000000400000010020046081010241a88000000000000000000000000000200200080208204040906a2000000000000000000000000000020008008008081110041a88000000000000000000000000100020080020020204440106a2000000000000000000000000000020020008008081114041a88000000000000000000008000200020120004201004040116a2000000000000000020000000200108008001080401010045a88000000000000000000000000000400020044201004040116a20000000000000000000000000400040080010c0401010045a88000000000000000000000000000100020000201004040116a2000000000000000000000000080040008010080421010045a88000000000000000000000000000100000040201084040116a2000000000000000000000000000080080008008601210045a88000000000000000000008000000200200040021404840116a2

private def baseStarts : ℕ := 0xe45e43e3fe3ae37e35e31e2ee2be29e26e22e1ee1ce19e16e13e0ee09e07e03e01dfedfadf7df4df1defdecdeade8de4ddfdd9dd4dd1dcedcadc6dc0dbcdb8db4daeda9d9cd8fd82d73d6ed69d64d60d5cd57d53d4ed4ad47d43d3ed3bd37d33d2cd28d25d22d20d1ed1cd19d16d13d0fd0bd07d05d00cfbcf6cf0cecce6ce3cdfcdccd9cd6cd4cd1cceccacc6cc3cbdcbacb4cabca2c9ac95c8ec86c80c7ec78c72c6cc66c60c5bc54c47c3fc38c36c33c2fc2dc2bc28c25c23c1fc1bc16c12c0cc08c03bffbfbbf4beebe8be1bdcbd5bcfbc8bc2bbdbb7bb1ba9b9fb97b92b8db89b85b81b7eb79b77b76b73b6db68b5cb5ab55b50b4bb46b42b3eb38b38b33b2fb2ab26b24b21b19b0db03af8aefaedae9ae5adfadbad7ad2aceacaac5ac1abcab5aaeaa8aa3a9da98a95a90a8ca85a7fa7ba77a73a6ea6aa60a5fa5ba56a51a4ba47a42a3ea39a35a30a2ea29a20a1aa11a08a029fa9f59ee9e89e39de9d49c89be9b39a899d99398d98798497f97897396d96696195b95394994193993192992491e91d91790f9099058fe8f78f18e98e48de8d78d18cb8c48bc8b58b18ae8aa8a589f89989388e88988387f87c87886d86185785084683c83983783482f82a82582381e81981781280b8057ff7f97f37ed7e87e27db7d57cf7ca7c27ba7b27a579778977b76c75f75b75474f74974574474073a73572f72271970f7056fb6f26eb6e76e46e16dd6d86d46d16cc6c96c26bb6b56ae6a86a269c69769368b68567e67666d66465a65364e64864263b63863262d62461b60f6025f85ed5e25d55cf5cb5c65c35bd5b45ad5a65a159959258d58658157856f55f54e54d54553d53553152b52452051951150a5034fd4f64e94db4cf4c94c34bd4b74b14ab4a54a049a49448e48848447b47446b46545e45744f44643d42f4224154073f93ec3df3d13ca3c13b63af3a539b39839438f38c38838438037b37737136d36536035935334a34333c33733232a32431f31831130b3052ff2f82f22ec2e52dd2d72d12cc2c62be2ba2b52ad2a52a329d29729128c28628227e27927426f26b26526025a25024623c23222721e21621420c2051fd1f61ee1e81df1d81d11cb1c51c01bc1b51b21ab1a519f19a19318a18317a17216c16415d15815014813f13612d12411b11310d1040fb0f60e70d90ca0bb0af0a109c09408c08908508007807407006705d05205004b04504103b03903603102d02702001800d000

private def baseChanges : ℕ := 0xa594c8ae583fc9ae926358ae6558ae41ae685841b59251b551415141903f30b693563093563f30b51fb5581fb5581f92581fa5584d411fa5904d301fb5a3b5a3513fa392b59c65b39c92659c6558a37b65a3651fa3419c584158304130bcaa4d4cbcaa584d4caa9493584c45aa94934c45bcaa94aa9493bdaa9492b6a4904abca490664a3090594a3abc934a3f96934a3faa9282594a3f97594a3f30a9988481727064625857554945a9988481727064625857554945a3988584817270646257554945bda398848381727064625857554945aa92858483bcaa988482aa9585848285848256a9987b4ca798837b4c98825e4c93865e4c35a793834a83664a98834a3fa998834a3a664a3a968265459484493eb99c948463493eb99c8268b99c669c6865a35ea35ea351a38251a3823ab9a730bda76330b3a76830a19066305e30aea796944ab5a796944abc9694654ab5a39896684a9896684abcaa9890664a664a3faa664a3fa9584ca94c41a3804c804caa824ca9453fbda18045bcaa8245aa8245b5a984804a45804a45a38b8475622cb8a78b84757365622cb9a39284757362512caa9284757362302c8775624c2c9787757362452c9787757362453f2ca9877562452c8245b9a190826449a69082646349aa948264493fa9987b65644998837b65644997656451499787736c644c49a9a898878474706c4c493f3e34a884706c4c493e34a8976c49413e34ba94ba9430ba94801f94749474bd9473a8946c974d9768584dbb974d30bb97854d30a897714dbcaaa897734d97846c4dbaa99884459884834598804a45b6a99880744a45a49886804a45bc9884804a45a497874a453f30a9874a453fbd9c978775704997877570491faa8b8776757049aa87757470498775747049aa7675747049908374704a499787756462494540a79787757364624945408775736462494540c6b3a79684b3a7968471a7968471aa968463a696845e95845ebaa895854a854a45978745a78775714a458775714a45a7958676756462575540342b9685bda3968530bd96853530bda396593096594a3530aa927759aa926659bcaa92665930bda49c9658a196581fbcaa926658aa8b6558655865581fa795868276736651aa968276736864575655513487767368645755514c349887767368645755514c347673686457555141347668a9988245a998821fa99882663f1f9c9884829884821fbcaa98827faa90833594834a35aa9486843094848330a998844d30a9988476594530938076594a453076594a453f30bd9c978773a7978773453fa79787731f877573a99887737096847530bcaa9684756430978775644a3087754a308775453086775951978677595182665951aa90867768655651342393a3938376bda3938376a99283764db5a99883763f82764d3fa7938377588377583fa59386775993867759928677593f77599687746359aa8b82736866575640736866575640a69787736866564030988775736866564030a49083765836bca4908376584536837658361f988376584d361f988376583f36876c5a58368777585736b9a694847064572b2318b8a7948470686459572b2318a79484706459572b2318b9948470686458572b2318a7948470686457512b2318a79584706864574d2b2318a795847064574d2b2318a6968470584d96847056514d8470519787704a45aa988782737045a493847523a69384756623bd9787754d3f23bc87754d239787744d4523b7a7968576646236b7a796857664624d3630a796857664624536a5968576666462369485766463625e36a1968676646259369686625957a89686625857578368574d3023a9988468574d3f2386766858572364554b36a1968564554b3696806459554b36876458554b368276736455514b36978668554b86777668554ba977766855514b92826857362b92826857362ba9827776584136aa8482777658363084777658363530aa928636988636a98266369894846636948483777657a9847776574dbc84777657457776574a45aaa5989486bcaa9894864d98864a45a9846698664a45b5a2928f8176746763453fb5a9a2928581767467633f18bc928581767467633f3682767467633f2ba99882767467633f362b978582767467633f362b76673f95849584189584362b18aa8f857530a3918575188549aa918b8549a3918549308649a692817235a69281726849359c9281725535a69581723534a68f81723530a69587723527a3978772352b87726c352bb5a29185761fbcaa918576361faa8576362b1fa2978776511f978776511fa59486776664411fa69486776664411fa6947766645e411f91867759584d4a3f3d2c1f1913aa867759584d4a3f3d2c2b1f1913a997877367655a584d4a3d1f191397877367655a584d4a3d361f1913bcaa87737067655a584d4a3d1f1913877367655a584d4a3d301f1913a7958676b6a7958676753ea79586763ebba88676756886766c685796857757a59685775749968577572ba29685775718a9989687857776686557362b18a9857776686562573698857776706865625736baa8988f7f7776655736a8988f7f77767565573698977f77766557493681767565625736b2a98149a98118848118bda0817b989483817ba97f3a2b847f2b9894843e2b842b1896877667362b1897867665362b18a09787725536a5978772553e36a48775725536a99786775736868377755736837767573697867630bcaa978684777630a99786766530b2a09686725730bda0968672574930a59183817658553430a59181766658553430bd91817658554d3a3430a493848176554b938176554baa9881765527948476554027aa91867758554b76572b93847666572b9876573a2ba998847468665a572ba9857768665a574d2ba3917f726862594d4a353430bd917f72686562594d4a353430917f726862594d4a3534a991867f7262594d4a3534a7917f726862594d4a3534a8979686726862594d4a35342b97867268622b8672622b867764342b656434a89781706418bcaaa8978170643018aa928677642b18a9867764302b1876685a5940a28f7f76685a59408f7f76685a594076685a59408773685a5955408577675a40917f74675a594d4c3a8772675a594d4c3e3a7f70665a574c4b493f3d3a35312f1e138170665a57554c4b493f3d3a35312f1e1362b6a3938280726245a99385827262411fbcaa93858272624183726235a99382726230978583726241308476672ba3958476672b1f9584766741302b1f95847667412b1faa90857675672b857675672b1faa8b8576674a2baa938b8576676457554b4a492ba4928576676457554b4a493a302b97867667645756554b4a492bb8a692837434a69283746834a69283745634a69583743534a69083743430958774683a34a39787743f3487746c3f34b5a493857618aa9385764118aa9285763f18a4978776511887765118b8a59486776657553694867766575536a6948477665e575536aa928677653ea997867773653e978773675a572b978773675a57412bbcaa877371675a572b978774675a5741302ba492858474654b49403d3431181397837666584b49403d343118139786715e4c4b49403d34311813a7968475634b49403d3431301813aa847565634b49403d34313018138675635a4b49403d34313018138775634c4b49403d343130181377655a5549403a342c2b291e130c9584777667654c9786777667655a4c3bb6a8979686777667655a4c97867776675a4cbcaa9385777568654d4ca39185777568654d4c40a6968496847659baa9988468aa865aaa86765a9d9787679787673ba29787671395877267987776655a4c77655a4ca4938785765a4c3687765a4c368776655a574c36978768674c36a49793776867644c1387837668675a46977468675a59469d9774553e9774553e28a3977457553e3613a998746c553e977255403ea3977255403e1392777255403e139787816f673b97876f67573b978272673b2a97827267653b2aaa7e76684d28928176684d2a91827668644d1392827668644d4013987e6d68584d986d68584d2a9686745f4ca69686745f4ca9958674645f584ca9985f4c73645a594697876f655a594b4692735954463e342a5446bba493868272bcaa9382723b9d938372674c9383725f4ca99883724c3b9883724186837241b69787734ba48777734b988773704b85764b41bcaa8c867736aa86773b36a89585776736988377686458543a3634a592846d6659583a342a98846d6659584c3a342a9485766459584d3a342aa99881776859583b3a342a776859584b3b3a342a9184756659583a193a19baa998816f653e27a998816f653e27a89886816f653e279886816f653e27bc947c6f65403e277c6f65403e27a994846f6552403e2797876f653e2827a59787836f4d2897876f594d28a49387756f289387756f28876f4d28a5978772594d13877213a7959384754013958475403a139185766561317665615631aa8c856f686536aaa897856f6865362886756f68655236baa7978676686536139687766867653613766867493613a997867776644933a9978677644933746749403393847668664933289876684d493a3328a9988474665a493328a98577665a4d493328a69381736558544d19938173686558544d19a684736558544d401986766558544d3619766558573319b8a694867775614c2ba694867775615a4c2b8677614c2b9586776159584d4c463e3d3531271f8377686159584d4c3e3d3531271f988377686159584d4c3e3d3531271fa9978475664d4c3e3d35333128271f8476684d4c3e3d353331271f84756659584d483e3d363531271f918170622ba89181777068622baa9882817062362b70622b918677629886756862a9987f726434302b867764348f64342b8f7f72645a594c412b9486645a59413e3d2b2a8777675a59413e3d2b2a27773eaa92866434a9978664343097826564a998826764346764866536987f68653687656436776765645a368568675a59493aa97776685a59493aa397877774675a594d493faa98877773675a594d493f3a36

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (12*i)) % 0x1000
  let past := (baseStarts >>> (12*(i+1))) % 0x1000
  let center := (baseCenters >>> (202*(i/16))) % 0x400000000000000000000000000000000000000000000000000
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
  let labelWidth := (0x1249a6db6db92496dbb0 >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (restoreWord (finiteRowWord block (i%16)))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedAutomaticActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def active (i : ℕ) : Bool := decide ((9743 ≤ i ∧ i ≤ 18928))

private def kept (i : ℕ) : Bool := active i

private def rowOrder (i : ℕ) : ℕ := if kept i then (fields i).order else 0

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨rowOrder i,unpackEdges r.edgeMask (rowOrder i),r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 4 k E (witness i j)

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
private theorem diagram18928 {V : Type*} {G : SimpleGraph V} {a b : V} :
    (∃ xs, Placement G a b xs (db 18928).order (db 18928).edges) ↔ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have size : (db 18928).order = 13 := by decide +kernel
  have edges : (db 18928).edges = ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)) := by decide +kernel
  rw [size, edges]
  apply diagram_iff_marked_list
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private abbrev Good (i : ℕ) := (if active i then pairedRow db mask 4 21 i (rowActions i) else true) = true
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
private theorem page15 : Segment 15360 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page16 : Segment 16384 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page17 : Segment 17408 1024 :=
  by apply eightPages <;> apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page18 : Segment 18432 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page19 : Segment 18560 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page20 : Segment 18688 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page21 : Segment 18816 121 :=
  by decide +kernel

private theorem allRows {V : Type*} {G : SimpleGraph V} {a b : V}
    (i : Fin 18937) (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :
    guardedRowValid db guard 21 i = true := by
  by_cases live : active i = true
  · apply maskedRow_sound db mask witness encoded 4 21 i
    apply pairedRow_sound db mask witness 4 21 i (rowActions i) rfl (fun _ => rfl)
    have ok : Good i := by simpa using (append (append (append (append page0 page1) (append page2 (append page3 page4))) (append (append page5 (append page6 page7)) (append page8 (append page9 page10)))) (append (append (append page11 page12) (append page13 (append page14 page15))) (append (append page16 (append page17 page18)) (append page19 (append page20 page21))))) i
    simpa [Good, live] using ok
  · have dead : active i = false := by cases h : active i <;> simp_all
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (_connected : G.Connected)
    (distance : G.dist a b = 4) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (yes : (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply local_search_from_marked_row (total := 18937) (root := 18928) G
    distance cap floor ordinary atA atB near db witness (by decide)
  · exact diagram18928.mpr yes
  · exact allRows 

end Erdos64BoundedCycles.LocalDistance4Region1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near yes
  exact Erdos64BoundedCycles.LocalDistance4Region1.complete G conn distance cap floor ordinary atA atB near yes
