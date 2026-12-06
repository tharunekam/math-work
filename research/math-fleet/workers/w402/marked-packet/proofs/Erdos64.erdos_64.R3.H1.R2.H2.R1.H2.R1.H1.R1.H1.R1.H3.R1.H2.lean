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

namespace Erdos64BoundedCycles.LocalDistance4Region2

open SimpleGraph

private def blockSizes : ℕ := 0x2b282e2d43425e648c80b0ad5693a5ad0a4f5495960cedb01855e24ed19a0000a72b0b050140acf83227154925416175e2479000000000000e08229344812133a5921a524a4a1700001e26683f2f81189c29060f4261613130328890000168bd3bcf86f3cb88172b70ca406890074389000000001b237e22256546f126292a962c296261800003d1205664140a520e9bc3c4c85f448b8622d9000000004f3e448e6e4d4857a04b48a5a3ca202b800009798cc2372e8c5a6601d0ec602d15235cb0a90000da5b23f66412c19cda1521cb24911131c4e990000c51d8de25279fd24d34798cc2411c8fcbc4390000000000006ecf2af326a74f4eb0a99413aa5070000168a84430348b468b146a68aab18c290aa56900000000423aacf748463a4442393f44454849478000038a5858b04c43a71c16f2a8828420ad88f2c900000000808933de37919ff32e2f6f8022879d318399aa469cb4323f25cc808c8d33c350bc2e0a036a000000009c333058356b4f2f2d3427312f54635f800000dad620971590c6e6b178b8622e239a62ef490000830e9a04c4633cc26d2e9089672560b0542890000141c8ca412ba0056511a0a5496a72b15deb29000000002e7262812e383ba36c6e381e9b1e242a80000000050262b191f222a1b781982412836282e80000229ae46aba320c961c0b87c44252b0a0663d90000000000000000f556586a47375fb8a58edc2060000000000006ef9f3e8af7cc3932de3e873248e700000000121a491a25aba478512d304932964a31800000000a62832314c669d60241f1f2223391f2480000000000002e7a7aa4ecd1ffda98d274869129700000000000044a67a2c26921a5460fa526774b17000000000000b0c979a5ab9a9b5ffd973a9456aa7000000002f393a44452f459f8a423943402e333c800000000253a44899fd33a2e2d323a333b2328328000000007474505f626a7572414f3a22412733a2800000000fcc399bf56b77a4b4f502d2a52c8777680000000052722849545aad29294c2a1e8bbcd950800000000286f2964547b282e0e17631d3e27268480000000044a04c2942442a1f624d52261b22231a8000000004b4f532d272a1b2d2d3b1b944171663d80000000033693d3d33353233434138185220bc88800000000000087ca4a57515f933e70ac2a13a72f7000000003a40454b49175352c24a5251244749518000000000000349d3143cfe9a64ca129a50b54a17000000001a5613437973724e485f4887452d4e5080000000000004ed0c1a4488a9ca7c2e2f98f14b2700000000623e3d343d46480d1117141c7c804d2d800000000000039b77a64e911af87338a3949a36e700000000393c343a3f42335142373836b81015238000000003170282e28322a2e708435342832343d8000000004542203d435e66be97c28d4c462020588000000004a814b1a22261a2726541a421a202c9380000000040443f18163f1d45492124489c4c2822800000000000052653a536513a764ba1bf9f28dd4700000000302e343e3b3f201a6a914a32310b225e8000000007bb355682830232d2a1c2023304b56578000000005c61885d73454b3d3e74450d11173c568000000003b4522214a87264a6d502728381e212c8000000000000629962a5ab5bb63d1e25358a4fe3700000000000058cd92f34c264a6fc59b886a59b3700003084c241a192704ca0231245b020c168964290000000000008d210ce9c693a4268e5a3488114a7000000000000491a2a444a4d27506cfa74c554b57000000006060903f3c353f3c152b7d5053264b4b800000000000066dad3282a543360a56ae70f0dbe700000000000044e2b22527d125367d12942b9a397000000005c5b3e4d4d5657585a0f13120c4c4289800000000977222222337334036876c292828222780000000000006aa19b550cd82148bdee474f1e43700001ec4612cc1109c5a4d268d0281f1a1a92e349000000000000b76e55ae96ea601e4c720225f4c8700003c47c72361d90084723121c44271d0aca428900000000394b323c35122783982f52281b452a2d8000000000000526d1303f262555f8d7ac66653ad70000000047481f3e382a8b4f28236d212321221980000000000004c8caa037032a15c4cf9a5151124700000000403d1711101d438727532f2328342123800000000000050c9895508d7b366fe238c16f64270000419f4d0753e1f8fa16131996e304e20d2d929835e6240531e42e3d0f647c540b4d013c540a4f6a000081cb91e2b2b8b056603a068a64810124404290000241f43c441c88834257e4dea42e3f8d4683b900002193112532b9685e170fd1482731489c4893900004f214c0942e964aa58400d9b2aa9940d6863900006396926ee8f955945641168745121a90ba459000000004078b1dd6e699643382f2ca66a344b5c80000000063343d3a2a2f68693c6c9794be685236800000000828bbe315d30403a68304a2f305e32408000000004545733f8b8b4b724c563c414a4b5022800001d945c98b7e4b55eb6329d4803e1fae124ee90000000078522e7256572d2e9981679c4d2d28208000000002354555f331e54b4fb513154884e5838800000000365074392225222933549970232a2229800000000522549539b7a32321b277229452e2e308000000006b51ad7e4f783090432c463528284820800000000646e7a71304a2d2d2f1b3e272d473590800000000b1272d302d1a414a2627272f3f46431f80000160b8acbf7258d16a830981549247288ba1b9000000000000396691f486a2933c9d21a831171a70000110b05621179e4be37198cc5a371e25f8b3790000d7398da2d3a9ec86a4241b094fd7ea5104c09000000002928261b2d2d3385bf424c7128261a2780000000038242967333b5fbb4a72673239232d2a80000000000002d6702d545502757416bd38bb759700000000764c69483544484d501b6ba7195746728000000009c4a4a222144438240241d2a1f28489a80000000000005aa942f1445e3c5324f1f4a96f4f7000000002622211a27241926243c21313c50883f80000000000005a8d127549d21f4ea4a268cd14287000017890523028a68e31562c6202a1301cc86489000000003e35824c33341a15191b3e3f4d34212b800001487c4628160bca835319b0fed46ad3546da900000000778329a6283d2a2f287a224a472593af80000000093422325181a272c171a2b1827755645800000000348f6a682313234a232a3c80215b2f2b80000128d8442c158a0a0d5849f06c3c318e4769b900000000282f272d2b1f23377632427ba033361f8000000000000b59b7a3466d3a22881127664cfa6700000000483b3840446dbf80dd649251991a222780000000000004b09cb3491a563546d621426a29b7000000003f3d3434396310125da04c2a4e2b362780000000024191b4f50282f5f7bdbe2a4f69b944980000000031a97b3160325e9d52513d9d802222398000000000000b32534299c65753d9a5a258ae96970000000000008d92925469e9b7369d62b26825c9700000000000064ad0ab58ff9c794c6b33628d9b4700000000527a48484852111533854c714a2a1f2680000000000009ad142f3b1e25356a4ca75ab5819700000000000052b192f717eb3a66e5b2762ddab070000652d1aebdaf231725a2f0e0be3a1e958e245900000000835c6963b343514e4f442b5c446269328000000003122213b3e234840568827351a233334800000000474e4c4e0b177f62d79027291b329e2d80000158a06019118a06434151bd6c806e5419c9f9000000002096691f27256d43602f22366b46401b80000000027245dc8b8d73237c54c5b7569392d3780000000000005e9f8c5c3d952d6ed4bb1cb9cd24700000000000051510a244a49c05450c1e628d1297000000000000185513c91fd223548d71b4e90e2070000140a8341b0f8a0561f179f103137bc69385a900000000b52275719b45869e2622291b282f9c6c800005f306043b24a44888c339a10029301584e359000000000000996532775425455f42ab36c764c970000000032574729172c4e517d83845d843c423f80000000000009ebcdad58c582864bcac14cb1c2c70000000000000000c73559929b6eeecb72ff9b6d600000000575e62555a5c6072215b1d3c3660a2e8800003d14058f219b466c32181d8d02d16b2525149000000009b9589f2f235333345475a454166226380000000000008c9cfa228cbbd5676fcb37d26b5c7000000003733972e353f3c0c100f0f60914f27358000000001474cf564d2c512d2c93923b18472f2980000222694b44641b44e7c1213d0849110906e3990000000024205f191c1826251e286982c878682880000000000008069b65487ce1a811ceb780696b37000000002548463e275321332d3c3842303540828000059b0a831dae2eee4b686a1d06cb52bb5344e9000000006e47234a232b1c49a47a253e27251b278000000003b2732427c3d4a4b7b8b6b461f1c33538000000004a1523546e2e2e341c6c8b512427241b8000000000000574563c429dbbd890e02286b851f700002d9ac8e6a0d88c8225108a462332f281e143900000000a0594b356b70976d6f194044271a2623800000000000083053c94b15b2950d0c1f489732c7000000000000508d8d55cd4acad4dd52e56a67bc70000000030282d3414182352914d5960a232302d8000000000000d6ce93a70d57387101c0f23b791a7000000002726234b222e141f1c1a25384587744c8000000000000466d65052c0ec7894d92f329d6ad70000180a05e5458a1638e750334f6754e2214a849000000000000537af3950b5fbc52cd8152ebefde70000000000003ec51ca5090a1840d51a342a24467000000006e557b5553424b4c5e8753544c520e20800002d1f18eb874d136eb4404ed807c412199833900000000724664557c759355287f5a224a606323800000000484056884c2a444d333879644343462380000000000007a691b2bab282e5b851ad545501a7000000002d564a373627383522355546629281da80000000000008fda16f953979d7eb16295aa8cdf7000000002919282f37312e312229a61a2439465e800000000000051c932996bcfa7566cfa258a0f5a700000f0a0541a138885a2a2c2a928cf69beaed8990000cb3615e906ab88e498229c4a4a3390a8462d90000150716f09118dca25016148592c48a5c5e28900000000844a3f3b9e7ccf68674b49416d4e31588000000002e31796f697d7da428646b2f1b28222a80000138ccb244208dc743b35d4e314fab622f7a5900005c378fa86514390e2a2e93d54453920c8a2e9000000004a232e3c7739404e686acbd4a667672d80000000037a6a9104049464636281423a5a7233a8000000000000c5fd2cf4a6d64654a1794306a8a4700001212622cfb2b9d4698d0734c4a85ea91a67a900000000856680a723282d1a90551f181a1c321e800000000292860846a53502d693b35292850212c8000000002a404f4c3549ada9151a1f22434d25618000000002d2f222d2d3d22327b8485616b60573880000000039433f2a34393e454446161520225eb180000168d05a412298d143f56ae5cac022d2cf24a9000000003365424939d39738595a5533333b1843800000000000081aa8ab6cf5ea8639182e6855028700000000428843514e4a24293333436a3e48440d800000000000071215efbf699b67799d448ab9a557000000000000a73dd43804e2ad831e145d9053a6700000000424c714a2a1f272828282f29c38d457a800000000364f45605619232a1b238622301f222580000158a8444b0b85c5a761f93118acb7100ca989000000009b8f93264d2d704d4b15256f5e2a1926800000000241a282532cdb5d89f38381b283841498000000002b842d2b141f1a2825141f1a2c542937800000000000068c0e1b5aba07988edebac4ca14970000000054505a50568b8b65535763642014233f80000282b8c2a94a418b2331aa14fe3332a24c65e90000000000004dd5519810d51a4e89371972e4a770000000055282e1a282d2a4d8d4c73f8778dd72e800000000000058b572e866d1d4a8d5da3515e2cd7000000008e4e2b232d2a204c2832313d1a52555a800000000603e3f3e9d15296b745f9933415457358000000002429333834213353745e7e473f3f3d88800000000000000008edbdb8eda9a6e8b72c166b6600000000000046b5795508d4b36efe03a807d836700000000183f987daa20294b332d2d2d3235161c80000140b86c351b0a0681f1f1f4cebc77b8a20a7900000000d08522682746498caf28363531222c2c800000000303a6a62626ba871434a1a29396b6c978000045a1f10651c0a8fc2f1910c5031320c05c349000000001d444756952e4841422d2d1b27282d348000000000e0d1d3742686a8fe95640313728316480000180b86a3d2499160bf168ee28222f980781590000000000002ee9f4458a542a369d42f2a6d3ad7000000002b21293e66857b9f4748484f4748525080000331d4e87f3c9accc74399e8501162c41e52d923d3a341657437bb21de40da33896c33c6f10845a0000281fc664f2a924602b1596e0247380848c1390701308c1c07c16090190a412124210849f51606a80c5c18c3a09c510a42b0dc5d0b4980fc40259c2a00007ef00aa71693aca42e508b054280d0ad06279000000002b6d76bd2b2d309b322f625a7540225e800001008122e19b3b0be58418a05627178a46a859000000006e4d485b894c49dd5de12e8cf3803339800001588d2ae0198c4462d159e1ba347590b0479900000000552b5125c8552d2f251f1c171f23282280000138593cfa8b75b1b40c3a81a2ef7c11d487690000318e8c8fd81e911c870d0d4c8785c9e0984a900000000000052814475ad99655e64d4e9e9d6957000000004e547e847d5350505e97586123a080f0800008ee9d9094161bc5ca3199dd102746a886f119238940f8eb1109e278f20b43d3759842dbd3fe35a000000008dbe1c7ec22b252f1a2c972d2a593c7280000278bc5a34138c45e543197c38b688a605841900001b9e05c35170c0b3087341874d0262319e619000000007258485377b1312f2c2c766b495c8530800002b8c0489fb338582eb5712118d12e91ca2529000000001475127c51222d2729ac71733f27a02680000148c0ac2c1887c5028181d280d4b3291442f900000000282d2dc65620272c2c3233152028282f800000000000038fd4495ac16b76a813ad64c9eac7000000007d4c52553c424c55520e121a470f11948000000009a691f253b293c269c222c2b556da4698000000000000487cfa246ecfa4307a7a650951fe70000000043291a27241f222914478d3c7d5f5d38800000000000078a5cba8914f41b2a33a1508979e70000000000004ea851af1910143e70c9a48699fa7000000006f924850383a44411b30327c91c8302280000000000000000866a68bd4827969b166a3a3260000000075414f3a22412733a2f1bd91b751b07180000000045464a26244abf716f486c2a424e50a38000000002e2e512f1481b5d04a1f69235d4c732280000000029181e6c23472d2c7d63ba65415c5d4280000000000003f8a6514a6d1233fa563c5eb5e1b7000000002933301b8535655931285c313028352780000000033434137185220bc88437249253a453f8000000000000267ce15854274e5e814ae6b65b7270000000052c24a5251234749571a2726141e3f53800000000262628251a282d292139813e6a9e949380000000059536a55945038595b334028282d2d0b80000000000002513151470581b4f314a8286d3a97000000000d1117141c7c804d2d1c6d6f2627242380000000000005f0e6714729346dca14a350b592e7000000005142373836b81015233170282f28322a8000000002e708435342832333d5b5836667595a3800000000be97c28d4c462020584a814b1a22261a8000000002726541a421a232d9467655f383861368000000004e4f282951a5552d2830222c2b1b141f800000000000042b14437f1a21b9c950a966c231f7000000001b6b924b333215215d7bb356692830238000000002d2a1c2023302150505b5ba63d4b443c80000000032333a440d11173c563b4522214a8726800000000000095b682750e4fa25ab0ea74a913b17000000000000789a7c9b0c97a8d0c5c386a6944670000000044316b2d323e232d2d30232f4365d46480000000095404026f9185345424291775445481a800000000000058a499b8668fa045296cd96a942f700000000232d2f1b28282d15292f5a598b38352f8000000003936152b8559592c51502f31552d301b80000000000005ce5b2f66d1fc136ccbad9e65213700000000000000007e95186a46a9bf4eb859a9346000000005b5c560f13120c4c3a34bd8280234a238000012c4210cb1089c5a4c260d02a2b1c9dcfc37900000000242e2e2e171d5582222c2f1a262c2a68800000000000060d4e34c377745951d4a352e5d1f700000983840110b9a4826f8c8d060351d108f26b90000000090282d4331582e33462d372f1c2e8c9e80000000000005f4939b8aa56a9368981f9312aaf700000000632f2c3319262c2c2f3053534bac6f44800000000000047b50a34288ca6465501b81950ae70000000014201b2955232527252022212c57a03f8000000000000d6f1dbf92e9dc095206101640c9a70000000000004ebcec889555b15e6532c58bd63e7080311bd403e53c55a04665e0329372dd3a44ca0a124461f09924ce389023098223782209c220e08ca000000008fe5dbe45871d897bb6d2a4b8fe3666d80000462e52b6c341a956ab1708c50565d3105233900002a3fea0b46fa391cb88da1e80d2a0516c31290000958a050273b274321f11094e4524c1484e26900000000920e2c7b2477809bdc452b26282b4127800000000257ebe714a623a6b4f382428295d32328000000000b225a74c64a4e6e491c4b69692e616b800000000671e2c51a2a2596a38613e3b383d3e49800000000000066c0aa250b28ad74896326054ca37000000005677723d293330232d2e351d2b705f868000000000000cfe18e462b9e9c50b56b02a64da370000168bc5c9f52add78a087325a6cd2ab4f9c60900000000503a6cbcbc71a04e434d5251520f130d8000000001621243c7b759b383e2f343e423f3333800003c9f8302a4215d72a9a748690cda11dd87fb90000498a584af2aa29890b541409d514188a657c9000062ab9467f4f298d673ffb24843f56b50bafa900005bd2d3af85e27d9e5fc678540a07c25a138892ad608455226c53268bd418931dcac17ce41e42da0000178f4ae79442e466626a180948232a04fb2a90000494a4d682308b0a22e1aa8c341b36128b8359000000008c4f5c5d461f5b44a528326f1b282835800006dbeccaf4658e8dacddfdb23cf4544f97ee790000806e252ab2a2f9ea7f37890f85a2a1351cb4900002ba61381f9115d8c52138884e2b1389c9655900004d09c4a2782154468b688b87be5651c5d6a1900007949d52f53a1ec92ee24e243a5b2c2189e2d900002a44dcb2a561e8d6ac629c588a01e89d342f90000000022782e4e34ee604e4f3023652d33bfa38000000000000e5b91adc28d6b261a1e3bec90a9b700000000478d646838543525874a39451e1741138000000001e9263215a4f1c82741a2f53a84f593b8000000003e3e45584ca5d57cbf7150c96227517180000320a0a109301b0d8ad4217104304a20c6827900000000702d252e2f162128a6832b4f992c346480000138b83a200f8e10b8f160d108be5b2adb63090000000082514e69394347e9484b0d2f635295b580000742bd382471139d5213ca8c4e27420a4c05d9000052960a8354f9d922b45eb1c590d3e0a8e222900000000291a43438c751b232d2b4c5054832e378000000002fda4f6138948ec0637e241a4747283e8000000006b1d926b5075295737551e5e33291a268000000006e486a4b7b6e908f2a414c4a384547288000000001b191b27272a1a52525083362f75d7d3800000000323982603e3947450c1a357369554c5880000000000009d9a9a77e9d2bb4eed79a37b16af700000000373a391c56504e9d3628323e3c163e6a80000000064b5b68e5433333b364a4f593335a2cb80000301ecab033589c502711988dc7127974521f90000250b4582a22a7526b62ca105c359d0e4a25190000000071763821232e7c963c333e402d323c178128911b0b417c6d4660113c810d8da104d30f440a00000000111b22284a512e30235db66236372e3380e52507c3b178671cc931dc80264501523015452a0e4390fc2f0e43b1844b0a029150378b0410d03ca058210903114ca0368332143f09c352148a81834a000000005f80c6762f7d3712245d2d232150182c80000178504e24402318f21ba4a70cc46037d86a7900005e991f30216268aa2e1a164c0591a194c464900005c3898ac91c14cfa3163268a4585a43a233c900003aaa9811b138b4a6d6633f536b148aa0b82d900000000366d1a272c2c30172a2c6a888c4b454f8000053194cfd8dc8409cb2591e17c9858b0a4099926c9a8292e381be1393b1f4d43382d0a8ac3182ba000000005e425c9ef88e27551a224a1a2b52284f800000000f2745a99513c28323128282d389be3bf80000842266c8469218dc38338e46c4d191a8ec279000000004a332b50272e126284461e1f1c141f1c80000000039424f894b5269103ab09eeab084829d800005da34e6b211088442c2a2855b912d2448e54900000000a4754b564a726653503f3f3d6a1d594a8000000000000ddb36a2892d6ac68696c44ec14357000025a854d061fa3cf034220d42a4132a44344a900000000000090693a52860d274a76d50b9879d9700000000333b2832376a19333f8b861f22223a2280000000000005a7106d6ea112c5a6d14c8e50c1f700002794c904a4ab5aa527ba6f7fe894123500b4900008a2084a5724ab57c8e5f1743422160bca8779000000006ad1df7c75756636adb4194249545144800000000351922aeb41b2e708a2e593029375135800002393500690d208b8d5c36d494904fa29886d900000000152c9f632a27282b422d3315191c2e6980000000000006abd9a3967d1a36ea179eb09d49f700001109c66261d2210a7d72d5ebfaf88b49a536900001b96c663c94274764554be96a3a1f0f920cf900000000265345603d73a2433833131f1a2b50278000025b2ceb196a5b5c0870d89d562c180dc8a77900003b1f08817543a44e342a23d3a876dac5ef1c90000d0a7521064d178dc685c10c9a460d12c644490000000062535226224a3b3e2348405688272a148000000002e393e5b454242451a15464ba1702e508000000000000a146753a43db4058a499e42ad7a57000006860825c52401c2724b2f0bc6c110d88e449000000000000fa8962a417227a8988d4e58b9ca27000000004c9b506b2d376b2861373b155f6244648000000000000a8a6a6246b57a052b9b9540be5387000000008d5157575b1d2f1b1f3b67656c722c2f8000000005e32443235145690582b2b2840264e2e8000000000000453509a4e909b097655ab529d7297000000006d8b683d4e4a4c386c302e342e353351800000000454245454b3a6aab44460b17313f5a228000000000000000095e8ab7a2ed275b5186a7c2460000000028566686352e323a32323f6c27322f4b80000000051296f6f8585454039283333334f6ebf800003dae4e4f9a7e6e0b1448be960741e33d148698e8570844e150ab2886c0cc38154330f04613c5fa000000003f632141a02f942b52282b1b2b52282b80000000000003b815b1549da1f449d5155763ab77000000004c6f5a4c4c6f414b4c570d404d6b837f80000000096c7344745411523517382a02e3528328000000000000991634aa7022ccd15ecd3b15d22b700001b1514e8654bba1ada5c9b512b526a24d4669000000006eaad28628385b88723c602e4142422280000140750b552b9a8a220141ad68872e91130b790000140a44a752c09ca02a370c41e11412855d379000000008059984748241929874f3b282f315dad800000000527a96a2575552a23a80554f19b54446800000000442061454a69c1574c297842712b25dc8000000004d92cfa697bb1c44627b226d693c722a800000000434a3f2c312728281a808036281a26278000000004010148cea4950241f371f571e463f278000000001a2d2a1a24798e3233302f5c779cb87b8000000007d722c8b8663577c282e602d2f3b426d80000299404e2e1389c63081017d2a5232924684e9000000000000474d51c50a28ae39ad65060b9a9570000000045274d48222c2d35f62b737b527ba057800000000784d47545147804f795c59fb1b6c863e80000000065624c503c2c2f693b2157c8222a26258000000005895323b76944f2f2c3b266c68395d5d800002188898521009c6e29168a6c2190d8b4be329000000000000dc59ab7bff562450a159b4ec16aa700000000312023282a16245c8e42403e781c353e80000000020614e7b5027601c232d4d2e191c3ca88000000008a35292e352d2e2e2e2e2d4f592933378000000008b5f5d650e203d47373b6bbc41405462800000000674b3e41203c1d444645658468774c27800000000393b2d4bb63b322f282d35154c64d0da80000000050a57420238c50474f2e36b746285a6580000000089656d3e3e413f81172f584520201a248000000001820817c58592414194127531f232a398000000000000aacda609101fbf8a364a9891af3e70000000000000000cbedf2d1461882ba67badb77600000000223d5c3f585843a3481f1f1a4548293a80000000023402fc71a27552851877c905955202f8000000000000b1ae0d8b2fde0c2049d29bcbe4a3700000000000060693a97a9b3cc5e8d6af38b9ade70000329794c532dcfc1c120602c7e2742a30582990000000000009ab8da850bcdc4e29d71dc0ae9287000000005d5a4d5a5d610e121218415a5678b08080000000000003489739893e526a738d2766a15bc700000000505e5e393e242e2e3339164a7e82d76a80000000027312f282d9527282d3739151b27283280000311f0a29a773a1ad4b95d169ad5c50b45627900000000772d7b809390a1dd285278283e512a5a800001d21ddae36f90aedee4795136361b9345e5a9000038108d23e2411c91641e1a4b08c4cb4d85369000056485acba110994a4c110b4e457181543e1d9000000004c6d81fd7656774b70704e49264422288000015939f46fa8110cc981689c8a27159485074900000d0b0a62915c490a48491659a331c16caa5d9000000003f573c704f39604566a2264427261a2b800000000522d1e5b2325144a848125222d2b262780000000000005eb57235aaac2c5859551abfd95a7000000000000793d9b37d39369a9e173446b56b070000000083666443473543436e70474d9030984f800000000928036264f53561f1f2065433e4c444180000000000004f31d9d40a67cf7ca16b0989172e7000000003b15242e7062865d323d293735373b39800002bdcc4e57252210097119644a2211068301e9000000000000429701834bd3244a692235abcb45700000000393a3f43293543437d57574c535bafb78000098c3aa0afb32aa007b3bb596efd54968f4399000000002c502830123f9d711f371f20141f291480000000022306a2d336494a07f57272447665a2980000000022536d2d2d34126d8b512428251b2c46800000000000068a5a933299551a153db27ae8d2d7000043254da901f130cc4a23938341c1ca7587169000000009751422c7677a0757520494a2d222c298000000000000a13d9544d15b294e993ac5c5656a700000000372a2e2b2a503d30282d341418235291800000000525e65a73735336232503837342d3737800009620914904dbd9a5144dd2128e24b1f88c7590000000039364c336b77284b332b50272e12628480000000000008c78f9c287ce1344c352d689a2c6700000000000072c185b5ab716884c0d20533e7b0700000000292e383827713a81decefc6fda684f938000000003a824e65171f251b2d36553c3337472e8000031a88587632266345c190d8b4321a1e458999000000000000d6a912c5a50c204db143668c0a1870000000020224f1c1b2d2d3337893a3d583b4a7c8000000006cc9466c2329442022256c484a302bd58000000001c282837381a2c7cbe5d3e623d4b3936800000000333366663e451b5c4f9154784f38232e8000000000000e9d1d2e66e0b218d559336a7d53e7000000001a92440e1b8d205a27562f301e222b5280000000028293f1428223f9f32563331322e2e3a800000000267953ebb55e9140407563805f1a505380000000000005c690b2626d3a43e8606ed8aa0b170000361248a341f114ae422110891820d0544c699000000007ca7545015264533282850222c2a1c57800006027172a7ca1e1d841440788c2112244c045900000000861a251f2068a91a257d204972438fad800008410ca24d278f890452c908864a230acc04c9000000008569343322213f40231b264b272e507e80000000081d16c40282d56393f1a23412b312f32800000000323d3b222c32373d1c309e7cf0a943418000000003e52c14c4a474f41474e585a0f753c408000000002c63599793257409654a202019221c1b8000000000000435bc26449f7af36a252a2a64c1e7000000000000c68d8b0607133bc932c75f176d5970000000030603835282d4c37351a1c282e33ca3e800001b8cc682e1c0d46078533a9b508b1f59a29d90000a63451a934bb74867223190aa7c3aa4caa289000000007f5a224a606323484056884c2a444d3380000000000006fe72438718ec340adbe265599b37000000000000cca192f1668a25a3158b044c97a9700000000182c19355e53ac4776426f4a4e301d3f800000000000058b14ad5466fa932a17b762b98a27000000003fb6100b142139287226294b301f272b8000000000000367d12c507ad1e50a8d2744b552a700000e84c363d179f5d2a2901e198974e0a04a70900000000f04b191a2b282c304751ab715c4a4378800001a8a2561e24a8ca84b130947650189545a2a9000000001a27274f464f92524d9f49792f1a272d800000000463438394740ec1a55225a74c64b517380000000000009c6e36fcad512d5454ca39bc762e7000000004d8689414650531111136a6678bf792980000000000009cbd0224eb1bb82a8112c5c7952e700000000161c36756f94333c292e383a3c2e2e33800001d898785f2c9857adbabd07234e72af14467900000000a58331a0eb7eeb222a53282129528aa48000000004ba51b3916131b132513164972582a2a8000000002d52232d298a4789532a27282e89eb6780000000082a426814b3138394354817c2f343c248000000002828595e37323b222d33383a39759dfe80000725d0642f148b8783c1e9090a321990cc46c90000000057c42229232a232f182027272a15392080000000022322e1e4498698a9067434048463d3e80000000000006f817305cd50a35aa8ac54eae82d70000000000005e54a1f44b17163492b77e4f14b3700000000000054711ad6650c135b9a3274e9d0ab70000000029222c2e8028505b696e525785825d6080000000000002ee175b4474e9847652a25250c13700000000000047391b15ea902865527de6ed51267000000000000912251c2c551ad5cf31b97860e16700000000000034691285ab5823676a83366d189f70000000000001c4890c2668da8b34d4ad5ab4a267000000006954772e3329293330274a6b825e83918000030159d2d26c9494c7e959dd8e8b520bc5c31900000000495e709d632c2c69c9928d79383623748000000000000fd290a43e80b41806512fba8d4637000000003c2729a664583156a1bb3a505c1f2259800000000a64b253e6f557829375e343c174f4a9980000000000003e70d292a9ef4f4c8921b4e90d2670000000000008291a74bf89dc15ee5fbdbedd42870000000032383c2771368be59dd1ab6c48648642800000000000064c6e9ba9b94d169923caeb5a93e700000000000045298af9f31d2969728bf78cd9b97000000000000924861024736eaa2b53a7546d3a27000000001a434327281b28282b315f5a476c807d8000000000000e7296aa9153ccf609d62d5ec97a0700000000bc873e72454737555a1f222913238523800000000521b543c43449deb49504a2d34143b3e800000000000063617352c765cc737ec45691209c70000000000005cf1e46885cd9d48a14b270ddee27000000003f3c233e585561928e698f3d4b72474f80000000000005b564b770a192f2f694f2508d1a9700000000152645462a2850222c2a1c40745d823a8000000004a43493e6842383e47474eba1216622f8000000000000330e451544d2ce88d11ad5465229700000000559b50494b52352f3439423f171e22218000000004c8c32573437292e38350c1a152128288000000008c604f54567d77885e5c4a5157575a1580000179384e5d4120942824bb59dceb65a86906d900006ba59241929a168e1f261cd449d4f898a82d9000000000000e9528954bbef29329921a509519f7000000002e8094be94c87029b38fb77d1d1d1514800000000000030815a5f89d29431d6c5528609a37000000007044524f4b2e417b75e2b4298f4c234680000000058504828253a341f4a72332a718b51598000000005c883f4e495b6e2e2d3257333b0f0a1c8000000000000b288f2b351492458ad3a146660c4700000000000088c9c4288550a35d5ab3f85019b3700000000000078d19d0b34af657ccddbc74bda3c70000259486a4221930984f0689cea403e355c56c900000000608b31a93237638e532d9ec1973b5247800000000b1424c44161534373f5d6c2931224a3b8000000003e2235504297262a1528222d323938358000000003f437e71b9abc82c2949595a5d3045288000000002d2d2f3a633a3b2c502541565f5d896b80000000000006ef5bbe82b5bbe8c2ca1f44b163f70000000000007ebe74e75862c699f1fcbcf49c41700000000000099efa3e9353dcfaa48da07f1bc2c700000000342d341a216b2728235c8e2d321c293b8000000006184c22e3829283330282c33301f231e80000000000003aa54ae64ca02d6f0e19f5495e4870000000055193375e96e616e701e46222917207580000000000009bc13a4265cd494ea8b1d5d59c4b700000000000084d19bf78a1c387efe21a3464ca87000000000000957d8ad603c7b2a08a4a84060d1c7

private def blockOffsets : ℕ := 0xc95bbc933ac7a5fc73bbc7144c690ac5ea0c59dac527ec4c35c44d2c38c7c3153c2df2c273ac21f4c16bbc0f84c02f6bfe83bf785bf07abe831be333bdfebbd9d2bd785bd362bceadbcaaabc7a3bc4debc111bbcaebb824bb2b1baacbba4e5ba0e8b9d1fb9900b9493b90f2b8c2fb89b2b84bab8187b7dd0b79ceb75ffb722eb6c75b68edb6553b625eb5ea7b5a63b55c3b5210b4ec9b4b44b4653b434fb40ceb3c37b38fcb365ab3215b2e10b2ab6b24b3b20adb1b67b178cb1468b10e8b0e4db0b45b07a1aff7daf3e4aedf7ae760ae1dfad8e0ad0baaca46ac48dabf79aba44aafecaaa9baa4e0aa0f3a9cb9a97a9a9330a8f9fa8711a8445a7dd4a7401a7010a6b94a681ca62f6a5ea6a5bbfa58ada562ca4e32a4adda43a5a3e62a3b15a36fea3174a2d98a2ab7a24aca2195a1daaa16b3a1126a0c9da0948a05bba01719fe679faf49f26d9ecd29e95c9e45b9dda69d9799d32a9cf329ccc29ca189c3ba9be0e9b71e9b3279ae2a9ab429a8709a28799a5c993cd98f9a98be5986fe9806997c2d9792a97561967f39640f95f7395bb19588e9529494da694a7d94712942f093f2a93bcd938c49300692c74929cd924b6918cb9132e90e8a90b8090671902908ff248fc288f3cd8eac88e4728de598d9568cd4f8c5528bf2b8ba428b6ff8aa068a5c08a18a89d2b89883894a888d0a88808884868805987c02878158737d8701b86a1a865458601a85d4c859888546284d198498e843b08402e83c5e8373d832d08306a82d7a8297d822a581d97818048123280e81809cb804318019a7fc8b7f3e57df3d7da3b7d4ab7ccb37c4e57bfa57b90b7b1db7aa887a716799487909c78d827868d77d3176f9976a38764d475d057578574eae749eb742dd73f8773c847386e7337d730bf72cef7298f726b17217d71f347182e712c570d9c708d37058d701d46fd376f9ca6f5946f11b6ecb86e9bd6e6566e2b76df036d9b26d4526d0256cca06c97f6c4bc6c0b16bd4d6ba3f6b69e6b2426acd76aa066a6a86a2c869fe469d926993c6934e6901a68c5c687c8683696804567c0e679516762b673106700165f546579e64e516463a637846325562d2b6284b6230861df161b4a616f2613a8608fa603795ff595f2e85e8235dd4b5ce5f5c2075ba685b4605afba5a18359725591615886557ee45756a56fbb56bcf567715625b55b6c5549e55020549155431153aab532d552e9d528b75244951ee951a0d5158d5120b50dec5079d502314fbe44f7a24ee504ea7b4e1ed4dc344d53f4d0a94c5374be2d4b3b34aa6b4a63549a7648dcf4889f4823c47a9747764470364687e4631a45f564591b4558b451c744efc441e843b174340d42f5b425a24223841f5b413c040c0d408013ff793f69a3ee8f3ea8f3e6323e2f33dc3b3d8493d35f3d0193cb6c3c77f3c4a63c0083bbc53b9af3b5943b0373a3cb39c9b398793954538ff338aba3860c37ccd376f736fe836a3d3653435eda359393528634f0734ada345be3406033b4b338153329132c56327e1322ab31e5831af8317473132630f8e30a60305ac300752fb0f2f6d62f33f2ef332ec882e8682e3702dfb62dc7b2d7222d3c62cec72cb7d2c66d2c35f2b7042b0972a6c029e3f297d0291e028b93285972812427d95279f0276092705e26be3268a22649c25f3625ca82574424ac42478c2428723ebe23b502348422f6022bda2287e224012189a2145c2118d20dd22067d202c51fc451f9691f5841f0781ec291e7791e3cb1e0121dc921d61d1d2f51cd9f1c99a1c13e1bc131b6cb1b2e21ae861a9651a4601a04b19d341989b194ca18ad01826a17d9f1798d1769d1721c16f4a16bf71697b1626815d3615852153d714e4514a6b145071425f13e7c1330d12c2f128df123b811ea7119bf113bd1109a10ba81088c1056e102cc0fd900fb190f7cc0f4cf0f1dd0ef990ea7f0e1990db5b0d8030d2b20cdab0cb320c71e0c0410bba60b7e10b50b0b0ec0ad140a8670a38a09fca09c96097040939e08fd508b5208855084650812907b56071c706a2d066d80600a05d0a057080527f04e7504bbc0482e0440c03d46036dd032bb02f4902961024de021d501d2101876015000112800e0b00904005e4002d800000

private def blockData : ℕ := 0x4427163000090f931800091344c4f000244f1324c00122689e05e0003c00291f4000c4f13180094802a47b00028ba8000b0023a4a0183e380011f1c00038025be003bb800c890003d5800345200041c02f2c77a768e6bf000bc004a862395ab190e801874004a5630716401217200c0b400a12a58c472fd6302d002000cbd00a12a58c472fd6321b00285c80321b002ca0baac60e3c804000cbb00800302b002950c472b56302b002950c472b563219002000c86400a08420f6a30625101217200c0a400a12a58c472fd63029002000cb900a12a58c472fd6321700285c8032170030d4c2220e946088b1024254b188e5fac604e0052a188e56ac604e007680850052571a984441d28c111e2090b900604a0040018128014a8623941ab2106014a8623941ab21ac05266571a984441d28c110108484a96311cbf58c08c00ee0254311cad58c08c00800043480800042040242195c6a6111074a30440c2242e401810801000025a8100060420052a188e506ac83f8052a188e506ac867012f086571a984441d28c110509424a000144a39ac7a161f2014e2c702800538b9ec6a161f2014e3c217200c83400a54311ca0d590ca02000107d00800320d0028800a78432b8d4c2220e94608838528c26950c472f835652ca708a54311cbe0d594b29c22e6b1e84a96311cbfff594a329c22c7254311cbead594a329c22e7b1a84a96311cbfff594a329c22950c472f8356528a12a58c472fd6320b002950c472835641ec0200010c602950c472b56320b0020000143c08394f086571a984441d28c11090d29c22e6b1e84a96311cbfff5946329c22c7254311cbead5946329c22e7b1a84a96311cbfff5946329c22950c472f8356518a12a58c472fd63209002950c472835641e40200010c202950c472b5632090026800a784b7571a984441d28c11090a335000056c98e7b1a8583e402b96bc140015cb1ee6a160f900ae653845cd6510952c62397ffeb284653845944a862397d5ab284651c50e0837bc758490345181202c31cf6350b07c80552d7828002a963dcd42c1f20154ca708b9aca212a58c472fffd653329c22ca254311cbead594cc1bca784b7571a984441d28c110d0ca708b9aca212a58c472fffd651329c22ca254311cbead5944f1794f096eae35308883a518221a194e117358f4254b188e5fffaca57358f42c3e40294ffca784b7571a984441d28c110d0d19d000052c36084a96311cbf58c7fc00a54311ca0d5906f00800042b80a54311cad58c7fc0086001f1519a80002b61228000553230d7828002ac4c285acf9b0d7828002a44409d1af813635e0a000ae4ab226813336b2268330ddf344d0a6335000056c91a50000538b62b5f782694553ad7de198cd400015b126b5f786634a0000a11c4ba36fbc5319a80002b6358f1e09a122800056cf3a34f1e19caba34f1e29921250000a28685090081ab52c24a0001430800005188000050c200001470b5e140014708000053c342e506bc280028a15cc542450000ad92810001430b7a5e66f0e5cc04d0200029c7832e60264b45490bad69b5d356813b6905681321a2a385869b22de552c7296f6d81b7b5bef0cef3198cf2a122800056c8dd253db83241e09c12934f6199223191af0a000a1163dcd42c3e402844870648e2cd52c24d7ad0005330931ee6a16bf2014cc24a00014cc24e7b1a85afc8053309280005142762438b02694e116bd2a188e5fa6aca26538458f7350952c62397ffeb28994e114a862397c1ab28994e1173d8d4254b188e5fffaca26538452a188e5f06aca1867458a946136bd2a188e5fa6aca59461363dcd4254b188e5fffaca5946134a862397c1ab2965184dcf6350952c62397ffeb2965184d2a188e5f06aca0862e4c2cdb21250000a717ea62a89a1250000a5169b4cda586814404c97502000295fdbb4b6344551689b241c9ee095100002947c90e4f70cd49f76b5e0a000ad63dcd42c1f2015b332a27b8267c24b13dc33ac976d27b8a66bca00091163dcd42cf9009112090199d3bc491422d7a54311cbd3564b308b1ee6a12a58c472fff592cc22950c472e0d592cc22e7b1a84a96311cbffd64b308a54311cb83564870237e5d3bc5926bca0009258f7350b3e40249000024973d8d42cf900924000090a058d97974ef1e508b5e950c472f4d592b08b1ee6a12a58c472fff592b08a54311cb83564ac22e7b1a84a96311cbffd64ac22950c472e0d5920c0cdb197974ef1e6638500094418801033b63a230d08452a188e5c1ab25f059971de24900000988400004ec2c7050009d86114a86239706ac974163655c778d296c16380a0015cd8950c472835642502000c6340090129b2ae3bc799d3000015b6029a504156d108e529a5f84156d118c22950c472e0d592a8284a96311cbf58c61c00c0a69590776884679924e53655c5aa669529b2aefd6b99d729b2c6cd6b9b235e6924f235e6a53845af4a862397e9ab2964e6a3bc09a830de04b340c37833422950c472e0d59218392ad34800009041420255a6a114a86239706ac9786538458d73d0952c62397ffeb294000029917cb68132094923096cde5248c6649897b189294e11635cf4254b188e5fffaca593052f631665495d3a62ca92574e98b3422950c472e0d59210bb0914508a54311cb83564b8e9624d2000025452a188e506ac85c1412c49aa20001262ef69624099188b2e3125cf6350b0f900a56b0c59718b302c1933165fcb064cc699af280024e163dcd42cf9009385c1989f7689af280024a163dcd42cf900928400009285cf6350b3e4024a1c493dc124e6b1e8587c80532c702800532e7b1a8587c80533884a96311cbf58c53c00800040e0a54311cad58c53c008249ee096bc140015ac7b9a8583e402b67359442c3e40289650140028967d4927b8679ec6a161f2014a4bd4927b8a646c8a00095121d49271931952b665000498ca7800014cbb16249c64ca6b2924e32652b2ca4938c99cd4ded38c994b69c3342f85630556e48cd85f85690adc111510a2fc2b4856e189000009b16381400299c43145f85690adc516380a0015b308628bf0ad215b8e3a08628bb185690adc9198c517e1584395b8e2811070c517e1584395b9230000432950c472b56312f0020a2fc2b4fc56e2890ecca2fc2b4fc56e38a966517e15a7e2b71c642e40193b00400193b0052a188e506ac819014ac1212a58c472fd63272008c0950c472b563272009c242e40193700400011082000c9b802950c472835640a80946288791a334a41b18e3025470b9ac7a160f900ad6380a0015ae7b1a8583e402b642e40188f801000623e006809718e3066c6bc140015a4534b8c6b8594d3a600002b96f943b635c2ce654394344b859cce980000ad9f945ae35c2ce74a7c31ae1673af0500056b1ee6a160f900ad9cf6350b07c805691292e31e231a6848a00015cbecb8c6bb231e68514b1af90221194505235f20446325c638cd18f30f63196b832a6c632d70666bd40011682c7b9a85be4022d05a065daa135ea0008ac163dcd42df201158200008ac173d8d42df201158361b6e8b1af140013a2c7b9a858f9009d1a1b150004520f831f16a16f9008a4165843168920000134c64d7ea0009b18c98f7350bdf20136319600009b18c9cf6350bdf201362d928002270632c00013d0b1f26a16f90089c11ef22a75af14001322c7b9a858f90099100001322e7b1a858f9009916c5400112820000276163e2d42df20112833542166bc50004f2c7b9a858f9009e71cf6350b1f2013cb62a00088c163e2d42df20111836a8a51935fa8002698c98f7350bdf20134c6580002698c9cf6350bdf20134b64a000884163e4d42df201108351d535b3140013ac7cda858f9009d659e35404d4364a0008e8632c0001330b1f26a16f9008e85f958a4000026c71b2500046c3196000098858f9350b7c8046c3a7ab35322c7014002b66c54001190800009f163e2d42df201190d94f5604e394f034833000009a5b150004542000026c6d32d604a726bf50004ebec74cb583335ea0008886514ab3493f4d604a900008d14685fa6b0668b5fa0008b18b1ee6a17f9008b18c00022c62e7b1a85fe4022c6a5149af0a000a258f7350b0f900a251b25000448b1f26a16f90089165a694d4a708b5ff40014b29c22c7b9a85ffc8052ca708f800052ca708b9ec6a17ff2014b16cf40011cc58f9b50bfc804734d4d29b45afd000452d7a80022964ae7940945afd00046b5ea0008da4ae794099e01c1628400008b4108203196048800011582c7050009f1e102f83196149211340004520b261400274599d05f0632c395280000532c7028005333400044e0b26140026c699d05f0632c39918e05000a25930a0013234bd0fc232c0045404000a56558bd0fc232c00c663828004d283d0fc232c004518a0f43f08cb003198817c18d56a724c2f87e11aa5402280000284495f0fc2354a80c6057c3f08c1995028d225847260cc79a092ecc18442339ec6a16f9008884c208cea32b74c208cea53225928a7bb2d26381400289431f66412ca0280052b2bb1f6643328fb47a8cb91c7da3d4a67b4a12a6d28a899f6b498e05000a671c73ad04a6501400289558e39d6867280a0014b457639d68a61a8cb376865451966ed0ccefded04923dc37ef686529c22d7fd00052b6530dfbda299c26c3bda296ca61361ded1cc84a96311cbf58c51802950c472b5631460095473c48242e4018a10040018a1004645055151cf721217200c4f802000c4f8021014e4a1a854ef0c45c4846dd39286a153bc512000013a319600009d100001370abd74e4a1a854ef1c5af0500056b1ee6a160f900ad9cf6350b07c8056ce00004d8914729eba7250d42a779235200004c8ce980000ae5f0a2c8e9928a8014fe16375516474c945400a7f0d1944c591d325150029fc3c794d0820b215c3c51aac20b215c3c1126bc280028963dcd42c3e4028946719610590ae1e18b5e140014ac7b9a8587c80528000052b9ec6a161f2014b4719610590ae1e18cca5eac20b215c3c51514bd5841642b878a350825b42b8782247ef0412da15c3c3151de0825b42b878630ec2cc32913dc88f9a0b211445e0896294d05908a22f0c528c5341642288bc51e8c5345de42288bc718f8a6825b42288bc51518a6825b42288bc5192a188e56ac60be0045f0017f500484a96311cbf58c17400a17200c17400cfea013d800e7f50131a85f200e7900b1a84a96311cbfd639e402eb3ffe814b0000039dc02950c4728d58e7700c74f7e24142000212405d0c000849016350be401cea016350952c62397fac73a80636e9efcc84c6a12a58c472ff58e7300a54311ca35639cc0285c8030530026090000305300350085b74f7ea44c6a17c8039c40200039c40284a96311cbf58c14400a54311ca035648e0a54311ca03564842950c472b56305100200004a6083616dd3dfb9246490952c62397fac7378064950c472ad58e6f00a72cd0b7d79f022a564d0be401cda019a000e6d00a9f659a16faf3e0c64d559a16faf3e0c529a54311cb80d594b8aaacd0b7d79f0a36afd6d0b7d79f0a2f88a0002b5d183d8d42c7f2015b389d5fada16faf3e1c6757eb685b2dde7c48cc6a17c8039840200039840284a96311cbf58c10400a54311cad58c104008c0216dd3cec2e44c9217c80397c0324001cbe0156bec3a4c9217c80397402c4900072e80772f8844a84632f2f884cc1ee8b1a858fe402b5d00a00056c22e7b1a858fe402b612f2982e153394bcee6c5c2e62c8680041480b20a00105202e5e7f4c2e1733e25000144ba307b1a859fc805128eb98af884cbe2500014ae8c1ec6a167f2014a000014b08b9ec6a167f2014b4b98af884cd45b457c42a57671737c42a66350be401c96010001c960113d44c9217c8039240324001c920156e29fa439c41e259242f90072280692000e4500d4f9c41e67e228000ad7460f6350b1fc8056cea9e62e20f535316d17107b9a0f7458d42ff9009085d050002421845cf6350bfe402421100405062a283dd16350952c62397ffac9717412a188e551ab25c61173d8d4254b188e5ffeb25c52a188e501ab25c52a188e501ab25f052498c74a0f7458d42ff9009517414000951845cf6350bfe40254400009514000025d044a98624a0f7458d4254b188e5ffeb24c5d04a86239546ac931845cf6350952c62397ffac9314a86239406ac93100000a54a86239406ac96c111ca9862ccf894000512e8c1ec6a167f20144a41ee931a85ff201222e928001222e92ae3bc594a6f8a54311cbd0d594b29ba307b1a84a96311cbfff594b29a54311cb80d594b29c22e7b1a84a96311cbfff594b07ba6c6a12a58c472fff592cba6950c472a8d592c8eeb2ae3bc69a0f7498d42ff900925d250002498c96b8ef1a500a0306ba4c7a17fc804ac22e7b1a85ff2012a7564b5c778f33802e63a260000092852a188e501ab24f05e3b2e6249000009917c540004c880001230a54311ca035649a0897b2e62ca484965ecb98d3cad93d9731e66cb8de5cc6983ed973164921257db2e634a5373e116350952c62397ffeb295f7595f6c48a6416c97db122950b64bed8914c950c47280d592b08b7b745418497a6d6892c000013620000262157fa6d69940000144bdcb7fa6d6a9e584df4dad7338cbf4dad52974c65fa6d6b99e4336b4c933bf90cdad52a3bf90cdad533a180010640815bb6b4c93a13e00082e0532b15bb6b54ba13e00082a0692b15bb6b54d602ba89f150001322e8c1ec6a16fe40264480000252170daafa4f8a80009e5d183d8d42dfc804f20000279845cf6350b7f2013c80001270896d0b897c4500015ae8c1ec6a163f900ad9d2596d0b9992b25da17530000121087478b892c623657478b994000014480000508dde57478ba9d26cae8f177342657478ba949da4861e2ea6a2bee8f175286c15717fd1e0544231020e860004320c82c0f256be89d050002597ba30f000259000025c6100010b82e828001270ba0a00049208dc2155c490000124800012a2f8d000124ba180010a8200004942000048e099e10aae65d05000255ee8c3c00095000024c6100010982e828001230ba0a00048a0cd499e6c0001088304b4514600020f060f7458d42ff900904183dd16350bfe4025c6235a694200020d05ee78ed025d0c00082c1000024c400009684c73c7683341ee8b1a85ff201222e82800122308b9ec6a17fc8048890068a2743000207040000964391a694200020505d0500024935f26812e84f80020305329af96c634ce828001230ba965130e828001210a0e96d24845cf6350bfe4025c62631c2c12f89400052800009e40000295d0c00085844718e161990c71a32c32a18e34658666428116092a71408b0ca1173d8d42ff90095892ce2811629a2c76800438b1ca0010e26394508000851520e8ed2931da00106393938e0e09508000811a424c76a800512a99c7070ce1cb38e0e29a4c76800412e71ff0e1964a671ff2a63cd3d2b2e2c8242e40198b006c360000662c013c000bbe95971e424254b188e5fac6624014a8623940d591c82950c47281ab23214a862395ab19890040001134089ac3de8a951188886450952c62397fac727018a54311cab5639380a6d66b0f7a2a544a2400002796490be401c9406480039280ab5d59ac3de8a95138a696450952c62397fac72301a2950c472ad58e4602a75d59ac3de8a95148ceb2485f200e420324001c840696ea9d6b0f7a2a5452311611f52132519254311cb81ab279bbc23ea42a534c00008ac1989f7847d485cc64950c472e06ac9d493ae08f10c02046ae863ea42a49e797431f52172fb5cba33d401023212a58c472fd632e200a54311cad58cb8803500c26450be401c3c06280038780aae26450be401c340542280038680dc800004cc387c8a9f8bf93674c00013e34400013e31a600009f1e2ebabe0cc8059b75f552c2d1324e4cdd6894a7800014b273a66eb4cd6edb75a65d3eedb75aa67c4a2946d54a6ab3aa9409cb3829a50660467e84c8a17c803af0314001d78155233f4408cfd26450be401d5816228003ab0307044f12a11931c351c113cceb1a3113d4d1235041444f534a35640f133e060c227997dba6d0823781d89467418d42ef2011082e0102c0a184e831a84a96311cb7fac8f852a188e503564542950c47281ab23e14a8623940d5914829389d06350bbc8047420000898400011d0b0000089c1193a0c6a12a58c472dfeb23614a8623940d59110a54311ca06ac8d8400004c8a54311ca06ac89411a454e8b1a85de40232189000232149b4fa4d8cd400015b193f378134b44b9b3ded527c166dd4e72c2d1344481168992a188e5035645429729423c07d941225536107d9452470094d841f651ca36653420f45002309250a0249443924a517a4b54e5bc2413180aea10000222178aea27caea5800008d1084afa9af082e268c92e17132443c5c4a409510f1733065241cf17535015afa13fe574aacb8f22547b2b8554a8844a38a7b2b856d108ac714f6570ada2318a70467b2b856d128cc201a6955971e427418d42ef201122b420e61552a2111322820e61552a23126b28a08398554a8945d0e28a08398554a89c6446398554a88442420c730aa95118880820c730aa95128926f84106398554a89c54be10418e61552a2719e023bc09f8078274016000018db0046126971441057a5cd294f000028448000013f0d060000088501508fd5c094a9800014cbe018000ada8080014628eeac7eae0cca98000144d01000284796ac7eae14ca9800014bcb263f570a63e8cfb570651f4c67dab85300000998447e9a24329d958fd3448a674c00013e34400013e31a600009f1e5f21209800004e8e08fdfc5cca76563f7f17533a60000991a200009918d300004c8f2edc4bfc5dcc156a2ab994fabaad4557534b5d56a2abb9983090280000119c08ca70000264526100026217dd22a7000027900000a57c060002966100027c69748b4e00004d33080013a346e9354ab36901370e11452654b14d57794501398728a066000044e0c8492946a1496ab6f08482691daa58429b7549e0000513524a285a276ca18216999923845a25170a4df19e02623879aea40000279000013a2f8180009d126cafa9c00009a66400026c6a495b05c4c9435c17331eeafa4c91ee1712a48f70b898b557d252b51712a34cad45ccd20f03861000022e138b80000454200008ac119210f9a4552be0300014a000014cd2691685699aa1baa9809a27826a3b79dd8c198f24949558a4b52d3e212098daa150ff6a8800009317c1800093166b22d1248f119ac8b4ca95f018000a5a08cd645a66598cde5f2d52a18cde5f2d5370db744b4d543169924f9aa862d52c93be6aa18b5cc08cfd0842c1e08cfd1000012e2f8300012e200004a4208cfd2421e09044f12a500000a65f018000a66809044f1323e030001448f4b089e65410000a51db7d2c227a9a25d562279950baac44f3305411750f522188d5045d43dc90586a84b503c114f652c35425a81e18d82beb1aa12d40f1460a834889ea44470f11aa0d2227b92000013c800009d17c0c0004e88586a85208bc114c80004d8d34000134d214b0d50a41178630a19c35429045e28c329a85208bc1127c5b29a85208bc31522d94d429045e18c235e9113d491ae35e9113dcac24b0d74822f0462814d594100004060aa2b28400010082e0c195b4400010f0c22e7b1a85ff201250b7c32b092845cf6350bfe40246100002461c612a57c32b19422e7b1a85ff20121080001210c000014480000508a6e57c32b29a64372be19edae652be180a952dcaf8602a5cc8657c30942a5fecaf8c16e8408c257c33d2e172e992be30e96102338cfd612210c67eb192852e18cfd6528a859ea5d2a7508b947d44c6b01a1a00ce82e153d09e53d4b0858001e198ba864a3ea263581a209324c2ea1928fa898d6004214b74985d43251f5131ac02844d6d6e930ba864a3ea2635809092690ac370987d0914f52c630002c2a521586e130fa1229ea58c600058642e4019de0145c01254311cad58ced00ac0242e4019d6019809e4006b020000f770093802c13d01bc02c2d82300c8063c400004b20b1c28004b208000128408000122e027930c7028005242000049f032000008b7010000f6f00a54311cad58cdf008f115f00c00056c8ca0280051c3420000a11a040012740b20cf1366380a0015aca028005143420000a660f671013f00c00056cca0280050c3420000a26810004a20c1ace20271c280049e08c826b3881998e05000a64000090b01c000046f808000405402289f353280a00144d02000909017f4513e04e501400297b28a27c199f018000a250224c2c25f418000a51e8d12616334022cdf1632e7459be2ca67c0600028448303744da94d800015b3e018000aa510b900662804000200a0111ba1309a02000538be830001449f47bca2633404000a517d06000294fa35c1498cd8000049c2c408a32882544c000049420000142267146510ccf1a165114c0000484243026510ca810004b8af4e1813288a694f0000289421f1f013c1294f0000294000029400002997c06000299a47c04f04d1b0c04f0cad6c3013c530000436808fdf027865a3fbe04f14c903265170000048e0c8000023f810000f3700926527c06000299c9810009b866800027466100048a0b3d1136be03000144800005134c08004d433400013633080024305fd442613f418000a57fcc94426333f1e884c254c08004f8cd00004d2f59e884c66b1494426530000228c040002164040b136924c200091a05fbd2c4c254af80c00052cc2000916069bd2c4c26ccfa5898cbead9f4b13299d72cbe457c0300015b00004258084be4d95f1904c000108e0225ad353e925ad026b2496b4199f06000241042042e4019020112ae984888e1f2600025e17ec800004f2f8180009e400004e8be4c0004b43bd8a9b16380a0015b14becdeb2da2fa8cd8f930001270ea6293e0c000494313d3351d0cf6ca0ccc324d14800004c8b1c140026462b9a6a9840009e52965acd0133a600002b676306b340cd94d74d03343eb4d295bf6812cf5bf683370ec9452400025447577cc824a48000498e5a577cc8658e0280056c65a577cc8a65a577d1ea7346d3b9904a727a7732199b5b2d132334eac864a4ecd3ab2296428eca5575b01190746d13800007d9014a862395ab189201099a0f18c910211aba6683c6528000029900000a71bdae99a0f19ccc7014002b697679e6d038c0235a6bcf3681c6031ac2b8a09cd2e5f00c00056c8c9b0572843248119b0531942192418cd82a84a10c920c6b59a282734b947f759a39cd2e61d145edcd2a4a9e145edcd2e523814f0a5d8c92047c94f0232ec6490634f0a5d8b849063783161000023a1638a0011d0ac59c2831e400002697c0c0004e8be0c71d0009d17c0c0004cc279d454e800009b163828004d880000988666742c431c140026458f149f0300013cbe0c71d0009e5e51e6a323000056c279478134ee873c199f0300013c8de527ccc0004d2ddb77b5f3300013b4db77b6564a43a6d65aa536b2d951284f830001262c0a2513e4c0004889ea73910493e4c0004b36d4e7221940000492c52da9ce44534b6a74fa88e6632c50f38785c8914259439c1c20c4904509650e707085178704509650e707087192a188e56ac67701185a0c388000095858e14002561393e03000144a5060c9c457c060002940000294000028c58e05000a3100000a0869388b10c702800508c82bcd638140029991c2d0578138e0280056b0da0a52419c00a30b0998e14002544621ad358e140024c61186b409ca3870009111e8e50584d25a5354b5a5a50270769694198d128b864a2522000004e8c4ea2d549c080053292b2ce2209a1cb388866ca9a62219934f2e4412a53cb9104d29d1694aa64c882548529932219a532604f14c3a467e826818f0800011582c7140022b05e208264c702800538f03a8a84d200015b23280a0014a243395ea6cc7014002b59405000a31e8aba80998e2800442080000508c49aaea0271c50008f849aad25819c7014002b6c2aba8098d858e05000a5810c5575033200002321222b089b54b193000052800022e100000a668b089b6000045428a5ec4c254a6397b1319a1390000a2504a76984a1490000a5856e53b4c6617b5ed319798e513af699cc7964a50eacb5195d1904cae9ba1333a250a405128a4080049c3433177910496481000928400004d8eb4bbc886544c000048c3132da5de445396d2ef0278e6000025c4da09379114a3f2d0535c910046428b7910c9249c516f22295004002947569a23c99077863049311e4c83bc317d24c479320ef14621b2f7b1cf72203b8f275b1de1893afc771e4eb63bc514abbe3b8f275b1de38c7021dc11205c2b80e262c19b200001322c70500099100001390ef62a20816380a00154c885c803250212fb371c14002699c255c46133b052de0b098434f14800011c838c217200c7408573cd5004002846a010005133c3d67809c58f59e06670aeb2309505759184cab0c1612dced7090965331c140026c58d0452464c28004c8c339826a961130000a564c28004f34ce609b50770404b261400276c60ee081998721304d240000132225241012a0200052d010004f2dc8ca482066450cb1a9be80452072458d4df402310c54556b19c9028658d4a8601160628658d4a86031800011108557a9122a1b49557a93258000026c6822555ea54a899865044aabd4b99411350e7090230eda992aaf52e539a9a6a3c2408ce580008d8cb00011b2400046be580008dc5d34977a97243985188a21008589a48430af0e204a958e05000a500000a668578710262bc2f910cb8ad785f22298af09a4632a4ab5e1348ca612b5e3bc1998618471489200001322c7050009912ec238a4ca323000056cc7050009e51c257611c52a64657611ff297386576174a6973185f4ea4c91c3b0be9d4a9448dd85f4ea5cc93002a26bfe480200062440109800e012080000311e00bc054c01e604d4000007d1019820003416008300a385300001a0900400011020271180000e3700800012882703ce4000026217c0c0004c4200038d402000049e08000099411d19180002b647c03000154cc80004f89147221674c000056ce8f8660002b684000274674c0000573282fe4dc7014002b60000136336c0d0004d8a19ee6ce980000ad7f66d1204d19180002a94caf29b91ae5013174e50130000e2500800012f090a29464c00014ce50fe145464c000144800005120000146339d05363460000a547b6f0a04c39853544730a04d4612228336e214d43d5e21409caab8850660001c2201000024c4e15247fc2aa57c060002968f856854c3ad2aa10899a0c819b6a88000092c1638500092c10000257071eb8b4493e0300014224381d3e8300014ca3f910bf418000a278b2237051636c79cac7014002b60cd9db989930998e05000a25027ced650140029597b4f382613a64c25149d32633231c0a00144d13b85529e000052ca6c76280052ca7800014632cfcc3b24a780001422cdb58754b535a21132aed10895d76bb44266b8d87532b68c4226db6c6213351968a22b4523e37db4095a937db419a429345ded0a69345ddd1e3998e140025c78c5c5131c1400279c05c5264c28004d28c99a5c0964c28004eea5334b83310626d26385000925e495c1898ca94b1619daea63b14bfc5cc888b28a5fe2ee49baa528abf82e08a9aa528abf82e08c200006c48046d50875ab6e8ab56dd240001ccc040001162f0ab52d12a57c06000294000731010000448d02ad4b44c00039780854eae5a653f2ea9d5cb54d2d754eae5ae6184e0f8945100001250be0c0004943128a4f830001230a31c0a00144d1054d29a9085f018000a57c18e1d000a57c0600028c5ee14d281323e030001422c69b5bc12f8300012a2000014aa34dade198a655fbc32807d32afde2992605182531429814619a14cbd318a682d29a2621694d2418b9409649431648d94c0006ac80463d557120800070701791d77aaaea42000355402191d77aaaee45c0000e06020954b5c3c67248000027460b64d5770e3008a961250000a50000136345b26abb871804600001322b2126abb87180c54e2a0002794837b2126abb871814709b909355dc38c0e30af642495ebb87181c61c4d57bd8e300894489aaf7b1c6031424c7154002b645244d57bd8e3028e4292242dec73ec1469812ae08f02e10001a6e01a81471580001a6a01000025304e400004a2090348a94d800015b2ba1d26dd5869013e2c348199000004c424403718ea961130000a5000013e2000014cd03718ec803663125088c0002a4606cc624d08980005128000026440e17e24a1430000a51e9c70bf16651a32fc59779c64c62cc00004a42c0daa4adddb756f7716898f771771699a8ca2beb8b5cd8171de2490ecab8ef165779571de34c38b82efc5929aae0bbf1a5454baae0bbf1e62aacba0b7a211a872aea2638500093163e6afa480000488a9f30b8952b1c28004b2a19f30b99a127edb9732a59fb6e5cccc6cebe88000116200038a0a486335c49226c319ae654aa96c319aea6846ff06cd752a46ff06cd7531ce728420aa5f73824400004b891632fb9c324000027951c65f738a547b31c65f738e674a00013b4200013b04c22fb9c530ec65baece2921c9e32dd7671ca1031c32e69e9c018d4b5e39c3228e8cb5e39c524a78cb5e39c728f538e24846c2b2353c60010c7380877022e02e0a604c0a407bc200004620be180008c4100004510200008ce05e2a0c0a07bc800004d8be0600026c400004c42000026304f88af8060002b9c852f13674c000056c25641713404a2a60b99a39e70002766e79c0009d939fc00089418b9fc000894173f000201c054a592826c62c52000013480002208119459aa040023f047d99458133e06000274684aca4f80c00053382295b5f00c00056c1d145613d24eeb199d379c0009a49673584be06000274e692ce6b198c156d265f40ab0952fa05584cd19491fe691b54af80c00052d1e691b6e29a23096b14d118cc10312284e07624517000004942c10448124841ce24d5020002963dd9c4813000022e1413a39412999d1ca1984ec45c4a2bf3b117330baada51af9d5612e797ceab199e546d1276546d21dc52a3094d95254613126509b43444c245451e30d1132927c06000299c318f1868899cbe018000ad86c638c3884c047a8f1c000a573f00021904ec638c3fa24c0c64918e30f2b93011508c718795c9808c478410d1133924dc9c208e21301152e4e1047109808cc594290081ec5944000049c2f830001270800012f0b16527c0600028448a0e50b6a7d060002994977650584f4dd941633f418000a5e5a3282c6673f00021e1458c8b09754c69e7c4b39920631ec735d4be0300014af54c63d8e6bb98c69e7c735dca4921be38e8a6b863304d6258c88826b12c64869b026b12ca544d81358965333ccae58c89f8f32b96325ad1e6572ca52ecb68f32b96738a184bccdd67c632407782b0000081c162450840ec48a220000097162452000013c800022a119c49a833389026f333a39433495d56d2159d5612876491584cf2a3689fb2a3690c52a309673f14a8c661aea4da10e02fea4c644858417f526724fa5083fa89808a1669c751e81b9597c920086cd38ea3324372b2f924030cc2b49423a590c410d8fa0ad2508e96471083a8f40dca88f2482c44fca751e81b9511e490689690a751e81b9511e49078a2a48d28f40dca88f2483c76a922c2a3d0372e3c920f19e010d6021dc0ae09f0c00046a0d40180709f1c00046609833627c70001188200004842c686001210eaa293e03000144a31a060014224000023d0423aa6be8300014aca018005328e8c6a8099c79a104a18f342198c6084c2524cf2dc6084c6654b7192dc994cf8e000221072b14541848492956696000009b100001310800009b85334d604be018000ad800004f88959a6b0672b3492845326497eb0653b24bf58532a756a12419a756a32a6d861ed3a5dcc473ced7324fa1873ced752a99861cf3b5dccc75ccd7324fc2875ccd752b1143ae66bb98746abe854b1a2e2444184b1a2ea4923950612c68bb952c64c00014b4ca83096345dcd9f5084b1a170459cfa84258d0b8633e180008c8640613e380008b847128a27c70001150c4a2941ee94e2c6ff800508c1ee9ca2c6ff800508be0c68d800508b1a060014228d14d29a83dd29c7f00029983dd3947f0002997c0600029900000a658d03000a5616d34a04d07ba538fe00051307ba728fe000512f80c000512832991130975322263331a6ded04a95469b7b4333e180008e5ed31664129f0c000452e34c5990ce58d32bafad9cd672843a3e768a8930631d386492708b9ff00026c5460c63a714a9000014b2a6000052800009919a1c0c63a714c818418c74e394d0a0b803af1a84c282e0d1e2a0b803af1a87c6505c1e33387bf1d433141b92258f82038ebc6a130a0b82c50000051324101c75e35098505c1a37243d038ebc6a130a0b83c6965071d78d4261417068aac965071d78d426141778086f0047f009e025e012b023dc15605c28470000908441e00000f5202b142580004b89f0b8e6942580004a8ce580008ca074e58e025183e7497e0002b6307d272fc00056ce580008c606111800056c00008c6070812ce58e06644672ce58efc53112ce58a07f1cc86089672ef0ba99041389672d50c699f0c00045903028a27c3000115c0800022b8161400514900000958400004c8b45f0a6a95ae06000a500002521000013cd05f0a6c1f764825aa5f764866000024610b55f491b235a2e254ad70300052d246b45c4d098d68b9969e4d5a5c2b704600002444e0d2e778b2486a9a5cef1a524c3554d2e778f348a9a5c565c79bc0e2a1c1b628a4000026c5ae0c001362000026a1ad629a845ae1b00056c00008d4100002521412ea2809d92ea2896a53ae0c00134ce12ea9862ccbaa202634d44c53480000971415922809453eb2450332c564a618b2b759298634d45b93486a5f204a18fd4ba4f0a630715d44d70c001210b4f557d24000025c44ba85c4a95ae18002544472ea173362297b725cca536bb1800289a8ed97b725d4f696cf6e4bb9a947cdc97529ed947cdc977316ebe8a032365c494dcac8d973281c5e9fad1a295b8e31fe5e9fad1a295b923040f01c28c00023e11c4a28a300008e86251490850494a2b5c0c0014a000014cb5c0c001430a5714a6c8d7030005042946459aa539992c0990834e8b5ae06000a56b81800299389322098b3ca2097333ca2198a686f09664d0de331e2cda927162cc278976598cd851426eac29a26ac29a480000891685614d52b5c0c0014a00008e6815853615f64825b5d57da7a94c6d509bb56dd136adba48441b56dd52ca7800014cc27ad4b44cd76a5a25cabb52d33320cf0824c2c2045a433c20930b08318605810e6095708c2b1144c00007d85a50b134800004c8b5c180026440003e42558710250955871066323000056ca5561fc634d2ab083e8c798c338904905619c4865be15619c9ea731eab0a68ac758a04948e3ac50654b431c758a14e1e18e3ac50e676a811f0775a24130775a242600e0775a6443888e0775aa4a7288e0775ae54515944e06e1a047d95947ebd86e1a146e1c0e077778d226b860009516974703bbbc7924000024c415d381b8da21152b5c3000488818ae9c0dc6d118c88ae9c0cc63688c551d03034360f1d85d1d2914c418970987a06e1a1b078ec2e8e948a620c4b85430d83c7a3a134a45310625c16114034360f1e8e84d2914c418970784a6d81a1b078f47426948a620c4b84428503034360f1e8e84d2914c418970986f4181a1b078f47426948a620c4b8543296005384002c0103600000326f80087d0007780400068320040019374004e91403419002000687b0017808c8049003dc080003cb80b5d8001e8e016b8e9c500f4700a36080003ca8080007a2804e90500f4500ae10000793016bb0003d0c02d71d38a01e86015c5183e4d77e0009f17c540004f8c64f835df80027c786b8e9c500f41009d20a01e82015b00c004fc3e0748a01a078010201239460f935c74fe2809d17c4e9505013a3193e0d71d3f8a02744e9005013a2d7600079f8040003cfc02b61d206a027a13a401404f42000681a004e9005013fc09cb28a8c1f26bbf0004d8be2a00026c6327c1aefc001362000026c5ae3a71403cf40274828079e8056c030013b0800009d84e9140340b003000009fa0454e5366cce9c500f3b00ae60600272145bd2682e26e6060026e19df24d05ccdb0030015b2e6060026a1d48e282e67d08e38a0ba99aec000f330080007998056c3a40d404c4274802809884000d00400c4b094886bb0003cc4020001e62015b0e9035013e274802809f100037fe00907616a122800056cd71d38a01e5e013a41403cbc02b6018009d1000013a200002778119472104cb6006002b64b2d27610ced2ff4bb08a66b8e9c500f29009d20a01e52015b00c004f200002791140a104ad801800ad8e1140a10cdd00c004eb3c22b91e114d502601fd528c1f26b9f80028217c4a00028218c9f06b9f80028211000001398293defba8c1f26b9f80029c5f128000a718c9f06b9f80029c4000029c400004e20c6a5adb3a2d874e06a02b68c1f26b8fc0015cbe228000ae6327c1ae3f0005738000684d0010a44cb84cd71d38a01e36013a41403c6c0237c499719c4db8932e532460003e70339488825c6613488825ca79419104b94d092800050c260000026304f5909140002ac58e000004cf020542c88831baec000f0b009ca26ea0263a41403c24021bdd37136ba02693b0003d5034a75ddb0136dc130a2800052cf3b596d302001310e509e24553020013e2000014480000518b990937cbe24098000de3802736c49ade28031a5b1204d2db117330a624d4c5a9890268c1f26bbf0004c42f8a80009886327c1aefc00131088780001a07c0044f36d28c1f26b9f8002997c4a0002998c9f06b9f800299c8c1f36bbf0004f8be6a00027c53cfc479b19460f935cfc00144be25000144c64f835cfc0014480000513183e6d77e0009d17cd40004e8cfa9f88f3653a865e23cd9ccd9bd50004c8a00000991639f88f3652df28e7e23cd9cc073f10a49b395ea9df10549b011a30001ef05f5e9b691118000f6835f3d6c2509140002b66b8e9c500fb6028257cf5b1983b0003d20b9794beb653aec000fae02257cf432ea66bb0003ea80b09255eb632daa9255eb6532d7552617975d460f935c7e000ad7c4500015b193e0d71f8002b66b8e9c500f9a027482807cd014000013a225e46a2773200c44a695b5333a600002b6000372e0089790eae672d798757331f2625d44a99312ea266bb0003e08080007c101000371e009ccb63a4d760007bf010000f7e020006e3401606b05b1252d801800ad6cf0003de80e51e5ac16c599b4c000f7602b87c5ac16c69d71d38a01ee404e90500f7202137c5ac16c79da60007b7019c4a5be0b634cd9e0007b50146ac4b2e2cb678001ecc069ab12cb8b331007482807b101b4fee8135d8001ebc05ae3a71403d780da7f741341080bb4fee84f835de0008ac17c1ae5b3f0011582f835de0008be06383649bd322e000011482b606002290400011740a86f86c937ae4a70000274633c00013a2f835de00089c17c1ae5b3f0011382f835de0008b605421fc79267408b5c74e2807a5013a41403d280ad801800ad8e914036e60090913821fc79267418ebb0003d18080007a30100036e200cc23821fc7922008c0006dbc0127043f8f2645c31f835de0008a604000114c08001be78010504208432664ab8e3b6b004e4a0841086641118cf835de0008d85f06b96cfc0046c3630d58249ae3a71403cc809d20a01e64056c01800a250e914036ce008824c61ab04b5d8001e5c040003cb80ad87480d40529d2005014a0006d94013a400a029c4e5bc61ab0cc0006d8c014628c35af4cb5c74e280793013a41403c9808000052800005188f7186b5ea990000daf802630d6a55d4b698001e3c068020014acddc61ad4abb98000def40088c3266655dcbd7861933255c118000dab80273186e4c596d54018f7186e4c698ce4f835cfe000ad9b4c000f0a031bdc619325c79da600078301c8be0c992e3ccf835de0008d4166c248000011983588a2940001238260f835de0008c41ac4526b8e9c500fec09d20a01fd8143a4500da4802c24b115aec000fe4080007f204e900280a5000368e009d20050142272b2c4d9aec000fdc08001b45004e99beeba41403f503000005122eb33d13f06bbc0011382000089c100000a50eb3255ccc0006cfc0139fe63ad9e803175f8c4996f5f644b8d311c4a271269464f835df8002798c9f06bbf0004e8c6822a724194000026900001363270454e4853e4e0c31ce48734a380004a8c0e32409294700009311c0450719214a51c000244690ef8c6ec72008d1f1df751647243877cffec72008a90ef9ffd8e4011a8219164322108219164524f9b5de0008e57898410c8b2397cdaef0004536289082323900477d4f48c323900463a41403cd02b606002361b048c20000f2c0ad87486a023213a405011909c9f144748280792056c0c0045c200008b858094f9a40001e3815b0e90d4045427480a022a1000013221f95f025f06b96c0fc005532dd2fcaf8336c00c0056ca97e59f714e97ca39afc802336274e2807fc15c430011a23928e17124d960007f415c8e90d40458e4ee728e17329b13a71403f60ae21800891a46474f014051327ce51c2ea6032e728e17732e47486a0229b996c8e1752a7ccb6470bb980003e60d830fd508000119084afba20000f7822000008b843b29e892c639dd94f4ca00000a25e73bb29ea9b39dd64b3d73229ddaf97aa5f06b87800295633bb5f2f5cc6776b2ed7ae572b1dd597945f0630df6bf99c2be7a144955dafe670af9e8716c70003ec2c6355dafe670af9e891b81f99c288ab82213638001ee1884002344f2bf99c288ab86226c70003d4310800458c8abf99c288ab8a248868abf99c288ab8e2a500004730210d157f3385115724623455f86270a22ae48bdb18215e11389e0a8e0d1afcce15f255c31090bf33857c95714448b617e670af92ae38906b617e670af92ae48b12d2c278ce23a4a382c6f5003ec080003fcc037794100007f880564029bded09f1a00024f05c1e00000455c02380748a01ac9004e80ae016616ef0489f1a00024d0400009284000093410000455402000048502b60300121409d22806b1c010000246c0400009550114e16ef0c93e540004960c90000918516c01800a2400004d20c81000906066f1a70b778a5f3a0002490668000484329e000052ca6b660c0052ce00004ce0cc10009020651dc69c2dde3992680004b8ce00004ca0cc100097c15c324a70b778e54af9500012283240002546408004ba0bf594cc2dbc008d93800013083eb94cc2dbc008a94e8cc1800a257ceae5330b6f0063a73ae5330b6f00a3269f29985b780315769f29985b780519f1a0002521900000450403102d80c004a20984b3ef0c89f2a00024e161424080049e0afa70967de2927ca8000928400004c8ad80600264400004cc32040024d05f94e12cfbc72b6006002b6840007e980565e417e19f88a0002b612f3c8ff8a72f3c8f2b2399f2a00025464080048a0f2417e0924840007e5806de482fc32a0040052ae21bc905fbf730bc9e47fc528f793c8ff8e672600044ac02f9500012b28000fc300c058269500000894806416c060025215200e128a48000498c8100093855efe1694900009119c9800112500c810009285f97d0825000012ca2d65e5f4219825e779e114cbc9256114cbc770b45953b082496c01800a250c6a9d8432ba00c00528fab1aa76114ce7b000222a0171aa75f0252f431aa75f02736c109944a000004b20940f6dc4da4000026617c540004cc200004ae08000098c1387713094e980000adb1f114000578b1c00002216010000248810000242c04658771319a6800027c74a3b3b8994e3e51d9dc4ce674c000056d65849b44ca672100034ea0080001224095cd849b44ce60000137099612d5932990100124832584515593399d4c961a46932980000914169c52c9010012182c0f454e6a899010012082000014233662a70263d404679a3383315ed9c094757b67066b5b338129d9d6cce0cc000049428094b187c4a00029c781ac05a9f428000a51a20000508d200002897e56b0084fd0a00028c69000014b9b56b008cc0f6c021296e9ed8046699ee0212ab9e7b808cd08000f7300a5262e0425b17a6320994000011ae03a04d94524000246161589946c24a4800048420000264672600046980ebc9946c6508000f6900c00004b88e4b79328d94ce5bc9f6736734f27a5ecd808d928db493b9946c2508000f5f00c0000492393f328d8cf3f3ece6ca6840007ad8066336d12a8e5a336324271cb466ca53978e5a33653000022ec056c060025e1f0d80e2e2c172060025a15e8229000009d15b00c004e8800009c857206002561ce609a916c00c005533020013624534bc820268040026447e50f5040cd4020013cce980000aa57e52ed040cdc0652ed0414ce00004ecd6c830013b3020013ba5563040ccb9030012e384c134b272f2410128000028990de482066fc21d64823f733bc9dc90650de4ee4853393000227c07058269283e7d5100001230be3400048c32abee93e2500014ce0000129088d51e897c4500015b3e85000144b3171aa3d33d4796000528000052a5cb8d51ea9b1ee3e4dbd328000028973c7c9b7aa678e354dbd7338ed2cdbd52a78ed2cdbd73466fba2000025910e67a248130e67a65eea4c399ea98000df300ac052b1d171a0bd6897124800004e8ad80600274400004ec3b5b44b8b2f88a0002b6000047b02b6006002b9c00002450425f66cb92b242099825443a10ccd33ccbe8f44ce9951567a66e34b14800011bc0e05f2cd5400800a2678fbcb013853ef2c0cd3779a3d129c379a3d337610eb347aa65b00c004f381c8a4b9818009a4795b93573030013bbdaf90267b76fba483ef203e99786fde407d533e340004ac360180b75d44f8d000129080001290800012040ad80c0048102cdb42e249f128000a251f2a00024e1a0c16c01800a186408004be0ce466da173294df1e8000a594f0000295f3a00024a194f000028c653c0000a086535b3060028219820012e832b4c66da175323e7400048c329e0000508c6c6097685d4a95f2a000242100000a66408004b20cae304bb42ee6749f60004b8a0e304bb42ee544000254513e3182b680b8233e51e00024c648000498e2d8030014cc8c51ed0ba94f9d0001223484a7a200144be5318a3da1773f3a000259a4253d1000a58704629da02e08cf95000124c9000093419020012683231c5b42ea53040024b057298c716d0bb99b757d170e1199100000274400004d433d8a9b196c00c00552892fb3694b5e04ca9512904c92d5354800013ae8fcaa809ba2292b5344d4a53d28809a7a61bc1988934529a00009e6316cd354d00004d327b4d0133ae706b340cd079a694f8e68094ea97c7340cd382f8e6829980289345402791490649f128000a67000004d88649e4524297d0a000289a167649e452439a7fe53915200230649e4576b1cb594e45eac008c93c8b69b2926d193c8b69b395c4864e4568d808c61a0f71d38a01e6406a04c0fc05d256a5c59080001110be0d71d3e2808d85f06b96c3a7f5011b0c20003cb80be0d71d3e2808a205f06b8e9f1404660be0d71d3e2808fa051817495a971e4400008f100004642b6060023217b8e9c500f2a0200008c41000044f0200008f605417495a971e4800011a2f835c74f8a022e17c1ae5b0e9fd4045c308000f2602f835c74f8a0226817c1ae3a7c5011782f835c74f8a023c8150c0de04be0d71d3e2808b41000044b02b6006002b63a4500d6b00e20ce181bc19f835c74f8a023a8184e181c4f54c270c0fa31a68c0002298840023c66e70c0ae175314000468c56c4c00468ace18106d0a6616c0c00458d1e284f835c74f8a02245f06b96c3a7f501123417cf024510800472ba0be78124f835d23a7e50114af0e05f3c194420011b35bc0be7833420003fd02f835c74f8a023705f06b8e9f1404642f835c74f8a0231817ed650b8840007f605f06b8e9f14046a0be0d71d3e2808b85f06b8e9f14046103b594400004a8800022a100004660800022f81baca4f835c74f8a022e81000045d03804b5b5f06b8e9f14045e080002221000353c03000005124d24ac13e1a4898b998f491b0f12b692361e6608f5b44bacd31d619233b34c758a5f273b34c758e650840007ca05f06b8e9f14047c2bb94a1000022615b03001130c20003e302f835c74f8a023a1b94a25b00c004d8b132949173030013231c3d95aa58c9800029573030013cd30f656ce829e4a0958c53c943300795a4cb983941294484706308011a461c209084b18708644f835c74f8a023964cb18708a487a4cb18708e5d4fa49430c2004650f07c1ae3a7c5011682bb84000089856c0c0044c200008e85f06b8e9f1404560d6228988840022219542c4d28cb00004c8c820011e31d2c38812800004f310800468acf2c3883326cf1830e214e39b5084f020046b08b58124bb2c22d60ca9a5845ac19a091427c1ae3a7c50117084a24d13e0d71d3e2808a85932920490dfa4ca4832a3f49949066bfca122b1fed143478fe0924b2c78fe195200002961e3963c7f14d418e3c7f14a39411868b22802300f65a170bbe8ec824400004a8ad80c004a8dd7d1d90c92d8030014ce38f5f47645297401800a265821fc651651d6501c71c21fc651651d6502460000249921fc6517579d6501c5d8fe328babceb28123574b9472c51c88f46775651d6500c4a97e33bab28eb280e29945f8ceeaca3aca048c5145f8ca2eaf3aca048c5c05c080003ca80be01d22806d90159c1000079301000083a056c180083a04e914036b809c2881731000012782b6030012783325b00600282110080e916c00c0055344040020a818b1e16111800056c22b60c6002b62200104c0c20d1e3648880041102b81424da0200103c0b3c5090260ea72409ea74cd4cc4400204815c120a6c840000407030404aa5844c0002940000299000080a0688096400008060527016a7569c042640640b5fa702a608cc192f512f390c97a99916c01800a2488a9ea844c000296115b0c6002961130000a660e693f65baceb61e655359d6c3d4caf32d87995a9ef32d87a9a621039630000027c46915000005132a6749b7131691f9996c18008041601774d692dd0134ddd0b6a5377416135060b93d4800004d880000988722b27eaa4e0200289a496b03c4c945940f331c790789671e41e663fd3f4911ffc1e2548ffe0f137ed3f48fdfd83c4a8efec1e260000fb826b936825cae4da17813f35c98c89c196a9f9ae4ce4b18105b19757cd726022a240000284600000a71670cbabe6b930318e19757df77260a3230e13450129e13450330bfb240944dbfb24198d84dec90a661bff140950dff8a04c3b6f4b498f56d48253a1d5b521998128a85b9e02d2000013638a53c021299193b29e0119eca485012984ba8c8232f85cba8c825321c38084909470e0232f85ca387012996c3000f282501624da04d72d874fa8078c16b8e9c500f1824d6f14c64150e0b7980078415b0cf35bc5339080001162f835c74f8a022a17c1ae5b0e9fd404542d72e074fa807f847033cd6f14ce440000891000044c2b6060022615bcc003f42de0deddc5301120000472f835c74f8a022217c1ae5b0e9fd404442d72e074fa807d8584f06f6ee29818be0d72d874fea023c56c0c00478b5c74e2807c840003e43309c13c1bdbb8a60a3f06b8e9f1404688000234564e09e0deddc5da87196f3000f50b58deddc5301109ae5c0e9f500f30b58deddc5301112d8c58deddc5303125c2862c6f6ee29828a6da041f8c90801180003d88ce1284d72d874fa807915b0c003c8a245420912de6001f94c922a10c93652c922a114bdae96491508e65ff5408fd504b9f542109f54400004b8906abee9000009e4b2a8f44be908000ad84ecaa3d3386766722dbd731b8efa248f93b8efa65464ee3be9987897dd133449e892319a24f4ca9c6e35c7a66a37182a8f54c000c18a00231800f6a80581001ec1dba020001d7f0058200a2aa0ad32040003afa009e80205f155056b905b8108001d7b006a805e05f155056b90800011d40ad818008ea0610003af2008000234c0702f8aa82b5c89cf180013b0d800007ae401280000206e012c059280fcb508d0224e78c0009c8400004e420001eb700400004c60ad8060026304000206a010000132408c4a03f2d423418a323000056c8c28000009b8566544a03f2d423428ce7830002a45cf5b01b001522e7830002a61921512be0fcb508d0e319180002b6c5b0030015c9b6364c2673c1800154b9eb6036002a96ebd6c98cfcc7eb64ca6323000056c8e7830002ac5cf180013a2b4eced3098db3eed3198c20644d8ff698ccd8fe63a65381b1fec72ca674ff374c260000f4f802c2d8060026c6202c49b491718936a956c01800a5a23126da604002691f9714c253725c53199cf180013b0d800007a54010000809804e039464c0001462c000022ac04c0000d0c4008000099411a3460000a1173c180015b52000115202be0c2c68c00014cdca831b214f0c02614f4cbc334e97155122e6d3d2c65c099442a9a5c1998059500e0b6cf5a483cb19972294b21ef828256c0c0046208000051330ca7be0a19b6060022f04ca7ae0e28a6000013483fb46286578d2c8f1858f339e3000264485b00c004cc26000010da023274c60004f2b98180098847b28ae98c0009a573030013e367b94dfbd1dd01328a5248d5a8ad52c64c00014b4ab515b51ed0504adce3da0a1980001170f0e3f5480001150800009d173c60004e89e2fba84b88f44ce7830002b532925c40fa99eaf8b881f553251e903eaa6ca8be3d3300002244edfba4032d7a2546c6196bd334d8c32d7aa67c0d5cc742000045d03e1300ae63a21073c60004dc2e00001e43004000210404000094415866f5c62c9000009f173c60004d42000026a10000f208038000107e02000049e08459bd718d2e7830002b6000013a2bb2a2cdeb8c798a88eaf5c08846475459bcb0b63ca95cf0c000a5a5459bcb0b63cd621bbcb059108bda21bbcb059118c0001e3300400020c40400009041088f7ae31a4ac638e18b2dddc638e18d32f664cc49254059933165440599331663cb2c745090cb124908918c90cb1654b29e00005280000533431921962cc84b5c90cb1a5262e0c96b921963cc80001e1b0040000911908f90f658d2a594f00002940003c3200800012cd047c87b2c698267f21ecb1e52337e40fc9108c61a11389800002421000025613245273c300028940000252108e49aea0600052d00800938479d8c901308c30504a78c3050cc10a734875b867025eb70ce0cc4d94498b46da431b46c2533f1b46c67c7e21d20aa9cc3ea8a325bee964c4b1e8951339dc3dd1c859108f70f12a390b22319acf7472164422d89167ba390b223196c0c0044502281709cf30002521900800002128158c4e79800127080001270800012f0ad80c004bc2000108c08c91d2300024a122408004b4220ba5729aa5748c000918400002995b006002999020012b080000538d9559404c8b600c00513204002521b9454a7800014b29ad9830014b3040024e1aef29b24c1000928579564b012a5748c00093190200123080000533675592c0cc4ccb35bbd92c04c9cad7c812d3ab5f20cc42d80c0048888a5148100096576294a40800493629571b02bf1339e60004ac36009944e918001290982e93293a4600049c200002621a2932a7c6423426da03a61324c1a039613bf81cb19a038e58cc5a89b54800013a8a5b51309a3713692e3c979c2989808a1cf25e70a6260632d8f082c5329117c78416299c92efce1048a6022b88600234696efce1048a60631d61282c5400001230800043c2e12c5200001362e78c0009b1000024210000868419966b9e0c000ad904ac9602626567d1a199880009a6a4959546a664a3a2a8d54c00004b234e16928b34a104a859a508266c265148226d273c30002894118213097503000295d518c1098cc633cc5319517e33cc532996c180081f013e0388035d411a02e0300103a03e80ba1863be2ea42000044b02b60600225815c0600206c0400011ec0d384319fe17044400008f2056c030013082100001b1b00400021ac0404708633fc2e18922d80300144c4200111c0c84a242384319fe17145193000052c64b630c0052c820011140c64c0001470c684484708633fc2e38c9208004430319300005142ba909218cff0b862a5884002208100000a1860c48490c67f85c51888708490c67f85c5148430f5e66aa6895b030011d8200010160200002661a0447af335537303001310ce00011a40d2e6692ea6640396fe66aa5192d8c30014a351cb7f33573078e5bf99ab95cc0c004c8c73cebfcc15023460001178315b2300117831080045e0cf693512a410008b415c05ed26a66410008ac18091ae935533000008a413089c800004c8c658000264400011382000026213bc573c180015b000009f1000086a0425de6c258434132fe84d0cc00008f84832c52000013c800042d0211cb3540200134d1b1c65809a7a71960668cb00004d8b00d949233c0001323194c6daa58c9800029633c00013cd2531b6d19e00009a616986c2519600009d84e5c000275ce5a61b19b21a36d20000134c8200116278f1a36129c00009d639cf1a3633559a361248a5acd1b194ace88d1b1997018008220620a4dd742000045e0d80001ad10041375d108480800948575c8a44000009f1901001270d82e4d48b60c00409026505c813ca08fa4199413a363346e27f204a5b06002008133e27f20cc9889f13cfa429a8b726946ea5f204a869f52f9066832ea5f214c3aa89814dd74a6800026451254c6a253400013cd339531a99a3331dd4c6aa6aedca98d54d3f99a8924f7bf99a994e9bdfccd54f649fffdc889a83196c0c00478f0b80c004020c23dda12e218008d11c23dda25c430011630b23b824927232c8ee194a7800014b2b3c6591dc531ec609247714a53182491dc73009fb8242764ba09fb8a44e325d04fdc72484308cb07a139f23a1454ae786000532c5f1960f4273e47438c46583d09ce788e8717e32c1e84e73c47448c46583d09ceb34e87162f1960e85dec50ed01632d60a2058400008bc19038a1160001362c00001270800040d02248a4909b0000991752724d52b9e180014b09b00009e6949c93684d80004d3574c90128b6ae99206693a3dda58ef45b825cf0600056ca5bd16e19a72dfdab095399465a2dc32d91c65a2dc5350f3aa89cf300024c5c6cbae920000122225646a254ae7980012c88e5646a66652bee5a9951cafb96a662af5d1400c55a8929b943156a650ae50c55aa9859650c55ab9939b284e0dd2d8922c1b8e96c592742771d2d8d2a42771d2d8d310f371d1c3634939e3000279717f71d1c363ca000013483bf7074e32211d9df188838c8846072f7470d8f2502f8e1a1c363ca91f1c34386c7989ce96c5913ad673a5b1a49cffd673a5b1e5353b59ce96c79820a82b01760800021e173f00021305cf5b360021305cfc000852046c18934200008684000211056c18008441000084e05030864832200008585cfc00083c173d6cd80083c173f000212814e830864852519d0000508a1108000848542020010682b52ba0c21921ca309cbc000299849400029900000a59400041c3092800050c3092d8a3001430c840020b0470e2ba108690011a33a0000a252020010482821f4210d200228c272f0000a58494000296420010382ce087d084348018c92800080867257e10c90a54b0100080c155cafc21921cc8e10df8432439520000296716087f08690011a2843f84348008a18a10fe10d200634840021215c95d06134294200021602001070aae574184d0e6505b060020a1b794139f8001030b9eb66c0040c302ebe78642808004042b8174175f3c72273e3a0010e326307a1efde0089240400214514307a1efde018a9000014b2a6000052b9f1d0008319a48307a1efde018c8230c1e87bf780a29288a08c307a1efde038c6304230c1e87bf781232850461fc3d0f7ef0246381cfc00085c15f820000814158400010182e0e7e0004260ac5180008041e16e88a518000878400004e890d3d13500000532000048429012ce880997112ce3920665444b3ea363309e99c09667a670660000259609d49a400004921b9e902595b9e906683d6cd8008515da4a28c000418b1e9d2d283d6cd800811452d2a4128c00043329c22e7ad9fb0014aa39695219994b3b4865c2594b3ac9e399e6f282475ef04848c36475ef1489ce1b23af78e4908c51765bfc6b01454a0218a2ecb7f8d6038c80628bb2dcb91ac0715e30c51765b972358123582d05d84f835de0008d85f06b96cfc0046c31789800004642b60600232154c529c00009918cf00004c8be0d7780022e17c1ae5b3f001170a434cd7c1ae5b3f001150ad818008a864609e14c04c278551e99b33c2e8d4cc80d1349089a8c14404a337c1aebe000a500000a59040022c5cf182881997c2082881955c208288299c60cb58328ba63065ac29986b28407eeb0488b23f75864986b647eeb14ae4f5b23f758e64fa697164087807c000e7a02ba3b2fa6971e41000040680ad8300101a02f8001cec0687e7cfe61511884f02d80c0049f02f8043f3e7f30a88c4508b00009d1a24200049a0a82e40c0049d02102f441f9f3f98544a2508b00009b1000013632100024b0400004cc2b601800998572060024d81000013f0eca20fcf9fcc2a271426c00026465b0030015a9302001310e53159441f9f3f98545233a600002b68040027c57d4bd040f9e5e302822c74a7d60267000026c66b6418009b19810009b1d2ab2809a420004820ae40c0049103a98a4ac9e99a9d679d3013273c65c09a420004a42b9030012240d1a58a58000049c2b6be59a80000289000024a16ede58099e43b7fa34333bff1609421dbfb0cce2732d80600279c5c818009741ae4525cc0c004d23b05c9ab9818009da582e4d80f72693e467f204a9233f90265b060020e81e220f0618a51000041b02b6030012a2b6030012782b6030012d0ad0fd850492d830010640800012628000049a0800012b09947ec286505c0ad80c004888000052ad80c004960ad80c004a4263947ec28a66c947ed4b652a971947ed4b6732a2e6ee24005410325cdcc4800a820400009557836f6a5b3996c060024305683c56896c180081a04824e61c50c9000009e56c060025e130939871452a6b64c0040902893c24e61c51cc08a12660e5004609cc3d2d9493f449cc3d2d9ca8cf07a5df54cb2387d44896c1800874120000090840e1f51240000279138387d4ca6b64c004320c393ce0e1f55349c10009d9810009da2b628387d5ccfe9747d4c93d4a5d1f552a8e5d4a5d1f573298d252e8fab9bc1cb138000012d0aca1130000a2500000958483bc5428600014b4040025213e47bcd9670e6b95b387026421c7cbaea961130000a65cade46a263ef66a25b7decd4cc6b1a6a2586dac69a998cf294c1000924f4ea7b571aba1efccc4d944e86ca592f8db544c732be1b09cb797b6330af31b097c1ebcc6c66b82180e148409f14420000049c24f8a58000027c58739a7cd40000144800009d100000a11779a7c09de691341991a54902576f34a920cc4d3618129d539a6c306605c39a47beae3812a5f571c098831b6898c18db4985906361294fb20c6c66618a508e18ad125e18ad27e3d08504a1eb3d0850cd01ab680b901701ab68100007ee056c3000fdc0c0c5d43aca4118241d03c8003f502b81e8cb50d6011080001110be1800089c17c300011d82f82d998008ec1810007e60477e1e8cb50d60311000023c40001128200008e415b030011c82f2000fc40c4e7e1e8cb50d607120000468be1800088c17c300011b82f82d998008dc1810007de06049cfc3d196a1ac122b6006002b600036980a07049978746aa0ec00b1921c1265e1d1aa8350a0347e0b66600231056c0c004620ad86001f481918670c18933ee0b62cfc30001168200008b415a9ff01b1665816c0c004560bc8003e303078a13e180008a417c16ccc004520c08003e103078a2a22100089c14c1e29464f8780009b1c7c25900089419dd23cd4000026469193e1f000144c42001118327a47813019691e0cd73d4f0251a7cf53c19a151e692a2654f0257a74ca9e7ea67c30001150be0b6660022a18100079a04776942000044c2b6060022618082b4122749fc0008885d27ad9d80088864100088863817c10568a491f0c000478be0b6660023c64e7c3a0011e32705f0415a3952000029634a0000a5749fc0008d1749eb676002346410008d19d240be082b473518c1f84234008ac3a286307e108d00636c00c0055280006a5018143183f08489b051894707e1091122251e93f80011af8600023568a383f084b8a8319607c0007e41790007e419aca100002290420810007dc15cd651000022704000097844204001f5066b29630b22dada8000028900000a1129965609d2a02000014c84cb2d7a66425898b897ac14996262e660000f482a38e754634a90001e70535d8e39d518f310328d79a48c8c77812d0e030f518ef066d86001fe11ea31fa31a65b0c003f42a35c2e2480003ec2998d70b994a9d98d70ba9a0b658007b864618e048a12a000f50b2c718638324b33c71863852863e78e30c70e661c39a1460003e8a23238e048a30001ec656c8e383248e3ad91c70a5400800a54d8e3ad91c70e600036b0223ad93c19498eb64f0a693ca05b03d1b9ed049000004320a85b3c12138000042e0a6616cf0c8a4400049432080085414d8d985b3c525220002461624100109836f8d985b3c729000009084000110830453c3642dbc011800011f0a29ed9f216de018c2230000ad800011d0a29e1b3f0ede018d3c35c3f0ede028c832f17b90b6f004559ef17b90b6f00c600002496abc574f0ba95fbc574f0bb993bd6d110994f758249f69a7bac3287a7a69eeb14c065a69eeb1cd097fbac32439492ff758a549492ff758a65a4a14420021c5d1fe968b057fd20924d1ebfe90ca752050f5ff48a642affdcc5925d86bff731a592b86bff731e68d941373650941951b688810aa36124984c2a8d8ca82898551b29eb25a42a834d023258552962c9186154a58d284b0c2a94b1e6905041540615108d041256030a88c6606cb79b0910e1f2de6c64a48f1104dc3af1b4b103c50524788826e1d78da588010d8a48f1104dc3af1b4bf040c32e1104dc3af1b4b97068896fc2209b875e36972e0f124e78441370ebc6d2e5c010a6a43c2209b875e36972e00863a4500d2b0080030630025600b0094803cc04000393809d214039380cc0bb01f304e7e00043902eb841000004370331000012f0b9f80010d40c9e291d214038e80ad80300144a0001a3a0170484b3cd71b015b0e901a80a53a400a0294e9140346c0274801405142715653c04c00038c809d228068c8051865447a254a000014108332a23d336095112ae6528c26e7bf0002b6122800056ca708b9efc000ada80200144b3332a2255d4f0d665444abb9a5184dcffc000a261250000a2653845cffc000a2504bb8ccaba94a309b9eb61d3fb5014b092d874a8d4052ca708b9eb61d3fb5014ab61d2035014a1d977199577336ca3af33ea95ae51d799f5cc000383809d2280683804e65743125c1404e91403414030b32ba18b3f332ee25c69a4030173794508b9fe00049c308b9eb67b001270c22e7f80012040cae3ded24000024a15b018009284000097c192c6bc12a4000052ca9800014b08b9fe00048c308b9eb67b001230c22e7f80012e83384a35e09a1173fc00090861173d6cf60024219082489065262d801800a912189020012e2793c20922429844810009513a400501523019e1049121cca908b9f7c000ae61173e9e800498ca908b9e74df0a02b91d8c38412448732a422e7df0002a9845cfa7a0012232a422e79d37c280aa65a78410c5121cfe9e1049fc90e633c209bd921cf0416ed105c11a1173fc00092c165c4e108b9fe0004920dca53c0000a1120000091c19a43a40050154d11d0b1d200280ad40436de90a01cf8100036f80a41b00b6420ea98aa500000a64e900280a668a98b21d20050144a6e36d7bfee73099862880b5ddd10084cd48a48c1d026a90254a000014227480140508d1026a9026c3a400a0299409a346c651e3209a346ca7a400a02952035413468d9cc748500e1408001b1405201353808ca634413538094c644210ce38020232d80c004a8d108f768972060024c4741248ee1925c81800911a0c60924771ca45c943078cb14d254588f19639845cf5b3d80095845cff0002564b19f1e32c730e1e3c658644812c78f1963923db8563ce32c01152dc2b1e7196008d30479851b8a8994e00004d8c67800026c675156c00c0056c0006a10194f00002961484fd4de914034f80cc33ee3d1309f712ae660cee85c1957734a2292d80300144a0001a5c0441212d1356c3a406a0294e900280a53a4500d2a0274801405389ca72a20263a4500d26028c32a63d12a500000a310bca98f4cc8254c4ab9950040029595795312aea612f2332aea5b97919957733a000764000764e9140343809c6307f3e634ba000724000724e914034280c2bc60fe7cc79f17183f1905442345e5011d22806fe049b5ed021b1d96ef1904c765bbc642880000de40c602c62000024f056c060024f04000ddc08000128408ca53c0000a2521130000a71e2416c060024d07c1834a6b660c0052ad8030014b08ad8630014a2b600c00528ad803001470800012582b600c005342b24c2d08ad863001462b600c00518a000012482b600c0052c33324550c2000014ab603001238225c93610915a36d508ad86300144ad8030014484568d84d04b68d84cc62d80c004bc220038a94d800015b0000051200004b43102c1cda50000256103830e04c903acdb58d32b361300001250ace92a000024612ada5b36b0d361321123d554b29e0000528000053343d563e5d752f2351304bd754af225d44d37912ea6698013288434174994800004f8800009d858aaa213094a6200027469380800a11ca59554426333a600002b68200026c68010014cce980000aa67a5347442653410001323400800a257a514f4426533800013cca7800014b659c2613155bd44c654800013e28b2e49b51688a4000026c70d115500200289a400009917d8744de02fa88098f1a8db548d46db51258a59310001362b92c55134c40004c8caf2cdd612c04c00002692a659a9880009d72d2580990b2cd2602c629606525ae2c62960a776314b0332d80c00498b030b1d12e40c004888ee163a4b9030012cdc2c75529a10b126e60c004acb4aaa221634c152d89223c1ed152d8d2507b454b634a4645c3da2a5b1e606e1da0aac884654a68c7682ab223184a0014e9d0095821af4d2a4054e00c10d7a695204dc00001a1f005540160f304774920441000041a80ad8300106a020006874010000829804071428470000928541cf3000246813405b060020cc04780600e28a115b3180091856c0600246173d6c3600245815b018009160400020c4056c0600243405641043812508e000121080001210b9e6000489020000489028b60c00417808000121602230410e0ca115b318009715b0180097173d6c3600243815b0180090e04000029400020b4056c0600242404471820870a6844c000289421d230002428184b0000951748c10559b294a708ad9e30014b29ad9830014b29ad9830014cca6e7ad99b0014cba6b61b00120c0c26b6630012634b1820ab3653239e1800144ba460004810309600012231b1c10559b394a6b660c0052ca6e7ad99b0014ae9ad86c004be0c26b6630012cc245b38422c6c0465b018009741000025d04e1d1410559b395b0180096c1000025b0681d1410559b399cf5b0d80096415b01800964170000081f015b018009760627139e60004ae0800012b8200004942b60c0040e808c9873d6c3600255056c06002550400009184000206c056c060025b811b454a940000ad91d33000253066080048431a9f69b3a660004a20d64db404c0000144c440020540549d26d0133040024c6127ef102647886a4d73c3000295c6b0d481300d18504a02b0d1850cce00d9444712800024a1743652000013c800009d173c60004e8ca000091865f1b6a6900002421a2200100603072be1b09e55448d8cd280002546391b693a4bc8d84a4f2f2363346a36d238a751b094eea49328a24811a879c5b19143c30f38b6724898a38416516c04529c22b678c0052a59c51c20b28b6063451c3f0b28b6062e871470fc2a8716c1c684700009285406079c508e000123080001230d0000048209ca1130000a670000097856c1800846046f154286000144d010009685f91ef361430000a5a2c778099cf38735479c39b000012508d65273e4c360024617c02d6d4c10009085d7304ac1301228803f9204964810009317c8c1fc90650000051320400244663183f9214e2e8a0fe487337c307f2429798be183f921cd200d94508b00009d1a24400049c2f86ca508b00009b10000136392200024a197c6daa24000091867195f0d84e56414d8ccb94ea3612a4a751b09a371b69201fd2ed4ca8100014ab8287f4bb55303b68576aa570e1f60511550230eaed44888ceaed4c9441658ceaed5ca04229431db9502350b60c0040a0836514810009311d5a36d240000488c02d1b6a0f9a361290200124d4b5a3613f163dd39854c3131092c520000132308b000099192c55088c0002b5268000279a4ab2cda200009a6167b4b0133800013b384780004ecc632c04d04cb34b2684cb350000051287125809a58492c0cd12ce204b21c4b388331f0003875120b3020038751212a0000023881018e070eaa45c39e300026f05e0000046f02080210c7038757251930000512843a6300026d06640002746608008da05d565043380c2a831464c00014a000014a000014cb9e180014cba6300026b066400026c6608008d6069565043380c2a83191cf0c000a25d3180013483320001323499448129e40000916062a9265120cc00002650600594481298c1a01651204d19600009b161cf18001390c82c91d318001370c678000264633b8aa58c98000295d318001350c6780002798afb9b46580002695ce5820026960fb9ae98c000988633c00013ae50f7013113114a70000279871d89aa70000269748ec409ea4115883348d89a49a58f10254a58f102673c60004c89d1a2939e300027939c69aa8e59c6813d3180013af94c63409a87a733da58000026c55ae4f04a899c65b5c9e19cb6a744f14c670bc9e19668e70bccaa5cd033ca4da953dafd6ca1e09888afa2da400002798cb00004f2ad7a2c253c4b6bd16332da19c9653227d0b0924788c9f42c65cf0c000a57186327d0b2984648672594a44319219c967300e28a89020023618c861cd2c000013632040046432f0c3812a268396f0c3833cb7d2c8e14c7929218706549292187066210be8e0494d00004f29958be8e0ca69a4abac5f470a6aeb1636470e6854e91c192ad153a470a594f68a9d2387306ca14336513837236d240000135091251f23612a594f000029400004cc2000014cd147c8d84c00002621440c3c8d8ca72a00013e2b51830f2365321139500009d19b8cb5a6c6529e000052ca7800014ccc80004d8ca4f196b4d94cee30495a6ca5471824ad365338cbfed36529900009d7439eba7a53819c78e3310cb031c7992400001322d3160638f52a552a62c0c71ee63d3d65818e3dca94f5960638f7370960638f5249f184b031c7b9474412c0671e08cb60c004020840304b80c0043c239849b8942e529e00005128b80c004242c4f22a54c0000a58c29c00026213e47e4da25a66a5c9e54c04c9c96d303324e01776a53c0000a5959c13704d256db825ecf29e2f714d118a4794d19aa5a68cd86812822282021213801df141012913108bb9fe50804044800004c8c22c000264614bb9fe508040c5088c0002b647828a5dcff284020a312514bb9f63284020e32e218286682e49a48f1296480973c3000295c5d94b240cc252c3050ca43b2961828a6a1e755139e6000498b8d975d24000024444ac8d44a95cf300025911cac8d4ccc72bee49c2a5492bee49c2a627f5d140243da8929b9490f6a650ae5243daa985965243dab987df89e240983ddf89ea41440b80b03c8767a278221000022f056c0c0045e0800022a8105a8f21d9e89e288b38382210008b415cd96a3c8767a278e2400002698cb00004e8c64b6618009d18cb00004ca0c8200115823b36cb51e43b3d13c914e800009b15b00c004d88000098c188400229067366cb51e43b3d13c91885b00c004c8c4200113831fb2d4790ecf44f244a32c00013cc64b6618009e6410008941867d954721b1e08f0b1530200134ae3867d954721b1e08f0d19810009d8e4cbecaa390d8f047878c4465800027219040023e15d0aa3c8767a278a2400002798840023a1950551e43b3d13c714d3465800026a19040023618354154790ecf44f246725b30c004eae1820c451c86c7823c2c6223688b84946536618009e57356d117195194d9860026993eada22e533a273676d1173980db445c6488c36d1172948870c3d956170119968c3d95617031a1ef9a2e3243b19ef9a2e52a58cf7cd17298e0184a0b988000091848394e000090866020027995de2a9c00012e330100134d67bcde72ef01300001262cd949206e8db5f018000a57a85d0d84c945889b09632c44d8cda9144bd48a443a2a4d53323c4a8a902654508e0cca88d1b198c5fa4095cbe2fd20ccb6060023c7811e7e84b886002344723cfd12e218008b19157a1d82398778e249383455e87608e61de48a53c0000a59570c10ad0d813303f858c7a6788ad0d813303f858a486788ad0d813303f868c743b046924778a213fcf43b046924778e226d67a1d8234923bc91242184cd25a1b027248fe162a57c060002996210cd25a1b027248fe1a3133470e86c09c923f868a219a38743604e491fc3c623359ef411a491de48b1086692d78351a47f0b18c02260176020001c44056c6001c4406c09cfc00080c11816c6001c3c05d018609cf5b3600201056c180080410001c34056c1800836056438a139f80010f0800043c2b63000e160220000106408421cd139eb66c004342b60c00434200038480800012e2b60c00417021f847024a5184d6cf1800a261250000a26538456cf1800a2516c18008584000216121c80038380bc4afc238329461373d6cfd800a5849cf5c000a594e1173d6cfd800a573c3000295cf5b3600212173f000212173c30002997a000e0a02e34cafc2385339eb66c0041c2e7e00041c2f4001c0c064657db1470a5d0c00082857018008285572bed8a3873366e5b3e0020616c9dc001030b62e5b3e0020616c1dc001030ad83001030800040c2257e1f4914b9eb66c004042e7e000404346b96ff800808606995f7c48a674300021c60b67000eec0ba86b361227456cd8008518c000ee40c9d30d66c6491d0c00083182d9c003b702a5a61acd94a9000014b2a6000052ba2b66c00408c600076a06689530d66ca640c74c359b394e4001d881782823241e8728b60e3411920f4390dad848c0003ad02902d830010d82f704b63000eac0800040e08c2900001d481000081415b06002170462108ad9c003a7031100080c17b962930000027c62b67000e940c440020105ad966a9388000a1192925b4b013494b84b0335271000144cd6ce001cf81929ee9606796ce001ce8101ca7ba582985adde04a88000275b1fb5bbc1980000965e8003970290ead3480000925e800395022976d02596976d06673e0cd8008517daca288800418b9e7d6d2473e0cd80081152ceac1294e1173d6cfd800a588800432a396756199c800389024a1a3ac329828347586672d9c00385029b2827a000e0c0b10ed361211e1d90ed36522c118ec8769b3920000134bd00077411b18f91b46c04538001db05ad6d8c7c8da360632d8c7c8faf2248312450c7c8faf2248514d2418f91f5e4490a36815fae828080042c23c38a12e0714421268734928618cd0e04a95cf0c000a31627e3343833218cd2f7865cf0c000a52fc6697bc5308cd2ef9e296e334bbe78e6939461e20014b098cd7a48653b5f1c0927386d7c7065490daf8e0cc1b28275b4db42b69b6898784ad36124e78c000991717c95a6c65000009e44ef92b4d94c7a77c93299b398e5cd26666c046097f6b632504f92fed1553952be4bfb4554e660ffae8085000d7ff532040001e181035c35ffd5c82f81bec771dfea8110960000047a0bd8ee3bfd50222000024905cf18001350a8049b1dc77faa0c490874c60004cc2c3a7526c771dfea85152b9e180014a000014cba63000262100000a11a4ea4d8ee3bfd50a33a6300027c7203e26b9e300027457378c8009d136878809a4f0000978601de6a73c3000289474c60004c8c0fa4d75030002951311e90132e6e1900134808f4809659411ff14a9b87344a44000009d128d45aa6612c62209a44b183921994b2e1c914c9828ecea4ca9051d9d49992345a4f835cb67e0022e111114412da3444510cc7858a28608e2c09261ca08e2c1949472ca08e2c29a5063047161cc9d1c11c5853c6e8e08e2c39a9491604a28e52458331848007d7c24003ec04003eae12001f62ed9afcc8499b281029a6c2410c002c8a69b2909c128c20e4ad360222000024a1e11841c95a6c044908892569af89400052be2500014cbcc64ad02640906a412c23241a90cce7b00022a1090e9412b51921dda95322520cd2866a90c094a4e6a90c1994624d11e4624d28d464812a24a6a3241994d46fd229985a49427c1ae5b3f001122c72c9689d6592d26b2528904be4e4a5121986e4b425893648244126c90492c1c49b2432a0389364866d4800ff000f011c95cc802000669c013a4a019a700400187e8019482392ba9008e9280669401f5004b8012423ca413a6e188080019a3004e90a01de6013a42807254013a3bc23ca413a6e38811d2500cd08020003bc40256000003926009973f89ca4179705882000667c013a42807778040002052013a428072440137f2e7f139482f2e0f10a0f744e9f0a024681741400091a061173ce9f0a0246813403a4280776804000776804a802ebf973f89ca417970042283dd13a5e1404e8ba0500027461173ce9785013a3414107ba474f850122c0ba4a00048b02cf663afe5cfe272905e5c050941ee89d2f0a026c5d02800136308b9e74bc2809b1000013620000263058d06001318307ba474f85012240ba4a00048902fec54c680c002b6608002610720f74ce978501322e994000991a3a5f66d3040013f0a41ee99d2f0a027974ca0004f2f293880990b013a42807214010001c850040329388199c00009d866c6c30009d860f74ce9785013ae9940009d794fac04cf8a80009b162418d06001390c1ee91d3e1404be0ba4a0004be0f9e2924c10004dc2f9a800099167573cd52b1a060014b304001350be6a000279a3ab9e6c00004b20b2613c04a6080026217cd40004ee74984f0333a0a0004aa0911a0679a507ba274f8501298308b9e74bc2809e61a504f0129d050002510400004d2b3ca09e0679e505dc429a02bb70490eca0aedc32a59415db866505345247c4a0002845d183ce93c280a1122604002661774734d52be2500014cba3079d2785014c8000053308b9e749e140533302001310d1d1cd36c4c668094e8a0ce4c66819b1d2500025a1c1c668095420000a255eb0e3340cf2610e33414cf800659c0161b639a065250db1cd05341ee89d2f0a02745d0280013a308b9e74bc2809d1a20f748e9f0a0246174940009187173569641ee99d2f0a026c5d328001362ad6ae6a12a2683dd33a5e1404c8ba6500026474f6ae6a337a73dd5cd4a6c4c6b9a8cba4280712c010001c4b0046318bd95d4e60000259408bd95d4a486ce304bb15a804508e304bb15a80c663430009687400018538012403a4280710c01189810648300095865000c29400bf3914800004c8800009f17c540004c8b2418004a432800614600739153400013cd3200013a294d9dc9b34000134cc80004d8db9b790267000c27400e0d1f204d8c906001210e36e4d29900009a518db935494c38009519900009dc69be409a074d40327e00c32e4d247e0e36790654af89400052d3071b3c83360418d9e42959c10636790e67c68000968543419000c22c00816513e540004ac32400024611d7e16d27ca800094864800048435f85b532000024e121f000c9780314abf0b09f8d0001250c600192d005f153a8458cfc4500015af8d0001230be228000aa5f15761858cc55368c58cc903a6a019270062d5466c58cc22e79d23c280ad6b55dced8b29e6abd95b16533fa2da27c25e8b09284bd1612e06897a2c664fff4c26444194fff4c2a4a64000279548653ffd30b94daf0451f79e90418d7be128fbcf4821466e1a17ffa61724d21817fe4820452921817fe4820c67c680009284850f82d0038062c4f7461e00048c2e828001230800012cba0a0004ba0ba0c6ae0012e82e8280012ac0ba0a00048280ae4f149f1a0002421000024900002421000025b058d0c0025b0400009520400009030149e79af7461e0004b8ba0a0004b8800012ae8280012c82e831ab8004b20ba0a0004a702e82800120203372679b3a0a0004a8d108b9e74f85012b8308b9ec69d3f9404ae0c22e79d3e1404a50308b9e74f85012fc0c58d144f7461e000498be34000498c1ee89d3e1404aa0c1ee8b1a74fe5012a8307ba274f850128c0c1ee89d3e1404bd02fb0c69a48e8280012220000488c22e79d3e1404a60c22e7b1a74fe501298308b9e74f85012840c22e79d3e1404bb02e70c6812f7461e0004b2000014af8d00012cc1ee89d3e1404a20c1ee8b1a74fe501288307ba274f850127c0c1ee89d3e1404b903219c31a0ccf8d0001248000124800012782c6860012782a786134197ba30f000255d05000255d0500024d05d0635700093414fcf0c26853083a0a00049902e8280012cc0c66f28800009710000249058d0c002490563ded2200000951741400092a05d05000257816fc6bc12900000299845cf3a7c28093183dd13a7c280926060f744e9f0a02568193a5f8d786600000a261173ce9f0a02445834bf1af14d18afc6bc533e5187800124c63f082bc329a00012afb6bf082bc537107ba274f85012240c1ee89d3e1404a302f8777b45800004a8b1cede0929c00009a670000498b2c239dbc329c00009d93dd38370002b9b5c239dbc53000012cb0453b786494608a76f14a500004ac5c248ea219a04ea209140be09d4452489a505f04ea2394a6f7461f80014a967141f84ec4011a2821e84ec40116471410f42762018d20e8280012782c8345100001270883a0a00049a0c1a293e2500014220000494242d234d4000014ca422e79d3e1404920c22e79d3e14048303150d23409f89400051307ba274f8501238307ba274f85012040bd830d23419845cf3a7c28097183dd13a7c2809141828693f686683dd13a7c28097417ba4ede09507ba274f85012d82e7a4ede19c4e3a176f14c00004b2818934a1173ce9f0a02561845cf3a7c28095418a9419204a0f744e9f0a0252183dd13a7c28094c17b9e506483370f13a126ae0012a2c9963a126ae0012633d8aa9381000a26912fb369381000a59287b809800009242f966be66f7c5666048a207044812508b9e74f850124c22e79d3e1404bc311d1c1120ca0f744e9f0a02560f744e9f0a025a179a5d1c11214cbb14b048a8650c17629629200001362c6830009b1abd2da9d3000015b3e228000aa5318e5bc2c13ca1d6161998d0180056b96b062c3330a9f9609a814b6964dda08582500000512e1b410b0ce10e9042c532b417e5865221b417e58a64f4a21d7a52af4f5a9d3000015b23dcbe9e84f287c9e8cf292cde8cc0802c03300c826be8273ce9c28087c173d8d3a7ca021f05cf3a70a0202405cf3a70a020c40614d7425732158000043a0b1a60010e82000100e02000105e030b54d74257722940001290c2580004a42e79d385010d82e7b1a74f9404360b9e74e14040280b9e74e14041680c2d535d095dc939e74e140401808000401809d214039f808000e7e0384a2eade826e08a750e9c28080101a200040080b3eca2eade826e18f50e9c2808541a200042a0f2eca2eade826e28d092800051280000484329c22e79d3f850142329c22e7b1a74ff940508b9f13a78a02130653845cf3a7f0a029466c516a9b38bb9461397800052c67400014b3800025c65184dcf3a7f0a02999461373d8d3a7fca029973e674f1404220ca309b9e74fe140518c6a4517569c170469400012a338302bab4e0b82284b00009318100041a080000532961815d5a705c319cf3a70a020b0400020b060b69c004160928ba856705c1142580004b302000824100000a521145d42b382e18d37434000925d050002498200040e0c18d700081c1428b57517529400012b220008141639c516aea2ee673ce9c28080c173d8d3a7ca02030661511d2140393808000e4e0341c2a48e99d385010a40cd00021481661261d52b1a060014ae99d3850109c0cd00021381a61261db0a4842250c4524213388bdc6530b988e24b2849cf3a6e1404f30939e74dc2809d184ee2a0000134800009b14a7b9b531a602666c45252589a9ad6c4da240010cbfe5283f3fda8d3f24caccc58137e1d04d039e74e1404310309bf0e8430000022b05cf3a70a0217818daf42244000101408000e020385b5e84494d0002018166f5b5e84ca680010040d37adaf4266e1418add169000009d12000004cc289364412a6646894936443344894936ed5299493614594c4947ba2195080004eae3e4a3dd114cc3ca2092184a1e510ca8251549099800011e2513a4224a680008d15c7d13a426534000458d23e89d21330000e84091e288e90a01c02010dc79a4e99d385010240ce001963006680010240aeabb9e04ba674e1404070338006584019a000407034aaee78133da50983b4a264b3b5a5336568250000124897365686720019550044b9f6163310745b0e8a1173ce9f0a02594d28b21124e72ca2c84cbe4f2ca2c854cba5908911d1ce96426499473a590a94328a39d08242046540b2da0a4203d8a586426343000951a000193f00403d8a58644c906001263280064f40155a41ec52c524c906001223280064ec01a0a907b14b1cb1a03000ad9141120ec55802331a1800492c2504483b046b00c71a18004a9282241d8bd680c66400326600807b17f2ca4509d83d8bf967251edfc213e5808a8a29edfc213e5818c53dbf85377cb0519832b6586428b74195b2c5228495d0656cb1c92328ae84adac01152b18a2ba12b6b00c65b2821f4256d6018ae1c5043e84adac0519bd2820f4a10de77ad13b677a12529e00005128431c76cef46529e000052800005280000532c681800533471db3bd199c20db3bd29659e106d9de9cc639c59de94be3e31c5f8e88b06300032c4027446be80b501d000caf008e86d915cc8100007e605d000cad00c20525b0db22bb904f0125b0db22bb909f0600024e170000654804000116825e4ec7b2370444f930001250ca0003ed03280065380478a793b1ec8dc3127c98000918650001f581940032940339600041903aa29e4ec7b23714539600041702000105c0b1a03000ad9015514f2763d91b8e35514f2763c828dc9183dd3a498def800548c1eea4e4c6f7c002a467c18d0d800548b1a03000a914c682aa29e4ec7b0e9b9238d0180056b0a8a2d3e4d8ec0f2e0b1a2853c9b1f963cb82c6aa2a60926e08cf83000124b19551512c13704600aa8a784b04dc319f0001ec817c9a2e244470c78f268b992849cfb80013cc24e7dc0009d1849cf636f8004e8cecb8f268ba94000026900001362c6830009b174cb8f268bb98328a8b2685c11b18d060013cb7d1e4d1752530400134b2cafa3c9a2ee53040013b4b2be8f268bb986714e5345d4917714e5345dcb615d8a65342e08de10784f8600023a17c5e28b8000046c2d1af34800004e8be180008c85c31de04b1a03000ad904f0c77833133c2382c664689e18cd10a9b270434c0b30408d93821a60f4820463b8df3c092c9c9637cf06552327c3e00028973cb1be7853832cb1be7873495145f3c297b3ca8a2f9e1ccf29421b9395a2948c94a0924650c1753998b862a4000052ca9800014b369060ba9ccc5c319846182ea733171452519411860ba9ccc5c71f060846182ea7331724634e187f0ba9ccc5c718466fa12081f19be8c84b919f19be948a6319f19be9c92490d10cf19bd008a9653c0000a5a21a219e337a01190ff10cf19bd018a62087f88678cde8146087f8aeb78cde81c638100030e402709414200186e01754385a1383b6184122000024a1840030cc031db6184324c6818005128409ddb618452ca01800529f173bb6c308e613bb6c2a8b39443b39685516732324eedb0fe85ca958d03000a5891dd682f80811a1c1db417c0408a6a48e0eda0be020c60247076d6cbf010a33e464c308644448e3261845240000279538e38c98611ca6998430fe1082045d138dd0861fc2115b08ba29198fe30408ba21125cf8fe30408ba231527c7f182045d118c73808e92806068061006040001ef8118279d3500c09008e613ce9a8060380490262740a0004e8d0300c91d328001362cdac552b1a060014ae994000991a6d62ce9940009e705d66a94c45ac04cc452cf83331a0c0026c5852ca48c983000991654e96d52b1a060014ac9830009e6953a5b664c18004d341942c12d57832858666a072da58a7032c1284b381961996703575298d6ec32c3296fd6ec32c5365160e9854800004d319600009b18c9d0e800136319600009c8514b98753a00002645d028001322000026e19c7e61db1d0280013cce6c3a519600009a632743a0004d323cc42253200013ac8842c4465800027c5d51b134800004f3018e3c4194d3465800026c6460c71e214d200004ec2c60c62bb887349311498a0b1025363141620cd1a9f3491d1a9f3529be3d00014b29bdd187e00052d2b53e6d01cdf0258cb03986365322f7c3a2bbb74224b06edd0894cdfeedd099c2ffbb742a649cef65a94f000029654f6e64131ed92a49596dc80cc4d7d020000fdc0b1ac001fb8166fe257320b2004a66fe257721040c89ba66df84dc311000012f0b1a18004bc3024dd336fc26e2894a78000144a1143d0003ef02e0c4126e99b7e13714529be1b00014af80c0005280000532f80c000518be0c68d800518c10003ed02f80c0005142369024dd336fc26e38d369ba66df84dc317a0007d2053426e99b7e13714646340c002897a0007ce05049a85336fc26e38be0300014af831a360014b04000f940a8691e04c000048420001f181c7adae001f18122db5aa80200144d20000971a40007c20615d2cb4130374b2d0cd04000f740b1166fa84a94c659bea333e0003d902f6378003d90289b2b5410003d702c50a64a09820007aa05436a594334562888e20958a4f8180009e5f0300013a2f72559a800004d2000026c54e4ab0261ce49b3c1997bb5a4c497b6825424bdb41328b95a4c44854a095392152866e02058196150800011a2f8600023e17c18dd80047c2f86000229046c90c4224400008b100004742c68c0023a1000044e0a06324310a920000448be180008d85f063760011b0be1800089414f831921885cbe0c6ec0023216346001190c8d077c2324600408f7c2325e130418f7c23272090418d2d61d0a255b484c88f03192ada42e488430464d5a00811493450c1193568020c606524f9e14d2327c3e000296327c1e000295a2f9e04c7c91e79e0cba491e79e14d6d284ca0ed688c1dad25c040ad04a90102b413594a1329395a25272b492487129412a594f00002954e3894a199023894a1949452823894a29fc60823894a39e50677c94a39bdf87408df8741331f3bd09909c63e77a1522e3418a31f3bd0a92000013a24000009d85068c7cef42e5249143063ccf0102328617a799e020c60ca7973ccf0102311831f397808115040004eae043063e72f01063318ebb77a172587c60c7bede0204544cda1831efb780831f74084b14a184448a08b1bd3096294308891411629a69a612c528611122823474d30965830e8d228234621096285ec611122822c49cf9b478004f2c82096285ec6111228234539f368f0009a6682096285ec611122823c67468b612c50bd8c22245040430258a115b184448a08d122c258a115b184448a08f14b9cb09628456c61112282021ac45b09628456c6111228206195c026008730087c00f7010000e1d00cd017022e000003e580ab00e38200008150173f0002054040003e4808000414809fe509cf3000245812c0e4027ffb4508b00009841081e0000624804000096e044affe092844c000289461d230002438130765e57ff0ca1130000a500000a500000a1173c30002845d230002428100000a0868cbcaffe19b1cf0c000a67126caffe29403126caffe39a324d95917f1ccd93ce000974140000131824b2e57ff14a8080014b48001c0e0197dcb2e57ff1cc4b2e57ef3c7284d80004f8aeecb595f79e008ce78600050890e9180012a83550657ff14ba8180014cc8cc1950657ff1cf503000289cf9aa12bff002391c551c0ccd938e00093410000133083471c04b0ee68e3819889dca53400013c8f7feed4d00004d36aff6e0994ad995b8668e7bb4a54773b82548ee770cc4183c8b2939e300027973c60004c42e59c2da9a6000013e2679c16133800013a39386462c6673c60004d8b9430b69219430584a95cf180013c98e50c1633395f462c65e572be8c594c618b6948c6062c254acf1818b198f3c6062ca6d038000020481649251000012b0f0000048a08000407030bec48248000094871c65f62432844600015b000009b151c65f624534860007ea0670c000fd40ca18001fa818c30003f50308000802056557f24334226000144a000009e4c65f204914a90003a080ca30a7800052b6bf197c8124734860007de0670c000fbc0ca18001f7818c30003ef02e557d04914a4d2d9424864b2d32a1243294b4ca84914cb4ca7c124732a4b6509229403025da4b65092399a592d12852920929c000e5a02daec29490ca9c000e5603737614a48a66e20bb0a5247300004060c3325a2769924124a1b4c921952000721016e861b4c9229a11c00024211013d44442580004b8baf74fd2000013cb9e300027984b0000951b9ee0f129880009a6a5973dc1e66ca7c7b83d4d49dc1e249569277079952d24ee0f3332354fd14a38001fd061ed43c4938cf6a1e654ac719ed43d4d1638cf6a1ee60000fa82a0709412661285c35f8001f1059bec209142580004a8c3ba6fb0864b212c00024c5ef74df6114a89000024468acb7bb6bb08e62653c903da8581193071fad76a160451438e3aced42c08ca18001e30630c000f18304000f1838974f443221a541283a8d69d080001130b9ec0008986f269489139e300026c580000fb0887934a4c93a630002645199187934a54ba63000279a4f0003dc2000014bbd461e4d2973615187934a5cbbdc588591470906335d8001e2150f38b6a54935d8001fc4bf0f38b6a5ca2617db62da97355cd29121285734a4c8a35985734a549255ecc2b9a52e5d7b215da09023740d59409e03d17bac241000041a08416117bac642000047c2e00001f704bf08bdd6522e0000092852d17e117bace4800004e890000048c2e28fc22ecb008a48b2a28fc22ecb018c5451f9765d96051ca8a3f4dcbb2c0a318a3f08bdeac062a040009da4000ee82fa1451f845ef56051922f8f04922628be3c329b6e28be3c533d315a24fd214124fafbf4850ca95f7e90a1998f094272f0b44c709684124fd3c25a10ca94ae784b4229e5ae78c94229a652823bca5080003c898f95a2498e94124898a63a50cb15b8a63a514c695023e6dea448266dea4484071b7a9322545471b7a95259355471b7a972984aaaa71af0902315554e36694490a30983538d7848116cccc1a9c6bc2418d03ab6808f416c7ac640a0ea82d8f59c82d03ec28a0002361223114524000464200008c85ee8c18dfc00259a7589a4f7460c6fe001248000124a8ceee204bdd1831bf8004a800012b48cb800028304539ddc4199335c56898afd614124000026450cafd61432a549cafd61453295facda9528e57eb36a5cc38fe3c8a192759dfc791452869e77f1e451cd078a153a3cd128cae9e049105195d3c1949292a32ba785332546305d3c398d95194364f0e608ca18a4cbfba8cbe8a52e685f5d0044401f0572f532010001a3c04e914034780b5c15cbd54808e90500f04082025c15cbd548135cc0010682d01d228068b010000ff82905aae1baea044135c74b14041609d205010582000689013a41403fa09cade5aae1baea14426b98002090400020904e91403438080007ec110175bcb55c375d43889ae3a58a020704e9028081c1000342809d20a01f90400009711dbade5aae1baea2449083a40a02050400020505c1cd3afd54385d6a02c5ae06000a56b818002996b8e9628080c16b980020305a6d9c101335c74b1404020b5cc0010082333a6b412be74d68663a40a021a1000086844e79884b16ce7988cd03a6500ddc08dd75146000dd40f129ed5f492074ca01b9819c2274f02809d172f61712a4000052ca9800014b180037102000026c66c97617133063ec2e65251ca0c7d85d4ec8c1063ec2ee64a0c68d217734eff171252b2f7f8b9956997bfc5d4c9c197bfc5dcc0006be05c559411d22806ba040003c42034d5848513a6500d6c0c286d869ab29134e994035902710db0d356725913a6500d5c0cdc43d8e62c022a0800051349280005130001aa810d6e21ec7316031a584001a981926b710f63abab028d0bb19a3d8e62c062eb16c668f63786581c61bf54087039de89049043d50e77aa428470000948640ae6fa8ce3a044509600012708ed5737d4671d06250960001250ce5800088c1b555737d4671d0a29d3000015b230000048c340835cbaab783342380004843088c0002bc69250f156f0a6111800056d183e9397e0002b98c1f49c9aeff00057349cb80009718c1f49cbf0001523183e9397e0002b46965d5306f0a69d25c0004a8c6ca1e2983787384a1c530bc0023cbaab09a14cd7018002b611c0002598397556ffc534baaa0dbf8e655cbaabbee299f0c000478b560cd11dc758604964e4b1d61832a9193e1f000144b9e58eb0c29c19658eb0c399ca8a358614bc9e5451ac30e670364a14600011509e49b2d1460001130cc4932092400004443449c78926432a594f000029400011e200001463471e24990ccc187124c8a524a06085174bd9d063ca30428ba5ece8518b8460a2e97b3a0c671e35bac8a51c78d6eb239b5365a137b696412271db4b219211c76d2c8a59118e3b69647378056027c069816400001ee8118283e80021707c20f0a040010a82f8600023a17c5e28b883e8002130400011b0b46bcd2000013a30200084417c30001190b863bc094e51a3e1f8000ad8cd400015b3a464f87e0002b6c0000f4c089e18ef066400008341989e18cb8c2982c113c31978b1398667863fd794e70431c5ef701192e37cf024b27258df3c19548c9f0f8000a25cf2c6f9e14e0cb2c6f9e1cce53557cf0a532794d55f3c39a04001090be67285c41f4001070b939da20000254604001050b7c94e0928ce8000289649e74d94040c28400007dc112be4a70ca34a0000a5651e74d940404318369640014c8eaf2be4a714ca57cdee714b61c57dbb455008d1ac93ce9eca02566d649e74f65012ad649e74b65012b06b24f3a7b280952897def194433ce091324f3a6ca02198e9c33ce192649e74d940412f54e19e714b59554c23a2a804615941483fc2e00001170b6228800009515242c4d2000024c71430e204a199618710672c30d21c5308612538651b0c35a70cd211e688fbf09e0493a5f84f0652a5a5f84f0a6c48a109c49a276dce48124a36b73920ca6cd373920cce69d7d020bd532e64114006897aa65dc84000088c1901870e2baa65c111000022104000093878031c38aea9970c49088bd80011f0c00c31c38aea9971454af8940005331200047430470c31c38aea9971c6037c670e2baa65c714e1be338715d532e48c0618e1c429aa65c717138618e1c429aa65c918f8c70e2b1a332e2893586387158d19971c55194b0c70e2b1a332e48ea39863862b304607058c30138a7ad0b63a5df229c16113f32c17947d54266359737929c6849b030602714f5a16c74bbe45383c2a8e83030602714f5a16c74bbe4538443d0ec1830138a7ad0b63a5df229c2619c8ac6feaa1331acb9bc94e24211c0461feb42d8e977c8a705844bfde0ac6feaa1331acb9bc94e3424d838e0230ff5a16c74bbe45383c288a0c1c00461feb42d8e977c8a70786352000e002380129632191ab0c0ac008560029632191ab0c86400c320024e0094b38d24323f618148013a4a0181480152ce3490c8fd8642e004e9280642e004ef0094b190c8d58604e004001813801bd0052c6432356190a801000642a004e0252ce3490c8fd8604a004e9280604a0054b38d24323f619098010001d76013a4a019098015811d2500c08c00ef00000c08c0089802d6528252ce3490c8fd860420054b190c80d588088054b190c8d5860420054b190c80d5886d01519fcad0b900e9280603e00400021ac0400180f8010000807804a17e50488000096e054b38d24323f6180e80152c64320356201a0152c6432356180e80152c6432035621a4049f85f9432519d00005128e6b1e7487940538b1c0a0014e2e7b1a7487940538f0a58c86406ac433808000402c02749403209002980000c8240084afc2fca2942728a9632191e1ab14b29c22a58c864786ac52ca708b9ac7a9671a48647ffec528ca708b1ca58c8647aeac528ca708b9ec6a9671a48647ffec528ca708a9632191e1ab14a2a58c86406ac40240200010ca02a59c692191fb0c81c00a9632191ab0c81c0080000511020acafc2fca39a53845cd63d4b38d24323fff628c6538458e52c64323d75628c653845cf6354b38d24323fff628c6538454b190c8f0d58a3152c64320356200e0100008630152ce3490c8fd8640a0054b190c8d58640a004f00257cf45f9472848a000154c98e7b1a7483ca02b96bc140015cb1ee69d20f280ae653845cd6514b38d24323fff62846538459452c64323d756284671f2bef8fca004653845cd6514b38d24323fff629994e116514b190c8f5d58a67c7e57df1f94018ce7b1a7483ca02b5af0500056b1ee69d20f280ad94e117359452ce3490c8fffd8a26538459452c64323d75628987fcafbe3f2803194e117358f52ce3490c8fffd8a57358f3a43ca0294dbf2bef8fca00c6849400029a1d052c6432035621f4040002164054b38d24323f618fd80152c643235618fd801140095f85f6459ca335000056c2450000a918861af050005589850be57c2fe45808c435e0a000a912f959285fc8b031a2fe564a17f22c146ae6b2b250bf9160e335e0a000ad60bf16081309140002b64851400028216c162378269c50f2c46f0cc2450000ad88e588de19851400028c70ff8b46f14c2450000ad89662782648efc5e278672bf8bc4f14c4ff1789e29a33a0000a514a04240206ad19d0000518800005280000518800005388000051c2d78500051c2000014f0d0b941af0a000a2854f1519a80002b64a0400050c2df2679bc5247809a04000538f0491e0264b4542eb5a6c868a92305869bdb468139af4d02645bcaa58552dedadfded6f44fbfbc6633ca8cd400015b237494f6e1490782702483c13235e14001422c7b9a748794050890e0c9a8b7e4a96126bd68002998498f734e95f280a661250000a661273d8d3a57ca0299849400028a11b366a2dfb34a708b5ea58c8647d6ac51329c22c7b9aa59c692191fffb144ca708a9632191e1ab144ca708b9ec6a9671a48647ffec51329c22a58c864786ac50c33a8b516fd94a309b5ea58c8647d6ac52ca309b1ee6a9671a48647ffec52ca309a9632191e1ab14b28c26e7b1aa59c692191fffb14b28c26a58c864786ac504317c65ec70329b21250000a717e64b0c0632a2684940002945b364b0c06534b33641243019cc9650c0612a0400052bfe72c284194c5b243018caa5b2430194c9192fb27d0672a2000052a3bd95ec9e81808d65ec9f4194b5e0a000ad63dcd3a41e5015b33672f64fa0ce67c4a456c9e81808eb4f5656c9e81818cd794001222c7b9a749e5012224120334b3fd1422d7a9632191d6ac4b308b1ee6a9671a48647ffb12cc22a58c86461ab12cc22e7b1aa59c692191ffec4b308a963219186ac4870277967fa4d79400124b1ee69d279404920000492e7b1a749e50124800012140b5a2c7e4a116bd4b190c8eb562561163dcd52ce3490c8fff62561152c643230d5895845cf6354b38d24323ffd8958454b190c8c356241819b22163f26638500094418801033f511868422a58c86461ab12f82ccfd4800004c420000276163828004ec308a963219186ac4ba0b391fea5b058e028005736296321901ab101202a58c8646ac318700240cbc87e4ce980000adb04a58b5fb39656ef2d7f4c22a58c86461ab12a8274940318100309630abf6679924d2f9366952965a099d72be3209b6f3fd249e2578fc94a708b5ea58c8647d6ac52c9e72578fd98cf0de3f653704186f0a68454b190c8c35624307032da049422a58c86461ab12082840065b4094bc329c22c6b9ea59c692191fffb14a000014c8b4196d066400cb7bd1979b832def4a6498065b47eca538458d73d4b38d24323fff62964ff065b47f4cb80cae8f3fa5480cae8f3fa68454b190c8c3562421761228a1152c643230d58971c2452000025454b190c80d5883605089154400024c5dc1849b231493fd73d8d3a43ca0295acf091f9322debf25e16f5fb335e500049c2c7b9a749e501270b8330902689af280024a163dcd3a4f280928400009285cf634e93ca024a1c2409a4e6b1e7487940532c702800532e7b1a74879405338000102c09d2500c524008003149002048135af0500056b1ee69d20f280ad9cd650e90f280a259405000a259f7120813cf634e90f280a529ee241066421b228002545d49d4584a9653c0000a65b3280024c5d9509d458cd6f13a8b19596f13a8b29afa4ea2c65b577a4ea2ca66c7c904091510395f2410a4800004d8b1c0a0014ce21fc657d2100116380a0015b3086287f08fa2eb0e3a086287d0847d17589198c50fe11ac8aeb0e28341070c50fe11ac8aeb1230000416080031290020a1fc239a45d61448f5650fe11cd22eb0e2a55943f847348bac38ca59c692191fb0c9a802a58c86406ac40a0a9632191ab0c9a80235823a4a01933004001933004e129671a48647ec326200a96321901ab10082a58c8646ac32620094a28b890864694d2000013a309500009d100001370b5f1ca04b5e0a000ad63dcd3a41e5015b39ec69d20f280ad9c00009b1228f2df1ca0cd4800013233a600002b97c4a3cf1ca14dc39479e3943986308e70c50008f94d8639429b171ca04935e1400144b1ee69d21e50144a33c65c72832d78500052b1ee69d21e5014a000014ae7b1a748794052d1e32e3941999476cb8e50a5451db2e39429b461c20490fdf1870832a3df1870833440749403222008003222009138741000041e0a9671a48647ec321e00a9632191ab0c87802320b2130990919f059098548800020b054b38d24323f6190b0054b190c8d58642c01f01adf0590985c9482e56f87209081151c2e6b1e7483ca02b58e0280056b9ec69d20f280ad94b38d24323f6187a80152c6432356187a801a01ecadf0e4121063635e0a000ad2295ecadf0bc2490851a54a0000572df7b7d8a8cce865bb1519952800015b2f7bbc8a8cdbe5c454675e0a000ad63dcd3a41e5015b39ec69d20f280ad2296fb43f26952800015cbfdef9a1fb360ef7cd0fe9860daf9a1ff36f9470fd9877581354bac09b0f7552c50675d4b1861a89fa38509a99a6e2cd44b92ee2cd4cc4194135ea0008b4163dcd3a5e5011682d032820818484d7a80022b058f734e979404560800022b05cf634e979404560d25f04103291635e280027458f734e91e5013a3478362a0008a4163e2d3a5e5011482ca4be0820652400002698c9afd40013631931ee69d3bca026c632c00013631939ec69d3bca026c632c00013d0b64a00089c163e4d3a5e50113823c3897c1040ce53ad78a00099163dcd3a479404c88000099173d8d3a479404c8800009d85b1500044a0b1f169d2f28089419ade25f04103399af140013cb1ee69d23ca0279c73d8d3a479404f2d8a800223058f8b4e979404460d8c97c1040ce4a326bf50004d31931ee69d3bca02698cb00004d31939ec69d3bca02696c940011082c7c9a74bca0221068c327e1080c045b3140013ac7cda748f2809d65386193f084060635119600009985b250004742c7c9a74bca023a17e1437c1040ce4800004d8e465800026216c940011b0b1f269d2f2808d872428fe1080c045322c7014002b6000013e2d8a800232163e2d3a5e501190d292147f084060638ca485087e1080c1460000134800009b16c54001150d4be51fc2101818a726bf50004ebe8c97ca3f842030519af50004443280c2086f961c92f84208feb00115200011a27c17c21047f58018d16bf4001163163dcd3a7e50116318000458c5cf634e9f940458d8411db2c2926bc280028963dcd3a43ca028946c94001122c7c9a74bca022459658411db2c394a708b5ff40014b29c22c7b9a74ff94052ca708f800052ca708b9ec69d3fe5014b16cf40011cc58f9b4e9f9404734d2c208ed961cd16bf400114b5ea0008a590a2ec27dac004516bf40011ad7a80023690a2ec27dac0046781130800011682104c400008ac163828004f8f0a88a4844d00011482c9850009d1663f44d5280000532c7028005333400044e0b26140026c698fd1364638140028964c28004c8d15f4404a8080014acb58afa206663828004d2817d1012fa505f440ccc46cd5a4c285b35094000014226585b351984b08e4da94d22584726d5ff3413599951f08ce7b1a74bca02221308233a8ca5d308233a94c798ca29c71b498e05000a250c78a304b280a0014acaec78a30cca3c56ea32f238f15ba94cf69425c18210aa908126e388a8850c10855484093724498e05000a67198a182222a440497058a65014002895d30c50c1111522024b8347280a0014b57462860888a910125c1e3210c50c30aa908126e48a886286185548409372466a3d84445488092e0b1247b1147b0888a910125c1a294e116bfe800295b241147b0888a910125c1e3312e4f61111522024b83c5b2412e4f61111522024b80219ec00730131a74e500e7900b1aa59c692191fec39e402eb81490000039dc02a58c8641ab0e7700cc142000211c05d0c00084701634e9ca01cea016354b38d24323fd873a8066131aa59c692191fec39cc02a58c8641ab0e730098781d2500c14400d40000c144008562898d3a72807388040007388054b190c8035625a152c643200d5890854b38d24323f6182780152c643235618278010000253040d56692324a59c692191fec39bc03252c64321d587378057ad36b0254ac99d394039b40334001cda0153f369b5833264ed36b06529a963219181ab14ba54ed36b0a6c9ba79b5852f88a0002b5d183d8d3a47e5015b384e9ba79b5873d3ebda30e0046634e9ca01cc2010001cc2010d5d744c91d3940397c0324001cbe01565f535124775f535329923a728072d8064800396c0357dd7d4d54fc4500015ae8c1ec69d23f280ad9d57cc35f535736e56877a82a046634e9ca01caa010001caa0152ce3490c8fd860660054b190c8d586066005c04961d132474e500e5300c90007298055838443fb24c32474e500e5100c9000728807661c221fe9508c25cc38443ff307ba2c69d23f280ad740280015b08b9ec69d23f280ad81530fe0082f846722a61d424082f8c62c8680040d80b20a00103602ca986336020be319f128000a25d183d8d3a4fca0289475de110fecbe2500014ae8c1ec69d27e5014a000014b08b9ec69d27e5014b4bbc221fd9a8b8c221fe94d38ad0c2002f84683dd1634e9fca02421741400090861173d8d3a7f28090844010163141ee8b1aa59c692191ffec4b8ba0a58c86429ab12e308b9ec6a9671a48647ffb12e2a58c86401ab12e2a58c86401ab12f82a3941ee8b1a74fe5012a2e8280012a308b9ec69d3f9404a8800012a2800004ba08da2a0f7458d52ce3490c8fff624c5d052c643214d58931845cf6354b38d24323ffd893152c643200d5893100000a552c643200d5896c108f69b3e25000144ba307b1a749f940512907ba4c69d3f940488ba4a000488ba69036a537c54b190c8e8d58a594dd183d8d52ce3490c8fffd8a594d4b190c8c0d58a594e1173d8d52ce3490c8fffd8a583dd36354b38d24323ffd8965d352c643214d58964773a4061341ee931a74fe50124ba4a0004931b34061280301845cf634e9fca02560d7498f3a7f2809539b6680c667012ca260000092854b190c8035624f05e2594800004c8be2a0002644000091854b190c8035624d04214b6a4849610b04f2ba185866acb287b8b14c2dcb692420a6c582529b9f08b1aa59c692191fffb14afb98a6c5866397676c586542eced8b0cca58c86401ab12b088e0da2a0c2481ec383192c00001362000026215683d870652800002897b96df54a153cb097ea942e67193ea942a54e98c9f54a1733d82a50992676f60a942a5d76f60a942e674300020b8104b3a509927427c0010540aa524b3a50a97427c00104c0d2524b3a50a9a4003289f150001322e8c1ec69d2fca026448000024e1708606d27c540004f2e8c1ec69d2fca0279000013cc22e7b1a74bf2809e4000092844a180c25f11400056ba307b1a748fca02b6749650c0633256c90c0653000012e21d4a0c249087495d4a0c654a000014cba0280014cd24aea5063345cd75283297ccd735d4a0ce68c96ea50652b364b7528339881074300021906416079c4e8280012cbdd18780012c800012e30800085c174140009385d05000249046e78a4000049200004a8be34000492e8600042a08000125080001238253cf35d05000255ee8c3c00095000024c6100010982e828001230ba0a00048a0cd499e6c0001088304b4514600020f060f7458d3a7f28097183dd1634e9fca024106235a694200020d05ee78ed025d0c00082c1000024c400009684c73c7683341ee8b1a74fe501222e82800122308b9ec69d3f94048890068a27430002070400009643b1a694200020505d0500024934f7590997427c0010182a94d3d9a0cce828001230bad78744c3a0a0004842852b4224921173d8d3a7f280971898c52b4265f128000a5000013c8000052ba180010b088e314ad0a98ec71a1ad0a950c71a1ad0a9990afeb4264a9c57f5a152845cf634e9fca025624b38afeb42e68b1da0010e2c728004389c78745080008515a248d0892931da0010639393924684ca84000408d21263b540028954ce491a153872ce491a173498ed000825ce28646854b25338a1828a693837e482b0680e9280662c01340000662c0100bb3837f484a58c864035622b054b190c806ac4642a59c692191fb0cc4802a58c8646ac33120080002258113587a7033e11110c8a9671a48647fb0e5203152c64321d58729015dbcd61e9c0cf8c4800004f2c91d394039380c90007270156aaf3587a7033e514d3322a59c692191fec39280c54b190c87561c94054eaaf3587a7033e719d648e9ca01c8c06480039180d2d571bd61e9c0cf9c622c6f3587a7033e5128c94b190c8c1ab13cd1a379ac3d3819f38a3252c6432306ac4d3296321900d588b1a03868de6b0f4e067d233aa2e18271ac746601878b1ac6e37ac3d3819f3893c151b8deb0f4e067d22faa504e3fb1d38061e2c61d542644e9ca01c4406280038880aaf5511eaa4432274e500e1a0314001c34067775d5332000022c5c31dc6a2719c79a99a5188a62d4ccf83af3512fb98ebcd4cca59c692191fb0caf802a58c8646ac32be0084030a84c89d39403bf0314001df8155c2a250644e9ca01de818a000ef40dc2a400002661c05cc3a9f975c21133a600009f1a200009f18d300004f8f0f7cff215320d4430897d67510c26649c792a184ca53c0000a5939cf25430a9ad594a86152e9f5652a185ccf90d874a355062112acea831099cb38298310a99d0634e9b94044a0b8140f02c3f509d06354b38d24322ffb11182a58c864035622a152c643201ab11182a58c864035622d05443847e489d0634e9b94044208000226100004420b000008ac105c61c23fa49d06354b38d24322ffb11f0a96321900d5888854b190c806ac47c2000026454b190c806ac4520854b8c3847fca7458d3a6e5011d0c480011d0a4d9d558c3080f8470e8b1a74dca0236189000236147557948c203e31a554b8e51fd33dc70818493e5f1c206329cf7c708194f498d52ce3490c8bfec4443252c643209ab1110d25ec932833296321900d588c854e728438ff3b44bb6ff3824a3a5b7f9c3284f2dbfce2994f2dbfc60ce7d9c18edfe71cc2594280b32da2448d91609297c6c8b0cadcb7c6c8b14c6030a8400008885e21b0e89f230c4224b000011a22f8c310994d9be30c42a68ef6490c42a657c7d8e42a551cb7c7d8e42e6333863ec721735021c3a13f8c8611225cb632184c946cb6c6430a956796d8c86173e1c119a18020811983a54308909d0634e9b940448a5aac1991082f8c44c8255560cc88417ce24d6304aaac1991082fa45d1c3054558260108278b18f18664420be1109c9c30cc88417ca2202164e18664420be9124da1124e189804209e2c54b42249c313008413c58cf0121e04ec03c13206a000031b2008c25dc5a17294f0000299c000013b0b1c00002298151f22a54c0000a25f00c00056d404000a11107733e4d95300002968080014cf1d9e404c8cbe49a8fa6f2404c000026212ad35ac7666b0d04c000027470f97fd4eccf23f133a60000991a200009918d300004c8c1f6fab8330d407f894fabea03fccd2d7d407fa998309028000011c82538a53800013229308001310bec54e6a7000027900000a57c060002966100027c6962a7369c00009a6610002746922a702546b26d01370e12452654324d5778490139870920660000443032134a51a7535aadbba1a09a44194b0ef036a93c0000a26a496f0184c943ac06332a46580c25df196031988e1e7fa9000009e400004e8be060002744f37fd400002697b9731f89932be98fccc67bfe92a4678fc4bbe33c7e66521affa4671a7e255639c69f998f55084000011b0bc2175d1000012e2f8300012e200008c841b7c26a649087854dbe13552a500000a65f018000a6681536f84d54c8f80c000512153595613572a0800052cab556e6a105408d12a9b792b9ab950841f86eb00408c017e3213227805f05f8c85c90483f0fc6008114f65241f87e300418c82be90fc3f18021467807550800011682e0e1d545c000022b04000092847552421efbbaea95f018000a500000a668fbbaecfbecd44a463df66a6665ab351296c639eb355321d7eba4ab58bb5128ea6b176a661888e1e32000013c800009d17c0c0004e88e62a6400026c69c00009a6912f3364a1de02613c5294473cd52239e6d12345219c69abb1ce340981bd742a1e03086ea6440000498be0c00049881610610dd5c949000091149b1be7c87a2410428a680004b329e000052ca3437cf90f4482087198c3d9f21e890410e28b6861ecf90f44820891a28edbaa6185c88047df4482081128c0823efa2410418a90208fbe890410631c0a7820000814154c2000080c170788000201061173d8d3a7f2809285cf14a1173d8d3a7f28091840000918718594b3cd422e7b1a74fe50121080001210c00001448000050896e53c04d321b94b018cc658c5625b9631599904b68844a2b72da2133094b10c265d1d94b10c2a672ca25b0a96d24328a16094f7e285826328a0e0c65320850706333de504b9bca1407fbc1227083fde1925d86107fbc52a53d2dadcae1392c844c23209c0d0c7494033bc027780252c643235619da0138047494033ac02b013c800de040001eee0127007827a03780585b04601900c78800009641638500096410000250810000245c04f2618e05000a484000093e06400003dbc0200008b70152c643235619be011df00c00056c9420000a11650140028e1a040012740b2068598e0280056d08000299650140028a181a346fc0300015b50800028965014002861a04001288302c68dc70a0012782320966804cc702800532000048580e000040540200008df0108454ca0280051340800242405ff0a137280a0014bd98508133e03000144a02a16d7d060002947b32a1613406af8b097bb57c58ccf80c00050890604a9529b00002b67c03000154a0000401402749403314023f8ab7e83000144d0100029c519b462a13f418000a5a02000528a376065426c000024e16206a956a8980000928400002844da2a542771642a95198000090848254a84a810004b8a75604a9519a53c0000a25087c7255a94f0000294000029400002997c06000299a47255b46c301e55295ad8603caa730000436808fdf03caa52d1fdf03caa73240f170000048e0c8000079b80400011fc09c9f018000a6726800027466040026e19840012282cf9c57c0600028900000a269a00009b19810009a86610004860bbbce6fd06000295ff31e70133f0dce6a9a00009a66040027c5eb36701358a3ce0660000859010000451808422924c200091a05f9da1354af80c00052cc20009160699da136ccf70812e15b3dc20ccea54a59718ab5f00c00056c000109602258c2a132be065466000084701059715094a84965c54661228a5c54a67c180009041080e9280640804235ad111c3e4c0004bc2fc9ce8ed192000013cbe06000279000013a2f9300012d0eb539d1da529b16380a0015b196d4e74769cf529a99c1e67680c6c7c9800093870a9ce8ed2927c1800092864e2a73a3b4e51c11c59ce60cd018cc323914800004c8b1c140026463f726a49840009e6965ff902674c000056cec60ffc83365371e419a0b5a694fcbb40967fcbb419b865b251000012a2c70a0012a347ccc824b1c63e66432a26638631f33229e18c7ff3647338c7f756452cc30c7eaa097011ad3b2d111df4cc864951b1df4cc8a548d8efa664532128da2700000fb202a58c8646ac31240204a36910211bc84c6128000029900000a71bcf21318ccc7014002b6979467098ca6da5a3384c6735953098c65f00c00056c8c9cca984c6533995104263399cca9fe26339ada584c6328fe6d4f71319cc3b9898c24a9e143f5bd6e523814f0a3e8b96047c94f0231f45cb0634f0a3e8bfd60c6f062c200004742c7140023a158b385063c800004d2f8180009d17c18e3a0013a2f8180009984f3a8a9d00001362c7050009b100001310ccce858863828004c8b1e293e060002797c18e3a0013cbca3cd46460000ad84f28f0269dd0e78333e060002791bca4f9980009a5bb6ef6be660002769b6ef6cac94874dacb54a6d65b2a2509f0600024c58144a27c980009113d4e7220927c98000966da9ce4432800009258a5b539c88a696d4e9f511ccc61e8b44c5cc3a2192518b98744528b1c62e61d11cca58c8646ac33b808138742d0612750984c88000095858e1400256124ea1309927c060002894a0c19388af80c00052800005280000518b1c0a00146200001410d27116218e05000a1190579ac7028005332385a0af0271c05000ad61b414a48336828c2c6663850009511886b4d63850009318461ad02728e1c0024447a30d0858cd25a5354b5a5a50270769694198d128b864a2522000004e8c4ea2d549c080053292b2ce2209a1cb388866ca8aa2219974f2e4412a53cb9104d29d1694aa64c882548529932219a532604f14c3a4f0e826818c7444e1321000022b058e28004560b2511d11385c882084a23a2270b92638140029c78091313c426102284d200015b210ca02800528b3dd22627884c20c66380a0015aca02800518f7dd22627884c2146638a00110820000142312bba44c4f1098428e38a0011f092d79c1e488e71c05000adb06bcfd9114c6c2c70280052c0861af3f64473200002321222a7eddaa32a58c98000294000117080000533453f6ed51980001150a2941eddaa52a531ca0f6ed539a1390000a2504fd81e5529429200014b0adcfd81e553984e3b307954e5e463ba4cc1caa0631e661d10494a730e88651969cc3a229969cc3de85ccf0a4062a24080049c2cd0c52c000013632040024a1cde19aa2600002461899770c04e5df31e1980000971378e180947b378ebd614c81c334925a186025401000a51daed0c30330a430c3032fd218618298952883515693abfa8a84ad6efea2a332c08770448170ae03898b066c800004c8b1c1400264400004e43bd8a882058e0280055321d2500c94084becdc7050009a6709571184cec14b782c2610d3c5200004720e307494031d0215cf35500400284680400144cf0f59e0271e3d678199c2bac8c25415d646132ac30584b73b5c63e594cc7050009b163431491930a0013230cde19aa5844c000295930a0013cd337866d41d43012c9850009db183a8606661c83c3349000004c889470c04a8080014b4040013cb72328e181984a38a7a32c728e29e94c077c8c248463be4632c4f18ef9194c000088846b5150da69a2b1258000026c6822555aad4a899865044aab55b99411350e50b0230eda992aad56e539a9a6a342c08ce580008d8cb00011b2400046be580008dc7d329f6ab7243985188a21008589a48430af0e204a958e05000a500000a668578710262bc2f910ca056bc2f9114c5784d23195255af09a4653095af1de0ccc30c228ac490000099163828004c8976114566519180002b663828004f28e12bb08a2b53232bb08fe95b9c32bb0b6535b98c2fa55664901d85f4aad4bc8dd85f4aadcc8f00292bbe248020a80000188d0042bbe248048200000c4580255df124054c0222bbe248135000001f4406067b2577c79040c00001a0d005487d1bf256e88c42980000110202000682c01571f46fc95ba25111800001288200038dc02703c8571f46fc95ba271200001310be060002621000024f0400071a80400004ca08e8c8c00015b23e018000aa66400027c48a3910b3a600002b6747c3300015b4200013a33a600002b99417f26e380a0015b000009b19b60680026c50cf73674c000056bfb36890268c8c000154a6539cdc8d338098ba338098000097840007128048514a3260000a67287f0a2a3260000a24000028900000a319ce829b1a30000529fdb7850261cc29aa27985026a70911419b710a6a1eaf10a04e5d3c428330000126200038440270a923fe1552be0300014b47c2b72a61d7f5aa10899a0c8198194400004960b1c28004960800012b838b1406124f80c00050890e04d54b1406529f418000a651fd73552c5019cfd06000289ebbb6ab2803011c39b6ab2803011b19aa970a30672c7014002b60136ab08181808cdaac22244606331c0a00144a0a53ce096501400295953a53ce198529d12a32b74a744a94c8c70280051344e9730ea53c0000a594d8ec5000a594f000028c65a75c211324a780001422cd4da2112a5b4d36884cc81a6d10994cba0d368854d6f9c422532cf7ce2133671699c42a6a32d144568a48cf569ab6feda04d21b87cda0cee1f2e8f14cc70a0012e3c62e2898e0a0013ce02e2932614002693e9e5cd64c28004eeecf2e04c408ab498e1400249795c08a84a957022a1321912e6888b2a2b8324dca8b2a2b852a65459515c29840000d8b00907ff421d07ff4540a53490000116200039980bc220650254af80c000528000224400073101a0440ca04c000397808440be28329f97440be28534b5d102f8a1cc01942707c065100001250be0c000494301949f06000246146381400289a20ba81b5210be0300014af831c3a0014af80c000518bdc3a80c2647c0600028458c92b0612f8300012a2000014aa324ac18cc693f58319403f49fac194c971d061298a15c7418cd0d6add065345a06d1312d036920d68184b24a199130ca6545bff410000e0e02f01bab7f3210001aae01810dd5bf991700003818082f90dd5bfb924000013a2eabc87d1af8115100002961450000a500035440320f54a0fa35f0230a8cf90fa35f0629288ea8cf90fa35f0a31d5084f90fa35f0e30ea8cf90435f0630e13ef24c65250913ef24c672814913d64918047214913dfe495dc1469812ae08f02e154000069c8054b15800001298200069b8056400004a2090368a94d800015b2b9fda6dd37ed013e1bf68199000004c424402d1fea961130000a5000013e2000014cd02d1fec8074a3f25088c0002a460e947e4d08980005128000026441610fe4a1430000a51e8cb087f6653a321fd9777ce147ecc00004a42c0065256c606d5bb8c061322ee1c60319a8ca1c60329b0437fa43b380df92bbce037ecc790c3f9253710c3fb2a2a5dc430ff4c545918e0105f18d4392f7fd131c2800498b1b779f8924000024454edde7e654ac70a0012ca8676ef3f53424edbe3dfa952cedbe3dfa998e30bfc488000116200038a0ac3f185fe649136fc617fa952aa5b7e30bfdcd08dbef8317fb95236fbe0c5fee642ce5084155fe7688000097122d7fce092000013c98ebfe70ca8f663aff9c533a500009da100009d82697f38661dae17670c90e4f5c2ece294206396ba7a7002356e39c1228eadb8e70c919eb6e39c528f5671d1ce29909aedd010e872eb69902320282f872eb6b905502a05603d87a1f8caa9a0c4200004660be180008cc100004530200008d205e43d0fc6554d0a22a0c0e07b0b21e87e32aa6871200001362f8180009b1000013108000099413df00c00057391170b3a600002b605cffb405758fc4d1cf380013b373ce0004ec9cfe00044e0c5cfe00044e0b9f80010120296b4b6c62c52000013480002218102c550200110408f810b367c0c0004f8f096949f018000a1120ad2a47d0600029983a728d3e800151e031d94b5b3a0c0009917d06000289e78a3eb46650a700022e1e68a3eb46674de70002692ed6b5f0300013a8389dda1307eb5a4ca2fafed19528bebfb46668ca48fe8caa57c060002968e8cb7a646d55a62309820624509c10c48a2e00000928582089024908408224095020002963c502089066000045c280104fd2195f8209fa4530041127e65e86041127ea6219b5a1251af866d68ca0eaf866d694cf2a3689f834a8c24b5a1a54632ecb68695194c0a9426d0cf15091516b0cf151927c06000299c31d619e2a52f8060002b60dc758678a9cf51e380014ae7e00043209d8cb0f69950119063ac3e552a72a18eb0f954a9cc690433c54a49759a410cf153952b348219e2a7331650a40207b165100001270be0c00049c200004bc2e085b49f018000a1122851820b094fa0c00053292f0c6082c679f0c6082ca7e8300014bcf46304165339f80010f0a8e33a2c650a98e33a2ca64818c105fe65f018000a57aa630417fa98c719d17fa9495238e8bfd4cff8b68902096c4b2921a7c0825b12ce544f8104b6259ccc32ccae59489f832ccae59496b41966572ce52694d03599bac047143091accdf244a32408782b0000081c17842087888000025c5e4000027900004542388a89be26ce6c72904c5694a15f96b5f75f40ad199a3289f9194857236b3a2b88c261a2a5087014c54244858414c54a49ba2c20a62a728add28419854046dd2841fa6540c662ca086c594200ba161227e25705d0b292ca09cae3b03ba7edfd0021414505a71d81dd3f6fe8010ed5141283b03ba66fe81a31c0219c043b815c13e1800089c1381700e13e3800089411ec4f8e000223076507ba538fe00053307ba728fe000532f80c0005339c1f22a0f74a91fc000a25f418000a266733e4d83dd2a47f000295f418000a5e1b3c80992507b4b54b29e000052d20f696d0134a412e304d290cd07ba538b1bfe00142307ba728b1bfe001422f831a36001422c681800508a34797fd41ee94e3f80014cc1ee9ca3f80014cbe0300014c80000532c68180052b0b7c8fc4d07ba538fe00051307ba728fe000512f80c0005128331857f12ec615fcccc6596bf12a551965afcccf860002397b7c65f894f8600022971be32fcce58e96a097fdcd339423024fb3824443296c93ece292000013cb1a0c00279b296c93ece39634060015b000012a20a29794f470023452f29ea2540c6a286480926b9c50c903284338a1920a619c50f31539877f515127fd492708b9ff00026c5797fd52000029654c0000a5000013233474ffb20771f894d1283b8fccf1941842bfa99977fd2c50973f129ee384b9f99e36c52e7ea653845cf7e0005533a84feefcca4ffc2feefd4a3a924bbfbbf7310ac3a171063fe2909913e0c0004a8be0308ff8a42e4900000931630423fc50081152be0c000488b1860847f8a010630e0c108f738a01062a95218211ee71402146a5948423dce280438c7838a21122838a21124c70e2884ca9446387a46e1730718e1d20d8408ca5afa0091e013c04bc02ce048b82ac0b8508e0001210883c00001ea404e284b0000971468e2942580004a8ce580008ca07338e6a307ce92fc00056c60fa4e5f8000ad9cb000118c0c2230000ad8000118c0e1025cc70132233973140833112e6281fc53218225cc71f999041409731c3f667c300011640c0a289f0c0004570200008ae0585013429a4800004ac200002645a13342812a56b818002940000948400004f34099a14098266b73432d5699adcd14c000048c20d0a7e2491b193429f9952b5c0c0014b48c9a14fccd0564d0a7ea5abc564d0a7ee60000244500d0a3f248ed93428fd94930c593428fe9a464d0a7ffd3781065150e0db140da4000026c5ae0c001362000026a1b88a0309422d70d8002b6000046a080001290a0971140633b25c4716d4a75c18002699c25c490fd997164bdfd350b24d2000025c5056292025ea358a4819922b1490fd95bac5243fa6a3dc9a4313f90250c8e27d278531838fea26b860009085a66bfe92000012e225347e254ad70c0012a22394d1f99b0f4bd917e6529b5d8c00144d476cbd917ea7b4d5fb22fdcd4a1ee45fa95f6ca1ee45fb985fff4501d2ffc494dcae97fe650b6574bff530f2cae97fee6081e017c1b428c00023e11c2413e0c645180004743252413e0ca490850598e52413e0ce5ae06000a500000a65ae06000a1856ba314909f06023235c0c001410ad0c527277c1808a94fc629393be0c0c6420d3a2d6b81800295ae06000a64e24c88262cf28825cccf28866299dcc259933b98cc7aaf6a59c5aaf09e25dd5e33614509bab0a689ab0a69200002245a1585354ad703000528000239a05614d857b9a096d855eebea5300ca1374606d134606d24220d181b54b29e000053309ca303099a68c0c25ca9a3031999218c0c25b28630319860385408700b0e825502c3a118534090891300001f616906134090a9200001322d7060009910000f9095dc2134080408a195dc2134080418c6460000ad91590825023033e518ac847023033e318841281ca4180890c841281ca41818b7ff2104a07378860e31e834b60c60ce45460a5b08c0c044a0c3052d84606062a5821860a5b08c0c1471c21860a5b08c0c1c67023f82784c0c4390c528de19aa2a5dc3013ee5df31c70a6e1c3f5135c30004a8b48d1fe920000126225343f254ad70c0012222394d0fd98f4bd913f6551db2f644fe9ed357ec89ff31bdfe8a03a5efc929b95d2f7eca16cae97bfa61e595d2f7fcc96526724004762824ca4cfc80152801c01000328c02b00be016006432015873f017e016b0131aa59d3f4038480ad4d67800ee82b6d000ee82c6a9671a48647fb0e7a02c6a9674fd00e7a02e781298a003b60ad4d67800ed8200038380a9832190aac39d80a98a0039d80be609853140076416354b3a7e80705010001d9058b534e3490c8ff61ce4058b534e9fa01ce405ca2c50a30532a801122f8c16a6b3f8011220003ae08000e0602b6d000eb82321900ac39b808000e6e0242b2581229460b5359fc008e62b6aa002397460b5359fc008e58d52ce9fa01c04056a6b3c0075415b680075416354b38d24323fd8735016354b3a7e8073501205b1592c2929c56dd40045318000452f8adba8008a54c5001d3056a6b3c0074c10001df8153064321558733015314007330128c16c564b0e54800046ca0a6550023400011ae829954008d53140074416354b3a7e8077a04000744162d4d38d24323fd87310162d4d3a7e8073101894f1830b258730000e7820003bb02b6d000e782321900ac397808000e5e02584c6a9674fd00ee40ad4d67800e682b6d000e682c6a9671a48647fb0e5a02c6a9674fd00e5a02589f29000131088298a003960ad4d67800e5820003b702593a517b1aa59d3bfa027c63273d8d52ce9dfd013e2a62800e482c6a9674fd00ed408000e4825bc54f9120002a453087ce40004e8cd4cd001c70464320002b1563362800ecc0b0e74fbcdf9120002b9c7ce40004d8cd8a003b102e5cf7809f9c80009917749bc04fce40004f39f1ef013f29000134ad4d97800ef0c1a116f013f3900013b353340076866c5001d481d3a2e80994c5001d616354b3a7e8074e0400075856b29211408324a59d3f403a50232190002b1450ad4d97800e90a83b056b6a96537c16dda800a66537c16dda800a7194df05b76a0028c65373e115b7fa0029964d4d3a7e8074606537c16d190c8da958a185535001ce194df05b76a00286153de295826c48a5609694914ac3366e956094a6f82dbb50014cca6f82dbb50014ac9a9a74fd00e6c0ab5edd2ac33576756097af7675619abf2ab04b83808bdf9558666494b3a7e80722056a6cbc00726ee6ab04b21900ac381808f1cf99908c846c32100010cc6a9674fd00e340b1aa59c692191fec38080b1aa59d3f4038080b1e026354b3a7e80716058b534e3490c8ff61df8162d4d3a7e8077e06e04c6a9674fd00e240f40c6a9671a48647fb0ef40b1aa59d3f403bd02f051031ea69d3f4038702cb85e000008bc163d4d3a7e8070a06e2740a0004d8800022d0580001c181190c80561db810001db815445249a00022b05d32800132334001c081773344d52ba0280014b340004520ba650002799a000ef83473344d9d32800134cd0007741e5b288094facb6510333107280041a0b0a96d2462d4d3a7e80756054c5001d581108a16096432000562958b534e3490c8ff61d48153064321558752041f08a161994c190c85561d38110b2acb0caa832190aac3a502cacc2cab2c53316a69d3f403a302a62800e8c080c08b049316a69c692191fec3a102a60c8642ab0e84082c3022c3294c190c85561cf8153140073e0622f3c08b0cc28e9296c69d3ff404ac26e9296c69d3ff404ac24e8a96c69d3ff404aa9832190aac39d02a62800e74097a08b04c321900ac39b0200039b02b594444900011e324001c505dadeb69000009e5d0280013cc900011a324001c30766dab04ba014000ad98d52ce9fa01ca810001ca8112e6dab0ce39736d6fa5362db560929396dab0ca0e50008511b8672db5629800020c400073854c190c85561c58153140071605cb394200008110001ca153064321558712054c5001c48142829c1226d8a0a70c90f52d8a0a714a9a4b2d964a6afb748034662d4d3a7e80702054c5001c0816354b3a7e80702040007020426af5d43901104c5a9a71a48647fb0ef82a60c8642ab0ef82c6a9671a48647fb0ef82321900ac3be08aa5357aea1c82884c5aa074fd00ee82a82800ee8318d9d529abd750e42444c5aa271a48647fb0ed82a88c8642ab0ed830a6699532afb50c802c498e52ce9fa01c96250cd32a655f6a190068b1ea69d3f403aa8fca19a654cabed43200f198b534e9fa01d5054c5001d5058d52ce9fa01d506a018098b534e3490c8ff61d3054c190c85561d3058d52ce3490c8ff61d3046432015874c1181380c0c5a9c74fd00e882a72800e882b98200008285cf190c8c158804173d6d190c8e958804162d4f38d24323fd873c153c6432155873c155c20000818400021e15b4a0021e162d4e3a7e8073415394007341988000202173c6432305621a173d6d190c8e95886858b53ce3490c8ff61cb054f190c85561cb064f149cf5b464323a5621615b4a002161530050028946354b38d24323fd872416354b3a7e807241694b3cd73c643230562121000084856a6b00f002956d02800a562d4d38d24323fd871c162d4d3a7e8071c159bb29e02673c6432305620e10000838718b534e3490c8ff61c5058b534e9fa01c5056a52c0612e78c86460ac4142000105080000513316a69c692191fec3860b16a69d3f403860a8652c06330cad9786530959310c65d959310ca662d4e3a7e8075854e5001d619bca098b53ce3490c8ff61d2153c6432155874866f28439bca23dc7bda5258d7825384a35e0998b538e9fa01dc54e5001dc65128253c6432155875154a25098b534e3490c8ff61cc58b534e9fa01cc5d12894f190c85561c45fba2d23b9fb22095473f644138d52ce9fa01d68541d0f8e4ce29931c08010c3013e03300b58100007ba056d5000f74080007b101582583205bc200004520ada28008a41000046e0bc400008d415b414004dc20001eac05c0648b9828009a86640008cc1990007a901e1fb58aa57c060002957305001330cc8001188332000f4e02000014a34dac597305001310e17acd48fd5975809a2ca5d6066c8b25d60661c964bac14cb9828009e70dba6a7edcd7404e2e26ba066600003c102a5b1a74be8078205e4194800004c8be0600026440003fe0a96c69d2fa01ff04ed036a64000279a64001fd052965b4061332000134d651e5018cd2d933a5f403f20d95364063300007dc121c0da504000fa8302000fa82a50e0612990007cc11cae50e0633000078501144a121d3220913e8e9910495343a64432a24001fe8147c94d0e99114c949063a64473253439a2911ccb0841f168a2000025c5f0600025c62d1491f018000a2489200012a3392d69a94f0000296537c3600029653c0000a6668000498cace5ad0269a0001222fb2cb6812a59200012cca6596d06694000124c9f0e00024994c368129a00012af93d30da0cd01ad344b6a8007f121a01ad3480003e8ada0a0027959ec3b4094b6a8007b100001348a7b0ed0669d3d87cb32998d52ce97d00f6c080f735124c6a9674be807b205e3b0f73532c6a9674be807ae0683b0f7353322ad5a05702d956ad0400010a83e003f55d46428820023a18a0004260c48003cf023ab87eaba948a208008d8628001088312000f340f1570fd5752922000020f05265c3f55d4e54cc00008b851e3f32e3eab5008fe65c7d5433018d2800022611f9971f55faa0c67b9971ec1ad4022a39971ec1ad40233e9a487eaba9c965a8d48faad402291551a91f55a80c7e1551a91f7a1ad40e3384a1d66ae14b5e50eb3570e640ca1501481b44f8dd2061248316e9031950200029535bc5ba40ca618b7fd20ca59bf16feba21808c521ba891407e90dd4c93dcefd21baa94c267e90dd54d4b2827f2ca1083cb2da22251a00025c64e1945824a32c00013cc880009518c961945865000009a651a00024c5cf2c328b14fa70c108a0212046708708b0c929cb08708b14a9258438458a6a10c58244a9f8431619253bf0862c52952cefc218b1cc9b32d0208179b32d0400010f0ada50010f0b05736c8c84610200086862df05736c948a11c00024218900042c3091be0ae6d93924000025c604001090b963bc0952c2380004a8c480020e171cb1de0cd8772c20de0ca53847c000289a92796106f0a64e9a30837873394b541bc295538a5d42501204669449a21b8e5240929c96394906539e58e52429c19658e52439bda5043f694270f6b44610d68248f1d8435a1950c5d8435a29ae01c26be80252ce9e80654152ce3490c8fd8654163c495c4804a59c692191fb0c982321902b0c982036f12575202538e3490c8fd8644170c8642ac3220aaa523dc49b82204a71c692191fb0c782e190c855863c1a319291ee24dc5104a0000c682321902b0c68243d18c948f7126e48851100044c2c88c00226152ce9e8062c152ce3490c8fd862c12a1d1993276112e0b113e06000279c52ce9e8062410006241062874664c9d844b83449f33000134aa674f4030e0cd00187055b462874664c9d844b83c5f3300013aa99d3d00c28334006141a6d18a1d1993276112e0f1918a1d1bda64ec225c1e24d921000512c945aa59d2c7d0144a3158628746f6993b089700428366e7c86432378562960c94dcf8b54b38d24323fff62961373c6432270562961194dcf6354b38d24323fff6294f5cb0c50e8ded3276112e01865618a11b1bda64ec225c030a54e7970ed651c27162463d88e1094581109f060002546819ec47084a2c1889f2600024c5523a7a018a192003142abbcf6238425161449f260002445523a7a01861920030c36ede7b11c2128b0e280000965208abb79ec47084a2c48fc18000925f00c00056bd28e2d2d0f8e22a16058ca38b4b4ab388a8581632cf5651c2128b0a226a4b3d5947084a2c3893614967ab28e109458914a452496ad471150b02c689492436b51c4542c0b19c010ec02b0113ca047c4cf6827a9278242a1c165fd493c322000024c5ae180024a15a75fd493c5240000488a00001230995d7f524f1ca5994daec6000a56b8600090848c577f525e008c4aefea4ee601176515dfd49dcc06317f51c13c5222ebfa8e09e392402bbfa8e1780228efe577f51c2f00c7f9499fea385e028c34fea4bb89488befea4bb89c94a90e1b15863074948cdc5d29443c2804021c362b0c60e92919b8ba52888861cc002d2d000980092ac00b1a90008d4800000ad2b0008c00a01002098001390004ac0100031ff002000c822002953003208800800304dc002b008b03a806b0062003207800ab600320018fe8014dc0400038902c6e000ee602c6e000e6900b1a956c00e6900b500190340058dc001cac8016c0031fb0026d810000e1c08000ee202000399c02950c00e6700b1001902c00400072ae0059000c7e400ae0800070a058dc001dbc058dc001cca016352ad801cca016a003204800b1b8003955002d80063ee0057098dc001db40400076d01e12bc00b19b00080031f5002e12094c4c6e000ed6020003b580800012a29500c012a295e0058cc80040018f9801000024a1000024e14922948040093164b000769014c9c23926a60200488b278003b380ca7800014b29e000051329ce32404fb9ac953f00093430017b9ac94ff000934300163700072960040007296004000090860f7364a67e801268600307b9b24b15fb0049a180080030494002025f9aa40200492c96000ec603202002546233f9025a338cfe41998dc001d7c0400075f014af002c634002000c79c00b080ca200063f700142d5c0163160014ab002c62c0027140da4c96000eb602678450184b258003ac80d172e00b187000beb08a031992f00568380058dc001d5c04000757014af002c614002fda89d1637c00214c05d0c0008530173d8df000853010000853014a8060090c118077511095006009b1612bc00b18100080031db002a3bbe9266018026465ed1c6e252660180279a3da38dc4c527280e0134b1b19cb7007218061390e00e4300b1af9cb700721805d390e00e4300800009d636d1c6e666b970058bc80053201802521c48e371243d09dc493e25000144ba307b1a7e00144a31b80038f40200038f40285a9ac487e01264a002e14fa13b997c4a000295d183d8d3f000a500000a5845cf634fc002958dc001c76010001c760142d4d6243f009323001a0a7d09dccce80a000528d0c6e000e39008000e3900849e3e8c28a60828a4c6363a0038dc0316e000e70c99c93c7d18514c1071c6bf40071a805edc001ca12d39278fa30a298212331afd001c6601377a4f1f46145304246750500028965300071880514e4a7d18514c1051c6c74007178062dc001dc5e92724f1f4614530424684000ea2e493c7d185bacc107145b800398bdcc93c7d185bacc109198d8a13b8038a40304247007148058d7a13b8038a402e4247007148058d4ab6007148052a1801c520142d3c0162c200142d2d6283f00931100101ba1a67cab912169e00b15f000a5780162be0010006372004d47d1ccf95044918ea8fa399f2a18a98ea8fa399f2a18c4200950c00e2100b10018f140059000c6cc00deea0263700070f8058d4ab60070f805a800c786002d8006362006f75021c070800e1d00a5009bdd4139ec6f80040502e7b1a957b0040502c6bf40070d805cf637c00208c061bba8520000100c0a540c0100c0b840070c8040002084057ba8a5000049c30960001270b9ec6f80040102e7b1a957b0040102c6bf40070b805cf637c00207c056bbbe92257801629a001000634e0044b0031292ae3712a54a801802952bc00b14b00080031a50020000141240080000513449571b89a4d2ac0600a1a052bc00b14900080031a300324a582f73292a00600a6712bc00b14700080031a1002d2cf3519a80002b613945cf635fe0015b26800c014491e0043bb29e0266800c014a46801cb7653c0cd19d000051309ca2e7b1bfe00144a39ec6f800426080004260b1b80038240200038240285a9ac487e0125e20030529a0109467400014b09ca2e7b1bfe0014a000014b29c22e7b1bfe0014ae7b1be001088200010882c6e000e07008000e0700a16a6b121f804977800d14a68042673d8df00083c1000083c10001c0a0152d31808ca55d1637c0020d05cf6363e8010682db9698c04a673d8df00082c173d8d4abd8020b058d7e800e0100b9ec6f80040480d6aefa2e12bc00b13700080031910022060991ea6e24800004e8a54018027452bc00b135000800318f002000027c400004c428dc7a9b994e7b1a957b0040a0a540c010282c6a55b003bd80a543003bd80a54018026c52a600639f0014c000b133000a8a56e3d4dd4cc8a5400600ad4a800c0154a5580162620014bde8cd8a120e010082e7b1a957b004020a540c010082c6a55b003bb80a543003bb80a540180279000b12f00097a55d83dcda258afd8024b740060f7366962bf60092dd0017c12a18600a73018c9f04a9e18029cc0612745ec6a54fec014e602e7b1be0010f40800043d02000027984128ec50a07008685cf637c0021a1000086858dc001dcc0400077301000013a84a9ac587e0125b60026b0551132a00600a3414af002c4a4002000c60c00a4065250012bc00b127000bf6a495006009f1e12bc00b125000800317f002fba92000009d14a98018e3c004842d2d6283f0092d300151eea950030052a54018026c40018e340052a00600a650b535890fc024b4400528b9df64a803004c8a16a6b121f804967800a52b77d4f29530031c480080000529b559b89a2848380428800009a50b4b58a0fc024b2c00421abac52289dc01d840601708551331af74770075f0173d8df00084e040002138142d3c01622e001027be9216a6b121f804962800c49308277328464c209dd4d013fc213ba99c2003ab80d96504280c6bf400755018596509e0000044302c6bf40075301b865b4495e00588480040018b180110304cc32da4c257801620e00100062c200400004f880000988530cb6a7c6409508b04cd8b90a1c01d2c044a85c91338d4ab600749014a86007490100000a26000b101000c04a85193b38d4ab6007470112a13a153d332780038f02685602d64f00071a068b9f00587d800635560213f70025780161f2001708f7624b84af002c3dc002000c54400b849b71258000026e1721438039e80902126dc4b1a956c00e7602950c00e7602000026c64a98018d7c0050b4b58a0fc024a8c00601b424db99c6a55b0039c80a54c00c6ba0021b6d904daa674c0000543900325cf802c3bc00315cf802c3bc00305cf802c3bc0033004013cd251646e65000022504000735012db22154ca8800088c165300073301458db6442aa99842d3c0161d20010782771248113c13b9950400029556b44f04eea6089a0427752976a268109ddcf4e038039380ba501c01c9c05d0c00083c1815df495878a2d1479a5d700390a1c01c84048318a3c09400038f80a3e3147833000586a800564f8c512285310f8c513988b998d4ab60071901000b0d1000ac462a713b28000717012ac62a713d3000586680042b18a25d13f32bc00b0cb00095634c329e998d7e800e220333942e153394508b9ec6fe0012a2abaf3b480000931492d69c12845cf637f00091194e1173d8dff000a591cb5a70cd2534ece194b92ca69d9c5305cb802c2ec0030a2a79776b00468873b44fa4a19c12567250ce194d9672509a32e720e700631d00163dce00c63a002e1001dc8171000eb9904b9db2904c6e000edc0b1a956c00edc0b50018c6c0058dc001c338016c0031090026d8098800c632002c800620e006e04c6e000ecc0b1a956c00ecc0b50018c5c0058dc001c318016c00310500370495018023306604af002c2a4002000c40c00b17802b0ac00330931030046209be24c40c01178325c7802c294002f94a7800014ce31b800385b002950030050c260000c035000e806a20000518ca980001462f73591a7e00124a2002e6429d00089f2005cd7b29f00089f2005eca6400227c80100000a67c014a800c015b0050b14480380538b1b042770074e058d7213b803a702c6a55b003a70200008a4183dcd4512c5abff00924f0010bcabb63dcd6465f8004926800b99097400227a8017b25900089ea00736004a80180284480ec55200002899cca4ba00113cc00bdcd6525f8004925800a6800c014cbbcd766d20000295cca4ba00113c400a6800c0144f4cd7604d23303804420ca3303804420b1b08cf70073e058d7467b8039f02f7359397e001248e003cd67b02531b042770073a058d7213b8039d02c6a55b0039d0232aaeb1b80039b02c52289dc01cd8183dcd4494c5a7ff009243001904d28544d07b9b14b15fb004920800bdd04b15d60089d20052c505802274801c780105154a89560300515032a3a0f4ab718028a817ba8962bac01139c00c1ee6d12c57ec01247e003400400a59460f7358ba7fc00531a009fb728ecc6c10adc01ca81635c856e00e540b1b8003950295018022e14254d62c3f00923d0012568ea536000056cc4a28adc01c981000b08b0008a415444e530007220514b3a1544cce80a0005128c6a55b0038f0200008884002c21c002a09d5d04a851802952a00600a563700071a052a0300478a55801610a00149ce27d98dc001c58144ab002c20c00302849f58d4ab6007120400002940e21272640d854e4a8200014aca6000e140c30a026c2a7a66392ad801c1811db6153b2c86000e04094cedb0a9e990b4f00583b800501284c6e000ee82f025580160ea0017a0e1010917831b8003b6080001268295600583980051af870809491085a7802c1c4002c1d62a536000056c8c6e000e09c008000124820eeb37e91000144ca307b9ac5d3fe00296b0067e6bb377513204e51ee00c5aa002c9bdc018b54005927b80316a800b20f70062d5001639ee00c5aa002ef954a78000144a11c38c313ea53c0000a500000a500000a6400002945d014000a51a18627d98740500028c4b3484e4b97b3484ecc7b1c27252bfb1c2766077f6384f4d06da71392c66da713b32169e00b0550009ce524218dc001c058011ef3b5440000a5a10000532ca6000e02400bb43da704ceb3a69c12bfce9a70ccea4b19c12c6c293dc01c217d263803842c6ba93dc01c217366c8fc0022508017fc96259b2992a6b0360091f700118d44076c46249088c1ee6b1727f800a50401748c76c46654a000014cba0f1c000a66307b9ac5c9fe00293f0069231db1199a1f18ed88d4bb14f18ed0d030238d8525b803ab1b09cb700756361196e00eac6c1f2dc01d58d83a5b803abdd2533a801124c00bdd2629bf40089260058d8225b803acacfbbb3567a30a29860000062a50016214e00c54a00295600581c800582b8212025b0070400e60802dc2de0ae0948100007ac806580620031508008000ef6802c800611e0060f2578370808820e000003d5c02e0801cbd0068723c95e0dc20a213e340004a20c400000885010000847017406a00314e800b60018458014cc4f8d00012782000049e08000220c04000211404000093604206a00314d800b60018448014c9f128000a670000093204001843801958004127c457c4a00028900000a24000092e06000610a00400002929004000029c4d0f137e8500014b4080024a813443780426000024981c00061020064a0030ed2d40003bba008423948279938f400223d80173251e800447b00307358f8fe00123a6002215d7d21980007764010393810973274e8004477002e64a9d00088ee005cd8329f00088ee0060e6b1f4fc002473c0060f7353462bf60091cf001098e4e0466c5e5df5500080289b2801fe1e46e268004014b630072e1e46e667c4a000289442d3c01602e00137827712fa1400052c33b78277333d164627732f8d0001210996b2cb5b99a4c6a55d801e66017c540004c8e10000393200a54c00c4f6002d425c0189ec0052f293e6a0002799b1a957600798806136000134b1a99ec00e4b8030ee4bdaa4a136352afd8024c5f35000134cd8d4abb003cbc0309b00009d63533d801c95005f9e4bc2653831a957d8022e819460c6a55f6008ba06d29af09274a0f6352afd8025900002596d57b49d283d8d4abf6009252cf35bc25d283d8d4abf600959520c6a55f6008ae05ce79ade33000022a81000081701682c1a800c4da002d80060b60066d28b8840007918060400102a026bb4a40000274610001e42018100040980b2707006269001512dad4000048e080030550020000147c8028939492d04f6c401094f73686652926adcccd73dc0189840050b4f005ff5001129256277534acafac4eee69eb6cc249240100488c808009584f69f5b6632df4d3eb6cca690040124d943f5b66528d4ca1fadb339987b1a95760078580400071c4014a9801894c005a84b803129800a06bda2000607e0062e008a440ef0929400012ccf4e881de32a50000492d9ce881de534a6ce881de735bc1de122000606a0061a0092c6f0778c935f1bc1de52ced5f1bc1de733e3400049c2e000008a416a003120800b60018178019b4a27c540004f394000302d002d5e00ab55000bbfb5a4f9a80009a66008026c47df7d6825f3500013b300401322fabefad0ccdf0748248ce77c1d2196520e00c46a002e79df0748a64fab021244cdbeac08ca7be5b7d58129f96db0d58139980006032005abc01568200178a50000488a34914a500004b398c935420003ee80c080020781349712404f2e3c9e0ccd38a28a539a406107e32e5becc0e2e6c194f800440700326b18410cb96fb3038d08000fa202d8500040302fd84d0420003e780b6140010040ec400004960b836e40000492088000009a857757401b180361694668cefb2a600620d0016a12e00c41a0026b1bee2600000a274019a9251da26c0143820444ce980000ad927989f768a09c999b69549e0001270e6adadae72931c4ce5400001422000cf480200001446802896bd9db9e70040000288b005d22938265797b7130b4f005f89001379289dccc000cf08028500366cdaaccf30992a60061ef0016a12e00c3de0029baf6b3b6008000050fe00cc99346dbbca6361e28a85a0431e0496000009b122d30431e14a00000a240019d30040000287700644c9698218f0e6875005657308cd93008c000ce78028b4c10c6809ca7eae6118d00808d24104776c6220891d8208eed8c4431470b60823bb63111460000f1e02e0801dea01b827c300011082105a04c27c18000928541f1c00047c31010046b03a09cac513e0c00048c2000048c2f8e00023a1a2202008d204000095872b149f26000242142272804013633d3559af9b00012e329e000052ca7800014ccc01004c8c9e73558133e4c0004a8ce50080279d5c3581294f00002947a7ae1ac19a465c0008986719700022617c980009119ca01004eec5bac09400008ba040007718050746692afa3c604a91970002346efe8f18333e380008b18808022b812303566880001122e8bf800112301ab349545075812a465c0008a6d6283ac19d945c0186dc005b08b8030db800b5f170061b70017c700011b1010044f03469d34430740d73dc0186d40066d285180004420c404011d82db076b451800047c261101004720d83b5a4d73dc0186bc00482006214e00c35e0038c1240ad04a3504000111408000ecb00cb2792056867a0a0010052c29e4813622a600004410285a7802f9e8009240971532b4a9204b8aa980001168200008f410001d8601582408513b28ac100004760c0003b0402152408513d3549f056321c232a87eda0921780188538030ce800e12c1d604a5934b07583332e990889960b06184ecba4cb06184f4d078a12e211e688416908f349ae7b8030c680087c00c429c0186340050ef09e04a5183dcd62e9ff00140e802bcfef09e0cd83786713b2800002899097786713d3728d2707b58957ef802b928015b2ee4af389f98de134653d28f4ef09a329f994c4b9a76008dac0110fa22248630fa22650ebc61f4454c20b2942247b95a25b7b95a40500614deca09528c1ee6b174ff800a00c015e4537b2867674700616f0016ca8e00c2de002d8d1c0185bc005b0a38030b7800b5f4700616f0016ba8e00c2de0034010047306e73ad0cd309bdf49d949370e3efa4fccf860002261306a12e00c2d20029eaf684f8e00022218b1a9576007f858d4c7600742805f75f6f0913e380008f18b1a9576007e858d4c7600741806ebede125ea00c429c01858c005a84b8030b180090556bede3283dd39458d4a9fec015b24a307b9ac5d3fe0029e6015e3d56bede538b3d56bede730ba7005ef1001c7e64aecc3a24be0058c903656b987ac94e0748a806cad730f5929c0e919ec6a55d801fc5833aac8b79c84b60ceab22de7225cbac13ab92bc062480abac13ab92bc0a2a70805ee5328dfa00467600bdc9a315d6008cec010b2aeb04eae4af038c4abac13ab929c0e714ca4bac13ab929c0e71ae05ec0228026e0800021e4057800000821806e10000e47803303606600c508b00009841082401004990320200251053b284580004fc2000027e1e240100497032020024f077b15088c0002b6000087101421ee4498a4f5c02329005b000c958029697d9b0de0363dc893149eb80464e00b6001929005cb78b026111800056c000c93802000014cb00a54a28d42697322d466111800056c00010d202f7224c527ae01190802d800648c01728e33098400043380b96f2ecc66844c000299c00008650161ee4498a4f5c0231d005b000c8f802b6d629a844c00028900000a24000218c04000028467b9126293d7008c6c016c00323a00b6f51404c28600014b4800086101566f544cc668400042f80c610200895018100042f80cd792c09761d792c1993b53cd42502300bdca649bf4008c440184fa9e6a339f53c7caa9a401004b20c8080090875314b18000643401b1006a4f4cd512000014230003216008000052bc02979d70c6ea760019090052f3ae39deee6000080b8041acae18dd4a31a6b2b8637733dcd6425f800482c8008000404c02275f33cdd4b9b464be00117f8028a6cebe679bb98000211405c1a800c222002d80063fc014bc400010860200004943c35001843c005b000c7e802e68a400008ee0400004e89000038ac0295300308680098a39a6a3a8100001362000014c8000e2900a54c00c21600317633404ccaec7b854cce980008e20654c000471031a600023881a2000238817d300011c40f25f3efb22ae6000046f0285a7802f4c80098cb0084babb1960119800070f8052a6006101001274bda41b74bc254df6dd2f19986d4a2900401222fa5cd5a520080259b6ae6a129260001c26014a980183d4004c65b5735198710142d3c017a1c0044b6ae66094c02af688120b78492a52482de329cd2482de53423800048422052d1d142580004b8a29a25444942580004a8e5d4d12a265088c0002b600000a3a805a65d4d12a2a72ebe9e4a8b99197504b12a2a52d3ef88a67a6929f00012b29b00012b094f8000957ca7c0004ae3bd3fffa091c62a30810044302f1299c913604800273a010682c4a67a49a8f34162533f29460f7358b9ffc0051940289b3da122048e11a11c000252190000047609c00003b780ac62847000093840000938400011c82000048a0880000eda0232844c000299c000013e2d1a45422600014480000513000009d10a749b0b4ea66130c21cd400004ac3114c21c09800009484530916a33a7d8d16a5342580004b2e804a5096000124ce5800089c19e405a9790084cf86000223063081004460c08002168160c5100002210700007550106820c0929808009a5d15341060ca93c00047433010013b3954d0418530682040464a202008c85ab26820404a5118b26820404e6000045420003a48085e511100bca4000027984580004f21e97b50640c25f4bc2794bb82de330eebda48056ebc2548000822055123aa3184a8e0728ce8ea8c611e29c0e5152580008d531d518c23c5381ce3581c0d8006214015cc20000464220000089416c00310600cc51800080e0489460800971959a294a000202818cb00004f3202002546395cd3546000201810000134ca30400498acf59a0266cf18e6819a518200259ab4f9a52800087414daed7c094a00021b06cf5daf83300030e600b6651460002170530a99b4a300010a832f54cc2524b7aa6633511a9424d6a5153e6ad25c8df35094238df3519a28df0d27665c5e50986c0030ba00b17b5e122940004020a6b62f6bc64a500010f0db5b17b5e528001857004000029ec062a5b5b17b5e7329ad946b8f008c401750b78c89cf6352a1ec01329008245d42de524f7359397e0012e9400ca307b9ac5cffe0029cc05127245d42de72f7359397e0012e8c00ca307b9ac5cffe0029c406927245d42de73441ef14727a4440d87bc51c9f929a00009e672c00013c836c3bc5381c22800004d341e1b61de29c0e31f0d908778a70394642c8ef14e070892f782c8ef16b10728a8de0b23bc5ac41ca35c1540db8400008cc1182e2000024104c241a800c08e003298a55c0310a7006045001c609da66a6a10001d0819657753013400200a54d5dd0411332169e00bba60025df42a2530100132278ebbe854cc000027440007320561dac27253630000e5c0875dac2767aea2194f4c000c11802cf99b489597ccc257565f3319800071a05232f693aab19784a8f4063cab1978ccce558c1c9e995058a292459a4d40310a7006023001c31922c094b27c648b06621f192e4454cb238e574513f2854618ae9403846a30c5756321c6353fb5a130d400601500191bf6824520200244515b8dfb432520200259b6b71bf68a5000012480033f4020000144202972dadc6fda39ca6b69cfda004671bfce63223b5e37f9cca4899eb841fe53008b1cf5c20ff2980c697ca0940000778566f942741e3803b4200008985721df6880001110900003ac26f0cf8249d078e00e90c649429d07fc7009e400011e2d5bc33e194649429d07fc7009a400004d2000ce700cd39ab7867c5319250a741ff1c027400004e8cd5bc34eddcce83c7007185de19d02324c51de19d02528bf1de19d0273a7e33c33a26e0460001cc4a3bed080019b201697e37c122741e3803b2e57e37c324d80066a8056ad95f8df14a37ed95f8df1ccac017804daa020001ca406301a800cf8400b600199e015cbbb7408000727011c00000f840b50019ef8016c003334030185d5a641000040502000ccb0086011e1000040302000cc900800022081381e20001c4a010000245078193dcd64a7f8004b1b002f735919fe0012c6c00bdac9ec00238601000047a08be2a7c030001522400007ae0429be6cecf92f809ab2f92f81993df25f053e29e528267c0c0004e8d00001e68109d49f33000136334000f2c0bac113ea7ccc0004c8cd0003c903790413933a00070d01179208276683e20020b060099490413d3bc91ce49e99e1e93e923d0003fe0934f49c95289cd3d276648184fa4eca80309f49d98c1d0003bd0265dd4400004842e8001dd81649ce00cecc00a1511b89294f000028448a192738033b1002231511b994a9800014cd28d3800028c5174840045431cac62a237532a600005138b5631511bb9953000029651a70000533835631511bb984629238dd4b6b718a48e37731a4e5e0000a83019ae3c0174e40064b8f005d3900182e3c0174e40050b8f005d39001b5a299b9940001e504d3efa29200078c11d0f926dcc9490003c20dc43e49b7528d272f000057b020aabbbfa65c08c57802a2c400305e00a8b1000af6a1000321c02d99410ed366d0ad29b309170a1a53663253100013a334000f30e3b2b0d29b329531000136334000f1080000513b9561a5366734de4d424a64c023024b8694d99ca75fa56125326011839fa561253260318c34c38e65240f869871cce5e0278490514c02335e502081d00038502f6bca09cf6352af6008785ed4ab60070605d2eaf685400004342e8001c08170babc2440000498b9ec6a55ec010b0bda956c00ef82df85d5e324000c6300e11257e1740ad72c610080000513274af85d023408f80d8bdc019b8801641ce00cdc400b10a70066e2005a84b8033710023a57c2e9725a0c6b026bc01510a00192f00544280062bc01510a00182f0054428005ebc01510a00172f0054428005abc01510a00162f00544280052bc00ba060029d1a25bb5a045000316c02650bbfde32200062c8064bc0151020014cc2eff7949208d985dfef397b9ac9d3f0009556005ee6b254fc0025558018c0171b2177e08d0632481b2177e381c22845cf6352a3f600a594e1173d8d4abfd80295a5e1b2177e381c63091b2177e381c628a48d90bbf1c0e519d304da3c50a868479a26e7613c092400002445d6ec27832a1000052b7bf5bb09e14ceb7417cf0a5c35ba0be7873385fbc1226000187201108a8617ef0c9000009918cb00004c880030dc02000027c5330c2fde29519600009e524a566185fbc73159083ffbc008d642ba7e106831912bc2fde2926c92bc2fde396e6ca6e17de00466bc0150a200192f00542880062bc0150a200182f0054288005ebc0150a200137e3bcdb54940abda02d81021aa2de52040001f9050cf308ea578044100007dc1281fcf308ea5780c427c0007d41b023ffcf308ea5781444f8000f98200004a4260c6ffcf308ea5781c4800004c43940186ffcf308ea5782450003064027048f9867bce61352f80163ee6b274fc0025368011ef633de7309a97c00d181867bce61352b870162818c33de7309a95c380d19ae9c0172dc0064ba7005cb70018ae9c0172dc0060ba7005cb70017ae9c0172dc005cba7005cb70016ae9c0172dc0058ba7005cb700142e9c0172dc006d3b0e8f63897696891920c33de7309a95c01cb1501867bce61352b80396348c20bf392d8e48ec20fce4ec0116656c20fce4ec031982fce1c22913ac20bf38708e4aa4107e70c200459fc06822149041f9c39868519f0001e61239dd1c1213e4ee8e0914153ba38649f0001f448718a9dd1c5290c718a9dd1c7345e00a81b000cd7802a06c00325e00a81b000c57802a06c00305e00a81b000bd7802a06c002e5e00a81b000b57802a06c002c5e00a81b000a5780172640053a6d312ddad06328618a1ddc850e318462a72531c72f9118a1c999c011b925021e964b4137e52412171201f949048972810013508adf9490c93dcd64e5f8004a370028000cc203013d6fca48a5ee6b272fc00251a80100000a5844c00029400197c06827adf94914c274d77e52472a707b9ac5cbfc004e8c9bc74eff292008eb0ce9dfe54ea05187e545b99162fbdf9516ea4a6b97005c790010000134beef7e545bb97b9ac92e7fc004a270034656cf7ca89702339600a7f7000c658029fdc00309600a7f7000be58029fdc002e9600a7f7000b658029fdc002c9600a7f7000c1ee6a1726293ff804a25003454f4da625d84ed12242101f9612764400004b8c2380004b88e5b74a53c0000a25088470000951882b92d1294e11f0000a5844c0002961130000a64000093181bc5725a6694000122308cb080091199af92d32ef9b35aa44534df0e00024993e1c0004920a65f2d32954178a65f2d531b54541842daa4000026c7000004c430d36ea64665342d132920c5a6667945a254800013af91ce4b62d5373b6e93b943235a650a7943235aa66e4525efe72209537f39104cd400656a005b000c4602bad972a76404480d4006566005b000c4203536cb953d2040001e3819812bc00b88a002000c3e022809611a7b5941c22080003c502000108829503004220a57801710c004001874040002018167b8469ed6507288507b9b1f80024f88017b9b0780024f880173d8001132020000899010000802052a01802421101f3dc234f6b2839c44c3dd2e00044b80d107b9b2f80024f78014c806009715ca20021f061e7fcee130d6b501cb120000132308b00009917ba5c000895010000136307b9b2f80024f68014c806009515ca20021d05c44ff9dc261ad6a039a284580004f28846939707009e648aa8227fcee130d6b501cf184580004d28846939707009a655044ff9dfc4c35ad40702184580004ea211a4e5c1c02761000c2202aa089ff3fb8986b5a80e04319c81c0203060f7365f00049e5003ee7fcee130d6b501cd13272700653e0053201802570cff9dc261ad6a039a24c425c0194e8014a818021e1425ab505e012784008a2aba2ca1489243c021a1707510a8925490980e0134a9cf921331c02695490980e0136324a838021619e95d442a655242603804c8800009916212e00ca5c00b100194b8016400302808eb2ba88554d81dfd115324000026962003293002c8006010112bbfa22aa54008013abd4caefe88ab9995d340ca99222eae9a06554b9e0c000ad84baba68195733c4003fc2e2555dd910ca823e2001fa14555d28706541185e2ba68195729ee9000f90bc55e2f5a032a08fba4003dc22af17a10b0ca86300007a852bc00b826002c1941214e6a4ce011a40a16ae00b822002956005c1100140ca13dcd83c00126fc00b9ec0008ce04000119c0a9a120049bf0021081b44f74b80011940c1ee6cbe000937a005728800851866610309247ba5c0008c6060f7365f00049bb002b94400418eed9840c654a792f6cc206534a18001e464e9b308194a425ab505e0126d400cc433a6cc206731d3cb426301182f0053c18005ebc014f060010000fa95e005c010015c7de824a83003fa0f40000c640b578029e04002d994092f0c00fd823a1eb984824bc3003f20d1d90f5cca424a806009385c18800c99400b200189816f8ec87ae6722c84700009241000024904000113c0b578029de40029500600991206fe7c8ea98044a13c00024705ee9f000226819c00009a53300c013cce0000916065afbf9f23aa6031525301c0242184f000091417ba7c00089606700002753300c0134ce0000912077d7dfcf91d53028e4e4e00c97400a6403004b8d16fcd2449203804a8800012a284b56a0bc024cf8011d5574a1130000a6712a018024c50a6ad21780499d002e0eea15129508cd09b0700a255342601c028944d20380488c1ee6a66b57dc01266c00baceeea153319ddd42aa65b7455e2a653201802547357455e2aa6847000092854000011d82d5e00a765000b83109700649e0041728a12c00024617ba5c0008e41900801250ca000095c1654e2ed284b00009085ee9700023705939380324b0032010024619400012a837b9c5c2531f29f00012e330e6ca7e0008d41a597b9c5c6674c0000552f95380009519d3000015233d29f5ce2e53f2a70001262e6ca9e0008c419e947ce717299522939701c02a990a735267008bc1a194bbe717299d3000015aeb2977ce536b9a4a8d338b94d04a58b4ce2e7327c03803e8c5f00e00fa358fd688afcfa264bcbe7124ab9de5f399567cef2f9d4c9cf8ef2f9dcc409409d038c084827001c6042427ba3c0008a84c2151cc38c0948987ba3c000898400009086ca8e61c604e4a64000264672a00013228c62a330c602022a5520862a330c602063380c545a28c6020629d4bb8c545a28c6020a3214d5a42f0092c20060252223066190beacf400424f4a94888c198642fab3d0030a368a94888c198642fab3d0050ca38029cb400308e00a72d000be38029cb4002e8e00a72d000bdd1e00046c1ee6c7e00092b60060f735115a93f780495b0033129cace5372bfa2446c5ce00c85400b60e700642a005af73803215002d539c0190a8016b940190a8016a1ce00c85400b5d8029cac0030a386f65cbe21194344258024d8003f0012f00137008000d4c802000687a0052a300343d0020006a5a006e02000352e00a541801e120109004af002dd0800da804c092f0c00f0700be000d4a802ec01b6092f0c00f0500be000d4980305bf802dce800800041c80ec200035250020001f5e014a8060093c17825006284580004e8d107358f97e001252400a54018027c78192426c00026c71ee6b272fc0024a38014cc03004e890df8c552c26c000264400002896b818002897b9ac9cbf000928a0053300c01362000014cbbfc66d25301c02470613600013ca660180264797c66ba93380342b00309b00009a53300c013cf1f8cd5278029c440033800082b014cc03004d3c2dd3537c03803fa80c9f00e00fea0317c03803fa80b9f03803427002d7c0e00d09c00bdcd6425f800493d002f803007f5014be01c01fd4050f807007f5017c51114c5524892407009785c849c01a128016a12700684a0040003f980c1ee6a24962d5ff80493b0022aa92422600014224180001a1180183dcd4494c5a7ff009272005a0995755342601c0295508cd09b0700a655342601c029954d0980700a0854d74d0986700a0866849c01a108017b9ac4ca6b57fc0124dc00d3132aed0898000512821c42a25508cd09b0700a554d0980700a554d0980700a51535d342619c029466849c01a0e801959e1c42a66c61ae06000a31000341b002235e2a252a684c0380508a9ae9a130ce014233424e00d06400cacf1af15335342601c0299535d342619c02999a12700682e006326c6bc554d2b082bc54ca9610578a99912480e012629900c012632800350100393ae9a9512912480e012229900c01223280034ff0020000144dddd352a66ca8ba6a554c89240700926da0dad41a2e50f7341486540e218ce6bd2c51ec01247400e80c4c2541801f4c0441095358b0fc0248d801697e29000009916b830004c8a541801f440400004f8a12a6b161f80491900255bf35088c0002b6000013a20016d9c0044b5fe04ca5afb0c19900801230a9cb59b68614c79cb690af316095002004ecb475e62c330a2dba48db5a22d12a56b8180029696b445a26a3d688b4ca402004a8e5e3d688b54ce428e00df5802d428e00df58029506007b9014254d62c3f009202004e751422c000262110000b69e0022fb3e92426c00027c488585f138952c22600014b09b00009d100000a669617c4e2684d80004d8d3e17c4e65322d549f0be2753505f7c4e6536f20bef89d4d26f05f7c4ee66c0cd9389299866c9cca52e619b27530a9aad142a702335c30004b43a00001e7c04002d9b800a8294fa26b92a198025614a8060095852a0c00f3a02956005b3500149cc533924d70c00129080001290800079b014000b66600225cc533b2d7254330049c29500c01270a541801e640400002952ac00b662002238c154056b9a1130000a25086c860009285b230552f194a708a55e0c014b29a5580c014b29a5580c014cca6d72558cc014cb66950cc01230d2c60aa5e33235c0c00144b6430004843172c154bca529a5580c014b29b5c956330052b66950cc012e309aae582a979cd089800050890d90c0012a31b1c154bca52366950cc0126309ab6382a979cc39bb386a0f008ecd2a19802596d1f670d41e01196170c70552f39502e18e0aa5e732541801e0c05c1c76a88000092846d52612a0c00ffc0800012308f6dba952800015b24c04009085d67ec5a26aaa3d8b4cc00001449c3e3f62d334a1f1d7235aa648a7475689422600014b079ba3ab4cca176ead32d59c2edd5aa65018a11600013a344840009185d3284580004d8800009b1c908001210cf62a89000025c6694becdcba828266c573cd522b9e6d298a4a89e99aa44f4cd80d46ec214384441761a8dd84287289226f9761a8dd8428738a536b92ac6600a5536be5d86a37610a1d235f28721a8dd8428748a3d3ca321506d84141cb192f0c00f340adf802999c003b046d8517c03803c903b145f00e00f1c0c16fe00b5be00295006009841082e039464c0001462c0001a338014a8018028211018c54e6b173a3ff80091160051ee6b274fc0024458014cc03004f438dc8719b47cc3803c1028a4e00c029453300c013b0bbb0ee2b33ca99c01b710053300c01390ba27ee2b3353c014cae0014cc03004dc2f08b88accce6b1738bff800910600513300c01350b749326a8f987007e4100000a56b818002953300c01330efc93204f5267006da40172a67006da401e792b4acca421095358b0fc0243e801692251d52b5c0c0014a000014ca12a6b161f80487b0034244a3b15ce48895ab9c91330d4368894db6ea1b44cccc03004e8e0f6ea1b454ce424e00dac802d424e00dac8020016afc004d5528c98000289420000dab80342558016af4005a4995755194d09e0700a554d0980700a554d0980700a654d74d0986700a666849c01b550055342601c028c5134f005abb001a62655d884ab002d5c80090c78544a6849c01b510055342601c02998d9c31e15330001b4f004ba6a544aa684c03805289dd352a668c9800028944ab002d588008a8412835dceb6a38a3460000a5453aa104a0d773ada9232a8414ec35dceb6a48bc50a1066c1db83526a0d19894082506bb990e3128cb00004c8c694104a0d77321ca2800004f30e2820941aee6439c65c38608412835dcc8748c72ce220a81db8240e58c7a11c1aee643844a1c11c1aee6438c53eb0258bb990e1190b4f005a99001000b532002b026406dc1000041702d73000417037090b4f005a93001180e284580004c8900001e9404c03f14a13600013ccc02004c42ac7df9a84d80004d34c02004f8e0cffe04ee5bff8330001b23006022f96920001b21004562b904a954b58ae4334d57c97c865b33af92c36a730b6c7a444ad6d88c4a00000a6696b6c462687d6d88ccceca7d6d88d4d439db1199436e1cf7d646e684700009285412068c508e000123080001230800012382d70c001238232844c00028946b980020f05ae1800245048a1c358a845ae36000a56b8180029400020d04000090c16b818002996b8180028c5a55eb36000082c189be2cd6b980020905ae180025e100000a516be2c09a2c6b80040e0c18d700081c10fcada814158aff2b099ae1800252111c8da804138ac71184c028a2ca2080010d0a0a294d00004d8ce00004d279c429a9a00009919c00009d8526e001090caf10a04dcd0a694500020a14d39a1409450002061a29cd0a04d2b0a69221d58a04a88756281309651404b2904a96d5372ca1609c99650b0cd6393e8242d3c0168f400640c727d080003cf03c046d1c4ec8a402004a8aa965a368e27e4b240200498d996b8b4700e115130001acf00600a996b8b4700e31d668020a996b8b430c0728c332d51f513f299599753d401c2301f93b9d9122423f2773d24379c23f2773f2a470052d480058d3047c836384678206128000022d0462ca000011582638a532000134cc10004d8cc0801148318ae39a9900009d9820009919810022706915c73650e469a429e4d0252d3c9a0cc00004b317ad1690bf522094acc1ed4882610828a2219a14d29820009e6604008a85fbe68502534c317be685066f7cd32aca60d668824863a6b34432edae9acd114d2b0a6898eb14092981002294cec758a0ca604008da4ec758a0cc4b284b25944b80a5b4859a910d2a6909f072c53321a910d2a6909f072c64a83003c1808300302fc04bc3003c0808e60800021e814bc3003ff0307e00a56b000c0628508e00012108835c30004a60cc108085a5ac507e012cb802a00c514229560c012e29500c012e2d725433004a20a5403004a20a54030049f0285a9ac487e012ca802930419a508e00012a200004a8b5c300049e0800012782000049d02885a5ac507e012c9802250418128452ac18024c52a018024c5ae4a8660093414a8060093414a806009360400002950b535890fc02591004472820c19a534ab018028945250d7460ff9c024b05494460fe1c024b05494460fe1c024c814a8060091100002445cd63d707e00258f0062a504a96994a708a55e0c014b089800052a9286ba117fce012482a4a2117f0e012482a4a2117f0e0125c0c229560c012cc2380004b307358f5c7f80096340183c6504a96a9a114ab060092611c000249835cd04a96a94229560c012b08e00012b46b9a0952d532540300491022085a9ac487e012c38031389ae18002410400009041000025c44714884a8060091a04000095142d4d6243f00960c0108639a91494460fe1c024c5494422fe1c02458100000a660e6b1eb8ff0012c0803273c238099494460fe1c02444000028966cf08e0665cf8470334232560c0124c6430ca04a602004ac2ef0c3283330a4a2117f0e012040c1cd63d71fe002577005536a8800009115250d7460ff9c024215251183f87009085e76dd29c00012ca9286ce307fce012e29b0ce2d12925494422fe1c025b06839ac7ae3fc004ae200bae19c5a66514ab06009552ae1bf72d5310db7452a18b4493ec550c5a650e7c550c5aa64a8060093c19071a6bda2104a806009341000024e121935e1250898000508900000494211c735229288c1fc380492080000532e6b1eb83f0012af803151c63809a4a2117f0e012383089800051307358f5c7f800957401533638c7033494460fe1c025c40000294c71f6583341cd63d71fe0025590060e30c1812a0e6b1eb8ff0012ab802f38c3060cd251183f870091119c6ada1853000012c8f72da4a4a2307f0e012b0b9ac7ae0fc004aa200c543d8b04a928845fc3804a4307358f5c7f800953c0183ce1ec5866e06d5148400095174b2dba592100024c666c8b44a9384000a26a4973645a669384000a5929f1b22d5300001249ac7645a6519dac7241f6b98bbb744023ab44929288c1fc380492e6b1eb83f00129d8031250475699525108bf870095839ac7ae3fc004a7200c0d32823ab54c168168a86d54b4109200001362d7060009b1baaa5a08ca74c000056d088c0002a94c6897554b412994f9552d04e66b80c0015a25d7f556827332db9376825352552d0464b262b2552d04a50000051215ac954b4139d5fb4d41a0808c164d49f966916a8e2915593527e59a45aa48c16fe00b2da0029786007d818a48a990485a7802cb5800800596b001302781a6094f4261c020d054d73d09e700834183c250000082c16b980020b0462940001230c25800048c2a7a130e010482a6b9e84f3804120a8e29424a000144a4a708a9e84fc380508ca708a9ae7a13fce01422a8bd09c70081c10000242194e1153d09f8700a519b5b1cd461397800052c67400014b28c26a7a13f0e014cca309a9ae7a13fce014caa6f4271c020506700004b8ca309a9e84fc380518c6d368e0269400012a3396ab881284b000093182000402080000532abb55c41994f4261c021e1000087860c7380043c26de4d02509600012cc100021a100000a531dbc9a0cd354304009255041002498020042c2d7419002161568a04094a000095920004242d73da2810664945111c492b4a69424a7a1361c02798494f426c3804e8c24b5ca04a0000134800009b154cb5ca0cd4c60d72853377cb9409254be5ca0ca68b3e5ca0cd14000865d718204941cf5c60832fa79eb8c33d7312ca09d4b285a0a5945c2835054b69000009d12000004cc2a5142c12a664709654404d12259652b199184cb2da463319451604a84000275921945160cc3218d3483e18d0252be18d066000025933c09a50109e04094e8e13c19ea98843bca28454f4278700965363ded2539635e097c9e58d786644777b450e76f049318e76f0cbd8e31cee2f5cd2385512010b8026470aa2404000385402950c00e1500c043be3855720495030041702b802c013cc237860aa18824a80c0114829003bcf308de182a8e21040303dcd6423f800496200a600c0104c0940e8a33fb984fc304505888000097840000904173cc00090417b9ac847f00092bc014c01802088100002430618a33fb984fc3045068929289ca1a0e0144a92894e1a0e0144800012d0a2132820e012d0c6000d43802a098618a33fb984fc3045078a9289ca1a0e014aa4a25386838052800012b08000052a5400c014a84ca083804ac31800350a008000050c348618a33fb984fc3045078d29e00005089000004a4284ca083804a431800364c02210c326ccfee613f0c114010b9e60004a42921cf4ca0e3804a42f4e1864d99fdcc27e182280619385cf0600056a132820e01270b9b86193667f73098e8608a02866d71c001250c9ae380024a1429ae4ca0f380494284b5d283c601250a70c31467f732f8608a0f191ea3b4b1c22a5cf0c000a573863b4b1c22e651da592f48b94a08669693a2208ca4a253868380512a4a2728683805120000488a5400c0144a2132820e012232107904508b952512a4341c02953400600a53e3820e4128110460105e484a0441176b841792129f11146251841c0239446103008e530060084c1abda328991f280e00eda02f735908fe001247802f54070076d014c0180211069318ca2644a1802917c002a8600a45f000a600c010783612c651322f0000b1b600230a204008e861118a2e2204008d8623149080000464284a9ac587e01242802e15519aa573c30002940000299000045c284a9ac587e01241803415519b2055dce094c018020105c9755dce19800004d236a9f03094ed218029134002e354f818cc00008d1581a8cd247b9b04b14fb0048ee00be4d8c09510000295ee6b209a2d5ff0048ea00cee3c9b183300002390bc26c60ca789550613630e6aa109b31e008c6d509db76dd136edba49369b72d1294f00002965274db96999e30ee5a65b4e19a30a9055c711c67a1238039e80b9091c01cf4050b4f0058af001000b15e002704e000039d808409560058ad00171c25410983804542a73e084f1c022a1821238039c80aa084c1c023e14413c0162ac0063311000008985cf600044c200039b80800023a14ab002c548009a6294e00004f319e00009e5504260e01110a9cf8213c70088860848e00e6a02a821307008d85104f0058a700165e99aa73e084f1c023c673d80011e2e4247007330170800e6602f38ae9809a73e084f1c02345cf60004689c570c3c333171cd241196380955109838044434020044434800344e008e9b1963819a746597d8328b9e32cbec2980007250139ca12a084c1c0224467289c848e00e4202e1001c8405829e7692a484c1c0229901002291cdd34e09721238038e80b840071d0198949a704c95600588d00131a848f1a888821238038b80bdcd4aa0c5bfc0121c802e5c58f4800004f2e78c0009e60848e00e2a02f7352a8316ff00486e00a87111894a58711199e72c399eb51b9a0848e00e1e02855646249f042670070d017a123803868098455646653821338038580ce084dc01a2e014b8e115591a99cfc00080c1181b00002c3d800a85a9f4139e9563004020a540c01008295030041902956005879001495a9f4273f00021e10000878400020b8110000b0ee00216a7d139e956300434295030043429503004150200004b8a5580161d40045e2d9c92946134abc180289849400028994e114abc1802894212a0600858400021617896f16ceca5184dcf4abf1802961273d700029653845cf4abf180295cf0c000a573c300029973d2ac6008485cfc0008485c5a2be1e8724806339e95630041c2e7e00041c32257c35387248062e86000414298030041429e2be1a9c39240519b37255cc01030b64ee0008185b17255cc01030b60ee000818415f0f433152018b9e9563004042e7e000404302d15f0f6a2a40319d0c000871740ba0f2dad7227452ac60085193683d0e5b1a04491d0c00083145341e872d8d062a4000052ca9800014ae8a558c010233491a0f4396c68319046683d0e5b1a1453c14119a0f4396c6871a08cd07a198bb1a246381ee0800021704000205046138000040608c5c4410020105ee38a44000009d18820043c2d8c73549c40005332524b88e02674c000056ceca4ce3819929f08e06618af7812a200009d6c7f15ef0660000259606569a400004922d66d02596d66d06673e0ac6008517d9ca288200418b9ebced2473e0ac60081152d69c1294e1173d2afc600a588200432a396b4e1989434f3865305069e70cced504a470c4ed3211e2571c313b5c8b00c9b9c6136811200001348b8c9b9c61368316b7ae326e7184da1464a326e7e944da0c482864dcfd289b428a62419373f4a26d0a325925046494273cc0009385c0492888e000009285e3dc96939e300027973c60004e8b9e600048c2e36f624129a6000013620000484227b7b1219ee7b554a48a673cc0009511927b1209273cc0009313293d890ca74000091112ca4f62453364e38002591a8524124e798001248c5ba852432d9b8e00095a4b750a486660c40000488b09e294880009652d2cf3524c2b94f0132eb96356198de512ec3bda5530af04aa52d30af0cca571c2e5aa9a5eca72404302540182c820040104c0ba610000237046080100411033111c4a320004820a839ac5c1f1fe0025320174a629000009e632c00013a32100025e18cb00004cc2e6b1707cbf80094b805d52d33534800009b1a51900025a100001310b9ac5c1f1fe00252a0193ca98098cb00004c8c84000958692596d0269464000948687358b83e3fc004a440300d334a4200049c319600009b17358b83e5fc004a3c03230530129c650b8037702893c60a6066908001230c6580002797546bcd293c77812971928e78ef066c94640009516b529a400002697b96d94094e00004ece3285c01b581549e5b65066c1b6502494ca0db2832a1941b65066a1e068a24a14e8c347009317c6e34d2400002444e7b9a04a50a7461a3804b2000014a57cf734198000092467b822c329429d1868e012b324b70458660fb6e89f0006a28046eef9689242bf77cb4cb9d37eef96a9a004010b0c1e28420e03c511000004b89d519c54c94c20004f3300802546700069206365d519c554a000024c46f2ea8ce2ae62f87005f56004dc55519a62a08c35471d4aa92728f5471d4ab945f0e00be94009a86aa31545411844f1754c8a2f87005f42005d513c5d552486fd513c5d572a093d545e17a823040e0a080010f0c2000d9828c28a14100021a15084001b105851454000042c2933429a4000026c40002121c2f9a14097c001a360192657cd0a0ce57cd56c8a67c001a2e0118f9aec90ca6e4251c020214b9df35d922989ad4f04924be6b53c32893be6b53c53250604d125120c102498e5241820ca114ca4832cd5cccb2824b065b4220061045864400004b2260c208b14936bd30610458e5492137006b14eb3c50986cadea8574280218e1303995bd5098282c4434c1303995bd509828344950c1303995bd5098283c5cd450c13039fbd5098283c6e202e010001bbc04602a201e04bc02660970000020b4066138640d4394c5a47f0090680562904001250c8020095c17e8e29512080024619004012a8399c7353a600002b600002421c4a9731c04c8a52691c0cd6949a572f29a25e0801efc061b9736cac6695cb9cad6b2980000964ea92470129264dd248e066737492d889973262513c1003d980f161246cc5a443c1003d880800009d100001390a9db3109527800014cc94b2ced988cd9477db3129b292eb6625308c36cc4651882c09c61b6625362ad7e212538000134aacf5afc465fad9eb5f894d2f5f8849000022704c69bd7e2329d2f988cc93b1693ab64f884a95b27c4263b54420da3ae2d1258000027c6da3ae2d32f0400f1a030d4b68eb8b54c96d1e34229906b55c5a2579fd57169996b1b35a6535fd6366b54d470d3169928ce4984d80224522ed1c34c5aa53926236008e61130000a58486d1c34c5ae69c9311b004530768e1863cb5cba8cd1c631e0d023340956005e120054928400008ac13a1db12091000022904410ed89049630f61876c48650000051200001422eb0c3b62453ac30ea8a247320c3c3c92296b5861e1e491cc830f3e648a5d6b0c3cf99239b88d1db3b58c96000009d1a6876ced6528cca38a11660ab018c51c508a1442ac0a3259412845982ac062804504a11660ab028c308a09422cc16a5471a95372cc1560112888002245270e2a6e5982ac0629b6434008e62a9b1b2e3400a58d18e2a6e5982ac0a3438a9b946f05581454a7153728de0ab028cb0bc0cf1000012d0b83c8800002561e0f7150000099840000294417ee6c5764e8139ebb27419b053466a28a68c09aaa29a53d53254255d467841513f8e9997d61d50463e9491ebfad51ebfada06288d83149f7066a329770604eb94f0ef8614d0b2f109046b1d7e84851743802eaf00363afd091358f71e0012740a81e475fa124c358f71e00126c08000099864e8ebf465234cb3a3afd29cb3a3acf5ae612ce8eb9cab9947032cddf550c6569d18f1fa52b5b3a31e3f4e631693d0638dd008c5d0e00ba6c008693d0659e3408d233dbf464a1a7467b7e94a9a7467b7e94c85a7802e930024094090b4f005d220046302d04f4bc6042427b59073e0012e83181debc604a4543dac839f00096c181debc604a4a6800026c672c0001363885077af181394a6c0000ad800002896a08a0deb8c04046950457c6f5c60206321941bcd48c04045c506f35230103195ebc60464a4855ebc604a509c55ebc604e78a3d799e0808c95e005cee0058b1ad00be03200002e75002a20b259a32024a860077414a8600717014ab002e73002944920b259a72040003b608c000038a808005ce2004e092a1801d904000201052a1801c4c052ac00b9bc00906285a0950c00e2202000388808420cd13e2a00026c5d183d2a78c01362c41ee6cbe0009585321801c3c05d998430249f150001322e8c1e953c6009910000132308b9e953c60099183dcd97c001290a6430038680eed9843065f11400056ba307a543c600ada1173d2a1e30056d2721c01d105f3500013cba337a54f1802797b9ab94fe80093869a5ed98430a69d2438039e0be8a0002697468f4a9e3004d2f73572a7d001250c7ca2eacc2187317d272c70082867490e00e682e8d1e953c6009d7b9ab953e800918704a2d5908600233a0500026c5883dcd97c001210e4598430649f390e00e482e80a00051337c8700724144a860072410001c904528b308614be921c01c705d414000a54d060071c19e6694598430e67b9ab94fe80093175a51661ccf1cbd9c947214cf004673e43803820bdd21c01c1052a1801c1040007041009ecc218524e9c87007785331801de13d7413d98430e5d390e00ed0a663003b434ae827b30861cc96de00b94400c56de00b94400c16de00b94400bd6de00b94400b96de00b94400b16de00b94400adac017288014adbc0172880142dbc017288015b70050e98005fbfad6319943112543003a420003a4276a826a36dba12603003943191b65a245426030038c3258db2d325373d2a58c013633939e956c6009b1c6b8e58db2d52a1000051334000132339600009919471cb1b65ae796de00b90c008186286b861a04651c60c6d96b9410c3046d83408ce844700764421c6d96a9227c21c6d96b943a9e10c6d83408c950c00e6c0a62e5012543003990201c5709024bc60072e05d074c1c5729057025e3003950330a240008d418c280011a83e071180cc714800004c4241531cd4e980000ad9d08c8e800154a0000129089691c04f694787b1629a426117f1c022b06240008ac1739690db962991d698c8c254ae92200052d2d319184c09a63231944c9a63232989b2b69242d2d9584a961130000a5a5a5b2b0980f4b656328a8f4b6565371076a8800009518470000951385b74b0623845a2544c238e11699958cf1ada6611c67b69942c71ff1bdb5cc99fb6e89cbf9689232cbf969948be5bf2d331de5094013ade0914900009186844549d6f0c9490000908400004d8e4d55275bc528625d55275bc73450a3cee61d1841416300001262e55066f9cf30c412a48a4468aa0cdf39e6188254919c8b57ce798620951c492c5abe73cc3104a9229200012ad4b15479dcc2204141632b99cf30c412a288917cb99cf30c412a38924be5cce7986209524551493c599dcc2204f283463012558016ed80161812821c9e00b76400bde080002061829c84e38040c2468a1450002021845c84e38040427a1ae681228a000438c22e4271c021c6d61ae683249053909c7008514ab002dd100223ac35cd0a5410000a57d0600029400020c50e4f005b9e0060578eb0e50a631d61ae38a1ca4a3f8cb0ee7387418eef8cb0ea139c3a14797e32c3f8451d06353ca0b407b3da13e3400048c260d9ecf689f1a000242100002421610af4f04924e508002645f2a00025c66e315e9e194a7800014b3040013cbe740004a8ca5318af4f14ce30c17a78a5ae98c305e9e398140f67864993a281ecf14a8bad5c235f754e752466f50957dd539d451117aa12afbaa73a8e247ef54255f754e7524571cf78a151d65063282c68255f79dce750c427c1157de7739d4511104608abef3b9cea389000009e48430455f79dce752450c38218228eb4ac63282c6cb8218228e304aa31941a32d99e151d6959ecca0b125c50cf0a8eb4acf665068a6f40cf0a8eb4acf665068c93800b005e30011a5009d200613635a02f7000001ce70049b1ad022e014400000739401cf004ab002d8d0027b6cd090400010cb008000413c03680c2ff6d9a3210000432402380000104d0080002358130bfdb669489cf1800130821040200737c018080040880c02002096016d8617fb6cd39273c60004fc2000027e17080400e6e8030100080f0180400412402ad0417f6db4045cf0600056d4000023281000086280400188a801029a082fedb6818ce980000adb0000097c1000080b016829a082f955db4146400004ba0828e50417caaeda0e30a64dbb8039aa00d28e50417ca4af6d0919d3000015b000012c82000100a020a6820b252abb6838e0a39410592955db42479e0c000ad900003f7c020a6820bfb24023cf180013e314534105fa949018ce980000ad814d0417de5a406348214c9b7dc0216601b1974e68cc93429906f7007eb80400009341000087205c408b354ae78600052cd0a641bdc01faa01000024b0400021b81a081166d3429906f7007e98040000924120bf5825f1c05fac33784040021881b9650000088e0400187b8011aa04000513401000a31a0200222816f0a165e10000856040003f2402e05428d9e4001f8e0176ca80000958400021381687eb6d94847e167826c600003f040206955020002896e0e0d6d020002971a381a132385d1ad528ac74684c8138d6a9000014a85328ddc01ca5005761139a1348214c9b7dc0211a019410a64dbee0108d00c6085326df7008468060f429936fb80423403a78415f39a72800009640002098179162900002290400186c80103c62c095010011382fe68f18b0661ee26da2c5f789b19273c300028c585020c25f789b394800001430800041f402d100371a00b8ec212f688d808ce7830002b4000028213b084bd82f1b0318000029c4ec212f6fc4d818d6d8425ec1ec4d828d8c000041d402d100370a00bc8425edd4db01151300000508800041cc02d1003706009e8425edd4db031d23b9c7ba990f79c7b9959de71eea673c300028448000617a004331ee253a8180014ca4b1e198f733d3c331eea7a8180014b853c331eea66b2598f732a214c837b803e2402dd04b31eea6000082f8046136e270b939e18001462c0000406080007c0805a373c3000284400002846000080410000f7f0082a1614ca3770071b4019cf060005528d10036ca008be6ada214c837b803dec033429906f7007bd806485320dee00f7b00c50a641bdc01ef60148ed6d56a5344c10a639a3ee014a000014a030dea136000042420001eee0113ca991800002890000826805a2006d7401788a9ed9e4000029406013c133c8003dc402d465ab538b0cea1342ab1488a09aac0953324020071640180800418ba4a09aac19a020010232504d3678530cb84a09a7cb0a680cb3d60ca6420cb3d614c6e004287be82000081a80438020d687732139e600048f02780000088501000610a004035a1dcc89cf18001390c802009e5273c300028c5874c60004dc2dc7d3dae78600050880000508ce98c0009a8766f878268446000154a000009ec168801b3b004620be1e19ea060005130b8830fa3c53d40c000a545c418dd9e298874c60004e8e0df0f04a8446000154a000009b14cdc308026c4de1be1e19a2602f0dffc78a79e3000279790007a3805a6f0e17a78a673c60004d304082f87865cf180013b44082f8786610f03926000004f42000026704000202e0168801b270060398a9a2006c940109669a926200026c6151f336620002646ba2e6026c61de02600001330800040340223ab353100013ac918eac099d230002450686cde52c748c00090c10000136305b7b544c000026c400004d42000100500b4400d8a803012965e0999100008018044a7bbbc3334400d888022d75782511bb5d5e199ca100113c0b972c80087d019277b49d2300024e11ca252748c000928672840044b0314a8b52524b4888279497c4433494cc20097194c420097174a661004b8a653308025c5d3044c7245339e3000279c1d89d42490a64dbb80380e00ba6300026995d7b13a8ca924299369ee0122285326ddc01c05005d3180013b71d7b13a94c99214c734f7009650a639bb803806008a4893a8c92648531cd3dc0249748c0009246f7a4893a94a648531cd3dc0255d230002569284004720bb77a4893a9cca0500c544880009185b658a4000026c7244000484357cb3544c00004bc2d10035de00bc4b7960265bf92219800009585a2006bac01168258094d149373803c0402aadda0960669100012cd0b2cd2000024a168801ae5005c2914b0128add229606668801ae1005e35944434400d6f80230eb69000009e4c70ab04a4da638558678b1c709119732f7c0d609276be06b0ca5b5f0358a660352890a649bb803b5c0322000244570b9ab490a649bb803b54032200025996ae6a129267196d5cd4672db4add4a65bb56897c6df509274c6df51951c1fa72693d5c38cd984304c400004820d060000105602d100357600b8e400004bc2000026c5cf180013620000262100008290168801ab9004f11539e0c000adc934bc4da3230000552e9282bc09a56e5bc09e525381300001250e1da524106dad72e7900103602bb3865a0988936a528cb00004f3190cd5a800004d2e70c6a13b9e37cd4667c5ab49d5162255995322c44ab333a0b145011c58124e7860005338000100e0263047160ca750300028972e9900100a02caec608e2c29a2af18238b0e6428c11dca229514608ee5114de80552f71209cf60004760ec0daa97b8909cf6000472080002390460aa97b891000012082e78c00098844000021b816254bdc49000012f0b9e300027c400004f8b000010d40a5c2a5ee65cf0600056c8000ce2802255c2a5eea79ec0008c4173c60004d8b14aea67e333a600002b60000f2e0225745068cc9416c50694c85326ddc01d060174c60004d24ceba6a1285326ddc01d020174c60004eec5d74d46600002421600002138140545a48e8b0002250651d0444128c98000295d260004460c6dae822219a3b5aa443292d76b5488a64298e6ee00e7500a046f5092627c11bd4655677c11bd4a60000ffc0908b1440001fe81a0bf166939e180014ce000009b111fe5812ea06000513472b1fe5833d40c000a5c2ab1fe585308ff2df8ca6cf1fe5bf299cfff468493b7ff468ca6b96dffd1a534942007d606728400fac0c650801f5817ca1003eb0320400fac0b1e2515bd9a0233c0c68a128784500011682ca1be6812200002461a000009686280008ac1b186f9a0c900001210e48e30df34294c880007c206698e38c37cd0e7df02061861ffe1a02308e30df04b0e5ed815858c30fe158008c270e90249e4001eb816a2670e9065f64ce1d214d01ad3444718768124df8c3b4194000cbb802257e30ed0a657e30df0d39a874a68800011a2f2000f1c0a1ce3ca049647e71e506500000512c53bf38f28534ef8ef8f287327e71d92c294585f9c764b0e67bca110000cb18021fef689a0bfef0494810009247332ffbc329020012b49997fde19afe11a1225f1ff08d19213c7fc234a5380a3fe1435b982dbc017c1005eb6f005f040172dbc017c10052b6f005f040166d5be96548228180fe3d0400010182d100341a00b1123f189094000020105a200682c014e923f1991000043c34085d247e3524800004842000026c5c1f85d247e372a573c300029400009710000132340fc2e923f1b9800009511f0ba11c7c604538110009a69a39d1ecfb185a4c31233868ecff663a060c0b18747b3fc290730c3890d0fb4767f0c8198302c5443ed1d9fc320660c0b19547b3fc2f76618511490a645bdc01f46943d9fe17bb30c3890b728767f0f9a306058b9e0c000ad84adca1d9fc3e68c181a338cadca1d9fc2a968c181e395b943b3f844d2d183002182dbc0179b005eb6f005e6c0172dbc0179b0052b6f005e6c018eaade64b2e41230070278400ede03480f1000f4202eb82f81e1003b680800042702f1000f3e037097000003ce8090e2000024a810000f36029019229180000099c1000648401124542230000ad98e03b926c91850002350577f9204c8d0291daf3920cd25dfa0920ce02eff412429844600015b000022d04f7c8f04c850291df7e9e19f7699a84d29e0000512845100ec35a94f000029400002940000299844c00029900000a3106bb0d09807d8684b2920fb0d19903ae8684a34eba1a334226000144a0f7fe6734a50a1800052a14ca377007470185a7dff99cd398fb1b7cce69ca8bdd0dbc8e6808d4000012682d10036e40323feedc496000009b1000024b05a2006db80482ff76e650000051309282ff76ea64adcbfeeddcd2377fddba976786efc544b81187fcfbb992429936ee00e6602f80bfe7ddd4a14c9b770073101a405ff3eeea60000f840e834e14800007be0400011b094e289800004642000c72802138a53040045c2dcdd39a806de702698200226181b75c78674400d9b008c51dd71e29a00c86b4b01264342544ce32926434672928771a5322126fd1a32e249bf4694c96de00b9e80315b7802e7a00c16de00b9e802f5b7802e7a00b96de00b9e80295b7802e7a00b7cfdaefac822254eea1472efa25a257e4dcc94d6de00b9a8029d257e4dd4a32ba4afc9bb9a4dbc017310068cae8c36372e046482e0a080010382eb8561040008141b880000948400020307864a6290000127080004020e000009d187e99aa2652be9809a57dd3519955f0c3c1285ef861e1997be18bb7534168ed244f960e0947c2fc348714c42f9623a8ca85f2c47519800020c60d144d90469a52904681294b48234199196b2ed4665bca098acde0909a2006a980568374566f148a4b6f005c040168801aa2014d86e8acde39244a1b63e972f0022ccb0db1f4b97803190db1f4a97bc018a4b6f005be40121586d8fa54bde01466306502d818a2ba0c6415800dd1457419c85c3e9914400004a8be0c0004a8d7664d27c06000299c11f6c81294d800015b3e83000144bb331f6c833f418000a5c6b31f6c85308fbbe90cbe0de00b72802c4dc7ddf48a605cc9a28baec8125397aebb20ca000080c113debaec8533debae48f1ccf4694227c35a2238508185f0d0927c0c0004f2f8180009d17c0c0004cc2f52c2f868ca0000134800009b10000131099e585f0d29873cb0ba0869cc6104e8d19212c209d1a52e0ecb0827469ccc610cd8d19233c219b1a529678433634e67284b26346484f0964c694b73c25931a73214c7b770071849b52824298f6ee00e10b0d56a12117c355a8c89d197c355a94964c597c355a9caa4e1000289a4504cb92a4742e346568010c506dd72548e85c68cad00618898ab2548e85c68cad00214da131564a91d0b8d1b5f40286380a48064c080003e3808101304481580000c1a80230a2080088e05b714c11040044503727c06000299c00008720442c1677c0600028900000a2400021b8100000a718000029212542fd060002953bc8db6000086607140eb2a690668801b9405654b5b667060b6f005a4c01248fd609800004ca0b4400dc203033cdb5cfc00085605561e6c26000085207182d4aa80100144a35f356e1591a84c0001ea4049936d42196c267c06000299c60992a7d0600028996f632dfa0c00052e37b0c84c0000262168801b3405668996a7c68b6f0059ec0168801b2c04d622642694f0000299c0000f36024d996a9530000289a400079901958436c84ca9800014b4b8436c8cd30b8db2129e569863615c08f70ad30c6c2b831a86d461371258000026c69e4613732a25f00c00056d15b7802cd200b4400d7202a53c8c26ea7214f22b64ddc08cf96c28c26ea5496c28c26ea6aba309b9925bae8c26ea51adeeba309bb9820184f830001270b83627144f83000125080001250d1138a4000026c5f018000a6700003f70200008d85a2006a50161a29cd4c8be03000144800005120001fa8180001190b4400d46025d45381348000fcc0aaba8b16a33000009a40003f10200008a85a20069f0128b9b412f8000fbc0c1f200104825d45cda199f01a734a1e0e7025f00c00056c0001f4810000468994f073833f0001f381329e0f9b45334400d2602321d39a268801a44048ee8f38324db1dd1e70a5376b63ba3ce1cc56de00b1d80305b7802c7600bd6de00b1d8025def30909a2006890162278f4260cc4e312261a2006850145bb989c6a492714200132338d96ee6271b9467400014b3020013cc735f3ec1d96060c69810009a63be71ae1d96060c50220000275662f9c6b876581851950fb076cc418112271f60ed98830629e187d83b6620c18d3034400dd40ade08000211060b6f00588c0168801b981785e0c78b8000025a179000009d1000082c121751525002002993e3fd4dc1bfa809c3afa8098d91b6bebac86c2654d652220f6b6a840007bc148c1bc0160d0056a53cac1308000f6831837802c1600a9490aac331837802c120099410dac33416de00b03802c39b6ac12a4cdb56099e52888594a53010013ca289656a5ccc92504e39f29a0013b33b5b4a198f249b6915424d84be2ea849b199a200686066a50508000f30ab0f5059d4a428a0f5059d4a448507a82cea7244420003e8a18a0ea0e6a011494470c50750735018c70c57c750735028ce1ae68ea0e6a05180c50619839a80c505e31418660e6a051a604e5b7802f7402e0c3820000828461442002061852e64d1442002021b1aec8124e5b7802f5402c08e35d906542334331c6bb214c198e35ff3273406461ae31bc808fc8c35c63790319ae38d7f4d94af471c6bfa6ce63ba826fdd425ceea2625d77d246a8dd1b8976863746e6651deb5b996d863bd6b7533f5ae916e64acb6ba45ba94e475ae91175b9a68063c021600000d9602f010001b240750000187e011810000e0e024809582000080e052ac00ba9009c20001c0c0400020281380e260c22200100c0c2e40000264612a00013220000262188800401037c8a91e8006bd016b4be4de524bc134a99282622d5149e8006b5014b4754d4f40035980b8635404cd863bd286660000091842114b1fa3a13500000513b91d0813bed2c75acca693440024c653440024c660800498b268800498f0d905a932949de56926a6ee504b9b8003a103385a9bb94336a6ec1465351062122e010f0c59728a1153109c5c024c6220010d0c20f98b849200001223062122e010b0b947cc5c654b08a9884e2e012cc4400212171ca3e62e533d000d2a02b528ecb22e52f40034980d14a3b2c8b94d09acbb4443247565c64800004f2c219612406e0229e80068b016a38219612406e0631c10cb0a750370519e800687015d7c34815ca49e800685014fdf0d2057394d457de0920370118af9520920370318e093309c262000024a1e05314b087d2b4cd400001448000053379553013bad2d57ccca693c00025468aaa602550d14c04a3b90d18710a65b72b49321b52825f6d86d4a199e8006ca05303144435cd0669000009e5ae0c0013cb9cd0604a7a001af8152ce68306654b39a76514ce3a430248ee78e90c197d9e78e90c2986b8f408f920b58cc8262c6482d637210000ee2301f946484a860c440003a88d9723e9ee36ae1891242270cb2c8f4ee3d1c1816294f000029653c0000a66544196591e9dc7a383034686489647a771e8e0c0d144106489647a771e8e0c0f1a4a800759ca800758ca8007584a800757ca8007574a8007591000eab95000eb117f7a356e54461c51c0437813c12c21812ac00b1d009c5c383e4714800004e8800009a85f030001350c631cd7c0300015b6000012d08003148089711c04cf52e359b0cd2e3fd6d8a7e018000ad84b88e7e33665c575ff94d06c73488633470128bf19a381998fc668e7e5342ac4d240000244462ae204a8080014b44003742ec5e2ace24530c55c5f8ca63f8ab8bf29b8798d4400004a8be0c0004a88d6c7a48f51d62312a57c060002968a3ac462651ba688cca9ab3c6a69cc367d0c3181e359e39b69cc367d0c318010c3d85cc367d0c3181622587a7b0b986cfa186303c48887a7b0b986cfa186300214c481e9ec2e61b3e8618c0086b008fe025cc0830060ae08080040102cb8400008d41482020010f8371000012383c000043a0bce4000048a0e000009d1000086c13bc5502000289a4e20002899200022f06280008bc1925de6d1ee0e000a5a4dee8e000a53a9610d04c81b5b51a432b04ce80670cac3300001290f00c94a620002744835465aa6200026c51f2954321331000132309a550c8cca453c32334dee1c001349cc266c84a6f70e0009da184cd9098d132d242388990952b5ce38899198047113232a10471132534500011a2aa2451000022c5b239c5acb949464c00089144fc738b59739472000014ac2f8c71562e0232f8c716b52e022e0df18e2d6a5c0c645d65c2425d6cbacb8c8952d975972928ed2d9759739756ea5b5ac5c0461806094c4245c020104051428a9884cb8043c308000878540a30a68b14c4245c021a100008686891963140927ca40004d325310997008586500010b0be5200026c5f2596314197ca40004e800009d15cb2c6285312c6bda192852cb1af68a5472cb1af68a632c75b219212cb1d6c8a51a29884eb80428c2980010a2e90cb2c75b2398ec7b9a09119e3dcd0c908e78f73452a5218e78f734731610c70d734011bce504a7ced097b73ce0911a5b9e70c9323b4b73ce29526a4732c8cd46a3da610c0c3254311cbab17781188e5158bbc09c0154088095e005da052f008000d98200069e052a30034f0295e005d605e020003620ad8311cb8ac69a056c4a862397d58d340a58311cbab1748133c08000d782b60c472e2b1a5815b12a188e5f5634b02960c472eac5ce05e096c4a862397d58d240a546006920462394562e50360001728151c25b06239418ac94205f05b06239598ac94205d07b80012840b60f73c0012840a5406008c8400011908c4b60c472e2b1a28100034502883dcd53169188e57feb24f81441ee6a98b4bfe0127c0a4bf1496c4a862397d58d0c0a54600686051107b9a962d4311caffd649d02883dcd4b16a7fc024e81056fcd5b062397158d0408001a08100000a5441ee6a98b48c472bff5926c0a20f7354c5a5ff009360423aff02647360f5b0623947e2b2845cd7c16c188e51f8aca1121b2b445a2519a5540c014b19b9b07ad8950c472dff5653319b9af82d8950c472dff5653319a5540c014cc66d72554cc014cd35688b44d2caaa88b4ca6eaaa88b54d2b47f2d329a4006d416c001b214a0ceb47f2d539d68b68d6b98496c188e5c62b24581a5ad124d6d532d8950c472fab1af052a30035e08aaa12d488a462397f58d682a4452f006b4168aaa25c52a188e5f563560c52a7003560caf155d245a91148c472feb1a905488a5e00d48231c42a25480000a59530000295714a862397d58d38314a9c00d383384b10a89a1b1e215329b0006e51c25363c42aa7a000d4b5c06000ad69947163c42ae738e30d2aa64af002f20b3650092c188e5d58bb82cd9404660e2d84813d6de00b982c16c1c5b290466ebad82ab67213a0f5b062395d8ac93416177bb0d760222741eb60c472bb1592582d83dcf0004960a540180279c0105deec35d8189426b60c472e3159248309e0001248299806009a47a6105deec35d828a135b06239718ac91c184f000091c14cc03004eefa6105deec35d838c020bbdd86a52a28941f28b5cb60c472bfc5651307c64d72d8311caff15944a2d489a462397f58d22a44d2f0069178c84177bb0d4a5471541f28b5cb64d09188e5fffaca5541f1935cb64d09188e5fffaca554d0980700a553e1342661c0295734a862397d58dccd2a7003734b9082ef761a94a8e32e6950c472fab1a985c84116fdd86a52a48acc890822bb561528282c64a862397562f4285ab802f42956005e8503280400176131065010005c84c506d0242d5c016e10d8a0c24140aed8a0c642104af002cc22b5db14194896c188e5062b25c43f5aed8a0ce491c0afad7d941808a95cf0c000a5a02beb5f650602302beb3cfb283031508715f59e7d941828ccee9feb3cfb2830719db09feb3cfb28309192e1c01762b87005d7ae1c0175cb87005d6ae1c01758b87005d5c1802ea570e00ba85c3802ed25674e8cca0888998002236cf4008002c9880080d0008795bcd90046380132800463cade6c804000698a004000d98c008860031e56f364040006cc200509c014dec0065600268795bce9025b0600203e011f0000034c100200164a40078400a668795bcf9058804c040800d2fc00ae0300101d00ef00dc34da1cadcc221000023781000044880b5c60008910181001a5e8015c0600203601000047680e6869b4395b98c4400008da05ae0c0013182301603c800d96400d602ee400008d605ae0c001308200002610400004c902b60180099205e4006cae00400004e902ba74c000056cb60180098e05ae03000548900001015009838304d8598a05ae5b00f0015cad801800ae65b003001550d096ed3636a21b09a2ce886c6674c000056c8b60c00403402b6006002ac5c59ccdb6c030013e8235f6661319c2ed84d26586d76c66300008f6062d7580023d815ee8cd9d4196c00c00552d28cefb39824b0bb71322d830010fe039324a75d857c3513fc4ba89b6018009ac10682fa898000112c0a40b6018009a41bb4a49c384e00011240cc08004ce0f82fed2a9400002944000028a15b0060028a19c00022381981000994100000a6868fb4b182d803001430cc08004c60f0adad499401000a0857ef14b41316c00c00553401000a71e3ce2968668020014a3899452d0cd2000028c6802001463cd8452d0cc42d803001423302001390e06dad49401000a657b10cb413401000a271b1865a19cab61968664000678a004016d6bea825a099801074a12a0141074a33464c000144a35ef5a094514b6366fff00855014514d9bf9c0215406700008a419810009e742bdeb4334e0001138330200134e5f1f6d0ca9379c01a39801a222a6cdfe70089414454ba366fff0085101a222a6cdfe7008a30174b5758bd05b0f0c670000084f0121d65200001350800042680d0205ada9d3000015b35c06000ae7000004f4292825609a7dd1c12b0cc0ee8256198000028912fe06b0ccbf81aff2992381336e254b193000052d30266dc4d8d04cdb9979001afd801000013a2c739ba8dccc679b69247021e6c254b193000052d3021e6c26c6821e6c65ce6821e6ca66fc014c240064fc014c240062fc014c240058fc014c240056fc014c24005615cc8248606b8c0011182b80c0041680fe061e28521120004420b70f144000049c2d70c001270c480011f0e0431e04935c0c001462c58c10c7832d7018002b65b0030015ce0000419c02000ce2c0088630431e14ca18c10d4a5398218233a58a011da03000528f431821973773000012638d91821a1b452911800002898fc608686d1cfbf186103fdc4031800009260c3081f9470045fc61840fca380630000415402000cde4008741340914480011cd54d74134292469d535d04d0e51a4cc8011b923aade85a00230a02e0300101603b08000110c0e83c800d72400aee200004410200004ac2b6030012b0bc800d71c00dc88106dea2a998000029c554f5366fa495604f06725583348eb4d48bd48eb409b6030012a2424be3ad066115c73e685325a28cd423471b00052b629458b1199921e3025c24878c19aeb28a4000021581f091d652a000004dc200010a40800009e84816b6a400001350e498fe00b0e20026504ac132585f561994135d4669b9411d1a339b2823a34a6c31baac1284f1baac334ed8eeabfce60d8eeb5d4a55db1dd6ba9cc651e6c249b5b9479b1952b728f3633498fe00b0ae0026566dc493a3b2b36e65dc5d959b75351e285c405f3c091482000951857417cf064b241000498dadd05f3c295b0030015b000332500225add05f3c39a5ba1fdc2e04600066420044e1ba0be78728a49c3e87ef0011800198e80100bfea21912d920bfea22925e920bfea2397fde921ff4107863382e0300107838af768543715eed100001262d70c001263872bb8249242000488cf46395dc3294f0000296620004b3279e31caee29b4608a57714a69e30452bb8e6cfabb82443d3beaee192d2cefabb8a5259677d5dc732d818008b16000197f80105920ea04a425c430011223af4ad21a8080889710c00473567a5690d4040c4a7567a5690d4040c52cb167a5690d40414605920ea2777210e06eb486a13706228b06eb486a1370a24d7030005128d60dd690d426e145b406000a56d28b06eb486a1370e3158375a429584dc38b01160dd690a5613712335cc0010b40da00000e90802000cb9c008c1040d012034e1000023e100004560b5c60008ac100004470271448001148220e12b2c52910002270632c00013e319600009a863a58aa240008941000013a2000026615ab2cd93086d2c496026d309258199ae0300056dadf24b033ae30004742336ba49606760c0010640a1e6b925819b2ab3e6922ab3e6aaaadf0268900022618840022f06b32e694880011109eb32e6a440008f1a5665cda86b8c0011a2901d65098fc0148dc005eb28a240008911ccbada4279fdac32890002299b33cfed6298b938e8adb078231819e50876ccf688815b23c1253040013cbb2f5b23c32a60800269daaf5b23c533a9178abd6c8f1cc6b64de63241dad937994a64156c9bcca663f00521b00166e7b42019b3c1224c643367864a62c866cf14b61516466fb1008c05942f006c2da2e1b236c2c24800004e8b5c180027465b1b6163291b0600085871ae5b636c2ca66b80c0015ad8300042428e5b635c30b39a83990020e132db1b20859cce5b63beb16730a686bdd6121031a3a2b6163248f76ba2b616528d1dae8ad859cc8ed745beb1672f466ba57961602326ba5bdd61602298228fa3172f88825601a3263f802fa1003163f802fa1002e63f802fa1002d63f802fa1002c7b005f420058fc0147c4005bef6ff2bca6ab0e22c80501c70400010b82d000004030270a30a000456098684662890002290611c00024218470000958617248c28001138200004b880001290cf22a9624000894184700009518470000938623f26d8b91d89a94e11f0000a26a59c76204c9cbef106675b788129eb6f1066627f28913f94a77cff6a93f2fc13019797e19a30a000478c04002050677288f3b94a01776a4c9c9413704c06504dc33cb5aadc3325d4b6e19872794283b23c12203b23c124abd8ec8f0caf6bd8ec8f14c7594131f8028da800bd650a105745477a2e450a17a5067a2089018a17a5067a218b5918a17a5067a228c5926f44c8202c6649bd17211e1ee518ca5e88622851ee518ca5e88a258f2003489002e43147b9463297a238a898043147b9463297a248d2910c51dcae2c94f820b188c51ee5d9cca5e8922c8218a3b96ce129f041633b00f200347f0028e00b9820000839015b060020e405e40068fa004000208a0198508e0001250a82d8300106e02d70c00123409a01100c18a115b3180091856c060024610000835016b96c1e00245815b01800916056c0600243c056648a508e000121080001210ad8300106602d70c0012240800012240a0000121a0212c93508ad98c004b8ad80c004b8800041880b5cb60f00121c0ad80c0048702000014ab60300121602239490134226000144a42580004a890d90c0012140b64b68d84a538456cf1800a594d6cc1800a584d6cc60024c6535b3060029994dae5b31e002996cd6c1e0024181a596d1b09a12c00024451ae06000a25b21800240818d9368d8ca135b31800966535b30600296536b96cc7800a56cd6c1e0025f061316c9b46ca65b018009741000025d0501f16d1b195b0180096c1000025b0681f16d1b198000208c05ae5b0780096415b018009641705b0180097a062438a25b0600208405ae180025704000095c1000024a110c39a4c000040f80b5cb60f0012a82b6030012a82000048c2b6030012e4088430e04a54a000056c8d98c00129833040024218d9e10c383336630004a20d64d8430e14c0000144c440020640529d2610c38534a9d2616691c3991c031a3612d70300052b4d218d1b19806ec8b63280a437645b299c06222500004943c36640000279940001230800009d16b830004e8cf62a6900002421a2200100e030697d9bcaba30269400012a32a8a4d896a9a93caa809a4f149015cf3599baf50c99a5228a1e1a409245d28f0d20ca538456cf1800a5639e51e1a429a941161a4297e7941161a439a11c00024a150181c532ed848a11c000246100002461a00000904129976c24a1130000a6716c180084e04000097844e4cbb632850c000289a808004b42ed1ce4cbb6530a1800052d0e39c9976ce66bec5db0951f62ed84c00004942376d76c649ae93078009185d256edaed94a608004842db9caddb5db398029976c6443fb4d84964810009317497fb4d8ca00000a2640800488cc65fed36538be2ff69b399c21ff69b2944c610ffb4d9cd6031422c00027468908001290ba4b14a1160001362000026c724200049c317cb354480001250cd32de5809cb7860e19972b0cb012a4ac32c04d03cb34b1a671cb012800002892ece396066e3b38fcb56ce6338e18386565d9c70c4f33989e511f67b4a24be8f04a06997d1e1996c180081c1e02f2ea2452040025447551797532480000498c062a8bcbaa952c22600014a0000488d062a8bcbaa9862fea5e5d5caa2cc5fa8b955023662b9ea2e55418c1ef5d13108b9eea24800004c8c22c00026463c1c9f67855418a844600015b3400013ca5214f0727d9e1550a344000134c294168393ecf0aa8719c00009d9c23c00027614b18393ecf0aa871a24393ecf0aa8312c9a2921c9f67855428a00000a2504524393ecf0aa8718218490e4fb3c2aa2468a486e13ecf0aa8716411490dc27d9e1551230d01305081018418000008be0462e1ae0c0013782f0000022e81831fc0174480119464c000144a4c80004e890d9860009b419820022d816dde2a3260000a500000a59900009b100000a65ae06000a65b30c001358330400459034bbc5a6400026451ae06000a25b30c001348344ef353c800012c83154937809800004ca0c003de6a6306801ef368cb00004d8b0d7060009c864109149233c0001322d9860009b8633689354b193000052c6780002796cc30004d432bb4481346780002696cc30004cc303b448128cb00004eae72c10013ae70ed120cc449c49a53800013cc31d39204a9c00009a5d23a72419ea411539214d473920492a9639c90654a58e724199ae0c001322d7d0490249ae0c0013c9a7d04906551cb4fa09214ecc30004eba5b0fa09214d4391335696000009b156a66a12a266996d4cd4672da088ea530b7b5da8cbf6f6bb529a07f4da8492ad3fa6d465dafa7f4da94c038a2a2408008d863218734b000004d8c81001190cbc30e04a89a0e5bc30e0cf2df5ae3853224a4861c19524a4861c198842861c0929a00009e5f251430e0ca69a4ab9450c38535728b5ae387342b348e0c9538acd23852ca79c56691c3983650a19b289c1b91b692000009a848928f91b0952ca7800014a0000266100000a668a3e46c2600001310a2061b7bac529ca80004f8ad460c36f758e649ca80004e891371daebb58a529e000052cc80004d8ca7800014cca4f1daebb58e66f1835baed63951c60d6ebb58e671970baed6394c80004eb61c32c2b97ab0063310e327bac324800002645cb193dd62952a9658c9eeb1cc7a506127bac72a5283093dd639b2d727bac524fe52d727bac728e29774ecb0023b801cfc01414c005afc01414c0058fc01414c0056fc01414c0054fc01414c0071acab7d6a412d86001e1c04380000366402095339204f200365c02b79800785011c14312a67a413c800d9500ade6001e0c06f020a189533d2135c30004b43a00001e04053018090a189533f226b96c1e0025615b0180095856c3000ffc0ad80c0049102b394851891238449ae180025210000252140000ff408000123c082b290a31224718b5cb60f001270ad80c0049c2000014ab618007f6056c06002468103159485189123946844c000289421b2180024a16c2b290ad048e114a708ad9e30014b29ad9830014b29ad9830014cca6d72d98f0014cb66b60f001230d29594856824708c8d703000512d90c001210cda7290ad048e314a6b660c0052ca6d72d98f0014ad9ad83c004b8c245b4e5215a091ca342260001422436430004a8cf97290ad048e3148d9ad83c00498c245f2e5215a091ca30e4fcb94856824738ecd6c1e002596d0fe5ca42b41239c6486c30c154cce540d86182a999cce0b618007ca05c4d944000049420d9498000024615b0c003e102288db52a500002b64982001210bace886c26ac9a886c6600000a250230d10d8cd288c36cd5b299229d336c25089800052c1dee99b6332a59e6d8cb55f4b3cdb299406284580004e8d121000246174ca1160001362000026c724200048433d8aa2400009719a52fb372e60e099b15cf3548ae79b4a6292a27a66a913d3362794403d8f04922a941ec786529b5cb663c0052a9db283d8f14d4a083c8f14bbb65041e478e6595e5d448a80000f68217975124000026c4722f2ea652642cf0b7c9aa9ad970b7c9ab9b38ecb7c9ab99820078c1c73e3bc80a78231e36992ea64a5eda64baa94d7018002b722a5bdb4c9757342230000aa5aca7b61441550231053d90851055418c96f6eb34d5cc7964a13ed7b2d111235cc824a700002797e8635cc86538000134d2b8635cc8a69218c154c8a680c2b990c948c185732294993c60c2b991cc3b67085732008df80d4094080003fd02d760007fa048b181090590015d163025210835d8001fc81081e0705c57458c09c89ae180025c40003f702d70c0012f0b5c300049a0b49572f4a3010112000025451aec000fd40800012d08000125820a2ae5e94602062d70c001262000014a0001f9816b860009585ae1800249040c51572f4a3010519250000488bd9455cbd2cde0414529b5d8c0014b29be0d76f00052cdae9800259a428ab97a59bc0828d280002497f29572f4b378107141b5f29572f4b37810919ae180024216b860009785a4772f4a301011110d760007ce046400002796b860009516b860009584711535d3e000f8c0c627e26d271000276610002768ad9e0265f44a4e8a545a959e91104c3ead68a20187d5a3259191830fab4a5480000a2616c60c3ead39f8d0c1f87a1a01180f1830fab4e5f4e3042e8680466bb0003cb020391b45100c23918c935d2e000f1c08e460c239194a339380002a1819d232f000054302630610c323398e0c81c75509ae300044a0b5c60008dc16962eba250000044608000235043175d200001330b5c600088416b8c001198209626a2519a80002b69d2326bbcc0015233a464f835dfe000a919d2326bbcc0015e347392c4d4cd19a80002b469276edc4d54cdf1dbb71357327e7db5105408d19a80002b97c9ff271355337c7fc9c4d5cfc63f93105408d271c80013b38a40009d70ce0de6aa621f2a6da8928c9aecc0013cc64f835df8002799b44a9b6a65000009a5f03000134a9e9f48866065a7d2229a75f22092854baf910cb13d2ebe44530b4a1245a5149a12d6920a612d0952000029654c0000a59a2509684c858e12d19494528b1c25a53fc608b1c25a73195c63b25a5308ca11c46510dab23690a6b23096ba3c001f66c9565ba999b3d7408b3d7414007765a990a281dd96a644e6381dd96aa4914a381dd96ae5420000a5a49800029620628a083764a8318141141bb25408a64a04506ec95023213802b3b0020b47b9d901218e08b47b9f90244061f9c22e3b1c62096c0c0045a0b4003b0fce1171d8e710a889001bd815c430011582a0fb8800009317c1800093189001bc815c430011482000048c36a8a52400024452751d5353400025994f00002965a78d501358cf1404bd9e33c50332e218008f848ac4511ea362695963c40949658f10667c18000951a1710c0045c34b8a27c980009313d7a5cd27c98000911b2fab8129296597d5c19b2831fab853494da0009594ca000957ca6d0004ab6536800255df5e97dda20119972e6897215d7024a530aeb8329725a615e562730a482b9cec40233881284a0458404245400001230b8800deb00bcc22c202324000026c5f03000136200004842e20037a402678458404a5f00c00056c8259e116101398928e08b91c0404664000269a90a3822840ba81185562114205d418c00004b2611552c04a4946784554b013950cf08aa9602733e3bdc358252295bbdc3582724f80c0005128465bbb04b04045f418000a57df8cb7760960818c465bbbf84b040c5442196eefe12c10518205cc1000043c2b60c0043c3078a150e200372402b67c79a2000024c56c060024c5c4006e3805bef9e0492d80300144a08df7cf065420034a0ae8030014a3cdc6fbe785300001248cc6fbe68094a568637df3404a66ffe78244407dffcf0c94c800db0cc04004f23acbeffe78a53200364330100134d7965f7ff3c738325b7fff9e008c5f7ff34094907df7ff3409cb637ffff9a040461aca0980beb68502003588e46bd609138800da700c5571af586497dfae35eb14a1bdfae35eb1cdefac35de6c0464271e80449f93189013f004d57f26352046403c1000040b80ad818008941283e000064f401184102e2180088c145c48d9086f62a74c000056c00004ac28b8860023a1a97d9b6507901322d801800aa48829594204f25658de199d00a000552b92b2447866d4ac93f4f14eb9591e14b14c95bc335e8f70c04c8bbbc30812a55b00600296977861026a5d70c20cb3975c3085328b00043503528a21dd421c3613712286c26e249281061446c26e65d014000a3100000a5740500029c58df446c26ea64288d2d53752e80a00052a7d11a5aa6ee6488d2fd5dbb9688d5f572e04663446d3bb752c688da776ee6288d349b752c7f88d6976ee0468817016f0800011782b6060022f0400011540bc59c1c11080045a0ae5514800004d319600009d18c96cc30013a3196000099419040022b04751d5353a000026c56c03001362000026306210008a419c9754d885b00c004c8c420011383328cb00004f3192d98600279904002250679154c08004d2b89fc9b3020013b2726f0131119600009c86410008f85755a934800004f310800474325ae902534d19600009a86410008d86472d74833392d9860027572394b7e90a6222914a329b30c004f2b94549aa329b30c004d3274548133a27343520cc1f526911bf48128f278d91690a6326c6c8b48734628cd23d8f18c0952c78c604c703d650941735944000048c241cbada53800024219808009e655d9558254e00009719808009a6e6ecaac33ce5bb2ab14c0000498b9479b0924819e51e6c65d014000a572f8c5041284a488a33d0c5041f8a4a488a28c314107e29292238d8ad8329322e44bca2ec25132208910ca28bb0944c8862a6647028a28bb0944c88a345145d8461132238d1451761284a488e3052f25d84a2644515d729792ec25132238c5f802a1d00307e00a87400b9f802a1d002d7e00a87400b1f802a1d002b7e00a87400a9f802a1d0038289febb83988a210ed6504b5942a16a0eb68800009315b018009315182ac1248b600c005132040024467238c156194a7800014b29ad9830014b3040025995ae38c15629a60800492bb18ae82ac529020012b2d8c5741563992d14542e235a69000009b1c94c768129918cb4c768332d31a236531a476ed0654800013a78cd23b7685362bb681248e915db41951d22bb68335f53e81640d80cc02e04be7d4f482000085c173f00020c8173d6cd80083205cfc000831011bc200008541000082e056c180082e0400020bc0562000084c173f00020a8173d6cd80082a05cfc00082d0159467400014228442000211054240a08080041302b5a309cbc000299849400029900000a59400041e0c24a0001430c24b628c0050c3092800051c309280005060c8400208811c3a168ce80002894500820200103c0aa62a309cbc0002961250000a584940002861849400029e19080040d02e4d3364940004120ce31154a000014e2000014b0c0400204815bd89b2342c4d52000029670d43881353c38812a39e1c419a1250000a261250000a086420010f82b82454200021618080043a0a2e126c928000848485c062a965000107080000532b600c00533480c59cf066aa1a3c18133047066a1c383026494000428912100083c15c022a9650001062000014cad8030014cc840020d069008b3a204d543488102673d6cd80081c15b06002070462481350e2408130c0b60c004060dbca09cfc000804173d6cd8008041b7942708080043c28b794508b9fe0004943c39f1d00086864c37d78249000009186708b9ff0002746020010b0a0e10df5e2952000029654c0000a5845cff000242100001362e7c740021219a48307a1efde018c8230c1e87bf780a29288a08c307a1efde038fc60846183d0f7ef024650a08c3f87a1efde048cc60ae21efde01892e14305710f7ef01454850c15c43dfbc051a0200102307a14cfef004447c60f4299fde018933860f4299fde028a51470c1e8533fbc071b6073f00020c815f820000864158400010b821039f80010540ac5180008541e1416e88a51800084c1000013a24000009985a7a26a00000a640000958520259d101329089671c90332708967d46c6613d33812ccf4ce0cc00004842c13a934800009710dcf4812cadcf483335e84d2433df0812a0040052ba373df083313de28d8ca7667bc51b29a0f5b360020e1a176928a30001050c22e7ad9ec00498b1e9d2d283d6cd80081850000091152caecb48a518000808653845cf5b3f6002961173d6cf60025951cb2bb2d239a1173d6cf6002496595d1dda472e0514574fdcbc031a74d5e90c8895d357a4525180008658b32ba6af48e508b2575b748011962c943cb6e900633cde5046117ded08000111093af782458333af78648fcaccebde2951caccebde2992b33aeb972926f6675d72e72a914f64ebdcb808c50d6c9d7b970318b8b482423a15c5a43225d4c2b8b48a48ecf4c2b8b48e59063920ae548011a072da0b4177a1960909f06bbc0011b0be0d72d9f8008d862e1f432c322600001190ad818008c85470fa1962929c00009918cf00004c8be0d7780022e17c1ae5b3f001170a86387d0cb1cbe0d72d9f8008a856c0c0045432301c10c17435802312704305d0d2040c6c9c10c1743a95063208e943b0bf1c624844d1411d287617e394519be0d75f00052c66f835d7c0014cc61c50474a1d85f8e719784308e943b0bf1ce29608611d287617e3a466515b74a1d85f8e7145a4515b74a1d85f8e91980f250ec2fc718840f70f250ec2fc73888cc9dc1c946c0be1cb12611264ee0e4a3605f0e68a23824c9dc1c946c0be1cf196012d8c00391028800016c900498038096e6001c7811cc096e6001c6819b4a0b43206cda50800011b0be180008dc16dda51000023216000011a83369480001170c64f8780009917c30001198303b6b52d801800aa500007050100064b8044e3968269c7074a33193e1e00027400004e8d4e39ab7334c96c01800a112000191e011dc548ba00c005332c37b9b9d377013873770130feefaf5bfc6e268876b428876b4420383c528c9f0f00013e393ba479a800004e8d2327c3e00028993d23c0980cb48f066bfd27812a4ffd278330000e84080031cc0227fe11cf0a69ff847a529cd088f34911722781280018d60113ae44f0669d7234a529a652844994a295ca52484d95aa4000052ca9800014b38dd95b40512504a4a49414494337630414494532d2833d294530e02501114702120450015914702520a0400101828934972538101109c00429a4b929c08288b8783e4214d25c94e0424488000013a234f2110d2b2570100b1408002161929a7908869592b808068cf4a69e4225bcac95c0403c6534f21d35bcac95c0400219d74f2110d2272570100d15c656772ed1cc86ab802cc20096775498f5251d2b3baa4c7b9534aceea931ee66aded16122787f7b458c9408002196fbfbda2ca52ad6fbfbda2ce64ab0fbded16733b4a50474a5684e8dd294245c2a5ba528c910dfa5ba5294a8080014ccc20004d8d24880014cce0500026c614bf4b74a5398e12fa5b48cac0465f4b712f95818c1f9c16e94a72ffce0ed20a011852dbe4a5292596696df2529ca859a5b7c94a731300b97d1d010000e2202b63000e2203026af44c8139f80010182302d8c0038780ba0300d704d5e8b904e7ad9b0010082b60c0040208000e1a02b60c0041b02b391dc2d1e8822139f80010f0800043c2b63000e1602200001064080b23b85a3d10c44e7ad9b0010d0ad830010d08000e120200004b8ad8300105c08f8591dc2d1e88a2528c26b678c00513092800051329c22b678c005128b60c0042c200010b090e4001c1c05e0af8591dc2d1e88e29461373d6cfd800a5849cf5c000a594e1173d6cfd800a573c3000295cf5b3600212173f000212173c30002997a000e0a02e2915f0b23b85a3d124673d6cd8008385cfc0008385e80038180c895fd9723b85a3d1245d0c0008285701800828558a7acb2370e87820b19b372d9f001030b64ee0008185b172d9f001030b60ee00081856c180081840002061057c3d0e4158062e7ad9b001010b9f8001010d1ae5bfe0020218148af87bb056018ce86000438c16ce001dd81740ba0f38b67227456cd8008518c000ee40c9a41e8728b602248e86000418c16ce001db8145241e8728b6062a4000052ca9800014ae8ad9b00102318001da819a48907a1ca2d818c823241e8728b60a29c8003b102f05046483d0e516c1c6823241e8720bdb091800075a05205b060021b05ee096c6001d581000081c1185200003a90200010282b60c0042e08c42115b380074e06220010182f72c526000004f8c56ce001d281888004020b5b2cd527100014232524b6960269297096066a4e20002899ad9c0039f032535f2c0cf2d9c0039d020394d7cb0530b5bbc095100004eb63f6b77833000012cbd00072e0541d5a690000124bd00072a0452eda04b2d2eda0cce7c19b0010a2fb59451100083173cfada48e7c19b001022a59d582529c22e7ad9fb0014b11000865472ceac333900071204943475865305068eb0cce5b380070a0536504f4001c181621da6c242443b21da6ca45821061fd76ae4800004d2f4001dd046c2085f5ca8114e00076c16b5b61042fae5418cb610420bb73790c491410420bb737914534902084176e6f228da01b2828080042c23f59b684b9acdb44210d566c24928618cd566c654ae786000518b13f19aacd94c86334ba66ca5cf0c000a52fc66974cd9cc2334bbf9b672d8cd2ff9b602349ca30f1000a584c66bbbdb294ed7eb36324e70dafd66ca5490dafd66ca6304e848a14245130f2489349cf18001322e2f9224094000027913be4890663d3be499bc534e5a6499bc7304bd2c12504f92f774ca54af92f774ca660ccba89010a0181000078604c17c0df0960000047a0bc400004920b9e300026a15019210e98c0009985874e22a95cf0c000a500000a65d31800131080000508d2711674c60004f8e407c4d73c60004e8ae6f190013a26d0f101349e00012f0c03bcd4e7860005128e98c00099181759aea06000529e622d60265cdc32002690116b012cb2822a20ca9b87344a44000009d128d45aa6612c62209a44b182961994b2e14b14ca828eee64ca9051ddcc9991f45a4f835cb67e0022e1130f4412da34c3d10cc8858a28608e2c09261ca08e2c1949472ca08e2c29a5063047161cd1d1c11c58534ee8e08e2c39a9491604bc31431d92b4d818c612001f5f09000fb01000fab848007d814bc28bbd02212b81182180c27052b45100001250f0ad14908892569af89400052be2500014cbcc64ad02640906a412c23241a90cce7b00022a1090a9c12b51921468ca98f270a69433538a04a5273538a0cca312689123126946a324095125351920cca6a37e914cc2d2ca13e0d72d9f800891638e5b44eb1cb6935928c5825f272518b0cc372da12c39b2c12207365824960e1cd9619501c39b2c332755dcc9005ec00c0249c052c01c084800000f9202304000100e0230a40e073cc0009741e81a4006f10161c4000049c2000048a0b9e60004b60800012d82c8c2001270b4800dde0272422500004942e9180012c83240002430441d788aa594f000029994dcfcc000a667000048c2e9980012b83340002410653c0000a713e5fc4d91cf0c000a25d23000255068a2789a94f00002965373f3000295d330002530653c0000a31b293880992700004a8ba660004a20cd00009585d8fd1354b2800024c5d2300024f06480004a43717d10130d92fa2025c24be88199d33000249066800048c32cddc9aa22726e7007af019400012b04aa6f43a4dde700a141920001210dc77e4099cf300024504a02ac51382b14843566ac959435604d4d943560cc3592c35614cbca0bf0d614ce798001270b81162898748c000928441d458a400002645cf18001322e918001230800009f1bbc59ae78c0009e60000242147996f1604cd2e7830002b5ca5b40960cf3c60004e996f061c333a46000498d8a2cd273cc000911549e6200488aa451604aabf4860b9447354ede510c93a2510935e700959a5109356700959b928849af3804acd494424d79c0256b53686a97e2c18a183a058a8000024106418a78a4000026c4000097859142001362000026e149679a932440004b42c92ca78099100012b0c95f14f033258433c0cf2ca09a066000024a147d79a592200024616495fbc095131ae57ef06696440004b8d14af8758331c4a0bb7832a094176f0665af1b49b65ad18255b65ad1866440004ab5da1c35a314cc8c2001230982de5130c942001210b261ded200001322c8a100099164a100097194c2bc12a680002794a496985786668000269928b1c2bc53494e180091194c18009119a00009dcaa74ef78a664a1000966070af0493230800492b9461800925ca1c2bc32991ca1c2bc5320f5b44edd0758249b2d741d6194a9d33a598f2f020a31745c53ec13911cba2e29f609c9169d2c53d82022926ca69d2c53d8206394a69d2c53d820a34449cdce00f0c0cd127373803c302f449cdce00f0c0b1dd2eeb3daab0a3140e30400010182e7e00040608c2107052288000097173cc0009710a452473c300028922100010d0c547526a1130000a5845cf3c000a5844c0002998c00042c30758ea409a30001090b98e64f0254b0800083855a3993c19a02001050b9f0d00082850e847025180008185cab1d08e0cc1ded688884000438c53bdad284580004f3180008518335dda094000026984000418a9cd7768662ce287ed319732859b4124946a166d0ca9cd42cda298d6504e35942100ff5b4528c80012e2449bfd6d29080012a319600009e630d7f58254a32000498800009a5ce6bfac330e78e9feb14d1814d23d846513687129a1328b7b803e8b6829a47b08ca26d1229a1328b7b803d8b33410d27613500da058c747b08eaf26d0a2206e8f611d5e4da1c492143747b08eaf26d122a6e28668ec26af036816332c09ef05e0f0a280008e8630c000474220968a29020012e327920012e20fad3480001190c9e48004a8a1122fbf68129200022e1902001262f92400052be4900014cbe5afbf6833490001150be490001449e3ef8e9432e6fbe3a514d27920012497df4cc8652ed7df4cc8a61aeed5a251eed4248471eed46507638f76a534a3b1c7ba92ce63fa30d7092c0465bca131bbded129fbbc1248b0cfdde194bb619fbbc530173e8040bd8b399010e17b16732040d9411d66da150e0e51d66c2440000498be340004942e92c759b192000024450000091854f2c759b294b329be3d00014af8d0001210b867963acd9cce79635d336728651c50d799b0119071d66c644e10e3acd9490ccf0871d66ce51f9c10c658d808e3f9c10c649d008c791c249b1914a6384936524a3a638493672c8432430493602347c79920041b001a3e3cc9004000c0c8030a00b13e3cd9008000d83009055c4f8f3e405f403f80321e21ac4f1a631020000ff602c6b0007fb010000f7d00c0847886b13c699c413e180008b416818d6000ff203680b404d00b5d0847886b13c69a4427c18dd8004560b1a30008ac10000fee0200008d6058d180045580b1a30008cb015bb6844710a8479862c44f860002290400011482c6b0007f501000046902e000008a901000046480a32da111c42a11e618d127c18dd80044e0b1a300089c10000fe60200008ce063263718004d42c68c00229c058d180046380a10cb6844710a8479863c52a500002a991f00c000558b0f8e00022506220008ca0689c504004cc220b8e0865b4223885423cc3010ca940000ad9f1c0004460b138a080098866a4432da111c42a11e6181867c70001108244e2820027c6392732da111c42a11e6181869d232637c60015ccd4c9ccb6844710a8479860a193a993996d088e21508f30c1c3f1c00046c2c88c0023619c504004c8c941fc356299f3c00046433100045902bd2825b7ac535d1c12dbd639f8e00022a18880022a819c504004eb941556d6299f06376001130b1a300089840003ef80800022981634600112602a79b694a78000144a1144440011440be4f36d4a7800014a000014a000014cbe0300014c80000518c4400113c0d24f36da523cd84a312a479b199f06476001123051e6c25ab428f36333ecf36128bbbb3cd8ccc6b0007cd010400201613c00001f2c0400011f82c68c0023f815ac4000049a080007c901000047a0c831a30008fa05658c4440011d83c182e6a24000028468880023904000029440000282187c2fbee9cda220008d418c455b589b35e2a2ef5e6d118a94454c604ccc8a851936e24d180044a0aeb329000009d1224d18004460d27d33094904000f5a0317293e998cd29309b66534a4d24d994c478a60398cbd0003d28098f14c07329a360398492252d80e632d33d2d9a8cc0001e74040001110b1a30008a205556ad1111100047892556ad28c9f0637d8004f3268c00234496d2ad42534c4400116349ed2ad4669df1aab529892355a84932d1aad465ec65a355a94cf8600022a1506358003c680941080b59427c18dd80044c2c68c0022610000f1602c68c00223058d180045f02b5944f8e00022218820022105335949f263760011e38c6c870011f0ce8d6b6a7c700011a348c98de3000a26208008e864e6958260329a56199f26376001122c6c87001190dcd9560951040045c327cd956199927ce1deb14e39e3057651008cc68c00222121c263460011e240a73458c68c00234486f833832532000134b1b31c004588ec61be0ce14a640002758d98e0022469630df0670a621be0b658524670df05b2c394338e1fc3b58008c20679b684398996c2452dc4cb6324f80c000533863b7132d94be83000144c7aec76e265b39a7a8cd4467602318ede7765b394c0866b2bb3b0119659042424fa996411913653a996412928d969d4cb209caa7149546721011a704649e190808d0531a003cd02f531a003cd028a9427c180009385c00003cb02c68c0023e15a262ad130d7c22a676801250b62a646801250c54c6800f240aa2c1a004742bb1a62a125380001322f83000123080001230800078e0518d180046c2ab8d315195200004f200002796be11533b4009085b1532340090862a6340078a06536c54ce3400a5545834008c863b5c698a94d3b5c7a9d54a54b5c7a9d54a643c698a8c946c78d31529494b6b63c698a9ccd193b38d30a808cf345a9c698540460000fa82bb5ca848a2a634007cc1545834008e5f23ed72a3249b5c7dae54a50cf5c7dae54e60000f68210310d2840001eb054000011f0a3a1ad131ac001e90400009184c2e86849464c000144a1143c219a6a3260000a500000a500000a65f018000a64000028c6810cd3610cb3812fb1c32ce0cc21143812a91c2287066109601097e8e1756812987b5289b0f9ab492257cd42535e57cd4675c18df352992d284c6b0007b12b4a21c3a5ad297ba5a12a265bdd0156a72dee95ab5b9a431ad02d807023018618d68200008641580000202810000842048ba86346421008000020f8101b22ea18d39148100097864100107408ebc792d431a02252040025a19040041b0245f9e3c96a18d03148000108824af9e3c96a18d05195f3c792e7631a0e35f3c792d5b39a0e30efc168f25a86341452e77c168f25c86828d04792d4b5da0222250f25a96bb40c4908638e90494654b29e0000532c95c74824a533163a412529728b1d20929cce30670494a56eb8c19c12539a08c86b4469643424975fa590d1952bf4b21a3303650a210010a8239f4db44fbdfa6c24904bdfa6c65410000a556665efd3653297b3ed36528f0cbd9e48532cca086650996566d12e6566124351f32b319459e3e656653102504c804a10845e02d11128c20012e3290de0212519600009e6408004a8c6cb0de0232800004d328c200126327961bc04a65386084f044f04690932808c9124b09328094a965ae501198070168862380849216788e0232f6fcf11cc4f731dd410feea13eea2a0c1e2dbbe96000009b10000131086db1b894000026444adb637332b72b56ea60dcecdb994edcecdba9874f77124c1b74f7732a06dd3ddccc7d1ddc4930bbe8eee6552977d1ddd4fba800dad75001b5c4006da4aabb23205880c73a804d800006de050494e24040003990244324f0494ee40800072e07a023c8d2f0a438310400010d83c00dc791a5e14870e212a3bc5c7239f190702c448a63bc5c7239f190703449251900085418a18ef171c8e7c641c0f152000029518c50c778b8e473e320e00434130c778b8e473e320e00428a09863bc5c7239f19070061ac21613e180008c85ef13000008b856400002645f0c0004542ba8a91c13f53672456133a22309910f14b26f48f3552327c3e00028953d23c09819691e0ccf5ccf025127d733c19ace50876728967292490f676a9653c0000a5539e4e099027938252514a09e4e198e30413c9c53193d71a70cc39dd1d050bdbb44c8544617b7689914238000498c18bdbb44c9200001222a90bdbb454a9611c00025951d217b768b9970e845edda2e5463a117b768b9a04ed11226c09da224a6ca1be10723f9a0a291c50df08391fcd0718251437c20e47f342461c6ca028d9408365041ee9b090873e7ba6c644a97cf74d949239474be7ba6ce54ae78600052d1474be7ba6ce6430c5fbfa6c04508e1862fdf90023204a011202501404a044409412a01284c05e02d12a93780849237e4de023284ff9378094d3fe48f3809cd4616084888950c61608c946580002798b9618c2c1294000026953cb0c61609cee78c18630d399bc23b616094929e11db0b04e53a5a11db0d2990b9f401380497010d604b04a030874c8a2aecc9a4408fb64094f8060002a9470663ed9067e018000ad806cc7db214ccc7dd768a6698fb5c046517e3ed70129fc7d8e3c09cc28a854385551d100001262e8c800126225542224a50000488a4e472aa11329c00012cca7800014b2b7c72aa115348c57d508a972f8c57d508b986435422244230d508992958630d508a952c3186a8454c0e7fe4800a5600011cb1cfff90025a005ca401561684eb3bfe310042d002d002e4e00b4cc2d09d677fce2013c80240aa4c3a2f6ffe2c40400039dc03ac00710aa4c3a2f6ffe3c4080003f480db00a126710aa4c3a2f6ffe0610414000007e7010000859011844783dd0801f94061018f1000012cb9e60004b42e7b1a78004b42f0400fc602e79800127c0a64f1480000924000095858d0c0025617ba1003f0808000127409a59e6a55cf3000252173d8d3c002521782007df0173cc00093606672679b3831a180049c2c80f7944e798001250b9ec69e001250b9e600049702efef694226000144a112080024616595f5e094a708b9ff80014b29b9f980014b29b9f980014cca6e7b1b9e0014cb9f338002421a695f5e09918d03000a26410004b8d8437d786529b9f980014b29b9ec6e780052b9f33800254616b8437d78a673d8d3c0024c58d0c0024c71a6505d5e1973d8d3c0024458d0c00244600000a24bf282eaf14efca0bae75398ca0ba8c594a3f282ea31673683c1003e380b25128800009584000090205ffa2d20000252161e0801f0c05c3f9104a111800056c0006ff804000117c0a304f0fe4433bfa01000045d022784b6688a613c3faf42a6787f6fbc2e64224f634f0009719d86532886529b9ec6e780053329b9ec6e780052cc800095196b6194ca229a5373d8dcf000a26640004988ec21c265114a5373d8dcf000a59900012234b08709944530001bde01000044f023108af994452a55d8457cca2399d1f4bf3310046d06768b440006f3804000111c0f0c109d4412440001bca01000044502000027446b15270c000014cc825d66c25d4d42695f54d46645a232d5dd10c84d830a94c08004d27a24c3a9810009dbb921089837c3a4151bc225093d6a5bc2a600037340200008b4118d651125b560922e92dab0cb71c02000089c184ee92dab14dc3ba9b83480408ce8ea7e8489c23a9fa124000026a16340c0028c587ba1003c080b14753f46532806001422990f18a3a9fa539403000a678b18a3a9fa73cd5451d4fd39ca0180052f54d14753f4e6844c000299c00036d40200008a85a051d051f4a508980005120000144c0006d9804000113086c51d051f4e7ed943a18ae2011800011e22f2ae828fa7298408023456de2bd0c7a0118f49bd695a44fd0948c680c002a9a596913f46674c000056ce8c6e0c002b478a2fc7f6f6b13c6891c149d8feded6278d1237c0aa14508c000011e83428a20000242163418004f38013428124c9830009a539504d0a0cb260c0027693c00025476ea826850a6009aacc8c923ab209aacc94a95cf0c000a5a56413559929a8ac826ab3272cad172168b19011841d31000012e2e7980012e33273c3000289421a3c8ae7b1a1e0014ac68180052b1a060014cb09bf26cf2a53daed21e0985f196b8b7995b23345e28a830745e29000009b100001310e496bcd549c200051349296bc0992824af06675bf78129fadfbc199a35e691e431de04a9218ef026d0af3493d30de04a8ca1fc2906a0d06350532d12150cb68299699100001262c68600126363b414cb54931a0600144a08e3b414cb5cb28060014a7d718668330681180c33413859a045c3630cd04e16683180b382996a91382a2ce0a65ae48f4ea94e0cc1a045223aa53833068318000d4d008000e3602333d4100007d10d53f423e7750f122d8bba87992458f17750f52a6d1c78bba87b9ee30cf0bb503c119d0192ba8100007b6058d6000f6c0c3491712083003a6922e6429000034e402000383809c0c0aba6922ea44000049c2c6860012708001a6e010001c14040000914111aae9a48bb9246358003d302c686001250b0d030d5eb52170458d03000a50000f44080001230b1a06001422c290c357ad485c3180003cf0200004842c681800532c2374b5eb52170c58d6000f340c161ba5af5a90b8a33561ba5af5ab74b8e32000012631230d5eb6a4d70c58d6000f1c0800005285861abd6d49ae28c061abd6ac94d71453ed71a252594d16b8d1292ce60003484020003af03c0625112a62d26358003f60e4452a9884a6358003f208000051223a553119a3a5ddd894cc6b0007d4114aa4a58cbdc74aef652ce66343000951a0000d13008c2a264830009313dcac3a4c9060012237394422531ac001eb0400009651a25ce51099c680c002b5865cdd1c42a71a18004ac4cb9f6530a980003ca08cb7c3a2199bc22480003c20e08733784ca7a9e1ccde1534f0b6b9bc2e6940007d84761a4050994a0003e434b0d20284cc0006f901189ea12282983c489869bc14c1e6498d06001322c4cde0a60f52800004f233b3782983dccfa765e0b4143c11bf3e5e0b4143c3198af0573b3d4956ef0573b3dca2d6de0dc3678232ad7cba879da5b3c7194b029827dc290788424d14a6200027c671500013e2425334d4000014c8001b5c05225da4d013448001b5404ba5ba6819a52ed35884cd254e632129474e63233c728798c94c9e8f349f21f4f0258c3e9e0ccc046514880009113d4246d29100012cdd6123094e5d612319cbaeb5a32994146d12a560518491a6b028c653a1ab028c663200e48d7d011e00000e2e02470db22ba9020000f34082cce3d91b8220915b32cce3d91b8a214610801e481ad996671ec8dc51131a0c0027468180146ccb338f646e38923260c0026c63ae51b32cce3d91b922a58c9800029593060013234c24c3b3260c00279c79210894f539e4842669cf8c950a9a32c0001362c06f8749233c00013231aa8de112a58c9800029633c00013cd2aa37844d19e00009a696a8de132909cb546f0a9a40f378449601c79bc26529471e6f0a9a56eb3cde173264719e6f0a978c719e6f0b9b28b062c800004d2e78c0009b173d8d1e001362e78c0009c84ef98a9d00001322c68300099100001370cd1b0b631a0c002795bca4e78c0009a5cf63478004d281b7b53040013ac93865e098873c60004f8b1d129000009e523516a699cf18001362a38c441337b1a3c00275923246510ccf0768b48fe75104aecff9d443328e52462568ed7cd2e8c200a57cd2c6ba3c80296955a3b642928e096c73c219be2fa5025c1631c0cf020000f282c6b00079417826346001150a80c264460011309e25144c88c0022218bd29a4f80c0005128c6b0007e8400011e2434477ca04be0c68d80052b1a060014a0001f6163460011a2c681800532c2dc77ca0cc0001f21818efe6b0cb1ac001ee10ec77f358a60000f50b0c77b2163283b1dec8594f4763bef5259cc192840001f45e0f196880003d888cf190924928e33c64654b29e000052d14719e323321e38cf1929649478e33c64e6e8940940a250501000818598f9a2090a02001010b8c7cd10c888938631f34452519600009e63258631f34472800004d2ce28218f344011e9c304218f31c2428ce12d71f34472478504bb9e6384831529412ee798e120c61b996821977704ba90922eb9edc12e08882975cf6e0970c4968c52eb9edc12e28a8462975cf6e09714633d404793d40a1f4fd041d7c3c4843aebe1e245473af87992c118e75f0f52a5978c73af87b9d1b8c73bf078232414639d3444f72f80c00052bd8431ceb422f0463b18e752308bc11430c73a91845e18cacce9d0099803906f6693202c400001cc404837b3499020000fbc0b45e0decd2a4112000007da04337837b34b90a2200088e063090004470230166f06f66972273c60004f3800004820880599782f6520449d31800134af7d665e0bd9483152618004b42e98c0009dd77d665e0bd948518acce6a17b2906248d272cce6a17b290a2a56c9080029684e599cd42f6521462115667350bd94871401c115667350bd948919879c4de1124e78c000991729f13784ca000013c99e7c4de153424f3b655bc2e60453b654b820462196ef0992399c32dde152a59c32dde153084062000025c611c00025c44d14908784734d73c3000295cf0c000a65c678cd0131cc60858254c6085866118a0e09713c62838660ac5151248559a58000026c5530d604a00001322a5a61ac19a584786b0a6518b0d60ca84000275b278c586b0a69b16b0249952d8b5832a2a5b16b066244cb4270082309cc8b2322e00000928400009786524e645929240000246120c749399164e5420000a5a20001210cb7c6493311c808cc63829988e40450a70c775af4e532e38c0628d7a723acb8a2bb918a35e9c8eb2e38c4219af4e532e1894d000092597a10cd7a72997145174219af4e532e38cc2b7a7299704440a056f4e532e1892e5ca056f4e532e28a975ca056f4e532e38dba8372815bd394cb9232842007d7c21003ec01003ea610801f6ac2f2bb10370c44d9814c130502000844183e80021107c161000023a1a0e25d8e294e430008c86b38e6b6222000ad84b98e0268900040e0cdcb9b65633831e6d9594c30a88888bec3a4d8a20009e5aef7c4225000009a45b7be2133f2dbd5ecd21730344508921abcd1142655b79a22854c34c942209e32122108278c8c92110170b61efcaf2478e2f80c00052be0300014cbcd570b61efcaf24792334bee16c3df95e48f245cf70961d797c90f0b185c2d87a9a95e48f245a14384b0ea54be487858cd8e822f23d4824e822f23d484f97411791ee448ecba12e43c11265f9d97425c87862a5f9d97425c878633aea02b035d408f06abe824d1aafa1500001ea1682c68b89100001262d70c0012620001e610796345cc9238cf2c68ba95080002953f58cf2c68bb99c678248d1772ee19e148d0b82302cfda5cc881e59fb4ba9286a4f2cfda5dca9a93cb3f6977318123c2504f0942e04dc2d10e2e6a10494cd73508653a600002b64c7050c3bda0a43e3982be1e342a4c8ef68290f8e60af8043430ef68290873057c346a1877b41487fce60a83c6a1c7b41487c7948af85889ae180024c5a75ed0521f1e522be1a24800004888535ed0521f1e522be1e2a56b8600096418a6bda0a43e3ca457c0219f29af69e321f1e522be010a8d4d7b4f190f8f2915f00863ed47311f29095e488a06bda0a421e522be162536a6bda0a421e522be1a2868a6bda0a421e522be1e33a8a6bda0a421e522be010ca30026b8007fd5004000c6a80241003faa0136801faa026358003e880d100a92fee8131ac001f3c040003e780a301252de8904000104202000399c0298072eca5bd321000040f808000e6500d80000228812bbb296f54898d06001362c0000129088577652deb92464c18004c8ce0018c70071fba15fa52ce81152be0300014ac9830009e67000c628020000144d3742bf4a59d023484dc003e180c266001f0c05930600134ce0018c3007c7a15fa556ae85152780068b4016cf000d16802c9830009d9c00318200f3d42bf4aad5d0a2970638007bf015bd8e001efc056cc0034560080afd2aaaf4089464c000144a10c6b0007bd0178382bf4aaabd062d8ca6b671c0052b66b641c0052b66b641c00532d7c26b64dc00532b9b1c003dd80d29c15fa5555e83191f018000a241db2dfa5555e8516cd6c83800a56be135b26e0029573638007b7018c3b2dddc12481196f638007b50163d8003da80a4b26f7ba9a5cadec7000f6602c7b0007b301a164def7534b982064c400004bc2c6860012f0cca53c0000a2508a18f6000f5a02e0c5e454a6f86c00052be0300014a000014cbe030001462f831a36001462c830007ab017c0600028a11b43e4da6d3d1358f6000f4e02a39d1013231a0600144b1ec001e9405691e6be0300014af831a360014ac830007a30150d23c098000090858d6000f42038b7b5c003d080916dad5401000a26900004b8d18de000f3e030ae965a0981ba5968666418003cd80b1166fa84a94c659bea333d8de000f2e02f8000f2e0289b2b5320c001e54058a14c9413906000f2602a1b52ca19a2b14447104ac527c0c0004f2f8180009d17b92acd4000026900001362a7255813dce49b3c1997bb5a4c497b6825424bdb41328b95a4c44854a0953921528663021f0e843a1f0e8a83193d94a926340c0028448000046888c18c9eca5ca6500c00299a40030e600a3f44608c9d812046143000fc40b280600144d2001871007c6230464c4244851da6001bb6016500c002979d230464c4244851970638007da056f638007da056cc003764020608c988249022c6b0007d605e3630464d5b124851b808160658400008d17c300011f0be0c6ec0023e17c3000114823788000116200008e858d18004742000089c15900002245f0c00046c2f831bb0008d85f0c00044a0aea2be0c6ec0023216346001190c8d09fa9b3c213099e90584d0f142878a2443c5221691e6a49a9691e04c0cb48f0669193e1f00014b193e0f00014ad98f3646b913c0974ae44f066b694265b4a26358003c502b7b5c003c502c1b4e94d8de000f0c0af0606522536378003c1034c1819489aca509965289652924911656a9653c0000a5470c50ffc841c21464118a1ff90838428a4a22823143ff210708718c60846287fe420e112394118610ffc841c22460001d1c04e0bc18f6000f582c78400008e858d18004742c7b0007a41788863460011b0800079c1e141a688a4c6830009e40001190b1ac001e5058d060013a2c683000998588ed13534b1a30008b840003c60c000026c400004c4267751013f2775b351980001130b1ac001fe163418004e8b147126931a30008884be3890251be38906663460011a381e89b49ab9b1700116300efa26129b1ab000891a477d130996cc0035fc026285b4875d141612a57450584cc7b0007d17b4a100007b181da511e5ddad29be2e001f996bab41298d6000f4aded7000f4a96d756866c4b6feedef5cd68101cb68100007d604000719014c039072da080003e90200038b80840000104409072da118000023e104aa0cb0c8a410004842fa892a832c524c482000971b3a2797d94b942230000ad9000009517928e8bd7b02408c4a3a2f5e4204831a264928e8bd6f0b120c69494745ebcaa5890a30000124b09c17bd7b02408b26f9170012afbb382f7af604831a2cbe40a9322842f902a4c9201c5f2054a950200029579b1c5f2054b988e2f9fc152e5e8471797c1120466f84f171a0d59100000274400004ec2ba8a92492f537296a4098394317283300edad5040004eae3e3968267594883e25adaa6676925609985a7f2ac3369fcbfaca6cded582517bed58262165294c10004f2d83d95aa60800269969e4a099d2d0fa12dfd84831886b5c7ed4b923612d73ec2408a5c76c25ae7d84831ac61ec25ae7d848518e1504388d874295c6422454086b8c84c94c10004d8bea30d7190a953040013237d461ae321732269f10961802047c9ca7c4258600831c1a7c425b29008319aa1ad91285490861ad91285caefc2096c89020460001cf0596502081b8ed960904a000010f0b7c76cb0c840000898583a7df1db2c52200002444bafbe3b658e4a610004b2ea177ff3ed6008a34400009263305dffcfb5806346177ff3efeb018c3ef8edaba9c897c7ff3eeb500893ca3ff9f75a80c55947ff3eeb5028d3e08ad9629096df0456cb1c8937f7f0976b0044935fd87a12dcbb1a245254d3d61d0ab96c1a058d8e1a62b6b5c824e1e9c732ec683108041e9c732ec685112e3c20f4e39976343894c9e107a71ccbb1a24514565107a71ccbb1a2467015c1780cf020000fa82c6b0007d410000fb40bc131a300088c11806168322300088418c00317c03e0f87c51000012b0be0c0004ac2c88c0023e18c0031740200004b431a9f34a53c0000a251f018000a084416c9471800948400011d0a83447abe04a536370c002958d03000a57c18d1b000a716340c0029c56d64a39c0049c2c68c0023616340c002861616e3d5f0665b251c60024a1411935be0ca958d180045c2c681800538cc371935be14c8e326ba5a94a965388e0022616b1729c78e0028c5ae78c9ae96a7300c64d74b5395b08c95922a01196d64a39c00488c0c7ae758656c94718009658f845bd8004b21d8f5ceb14cc8b6300096447aa61632eb71ea98594c2517000f50c1b17000f50b2230008a6a35b309128e001ab405b1c0035680b2230008d8c00310403478d9848a0b638007885eb6380078856cc003558084ca100007f178544da28ad8e001f464e3544c24900003d88ae3544c65480000a595300002962b638007919a49b3edad75303191c6d9f6d6ba9828a8028e36cfb6b5d4c1c68e36cfb6debd4c246c83c08e03050100081417f84e10100080c178b80000804178a629100000274400021e106e99a8c8c00015b2000009b112b69809a12b73d60cca8895b9568660dceac12a010009d749db9d586600002595274d5a400004926174d4252c2e9a8cc00010a2d078a26be30b8008317b763cd24000081116f6781294d8b6be30fb800a56be30b800865376f6783336f6cb519404b6aa6a3324ca09717593090a2eb261226238bac98c92084717593295287e11c5d64ce65d08e2d35c99ca94238b4d7267331ac001f30660f022818f6000f882cf0400010182c698004060b1ec001ef05e131a600100820001ed06870695e28800021e16358003d60b1a1800498b1a18004942c46d79a4c6980043420001e905000009110000246132b7781285858d6000f382000014ac6860012cb1a180048426395bbc1992e56f96a32a495be5a8ccc698004142c06c4da26ae4cb8008186036d89849498db00080866e56db13194d5c9970010e22f95b6c4ca626595b6c4ce65b3000d1c094616d140b71858494e4adc61632a5f2b718594e52656e30b3998f6000fa3ed2826358003d8aded7000f636d2840001e44ebddad100007e4bfeda092398dff6d0ca8f838007d36c6ffb68a6080f4f28100007f8505d3c120a08001fa1762b20ba78a4230820007d85c22b20ba78e440001f21608411721ebc01128c980002894000013223a1045c87af00c51a3000052ae67a1045c87af01467a146bbbaa0117dae851aeeea80c6710cedee4d6724dc208eddc958045f1a0823b7725603198c36f7d4a4479b8c36f7d4e4a116d8c3ddd5008a3925b630f6156a051b81369412e476b427146d04892438a368648861c51b452a90a0828a3754023e143e85146ea80c6e403e1f6e804f00001bb817e8f689010000e6820157d1ed5204b8a82afa3dae4141f8003920c6aa1af47681108407daa86bd1da0c44ab5fb550d7a3b4289116aafdaa86bd1da1c54cc0000498a3415557ed5435e8ed1235557ed5ebd1da1c68a15ed142ad0f62058c0000492260d7ed5435e8ed1228aa302af68a15687d02c61f6aa1af5502224cbfdaa86bd541893126bfc7b6bfa29a1c5088c0002b6c702a6bfc7b6bfa29a2466b80c00154c49535fff6bfa29a1c654d7ffdad0a6851a18778edbfaf29a058c909306bf1edafe8a689152c22600014b49306bf1edafe8a6891a0881578edbfa14d02c5d3822055e3b6fe85340d18f602673ca045029e5050800080c1649e50a10001008342c33da28400043c2f7461e000498b7611e092413bb08f0cabaf3bb0bb4ce613bb0a15aa53199dd850ad734531144423ec4d29a00009e672c00013ca8dfc4094278dfc4199e37c316a993e0de049249eee0008119b95f06f06529be0d76f00052ce180010cca532be0de14d421be0de14ba98437c1bc39a3b3da0a05d74f0c84a07a105d74f148a1173fc000918689385dbc1248000048433845cff80013628942ede1952000029654c0000a5845cff00025c400004c8cd5a85dbc33204742ede294932823a176f1ce71d0d642a667a2ede1921c247a2ede2952123d176f14d422af78644ba1157bc324a64a1157bc52a32508abde29b0e2da011f0e2da0261c5b4080716d04995872c24298d61cb1911031ac396324abbe35872ca55e77c6b0e59cce8b83744b075808c31ac3bb6a924ce71ac3bb6b94f576510c1cfd6831eaeca27a639fad0a3027ae8021ed93a89009b64ea2404d8081cdb275520570360ee19b69a8110400010a82d7300042a0cc2381271380000122827246b818002898200041e091445eb15089800052c22d71b00052c500020d061130000a661130000a318463acda2800105830898000508b65d1a6a080010482000014af374681342000207060d7700040e0bc61cd45000205061130000a56bc630e04c8b38335420000a54dc670604cb9b43025133e6d0c199336a911069b7535c06000ad8200041c291529a16898a0004142d72da7cb4cc20002061835dc001030c9730e04c39aae2d12a4d5716898e1510ee152a64c3a844600015b09590844ca5dd09099a5256c242a69bca09406f284c2a179de0914900009114d3572f3bc5251d29ab979de39468d10714dbae678011e48d98a1883ac21c6998a0e21ed722798a0e21ed724c932628620ed022a499314310768118141c5a9909397a8a0e2d5c8950bd450716ae4a3522ea28622a04553922ea28622a0c78704e2ea28622a1464bb5409136a8255daa17036a8a38f5c5a24b00000931129eb8b4ca0fa1c00051347ab29eb8b54f0d194f5c5ae6529ffae5aa53628ffd72d533e62e16400002745f5154613e0001362928a7a9b40e9d404ca940000ada524d6026518a4d6066033ea02666bc5252d79a9cdabcd

private def blockRank (i : ℕ) : ℕ :=
  if 0 ≤ i ∧ i ≤ 608 then 0 + (i-0) else
  if 1183 ≤ i ∧ i ≤ 1183 then 609 + (i-1183) else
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

private def active (i : ℕ) : Bool := decide (i ≤ 9742 ∨ (18929 ≤ i ∧ i ≤ 18936))

private def kept (i : ℕ) : Bool := active i || decide (i = 18928)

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
    (no0 : ¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)))
    (i : Fin 18937) (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :
    guardedRowValid db guard 21 i = true := by
  by_cases live : active i = true
  · apply maskedRow_sound db mask witness encoded 4 21 i
    apply pairedRow_sound db mask witness 4 21 i (rowActions i) rfl (fun _ => rfl)
    have ok : Good i := by simpa using (append (append (append (append page0 page1) (append page2 (append page3 page4))) (append (append page5 (append page6 page7)) (append page8 (append page9 page10)))) (append (append (append page11 page12) (append page13 (append page14 page15))) (append (append page16 (append page17 page18)) (append page19 (append page20 page21))))) i
    simpa [Good, live] using ok
  · have dead : active i = false := by cases h : active i <;> simp_all
    by_cases hit0 : i.val = 18928
    · exact (no0 (diagram18928.mp (by simpa only [hit0] using present))).elim
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead, hit0])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 4) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (no0 : ¬ (∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,1),(4,3),(5,0),(6,1),(7,5),(8,6),(9,5),(10,2),(11,6),(12,4)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply local_search_from_marked_row (total := 18937) (root := 18936) G
    distance cap floor ordinary atA atB near db witness (by decide)
  · exact marked_root_of_distance G connected (by decide : 0 < 4) distance (db 18936) [0,1,2,3,4] (by decide +kernel)
  · exact allRows no0

end Erdos64BoundedCycles.LocalDistance4Region2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near no0
  exact Erdos64BoundedCycles.LocalDistance4Region2.complete G conn distance cap floor ordinary atA atB near no0
