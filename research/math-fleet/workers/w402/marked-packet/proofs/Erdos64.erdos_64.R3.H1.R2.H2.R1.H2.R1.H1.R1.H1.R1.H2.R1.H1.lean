import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

/-! The finite certificate for marked vertices at distance 3. -/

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

namespace Erdos64BoundedCycles.LocalDistance3Region1

open SimpleGraph

private def blockSizes : ℕ := 0x240b03a10034288c60d04d1a09467a0f33541a00010547e1c644896346652064174ac140792456540a80000000961b594a936190c45487998966d40b50ca5490000000000028a67ed85edd4acf14950dcd63f83b0fa0000000000002d4b3f41444e184953364f5426aed2f280000000287f496c94ae976fc423c5645255b6a5520da400000000000a27e7079696c3fa0f85156783e82602b80000000000013968d8c19ca54cc0e0dd9a04e0d55cba000000003c0c85a371d3fa00be421047c88322e4be81900000000703b219350c4e1f8d1892c6c2b13c3e201e6400000003a909e7f1cca4930b058a4dbc803e1951fc890002157a9882a47231c5717c7314c7b158770b0341068000000000003d3658734353c270443d6e2751534f298000000013095331bd0057281e0b0431a885c13c4a36a400000000000afeb653c64594d433c287b3e7f367c408000000000000000133e808d4597afdd1f68de5c28911c000118d95310f88d6a501fe2a086290ff134431a83fa0000000000000003ff938b9d43f8f3a64d9364ba7b11c00000001f10a486b5d1d9235986c5515294ac29c8a7900000000000245e5c1aaed24f9de9166c5eee531a8d200000000000048d7fc906cb45ec79be05b62dd563f8d800000000acbf1d23e4690170b0d4c776a98c2612f8764000000000005336346434916e8a587d52d5814060b48000000000000fdb1e63d0ce37110ecdce2f4fb31e94e00000000000037af2b333533341fc673355e2d49513180000000000000002641b3ab7e0bda19f08719f50ed0dc00000000000537ed567a5302425492635445a9431618000000000000e16501115d48e4ed05322b4901016932000000002994c7c5f2d140627d7333a2abb692f4fa7f90000000000014189da39b188f9dd75622d4e813ce16e0000000000008a51564656643f504ea1584a4b933b54800000000000000028d8a7be87896ed425aeba4ccaad5c0000000000000007b07b786ea573159772fd8b920c37000000000001456161448d7eabf789d10d0d013255960000000000002d359c48413f1c4d6f587b383636383b800000000c652441ac985f441843219110e0ff736da124000000000002f78d4a0cd847db63332333c4f3247368000000000001495ed61df8e8dcece17591910189312e000000001c4393114433599075661a4829b3f8fcbc3a900000000d2703598cb66122148c25d328adb7455c4ea400071cf02f8a25855136c3c18c644f8611007945216a00000001e06649a4452ab7f0c208ec740b4a6a24ca4a400000000000589423352435a48f878a503f3e4266608000000000001bd3131a60eab395624cd2149a8c4f0a2000000000000353a73ae9641443f315b276360523f828000000000000ea3518fd5945411df301d199b0a52f02000000001c89c60371c0e87c80209005aa67eca8dc3b900000000000199ee2a6b55b6c6390150c50544f0f13200000000420e91f60541c4702d7fd14723316a69c27c9000000000002818e09716e3d57618f4f91e550db92fa0000000000003b92617772753c3425394d68945739348000000000001c984dc797ed0c4d0f0c9796de60dec9a0000000000009a333d291c9a91a77066433f635a337180000000000024545d91d2929418915092141359c8236000000000000599679317d56414b627c9455655e7b3f8000000000000793e34a8fd61456880ad19353cf0f146000000000000533e669bcda55a656fa0368065405d8a80000000000014d68e889560081fd69d8fd48d4c4dd8600000000000000007ead8ad597684284a1a7cd5b2dc170000000000016160e5190545394dc6c2130294b9f10a0000000000000000675da4ea54dfa468bb652f53d93a7000000000000000215db74614c77977c18d2123fafddc0000000000000004e9123062cd926a12d4b4767112e7000000000000fd7ced1627a52111ddb11d15153d2666000000000000404654c4778b6e362b4056384637366880000000000029b88f4f4e0e8d9190d212512c8fce8e600000000000044542d393c5174494e1d355f7e71a44f80000000000000002ac0a71dc427c91bba828a5d2bf75c00000001f90446351e8fc88be97455bce0a8af0be629000000000001b4eee1ecfc4e4ba14115fcc47cd4ca260000000000006160668b9acb282332549f32329a39368000000000000859d89295b247130d0a924a1214080960000000000003749502f333339ec923b21787524777280000000000000001bc58474eb681a386c91c25556711c00000003e10080254f3ba090ca81f18c803b2b89041900000000000139c5a48c757a04c0d890b4d48cace0fe000000000000963a649084f3ab7058af458e4c4c4a6f80000000000000002c41b345d344ec6e63715a22f85e9c00000001a0f8362328164b4531e0945a3b215a54eb990000000226e182d29889e3ba34ac4f1b07c76801c8d240000000160ea7b02a3981606f30215064716118fc4c90000000000011ce1020900fd212544d6b9a0fcdcc53a0000000000005874372c51952f4d8050503f4263383f8000000000000cd5ce0acd8e94d1d30d0f115317a5952000000000000392b38313256363c586fcdc9bd6a375d800000000000290c1395ca8d155ed3528a4d56570b8ee000000001c226043135970ca3a1d0cc7222198bc442d900000000963821118d3277bc9464892b398f4c361a9a400000004134dc671322acee7464c9a0d3e8ecd86893900000000000151f4ed89b0c160f8f131ad31ea2934d600000000000055262d40753b413c9882905b56a0c15c80000000000000003a9c43c77375cdda3352fa11c51a1c00000002b8944633182960533f96a2bba26296f1b919000000000003aec39fecf55ac5e5a5f5b5a98e6a952a000000000000677479678b365d41477ae6906f32686780000000000000002d33694617a813e1a8657323886fdc000000000002f437b343f1c33539968c2ca8188605d800000000000000019725b01c72ab63c55b0d607a8b3dc0000000000000003ab26329906823631a2ac6b669bd700006217c7e5fd406a5868f9cb45d9353a055b4e1112800000002e4c2bd58c3d5180f05c744ed69246b7eb1c9000000010459209fd250fb62dcc28a410c8fe7a5ebb2400000003337612602796886d55541f31eede3b488c19000000010a8f65a812a2110a6c58291f1885c3b8b4da400000000000bfa8aef094aba137483d40845b394945800000000a83f210f5cb232caadb6a2aaa85749a39aba4000000032b8856331b0c60ac1ad3b13ee35c978aa69900000000b048bf9e0feb3538fc8e451f9a5dcb17a6ae40000000b698ce23b2392d84b21c1048c6b2411d40ae900000000929e6c67f18b94c4d67ca42609c5a362090a400000001f9c46a40140e86e433c8f4851141130b692900000000000222b881265c94d12333766cd89a01f4f20000000000003348a32c3139dd6c67682d343d2c322e8000000000001ea4655513178e61615323e565c98d54200000000198d44a3d219147a251b904b2ba802eaa6b59000000013867559f460274baa20ab93c0d12a90309924000000000005f574d324484672731699b7861416244800000000000100f9b5c2390114c590ecf919223f78da0000000000008a50428933255836b43c3e524a262f41800000000000168644d1d86c96d3c8c79e93578ecc56a0000000028900cc2e180cc7c8a3f98550f6b8c71fc6a900000000000231b0d4c61181ada51509f56d5848ad760000000000000000b70dbb794cd5b1508592c36bf5a070000000000032505a4bce4e4d0ec8c9d40a95488bcb600000000160f54e757ed465ec58ca9576c685b3d08829000000000002ba1df1e94b253d1874a09d00e50575820000000000000000dadad2e58914bc81ab5ebbf9dd4d700000000000121d12cc4d9052e8661b94e253500491e00000000000024264baa8496395e675d365c5d313c3d8000000000000000243b771de9544f18d0788fa347109c0000000000028394127334535461a2531403e3257c6800011923136425305c25d4cd34468d93d8503a4731a6800000001fc8f3c6c4fb5d5a8c9b61cb24053275b088900000000cc777e119449f4a35ca4f15b50124ec5918a4000000000003c58794e92b4c1442f53c6da5f58223f8000000000002acf520bcf9bc9dedd0e0808cb0c0b88e000000000000248d599f2b2b312d2221333f82362e86800000000c46e3c950c4a4442394ed7c8b49a8a363152400000000000ae4e70392a8b68703138394051c85e388000000000000e224f1dd9e91697508e9214e3d1501060000000000004260306483444b313c2f39723c3b4952800000000e0a436928fa6c54224c891310f08c88f652240000000ea0804e331b93aa5563b9187e4b550d05a2f90000000000000001642e901ac047457d463477cec50dc0000000000031353d253135302e67b194ed7d6778498000000000000dced109e05491cfd986d44acf59539a20000000000003d3a797049504d984ddba0c83535ccd5800000000000135d98578d52d5956361d51759df1f3c2000000006050ea6e6470f43ab59a0f4e43d349007e89900000000000221fdccf5ddf1eb14bcdd10c89959eb4600000000000053372c332f51375432572a3733958088800000001874c583505634371ecf254149bc9a231c0e240000000000021567d34254d5285252a5ca95b6b4747800000000000000012d6bad9f4c5d3562565cf1445ad9c000000000003e2975b7ef6f9a414a3e3021585b441d80000000000005c48bb223539f5553890bd28c964fcea00000000000022254a353d615fac73a3e9cf845093af8000000000001d581a9f3255d98d4f905c9816a18e95a0000000000003f3b85563c785c35585f37623841333c8000000000001217931c6dcedf51d406c6cc948e119ce00000000000060713e29a9a7346c5d3e5a39724931658000000000002564d71214d20dd252d61dd621045529a0000000000000000aac66af92f994a50c2aaa74e1ec870000000000000002b30e70f33c78b59dac474dcbd4cdc000000000000000bad18a06cceeb87ce20a661b76b6700000000000188489180de8db9d9c8b8c09494bcecde0000000000004f4e5d8e56db253c3c3665295a56413d800000000000159d5b8994531a964ee0cf4dc80ccecf200000000000039223258577791c59b333d407a2a397280000000000014d7088fd14aa5fc560993db134c8c5c6000000000000000072a994b9542c39a8d212e815e1397000000000000000262e7323a377b52e52b503e336ce1c00000000000000082cbdbf93a65dd6391d3897295bb700000000b85e4a84822482baa06d1c11aa4a0a5160ce40000000000000006cfa524568e4acd2e125a64c5cc4700000000000000030cea5c30dec162856b392f942481c000000000006537914f532c3a302d356a1c255e643f800000000e67b3c06c52a331a7216ff64320ea592aa2a4000000000005d578f313223b025249643632694b6d3800000000000308f94d4d4cfca0ecc475d96a2a19c14e00000000000055594b704f8c94b1d2a89158626141358000000000000f109597d6598edb2059d95b58cf8f4aa0000000000000000e3e2433c8dda623ac20b2e892b4170000000000011120d901010a016e819e34b0b150f8da00000000000049244a55832c523c2c3f2837351c2c31800000000000171660675d56e614d70dc9cc09939460e0000000000001f4c6e47303b7db9933232433d676c41800000000000000023afbf011b276dd33262e655dfaf5c000000000003934483648313c38272a3f395c96b48a8000000000001d8e0b0953ce094c891195aa1f204d8fa00000000000024332f352432353f417fb1709b694545800000000000000019485af22648b42649469213ab491c0000000000057403d1d221c54962d423a2c3d7f1c508000000000001999a07bdfd39453529254cdce525315e0000000000001e8475cf7bb6a73d51764b573e4b3c3e80000000000000002039d70175ed1c97ab38b139c48a1c0000000000000006c7d2a3393e17291e643586ee12d70000000000000002fc53951fc8491a6a864b5ca36ee9c0000000000000008089de1c79b949993a5d29fa28da700000000000155657db9c53d82055dd1b6561d10c10e0000000000004130f8aa271b952e2f23657e69422e35800000000000148d95a18ccc50d24909cc0ddecd9390e000000000000451d222423419b554941373d73465f41800000000c26a208f494470a060262226928b264820ea400000000000753e36222231312c24404e6998727a9f8000000000001556cf17151820d653cd1893ced20809200000000000033251e3b7d6f96446844473e3e343b3e800000000ca3220118985341988284d3b1993321c9a524000000000008a2d294c6695ca374b3e283a4f44343b800000000000088c9197d19bd352e82847538dc7494c6000000001588c563f1e91cc6582a8c4c6d55e33db1be900000002818dde6ad7aac49b30e3196f154ee92190be400000000000343e36518ab02e681d291ca1f3c09d6380000000000000001758755aae776d7ee2c8c92d3769dc00000000000323e568031a68bfd6e40465c924e644e8000000000000c844646cb518b229a4ad28b8d8d50892000000000000363a36576eb9eb9ce668ac5c6681855b800000000000000018386ab66546ecd335689943174c9c0000000000000007a9dbb599d30627505b46a305b5c700000000000180c4f4fe139119592555051e00748cb6000000000000000060cbeff9f5a2ba8904f2b4ce20bd7000000008ca0780f5a09f92eaa5d7d649cc40c59425a400000002b1185c488b286316b522e8b8c4590b10c369000000000002697181f960f5617954d5f1b0f70f27ae000000002627c5e278348544323798c82a27eaac842b900000000c23d38b02264d1b098643650c4d4c351194a40000000358907035522b9ed57492c6af5f3ec1da2b09000000005aa536a5c64bc209319f0c4eae85cb1650ea40000000000059c13246879f3a4f80b95daf8a4ca165800000000000209c97cf11cf699150128cb2e4ed88cae000000001d3106a3f118c464332eb2e1ee62c9f8aa3d900000000000000031766589260b960f325c8e24e7a91c000000000003445437e63d49e655c2e3c395240584480000000000010d491d4175cd466ce9313e80918e11c60000000075b0a60de612e1d45831a10b65e208fc80629000000000001f8ad7a116904f95588c92f5a575898be00000000000000006936aa64ebe7665eba650a7b91b1700000000000101790719ce00acb138c1652928b0b5160000000000000000d28d5bb54e2656a1ca55ac90e055700000000000210f991211d38c0f92c711539f15588be00000000000040282d33454561703774926d8dec9f548000000000001cd707cd198d4b1251cc472aa15320ad6000000000000943c1d42a279514252314d4a2f4a4e59800000000000222948cd4b879b0b1352cddf0acd0e49a00000000000000008e89b49c1124a96aceabd691a5bf700000000000000020c469b9cf7b3218bb8cb56bc8b09c000000000001c526b8c4ab24340794a533b3b5c6495800000000000000020c880f4eaed73d82568bd42f7d05c0000000000000006f0fe3ba085bbfbb4644f8b0254970000000000017c9d8d35932a032d4a11c12554cdb14e00000000000036882a1d233024242f4c99851e22246080000000000026111051e39011114789ccd6968f8dcea000000001d910a47a4cc10b86320968b22c188ec564590000000000000003f73f4d6e5e68e652b72f9f224b9dc00000005819c643a950884651579752a8767a290c569000000000000bcc8e5c97cc08d69f0c0cd6609e0f8be0000000000003a361c30303a4d2c3d1e629f64455b6580000000000000002ee7dd0a5555ce65476ac9b40265dc0000000000012344a352628523d3e603a3424342996800000000586439b7edb058f255861f189ba9c933d22e4000000083a51b2862e9dd84741e2f48c3b28a0d00379000000000000c4f8f940adfa06d15ca9353ccc749cd2000000000000431b2e87803122393623363a32796dae8000000000000f1953558c4e109e205da5eb8f3852d120000000015a99f03432b5d18fa9b518a07f423b9382b9000000000002021a15153955d39de4e5e94995f9b8d20000000000003298557fd6b4deda9577af675d5382568000000000000f9395ed0d8f0f4e46ca92ac1016cd0ca0000000000002358535466aed1aa835051734a56586c80000000000000001c35ed4a726a95adde9ad5a4e4eedc0000000000039454f504d3f91c9a6c99e46444b513880000000000021178c5c550acb18c9c7618c92528a8c6000000000000476839451d296b6180363d23333d405480000000000006878c68994d54d595c8971488ccdc94e000000000000000076c1e3940c5fc4c522acaa535d6d700000000a68651bb24a3118a084e1f41a208a21160da400000000000e469962032392d392c8c393a43233b6580000000000009642c5acb4e914e630e568bd0538ad22000000000000569aa3363c3e5123302a36382a718a6d8000000000002de55c0f924dd0908fcc1093139209d0a00000000000037a86d302b31324537323c296540431e80000000000000001dc986816b88515fd69f314667b19c000000000004e1d32364a472f5d7e8a6388a2645e5d8000000000000000283e98d63d478f6ac68542a5d3089c00000000000203c6c5c95814a4d50294a5250335b588000000000000000182138a196746a193b3c88eafb0a5c0000000000000008eae2a8427519e5f614c756c9421700000000000080f13961ea70dd1d00c4ec6c8ca4f97e00000000000036432a72648288a049503c343f484a4a80000000000000001c54b1933f9269a0a47f32e599e91c000000000000000cec284e80956da5ed591c40a31b370000000000012d2cad0d04e948ce50a0bcf1008888d6000000001c0dc3a210e0d0b852218ac783822ad12d049000000013a232fe6358c367964c28519140d05b0fca640000000c127440921d174723a154a31cbe9390d48989000000000000d0e49a6c9a5e4f2efd099d95996574ea000000001d0cc4638201ce4b0595e28fc5d36b396696900000001cee287c1a4d79b72686c3b239de067a4a28e4000000000006f3a3b5275a397ad48823c8740573c4e8000000000001c18919c97d9a4d919e8171a64ea4b9aa000000009add6c50376b25e83517a9582dd1e0e4b26a900000000fc2d1e91db52757a095ac33932d96503788e4000000059c8096d176124cc6918a08fc2f42270f04c9000000000000b8f0e66249293a1964c934d4ccbd74ba0000000000003c388d842933433a3b2a3a2930423f7580000000000020a1d67a234c8b948d590e4d10ca999020000000000000000869d53190a36c69f82c4f4cbddcc70000000088568386c3023218d484342f168cc46220c64000000000002c494c4b284568464753a0bfc3d6669b8000000000000000162f9b2a9aea4ace287f05d244589c000000000003b95488ab0a6777674b950874f514d4a8000000000000d4e58dc191c118557239e693167a4d4a0000000000005a576082ae9c3f306067445d7d5c2a3d800000000000000020d96f74ec99d5b03784f1234b8ddc000000000001e296a5e7e363a222e353b32376b699480000000000000002cfcb505ebfef01eb26731eb16075c00000000000313f36343d1d345040878d67634f783a800000000000140f0e8b0c5525ce548f16474b505291a0000000000003d1d2328456a604e36454227383c6480800000000000111ef0d88d354688d09a8edea6484a0b2000000000000354c4842301c3d9ea0c7c4d24e4e3944800000000000000021c5868d3336d0a02454be4efcf1dc00000001d11484251d969010677c499e817c4f0ee6890000000040880e12c94230e8a1b7057b8d85c33190e6400000007f518683a130e4569ab24e6c8988e6ebeae390000000000034d2e89b2de249975389d21f15134b0960000000000003255775056b1b5775954325730257cbc800000000000220fcf10521494a531b0239713dd5356a0000000000009a2d355f33395c7c85993451394654758000000010e322f108d04f10beeac8e448b936871814240000000618ecfa3f180e4a6391db3a1156690b07869900000000f4532f17896562ca04bc533c8bd828b8b22640000000250a487c7fd369243a20908922d1e23878ae9000000000001b4b0acc0b0b8d4e8d0d9363c84b69126000000000000000075877b756a1ceb5ebe9b84b49e5970000000000027b618d0994dd0d8909c0b8f9189cadda000000000000000076710a5858d8bf34b74bd80919357000000000001ed353a223dbde1e84a0dff3d55ecb1760000000032d73558e8927550bc1b17c808c3728c5432900000000a6452a1446e44279e4b44d1c1546636e68ba4000000000003657333e313f64a1d7dff4434056997d8000000000000000223f7f41bd6a8fdf42a32182e7f2dc000000000001f3741293a5a366b92866da596a4616980000000000000001e5054d56345d415c486e786166c1c00000000000000070a1c345b72bb16eea49e4ec5ab7700000000000212d9c297d4a0e5f96ccd41a8a8ca69fa000000000000a726383d5437351b595c6040223d3945800000000000119091e0a262294b4f0f4b0fce89d54e6000000000000000088956b9c169c6e6d120d2832ab5f7000000000001ba09453d561d4b563bde4aa525ace53a000000000000000050ddc46469d3b878ee74532b55317000000000001494068b52090bd48d584e0ddae3d5e4e0000000000000000a0dd93e4f6283758da0317b11adc70000000000000001e4782fe149b0de559acb5ec09345c000000000004550343c614042444f306da75328383b8000000000001a9c0889909aa19996321552941dcb91e00000000000000006ead2238cd17236ed0e37750dda5700000000763e3212082462995626b71111846611d96e400000000000000052ddc4a24b5cd97af31dfdb3a63770000000000000001ecfa13d1a846d2e44c121c42950dc000000025168b81c140b4803c21920b1211c111025d90000000000024d71953971a185a5dd85b1989d814d9a000000003ba4e4908a89d18c8136a29043f1b928de51900000000000120e5050918fd212544cb232231f9f4aa000000000000898c421124294587353d35432943624b800000000388b83174f63b1a0ec6440118cc5e21118e6400000000000252f3a2971709297ac55533e4e5656578000000000000d1090d354570708894acc8f51a28fd7200000000228fcb257280ac62472b2096e8257cbafff39

private def blockOffsets : ℕ := 0x9040f8fa718ebae8e2e18db488d5998c8468c1278bcbe8b5328addf8a0f789629890f1888d5882bf87f22870d386bc785f9f8583684f0f8472284073839e78352482fcc82a39824f881c4e816008104280b98806d57fff87fb707f4577ede67e8417df4f7d6f67c8cd7bf2c7b9767b3617adee7a7ae7a19379af2791f37893c783d577e71778977733276cf67689a7618675caa7583b751e374d7a748927459873f9773a3f734d372faa72b727224d71c527165e711f770c85708056fe896fa916f3106ee8b6e8b16dfe66d7906d2ae6cda26c9166c3376be7d6b9aa6b0566a46669f01698d4694eb6863867d55676946722066bcb666bb662ee64f2963cee6334e625fc61e61616da60cd4603655f9445f1bb5e7105e14b5da9b5d5a55cf125c8115bffc5ba7c5b4cf5afe45ab2e5a26b59d06599a55958b589a5583e757f3a579d75748a570d356cda55c9455080545ea53f0a53ac05364252c1752654520b251c115129750a9b506295005f4fbd44f45b4ed9a4e4304dda44d8f64d1d64ccbd4c8ab4c2f24be374b6e44b0ad4abdb4a6c74a12049b38497654930f48f1248aa1485594809e47afb4759a4718546ce9468604623545e91459a14552e44c9b4465a440ce439a94344e42fca42ab7426f64213641bea417eb4131a40e64409704057a401643fb7b3f5143f1593ed723e9cc3e4b13de8a3d92f3d4e73d0943cbc73c6ce3c1fb3bd683b5a93b0943abf83a422396ff3908038bef38568381eb37a23376d53726836d443691835c3d352d934b943438e33c97330fe328983213631b1a314693103130a90304b72fb7e2f5502f13c2ec442e7ac2e2df2dca62d72e2d2172cda52c9a92c5622bf9d2bc042b78f2b10a2ad0d2a8772a2d429e3529695291de28d7a28968285a327b352732c26e89269db2638c2594925278249ee2452f23e8323a11233a322f2722ace2263e221fb21b712166c2116620c552075b203381ff241f9801f5451f0291ed361ea3b1e5f51e0ae1dc351d8841d4a01cf801c5bf1bba01b5341ab7b19f13198d3191ed1865517d9a175631707e16c32166901627615db8156fe1536814c481458913f9513b5d136cf1328312dac129631252511f8c119441156210bfd106630f8460f22c0ebe80e5490dfbf0d8560d09d0c9550c08b0bc4d0b8200b2980af2e0a86409d8a097720906608c33086100822807eaf077d00738106e7a069fe0627005f3f05a800569e0524404d97047e2044d303f3303b07036eb031a002b860224b01c6d017e90134600da20098700000

private def blockData : ℕ := 0x6a1f300006a1f8f980006ae8e000a5b0001a019745000118001a59b80029c001adfd000b6e1000a645012dfd0003ff1000bf380068012dfb0002004db7c000991404b7ec0008013fef00027001b71e002879801a001771a00087a04a00d000bb8b0004092002a1702d00d000bb890004b6255e00682380028aae08480d6b16e4abf003c5a0056d5000f168016b96c4abf003c5a0045a0156c4abc00d0450004000d0450004df00589a005326d55c119035ac5b92afc00f158015b54003c56005ae5b12afc00f158010000f158015b12af003410c0010003410c0010000f374004c80280f3740040003e258004956d55c12906d8a0d62de957e0078a400adea001e29003f8299fb5dd6e10e43400011904358b8255f801e27002b82800789c00be180008fa02f819181408fa02b87bb5dd6e10111a00008b820d62de957e00789400adea001e2500200008f60264005023d80b8f14d0000454106b1704abf003c46005705000f118017c300011e405f032302811e405f28f3539468f87e0002b319a80002b33a464f87e0002b3af819181408ee0264005023b80b58b725407e00aa2b680a002a8b5cb625407e00aa2a864014079a600222a067947813f0c000475010000475016b16e4a8c803fa05656d32005281596b96c4a8c803fa0564c8000a05640000f344004994eb8d3c19c7014002b8eea0001e1d002ca73ca4ceccce51a3e1f8000acc66a0000acce9193e1f8000aceb58b725407e00a909ae5b12a03f005484940001f0ec002ca13ca6dbf6a7602700008b0a2e7743ecbb6399ca347c3f0001598cd40001599d2327c3f000159d1ae5b12a03f00551540001f0dc003a84f2b33fda9d809c000238a2e7743cc7f639b6a800784c009693ca64d4cfc3000119c04000119c0400000f30c004c33caa44ace8128299001408ca02f8680f8600023180be064605023180be358e0a0013215b9ac4a83f004c84943e156f9b193e0c77d0009e3193e0b7358957fe009e3193e1e000278c64f835cb6255ff802788464f8780009f40ce3c8ad63828004d15b9ac4a83f004d100001345ae5b12a0fc01344000004f605d3f936327c18efa001398c9f05b9ac4abff004e6327c3c0004e6327c1ae5b12affc013903832f20274a2e8a1193e1e00027702b85229a00001330400004ec15b414004cc108c9f0f00013a818a2a4d4e980000aceada02800ab0b28000009cc0bca8a90274aeab680a002a882712827a9067555b4050015904070827a90a69000026c2f46d04b609ea4299820009908c5b209ea429f819181408960264005022580b5cb625407e00ace81900501e53800aa81951033833980000794a002314a881f5494f946002632a20410969d5b9ac4a83f004c84030ae8d49a6800002788464f8780009840bd71d204be064605022080990014088202c6c640140793a003a819eb8e90671b00007936002633d718612d3ab6828009f0f283215269b193e0b6fa8009d0c64f8780009d083027915c19695d56d014005515cc14004d84534a09e4570a6748c9f0fc0005653a464f82dbfa800acc64f82e9ea00264227ca08d646e01ceae60a002788c504e723700e75193e0ba7a8009a217ca0a4a46e01cc64f82e9ea002723a7614948dc004740c09eb8126835667404f5c09680000288b34b409eb833b6db6c66d06d0278a4453a019804f8d98cb6eac813e36653ac7050009f0adcd62541f8027c3ca0bf2c5358e0a0013a15b9ac4a83f004e8400004e85ae5b12a0fc013a107962b2002811f05ac5b92a03f005656d01400565ae5b12a03f005674202acb363a0835a2a8f1d89d0151e3514cede8db37154e98ea2a9d830540b622a8a73ab6828009f0f287cd16d02800a1089436d2a2e8050014c45f3e17833636da050014906703971ba064005022c2d8c404e2a242d8c31c29cdd0640050238b60409229a00001145b018aec92025915d9240ce8e80a0d62e0957e007d5802b828007d580268578da1a000088d8020d62de957e007d4802b7a8007d4802e0ae3d718a4680002232008358b8255f801f4e00ae0a001f4e00a702b84b90dceb0c0189b19d000053855e50000134a01638140028102b73589503f0050204214ac14c80280f15c004381563a33a0000a5080000524000029420000268c02c70280053c15b9ac4a81f8029e08000053c16b96c4a81f8029e08000014a404c80280f154004000028140341f633a0000a30b2800009a100b1c0a0014d056e6b12a07e00a683a2b5cb62540fc014d040bf151a5000050858e028005656e6b12a03f0056759405000a582b75189503f0052c1d4b992fcdd094000221e009cb25f8131a500005110b75189503f0051c1d32393ff02634a0000a4d2000110b00419405000a282b75189503f005141a02246e928000099700b1c0a00143056e6b12a07e00a18262b5cb62540fc014304720a2745510000298b1c05000acadcd625407e00aceb280a00141056ea312a07e00a082a973ace9b998000005116e72eb3a04e5014002942b75189503f00528641ace813a31c0a0014456e6b12a07e00a22a817084e9ac7028005256e6b12a07e00a480000525ae5b12a07e00a4829084e9ba1b66b16e4abf003e2c016381400298a2b7c2e812d1b66b16e4abf003e24016381400288969be17419db0e9bd13dd0a741cab68140052606615ae5b12afc00f85004844a8cd400015968a800005284945a8308b74000028c2b680a002b22ce6c44263350000565a00000508551431fa213b1b7404000a62d99a2736fd119b680a002b2000014474868d5109d9b035b1c0baa233b19d00005241a59174500000f0a4007a144f48b519a80002a8eaa000027a80ada02800ae3a8000029b0200000a2e023e9ea213280004728054d5ef511984580004f1014bc6bd44674000000a6820001ede008fa7aaf6676c0388be9eabda9d000004eb015b40a0028424a0737a884b4a97402800a623f159bd4467a22b37a894dd00a0029272c5663c33a008a0001ec6008e64dd896cc611ecc9bb33ac6606f467b5b332500008cf00b686044478274a8021e3b59a88000149033720e38275b025e1c704b6010b0af0e38675984a228d53656668000053100000a708bf46dbadb000007802002000014504438d5b09db6064becd5b19d662a4a2b336d66ce8040014911048cdb09d66080e6d84b6c00001ff70020000146110a356c2759b035b566dac1a43c56d84ef5808e07adb19db30575e1eb6ca74000013d816b16e4a81f8029c2b6814005385ae5b12a07e00a70f29a28cb8bac7014002b2b73589501f802b3ad62e89503f0052857402800a50b2971b82c289b680a002b3ad62e89503f0051857402800a30905ee0b0a675b6b96c4a80fc015455047024ee0b0aa76d860a5a900b0a73b60a14fd702c29ceb1744a81f80292ba0140052601dc1614cec674000144556500ccaea289467400014900000a4800005084c70280050840a32ba8a277531c0a0014c41830aea299631c05000acb4000005084160c2ba8aa703016241fa8aa7599b0a84c6a28966cd9b1df34c6a299d0000007f4400b28a556380a001595b9ac4a80fc0159d1719c4bb6d01400567481e704a4edbd02f022ce0959cca08a0a50969d8ce8000288aac70280053856e6b12a07e00a70f282e9f4ba8ce8000292000014963814002942b73589503f00528400002942d72d89503f005284294fa5dd638140028c2b73589503f00518595ae5b12a07e00a308a783f292d55b6d9405000a10add462540fc014214f163c1f959db6ca028005315ba8c4a81f80298a8248f07e5a75b6cc28a3c1f969db6204a51e01f2b9d06cd62dc957e0078380263141f9497acd62dc957e00782802668507e56766d87d35d891f969d8c9f0323c0a04f1d4a5b16327c0c8f02813f810000f01007e1610561fd29b193e0b6991ea50268ada0a0026896d0500136162dcd0f001361000013906327c16d323d4a04fa056d5000ffe015b414004fa056d0500137c05ea4def4128c9f0323c0a04e400004e4000013210000137058e0a0013218c9f0323c0a04f6040003fe80400004f60400004dd0199bfcbd04e8da8a5b54003fd8056d050013c813d54fd69a000004d10000133058e0a001344314953e865b000013104b6a8007f700ada0a00275029a367a9f433ad8d72d89507e009f0b6b96c4abf003fa8059a8be6b4d6cd400004e85adaa001fcc02d351f15e6865ad8d72d89507e009b0800005116d72d8957e007f100b23e3e2bcd14ec00000a480000990b6c81e9e21e681ceb635cb62541f80278b328f8af5f52969b000004d166308f10f5ea0e76000009cb5b54003f48059885d9e21e681cec64f8191e05026424a2da0a00266098b193e0d72d895191ffd026502d72d8957e007e700b5cb62541f8026502d72d89507e0098e02e492cda6c64f831c647d1409e2c7050009e2316e6878009882c7050009883193e0d62dc95191ffd026302d62dc957e007e500b58b72541f8026302d62dc9507e0098a02c6de2a327c0c8f028134400004d1356d050013e1000013e18c9f06b96c4a8c8ffe8130816b96c4abf003f1805ae5b12a0fc0130816b96c4a83f004c301453bcd8c9f06b96c4a8c8ffe81396b96c4a83f004e463828004e8400004e86327c0c8f02813f04000027e0800009820274be1e09d0d9ac5b92afc00fbe016b16e4a83f004f4131948a68556d0500132100001321124a935800005259ac5b92afc00fb6016b16e4a83f004e412c24a90275b0c00004d16364991e096c35b414004e58dbe4991e19d6c656d62dc957e007d500b329b29aab600000990b32571b6b6dd200002934080013c58688d70d84eb6000009a26da02a86c25b0cdae5b12a0fc0136817282a86c675b199b536d35b199ba6ad84b6deb32ad2e9ab633b6d999ab6cd5b19d0da8a231bfbd35a8d80000998213d37ec4b1c05000ac800009883a297d37ecced86331cbe8bbfda9d0c00004e8590addbf665ba929ac5b92a0fc013904d72d89507e009c8202115bb7ed4ef5989400022902447c4a5c5db1cecc6df1da57176c08e0c18538ae2ed8e76cdba020009cb66c15cdb8bb639d129b0fda9a9a00009e26d88eeaf7ad9a00009a26d8d8ea3b13b000009c834a47d476674db117bde9adb6db66d72d89507e009a2e4715b8a4bb6045b6db6cdac5b92a0fc013963d9c56e292ed831d00b6a8007a10097012239a99340a52daa001e7c0247c12239aa96380a0015900000a30e8457c244e151ceb615673657c24420aa811d8d66c257c24420aa8319d30000159d6c33457c245a98aa831db618d460fc245a98aa851d001a3e1167baa8e548f8459eeaa39d00d05f868000112c058e14002560adcd62543f004ac1b141900501f3f00259c680001124058e14002520adcd62543f004a4100002520b5cb62543f004a4106401407cf40085f8a68c7028005115b9ac4a81f80288aa0b646fcd6381400292b73589503f005240000292d72d89503f0052428c8df9baa8c959ac5b92afc00f0a016385000918292c6ad204a9329e00005246000014c59ac5b92afc00f060163850009082a2c6ad204e8d5631c28004b84a7c6ad20cb1b31653e35690a7653c0000a63a9b091aac8f0cada02800ace89ac6ab23c53b636194ea1aa1b8f039d019a5933d56478a5b6d3e9beb91e073a10a022251a000045e056d050013304c5016222d3455940bafe22212a4800005084b681400508428afe22213a3615f55b11196b0db5cb6255f801f480976faad8894e1b65797faec221ce8c15bab35b35b6dbaf7bd604edb0d8b7dab0d60ce980dbed4d3605faf7a9d30000159d54004be8ec4e1b6c3495b8476677ac6c5a97ff4ecced8c096b4fd3b53a0031ca34605d0f70e0934661750f70e196c6aba85d9750f70e29d8d88524b1dc1c0e77a0c452c91dc1c0e763d6653471dc1c0e76c0319550de0e7039d6b16e4a8fc0111815b4500111816b96c4a8fc01118118507591686be0d62dc95191ff408840be0b6991a9408840be0d72d895191ff408840be0646050221020a6fd644646ea63828004e856e6b12a0fc013a1a56b1714a8fc011f0571140047c12ea6fd64464d000009a28c9f0638c8fa2813618c9f05b9ac4a8c8ffe813618c9f0323c0a04d86327c1ae5b12a323ffa04d85f06b1724a8c8ffa047417c17232352811d0478726fd644a53931c14002642b73589507e0099080000990b5cb62541f802642d62e2951f802360ae228008d829ade4dfac894e98e0a0013c56e6b12a0fc013c756b96c4a83f004f16b1714a8fc011905711400464158d37eb225269193e0c7191f450268c64f82dcd6254647ff409a3193e064781409a3193e0d72d895191ffd0268be0d62e495191ff408b82f82e4646a5022e0a8c34feb110e5b6c9850009cadd362541f80272174e1869fd622023a1d2b1ac5b92a3f0044c11c1cb7eb2252686000026c2c6b16e4a8fc0111075810ebfac44394c856d014005675f06b96c4a8c8ffa04784d72d8951f8023c245043afeb11011db0005043afe1098818e8010875ffe5a2022dd020004e4468410ebffcb440c743619d7f6ba887269b333e0b9191a9408a2397b259a3c52d999f05c8c8d4a0465d25ec9668f14e807da8686c2da57bd1a1b3143ae53b1268544a1923ae53b32a498e05000a4800005311491d729d99d05448df2e53b52c0000292000009b085a1beb283639d0c7028005115438e51653b52d98ca0280052432b43145283639d6c6c068618252836396cd8138618252836047436152bb5bf664d0db12daed6fda96950c6534b345db1ce86535f5b45db02398029a28ad176c08eb1d4001e2d0022d00ab6255e006e190008001b864002b300a6401407acc00a21002afaa06831f4001e2b0028a029be5fba0d063e8003c520040002086009900281043005c16657a64340c8005025dc03dc0a7782ccaf548dd452860afc140003c4a00463cbc1c9474726b1c1400268863828004c1010000136131c140027e80b1d4001e23002c7190145027e808d4acbc1c947408a72000004c8400004fe04000027d808000788400990005027d80a66f32f07251d023a18e0a0013e81d4c7050009f202c75000787c00b1c64051409f202350e5e0e4a3a044d00000268800009ec0819c1cbc1c947418b1c140027902000027263828004f50163a8003c360058e32028a04f5014d12072f07251d063ba28b85660a32000a04f3011e5e0e6713a044d63828004ec10c7050009d4098e0a0013c404c719014502788090acbc1cce27418a7463b0a00159da531c14002730200002730214581a4565e0e6713a1475961118000558400002710206704acbc1cce27438e80c8000a05510000f40a00154031820de0a76db6cc000095f0084008c10d590073a6d800001e93002e6630412412d3b600000f48801653908520015cce8c7614002b3a63828004ce0400004ce04129ca186ac19da0cd5859410435614e1b42821ca4b00738328e0e001308166dc5043535600e611180005674c7050009f82000027e085286588c6670000272671b2871a74653a18e0a0013b058e0a00135c04c7190145026b80a4b14d2a63828004e4100001390452c1cb1549844c00029263828004dc1000013704000005186872c5d0000026a082567d59accd64dc1c002660aa1b167eb0273335a617eb06736db19b19bdb7eb06755256cc80140804802c719014502648080c80280f3a801404e46d64000a0524c800140a62d8000401c0163828004c7010000079cc0098fb39184e9b6c70500098a0200000f38801315e723096cc71901450261808614af3918ce9b0000800802c7050009820200000f36801312db23096cc8014087f0080045b64633a04531c140027d02c750007f1802c7190145027d0292996ad3494000009f0800009ec08c8002813d811996ad68000013a131c140027902c750007ef802c719014502790241433a84ca980001445a1a057e67519cd92a60000524703fbf99d4a74000009e263828004e6058ea000fd90058e32028a04e6049d99d425088c0002b3a066bb33a8cec061a1affb67529d085063828004da04c7190145026d028d4a6c22600014a1a50315f315a000027a0aa31c64014502aa8098e0280055501d6151f336760815b1baa809c719005140aa2026380a00154405639cb013ad8e0280054f016cc8014086300b1c640514098c08c800281318100002464021023e7902736c000013081320014091700831355e7906740cc9d9c59ad66d7ce2c09d8c9b838004f84663b792e8b06755256cc8014085900864001409c820c80280f22801409e46d64000a0524c800140a62d800042b8040000137040000790c0098aa788c275b600010aa01000004d4100001e41002627fe4612d99002810a601060c9ff918ceb6c00000f1e80140e6d9184b66400a042780400ce6d918ce8073c5340190002814c5a8433cd6806e19184f01386356d184f033a6d800001e31002e661a42525b00c370d212b3a0f0af829ae5b12a3207f4096e02365f5424d11458a000026d020c8f8cbea8ca9c2000002920800009ac09a4a5f197d529deaa0d959a897c16dfd439de838446000152166aa5b182dbfa808ef4a86c897410b6fea023b8446000159d000005041a31c64428a0504103696c2085b7f5031d99a6100026102cda325d15b2dbfa818faa5f1ef2dbfa818e865000013d0423ff997d5296c2230000acb00000a10800009960215a1a5ff8cfea1ce6d8d3a5f8db1e29db6c9840009b82d1b52ffeae329cdb01900501e130028091eff0b0c1ced28000013304c719014502618091d013c12d55b0253a5d013c33b61c19dd013c539b320050207c02c7190145027d021a640140782c00a46705d013c539b601383d00a40a73b00d297406b8ca74db0dff409e196c6aceffa04f14e000040a80432001409160200007804008c239e680e550e7794e2c42808583cd000013a184580004e84000026a0800009bc08000013f04f88a9d30000159dd4000009982128d2f13769820009882d68c1c404edb00c609b18199b6982000a940b6682000a9408000009b8202584f013b00cb6818274c61418ad58a6b6c0dc745566b619a3bc55604ed806f153830ceb60e894d366400a043b01638c80a2813904153200a03f9c01489f516b6320014093c08000014925df1104e8db017c2c144b600000794f00082ef858299d6d9406c8ca6800004c84055d7236b65200004f10ddd5c4613a3601b8fc612d809c0baf485fdb5031d6c0457a42cda8726b6d81a6a6e57a42cda818b6db1b6db6224dcaf48fadb5071d6503200140948208a47863ea8c9a6c9c00009908673c31f5465b367000027887647863ea94e800001e4dc0021314f187ea1cec1ce54c7d529d6cc801408320201c452431f54a4d0043c95230fd4045b0578792a461fa818e9b009e18f9e1549a6d80ec3cbc61f785045b400000f2520010d87978c3ef0a18e6c0d879987de1411d000003c9280062147b51a51400020480800003ed40128581f6a6800004cc184580004cc1000080e0200000fb300400004c6047dab55084580004c4165a56a113dee8000009f0c2230000a90c2230000ab0b5795c76274a811b6a7626730ea76663694f3b3308b00009e286819d89d19e0276267293043413b33a000085408052bde9a151293800084c0b3a57bd524c70280052400002989380008440d1d2bdee82a3a294ec4b0631d4001e26009de8a53b33a009416d5e1065a23000104815bc5b578429db603c569a908039d00001028101cd174d009c00040605badcc0a25a2700010081dddb9814ce819b126dcc0aa70792725a98029ce800010b040304aa340000848207283a25d342a4ac70280051112800083833b1ba129294f000029329e000053194d8ec5000a489c000414196e637425674ab60c2b96e84aca92d8ca15cb742567401380008709b324ba12b29c000428699925d0959d00940004184d7d0fca49a0128000810ddfd0fcacb41545cbbfa1f9698446000159421575c503e5730800084be1574cfc83e508e831f4001f9c03f3fbd0681d02bcfef435450a1570500003f1804663869dd991ac70a0012304638500092a0200004860463a8003f0804656c70d3bb52680001210400002410200004930100003ef805519db38c38d8e58e140025c231c280049101000025e08c750007dd00ca6c762800524811db38c38d811d63850009508c70a00123c04000096820876ce3225760453a600002b3aa98e14002468080001234046b0328ed9c644aec18edb518e94002442d9470e00122c0586828256ce3225761476db00004468046094507671912bb0a3b6c70a00124436ca1476ce33e8d761476007428a0b4d168c40c746228c750007cf008d6ccf68d0000097080001204040c18d91e1934600004a8463a8003e5804948f831b23c52d1800012e810ac0d2f846c8f039c000096c0819c1f846c8f00470497c2364586011d6d9cc200095c0b337fc236458c0e5b6c1b6dab37c23645cde031d31c28004a60661468b098d314c70a001288100002510200000958299adaa00001278104a3e22b6c70280052463850009340863814002988d1f137418c70280051138ea4d6d8c65f9c75204eb6a8c70a0012381077c45adb67420000a4b28e1c002450223cef844275b000004a840066c4425b60000465010110cd888ceb6000012f04331629ad8c70a0012d0433c62cd6d9b9840012b075b1ea631604edb318e523b62c19d18e140024e0b8a1a328d64a00001250472a46535b1c14002788c70a001230431c14002742a591b599cd00004d168d692c4613cd00004e5291c3118ce80c7050009e28291b4d6db1c1400268819900501e3a00c412148c25b606baa92148c674c32428004b16269122d359866e8b07a3318c4045b6d9b17c6583d198c62063ac68518ea000f1a011ae35800004960463a8003c5807452e69280000492043147cc568ad08000298d0400091c083421e66d08000288b104c39809db06d9ac1873013a6a0e4a935a9192a409db600002350218c916e833a06849d2c096db6c3363359274b067454000045e040e1116b6650800029219d5842213adb0055162212d80d8699545888ce92800004b84386534da68000278cc4000950b0dead0dadb668000268cc4000930b0f9d60609c605ec41ac0c33ac031961b4d1b16728304b331f39ca0c33ac1b66d9e51b4ac00001f9402c83fc7824d36f5000004d84c7530ff1e196d80000511000004c84f5774c3fc78a7661b727bafb8e3c53acc4d00004d107d30e56478a59b197698cac8f039d6d998fc1da88f0c9acc15471c32c4ce5b062d8db08fb38e1962672d851d6db064e386589989db0a2db05d38e196266276c38e850a1930d000011181638a0011181131b19600009f0f28c7140022102000078a02a29ce68a6c64c7650009d0b1c14002742000023e08c7500078602c705000998262219a6a32c000136100001361358e2800474100003c10100001310474c26809d9eb26e380046c154d61a987d1e19db18cbf482ffa3c53b198d1a91d9f478a76cc11a944ff478a74000044c1609446a4d346c71400222080001f50200002688e58e9025b6d220004785b339a1963a419d060c6ec45a683d41cbd8884a3230000567400000a22c7140022422965ec44676d8db0d259635c44a75b6362ecbebd4465b6c0ed7cbebd44a741289434b140000f18168ba251a62800004a4100003c2059f9a2d375000009382329c7c9104a840001447680800494106f4c7c910cec000b1c7c9114eb6048dd6c886581b5f1bad9114eb60023e4686196da004e3e468629db0c06f1d81b348fef8eb01e3a0331243e91fd0eb01226b64c1000922ccdc618921f48fe87580b166cd822f8618921f48fe87580d1d0330fd217876bec288d336110ec0fa47c6c3ac0489a6d800003c58059487607d23e361d602c59b626f41d81f48f8d87580b1d03ae0680dd8346828170d0000112c040b8d84a80004c41114190005026b02b0a79af9460d72d8957fe009f0c64f835cb6255ff8027c22327c1ae5b12a323ffa04d206327c1ae5b12affc0134813da2a1228000565f114000571dd613a00013a109464000502a42a3a7da6e909d00009b0b519000140ae27749b404e1b1ae93681984e80004f168c8000a0564ef8f6809d08c9f06b96c4abff004fc1000013f041900501f980a0338b38098c9f06b96c4abff004f41000013d04067167fc19d0464f835cb6254647ff409d83193e0d72d8957fe009d82c38a68f8940005316a190002814a1528ce1cd7d0a0002888699000140accfa7387026327c1ae5b12a323ffa04d4132000a04d410c929ce1c19d0025275ac825a0097ceb590ce36bd9356b229d54002513a11292a400005242f333a112b3a014b6d089596cc01f4cba850802b9d00013810fcacb660335efc6196157ca31d7c540004c411141a35669a8494000298be250001461d59400007f820020fc758128514000288be85000142106cfa6fc758330a28000525f428000a6230a9bf1d614e9803ebf1e7b865980b8bf1e7b8a74c0211f8d132196c025efc689914ec2540002642250047fd609359a13a00013c4036363feb0cb3427400026881b851b1ff58a76c61f8ad1be580e74db600003fa05bcc79975864d6db1b63d5e3ccbac52d9b663be571a65ac073aa568a1ad5f7a1a3e0d72d8957f8022c27c1ae5b12aff0046c13e0d72d895191ff408d823ce957624680000890800011904640050232096374abb32687c1ae5b12aff004713e0d72d8957f8022e09f06b96c4a8c8ffa045c12c31ba55da964000502b20001fce800e81c10dd2a6c73b6df06b96c4abfc0113040001130400000f681313821ba54a8508e87c1ae5b12aff0044413e0d72d895191ff4088823acaaec486800008f08c800a047850532abb32341f06b96c4abfc011a13e0d72d895191ff408d0a3e29955da93403200050298eacaf94cd4d8e5a1b6caf94cd4d811db60000029233200a03c204c25a95f299a9b063adb0000228800003fc1194af8a65114b6c00a95f299881ce800003f8900111422abb121a0c0db345576646b636d9a399859ffb68528709135b1b6f53750cc2cffdb42943858a888d0c5450cc2cffdb42943868ed80a8a19859ffb58152870f1d30d43d5167feda14a1c345b0c5e50f5459ffb6852870f1d037bf7d56a08a310d300adef7efaad4114e235b6075d95fffdb429408a589ad8293657fff6d0a50229a2db609c90d95fffdb429408a68e8072802bc0d639400206600adcd6254fc01033004cc0500003ce3001cb80559c1ac7280040c4015b9ac4a9f80206200800040c4016b96c4a9f8020620080001e708008000432a00470d18e140025580adcd62543f004ab01ac14b205050156d8d18e140025480adcd62543f004a901000025480b5cb62543f004a901000009570080001203005b361130000a63a800012aa016b16e4a81f8028680ada0500143405ae5b12a07e00a1a02682ad8957801ad740020006b5d00080007eca0023d4568358ba2540fc0142c057402800a160342000254c030a180005118495ea6eb1744a81f8028480ae805001424050a1800052653575013a38a0c828004094015ba0c4a9f80204a00af5fed4a6c0000ace80000514131c05000aa2b73589501f802a8aac8a800408c015ba2c4a9f80204600d2ad67d5f82686098e028005656e6b12a03f005675ae5b12a03f00565915000810802b7458953f004084012cefaafc3326c0756d01400571d4d72d89503f0050101000080f80229cb53f86741b0e72d4de78a76000014a16d8c632c49e781cef400001fa980084e5a98cd94eb16e4a80fc01595b405001596b96c4a80fc0159d645400202e00add16254fc010170064ee97fc338e02800551d5409cd1ebfe29d8d84e68fbac9839db6618e5000808802d47347dc6361ceca78000144552535cb62543f0048b01e551510ad72d8953f00403c01285610d8fe094a6b6e14005256d02800a4ada050014c4b7358950fc01224056d02800a50b16e683c00528400002860ada0500147815b9ac4a9f80201a00ada05001418141ba1b1fc33ab6814005112dcd62543f00487016d96d02800a34096d02800a040cdc915ae5b12a1f8024280b6c0cd926e8d72d8950fc0120c075a563814002988538ad1b00000a308b7358953f00401401496b4e6ec1424a70275b66d72d89503f0053135cb62540fc01418166a9a56f4c70a0012d816b96c4a81f802888c7280043f805ac5b92a07e00a28291d35bb600273e3413b29e00005286946b16e4a81f802820ada050014105ae5b12a07e00a08222819952a60000518756d0140055155ac5d12a07e00a70ae8050014e16acf3ccdb2a6000050856d014005675ac5d12a07e00a50ae8050014a12bd53c6613b00279e330994d8000159d01053c6613b6c98a00126815ba6c4a87e0093408ba2db0998ce833262800496056e9b12a1f8024b022f05336b364c50009240add362543f0049204a60a66dd5404a5b40a00294292eaaa4ca780001490000005312da0500146151755d005edd75b1b04e97b1a89d000bdebac012c29d3dd4ce9089800050411141ae5b12a7e0085f008e209e894a6c0000ace854428600014e132216209e99d6380a0015910a18000528506c2c413d5329b00002b3a04286000146140b0b104f54eaa350d88e5088821d1ce347285f4410e811cd1ca5371043a047034728444d4ce811d00c8a8004278043da4704f4cb22a00109a01696d523827aa6536000056742a02552e79b47408e0022a5b66e79b47418ec6c14aa5cf33857418e8b6850012240490506c0adfca3611600013a1a54c28000357a80043fca69509840009c40a640004ab0184d80004d861197fb549844c000292130800137814c80009520309b0000990d232ff6e80426c000278c272bf04bd600001358163940020ec0292529cafc33b0e94e55e78a75ca0c8280041b8057343256000013281253b8ad1800005316000013181110f73759b0a19cf013b0cc1b8477cf033a1b0d3a7b58db08d0ce1e09d198ad22928c453694600002620b000009b82482c4d6f550000124817a8d72d8953f0041280495a65058813b65b4280091c0b6c2da02800ae2a72d2be20ced8d8cb72822670676d9b60a5282546c676cd8cd9282ecd4ceb36146ee204b1ba040009cb0fd0c6ee20ce8d87867b4d6c65c8280094822202847825b19720a0024e0b2901423c13a018e500081100c7315a6aa1940bf9b91412a4800000a10ada05001421051f3722827400e3c33a314528446000159d0000041da0041c708e06281ce3319c70b234628023adb0382fce8c514b3d1b36aae3c1f9c0c5039cc6d9b4783ff9c18a008ec36380783fc8d18a008ec2380004941514038da5024400048a0612c0002460c3c114d0000136184580004d840910001218184b00009082ee609ad545b9ac4a9f8021b809c72f20809b7358953f004350129792cd4674b7358953f0043301297934cc66979bcee653a0212c000258f2704d340db20a0010b4056e8312a7e0085a0200004911d9530404b01b10ca9a25e53a360b7fca358d8324dfed35bd40594d7e09637a074ca6bf0ce3309a3c68b6633ac6d5072b78fe196c729b5cb62558fc014960e395bc7f14eb6318256f12d994b633133ab7896cca7402823c2091a31c140027c2b73589507e009f0f282fca047843268c7050009d0adcd62541f80274200002742d72d89507e009d083d32811e114b58b725407e00acada02800acb5cb625407e00ace80007d16002000105a80102922809c2039c7014002a8eaa02922809d62a0465245013b5d5418eb6326140026894a7af0a97553363a28004e5380001390d5c77ab6aa7416d05001310422800020ab00205a50824d054945cc14004f86640004ac12fba58b4a114a92000014c4b6814005312e60a002743320002520a8ee962d28453a0d9730500136139eab2a404072b73589503f00525ae5b12a07e00a48c71eab2a404008e83173050013c66400048c174cd6548080e5a31c99aca9010023b3186e393359427010063a030b4ab6a64d36351342d2ada996800005110050b4ab6aa7600285489dca8e746c022d2b7dd54b6631b9429c05aeaa047405b12af00352e8004000d4ba001164a369407150f9ecb4d0000136184580004d840000013504f9ecb508b000099098e028005656e6b12a03f005675ae5b12a03f005659050008140add06254fc010281455f4e64133c74322a00101815ba2c4a9f8020302733edef6433a2dd16254fc01008157c7cf7b229d87e3c633d9039d00e9ce6412686381400288adcd62540fc0144556414002160add06254fc010b04ba9ce6412c7028005256e6b12a07e00a480000525ae5b12a07e00a4b20a00109056e8312a7e008482a2a739904e8305f4f7bd90cb31474f7bd90ce8070673209346381400288adcd62540fc0144550be0ce6412c7028005256e6b12a07e00a480000525ae5b12a07e00a48a38339904e8a9996e8312a7e008509d6b0673219524ccb7458953f004184e61157d626f307010048e85599aaafac7cfcc1c040122844c000292ccd4455f58f9f98380802c7466355f58f9ff987010058b369a55f58f9ff987010068eada50010d5007540500003f62004ca014e0d6c147816b8150c050bb86800022c80800022340200008d5008000228200ada28008d50085c680000445804a145c28e0ab5cd00000889008000098c096d050013181000004ea0400004c5015da0000273025b405001570495c55b12af00351480040001f1880089b0b19180002b3a0b81400432401436fedd85b40500159d2a58fe09db6c1a58c66c6674c000056763230000571d594b68a00231c02728000430c01348709b6325b4c50015456d0140055166d2da02800ad09456b21309cd860d5bc8fa633b54b68a00230403a12800042f4011cc98984e72100045f80586ccd99f4c677a02dcd62547e00882028a4ccc984ec05b9ac4a8fc011f812342b3263319180002b3ba8000042d40113a7dddb0d541bcd49e89db00b33a59e99d14c24f44ed80894cccafa67400002338080c2aed29a2a1956c4abc00d40e00107695b050020028434100013e1a080005261075b5ba6c170280085280308ed6b67a0e65d11b413b30cba23ce633a6c0d72d8951f8022d8091cbde896c6460000ac8c09f7472f7a671839ae8e5ef54e8026129b1930000511546502f93616a3260000a48000052400000a1096d02800a10851c9b0b7466386990825a362a434c84338db674875a78453ad80e19e42096cc60000806c008b433c8433a016c4abc00d3ce0010b2534000022180ada05001421128c5acb5aa100022080ae8050014c552fea58c8275080011f815d00a002889c3c4b190cf3672c6433a6c00008830085b9ac4a8fc011d815aec7b2096cd031ec7b219db01d71ec7cb994ed42828d14340c68a3418a5b414004ca0450a00007bb600243f4d024d00b98280098c0cc40004c41d61d50fd3419681730500130819880009f0800005117f550fd34298ac0b3000004e846d68d47d34039d6a173050013d0782987e9a14b0347fd0663e9a01ce0f918331f4d0011d06000004d12dc4331f4d00e5980000272a388663e9a01ce80187ed70864d1b910002344023546ca1fb5c22969b91000233c0200000288aac9266eb4200471b61396fa53375a10063ad44a120008be02349218bad080116810e49218bad08031d833be94862eb42014740d12485a375a10062c6c1ac9242d1bad08051d350000082880249cddc5ea9358023824cdd88e8e5b00530499bb11d1ce98c33a4cc5bc474726b6c03624998b788e8116db014892662de23a0476e149056a055b4500112404b86814281c6800008b100ada0a00262088a000048604b345494b9828009f082fef154900000a62b6814005312e60a002742147de2e955b40a00288ae60a0026c2305de6b60116d16f013a6cd11000476051800045204da0779acd2e60a0026883da0de0276db3019a4306f033a5280000218200836534f50b8140040bc016d7046dac00002889a5c0a00205a00b7f821b09cd8000117810b635c951f8022f027f4579b19d608880022d024ad51b096665c0a00204e00b60ab546c6758cb81400409401714f4db4d6db316c6b92a3f0044e0565d3d6c25b66cc837dd3d6c674019328d09511000442042e1329a000009e2b6828009e28880023e089944dad004b284c276305c9412322094eb2da28008c82c1225c4da6b000022e098204b8984b6c8880022a0b1d20971319d0023450d0235134091a00950a2ba6a268526b0cc33f38bd6c5a01cb0ccd3748e2f5b168008d4a732f5b168018e80a5eac31680726b3603e9c5eac3168008b63303c71c5eac3168018e9105b41453b45a1a00002278082428e0aba768b468000089a020428000048e04000090a02a768b4d2a000048a04255156c4abc00d2aa00100007aba002228ea20960a0040050c1a100012181a0800052630a8a3a88675b0000118c0596a3dd4432db36c000087100a83a8f7510ceb6da94a00010de01448a3bea632deb000005110000028c200010da0117451df5329c07ad2eef530e75b60d72d8951f8022c8088a3aebe994b6c500011d810a5d2877bf9873b017526ddefe6023a6ac00004318048a3a9bd3294d8000159d28400014441a3dd147537aa728400014906e6bbb8f4ceb66000008368020d527a25b318c469aa4f4ceb600e929a6db132000248b4ff7a5adb6000048205b300004194010f7b5209d3026128d74a28a00007a6e00200010610046129ac7340001361d432f7bc2d639a00009908000051168d85768413b66cc35d4fed086759cd00004d10a9f68412c61078a7da10ceb1999ab5c2d358ccdd8dac2096970280084100b639636b08676d999cb18ba6114e81868f51b4d031c64f63096819593d8c6732e29fd8ca74c16c4abc00d2260010b251a600004460589f399049ad9b6211d3e7321966c066b7ba7ce6453a0c503bca1ac0231b7de091ac000046412500004784838cdbef149ad89808009e20bf918cd79e0396cd4c04004d1079b2319af3c008ec6cd98fa60dc6335e78031d6c02319af4cd8726b66198b8428bdd0cdb0516d836aadc2145ee866d838eb01a5d07b4c6435b0c389bba1da61c8d6c61a6ee87698726b31b078626ee8769808b31b1d30c4ddd0ed3011d35052e05001022011f61a000023980970280080f00920ad8d0a296d0500137811857850000f3cc004000203a008cd0a8945cc14004da0662000266097ee8aa48000029896d02800a625cc14004d606620002620a8f745d054b6814005112e60a00269033100013e172f74d6cd8ed5dd013a350b9828009940cc40004d85c9dd35445b68c3cc537404ec18314ed5e19d6c000095c0830069ba025b0635434dd033b19600009909280164a6919e00009e201185acb519e00009a206b7a58c8276305fec12c5c094e8048b65a6860bac8532096629590a6413b19600009e3a800012281000b29a46780002688036b216d46780002720293c00024103bd641613a0211c00025e0c2616d3401f19261612c331273b24c2c67432943a053126a64d1a800004d8416c14c49aa9600000990b442d866242a39c022e16c214532235428eb6c0b6199598a8e5b6c0dc76c332b315023a1808298b7baa934d80001261d4036198b3aa8e58c1b408000a226b9d8662ceaa0470a3cec3316755063a6c036199d6baa81163001db0cceb5d5418e8030a35c680000048205455cd02da050014a125a50791529b00002b3a2da02800aa2a884f937632693c04e026b0d04e802da16d6179fb41208ceb6302c833aeb633417430d44ec303a28f7533ba9b0ce8a6a700002688d84daa74d4e00004e46d8a5aa74dd36c8c4e9a686660af174096c330e87af17419d053e28d0d867c5341b09b4cf9adb14bda826a66c73a170280086826241b5376a43407e241b5376a4698a065890b5336393551294a9ca40004c4127865890b533604529e000052529e0000531253c0000a30a6200027c249ce196242d4cd831d01860a4485a99b062f1c3052242d4cd851d04a7800014440f0c52890b53360c529e00005242986294485a99b063a030cde9216a66c18bb1c337a485a99b0a3a00a51490b5336044d0c177e51490b53360c5b116f945242d4cd851d14146b96c4a9f8020a80aa0a000078ce0027068108000806026d8681080008020310bb1a528000043e06c56da629a000009b0b5cb62541f8026c2000010e8100001390550d335b35cb62541f802643aa871cb0a6027000009e2d72d89501f802b21172c2e9a8cecd72d89507e009a3a14b0be6633b014b0823b994e80e5b8f7b4d36c250b70c6bc12db00000298e838618d786763450c31bbcca76d8c00410c0599839d630cc31b9d465b605d86373a94e8d72d89507e009f0f284f365a6aa06cd6c4a83f004e866080027424a8e8615cc865498c9800029206cd6c4a83f004d866080026c2000014c54d0c2b990ce81b30b0c2b9914b41c5082b9103823a018d4e15cc8a58047da6a7c9914eb6050864d90c9adb30657610c9b2296d9b0a57610c9b229d0000010104759fd68d0000010e157f3f4126815250e71bf9fa19606b96c4a81f80298b5cb62540fc01490d48637f3f453a0616e37f31da94b00861bf31ca839d06146fe64b3296060b410df9924c1ce8000078460026828c25068083ab082434c0db78eac2191a6c165bc7561149a55b1b4e8c53c7a8407294f0000292d8da58e18a78f508011d360a30c278f5080116c64d386184f1ea10063a00faa0d061403f2f4486c8a00004420434d23f2f4c8d000024e0845000047c1065a47e5ea935bd59400004f843c0c5247c8e8e5b00000a2200001421d000013a100618a48f91d023b00751862923a5e3a0c75b000004c8408e3069065b360711c71834853ad80000268811cae960cb6d9999c471cae9614eb6c0732ae44126998db6b9655c8865b6c0e64f4ab910ce804d8d346b6c1e256cd024d6db010cad9a0cb6366712c32b66853a728cf2869a220008d08deecf68d368880022c239dd1e0935b6a800022421e239dd1e196d8000014901e9d8e77478a75b6c0473c3d9e296d801e8c705b3c0e74c00cf686b6038c813c1235b007b2b204f0c9a6c0c4b2b204f14b6d804c129590278a758e500082602b7358953f00413014c1472055e4c1552b20d63940020880adcd6254fc010440400020880b5cb6254fc0104404000083700eb944c350ae43400020d402d62dc950fc0129056d0a002520b5cb62543f004a419143fb944c350a111a0358b92543f0049c15c82800938328000833009bc7f728986a1462680d62e4950fc012505720a0024a0ca00020c4027ca3fb944c350a514e980000ace86b16e4a80fc015215b4050015216b96c4a80fc015212500003d0c0102b28fee5130d429c71c05000acadcd625407e00ace85f51c20bce500c2a052476d06b9384179ca018540a58ec6c3727f105e7280615029a38e02800551d540a49c71801d81194938ed0a83b0633a600002b3a16e6b12a7e008740aa3894938e50743b0636e6b12a7e0086c0b09511ca0e876046524e3b42fd0ec28e8038d84580004cc13156e6b12a7e008540d8a18b361160001310400004c415b9ac4a9f802130200002720b1c1400272085b46380a00152112802e171c05000ace895df9bbd0000099820c7014002a8c0962ff0276012c5a36833a00508b77a020c71ea213b00c10a7a88ceadcd6254fc0101812563828004c8442c53405ba2c4a9f80201024a0b15a05ba2c4a9f8021e0909859bb2dd06254fc010d0464891604ec22c00026a0a8ab7358953f0042c10a894d109b00009983ab2cd6e6b12afe00848233512a136000131040000288e8000050866b7358957f0041c1351516e02cdd1104e80a8545ac086be37a88675b84d80004c855317516b1b6937438005268b74d8957f00428466e571104eb6c08ab88825b6065157110ce86b7418953f0043182dcd6255fc010c4dcd169ac0318b2b94432c60a3165728867438281c1a10400080a02840004250136c3420800100c050800084602d8d16d050013381385173550ca22800021f0362ae6a4800000a108000053856d02800a10800021d0200001490689e809cc546460000ace9b125e66ed803c9495204e86a08b2895b6000014e13408ea2dc303855d89d0b681400531d473cadae80500144749e929edc5fa1e09d060819ad6cdb0c43009a09d05b40a002889538656c0ba014005244f55436eb6305d130dad8da2aa090c13b661abe121867412f28a2b9e929ac35cb62541f802742d72d89507e009e235cb62541f802660b6063948258d0000134400004d84000013104e30c7290ced80118638ba229d0266d5a6b0c6b96c4a83f004d856831ccf51961b1ae5b12a0fc01321a20c733d4674313566d35861ae5b12a0fc013456831cd73196198d72d89507e009cd10639ae633a01063d5fe9293580237a31f5f920e5b0052f463ebf241ce82c528340914a1a6c21439c2824688a6c2c61ce14326816d02800a62d408e30e70a296c345d00a00288979e30c338281cec05d00a00292cd78c30ce0a008eb60a80618670936396db0a0100052435c8c30ce126c08eb6c006186711bb6045b66cc83b18619c46ed831d06604f385049acc5465d3679c28659800001492da05001493529b3ce1433a6cd84d3679c28a5983419ad38e0a073a051385a0d638a0011d815b9ac4a8fc011d81d850ba270b4358e2800472056e6b12a3f004720400011c816b96c4a8fc011c81144e168d0d62dc9507e009a82b6828009a82d72d89507e009a82a280001e3c0227130824d06381400288adcd62540fc0144556b1734a83f004cc15cc14004cc12f1f3898432c7028005256e6b12a07e00a480000525ae5b12a07e00a4b58b9a541f802620ae60a002620a98f9c4c219d00d5ae5b12a0fc013e1259f3898452b680a002b3ad62e69507e009d0ae60a002742a52de709080e76035cb62540fc01490282979c24200475b638a00115812a1696f384b49872db1c50008a40800002925b40a00292512de7096930e75b6096f384bfa9808b1125bce12fea6063a0c70500099824a6286680c98500098833040013c435da2b26140027c3304001344dad769beea4c6027400b329ad566644a0011904927a66d719300005259992280045c122edf4cc274cc102ed984b6318ad05db319d004a0d94d6c06ca636d6d86b4e6986c279d64ed8ceb6070248b4d6d81a5504a212deb60929d504a233b6e300008cc5ae5b12abf004642ce0931fed4e9b060a641af7a1a690ac00008820281c669d991a000024702b6828009b82e290fa319a1b1c9aab64a6000026a094ad3b1f46334360456d02800a4b6b68140053135b414004cc116d02800a30ad0db1f46334360c75b66b68280098822da050014215a0e47d18cd0d8316cd800009f08270723e8c6686c28eb6cd85ad8fa3182b0d8316ce8d72d8954fc012b0400004d844ed8fa3182b0d851d03541b1f463240396c6b6828009e200001492606d8fa31920023adb181b1f4635498045b6c00ed8fa31aa4c063a36518fa319a3fb0226b600002642a8230fa319a3fb062db6600001490c5b9f31b19d6d8d91276c5db196cc00001f7022b9db176ca75b000001f5020eacd849a0c0dd31d59b196c14698eacd8ceb6c3e4f28da56d88153da6b6b681400531d4718a1e096de8ba0140051132c718a1e19db0a0c318a1e29d0300000f281119adcf0cb60cd930f8cd6e78a75b672be3c126b55b6738657c7865b94e1163bd400292db32530caf8f14e8384385f1e296c61569843043c53a122943694122946a500004985991a3515a6aa9400012216659cd0504a9200004b16c1a4b39a0a19d00001245b09282682865830f23941341453a6cb5c568d6c6cd614126b06605acd61432d9b3108fb59ac28a75ac5b92afc00f188015b54003c62005ae5b12afc00f18801188055b12af00368300100036830014580547d2e81a0d62de957e0078bc00adea001e2f0028ce8fca48341ac5bd2afc00f168015bd4003c5a006b405d2ba3f2b21a358b72543f004988056d0a0024c402d72d8950fc012620162050000f42801090146346146b16e4a83f004d1015b414004d1016b96c4a83f004d101441419a0c7028005115b9ac4a81f80288aad62e69507e0099e02b98280099e02be2f19ac7028005256e6b12a07e00a480000525ae5b12a07e00a4b58b9a541f8026680ae60a0026680d1c5e337416d02800a08222b58b9a541f8026580ae60a0026580fc62b4355b4050015616535cb62541f802648097f8cdb680a002b3aba0140052858dc630136d02800a30b66b680a002b88489a0df1819d2e8050014211b7e987826e8050014c58dc530f0ced86a2ff1c36133f8df8274ab604a8c138cd42260001496c21130000a6285bc98c04e9b066d24f4c04b6c098927a6067402131bf04b606dbc98c7af29d0d62dc9507e009d0ada0a002742d72d89507e009d0d2b58b92543f00486805720a002434039f8a686381400288adcd62540fc0144556b1734a83f004d857305001361178bbff0258e05000a4adcd62540fc014900000a4b5cb62540fc01496b1734a83f004c857305001321298bbff0275ae5b12a0fc013c400bb7e6ada02800aceb58b9a541f80268ae60a00268959eff02758b72541f80272d80d4c9b6fe0ce863828004cc125314025f9a681930a00131066080027892a0c64fe0cb40c9850009f0cc10004d12e60c64fe14e0218e58464bcf0011d00492ccc24d6ca8320329259994b600000a4b1c0a001490a406524b3329d363338042525613072d999a8027256176c73a4a002631fecc9ad80d929318ff6a5ad8358b72541f802742d33149183fb1cec0cdf2a460fec08eb607009318ff6a4d6d81a4a0a460fec72db68038a0a460fec08edb3111c5052d157f60c769458a3828c59a000026c2000004e4163828004e4100001314045c456380a001590000130c07425e26ef5b055152aa1b09d9b024aeee3633b00a5c519b19d1cac7050009f08534535b13080013a1d44b239a6b5b130800136100000a2236319a027601f67263340ce80c3b668096380a00159d188ed9a06736c00002722d8d72541f80272c388ede23653a0d0aa28a253594000009ac084da8b5b30200131066080026902559696c44133020013e16c8c56c4433a9810009d0da49444433b6048462928888a75b6665514ff64412db33422600014941deff64433a6cc27cd5a8865b6614af7cd5a88a749448a16a6da69b6000027880e8f9ab612d9a1d6f7cd5b19b78eb9ab653a6c328edab6126aad8043db56c65b60000149054c3db56ca75b6cd913e0f6d5b296db6d9b32e6f83d9114e9b03b6a4a2326b6c14bdb5251296d831f68ad8a9310e7418e0a0013e1e51665341564c28004e8494caf4cdaa4b1c0a0014964c28004d840000298a95e99b741930a001321283e9984b010d78309b6653a029399984b021b125736cca75b601d00b369a054028073096d404000a486d64500e633a3602b19073196d8263b58c83994e80b6a8007bd8025b0bd74680b052daa001ef2009a7e82ea64d844c00028c2ca638140029208000099203229e14c69fa0baa942230000acec2860001421559405000a383a8670869f405a8e61430000a63ac7014002b2ca0280051411d210d3e80b5023b00000143043128434fa02d408f1f469f405a811d6ca9f284ae234e25816a396cc702800524d8e05000a508c702800531621a0e6eb6186a021cd6c60000142109e023813ad86c702800531187a916b40489a9109d86c2753a9119d21130000a1092a941365690a180005312b404000a30896f236dca02000508463790d84c286000149181dc3613ad800da6dad8073fdeded8ceca7800014c750328199b6b6254c0000a2269d79336c276147e4cdb19d6db60997b36c25b6d8ca4bd9b613b0898000511544ac7028005084a289cf6a94e11f0000a4ca780001494a7800014c65363b1400298a53c0000a18225529ef759b311b5def580000292c70280052421e5c7627756c94f000029421969bdea88b6d4a780001461153263b13496c099be98ecceb666262b4c7625b06966b4c76676665056583bb33a02497bd6da0c8d891d89d825b6923b33a006acca680293e9984b6682b4a53590e9e15cd2923643a78508e80855eb90e9e1423b040957ae43a78518ec238000488494e2a429382b0636115b72800962b6850012c4b68500125058b73478009282000048e04b685001294050a48a6c2380004910000248800009182000048a058e14002460800004a30109e49a8456dca00252b685001292da1400484162dcd1e00242080001218116d0a0025080ccc9926e9b0851141c51a0000254200004bc163850009508228734dd4d800012d0417c50e04b6d35cb62543f004ac16c70a0012211ae5b12a1f8024c80cc52f8a1c19d8dae5b12a1f802520b1254c60470675b66b96c4a87e009382d8d72d8950fc012540601f8631c196d9b5cb62543f0049416358b72543f0049301819df8631c29d6cd72d8950fc0123046b96c4a87e0092202d334a35b328000121045b4280091e0325f66b4d55b35cb62543f004b8400004c846b96c4a87e0091a0265f46825480000a4ca980001496c0000278800012a116d0a0024580cc92f468275b000009a2000049841063f46865b69ca10004e46b92831fa3453ad9ae5b12a1f802588d62dc950fc01214057a5f50934db364b62543f004910d93fa5f5196d9b35b92a1f80252176d9fd2fa94ec2380004a8694b68500122812851ae5b12a1f8025f02e2cca361163b5000930b1c28004984c5b9a3c00486058e140024302358b72543f004ba058cb99b4d8470000910800012212ab685001208100002410235cb62543f004b604ceb9984a1163b5000962c70a0012c4c5b9a3c004bc100000a4b1c28004bc11ac5b92a1f8025902a19d73319d2116b96c4ab7e00922d72d8950fc01244c70a0012d0400009682000012b8113f66f319422b7358956fc01295b9ac4a87e009498b73478009582b6850012b045b42800954087e7ecde653a7cac45d566d1a00002542b685001270400009382114ab3093753000024c2c27c51204b6da6000048c10000093408a5f144833b66052f8a0470a75b6cd80000492043f0c64832db66c5b4280091c088df8632429d0d9461ccf68d0d6d0a00244231ff27824d1b638b9ffe4f0cb7ad817cfff278a76c3dbc76fa5c8e070c75b728d62dc950fc012b0588d946ead8000095082cc6da69b9c00009a33100024c21f61cc6c25b738000139931736b0e002b88b8c398d8ceb60000258810711b0935b008c1c46c65b7210002521ce19711b19d6c06a6da35b0396ad849a6daa154fcb56c65b729b16e6e3c0052429db3f2d5b29d36c5383bb56ca5b6069a3837156c39d0a2b428c4dfde8d0000048c1638500091820000496044c9bf624d0c7028005084000092409288d937eccb40ca02800531a0400123812b2d0c6c9bf6a7280a001444cf086c85db1ce5014002939371b2176c73aab60000244216c6b92a1f802443231b22eff6a54994f0000292d8000096216c6b92a1f80258d0c6c8bbfda9d6c00004910211b217fec72db698800129984001291250550d8ce80a89468128a253409810009e33080024a08d4da8b53020013466100048c16dd5b1104ca2a4d76120739d360943536d35b609474d5b096b6019ba6ad8cec166ffad5b29d006a4a2126b01071bdd4944a5b0108d0c7552621ce80599468250c8cca68000013c58e0a0013c448e66d6cd4c20004d114928e33099293e998ce810d99b4d60212b6ccc25b01495b66613ac7140023702b7358951f802370370a17a72a9490d638a0011a815b9ac4a8fc011a81000046a05ae5b12a3f0046a04604b4e552d2375e563828004d415b9ac4a83f004d41515912800466056e8b12a3f00466045e2ec2b0e2a14226800009a319600009d0c64c7650009983192dcd62559f802660c6580002660c64d72d89567e009982c9140023102b7498951f80231021b945d8561c5428c5390000136163828004c415b9ac4a83f004c41000013105ae5b12a0fc01310591280045e056e8b12a3f0045e049b342ec2b0e2a1463ac7050009f0adcd62541f8027c3cad72d89507e009f0b2250008b40add162547e008b409825d8561c5428c4d8c98eca0013a18c96e6b12acfc013a18cb00004e86326b96c4ab3f004e85922800456056e9312a3f0045604c304bb0ac38a8528b6db26140026c2b74d89507e009b0e87c70c12ec2b0e2a14e3b6c6704215b0d8380a0524763263b28004f18c96e6b12acfc013c632c00013c6326b96c4ab3f004f1648a00112815ba4c4a8fc0112810f976d0e2a15c9b1931d9400268c64b73589567e009a319600009a31935cb62559f80268b24500088c0add262547e0088c08e7176d0e2a1422c7050009cadcd62541f802720000272d72d89507e009c8628e1f42f0073a22b8a32450008f82b7498951f8023e08ee1ba3d20c9a000027c2000026a0928c9140023a0add262547e008e823ce1ba3d214a7431800046c15b40500159d644a0011b056e8b12a3f0046c118a387d3a401ce928e1f4e1380047666c2d1470fa708400a31d000013c63263b28004e85b644a00115059a7847a41973931d9400268b6deb1da39e11e90a731c50008882cc51a7308e90073adb35cb6255f801ec808c10dd1e90a4d7380004685b609d908fa7480397380004585b6c29b211f4e90073b263aa00112107041747a42935263aa0011c58e280047136c0e9c10f4e90072d00004516d9ae5b12afc00f3c043e9c10f4e90008edb17abd843d3a40063a6cd62dc957e007960232891434e2159ac5b92afc00f2404a8c49a34000049e056d050013f07c51a31269a0b68140050844a5290519204a32300005674545d00a0029897d9051920ce6dd5641464853b05d00a00292e6b20a32429d366c2a014669d996d8d8c4e4c14669da9d6d565e55cc14004c410ba0a38c4acb6000014900000a10ada0500142100000a50ae60a0027c229414718959d6f55b40a00298ae60a00274283828e312d2db6e804001447478b1c20c300573abd0830c015ceb66b6828009e2c104147189696d9b00001344302821061802b9a4e40009182d8a1b7484acb5b660b6cc6da6b1ea48731b096c0000288e82ae1cc6c676c6c3dae16c5db29d6ce6d72d8954fc012210508eacd8cb6d81a65847566ca7637ac720a08e2c5415cecc050497562a0a11d6d83ecf28da56d850a9ed35b5b40a00298ea48c50f04b6f45d00a002888cd1c62878676c3030c62878a75b66c0ce335b9e196d9b0376335b9e29d6da4af8f049ad56d8e90caf8f0cb729c22c77a800525b632d30caf8f14e8484385f1e296c60ad4c21821e29d05f540d00450637a641a985032157328463a0443400008c40b1c50008c408207a55cca118e8511a2942c564083d2ae6508c74389a000004d84c7050009b080000139062820e96cca2606809146460000ace800009b822a0000f3c04145041d2d9944c0d0163220004520468a2820a9d6cca260680d1cd308001344da55141074b6651d0a680d1cc550c21074b6651d0a680f1d01cb041d09d9944c0d01226aa04a0e18d35480000a49401000a620dc3831a04e8058431a04b6c0d8ef8436664a74d81b106f4f04b360000272300007ec080a0de9e19d0c7050009b09943b3dda685464c28004c8432d9eed524c702800524c9850009e2296cf76eb60000268b03442cb704b6664c28004e4586165b8675b0388e477049ac2a0057c723b8a5b600008e20000149069e97e723701ceb6cc12fce44e781cb6db04c08bf39139e008e81379434028ac9bca3429400001230663ded346d581ac7bdac000014458d41a35e09db6361343462d18ceb6000024c2008cea2096f8cea219d6302499bc12699b306c76c93378a586c0d0e3ed265e039d661c43ef68d61a86a87bc12698d30200134432aa1ef04b1b4c08004e452aa1ef04eb3616c3223de19359b31d9a52d5d6c050261162db04a59a52d5d6c0502611a3ac750007d603e2d60ae602aa40299e06b5cb6255f801fa0adaa001f48080007d202d72d8957e007b8802d72d8957e007a9c00b5cb6254647f407b8802f9a4a0d62dcdf000f9c056d5000f9c040003ec15b54003dbc015b54003d4a0056d3214a03dbc01829fd2d0d2562dcdf000f9405ae5b12afc00f9058ea000f9405ac5b92afc00f6d005ac5b92afc00f518016b16e4a8c8fe80f6d005ed0bf48246ca2b6d50012c6128b16e6ff0012c58ea000f8c040003dc10000f8c040003dac010000f508013200a03dac0138e17e90c9b39458b737f80092326395000922f9458b737f800922d72d8957e007a82b6a8007c2020001f080b5cb6255f801ed200b5cb6255f801e9f002d72d895191fd01ed2009bb1c2fd229524c76a00129940001298498ed400252c5b9be001ef80adaa001ef8080007982b6a8007b3802b6a8007a7400ada6429407b3803139dd14fd229d31d4001ee80800078820001ee8080007b28020001e9b0026401407b280260c2fd2191a35cb6255f801fc2b6a8007b6020001ed80b5cb6255f801ec600b5cb6255f801e99002d72d895191fd01ec6009b60c2fd229361390000a22ab16e6f8007b202b6a8007b2020001f42b6a8007b08025b4c85280f61004cad842fa4072f9ca0d72d8956ff00526537c1ae5b12adfe00a4b16e6f8007ae02d72d8957e007b0b1d4001eb80b58b7255f801ebe009ac5b92a323fa03d7c01338ad842fa4008e8c5b9be001ea80b5cb6255f801e42c750007aa02d62dc957e007ae8026b16e4a8c8fe80f5d004cad87e1fa4008bd220056c4abc00df080100037c2004c8000a05674522b61f87e90063a122b61f87f105ca3b6db002456c3f0fc606dce3ab6a80079a02682b5cb6255f801eaa00b5cb6255f801e8b002d72d895191fd01eaa00ba33281ac5b9be001e580b1d4001e580b58b7255f801ea600b58b7255f801e89002d62dc95191fd01ea600b33766d06dc2adaa001e480800079202d72d8957e007a8802d72d8957e007a1c00b5cb6254647f407a880290ef98486b16e6f80078e0200008d40b1d4001e380b58b7255f801e9e00b58b7255f801e85002d62dc95191fd01e9e00ab70ef98c8d06b16e4abf003d06004d72d8957e007a0c0096c4abc00de980100037a6004c8002813e1e5195b877cca4d006b1734abf003d02005735000f4080154d152b615d3072d62e6957e0079fc00ae6a001e7f0020000149320005029348a95b0ae9839d006b1734abf003d1c015cd4003d1c0180d4ad8574c022848a0001597ca30638fa00159d6b16e4a8c8fe80f450056d3214a03d14016b96c4a8c8fe80f45004c80280f45004000009e2f0d8352b615d3018e8019000502688760d4adbe374c0a3ac5b92a323fa03d04015b4c85280f41005ae5b12a323fa03d04013200a03d04010000027301b06abcec2ba6051d000c5056c2bb62ee4d8494000288be51831cfa00144556b16e4abf003cf4015b54003cf4016b96c4abf003cf4010000f3d004000013105e2656c2bb62e11424a0001497ca30639f40029200001498c9f0639f400292d62dc957e0079d802b6a80079d802d72d8957e0079d8020001e76008000027c340995b0aed8b8475f128000a1092b58b7255f801e72009ae5b12afc00f39004000013a1132b6baddb1718b5aad8ea000f7810000f781029e670419b680a002b26052cbf38214ecc60f29e611410a74d8c750007a4080007a4081cceec6196c62dcdf000f3815b54003ce040bf99dd8c53b183e4c77d0009e2f8a80009e3193e0c77d0009e3ab1d4001e5020001e5020e345d36307c98b737fc004d17c56d55001346327c18b737fc004d15b414004d162dcdf000f1815b54003c60410d18144a307cd8efa001397cd40004e593a000f08111690d1814ceb5316e6f8007f820ff1828934268000268b1736f8007e82228efe305329a00009cb1736f8007d82ca51dfc60a6743183fc60a64d045b05b92abf004513248d03fc60aa516c96e4aafc0119320c6681f86029ce8c7500079820001e60800078d8023200a03c6c0165cdf43462dcdf000f1056d5000f1056d5000f19004b6990a501e3200b5cb9b923416f5000fe1d4660cab9737a4d062dd0f000fa17c18e3a001344f831c641d1409a338504ab970bb96468003d860f945ae5b12affc013983e516b96c4a8c8ffe81393a9c504ab970b847416f5000f21309432770bb934ccc3428250c9dc2e116e4c00b4a4504a193b85c63998a428250c9bc0e77f055b54003c24015b54003c7e0056d3214a03c2401755e36e481a0001fe8080007838023200a03c1c0160eebc6de906ae0a0001fd80adaa001e0a00adaa001e3b002b6990a501e0a00c2e4375c62e110d4858850000455016b96c4abf003f9016b16e4abf003c0c016b16e4abf003c72005ac5b92a323fa03c0c017ce9721bae317188d000024702000049e05f1a0002470200008a602d72d8957e007ee02d62dc957e00780802d62dc957e0078dc00b58b7254647f407808029d2e4375c62e313671935cb6255ff0049a06966f935cb6255ff0049a05ae5b12afc00fd405ae5b12afc00ffe0135cb6254647f407ff0099ce9721bae31728b58b7255f801e33002b6a80078cc00819000140ace88473a5c86eb8c5ce3a0239d2e4375f60a3a00001238100000a6304000fbc055248239d2e4375ea14719140a74941cb6255ff004b41627710144ee820001496d16c4abf003eb010fa99d8289d0358b7255f801e29002b6a80078a4008190002814c75344df5ac5d12afc00f138015d14003c4e0074d3788db93ac5d12afc00fde015d14003f780641bc46dd9d0d462456a31309376cc6b96c4abf003f48040003f4804304ff1204e800a80e04d5247e1c10275b1b54441fb0512d8dbe250001490f2883f60a6740076df0532c61211076df0553a4a00008b40b5cb6255f801e880b58b7255f801f6c026b16e4a8c8fe80fb6019d4df46a4f8b5cb6255ff004b16b96c4abf003cf016b96c4abf003ec804d72d895191fd01f6402fa9be9a24f8b5cb6255ff004918458b7b7b8009226736182d46eca480004a538adac9392aff80252ce0e70c214f02ee746b96c4abf003e9804d72d895191fd01f4c02ea9be8d7c540004f41d14d62dc957e007d1009ac5b92a323fa03e880587eaa3764d016d5000f0280103200050298ea43f551bb2d62e8957e00780c00ae8a001e03003a6aec3bc8dbd3ac5d12afc00f96015d14003e580683b0de018bb9d0004a03f4d025bd602b38e43f713653b60f3c87d446c39d98101c87d446c39d5494e0e5b12aff0044c125107e8e0532a40000524cd74d07e8e0553a0c9387e8e0552db6d8016387d1c029ceb6db0ac3f4bec154b6db61bc77fab7960db947406357dd75d4452680c6cd7fbdec40e59a1cd7fbdec4011db14d72d8957e007940b5cb6255f801ebc026b96c4a8c8fe80f5e017869f062dcdfc0046416b96c4abf003c605ac5b92afc00f5a01358b7254647f407ad00b5228d000c8002813616529549a680358b9a55f801fbe00ae6a001fbe00aa6cacb4812d62e6957e007ee802b9a8007ee802000014932000502934cacb4813a00d62e6957e007a500ae6a001e940381565a4196db58b7254647f407a300ada6429407a300b5cb6254647f407a3009900501e8c02000004e5e3b0559690a7753e0c5b9bf8008d098f737c003dc110a5c46e49a8c9f062dcdff0013440000458608001ea08872cb88dd94e5180004485b15b12afc00f304449e59711bd3a000011c608001e20886f8b88dd9344a0c5b9bf8008a25c9ae4abf003f84459df1711bd2c7b9be001f42c491df2c405dce9ae5b12afc00f616b16e4abf003ca804d62dc95191fd01e5402c48a1a0c668c49a340c6b1c648126819b9e38c90659ce128e32419d4415ac5b92afc00f16016b16e4abf003f04016b16e4a8c8fe80f1601653acda06fc2800079e02b6a8007890096d3214a03c480602dbb98c836100010e810000f3404e15ac5b92afc00f0e016b16e4abf003ef4016b16e4a8c8fe80f0e0183b877d98390d000044a05ae5b12afc00f0a0135cb6254647f4078500b08770efb30088d1080008640c20003c90131469d08770efb30189a2100010b818400078e02000026208c80028131062dd08770efb3028b58b7255f801f6a0080c8000a0567494b7421dc3becc0e3aca22296684370db5601c48e914b06c21b86dab00e2c76cc0d0a582aa10dc36d58071a3b33d62214b04b53806dc63b02296096a502028634930002260ce4c00089831930002260a440008982e930002260b58b9255f801f9809ac5c92a323fa03f30170d74658674dc20002070308000fb81476b0409340d62dc957e007d280206a6b76b04196b1744abf003e8c015d14003e8c01d34cd6eacd2fb011d62e8957e007d602ba28007d603019add59a5f6063a002a2b76b246f4b6cc03d8add59205dce836132dd5b606ddcb6124b756d81b708e8b6b1ee4abf8020e0d28ce7943431706dc0041417c1ae5b12aff004585f06b96c4a8c8ffa04584f2fcf68d0b6b1ee4abf80206080002242320028112171be3c126831706dc0040417c1ae5b12aff004713e0d72d895191ff408e2e18df1e196db7c1ae5b12a323fe81144c800a04516b16e4a8c8fe80f64056d3214a03d9016b96c4a8c8fe80f6404c80280f6404d409e18df1e29db6f835cb6255fe008c8000232d62dc957e007ae02b6a8007ae02d72d8957e007ae020001eb8086270437cb85dceb2dac7b92afe008309939ed0d66b16e4abf003d301068b2678246b0c324cb267864d6db18cf34cb2678a5b63336d3a69ac9bc0e740003c41358b7255f801e5809ac5b92a323fa03cb019b4a0d35cb6255f801e4809ae5b12a323fa03c90160bb68243418d5b05db432340cd9ab6c176d149aa833a52db0f5a039520000292066ce314b6c3d68011d033a1196d87ad0022d9b141196d87ad0063ad72d8957e007ec09ae5b12a323fa03f605d1281ad62dc957e007e409ac5b92a323fa03f20586ca209068019001408b82e29c3406b1714abf003dac015c54003dac01a5343e28d01ac5c52afc00f69005715000f69004000093099000a049861f14d0c800502442f8316e68fc0051155ac5b92a323fa03e2056d3214a03e205ae5b12a323fa03e204c80280f88100001110502c9f352c5f062dcd3207e5029264000a0525ac5b92afc00f7815b54003de05ae5b12afc00f7810000f7810c800a04784c4f64f813a30d72d8957e007b4080007b408640050234262cbf7c12c800502521ae5b12a323fa03d604c1365fbe19d6d62dc95191fd01e902b6990a501e902d72d895191fd01e9026401407a40800004485e009f346b6d62dc95191fd01e702b6990a501e702d72d895191fd01e70264014079c0800004710aba0be0c9a00d62e2957e007940ae2a001e5035b5e85a440e5801f1b36bd0cd988063a00628dd435b00fe537d1adb6d834ca6fa6b6db60963a946e4b6db5510657528dd9db604295d6789bd3b66b16f4abf003d410caeb5bcde9d6c07dc328dd96db616e3ee1946f4eb60035be86b6db17360ddc91adb6d9360ddc935b6558a17360ddd96d9f062dcd1f800a4b14615cd8377a75b660bb78c377a5b604015cb8606ddceb58b7255f801e6e009ae5b12afc00f37004dc055b12af00350e004e414babb7f990341ac5bd2afc00f35004364bfb7dfc720d003f08497f6fbf8310d014829c208497f6fbf8511a39401050000fc405a02208224fe9d6f012268000013a16a000004fe040003ef010be546460000ace8358b7a55f801e56008000026c2aa57db591e7c13a00000013c8106aa5a8c8c000159d06b16f4abf003c94010969ad2131d1ed6919d000001f1808cd0c7028005341d1406d563230000571d46531400002960b5cb6255f801e3a009a46858c98e328005516380a00154418e02800544163814002920b330e346e1a98e05000a382d62dc957e0078c8026b3bbcdd0d56da4f1a937625c6a409d8c8c00015455352500000a08217a9edc18e0280055131c0a0014e1275f0f04ecc7ac518cc8f04ed805ef467509d054000028420e236ddb6d6381400298b58b7255f801e12009a5d4c3613b343e99b613b603b01cdb19d55b09694722a56b96c4a81f80292d8d72d89503f005185ae5b12a07e00a6235810ab74d8dae5b12a07e00a2241db156b66000014900000a6229db0a84eb635cb62540fc014444d1f2ad66c0461f54275b6151a8e956b6d9b0d5a50eaa13a6c065d5425b60470cbaa8ce814500ca2e9b193000050849413040013304df8c5464c00014c400002988d26080026209dfe336323000056741ac5bd2afc00fd2011313630130a45c000292009fe77813a6a4c10004d85cae33544437a0000132192a558c04d241b1a55bccc675b6db66b96c4abf003ef805b88e6c6025b6db66b16e4abf003ee805b1b639b1819d8cb00004c849401494d8c96d32314a04f15b4c8052813c406194b519180002b3a0d62de957e007d7008548629098522b6991ca5027309c780004e40153e8a5233a1b1faa5a69506112f5484b00000a4808ba497aa4675806fd3ea9196d857bf4faa4a74033945d1a00ce0a2f5d8aa4d009c14189d1b14e5a00e714189d1b1411e128a0c4e8d8a18e8006b7d03403d0590ddd90680440b416437764346c2c60a3185a0720dbb91a000009640b1c28004b20400009420232ec2d03906dc626c22600014705c531c0a0014281000024f8094280007b5009e9761681c836e516ca6c0000ab0b28c7014002a6098a005d2ec2d03906dce3b29b00002a8ab088c0002b8ea638500094c08000050204456b96c4abf003d8804e0b6d2d87406401ae247618e05000a782c7014002bc23115b696c3a03200d7163b6000024f02d9ac5b92afc00f5a014c8a08b013b66d8e05000a5826891430902770a18000518758e028005654080024980aa4f4f866edb1ab5cb6255f801e9c027014f060275b06149060269e2920c0cc8605ae5b12a1f8024580b1c0a0014104a22a5d6ca98e140024103cacad72d8957e0079f009c438ad98e05000a4800009782c70280052858e05000a10b58b7255f801e7402621a0e6eb6000012d058e05000a309ac5b92afc00f360131010e6b6d638500095820000142113c0470276c00780ee7867586d72d8950fc012f816381400288923c4ab5b0dae5b12a1f8025d02c702800524a1e255ba0b635c950fc0123079406cad55b6b210002420b2874e236ddb4a6c0000aa261d53c43613b67b210002542222f86c2744840009308c15e3613b6068df78d8cc8200096241d48d84e800000922d72d8950fc01268118052ad4a5ae5b12a1f8024b0250052add090a3a251a14508502894d6da8cb3020013f052c4aa22096b600000a220000050866040027a0b624aa2219d80000904080003f70113924aa2229d6c56604002720a824aa22196db026de092a888a74d954c08004d4150c5544432db025a21973b11039d6c08028aa8ee652db028051551dcca741ac5b92a1f8024608624a79849a0d62dc950fc012104174253cc65ad8aeb49b16e4aa3f004c844a4ae84a7994ed808d2ba099cc1ced8084283b04ce60e6143c82673073a0d72d8950fc012c44ebaa849ad80c908ebaa8cb6c05db611d75529d0c70a001250545163452b24280048c119734000009b0b1c140026c2c90a0012104bec563828004c861118000567400004b855d5ae5b12afc00f4404e297d9b9b668a9711204cd16cc70a0012616380a0015918a57c36138e140024421665942a13a19214002589678a69b000009226b96c4abf003c7012cab9e6b010ccd7f9e0ce81142d4a35b48400097086c0553509341505a0aa6a32db0000126100000a4b58b7255f801fd025846d0553529d6c07682188ea52d9a053411846a0e76da63a45341e82c6a011db049c4107a0b1a80475b04cb568d0007d33a8c9a6d8265c1f4cea52db605bca63e85a4721981c7401ae1a02e3431c140026e0b8a06682a4b4ac9850009a8266ce2a92000014c58e05000a4800005185930a00133054d9c5d05495930a001310585e735402000a486fbcbdcbc67400139cd61267013a0c70280051155930a00132150b9cd650140029236ea2ce0275b063828004d11681167012db1861a41167033acad8da50a94d8cb00004c85b1b46e3156b400004f16c6d278c2a13b6db69a4f1fe2a33ac5cd2afc00f2134e99ee86f4eb6326991569ad8216645425b1b4f5e6454277881432022b7240d0000fde0163a8003f78044587e04a5dc83419001408e603982a1f561f812971886a42807e4dc7d587e04a5ce234000091c0be0c00048e04061125c7ab1f00a838b135f018000a22a98b2400024502c70280050c1f144f18224b8f563e015071a294df0d8000a4ca7800014994f00002820cd000090c0ca6c762800504194f000029a0893b860892e3d58f80541c78eab29e0000538668000482065363b140029c329e000052c110e608fa5c7ab1f00a838f1524000029432400025e0b1c0a0014a100000a4821a43047d2e3d58f80541c043ba8309823e971eac7c02a0e02151100002560b610001f740266cb4cefe20cca41420003ed804ced33bf19a14e83380cafe20cb390832bf8853a7c06000298eb24000246086069771065f00c00056740cd2834bb885329b1d8a001491bc5046576200e7424d7b40012a167019c17710a5a0cd9be1383d88039ccf1fe1383d8800476500004b193e1c0004b10606f5f1065a9a00012441fa506f5f10a6680004a431410b5788039d03637452a143f66800009d83ca000009cc08da720eb1c05000a90928a842e4000502b2d8443cd8fc0b4112f7c13b1b00897b20a67464000502b2f65c24ddb6c1ae021c13ba8337ea22a88e833d4689b8d6d8d1013a0c9e89ad19a7533a2027385bb3a206741698a682a228d698aa480000538464000a053869698ba14ad335ed84a93ed000564358e028005512a000088c09aa04e8aa9819c19818ce8ab99f14e0c0c8000a0565b8ce8aa0844a744e8aad86f4e603a3568036ee7419820269a602598d03534d3033b6cd9a9a6680aa75941648a6aa0ab649aa040005241fe9b5b5a19d049472404a62000272338c8e51c9033a0ae479a680db8f27812d0b3e3c9e0ce7272611e0ce920a09414f3ed434000111c05f0c0004470100000231808922ca76646be060002630230a008c5252836393e018000aa3a6bcaf8000fd406457c3000110c04000026102c4d8c5252836045a2af80c0005285f06387400294308000fcc05f018000a382000088202f8180009f827716c6292941b062a48000051858e05000a30be0003f10100000a282f8600023f02000013d066b26c6292941b063aa84ac7028005085f0001f780800002760a6c6292c661b062f80c0005247c06000298be0c70e800531840007da023e060002720ab9b18a4b1986c28e8f80c0005117c18e1d000a22145b18a4b1986c28b6dbe0c70e800524c750007d2026ce0745b18a4b1986c38e8d5f0001f380b2be180008d40800004cc14d8c5258a6360c5a00000511840007ca02f80c0005084000119813e060002620b15cd8c5258a63614692e10001f180be0300014c59f0300013e1434db18a4b14c6c38eb6db1d4001f08084036314963f98d8516d8f9980009b0b21626c6292c7f31b0e3ad9bcd0004c847a0007ba02c7bb8003dd012f42be0968ac20003db011f0300013c58b7f42be19840007b2023e06000268a8d3f42be29840007ae023e06000272b75538af8a74253152280002230263cd000004f10000131058e0a0013104000026e08000221027dc54d16380a00159d24bdcdc000013a102658b5b74021e29a017338f35a25738f0276d834e1592e8f0676c01592ebb2653a1a8000222098d14d6db8c00023c2cdb93d234d6db940002342cdb8c9e91a04e904000fe81641dc001fd0260c5358cc2b27cc19ac6623260000a4c64f983027400d7361812d94eb9b0c19d00a1bed0d007a86fb4680316a20a17c32684a008d1050be2968c7014002a8aa1bc68840be073b1b00000288b14de344205f00476350200029232bc68e470be008e8c7028005115438d1040832db33280a001490d638d1040853ad828d1e4704296db6609210d1c8e100e7401f660cd2f54d8113436f8000fb044995306697aa6c18b000f95306697aa6c28e80395598e6434008f2ab31d48d003d2a395498e7268052db8a8e55263822d558e028005517c0007f0928822ae2a395498e18ee10001f42f8060002b887b2ae9c6395498e28ebe0003d85508ab8a8efb52638a3b3012ae29a3df6a4c71c7d0003f163ddc001f891571512a752638a3a006b70468e55263862a5b823472a931c31d1303432005020d02d0ab0680350e286805521cd1a4ae29e287d8691c093400004f18cb00004d41232c00013d043f4b0d238329a3a00002660800002760859e58691c299cc6580002620919600009c8229658419c70a74940a0c348e0c9b19600009e2058c18691c294c40004d135b3d38608491c0399880009c8a73e6109238008e828308338e149adb6d9b6680504209c700e5b6db36ccc5a504209c70011d02421ca38326807c9610e51c296810e282194700e7674714118a484360c7407eadf2413b526814e5be9086c72d01fc6396fa421b0234631cb7d210d831d0030694283e61b22800022302131ad80453c5314d6d940000027c204e99a8e83aa832a69809ca9c6bc33b000025c3a00001444499530c3c33b032a719f3c53adb00f53bd1825b6cc668dda77a30ceb6002c8fa6b6c03d4cb01c4b6d8c346ed32c0733ac19c478a35b63070ec79a6b6db66db737d9e04b6da176df67833b6c36ccbb6fbfcf14e8c68a1ac6271a28d6d80711c69a6b6d9b07a88e34096db1a79ed11c683380f688ee4994e8005b430009018e5c5900d63700074b400cb402b9200a23400a7d400a6818823151720358dc001d2b0020003a56004000738e00200038458004c80501ce38008000e3e6001981a582cb02b1d8003a52004320143c80566c1a000102405cfc00084900b9ec6f8004248058fc001d27002e7e000402e004e7e00040ee004cf86800040701000084700b1a600108e0163b0007494008000402a004000081d400b63400020280b9f800108a0173d8df00084500b1f8003a46005cfc000804c008e7e00040e6005b365184dcffc000a23092800051194e1173ff000288aae7b1be00108601634c00210c02ca0003a4200795e16614c9a5184dcf637fc002930931aa60014994e1173d8dff000a4b1a060014973f00021040200010820100000a10b1b8003a3e0058d03000a50b1a060014681634c803140a50b1a0600148814a950ba39f800107e01000083f0098dc001d1d002c6818005184c6990062814616340c0028f0325122b4e7e00041e80400020f402637000746c00b1a0600142131a64018a050858d03000a340a8d09379ec6f80041d8058d300083b00800074640080000531190002814c4000028b03049334dd073d8df00083900b1a6001072010001d17002a8c800140a2246a573f00020dc02000106e01637000745400b1a060014931a64018a052497cd5ba00000e6bc004328ca9528c26e7bf0002b309140002b329c22e7bf0002b3a000000a108d1ee2ad8cd4000159d00000053104f272a13b6cd6370007434008a23f39509e56db00df1cfaa33b19d000051184e5173ff000288aae7e00041580400020ac02cac6e000e8480172a093e2ea33a0000a4c2728b9ff80014900000a4ca708b9ff80014973f00020a40200010520100000a10b1b8003a0e004000014a15127c5dd6d9cf9f000413804190a878512d6dcf637c00209402c6980041280433dca878533b73f000208c0200010460131b8003a02004000014c5179b20f0a6741cfc0008210080004108058dc001cff00237cf0a25d4c00081f00b1b4e001cfd0021a210faa13b28c26e7fe0005118494000288ca708b9ff8001445573d8df00081d00b1a600103a010933c2894a309b9ec6991fe281498498d3214c5029329c22e7b1a647f8a05258d3200c50292e7e00040d804000206c02156133c299d6600008190084f933c2996d8084347c99e154e839f800102a0100008150098dc001cf3002190995cfc000813008000409804c6e000e78801144265d073d8df00081100b1a6001022010000e778013200050298ea62caea31be00101e015080073b400e8d02416da1000e7580141ee10fe0c2c04740320140730a0026a010fe742ac39466a0000acc2728b9efc000aceb9f8001012010000809008414c21fce855808e602610c6dba156063adb73f000201402000100a01082087f3a14a14116db73f000200c020001006010a2087f3a14a1411d0205634c00200402c76000e6f80105e01760d73f00021f80b9ec6f80043f0163f0007374008e7e000405a00761a4080021e80b8bb0a36c68e7c780021d80c22e7f800125061173fc0009640c22e7991e0a0494149f3552040010e4040000918200004ae04c8005024609bc8aa4000052654c0000a48e7c780021b80c22e7f800121061173fc0009540c22e7991e0a048414d8e85d108b9fe0004b8508b9e64782812e1301ee6b9ec6f80043301634c00219808000e68801d253200028159656a4a0ee0279f80010c40400021880eb1b800399e00432ca0c21519c6e000e668016a4a0821f54a76c00ca182d354a71b8003992004324f184c279f80010a4040002148081927ac1613a4080021380942b011468e7c780021280a8b08b9fe00048604960229aca39f1e0008460200002660c22e7f800120811bb8135cf637c0021080b1a600108407400072fc0095d4c92ee0409e5e8011925dc5b519c324bbad2633800041b010349776a2c6741cf637c0020c80b1a60010640400072dc009b55b234c0812e7e00041701000082e02c6e000e5a80136c6818005258adc6981067418000415010cd234da8b196000104c0437491a6d458ce829f0269aa81289d5cf8204b94e1173ff000292129c22e7fe00053112df9f07f0ce9b0696b5f07f0cb6db31a3d35af83f8a740b0be0fe1966c06aea17c1fc53a408002018099000a049205216e34195c51ae6800000990800009a826400140990aec6980043a05a320002815955acf85874802d00242adc664c16dd0a554229a6ad81ea115445b34bfd09b80327cfc204e80ab509a9c8ad8409d108b9e647828121061173fc00090834f8a6805464000a0511656b3e2b1a060014931a64018a05258d03000a10b2753e6e835002455ad0ce3122a1380d63527d519d006332616d67464c2dba01efd28d0a5282abd049a5404a4e82abd04a53c0000a48253c0000a624b160557a19d054a0829bd0cba5810537a29a4000051859519600009c83460a21bd14b5b351f4c41df1d1dd0800244d1b6c38eb91883be3a3ba100068b36db6db9772e4620ef8e8ee84001e3a14fc43be3a3ba1000589ac0c3723f10e8747742000d16db61432094071fa00276db91f88743a3ba100078ee302b1f80038be005cfc00082780219f0680004308058ec001c5d002000104d004361a00010be01160563f000716c00b9f800104b004363612a00013381e5385000024240350a00038b2004305b4177053266c2540002650200002742000026502000048380400004e604000715c008000098202000027580990005026080800009ea029a13a000131819a00009b0eab32001c55003a8c8000a0571520a85a4d800090300c27400026103340001321d74f000208600884fb4d84e80004fc164f000714400e8c8000a05650a759ba213a00013d0668000268a604002790332001c4f00242dce6ed800009cb363636d9c04ec2540002720c8a00004bb01a8519000502750245229a0c800140a309948a4546000212c0264000502b2d2ed526e86a8235a2dd02731768b7419a4d80009620329b00012c4058437396e833a1d1634c84e281348154bfd4b580000292000004ce04067abf5213a01531f75212cc19ba30fba919d330323ee8c2996cc618421f746154e890200128c0599b024535a8000128404000027608000098a0264001409d8242e51204b52040024f80b33b25ca2419cd3ec970862429d0333a27f32a32f8300012640464000502b2d2ca89fcca94ec0a544face2a1ce8000049501e5190005027c287cab4d0566400384600750df91f54254999000e1080100000a223200050288a8fc8faa1349b000123c041c1dc7d5196826400383a004e3e23ea8cb669ba5cc7c47d529d8498e5163f50e74000038b30010628f3550ca000004c412039c5525092800052400000a108000013e12839c5d0000004e8414efcd6db37a31bc33fe04e6db1b6b6479ff06740000013c42f4a5adb7b1800080d0086487d2909db121ec12919d7ab030a000386680054a1154d339a00009a264c80070cb00091cb9175b66db1b4c0a5c0513acc000093c0b15145d34d80ae440a25b6c0466d7220533adb61909b1d35b7ab13304f125800005116000048a07432e609e2ced9804a18bc9e34eb6c601e8c278b2cdb1b707bcb8b09c5ce831b8003bb4011009369a06367c003bac0154377e52e4c658d9f000ee900400002923200050292a3bf2972633a318d9f000ee7004e4ab2972652db63645893528b930e7400001230432000a04e8695ca7c5849a05532001dc200ea377653e2c65494c80076f8020000144464000a0511a3bb29f163349b00012a10e9e000426804e0b729f1652d0c4c80076d802e3ab29f1652d8000013932014070ea00211131ea51f161ceb68c00041b010db2990a58c9a6606794c852ca5b300ff138a321561ce9288ba2c1ec6f80041501285985e8536c68000096308b9ec6fe0012b061173d8dfc0025c3180008260308b9ec6fe0012181845cf637f0009440c22e7b1a647e2812181845cf637f00096c0bde98a68000092200004a840000948307b1be001044040000904080001278132001409040800012c8164b4cd4a61173d8dfc0024e0c22e7b1bf80049863000103c061173d8dfc0025e0c22e7b1bf80049a061173d8d323f140978308b9ec6fe0012b819b49a66e99b311468cd90b134d030da5871025818679e587106754519000a0494151628d422e7b1bf80049863000100c061173d8dfc002460a1173d8d323f140918308b9ec6fe0012581658e2cd3508b9ec6fe0012214600020080c22e7b1bf8004841422e7b1a647e28121061173d8dfc0024903651c5812845cf637f00091c080f589651c5833a0ce74a28e4c0545ce74251472602a211d128c800502442a2451a0e1173d8dfc0024a0b845cf637f0009782cb2449a68186d292240966a34a4890275b66db381146b00c74c09a6b6f566db22981025b634c80501c218008c31dd14c0833986c61ba29af2253ac0da35ce0832c6cc36bd1ae70429d0198fe51a230001008166dae7fb4d01b5ff3f825a8c0004341671bff9fc3399b7f9b5fe29d08b180008482cd9bb9468000097092c600020e0b3d77bb4d000004f10cdc6eb704a4c20c8000a0565adb8dd6e19db60064dc6e8d5253a0c6b5e3b824d01b32d78ee1960066c7cb5e3b8a74ceb3eed1a0c6b4e7b824d01b92d39ee1966e1969cf714efc28c0f5b41a73e0df0008740b4286c0f5b434e7c1be0010d8100004560464005022b02c1fa1d6191a0000219020001cee0088af14d210fd0eb149a0000217020001cea00800009f08c8002813e1000013d053610fa1ac0729d82320002815c77502b610fa1ac008e4000502b2d456c21f43c82231db6000004c840c4ad843e8612e2251d9a656c21f43280518ec0344a1814959db001286253f2d3a0000209023961529a1aa59156b6cc800a04541000002888d2667642a13b600000292067641e14ceb6db336cd8509aa12db6c0d0cc509aa33b6cc800a046840cd19b22362ce810594d00c800140a22abca16d66bd1ca0b09d6db0064f814b096c1900a03bda00460dbe052c674e7c1be0010104c0450d000021c20001c9a009b340228d618d95c72408126b1a8b38e481065b0c6d3800723803ada30dce3920429d86369c003914013a6271d204039d6d806199c724aab296db31b638d38e92a2c1ce99002810d05a2a6b2835cf634c8f140858273d8df000858282bb5824349408a1a0ad8aed6291a00002588845cf637f000970a1173d8d323f1409708e8ad8aed629340000491000004a8464002812a14385d97ab01ca5221173d8dfc0024c2845cf634c8fc5024c29c582ecbd580e74668d8aed6191a19a362bb5864d6db1cf637c00214200010a1320140772c00b368269b15dac52db639ec6991e28106132005020c20003b920059b337b4d97ab01ceb041f46788f27480a235b000010c436323e8cf11e4e90144d6d98c6930fa33c4793a40716d98da9261f46788f27480e3a206c8fba2520d600661d8f27ba20221ac36346cc3b1e4f7441446b606a9b30ec793dd105135b6099000e9ec00587aa6cc3b1e4f7441c5b6099000e9e4005a9aa6cc3b1e4f7441c75b0c1b30ec793ddf227135b00c18d30d8e4ee3c02245b6db0c7218d30d8e4ee3c022c758d77000e11005c4003844012105d8356158fc001c1e008e7e00041f0166c35f05bb900114817c16c6bbf0011481641dc003834011707640041d018be3694000113816346001138163f00070580239f800106c05b367000026c319e00009b0be0b7720022502f82d8d77e0022502c83b8007048022e0ec80083202dd457c16c6bbf00111816346001118171000e07004000703803b480000a58264000502b3480000a782d44fd4df82ddc8008840800022102c6bb800702803ac6e000e0500432cef854271aee001c0600b1b800380c016927fc7d519db600cff85a6a94e80d445340e2001df4020003be8055114c800140a22a2b512d1358d77000ef60163700077b00b1a06001496340c0029c2c699006281496340c002860b15d951013a06ab0cb2f62a12a48000028c2000014e147e5ec546740d95495b1f54658da7000ee6010d1f183b0fd439d6d8032b6169aa52db00a256c173a873a0635dc003b6804c6e000eda010c98c4dac6bb80076b0098dc001dac0228848c9309d0f82ddc8008a200008a203212422c25f05bb90011900004640a212422c2758fc001d9402361a320ee001d8c022e0ec80084c0b76346299077000ec2011707640042205b341c4003af8040003af805512993b8ae2001d74020001d74020000149190002814900000a6344ee2eb602a98455ad803abb08f5733a000004c8413585b5a2a377eb0584f05fac1633b88007510086c956b058ce8e2001d3c020001d3c024ae5341629a3880074d00800074d00800009e232000a04f1000013a198c59ad19000140aca5258c5813b006729a54b0675b0d6752ad34c0648da9509660a48da9509d064001409b0b29fe2da6802a6acbf1612a49900028149a565f8b09d00a0b2fc58cb0e2001ce4020bb059058ce805f936e49a60438df936ecb0ca38df936ece85028c76000e620171000ede4004b197e84834000200c0231f8003978044d8cbf4243400020040231f8003968065052c65fa123632c00013304c563418004d605616100010fc0550a5829ae6c6580002620800009882c6830009a40800009a40c200021e80800004e60400004c90132000a04e60576c6460000acc67800027c24a3260c0026702ca28e742ec69800027433a600002b88ca030009940ce980000a9088c21f66e80e2c3d809d8ce860c3d8198ca7c000278cc80004f101d4f337634c00013443280c0027a088c33d26c698000272194060013b044079d202740c28c8002813181ac45375e502b115480000a23440000a50868df6b13688000146119d16d8813a0347626b5519b3523b1027656d65ba3b10660f679013a00000e12016ab6b46c4d63700070700b6340c00292d93f8f102740199c6e8984b6a53a2613a0ca32000a04d868914d018dc001df80aa34122b1b8003bd0100000a48c800140a4d1048bac04b6b5ad819a36b4274294c80501d130020c004534000004d858d06001361320140744400802708102519180002b3a0028a7081067d0da6080027895a645304f8214e1b3279e1984f84039c1b34f462109f08073a0015d4b4d6d95000004c86425d484b6c5004002921cff30975233a6c0d90eba9196c06cb9b21d75253a032000a04d85967f29aa804777fed510000292021ebddf82740287bbf04aca1eefc33a04a06103f5a68000009e2c6830009e203381f4128c98d3180056740096703e867630642927423190e7400413d6849ad8027027ad196d80fb0ce04f5a53a514336528d0000123058d0c0024608c1d6941268c68600121040000e14055a53200050288b5c61d69432970863700070602c6818005258d03000a30b1a64018a052588dc61d69453a30ab1b800381011a461d63ca94b1a1800498400000524000014c4fa30d61e5439d003430d61efd4396c06773186b0f7ea023a00338c3ac8932951c61d644994e868b95a3400003a6058cc39454a193400003a2059b6439454a2967062b232ba714008e82ef283406b868171a0d5cba299e68000004d131a0c002742c6830009d82c69900c50274299bc54e4000026c200002720990005026c3332e17402519000502642da94d018d060013c4c69900c50278b726ad684c8007682ce367e4d42664003ac1675b2f93519d0e504a94d0150ce78ab549000009b0ac4f0a84e802aaf1f5425b6000002921a631bc7d519d6d8074bc2d354659b007b785a6a94e80199329a007744dac8000a056754ae84c2760d095d00a233b6c012ba012c2a9d4e8051900a0393a0050d94068b80b320286f00adc84db40d5a050000f150040003e5c0100003cda007570b6120d0000f13006e14f416031d70b6521a460003c4401888002350210a1b9f211960b6022348c0007878031100046604000097823200140978270847c846582d8289a00000f32801000023b808c800140a62d4060847c846582d838a90001e6300269a24c111e426582580246264c111e4265825802c7400c80501c8b002328304479099608a0149168a800040e804000114816a7af304479099608a014b1d7c03000159000081b008236304a4ed883e80020640221fa944a4ecc14320940720c009f9d029293adaa000102a010000442044a7a3e975b00000a4be03000149000081300800023e080000298a88fa5dd6c0002044022a4287e525b1c1f400101e01108b050fcaceb66c0094fca4b6db01d61129f959d11100045413a114680000791c0080001164043284229a0270001e450020ddbee102538000f218011af4b7dc20ce6d800040080400011a17a674aa2f70853b04954bb542c1ce80640280e3480103d92e9acd807ca82ec4acb5b00d2a82ec4b4edb600010dc040001196394abf0b600ae7403200281168134286a50d00514d9185a848d000000246099000a048c1c8c2d424d01900028142112b4616a12d546f69185a8ce8c8000a05678f29185a94d0800715400a5231108cec39d00a82308ba46543209407144009b0f91b548ce800a308b8c2a96db003110858c14e74030e4c2d46468d94ac72616a3268dbd4366e92495c296d800005113745b4929b80739b636626b524a6e0023a04cc82501c410038f34929b8072a31b3f000f7601518d9f80079e80233c479a494d402063a6c0524936a929346da6641280e1d80136b524a5a120e5e800fcd492968480476d981fcd8dd2968480c740d2a868052a8d0114443625d34000004f85949bb61292d002a25ddb0959db6035e25dc16425a76db1b22001c768008ce5dfb0fcb4ec00001496c018cb88ad84b4eb36c91000e3a4005b54ddfec4acb6db004fbbfd8969d0477d12926b69b1b1f000f36019b1b1f000f1d0047ddddf44acb6d36363e001e640336363e001e3600969dddf44b4e84281ed48b686800023e0be180008f8206a45b468064001409f0f295ca4b093400a9b2eb949632a49900028149a65d7292c67401815d7292ca5b5b8c00022a095069b06f704961ce6c0e6c179ee092c04675739e125873a3e180008f0928412e529b764d000011a17c0c0004f107b3b65e8ee2932e516be180008b0800009a208e3b65e8ee2932e71d8088e3965b09b850303891d02d97a3fdca4cb944d00c8ed97a3fdca4cb9c54a76cbd1fee5265ce3a06083b8a2ca43418ccbd086e28b0111a0cdfcbd086e28b0313402a341be5e8437145828a923200050293121be5e8437145838eb66106f9533086e28b0716db00003bbc011a90cf2c9845c2858048e8983508000f9c04a1761436c3508000f94040001118100004720464005023902d8d0032000a04c4108a298a6800a9b89a66a9264000a05268e2699ba0072494c04b6b2ad5b7dec92530338c6ddec91c14c14e3bd924d348539b336fdb253144f01ceb602b44ba68d4246d09496c00001447442c51b42566c51a418969d365448ca1c4acb311754650e25a74db028ca27d25a5b6d83e1d1284f40573a71464005022e0b03026868a50d81813468000024c23200140930b1e0c1024d540cd3d19e0c106529e00005240cd279e33c18214e866d182683042961b1c305a0c201ceb0cd86081234c266d86083269800022880cdbcdb0c10a5b652000119056dee6d8c201ce810a6c34a284c6b00001230694224d14d600002420800009b0ea2279a6b600689673404eda440004a84c549679c2567580464f4a304b601493d28c13a131e969ad80559e352096c60a59e35209d6cc640280e9b0046c676946b6ccdb1da3b5a6b6ccdb779456825b6da24bca2b433b6c0da979444c629d00208514358049ae281235984880070a200263c7a6b8a0c9acc24400384f0013dc9e9ae2852d22b27cee500e76cc1534b10b54cfc190050d1d17034f8286b8340001074046400a041d015c3448af0bf0a34c68000024e0800012681000025d02640028126814cd0000012d81190002814c752e22a810004b2068400383d001d3733c4da040012381a1000e7700782ce2027400252e46fad151e5f90dc9c5afc86ece057e437674001ac0ddc96f40215bac0ddd9d80a8b7581bbd3a38a320014093828d4a34032000a04d85949a94d0099000e09c0055365e6ad4c800704a002000014932000502934cbcd5ba0132001cbe00e06f35096db3200502190232001409508c80501cba008c00004e467b06f3519d0007d6fa69b00aa2ce7adc96d8189c2a73d6ece9b020b39eb765b6c0000729802187e2ce7ade9d6c0105694680000e4f0041299a896849ad8000002788593512d196c3407a164d44b4a76016e9cb620d073a6d800012c40a2032853269b6c4c80070120020eca880ca154b6d899000e01c004a595101942a9d314334663611c000242086685a629aa800012e10cd12d335900028142100000a10b8e54c04e8064000a0531d5cb0e204b60686aecb0e20cedb0c800140a4800071a8021129ca9819d6db003296929096db00139692919d3341a28d061a8af4f049a0cd3d28af4f0cb4199679457a78a735094514e9e073a2b756d068e283c6eada1a000022a0a94818edeb191a00000498413a18edeb2935b06b32001de100236bf4672e58396c00000144664003bbe005bbabf4672e580479527c0000aa826dca936c7c4001550598d3a0d7a33972c06349c40012994e200094cc20009481c5d4b6f594b4c0c831d182469818cd30c7461934c0d9ea9863a314b6d832014070780230c9554c6706039d04b49ac243401063ad26b291ac0e44003b9a0046b119c692b0726986c99944672659d4062cc366db606ca233932a4031d06051b035e8001e04021bb06b60af4000ffc046c34085010598d0000115c040003fb01000025e0b288a349629a000022a8080007f20200004b4100001321000013e132000a04c8489659ad9040012b0550cd2ca5809d2ca0920664100049c11a59470c0ce8000089a02000024a0ea874b5a68d800009a214ae9684b6001995d2d19d01286c7cada68000004f11900050278b5ef9584b433464b7be563325bfd85594eb6c30eb95849adb6d9b63d78eb958cb6db636979ef1d72b29d06400281290522a3528d0032000a04d84ca0b9ab4d0015363d73509524c800140a4d31eb9a84e801893d735196c0366dd927ae6a53a6c2b87929269b3511175c3c9596c00000a23a4ed75c3c969d8c00dae9683c0ae75b1171cf0f25a5b6c1976b9de09141423ad822dd2c246b6000b0b74b1935b6c022b6585ba594b6db122001d830024429b582fab0e7400004641033c6800008b820734534064000a0508494a39a6a111800056740a9b3319a0274c8000a056722cc66819db6000000292800b319a067550012c8c6a86e4a9329e000052400000014c6863543727400496550dd96c00d92caa1bd3ad8008c7037765b6c06c6e31c0dde9d16286d845b434000023208c800a046416041422c64680cb21041422ca4d0150df61042042c3952464000a052547d8410810b0e75b60e798410810b0116db18363331e61042042c0c74070820ad0c9a03200050298ea5d8410568a5a6b9e84108d01cd0e7a104234008eb6c00c7a1042541772db01137d08212a0b8474193845848683681b53845948d30191bc5e7221190800244d30342378bce44232100058b60722001d47002639a08de2f39108c84001a3a26068983432002811c81c852c3424589000e9f80108535c6800001270624003a7a0040000978264002812f06e682a4b4a19f915f05b1ae1f800a4be0b635c3f0014c5f05b1ae1f800a309f05b1ae3207e5028c23887c9ba018f696be0b635c3f0014c4f82d8d71903f2814c46e13ca413a1519000281444c8b3b5f05b1ae1f800a49f05b1ae3207e50292370a24e09d002a4558dad801f93548c13ad9802a8e828963366323d51d0533a1299000a04886a5146830cd28a6818693d29acd37dd29ba1cb12001cd80d4228d1ea329a114d0df05b1ae3f001344654a684d63636669d34204eb036fa5a6b6c03000046846536f4825b6389a6de90ceb600820d09a34d800ab21c20c9ac1819475590e10a58360a5d48c4c32393de800b1d00190723c9d650b8c4340e5350e4793aca17288d00000025423da8723c9d650b9c4d006a38e69432393da803891511d921cd2864727b50071638011b21c5d064727b5007163a02283a50c8e4f6a00e2c52141d2864727b50071a3ac03fa8723c9d770db9c46b00030a191c9edc06b89135b001a39850c8e4f6e035c58b6049285850c8e4f6e035c58e82e0683c1a2451ae1a00001170464005022e0d6228d094e519a16269a000009e2000009d08c8002813a16ec38812c8000a05674caec38833800004e41152bb0f237a74038435a0934031b3b086b432ce99d8435a19d0030865a1269b048c21968cb66132001cd700235c518432d29d0a0450d0057813468091000e688011a9f782049a024400399e005ade4fbc1065b340ca5e4fbc10a760128660bfdc2a21d14a896f0070eb3631919821df70a8bc52a25bc0142cd8ce88cc10efb8545e29512de00a1d00e701a00c8051c0d18d30008538034e028000e608010001c14800bc1a63460011f201f2050da02ac35cf300024d02d0ae82b2060010a30043f02b3635cf300024b02000049604000093602c68600126c059030008508020000093d00b669a800012760173c30002920c8ac68180050204214000704200200008b380206d28800049c8059403000a782a10000511750300028e0ba0185a39ee00048a059403000a682a10000525d40c000a28305c18dd06340c0028c2ca0000f0480105c56aa06500c00284225f9973740ca018005311d7ccb813b31a180048d0173c1800159d0684f32e04ec000048b0160f29e61c78675b000012240550710626d6c00004870100000a4b9e18001490a10626dd6cc0d2c93096c607ea592633a0a81bd2a8e7b1b1e0014681a39f18001468100007fa8022d9eb74006c5eb51d598fa13a0e78600051154000107f00400011a601116575030002929e2416dd0115b8c8c94083d80250c5b51c480c584ec42b1a18004a20590300083b802098170d146894000091100b8a63418004c204214000089e80201a29a04d000090f00b260c0027e0a68000278cc40004d417f64f1a04b44d000090d00b260c0027a0a68000268cc40004cc178b74dccd82516ae4a606744a0c88c002304034b8a68cd89880009e27d84b9acd8d9880009a3a984b8138db6cb94a669706743602e5cd358db65cd575c0966c2ef55d70674025929a0c681800511540001f9a00836b2d61b6500c0029223956c6413a6000048c10c69800416401226766293196c0000908218d300082b80250cecc52633a094000082a80200008a90088b29ad98262000278a7630b6b66349880009a3b38c1613b00002442d81ce62ba0b19d6c0000962c0e6f8b69a6c456f32325020960098a3e2c25b0000252c34cde3e2c275cf30002550350ac81800411c010c0459a34ca73c60004e4191450a0003b8e0040022cd342a260400263029a0000990ba6300026e0bb9e04b0254973c3000292260400261029a00009e2e98c0009a83473c09604e813020013f05340001345d3180013307ae7812c1966db000081e802000089100b38dab9e04b0a740940001f560082412c09346ce6040027888e344825832d3673020013446f4d1209614e6d8294da242b00e746c0241dc98c9acd80df64f24ca5b635b3b7b272261ce86a0000f9d0040a3de849a664c08004d10cc88a3de8cb31cc08004e4532228f7a33ad8634c00204e0088a3d4a63269b00e8a3d4a652ccce91800121062c6e947894c39d1cf1800132125000011d40445021612699b074c60004f14e6c5021632cd9a3a63000268ecdb1408594edb1d230002442bb316a5020b0e75b31d23000258ae8af4316326b3602715e862ca5b601e714e862c39d6314d14063409020012b04e4400048417e7229a328481000948272200025c3a0b935421d5750d92505c813a63928226f0676660001009004ce328225786692c6e5045ad0ce9b660a57e40966db00008018021c1f4afc833a025928d63606bdecb4d6d99b67ea77320960d04f4ee6433b30c6980043c80481392291149873a65011651acdb12200024429afc2da6b6d8d9b35ff8584b6f58039efa6b0b0e71b070073cb1cb0b0e75b194cb7c58c8d6db001265be2ca4d333170935fc5872d8626b849afe2c0475cf300024e0b8a32060010ca011468a34528748c0009282cd1469a680000136163418004d843a4600048c1d38a34096aa1304001321d4534b38a34199d30000159073a600002a889f9419451a14e9438c51a14e9515451a14e80e918001221c2fe68126b3604e9c5fcd065a014f38bf9a14e36666271c50bad00e74d922bee344536000012706d514d000004f84a865644754d48c100000a1098d01800571d410c6a809d0091ceb412d800012e11a08639d68676d80f30c6084c67401c79a104b63033431e61cc94e8d889579a68db0e8fcb7812db0bb5bf2de0ce821f146860c8d4f9a686c24babe04b63418ca28213c31a84541c7601a8a089e2254b8140123ae7b00022a80aa0ac818004168041bb0d73d800114c04000114c04a1590300082b0086c68e78c000998262a450001d86008735500cae98c00098831f9455263260000a48000000a10ba6300027c347ca2e80d5d3180013a1e5729ac36f4000748c00813ab2809cd8309d5641633a00001ca6b403bb60ca027aed832819d1cf600047e0401c8a53473d80011e810117a2b5b6c00009508c69800409804314b78282740004ca6800002442a8709226d4b100000a4b9e1800149141244dba0000092205e64984b601e6f324c675bf14e14330b146b600004b41714000091408c08e2c093400009582e786000508496958d3000803008718238b065ba400012904d54ea0600053123bb18238b0a796e304e2c039e7a8c138b00e75b008c8c11dca2296c0610c1399440e7439e180014455018c11cab5296c607503000292eb118272a541ce8000304e147d41cb6d80e29192147d41ceb60ab74b024d738000248836556eb74b0658d8c698b75ba5853a0a7c59a346c0697cb024d3601c3e97cb065b03a43e97cb0675b31b1668d0656b5b2c09340396d6cb0659b016e5b5b2c29d32060010640430d14359b8ac69800417010c63451acc00009283cac69800415010df8d34d19992808ff34096da2a0463fcd0670028c7fd708a76db3186a8c7ff24ca75b0047f821632d99823b236c6082c39d3602fd76a1269b18a72febb5196c6ca397f5da8ce9805dd168d0167da20935b660677e7da2196d9851df9f688676c519030008640875aaff43400011905cf60004641190300085c08b55fe8d1cf180013616563418004c411140007278021e8abf24d00c9830009f09d3180013214647d157ecb260c002742d74c60004f1dea29809d0047760a29819c0f20a29829d0043515a6800008b08129f3414128908144f9a0a09d000fc4da6800d5bfc4c254adfe2613a32060010f0451e286b52b00008682514d23c51acc6860012616c6980042c131a180048c1313b1e69a0ab1a1800484100002420825ecf025b01940c0025c2a020005251d997b3c19d6c072f64850cb66066a65ec90a29d0011eb68d301c718eb049a00bf18eb0cb304c26c63ac33a007b26d1ac070efb26126b18097bec98cb6c01ae597bec994e970a6828796dfe83400008540800040b0118520759b7ec868e7980012104450000442040001f680897e358d9f723401d2300025c2aef2fc6b1b3e113409ca40011d04748c000950be4f2fc6b1b3e316c68aea25a39593cbf1ac6cf94714b69e5f8d6367ce38a994f2fc6b1b3e71e5546795600e700420aeede5fac00474031650a091ad8096e8b2850c9ad8094e57459428a5bd000021a08aa28ae94a0a073b010a287929414011db0108515d2fca64b031d6db0114ae94a7ca072db618a52ba529f281ce80455650d1280ab28d0000012c442e56d35b360db9ae5612d9ba4b00009485a735cac67401aaada359b910004310b849556126b6d80cef24aab196db06a3bc92aac6740da941a026b5286809a9468ca4880020208ec34d5a6800002642e78c0009909220008709b734d425a125dcd3519d9bd0d92eff9ad4a760855dffb4a839d018d34d424d636d92934d351968c26f93e0002b0402c00249bf0da839d06b4a0d39ec0008c8322815a50d00e8b00022e0a2a75e28b6523401d160004541b54d68a3b0e4d6ca89400002260d2bd0d54d68a3b0116ce786000524e7860005310e7b0002220b9e1800146173f8d54d68a3b031d6c06e7860005085cc6aa215a28ec0c5b60210d5442b451d828eb00490d54d67851d818b60084355359e14760a3ad801aa9ac13e3b0316806c6aa6b04f8ec1476600d8d54f6f09f1d838e80ab65745b290d01096cde3b0e4698033d096cde3b01134c0652e84b66f1d818b6d801a292e84b66f1d828e805ba81a31a60010020102050001ca4022acdf41a30a382b2060010fc041963acdc90d0000442040001114058d180044501640c0021e8085a63acdd91a351158d060013705c5021a63acde93403260c0026a0a62000268cc20004f8579212432c1772c98300099829880009ccc20004e8699212432c1773a018490c9082ee4d54011a10490c9082e115263260000a4802942092192105c23a00a50824864841718b1b3251c50824864841728e80209218a285dc9a001afc248628a1708a97e12431450b84740002486b932ee4d001359045021652d166c84a04161cec0001138101c262cc25020b011d190300083a02170d315bb143ee359400009082d8000129045cd000025c26340c00288aa0fc8add2000095086500c002920d8ff9375b008a529ed6c02ed21e09d022f14d180cb1579ad814b1579ba08b451a60645a29a6c126ad35b0d81b94d5a04eb654e28d630d538a68074d39a9ee29cdd32060010c810a0459a1adc8a10a19408b346b6000049c1114000097822811669adb356328dd604b025b60000051160000050875bf5812c19db3019beb016836439d6c0ab03ca2196db60397eb03ca229d6d867581142865b6c0567eb0228514e9826c12c0935ce000092231955b1e3a4196cd9987316c78e90a741158a359800021a08191e1ac0935b6c13191e1ac1966cdb34762c8f0d614ef28127146848800095084d4e29a1ac880009308b4d39af492a69c09d9832a20670674d93576702599b0d63d5d9c19d6239dad1a60683cbcda1934c34947979b452db619451cac9a039d0361b2835a2840c3acd8c86800008d820620fc6358d872340000464152820fc6358d87269a800009b083f07e31ac6c045b35404000a22561be0fc6358d818ec6085f07e31ac6c1475b007e0fc63ba6d818b600077c1f8c774db051d6c04c0fc63899d8089ad9a84481f8c7133b03168014903f18c6373b071d9b0064a480f8ccc15e46038b1d0300aa61f8c7133b05166c00d0f54c3f18e26760e3a01d3a14d5276c252e710d601113432a972c2a0e2c46802f2113432a972c2a0e3c4d300bba79089a1954b961507010b18c00469e422686552e58541c0c3a1900a03938053815e0357056358003d70100814d70340003d5016358003d50100001ff80dc1a020af4000f4c04428f14347c300011f81820007a2021f878a3794000047a05e8001e780851e29a000027423e180008ec0c10003cd010b9479ac6b00079602d25320002815934e7947813e480e8324f2b92a33a73ca64faa53b6c0138a322e750e7c30101a4f2bb2633a09445f146b9a2327c3c0004f18c9f0f00013e18c9f0f00013d06327c0c8f02813e14f7915a000004d1000013a1000013b04c8002813a12a7f26e6a0cbc809d054629a1193e1e000278a327c0c8f02813c49b5519ad0334eaa302701a71cd460ce872aa114d6096327c3c0004e8445ae84d600000298ec64f8780009b09675d0813b06358003d605ad9aa7d618419d80d98e7d612c54a74d8b9c70812db06d3e71c20ce832000a04d8596b33e69a054369737c0952464000a05254d2e6f813a32000a04d10320140756020914f37c196054d14f37c29d007b982e81269b636434f982e832db363635cf3e60ba14e8152e968680752e968d025834b4824d54059434b4865480000a4ca98000149026a4834b486740a0c61a5a452d5419a94a08c30a480e70d86084618524008e69728230fe292004742d1281a01da2506815dd1686811dd168d03298a33ffb441268000004c8400004c4132000a04c84e1ffb4432c8000a0565a2587fed114edb3444282fb6580ae7610a08f76cb01423a0253ffbed519346c0087fefb54a5b6d8284003bd8074da617db6d50e76d82a6617db6d5011d032000a04d8595ffdfa98c9a02a1b43ff7ea652a48c800140a4a9a1ec9d2994e9b064001409a208f9d89a530e5b0074f9d89a53011d3600ec9d20a2526b6c01f5fb1348310e5b6c0295fb1348310e74130340698340986a8a02331b08e00012304042d314d54000090820225a66a9308e00012e10123953013ac68180051154128d2587102529c22c6f980052653847c000292253847c000298a53844c8f0140a634b2c38813a0cd9651d9c4196000002923200050293299476710a740d8204a7a38832d86a094f47106740351a28d048e34d3404b4238d025a025708e3419a1cf08e3429d00ebda80d03e0a0524176640d0f05075aaca909b1c835e14000081a0216ab2a426c721b1200045a0630a00045a04050a355952136391a18d060013e1e504caaca909b0226aa03260c002742edf99559521360c5490e9220005243260c0026c34df99559521360c74064c18004c872ef86025b68a800009e2d13aef860676198675dfcc78a76000023e081aa75dfbc4ca75d2880013610ca06222d35503a7100026423ad788884a921d244000a48e9c40009e252d788884e81d388001344a5d78888cb6db36db454e5d788894eb6090cdea2126b2440008882a8365b9bd446580000524037db9bd44a75861c25e6f51296d99868f04b98ea21ce80771d468001c8fa68013931c0712a64c701c4e803bca1a28a064371bc123400002460b1a180048c1048cdc6f0c9aad28904001210423638cdc6f14a9329e000051844c20009708472430cd89e039d54028c619b13c07294f0000292014a18c336278011d014610466c4f0022d8438610466c4f0063a0146084d89e03946a430426c4f0023a3066aadde191ac0dbe6aadde29340c077db5dbc072d8cc1989c3244632b93000a58e814527325641a01a97e54cc05721a052ecbf2a66028c4680011765f9533014a268001e11765f9533014e2ea410002b20d06893c45b2f964c002923b6068b2788b65f2ccc800a58e80606b9f80010781785069835cf637c0020d02c6980041a041870d73f00020b02000105811140635cf637c0020902c69800412040000970809629b28c26c6f98005118494000288ca708b1be60014455634c00207020001038104af09659a9461373d8dff000a4c24e7ae00052653845cf637fc00292e786000525cf637c0020502e7e00040a0439e180014c5c6794b013a373d8df00080c0b9f800101810e465f4d025b6cc8180040204e860004020454cbe9a0ce8009450504b59e5141433ad9d0c0008582266a51ada95d1637c00212092674d5a6aada708b1bcc0026c2e8600041c114ae9a84a900001499530000292d800004c85d1637c0020a093449d3509d6c6206374d465b6db635e2506374d4a730014119a0fa839d077dad424d0d46c96fb5a8cb4000028892996fb5a94edb08891faf34541ce821eadf6b5295649f579a2ee811d18507b83400020102030d6e2a240010f043e635f2800012505120008682266b64a00010b0407915ad800009b0aa000014c4204ef9376d80000511043779013b6c000029203a4978275b708b9ec6fe001261673e0df0008182250b6d6b6e1173d8dfc002442ce7c1be00101058a32cb413a0caf14d6d38000248822435e6b6db063bc35e04eb0d68a3598355a29adb60c71d69adb61471d69bac1b35283584355a8486b608c364355a948d6c630d90d56a526b6d50160f23a95072db6000014901d583c8ea54023adb6c10960f23e951a80c5b6d8ca2583c8fa546a031d0208a7a56406b10531028cce13812bc28440d00007de026358003d78058d3218a03d7804f0f3384e04af0a510680003ed0100007ad008c80280f5a016799c27025785288680003eb0131ac001eac02634c86280f56016799c27025785288d84a80004f875e5585a857a0007d202d851a3880e6717015f05244d83e51f00013a17c540004e8400004d17c540004d205f15000139818a0007ce027c540004f205f132140a04f204ede7101cce2e02be0a58a12a00013610000139000013610000133810000138817a0007ca02000013b81190005027703343e175f150001321258c9f0637d8004ca06327c18df600137818358003e301464f831bec00275028c9f0634c8f62813a81955e29b07ca3e000278c254000278c60f931bec0026303183e4c6fb0009b40c9ac001f080a307c98df60013981460f931a647b1409cc0c1e3af35af8a80009a20000268c64f831bec0026103193e0c6fb0009ac0c1ac001ef80a327c18df60013881464f831a647b1409c40ad23af02612a00013900001390000026f0232000a04de06531c77833acaf8a80009e82f8a800099c0c50003db0133961e29a00002642000004d60464001409ac0a691e6b400004f17c540004e417c540004c60628001eb8099ac348f0275193e0c6fb0009a219c863147833193e0c6fb0009cc60f931bec0026a0c60f931bec0027e0c9ac001e98099c6830d23c19d658c1f2637d8004cc18c1f2637d8004f419358003d10133863e3cd355000013210ce967cf025480000a4a900002788c6f1967cf067400004d1460f931bec00274219d0493e7832ce4a0927cf0a743392be781268672195f3c196866d94c32be78539c2d6fcaf9e14e804519000502620cde535507c540004f84f8990a05027c30a15bdaa4c24a00014907c540004e84f8990a0502743450adedd0cebf2af04a327c18df6001390daa5f957867401e929a006c2da5aa616d2dd18a634c86280fbc04c80280fbc06c50614e18ca6800004c4112b1a6431407da026401407da020000272080000261020ff8da848a000159d31ac001f58080007d602000004fc1097f4609d6db0c9990c501f480a9384000a22ed2c27630cedb029384000a4e66584ec629d355809f436b663a1000052427def8182759b0ceddc60c12db60000026608ffb8c1867433200a03dd0104503a29a180007b602000004f84453a6b7ad8c76a453a04e66009aa29d067418d3218a03d5013200a03d50103da9acc1933218a03d3013b677bd66d0c9990c501e880b7f38ec4e600de7ce3b33af5603154d6639a00009a213939175b66cc2feb380a275b04c28ba6b36122840a25b6d81321450814ce80828c80280f0405b5281a31ac001ff02634c86280ff816b5ab41a2c51a2d6ad0d0f831bb0008c827c18d32362811906345156ea323494000022e08c800a045c185e94a3550726ce00004f18cf00004f10f831bb0008a827c18d32362811506045e94a355008b4c8000a05652ce08bd2946aa031ce08bd294dc6a051d0ce047d2946aa0113401525331823e94a355018a92000014c4c800140a63463047d2946aa031d0031823e94a6675028b6db3608010c11f4a5333a81c7400c608fa529b8d40a2d8a196d3638a74261ac0898d629499ad81a8cfb8ad8000001445ad0f737601439818275b631a6431407b826401407b82080b525adb000013900007a821946d0904e80a5190114d00000026c2d571026b60d32e20409db6009710a76674d8d8717a1825b6d83698fe2f430ce8026f25a6b6013316e4825b360817e2dc90ceb7050d0f95681a0000fd404608f6bea948340001f9808d82b0ec276bf50110d7c680009340b42904000fc405f0a351fc3b09dafd41446be3400049604000092c0904000fbc0400004ba0562d1fc3b09dafd4144d55b3e540004920694228d8e0fe1d84ed7ea0e2a4b67ce800091c0ca7800014614a7800014e119e4703f0d85f4f2802475b35295c6e07e1b0be9e50048b6694f000028c294f0000293943703f0d85f4f2802c75b06371e7e1b0be9e50058b6d823386e3cfc3617d3ca00d1d6c212a00013a1d658fc3617d3ca00916cd29e00005246d25963f0d85f4f2802c740548428fc3617d3ca00916004f6f11404eb66069c451f896cd82871147e275b1941b7d29ad80000264215df7eb5496c00008e40812faf413ad8622f60bd04b606b3f60bd0ceb61a6fd69ad989d79af412db3027bcd7a19d0629478a35b06583c53599511b28f35b6ccc7fb651e04e980c96c8f025b66c372e5b23c19d18c17df69ac6c2aa6bdf04b1b32fe9af7c33a000023608314e00451a3280002320800002420827e82049a3e250001444a803d3f4106599f428000a48275e7a7e8214e8c027a7eaf48a5b00db73e7d5d2039d33009fbe861935b3304d653f7d0c52db6d9b35eab33eba181ce8000044840768ba3402aa7ef60a64d04e4a0008a259d3f7b0552db60d4514611cc662cc050b1d01361e7a8c868026bad879ea52340e52bad879ea526b61ed3218a03cc12a258389dd8e6a8396d88200078827c18d3206c502989f0634c81b140a4be0513bb1cd5008eb60513bb195aa8045b6c66320a277632b55018eb660a277634a55008b6db00c8289dd8d2954063ac07d1e7639aa0e4d6c0b3079d8e6a8045b663da6431407c98cca983cec7354063a094940d01314941a07156552d0d00d5b954848d0296b72a90934000013610000111046a7034dcaa4653213400011e10000014440f34dcaa4a76db1b35b7b4dacca41ce80000268800d372a30aa5b30121ed365030539d1809469b2a91935b60228e34d95494b6c194a38d3655253a001e286b0360d1e68d6001a3cd35b60652469e04b6d98634ec91a7833a95200542b5f400d255801729c002980344ab002e528004002e528004bd0051ee00532c0344ab002e518004002e518004000d2ec004c80a034bb001000347a80056034930157d00a6781a2d8951e007c88025b12a320fa03e44015b12a3c00fbd8017cc1a7c0a00007c78023200a03e3c010000fbc8013c363000089d00be3800089d008b62547801f1a0096c4a8c83e80f8d0056c4a8f003eee004f1b183e4b6255e78026702f8a800099c0c64f82d89579e0099c09c2ad8951e007dd40080007dd4009900050266808001a3ac002682866835c0c00144558c1f35b12af3c0132817cd40004ca05734a8f003ee600662001f730034a68dae06000a480000526307cd6c4abcf004c605f35000131815cd2a3c00fb8801988007dc400800005184c800140a30d23d08c1f35b12af3c0130817cd40004c20425320005028431c4569193e0b625479e00aa2a8e863c4de5cb88099d044004ec13e74510013b045ce8a2002760933ea4e8e021ce835c0c001421258c1f35b12af3c013905f3500013905734a8f003df401988007be80319c5464f82d8951e7802b3aab680c0014c4d0ef39b43204a03de40184e79c04ed01800293d5967013a00252139cd680000531019499c04c2450000acbe5182d8951e7802b3a5b12a320fa03dc4013200a03dc4010789497c1c336c4a8c83e80f6f004c80280f6f0040949a5a8e29d8494000288be5182d8953cf0051154b6254641f407b68026401407b68020f04f25a128494000292f9460b6254f3c014900000a4c64f82d8953cf00524b6254641f407b58026401407b58021404f25a13a16c4a8c83e80f69004c80280f6900402691eb465b61744a8c83e80f6700686409407b38027eba5227b341cec25400027c3ca9140dd64a6c254000274200002742000013705ae0c00137040cd863209427400026c3a566100026a099000140aa34795b0c6433e52cf0c6453a109d00009e24c20004c4179512431914ef195148c32073b7c700011a405e2001f4300241d5f1684c0508e995ae0c001361065d99292680acc20004c84dc72ecc959526610002789900028149a38e5d992b3a04c20004d1e8eabb325a581b928d572602b9d84a80004f1d40c9b32524d084e80004d106e593664aca13a0001390a3964d992b3a06e869b32564d129b12a4f004550166dc2834d992d2d52688008a602cf2c50732602b9dc58bf0e64c0508e835c180027434ab6254641f4079f80264014079f8022c28cd0545cd2a320fa03cf40199902501e7a00b66180026c2df8c5525ae06000a48b9a54641f4079d80333204a03cec016cc30004c868f8c5d006cc30004f1e3f19a848a0001597ca305b12a3cf00567401fef3e301386e2d27c6067404502a4a6a307c96c4a9e780298be2500014c6327c16c4a9e780298ea0000013d05c2394b5183e4b6254f3c01445f128000a23193e0b6254f3c014440000288e8000004ec10d8e2909db2307d16c4a9e780292fa140005247e6e91da46742a0069cd212d800004f1000000a4c43669cd233a6d8f8e00023702268dbb48cb6cd8e549a36ed253b0950000990be5182d89579e009909280784ea5a6c254000278be5182d89579e009e20000278c64f82d89579e009e2002a4f484b6d909d00009a2f94e0b6255e7802689b4b2aa4f48ced8d8fd282993d253a002f9e90935b6c00004520452af9e30aa59805450f1c30539d06b830004c411140000d0ec00466c24a0001445f28c16c4a9e780288aa0366180027c2fd9c5424a0001497ca305b12a79e00a480000526327c16c4a9e7802920366180027434d9c5d00d9860009b0e1f9cd680aa5ab3e70134594f9c0ce8065553e7033b0305354f9c14ec2540002642f9460b6255e78026424a0e5795a53612a00013c5f28c16c4abcf004f1000013c6327c16c4abcf004f10000009d098a5ad6db84e80004d17ca705b12af3c013446a965145a13b6c1653772d19d006fad69adb600008b08294fad096dca8c4a93c011211b6994fad19d002556b4d6d80fb78ada12db6052de2b684e8b62547801fc4025b12a320fa03f8804c10fca486ab050640028120e0100034278004381402f821f9691a1ae0c00131811851724a8f003dae00642001ed70023829bc5e1f840f9422686b830004c20400004c2045c92a3c00f6a801908007b54008000098a02640014098a02ef45e1f840f9462d55ae03000571d497946429e8bc3f081f29475c06000aa2aeb4a320002815a1429e8a4a1f840f94e3f16b96c4a85fc01597c56c4a853c01593e2b625429e00ab0be2b6254640a7d02ac27a53d1786e7081f29c7e2d72d8950bf802aa08f8ad8950a7802b2f8ad8950a7802a427c56c4a8c814fa05485ec53d1787f9383e538e9a8c8000a0571429e8bc3f0be1f29c75c06000aceae307b12a1cf005512e307b12a32073e8154629e0a547c27803ca48fc56c4a853c01593e2b6254640a7d02b314f052a36313c01e52c7595ae03000578795e2001f6c02429e8bc3f1ba1f29c7454ce968c33a64001409c408d82a640501bfd0033099d2414629c80028137811b0317dba908301ce4001409b409b0640501bf90022675213a0539d06c4ded71867e2d72d8950bf802b27c5ae5b12a3205fe8159a99f74f0676d81b834cf898c33a00a14c8002813281f9a32000a04c605aad96455b12a320fa03e4804c80280f9201081a6102cc800140a4b3200050284264000a051c15b12a3c00f8e010000f8e0106112174000027e0b664000a0531320005028a080c7e9544400002860ad8951907d01f0c026401407c300e80f7d6e1800f370513a3d5990002814e15b12a3c00f7e010000f7e010630cac0000288b32000502942b62547801ef4020001ef4023464a1b76cdb67c48f4289d19000502660b60a83d86d64000a05315b12a3c00f6e010000f6e01000005240e7a18275b3007be8512db36c0f8916f7d0aa747ab5b12a3c00f62010000f6201071525600001445ead8951e007af0080007af0081c652ddb36dbb0a1da4274c800281345b005752d6b62547801ea4020001ea40201c5d484e86b830004ec1b145c92a3c00f4e01908007a700f130cd3400002720b558329c84c335ae0c0013705b5c0c0014960d7030005084d3244860274d7060009a82d835c0c0014c4d64ee5812d000002889162772c19c35c0c0014900000a480001bc3002c96277e5114e9ae0c0013e17ab03512a9684b5c18002742c0000288bd0277724b2d29db360c80a0377a006615133a3b4a7400004c85b540ee4d6fad295241ddc95be341ce80366ee4adb0cd072dba3b92b6c3341ceb62d8951907d01e340264014078d00840124f2049a6c6db43aa493c832f58083fd5249e429d9b36da995249acd0a7494a28367728d00000962f8ad89553c012305f16b96c4aafe0091820d6cf769a0000248800009082d70c001210424ecb704a52f8ad89553c012e17c5ae5b12abf8025c21384996e09d0237eed1a0243bee09340a8d27877dc3294df15b12ae9e00a4a537c56c4a8c8e9f40a4a6cf3c3bee29d024e6a7bee29600d0e39b3bae039d0207ded1a00d590f7824d00b4b21ef0cb1a4b4b21ef14e86b860009282a285c284aa34328b9254641f407ce0323204a03e7016c860009182dc644ba68000013216b830004c845c92a320fa03e50191902501f280b6430004841ddb21292f8ad8950a7802b3aab5c06000aa200006e24008000128818097b64256760000dc3801097b6de92d3ae0c001396c000004986065ef7424b4e806c86000910e3d9094935b0086acf642565eb00000124504e5963a8241ced980000dbe801341cb2c730424023acc56018570c6b00002420b65000001208119a05406715b00000a48000009e300bf39badb1b2728800134670aa8b5b6364c20004e6579544413a0011ca69b631714a3b5b6365229476e92800228d3300000258b48114d36121000248c271026b6c6db11adc40813a00398ed1acc0482e470c9adb605f2920b91c52db6c1472920b91c53a1ae180025e0f8a00006d64008c71746b288a036430004b417dc7174d00001321000013e17c56c4a94f004c8406c86000958351118512f593400013c6715b12a53c013c4554b2a2230a67604e980000aca7650cd118553ce00004c8580b2a7e918553a03b59185126b301165ac8c2996606a596b230a6741b21800254329230a24d7ab0224f4918532c0000288b0d49e7a48c2a9d8c2e1d39a4030539d10633f63865f28c5b6c6870c67ec70cbe528eb60a581656f2fcb48d6db6d87a7323597cae4d6deadb6372c7323597ca115117ac000004b1272c7323597ca31db60072c10b91acbe528d27183ad8002903800b6db6c8718e646b2f9462d004655acbe57235b01f0e0cab597ca1135b60458e0cab597ca316dd27183ad80028ff8009b14852c70655acbe528e8eb015e0690e028b62547801fd200bde0d2301400008428022d8951e007f3802f0d2e1650515c0a640501b2100269c6800004aa04000094602d70c00128c04000012aa01320280d8f8010bf14d94f0000288ab08980005084941a2b5c30004a10171237e6a536bb1800292d703000526116b8d800298b5c0c0014c40d70300052c1000024f80b4f38ff0276116b8d800288b5c0c00144406b818002920800012740666a9bf812844c000292000014900000028e0b5c300049b012d5537f067653c0000a63a9941ae06000a28200004990189c799604a53c0000a220000144740000142106b8180028608000125c04f58f32c19d80000298832d634612c29d6035c30004930124cfccb06580d703000528400009220259a67e65853a6a0000024780a8f3e510cba1000051106c7eb1e7ca229d9986afc69b2881ceb6c1b8d18794452db06f21a21651039d94f0000298ea08a0c689684b68080014e195300002889ff30cc6d19e4d2198da53a3512100025f02aadac6d196c2230000ac8000004ba0667d56d63694e0000025b027aafda44d073ad8081443b58da52db01428876b1b4a74000000954090c363b465088c0002b3a03f6a186c7694e1d43068cd073a3c2b5c300049e040e3508b0000998262f8ab62547801f5a0080007d680200037230010cd5432c26c00026209734a8f003eac010df745524000005085ae06000a10c26c00027c25cd2a3c00fa900451ee8ba0073b74d680df3bae809db6012ebae819d084d80004f1072b74d6872100025e0b75eaba026dea968819d1b03ef729a6ad8281776b5c06000ace812826e09c5c12a3c00f95004728212b46746c025bee096c1264b7dc33b08b000099092805929a109b00009e22546acb5a109b00009a22f668c82736db366b86000910b84e99a3219d0093d969a0129aa76412c0290af0116a3039d110519829901406af4008e3445914b0a1b0b059a000027c2000026e0c22c00026e0800004d204000004f204b6c2230000a9092800004ce0408b85db9a000099821ece00004d855a68f3cdd81b154f013b613934f013b6f400004d101d121a6edb0a3811a04e92c22c00026420585534534da68000278811e68ada680002688d1eacd376c0f6c9a02769462825629bab0000098820958ac0000288800009909b5beed566ea999ac09d1b0751ab359b61b1ea28eb0274d8790ab34d6ccd131c35832db6db6c1b7498e1ac29d84580004d8594022aa2534aa1360001321043512a93089800052509b00009e20a6a25d21360001344327516b6db00001396d8374ce2209d6cd6c4a8f003d2c0100e68b4d6ccdb4c4d1728865b336dd2268b94433adbe548800092821b9694d6d800009d092a4400048c11bb7d8da32a626832f6fb1b4a767a000025c2412b6f8d19a0e766c095b642b46680475b66c26da6bec6d296cdb634b1cd37e44d073a013df6368c9a6d82427bec6d2966cdb065e09ff226839d022878d6c00004b8410a78a6b60000254204a90cf35bd84460001545500000a6206584f013b0482000910a4b0961819d8718600023180852c26810674d818612d096db3609b4c30968ceb60caa8946b6032fba2d35b305b7b22096deb363a596dec886766094bc36c3c9b473ad96c4a8f003c5c01011ad68d18cb92547801e2a0083f3a3b424d36c0053a3b4658c65c92a3c00f110044d429d1da33a35c30004a206214320280d2580116fd0a24681e2b64300049e04fcf9bf429934e50000013d05b2180024d02ddbe6fd0aa5088c0002b3a5b12a3c00f090040003c2401d4000d9fc0040adbe6fa0a73ae030005674b82547801e0e008cad8e5f7d050476cd812cada69df7d050c674c000056740000298aa041611fed11d84460001590157a87e4cc578fc9d6c35329fa88ade800000511000005085a8d1376d8116d8d1013ad8558bd135b00001188109373a4dd0270000268988d135b00bdfa28809d034514d21130000a63a96c4a8f003f6804000366300108a2b61430000a225d12a3c00fd6010dcf629b0a18000524195f45013a35413919044a048840000910b84deed6d703000524136ba4641d2812c5ae1800258b4a235b8274609b5d2320e940922d70c001245a794f704b63604b4dca7b8674015251b4a018b026aa52126800009b0c22c00026c200000098824794d54a4a5adb9a000099082ad657a729b504839db6c0ad4f4e536a09008ec0bd3b6eda8240239b6d821f4f57b6a09008e804d443291935b6c03d394d88c120e5b6c194a729b118241ce809bb9da464d6d809c394db8ea41cb6d812a51ca6dc752011d0e0a0000d8ec00412a2e868d70c00127817851714a8f003e180436c68d70c0012681000024d022e2951e007c100850bb345296293518755d46c36168425483434dd21505375c06000acec040020a8099901376013c241027435c0c0014616520f15ae030005674548d0f37606b703485684eb80c00159d0c80a037a40106848144e01a4a8c299d6d8c0800c59adb6036be419604e82a1af195496b8180029228f197403538dadb18201e53182740000488581b723a29a6b86000962c0db58e99d025245b41b27c74ce8339b6db66af8e98b2229d3363aab1468072e067ac093466a4067ac0966000014474322819eb0676db085033c61c53a1830671d1865b1b344c1c0ce3a314ec323466d4271c18011d6c06660ce6ba0c9ad80db7e74ebac52d98368af9d3596039d0c503411b2d0d000011105ae30004441002365a3412835a6459049a000004f16b830004f107ba64590cb5c06000ace812ee9916453b601c49574c8acd073a01e30a2c864d0631be30a2c8a5b60370add1051c81ce8008aa1824346022a86091a63064b915430c9ad987199ae4550c52cc61cd3a5c8aa18a741152834090500035d700102a50d1ae18002450250a03514115091a35c300048604000090c08145bb8a08a8c9a05794838f714115297c16c4a86780292f82d8950cf0052847c086b8a10a873a007c1ae2c4f2a1cb418c35c589e540465360000567454368c35c53a4f2a063b14630d714e93ca828ed806e23f8d714f915031d018d71666950e598435c599a54047400d90c0012e135f4115093400d90c0012a125b2fa08a8ca988d7018002b3a0c80a036040112cbe822a539a2114524d984839c16ca2926cc3d92031d600f92aa99ae852d80524aaa66ba14e80116e346129a1d514d631f05b12a33c013c4d10fd5358c000013474dcefaa02700e8dfc51827460f7e569a36195fbd2825b3295fbd28275b00c8e8a35b0352c4e9a6b36db1361c5d025b6db19bb18717419d6cdb631cd4849ad98a9a08f1cd48cb6cc7c16c4a867802926833c78e6a4a75b3023c77ee9296cd984c3868aed8e0808e8106fd43403e069ae3f646a94071869ae3fa4d000004d840610c39dc0fb9682a633821873481af8c74670430e65061af94740c870430e691f35f28e70430e6506f9af9c7403318733bc0fb935806850c399de07c22c0d671430e67781f18e06e90c131e74c13079478b1d148146781a00007a7008c80280f4e0178340c800a045d01741561a35c3000484111510a0828db1a35c30004b8400009708000093c0800012f8119000a04be07668ab5c0c0014444a36430004a853de454a7800014994daec6000a4a53c0000a6236630004985274fe4dd00d98c00122137a99e6a936bb18002860836630004b13d349e0274935d300049194000124432f926b6630004a4da7bc9013a110a32001409440e5628d394a28765629a12800009d0800004cc11a7ab35ae06000a626814a7ab02759c1ca7992219f2000f12013cc82280f120162ca781ce19d001bab9e6a8eae79ba0542acd3401adb0d604a96d86b0274023aacd345459ddac095010002926d7ceed60ceb1b0c80280fdc041901406858028108aed60cb1b00003f501000068480262bc22bb5853a032314680364629a01aba335a02a320002815469a55d18133a600002b33a19180140ac9f9411a3f0840023a018a9c63f0840023b8254e31f8420031d8006e1463f0840063a35c300049859464005023608000dee011c6806c86000910a7668036430004b1dec56b80c00159d152fb3729eac09d6c0705a51a09450d12d093404c20004f14b6a1a25a32d01308001345a9d4344b4a76001c1a87106839d6c000d1fd68c9a3603e1a3fad296c0137c71f86839d000006dd0098fb50d000006db00dc2956f7a346b830004e419140000255020adef4d8c98000288aa32845366180026e0b77759d89464c00014900000a48000014216b81800284200000a709b30c00135069bbacec4e806cc30004cc1caf759d9969b6000002620b852af759da9d80c2956a52c1b1ce806cc30004e871fdd67665a0000009b0bc5e7f759da9f3f6dbc3639d00c4f759d99680476a4f759da9c0e62ab3b53ad928a2872f56f624d6c00004f11f030001330439e2c9484b60000268e800002620853e2c948cec00004e47c0c0004f8451629855233adea059caa424d6df0300013440b1ce55232db1cc20004e4993e39caa4a75b059be2a91935b039e6f8aa4a5b06390a69be3029008e804dbda424d6c0e58b6f69196b60759f16ded253b60453a2d9d241ce801a4551a01079174d0f80c000511541ab846780a25f06b87800292d7030005240d703000511697633c0533485000223080086011ce9c14cb400475918532d01e1d8eb230aa6907bbc001116c006707bbc001116c006507bbc001116c006307bbc001116c004049c68c299d0ccfbd03408cfbd0685055e0a1b41c4cf66434000088602d7180022180800011b40457dc3119d8e468162cc28d027dc3119d81134000001390400004e2054b0209f70c46760c537816b80c00159d1a928209f70c467614674c000056740000050842a640501a1c02e050413ee1c97cec38d310d320280d0a010a0bc4f70c81d2b0123b36d2240008dc0a4ca0827dc3119a8a38ec1a82092ae1101250a123a0d41b155f6a888dd6aa3e09db0116d4431f0ce813100013c66200027e09fc7afb58db48900022b0292e678f82760b98e1cf867406599ca68d952240008940a506b3b5b464c00014924400088c0a369349c13a3610d7f3825866ca4d7f38674d8948900023a0a503df69a6d19600009e24880011b051a883be0969b000009a2448001190527441df0cec36693c76877c53a6c27e3be0934c33622fc77c32d86a545f8ef867403c65340251a91636a98b6da8918276d00d6d47f4619a400005253d2a3fa30ce80a58a46096c61bad2c537aca740a3450d2450085320280d2c05a068a34000024e0994000012f04c80a03490109e268126b61950000125050cf4f134196c336d9f73d3c4d0a75b00000121059e9e32ce296db30000013941b9f388a380e74d400000928215c49654949ad8c00002689a946b1272241cb6c73100013963d9a35893912011d6cc0d624ff2483934d8d8f6b127f924022ccdb6291ddac49fe49018e860131be091a180ae24c6f8a4d6cd82dc6b1246f81cb66cc51c6b1246f81ce9b05c27d051234d9884fa0a24d6605589f414cb6d80f5fac4fa0aa740b86806b8d01734012b8a34f22a988000051416c43e4dd868368591f04e15b647c33a06b08b3b5ae030005674368512704ed806d61ba89386755361a711077c1294f00002926c34ace883be19d3607b2d61df0cb612996b0ef8a740195636b60d1ac2a9182761cb579013a2558017f48008005fd20021d802a7ed1c480688e80533c06fd80a16c4a9e00746c009a606be0003fe40117c0a0003a32005e0d840007fb8020001fee00873d6c4ab780217402b6254f003a2e005e1b07ba2b6255ef004bc17414000978308b9eb6255ef004bc1f156c4a9e007454008000e8a8010003431001120518d041ee92d8957bc012d05d2500025a0ae4953c00e8980191000e89801114ddc8a6820f7496c4abde009582e9280012b05724a9e00744400c8800744400800009f092bb915a0000051861173d6c4a8f78028c2a947cee4da400005086908b9eb62557bc014219d300001592717efc813b9b79027402a13c2b93549845cf5b12a3de00a48a385726c28e92e6957bc012e1845d25cd2af78025c283dd25cd2af78025c2418e92e6957bc012e11389fea264a5a107ba4b6255ef004a85d250002542612e4d340422e7ad8951ef005084948c25c9a845cf5b12a3de00a62000014c759f13c813f114000565d183d6c4a87bc0159d39eb6255bc0108601000084300870ee32790679eb6255bc010820100008410083b8c964f8a6929a9001294a624004a4e94d4800949729a90012939498b25810e5a00001fae00b880073dc008c2a60ade9468488003f54019146e227ad34a5244001fa600800009b826227ad7c4500015968000123405cf5b12ade00837008d5a11227a13ae7ad8956f0041a8045422bd0fa33b0c888af429d253f114000565a00004870173d6c4ab78020c40202244dc299db30cd0115e8770aa75b6a09c04f3d096800002888046813cf467198e7ad8956f00414804205708279e94e8cc73d6c4ab780209c021001046bd196d83e41046bd29d02961ee1c32680216b2c3dc38a5a014e5963b8381ce6660d070ce58ee0e008e98a058af18d000024209f1a0002420800000948233653c0000a63abe25000146165035631529e000051100000a22f894000508400002842d04e719b87d0a00029884af2b8b0275b3043e99ad89400012c43e4f4c04eb603e3400049134c79ad80dab74c7813a003a28d3308a3a29ac6cd976c9d35b6d9b6dc356c9d027401154692f281f22a9a0000278800009d0be2a000278823522eb6ce68000268cc80004d846d24ba80a27304957740533a083c8ba6b3606a94f0144b36614529e0289d020d22e9adb30539a0289636c3c867340533a2280f80e1b46800012e17c680009708113dc18619344a0000950aa0967634f70618a53800024c329e00005244a7800014c65921a7703181ce81464940b702b94a780001493d4864940b702847466d8188d3d82dc0ae5b6666d9f7c69ec16e0508e812d0ab92b23402436855c9693401a1413416e0572c68ce4003dbc01114e282682dc0a11d039eb6255bc0104c04000209809a28c68108b9eb6254f7802720c8a6e7e29a1ca422e7ad8953de009b82000026e0b3b7e6a942f88a0002b2e8c1eb62543de00ace82a7197bfc09a3083465ed15a1983dd15b12a1ef00565d00a0005661173d6c4a87bc0159d012f68968ceb6036ac24bdda8ed29db01a04ad9a066839b2af1a25a53af8940005117460f5b12a3de00a22a8076b4dfc097c4a000292e8c1eb62547bc014900000a4c22e7ad8951ef005240535a6fe04e80d859cdfc1966dbe0003d54010e716737f0a67248008640a1248008640a410010c812e490010c817177e4b02526be340004b4125d140003d44014850d31546bdd18780012b05d050002560800012c610001e9e00ba0a00048e04358922e9a422e7ad8957bc01245d050002520800012905f0001e9a00c22e7ad8957bc0122810d539202897ba30f00024e0c22e7ad8957bc01297c68000938318000f4b0060f7456c4abde0090c086c8e7240533a3280007a48020c745d1a3a0a000488610001e8e00840870289346910007a28032080025890e7043814cb5d0500025c200004b85f0001e8600c22e7ad8957bc012b0435533920299845cf5b12af780252f8000f410042a677e902a9d1976582891ac3845cf5b12af78024a08e28aed1049ac383dd15b12af78024608dea115da2197a1c22e7ad8957bc0121046698457688a761b1e482182da2073a708000f3500422f79468e30001e660084263ded34540003cc401000024420cb1af04a53845cf5b12afde00a4be0003cbc01845cf5b12af78025882fcb1af0ceb1c22e7ad8957bc0124432c67510cb6309a1d19d4433b174800794802f74800794802064946908000f2700435054969ba92748007928021b27142412a400005113610001e4600854ce284867634274001e42008b94ce1811229d1820e7142432c1c21ce2848a740003c6c011740ab6254f003876005eafca4834060a038150259abf2d21b6280000110405615e8f70ac2af94223400009482f8300012904000008fc0800012481431ee15855f28c4d1f018000a109284440011e81115d4618f70ac2af94a2f80c00053100000a63a11100047604000029c2ad0c31ee15855f29c7e018000ace96c4a9e0070bc008000da58010d0cf1bb86c01479491d816f4a9e0070b4008b433c6ee1d340a3ca58e811100046a0546e94f70ac2af94e2d9eb0000e14801000368a00551a19a5770d8028f2923b66c095a19a5770e9a051e52c70d8678686e94f70ac2a28e3a00830c74b42b0abe538b60000f01007431d0c31e746c01479491d83a1863ce8e8d051e52c7400001138121628d1b088800225023a2c5346c22200088c092dda2cd6c000014c5a5b12a7801c17002000382e004a896d1604ec30c4b6b16433b330204b6a512b3a66db0ca1165812cdb63a28459604e80a928d01ca35525340000009d0eab44a5af8060002b3a5b12a7801c07002000380e00412a22909d980739610b8e929d36c2220008d0a73b54a4259a46c7daa523382c68d2a9494e814b94b4d6d8444001144e9cae5212db611100046549cae5213af860002250250a04b4a1aa29f1c000446040fa4e6b4246800012305f0600024609f1c00044204147849cd6949a1f018000a22a96c4a9e00778802000361a004940c709330d072d81f418000a49744a9e0077780223246384998680475b02de953c00eed004431c249c59a0116c01c8218e124e2cd018e85407818e12660e0508a92f80c0005240a018e12660e0508e8000c70933f87028c5b660a1f18e1267f0e0528e9f1c000478428a4e6b464686c00035f6007507d95330d0726b0cdb33556c4d619b66e955b1375b3e180008e2646190008e2858974d6d800022882914584a4b6c000119314228b0949d3140f6943518000444106c0fdb41235800023c2c36a61fb6824d6d6300008d0841c1fb6865b00004585b46dce383f6d14edb636d871c1957680e75b02a0e056825b344a4702b433b6c6c19927ae102b01ceb37a1dad0d36c3e2b70da191a6db18adc36864d6c30a81c2b70da296d8cd8cd1270bb09a039d6db06cc1c2ec2380572db60dba070bb08e015cea4283e15e73c5d0d000044e05f0c00044e04000008f409cf17468f8180009b0b296c4a9e007578020003abc0138a077c9c29935507ccc0004c84b9a54f003ab40111a38ef938552a4c64c00014907ccc0004f12e6953c00eab004528e3be4e154e83e660002689734a9e007548022f4e7f81c14e5b0043ba73fc0e0a08eb660721f357385526b6d5810479858e0a72a22346050479858e0a08d047987ece0a18e800003fd0183a4003fd010d3fc28b229508003fb01228497c1472073a1281e138974d000004f17c0c0004f10096709494c80004d1d1492cb384acc9457e70969d005fce2524d62139000fbc044653fce25655d3fce25a740458a1a36b6254f003a24010001d12008940b1468cd8462d1669adb66db6db415a5812db6db1b72d382b4b06746073292e8d18601a512926b3354dcdc61a512b2cce53c0000a49b94b630d28969d18dc62fb28969666676d0c5e8a00ae7402b4a1b4a03e2d28d000024c2f83000126102272d69adb564800048841391ce5a12db94f000029334000258825678e72d19d6c0918ef968cb6c0e93c63be5a53a080cb5a35b6071865a126b360790c61968cb6d81aeb8630cb4a740000d3d80158512e2e83401130d00e2a634094e57aa629a073d6c4a86f004f11cf5b12a1bc013a1733f4cd6800004d1000004d854efa602760224efc6bc33a1ee9000f88103b1292d341ee9000f7810a1242412a3a4003da046e8e1242433a043d0da681f0001e9020cdf3c1dd997c00079c0851be783bb33a008008a343128632c09a6b0ce7ad8950de009e2194a5810258600001344d33ca581067063e4f296f4314eb1825b724126b1b1b252db9219636ca494b6e486740f92a83407355112921a004106155112d2342502d842ac402b934000009e20456c2156201422d19c56c21552070a51db010a715b0dc93e38528eb022b610aa74805089ad810696c2154e900a316c09a89b08553a4028c7471029faaf6240d0b62547801fbc0260b3eabda9068e82800068e400f20a30d01714a9e0070d80312001c3600fc29b63405c52a7801c3200c480070c80200004ba05a17668000026b02f82d8950cf00508497956c4a8f003f38040003f3804b15a34d205f05b12a19e00a62000014c400002943ab62547801f94020001f9402000005241012177adb6df7ca5bb36007be2909d06b62547801f7c020001f7c023145f2b69bfa95f6c3d23e09d04ab62547801f64020001f64034a2195af82d895067802a8ab402000a62dd150db402000a238f140609c28a0304eb66c01952d6d9b0f490cd213a000009882f82d8950cf00508496956c4a8f003e68040003e68041155a3e0b625419e00aa2a89c8645d94df05b12a6cf0056653600005644af6380a2606fc0a275b6c040328badb6303edc64144eb60081f62eb6db00f531e8513a03284e3a29a000000990be0b625467802642302d9d025bd0194a0b67419d834ca0b62c88a76db6709416cb8154e81949d34d1b076071a5d06598064000502ba099c1c697429d0144973469b2d8951e007ab0080007ab0094ae024b9a69bd4b62547801ea4020001ea402000009b08044ae04be0b625419e00ace9125044ae0cf257632570a740043044a60c32c6db674f411298314e804a4d2510289340000013c5f05b12a33c013c559128814cb7a025644a20553b66cdb6412b22666c04a08e85949440a64d1b075ce525102a9636c261d314978012823a6281ade94340000888206ce2f5a3400008f08941831e2f464d000011a1464f82d89579e009e20df063c5e94a327c16c4abcf004d1000013441a6477c2344741ccef846887b4023a00d018c15fe949a010608c11ee8396d8036828608c11ee804740e8bd6868068fa2f424680df45e849a00d473e8bd19726b0457e2741ce8014284aa1a07c16c4a99e009483229b7b92e8d1ca3e0b6254cf0049c1000024e0af725d35b5409ca10004e849675b6e2525b94f000029204c10004d8653c0000a632c70c936e014e75b0260800264329e00005119518a336e014e5b000009e2d81a0a431466dc02823a00a3566db805396c03a9c3566db8050475b00ebbae05126b6db08e9775c0a65adb6c34f2eeb8154ed829c11aeb80539d0a38ab814c8d6c075a4715702a935b1b11c52472dc029cb5b1b18e292396e01411d829c1192396e01431d6c1615c61adc8a000008a408c6b64af9440cd14d36f82d89519e009e2df05b12a33c013a10f49e69ade800009a2c00004d8419e73404ed813cfe9e0ceb606b777b4d36c0a5d5e096cc260d3abc13ad80000910819f2b4d6cc1e659d2825bd014cb3a50ceccc7e997da6514e99284944a359be0b6254cf004b10a7fd169adb36d96e5fc8825b6cdb664a65fc886740ed168d60312f6ec76949adb6c78a2b6e8cd072d81cc3c2b6e8cd073ad98a061adb6dbb5628d6db6d9b14ab34d6d92b6da4b4d604b6deb5440cb2d35833b6c0d32cb4f778a76d800011c40965a454a29d6db6c4e28e174141ce5b6db6531470ba0a0e73ad942544a1adbe0b62559e00890853768b46b66db2e8dd220935b66db31cb1ba4432db6db36df279637488a743b45a1adb1ffba88246b6d997f7510c9adb1864315f7461a396d8c744315f7461a39d078eafcac81a00006a580201da2abe5720d02e0953c00e6811162b0ed155f28c4340b8254f003960430aa74561da2abe5288d06289158474561da2abe5389a000004c41d4656bf08e0ac6c0851e52453e1d00000a22000005085b9e11c158d810a3ca58edb00b9e11c1488d810a3ca68e80abf08e0ac4640851e52c585e73c2382b1190214794d1d6db60683b178c42d472f486d8bc6216a04760460db0f3c6216a0c74063c2885d549ad984de838510b51cb6db01a135d070a216a047400ca92470baa9340174249385a8e5b6cc1a82574249385a811d8095d09272d16a0c746d8664d2885d548d630c9817894a216a044d636c6ca0bc4a510b5062db6c0cc42282f129442d428e833c0685e05781a1082ac1a26149051b438a1a38a000046204000111c04a1c51a4a394946200092826d0e29a000027888cb00004e849040012304ddc439a9a26800004d849462000908259f10e04c82000970a94d463813a04a310004a85668734d0241000498563343812d678cd0e0ce908e00012c429f0e69a04820009226a89f1c094233c800252a644f8e04e831436830e68d194000048411411c18e0c9a00002642014608e0c70a5e80aa705859b030e2c09a66a2cdd00d0f8b34d010134f960cb61b00007830084094134f9614e829b1668d00f4d8b34d008144d960cb00366c144d9614e81418a1a01a8314680a0c5355a5006a0c552653c0000a3080363a066e8056f7066a53c0000a4d9770604e80bdf61812c1b6db6653f7d860ce80369e0cd53c78302741008a1a00d008a34020114d569401a01154994f000028c200d4f809ba0159e409a94f000029325e40813a0277e8204b6c027efd0419d006b4409a87910204e8050a7068a2800010181186811100044c16c1a74d1a1944440011106526ba049a00000990aa000004785c23a4d74194f100000a4b9e1800149000002343411d26ba0ce8008e936fb452db303574649af34073a0000011c4373a69a0106deee812c6d8495edeee833a0149434c0e949469b025252d35b3150f11d25212d98e78600052438c31d25233ad80231c869196c082086380410739dd140e22a8340002160b9f80010b04013d82890d6dcfc0008482e50f09ec1448d6c00020e09cf300025421c4313d829935b55cfc0008282000024c204a189ec154b600001490000818273cc00091080314313b014e75b63262862629014e5b6d351ac50c4c5202823acbc8c4c5202863ad804ea282991ad8400c4ea282a935b613650c4d45029cb5b601628626a281411db04528a189a8a050c740086e56a29c835b0521f421b95982514435b031d1e845c0a302a12235b0651f0e8f422e0518150d135b61641f0e8f422e0518150f16db603aa920f8747a11707a98150187416068b8286cc1aa85000041501130d01428678d00000121811c579a000004d41253947315bd15230900045a04d45799bb3118480022b024a82c409f8600022902095ac3813a006494b5b6cd38c24001128144c648a4276018eb3aa46746c000110810202d22eb600008f820d11da0289db607e8c515f62a9d6c0990ca6b635237436b66c000117041a832ee0609d80cbb8cd233ad81b35040c12d8c526a0818274072ca34045965341aaaf4b6b6cda718480022428b96f0b04ec60e5cdd9619d36c041597108c2c0e5b603e6d65c4230b00474714366d286a9400008a8226d28d000024c202cbb5a6b7a80f5d956825b00000a221ab8bb2ad0ce18c4b4655a29a4f000094ca780004a6680004a4307f86b432d60aceed68d6619276d049ad86188c93b6865b618787c649db453a10ced6868119dad1ad80f05336824d030c5a299b432d834df6299b433a0994a0d01a6528681329469298c94db95a6c65800027898c8d96d4a096800009a26324f2da9433b36d8f278c1b528a7409192941269822cb192dd6a96329a58c96eb54ef880a336ed571640356c4abc00def004b6254647d01bde00b61f3b6ab172036e814000ded004640501bda00b3e76d562e40d7c0007db00b5f8001f6c02b6255e006f58025b12a323e80deb0059f3b6ab1720d012ac00bd3801000bd3801320028118818853868058a6d8d000000252099000a04a41d9a19000a049c17b9b05b12a1fe00a22d7850005117c1ae5b12a1fe00a22aad895191f406f1802640501bc600800008ac0a079152505ee6c16c4a8c81ff40a4b5e64050a0525f06b96c4a8c81ff40a499000281495b12af003784010003784010c800a045204c23fc9ba19000a048c116c4a8c8fa0377c01320280ddf005a84f296b4ba254647d01bba00d0c84a0377401a19100a048417f3cf1484ebe9c001f2c02c69e78a46740940c800a0442041e230a25aaa8100014c54400375c013b26788c299db1e99e230aa68100014931a99e230aa743669909406e88020a9cc614cb67a001b9e008baa9cc6154e8064228d3a050002642d83dcb62547f8026424ab6254647d01b96009901406e5802000011305a108a69d0280013c5b07b96c4a8ff004f1000013c5f06b96c4a8ff004f15b12a323e80dc9004c80a037240100000888220a135d00a000565b07b96c4a83fc0159d00db2828409d2a67809d0b6254647d01b86009901406e180205d86d345401b413a0c12a49af0a000a480a504e8304e998ca8dee830cb60d8f51bdd0629d00d850dd435d050002520b60f72d8953fc012906455b12af0036dc0100036dc01000011c81680651b9235d0500024e0b60f72d8953fc01270400009382f835cb6254ff0049c15b12af0036d40100036d401000011b8108c60ca37a4d1d014000a22d83dcb62543fc0144550e56c8c4609405dcba028001496c1ee5b12a1fe00a480000525f06b96c4a87f802920000014a1a48c4609405dce8048c6ad09405c22f5c20003ce8055741400097094774635684a02e31dc20003cd805d050002542574635685f502e51d1b0f7e671419db6083af338a14e801239f35d00a000565b07b96c4a83fc0159d0376e39f0270b88e7c19d16c4abc00d9f004000d9f0040000884088e51a08a2e4957801b3a00c9000d9d00645858e534ca000013e11724abc00d9b00648006cd802000026e0d668ed4e85ad7828002b8ea0001e2402b7255e006cc80232e60e09db661b072da14386766ded8068002b2295b2228714ec3e0003c180420a5c5b9238a74d96e4abc00d91004672c1c12d8d48000139195d9cb070ce8424c4a9f003fd0140e8ed358cc0eeb1c1c12d8d1091d6383867048cf6c70714e80be63b4d666079cf21c12d9b660da3e790e19d65715afc000fbc05a17a14718aa1ad7a8002242e6c1fe000890800022a0be0003ed016bd400115816bd40011d81199ab81448d0000471000044c174280011c5afc000fac040001148100004720426ae6ae05526b5ea0008a2e6c1fe0008a200008882f8000fa405af500044e05af500046e045f6ddb700a72f835cb6255fe008f0b9b07f800232e850002320001f380be0d72d8957f8022502f835cb6255fe008d408c52fb6edb8050475ee6c16c4abfc0119816e61404545d0d60000f8c04c790d1140a64699f0001f08098e4b087128053934c7c9ae5b12aff004718498953e007be02cd74a584389402822d35f8001ee8080002360800022b02058a584389402863b1bdcd82d8957f802320896297748e2500a28ebdcd82d8957f8022702d7a80022702f835cb6255fe0089c09c280da50da500003d7017c1ae5b12aff0045417c1ae5b12aff0044a048167b5a35d0500024c2420003d5017b9b05b12aff0044c17b9b05b12aff004460473b73b412680001221540000f4c05f06b96c4abfc011105f06b96c4abfc0110810cf6e76865d0500025880000292840007a202f7360b6255fe008f0bdcd82d8957f8023e08a19edced14eb7414000922d83dcb6254ff004910000248be0d72d8953fc01245ee6c56c4abfc011d05b15000474124a7b537ed14b6e828001296c1ee5b12a7f8025200004a5f06b96c4a9fe0094bdcd8ad8957f802360b62a0008d82514f6a6fda29d1ee6c56c4abfc011905b15000464142f3b412346604e5e76864d1982dce5e768a599b3434b672e6680e760b6e80078602b6a800786020af286ae2d54004785ee6c16c4abfc011e16bd40011e17c1ae5b12aff00478403daf68d1f0001ff02d7a800234248afdaf0937522b6e8007f40ae2d5400458493c57ed78ca90000144747c0007ec0b5ea000890869c57ed794ed86f9d0007e408d1219b7d87839d61843c57ed794b0c410e2bec3c1ceb6f8000f981f146cb4a1ad98af8000f881000047411012d68d740a0004d8400009082cad7e0007bc0842096849ad8e994000990ead7cf8003da0488fc20968cb63a65000278800005116be7c001eb03a98bf0825a53b6d84c89350820d07349d00012216dd3280013940db8412d296b660f61751da326b60000f1816bddc001e3020961751da52db30981d0ba8ed29d1be34001fe08d02fed091a1b63f9417f68c9adb336dc64b282fed296db1e88071430549108dbca01c68ed809c50c152442361d6801a3ad926611dff51718868d7e000798204a4cc23bfea2e711adb622b0a9261377940389135b6f515961524c26ef2807162db1ad7cb8003e8484a5961524c26ef28071a3b6c4a586e1524c26ef28071e3ac152eb2c3ae9309bbca01c68b6129b5717f5400524f6e5961d74984dde500e3c742b2443ae9309bbca01c78b00b9cb2443ae9309bbca01c043ab6255e006888025b12a323e80d11005c550340956005b34008005b340099002810140450531541a00e14d62a8680000044a04c800a044a06c551a190014088c0b5eb62542f8026609298ab6254647d01a1200990140684802000043e050069174d0000110816bd6c4a8c817e813104c8002813c4c80028131056c4abc00d07004000d0700432005021d026279a028964005023e0b5eb62542f8027c20000268800009f0ad895191f40682802640501a0a009a00010d810a4f340533b6cd6c4a85f004e86608002742b9a54647d01a0600ccc84a0340c013ad27a60274000046c16bd6c4a8c817e8136132000a04d840c8014085c0989e7a1449a19001408c82b6254647d01bfc02640501bfc02a82679e85328b82d7ad8951902fd0278990005027881900281098100000a488533cf42a9d0c0d899e06096c14899e0609d000011104ca00037b80432005020d026349185126800008f0800004c840006f50086400a041605529d24614cb2002811a12d895191f406f3009901406f3008000029212a74918553adb361493a4a425b66d8a24e92909d0c800a047100163b18532686133220281145b4f2c7630aa5800008c8000dd20107cf0a2bbb11718e80a08e372435b00eb78238dd91ac45602c778238de9342a4ab6254647d01b8402640501b8402000020e0b40c33c1381772a4800005316bd6c4a82f80292b6254647d01b7c02640501b7c02000020a0d00c33c1381773a0b6254647d01b7402640501b740200c33c1f9c1708b63328642501b6c027cf186783f382e31d0b6254647d01b6402640501b64020186783b2c2e116c7ad744a8c8fa036b8068642501b5c027af186783b2c2e31d8190028106107bc619e0ecb0b94740b6254647d01b4c02640501b4c02000040850061ac13817726816c4a8c8fa0368804c80a036880400004310d186b04e05c22de81cca68c3582702e31d8190028109029a1086b04e05ca3a0210518352145055b12af00364804000d9201000020f80b47d286800022702000088602d7ad8952f8022702b6255e006c7008001b1c02000041d0108feb4694a62868ad70c7e824d000004d8400004c416bd6c4a85f004d84000004ec179c31fa196e32300005675af5b12a17c013215756bd6c4a97c0110811e25ce18fd14ec6d86a2a6ba46e80e76d800008e82449530432d1039db6c000046c11a8a98219a3c1ce8070a28fa1934d9b6bd6c4a97c01170448ce1451f452d9b6d7ad8952f8022a09419c28a3e8a740a14cff43269b6ab5eb6254be00888224670a67fa2966daf5b12a0be00a4b0000478451fcc14dfd01ceb6d7ad8952f802342130537ad103966c6247e60a6f5a2008e801a21bf049a360758510df865eb05ae14437e29cc5c52af0035180628006a300b93ac37557e29d2d8957801a84020006a1008000217023194341140034f805be6328d18a1140034e805cc653400004c4112d2ade957801a6c024558dad8000028c3aa8808552304ecc085511443380000053102154cef19d6c080485c6096cc140485c609d6c096131825b9eb6ba00224203e584c619d1b6124bc6d35b6303a045a304b1b6c4c5a2d182756c4abc00d0a01000342804000216091ca1a08a5c52af003418062800683009f8e51adb0112394d6d812919a3b5b6d02ad92da0a38676c092d60428e29db0092f6c451c53a03dfb0e096c06c8f7ec9e653a007b2c768d63065943864d6d836460cb28714b6d852460cb28714eb5eb62557c0102405a14905022a835b6c16c4aaf8020380c0800203808ef0d722b6c16c4aaf8020280c0800202808f1adb25e50000806023c5314d36daf5b12a17c013c5af5b12a17c013a16bd6c4aaf80200808d47699adbd0000134400004d8400021f020a5d4c04edb052ecab433ad8c820545a69b600010c81042088825b632603022209d6c00009108000212085197b4d6d8c697e32f096de813bf1978ced8c6a77ca3ab8bb9d32509068a359af5b12a2f80258b0a5f8d34d6cdb66b73fe6812db36d9b2573fe6833a0257745a34043768824d6c230dda2196db6c6a10c336c85dcebe5128e506b6bd6c4aaf802142c524f2382435b6c6b818c9e47148d6db63630823272381c9adb6db6db61410464e470045b6f5b1b38a082327238063b6c2714104bd4e470147413131da0d60dbc91c321ac02edaf24e07235b6c67e5db5e49c01135b6cd38ac89cb41cb6deb639051c5644e5a0119468f835dfc0014f06519be0d77f00053c194df06bb780029e084a38e5c9cb4023ad855835b62c35928af146b6c00009620faf34d6361a85fbc096db6db21df0bf7833aa56c715da2d1a8470000930b63831ba44126aa00002442d8c9637488654942380004b16c6472c6e9114eb6cdb3258417488a5b66dba32c20ba4453a6c365dd1048d04b2ee8864d66c72c228ab82f0396b3632b04515705e008e6c70ce08a2ae0bc031d3e4ddc900d4d0146bb793776406cb028000e4b0046fdbc9bbd20680420a5fb79377a41a006af8bed64db844340261684f8bed64db8c46800004a2041a2800041b01680827c5f6b26dca268000049e04e50000027608000419010f0827c5f6b26dce2e7830002b3ba8000e3f00400001390429e209e23da48d71233a600002b3a0f760007bd00b900071e8022a78827885969235c58edb01e15fe209e2165a48d71a33a600002b3a00000f7201029e104f89a64db9c74022e18b42761195c3168ce873c300028424a0292ba8180014c749ec652dd03a818001445858c5213b14f163148ceb07bb0003d58042754b5860221da427400455340329b62ab400000a10add22ee6dad563ce3580a2736020e2f858299e32828299d02a322eb46460000ace9950f3cc60289c6cc4973dce05339474cc8f280f2a010c750007950087cba1609d1a280000416047d28d39e300026a0a8a9040012b046d4c17a0934e78c000998200002660d2a410004a412ae7a60bd14b600002620aad7bb0003c68075251a8abbe613a039dbd1eec000f160108abbe611af0023b66dcf06000564399577ce2f74008ec31d4001e1c03a22aef984896008ec00004c843dd8001e1402e4001c0a0089577cc254700475b6c6c6cbbcad09d01cb66dbdd8001e0403adb7a1aef2b4274008e336c86bbcad0912c031d120800258a86782f4326b66cc43bbc6f09d01cb66cd947778de13a039d6c064558b7246b6c08a9562dd93439e180014c750c6a9562de96cdba818001447435e8d52a445dcedd40c000a4a8f2354a911708eb6dbdd8001f6808235468e88bb96d981f1aa347445c23a0060d73d80011c81c8504415b30d73d80011b81000046e046140000113c0663473c60004d8594c50001d8c020a629aa874c60004c86608002620cd00076100a349d335498c980002921d3180013c66080027c334001d7c02a5274cdd0e98c0009a33040013a19a000eba0154d34c04b6db74580011681946200094820ce74d34c0ce8cf4000f6404350b4769a6d80007ae020f10960e096d7a0007aa021430960e19d8f760007a60208619528e29d6c000111813dd8001e880928794a5ad35b73d800110813d0003cf0173c60004f10e4fca5a12d800023e0e9eec000f340400004d10677e52d19db06973bf1815a53ad808e3b6849ad9e8001e3808897c71db465b664ddc001e2808a47c71db4674d8000743008058a34dba592000e820146371669ba9b6000026c324001cfc029bee5812d800005116c35ae5df72c19e5de544b0a75b6c1b951dcb065b6d85c8e54772c29d36e6c9c0011c402ee58126862a4e2ee5832d46ca6f0008ca6338bb9614e820d1434dca00039680403451a1c82000950918d469a6ea1c82000930937d4d025b66d00002442db84bbea6833b1812efababca75b366214a8ea6832cdb317e54753429d602fad68d36053fbeb424d367bb0003ec1027fdf5a32d8c4c16fdf5a33a027f286d280e9fca340000930b9e600049840957fb4d55b48800091084e46abf04a53c0000a4b69900012c425678d57e19d6c091829bf0cb30749e30537e29d045ffda341812dff824d33048cb7fe1966d99e68cb7fe29d0150a7eb7d03401a135fadd906861400001f1028118a56e8bb90d000000442064db18a56e8b8c46800008f8205140003da047e6d8c52b745ca26855940000133042389f04b31404000a4d100076a025ea51c4f867598e4001d9808a38971c32f581c2ea8e25c714ec1d3d5188b9c0e75aac1008e2c6d1960000149709280005241408e2c6d19d30039441bd8da52db019442f11341ce801de2641449a0073e26414cb67a66569259f1320aa7631947fc4640a730aac62320539d000001fc230d60c6bc6b66db6fb4c535b6db6db864f4cd6d8d1b279d3013b66a4f3d73833b6d989e79c39c29d006ea0682e15ba937d069214000021502d49be869cae2811ee937646b6484000950c900070a025c4d1ee937a4d6c908001261d64800383014ba71d920bb96da00004884692ae9c76482e11d800023e08055d38ed5985c63adb615222ce3b241708b6da9298e00126121d11671d920b8c75b608f6c9e6f48d6ce4001d7021d9c3824d6d81fcaece1c32db60a395d9c38675b07804b5a35b603e096849adb55b6d92c48df04b465b70898000525b6dc22600014c60698df04b4a75b611bf1bab4a5b6d84e486f8d50f51718eb6c046fe27ad296db6db21a437e2485a8b8c74c1b4a1acd8b99ed68d6db6cda3cf3b4126b6cdb6dc64b9e76865b6deb1427973ced14edb038a9a6dc40e740f0941ac08f0943581b9f85a34959b6dc9c27a1049b19600009e2cdb6e32584f42196800009a2cdb6dcf2c27a114edb6db36386085901773ac0dc209a84326b36d9165841dc6f4b36db534b083b8de9d4fbadc901a026157dd6e481a00d834beeb7a41a0f140003de05e01a5f75bd21ae50000047410000f6811b052ff4bb91a0000002542afdf69a156b96c4a81f80288812c9eaf9f04a3260000a4c64d72d89533f0052423260000a63194eaf9f0ce98119300005116cd5134f8658075ea89a7c532a47800094ca71e000252946800094c9f1e000252047cfb417c52d601b635b00a98a6aa4adb6da2d1d3354994f0000298b6db68ca634c04eb6db6cc38d30128d272f0000549016db6d250e3d5d0a693970000502063397000050205b048c1cdd065a01945d0d00f0ca2e8d0135320a24d000a3d4c82996aa6c1ac1c31ea64154e6c0e10a10d519029cecd81fc2354640a73190f2f990553a01ba81b6281c2b6526fa0d00008482d72d8953f004241000008140ca4df435b8200041c18396c4a9f8020e08a58c8f749bb235b8a00041418b96c4a9f8020a088470000930c1c68f749bd26aadc10002060c1cb6254fc01030400001221450d1d920bb9525b8a00040418b96c4a9f80202088470000962862868ec905c23adb6d910a0831d820396db6da1c50418ec10023ad848bedd26f48d6d86c347fb482ee4d6db1372c788a37a5adb611c50d1140bb9d8104a28688a05c23a09b9be835b0b737d0d66c9bddcdc91acdb53fbb9bb26b6d8198e7f7737a5b6c1d0c73fbb9bd3a04a4df41ac0d949be86b608f526e48d256db6d2a13d49bb26c658000278b6db68b9613d49bd2d00001345b6db238a09e241773b6db6cd678c18710a75b050826a937a4d6db64b96104d42296db6d492c209a8453a44ac7400d0701067971a401a1de00b02388427151188069380bc602a040286811c42138a88c4068000e250058dc001dc200b1b80038fe004c69918a038fe0047423884271511881a000388c010001dbe008000e3e8011900a038fa0051a30238842715138834000710802c6e000edd0058dc001c7b002634c8c501c7b0028b6d3013108b8a08b10d00000d394004c80050256403b0b640a2cb6d3013108b8a08d11a00453164537db2db4c04c422e2823c4d00000027c200002620800009b8264001409b82e21b65b698098845c50404283dd16347e001597402800159845cf6347e00159d0c8000a05484945410db2db4c04c422e282061d151f1410db2db652098845c504143141075b2db652098845c5041c31d3d14138d32314071ac009900a038d6004d1a46fbb01bb93396001a6980080f1c5340d4c8002813c7c514d0027c51528bb14dd00b17c314d83dd1634fc002842e80a00050861173d8d3f000a109280451bc31507ba2c69f8005317405000298c22e7b1a7e0014c4000029880000029c2d7bf0cdf88a0002b2e8c1ec68fc002b3b07ba8c69f800511750500028881dff7c301386c607ddf0c0ce9982a57c3358181baf7860274db057961b92db33012de586ecebe250001445d183d8d3f000a22ab1a646280e2680132014071340081c11c335f128000a4ba307b1a7e0014900000a4c22e7b1a7e00149634c8c501c4b002640280e2580105023866eb66068e33e096ccc6cf71c67c33a0040619a6800f938410c0ca9938410c0cebe34000494125515d0003b2807a16105193151af7461e00048c17414000918200004b184000ec601741400096c0ba0a00049f01740c8505024f809e2a386249af8d0001210400009220000484174000ec201000025902000049d0119000a049d0141cea8e18d2f7461e0004b85d0500025c200004a610003af805d0500025702e82800126c04e8190a0a049b019b76b5470c69d7c68000950d2d42b20a320014093202ad98e8d7ba30f00024c2e828001261741400094c0ba0a000497013a0642828125c05ab5b63164d94dd0d4000a22aba0a00048840000910bdb8003ac8061173d8dfc002510308b9ec6fe0012540508b9ec6991f8a0495018a19d55b6045ca537ba30fc000a4be250001497ba30f000258be340004b18b700075700c1ee8b1bf80049e060f7458dfc0024980a0f7458d323f14092602f7f19d55b604423a7ba30f0002489f1a000248a0f7458dfc0024d02d9d8ca0d56d81108bdd1878001293e340004a507ba2c6fe00125816746304213af01ce88b08001d440267198d000025c2000048e04000091602320014091602b34940000950c200074d0099be62b5500000a6308b9ec6fe0012618b700074b0099c9a9e66e80000511845cf637f0009108cd834e60273518b9809d1f28c3c000922338c82c4d4d0000948cdf6d058813b4a66c68a36500004984671834534a800012218b700073d0099bded1a6a93280002588ce4768d027400004910cdca38d0259a8e51c6833a67231a68d33817e3341935b6db6c2a82505f8cd0a5b6db6c1900028149317941f8cd00e75b6db019283f1aa05dcb6db6d83c9941f8d502e11d21000394805d0500024502740c8505024502e8964b46822c200072700ba0a00048604e8190a0a0486062592d35f128000a62000027c3a8439292097d0a000288e8cd08e4a4867e85000149312b8e4a48a75506726b525aa4ca7800014906746b525ba0cd836848254a0da1219dd5998d32314077880214a80eca4824d32000a04d166637000777802064001409b098aa7652432d832000a04e40000272a893e710c09c011d6600c45060470c9a018262830238a5980731a8a0c08e29d3300c6710c0bc2ee4d6ccc0f67388605e1708b6db0a9b4e710c0bc2e31d18d32314076f802640280edf00478b50b018d38a634c8c501dba009900a03b7401000004b41000025302335f128000a50d2b1b8003b6c010001db6008000025608c62b7aaeafa14000518594c001db20087e538cddb55f428000a108c8d31809d8e8001dd8080fa63013bd84000ee40400002742925d31809d8000026c24ba551a0ceb6dc200076a02a8e5ff1b5b6dc5b8003b301845cf634fc002923df3fa304e8c13e7e304b6cd872f9f8c33a30001d8e00800002588fa535b6cc4269fad6db661d79a5e8275ca634c8c501d8200808aa34490000950b24646280ebf0044245535a92400024c2c91918a03af40111a9175b00000a22dc200074203a00002442e52ea0289d9b0a5dde8299d6db00000491539a028966c0670ce680a67474000e64041ba2e8d210003970113c16e0a64d6db7b700072a02d9c49cf05b82a96db8b700072602d9bc8c73c254109aca51d000782972b234dc200071e021ccf052e564d3301ede1e0a5cb4b37b08001c5808693c0f02acae76db0a89241478156508e800e14635f1500013e17460f635f8004f87958dc001d3e008000e9f004000009140b8e6be2a0002742e8c1ec6bf0009d0800009d0c22e7b1afc002742c6e000e9d00400074e8020000048604e715f114000565d183d8d1f8005674353aa5ce6edb8b700077c0ebe2a00026423e4aaa2027312556d8c19db6f9a80009a2e8cdec6bf0009a2369a5845013f350001397466f635f8004e4b282f8a06759994a8ec65375666000009b0b17636ba014000aceb1b8003a34010001d1a0080000246099572304ecd8d84ab8d8e19d36c6e000e89004000009709971460966db615919714619d6db12b871b4d55b6c5ce146096c0000292ccd65ce14619d6d80633e14619633304e33e14629d83dd1637f0009382e82800127061173d8dfc0024e0b8a018aa35f1500013217460f635f8004c84960f7498dfc0024a0ba4a00049410750f9028935f1500013c5d183d8d7e0013c400004f1845cf635f8004f183dd2637f0009182e92800123042ee1f2053283dd16347e001597402800159845cf6347e00159d025dc3e40aa6ae1e47c14e75ab300d0f9029934673400013458cd53343e40aa59cd00004e58dd2cdb31f4731e3e538e9b05b31ae2398f1f29c4d6d9866698ec4660f03ca48b661ab0cd31d88cc1e0794b1d66007d1848bc7ca311acc06c88fa309178f94a26b3304ca23e8c245e3e538b66e1000391d1c949023d1880bc0f2923b330292047a35b02f03ca58ead80a32014072d802980d63700072c802634c8c501cb200a606fc2aa0a1a60d73d8df0008740b9ec6f8004130139ec6991e28104c050b86842800043604000208808c801408220298d9400012f0612c00025e0b9ec6f80043205cf637c00207809cf634c8f14081e0293c53400000ddd8013200050292092c8a12cf359000140ace93653c04e83655c37676d802a9b29206ef4eca309b9ec6ff8005118494000288ca708b9ec6ff80051155cf634c8f14080a026400a040501634c8c501c8e009900a0391c0104a812ba18929461373d8d323fc5029309190a02814994e1173d8d323fc5029264000a0525cf637c0020180800040301637000722802000391401064000a0531314e5743167473d8d323c50200809900281004058d323140721802184a88b18b2db709600012e1819082810f810539511631a7400544ab80b8b2db601ea72ae02e34eb6d8025240d171a5b6d81d2e52401a58b9d00196909496db008cacb484ace9cf637c002110273d8d323c50211028b451a4bca334a235a69a849cf636f8004f1849cf636f8004e846686963b4096800009a2000026c2332524ad02734a6396d0674186a0d69a68668483b409669cac1da04e83343231269a54cd0d464812a4866b09a8c906746693cb1920cb31c8e79632429d7146400a041c14925069cf637c0020a09cf634c8f14082824c9250d0076494680a08e12093432b9ec6f8004384e7b1a6478a0438523047090cb415350d238c11c24539a0c618270481ce8c8000a056506182504240e76c7458df000862106182f5c481ce800ec60d69432a2c60d69433ac82923941b70a2828848e50d685000046a04000110c0448e51a004a22a8e535b00363a8ed6d80000013a1d1eba0e09db01ba57484949d0011e6fa6b6c0000009e21b0f3725b606c23ed879bb3b600008cc0807416c3cde9d0c69918a03b6804c80501db40239545803e31d342531a646280ed60132014076b008000013a100001330422f8624b6dbd5400000a62832a2f862cc5604312a239718d3474380076500b6d8912c98c59d6cc0453163165b6c60ee94531631a7431a646280ebe0100b04f124d6db665089609e2cb6dba3a1c003ad804c3944b04f1a740019017124d6d80788b202e2cb6db0335fd16405c69d6c08a3c51ad8c58a3cd35b631a646280e9e0106c663147812db00da3e3147833a0994a1a00ee528d01ddf95a6b546c6e763bd2825ca780001491b1b969e3bd286741d8c3ad28658d8c7678c3ad28a743c650d64a190f1946b708b9ec6fe0012c43226fc6d35b6c19d65bd1825b6d833f4f2de8c33ac1a5c6d1ac0f84a58c126b6093929630cb6d8066a38221d84ec2e21715a40050e801c87212863bc8188340e2f0e4250c7790710d0c8e000e4e0110b22178c854456900588d6191c001c940229a922178c854456900789a1825986a4885e3215115a40010b66066f10c352442f190a88ad20018758dc001c7c02634c8c501c7c023b80d130356f67000e36012dec32394071b009db06ec2b1b80038c804c69918a038c80530d8c00023902e8d00023902b7b38007170096f6191ca038b80571a0064001409c40b2c428ca4e11f0000a6c08064000a05274dd15a002a128df549c23e00014b814eae50dc9a4e11f0000a16020005c0ddc96c60e6c9eb67f800990ba2900026431939b07ad9fe002642b7b0c8e501c2c024ac69918a03858042c54062a6c60e6c9eb6191fe50278ba264241409e31939b07ad8647f9409e2b7b3800709009900050278b1b8003848040c8002813904c588c751839b27ad9fe00268ba29000268c64e6c1eb67f8009a2b7b0c8e501c1c020000268b1a646280e0e010d0000137045388624edc60e6cdeb67f8009cba69000272b9b0c8e501c1402c99918a03828043a52e8278b3a2dec32394070300b1a646280e060114a044c74d1aae6c32394070100b26646280e020111af889892d00000288ae6c32394077e02c99918a03bf0117f7c44c59d986955f1131a743a71e000474110f7c44c596d832e5e7be22634eb6dd1a0004641638c8c501db8087d278926b6dba71e00045c11aa5e7a4f165b6dd38f00022a0d1d332394076602397de7a4f1a7401a80ac74d001ed602e24b6cc036fa210ff300b118e800043f94069621135b603a5421fca034b118b6cc1495087f280d2c463a00c21bf289693400469843f94015cb6cc03fea610fe500508eadece001cf8096f6191ca039f015c34019000a049101f1510518d0190005027434a5c8a6801537ae93c09524c800140a4d1eba4f027401c1ae93c19689dd835d27853496001abd0028cb000d5e80184b000d5e8017cb000d5e80174b000d5e8016cb000d5e80192001abd002b96001abd00248eb67c7e969c2a300d1d003280237d34c607b4821b92f4c00000278c87f4821bb3a01fd3b9237a73305f7d37240bb9d3180cc1bb92680054b69241bbd2a4b000d56801132692480dbb9d74ab7b0c8e501df02d8d32314077c0858a80c546b3200140930adece001dd02d8dc001dd02064002812904c468c74d6000048856f6191ca03b605b1a646280ed81054000093822734312599000a04b15bd9c003b205b1b8003b2040c8005024a0800005244339a18b3adb6d86b9f909e2cb6db6c524fc84f1675980c8005025c266598e8d5bd8647280e881634c8c501d1026a028b18926b3019000a0498400004d10f8a2c62cb6db620e97c51631a75b6c06856e278b26b6d82dc56e278d2db6d89455c50a08ce211d622980c42b1d1ac000097098352580b8926b18000009a2232c05c5966d83d8632c05c69d6db06fe8345c5935b6d83dfd068b8d2db6db354655dd00d2c5cedb612990dd00d2c5ceb3004817124680f4902e2c9a6c10e7f4902e34b6cdb075b1dd2402c5ceb1852a8d66db6229b12e9adb6db07dcb61292d13f2d84acfa6009f9ec3f2d3b6db6db4b1d944dd83e508ecc80a2032ad01a0003a5c0117014340750d51903400074a8020001e2a00a38150390d43a8720d00001a670023c158814041c86a1d404434004143051b5ce10721a8750511a0000012f8100002408082171573841c86a1d41c4d1f018000a22ad28a2898a39c4190a8350048be83000149a0200051841b88c51ce20c8541a802c740156628e71067c541a802c5b008710c51ce7a19f1506a00f1d6c0aa097017c12d980000052544b80be09d005533456b66c0d9fcc1413a00e6021825b04d4f3010c33a150796247d525f018000a4850b123ee806b0a0712c6d9b6c03f5850399db360e5fac2804553ad829462bb1d14d6f50000009b0800004c41d74e9ad6ce9384000a220a695d3a04ec034a0b67419d1b075e2e812db30d9daf17419d6c1529d34d36607bbcae812d983a5de57409d3560a84e9a6b6d30800134583dee174096da61000272c3a5ee17409d6c347c2e81268d80467c2e832db30178cf85d0a651c00344a0040c9451a0323146b60272314d6cc08fae8cd6b6603ceba3027601be7055460cebe180008e40e42ba0007228020c146586be180008dc0800023702e8001c86008000110404d0ab1af818000988222800023f0224539b19300005115495f3300013e19900023d021f738a8c98000292000014900000a62f80c0005317ccc0004e86640008ec08a5ce2eb6c5239cd6db31a6528ce0275b7ccc0004f17c27c0008ac08a3f39adeb6c000009d0a82b3e7013b6c0acfa5e8675b00004230104a80c6535b6000084202000004f10ff8dade825fd18276c6254d5c619d8cb00004f1d5f0300013a1a5000083602045535b233c0001345f3300013610b8748bad919e00009cbe66000264349d0004170113f740513ac62ae8ba6b6cc4cd9702896db30673b65c0a675b36be8002078081945d35b3076a8c82896d9851aa320a274061946b691000226087c2ff060935b691000222089597f830cb7ad800040301025acbfc18a76c0452cb2b20c0e74ca2de50d600008908677946b6d87c2d35e0934db6112b2d32e2ea5b6cca25d57b570b9ce800010a810411ca1a00004260438a11ca3632c0001321257c0c0004f87941de3b4d6db7ccc0004e848cf00004f154cf70e096db7ccc0004d8748cf00004d197e7b870cedba3a7c003bc8059474fc003f9011b2f1ebdc38a758123287049ac361ee51943865b60339f94650e29d180f4e3824d1b085a9e9ef2ea5b328b53d3de5d4e80bc0a2e8d128d00042c10cd0105126b6d823340414cb6db62a3f19a020aa74000b4ba1ad80ea2d2e8d6d940b1817292687c06000288aa0238c0b9597d0600029206c8c718172d3a0051e6bc2e5a5b6ce8001d5c0210421a61e0595ce8d809fb05cac9acd80da7cfd82e5a59b30529f3f60b969d0000368c0138a1dd8e83406289a99add8b21ad8334e9c66d2e22e46b6d8670e34e3369711089a4adb619b9434e336971118a98800001161d14a2860dc502211db66e8001d0c02d6765143056594088c76c6228a182b2dea844a3ad819d282106e281108b6d863518a0841b8a04463186001b1e00be18006c780218d27b316435d00039c805a29a15f60d6f69918a039b804e7b1a6478a041604e7b1a6478a042c1731a286b115d00039a804000109040001048143451ad800012e17b4c8c501ccc0273d8d323c502070273d8d323c5020e0a8234d35b73d8d323c5020a0800040a045425046812db9ec6991e28101810000818200000292139411a0ceb6daa67225043814cb6dc24a00014933829e50438154eb609410618154b6d98cce2820e2089411d6c60eef68d6d987f176f049adb0c778bb7865b6db0cd11ef176f14e8c751ca0d6328f1da1adb18f1da35b6c1bfc70e0935b6c375fe3870cb6c684b5fe38714edbd1b44296f8e040a73b6c0a5be18c081411d186506b6633261b435b3364c368d6d803120c126b6db0cea102922748045b6db14750814913a4023a462a06b60a1d58a836a1400020c808ac5434072a62a35b006c3c63a68000000930ea393c3125b01b47e4f0c59db74000ecc04210fc8268634eb601793c0b9596c009793c0b969d6c0001128174000eb404e28cb1ad800022302e8001d580800009282e553c535500000274204a90473cd52653c0000a4800001361000000a62a0473cdd0000026420c0f4cf012db61854f4cf033ad80119202896db305c563240533ad811686d358d310002488345cb0304b1a620004a4522e58182740000478463946b00401d1da6b01a826383825b6da36a9531c1c33b29531ff0e29d6d817a638082996db6c52fd31c04154e80b1432f4c743400000232084528dbe98b235b035309afde1935b6018f4b09afde296d8074d2c26bf78a746c21426bfe98d268d98ae09bfe822e5b7a182ae09bfe82211db6db63912b237e7542211d6c306be489591a6d8db3b8cd7c912d269b66d8cdae19bfb844508b6cdb1ba35c337f7088a11d005fa4144869b30ecd7e9053234d9b1ea6bf482a935b6c0c8d537e9014e5b36031d98d537e901411d74000e281043c6506ba00070c0a450d4e368680e54fd318246b600d537e98c3269b000000930ea394dfa6314b60361f29fd2180e71b13e418fd218011d1b60194fe9740572cdb60656e53fa5d01423ad97e9c4c591adb93dbc0038411a38dfa7131a4d6dc9ede001dc29b24b7b7f001144da437d28822e5b6db0201490df4a208847474b638243580d21a5b1c3235834961a5b1c526b60cd662bc5a0c885c46200345b6019d2618af168322911c81c1e3a46054c06830286981a0001e040234153068000102c0400071d0089850ce1a0000409010001c6c020000118812429c6be060002720c8a000022f0259aa84b4a000013704416715f018000a48f80c0005317c0600028c27c0c0004d410f6cf39ba03e0600026608363739af818000988228c6e7375d379c0009f080bced6be030001493e0600027420d67cad04e8d40f7ff3b5a000014440f5fd38276603baae9e70ce806da39c12b56d1ce19d09416329a000009e206a22c6d4d1d029d12304c79e94faad53a012bc6d35b601c9d5c6096d81d24eae304e80095469b01cc1642524d36c07b82c84acb601f0ab82f12015ce8000109040c550d0065315469807cc41241864d36027388248314b7ad800000922056510520c0e76d822b248e148300475b3285c09244c591adb303628124898d26b6db1b46145029221172d6db63687145029221108d1d09ca3f80014981a39f3947f0002930347ba728fe00052604c21c118a0766c4225194700021308e00042628001097470002127bff5b108b91a0224550680007220218a18aa1a09438aa35b0000258800008f090b22e9adb607554b0144b6dd26c0004a417b54b014ceb00d3a8ba358031ee9d05126b006f974e82996cdb0c70acba7fa0a73a05868012a44e9a35b00c7a28ba049adb6000002488728a2e832db00e681228ba0ced2b1b448d631246c23800049858da0c68d63164d540000910b1b12c68d631a5498470000962c6c0c50d15808b9d6db6d9850418ac045cb6db6dd12820c56022e758c8a27b63164680a0b66f44e21135b1b4b08a092744e2116b6362b0450493a27118ec6d0ce08a092744e251d103c9681a0381e4b41a081e4b4340ca6e87241235b0000009108653743921935b6032be9ba1c914b6c00000248b4f5f9f43a40e76db03afcfa1c6028475b00ba1c3053234d86a4f743860aa4d36c01c29fd0e3029cb6c0a429fd0e3029ceb6cc6d9fd0e309c5c9adb6db6db35d9fd0f708b96db6db6dcb1db3fa1ee1108e854940683732a5a06e8a0cca96835b052802499a46435b001c124cd2523400e891c2932907268604c9238526520116d8d134ac9238523569028d2380068c0ce380068c0ca380068c0c2380068c0be380068c0ba380068c08869ff92d20e75b004933bb1a435b6194429337117235b728b1a6478a0418453442933711089adb61958034d10a4cdc4462db619f018000a4bc8861836bfefe4de3011e3adb01860daf5fc9bc6022c5b6c100861836bd7f26f1808d1d0d1bda15bd33fd4288359b63a7ded0ade99fea1c435b66db6fa27bf46fe4de5012235b7a84609efd1bf937940589adb607611827bf46fe4de501a2db6d86da3d811827bf46fe4de501e3ac019304f59e8dfc9bca0344d6c018e79827acf46fe4de501e2d803a4f304f59e8dfc9bca03c74d40a378068000d66011901406b300bc068640501ac4021d0540c0d0000d5e0106401407b60265834320280d5a01130a0001ec8080228680006ab0083200a03d7010000462049b0268d8c1f2323c0a04e85f1500013a18c9f0323c0a04e86941900501ea8080007aa02256c1024d8494000288be518190f028144550460f9991e05026c2f9a80009b0bf432b608328494000292f9460643c0a05240000293193e0643c0a05241183e66478140990be6a00026434d0cad820ce80464f8191e050278b46195b04297c45000159d0460f9991e050268be6a000268d2a2115b08073b08c1f2323c0a04e630a0bc22b610011d84a80004cc1253140a56df843268084e80004c419a00009e27b8cadbf08a509d00009f0ecd00004d1ad4456fe101cfed3c22b7f986831d00d345b7e1149aab6084aa71dfc20395261250000a4b60a4aa71dfc2039d66cc3506a9c77f0801166d98a20d538dc029ce804aa5349029934d8233394d240aa5a6c11698a6a4029ce6c124198a6a402823a6c254a69fc82a9359b08ba8a6bf2029cbd3608ea8a6bf2028239b6068e1a2535f901431d650515af09435f032302811217c1ae323c28112107c0c8c0a044c18c9b85a347c0c8c0a0444100004441064014078c0800078c088cd42093401f332302811e19a00023c29c8c66a10cbe664605023433400046869918cd4219d7c0c8c0a045840c80280fd0406e1686815e6c2091a0c7c4c8c0a04718a000238a5e379b0864d0637c4c8c0a04518a000228b9f1bcd8452c60b051d13cd080e74161a606ebc51a6c0d2af34d6daa250708e5bc096db5c0c0014935c0c0014c41a5d8e5bc19d6c0a39632c1966c11238e58cb0a75b00472f6cc65b6081e8c534d260e7403235be81a06850082c86ef48340000082c081e421c836e110d0077f1e421c836e311a02c579af8940005115795ae06000a7080c59cee2a537c7a00029329e000052653c0000a50ca6d7630005284129e000050419553dcdd55b04a7800014e18d4b44d52400002842d7030005084095ca8809d36c1cd872a2025ad848c39510339b07251820ee0675b606da9e79ad9b6099573960319d011bbf35ad81f29dff027609383bfe0ce8044fe534027bfed69b0aa925edf8264a1eefc33a04951a5f8676304a8a46c0c39db141b45506800042416b98002120848ee0a2435b6b980020e0d2838351477055235b00008282d70c0012610692f5b18dc05044d6dae60008182a8000122101f2f5b18dc050c5b0000808200001496b86000962006f97ad8c6e028a3ad8c7df2f5b18acb028a2db1947f2f5b18acb028a3ad80d8c523414e46b6100bd6c6291a0a189adb09bf97ad8c523414516b6c035f2f5b18a46828e3b609d4f2eb44290d014247445a6486ef4835b059f5cd20dbb90d6c1dfd734836e111ad8331b7f5cd20db8c4d6d83586dfd734836e516db608252c36feb9a41b738e995280681b2a501a06ecab40d026fb54241a00a6df6a8c86801a3a9b7daa523465073abb3ded50e4d000004c85cf1800132106155d9ef6a808b594155d9ef6a818edb60d33282a83b9ef6a828c6155041dcf7b5414740ea7b67bdaa0226b66c198553db3ded11828b66c3a18553db3ded11828e8e50028fa800a61a80068784e1e800d0d4d4c312006a1100553cd4c33200d054802884119ed98ce40340001a53800ddc02892f08cf6cc61880d16c3000f00801008050001a528009bd2f08cf6cc62881a2de6001ffe0086ff7a5e119ed98c71068b798007fe80283f0019038009e4f7cf899fa630910d62d508bf9c0090100b16a8c1fce00480804b6030012020102050b4050f49ef9f133f4c616234958b5460f738013b8162d508bdce004ee060fc006406002d7060009b82e2dc280032030010b09f49ef9f133f4c61a26800009e2c5aa307b9c009d40b16a845ee7002750307e0032010016b830004d4100001350400004ea056c030013a8100064020020249f49ef9f133f4c61e2

private def blockRank (i : ℕ) : ℕ :=
  if 552 ≤ i ∧ i ≤ 920 then 0 + (i-552) else
  0

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let slot := blockRank i
  let first := (blockOffsets >>> (20*slot)) % 0x100000
  let next := (blockOffsets >>> (20*(slot+1))) % 0x100000
  ((blockSizes >>> (178*slot)) % 0x400000000000000000000000000000000000000000000,
    (blockData >>> first) % (2^(next-first)))

/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := 0x80800300200080100100040201008808720000000000000001000800800200400400100824022021c8000000000000080000200200080100100040209008808720000000000000200000000800200400400100804062021c8000000000000000001000400100100100040a01008808720000000000000000020001000400c00400102804022021c8000000000000000000000000100100100040a01008808720000000000000040004000100080400401100804022021c8000000000000010002000400020100100440209008808720000000000000000008002000800400401100804062021c8000000000000000000000800200200200440a01008808720000000000000000000002000000800801102804022021c800000000080000000000004002010020040020300880872000000000000000000000000100008080120080c022021c8000000000000000000000000100080100100081048808720000000000000000000000000000800401400204122021c80000000000000000000000000000000201008010088287200000000000000000000000000000002004030040220a1c8000000000000000000000000400000000400809008828720000000000000000000000000800200100202010022121c8000000000000000000000000080000100200804088848720000000000000000000000001000800000804020022121c8000000000000000001000200200100100400104081009720000000000000000010002000800400c01000410204025c8000000000000000008000000200100100600104081009720000000000000000000000000000800401040410204025c8000000000000000000000000000100100201008081809720000000000000000000000000000000400804020206025c800000000000000000000100000020020040100808044972

private def baseStarts : ℕ := 0xcecce4ce1cdbcd7cd2ccecc9cc8cc5cc4cbdcb6cafca6c9ec96c8ec87c7ec76c74c6fc6bc68c66c62c5fc5bc57c51c4bc44c3fc3bc36c31c2ac27c22c1ec18c12c0cc05c00bf9bf1bebbe4bdbbdabd4bccbc7bc2bbbbb5bb0baaba4b9eb90b83b75b6bb5eb5ab56b50b4bb46b42b3eb39b35b30b2bb24b1eb1ab17b14b10b0cb08b05b01afaaf8aeeae4adaad0ac9ac3abdab7ab5aadaa5a9ea98a92a8ca85a7ca76a6fa67a5da53a50a4da49a44a42a3da3ba37a32a2ea29a24a22a1ea18a11a0ba029f89f49ee9ea9e59e29de9db9d69d09cc9c69bb9b49ab9a399898e98998397e97a97897396e96996496095594993e93292892391d91791290e9099048fd8f68ef8ea8e38dd8d78d08cc8c38b98b38b08aa8a38a089488687786c86786485e85985284a84383f83a83382d8278218198128077fa7ee7e27d67d27cc7c77c37bf7b97b57ae7a97a079878978477e77877276d76676075a75374b74373d73472a72171871270a7016f86f16ea6e46df6db6d36cc6c46bb6b16a66a069468767a67967366c66465c65164763d63362961d61260a6025fb5f25e95e45dd5d65ce5c65bd5b45aa5a459958e58257756a55e55154c54754353953152a52051550b5074fc4f44ee4e24d74d04c94c24c04b84af4a84a249a49548b48447946b46445d45745444d44744043a4344264154043f53e33d23c63ba3b33ab3a339d39538d38337c37336735a34b33f33731c31931530f30b3063012fc2f92f42ee2e92e32de2d62ca2c62c12be2b92b42af2aa2a72a229c29528b28127726c26425d25a25224b24323d23823423022c22121820e2051fb1f21e61e11dc1d81d11c91c21bc1b61b01a71a019718f18016f16916115b15514e14713f13b13312c12712211a11210b1030fb0f00e60df0d60cd0c10b70b30a80a009908e08307807306806105c05404c047043040038030028022019011009000

private def baseChanges : ℕ := 0x877f717065574c40a99771bda9a5978b71bba89887bba8988748bba89887a898877e5998a198487eb9a4977f71673ea4977f71675a3ea4977f71674a3eb39c97877e71703e2397877e71703e3d23a693877e70673e23a793877e705a3e2395877e703e3d23a795867e7671493e23867e7671493e3d23a88ebaa8988e7fa88e7f758e7574bd8ebaa79648a79648a0967748a8967748a896877e6848a998877e6748aa98877f7e674898877f483d877f483d877b483e3db8a4973e12baa998877f7512987512a998703d1296847012b79c977170229c9771703d229c9771703d22b8a69771703a22977170221297705923221812a697703d23221812a7717023221896847170232218bb97877e743e23221887a7878675591bb9a7958783764d1b878376684d878577594daa87867568594db1a998706f3fa998703f22b8a6976f3f1ba6976f593f1ba998706f3f1bbdaa9893857674666558573e2b18aa9893857674666558573e2b18a1908576746f666558573e3d2b18767468666558573e2b18987e767468666558573e3d2b18baa79786a9978677bca997867f77b7a8968768a89687684a9687756896877568a998877768a9978664a997867664bba897865ea8978677745e4da99887745e4dbcaa948695865a98846898848068a69787679787675597876497876445aa8f8577756864845ebba99083776f66614d3fa9908683776f66614d3f90868583776f66614d3f9086837b776f66614d3fa998836f614a3f98836f614a3f98836f613f1f98856f614d3f613faa98868371613f1ba698858371613f1ba997878677663e97878677663e978777665e3e97876c633e3d958471633e3d12aa94857167633e3d12a6948575623aa694857571623aa997857571625a3aa995767458554a3a362baa845a5855544a3a362baea593a59312a5932212bda69c94839483a194835412943f9f946f3fb89f94613f946f613fbd9f943f22bcaa8b753f8e3f958b4a3faa9366623a23a1939066623a239066623d3a23a998848366624a3a23aa9884838166624a3a23bd9484839f948483635e948483129484832212a6903daa95563d953d2298847b483dbcaa8b757467aa7574679575746722128475746659565523221812a99859553a2318bcaa988359553a2318958059553d3a2318a7978775745955483a2318988775745955483a2318aa8f847574a18e8475741b847574221b987f6622661baa907e661b988066221b876656221bb1a9987f3f987e3f1b987e754d4c41403f2b1b188e87706f5a4d4c41403f2b18876f5a4d4c41403f2b1b188e87706f4d4c4a41403f2b18876f4d4c4a41403f2b18bd9c958476a995847776189f95847663189f958476129786765aa89786765a978676635aa895877568674c9787857568674c9787857568674caa8b85764aa7968576594a188e8576594a18977659544a1897877659584a187659584a9f8e867768675a594a8e87776867615a594a228777675a594a6f5a3a80706f5a3a22a9907e715a3a1b675a3a9c9787726762554d4c322b219c97877267625a554d4c48322b21bda5978784726762554d4c3a322b2197877262554d4c3a322b2187725a4d3a877212a58772543f12a587723d12baa5978e7e7440baa8978e7e744540a897947e746140847440128474674012989784744a40128772625e48238474625e402386766862231297867764625623129771626155542ba997948371626155544d2bbca593847471615a544c49332ba9948371615a544c4940332ba4948471615a544c493a332b988471615a544c4b493a332b97877267aa8f8777726787777267558771674087716740bcaa8677644877664840bcaa8f8677644aaa9586774a97876c625a594d492b876c625a594d492b74655a584b4941403634332927211a988375653fa5978774653c978775654d3ca797867668419786766841a99880756856419f94837566358475663d3514978675664d3514b1a5978774673c3597878677674d3c358677674d3c3594837563585441322294858375635854413222a197876f6359583d3282716159584d4b3622907e71615932a9907e7168615932a990867e7162615932a89786716861593222bc86716159322295806f63594733987e716559148676675a41675a59418e7e71675a564132a97e71675a564197876f675a5641229283766857403d362c9283766857403d36352caa948674685a57403d362c5756403d362c97877360594d362c2b271a0dbc867760594d36352c2b271a0d7768605a594d36352c2b271a0d4087736e63544a97877263544a2997877363544a36299773676359544a29b7a39182726e6766594a22a59182736766594a2922a894837367594a3629229784736766594a362922aa867760564c483f3d2abcaa9286776056483f3d362aa5978777656056483f3d2a77656056483f3d2aaa91867765564832867765564b483295867774655648403297877765625a5648327668534835a4947668534835766866534836359186776855534835978777594d403f2297867763594d403f22776260594d403f3522a391847467594a362a14847467594a14a79586767267594d4a2a14a99586766761594d4a2a14a9a39586766761594d4a2a14988277664a413f36342314a998827768664a413f3634231496878277664a413f36342314a2948677664a413f36343323147e6f674a406f674a403267484022a9a89786766867484022978676675448402276675a5448402197876f675a584d403d21a387776f675a584d403d21928677605a594d3f332a5a4c412c9e958474685a544d4c412c8474685a544c412c594b3e33220eb6a2938173676359584b4a0db6a29381736359584b4a47b09c928171653f9e9281716c653fa992817165453f6335baa7938173686335baa79381736863350da7938173636035857573634035958575736340350d59574b471f9284746659574b47361fa794827464471f968685766659574b47401f94867764595747403e35332c1f1bbaa797866e5e4a9786756e685e4a988275674a30754a0d94837666584a0d7666584d4a0d8774684c4a410da475654a330d92867767471f97775e59574d403d2c2b23221b14a9987f77655e59574d403d2c2b23221b1498877f77655e59574d403d2c2b23221b14827772655e59574d403d2c23221b14a3928677726259574d403d2c2b2723221b14928677625958574d403d2c2b2723221b14aa95928677625a593d362714a896877268655a593d3427148f8272673d3a14978272673d3a2b14988276644c3d3a148272673a1b14978272673a2b1b14988276644c3a1b14988073674d4941363512674d4941363512987d736349413635128771685a544d494741363512948675655a544d4b413e363512a7978675655a544d4b4a413e36351283675a544d4c4b413e3635128772685a54412b1295847473686559544d4c4b414036352c2b2823221b171413120e08a9987da9987d4ab9a9987d674aa9907f1aa9907f561a90857f561aaa907f1f1a675a0d907f5a230dbda18f7f4a0d8f7f564a0da9987f4a230d84746765419584767467654118bda09584767467656241230daa8b8575aa8f85751885750dbcaa8b854aaa8f8b854aa08f854a0d8f854a230d87684a9e8f7f564aa9987f564a2387766e67664135b2a09787766e67664135a097877f766e67664135a79787766e6766554135b7a59787766e67664135238776756e67664135a98777756e6649877766a59787777067661a97877770664a1aa9988777706c661abcaa7766491aaa8b86603eaa86603e8660453e8761603ebda8a49486635a594c4541948674635a594c4541a69586635a594c4945419586635a594c494541a9988365635a594c45418465635a594c45413e98867566625a4d4541353023b08677655986776559498f776559aa8f8677605934b3aa8f86776059349886777060593486776059342387716259342197876e675a41a197876e675a554134a19770675a411aa897807067635a411a978770675a41351a957b7364554d4c3635302c28232213aa957b73645a554d4c3635302c282322137b73645a5955aa9585847364550d8573645a550da87b766855369776686755360d987d75665a5536978375665a55360d66655718a697877465573c1897876e675936187b7465592b7465592b0d9686746559482b0d9c97876e6659582b8675665958532b9586756659582b0d776659584c4a2b0da5928677625a4d403a362993827768625a4d403a29685a4d403a342995857567534936351f8677675a534936351fa998857767665a534936351f92857667534d4936351f652c2b22a697876c65574c3c2c2b227565574c2c2b220d65574c2c2b220da7987d775e584c4b2c2b229787775e584c4b472c2b22978568584d4c4b2c2b220d763635221893765a4d4722181413120e857368675a4d4a68675a4d4aa8977d7068645a4a96867368645a4a1a775a4d4a495a4d4a49574a49947d76574d4c3e22aa8e8574584140359485745848414035857458414035a9987e766658414035987e7666584140357d76665841403522837668625854414035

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
  let labelWidth := (0x124936db6db72492dbb0 >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (restoreWord (finiteRowWord block (i%16)))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def active (i : ℕ) : Bool := decide ((8844 ≤ i ∧ i ≤ 14727))

private def kept (i : ℕ) : Bool := active i

private def rowOrder (i : ℕ) : ℕ := if kept i then (fields i).order else 0

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨rowOrder i,unpackEdges r.edgeMask (rowOrder i),r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 3 k E (witness i j)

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
private theorem diagram14727 {V : Type*} {G : SimpleGraph V} {a b : V} :
    (∃ xs, Placement G a b xs (db 14727).order (db 14727).edges) ↔ (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,1),(3,2),(4,0),(5,1),(6,4),(7,2),(8,4),(9,5),(10,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have size : (db 14727).order = 11 := by decide +kernel
  have edges : (db 14727).edges = ([(2,0),(3,1),(3,2),(4,0),(5,1),(6,4),(7,2),(8,4),(9,5),(10,5)] : List (ℕ × ℕ)) := by decide +kernel
  rw [size, edges]
  apply diagram_iff_marked_list
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private abbrev Good (i : ℕ) := (if active i then pairedRow db mask 3 21 i (rowActions i) else true) = true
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
private theorem page14 : Segment 14336 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page15 : Segment 14464 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page16 : Segment 14592 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page17 : Segment 14720 15 :=
  by decide +kernel

private theorem allRows {V : Type*} {G : SimpleGraph V} {a b : V}
    (i : Fin 14735) (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :
    guardedRowValid db guard 21 i = true := by
  by_cases live : active i = true
  · apply maskedRow_sound db mask witness encoded 3 21 i
    apply pairedRow_sound db mask witness 3 21 i (rowActions i) rfl (fun _ => rfl)
    have ok : Good i := by simpa using (append (append (append (append page0 page1) (append page2 page3)) (append (append page4 page5) (append page6 (append page7 page8)))) (append (append (append page9 page10) (append page11 page12)) (append (append page13 page14) (append page15 (append page16 page17))))) i
    simpa [Good, live] using ok
  · have dead : active i = false := by cases h : active i <;> simp_all
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (_connected : G.Connected)
    (distance : G.dist a b = 3) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (yes : (∃ xs : List V, xs.length = 11 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,1),(3,2),(4,0),(5,1),(6,4),(7,2),(8,4),(9,5),(10,5)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply local_search_from_marked_row (total := 14735) (root := 14727) G
    distance cap floor ordinary atA atB near db witness (by decide)
  · exact diagram14727.mpr yes
  · exact allRows 

end Erdos64BoundedCycles.LocalDistance3Region1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near yes
  exact Erdos64BoundedCycles.LocalDistance3Region1.complete G conn distance cap floor ordinary atA atB near yes
