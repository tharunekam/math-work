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

/-!
# Distance at least six between the marked vertices

The finite cases use the degree bounds at the marked vertices and their neighbors. Every certificate checks all admissible extensions of its named graph.
-/

namespace W402Shell

open SimpleGraph

/-- Any list of names shorter than the degree misses an actual neighbor.
Previously excluded names can be arbitrary and can repeat. -/
export W402 (missing_neighbor grow_one)

end W402Shell

namespace W402Shell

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

end W402Shell

namespace W402Shell

open SimpleGraph

/- The following two cycle constructions are from the canonical Erdős 64 R4
reduction. The W402 parent has a different reduction ancestry. -/
export W402 (cycle_of_ring)

end W402Shell

namespace W402Shell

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

end W402Shell

namespace W402Shell.EdgeMinimal

open SimpleGraph

/-- Outside the named vertices there are at most |V|-|A| additional neighbors. -/
theorem named_neighbor_bound {A V : Type*} [Fintype A] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x : A) (allowed : Finset A)
    (covers : ∀ y, G.Adj (f x) (f y) → y ∈ allowed) :
    G.degree (f x) ≤ allowed.card + (Fintype.card V - Fintype.card A) := by
  classical
  let named : Finset V := Finset.univ.map f
  have inclusion : G.neighborFinset (f x) ⊆ allowed.map f ∪ namedᶜ := by
    intro z hz
    by_cases inside : z ∈ named
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp inside
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨y, covers y ((G.mem_neighborFinset _ _).mp hz), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr inside)
  calc
    G.degree (f x) = (G.neighborFinset (f x)).card := rfl
    _ ≤ (allowed.map f ∪ namedᶜ).card := Finset.card_le_card inclusion
    _ ≤ (allowed.map f).card + (namedᶜ).card := Finset.card_union_le _ _
    _ = _ := by simp only [Finset.card_compl, Finset.card_map, named, Finset.card_univ]

theorem degree_shortage {bad : Prop} {A V : Type*} [Fintype A] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x : A) (allowed : Finset A)
    {minimum bound : ℕ} (floor : minimum ≤ G.degree (f x)) (cap : Fintype.card V ≤ bound)
    (impossible : ∀ y, y ∉ allowed → G.Adj (f x) (f y) → bad)
    (short : allowed.card + (bound - Fintype.card A) < minimum) : bad := by
  classical
  by_contra avoids
  have covers (y : A) (edge : G.Adj (f x) (f y)) : y ∈ allowed := by
    by_contra absent
    exact avoids (impossible y absent edge)
  have atMost := named_neighbor_bound G f x allowed covers
  omega

/-- If removing one named possibility from the budget exhausts it, the
edge is forced in every counterexample. -/
theorem forced_neighbor {bad : Prop} {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : A ↪ V) (x y : A) (allowed : Finset A)
    {minimum bound : ℕ} (floor : minimum ≤ G.degree (f x)) (cap : Fintype.card V ≤ bound)
    (impossible : ∀ z, z ∉ allowed → G.Adj (f x) (f z) → bad)
    (short : (allowed.erase y).card + (bound - Fintype.card A) < minimum)
    (avoids : ¬ bad) : G.Adj (f x) (f y) := by
  by_contra absent
  apply avoids (degree_shortage G f x (allowed.erase y) floor cap ?_ short)
  intro z excluded edge
  by_cases same : z = y
  · exact False.elim (absent (same ▸ edge))
  · apply impossible z _ edge
    intro inside
    exact excluded (Finset.mem_erase.mpr ⟨same,inside⟩)

end W402Shell.EdgeMinimal

namespace W402Shell.EdgeMinimal

open SimpleGraph

/-- A saturated vertex has exactly its witnessed neighbors, including in
completions with additional vertices. -/
theorem neighbor_image_eq {A V : Type*} [Fintype A] [Fintype V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (x : A) (saturated : G.degree (f x) ≤ F.degree x) :
    (F.neighborFinset x).map f = G.neighborFinset (f x) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr (edges ((F.mem_neighborFinset _ _).mp hy))
  · simpa only [Finset.card_map, card_neighborFinset_eq_degree] using saturated

end W402Shell.EdgeMinimal

namespace W402Shell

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

end W402Shell

namespace W402Shell

open SimpleGraph

theorem placement_name_injective {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (hi : i < k) (hj : j < k)
    (eq : name xs a i = name xs a j) : i = j := by
  have ib : i < xs.length := s.size.symm ▸ hi
  have jb : j < xs.length := s.size.symm ▸ hj
  have same : xs.get ⟨i,ib⟩ = xs.get ⟨j,jb⟩ := by
    simpa only [name_at xs a ib,name_at xs a jb,List.get_eq_getElem] using eq
  exact congrArg Fin.val (s.distinct.injective_get same)

end W402Shell

namespace W402Shell.EdgeMinimal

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

end W402Shell.EdgeMinimal

namespace W402Shell.EdgeMinimal

open SimpleGraph

/-- A saturated vertex has no additional named neighbor in a completion. -/
theorem nonedge_of_saturation {A V : Type*} [Fintype A] [Fintype V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {u v}, F.Adj u v → G.Adj (f u) (f v))
    {x y : A} (saturated : G.degree (f y) ≤ F.degree y) (missing : ¬ F.Adj x y) :
    ¬ G.Adj (f x) (f y) := by
  intro adj
  have inside : f x ∈ G.neighborFinset (f y) := (G.mem_neighborFinset _ _).mpr adj.symm
  rw [← neighbor_image_eq F G f edges y saturated] at inside
  obtain ⟨z, member, same⟩ := Finset.mem_map.mp inside
  have zx : z = x := f.injective same
  subst z
  exact missing ((F.mem_neighborFinset _ _).mp member).symm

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

end W402Shell.EdgeMinimal

namespace W402Shell.EdgeMinimal

open SimpleGraph

/-- An entry records how a proposed named neighbor is excluded. -/
inductive Exclusion where
  | possible
  | loop
  | saturated
  | ring (path : List ℕ)
  deriving Inhabited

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

end W402Shell.EdgeMinimal

namespace W402Shell.EdgeMinimal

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

end W402Shell.EdgeMinimal

namespace W402Shell.EdgeMinimal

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

end W402Shell.EdgeMinimal

namespace W402Shell.BitParallelReach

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

end W402Shell.BitParallelReach

namespace W402Shell.BitTriangle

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

end W402Shell.BitTriangle

namespace Erdos64ShellCycles

open SimpleGraph

export Erdos64BoundedCycles (missing_neighbor grow_one)

export W402Shell (EdgeList name name_at index_of_mem required Placement placement_degree name_append name_fresh resolve_row)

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

export Erdos64BoundedCycles (cycle_of_ring)

export W402Shell (edgeBit edgeBit_sound closed Dyadic closed_sound)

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

export Erdos64BoundedCycles (geodesic_position)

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

export W402Shell (placement_names)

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

export Erdos64BoundedCycles (walk_end_positions)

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

export W402Shell (placement_name_injective)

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
  let matrix := W402Shell.BitTriangle.adjacency mask n
  let old := W402Shell.BitTriangle.neighborhoods n matrix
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
def reversedClosingPath (layers : W402Shell.BitParallelReach.Cache)
    (pivot neighbor steps : ℕ) : Option (List ℕ) :=
  W402Shell.BitParallelReach.search layers pivot neighbor steps

def sharedRanklessResidual (idx pivot neighbor : ℕ) (old : Array (List ℕ))
    (layers : W402Shell.BitParallelReach.Cache) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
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
  let layers := W402Shell.BitTriangle.cache matrix pivot (if old.size < 16 then 6 else 14)
  actionsWithResidual old pivot seen (fun j => sharedRanklessResidual idx pivot j old layers) count 0 bits

private theorem sameBool {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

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

end Erdos64ShellCycles

namespace Erdos64ShellCycles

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

end Erdos64ShellCycles

namespace W402Shell.EdgeMinimal

/-- Find a branch in the increasing list of labels present in a 22-bit mask. -/
def growthChild (data label : ℕ) : ℕ :=
  let mask := (data >>> 5) &&& 4194303
  if mask.testBit label then
    let before := (W402Shell.BitTriangle.vertices 22 (mask &&& ((1 <<< label) - 1))).length
    (data >>> (27 + 20*before)) &&& 1048575
  else 0

end W402Shell.EdgeMinimal

namespace W402Shell.EdgeMinimal

/-- The low twenty bits select advice. The remaining bits hold a symmetric
adjacency matrix used to propose exclusions. Every exclusion still passes
the ordinary placement checker against the actual named edge list. -/
def matrixAddress (instruction matrix : ℕ) : ℕ :=
  (matrix <<< 20) ||| (instruction &&& 1048575)

private def insertMatrixEdge (matrix x y : ℕ) : ℕ :=
  matrix ||| (1 <<< (22*x+y)) ||| (1 <<< (22*y+x))

/-- The caller supplies the original adjacency matrix and pivot. They guide the
search only. The correctness theorem also applies to inaccurate hints. -/
def initialMatrixAddress (program : ℕ → ℕ → ℕ) (matrix pivot : ℕ → ℕ) (i j : ℕ) : ℕ :=
  let instruction := program i j
  if instruction = 0 then 0 else
    matrixAddress instruction (insertMatrixEdge (matrix i) (pivot i) j)

end W402Shell.EdgeMinimal

namespace W402Shell.EdgeMinimal

open SimpleGraph

/-- The marked vertices have degree at most two, and their neighbors have degree three. -/
def shellSaturated (n : ℕ) (E : EdgeList) (y : Fin n) : Prop :=
  let F := patternGraph n E
  (y.val < 2 ∧ 2 ≤ F.degree y) ∨
    (3 ≤ F.degree y ∧ ∃ t, F.Adj y t ∧ t.val < 2)

instance (n : ℕ) (E : EdgeList) (y : Fin n) : Decidable (shellSaturated n E y) := by
  unfold shellSaturated
  infer_instance

def shellRuledOut (n : ℕ) (E : EdgeList) (x y : Fin n) : Exclusion → Bool
  | .possible => false
  | .loop => decide (x = y)
  | .saturated => decide (shellSaturated n E y ∧ ¬ (patternGraph n E).Adj x y)
  | .ring path => closed n ((x.val,y.val)::E) x.val y.val path

def shellNeighbors (n : ℕ) (E : EdgeList) (x : Fin n)
    (why : Fin n → Exclusion) : Finset (Fin n) :=
  Finset.univ.filter fun y => shellRuledOut n E x y (why y) = false

theorem shell_saturation_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (y : Fin n)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (saturated : shellSaturated n E y) :
    G.degree (labelEmbedding p y) ≤ (patternGraph n E).degree y := by
  rcases saturated with ⟨small, lower⟩ | ⟨lower, t, adj, small⟩
  · rcases small_label p y small with eq | eq
    · rw [eq]
      exact atA.trans lower
    · rw [eq]
      exact atB.trans lower
  · have edge := pattern_edge_holds p adj
    have incident : G.Adj a (labelEmbedding p y) ∨ G.Adj b (labelEmbedding p y) := by
      rcases small_label p t small with eq | eq
      · exact Or.inl (eq ▸ edge.symm)
      · exact Or.inr (eq ▸ edge.symm)
    exact (near _ incident).le.trans lower

theorem shell_exclusion_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x y : Fin n)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (reason : Exclusion) (ruled : shellRuledOut n E x y reason = true)
    (edge : G.Adj (labelEmbedding p x) (labelEmbedding p y)) : Dyadic G := by
  cases reason with
  | possible => simp only [shellRuledOut,Bool.false_eq_true] at ruled
  | loop =>
    have equal : x = y := of_decide_eq_true ruled
    subst y
    exact False.elim (edge.ne rfl)
  | saturated =>
    have both : shellSaturated n E y ∧ ¬ (patternGraph n E).Adj x y := of_decide_eq_true ruled
    have upper := shell_saturation_sound G p y atA atB near both.1
    exact False.elim (nonedge_of_saturation _ G (labelEmbedding p) (fun e => pattern_edge_holds p e)
      upper both.2 edge)
  | ring path => exact hypothetical_ring p x y path ruled edge

theorem shell_ruledOut_of_omitted {n : ℕ} (E : EdgeList) (x y : Fin n) (why : Fin n → Exclusion)
    (outside : y ∉ shellNeighbors n E x why) : shellRuledOut n E x y (why y) = true := by
  cases checked : shellRuledOut n E x y (why y) with
  | false => exact False.elim (outside (Finset.mem_filter.mpr ⟨Finset.mem_univ y,checked⟩))
  | true => rfl

theorem shell_omitted_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : (shellNeighbors n E x why).card + (bound - n) < required x.val) : Dyadic G := by
  apply degree_shortage (bad := Dyadic G) G (labelEmbedding p) x (shellNeighbors n E x why)
    (placement_degree G floor ordinary p x.val x.isLt) cap _ (by simpa only [Fintype.card_fin] using short)
  intro y outside edge
  have test := shell_ruledOut_of_omitted E x y why outside
  exact shell_exclusion_sound G p x y atA atB near (why y) test edge

theorem shell_forced_named {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x y : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : ((shellNeighbors n E x why).erase y).card + (bound - n) < required x.val)
    (noCycle : ¬ Dyadic G) : Placement G a b xs n ((x.val,y.val)::E) := by
  have forced : G.Adj (labelEmbedding p x) (labelEmbedding p y) := by
    apply forced_neighbor (bad := Dyadic G) G (labelEmbedding p) x y (shellNeighbors n E x why)
      (placement_degree G floor ordinary p x.val x.isLt) cap _ (by simpa only [Fintype.card_fin] using short) noCycle
    intro z outside edge
    exact shell_exclusion_sound G p x z atA atB near (why z) (shell_ruledOut_of_omitted E x z why outside) edge
  refine ⟨p.size,p.distinct,p.pair,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | old
  · exact ⟨x.isLt,y.isLt,forced⟩
  · exact p.edges_hold e old

/-- Branch only on the admissible missing named edges at a vertex whose
known neighbors and all unnamed vertices cannot meet its degree floor. -/
theorem shell_exhaust_named {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : (patternGraph n E).degree x + (bound - n) < required x.val)
    (branch : ∀ y ∈ shellNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
      Placement G a b xs n ((x.val,y.val)::E) → Dyadic G) : Dyadic G := by
  let F := patternGraph n E
  apply degree_shortage (bad := Dyadic G) G (labelEmbedding p) x (F.neighborFinset x)
    (placement_degree G floor ordinary p x.val x.isLt) cap _
    (by simpa only [Fintype.card_fin, card_neighborFinset_eq_degree, F] using short)
  intro y outside edge
  by_cases permitted : y ∈ shellNeighbors n E x why
  · apply branch y permitted (fun link => outside ((F.mem_neighborFinset _ _).mpr link))
    refine ⟨p.size,p.distinct,p.pair,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · exact ⟨x.isLt,y.isLt,edge⟩
    · exact p.edges_hold e old
  · exact shell_exclusion_sound G p x y atA atB near (why y) (shell_ruledOut_of_omitted E x y why permitted) edge

/-- If every possible named neighbor still falls short of the vertex's
degree, some neighbor must receive a fresh name. -/
theorem shell_force_fresh {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (few : (shellNeighbors n E x why).card < required x.val)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((x.val,n)::E) → Dyadic G) : Dyadic G := by
  classical
  by_contra none
  let permitted := shellNeighbors n E x why
  let seen := permitted.toList.map Fin.val
  apply resolve_row G floor ordinary cap p x.isLt seen (by simpa [seen,permitted] using few)
  · intro j inside _ unused additional
    let y : Fin n := ⟨j,inside⟩
    have outside : y ∉ permitted := by
      intro allowed
      apply unused
      exact List.mem_map.mpr ⟨y, by simpa using allowed, rfl⟩
    have edge := (additional.edges_hold (x.val,j) (by simp)).2.2
    exact none (shell_exclusion_sound G p x y atA atB near (why y)
      (shell_ruledOut_of_omitted E x y why outside) edge)
  · intro room ys additional
    exact none (fresh room ys additional)

/-- A general deficient vertex branches over admissible named neighbors
and one genuinely fresh neighbor, regardless of the ambient order. -/
theorem shell_cover_neighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (few : (patternGraph n E).degree x < required x.val)
    (existing : ∀ y ∈ shellNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
      Placement G a b xs n ((x.val,y.val)::E) → Dyadic G)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((x.val,n)::E) → Dyadic G) : Dyadic G := by
  classical
  by_contra none
  let F := patternGraph n E
  let seen := (F.neighborFinset x).toList.map Fin.val
  apply resolve_row G floor ordinary cap p x.isLt seen (by simpa [seen,F] using few)
  · intro j inside _ unused additional
    let y : Fin n := ⟨j,inside⟩
    by_cases permitted : y ∈ shellNeighbors n E x why
    · have missing : ¬ F.Adj x y := by
        intro adj
        apply unused
        exact List.mem_map.mpr ⟨y, by simpa using (F.mem_neighborFinset x y).mpr adj, rfl⟩
      exact none (existing y permitted missing additional)
    · have edge := (additional.edges_hold (x.val,j) (by simp)).2.2
      exact none (shell_exclusion_sound G p x y atA atB near (why y)
        (shell_ruledOut_of_omitted E x y why permitted) edge)
  · intro room ys additional
    exact none (fresh room ys additional)

def shellStepOK (n bound : ℕ) (E : EdgeList) (step : ForcedEdge n) : Bool :=
  decide (((shellNeighbors n E step.first step.why).erase step.last).card + (bound - n) < required step.first.val)

def shellLeafOK (n bound : ℕ) (E : EdgeList) : CapacityLeaf n → Bool
  | .shortage v why => decide ((shellNeighbors n E v why).card + (bound - n) < required v.val)
  | .deletion _ _ => false
  | .high _ _ => false
  | .ring x y path => closed n E x.val y.val path

def shellGrowthOK (bound : ℕ) (db : ∀ n, EdgeList → ℕ → GrowthNode n) :
    ℕ → (n : ℕ) → ℕ → EdgeList → Bool
  | 0,_,_,_ => false
  | fuel+1,n,idx,E =>
    match db n E idx with
    | .invalid => false
    | .terminal leaf => shellLeafOK n bound E leaf
    | .known step child =>
        shellStepOK n bound E step &&
          shellGrowthOK bound db fuel n child ((step.first.val,step.last.val)::E)
    | .grow x why child =>
        decide ((shellNeighbors n E x why).card < required x.val) &&
          shellGrowthOK bound db fuel (n+1) child ((x.val,n)::E)
    | .named x why child =>
        decide ((patternGraph n E).degree x + (bound - n) < required x.val) &&
          decide (∀ y ∈ shellNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
            shellGrowthOK bound db fuel n (child y) ((x.val,y.val)::E) = true)
    | .branch x why child fresh =>
        decide ((patternGraph n E).degree x < required x.val) &&
          (decide (∀ y ∈ shellNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
            shellGrowthOK bound db fuel n (child y) ((x.val,y.val)::E) = true) &&
           decide (n < bound → shellGrowthOK bound db fuel (n+1) fresh ((x.val,n)::E) = true))

theorem shell_growth_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (cap : Fintype.card V ≤ bound)
    (db : ∀ k, EdgeList → ℕ → GrowthNode k) (fuel idx : ℕ)
    (ok : shellGrowthOK bound db fuel n idx E = true) : Dyadic G := by
  induction fuel generalizing n xs idx E with
  | zero => simp only [shellGrowthOK,Bool.false_eq_true] at ok
  | succ fuel ih =>
    cases item : db n E idx with
    | invalid => simp only [shellGrowthOK,item,Bool.false_eq_true] at ok
    | terminal leaf =>
      have term : shellLeafOK n bound E leaf = true := by simpa only [shellGrowthOK,item] using ok
      cases leaf with
      | shortage x why =>
        exact shell_omitted_neighbor G p x floor ordinary atA atB near cap why
          (of_decide_eq_true term)
      | deletion cut marked => simp only [shellLeafOK, Bool.false_eq_true] at term
      | high x y => simp only [shellLeafOK, Bool.false_eq_true] at term
      | ring x y path => exact closed_sound p path term
    | known step child =>
      rw [shellGrowthOK,item] at ok
      obtain ⟨needed,checked⟩ := Bool.and_eq_true_iff.mp ok
      by_contra noCycle
      have extended := shell_forced_named G p step.first step.last floor ordinary atA atB near
        cap step.why (of_decide_eq_true needed) noCycle
      exact noCycle (ih (p := extended) (idx := child) checked)
    | grow x why child =>
      rw [shellGrowthOK,item] at ok
      obtain ⟨few,checked⟩ := Bool.and_eq_true_iff.mp ok
      apply shell_force_fresh G p x floor ordinary atA atB near cap why (of_decide_eq_true few)
      intro _ ys extended
      exact ih (p := extended) (idx := child) checked
    | named x why child =>
      rw [shellGrowthOK,item] at ok
      obtain ⟨few,checked⟩ := Bool.and_eq_true_iff.mp ok
      have every : ∀ y ∈ shellNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
          shellGrowthOK bound db fuel n (child y) ((x.val,y.val)::E) = true := of_decide_eq_true checked
      apply shell_exhaust_named G p x floor ordinary atA atB near cap why (of_decide_eq_true few)
      intro y possible missing extended
      exact ih (p := extended) (idx := child y) (every y possible missing)
    | branch x why child fresh =>
      rw [shellGrowthOK,item] at ok
      obtain ⟨few,both⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨oldOK,freshOK⟩ := Bool.and_eq_true_iff.mp both
      have every : ∀ y ∈ shellNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
          shellGrowthOK bound db fuel n (child y) ((x.val,y.val)::E) = true := of_decide_eq_true oldOK
      have grow : n < bound → shellGrowthOK bound db fuel (n+1) fresh ((x.val,n)::E) = true := of_decide_eq_true freshOK
      apply shell_cover_neighbors G p x floor ordinary atA atB near cap why (of_decide_eq_true few)
      · intro y possible missing extended
        exact ih (p := extended) (idx := child y) (every y possible missing)
      · intro room ys extended
        exact ih (p := extended) (idx := fresh) (grow room)

private def shellMatrixReasons (n matrix : ℕ) (x : Fin n) : Fin n → Exclusion :=
  let row := fun v => (matrix >>> (22*v)) &&& 2097151
  let degree := fun v => (W402Shell.BitTriangle.vertices 21 (row v)).length
  let candidates := W402Shell.BitTriangle.cache matrix x.val (if n < 16 then 6 else 14)
  fun y =>
    if x = y then .loop
    else if (row x.val).testBit y.val then .possible
    else if decide (y.val < 2 ∧ 2 ≤ degree y.val) ||
        (decide (3 ≤ degree y.val) && (W402Shell.BitTriangle.vertices 21 (row y.val)).any
          (fun z => decide (z < 2))) then .saturated
    else match W402Shell.BitParallelReach.search candidates x.val y.val 2 with
      | some path => .ring path
      | none => match W402Shell.BitParallelReach.search candidates x.val y.val 6 with
        | some path => .ring path
        | none =>
          if n < 16 then .possible else
            match W402Shell.BitParallelReach.search candidates x.val y.val 14 with
            | some path => .ring path
            | none => .possible

def decodeShellGrowth (bank : ℕ → ℕ) (n : ℕ) (_ : EdgeList) (address : ℕ) : GrowthNode n :=
  let i := address &&& 1048575
  if i = 0 then .invalid else
    let matrix := address >>> 20
    let advance := fun x y child => matrixAddress child (matrix ||| (1 <<< (22*x+y)) ||| (1 <<< (22*y+x)))
    let word := bank i
    let tag := word % 8
    let data := word / 8
    if tag = 1 then .invalid
    else
      let x := data % 32
      let y := (data / 32) % 32
      if hx : x < n then
        let v : Fin n := ⟨x,hx⟩
        let why := shellMatrixReasons n matrix v
        if tag = 0 then .invalid
        else if tag = 2 then .terminal (.shortage v why)
        else if tag = 3 then
          if hy : y < n then .known ⟨v,⟨y,hy⟩,why⟩ (advance x y (data >>> 10)) else .invalid
        else if tag = 4 then .grow v why (advance x n (data >>> 5))
        else if tag = 5 then .named v why (fun w => advance x w.val (growthChild data w.val))
        else if tag = 6 then .branch v why (fun w => advance x w.val (growthChild data w.val))
          (advance x n (growthChild data n))
        else .invalid
      else .invalid

end W402Shell.EdgeMinimal

namespace Erdos64ShellCycles

open SimpleGraph

def shellGrowthGuard (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel bound i j k : ℕ) (E : EdgeList) : Bool :=
  W402Shell.EdgeMinimal.shellGrowthOK bound
    (W402Shell.EdgeMinimal.decodeShellGrowth bank)
    fuel k (program i j) E

theorem shellGrowthGuard_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k bound i j : ℕ} {E : EdgeList} (p : Placement G a b xs k E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (cap : Fintype.card V ≤ bound)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (ok : shellGrowthGuard program bank fuel bound i j k E = true) : Dyadic G := by
  let q : W402Shell.Placement G a b xs k E := ⟨p.size,p.distinct,p.pair,p.edges_hold⟩
  exact W402Shell.EdgeMinimal.shell_growth_sound G q floor ordinary atA atB near cap
    (W402Shell.EdgeMinimal.decodeShellGrowth bank) fuel (program i j) ok

theorem shell_search_conclude {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (reachable : G.Reachable a b) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => shellGrowthGuard program bank fuel bound row j k E || localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := reachable.exists_path_of_dist
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  rcases Bool.or_eq_true_iff.mp pass with removed | pass
  · exact none (shellGrowthGuard_sound G state floor ordinary atA atB near cap program bank fuel removed)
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

end Erdos64ShellCycles

namespace Erdos64ShellCycles

open SimpleGraph Finset

/-- The common-neighbor consequence of excluding a square. -/
def UniqueCommon {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ {a b v w : V}, a ≠ b → G.Adj a v → G.Adj b v → G.Adj a w → G.Adj b w → v = w

end Erdos64ShellCycles

namespace Erdos64ShellCycles

open SimpleGraph

/-- Four cyclically adjacent vertices with distinct opposite pairs form a square. -/
theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have cut := cycle_of_ring G [a,b,c,d] (by simp)
    (by simp [ab.ne,ac,da.ne.symm,bc.ne,bd,cd.ne])
    (by simp [ab,bc,cd]) (by simpa using da)
  exact cut

theorem uniqueCommon_of_no_square {V : Type*} {G : SimpleGraph V}
    (h : ¬ cycleGraph 4 ⊑ G) : UniqueCommon G := by
  intro a b v w ab av bv aw bw
  by_contra vw
  exact h (square_of_four av bv.symm bw aw.symm ab vw)

end Erdos64ShellCycles

namespace Erdos64ShellCycles

open SimpleGraph

theorem path_position_mem {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (i : ℕ) : p.getVert i ∈ p.support := p.getVert_mem_support i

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

end Erdos64ShellCycles

namespace Erdos64ShellCycles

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

end Erdos64ShellCycles

namespace Erdos64ShellCycles

open SimpleGraph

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

end Erdos64ShellCycles

namespace Erdos64ShellCycles.Distance10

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

end Erdos64ShellCycles.Distance10

namespace Erdos64ShellCycles.Distance11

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

end Erdos64ShellCycles.Distance11

namespace Erdos64ShellCycles.Distance12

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

end Erdos64ShellCycles.Distance12

namespace Erdos64ShellCycles.Distance13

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

end Erdos64ShellCycles.Distance13

namespace Erdos64ShellCycles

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

end Erdos64ShellCycles

namespace Erdos64ShellCycles.ShellDistance6

open SimpleGraph

private def blockLengthData : ℕ := 0x115e45bf6f365c97dc0004fbd1cb244a3211e9a5d1d114b43ea2da077900013477305622d359066e1d04993c550b079302400048b45fe7b6b994ce956bb6e230f6e1a1289990001deeb83a84b8f6512a1648b3d3498f5142ce2400065375513e9c16c5c8141209694863959d55a9f02a44e2a47a188631342d1bcc3282630a03e1728000708d118932c3146edb6e22d5256139a358c5900016da33827570a465285709456234d689271f6400000005868cbab32878c5442976188b069b4b080001563948c587e2d369a548975b92c80944e8ee5e0c30e48e2c0f53c92c2a1316463e3e0e72751da00027e995d3b9ea5771bbe3187a13c0f6f34ec76400064a1a2cf9f369a647c6240da8ac3926d5ee49000192bb371f231ff449bd545961a0db4bfb3a3a40000000559c6f485150af669d555aad93475e3f8000000023601fdd2821792d3f4ba6a157149748a000039a5492551e111003e35a5206db97a9e06f490001f33e65950f2da58312aa6c40b3c4ace11a5e40002cb56c8ccb2a55b064398b59283459ad60999000000019a9cb5acf9732539b8d9d200857d94e60000000091e83c721c3936539ed2607988a682a380002192885ab970b62d138ae4944b3dd4dcb952a688ed489095c0d6678594148520e30318a0160c5a000110506da690046423529eb62a1a53e606990e40001f914985e48c2d8a38371c86a6f36b112695900011ec829c68c4672aa1114af168cc5c8b419fa40005b1c709d7c1a4e0c4f38242684b1631ce4ca900019c895a409291979460a29478325f495459f64000000094d391b09780333e7be9315a5d79737c80001e27f329ac8c5d2c23920e81d9dd0ed62ec96400076440bab0502655a7d421dc502e431d9083390000a0c6a424d16953c12c743e1faa15b550d0ae400040a10721d198b8a858329fd547c329e62179900013e5e3f9d8aa6f2cb44d62c43a19a08c8311a4000148e8a5135c1810e5a169dd3d005727a12c190000000108ecdce5df7f893cb647208e1071051a000039970665a1489c5a3a1c36ea2bb558e85c3b90001c1488ea88a44e2d130b24947b5de4dcb4572688e5489135acd66c8594147d20e32320a8160c5a0001305072a69064329b54ea833446cb8694f95a4000608ec7a33221792315608e0dc6a1a9bce2c6900012a9f43b0093122d184967c4129c462912216400048a197c7dc878f129b871f0f4989e1546c6a90001e2f47023d71064a465e51828a51e0c97d25640000000957d94d391b09d80333e7be9315c6179800000002567bc5fd95ad1975623243a0edf62f6200002ec95d9102eac14099569f4d2bc771f10833900008cbea0245068d48944884824ac16b5f110d6400044a28821d14890a05a36a5d608436a0639839000146603f9e8aa732cb44d62c43a21a890831224000168e8a5135c1810e5a169dd49045727a12c190000000108f4dce5de154cb647388e28711d19de00002e0dcc029138b474386fd3576ab1d0b87a4c90002710d4410896452516cca8d3bb6db7164fa2a40000000c2745d2225c29eb844658231872c906c800000001beae0e49c8eda1c184f59da5fa425d8e00002c8a44e4314890cca1851b4ec713adced95190000e679b00f8b08c70b91fc7d169e0beb95139a40000000204031695056a61f222023366a91e7618000000022dfe0e1579f24abb071d5db224ccca06000037ae88e8a39370c04a161a4d46c37c368822900015302502a558ab863cadc9550bf478211e10240000000591e21256bb86fba40604229368b1e46800000001d8e50224b5cca8c19d5a976130b4d88e000000003236819f8a323c3e567b2923674f92778

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (162*i)) &&& 5846006549323611672814739330865132078623730171903

private def blockStartData : ℕ := 0x2666b98d765881925ce3e1e8c6da25868711e12948208e00157e17de95976b09cc436ffbdb9216c3b5a75f6721191c562ee584185de8568ea57ea158045412d43b04def52fd949c1d1e97458750e4441860fcff3daecf03b391d0d5a833478c5be2f920b192292709c8924ff089c82044478e41c2786777187805b7b147644adc10ec83a6f0c1f02b3908d4c1b14041440b18016680000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (18*i)) &&& 262143

private def blockData : ℕ := 0x6a1f21390de2e3000350fcde4f1f1800371b90df1bf0dd6001a89d1390bc86e5a802a66003713800a2cc00713f0dc6006e2f45e89d6a01586ec2f4cc01b8bd17800316600513b0dcb00d21790bc2a01513d0be86e580d217e2f45e9602b0dd85e581a8dcf0546e8ded05a1bb94300382200728152783486e43721ba9c88010ac0400020680883770400e07801539100218c0297c351b800040b0146e8dc00021480d42a8377286007034008000430804f1a43721b90dd4e440084e020001024061153b440094c0c83770400e05801539100217c02d9a0c78480050c1081bd298bc37d06fa2d8371c0c7824002a8c22a7688012781d54000093c08000052c12558e0c7824002b308a9da2004a7400004a7455d421153b440092c0ee80001258100000a38214b5466a0000acc2728a9cf4400ace90dcc6e8dc61bc115d2f4108a9da20048e074000048e0409d74108a9da20048a04000048a04455562a6a0422a768801296800012900000a708000052471f0d4c9d0422a768801208100001208105327d682b08a9da2004bc1000012f059495628ea000000a4c22a768801296800012900000a108000052471f0d1c9d08454ed100252d0000253a85c91f5a0437d70dd1bb585321e162c144528dc91d0196821153b4400948000094851a39392d063c240028422531434653a8cd400015984e51539e880159d94e11539e880159c6ea722004271be370000848000052786ead071e8ca49d186e49354f28dd1321895b7fbc52586ec37d244af68e064312b776f1390c7a393296765184d4e7a2005661228000566538454e7a200567786ea7220042786fc37000084863d19d14b3b19d0000526139454ef4400a4ee3753910020080e37c6e0001004059786e4b01a34b292519d0000526139454ef4400a480000526538454ef4400a4e3753910021f038df1b800043e0400002843c3700000a6341a34b29277461b924d53ca3744c86256dfef14961be92257b470321895bbb789c851c9a594b2848a000159dc6ea722004271be3700008480000525c1b800005243068e4d2ca69d9461353bd1002930928000526538454ef4400a4ef0dd4e440084f0df86e000109146967452cb65184d4ef4400a4c24a00014994e1153bd100293ac3730dd86e0a3402925a43721b90dc906ee0801db200a9c880105a0163651b19600009d0d2e37637c6e0001098111786e81d39b69b19600009b0800009b0eb8dd8df1b80004220400004f85c1b8ee6da9cd9946460000aceeb0dd4e440084b0dd86edb06e193736d4e6d4c6460000acee8000029231326e6da9cd89f9d186e42a9ed1ba264312b5fef13961bb0ddb60dc2e6da9e0cda96a3260000a4eb0a3728c87c17fbc3a4f28dca321905fef0e925cdb53c19b13f2ddc6ec6f8dc000213ae0dc74f266c49ba61b924d53ca3744c86256dfef14961bb0dcb06e1736d4f266d4b4d61b986ec37b06e14e806c49a689900009c9b1735d4e806d4b686e8dd1bf8a506ee50c00ec3004b814d9541a20dc41b883753910021a0a41bb8200760802a7220040a8059954361153b4400908222e375391002160e37c6e00010b0786ea2a4d9546c22a7688012e1000025c38dd4e440084838df1b8000424125706e000048c13a465d3611538d100293ac37539100203c02c3761b8000129000080f00ab60dc2e6da919594a6c0000ace88514e34400a4a82000149a00100525b383736d48cb4e9ba00004a46b16e6da91949e96c22a7344009ceb0dcc3761bac1b85232a0126e884d4e68801394c80004e75b1735d48ca814a92213539a2004e753200013900000a4c68e8575251c34132a0a038eb0a3728c87c17fbc3abc013ca3728c86417fbc3abc010f0d0704ca8348d186e42a9ed1ba264312b5fef13540586ec3700004276c1b854d1c341c132a0889a70dd4e4400863c37e1b800043150d04ca827548d6e8196928e1a099504e844d422a7344009cc22a7344009cc22c53dcf50027209b5dd251c34132a09d18b486e43721b841bb8200752802a722004390153e0d21b90dc86f70a906ee0801d4600a9c88010dc05f0da1b800023503437a1b9c2a8371b96251d32321a809e379611600013304c5e1bf0df86e706f629e68aea0000274248020090c092b22d94000005240000288b1e120014900001392401004a40000298c5b2b46c2b9743090f928ffff90b404d00001392401004a516d51a195cba09b251dbaf215808b2b86f1364a3eebc7cf00ade570da61219251fffe3e780490040129d8b6a6d682b94d94c60e95005200802560bdb4e69088c0002b3b19c12c7cbe48029246704cbc080293380001398ce096bcb23219f66c14925eda73746146e5190f92ff787488027946e5190c92ff7874880222914d0c378924553da3740c86257ffde272c3761b800009ced8370bda4d6eac28dc643e0bede1d27946e321905f6f0e90d06a68960dea5c04e38ef46525251bdaa5c0c2431c71ffeca4a46a5c04e38a746524900401292deee0f425837a970138e3bd19494946f6a9703090c71c7ffb29291a970138e29d1949d2401004a4f7707ba30dcc3761bb6c1b89883d34d44a19ce94d000004e4c7890009c800009c87bd3ad018f04800564206fbba0df4606e17a75ad1b0ae5ccc243e4a3fffe42468f5075a68c28dca321f25fef0e93ca3728c86497fbc3a4f4875a68d1b0ae590c243d2a3fffe40f01195cb209a951dbaf20780b46f2b9643090c4a8ffff903c04548d946c22c000273ac37539100212c3761b8000094d8370a3a23624d386fc37e1bb83726c4fa3508b00009cee90df86ea0dc6572c826a5476ebc84e983762a4a3362764d422c0002720000272000027243763c48004e786ea0dc6572c826a5476ebc84800009c983757149466c4f4b5e53218162c14918f04800564206e0000273be0dc65dc54d24b329b1398e863c48004e4206fa7037681b9a9a49665533627113786fc37e1b9c1bf8af0d2561ba9c88010f8161bb0dc00011d0545b06e24d468920001296c802009182df53392649a2b94d94c60e93d4d1ce49b269ba0000094b2ded4d1ce49d2d0ae6c223074964def469a065937bd34000013931e240027216f24dec937ac7890009cb441bef0de86faf612007cb0dd2b3ef24ded96f5841bef0de86ed7b09003e586eb3ef24dedd696b0a39990f8aeede20d02d61472321f15ddbc41a04c28dc643e2bede1cb200946f6c56a8e1e44026b0a3321f15dcbc41a046f8ac50c3c8805ac28c8643e2bbb788340d54cbc9bdb2940704989a1a19327d1ba03754d14993b26800009c8d1af6a68a4c9e9525a20dd8f0480056786f4370000253a60de0b42f6a68a4c9f9d717450653a50d00004541000046c163d200115042cc1d68d0c7890009d0840df5a5d06e228c0dc4c1d69a35a0000139d60b0983a240000029200000a4b1e1200149000009c8000052682c260e89d01a3130a67449a6d8f480046441beb837a1b800004e5ec2400f9306ef36930a674cb4d800023220ddc1ba83731e2400272f0400f9306ec56930b4a6754b5b000046441bb837a1bb4c1bbd4c239d126b600008ce8837706f437000009c9837571308e74cb431e2400272d0983a2924dd0b0e75a1a0206fbba0df4606e2621ce891ba92146c6a9713090f838ffffe4a441ba4851b1aa5c4c243e0e3ffff929490a36354b898487c1c7ffff252e0dc18377533d310e7549ab2a86f1360e3eebc7cade550da61219071fffe3e45853ad0dd63c9000948837d706e18377312d0d0b04ca827460a2349230657a9711360e3ffd7929081b9241954b889b071f6ebc94e8374906552e226c1c7dbaf252303714d312d0d0b04ca827460e26d0de21686f437728600716802b0690dc86e43791400020f0220ddc10038ac014dc3486e43721b800022e0800041a0445906ee0801c5200ae3632c000136165c6e00008a838df1bb86f4b02a753632c0001390000139571b80002260e37c6e706e000027254ea1bac7824002b200002724a301004a764d9d934e4ee8c28dca321f05fef0e93ca3728c86417fbc3a45a783d0000014963c12001598cf00004e5ba4bd3c1ee8c28dc643e2bede1d27946e321915f6f0e90f4f27a6c658000273bc370000448786fc372a73ad3771b8000238e37c6ee1ba0991468000129dc6e00008ce37c6e706e2a464d346e8000129358d48c9ad106e20dc41b800041c111641bab3286eae1be37c6e706e4a99946b74000094910100464cd48cda6800004e400004e58f120013900002524404011935e5b523332d30a37190f8afb78749e51b8c86457dbc3a469366d1a55a19998eb46800009498f240025200004a46aa663a2468d8552e46121f171ffff21268d2ecc7448d70df1be37383726664d0d6e8334b49b332323400004a400009498f24002523554b49b3325268837106e20dc61520deb2a8371b8000402071be3770dcc5828682652434971b800043c1c6f8dce0dc000111054b49c34132d234d00001290cb492d270d04cbc9a000009c98f1200139000025216eeda925a4e1a0994c46ce980000aceb1e09000ac828f776d492d270d04ca63a6146e321f05f6f0e93ca37190c82fb78748b2707a35ad0cb53270649a000013931e240027200002722de54c9c1b26f58f12001397946e321905f6f0e9d106fb8de86faf612007c98374acfc7bca99383e75c37e1bf0dd1d286b40cb2675a3400004a4c792001290b53267449a18f09000a49aaa6ddd4c99d320c78480052400000a4e8000052573f1eeea64ceb9d037c562861f278d9159a187ccbba9938d3aa494d8000159d68837e1bd0ddb60dd8b3f1eeea64e34e847786f8df1b9c1ba66506eaca0cb0d06cc48680002288000224263d2001144598868366646863c48004e4206fbbe0df4606e2a6621a0d9a93550b0f0d06ccc868081beef837d181b89887868366a46b0a37190f82fb7874f009e51b8c86417dbc3a780458366d0ddd06598836624680001290000252c792001290b553106ccc9b282a3746f437a1ba5ca5801d2402740ab6ca6058481a43721b80007c60220dc41ba5c9003a38054e8800f36015bb9b8b29816520d0000f84051ba37a85506ea0dd2e52c00e8a010000f32013737165302ca43486e4377c14ee200466040003df01906f20dd2e4801d0c02a7440079700b4939b8b2981672340206f4b62f0df41b842d8371a792737165302c11340206ec694c84833609c82c694c84833609b0f0df41b800009f8360dc6c29e49cdc594c0b0c5b183e4a71f1002a8be228000aa3193e0a71f1002a8aa437c6e8dd8d29909066c132100001370586ed2b0a792737165302c314e9183e4a635c53213ff760acce8f8b1a53213ab360acce9193e0a635c53213ff760acce8c694c84e0cd82b2437c6e8dd8d29909066c139000013961bb0edec29e49cdc594c0b1461228000565a53a2003e586ec37d0000f9b06f60dc2c29e49d5cdc594c0b145b67c14ee2004671be37000046786fc37d985853c93dbab9b8b2981638e8040ddc37d06ea2d8371a79273716553302c31361250000a4be51829cf880149d21b92e3746e000013a161bbcad29e49cdc5954cc0b1450928000525f28c14e7c400a480000526327c14e7c400a490dc0000298e3746e0000136161bd094d75f128000a4e90df71ba37000009cb0dca114f43e228000acb54e8800f961be80007cd837b06e19508a64ec60f929cf8801497c4a000293193e0a73e200527486f8dd1b986e9694f4848a0001597ca30538f880159d8c1f4539f1002923e850001491ff29694c9d0081bb86fa0dec1b8a3a9b183e4a73e200525f128000a4c64f829cf880149d081bf0df41b923a909140002b2f9460a71f1002b3b183e8a73e2005247d0a000293a7c6523eec2540002642f9460a77c40099092be0a771002220e37c6e00008882e0df86fcaf252a6c254000278be51829df100278800009e3193e0a77c4009e2f829dc4008f0e37c6e00008f09c0ddc1b800009c8db5a14928c1f2538f8801597c450001598c9f0538f880159d53a2003e586ec37000013610000f90c9b6b429648498d29909299b0564c694c8480cd82b221be3746fac3768c9b6b46c29a77453a2003e586ec37d0000f910653a6be25000149d7c14ee2004671be370000464e06ee0dc00004e45a574194b235f114000565a437c6e8df586ed193695d06534ec60f929df100272f8a80009cc64f829df100273af829dc4008cf0df86e00008c83a29d3486e4370000f681906f20dd2e4801c4402a744007ca02c82a1a0206f4ae2b837d06fe2d83719692412468081bb1a5321219b04941634a64243360930b837d06e00004b41b06e34f3d2d248349aac226000149dd21bf0de86ec694c84866c1290000252c376953cf4b4920d24a6c694c84e19b0526538458d29909f3360a4ca6c694c84e19b052653634a64270cd8292437e1bd0dd8d299090cd825200004a586ec3caa79e969241e7529c22c694c84f99b052653634a64270cd829329b1a53213866c14921bf0de86ec694c84866c1290000252c3761d3d2cf4b4920f2422600014900000a48000052486fbc37a1bb1a5321219b04a4000094b0dcb2e9e967a5a4904474040dce0df41b98b60dccb4929a0b236116000139d21bebc37a1b8000094b0ddea9e8a5a494d079361160001390000139d21b800009cf0de86e0000252c372b7b4a7a296925341311b088c0002b3a081b800009cf837281b9655bda53d14b4929a0a8ec22c000273ba437e1bd0dcc3754f452d24b4a6822268081b9c1be837b06e65a491d0591b08b00009ce8206fe0dca06ea9e8a5a491d07935089800052761360001391a7fb7b4a7a2969247413121130000a4800005276136000139000001493e8dbda53d14b4923a0a8ec2380004a7754e8800f961bb0dd512d270d06e6d8ca8252a23484b000094922000253afd4b392d270d06e6d8ca8253226805a96938683736c65413a29711a1a15452cb49c341b9b632a09d14d89b29e000052761130000a4e886ee0de86fa60dda2eae2a2965a4e1a0dcdb19504e8a7c494d8d29909c3360a4b1a53212066c1498458d2990933360a4b1a53212066c14910ddc1bd0dd8d2990903360a4983761cabab8a8a596938683736c65413a2908754e8800fc8161bb0dd217216c1bd837181a10b8df1bf0df86e0001e702a783400021e0e37c6ea7220043c1706ee0dc0003ca04f0d020df1ba37a551586ed3c680837c6e8dd8d299090cd82460b1a5321219b0498586ec4cd0106eae3746e00004a400009082c373c0106e0000149c6e8dd8d299090cd825c2c694c84866c12961b9e52eec226000149d906ec694c84866c129f06ea0df4606e0b4a94d8d29909c3360a4ca708b1a53213e66c14994d8d29909c3360a4c8370000253e0dd41b80000524606e186b5ba041be3746ec694c84866c122130dd8d2d4680837dc6e8dca9a952c936116000139d906ef06ea0df4606e29a95692d9374a7044009c9a42d352ad2594d268081bf837506e91d4680837c6e8dcc372a47534041be3746ed61b923aa74c000056761118000567641bbc1ba837181b865a3eee37c6ee0ddc1b80007e2d9941ba8dd1ba837506e9729600702020001ea0a6650d344500011966939266246a3746e4aa0dd41bb51d281a20dc41ba9d1001f8c837906e53a2003e6b9b61d120d14e8800f4786fc370000f454341b9b61d521ad0324341b9b61d523441b8837906f20dd104eb40dd064776c413a641a000109634a6424cd8212121d9504e8c290d01037ddd06fa303712f0eca827461c8d21b90de45106e20dd2e4801cd02bd81a0001ee0d0de86e972960072c0ac1a43721b88a0001ea0c837906e972400e481b04a1ba4a00008f0e37c6fc37e1bd2bd4b4168d000025200004b17c680009480002338df1bb837706e00004a4a5a0b4dd2500004a492000129634a64240cd8293a83db4b411200000a49380002524d000094ca6c694c84e19b052653c0000a4a11a16d2d04ce81a5a0e0891baf8a80009ceb1be37706ee0dd54d24b41c1526be340004a74000119e1bf0dd4b411d1235b8df1bb837706faa099b436280008c810d2704cc48d106e20dd9641bc837acaa0681759541a0000fc71be37e1bf0df5ea1d97435a0001e8e37c6ee0ddc1b8000232a4e1d9491a000004a4493876524dc6f8ddc1bb8374cccba0681d1ddd19995906aa090eeee8cccb4868081beef837d181b8978777746665e46e83243ba3332b21b8bc85f42f61bb0bd1816159203486e43721b8e0a20dc18156d8d88c0b0ae90358df1be3752c6249c7463c080786ea58c4938e8c78a02a477736362302c2b1106886e43721bd4280007860320dc0003ff0138377736362302c2b310d31be37c6e00008cc0a963124e3a31fe80b83752c6249c7463c1013928377736362302c2b511a14b8dc86f43791586ec4928377736362302c2b5134000004d858e0a001361c6e437a1b800009b82c374b8928377736362302c2b71031c05000ac800009a83be0dc206fa0dec1b8e5dc4941bbb9b1b1181615c8ce980000acebe228000aa2ab0dd86ea58c4938e8c7c80007ea03b60dc32d1f5183e4a58c4939e3a32b3193e0a58c4939e3a32b3437a1ba963124e3a31f20001f3a0df432eb91c99d30000159d286f43752c6249c7463e40003e741be865b62393a18dc86f437a561ba3429a00000273af837081be837b06e2d0ad7c45000159d61bb0dd86ea58c4938e8c7c80007d603b60dc30da374a1bd0de86ea58c4938e8c7c80007ce837d0c36c68274f894000527586ec3752c6249c7463e40003e76c1b83423e9183e4a58c493bc746526327c14b1892778e8ca4d0de86ea58c4938e8c7c80007ce83700000a4860b42393a0c7050009f0f2f837081b9a9a9a0a9193e0a58c493bc74650849590a6a000000a4b1c0a001492327c14b1892778e8ca62000014c690a6ba01172a7ad3e228000aceb0dd86ea58c4938e8c7c80007ced8370d1b95327407ae53d6c2450000aced0de86e0000f9d06fa346b94c9d0d71b90de86ec374b4a7a69f128000a4eb0dd86ea58c4938e8c7c80007ced8371716eb4a6c9183e4a58c493bc746526327c14b1892778e8ca4d0de86ea58c4938e8c7c80007ce83700000a48c1b8b75a53a75f15000139d61bb0dd4b189271d18f90000f9db06e19d694c936307c94b18927f1d19398c9f052c6249fc7464e686f43752c6249c7463e40003e741b800009c8b8ae675a53a5bab0dd86ec3752c6249c7463f8496c1b84150d7c14b18927c74646686f437a1b80007d0e8370000471325168248d348a0002326ea4a2928b41a4d50de86f4370000f21d06e2d883a1ba0644127d0d3e0a58c493e3a32327c18e52c6249fbd191901d97924127646800011931c50008c84a9a497924127e4dc6f8df1ba963124e3a31fd03c37299b281ac3761bb0dca2d8370e8e66c48371be37c6e4aa58c4938e8c7e40b8372837b747336a435a106e20dc41b800023899392837b747336111a3449000094b3d1c9bda093d268000013931c140027249000094bded1c9bda093f2d68323d93e86800011931c50008c892ef64e48d069b2a25dec9d934340000272977512ef64f4a74c0000567431c05000aceef837281b8c0dc675dd44bbd93f3a106e20dc41bb2941506b1be37c6e0001021706e30483a1a6865938241246800004a4c70a001292d4c9c120b268371b8837d06fa60dd8aeea64e09069688a0c983400021c263940021c2243a86863850009492b2f83712f0fa3469acb3d2f0e49a000004e58e0a00139000004e6decf4bc3b29d30000159d8446000159d6f0de41be837000025260dd8742f67a5e1e9d67a1172f0ea648d6dc37906fa0df4c1bb8cbc3a3923423ba8346ef83710eefa1a0d648d87772468d0000094caa8d877764d6f5bc37906fa0dc000119306ec379551b0eef49b00000a480000293bc37906fa0dc000119306e72ef2aa361ddf9d106e20dc41ba41363027640da1bd0de86ed06e5d1cd04d8c09f906b1be37c6ee1bf2c0c0ba39a09b18138886eb1be37c6e706e00008d099381747341363027311a00000253adb492702e8e6826c604ea2686a00002520000272b77492702e8e6826c604ee2c7014002b3bbe0dca06e30370cebba9a498938180757363625a544a47302b2248674c0000567400000a4b1b8837a1be983771cebba9a498938180757363625a544a302b22387418e05000a4b7c1b940dc606e2eea692624e160601d5cd8d896951291cc0ac89216ef0df86fc3730300eae6c6c4b4a8948e74605645e21a000008c9b6624e0601d5cd8d896951291ce8c0ac88611a3400008cacc49c0c03ab9b1b12d2a25239d1815910c26f0dc86ec602d0bec1b9c01a106ec200630802bd806a41b8280a89e85f437380d310298400c5d006e06b5f40010040485e082e2f45e240ac2f3835af500044a0486e50ad8500043e071ba378010040380586e9f86b5ea00088c090dc000111816c280021d038dd1bb8b0020080500b0ddf1ba99492164f68d864422bf76f13d0445000012f0651808024a094f9a0000268a32c000132124858bda36191092fddbc4ec18cb00004f863253b22004c852800025a0c80200918238bc5000009c800004f1248593da3619108afddbc4e41000013a153822004f1000012b065180802420a6fa0ba54d53822004d124851c4c88497c2de26e08f54a6a32c000139232c0001398c94ec88013924851c8c88457c2de2723de556b54391848845c7ffc62580224858bda36191092fddbc4cc125000049419004012612a2594d50e461221171fff192248593da3619108afddbc4e400004d125180802527bd96d2872309108b8fff8c91242c5ed1b0c88497eede2725d22e1ccc24424a3fffc79b00a500004a6401004a4f9f7b2c4e8e464422bb78648490b17b46c322125fbb789c8900401291c49a9a3919108aede1929c86e322115f6f0ed201248593da3619108afddbc4e6721b9464422bfde1da4020000254328c0401297bd93d6b5362a0008d0e994af02a340000491248593da3619108afddbc4f10000252a70880124400004a4f55530249a29c08801496e80030f4010de5554c0b25b86251c26464e46c540011c7479681d0599123919108af76f1144522472322115cede2288ad22472322115eede228958448e464422bddbc45110a91c8c8845776f10f0651219104b37078d009d554c9c0baad23849892846c0021a09b15000464708ac28621280a2400c370062354690ddb0a00085838dd1bf2c008021180b0dfc2a86b512996202008d095e154680000948000094a9c22004a400004a6202008b09eaaa6149345381100293ba641b6001050495500ac4b4d2202008cbcb402b1234c68dc64422bede1d26346e519108aff7874b6202008cf938056244a11b000848708ac28621288080233e36015891a538880119dd320db00084a40c02b121ad0569895818056a4680000948a708801293554c4ac0c02b726b6a7088012946faa8000232da1bb943003a756aaa625606015b93600004a486ea7022005254e22004640000149538110029220ddc1003a54e04400a4ad2aa625606015b9d6dd0df40001196941bb943003a75554c4ac0c032ab08b64521be3746e50ac379834458400041c120040101812b61a00008f0c200020a094e22004785002008040b63415000084ea000c96551a9534000004e40002120000272a7044009c80032400004e46f2d2a496800004275a6a5934d030dd60dc54a069a35c3715e5754a032d053822004e5a2a49f4d840004312004010305a19434000084e96550e26121b071dbff212558651a0000424000094a4832a9713090d838fb7fe4a4b2a8713090d838edff9095a886d3543618486bdc7ffc60180270d86121af51fff18060095d941ba82ac3c2bb121a00008a253888011445878576246868000427400193aa3530f0aecc9a161e1a15d990d0000084e8003275461e1a15d991a1171b800079602e1be8aa6aea0d000043871b800079202a722004384e0dc000212e160d5c90d29c22004984000212cab06e2624e160d5e91b08b00009cea9c1100272d09c9893858357e4d6884d80004d121ad2a672624e0e0558b14400000a4c226000149109b00009c94d69533931270702ac58a3ad03a99c989383562c11374437000042746552c86121a971dbff21220dc6a589c74c8c84c14c49c1c0ab1816088d6370000f93837d6ccac584834000109d583710702ccac59486ee8131170702ccac5822342480004a485a9a2988b838166562c5135a2480004a4b7b534531170702ccac58e2000002926800004a74a7a17b534531170702ccac5923a02b1d16120d0122b1d16121a04563a2c246c658000273a29c1100273c3769563a2c24d6be80021608837b1786f437b06e55d41a1b0a00084828190936065100af2ba8686c280020e0c6053212cd81e3028190936064f00e5751a14e088013e152f2d837b06e15d4d7b591940a6425ecd8292f6b251814c84bd9b0526302990966c0ff05af0a000a4aba0001fe0f0df86e000026c2a35cafa7b591940a6425ecd8292f6b251814c84bd9b0526302990966c0fd05af0a000a48000052400002920001fa0a9c0880149e1bf0dc00004c86835cafbaf6b232814c84bd9b0525ed64a30299097b360a4c6053212cd81f60b5e1400149d0000fb05c1bb837000013935cccae4b740d906f20dc6a589c709919395935cccaec87b591a40a6425ecd82923681400149d7b5928c0a6424f66c1593b64d73332abd3a3774000213a52573ad340d106e20ddc1003a5015b5730d340d0000139906f20ddc1003a301772ae6049ed64650299093d9b0565ed64a30299093d9b0564d7828002b20000273a728600748ccb95730674634a64259b03e84f06e82a42c0e869f0634a642766c1191f0531ae29909fbb04643b312f0b02c8d000023229c44008c92625e16059347c18d29909d9b04647c14c6b8a6427eec11925d4c4bc2c0d2d634a64259b03e40003e786fc37d52ceba87857571574d2c51d217a4836b16e861f7038bd17dc2b0bce0690dca15241bd8b7430fa81e1ba37782007d40b0dd3b0690dc00020302920dec5ba187cc0f0dd1ba4836b1674310181782007cc0b0df61a4b4a8100040204716041b58b3a18804095b1a00004b18470000930a240010f0508a9da200498508e00012506241b58b3a18878237cd000025200004885020008494e1100244200002460c0836b1674310935e28000094c2380004b1448002160a1153b440096284700009083120dac59d0c42c14db397550a708801245ca69851b08e000129108a9da2004a508e00012934c29aa1c4c243e0e3ffe30d8051200084908e00012618906d62ce86212578651aa1c4c243e0e3ffe325020008488106d62ce862126aaa98624d50e26121f071fff19289000424aa11c000253120dac59d0c424d7755530cc80920dac59d0c425ba000c9d50e7ddd554c353a0000109686d62e86193a99775553250d4b49502000830a041b58b3a18830e7d51a00004a554480021244836b167431092b3ea9a00004a400004e5120008494e088013944836b1674310935e3eeb4000094a24001092241b58b3a1884b4b3ee9aa1c0c243e2e3ffe32470e06121f151fff1926987dd1a4374906f62dd0c3e51b9e0801e20b0df3b2834a7110022c2650dac5d0c3028051d943401e97957624680d55532f2aed49b29e00005277468ab7955532f2aedca53c0000a480000524000029229c088014900000524a2de5554cbcabb73b437027658d0d21bb4106e41cbc93b2c323441b88ae0de86f60dc96281a3d0003e4799093606496b93896120d1e8001f23cc849b0326b93896121a3550000f91b58ba186494dc9c4b091a0000094800012953844009480007c8dac5d0c324e99c9c59d8934b0acc4d0a70880129d272716762594d2c2b311a007699c9c59d896534b0ad44d01b6f699c9c59d896534b0adc5a1b3b12ba69615f20680e3b38b3b12ba696159883411d9c59d895d34b0acc434538440094b5c1b93b38b3b12ba69615988d84580004e75a15691d9c59d895d34b0ad44d84580004e400004e4000027253822004e4b7b48ece2cec4ae9a5856e2d12c60063603701ad760007e40e42e2f217d0bd85e7034615afc000fb81c6e437a1bbc2b0ddbb06800040205ae60008040b5f8001f5038dc86f43700008340b0df61a4a4100021e0d2945714ad8d0000258914000868308e00012618454b18927c3a324c28470000918308e000125046f52a680001292080010900002442a58c49381d19221000012900002526bca9d000012922800109847000096308a963124f87464b142380004a611c0002529b6754ee8d52c6249c0e8c94b4d30a3442380004a61152c6249f0e8c94a11c0002526a998d34698990f82fde19245000212211c0002523f06a34698990f82fde192410002120000094b5541e9a34c4c87c17ef0c922800109108e00012935dd541929528000159ddc6e34e0dc79f775506cc9f0e000f98be1c001f304000849b9f546852c6249c0e8c94e93060064b3e28d009ea5f34d00f7b52f84a74c0000567445000213ad29b42f6a5f19d6bf0003d41c6e437a1beb0df3ba83452c6249c1d1919d31eee000f3055dd43401e97967724680d552f2ceeece2ac226ca78000149d354b1892700e8ca4b552f2aa5e59ddd9c558c529e00005240000292000005254b1892700e8ca4a963124e01d1949000005268979552f2ceeece2ac63ad73000427786e20df41bd837cece2daacc8346c1800212260643dd81929cece2daacc868d830004244c0c87bb03274c4bbb38b6ab7234000042775a54a9989776716d56113645c6e437a1bb0de606be0003dc1025c1af8000f50418ab8680001e60e894a98d00003c410000252a58c49381d1929000012c529d4d21130000a4e94b1892703a325243768837d5ab9a7d08454b1892730e8ca4a963124e01d19490000129c6e52c6249c03a3293c3752c6249c03a3292a3c8b9a727423028d068f53b069a0000013952c6249c07464e75ed3b0121088c0002b3a10dda20df56b42f69d819d00007c81636a8684685034071ddd9a0906823bbb34121a0c37dddb06e1ddd9a091ba0dd13d0be86e4aca7401a42fc5e8bd85e5251caca5900d21be3746fa82b0dd3569251caca6901a437c6e8dfa1400076602c37ad0ceb4928e5652220680001fb02585168675a49472b291106817a1e05a19d69251caca5443424569897878168675a49472b29911a000012705cf180013c75c6e4a00010281e1bf2a954cc4bc3c0b433ad24a39594d89a000012973c60004e400004e71b800009e2a6014009e200010181706e0000274256d53312f0f02d0ceb4928e5653a28c8c000159d186ea6005002b2000026c3a1936dba31bea980500272706e4cca6800004a5cf1800139de1b9c1bea9354d8c98000293a30dc00004e745b26eb5a0d00000a4aa60db2693a0000129386ea6014009e3a93a53434a600a005277652d8eb41193000052519298c2801498c980002931930000526373ed8e89d0e78c0009ced0df4a0dc209d69a34a5568351a000009494c05002520000253aaaa60c9346375300500293a000109555e5554c1b294d8000159d000025230dd4c00a005640000293a326f2aaa60e9d073c3000293a8df54376b05e5554c19d52073d4c0d400a4a98028014921ba9802801490837298028014951c8bcaaa9833ae74c6e0000424c5c1e8d186e0405069c370c0bda0121ba825d549893817b40a4680000949088c895e14312c61150d844af1e18963088c895e1431296d9893817b40a4d0000129000004a54c050025200004a65e4c49c0bda072d1aa60280129d92702f680c8d6c42232257850c4a616624e1205ed0391ad09555331270902f680626ac28545750340003d204a614007a4091ddd95c9068c6fca3225650c3a60786f62a94340bbbb2bd21a31b80002342a6050023423225650c3a205c1b80002320a98938681777657111a14c02801321000045c1251534931270d02eeecaea26c64c000149d0d555abaa692624e1a05ddd95dc5193000052400002920000014953005002920000149a6aea9a49893868177765771d8c98000293a14c01400a4eeafaea9a498938681777657916b7ba68c555486049a386e706fa9354340000233a13546837556aa713493400000273a00002736f6f2aa7136900000149d7c03000159530a003e51bea86fa00004a622f6f2aa7136900000292f8060002b3aa614007cd0dca0df40000948bdbcaa9c4d4ce7470dd4c0a0046749d28686ebaa874a340000094a980a004a4000092200004a61d29a2980a004a5f018000a4ea985001f28dc00011950df7580e95a092275a346d4c2800f946e00008ca86ed60913ad344675034c6e70dc95499d41a000021210d06ce48698dda706e000109327170d06cf48d6c3552aa924e2e1a0d9c44d386ed59ceb41a20df86f437b06f55d4b40685d5752d035a55752d06811455d4b4340bd2722aea4c8d0d69391575264d000004e5f018000a4e80004141e1baa00008cf0df5529391575264000009e2f80c00052400002920001030786e0000149530050029200008cf0dc0000288d0b424e455d4a9d000004e5f018000a4e8000427c1b9c1bea939157524da5a000009cbe03000149d2980280149d32722aea4754b434d5691575224d025752402434b06e0575240246e86eaa54ce4c49c33fbbbab431ad2b2924a2a01e9c9a9a14910bc426800009c8000009ca98050027200002732a672624e19fdddd5a18d695949251500f4e4d4d0a4885e2100000272f8060002b3add54a99c9893867f777568635a56524945403d39353429221788740bbbab43331ad2b2924a29e9c9a9a14910b9420d213ff80ac37617a6600340057e80242761bac00d61bb0dd8c05617d83718034c3761003184015ec034c370901484e60dd85eb01a6a05308018ba00dc0d6be8002028090bc50521790bc68144179c1ad7a800225024372856c28002018090dc86e20de00401016014fc35af50004460486e000088c0b6140010040486e43771641bc0080202402f8dd4ca490727b4ac12e303fbabc9e8222928c0401250400009782a7cd0000134519600009909241c5ed2b04b940feeaf2760c65800027c31929d910026429004012306500004b412c60000139000009e2490727b4ac12e303fbabc9c8200002742a7044009e24a30100484100002560cdf433ef09d2a6a9c11002688490658897281f855e4dc17aa53519600009c919600009cc64a7644009c8490659097181f855e4e5ea95aa2c8c243a303ffe312c011241c5ed2b04b940feeaf266089004012619400012505512ca6a8b23090e8c0fff8c91241c9ed2b04b8c0feeaf2720000268928c0401293dede4b1251646121d181fff19251ab491c59190a64ff709c973928b43090e8c0ffff1e7c0248020094ca000094bdede4b13a59097181eaf1921241c5ed2b04b940feeaf272480200948b126a696425c607abc64a722b84b8c0fd5e3b6804920e4f695825c607f7579399c9c55984854607fff1db402946020094800012a17bdbc9325ad4d8a8002343a32abc0a8d00001244920e4f695825c607f75793c4000094a9c22004910000094bd554c09268a702200525ba00061e8023555302496e2990a09ac1391b15000471d1e5a0740e64496425c607dd5e4510c892c84b8c0f3abc8a21b4892c84b8c0fbabc8a23611259097181f757914528904981d94e3c880483496425c607babc80c09d554c9c0baad22871892846c00201026c54001192c1710a3085202890030dc0188b51a20ddb0a000878243721bf2c8378010042701f0aa1ad44a4404011a165578551a00002520000252a708801292202008b080001297aaa98524d14e04400a4ee8c836c002120a5e5554bfaad2d3488080232f2cfeaa48d31a57097181fabc7498d715661215181fffc74a202008cef937f55244a11b000848b05c428c21288080233e2dfd5491a5388801121692800184e009817f55243405e9891817f55a46869aaaa6624605fd5444d94f0000293a5381100293ba320db00084bbcaaa99891817f55316c8370382007498372c817f5536643641b835c1003a4c1bc9896817f5536e4688371a3534f312d02feaa6c626ec64c000149d106e000004e58d715661214981fffc74986ef36b534f312d02feaa6ca2d91441b90dc86e50b20de60d1161000107044008020302ad86800023c308000828253888011e12004010081d8d054000213ab28003254734000004e40002120000272a7044009c800009c8003246d15a0000109dd164534010370c0dc2029a34437158206b414e08801396829536100010c4400802060e8650d0000213a2c6a2c4c243a0d3b7fe4255619468000109000025292146a5c4c243a0d3edff92916351626121d069dbff2136a6a218935456184873da7ffc67f009c56184853da7ffc67f0095d941ba82ac3c2bb121a00008a2538880114458785762468680004277400192a30f0aec49a161e1a15d990d0000084ee800325461e1a15d991a11441b800079602d1586ea6aea0d0000438441b800079202a72200438400010961bb8583572434a708801261000084b28606e2624e0e055691b08b00009cea9c1100272d0a99e98938381551135a2136000134486b4a99e989383815531000002930898000524426c000272535a54cf4c49c1c0aa98eb40ea67a624e0d57937520dc000109d28d4b21848725a76ffc84954b321c9ac109306f0531270702aa65c8d08370000f96b0ddb32ae834000109d0c0dc41c0b32ab21bba04c46c1c0b32af2342480004a485a9a2988d838166553135a2480004a4b7b5345311b0702ccaaa2000002926800004a5aa7a17b5345311b0702ccaae3a02a9e6834048aa79a1a04553cd1b19600009ce8a7044009ca40dda554f34d6be80021608837b1441b8837081b9572bd0686c28002120a0249ca3193402bcae57a1a1b0a0008383180c493b28c78c0a0249ca3192c0395caf46853822004f854bca9037181b8572bd35ed64650189277b28ca4bdac94603124ef6519498c06249d9463fc16bc2800292ae80007f8220dc00004d8586ea360ae5649ed64650189277b28ca4bdac94603124ef6519498c06249d9463f416bc2800292000014900000a480007e82a70220052441b80000990b0de8360ae564ebdac8ca03124ef6519497b5928c06249deca3293180c493b28c7d82d78500052740003ec1106e0000272c37360ccae56cb740d106e552cc8704d609c983759360ccae57487b591a406249deca32923681400149d3dac94603124e7b28cacbb64d83332ab95f3bad37528c06249eca3212aaae785649a06883770400e9404c1badab991592681a000027220ddc1003a301306eee55cc8ad93dac8ca03124e7b28cacbdac94603124e7b28cac9af0500056400004e74e50c00e919972ae64574e8c68c493b28c7d0995a83741561604ac90d00004645388801192c2c09592347c18d18927d9464647c14c6b86249fed19190e4c4bc3c2bab82ba695a89a3e0c68c493eca32323e0a635c3124ff68c8c92ea625e1e15d5c15d34adc406b1a3124eca31f20001f220df586ea59b75312f0f0aeae0ae9a5723a42f490ad5b1d183ee0485e42fb85105e703486e50a9215eb63a307d4090dc86e20dde0801f5029d83486e00010181490af5b1d183e60486e437490ad5b0e8c2030320dde0801f303b0d25a540800201022042b56c3a308040b8aad8d0000258c23800049851200087828454ed10024c2890ad5b0e8c21e0c23800049412be680001290000244281000424a7088012212042b56c3a3084800012305af1400004a611c000258a240010b0508a9da2004b12242b56c3a30858308e000121066d9cbaa853844009223974c28d84700009488454ed100252211c000253a614d51626121d079fff185c028900042444856ad87461098470000930abc328d51626121d079fff1928100042440856ad874610935554c3126a8b13090e83cfff8c94480021254890ad5b0e8c21308e0001296bbaaa986640490ad5b0e8c212ddd00064a873eeeaaa61a9d0490ad5b0e8c212d6800325a6eeaaa64a1a9692a0400106140856ad87461061cf6a34000094aa8900042444856ad8746109567b534000094800009ca240010929c110027244856ad87461096bc7bd68000129448002122242b56c3a3084e967bd354581848745e7ffc648e2c0c242a2f3ffe324d30f7a3441ba4857ad8e8c1f243748377820078839d941a538880116132856ad9460c02018eca1a0134bcabb123406aaa9979576a4d94f0000293ba0d55bcaaa9979576e529e00005240000292000014914e04400a4800000a4d16f2aaa65e55db9d21b813b2c68688376818378397927658646883711441b8837081b92b50347a0007c8f124e518c92d72702b241a3d0003e47892728c64d727067634d2c2b110d1aa80007c8ad5b28c192a6e4e0cec69a5856223400001290000252a708801290000f915ab6518325d3393833b1a69615989a14e1100253a4e4e0cec6b29a58566234016d3393833b1aca69615a89a06aded3393833b1aca69615b8b436763574d2c2be40d02c76706763574d2c2b3106823b3833b1aba6961598868a708801296986e9d9c19d8d5d34b0acc46c22c000273ad0ab48ece0cec6ae9a5856a26c22c0002720000272000013929c11002725bda476706763574d2c2b71689630031701b80d6bb0003ea06a1485e42f105e20bce06f8ad7e0007cc090dc86e20dc41bac2b760d00008682d7300043416bf0003e20486e437906f20dc00020903b0d252080010b06945164556c6800012c48a00042418470000930c22a594c84e1ec1261423800048c18470000938257a9534000094904000848000122152ca64240f60910800004a4000094b5e54e800009491400084c2380004b18454b29909c3d8258908e000129847000094cdb3aa7746a965321207b04a46e9851a211c00025308a965321387b04a442380004a754cc69a54c44b83cfd78c922800109211c0002522f8351a54c44b83cfd78c92080010900000949aaa0f4d2a6225c1e7ebc649140008488470000949aeeaa0c94a940000acee90dc68c373cfbbaa8367445000218e908e000129577c51a228001044000094a965321207b04a4847000094bd53e6927c38003dc18be1c001ee0be0c001ee0c1000212260c00cb818977b67246b5f8001ea090dc86f20de41bee775068a594c8483d8233a31eee000f306bba86804d2f2cee48d01aaa5e59ddc15793653c0000a4e9aa594c84807b05274a979552f2ceee0aa2294f0000292000014900000292a594c84807b05254b2990900f60a48000052544bcaa979677705511d6b9800213a20dc41b840dc206f9c1b5549068d830004244c04f3b4632539c1b55490d1b060008489809e768c64e9897706d55a46ee8d0728c04f3f8464255aa6625dc1b5579364521b90de41bc837981af8000f704095d941af8000f5040c5aeca1a00007983a12aa3b28d00003c410000252a594c8481ec1290000096329ddb4d21130000a4e94b2990903d82524376eb0dd6ae69dd8908454b2990930f60a4a965321201ec149000012921b94b2990900f60a4a965321201ec14961ba8f22e69dd99d08ecbda341a5d4eecbc49a0000013952ca642407b04e75ed3bb2f321088c0002b3a10ddbac375ad0bda7765ea740001f2038ecdba1a11a140d0247768d06823bb46868040df774606e1dda34690bc85e427105e4b09f401a42fb06e60dd85e52514b09d900d21b90dc86e20df3054c5a565549452c271101a43721b90dfa1641b8000ec4062d2b2aa4a296138881a00003f6056145d56959552514b09cc41a05e8781755a565549452c27710d0915a625e1e05d56959552514b09ec468000049c173c60004f1d49486e00010281e5306ea553312f0f02eab4acaa928a584fa26800004a5cf18001390000139000013c486ea6824009e200010181000013a1306e56d53312f0f02eab4acaa928a584fe28c8c000159d14d01200564206e000026c3a1936dba3486ea6824009c860dd3329a000012973c60004e7486ed4c1ba595363260000a4e810370000139d16cb3ad68340000292a9876cb24e800004a453412004f1081bea4f14d1a29a0480149dd94b63cd08c98000292464a6b12005263260000a4c64c0001498dcfb63c27439e3000273ba437183708279a69a2955a0d46800004a45342400948000094eaaa98324d0a68120052486fa000109555e5554c1b294d8000159d000025229a02400ac840dc0000293a326f2aaa60e9d073c3000293a437d68c1bb45e5554c19e52073d4d0e400a4a9a048014921ba9a048014929a0480149183751c8bcaaa9833ce7410dc00010931b07a34040dc10141a086e302fa80486ea12b552624e05f50291a0000252422522d385184b18454569169cb8c258c22522d385184a596624e05f50293400004a400002525342400948000129979312702fa81cb4d29a12004a7649c0bea03235b108948b4e14612985989385817d40e46b425554cc49c2c0bea0189a90a1512d40d0000f38129a9001e702477754b241a39441b948b49460e881914c1ba94340bbbaa5d21a000011a1106ea689002342522d251839e0400011704c1ba9893868177754b111a14d0480132100004541251534931270d02eeea96a26c64c000149d1a555ac2a692624e1a05ddd52dc5193000052400002920000029253409002920000149a6b0a9a49893868177754b71d8c98000293a14d02400a4eeb0afa9a49893868177754b916b7ba1ad555486449a041bb4c1ba5950d000008ce85951a1ad55aa9e5924d000001396800009cdbdbcaa9e59a41eee88c9b0390005654b42f6f2aa79679d0a689002329037d278a1a35aeaa1e28d000004a4a6848012900002488000129878a68a684801297c06000293aa6a4007c88370000465ba60dda0f15a092279a346d4d4800f9106e00008cb460dda244f34d11a140d020dc4a60dd49a141a000021210d06d04868106fa00008498373271b0d06d148d6c3552aa924e361a0da044d09037d5a0f341a20dc41b8837081bc4b46d01a1752d1b40d6952d1b41a04514b46d0d02f49c8a5a3323435a4e452d1993400001397c06000293a000105055106e00008cea60dd4a4e452d19900000278be0300014900000a4800040c100000a48837534090029200008c80000511306f4293914b4667400001397c06000293a000109106ed306ea4e45652d1a9680000272f80c0005274a6812005274c9c8a5a31e52d1a355a452d18934092d190090d0903704b4640246e8d6aa554f25a320526800009c8000013929a090027200002732f2ee7a4e4619fdddd9a19d3125190500f4d4c09c89a100000272f8060002b3add54bcbb9e9391867f777668674c494641403d3530272268740bbbb3433b32624a3209e9a981391788344c05617d8371800d61baa0050880259801ac375400a0f006600d186f3c0a427617ac03410bda2006cd0098374dc0680605217b4400d9601306f703486e437217ad830010140450584144179c1a2280001ff80e8ab0a0028140159c3400011e100003fd01000046c15b030011b0400011481001406009c68e78c0009e3a90dc9570180087c0800023220de0040106c0576894d1cf1800139000013921b800009e2b6018009e2b80c00424000119906f0020084ad12b4d74c60004e49810009c9301004675cf9f9d444e8437d5b00c004e570180084a41bad14369a39e3000273a20dd70180084800023320de0040109b4509a69ae98c0009c84c040119d77a284d680001f78080015d40260543401340a8d00d5503a68106eb600c00511557018008340c008020480dbcbbaa816529b00002b3ba17401800a49aef9f9d79775503ceca78000149d73c3000293a0a82c7002126f2eeaa0e069680000f8c0794a5a869cf3000253a437020dcba96a34e7980012900002524376920dd6a52f4d015d5da94bd0081bb9e0c000acee800023230370a94bdd0254ca25920103773c1800159dd0000464606e2a6512c9d00001ea80ad818008d0d282950d0d5710c00458576624605fca691a000004a56c0600252b8860022436aa624605fca7934090200129dd9dbcb0aa9891817f29316816c0c004655160700232662524605fca791a05c430011994b31292302fe5222686a205fd00a590d08840023299312702fe8053c8d088400233b2aa624e05fd00a444d64370106e7702fe9a80534868040bfa6a014d234d90dc241b952c0bfa6a014f2680001fd021140054300949f28340000fd810000438594005410093e50d73cc000963aa41b80002323037131227c48d0e78c0009ce8837d000084c83713d31227cc9a343dd0801f267a624598fa9340782007c9ce624580f991a0643e29d0d1a43e29d1a00007b408a01f6834048807da1a04403ed1a39e3000273a0c0dc54a01f126ec64c000149d6800001397ba1003e4c352807c49cf0c000a4c64e7b6000525cf0c000a4800002921cf1800139782007c98aa500f89d041bad83001050545081b92b50682e030010980927a3149402ba56a1a05c06002130124f4629180695a8d1cf18001321251206e303715257a6ab1939ed80014973c30002925b14e7ca30189277de8ca4b16a73e5180c493bef4652400001397ba1003e4f55257a73c3000293193000052400002925b1528c06249dc7a3292c5aa5180c493b8f4652473c60004e5e0801f273a92bdd8c9cf6c000a4b9e180014916c539f28c06249df7a3292c5a9cf94603124efbd1949000004e4ae6a4ac9680782007c9ce1a05d9c1815cac44d1a0f0400f93ba8681767060572b31316a8ca03124e71e8cacb16a94603124e71e8cac80000292b6006002b3a7ba1003e566dd4340bb38302b95a8e81767057402ba41ba0e90d06ece0ae8056221a00008cb9ec0008c848683767057402b111a320a58c493c7a3232c73e0a58c493f7a32320661a0dd9c15d00ac44d19052c6249e3d1919639f052c6249fbd1919036f0d06ece0ae8056626db73d800119639f052c6249fbd19191af742007c9e72ade1a0dd9c15d00ad47486e42f5b0c003ee06e1441b882f381ab140852e60d000042415b06002120800010f0530d25d2020010707947d9896d1a00004b18470000930911000828308e00012a11fa625b4d0000253a00004a48080042400009308b79312c48000094ca708f800052611c0002524440021308e0001221173af262599dd02cb28d847000094816594d0d59896852469040008490100084a4c4b3e9234222001091f26259f4935a2220010925e4c4b3eb26c0000149086fab798007ce8837d5bcfbc98967da746c67506805acea1a1a56751b4a0302834d1721a058090d00001195b030011924340b01234086fab798007c800042441baab70d02c049a043700001395b00c004e56f3000f9000084c83700001397750d02c0cb46e210008ce9290d02dac0c9a20dd6c180084e9b93432302bab2996188342e030010907b93432302bab2996188685c06002121cc393432302bab2996288d0000109d1ac130e4d0c8c0aeaca658a268a53234322bab299f160881ba00003e51ddc1a1915d594cf8b1441a00004246adc3c33bb834322bab299f16488680001096800008cb948786777068645756533e2cb11a041b8000129d906eaa696521e19ddc1a1915d594cf8b3c4d6f5a0f900084e903534b290f0ceee0d0c8aeaca6807c58109a06864605756533e2c3103419b9383432302bab299f16388340837d48370e4e0d0c8c0aeaca67c58e21a082f181b8c034105e3037380d106e20dd6c3000f381385105e20bc60694ab7980079408837106e62ae60d000020c2b60c0041856f3000f181906f20dc0002020cc3420200109376325d4684440021242380004a611c000248c2cba9ba10100084800004a4000094c97549f03800fb062f81c007d823e03001f60c040021308014f039ed33468b798007cc837906fac7550680a7b0e003dc12eaa1ad0689475d1ab60c00428694206e10378daa0d05c0600213013cf462a531b5434170180084c04f3d18a9930dba37774039460279e723212d930dba6800009cc65800027319600009cc64d714c84e63609c80e32809e79c8c8496cc36e8000010962d439460279fce464e58b50dae946053090979ffff64e462d439460279fce464e58261b7740e8dba0d686f0f06e4e0dacac8b0a6989282786a60584e508680001196b8a6424c6c1190e625e1e0dc9c1b59591614d312504f0d4c0b09d211a6c837906e32b22c29a624a09f1e1a981613e881a3c8003e426e4cac8b0a69892827c786a60584fe20d1e4001f232b72656458534c49413e3c35302c27f10d340003e4d6872656458534c49413e3c35302c27f11a00001296b8a642463609480007c800004a43932b22c29a624a09f1e1a981613f89b29e0000527435c5321231b04a4d7072656458534c49413e3c35302c27f12536b8a642718d8292d714c84831b052400001291ae2990906360a4b4e865b932b22c29a624a09f1e1a9816138c3a04dc9b59591614d312504f8f0d4c0b09c210d039897726d656458534c49413e3c35302c272846c658000273ad0000f935a2a696625dc9b59591614d312504f8f0d4c0b09d2136c1b909d85f600344179801a20dc85e20bcc01a4372e0a60dd6e01a437f850001aa809837380d16143034171d141a1c547450d04a21b800079408837a5697451a00000962d70c0012c44370000f181906e00004984ba29a35ae06000a4a420004a46ceba284a7800014994daec6000a4a620004a44a7800014996745d021ba41b8ba33e8d3600008c80003a75a1d19f4d0106e10372e88da34012ba2369a016f6ddd11990d6b80c00159d363084004656ef6ddd1199d0a55cc342a000045864c4be8d0000252d7060009ce82a661d1c993404e620dd1c991a1a7553106e8e549ba1b10dc0003e441bec85e554c41ba3972d0902e8e448686c4370000f9106e433102e8e4c8d020dd4b5036941bbaa5e83400020c2d7300041841baa5e868d40003a875a25dd52c91a0000094b5c30004a40003a40000948a497754b64d21130000a4eb5cc0010935c30004a4e6d000e9d385b524bbaa5d2d00001d212eeacc96c8d0dddd52c906835a3bbaa5921aa5082a0342b656441240d06eecac882c834086e0003a441beb4c3c33bb2b220f21a344370001d320dc0001193290f0ceecac88222374251880025235b296521e19dd959104c4d041ba9683a0340499d952d05903413bb3b2a5a0d20d1ad21e19dd9d952d0444342220008c85e4e1e19dd9d952d04c4688374c54035ad4c54068b694c855ac0e95b666531240d6800074976666531641a0000212b694c855ac0e950f06ecccca63c868020dc41bea4cac3c1bb333298888

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x8020000080040000400020004001004000210010020314222000001000000002000020001000200080200010800801018a11140000000000200100010000080010004010080840040080c5088800000000040000000080000400480020080404200200406284444000004000000040000400020004001004000211010020314222004000000000000000200001001200080200010880801018a11100000004002000010010000200010004010000840440080c5088800000200004000100010000020480020080004202200406284440000000000100000000000800004001004000211110020314222000000800008000200040004000400080200010804801018a11100000000000000000000000400020004010080940260080c5088800000000040002000002004000080800010004200208406284440100100000000100002000200004044000800210010420314222000000000100008000010010000202400040010808821018a11100000000008000200020000080010100082000840041080c5088800000000000001000100000401000800010004201208406284440000000000000080008000400080044000800210090420314222000000000100008000010020008000200100010801821018a111400004000100000200100020004000300080008400c1080c5088900002000040002000001004000100800004040400200416284440000000002000100002000200008042000202020010020b14222000000000100008000010010000402400010101000801058a11100000000008000200020000040020100080808080040082c5088800000000000001000100000201000800004040402200416284440000000000000080008000000080042000202020110020b14222000000000100008000010010004000200100101000c01058a11100000400010000020010002000200010028008080060082c5088900001000000000040001008002000080200400020208416284441000000100000100000200400100004010020001010420b14222000000000100008000200000808000600801000080821058a11140000400008000000020000040040002040080004441082c5088a00000100004001000100002800400200040020400308416284440000000000000000008000000020010002001020018420b14222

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

private def groupPresenceData : ℕ := 0x3dbdef1fe1fac1d7debcff78fffc3fe7ec7f7e2b01d7b7f1ef7dc1ee6f5c7bce300ef857bf1fe73f7c7fc00dfe1ffc76c57ffc43fef837ef8d7d1c0ffce7e3de201ffff3f07ffe9e4fcf000dfe1fbf1db15fff10ffbe0dfbe35f4703ff67e3de201ffff3f07ffd3c9f9e00fc37a7b27a3b7ef8bff5ff7c83abeff900344b47a38df

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x2919ea66932368920c7e1e9751bc6ad955f569559464b51641cf2368c62c8a2224721884e0d42104c00

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (10*i)) &&& 1023

private def guardPresenceData : ℕ := 0x4408004003800000400004c088000003302208801020008220001180109801f440070000213000a8c11f4400f80001d0000d100104000b48000418028800010000882000c2001888210a808180001110408c820806000500042c0000102000810000080e508209400090000580802e04100400098000590020200112000b42001c1100e4880920008900042000008002140100200004000024000c4060420300100008000044000492200501402c0a000041100308801804008230040890000100000c801c60000900014800224800c00100b8184480007408112000e0000100000d0002150100a81085c081240000100089800204000300011a0000880004c0003c000120000840004a001e80c010000090000480002480012000c80204590010c800140008b000001100130000881070000150100b3000f0000744003c0001d108000010044002810011300058810682007e2000e088070440382201d1100c008074040710005c0000c0000680403c0201e00021104001000f02007801000080000040722005881020000160000a4400000106c000010000420080000400002084000020000180010c800400002c00842310111881d00006c0000400411000000010080084040010c8004400000a00286046030200400080a00406040a3800a181128e00a82040a3800a181028e00a86040400011080020000020000140010a00010000020044140200800005000002000090030e00004000028004100800800004010028086d008081000400200180000004002020140200a8100400000102000810010006400820a000100000040020a0000100104c20208080840c042021410100040000208209800008000261041300081020444302040801308008000044001510c0a986215030020208361420a02210000844000141020b0810d0504282800004002000688002000018000280000c1c200100800600050000010001080022110391000d40006a00035004600040224408ca2000200003000dc02004000022000110000880007008108080400010884001010108080440c015051088280880845504122020444000080031008188840408000080800404008440846200220040002008800340009a2000840c02206000c20406100440404202011010e020018404001841808200000800300181410c0e0803000004040020208c82000400003000684103420800100000820604102200020700070000c2800814000e000183002804101000000b040058211a0000100000a04005801c28000c80806404100800000201020090a0810504000400a000030800185002c2800920200000400300002020014102e00c170060028000102000a104f20610901000800002042000402080000800004000e0800304013c0089ca0020402082400416001c8080400000100104c082080808406042021410100040000202209800008000260441300081020444182040800200001001c4c08000080000c001001e06000100441b0a105041080004220000a0210581086828214140000800100034400100000c00014000060e1000810003000280000080008400110821c88006a000350001a8083000201120862504001000018006e01002000011000088000440003810084040200008440800808084040220300a828844140440422a820910102220000400188010c44082040000404002020042084230401100200040044001a0004d10004203011018006042030202202021010088087010000101080c080000800300181440c0e200300000404002020c880800400003000684403422000100000880604402200020700070000c4800824000e0001830028044010000013100098811c0000200001210009801c48000c8200641010080000020102009120810904000400a000031000189002c4800910080001000300004020024100980400900004010024089e41821208001000004204000804100001000008001c100060802780413a4004101010880084c003a0100800000080018c210a41840e0003184214030c8008e600403000019000000100650003280003001006080010420100000800806004000000080102400880102000810400018000e803072018001000008006183030c18586080000200401034c08020000180000c000060000440c0040002a4000d200020001100004002001200001000108002161000010100080020000180000b0040780100c0001800002000010011801001020020040120210200082420108000010600082120418002001100000082000410260040b80201c010040002300000400000800004000240401a02182020c1010724040190200c81088410131102580000002180210201000000400c82138830202000800400042002210602040080408080000010000080080400102040010

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x82081f81c81b81781681180e80c8098068027fb7f87f47ee7e77e27de7da7d87d37d07cd7cc7c97c67c17bc7ba7b67b17ae7ac7a87a67a47a379d79979779378e78c78978578378077b77677076d76a76876776376276175f75a75675575475274d74974474373f73b73973573273172e72972772472071d71771470f70c7097087057006fc6f66f36f26ee6ec6ea6e66e46e16dd6db6d96d66cf6ce6cc6ca6c76c56c16bc6b86b66b26b06ad6aa6a76a369e69a69569168b68a68868568167c67867166c66766265c65965465064c64a64664163d63963863362e62d62c62762262161e61a61961561461161060f60d60c60a6066056015fc5f75f35ef5ed5eb5ea5e85e65e25e05de5d95d45d35d05cc5c75c25bc5b75b25ad5a85a25a159e59d59c59a59759659459058f58d58c58a58558458257f57e57c57957357156f56d56c56a56756356256055e55d55955655555455155054b54854454153d53c53a53653553152d52a52552251e51d51b51550e5085064ff4fb4f94f64f34ee4e84e34e24e14dd4dc4da4d84d24d04ce4cc4cb4c94c54c04bc4b84b34b04ac4a64a54a349d49c49a49849649248f48e48a48848548147c47747446e46a46746646245d45b45945745444f44d44b44944644143d43943643242f42c42942542141e41a41941741240c40a4084064014003fe3f93f43f33f13ed3eb3e73e43e03dd3da3d63d23d13cd3c93c53c43c13be3b93b53b13af3ae3ac3a73a33a23a039d39939439038f38d38b38838237c37a37837536d36936836636436236136035c35935334d34a34734333e33d33c33733433032d32932832632232131d31931631130e30d30c3053043023012fb2f92f22ee2ec2e92e62e12db2d62d52d42d02cf2cd2cb2c52c32c12bf2be2bc2b82b32af2ab2a62a329f29929829629028f28d28b28928528228127d27b27827426f26a26726125d25a25925525024e24c24a24724224023e23c23923423022c22922522221f21c21821621221120f20a2042022001fe1f91f81f61f11ec1eb1e91e51e31df1dc1d81d51d21ce1ca1c91c51c11bd1bc1b91b61b11ad1a91a71a61a419f19b19a19819519118c18818718518318017c17a17817516d16916816616416216116015c15915314d14a14714313e13d13c13713112d12812311f11911711411310f10b1091051031011000fd0fc0fb0f80f50f30f10ef0e90e30e20e10db0d50cf0ce0cc0c60c50c30c10bf0bb0ba0b60b20b10af0ad0ab0aa0a80a30a20a009f09d09a09509209008f08e08a08808608308107d07b07807607107006e06c06a06606105d05c05905805705605304f04b04704103d03903503002c02b02702502402001901701501301000c00a008007006004002000

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (12*i)) &&& 4095

private def guardWordData : ℕ := 0x495a4aa0096b749524a7251004d5500e55530a00502aa1552927d5442815509f4cfa2a9e83e0a0553aa9b54caa58502a940fd6a5350c004cc26a5b529a93549aa4551ea8d545817b514a40d440b505a88be16a1b70016a885472909480c1d241920550d550aa75532a96a7d53d26f54f247123791b48d64693e791993f4b0902c815c0aab5f3e6a9dbfe6465022918408604101c80dc8ada6cd3526412aa4552267fccf927c701880bc0560290138094f8643f2211fc488243d21bad740360173dfa9bc02ab5b00890c485e7bcd2a694801000ad28693928888121590a346e7bb5acad5b48a7b8d21ad50a05a402810011276b52ffea98d4c9a372110ed4841a3b5317fc346dff0ff6905bfc1fdea7d53e29ed4f4fec53ccf65fd6feaad3d6a14ef52aa96d4b2a5752a7f43f9ea52fe39eac804760fe02434f514e11d08e501ee401526a92c7fc0191fe0a4b41d4dea6e000c7f63f9524a9192123f53d1ad2cf41fbd1f7a9147da3ead04535b40d4d13ce7eeb4052ac4f427a299e79f51e23cb1dd8ef51d531298678ea5f9e62972a38a5b52d4f254b33c79e3293d498a498f5a91948afd39e24f0ea2b51b8f4d4699e35198f45462a2f51614ec7908d51e48f1c78a7833c0a8acefe77d3bd9de4eeeb495127e0a8ce774fc09dc568a76f5a1a88b332a20cd28ec913eb40a215104ecea1f3b09d94eba760a187d44eb6b3f3ab9d54eb1f473a9a85d4323a51d1661079e3a33a69d23e714151ca8e810ac0191cf8e747363991cba85281e7413a27cbbe5aa115078e4471e38c00900490a40811c49cf4e7673939b9cd27e92689f94fba7d63829f47c2a7c8829503658d4099600030029036a03500a7fce567291bc9c9c70238040c8df800637d1bd8de46ec81440b20553fa9fb1ba8dcc6e236f1b68dac6d29f94fba7d53da9f34f8002001e35b38a7ba97a53d8c9d64ea7adee660e00080240134f7a7b13f4b085e92874e4a7234f5acf3dca9e74f2a78d3b99454f0a77b24d9269e31fa4e406d23691f98004004c9e9c7ce3ab3b38d9c6bda63491a51f709584ad4ec8d22784c9a9e04ef27747ce3e71f34e3000800500509580b09dc4ed27667174ea4ea3d95ec89cf00480247ba3dcacd802001000200100669d14e764d326593119ea730f481600b08cec6729cb4e44e6272e9c69c94e42722b32c94649b2499229c7acc27113869bd4dbce0d35c9ab9bf4e0ab2cf524d34e053349924cccdf2b2b4dc4c9cdea6f33788c90005908c83641536a6ee64e2ca56553189899ba26093033724c025bd2dc96ba6bcdb26d0f424b44d992c095f8c453480060031cfc61c15e0040020e240063969b2533e99d1860020e5c24a396637b1ba30b1849b1c60e3051818c031b62fe2c6163050872200263645fa2fb17c1c805f42fb17b8bd533400200111c45e699854f2a7cd866c1593a659508a84c6963445e12a91774a925452a094e4a6a5326bef3379a2529292948a65317d8c117549fcd5a6b293da64d6462e5171a64531a98e93a7953cbe2def2d9aa4d4de4d34fa61d3106be01a0170d706c2360627cd3925f34d791a4a524e92629a249001035979000200103580012489242f1f625b11a9840010010d562d716a6243c792329188b34d2a6924fd8808d2400234a5e90d262cb0ff000c59297e07b27ea4352150fc000b0e52109074814d1a2c558e41f5634fa33423e14d0e5ef4ba61a0cf586534247c3c54f848f847b23c91e92f74794cfd1d28e54724cf51b358aac652de67833299dd2dab174b5615096e966c29a5a455e9668d6469bc09e02c2899cbbf6960c211933bf184432461030851948c999bd2ba670c2099bccd9cc878a77bd2b0f0e8c145fa2f583f334999a2e9ddd2ea45b9dcd16c8b545a22cced8ee8773d626b10b995cc2e5e94f32fac3a2b1c892e299722a514e8a6451a2851412dd771889229224a00205300091473a29d11dc2ee010f087443821b10d086443021610a804042809f71c80084270d2109084418c0c6a534c9e64c89d44e2271c64b880b8ae1d70ab8303dae0461889944c225ddb2eda8a2450e284b7f5bfadf96e820018552956e888f449cb55124890447bb59daa021182c4e8606c120070004012009a523b50602301045cc8e5a12cfa51add227400189d800627488d3939c9a59ced1768221a643321990220e27313989c44dc5fb31f38a1c4510070f43fbb3d0f687a89a21cd0f287843b1be8df14a05b221c90e287043793f693eeca7648004002b610de560037749ea4ed27293286543721796c286b434a19d0ca8643702185d8e85f00386a800e01b60383200f758142f216d0ac85a42c21585da0c505e06a50a2855429ad756b912670a3b0e24b125a4a524d6b6c05428a130d8884b361212a2465404229500a8083f98c4c696aab546014c65d82b525a90508330b5141ec4821402e5172864c01a83c358caedd7e83a98b5235698b4b0b4846a91948b5a5a0c5066eb941920c57fabfca45522414abf916ac478d2b314989a0a97eebf65fa801d7e9488758bac2afeeaf411a091d5957eabebaa05902c7a42afa97d3310987d5f1d140860aec45058530e40d3a92616ea3a412caa61b30c0aa4c2d04281f40d2076612645a3ed1f28f747aa3cd1e28eb08e74fba7a21f10e5f03a7102e50e74c4c1d01c80d74d0ab17be2af5ef000c0082ad886801400a003002001400a00574c3a5900c80540120110014720083a55d2957b982abce608bdd3f19520a913013fdcc0e6045849809fe4fe557aa37800c008e8d00180117b546e746000c0087ef745d1b40200030023a2dd151053f73a1eaf27eb74300057aabd414b00045322988820440fd24fd8808a3400228e5e90a362010ff000c3f80f746a27e9f74fb50fc000af30fb07d73e94bf61f55762d1d5d4fa32f93e14bea5ef4645de09b17752f93e0b9e8f847c13df9ef4f692f73da4bd4f53574876aec175e259876096175c7a43d19e89ce1461129800c0072f2001cbc5cd94605d3092dcd6ba75d2092174c7973cb4bbe8bd2f05d24bbe5dce643c5398a8b87873c31e10f04ba09764bacefd2ea72a1dd0ee67723b89dc0ede76c7253922ae75725ccae6172f45597255c4ebae449714b84eae7553a89d38e9874b96eb9004490d508c80102980048699d14e88e3c71d887843a21c10d886843221810b085402021404fb8e400421386908484220c606351525af2d63a11d04e82e325c405c570eb855c181ed70220539e9ce0e7673a39cc33a19b0cc5bfadfd6fcb7410007fe8a6b743969cce5aa7323979cb5c58e2b01087c83e10c05ba802c002009004d141c5471f38f87b25a32d0967d13d6e90c0000c3040030c03941c9ce4d2ce712b890e392c89644b1ce2b0bb85dc2ea1721db9631c50e227103879c2dc44702380c2d0df670037f9bf4df46f8a25ad90dec6f537a1bcc9fb44a70db8680020015b086f037756aa24511e88d4453721bc4ddcb613759ba4dce6e43719b80dbae1836d001c35400700dad7c19007b36c1b560a65e92f497a4d946d1367ad756b90a670a384e14b0a5a1fd0f96b6b5a3651b14d886c33611b061466bc29514a8a546b695e4afd6aab545a9caf9c22b525a90454330b51359c27e1401950ca864c01a6b2358caedc1a6ad95c50dd698b4b0b4846a86d4355a59a74d40e0534f1a75690b47a1a50cc2e8b440be4274d2b2b695a9a4d684b415a0001d67f4326fdb7eaad2df93429a19bed568ab3b7c82c4161a17accd6632b2958d599ba40860aec24c2bd2b033cb7ba55adeda162caa55f2ae0aa4ab4cfe67d33c99f2556645a13d09a84b424a11d08a83f08e6f3b79a11b08c5913790cec50e6f04aa4cda66c6f104c964213609a04cc0080036f03778cc266032e997ccb741c0083775bb9565953ca9963cb1d3199448a252a332bca965485849519944c8f564a0c800c008dd500180116334186ea000c0086446e9d05c020003002374dba50833213742ac663c6e70005628b1308700041801118410440c7462883c41e282c103588d0501f707783f2c420fb07894d4a7a53b29b94d4a64c5062783c83ba0f10786e403b01d60ea07483a01ce0e62e9974c010624310959cacedc76e32c1d60cb05581838812f07683a9870c3740f06d836653061730a834e52e60fa06ca54c1706e949502a51c60657c981651b28b301d584bef28994436cca425206d941a5b620aa00380140040a904997c650edb06d7b6b9b5b0636d62bc15deaee576c18813c03004e82709e855c04d97b000340504c826000209002d4184bd65e82cb93cc9e6001000800c006097001979a8072856d436a6808ae882f4174bc74039419778bb85dc2ed369000e083003820a0b5059040975e5005d12e7172cb8e5c493dc9e55bc00a0042b764ef0582c194a8b825bd2de16e27fe57d2be95f4b605ab2d39698b4a59a93b4ff8b410572869434a1ad9c2cb3669b3355f6cbb6567f8ad0828818d5aa5829399490afe57e93915ea4e05786c915dd5a25766c8b640aea00a02d016801457493795c0ae256f2b715b4ad656a2b4c9b24db268935801800cacd02b002401201902acfe4ace5482b313cc9e7267933556db1aac8563c1200932642ac362caac03e01e80f000b0429f9c989b0ed862a64fc9b0a4f46c21528a92d816bdb6024c053c9f7b5fdafd55a6bed565af8d7b29fc974a7053129814bca5851e9f6d561af0d7628d14664b45182861428a1050728213e1ae4500

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (13*i)) &&& 8191

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 8191) ||| (unpackChildren k (bits >>> 13) <<< 20)

private def growthGroup0Data : ℕ := 0x6a4956d649d183e93

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (5*i)) &&& 31

private def growthGroup1Data : ℕ := 0x228600750c00ae18005c3002ada00e8d001d0a00116d004c5600982c01325803973002a8600470c006da0021f30043e40051a4008b9001c6991cb603ae6bc75ad60dfda5216b4a003694018aa0012320024ca00b8c0008d5919c700013612276c099ed89335f154ebe200b1b0996c89325b154e32200b1bc00ada0009b12338e200b650018da489db1667ca6ce79c8f98d8a559b1004be00055c0012b88025701dc4a85126cc012990015922c236200749400eba1055b22589641da7c87445912b8b20ed324a902c885e590ef8b20023684a76d094cda00320300644600e5c0006d80011b3002b6058474c00b0880389231315249c6d001c549611b30f2b68d1c625a3854b471e90060ca00482c009158d2d8f1d8bd842d6b0292c78022132beb6600c4c400ac88025314ab29895653c0185880326d002b6600c7c800b26801251240bda41e9b02d8c691f9ed2b34d951fa348f6da0286740019580039a48eed994398f15db6463163400f0680167100446600b7a4010e891b9b0005cd200c5c8016d80005ec004b625a86c8018b8002c9238f3a600c1c4012d80030720063600086408bada0025f10e9b660045c401106800a0d001c1a6387c0ba6c816a1d20022664397c88a6c9000d892d43e444c7c888cc9a895b32d432444c648002e48031d2224b6800c5b04c2da1785c900639200c6b0012478021a9001b5200c6c8018ca003134005b120098b00091600260d2e9b640087a4018e610d92500451200c750018c80031f00044de5e1624018e78031ec005b640097b00065694d1b20043642b82b4019199c7c6900611800263c004f6151df3318a9aa006cc010960d854d004d180087b482ad980258d20c36600c6cd2acd49c78930043665927b08264a0025740053e800a85001117802291004ce20049ac01338003a130073e600462c006c5802a5000545e00a848006b8003971656358cab6b0006ca000c72002be600784c00ee6800e111fcc220035b4008381448ad0072a800823c9fa49803a6b00192800e23c008498014930072a600392ca1b28234d8f001ae402c8c00590880266f286ade0045bc9faf98f84731f0aa60037aca38c69598b32b32660098c00130880118d002b1abb14cc01b0980054f006c2859123c00e47aec5f3006c2400d7c09faf90035f10049605447400064796492c0024d85129b49faa9002073286cde009940011280011941e0b6000b6bc008a98ef99000631e5d36c12acc80ee8940058e03b82500183802a1d300196635a74c746e998c4ad000be2009694012c48025a90040e00091c0018478015d10061580082a4012960021310049623a46ccacc5600212d004b2435c2b400efa000e930020de1ac638010378021300043a00034c000748001a6f00245e00864d2ad17a559f12a24a000c1d00110a0019d02d43667cc54cf98b997498f2e939e00364070ed9000e12001ca05671c4a82990e08940042645484c86fe5680218d18895a37b250bce38802071005a5e50e8bc01107800d2f1bab6000b4c4a1b1780058f000b9e001744b08f88019b1004b5836c6b0012e600058e000b9800925000b198021b10043a40076c4007260d89932a09240055c459a56a4cdb327eb6492a2cc008b80d6a72004958004730004e631298e624b980081b80113a002293001ad800774400ec795a06e2ca0de0082c8012590021a5487ba690e54c01d04a4257300729227e48c04cb709e06e8afae83405cc9fa59003972440b1626b1bc00c3780346f00628600c48c01ab99b487238b8e43345b800ec91b486e197b9e00652c006f99b486b00650600a1b800cd595096e001b22328a4c01cba0039f44672e600e7a9198b98039ee00725400e5a45c729801c6e458ce48129c8635050c6a2a00195e6541a862eb998c86a18aae654f1b8c66351905cf188aa8006734002ca19054f2870e600d9bc4083580287444a4e400158c60929a2065300715a3049c9102d4a206720074a871f7a401254b041f2007464c0da4001a918019230ea0e42f8734fc8550734730030e400d1b801435802a63178ad40661ac5deb502306b290322002644344358038903208d600c1cc01a398029232d60d62e45a80083580286a0068d618d1ac5b83920d55241ab248348c8574c5001c710b4a9816963c14a390008af2a3b260a5a44010a985a58e0043240084cc01a390b39732798d8008638596399f8e4a14f8e40019b0541098a82120040e80066b0ad0e615a1ec00129815a1c800f16001dac003c98548530d063980214c0044d45211c8010c780148c0039180051a80085880146c32a3204fd64c00a588aba33335b140082c4556c880058a0333140086c0010d793d16c001bd82a46c4a88581f91533f232629c94c53ec500228a322b14002650c82c500394b006a980036bc008d800154c2a38e6001530526a79f9dac148b1e7e46a851e399f8d8a3f0ba67de54c0170480292f00541251c834b85079b498b004a5a00c2b4506b98031a93ecae600b5240070489f925000b240091b401a4500348e13badc2782b8002ba001c72004c540038aa1ecba43d574003a960ae5cc4dea9801a09005ae45e162c4d6579f320900695e00a928018a2943a53132ba600d82400f0500312500129e00c5bc4bea780326a0052d425c73c0193700294f28732619e53c33ce7803634001ade00a73c002d918c4af2e92a600a52c002a589394b000ba824ca4c016ba1e71730068d400b7a8f32b980092b003aa400a5b81d8e58035cb000ce800a2280025a002a2b00632600b4a8004a58032710012e677b5cc0024a08c96e0032e67795cc0049a00058b002be219294c00e57001d303b24e46719c8002a7000611000c2422782844f15000c6f006aa06542a8bcf389c1a13110ae66322a843eb9953cae2904e25219c8a3936970a6f046ce20c89c842f36800a8d07ccde5849c4a693680048a002ca20097b4c82e90839d4006c547062a8416aa001a2e38315c001850c82a913f4b3006a962042ac002e58028b42a3ba600d728e6b391cd272000aca0019c800eea07e9540063a61f8750018a987c653003a5a5e194c016368005690f8ce45e16a4bc339002469004ad200b950e3ef680306d004bd200c7356e4f90009d4005c6400c24cda4e49c5d493694d27179a439ab98779ca0035141daa4001ae4adba900060d200d52401a928019250061281d42c8b590880147000329c1d0734c683515014d0e696670672800e351c19b2003ae60022cc002c98018b227eaa6005728008e500352a00325c00484c9fae980354e00695c006728069391bca72004ca600a99401ad700066b006cd21b45a80cc5586c92a0462d41b05a8118558005530d6a540665a8002d7001d91006ce400964400949000a8a005128002a2c344950688ab00551400b240c829500089032095600c2cc00ef88034b300525400555000ee5802a0b2d61561945a800855ad3d6a0051540072cc01a5580352b0c6956004740310591a8d52351b646a28c82a4d50005f30039621695342d2a70009ee0b4b5e00d54c2e85900086f2e139e5476cc2e94880255300139e1696b8d2919003552006a660096c8006370025330069645475cc0025905b97329a15a0096b800746801532001b1a0054c400d1a0598b3319c9411c2c8a68a680355408ec2611d84801ada1501ed00129a0065d0b26f70568b2000cd40078b400ec6801e4d28929a6832ccd04b9000dd4004cd400d62800ee79484b2001ba400d8c001b281435500029140096bc00a46801c8a00391a00595000a550010710010e80029c4004ba001caa00395a0029c800a569951b027eb660051c426e4900366a09ac6666b6a801ad7800daa098b620016a8002d88199aa006b2800d75001b2a00259028e2da00354001aa7800ded2d44a0004a3c00eb894354f090b225441c0c68a998d1b308c4a611c6a8013451915aa003a6400d2a8c82d500354d005a9600d25001a49003531003a6200464001b1900154d2a3966001534216a798e18d084b5e634628013428418b3319b5400724c00eb914aa5107dbdc0fb73c00ce7800dee2e9bd80026d00031a00149100524a002a3cb46e5953dee2d1bd650e73c002b9002dcf005bdc5cf9c4b4737168e6f2f995600c644002aa001d54005aa800a550016da15224c2a44d800a5c40144700288f00311c5678cc00b160029d40042a00087520e6399868738392646191ce0e4a941c9338392a600a9c0014a8184873003c160065c0014e9001254003c18006640b51298022702c8b9e00373c00549151d53000926001644b0908800474004398006a30006c7800a93000ca20036c8014c8802992002b205448c0008480016300053200082acbf6d980096e0038d80035b800e998019cc27e8e4001a480103600086c001b660062d0b291780298b2ca3e60032b8b22f98029eb2e4be60087b0b24f9943a6f02595e5918bcb292794388f00315e0058c800f2880188f003b9800b7d0126990004af001a6600174c014b61791f3005ba4002a4400309801de9000c5e00754cbbaf9002dd3001ae80039b0002b601d93300515600c9c800f39000e53002c0a5d36cc01457800573001ae60015bc0063897264b00395e5c98acb25160014af00112800562c00ec5968d31001a4a06b2a400319001634001be44f35b001448800951000c6658694c00ea8161672000aa20016cc014a8801d51000ca657d62c00cda1501ae0043165409b8012ea15026d2a031c00663409aa5812d4b028a9600254c012a58019cb026b560019b4096e580066e00142800294c01445801a8b28db5651b72c0023900fd9300495a0071cc00ee913f5d200296000a6ac014e580108b0044684f35300051a00208c004a980021cca80e68009ed004be80022b4004aa150dd00011685415b800eb6801dae00315a5326c0008aa00056d0039640078c8046c993f632293c9a001548013458025ab004ada0079ac01335801df20009660092d0012d9800a54003ca80076cca1ce9800dd3280ba00086249fb3913d073

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (23*i)) &&& 8388607

private def growthGroup2Data : ℕ := 0x925be494f9233e48af2732c9cab0020c008baa12ea82baa02ea7eb38f96052946b16050926b25a710913c099b1264c644f180b4243b2808c469a91a62601f180745524525bb496ad0ed4aa671802c60091252b5a4ad0f5b200322e135fff212a4493e92939492cd906cc172d9064da2d311541fdd27f6c9fd6d7f5354f05a97b6a5c5246cd4e90076c1fc507f0c0a6c98e8454da57efc23f0da8fb63e698f94e3e33681254cc90d4a48f097ee2457727ed35fb2d1b3c94bc967e246ff17ebc59f527ec254b09239a5fad152aa4acec7eac54a49279a54a092ca3678b1239259f09525a54951238c54909523c487d10ce2435691c1448e09131b5f9d07e6c08d0d8efcdf8f07e3408c537e2c1f890230cc0085670308bc922eb41fa927ec146107dfc145d07df408ae966b488ad10ed4c8ab022a41f770229423b1322741f70919a41f6b07da41994d50ec888b250dc877d250ca475a97d641f55027ea48750509c1f4b0508c1f4901df34870f21bb4860c29024a1cd7cdc8854905ea6741016b342fa91a9b46c2d211b46c292104d3fcc20fb13f8f20fbc6ce9313253f117c4493ec97c3c9f04d7c32483897c22482e9204c88111038400e2f6554080101d4493d101ff493ccf1fec594af651bc7eab7b63c7d8f2870c7d431f4bc7d0f4edc1ed114e941ec0b4ebbc7c928d14c7c3364ec9ec4f7b0c475131ef3539d20c3c974ad7ad49eb321e94ca82a290bd37ef647bd91cf9c44538504e0c079911e51537d059041378b4ddb937509c3c2312f8c53d36cb4dabe70af8c4c231508ccc63311645c474d04d6bd91511d3c26fcf4d4c5ead2299b231524d2b1ea324d1c079114d0c134111d44478f22893133917a84924699bec5902f6404990d28cb4232b0017407872640c4766c1d93d8ff263f498fb04c5c531521c4c9308f2953d30cf4c2c422314c1c822329b7bde92f9b84631af00a3d2f704bcc12f51142c52f111d5458f304b944757363c418ef063b4450b01d5412d6b7a34447d0639426d4f8c54631314b3b1e82d4b0c92c8d4b1c86b92638c8743279f452bc5491b0acc903dc92465299169a131ce4c73730042400894a9c18cd179bc18c924a7bd8c514a5bde6d079ac1e670ac9418bf28bac81930060406e711b945284f020c418af1b8be6acf1b7c2b2301b3c0a68c795406c8e054384fac05430ce8d40ab01853792b5e48d1af4525b000bc525910404589b21ae4d251079140a6cc492c1e4321adc0a64c9a5c189708b44d23c5a60b42a110d5bc6a2f1a84669109a4c1883178ec41811488bd224f1a6c469911a5c587d361ecd879261dcd87531a3ca2c731a2ad20c978dc9e34a78cb800c31a0a5e2ef78b3d866f617bd1f8947dbc674f78a3de26f47bb5e24f47ab5e22f479ade20d9a0351e0b17e3d1dcb17dbd1d8f617491d4f616c9e1ef786451cce19bc51a49785bde111470a866d1783c51bca46ebde0cf46dad1b4f782beb151196c9856f00124b923290ac00637803ddfeb4678e95ab6124c64b3a57cc647377dadcd0318d4ddf2a061bddf0e16bcd184977b2518091682517d116845deb277929de0b777acef83776a9dd722e78ddd91775451649774c45eb2457c86392456c86372455c5155218d49150960da8ea83452a51490770c1144977245dc50995c052ca28739134f60bb461ae60c3d12cf76e41db7076cc05b6b60b49db12992c03ec399241daf2769c9da52607c85fca9912981d217f3a644e442b51090ac2c181b017d24018343fbd0fd0ac24258839610d0f0d43b35d9b243bc9817243ac981320010dd992765a9d90e76549d932436c50d92896c90d52896490d12895c90cd2a4bc90c31431c50c52895490c12894c8db2342ec50b92a4ac9d8d142c8c5dcb42ba45dca762c50a8b762350a4a761350a0d427b509ce426ca2452421b50950424c69251174ca9233a484d088d17439084e420b9081089142630e0050e241276040082a41ca9d7cb41b498012170c8574316e49d76f75c39d6af16a4414b116a48593216c4414b288cc57e52022457daf5f638c8a3756c9d4d215fa9040a2c23103ca29531039014b45d45298445030a0a730564f2cc285632409c5025212549020a407c8561274cc5d371405aa218a404c85552403c5d2f2401450011401ca2152400ca21323ffca8e323fe44b34c749c9d23174844feaa3fba8fecf152bcfe903f9c5d1f23f4a5d1cc0038d7b0374428fd8a08931d0aa14aa8fd10abc40010397f8e5fc30068c010a0008d7a73a364e8d735e84d79f25e74d79b31414a1fb313facfac9740c9d00a73f3800c5138a4fa095dfc9cf8f73dbd776f001a576ef121a5cf293e3a4f8cf1343dcf0f73bbc3f0f87734f80d73b3cf7cd73abcf78b73a3435ef1314c4c33739bc4bcf7393c48af97b344b7212ac8f60b0ec3cf5cb0ebbcf58f5d9c8f54f5d948f5053d3ad762d12a3dce2d365a9cdef29a28f40f0e43dcdcb3ce968bab5d54c4033124ce8bf30794dcd4b7341444f38733dccea7332a1c8f1203d746e732b82ff33c5c5cc713c0a4f109730a5cbd23c2a42e493c1c42e5172ec9742972d29cb0b72b2cef851192c4653729a846933bba8466a3bab8466e72748a5492e795c9b172844edc972645c972974a4b510117a8224a31b2845ee08938b26e0df48458a115c0ec12114c8ebd211448eb913adc844f2721c8a88e2d438eac95ca28ea853a9a4ea5172144ea093a7c1c7903a6a5c83171fc25b702f4a8a88a3a34421ca71f45c7b171d489faa39fc96e9127eb971721012ce78f718c1c60f8673e19af717bc30cb295456fb25be49c5d2969c03ec538fa65a502c1a5c5b236925c5320f4a8c649713c8a9ed2a7a56e320f32a59aa5b8483cce966b80129000a617f238db4e350ab742596b9652c00c90ed416dd0389383aa95b6c0e1ef385bce1d0962c16d6d711b4e150ab6c2588596114396a00328394a381a9c42a37fb4dfad70f48dfd25b4c8df925b3c9c3b237ca838d237bb8381270e29c32e70dc9c352062c8de11377ca1572376c4dd92a20c8dd5285548dd12854c8dcd2a204835f236ec4dc51370ca151236fc4dbd205b48db92853c8358d36c94356b36bc0dad205e48da90369c83532006a4da0b70ab4d98a056b4350d70934a68b364b4d90d363b8d8d285148d74d2f534d8302f3b4d811a1ec433b2a1e4e877335dc4337235cb8d70e35bc2145095e3833300144613f270840d60e2a240322a354a8d58a7062cd4f2354acd4925a6c831d2352adc1320c6c82a450c44830ee703bc122f70239bfef0bdc42e910bdc809b20c0c830110ba482f11009ca1311839c967b20b8442d2e0b4bcc62d59bcd670f59ab966d30b44cc8a56fbc9be120ac282a730a9c9bd8e6f63ccfca2c234a6ca33dc021d16f5ca555133ba829cd09dbca64a09d48ce51338c82332337a8cdd209cc9bc316f1c400aa334aa116a333c825f2332c5bbf2331a8cc5158fc4cbb132dc4cbd2844c8cb9284448cb52a0dc8cb116edc9bb3158e48b28a00229bb1132828c94a2d43cc98a2ca3ca88f325bc244f324c0c9116ebc8c7496eb3400ea58b94004a6e7a8014a08a4c227331ea8224d6e6a821aa31cc2ac50004965425001aa540500694012a000a8006d0824682b307ab01f8f07bac1eab6e52db92b011c6824c002a400e9311b0c45101e44c40c30fc4147130ec81c126e2c9b87206d4c1b13839ccc2d16e0c8c291309c81a920684db80b0662e52b100141b7cc06631b7b22fa40a88b0634418b0062415f0f0604cc02f30049b6f283548158e579b8158f579bc16332fcb8166f03cb8becb2fac4165105744156b2e13a50f02f7c4bdd2053ca80cfa02bcbd4c2f4b800302f3b000ae6d5c412b30474e50510039401852efc811926d44410f26d3c55c912ecc5b4b10422cbacb2eaadb46c6d12c010500195b42b03b3000ab2e6ba4fd003b2e4fae2e4ac006b039ae4f8e2c9300e6c2ad2cafab0013cb80b2dfacb7cc56e38b68b2ddacb74c2dcb80e302dbacb6cc038395b6c2d9b0b64c56d3803502d7b0b5cf2d6bdb3f000524b5496cf40b50c003c0b4ac93b30b48f037c001450374c0db303644071300094b3892cdc40d512ccc55af100230b28c2cab0b28e002bc006e001b000ef034acb1d203448b1929fec8b1512c4c80cd26cc45b2710324c0c52000c400eb2c0b0b010aaec24e502bd40010b2b32cad0b2bcc67f715684559f1569480b922b9b0ae4c2a034ad0c2b330acac2b6bcad90aae424d8c934324d6c0033000ac004b0ac8f9353ca82d027b40953026b809ce025b4098d0012c03ee0032e089202238a42e000ac080d820ccaa5182048aa0d01bb4002e2a6b806ee2a5c806f26c1c8a90b003b000532a0b957b2002c0008e0013800ee00334a7ce29eca07d229cc8a74d6bd3a07b2299aca6ad2953404f0000b4a64d00234a58c28f31af2b013455711295c67dd1003c404ad290c400ad55acc03f32892dae7200eb4005200144035228ec5567100134012b288b4a1ed28bc4a2d281cc802ed00b34a24d003b4a211558c6aaed000bc008f285aca0ed284ac9ecd27db8a0cd282ba4aee281b8a04f0093c023027fa67d4c27e48003281c489f4e27cbdae2f27bbe4aef27ac24af000130002c

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3Data : ℕ := 0x20010500001801400a500000eaad555008041800e0038050014007001002800a0038002014005001c00500a002800a0038050014005001002800a3598006044003001400a140001e0070020a00014005000402800a002800a0140051ac2003022001800a005140000f0008014a0000a001000a2800034008004280001a002201804020f001129402010780089ce010083c00433f008041e0050020a000130038010500008c0ca06a04010340080042800024007002940001081940c4080206929401c014005067e00e00a00284a519f8a00014007003850000a100c01c01400509ce00e00a002840327394000140070038a0000a00080040480048004002024002200200101200101c9000c03000896100024080044a8800300c0020aa900180a000d00180040140068010008048004400a0050240024005002812000515c0a980900068db8922008083c29242c0200418a3b26b82400132a380101200098008014082004da164d504800260090048120005295001c420008801ca5460000447f04c200804283f826080402142c9000c084006151d2ac0100440a8e95600802224fd27e804041200400248100048024012440002400e4b300a002700625681400110070038090006929c94c180005110200920400125e146b100040925200080042098aa4004002104c01271e005001200c21b000c0050049c78084004c00c002110004001259e00500120092cf01080090060030006002802400e00a0024012007021001320f907012000900480243000062a01504048004ca8ea421080026004000824000b0028004220005951d4fe022004c01400a024000a48e00082400121bf90b40900028020006048002cafa0030220018491248012000b24700042200091480010003004482aa760880026520001800c01121c914c090008801400a048004001800c204002000c006110001000295108000880030012208001400a004011001e005002008800c23e11f502000480b80c2000142424e00301800184242358000509001800c08010600040044100048a42a6309000244fd530048001252ea974c00008a558e3c100084ca8e5470200826a4e46b000050920a9054004209148148803000454868d60000a1200c0028050010002001009000a11b801804004408dc00c004022035c1ae012001100591b8120006002c8dc090003d9dacec024002446c000822000f23600041800060030bd20180040c4a5e10000a125e90060140010006001c0280080010008048004c2060080108026103001808401351c28ec09000991608b2048004c0021a9008022000122f804011031880149000068020012810003c01045c408001e009004a04000c00491690200060078008008042401000302400124fd2cf044001366bbef405000916780120280025f7800901400124152d408001100ed0768090008b3380080a000488984510080220ccd667012001266680101400090010008048004801000c028002000c004006001022611340200881894012028002401000802400200093128180009004800c0a0009003001804800480105e102800125e1001806000927e801022000987a877c090004c00400202400263b021782400131d810bc12000907a877c090004801800c024002200c00600a001200600300c00092811f1e0100424a540071020022008004005000f00400240100829060830280004c01041d004020a71e46b0000509004906c0800829055964200084d2ac9561000212005002840020f002801580000796a000e2080040006003060002200700289000100018014280006801000e2800035ee8007082001e9e82d402100124f316500880088ff000e008083c010008202002200a00520800032a20014200088003801c600002c0151a7400041e002001102000d0048024018009001d1a6004083c0060030c00024f631f0004400c4e8a744004089951000a1100040e0c7060c0002670600084004123830004100209003401a0c0004401a00d0a0002000d0068600013001800c30000a000c006180004c7a34e204004223cfa7084002103831c182800080f34a54402004879a584140002660e1e580840104d926c4002208951135e018004135854400c0020009005824000c29026801400088020018088003400200100c00200a82a380880138c800105000098eec004280004c772002140002600400200600132ca0014208007802000201004400120010040220001000800441229526140880088020012018004801000900c002200129a000440d279800400220614a800e22000452e097100c002000b00600600130058024020204803001000900140040016000024961158802040d4ac255c0020898e50a8e120004c7265470300026001000808020c002001c50000a0018010028003c00c00101080205932a780082132ca0014200087bce4bce002044cb28594014001e00100201080111c58e280500081434a1a028003ca88544014002037a1ba85000101ba251c0240080dd128c012004027836f0100424f32790002040d798bcc00402068024012028005027836700404249392a380802132ca001424000780098ac0081034010008004041c00262a008040d003001804010631480040180014004008404001c9372a380202132ca00142100078b3415e0280034a4092e0420022544002841001000400200280071438a1c028003c00600318000180030018c0000e2b395a004008600200103000050a8e920028002691a48e80a00111620014800087801400a008043c00a005010021e0072b4008010c2ca1650050008a441220028004469000c012001400c1a4001800e486242c0440098008018003000c00400c0108006f1c140010010d13e003401020889ec00c00810462bf0f5300002833c19e180001447f8cf8006007803001c80200391fc636010801e33b19e008801419d8cecc0000a003001c820002801a00d002021200600500101092ad173c240005803801c024002401c0060020812003171841000e2ae1568040085bbd0656020042c6503270220026327001200021308c811c04400182fe2a8440002ca8e8cd022002654746581100134622320088009bbcdcb6004084cc8665400202145422a1801010e2a094840080891708b84010103ca8454f002021c643319001010a5c52e240440069438a1c022003c01c00e0110023140865100800e8a043208400052204da4012002400c30000a0006c1060800880120ed003000a001990d1160600028a84888021001c2fc17d808800b09f872c044009b029814022002c01a00d600000600e007008800b31998cc002085003801ca00004cc86643000821419f176200800d007003800c0081570ab8001042d07c55c00082166322a3800031341b38280040858b6830802800285b20030040414830417880401141720ac2020090b243020020449d6c17e020081c007003800811116980180101051a49052101004a234001080022511b0008400112839afcc402008803401a00a004801a00d005002200100080201120041a3c0900070004b26028003c01068e014001e001000800840e00080040042078020fc6018002801ab3208100180085f4042000a00300180c000600200100600048010008030002600100080280113f1a060024006050054090000482802a0500002252a003880041174e9950050009801400a001104c00a005001041829514a830001200199500042081fc000240004497b310648000162a015018000030068035004006003401000a004cc8063f0020226007003902000a003801c8040060a300180240028fc07df011002600200100880130060a3000c0071f70fb6022004c00400c001800a00200600840057410a0008020689f001a00804444f600600402230f687a9800014006801d4000098034002c00004801a00d028001655c13b00a000b2ae09d4050005802800ea00004c0140016000024009004814000b32095700140059914e0c0240028006001220001a09a04d18000143e689b400600780300168020038f96636010801e26a04d008801413509a8c0000a0030016820002800e00a02100127ba3dc80880133d99ec8044009003401a004102400c00a0020812007003808800f2c8801c4080079644002404003c01400a011001e6412e7840800b12602540880098254004800084c494047011000a0bf874110000b3cd9558008109951cf34044004ca8e7980220026001000808800f3c69e54088009801400e300002c9fa00124000244fd000900021272e396c0081099568aac420002c01a00d022001c4fd000910001232199500082051508a86004103801a00d01100205e92f4800421005c001100800983ec00a804004c9fa1cd120002654129080104122e117080200879644002044004801a52002100225422a7801040e006803404400914a800e2400044c86632002081400d0068088011003801c140009ae29712022004401a00d600001c006003300000a2a398c8008109ae1800a104004801400a6000022b84003881001100500298000092e08012014003c01400a600001ab80001811000d005002980000788043a4022002c37e1bd011001600c0060088011005802c044008c326194402003a1930c8210001400c0fdb00001200607e580000907ccda40030034bc26d200900120060f7805000527e93f40440092dc96e402200483b400c002800a643392018000a2a11c84084007003001802200403b01d70110016005002800050929a14d004400698cc00203000283981cb0110026b685b4008800b0068035800002802c016022002c01a0060110028005002060000a0020014300009800436e40100280021b720200146e5372801801231998cc002205002c016a00004cc866430008814512367108001229a1b34440009867c348804003433e1a3401001a00b00580180102ae157000220580040020050028a8e556000842660e35a84400102901ad0120008968cab8001102c00e002011001600c001008800b2a398c80003098010008180002ca8800509000206a7705000840b2c99a84880007164cd3e420003c30a1840180014182001804020a34e1a6c4020089a68d2c101004809a1810010824e010bf010010e003801c00420885e400c0100828d246910808025099000840041284d000420020941cd67c201004401a00d009002400d006804801100080040202090024d1e0500038002593018001e00934700c000f0008004004087000800ea0000440040054800024001000800810f31980240300050035664102003400c0060300014009598044000a00300180c0006803401a0600048012009030002400900481800132c98004880007164c002420003c9fa4fd030002400d0068180013000800402400898cccee00a003428011d480002414008ea800011295001c400088801c00a3000051bca6540180026005002800411327e800480800913f40024020048a3851c002081a10d086830001232a000c004108800cca80020440bc40012000824b18842240000b08e8474c00002803401a802003401a009009002664031f8010413003801c820005001c00e4020034002001006002462f2cf800821383bc1f002008983c81e4060005161a0fe02800265682b4010040c58583e00600099724ab4020102d6120f6028002655a2ad010040b00500280c000603881c8104003012e0e30820019076582041000ca080008010108c1d40141040030014003002081d40e06a000410ca05837800208595a0b240a00030ad05680600018007003880040f290173c11000883180022080044a8e54400104266042a380500130009484010109151000a10008409e64f300202185ff2a1012000e2fe970805000793d09e80040430a9e54f008082650e28700404130028005200009001c002a0000440140014020018008000a02000b2f296100c000994a8a54060004800600a0a0000a003001803000582f8244080204800c0140c00014bc24fd280001e003001803001227e80048400090020afa048002c0fc079020081807703b820801303a81d410400981d00e8082004c014008006001c05d2a7800821328f947c300009001400a3000038b625b1180002000829080082122c2001c01010993f4002408004801052000104225842c201001135648014000188001c00e0200834012006018002203402d800441302b8164060009002400c030004800e007008041c5412a0004020e28915000440091504a840100838002540008041c540003008020d8232b14404009c12558c202004c0900480c0001a048024060000e00500040500068028002018003800c0090180026007003860000d2a914a82001090020010300004c9fa006002042603401a0004113001000808020693f4012004084c052029021002652029708400112909484004209007801211000480020201080022009004804020b29094882200091470a3600408349fa00908004264fd0009040012

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (53*i)) &&& 9007199254740991

private def growthGroup4Data : ℕ := 0x356400a820002dab000141000163f82e1210000d6ab0011004005b55400e802002c0045c2400081a35c2e1210000d0010005080008939000681000309c600942000224e2004a10001004900050200028b440028100016046aa420800062a9004a02000505d0025080002c098acc4080014552004408001f0242cc110000525200110200060054c70810002603aa9f208001720980f200801369d407d020005b4e5a70880004da16d38408001722e69ba040010a9d48b1020008d4e245281000409a04ce40800204cc26520400109124f890200084889534410004470459e400022121c54c104001090faa65000109c8843a6810004e4404bd40800263822cf20001110f280310080088e0800280400449700014020022d2e549904000925a2a45020009b4b551c410004095f00940800220262562100010259401d020008809895680800409604ac4080022026256210001101312ad01000880080028100040002a8a204002249f27a2200011000aa20880008927cb848800044936a84208001215738f2004005001002508000480080128010014004009404001200231c204000968d3fdc810007b26d5024100031a34ff52200018c9b540904000f68cbfcd02000912540028100015a30ff14080024494000a04000568aa9f8820008b440b4041000424153db4080024d119ed2040012ad3bfa0800206c820a42a000016408521500000a002003b0000100be93cc81000785f4a1c4400032406d0f4080021203686a0400102463431020008342d4ea410004886648a400800a434244a004005243989900200290a882a81000408f8a6c408001247a000a00010900118c508000611d800e8100044756008420001a3ab001a02000d8f8001d010004cf20c4a41000463da95620004231ec3e610002111b38005000204b3dc9e660000263ca52a400021a002235a04001100118c5020008800801881000448c497140800184624b8a04000f8f0b39902000810980028080014758001420000b1e1672a040010a89c78102000811888ca808003c8c44654200018462231a02000f231118d080006000546c4080024002a342200012cdb090a04000566d23590200089094b8481000148484f4408000a44b22620001101d80021800002b35032280004400300014400024450000a20001200110710020028100a42a000041990a1c20800213b631290400109da989482000831ed43c4100042a1ccc5408002150d6632040010221a55901000281011ac80004148847cc420000b1d557220400107d5978481000790580188100041f525e1220001801800620400109d5a850440008c750878810003e3a639640800180113e6204000521ca559020002d42e74e40400400045924200026002001b00000c001000d0200098008b24808004c864431404001a00200420400138e52824804008b2f9f3481000483b4001400800a42838f900040f8e494d0880008d42238e8001046a0f1c6400082242838f900040c8e294d081000880089e680010240044f3404001217d503104000ca82909d00010980094068100024004422400081217d501104000f0011089080004b2e93fe410003d9749fd2080018b6d38f900021265c800510000932e0002800084996c0094040012cb54f9900400565a002508000490648308100049966f81200800af80279980000920b105540000880089e6900003c0044f35000020002000a010010001000500800780080028040048004001402002200241f201001000120f9008007800907c804004800483e4020022c9d4ea1800010001001d0080078ffd3d4a0000429daca0400041f1a8652200010f1fc32910001078129edc800043c0043f750000183f81fba80000c0011435010006b27cfc46000034004003404001a3ed003a080003a75800d0080080f8d3aa80200487c49d540100251a1287110000b000a74c8040090008a38801003075000142000174e9001a01001164e4e288001078004a6840100307ac9cd400082519f4e6a1000121eb1e9d000209c66cf4e840004d92e0014400024c96000a400012001164d0200050f3ce0c90000419120014008024b4e38f90002127a995c08200048008012808004a6fe934100081218d1e4a00010964380050002090eec77a802004c7723bc40100263b61daa0100120490ed10080090eb8ba6800083c75a956400041f5944bb081000f6398005010006b1d000281000323165a820100221c12f4a2000126269c7c8001090e94ae04100025256934100081235c7a0200040d001001d800004a5992ca20100329a65a822000221fd27eb0000101c78e390000848004a9e400043c0045414008020002002a00010f63282291000090e20002a0000426ba52a204001f35c295108000f9af14a88400084d6ca5440800406d051c41000180022a1200040d0011509040006b165e5c41000158b0938210001ac53796200040d00113d10100070008a8482000318a2f29208000ac5049b102000d9a8a4d44400064d412682080036986932200042435c004208000d1ae0019010006cd30df022000362d84f3204001ac4c000a10001200113d1010006b11923e410004044e103600001a2271a7a80000d0010031000086d2fab1e8040048688e7f400021434378c201000a013240d800005d2f000e801003e9770f2400021f34147e880040da5c801d002007d2e21c4800043e2b600d400801f15a003200400f0fc0005002001bc391ce204000de1a8e82000812338000a00800f195001d0040073c291c4204000de128e32000812236000a08000f195001d0400052eb8f42404004466ac2c400021423c782208000319a179d0040058cc0a1c840004a96454240002160022ae201000e8aa9680800087893ddfc820000c63454f40100163244681010009611aea10002018911df4802000c63455a600001431a000a20000a18d000510000722f5186204003c004ba140002174ab87120001120011509000085d2a8b58800084c46455640002140013f2101000911e395d040001c381caa800100c4728b920200122375cfa00010a72796b0804001d2a4002800084864064120100131513b69200011a544cc8900008d29e65e50000422928b0240002314845714000109961504900008c524cd6480004ab0c7481100020318319100800e18b153c8400050c40a1c8400035dba89e20002140022c9a08000b8a22254804007c50d12a420003e28a895210002114144a900801089f800504000944f400280200496ee71f2008006c13396104000b1810031000206b0400028200049820001401002488c445080800e444a21c4400054c74e08220000c06a54740002242f6003200010a1680035000087560cfe042000280040014400006002000a400003ac11fc08040073020db6600002e2505122000423127289102001160319ac800086867c5d480200358065cf200801b121173208000aa471504a000084c5cd5c202002c31a0444000216838355080400a17020d100008885e9d74808000d7fe7e3410001f11f2d010100030c1badd004001aff8fc684000385ae5c2400081c17a75a20080035fc1f8d040007c46cfc6808004a2347e34010024bf02b8908000f5f717188800073ab904a202002c59864520002222ca3f2202000ba43cc208020058b249e6c00002800415c40100180020ae204000a88bafad20000180082b881000305827e740100162be2a4280000a40da0686000080af26104800046224be5402002414d147a40000f0a60a3d400007850051e900004828028f5000022002002202000f000a05881000784e0002808004455e80c204002530640510200114041990204006442c0028080048ffc7fd084001412c321a040010096190d020007c420002802004854c1266000014bdc286900021188396448400088008b84840003000457d4000214bd95eda40000b14d0a790080018008c8680200300044f4404001400214e200011214d80050080052f5cfd4401002c52c7ea3000022297003a02000a0010a290040068a2c514840003400400c400081b469abba01001213d39fd00020509e0aac80400384f2e7d40200142773e9b00000ba33001d002007d1961e4800103e5f07c8100021a2690052100009a31801d002007d18a1c4800103e1e000d400801f0ef003200400f0fc00050020028980f6e80200384ba7b54100014002000a80000b1291e84800086aeb4aac400103c49ee6d410000a2272a7a00800b1241e78808004aea57508000414488e69401000a2272ad300000a875003508000588fc014800082844e0014400014227000a20000e3c39e3040400780097448200028f04789102001e0025d0a00040b11f001580000908f8018c00004a8b70e3410002545a8712000412a2c96b10001098008aac8040024464556400081400131a101000911e395d04000288c8a9e802002e1c0e55400020a0720e6b00000911c9df480800488dd73e800102971e778202001cb8f3bb101000a72796b0804002800800280400268b00014000424231320900800986f9db4900008ae68002840004a8ad2e724000220020e6a400010a2acb90a00008000839a88000461aa76124000230d43af94000109719be8440004c358002804004844c636401001d2de2a0920001186a99ac90000955c0e9022000400046434100012b90000a10001111118c88040070880a9e420002971a0014200024002321a00800e10493f54000088008c8a802002d7187433000022001319100800b7199d008002050008a82820002c2e273e202001d0d039b900800f8679cdc840007c32ce6e402003e18a00141000250c3000a0080125bb9c7c802002add8e58410002c3da0094000212b72000a08001200100050400092dc800280200480040014010024725391880800e3911c8044000507480028200036582704110000a002590201000d0e4951d0002090720a8ec00004838e0064000814172006a00040eab6178884000500080028800014004001480000b56b2f1100800e5b01b6cc000058008ab8801002800455c4020014b5e335900040d0cf8681008006867c33c80200356b05cf200801b0a10cb208000aa1c9504a000082d38b5840008480025ac20100252b9357080800b0c685c10002059aacd5420100280046a44010016002352201000a0c61a8900020885e9c0c8100015694633410001f09e2d010100050c1b80d004002ad24c668400038004547600001a17f2e1200010e0b813f500020885e9bfc8020015686633410001f09a319a04001284c98cd0040092cecae4420003d67268d220001cdf8343880800b0b399148002088594c68810002e8632aa200801604d29a300000a001057101000500082b8802003612cb34480000a0020ae202000d0ad98e1004005855ca24a000028cf4679180002015595512000110a814850800074245650804004829a106480001e14c083280000f0011951004007850020c90000482801065000022002002204000f00099d482000784e0002810004426c66a20800252a833410400113331990204006c2280028100048cb251a088001412c321a020010096190d010007c21c002802004824e1266000014b1b286900021184296448400088008b84840003400451b4000814b1858d240000b08b846d0080028008c86802003400451c408001400208c200041258b18ec8020058458002804002821c63b300002210f003a04000a082831d40000883d000280400441e600141000160f2000a10000b58400290001098384c3c400042c1ca5204020018b016e2200011206fc1c50020062c01b8480004481bb06f400801740e838a000112068801d100005833cc1c800043019a007440001940b837a00011205f00054000082bdca82420003d5ee591220001c0bc2e7a02001005b801500020582ecb0680800380884fd4000222af52ff108000f57a17f08800070008b26810004c0045c2400081c00204fa00040e83382992000094198148a0000460ca0a24020019064050202000ba03827d00020736a9b4e40010420bc08f420002306004a200041182e0221080008b698bb644000240f60074200022086571a10000982d976088000481fcb2244000255c407d4200016da02e8140000b03c00150800060008b588200015b3a5a91040016ad92b390200106cd965c4100072b58b30408003e4e8588100022058d2c38800110828960c800108c145b2c40004460a258320004200656ca1000111829960c804008414cb0640200455a6512208001c058004a40001202e00192000090008ac0802002c00455e40100173f5932b0000120011501004005c10db14410002c086557300001a03a01a200041300100d1004009aafcaa2400103957e54e200081a02a01a200800c00100d10040064fc5b048000448004547600001853c29d880800b000c984800206800805e8400034004544420001a00281fa00040d00100b500020680064bc4001038056007410001aab9296940000d81db5dc8200058090a5060000355684fd3000022002000a40000d55b00052000090078a38810002e4b04fe204001200227a2020009

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (53*i)) &&& 9007199254740991

private def growthGroup5Data : ℕ := 0x9e44f16b80a1000d27813bdade50400349d64ec928041020c27713b64a40840830004002007141000d27593b24a040408300040020070a1000d0050008004014085249b24c6af8a4000f0020010014580000c00800a0021c000030050014014380000c00a00a0051a00003924491dabc510003c00800a0020e000030050010008680000c01400a00216000030050010014700000d07caaa093148000f41f2aa842a282003d55483e093148000f8170024b08444004605a0092d4091001027080309c205800409be00c26f8160010002002400806800145502a826eb0200051b70db89b8c4000149b64da00281300100008009a82c0400240020010038130010000800400a04c004000200126c8c1001069fb501a7c05800140044d8262024801469f8509a7c0580014002aa00008160010002002c008058004a45ed3b9178160005001135003e092004c424212109016000526993149888480034b505a854f012011080d4f9603205800409844c1004984001429514a9536048044498c4c5262212000d233800800484800349844c10841840009001000a44604804400040020059840009002801400a048044497cd33095816001325e12f000804c00449764bb002813001000100108c8014044077000225d0850014004002478604810248bed320d4816001390d12da018012084e021010698813001169834bd8fa04c0044954d2c255016001425492a1a5619000505521da00204500102518758946058004da4ca8b692016001329a1484942014084800a001250140010d24c12640180081424930497006010050920e9074010190003c2d416a001864000c219800c008150004086800400404600107fa3fc9a2e1900048926d14249016000b001000800405800140100050041c000100040020010c4000300100040021400110004001000890004400100040041a00011002801400a003104474e48b07681201100011190910430005001800c00601404120008004018805004c01800c001828040d0021480a6820210440100050048808411001b41800a0e0003000800524188084110040015a0a0a8003c0080049e901280110a00da890481010242803722402040409a90920890084800240100050029c0001453529a4a8e304004c0102b8153092000d0040ae054c1480034012009004304001100400200106080024012009004800c40c4ab002001000814252ac003001810050920ab3d9fa84810048222cf42310160014003801c00e10408499dd1e78f3084021100480248da04900140080040020130012006003000e421001400400c21f828041300110fc87e0c8004d9d73c267481600130008004002021104c87245329a01240130060020018810041546e8d651b816001166fb37d9bc60800159bacdd66e1900005002001000804c0045456a2a66a8c0401320cbee9f720c8004801800421b2044005665a87d9920580049f60faf7d70160009220801c012430004800843d004040060c00210ec012100183c760a0e0f50160013006000886a830004c00e0010039120009006002c018058004801800c004894000c21710b8010c100048018003153001840d0038524858140083000e00700091200090048004002040142400e00700410c001200400240120401424012009004802050900480040020081425f20f9065d81202137c9be494020081425f1cf8c50081005097c1906996e490004801400a005103000d00500280081480034b50f7d05418100102ca3df024c504003cb50f7b05412100122ca3de824c4440044c1c9f07bc88102102e127bdef0104083ca429ee7bb821021229027b5eec04408440780042038830010128800c80c10c003c0780042028230012005001001220c0040014003004843000f0050028014340004001400a0050e0000f001801595814100300080076558a0400c004802635829000300080070028a8000d001800c0062220034c1c566004803020f290159801200c083c002009003885000c00200100141a0000c006003000861000d003800ca8e060104c00e3eb4ef818801300380047be048103400400a001a180012004bd8c7c00310030012009004868001400680340041c0004c7a83d44e5008c013001800c00e02210487b0387001891001400680340041c000487363ce00200601110020010008610004000800400218200102d416a078c01c0040006008004000c412001802401200310487800011e108880131e0000477e222004e3203bb1dc800c4132ca001000a104083c006003001841020f2ca001400a104083ca4298f4c700844120038ea850a1180040bd29754ba800c4137a2a5b09fa4840048002001004002050d000800401201104300080040020824010000801818280900380020021ca80a02142d416a06e820900406e80a82a38a800130018010002a20004c006007000a28001300403000024020850006003001842010f006003001014008380100040040700012003802001034000418d600400204a000f79e00546e82210040f987cc2a38a400130800004006120043de740072a088840101ba3ce18c60940048700c4f1bf00e00051bc8dc26b415000406f000100090a00054a1251528806800440023611b090a00140010d846c2828004c6d236962d80a021462bd3158aa0380014a8800500284300102a2001400a12400400024f3000805040c000800400cc2000362d222711390a000d623800c006828004c00a00300189040110040020010c20003069c34e48a80a40117423a0c67c043003450c0010f5a0880130070d1801c02a004468427361b1810014006803401a1000c28004002185981000e00680340144801048004002185981000a138099cf76005043c4cc2673e1801410f0ed0c88672022102c4c81da19c808840b27ea360006180084c00600a198840030e005000800410208389fa81200186002130038006674604004400a00500288404111209e5118c030103cf220e4463004840f5ceb07983a12200418365910e609100130069708b84210103d83659118f89100130031708b84210103c0025c22e1084040f003801e294184004cb840072e1004840f2e10010b84012103cb840052e1004840f5c7b0658340a2004c61e30f00180a8013002801400a028042c00e007003804810b003801c00e030042c4022010df806010b002801400a00a042c6120090060100509006003227cc2000280183060ed081010e0060032278c0200380183060ed081010a7140004a420601049c4c00129081084125b7877c3ba801042e94200c0063800010a510030018e00004000a881313001050917c802439e02a004dd9c4fd70f9020112007003801c044085049400d0a9110800917a0028038444000c002006003008410d000803401a4010434002001006001410a00680345e4044042401400d0d9810c00300680345e0044042401400d002010c003005003435c043000e6381b80dc008410d70bb858da40050428c66643319820410a892003401480600345d62eb602001821029a211d08c009044c3342e7006801410a005002832e6001024002001000801440a29514a8fc6602004414a00d07f812040e0bb829400e10300485a40a500384240120008004002009104c002001000800c4131680b417e600a0448d1268c3440c40013001000800408a0050ad0568003009010c2b415a0006044043000c006001018800c00680342a200b004400a005002822801100100140d6300045000e0020a28c0011400694a8398608004401052a0591808011004001400a1080428006003001824040f0008004494c040044010008004009010c006803401a024042800200105630100110918034c1c00310404ee007000b80000374493f5d121000c4c01a00d006b02000a0018a4852802a004c00a008002882401111d2f44474026004dd08e83136810c00d1448a2050e052002450c001142a0880130058a0401602a00440030fb00084202120048004002822004c4e82735e49810014006803401a1001828004002101981000e005002801400b002c01a00d0051200112006803400c4220048004002101981000a138099cf76005103c0140010008080509133099cf86005103c3b423d131808810b13207684c6022042cf767bb000808c00f5b3095c2d0122005000e001979980040f0e69438a68108084c01a00d107110020e0030018416440082800a00500288401111209e50f20030043c0020010050c080143c88390f20012043c0020010050c80014000800401803400440140010008008509295001c014242004401823b00299000115ceae71736122004172859109f89100130069708b84210043d72859111809100130031708b84210043c0025c22e1084010f003801e1b0184004cb840072e1004810f002951000a32000400080040c6861000e2e10010b84012043cb840052e1004810f5c7ae397220a2004c00a00200482a001410300080140a2005000e007003804840b002801400a030102c002001000802840b0008004002028102c4022010df806040b002801400a012102c3fa0eb00130080120ff003001204014243fa1fc0013080012000803001842200480021fb0fca0880120060032188c2000280181f40ed081040e0060032184c0200380181f40ed081040a7140004a420600449c4c0012908108112000800400204014243c81e300600882130028014018212004400a00c00288c00115b7877c3ba801102e89800c0063800010a268030018e00004000a6262f080105090e8802439e02a004c00a005006890801100280140122600045c404fd70f90204120e287116ca1a0002801a00d00680c400a005802c016044085023200d0a9110800904100280384440014002006003008440d000803401a4011034002001006001440a006803436a044102401400d0d9810c0050068034362044102401400d002010c005005003435c0430014c66643319820440a852003401480600343421a15ac80182102c21af8d7a081104c3340fa006801440a005002832e6000424002001000800850b00080040020050428a5452a31998080110ba00341fe05004382ee174003840c0120ba85d000e111004800200100080441130008004002003044c2e417259f00484123449a30d10308004c00400200102480142a0150000c0241034a80540001811040d0030018004062003401a00d0a8804c011002801400a09200440040050358c00414003800828a300105027a1415918c1001400694a827e610004401252a09f1808011001800c006088043c00200108cb0100110048024012024103401a00d006809040a0008004084c0400440060030948a1000a0918034c1c003044004c007000b8000056e8b7449fa100184c01a00d006b04000a0018428218032004c00a00d002880c011002802400a21100441f40faa098180113587d04e0f8802084c2000ff00501880142e11648b9240c003db960012950810211005002a8220600430a540070038808211002801400a202084400c006a0801a000b581000c00604410380020d706b080c0130010008004060085001400a005038001400080100080e0002c00c003003818021200080100080e00030195293065090040e002801400a0880844002dbc2a20c002106dcb6e0a88108084016c0b500204202102871708a1c420083cafa57d2be81a000b05280140040e0005014a00700103800140050008146062005001000205081880142e11708bda420083c004002a03110020e0050028014009042c006003575300401200382400b408c0014002001000a900013001800d5cea01004c00e007003b1000120018214afa608002c01400a005012010b003801c00ec00044800205d295040c0122871678a1a025004c01400a005302000b0050028014038002c00e007003a10011227e8004002440044800251b2a0005020e0040020afa038002c0025662a0006020e003150000c22008340a204d00480c020b0258144012030082db1855c2b100c800b6c7957cab8012082db1c55d2ae008820b00500280141840034094ac556308c00132ae3630ab6032002c01400a005061000e0038024002224003400201e000804820b2a09554002224003400a03b0020214011001002006c003083001000800080e00130020014a821800838030001004a0c001300480a800c060103400850d002120400f29514a40023040034a4c526292830801300c0004012910004c00c006003020840e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (66*i)) &&& 73786976294838206463

private def growthGroup6Data : ℕ := 0x249cab0557b40000c924aab955aa80003053a103081a12001069e409e04a448000ea724ce2652120010912b4d1a68e0000264484bf2602120010911905482ae00002643ca9931c284001325caa5d52c4480046a68a8e546912001090b2a31a46818003c004638691a048009909003150a8030015a265566893040005a980004002848002ea54fe87f3912000d001151c9e8c08003c0045472e1310000c9013f81a1c802084ab4ca73539112000d9e9a9c54e22480046a4e62531291200110010010008848004428036a23fa040409a9091fc8ea848002679ca6453290005096803f708f080014259fe4fd290b0400119e5a5752ba20014267945662b31000509001001401284008319f662631310005098f7c7b92ac830003d4aea5352b042400552a294d4a214100159f24f352698040058f533d59ea848004a3d4ce8674212001167391a59d48a0002d9d0a3f520906000f674290147e45000319c8a3d51e112001267228e94724480046772a3151789200116719daced644800463bc5282f492004121e1801000884800459b2a32519112001266c28b545841004423b2a24513112001122510bc88e818003c890447318a14000c663a879438448004275ca1850b89200119d8a8694104100442a1200c0f520401109d7a8694124100442a0c00c1d82040110662285942c448004a754a14509092001100aa8552b4450002402a95a50a90600096621c78e3c448004a3a53a79d41120010661a7e942045000319824f34fd106000f9d2a6793f4218003d9809fa50610280119d1a7e9416250003197e9fa50611080119d0be65f304401046a12cbd8e4a1004119cfbe55f284081046a0ccbc8e2a0204118e1be453e2408083d97471e50290005098e13e353e24400830842f8b7c511200099ccbe253f6408084aa08b6d000a02021200113cc002c0400400044f3000b01000f00113cc002c04004995c4fd000ac000106569610002980003e36260e41f301000d654a7a4b5060400419509e72ca141000f8d3000400298000487e05344f110900031f794d13c4424000c6d20017b5209000302c000c006980004eb386504ec090010b1efbd7d3a0411003192a7063832600012646a700a1c420083e70c9b94dc100440fa6c4626314801103e7089b44d99004410a6fc62631480110419189ad4d8106000f4d5256d35011010267009a44d10c80010644268d342520004016099f279982000d4cea66d2bc109001632e76b3b590600129bda66132e4a0004a9bac806432280012a6dc644bd2c80004a328f4f642b2000128c9bd3990ac80004a31f3769ba9004412640264132241800159004f34c810600099b9a62130e304003d8f852a4c3141000fa6ca5fa6e04a000440045d34ab206000f63d9940ca041800426dc97c4be886001063d25e52f641800418ea008004a0600109b5974ce3e41800429ac008004a0600109b4a5a52d440110469ab1898c520044119b3bd11e86408084a9a8c4d000a0202124b13cfd26a2110030740008004a060010a68a5658e0c080038480202000a08020c001000424c820043c71a7cc313150000e1c62554c4a680003a2ed35d9ae20a00101be84f070a83000147063842b320600051c184f870283000146fa37c2b320600058ba14d0a6894000426b056335808c000562f151127c412004298cf2c795a0a000d9aa9ac127621800158b454449e1048010a62bcb1e5682800366a4f28793882040d8b724ae6a040810346c64fd40a980040d1ae93cca9040808386be93249890a001262724c125a50400422da92b9a6108040d1ae953ca82420083188a91c48d90a000fac8245d22c42800158805942ca10a000f9a3a44d228228003d87e91248890a000f193241520842200262c0198102380000a8af09c84a0e00003a2ba901480108040d8ae23e91f2402103576c7ca3e491080035da23c51de422003e67c8ed475888800d12d2205102422003d1c08df46e048800900120f8fc880410262b032d0ba241000a001003400c822000c64c8ca46890880098aa003400c82200262a6793463911000e8a91e3d18a44400280040050062080112870a2f1de240408384728b845d90880098a618c8ec64c0004a29e7683b111080128a69d94ec4460004a2986323b195000129969d60eb0380002983850e287104040f0010c64008882003a290645319140800e0970c50c6c842002c00430f189a08800d1891470b26860002c61ce3576f108800d8a338d5136444003461089139810084111839cb8e3e40210456e888d44710880110f29c7ce3c405000d6de1cd38b200410ba508030018e00004226c882389121000e17b98c8a9e4220035818707382904800b001003401a80104340e400d006a0041125ab1fc0aac401042e91e83e95ea09000a60098c8c4a401042969c63241d901010a41bbaf4d4c20500297f682d34c200811188ebac82eca000446238eb3168a8001115f893f49fa80804457de54f2c9912000e1634458588814002858d115161a05000aa41991504440a004690200114b2204011a40000452c88100466146813401180012889acb1656860004a8fc00715ca2040115f21f8d032418002902a8144088c0800c08a8041640902003000401027a242000a00113d054e8080828cac65032a890800ca383a480028020844ff46523fc050800c14818c89e640a003e10000d31b300800c8810020b24c0800284967d53ea108800987c0660408e00002a1e8272128380000e8799f3cf9c42004361e27c53e2100810d5db1f28f92442001576a7b83db108800d5da1ec4f5e422003e5e87ad3d5888800d12d1784bc2422003c00400d003208800b0011748006c0004344967973cf9088009874003400c82200261ce7933c9111000e8729e3cf1c444002800400500620804128709e01cb2404083847277a3bf908800911ab949ca242200265d076b39b1600012a2b801000a980004a1b46323b1930001286e9da0ec4442004a1b67653b1118001286d18c8ec6540004a1ae65433596000123ad1d60eb238000265c07583ac0e0000a5ca9438a1c410043d7265a82d4160000a0010894008882003a5b874a3a488880105c91914cd642200421a8645319140800e0010820420822004441e20d322a80800b1060828a82a20002c40ee3571a1088011ab79559c6c402103a5a871d38e9088012a28c2fe17e82200483ee73139810081110fa9cb8e3e40204456e872839590880110009c9ce54422004400272639490880119661c74e3a42200483ca71f38f1014005a2742fe17e822004a17a00c0f1300800e85e00303c2c2000283c06322a790880095b78734e2c801102e89800c006380001085c1c4ce2448400396d870d386108800b85b0034c66c02003839c6322a7908800d85a80240aec2000296d4707382904800b039003401a80110496ac5e22ab100440ba1d168e57a8240028004004002a60000b5a818c8c4a401102a574e0f7071008212a1c2d38002802084969c632357901040a354382cd4c205002968c69934c200841184e37f02eca001046136dfd0b9a80041159e13f49fa810104567454f2c9914000e00cc25406880c00280330940afa03000aa169914d0841200468560010872204011a15000421c881004655868134011800128492cb1656860004a8500070a7a20401159399e0c664180028ce86733380c0800d08a8041640902003400401028e244000a00114702548100828cac65032a890800da0d37680028020844ca6652327850800d08398c8a68412003e10000d31b300800d83f8024c62c1000296240c7063a0300115871718c5c440042e5385932d0120400507e98b60f684008396185c4316108010c5851728c5644004320f462a314918000c83a1860002c02004a52c61130810500108380348002814004252860d3061060010838033800281800415fa5912c8a80040e9489828c1230800415f85f42e79420010836982018e90800415f66082c2282001083636edb74460003251850e2a4182000fa04800400ea08003e0d6602300908020f05a17e8bf046000315e454f2a7910020e5789438be4420083e50c5f02f8098001183417bcbde4600044004aec575a100409572800c00680c00140025e09409100409000962a50244010241125832c1903000fab01750ba4444002400407c00523000055709728b9860400315c05ca2e4141000c56f9718b8a508002e4f45c32be903000e039002801080c003e4f05c32be903000ea00802801080c003e80000a004203000e93a9668b3a201102d5b052a29510044118289640b1e4000c455a85122a090c000b93895f0af623000460a251b2ad10c001156895c8a8043000464dc5662b410c000c9fd002400c830003159c5462a0988000d5661448a24420083609e5132a310c0012934958cac622008355965412a0908020d56514d0a8042008367f1047825b0080129fbc132094c020048004046022a0c00139fa15664c6a100039582555000a00820b560154ca54600084557c5462a3100411292f93f4a8a402104a7e000155ea00841255d944ca26401044a4b8536299884020b55d14dca64490003956e0226bab04000b9f6145e4b2402104556451328990041129f5801e7d4801083001e4f3279900420c

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (66*i)) &&& 73786976294838206463

private def growthGroup7Data : ℕ := 0x13a89d201c2741e00003005002801400a3c00006d6d6b63541aca2940051ad6d6a6a63580a2800a35a5ad0d676b28a500146b2358dac4d6028a0028d5d6ae356dab478000300040020010008f00001c0de06cd5710a94a000b81a40cc24cd541450016d536a93545aa02940051a9ed4e6a6b530a2800a00080040020011a400146a500080041c82260022d49001000866824c004195eaab9223520254006b51da8d24355602a800d657aaae485030215001a00200100080040231052a85541aa054fcf000058008004d430012e000130010008004d0b6c000240026738008004e8000440040026a10009e0000811748bb23f91eb240012270138247d23d648002323c00248ee47405804259cf2311ae0d70c90008934a45a4d22688160110002801400a00542c00224c7914131c98605804446ca4afa9a92c90b0008001c00e0260133120011003801ea6600722c002252a2952a3ca54458004400e007003801c0922093fed506ffc7fc8140509541bfedff4ff900c0a120a1000923c002458001640e0961b98d4d090109c81c12c3731aa112021490348147f03f86240024005002000c008308044000a0040040010680088105400afe90029c001107f34f59fcafe402c0220004006003000844804409fa0014ab105480a209003087c44124281444120ed001c29242c1a0041800500280163f22a0103400a005002c7ec540206d4806d437223ea1201091d5810188e00218a00291f406303180e4b04003400a0050028015c40008801401800700609a001167ecf35fb6cfe318002236723a04c06ce01814248decf300211880a808833c88de0042310070110677801d9e11e602c0222fcf7e914a88822140845fa2a42295001c428108bf4148452a00388502117e65451f92fc802c0220a3e7e59199f9445800240040020008c40092209c7748b71dc8ed8160109668b34199ecd30740024f9a7dbbedd4442480441f631d67d93eb40b008811100800401d8206400501b81000801ea428800aa0f7d13e85f40078004df3af9f7cf28340f0009801c00e00c0063140012004802c00e0070280a120070008020018438004800e00c000800c8e0009002c010007003806050900280300180071260022009004004475e01814248244112091044780009904000640f20731100117bf4e618a0f793020420f7f9cbb2bdef0504083defd3966283ddc908109002801400200505180030050028014002152000600420201c000ea0408400063e50388015208107c6ce3651b18d80f00014001801635e4020a88018004003c6b8802291003000e009004c6ac6a0006151ca8e5472a3808c4131f301e6354ca73820020003001b2987e268400453ca5c27b8bdc0028187a790b84f6f7b6805030f00200100083f27400022c93001800c79858400340060031fb3284318009001400a0051f93c00010001001c0120093c000160030018fb993c194004800e002001800d500085bd9d3ac9d67b3000c51300080080060036800216f5e1ea8f55eba06210487b20030018f4c0c600993f49fa3d71b906880127ae0f547aaf5b031082670638300040021a20049eb0f589c49c1832800980180060060020b4000a003000c00c0051a80014007001800c00e062104800a00b0060014434008951000a00500284e001012b0f1478800410c02209964ca96a132801c04400260021db024800e20a0edc9faf4d7a6001c4127a5bd292ff37100e041e005002802c01823800466da96d7a43d1c8700080ea40103a80048064105002001001600c11c0020004004003000811c00426ca95c79ebcf49480090dac6d639e1ceb08020c0008004002001014822600e00600380183c000507340031b300147800098e647123861cc2824010286cd8824c126290021e003635000c002621004000800300380147800070ddc6ecc61002054801016214a858800730a00223611b08db86dac0808386c23610b680a9840106001400a005002b810011001800c006003094801e544004951000a12c0040a88544004801425800800040043571ab30a000d8b38d506a40b12540028003001800c00a42900440a22830010a1010c209810987031a61b81c80038b0af2178ebc6702001c33f00389183b42a4002800200c0010031050089b0c5862c3061a9888014006003001c0407100014001001003001880a044ca8433343a0cb004c087bc0d1ae4fd0019144012197001c00400a013021e32100500080040460438006003003000cc082048018006003001b800409003801c0780033100812c26194b094474844084c48e002001000904c001890a1d50e9a56a088409000ae94002003019081f3357302121cbe42804480020020060031084089803024800517e2910011103003573c2e20038806e495cb0c7463c3220041c8eb9618e8c78544008ccaa65332876f80a81130d7b055829452211082200c0010030018015100d8222ff17f801c0c420907683b41dc00600944030ed07683b200c00388070b20e1870a166222100c0080050df86f434400186bc27a13d09e90184110dd44ca26349a203082349b09ed26a9304880844002001000800408c209c4c225e1b80dc108410d02f0bcc36d498203082312e5b1ad8836c4050428002001007003110c009801c00e0070038118412000800401c00c483002611508e069c238881042834c0200100695102085cc6d090b575ab9204112003003401c00d413001a00600680340188260034008005007000831008a179cbce18f171822411175e0b7c5bc2dd10502222db00380142d620904445b600700285ac406088cc55b0482c5fd080c1116db001ca542d610182233120b8a0a059e20904440720011603aaca300051708a84eaa75481e000a004003401029f48c0014003003000858a072003057a0071603a9463000502468fd47f000822c01159784001fe0071310018be708003fc00e26800297cc10007f80048d00052ca42000ff000918800c147ba84a1a50d0c8081e28f7501434a1a290103dbd014b5f09434124207c4442942b75f1a028213888051c56cbe240504274770a5051e8ecb00084c25000415a000c124207800856a1cc006ac1000ca3a0adc56d47358004262b80020ad0006098103c0042b30590021608005058025a00200100d01140008004002001480062600d006800e10c2c20031d122a31510a848140890468160bd814e98180030018928158002015802800c0010028018906003801800200600292480050144506002142021811313eaf2c44ebca039000b0f95e42f1d78ce04003a1eebc35e12f05c0800509b800e2460ed0a9000a000803000400c4140826bb95dcaee177a622005001800c0058101c40005000400400c00620284130018004002003380021abac126aeac474844084c48e002001000904c002890a1d50e9a2ea088109000ae94002003019021f2ed7301afdcbe428104800200200600350c8009800400400c0062108413006049000a1d85220022206006ae78320007041400a0040028014644008392572c22d1170c88010723ae5845a22e15100232da96ccb61c700a2104c35eb7b5bd5148844088c31e18cb795bc3088012000800801800c451002600900100243dc01504156e61e80f4001c0c4089000400400c00624880130ed07683b800c012820a1da0ed076401800704161641c30e142cc444082801000a1bf0de8688005003801c00e00702302241af09e84f427a40604443750b0857d10c80c08881783721b6a211018111a2204f688744224404220010008004002046044e15d0ad0dc06e0842206c2b16c6b620db101440a000800401600c4830026001000802c018886004c22a11c0d3847110220506980400200d2a20440b9601afd6aeb572408824007006802c01aa06004400e00d006803140c008801000a00b00106204142f3979c31e192044882200400200340181260041c1018b0c50624424208861800e0050b588444110c3001c00a16b10188232b77011a5d68a2031045c0000729505f4406208cad02e26900b788444110b20005bea15928c00145c22a137d1be6078002801200d08e0025230005000c00c00202a81a800d0ab001dbde15918c0014091a1450a4002093004565e10007f801c4c4006acb82000ff00389c000a59684001fe0012380014b2908003fc002462003420cdea28694343100878419bd250d2868a2010f6f4052d64850d045021f0900a5052164c812084e11e1470a32c95024109d084294147a102c002130940010286003045021e0020a204fc01ab04003683c1480a350756001098524286004001826010f00104f027c009582001412e096800800402c10500020010008005200309803401a0038430b0800d6e8848023e11e209082411a0582c5c1fa6060014006119021000806600a4a7db98dcc3180830211003801414e0a71b00028101081000961e070044c10408205a80280e010a03c4a540f00778d8000b02f801c0020071030422007000801800666000501b8001000c1d0806089002800800406a838040b57fabfa818dbf03c00204f42cc1660b300841430010004002032c1c02064a4251eafa3038c2021000400200100081220218db600394a95ec203044400a007005002061800a001400a00a0050c30014002801c014008186002600b04902495d204d004cbc4ae65734a1009a009000800200a00083a0005000800401400140908260010038014014b02004cafa57d2da95f40c80861688b4459f2d08308213033818a0ac060601022206182a817a0a80820c449fa0010048018960009002401200900482a020d2b393ccacc568041882605202a41380a0032082c0a60528268140064105800400200100088c01135612b0d588ac21190026042020c114002052082caa8d896c400e408428980a80540360041c00114002801401200961800160010008024012805044c06603255e00c409420a001c00251c28d981020d81d40f24b6d7408902240030021454a280c4083400a00400180183c0009800c00c0050020780012

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (79*i)) &&& 604462909807314587353087

private def growthGroup8Data : ℕ := 0x34f5546aa2550916000390ccf8152aa942a40017536256aa3c95a8580042427002544aa18910088c84e000a875431300111001000493c00142c000649a68fbff5a3c8580046a58ca416b4f5d4a0002d4ad9493d8211a860005a943429a12d08424800b5201b50dc94d88480426b46fc351abf088b000291819c4527670a1600098ed28a5450a27224021a44f4f8a88d3e245800463aefb39da3ed88b00080009f4e6387d32160009a7a0fec7f51a978000211a531898c5ed658400323465667afa7408a200646807b63daacd264000c001001000ac9b4d0001b4e01e83241eaed800026b2e9c6286a714844107c66991e004647208820fa6f3d5534ef54206042518e4ba25dd31a41804423189744bba5cc830088319de765942a7948010f8b9a50d282940294001f17062ecd5d8b88380016980c44621b109450006890001abbe00320a8011a5eaf1578934542900074675e04d11780870000e2b28d52c9a35080a08952c4658c28613a48020a8ab2354c6c8d420282251503b51da6662584003a29c7673b34cc0b08005452ddccee596f968000911199acc8a89f39000130be38c9c62592423000e26a87d98f21f0864005c4cc0080053f8260800e899801000a7f04d000155802c21610b08488084692c0010008005110108c46104e82698891c000c0b18a7853d486702000612e15e8af6af8e04000e9082c4161ba9d0d00050008c1c5c227a232000a8829fb8fe2e872050224bd63f19f8cfda708002a2073003f31f94894005830c01abbe00320a8011a342f157892fc429000b4675e04bed78087000161d67633d31e94c08207c378ed4769973161000e86e1d9cecd2e52c200150d972339165be5a0002444666b3229d1ce40004c344410e370d5381001185f1c64e312c9211800b0b7384cb0ce10432002e162004002978930400742c40080052f1268000aa24800400200144404230973459a2a56646800342c611b08dd0c1c0800285802ac156ab33810005a1700d02bedf143800140023071708a388d0002a10664232337408242092c54c6663331f1c4000a840ca88c6e63522900174086dab6d2514468002e80527f00501e98802065578b165882c38c0821056a9610b08584241042305229a1568a8042408360a05342b41500850106cfd8ac304b82530c001201800bca885434d0001a02e2a140fc05a824083607452429193f48240888050a1c50d286922010f

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (79*i)) &&& 604462909807314587353087

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 5552 ≤ i then 7 else
    if i < 3441 then
      if i < 1267 then
        if i < 15 then
          (growthGroup0 (i-1)) * 8 + 2
        else
          (growthGroup1 (i-15)) * 8 + 3
      else
        if i < 2737 then
          (growthGroup2 (i-1267)) * 8 + 4
        else
          ((let z := growthGroup3 (i-2737); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 4695 then
        if i < 4152 then
          ((let z := growthGroup4 (i-3441); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup5 (i-4152); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 5098 then
          ((let z := growthGroup6 (i-4695); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 5463 then
            ((let z := growthGroup7 (i-5098); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup8 (i-5463); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def matrixProgram : ℕ → ℕ → ℕ :=
  W402Shell.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := shellGrowthGuard matrixProgram growthWord 9 21 i j k E || localOK 6 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (shellGrowthGuard matrixProgram growthWord 9 21) db mask 6 21 i (rowActions i) = true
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
private theorem page1 : Segment 1024 25 :=
  by decide +kernel

private theorem allRows (i : Fin 1049) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (shellGrowthGuard matrixProgram growthWord 9 21) db mask witness encoded 6 21 i
  apply enhancedPairedRow_sound (shellGrowthGuard matrixProgram growthWord 9 21) db mask witness 6 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append page0 page1) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 6) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  shell_search_conclude (total := 1049) (root := 1048) G (connected a b) (by decide)
    distance cap floor ordinary atA atB near matrixProgram growthWord 9 db witness [0,1,2,3,4,5,6]
    (by decide) (by decide +kernel) allRows

end Erdos64ShellCycles.ShellDistance6

namespace Erdos64ShellCycles.ShellDistance7

open SimpleGraph

private def blockLengthData : ℕ := 0x28c4700008c5c391c0d66734a7df2e6982e93c9a6131a40004fa9e06a4682cd36dd2e2754efa322796ac790001888b3817f3a7437a0d0ad340970f2b7681b2400000007f75898967a3a8695c8a685f6e7e83f180000000277aa4fb6428301faee631671759df6520000301f4fee13da38ac4e371f5af096fbe584d6900000001217985ee4b12ffc27bb1cdb5d339e5fa00000000855a8280b04393c6d4d9518281d67cad800021a9b28998c0522fa6d1cc85c27152e97c17640002c1c1686d4ca59f2d390aa94c8f622dd08ca900000002753d9991ea7a816a423e7d1a637195be00007bc677e5b2c16d0e976e30e4e7a26a8d9e7490000e46f40a0526ef87315cd164e31d189361a7e40006347e708c47ad8aecd623b1e26335a3522d3900015eeb71ab5fea85aa396d0f9b3c9627c46b4e7d4fb43d09308732124937caa1b0811a84a1444fa00000003297219f565e5ccede5d314a4847cd3ca000089c7d08a26a9459dac59d7a12863e990d4c6900015ed69423a5ac9391c0763a31a4ce85d198fe4000138fcb069422a542ef78c7a6f64b549d9e8b90000e4d2861f58e775ba4db6c72d28988b87f2d640000000de9d80b68258787ce6856a9e8bab78868000000036ee9754d8b7ab627638f0b4b37d9456a000000005d5d6c998c8adeca9dc0dd7b878c83b68

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (162*i)) &&& 5846006549323611672814739330865132078623730171903

private def blockStartData : ℕ := 0xf59ff50aeb23e023d661ce35c437ba12b0e8a7bb9e2193748b607ff274da696b5cdd51094a1f3d7634b5283c1d1a13f6097e0000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (16*i)) &&& 65535

private def blockData : ℕ := 0x6a1f21390bc87f171800350fcfe5f278f8c00371b90ff87fc3f5800dc7e89d87f8df17e273ec00d45e89d1390bc86e43f7b0154b803717e2700063c80389f85fc3f0c03717a2f61fb902a27307ec2f3c06e2f45ec3f44e60fd86ec2f4c0d21790bd17e20b42fa1bd0fcf06f8a8dd1bbc2a37a1bd0fe0c140085e02582a970d21b90dd90880045a0400011d0486e20dc41fc010021680b21100089202a9c680002360a3746e00008ac0a37e5506ea0fe0c140085602000088e02b9a43721bb2110008a408000232090de3264388004e8641bc83f80200429016422001114062dd420fe87e43f47e4375bc1100159c6e8df75307ec37535ba840ff41fc83f507e1037d5786fa0dc607e56ecda20fe87e43f47e437c6e8dda60fd86eb6edecc4840ff41fc83f507e10375bc1100159e1be837ddb06eb6ec3a20fe87e43f47e437a4e3408014a1c6e8dc60fd86e76eccc24e90dc86e10de41bc83f802004259088004661314d107e43fa1f90dd5c6f437507fa983f61badaed33420fc87f43f21b800005271bd0dd6f08800a4a83f00000a2260fd86f46cebb4c27441f90fe87e437c6f437507fa60fd86ed76ee984b4207f20ff41f840dd6f08800a4f0dca06fb503fb06eb76c2984b441f90fe87e437c6f43747e61fb0dd6edd1998530c796a3746e22a372837507f060a004110168558450d106e20dd908800478486e906f20fe0080103c059088004560621146d0fe87f43f683f195b108a6ea20fc41f883f040fc8c990e20013216cde426a90000149a1fd0ff687e681f800002731a19d7908c864220011961bb0dc00008cb0dd542907064e2dd9a1c566c1f868675e4ac253b43fa1fa87e681f88bdbc8425a642200119c6f8dc000119c6fc37e1f9491709a690dc86e4370837107f0040080202c8440023a0b256943486e437e521ba41bc83f8020043e0590880046c1998945a246800012a1a1bd0dd1beaa0dd41f8e0d1311310c8c82ab48ba6943fa1fed0fda0fd300801391d5bad2292d3c1ff83fe1f9e07e4dc5bad22b2d141fa83f283f2a6b4988a49ba1b97069887125f35311fffc8c8cd06904e9a988babe464373e0d310e24ae6a623fff9191c1a414d4c44d4f2328cdaad2622b2d386fc37c6ee0ddc1fb5a4c453064d107e20fc41f8207e0e211691491ae1bf0df1b9c1bb83fd56aaa611691693420fc41f883f440fcd7b8aaa9845a45e40000052590880046586ec37000013961bed83f0b8aaa9845a45e7441f883f107e881f8d555308b4a28bc9a0375caf2aaa61169451445ae2d0de86f437d06f060a0040a0530d21b90df940001150486e20dc41fc010020302a79894d1a43721b800012a1000044c121bb2c837907f004008040bcc4a69a50fe87f43f683f2ad7bb98942543fa1fed0fcd03f00000525eee62509d1607eb03f307e180fdeee62522d9000002538df1be3770df87e34bb98948b6774000094e37c6f8ddc37e1fa2931290449b43fa1fa87ed07e1c4c4a42923420dc41b800022890df641bc83f3d554cc4a42d26820fc41f883f040fd30080139366eeaaa6625217968837106e4a4374837907fe1143441f883f107e081f8df08a3400008a38df1be3770df87fb14aaa98424d386fc37e1bf8374aaa9845164dc6f8df1b9c1bb83f90b09a1bc3fe1ff0fde0fc8698958584646ef0ff87fc3f3c0fcd5553312b0b09c9a43721b90dc61441b883f8856aa29ae8358df1be3763462520d4320f03c37e1fb1a312906a190081634240229ab21a21b90de4521b800043c1906f20fc00020d02b8d31be37000024e0e3763462520d4320b02e0ddc1fb1a312906a190d0573787e20ff1f90fd5c6e437a1b92983f61bad770fc41fe3f21f800005271b90dd6f08800a4d0dc0000298983f61bd17317787e20ff1f90ff1b90de86ea983f61babbabc1f840fdc1fc83f00000a4f837081be8c0fc9dd77c1f840fdc1fc83f5bc2200298f837081beba0dec1ba30a816f04400567c1f840ff741fd83f161570fc41fe3f21fade1100149c6e43750dcc1fb0dcc6c279bbc3f107f8fc87eae3721bd0dcc1fb0dcd99875c3f107f8fc87f8dc86e0000149a1be983f61b94f332599859de1f883fc7e43fc6e437a1b8c1fb0ddba333092d107e20fc20fc207e0dd6946b87fc3f70ffc1f8a8a9a55a24d083f107e107f103f35ef2e2a6956a96e37c6f8dd8d18948350c870f0df87e654c506e3fc7ec7fc3f1510b0898486820dc41bea20de41ba4c4ac2c2265234107e20fc20fc207e1ccc4ac2c2265269b8df1b8000129c6ec68c4a41a86425c1bb83f25edc4c4ac2c22608b787fc3f70fde07e6989585845a4ce468c3761b986fb60fc54d2cc4ac2c22d26189a20dc41b8837081bc45506d0de86ea1be83f48aa1a107e20fc20fc207e1e959245246841f883f083f881fb5aa696564916934d07e080fd6f08800a10abc37481b928603f1bbb8a9a5959245114a6c0000aced0fc41fee37106f43700000a48c0fcc1bacf3312eee2a696564915474d07e080fd6f08800a4f0dd206fa5037581bbbbb8a9a595926145316b743f107e0000149c6e20de86e0000149d181fb0dde6eee2a69656498514c75ba1f883fc6e20de86fa303f306ef77771534b2b248a7a626e87e20ff71b8837a1b80000524607e60dceeee2a696564914f4c7786e437a178c0fd603441ba2f941685f437a1fac0d21be3746e1c14c1fb0ddcf0690df45c6e8dc000101404c1fb0dcf0da521fe3f47e8c280011b054530fdcf3127a34000093090ff1fa3f448001190611c0002460987ee89893d34000091090fd5c7e8fd18500022e0800012104c3f79893d000012c487f29c23e000149c7e8fd1200045418470000970987ef9d31264e887f8fd1fa240008cc2380004a4c3f798938624211c00024c220fdc3fa1f924d2bc711394c437a9e5276c1f8e7cc49c333a43f63f47e8c280011e1187ef26a3487ec7e8fd12000468461fbc9a9a020ff87f43f00004676c1fa964d4020fc0000293c3fa1f924d2bc711394c437a9e5276c1f8e649ee841ff0fe87f185000238b4c49be923443fc7e8fd12000464c3f7698937d24d3441ff0fe87e00008cac1fa92624df49690fc6171fa3f187e5ecca1a00008840c83f707ea0fc22ac0fd5994690fc00011f071fa3f2a61fb54d3b31268000027220fc0000950f0fe87fb60fc6f2eea69d9a96b75065a9a77d6664d000009c800009a2c7890009c85a9a77d6664000004e787ec7824002b3e0ff71bf0df87faa79f534efacd4e86679d2b845abbe1f23799874ae116bef87ce3f2d4d3cabeb3526e98f09000a4b6500008cc86699d2b845b2ef88c8ab534f2afacd4b487ec7e8fc61fd6660d1a30fd8f120013a1da561bed83f0ccc1a68549587f60fe60100272cd795cccc0c8000005240000298b1e120014961fac0fe60100273b46f2b999829d1ac3f581fcc02004e75e5d57333052d6f1fe9c0ff71bf0df87e0000272a5a379755cccc1cda3a688610610af74e2183e4af63a750c1f2c3f2ba68061061f735d5330ccc06222d287fa680fe86fa0ddec2800f935330ccc08b49a43fc7e8fc61fe8666d0d083f70fe87fb60fccc43331234376402004a5ba7a62199993441bf0de86eb03f478a0d107fc3fa1f8c5b07f0878a1a107fc3fa1f9d031d2ba5604441b07eed2c79a344b20fdc1fa83f000023c2b03f4a9963c24d241f800009cb83f507e740c74ae95811a1581fadcd4cb1e320f07ec7824002b3e0ff786fc37e1fea8f3b2ee6a658f390f81ffc0fdc1b9c1bb83fd3cecbb9a9965a3c11d3c1fb1e2400273e0ff786fc37e1fea9d4cb431e3269703f63c48004e6e07e0000272e0df5c1bb83f0000139771532d0c794a32740c74ace958159dd81fb1e09000acec0fc00004e776c1f8b8a996863ca7441ff0fe87eb07e5cc079a1a081ff83fd07f26180f091a907ee0fd41f8b03fb4f30c078c9a3c1fb1e1200149381fef0df86fc3fd53bba798603ca5b8dc86f4370c14c1fb0ddccd540d385c6e437a1b80007820260fd86edd1c4d490690fc87e20fc86e228837107f62b5ba389a921ac7f8ff87f8dd8d189481a864641e1bf0fd8d189481a8647858928e8e26ac8d10fc87f20fd9486e00008d0c837907e00008b8274d28e8e26b49a63fc7ee0fc00004e71bb1a31290350c8a82e0ddc1fb1a31290350c8c9dbd34a3a389af20df07e103f00008683a0fd5b07ef3b7a694747135e42e07f903f000084b40fcb03f3b7a694867471351100f01fa203f0000848256f4d28e8e2c06a23bac3f61fd83f634625206a191961bed83f14d28e8e2b46bc9b8ff1ff0ff1bb1a31290350c8cf0df87e6374714c35643587ec3fb07e61beb60fc4aba38a61ad2371fe3f707fb8dd8d189481a86465c1bb83f29c9574714c35e4d6841f883f081f800009c8837906e6e272553196b663fe1f8ad2a986048d107e20fc207e20dc206e91543687f43fd07ea1be83f3288ba358ff1ff0ff1bb86fc3fd91a3944524dd63fc7ee0ff1b9c1bb83f000013937147288ac8d6f83f481f8000424a07fab03f79cbb8a39445a7645c7e43fa1f987e5ccca0d00008382e0fe41fb40fe95607f61e0d9890d2a00008b0f0fc41fe83fb07e65a1e0d9991a000084e3f21fd0fc000094987f27a5a1e0d9a935a0c92d0f06dccd48d000012963462520350c9484a99687836e66e4d0c68c4a406a1929107e103f21be8837107fad577532d0f06dccc22d63f21fd0fcc3f90f06ccc0c868c3fdd61bed83f12f0f06ccc148d287ec68c4a406a192963462520350c94d0df41f80001291392f0f06ccc1c9bb0898000527487e903f21bb1a312901a864a441b883f0000252d16b392f0f06ccc0224a6c68c4a461a86526538458d18948f350ca4ca6c68c4a461a865271f9c0ff1bb1a312901a864a786fc3f0000252c3956b392f0f06ccc063ae1f883fd07f60fcbbb3683787e20ff41fd83f2d3c5037786e20dd607e9ddd0f0906a1000109e1f883fd07f60fcb9ddd0f090d42000212e0fe41fb40fc95607f261ddd0f191a42000212e0fe41fb40fdee8c0c74afcac0962b03fb4f30eee87949a0207e081f8837d21790bc41b883fd6a5dd3cc3bba1e158883c1fbc1ff0dd8d189480350ca4e2fc5fc37e1fb1a3129006a194962e55dd3cc3bba1e1598e9c1fc83f681f9607f661ddd180f291a0d1ca9987774603ce4d0000009cb1a312900d432732eaa661ddd180f0440103f240fc41be90bc85e20dc41feb5336eaa661ddd180f0ad47586fa40ac2f617d83f06a563c4803587ec3761bd83f6200333804bf00d61fb0dd86eb03f6200332805f01b60fd87ec37307eb82909c607ec2f2c0db07ec3f61b983f2138c0fcc1bb0bcf0690bc85ed718002360d8a42fc85105e20dcb0d21b90ddae1800242088ad89800232090dc41b883f8810023702a89690d1a43721bb5c30004b840000970b6260008b8243725906f20fe204008d40c554b4812690fc87e36430004a8487e907e9ca02004f1567179552d20c841f883f1b3180025220fc103f4c02004e653c0000a4ca742f2aa5a429a4647000888338c8e00119307e60fdb2180025260fc301fce5010027317955392d214b441f883f1b2180025220fc103f0e2aa5a4a4193441f883f1b2180025220fd103f4e3238004662f6aa5a4a429241fc83f241f800193c025a17b552d2521ce883f107e21fa41f99169c00224292d2b2048d0837106ed8980023890df641bc83f88100232f4d2d2b20c9a20fc41f820fc103f4c02004e471794d2d2b214a0fc41f820fd103f4c02004e69199c002331a3794d2d2b21cebd6a290cd3a60e67fbc23e09f05148669d2b733fde11f04a291ae61d0c23e09456d5650d7ad45219a74c1ccff78474172be0a290cd3a56e67fbc23a0945235cc3a18474100002260aab28d106e20dc000095090df5906f20fd29d5b4d041f883f107e081fa60100272c8b8a75624083f107f49c8001221107e881fa601002731a3714eacce920fe41fc83f2a7585624d0b808400527545235cc3a18464206fb03fd0c07e6d69d615991a881fa8a46d1874308cae010800acb5607f3f896b4eb0ad4e9987126117351ff8c9609f17350af8c9330e24ae2e6a3ff192099a15b469987126117351ff8c9609f17350af8c9330e24ae2e6a3ff1921aa9a158935607eb03f307e180feaf2b6868837106e437d906f20fe2f2b68d083f107e107e081fc804009497d32f2b126841f883f083f440fd20100252f7b4cbcacc819874c22eef0648cc3a571777832591721832754da17b4cbcad4e8837106ed7180023c3ca20dc207ea0601c1bcd4af90d107e20fcd89800234220fc207f11290a18c4a016f928180706f352b111a20fc41f8d8980023220fe207f11290a18c46017928180706f352b1134107ea8b03f106fa8c0fcc1bad64a0601c1bcd4ac44083f00000a48b03f5c0420029220dc00002888c0fcc1bd164a0601c1bcd4ac474107e2c0fc41be8c0fcc1bac943c0c038379a9598b40407eb8084005246c07fa9037581bc92818070352be5a103f081f841fc40fdc0c03837ac1a958886894103f581fc837d181f98375c958180706f58352b311a0000252081fac0fd70420025320dc0000948c0fcc1bcaaa8958180706f58352b7135d1634625209d43292b808400524000094e8203fd81fe8603f3797555512b0300e0deb06a57624a6c0000acee87458d189482750ca497312f2eaaaa2560601c1bd60d4af474081fac0fe41be8c0fcc1bc95878180706f58352b511ad760007c603182ec0fc4178603f381a20ddae600081c09c290bc905105e20dce0d107ed7180022a0a8ad8300040a0486e20dc41fc010020380ab61b20fdae300044c1000044c16c18002030243765906f20fe00801014074c28dd451065939ac13e3047f53c9d090fd20fd28c0801221000025c2fd55533049a000027228832c5cd609f2823fa9e4d8441f8207e9008012c6500004a5ef5553304800004e7451065939ac13e3047f53c9c90fc903f4a302004a4000094b685554cc33b213e30429e32410fc903f144196227ca08f0a7939d5331a68d89800224220fc103f6bf4c4168dd1b1300046441fa207e0000253a620b4196645484f8c11f53c8a21948a909f18236a79144656915213e3047d4f2288cac22a427c608fa9e451907f903f93e2412a08ea38f3c04a41aa427c608f53c82827312f04ceb48a1c224a1170008182583e30861096c4c00119307e180fe2800cdc07cc45e8d081fb60c001010486e4b20de41fc010021303a15434107e081fa204008e3afd310ba374107e881fa204008a200004a74c42e9ad10fc903f320d700084b9885d6e920fc000c930b05a1a114000464fb250b0448d688a000232b250b0449b29e00005277420fd103f320d700084abcaaa99892858056316840fe9486ea2c837907ef06a08001061107e081fc01002125b0b05a1a8200042441fa207e80200426c2c168d0000084b400192f30b05a68d00004240000272000c936b0b044868207fa0000272303f1916b0b04ce841fa207e6d0a0d1987125707351ff8c90490d04d04868cc3892b839a8ffc6484868268246b6661c495c1cd47fe32441f90dd87ed181fb0ddea1a09a093520fc56141a07c5850dd045851a6b50c0fc2c29b19300005274000094a207e58114313d8d47a9e4240000272b03f5ab058d464c00014900000a480001291203f2c08a189ec6a3d4f213a00001390c07eb36c1609d918e959158129944c74ae8ac0948b0228c33892b731a8fffc84a40df607e980fc2c1e69a103f6b9800206098a20dc207e558d741a360c001010441f840fe025214318080beab1ae86c5f018948ea18f5046c180021220fe207f01290a18cf81aac6ba34d425481f8c0fc2b1ae9bbba000004e65180c4a4750c7ca5180c4a43a8642572c158d4923260000a4800005262f80c4a4750c7cb5cc946031290eea1949735928c062521dd43292d7e0007ca40fc00004e5607eb79f60ac6aceee8d946031291d431f2946031290ea19095c6e563524d8ca0619c495a91ff31f328c0c33892b523fe63e4101fb5c63a57ab01f263a562b01f3b03f4c07e158f0d4937744a3030ce24ad48ff98f9d946031291d431f2946031290ea19097bb6563c3565ac7b462523a863e420fe207e96158d49068641a31291d431f25c8582585635a43435d8001f22d42c12c2b1ad234a2b0fc42f181fb0dcad595340d00007982c3f10bd45239ace860f304607ec376e8deaca8c83486e4375148e6b0e8611a1906e42fa5105e20dcaca8690fc87e4b20fd45245ac3a1846486e20dc41fc4080119569059d1a43f21f8000129481fa8a48b5874308c90dd45239ac1d0c25320de41fc4080119d5520b249a28a473583a184a4d6800325c6f2aa416590000025228a473580e861495148e6b00e861595148e6b01d0c292e6b10c192b3c8bcaa9059a7441f883f514916b0e8611921ba41bc83f88100233a5a416491a20fc41fec40fc41b840fcac9ae86800002327358860c96a925935246b0fc42f181fbc0d72886e307e5983400010a110dc9460fe43c1e8690fc87e437d081b90bf4417883732f0f0648d107e0000232dd181f8a197878364dd0d00064b850cbc3c1a9d2680861e0db890d0d20a4a1e0db991a21ba3b283443f0e90f06ec486868837181f89887837664690bc84e427105e20dd9815e803486f60ffb05181f98372d4a45302b6403487e43721790bc41b883f6c155969512914c0af901a20ff21641b8001bb808603f15a544a45302be40d7a0007dc090fc86f60fc000dd405214607e60dd1d1bd69512914c0acc41a20fc207e43f21bd8a42f217c837907e000395014746f5a544a45302b310d106ed8240012217a001b88090dc9485f60de94607e60dd85e528e8deb4a8948a6056a23441fbe4a001f10243f906ed9240012c6c1fc9000dbc04607e60dcb14528e8deb4a8948a6056e26883f7c94003de0487f20ddb24800248d83f92001b680ce450010081181f98378bda294746f5a544a45302b9141ab9d25d2800acc1aba4e5d2800ac88376c02400159d21be90bec1b8c0fd85e3a17b4528e8deb4a8948a605763a20fded5000f58121f90dec1f80007ac0ada500109181f9837728e8deb4aea8948a6056e234696d280084840fc000212303f14d28e8deb4aea8948a605722684a0000234360fcca3a37ad2a252298188d6e89100012c5ba8e524a120caf934000027200002726c090004e491000129d7b7947292509065662000004e5d11200056775207ef4000f0810000253ab03f6bd0bdbca3949284832b51d36090004a5a103f094928483732be469a5811ea690c252291ea210c252080fca7a524a120dccac44d65083f0837106e103f364241a6121a00008c9b0900046441f841b8837881fa4b494241a652359ec6000119107e20fc6cb53cb494241a6726b38cb00004e6500008c840fc207e232c0001398bd3cb494241a672d6600002731800046441f883f00000272da14f2d2509069823a60607e303f10d090698c86840fe41fc837d21790be41bc83f0001cf02cf141a291ea4860fa114c43a56d52ef07d08000426c1bd837478a1a250a621d2b8a97783d86c1fd83f2922a4860f616e3c51a00002526bcc74acaac0948a621d2b8a97783e6c1fd83f2922a4860f9d5479a6960fc41be90dda74ad580d9217d837d181fb0bc551e6ac1f88377a001b24376bcc74ac2ab029242fb06e303f6178c5aa3c2740a621d2b8a97783e6c1f9491524307ce973cd1a43f21bd83f00037e04607e60de2a281a20fd207e43771485e42f906f20fc00077831d1bd50906811400020a0d83fb06f60ddba37aa121a0b07f60fd95bdd1bd5091a352c1fd83f00002442f54e8dea8c9a37487e21b90de41f9af4aa746f546400000292e80a00052441f841b8837081f8e80a000525ed9954e8dea94eb6c43f643721bc83f360eaa55d1bd529346840fc607e303f11ce8dea8c8d05245502184a4901fec0ff607fa7a39d1bd5293441b886fb03f2178607ec2f2e8deb0a8c868837d21bec0fc85e303f306ec2f3251ee8deb0a9c8d083f0837106e103f3e3a37aa26320dd083f0837106f103f48684746f544ce434207e20ff441bb5000d9217d837d181f9837617a968674544c46e46840fc41fe8837d217d837181fb0bcd14b433a2a2623089a20fc41b882f105e103fd80d107e20dc41b840fcdf81aa2883f106e20de207e777506c08002060c1f4001030441f8837b07e0006c834a303f306eb0cefa1ad8c4001221095207e00008b0cc0fe607e1270cee48d6c510004e4db07f60dec1b9cf49c33bb26d83f6c48800292103f107e20df4417d837d981fb0bc67a4e19dd9583fd6c44400159081f883f106fa20bec1bcc0fcc1bb0bc67a4e19dd9d040fc41f88375b4500119105f60df4c1bb0bd49c33ba9b236063a5655810983cc74aeab0212080fc000da14c07e219dcf090dd081f883f106ed3a56ac06c882fb06fb303f61788e86773c646c5000d9081f883f106ed898e95c558129105f60de607ec2f1411d0cee7949ad60fec1bd8378eed1a0d36081f840fc1e8277682434d960fec1f99e5e09dda191a42fb06e303f6179463dd00d217d837306ec2f2b2aa8c7ac80d21b90dc41b8837107e22a9b3b22caaa31ef20690fc87e20fc20fc1e7567645955463d1106960fec1febb03f30eeacec8b2aa8c7a621ad21b90de41b8000228c837907e0001ec2a4a1dd59d91655518f5446a480004a441f883f081f8207e0fd2c943bab3b22caaa31eb89a20fc41fc40fd103f48775676459554c463d510d6c41f8837581fe8c0fcc1bb94bc3bab3b22caaa6231eb88d6c41fe8837581f8000129181f983754d2f0eeacec8b2aa988c7b2268837106e1037081fb676459553da40d107e20fc207e103f2575676459553de41a20fc41fc40fe207eb0eeacec8b2aa7a221a583fb07fb03f32f0eeacec8b2aa7a6234d883f106f60ff6607e60ddca8e5e1dd59d916554f544

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x18504222400000000200001000010004000400010401000200201850422280000000020001000001000400040001042100020020185042221000010000200020001000040004000104010022002018504222000010000200010000080002000200010401000208201850422208000000000000000008000200020001040100020820185042220000000000000000000800100002000104010022082018504222000000000000004000020001008004000021000200205850422200001000040000000001000080800400002100020820585042220000000002000100000400008080044000210002082058504222000000000000000000080010008006100021000208205850422200001000000000040010000080800200040100030020585042220020002000000000000000000080020004410003002058504222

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

private def groupPresenceData : ℕ := 0x29c3c6cd0b66404b2145f00cd8fdfd87e20adce3df7ee00f38def26f83ebfbee7cbfc7f1d200efbfbc1f5c1fc8361

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0xcec5b6a9988871604c35260f00

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (8*i)) &&& 255

private def guardPresenceData : ℕ := 0x8000001880020422002000010000808a004000012000100010800005321010000000008192004000a0040001000068000001002000208000040000240000010000400000420400002000112140040200000021900800880082030000100100800006000600002080098000004090400441000100000900004804024003130800240000008000040080210900804800220040008008085002000000020000100900804a041ad0021201001008004002890000080001400a100010000000010400082841021008004000030008820400d00006010704085820404000010000040000800001000000810004080020000102000810010104080800400002010004100000800006000020000100e4000460803100098800002000000400002010860008004001022100000040084200f2001a008040040100041240611001000008448040200000001008008840040200200008008040e4004000040020200202805014023000010000080048010020000100007102038c1039000002000c84483b810321120cc001c0c4804000000100800800101002a080880a0448504101002000101020088008840060014100400808019a0000001022a000300001a0403a210048001240001200000c04006020830102000000200004000150800a200050001021002401006008400040080010400048000040000282011400022000111001880008410018000111002880008000010000440000001010808080040

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x3edf4f97bfddecf4fa3cde4f1f77b9dbebf53a7d2e7f3b99cbe57238fc6e270f83bdddeeb6db4d86bf5babd4e9f49a3d0677399acbe571f8dc662f1385c1e02ff7bbd5e6f175b8daecf65b2582bf5dad566b156a953e9d4ca4516853d9c4de6d359a4ce632f974b2552892c9245208fc76391b8bc4e210c85c2a130582409fefe7dbd9e4f0773a5cce570b81bedd6d361aed56833d9aca6330d84c15f2f578b758ab558a64fa652a8e46a31148842200f6783b9d0e46f359a4ce6230974b6572893c984a23910803f1f0f472361a0c45c2b148a04c24118803a1b0c0542410068281208030140400

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (9*i)) &&& 511

private def guardWordData : ℕ := 0x1b37a173fd8fcf76273de77af2717ab00538d144e2f51ce3d3cdcd67acb9bf36e6bcd399fd69a23dfd17a1415aaae8dd0f3fa9f98bf6b9b733cf4c8f3b317503f0f39e6cf9e9d3e12fae1f9afabcbb96f2be55ca25a4b2f31a3ede5ba9612bfcb68de4fe5fcb68cf2b2ace5e8be4da27ca06ffa9e4bc7e86f1de32d65abf11e2fc5789cffc8f9167d35402c05f21e43c838fc9c2ad9ecd418501069cd35a9b519e2d33da7a99d1e93d27a3e17c2187fa7f4b8ee72cdd2664c671ce19b41de6f31be0f3666bf05e07e8f7fefcf1de2bc4786eefe777d91f23b8d7cd91b978bc77ccba5d32df1975eebb8bf18ef7222c658bb14eaf8b3a6e2bc532c808011c4ec2e5801e03c02961738e55ca710e1df3386c82caae3f2965390257728c7ee15de7257068f15ef82fcb8e391f23574eeddd7e5703eeb90e37e428dcdf9beb7bc80de1bd3786ecdcc0493626c02f1f7c9ee559fb7d67accdc77ff006d91963212c8c718a30c602564ab7fb69c65db318e37c6d8d7b5e326c957db16fd6c0d7daf6fcab6d36ac766213d95a5b4a68ff191e90289f13aab00668cd15a1b4067f542a78f988d12fb1449c50ce99c62667152ea56fa88710a204418803b4768d300b89402f614f695159ef9deff161f549f8951a1e836c400a47361fc3d0ed42a6e4d0cad346f6debbd379f5e1b7bcbe1c38f850dd93323de0c7b776eda79f06a0fc0a7ec3e9f53d1923206380618d4f186b0a60defd81a46dd94e7adafea718417daef5f54d979d355e3d67ac757869d5b754325cfef3ddd2ea5b7fc48e02c022561875286180217adc5b7d46925235b2b5969ad25a34668bd150fe0bc0100259eb3165ac3593ee7dc7b7dc7d3a1074d586b09607b4839ecefc41bbf3b8a85ab1e96ab6842aa5514154f6dff64a654afb1f617bef6749083d1fa34fc50ea127dcfa9f29c9386d84df3d76aed481096369ed1497b4202ece

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (11*i)) &&& 2047

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 2047) ||| (unpackChildren k (bits >>> 11) <<< 20)

private def growthGroup0Data : ℕ := 0x41b1277a8d16c1d49166b

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (5*i)) &&& 31

private def growthGroup1Data : ℕ := 0xf9dd3021268043451ecda8d472004b6a331c8013da9a072020aa010a28062e80220b0091180c33c0441e02cb3010e500272800b56005eb9c0a280a1a97835402cd37dce9a801c90d8d5ad1ca0214721b62804b66018aa430da00a74c04b14029c3002e9808a4c062e6015d300c6980c74c00bda005c300c3900b21805167aadca410f580682c6148c005d2002da00484805b6600c9200ce90081c8008e20fe4a014a280a1b4fd3a6005a600d090057493442402dd2014e500372804b280146500aa280b65000a86029433d6d1872628024a600e8600d431e71c804d2000dd1004e80076c401ae6025504a6d88046c9343a4011d14d1098042c8021667668500236808a14ea3d67556f006d58036bc01b6800c94018a28056c807a8a03db301f3680854a5535403dc5484d92f054c084de0426c020f5008648058e6021f201ed900f934079466c5b2378d901062a4fb6803d43018a1f8d6d0010e803dea018c501063cd936803e54020d500f1b00839802d8f01e3780f8cc06466eb5aa01f49a6a2a8029686946f01e5a0022a8060da031b401ea60058d0032da021ea338d900284c05b649b9b379ec53cf7a805aa402d513283900f8a807aa4644720191500c548c7366e906c0133898b6cd488decde4a00a3900f63c063d80119401f478092500239e011d0018f8bb55c9de4a603d6500cf90066b004b6400dd3010b2c8c248bb1a00324e00c6800c5b80412602c94510c680b1b4b72a60114c008398082ccb52a6e694c4cd298026c8b30da009930043924264d213669ee4f0103a26e9c52a49e0086d011060081b007a9a02d6e00c568066b8059a8014aa2a8fa00b82ca93e802d70610f50012b401a9a028aa018570067cd1eb9a009ae28ea780355000d0c01e8600269005550062a602d865e0f50067a80215c00dea003078012c005be6de60b698f91372a8053d44d5ea0151280223c03be601152008a992534401ae200d6e5cc68809338032e80196e007088015c001c1c0118b005298055cc91122004aa010e691f64805954475f3002a280b5d18441402c8b5226980b5cc7a1a8021915263923c54daebe60316500c370085d17849402e720043529334c6119c00c915e50534c7280241402c7200cb99035cc05bdc404d4002e280c1a802ba83f4d400af28025b80119c00a0b678f9801594019a6015f3019178017cc00d268edab002f900c6ac058d402d4500245ab36b944ade950d2018f923b7ac00ce4018ce00b2880422c024d6012710025783163c6f1a40115100928a7b9bd2a31ec80d3006b800322d902de3556f0092583c5bc00956c4e720103724f8b989c5c011c5007150028b80315c914ae18a370c353861b5c3162e008d500565002be800c6a6112980453401ada01ccf00d0700464d7e4dc0106a5e4e9a4f74d783a4bc07300ca900254c03c6002c9200ce502934c149a828a4f158b78086285519a02d901173a08ba4c45b6022e0d146680a25bc05b1a0198a5bf2780d3417345cb962e5bf37802744061a001cea0187526e744039a4014d300a598075bc01166020d05bc59802634028e295dd1484b9809750048dc011900109980c1bc03a660312d55ee90083940431a205d355f068035c8011e69b9330185480579d6395e955f358c5680553402ae801994010568056a402ca8012720103680c5c8020e400c7001c728034c0351ca01da9010c780c5c001bda039e5018d380d8d0028e89093300eea256740028da0318f002658015bc063d600a7400b4980c3bc0635e031e500e370023b4041a60109200a4a2427cc0615ea5e6f009378022c948ae601094008498021cc06a9a00871010968094c402924024cd004698086d002b66020d1010588029ac048e2010f401a6880934804aa6010d2012548028c804aa2011b3010a68034cc01264010d048509807334151a20106d010668271c00319a0157104868809594028e0955b3040698082b921124008d20372981b9c80311c011d248539002a480b2dc009b3004e924274c012e48f4d3

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (21*i)) &&& 2097151

private def growthGroup2Data : ℕ := 0xe825470d802dd94d7fedd92d46510b8a0b6a44921ef2440a40f3d5257eb197512f657e45d48d3fb3b8923c0500c63d253a3295ce39f239a3394a0063949238ec947238cf380337ea75aa018a044a352d936a0f4db4aa344a3433b46db44d3413b3f1090db431b4114da3016332b132713251321192d29292925278d29232b2513011fa03b21177ef77f077d12fd1b23100ccb1f177322fd2b212012c2f85012576722f32b1b218920c729132e2f001ea0083754cb12d741274ed49122ded2d92004c73cc2d0c90b22cf273ad2c922c72e22f734a010cb09272c301e300ec71cee210522c4aec4aed0103ca4fe18f4a2d4a2c008c002628e52965294d292529138ec528af03cfaeca28521dcfae6a6f86c82fae0aada600eb272a01866eb1ad7103456e5127116e0eacb125ee6db125d125ae252e6cd16d0eac910bb124f18b5223328b6b6c2aabd222aaab92226a225322138aee8acd1ceaf8eb094a21a5218a6a6b8aab8a8aab5269eb69ce214ec54d002a68e5692eaaee00c547ab6870aab11feaaa511a6aaa2a1f2a88ca67a5ec6f1f131eee672a4a2a66ea012a66af1def00aa4f6b1d8d566d65ed1d6e1a731c328753a8b2018b4aef500f566e64aea88e47e5644e642ea86f00ab638f63afa8501a900790632a1a4e62ea62d21a321a0a19ea0105a80e19ae198a0a2a186e618e61721852612a182e0165a76a600e86b186d1604e603217f25ff1a7515faa17aa174e48ae16d25e6a5eea5ed2169248aa030e5caa00ca5de8008a5dd2163200471427dd2f5d2ea631ea93ea6f012e00ee5bef138eeab300a55bed00efbfd300eda48fa46f1193a451110d10ada41110d010b0a3d2a392a35201c5a29159b0bfb157ae594ea270a2320f890189010747ad55eda1d25827004957e783ef0e87f6ce0e71575057310e514d100c6f0cf00dcf00c9018e0ca555b10187018d0c3355920b120af35525a0f1a0d054d208f24a8d0a920a72008754070a4d5287a08f0a124a8f522d524fa02f00af06cf0185096f092d0045be4f004f51ed05514dad08cdbdd3bd73bd33012b00addb6a07324851db4a0046503106d100b24fd181d24f894f6d012f4f3181b24ee94a6d00894e8d4e7206b24e2a9f12daea064a0051012d004d004a010a4d1100914ccd008d014505b200900593056b4beb4bd105314b9205124b504b3204f29e3000b100b000b3008f013000e500500432004e03ee498b03cd9db2bc6b02f202d202ab486e008e00850292005200ae00cb008b024e00cd0025004b

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (16*i)) &&& 65535

private def growthGroup3Data : ℕ := 0x4809022001b00e01811000d0088dc020088a68010010044402a2f008021400404240000302204402020180a00a030004b5ca25010102400405804800302004006000522244202004490fa1f022000a8710e0110005bb376004020500500a40020380480918000060080101100059ae848008406801002300000dc523b020101735109010080d00c018600001802004040203401002002101afe149808081323a008040205205d50002041400801300001c811020110005012024600006a44488020204c02004022001a3bc0200802137e37180402051fc3f6020102ae3dc9050002571e6202800124d69ac0002852420044100048f01e0022000a0280580081054d6c2000028501001601800534e69b022000a7b0f601100050067980004891653d2500001402004022000a0080101100124a294c820008a680082100045212680880024909418280013966770004107002002a000016589db001041c01000b00000500600c00408a0053a8840002c01803024001a02c0200880030049a80600051933980480038040086000006c21f3812000a7cec200900052423540020449279b6088001c93cda844000e36cf942100071b57c614000380580201100060113500c000a3626f00900091ba3720480034db5ad08400266d6d685000137bb6a80202053d54aa020204c04008008041e0100200081114d09a000408880500a048004805988010021a03cc4000090d01661c04008680c30e000243402805400021400e4800a000a00600c180008a6e004400204537002202002200801001081100c0181800028030060c0004929a510a0002698d318060010720eb4004086b970040020449cd26c1000226e80b2002010d4dc58810010980801000420500480c050001a02004024000c2b856c0040888ef1de084001a3ee4e020022655c0580201124d49a800028557f4aa040102abf2550200814e252a810081370ce140804098771860840014a3946042001ebc984140000a28603000840914301808020480600c042000ae00a0810081201602804400280c01808400506993c042002801400a00081000a01d00040580b016220004c0580b201000a0680d021000500a00500800800a014108002d72b6f002102290520821000e0120240084072574ae084004404809040101c01803080041300c0188002091266d608020440091f020042402c05a00081300247500040980b522240004c0591a002102634e2c011000500202009000880421c00420340210e002101ccd1a9000050a01002006000290b00c04008440580b002102801400a00080e5e4cd0000285241002240003920801220001c019900200813002d0808020544aa9c040204d9da41008021d89c7a808020b0120246000058f3002420003c7932e03000269a0020880011012c80020409b2a012200082d95004080041690120010040b640ca8080205b2a640010204d2132d2001024008709000811010021800005a6e658080104c020045000022010020010811500a000084092681b800420480380c050001a03006018000dc13820408002a515da004084d712e8000142601c04024000500600c008087802106204003c04809400021d49c47040010e5b0abc010406ad555e008204042056002802202041802401110815800a00900810600900480600c0202012acc02030000e008008100207804004020103402002040081aabd44000810d010020140007a804aa200084c04008008800ea595a806000fa1aacc08800800600e001401401004010802142830020010e560abc020807aa45460002849210022020024a6001004040f0080102002068040080101044040080820026024048050013008010010808a4250c002104c0600c001201a01c03800900d4cc9b400840900801011000500100200900229892888008139e13bc008408a424a000028480ccee00a001d3b2758010812

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (49*i)) &&& 562949953421311

private def growthGroup4Data : ℕ := 0x11c905440000a8e4a622000059ceff8800085005010880003c02808440001601401208000a07c00904000521a7dc80200150cbee41000148552aa00080d426955008006a114aa800203508255400101a4152aa10000d298955008006fa0e64820002a66bf741000141bee730000053fe0110004074cb7e8420002b983f3210001531ee520800113489550040029f9510c000028fc1f7410001401522a08001100afb90400054c27de820002b4fcc041000252f5f6a08001100a009040008696b80c00001402b8a4100020799daa0800103c60090004080154848200044e9dbb402001e01404a04000b3a76e5080005805012810003c02ae14000422741f6202000e3a0fa90800071ce4aa810003a56a4f480001a015f4a04000a382a010200074a248a880003402be240800146f801240000e37a0092000071b40168400030d9b904080015e2391904001100af75020005787cf68020013c367a401000926804200010a044f6c8200079a300480010282400842000159d807a10000dcea03101000699d5008100044cd90d4080022669e8104000a31ee9081000798c52244000324a80b404002524c05a10001200ae2d0100078054a8840003002adf420000a0156fa200005308bc9040002805012840001402809440000a60404a080005cca00900800897f748404001402bb7402000b9800120100112f4a4d0400090054da80400140297140100065c004220000ce24e8c40008565a2ca8000435d4ba810100185a536100800c004e908100068052bca0000332b802420002592ec121000132a052d00800364bb00840004c3a94b440000c539c5200800529cddd00400294d00480010363cb8820002251ddc2210000ac92e08840002944610800204a3a308200101d1cd84100080e8e400900008513f0088200017bb70442000275c922110000a00a0050800088e7016c000046b7a44220001401403a10001127602d08000963fad8a00003e3513a60000251a5ba210000a268a594000030f4526400204899a93200102401590201001000a959100005930572800203894367400101c4912aa01001124602d00800780547680400448ba914200024461b190100128b35750800091160048040017b51144001024d45a8081000d8a640d008009451482800102882240202001a0094b101000d1da005040002f645e0404004480001400020a3f94b210000a898d048800088d3002800102a25b3e220001511c7d20001051ec9550800028f147e84000447826b401000b1159b100020bdf6ccc408002e221d48400044028e86000025d7c06300000bc4239d080008805654804004778b24102001e3658da01000f1aca59008007616624400042b0a804400081d84c65200010a188c390400050cb194900002b08b07200021d84802204000a17ca59008006d375ea24000145e2452100015d6922908000add6b9480100560da664200040592f24010010009781000808004acc8100080a000890000380280c4040020014062020012bff4a8800409091a5040020484b291420000b0c570a010013a52b80880002805004800204374293202001e23d2ba00010e00a0090004090055b4c00004801266200102000931900080d113484800802c2c5ae401004443d1f200200b0ad6a1004011855475002009005004804004402d1b400200b0a441200401200ab41008008c28a3080100440280240200240168b200100584e20900200888050080100443f2ce202001d4495d120000eea001104000842659080010483d266200081208933100040783caf9000209005568800401402ab2400802106928920000e04695900008700555cc00004afba54220000b7d801210001154ea94400802ee153e24000177029d200201e0140ca10000700a01180000784c00880010360a28e300000d04d369800006bda011020009dea008900004f6e26628000149fd3e844000a4f49e02200056d94ea21000281a009410001b7a0022040011bce011200006c0a4dc50000281826540080240091f90800104ba96c400087de5488800204002a57402000a0992ba01000500a065020007015492804001402a42402000a04d212010005

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (49*i)) &&& 562949953421311

private def growthGroup5Data : ℕ := 0x1602c058220105475782ef891000d00c02404891000d00800403090081100803003081081146c0111a0150011461b1a73031000544c8c762844020600200400a04010a017afb5e8310005d808b7d680c010a020040041a0000fd808b7d600c010a020014028040a14020040041a0000b0bb39461a04010a4593943ba04010a0813902002600140108a4fa008050a00c02805804810544e89a7080c02064dd76eed008050a1de3bc0581101121ee02c7b8190012017ad00580281050108750eac0000642f36d0b8190014d63e9bd2a11000542c85a6d0c0080d0120110a0e000034d00100208801110089a002180011101602805819001341882c05900810541202904b80000599fe8266808050a28a01002920081240c01002928001240480900811010d99880100111000576a025da815001200402402980080e1fe0140180c02132c2584ff0118005e5ec2184031001298771ae2808050a9827d4fa008050a97e0400581600143e47c4f8006040f3dc7bcf680980113de7b8f681880110127a801a0808103d1a634b91100050120280320900100120040521800100020240601900103ca7925c88880030020240301088100180240300188103c40180321100063bc5ec0208c0011b7b2d8ef88c0011d1c758eb851000e00a01402815001400a02006220080bb6efaedb0160012953a2a5401600125e4bc1f4004050a00a70402004811294da1e528160012390a0140052000eb5fa16d7016001279ef85e7816000a37d280de81600122e45c802012021493fe34040010a1401e03c07b008003018030063008003cfc620c3852000d01602c05b80000a01e01007848021401e02c07901010a01e02004010050a01002004002050a012024048810811b4ef66d2010050a7aaf612a80c081301e03c07820030c01803006304000c158f4ccf01600115e0cdd9b944000a016cdcc5010811101602c04812801101602c02012801201602c058108111016cdcc5002811101602c058028111016f2ace0028112016f26cd810811200a5d05a820881200a5d05a810881200801002001881200801004834000e4dc00802101011191601002088010a4aa9092104404134aa9b93708404130085f4ba02009140085f4ba01009142f400c0120c0013b1ced92110c00120085a12b80109110120240200c02124aa9b9370820413762ec1400010a120080132c300040a4a602404841081000e01c03841081000e01c038010a102c25864180109140120300282a000d00a0140280109142bc00801024800c00400804004840cca193fbd02101132b2018ad009040d00c564ac028040d2ac020ab0230012016030058310014010020a7821010f01002c030080c0d8f652e3d0230013004009c1821040eaf35e63a82108128e001003018040a28050061021080eaeb5d40f021040e01602c050c080050060306990204140060309e1020414274912b89008412add1ac9d918001200239c02118001201802405810050a4855a940050041301519c05062000b00a01402820811400a014028018114016484010830011610cd19a020050a0058cc0104202128bd17405a0108132411708f210081300a01477a30000b00a0148e02180056ca46eb001108138b402c8b811081301002038805080e00c01888809080d0180300299000144aad708784202136aed59358100a1300602c03010050a20e00483001880e00200400830040b1e800401218001309e13c06310000ea9b53134098001100a00801300020b47a01803009080d00a0100220108130080300290108120080080610108121c4010718c1000f01001a1e00d000f0e038872920041400400801080811100400801040811200400801008810d00400801004810e008010020210814008030020210814482bc988844010e00401001004050e01801067001050d48290588844010e00c0140300d000500803060005010500800801004050a16e2dd3580602135e0bc1780010a1200e01c598088808a6802c058080a1200a02c02812081300402c01012081400e02c03812080d1522a003302000a14e29803026000a01002c04012081013f4c04e802181013d4bc4e802181213201404810110e0040140290011115beadd4b020050fa58956958018813126248160a4000f55eadd4b004050f0130b804a40010e0040080728010130f61ed3b00188125441e43c80188124d0af12b822011100a00c3300c10100ce178028014110008aad2a8010a130aa01803830010e0080092a00c040f01803006104040f0180300610900124a602404842011000801136840050d0080113680405115180127f084081301001022804881101c1140280409115160127e8c0081301201022040880d01c11002840090d0840f4048400c0d0100200408900130120300490808129e89091e100c01200200c1280901120080100d184000e008012f1180020e00e01c03842011048290520005040e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (60*i)) &&& 1152921504606846975

private def growthGroup6Data : ℕ := 0xd99013a0108010ad969167524080039d300a001110005e7d77aef1110005f5d3a364208010ad86ff79e2210005d84a62eea04010ad82ff39d2300005d7ec82ee204010ad6efedfda1100119befe5fc911000d9b2a0189a4800039b175eeaa110005d6135aeb21100059ab756ea2110005f4974ee9211000599c010013800006d4d73f52a08010a9949b136211000500ac21842110011d2b2e25c2110005f336fb962880003d24785c53400005d232de5ba110005d21ca79491100053ba9b934184001196a99d339110012f2d6e14c250000ed1329ce4a05000e004f3de7912000e36e6d8daa120011358eb5f01140003356f81ef906000300a02c05a120012e3cf79ee100050aceef5deb112000acf208a4da00050a93167ace912000d30d66acca12000dcce60cc12300005cbe911c59018011914e5d3510600102e6eb133100810c90eeb178100810c743621cf884800c2dae9536184000c2d761ec3102010d00a00944284000c90ce91d1104010c732e61cd8860011e1ee4d4d880810f900e2d33100810f908e49c89008111ca8580afa28000ce16e31c68808110900e2d331008110c9bc278422100132aa550a8a1100102a65456fa30000bc991f23e2210006ef15f1c3910010ac8b5e97d910010aeeedfdbfa21000600a4f44a2210005e02ca194121000500a0080122100128cc94db7101080e8bea25b5120080ec729571c250000bed2a5bb3a10010af90d61aa081010f8888ed1d910040b87e8ed1d910040bdf0cc5980810811c48abd991010811c46cb8722900011c3aca53d9500012c38ca12a1900011c36b1136114000ec34c9d27918000d00aa014020108111b49111f910040bdde9518f901080eeba0306ba010810f82c358d0888011f80c298c0888011f7cbe57c0908005c1c01003a20200ef7abad75092000a11494531920040700a2416ea24000584aabd229040409848abd2a1040409846b15331100407844b113311004070ee03006228000d0c8a8802284000582ea8950908040f0a340e0b2041005dbca6d4d0940005beaa454e110040de9002004a4400130740e208300080d81ea1521104081206e9a541180080d8189d933140800de8b3de7b244000adac99d349440012e8802004a440012bcc911321001810f5e982790890005da493523089000580e93d27108040be8692a032090005d9e91d229090005bc490402208040bbc28fd1f1090005

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (60*i)) &&& 1152921504606846975

private def growthGroup7Data : ℕ := 0xde0103782902a02220040080845c684003c040080108acd80005ebbf55aefd481901122440091500b2080a15ae87ba223e8030142b5c739d71f5c0c80896b59bc87a6e80a050a012010044d31c10006024020089a4382000d0720e33e83c6880098043bc83404988011101601b5680b03600273435609300442014280280500a014c6000a1f64060080110c0212d47a8f514c9022122372f50cc6b90420142b4f1f23e27c00b0205810016040059e0000fd352f25dcba191000601003e94d265440014029da3ac76020448700500601401a05020f00a7482d85b02106296d6da5b395841204488379320c1bc0b020700b016010058128112f23a0fc8684034102266ce29c33880580448e19bc3367080b00895b2b636c2508848113d046ecdc04000a142802c0580b016058100f9249e0052748b000880b500a00058030912361a04d79880c0121a6b7401ae30e180243405a8050002c08848905f00a0173e034800c00a03005805031021a664cc280ce604a0448cb98832c61c1d00069893120124b812811201602de471c0250225662cbd962c00c6004b356692659a01c800281001604005bc00010b2b652c9809063002598b30863ca80e40014ba9762ee5d408c08280500a020b90100b14c971ff25808062042560f83d812960c4084ebea3dafa53014820680b01602c05ac0800527c4fb221371a008149a1340044d06081044048048db1b07080028044d0010021820411c78017b8f70043020a4c898c6800a644001a340711a20140e800363bc75dbbb6821810500a0140280504304280140280500a0840c52b1d62dfd58418808980500b8d0028430212004014018086200215da31862fc5c07400140280500a014c8040a2420040080112101128a514b1580b302102802eac9088a0006303aaa33468954c0a02850fc0040087d805090e0b416714c48612001ea4401006004488103c008e90043a490840a0040180300614081128723806f8dd042182834c698d81a601c103d82b044ae95c1901088bb0082e45c088050a5e801002004109021c2c0510aec186440014578a215d82d488002e0a15a2ac510950005c0e294520a2162000a2201709713600264430209a00a024280887098f7423847140110e11622c4a00c60a000b0b69308da4a40428483e8080ea1d40a220387801001404050810da1402006060068021c1d80300c00c8e000343686c0d61a40ca00841983018a849004a1209b7cc065f40210a1aa2804009dba310204c2180808410840c40a002010012090c108130040240241110a10260c419c0b81611420500480801002464020681d03979002988040b

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (71*i)) &&& 2361183241434822606847

private def growthGroup8Data : ℕ := 0x6b67f488dfd2190011f47abf576ae622000ba66e15c1b7ea22000f443e6e4af908d0008e7279cf36cf101090dcdcf31e5d9d202121be0247f1bccca20042be7bc1780ef45c0006e6477e909e11018812cc6ee9373b82031023971da3b24dc40424472b1602bea21160006648af15ddc0921080eee9dceb3d66642001f8f6b4d68e04484204b16b5b6b4d6486400862c4889adaa920050a89a901a4240228081601597002a90c042047b054803351d488008e19008a00023900011c3003140004720002385d35b15628500142b0a26b5e4c40a0028575c486c0921904810ec1ebc1782f02100a150cd71d325d84086043032e44a8b8cc900056055c8b7d71932000ac069b92ba57600221d7f373d10dcc4e0001efdee5dc943c960004f4f01002210a280409f6aae15dab818402217e9342ba4d05080442fc2b683b43100a08774ca1894834224100ee950568104e528000b7c533290a004101826f826851b3fca00304c094c291679909010f

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (71*i)) &&& 2361183241434822606847

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 2008 ≤ i then 7 else
    if i < 1259 then
      if i < 571 then
        if i < 18 then
          (growthGroup0 (i-1)) * 8 + 2
        else
          (growthGroup1 (i-18)) * 8 + 3
      else
        if i < 1029 then
          (growthGroup2 (i-571)) * 8 + 4
        else
          ((let z := growthGroup3 (i-1029); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 1742 then
        if i < 1505 then
          ((let z := growthGroup4 (i-1259); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup5 (i-1505); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 1859 then
          ((let z := growthGroup6 (i-1742); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 1967 then
            ((let z := growthGroup7 (i-1859); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup8 (i-1967); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def matrixProgram : ℕ → ℕ → ℕ :=
  W402Shell.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := shellGrowthGuard matrixProgram growthWord 8 21 i j k E || localOK 7 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (shellGrowthGuard matrixProgram growthWord 8 21) db mask 7 21 i (rowActions i) = true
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
private theorem page3 : Segment 384 2 :=
  by decide +kernel

private theorem allRows (i : Fin 386) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (shellGrowthGuard matrixProgram growthWord 8 21) db mask witness encoded 7 21 i
  apply enhancedPairedRow_sound (shellGrowthGuard matrixProgram growthWord 8 21) db mask witness 7 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 page1) (append page2 page3)) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 7) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  shell_search_conclude (total := 386) (root := 385) G (connected a b) (by decide)
    distance cap floor ordinary atA atB near matrixProgram growthWord 8 db witness [0,1,2,3,4,5,6,7]
    (by decide) (by decide +kernel) allRows

end Erdos64ShellCycles.ShellDistance7

namespace Erdos64ShellCycles.ShellDistance8

open SimpleGraph

private def blockLengthData : ℕ := 0x5e4d51696774889a94817f928b84ab497b2648a50c4e0593151e7347dfd0cbb986a14de9160a14d88b6fb9e12d53c9d9bc5294131e4aef4b1e0fa8543b5d62ad6b35d14839771a494ae4625cdcc215a29926422212a2aa969c6d85093e1d126a2683b1f8f87e32e5ac796054d0ca869bb1189b5daf528a357ab1b2e495ca1d2c8554b18e0af4c2f1207452cdce27d90000ad4ee4a8b48bb178b852b8c2986a71c180000947b8cf7ae7fba8c91c3bf787c4db99f8542046a91671d8a4a588b252cd25425ce8bc93e1295a6660274a2b548bc5187257cc9bc4e955bf550b8582c8ead06bae57e7b53b162ac0982b9a40c44c309ee8b58b7e6ada5f1a880a094119974935316598854cca49a9c6235150d6937a999d076837cfc8b542ed7ecc373b60ef9900006497b27cc6567a989fbcf6c4aec474868

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (148*i)) &&& 356811923176489970264571492362373784095686655

private def blockStartData : ℕ := 0xb280ac6da0f496768b93824c750369155f0c55654bb441db38122c58200915c309d80000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (16*i)) &&& 65535

private def blockData : ℕ := 0xd43e42721790dc88f170c00350fd1e6f2f93c7c3001b8dc88f8df88fc472c00dc7e89d88ec3fc6f8bf13a1f006b11d340561f90fec23f11cb00d311c88ec476a001a9600f11cd380d511d17a2744e42f21b90fc88f0c0ab5c0d2a05708f8bf1380007c100e27e17f0df88e183717a2f184761fa275414608e60fd86ec2f5c3717a2f985308ec3f44e304761bb0bcf1a42f2179423a2fd1685f437a1fd11cf352100024f0282000406804256a001a7e00ae107ec8884002b3c3fa1f80000531d18238fa437dc6e8ddac47d1823983f61bb9f2ed1209d21bee3746e8c8e8530c2b01596238608e60fd86ee7cbb4944867486eae3746e4b2100024702c47a51823983f61bb22d153443700000a4e3746e000014c64200048a059121000a4b11c000028c23047307ec37a45a2a6e90df1ba37d311c94608e60fd86f16954a84841b80000531e1bd0df6c23d8371d0b4aa5467441fb87f43f2c1fa5a53aa1210dd91108005671ba3790800129d62380000524c1fb0ddf32d29d519d106ec890800511e1bd0df55b08eb03fb06ef6940a84841fef0fe87ea020005252a0c001295823d83f64685a502a33a437dc6e8dc6239847307ec375694b40a8cb64200049410115a800692802a80a6e90dc86ea886fa8837107e211e95cd7081a7c0625a462832938df1b80000525cf84c625a67283292c6ef80c4b48c506518786fc3fe23be0312d2314194468f7081ba106e20dc21bec837907f211dae21d0096ee37c6eab1bbe0312d23141949e1bf0ff88e735c3a2012a4e37c6e000014974e1000292c6ef80c4b48c50652786fc3fe23a8d70e8804eb86fc3731bb837707ee11cb710ee880cb5437a1b9437d06fa11cae1b1009690dc86e482390df441b883f108fb055440d371be371c11f1bbe0312d26283273c37e1ff11cfae8a88049a42f45f43745ea2d0be86f43fa239b1a8d107ee1fd0fe9430471a2a16324d107ee1fd0fc000026c2b0474b1a2a16365447a23ea37551bd0fd1bd0de87f44793c8800970eab5cbb1a2a163a7423e84746fa8dd41fa372837507ea11e4f22002543ab9763514542c7c8847108e43721b883f21b841b883f108f20200252f9120002b2f8cbb1a2a18763e7423e847da1bd0df41fd0df41be83f93c880094a65d8d150b631f3a20ddc37a1bac23d8371a2a1635464d21bb1ba37311d86e7654542c6a94a74399cdc3060567486f8dd1b8c470c23983f61bc4b32ca8a858d539d70fc41fe8608e2c681a35c3f107e0000252b04749f94926335a4d108e211c86e437107e4375441b883f108fb059f94926335a4e23f11f1be37e1fe377c0625a46283293c37e1ff11df01896918a0ca4bdb367e52498cd79de23f11f1be37e1fe377c0625a46283293c37e1ff11cf59f9492746335e463f63fe23e3fe1ff11c5ce74fca493a319a88ee3746e311d179847307ec3732a028690dca11d17b8b42fa1bd0fe88e680a3486f8dd1b8c47114c23983f61ba512069a2080010c81356a001bac029716f4480ca335000056441fef0fe87e0000144400004e84608e397716f44814ba904000ac90fd8fd1feb4611d87eb8cbb8b7a28e40e7633a0000a6220df5e1bd0dec23d8371b8b7a25440a5c3fc7ef9120002b38ff47047c6fc37e1ff11f5698b716f44a881cf83fe1fbe448000acf0ff47811f86fe0dfc1fbc5b8b7a27b544011d21fe3f47e34611d87f1f716f451ea881cb441bf0de86eb08e1811ec1b8d124201252727e440052c11040008240a727c88009940b5000db6012b8b2a24840a5b8dc86e50dd45308e60fd86e98d052b5000dae014a55363260000a63af0fc41f800009c800012104608e34aa6ee3f21fa87fa00001444611d87ee6c4a5d3a684000ace3f21fea87fa184761fb62555293bac7e43f50ff4611d87ee7a58ed000005258fc87ee9c200052543f00000a48c23b0fe8f4b1dba0d1ba554d3400000272f80c4b498a0c9c9dcdc52aa32087e43f2411c86fa42f2178837107e211f60b9973714aa86bcef0dc41bb41b86047b06e52146852b5000d954091a6eabc3f107ea1feb611ec1fb9a8120ec92323a14c61580a48000052787e20fdd194ce8533956029343f8c8e85318560288d847b07ed7cfa0483b675d384000a4b83f907fa507eb047581fb5550241db2dde1f883f50fd611ec1fb9ee2ca968252463a15e9752100ecd7c40000149707f20fdd384000a4941f9608eb03f7d0b8b2a5a094918e857a5d48403b35087787e20fd43fdb08f60fe5a9682524615e975512100ecd6c4d70fc41fa87f191d0a6615809cd847b07f17bcb2a5a09491857a5d5448403b35f16b87fc37508fc37f08ed400359806306b423a2f22744f42fa1bd0fe88e98690df88e8df1bf0fd88e10a611cc1fb0dccd8d91441bf847a1bb837000025e0d8470c08f60dcb367000026e090df88e8df1bf0fd88e00004b4165308e60fd86eba54a0000566608004ac1d217f0fd17e2fe1bb0fd51823983f61bb0bcf29672820013921bf11d1bf0ddc1fb11c00004e59241000a48c11cc1fb0de32a8f7487e000014e147fc3f708eb1920d70b40c538400004c41d184761fcdf28d7443fa200005251ff0fdc23d163241ae56818a4d200004e4611d87f38ca9f3527559214c0560246090bf87e8bf17f0dd87fa8c11d86ec2f1485510a6015809b090df88e8df86ee0fe8853015809082c47a40000524608e60fd86f3ac6b248276685300ac04e441bf847a1bf837781fd847581fd8378b348d6883fda1ff83f7823ac64835c2d03149d5823d83f9e4835d041fca67429982b0149a1ff83f7823ca6b190f04298d76becc526533a14cc1580a4ac11ec1fc9f4120d49da1fa3fa23b68ddd0de87f44738ad49aeb486fc4746f8df87ec4700002589847307ec375a05376408004a485fc3f45f8bf86ec3fd1823983f61bb0bcedeca80910df88e8df86ee0fe90000149623d01000948c11cc1fb0dcd5916f6540ce90bf87e8bf17f0dd87e304761bb0bc9254690bf87e8bf17f0dd87e60fd86ec2f2a5a14924d21bf11d1bf0ddc1fb11f4608e60fd86f38b5b2a5a149a5ba20dfc23d0dfc1bbc0fec23ac0fec1bc5ad952d0d024f2d48472178e0a427213882f106e20fd1749b40d086e42f2178837107e211de2001e280ae5749b41a4372178c23b0fca14608e60fd86ec2f487855d26643486e42f514c23b0fc608ec376179c948c3c2ae93723441b8837086ecb20de41fc847788007fc0bd2d0c948c3c2ae93189a623b11c00002642c47b08e0006fa02ab8eeaca96864a461e157499c588ec47000009ceb11d608e0006f60200001493c9a19227560fec1f800004e76c1fec0fca8648e892c23d847280800149b08fb047d74e4d0c91d33a20fc41f841f8207e10476ae7a1927424d107e20ff420fd103f8823800004e5eeeea8649d2950100029349c2000526420004a435a8006cae75ddd50c93a73b20fe41fa41fe40fc54324f6e8c9a20dc86f20fc86fac837907f211de2001ed02f24c7a34c470000124588ec47b08e0006c8cea2498c93443f21fc84721fa41fc8474a084004a764f756d5124c74b441f883f0823883f040fc208e1bc93a31923641fa41fc83fc81fb4ea649d18d93441f883f8823883f440fe208ed6bab6a9927463e5b211d211e4521cc3139b35bd2ceafcacc847c823c8a418a6b7a591479594a33aeadaa649d18c47487e437188e611cc1fb0dcc86aa1a43f21b8c47114c23983f61ba4a1ae8d107e20fc21bb2c837907f211de2001f60b52ca1a92680ab5000d94a5943525a103f8c8c000159d907e10377520800159b08e1811ec1b965d2ca1ab3a103f8c98000293b20fc206f611ec1b9a594543565211c88e447d10fd20fe423a702100139d9ae2d2ca1ab3a211c423841f8207e10476b9a9651d0d59344238847d083f440fe208e00001396bbbaa5947435e5a20fe41bac2386047b06e65120d491a103f081f920dc9641bc83f908ef1000f6194128906ac9a0d6a001b2a825120d596ec847908e907e907f211d38108009a3ae7974128906b4ba904000aca411d208fa481f9207e904735e5ddd04a241af3a104708238207e081f8411dae94128e8906b49a106e20bc417840dc208ea80a06986ec2f617d837b08e0e8e480483586e20dc3047105f2286047181f98376179c3bdba3920521ac37106e228c11c41786047306ec2f29492d1b2100025c214ad40037204e865248937441f883f5420fc207e1047d5c943292448000029220fc41f80000525d384000a4841f840fc208e00001446894329244eba70800149081f840ff420fe207f10474a194928765bac3f61f987f60fec239cb432924dac80000292c3f61fba7080014930fec1fd847516865249b59d107e20ff420fc207e1047d73a194925464d107e20fc208e20fc207e1047d85949263246987ec3fb08ec3fb07f611df0189696283252f6a894926364d083fd107f1047107f103f882380001295bbb8a8949263e5ac3f107e083718238c0fd86e646aa1ac3f107e0837314608e303f61ba3551a0656a001a102a94d74d8c98000298eb611c208e000027200004b8430238a535d37588e211d20ff400002888608e60fdd31294d49e9a10002b2c47108fa907fa0c11cc1fcc4aaa5356774c47108e907fa1823983f75a58e3525a6879a5543524d000004e5f018969314193906e6e29550d690211c423be0312d26283272107e103f0823ec0e65cdc52aa1af3b60fc207e481b83011c606e120d746852b5000de1140906a49ba10470823aa081f8837106e103f0823eae74091a00000a48411c208e000014974e1000292081f8837106e103f082380000511a1d0246eba708001490408e0811f5103f106e20de207f10477410e904b76c23d847583f61bb0dec1fd8473a5036a41200000a4d847b08ee9c200052560fd86ec37b07f611d44a06d4827788e211d20fc41beac11dc1ff0de56815120d49a93517884744e89c85e43721f911c4a80784c4806b88fc3fd08fc3f75753403c26a406f11d17f0fdd0544e611f1be2fc4e8d0ccaea680784c2206f11d17f0fd13984761fe37c5f89d706e37c6e682e37e1b8e1b1100044b0121790bc8bca08f42fa1bd0fe88f30a78d65c5f8be45c5fc2fe1bf11c33771be37571bcc20004dc1e1bf0ff88f3400013216cdcd6eb71be37dc6e706ee0fdc23cd00004f19bdb9ad25ade1ff0fdc3f707e95aae23f0dc86ec3fde1fa374c08fa1811c607ec37626656ee90df86ea91ba6047d430238c0fd86ec58a53486fc37000013923764088004e53023800009a21811c607ec375bab98a25a437e1b91ba6047d0c08e303f61bac543e9a20ffc1fb20440027343fd114e1a6d11d546e8dc8dd437a1fd11f400011b81915cd8c512108ed92100052486e43752000028102437106e20fc423b6484001499080023502b7cbb9b18a67442390dc86e21b841b883f108ed921000526420008cb75cd8cac532d70df86ee1bb83745d53787e43761fabc3746ee0fd94608e60fd86ec65d3bd70fc86ec3f00000a4f0dd1bb202200149707e000014211823983f61bd1974ef7787e43761ff0dd1bb83fd4608e60fd86ed0eba764bc1f8837b07e0000149f06f437d0c08e30372cd875d3b6788e43f623b83f47ec8e51cc1fc2b361d7524f0ec38477c23883fb08ec808800511a1fab704798238b82e9d9208471e08f4476ac11cb388e0ba76cef83f106f60fd5381bd0ddc1f9847981f8c0dd9c17520f0ec539387e43761f8000052786e8dd8fe8e60fd86e76cd705d483c3b1411de1f90dd87fc3746ec7f47307ec37687705d483c3b1411711c87ec47383f47f91d47307e59ce87705d483c3b140e51d21b90dc4370837107e211cc58b2651bca43721b886e906f20fe423800012104e9a889893487e8ff1faa46eb047217928c11cc1fe37c5ec6b9b8a6a26443f47f8fc000029246ec808800525608e42f00000a623047307f8df17d1ae6e29a899d21fa3fc7e46eb047217aa3047307f8df17b5cdc535143d283fa1ff0fc0000293a20df685e1811cc1bf0bcb36e29a96462e1e09edd5c4d6c74423d11f88ec80880052441fed0df86e3714d4b231704f6eae2e06b22107f43fe1fb2011000ac841beb6047105eb03f306fc2f4c4b8a6a5918b827b75717035b1d107e20fc20fc103f0823b63e9a9656462e09edd5c4d49a44d106e20dc41b840ddc8c5c13dbab8a91a93288d107e20fc20fc207e1047d8fa6a5918b827b75715235269134c3f61f987f60fec23c6431353888327326bda6a5918b827b7571523526b16e2fc5ec5fc2fe1bf11c209edd5c544d790d21790bc8bca08f42fa1bd0fca462a09edd5c544d4c4690df1baaa1ba6047d430238c0fcc1bb16968a462a09edd5c544d5c4d21be37000013950dd9022001394c08e000026886047181f98375baa5a2918a827b7571513591690df1ba86e9811f430238c0fcc1bad2d148c543c13dbab8a89ac89a20ff87ec8110009ce83fd14b45231504f6eae2e0a26b22691bf11d17984761fe37c5e6b81b8fcf05c6fc371c1b0200081a0243722f2823d0be86f43fa23bc29e1a437c7e46f611c214608e60ff1be2f3c6e37a5c6e62e2fe17f0df88e18ae3fdc7fae379840009883c37e1ff11e6400026c2d8ad56f0ff1fee373837707ee11e640002731795bae23b83f7c89000159107f611f687e00004a4346b77788ede23b87ee0fcee6b75e11dc1bbe448000ac8837b07fbe0fe86e0c047181b8e65cd693af9480009c883ff07fb43f00002521e94da23a3fd47e46ea1bd0fe88fa00010989b17ad084721fb62440014921fa748cbc00015921b8837107e211db122000a4c4800212b5cbb17a27787ee1fb86ee0ddaea9be11df248000a4883fb08fb43f00002522e5774e2390fd88fc3f47f91f40000288a8ec3f92e25cae9e1d8772e2390fd88fc3f47f91df248000a4a8e60fdef8972e0ba78761c23bc4721fb11dc3f47f91d47307e78b96f5d3c3b0ee5c4721fb11dc3f47f91cd2a2003053151cc1fc685cb7ae9e1d8708e8837e1fa86e1811cc1bf0bca4289a000129e1b8000129e1bef0bf85fc37e238a048d37c23883fb08e703fa1fb84754c238c0fe497340ba9078761c227847107f611ce07f43f708ef91d0a624ac0524c23ac0fdef9b7340ba9078761c63be11c41fd847381fd0fdc239847581f99ee681bd7520f0ec38c4f823840ff608eb80ff41fdc11e608e980fd342e681bd7520f0ec3947587e21bcc11d450c08e303f61ba2650d21f90fc4370837107e211d960a52449891a43fd21f886e906f20fe4238000122154d29224cc9a1047908ef894000526c23e840fc0001191714d29224d4844748f91f51f886fa00001491847c7f8de2989714d29234888e91f2391f886ef894000524611d87f8ddeb89714d2922e1ce883f107e20dc206ea5245489991a211c423841f8837106e103f082398e8531e257027308a69491523526e4d311d88e61fb0dd86f60fec23c24619d02531ed4db7cc9cc9af69a524548d49844108fa211c20fc41b8837881fc411cc74298f12b81398cebda6949152352631db07e106e0c047181b84826d0d107e20fc20dc20dc41f88475602463d209991b20ff641fa41ba41bc83f908e00004a45348c7a413526840fc207e1037081b8918f524826a468411c208e081f8837106e103f0823ec35348c7a9241a93089b8dd8bf85fc37e2385150690dc8bca08f42fa1bd0fd3dbd28921a437c6ea1bcc11f9430238c0fd86e9ede94491af9480009c883fe1fee83f0000252295ede94593788f8fd5c7f8dd8bf17f0df87fc47d5cd634af6f4a26bc9c23e3f00000a4e3fdc6ec5f8bdc1bb83f708e00001496ceb1a57b7a513511df08fc3fc7ec6ec5f8bdc1bb83f708fad634b30f6f4a26a22dd08f43fda1fa86f42fa17e837d07fa7634af4a26b4b442390fc87e10dc42f2178837107e211e0d634af4a4a26bcb441bf0dd4370c08f60dcbdbd241237441ff0fe87ed5823d83f73a07b7a4864

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x800001000020004000004040100000810000800401828104222000000000020004000004040100000810000800401828104222000010000000010000004040100000810010820401828104222000000400200002002000040100200810000800401828104222000040000000000008000040100000810000800405828104222000010000000010000008100100000810010800405828104222000020000040000080400020040008010001800401828104222000000000200002000008200040008010001820401828104222000000000000002000008200040008010001820401828104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (204*i)) &&& 25711008708143844408671393477458601640355247900524685364822015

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

private def groupPresenceData : ℕ := 0xcdeff873f02e1feff039ecc0eedc7e783fe3f9f80f7e1200f6381fd040f728bd

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x917b6758432d211000

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (8*i)) &&& 255

private def guardPresenceData : ℕ := 0x1400809080001000002000230800200008808240000800004200040000101000848008000040000100010808000000400004080021800000100000010000010008000040041020090000480008002000800100100840804004021020001000008080040400004100000a4000c20002000010800000040800202003020000010880a00000421002108100000600800042020000180000060000300000408004008e00282000000004100018000040000220408000010b200018000008030000088200400014200011040084000420000108001840004000021000120020000100000844004004000800804204060020020000180000200820000108001840004000021000100081000008200008000020101110004000004400000020200108000c020000001000d0000880004400100020000108000844400100100910008200412400020000480002480004006024030490004a00004000052000040400002000004000020100104800020004092000240088000048000200000c0040

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x11d8d466311489c421d0d85c2a11058240e02ff7f3f5f6f97c3ddecf57a3c5deed75ba9d0e571b81bedd6db69b2d669b49a0cf66b2992c6623057cbd5d2e16eb559ac55ead5429d4ca3512853c9d4ca5d289348239188943a190881401f8f67a3c9d8ea73381b4d86a3419cca623097cba5c2d164ae5429944a04e25928924622108803f1e8e87035190bc5c2c14898441f0e06c30160a8502611078341407030100600

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (9*i)) &&& 511

private def guardWordData : ℕ := 0x8b916e2d2a3736e690396d2d8e60b61687b65a94f1692cebe1ed39672b1557bc72530a5e2a00689ee3100a8f3fee21c4b888962a0aa1fd3f91c2243d9514a25c2445888a1141c433eee0a214412804fd3f05e7ae28c513813e4df9c037f4ecf59be37b6f2de9bc92e25ab989592b3df0fd723766e50f21d9271c09ce1cbd47a6f4a1c26f4dd0de1b46f6d10d5b2c348630b5e5c2c4d11b1e4c286a4b7a35a624c3099a525f8d078610c678ccf1d2c0041d02b1a13418410799d33866e9399b33478b068e8bc483092d254171a834c02465784cb60a4136542ec5d2d34808fd9498a77eef9de40f478ee993a3b8182982a801816179dc990008010020a081302203096330654c789512b010e2403800705dc321640ff58eb1e63ab2d653fc7f6165fd2c758cfe514bf8632fddfb464630c59da1ba372fcd603f061ec4187bb27deec1d7bee35eeb9f6bec7d6c2d853093566aa313ad758fa10c3e700cf9983b068c2f922f99e8ba85109b02602c0018ba874c01107aff74af80c6ba4746e897f0197bcbf9eeaaf030becbd39f

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (11*i)) &&& 2047

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 2047) ||| (unpackChildren k (bits >>> 11) <<< 20)

private def growthGroup0Data : ℕ := 0x222d8a3c5061b68f9c1d2

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (5*i)) &&& 31

private def growthGroup1Data : ℕ := 0x196e0099102d8e03e03021900161300a1401a47039f300e14a7614039f4336147c20b03e140096f6556e00c6e008705746e01473574730168e56cec0168c01a9000e4703a4703a2c0164e0096e011b40127203a140387003a307e62c751917e22c52dee010f1455ee5224e00e4f4564e5128f51292009d40bc6e7a1d302e6e431d34fa6e006930168303c6f9e15002d8700c670217000c7000d6f4d20e7c1eb005a4009a4018b00406e022147b86e7b473004740407100deb00e0b03d9303dd203e320166b00e6b5e1737b21303d7303dcb0158b00d8b00d0b46d8f026910268f03ca3018740168b03c9403c6b03db4021ec0222c03df4008f00228e008d4431a60068e99e8e426470399141e4702e2c00650662706146e009674064703a4c3fe2c0064c346473462c01a140398702e27019942164e038f1038f2020eb039cc3ca4e03a6e970cd0309203c9202c6c3b28d03c93004eb005cb00c92031a602cd2004ee02cf2004f103c700121403df203c7200972374863496303e0e00c9300971021cb008a702d86656706421302cd10128e00a8b010700216e74d6e018700086e00a2e0228d6566e3224e6c22c318ee00a863124e30e2c00a8c015a62dcf300e8f01686009a6018b2032546e0ee6b0f32e0d4008b300e862d4d4008ae038f00386c2c4d3654900324f03a6f72e5003286030cd032460326601ca7010d3024ae0148f0322e018f22862e2863300a87014f0028f37189003593714906609000cae00e8e25c9001290018d401a8f0156e0146ec7e2ec7e6e01db10320c00cef0399000e0c038ec00e0f0068d0259401d9400d9303a8e20213201931fe33006516422e6a24d024910422c03e6c01db20064d03934024b4026141aa140384c008501c93400cf0018541bcee0107303a2600a6e015ec0160c024ee19cee19e0e0120c02dac1907418db202c715ddb217cee17d8e011906162e005b215e13009f4015f202c7415d935d22e0166e0066e01e6e14a2d004ef00cf10060e5d20e6a26e0146d5e64f02cee0b8d4120d400a0e00a7101e3002db001e7000e2d02c9001590004f001472004d200a70011af011b15e0ee0e131015b10d89002e870d1310304f0c9310084f0c12f00851018f4008ee02488010ee024aa02986014cf0158e014ee60a0e02e0e614d00160e6007301e2f5f64f0795400a6d01d540091400a34008730310e00c745e20e01c7201ced04c935d0d200e4e

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (20*i)) &&& 1048575

private def growthGroup2Data : ℕ := 0x2d8e22ae00ac898e716e714e5e6e2ab33fce2ad03f475e4e006c88ce002c016c503100a300ab0063006b6fce0164004b5cb20044002401e31c732413002b00d320721f2e1ecd1cad00671e705b8b1d4d688d3bad687000261bf11b523b0d0170322d662e00cb003100431990196b16720a0f161015f015ce00a732a72ecd01c7008600a800aa3872471246f1648e00e6002d104c1050102e0dee7671583100460cee0bee0cac576e0bae0b72008c004c436e0a460a660066570f56f209cd004d34ce09ae098e05f103d100cd05ef05f2016d7c2e07b2078e076e00a6016600900586566e006e01a60552052e0030008e00cf00d2319041b04192312e006f30ee04af048e0047306e0472016e00ce00d12f0e560e016f00d002b02f2e002f00ae0092008f024f002e

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (16*i)) &&& 65535

private def growthGroup3Data : ℕ := 0x1805822000e010b70201012014450201012a98b8011001100c00820020fa90b8101001100401801010f00800828000703c04011001203c041010012038071100014534a6920000f554aa910001403807110001059903080010e01002881000e01001880010e72102840100ce445ba00100fe405ba00100f018ae2001010018ada001010e384aa020010e344aa40001000801042000f564ac042000f00c01842000f800bb081001303c07842001203c07842001000400842001000c01842001400802028001100803220001103c04011001303c04081001352c8aa00010e5208aa00010e51801012001251401082000f0bc17890000e03c0789000130180300101130140304008120140283000120180303000127d8fa801010f7d0f980101104f08ba00011238c9ea0100129dc0500110030309d00808080309b802800f00800880081103c07811000401002050001203c07850001402001008010b02007808011000c4d080081303c8c880081303c07850000800c02821001203c07821001202404850001303c07850001343485880080d428840420014b84f39800010b80dc18000100080200801103ec7d042001402403088000b02402088000b009a5880010b0b817042000600804a80000d03006042001000c008a0000e614c284200133bc77200080d644c88100112700e0042001302c06082000600406042000602c008c0000e00c24010010b12001a10000b03c07920001103c07920001200c71010010b00c71018000b37843200080d01002100021002599000110b604c08c0000e92402008011400c07901000e03c078c00013654ca801010e91462a04000600801820020f2d85fa00101090860204000601001820020f2e45fa0010102d85ba00100f2e45ba00100f0300700402060300380402065dcbb80408128e800808101300405a80000e01401830001204408801011104408801011223c03812001001c0a830000c6fc008c0000d03846801100f23446022000f01c0382200118b917022000e8b804840100e03006300000601c33840100e01c2f840100e0400808400140380700102061ec3d08400140083b808009102435040009400c05802008e5f0be01010100081700800910080100408111bc37822000e6ecdd820100e6ecdd802100e03801022001203807022000600801022000603807082001001c04806001101402810081200400880080f0bc01006001167c05860000d5f4bc004100f5f4c100410110e80b804100f0e81300410110d01900410110b4150021012018020009012010030009010638c88200212028050021012028050021010ac558802101300805900020dab5568021013010020a0000e

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (48*i)) &&& 281474976710655

private def growthGroup4Data : ℕ := 0x16b29ac00003dcba9c4400022e44d6200100f00c81500080838e31e8080041c698f4800020a40c4a80000e894bb54000038063f6808003c031fb480001e01800a02001000c00520000800629ac0000480317c402001e01802200010b19c5f1008007806008804000c2c9f140002249d49aa0400042587b5000088b783dc8000449bb9ee40002220bc07a10001205e03d200009006208a000040031b85000020d54c0a0400064bc71d400005b4e004c00003478a5b408000c2b0dfa08000b1d2615000406a5733280040392b1dc400201c018caa10000b19c749000085a4519281000185b19a40020202d8d6200100f00c6394000072082ec4200040561c8408000c27c4f200040e13a2710002070883808800038439c0404001c210df102000f1066f490000788159080040380318e50000220181d210000d0b60e9080006871446801003003223404001e018c7a00400c0e288d0020083123708004045889b840020241a4c822000060d06dd1000030613208080018301b6404000c87031240000e0b66c900008885135c80040358404f400201ebf00ba00101200c10580000702942ec00003803040600001c018caa00800605665100010400604c800403c10820440001c01957200801100c00900040800602e80040480317c440001c820bb1080012

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (49*i)) &&& 562949953421311

private def growthGroup5Data : ℕ := 0x1e03c00910101000401a2ca08011101e5bc0793000122dc00c451300012544e6550930000701e03c05a0801125400180331000070045940302101148ae580b024200068ac578af242000600c01803082011000c018030c0011000c01803042011000402401a88000300800804b80000301c03802908101001803803206000601801801244000640880d01081010e00801002280011300c00c03005011451a03c078c2000f22aa348a862001201e03d47042011051c03c078c2001001602cfc1c0000c510e0d438b0001101e03c9020801137b0508a1101010e8809e93ca3000115d80157581005102764e49c022800f5d4ba401821040f26c22802821010f25cba17384009120044b09908009110084b09988009112624c097824021401e0153a011011101e0153a01101126eadd1b9806020600601403021201300c03c07a50000801e03c03021201301e03d39050201400c0180300811120080180280111120080140302810120069c490081081301e9c0718a0081301e00c0230008126d4da536850081300a03c07810141401603c07840141423a475e805020130124700791008120124680794008126c801002204020600803c07950000801e03c02052001401c44c89250001300c01003104041400c01802100061400600801188001022003003204020600443887242000600603807182001000600c019c0001000600c01942001000600801142001000c40880240100e00c3f87ea02100e1a23447e042100e00c03807242000e4c801002108011019a3342404210146a298da80800a0d01c0080704a001400400801242000e0040300310402061163dc5a84202060de038070800a0d0de008010800a0d01c02c7a042100e00400801081010e1e0140761000a0d0a000800aa000071d6008759000a0d1d2009a29000a0d0083a400810110b0083a400818010b00200400a1001125b2b61e30c0100e16a2d5a00c002064a82d529a10010b01602c0589008111a800c25a18000b00200405850081200600c01a08010b1ce00c73218000b1ca3919c8c002061c694127818010b30076cea090081131c768ea050081266a1bc37a000a0d008010078c002066670720da000a0d16a2d45a8c002060160046c0c2000601600400881081132a7556b810050b01e03c022080110004008031000a0d176b556a01012100042f85b01012100083085c810121017a1a85e0840814780b48590b0000e39e5d8ca8b0000e32001002130000e00400803108101200400801122000e01624048122000600400801062000e46c8d518823001346603847122000646422c45122000600222403ac0000d59aedd5f060100e598ed95e042100e0b4010020a200110b60080311010140fa8a83e00106140040080118200060eac5dfa8064010448c5189840408c62a1d1fa824400c448c5189840409000400801208020200400801240100e01c00d0f022101201c00d0f02210112e8afd5f060100e2e8af55e042100e00c01803081041400400803960000d00602c02990000e57267cd6860100d434014009900006432014009900006004008010a0100e312624d0844100f08c114d0044101200e01c03960000d2f200c018c4000f31c674c882202122f0648c1070000e0160e41b820108e06a848198045011302648c0870000e0380180d840a01400402c01008881400400801030100e558e800a0b0000e2ec5d4ba0b0000e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (60*i)) &&& 1152921504606846975

private def growthGroup6Data : ℕ := 0x2d0a7d7cb10000e8b058cb1a42000688ebbd7724200035007a0f4201010e8809f13da3000117aa640c81c0000e6fa010022c0000e86649492250000a6dc5f091b0008126da75491300081286647c8f250000800c03c07a5000136ce03d71a8008136cc03d712800813864b8d7125000134d27a0f4204020600c01405a5000136b278c82a040206852b7cf3280080d84478ccc20402064b2728ef10402064aa608ba2c00006786764eb9c0000b65c67cdfac0000b832328cc2000a0d78267cdf9c0000b82a328022000a0d824638e8230000e6505d968908101077a728e48840206822730bb1000a0d77671ce3942000f820b4168242001081c00400a42001081401401a3000116448d11a222000645a1fcc826000064581fcc82420006638b2164222000e7e888510222000643e638c722200067626d0cc142000600c198daa8200100b867cd8982000f0b067ccc1a0000f00c68803a06001100c69025a42000d00c60016242001042c5e0ce140100e42a608cd910100e41c5d0bf920040774e65ccb1009010422638022009010420ac8c9a02101041c640c8150000e416628c4140100f412618c214010127bee84bf10404070445fcbf92400117b85f0bda90000e5f45d9559080112

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (60*i)) &&& 1152921504606846975

private def growthGroup7Data : ℕ := 0x1732e4aa8b8823010e552e795439b2640022a9dceaa57384c010300780f01e03d8c0005a9b1a65904a281100e53434cb1161500221c57c0200400830c0039ca118726e482301034538a0a5149ac200038a400e28a5d08c040c0080280200a52040400100200a01485080838f52ca54ad242020689ca4a26a9108c040c0080300400c520403c0100400c01885080795700c03805ac2000770e03c07b861840220010009530024044448a91522a24dce10007a8b11a54003242040300a014070053840020e14a794e5da5082048a628600452908808714950a008a3a81010e28650c01282122021c0051d141004e0010393f27f4fe9f43804090020040180310901120da1b61f43d62200084a89480f01e0c0142c010020040098080872722504a088a5008086e2dc21d36f20c040c03c0180f01e1c40049390e124c44528040500f3d403cf5871001301e480078e30e200244840236c00c6080819e63cf79cf34680409a6a00c018030d008132324640180f0a8042403c0780f01e1c4004a1842f6c70b883010311522c4548a071000c00c0100080620c0828018008060084081851b1361222d8083010335f6bd0adaea800a0d1a221487802502021cd708335b6b41180819ac0026aed5823010335400cd51a98460206004d3c7c006300141a3d47a80c4c0c10081a12003846974230103002008008022481010004008020044142020008070020049280041a4a5a6903b582010300b4a4cfe0f8c402061a8cf06a33e430021694400b3d83a310081873b3c1ceced0c008580201e0086e221010e1b6935268db584000c3646c8cd498c0028340100201635d0508080d61aa75998121010e01e03c022481c004263446800f65e050244c0100201602d05080832c18e91922210121065630521a41420242000c008011680a0483ce71cd002004e100080ad14e2b454846081447c2a11ec0d0a404202ac538ab1521182048550a71542a423040980101602d1c870081214a2919300b00c24280080100500a4240448caacf59c26ce0020740713200405a0a10130042684d003380081d0144c001016c0840380180a01a00c08510800412870849841091264ac8e014012c4000c24848802004580403849091004008a10807002646ffdff1620006004008010022c0201c0080100200450840391822f45e8743108071bc592b25da922100e0580158d82c06c0024c6c160050582c800351587e0fcc694300080790dc0183c206401045089c370760c08128b14c7ac4586051403001006036008200a8a0020e01c111222100e0da1b5f93f1644000c1b03580e01c0c05030010020040098108070020d41a90e862100e5746cc2bc6311012220180580600c1141050118020ac008d008070500aa00801130100e61afa9860230c8080e0180085400a6c00038c09783025d0d8000718030068ccf82602110940bc24806240222201803047016188083582807016110a2010846056cad55a1b0000e00a01002803110121e0140203f07c220243cbc80300600462040780405009cc58821210302604c1181360001c07c0320a03a10610500c81a032bf404448a00100605801888090f

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (71*i)) &&& 2361183241434822606847

private def growthGroup8Data : ℕ := 0x229c715eabd1610001b8f532bd8be2420206892bc57828c4840816dade8c6e8dac100819361e832200d50800426b3d003cf4aa10008854f2933265500141b09d6ec6a8d2b08002da680e01c79583000334c01679001344000684af20f1198500141ad1d6d9853c0c100819a32da30a77d82010341619e91d6b3000a0d0e6b0913225448801ec38d91810aea202045f49a934e694a20203be50861098224404077c61050b840560001d178c81903206c00039f1004008011580007303756ea9d49520006

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (71*i)) &&& 2361183241434822606847

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 1139 ≤ i then 7 else
    if i < 683 then
      if i < 372 then
        if i < 18 then
          (growthGroup0 (i-1)) * 8 + 2
        else
          (growthGroup1 (i-18)) * 8 + 3
      else
        if i < 520 then
          (growthGroup2 (i-372)) * 8 + 4
        else
          ((let z := growthGroup3 (i-520); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 927 then
        if i < 762 then
          ((let z := growthGroup4 (i-683); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup5 (i-762); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 988 then
          ((let z := growthGroup6 (i-927); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 1117 then
            ((let z := growthGroup7 (i-988); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup8 (i-1117); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def matrixProgram : ℕ → ℕ → ℕ :=
  W402Shell.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := shellGrowthGuard matrixProgram growthWord 7 21 i j k E || localOK 8 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (shellGrowthGuard matrixProgram growthWord 7 21) db mask 8 21 i (rowActions i) = true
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
private theorem page2 : Segment 256 13 :=
  by decide +kernel

private theorem allRows (i : Fin 269) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (shellGrowthGuard matrixProgram growthWord 7 21) db mask witness encoded 8 21 i
  apply enhancedPairedRow_sound (shellGrowthGuard matrixProgram growthWord 7 21) db mask witness 8 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append page0 (append page1 page2)) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  shell_search_conclude (total := 269) (root := 268) G (connected a b) (by decide)
    distance cap floor ordinary atA atB near matrixProgram growthWord 7 db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64ShellCycles.ShellDistance8

namespace Erdos64ShellCycles.ShellDistance9

open SimpleGraph

private def blockLengthData : ℕ := 0x1aaadddee00022a2a565636627669ea067671bb02867600004edf415cdacb545d4ccadec84a5d39be43eac1a0d077c16272f7fbbe13396fc56e9249c8612fa48fc78b5da6f147aad84b3581cd17200023f2e9667be05fe8ad34f4ea2bec24a2a23d1a88532a142d098b3a2cef78a8598e95ccd42854ca955c95d6b1702b14eb1532d992769d58438dcb0aa34163ebc7fc61f06540a114539ad56ac865d60bfe8182bb67b42049a5c2827a250e66e316c8eb79c3a144d40239428c5fcd43c92cac543ce447b4aa9dca8b5a3c1a2be9

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (147*i)) &&& 178405961588244985132285746181186892047843327

private def blockStartData : ℕ := 0x89ce88437f09750e654f58ff4e5941f2366f287f192b0bf30000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (16*i)) &&& 65535

private def blockData : ℕ := 0x350f909c85e43721f913e2e1800d43f4f9fcde5f278f86006e37227e37e1ff13f89e5803789ec4f21bb13ec27f0ff86e980690fd13a2721790dc87e447227a102b1b01bc3fc4e00038f80713f0bf86fc3fe278606e2f45ec3f44fd0a613cc23983f61bb0bdad83717a2f61f80004360513984f307ec37617a61a611cc23f13c89e90a60fe88f304fb09e38d109e42f217d0fd4544f42fa1bd0fe88f44f3cd2179847c5e8bc9587e304f1823983f61bb0bcf0c13c423e8c13c609fc47a23ab1813c609e392b304f0827cc13e609fe13f427c64cfe984f184f309e9827ec8100094be3255374423aa304f1827f11e88f1813e30278c13c5654309e613d304f982780000526408004a5f188b3ba104f9827cc13fc27e84f89f59d34e09f8df1bf0de536000056786fc3fe23f13f5cba13eb248c2398474c11e608f304f0000253b41d09f6c59674c23e2f217d2d0bc609e3047307ec376179a629a613cc27984f2609eab24280048416cdb4f2612182780000524609e304fe238847d8c09e304f1d0b69e4c676609f304f9827f84f0827c5b4fcf263210de42790dc86e211f441b883f108e213f5eba16d3e98c841bc413c41b88370823840dc207e10474d0b69f5e4ca74c27984f2609f304f6485000962699e594c24dd18278c13f88e211e3027c604f18278decf2ca632309e613c4c09e9813c0000292c90a001298c4bd9e594ca7485e42fa1fe84f44f42fa1bd0fe88f44f34751a211c609e304fe23d11c94608f1813c68d1f4d182790bf17a2f56c1f8604f1823983f61bb0bcac68d1c958475847b08f480000a4b7608e59363468ece884f389f44f6cc90004e6c27966c68d651d9690bf17a2f8c09f60fc30278c11cc1fb0dd85e546a88e49b611d611ec23eb608e56d46a88ecb41047d7847d08fb0472cab6a35447a7789e44f2c14c1fd11e609f613c50141b304fe1b90de216c23d0be30278c0fec1b941bea0121bc3f21fd84f106f1100045e053027ac11ec1fc2646420df50291a20fe41b884fa1f98a89e85f437a1fd11e89e555232106fa81c9b20fe95c1fa83f5827c4400115810602786047581fc5ad548c841bea0089423ea847d07e5688e8be86f43fa23d13e6e0a0013e1d58b9f6b55232106fa8062d0472823d40fdaa11c8bd41ba83f508ea13e6e0a0013a15573ee6d6aa46420df50146423c847081f8423885e20dc41f8847109f30200136174d080015974e7dad548c841bebba028b411f5a08fd03f6847a17e837d07fa11e6e0a0013214cfb5aa9190837d5e40518823c411c101fb6423885f20de41fc847909ef9f736b55232106fabc80e3a42f69cd28c1c830292611f17a2fd61f8c11cc1fb0dd85e56b5531232106fa806221beb4e6a460e4181499827e3746ec47a01000524609e3047307ec376ce4dad54c48c841bea028ed2b83f907ed03f88800236083013c3023ac0fe2aa46420df5310044d908f211c207e108ea90bc85e20dc41f8847109f39500009982f6bcaa9190837d4c113411da08fd03f9c9cf1898aba8193900000a4e847a17d0bf41be83fd09ee78c4c5035032b8a665e5548c841bea618eb847708fe0fdc479c9cf1898aba8193e1c5f8bf86fc3fe23f13ce6bcaa9190837d674c315823ac11f607eb08fac2f617d837b07f613c336f2419d31039709ee13fc239c4fc6f8df87fc47c9e32b36f24131150050476423840fe208e211f485e20dc41f8847109faf598904c24d3847f07ef047e23b9e3131435032738bf86fc3fe23f13dcf1898a1a81939735ccc4826322411f207ec811f6423800009c90be41bc83f908f213c00004e5736e6624132988278204788278209e20dc41b840fc208e213c1ce6dccc483ebba6200a28ec411c101fc411c208e20bc417840dc207e1047698907d5e4c40e4d6823f40fda08ed08f42fa17e837d07fa13d2e66241f57931004488278204788278209e20dc41b840fc208e213c38cab998907d5e4c401451d308f8bd17b0fd138c11cc1fb0dd85e6aca1a613f1ba3762390bc4518278c11cc1fb0ddb126ada34c27e3746e4ac47217800012e118278c11cc1fb0de24d5b4d21b90dc85e213f41bab42fa1bd0fe88f44f2bc935624103f000004e77c1fe83fd827b6047d81f9e45e49ab33a0c13f788e211c609e37926ac98cb58fd1f989e4371827984761f9bcac9ab126b1fa3f313c86e1827984761fbdecac9ab3221f90fc86e42f109e5037da17d0de87f447a279685ecac9ab53b304fe1b90dec23882f8c09eb03fb06f1271eac48de1f90fec2788372604f5823d83f8449c7ab12328e15000a4883f906e20bc427e837da17d0de87f447a279dec9c7ab2352da1fe84f44f42fa1bd0fe88f44f3475068847e23d11f94608f1813c609f51c90d109fc4fa278c13e220008d0d84f2c47413ea3b234304f217e2f45fad83f1823983f61bb0bca3a09f51d93421be3746f611e608002688604f1823983f61bb66da3a09f51e90437c6e8df6c23cc10004e430278c11cc1fb0de746da3a09f51f9d0837e1bd0df608e0c04f181fd83718e827d5947a4d0837e1bd0df608e0c04f581fd8372b38e827d5947e5a42fc5e8be3027d83f1823983f61bb0bd413eaa23b21a20df86f437d8238c0fec1b993827d5447a468208fe11f423ec11d5550c9c13eaa23889ac3f213b20a613cc23983f61bb0bdac5ea03587e00039701213984f307ec37617a17a81ac3761bd847d85617d837b07f613c0bd41ac3f61fd84f61bd83fb08f613e020010c812c97a86b0fd87eb04f61bac0fd608eb04f8080042e064bd46f0ff1fe37f1587e89cc279847307ec37c5f89d7355e23e47c7e4ac4745fcb37060009e82613cc23983fc6f8bdafb88f91dc1fba7080014c40000292c4745ee9c20005286608002760984f308e60fd86f8bdb798bbc47c8f8fd5311d17b2cdc18002720984f308e60ff1be2f7b95711f23b83f74e1000292623a2f74e100028433040013704c279847307ec37c5f59973bbc47c8ee0fcc4745ee9c20005319820009a82613cc23983f61be2f75bbab88f91dc1fe988e8bdd384000a233040013304c279847307ec37c5f7a2efbc4fc9ee11cc4f46e53cc23b0ff1ba2b46e5dc519dd7c23b847f07f611c85f37060009f0cc11d607e60df85ecc6ae23e47707fa0000144588e8be608002742613cc23983f61be2f6ce631ef84f709ef0472c2790dc613d608ee0ff86e8accba631467788f91dc1faa623a2f309e611cc1fb0df17cdcb1eb89f93dc23989e8dca7984761fe377ce8dcb18a33bc47c8f8fcc4745e613cc23983fc6f8bdaeae58c9713f27b847313d1b94f308ec3fc6f38cdbab96314a7788f91f1f92b11d1788a613cc23983fc6f8bdeeb2a6b88f91f1fb9e84ada3ac027c2c4745ee7a12b68eb009e2613cc23983fc6f8bdd1736cb249c47c8f8ff400004d1623a2f000013a1309e611cc1fe37c5ef9b736cb2cf13f27b847313d1b94f308ec3fc6e89cdb9b6775914e7788f91f1fb9e84ada3ac02642c4745e309e611cc1fe37c5ee76859d3789f93dc23989e8dc309e611d87f8ddb5756cd0b2c8e23e47c7fac4745e611cc1fe37c5eda3756cd0b34f13f27b847313d1b94f308ec3fc6f48bab677685914e77c23b847f07eb08e42f9827ac0fcc1bf0bd58d674df08ee11fc1fd847217cc11d607e60df85eb716cc6b2c9e13dc27bc11d613c86e309eb047707fc3744e65c5b31ac8a73a304718238c0fc423c604f0452fd06884f21790bc41f909c4178837107e211ca19f5ddc999791500c424e180025242f1823ed8370c09e1811c607e60dd85e7250cfaeee4ccbcaa8a80e234423d28604f0c09e1813e1809e1813c24a19f5ddc99979655515024468609e304f1827c604f000024c246aa9f92867d7772665e59554540d134213c43721b90dc41b883f108e213d563de5dd54fc9433ebbb9332f2caaa2a0042484f10dc86e437a4f000029320de41fc847909e00001497cfbcbbaa9f92867d7772665e595545401874104f106e20dc41b840dc207e104f7bcbbaa9f928c867d7772665e5955454018542926cc1030a4ed83fb07f60ff607fb0472cfbcbbaa9f928c867d7772665e595545402874209f1813e3027c604fd250cfcfaeee4ccbcb2aa8a816234904f21b90dc86e20dc41f8847109facd5553250cfcfaeee4ccbcb2aa8a81e268902790dc86e437d906f20fe423c84f00001396aaa992867e7d7772665e59554540f11a0000149b07f60fec1fec0ff608e59f5553250cfcfaeee4ccbcb2aa8a8010ed847e85617d837b07f613c6036c27b0dec1fd847b09ee4001db025f81ab04f61bac0fd608eb04f72000ec817c1bb0475823ec0ff459823882f8c09e180fc606e586ec13d609ed811e609e20de220008d831813d3023ac0fcd120a35b0279604f16023a604f906f1100046414602783011c301fc4829b20fe41f840ddf018000a63a883f31484e20bc41b883f108e520a908f211c207ef8060002b3afa0c000511108e42f106e20fc423884fa00800504164e4486c411e208e080fdf418000a4c84783a8f8e000568485f20de41fc847909f401000a4ce6e44813ad31d85249f19c1dfe1e149698ec2926f8ca0eff0f0a4f604f2c1fec11f609ec291f070e8185285abda41cf4d31d85249f19c1dfe1e149698ec2926f8ca0eff0f0a4db013f4b07ed811db027b0a47c1c3a06149000005116ce9073264e1467483d5a7e38e066e1465483d5a7e38e040809e6709b483d5a3e38e04103f0408e0813dc2a41ea50f1c70227ce90877314a745809e2c04f760238604f306e180fc30238604f6907b7325104788238203f908fa42f906f20fe423c84f5ce907b7364c813d9027f20476413e41be40ff208e0001d279d20f6eae6bdcec411e208e080fdf018000a4e8411c417840dc207e104f3904cd4413e209e0811cfa0c000524209e20dc207e10470827d04c52818e97c65482613b60fd87ec37307e42718238c0fcc1bb0bdab286d847623ac0fcc2390bc4518278c11c607e60ddbe4d5b46d84f627ac11c613c86e0c13c608e60fd1126ada69af604fac09e6c047cc09e103766023a603f4aa9893867773605e455136c23b11d607e0000149308e42f000024c2304f18238c0fcc1bb65d54c49c33bb9b02f22b8ac27b13d608e309e437d0609e3047307ed97795531270ceee6c0bc8b23b613d89eb047184f21b8609e3047307faaa62564e19ddcd817915c41f00c0005677609e20fc30279d0aa989593867773605e459121f90fc86e42f614907b83a06159908f20df484e427105e20dc41f88473d0aa9895938677736f605e554540f1df827dc13cf023ec13c41bb6047581ff837598938f867773605e452f711be11dc23bc0fec2390be609eb03f706fc2f7a698938f867773605e452f9135e13dc27bc11ec2790dcc27ac11dc1ff0dcf17b794d31271f0ceee6c0bc8a5e29e2784f709ef047b09e437184f5823b83fe1bd22f6f29a624e3e19ddcd817914bc53c74607e211e3027856501a213c41f909c4178837107e211d2b281a20de3027b8bb03f860278603f181b956506883fd823c080020a0a3013d3023ac0fdda015b437609ed811c97609f60df607fb047500ada34211e41f842380001292178837107e211c4279252c02b1268427c847084f10dc41f8847109e0e2f6ea96015a9484f4823b604f481fef6047810004240c02783011c301fae8dedd52c02b73a1047881f8208e42f906f20fe423c8075562468413e208e0827841b840fc208e104f1354403aab326c413d1023a209e106f103f8823c413daa201d55994204f4409f8811c101fe8b011e040010903009e0c0470c07f342a201d55a9107e43f21bb4e68c1c360c0aca2f623ee3744e611d87ec37c5f89d342a21a01d55918bcc7485e3047b06e1811c607e60dd85e70690dc609f60ff50c09e1811c607e60ddb60d43486e304fdb07e00008c8604f0c08e303f306f60d44e00004e5521fb4e83492b845ddaf0272b08e0604f1823983f45a983d3441bc604fd81fc3013d301fac0dec1bfe86d84fb08f60ff5d823d837b06fb03fd823a5541aaa0326888e43f21b841f800009a242f2178837107e211c42791af6deaa0d55039089e44721f8423886e437107e211c89e0f336f6deaa0d550050c74423883f106e081f90bc85f20de41fc8476aa83755540a4

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x8000010008002000002080008001000400c0a02041088800000000002000800000820002000400100302808104222000010000000000080002080008001040400c0a02041088804002000100000008040040002000400100302808104222400010000000010002000001008001040402c0a02041088a00000000100000000080001006000610100b02808104222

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

private def groupPresenceData : ℕ := 0x56531b0072380648290000000005700e7864014671

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0xb615d72c0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (6*i)) &&& 63

private def guardPresenceData : ℕ := 0x5000028204000000500200000800100000000a00a0008004002000240000080002100018020010000010080080400402060001100000080040400004101000004000000400180000000100080818000008020c0000600200040000001018000020080080000020011000008000102000010022000010402100004000080000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x4f9b2e4c88f1a24280fdebc74ddb3464c172c56a53a64a911213e74d992c54a12203c70c16244060808080

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (7*i)) &&& 127

private def guardWordData : ℕ := 0x92c12269f4ea6bf9fb81a65fe8d7e7b516fb87b0015e57cc3616f73d9ddeabb1087d6ee9302ebaae6b974dcb0926b7dbb06056e0fe163eacb6c7b6cb5d62aed76b3540a05b459ecd23b2c8a4320ab472c9638d4654953aa41ea718

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (9*i)) &&& 511

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 511) ||| (unpackChildren k (bits >>> 9) <<< 20)

private def growthGroup0Data : ℕ := 0x103595503385163e74924ed

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (5*i)) &&& 31

private def growthGroup1Data : ℕ := 0x48be5018b50d140358302b068c74c0ef722a6e03be6407c80a5a0466c041d80b74c0d370162f03c86071c80317818f4031680674c2516820cb04364012bc0276305ec04306bf248103601112032260144006468068b060da1094018b9a586f00b26103500cc70056e008e65e1b020698186f00ade012ad7489979830819a067c81a468188d058d8076381a8802190023205483411020218d5c360079401b06845f004398117d00a86049b209128081b48e38811f403468098d00aea10a2f0252205a480a3a019f4573e6067cc771803da656924386b019128d8700630aad24c1eb68307403c1e01394211284254061d80f5181af38066b00bd6013344a79030f212c9c07a3816790062e04c562060812e20148e0411ea38c836490248e50464082440ef601c8f02a2895848049a009ae

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (19*i)) &&& 524287

private def growthGroup2Data : ℕ := 0xa54e933a44e8f3038cf8f77b416c02c808d303cd4f32ccbf314ce5b004100cd28b4090224c84f20c4123579c08c02cc08f17c066b06145ef15c2ab052c99d24fc40d203b034d02399314cc6a2e0cbd2b182c431102bc0d1033c091009a2d3

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (14*i)) &&& 16383

private def growthGroup3Data : ℕ := 0x80410800088f47220000f8d45908000d0502804200c057e200100c8542108000f0402002011405028000a120941850000e06030020114050280420130703a20000306030042014050280014137c3e120000f090488800080d04010040b291490800120502908001204040800210c06002020126d06003000e0402000280d0d0681002060d2c0200206e72b802020d0804010021208040200112012a84010030804208000d01040800804012704010030d0680a000d010288008040503010021208028200112b258890001104030100810020100c00120d06003000508020120005080301200050404020040b0604020040b3404042000fd300800220601009800005080280082060116081000c015400108120b05800030d290600810100810880800d9851002020f974b8080211984e002020f984c002020f

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (44*i)) &&& 17592186044415

private def growthGroup4Data : ℕ := 0x3c805010001bb8eea0000340a0140008172f5f901000f75af8810001d717a404003a6466402001e2930200010c6fad500010690d66900000eb2b020040222f55200101017aa9000807d843ac00003a0ca1200040c1c0d200020d8225888000605c0c82000342c15400801b174a2040013

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (45*i)) &&& 35184372088831

private def growthGroup5Data : ℕ := 0x240848042010d03a211005080490e8642880090f0402010010900df380a58c0100540a05004c000381a0d02a4400080582c0a848000c1a0902a20200d0581c0a8200430fef83f8021114a250cfa88080349e06048240108268181281004200a05029101014081ec100940018f4f00081022103a1d010430004808760209002109e004020500818020404080221000ce808240084002010400422069c0127062000340874020900210034d8e610c00380203022012003024d0e410c00380203032012003370cc521044024d2683390024030081178210804cc86331200240c0081176210804cb80628020221202812589000834b4082c81a00032b398ac0880434a729940220112008041a25000400e070420a000d5bad96a2500040924c24890201409128126008034080402090101318b5060010c0501c0e1683800130400c1000c40140608688011105684799e184004d2e090084810121501016034001808040200908120480402110202c020a0080482060533402002881a0702498054013018502820088180213008290006

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (54*i)) &&& 18014398509481983

private def growthGroup6Data : ℕ := 0x79b0d86c80000e7f153c20022109f3b5dac200036f11288911000ebb1acc48009032eb3187209000f6f2d4a48800436480603280100cb50e810880102ed23504220040b8fa9d4c504003e3a0400b010011b142198820081aa49d4d088020665a793c4200835949b4d980020d

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (54*i)) &&& 18014398509481983

private def growthGroup7Data : ℕ := 0x2a150803fd1810093ec24fa7d242010d00a080207360001cc863b198a018844dee05029f9021809bd422f47a214200c78bc6825c582001e010200418080a8366f35bcbb0c088079c4e06f99a0444038980627770421226964c2612c128403c0c01031b01084899840c0130823081430804c20504212272e2d818a04808849d12bb8ca8190103005cae471830031200b89c2e0060062409258464aa500030120902045c800061208c052285410141e0f1b40d382001e0d068301e604403c7237043644a008a0e46e086c114011455aae14ac380101eab55c2552700204064320603cc0880a349a42d1703880121409c4c2401230242311006360340818081e0f8781c010681408070f230020d

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (63*i)) &&& 9223372036854775807

private def growthGroup8Data : ℕ := 0x50988ae57214200ca057d8401428040d398a578ea840881ae10dad49d1801035b5690c6eb10200c

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (63*i)) &&& 9223372036854775807

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 392 ≤ i then 7 else
    if i < 258 then
      if i < 147 then
        if i < 19 then
          (growthGroup0 (i-1)) * 8 + 2
        else
          (growthGroup1 (i-19)) * 8 + 3
      else
        if i < 201 then
          (growthGroup2 (i-147)) * 8 + 4
        else
          ((let z := growthGroup3 (i-201); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 337 then
        if i < 278 then
          ((let z := growthGroup4 (i-258); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup5 (i-278); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 353 then
          ((let z := growthGroup6 (i-337); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 387 then
            ((let z := growthGroup7 (i-353); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup8 (i-387); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def matrixProgram : ℕ → ℕ → ℕ :=
  W402Shell.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := shellGrowthGuard matrixProgram growthWord 7 21 i j k E || localOK 9 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (shellGrowthGuard matrixProgram growthWord 7 21) db mask 9 21 i (rowActions i) = true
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
private theorem page1 : Segment 128 52 :=
  by decide +kernel

private theorem allRows (i : Fin 180) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (shellGrowthGuard matrixProgram growthWord 7 21) db mask witness encoded 9 21 i
  apply enhancedPairedRow_sound (shellGrowthGuard matrixProgram growthWord 7 21) db mask witness 9 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append page0 page1) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 9) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  shell_search_conclude (total := 180) (root := 179) G (connected a b) (by decide)
    distance cap floor ordinary atA atB near matrixProgram growthWord 7 db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64ShellCycles.ShellDistance9

namespace Erdos64ShellCycles

open SimpleGraph

theorem shell_far_complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (conn : G.Connected) (lower : 6 ≤ G.dist a b) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G := by
  by_cases far : 10 ≤ G.dist a b
  · exact long_mark_distance G conn far cap floor ordinary
  have possibilities : G.dist a b = 6 ∨ G.dist a b = 7 ∨ G.dist a b = 8 ∨ G.dist a b = 9 := by omega
  rcases possibilities with h | h | h | h
  · exact ShellDistance6.complete G conn h cap floor ordinary atA atB near
  · exact ShellDistance7.complete G conn h cap floor ordinary atA atB near
  · exact ShellDistance8.complete G conn h cap floor ordinary atA atB near
  · exact ShellDistance9.complete G conn h cap floor ordinary atA atB near

end Erdos64ShellCycles

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro V _ G _ a b conn lower cap floor ordinary atA atB near
  exact Erdos64ShellCycles.shell_far_complete G conn lower cap floor ordinary atA atB near
