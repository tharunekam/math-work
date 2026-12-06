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
# Distance five between the marked vertices

The finite cases use the degree bounds at the marked vertices and their neighbors. Every certificate checks all admissible extensions of its named graph.
-/

namespace W402Shell

open SimpleGraph

/- Any list of names shorter than the degree misses an actual neighbor.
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
      · exact Or.inl ((congrArg (fun v => G.Adj v (labelEmbedding p y)) eq).mp edge.symm)
      · exact Or.inr ((congrArg (fun v => G.Adj v (labelEmbedding p y)) eq).mp edge.symm)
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

namespace Erdos64ShellCycles.ShellDistance5

open SimpleGraph

private def blockLengthData : ℕ := 0x39600001a0f88c4f2196882555d3195d306161a88b0900009da09aaa6a231aa84546b1dba7c5dae50a58900004a158dc4d4b24514281db118f4066489d6e5900007cd1e43807d3595d85833b97b0b863997850900001f334bc806e1c1a674769fcf43345ab10715900000000804a4a83a87154a78c7350951d2128c48000020149c8b6292a5af243b0c5365f552922289900000000647d403f48c07b512b746a7dd06e809480000120d8dc8257259130e60a9540a745be8f67e900005d9fd48337a524b6c63fb1e647f29a01da33900000000ae844c4db06f939278604b5eab4f502b8000000003e4461785c8cf9648f8f4b32896666ec80000221cc4e692e8e056511d1d1ceb7ced5524e39000086b6244262c9f8c0ba2d8c8ba67361f566239000000002b264a2d5d6ba193fe68ec604c482c5480000454c4c2464826c803e4b158766a101653756900005da3e46e00d898e2241e224fa2316130ccb39348d84fd1b5655e93145298294b92b36c5d0a4e2a00002d445f300249b95a97150ecfafd573b334f5900006014082a8362cb9725f7134849c2eaad78b7900007aa3a0aa765324accf3ebc98eb8ba711390290000000092e16c425867636d6ca7a1725eb7d02780000288b06444254466e4b1b9f91845429c4a69f9000000009988e7897634c8314a2b95374a31655181602e0d82f11c5b2e8b444999649b55e73e7acbba0000dde0588c836d3db2956aa8ed9283c2d9764f900003cb5c9e9660944fedb281b99a9a7bc8275ed96248c5fc8629dc2902801f43c33c82414c82cd89a0000cca1200baa69dd3cea2e130a285721315cae900007c20964864f1c8d8904a9c95a8aa2c46957a900004e8ccd0a054b788a8686218985958206424c900002b1189a9c9a2fd329f22ad9a2941c08d48fd900004234cf42f169d1c29541a18bc422f150e50a9000000009159b4a74c474b60882e4573ec504f82800002a9dda627298c4d2a268c227a704e90904b8900000000538f465c988f657070bfeb67386c642e800002f1f1e074701845e483fc8450809e3253f37900000000232b55613622254140aedc922421275e80000171c8cc4e483b920e457a29e8cc9a1693071900000000526b461d2c6f8a87dc29372e4c1c3aa0800004c48cce284a911564127179184f3aa4878479000000006b3d9d4c9564688b6553be753c7eb35c800000000413951644b6363bfc45e3c4a1e3c94398000000002843624c4e7fb43a4da486643f283f1f80000128fcc63f499788e8549279cd521e948b2329000000005f666461714a75589390d52149525cbc80000000071b87267444948412d527a5fb296594180000000035767db4292634323d255a866a912f53800002d958fa696db75350364ebecaa47acb5e53c900000000268aa8afa56457c05b325d676c7db3238000000002b264a2d5d6ba193fe7160684c472c76800004d9486c5c452dc803e4b158766a101653756900005dad11f230d898e2241e224fa2316130ccb390000612f63e6826275481f248b05034193bd403b900000000a835437d8db86b4f9546e0463f4b3f5c800002812894a51208864470f0acca668f374eaa6900001620cd224199bd0a301aa30a4926052191349000034a60748a318d4b48951a966e231592cd23690000000022254140b6609a2421275e2e72664e8680000870b4f24c1698cdcf46c4ac563a249044a5f900000000324321343a90b730585e6830444a5e83800000a04c72f853c0d323f6198072961511ca61c900000000343e5f5d54aa916fa57cf5465092a5518000027285cd7523161309321a08e8a74a874441d9000000005af2c5ed7b4a996ac7282f3f1c2a6042800006aa6cb48a2e144f61f171d88c2c3cade6491900000000242c235480467baa1c233753243e1c24800003c14d64421015c98575db42904e2506c442f900003209c4c482f998fa7d77a5e17458ddc631e1900000000c8cf98f12a7a7ac6fd808a2bcaa69a2880000349f5345854c058026432b4fa9b6d465a09b900000000a066988bc4614c9b4e804a59264d4d95800000000e674313c90247dad81bf895b3b5074a180000521654cf694a692047118a472d0119b958a79000062144de6d2c228eccb2891934262d2766f1b900000000f89d77a43bd238954aa13b6c7f2936238000019a19067b2d8cd72824f3423ebc5a9d4f3029000000002b2942926c2d4266b88b9650697c93458000030118f03a150b4845116a086272563fdf329900000000364f6c2d414b9b8a4f9b557579393f38800000000292a396ac679cab5cec56281814f4252800005dda09c321e9d47440198c4b8b4550e4421c90000000052c1abb16c9c4a4b6e33264aa974eced800000000b670c34c712773e0aed2327a41f8cbf380000000053d17c287c9ad3277860b8df27826d1d80000000028687492fd973a464d4975a33e4349a9800000000436a6d4d4254677baf2d3544527e2b398000000005d60626a808a255d26426c68452d3d4f8000000000000ad41bd33a863b9cc8d2ca72a9e5f7000000003f469876331f32689b81412c203042978000044870726e2b0fcfaeda10d07422179b0b094900007798cca7b4088c68df3fced5703d771a252c90000abcc8d28934a8d00ca37ba5e29d40de971dc900007e191a85a7e314ec7b242d8d323727445a609000000007e39be6ab05a603f4349aaa860d2832480000000031381f2139577150478040611e7a87ea8a98260743d188371701c0d8490e05c284512b0b0a400d3411ec93540288903747424c780d8ad1f507a00009a8e0507f4ba8aa0d34e0e0afb287ed47836900000000aa6e8d435347961e7cb05b898ece524c8000000002d4a5c29323aab232d8899b8bc3e333c800004191d147a5eb3e40ffa2b2052731a258c0b19445ff35e974a4b850d0c2f876390a60d0aa0c91aa4bd322dc751a8411e4343e87d3f51d8457e74424a0000351a0e0241694d6c5d179e0b8a643481fe27900000000402a4a34904e3d3f743339411d306f64800000000eac95c772d427b6b243762518e7a8dfd80000665289248240a8644351aa046293997c70249000000002225518d243e786c2134353b836291eb8000000006f848dada7bb8b49689b2d3e8dd895fe8000045542386d4e3317cdb80099124b34af49e889000000003a6b707679542d357dba9c3151805481800004a434d67739afef43f121b9281f11888965e900000000538fa24e804948264d4f8abc7177323c800003b890a0ca2728914291d940e8a11ca892741900006f428a2c581dcd0a995626d1ee520254547f90000000092253991242232954d545e798bb73545800002f18920944b16d4cd3a1a6530902388c5239900000000ce234dc384d831856c588a76cb5153a78000000002c478468c8ef398a7d2459757c7f82448000090cbe64953296082791aac4f8b2323054ae7900000000a18b2839532b264b4421353da97d734880000000068a4ef1a236b4e2a2d546b358a2972958000084bc6463e27888884c3218cdcfd39ad9482a90dc5308c2d128390a83f2548f24cec2b9b680488a000000008f218354b3304949894e68402625525c800001f96c7642128e48e6634104eec7be52672c49000000009afa57cc54b3acbe49524129b1ec71258000000003775904c548e4633391c2c768bc697b3800000000d175756f212e7a78ca584e242d56393c8000000002131788250e2c94a1c246863b06f1c2280000501787a4736118a0872594132c887920565d900001885c941c18088504d290c488935dcae4765900005a211ab7e8529cfc752a442d1463fa2178f0900004ab75bfa61d9399aa590ba0e6c52399cd8979000000006e79843c455691ff281f2225841e3a388000000001f56431f5e4264725f5d46514cac7bc3800004bc9e0cde3ca213ea5521e4aa3b1f941388c9000054c507cae13928b4a01088c748750b6c383b900000000645d61efd4ea3d2a334d221c61b195cd80000950dc9c5a1a0e0b04e198e0c87430a095aba900000000b89b6479b94622255d1f22255372a66f800004217c669034aa616eb94364dc99130e88a8e9000000007e4655901c313e637d4975213652589c80000000093be23385d6457a1a2d3c1fbb5e7b3f2800002112ca693c1ec05467230fcf6321d91c442590000128a8623f3d955607d2d180f4f971682276690000e47464133afcd4ca863429922f03b3cd425d9000059988a6372594d64b0232e0f21d3bd68ef66900005f78a34887920a34d642a486238139e490ae9000034c8dc9d1169605c593321d30765b1f984b990000362c05e61180d064af83a68441d120f4bc5a900000000c71e211c3d61646138735088ce7b93ee81d1143bd1e73e92528f32d8943cc8e2b49d0e8b1a000056561b6a4201c35726d722920953c89ca4929000043bbe104d312b4e0390f1f1606549a399c5a900000000542d5258293a42ab232d7e91b8ca363380000349cc9e923d2d5770a79cb56824351f5349c90000611c92297560a0663940de76022401388e83900004627d6652331c50c9555bbd8f1a188bc5c25900001f094b4341fa9d75301b8d8a09e118dcb890900000000842b337b674024292f59952436706421800001a0f486634aa2e301b100c4825731a4200b49

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (164*i)) &&& 23384026197294446691258957323460528314494920687615

private def blockStartData : ℕ := 0x54edda9d49513429c7bd2eb7a3e37456de877f505539fc8f3d3de754f4e3999b83b34c4a65724c45a978b12d4fe52c449a2191d0d2036e3c7cc71bb8d62b16b2e264b4409285e9f0908a0c0640f0f80c06ff859fb8c3ee247cddaf7351ebf63ce1679146f060ddd293b48475e20e9f2dd076b9a9b72a96e1e39c02bb7a276e5dcdb005b24135dc06ae9cd3c49a40db42ff67734cd98997db32856640e4c659d88e1b0da660decbeb8d78bdae76a5c0deb6429684f2c7fd581c0addc95891aa9c25482ca72214b12a8e125099e9f5553b45271224d7a699fbd315f25c1a49e2e907451b62a2f864543688a110a1fa08be402fc7ef64f8ee1e2463a89873378e42d9c0e03751a6d3f0d6199a1d8336e864f4cc6c9185ef2f6485d588b6a21656b2bcc455040a76e148e6280c24dc2c98cb928cc240d8467dc8a0010e0720e423ff9079780e80c1c5303730869bb8cc8b18a462f9ec5c340af8015422280e84c8408f24101861df8836930632f0ba8a15a1c23aa03b6f065e80b4bc11b481a690243202edc037d00000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (19*i)) &&& 524287

private def blockData : ℕ := 0x1a87c85f1718000d43f2f8f8c000d44e89c85e298003517a27c5f89cb7000dc5f89ed4801785e3001a42f44e89e85ef003485f8bd17883002b0bd600d217e2f45ec2f58069fe0171a014fc802a2603400039fa004000762c0090b2401d8b00200039f70014c0d4b48802011002858480410e00400073ea0021100a8700a1834b815cf60004608060817b81400039f2004fe02a530d000044a805cf600045f804000117e01000047a80400039ee0052d110047a80400008be80298dd44512d044013d81915d1600045e8076163000089300a233400004d18cb00004f851925b88802790319600009b82e9300022ec0319600009e40c6485e09009b8328000448805d378a0000139000013a112d044013b81000013505d1600045c80400004ee050b0120135063000088f00ce3d6512d044013a8131550a85809009983180004662a94d8cb00004c848c92dc440139818cb00004c414658000273031921782402620ca0001198bcaa932473c1800159d68acc80004e511795526489d232f00005649d23242fc1201599d232f0000564e9bcb9aa9365cf06000567485802402b26cc80004e5ef2beaa4d9d2324b711004d60632c0001321749800115a018cb00004d6063242f04804c865000088300c66624f4d54000009e2e8b00023242c04804f18c00022040317b312648000029246496e220099c0c658000268ba4c0008cc65800026703192178240268ca0001198d0cfbd9893a7469ba88bdaa989365b4ba291925b8880263028cb00004c60489cd00001361000013b048c92dc44013081465800026103aa6f5400002643a25a088027e0ba2c0008a100800009f8318000477018bd59d30000159d12d01100565bba7bd98dd00001398c90bc12013912d044013b0400002760a2f6874367242f04804e7496808802b3a9900009cd23433ef6859d11925b888026e0a32c0001370595154a69cf0c000a4e85488bdaad73c300029200001491a0000149468e85ed533ae78600052741ef6bea896b475030002926bbe8e85ed7d553a73c60004e7406aa874d464e7a17b240273192178240272056755424b5ae7830002b274c60004e4536864d9d550d3a12d044013c5d1600046758c000233152a681a8bca9d68dd6d7a85bca9dd9850858090098a02e8b000220c02282c600011640624e474d00001388154915215d26000440806500008ae0288bc939124000026f0200001490000028e08000050e05d2600047f0142c0240287032800045501a4685e49c8b3a00002720a15d260004650b00900a140ca0001198bca9939164d42c02402920000272ab9e0c000ae3a9290b2401d410034a228000407e0056379532722c8000029285809009c9b000074a1600900ab090b090084a0ef2cea64e4690000029285809009c885802402a880007488584804250779532723014e000014942c04804e5a1600900ac800074a1600900ae3a42c240212f3a963d0000029285809009ceb9e0c000ac800074a1600900aa2c4a964194476a0dffe3a48584804260752ada000005250b012013960001d285802402b2c4a964194476a0dffe3a4858480424ea5d1589000005250b01201396b9e0c000acb1aa5906511d2837ff8e538010000e96354b20ca23a506fff1d242c24021332a92cd216012014900001396d8d52c83288e941bffc74a164803a40001091a9742c2400000a4a16024027200001d2a58c4831a98e942c24021292a920dd0000139022ba4c0008ca16012014106500008cc532a748c92df110056750b00900a70d2324a1abe2b00a70aae7830002b8eb3a46496f88802a4242c9007492d28000425634ca00000a4d2324b7888029285802402b2d80003a50b0048057121612010941d9d3688580480526919250d5f1580525cf060005674d42c90074800021234d01ad8000052691925bc44014930000e97a42c240212f3a663d68000052691925bc4401496c0001d2c6a964194474a0dffe3a4858480426054c59a00000a4d2324b788802926c0003a58d52c83288e941bffc7490b09008495b5316120000052691925bc44014900001d252c62418d4c74a161201098153106e800009caa464943578ac02760ba4c0008cca0001198a4568ddd6a8200014944d22eb1eb6eea16a6934c60000149673c3000292e786000525cf0c000a4a1b4332a6919dd46542c04804c4108a8aa534e7860005275a4c80004e5117b795448e786000524000029200000a490b00900a4a6400027348d0bdbcaa67473c60004e74000119d044aaa9d3473c60004e400004e4000119000013910b012013912f2e2aaa5968e78c0009ce8000119d2a8f554da68e78c0009c800009c8000119000013921602402720000272f7977554ccb4e78c0009cea160240272d0d5533e126c6496e22009cee800023203a5550e9bb4a728b89053400004e400004e4000013a12522f6f24094e980000ace8d4b4440119d2a000084480257b7920480000264273c1800159dd68ef6f2415d900000293bac6a964194474a0dffe3a40003a58d52c83288e941bffc748e37b792058ce800004e4db5bad7bdaaa5a4919084116869155534b232109c9ba04555352c8c842726e8d4b4440119d6857b554d4b23210822520000293a73c1800159d0b8c7bdaaa6a591908431d73d800115815850000718c008986d28a29d160004520498c680001261000009182745800113814b4220091828cd000025225a044014942c0240288eaaf78ad94f0000293a00004a468212f2075b29e00005274682f203494d8000159d1a0001d3a000014924b0af2009d01e614680279853406bdecc6a72a700002b329b00002b20000149085802402b2d0d0bd982741d1600046512aa346a00004679445216554d000002689cf6000465cf180013973c60004e5cf42c64804e48d732ba00000272000046400004e400004e50b01201394d73657741ba85809009c9655df4d039e3000272e78c0009cb9e858c9009c96e655dc91ad73d0b192013942c04804e75a859200e9d000084a4736e655dd935a312a5906511da837ff8e92164803a58d52c83288e941bffc74e8000424736e655dcfe9d1a73d80011973c60004e4869566d3469a434ab269ba2dc2800070e400a5a22008dc09f8152119f437941148c0002360a62119f4680001290000097092d088025c28c0002320c4233e9a00001292a96811005084000119d49487bc84672400001221000005252d02200a6200008c8000051100000a62858048051151ef2119c9d12d02200a4b750b00900a49af21a119d96800004a5a9681100525a78356800004a5a00008ca160120149d3c0ab408c0002343130a341180004586255468d0000233ba90f2aa68000013900002320000272000027285809009c9ef2ee5491a00004650b004805677433af2ee559d34968880232cc52b03a68114468450d000008f090b04804784d2f290848d12d044013c5a96aaa25e5212937410b00900a4b42f2e6aaa25e5210442900001494b40440159d6a1600900aca7185797355512f290863a085809009cb455544bca4232726c64c000149d04bcafaaa89794846431119180002b3a35a21e75e57d5544bca423228e83423a6868025e5211d191a12d04401396ad54ecbca423a726e8968110052752f2eeaa765e5211d0c5ba000005252d01100564d22e65e5dd54ecbca423a28e9cf600046d01b4140003806004240a8ceb5a1ab0a6428e0ae8b00023580b60a4433ad68d000024902000012b81000024280ba2c0008d20200004990142c090090a028675ad3400009540928858048050604228c2a5a440101300519d6b41cf060005676900004a74ad04000298a272d9d6890e7830002b3b48000252da0800052672f259d6991cf0600056750b00480565b410000a4c65e133ad33b29e00005274000091e023569050aceb44a53c0000a480000524000091a020000028890b00900a22000014950a159d689d00002523485804805242a285675a65b29e00005274000094868a159d690196873c3000298ea858048050844b4ac690a748cac2324aea073c1800159dd7503000288e9118eafa1cf0600056750b00480565d40c000a4ebe3e12b93a374d22322beb46ea1601201490000e96354b20ca23a506fff1c6f80090b090084b92b9668000005240000292e7860005250b00900a4800074b1aa5906511d2837ff8e37400485848042684ae59ba1cf0c000a4e9aaa22b946839e180014900000a48000014942c02402920000149a45728dd0e78600052750b00900a4ec7c572825a1cf0c000a4e98952c83288ed41bffc71aa002d0000848ab2a5360000567400009783ba0001d2c4a964194476a0dffe3a58952c83288ed41bffc748e2c656dd1a2ba2c0008820242c0900968289851a10b012013616aca498537473c3000293a0000273a10579713048000029239e180014900000a4800009c800005248580480524a15e5c4c13bbba0779857d3400004e400004e5cf1800139000013903dede4c2bb2d1bd6254b20ca23b506fff1d224a615b4d1ca42c0900970bcaa8d39e3000273ba08f2aa69cf18001390000139000013910b01201391ef6f2549039e0c000aceee9520b42f6f25590e7830002b3ba42c0120159d1685ede4aabd21cf06000567750b00480565a3a17b792a514839e0c000ace9ba89a17b792aae51ced29cae8b00022502a2a24d46800012a1d412e924d4d0dd6a480004a50f7971264800000292000014900000527524000252fa1797126ce80001296da6a4a4e174d1ba2480004a51e4d5f4d0dd49893d1add1a729594932469b0d46959493576469b0d0000253aa656524d5e93421604804b85d160004679512923a37510b0120139692aa524493473c3000293bba4c80004e51171552922c873c3000292000014900000a480000524858048052532000139a45c554a48b3aa885809009cb455529230ac9b3800013939e1800149dd08f695529230b4b473c60004e7485809009cb455514a48c2d26834000109529232048d1ca715199d4340000234242c12011a10000454169767d1ba88580900990e92ad44bb3926e8000009ceeb482b9a897676400001490000013900000a48000052485804805240000292a15cd44bb3b3a0dd085512f0ccec9ba00004640001d2d22ea25d9d8d934373a33e86800008c8000233aa84bba33923412400046748f3b2ee8cec9a1b25dd19ca191a0a8db59f4340000233a10655b59c91ba688adaceae486b9ec0008f83e2ae15282a3ad23686b9ec0008e8200008e82000046a048582402350200008c602f30b48c48dd5cf180013616518aa2ba2c0008d829150f5330b48cc9a0000268c64e7ec000990c65800026428cb00004c418cb00004cc1749800119063242f04804cc18cb00004dc14c5e54cc2d2352000013973c60004f1000013c4000027c200002620ba2c0008b8242c04804c410000135066fa15330b48d4eb9e3000268aad3a2c0008c8f555330b48d49b1939fb00027319600009ca32c0001393a4c0008c8f79555330b48dcb75465800027319600009b0ba4c00088828c90bc12013618cb00004f85f155532c49a0000272000009cba2c0008c90b012013900001397bdbcaaa996a40000273a8cb00004e632c00013974980011946485e09009cc658000272f9f7b7955532dcee83d4cb69ba0e8b00022426aaa99424d39e3000273a3a2c0008cb5eaaa64c9346e9d318001391315553264b62e7f0002331800046518000465142e1201197aaa98b24d48a42c12011904705f0ca1b4a0115fe1946e800012610000012e1786534000094e9542c0240292d5865148000253a502000292d4c66436a1600900ac842c120119d6b4244333e821609008c8000029200000a492d02200a48f1930cce4e834b4368d68274b4369ba1e2e1b46b5220002523fc5c369a0b2f170c48d73d800113813851e17c1a868116c5745800112810c2a3c1a8d000004b8400009482e8b000232a50000252f06a6800002722ad50b2401d9a00e80004252106a000004e400000a480000288a164803b2c014b408802920000149000084d020d7400001391a859200e9d041ab6b418952c83288ed41bffc7490b2401d2c6a964194474a0dffe3a74419fea5360000567468d4fc6833f275cf1800139d029083d341d16000464d2907a3740669483d3400004e468d7b792906cb9e0c000ace8d42c240212af6f2620df299d30000159d0c4a964194476a0dffe3a4859200e96354b20ca23a506fff1d217b793106f87fce83a2c0008cb4c4a49c1be5234d04e989493837ca4d000004e44b411004e4d7b7931292706f8229d30000159d1a34000212917b7931292706f823a1be62522e0df291a6a34910d06f8486800008c84b44401190000464252421a0df291bba03554329210d06f822683421a0df15990d12d110046410000e17006453c3411427e34000025c225a11004b84f9a25a11004a4e786000511575000044c16569038000025273d2d0e200a4a5a04401494b44401194b4088029200001445286ac0ac02929681100524a3d0c7dd000009492d11004652d02200a4b5286ac0ac02923cd915a0e7860005274000119d2160120149d0aba81cf4b4388029296811005252d11004652d02200a49286ac0ac029296811005245a18eae4e800004a5a968880232d6254b20ca23b506fff1d29681100524e3405683caa8d06847955340000027221602402727bdbc9525a528296a1a35d11a52452c91a0000092200004a4858120129694914b24d0e7860005277400008ce90a52452c968348a5e8d0d11a452f4d0858240232d2574bd0d39e60004a77422caca2ba5b234e79800129000025200004a48581201292caca2ba5b26873c3000293a42c0240293b2f2daaa86564e01f1ed5d2d189f45ae7e0004260661442c90073c802c690a74995841b016c1770559c1ae7a179201088142c240211020000e770058d411653a4eec20c80a161201064050b090086a0283c35cfc00083c0800041e04b150b2401cea00b1a429d2656105c0400020b808000433011c6b9e85e48041a050b09008340800039cc0163504594e93bb082a0200004a4142c24020a80a1612010c404b365184d0bf0900a23092800051194e1142fc240288aba92a1612010581634853a40cac2820800041604456269461373d0bfc900a4c24e7ae00052653845cf42ff240292e7860005240000292e786000525cf634853a43cac292e7a179201048173d8d214e90f2b0a4b9f8001048173c300029235cc5d0e786000525cf634853a43cac292e7a1792010973d8d214e90f2b0a4b9f80010973c30002932586568085848040a058d214e9032b0a4800040a0751dd5a0156a6d0a466a0000acc2728a16f0900ace8e7a179201008173d8d214e90f2b0a4b9f800100814132da37633a0000a4c2728a17e120149d1cf42f24021e0b9ec690a7487958525cfc0008782836857d6c67400014984e5142fc240293a39e85e480424e7e00042506d0a5ad0dd42c24021200010935f5680d1342fe919a80002b309ca285bc2402b3a39e85e480424e7e0004260b2da17c9d095d0c000828208acc7ea348450bc240258c22c6a08b29d39dd84b17450bc90084908a1784804b864f53427e493a600002b3a000012458d214e90cac248ba18001090000094b5e5b54d09fd206b1a429d2032b0aca16120109634853a40656159000084ebd33eeedaa684ff9d0e86000425ba14ff46e9ae8a179201090cd53430a7ec9a0000272000009ceba285e48042435e5b54d0c29ff20690b090084e80004275899f796d53430a7e23a007decff4680d7aaa17b3f64d0000723802f14858480405017b63506800010d050b2401c8a00b1a429d265610381000081c080004030118380632434c500007218020000858242c240212527210700c748d84a80004e774959400009082c690a74832b09ceb1692864e420e018c44d84a80004e400004e400004e400004e400004e58d214e906561390000252c690a74832b09c800009cadd5b5250c9c841c031a88109d00009ceb1a429d2032b0accd00004e776919b756d494327210700c6e3a109d00009ccc40004e668000273af9b95756f5f49272063a000004a49492720eec9a02ad3a493907664d424a000149dd0000094800009ca5c5bd249c83b72d84a80004e7746ba493907657a4d845cf42fc90094ec22e7a17e4804a74d6b549c83a123508b9ec6a08b29d3fdd84a58d214e90cac25308b9ec6a08b29d3fdd84a58d214e90cac25231a429d219584a4c690a74865612961d2c9c83a326a1173d0bf24025200004a61173d0bf24025200004a74000025200002525716f4b2720e9c8845cf63504594e9feec252c690a748656129845cf63504594e9feec252c690a74865612900000a48c690a74865612931a429d219584a4ae2de964e41d39dd410b090081c0a3f506b610001090cc7ea1a00004658d214e9195846610001091a624cfc91ac690a7499584274ae87fa0d73d8d411653a7eec212e7a17920109243c1ba1fb21a0000387c0152c62418d4c762c00a1612010d05298c8341a00003874012963120c6a63b120050b0900858298c83435cf300025434a52c62418d4c761c00c6035a848366a6424100008486320d1bb08b00009ceb9e3000273a6eb4d0b190126800009cc22c0002720000272e78c0009c800009ce800002720000272342c6404b4109b00009cba63000272ace00004e768f42c64048214600013975060004e5480001399d300001599c5ed0b190320428c000272ea0c0009cd200004e674c00005667ed2858c819d847000094eee9bad240a3611c00025200004a40000948000129d0000094800012934a41a6b6212c00025322000252aeecf529069b109e0001299900012994f000029329e000052653c0000a4c9f432a94819d6c42780004a6640004a653c0000a4ca7800014996a5a22025a10960001299100012900000a480000526e8e552d11053b50ac48d04514476acdffe380c010000e030058d1a08a288e959bffc7018021828d0a12cc6a6380c017363271f241a0001098173f00021302c48d04514476acdffe3804010000e010058d1a08a288e959bffc70080200010040468509663531c02009b1938f921a39e60004841114c50000ec40562a4d8c9c7c91a39e60004a40000948000121040003af014b422009082000025209d2b1938fb2682a00004a5cfc00084a5a0440144753d2dd40e786000525cf300025200010973d2d0e200a4b9e18001444e5ccb7dd0d0000425cf0c000a492b6ed1ad0d00001291dbb1eb412d02200a49a76eeec64a53600005674d349f9b6eeec6ce9a0001d2968440129329b3a8d1cf3000253a0001cf80894d69468d000012973f00021a0e928b4a68000013939e60004a4000212e78c0009c92b72b5a000002720000252e7e000427400004e499b72b44eb9e6000488494000102813284651a68e918001296bbd2d0a312680000272e78c0009c8e91800129000009cbded2d0a3321cf1800139375cfc00084a5a02200ac80001293cf42f696851a9d3436346d1a0968440124454a31068d0d13918834d0d025a3101234019696892d1882934342ded2d125a310721ee8c14b189061e6a6565ee8454b189061e6a656740000252d38685ed2d125a31008eb1234114511dab37ff8e9e010000e9e0163468228a23a566fff1d3c03ca34284b31a98e96e8a0d12d110044844ace8a1ba027cbc9ba123400009484b422009487aaa5979374a4d1a9681100524000109d0de5552cbc9ba72d00001d26b5ba396868000023234284b31a98e904a49ba393235cfc0008783e280003a08048fd41a28a74300021a0938fd434000044c13a180010b052d110044c1698933f246812d044013e165e552c62418d4c749c0088353439e1800149dd0000e9000009ca4d7c1e839e180014900000a480000524000392052d02200a4800004f1a0d7c1ee873c3000293a0001d2000013935f06b449a340000149000084e92b2abe0d699dd35a1360d1b4d0000139232c00013946580002728c92dc4401390f5e41a312dd1a0db0651a687430002042d0b07a1a05410b07a3473c60004e740001d2000025293533b0b06c9ba0d142c1a312349691004385ca8cca0d25026c333686800023884b444011c4b0ccda34096822009cee8433369a04b411004e4d30ccc8c49a0b0d0acc486837421a159891a06b5333268340000424108ccc84869a00001093311908ccc948d106c52830e1e017d80511035b14e8c387804261f8f92034000386804859200e1a010001cf9002d957930fc7e9035cf20d8ad4188683a28e0abc150b2401c2c022206b629d1870b00a4b2af261f8fd20d73c881ad8add18858285848042c142c24020280800070900a50d5958040501000085a0241b14a0c3848048700cabc987e3fc86b9e41b15a83109040002120800040301000042b0142c90070700a5a440100c04440d6c53a30e0e011989380655e4c3f1f311ae791035b15ba3107050b09008382858480401010000e0a014a1ab2b008020200010a40441b14a0c382804aa686624e01957930fc7dc4d9461342fc240288c24a0001446538450bf0900a22aeeb4a858480414100008283ca94b6a9a1989380655e4c3f1f914a309b9e440d6c57ee8c5261273c83629750629329c22e791035b15fba314973c836283506292000014973c836283506288b9e41b141a8314a173c881ad8add188182e7a4836b141ec31445cf20d8ad4188182e7906c506a0c51868b6d5343312700cabc987e3f23ba1cf20d8a0d418a4b9e41b141a8314973c881ad8add1884b9e920dac507b0c525cf20d8ad41884b9e41b141a831498adb54d0cc49c34032af261f8fd8b40aa1612010900002123b6a9a198938068655e4c3f1fb1466a0000acc2728a16f0900ace8e7906c506a0c525cf2206b62b746214273c8362b5062142e7906c506a0c526096d494327210700d0c6a3b19d0000526139450bf0900a4e9cf20d8a0d418a4b9e440d6c56e8c424e7906c56a0c425076d494327210700d0c6b4e2d04b40880292858480427400021276d494327210700cec6a2d0d4b40880292858480427400021276d494327210700c6bea2d0340b6a4a19390838064635f716c67400014984e5142fc240293a1cf2206b62b746212e7906c56a0c425036d494327210700c8c6be9722d216120105810000ebc05286acac020b02982906c52830ebc048f068000082202859200eb404440d6c53a30e91c3485848040e040003a5286acac020702000109106c52830eac04b1b09500009b092b2d2e98a94356560102813c534736124b691004e52d04401394b411004e52d044013614b411004e52d0440131050b090080c0896822009e8249da2a12a00013900001390000139000013210000139d000013e14a1ab2b00804080000276086d1774d84e80004e534000139d41ed15f744b411004e52d04401394b411004e50b090084824e454d696822009c92d044013942c240212d25a088027291c0a9a04a1ab2b00849a1725377496822009ca16120109040ad1cb4000014900000a4c24a00014925a0880272858480424142cbb472274354a1ab2b00848296a6c24a000149dd216120109000009a21e6d12f5092800052400002920000149d216120109000009c81b44bdd84a80004e77402ae97a6ee909d00009ca68000272435c2ba59200000a4800005261250000a4909d00009ca680002725365dc2ba5b3a375286acac021201429ba690b090084800004e481b428d0000052509280005240000149216120109000009c941cbb428274242a164803850111035b14e8c385012c6ada0d73c83629a8311906450000e0c040002070220d8a5061c180a541c031ab321ae7906c5350622e0800022e0800070203ca00010281106c52830e0404a4e420e018d5b91ba92b9e41b143506273acae7906c50d4189cba241b14d4188a83b1200045414bc9c841c031ab726800009cc6580002731939e41b15b50627319600009cc6580002731939e41b15b506272e9106c535062260c6580002732200044c14c5e49c841c031ab08a720000272e7906c50d4189c800009c800009cb9e41b143506272e8906c535062220e800009cc480011105f4291589dd34e8906c53506232448001197aaa45624d8c9cf20d8ada831398cb00004e632c0001398c9cf20d8ada8313974883629a83119465800027322000466314930ac49ba1d120d8a6a0c46512000467524aab126c229435795804a76114a1abcac0253ad6be2b2068d422e7a4881b56c57fe312973c83628d41894c22e7a4881b56c57fe312973c83628d418949cf20d8a350625273c83628d41894b969d590093473c83628d4189480001297ba302254b60ca23b506ffff252f746044a96c194476a0dfffe4a4f746044a96c194476a0dfffe4a5cf8c1891ac8a288ed41bfffc94a2d79754eac8148422e7a4881b56c57fe3129845286af2b0094bdd0891aa4306511d2b37fff9297ba112354860ca23a566ffff2527ba112354860ca23a566ffff252e7c22c68d04514474acdfffe4a507cebcbaa75640e740001d2000084906c52830e94ccada1bbbbbad4f6656d1a00004a40000948000129000025200004a5a00004a5ea999589374ab6440004a524000252d83d5332b1200000a4a53c0000a4a53c0000a4cc800094a680004a529e000052611a154ccacceb253c0000a4cc800094a680004a529e00005265eaa9999599680000149910001299200012900000525b46aa99995a9d73c8362b506202088ac4a964194476a0dffe3912004859200ed058d52c83288e941bffc7224008881ad8a7461da093f506b9e440d6c56e8c43850b0900870b12a4106511dab37ff8e438010000eb058d52083288e959bffc721c0088362941875828fd434253a041b15a8310a14100021429c7ea348450bc240252744881ad8add18830c229435795804a5142d24020c327a93fd37400002527408362b50621296844012941000212d527faa4000052654c0000a4908a1784804a4e891035b15ba3109845286af2b0094a285a4804266d9d79527ece87408362b50621282000427429fe8d34e891035b15ba31092285a4804265aa614fc934c4a904194476acdffe38f20046354820ca23a566fff1c790024c67fa0d25a22008cb520e018cfd90d003d2d270700c67fc8d00d552d270700c67e226ca78000149d346a6d54b49c1c0319f88b653c0000a4e9d04a1abb580464e821749008cad54b49c1c03db19f98b41d00a3680589883a0352d4400f3100400071ac009880b0e028655e4c41640da4141814e8140003832005840a98e6d8cabc9883c834000213808000400804000206c020001c1700296910040d80400010be014c3425a110048101000087e0330a08290b8d096844012f81000087a0200004a204000097c0a429734a5000024f029681100514128b228c29e2111800056755d5410002524b408000a30a67254dd12d011005676810001499cec9d2111800056742810001499cdc9d211180005674a0800129da040005119cbc9d2111800056752d01100565b408000a4c64e16e9089800052752d02200a4b751d1529b00002b3a000014925a02200ac8000427550cd74d1088c0002b3a00004a7400007c9cd74282445ea58c48366a64260f52c6241b3532127a54b68c4836f4c7c80000525ea58c4834d4c7c866ba1013b29e000052761130000a4e800009982c4a964194476a0dffe3a5a0000f69005e280a94f00002920000149844c0002920000149d00001396254b20ca23b506fff1d200000a480003e47190374844c000293bab12a5906511da837ff8e2480131aa5906511d2837ff8e2480152c62418d4c71240080007b280227ea8446000159d361430000a4a810001445318c7fba6eb426c01feb412d02200a4800042774389fe88446000159d25a02200ac800040101d2c2713f27653c0000a4ec226000149d0a40c4b31a98e91e0ed529e0000524000029308980005240000293a148189663531d20631dee84b411004e5a363535089800052777531000253a4c5cdb3192422600014900000a4800005240000292988001294b408802920000149522e6d98c9d36d4b4880212000027269e573716cc6cb425a11004b85ca8cca3611600013212532827b329b08b00009c800009c800004e496822009c87bdb96624211180005675ad00007ca4742f6e5999211180005674c4a964194476a0dffe3a4c6a964194474a0dffe3a40001f23a17b72cc7f4eb496822009c8f52cda6c22c000273a0f4cccc849a000021f02e2c8a5c694a00004941114628f37775000042400004e5a312429da65610981db280000292000014900000a230898000511000041301000013a100000531189214ed32b084d0ed977761130000a480002120000273a312429da6561093b8b6d6ee80002120000272d189214ed32b0849db4aeb761130000a4e8000212189214ed32b084ab657d6ee800021268837453400004e400004e6116000139000042400001390770e9ad422c000273a00004a5ac6a964194474a0dffe3a40001f2f2b2a6a116000139dd0a58c4831a98e90000f927ea6e80001090199468651b1a8d6800021200004a5a312429da65610983a7a46324d000009cc22c0002720000848000129000009c8c490a769958424ee29e918d942230000ace800004e4d0b2ee29e918e96db6680002724e4c6a964194474a0dfff909d52e5dc53d2319673a698d52c83288e941bffc74858d6746d8a08eac9a0d05143ab268692d2b950400083824e948c7564646800012c400009480000950a08001094b422009509aa69e5231d59393400009492d02200a4b756eea69e5231d590446a880004a746ba336eea69e5231d590c775a820004252d0880252d312918eac948d06d644a9a798948c7564113740b29190eeac948dd10400084b4a4642bab252346eda9a7948c8575641134052c62418d4c7758029d5908090d6c52a5b46241b7a63e54b189063531d3152c6241a6a63e40003e44a49bab2105234c5b1400074b80296910042c13e0b19d6b41ba9948400040414f675ad0d0000451000022424b4440112142000212f312cceb4c8d000011925a0880272000109690d534f312cceb5c9a084000427c3b3ad121ad027cc4b43b3ad523421000109f0aceb448680000425a46989685675aa468000042400004a74d514f312d0aceb42268075675a241a054a11f1d59d6a90d1a0000464489693847c75675a111a312a5906511da837ff8e931aa5906511d2837ff8e90423e3ab3ad1ff21af850000e7d004282cc1a000021d0290b10a45c3400004360400011381000045e04614b8d6a00008940822a8ba29e69bba9900022303b310001345316ca00000292000014900000a4a640008840e800005266200027316cba6aa6c745375b000013969a44ba74d69a1a427674d3400001390d00001392b476742446460000ace8000013900000a4903a38f68ece94ec658000273a0000252c4a964194476a0dffe3a5a0000f9794053632c0001390000139680001296254b20ca23b506fff1d2000013900007c8d9a06b4dd58952c83288ed41bffc7498d52c83288e941bffc759802a58c4831a98eb30040003e78049fa9a69b320001394c40004e53eccff40000052400000a4cc80004e75310001397b33fdd0000084ee8713fd3632c000139dd0a40c4b31a98e91e0ed4d8cb00004e400004e400004e74290312cc6a63a416677ad0d397968784635a46111a7ba91000233a4fa4a197968784635a46513409521e1199691a90dd68274bcb43c2332d23088d00002520000252d1aaa865e5a1e1199691944d1ad680003e526f2aa865e5a1e11996919c5a0000428597561e1191691a90d6800023269cbcb43c2322d23088d34dd11a92865e5a1e1191691944d000004e400001390000139d1af292865e5a1e11916919c40000052740001190000094ee80007cbc7433ef292865e5a1e1191691ac74680001f3030f08ccc8b48dc86b41199d69189068000212692d4400f98ceb48c4869a230001095f9795675a46a468d0ad8546c1a00004160410a00010c81d86800008f824aca116c50000f420148c6800008e8200004a4000091080000970a5a11004884000094800079f008668dd4840009229681100525b37b35094f000029329e00005253100025329a5b84401494a780001499459ae800008ce92d0880253a0c6a346b5114159468dd4840009489eaca680000139000013948400094e8f7aadad00001196254b20ca23b506fff1cea0098d52c83288e941bffc73a802ca0001e44020fd46869a9c7ea68000009c92d0440139000009cebd3fd4e980000acea5a08802723758d52083288e959bffc7498d52c83288e941bffc74e80007cb45e9fee800009c869ac4a964194476a0dffe3a52d4400f99abd3f2827611c000253a000109052c62418d4c735802881468e92963120d9a99099254b68c4836f4c7ca963120c6a63a64a58c4834d4c7c80007c8a4a12024d00cce2a1a6a0d30e3a35a680003ff0115330e249ba1ba00001392659d4cc38b2dd032cc42389234e5ae8a0d1a0eba28680000464db30e9a3434ae922a661d0934000004e4000027296822009c800009c859d4cc3a32d18952c83288ed41bffc7498d52c83288e941bffc74e8a998743f64d464c000149d12d02200a49a3675330e87f4b425336a8340ecdaa1ba0d30dba374d4a320004a496a9986d24d68243a36e83400010912d220084821e01d1b590d096844012968c843c03a36d234684da5908780746de4d0000027225a0880272b7b4b210f00e8da2212d04401398446000159d6800012912d220084e9a342f696421e01d1b4c74c85634853a59583c7011c15705714627d035a140000fb81634853a59583c5010000f14040003d5012e2d88c4ec8374634853a4656119040003ea064550f00e2d88c4fc868448001150494c527938780716c4627111a11200044c10000258b1a429d219584b100002420bd549c3c038b62313989a3e03000149dd000046400010281312f2aa4e1e01c5b1189d443e0300014900000a4800005258d214e9032b0a48000232000080c0a897955270f00e2d88c4ea3a1ba4e461e01c5b1189cc4686e80002320000f915527230f00e2d88c4ea26806b757d549c8c3c038b62313b8b4000005275c5549c8b2cdd600008c80002127aaa9391277400004643e49c5e8d02332868653941da86be0c0004a740000224230c89de8d7c180009480001296800008c869a44ec934d7c06000293a000027235c2be9a44ed9000001497c060002920000149d0000139000001491a3955f4d2277ce8d055cef437407c95573b246834c27651a1a340000464654eca091a098d41a3744d0700c648680000464000119634853a46561196988380636468c690a748cac2326eb40003e454cc41c031d26800008c8c690a74832b09cb1a429d20cac272634853a59583e400004e45c54cc41c031f2d18d214e96560fe1e5f149fa81add190fd41a000084b1a429d2656109000084921a00fc90d0a9ac92d0d007ec8d000004a58d214e90cac25200001299512d0d007f49a0d92d0d00ec7f48dd1a0ea25a1a01d8ff93414b189063531dd40288140d252963120c6a63b98040003e43a3890120dd000010935ba3890121a0000233b04000848cb2ce8e240c8d00001190000253b040008496a659d1c482934038e8e2c640c834090f00e8e2c641c869a1cbcb43c23aba3193900fb88da85f851282a660680007cc080007f40896a2007f4080003e3019834b140003e2046144dc34000046410000f90000442052d11004641171a12d044013e10000f972a8a19ba000023a0a5a04401444aea2c1f00c00056775420004669000014926325743e03000149dd000004e45015a3e03000149d68aa71fa87c060002920000149000005244b408802920000149a63f5d1f018000a4e92d02200a4eeae3fd6800008c9ba450a68f80c000527532000465a6fb6af28243e0300014900000a4ea640008c800002927d1b6af28674052c62418d4c749009205340000f70494ad0a1a00003e4543428dd00001196e953ceb4126814b189063531d04025a0834689688802342a546650d12d08802520001fd02d06651a7c0c0004f1d741369e7598934f8180009c800009c800009c92d044013916f2be9e759a91f00c000567775f330001394b4044015914d9f795f4f3acdceb496822009c8b4f3b2eccc9a00007c80ccc9a1aca4b51003d848cea0680d9d41ba5426c241b3921a00008c800011925a22008c965e5a120d9e91ba16120dd99d90df141c2cc0d00003e645135d541a00007d8200010705452baa8680000f0813288a1d546e800020609ba94ebae9a3753400084ce00004e49f796d3aeac80000052400002929a0004276700002727d1bcb69d75a7434d4d9d753f24dd69f0001f2211d4a346800012984700009480000949f0001f22543a94126ca78000149d0000424dd2bcbaa87528a5a052c62418d4c7110097520d1a00007c9a1d5934346a3ab368340000f9683ab36868059d40d027167d06835d21a0dc59d90d68000023325e5a1a0dc59f91b228a144d5a46d0340003dc1000078c0a5a8801ee095dd691890684b444011e1395bbad23121a34274b4a3bad235234000012912d0880252d552d28eeb48dc9a00003ec14b40880292d54aaa5a51dd691b94a6c0000ace8d520003e749f93552d28eeb48c23a25a11004a5f018000a4ea5a8801f200008c8dd68aa9694775a463f11000004a5f04b4688029296811005240003e52d110046425a04401494b40880292938f552d28eeb48c7e63a1505dd692d1990dd683ecb48bbad25a372340003e468bbad2ba5a3521ad2b42d2312068356eeead0cabc988c3e620d013611ddd5a1957931187d44341ab08eeead0cabc988c3ea23405ddd5a19579312d187d441ad07c81777568655e4c4b461f710d68199957931187f903496a2007c9ab332af26231f8f8881ad09d9995793118fc7c441a0000848969100424e1d9995793118fc7cc43425a11004a5a5312f0ecccabc988c7e3ee23744b488021200004a40003e46eb453cc4bc3b332af26231f8fc89a4414180d25a8801fb02d852606c8a96910040e043850c1acb4a6290400083829cf8a1a00008c800022c2000088824b444011614100020a0e7c51a0000233a96822009cee916a5f34d000011900001394b411004e400004e400004e74b52f9a0000005275a96808802b2382a5f37749688802328200042743be686e88200042742be6868000119d688b0af9a3400008c82c2be3b923420800109b06f9a1a6826c1be68dd4b48802142a522afa834000212969100424000109d5875fd0d00001196ad122625e1d7d91a000023200002520000252968440129050cc4bc3afd269a9681100525a00004a46eace86625e1d7c45a000023201312f0ebead48d680007c81725fd06e928652194283400021200010900001021d38528d0dd210001093608001094598958528646800012923000109211c0002531400084a34c4ac294326e80b414683404ae51a0d0112155ca090d06a42ab94123469ba850aae5049aca012d40dd69f0001e42daeada96483740002120000849f0001f361dd5b52d90d00001196825cc4bc3bab6a5f234000046400004a5a1d4d34c4bc3bab6a5989a34485f4bd03400007ce81d5c57d2d906ee80003e4601d5c57d2e90d00ab312700eae2be962234000008ce95554cc49c03ab8afa5a89a1602a6c056080a9a988260480d0001c1200800074c80296c400e090040003afc01acebc988261481a96910040c80400075e80285848042a804c816a81433af262098520d73d80011281285e852b054f7c675e4c4130e435cf6000446040001118100004760496888023b0200004690177c675e4c4130e46eae78c0009b0b298ae8b00022102d15e2a5df19d793104c393400004d18c9cfd80013218cb00004c8632c00013105d2600047c146580002760c6496e2200988319600009e8288bc7c675e4c413011000009cb9e3000278800009e2000027c2e8b00023a0800004e414b411004f8400002760cdf41f19d793104c0475cf1800134553a2c0008cb47aa7c675e4c413011363273f60004e632c0001393a4c0008ca32c0001391ef2a9f19d793104c0c5bac6580002642e9300022e0a32c0001398c92dc440139465800026a0be259f19d793104c044d0000139000013974580011912d0440139000009cbdecb3e33af26209818800004e7632c00013974980011946580002731925b88802728cb00004e5f3ef659f19d793104c147741ea65b4d39e300026424a4658000272262aaa654934e78c0009c800009c919600009ce917b7955532b4b51939e96ee2009cc6496e22009c81ef6f2aaa68a57903a63000273ba42c012015951f3ef6f2aaa68a54475ae8b000232cf5eaaa69e5593743a2c0008a235554c9126c5cfe000466300008cc6000119452d910046c13d554c6126c8a4b444011904382f8650da5008aff0ca3740000930800000970bc329a00004a752d02200a495d2c328a4000129502000293a6a23321b52d0110056425a22008ceb5a1061997412d1100464000014900000524858048052479cb86652741a5a1b469a11a5a1b4dd0f190da3522000252d1fe321b4d05978c86246b9ec00089c09c28f0be15434115d1600044a052286153e1546800004b85d16000464000049c1a500001297855340000139154b620074300928000213a8185500000272000005252d8801d0402000014c4858048053100008480000526830aba096c400e9d2160120149d30aafa94d8000159d0d691f1e155c9d000004e4d4b6200749a30a81ad73c60004e741246174d1d1600046469585d1a34234ac2e9a000004e442c04804e5af6f2561594e980000ace834000109d41bdbc989592857b11d0e8b00023234c42bd9237405698857b24d00001390d35ede4c42bdd20e7830002b3a692d220084bbdbc98857ba674c0000567425b1003a50b00480565a37b79310af6afce8d798928c857ba4686a6a0c342bd921a000008c90b048046400008c9929186857ba46ee81d5514948c342bd889a06986857b4064340000e2b0050b0480464148ab0d01148f8d0000025c242c0900970be6885812012939e180014455d44a00008982d48600000949cf42c324029285804805250b00900a4a1609008ca50d581580524000029890b00900a4b0b431b74000025242c024029242c1201194a1ab02b00a4e8f26356800004a4e7860005274858240233a42c0240292925656839e1800149d4b4088029200004675a07ea073d0b0c900a4a1601201494a1ab02b00a490b04804650b00900a490b00900a48e8631f93a0f26a346813e4d4d0000027212d04401391ef6f24c9685281aa868d6a4e929035246800002520000248a5a11004a5a4a40d493439e1800149dd0000232d4992903525a0d206ba34684e9035d3425a22008cb44fcd7434e79800129dd09b27247e6ac8d39e60004a4000094800012925a11004a4b27247e6ac9a1cf0c000a4ea5a04401496cbdbcaa9593857c7b3f3528916b9f80010b06c50001d780f8a585225853b72b075e0289835cfc00084820001090400075a0200010d040001048142c24021a0912c29db9583ad01986b9e600048849400020702329c69ae918001291aef44a680000272e78c0009cba460004a4000009cbd12873c60004e4000084ee800012942c01201593ce8974d0d9146808581201245524ea340d46a327d340d06a4fa34015684d49c9340d2d09a93921ee8c18d214e91f958565ee8458d214e91f958567400001296b8509a9393a00039501d08a85848042489614edcac1d31a141ba00010e105a143408952183288ed59bffc7220285848043c1d5aca83403742c1ac921a6834c4ac2c1acd234112a4306511dab37ff8e914164eb41a08952183288ed59bffc74e82160164e990d1cf3000253a0003a444b0a76e560e952b210b00b275c8d73f00021c3ca000385010d5d41a3a180010a1251155d43474300020c200008e242c12011c5662555c91ba6b422d4cc4aabb26800009c919600009ca32c00013946485e09009c87af6f2a662555f968e86000424b06afa1ba0d14c4ac1abb23410b090084e96857d06869121609a15d90d73f00020c2ca18a45041a0d0e860004084468382d0d0e86000424dd0705a346800010935ca0e0b4d00000272e78c0009c8000109000004e4ada0e0896801a6550680d4caa1a06b9893652469a04ea9a7989365a4d0120a83451426a0a8680000898225a22008982a82a37573c60004c849595ca135054d00001398c9cfd8001398cb00004e632c0001321465800027431925b888026420f5e20e800004e5cf18001390000139000013c4000026c296822009e226a82bae78c0009cee92d044013916a9074dd8cb00004e519600009cc6496e22009c87e9641d346c689541d352d1100465bd4b6200748d484aa08f92691800046514b644011959341d34161507434d6a136150746800004a400004a745aaa9854164d0000252e7860005274d0af2aaa61506968d593854124686e05ab441a03400073500a162401fe80a20be8285a20d034d0a6c2a73ab6ad10320d00004160410a00008640e8783756d5a20e434000047c125653140001e580d8a83312f0f06eadab4406234000047410000252000048840000908242c090090820001e48080001291a9a298978783756d5a2071346c84000923a42c0240293a9bda54d14c4bc3c1bab6ad104884a780001499880012994f000029294d0bc0900a4ca780001494a2d2a68a625e1e0dd5b5688247400004674858120129699764d1a00002324a42c09009108000782022299757d1a1ad23514bab9268000009c90b012013900001396a2975724211180005675bba43a297572746ea1299740d1a36420004a7423d14ba01268000013990800129000013968f452e804b40c6a904194474acdffe3a50b1200f92975740246c2380004a7400021218d214e9cac1c540292e4fa347498d214e9f2b084b1a429d39583a64c6a08b29d3eec1f32634853a79583e40003e4d34b9392680567250d0d469872d1add00001f26a661c893741ba000027244bdb4a99872a5ba0559882722469cb5d941ad0257650d00002321b661db4682ba6a0d4cc3b1268000009c800009c90b0120139000009c9bdb4a99876a5a690b0120139d35330ecaec9a8c98000293a08580480525a6f6d2a661d95f9689466c50681d9b143741a61b346e928c800129692d5330d849a6841766cd0680001092161201090c3c0bb36321a085812012969918781766ca468348b47230f02ecd9c9a00000139216024027368e461e05d9b3942c04804e611180005675a000012942c240212d58d0bdbcaaa3918177766d6c28b1d91461422e0680007b820001e1022162401e102b834085824023c3caa194341a469286d1a0000025242c090094e9286d3400007f0a1601201492ba7250dad10b0240252f8060002b3a8589007c8000052400008c80003e75632e4a189d10b0240252f80c00052750b1200f9000011900007ceac49432b920000094be0858c4805250b00900a480007c885824023242c4803e50b00900a4a0e349432bb3a054218d7437468fb210c6a48d0000f93450c7e6a486e90b1200f946850374111a141a00010910b090084921da34346832f0ed048dd6322e5e1da15d91a1a99940d022bbb9b3120d06d877773666434000046740001f20000f92c4bc3bbb9b352340000464000094b40003e40001f2155432f0eeee6cc226e84a45041a068f8000f9115ddcca0819068f8000f936c3bbb99410521a00000f935ca5e1dddcca08391a04825040481a04c7774412820a41a1a90eeee8825041c86b6d04b97877774412820111ad80000949a3aaa7978777744128205134060341e06b2f28a2a63ba834000102173c8362b506214273c8362b5062060b9e920dac57b0c428515dd434000109000083092d220083080002020c979477246800010973c8362b50621273c8362b506212e7a4836b15ec31094aaa7979477a4d1b0800084b52d02200a4b652eaaa9e5e51df96e92d22008499660d39e41b15a8310939e41b15a83102173d241b58af61884a61a39e41b15a831091d5dda341ad121e19dda190d000023239e41b15a8310924b4a43c33bb47237508eebda0d2100010904aeebda1a420002122cc4a3baf323422f283402487865e24340931290f0cbd48d06b420d554cc4a43c32f089a42c90075202a4152623680d4c2a20a45655f4c46640d00007c40800079e0242c4803cf01aeacabe988d48340000f7814b444011304629bab2afa623521a09518000f681273ab2afa6235234000012c518000f5814b42200962ceacabe988d49a34d4b40880292d84bc75655f4c46e41f018000a48f80c000525f04b468802927c06000292f5cdbc75655f4c4611d034abab2afa62372341a11a55d5957d311b934000002722160240272d7b2aeacabe988c2204b444011942c0120159375e85ecabab2afa62318e8314175655f4c4b46e43412e88b2f230f0c9748d000004b1000025242c090094ad54bc8c3c325f26ca78000149d42c09009488589007ce800074b7562f2aa5e461e192c4529a17812014942c024029200004a40000f942c024029242c9007490b00900a4a16012014941c6bcaa979187864b31d02cbca48c3c325f2343445aa97949187864b1134000004e485809009caded54bca48c3c3259883e018000aceb4d21685ed54bca48c3c325a8e8d360e1e195d2d90d0f860002323e180008cbe43c32ba5b237400002320000232ea61e195d2e93400004e43e180008c8f86000232eeaa61e195d2f9008589007ce800074b75633aeaa61e195d2c474233a81a044675068119d434095ca00039e0462a433a8d042c090096242c9007340a50d5856012c40000950a160480484122a167d34000009220000252000396052d088024880000948b6a16724085812012921648039205286ac2b00948000122121604804a6671a859c9d021648038e0748581201294a6756d1a0000025205233ab126810b2401d3a00004a485812012936748ceaccb412d08802520001d3a54339fe8d04a1ab0ac025242c90074a1604804a4858120129342ce7e49a1a0671fd1a00b39f8f9234342652339f8fb268acca06f281359941a00010a109691004284acca1a35000074b52199468000024880003a52d088024880000948aaa197878666656335513404b40880292d2bcb3aaa1978786666563359168009787866665635635311a2164803a74355432f0f0ccccac6ac6ae2680000e9061d999958cd69068161a01d999958cd4443442c90074e8a5e1a01d999958cd4c46990a180d0853429330340003fc100007ac0a5a8801fe0a60d096888022208452c3469949b28a340000129000012214b4220094aca29a25a11004a5f018000a4ea5a8801f2a80002326eac4a280000252f825a34401494b408802920001f296888023200000a492d02200a4a5a04401495a945d0f80c00052752d4400f900004674d09457d6816524b46e80fb2925a68d404b50d7c1800094eb42e48a5e8d7c180009480001290000129d12452f4d00001d3bad15d2f434d000074800023200008c893574b246c658000273af8180009ce800009481554926ae9749a234281a1a934283434990d08d048680000233a9310d08d0c8d00d097a0d683f8681684b6434465503742632a83400021225a4401094876665633fa43468d4997876665633fe46800002524b4220094800004a4d5524bc3b332b19f989a96c400ef05e29c0698a13e06800078824b51003c411e0d096888022c26518650d7c1800094eb5a4c9486d1af8300012900002520000252000025296844012949486d344b4220094be03000149d4b51003e40001190001d26eb44a43680000252f825a34401494b408802920001f296888023296c400e912d02200a4a5a044014949c79486275f0c0004675a0864bd0d6c0003e4086574b24346d0a0686a5a141a6b49e11a3434000046400008ce9cc42341235a0684bd06e82640501ba0003a42d0cc80481a7c0007c856eeead0cc814834f8000f968e1dddd5a1990390d42e40181480085200a4fcd4c0699006e380add00ac580542473f35301aa4034000dc5004000d6d8012169006b6c008001b8900295d551cfcd4c06844069140be40a750150999915d551cfcd4c069440d00003e18040003fb8048589007f70080007b98029ddcd99915d551cfcd4c06a441ad7180023f03f0ac82a16090088b0080007b88020006e0c008b02882777366645755473f35301ab10d7c1800091409428d0ad8980023d031080045701478b82777366645755473f35301ad11af83000121810000243020000125816c4c0011d8142c090092c0c4200115405e2e09ddcd99915d551cfcd4c06b44d0f80c0005115494c5714d80036e401000047205071704eee6ccc8aeaa8e7e6a6035a20f835c3c001496b81800292000014c5ae06000a082d70300051416b90b06900a282e80036dc016b8c0011b815265c5c13bb9b3322baaa39f9a980d78e855ae06000a4b5c0c0014935c8583480524d7180023304765000000a480000524000029242c0240292d8003640001193cc76dd0f80c00051155ca42c024029c2d8003646d0a0f835c3c001496b818002926b8180029426b90b06900a50ba000d91e5b46e8540dd9a3494d8000159dd1a00002328598ecd04eca78000149d0d00001194286766825a34d70300051135c858348051174001b2d7180022702f45a5000000a4be0300014935c0c0014935c8583480525d0006cb5c60008940d1169743e03000149d546c001b200008c9aca83e018000ace800005274e80036483cb59dd00a8da167494d8000159d7c03000159d00001f20006c80002328598d0b24eca78000149dd00001f20006c80001197a68635925a12b6260008c8285812012218840023303e5d46e81b0f2ea6e800009c800000272f7b792e4800004e74d42c01201596ae85ede4bb3af8300012a1a51b1300044418840022b03e4d4686ebe4c00049844a8f26a68000009c800009cbe4c0004a5a0000272f7b79264800000a48d7018002b3ba8589007ca169006c80033d600400011960685ede49b2000005246a162401f285a401b2000cf48010685ede49ab53a0df3927a68d70c00129d10b48036400192609793d1a35c30004a4000094e885a401b2000c90aaa1979364d7c30001190645074001b0200b228a86be180008c8000232a50e80035fc0192d16a248d1f0300013c75000024c24a0001ff808001afa0090aaa9e5a2d469347c0c0004e400004e4000094800009c80007c8001b285809009c8af2deaa9e5a2d44440d7c7000119d42c0120159946100094a4b95796f554f2d16a263a340003e4000d942c04804e4aaa9e5a2dd5479347c0c0004e7400009480007c8aaa9e5945351793412be380008c88d2ccea28ac8d000004a5f1c00046485812012969667514564d085804805240003e4000d9d29667514565b29e00005274000094eb4290312cc3531f2799667514a45a5a1f1c000464d2d26cea28b48d6874001b31dd451490d7c300011616510b048044604000d6700461561aa87c700011211fa514680001297c180009487c700011c4d28a687c3000114459894d1a0f8e0002325aaa9989464d31411d54344600011104659775d1a12a300008f0965dd74d1a6b81800288aa00008c90b480364589775d42c02402926b90b06900a4a16012014942c1201190001b220e34bba93a3485824023200036747197755625a04597947524d02dede4bca3ad206b80c00159dd408003e51342f6f25e51d79d048775d0d0d70c00129d10b4803645898877524686b90b1a402528581201290000d9106aa86621dd6934d4290312cc3531f2858240232d294a1a0000228b5c60008a2148189661a98f942c12011932695a35f03000139d08589007ee02155492694c9a0520625986a63e45992b435bd06d93664a246b600004a742c9b32512680001297c06000293ba0a4d9928968a40001297d06000293402000a4896cc93664a675f0c000464191438542d200d258010006654008c36943e380008b82e57e9051a00004a5f0600024c21f1c0004541000012a1d20a68f80c0005275ae06000a4e80007ca0200004420468509661a98f9405824143e0300014900000a4b5c0c0014900000a4e80007c602000047c11a1425986a63e3010c990dd1f018000a4e80003e41a1425986a63e4482ce83e0c0004a75a0000149000023283c990592743e380008c9a624346834845e8d00cd2117a6868d7b792116c80d7018002b3a0001f2000046468509661a98f960d0bdbc908ba7594238a86b5ae1800253a0000232609771d1a0000252d70c001290000253a0000232155492ee2c9a0000232d70300052740000948c7796d55492ee3ca32d7030005240000293a00004a479d796d55492ee223a6b8c00119d0608771d0d35c60008c8000233a024e1dc491af8600023434a00003c50103f50d094f8e00022c236c99fe8d0000094b5c30004a4f8e00022425933fd34d6b81800292d4840009493b267fa253c0000a4ca6d76300052529e0000525310002524b68499f93a1f1c000464b2d267e48d340003675a1d0ff4340000465ae3000464000364000119128e87e48d024c1fd035ae600081c09c280983fa0d19545b14d80037d804000205028704f6983ec8680000890b5c60008982d718002320b5c859a402320ba000df2016b980020302a92b04f6983f48d000011c4000111040001170485824022e0b6000dee01000080409d553cac13da60f889a0000232d71800232d718002326b90b3480465d0006cb5cc001093b8a795241ad7180023200008ca1600900acb4b32e29e559d02290b048044416c001bc4026d0a1a1ae30004784d721669008f0ba000dde0139568d1ad2a1169e55a09351935d98002728c9aecc00139464d72179a402724f5e53cab432d685a795936864d0d71800232d721669008c9ae600084a9ad28681b0006e500a965ad1a1ae3000464d721669008c9ae600084aa6965a24d3500001096b2a1a0000233a74001b7c02439559d1a000023200004a5ae800364e9e5564934346d0b3a1ad04596685924680c8a2a0d342433da8921a21604804b1d5b0006d300b96867b516468d00004650b01201396aa696867b51a4d0085a401b2000c914d2d0cf6a295c9a6800023214b433dab28d2343d0549883a06b5cc0010581585d850000fec04000d4680164142620e83458ad8300041206020010c81464c41d0d000008c82d8300040e0445808004274c262092340000253ab2a950b480364001923002000104c05a2a661310593400002520000268800009cb5c1800272000013942d200d90006480004242cea661310690dd6b80c001594c40004e661000278b68f8d6753309883ce800004a75ae0c001392169006c8003242a661c531069346ea61000272d6fb3a998714c41e5a35a85a401b2000c90a998634c41a4d0000094b5c1800273a42d200d952c624186a63e901000080e022a6613104fe934019a01ef468d06807bd35a34000109100f7a06b80c00159dd000005250b900648c6807b2746c180021c301000878360def434341d837bd1a000004a4db06f7a6869542d200d9000649a20def4000001496b8180029200000a4a169006c8003254106f7ba35c0c00149d14b189061a98f9106f67e4929b00002b3add0000d90000425a31a0decfd9da5074001a7c02c8a2a0d000084b50e80034e8064328e86800008a3a00034d8047a989686516469a00008c80001290001b22aaa598968651e4d000036450ccea2486884000424449894866751a46e8000327561dd4741a0001091a000648000424403ba8921a394000d924550680fb088ba1a342b4222e8d000004a5a68445d3653c0000a4ee81611175a02d4c22292000000a4b5c06000aceb444d0a984456754a0d1351741a0000830b5cc00106101009a8a486c2380004a77435cc001096c001b2709890804d45a46c22d76c001296b8600094b5c30004a40000425d0006c9a6aa9a624201351444d84700009480001290000253a1ae600084b6000d90bcb9aaa69890804d4551422d76c001296b8600094b5c30004a400002920000212e80036432ef2e6aa9a6242013515c74031a6a28fb20d6820424031a6a28ff21a2950b480361c010006344008c1a0d7d8480d0dd000002336120346800004a75a1b212034d0000094800009cb5c180027200001391212034000009cb5c06000acee800021219b09004e99400036501e5687ea0d00004085ae600081080006c60200010a107ea1a082000425b1731287e48d045000212847000094c24c4a1f926e82080010900001297797531287f4b40001b219cff41a03a000d959cff4340001b2229fe8340468a7fa1a019114ff46e80eaaa514fd934e1400069e02a856b41301f240d0000f2816bb0003ca0400069a020000f9816eae682603f483452be0003c60562c2bab9a0980fd21a1f0c000458610001e1027c300011905fa625dd5cd04c07c446ea000011217c0007f82000045c159897757341301f113400004e43e180008cc20003e4f86000232b312eeae682603e2201aec000f9d21600900acb6000d9d71e74c4bbab9a0980f98e9a6a2cc4bc3bab9a0980f989a210001ee09f0c000465f5d504c07d90d54420003d413e180008cd7541301f6468000129047541301f64d00e43baa0980fd2341b2aaa61dd504c07c44d94f0000293a35aec000f9d36000d9d42bcaa98978473e529b5d8c001496b81800292000002920001f2d703000525ae42c1a40292e800365ae06000a4a9de554c4bc239f3a1f0001e42b0f08da48681561e11b491a3496a987846d64dd138458ff20013916f2a61e11b6968000d4811b3a81a074001a70319d41a05487866724346921e199c91a1a6c001b3a87510f0ccec9a0000027242c04804e5b0006c800009cbb8a8878667a446460000ace8000094885802402b2d371510f0ccf4e800036c134550341151541a0a8aa1a0954a6c001aa090d1546800002589ae180024c26b90b1a4024c2e80034c11ca645d3400001290000122121604804885b0006c8ee699149000002526b860009626b90b1a40258ba000d94ce9917741521604804916c001b26d08ba341ae18002526b90b1a40252e800364e99a1149346a3a000d9222ca2e8d00000491074eb28a49a00000949ae800364ee29d6515968344d0b28a48d092cc340340e054702a12598680d00007050090b2401c14020003a280532b2259832068282aa0ab41511d5cd95912cc39068000100c040002098090b09008260200010ac0643c2bab9b2b225981886800010a406c542c090094c08000e7e0198512f2b0f0aeae6cac89660e235cf1800136165000087c0a16024026e09c500002520acd1a74c60004c8664001096aef6ea0000014973c300029274c60004f199000424000014468f6eba0e98c0009c9beeadf5a39e1800149d3a63000272f6f5fad1a19533a9bb0898000527400004e5a215cb3e8000029308980005240000292000027200000a490b00900a4a8ae59f77400004250b01201390001d2d21604804a4dcba3392d690b090084800009c800005250b2401d2000012980c9b97467674d6b5159d7f4d0e78c0009ce90b2401d20006484a5342552f29c5424551a000012c4e7980012973cc000950b9e85992012a173cc0009282974f388a49a00001290000129000024c242c090093080001295754f388ac8000025273cc00094b9e60004884e7a1664804885cf300025335994f388ace8dd21604804a753ba2e8d0e7980012973cc000949cf42cc90094b9e60004a553ce3ba2b26873cc000949cf42cc900949cd9d17469a09991746800004a5a73cc00094a153ce3322b26800004a40000272d73cc00094abaa79c6645a53a600002b3bba0000149350b2401d2000012980cdbaa79c6645e74d097d17468e7980012212552800182500207d469a3a460004b16bb50ce0f92680000272e78c0009c8e9180012440000273af686707d91088c0002b3bad0001c38080000948d0a12cc6a63a5c342f686707e9d342631fd1a84580004e75a00001293c53ce318fb268e79800129d00007020207e3fa340d6941a5288ab4a1a000022c242c12011615985ad1a085809009c8000e9d1555330b4c9a1cf0c000a4eb66400109551abaaaa6616a9073c3000292000014900000526640010942c02402920000149a6aeaaa9985aa7439e1800149d42c0240293babebaaaa6616b9680001d2106b5a1b2280003af010595068000020e0b857b5924346ae511a5615ed6591a0000092200002543a695857b5964d000025273c3000293a6a17200c91bc95857b59a5a059593857b59a4680459593857b59a4d0696f6564e15ed6794e980000ace8e7830002b3a351342f6564e15ed644741569591857b59a469cf1800139d08d2b230af6b349a73cc00094e812b23210af6b3c8d10b0900808222b51506b9ec0008ce84a2a1a0e8b0002324a259451d1a0e8b00023200004b16d9451d1cf060005646e8000119d10af251449000000a4800011900000a490b00900a4a0b36f251459d059491512468d1165245449340000ec420ab28e8340000e9686160d594590d73cc00094e8000232049c2c1ab28d234020a9054069614a85444150340001e9020c280007cc0cc1a00007c40f28000ed8171461a4a0001e503a00002342a2d46848400096324000f96bb52c5e9a3521000248c90003e40000273a962f400000524f8060002b3a0000253a2152c5ee80516cfa375b3628001f3a894f16ce49a1a2122a8680000232d29645d1a0000232d6a17200c934f2c8a49b19600009cee80f14f2c9a8ac9a0a800197a0081f50d035d6407f4680003e4d0fc7f434114000f913943f1f2468228001f2d755287e3ec9a0000f90000eb0415941a0d5d857b5624346800008cd98857b56646835a50341116941a000074e887855a243434e2e1e156991a0d8a0007cea25445c3c2ad52684ad4540dd07451506e8000424243c2a8921a6852f0f0aa2c8d0235651d034e14d8568261a03474000e2811233b2a09832068e8001c30291660d00007040928c543c340001de0800023890b04804710000444172aa347c0c0004e7442c04804e5a69a574d01a14d2a6a49a1ad65434374444aace8dd0000025200004a40a1955924dd7c06000293a0000094a17200c91b3a1955965ad80000292d000013924f26ce8655669d10b04804675a8a86e81f65547468545f5069a90f0cbe48686b50e5e1e197d91a000004a48581201290000252e9a5e1e197e9340000119216012014969b8a69787865fe5a35a501bca2368675a240d0000fa12162401f426d0ceb4483410b0480465a5a19d6890d0691249a19d6991a0000025242c090094caa9268675aa4d10b0240252f80c00052750b1200f90000119000327562f2aa49a19d6b9000004a5f042c624029285804805240003e442c120119217200c942c0240292838d795524d0ceb423a6d0ceccb4c81a0d5a19d996990680f45501a0da19d1490342161201021252eeecd0ce8b483469121a09ddd9a19d144434000023242c1201199310d04eeecd0ce8a623442c12011973c60004e740000849ab15331250500ece6d0c6968a8061a268d0ece6d0c6968a806a60a20d015bb39b431a5a2a01a982886b60224c493b39b431a5a2a01a98488d6c349553124ece6d0c6968a806a616268bc0ab00d5415c828a380d31a34114511d2b37ff8e4c0404158d1a08a288e959bffc76e02e581a50a000391010000ed4040003fe0438361000101817430002030263468228a23a566fff1c78080001fd02c68d04514474acdffe3b301386be3400048c125314e8600040205d00038d0128ad98d7ba30f000252e828001290000258a100010f06100038b013a0a00048c16b53a9a422e7b1a34114511d2b37fff9245d0500025200004a508b9ec68d04514474acdfffe4841000043417b468228a23a566fff1d2c5a750f7461e0004a61173d8d1a08a288e959bfffc94be340004a507ba2c68d04514474acdfffe4a51800084c5a34114511d2b37ff8e963e6e65393a4a21173d8d1a08a288e959bfffc95080002120bda34114511d2b37ff8e14059619468000094907ba2c68d04514474acdfffe49851800084c5a34114511d2b37ff8e0c058f510da4a6f8ba0002b200004a46c22e7b1a34114511d2b37fff9290000425ed1a08a288e959bffc74ade5dd44332d000012920f7458d1a08a288e959bfffc94a30001098b468228a23a566fff1d2d7977510ceb4b4d3a180010974000e96c9786d1ba4200021308001db02741400094b73ba8d7c6800094eea10001091b57946be340004a40000948000129d50800083096a57b4d7c4a00029200004a74e8001d2752bda1a00004a400002920000212f68d04514474acdffe3a58ea57b75f150001396ba000749d4c2af1269e8000129000013900001097b468228a23a566fff1d2c77773530abd4b4c68d04514474acdffe39a040000fb058d1a08a288e959bffc722025c541ae831a34114511d2b35fff22e0b8a160a01c490dd0000464e8001d2a56c9792828071a469d063468228a23a566bffe4640000949d063468228a23a5665fff24c283468228a23a566fff1d2cb4f2f250500e3c9a000025200008caa74000e9000012214a79792828071e43a0c68d04514474acd7ffc8c80001294a6e831a34114511d2b36bffe525d063468228a23a5665fff258a0d1a08a288e959bffc74a53cbc9414038f3a7418d1a08a288e959afff9190000252d20d1a08a288e959bffc74cbba76824db5b24000253a46e75dd3b433ae831a34114511d2b35fff232641a34114511d2b37ff8e9745e51ad0000464e8001d2752bda69d063468228a23a566bffe46400004e4c83468228a23a566fff1d2ee6a57893d7bae8b1a34114511d2b35fff23289000232d63ceb9a95e674d41a34114511d2b37ff8e9657750dd0c68d04514474acdffe3ae049aa81a0000f9295b1c4d741a39ec68d04514474acdfff9093e0003e4cb0d04e26ac86b40001f200004264341389ab234422e7b1a34114511d2b37fff92973d8d1a08a288e959bfff2127c0007ca53c341389ad26c6740001496a1173d8d1a08a288e959bfffc94835aaea9e1a09c4d79109ca2e7b1a34114511d2b37fffe52529c22e7b1a34114511d2b37fffe52400004a653845cf63468228a23a566ffffca4830f2aea9e1a09c4d44743715e35241a0f8000f931c34138af1ad21a0c68d04514474acdffe38a058959406e8a05958d589035f0001f609450c68d04514474acdffe38204b9b2b1ab320dd494f8000f9047573656356643400011974280011900004713e0003dc12b9b2b1ab323400008c86ba873656356a4d1f0001e60961dcd958d5a90d023b39b2b1ab521a02ebb39b2b1ab523468b54ece6cac6adc9a1ba63468228a23a566fff1d20bcaa7673656356114a6c0000aceb41401000a4bb60de553b39b2b1ab18eb40000fc5f1cd958d59329069cf63468228a23a566fffc849f0001e88eb0d04e6cac6ac98221ad00004240000f990d04e6cac6ac98223456556d0346c65563f241ad16556513f641a5850e037c50a981a0001fa0ac5260d000021200007140f2b0e1a000041c1680003860400011a138d0d2500004584000d90cdd013020013463ab9400001498c9800029202604002734d5cba680007cb43ca2a9a3e06000273a0001f2184e94d000c143422c68d04514474acdfff1f2221828d08b1a34114511d2b37ffc7c8955466049b29e000052762c68d04514474acdfff1f2f80c000527435a2f2aa8cc1941ee94e2c68d04514474acdffff94983dd39458d1a08a288e959bffff2927c1d39458d1a08a288e959bffff29307ba728b1a34114511d2b37fffe5240003e60f74e5163468228a23a566ffffca4861cabcaaa330a7740c8caa0d08d0a068000074eb0b42834680003a400021261a09a090d0d1ae1a09a091a6800004a4751470d04d149a135501a699b2b19a9206b40001f26cac66a4834686265633524346800023214ac932b19ad23504594e9bb061d0090a7495830e804a01f939201a2a0a240a82807e4e480d000072602859200e4c040007070096563403f27a40d1158d214e932b08483229c2888eee6cac6807e4e220d0000870b9ec690a74f95841c173f00020e0b9f8001028139e85e48040a04970d0000850b1a429d26561050400020a08000406048584804060531a000106173d8d214e9f2b08182e7e00040c173f0002010273d0bc9008040a53a9b28c26e7fe0005118494000288ca708b9ff8001445573d0bc900878285848043c1634853a40cac293a859200e2404853a4ac183c02000c1e01d562ea9f528c26e7a17f9201498490b50900a4ca708b9e85fe4805250b00900a4b9f80010d0400021a0b1a822ca7481dd85250b00900a48000e9411653a6ec19285c803250b00900a4a071aea9c9d1cfc0008480004258d411653a40eec292858048052400074a08b29d3760c9217200c948dd53c012d073f000212080004241d0001c180b4c3754e3e4b58d214e932b081092b8a42c24020e0a3ba835cf634853a7cac218b9f80010c5cfc000828273d0bc90082828eea1a190214e932b084a02001091c7751a1cf644853a7cac21273e3a00109d95a977d34e7e0004384e7a1792010e13ab3a83594121e199c90d0000464e7e0004184e7a17920106149796878667a46c254000273addd116a25e5a1e199f93612a0001390000139000009c800009c800009c90b01201395bca897968786671142450000aca160240273ae7a179201045ba859200e9214e92b066a02d58cfbca8979687866731d1aa1e19dd9d90d08508cca0d000084b1a429d232b08b82e2888cca1a000109634853a465611504000115054a8cca3632c000139dd000024c3ba859200e909582a19b4d8cb00004e400004e400004e4000094800009cb1a429d20cac2720000272859200e9000004e459d43312119e00009ccc80004e4d9820009ccda429d20cac272a3d9d4331349d000124633c0001399900009c83dad9d43333ba011950cc3e49bbbb0800084b5ac8e2cda3400004a61173d0bf24025308b9ec6a08b29d3fdd84a61173d0bf24025317a17920109422e7a17e4804a508b9e85f92012975a9716624d00001290000252c690a7486561290000253080008480000948000094cbca97166640000129845cf42fc90094c22e7b1a822ca74ff76129845cf42fc90094c5e85e48042508b9e85f920129422e7a17e4804a6733aa5c5999d000084847566d0dd6ee88aeacda34000094800009480001290000252d58675736641a4d7b240002521bb3b0ceae6cc834b4411653a6ec19242e40193a977736641641a01c8377736641a4341b2625e0dddcd9904446b4183bb9b3209d520d00004258d214e932b0848080777366413ae434a85380d145214e92b060a02000c1407c570c0de500003cc1214e92b060602000c0c040003f410e2a0d2520fc0008509ae900e3a1a00008e24100020c23e180008cbac038e8d0000467483f00021200002332aaa601c59340001198c9f0f000139208001091f0c0004665e5d5554c038f2d107e0004244878071243441000212243c038923435d1c58f41ba000010990ee2c64868429d2560c900064e87ea06807b89fe8341ae1dc4fc90d1ba3143b89f92340000129634853a432b094800012915553c3b89fd2681707d40d2944771fd0680004258d214e9195846744a30cee3e4868322429d232b08cc42001192acbc9c33b8fd234251c000862c890a748cac2331080046565e4e19dc7e9347c06000293a0000464853a4ac192000c912f270cee3f4b41ad219dcfc7d90d00f77661f241a03a43bbb30fb21a34131270f04eee8cc968c824e403fa234d6b4b46302720a4068634853a72b074b233b2a5a31813900881ad000074b767467654b463027205106800010918d214e9cac1d2e1209d9d19d952d18c09c8244340d214e92b0648003249562564e1209d9d19d952d18c09c8344680858120129411653a6ec19285c803250b0240252852b270904ece8ceca968c604e41a2681a00004a4853a4ac192000c9000025216d2b270904ece8ceca968c604e41e2010b0240252822ca74dd8324000029285c803250b024025238d6d2b270904ece8ceca968c604e4010e8690a74958324001922564e1209d9d19d952d18c09c807fc468740a35803400061b00a963120da98c3601580685c167055ac0682963120c6a63a50152c62418d4c72a02a781a2614000393010001d180ac1a0000108812963120c6a63a10152c62418d4c72202b0d7c6800091092b1a180048411154b189063531c7808000e952c6241b53184403a28c6ba307a963120de6a64b1845cf52c6241bcd4c96308b9ec6a963120dfea64b861173d4b18906f35325c2a58c4831a98e90001c68080030780400009582286734d7c4a000293bae80a0005247ca8000922c9060012a1d9eb3a19c2494e1173d4b18906fcd4ca4ca6e8c1ea58c4837e6a65265383dd152c6241bf35329329c22e7a963120df9a99491d19bd4b18906f35325308b9ec9a963120dfea6498653845cf52c6241bf35329327d0b3a19c674845cf6354b18906ff53244308b9ea58c48379a9922152c62418d4c748000e900064e86c51ad740a0004e5a422e7a963120de6a64a74000094b43629a63418004e5d0634b8004e4c6830009c908b9ec6a963120dfea64a58d0600139634300094b0dbb6680000272e8140009c800004e74845cf52c6241bcd4c94800009c80001290cbb76c275d0500024424a52c62418d4c748000ef8100060100822a8d7c540004e7747494000962d7645535f1500013900001390000139740a0004e4749400094800004e75ea2eb4f88a0002b21f350001399900009cb769b42f5149ddd06bcb1a2e8d000025200004a5f1a0002520000025269a858d15934a994d310fa8845cf52c62418f353298800004a5d050002442e831ab80048847414000948729e847c934845cf52c6241bcd4c96308b9ec6a963120dfea64b1108b9ea58c48379a99298b9793821f646907ba2a58c48379a992983dd16354b18906ff5325220f7454b18906f353252fb512f27043f49a000004a58d0c002520000129415e5d544bc9c3410f98b4547414000949925e4e1a09a07f91a000025205532f270d04d03e2269a1cbc9c1340fd2343a126ae001290c9532f2704d03fc9a229229910541a73d4b18906cd4c870b9ec6a963120dfa990e11cf52c6241b35320e092a0a8680002142c69800428400008282882a3473d4b18906cd4c830b9ec6a963120dfa990610e7a963120d9a99030653a0e9b19d0000525a73d4b18906cd4c8082c68180052740007240a963120da98c6c05514e83a42728b9ea58c4837e6a652529c22e7a963120df9a9949000084ca708b9ec6a963120dffa994994e1173d4b18906fcd4ca4a963120c6a63a40019200001491834e824eca309b9ea58c4837e6a65261250000a4ca708b9ea58c4837e6a65275cf6354b18906fd4c84b1a6001091a68a7411f2528c26e7b1aa58c4837fea6526126354c0029329c22e7b1aa58c4837fea65258d03000a4b9ea58c48366a642400021218d03000a49872a9d047d9d08d083a0d039ea58c48366a642591a107434d0e7a963120d9a99098d083a3434a58c4831a98eb05a6a1a1049341b1a0e8346888c683a1a00001196a4c4bb1a0b23418d0600139d0001c60a963120da98c90a998976341a4d0a58c4831a98e10468d540681666535240d052c62418d4c7508ba39b3329ad20dd0d7486837473666535110d0000465d0a000464000011990d06e8e6ccca6a22374d8c000233a196a21a0dd1cd9994d4c4d0000139232c0001398c98dc6001399400023319600009c83d7975510d06e8e6ccca6ae20000139000004e58d06001398c000232000027226ba175510d06e8e6ccca6ae3a58a260a0340000e90419655034088e8cba0d00001ca09ca5d1974340d5c9ba3292340000252c6830009ce800193a29e4dd195935a68d62a79374651fa4d001b93746563646803a993746563a4d94f0000293ba683154c9ba32b1d2d00e3a329d121a0d92ee8ca74c8d035d44bba329d5268282a03794336641d0340003e858d6000fa10ddd9904906eea4af4000f610c6eecc824868000232f86000232f831bb0008cbe180008e304000f210725ddd990591a00008c8000232c68c0023200008cbd0003e43a997776641a4d6e08001f2191ddd9990590d7c0007cbd8de000f91bbba3320b21a3686641240dd347aeed0cc82c8374000212000042430d08eed0cc83c86e80004240ca43423bb43320888d26059a00d0f051e6059a01a0001a680f42b5a57302c640681215659d695cc0b290340001d9020000f381d1439b3ad2b9816720d02280001f2219edcd9d695cc0b0c435a650000233a6892867b73675a57302c511a000025200002442d70c001221000023200004a42924a19edcd9d695cc0b1c4d7c4a000293bbad703000526420004b1124000248ced2493d9294df1e8000a4ca7800014994f000029329e0000526536bb18002933100024889a00012996d0a4927b674000008c824a0dec91a000008c8249ed9891bba1baf74924f6ccc9a02e3da0e86869261ed0491ba06a2ea661ed0593400004e632c0001390000004e4eeadaa661ed0794e980000acec658000272346c9e6dd5b54cc3da088e80883ea0d06a438fe86c2380004a742a0000f912f0e3e48d84b000094808b472f0e3ec9a1a25e1d047d91a19418281a00f3050680e1cc3434680003d11a25e1cc091a0000094b5c30004a40001f20a497873064d0104c340dd06ce8e68260c834000212d7300042428774734130a434820004274234bc3ba39a09872342e45501a070d0ce8a481a034b433a2920d68041b433a2b21b1200046517b000233a0c941b433a2d234000009480a69283686745e4d69f128000a4e80001192429a4a0da19d1791d244000a49cf8c9b000292e9220005252200046474cca6928368674511d69694927e7a6a5e584034232201a2f5a534b4a493f3d352f2c201a11d101a4a171694d2d2924fcf4d4bcb0806847440d0000f9d11ddd9694d2d2924fcf4d4bcb08068442106834219f1ddd9694d2d2924fcf4d4bcb0806844a10d03576622e19f1ddd9694d2d2924fcf4d4bcb0806845211ba3675a534b4a493f3d352f2c201a11f103485e42f59c01533001a4f80290bc85e0029650019801ab400b2740056ac00b27400485ee300ac2f78034217b0bd601ab60280d8054ec068000e590044b120072c8020001c19003b034000705c00a5824010da0152c300207c027c0bb40a00295b0013835cf600044604617e14540300207403482a7e1ae7b0002210200008840800023d0225812008f40aa01801036010000467017c6eae78c0009b0b2ba2c0008f82e28b152f9a0000268c64e7ec000990c6580002642e9300023a0c65800026a0919259848026a0c6580002720a22f140000272e78c0009e20000278ba2c0008d82000026608960120099820000137066fa19fbae78c0009a2aba2c0008c81ea94d8c9cfd8001398cb00004e5d260004640f7955ad257498001150632c0001392324b309004e519600009cbe2594d0000139745800119000013912c0240139000009cbdecb6800004e75d2600046632c0001392324b309004e519600009cbdecb6919259848027296012009c84b120074ea9600c00ac8005c80004275837b512c4ee83d54b69a04b120074b600172000109d61aaa89624d39e3000273a04c4a29a73c60004e400004e46917b29ad8b9fc0008a3180004518c00022102452c890044204f18a6eba4c0008c81cf7919add144b024011d05500c0087602382f8650da5038aff0d09a349400009308000009282f0d09a680001221552c01200a49a58684d148000253408000a4b4d5466434213a0d6a960180149000b96b0c3423b92d4b009004e4d597868424d069686842469a15a5a1a10934000013952c06004e46bdbc968684a4000011981d4b0024015952c0180159dd1a17b792d0d09cce980000ace8d1b000b96b0685ede4b43423608ee83c643421236440004a40ff190d0849ae7b0002210210a2a0180107c05617e1a3a2c0008f82628b153f1a3a2c0008e82000048413400004a417cd000004e44b120074aa4a001720001096550e000004e44b1200707802000014900000a62a580600531000b900008480000508683e82589003a754b00c00a4b5296a94d8000159d0da004005274af8e97ba000009c8962400e9d000b968a02b40000948000381c0118d214e9cac1d8e0092c120084b27500000272520c234a74f9584258d214e9cac1d34831aa590a74ff5840d01a418d214e9f2b081a02001720001091944fba3a2c0008c8d28a34685694534000009ca96030027235ede4a129d30000159d068005c800042754742f6f2519d0d78c51ba0778c535a858650dd000046412625a1891a0d000b96a8d552cc4b435268d000b91461a11ed9d90d000008ca960c008c8005c86461a11ed9e91ae7b00022c2ca96048022502142aa018010a81d86aae8b00022420769851a00004a5cf3000252e8b000238834c29ae8b000228834c4be8d39ec0008c816625f4d51412194362800089820859686d1acb140004441059686d12c009005640000233a2ba8005c8a12d0da000008c8000014900000a4a960180149000b91e32a5a189d0d354b00c00a48005c825a192c9684b0240119d3588017229cb432012d0076625a189340b7b79312d0d4b54b006005675a99a17b79312d0dce82433be868374002e450978677246812c0480252952d80f004a4000094b1002e43755452f0cef49a3512c120084ea9c0a868000045152c18011444b048021200008cb9481d1ae78c0009cea589003a280405552ca40b2681ae0537434db45594814d2469b0000129d2ca40a6926800012939e1800149d68a520534968750300029348000252a0020052496c994814d6762143215ccc541a0001078173f00020f02000010b81706f8f662c8684a22b9f80010681d1410a992706f8f66348d00000962e7980012e1000082c0b9e60004ac173d2c348025c2e7980012f050b554f2706f8f6622268000049100002542e7e000424000094a5809004a8400004a52ea9f4000012973cc0009308000425cf3000252e7a5869004984e7980012b06699b994e4e9ad4b0120094a458eea3473cc000949cf3000252e7a5869004a4e798001270653bbe9a4226000149d73d2c34802529602401294b120074b4002e4000213ac3754eee488452c31200a4a58024014973cc0009480001290001d24b00480292c400b94b04802129600900525279b8f754eef4e9a00010973cc000949cf30002529acea340000252e7e00042400009480000970a5433e9a0000129000084b9e60004a74e798001294b9a867252a500002b2d73cc000948000129d152b9a86725b6c962400e9d0005c8000425337350ce98cca940000aceec2230000ac800005252c4801d3a000021298b9a86730674dd000084898caa34000025200004a400021296024012925432e9a6ba131794680000491000025225809004a52a17b4d0000094a58024014973f000213a77550bc4b403775ed1ba0d85a8775e24d000013984580004e4000002736f6a1dd7996812b74506803ce8a1a06e989374246800004a7496012009c8000425a2a6624dd19344b0480202088a4e941ae7b000233a0c1c11d121a1d16000464251d83823a246874580011900000963b6aa0e08e991cf060005646ee800023212af2aa0e08ea9000000a480000524000119258024014920af2aa0e08ea9d059083823a64686936aa420e08ea9340001d8808251d1b1894320d000074b42847b3a363128e435cf3000253a000046412908f6746c62502234491a53b32b075602a58600436076155051835cf600046c1b15214000bd380100008260230d72ba2c0008c82045769151a0000252e7980012a174580011704000012e1d22a68ab9e1800149d0001d180e800022302491a53b32b074602a522a00000292e78600052400002920003a10100000a22a5806005110000442049234a766560e84068522ba39e1800149d0001d209234a766560e952309ad0e78600052740007489234a766560e95229ba0e79800129dd00000a4800011914b2a45349d3a2c0008c869791d1a0d2319a3404348c669ba035ede48c632e9d52c018015900004649234a766560e982d0bdbc918ca74ca1b2286b75a00008c8a52cc9a3400004a40000948000094a9606004a400011915552cb323269a00008c8000129d14af2deaa9659939000001490000464000094800005254b00c00a4945796f554b2cc9cee9a149dd93434000119000011952c1801190a51dd9091a73d80011a1a50001c0808496a1a1d1600045849455944bd1a1d160004484000094a9606004a4b2897a686ea96018014990100129276512f4129e000052653c0000a4ca6a5e0600526604004a496d0944b2743a2c0008c96524d2c91a1aa806004275519d2f434000011952c18011954030021200008cc98674b24680c552305068680002020a8330d0d1cf300024424b4a000041c1127066048d35d230002588d76a293833064d000004e5cf1800139748c000922000004e75ede5149c19872211180005677400071c0b4000094924694eccac1d2e3a17b794527066023a6852706c860c8d422c000273a680001291e69e4e0d90c293473cc00094e8000e081064e0d2cc191a08ecc341ae7b000233a1960cecc090d73d8001190000465a598833b30646800004a74000749a3954cc419d98526800039c131a429d39583ab804a44ea0d0000728231a429d39583aa804a109f43454cba294a4213923dd1831a429d27e5614c4000025273cc000910b9ea59980122173cc0009486e9e52109d9343dd1831a429d3f9584b17ba306354b214e9ffac2589ee8c18d214e9fcac2528c9484772764687ba11634853a7f2b094bdd08b1aa590a74ffd61293dd08b1a429d3f9584a50b532908ee4f49a00000252a5818012900002523d54ca4213b2d1539e60004a45394846627646800004a41544a423313d268d14a423bb313d2341cf92ccc00948a9512908eecc4fc9a208172d14680d0001cfc02a58c007b202c82fa0a0028030012b451a06b4514f1800f5c0721539d9b568a1906800021608a2a9e3001ea80800042e0743bb36ad14521b4ae50115da5e1dd9b568a391a00004a508e00012a108470000970b9ea65e1dd9b568a044d0000252a8000094800001296a99787766d5a2811000012994e11f0000a4a11c000252108e0001296cea99787766d5a2831d0000252847000094842380004a5af2625e19d6900d52c0180159000b96b073ef2625e19d79dd034bbae8d06d98978475646a10001090d312ef8eac8d004ceae5a1a019d5cb46b7400007c2025d5cb4d14f1800fd81d16e0d28a04b8680001130436e340974002e5caa39a00000278800009ca960300272001720000139368a000008494b00600567400004e463da6e80d000013952c6003e6671ed0c09d354b01801396a52d4d02960180149d000013916897a46460000aceb4d2a80180149a40004255b06d12c9d0634853a72b070d00bd8d52c853a7f583e5ec690a74f2b07c8005c813a9a2c2286b42ac228d000012952c0c00948b55530849ae50a78c007cd756cd0680eaead9a1ba0373ab668d0000252d06aaa9756c64d94f0000293ba05bcaaa9756ca5a02de553ab632000000a4b54b0060056744cd0bcaa756ca74a50a1b141a000041854b0c00830810f02d8486c2380004a75a2961801096ac4c48c3c0b652361152f0c0094a9606004a4a58180129000021252c0c0094a8d1c8c0bab6b618889b08e000129000025200002526a96180109000012916d472302eadad862628454bc300252a5818012929606004a400000a48000424a5818012916d472302eadad86263a01d5b5b100c69068690205d5b5b100c790d0b15cf034c500000f905ba2834d000080821320dd34340000464000212d24b41ba12340000465a92995d3cb41ba3269b32000465add7fb7a7968374a400000525f018000a4cc80011900000524000014900000a4d1f22de9e5a0dd39d8cb00004e775a0f34f2d06e89949a3e06000273ad00007cb1a429d39583a4d3cb41ba25d26c658000273ba4b4853b32b07483c53cb41ba22d268075d19b41ad0668774662435a00008c869887746664684a4e940d6874733ad06e8000212243b99d121a6832f0ee674c8d0273a36d037c55850aa6251a0680007e820001e902a58c007a408aee625048340003ec152c180111044531490cee6250c86918000f90595510600465aad290cee625148d230001ee08000122152c0c00910aa20c008c8000094eaa9486773128e4d1f018000a4e800011a10002e74de554a433b989408b60f74a71634853a7fcac29307ba728b1a429d3fe5614952c0c0094be03000149d74e516354b214e9ffac2521ab17955290cee62504e6283dd29c58d52c853a7ffac29307ba728b1aa590a74fff58524000094be0a58c6005254b00c00a4ba728b1a429d3f9584a414b00c00a4a8de554a433b98941398e918000f95441801196e949386773128e469b000023222c690a74f2b07c9aaa5949364d06826286852c18011c75634853a72b0734084b50d06aa20c008ceaa45a5e8d0000012952c0c0094aa20c008c80001299554b1696c9bba05c9661a1b4aa58c007d0919d40d253c4003d84546750680004254b0c00849e2001e4248786672434680017232f0f0ccec8dd6d00800849172f0f0cce9748d3c4003e48e8cfa0d114566503404a19941ba54000043110cf6cc486b4500011902591867b6664681aae19ed992d90d18d214e9cac1dc29989f41a02b868466276434687310d08cc4f48d00cecda06e80eed8ceccc834d0f1ddb19d992e906800021230d04eed8cecc96221a962400e6404641556948a0901a08284d5a5228240d0000ff8112c2400ff8155a5228241a2584801fd020003930165514002cf2007c5885515a522824340001fb02962400e44052c090044c14a96c0f0044c100004485880167700296048023a0a5812008bc0be48ad291432344b09003f20400071e0200008e200008882a58300222080059d40080002360800022d02322b4a450c9a00007ca589003a52c09004652a5b03c0119000045162005ca5812008ca5812008c9c8ad29143207c03000159d4b024011952c0180159d00004642456948a19d0000389016552c1801161000b3780151452d434258900387014b024011214a96c0f004485880166d00296048022609c8a5e8d056208008c8ab4b229649a119259848027319254b661e009ca64c0d004649ebca5914b65a110400464b4b272296c9a00007ca589003be0756200599400a5812008c951014344b09003ce0400008a2001663002000046c132881a340000f94b120074e8000232c400b94b02401193a2944024d0962400e9d1a5a0686844080119156512d0091a328001726292850d009a44a34680000f94b120074aa00008c92c090047854eaa44a093400007ca589003a400004e54b0180139000046496048023276f552250cb400007c84b0240119755229a50c9a034b28d0d0d156512ca091a000004a54b03002525aa944b2864d0dd52c0300293202002524ede554a259452d0962400e1810232750d0962400e0810d5ca13e8d12c2400f92960300273a00173a296509c937435a54a594282764d009651189c91a06daa94462764d159d40d0c50aacea0d00002020a9618010104587866724340000e104ca0016370034a519787866764680001dc20000252a58180129000b900002523452f0f0ccf49a4b1200750a960180149d15769452f0f0ccfc842230000ace80000292a5803002b3a169452f0f0ccfcec226000149d1aa5806005244e5a52d14bca43c33433b22ba2d8b40001721979487866867645740511a00005c8cbca43c33433b22b94288d0000e9000172217468676457a41a1828380d3859851530340003ca040003e2054b1800f881260d2940007740b1002c4200445b154f0d0000116152c18011610001db02c400b90000478400011905e34000008ca960300268aa3340d2a60300273aad5cad035a0c14dd01106261a680003a205880172d69aa1a000008cb426a8d062005cb2b4650d0095194681b6aa9518934000008ca960180149d179554a8cc81aa5803002b3af1000f920af2aa95199dd6baf1000f504534550d0000464f86000232f82978c008cbe180008cc04003cc10e4bca2292340001190000232a5830023200008cbc4003e47534b2f288b49ace02001f22a3a22e8688d0a06b454685068000212a5860042490f0cd04868d31002e74a72f290f0cd148d000004a54b030025262005c800012939794878668a4d014b00c00a4e8b79794878668e5a233281a6a06650680001cc2c400bef0074000212a50cf6cec89748680000425433db3b225a3721a69b33b225a2b20d343c67644b4645a41ba000042410d04cec8968c8a221aa59800e0810853c06a8aa71800ef0456cca0680007982a58c007982a71800ed046cca0d052c18011a1a50cca1a04a544180119d546651a000004a54b030025254418011900002531994d14b0300252f80c00052754b1800f610000e968000232b0cca0000094be0a58c6005254b00c00a480007c94b3001d252c0300292a58300232a2ccba054418011949366d1a1ad198c3435b0882002323e4a2d98c191aa71800e93c0d054c1a08020042755c33de868030506e810d046048682a4c501ba8b3a6681a0000f90bbb9b3a6320d6da2286837773674ce43426ce9882481bf40a790154869401a000cf60152f0019ec0200063b8029246b40358dc001c480920aa5e0033c807f053a055a5352491a6406b1aa5f800e1c054b3001c38080033b8054b3001de80a9660038d8054d9d99954d492468440d63700070a020003850178552f0019d4020003bb010001c64029ddd19d99954d492469441ac6a97e003830152cc00706020001068100067300a966003b90152cc0071700a868277746766655352491a910d06343000908222a966003b7010001db80800a3a80138d0651920c0025c2a91800ed406959e754d0000013963418004e46483000950aa46003b30100001397bd9dd0c6830009e307ba2a58f3002b2e8050002b308b9ea58f3002b3aa59800ed810001db02c80066b008000126155a37b3ba000009c9ac6a97e003a58dc001d2d80066900b1a18004a58d01800566057b3ace48052cc0075c08000eb81640032400009622f675149d01920c00248b1aa97800ea817a69dd3401920c00252a91800ea4074ece69a14a32001984022294651af8a80009e2e8c1ea5bcc009e3a800012616354bf001cf02c6e000e78112b8d2a369af8a80009a2e8c1ea5bcc009a20000268c22e7a96f30026880001296354bf001d2c6e000e9000009c9b8a5462441ee8a963cc00acba014000acc22e7a963cc00ace800009c800012952cc00748000e91a197714a8d4ebd66454bf001d200004a495a5764624d06354bf001c702c6e000e3810a5514624d83dd152fcc0094ba0a0004a61173d4bf300253a0ad2368d7c540004e5d183d4b7980139d83dd252fcc0094ba4a0004a475a65a4624d7c68000910ba307a97e6004884941c1191746be340004a5d183d4bf30025200004a61173d4bf3002520299191493653c0000a4eeec22e7a97e6004a47460f52fcc0094b5e2e299191594a6e86a000525d014000a4ba028001497ba303c000a480000525d183d4bf300252422e7a97e6004a5d014000a49168665c532322f3ad9a3e3b23229237958ec001ce08c882a0d73d4bcc00850b9ec6a97f8010a163d4bf001ca090b0d0482486ea0001061634c0020c2c76000e924bc9c34120d2365000049184b0000922e7a97980102173d8d52ff002042c7a97e003a494f2f270d0483c9a031a0600149d52cc00746020003a30100061d8022ea9e5e4e1a090445adb1ea5f800e924bcb49c34120f2340c6830009cea966003a400074800324544bcb49c34120889ac76000e2123420e83598f52fc00748d90d04d082c868354b3001d20979386826841e468048100094aa46003a49a725e4e1a09a10444d3850006310094b3001ca80b5e0340007140a97800c5e010001d502581ba28000e18100062d0094b3001c880ac1a145000074408e1a04440011304cadd8d1a88880023200002443b340000139ddd000084b60019200008c9caf14000009c800005240000292e80a00052400002920001096c0032400011950af17774076955340162d468022c5a9a00b7b17a0ddd000084b60019200008c9c742f62c9d0094943435afb2b18a448d68b2b2318a4c8d0016541a01503001d24b06f6b2486e801311906f6b348d0041501a0538c00734092332f2092069a17773665e41a41a40800204236bbb9b32f20d21a6c0800218966231ddcd9979044468c3ecc4642bbb9b32f20988d1a0131190aeee6ccbc82626817773665e5941e41a14b3001de0a92618e80d052cc007682930c740d634c00206098a52f0019b808000eb04ba39a618b20da5190300080823ac1c13a39a618f21a00008b0b9ec0008b08c818004384b31190704e8e698626237752280008ce8eb53493104eee8ccca6260e26800009cc6580002731939fb000272490001198cb00004e43d7953493104eee8ccca6261220000139000013973c60004e48a00023200002724d742a6926209ddd19994c4c24741b52cc00748000e952c853a7ac1922a692625e09ddd19994c4c244d190300084ac3c13bba33329898188686000084b75a6621e09ddd19994c4c1446b9f80010c7529660038840eee8ccca986260220d07430002089503001d8923dbbba3332a61898188683a18001092a06003a5261edddd1999530c4c1446829c6003a53bba3332af2618981883448552f0018e80820a701a1c40038e0473034388007140c8b3069ca0003860422b0c3286800008cb1a30008c8000e081000023c264e1b46831a0c00278ea00008d08000eb811270da68f80c0005275a64c18004d198200233acd5f270c487c060002920000149000005258d03000a49930600139982002320000149a6af9386277468d8993864624d00001398cb00004e4000009c80000139371270c8ccb434c32ce868c68c00233a10c77a1ba19118004647c93863b24680001297c180009486446001192555249c31dd268222f2834243af6868d35865e1d7891a0000094b1a18004a4000025265e1d78934844c000293ac68180052740000948b697875e6442230000acec286000149d3280600149a0100129d66c2b697875ea74282a0344519b332a0920680007f0b1ac001fc237741d06863460011616508677412435bbaf4000f918a3219dd0591a0000252f830001297c18d6c00252f83000129820007c86ea23219dd0693400004a4000094b1a18004a4000094bd0003e457751190cee83c800004a5f06000252f831ad8004a5f0600025304000f926aa23219dd069d1a690cee8c82c8681ab420e81ba02ead08248340002120c23ab420b21a040c54068062a06b9f8001061650229a3a18e835cf637c002042c69800408431a60010e130c23a18921ae7e0004310000863a0000214212b08e862c8d73d8df00084b1a600109000025218d3000830852cac23a18d26ca309b1be600149849400029329c22c6f980052758d3000848000425ad78b8a595847431e5ba07ae8ce6248340002120215d19cc590dd000084804a42ba3398d234062e88c624834d0857446316434000046404a42ba2318d2340d4ba69485744631e4d7a0a900c3401b2828c48061a01aa828001b18089615d00c1901a1e140029fc012cccab0ae8061c81a058acadacccab0ae8060220d0c500000848361db59995615d00c0c434128001ad8080007a40f2997876d666558574030511a0000233a00004a4000748d3492f0edacccab0ae8060e26800008c800009cb5c180027200004a40007486de925c90000084b5c06000ace80000948001922de925c9d000084b5c30004a7404ba6e8dd06c860009492800084c2ce4ba6926800009cc22c0002720d90c0012925000109b7b392e9acb400004674344b9d68d0095d5434059875d1a00006c80007ce9a9987524d011b141a0223628680930d9a34194000df81054cc3612682a00002720003a468b6a9986c64000001496b8180029200002720003a416d5330d8ce8000009c8000e905b54cc3633d2f4d73020013999001b2465b54cc3633d3a0d7060009ce82a661b13593545f146a76a0680007982d7600079820001fa085d5b4ec9068d71800233ad08784756d3ba435f0c000458595aec000fe152b5c43c23ab69d9d721af835de0008cb5c60008c80007d09ae30004584d71800232d32b0f08eada76742235f0c000464000119d6bb0003e400008c800011914f2b0f08eada7674626be0d77800232d7180023200002720001f26b8c0011935c60008c8b8a7958784756d3b3a5136db5c60008c8000232f8000f9d6a03332ae29e561e11d5b4ecea47580007c841878476756d3b3a110d829b9001f2f5372003e443c23ab6ab1d9d0886e8b39de81a1a1d5b59ced906ee82eadace767548361000109408002123e8786756d673b3a110d84000425020008494c433ab39d9d7235aec000f9d534ef40dd6bf0003e4ddd534ec9068000425ae600084b5f8001f270eea9a76c8689314068019995309034012363332a6320d1571001b235c3b63332a6521a68000232e20036472d0ed8ccca99c8d3430ed8cccac899c86a220008ce90b290ed8cccac89822345e82a01b4a25a58412406ba0007308d8b4b082481bae8001c424775a5841641b0200084c1f40010974000e9d1433bad2c20d21a41f400109d73f00072241ca433bad2c20f23481000425f06000252e86000e91f2a2965219dd696104c4d25a41d01ba4cecab482c81af8000f915bb33b2ad20d20d7c0007ce8e1dd99d95690790d52f001910310a1009f401aa590a74f5831e04853a4ac18f0212d19009d900d0853a4ac18d02000c681d1562c2ba5a32013f203452c853a7ac18b02a5e00316054b3001d60a8ac2ba5a32013f20694a429d2560c48100062408000e9043a2c2ba5a32013888340000830a96429d3d60c38152f0018702a59800e704413a2c2ba5a32013988680a660030a062e7f000232d12704e8b0ae968c804ea234029a429d3d60c1818b9ec690a74fcac232c32704e8b0ae968c804ea268345330018103173f80011912704e8b0ae968c804ea200000029229a429d3d60c98b9ec690a74fcac23224e09d1615d2d19009d474073a3332a320d20d041c33a3332a320f21ba052f0ce8ccca8c822236500004a612c000252052f0ce8ccca8c82226c24a000149d000025329c22e7a97f98014994e1173d8d52c853a7ffac29329c22e7a97f9801491372f0ce8ccca8c82228c272f0000a4c6740001499c0001299461373d4bfcc00a4ca309b9ec6a96429d3ffd61499461373d4bfcc00a488d9786746665464111d0528c61a03494853a4ac192000c908c61a0680001f20734630241a0d688373463064340634853a4656119619483734630a468248c8260481a05eee8c8260c8341ad10eee8c8261486838c5401a04d31d00d0534c74068072698e81a343b2698920d6832413b2698b21a0000464c7140023224c413b2698d234034d4d3cc413b2698889a698e05000a4c4800119d24eeae2a69e6209d934c545a214e9ac151c02c2f61782c271a2400d10bcc2f27e74584e354803442f6179473f3a2c271ae40365051c82ae2baaa39f9d16138d1880d0414000746026354b20ca23a506fff1db808aaceccaeaa8e7e74584e34e206be0003fe040007420250a000076a031d99d995d551cfce8b09c6a441b08000fe810000fe810001cf809cf6354b20ca23a506fffc80c0b1aa5906511d2837ff8ecc04908ecceccaeaa8e7e74584e35621af8d0001230494c50000fd8128a83920020102b92b08ecceccaeaa8e7e74584e35a235ee8c3c00094ba0a0004a4000096308000fc813a0a00048c14020021e0ada5611d99d995d551cfce8b09c6b44d21173d8d52c83288e941bfffc922e828001290000252f8000fb813a2c6bd64194474a0dfff909845cf6354b20ca23a506ffff242094b774fa1ee8c3c00094c22e7b1aa5906511d2837fff9297c6800094c60003e4e7b1b15906511d2837ffe4260f7458d52c83288e941bfffc9494f9b774e4e928f8000f9813a2c6bd64194474a0dfff909061173d8d52c83288e941bfffc95095619468000094a30001f273d8d8ac83288e941bfff20e0c1ee8b1aa5906511d2837fff926129ea21b494df1740005640000948f8000f96ba2c6bd64194474a0dfff909845cf6354b20ca23a506ffff2525bca88625a00002528c0007c9cf6362b20ca23a506fffc84c1ee8b1aa5906511d2837fff92935e544339b2d00003e75a83920021325e1b46ea10001f2741400094a010010e15e7751af8d000129dd840007c85d6451af8d000129000025200004a610001e503a8b52c9a6be250001490000253a41c90010977752c848de800012900000a4be0003e4e8b1af5906511d2837ffe42453ccbba964675f150001396a0e480084ba9836424d3d00002520000272f8000f96e8b1af5906511d2837ffe42453b9a9836465a0001f608a2b1aa5906511d2837ff8e440489aa0dd40003e41250f90b089a4868000232f860002320001ee08000238892d2b0b089b48d000011934e9e5a561611379340003cc1090d0b089ac8680e1611993590d00965a561611993791a06daa96958584664d113418d52c83288e941bffc74b74379552d2b0b08cc9a6294d8000159d68a002005247ec7bcaa96958584664d51d0000fc743e2c26e834f8000f44e7b1aa5906511d2837ffe424758684584d6435a0001f2000109125e561a11613791a19a140d91400074e8a00007540c777668241ac6a964194474a0c7ff9070400077826354b20ca23a5063ffc8582c6a964194474a0dffe3a6048eeecd0486ec2000212a540200212baeeecd048d00001298b1aa5906511d2835ffe424c6c564194474a0c7ff9098458d52c83288e941b3ffc93095aa5ddd9a193400004a6100010954000048850080084ade54cac23bb4720000094c58d52c83288e941afff21294e116354b20ca23a506f3ffca4b1b15906511d2831ffe426116354b20ca23a506cfff258973af2a65611dda047400004a62c6a964194474a0d7ff9096b1b15906511d2831ffe424b79532b0906eed0226dca000094ee8d7dcfbca9958483776831d8b1aa5906511d2835ffe424d8d8ac83288e9418fff21242cac240bbb45235b080008490080084caa9584817768e4d000009cc58d52c83288e941afff2126c6c564194474a0c7ff90925dd54ac240bbb4089eb6354b20ca23a5063ffc84800042775a53cfbbaa958481776831d31aa5906511d2831ffe41111ddd5a09068c6c164194474a0c7ff909d2ac2bbbab4321a69bbb426920d343bb426a0320d0a2c5a501ba31aa5906511d2837ff8e30516940d0000f9528b8ecb5a0d3e0003e473d8d52c83288e941bfff2125586765a24340001f3a000084925e19d96991a3e0003e508b9ec6a964194474a0dfffe4a4e7b1aa5906511d2837ffe42529e5e19d96a93633a0000a4b508b9ec6a964194474a0dfffe4a468b5754f2f0cecb5c884e5173d8d52c83288e941bffff29294e1173d8d52c83288e941bffff2920000252129c22e7b1aa5906511d2837fffe5254791754f2f0cecb423a1bb322d120d3e0003e414e19d9916990d170aa48ca03470a0000ea814cecc8c481a00003ca06451a5d19d991990686280003c60400020e08609d19d991a90d35000020a0d290a74d60a912504e8cecc8dc8dd09020042486a2928274676646113400004e6116000139090200424d7b452504e8cecc8c62d1a3dd1001f3af52504e8ceccae8c223439e60004a4784007cb9e60004a5ce9e4a09d19d995d18c4d3400004a47ba2003e4000094abaa7928274676657465168d1ee8800f9d7a9892777428a46873cc000948f0800f973cc00094b9d3cc493bba14726801ddd16090d088200424859891777458a46801ddd0d890680d8eee86c4869a11ddd0d891ba00004a4d31aa5906511d2837ff8e9226a5ddd0d993400004e632c0001390000252000009c98d52c83288e941bffc7486e2a5ddd0da91ae7830002b319600009c9a49e5dc54bbba1b73a0c882a0680a0a83741b505436280008cb434151b24000464000119d094e83a6e800004e4d348abba7412549467400014900001390000029200000524a2bba74127411da80d08876a06843b50680946986823b24342a000023882624a1a08ee91a34000046414531250d0477c9a00000464131250d04ae77c8d0021a08ecd990d7c1800094e81b2624a1a08ecdb91b940ac2f61782c20d001a3120ca62b1804417882f46a605840c801ab18906d3158402a8015840220bcf81585e4fce8d4c0b0839006882f61784947463f3a35302c205100d541412054c55534947463f3a35302c209101a0003930112c4801c9808000e0e018d0ccaaa6928e8c7e746a605841a20698b62a963120c1a990d81d85133068000404173f0002120b9ea58c48366a643205cfc0008640b9e96690042410ec3c36868000438400020e0a963120c1a990b81000085c0a582401070492f0f0c48d0000850b9f80010505cf52c6241b35321502e7e00042a05cf4b348020a0929e5e1e199365184dcffc000a23092800051194e1173ff000288aae7a59a40103052c12008182962400e24075d18906531544024a002a880542ea9e5e1e1a94a309b9e967e900526124b1448029329c22e7a59fa401494b00480292e7e000404100008082000387014b00480292952d83120c03e994900000a22c18906d3153c0296009005316400a9e01a1dd53cbc3c353a39f8001090000848000e94b00480292952d83120c03e9949306241b4c5499002a64eea9e5e1e1a0796839e9669004252c120084a589003a41890653153a002a45d53cbc3c325f2d073f00020c200010610001c080ee8a7754f2f0f0c51cb4954b189060d4c8240a42a58240102123ba835cfc000862e7a963120d9a99038173f00020702e7a59a4010c490f0cee48682a03120c1a990980200424925e1e19dd91a0e7aa23120d9a9909d73e388010995a997878677a4d915cf52c6241b35320102e7e000402044d67506800041c108cea1a00010973d4b18906cd4c8682e7e0004341a524b33e8d84a80004e7740000930a589003a7744a50a8966724d84a80004e400004e400004e4000094a589003a400004e400004e54b1890601a9939000009c85a544b33b2109d00009ccd00004e749808009ca6b1890601a9939a3da544b33b349b000124613a0001399a00009c83dc5a544b33d3ba010b512cce50c9bb07a59a40109ddd695259c99c91a00002531800084c22e7a59e9004a61173d2cf48025308b9e952d83120defa64a61173d2cf480252845cf4b3d200949f6a659c99d93400004a60f4b348021200004a4000094a963120c06a64a40000948000094a5e54cb3933d20000094c600021308b9e967a40129845cf4b3d20094c22e7a54b60c4837be9929845cf4b3d20094a1173d2cf4802529ccea9967267a75cf52c6241b353212e7e00042748eecfa0d0e7aa03120d9a990973e1880109247767d0d0e7aa03120d9a990939f0c40084c9877672468000084a589003a5a142a661dd9d9354504655068000425942643c332921a000109000044849604802242497878665646c658000273b0800084eb44ca876655a64d8cb00004e400004e610001090000139000009ca5804802724a876655a6446460000acea5804802729604802324b120074ee8c483298a2a01d2c543b32ad33a00010911d9d5956990dd840004275a263b3ab2ad3234000094c200021200004a400004a74952eceacab549ae500004a746dd9da97675655aa5a34bbbb32ad320d2a166035450624194c50700f8a00283805c3037940003cc10624194c5050080007e8200282804392834960fc0008508d3a4340b9121a00008e30400083087c30001193ac340b91234000119d83f00021200001194a986817264d0000466327c3c0004e608001090f8600023297775530d02e5cb507e000424121e1a05c990d41000212090f0d02e4c8d1a747264d06e8000084a43c33932321a0c483298a9d0015225a81a026e497a0d0d38786724b64346e8a50f0ce496c8d000004a4000094a963120c06a64a454f0f0ce49749a0642850369411dca341a00010952c624181a9919d251bb9468682a23120c0d4c8ca204008cb6cbca3b9432349470002188a88c4830353232881002336aa5e51dca29347c06000293a0000464624194c54800a917977552f28ee5022d06ac774b28243403ddd9ca090680e1ddda1695d4d2d24a069c4346825e1ddda1695d4d2d24a06a4469aa4aea6a4969235c80d0a58c4831a98e95967665753524b491a31034d0000e94e6ceccaea6a4969234a20d00001092963120c6a63a4c1b9b3b32ba9a925a48d38868683120ca62a4940054b04941b9b3b32ba9a925a48d488d04b01200948c18906d31529602401296400a949a292837367665753524b491ab1340000094e83120ca62a4000094800a90b7a292837367665753524b491ad1025809004a400000a4b06241b4c54a5809004a59002a431ede8a4a0dcd9d995d4d492d246bc7434624194c54800a912506e6ceccaea6a49692503562362145180340018f02a58c4836a631e04300d19000c681d158b18906d4c6340b6c068d80062c0b1b8003ac16ac6241b5318b02c781b4a3200189020003a4162c6241b53189029d941a00010611b000c3816370007382d58c4836a630e05423b68680a58c4836a630a075625611d891a000018302a58c48301a992951a395847664d01aa58c4836a6302040000948b6a3958476a400000014900064a963120c06a64a4645b51cac23b73a039d96b41a08386765a243740a5e19d96991b2800025309600012902a79786765aa4d8494000293a00004a653845cf637fc0029329c22e7b1bfe0014994e1173d8d52c6241bff5329226eea9e5e19d96b9461397800052633a0000a4ce000094ca309b9ec6ff8005265184dcf637fc0029328c26e7b1aa58c4837fea652446e7dd53cbc33b2d08e83346501a4ac80064b163120da98c94d0ce8c481a0001f209d5a19d199068356215d5a19d1a90d014b1890606a6465464a15d5a19d1b91a073432ad2c2ba5a4a31f9e1a98138d7881a06eeeead0cab4b0ae96928c7e786a604e34308341aa30f02eeead0cab4b0ae96928c7e786a604e3470868100fcf0d4c09c684401a0725a4a01f9e1a98138d2880684b4b09692807e786a604e35220340419d9569612d2500fcf0d4c09c6b440d1a5d5cd9d9569612d2500fcf0d4c09c682106b41b20e05d5cd9d9569612d2500fcf0d4c09c68a10d0000232d718002321262520e05d5cd9d9569612d2500fcf0d4c09c69211a01a2a69262520e05d5cd9d9569612d2500fcf0d4c09c69a134d6b8180029312000467449dad4d24c4a41c0bab9b3b2ad2c25a4a01f9e1a98138d3c2d105e20bec006882f30bcc00d082f6179803444152e01a7c28001a7809c06858516b0340000f4810000ed81f1460d0c500007c870d699400011935a31a000025200002442d70c00122100004640000252335f128000a4eeeb5c0c001494840009632400024893b6ca94df1e8000a4ca7800014994f000029329e0000526536bb1800292988001246680004a496b65d0000046408351a0000119019946be2a000273bba0dacca6be2a000272000027200002720000273a16f59b5a008d35434688c97944d246e80000252254d24bca26d26cd00004e672c000139034eeea6925e513796ece5800027235a4666ddd4cbc0baa688e8048ea51a0d06a43ba94121b08e000129d1500007c8cbc3ba94323612c000252012d2cbc3ba945268689787754d28a468ca296a06809baa5e834070eea964868d0000f44344bc3baa5b23400001296b860009480007c81492f0eea9749a026a5e81ba0d9d1352c9068000425ae600084850ee89a96c869b04000848469787744d4ba4685c6ca0340d1a194d8903407174686536641a6808474686536a435a00002321938474686536e46c90000948e9280012900a6938474686536113774749400094b480b7a6938474686536313a4880014941d396a0005240000149920001293a488001490e665bd349c23a34329b28e931500d1798a80d69b432989206868b4ecd0ca62c8340000424108ecd0ca634868d000042432308ecd0ca63c8d6b40003e4000094b5c2964611d9a194c444d000009c800004e5cf18001390000f90000252000013916d4b2308ecd0ca626221228000565a73c60004e7478c9b6a591847668653151

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x40000000000800040000020200080008002008002201001032889000000000020001800000808002000200080200088040040ca2240000400000800048000020200080008002008002201001032888000000000400001000100808002000200080200088040040ca2200000400010000040000020200280008002008002201001032888000010000400001000000808002004200080200088040040ca22000000000000000000000202000801080020080022010010328880000100004000100000008080020002000c0200088040040ca2240000400010000040000060200080008003008002201001032888000000400002000800010008002000200080200088840040ca22010000200000000200020002000a0008002008002221001032888000000000020000800080008002000200080200088048040ca2200000000008000400000000200080008002028002201201032888080000000010000100080008000840201080200088040040ca2200000400000000020000400200001008042008002201001032888000002000080001000100000102000200082200088040040ca22000000000020000400040000040c000800208800220100103288a000000000080004000100000102004200082200088040040ca22400000000000802000200000040800080030880022010010328880000000000000000008000001020002000c2200088040040ca2280000040200000000000400080080008002088002221001032888000000008080004000100020002000200082200088048040ca2200000400000000100010000000080108002088002201201032888200004000000010000000020000040201082200088040040ca2200000000008000400000000800001008042088002201001032888000010000400010000001020008000200080200188040040ca2240000400010000010000060800200008002008006201001032889000020000000002000200020008000200080200189040040ca2240000000008000400002000800200008002008006201401032889000020000000000000800000208004200080200188040040ca22000004000100000000000020002001080020080062410010328880000000004000010004000a0000080201080200188040040ca22000000000000002000200020000800080030080062010010328880080100004000000004000800008002000c0202188040040ca2200000400010000000000002000100008003028086201001032888000010000400000008040008001000800040200088040440ca2200000400010000000001000200040020001808002201011032888000010000400000000040008001000800040200088048440ca2200000000000000000000020200040020041008002201011032888000010000400010000000008001000800042200088040440ca2200000100008000400004000200040020001088002201211032888080000000000008000800020001000800040200188040440ca2200000000000004080008000200080020021008002201011032888000000000400000000200008002000800840200088040440ca2240000800000000000008001000080020021088002201011032888000000000000000000400080008000800840200188040440ca220400020000000001000040020002002000104800220101103288800000000000000800004000a000800800041200088040440ca2200000000000200010010002000020020001068002201011032888000000000000008000400008002000800040200088840440ca2200000400010000200000000000080020001088002221011032888000000000002000800040010002000800800200088050440ca2200000100000000200010000400080020020008002201411032888000008000000000000400000000000800800200188050440ca2200000010000000000000000200200100020008002601411032888800000000200010000001040010000080200802008040042ca22000004000100004000040410004000020080200802010010b2888000010000400000000001840010000080200802008040042ca22080000000000000200020010004000020080200882010010b2888000010000400000000000840010000080200802009040042ca22000004000000000000000010004000020080200802410010b2888000000000200010000800020210004080200802008040042ca22004000000000000000000000004001020080200882010010b2888040000100020000000400080010004080200802009040042ca22010000000000000000100020004000030080200802010010b28880002000000200010004000800010008c0200802008040042ca22004004000100000002100020003000230280200802010010b2889000000000000000800040010002000800800802008040442ca22000000000100000004020002001000200600200802010110b2888000000000010000000000080002000800800802108040442ca22080000000000000000000000001000200200200842010110b2888040000000000000000800000202001000801802008040442ca22010000400008000000000000000800400200600802010110b2888800004000080000000000000004000800000802008840442ca22000000000000000800040010002000080020010806010010b2888000000000000000000000000008000200080042018040042ca22000000000000004000010020001000080030010806010010b2888000000000000000000800040010000080200800108050042ca22100002000000002000100000004001020080200042014010b2888000000000000000000000000008000800800800108050442ca22400000000004000400008008000800400080040802214010b2888000000000000000000000000002001000200102008850042ca22

private def base (i : ℕ) : ℕ :=
  (baseData >>> (210*i)) &&& 1645504557321206042154969182557350504982735865633579863348609023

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

private def groupPresenceData : ℕ := 0x1f71dff8fffffdffff8f3ffcfef1f387fffe7dfbfffe7fd83ff3ef3ffffe3f6ef83bf7f4fffbcfff1ffef6ef87f31bc0ffdffffe3fffe3e980fffffcf9ffbe3fd3f987fffdffe3fff3bf3fc9ff7fbdfbc8fff77e74ffe63f72fe1fffff9bfa01fff3ef3ffffe3f6ef8f6f3c7e770fef07ffe77e7f8fdfefe70ff6206ef7f83fd1da1f5f35e1f9fc00f7eddfd7fe51cbff3f37e7e0cf7eb8ff77eff74f5f3f20fdcc783ec07ff7ff7e3e336fac3df7f3bc1ff78fa3c81dffcffffd0e7ec7f7def01e67dfffee3fee7cffc0fffffe1eee3e0cb1f707fbde371f1e001ffa3df9fffbca3cbff0ffffb37d63f9bf3f5fb9ff07f93feee9e9fede3fdcf397033deee687f0ff7f7cf87fa9c02f3f79f7078b6560fcc2ff3c3ec3f701fc87cffff1e3dc0f3de43e01dffce7ebff77f43fd3cf83400f99fffbff1ff73e7fe079ef21f01ff7bc6e3e7f

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x39170add7b4b5e6a0d119b729e3dc4782afbddbb896aac8d79abb51a965139f938e67cb493521638c5687b0b60bc037e6f65e13ae72cdf5b4b5a67ccad8a2ff5d4b495e2a451a9cd2ea4d46c89d069fa3be720d919b3065c4ae945266470878fa1d23445f0af12c1f43705707c0a00b000

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (11*i)) &&& 2047

private def guardPresenceData : ℕ := 0x2000010008080048803242000800204088040c60ac00a000003b0806000030400180004841006000030000988000040800080462040408106000030204181020c0a106050830284181420c18106050810204001020c081060c0830284181420c0a10605081020420e8001142004a10064040324201b0010d90006c0043644119200d9000100000c0003030000c8102d280502441010002000041c801b000240001e08006040030944000021c0900002000040000360001b0000580002c00bc830526184290021200020000210000080040ac024c40125900200000160000b60009b00428002024000d60000900300001828000440042200c31000340001a0300c9086000800004241201e00100000403200019201148000d204079020190000c90086480030061b0e004e800264800640023a0008280006400032400190000c900064800320400020001a0800d842820410301040300240080000410022000400004800360201b200009009640023240080210002004340821a44105000c85000000802600100c004010021400092000028010d4000080010342053a1088000600000310220680080900040000a2400248201a80009500208000100008100020000001020400302001890608009841840108c00000200040000220000c008c13000010000400002200c100c100400000200221046000080040400202d91090d800364401b2212931000400402400010000090086508202000012000c80006480432401ee42103b1080108380803c0401e090084480000801c1200004004020400ec40008104240021a00022c410001000008381081de84001a1100d0840400000042e1020f00101e1080f08407c4203d2100120010d0000600023000000041f0840fc42000d0800684003420784203e2100068400342001a1080d08060000060000740104900808000088018402042600060000244000b20009b00042040310208760048000410000080000200038210000080080000440106a00002081060001c8200c000062082264008500122a0060400231040c040082200411001048000002001000210080200000800183b1000480384043c320102b0084480400003c12000000800280010000e80007400030c88236001134200081030c001c600001000708003c4001c0000c12007090005400112800a94000d0101f80817c841248108f418602040cc840664200f210079080014203e0201f2104068410342001a1080d080110020982280810004084120400880384001c2200002000288606001030410191040c88419200036008195003ca001fd01030000190004680000740032200784003e2000044003a4101c20840e04064400320081910420880160000c1a08200045c682383411b1008309005c480169410b801824800086820634103200002888120800108001230010c04029801010006000010200200c008d4100000849900000020840000000800900204c0085000222000d008068840200218a20008008040440c140066808b7404048000260101320840d001c2002f1000002004520804800024401128080008003040010c00087001a50c0820200400008208208040100400c41006608251080100000c801066000400000802004411c5908a09840e00010d41004800c188012000001000008080100840884004421622000200022500004000022000110000800004400751100200006a000370000000801c8000002000010129002840008000030000192001d0080f804002000500000010010480000c00006100998044c44005000038000000420002000010c1000000040404000c800874002100000400002000800000d208468040340001a2008d100010c00308201a41040000004001886004000001100008000344001f20041100084000200005220018000004000804000a410053082080204480032400e2180100000422000020010900000020880100200001100008801848203d0181e80c14400048200008002010008400010000022000100000880004400cd018040000598002ce000aa0011104020020a0800500000000410800008000063000440002a8020c600480000980002000018200210184880c06000000200888100050000a8201100088a00004000028000c20080a0000a0043500000c004321015b08220000008010c4000600000740112020c00004100002000054400118080d40004a40101000080004020010000002020200181000c0064218102123008460000040000100000900c040c004000200001040006008606400804000000800484230000400102000817304489c0258a100e608073040080020440002000011004384210400002200070000388021c400090100680810bc009000080800004000010007021000908140001080000100000c002680410a0024520001000300800024004100001100042044310200001000100410000b0000980008e2005150020000126020822000100000a8025840040200020040124400b22048908040000020400122032c00020000160020b200401101c00021a4400c02180e0024000008000040200080880484002422c12000400044a00002000012000090000400002400e8c1000800004800024027c8303c4181e20c141000484000090000400002400800004400000080000400148208ac100200000400002200404080010000800104400080000330040d84004400222000020002000088800010002080020a00004c200261000400002400012100080000480399061cc83000800004800620400082000410082080210400c830008080110400042001001007080130020980080000820000020400102204400806000020010180004000022001e80c0f48623b020900000c80026600000230021187c40000100080c00210000100000880004010822080d2000698007b0303d8181c0000800000480042600090000040000c000020001120000642003230000100000834202381010100100c00806006036020d8608e8304020020300105190000c0000742081c1040e00400800188410e420180000e780003c4101e009c4000020000340200c01f20102020008404100000800000890005c80222600068100310021880000030000184c00000004008000060001d000203800200001e0000c8000610404b20040400008000194402c200171000740003e0000c000470000300001a8000d4004040002104118820072300e90004000422401100000090840484000020060008311000080120000020008c0004010813000000020102000b50c0390202c4210c2084450825880002000088080388800200001010042100310801804198410080000040023280000400404000400c0a2060004000100000a004200002d000381101c0880f044074220240000000402002029000168000780000084000421202100010008004000400c00000430800646101010000100000824000000010c581861c8c00100300800004000040c002460d1200040100000800004100020000108108810040010400002008020843000010000748003a00020d421478108881046208004000120200101000c88206440812000800002808014443d1810480000400403002072220080005888013000001a000ca0006580432400408000010096088000403180208c0002600003000000800004100cc0002640101000005002640000200000420042102cc003028400100000900420883c00008001002008001002008400400000010204080014000020080a100040001200088000080004c0002020000001000c00106000e044101600009002800000100001010009088448000240001000009001e20c0f106020200008000048027102001000801001400005004039220081009048842244084c1060408162000b00007040034110141004d0440304000c0100c1000300401a02002d00040080608001802082d081040801000000800009000120400640150010548001008005000110010200000040000d001a002001000010001244002000011000020000040000240040000300002520013800001000008003e0021b900012000000840044200020082100000800044000100041800018003cd8621ec2102100001082008600800051c0028e801cd0204001004000020001cb000f78100c2100600030000045a1013d0811e8404f4200800011c0008e8043006000420400080100008c00000010000080a20443102000800404000000409002000430000080140020e0000e000002100010846284040010408000000400002004010010080030800186001c300071820508001000010003c0101e20800382068230341181b08c002000700203c410146840c004170020001000008000002106011031000008020000002000802005180015e821f8020fc0100000400402104010004000028020c80020200141002160008f00087800872005100478800000010801000800002c00127400202001180000840014200490000000404140020a003e0001f00410100000800e021000400100400c020188808000800c0021100004010002000218000080000600020c00010000510000200014a000a5000030000040020008022000040010e0000090810c8404642062d1840000208460180010c200850000048002501104d08409000020000180001e00c408402000104000002001108808044005800c091091880080040462200200000400003003012300020044000030001012100090020680200001000001810008e804234023060001c0800c80203c000003000018460000000200100000c001620020c4000181000c0000b000058007ca303e5180260402300009c114c000018885ec0400b00085a0000800004802134002001098008000021334000c000010000080203300009a00408000088009a00008000064000300021c0100e0081c9001080002000002e080c5000638002b00015c00084001430000180001d0000e801080000122040d10002000200401802038608040002c1800980000c0000680026880000400002000000820304201c0000200400000010010020010000108080440402202000d082200010004082000850000000800240001a10082008030800300001c0064910406800020010180000100040000280020800011c001a1040d082069410346081040000400003400040000920c069061e20009841878800002000830000100002800110000100000010800084460401f8010fc008010842040204080000910406880c800001800401002208004040010000440001000810100020000008001020001b46033c0000100806802004000802086710012001004000020006200837042100200100000c0080e802134018102080010006880030006380130c002008010040024200001000080040244101000c000000084105000002000001000e00003c002040008e00487800804000100000c0000488003442018002000810004041000010002880000088003440720303d018200800020408020000100100880a000000800210000400000c020838300010040000200000038103fc004418020000078000b8c001e0003c8421dc2104010000100000802060000020041f000008000300080300001000e64403b220980000cc88100040900000010028000008000800008400008000103000598004cc004070000080080830401000808000c000342101b10820804584020400200300008100260800040200301019c000e8c20254000ba0009d0002e8004401002000108000080001a001f310800800008000920000200000800200040198000ec00075000380004082130410260002010600180000c0000600110c010c00026000000040600203a2101b108033080840007000000800080000280000280041400030000110004c800001002108000800080c00020000e40000500102c00040000080008500000010000080100400442040000500002bc0015e0000042000400000041000204001000008020000140000001105c00140000504003a22009000908884244408541062200170000b00007001035100140044d440030000842001000000004005800d01000040000100095000020001200405040048010141000a28000e04008200240080a08020e8404022010000082000100000400001010015000050415040054010108000000204020130100008840044221221001108408841004000400051200389000390001000021000250002448016240082200201001600000100000c008768443846201400001084008c010000e70007bc10060840300018000023a1009f0808f84027c2000e000008400042115000040000200018d000c6c00734100200008d00046c010c01808008000040000201601087008008000840000001012008000460000200180040e0001300000210001088c88408004082000000100000800104001020021080108c00c460046304110800008000040010200061010000140000ad80056c000008400400000020400101000800004008000060000000841e0000040011010088080f80007c40041000008000f00027c00000800104003000431140000010181002200008002004000430000100000c00040c000100004200088000c14004aa000020000040001000005000ac0405e02050c00

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x5bc2ddf6edb755b96dc96e1b6edb5edab6cfb66db2ad916c4b615b02d796bab5cdad2d636afb55da9ed4569db4c5a4ed1d689b435a12d0167bb3b59c6cd9667b32597ecb7657b29d93ac95644b2058e6c6962fb1758b2c51624b0f5866c2f616b08d836c17606b01d7f6bf95f7afb57d6be35edaf5579ebbf5d8aea5746ba15ceae6d722b875bdade56e6b695afad656a6b495a2ad05672b35597ac9563eb15585ac15606afb578abbd5d2ae156cab3d586abd55aaaad546a95545aa054f6a71535a9954baa57527a91d47ea3d51aa8ad446a1b50aa83d41aa07502a8053ee9ed4f4a77d3aa9cf4e6a70d36e9b14d3a69533e9994caa63d3129854bda5e52de9614aea5652a29494a1a505272931494a48523a91b48ba45522290b482a3ed1e68eb472a38d1c28dd46ba3351968c9462a2ed16e8b5457a2a514a8a1449a21d0f686f430a17d0b2857429a11d08683f41ca0c504e815403a004ff27ef3f19f6cfb27cf3e69f1cf767b73d89ea4f3e79b3cc9e3cefa7753b59d9ceca7593a79d0ce6e72938d9c5ce1e70b3829c0cdea6e536e9b54d9a6c13599aacd4669b3489a34d1268133c99d4ce26693309974cae64f32298fcc6e62b313988cc4261f30a984cc2260d30197fcbf25ef2f5978cbb25d32e4970cb725b32d6969cb4259f2ce965cb2a5932c195fcaea5672ae9554aa65472a29504a7e537297948ca3250d28494049ee4f5276938c9ba4d5265931497a4b3255927491a48323991ac8be45322390ec86a42920d904480e3ff1fa8fc47ce3df1ed8f4c79e3c71de8eec7623ab1d18e6471e3871be8dcc6ce3551a88d2c68633b1998ca463a3191868c0c5f22f11748b7c5b22d31638b0c5662a514c8a4450a27713589944b624f1248904476237117889c43e21b10b884c41a2010ff87d43e61ef0f687a43c21db0ea87343861bf0da86c43561a30cb861c30617b0b885a42c21550a9852428a13f09a84cc25a12708f844421610908183f41f20f107383741b60d5065832418a0bf057828c13a091046820c0fe07d03c81d40da06702e816c0a6051026812408e04301a80cc05602100f805c02a0130058014005ffeffb7fb3fc1fdefed7f63fa5fcefe47efbf65faefd47e9bf45fa0fcd7e63f29f8efc27e03efdf7cfbd7dc3ecdf60fac7d3be91f40f9b7cd3e65f28f937c8be41f18f867c1be05f00f7c7bd3de5eeef737b73daded0f647af3d75eb4f597ab3d55ea4f517a7bd35e90f4179d3cdde68f33798bcbde5cf2c795bca5e4ef2078fbc69e28f107863c29e0ef057823c09e02efd77dbbddde4ef0776bbb1dd2ee57703b79dbaed976bbb4dda2ecd7663b29d8eec47613af5d76eb6757bab5d58ea87533a89d3ce9c74d3a65d2ae91746ba25d0ee867423a0dd02e7e73db9ddce6e6e735b9a9cd2e677313985cc0e5e72db959ca8e537283935c96e4972138f1c6ae2f714b8a1c4ae247113871c34e1870ab845c18e09702b7fdbfadfb6fd37e5be8df16f7b7b5bd8dea6f2b789bbaddc6ecb75dbaadd36e8372db94dc96e3b711b82dbc6dbb6d9b62dae6d6b6a9b4ada36d0b675b30d936c93641b1ad886c3b611afed7c6bcb5cdae0d6b6b4b5a1accd646b03575ab0d576a9b549aa0d4e6a6b52da88d436a0b4fda6cd2f6943495a44d2068fb475a38d1a68cb461a28d0e686b431a14d076833415a04d0167eb3dd9eacf2678b3c19dacec675339d9c6cdf66f33719b2cd866b333998ccc5661b2fd97acbb65c32d5960cae655b2a5950ca36503271936c9964bb255924c8f647322d914c88640b1e58e4c70636b1a18cac6162db1698aec5562a31498a0c4c624310d876c3361830bd85ac29613b099848c23610307182ec1660ab041816c0960330097fabf65f7afb57d4be55f1af797b2bd55e9af3d792bc75e02eed76cbb15d82eb5754ba35d0ae7973ab9c5ccae5171eb8b5c42e11704b805beadf16f6b795baadc56e0b6c5b4ad956c0b5e5aead616a8b4f5a5ad19688b4059f2ce966cb34598acb164cb215902c71634b17589ac49620b0b5852c2160eb04580abf95faafb57a2bbd5d4ae55702b6d5b4ad75692b4559eacc5642b1557eabe55eaae156eab55592ab5558aab554aa9d546a9e54caa4d51aa8b5452a2150aa8153ea9ed4f2a7553a29c94e2a6f535a9994c6a62530a97d4bca57527a939496a4a523a90d47ca3c51da8e9470a37519a8c545ea2e515a8a144ea2250f2861422a0d504281d408a024ff27e53ec9f54f927b93cc9e44f1277d3b29d84e9a74139a9c94e226fd37a9bc4db26d53609ad4d526a134e9a54d0a6753369994caa65132498f4c526153089824bf25e92f09764baa5c92e29704b6a5ad2d49664b2a58d2c29604aea56d2b49584aaa54129894a4a4251d28a94249f24f127693949924ad252928493248123e91d48da461224910485a4192028fd47ca3d91e48ed47523911c28de46da3611a88d0467232d1908c245fa2f917a8bb45c22d51628ad455a2a514c8a5452228513a89c44da25d12c894449a24912088f446a22510a884441a1f50ee875439a1c10de86c435a1a50d0865431a1650a284e426212108e84241e20d5066832418a0ad04481e40e206902880d4031ffcffc7fa3fa9fc0fdc7ec3f59fa0fce7e63f11f74fb87da3ec9f58fa67d23e81f30f927c73e29efcf7a7bb3dd1ee4f6e7b53d91eb8f527a43d01e7cf3c7993c99e3cf127833be1deceee7713b59da0ec67623b09d80eb87583ab9d58eaa7533a79d1ce8073939c1cd8e667323981cb0e547273919c78e327143881c2ce147083839c10dfc6fc37c9bdcde86f13781bb4dd46e536f9b74db86d736b1b50da26cc3659b20d8c6c43619b00d7e6bd35d1ae4d6c6b53589ab4d566aa3541a98d4a6a134f1a64d2868c3459a18d0868033e99eccee67133719b4cd66673311984cbe65e32d195cca864f3251920c8664232098fcc7263831b18d0c6062e31518a4c50625310186cc2c6123079828c106063019808c025ff2fd97dcbe85f22f797b0bc65da2eb174cb9c5ca2e316f8b765b62da96ccb5c5ac2d4169cb4259f2cf1670b305942c91640b1858b2c41618b0257d2bc15d8aea5702b6159cac655e2ae1560aac5522a71530a925442a19504a7c53829b94c8a5e52d2951494a485232911478a3451928c145ca2a5142889438a16507282940ca024fe27e93ec9ee4f527893bc9d84e627113849bc4dd26e13689b04d426793289884be25e12ec9704b725912b094e4a124e126c93049724a924c924490247122890647c23c91d88e847123611a48ce46523111808be45d22d91648b045722a9138890447221910487e43821b10d0866430214909884a42320f106482a41320790348104032008ffc7f83fb1fd0fd87e83f21f80fb47d83eb1f40f907c43de1ec0f587aa3d31e80f307923c71e28f0c7843bf1de8ee47663ac1d50ea074c3a51d10e8073e39d1ce0e647263921c88e407183841c00dfc6f63751b88da86c43601af8d786b635a1aa0d4c6a234e1a68d1867e33c19b0cd06643311978cb865a32b1950c9c64431d18c8c606283121880c386123031800bec5f22f717a8bc45de2ec1738b805b82d71690b345942c91638b185862ba15c8ae056a2b41598ac455a2a81518a8053a29814a8a4451e28d1458a1c50828114009f44ee27113609a84ce266132898c4c225e12e09684ac255129094449c24d124891c48624212088f847a23c11d08dc46c23411708a044c225112088844021f10f087043621610a084441620910207fc3f41f60f907bc3d61e60f187743b61d80eb87583a61cf0e707343921c80e2870837e1bc0dc06d03641af0d606983461a20d0067c33c19c0cc865832418e0c6062c3121850c105fc2f41770b985c42e016c0b3858c2c41600ae85642a81510a785302961490a084e826e13509884c025412108e846c23211308604141fc0fb07c83dc1e60f207883b01cc0df06f03681aa0d006703341980c806183081800bf05e02e41700b605902bc15a0ab052828c1420a004f827413609804a023c114086042821010407f03f01f00ec07003701b40d806a034019c0cc06403181780ba05a02b814809804a024811407e03e01e00e406803301800b805802b014009c04a022010807c03a01900a004c0240110078028008000

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (13*i)) &&& 8191

private def guardWordData : ℕ := 0x1baf2bbbdbdf6f2403900a40190023fff6efdbad1fbf55d1f7db7d1f3db6e8c7a30e8bf476d1d4ae8d1d0ae68fe013af6d63f58cb0ae48fd23f3f6d3471d1c346fd1b8ae28fbe3ef00163ee1b9b46d6e9dba68fb63ec2b7c00500140d06e95ba4f6cc51b03f3db22b7051bd1aff52fd47daff6b86b02b500052b4c80914d40012b48007001f46ad1a5c418f9e3e601bc4b1d1a000d0034004001c00f0017467f6b7dacd1980070034007001c00700200080004a030023dabd197a26f6abda923e23e200163e200180062b446772b40007001c59e2b3800700163cc00140057a2c00d003c00d002800d19d8a6919de3e11673da8d18f4618f774608f723db2b37a252612cfd8f680051ac85a58f67f50fd3fda6fd3bda5f693da3f68bda16e85b9fe892cf9d174c7f31ffa22b3decf6b3d6cf3e886cf1f676ceeb3b7a1fb3c2ceff673457b3a6ce8b0f6c9af66db9ab395b99b393a1be867d92f66bd99f663d9516083abd157d94d1509288f3b453d14b451f64c018b38db972e1bd924ee9b96fd37d91d13ece0d13b44d2ae40070013d908f1fd8d8f123c3e85fa158f0a3c2b3763c18f023bfd117d8b8efa3b804a815ed10bd89f621b93b32ecdae84ff4ce84a3b6d0ffd86d0f3a0eb34fa112a9fa0b2a9e3b2000400100163b10004001000400d000400100040060004001e83fa0e33d1b8bfd2ecd36e2ff4af6123aad0df43631423a72e4a3a9f60e3a88e9ecd1b343d828e94b924e96cd0b33ff4afd26ccbe82342cb328a9c8e80aa0d0bc0e4d0bb138d0b4a9a6dffa06e81342bd0aa39dd09f426d0974246df9b7d0f483d22410904002806f6df1b7af60239a8e64342000bd7f000c003f5fbd7c8e63d77f5dbd75f5bbd72f5c7d70f5bbd6df5b3f48fd1fa01d07bd68f59ca682a3bd662a2ca6831ef41bf597d64f58fd628e4a391d05b415f587f46fd179fcfd13f43e7eff42fd07d5ef577d5bd033d59f55b406d017404f557d54f54bd50d0027e39f8b3ffcffbd4ef537d4ce7dfd4bf52bd49f5233fbf51fd45e7db3facfe3d44cfd33f3f50fd42f507d40e7d1b6f6dbbd3e8ddcb922e4b3e7fd02cb86db79f2e7c39ee8dc6370cf6f3e5f4f3d3bf4eb3e4cf8fd39f4e0398071b3e0cf7f3decf773dcf4dff3fe7aecace7ab9e9cf64147cf633da0017d34b295b68558bd33b282c9fe79b9e5e792c9cfcfac98e788ca7fcf5b563299b55fcf3f3bcf4b3d1e76f3d0fcebd2df4b33c9f4a7d286d0db43f49bd25b22ac89b2233c26d35b4c2becafbe76b9d96d2f9d6b2179d5e753f38fcde354cefb3bcf48fd22f483f36e742c84f476c7eb1f6c7cb1edb396cd5b336cc7d1b6cbdb2ee728c85fcd5b2cb1bf9c76ca6c6b6bd9b23f46b9c6e71450f8cedb22e717f2ffcd3f33e6de16c85b006ecea616ccea339fe7179c48cddaf6fccbf31e6fbf2ef45e331fcc3d16f453f2efcb79bbce7bf2ace7339b001632bce6a32a6c1f3978ca7f29003c51bce5851be6e1b046c079b72bd9afffca3f26e6db95fb15f391ce2e31ece2631cf43b38890cfd0ece1fd0de57c16d05b4005749ff276be5af86bddaf6143ca21001c004f42c0010004824001c0ece6d1af2f423d09287ca1e28742aece1bf266badae9e6bf9b26b9f9b06b95ae4e6bdae2ce07f24cdf7d07f41a311f417d04cdebd038c3ec4eb136c4ab132c4bb12b9abe69f9aa6b73375cdcfd01cdc33741d87d0001d6c49e6a39a7f3fec482bef36e2e18b866b6f99ee67bcfcfc8bf21fc839a5e68b99f2bef99de672c41b102c3fb0fac39b0f6c3ccd86c3bb0eb360cd7fcf8f3dbcf4f3cb34e8c16302f3b7cebf3ab999e65e2ffe657f1fe65334e3248c92f39bce5f390005f38f993e64b991e643ce2149c9e90f3f98fe63b34c324b98de633ce111ac46b11af347cd1b98be6289de2777345cd122f58bd22f38bc9ac96b21ac66b16c32fc73cdecd089db18b49d2001000711af9886b11ac3e61f985e60b980e5fe2efe5f22ee8ba397ee5f7cdacd0333b0e2b33fccfbcd90014003001400503c62e8fc6f97bf3604ed6ad803c27362e38b98c7b6ad4cf42be1ab36acdab26ac9ab1b094e863a19ab06abec246ab8b362cd81bd12b81fecce62e10004001000400100040c2f35ec22e5e3977b07ac206a91a9c6a6cbe2626d2a66a6b974e5cf972b066c18e5c6c17ccb22dc8b6f331ccaf970ccaa2d5ccbf32ef35b32d27180c9082800c0a941a400281b26a3da8d6a31a8b6a2ac106a25a882d09a86b03da856a109c207262d3270400406922d22700b0a00100e5004400a002800a002800a6a0da7d26fb96fcc909b98b3f322cc8396eb026c08f34c9b5f34bcd1cc7731bcc6bcd069f5a7169f1a7969cda71e5a5a70e5a3966b002bffe59f30d26cb312cc4330fafdf96269b3f19fc6b95f035b30b8af00048aea2b98adb962e58795e2bd9a6a000400a002800a002800a69a5a63e55b95ccc22befe56bf17e561a5eafa7954695da5a8a862a0f327cc8f31f302cc062988a5fcc6af880fc8a58628057c990e53794ce52fcc5e51f94ae527948cbe6bde69472f8693da4ee51b945fc54afee5132f6e50b940f30690ea43793d690cb9eaf39a40e4eda3e68f7f14f2fb2f3e4e7938af23937e4dabc5fc4ff12fc472eecbb72ec8a11ffef2ee2828a0628089ff2ebcba814168dda3668d5a340ebcc92e4cf932f2df2e7129496f25b896d147da33e4c392faeeff10f2d7f0faedbcb2f2cfcb2cb5c0040010004cb672e00013cb168a2bb3e4a1a22fc3abb0aebebaefc37926687ff0c258095e143e272257495c256c959cb61a1e89c226f89ba26d046c11b046c001cb5aba86876ba7326c95889acc9b050095705032d50503f0ce48aba689a2ba5899f921cb532d3899b2d2cb47f0bfc2bf09fc232c2e47bf07fc1bf05fc13f03cb072c701ac06bcb1b2c5cb132c3cb0ab92ae2da0a682b91a6821a07ae3da04680d9fc680b2c0ae2eb8aae259fb67e6b8267deb81ae019f667d2b7dadf2b7a67c40b50a4eb79ade19f0addc0010008003015c08f00f2b75add19e267799dd676d9daadc19d967619d3e44f912ada19d7675bf02e4508f988f2b6e04de23b00332b9064c6ed003190e0030004001400c001000cfc07f00e443ca324ebca724eb2b4cabb2a7ca999c56713ca367099c167059c066fbca2ca8329fe41c00500080011c6cc5d889221ff267ca1ca3fca0888221ff27fc9af267c98f25b297ca3fc96f257c94f24fc92f247c90f23fc8ef237293f232214884f292ca44931ca4328ff22c02cf22bc88f21f8f4e3d3c86e3cbc85f206209882728bca2b289f213286f203c7ff1fbc7df1f3c7be3b99b9ad7feff7438c92fbfa1ff87fb274c9cf8ede3b3271e3afefd87ee175050414187e8141fbf3efbe39b8e5e393c78e38fefac9c326ec9b326bf1d3c720010004ad659b0c997255fbe3ef9f1c3c6fc987c6ec97b25dc97325af1b725566a59abfbe19aa66a7c6bfbdfc6af1a7c68fbdbc66f193c6266908f623da1e62c5c00223ef24d23dab4aad26b482c62b47f1840022c60b86f182b45668eb44e37b8dcc9299a2878ab4387861e0fbd6b40ad019a1acf99a0e36bc5de3638d6aceb8d5fbd3ef3e34ab34accb8d1e33f8cc665a1cd87421cfe3280d6665403b13b406e1a040020010006e320b9ee31b8c1e31323df16fc5afbc61ca23a08e7239998baca78c3acbb8c266378c1662eb296627c57661d986fbc1982ac8997fac86b2065d3c56ac6f8b865af8b6659eb15658d961657ab13fbb595c656cb0ffbb2b1165699576559955f1538afe2bbc53f1488caf14722e15ed953e2afc50e2a9952ac1ab05326595064bc8c1188400f003c8c022fcb7d2df78a9653eb03fbabc4f001000411621a414261a3c89f8a8fba61a0c897c4dc74c8b6057b224c88c8b7e29eaf62d4aaf547711dcabd38a6c88400100048b3324a19de297c4b2bd9943abc5942650193e47f38a1e28fc4a86638a2c87b21d64f38a064dbee764c2ae74e5a19286444df22a030013f321ac866193000b218e272ae4ab8d91d643191c646f897644d912fb9b895861f1b3c6cd907861b215f11f2140007ee6e24aacfab4d901ab3d900ab3b890f114aefc84388fab3788e63f18fb85e217873c720fc83c35e85ebc44225835ec83835e0d7b20cc82c35e22558fa63e788d85d98f6ab058f5ab0388be227888f108b59e21d8f2e21b88563c58ede203884e20f882f10606e85c606d4d65359e20b20185c216fa43246a639bc402c3cb0f2c3d8e2aad2ab8aadaab52bd8001000400121f487d001e16a06521696373ee5fb93ee33617c3ff0fbc3df0f0874635d8d3aac18d2fb8aaaf0014004001c007002787c2ca18cd63298c8631f87be1dd8c6e1e71ef21b486d858aaa9c7c0007001c86c21ac005e1d78746306aa6fb818bd62ed2a562d8c9de1b7872e1c18b4aa92aa3e1bf1ed857215b62ce15a219d8b162c3866e1ad89ae1a7c3462a18a685598a3aa75898624d891621988f62371eb620aa95aa4d889e17d88161fbedde16f1e7c79bc32850a141f0bf1e0c77f1de61d31dcc76f1daf0bbc2cf0abc29c75ea89aa231d6c74f85a61cbedc2c5cb1761c5870001400500331d5003e134e167c28619b857e15b8556195864618f85484b2127c7371cc84ae12ac726129c722128849cc4d2d37853a9d585ee13d85ba9b2a70a9b18596159850e11883aa99aa65613c002c717c27000800fc70ea63a98984c3c0984a611d8483bfaa5ff098bbb2eec011e115d9b611bedb60f983da96784460e183660ab8414a158276095822609383fe0f46d71b5e118845c00f7b8ea4fa93bed9e0ef78880681df153c822c6fa1168018005fb613f255c3ed74be181fa933839602ea496031809a912a425ff57f65ff2a40a8ffc245fe12dce0d52dc4b717f75f7f834a8e7ed6e0cbed5843b1b9f08850ff087ed4c6e8817003c7465f7d7d75f797dc5f5ea2cfb497caa8a382d58fd7c5e0ad7c15ef57a7a88ea20e0a78275ebd7aee093822e09b1b4f07aa1ba86b1b3e09113ca85d7a05e76a125e3aa0f5e5f81f5e5aa0ca82fed1e06ea0aa81d792a80978ae0631b15e097805df977da7ed7775db17695dd57725dc7c1de05976e5dc17645d4d763a7d52db5d780015d697595d3d3d2f073814e04e0ee025974ca7c3813fb3fecefb3780c7b81ee0c69dee0056f1abc693813e049747f067c18f05e0e81fcc7f300140050014005a7a57445d08e9d839d3d2f04fecce0431a3fb2b1a1c680005c67e0e18381737c673ec8837c00cc66c2d70b5f80d5cd91e3e030af6478bec7fb1780ba76f665c65a0d8c63f18ef037c0ed9940860218005749f18d8353c0dc63281afb1972d5cb380a5ca3c09f0287e11f807dfc62c2ae5c9d3d202587de001c004f020001000400715d8575fb157215c7f804e01d71de01571b5c6b8045c5f186fb0f182f01fc06f0160c9f01317ff00e0c6a74a9d1a7429cbf008075a73e9cee0037ffa7369cca72f7ffdff77fc5c43178c5db177f0031751f14afbc5ccb862e1970fdfd37f4eff7ec1fb03ebfdfeb7f8dfccafbdfcb7f1a7129c3a70a9c1a6f29c0a6ff164a6fa9bdc58f162a6ef7ed5c13ebdfafb6650b7f16182ea0b900120b782d77eddfb37ea2bd9703000400800200080020008a6d69b255437e95bd7ebb5bbd6ee5bb56ebdf916ea59d4b9e5ba77e3df8b7e1efdb7dddf837dfdf7a9a4fae4afedf729a0a67b7da5b496cf5b3a9985b377d8efd4197183609c826d6c5df5b7d55b07149a65e995efc6094824b149a646989a63e98da62e9895af56bc5aef146efba985a6113ba58d7beda60a9815ae96b8a5f56b9efb00751dd8775a5fa97d5adbeb5df4a08cc4ef13b5ace08befa7141c500001fad77cfa5ca9775aaf7cd5a9d6a681fa07e7bbc3dc075a0818203be7a5c96a4df3296def98c56df2b13ca5af7c9a5a569d5a6d69adf1e0775a5d696a586960df177c3df0b7c1ef94c50defd4e9defb7bd5a4568ddee77bcdeef717ef9206e81ca06d3504d41dc5f13081c60709c5a7155a17be32c3cb0f2c3d681a55a959a55e71e2bd800100040011608582001e069011a06859e567659e37b7ded60660c0a065819312bc4aa062c4a3127739a953a54beb4db65ededb600351d28749c499edd0015edcfacd5c855c3eb233f1673a54294c59696545964bb5dec8b2f59496495221651594164fa509054592a941593164b58f963d58e9638fac5637a4e562a2f3bbe12f296282bccaf2deb4c46deb3be08148002deae05112e56195854af35829611583960adea8d80581d5ffdea55fcc44b7a8a4bb7a657df7a580fa03d001a03c80e95f580d6036c43b10d0cfd5f2de877a4c42f10afac2032de8f7a27b7b6d8c41b102c4141ecc41202f80ba02d39087121c4448a1b2800a7a515e7a4715e3a46b79fa46779e80af0fe80a845715d4457002800aef6412b80a2026808e91857655ceef6a022732c1fe04ae918de6a913ef655cede5d5cc572779657215c7571b7955713bd7fabfeaea42a90935495c2a41157f56f55ba56d95b9807b793de4beadde47788806828ac3bf0eec3b6019c3b2018805f0ec1bbc6b3a3f6f9da3f0c50c3ad5b156bd5ad56afbce2f755aa56a28f7569d5a6568d5a2a3cd1f847e3bcda3ca8f1567559bd7c9597de3959056528ec562d588561d5855609581de328e4a398bb555f557c55ed569de2f78755c956855e4075a3828deef2f0e1de2778874cc0021b746dbef2b0df801e00611d378655bd28655ad567559beac5584e733b0d55f557955b5569557554a8d4554154fa33b782de077801b23bc7ef1bbc47ffd53d05786c41b11ffe098b0d1ef09543550e8c9ddfa8c85505ffc7fec6c2faafeaac333bbec31f0c51afb0c3c30400900270bec2f70bbc2f30bbeeece1a386a8c37fcf77dddf153ba30b77b7fc777ac2ebbbac2dbbb8eede8c1a301fe9c28fea8dde70a27fbbbb3eecbbb17fb1febeeb70a9002b0a254bf776ddd777454a7771ddc376e2d4b76f5499521542b09ec259fdf7f6309dddb1fdec2640021a37098c25f096543d51554515137f61510543f76b543950cdd9150bdda3ba7dd9f766ee911fc477376547851e14787764424950a5425508c23c001dd868a8ee8708ec23708c044bba0c22dd0753da8a4dd805b016c00067f094f453cbea5c2254ec53afea453a14e5539375dc21775cdd6d4db536b7595367084146066ea260002001400a19b7752dd63757ee6bb997ef9fbd050688fa23b754c1fc00507dc66703f44bfdd4bea37ee9fb97ee707e199b07cdd4288ca22e88a5347ea1fa7caf0fa81fb7c1eb0797ed8084c1e3077001400553394cdfa78e514b68b16dd2774bc1d3073dd2be9dc1c30727ec3071dd26885a20d4c7531774752fd4c35305285c1a9f97c1a7068c19f0650097061c18305fc1794b7c1714b5a1ca8717e754b2a1be86e52a5f9752694a652954a2a1a6867c153743526a865dd09497dd01495524704e5240dddc13373f522f73d3699488520f73afa71f8fee37b91ee3303dc119f8ec11038a0e2bb9018ef738a13285351dd476c10bb8ea14684fa13bb8da13373251ce84bee33733dccb731fa6d464dcc1f847da40f103c703e01ec004518f72ddcbdf83c0f703cc0ef03aee2bb8918cc632c0d462c18b062c18c7b8818b14615177e9aa10d45c5162841515b72a514544d511d44ca0f14415121447511543e2c58af02bef02f50e800400040017dce835a0d1435dca3726a0ce832a0c7e98dc940020009f72186702ac0a4001000406f0007028c09f7244be1432dc8942ddc8371fdc7771cee0bb84c093b837dc1f6fc0954285099424508f0207d9d2262ca9421507541c5061f64505b01d7d8bb81c0646047d75f5cc060601fa5a81fdc6d4052d4df57dc653fea062817fa55f52edfa8167d45f507d3c00513cb00fc0405fb7d38b10c0393fc000b718a056814dc5fb7aedf1f48dc5b00dc033b7bc02f009edd7e947d113f3edd77114fc3003a02b70e7cfe8094fbaffe4fac5e6bff1f3aa0145e5a016804fa4effb0a040afbfebb70edbc28102bfb6e176c5952bd0c922bd05da00105d9000800f00100050013b6dfa4a7ff9ffbb6c4f953e44f8f7099fdeff3fa41ecd7cb9f2d4f867f49fd93d4bfcd34c48ad3e04f467f54f713da9fd27f34f593d50005f28b62df29000400513e8006b6400291734029dc1d3d49fc4af600040010005f237c8dbd4eda6ff1bfc13cfbfbcb712dc4aef4f3be8e4f313cafa33e8bfa2afebbfaafe9dc17b65ed8fb61bf9fb5fbf8e7e39f8afe2bf853bd4ef3702bf79f0d7c31f0bdc013b49f6400900245ad16b5f08fa213b14ec36ff4ebd3ae4ead3aa4ea7e874e9a7d8fa193a59f5efd8001c5a6169b6fa3be93a34e876f74e8139e2f8939b4e6a7d11682fd27bf8318bf46fd01675effbf3d39747f13964e55393407d392ed68ec5fa176f5bf3122947f131cdbc938e4e2d3884e1efcbdbc13854e0537c9f1537b4dea7c44db5369bf267bf9efa7bd4d8d3604d63e844d6d355bf1f6eadba2fc4db993464d293494d20b78db936e57b9dee62f81ee57b9000515ec0054d19343db893424d027acdb836dbdb78bb5bf080119ea67a89e9e7a54cd13324ccdd339e8e7a2fa0b6d97b7b6d814f016a0c06fbd7b740057b7132c4cad3244c8d321ed50ec59e7279bdb5a79a4c6afb82bc3e81fa02fb5bed3e7ebecefb2bec7b52b586fb0f9f678eed42faff9efe7a7b37b4f1543e79db2debaf9e2788db2530a9e13e76db0e77fdb076bfdaf677cf9d76bbdae92f1dae5e9edae3e73beac0050016d5a7afcb712dc677bed2fe720024002beaa77adadf6b6dad76b3dacb6b17ae41c07ae00010498069000c003ed2a7750008003000c0022c592e94b992c54b940020008002000c00800280030004003dac12dfdabd2d54b512d04b3e76f4b336a49db76a9da9deb27ac76a6da96fa5be95eb07abf6a44b1e7669dadeadda7fe719d9b69cda6efa19d90007001c523be812b54acb69a4abd2ad9d7f6964a8d2a2da4d298da4be6f7a8dea27a836904a59295da3ef9c4a491b0da35291da2de9a7a65e989d4a751da2446911a5e977a59e957a536884a1d2834a092819d3127a49f368749ee74949e127749bd276f9b927449cfe6cf9abb42ed07b40eceef92be43b3fecfbb3decf3b3bbe267447a29e899d067409cffb3a9cfbe679cf673cecdd2654993680498525f497925d9cdf67fbe12f827a004a2f9984a200284a100284f50029e81be0d25c496d257494f67dd9f27319cc367bf991e7e79e272fecd84581160458bdede7dbde9e7b79e9e7a79e44e6d9e924d2c58d20493272d49252482c3ce28313d2479cb0b102c40002002400a000a72b137000202bc00900284e079d40aa02a924048f523c48ed23948c8af048e1237313ef792bd800f0019e7348d5231f98d22e48a367446c92274891221d9c1220d9c921eecc9e6e79b6f7479b121cd9c121b4862726485d0374855212483d20b4828bceecb766bd9b0bca481520147f91fd47f51fc47f014146dd1fb798c4bd083766a34a11f79c7d1f347c51ef47b8ba8478271e47ad1eb9c7271b9c6f667d9984b99c66719798400112e1e6212e2f6e9c60b73441d107d993662ecb3661f96f660d97de5ebd9de5dbd97b2b7970b53401be5a9c3be58f95be55d977e54f94fe52f947e50796be4fbd76f5bec9fb25066c1cebd6af5cd96e7069c167049c0ef59128af56128bb24795c4a3128ef580014005bd5d1c4470cb98ec8e70147067022be27009bfcea0f93a6fe9bf11bdec8a6fa9be26f646eef4f46e66f39bc9e53794bb21f936f4dbd30005bd2ef4a01abb1f0016f49bd23658d95fb1eec766ec7945e50793de4eec73b1b121d1b22bcd1b012151aff9311ab46911a8bd191a6469b656468d1a0466119f465b655d9511994670477d94f65209a519b11fef43bd0447a11e3b1a30f364fd93b64dec6764c9b91189ec60b232c8cb232c8d187f92d1849b791789b766dcec58b2b45f517b9b6764a9b6917145b516c45a916945a11674575166d92516545911599b591579b4fe49d91f4979b45e389b41bba6ee42e978dc46400bc02ee8e3e492d55156bcccb412d9e6cf2bed154454d1529b366ced258110044046200080029b31150453b646d910b42d90f6424523b11d8ff6402cd4b342ccb63e2cb8b2f451e6c79b191464515e3378c845bbcb01ec1168005bcad1409afa6bbd8e913344b112944a3b0fbc96f1778be6b69ad66b4bc5fe45d8df6369ac2f1cec34449112006b0004005bc6ef1abc6bb0cbc67b0bbc5fe444480d212c2d11e9abe6aeec2be43f90b634bc526add8cfb03ec08005bc45e21bc3ef0bbc26f08bc1e6a510cbe4144651184459e1d787c24bebf7afc092c2b80ae03550024004445669f9a77631d8c3af8bc0362ebbffaf7bbeaef7bbcaef67855e140d83af6bbd6ef4784aef3bbc800bbbc762d00080070016ef0bbbfe3f4407af4ebd5e117841e0f0296eecbba5100d8a8de0d8a7627bb9362543eb62443e10f6d888cf532cd0f4bb800029a2b621ebc440bebc2edebb7faefebb90f1d87f6209a1eede43c1c2ad87e686001040a1029e059a150eff8faedc43a50e89a07e3d43950e4d8750dcbb6761cd86d0d94363619435aed8063030399ec002002c0050ff6ed6eba2ed4eb9fae499c50c299d3616433761577d5df477addf377c9df199c9df0eb801fc07f01fc048c3ec07f03eb07f3adf99c50cc99bd0cad843613d849deb77a9de7f8f3611bb32ecbbb2aec9003000c003000c00080050018006bb203e400a802a430a66b4307e3b42f666542fe66842ef60ad83ee6ff8eb60ebb0760c2de10b9bafcbe02f82ebd42dfe39d827608997d0b499750b142c10aff8e10ac9967e3799610abbad83c7001c3c7d808efa42a50a7d7fd0a64290be2d7df5fdd7f3ad8bac2eac020509b4267ad7f8da627992b5f9baa00050ebaea7024c31fd7dfe357722ea67719dc50ea6ea4424b5f599226472bd108df8c7e33f8ca6467711dc3d7d1dc2ba86ea0ba7ee9e4229089f8c0b534218f28d7af5efd7bae9aba67e2f76dae95ba62e97d7ae641990107f41f75e941d907a41e0ec341d26362bd8001000400176a9daa6f53ad1ba42e8f41cae8e2ec4bb12be1071f8b906f41b5065418d061416d060d79105f2d4905ed78e62e98b4b28f8a662c98a9006eb32628989a624415ee844156621988261eeb2661c986facbeb2ae81036036e0db436c0dadd960daa61e414104d412104c4123ac7d7835df41235dd9861d8d763e617b9ebac6eb1400b002000b0571046411ee7db9f2e7b0d843610ae0360eb10113b9e904541175dc4106e79403100c4100b162bc0afbb9e103c001dd880004001984661040db5dad76260f983a60df89f5d7000800274a8351b9cee72000400104a8001b9c6e70d75902f40bb5cdd75102bd74a60b40aae6d40a4b177611d830d3ae6c0d3408eb9a0b8d2e34d1ad747abf9826608d742607409fe252e34b8d40910234076603407101b4059013404be23403500497e0ffc97dcffa0204ff93fe25f6b9775c7eaeee5cd71baba97cdd72752fab975c5d70eae03333fdcff63fd00c23fcbe21d714fee97b7e2097b2d1c3f84fe4d708f74d704fd53f50fbd3f38fcb3c635bf3f08fc03ef4fba3edf5bc3edb5bb33c7e1e39ccfac3eab5b93ea6e4fb93baaaead6e490c5fab401ec196eab7ab3eac3aadd6cfaab975e5d6b9165d4974cfa03e7baaa38035b0d6bb5add6b0f943e4cf8fd6ae5c73e2cf889708f840bf0f8397065be9700f8296fe5be3e065bc3e00f7f3dfbaa70bee5bb96e8f7dea98e00d69b5a5d693aa5d68e5b53ddbe1c3dd359dd684f713dabe1af866e2cb8aee2ab8a6e28ea8826b2bc8af62bdb59d3dc0f6a3da4f673d98f6396a7e16ea825a5f8565a4ea7b596d650f543d4cf51f850f4b3d24f473d0dd33b85ae1505742ba001ae149660f413cc65969654f3aea6cb2b3cd8f3496435919644f2c3c9cf163c8e58f3c7658c962658b3c6cf19ea6b58ed63758a3c38f0f3c3b5873c18f04d614f033be7e119610eec3bcb5833bc1d13d60b581d602582f8402be7449d11ea5dd100afee0b3bb0eeb3b9cee6d5fcee53b7be0f95ececbd5ecec23aff5793acceafea4fa960005d05ea56e017413a94b7f6dfaea4c001ea4be0cf82c29873f9cfd73f1cfb04a8002ea47a90ea3e5693ab0eab0a63577d5db575d5d3a8ed5c7570d5bf56ed5b7e05f813e03f809cf073bf56cf807a8db79655173b9ced73b1cebb78ade4b78c282d5a4afe3a40e8ab77b566d594e88b767564d58f562d584e8539fe54a39ef55d9523559f7ffa8bb746545f7f6544950e541ea29cd8ea27a887345cd0733bdfc2bd8de1001000ab722dc7095800af7ece72d55ce7139bf55539b0e69d5525352be0e64f7e7df8d546dbbb6e6dc1e9ff550e9fba7de9f3a7bb6f02342d4a52d38cce59f7dce519490e51d538e4e3924e48947a523948a521f7d754a947dcb872dfa77e9dadb072cce4138fce3ee9d4e3d38f5cb172c251e38ece3b38e4e3838d6da82bd0b2138ce51dd51a51a946ce2e72b5cace9cfa726f6dcab72aada6084fa7101eada59466518389fdf4943e5169452512f7c9c9f9446510943ada27289ca17282da1e9bf5423844e10381753f3810dfff7c3def37f3a6d7249c917241c8fe9b3a6b7238b0637e8df9f7bb53e2fa4df4346f53c2c40dddf7b753a93f8011b63ed93b64a4fd0019c84720ed90e9a4de5378cde22be35372bd9c813170c3f0768001f7b0ddf377b533d4cb5313763530d4bad88e99ed87b61800300280010006d85d4b352b373cdce3724b61d4a75272d80dbd36ecdb9d4964f12c541c106f41c071cad7f00081bf063ad7e0018004d48cdb536bcdae2f78d9636acda83694da43687deb3678d9c3658d90363cd8bd47cd8135fcd7e35da4e935d4d7435c24e435b4d6d35b0d6535924de3570d5535624d7934a4d6934cd51352e4cf351cd4434de4cae8fc002e8fba3d0004d35f7abde96f41bcfe994001000405f017818fb5bc003000c05a34bcd2f34b0d28d45cd269310d283494d2493064c3348fa647165c58b5ac185f79bde5b59ad65f78ed64b58ed62b586d60e98bde292dfa60b57fde0712fddfe97c16bd425c2df77bdddd41e4af92b8d0af76f501929f4ffd3f74fb928fddad3e74f833cb4f770df4f6f762d5b0014005b569c3a33d0cf4928ba5bf75c00b000ad59928649a927dc36d3d3dd6926b4f192674f0b5580040010083b554cde336f4ef33624933358c7ad3af4ead39f4e5d3934e370b012b70ac11b000412a0010004e96648f00100020008004331ccc6330ccc1330000200080020010004000400d0010008d38b4e132db4df325cc96323cc8e3228c88321e482d34f4d892074d7707dc1ed3574d4b53ed4f7075c1cd34cc7e91fcc7731dad4c91f647eb52cc7431c8c7091ecc6f31bba58d33647891de47691d4c6b31a7a5791ccc68319f4ca318cb9791bcb99d3274c87035c1090d1c0cd319c0f70380f803e8c60317cc5e91ba46e91b4c5c91b0c50f7500f50255c0a037ba56f74e469d3174c32e63dd291a2467f747a53e947a4fb4f24659191c04700e4619180081d2ff4bef73a45ff73645ee93a45df73645c916fa4b31134ba310cc40d2e6455d2e3dccd2de4546fee4536feba4ab4d401d007401d6fe6d346fddbf66fd9bf502e74b630e0b169144c342dc0c3130c0b0f9140b102f20b7530bcb10000a44f02c000b002000200080af6fc80aa002c00802b00aa30a0c243084c203070c183056d332e374b42bbcc0f3030c0a30274b29130c08b4cad30f72c0a26fb40a200200080285beee920008b4c4c073018c053010b162fdcc023000b0f2dd6d2f0030af66fac0032ffcbfe2fd8bf3d2acbf2d2b4bf0e919be76f9ad286f94beed2acbec2f9a4452f94be42f70bd82f50bcf2f38bcde904bcad2974a62f10bc02ef4bbc2ef0bbb2eec0812ee8bb96f7407f01fb4a42de8bb5d27cbb02eacba92e44ba82e9243d2e84ba190ea439d28a43901d34a190d9bd990d80016f68071b48007190d4b982e5cb972e2e431e8fc002e8fba3d0004b89f70fdc26f41bcfe8f005f0004001017805cb46405a000c0032e00b802df0b7ad274b7390a4b742db8b6d909a4282db3a3b6f1dbc6b45404e2d6e4242d5e420f6fb498d25e41e6efe41d6ee9bb90105bbe00fc02f00bba38f6f8b552d44b412d04b412cdfa37002800a002800a2c2cb4c2d2cb4a907241bd25803a00e403800040019064b482d1b495d24cb42d24b4912ceba34d23b48f2cd4b342ccb48d2cbcb2e2c9cb262c9748bd229bb69046d0900a0026009c005b4200052c7e40e2c4cb1e2c7640c2c6cb1a2c67488006c007001001e6ed001d000c003001001c

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (14*i)) &&& 16383

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 16383) ||| (unpackChildren k (bits >>> 14) <<< 20)

private def growthGroup0Data : ℕ := 0x20644a9ac5ba147c653

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (5*i)) &&& 31

private def growthGroup1Data : ℕ := 0x6eb89319d46804486b00188b0018882cf10b2b9d690036492b956d00364d23207300320e2b85541e3a040019d4001a932b75cf4c714825190f2d49cf1b59cf35518d0035d300291348d90d48d96d00352b00152b0035ab19dd902b3d90280d0b00218e2b2c7400350d00356d13d20d13ce0d0029247a1d247a2d24001d6d003ded00326b2fdc900029642afdee002204002a08002a0400225000356864bdab0035740ced680578936e52530ced0b00322d00150f8ef2880015af19dd0d16096d16326f291e722aae720021040021302aa1b4001a6431edb364be7200324f002a4f003d8d00218931fe4f00e5938e7d928e7d32003d24171d9364bdf22c5df3003592003e0d003e09003e285805285805a800324e1d11e81d19cb22f9eb64bd7264bd730035cf0035ee64bd12002208165874003dc400360800360b33bdd00061702e19700ac5d01319f0108d7013c17013bdc80ac1cb13bde80ac1eb001c6800160e1791c9003170001e2b003532000924cfc684cfae84162874168c7413d1d364be282dc50b003e0400356e00351200320b64bd136d99130012044d5a334c71a816209000623300360e13ce0f297a8900351005b289003e0f0009ab001e0400347300055432c570001d6f8d4689294e7013bc682946700ac06b293e1320a86829361314b46b292e702cf06b29267049446848d9b0003d64003d0448d91048d97013d23013d2502d34732bc9d0003d3200320d0021092c619148d88b5805eb003c8b04049333bd124785c84785e84772481b599348d88808e99210f5922fb66f00288b00308b28ad2d003e8928a5a9003e8d10c12d00d9a98c952d8c91a933bd0b00222c2eed896bd4730031480014680004680d9488062d920bfd924d5a6e4d5a6f0028880030882bd08f6b8e32000db2284894ce0154cde48fcde08e2041cf2fddcf17a5eecdbc8e19248e13ce0e1659cf1659ee1fdda81319ab4d594848d9cb001d4b2804940c095427f55400106b27f1541ad56827ed680021c8f3dd0f27e16f001e11f3d56f1ce50ff3cd0f27cd6f001e13f3c56f19cd0ff3b08cf3812df3a56e1fd50e386a4c2cc15200308c2f9e0c00260d00261400262d386a2f386a0f386a6f386a4f386a2c386a6c6b32536b2e726b2a7200365131fe5300065400627207d9502c8e3335512d0035b21175f12c0a7200358e2fedb10025b1355191003190272c930030912f9d2c2fec8c002a6d00317300457300307000293131412d002a4e01cc8f0045330029cd001c8f6a056f1d9d8f0a658f01a98f1d9d6ecc8d6e0a656ecc7d2f1d9d6f69f96f003693003472082d6f21549426bdb30045b226b5930d016e26ad9322416e03f1a903f12d26995426955400364e001e502fed302fedb0217d8900294c00098e00250e001e6c48ca2e2cc1b048ca6e4944702650730060732c81332c81b32f9d322f9db225da8e25da8f2e35a922d58e3175132635332ce20d262db34016092069134015b21c21710a7a122fec932fedb300290f002a93000c8c2602130031ac07bdd32c8471cbc96e3279896439521b5a511b5a5300096e22c51400323422c57425ce7100369125c65000369000126f2d3e0d2d3e6d2d3d0d2fde092fe20d0b5c7000347031fd9300266d257e532591740012340035af00352d001e2f257e136289d1355193256a1324e193256a5321e5d10238932c298f08d58f003474001e84168a700012122c55d2001e2e1ce1140031a4003124001c892c2c730035b000361421091400356f00322400320400364c0012330025e40035a90035b34015b000248f31fe33003233628a33628a32671a7231fe32002a8400362900360d00362d003dcd0029040015f1197d2d003284003db4003104003da458066f0035e9881db40abc7400358d22c1890abd24003589002889002a09002a291d1931205db166d93166d5b100152f001269003d301b5a0f20d9b21c060f1c062f000e841b5a2f003e6400358f00318f00158f1be1e4003e11021568c95d6800323000352f0011e4001a33003e301c896d2415e400322f000d2d003dd464bd680011b407868983c68d168a300035310035302eedb20035f20019e90035b40036301651b231fd8f003df323ca5331764d002a1123bdd300088f03b47200286803708f0029841732532c3c93000e3417f07417f17423910b003e2e317632317633003071002a531b5913000d2e001c71236e0f000d84003db30011a82e35b30029a4000c682c55712c56722c61510029d0000d0d000d0900190900326f5806690015a80031a821c13431348900353400360f5805e82311940034690006700035ed64be13003528003de40031c82e19b00005092d48732c848f313669326da911559400148f00316f3176131bb473003da922c1940031e400318431350900308f00199200188f4c722f4c71f1127db30012084945683551100011912bd072001128003e842c3db200310f003d84643a712cd9d22eedd20a6db300256e0a6d330a6d9321f56e00250d4945d048a5d10d01932241932ce08d2239932e348909c1934d59ae4d592e4d5a2e22216e4d5a6822199322156e580648220d9322096e48ca4822012d001d0921f9a9001d0d0031ae001dc920869021c68f00268400290921da9000354f21ce8f00b28e00355000250400315000359400108c31fdf02c196e000e2e001c922c3dd100251400048c2199b3313c8c313d33313c93002a300029510035332bc9d30025a900259300310e2d352d04ec731ff12f1ff1af61d53061d5b01e720f003d33214df0003e70001a6d4c71b100321204ed320251e909bded02520909be0d0012890855320855b20032110031b13279b20031342bedf00030720012090031311b99680036340029710031710009ed48c972208c720009a80010723278890010691b49f35805f258057200312f2d49af07bdb3002930003c713159f33175f3002a8800310d0009a900087103b16820916800312d31750f00294f00314f003d742bc1b2002a142dadd2206c9358050e31758931758d001d520029e81d2c7312347300325320488e31748900308e5805c84015e92ce1ed2bc9312c2e5300096900308d003dab48d9c84d590e001c8e003d690032720005c82c294f2c0872001568040d92003dc81621530029891c89e931746d1c89ed00306d001e880031b300123203d19113d1530005e931746908e95210f5521c850b1fb16800328b1e7d0b0ca568003d2f83750b83716800146f00106d00286900222a47f14800148900048917d4695c9893003d890031d4062d520bfd5240166f003c692bd06f2d4a6f5c6632003d531f4874c615940019b2c5f86fc5f46e5805cf48c9cf0031ed1f29ee2fdde91f21cf2fddc9c5d06e1bd86e0019340299cf0299ee1ec169099d6d3175cd4015893175c93175e91eec740391940021930031c90031cd1ed5941ecd941ed1a90029e91ec9a90029c93175ed001e893249af2c29ae1eb15315fdae1ea9531d71ae00121303f16803f10b00111200117200092f2bc2721325f1001070001d33003d942fa893003e6e003e6f48d9330e69131e61734d5a0813ad330062120b8a12000e121e49132bd10f183173003e4b13ad32003e8b1e32510031320326510031334015a91e1dee0031891e15ee00318d00292f0044930032511e01a9002a693175333175b31b98681dee14000a4f2ce21302fd530129532c09ee001da90011a90062131dc868001d891dc153000a2900296e001d68002d0b00290e000d542dc5d247f1d22bd972003d34000551002d682bd9121d89532bd8720019143135d030b9d115fd531d71532fb46b001d13003d1340156e40150e40162e0f41ae1d51531d4dae1d4a495804681d41531d3dae2fde491a990b1ac56815d5a900316800219000218f00119400322b0031e81d11c80032082bc1722bed731d01533175d2003e4e2bd952000a140031d03175d1001d31001e300031132c19ae00312e00312858a5b11cc8680019a91cc1b130ba09000da92c41b1000da8000dab1ca96d48c9681ba90d0030922c4131000d2b000d282fdd091c8969580568003288003d0948c973003c9348d8680029f000108900288f0030900028904961b30016502d35f000186b00154812cc8d48d88d48c9b357a9330e1d2d5786531c2d680021a84e6233000a6d000a692eed1201e94b2cd91201e9891b5a331b5a1303d1a901e98d0032140009942bd9b2000d931be9cd00220d2bbe5300320f33bd2b0031f02cf12b00197400222900212d00217200216900112b00212b0031af1badc900220949610b03b10b2fdda91b990b0031a91b91b033bdab2cf1ab3159b32fdd7352091300650b0031531b717000122d1b696f001a2d00152d0015920029693175a92e49a90031f10015733279a91b41f22eeda93175d300052f000e712c8d3131597300108d38699080020c0021d0001970001e0c003e0c7fea8c057a8d003de800188e00108ec3110e00146c0019ec7f71147f71342f9d8e1ac954003e0e0015eb0021e800192800192b003d0e001d2b00292b0021ae0021cd00052800052b002490184e13002088184d53002488001d280025a80025c8003d9300124b00246b001d4c46cd2846cd7304ed3346cd932cf23033be2f0009902bc1321a5a72001a920025d01a4c8f000dcf002a341a41f04945481a39f02cf14b077c911a2572000d521a2512003c8d1a1c90000dd04c7208003d0d2c86702d650b0015f000108f00114800194848d971002571003da80012110012300029a80029c800210e002a0b001a08000d53001e32002a33001e3319be332d3e4d0019cd002948002a3200186c00198e0025ae11a5340015ccc1f54b00264e2bca7200264d2f9c6c1849132ce18d00198d0835130025af2d358d2d3e32001110002634000a32165a92165a7119509000092816216f16e90f2cf0732c85100011ec2bc890000c73001a14001873003d8f003df000190b2bec730025eb00121400220b00210b18d59319018f002528173c932c198e00250f0021b4ee3d3300213403dd3300259200256f001daf00210f00128808356f18496f001d2c0005f248c9c84d59a800248e00292c003e71003d0f003d6d00296f00190d00110d188df1188e2f00086800107400189300250b00256d00047000292800290b0009d02d3e4f16d9522c2a6f2c3d520005cc0025ed001d6c0025b42f9dcc313dcc11d10b50896f0029b40010732bd16f001c8d32496f002a5100126d0014727d850b7d8168c05c8d7d6d6e003c6e17fc8e7d6d0e7b818ec0590bc05968003d280015ae2bd9d27d2d0b7d29680029cb001dcd003d0a0019f42c5d730021287d150b7c9d687d0d0b7d09682dc54b00197200168800057448d9e848d9eb003e14edce9317895400208e003c8e7cde5400208f003c8f003c6b00206813d1f213cdf20009884c7168001092003c920060931755530021d40021ab174968002268003d4b003c7200110b00150b0005e8000d680019682f9db32fb512003dd2003df20061121399c81399cb1399e81399eb108d120015cf108d720015ee003d54003d1400166e2fb50b003d714d5972003d720005cf2bd1cf003d120011cf30fe53001d48003c90001dc8001de8003d0c16ac9048d90e16a49048d90f003dd0003dcb0335ee003dcf003dee003d10000e90000d102c4233000d6e003deb000e4e003e0b00106848d911003d1147f168478568003d680009680011682d490f0021f000220f38696f2c55512c296e0011d2003c88001c88003d701621d34d5968003dd32c556e0019b1065968003c68003d6e2c2d53001db04d5868003e3448d94b00050b0015b415e5534770684cee53002914003d0b002168003daf000592003d6f00050f0011b3003e920022922fb56e33bd4b0005cb2fb54b33bd6f4c75530022341594732bbd4b00050e2bbc7300056815812e000e0d00298f0025732bc891156d2e00120d2c09122bed13001991313e2c121133121132313d93000934125d340039b02cc07200295000292e001c70002511132db30015740014911461302bc11200396c000c70150d532c850f1505532c85112fe08f2fe091313e0d0025ab00219202d09300186e00262b14d5830021832bd9d30029ab00246e0025a314c5430005ab00255346696d002551002a8b4b0193003a4b003a3203ddf30024742f9e2c00251300058300258b00256c09a6720038933869ec2d3d6d2bca132da1532c8df300110f000df42c866f0011cd00296d142d6d315a4d00116d14496d001a0d000d6d000d8d2c5c932d4953000914002d8f0011ed06809332488f00048f00196d2e306c31406dbe3954be3554140074135c74003d9113f47413f074003db1003db07a2c74003d52001530003c747a1c74003e54003c6d48d9681399680028942e1890001690001a8848d92b0019f1003e3348d9482c527113a1530021f312fe90002288002248000e48000a28000d0b47f253137e71003e53000668000d482dc6720022280029f200287400186d003d9000287246cc6800210d48c93346cc9300046c03de1313358d1335ac46cd48003d48313c6c001254001272001e6b001d0b001e8b2fb50e083d8d00086c00086d00286d00299100246c002672313d8d002a7200246d07f06b2dad5200090a04a86b2bd91312d1532bbc6b000548003c7300159412bd72002594000d32001e0e001dd400258e2ce1b0000dae2ce1ae313e2d001dd02d3e2d001df100248d002873002473313c8d0009b0001173001c90126df109ed321265f1039d320025100029b000291009ed34039d342c61f1000dac00259100258f0029af46cc6d002968002a0d46cc6c00188d0005ed313e6d00158d313e4d46b95300258300060c000dec00299000047411f934000663002a63002663001e6311e60e001a6e792a7134e1330005d00738940009920025b00025b20025332be133315933001a1300167008357300248c0868680025cd00058f05c468002992002993000d0f00088d000e4b000c74002072bcc10bbcc14b2bca502bee7009d152001df00009af00195300216d00106a000d512f806a002dab1145b4003274003a0f002153405dea00314b405deb00316a00390c10e5b3111db300329300310c002df300106e00258900326e2d654b001d9110f9b400267400062f00318300392a00312a0026931089b3445db300312b00150c00328f00306b38692c000a830031540031742e49b30039b32e31b30031f20005e300395300158900152c00306e003972001e5408d5ee003954108074000a12003193405d9300611300316e002d2310648900390900394e00396e02952340166e30046f2dd5eb00107100094f00096f2dd64a00254c002654002dec0011e900306f002633002232002233000c9300214e00064e0005d100169200169100064f0ffa332faa4a002da9002e32003143001a510fe18900066902b52c00324a00328a0fce540fc9890026690025b32c812c2fec6c2fed4c2bd95300247277bc6c2c82320026322fed0c0031d23278733278930009e90005910004723535d242fa110039d30f76532fed89001a110031b400168900246900320900260c00310900250c000d890019892c5d332c2a6e4016692f9e6c00319400314e00253400252c00052e001df3001c6f0b11ee2fedac0031cf0025900031ee0025ee0031300026300025303249cf001e1400108b001c8b0011d4001dcb001dca002d2e00194e00196e0011eb0011ea2dd5ea002d2f00212f00155400155000194c00196c0021ee002deeba95ac002c6b00252f2c8e722e05502cf170324d5033bd70000e8b000e8a002e110022112c8dcf2dd60a0e69332fb60b0e31cf0019cf0e2dcf00194b00196a002090002d10002110001e0a001a8a0e39332faa0a00054b324e0a33be0b000c71001d12001d2f00114f00068e2fa973001dee00068f00166f00319140159200319240158e40158f2bda322c292e0de6110c49120dde11021d1200216f0c4914021d140015512c6211000951002d510006300da2534145d300314c00316c0d562c0da272401469001e72412dd200312c002d4c002d6c2fb58e001d8e0021142fa98e001d6e002d6e2c564e405d4e001c69405d6e2c0a2e01fa2e00168e002d0900097000216e2faa4e00b9b22fb66e001db2eb0693eb02932c846f00116335350f002df434e9103db1932c3dd30005310005b200316300306900399140148900308900318e00058e2c2db3001c74001d502cc18e00212e01f91200215000062b2dd66b00154b0019cb2dc492002e532c5092b95d11b4906ab9586b2c85d10011d10021942bbe6b2fdd930aa9110aa9d1002d942de26a3005930011b2001090002c900011540019522e06330039140c611202a912000e332dac922dc5122ec51201f60f0bde0f002d4b0c4112000d33002154002d74000df0002069000870002c6f2de15303dc932c415300246f00260f00114b00116a0009320021af0011b000060f002daf002e3300089134e113002113002d43000c91002d702de1132bbd130011f300160f34e193002e4a00224b3db993002e43000c94000c92000db0002db0001111002d12000d4b2c3d710021110021120006912c3d112c3c720519702c5d530b7672324dca0019710005712c419300196f0b5d8300112f00206b2c425301f933002c6a00120a002dcb2dad1274851474811401e9140019d100064b000a6a002c922dbd71002d112c8490324d4f00187400194f2bed5301f9b30022540af46b002db2000a2a2dc62b002d530011ca0021ca00206a00218a00214b00094b00217300190f33bd0f00128b001a8b000952000633000d72000e0a2bd192002d6a2c4213002e3400056a0011930018702bec900005940a850e0012432bd12f2c092e2c3d312bc130001a4e2bd8920015330029343aa513008d7209a552009172001d140009b10039522c41730019542bc1b30009110011740005522bd1b30005722c09b300113400091000190e000a0e73a070739c7073a910000a70001a0e000e2f001a2f001d54000a3300258d00192f3a2e33001130000d31b776842c42712bc2702c3e1209c11300151331588d00068d39f08c09b1af0019502bca702d3d712cc20e099e0f001e8d09610e00109403c9cf018e0e00106c018dee097e72000692001c9400168f096d74001e23001c6b003a4f00124f002a6f09556d001dec000933001e4f001e4e001d7400048d0029330005ac00060d00111300106f001930073d53091d5300090f000e6f00164e000e6e00126e09051408c67400066f00066e08f5ac002a6c08ed132c2a4e00062e397113000543003973000e4f00128e39691331418d001143002523001d43395513395553002923001dc331598d00254f02edec089e0c00128c0029d40029ed088ded001a8d03ca0d002a2d083dac00255030fdec386a0c0025d40025ec00120c000e0f0005b400288c2c3c91067a0f2bd97308408d000c900025ac0025f4002a8c000a54313dac313dec001913001973313e0c3869912d3db12d35b1000e7000298d000e6d000e6c00093130fd9131719100053200117000087204ed920005f007e1732c298e00118e0011f0001d8f2c8dd32c85d2001d0f001d342cc1f2000daf00198f00098f0019af2c2973001d730006502cd9cd31589337b211001c93078d12003a132c2c93002893001a30002912077611001db32ce18e2ce153313df37201ae71fdcd001890000e302c42112c0a4e2cda4d0005cd376953000d0e00090e0009f2000df10009cd2c2dae0006720011330019330005b00019ee00110e0011ae2c29132c29330011322dad320009502cc1120019322d3ded2d3d132d3d332d3d112d3d310005af2bedb32bc9b1001d4f00118d001d53002a5035c61300290d326e120004730029ae2c852f2d3c8d06a20f001a4f0009f0000a0f06919000288d0015f40125933552532bd932000651001a8f00296c0029cc00095300388e0009302c088e001c730019b02c2d93001d2e00088e000491000a51313d0d0639f2000d50002493001d6a00060e002491002892000d742c55923171d22dad72001571001e4c2f9e4c31722c00257400e86e00214f001d922bc91105e86e00120b2c09922bed93001d51001951000dd42dd62a04c47304c4720005f32dd55305b8740021700008740035702cc1320021b0001912001d30002d9105417300092b0015112c3c920574702bc19200208a00112e0015140011cb002d2b00055300308a0561b32c858f0559b32c85910009cf32710f000d143271112dd60b2dd52a002d6400097200049200064a33b15300324400323203ddd3000514324e4a000549002d442c3c712c41d3001474001284001a8400115200091304ee722c860f2c5d13003513000df300311400193100356900351400307432c511002d4900109300057304b51300096a2d49d32dac72000513000d300009d2002de4000d110031442bd8930008730021642bd9f3002d69000613324dea0011140011d300118f0465a90005642bda13002133002db3002db130048b002d14001a0b002d13000a0b001872000db42bec702c40717069cf7061ee0019100019110019940011f20009d3001d722ce12d00252d2cd98d000974002973000973001dcf0011ee001df203e1b1001dd20025d22c3e51000993000e8c002a8900297400128d002554000d7300116f03b51300112d0029a900052d31592d2bd9b3000dd10029ac00292d2d3d2d000912000a8d000d120005120011f42c3db300168d2da12d2d3d8d000a2f00056f0005700009b30015d42c5d932f808a034c8a00168a03448b00168b001634002152002d720018940031b00008900019b40031b2001470700494002c8b2c41f3000a532bc1d20008930032132feda9000a09001a4902f250000a90001a8c00161400268902ddb30025f32c82720005b10009ac0019ac00192c2c82532eee72000a71000e5300066c02ae7100265300067100322c00048a003149003169002d2a003254002e09002093002c932fdd890022890021d23004890020940021d3000c8b00209200048b0020742c5c7300068c000689002d4e001633001dcc2f9d2e000a1100169302316a00228a00088a00088b00208b00215100216a0008940005d3000db1002c8a002e72001494002d4f2dd54b2dd56a002d500022720011af0019d02e95d0000e5100098d0008922bda722dadb200058d0009b200092d01bc8c0005330005932bd9932c5db30005b30015340004930030930005a92c8e6f2cc26e2c8e4f001a8e0006322c3e132dd52b2c5dd30175f0000a300165f2001a500015d1000d902bca530009d10006122c8df20011f100120e2c562e000d942c55b22da1d22dad92001d2d0015912ce24d000a0d2da22d002994001db4001d0e0005f1000a13001a6f001a71001091002952000c8f2ce1cd2cda6d0009f10019f0000e0b0021f2000e6b000d34002954002132000611b4348bb4358b2ce22d2ce22e00056d00056e00096d0016540005ae000653000a72009192001e0f00122f001a0f2c8e2f2c862f001d940019cc2c41332bc2502c6071000db300116e2c5e33001d4e000d912c29ee000d7100112c0019902bda332bedd32bd9332bca30001189

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (24*i)) &&& 16777215

private def growthGroup2Data : ℕ := 0x15dd20206656c27478868f13d1de6571a06f8447dab8fb17a364a3eb915b0d1f908dd0108d24b73c41c7125a6906a36879d38f25a56134a8e9157848f2523903415e9f429001ad255824aaf4d9b88b36d22c6384f4237152291e42f02c8ad40bc2810d096664ba0781532f2a76631824a9b6c73d0b32516642db7b8952716de222ccc89c3889f102a190543af3fc49084b16ed21c1273f5914de9cf9e565b10716214da8043d71b4a2ca4946c5021c2764f22c9d436c5204d648ee12c9b926ac44c70853324a5a4c6bd2b25e564cc235f9368e829897cf03401c8038b0b25a164ac0a619918f329793643bac877b694d6d2659e0c85d598196e2bc0859810b0a215f648d452523cec828148d3b202044f40852494830b1ea163ca0a404b66d1b1e2563ba01bd8d8ed0b1aa363a44a3e446810b1ca3638c9b2b8d8e12b1b24d9425b278b9cd16c96319e44d154467728ce64fac4c90349206dce9a6583205c96946ed6c650401c9b1740b9b216324518a0a3041462b28c16d8848a2e9361d228b644224e32d4c65ad211101442028858ddc81871e3b3aec5d9116cd22d92d7fb8635972bef12c960ff2c3445c520b288d318dca3179736ab143e4481cdaf397a152f422450e20a1b435dd228624d7648a17935d48ce0d6d70acb234b5ccb8c55d189b8a158893d26b817cd6b91d571428f16a1a324b47616f33d1b10e2d6c487fe916a68b10a2d6a485a791b5ab33dd09e2a033a90a9b28845b17f303ba98775223765cc4b5ac76d8671fc723e6f449d983584e6b0644ec489d7808253e611bcc1b045d6c420d8ba584e9c5ab7490d0d2731c4e59045d6166ec6ab59cbd306216880cdcce9b170484766861ad6aa6599c48e1a2354d1ccde360fc9aa38e66d103698367300da68a10db07645a790af9695f2cb07180e2b6c1b958350b0562d4a409c583525120ba240f4c08e9351cfb03a0d43bcb426350cc6a158065bc2fc7d81d1b03656064ac0b95814e26d1f992bf31f78ecef01a9f6023ec077b4f528b1e56033e2c66d80b226d1c0664c82e9d806eb00a55fcbec017c5824afe2515ea40d693b372fc61ad3422bf280120c8ac92d323a09f772ad1afc246334abeb920972697495f5262a79008d1696584ce3a2a38d7cd12669cd2a3417d812ece25d9e4c4c415e8d7b2eaf5df1474441d8d7aceaf55f145a4447607a4c26158037bc983634831260635e7c6bcd85796f68edf5e640672792fd068e60d1c46bca97970df2e89e5c27cb923464e68c6397345a2f912d52aef1b5de25a2b9796d2e4b9bc96a4968692cf168958283bda23683eb1aec5ed104018a95756daea4823410192786550254e22a4ceba3857429013275d042b9e4c4a7168464418c9632944b310f6e4418c473688e712894e5126ca2518c4a1168162316cab8e7c49ee8939f125c2b888657b320461124c2b84733f4fae0e0cf7bd23c7f22eeadfe04a3c2b7e8928d12516195e3c15e856ed11ea524a23480d833d51e4562cf4319e78c48326796395d4494349062c6785ccf0462408926c9adb1ecee26b714f2271e44a3c88ba23e7d6daf88f5c475bc8af833a490d3d20f7241964c470fada5224fa59cb9446b2cad62ce44a2349655f188ce5c873790d6e5451ca86240a4790b69f349e42528b5a492b68d02dca0e193bc4921812410205e23a3459b379236f66c5e27e3c5e0492213242a2485409069d6a71ad4215a8441e14c1e2d240e5929c88f8943c691889359fcab3c901fcd23cde45dbc8f17d66d2acd64c10a16ad443a52e32d30e725993911d7223a9d598ba10070714e2385c26fbb23a5f17f1237e4cc426b287d64b1ac91c802a72378904f065d6046ea597b4b2fd186fa246eb597b691bb004d9c2c2b9977832ed11b9a358fc78b92563cf237264644c0f740e6b322896237b8bf7456304232e646cac8d8732cc46595ecb248576932c4b86e22cb01195f4d628f657490daca1b425625265663588488d48b2a912f8da5f1a78b18b2a24230c9915c06214d608f22d1e45ebeb007c344f142130d0a48ba4b28c9019e00e3a59417d5e49abc1e175bd93f454d0fe2862457bf89a58b984071d057921937855d72abaa2c9a4a19490b42f22a61574c21928801e486424c963c8a5785c3164a53572caae28990afab822c924618d93244f648600b0c618c9323cf228e0c863eadb4b2344ab7e30c5272164b22d019de2c8a421898322116446356ecaadc9113a8001c89cc46ada8321490cc624222ead65e4272860e70c14e17f93205201664c7b2c1e7583bac90cdd0bdca178939e32ab1dd562baac375584e85d5d0ba481fe70688e19c56c783850f8d57ae0c5ddc40418eb706cae63a5058c22aba8d57316391d0b6c98e38c2d91aad1155bc5853697409aace2c29a58ca710ed021cde410c08717d562d85958c6a331f0642c8d6345b8fc343899d55adaab18c66398cb942c7263263e1cc787b6f0eedaaa24c6246aa79317ce4509c9b2303b560038c2df5cc5e471ef8b173162e198f7458b78ba671e1b60076b2160680d4c2191bc333989a742af262b48c563c8637969c962a48232a58a7904d9262948239271ec9c2ab2002490aa48af26169c462752c4e3c3c0795e6d62661c32418976312ceaa6dec4a3466e7d532faa624c483f8627b11ccaa59ec463f861787911163dac443e14d79c3496215f54947860790b8c852a2c4024573601d4cfb7d754846a8f890b5021660c3c3f1e8810b0f215de3fe431dd4550edc75118eacc7f64108b1211a58e94f1d19b0d5161a650994986749086f0259153fcaa7e8d4ef14a6d2c3046a74882769e145c41f4ea6f8f09aea9ae2c2c21857754d1161551c252ea677b0a50151e3c2426122402828613521362584b590670a98525a6a0832890650847e4417c18434021ef6106108ec583f8c23b2a975f52d3d83b903d9260e6308e49837854b1160d61c21c01b74d4acf60c6152ac582c8305c960b5e6234182b8c2352609de3fb40c504b04d1a9462c1146a509063cda9364587a0b214303cd60762f32c581b7d48ef6065f525411f74b02c96055ac0a3d8138103f172c5f089a480d7b01cf6036426bc980b830151a9222c043f8377b00c915cdb522c98037d48705fc12c00257ff72ffcf3ad5ebfb3ea418160092c01a40f4a025922ff2a8fa0585a57f27afdeda8f60bf83481d8afdce5fb5e5e33ea3a9637732069040ca3c23400dee14d5007bb8436401a08a8d1d518b8c564d45b1a8bd25b4217db72fb4f5f6643594b1b84544cda8ae2bea246b24afa485f45d0854464d44212f074118dba08119900d35f25abe444720897d2830b90be23aa2488bf8f19f1ebdfc540692f7d219f24bd3bd7bb8d44525ee50bdc46a2192f6d1a87e4bda217b38d43d2a87626c02caf14f0448a872440634bbb490189a866550c4857e9af4d0e0860bd2460fd92f4485e86350b4979f4542b0a8524bce2179b7af351a84e3508453064540d0a836212644b0a417da8a82245dda178f890091a812057da11424250a85e250650accf341004e2d4dcbc23880178b2ce5e0502b13977f78b2cfa7fdf4ff207ff72ef4d5de6402348ea06aeecda7ea0bba39773841e70e059abb73576f9636125db65078c976b42ed50a7de0bb2c17676aeccda7d9dc0ac175342ec4e5d85ebb03d75f80a6b05d75f4fa4175b68432da7ce2f4e497568aeaada7ca4baa460ef8aea4fa7c5eba835e666c1dd217d66043ce0ec941d731fce43ee207dc5c1d121fd1c3fa3d74348fc925d0523f94b1a698fe091fbd22de4e0e4441c8b16f1208ea411d6835e9a78643f32c7e640f09201a1a070b428a6c146d1f8d1069ca0d092e552f02e45c6a3c0997012d1f7263eda47da4ae4521f624b90271886ae2cd2c8d0b8e360cd73f14e1f5623ea48c6172e2ade009cb8a380e27855af1cf1637b2c7c55efe91a71a2b86487b9916a6936b534e2c570790f7122d4da5b3a42df97d78ba6d214d9c8b4e5d3630a6c24b7e207a45969c81e8e0b7c407a28535f1a6ba2b7a3d6f386fcf04015064f2315e4535315bb50b76437e582dd102c0934d4256e78d34f2a68e2b72216e358f2d1a689d4d0be0a042dbd0a67e2367216d742db50a67623672d6d75969ce1e41e272bc201795e885b45eb684078f8d332b5b1e304e2e09e777e93efce622ace09a7f7e51c5556b62396c38413122d09a3c1c8b42482069039521cea69877873ad5ae223ba356b790ee725ad5200c3697a6e27f282226e41cde8592d5d2063a4578229746ad2ed3141662822082940fd27bbe54b7b45636ad44d160a42c13696872d3d2075e4b4e3a07a752ceea595d4b1ba962740ece81d64070b8b0b45034e9addcb48380968d2bce04addbdcc168b70beae021dcb4424b184d2bb1a5722b41ba06b92d0517b8234ab269588acf6b47a914aac567b42cf501a622b3b4695490e90ba546457a24b214ace4b59c62f744566f7d29ef59b501462d66b7d29b047dd0b34216675acccf599603a1c694b7acc519ade2b304294a8acbca59756b2e3d65b78e8505951eb2c429498528cbc4923891c56538528b059210b25229435ac9c95935639fb473e596b292dc52b20ad6475d27cfa4f6149e4164382c8511cf22b204073b816d0958b16b1e2d63b7d277158e5749d4162f82c66ba4e1259c26936940b721cda427b3a93596f5f01cd9639bad62b7526705899c399c5e3a68e5f05896302bcb11d9e23935886302b4711a9e233381562b0e4605488e3321c624b0c356177ac2d181422b0a256137ac251813e2b082560f8409d05835cb063d60b8d26125825ab044204c82c0d0a4be588ace04a8ac011c4526006220498abf9057f63889c95fb8c08f18119f022be0447e21ef80de101ac845748d0a9de8620724f10c962133c4265880cc3029e20120e1e6af44870e92bb8f5796417c492856d237080a622cb4b0ff961f52c3f643864a919861f71c3ea2aec2009658e0e96f6d2aea487069522c9a451a382b55cb9176ada44643824a91090e0126f6db487c8b364ef2a85711037fcd5c3977a92570514833c10f4ab7c906398addb06fc48d17056da3481cb0f0861e0fa3ea4373c86e990dcd203b24375252584ab5cba3e5ead62e8f882b51105a9e3714a8f5951e6b5695aad2468f48ab32da3c22074c959f8ab1d2146e2ace3c0857ab35002160acc468ef8ab210c3a27873bd5918ab24f1b7df476c558f8c01d1146e4ac6446358ab15056263475c55805ab0cba3aa2ac22e8e889620da39165daad57f7d1c502bed3bc5c77878aae51800deabc4b0e490db1304de7002486d79c007055c657ddc8f748962cf55b62ab64848f92ad51726e4ab4454719162c93469e36a486cf48da31143d2630a4b4f4d1b105575fbc1be8d792a96955652aac395547aaac95555d46b3d55380d9902f793469c8af94aa9905535cddc4a8d282a94d5525d468bd54788495155161467c200160d52c7fe980af346c160b3cc16f1a0af3857663fe321aae6354cd53678c273eed618522c2d99f7553eea6634f3869e6aa5c8c2816a962c4737d17d0a2f60a942dfe778d31054956309bdfb57aa44b1a55f45e45fe163fc121a526098402f48613931a4a6feecdfdc98c42f11b9efedbdfda7d16ef1a226feace8b68516afdda9afeb4f76963fa4ca2b22a7e337637833ec16e60172c150340cfb0540562a641fcc93d06c1751033e2d4fb8515311752033cc06788039d019d902fbc28a370cd8ba289a339ac407929dcb19c9ca74ae8a175140d0c0a2338b54e7429cd1c21e3baead4e343f812a2764a70414df88c6d15375ea6e4458089b5a8dd66344d3821068420e316d6585b06656893ec186d94444a88988cc6e3945696d2c6619510ec039dc32f4a8846298cfa20a0a62428818a9851a1fa2a603e87d82977152f5aa5e3865b850f917e99983349e867e0bac030a182d305b060728c19558a58470598ee82e52b6382c4774573f3323c416a54354a78bf311a1b24a5248109960ad2a1adc59e206507a93d0a1a22278bd49b90c552a1824fcac8f104292700b190a4a30647829251a1764a434304d78a373191662104ccef5a914f1911e0ff3cb425829afdcee142e2285b5d0b5118d66a404864190564c0fa9ea3e3704770c7cd0bd1631e4c07b9ee6cf51d561f8bc5349a8e4d01cdc077c85738bf0ad51b5e251bc1b3728d4dc0fdc0fc3438363f0ae5195e316be8497ee5b147f11422c058360c56c4a490a2c3284295080f01d9e57b2d45790c4d2a0fe02bb3d4537d07b003a1ea282c6257beef118916a20a144540c412a0ed8690b14436288cc2d818a223683a8a884c1879ea203543f8d073150f5b41c39f758d06d0ee19ea1c3861b7a86d203f65f4bbcb0e6893ef50b6030bc419d70c28d2f9d9415470227a854f1841f810bd4278d053150963414468278504d01839ea103541f7504b11829aa0cc141b6a8350a08e0fb2c141769b4ce5052380f4f01e960392c052580dcb01a93ebf27d7a4fa64830743dc137d66540e483af5875e817f24a023d4038d0331c0526a0047b7f9602734ff65dbec9f4c883c0b17d60043c01e0450190a02e057e345f286e26e2dc502f6a13ef6be82ea021db85a05e79f6e737cd662cb4c5d898b4b333d913feca7f894ff929fea4952213df90ba3212ca427c493db73e58f4f65cf95bd3d7400eab7ca1ef94bd3d17be4b3025a53f949f2274fdeb9fc24ed4313cb74fdd24f1deed2b038464fdb21726200c2c5647805cf4f05d6babc57170b71116e65f44c370482774816d9c9dc205b57003089f7993eeb3b5e60b5ec16a24f84b1f076275ab4eb16f8331f0566dfafdbe5df43c53a770184f4e92428dbbb5c92744c9f5a09ce4139f64fa8e4e7593e93f6f684f9b1bf4a53e8385968a7288137e33e7485628a03ee4e3d62ca4efcd9cf9524e3629c6483c292714e4e25e2c7c138376de112bd9c9c24afca9270519f1e49c03137f726fcf9f19e0ebb9377626b2c4de58f7b440d07a6ed07bda42c6c5373726e52160e45812136f726dd19f0e49b63a7c27a6d51161233e0b858c98aece4d9500cb20b10726c4c4d85f3de467bb616608160e62c14c02e44f7089ee5c2c0b935764f6d0001d13dab27b48edd6e7bb62f764934f7a69d1075e21cb2057c4023732de11b722006c59620b4d1513d7c5ee38a682b2c91f3d6c53398166c86f6d699e205785801686f6d1b6d412584266d19e9a4997213328cf4929e864997c532e5cf4124cb62dee4679f8264e815ca6649205704264d04c9632bd493238264519e7a29904679d8a63ce15ade2b3cc004401b4e4c65698c436d58161ec9dddf3b63cb8669660c7b3a33c6c814193d9104c35b3c3c930b7cf0d14c2613c2c9ec99260b12fa5a982484449260527b1249803d2ff90a8b24bf5e97e4852390a86d4be5b3bf34b2468a82d4bd5b3beb4e86616cec0555af4f492e683d7924b1600784a7786ceef19dd98974412e790a7324b9253ba3412694ee724b85a97048537925bce4b7633b8c453691b5ad2c55896c312d7725ad214ce4962392d3725a50dab60299336ac7a59cf9dc22f5aae76e80945114c222974c5171a58cf4b1633b6452c37ed44f4aea02564c52b9ced322c8197d14c5258a574e4ae62292445226256cc0119895a392b384ec314ac5e958467639255c3313d69564275e9255517a9a494a292a78ceb712bcd864ec0c925ceb504a8186493129f84eb309d62294e3275788276d4a658700367551ceacd14718f4eb0b2160a30c38699b45c44d168986d9d42228635e9392514c9d3e2944312846a50cd4a15e630c274e7ce98a49e9457f0d27f624fd049f62285c67497ce95249e61b434126f724e0349cdb3a430b2b624e519d1e2016327466a4dcfda0def46c926b9767323119a9344bb389188ccbe16139dca73a90186d030d8930467388df091be0a2f404525a8a4b30be06339b4400a5a4ad09cd237bfcef7e94e67013aa0003204dc809c8b138d73974124682495279da492241242809c314916426ec92439395124906426dc923f6247d079d2291920b10824748136a3395404d643ce500021091a3d23386cf30002909183d22f86cf1048ade268a0c4f42455213324001a11b241af4c13262719312237a4451f98a290cc27298899109ca2225fad21b824351bdce3393c8bde5a42d0f986090a3521374e4ae484589083a7247241ce4835f391c12037a410ed9adc260412077240d0115609023e72182405112fe2900211ff6897d147e905882000240788f47e5825e44b0f6a3ed209fa48fa41e638a3e4c47b9a8f8311de6a3cae47b5a8f63be5e74e3ab386248f4484b79096d20b7d68f2391e27a3c4ed995e002a11df7fcbaf47761f2e400014096304765ceb3411d7781ed112b242573c17590957106b228e8391cf8050b19c31a1283270868948d4725af2c351c76ce0ed085e205abe7016a382d127dc8e04849d908e1011be057db80db82374e795608dc30024689210123e0246b022140012846c585a6b0c3f609063121268d64048282354f46a5ee14411a77cdd514695e097bd1897a344e4685ce203d1967a33d0792601348de4b8bc9920024623b3919773c92e46563b28c447482324c092d88c83027f6231cd092da8c63427f695ed0085def23bc4718a30ce461620b8c4d718039d1790e457db1e4190349278fe48be444698a2f5106722236451778cdb7145d5857db5e3d908d722d4988b83116f6a2dd211aa536cc116b615e0d360188aeb1166622bed2df5a8b0bd1637cdb0f07ba48b048467922bd09b5e08ae3d15b782f102c8da8ac3fe4a7cdab045560f1b411517cd9afd259f7993d14f84d970453633654514b808c119b2653644763f5cd88f450dc8a242f2d84d8b02c85c62b2d13f7cd82f44f6422bc8b365a275044e6335ec91375226d09af2089a3c4557a2611bca21793bd12f908a7244b62e874512b7cd74f2c09657d29e3095e4d3bc9262284de2a73b2ef113462258d11f70886f4475c15c3c43418266f0f5862172442c60845378764889b9d97975f2f10a641890c0871bc3320fee488648426922152102a41a1ca69291c5cb441541f6c8bed517d49324d3d7a490ff4ddcec43f521d9250fb4882699a3621b8bd0f759d36f9a31e5b7a4b1a786c8f04a1e206bc40c4cd08b102648762c3fc621d4a10219341ae682501c912bbd3b0eb10d54cd0124385e870444058a1bce437620bf450db4bc072100dc5db27619897d4a99f5686a46ed788084f0fee01fdc408193bfd277f65339c90cb84ce11d851ceedbc3e6487cac2bd9257b290c3480eac42f5e86042669887c100f7e333348bbb1ec14f0f5d575ec9ddb7216ce998225fda5dd87ccb6999699b02bf60177c71142b5c091bd0aa905aeeeb6a48542e6578213b04295732ab909e5a144e06a1c84fbc3bd98538f994dfaff403ba5075ef0e1dc1d7b82aa7875ab0eb14849ad09351604c2bd185782832058746f0e89f3224a64588640a2d4d884428af063b7702bc941cdc9db98071f276be0840482e5920fce98f9e83e3e63c8871aa41e6331cc507774c70f41d6331bc506983b52e98d1931ac9da8520dce98ce48353dda550708a98ca5f1640380887032006128322b5e7820c4ad79a1af2a905c886f9198bd4004abe2a8ebc4a0bd9e17abc05d7a0ace766de82a2801159684f05b9e1b2cd04e8856d39876530e4661b886cb22bbc65830e616886c4b0d7d48223806b7208520d6a48062903f54c28b762a330943ac272074b0d51c81c48353917c6bf899c81a28bed59616b06fdc6f4c8b02517c6ad735d30644c2e1fc48ceb067d604c3477baf8a0d2661a3c0be04eb9c94086413bca6059203d170aa280cbcb0b1a030f0d0a680c426028801834055680a3e6018cbf8b404573004033f9867d30cf532ff2433c72014e09b1c59824b204a00cb2d49c003a65fa5cbf31d725ceba45d0991ffcf3ff62152c4fef4866e90b41373042e5e7cbe433fd52198a8ff348660b75bc67f8482ba94bdf23fb12197c4feb8cbdd23fa6419748fdc89fcca3f96572c48fe39065b201ee47f04832c91fbcb3f76572bc8fdb95cad23f6567ec4830091facb0cad67e9bcfd179fa503f3e27e841d698018d13f3612f5c032751f95275a25729443268064b03f15416628fc358598b3f0632f444fbf8cbcf10aa867de425e680644b3ee467dc2ce9b81f62c3ed58190c431d61f652b94647d83c31d89f5ca0c71e7863cfab84bc503ea547d43cfa779f4d0056e1d5b4ae4d95c972976172e928f9f7cba303e7592e7c4f9b9061920c2de18540f97885f320ab4616d465cc8cb92a0c2067c80c16389f18a753465bc0f5aa59f14a971572e1c6e3d8860830c0c7ad444f8265c771eaa632dec4f7c1ba903751c771a8dd46884d8f3de5403da8f77580f6b750e2088c8f739055d2b8b972d7c8f6f505deb0bba77132800b1801033da252d70ee2594b56f3d9532d6bcc5c51ec4333d527b0282eb605d6a96aa0176425a87cb4f03d6632d3480e18dc37304ea209d49d345cb3ea318467a82cf4f8dc31174d2216fc659e89e94b0b7a3ac92a59b89e8ca966967a2442d889e852b84e47a04259788383307264e98c9d2f905ad2965220decc1c893a5923cd62168c4f338857310b522798465928967aa74a64169c8f2b51e54b3ca6416948af259e4c33c9587923dd2689e4433c858e92c8af851e3ca96357ac80e58a585a039621478bcb58b1ba3b23c54678a31d1c91e2503c464163c82c67cb0d1961e0786282ac7ba332324d478428b21516faa3c1545beacef951df8b3bf9e7803dbde7858723bf640b8c8efb84b0b02bc2077c3cef77858503bd5477a4ae0d91dd0a960e4160c8eef9753120b0201603e58191dd4b3ba657054a58059dc2b3b7d677244ee395c0d295fe477045d0d8eafcb3b74676e28edb59db5195fa4154482aa91dad1047e276a3e57d94af8f3b454153c0ecf50556f3b3547664657a89d94f3b25ee85402aa996a4a2bd5403144bd0518c2f3b05e76045d0989d7c33af5c75e3e579801a123ae6370144eb771d68e3ad5c75a4027781d62f0342675845d0789d5c395e1e10b425688b9f5101d9b6fa4cea37852cf0a55c74fb8297700ed10a5a273a38af0700ed00a5605b5be563885231941221463e50c80514e956de1464655870515073a20e73c35681dbbe43a3496efc8279904f117394613bcce8719c6d0314196ed101bf89d04db761a74036dd769cfc339f612a5c007861cf44b759e5b5b0e77604db239d6013540b8671646fd55a273831ccb79cdc439b6129d44e6a8b9912f7ea27323024f7ca6cd0931a0133253369cc0f731641254ba8178492f0921c11cc823199924e72fe672c325276845f108b9c116cce5369ca5208b245b430e4d69c98dd535807eb40fc69670c0215a721c0e4761c8cd3915a7223c1e07fbed02bd9a720300696b962d72c1a040b0af661c74cd5218718b4e3779c6cf085e071a3243b680e6c2d3d9aa3b4e2f61c52d085241073020e69c54c38a5803d34c4f64a2f0729e4105c820a9394d23851a71030206804110081e0e51c811d90410d00118103b012a91c2d0727a470a3c200803ff03832270534e0869c1d1383656ce48e0b95b37238262e4dc754069c0cf04aa06fc90dad203f9107ee26e1bc1fa7ca0b02c61d2863e5088db2d137ddc5923a50471becf37d6128040df183915372267a9dc0b9f881c2c93fe40f341c868b90b2079640adc9c82949f92078646f2424fb8c9f4d93e5c5b5b4b6b71bbacd4d180eac01d2180563002860038dc7a61bacd0735a6ea3419169ba4e0735c6e838191749ed13735a6e635c7a738f3371e266e3b41cb69b8ce71ddce3ac5c768970cf93d1e0e3bcdbf8c9eb193d20e3a441c68b8e71014e3279c41c3883851b5ee527940db2938e32014e46d83c1be849e2e3469c587bad7b89b550d48a05a7b4da769b4cd32c1e6ccb4da369b44f06ee06d034d9f7837503675a0dcbcd9b68370f93b9e6cc3cd977836d0365466ca3e4ed79b24d36464035c8d7819b1c33635a6c6424ec81b14336261a90424eb91b0cd3615a01638d8369b04e00a5c6c00caf2697c6335f466be45c6d8800a32d35a5a68cd777c9d4f35d1c57a124e88c9cf006c1a00bc0d6f69adce06ba2597364e221ad5171a220cec0d6779acd0938612703e4e0849bf22cd8926ec64dc69abc435762e3344d5b1c9b6d3565bd33464d9849a92068e52694000a21648c066d86a810d4f71a9cf934600020c00219a94e3525e6a4464d089a8ce3516126740d437499b034f880cab8d3f7032ce34f640ca48d3b801d10001860018c0011c996db5c9bef43e4c7949910931e269835bcd69a5cb34b5926334d2b76a32e34a5ee2e40b6960315031599ef3b64c181a44fb5a9e58530c5c6498112d9585b130b1b61a3302bedede2424a67961ea2e19658aacb3053899192da403549c4681a1cb92c646863e4b08b88f234261256ca4a689a0b12fa566824815f91614a34064e1fc8c2c782b0b33f57252acb24582acb33e572522ccf751614b05556591ac00221642b70de467828cef50008b339200704c14a9c93b22ec556abccb81501ef0051626723cce3882891050a26702811b50278a3375c66e42497899b4f3366324b48cd5217024335205baa6492919a4f33464098c81309199cb33364097ca4915c920a3325e6644812991620f3316266248127919852046e52403e48e5c91b232f5665e4812590249232e5459e28b14516a6b32d5e65a4648b89646a2d49600410121916e24000c865628cab799552048246543cb187994d03296408fc8ca38b853232854590b4c9f8c90f10011264c4400b2000840029400091c278c90d03245457da8c9250008a0015e64842485818f4e3235c646434dc80234a3225f242474db7c907070888642401189022f1045a208acc08948018431f5e63e464808800c431e5fa68bf4ce6c8fb2b52e4083b4c736c8f9231c5d23bbcc6d748f4f91e5f23b3caf4698d4e3195e63238c65748e4f039e4073be471798c5170464587c4c5f748dd091ae200524003616a4d039e657b440df601c120005a06db405d698a2f314612334800568014c0359a00324c4b9749b2311966244ba4c9188ca0316369c4245a948b32030d6061aa4578800cc02fd805f300568017532fc6005b464528986d26fd24587a4c338186526fce461640c2a801631000d257824c2b90107230a64054c8c275984d0d2d6005424c23518450d2c2060924c1f5983d030764053c8c1b5183503066405348c175982d1029e260a28c138814d13045860841bdd8981d0913a0df7bcc0b8489b0b4ca169841bed815e6a2fdd3225c4c034813d06fb22005a4099497fb02fe9fa58c00984801292fe61225440095801092fd5e5fa47dca897d1091222041c244788106c2fb20003acbeb8da4f1001d4591ba4469000ec2f7985efc0be3615e4e2f8612224400557b9302f75c5783cbdb597b4e910dc57a28bd7717acf910a05e13cbd3517a4e9105c57b3caf45978ee2f29da52b8088816e2b2f264042c8b755178ce2f16004240bc37c87f02f062041c4bbf4977cb020a25dc24b104800490202003ebcbb7500f912c3d65da4807a91764a2d65400128baf5175ca2eb565d643dc681754a2e9165cab8ba77174cf01e5e03c40ba37fb8af2e6d921e30b9f900df22bdd25ce4807091735201ba403630b366172cc01b645ca38b937e940f001525c828b8f77b88e01a64000a40056485ebb4717ee0be42c916d710016121740062848591015a200328b7f516fcb90ada590bcb7b7693ee2ced402ac4001516ecf6f2e000428b73515dea2dc540012cb6f50006af701521340b6a7800b2b451e5b43400369614d2d95a595ba425896c4d2d7dc58db4b0b6b788e6f0e2de144b02696b4ff6fde002ac0475c84700115e5aa3c03c8161ef0005e5a841bbd80008d2bcde00334b497c834fb43df687c0b478483102d16320bc4b438006b100d2059c364169482b12cf5657dac00659628bd2396581380076966cd0009a594b4b3369660d2cc5a598380067165702c55a0164402b69655100a6259434af471644ed2259209b8af278006f9041e0033c00264812c9036058e42d058162ae00823205c40058800b32c3e0001b80035962302c357a43c00018800512c29c5864348680002e0011c58440b078c81120015c5823e4077b76120009c58038aff9002b22bf6200a480138000302be56579b80016002520006457a3c002795e50000e05782c00280002b

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (19*i)) &&& 524287

private def growthGroup3Data : ℕ := 0xf4380020000c51e8b000400018a3d0ef4580120140004aeb010042800095d40200850aeb2ba800900a6903a3f808020fd20347f020041c004001e00480408781b5c009008000a007a00021000140084000421a3c68ee0048043478d1dc009009e8e7a39004400b003400d00880100008018000883c0050028010089800a006002011300148c84000226b00b752084002000f0030001109ac02dd40210008003cc5d10800120060018480003cb0a2c2c18000716145a9028000fb410ade022001c0008018004083c00a00280c00080010002020200e003c00f2008008007801e8800010722b40c0401080e456810100210002800a002402600600180600020007001c1040058014005010400849440010018010002000200500200012b3000808a7b4e007804201400045a320002280078014020803c00f00280810070d0a313a00020918a450740004120d78c4e8010010517141d002002001e004001200d0020008030001a0050014004802400f003c0c000689e8000830000e13d0001050001e00500140a0001000148c8020108001a00681800080020005040401e006801a060002d92f2e18008108000a19d8208008b37cab620004240028676082002c7201bc000900697765dd80120122e34b8d002402766f077c040803a3bb001c001105c774003800220b11d0ab200104171de80d480400223bc8ef002200580180061800014002800c00880260050018011004800c0030022007372858b84002130008002002401d1d1476a4010038aae8ec1800008001f1d7b00001000223ae6000020006801a005004000c0004401002001e0040012004003c00f102000800400182008010af42bd002200916a45a900440132bd0001220002464d9936004803db896e240220058c1800091000126e1db8800880104a71546040802db866e18c0000791ae3ee810200b235caa202200100010004004803c0040010402006b7065508120013003c00f00240120020008018004b429d0a00220080014005000600b002800a00280104028018030004862900280420097aebebd8012014003000c300001c007801e6000038007001c0c0008246c91b000420b1ff9f0a440000823a0b500a0003c47416a0180007325ec97808400864bd92f010801691b36ec02200212366dd4044005893a003a20000b127400444000162560bd68040043407108d1000058282279a0002101aa400f402001e354801e8040038a3900210010079472004200200e3134006018001280280100100824c4d00180a00048004000980000900300060408016003000c6000024007001cc0000a597c003010200e003c00c0024020538027e8010048a7104fd002009000a09fa0200121c8acb900104260040010c000010007001c0090092efe27a008801300100040024024bc189e8042004c4f4b2c004010809e96578100210006001800804125dd977611000247e00004020108200a62680500090018b30020801c0031642021003c00c0030102005800e003020400bb2ad2360080420c97800c0900020002162c2001080018003900400400050051000410000b25e090002000700100c0002001e0068012010298c006020401c0078c5c0c00039b546d4c00900800100078030004003c0080044008007970c01008400082e18020108000a390a002010001409f4020020004246c044002000848d804800446a652aa20000d8d480010100412006801a300004c0060018600002001000780120143158a48040402662b1490084004c0060019800002367eda08012013003ca4502400260041488048004c008002084000818ba62e80802092bec001018002057d95f601080407e02bec021008001859802001132bc8b30012002000780060108024b3013f400110480065780042009000c4fd0100426001800202400400030004041008246c91b00042084144c5a0088026002800a002084cb176c84110009801e007804400f2c5db1e04400262e40b900048050af62fb4440004001e2b200220122bd8cef12000100078ae20088048b6b2dac01100926ac8fe08800084d591fc120001058bb61a00a004c4f40008480009800a0028044013ce603650010428514144e0110030c926c18009007969e5a7801200f3278c9e002401e0060018600003c00f003d800004801e007b00000db170a2400204105fd80020010848c4f0004020109000a1ed200400d00140de40800139c5463a800082216c108d200005d8aa5fb90040124d59356020041c511200a40100481012ce0820009001800600440124c71356010041e00208b201100440040004400108942d62898000112c3c00210004223d20008011004737cf404202006801800600120122c28c9e050001e2d3800c00088249fb00180081048b3c003000220d0018006030001a27a09e802200484f413d008400909e827a008801327f09fd030002827a09e8042004fcf0f3bc002106933e004800c01422640090018029e77f9dc001083076c002800410a0ede00500082146b40b15021002400600180900010be7313c400106000a002800420f003400d2040012006801a208002463d002400600a0c6e004800c0140004af0008402400095e0008804898424fc030007000828d812000e0e9c93f00c001c0020a360500038b176afc00500993ac65704001130004003011002000115e4040044400930b8009009801465700120133174b8d00240260009670009003400c0030220002139e4e880042133140c56004041ac511932004804cbe72c8401800980025f3804020c2728c2e080022600088b0003004830d00040060091aa862b000420d001000408800180020008108003400c0008402008800316d000031000062da000062258500080400838c5d3174300007001800108040130030002100802062e98ba180003da902c5c402009961400080140122d3cc50020801a0028014201004da806754003007b500c9e804200f8b3a2cd008801f98f91d6001803b31f22bc021007000a475811000ecc7c8eb000c01e002915e024003c00523ac04800791d6457804400f246c4fc0088008007801e180002400d253c048004001a4a70110008003078c000c01c8ee1604210004cb522d4880800780183c6000600f4770af41080026006929c024002000f003c300006c57115d800420d0004787120001c08110be011003a2b88adc020104800e003b00000c0004102120001d0b6456a240003878704080220078b1c2c700440132dacb6b0088024627800e4800030168afc4014009933e4d00044010001836c014001a00480120110050007001cc00008134a4d300a001400189a101400122c057d800a004c9a0267c022008000e62788400102675251008022000395e0410004000a494420008826ac44600801120018006100401c4cda4a20100441a53000480800734a4000901000f00300010088024001162e001044c0022c5c02008995f04ca80041132be099400802264bb0002404003897600048080079616000901000e2d48001202001e00200084010038be70010090007000e0038c00009040885f0088024003800e4010034007001c82000495ec57b00440122bd801800082240008030001044a28c261c0060098018585090000e0060794084002600200084400048b303868408004800400098000112cc0e1a102001a36b0dac500004800c002802200212e84b9001200f003000c0010228590b21c1008024b2364381080049642c8710020093278c9e0024012002000828000440040010a00008001428a040400c002862604080180050a28401003000a18984020060014005001200f0018006084001e0008004008083c8ba1b2802400980080069000112001000d200022058c16140280044005001c050008964264900a000f0004b52014001e5919924028003cb182c54040108800c00300a000f000d90e014001e0018004028003caf0000c440008000859c00802112c60b4d014002207408d08040034005002805000880025a780a001168646f6000442639e342c008804cb211dd88080078d80591980000f0030388020802600200aa00a004cb301dd4808007161458a980000e001c952000062600395e0210004000c000900100980180038404010003000408080200020018041003800a002800408900185780c0001000307320480026006000c090004c94d253410800998fe63f8210013001094c08800120038a1c110002400c000d0010099614000801020e0008c9e0240012c51570c080804c00c001000810700180af8084013001c00c010801e57d8004001084003f00080600080002cf900240100dbeb7b00402245790002050004000c0030120007d6e4cef802400f00300040140020c9e8a1c110002485021400080898018649022000f00300050480026cea56d61100024af60030201009800c00100c00090030b0a0208026587961e0040448003001c00a006800e0018050009003000a00880271188486420001000a001c042006445e12190800040030007018001911690ba440003000a001c08200244563b6110000c00300070280008002161e20200440072c3c4000889646001802020f31ecaf208002200060014011005000400100220087931e4c0044014003000212000080060002440001000f003c022008801a0068044011003400d0088020006000c880004400c000d200008000c00780220090028006440002200500069000040006003c011006801e49802001110014005008802200600140110020003001830000a001e0052200011003c00a4800020007800a080804400d0034110004801a006842000958056010c00024b00ac02180004c00f001008010998ba57b100020f03b00ec0c0001e3408d0218000340040028088002000d103802801400100040c00012001800c180003c71a0014020104924a003060000d00189250c0001a002055e8400010c5d313412000498ba62684400090abc2af4400022157855e9000040c5d2d3410200698ba5a6840400d00080020088026002800a011003d31c24700050092638304000a012000880b004041e001005a008083c3ce1c05100007801462e82400090014006404001e0028006808003c00a003c02800a010a37c00101080f38701480001e007801800500500040010008084000800200082130008b1702100262ed2638040804800c0030300006800a31a2002004003c00f00044120078008040804800f0014081004800800081020093158b4f01002265790ca8040044000f0008410009801e007800c0120008002000441e002000c04800100040010300006969e5a7800c0122dacb6b0018024000800808004448f22d48400089969a58b8040113002ab39000841e58800080900044c562dac020089169e5b5804011204ac8ee002021159991740040420001001000410915e000200082122dac004001042400200080400820b0f0010004109160ca9e801200e2c5cb0f18000264728006028005198e6638022007331ecc7804400e2c5cb1704004265b596d60800848002000c00a00400040010010111000800c100401a0066472001802c0070008002088800e001860000d000c003008401c59c200a0110038003000c003007000400100440110d08878008801c591a638080803c00a0030022004001e0078100212002800a0010424006001800208480032bd000a00400060008014008003c00f400401c0018006044002000c0028022007800600080c0010000c0010108020006001401100400050018002089918c6269040009001400400202105c32c02011004000d003460000a001e369020200f000400f000821a0069188041004000d0030082008000800200801132c5cb17008022757e91760100824b522c84100107d5f357c004020f1f800010088020587800420200445931bb4010089800857b0084013032400608080102cd8004004044c00c0014028007d5db577804020f31fcc9e04004120078006108004830022ac008084001e00301200041a0400201004104530bb4060004c5cb0c000a00098046001804201000108a400802246aa1642080083cd5414640a00080006003020020f00191dc0220010001114200c004400c000800300726ac58c0002211641990500102270c2c30400204480080030022009800e3b78060009002000c0088024003800e180002c338001c012006800a002804400e002800c008801644e162e002084c89b2c5c00410980143b7808200bab201d50840020004c2f201008240e7039c300007160c583003000e2c08b0200880240f842e6022004c001000402200931d6a65004400e2cd8bbb008802400600020010834001000400a0070dac001841000e1b58002102001c4449112011004888121fc0220061048076004400c3174006002801c000801421000240070028060004800c1e9805000e0014879404001200281e881000100020008c00002000495b008020c002800900084225878b0c0280044b2321a0060007971a58b80082132e34b1700180270aed544008044c0043158042006964662780a000f2c5c00400a00270acd542010044c0042be0040106000600180a000f0028afb00084203b23148040084cb17002400a00995f60048004210854aa97004022600318ac021003400300181200071718627804400c0024009200401c00216d002100343cb00240300048006001980000f21704a300402263160012201003c00a0028802006000462b008400d2c4013b200802258802764100044b18000402100896300008006011001000f0010429e18786201100531e5c7840220040008003030001200100060600022002000a0400440006001410008780180062100011003000c44000220408e02800044c0052129002008800a079204001100180040600028000d50e110004aa863278060009b0dac3600440132becb21020802000600180040821601317400808902765b580041122c60b1800900220010004012004413baa000021098dad53e010011200131cb0220010002639408400201c1003000a004001818100500081b5aa7a0400224c2e962e020044c00320f4040089000641e00801122bc8b86010022062b162e040044c8362eec022007800200200401093248c5d008801e57d9060030004cb212d3c021007970c5c3000c0103248b4f008801e64918ba010803c0060014082007104a007800821420948260088028001000a1010034af648a4024009af5058b80802130012112003002691b246c012003c0012bc8042008d47751d04080122c5d7eb001042751b80022020044aef001c004089962e58b8044013000c003010401a00218ba1000824003000c00a004001800188080130030001000c016001800602080257c35f08022007a4649ab0084008580535601800100018018201002000300304200040018005004400b001c0070c0002857b161e1400048b861ca808400808c85b580082120008002004042240423c2010803876e001c0090090eb6403020201116506bf0024024159162e002084c0040010008107200a5fb800a0113140c50002801a001001e010802400f003c081004800e59c001400d2c84006040021eba72e9a004804c0050014010089962eba58208013003000a00880220060018004803c0070014400104962e58b82080132c5d74004100261f387ce011005173d2c5c0140098dac00109000130014005002402600518ba030002719d17d401008a0fd63f5001200a3249455008801e67799de011003c00c00318000040018006300000ba7800e5008021299d80020008448b750004008089632106ba0001097b80423480001a0028bd6800802c005034500800453b291910020124015005020021c3f126ac40080485ed2fb4808009193c802808010f0010b0a120001c0020820004804400400044000888faf4ea9800011091c004002402200380080600037181f000201005801e00780440121ee0006000821058526380a0003c7cc0018002085800c003018000b1ec800600802103dc000c001042c00c003002200a000e002018000b1b586d6014002436b0dac04800486d61b580500098f663da81800141b586d602400263b68eca004803a0b482e00010858002266090000e7b820b6120001c2660eda004803e0b482cc008084000e003b00000a000476d120001c3d70f5c004804cb6b2dac009009161e5878012012324caf2000442064995e400408429ada6b0011009801e00781800093268b1700404260038008060002400a00280c0004800e0038c00008001c00718000163b68eca0048048007001c808004000e003900200b2bd8af600240250508f2a008804c00f2c2848000700303ca04080132c60b18008802298e2638011003c78c0324022008ad96b6500440135b24b1700402269ab26ac01100387871e14022007162058800440110f38781300001e1e70f0260000386e6c5308000846291df8100010805c478130000238a477de40004200851e04c00008801462e8840009003000c03000260050014060004c00a3174220004ad64b5880202138229c830040424004001e004804c0071dbc00c004001000780120121db000700140160030006180005000500140090070ed458b80201131da4b1700402274b983aa10200405761d94009007001f03f800210b17d45f50c0001c583160c01200380070004041006800e003a00020b2c2c00200402268f0a6760020420b0b4df40100899604581001201207c207401400260008002004804968b5a2800900716e28fe001201258056010090010000800201080384f4000c22000709e8001084000e003c00f0024028000800201400380520d706000098eac3ab00120121d3874d002401491b000c01080380010020408004000e004009000819fc00600a001c3a60018008045000c1d2c09000800183a5822000f0020008300001200162521040020c2e2bd8018009961e00109000115958b2d0500022000bb360180048b862d340400880006001805000e2c18b38008801cb1916d60080448b0600040240072c4e57904400092e18b8600280202c18bbe004802472b1ca40090098b062ef801200d00140020010420b0d15e00030048af0586c024009189a62680120092d34b4d002401a5b416d000480347200018102006985c61700120091c80003080801a3918e48004804c4cc190c009004abfa587848001257e95f9008801e390000a80100346850015020004961e0010880011a4b471f000c01a38f0002010802471e0004028004a46c91b00202131c744eb00404265c32bec04200420391b28080108407638d81002101c3000a0080212002c070082003c5f2003000208680140060044010002800c008801eafa172400808255f32e48010104abdeaf8844001348d800a08040174900e2a090003c0060018020107d23c38a024000f123c57b0104016002800a00204200051c4c001105abdaaf604400135780b6b008022459b166c02008495dd13d002008977b5013900200b0c081ca200801bdee4048400802c00a002830000980e40e510400090007bdb20040165b58002003004800c003030000980140050020209000c2eb00180274808df2404004800800050800090010000a200012a3f9258202002462818a000808346f11528202006800a214000410d00140050040412002000a0280034c5d2e48010104801800603000122c5d48f0880026000ab3c201004400156382020091642003020200f565948f01200260020008001802cb6b563804800918ba5a7810400d3174b4f040801a62e98a00410034c5d3140102006800a0028300012c378005010801a002800a001043557755d8240009aae836b0010213a36c0ea00a0012003800e180004c6c116780090068008002001200e0017bc0044001c0048012004803c0060018c00007f782361a10000def046c3440001a3608b3c00480386b2003c0c000a276635c802200f2c28b0a024001c9d98d720088040b302cc01100070d6400782800142bd800120002242fe0bf8030004d53a54e80600098d5635580c001354e553700500262f00b600c0002c009002406000404f6351000420800240090600016005001420100315342c5c210009800434c802021302cc0210180026590800c0300048b6b2bd00021093fc784f803000f0018006018001800316420300048004001000900680025c6082000f3158c560600026a8caa30003004c00a0028180004001000403000082becafb00240205a6969a00480400080018108006aa1aa88800c013003c004020401a00500140c0002c00f003c180005801e003020200d146468406000240030002480003c00f003c18000a51654588018008a2c28af001401600500140c00050002000820008980025c608200100004001400022400524b0030002cbed001c060005800c005024000800180070500010005001460000380060028120005800c003828000b001c007300001a007801e030004000500140600080276587880401112fc4bf018002833488d2030004066911a4060007800e003980000c002800a060001d4468c90080803c4bf12fc004105801200480c000f2c54b68018002257b000640100480090024060008189e00080a000d2f9c00100c001c000961e1020048be7313c040086097e25f80c0013313cbe70080218627989e0200430009002406000996d65b584040121970b4d018002059806720300040b4d000402100816600008082010000c003018001e003000c004804800400100810060008002011000c165859628000242cb0b2ca00004400f0011001008801000220100110014004020401800280080440030c3fa1c0088009001e002010200c48d9356022001091b17da040802c0062cf00180078ca63290012010528d4a32800024002170c00088400064944011007801e007980000f002131c202001e004246c404002000f33bc801007d0ae1590420012a1583ea1040022a3ca8f0040044c0090025000106801200480c000b944c001004041a5878004200044400103bc09000900080020004113a128af41040022a34192400c003c0013248018007992464900c000f4c70c92012001e0010002600003c0050d59002006000a06f200400c313c007014001a57a15e840100214600008048006000c003020801100100040c00028a2aa6bc044004cb712dc408010928aa5b58110012003c004002401aa2595e80440048b2348d8009007992491b001200f0004001018001e5b596d604100480f72c8c0060098012093004020e0024126010041a00500143000038007001c600006989e000804010c2f9c00101002180010004030004542950b006000784082fb00c000f183060c00042245a6d048084003c003a088028007a82a58804200130028007018001ea09a82400a004800a0028060004001400500c000b003c00f02040140040010044002860017900400868c062f1808010d003c00f0600014a05962e040044d1e14cec006004001e00400120114ffd4020050026a00161e1000448007002806000a167027a080010e2ce04f4200021c59c167000480384f413d0c0000700141a7a80001300281dd6000024007801e600003400800200040840bf22fc001200a00280070180010005000e030002cb172c5c009009a7f49fc8012010000c002180002000080020048040001000580000476efdbb104000e000800250000100010004a00002cb172c5c002109800c00186000122dacb6b000842400895ec060004c24a092800900a026c09b001201409281360c0002858116040048038008003c009007001e004001200e003c00f0024024004001e004803c00f003c00900795ec57b0080113000800f500001e0010010a00003d3e84f9c004089801e007888000f001000400a0011db50ba6420003c069bfd0840007801e007802801200200080050024004001000a004c0020008004109801e00780280130004001600001657b27a6020044c0050015004009000600306000080020008030001800097da028002c00676980200861614002010200e0019da20080218004246c00c00227e79f98005005801e007a080011003c00f42000220a089e6800084c389108d001008801e00781800140020008030002800288468020020005108d008004000a211a00200b00144234010016082084680400467e59f9000c004000800381800142d48b0a010401e00c4fbe000844e7dc16c880100917cf3ed80802102f9e7da0200420002000e06000400074d58408004000e002018000c001131c1020010001000c0c000380020018140007801e007980001000200080300020007801e06000427d50ef8081007160c5f6801200e166c59b060001c7590b34102004c0040010021009800c00300420130010004060001c001bdf22040038005000580000899249bc000600f2c2c004002401c2c70b1c001803caf000084200080006001804201015fd1dc002401c9b3962e024004c001001c008104000200080c00100004001002401c2bfa6ac0048038c923248005007970c5c30004210003c008002402027a09e8300004000f00200090079642003022000f000c003044001e00180060480040b6f2dbcc000088004001880200a2bd80012004024001162e024004c0022c5c0410098aec2ba801200a002000509000105ac96b2002042c0020014201005800a002800220b2c5d32a01080262b68ad8060004c56a15a40c000995ec58784100122c5cb1704080260050abe008084c55d157408010980122600044013039c0050044022002000e60000300090025020001962e58b81001130018006008801c62797f001200313102dac004109001429e80401102c5cb1701200265c315e40000c4cc4f2da0018006989e8cd002200d2c5cb1701080260050980008084c0012c401010088a8c2a2801200f0008af4010401e001161e0208044009313c4100068012627902000d000c009084001e0048004200084c0020008090008987e58c00300112bd8003012002658b962e002084c002000800500896d65b58006012313cb8c0080218001000401080400062be0080086189e628003000d00040010050022297a594004084452f4b24008109800a00400280030008006140001a59b18a000c00352c14af40030098a593b484100122be0af805000180008006102003000100084040062578001000411134e0d4d000c026003000c002043000414800401098a3e003024000f3140c50006001a28bbd42800084c51713112000090a2ef4fa000213145c4c45000022627966c00c00340f703dc1800098008003030000d0010004060001a948166c208003528f315881000698a0627803000d141c004028001828a000c09000300050028020086000c002030000d313caf8009001864d18a004400340060018c00006171862e00c000c2d48b21010042600100040400840c50132c018006df1d7c68180014002000803000105c34e860080848b869d0802200900060011400008003c00f0300016004001e0048030008003c009006ce7200080801120018006002401a00080020048034006002008800409e827a0a0001348d800a008401600180060008440afb2bec600008097e004000211003404e64010026002800c840004c005001900400580040010002110493924f18000260030084100042c0ae1378804005a46c91b004800813604d8120002626aa46c004803400100040010860002000800210d2bd8af60200226003800e018004921d4874a00009098a26294000122d484c300840265a90984008804c00900240300088006001804010c0008002004021a57900061008040b2100181040078002627802010d313c00a008021800100040048028b172de0004089a3b65c30082010475cb230200222238800204004444710004200087895a004800c013000cb23280001e5b416d61400048b102c8c0800889614585020200e00100030a000260120048002804cb23000c210007cde2590042000f122c48e00c0022245891c018004c003000c00a009800c003000c01200040010028022001000400300400010010010086801c00700600113530d4c00c0024007001c0180048b182c6003000895ec5780208012002400a00c0022002800a0180040c4f313c900006189e627920000d7909173010802270d1c340200831e4045fc042008969e5a7808020d02a9bc1402002057815ec0210049e3c45cc042008987e70d008020c00040010108024579000610400400440018081008807c57d8020113000846600280205a796700210034b182cb4104008800e22e8180011117026b108001e57d80064400040ca52dac008109224e893801801344991260030026002800a010044cb8c0004081006224a69c009000a4494d38011001600600180090048b522d4801200780025c9000210c10a7afb0280024007001c0060050b92000404100480025c600021092e4800102040122110844060004ef0ebc3402008a1a7069c02400139a81e1e010021e5ba8002402002e6a0787004008796ea000901000a2fec0090044012214f5f4050004800b002000c004800a098812000e0014120024001d7778846900003000e003800c009801c0070018012001c004030000734b1ed8402004800e0014001104801c0008002209002c2ae00042125d880020020444af62c3c2010090002000a000212417400900480145fc0012009002c00400200880060008005810800c001400b40100160058016600002c00c003000c007842c10b00402120060b0f10040225ba96ea0480028b752dd4090005961e5908200111000400e012001e0008002009003c0050014012007800200184001100004001500002000080066000028003000580000506841a1060001300043f3200042457b15ec020084c3f02dac10008907e05b58400112000800200102265dd977600204483e82bd800018907de1f7000811200080020c0001200100041800030af2000c20008800045c60140013000400100102240014cd85000040001000402008915ec57b0100213000400c00900240010012012004e6670f7880010906841a106000142fec00900402120010018012004cbbb2e4801100496405c6000600c2bd8001200042576107b000084300090024c0000500060030600009000800200802261e880042200044007003080008797d45f5002400e001c009200021e004a00a40800380092fec81000480185f3900400e003000c30000200048012060004000c00300c00084cac1df010400e0ee43b80030029757076c802002eead0ed500800507681d98018014baa82c3401001775485b28040028004001c0c00054c9200b010400e002000b003001c0498750010043035d0ae002008616285b780180112bd80032004024002dd44820003c008002c00c00880160040018011002000b003001e000961e11000480012dd40041081678003020800b0004b3c041001659e00020040840bed0010088007062404380180132cf0b8100204201cb072a006004c008002000c007000c0030018013002c00b003001c5c096780020840b6b2dac201009170200080082102fa8004021001c1c61926006003ccef0e2c00c0079926000800c00f33bc001002801e004801206000280012f9c0440060008585050000e0019da6002041411f870cc00003c0042c281800071614002010400e0019da200204141200706c000038002001c0420060004002010400c000c0070108018585000804800380030010082006002200880440132bc8003081002130f97621020040002002c02008980040040040113002c008003002600580161010030af6413c00408995ec76400101130024364200801c00486c64010038b0b3764021009961660080480130004001005001c5ba8010005002800100040180070002003800c00b003000c003001c58a97f60090038b062fec0120070002000801800e2becafb000c02657d964204004400020008010084dcd4ec12008013b9a9d8140100261a1001884000403420031100007800800200003093534b1700204261a5162e005004cb0f0008420008869859083000130d2c00600082141a5800800104283482c5c00a009962000600900130d01005004801c0008002009003800100040440081924649004400f2c40b1701004260010004008804c0040010021008000c003004200f2de000200104260058016c00002c008002180000500025b580802122bd8fe208080265b596d60008448b592dd4004105dcab72a00180032c5cb17000422657b15ec01800480040010010108058a1628082012324c001001041e58c16300208044005001400808800105ba803000a0008002003002003e85ee006003caf62bd800300996d65d8800a01200080044004022001000c8008045bdc000400900916d65b88012012001400500102205c31f320500040f9734e400c00906132e688020112e18af0028002000400100c00050b0f2c3c02400896ea5ba824000f2dd4b75028002058b962e001804cb6f2c3c810009000200080060120004001004402400100040088044001000400c00796f000580082132bbc00800204265d880160020848001000400c00815f65908140010002c0080030024002800a006003cb752dd418000516ea5ba830000b0020008300001400095ec00600480060018300001801600598000142bd8001003002400400042040028083002c020086018c004004010c2ec40030010424001800601400402d70b5c60000a1642003020400f2bd8001204002400416ea0440029d303cb40410089926649808010a74b8f3b010402267799de020042c0082dd41080050154de0a0040102bc0af601040245b596d60208049d283cb40410089702649808010a000800230000285c080040020840b140018008108962e57c00220130004af20500022001000260000280010008c000050002001180000b000800130000165ba8004202002c083031800c00196de00300082110b142c501040265c08008002084011e047804100895ec03f044001300200080040214002800a0088040005001401100799de5ac840800b2bd80082080024003000c120002c0040010240005ba1e002808800b0010005082001457b00024020048af6000480800915f65908120010000cbe0042001400096ea0080428b862e1800108804d275d80102122bd800122000241520548044004c001b8001001068500007081000c6f49bd2000441ade8b7a20008834004001018000180060020500003000c0060c000076fc80ec0018046df801d80030085bee03b000600fb7d8076000c01d2b3cacc011004cb3695940120099646001840400f2cc0006040801c5918006110003cb3000181200074ac92b20050013955a55600900260009630011004400100040220074aad2a80840010955a5502080020002850e21000380050a1c82000700a800200c001009fc0030180020e7439ce1400038e923a4428000800080022100011000c003480001e57b00024010048c993a24001109dbbbd46000601409d401f030001813b5bba0008850276ea3000210a04ea00f818000d9482520000842600098a00080434c3f30fc0240085baa003004400f0024009000442400180060120040006951c028008b9ae107a00200fb738036000421812cb9aa8008040252001d20000184b2e69a00200e0960004480000604084c0900000fa870981200001db98e67a01000db72c26348000076e5750c9000034007001cc00007962e58b80102130004001001802529e9c34102004caf63764208009963058c000211139a0e68180001e73096d60010448c92324800108780021229008003000424320100076df048a6000046dbd090cc00008800211f1004003000800750000220038006005004cc56315800210980140050210013948022b0080418627989e3000030c4f313c600006f4f2e5b2100010e9e1cb6440001e0028440801004c009002418000a00140050c0000c038022040080260018006300003c0030008600009800800303000132c80b6b004022462b162e010044cb862bc8240008163057902800110018006010042200180060200840af82c5c0100898012004806000b0830c4f00c0022000800204400425150004012008ca2600080440110824c4f00c00220955b3c40100401360814840006826c102908000c2bd8af60014024005189e11000300010004005009000400100240102c84006042001e70316420440040af62bd8002109962a585012000e000400160000200fb83ea00500501c407d400a00a00a80fb006000e07d41f500c0029283ca0c04400464f594180880084a0f283011001393d650602200246491924018003c003000c082008000c0030a0001337ccdf21400026003000c88000480020009400008173e587844001207a0b170010426005000e0300030007001c0c00018014005060000e001c0070c0001a0050014050000c1d9076006000603ae0eb060000d075c1d60c0001c0ea03a800a004c1d3074c014009800400120001112c60b0f12000226e59b94300004c005000d200009000a00128000113710dc530000220028004a00004c005000580000900046de008800f0008dba01100205b596d600a004800336c804400803780de00280132cd8b36005002401f007c00a004c03e00f8014008000600184080102c08b0200500245b4189e0088034c5631400110069ad20d58120010000c00a08800085a7969e021003400200340900080004006822000f069c1a630000286ab1642200084c00a00282200020002627840010d2be0af8000842659b18a00080434b6831400100868006627802010d01480520420026002800400600464c2061c50000649840c30a0000e0604181042002658b962e080044c00805f800500982f80be0102013002c0880020226003000e6000050005021c0140088008003980000a002c00b402001258b962e041004c006001800808719385ba805000a3444b6b0084024004029e0050040b172c5c04010995e45c300060132dd4b14001041660096ea00a002cb172c5c0400898010044000a013000400100c0024000962008800440040010022007162e58b806001304a415a004041e00115e8028003c0022c3c05000880165ba880800b002cb7520100160018016102003c00b0008401009800400101080112dd4b71001041667499da008044c14b927420010916f05bc030000a00040030880014000800421000280023398002088993664c80420132bd800404004265a916a4020044cb172c5c0210098004001006000f2dacb6b004022457b000242000480060018022005161e00108100112bd80012400024002023c020804cb752f8000a00516ea5ac800820b0008002006002000316f00410028006000850000880020008048011320811400044226408228000884c00d001402400480040030a0000b2bd801100900260050014c00003810904203000068014005300000f002800a03000180050014420003000200094000068014005090000c040c103006002607281ca00c0048af02d340210080002000818001203e4009108002207d8012210004400100040c000881ee58b82200132c5c0ea00a002600281e882000300e52dac08100901ca5b58202012002800a280002857b01b41200048af60364240009170d23180081122e1a46200240240018004500002400c00300c00060010006002400a002c00c0048016001800c0c0004e4580004040109187c61e8a000130018006000842200100040010844b102c405000088106004800421102e80b940800260028006840004c005000d020006000c0210400209002c00b0030012057015a410002400100040021050006001802400b00040010048016001801204800240a00280600009813a5fb802400b026809a11000260008002001082cbfb000402800617ee004001400c001c00700300245f797de50000480900240a0000916a404580140130004b7500104165a90114003004c00b002c00c0088006001801020a0008002001041657900061010040b7500200081051642003024000f2bc8003090002000100040090034b172be0020109b7acde902800136f59bd40a00026003800e1200041bd46f44140009800e003860000f6f49bd10a00026002000818000380040018180007485a030910001090b4058220002400096ea100082c006001850000896e25ac800820b000cb75002041458a162800084440520148110009800a0010030011909c050140001b213809e2800038049012411000996bc5ae9800011000800250000260008002c00004800100058000088088003010021100f8afb001802600100800048040b4f2ce0041006801400380c00122c60b2d044002320a15ec40400364142bd880800715e40018420010008c00211000200031646500003c0070090140009481400188002102c50b100048026000961e10800480012c280440079604581001800e

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (55*i)) &&& 36028797018963967

private def growthGroup4Data : ℕ := 0x5722b750080070b5059c208000f1924b4f420001c00298ac8010010005003d000107000a2b1201000415c861d402001c31a957c84000380053135008002035e313a004004145c507400800967c3738401001000548d90010080b46351a00400405b87ba400800967a23b8420002745a13d1040006d9e48ee1100009d1644f4420001b6762d6a400802487e2ce1001004958a59c201000924d04f4410001256209e884000274580061001006836427a208001006c84f442000211e8237a420003e3cf34688800070b145c9202000d2b0cb59400800817d2d544010013a1c3264900006800a00c28000102520008420001c4a41924840003a3ca32c5100004156edca20002122accc92400401dec5688680400203840031008004070800420400098edecd9400801f1d8371ac0000423ae00218000080002b00901000f0005601200401f1d7801ec00004000500310200047418dc61004010165872250000091d3152a880003a3a42a5110000747465fba20000e23e8d54500001e47d18fea00003c0fb0005400007c744dc2100400ed0c3a07400801d1ce0014804002239b0029001005800a91b20020120015236402002424e800e880002c4ac4785008008680e00c220000b161c4f4410002447a09e884000480054d5900100967cc3c4a00800b0014006400401d9fcb25e820004b3f764bd080009000a63da02001229c0c7b40080240028e44802004ecb72eec8010020247659a01000907a6cb340800124ab246c804004016d00090010020246000a8000108dd134c21000211b9269844000405bd13d10400080b7a27a21000108dacb30210001f1b5164244000381478d99000089000a00620002107a2eca9480001252cb25e880002ca6a2e19200004800ac97a00201016c16014400008000af264008010a6a31ed200004c15853420200128d90b176000010002c6c680400433d752848010090002db390001128d8400240800119eb1776801002db636d8440800846c0000a00801200051dc20200219ea80028000841b586d5c4010058b4a532210000e8d7057340040211ad8ae680400400054d59001008000a5f6a01001029644f4440001c52c89e8a000024a5913d1100007800ab00a00201017204f441000082e389e884000103894d5900100202085f6a0100042960b0a410000852c1614840001000548d90010020b4a27a210000e00051dc20200091a9b6848800036c816cf8820004e766d9ea00400d001400840400099d8b67a8010034005003d01000212ec000a0020108d20b1424000111a3b6764010012346339c880005c68ad9d110000b0014c5d4008009ce5b66e20100200053175100005c686d9a1004008b1d5b32200801be8e468482000433b047f0801008947e392a01001016d000f4080022002800c8200021ee90005020009739089508400091b1c726400401e2d40e4a804003f3ad2c29200009364cd92040200900152364004012002962e80004480056c81002006800ad8fa0400090925b1d21000161242652440002f39f8cb9004009000a000a0080120359b0c200801a06b361641000240052e35002006800a62b20400090015b034080018002b60480100303bc33bd000104000a5c6a00400c0014c56408001919135fa40008223216bf0800104671562b200020885b0018480001600297ee80100480052fed002007000a59c204000c00150054008018264942cc000044360cdfd00010786c19bf200020ecdde30f480001b187141e900003630d2839200006e6ea585208000dcdccb0a420001b186141a900002630b2e1920000486c1623200020f00144f441000201b05888800083800513d108000866c6d6c9008011cd89ad52010023ccdb5a4220004399a6b48480008194c9f908020108c211dc2100020000a3b840080400012bbc80800879f427a208000ff3e44f4420001d18323b844000400e6012d00010613ce5c6202000d1964b8c404001b17ba77460000362f64ee8c0000613b81f4a010009276cc9920400220a0be108040024141832900800245e062b100020cb0b5abc204000823988ba90000380480005000088894600520200098b9d8b22000412309800280004462e32be0802006d84cd5a10400090f1045d480001dcbc9b2621000322e22e6c810006800262b1008012b084df9084001ad5535502080039aa5621c42000745be00224000126a79a9d104001d16f0008900004b3336a608020066664000a0040128b740d84000421998d826401003332bb04880200645aa62b104000c032404d400401f16b81b080008440c903b50010070eb659c180000f0930b4f300001c0028206a00004da84364c42000645a85cd900400d26fcb064080019e6a81da801004b32900050020096650000a004012cc9f326402001c4dbb4fe808003a2ccf349040007dfdcd3d901000fe5b1a77202001f162960c801004b318cc5d008007f2d4d39101000e8b10c924080025161c584804003e2c08afd008007662b5ff200400fcc50002400401c3c61616c0000109b069ac801007e618d35900400f0014002400801fcb2b4dc404003e2be2c190200097e33cb1900801226b8b8d200801a4d618ac41000255a159d4402006800257a100200ee575a6510400200b4133c81000104ab0085020002660dcaba02000e09ec009402001230f989e80800243bf267900200209565fda0040048aa0b1521000115f417c81100025a5c6954420006454a91912000118a89a56208001398180cea0000443021bf500200886040012004011cc0394e400801a4c718ac410003098c2e348020064154802a400012af750662080023e62200a8100048553af6d0020088e1200130000092620002600001a3c6000480400380052eed0020088f18001201000f20c400c500001c002993c801003bcc318b100008981acd2390200090004af82080013e611300800044c0d62e64810006906264f200400c68e9168048001257b98d8210002497f2d3c820004800a001a0400090014b4f40800181b292f8a0000132f1af1d000088000b144201000e039c0dc5000009e5e19248080040976af0101000912ed5e020200101bfebc0404002637fd78080800448ad0031080002051041b210000c244496c400041a48892d680008262772c8488000665cb5dc90100091a04b10402001b13a98b64400030480000500200785da000a00400fcb8b929402001a2400002810003c2ed0005020007d764d1311000040145a274020012002972481000389662c08800106c4dd5d3900400daeb4c5628000124b2d758a0000346732bd980000812c25a9202000d03a0003402001a01d88ba900003a26c326c90000944d464d980001089a5a1c220001807408d080400362642be0a00007000a000a0002110305a17200042244c800e880002400500050100088182d0a10200111a040044400012002961e804003e25a2d48880004800a587a01000e8968b0b21000122a50e709000048728003180000806fe0063000010cb2490c4100009964121884000301962c85080004800a0062040004ae45a0b20800204a84492810004854a1ce1400008c498d0310400101600776402001e4a08018810004094a67f9008009c494cfe9200012cafda01210000995f3400440003033f40150020021292cff220001304d000c44000260cb166082000243001dd5008007000a588204000ee4659f8180001dc8c1a34280003b9162f7448000703decfaa02000e09e99f3404001d1222478500003e2432bc0840007800a003202000e8908afb240001e2a9961e9000040277000904000804ee000a1000100014afb400801ccf5b3d210008399e666f4202007078264920200040f04006408000802397ce8000846b6f626c402002447e598102000d2504001400041c002989a810003a23a2eec8100078c5ac512400009001400460000120fa961481000262372d34802002000a00624000120014006400400800280068008010005000908000411df1062010008ca0ab5d4800021940d6bc9000043278ad79100008e4ed5aea200011001400a4000412002801880008343ce1b59100007800a5a7a0100090015601400801e26c969e840002446ead5d080002121e36b220000f1a04004402001a484d6a884000109081b59200007800a483a1000040f386d6480001e340800880400240051c8d0800020af75a6a0020120016b4d401002400280028400023c6787b100100902610f6200801200148ab400401208e800c800804724c0011100008e49657da20001100140044004020002a63880080108f431ec801008800a001a0020100014b4f4008024217989a80004361df2bd088000243bc000a008012c91eb3d220001159d977640800121dd0005000109000a001200010dc910bbb20400080028014801003e1d345ac900008c3a68fc1400010c90c0014000225921001e80800499975b084200048d0247620001088744bbb24000230dc96a48040038153001d10000482a6003a20000dacb4b41100401e47018ac4010046b2b6628900008800a000a000212871cb102800025591b30a200803c29313f502000491bc001a00400b1d9c82d400801d0e1801e80400461c2000d00200710285c69040011e2f1980140001fc5db2f8280003f8ba65e0500007c376585280001186e4001440001f91b1936800044c0053265010007e46acb8100200b215596f400401728232d8400803b233e2dd00100591b4cb5200200b9411338200401dc5aa3fa400802c62a2bd1001004f168b75081000400650054020009c5916b820400221b1000500800911a4468a00400f1cf08d0408001f0d6d618810002000522b5020008000a64f20040042155251400401e42a801e880003c1343551002008000ac97a002009001400c4004020461169a80004248be00050800024346ca71100008ac0594d200041200295f688000342b30005080004000a45e200020f00148bc408001e00291768000826afbabe880100480d264da10000d1834c5622000080029172800083c00522e502000788aa63da20000f8679947240001e45a328a410003c3d260a0802008000a0062040012178000440800122b82638401004a19b0005020007800a457204000f001400c408001e002915c800083c00500050020021158392a00020fe279935200802390d95e8410004192e4568500004432357310020111834b21220001000280068800035926ab842000843250c9384400098638af42100022c92b246110002411c48f0820004c3168ee100200b0d808a0410001244f972480100101040019001007f12c579880200fab6590b100800956c15e24008038035000d008008000257790080121e2800141000250bf171a401002e17d3498820005d5a45cb884000bab46ad02080018152913480100388972c08802006d5965cb880400bc8418fe201002425dd598c00002617c2ce10400065595564900400c0a94898408001c44b960441000243e32c41010008558c8ee120000e1f14894400022356223b85000038037224d00008811245c6900400d2244c562080013905177642000372092cd8840004800a0062080008001400a41000119030dd0800803888f2e34802006911a62b1040009221cb8d200801a44218ac41000258e1638022000642d6581104001156858df100801a57b9b2621000258de637420200642d0581100401100158a240400138fd31aa40008371f93158820006000a004a0400130014b0250000278fa801280008371f4002900200663e6437202000dc7c886e408001800290d48100033c37000d00010963e0000a02001262ed8ba084001a00281ee810003215f31588200065b73c37110000e21784a3420001c1f88c588400038001315880010610c458c240001014b8b18480002012a553840008300f6e19c800104d534c4a900400c1e90003408001cc49310820080381bd002500200790bc251a20000e2174002408001954a1640500002614f2e31010006c29cc45180000c04d8009400801e0c695f0408003400500090000848fca00124000090014c5d400802200298ba810004442b1b5908000890a036b22000110014c9e40080222588dac84000404b11b59100007800a64f201000800140024080022000aac041000471d084c500200880d5098a00801184b8bdd220001309716a448000240053279002009639e001a004012c73aa7d2008022000a5364040020005a9ed008004079c36b21000120016a7940200101e70dac88000480050005002009638553b1040011000585f2020010c30d4e610400200052d3d02000495fc97c04400090f48c99208001c0361932401003b84ea9b8420004000a003200400da9b563f1400008000989a420003784ba9a8402004000a0032040009a9a563f1400008000969a4200024005000900200210765a7a800009c71531c4000427e139072801004c00520d50200094240c27100011220d184e20800255303092420002c18948c9400007d4bc99f9800009077cb4d410001752e162c2800026a5b31848800068132001a04000f60f183a1004016c18305e088001082ca95c8080044236578108001103a0001408001e002905080400200050019800004d4a4585920000d04dcc4d420001c00298ba801003b1c1000500100901485c920080100290b92401001f8de8002800804981ca92c0880043034c0b810400c5685818100801bc1c301e240003400548d9080006972cc03880400c6014b98108001200298a081000318046004082006a5b8c01080400e5fd17f3028001296e22d621000395a15fec40200695eebfd08400094b70c2d100801c96e2fe2210003aa3b4e1880400885f4000a00801219cc00150000238dcafca480003c19747708400069030000a0080111cd8b0642000100f8971a84000200052059000106865262b2100008065d1dc2100012002902a80008241ac2c19080004545cbee880200b842cc56210001ff69f05e40200457d65f4c2010059028bea902000d0088b0b420001003500048400022a275f1c4010058a1e8ee100200fa8957c61004017083171a420003e1052c08800088af78bdd041000ec6d80014100025081000280080497b75ed4208007636a000a08001284040014004025c14166040200461002cc1004009000a5a6a10000e0014c4d420001c0028002810003800500050020072f4abd1841000e153c65c440001ebcf18b6220002c01c000d1000068ede0032010008a8457980420012bccaf18120003400147f4801007d41cbc40500009e0816ad1004016000a3fa400804381e5e50408004f03abc98900009a824bbb2000220002a3c280080447d1001d080004c1ec98e1010009a814c9d1400011c0d2f204008042a035e304080048002bc6900200fa80578b0804017c0ca6be24000340051769080007000a007a01000ea7f577809000114fe2ef621000240015df0800087aed2bb4020010f83d0b1421000200028b5680200420f216ad20000801d8001a0800081ff51dc2004016bac2eae11000240015d70802007635e6282040009c6bc00140080245e52ea2201003bed05d28820008800a58ba00021200157494004016002ae908040020005001d000108800a002200021183a4b92404001b8d38fe6801004b1a48395010009000a000a0200120b7d73c200401616fae7640400200054771001005800a577a01000800157354020014002ae6880080287e52d3d000084800a8ee200200a0014aef402001506d2e6240004260d95cc0800084e3214ed20001097b80018480001a002a67680080480054ced001007000a5f6a01000a001535640040142648faec000044299c61100008785338c1a00010e831c7ce48000178be418c900002e0c31f35200005c18a3e5a40000883087c94800011062170c90000231782c29040005e2ec585210000b0a669c9400021e0028dac8200040299a71d000087000a36b2100010c59970d20400238b2ae1040800477f05c144400086fdeb82890001032995c8100802105e971a42000400012e34802008000262b1040010efe86d6410001fdfc8dac840003a0bb2e348800087d7bbf710200121eb51dc20040163d595de40400202df4770801005800a98e200200b0004af4200801cb812e000c000257015bf44010070f4c001a0200105bfd6fb0600012b7f2dfa20400387a5000d010008415e5bc100200b82b8b782020010002ac02800804c00558050100098f40b79100200f07256f1200401df5d220640080440012d088010054152000a2000121e68aef20200143cca3b840080296e65b9420100505528ee100200b18a800f500001c002a63880080396df5b701010058f26b6e900200e5b6d6d804200103c8adb24040038e2e5b4c401005a3ce5e808100080b7caef202001104f9c5c400042c1975b20800085e29f8a82000108068c6d648000258a7e29c80004200d71b59200009083e36b240000f107c6d6480001d046d320400042208d5afc8400078eff4c71000108823cb8d20080243bf5318400042208e2e3482000962918a3a000108035c6d65000023046d310400042208d5af88800070d2658c210000e1b9a08d40002103bd2d6a6000024001a5f0808008800b8a2a0001081de7eb620002103bc7d7040004200fe2c08810006800b8a1a0001080017eb740002103b8fd6c40004200fe2c08810004800262b10200121d68001410002504223b840080360832dcc808006d2ecb56081000aa5d5105202001a0eb8ed080080387632c088010058ecc5882008010a5c56a510040154b8220a40080341d71d910080070ec65811010008076cb38202001189e2d2640800485f6001d008004018d4b5300000881f0bed4100015be42d40202002313b5a7c82000752cc5c6920000e1d8476040004234b2171a50000381531d7d0001080ebc8ee100200b1d74aef202001189d23f8420002f1392dc4840004000a0042000108c4d44f4400801c3aaa3b8400802c7512bbc808004000a9ab200200b0014bed4020010b402cfe104002a06a2c088080089c5cb3f080200b59f567c08040150339604400804712e000500200909ec8f0a02001013d91e1404001f89280028010049670a5380a0004a20ab37080200a59b166902040147172cd4200802d664597c0880042cc6b30844000917cd1e620200154a4528e420002000581810200048002b2b904000900140014020014000d288410002712247708010050e825a1110000804ce940400401702f23ce410003b121a4fd020007000a03aa040009dec5644101001e09300028200040476000510000708b0b1a900400819d16352008011bd82c6c220002c19b58d48800040e74003a0040101358c5d400801c0ca000e80100340050031040005a3ceae40804008001400c408002039940b080004231180005080009622e000a100012810e92920800122760002800803604280fd002006c083020200400d81011dc202001b01fa3b8400803426c0019000106c07662ea04001009b0006400041301c98ba801004070f57a48200058e2c5c3280000f11b4b86600001e00280ea810002c0052d35020007800a09da0800080014008408001e387abd241000237a05790300007e1fc5b4100020fde711f8120002187e166c400084379ba45c402006abaaac08820009a454bb5208001200280ea80100346cb2ed4820004ef31489084000957415cf10100160ff2b9a8010034344572d020004e1ec000a0001120358b8d200801a06b18ac41000240052e49002006800adeda00800bc3c69074008019872d2104010031bdb479c8200048dfc37ea040009a4155bf1008016e6d2b80401003201f56f080200677a748120100120690250404001200295de804004828d00210200048de80042040009001400a402002400282768040036016a3ed001005800a09da08000def3e01540200243370014900002c5180029200005c026ad4980000b00146e3408001f87484a080400480058041000085ab42ad00c0000d8048b10280002500895ec6000046f9d3dd0820008800b008200020b1b8159320200122100010840003778d36984800068c6a004210000da3a4bbc2008018127800280100468e7560c8200060dbc000a040011c39a8e52080018ded9c5c40100370e5a38c80200637b67171040009a38557e2008018127800280100430e3a37d0080080aee0022400009c38a8dd402001e2bb800c900002400503a9000089000a62b2010009a3650c622000223698da4840004b78439cc4100087792000a100012a355554104001d86da30c404003d5515538420004e1b500120100121b2cdd320800134682a8c204003b0d955208100078250001a02000fef21544440001c040aa8080800346ca48d90010060102a9fa02000d1b29236402001800296428000433bc15509080006e19a007a08000f1b01236400401835fa46c80080330bf003d0400080d6c5aca100008dde95382400024ff4aa6a402004b0a3fa9c804009000a627a00400811c80024000421bb923f84000843ba8547c80010889a8a7ea10000c18a54fe42000182c50d20804003c3921a39001007bfb2000a2000087f5c0014200016fea0002880002c00548d9008006bf9a8ee180000b001413b40100100028276804002000504ed001005800a09da00800b0015236400401afe695de6000023ba354008001088c52a7f220000c13514fd440001833d800290000405d453e91000043f90a7ca20000b7f1d4f84400016002970c880002dfc453d51000040ce8a79900400819d14f120080100028ce4801002c00519c5002005800a59c204000b0014b3841000178430006802004bb9d2c61004009f7365b5a00801300140024010010002a464810003c00531410040046102131204000ec200262410001b8408cd6810003b08019ad0400068a745c3202000d1110c92404001a335170c80004341f732490000868cd059c208001019a0b38410001e0028010800803fea14b68500005fd3e7288a0000bfa814d01400017ba796404080045fb5000d0020090b66001200010c0014b384008019ba4244a210003807b0009000086297ea5f040400cc1b4b0f200402000096584010031fa92d348200073f50598108000d0a64b38410001e17c000480080401f12ce1020007bf4a61fa1000127e90c3f4200025831000484000430630009080008000a001210001019654b84000424002a970840004b0632c8108000860c459021000107e7d4b44200024fcf29668400049f9c003d0800092962a57840020d52b94ac080041a3250008800043b05700212000096e88592082000e19454a1240001fba1a93e200803864f38690800042935ba0880020ec14c0034200021828d0c444000301d719390010058c9a914920000f192caf2240001e00280068400043050003d20000950bca4b100200b15f85cb500001e32317f084000200e8036900800401d02b8a00200bee4948122000223212904808004a85751fc8100088c7e70d202001218e0b20404002219e8c7a80004370452d65080009bf15b9b904000f14f0b7140400221c550a0808002c00506a90400060714fc5300000f7e30cef400802622228e88080035f8adcd4840007bf16577910000e18e0e1a404002223a16b2800803c0052c19002006000a628200400c001400a400801942228bc2040035f7d517c8001083ef2a2c980000fc0c4c564200024fbd28b640080340055169001005d07ca2a080200d7de0b232004020002a8a4800802f729512440800683c0000a80000b1884b3c204001c291800c808002e83750ec440006bee8a1e104000e7dd0af42004020a1ba872200803543737e44010068002a19900200e0004b24200401d81698ac600003c0050005040006000a000a04000c11c4612420001afb61c504100039f6b50b884000688e2106a10000e7da542b20400222650c1e800084002c183d0020080994307a00021100b060f4008022fb3283c48000440052d35100007e03e001a00010d1824003408001e303a3c280080286072d65008005503ca06100200a04a800140002222a528108040028005110500008402bca03a00200a00151e14004014002e02a80100430127d51400009e022fa9b0000120204b06410001bdbd501a4000435f48dc54800086800a59e201000a00152364020026187170c880004c005494500100502265c32200013001523640040262f9a3b840080280054945001005800a59e2010008c00b70f4004015b86a7da400803a807dc28804004000a000a00200a001400f4200025db93e70a00003fb717ba54000073e60007a1000120014001500001ef9995e8800802df322bd10080043e5e98e100200b0b7d34c22000257fb8136840004ad7900050080090bae9dd100010b041000150000162eb162e804004aff513a10400097d229a6108000f4f813d8102001ff47a698440003922b4f6040100780028fe100200fbfc80014000224000a7a040200480ef2bd1080005dfdc57a102000b7c840014010024f8f8002802004a7eb4f1480100880de5f6a00201217204f441000222e389e884000443890061001008800a00c200200b00140184010016002803080200200050061008004075e27a208000f0ebc4f4420001d3f0276e404004406f4d59008009000a9ab20020110e1000750000102d98008a00002052630fd001009094c007a08000c116800f42000180eb800c8008032fd9dbed08000776bb7eaa10000e7c051dc2000220002992480080380760005080007000a00c200801301d8001410001ef7f2732420004859948a5001005800a2cc2800011001400f40200237e716044008045efd2d488800083df857d920000f0a3260448000102c8800c804003059200110080063df4000a080012001537d4004016f7c6ddc40400336ed4dc0201007866459e22000087bd536b202001cf7a15e44040038005162d008008bde29b310002117bc935a20040222c4a6cc4040045eee47f0900008cf749af880200b7bc11dc240001c0029a7e800802e7b72c0880800404bc581200200b7bb91fc28000209aa26a6100802deec4d488010075f8a91b2080013bf144eb4100026f7416205000049ee82bd8c0000880029a2100200a15e91dc20040160009dc0404002b6db4cf44000869c5c99f880200b479d13c10200117e0edba800802efc1db71008004266e99a840200bbefc0014020024998a6601040022fbe00050100093dbe8f0a0400107b7d1e1408001f7de0002808004afbb00050010096dae67a8802010bee9c2740100177dcb84e8020021eda4c7c8080043db298d90100081598aef2020010140cf30800802c1ca2bd9800008051457b20080101584e1a4040006f6ba62e400043455e0005000086bdaa98a101000c1570e1a40400060738aae810000e78c4c4c800086bda09891000212f9e93112200022f67800280008484f92e190020070282f6720002129e0cca12020018f65a61e401004b6c74b88404008000a004a00011000144c240100197d74b6c804004930844f04001078a9258c200020f0004d4c200401e2a41c34808000dec74248800086ed849838c0001000140044800018002800684000312f19de44040083d7c590102000b0391ebd4080016717244a210002c53b2be0810005800a00520200030014c4f40800060349718808000c005313d010005df52000a00401238b91b210800160028012810000deb72c80900008ed546428a0000d7ad0b202800020f59a59650000300050025020005ed40961080010d14b0d3820200222951af6a000045eaa3480a000093d5295f1800011da752bb100021a00297da808004806a0025200005800a577a040003001400148000161e91a70408002dea734e0880006ed306bc881000c0014d384040016955a552108000d2a84a98220001800a002200800cda50d20100042008e16a4440002af9e4a30800108bd4894d9008011146c001402001b7cdcea850000304a22cdcc00008800a0052400012145800a480001828980149000032f994a30800108bd245c0904000f124a74d400401428800068100030afe4a00210001800a61fa008003ed10001402002428515f0408003438700050200065f2c938a0200039d14bdd1200018f4715e440400340d048d9004008000a004a000108001400a4000210002fcd08020041e8811990000883d1023920001100017682400021a93624d42000441269499c4000885f0e000a080012be180014100024002800280004404f67a0d000086094457c1008011be00af0220002200280148010023e652bc0840008defa8fe100011013b04eb4800024f3ba3b84020040458494488000689d2000a0080100015e634020010925976c20200200584770804005800a58a200800879c923220400217bba43ea000046f721315400008dee4262a400012d9b8be2120001df3021242080037e5f31b04200066cd0906088001013040034080018000ce404040021e63480c900007ecd08fa8c0000f479cccf10200112c01c5c40004202df47a8801005ce348f4900800812e807540040141c68002804002af6d4798808005000a58bb00000b00151e1400401600296b280400204b52bbc808004000a000a00010d0014001400021825823ac800044433b08350020090588106a004012d9791d1180001e002800282000484a6000d040006894c001a08000c014c003440001800280028800048053000d1000068496011a20000ebd64ca8201002425115f6402004af5647148040093cae57c100801203c0b02280001824f160444000336592d545000073cac5ab10800109bf51bf204001c24e08e080800426fb46f88200070934237a040010bd526f9440001c24a989e8080042f529bdd1000070928627a040010bd411bc440001c0261630808003c15b124d020006053408c202000d7950af8204001a24898b8808003c0050029100004000a00528000080014b684200018002969a820003008131410200060902000a20000c00f0002480001e00280128000834005002900010600de237a80001001bc470500002000280028100042f3c9b7ca0000784d8000a04000cbcec46f420002379d08e084000444702be082000888de57c102001145e1176080801e8c12302220003518045d44400060058106a00401045d1172110001b79c161e401004000578e9000084000b2cea000108f924b551010017d8a16ac40400401942c29040006e92e5a7080800b0110af0200401f79b00868008046f35010900100781fe5a09800010118400150000162308002900002d1492cf83000050058004200201100b000840040217980002840004af2f2cf0880008ec78587084000bd8ecb3110800177950002a0000426c34508420005cd8462b110000e1160001410001f3604d7e202000de312dc8808006a27c89e081000a44ed138041000600288ac80400342a644d4820005a25c773841000a9ae66b81010006f1896e4404003903944a8408005000a5aca01000af91caf62008023f2315ec4080046f219acc820008886e8919100012001400b420002400280108400049e279a790800077c865881004012f908b102008024035886e8100048005353500100488445aca0020090c78be040040137892236840000c31e2f8100100608665fba00010a0014f6c4100013d805e0a800043c0053dad040004800a6a6a00200c1088b5940040197822236840000c3d6786d080001bc3534f210000ebc0dd97408002534e2228440003bafb765d080009000a005a01000300140084010006f0c17f6804000de172fed004001ddde00c240000c0014f6c40100240029ed88020038005002d000085800a004200010abbb441e400402420e0010801000c3cd002d002001800a208a000111001441040002237710008800044668b43d4480001ec46617100010f10390f342000120af17c0802002c15e2d65008005000a649210000c781d0984200013340972e200802401d43b0801004800a17ea00200c00144074004018f0215ee4008032eda000d02000975d858c2040013eba8b6b4080026002800481000240053005004007000a5f020400090014b75401001800296ea80400300af2c3d8000083bfe869220001177fd0d14800020002964080004276174310410007dd9cef1a000212bb35dee4000213b082188201003c0340f9d2000084cdc85e081000e7788b8d200801e09e9776404003c00500318000084cd4804080400e779d017202001e01a07c29000041de62be0810007000a1eea000212bb11de34000424ef1171a401003813d2c80808007000a001a80000a0014003600001409e9776404003832a00052000076c0e85a908000a00143d0400021fb0317f642000280050f3d000087802e19ea020009005c3ca400801975bec06840003badbbacd0800073ba05c690002100014c92400801c0fe00028400038005006102000983f8000a08000fbab83b64010017756876a804002aeaa0b0d004005dd5216ca01000a0ef0c9244000141dd960c880002807d2cc100400582dc598201000a0dd4b75401001c0028012801003be313ca04800067c64846090000c0015dc0410001faf995e84800045dbf000d00100903ae003201000a075c0064010017af51a28202002e63f3b1020400721025e80802010ba4cb0f200801e18c1620900004800141ec8010083b58649900800b76accef202001408996ea804003838a000900200786c05baa00800e000507320800241c395e88400032e8d2bd08040063b4e000a040012768c001408002531820cc408004412a4015010009759aecf2020009d785053120001cece1684420003e62b416880400706f417b200800f98a5059202001c1bc05ea804003ee86989d08000706ea5baa00800fba16625420001c1ba16ea804003ee82416108000706e658c200801004bc37240200141388242802002dd9a2de080400586e05b7a008010eb2504e21000221a797248010033ac80da5040008dcfe1b320800117648af84010006ec995f0804000ee7ed770802001dc98ec72004003eb0d043210002219f06ae801000e61340f44080053b1281f100800b7624b02200802081ca076201002903940dc4020050002819100400b0004be3200801773b16f06000039d8535308020065cd4ec0200801375ecb214020026ebf20504400041d794094900007bafbae8100010a75e834a40200261a24c0890000240052bd9800008eb9669c102000a0d050174040014ebb97764800045d772eeca00008000a003a00400c97f4b02204001219d960480100325fb40244020063aea5c6920000e400d0020808018e84a002401003b5c82e78600001eb867fd9400003eaf2e5f400800600296e2900002800533bd04000502825aca01000a00065f12040012ea31762402002c0cf00054000055cb4000a000212b96400140080247f51fd0200042cf743bcc401008cbd47e6101000300165e940400121948650820002802c3ef9001008039c7df20800109794fbb2010006002cbc880800243240c8d04000582fc000a10000a758cc932010016179800c804000c2f300190040018634eb020200030c65d60404000618c00fc808000c0aa01f901000181c818b220000f0390315440001eeae1f44404000c0e42dad4000050622dee20080030c45bdc402000600295ec80080440e17565004001bab07d090080030390b6b50000172e81764400802430d000d100007eb647ce10002110b0c00b400800600296e2a000046e420005000108baa05bc1100010753cb78240001f2e41f222040029d4e3e48804005cb8c7c6880800b7530d4c20100232e21f12404002ae3f0139004005dc7c000a0200119704f85210001971d00048000846e390009000108f5500012000211b8e000240004221618016808000c2fd2dc0c0000585f4000a0080030444001402000609505ea880003c12a0bd9100007800a000a00800f0014001402001f7194b60600004407b00050080055c6217aa400012b8c02f6480002417b16f040400482f52de08040093a7a179200201274eb58b20800192d61ec8204000dd363d7c8040066b367b088100030b242ec4010021f0b9eb4208000c108000500100785d2000a002010b88c00140400257106b30800804c005b87500100985ce173201000a0b9cb0f4020014e9a1eac5000049d343d54c00008eb267a9088000a0b5c28c40004160028006804003c0052bc900800785ae000a00020b9664f45202001416b8004802002cf313cbc201007fc2657810800113cf4c95110001679e167a220002be122bd0840008818857b280001100b007e40040207971d8e220002ee122c3c8010084b1c78f88080037490f20201001603d162ec000030f193c604010066b1e78e101000301e8b6b5000015ac61e34402000c07a2dad400005eb1068b88080107468c9320004220028006801003cef03bcc401008dc18004204001200142bc4000215704801681000482b500090080055c0a00420400120ab4006420001570180169000049d0b3b48a00007eafa767040801003bcc9242000160f70006801003be0d2f8c408007854600220001110a8c00740002201518006800043c2a300190000870090003200010e01200044000222024000e8000440048000d000087800a1503000011001429f6000020002853cc00003c0050a75800007051b2b3a0020110a68b174008022e7c98ac600004406f3aa9001007853458ba00400f0014c56400801e07b000480800340052c3d0200078524000a0040110014b0f400401e0c40004900003c0df2c40c000078520001220000e0a3cafb300001c147161ea00003c28d0009080008800a000a0020110a2cb52300002213e800482000400050005001008051258598000100014af0408001c14395e0a0000382872bc1800007000a749200010e0014e91400021c002b9d280080380052bc100100700a8591a1000100758af2480001e002b9c681000100057381010002000a137204000f9524e761040008e6eeabc410003f55bd568820007800a003204000f0014007480001ae6b989e800803fa8701d5200001db992a1201000db72c26948000076e55ba0900003425994f9001007010203aa400003096000448000060028008802004a53b2d488800060392000a10001207f00014000222129800882000340263141020006398e733104000c01a4e65400041c002ca688100032dc20009080008eaa47318880004b700c504080018002962e802000c15e3531008009847872d9008003070cb0b20100076dc9cb660000440053141000106000a00220080030004e332008006002800e802000c005083500200183d45859080003001407740080060028002801000f54f39504200066a965b48810004e9e5cbb4200021d3c3976880003c005315900010601c0106a004013d524d20102000928e1c562040011caf2e60800105b95c627901000472a4b2020200092879c2e201003f5433854440006ea8a71310040107294e1f210001a00280028000831ca43878840006000a000a00020dd510e1d200801e100840082000342010819040006393e70b1004010b5f41fe4008020023800e8400044005000500100703f25859080011046cb23420001c02380088200047a6e0005008008800a591a04000e0014004400401d6cb961e4040040005000500100780f6591a10000e008800441000220f596164400044005000d08000683c86a6208000dd4e4ded22000076c88022840000c1e4353102000703bcdde2400010d4e0b0b204001ba9b18ac40800380053765010006839c5b5a800011b470dc82010022002964280800380012c8c8010075afa000a00401136d0b28100401b6be161e40800380012d48801006836e000a10000d0014001420001ba909b2621000381b43249010006daf2000a008012d478bce110001b27349ca4400011c6a35cc8800020362579204000cb5e0001400041ee349ae441000324e32c2c880002035a000a04000e35acd680820006002969e8200030d633588408001b8ce00524000123584d5f0820007a8e9ac040008441a90009000106c9b46ad1400004b5dc19f410001b26c1aae404000c1990685010007daeda8e20100039354d5720200060d28002801003dc61000504000938c5a8d90100030684c9920200076ba1a98500004019a00190400026a346a10810003066800341000092661932404000c199000d000107000269b100200c9324c562004018002dae480080340050005008008800a000a0080109314af310800196b695e4408003751534a85000076a28690880010d0014b154400019a899a422000436d692c8080800882fe649a0080097158d1720080160508002801002dc54345880010502f6649a008009021c174402001325a9a28401002dc4e344c8010097bc0689110001171340014004024064170c800043806a71310010094958679900020a7124d1020002240028016801004000505950200056a0a65f0840010342ccaf100401f6af495680008481642c61001007800a000a00020f0004bbb204001e0b119268020025c452f64802005ea006838c000100014008401001200280089000028005000d08000519e5250084001070e4bb120100080a738708040010cbb33c440800269ea677080400b052cb8d20004220a49724a000045c332dc0a0000938646751800011d3c8ce510080160a080169000010005326d004009027464c90100090014b8d401000800298f680400241382bbca00004e9da66b880400b0014c99402001209716f040200100052dd500800482545f020080090014b7540100096a980028000448cbb32e8408002000a005a0100093210ca9180002065219441020024ca0301c208004800a002204000ad374b70100402008e16a44400035c252ec4900008b8485d89400010d364c851400016e1019065000028005002d008002699e63c084000c0438c75408001806518ea81000301062bd1080007020a585980000db524c50404001ce0b18ac80800380050009800006da94628202000f7050b36404001fa6618d824000381042e31002006b82662b108000fb518002404001d6a28002808003c0fe0361200008003a630904000c702cc4e2080018078185c4200030005317504000601dc62b10400090014c5040800136a098b050000374c1314c48000869806290a0000f0014b68408001806817f68100040005f73d020008000a005a00020900140084000412e01019e8000841c020339000108000a03fa04000c001407e4080018002e97a800082cc4c312840010818926238800210b4e8001410002569c8002820004800500050001085a6e5dd900021103040c04400024dfe171a410004401d30b88800058170000a0400110015bdd404001261b986a21000300582be0820004800a617204000c6fb4c0d200041405237e080008280a22de082000837d85ba9004010b4b4af0220002200280108008026d2b2fc5400008da4c0482800011b4980904800025a5497c4240003808f00092000087b905ec880800bd2a0bd51100021ee397a02040028089000d008005000321f10200096f74bc2240001e57b9744208002643b2e5880010480ee001204000c01b0ba0200801921c173a410002407190dd00010600ec03aa00400d01cc001408001968f973240800340052c5d800006000a5c9200400c0014b8c404001321815de4010028005b47100200580025c5100400a00140014080022002961e8400040005000501000848545be881000ab45cb212010017a4d96ee280003b49a2d9c400105000a58aa20000dd264b671000415689966c4080047dbe2d54410005f4725ab10100100014b0a402001a023161482000374972d384100058088578100020fb44804340004236888084800083c037000d400005806e001b00000b00dc001500001659f967c180003002c002100010880580042000210b4340014200025686167844000440052c09008006c824590908000cb42c002404001c0028046808003a40f2c848400065a0e001240000f2c4cb1204200196829628400084001b2c58810005da0c00fa01001100140034000420584960a08800240162c190400059606580888000b

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (55*i)) &&& 36028797018963967

private def growthGroup5Data : ℕ := 0x2e908002a01200f001c00f003008810a000ba41000a8048038004003c00c0120428002800c003021200e001400600181090078018006000a00488500050014005002442813284bd1fe818021412c63fc8fec1090020dcc3730dae06008406e61b98878030042000518ba0050842009003c00f003c0c800a001000400100608050a4629180010304028523148c00281820138fdca9d24b4422004001e007801e070001000f003c00f0308009d1647e5048030200ee8ae3f082401410078be80078b2c040882cae0003c5960104416006001e00500421091b5a50c2bec88100715b256cf452004884c00f001000402880160020010002006400e000400119d80c4004001e007801e8900010008002000644080085851614585011200e8f8c00a0028809004e8c567fc7be2140042d0000063e0020441d67f00031ef015000ef69ca17000401108a001e004000c004844de83088c223402401a563958decf0012209003c00f001d88000700080078010044803800f00205a5002442000780102d20012210000400d0035009009d9d7675743a062004c0010004abb0320028007801e536018800b003400a00281c0005800e002157a062002c677001c00a022401c002000e1af018800b00140052aec0c80099962c978d584040840bed6438c7b041401600400100068190014002000800340c800990011e4157008600205ce2ad63c6041401600100022de1c0000d00080012080e00006ac025c9200a08600205a51690ab4030401623a08e9a22004600b8ee43c30f0c0a200716145851614051003800100040014800426dc93722dc800520092aa8a3d0020c01002687c554c768441003891b201400f50200082e9e87048a3004010d0ecaa98ecc882007155451e8010a00801091b201400f3020008002001a0068a40009003000f00204090020a3600200088048010005001400503002280020008552806200400100042a90013002001e0020014085003800c0028004040c01dd04d99d666814401218d400f0021009002000454f153e0190048002003c8a7042021000100100bd020210b6e08b172c5c0c0089a46c91b23c2304002123648d8b591804016000801800790120140004008003c80900a000a3ee000a0a10034a982a5ca960088416002844c00282c000928f86eb1d1c02210405000078010024803c025003c008022401c2ef001e5450204108001800f0030109007000c0078018084803f41cf5abd694024012001000a51c8412014099425e7c400c010a598e57b246c408804acc62bd923620600242e4001e00110a0012001c007001c109007000c00200080848038002000800f20440240010004007903001229706491ad51400020b222c915148a000104cc16c3411020441c007801e007a090008003c008002104100595100028bce0900450b0a0010004022401c07b04be000b02001283004c60ac50c0004000c11a800e8440038a5608d4004422001c003000a002838000b0cec00700110c000580040038004488004acc213d0af6214002566089e857b1120012b30041d00608110090de2000800e40c00485c7003c00222400242da000200390220120bcca797c400c400a15ec00080024088048af60004001206002431d0c74f8b818401400180060020c080083ba71bf14ee0818012cbd6dc8b6b05400240028018003a120004b2f1b712dac190009000a00600088280010001003c001201042800780191bd80121142daecbab2ec11200967db1bc46f080480245c816ec002054002400380023ceb10000e11d0402228544000808e82011142a40004000529c4005044802448a1229e9f81a0012171c38200081900090f380020008044803800529c00050448024003000c2c13020004001800619dd81000214dc5fbf3e6004844c005001c0074300020464c6dfcf680502101274a5a2968049007864053314cc0448038004001c0080304020002000e0078190010003c00f00180c40058010004000c062002058c28e45a500244202c614722d20012210163058c0ab80c010811931b7f3d8010884071929ae36800a0420007801e0028182014001c00400140c100a14d0000970c100884000d003000c1000628003800e0010188008001c004cf4c0c1005800e003800a0620022c91b249b50064001d648d920da782a000f6d39d9eb23c40110814b235b80020c8003b3cd28284f34600008007801e007888020f2964a5c0004150007e79453009e68a0001000f003c00f120041de93fa57e952012013003033e0014401108067c3d809e0804042000c0cf800510204201b08846273280010964bd92f20e040110818fec9794b620408423558d58af00310026004001000301900040008af02bc002110815f65f6970c01408433bd00d0056580001b1a9020e0839012009ced73bacee1009004820e007801eb00003400513bca54400441608380100042c0000d00142b02949008104000a00314a0820082c0050018a4e410041022a88ab1a800122148d3634dcec860200680060b700100488010001000400140240260018b4600781300044945b304944208084001e39795ec0a0084ca3cb1b6c6e0124020007801e004041200f000400119dc022107800a3b3800a013004c76724bc635008841c22780022c620280131f5000128e501400980020008c6a01108380f903e633600242285ac962f19a88022132d64b178ccc4011098f0e0028408013004c00800140e4100442811d087a5b581a00120d40a2f2dc40d0009000241201d841100339bab16ec5a208802491b246c91b00540084785b0a6c240a200416b2d82b610051002f398ce64635008842800781ce0050040309003c00f0030c0200619246497372011802e326261089f0288011193130844f814400b146ca26289406200610aa000c2d804a004ac5bb169afe00884259c8671b9c6218000bce3f38e000802210400043c60018c010048002032400a6080024002800e003a0440080014004001102200400d5190463e8110033d0f10904240b00016002800a0060244014b150b4f6be808a007161459c200a0510038005000400760004100c585fe5b581a00122868a1947f00d000915ec00080024110048365039e16c0088429cd6170c5c31012012002800a0028019006b5bc59c167000c8035add2d3cb4f006401b9be02d22f6003200d8c4000600188090090010003800e8600020a112840761030801a2d4000e003803200919240040010019004800a00294160048824008001c0044300010031800e003809200f002000800180c800a033c0020008044803800f001c0074300016007800e002218000b003c00f00180c100a0c92002000800c8037cfd7745dd1006401a00600180040188008160c583281c0c400585ac16b140c06200205e84d5856a042401c2f4940a5f6821200e001c3020c080490080b4a2d2061e06080400040c083020224020007801e007818800b002000800200c400415ec000801e4880048af6000400824400244ff14011838188014003cb0a166c188007001058513fe0c0803800700140070018228003800a003800831421a4009060000b0070aee07980140048838003039f359406000800480120048b0000c00180e7cd5d01100200120048012540003000309ef35540a00120048012004948000c001827bcd4d021004801200480122a0003000400140070018228002000a00380083140008005073c0041880004002839e00304404d914a22fc000862843480120c0001600f0014005001400610a000600293d0048045000a002800a2a00018003000a4f30120114002800a002858000600180060012280083000c003000928004184c2074e28d801220e24fc51b24fc00b007161400180120450038b0a0010004020841c00213a443e800c212b0b22ea00040500888006002800a005084c003002800908c001c000800200080043117d1c9d0b0ac024089d85317200020300444bfb2bd8af620180246aa15ec57b100c0120010006001810110895ec00200024a00048af6000400425000240021c3470d020420c0010b4f2d3c102106800e002353206008349c90028004028401d60b039f16c880411327222d803f840a009800c00180061000c400050014299100c02600283ae00288140132c5c011271040a009d828123c5ac201044c9c4b045a911018026003000c002070000e082c0010019011009f99fe67799a011803da8269d5a7410880263b38532035004600ecc789ba8b380580078ece14c80d4011803f32126e22cd016001e00500140029840014cc789b68b2c098007001e001001e80c001000c0030005300802998e001800626000040030006001860400866320060018980001000600180060818020006000c0031408010f33fccef33402300734ecd3ab4e8211004c254afe9d9b012801e105e61c002802600e003c00f0009810002000a00084d804500380d8cc44001004c01e003001a0032810008000730e09b0049007800200284d8025003c0060034006302001000280044d880442132dacaf633d0023009000841201d803100300ed1dd4004008c01c5850002001088200f269c9a88ab005400a0a50294455c0110453305016f30400c800800308864d1200410d001827b085d020084800e0038018062003229a264c001602001d14c9324000b01000f001c007001461000a13144c5452a1050048007001e294600801a003800efb6b040009001c0048a480e0006000e0020002060804c007001229103080195eed7bec3704500126942bdcaf6802a00896315ec17760150046bd1af5393f0088226006349058b81202130029a442c5c0901098c4400392fa00a04408ad1e089110010628002c50a002805400f001c00725e00140880014006000c011803c4640010004001062616c8008002000831215c40040010004188800c001726a28080240030007934282001313f000a0029a00011001627d0014e00008044313c09180068052bbee4c6bbd00c801f5dd0e5d5d5041020d000894200105001088008003800810180506811a040e808204120020008002310000c00240040010890002189a62816a4428003c0060018006190002000112c40020a002110010007001022100a0008003800e038003cb212c28b0a014041e002000e00380a020f89c440108d50500088d0234081d01040834004001000401c001e4ab00064aaa0a000fcb3c9540ca900a006e59e05e065480500362651004223414002396806541952a0000d001c007000c50800a0008003800e029003cc502c28c50006042600200081950a1001300140050014004189000a002800a00a04480f0001464c04a0028006000e003028400c003000700181820020004000825ec10004020a000446e04a002600144ac2058184004895436f0d3c128004c48e00110f80610032b93895391b04840264a783c11290242013ae319ffae1c12800980080038004248004000700100021100420006001a0060184014000caf22cd8070008001800480120450052b7367919e3004841e006001200220a00040030004250812100992815b533a043000240042c28001002441cc5100024701006012f29b2b1cac08220088002006800480180480010034002408402595100180011840014cabc00a0008c0200a0012001000e0380013ca5caaf2a9208802200280020068814013001400d00044280098019955000ac100048009001c00101480080056550002b0040120024001001c07000200551194460411004402a88ba22c2088022002801a0011006012001400d0008821009000858500040048838009001c0020148008c51000240a10420120300af4030041010781805a90180408083c0a6001000c0248008006801a007852000d0010004003003010480080020018009083400d003400f0640012006801a0078520009003c59b0010048084000c006001409100440041c8000401840120020d0a002008600d003400d24cc31000a1264341442a188005000f000800f6004024003000c0cb062000d00180060018e0000800060060014111004000d003492e0c400280010fc800280c401400080051fe006200a07b80eb001a188003c00422b40050248009104116049500680141c6800600342a00080e34001801a0d000462068817285024800807301cc002860200f00100040010003107855e1579160011044480a0abc8ad0408222492055e38d02401110008002003080410900040010014402084b27dc9f327b004c01a006801a002060020f00180060010300104924e458001a141004000a0abc2af0608022006055e157834001124902af1c68220088055e1579160011044080a0abc8ad08082201a10684157862001400080020030806009000400600044120048922248c2af0c400285793370cdb8144010f1dc91887d5880002001800600182800447c76245e1ef620000800600180060c00110c9a013f2459300009f8eb93564d2811004c681202c0044240008340805a00221200040014005001403200243e904695ec188003c00500140020c4001ecd7b35d5ac0680013166c00f87c402808a000c003000c091003c0060018006088801f930121d0f801240040018003c96c308004000600378d8184002008502140850488022042810a0428444010c96c085021409200200060030014181003f259021408502c0008001800c006064000f0004005002904200980080020008180083c001001400c4180026cd6b3595aa8680013003c59b87b800a08a001e007800800980101300010004010061002401e4079260000987a409424010c0004000a00111fcc00083c71e00180034c0001b0f2c3c847ba20201100100040010c800020008003000c05008241961617c5e0c0041e57a23f857a001420819ec67a003030008680080025676180044caf22bc800428800200020008002003020f2d3477e2bd802600900060030b3618800348ed23b41710c800120010004001062000d0010004000849000200060030bb2188003400400100050c002254f791d30e594002120e2838a0650023005800400100041088048005001400502104280060018006094000900040016610022088800e00600144110038004001000400c8008587961e587884401100145ce1234111007891b0dc8e960150020005173874b044401e2100840000804600e234eb0eac3c062008435c00600140910038767001479f006802800180060030e0000f64bcc9e2e48101104801e007801e015002000300091e11808010000800c003020220f2bec64b000410110795f60009642080883eaff2d4aafe008441ec9e9170590821020f2110300001401300a116022a800a009805045500044552440028003067fe26030400d04a0128001400a084115600200080140424af600040042180024c9ec32f577024020f000c8aa2d340a100826380020008043004400400101961240008002000c4538440209000400dc85c320004800800200082408010002160c00200602230c0809a286888801386107761434444009820e028c10c18800500070030007110801a026809a33bb0400092c2cb062fb4019007001843e800e01c00380e7001f20d00244120050015906304000c001c007001dc0000680120048122e0000340072e48b92104041200398a0628082020d000800200080a2009557f55f16b2011803800c0030002008c01600600180063080011003000c003184000900180061100c01003400a002887e60800130608dfe37f8244014223088b2228022104001200570fc018043f1fd000800170000200048014002806010fc7ec0020005c000078012005000a0180440be72f9d8d606080180011614001005200e02ac0090025400109961458510cc0d00048b026342aae10202260048012004830400c002800a0028180106801200490de00c082400a00280ed00a8008003800e003823000e001c007001c1880070008003160c0c40038007001cb8c0680018e590496125816000e1c6400600242041084a0cc458f080038044b6b85221491040226c3c30f6c3d0144010000400100046000898a3628d90ac0110850109042485400884280060018006030010d0b1062284dc18008a551c58798ba2030046a8d3174b0f10900220050014005030010900281d22c8490100780140e9164244080408512c3cb17180022600180040050c40013aa306d62c3c484008d51636b161e2820046a8a213c13b10180220028004002080c0110014004000842400888da1c1426e0c80050b0f0008002101802222a855e3a58c400142e18c92c74c180089961e0010004212004400521107f800a80283f207b6002805401400140051740182006800642010520130044af6000400121080248fe027620f801411204ed1fc119402808900180060856340004000c003042b1c0001e2db8b6e41f832001400331c7003002a004001800640280c00448af60004001208042400600180020700008000800220dc0c0089a035090d4c8050084caf6000400121800243c2001f8e000c200b002800a0028050106801e007800a0c40050006001031e060801a376801f8de008600b003000c0030050104801e007801e0310020007002800c0188010bf22fc6bf30054008003000c001cc800071026be62f96111004c735003c74602280103858d6a007815000809f427d83fc30400a15e40018006108044027d008800500504282cbaf075000120113003c5fc003c0c1005801400500140c10034001000454e002421e09b800a002803201304dc42f1e10009087083e3fc000280a004c0010004784002421c00600198d401a000d0c307d80e1000908488ca1a1000280a004c0f903e60e6008842811d087a5b58188012000457615d4809005701f4efd3bc4048048c5d3174c5d00a40125c92e74b9c8112009314153e5ce0089006e33b8cf0f08004845000c002008700206100060018007980200a324b80e324800b006bf281d80fd20448025f940ec07e9022401a16b8fd03f3809200a1ce1ee0000409400953bf4ef2e64004844b195c64b191430001b8ca6326001001210900085b4003d80100900042db8010c040048005001c007402401200280080022012009f03c42410902c000682bd06b41aa8048028b0a2fb5356022401c002800a0078212014a760cef5cb80a1007000a000800ec00042418b0bfcb6b031002420a8fb25dd81880122bd800100048090090bea043bdc000484538012e18b8620880240040010004004c00b2fb57122fb402600599deb8899de013002c1bdc6047d10098017064000c00310440120028007001d0c00048fa03e78f8a060802c0071cf000700980100020dec002004c00800140051f1802208400140038008860002400c001c007430001a006000e002218000d018c007001c0620078018006000c061005019e0010004028801c005001400301c001400106f60010026005be05dff3e04013002c00f003c00c034001a007801e00501a00090cfc33f1f080d000683480d20f8206800247b14014660048801c00381c807200c4010002800a00280d0004800807201c805100403c50f0c04803080203de8f7e59c024400e003000c00300d0006801000400140680024af6000400c241002457b000200512080121ed87b782f00d000a00185850e360d0003800a2c286ca060801c0020aec2ba809200a173c004165000b00716140008004221003c0030008b1718100263cf0f3c0008620012001c00782a1801005800e003c14ec04002000700120a503040140038009052019000a001c00400040c20098f2e3cbbb5e11080496d632496d5002c01f04c8f103c3014400e1e13153c54806200400180060008181003400a00280040c8001257915e457904440101b586d6a658a800070dcc006001411100486d61b5a994290001e00080023be81a0014039800a1e00c2000480180060f04a40003800c0030782510001f4c9d3254c301a00131b9800c00284220088dac36b5314620003c0022c5cc5d009802600098ba59c060020d03ac0eb00040e0009000262ea00a1800824067019c0010308025043898e2a988a0013822476e154c45000985203b5c10c1820050007003c0071104016263898e2a730100082c18b0b2ce002600715e40018006102084000747851e1101021000396b25ac880810b0008002000808900900062bb0aea084802a073314295f002c01c0078004007801600d003c00f003d840008801e007801ec20004800f003c6a660040160040010358b01000881bc5e7179c10900a0eb23ac0eae00484246350032fbe012801a007801e0028340014003000c00141a000a000c00205620c40020005818c00c40202100060018006230000b00140020021200084000a007801800c0450006001074806040162b95f78006008600d0014005001403400a15ec57b15ec01a00491dc000400101102100050e7a39ea040109a4dcaf281702060080e70b175268022042c727589162302240262c1801e392a00600b10cc726002100a0040e5cb102c3e044804c583003c72d408401616b0010396205000800140018135800108800a000c096c000840727580960501240263218e4c0042014008133000f1c9500300580080020008031003e92cde9e92b002c01a1e0800c37b010c010125c71c00180a40080e3038cc070011084000c003000c00444120060018006003020900287170028045005c0674919642282003e033a488b21241001e00400100040340014038400200148030091642003000c082083c02506a0004141001e0008004002980200b001710305750020868004001000a600802c025010c004241001e007801e0078340014002800a1c4004c004001e0040e1681400215df5778b6b280042438609982ba841200d57695db2c60c001088e182660aea204803470c1330575202401a005000c0031480010000400a00310220090018003000c52000400080020008008c01658bab8a58b804c0130014005ef58c02006800b879000a012082c006000c00309800200028002000804c01400200080020c0800a0de62ea0de484080406f317506f2440401e0030008002830400d0020005175404900a2b6aada6f20011802c00800180060a040200020010003024200f003000c003060800a00100040dc20980024af2000c0030980020579000600184840100010006001810a0078008002800812800240060014006094001346e15ed235102011204ec13b314021200687c40010db24080448004001400408c001257b00020009014012a3646d5559429000915e000100042140040007001c007024801a5780004001080601008686bdc308011106d1985c6169a090803021a1af70d5006041a00280100042210008a328b8c2d34128006000e003800e081085000600246c505002180020008002021200c003c00f0010c010060010004000860400306b81929ff90310028004801200798020102c18b0654f4031007518c5c6161406080328c52e30b3005040182d68012007801a01454f153c2e301c00060d7835ee18c0088838005003c00f420401610d0d7b861002220e00140050014c0800a0d7810d61820c00838005003c00f44040160028d7635d00160141ae05727fd014400a0012004801e600803c00900144270a00420004800a213860020f16b45ad07f0181005800c00200100c08031ff01aac6ab41800260078012005004030e003c009001c040186801e007801e04500230b3c2c81090190018003000e00502c00080020008002006800400140050014084803400f003c6b2600041a0030d5e35704c0008002400900250200860012004801282004306a800046aa04500263530c3a32500c400800040011a700620040d4a352001e038004c00a002821101804100048d42310008030d0010004001016000780120048014818004c009002400741400260030c6e000a21000fa2fe8bf38680620042a66a990d3e038004c69a1a6f7770640026007801e007830800b0004009002506000980120048d2e030084151e547551c0600426a8daa3458b800c21300100040014009106d1720030d2208c003e8b8001868f044401e345000400108082111a3000200084041088d160018d160068049517544951606004260014ab60311802011003c00f003c60008a0d0d28223b8480803e8b40c1039616000274570d0033f8b00013120c59a19f820900915ec000800240a004800f06bc04641800200e73f8cfe3020600b0739fc37f0c103005839cfe1bf860850020bed4960b590184016a7529d458c00c011153a94ea4960060088eebd44fd13c0b0003c0040018003060022344dd139bad0c08013a26523248c813000780f603dbf7e03100501960659fbf0188028005097e25f804a00b001c4bf12fc04500598a06286ea60c80039fb80c14305058001e002001200482c000f12fc4bf18b00700058006a6a00060540040c4f313cbe708802185f397ce627848010c00240090024220086001200480121200430003533c003032002033116d6fb580d0012a21813b2e30022086510c09d9718021043063100100090108218002897e25f88c001318b000400240220860c58318bf5a031004cb6b132df6c01a002531e9b8a57b14080127eadfaac1ac06200996605a695f603080414baa1ee87a022402400150f343b8102210000a878a1dc08810850eca5cd0ea041084802516283920224019ba350e94398112010196000f00200890060008001801e0540030004000c0080284018fd18cae32bb4000121959fa21959c00008800c13c04f0081082c00609e0278040841057915e4a5b1100210c16dfa17e8008900600040018be4c80003c0020018006022402258350dafcd81022102c1a86d7e6808810800063250c92044084064a001064902084200008c42324823000f000e866a184081108000800100100608030b18a190b3c002c02200200074309100210000c64a19240811080b28002170c200884148f5238b1700184260010004a46860011300080020008380005800c00300101c0004800200080020018424fc93f22fc9811201351f0b0651c803100700020008002304004f73951ea8540218026305800e00280a020d001452418e800608a000e00501de03100500050e2838a218001e5878004001090011151a8b0651b003100700080020012304004c0090010004418001e59c167059c00a200da1228477e08062006063c31a04ba824003c31e18d025d40a001e005001400500a200d096020f083d060006000a00284b003100302580d580de41800194234bfefbf80c400c18bc62e7df806800780080026e581840020af43249236006401e0020008315001220d513d44f2c60c80008800a002800a10a0050af22cc0af20980020579000400084401102bc8af200102600080c3458b962e003084cb0a2c84b0a20a001e30c16d65b5800c2120018006001026000800020008002003084c00900240090180218fb73eda09300c400ca0ae82ec08c06200997ce62795f0030043000900280090144016004800e004806200b08105f67da00680078006001b9ce904003c00a001df6301a001f410d041b8d001211200140050014a0008a001e3030c0a104802800f18186052024014a06a81a5b59408012001f017001c0500868c043013dc000484380020008002600022459c24b0919009200d06b05f67d5406010a000a002800a3000450005001c5f22500024002800e2f90a8001300200080ad8c02004001e0078998601002df4c7d300015010022003000c007b4000100018006003dc0000803c00f06014c00802c00600181e060800100f003c18043010008001800607818200058002002800a4048050003000c003085002057d95f657804280102c40b102c3c1140088002000e000180802800517a80056004016003000a00281120140008002edd1408004001e001000a4048052ffda01a6b102240242f48bd09f6001220e0014002000870000a27d49f4a7d2380004caf617745dd1c0002600100040010e000132c5c01800607000098ba8003800e380003c104041038403200242ea00080020e0000e07284f8001580008927bc9ef27ba18004485cc172df240c200100038009db4018800b0010007ed9c0d0005800458b99de012084caf6000400120104253f5a1005f684420124f053c44f0c049007cfd4f8f161e23000467e97c78b0f12800233f40b8c00c08420110e24002001c421008f6c17f35fca804804c0847c59f1540300100423e28f89a00a00b0410002001c42800887042ddbe200620050b0f00080021084022587800400108500119f813be4d58228009000c0b482d226000201d7075c07a03040182d78b5cf850180210165859600180c10090008003855e06008413a72c84b21012401e002800a002809200f7c100cd03341090073e08066819a084803ccef48d8b59061001698e246c8f083080082bc8af22bc8209008161400200080488039f007c0059f06040262bb0b362cf081200e15d859b16704090070b2e9cc4f9e220044caf600040012020224007801e0078c1000848a531c477006008980080036dde0c400380040011efb062001c9b43de73e00090113000400200040980075f8d3d94f66024804c4f413d36e71c0001e00180040078c200144d2d34b4c74604009bdd0f743dd0310004c00500140050124028002800a0029808014151400600142400880008003000c090803c008002000801102160030008002830200b003c00f003c0440840008003000c094003c00f15bc00264000240040adc00132000129e5caf69e649080094f2db6a0ab4011044c00103f838900882293c96d8c2ad00441139e076cf1564022089033a2ab000200c80444bb7b4c2ed00806280ce8aaa00100320110015ed27b44098008cf19b664f160100c4800a145c00401500073c0ed8c2a3804411300080020024c1000680100018006008883cb6b0024b6b009402429c000617c00302104b440012e300a0086000c59b169a02c003400e002800a016001a007000a002814010c0018b2031700a0086000600117ce3020030005001400518200293b295ec5f6912001200240090024340005801c0018a42032003cb212d3cc9304c001e590800c003024200f4a4d293000462000600140611d46208804400500140050e00028003169e946813000d7a443d7ed1401c0018a12278bd200c0084c009002400930004280028006001800c2140014006001800610a000a000800200308500090026f91030021a0048012004818800b002800abe3c0c008600140050014062002c00f002400901c00160078012004816000b14004d7003c0c200a09fa27e001e060085000500080020018428005189e00500c010c0014009002800610a00020008014c000444001000400960002220008002000b000112313cc503140110086800c26d8010050802cc4f3140c50104021a27889e3b3f001210d13ba73579fc02a004001e007801e046004800f003c00f023002739909d657b14800120028c4f00280a00861d6458b962e003084de7c139c2b0400422026b00140050410114001c00712ac00218a00100045eec0188038009002400900a0218003800e003807000e2c4000100048050088012005160c01c0038009002800700c4016000989e627803010d0004b212c840821081660003000c081083800200082af500401458bce2e5ac900a00b0004b302cc004210800025851614021083c00500880f1402802400185477b19014012001410703c500a009000e0035ecc203004c00a002400700c401c003000f7b2080c01300240040019280007000600180060180444b362da0003004421a587a3a68e901600110004b36472c01108697ce57b094e004844c001000c003004421a59c16d65b58500212001c00200082801090006003800c2a0003c00100084a4004421a002238c250050201300180070028140106000e00380140a0083118a000c4a00a0402624a892806d8062010bd4c49800182100878788001000c0288042f511258006088021e24b800400300c2010000800a0024230007cdeb37a0002108043caf046dd1b601c00200030012005206001000080090029030009000a00287ae5200034005001448c2900019377189e00500441119bb4c4f0028023008187e000cdd601a0040024019000418080266ed1a980010160013003800700380b000a5e8423e88f6604004400e003800702c00277a008f823d9810011003800700380b0009801c007000e058005242c0004af010500213728002578084801000066e3002409008880021360012108043c00109b0009088021e002800a0028a040132d78b5d2c60c0200895e8008a2c401c003c0050010006240401e002800600312020110008b17000800c089801423195f6006044cb38001c007010841a005000e00080c200b002800a00280421068014003800c030802cb0a000445d0a4001c002000e003844200f2c84b232c8464000780080020008320003c0040010004601001c002861c16980b0014002000b0020007007801000580100038040004001c0040a0021db1c3c36f0d805801300100070010480087000a002861e006044c30f001400500b0026f163c568920018113113ef1f0004280109000a007001c406003e6b211391220680027358889889083400130004001001400c08700080020002c400038446003800e043001c004801600480221090020008003000a1056c6af0dbc36016004c001003800e203001e004001621d801a00901ac06bbc4c0e0009087021c3c44070004c004002000b02300137875e2016b80181140030008002000818505af786de18016005000c002c00b00106160058016005812400a003000c10d8c000855e157777602006043c00c002c00b0068014677992688e001a00c33be6a79a900450061927353cd4c0248030009002000b00700125c617185c6001c00c0010312021c10c00487b20048012008842400900240090038018887a21288710180122dd4008002000a1055dfc13004c08600032efdbbf00020030212005852400730080120020425003980800900100040010005082aef90235e16400421377c0848212058000c020c0c60e1000e00196146ec9bb204600380070010b5903100160010004f0998020140014005002c10c00a4d2a7b59ed804a00380070010be0032001457b16e25d89018012002c00b002c00a105000a002800a08600500080020008002061420f8128000a024013bbaeeea001c00e00180020008016c000424001000400860002120008002000a402013106841aebcc0e000615ec000800240600482e80b90d390034012677992620a001a0099a3e68ebb8c00c088993c57a15e8206003c00b002c004003021259195e857a081800f2bd800100049200090250e9fba7e04880241287819e0602440125fc20ba5c6001c00c439d0e72c6000c108a1ce87380fc00608440070010003030042333f4cffb0d0c40013300667c30041840076c3133d4cf20460039e0099e10d32800220004ccea1f80120109433d0ce2dac021089054a00607f242800282a500243f721080141fb07ea000ac000100b280010b29c000083bee03407e8c00084800c0f6400902402120048012002982000a003000200300111090018007001c380004c002003000c40900240048012004a90000900180060018201088000a002800a19000500020004b8c320001200100025c9190000c00303d90024050084800a00280021800848006001800c0e00029331ccc5b069c000100018006002438000a07ac1eadd7c00904283d40f4dddc0c400125fd80025fd802a0094014b92327881010497ce5c61c34401083000100040010068026eeabba8eeb00a401342b4b212c84052007800a002800a029003ddd30b102c4044801cee98588162022400f3868bfb2e301a0006193c5fd97240d00024af22bc8af208480205850008002011400ebabddce773500c007803400d3b9e006805001a002c3b700980181af001019c005400cbaaddcb772900c007070e1c3bb980068050387002c3b1009801807780101d8005400cd7e0b592d641c0005001600580160830039dc70eac3aa023001c0038010005811800e0e4c3a80ae010c0060006001a12002c003dbe1002c0084030022ee087421d0201801100142b00e4100c007dd3a003073e802042ee9d001839e4020214003000600320a000f000c003422c054007bb745f696d600e004b5ed0e64398023001daf607301cb811800e76d4004001008c007000a1ca063e206004c3930e49db40034026ed98008002011800e76c0b6b2fa801c0094c7a6e295ec5100049dae76b6e91003402667799265a9001c00f001c004eb400e00060008003f59e0620030b170008e1a00a022657b0002000904011298c1005419c2180095d1574480020680024007001c0070508018003800e003830400c003000c0030c2000a06ea1ba00ba007003c0800c0c004011801e1bb0608002009400f988e622000420410815e85dca0a4026003c0040010004013001e0008002000a8800130004b062f9c11200700040010004c200048b752dd4b75202801400397c05ba901020a001cb592dd4804105800e003800e300804c0520d700071804027aeda02e80b803800e001400500142a000a15e459e15e41060040af20008001081042057915e400384180100d48b172c5c02108997da5f6966040a00383502dacb6b0084224003000c003841801000040010004021089800a002800a0108450b0f003000c160002261717245c90080309b9add827605180009801800600180200c243420030010204021400600180060c200092e34b172c5c048109961e0010004210044400100042770700028001800600188480112dac0030004024089000a0008002045000c007001c007026001c0008002001013000e020017e020000e00196ea5ba96ea604002807d0cd807d00380072fa96ea004001221297d00082dd400b007cbe05d8800200e0049d6e75b406f00340220040010004030800b0010004002012800780080020016092003c00b002c00b06004140058016005811020a0020008002c0841059f927e41f8e0a08044002000800220c00240058008005830800b978cc93000402c007eb6f2f0cbc0086003cfa53e90fa300b002400580177260304003002c00b002d00a00500100045c940c1000c00b002000b40180172efcbbdada9402012001400501ec19000185d0187862480280442e40c38087402402258c4bab2ea88060130bf82ea00141820018016001001601600482fe0ba8002060800600180060028c0800b956cb180004019009060c002060a090043c009002407b0608007ad49f0e7c3021800f0010008002c10c0078008002000800e000c0010004302003800618082d400083200030bf82ea00041900018002000801640a0048001000400b20600240008010005901801296dcb210004124007cb6c5908002094003c00196d000b081042400080f60058808211000407b002c408108800a002800a0c0804c00b000407a6010024003001600281082140b1c003000dc000080010005800600680400020005d3c3004028005ba44178810820b0021d1f0bc0088105000c004000a0440850008000407a6020024037ba72e9c00380032dacb6b2dac00c109000200085aec0080440012bd8b6b0884024002800b70d8c0010a0014005b87c6000858016005801631000502c70ba02d718400292d1cb45acb8c1000a0b942e40b5c61000a001000400103100051d3474d1d3418400260a185c258b8c800132c840060018103007cb3816d1642085003cb210018006041801e590800c003021400f0018008002c10c0078008002001c081803cb5e2d74b183004022003000c00584880107481d2101e800c10a000c00300101240040af40044eff003801e15a0010000a0180130018004b814180085057c002857a102082c2bb000400b40300260030009704030010b0284001002d20010995ec004000241200482b400040084820026051000200424002133b64ed82dac0430090006005855808804280c400080015200026002000c0c18a400030010003002428800180080020212150000c0076f49bd11a00018003ba06e810d0000c7405d0073fc380007000e0020008340000c0010004001400842600100040010104212000800200080421090004001000410108480020008002040842407b000200281060110008002000900210904d2591961e00308480242cc0af000284245879d4658781060112bc0e9f2bc00430084ac85b59646111003e5562dacb30048801c134804857b000c21300902692bd800a109800a001000a20180525622d4a56100a80272a816172af804c0139574b10957002a009caaa57dcab2013004c288009400642800232a9caa5ab505400100a180070a1402600a0508141800a150003805409fc0050a8002013e800a0038058014092827b039c430002000813d000c0250045ce27385ce4000c428005001400481c000c3a10af02c6060400804e874216301840048e840008b0f181002074200041398c080100004001b75d810002000600300063020040b200008006148001800180060031048010000c003000c824008000c003000c0108430b6b2dacb6b02084246ec9bb32a31a0000f2bd8dd9376494000904a613280080108430005000800e482001a13304ca002004210c00080070018340001800c002000e0e000302620840005020842800284b212e0112014001c004ea10148006800fd4204ae0508030007001c0fd05400060025b8812900a200d001c007001cc0400a04a0128049a3100030004001024b500401c0054a5811980c020c001c00400280e0001846011904620640044009085c00a0280418004842e00500c020cb6ddcc073008c0008ca6329815ec004884c23808dc00100244260054a58119814020c94a652b94a00c8009046011904620640048b10949a525031002259c169e725018020d000c003000c401088800a00480128c0004c2260898225190002800280140052300013b6bedaeb6b50300098008003396a0c10051cb4083c20f58000181108014005230000c087021c086c64000a15f057c15f03000430001000c0035800026590800c003024800f2bd800100048480091642003000c08a003c00600180064900020003000c004860401400140050014c0200a15e85b59c380218048b6b2dace18010c0256d0040610110600100004001000540200980020008002021804c20400280032880018590800c003025000f001000a0010128007801400500140c00434b0f2c3ce03010c022588393128680520132c4250a94240290099bf66fd96306040044007001c007020421c5884a072810032013000c00600043001099bd65b59bd40118048af62bd8de90184024002800a000880c013001800600182021081bd05b59bcc0218048005001400530800180ee03b65b590a000d00140050014c4000615e400180061010840dd993e0d7b214001a003800e0038c0200e000400100046010098006001167030004340030008001180401ae3dc9efa950c08013000c00200046000868014005001438000500030008001180021c003800e0038c0010e071400707100160091b6c6db16d650800480060018006058001e0010004001300401236b0dac2c60c1000880080020008081083cb4f00064ef018801e0008002000a002113002800a000462000600060018006a000845c657191c63300042800080020008c002133534b232c8c102108832e0cb83301800848af60004001200842457900025b58a100110004b0f2e18304009000602d80840620050af00004b180c200245850008002010210e001c007001c10108716a40008002401083c003000c0031030022590800c003020420f92fc179d44800a08980020be818400504524bb05e7504002822725482f1a868014112000416005cc01410882b80a9b8a2005805000205801720050422000800a00103800110015c50713c084108c96b25a6a1400580480080010089019001325482c3a8200141130008002002cc040058006006800600a803c003000c0030d0001e00596d65b58070012000c002324c620005000a002800a30008524982bd8c9b2110024005801600587000040034139000c054007824409300060028840c8b0004be0022801400316e259e008820b00300080020044105801a002800a04500280062ec4b6f022801459b166c59b062000d042c10a70640e0006021a08615f0190004c00a002800a62000180050014005288000c0018003000432000900120048012182005000a002800a21800180050014005094000c03624702e18221008000a002800a304004c00500140050700026590164062b83020120014005001464000981ba06e162e230004cb8c3140c4f084801a002800400100421140020b750020048105000a00580100108450001000400860004220008002005b0002110004001000580010948ac06015ec4a000480082dd4008022041461d962e58b80421136fe00bd02ed002108961e00100042400844b752d64b5908104160018146004811400c2dd4b592d64404105813200400100880850096025b4ae004841722497f0df40032009001c093001c00118a0012004da54007003800b002c00b0060414003800e003803800e2c400010004822008960c005801000e003800b002000700380185ba80025ba802820b0020008002018010580025851614020843c0012cc0b300104220598000c003020210e000800201c9402006962f21a171841100300012c84b210204220579000600184021102bd8001000480108915e400096d629000440012c3cb860c4002400180b602101a00142bc00012c60320009162a00180061010838007001c007040841c5a90002000900210f000c003000c4180089642003000c080843c0050010006240041e002800600312002112c5c002000801a0099670003800e020843400a001c00101804160050014005008210d0028007001806010580080020008b00003cb0a0004024141001c5918006001840c00f0010007001c206007800c003000ca080038007001c007023001c5850008002011800e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (69*i)) &&& 590295810358705651711

private def growthGroup6Data : ℕ := 0x11ff114c574a012004d1eb4796eb100018981afa3cf45c804804e3f96eadbaa4024020002801000421800088fd8b521b5900110747e23910dac840803a3f11c886d6410401f1f516a436b201020e0ee8ad62b550090048b7a00380088600034134001c004430001ba32148a52220120040014abe003d0021077446dceb73a4048027d3f0004001402401be9f98f663da012009e8817e05f808090023d065a6969a80480263d23174c5d40240091e889e827a2180009001400f0021009006fa6a2dd14488600027a1a2bd9b982020213a2b47931e6a050012d1400012a39008084c7960041924880803bd8cd11fa16402400800280100042180009d119b956e55c000026882dc7b71c404801343a2a9ecd5410801fa20154f66c208400fe842cd72bbcc01002000b66a0004805003f43a2a9ecd5420801dd06d9ac8ee18100040014002b351003007e8736690004a01003743813d192f6008021d049bc06f0101200f0014d5431fd02200915388fe370042100423a116505cf4024009d02961658590120047bac00100050090077b03d01f40481100400812a556014024026040952891b2012013d07341bd069009004e83319e472880480434028cf23944024021a00c67919e2180010d00e3948e510c000868251c8471c8a0003e0c02fb4cef430001019d800e002218000b0014b3c2fdd00a007000a59e17ee805003f3fd6dd2380400c0099f6d97765da012009cfd87221c890c000946eecb632d846000487dc003c0084024021cf8b6d765910802108dd44f48dd104010873dedb5d962440084237313d237242004219ed96625be9180012001400c2fb5028008000a00626ac81080433d9e7a2367400c0259ec73d1655202201200163666da50090097a6a2c40bb486000263651db8594430001222c321c64d9180009299db656d9080900836c0dafb6bc260002400500080024300021cf0b5a26538802210b4713c5329880110846bada936a2404802635a4770b0222040171ad23b857a108200b8d64aef2c0888800446b257795e84240023d27cf133c34024027e92590dcec121000dfce5b46e75c508006e780da3b512460002ce2e6d15b441300017ce7f39dce69012009cef40340159600006e76bce8f3a680480240052cf0a4c4020410083801e007ac0000d00152512929001105c698d9f36804048027d1e290ca42580001b1a5a4a29289c0000d8d28b3c2cf0e00006c692000b67884100123442f8db38240041719f96d0d9698020098cf8b0f33cc901007467a587b0404840039b2a44a937110240139d658c162fa04400cce9ec60b17d0220067387487521a411003233813d04f4408801d19a23f88ee108400b28e0b026c70801104c6648fe23b8441002ca382bd1b1b2004413cdeb634d8c1180012f460a3628d50c0009000259b1776411002e10cb18ac61208801919658b762d20440128c98b4f3279022005e72962ed8bc811004b3938c8db00424001d9c8463718ba18000b833d3b74edc82200435e899faf2221100200012cd8bbb2088011cd8ae30d74098000b8c58af52c8c81800767043eb462880c003b9ae5c6115a130001718915ea591903000e85d51d56b7c82200409585c3170c804804bd01f3fbf23402401b9ba7e47cd4a03000d18e8cef2fb50c000402bc03af9fc9010037370f3fb9a6404401a18799de5f6a180008f3ef9a4e68d009006800a4040bd2860004000528105e84300020501588f622a18000d001468048d9009007000a91b0608804803bcfb2e18b8640240240cd966c59b11800106b69ad7536c2c000835ac65bb5a6160004230a4d58bed2024023184a6386779012011f3a399827b1002106800ac510304a00083fce719bf996400841800298ba025a80400fcd42c3827ad018007e69f17e93d6814003c00562889e1480041c002b14410ea20020e00158a227818001070798c87321c804803c294001800254000121288006000b400009cd2ec37cd29028004e69361b669081080249dfb0d6c3420c0023e6ffe3df8ea060011cd0d3ba2c54a0010913b5618d86081800439866b00b2321100219a093ae001a0880108bc5abe6af4830007000a0008002908002400500040014880009cc0b5725921100111f3749d32c85080088e681617d85c40c003f33bb0a2c2720a001fe6e45cd176a00420df36e2ec8bad002106667ad5db574818003a2e52c84af434000130edb5586c0160000401b5aabb08c806009354e97c1aa61180039cb1e5db97520c001d99ab544d509022004ccd1aa06a7c821004e658d4ab52658000322dc6a55a97308001916db526d4b184000cccaac13b0488c000666604e381fca010037cd48b462d0408801d98f72dbe69200600f01200020005c0000482bcd3c72d681080383db000800170000080af34dbcb2200600fe59abfcafec803007662d5fdb4de448003b313cc32bfd414001f9869361986200600f0579a6de59100300710880010002e0000122b4afdabf52088019086521d486904400ce582bf4af344220064566d35b4d6411003c06aa43246a4088019e660002000a0440120005a676998822007c562d3172b642400222b02d35a6120c00091578d415f72204004f32e90c91a9022006455635057da890001006a26909a3408800915534c1caa90900088aa5a5f31348120027e2d5f3f2a651000262a46960b15208041914f80ce000a04401185d49982661022008c2ea4cb932c8110044005019c001408802200280060012c00009e51ebe0af84822008e5ff5f0190860400462903210c84208802397d0002154a4100128a4c98a263d022008e5f80008552904004b2fb00040014088025147b49a65d940400dcbdda4c32eca02006f2868499a4226000246742c54b0a230001997ad7a7ca0900410d2619a46af48830004e5e95e870dc4100424005260062c4088027145000857a3100011e4f0af8690880208979804c10002801044b93a68fda3c208401fe5fd796339204200f0014b022c1900408865e15e4c5128040837cbd25ecb064050021978578d143a01020900140060009500004800a0018002d0000272e909d42754088019974003e00fa04400c0016b5dad79022007b460d17345a2110039a2c68a9a29108801d13b193c5a9190000c89d8b4f2d48c8000665c600203dcd00004b2e42dacaf4520001d97180080f6b400010cb848ba11a1200104e5be5c6b44850800132de2e18b21460001dc92b4345781050009cb6c0020ca9082006e5ba5b595e8a40003b2dc00101ed6800021966b436d0d1a0000dcb4032a0ca9500006c4bc57a1776441003a25b2c08bbb210801fe56b41f5ccb0400100ebcb233279082007028258aa00a821003e252ae36b864480025e5534135c830400108918af42c84980002448a57a16465400011c2b67b99ed2c0000829b15eccf61028012caecb8c327904200265703ba8e70890004a23931fd9d1248002595bb39ece7112000488d8b5267348820067949951e546811004400500284bc50080231151636585988000488a4e732ca0c80006000a0061008a10004790a30b59bf102041311415e07cd1010209e4211662d4c680006444e57a1646408083f29e2e188f5402801a0028e44395204401088607222c612010084430395163090080408c82c60b18408802110ba452914b8000101d9c5cb2d350030020ece2e616d08018013294ad9ab654c00013e448b962e62600009ca3ab66ad95300006e51a0010002e0000200051c8872a40880231090e4463fa400110884872a3551200088125e2e5989a810801092f1730c2e4084009e448b962e6260000dca300020005c00004650864910b8844001220d580492c4200425e4271e3c782140008882dd0e32490180024414cddb3769800024081ad76b5e4088020040d6bb5af204401187ec1a700f130000442ea0fd008a980002006a247c91e408802008e15ea64f1804008877d31c66d0802106c3be98e3364410082411c2bd4b4f3080011e3b92355ae3100004f1d8915ad4988000264d063d995c980004fc7587de1f64088026002969a007a05000f001400f313500a00780905a7969e98000261e92e359a84300011c6ea8c4a31100c012f17c00f003d0060096492a3128c4403004800500180034c0001f0edf1b2ccf91200048770bbb2eecb0000471ae57d95e851000421da000400448800210eb1620cce14001108764bbb667881800782385a7969e610002724500080024240008ccd3332ccc0e0000f873caf4e34088200404285be95ea402084b8ce2eef8cd2208011920027c09f260000d0a98c9b326cb00006fde4cca7192441002324100081ed42004119200004153210400822eccf42d48810107f18e5a918ac448001323e20dc8374c0001bc6298d863609200040a98b212c8cb00006c398cc93322420802ce2e5a513711104017e2c89becc6201200ee302b2caca8a0010978b046fc38e900084a1c62c2d5b0202401d0e0a00a61716000098700b362d34840084c37e802b30251000261bd401597d280801b0de32f4cbc904400e86e8af465cca01005fddecb6d63240500100052ce10054088011f77562ccb41050004c8c61b686dd022008815c8fe16a442800261b02c3cca1240801d0d7961eb3a124000ec8bc8cf189d022007800b586119c80404208caac23eeb4400227e28c351916200031300148cd4945120007800a464989a881003722a2bed82820880210d2d60e3a5a00410dc8a515b2df4820104e44cca5d5f84110043222481a19f448001f0ce9a345a91300008e290c856510420104c338590a638504004a19a47f115b22400080a0964264f21040040258b524c70882002713ec9cb270281003619664ed93a240041e0a099250caa120004c87193364c884010971365a9b254248001218f4c7192b2480013c4c9d87c4c09040080a44b102df4804108b2409a1323e2810037c49645d915208401f0c4321ec86900220be252ad764208440097890000b21282200480054960bf74088024c81a2d6616884400b0005141592c8220093d74585b1fe421002c0812c2c0014108016c7e96c0bfa884400ee2318f863dc42200642ee5dd9776411003b88a63d18f3208801d90403fc1a2204400e0004c562e348220058b025b02fea411003a1723158001400c0160028002000a04400bc81d8ee63bc890008f1028feb1d4228004606e4d658ec2020411086557955d904400cc8011fc47f0850008f0fec7431ce211003216e36b4dad20880220028012005206000fc7ec0020005c00007e3ecc67b19c401084787a3868c5c21004197310008001a08020ce1e0b202c40850008f8700010002828004787630fcc5c21004198f8800c001a08020c63158c36308380006786cc5fb1804c00044005001c0074600019c3897d272888600097e9cb2331708a000742c2585316a418002615eaa4587f20c0012432d540c59104020ce1b0e512fa443000242b059198b8448003b86a62b98ab0808418c579b00579884010f62a18a662a8430007800a58c163080108408602becaf22810021c32b13ec4f040420d62858a02bcc410087f0c6afc2bf0418003fc33811204440c001f0a9d522c3f906000985461502e31030004c29657db10641800271eaaa4587f20c001242d99c467110440088514b1061f4a02004428858830f851000231e4c78f1e2408801109b550ac399840011e16186b61a0602006c26668d1642481003e1302c411f82088023097d505540930000884b585f2bd8802089639a64f189a4c00047852618957010802238e330be7ba1040111e140b162c584220020c8e59196464110022126a9caa712088011092961ec2e1240004e130afb2bec822002000a001000481100221242c3d85a2408009c24b0a6c288c04004848cafb6150902007708e58516a4540003411d07b01ef540001d8e215e857a160000805040020005c000047084c191a34211004082b60d183320a00118e1306257a1044010e101829a94c902002423259854a888100371bfe0f91e1400841a0998004000b800008c6ff83c478502010489b20010002e00002000501d4c50488001308aa3b8914909001284518126044882006c222c0826ea420802f836a91ea46108801c29b15ec57b1044012017cde13158c20004c22151e2fd8602004610d2c2d7e02108011087f062bf4120200b20717ea5fa4822007c21a585afc043000200012e34b8d208801e09c162abe71800209e0b11dc48a480a004420e00080068050023c1f5efd7c02088022002960458138000085ec97b15ec0222004075e407901c811002d7ae44f10e6108801016ff04abd690c000b6ee0b372cd8c2000485bfc11af56421002dbb85eb0bbb300801b8d9af52bd5104401283f8c592c3cc8000880028ee1642400883b81b5e18afe100442107e2f2a630940011083ecb154770841005c1f107cc1ea90080420f72c08c842004422040800e003a11000900051dc2bd0801107702ebc32f0a30400220f52c297872104016deda3f88fe108200983c13564770821005e35d4f253c6804802b1aaa7929e34024015c08d3714cd101200a83a86d61b590090073e934f353ca404802a0e3a77e9de4024024fca19de98e201200dc6669e1a789009009633106dae66842003b195834e0d0430001ab95ac94b948812009833d066419880900480025b8a3f840480278065c6171e130001b067164657a904800ec61e0cc1f590240077006b8c19ea26000360cb2c8caf5209001d03b2e28b89901200912b0b862e1902200900d403af802900802f177f0077fe4018016079969e59c2180009f003c01fb09022005e2ebbfdfd84812002c5772d3cb384300013dfe6febbfca04400b00147c01ec50c00080f794e55390860002c00531741b3408801c002802062ea04400e00147be1ef50c000801ec5b896e24600043bfb2e18b864088024b872e16b8505800105c257064b6c2c0008417e802967041100460be3278b4f208802305953754dc901200a7d269b8a6688090056fd74ce5336204802a0b1553554d202401fdfc0002000a012012dfa16f75bd84090074160b7d2df24480045f39a56e95a40240142180004000b80000882acbea324c8c0004e2ba58115e846000277dda6969a6202402305199086421012011c55e9a53210c20008c14c3cb8f36804804715a00042a948800258ac8002154a440012c56000100050090096fb68181a0626000206fc2c54b0a2300015becd3394cd881200ec5596d45b508090084136b642d98460002c005001c0044300017bea2d80b61084400fc5507831e0d02200962a25a11684411003c77c2bd0001508001dbe8d2f6b5a10a0012efa800154f9050009000a92c246480480496af2bc56ad102401a000ad54b5490120125aa10335a504090076f96b51d2dc42080281412c181ea410401b03ead434b6208200a81e4b0b2c2c82400740f65859616412003b7c65a65698102401503c23f88fe101200edf116953a5c8090076270070851480480380012bbd1dc202401a0caa066b4a101200edf016935a48809007626f40d4d6e80480381414cecc5640042160028002000a01200dc4d968e5a3c884008ef745de2d12222004606e350568c208021389797765dd9088011dee16875a1840900540d86d69b5a404804712dded8b92400421600280080032300008c4b37b42e4900808401380010002e0000260612e34c2e218002502facaa595948001081756465914820084c0b45a12c60441002311f2c2f7ae210801b02cac5a577900810bc4796045888a02006e236b0f2c3a51000243af2dac002504002188b2c08b01940400d81215fe2c3cc40008ef4f494d2544048027bdf80fe040402401b888d24b494220020fc442927a499100107c068af852486040023108c41e91f400821bdef406186ea09000880b15eba474c01005abcca50a942204803779d5788b102080222386a452914901200def7602900050200888e148fe23f84048034254575d5d62018017bccaba6ae9084400b0850af62bd882200901b0ae52ba2412002c4b62bd8af62088025dec0002000a044012c3d690ea43482200677aaded98a0802082fbd21bde9004204021de88deb47fa20200fef4201bbe75220004c028ad9ab64811002f0ea1b8c006440401f007ab2b477110400d8034b1456348900087799872e1cc811003200555d557a32000202f54019005a30001200170e03141060004800a6280466810042600555d5573340001fbc2aadcab808a0011c37556d3dd085000882585a918b6414003d55c2c58b2f190002186c519b86ba20010ec35a8cbc351100087000a5c66efe808083411d1b246c9402401cffe9642590a01200c7facbf82fe1180004000a5c319248c00033bb61ab46ac402401f8573fde000a22000feeac69c1a711800058d3a7199c9643000230a100100064600027bb816c0a968804208ddb8b5c548c4021046ee65eeaa542c0002dfe830fd52b206001e002841a308a0c00087f915247399180005bfcc57a16044c0002dfe52d495272600016ff115e859b130000b09954fd53f9009006604f84de13480480370954c71251260001784a612609da00420b7f4caf42bd0809006e12545998ac4050033ba6165c683402401bdd2bfa0fe7a01200d025c0020005c00004612262b515a4018033ea65411502102401a066a9faa7f201200cee89fca7f250600083f865a696708a0002f08a31654f02018024fe0d13f44f20c000f53894e15378580004773e5ab16a67000043b9e2d08b16380001fdce16d658c2c0001319c0da92cd8c04004610744bd12c8300043082a256894418001e002970c649230000d0014b86324918000777303310c248200835fbb00080017000019ba895ea57a90c0012ee5800400110600091908a6a9a4c230004000508346114180020fda15f0627904010c7eccaf82f9c8400863f64588161e602004707553314cb310001b837bf5efd720c0012c1b94c95320c200073f5857c189e410043306ca20287f218001f8321640590201201052ad23c52a860800460ab43529404600031f965274b21220401982950c6a4e118000c526523c5260601005e09f42f9678440803373e5230b71302001f8258010001281000fdcf14875224811007e0940a683fc808803f0495215484202401afc850b0a3f1820011001400300096000058c7296d1ca2430002df8a50b8af8214001781300060012c0000b7e28e282be0830005bf12000a8e28480045f872d48b52218001efc328dea37104010e7e194675198840086800a1068c22830002f72e2bd94622240025dc58002007a120012c0d0bd12f448600090c440020008980002062200100044044017818289c57a100a0107dd944a2c808480066e4e8032868214003f02e2c08b3820a001ff4ca00c5e7098000dc0acb5236488a00076e465f496482a00035d872becb0a2180021b909ca272888c000b7da943150c4860007bee27199c96430002fb85dc78af820c001ce2f95f0957101010cc09282da0b0860007806e1270c2c830002df5a502940920240220a0beb340e20120127d594012c3cc00088ee289faa7ea2048035f499eba7142024015803ce2d38aa01200a7d193f74fd880900576f257e15f840480345364fc93f1202402428696b25b5a01200a03a53f24fc480900902005b5a3c2804802830f0005f405020011800800c001a60000abffcb6bdc31401005075e0010004c04002050d00080017000014f9f15e65791600012dc227fb4f88c00085dfec2eb8514a00042df264f48af62010424f90168457b104010ced81f117c75009009ee069dda772300802df0f4018b0a220401db80a76c9da918000bbf7c1c60e610c00065fba928a4a286000336fe4eb53ac23000177ed838c1cc218000cdbf0ea03a804090075fa857815e04048039f0413ac57d402401fdae000c0032012012dbe0bdd2f74409007dfa857815e0404803fb5b428d0a123000197e9961c585118000cdbd122947f0e0000476b20018004b0000203462c40b0f3010023dac16e29c6908011100145902c851800075f969c3270c4c000480050010006460001cf7b9cb6585118000838b93744dc4441005bdde8ee26b842004213512d4d350181001fb74a6989a61c0000f7bac4f413d1600007bdd4928a69a404803c00513d04f4580001f7e1cf633d81c0000b0014b172dadc00008edc69a395ec502004bb562d640014810025b70cf5d38a101200aed540040019180008edbf3d5cf54204802800147f11fc202401af7123f899f111000abf01bdb6f6dc000045f80dedb7b6e00002dee147f133a2204014e5ea6708ee101200d00140752d65208004000a5ac88828040821edb4ca532822040162b41d8a57792100087b60c592c3cc0800882002af962e804804450f2be13162060022f6b1c3498a90220117b50b2e4bac82400807a462b258a41004401001300b6b402401e0ba8006001b80000c1550afb34e0806007000a57d9a7480300380050004b86408801c2a59620577900220fdb2130e4c30430005bd9457d9620408083c50f2be2782206001a080098058ba01200f143caf84bac818007bd8c62e258a408803d3034c052fe101021ce4e95e85a9104010edb012f64c18410105bd8a8d816a4412003b6be4be92f810404162a216a497d910400edaf12f6316c4101058a8458825ee5010039ec32cd92f22040416f61166c8ad102020b0994004150101100885da0018a7e808803f6b22c592f0108021c977a5c4977084010edad0d934bb04200873d7657b25da401804850f2be12eb2060020f5c961e97310300107ae8af84ba881800825c69714ee4210043b6ae4b652db0c8001696e23f0728884010ebea0af83158818006ed565cc17302100432fa72cd8b362080218f5b15f09669028003daa0af82be08200865f4c00080028100431c212be0c5c208021814c98a0964204200b001451100bda000066d466931a4c20c0036fa42c80b20206001bb5097305cc084010c7ab8b362cd88200863d5057915e0428002deac9da92bf302002229498c25879c0000c7aa0b152c08910005818495c256e40a000c00500240097000017b4ccec33b0109000cbe7c2db9d89080086ed2e5b89678490000c3600b70006420021bf384ebb3ae052000b0460afb2bd48280093d4a9509c34448002929e4a7529a0860007da4252e94b9c0000c1474b682cd8e00006768f3ab4eacb00003368e3158c5638000180028a32590a30000dda30c5c2c80e000063d360018004b00003368a3158b20206001bda30002590203000dbe6851500f5c00006251c945a51210c000ef98743674b424001bb4295f0719104010ced0c0012d3d02008600be68d16a44c0003126d2e60e3510600060028012004a18000b0014b102bd98000883d08931a4c44010847e662be0af820240220029678928a01200dbdf12522c508010885ef892816e24008440458d9a36682200211d9ace5d3972c00010134d1dc477082400409a48ee23b840a0021e71477122d2050010f3823b891610480081340c612c3ce000046ce66931730218003de6f3784e792008425b3895f657d900a012eccc00100050050096cde5f396704180047b2f001c00740c0023d9718ac57c106000b79a400900290300083cce59b966c6100031e662c80b202080219b34a3f05b4884010c7994c563158810086bcc857c189e4100432f6f2ec51e72030011d200004001201200a057a7169c550090056cc68ed1d402808039e604764af0240401cf2fa3b0591940010fbdaa7102dad0410085ed138796d688080384ac796c20d40280257b0a3328cc9010112d9711cd2bd8a8000976500008002940004b65a47291c81500018f2c998e591940010fbd38b562d58805009000a2448910805004400507304864018020f2695f0627904010c11dcd3834e0830008de8a69c233a6040046f3f3768dd948200257a223346eca41001211d66e99ba1030001b88623788e08180042f3e464d1912a0001b79ea31e8c6950000c792118b2bc0c040086c9736fcdc0418003ef3911bc47040c0022f1f16208bc908401178ecaf4d9208100845e6e74e9d3a4210049e399b48af3280401fb22a2985978c0801078d514b2caca040087626000de62840804b6412d04b3821800248a5162c5978c08010ec4800a001d0600093b3659c96046200035d9b2cdcb36308001db1e95f657d9104012ec4000100050820095e5c58716a4520003de342cc4b15290001ff246c72898101021109f10c52de0c04005bc2a80ba02e806003fb0878900014208025d873c50000a1200127855017405d00c007760800080028600046f1310dc4374300025d7f223488d2018012bc0510d442c8c00065dfc03a80ea86000300053dacf6c403001377c80fd34ba00210910866949a4d00c004ec56881a204260000c41d4410b782030013774031617fa180012d8a102c40b040c007ddcc5dd9776406004762643f90fc103002377297765dd90180117838cb843e4801084ddc25a996a64060044005103cb754030012f0698b25879802011ebc9e0b782900c007bc120040010e000029e08002c00b700001776e98b28771042012438d0e2437c4c0004f5da86d1b5a700003fae92d58b53380001dd7596d658c2c000130ffd0d72ec4c20004ba84f013c028060039de838f10c52010224efb218c862900811277d8e3c431480408907a5336a1924080429ded405d0c82240014ef6218e57c190000900140e177a50100853bd0863218a40204480d699910b82008214eef0018006380000a0014bb12ec5c000083bbbb05a1748008426ec0002400970000141e94cc285c102010a7768b1b2c6c8120055d72859a1644090029dd999783c94108018eebccb81e4a0a0009d810ea03a804120075d6457815e04090039dd303003c6404801fd6d000c0032024012d800bdd2f74412007dd6457815e0409003fad9428d0a12300017758961c585118000bbabe652994500c007dd573284c9e80600380053248b06430001400287645baa01800eeb58b810e95004085800a5f697da860002b5f62ce4b392030025d21800e003a01801232c0af1424440c007dd3a003073e802042c0050e70b75403001eedf1620587984001176f4b782e049080053b7859e210e404042ae9b4215084302001574b4c85321a018012001438c001900c007000a0030716806003ae94420d0823010016ed896f05d89008210ba4a63b98e880c0073b485a115ec4040829da12c80be72140012ed0164070d1120009767cc5c2f9c850004dd161bf06fa860002be2b2f9ce1a2300014ece98b870d1120009ba0cb422d0882200905f68251f1a4060031d914125049203001c0028002000a01800c7640b0b2e348180073b185bc16ea4050029d8b2c18b064030007aeca06a819882800eb9dcb752dc48140077c50819999e224002ae742c2d0312110017aea9a2a5f18a1000a761cafb2fb480c0086ba6816a0583080029d863468b21240021f737171a762902010a75fcd4d34e8980004868c588161e6100047abe000c002580001373280060012c0000ad730c35407c4100853af05dd97764c00046e634068001600801cebb171a80710802094000b533ffc620007bae657d96a44c000240050cd4334404402400286640a8a04200fd710bd92f64580004bad87f695ee404042808100080024600012eb595ec57b1002112d700fda3f5c4081053ad45a916a44208046e53d6fb5bd2030006eb396f07e3100820b759caef3f108081057c3e7da1f6642008475ba3ebcf071210016eb216de6499008210d6e0bdd2df44880053ac45a91646402083c31b35ecd7b403001eeb0970c5c3201010fb9225dd9771a000093abe18b062a806003faac974e5d920300237224b9cea0a080109755cb862e19004087eb5e588161e4120046e4300040024090023f0ecb972e513000037554f983e58c04005baa87ca9f2a4c0000ee402c40f8e3010016ea5164659093000030014f6b3db100c007dc7809d8276806000dd450bd42f6403001f71a1ef47bd1c0000bb8ccf783de0e000053a8868d1642490003f5a296c25b1203002371785ea17b2018012f86e58bd6808280063a7c5c096de580000c005002c00b70000160028010004380000af862589d6708240063a765c096de580000dd373d78f5d209001802f9a345a91300011b871d3474d16000055c3ce9a3a68b00002c0050b98b0f580001570d4b432d01c0000bb871d3474d1600009f53ae9a3a68b00002ee193468b52260001770b9e90588181001174acb103cc8841008ba4657d95e4520004015e2dacb715020015708b7b6e91200820bb83dbdb747d00810502bc5b59762a02002dd1e2dd4bb13020015ac4992a7898808210ea64bb13c488041083a367869926442002f5863c24f070a100167859e147850842010d610f023c04484005dc1c74e9d3a4208049d182bd8ef12004224e8b15e0777248000a7454af43bb524000502bce8a16b2824002ae073b90ee22004222e861a34590922000fd5f0ec73b1848400585525881620400844757a3b0cb53106001ee8498c2587903000fd5e0eb83ad8540001ba1075d188c408803fe093a84ea01500007f0419525a98d00003f81cea13a80540001fc0c65496a6340000c00573e1cf740300256f5b9ece7aa01801373d0e9d2d48822007b9e66f016164110039cf23a70e9b208401f6f696625981280003b7b0e732c8ca80001dbcd2a78008890003800500100034a0001c00295e0578380000ef800afd2bf4881008eace7471d18400884ade03a3c2794004424002ca9ae71a00220d001654c738100110639be61f9d0c50008302723a0ce8120044196ee6ac1aaf9060004b76f560d57c83000238be57c15f04100431cde3158d31208021800095e4579100220c737026bd5714100025ba76ea0006811003dcdb0024b205040008e6d187e73c98200047364c3f39e0c1000200285881ce64120049cca2be253c2210024e649bb269d1280012ea0ce6b31848011086aa729b9cce4300012dc37316538400441ce631cc457a900220eb6e252a94a88c0008db7f2944a508600049cbe2fa4b6821800076da9ca0727918000cd530c5631588c0006db6800080028600035c993908af620802256d7b974e5ca0600137264e3c2bd88100895b525be96424c00036da72df4b2126000187171c56718086000bb690b683171030007db485b418b88180041c9c384ce14202801faa09c1e7090804211b674e0e3830802108b9347039642484003fdf13804bdd1600009a9e97ba5798d0000e7234af22bc8940007f4d4e4580028010845c8837c0b0f30800236c91bce6f710c000cb6501e2079d0600065b1c0030006980003ad8d3784de021800196c6000c001a60000d71f8b392c08c40006b8fa59b966c610003ba6835ecd7b41800196c51bb86ed90c000c0744dda37648600065b116c3ea5e8300032d81001c007580001bd33db0da96a0c000cb6241d0073d600006db086eb9baa700003ad82374cdd1380001b6c1807c01f2c00013d4a0dc0370849000683926e19b86408803b5263700dbe144001a0e41b825a9102200ed490db836dc814008db000e1838480a0044db336c4bdd104401ae381b525a7914000e71bcb362cd8841006b8dc5a09670430003cd88361cd841180006e359604581104200e05041aa3141220002000a005000691000101a22da4b6828800096b99a825859880004d460b982e6042008638bc59b166c41004335162de4b6820802196b600aa001202010d7174b682da082008638b658d962a5200031c573480c5c284001c043162e0bf202021104e8b783460804108b8aa660992640a00440962bbcc7c2028020e299a1068a90500100218b6b022101010782ea0018006e0000281702becb8d208021c00295f6626a04010e00140012e1900808702cc5881932408803f506343cd0d1030008e2415f6588100a00f04e8b7892a8804105810c58b8110808083c13a2de0d08201041ee2218f85b7902800f3408cca3400422007388657a16a4405003b4fe33e8d061014008e2116a4674105000ed3f0cfe33f040500202b25a919fe440043b4fa33e8cb210140080ab962067d940010e70f8b7133d8805002387a5b899ea402801011d055000440500220a982a4001a02800f70c4af22bc0884002386b24f19d660008441483184b0f3800014e18964657a120800404f4ce1337c824004800a0058016e0000134ee311a49422004156aa492ae18208400bd3b0bbb3134904002026e09b000c8400828cb03328cca10c001fa7497b2669880820fd3a0bb13348804107800a5ac826480500434e6333cccc1028020e1799a057b102011204b0af42bd0830007b85c57796a4405003dc2d2de0ccb201042265f997d246081400fd380cad32dc30800219605db1970205003fdd592264880a1000808c15f657a90102127098c94324c884006daa45bc15de402082f4da2dc8b7210280156a896e25b8901400a708cc862de0824004b8425bc16de405002b4d62de0b7820280156a80002000a01400a025cc802d65018002000a04d0130d00002b4d22dccb7310104176a717625d8900820bd340b722dc840a00537985b896e2405002ad4d2d04b412300024e0d95e65791600012b520c5031410c0006382459b166c420043ed472e30b8c4c0001b6a215fa57e918000c7030c612c3ce00006e98e62b18ac4600032d430004001580001b6a10002000a18000cb4f8c59316498000974a807101c2d0000374c23158c5626000196a00002000ac0000d7018b3631388a0006380a59b189c49000300056f75bdd4100418002b7badeea10020c001400b002d0c000637fc57d95f692000480052c40af66000420dfe98846209002111b4d8c3a30fc802108da6c61c9640401084401dd2a34a82200413d24c8a52292a000116fc4c252e34824004e9665e416ea406002400500040014004219ee596f05bc1024010b4bb4b0d2bc812007b7d45fe171a4140025be92e34aef204041600295f05c6a02400bd2b0afb2bec822009748e0008002811004b4aa2fa8bed2030023d21800e003a018011e908aef2de080c00637c65bc16ea4040829be1002c0084030020def97965b8981000a6f78bb12ec480810569465db16762040829bdc2bbcaef201041769095ee59b1060009e900002000901200680d5219c864809003749e2dc8b721020414de616e25b8901020ad270b792c508081055a2c02a8004802082dbca2dbcb782020414de4963658a948000d6f14b692da0a20007378120f95e6500083dbbc2bc0af02a000200028014003a0c000bd250b442cbc61000837765a196565080043a360006d0e4200425a48168259c10c00122d00b162cbc610008746a005000e8300049bb82ce4b02310001addc166e59b184000ed230afb2bec88100974660008002840804ad0a2c38b243100020ddb964257a1a0000e6ed4b0e2c08c40008376657795de6800045bb22c40b0f3040022dd89616585110800e

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (69*i)) &&& 590295810358705651711

private def growthGroup7Data : ℕ := 0x1a42e907edd82820600c4e4069016404838c00918a0b062c1800a576818820b0b582d60014aec03104100050bf80060ddc0158040005001400500142c008a0a360f887741dd211200ed1eb47b035e3fa0024627d16800856d95b4044883800a232000c232002b009f45456d800856d011220e001089f22d4004042441c002800a002800a26004523e32b5e3e98fa4829004800a151843000290640140eae3e8001c0fc062401c00500140050002898001000a039800a000513000247cb1f27451d1381920131608a6b1ad4007026401c33b80080038b9e04c8038819b4051dc2e18421108001a007801e00083a0009b3f1ba20062c9400c4421a2f8edc2639592804882745f16505cf2b25009104fb3e00380091ec2180113f67c00700123d74300227ed047ad1eae8bc8048824006001868518a40c9009800c00300145640180309d17345b01b806e03240211ea47a91e8c7a60648026ceeb3b5b9be8780d4009d9cf57659cc5c30850210001c00404e40010320428003800809a000a064084fd970d78a56f6581e00020010004001400531800100020008001c006602042056094d656003ae0f0002000800200060019808108000a002800a00301a0114b38ba180006ce1062401c55d17da000970c4048843d8ff63b44bd128c090020004001000400110320120004001000400110640271e2c78ba24e8906048010005001400500140c9004c7771dd6888035180820b00121802474ab1428801c007801e2d88edcc06002000800204c7280d805005e8711d8475f1d700b200ff61743d2ab4aac212401fa1c47611d7c75c04c803a3ad8eb23ab8eacc09007800ba1a823ba1a025400e0016085d0cf43202a400839000103d9001e015804c6d62c3db7947f080d008800a0060014007a046012f5dfd7df5c742300246291933dd20ca00088818013d76f5e3d70d08800918a7af41af14adebc8384004003000c003000c33000200040010003800c60408423977ce02d7001d1030023f28f7480080ca22140048e59f38001c2d74428009eba008c0f97ae60e1001000f003c00c0030cc0008001e007800e0031802210d0843c50f0c72043080084591165a107ade620083c8b222cb41ff5bcc801070018006001e0061812009160c7452a4a3950b040202ef9522548472a16400405c8161c5a305b8c09004951a546001a0068192012001400f003c00f4300416002801000400108600820a8d2a3000d00340c900998f663d98f663d819201301181f204d341d0304421d0073ffcff73fa0648041ee9d061ee98e4800d10a3e71a0bbe711c8801a2147ba5f388e4f4160310429a07e829a09fac004488383af2a27411d040149007800a002800a1d7811220e01a84f013c340d4030411eae150412ec71882600200020020002001c8900897ab454086ad1c5a118008000800800080042140225eac4715eab95008888010006001b40b00180c81040f8a0038009a052190008d02740829fe389440c009ea9c71053f14fa824803fd538e20a7c29ed089007000a35494721d7a012210d0063878e1bd51430042000294f42cd801e862002f4038e16384f53d0c0108000a12d13fe00421880088e0b9f98e0c4f1062801d1c173f11c089e20a5003db73b2fe37c9f98305005800c002800c002984021000140060018005308042053a12844a1067e162002e37f129804729e11420024189ea314ec53b2380004001800700120c00b8001243094ea002c6fa61200539f52e48b926dc01d000967e4539e7e19f82052009cfb0a72cfbf3ef40a40139f508051bd46f0889004b3ee100a3798de1112009000200080020008192004001c004cfa73e803240131bb000e002000426400433e40ab82ae0e60029104e7c6157055c0e300522090ab82aef4e73e003804139f103ae0ebe7c00e100133e1075c1d7cf7c1c20020b4a2d2055c15701920108db8af68db636c2060224000800c00080028e00012ca8b29eca66bd4211109d947cf3d94565084122106d75b5c29979e303044205c3592800c170c2108840b86b24c0182e18428108000c003000c0030192004b23ac8db232c8b03240219e7e79c3b7098ea0480273cccf2c594173d409004858841c000e00223800040b10a5b001c00447000099e414bf9e3c6b0a0088433c629773c58d5d40810814b452d0004001019201406f41bd06f41bd032400863d98f663d98f606480484c7173db48295c0d0089fa3f9dde7759dba0c0209f4873b9cee33b6418041200080022c5028e381003408109bf3b7ced980900480020008b460a38e0400d00180060018006182402062b58fe5c3739843080400011c800011c800611049165639c6839d790d00108cea16c8ceb3ab009842600400100040010051082000f003c00f003c0e200401c8002e744072006c0136c59b166b60b6b0344024007801e007801e051082ec64b192c63fcac0d400900020009048076184400c000800128b0a2a3088018004246c0040010025082000800212360020068104000e002104807601c400c001c0042e48b9203c0012003800862818a006900340021cda31819a483200914402d8800e510005c0080014001002800c608801000c23b8000d8a64010c200184770001b14882018466e59bae6f6508801620dcdc7373cdd8a10002c41a0b4e6e59b8e6e016100345eccdef376cdd02c2006e6e79b8e6ec50600522090010007001800603140161c20b662d18b140648050169cdcb371cdc02e000495ec57b000257b12201123248b062e18b8603300102d28b499b2e6da0648040a09282336ccdac0c90080b4a2d266cb9b20192010002000700209fb05a001000400080040d6a0d400209facd7b35d27e400618980060018006001806420e27df35ecd749f60018624003000c003000c01908389f5cd7b35d27d000618880020008002000806420e27cb35ecd749f1001862000100040010004019083a304cd700098c0c00f00a000200100060031e0000f8c0735b8c0000a003442800293e19ad66b002c803c00100080030018f00006800a4f7e6ad9aa00d200f27bb352cd449ed001862000100040010004019083c9ea27a837f02f0a09007101440513aa05e141200e000e2fb27a846b082441c00313d517d08d6084883800188409ea11ac80910745f39a6801317c001e0140004002000c0063c0001c4f293c84f193c4780003000100080030018f00006000400281c80722860013002400100040ab20c40241b38004001000c11c003c9ce0b8c37f000c702007129617193aa0018e0020e27500032c5cb170034226002806c00281e2801884c9ce02a837f000c7020070004001000c0032e00009001442f0a649c050180260660014005000815100409bdcc8c9bc26ec03300780d5164c59116500d400f2bc8003000c003081842057900060018006112084000600180060018e04008000a00080044d9b050008001400126cc0026028010000800a0010004c11001330a26a49aa03f00a3007000e003800c0031844010001c00209f40052880221ca957cb5f2133221500479518a7a2908a7442a008f2a114e452114d8854011e53c991af8c12310a8022221119d97f65fa0710030001000427b085c0e008480120028012002a04420c002400900140054088418123f27cd22a30666000449122600004244803300780140050006001b040111001425d097425d402441c002800a003800a2190010976002400500144a2002450707545061eb001a11489f897025c0003360002212c44fa12c000c740004000300180010008f0000244f913dc4f513c9e00014001800625a4969608802264957704af576e029083c004242c0010e9c052107c4e913980083408b4000e0010005258c65d01c041e64912d15dad768038083c00400049631974070107c4c35cec4c112f83081128976b9b892225c0510224000929c08d883811408388b500040261ce018408888380008c964a88288111000494e046c41c10a041d5b3e56c49f127a510804a753cad893c19c8a030093144ce3f21e49d8a140130008001cacf2b23088028000800b956e558c11004800200172a5ca91422009b144ce19273c860a500138898913889490b08a8028006801a49be53a6110042223888a2212418e00088793de4ef939e4d8066004003c00f00287353008410007801e001800c780003c00f003c00c232cc201043ffb0a6653994d8644008003400dca689363088022006801b94c926a6110040596165bc97ca60c90002001e007801e0079e0000f887a21dca5a21c0c4801b10dc43510ce52a19800244121e86206003c311007f20dc82f209c818446010e3ef8fae3e7902048c023c80f201c7ff1fc18088278f8e3df8fde3d8301106c41f10771ebc7e1844008000800500162164c04024002800a0008002191004827700185a21689222008000c00180181e9862400d0018003197c00a0cc00120030006007800a1880852b642c5c0040010c1200696d75a68008002182400de3cd9bc3342b63221042400300044898008009883f288ca1fc83f2083200848014005000a340864011400100040010004324000800300024898008009883f8ef66eab62ad842a200871dccdcd6bf5b0034401124a7280c9fc005048c022494e50193f800a1118042204880f27e249831008a010393d64f310104441102c5e1f90044b17102822658b80230fc162e214044c80bad6c919ad68013107e4de00200180050944008c9b4004003000a1288010326000a002800a0590013c71f1cc7a4116542200464cd0f9c3e412fa62000f2450005244c7e9004c41e002000816b9224191004f263021459402140aa00264c40428b280428154004c97f258243725602c8009e3664b192be4ac05900108472430085021432200795e8cd200225b58142212669ab4f2daeb4e021c02448116d7595d4f004308499a5ad30b6bad2c0870090008001800c480a62000df197251c9408ff4014424003000600364a41c08027c63c93e1e8c9390a010480040010004001014221223f48fc21c21e70c10426002000a001020020e0052b460008b8600fc2a1008001e27e001e0020126004003c00f003c00f70080110ebc3af92371a6188044c8f023c21d5875030808411c64710b735981a02009238c8e216e6b2f340401a26f8e6a2cae476031802c27100148780015101109c38b5934389593803600e65cab1d65c6b1c016022646b4366001800a900882f8b0ac35232ac2c02a08443595855613c56825200f86ac8cc003c00500a8210463918f0d4800a31400521a786988c5001809208a0c4c0cb00080030240309001800600102781c0041e63dd5db57bd5de090883c00c001800c00180a500855e600255e65b5845011386672201d9f21f0268008450323356f32300308824006000c7360650381005800a2300a1a28688c4013e24caef2bbd90401882259096424263e4221a10030007001c007f10dc20004800e003800e003b80200d1e806de0014007008c417902e409901e40431100318e52c3cb0f2c3c294009010243d90ef8ff206200e020487a21d71fc40c401de1d10f643d42ce8c0803bc3b21dc8758599181007000a002801a43c180420c001400521c800c300841bf70d557555385409a003c0090024007001d980009000e003800e001870020c001c0072f9f873078001857d96a407bd54a0d00833868349ea9faa78206108001807410be0740074004000c002850c855180822600500140020002310044c00c00300040004602089c28109fc27d09e8f00008f0b613a213884d428802000642780060006a420047c2b84e884c212d122007801909d8018001aa08011c766139212421550180238ec427010a9090a120044b18aa12a832c6002700880080011052002004e00f003000f0014005029042857b23f891900024250048af62bd8b8e5fe4322009161458500020008c4400e8432a364786a3503280110865461519a3c20740022108a8a97d0a8a40ca0044208b18c207c15005600e2bc880d000c1b508c80214fc95e54fc15e41220841ee083b60edc6b401908980020020e503fe050030d002800a002800a0224213e0b782be0a635206808440015d1a9eca7a84401848002ba2d3d74f50900309003000c003000c012421a00600180060018044843400c003000c00300c9004d3d14f47d974f381a8012000400115d8575302401400100023f70fda604802800c58051e1002802e004000e0020aec2ba819200a001c0042d64b59031401600380088f0a3c206600200021ac9f370d7480d009000a0008010007b0120090060b8da75c001200461200c171b4eb00024040c24772001c7dd1d2c039004e2f58c062f03e8004610bc5e717bc5d87cf008c2160dee2f58bce2ee160802c7d1c60317bc5d42c1005e2f38bb62f63e3805410806f717ac5e71770b20010649160c5c3170c078002438416cc3c103300e200a0008003800c00301a400d16945a4c5cb17103880203e20f878b862de07100403c50f0f168c5b00e2008078a1e1e2d18b381c401000280071ec800a05a001200500083da00140d400271601e9c0fc1ea008b0070004000800e00399800091e7479cc57315b032401504e8f1a0018f1621300440030a4c191000d424008800610080060c8a80c011001c0045b1b7d703102178a6c12f04b412a4680050781c52c781824dc800070f038a50f03048b88000f16d4004df4c5b61a8001c3bb8b6b4bfd30607100480050014005efac0c2084000a006001800603a001400180031ac80460e0801a00283122a98aa6224804f7d03158c565ac004910900060030010007861200ec4fb13e013713d0d040143ad800a0f5000e0058437134c4cf132c4c46090052d08587961e58785280122bd8bbb2fdc001218402549952623988e6811500403ae0c3e05316f404d00a000600100020008c2021380c426c001026c049041e00100040010004c10044807a809407ac3e5c20004839587c0e12384304401201ea02101eb0f7700801a3818e040748024191004800c80800ec002843010480d5de6075e035004c20b0014002000400570040120028004000800ae00803436501e80e704a802610587600040df6003024600f002a01d1be00026240024005403837b0004c8800480080c0447400191210078dda3760010003024600f2c868f6de3c6e50c8401f008402009ddf3a324004c006000c003000c2620086f15005401277e932001280200050014002264002400280020018d9ad2000430d0c33c5bcef000091868ae42d477780fea30020b18d46c7ef1465a4600410003000a0048d8c0aa002f0d3c34fbc3c348d001078b780028b2c321807200e00180060018006302401f868619e2de77800048c3800100080040010c090060d725831718ffc01a8008c32f0cafaa70c8064041c35c960c5c63fec0aa002000600140090424154004001000400100041b00008c2e70b8c2dfbb901c04202f90be42f9616803500206b41a9861dc2d41620040d663588d6185882c400b7fcb0b0c2bc04721c00200008cd22348c26132004c6a71a9c00fc2b4070109f75ddd6e151dd600c82087fb5fedc2a307e0604216351f761dd7e1542c2002c009002400900180700840012004801200200e01080024009002800a074001a00480120038d40c2004340047fa9fea0810462006614f853614a00080e0208001000f001c5744100610002001e0050b4a8100c2376d54828bba2e80c90063f9cfe70d020eb9b000147c11f947f45fd1062402834105e6fe8baa40c4805000a00280080020d800046ec4a7fd155455829200c190dfcb00086436200224a7bd14f453514a0b0802c4f07f15fc40014168004161e20015e80010b040112c3caf007a400216080220030008002000c288803c0050014005001406808a000c0020008003062200fa24e8925363756074001b448d120a6beeaa0d80038007001dfbc0024c4008616e25fc17f059e01e000b0010004001000401a401e1068c245790cc803c0040b0f00080020008406108800225f897efd808d0013a164af67dd000124500253ba50aafc56082072004f043025c38a0e290e00098008fc68c5a255a0a020da148b172c3cb0f10602233ba3f15426e082072004f7340005f8851c049008880080020ae400200c4208c0e44c4099f038418041181bbf02fc0606c831003000a002800a0029050086bef8e360b18fbd8710014003c00f187400f018441600098a1417971803404314302e328302e3006808605341e10c2b81320c40132e3142fa0bcb8c01a0218a08a820a07a81c5048048029c0585fe17f41890050014003800200080d20132ce11e149612360118210fa68aea004001000704228134fee812a04410b009800c003001e0043012010a04280fa0393f8042c0269fa27e80018006604804000600185f117c0309005000c0030bde2f7061200ac018205000c0032850021802e009b886e2418480480010004001000430a009be7af9e3e76f9d8612014001c5e4178df39006441c0020bc22f03e6c00c883e803003caf42bd8882109000a201001e004209200fbfe425f17705dc5c00026000d005400d000224803e7f90004001bfe08c8009001e00780040010628012003c00f00040010c50026003800809576ce062082c35e0d780060d798200860002000800e000a02a01303f40fc001812f0380219db23e342e28b88824803c00f7c70596000d460008f6c4f8d0b862e1211200e003df1b165800352800237f43e322e08846a1080445c016f9f187c5c0c900a5fc8f890b7e211a850011165859616c40060304420002800a0020b4a0a8803c3980719f027c0c0c90084fa600c162e850080c2134e453913ac939006102260018006001800620a8044b719f227c9dbc438800726bc58b962e9ae8048313000c11b00940030e0041600100040020004c300048b0f0008002000841410888802ac000ae29180821415580051555ed107004222a782e20030a2e013043854f7b30006145c026087001c2a8800c004004c10e15304bf0214003006441e57c00045c60004016043004a012afac0024d10006800400481c8004083010d0008002000800200d402200480137d1bd56340084c51c1479e9dda381c8006800a0028a34000839000d000800400100011680018003000c004800c610043000600380060018209108000800200080008d2000dbe544bf13044c000186277ca097e26089020030c4af9312fc4c111940061888a08281bd1800281881141408501003ef8c030822827f89fc007df160600c5000513ec4fb7a2c00618a5f1425f8982233000c31000144f713dde87001862800480140053d0c014843000900240097a14019086e9789336d0206294801122c5cb170018006030842615a85ce271097e3440020b6b2c604cf133860210981241dc8002003a610013001fb31ecc2f7501c4016004801200480120c4803800a002800a0024189007000e003800e003807200e2e30c4f2e30b8c10a0219b36bcd1391241211880427139c4a7114754030187800a002800a001001a114000800a00280012500422254894b3868950061084800a001c0070028340106000e003800c0010c8020f1294b309c24b0a0608424003800c0038004380083cb172c5cb172c5c00d089970c03a970c8e100e0210bd56f54bd4af5004c401c8daa36a5c61c7a520083000a002800a001454800407aa1ea80061360b100142da0c561174275294001a5a6966c22e803e2c800340030004006000ca60006000c001000c0030b4000cd9426e79b9919410d0021b25cdc5370a31005804440040010004000c10b00a3c8c23688da0031068010964d17e0b5400131080225ac967859e16b00b2002e4229b50b38001c04a106801000408be22f00ca00b002800a002800a110841a57900620180006132004000a002800a00280c2106de46f173c5d7910058113112841b106c0090230212f13075e216885a8460038001002400911141c20018570004001178c001430aec27b08ec1eee8038042220c887821e0018026043041910f043c003008c0865e2bd83760a006021810c001c004003043a03600060038008006086c06a000c0010014005001502c009cd59355cd55354811a0099a8e6a29aa26a1023401821a800a002de0400e802400cbc1800500251820018004f0a08622188318012003043010bc00900780060058016005801600b082c0080020008002001a105000221108542150258013000442210a842a08b00268893b2e888a220096004be40d8be6999a6009c0075df60460010004201420a002c00b002c00b432001400c171b34880024020c240182e366900004808184882e20c082c1c2001a1090f2de0c00082b861004248794d133444d0e04700300047819d3f001408d0048008002bc0ce9f81380090011e0674fc0050234018587880858100042608044004001c0070010582007000a002800a00280382140010007001c0040e0801c58795e82000004260804667799d90d0bb5432400975cd769dda5d72902410f77f1dfc77ec3fa5800220efd5da2efcdda0f000043ae3bb3fae2eb8485200787b80eb0002efc064801300083f100140ad710001203480120048012582002400900243ed00243041090018006000200606082120f701d60015de40c90029761800a0028002580084aeba0f383cc0005012087800a00280081e2829400f0e601c67745dd2034802132a003058ba140210844f5fb993a64d42701c80056bf484d4c99325813800e77242d20e4400b072001470d164070d1c340a60030b230e983a50e9011c007961e001000400108421110005db80c4808710700260038008037f59e07004303610d840060d8580810500020038002000a04c01303f40fc001806e0320414001800e00386c20e10032e87ba1ae85ba0808e00700e4eccbb30ecb8058113000400100040015030026074bb28ecadd0001604480020008002000980c009171930ccc35aef101c00e000c003000c0037200022003800e0040016306003800b002c00b002d80810506b21adcc2a1ac001a109003000c0d5400c0038218006001800601a0308042800c0030084b9a46020854c0d3055cce8130310213000c003000c003109802258ba020807962e0120c4c2f0023008c002dc0800516e2577827603a988800b04eccef2cf013b0e100160010002002000462400280040010006001038800500fa0400016190028c00c0014005068c1a30630007adb1f34eab3aa6094043f5b43dee5db976812c00780080037565d58830820b01ec07b01ec07b780001400100060028002f000028004001baafeab818810500f603d80f603dbc0000b000800300140017800016eaf000818a0626096003cb6b0004001757480d0093ab6ead5c8f7230318003d6c4f9a7559d53049021e03d8600041818c0c6000dd4900102ff0bfc12c00781ec07b5c6f71b0318003d69cf7b96e65b804b001fad14b672d91eea1060849d4200102f30bcc12c007829800580160e5105801200080010008002024c02816580160e50010416004ae20b887a9f001400d10985ae16bba6a0028c0211474d1d34d654f57180422610c8432e590008381003e59c0b68b210b8010b007cb2679b85aa00098820110b382cfb8402cd00344285d8962800185900cc00282b70ad9d17021c058085000c0023a1e002832800b95de57695d65740f0002614305456fe5bf60848836e00b7eedffb7f8411086cae52b8cae12b9878001395be56e95b656c0f00024001046c0020008300843c0020a70007001c5010874ad614dcad5f050074013d5cedefb7bb57200b40272aacaa85c36ad6620804000a002821700280e010615ec57b000257b1380012b73c00408d426849400076e6800813204c8988000edc97359cd473491480068008002000a00298022140218261018c260454000600200080025b8c0e00834007001c007001d811007989e0020008002016200e00100040010004308401c001800600180066030040af694a252894942c40094a58627ca64627804830cb6e9cc4730c2422320022095048ce61047c407000c12a0911cc108f880e001f4f4121048011f9980011000423108c42310b10024002800a0028454819004c0050014005087d032009db5811484516d9a30020db6c8224088adb146004180fb004b6d574e80d004302190865cb20010704007989e6279c5a627984010c313cc4f38b0c4f304021a004842400304229200840c5c3170c3f313c3a00065b3f6cf0406101116001007a41e9725c0067020020e4b392ae4a392601d0050b1007d0b1000048c200895e00f995e00010984010723005607a4001544002600100040010004c30004800571f00030015480088800200080020008c06013001419e0010004441801e000989ee30032011084301847168188001410910a02ee0bb000ae29184201405cc00505c9c4f07040220b882d4044800c0150439c4a05a8089001802a08702d8006001a003005410e0214167000c0a5005441e5f016f0001000401508281100442d5c002cd040058004005801a0a7080c20b002c00bb561c3419040260010004001000401e003dc177056d497058051087c8e923a18a1a65862400d03cc0f2038c0de530001807301cce03b80e530005000300080050008a1400a000a06a01a9d29218020b001400b002c00b438001800281a406974a08600828005002000800210e00065a7a041819e044804231000140c770040c700846280040016004380000d082800b002c00b6ffc016105e978622e97606294802122c5cb17000c003030422605a016605901062c80024008002400900240a110481240488002003a620013001fa45e912d290138018005801600580160c900380080020008002c192007000e003800e003803c00e2f80be02dd4be01060415a53b7c122017981070040004001c00300183c000900cc03296465980780012000c00600100070f00026dec37aedeab7a61e0004c0012dd5bce018020a1050098de400a200282260142d64b3c2cf0b5805c0017211484259c000e0248434005000c0060010780009801400200080050d4000e002000800cc03201c0416005001400500142208434af200c4030000c27000800140050014005018210d

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (83*i)) &&& 9671406556917033397649407

private def growthGroup8Data : ℕ := 0xf6e7f54fd4fa324088225edc0002dd680028058043db86e8c00100050290087b62dd18002000a052010f6c3a292e18b866024009a2f8edc2639594804882745f16505cf2b29009104fb4167dd9f5027a012209d130b860020008470001bec3f416553154c844803bd85e82caa62a99049007e863d05370adc2981200fd0b11fc6e04b71202c021eb5fa4a545951e9048027d68f59ca682a39209004fabedbbc7211c7a09200fd03db778e3a38d442401e035170c5c33a668060823d5c2a14c92b31504c0047ab1662681c5422222004d0279fa2a0ecc3440c009e9ed96b65a36d8a140027d36b2bacad6da88c01047a64dadb6b4dac918200bcf5295ba6ded1c4300413e9895f7ceff3bc4e00013d302bef9dde7709c00027a5fe9718f663da812009cefcafb52514942700009e8ff3a5ce8c69e8300824081315a34f8d39809004e7691a65903641a052009ceb9958e7239c920a40139d558d363458cec110033d1928eca3a28cd098009674bce158cdce0906400fce939c0b1979bf20c801d9d1c6611979468860082fd1528c88c628cd0910096742d8ab629f92918800bce85b136c4bf2c23100119d03622d87f378411082fd138cba32e00050d00097a25e88fa219cea04420fce579b98ca232742880119c958b362c35f64110823d0c8c6a3190009022104670ad78b5e1f92918800bce11aef6bb79b32088410509d8a1627b5b88700027d02131c5cf2e190c800466d19b4e6d5623a01220dcd9b9a1e682c45402441b9b3e6d3cd0f348861003415e6b3dace6b3543000792ac00108e4004a02220904cc0020028466408c0084ab000257b001280c082733c6ae2c2ae1b883200200d4305521923520c400c01a886da43246a428801998496155f995e8640803b3078ab79598ab50320027994d2d966115324900088a35a4b6929a49230801800299246491924804883b2ef25e89798a19b0000612ef5e257875dfaa0200e25d6bc2af06bbf682001de5a724fc9665b49050037cb4e4af92acb6920a006f961c9265b5c91a450009cb69a21ae9da1a304041b9671660581574868400362636862ba2684c928007c4c4d0ad73ed09925000ef2bda12e482b9c2308009e57723ed08573446100332ccae622586839128007e5975cbc4aed07225000ecb2a24aae5ab954810225e56341bc8ed7288610013cabe471a0cae150c2006026e420800c58ba242012f2a59c267319cc2090221e543392ce53392403044327588062007439302007e4e50fec3f8e87264000f05055473ad0c924e00011e3d16a5c7571d24580013c792d4b8e8e39c89200278e39338f4822ca844008c9938e2ad5a1ed42c000992a71c30f6d6a28490013c65e3838df669d00510978c70f5d68b0f52140209c922b42e36eb4152400090ec16a5c6a333a4488013c5cace2b37666cb20004e47e00219246282920004c8f199087261c8412021191c3307c5f717a491003f234ac6872265b9821007646558b8e54cb4b00600ef15400386c88d540680099187164cac7166415002322de2b08bd86a90130026450c105604ca61124004fba194a65259482480413e270a110d09174890082789d64b5931aba0620104f88dc48d5ab56a184400e02058d9636f1ff40c401c040b1b0c6d70fa818803bc3a63658d8aac918100763ee627989e590134000e21c0b862e18b8640d001fe1a961459816164c4003bedee17b85de170c22002028258c428f0a32444008c7a587961dd876248801f09ad50aab030de6120047eda61118426100641005c23cc2295f66e1900e0100014b8632498234680013e12a3b88ee1ee84c8004783a60856d36080780006f84551c2fc5c19920a00ff086a325f87830241401e0a0afce62b171a83100200813140b925f61023005f840be7f05cbe6908600bc6ca0fae07080742a0013e0d96d738b4e2a824802bc151fc47fb1fcd08600963594f7d3dd4f6b01200af0687fa1fcc7f942900258d2ae7eb9f7d884680037c1283960e500050c40097823e087d938d1201210f00146e811060e240206118cd701d06f413c8448027197a7769dc5cbc809084f81906941a20012012109c6297255c93ec4234001b8c49f38b91f01040484247d3a7529d35c410c800477fe02681da5c321c0009c5b7169c5ba9ca40882178b5efedbfbd390811042f16ac5a77f6dfd50c100582bc3d7ce2d38aa09200a05787379c5a71542240158af96154db15e8641003a0ada6ae9aa5bc08c100577ee802993dbf3218200a82896e25b856e023040158a2166c59b5300470002454a001c00476910d0004e2845dd97774be118400defa37cea5e6978302401c002970c6492cee8c40023be22e34b8d3dd0984008ef6661aaceab3a0f0000bc48163458cf7b021102162bdabdeaf75242e0400230f4c394c50a431006105e1e7485d217bca384000915295b856de8fd468001386e51b4ab22ac664800470ceeefe8c77fdd180105e181462777affaa30020bc324b8c2e30b8c460041ddda6159855e156ac0002c3d254c5530dde08620046120a83aa0ca829032010dd7d4ef53b510711a0011844161662b23ce4340023ea2401d4d62f40468007f72e89522785b890d000fc1ecb023158c5c2880219dcaa9a6a69162c43800470762cd8b0b3170a400867729ba76e9bba610e0010ee4cb177ebdfb1618002582428fa62b28f6428803704051acc5651a4851006f70f819ee57819201220dc0a4b302c54b0b2c8001d81615e857a15e85a00035d872becb0b2c08a40088770140dd03afad201211100145fa2bd8b06700041bdbc3e80f9fbe7e8148039f342bd8bd12f448890093e6291b246c9f31910008eda84f47ca1f2a422401ddb589e8f963e56824803fb6a13d1f287ca9049007fd1a9e4a79bb831608012ed993c84f205ca4c100257f6cfd89e3278a6108046fec4f093c04c6c8890075fc13f0a77e9db98500117c38b104edcb10200c4237ee0b582d527648608032fda4ea0b0b2c2c8890075fafb7ddfab7eb221200eed527cc9f2f6f32600211dabedd8585fd06460802efc83500d404d6482018400d45c319245aca310008bede795db4f6d22090221f3fcf27b68eda040c803efb69e5050f7b1902408876a658c6d9d3c8a43000ff9f2790db3678f2080625da8cf181e93da08100c485530008af02e190260070aa45c3170c106a04410e00140020028b86409801df3bcf153c4ed9440d004bb4e9e0decb143d01a0095f5b3c06d8bb62104810ef9d12f42e612f310c0217da695f0590164040c0437b4c7b05ec014f9c10005800a001001258c202220fed267689d9f69e3840017b4a9952653c9143018042f9d2df4b21da44990006df2fb4224ebf3690340037a3cb5230fcb21245001e0028a0c2837cd68600434005002400900250c4004000a2828a0bf34a18010c001400a002800a43100117c424520048014858002c005798de63798d0c4005800a0008002f412a0010c035d255495000f70002217bd9d8a62b15f04580023b34d9df676d9d4831007def0003800e003a06200bbdc4af8313cc4f20a0218f3597a257a15e8601083de6a2f44af42bd0c02107dee05a91642590920420fbdb0b0b2cc0b30240841d7b596165851614441083af69001c0064751140087fcb25cc1a50728884210cbd88b362da4b682084219f2b95e85b495e84108433b2a00044a812a9540007f65275016048e7104210cec98b0b2c091cc20842197b018ac5b496d04108432f5f2be0af62bd8a801095eb600118b8001202210dec9c33d000a70b404421bd9296600014e148088436f5e0004001472d0210865eab37ccdee8de206200eec826f09bbd1b456000197a395f0579a35a4d00033b171171e457911070004762a59e967a5779c10010bcd0af62d4cb523a00021794a26489888a88c4003443f7891e2310010a010908a4f143c5a2002140212bc82f1ebc75e29403021d78b16a40008002c06003843f7891e2508e9060108887ef123c4621ea140211ebff6327881e20503001e099972534dcd3480e0039108441d106d8b040d004ec3c5cba1da8758838009bb6caf72bbcb782070013763977657c5a3a860042bade7796ec6bb1509200775baef0bbc0eefa02410aeb70001baf2ebb414801575c215c5859616449003aeb5d80eeb3bad1112007000a58b96d603f3802010f8d10934255094107001dd6a964084ba12c40e003aea32c8ccef2bd0c0808575a85a9a11e8471218011ba70b23324caf43010217d69ebe5af8ebe0486003fad22c5ddb276dd80c0097c5a83620e1af41640012eb3906b41ac3854c800257464c6283320d060c00440050decb0a76790e00065d100038008600a1c000cba1e6279895058403801d739167858a15de582002ee752c08b022c08b080053b0e57d95de5b89410210b99834507fb5cf5800215732185c8112040601042babdd728b0bf8888c20065cc2805a0188059008309b96cb782bd0ff13120015ae11fbe7f39de62060847ab72e18c927595184005dca073996f07d6931000ab904b142c3dd515820015d520276ea0ba808260027aa300180033dc9308001dc5a0030007acfa620003b89c006000f59e4c40007d50800c0019eda982000ee243d70f5bd668981008dc445881eb05881842011ea7f598d666e1d4030427d4e1e9c7a69e9841600440d73cfcf3e74c9c0100801ae79c9e70e96b80200fd60ceeb3bd8ef310304220a0ba265ac8578904082be0e3b54ed33b40494005dc0876beaf857a900a2107418ead2c58d3c380801c040970c58300028b0000c0812c60c9200052a0001dbeb2560004649303000db7ccea73aa0ea7280c01f6f91d4c7529d48481803adf13a88b022bc0b40007dbe057a1d3c587970000eb7a8e9a3a66560380401f6f49d3074bcabc680803ade83a58e959568c81008dbce74a1d272ab9882010b78a54f9538b864a8001d6f0b9cc003800c9a0003dccc39d0b0bf7f8950001dba462b16705a6968000db725ccd950253f452001bd42800200080028e00049ccc39d0b0bd560950001db8a003f50529ca14200cb6ee52f94b8e5d2320023d401cba72f9cbc6600046db62da0e573958e40007b9785b4166c6d49d0000cb6b021e0876dab460041bef99c2e7111c42298003fa703894e24388c8430095b4670b1c3670c9160010b668e022bd0af02e0001d6cc9bfc6feca164610046d9837e0ca894048c2008db2a6fc19512809184011721cddd3158def22a00076c59bbba9a6a6a4700032d7a93c0b4f36688c1006dae25791a685c39c08010b5c0d332c3cb8434200236b71a6457817047020040d1f3478d1d34702410865ad1a88c97da881054010f79350f92f350e205041f6b3827525eb8888150043a632c6350c92e9204107fbc325cc971a859016012e9864b57138096402c0240b7970c03f170c805043816d2bc00022e19028087000a00400045c3205010ef7724b392cb5082010625d2f4958e2482748020c4ad5dd40e4a8d40882a0077bb25d996e467c081c004e974b782ec4bb12018417d2e3878e1d82a2e020010005002c0022c61015007f4b524e4937a799c08004d378ca99228ca71840220079969e59b18a0a600033a557025c08d3111a00065a7e62a98a8627134000c00140d50357dd04300416002801600580168700026d3b30b800b002108c006000a03fb7ba03f200230c0015bdd6f75bdd438001969a987857796f0446002400500040016fbd6001055a58003800e003a01c00cb494b752de0b752060414df217a257a15e8600843dbe22f44af42bd0c01087da465859614585110210eb488b0b2cc0b30240421d68f16a45909642480843ed1b2bc8b882e1ce100085a345c2961e5c21a40011b460b832bc0b8238400205b216cc5b196c21210837a3a2cf4b3d2bbce080085a2057b16a65a91d00010

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (83*i)) &&& 9671406556917033397649407

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 16214 ≤ i then 7 else
    if i < 9223 then
      if i < 2799 then
        if i < 16 then
          (growthGroup0 (i-1)) * 8 + 2
        else
          (growthGroup1 (i-16)) * 8 + 3
      else
        if i < 7088 then
          (growthGroup2 (i-2799)) * 8 + 4
        else
          ((let z := growthGroup3 (i-7088); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 13446 then
        if i < 11525 then
          ((let z := growthGroup4 (i-9223); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup5 (i-11525); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 14899 then
          ((let z := growthGroup6 (i-13446); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 15806 then
            ((let z := growthGroup7 (i-14899); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup8 (i-15806); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := shellGrowthGuard matrixProgram growthWord 10 21 i j k E || localOK 5 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (shellGrowthGuard matrixProgram growthWord 10 21) db mask 5 21 i (rowActions i) = true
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
private theorem page2 : Segment 2048 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 2176 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 2304 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 2432 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 2560 49 :=
  by decide +kernel

private theorem allRows (i : Fin 2609) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (shellGrowthGuard matrixProgram growthWord 10 21) db mask witness encoded 5 21 i
  apply enhancedPairedRow_sound (shellGrowthGuard matrixProgram growthWord 10 21) db mask witness 5 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 (append page1 page2)) (append (append page3 page4) (append page5 page6))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 5) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  shell_search_conclude (total := 2609) (root := 2608) G (connected a b) (by decide)
    distance cap floor ordinary atA atB near matrixProgram growthWord 10 db witness [0,1,2,3,4,5]
    (by decide) (by decide +kernel) allRows

end Erdos64ShellCycles.ShellDistance5

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64ShellCycles.ShellDistance5.complete G conn distance cap floor ordinary atA atB near
