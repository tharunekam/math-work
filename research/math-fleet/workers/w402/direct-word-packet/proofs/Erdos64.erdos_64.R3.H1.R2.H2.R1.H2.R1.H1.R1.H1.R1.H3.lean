import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1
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
# Distance 4 between two marked vertices

Quota-preserving edge minimization keeps the exact marked distance. A finite growth certificate rules out every resulting graph without a dyadic cycle.
-/

namespace W402Short

open SimpleGraph

/-- Any list of names shorter than the degree misses an actual neighbor.
Previously excluded names can be arbitrary and can repeat. -/
export W402 (missing_neighbor grow_one)

end W402Short

namespace W402Short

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

end W402Short

namespace W402Short

open SimpleGraph

/- The following two cycle constructions are from the canonical Erdős 64 R4
reduction. The W402 parent has a different reduction ancestry. -/
export W402 (cycle_of_ring)

end W402Short

namespace W402Short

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

end W402Short

namespace W402Short.EdgeMinimal

open SimpleGraph

/-- A spanning subgraph can preserve arbitrary feasible lower degree quotas
while every surviving edge has at least one endpoint at its quota. -/
theorem exists_tight_spanning {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      ∀ a b, H.Adj a b →
        quota a = Nat.card (H.neighborSet a) ∨ quota b = Nat.card (H.neighborSet b) := by
  classical
  let admissible (K : SimpleGraph V) := K ≤ G ∧ ∀ v, quota v ≤ Nat.card (K.neighborSet v)
  obtain ⟨H, small⟩ := exists_minimalFor_of_wellFoundedLT admissible
    (fun K : SimpleGraph V => K.edgeSet.ncard) ⟨G, le_rfl, good⟩
  have hH : H ≤ G ∧ ∀ v, quota v ≤ Nat.card (H.neighborSet v) := small.prop
  refine ⟨H, hH.1, hH.2, ?_⟩
  intro a b hab
  by_contra failure
  have aSlack := lt_of_le_of_ne (hH.2 a) (fun h => failure (Or.inl h))
  have bSlack := lt_of_le_of_ne (hH.2 b) (fun h => failure (Or.inr h))
  let J := H.deleteEdges {s(a,b)}
  have sub : J ≤ H := H.deleteEdges_le _
  have gone : ¬ J.Adj a b := by simp [J]
  have less : J < H := lt_of_le_not_ge sub (fun reverse => gone (reverse hab))
  have lostOne (v x : V) (edge : H.Adj v x)
      (eq : J.neighborSet v = H.neighborSet v \ {x}) :
      Nat.card (J.neighborSet v) = Nat.card (H.neighborSet v) - 1 := by
    change (J.neighborSet v).ncard = (H.neighborSet v).ncard - 1
    rw [eq, Set.ncard_sdiff_singleton_of_mem ((H.mem_neighborSet v x).mpr edge)]
  have feasible : admissible J := by
    refine ⟨sub.trans hH.1, ?_⟩
    intro v
    by_cases va : v = a
    · subst v
      have left := lostOne a b hab (by ext z; simp [J, hab.ne, and_comm])
      omega
    by_cases vb : v = b
    · subst v
      have right := lostOne b a hab.symm (by ext z; simp [J, hab.ne.symm, and_comm])
      omega
    have eq : J.neighborSet v = H.neighborSet v := by
      ext z
      simp [J, va, vb]
    exact (hH.2 v).trans_eq (by rw [eq])
  exact small.not_lt feasible (Set.ncard_lt_ncard (SimpleGraph.edgeSet_strict_mono less))

/-- For quotas at most three, vertices of degree at least four form an
independent set in a suitable spanning subgraph with the same quotas. -/
theorem independent_high_vertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (bounded : ∀ v, quota v ≤ 3)
    (good : ∀ v, quota v ≤ Nat.card (G.neighborSet v)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, quota v ≤ Nat.card (H.neighborSet v)) ∧
      ∀ a b, H.Adj a b → 4 ≤ Nat.card (H.neighborSet a) → 4 ≤ Nat.card (H.neighborSet b) → False := by
  obtain ⟨H, sub, works, tight⟩ := exists_tight_spanning G quota good
  refine ⟨H, sub, works, ?_⟩
  intro a b edge aHigh bHigh
  rcases tight a b edge with aTight | bTight
  · have := bounded a
    omega
  · have := bounded b
    omega

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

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

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

open SimpleGraph

/-- A partial graph embedding gives a lower bound on the degree of each image. -/
theorem degree_of_embedding {A V : Type*} [Fintype A] [Fintype V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y)) (x : A) :
    F.degree x ≤ G.degree (f x) := by
  classical
  have incl : (F.neighborFinset x).map f ⊆ G.neighborFinset (f x) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr (edges ((F.mem_neighborFinset _ _).mp hy))
  simpa only [Finset.card_map, card_neighborFinset_eq_degree] using Finset.card_le_card incl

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

end W402Short.EdgeMinimal

namespace W402Short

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

end W402Short

namespace W402Short

open SimpleGraph

theorem placement_name_injective {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (hi : i < k) (hj : j < k)
    (eq : name xs a i = name xs a j) : i = j := by
  have ib : i < xs.length := s.size.symm ▸ hi
  have jb : j < xs.length := s.size.symm ▸ hj
  have same : xs.get ⟨i,ib⟩ = xs.get ⟨j,jb⟩ := by
    simpa only [name_at xs a ib,name_at xs a jb,List.get_eq_getElem] using eq
  exact congrArg Fin.val (s.distinct.injective_get same)

end W402Short

namespace W402Short.EdgeMinimal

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

def highEdgeOK (n : ℕ) (E : EdgeList) (x y : ℕ) : Bool :=
  if hx : x < n then
    if hy : y < n then
      let F := patternGraph n E
      let u : Fin n := ⟨x,hx⟩
      let v : Fin n := ⟨y,hy⟩
      decide (F.Adj u v ∧ 4 ≤ F.degree u ∧ 4 ≤ F.degree v)
    else false
  else false

theorem highEdgeOK_impossible {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n x y : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (ok : highEdgeOK n E x y = true) : False := by
  by_cases hx : x < n
  · by_cases hy : y < n
    · have facts : (patternGraph n E).Adj ⟨x,hx⟩ ⟨y,hy⟩ ∧
          4 ≤ (patternGraph n E).degree ⟨x,hx⟩ ∧ 4 ≤ (patternGraph n E).degree ⟨y,hy⟩ := by
        simpa only [highEdgeOK,dif_pos hx,dif_pos hy,decide_eq_true_eq] using ok
      let f := labelEmbedding p
      have cover {i j : Fin n} (e : (patternGraph n E).Adj i j) : G.Adj (f i) (f j) :=
        pattern_edge_holds p e
      exact independent _ _ (cover facts.1)
        (facts.2.1.trans (degree_of_embedding _ G f (fun e => cover e) _))
        (facts.2.2.trans (degree_of_embedding _ G f (fun e => cover e) _))
    · simp only [highEdgeOK,dif_pos hx,dif_neg hy,Bool.false_eq_true] at ok
  · simp only [highEdgeOK,dif_neg hx,Bool.false_eq_true] at ok

def maskSet (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => mask.testBit i.val

def deletionOK (n : ℕ) (E : EdgeList) (cutMask markMask : ℕ) : Bool :=
  let F := patternGraph n E
  let cut := maskSet n cutMask
  let marked := maskSet n markMask
  decide (cut.Nonempty ∧ (∃ v, v ∉ cut) ∧ marked.card ≤ 2 ∧
    (∀ x ∈ cut, (x.val < 2 ∧ 2 ≤ F.degree x) ∨
      (3 ≤ F.degree x ∧ ∃ y, F.Adj x y ∧ (y.val < 2 ∨ 4 ≤ F.degree y))) ∧
    ∀ y ∉ cut, (if y ∈ marked then 2 else 3) + (F.neighborFinset y ∩ cut).card
      ≤ max (required y.val) (F.degree y))

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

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

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

open SimpleGraph

/-- An entry records how a proposed named neighbor is excluded. -/
inductive Exclusion where
  | possible
  | loop
  | saturated
  | ring (path : List ℕ)
  deriving Inhabited

def nominallySaturated (n : ℕ) (E : EdgeList) (y : Fin n) : Prop :=
  let F := patternGraph n E
  (y.val < 2 ∧ 2 ≤ F.degree y) ∨
    (3 ≤ F.degree y ∧ ∃ t, F.Adj y t ∧ (t.val < 2 ∨ 4 ≤ F.degree t))

instance (n : ℕ) (E : EdgeList) (y : Fin n) : Decidable (nominallySaturated n E y) := by
  unfold nominallySaturated
  infer_instance

def ruledOut (n : ℕ) (E : EdgeList) (x y : Fin n) : Exclusion → Bool
  | .possible => false
  | .loop => decide (x = y)
  | .saturated => decide (nominallySaturated n E y ∧ ¬ (patternGraph n E).Adj x y)
  | .ring path => closed n ((x.val,y.val)::E) x.val y.val path

def possibleNeighbors (n : ℕ) (E : EdgeList) (x : Fin n)
    (why : Fin n → Exclusion) : Finset (Fin n) :=
  Finset.univ.filter fun y => ruledOut n E x y (why y) = false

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

theorem nominal_saturation_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (y : Fin n)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (saturated : nominallySaturated n E y) :
    G.degree (labelEmbedding p y) ≤ (patternGraph n E).degree y := by
  rcases saturated with ⟨small, lower⟩ | ⟨lower, t, adj, markedOrHigh⟩
  · rcases small_label p y small with eq | eq
    · rw [eq]
      exact atA.trans lower
    · rw [eq]
      exact atB.trans lower
  · have edge := pattern_edge_holds p adj
    rcases markedOrHigh with small | large
    · have incident : G.Adj a (labelEmbedding p y) ∨ G.Adj b (labelEmbedding p y) := by
        rcases small_label p t small with eq | eq
        · exact Or.inl (eq ▸ edge.symm)
        · exact Or.inr (eq ▸ edge.symm)
      exact (near _ incident).le.trans lower
    · have high := large.trans (degree_of_embedding (patternGraph n E) G (labelEmbedding p)
          (fun e => pattern_edge_holds p e) t)
      have notHigh : ¬ 4 ≤ G.degree (labelEmbedding p y) := fun h => independent _ _ edge h high
      omega

theorem exclusion_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x y : Fin n)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (reason : Exclusion) (ruled : ruledOut n E x y reason = true)
    (edge : G.Adj (labelEmbedding p x) (labelEmbedding p y)) : Dyadic G := by
  cases reason with
  | possible => simp only [ruledOut,Bool.false_eq_true] at ruled
  | loop =>
    have equal : x = y := of_decide_eq_true ruled
    subst y
    exact False.elim (edge.ne rfl)
  | saturated =>
    have both : nominallySaturated n E y ∧ ¬ (patternGraph n E).Adj x y := of_decide_eq_true ruled
    have upper := nominal_saturation_sound G p y atA atB near independent both.1
    exact False.elim (nonedge_of_saturation _ G (labelEmbedding p) (fun e => pattern_edge_holds p e)
      upper both.2 edge)
  | ring path => exact hypothetical_ring p x y path ruled edge

theorem ruledOut_of_omitted {n : ℕ} (E : EdgeList) (x y : Fin n) (why : Fin n → Exclusion)
    (outside : y ∉ possibleNeighbors n E x why) : ruledOut n E x y (why y) = true := by
  cases checked : ruledOut n E x y (why y) with
  | false => exact False.elim (outside (Finset.mem_filter.mpr ⟨Finset.mem_univ y,checked⟩))
  | true => rfl

theorem omitted_neighbor_forces_cycle {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : (possibleNeighbors n E x why).card + (bound - n) < required x.val) : Dyadic G := by
  apply degree_shortage (bad := Dyadic G) G (labelEmbedding p) x (possibleNeighbors n E x why)
    (placement_degree G floor ordinary p x.val x.isLt) cap _ (by simpa only [Fintype.card_fin] using short)
  intro y outside edge
  have test := ruledOut_of_omitted E x y why outside
  exact exclusion_sound G p x y atA atB near independent (why y) test edge

theorem forced_named_placement {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x y : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : ((possibleNeighbors n E x why).erase y).card + (bound - n) < required x.val)
    (noCycle : ¬ Dyadic G) : Placement G a b xs n ((x.val,y.val)::E) := by
  have forced : G.Adj (labelEmbedding p x) (labelEmbedding p y) := by
    apply forced_neighbor (bad := Dyadic G) G (labelEmbedding p) x y (possibleNeighbors n E x why)
      (placement_degree G floor ordinary p x.val x.isLt) cap _ (by simpa only [Fintype.card_fin] using short) noCycle
    intro z outside edge
    exact exclusion_sound G p x z atA atB near independent (why z) (ruledOut_of_omitted E x z why outside) edge
  refine ⟨p.size,p.distinct,p.pair,?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | old
  · exact ⟨x.isLt,y.isLt,forced⟩
  · exact p.edges_hold e old

/-- Branch only on the admissible missing named edges at a vertex whose
known neighbors and all unnamed vertices cannot meet its degree floor. -/
theorem exhaust_named_neighbors {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (short : (patternGraph n E).degree x + (bound - n) < required x.val)
    (branch : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
      Placement G a b xs n ((x.val,y.val)::E) → Dyadic G) : Dyadic G := by
  let F := patternGraph n E
  apply degree_shortage (bad := Dyadic G) G (labelEmbedding p) x (F.neighborFinset x)
    (placement_degree G floor ordinary p x.val x.isLt) cap _
    (by simpa only [Fintype.card_fin, card_neighborFinset_eq_degree, F] using short)
  intro y outside edge
  by_cases permitted : y ∈ possibleNeighbors n E x why
  · apply branch y permitted (fun link => outside ((F.mem_neighborFinset _ _).mpr link))
    refine ⟨p.size,p.distinct,p.pair,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · exact ⟨x.isLt,y.isLt,edge⟩
    · exact p.edges_hold e old
  · exact exclusion_sound G p x y atA atB near independent (why y) (ruledOut_of_omitted E x y why permitted) edge

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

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

def stepOK (n bound : ℕ) (E : EdgeList) (step : ForcedEdge n) : Bool :=
  decide (((possibleNeighbors n E step.first step.why).erase step.last).card + (bound - n) < required step.first.val)

def leafOK (n bound : ℕ) (E : EdgeList) : CapacityLeaf n → Bool
  | .shortage v why => decide ((possibleNeighbors n E v why).card + (bound - n) < required v.val)
  | .deletion cut marked => deletionOK n E cut marked
  | .high x y => highEdgeOK n E x.val y.val
  | .ring x y path => closed n E x.val y.val path

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

open SimpleGraph

/-- If every possible named neighbor still falls short of the vertex's
degree, some neighbor must receive a fresh name. -/
theorem force_fresh_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (few : (possibleNeighbors n E x why).card < required x.val)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((x.val,n)::E) → Dyadic G) : Dyadic G := by
  classical
  by_contra none
  let permitted := possibleNeighbors n E x why
  let seen := permitted.toList.map Fin.val
  apply resolve_row G floor ordinary cap p x.isLt seen (by simpa [seen,permitted] using few)
  · intro j inside _ unused additional
    let y : Fin n := ⟨j,inside⟩
    have outside : y ∉ permitted := by
      intro allowed
      apply unused
      exact List.mem_map.mpr ⟨y, by simpa using allowed, rfl⟩
    have edge := (additional.edges_hold (x.val,j) (by simp)).2.2
    exact none (exclusion_sound G p x y atA atB near independent (why y)
      (ruledOut_of_omitted E x y why outside) edge)
  · intro room ys additional
    exact none (fresh room ys additional)

/-- A general deficient vertex branches over admissible named neighbors
and one genuinely fresh neighbor, regardless of the ambient order. -/
theorem cover_neighbor_cases {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E) (x : Fin n)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound) (why : Fin n → Exclusion)
    (few : (patternGraph n E).degree x < required x.val)
    (existing : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
      Placement G a b xs n ((x.val,y.val)::E) → Dyadic G)
    (fresh : n < bound → ∀ ys, Placement G a b ys (n+1) ((x.val,n)::E) → Dyadic G) : Dyadic G := by
  classical
  by_contra none
  let F := patternGraph n E
  let seen := (F.neighborFinset x).toList.map Fin.val
  apply resolve_row G floor ordinary cap p x.isLt seen (by simpa [seen,F] using few)
  · intro j inside _ unused additional
    let y : Fin n := ⟨j,inside⟩
    by_cases permitted : y ∈ possibleNeighbors n E x why
    · have missing : ¬ F.Adj x y := by
        intro adj
        apply unused
        exact List.mem_map.mpr ⟨y, by simpa using (F.mem_neighborFinset x y).mpr adj, rfl⟩
      exact none (existing y permitted missing additional)
    · have edge := (additional.edges_hold (x.val,j) (by simp)).2.2
      exact none (exclusion_sound G p x y atA atB near independent (why y)
        (ruledOut_of_omitted E x y why permitted) edge)
  · intro room ys additional
    exact none (fresh room ys additional)

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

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

def growthOK (bound : ℕ) (db : ∀ n, EdgeList → ℕ → GrowthNode n) :
    ℕ → (n : ℕ) → ℕ → EdgeList → Bool
  | 0,_,_,_ => false
  | fuel+1,n,idx,E =>
    match db n E idx with
    | .invalid => false
    | .terminal leaf => leafOK n bound E leaf
    | .known step child =>
        stepOK n bound E step &&
          growthOK bound db fuel n child ((step.first.val,step.last.val)::E)
    | .grow x why child =>
        decide ((possibleNeighbors n E x why).card < required x.val) &&
          growthOK bound db fuel (n+1) child ((x.val,n)::E)
    | .named x why child =>
        decide ((patternGraph n E).degree x + (bound - n) < required x.val) &&
          decide (∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
            growthOK bound db fuel n (child y) ((x.val,y.val)::E) = true)
    | .branch x why child fresh =>
        decide ((patternGraph n E).degree x < required x.val) &&
          (decide (∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
            growthOK bound db fuel n (child y) ((x.val,y.val)::E) = true) &&
           decide (n < bound → growthOK bound db fuel (n+1) fresh ((x.val,n)::E) = true))

end W402Short.EdgeMinimal

namespace W402Short.BitParallelReach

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

end W402Short.BitParallelReach

namespace W402Short.BitTriangle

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

end W402Short.BitTriangle

namespace Erdos64ShortCycles

open SimpleGraph

export Erdos64BoundedCycles (missing_neighbor grow_one)

export W402Short (EdgeList name name_at index_of_mem required Placement placement_degree name_append name_fresh resolve_row)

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

export W402Short (edgeBit edgeBit_sound closed Dyadic closed_sound)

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

export W402Short (placement_names)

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

export W402Short (placement_name_injective)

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
  let matrix := W402Short.BitTriangle.adjacency mask n
  let old := W402Short.BitTriangle.neighborhoods n matrix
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
def reversedClosingPath (layers : W402Short.BitParallelReach.Cache)
    (pivot neighbor steps : ℕ) : Option (List ℕ) :=
  W402Short.BitParallelReach.search layers pivot neighbor steps

def sharedAutomaticResidual (idx pivot neighbor : ℕ) (old : Array (List ℕ))
    (layers : W402Short.BitParallelReach.Cache) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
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
  let layers := W402Short.BitTriangle.cache matrix pivot (if old.size < 16 then 6 else 14)
  actionsWithResidual old pivot seen (fun j => sharedAutomaticResidual idx pivot j old layers) count 0 bits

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

end Erdos64ShortCycles

namespace Erdos64ShortCycles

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

end Erdos64ShortCycles

namespace W402Short.EdgeMinimal

/-- Find a branch in the increasing list of labels present in a 22-bit mask. -/
def growthChild (data label : ℕ) : ℕ :=
  let mask := (data >>> 5) &&& 4194303
  if mask.testBit label then
    let before := (W402Short.BitTriangle.vertices 22 (mask &&& ((1 <<< label) - 1))).length
    (data >>> (27 + 20*before)) &&& 1048575
  else 0

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

private def matrixReasons (n matrix : ℕ) (x : Fin n) : Fin n → Exclusion :=
  let row := fun v => (matrix >>> (22*v)) &&& 2097151
  let degree := fun v => (W402Short.BitTriangle.vertices 21 (row v)).length
  let candidates := W402Short.BitTriangle.cache matrix x.val (if n < 16 then 6 else 14)
  fun y =>
    if x = y then .loop
    else if (row x.val).testBit y.val then .possible
    else if decide (y.val < 2 ∧ 2 ≤ degree y.val) ||
        (decide (3 ≤ degree y.val) && (W402Short.BitTriangle.vertices 21 (row y.val)).any
          (fun z => decide (z < 2 ∨ 4 ≤ degree z))) then .saturated
    else match W402Short.BitParallelReach.search candidates x.val y.val 2 with
      | some path => .ring path
      | none => match W402Short.BitParallelReach.search candidates x.val y.val 6 with
        | some path => .ring path
        | none =>
          if n < 16 then .possible else
            match W402Short.BitParallelReach.search candidates x.val y.val 14 with
            | some path => .ring path
            | none => .possible

/-- The low twenty bits select advice. The remaining bits hold a symmetric
adjacency matrix used to propose exclusions. Every exclusion still passes
the ordinary placement checker against the actual named edge list. -/
def matrixAddress (instruction matrix : ℕ) : ℕ :=
  (matrix <<< 20) ||| (instruction &&& 1048575)

private def insertMatrixEdge (matrix x y : ℕ) : ℕ :=
  matrix ||| (1 <<< (22*x+y)) ||| (1 <<< (22*y+x))

def decodeMatrixGrowth (bank : ℕ → ℕ) (n : ℕ) (_ : EdgeList) (address : ℕ) : GrowthNode n :=
  let i := address &&& 1048575
  if i = 0 then .invalid else
    let matrix := address >>> 20
    let advance := fun x y child => matrixAddress child (insertMatrixEdge matrix x y)
    let word := bank i
    let tag := word % 8
    let data := word / 8
    if tag = 1 then .terminal (.deletion (data &&& 2097151) ((data >>> 21) &&& 2097151))
    else
      let x := data % 32
      let y := (data / 32) % 32
      if hx : x < n then
        let v : Fin n := ⟨x,hx⟩
        let why := matrixReasons n matrix v
        if tag = 0 then
          if hy : y < n then .terminal (.high v ⟨y,hy⟩) else .invalid
        else if tag = 2 then .terminal (.shortage v why)
        else if tag = 3 then
          if hy : y < n then .known ⟨v,⟨y,hy⟩,why⟩ (advance x y (data >>> 10)) else .invalid
        else if tag = 4 then .grow v why (advance x n (data >>> 5))
        else if tag = 5 then .named v why (fun w => advance x w.val (growthChild data w.val))
        else if tag = 6 then .branch v why (fun w => advance x w.val (growthChild data w.val))
          (advance x n (growthChild data n))
        else .invalid
      else .invalid

/-- The caller supplies the original adjacency matrix and pivot. They guide the
search only. The correctness theorem also applies to inaccurate hints. -/
def initialMatrixAddress (program : ℕ → ℕ → ℕ) (matrix pivot : ℕ → ℕ) (i j : ℕ) : ℕ :=
  let instruction := program i j
  if instruction = 0 then 0 else
    matrixAddress instruction (insertMatrixEdge (matrix i) (pivot i) j)

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

open SimpleGraph

private def nearEither {V : Type*} (G : SimpleGraph V) (a b x : V) : Prop :=
  x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x

private theorem lift_short_walk {V : Type*} {G H : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (short : p.length ≤ 4)
    (keep : ∀ {x y}, G.Adj x y → nearEither G a b x → H.Adj x y) :
    ∃ q : H.Walk a b, q.length = p.length := by
  cases p with
  | nil => exact ⟨.nil, rfl⟩
  | cons first tail =>
    cases tail with
    | nil => exact ⟨.cons (keep first (Or.inl rfl)) .nil, rfl⟩
    | cons second tail =>
      cases tail with
      | nil =>
        exact ⟨.cons (keep first (Or.inl rfl))
          (.cons (keep second (Or.inr (Or.inr (Or.inl first)))) .nil), rfl⟩
      | cons third tail =>
        cases tail with
        | nil =>
          exact ⟨.cons (keep first (Or.inl rfl))
            (.cons (keep second (Or.inr (Or.inr (Or.inl first))))
            (.cons (keep third.symm (Or.inr (Or.inl rfl))).symm .nil)), rfl⟩
        | cons fourth tail =>
          cases tail with
          | nil =>
            exact ⟨.cons (keep first (Or.inl rfl))
              (.cons (keep second (Or.inr (Or.inr (Or.inl first))))
              (.cons (keep third.symm (Or.inr (Or.inr (Or.inr fourth.symm)))).symm
              (.cons (keep fourth.symm (Or.inr (Or.inl rfl))).symm .nil))), rfl⟩
          | cons fifth tail =>
            simp only [Walk.length_cons] at short
            omega

/-- If the degree quota is met exactly at both endpoints and all their neighbors,
a quota-preserving spanning subgraph preserves every endpoint distance at most four. -/
theorem short_dist_of_quotas {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (sub : H ≤ G) (quota : V → ℕ) (a b : V)
    (lower : ∀ x, quota x ≤ Nat.card (H.neighborSet x))
    (shell : ∀ x, x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x →
      Nat.card (G.neighborSet x) = quota x)
    (reach : G.Reachable a b) (short : G.dist a b ≤ 4) :
    H.Reachable a b ∧ H.dist a b = G.dist a b := by
  obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := lift_short_walk (H := H) p (hp.le.trans short) (by
    intro x y edge hx
    have subset : H.neighborSet x ⊆ G.neighborSet x := fun _ adj => sub adj
    have card : (G.neighborSet x).ncard ≤ (H.neighborSet x).ncard := by
      change Nat.card (G.neighborSet x) ≤ Nat.card (H.neighborSet x)
      exact (shell x hx).le.trans (lower x)
    have eq := Set.eq_of_subset_of_ncard_le subset card
    change y ∈ H.neighborSet x
    rw [eq]
    exact edge)
  exact ⟨q.reachable, le_antisymm ((dist_le q).trans_eq (hq.trans hp))
    (Reachable.dist_anti sub q.reachable)⟩

/-- The graph at distance at most four can be thinned so that its high vertices
are independent, while preserving the distance and the prescribed degree bounds. -/
theorem independent_high_at_short_distance {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (a b : V) (bounded : ∀ x, quota x ≤ 3)
    (feasible : ∀ x, quota x ≤ Nat.card (G.neighborSet x))
    (shell : ∀ x, x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x →
      Nat.card (G.neighborSet x) = quota x)
    (reach : G.Reachable a b) (short : G.dist a b ≤ 4) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x, quota x ≤ Nat.card (H.neighborSet x)) ∧
      H.Reachable a b ∧ H.dist a b = G.dist a b ∧
      ∀ x y, H.Adj x y → 4 ≤ Nat.card (H.neighborSet x) →
        4 ≤ Nat.card (H.neighborSet y) → False := by
  obtain ⟨H, sub, keeps, independent⟩ := independent_high_vertices G quota bounded feasible
  have ⟨joined, distance⟩ := short_dist_of_quotas sub quota a b keeps shell reach short
  exact ⟨H, sub, keeps, joined, distance, independent⟩

end W402Short.EdgeMinimal

namespace W402Short.EdgeMinimal

open SimpleGraph

/-- Remove the instruction that appeals to an induction hypothesis for another graph.
All remaining instructions reason in the graph of the supplied placement. -/
def withoutDeletion {n : ℕ} : GrowthNode n → GrowthNode n
  | .terminal (.deletion _ _) => .invalid
  | item => item

theorem withoutDeletion_ne {n : ℕ} (item : GrowthNode n) (cut marked : ℕ) :
    withoutDeletion item ≠ .terminal (.deletion cut marked) := by
  cases item with
  | terminal leaf => cases leaf <;> simp [withoutDeletion]
  | invalid => simp [withoutDeletion]
  | known step child => simp [withoutDeletion]
  | grow x why child => simp [withoutDeletion]
  | named x why child => simp [withoutDeletion]
  | branch x why child fresh => simp [withoutDeletion]

/-- A checked finite growth tree with no deletion leaves forces a dyadic cycle
without any induction hypothesis on smaller ambient graphs. -/
theorem growth_without_deletion_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (db : ∀ k, EdgeList → ℕ → GrowthNode k) (fuel idx : ℕ)
    (nondeleting : ∀ k edges i cut marked, db k edges i ≠ .terminal (.deletion cut marked))
    (ok : growthOK bound db fuel n idx E = true) : Dyadic G := by
  induction fuel generalizing n xs idx E with
  | zero => simp only [growthOK,Bool.false_eq_true] at ok
  | succ fuel ih =>
    cases item : db n E idx with
    | invalid => simp only [growthOK,item,Bool.false_eq_true] at ok
    | terminal leaf =>
      have term : leafOK n bound E leaf = true := by simpa only [growthOK,item] using ok
      cases leaf with
      | shortage x why =>
        exact omitted_neighbor_forces_cycle G p x floor ordinary atA atB near independent cap why
          (of_decide_eq_true term)
      | deletion cut marked => exact False.elim (nondeleting n E idx cut marked item)
      | high x y => exact False.elim (highEdgeOK_impossible G p independent term)
      | ring x y path => exact closed_sound p path term
    | known step child =>
      rw [growthOK,item] at ok
      obtain ⟨needed,checked⟩ := Bool.and_eq_true_iff.mp ok
      by_contra noCycle
      have extended := forced_named_placement G p step.first step.last floor ordinary atA atB near independent
        cap step.why (of_decide_eq_true needed) noCycle
      exact noCycle (ih (p := extended) (idx := child) checked)
    | grow x why child =>
      rw [growthOK,item] at ok
      obtain ⟨few,checked⟩ := Bool.and_eq_true_iff.mp ok
      apply force_fresh_neighbor G p x floor ordinary atA atB near independent cap why (of_decide_eq_true few)
      intro _ ys extended
      exact ih (p := extended) (idx := child) checked
    | named x why child =>
      rw [growthOK,item] at ok
      obtain ⟨few,checked⟩ := Bool.and_eq_true_iff.mp ok
      have every : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
          growthOK bound db fuel n (child y) ((x.val,y.val)::E) = true := of_decide_eq_true checked
      apply exhaust_named_neighbors G p x floor ordinary atA atB near independent cap why (of_decide_eq_true few)
      intro y possible missing extended
      exact ih (p := extended) (idx := child y) (every y possible missing)
    | branch x why child fresh =>
      rw [growthOK,item] at ok
      obtain ⟨few,both⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨oldOK,freshOK⟩ := Bool.and_eq_true_iff.mp both
      have every : ∀ y ∈ possibleNeighbors n E x why, ¬ (patternGraph n E).Adj x y →
          growthOK bound db fuel n (child y) ((x.val,y.val)::E) = true := of_decide_eq_true oldOK
      have grow : n < bound → growthOK bound db fuel (n+1) fresh ((x.val,n)::E) = true := of_decide_eq_true freshOK
      apply cover_neighbor_cases G p x floor ordinary atA atB near independent cap why (of_decide_eq_true few)
      · intro y possible missing extended
        exact ih (p := extended) (idx := child y) (every y possible missing)
      · intro room ys extended
        exact ih (p := extended) (idx := fresh) (grow room)

end W402Short.EdgeMinimal

namespace Erdos64ShortCycles

open SimpleGraph

def directMatrixGrowthGuard (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel bound i j k : ℕ) (E : EdgeList) : Bool :=
  W402Short.EdgeMinimal.growthOK bound
    (fun n edges i => W402Short.EdgeMinimal.withoutDeletion (W402Short.EdgeMinimal.decodeMatrixGrowth bank n edges i))
    fuel k (program i j) E

theorem directMatrixGrowthGuard_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k bound i j : ℕ} {E : EdgeList} (p : Placement G a b xs k E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (ok : directMatrixGrowthGuard program bank fuel bound i j k E = true) : Dyadic G := by
  let q : W402Short.Placement G a b xs k E := ⟨p.size,p.distinct,p.pair,p.edges_hold⟩
  exact W402Short.EdgeMinimal.growth_without_deletion_sound G q floor ordinary atA atB near independent cap
    (fun n edges address => W402Short.EdgeMinimal.withoutDeletion
      (W402Short.EdgeMinimal.decodeMatrixGrowth bank n edges address)) fuel (program i j)
    (fun _ _ _ => W402Short.EdgeMinimal.withoutDeletion_ne _) ok

theorem direct_matrix_growth_search_conclude {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (reachable : G.Reachable a b) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => directMatrixGrowthGuard program bank fuel bound row j k E || localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := reachable.exists_path_of_dist
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  rcases Bool.or_eq_true_iff.mp pass with removed | pass
  · exact none (directMatrixGrowthGuard_sound G state floor ordinary atA atB near independent cap program bank fuel removed)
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

end Erdos64ShortCycles

namespace Erdos64ShortCycles

open SimpleGraph

private theorem card_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : Nat.card (G.neighborSet x) = G.degree x := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- A direct distance-two, three or four search may use independent high vertices.
It only needs reachability of the two marks in its chosen spanning subgraph. -/
theorem original_short_case {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d : ℕ} (connected : G.Connected) (distance : G.dist a b = d)
    (short : d ≤ 4)
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ x, G.Adj a x ∨ G.Adj b x → G.degree x = 3)
    (hard : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.Reachable a b → K.dist a b = d → (∀ x, 2 ≤ K.degree x) →
      (∀ x, x ≠ a → x ≠ b → 3 ≤ K.degree x) → K.degree a ≤ 2 → K.degree b ≤ 2 →
      (∀ x, K.Adj a x ∨ K.Adj b x → K.degree x = 3) →
      (∀ x y, K.Adj x y → 4 ≤ K.degree x → 4 ≤ K.degree y → False) → Dyadic K) :
    Dyadic G := by
  classical
  let quota (x : V) := if x = a ∨ x = b then 2 else 3
  have bounded (x : V) : quota x ≤ 3 := by dsimp [quota]; split <;> decide
  have feasible (x : V) : quota x ≤ Nat.card (G.neighborSet x) := by
    rw [card_degree]
    by_cases mark : x = a ∨ x = b
    · simpa only [quota, if_pos mark] using floor x
    · have ha : x ≠ a := fun eq => mark (Or.inl eq)
      have hb : x ≠ b := fun eq => mark (Or.inr eq)
      simpa only [quota, if_neg mark] using ordinary x ha hb
  have shell (x : V) (around : x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x) :
      Nat.card (G.neighborSet x) = quota x := by
    rw [card_degree]
    by_cases mark : x = a ∨ x = b
    · rw [show quota x = 2 by exact if_pos mark]
      rcases mark with rfl | rfl
      · exact le_antisymm atA (floor a)
      · exact le_antisymm atB (floor b)
    · rw [show quota x = 3 by exact if_neg mark]
      rcases around with ha | hb | edge
      · exact (mark (Or.inl ha)).elim
      · exact (mark (Or.inr hb)).elim
      · exact near x edge
  obtain ⟨K, sub, keeps, joined, same, independent⟩ :=
    W402Short.EdgeMinimal.independent_high_at_short_distance G quota a b bounded feasible shell
      (connected a b) (distance.le.trans short)
  have minK (x : V) : quota x ≤ K.degree x := by simpa only [card_degree] using keeps x
  have lowK (x : V) : 2 ≤ K.degree x := by
    apply le_trans _ (minK x)
    dsimp [quota]
    split <;> decide
  have outsideK (x : V) (ha : x ≠ a) (hb : x ≠ b) : 3 ≤ K.degree x := by
    simpa only [quota, if_neg (not_or.mpr ⟨ha,hb⟩)] using minK x
  have smallerDegree (x : V) : K.degree x ≤ G.degree x := degree_le_of_le sub
  have nearK (x : V) (edge : K.Adj a x ∨ K.Adj b x) : K.degree x = 3 := by
    have upper := near x (edge.imp (fun e => sub e) (fun e => sub e))
    have ha : x ≠ a := by
      intro eq
      rw [eq] at upper
      omega
    have hb : x ≠ b := by
      intro eq
      rw [eq] at upper
      omega
    exact le_antisymm ((smallerDegree x).trans_eq upper) (outsideK x ha hb)
  obtain ⟨k, hk, ring⟩ := hard K joined (same.trans distance) lowK outsideK
    ((smallerDegree a).trans atA) ((smallerDegree b).trans atB) nearK
    (by simpa only [card_degree] using independent)
  exact ⟨k, hk, ring.mono_right sub⟩

end Erdos64ShortCycles

namespace Erdos64ShortCycles.DirectDistance4

open SimpleGraph

private def blockLengthChunk (i : ℕ) : ℕ :=
  if 2 ≤ i then 0 else
    if i < 1 then
      0xb58ae274e4a2a6743260746e602e365300000000000023b02e770ade68e2c6d5a39593ed5c00000003138078c12421345438f91a4a12e8c8dc00000000000048de9173ae63aee497aafad6112d70000130b9855e255421d4a3a3292e403f1f85035200000000bc7104e868a0f891b2050e8dffc0f9620000000027244a76f614a9a839c05b07090b90b7c000000001b8c768c3a1b354036181c41483a1c6280000000032a03cee9bed92e7b82e467446c62c3902e1245828d4e4e97146d5958d8281f9cb963962e96834a1e4caaf02c1640b6a77b62200cc611763bd000064d1956bb6d930a34546c0534f88d71f373a90000cd8ac9c906d4b8dc9a51551e90c5059488b928107caa24104451993e0871d8fd6e91c7451d97280000e92c761d318db1d7e4842c6b89ab51e7032c800092ac4c4290c0703c37108a526a8270987e1d90000000136f27a966c386a3a4315734d4f0a793f0000000005986c33561487188c11cb58d57186cc2000000002e138e940b8d8d8f1743c99113179e3e40000000098334b482e57617c8ee2d58759af6051800000000af1b43cc94b4bade3e6a82c83a48485d0000000025900a49cdcbc64bcd8c169825a75719a000028aea0f0983838110995478597b0dcb6161249d47f0644912c190c846228e71f8f63b5128327aa0001ae3db117c2271c0652683a32e47401009a83200010278399489e4a390a99c9f8fbace2a17046a40001ece6ad6d42938c8612e8de794c8785a3654c80009f335fe8a3c99cae1a202719a3f2c280725f9000048519cc6e243fa989aa36350c4c53c2be70f200000003838fc47d8eacf5edc288d4d1010a41a6000046c7e211d8e0929a433a4be5d36a15127f1dc8000000085336b19319c4259b972e622304e60a5800009a40b60825e3206c3e49470c1789459a5e71200008274230fce41d16a3c3e5e4f1b96524611ae40003619103279ad3438258383450233354ec22bc800000009b568662aa4f50171d41507e76396f47800003a19174f4ce2c16850ee64085788884a691d200009e553b05834190e97c303c1689cbcb867db2400046cd4785b35834120c91128a18d37a4297a948000000094ad95d6a41e41757e381c2c1c1c417380000ce92a54b05e1e0fc9435201494a885603839200009c6a5a2898712c99c4b0553c1f884171f07240001c120915a998e282189e4ae884228e191db1c80005a2f42ead90c40fc6b5e1a8ba75379a4cb4690000f29b49eb94ec09b50a8b259b4ecce0b0704520000c8821abe169486260b74a0438a8c48516906400027156a5188dc901b3ba0d3e868b108484e24480000e90c7e65349c0b4252b08c5a6b45d6862bf900000001ee34283a66790478d4cfb25e347e2c5d000000001a864bd45c060b8e1408505d9c2ffa332000000006db3a132919698aa2f41c98c0b94a2ac40000399c92efb168bc70341ebdea540c1b9f2b2d9962ef874aed59fa4d09e7a8fe9ebd6f9916e3a134000396483c369e67f6dc89b671791416522342f240000ad9427a796d9e1644379f1adc4c6156e37ac80001310cea27198fc62bc5449a79cd5044953279cc1f4d79f71d0403f0bc1015c2aa067521e0f0fb400025ac550a20cb2d5c988522012098923b20ad6400049184815920d40791e92c6c1c1a874428a5cc80000000a6a7853c9f1661b0cd58521c6230472d800000000e6dbbc363cb84e3a502e36363c5d0f270000000008898bcf1f260cd2d20b95d85f23b8b56000000003297be9a139ab5bfe20d9c20268b8d8fc00000000421d2e3a50b8624b4959192f3e4a8080800009a935d4b25a3303c260e0e04426551e165ed200006e5b0b090ea7f0c924961919108b47b61e8a40003fe8354ff627bcd0a2b269f1d58badc6e57b480003823daeab749acfcce92a5d75254dd59c94f9000171c8a81ae9e07090da1831988f4d10a86cc7200000001eb445c7506485871856a34a2729b072e00003ded7245dbc0ba18131e092a74bcea1b3460c80009597d45c45b22c805a5cc0152562f1d45b0990001845e6d1a0945d929caa29a215fc964fb2a9f2000364e13cb724ab43ea98724f2c1551c43549624000154ae8737301e66f7d344b48f67eaec6614548000531b9607f782a8aec542c1a52b27f3fdff429000000013b0f5340e4ecd0a0813168c96ebf88a1000000001756599987dd67a6192e1347cdddd82ce00000000536036c5cda141571eb4b68f91208b0e400001b978aa470b0c8be2e4b274e49343c312aa4900005046a24641f22238c7e0168d0703e320604b24c1406183a050a03c0fc4c158942c077204a93f68000575e34355b20d0b86f3190c38191c176e18a480004dae128a25f9c82e2d14e7c34526537154ec900008a5bace50994e7c5e6b8caa68bc7d6c2f4bf20000eece4f37cff30240fcd280141a4344e4f1b240000f4e2543d98d72b58e0e0ba61229ac8044414800057cb1d93fbcf1cf2734c10cb65c5b078282290000ae66264f6506427219bcfa1441e1f2991879200011afd8eda9711051b71442a1f915666d88b164000545b44531b3d3adc88e405c5f280602e2426c8000000066a1296a6f293b393f5d8b92507c686e8368f81d08c458da530d071a6ec844c26044258854000000013575862d59cf445ce10da9e5ec74a0c2000000000e909dbdae3add644f45c9681d2ac80cc000000001b4e8035191d88a4a55da1254f8d6286800000001252262a854445104308ec90740843e9b0000000039c7531407dd26971f1fe1e2975e9f8ca0000000035971d26abaaac39070e19999d9cadd5c000000002249b21b475baccab73b873559173f3f8000000000000799ca7f83063d2a1a38309142faae00000000fa3e28607090b955ba00c98e3a619eba00003c1e4e8b1cd28f5070e7116a61f14448501a4800041ba5c0de23de12242221688869ba0e0ca56900000000c0d11cf9bd01d3617322a6cbf664a12f000000003d978e605529ce56a88e5c0da91baeeca00001c06e4a2b0c4d2745d2dc969b50c69bd214bc8000a92515a956b2903c413a9f8701c16070384190000a36c4bd2b262d998c46e6aab5dc879c1488f20000e288180ac3a561a9898ab7750fd127b57cf240000000251b2334476e272928c987898a8a371f400000c050ee1e38958d56d0d09c6a16223697ce590000a3c01f4a67c28960ae8c3eaed642f1aa5c1f2000000018d1140e1bda67e1870a4e9ad689961d200002f168dd9f6f502602f9e0ec4c0f920382423480001e98c5837200c07a512ea250eb993b7ee4c49000000015e84e5970a48d26ad701ae36463ee2e100000f4c7110a0a65736305a94d8dd9664de7929640000000692037411ed3afe0acc034bc99ac3032c000000001721717f1f405362732d4a768b7da3ba800004c273717ce922244d1191d93cc88f0f0643b200000001f9487104d5187980f5db09e5647d154e0000000000003cbfc2d3ff04cda96ccb0e85a7103800000007051182b303c49525c56851f445d4c79800005e2b194b0635c218e9200d964f13d0b89d7f2000000028cc9464e09407549d10544d8d85cf6160000130eec96d5c156240f940aa49239e0d02f27480000f9049e4f34948322f1d134c29333a0d79379
    else
      0x2ba2e61687e1e0a42c0ec9a9fc9792a82b36d0442bbb51400032b8d59ac968d8a3d5685447e36168d8343aa40002e9b4c29469e28c689441dac9663359acc7e480004ab387499760e9343aae6fe211a50539b2a090000f08a61642e96897c7c8968cc2b50860355a32000172b6493fec50788acdd7216935484ac67a5a6aae6192ad9926ea0263182458f6cc46ef5a246750000d6ed75aadad475e51792bd0dcad89a8d6ed590000ab47394b05416b0a5b4db83acd8e874ba2d32000168948ea14ca285b1c8cd0876111264d5112a400010da93e86ab10adc96450d4faca4a28a9c29c80007c1286c6f37c6b0b0f813c2ea244c344ff2290000516e9e92d3487b30a430401f4f4567130a1520001b83f761f03c49259ed16db96ef05a6a1a24a40003fdf03f229118d1389855770dad07ceeb478c8000a185030279a2513433435df88cd6f9c19b3690000268cd85e8524939c4c2c253b426f6b73266f20001249d589b056277723850c078cfdd74e452a640005c190dc85c317717613ba8aa250114fe3e2f480002aaf16110549b4ca930ea049869632415e4c9000000008d256b67ccdcae3c7f1b255c788484ff000000000fd28ccdda10c7976aa3b9ab57130d5320000000038c2a820182320363239a6221b8ba88b4000000001a1ea51c373b71861e2f3d465a5e948680000fb34a2da2643c2113f10299a8de51422c8ed20000000306e9a61a25a36da56cda5f85b9e15192000000002aaac5d197d198ba69bcf52a922a9145400000000a586d655769472e2443b265bb6982e76800000001aa71577c60b0d38b6b1860b29709289b000000002f931aaf281752d5c7d025cdc84fd357a00000000179a9b24970c192a2fdb0b9f4831a238400000000ca7d2315192750c0738f4a2a4381ec75800000000a036490ac2a8cb08f42a3672d2f6545d00000c61617114cac92c1585c594dbca36d1ce2e640002467c302826c80b324940b09618964361b1ac800017271c4221405c361d152cce706141c9e0f2900018b39160e60e192504c973baae4c540c9194f2000000005509112a394d22a0f87c714599c5308200000c48e6f51a7a30712f1a86240231acc6b01f480002727c6094802ad5842339b8ec71779dcde88900000000f8a050f2bae0fee03b4d1b563a4428350000000016e50e9397104b9ce026fc9b4c68f6962000000002fc6bdc818aa446fca0e9093b38f8f26c000032880d43855c783a7a1f25d54262027d1ef59000000012ca328a2ce8eb302e98add43e580948b0000000024e910a490458f8f0f109c939488944720000000012362d58326b189697c90b96c0aff368400000000f0559328365c3f40614e89c4f89eb1a8800000000aab88d2afcf23e5e42765ed9078a3c5900000601d0d884c29b1707c6e512296510f83a4ee400028a70bf8c9f51c8e0f8932c2175d6858e96b480009a20506de342255042244ec702346a956c82900000000bdb168ac8a403ce0f23cccc4e4eede7d0000000005959c9e33a7c7cccde707cde1ea15236000000004cc21ba7a59e9ca496a824a38b1624264000043aec2c7c169acdfa21307cf4d53617d625a900000000f92488446a7c4a92aeec7840689ae249000008ea629ac5105838b654110499f8bcf73f20e400000004ae4d42f2d134d3c0f1396b58d959c564000018a545e7f34ca9f128373b4728d2c2605059900006d3b16838493e96c8424312ea06b21197563200000000fa5ec52cb09cdd5e61d6ae05ddd54962000000000d9a8f242fd47fc58a0d17a7528b9fa9c00000000671c41511a1a291e31543287547e3145800000000a4caee523e6eb0dcb6fcdf1c5a9e283100000000071991921b5acc8d50e3d3d75b871116a00000000182b549bae870e1995263a14321d36a4c000000002e3c8e31411b27282c2d3919324e7582800002331890c416110b42c1a12975fca8a48dd43200000000c0b484e57d7df5eb29d9e3479deec17200000000402db8c9993033a44c18ecdaeca248a7c00009093994432f1bd3c7958088b69163930283e9000000005a84df0e6e5108d75aeebeedb8aed1830000000006588f0f470dc953e05d501217a7b30fa00000000398e159f429bb4b08a9b980b8c93a90ec00000000413c3a48b083191f353f52734aa766c18

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthChunk (i/128) >>> (163*(i%128))) &&& 11692013098647223345629478661730264157247460343807

private def blockStartChunk (i : ℕ) : ℕ :=
  if 2 ≤ i then 0 else
    if i < 1 then
      0x835f105ab6093bc0eb08118f00e15fea33f9287e746f724de67bbbdef76936e8ff9cd363952d71db8e254dc2d4b7e646f1fadd051b770b63456adb4d3591a22d33bfd66350ca8699174b1c8f6290cc35d582d82ffe75ef60bc76173c7ae1815b568b49dd644e2bed256716aa35950f729bac52d8ea432d45d227f734d3e097659285e245ff471a68c3f914dca234d43db68629d0a13a0f39411368099cf7e51e2ea3b4f274edce3d81bd2435e7869544cd0918d7530a9c5fae4bc439717d2d67258408aa9514bbc27da24dbb497eb925092356e43c6482f00ffdf1eb4a3c04074830e2fa1bb9235c3469368cc811913e30abc5ae90ac641470a26fa4497608bff102821e53c3a1e06d900cb42180fc2bc804f2d091700f4381afe82ffc0517008e500fc381ac0025e8036bc032c80000
    else
      0x3469de8cbacfaf79b6572f50e51c5c86e58d943121ee138bc0cdf7f59af7b1de2debb12973ce2e20ddb811b596568852cac058cfdb0b535fe72bd6c575d4ad9b95925aaecbd55f1a9c9752162a1cc53d2ea70bb4bd029473d21d0a33ab4544a8713505c3a00653e3f679984eba19c78937b266bfe4d0109956d3123e5c8d4afe19537328dae4f6dc96f4924c1224ba4198c7a788e72d1b45633eac63bf8bd9d167662aa9c515d896e7110421e4e4351985c230a34a128941f57

private def blockStart (i : ℕ) : ℕ :=
  (blockStartChunk (i/128) >>> (19*(i%128))) &&& 524287

private def rowWords (i : ℕ) : ℕ :=
  if 26 ≤ i then 0 else
    if i < 13 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            0x8a00000f68200010a3088107ba1003d60d831e2000025973cc00097173d8d3c0025c5e0801e905cf300025214ca7520000249000025458d0c002545ee8400f382000049c274ea0000255cf300024c5cf634f00093178200794173cc00092866799754e4c431a1800488cddd44e7980012ae7b1a78004ab9e60004aba777d2844c000296a410004ab2d3bbea53845cffc000a594dcfcc000a594dcfcc000a594dcf6373c00295cf99c0012b4d4eefb10f0400fac8d0a20000254000095750d1a400004acf0400faeeae6a1a1942230000ad8000da00008d98336eae6a1a29a6eed1a2745e5152a17b4800004eb1a060014b3dd0801f5d42f6a6500c00296a1f32a1789a553650a000046d9891362453a4c48c11b322000368000ea324ea0a642b5020000fac6b0007d8eee056482204340bbb815d2140006d84000711460868177702ba4400004ab1a18004a8001b40007640000951470d02eee057c931a18004ac0006d10d02eee06057c88000da310d02eee0564fc851c9a280a80001d4b2311a12040001ec4393832311a520915c9696504d290a308400fb661c9696504d39131a0c00276854cc392d2ca09a08954c55330e4b4b2826860625335a5941342ba4080003eb1ac001f5bbad2ca09a15f2095e01381ce02a00007538100007b1687250500007910e4a14440011b1848002350c7b9689cf180013b000012b0a58f7224a808f724c244d856a054772bd05020008583e80021650cfeee56c8400008d8ca433fbb95d2264ea028b3b213920433b21593b2048dc19d90ac9e904e1dfdc19d90ac9c44284bc3bfb833b215939888728e5e1dfdc19d90ac9d44a51cbc3bfb833b21593a8a74c000056d4e1472f0efee0cec8564ea3282a5002d401e827c7a54c80200066606701a09f1e9532017c05696504f8f4ab90131ac001ef05e0545a59413e3d2ae4098d6000f6820001ed0460982000080410001d90640e70800021e10001d70780000469c4c6830009e70000095146a53260c002699c0032cfd6547a00000a57c0600029593060013b38006500000a5a6b2a3d970638007d5bd8e001f56cc00368a349d28c9800029698d6000faf16f469249b194d6ce3800a56cd6c83800a56cd6c83800a56be135b26e0029573638007da5b7a34926990d14400004ab1a18004acaa34d294f0000296a63d8003ecc57954684a537c36000295f018000a500000a57c06000295f06346c00295906000faf80c000528de6de551a3344c142a991a1868400008d7c300011af831bb0008d7c300011a372f246860c8800011a00008d63460011a00008d5532f246861490000e909655058c7b0007d63868265242000046b1a30008d63d8003eb9792868265a4531a30008d0000fb4d3512f250d04cbc931ec001f5c3413b32b213119d4080003c88000ea31cb3a820000fc8000e630000429868267242800011a21a099c91482000957da08682676480007256765d029bbbb9b3b2b2093650108483365643624080003f8b1ac001fc40003dc2d9590d8904c68c0023610f0c6c484432230008d8c0032cf91f0f0c6cc880000957c180009564460011b18006500002565547c3c31b52529e000052cf80c00052cb64a38c004a800023668bcaa8f878636e529b1b860014ac68180052be0c68d80052b1a060014ab6b251ce002558d180046b1a060014ac39579551f0f0c6c230945c003ec1b17000fac88c00236cc47c3c32c9b722236836d0286836d0501000857f0efed06cc8540400215cc43bfb41b5226358003c891b21b6814c7b0007e59b21b682000085634c002158f6000fad90db42634c002140003ed34cbb21b1228f33b21b12040001f57776676436a4147ce94028000dad6964e89010000ea19d956964ea9025c777067655a593a110507e000eb1ddc19d956964e844284bbbb833b2ad2c9d18883f50043d3524fc9009ad2ca6a49fd202933b2ad2ca6a49f88814d8eee8cecab4b29a927ea208000215ae6000858eee8cecab4b29a927ea214932eeee8cecab4b29a927ee2280000953472eeee8cecab4b29a927f22535c0c0014b0400085a8bb5a397777467655a594d493fb1422600014b08b5c6c0014b1400085844c0002961130000a584ceb5a397777467655a594d493fd1
          else
            if i < 2 then
              0xa33a0000a54a100010cd5010008515aa736331365184e5e00014b0928000528000052ca0002161250000a58496c51800a584940002961250000a5908004188e539b1989b3467400014b54040021554d39b1989d2a5b06002167736331364139f80010ae7ad9b0010b3b9b1989b215010008544ee6c6626c8a73f0002157b39b1989b20800021543c3339b1989f21000042ce7e00042a97968786673633133114600021696ea25e5a1e199cd8cc4d44a300010a0000276000013aef2eaa25e5a1e199cd8cc4e450000052800012b4067e75e5d544bcb43c3339b1989e8d329b1989b20a5cca6c6626c84f835de0008d7c1ae5b3f0011b16ca6c6626c896012d8c0038422000161406c0e025b9800751c6864d025b9800758eeecd0c8c82a6c77766864642000046be180008d6d7776686464400008d800011b2a5ddd9a19292000046c64f8780009d7c300011b2a5ddd9a19294b6006002b60001d40019454bbbb3432530e405011686740240a0ece8d0ce814828100042a2433e3b3a3433a0088509897867c7674686740511040b8a14040003bc2b63000ef0c50a04e7e000438f0b63000ed0c83028504e7ad9b0010a2b60c004288000eb0ad83001070acc1b4684e7e0004188000418ad8c003a424000042894938368644e7ad9b001022b60c004088000ea00004aad830010a292524e0da292946135b3c6002961250000a594e115b3c6002965b060021400021672000eaf1716f49292706d0229461373d6cfd800a5849cf5c000a594e1173d6cfd800a573c3000295cf5b3600215cfc0008573c3000295e8003ab8e65c5bd24a49c1b418ce8600042c16ce001d5d4a49c1b426d220001d485b0600215eb4336825b180075000085108d0cc4850000ea00010ab60c00428846866245456ce001d6220010af74b08d0ccc9396ce001d568664d2414341d68280800428f83683a24260b4a0220665ad020000fa3b3a332d320a6f08ece8ccb54850000235cc49c23b3a332d08895665a4d24087776665a4da41442bbbb332d26f21273328192401413524cca06690092561513524cca06444047016558544d493328193102900000f2821d9cd9561513524cca065c41000041c2205d9cd9561513524cca066442a73cc000951a1a4006d618176736558544d49332819911000012a00004ab9e600049880001262c8c20012ad200369a68176736558544d49332819b124c9400012ae9180012b2400025675a68176736558544d49332819b10000052ca7800014b29b9f980014b38000255d33000256680004aca7800014a7da14d02ece6cab0a89a92665033a34e78600052ba460004ad6f69a05d9cd9561513524cca06745538000255d33000256680004abb5c544a49c340b988aa529270d02e6d1c8a000025662a7a6949386817368312000013a00004ab22840027400004eabaa7a69493868173685155220002559336ea9e9a524e1a05cda1c69c39a068200008573f000214434239a03214e10d08e680c8800009573cc0009510d08e680c94e78600052d08000858ab886847340a5089800052c22e79e00052c22600014b180008583ceb886847340e6646ca04f6ec6da0a6ec6da14500011b18600023652d28ec6cc8a408004ac9e48004a89694763664800011b27920012b5236d2d28ec6d4a480008d9020012af92400052be4900014af99b6d2d28ec6dcd158ce801468ac674010003282024d4c2b19640200036958544d4c2b19e405506c0c8cac2b0a89a98563262040001f3058d6000f9820001f9063bb2b0ac2a26a6158ca8827c300011309831ac001f10740a048169dd958561513530ac654427c18dd8004442c68c0022210000f78200008d858d18004460b1a300089c15b77656158544d4c2b195113e180008f10000478b1ac001f400011909000008d000044a0a77656158544d4c2b195127c18dd800468b1a30008d10000fa00008d8c98dc60013cb1a30008d63460011182adddd958561513530ac65c52a500002b69f00c00056cf8e00022c6220008a869c504004d32e65dbbbb2b0ac2a26a6158cc8ca940000ad9f1c00046d38a08009d997796eeecac2b0a89a985633633e0c6ec002358d18004680007d000046b1a30008d4eecac2b0a898563262529e000052d51100046be5c3bb2b0ac2a26158ca8a53c0000a500000a500000a57c060002940000296220008da44d598d6000fb1827550a0000fa00008d63460011ab4eaa200002540003e800023663460011a9d54aa220008da5c75500000528000052d110004680000528000052ccf75d9f0c00046cc6b0007da4b4a13e0c6ec002358d18004680007d63460011ac68c002352d289f1c00046c410011a98b4a4f931bb0008d98d90e0023676f2e168950531a003e8bd4c6800fa2929427c180009580003eb1a30008d5a4a5100007d98919420000fb00002354aca231226358003e800012a6565118928c98000296a78b8b7959446a5468502a985a141000042c00010a00010a61a0da0907ba800dad75001b5c4006dac6b0984814c4cd4028000daacac1992020001d48b330acac19d2040003ac5ddd599856560cc441000042c21a11ddd599856560cd4420ac9c7c900103001a9895938fd2004b400b0202acf8f4d4c4ac9c7c44012a02d002ff02d3530f8f4d4c4ac9c7d44020404859584d4c3e3d35312b271f91010000ef83100626159584d4c3e3d35312b271fd1020000f782d0283bb83130acac26a61f1e9a9895938f8420
            else
              0x8000daa0200068f8060807808000d1d00a13802bc4022401c096c18008441880000da202001742013c0382d038204006cf015c060020f05a06ec2000046c2000089416b8c0011283020036680ae03001068200008dd8800011ad7060009b16041e4006d705dc800011ad7060009910000132200002756c030013af20036800009d5ba54e980000ad96c030013a2d7018002a94000085a60dd2800009d6b96c03c0056ad801800ad96c00c0056d0aeadb674c000056d2d830010ab6006002b5c574b3b00002365b00c004ed7652aa700008d9810009d97ee9db4000014a000014a000014ab600c0052ce00011b3020013a000014b47cdba7626800021485d54800004e800042c36ceba9d3000015b35c06000ad800004ea66e4db3ab337e00ad300c9f802b4c0317e00ad300b1f802b4c02b7e00ad300ad4cc3612535c60008d5c0600216d0ea151200046b743a880000956b8600095890002375554c3924d70300052d6f2aaa61d935c06000ad96c00c0056c00010a000ca2f2aaa61d9a5c06002174328400008d9e4006f1015d865100002340000955b018009579001bbc06d4d4431252e030010b9ed426b980020a1500001d40019420282aa1a605f10090800011a00008d6b8c0011a00008d3312902f88148a240008da95a9a59894817c401129100023632c00013b19600009d8ebca9a59894817c403151200046800009d000013aba19b79534b312902f880e354dba1796f554b2f290ef88051230877c454028a4284bc9c3be22a014088a6ca59793877c454028312a71524028241000042c00010a61e114900a290a30a00046d464bca43c2292014088a240008d84700009584700009585a997948784524028312a30a00046800012a00004acbcb7a997948784524028714903c800d9a03702e608000207056c180081c179001b2c04000215066142380004b8f0b60c0040a0b5c30004a4321e0c18a115b318009515b01800951000080c16b96c1e0024e15b0180093856c060025a159a4528470000931000024c56c180080416b860009500002550000095148a8456cc60024456c0600244400021e16b96c1e002556c060025400002956c060025464d26d0898000512909600012ccd90c0012ad9489ba94e115b3c600296535b30600296135b31800926535b30600296536b96cc7800a56cd6c1e0025c6969137684b0000959ae06000a56c8600095953489a4a0000856b96c1e002556c060025485b01800958983512d830010ad70c0012a00004a800012a2960f4a0000856b96c1e002556c06002540000955b018009516f6d4b06ca54a000056d36630004acc1000958dcab7b6a583a6841a6e8a11c0002569c5654508e00012a00004ac00004a9a559d2844c0002965b060021400009514ab3a96c18008581d288269d68a84a54d3a24b88eaa0a807550a00004689793752458d7060009d800011b063f802e8a493756f2813e4a3260000a5a640002766cc30004ecc10011adb6f4926eade5026228c980002940000296640002740000295ae06000a56cc30004ecc10011b4b6f4926eade50262346580002766b830004eca924e11d5bca04c449c073f00535805afc014d60163f005358056fc014d60153f0053580737b632ac1a940988825b0c003fc3e000069604604f20034902b798007e8471c9413c800d1c0ade6001f61a39284d70c0012a3400007c86609772d135cb60f001262b603001262b618007b856c060024a159a49772249ae18002444000091140000f50800012a2de925dc9935cb60f0012cad80c004b2000014ab6180079856c060025464dbd24bb953422600014b4d90c0012ad96f492ee49b4a538456cf1800a594d6cc1800a594d6cc1800a594dae5b31e00295b35b0780095a5b7a497724da6216c3000fae32ee4b248800009514b2ee4b2c9400004aad86001f45b52cbb92cd2952800015b530400255d72ada965dc9679a12ee4b29ac89665dc8e8914d5014080003eb5d8001f4baa06826043c23aa03214d760007da709387847540a44d70c0012a0001f5ae1800255ae1800255a69a4e1e11d5039200002566bb0003e800012a00004a8b9a693878475401135c30004a800005280007d6b86000956b8600095197734d270f08ea8063538878475403aa426b8c0011ad71800235a6561e11d500eb91400008d0000468a795878475403a112000013ad71800235ae3000468b8a795878475403a31466a0000ada748c9aef300056ce9193e0d77f8002b6748c9aef300056d1e65c53cac3c23aa01d28c84e00a330083631d0121b4309b18b20543766f68613631e412d818008e703b37b4309b18f215120036ae218008d9f645d9bda184d8c444400004abe0c0004ac4800dab88600234000095b22ecded0c26c62224e2ecded0c2806c622214651d9bda18500d8c4c452e3b37b430ab1b1888820000855b060021643c2bb37b430ab1b18a884b0089301781c09c1e080002156c0c0046cc000307808c29710c0046a2c62891a314ad18a9d3000015b000012b2e218008db18b52d9428400008d5b030011a00008d72e51a2aa210008d5caaa8972864a5b00c004ec420011b2a25ca0922fc0140a0183f00502805cfc0140a016bf005028058fc0140a015bf005028054fc0140a01d0ad8d0b06c6a502210e52504a1a154890a5a9686855264509a8170a0102e766f132410000428b9f8001030b9eb66c0040c2e7e00043c2370d0aecde2748400010620001010ad8300101080004342a5e1a15d9bc4f91000042b9f80010e2e7ad9b0010e2e7e00042c2aaa9e5e1a15d9bc4cc4
        else
          if i < 4 then
            0x39e180014a000014b3a630002775bcec9a63342230000ad800004eb4400da2e2de764d329a8cec9b3a6324e78c0009d84ec9ad26325424d7d309136261de854984c3b24400004ad000042b4400dae353309876c945054139ec0008b161b5054273d80011220000891cb3083a20000255cf180013b000042b154cc2092400004ab9e300027400004ec00010aae2a66105940001f486621504914e190742a8a000235965a19049105b7802ed80bd6de00bb602e5b7802ed80a56de00bb602ce4c8b258c82980c541000042b4400dac462a1400010ad10036a9531d15814b50278400e382a0f1000faeae6e496482a1e10038a0800040c2f1000fb61e0dcdc92e90a0000fa432f0f06e6e497c880000950000fb86925e1e0dcdc92c44a000013a000ca2da925e1e0dcdc92cc54a7800014b5405b524bc3c1b9b925a328a800009568801b646925e1e0dcdc92cecc480003ecd30f06eee6e497c8500007d00004699387837773724b111400008d00065149270f06eee6e49662557372704b64141000215d61e19ddcdc12cd8442634b4136240a6eeec96826d482410d0aeeec96826c2214fb190d0aeeec96826c6227b0d0aeeec968c826c621196868577764b4641365115503554f2d0d0aeeec968c826d224701240c981000079c1f0982108001928118510400478b6c628b2208008d1b18a4f80c00052c00010b4b318a7c060002940000294000214000029600000a539519b4db2b19a5000009db7b792b18c80000295f00c00056d15b7802eb4400dab42f6f25632998076a13e0c0004acd92677a27c1800095000025692677a40000275f018000a580003e8000235a2006d61933bd000009d7c0600029400002940003ec00008d68801b4e5c99d9315b7802c580c16de00b1602f5b7802c58098677593b6429a2006f15b6750400010b05b7802c380b4400dae1a159c90a6395868567645000012aeaaa2561a159f928d0a04e5b7802ecc2d0a080002144341b41211c0c7804a000069417808000d183000328665020001d584a6d66d040001022956005d308dacc4840003a800042a192846d666455110008585a5a392846d66e4a831091700858b92846d664ba445b599309049908dacc98c85498846d664ca4453540436c89ba04dd99134904a15d9913590a4ab002e9948576644da454f9290aecc89b49000009d000013af8180009d9290aecc89b49f00c00056d000012a000ca25215d991369a3b5008f9da80971a0ef40880eed076482a020010cb2c0bbb41db2100002368080042d988177683ba4400004ac00010af353473102eed076225077684b3b641298848b804288277684b3ba428a9884cb8042c200021632904eed09677c892a188e5d58b0408c4728ac582049a150c9200ac2204af002fe0a59a150c92010001b2100035e0a546006bc14af002fa0b342a1924040006b856c188e5c5635a0ad8950c472fab1ad052c188e5d58bd8266cca040006a856c188e5c563560ad8950c472fab1ab052c188e5d58bc82dd59b412d8950c472fab1a9052a30035208c4728ac5dc1e0002ee0a8c23ab31212d8311ca0c564a60be0b60c472b31592982e83dc00094c16c1ee7800253052a03004688000234448c23ab33225b062397158da0006d441ee6a98b48c472bff592882883dcd531697fc025105267e4611d59a925b12a188e5f5636a546006d4441ee6a58b50c472bff592782883dcd4b16a7fc024f0427e4611d59a92d8311cb8ac6d000368000052a20f7354c5a462395ffac9341441ee6a98b4bfe01268218f3f2308eacdcd39b07ad8311ca3f1594ae6be0b60c4728fc5652cd93f2308eacc6dca334aa8180296337360f5b12a188e5bfeaca58cdcd7c16c4a862396ffab296334aa8180296336b92aa6600a5a69f9184756636e65b12a188e5f5636a546006d108eacc54c84b52229188e5fd636a9114bc01b5a24611d598aa912578016505a6a804960c472eac58c169aa0233674dd027adbc017e16ecce9a482338576674d642741eb60c472bb159290b968576674da44e83d6c188e5762b24e16c1ee780024e14a803004f3829e5a15d99d379284d6c188e5c62b25613c0002553300c01348f5ad8d3cb42bb33a698a135b06239718ac9584f0000954cc03004eed1b5b1a7968576674d51853cb42bb33a69508941f28b5cb60c472bfc5652c1f1935cb60c472bfc5652cb52269188e5fd636a9134bc01b5e2d6d29e5a15d99d34a945254311cbab17c50b57005d4ab002f8a415008002e98acac209202000ba59165610590242d5c017439322cac20d20a05f9c99165610790a4af002d2251f9c991656104444970e00bb15c3802ebd70e00bae5c3802eb570e00bac5c3802eae0c01752b87005d42e1c0176a0df96524d4b0884455600444e33a004001752016f0047c744e32c802ae0084008cf8e89c65900
          else
            if i < 5 then
              0x40000275ae0c0013b6f68a5e1df9d9bda19d3500eec53a600002b6844600015b4d1a17b452f0efcecded0ce9a8077a305bf802fdc029786007d8ece8ded0ce9a7622090b4f005d000bf5008d0ce9a76554814d1d9c9a19d34eca844129e84c380418a9ae7a13ce010630704fcece4d0ce9a7654a21400010ad7300042897827e767268674d3b2a7114a00009584b00009553d09870085535cf4279c021551cbc13f3b393433a69d95489424a00014b4a708a9e84fc38052ca708a9ae7a13fce014aa8bd09c700850000256538454f427e1c02966eea8e5e09f9d9c9a19d34ecaac5184e5e00014b19d000052ca309a9e84fc38052ca309a9ae7a13fce014aa9bd09c700859c00012b28c26a7a13f0e014b1b9f75472f04fcece4d0ce9a7655a30ece4d0ceca9a7654620a601020266020001df052a1801df066049503004343a0b01c125406008a85406151c3dcd6423f8004aa600c01090883a46288000093100002545cf30002545ee6b211fc002553006008384000097195319a4a4a272868380512a4a2538683805120000488a2132820e01223180036103899775318494944e50d0700a5525129c341c0294000096400002952a00600a54265041c02598c001af8100000a2692eea6309a53c0000a580000954265041c025630006da5dd4c9463294944a70d0700a55251394341c02940000954a801802964265041c02565dd4c645b244a30838047288c206011ca600c010a366230d490f94070072c17b9ac847f000957aa03803960a600c010636321cd49128600ae1802a8600ae1802980300408d8c7b352450005d050a14408011b092251a2a204008d9552250493d091c01c105c848e00e08285a7802e8005e1804952826000077864ab002eb8c0bf151212a084c1c02354e7c109e38046c1091c01da154109838046a209e00bb192502fc54c8a000046b9ec0008d0001d61000046a5580174d4c940bf155253800013b19e00009d54109838046a9cf8213c7008d82123803aaa084c1c0235104f005d7532502ec55494e7c109e38046ce7b000235c848e00eae1001d5e73aa64a05d8ab9800075302ece654c84e7e000428d10005d50ec27a09cf4ab18020c52a06008314a81802152ac00bb300a4c0bb0992139f8001022000102200010b0005d12502ec26c89cf4ab1802152a0600854a81802140000954ab002e8a292817613a4a5184d2af0600a58494000296538452af0600a5a4a8180214000215e28a4a05d84e94a309b9e957e30052c24e7ae00052ca708b9e957e30052b9e180014ae78600052b9e95630042b9f80010ae399452502ec27cd3d766413241000042800042882766413642800021448c13b3209d228b0a020b0a04406d58d0540080219747e6d58242000046d0020085930fcdab0c8aa5190002567358b83e3fc004aba54cc3f36ac5252dab0544828200042c2000da8e09b560a990a080010b42000dae6209b560aa915854d4cd008000d9084d4cd01183685f4d4c640a4c74685f4d4ca413000010b219d1a17d353390926a1ca62d23f804aa968674685f4d4c111482000959004012afd472d0ce8d0be9a98624a5a19d1a17d613530c44f0400fb5254d2d0ce8d0beb09a98a2525580175433a34322fa6a6088400008d3a92867468645f4d4c3112169e00ba5917d696531190044090b4f005d0e6e4c8beb4b2988c80a2092bc00b7700bc0290480002dd402a38092a1801ce14a860071c14ab002dcc0295810000e50f000038a08005b8804e092a1801c610000854a860070c14ab002dbc0260542212a1801c104000704112503a27c540004eba307a54f18027683dcd97c0012a990c00ef0bb4fc940924f8a80009d7460f4a9e3004e800009d845cf4a9e3004ec1ee6cbe000954c860076875ecfc940b27c4500015ae8c1e950f1802b6845cf4a878c015b49c8700757cd40004eba337a54f180275ee6ae53fa002569b42f67e4a06992dbc016ca018adbc016ca0182dbc016ca017adbc016ca0172dbc016ca0162dbc016ca015b5802d940295b7802d940285b7802d9402b6e00aae802ee6c8a8927c6a58446224a8600750001d49b2826a8436d09301801d6325a10d8912543003842992d404950c00ee2195912c9024bc6007574736f65644ba414978c00eb21dcdbd95912f90a240008d8c280011b19787736f65644b111433472f0ee6decac8966240000276371472f0ee6decac896a29d3000015b3a1191d0002b6000025465dc51cbc3b9b7b2b225b8c1528092ac00bac0a940884393c0175eca9410000433053909c700864c3156851400085845c84e380429eca43151228a00042c22e4271c0216d54a43153253395682886672a242fa011f1a68028200e010f00c380a50000070d0138144058000038580ba025580166a0138200008320400020481f061c2000082e054000020381000047427139e30002746880400e0a030100082c18040040502db48a4e78c0009b100001363900801c0c06020010b00800855bba4d39e0c000ada000046800042800335808675dd2133a600002b6800009500008568cebba45f66a685320dee00fa00004a800042b8ddd2429200000a573c3000296685320dee00fa00004a800042d06ee92149a8080042da486d2a000046800328bba486255020002968020014b4040046b7e15dd243330f26a8b5526e939e180014b46f2a934950000052800042b4400dae39579549acc00010d820ed426d3b5156a8ef49cf0c000a67000020c40003eb45e551d9273c300028900000a2600008110000fa32af2a8ed9429946ee00eb39e0c000ad9a2006d1957954b4774d00004280007d17954ce76c800004ec000014a00010ad10036bc655e55339dd32c04298a0800020904c0c1c12612139e60004b8f000008d000641011070498489cf180013224302760e09319273c300029674c60004eb75bcec1c12652
            else
              0xa74000ea65270ace76c8800009574000eac939c019553c9c2b39dd2529e000052d324e700651734f270ace77ca000656ceb3a09b3abe8110e8001d5ed9d5f4139ec6a55ec010cbda956c00eae90cceae485000042ba0007572f0cceaec8909af0051c60064bc014718018af0051c60060bc014718017af0051c6005cbc014718016af0051c60058bc014718014af002dd600a3b2aa6249e9b729d19d955c904db0ececaaec8539887676557a44e621ddd9d955f914000cb4554cc43bbb3b2ab88945a501509a16b4080003ea1bb39342d32080003ece19d9c9a16a909f0001f62396867672685ae44d74e00b6a80325d3802daa00c574e00b6a80305d3802daa00bd74e00b6a802e5d3802daa00b574e00b6a802c5d3802daa00a174e00b6a80379388ecaa9892766c6345e00a32c00cd78028cb00325e00a32c00c578028cb00305e00a32c00bd78028cb002e5e00a32c00b578028cb002c5e00a32c00a578016d30051d9553124f4db9b68645a24087bbbb34322d5209c3bbbb34322d721509787777668645a1115025e1dddd9a191684cc4400004ac2380004a9492f0eeeecd0c8b426a2529e000052d42380004ac4b6a49787777668645a13714d400643805b000ce82ba988c6c480a41a800c8500b60019b06b426231b32040001ee1e12bc00b5f802000cc82a096d0988c6cc820000f508000428a540c010a295e005af40100065c100008185c1b426231b52141ee6c7e00092b805ee6c1e00092b805cf6000466080002330400020214a80600911204bc9c3c1bb3a2c888a7ba5c0008da0f7365f0004aa6403004aae510010b0f2f270f06ece8b2224000027611600013af74b80011a00002760f7365f0004aa6403004aae510010af2f270f06ece8b22284580004ea211a4e5c1c0276a2b2f270f06ece8b2233109700654a8180215096ad417804a8979387837674592a31100007914af002eb76745941641214e6a4ce01138285ab802ea558017543c1bb3a2ca0f213dcd83c0012ae7b00023400011aa6848012a25e4a1e0dd9d16504c44178028a3002f5e00a28c0080007d4af002d5600a74593d2412541801f61b000060c16af005142005e049786007c8477049786007b86e125403004a8d0c4006564003342f1508e00012a00004a8000235abc01552a00c013ce0a59fd284f0000957ba7c0008d9c00009d4cc03004ece00009596bdb1a59f65494c070096613c000255ee9f000236700002753300c013b3800025768e85ed8d2cff3224901c0254000095425ab505e012a2967ca892844c0002964a8060095429ab485e012ae17b694b3e554a847000095800011ad5e00ab310970065096a284b0000957ba5c0008d9008012b28000255952d4a12c000255ee9700023593938032c80400959400012b52d54f94f800095a73653f00046d2a5ac501409d1d1c9009050747240241b17380313402d839c0189a016bdce00c4d00b54e700626805ae500626805a87380313402d7600a20400c43ba30aca49a961118848f94012101d40078026a31f680400069f0100037980a546006f301000343403569655518fa9010001a74052a0c00f1408a02578016810061023433ad2caaa31f088125e1801e1817c001a6c07603668675a5955463e110497860078205f0006990182dfc0167d004000219073433ad2caaa31f08840006828040003db029500c01270b804031422c00026c58839ac7cbf00090a8052a00c013a3409d52484d80004c8e3dcd64e5f8004aa66018026c66fb19dd0000052c26c00027900000a25ae06000a25ee6b272fc002553300c01322000014afa3633a4d25301c025c613600013a99806009df7b633a49d499c01b840613600013a99806009df73633a4a6f807007cc193e01c01f3062f807007cc173e07006df016be07006df017b9ac84bf000905805f00600f98297c03803e60a1f00e00f982f3b2efc6a5845c9224901c02445c849c01b5a849c01b40003ec1ee6a24962d5ff804a89d2ad2a1130000a590000db07b9a89298b4ffe012ad1693a54495342601c0295508cd09b0700a554d0980700a554d0980700a5535d342619c02966849c01b5ee6b1329ad5ff004ad35a4e9513224901c025532018025650006da76d27594a994e6bd2c51ec0120100e0285149506007d9095358b0fc0255a67ca34800004eb5c18002752a0c00fa0000275095358b0fc0254dacf94129c851c01b5a851c01b52a0c00fa84a9ac587e012a4cca34508b00009d8002e8a33328249ae1800254680000ff08005d50135135c950cc012629500c012629506007e852ac00b2c802934427a4d70c001222000048880007d850002e8b5a21324d725433004b29500c012ca541801f2100000a54ab002e8c7b5a21366844c0002969b21800255b2d688d84d94a708a55e0c014b29a5580c014b29a5580c014b29b5c956330052b66950cc012b4b6b446c26cc9506007d21c55c4f4400004a8a3571324a4a83003e800012a2d28d5c4d94a940000ada9808012aeb916946ae274d05736132449786007915bf00507a00736282366c50a2f807007a74c4bb61228be01c01f60b7f005d4a803004ed1a998976c6490b4f0058f401000b1e80290140841b5c9bd00ed90400010e2d73000438d726f403b64242d3c01750b937a01db2284580004ec0001ea184fb937a01dd2508e00012b4d0e4de80762748a11c0002540000950000255ae180025451b937a01d89f25089800052cd73000412d70c0012b4e146e4de807627ca116b8d800295ae06000a50000850000255ae06000a56b81800295a72e8dc9bd00ec4c46aeee4de807748242d3c01750bbb937a01dd2100007d84bc73bb937a01d888a80eee4de807627c8500002344bc93bb937a01d8998892a0c00f682d00c09204bc3003d608e608000207052f0c00f48307e00a05400cc28470000951a1ae1800246130d042d2d6283f009550c508a558300498a540300498b5c950cc01210a54030048429500c012a85a9ac487e012a9344a508e00012a00004ab5c30004b8800012e200004aa21696b141f804a8a254229560c012ca5403004b2d725433004a8a5403004a8a5403004a8000052a16a6b121f804a8c7a2da534ab01802965250d7460ff9c0255494460fe1c0255494460fe1c02552a01802540000957358f5c1f800958aa236d4a708a55e0c014b089800052a9286ba117fce012aa4a2117f0e012aa4a2117f0e012b08a5583004ac2380004ac1cd63d71fe002560f3a88d8992a018025510b535890fc0256260544d70c0012a00004a800012a28e074a525108bf870095839ac7ae3fc004aaa409b6892a0180254871575149500c012a00004a9a357d2844c000296000025451abea9494460fe1c02540000295cd63d707e002562b1e8d5c9a0ae6da2080a29b689034
      else
        if i < 9 then
          if i < 7 then
            0x7c4a000295d183d8d3f000a500000a5845cf634fc002958dc001d40007542d4d6243f0095a0c9b49f979586845a403b719d014000a598dc001d4000751693f2f2b0d08e6b48076e298d8a13b803ac1091c01d58d7a13b803ab9091c01d58d4ab600754a86007542d3c017f70050b4b58a0fc024930044bcac3422d1d9508890b4f005fd4014af002fea0080031bc0268a5e561a1168eca8c4a3012a1801d1816200316e00b20018da01b8098dc001d0816352ad801d0816a00316a00b60018d601b81140e1001cf81e813704e7b1be0010182e7b1a957b004060b1afd001ce8173d8df00086c186c230000080414a818020105c20039b0200010c82b8a5000048430960001210b9ec6f80043c2e7b1a957b0043c2c6bf40073205cf637c002170569d4912bc00bf3802000c6100fd01894baa7d0000052a5400c014a95e005f940100062f804000029ec040000289a264dd539349a5580c014a95e005f8c010006592ea9d04949500300512895e005f840100062d805dd539d928cd400015b09ca2e7b1aff000ad93400600a50b0087baa73b268ce800029613945cf637fc0029673d8df00085000085637000750001d50b535890fc02560aea9d00ed9467400014b09ca2e7b1bfe0014a000014b29c22e7b1bfe0014ae7b1be0010a00010ac6e000ea0003aa16a6b121f804ad164dd53a01dd339ec6f800438b9ec6a55ec010e2c6bf40071205cf637c0020706cb28a4af002fae008003144031099512da400002752a00c013a95e005d00062780400004e800009e52daa25894e7b1a957b0042a540c010ac6a55b003aa543003aa5401802752a60065a000baa2b6a8962400004ea5400600ad4a800c015a956005d4bb6a89691664a803004ec95e005d000657512c7649400002752a6006590b4b58a0fc025546daa258ed94e1001db06b2a8250635fa003b20c2b2a85400002358d7e800eb5954495e005d00065a4ca865d292bc00ba000ca000027400004ea5b5432920000134d05b543292c6a55b003aa543003a8000052c0017602daa1944d9a4af002e80032ba8653b2495a5e1e1a15d99d9568c45aaa5e1e1a15d99d956944a72143803ac6f2aa5e1e1a15d99d9569c531afd001d64342bb39b3b2ad088320e70061dc0163dce00c3b802e1001c305c4003ae6761d04c6e000e082c6a55b003820b50018750058dc001dbc05b000c2b009b26a8098800c39802c800614806b426e8131b8003b42c6a55b003b42d40061c40163700076b016c00309c035d5a134904950180234684af002f5600800309402c5e00a68c00c75684d2424c40c011626f26ead09ac89310300448c971e00bd3802f5526ead09b494a7800014b31b8003b180a5400c014b00032c1795526ead09bca8800014b2a6000052bdcd6469f800487e00b990a7400235cd7b29f0008d7b2990008d00000a39014a800c015b0615e5549bab42688a28900700a5636084ee00eac6b909dc01d58d4ab60075000046c1ee6a28962d5ff804a8c2bcaa9375684d2a3190b4f005e7c014ead09a80c84c6e000eb25580179d005ea45d5a13502914c6e000ea00004aa5580179b00551c8bab426a07252169e00ba86d68e45d5a135004529b00002b698dc001d40000951896b4722ead09a80634a7800014b538dad1c8bab426a00998a53c0000a500000a500000a500000a5740500029686d68e45d5a135004cc60a0000185500588538030aa00a55801791005a62808b01c10038180b732a668100007920420620030a2008000e9602c8006038063bb2a6120a400003c702e0801df81b0b08eeca99484f8d00012e3c000022e100008684c1a800c26802d800601805325a1611dd9533913e340004a8800012a200008d00008584000090871a800cad80060080529a5a1611dd9530449f128000a58000097100065a49dc534b42c23bb2a6189f128000a500000a500002560006500000a500000a53c9b8a696858477654c51a4c6a55d801f5f1500013b40003aa54c00cad425c0195534b42c23bb2aba61893e6a0002766c6a55d801f613600013ac6a67b003ac3da534b42c23bb2aba628a9284d8d4abf600957cd40004ecd8d4abb003ec26c0002758d4cf600757d1b4a69685847765574c71800011a00010b4d400656c0032c968684765aa45420003ec0800214d6aa9a5a1a11d968449f1a0002560000452d400656c0032c9686845a59a44f8a80009da000656af00557554d2d0d08b4b222508000fad8500042bf4342342d321508000fad8500042e988684685aa4400004acdb5553310d08d0b42240001e905c1003a103704f8600023c78b0984f83000122243e380008d1880802321613a5544f8300012a00004abe380008da202008b84000095d2aa4f9300012b539402009d9e9553e6c0004aca7800014b29e000052cc01004ec9f43125499f1c00046c404011b69795d0d945c0195b08b8032b5f1700657c700011b1010046d958ed14c35cf7006084018eca14600011b1010046b6cbbb68a300008da202008db2eeda4d73dc01966214e00cb465ddb400008d0000468000eb2ccbbb6d27672d09f0c000458b0d425c018150052ba84f8e0002362c6a55d801f58d4c7600757d9157d13e380008d8b1a9576007d63531d801d6c8abe94c429c0195a84b8032c6455f507ba728b1a953fd802b6a5183dcd62e9ff0014abd22afb3d8d4abb003eb7257d0ab3ad6811411026b3ad682000080c170000083c1b0f0cceb4c840003a91c080978786675aa4508b00009da401004ac808009653aaa765e1e199d6844a11600013a00002769004012b20200249d7b3b2e4a111800056c00010b4f7224c527ae011ad800654bbd9d97260000859a800cad800654b973bd1000042800012b3500195b000cae9a5cec92000046800009d8000754a980194c6e29a5ced9508e00012b19728d142380004ac00008a60001c305625c4f4508e00012a00004a80002340000958000751452e2649610d800655c7250800011b0000235b000cb255cb451800085a518200256569a55c892a392d684b8e4afa14d80065730e4ae48abb2829b5d942000046d661db4400004ac8d4006595330ec494c429c01968dc54cc3b32800071155330ecaec946f5050000eab2dea13a0f1c01d400011ab922dfa2780b021b28080007341906a00333c02d800605015c6536d020001d5400003dc2d400656c0032c7776653664100004280032c470f0aeeecca6dc8400010a000ca00008d61c9c3c2bbbb329b0888000750000244505249c3c2bbbb329b1893dcd64a7f8004abdcd6467f8004abdac9ec0023400011a2be924e1e15ddd994d9453e060002760000fa2924e1e15ddd994d84d449f3300013b34000faeb6949270f0aeeecca6c26e2
          else
            if i < 8 then
              0x13e380008dd552f250f0ceee6cecab4ae7c57a2507ba538fe00052c1ee9ca3f80014af80c00052d1bdbcaa97928786777367655a573e2b08541ee94e2c6ff80052c1ee9ca2c6ff80052be0c68d80052b1a060014b345ede554bc943c33bb9b3b2ad2b9f9f158c2a43c33bb3b2ad2b9f15a885187867767655a573e2b5114cb490f0ceececab4ae7c56e24e0091e013c04102ce048b8270b8508e00012224500001f4e284b00009546a35284b0000959cb00011ba8d5183e7497e0002b6307d272fc00056ce580008f1844600015b000023c6851acf8600023641289f0c000468000236854c1694505454db4883a40000275ae0c0013a0000276d220ea116b86c0015b000023400009585220ed41c5428c000234725e49c4914600011b2aa5e49c592898281252b18132400476686256302748017e01403d34312b181311004000cf40a4b49403d34312b18135100bc320190c80561c7813c05a5a574b49403d34312b1813910131aa59d3f403ae0ad4d67800ed0adb4003b42c6a9671a48647fb0e340b1aa59d3f4038d02e6cecab4ae9692807a6862563027a204a62800eb0ad4d67800eb08000ea82a60c8642ab0e2c0a98a0038b02f8e8cba09853140074858d52ce9fa01d30400074858b534e3490c8ff61c48162d4d3a7e8071205cb08e8ca4851829954008917c60b5359fc008910001ce10001d1056da001ce1190c80561c3810001c38129584746564528c16a6b3f8011cc56d5400472e8c16a6b3f8011cb1aa59d3f4039e0ad4d67800e50adb4003942c6a9671a48647fb0e140b1aa59d3f40385025472b08e8cb494e2b6ea002298c0002297c56dd400452a62800e30ad4d67800ea0003aa9832190aac38302a62800e0c095b51cac23a32f2a400023650532a8011a00008d7414caa0046a98a003842c6a9674fd00e5820003842c5a9a71a48647fb0e040b16a69d3f403810312cab6a3847465e60001dc4000755b680075190c80561df0400077c12858474656426354b3a7e80755a9acf001d456da001d58d52ce3490c8ff61dd058d52ce9fa01dd04a4a1611d196913e52000279c531400755a9acf001d4000752a49285847465e49d28bd8d52ce9dfd0134c64e7b1aa59d3bfa0269531400756354b3a7e80750001d4ade924a1611d194453e448000ada9f3900013b353340075190c8000ac56cd8a003ace7cbb7a492858474653194c5001d58d52ce9fa01d400075549250b08eae8ca22554c929674fd00ea32190002b14ab5365e003aced7149250b08eae8ca6298d52ce9fa01d616354b38d24323fd874416354b3a7e807441635850131aa59d3f403a42c5a9a71a48647fb0e782c5a9a74fd00e783599634098d52ce9fa01ce1106354b38d24323fd873416354b3a7e8073416ecccb048298f534e9fa01ca165837666586426000011ac7a9a74fd00e30d9783766658a44e8140009e400011b80003a8c86402b0ea0003aaa89783766658e4a9a000235d3280013b34001d5ded6a25e0dd9996044000014ae80a00052cd00011ae9940009d9a000eb47b5a8978376665811a839400215d44bc1bb3332ac0890c86402b0ea0003aa978376756658e44c5a9a74fd00eaa62800eac6a9674fd00ea0003a87666584d641316a69c692191fec3aa9832190aac3ab1aa59c692191fec3a8c86402b0ea1edd99961369098b540e9fa01d5505001d63241edd999613791316a69d3f4039c2a62800e70b1aa59d3f4039c2e0131404c5a9a71a48647fb0e50a9832190aac3942c6a9671a48647fb0e508c86402b0e5085e4cd02a0418b538e9fa01c61539400718571c579309040001062e78c86460ac438b9eb68c86474ac438b16a79c692191fec3842a78c8642ab0e10aac338af26321000042800042ada50010ac5a9c74fd00ee2a72800ee325e19c5793291000042b9e3219182b10ae7ada32191d2b10ac5a9e71a48647fb0ea2a78c8642ab0ea329e5e19c579339273d6d190c8e958855b4a002154c01400a598d52ce3490c8ff61d58d52ce9fa01d5a6ea5e5a1a11d5c58d7930c244e78c86460ac42800042ad4d601e0052ada050014ac5a9a71a48647fb0eac5a9a74fd00eab3c9ba979686847571635e4c30b198b538e9fa01d54e5001d98eeeae2c6bc986022098b53ce3490c8ff61d54f190c85561c990d08eeeae2c6bc9860a21316a71d3f403aa9ca003ac757168635e4c30110430148040b58100007b856d5000f7080007f8560a616f0800011ab68a002340001122f100002395b414004e80007d8652e60a00276640008d990007d9fad54000014af80c00052ae60a00276640008d990007d00000a5a6b55932a853e32a880000957c18000959554eca494f80c00052d2400025672f2aa9d9594a7800014b29be1b00014b29e000052cd00009595d0bcaaa765a64b4a052dad282000085843422d1214410011b1400085890007d1d969286845aa44a62814bd3141000042ada50010ae1e113090a8100042c5cbcb43c2265228470000958900042c254d3cbcb43c226089438c0af40129674f4032a9671a48647ec32b1a6249815b20129671a48647ec328c8640ac32859574c49302be404a71c692191fb0cae190c85586555635e59574c49302b3102538e3490c8fd86570c8642ac32d7775635e59574c49302b71058000ca321902b0c6261a11ddd99d796555312500e8d4d0b0aca4784c31610a220008a5911800452a59d3d00caa59c692191fb0ca6564a1a11ddd99d796555312500e8d4d0b0aca4784c31e113e0600027652ce9e80650006512b250d08eeeccebcb2aa989280746a685856523c2618f09186847776675e5958554c49403a35342c2b291e130c68427c180009584ac9c3423bbb33af2cac2aa624a01d1a9a1615948f09864422500e8d0b0aca4784c3144010e600144a004c0049560058560042b00000544600460054600ed007a400958020006508040018eb0052a60063ac01000679c015805306a01500c40063a40163006400327c029b8080007441637000766058dc001c4c058d4ab600713016a0031ce00b1b800398402d80064e804db020001cf0400076204000711014a860071101620031ca008000e5f00b2001936015c10000e682c6e000ebc0b1b80038780b1a956c00e1e02d400638c0163700072e805b000c9900ae131b8003ad020003ad02c25780160e80100064b804c14129898dc001d5810001d581000024452a018024452bc00b06c0080032540200004842000048c29948040096592c001d529c5b2a60200492c9e000eb29e000052ca7800014b29b657b9ac953f00092c4017b9ac94ff00092c401637000729804000729804000095183dcd9299fa00496200c1ee6c92c57ec01258802000ca13ea98dc001d1810001d1814af002c13002000c8d00b0882a20006542d5c016088014ab002c11002682a4c96000ea67b541d3258003ad172e00baf6a83b25e00a80c00b1b80039b0200039b0295e0058160059ea89d1637c0020b8174300020b8173d8df00082e0400020b814a806009184c01da8b12a00c013224257801603801000640805524f9d92499806009d97b6a49f3b6526601802768fa16d493e774cd72e00b00400a640300498e9f3bd21493e8076c93e2500014ae8c1ec69f80052cc6e000ea0003aa16a6b121f804ab85a524fa01dd2
            else
              0x283dd16354b38d24323ffd8957414b190c853562561173d8d52ce3490c8fff62554b190c803562554b190c80356242151a384d283dd1634e9fca0255d050002561173d8d3a7f280950000255000009514709a83dd16354b38d24323ffd8957414b190c853562561173d8d52ce3490c8fff62554b190c8035625400002954b190c803562546451c2133e2500014ae8c1ec69d27e5014b41ee931a74fe5012ae9280012ae94708824a537c54b190c8e8d58a594dd183d8d52ce3490c8fffd8a594d4b190c8c0d58a594e1173d8d52ce3490c8fffd8a583dd36354b38d24323ffd89574d4b190c8535625477428e11059904232e8a00002554b190c80356255e28e11949252c643200d5895108ca8248904218689f1500013ae8c1ec69d2fca02760000255c28e10c092a7430002169e61104c0913a0a0004abdd18780012a00004ac2000215d05000255d050002546e9e1104c19200002540000957c68000957430002140000950000254dddb53c22098727414000957ba30f0002540000958400042ba0a0004aba0a0004acd665b53c22098734751fd0561d2500c1e02c00030780885751f24252c643201ab114a96321900d588d52ce3490c8fd86552c643235619400011a2562e15d47e914c8a9671a48647fb0eb152c64321d58755da1958b85751fe494b38d24323f61954b190c8d5865410aea603ec84c89d39403ac5000755595908575301fe44e831a74dca02372216215d7427418d52ce3490c8bfec46a96321900d588d52c643201ab11aa58c864035623546564a15d5913a0c69d372808d00004680002360000468a495928575a494b190c806ac46a9857573242842ba9812134a1fd0121a50fe813834a1fd05408000328854a1f2425d958b854a1fa4596aa562e15287f9294f00002960000134d000023546f2daaa562e15287cc52a6000052be018000ada8080014b3be4de5c55534945c2c1bb3a33b22baaa5a5249a15ac3550000234d55349c945c2c1bb3a33b22baaa5a5249a159c246160dd9d19d915d552d2924e8d0afc42800011af127250b06ece8cec8aeaa969492746856308a10b06ece8cec8aeaa969492686057e2100002367085837674676457554b4a4934302bf114a6ece8cec8aeacaa96949268576208e928063e04ef004a58c8646ac31d027008e928063605602f806f020000fe83103c178140b08424263c400004b8b1c28004b880001270800012a79631c0a00142200004a900001f400011aa58c8646ac328ef8060002b6a8400014aca0280052d020009564632be018000ada8400014aca0280052d02000958ccc6d98e05000a5000025600008500004689054f80c00052d14a54a6c0000ad9f00c00056c00010a74940328ca4ada6d0a2800009580003e8000234b4293e0300014b4d00004ecc08004ecc20009567b8b36824f80c000528000052d3400013b3020013b30800255f46e2cda199f060002563a4a01942b28a9f26000255fa9a715892988d542000046b1c50008d52b246a48aa639592352494b190c8d5865060a14c325206048800009563850009534d210f0661493e0300014b5325c534843c198727c06000294000029400002958e05000a500000a5a4b8a690878330e61d3a5058c674a10000229638a00114b953ad1529a54e8926d075a14255a0e89123f5021d3f504c53f50a32e7fa2a66a3973f24800004eb1c140027400004eebda3973f6400008d6380a0015b474940328d0bda3973fa61c6c3fd0a4c361f922854cc361fb2530d4cc361f9ad2400002758e0a0013a6e2a661b0fcd7946460000ad98e0a0013b3865dc54cc361f9a88d080a46831a0087000018f8106831a014c0000c74093418d01240886831a05e00001e7063b3a1a0c320840000daa50f0aece86831c84c0000234000daa4e1e15d9d0d060445800004888000eb3cd249c3c2bb3a1a0c189000009d7c0c0004e800012a0003a800009d1b5a4938785767434185146460000ada7c0300015b3200013b51f22d6924e1e15d9d0d061c600002540007535549270b054953349c2a092200002558e1400254000095d270a824940006d30a7fa1085413f2429f24a1504fd91000012af8300012b24a1504fd927c180009598e05000a5a0a4a1504fd9000012af80c00052be0c70e80052be0300014af7250a827ecca8aca0800075788756d08000db03250eac48a0001d455524943ab525145409554541561d47428000daa52f0ea248908d94043accc86c48155ddd99990da905910f70ceeecccc86dc8400008d7c300011a00008d0000472e5219ddd99990d844553dd552ca433bbb33321b2894e1a11ddd99990d844270ceeecccc88a6c22153dca433bbb3332229b18889f280432aeaa7c48087595915d54fa902aeeeccac8aeaa7c2209f0c000458b11867776656457553e3109f1c000468f49433bbb32b22baa9f288
        else
          if i < 11 then
            if i < 10 then
              0x1000023400011ac68c0023400011aaa68a5e19fdddd9a191696500c0ac60212882600873008a03dc040003860d85c0a80000f909838e0800020c5cfc0008310000f708000429c273cc00095a31ea284580004ed00032800012a23d4a1130000a5a748c000959da3d508980005280000528000052b9e180014ae9180012a000014b468f580003ec5c141263828535f8001f5cb386881a2829d5fdecd090800011ae7b000236cc3fbd9a3229aaa8147aece6aa482000085ac3bfbb39aad2100002360000fa65e1dfdd9cd57914595011eb433ac92051ddd9a19d669051f42bfbbbb3433ac8885201d6802180fa6a6201d32010001a104e91403420b4d4c403a64047482807884413433a6a6201d7204d73000418b0748a01ba10000fa90ece8d0ce9a9880746209ae3a58a02044e9028081100036c27482807d39767468674d4c403a3109ae6000850000853a4500da0001f5048bb3a3433a6a6201d2889ae3a58a0214e9028085000369d20a01f40000951412f22fee8cfc940e9940368dcbc8bfba3395f2200036b8ba33aa9208e91403680007d102e8ceaac84359cfb40871c99cf890548772673e6428470000958c3b9339f32284b0000951da28772673ea4a12c00025672c00046dbda28772673ee53a600002b6a00002569af42f68a1dc99cf846d2d40292d405c34664bd0280003e8870664b24141f40010b41bfb83325b2140800215f0c00046be3fb83325b22a0fa00085000046ba97f70664ba4800004ec0800215f0c00046bbaa97f70664be539468f87e0002b6335000056ce9193e1f8000ada0000fa33aeaa5fdc1992c4672cc96564810eccc9656c8287f76664b2ba42c70023c27a00226a625e3c27480129632191ab0cba0374029632191ab0c3b009d80249f9e9d1a98978f099880252ce3490c8fd865b013a4a0196c054b38d24323f61872013a4a01872013b4c493f3d3a35312f1e13710094b190c8d586590100065901dc052c6432356186e0100061b804ad2ba6249f9e9d1a98978f09d88094b38d24323f6195c04e92806570152ce3490c8fd861a80400076a04e928061a805312d2ba6249f9e9d1a98978f09e8811d2500caa037000032a808602d39312d2ba6249f9e9d1a98978f09f88252ce3490c8fd86530152c643203562008152c6432356194c054b190c80d58854151c139312d2ba6249f9e9d1a98978f098421681d2500ca20200010982000ca20200010f8252f2704e4c4b4ae98927e7a746a625e3c265088000095854b38d24323f6193c054b190c80d58874152c6432356193c054b190c80d5884412ca33a0000a251cd63ce90f280a1163814002845cf634e90f280a11214b190c80d58850000853a4a018560110000650d09ca2a58c864786ac52ca708a9632191e1ab14b29c22e6b1ea59c692191fffb14cca708b1ca58c8647aeac53329c22e7b1aa59c692191fffb14cca708a9632191e1ab14ca96321901ab10a00010aa59c692191fb0caa58c8646ac3280000538860ad29c22e6b1ea59c692191fffb144ca708b1ca58c8647aeac51329c22e7b1aa59c692191fffb144ca708a9632191e1ab144a96321901ab10a00010aa59c692191fb0caa58c8646ac32c116a848a00015b539ec69d20f280ad6bc140015ac7b9a7483ca02b653845cd6514b38d24323fff6296538459452c64323d756296718d17b424a000144a296321901ab10a00010aa59c692191fb0caa58c8646ac32c08aa8cd400015b09140002b6a6bc140015b50b191768ce8000296aa6a8045d467400014a000014a000014a000014a000014ad785000528000052d0a0117646bc28002958f734e90f280a5a641f50000052c24d7ad00052c24c7b9a74af94052c24a00014b0939ec69d2be5014b0928000528db387f694e116bd4b190c8fad58a594e1163dcd52ce3490c8fffd8a594e1152c64323c35629653845cf6354b38d24323fff6296538454b190c8f0d58a59da91fd4a309b5ea58c8647d6ac52ca309b1ee6a9671a48647ffec52ca309a9632191e1ab14b28c26e7b1aa59c692191fffb14b28c26a58c864786ac52c5f3ea47c99af280024458f734e93ca02444810664151422d7a9632191d6ac4b308b1ee6a9671a48647ffb12cc22a58c86461ab12cc22e7b1aa59c692191ffec4b308a963219186ac4b89dea68d04926bca0009258f734e93ca0249000024973d8d3a4f28092400009516bcb6a9a341a508b5ea58c86475ab12b08b1ee6a9671a48647ffb12b08a963219186ac4ac22e7b1aa59c692191ffec4ac22a58c86461ab126336ceb6a9a341a663850009588d0a83a2a8454b190c8c3562559aa68e150592000013a00002758e0a0013b08a963219186ac4ab5e5b54d1c2a0f200002558e0280056d296321901ab10aa58c8646ac32c39f796d53470a822335e50004ab1ee69d279404accd0083a26bca0009563dcd3a4f280950000255cf634e93ca02575551c020b24e6b1e748794052b1c0a0014ae7b1a748794052c00010a7494032800328bcb6aaa38041e529671a48647ec30f80a96321901ab10a2a58c8646ac30f808d1aa823a4a018740400187404c1c11a92129671a48647ec30d80a96321901ab10aa58c8646ac30d8099392838235a4550d4947272507046a224000027612a00013a0000275af2da928e4e4a0e08d544d7828002b58f734e90794056ce7b1a7483ca02b670000276a3e7de5b5251c9c941c11ab8c2074940309808003098093050400010e2a59c692191fb0c2202a58c8646ac308808c982848d27070448800020c54b38d24323f61834054b190c8d5860d01864e0e0892964e0e0890000052b9ac79d20f280ad6380a0015ae7b1a7483ca02b652ce3490c8fd86552c6432356195024e0e089a6bc140015b52c9c1c12532d7828002b58f734e90794056ce7b1a7483ca02b6a59383821f66282a09af500044c2c7b9a74bca02261306541509af50004442c7b9a74bca0222100004442e7b1a74bca02221b3083a2c6bc50004c8b1ee69d23ca02644861b15000478b1f169d2f2808f1659841d2000013b1935fa8002763263dcd3a779404ec6580002763273d8d3a779404ec658000275b25000468b1f269d2f2808d11ebcb69841640000275af1400134b1ee69d23ca02690000134b9ec69d23ca0269000013ad8a80022c58f8b4e97940458cd7433ada610699af140013ac7b9a748f2809d9cf634e91e5013ad8a8002358f8b4e9794046daa984124a8cb00004eb64a0008d63e4d3a5e5011afd312a824945afd00046c58f734e9f94046c600011b173d8d3a7e5011b6624d04926bc28002958f734e90f280a59b2500046b1f269d2f2808d65bcb6989341a562242a0e8400008a692f0a8248800011ac7050009d954d44bc2a0d24e15d904909725e15d9059152aaa65e15d907921c01c302bd0131a74e500e140b1aa59c692191fec38502eacec46056c8134000038302a58c8641ab0e0c0c76726762302be414200020b05d0c00082c1634e9ca01c0816354b38d24323fd8702064241bb3933b118159884c6a9671a48647fb0ef82a58c8641ab0ef82987494031c80b0000c7202256120dd9c99d88c0ad444c69d39403ba08000ee82a58c86401ab124a963219006ac4aa9671a48647ec31b80a9632191ab0c6e0200004888a99c95848376726762302b912634e9ca01d40007512b0906ece4cec4746056e22634e9ca01d904000764152ce3490c8fd86552c643235619504ac241bb3933b1159889923a72807592000eaad53432b0906ece4cec456e2507ba2c69d3f9404a8ba0a0004a8c22e7b1a74fe5012a34182c4ac241bb3933b118158fb88
            else
              0x1464c00014b4e98c0009d9900009d98200235d64e055d552caf9464c00014a000014a000014ae78600052ba6300027664000276608008da5938157554b2be68cb00004ece78c0009d949c240abaaa5958892d8300104a057552b276412e030010a3902aeaa564f484355d5500ac9e9046115d5500ac9f90a12908aeaa80564e2221eb0aeaa56c81377765857552be4152c433bbb2c2baa95888400008d5b030011a00008d1230ceeecb0aeaa56622aa210008d5ca4a2918677765857552b71296c030013b1080046caaa4a2918677765857552b9123008205d80800077856c6001de1b0273f00021c785b18007686418609cf5b360021456c18008510001d615b060020e15983509cfc00083100008315b18007484800008512907a273d6cd8008115b060020440007500002556c18008512907a528c26b678c0052c24a00014b29c22b678c0052cb60c0042800042ce4001d5e2520f528c26e7ad9fb0014b0939eb80014b29c22e7ad9fb0014ae78600052b9eb66c0042b9f80010ae78600052bd0007571cc9483267430002160b67000eaea520d34910000ea42d830010af599412d8c003a80004288466d0a0001d40002156c18008512708cc48a8ad9c003ac4400215ee96924e119a9272d9c003aacc9ba0a0e941404002147c19d684c16940440ccc4b4b2ae9a946a68605722040001f4747266625a59574d4a3534302bd10537847f747266625a59574d4a3534302b0842800011ae624611fdd1c9998969655d3528d4d0c0aca1126ccc4b4b2ae946a686056e2043bb933312d2caba51a9a1815d8828857f777266625a59574a3534302bf109a80ca00f3004000c6602749403198080033180cc023a4a018c40750078049c04000c5e02748500ecc09d2140386809d60474940316808000ec409e00000e1602704000c5602748500ebc0800040d02748500e120270a0f744e9f0a02461741400091861173ce9f0a02461303a428075a0400075a046038a0f744e9785013cba05000279845cf3a5e1404f38441ee91d3e1404842e928001210b3e507ba274bc2809d740a0004ec22e79d2f0a027400004e800009e58d060013cc1ee91d3e1404b8ba4a0004b8be98d0180056cc10004ed07ba674bc2809d74ca0004ed1f9f1500013b4c6830009d83dd23a7c28095749400095f4ea58a994a7c4a000295d183ce93c280a5a60400275def6e29890000052be2500014ae8c1e749e140528000052c22e79d2785014b3020013b47d0bdb8a66683dd13a5e1404eba050002761173ce9785013b41ee91d3e1404aba4a0004aea65ad26343000911200019440e90a01d432a8a9920c002565000cafd4738ca49000009d000013af8a80009d648300095940032ea39c65253400013b4c80004ed4d4738ca4cf8d00012b4c800650ca8ba27ca8000959200012a3b4b46ca8ac93e540004ac9000095b4b46ca8acaa00002567c0032c552d1b2a2b33e340004842408380413118289ee8c3c0009717414000971000025974140009285d063570009285d05000255d05000255729e8cc0927c680009500002490000254000091858d0c00246100002540000955770da7ba30f00024c5d0500024c400009574140009085d063570009085d05000255d050002566f321b67414000911221173ce9f0a02561173d8d3a7f28095845cf3a7c28095845cf3a7c280958bc4f7461e0004abe340004ac1ee89d3e1404ac1ee8b1a74fe5012b07ba274f85012b07ba274f85012afb514fa53a0a0004a800012b08b9e74f85012b08b9ec69d3f9404ac22e79d3e1404ac22e79d3e1404abbca8a724f7461e0004a8000052be340004ac1ee89d3e1404ac1ee8b1a74fe5012b07ba274f85012b07ba274f85012b336f2a29d991d05000255d050002563219df4400004a800012ac6860012aaa69e19dd92a0f744e9f0a02560f744e9f0a0255f1dd4443a0a0004ab243346880000959d0500025654d3c334324f89400052800012b2bba9a78668a50000052d08b9e74f85012b08b9e74f85012b159977534f0cd1cd3685128665d14cb0ccba400002758d060013b6f6199494e980000ad9f11400056d31e85ec332b318484c86057a09cf3a70a0202173d8d3a7ca0202173ce9c2808385cf3a70a021615fcc0ac90980000871634c0021c400020a100008592f22fe605748a50000488c258000488b9e74e140428b9ec69d3e5010a2e79d38501030b9e74e14042c97917f302ba49cf3a70a0202100008084e90a01d4000758dd4bc8bf9815f2a1250000a5800009594e1173ce9fc280a594e1173d8d3a7fca0295cf89d3c5010b29c22e79d3f85014b37752f22fe574a309cbc00029633a0000a59c00012b28c26e79d3f85014b28c26e7b1a74ff94052b9f33a78a02165184dcf3a7f0a0296373eea5e45fcaf99cf3a70a0215cf634e9f2808592f2d22fe6057c88e90a01d4000758d453cbcb48bf981598951a0c0ac90539e74e14042c23fb41815b21400008d73ce9c2808592f22fed06057c895194c0ac905487867f65302be426343000958001998112f0f0ceee4cac8c456a22648300095940033102ab392f0f0ceee4cac8c456e24c9060012b280065e06ce4bc3c33bb932b23115b8a000653a345014e800651d345020000fae80065a9a282e09a284f830001262c000328000234c79a689f2600025650001f65000ca3d451e68493e4c0004aca0003eca0019672c00085d451e684a72c00085000085634060015b428a3cd0983dd3a498def80056c1eea4e4c6f7c002b67c18d0d80056b1a03000ada68a28f3430667c0007d71ee46848a83342bd09f0c00046be4b9a15922800011aea65cd0ad9239185011d2500c08340185020000fa1ddc060904f3a6a019a11c8681777018a4279d3500cb0d25e1a05ddc063913a050002768544bc340bbb80c08954e9512f0d02eee06030625332b18d020000fac6b0007d65631a09805631a14c9245630488000095634300095955245630c94a7800014b53d0003ecc57b7955245631ca537c36000295f018000a500000a57c06000295f06346c0029608001f5f018000a51bd0cdbdbcaa922b1831aa6460563048400008d7c300011af831bb0008d7c300011a372e605630c8
          else
            if i < 12 then
              0x2000046ad80600276000368000428a998977f64a5b00600296210008da52baa6625dfe9464c00014b192d8c30014b2080046c64c00014b1b9f5d53312effccb80c0042d611ff42000046c0006d1312f08fec896c0c0046cb80c0042c7f7bd0968f9414a10fb42000046c65e5210f991422c0002760000254000214524bca421f525408382e185040001062e7e000438b9eb66c00438b9f80010508dc30c68400010a00010a2b60c00428800040c2a18634400010ae7e00042b9eb66c0042b9f8001010aa7861824a33a0000a5a8400042d01000855abaa7861865184e5e00014b0928000528000052ca0002161250000a58496c51800a590800428e675d53c30c534b60c0042cee31a09cfc0008573d6cd80085a19dc6090a73f0002157b38c68200008550ece3048400010b39f80010aa5e5a1d9c62914ca31a0a5d0cca30484f835de0008d7c1ae5b3f0011b170cca304892a95e81583e000778575d9c954ad9040001090ad83001090be0007686c3bb392a95d2110b603001210881877672552ba4508b00009da420004b32e40c004acbd410eece4aa57c9422c00027400004ec8400095000013ab6018009d5c8180095000013baf6821dd9c954ac4509b00009d96c00c0056d3020013b53685ed043bb392a9598cb60c0042d4c30eece4c4aa57c880002156c06002556c06002556c06002556a921e19ddc9895d54c496c1800850000256000025400009536f490f0ceee4c4aeaaa20000855b018009500000a55b01800955b018009539d936f490f0ceee4c4aeab234e50f0ceee4aeaa7c222800009554b0f0ceee4aeaa7c625089800052c00004ac6de961e19ddc95d54f94557775725755a41461e19ddd5c95d54442980b4173020000fb0ad86001f61982a3850790007c85730800011af860002345f0c00044c2f82d99800898604001ee11dc400008d000045880002356c0c0046bc8003d432a54800011af86000235f0c00046be0b6660023604001f65d54e96c00c0056c0006d85d54efc16ccc0046ad818008d5b0c003ed30dd548c134b60600235e4001f643a84f86000235f05b330011b02000fa3aeca100002356c0c0046c989776244e93f80011ae93d6cec0046c820011b1d51312eecc94f8000faf2000fb1d542000046d02000fab8eaa28cea053d33a8280002154341b3921400010aa5e4e1a0d9e91488000959040042a6d2cbc9c341b3f24748a01a981000657014c046c61a015c078ae6c60480800075413a428075418ae6c60481240f8eeecae6c6148273f00020705d708c000020506620000242173f0002030653a91d21403aad80300144a0001b648a750000eab61d2035014a7480140529d22806d3a400a0294e38b4fb0000ea748a01b51869cfb4000014a000014a18f4e7c4c829cf8ac94a309b9efc000ad848a00015b29c22e7bf0002b6a0080052b363d39f15b34a309b9ff80014b092800052ca708b9ff80014b0a74b3e2b65512e3ba8a1173fc000931845cf5b3d800931845cff00025656a5df4900000955b018009500002565e5d54bbb2a4000052ca9800014b08b9fe0004ac22e7ad9ec004ac22e7f80012b399d7552eecd08b9fe0004ac22e7ad9ec004acbcbbbaa977a552d801800ada9020012a799f79777552efcd08b9fe0004ab2c23be8a845cff000256d5423b92529e000052c00004acbcbaaa8477a546550478caa146b2a8a952cba53800013b19e00009d952cbaa2ba808e9140364255d4086dd9c95c904dd9c95c909800034c32c4bcb3b392bd22000024456c06002444000d10800012a2825e59d9c95f9294f00002894844c00029696c060025660bab2a09796767257314a6b660c0052ad8030014b08ad8630014ab600c0052ad8030014a0000492b600c0052ace4dd59504bcb3b392ba8d08ad8630014ab600c0052c00004aad8030014b336f6549412d230d02ece4b0aeaa69e2a12d230d02ece4b0aeaa9269222a5da09691868176725857554934b12000013a0000276b7b6f412d230d02ece4b0aeaa9269e2a9880009da4e0200296a5d0bdb7a096918681767258575549340864c030095e020c078124000069a06e058c1000040e0ad83001038200069604000215046142380004b8f0e798001290c82d830010283e0c18a115b318009515b0180095173d6c360024e15b018009384000203056c060025a159a4528470000931000024c5cf300025400009545b060020104000095148a8456cc60024456c06002445cf5b0d800955b018009500000a5000087856c060025464d26d089800051293a460004ac2580004b2e9489ba94e115b3c600296535b30600296535b306002965373d6ccd800a574d6c360025c6135b3180092696913769cf0c000a5748c0009584b000095953489a4a73d6c36002556c060025480000855b018009589835139e60004a800012a00004aad830010a2960f4a73d6c36002556c06002540000950000855b018009516f6d4b06ca54a000056d3a660004acc1000958dcab7b6a583a6841a6e8a11c0002569e5994508e00012a00004ac00004a9a566d2844c00029600002556c18008514acdaa5b06002141d288269d68a84a54d3a24b8096a0a804b50a000046893914b2458e78c0009d800011b0a493914b64
            else
              0x2307c9aefc0013af8a80009d8c9f06bbf0004e800009d6b8e9c500f6409d20a01ec815b00c004c8800009913a4500db000009d1c7b2d9b33a71403eae606002765be3d9159335d8001f40003d502b61d206a0274e9005013a0006d8938294d760007d0000fab61d206a0274e9005013a0006d2b470d541819f29460f935cfc0014cbe2500014cc64f835cfc0014ce000009b149db1f6a307c9ae7e000a25f128000a26327c1ae7e000a240000289000013231e55b1f133a2d874e06a02b68c1f26b8fc0015af88a0002b6327c1ae3f00056c0006b580432ad92cf99a1250000a5800004e9db3a9f12a848a00015b4000027432ad9d4f99a307c9aefc0013af8a80009d8c9f06bbf0004ed0001b4269f69460f935cfc0014af89400052c64f835cfc0014b460f9b5df800275f3500013a9f5c9a7c4a307c9ae7e000a57c4a000296327c1ae7e000a500000a58c1f36bbf0004ebe6a0002767d1ae4d3e665a3e3ad295b9f1d128c1f26b8fc0015af88a0002b6327c1ae3f00056cd71d38a01fb04e90500fd83000009d1956e7c74ccd760007e410000fc820006a3013918526bb0003e80007d00035080a0da0c6a5b0030015ad9e0007da8f8f68304cd9e0007cc146b42b1824d9e0007c41a6b42b1826780e90500f7835a1409aec000f682d71d38a01ed06b428230d05d68509f06bbc001110be0d72d9f8008885f06bbc0011b0c74bcab41222000011e2b6060023c40001190ad4d3cbcab45253800013cc6780002797c1aef000468be0d72d9f8008d17c1aef00046add54d3cbcab4726b8e9c500fa7482807d5b0030015b1d228068d019239d75534f2f2ad02200068b0139cebaa9a797956818319f06bbc0011af835cb67e00236d4d453cbcab4724d71d38a01f4e90500fab600c0052c748a01b649bba9a8a79795681135d8001f40003ead87480d40529d2005014a0006d3a400a0294e58b7753514f2f2ad0633e0d778002359a1a15ddd9d5a15c442800011b6625a1a15ddd9d5a15d445280002567c1aef00046da89896868577767568577126b8e9c500fa7482807d8e914036c937751312d0d0aeeecead0af226bb0003e80007d3a400a0294000da7480140529cb16eea2625a1a15ddd9d5a15ec63a41403ead8180089121221a15ddd9b1a15c4420000fab61d21a808e4e90140472732d1f0d0aeeecd8d0aea223a41403ead818008a4000114c28a5a3e1a15ddd9b1a15dc49b13a71403eae218008d1ca2968f868577766c68572b9120000fb30c342bbbb36342b9f188400008d12d230d0aeeecd8d0ae7ce220000fb0000234504b48c342bbbb36342b9f4891e01f6040001e681b820000f2c0f41709f1a00025c58e000011d8220748a01b2810812059c4f8d00012a20000488800012a00008e41000025c56c060025c4e91403630200004bc200004a8d0293e540004ac900009545b00600289000013b2040025466f6541a7ce8000959a00012b29e000052ca6b660c0052ce00004ecc100095946859501353400025670000276608004aae2ca968094f8d00012b00002365b01800952fea27ca800095a9020012abf40ffa500002365b01800958b828b8892a28000095c7ba549d2000013af8a80009d000025400004d276d4a924a74c000056d3e228000ada000046800012a00004a8e4db52a4b3000012aa95250092a7c4a00029616d4a9280ca7d0a0002968800014b480000a57ec1b6a54940a6800011b14d49d1000023615b018009588256a2a5c81800955ea02bd2000013ab6018009d000013ab9030012baf680ac952d801800ad9810009da9af680ac98000de8241185152f510c69000009d5b00c004e800009dd7b443049f11400056c00008d5b0030015b000012a2f6886099f1a000244696cac6344f8d00012c800012a00004aad80c004aba92b18249f128000a59f2a00025696c01800a59020012b3977525630ca537c7a00029653c0000a57ce80009594f000029653c0000a594d6cc1800a59820012b2b77525630cce1cac60914c3dc74e2807da9758942000046be0d71d3e2808917c1ae5b0e9fd40448c20003ebe0d71d3e2808d7c1ae3a7c5011af835c74f8a02351a5e598891000023400011ab60600235ee3a71403e800023400011a00008d5a997966264800011af835c74f8a0235f06b96c3a7f5011b08000faf835c74f8a0235f06b8e9f14046be0d71d3e2808d5baa9979662a5f06b8e9f1404680002356c00c0056c748a01b687433aeaa65e598846840007d7c1ae3a7c5011af835c74f8a0235f06b8e9f14046bf3ab1685420003ebe0d71d3e2808d7c1ae3a7c5011af835c74f8a02374c4b3ab132250ad0a040001e61a0e914036c2b2d0a080003c420001062b60c004189d22806c84c2bfb41214b92d1f0afed14880000955b01800959512d1f0afed1c92d8030014b46eaa25a3e15fda0454b6006002b68080042c5e863dd544b47c2bfb428c0001f4b424e825c857f68496428cbcb42bfb424f225b0c003ec5a18b409ae5b0e9f500fad71d38a01f4bbb83431320a96f3000fab70b02eee0d0c5c8400008d7c1ae3a7c5011af835cb61d3fa808d6b9703a7d403e8e4c4bbb3832b12b9b188800191a016e01e010d007b80800070b01ac0b810000e1203302c16842000707011817b0800011b0ad818008d861000382808000221076273c60004f380001f1812000020d07859c9cf180013a00002740003e10200002795b00c004f2000105820000274746460000adaa000013ab3c5580003dd032d806002762c4a4e78c0009d80003e800042e149528c98000296000046c0006d000013a12551a3000052b9e0c000ada900008d5fc149d9cf180013b2d80600276000087840c290000236713e18d2000046800009d73c60004e9b7b23e18650cab7b23e18a673c180015b549956f647c7431cd9a1142000046d084514e78c0009d80003e800042800012ab1533908492d818008b162bda84e7980012b400010ab0f6a273cc0009500002540000955b018009500008515340f6494e9180012b48100095976a681ec90000052ba460004a8000052ad8030014b204002540000296e854d03db31d41bde8529894837b644b60c0040c261604ad4130b80c004043c2ec0bf95921000022456c0c00448ae030010a00008db02fe5648
    else
      if i < 19 then
        if i < 16 then
          if i < 14 then
            0xa9e24a461605d9c99d996559352924fcd49c6114a6ece4ceccb2acaa9a94927e6b62090b90063e0517004950c472b5631d02b0090b90063606602f806b020000fe83102c178140b08424263c400004b8b1c28004b880001270800012a79631c0a00142200004a9000008d0000fa950c472b56328e7c0300015b4ca0280052d08000296810004ab23155f00c00056cca0280052d08000296810004ac6662ecc70280052800012b000023400021447aa7c060002968a4aa536000056cf8060002b642e401940002146524ed36851400004ac00008d0000fa5a149f018000a5a6040027668000276610004ab3dc5934127c0600029400002969810009d9a00009d9840012afa37164d0ccf8300012b217200ca155454f9300012afd4d38aa494c468a100002358e280046a959234245531cac91a124950c472b563283050a61928f3024400004ab1c28004a9928f30249f018000a5a9924a3cc093e0300014a000014a000014ac702800528000052d2494798130e93a82c638781272420000452c7140022972a4fa2a534a93924da09f4284ab413922256a043a56a098a56a1465caf454cd472e5649000009d63828004e800009dd7b472e56c800011ac7014002b690b900651a17b472e574c38d857a14986c2b2450a9986c2b64a61a9986c342ba4800004eb1c1400274dc54cc361a15f28c8c00015b31c140027670cbb8a9986c342b11a30150d47f401000321024804d47f4029800018f8166a3fa02480f0d47f40bc00003ce0c7672351f6410001b441461e15d9c8d47f9098000368000234c8c3c2bb391a8f888b0000750000244679a29187857672351f312000013af8180009d0001d4000095000013a36b45230f0aece46a3ea28c8c00015b4f8060002b664000276a3e45ad148c3c2bb391a8fb8c0003a800012a68a461e1609d9c8d47d44a99a461e15d9c8d8d47cc4400004ab1c28004a800012baaa461e15d9c8d8d47d44a00036887857672352b1f110843c2bb391b1a958f98853e494342bbbb331b1598880000957c18000959250d0aeeeccc6c56624f8300012b31c0a0014b41494342bbbb331b159880000957c06000295f06387400295f018000a57b928685777666362b318000da30eeecccaac820001d5e61a05ddd99957908000da24a1a05ddd999544450000ea2aa8a4a1a05ddd9995544a3328e812abbbb3328b20ab0f0ceeeccca3c840006d9465e1e19ddd999444447282a021d6441d02e2b220e82c887b6441d0800011af8600023400011a00008e5ca3220922a9eeaa96519106929c232209213644541242a7b946445416451db22f20920996280434b2ac58480875956558b1902acab2ac58c827c300011b105956558b1909f1c00046ccd22cab2ac59489f1c00046800012ac6860012ba45956558b2927c060002966340c002960000468916559562ca53e180008d832acab1615d213e380008d1c926559562c2be44f8e000236554bc943c33bb9b3b2ad2c9f9615f8941ee94e2c6ff80052c1ee9ca2c6ff80052be0c68d80052b1a060014b345ede554bc943c33bb9b3b2ad2c9f96158c2bc011fc027808204ac08f704e170a11c00024448a00003eac509600012a7d46a509600012b39600023751aa307ce92fc00056c60fa4e5f8000ad9cb00011e3088c0002b60000478d0a359f0c00046c82513e180008d000046d0a982d289b28a9b688db4800004eb5c180027400004eda236d422d70d8002b6000046800012b0a236da8b828518000468e4bc9381228c000236554bc938325230502521f191324008c20047a3e3226c802a60000185f0062400ed3528f47c644f9008000da202000c2e802748a01b4404000d8700b5a584d4a3d1f191331015c12807acecab4b09a947a3e3226e2040001f505aec000f8c0b5c74e2807c60519d9cd9d9569613528f47c644ec4100007cc10000f8409d20a01f08158786767367655a584d4a3d1f1913f1080003e20b5d8001ef816b8e9c500f7c0acbcac3c33b39b3b2ad2c26a51e8f8c898c228c1f26bbf0004c8be2a0002646327c1aefc001322435c74e2807ba04e90500f740ad80600274683a4500d8e02502469e5e561e19d9cd9d9569613528f47c644ca128c1f26b8e9fc5013cbe274a82809e6327c1ae3a7f1404f274802809e5aec000f6c080007b6056c3a40d404d89d200a026c4000da748028098c1395ed953cbcac3c33b39b3b2ad2c26a51e8f8c89a42
          else
            if i < 15 then
              0x5a08f020000fb0a162401f61782e0c10b0800011a285824023440001110a945163e0600027691296534800004d3193e1e00027632c00013b19600009d8c90bc12013a7b796b4b28c800004ebe0600027400004e800009d42c04804ece685ad2ca333e0600027690b012013b2aa9650928c9f0f00013b19600009d8cb00004ec6485e09009d9796b554b294a926a85224a26e890b048046c9154291251174400004aa1604804acaa944524b6650291332829121a119890800011b49886846664400004ad3c54cc434233525c817c0254311cad58c3d009e80251b158c8c320090b90065d014254b188e5fac65d0100066e050952c62397eb18760142e40187601654a46362b1918e40200066a0400196c052a188e56ac65b014a862395ab18720100061c8052cac2ba5231b158c8c288090b900659014254b188e5fac65901000666050952c62397eb186e0142e40186e018d0c6b2b0ae948c6c563231220484a96311cbf58cae02950c472b5632b80dc1280a4eee8d0c6b2b0ae948c6c563231a2090b90065501000655014a8623941ab211814a8623941ab21505270d02eee8d0c6b2b0ae948c6c563230108484a96311cbf58ca603a0950c472b5632980800042608000421025250d02eee8d0c6b2b0ae948c6c56323030890b9006510100002561000651014a8623941ab20f814a8623941ab21104a8a4a1a05ddd1a18d65615d2918d8ac6460a12849400028947358f42c3e4028458e05000a1173d8d42c3e402844842e40185a014a8623941ab214000214001944028a4a1a05ddd1a18d65615d2918d8ac6460a14a309a54311cbe0d594b29c22950c472f835652ca708b9ac7a12a58c472fffd653329c22c7254311cbead594cca708b9ec6a12a58c472fffd653329c22950c472f835653284a96311cbf58ca950c472835642800042a54311cad58ca000014e218345250d02eee8d0c6b2b0ae948c6c56323070d29c22e6b1e84a96311cbfff5944ca708b1c950c472fab5651329c22e7b1a84a96311cbfff5944ca708a54311cbe0d5944a12a58c472fd632a54311ca0d590a00010a950c472b5632c145250d02f6eee8d0c6b2b0ae948c6c56323070a335000056d4e7b1a8583e402b5af0500056b1ee6a160f900ad94e11735944254b188e5fffaca594e116512a188e5f56aca59462d1494340bdbbba3431acac2ba5231b158c8c2434674000144a212a58c472fd632a54311ca0d590a00010a950c472b5632c145250d02eee8d0c6b2b0ae948c8a6c56323070a335000056c2450000ada9af0500056d42c5b5a24536a6a1250000a5aa6ab5a28f4536a4000014b092800052800005280000528000052b5e140014a000014b42b5a28f4536a646bc28002958f7350b0f900a5a64b5a2361864000014b0935eb40014b0931ee6a16bf2014b092800052c24e7b1a85afc8052c24a00014a76ceb5a23618a694e116bd2a188e5fa6aca594e1163dcd4254b188e5fffaca594e114a862397c1ab29653845cf6350952c62397ffeb296538452a188e5f06aca59db5a9a23618a528c26d7a54311cbf4d594b28c26c7b9a84a96311cbfff594b28c26950c472f835652ca309b9ec6a12a58c472fffd652ca309a54311cbe0d594b17cfb5a9a23618e66bca00091163dcd42cf90091120419b1422d7a54311cbd3564b308b1ee6a12a58c472fff592cc22950c472e0d592cc22e7b1a84a96311cbffd64b308a54311cb83564b88dea549af280024963dcd42cf9009240000925cf6350b3e4024900002545af2a7508b5e950c472f4d592b08b1ee6a12a58c472fff592b08a54311cb83564ac22e7b1a84a96311cbffd64ac22950c472e0d5926336cea9d98e14002562342a8aa114a86239706ac9566a985d2000013a00002758e0a0013b08a54311cb83564ab5e54c29200002558e0280056d254311ca0d590a000cb067de54c2b335e50004ab1ee6a167c804acccf6a26bca0009563dcd42cf900950000255cf6350b3e40257553de939ac7a161f2014ac70280052b9ec6a161f2014b212a58c472fd632800042a54311cad58ca2f2a9ec9485c803108080031080a54311ca0d590782946c57a090952c62397eb187c0784a862395ab187c04c1409b15b21217200c3a0200008d100061d014a8623941ab214c948c1409b15f221ea392918281362b1129af28e4a460a04d8acc4000014ae6b1e8583e402b58e0280056b9ec6a160f900ad90b900650006540cfbca392918281362b51a6bc140015b5367de51c948c140a29b15b8b5e0a000ad63dcd42c1f2015b39ec6a160f900ada533ef28e4a460a04d8ac61c66bd4001130b1ee6a16f9008984c1960a04ac909af50004442c7b9a85be40222100004442e7b1a85be402221b312505025748b1af14001322c7b9a858f90099121b15000478b0c7c5a85be4023c596a6624a0a04af92000013b1935fa8002763263dcd42f7c804ec6580002763273d8d42f7c804eb64a0008d18cb00004eb1f26a16f9008d11ebca9989282812b11000009d6bc50004d2c7b9a858f9009a400004d2e7b1a858f9009a5b15000458800009d63e2d42df20116335d0a9989282812b119af140013ac7b9a858f9009d9cf6350b1f2013ad8a8002358f8b50b7c8046daaa9989282812b1129b2500046c6580002758f9350b7c8046bf54cc413b1f9b1588945afd00046c58f7350bfc8046c600011b173d8d42ff2011b6a662564a09d8fcd8ad449af0a000a563dcd42c3e402966c940011ac7c9a85be4023596f2d6a662564a09d8fcd8ae4560e42c13b1f9b15f210000229a4bcac2c13b1f9b15988800011ac7050009d9544bcac2c13b1f9b15a89385823f362ba4254979585823f362b11152aa5e561608fcd8acc490952c62397eb199814a862395ab199812ec7e4e48242e4019881000662046605d8fc9d9090b90065e0400197818cac940bb1f93f22a8da3959281763f27112000013b19600009d000013ab776b472b2502ec7e4ea26bc140015ac7b9a8583e402b673d8d42c1f2015b3800013b51f3aeed68e564a05d8fc9dc64a862395ab19140628058024254b188e5fac6430142e40190c066010e00e6026350be401c2816350952c62397fac70a05d59d8f409a00001c1814a8623946ac706063a33b1920a100010582e860004160b1a85f200e040b1a84a96311cbfd638103211d19d8d9098d4254b188e5feb1df052a188e51ab1df050b900639014200018e4058108e8cec6c898d42f90077410001dd050952c62397eb18dc052a188e501ab2552a188e501ab2552a188e56ac63701000024444e423a33b1d24c6a17c803b608000ed8284a96311cbf58ca950c472b5632e08474676330a44c9217c803ac90007556a08474676330e498d42f900750001d4423a33b193d2283dd16350bfe402545d0500025461173d8d42ff900951a0c14211d19d8c629141ee8b1a84a96311cbffd64aba0950c472a8d592b08b9ec6a12a58c472fff592a950c47280d592a950c47280d59210a4d1423a33b18c72507ba2c6a17fc804aba0a0004ac22e7b1a85ff2012a00004aa000012a28a11d19d8c63941ee8b1a84a96311cbffd64aba0950c472a8d592b08b9ec6a12a58c472fff592a950c47280d592a000014a950c47280d592a31e8a11d19d8c60467c4a000295d183d8d42cfe4029683dd26350bfe40255d25000255d28a11d19d8cd8604529be2950c472f435652ca6e8c1ec6a12a58c472fffd652ca6950c472e035652ca708b9ec6a12a58c472fffd652c1ee9b1a84a96311cbffd64aba6950c472a8d592a3ba14508e8cec66c3063209585846418a45000012a950c47280d592af1452b0b08c831c9254311ca03564a8958584643618e4482561610ac62913e2a000275d183d8d42dfc804ec00004ab8514ac2c2158c7254e8600042d3ccac2c21b158c7227414000957ba30f0002540000958400042ba0a0004aba0a0004a8dd3cac2c21b158c089000012a00004abe340004aba180010a00004a800012a6ee9e561610d8ac60c4e8280012af7461e0004a800012b08000857414000957414000959acca7958584362b1831a3aa8242e40183c07200060f01603aa8484a96311cbf58ca950c47281ab2352a188e50356452950c472b5632800023445bae8a6450952c62397fac758a54311cab563aa6d045ba92484a96311cbf58ca950c472b5632a07530d099142f900758a000eaab1eea60489d06350bbc8046e44283a8c684e831a84a96311cb7fac8d4a8623940d591a950c47281ab2352a188e5035646a4c8ba8c1227418d42ef2011a00008d000046c00008d14722ea30c9254311ca06ac8d4aeae4304850752b18242692a023b4950270692a0a81000065092a126c5a4e8b2d545a492529e000052c0000269a000046a85e5545a4b29530000295f00c00056d404000a59df1ef2aa2d269aa800011a2aa462d2592a704930d0800011a64524c09104927d0
            else
              0x519600009e71800036f0879465800026900001348000099100036a160240264400004e9e8c8c00015b00007d42c012015b43d2160240275ca29480000a50000fa858048052d1945519600009d8000db34d528c980002960000fb14d5485809009d9a2a9246650a00036c5b32890b048046d1794200036a1b1af68519694635e645165408716541521a156490aa0001d5821a156491421a1564fd9135850290d6141000042a1612010ae1a156090a4386855824400004aa1604804aba8a7868558a4b85c2350140003a8c68622324080003ecc4d0c4464820000fb800010aa160da1888e9080001148d4b49c2c1b43111888800011b2a7a596938583686223512000085842c1b4312691f216b047a021ed0c4b046c813777668645857554b362371052d433bbb34322c2baaa59b11c8843009a0380943c244c080003cc20001fa142c4803cc20001f660b2a1121542000045200008d42c120114800022c642a89f0300013b00002340003ec0003aa0c2a952159b42942159b4400004ac29e8615999242c12011b4855ed0800011a8589007d942157b4545950218595052a402ce850000236402ce88000095800075798059d28b0a052aac2824000085b0eb1a10000234cbcb43ac3229121dcd6090800011a8582402364c4b43b9ac5226244365010000ea859200ea0003ac686436240a7c68643624139f80010aeb0cd0c86cc85000042c979686686436e4545936d0132014b2bd00953013413020000f583a00006a6046041c100007a4100008584000d440a1612010b0800040209c22041410f1000012cb9e60004b8b9e60004ab9e85992012e23990000124800012a00004aa1604804a9dd2800009573cc0009573cc0009573d0b32402566798b485812012addd44e7980012ae7a1664804ab7752844c000296a45ba77d4a708b9ff80014b29b9f980014b29b9f980014b29b9e85e648052ca6e7e600052d35d3bed39e60004aa2332880000957514ecc4936451486c8a40001f6282a0a654150a000046d98924124485848042c4c141329828559892302454cb534f3124614968222c28100007d850b1200fb0c77765824121609008f100034a0f061a09ddd96290889f61a09ddd96291000012cbe0c0004b200004adaaa7868277765811294f0000296a42bcaaa78682777658314a7800014a000014a000014a8580480528000052d15e5553c3413bbb2c18d6621a09ddd96391549d553cc43413bbb2c1890d43423bbb2b9b1a8884a1a11ddd95cd8d444519600009da0000faf34b0d08eeecae6c6a62519600009d000013a0000275f0300013a0001f4db52c3423bbb2b9b1aa8a8c8c00015b3200013b38000fb19e00009da9726da961a11ddd95cd8d5c68ccae6c4810001ac62eeecccae6d4829f21209ddd9995cd8442800011b262521209ddd9995cd9445400010ac15331290904eeecccae6ce240000276000013a00010a2cea662521209ddd9995cda4538049f011c0f0270f042c100004142858480414200010d0ac221844c400004ac238000488c2285e12012227b52a400004a800012ca1604804b32f2a7400004ac23800049308a178480493399d53b485812012b2614522c1a8800009595507a400004ad2eeaa0c9552167ddd541b34935414889aa10000236931289a48800011b1a998944d6490b090085922a829111542000046a1609008d931288a48
        else
          if i < 17 then
            0x29f62e0b4400004abe0c0004adaa8b8224a718245d09ae41d6935c046b54ac122922098a09f1ed33429c661ed3091060a04ccc1410838730d0a11c0002562286197873024508b5c83ad3b5c04ab5c83ad235c04a800012ad720eb48d7012ac54d2f0e60c942380004a800012a00004ac00004a9b9a6978730a508b5c83ad3b5c04ab5c83ad235c04a800012b29b5c83ad38d7014ad720eb48d7012a72ee69a5e1cc39a9a25e1da0c191000012ad720eb48d7012a00004a8a597876830a4a32f0eaa60c8a670eea60484900db402991615900d9901580000eb1a199615900db9025062767368665856403631040001030f060dd9cda199615900d94428000214c841bb39b4332c2b201b388a12a00013b2000022c4000d908a490837673686658564036912a5292420dedd9cda199615900dac4aa1292420dd9cda19961591500dac4800004ec25400027400004ecbca49083767368665856454036d142450000ad9cf0600056c00004a8cfbca49083767368665856454036f1a000085106ece6d0ccb0ac806c3ee2142380004ad000023670938376736866585640361f91145d9cda199615900fcd94414c90906ece0d0c8b0ae7e6c564631a21068645a5857362b23185102971c1b1a19169615cd8ac8c62441000042d21e11c1b1a19169615cd8ac8c63442fa00dc014b008000df602b400001a6a0158090b1200fdc08001a6601dc01816c00006f7017c043c1000043208001bd4050b09008641000083a05e110a0b03c087880000965ae180024616b86000956b90b1a4024616b860009341626400004920000484200004aa1604804842000049609dca80000956b860009716b86000956b90b1a4025c5ae1800249066796b5085812012a33685135c3000498b5c858d201262d70c0012ada14a1130000a25291ae5a3529c22d77b00052ca6d76300052ca6d76300052ca6d76300052ca6d72178d2014b47b968da90b00900a5d7352d04a94daec6000a594daec6000a594dae42f1a402969b42e6a5a19a86b86000954459510000126200004a9d3d32c92400004ab5c30004aa1dc53d32cb2844600015b4d70c0012a0003ac81ccb8a7a659a6844c0002960001d679b8a7a66359a50898000528000052c0003a80000528e45c53d331acf310da1674508b00009da46a7a6685964a11600013a000027400004edaf69e99a16690000052c2230000ad800009542c240202194342f69e99a1679a11c0002560d0c6b2489ac28a6b860009543585295251453491000012b24a28a692400004aa16012014b1dcca28a6b2844600015b000009da40e665dcca28a6f30001af404a078270d0f043c200004542d71800235ae30004742892aa2000044c200008da000011a72aa400008d6b8c0011b1935d980026c5ae3000469dc4aea6b8c0011a00008d800075478dc4aeb5c60008d000046c6e2550496b8c0011a00008d8000751b895302654a000056c693935de6000ada326bb30004e800009d88b895413066000046b5c60008d72aada535c60008d8000759e6e6555890000052cd7180023400002940007500000a51ccc8b99556a6a6d0a135c60008d6b8c0011ae55a34540003acf32ad1a4d718002351161429514542000046ce5947452b26a2e8210000085d0f089a8ac848581201248001a54051cbc3c226a2d2284580004ed23d3d2cbc3c226a2889425e1e113529179119787844d4a453f1114db4f492f0f089a948a7ea240000275ae0c0013b6f69e925e1e11352914fdc5088c0002b6000046c0003acd1a1997b4f492f0f089a948a7f634ad0f08e69a8b48500002374c49c3c23ab9b82291a889605bc0ac00003ebc10800004242e0d58400008f16b8c0011e20001070800023562c6b8c0011b29640000269000046b5c180027547800004eb5c60008d800004e9749a149ae0c0013a9a150000eb4f2d0b4999425266514a9a9198926b8c0011b00004293f50a554d505000042d87844d242214bc9c3c226d221e979387844da4ad7b712f270f089a22844600015b000042800012b0d0ccbdb8979387844d51a11c0002568000759a25e4e1e1134ff914d1540926a2e811e3aba26a2b20a43c23aba26a2f21425e4e1e11d5d13514c44859200ec8200068901c801b11e80860681119188d88d9020000f0820001eb050b1200f0831d9d59188d88f904a120890b08eceac8c46c466210000226142c120113080002364b49c2c23b3ab2311b11b88
          else
            if i < 18 then
              0x400004ac2380004ad6aa52120d920000255cf0c000a5a5e554a4241d280000296a42bcaa948483a62126a8273d80011b489089ba139ec0008d0000468000236931089a48a74580011b4895331089ac921612010a34245505224222e8400008d42c12011b26211149121609008d73c60004d28859200ea00010b2c54cc4222b2400008d73d0b192013a85809009d0001d50b09008542c04804ea0d9d4cc4222d2800011a0003aa1612010b2160240275e6a662118d1692a04a45d050000ea00010b38804a45242000046b9ec0008d0001d400021400011a24e012915915395249c02522d240000275cf180013a00002755dd249c02522f28c8c00015b39e3000275cf600046cf177492700948bcce7e00042c25229f9208b02ac986809c12c986814caece6b260c8210000085b0eece6b2614840003a900001e213a4500db0978776735930e4508b00009da469c97877673593011284580004e800009d800004eebd9c97877673593031000009daa33433af6725e1dd9cd64c1c69075a5700da865e1dd9cd6514c04452100025665a49787767359453031284bc3bb39aca29f9818880003ec21dd9d5cd64c39092045810400001e70560a87042c20000458800022a19627c0c0004ec00008dc3554fa5193000052d000012a00010a0000275e2f2daaa9d9464c00014a000014a000014af80c00052800012a00010a000027682f2daaa9d9a32c00013b3e060002760000851554e7e492cca148d9945000012ad994800004ec00010b3c332800004e8000052be0300014a00010a000014b40ccb4991427c18000959119144f8300012a00004ad1914800004ec00008d0000859e191548d2941000042ce1e112890800011b0979687844aa45922a81234550538784452421291740a1d5c52915904859200e62c45951302405488b2a26048100007d0000fa8589007d8eeeab2a26148290b1200fb19d6544c190242c4803e8000eb2c3bbab3aca89872095956513064043da195655944c39026eeecd0caaca26846620a84341bbbb3432ab289a11b8853249c84341bbbb3432ab289a11d88b100f805804180ab8080007020620b810000ef820006d6042063c10000ee82e00006d20400021e17840001eb04000d2a02450c5880003ec000693010000259000024c4b273c300029600008500002561b5542230000ada00002540000294000da18d6bb00007d89aa8a11600013b0001b41aa9130513318295af4c34e7830002b600008311a17a604c0001f4000da349aa1508001d47a4e493491000012b08001d66a9a393924da480003e8001b62bba9a393924de50000ea423f50508001d594fd42a10003ad98933f24519600009d80003e8001b661a9a398933fa480003e8001b46534ff4100007d00036c60e0934fd90800011b0001b449c941c1269ff22655850200036cc6eeecb048220000da00010adddd96090a90d06b2b0c8a00036ca9e961a0d6563927c92000296000085000013a6ded69e961a0d6560c54868359584da4200036a9693868359584d1115c045032e05a00001e306e0a00036b83c2a000021400011bc29e2000025400021400011b000012a2f2000025521a000013a0006d800002964705694f0000296260a94d800015b52a6000052bf64186c00010a00008da728a2000368ca2a88000db1a5a345249f018000a580003e800023616f6b4b468b4a00036cc27ea1400008d127247e489159d413878667242a43c33392200036a63502647774632414e1e19ddd18e908a028049655d59019012830b4332cabab207205400007984bbb9b4332cabab201882c0000f10886827773686659575640710
            else
              0x1236474e2807d920007d8a354e980000ad9ae3a71403e60800012a748a01b600036800012c951ad35c74e2807d0000254e914036c0006d00002492a5a3d4d71d38a01f40003e84c511d228069b0160982899a8cc349351986a80000953a4500da0006d9828cc3680000953a4500da0006d78a5a3302540d4c34508b00009da0000851426a60494748a01a3404000da4213ba84d89d38a01f628001f59e5a49dc914d89d38a01f628001f5eaa5a49dd92800011b0001b42f6f2aa5a49df94748a01b62ee61a14665051d22806d00036b084cca136274e2807d8a0007d669692662448d89d38a01f628001f7554b493332529e000052c00008d3a4500db0001b4000114abdbcaa969266e5400008d3a4500db0001b400011aaaa5a52499a928b318684c92d24cc60c8a9552d24cc6149400008d3a4500da0006d982f6f2aa5a4998c04555958d02181e0455958d0400010082000106828584804020d5958d0b842c09009384e9140341e00b80001a0f0042cac6888920007e41479c595824800004f285809009e648001f705e71656094e980000ad80002050642c012015b0001b4671400004ec2230000ad90b0240255e670d76920007df4939a5000042d40006d34939a8000214000d6c094551490002159a8d174a9200042ea345d5485802402b6328d17640003681f51000040c30001b4508fe90000428001b41f8fe8a480010acb467e3e495665050001b53328514000856696926624545000217554b493332529e000052d1d22806d85ede554b49337294d800015b4a9800014b44000fa8fa1837b79552d24cc63465504c21609008d13a4500db40001b432a8522cb45b292200002550b0240256d54b45b2b2529e000052d521dede554b45b2f294df06b8e9de280a57c1ae3a478a02940000295f06b8e91e280a57c1ae3a478a0295f06b9075a47ae0294734336f6f2aa5a2d94c6a436545d0a0ca3fa138040748a01af04000d78282b0a3a040001ea10000ff09d22806b4142c4803fc20006b412ece6b0a2c8242c12011e3c3868276735851e424210e5a561a09d9cd6144c4400004aa1604804a800012cba796958682767358515129cb4ac3413b39b32c28a88a90b1200fa0006d60a9a798957366e49ae41d6935c046b5c7498a0235cc4ab9af32298ea69e6255cd7b921b7356d0a4698967356644c2162401f4a62814cae699a0a000085b0f04e698c8400008d5312f0f04e699c890b012013b2a9a598978782734c31260e9140369415029b9a0e8265858273416420000859c21609cd0591400010a00004a8a9a185827341e49c131074090b480369714c4124120eb4ae01b9404e9140372809d22806d38051a28041404f008aaeaaa268c8080007030142c900703010001d3406b4322baaa89a72048584804220c41d0276686457555134110490333b34322baaa89a0885a0000089c1cecd0c8aeaaa2682220001d1405842c04804cc200010a748a01b4c03b34322baaa89a089464c00014b24e0007430191dd9a1915d5544d04519300005280000528000052ce0007410142c024029400002968eecd0c8aeaaa26823464c00014b4e00075bdb3b34322baaa89a18a00000a5aa45d1b67668645755513451932437668645755514534312000013ae78c0009d73c60004eb9e858c9009d1cb9ae76686457555145347152160240275bbbb34322baaa8a29a2894e78c0009d4476686664575551453451273c60004ec0003aa1612010b8c35309043ec939e300027400004e8000eb21612010a0000274db54c2410fd28c8c00015b000009d3a4500d8602326daa612087f99cf180013b42a61208fc7e9242c0900911000085204128aa469c82d2000013a00002750b012013a00002775ece41129d3000015b000009da91742f672099a5043fa2d0904fe4852342413f92200002550b02402575542413fb24346aa0b0c2419a921466242120cd69142540002760001d4000095000085149312109066bc946120d28d590a11c0002560000468000428989384834a35e44302c08460a08000201050b0900804100008241460a110e7980012a343848931286048800009661173fc00093184700009318470000928611c0002561142f09009284f6a66250c1920000255cf3000244400009110000246100002550b024024619795331286148000095845cff000259847000096611c00024218470000958450bc24024219ccea9989430a673cc000925290b02402564a1868a1173fc000958470000958470000958470000958450bc24025654ca1812443ecc4a4318322000025400009542c09009595531290c6149000012b4bbaa98948630e521604804ad21612010b4b19f775531290c6023525218c091508e00012a8b31290660c8
      else
        if i < 22 then
          if i < 20 then
            0xa000368000429a9989787807570664a4945912b0f0d00eae094928a6210001b400021669989787868075704a4945711587848075704a4945310a6d989787848075704a49457114a8eae094928a7fc8280002163ab82524a29ff210000235ae1800256c0eae094928a7fc8a6c86000959b68dd5c1292514fc44800004eb5c1800275b2180025400004eda375704a49453f114d70c0012b075704a49453f30111422c0002769b21800255b291d5c1292514fcc0c4a11600013a000027400004eb5c1800275b21800256523ab82524a29f9818a13600013b35c06000ada610002769291d5c1292514fcc0c642c4803c608c1904c09ae6000871e1411b04d730004288000428800040c285848040c3b09ae18002560000fa8581201222748a01b2700481891b21800256479c52000013ad90c0012a85809009d000013af38a9b21800256f4939a501f51621612010ce7650521609008d83b28400010b393b0fe84d73000408919d14135c60008d80003e9d22806d83a284d89800234fa5e2dd09136260008db554bc5ba32541d9d34141000214f61dedd9d19090d2940b86e895a09ae3000458b000010a60dd12890a9b1300046b74841ba253220000255ae18002540000956c4c0011baaa420dd12a926b81800296379552106e895ca6b86000957c0300015b0000052800023671c8c6bcaa9083744a31a506e8ac94c8438e8947e48290ee8947ec84d70c0012b00007d3a4500da25e1dd128fe91145502109b1cd17410000438b5cc0010e200010b21dcd14909ae6000858890a5e1dcd1591000042800012ad70c0012cb5c858d2012cb5c30004a9dd34bc3b9a2d24d7300042800012a00004aa1604804a800012aae69a5e1dcd17942800012ad70c0012ad721634804ab5c30004acd65e3534bc3b9a288c00010b21cbc3b9aca2d226b9800214000095000025553cbc3b9aca2f251ddcd149052143bbb9a2b211e01d22806b7c0169281a010001a68129281a02a8111918925019020800003e60c7564624940a415608b08eac8c49281c8400008d7000004642b2d08eac8c492802227c0c0004e8d000004a800042c260d1a7968475646249403127c0c0004d8800009b1000025480000848400004e8d9d3cb423ab23124a0289f00c00056c00008da41b3a796847564624940519d3000015b46460000ada859d3cb423ab23124a0a038ce980000ada800004ec159d3cb423ab23124a01838d4f9980009d9f12d08ac4a0000256000085865a11c492800011b50cb423892aa8200014b402000a5a1000235b1912d08e2ccf8180009d800009500008532d087e49400008d80003e9d22806d12d08c648a908bda1521cb422f122a15129410000418d2152b42a4595854a24400004a800012b2d453cac2a552500007da3a4500da17567514f2b0a942294d800015b000012a00010b0000052960dd59d453cac2a518cd652b413ac2aca512156621565299150d15409151541658745d08000114c0001f66897874524400008d00002560000fa00004a8a7a1978745a4a548771452420948ba05363ab8a522b20a00008590eeae2948b48529cbc3bab8a522f22800009572f0eeae2948bc92169006e7807580cf0048800a01a15920120eb4ae01b9a013a4500dd202748a01b9a013a4500d4780295d5500d0ae9016c1c80e4022b2312baaa01a15888135c74e2807e416b8e9c500fdc0b5c83ad3ae01f905ae3a71403db80bf3b3ab2312baaa01a15a8821800003ee080007ea050b1200fb820001ed40570a3000088417c700011082d71d38a01f505ae3a71403f302d720eb4eb807d416b8e9c500f6602b89ae3a71403f1020001f8814c3a4500dbe020006df012105935c74e2807d0000fa000027400004e9d22806dd0142c04804e8001b740400004f256aa9ae3a71403e80007d90b012013a498a4d71d38a01f40003ec748a01b4000db120a921602402644e914036b80900006d701260a4cf6a61a9f46d4c098c1f26b8e93f14056be228000ad8c9f06b8e93f14056cd720eb4eb80794142c4803ca0800009d3a4500da0006d58d1b7b53066601a9869424a00014af9460d71d2fc5014b35c74e28078410000f0828f1666a604a1250000a57ca306b8e97e280a500000a58c9f06b8e97e280a56b8e9c500ff080007f84000029682ccd4c098599d1a98328c1f26b8e93f14056be228000ad8c9f06b8e93f14056ccb9366746a614d09500009d7ca306b8e9fc5013b35c74e2807d0000faf0946a60494254000275f28c1ae3a7f1404e800009d8c9f06b8e9fc5013ad71d38a01f40003e8b64a35306535c74e2807a85ae41d69d700f50d8550a43a4500d7e020006bf01210a5a561491000012a00004a9d22806d42c09009500036800012c953d1cb4ac2d251d22806d00036a296958541644d91d38a01f648001f59e9e8e5a5615079242c09009113a4500d6e0240001adc04cb4ac29832266a7a396958530e4ad7b4f472d2b0a60227c5ae3a45c5015b4d720eb4eb807a50b1200f4c00004a9d22806d00036cb1a17b4f472d2b0a6063425a5614d4c2917e0559502481ae3a71403fa0b5c74e2807fa05f5654168000040e0b5c74e2807ec16b8e9c500fec0d59509ae3a71403f20b0748a01a9c04000d4e034214b4aac9226c8e9c500fb24000fac8a7a3969559a4
          else
            if i < 21 then
              0x42780004aca7800014b29b5c83ad38d7014b29e000052cdc83ad235c04acc40009595b5a3a19787827573646249453f2cf1a52f0f04eae6cac8c4928a7e596229561e09d591892514b0c42000046d6621e09d591892514b1444b0124170120356040001e705aec000f3820001f5040003c702b054186834e1000022c5ae300045880002221000046c2320a26b830004f380001f40001190c320a53e0300014b000009d6bb0003eb5c60008d9c56d21a6b81800295f06b87800295ae06000a56b830004e80007d000046b5c0c0014ad3d0cbb69066a0000fa00008d7b9059d2a2c6a1535d8001f5ee418f4400004abe0c0004a800012ad760007d3a6a1906364925284d70c0012b1934ad136430004ab349a5694d90c0012baf64d2894f8060002b66bb0003e800012b38dec9a5133e180008e60000fa8fd429f1c00046cdd287fa20000255ae1800255f1c00046800012baaa8650fd92840007d3d753fd0b8932a8130195416408002045fa09ed9490a000046c08002174c413db2b22000046c0001f6353433104f6cbc940800216c1c13db2b215195474104c493e34640a5d706c4c493e34e413000010b61e11c1b13124f8d0c42000046b5c30004ad8a5e521e11c1b13124f8d1c4536430004ad3754524bca43c2383626249f1a589000009d6b830004eb6430004a800009d000013baf6eaa2925e521e11c1b13124f8d3c55464bca43c2383626249f9f1a4889121e11d1c1b13124f8d1442a4c4a43c23a383626249f1a488824a09f1a32049c1b12504f8d39051e383624a09f1a721000023692f28e0d892827c6862211005f003a4500df7802878040006878050b480343c020006ae804e914037da00bc04fc00001ab60138116000007bd010201130400010240a161201024080007bb01000087e05309a0c801010d88000092c10000257050b024024b040000956ca53c0000a6700000956b818002844800008542c024028e1e0e914037c200b806844600015b4a9800014b3680c0014b420002551382b088c0002b69530000295b406000a5a100012b39383b422600014b4d89c55089800052c858048051286a2a844600015b428600014b2232d4768000214000db216012014b24aca3a9ae06000a253242c02402998c305422d71b00052c22600014b089800052c22600014b08a16612014b05ce30da844c0002961142cc240295d614c354d70300052d089800052a2c1986a844c000299c42c090095a10b4803680faa850c000289a21644804ad08c6ba1f261430000a58cfc6ba1f664975003e4a536000056d50000052b4e75d400fb34a7800014b534dd4c400fb2a1130000a25000020104dd1f8f9294d800015b50a1800052b7e4dd1f8fb3000012ad70300052d0ba833f1f652833a28b00000956b830004ec00010a41d22806edc0107452844c0002969c00009d6cc30004ea22b9d350898000528000052ce00004eb6618002768d1ae7426bce3a694dce875a55cd4523b9a9000009d42c04804ebdeb9e80002150b0048056c748a01ba70060d0bd732642c090095ab6288000214000da84e2d9a200008500036caa291c5b1920000fcc0dc1135411c0f02326a840000894118000011682d2f289a48b000011ad70600099123810297944d24aa64000275b30c0013ccd00011ad8b597944d64000014a000014ad70300052cc80004eb6618002699a000236916b2f289acc00008d6b830004ec25e52093592a72f28b09ac9464c00014b4c80004ed3080013a8f712f28b09b4a3260000a500000a59900009d00000a59840009d9f46e25e51613799ae0c0013b5097944d41649ae0c00132243089509a604935c180027400004e80000991a5dd4269832000013cb5c06000ada8e75dd426985335c06000ada6cc30004ed2e75dd4269f987354a8854d30649ae0c0013b3a8834d3064a3260000a5a6cc30004eb6ddd441a698528c9800029400002940000295ae06000a56cc30004ed2ddd441a698530000235ae18002560000853a4500db0714dd15734dd0919cd37456aa734d2480002163a4500db0bcaa734d6555b137428b626e8a9200012b3751b62692485848041c2e00001fd05a2a82611915420000448a160900891d312e8a48aa45a998974564800004e800009d42c04804e800009d5baa9989745a53a600002b642c12011a85809009d6b80c0015b000042a16900681019619b7553312e8bcda0d17426b860009590b09008115312f068ac8a9b692625e0d1692000013ad7060009d000013b6f292625e0d1794d7018002b40002150b48036cf19f7949312f068a232804a45d04c70db0900948ac8400008916b8c00112200008d1b312f0900948bc8a400036f0200010e334d4cc4bc2402522889000009d000013ad7060009d000368000428800009d36d53312f0900948a62
            else
              0x129e00005280000528000052800009d6bc280029682e6512904c29aa6f94634a3064800004eb5e280027400004e800009d7bd94634a30a40000276111800056cd7828002b60000fa1a17b28c69461cd494684a3064508b00009da8ca342518325000023700003ec04a332518322000025611c00025400011a00004a80007d14f4328cc9461c9422600014b35e140014b1d22806d1674f4328cc946022a11c00025600004680007d128cc947e6148a928bc9460c8a11600013b23ca2f2518324d7a8002321900815709af500045c200008b8400011f0982cb289af140013224000041903c40006a5a0042594a9b3140013ccd8ae96d52b5e140014a000014ad98a0009a40000296915d2db4d98a0009d8baae962546580002768e914036cf32ca3a519600009d000013a00002763a4500da00002746d659449546780002769900009da4e2000295ef916b2ca2cd000012a748a01b689963ad20000858000da2599744d8a80023656a79c96656488cad0a1400008da7a9668d1000012b00002340000950000254a9e8e59a19200008583432e84450599428c0002347a419b451800046daaa9e419992a3a4500db34de5553c83352ac03326253214db00cc9894c8a55664c4a3f642800011b5993128fd910000e8203305a08f8400008d8441f10000235af140013ce105954e00011ad98a0009d6c5aa800002940000295af0a000a59c000235b3140013b48b55a9ac2946580002764082a5193000052d19e00009da9840009d6eae41d519600009d80000959a1790749af28002444894028aa500008d6c8a000956fa9a38024800004e800009d6bc50004eca00011ad9140012af7b534700caa62000276610002768be85ed4d1c0534b900b1a2d04a10f4128ad555304495200007d69bcaaa98264000014a000014ad78500052800005280007da0de5554c13335e140014b00007d3795553047f4a536000056d368140014aed8d795553047fccf00000e2a02d31174168232622e8400008d84c32622e88000095c2000021780000fb82d0988ba400004a800009d000013ad78a0009d000085000013a0001f5042cd3114954c40004ecc20004ed47c6b34c4566000025680003e8a971d2552c7a4edaa58c9400004ab5e0a000ad80003e8ccb6a963666bc50004ec0001e904549fe935e50004ad0000428805136450004ac84000959da86034a6c8a000959080012a00002775ed0c012a6bc140015a748a01b688d0bda18066d04a14ad04a200002573554169000009d6bc28002968de554112a9b40a000a5a0200052b7e45e5541330ed549411255bdaa9282653a600002b6a43d0bdaa9282a6094a0a7584804a2422000011b61201289124748a01acc0668a984804a64800004e800009d6bc50004e9d22806d000013a2d6a612012a951d22806d854c24039a55251d22806d9a21a120129916c0a88a59a049000007e418eae48a58c826b9075a4d7011309800007dc1d00eae48a58c84f830001222470d720eb48d7012e20001028200008d8506622dd5c914b3913e0c0004b200004b200004ab5c83ad235c04a80004060800023211a3988b7572452c11294f00002969ae41d691ae0256000046b8ad68e622dd5c914b0c529b5c83ad38d7014ad720eb4835c052b5c83ad20d7014a00004ab5c83ad20d7014ad720eb49ae0235a7976b473116eae48a58a34d720eb48d7012a00010a00008984cc45bab9b92296088a9ae41d691ae0256000046b951c5c3c239d24d720eb486b809d6b9075a435c04e800012ad720eb486b809d6b9075a4d7011ad3b8a38b878473e5522e1e1195911000010ac3cc3c2289210000235f0c000468000428000234c943c228b22aa2e8e4a1e114692000013b19600009d000013a0000274ee68e4a1e11479400010b1878482516427c300011ce18784302429f1c00046bf4943c2183220000255f06000255f1c00046eaa92878430a4a90f08e660c851800046aacbc3c23998522564c504c24c50800011b64933454dd51249849000009d6b9075a435c04e800009d6bca8924c6542450000ad9d3000015b3720eb486b809d9840009da8f9f795124994c3ae699a15661cd30913455025545504e15154288604ba2e89ae41d691ae0255ae41d691ae025400009113432e8a49520800256420004aceb6d432e8ac800002966e41d691ae0255b341d691ae0256536b9075a71ae0295bb42da865d169a32eac8a48a11c00025600004691344ba29f922847000095000025400011a00004ab5c83ad235c04a800012a28e5d14fd9284b0000959ae41d6906b80a5a4e41d691ae0256420004ace5ad1cba29fd2
        else
          if i < 24 then
            if i < 23 then
              0x9af5000444221e0d426bca000951628000082c100034b200a141a89af280025400009500002540002170000d2b80254707a535e140014b2800046b6450004ac84000959bdad1c19294f0000296536bf2800296700008d6cca000959880012b28d0b5a38366a500008d6c8a000956fa38335249af280025600036a8365d1520d6345100006d428583d0a300008d8a000236240008d7f989285836454600011b1400046c480011af5531250b07494a7800014b000023400011b0001b4af2aa624a160f940006d50b06ca484d7a80022448f04a12362a0008e51e094400004ab62a0008a50b0240255eaa0b49b1500046f9382d121609008912242c1684ed312b0b04c8ad55312b0b05495216012014b2bcaa98958582e540006d7b85825624290098a0a8108200041c28d08f69848400008b10000478a1609008f1820004143a11ed30910000235af140013cd000042a254c23da632400008d6bc50004e800009d000013a85809009d0000854b9a9847b4ca535e0a000ad6cc50004ed3800046d1f32e6a611ed339a42c04804eca9847b684ca4a080010ba1a11ed3190a4686847b4c6450400085d0906f698c84d7940012b000042a24c3da6253226bca000950000256000085930f69894c9216120104a15e4c4a241536c1c12f262552135e4c4a356414d30d06bc98946bc846000068e06c1cf0540000404200068a040002121784d7940012224000022c5524d44d7940012a00004a80002245124d4a000013b0001b5a526a9b228002547e4d974800011b49368d1459942800011a0006d699066d123f5043a7ea15660ff4400004ab5e28002760000853a4500da2a69e60fd92611d28282000428e9d2850400085acc1d689af140013b000042a9d4d3cc1d324d78a0009d000013a00010b3a9a7983a650663ad04a0e0198e990a68968380663aa440006f2805c5291741080001bc60130704948ac844000023c5ae4a0e09291691000012cb5e50004b200008d17250704948b494d78500052d185000236324a0e0929169422600014b08b5e740014b089800052c480011b05cea79c9492848249453e71800011ae524a1209dd2514f8c455185000235b29e72524a1209dd2514f9c4800004ec22c000276240008d6dbbb9a79c949284827749453eb14d7a80023670904ca928a7dc84d8a800234765a521209952514f8c44d8a800236b55392d290904ca928a7ce2529e000052d4d9797355392d290904ca928a7d6294f000029400002940000295af0a000a500000a5a4bcb9aa9c969484826549453eb18e9140372403270021e013a800001b25004000d6d4009c04748a01b8a011b00000364600ac098800001ce201ba011304000105e03f8000039bc0200010b602984d79400120c0cc018000010b202680d800006b5a0043135e280026a150f0180000094414264d78a000998400004cc2000027a1000013082c0000127829a111800056cd7828002a94c6c8a00097419080012a87cc56bc140015b4d9140012b3e654ec2230000ada6c8a000959080012af994db088c0002b6800004e800041080cd1cca4da1130000a5a9b22800255aec6a844c00029400002940000295af0a000a500000a25b228002568ec6b422600014b4d9140012af50c7aa6bc28002960000fa2918f55c000012a8d0a5089800051280000276000085c0000255e2d0a844c0002940000296000013a000014a00010a000014a00004a8e4346d000009d80002160000254609a35422600014b5000042800012a5a107535e28002760000255b32935e140014b36628002751d99535e2800274684a39c6524a6cc50004ee2228e719490000052b66280027600000a263468e71959844600015b35e0a000ad8e9140368e8d9d1ce32d351654738caca111800056cd7828002b63a4500da3a3654738cb4d4e8e71a195922000021683a4500d8d00a4102bca20000259847000096400021400009313a4500d8b00800012a2bca5089800052d40001f7c05a1736abc4a1130000a500000a500000a500000a56bc28002940003ee80d02e6d57898000214e914036c6497b4550f24bda400010a748a01b62bc83a29b979074a11c00024448000085604e914036cf2a2a284700009500002560000853a4500da00004a8a8a9422600014b400008d80003eb82e6d5449422600014a000014b0000052800023400002940003e8635cdaa8b30000429d22806d8c128e8a11c00024c583a4500d7300ce274a28470000911000024463a4500da00004a93a5294f0000296a0000134b55cda9d1294f000029400002940000295af0a000a500000a5000013b42b9b53a269af140013b2653ad23a4500da608eb45534411d6935e500048c260e1e08860a26bca000908400009084000092858000025a14a7a33024a1130000a59af0a000a590e9140368d3d19812a94f470460ca94f0000296800004eb453d1a09832
            else
              0x1552169006d689c926524800004e800009d000013ad78a0009d000013a85a401b42ce7249959535e0a000ad800004e86359ce4932d355883ad2b806d42d200da00004abc4e32ac124000027400004e800009d7c1ae3a4f1404e800009d41d695c036a169006d00002542ce71956194f835c74878a02b69a00009d9900009d9c1ae3a4f1404ece00004ec5f1ace7195629a7c1ae3a4f1404ec83ad2b806d42d200da00004a89c65583f648e9140368001b62f6cba2a91a8ded9492000013a000027400004ecd7946f6cac800004ed35e0a000ad8367de51bdb2d335e50004ad1d22806d00036c5947f4554d9140012adf46ca3e49000009d000013a000027400004eb5e2800275b22800255ef68d947d94d00004ece980000ad9900009da62000276a3e85ed1b28fd33dcd81d2f140492d79400124be0d71d2f1404928748a01b3d004000d9e803890544e8140009d6c1ee3a4f1404ecf736474bc5012ad9140012adf4683a51d22806d82c20e89ee6c0e978a02496bca000925f06b8e978a02494a0e9140368001b498289ee6c8e978a0255b228002563e8cc34a4b061a29400012a3d4cb060494a000095d7b4cb060c9d00a00056c00004ac8ba17b4cb0614ce828001222d83dc74bc5012224342098689d050002596c1ee3a5e2809640000965f06b8e978a02591428260494e80a00052b60f71d23c5014b3e0d71d23c5014ae9280012ad849c74bc5012b4ed9d0a0983294f0000296537435000296536c1ee3a778a029653c0000a594df06b8e9de280a574d4000956c26e3a5e2809594f00002965b42ce8504c29a74634130244748a01a7c04000d3e0289a99a1281c0884d4cd1000012308000122828581201230c5526a612400004860bdcd81d23c50144b5e1400144be0d71d23c50144a216012014e3c16740280015ad83dc74878a02b6a400012af7368748f14052b68140014ad9c85a53c0000a59016153a014000ada2c158d9d014000a5a4d8b1aa53c0000a590b0240255d014000a59075a5700dab0ecd8b04a5342f02402950b00900a50000255d042c52402950b00900a53a4500da838cecd8b0ccf7360748f14052b5e140014af835c748f14052c83ad2b806a28050b48035140226aaa24d44f7360749e2809e5af140013cbe0d71d278a0279c60a4d49d014000a56c1ee3a478a02969c00012af7366749e2809a5b31400134b62f2d64c93a0280014ad83dc748f140528000052be0d71d23c5014b38000255ee6cce93c5013ad98a0009da45e5ac993509358d29c00009daa62000275def2ba4d6194f7360749e2809d6bc50004ebe0d71d278a02761266ba4e80a00052b60f71d23c5014b3dcd99d278a0275b3140013adf795d266acba0280014ad83dc748f140528000052be0d71d23c5014af7366749e2809d6cc50004ed1ef2ba4cd59bc92887e494a7bdbc9224f736074878a02b5af0500056be0d71d21e280ada41d695c034ac0285a401a560158e85ede493285802402b4e914036c0006d79685ede492b5321609008ac13a4500db40ac00006da05a622e84601023a622e8800009084000097850b0240242174c45d242c09009717b9b03a478a02896bc28002897c1ae3a478a02894000044a0a0eb4ae01a420142d200d2100b0b04c45d000012af736083ad23d7014ad7a16152014af835c83ad23d7014a858048052a16090088c13a4500d1f008001a3e0142c02402845058c988a4c00004aa16090088413a4500da80006d42c0240295e4ac988a4800009590b0480469d22806d00000a500036a16012014a592ac988acd21609008d3a4500da5593114fd940000492e80a00052b60f71d23c5014b21609008d9a4988a3e480000957405000295b07b8e91e280a500000a57c1ae3a478a02950b0480468000052d0931147c9bca49a5122740a0004f2d83dc749e2809e700001150a0eb4ae01a220142d200d110090d1292694493a05000275b07b8e93c5013a0000275f06b8e93c5013a00008985075a5700da85a401b400004e859ca49a5327b9b03a43c5015ad7828002b5f06b8e90f14056c85824023471ace524d2a9a42c12011aa524d8d2992740a0004eb60f71d278a02766f94934a1f649d0280013ad83dc749e2809d000013af835c749e2809d7bd94934a1fa5794924a2452bca492512400002767bd94924a64000014af736074878a02b5af0500056be0d71d21e280ad8742f652492a9b40613a0a0004a8b60f71d2f1404a8d0748a01bec0400011b08001bec0541a64144e828001262d83dc74bc5012620000498be0d71d2f1404989d22806f901000046420006f901000024613554920493a0280014ad83dc748f14052c748a01b4000db345b555248327405000295b07b8e91e280a500000a57c1ae3a478a0294e9140368001b40000289a05b5552483335e140014b1d22806d00036c2daaa92419694e80a00052b60f71d23c5014b4db6d554920614a6bca0009250e9140377808000234000dde02419066d151d22806d00036cd1554920ccc932c8332c922ac8332c924f736074bc50124b5e5000492f835c74bc50124a1d22806d000369903ad13dcd91d2f1404ab6450004a8f5552481d325190593a244f736074f8a023216bd4001190be0d71d3e2808c86409fa84e8280012e2d83dc74bc5012e3c3dcd89d3e2808b85b1500045c2db267fa274140009516c1ee3a5e28095100002545f06b8e978a02545ee6c4e9f1404542d8a80022a1b267fa4e80a000512d83dc748f1405128748a01aa3004000d518024345e499f927405000295b07b8e91e280a500000a57c1ae3a478a0294e91403542008001aa10040000299a0bc933f266bc28002963a4500da0006d85e49b29fb29f06b8e978a0256800011a000014af1917926ca7f4cf7360748f14052b5e140014af835c748f14052c748a01b4000da2f2aaa6624e1205c9c191895d55292514fcc0e153dcd81d3e2808d5498969384817270646257554a49453f084400004abdcd81d3e2808da4c4b49c240b93832312baaa524a29f842400004ab5e140014b3e0d71d3e2808a55dcc4b49c240b93832312baaa524a29f8c29af0500056d440002566d028002955b32ee625a4e1205c9c191895d55292514fca198a0e9140352200ce10902e4e0c8c4b2aeaa94928a7fa21000023400011ae85000234e91403680002344c494240b93832312cabaaa524a29f8422740a0004ed0a9a398928481727064625957554a49453f284a9d3280013b3100013aeb71534731250902e4e0c8c4b2aeaa94928a7e7080000295d014000a500000a574ca0004ecc40004ed2dc54d1cc494240b93832312cabaaa524a29f9c31d22806d8424140b93832312cabaaa524a29ff884748a01b44240b9b93832312cabaaa524a29ff884748a01b3880163c0200035c808001a810050b48035c809c04748a01b3680158121612010bc09e05e01901304d7a80022a1500836047c26bd400113080002261000047c200008e4142c12011f0be2000046e0b5e280026c718000081207800034ee00a0b2000046b5e280027400004d2000027400020381000013a85809009d00034ea0095aaa6bc140015b3800046b6628002766100027691916bb0000235af1400134a0001b49954a9c000235b3140013ad8b565d400008d800021642c04804e8001a6d0049614a6cab1a400008d6bc50004ec00010a0006d24152a0e042c12011a3e1542000044a0d100006994014285510000234000095000025400009542c09009500036954d1c29254a00011b22000256420004abded6a68e1590000052ce00011b32000256620004abe342d6a68e169800011b0001b542a0e8
          else
            if i < 25 then
              0x400008d00000a53a4500da000014a0006d42c04804e8e4dad738b2ac2888a1609008d00000a542c0240295075a5700da85a401b400004e864db5ad738b2ac2898d19300005338f7360748f140508b5e14001422f835c748f14050890000089b804e9140368001b400004d30236b5ca282c9d00a00056b60f71d21e280ada3460000a57b9b43a478a0295b40a000a56ce45ad728a0d2d7828002b68d18000295ee6d0e91e280a56d0280029673322d6b9450799ee6c0e91e280a56bc2800295f06b8e91e280a59ad6ba49450694e80a00052d15ad72c28a0d2a76b5cecb0a283caa3260000a5800011a6d6b9d9c56145044546580002661306800001129008201d22806892004000da28081ca32c000131080000988400004d60800023400004fe09d22806d42c04804fe08001b400004e8e8c8c00015b3a014000ae72842c120117a0285809009f4141d695c034fa00a1690069f401000013ec0ac3215d042c2920154a1600900aa400011a0000274e914036c0006d42c04804ec87224367410b0a48056a1600900ad3a4500da85809009d0c8903f26323000056c00008d000013a748a01b600036a1602402760390c7b21609008d90b012013a83ad2b806d42d200da00002743224d8c98d000013a748a01b600036a160240274322864d8d9000045880800009d3a4500da0006d42c04804ea07215b6000046c748a01b50b0120137820006d8649491d014000a1121410b048046a160240275075a5700da85a401b400004eac2494858048052ba0858a4805328580480532858048050c200008ab01000013a748a01b4000da85809009d40e3496ce82162920144a160120144800023400004e9d22806d00036a160240275034325a740500029400002950b048046c85809009d41d695c036a169006d000013a19343244d800008d000013a748a01b600036a1602402760324c7a00000a26000046800009d3a4500da000014a0006d42c04804e8e4c93192e8216292014a85824023400002950b012013a83ad2b806d42d200da00002743264a0d8d990b048046c85809009d41d695c036a169006d000013a14924c64a000046800009d3a4500da000014a0006d42c04804e863524931b3555358d492506c74c00008d000013a748a01b4000da85809009d419256d21609008d90b012013a83ad2b806d42d200da000027432649589800011fa031d22806d42c04804e8001b6173528c980002894740500028448e10b048044980a160240275075a5700da85a401b400004d102b0b57351306519216c12014a858048052ba0858a48053285804805328580480528800022440400004e9d228069440100036a1602402678140e4e35ab9a89873000023400004e9d22806d8000da85809009d90dac839a8985274050002940000294000028450b0480468000052a160240275075a5700da85a401b400004e85ac839a89853000023400004e9d22806d8000da85809009d80dab9b1a89852800011a0000274e91403680000528001b50b012013a36ae6c6a2614a1609008d00000a542c04804ea0eb4ae01b50b48036800009d0b58373635130e6000046800009d3a4500da0006d42c04804ea0dab9ab289852000046800009d3a4500db0001b50b012013a36ae6aca2614d19600009da0000469d22806d4151413024aa33c00013b3100013ae8b551413065465800026c587b9b03a4f1404e42d78a0009c85f06b8e93c501390c821609008fa05e041d695c0347a00a1690068f401d8161946485e090099142c04804c8bdcd820eb49eb809b85af42c54804dc2f835c83ad27ae026e142c04804dc200008f6050b012013682748a01a3b004000d1d80285809009e414159aa32c00013c800009e5ee6c0e93c501350b5e280026a17c1ae3a4f1404d42000026a142c12011e40c0000275075a5700d1c80285a401a3900400004e859aba014000ad6c1ee3a43c5015b4678000275ee6cce93c501330b66280026619af667fad7828002b68cf00004ebdcd99d278a0275b3140013af73667e4cf736083ad27ae027c5af42c54804f8be0d720eb49eb809f142c04804f88000239813a4500d1980240001a330050b0120138832290527b9b03a4f1404e8b5e28002745f06b8e93c5013a2000027450b048047102000027900001318283ad2b806d42d200da000026f042da4353dcd820eb49eb809b16bd0b15201362f835c83ad27ae026c50b0120136200008de04e914036800009d00036a1602402747271ada419a7b9b341d693d7013ad9a162a402768f938d6d49214c8f736083ad27ae0275af42c54804ebe0d720eb49eb809d42c04804e9d22806d00036a16024026904c81fe93a0280014ad83dc748f14052d3800013af736683ad27ae0275b342c54804eb7db481f929ee6c0e93c5013ad78a0009d7c1ae3a4f1404ec748a01b4000da29240fc928cb00004f8f000008ca050b012013709d228068940150000344a00a160240275e4aca519600009d1000013a2400002318142c04804e9d22806d000013a0006d42c04804e95b2b6a323000056ce8050002a9442c12011a0000275075a5700da85a401b42d95b6740280015b4748a01b42da415898c8c00015b3e0d71d21e280ad90b012013a16cc6ac4d1935e85ea9009d6bd0b152013a85824023400004ea0eb4ae01b50b4803685b3a2b128c8c00015b3a014000ad8e914036864e35b3a2b53400008d42c04804e9d22806d8000da85809009d29356d29d014000a590b048046800009d41d695c036a169006d0b69356253a014000ada42c04804e9d22806d0c6b69356301fe68cb00004ed0000234e9140369563f301f64a32c00013ce216090089e05075a5700d0780285a401a0f0041a980f92519e00009a4feccd4c07d946780002768f666a603ecd640d4c07d929d014000a56c1ee3a478a029642c04804eb45e481a980fd200000a57405000295b07b8e91e280a500000a57c1ae3a478a02950b012013b4179206a603f4d19600009b161ee6c0e93c501310b5e280026217c1ae3a4f1404c4220748a01bcb004000de5802902c728cb00004c8800009917b9b03a4f1404f8b5e280027c5f06b8e93c5013e2000027c70e9140368001b400004e8daaa323000056ce8050002b5b07b8e90f14056c00008fc100000a2668e45aec6460000ad800011e821916a7e4ce80a00052b60f71d23c5014b3dcd99d278a02645b314001322d8b541d4f7360749e2809e5af140013cbe0d71d278a0279c3a4500da0006d19252a7405000295b07b8e91e280a59ee6cce93c50134b6628002696c5ac96800002940000295d014000a56c1ee3a478a02940000295f06b8e91e280a57b9b33a4f1404eb662800276916b25b465800026c58740a0004c4220e0748a01b4000db0ac29464c000144a500002310400004d43386d5635193000052800005280000528000052ba0280014a00008bc1000013308000051341b558da9d014000a5000046800009d86d64d6095193000052c00008d16ab07e4aaa719258d2000013a000027400004eba0500027400004e8db492c129d00a00056d000009d0c9b69258668cb00004ed00002369e595634a32c00013a000027400004ebe0d71d278a027400011a000027400004e8db32ac129f06b8e90f14056c67800027664000276706b8e93c5013b51f26d9956199d0280013b4961074a32c000132241820eb4ae01b50b480368182924678000279a316661a00000a58c9800029633c0001348000052d22ccc368cf00004ec5ed9981288d4b47209a603fc923a0280014ad83dc748f14052c0000275a6f2d6968e4134c07cc4000014ae80a00052b60f71d23c5014a000014af835c748f14052800009da0de5ad2d1c826980f98ce80a00052b60f71d23c5014b3e0d71d23c5014a0000274de5ad2d251c826980fa8a740a0004eb60f71d278a027669aaa5a3904d301f1128cb00004f38000089134b469a7e603fc93a0280014ad83dc748f14052d19e00009a5bedad6968d34fcc07cc4e80a00052b60f71d23c5014a000014af835c748f14052c6780002768f6d6b4b469a7e603e633dcd81d278a0275af140013af835c749e2809d8e9140368001b452d1c9a69f980f8891d2280683804000d07009b0098560e8280012282d83dc74bc5012282501601d22806e1c01000370e00a2034b100001290ba0a0004860b60f71d2f1404860800012182f835c74bc5012182000048902748a01b85004000dc2802000048f02593dcd81d23c5014cb5e140014cbe0d71d23c5014ce00002254040000953a4500da600006d0d4e8050002b5b07b8e90f14056cf835c74878a02b6500004942e9280012f0b61271d2f1404bc337c15a9c00012ae9a80012ad84dc74bc5012b08c1a7daa21075a5700db43814554a000014ae80a0005280000512000014ca0eb4ae01b4000028c680a2b520eb4ae01b608051d400004ac5594753a0280014b483ad2b806d8289fea536000056d5000012ae98ca27e4d3a0280014ad83dc748f14052cf835c748f14052ba4a0004b8b61271d2f1404b8cdc7d529e000052ca6e86a00052ca6d83dc74ef14052ca7800014b29be0d71d3bc5014ae9a80012a2d84dc74bc5012a328d01fd9d0500024c5b07b8e978a024c587c1ae3a5e2809313a4500db68020006db401292513dcd81d278a02796bc50004f2f835c749e2809e7000011a748a01b4000da124a54e80a00052b60f71d23c5014b3a4a0004b2d849c74bc5012cb5ed6ba48900000528000052ba0280014ad83dc748f140528000052be0d71d23c5014ae92800124b61271d2f14049347b5ae9226a949251d270000047502d01d22806ea2007c0000da0caa2c6bc50004e8d000004a9d22806d00036c200800012a34738ca4955534000134b66280026c5b14738ca4800002940000294000029400002940000295af0a000a59a00009d6cc50004c8d228e71949
            else
              0x22138b18000487c98c000489a262780012278992600091344c92c001e0017eb00189e263001290057e90018ce001600474940314f800a9f00070044f004240068801178002fc0020e011d22806934013a4500d83802748a01a6780141d695c0360e008001b168013a4500d17a002d7808000d258020006c140100034cd0020006c560050b480360a008001a2ec0047023a4500d24802748a01b03004e914034cb00283ad2b806c0c010003629002748a01a2e4004b0482015200748a01a47004000d23803b60084c2000044fc0200008d3804e9140348a00a16090089f804000d2280200008ec805313dcd81d278a027e816bc50004fd02f835c749e2809fa07d0000011d700a16024027ec060803a4500d166003ec00001a2cc004328c9800028947b9b03a478a028a16bc280028a17c1ae3a478a028a1500000468c03680748a01a6180100034c3002000026fc0503a3260000a500000a57b9b03a478a028616bc280028617c1ae3a478a0286100000a18400011a1008000052b02748a01a6080142c02402958100034c1002000026f4068390b3dcd81d23c501410b5e14001410be0d71d23c501410880000236900e914036a16012014a408001b400004dd808c92a47b9b03a43c5015cb5e0a000ae5f06b8e90f1405738858240226a0142c0240295075a5700d7a80285a401af500400004f980ac2497dcd820eb487ae02a96bd0b05480552f835c83ad21eb80aa50b0048055200008d00000a53a4500da0006d42c04804ea06ce4b5ee6c1075a43d7015ad7a160a900ad7c1ae41d690f5c056a1600900ad00004680000529d22806d00036a160240275034325b200002340000294e914036c0006d42c04804ebc6495b400011a000014a748a01b600036a1602402746da49589800011a000014a748a01b600036a1602402746924958942c12011b216012014a83ad2b806d42d200da000027429249d1599a3260000a586c1d014000a0a04500000118f00b201d2280695e0050b00900a3204000da0000274561546460000aa51d00a000544240821609008928050b00900a541d695c035ca00a169006d000013c602b05857410b0a480578a1600900ae50b00480578800022460100000a53a4500da0006d42c04804ea06cd635d042c292015a285802402a942c012015a200008908040000294e914036c0006d42c04804ec86416367410b0a48056a1600900ad42c012015a748a01b4000da85809009d090583f268c8c00015a00008d00000a53a4500db80006d42c04804ecc5c563600004680000529d22806d8000da85809009d1a47158250b048046c858048052a0eb4ae01b50b48036800009d0b6a47158669b07b8e90f14056d0271583f268c8c000154a0000222a0100000a53a4500db0001b50b012013b016358d8d00000a53a4500db0001b50b012013a3916d24c6cc85824023642c0240295075a5700da85a401b400004e86449c931b200008d00000a53a4500db0001b50b012013a1912724e2c74c843a028001430d060858240221a0142c0240295075a5700d6680285a401b400004e580ac3216012014a8580480532e821629201410a16012014628580480504200008858040000294e91403596008001b50b012013920281c659d042c524029c50b00900a1142c024029c400011b1d22806d00036a1602402750366a42c12011b216012014a83ad2b806d42d200da0000274326cf67410b14900a3142c024028942c024028c400011b1d22806d00036a1602402750342a74050002844000028450b048046c858048052a0eb4ae01b50b48036800009d0c9a1d9d014000a6710b048046c858048052a0eb4ae01b50b48036800009d0715400008d00000a53a4500da000014a0006d42c04804ec8319c7400011a000014a748a01b40000294000da85809009d0c6b6712623842c12011b216012014a83ad2b806d42d200da000027418d5200002340000294e91403680000528001b50b012013b00c663d00004680000529d22806d00000a500036a16024027431ad98c97410b14900a500004680000529d22806d00000a500036a16024027431a918c9800011b1d22806d8000da85809009d80a163d400008d00000a53a4500da000014a0006d42c04804e864d0b19355535934306c6cd800008d8e914036c0006d42c04804ec838b1e80000289800011a000014a748a01b40000294000da85809009d0c9716326aaa6f2691c58d9800011b1d22806d8000da85809009d16ce2c64aaaa4f26d9c58d9923260000a1121f06b8e91e280a71e10b048047180a16012014a83ad2b806d42d200da00002684056124cba42c02402963242d824029942c02402997c1ae41d691eb80a5142c0240294400011c202000014a748a01b4000da858090099f0140e34932933e0d720eb48f5c0518a160120146200008d8e9140368001b50b012013a81b39265251930000528000052a1609008d90b00900a541d695c036a169006d000013a1936724cacc00008d8e914036c0006d42c04804ec864a419494f835c748f1405120000144a1609008d00000a542c0240295075a5700da85a401b400004e864c94832b200008d00000a53a4500da000014a0006d42c04804ed02ce4a41959800011b1d22806d8000da85809009d98c938b292

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  let group := i/8
  let offset := first - blockStart (group*8)
  (blockLength i,(rowWords group >>> offset) % (2^(past-first)))

private def baseData : ℕ := 0x106a200400000100800040000800040040008001008002081010041a8800000000402000140002000100100120004020008204040106a200000008000800040000800040040008801008002081010041a8802000000002000100002000100100020004020018204040106a200000000000800040000800040040008001008002081210041a8800000020000800100002000100100020204020008204040106a200000000000000040000800040040008081008002081010041a8800001000040000100002000100100020104020008204040106a200000000010000000000800040040008011808002081010041a8800000000020001000010000400040080024020008204040106a200000000000000400004000100010020009008002081010041a8800000200008000000008000400040080064020008204040106a200000080000004040004000100010020001018002081010041a8800000200000800100010000400040080004060008204040106a200000000002000000004000100010020011018002081010041a8800000000020001000010000400040080104060008204040106a200000000000000400004000100010020001818002081010041a8800000000000000000080002000040080004060009204040106a240000000000080000001000200040020009018002081010041a8800000400010000100010000100100080004020108204040106a200000000004000040004000040040020001008042081010041a8800000000000000800010000100100080004020108204040106a240000800000000200020000800040020009008042081010041a8800400000000000000000000000100080024020108204040106a200000002002000000000000800010020001048042081010041a8800000000008000200040004000100020004020008a04040106a240000800000000100010001000040088001008002281010041a8900002000000000400040004000100120004020008a04040106a200000000108000400001000000040008801008002281010041a8800000000000001000010004001000080004020108a04040106a210000000000000000000001000400020001008046281010041a8800001000040000400010002001000280004020118a04040106a200000000000200020002001000400020001008002283010041a8800000080002000080040008001000280004020008a0c040106a200000000000000000000000200100010001048002283010041a8800000000004000100010000100100080004020008204050106a204000000002000000004000040040020081008002081014041a881000010000100008001000200010008000402000820c050106a201000020002000100008001000010020001008102081014041a8800000000008000400000004000100020084020008204050106a200000000002000010001001000400020001008002281014041a8800000000000000100010004001000100004020408a04050106a200000008000000000010002000400060001008102281014041a8800000000000000040002001000080200040020408204060106a200000008000000080000001400020080010028002081018041a88000000000000000000200040008002000400a0008204060106a200000040001000010000800100100010080008082081018041a8800000000000000000080000400400040200020208204060106a208000400010000000010002000000010080008002081218041a89000020000000008000800008008004002000a0008204860106a200000000002000080010001000080040010020002081010241a8800000000000000400020008000200180040080008204040906a240000000000000100008002000080060010020002081010241a8800000004020001000002004001000100040080408204040906a200000000000000200000001000400040010020102281010241a8840000000000000800040008001000180040080408204040906a200000100000000200010001000400040010020006081010241a8800000080000000020002004001000020040080118204040906a200000020000400000000001000400020010020046281010241a8900002000000800020000800400040200200080208204040906a200000000002000008010200100010080080020086081010241a8900002000000000000040008000100200200080208204040906a200000000100100000000201000400100080060082081010241a8800000000000000800000000000000400100084208204040906a200000010000200020001000100010020008008008081110041a8840000040020000000008000400040080020020030204440106a200000010000000080000001000200020008008008281310041a8800000100004000040008001000100020080020120204440106a200000000000000000020000400040008020008048081110041a8820001000040000000000004000100020080020020204450106a240000800000000200020000200200100020008008281114041a8800000000000000000000000000000080020100100204440906a200000000002000100004000800020020008040044081110241a8900000000001000200010004000800020020004201004040116a200800000000000200010001000200108008001080401010045a8800000000000000000020000000000020020004201004040116a200040400010000000010002000080108048001080401010045a8900000000000000000080008000a00020120004201004040116a200000000000000000000001000000008048001180401010045a8900002000000080800080001001000220024004201004040116a200000000000000200020000400200100008011080401010045a880000002000000080008000008080040002004c201004040116a200000000000000000000101000400100088011080401010045a8800000020000000000000000001000400220044201004040116a200000000000000000000000200040080009011080401010045a8800000000000000080004000400100010020004301004040116a2800000000000000000020001000400040080010c0401010045a8800001000040000000040008000100010020004701004040116a2200004000002000000000000000000800080010c0501010045a8800000020000000000000000000000200020004201004060116a208000000008000400000800020080040008010080421010045a8800000080000000800080000080200100020040201184040116a200000000000000000020000000080040008010080421010245a8900002000040000000020000081000100020040601084040116a2100001000000002000100010004000400080100a0421010045a8800000100000000080000004000000100020040281184040116a200000000001000040010000000080004080010080421018045a8800000100004000100040008000020100100040201884040116a200000100000000008000800040010080080008008401210045a8900002000000000000000800000100400200220021004840116a200000000000000010010002000040080080010008501210045a8800000000000000000080008000200200200040021404840116a2

private def base (i : ℕ) : ℕ :=
  (baseData >>> (210*i)) &&& 1645504557321206042154969182557350504982735865633579863348609023

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedAutomaticActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x3ffffffffffffffefffffffe77fffc37fffff7b8ffefffffeff387f3f9c3f3ee3f783fff01fdf3ff99c7fd47e6f21ff807fff7fffffe7fff3ff7771ffe7c79fbdbf0fff79e8fff07f7fcf7e981fff9b7df8ff7f9f1de3affc7dbe7e5fe87fff7c8ef01c5bbce1f1ff7ec0fff7dfc3eff681ffffb3cfdfeefbf3ff1f7ff2bc607cfffbe8fff9a0f23fd9ffb03fffbdf3ffff6faff79e21ff79deec4ffeeffe07fdf63d3be07fff0ffde01ffe1fcbc7ec9e03df6fbff13ec0fffffc51e783feff31ec3fc0fffc01f1fb6037fff0feffefffe3ef80ffade9fdcffb0ffd0ffef01effe30ff80fffd7e93c1ffe7201dffffffdfffdfdff2fbf83f5f887f3e3f2007ff87f3c7c3f641efb7dff89de07ffffe28f3c1ff7b99f43ec0fffc00bf8ffc3f8fbddffec007719f00bbf3f301df83ffe3ffbe3fff5f67ff714e0f07f0ffc803defbfe23f78fffdfbe0cd7ffff1f8f7c2ea7eda01fe67e5fb9f77ffa913ef7b3f21e1f80fe037d00fff7fffbf87ffebf1bffdff0dc37e21fff67f387ff9ca1fffe7dc3fffdf6f8087fdff7e7cbdd1203fffbde8fddfec7f

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x8fd8eb8cb8ac88f87485a8408298157fd7e67d47bc79f78376c75573c72470e6f66e06c86b169c68b67665c64562b6105fa5e45d05b85a158557155953f52a5135004ea4d74c04a849547f46e45b4404254123fa3e43cf3b83a338f37135634433431d30b2f32da2c82b32a028c27226425023f22620b1fb1e91d21b91a318a17716514a1361251160fb0e20c70b80a008a07105b04203201a000

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (12*i)) &&& 4095

private def guardPresenceChunk (i : ℕ) : ℕ :=
  if 18 ≤ i then 0 else
    if i < 9 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            0x66000200006200048000025040128200040000200002000104000a20158210a2140074401a1800d8c00030000544002b200186100c7080720403902004080821401700400820005100030005c08000442023210001000048000100000810109000000200001003008194000cc0000020008008028800c282082000040000588008222000200401002400004220004000030000100020e0208700020800000040000200020083000450800080002600000008010000c00011a010600000100006100082010080000000460202000010004000808406042030010740003e00000800006000d2a0065d00080000244000b20049900002000070009c0881040000002000110024004040004040006000009080c484370221b81100080000800002000910000200001c001302200200012000000040002200200000800202000000200800006000000040008200f40007a00
          else
            0x60000380200091000488002440720001000084000040040300200091000488902440180200c01004400030004390001c0100f00017404541200c0000308001a4004e400090000a0000008000440000d0106c480372403980000001000008000040000206880036000001000040000940142080220001000000800006000108840844204a210231080008400042008210021085c2000406213031044000008000860000700000480000806016000201001808409402062008200004000509802cec03407000180000c00100a0008800080000260000c400072006900000800106000001000008008100020800244000a20001d4000800000800400080000400a021e3900f1c8021200008020060000a808422400410000200020080004000002008410020400002000c04006220000e082670443102281c000800812080094400648000800006000020000180000cc00
        else
          if i < 3 then
            0x1810000020000111b0400000040000200060080300108000002200380188c000560003b000041000988004144038000332000200000100000802382000260012c80002000184000c20038880228001180004a00001000266400040001c8008ec001008001000050600010000024008320000008000040090000480100880f0800206400008200241040c40010000404000100028000206200008001e4000f60000040004200589000c000068000792003d90000800004400004008120001008082000009000080000004003001803004028020100000060a0000580000e240020000121009060004000020000e10000180000c00006000b80005e00000c001002200300001800b8044000100000100000800200140000000101010008c840008601d01180a1008c0001ca200f51001200009086180200c11004400032000180000f50008080088002460005010000480
          else
            0x210401020004000030000e240008e420672104018820c04000400000905c400000801d2000162100b108208044c402069c000a10805884017a004800000808004040204001020006808388041c40220071004a088350401a0216001000008000040000206a000360000040000100009401421002200026184000400b04001a0000d800060910384880010010300008000540000000400202061010008086370431b8200101086400284040020000940030400815041100000800006000da000000400010000400013000158000aec00576000800000200001001d0188e8380002000008100010048080002000000300c0182600c2b806022e002200000404002000018100ca0878b003c58000040000c002410002000018200ca408020000082008430000008000040008210220080188010041010000008010200001000e2000790003d608003001004000020004100
      else
        if i < 6 then
          if i < 5 then
            0xe8000740000080004800201c00080000500001200409000004000021000c0000140000a0000200001084c600160000020000008800044000200001000008000060000400802003b0080180445c0007e0008000080040380001de010ff00800220001d001f1b000858003c048232000a00001d0001e800080007810803808060808040180d80dc0008b4040080401402008200712003c0001e800004100140680a8b40f0980071000b880016c2110900281085416000120010900904000e1200194000ca00441402e0800400000820006100047080290404400006100030800038400621022000008000c0400606003990804884024c221590070000190002eb0000001001a084204408080082010040000300004240201c20800000820011080002210020c001060004002c90001a0008104000120000981e4000080400002000010048480200003003000040000300
          else
            0x1744000200000d10c028000140100a00280001c1004e4040804004100000080620840e402188a10500080040010102030000000080000400b20030d001868083e00070001b14000010011e00061a0032d0018200494000100000a00094008000400100000a0001c4000ea002000208200000100020800144001e4008000002000014000c420000080000c00008203141078100405000100210a01020080080000600004a10025080001000002011040000400200c0000020002001810048084080400a00100000802000010003b0001d8100000802080000001008000040806c20200020098808000800100200c01038808084000200011000008800006000060000480002c0000e005e0e2003801b83880020000100012210128800b4402402008021003c0001e00100a00150000680006a840354200040020200081400080000500003800081c4060e202000018000
        else
          if i < 7 then
            0x18006a80000001000008000040000220050057a002bd0000c00100510004000100414802000800030000040040200001000005000028400220008a0004508238006e042080800002000010024080000100000084a00034020004000030000100000c001a5400cba000910002c8012640000400060040c6800748003e40001200160000100004c00000040000800005004c40014000002000010000780043c001010000200021800000040c00001000008008d2144008000028000140008a00025003c40002400000640003a0001d107f000007443ec001f2000fb0000708003c4001e0100f008028000300201a010178880700003c0021ed0000100200801404001f8000000800080040a001c8000f40017c001020011e500a0a8007800438a00002008d000404002010008600000280401400f0000780103c1001d8000fc00140a00401005c2000ca2005d1003a880
          else
            if i < 8 then
              0x800106000622103390804ec0030220181100d08806444002000090013100812000020000230000b90000e00070220432000190000c00206400242004a100008000240001100084100012040090200480000008780007c0000000100000800c040060200300185b00000040040238001040000d000000002000010380887c0044c2220000100900004c00022e00180100c008050000300021c4000c208069000b2822a420060000184000e2002624004020050000004000220000c808351801b8c01d80002010020004004020030108150040c8000002005010f1b0078d80108800040100300005404210c002040001000100800020000020042100101000f000007d00ab2803c4001f20017850000a00184800e2400007103810000140000a002ea0000008002040a102000810034080ba040dd0203e810004084980014102000800054001c0004190208200002000
            else
              0x2000010003b0100000080400002020360410000804c10400020008010060081c104040800100008800004100001000f08100150802e0049f003f000050800ec0401e3000fc0007e200004001e08200c00001c080000401e0000300007c0803e0400002040010410080360401b0200400002000410002014000410000200418400200200c80007d00a12800b60010aa0055808108000a4003f84100100074000096000a84000180000a80007400233000100800c040b6000120000980017c800be400800001068804344047a2013d1019e0800344121a20020000180000c04407400080004080000c000060002220049900060041a5201030100e20038a4007080118000180000e00003042022100ce20806900036801062108390820040000420239000198000cc0000420a18002190000400004021611000800002c0038c401672000180010c000110001000044c00
    else
      if i < 13 then
        if i < 11 then
          if i < 10 then
            0x7d8003e4001f60000e0080780403c2001e10005000060400342002eb000e0000780043ec000010000008104800388001e1002f4002020023e40141a000f000874800000211a0008040000004100020c00100f6004020000240101200430001e0000f0200780103b0001f80028082080010b8200192800b940074a002e50000100003421812000090020480050000380109c4801000408100000200c40881c80431122000810402002800406000000010000080138006340031a01076000e00036280000100236000c680067400310009220002000014001280100010002000014000388001d4004000410400000100040800284003e001000000400002800188200002000018000404062820f010080a000200421402040200100000c0000944004a20000100004000004011100000400200c000020030100900881004014002020010180000300001c0023640018000
          else
            0x6040000200001010308000802010004c000001000028000002071010742080400010002000010002000010418a4200120102908301045880210120040a001000000080080010000082424010400001000009000040020240001000021000108020202041010200080000400002000800004004f50000002002000814000048011a0000001000008002042128000010000080200000020008120000008004840002000010048080020040008000160000b000048000240061100309800210022000101000020080010010480001200010006020000020000100c080860484248000e80007c0003380400040000100080800460042700020000200000800010240020000200000808022300000010008000048024040001200008002048006200031200189000c480462400000104080000480002001012000000800400002401230000070000780003c217e00000f08
        else
          if i < 12 then
            0x1008005000003000109000048005900003000420000180003302062b000300058040004000180000220000900004822044100200000100004801c44100220001104101600006000030000800004c02918004020000900012000498000110040984300001a200044c0800100000822390100020820a001004000040021000080002600000010040200200400c00006440035080199000100210c010440001020000080000400011004000020020080100500802e400004400f10100100010100010000490000040000200001000000100000804400022400112001890000200000020048003c208181040e082070000381003a4001c00010101002000012000124006901000400002040090202c40006000031007180000480014a080e5040004200021090a08100040080008820000008000042c20008000004000030000f08200010040480000040004000101000808
          else
            0x80ac0080c00025000028000140704e01827100010000800403a23021007000800040616600080000020000900022c00001008088002040200800021000020000900304c01c01000028000400002401a3000c99001840008200100000000086064000240120000402000008000020002100080004048000080000200020084300404020000c006008030040180a03838000020082580202401084000e40007a801820011a000004001044008260383800600000040020240000010d2c00000041c300000800004001020000100001a008cd00104800600013a81048000082000414005800118a000640003240186800008000048004c0223e0109310805084038420120000d000385000700000010000080011800c0200603004150002100208200820002050000080070000eb0007d8007c80000020000300318001cc0000040030000181009ac000020000120048800
      else
        if i < 15 then
          if i < 14 then
            0x900204c0010000150800b840238000280006160030b802194000c2000640003b002024000c000642003310013cc000020101700000800400010a10000c080068467c0200c000044000320001c820100110e20844180100c208800000008002040380000850106280030000d08006c4000ea0003800000a02017008028020400090000502000730000100200a000820020200004000148000e400060009c2840900008e4000008000040030020140100c9080548402800118010208000020000100008000048000f00078900301a011308003c0005a021325009d000339000004008101000400006000034000bc00ca108220000160011f000200080080000c000000108040883c8021a4010e50078680380001e0000f000076000bf00000400102500012804014000400072d104100000140000a03027018538023000023a2201d00010005e0000042000050001280
          else
            0x80000348001e4008c000300005e2201f0000008000690003c80200d1042000000040308001c4000a200609000440003f000052884a500468801140000f00000144010a201c41001000008000b80003850000008c06000040000200004008871042108209041006000606843034200e00040d08a068410800002000190082048058240042010110004c80004000082000004000280001c000a0d1040008020000180010051040288200000e00207c0100f2800794010800002000414000020426342131a109250000c0004300131800060000010000480070a1008400022802194004040000800045002494004040018000000400002001c000042888314410102080200008002044000002012000382801c1404d00006000031800c09840010000da01109008b20002080000110e4500e22003140021c0100f0001c1000e0c0100200840000040000240003a0040000
        else
          if i < 16 then
            0x40940104a00b01000f0000594002ca01124004a080240000202000250009280e60c008020101200402000200043240040900128080d484028a21012000008020400000200140108a108148000a0000140010c1804010010300000800481800000426c80000100000880540042b000900000b0800584000100042101110800500000080000410c9000658000002001560030a801e4000e28006040130a00c51000020200e0103f80887c044ec020140110a2000030000180074400001001d10020140002000010081e0000f800002410a400000904220000004103920819d000de80082410000080210432200195000ca000001002a2002144012000066000338000103000a1803d100002001710002120018d004e8800e240000100580000010001120000900805001c0820f0411172006210400620100500160084f00408600002000010088c1041200000020040500
          else
            if i < 17 then
              0xb0800160400b82005c80038a801e5400325109c0000014000002000011000000e0800784023c2009c0000e0000780013c5000068090000484a006440020200905044014002c410d8c001f0000f800002500bc0005f0002880000010000a083e0001f8000b11005a8802d0801c0a20f1511072886c144000a2089000449001700002aa20781003e08000bc427000080e00002804014008000002000010000b4000f8a207c010404000e94030000238001140007a1003d08023c0001d0000f800120002651001e0000e140078a000001000400003c00800004051029388849000744003e2001e2880f800244000380011e00000800005000bc0001c28800140428a223a000001004c144204000005008028020004028a22698011e28002400013000340002a380000040708203800010a800a540080820404001a9000594004020212400919004400026c200180001c980
            else
              0x128000200005a2002d100178800bc4005e2003d100008800240001a2000d105c28800b44005e2003d100a500003c4005e2003d10017880024000120002d1001e8800b44007a2003d100178800bc4007a2002f100178800bc4005e2002f117600000bc4005e22dc00001788d7000001a0000d000168800f44005e2003d100178800bc4005e2003d10002800094002ca023c0011400080000784000001000128800b4415082002f1001e8800bc4001a20035100168800344005a2003d100178800bc4007a2003d1001788bb000005a2003d1000b880034000120002f1001e8800bc4005e2003d100168800bc41a480232100004080080402ca00005000038830140078a02385009e28000004001e20035005c2003c400186a00e8400097882ad40172801d24009c0084f004000a20f8000600008e000000a00f80007e00000144060400380011d500

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceChunk (i/128) >>> (21*(i%128))) &&& 2097151

private def firstGuardChunk (i : ℕ) : ℕ :=
  if 18 ≤ i then 0 else
    if i < 9 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            0xb105842bc15c0ac05502a61520a8853c2981460a084f026e13109784ac24c12108d845822210f085841820810107f83e81ee0f207883bc1dc0ec07483a01ce0e407003701b60d906b034419e0ce065031818a0c306082f817a0bb05d02d41620af05702b41580a905282901420a004f827413009604a824811e08e046822411008704202000fa07903a01cc0e206b032018c0c005c02b81580a604d0258128090046022010808003d01c00c4054029014009c048023010006c03401800b8054028013008804001e00d006002800a000
          else
            0x1728b845bc2db16c0b505a62d11678b305922c61608af85762b915b8ac855c2aa1520a7c53a29a14b0a4451e28d1460a2850c28013c89d04e627213889c04d826813389984c625f12e89704b625912a8944498247122890c48023d11c08d045c22c11588a044a223111087443621810a084041c20d10408003f41f80fb07cc3e21f00f687a83cc1e20f087783ba1dc0ed07603aa1d20e687303961c90e4071437a1b50d906c035c1aa0d306903461a10d0067c33819a0cc865832418e0c386082fa17b0bc05d02e016f0b685b02d4166
        else
          if i < 3 then
            0x229114489e44a224912088c44322090fc87843721990b8858428212108483841b20d1064828411206102c8104052000ff47f43f71fb0fc07de3eb1f28f8c7c43de1ee8f6c7ae3d61ea8f4c7a23ce1e48f147863c01de0eec7723b81db0ec87623ac1d30e9474639e1ce0e6472638c1c58e247103851c18e046fe37e1be8dec6ee3741b90dc06dc36b1b30d946c435e1ae8d706b03561aa0d4869c3491a38d1068434019d0ce467033719b0cd06663311960ca464831f18e0c5861e30d1850c146022ff17e0be85e82f21780bb05d22e7
          else
            0x2f897bcbdc5ec2f39784bb45d62e91744b9e5ca2e49710b7e5ba2db96c8b585a82d19674b365992cb9654b2658f2c51614b0057c2bb15c8adc56d2b615acace5632b11584abc55a2ac1548aa254d2a51518a8253b29d14dca6c53329914c0a5852a2911468a30514288143ca185092821408a024ff27d13e49f04f727a13c09d24e227093809be4d8268934099c4cd265132498e4c325f12dc9644b025712b49544a524f125c92c494248924091a487243121090047f23f11f08f247523991c48e046e23691a48c845c22d11608ae455
      else
        if i < 6 then
          if i < 5 then
            0x3cd9e5cf2c7943c81e3cf1a78b3c41e1cf0a7833c09dfcefc77c3bb9dd0ee67713b79db8eda76c3b51da4ece7613af1d64ea67523a81d34e8a73c39d1cd8e5a7293929c7ce3a71938a1c4ce1c70a3831c10dfc6f93799bc4ddc6ec3739b8cdbc6dc36b9b40d926c53601ae8d6c6b23561aa8d4e6a434f9a6cd2e6933471a34d1668834199fccfa67a33b99cccde66d33619a4cca65e32d1954c9e64c3249908c8263d31c98dcc6863331898b8c52628313188cc4061d30d1864c286113071830c126043011804c005fc2fd97dcbec5f4
          else
            0x48aa45122090c485241d20a90147da3e51ee8f6478a3b11cc8e3471237d1ba8dc46da35d1a48cd463a31117c8bd45c22cd15a8aa453229514689f44f2275136897449224111c88d445a221106882440a1fd0f687a43c21d90e286c434a19d0c686143021790b485642aa1510a2850426a131096848422210907e83e41ea0f106e83141820b905a82c415209104681e40ea06d030813408a04101c80c405202100c8034001fdcfe87eb3f51fa4fca7e13ee1f64fac7d23e71f2cf907c53df9ee4f707b63d99ec8f607ad3d41e88f4279f
        else
          if i < 7 then
            0x5622afd57cabd55e2aed570ab15552aa1548aa3550aa75538a9a54caa5d52ca94548aa3d518a8854229f54f6a7a53ca9d94eaa74538a9b54d8a6a534a99d4c2a5a52ba94d49ca4d5252915480a3a51c28d5468a3151828bd45aa29513a89944aa2150e2869432a1650aa84d424a10504a82140ca04500a7f93f29f74fa27c13d69e44efa7613a49cb4e3a70937a9b84db26cd35e9a84d2a6853329984cb264d31a98c4c5a62130897f4bca5dd2e096b4b3a5852c095c4ad25612aa9534a8253128e94249ea4dd266931496249d24291b
          else
            if i < 8 then
              0x63bb1d18dec6863131798b4c55628313d89ac486233115884c3d61d30d5862c2e61630a184ac216103079838c1960b304d822c10606301d80cc056012ffd7fabf65faafcd7debee5f5afa97d2be45ef2f617aebd55e92f35794bc75e2af0d77cbba5db2ec1756ba95d32e8973ab9b5ccae6172cb925c62e15700b7e5be2de96eeb735b7adb96d6b635adad616acb545a82d31694b495a3ad1968ab425a02cf166cb2f5952c9163ab1b58bac4961cb0a5842c19600aff57eabe55eeaf3576ab995beadd56cab555a8ad15672b2558eac6
            else
              0x7233915c7ee3e71eb8edc6ae34717b8b9c58e297123889c42e1f70eb871c2ce12707381dc02dfe6fc37c9bd8de56f23779bb8dd86ebb74dba2dcb6e2b711b84dbf6dd36d5b68db36d8b6b9b58dab6d3b695b44d9c6cbb649b1ad876c2b609af2d786ba35c1ad8d6a6b3b58dabcd5c6acb551aa4d4f6a43505a80d3b69b34bda50d2168eb45da2cd14688b431a16d09683b415a04cfd67d33d19e0cec67333899becdd66d33599a6ccc664330d97ccb865b32d195ecab653b295942c9d64e326992ac94648b22d908c8263fb1f58f8c78
    else
      if i < 13 then
        if i < 11 then
          if i < 10 then
            0x7f8bfadfc8fe07edbf59fa2fcf7e63f21f82fbe7dd3ec9f62fb07d6bea5f48f9e7ce3e55f20f8c7c33e15f02f7f7bf3df1ef2f737b8bdbded8f697b2bd81eb6f567a83d31e94f457a03ce9e68f2e796bca5e4af237903c79e34f147893c41e1ef0a782bbfddfaefb77c3bd9deaef47783baddccee076ebb5ddaced17663b19d86ebf75f3af1d70eb775b3ad1d60eab754ba9dd4cea4750ba71d36e9a74c3a51d26e91747ba29d0ae8274039f1cf4e7973bb9cdcdee6e736b9b1cd2e68732b991cc2e5d72db961cace54729393dc92e47
          else
            0x89644ae255126892c48e24111f88ec47222f111888443a21b10c88544122050fd87cc3d21e30ee876c3b21d50e9872c38e1c50e086fc3721b70d986bc3521a30cf86743361990cb862430e1850bf85ec2e61710b785ac2c61610af85742b61550a985342961490a184fc27a13709884b425212108b844c21e10b08384141fe0fb07c83cc1e20ef07383741ae0cf06282e416e0b505882ac14209f04e826c12a093048823410a08304081f40ee07303881ac0ca05d02a813408604101e80e406e03101780b405202100d804c011ffaff8
        else
          if i < 12 then
            0x93f49f24f527793ac9c64df26d935c99a4c125e92d49664af255929c94249924b925492248524091ec8e646f23591a48c645922a914489a44522090dc86642b210907c83640f20590148023ff1fd8fe47e63f11f68fa47ca3dd1e98f2478a3bd1dc8ed47663b11d68eac74e3a31ce8e4c71e3831c08df46f63751b98dc46de36d1b58d9c6c235b1a98d4469e34b19f8cdc65a32718f8c5461e3091838c0c5fa2f31788bb45ce2df16d8b545962c715e8ac455a2a914f8a6c5322931488a3c50e28514189fc4e627113589a44ce26312f
          else
            0xa004ff67f53f89fb4fbe7d13e79f34f827b93d89ebcf4279f3ce9e64f2278f3c49e14f0277d3bd9ddceda7653b09d7ceb67513a29cfce7673939b9cb4e527253909c7ce3a71938b9c44e1e70d3849c04dfa6f93799bb4dca6d936b9b34d8e6c135c9ab4d4e69f34e9a5cd1e68333f99f4cee675334999ccba65b32c9954ca664d32098ecc6e6293129884c366153059814bfa5f32f897b4bca5d72e5970cb725b52d79694b3e59d2cd9654b1e5872bf95ecaea5712b595a4ac65572a494f4a765372979494a4651f28c9434a16507280
      else
        if i < 15 then
          if i < 14 then
            0xae056f2b775b7ad956bab595a7ad0d672b33596ac8d63ab19588ac1d5f2af7576abad5d2ae156dab4d586abf55daad5556aa754daa4d516a87542aa054f6a75535a99d4bea55525a915482a37518a8b5452a2350ca85d422a0d504a81d4029f94faa79d3c69d94eba75539e9c94dfa6d53629a94d2a68d34299f4cda64d30e97d4b9a5ad2c29554a5a4fd27a93749aa4c525692148aa4452168ff47da3e51ea8f3476a3851ae8cb45ea2dd15e8a744ea23d11a88543fa1e50ee867431a17d0b684f420a0ed05e825411a06502a811405
          else
            0xbb6dda6ec9761bafdd62ea7752ba75d26e89742ba0dcfae75737b99dcc6e57726b90dc72e33715b895c3ae13708b83dc0edfd6fdb7cdbe2def6f5b77dbaedcf6e5b6fdb66dad6d1b65db26d916c4b60daf2d736b7b59dacad616afb56daaad496a2b50da7ed37697b4b5a4ad19686b4059facfb67ab3c59c6cd5665b31d982cb7659b2c595aca164eb25d91ac89643b2058eec73637b1b58d6c6562eb145896c47622b0fd87ac39617b09583ac19608b015806bf95f8af9d7c6bdf5e9af25782bb75d7ae9d73ab995caae4d71eb875c2
        else
          if i < 16 then
            0xc95649b24591ec8ce45322190cc85642320b901c7d63e31eb8f3c7963b71d58e6c70636f1b18d7c6ae3531a38ccc64e31f18b8c0c5f62ef1758b6c5ae2bf15d8acc54e29314589ec4d626712d892c48623f11b889c42620f0fd879c3a61bf0d9867c3161830b9854c26e11b08783fc1ee0ef06d835c1860b705982ac13608703d81bc0c605b02980ec046006ffb7fcbfcdfd6fe17ecbf5df9efc77e1beedf62fab7d1be5df2af8b7c2bdededef657b1bd75eb6f557a8bd2de82f35794bc7de32f13785bbfddf2ef7779bba5dcaee376e
          else
            if i < 17 then
              0xd9d6cdb663b2cd936c7f633b15d89ec4b623b10d866c1f603afdd7d6bdb5dfaecd756b975c3adfd6d6b5f5a5accd63eb0b57fabad5a6ac7561aadd546a8b53ba97d496a33509a7dd3b69cf4e1a6cd34698b4bba57d28e937493a47d22690f485a41d1ee8d745fa2dd13e897443a1ed0c684b41ba09d02680b3f99f8cf9e7b73d99ebcf3e79b3c59dbcebe74b3999c5ce066f73759b5cda66cb35b9a7cd2e67f335999cc9e64731f98ccc566172ff978cbb65cf2e196acb4e5932c395dcac65572a794eca4e51f28793ec9e64db26992e
            else
              0x1da0ecff66bb2bd8fec4f60fafbd7bebcf5d7ae3d6aeb2f57fab3d55ea8752ba89d3ee9e74eba6bd2fe957493a3dd18e897433a0dd00e7d73d39ddce8e7173739adcd0e65731f989cbfe5cf2cf95bca7e50f26f92bc93e48722f90dc83e4171f78f9c78e39f1bb8d1c62e2e71638a7c4ee25711787fc39e19f0b784fc21e0df05b821c0be04701b801bfadfa6fbb7d1be3deeef637a7bd1de7ef2b791bc4de06eeb769baddd66e9f747b9edccee4f71db87dc06deb6e9b6fdb4ed9b6c3b5fdaded676a9b4eda5ed2368bb3e

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardChunk (i/128) >>> (13*(i%128))) &&& 8191

private def guardWordChunk (i : ℕ) : ℕ :=
  if 60 ≤ i then 0 else
    if i < 30 then
      if i < 15 then
        if i < 7 then
          if i < 3 then
            if i < 1 then
              0x55dcabb46810014001a87410e78014001ad3b1a75b4ea1a01208a41200830105208d0e734e97b300034007b4e700f201e5a74008119fc33f067d8cf819e6327c65f8cf787aa33c863e0c7c19dcf6586718cea7b2b0f506740ce755c033986728ce319c4337c66f0cd219ba3371ec9aadd55b233346630cc37b2232f956ac81e903832cdec7bd8d436a86d50dea1bc879ed37d5660049009286e50dc34de69ba01495658ca119412069ec58c9b191e31dc6448c867b1232000020c7e18f631c46358c6718c031646238c580006315862a8001187c30b461b0001186400050d4a1a869b0000955a002a0052d35c0010028
            else
              if i < 2 then
                0x1c090fa8007800f001e380c6ff0dfa1bf320b46f58df81bd037906f10de11b80376c6ea8dd01b9e37386e58daf1b5720aa4158d9e440c88161f443e76a26d44a1f343e41b4920a86d1a1fc87c4003c00c00186a22d440075c82a1b403678015b50f6a1c0004072b50d0026038c6cdc8297b6ef6e06cb0d92562436246c20d7f1af435d61ed0d731ae8f6c06b90d721ae235b865e8d6b1ad435846a03dac6a02f6aded534fd7b50ac0c0008d517b4eabe957f8d3b1a6af691ed121e21a5c34b5ecf8d2c7b4034a46908d1e1a38346468b0d151a263445ecd8011002200440088cfe904af6650eba1d669e4d3c5a77a1d2
              else
                0x2c2ad480083dce1d0ead35ee68e867b96d4b1ee6014900220044006a2171d0239f07400e7f7b90f72510a22130282d4a809f813e002604f473d0e771cea39d07390e7019f2003467c800d001a005400680151cbc397641abdc3905ef709a9243ef87dd0fb5a91b52287d8048c039012a0032003c007c834906638f87040e3d185e31206ff8c3c7b8202180938126024a0491a908e3b1c5d20c959e0e361c6320c159d0e3490623818090011f023c004062080190032004000c8010002a38c07170e2d566e38b07140e271c4cacc87048e2218910fac08d2b30184720bc70b0e147b7c38447070e0d1c143824701482e
          else
            if i < 5 then
              if i < 4 then
                0x87faaded5bd019d1be237c47820f171e263c4a41e8f0b56ea3c107818f001dfaf7c87188efb1df43be400c81a71dc8adc000c0019446a0698777c83c1c6236507760eeb1dcc33e07718cf77bde3b94677223390768724008b53e6a7a023000c8ede1db6f7b476c3deb7bd0f79def33de57bc8f78def143f887eed4e55b2a22e445a88b1115b5386a6e004c0c13de11d983b287638ec21d7aad85eeebddc1d6ef76da9a8eb31d64ad747588eb01d5a3ab07558ea11d3b20e474e0c4d7ba8f74c74a8e947ba23a48745c8381d22f7400b0b530002088721f8c3f387e4057da97801044350fc400800101894312a1f80010
              else
                0x6aced59a20802320463103c117c40e575caeb47c68f8c1b1e3e247c4440500200052206440b0020005220544091e4b211512a2257001c086c10da256008d21147c3aba71f023d947be3e091eee3dd47ba3e081ee43dc55d0b55a6ab230dd5cf02106aacd56000a3557001e3db47b60f6b1ed2f81c7b30c3744a28940006b5546aa6d549aa8800d1ec23d7df0248436a9e329067c8f5e1eb830a24210f511e9cf8007a38f471e823cf079c8f381e6eae58009800f03eb10062000f30000cf7e5eff80066a96f7f079548406a90ae115c30f287bee3c7241fb5456a8af7d1aa2483e6a80d5021fe81bf447288e1aa13541
            else
              if i < 6 then
                0x20003ffc7ff0ffd6b00d5fc135027004de09be21100191ff83fec7fd0ff96afcf866426484d7c2ef8587f78fea1fca3f795e50fcf1f983f647ec0fd61faa3f4d5e20fd15786095400682520032004000802531950f8487e58fca1f923ed87e28fb41f843f007df0fbc1f763eea20f2269001a33b07dbc41b8834898620cc41802a889a220bb5756ae910595db8011001c003c7d78fae1f583ea95da0c3a186f212512c22656ae2d5adab8225e02080411ab78014048121247d30fa41f44aec07d08f9f575f211e20a00100028898e4243e0e1f28f8347c90f911f203e29f063e0b7c14f829ab5356a6ad208d9ab40f8e
              else
                0x2108420083e107220e110fd5ffbe3820d521488318dfc7c6af8d1f19105620aa414c1553e307c620aac155a296001a0034828104f57f0afdd5faabf457e6afc88238dc77c58336866710462088410c821104200e201c46241041208040fc14d829a05320a6014b903e2078f8a481b9035206440c621a443388640050006801518923124818102a2052408d5f2901e7c2ef89480ac42f885d10b6216442b6b1310aa214801904fe0a0c11c001905040a0814081be037cf885f103e1f909d10a1f0f027c6b10f876213c4266b0cd61413c44256b084024804227e200e89f80e2809045028a01ac10ffc200c400df0b2bd9
        else
          if i < 11 then
            if i < 9 then
              if i < 8 then
                0x8898f949f28b5c77ca0f93a42e91075872440e2250f502202f92c87e90fc21f0f91e42dc85a21c71121ae0b58e6b1c8ad8805be4521de43adf2210e821d443a086f90de21baf90c86e10da585c433c8652c262186b09561244456b76d6e6222000e001c0091f1f35b4217e42f885e90bc2174b08085b90b6583c42d085990b2216242c085690a87c784291ad90e0f1882383c85135b16b608aa5ad7c8566b5cd6b400cb5ac05a2d6ac683000f1960003c00a8010003201c46518ca3193c327884f002b05960b29152a21d4548003400c001800300b2416400182136424484a909390aa4249606108d211242208439085
              else
                0x22c845148b1916288cc45788ae35f522b6b184634115522a8f9ac8a79141228044fc89c486d90d921ac64135eb6bd4d789af48d9d6bd0d79daf335e56bc91192231b5e3226844c5f33912a22524498892ac5158a0f98c890a1af45c2003c009834005d80cfc88f111b222e445a4332c4e589b2194653445e88bb117222dc45a06440c8a22cb5d745aaf96e43121cf1b3ad759aeac4576ba60cb5f2d3e5958912185ae8a2cf064e8b39ae8032590c1217dae6b5cc45988b2c0088011221ad72dae502c80020003800ac45345948b25164000d00200054008830c7cb0f959f2ac85e88a1113a227800d00200051ae2000d
            else
              if i < 10 then
                0x464a004800900d801b000448f111de23b0475d64b2ca190f121de43b487546428c8118fa31e6c14d82518e839b02ca8c6d18d02e1027a004c8e491c67d1311a90d721ae462e312518b0c49036a31286f8802b189245f01ca11c3238247008df44697d0c46f08dc2c8e591ab22d644ac87590a46a9641ac822352b20163fac7e58fab1f1b02038458f40054147001502ae055d63c11a8234646888ce919c2336466a43948717d004659f3fa30546088c0d18123016bfcd7f41bf037d06f80dec009b5fc6bf646408c7918e90e0f9f88292c6c7ce8f9e9f3cc46890de45e64373e7622fa45cc8b9116f7ce445ac8b49168
              else
                0x24643588918923088f648bc917800d468cfa60916922d245848ae23d1229244efa5c9111220880a004000a447988f0004000a447788ec487e440a24b001c8d101e803d044ac011a440921e88e4fa54005487f90fc335243eb6182420483c907120d2418482e43e487b2410342119ca338001c0efc1df2337466c0ef400883bc053cb2d9f481203240247fa43d2cb4187647ec8fc11f588dd11b5b0883ad88d801bd199233207580eac8f9232e466230b01d482b9001a003400a03a8074e00508f891ee88d630a06143e8e7d1a47ac8f511e923ceb2a073ebe8c46568ca9b08000e073e004000680107d1847948f1a324
          else
            if i < 13 then
              if i < 12 then
                0x7d5e346894c0ca8252d222470310e321c64a5494a129291104a28652ace5250a4a01f543ea96c808d851b0040e6c7eb38d6712ce159c1221df53a35a46bad8f1b1cacde6c728d702028405032c0052443126b24d2b370933126124bcb36892c925724ac4951f50acd859aeb35966a924c59a6b349b1a488559a31215b1980138908d8c892512492491120c008001407d60fa89239246248a4910614be9e247c3b5891e91435998450c1f400ea002400c9b17800e001c03a80092ccb24720f8966403698900fa6e44244828903220e4411236246afa65b1436276c4cb305b12447e88fb11f11a401b56c3c35886f8acc0
              else
                0x2c4cbc9912d355a644c9c99313257d94385db31b6620032004c009846a02224c8c991131f7d92fb1e44736606cb1124d1c3b65f6cbd1249b2eb65b6cb4d96498e2d265a4a4c6098b0c2322be4c5498a36570080457df62ad225a42fb1098893107d84fb01f5f44907d7afaf09813eba1c0afaed68b11a425e84bcc978a37c5a1e308c97711a425da3a1168692ec25d2fae49740cd45a144b9e2478e0308781105b28843e5a0ab412446ad02189a4b5896592c425804afc95e12ba25704ad167b448e91172228959a36c25644ac5f583649084a4ac095792ae59e0b3bc956448b001a003d675842025524aa094f929e
            else
              if i < 14 then
                0x9811275b43b6866d0a8eddb41449a89331261b4000136cfe4e389c5ad552714b55244b3edf6cf4d9e400a36786cee12bc2571388094e12b425604ab095412a5f6ebedc7db6fb689bdbed95a9a8ec11d701b56ce000691d7c4977db0fb5c9bc3ed67daafb516a60444474e8e9824a84940020121c249800d26e84dca4493ed326d84da9b36136826ce4d9a44a489226be4d751cf935a26b04d5c9ab3ed126a2b5089a6bed0269522416a0934726844d0a44793437d9c003c0112d3e001e003423f8481001a4d089a093405a76fb3969e2d3b2676fb3099c9338266e4cd899b133508f0402d1c784776cca006800b0016
              else
                0x280a5005f7abef36d6e4ff09fdc8a0913f22789fb13f427e48fb4289a3e90a24fbc89f093e06d5f13089ef85090a1112fa25ec4bc47b08f5df78b6ac6d52da9a25d800f001e8f50007ad785aecb5d16b913ca278e003c27d043c479e8f391e6b69f6d3cda75b4e369b7de0fbbc8a1c4b7896d12d625a44b38964da69b4c82929138b5c11e2a3c88962fbb8263014309e013c1b4c04ef6d2f12c225784e900208f19b4a3eec7dd7226df7504de478613751e104dc09b6fb909d9c89a7dd2b59a44c000f7dd0fb9d6afc4aa4780133800b000f099a005a2553ee67dcab56d1de8e174778b561f7213a4895312a2253c4a2
      else
        if i < 22 then
          if i < 18 then
            if i < 16 then
              0x48129014055055d480a9021b6ab6d46da6329c6340d0b89a2308ca3e0df11be2b6d0007800f001e5244a48148e915e5228a44bf02291122ba456b6d26da21562267c4cd9158fc00a43befe29025200a3c947828ee51d8a3a947428e051bdf7e146b28d63468a2c146718625194a322da45b46b6896d0befb7df414ec29d05390a708ff91fe94621a34517ca2e945c28b4514ca291450915322a2453ad936d82511ca232d9247f68fe6266052f0a5a8fdca223ef87df28fcd1f903ed6d7e14a8294801305c2510ca1c14427dee50f0a1d8dec286e50bca1a143322471328a190ed3285a509ca11141c282e504ca071409
            else
              if i < 17 then
                0x1c0038007000e001c542ca7b9509916cfc7626ec4df89bcdbb921936ed6dd8dbadb7536e989bab7aa45a14ff7e3922cca7d94fd7e3253dca7b0eb519f232900082de45bc653c800a807900f20040a7894ef7e2e53b0a7594ea7e2cb77c005addc29c2fc39f8a14dd9162b755f8814da7e1c47fa45814d119525330a65adcf89b0907d20f241d4839135c2b7056d0ad815ac6ce94c97e165320a55adcc6db9135920c2417482c90542b300192986904ca6094b55b943819f8494bd2912fc1df8414a90020005226ab6db6db452e0a5b94b689a852d4a5714ad89a6db616e0149d5b725258653adb75b6c30b16dab6d6
              else
                0x186e554861895512a9e313570395505c0a55302e405c75c06fd18aa485c6001c00382e2801389f4fd15fa215479180fd0e45f95462a8a550a45e95412a8054f8a9d15369170915e27cc4f87e7713da27ac4f489e6914800a0014057513c5b81c4f07e7400adf9c80302a3122ee45d44ef001a003c12701786e040038a9a3f382a6054bdf9bbf360b6816cd22524495bfe0034006801400fc035c1432dfc5bf654ae45c952a7e68fccca90bf2d7e6113adf97adf718d05470a8d3f287e58fca9f94a4412a30dbedb7d36f96df01699f9315165be654496f8adf07e45138a27236f26db6006121d800e89c6dbc08790018
          else
            if i < 20 then
              if i < 19 then
                0xa91f628b45158a29144d24037406e7e91f4ad995b22b5c56c4ad815af8a2456b8ad6ae272b58fd9dfb33f657ec8dcf80088018002adcf5b9e15a78a22fd88ad315a57ec2568e28815a22b3a566cacc2e1e5c3afd70790158c5c38b86d70d2e196e52dca1b93b71b8a04dc99b92b7246e47140db9137216e40dc7db8f246e48de91b9237371d6e38dc6cac4ae175c2d2305fac45022b065608ac080057eb4fd6570abf587eaefd59faa957d5c26fd50abe246a0bce91a570924680bc2dc49b88b71048cf14040d815732ae4fd3dfa6956b89fcb834ab515685c16b829fa40c35186a555caaa9554189a4d8d70444fc
              else
                0x1addadbb8376f6edcddb40b448cf2bb0dda925545300746dda6297c52e001e0add251a42d5c94003525100104942928124fa49e493ad82524e249b7ef4dd9dbb337656ec914aa294a4971a16fde468595cf5c925738052376101481891249a4920c42dd79baeb75c5c88dd6dbad37596eb01865babb7566eaadd5171db7536ea4dd45ba802402b8a570cae12e387ef0922dba6374f491e9239246b74e4918dd3400c45252b8056fcadf3f737ee2fdbdfb6c5248a47148a465c8ca2b7002f82bf15b72b6a312228bc521001f148228f451c8a35146000795b4001a0035ba1374105b4006016d000d0c08180c3010601
            else
              if i < 21 then
                0x6180020002c8e22cf033e067bbf952cea33b8b3416656f1cfe45fc8378a7f1cba00005965f2ca65960b2a48db91ba020c04148dc439cd3a5ecc000d001ede2003c807969d0197c67e0cfb19f033cc64f8cbf19ef0f546790c7c18f833b8b273f8b7f14fe25738ae7091aefe1dfc32e6e5cdb235a46ac8d44984930629d45398a7114d8b1d16385cd458d8b1a16337f0858b4b17962a2c525870b12c8d22c444310b103f822c225830b042e5f5cbafe00afec5335cb6b96a4683f7f7efc57d8af9ae572be057b972a15eb2bd2b9440f53773495a92b1bba80110c72ddd000b95e21a3657846542e502bc030c4aef8638
              else
                0x2dac5b54b69c54a8a92de98345868a0d12fea5fd416cc2d94fe95fd23fa37f445b18b62c5477f42fe81fcfbf9e6f461a01bd137a16f4093c5278379f05ac5b108d3c5467f3a3c187833f9c2d805afc65296bc7f36ba7cb3b24ea6f3c93a400c000d0cfa005400abf9b2d745ae1271a4e40020004006480c900305ad4b5896ae2d591505fcd3f9a46428c81b04a4de49bade7526e039b02ca038126da4da0456004c6748c2b8a80fe59fcb48e72d545a9cb5348e61b28ba4cb5296a22d425a80611a4d9001e5a78b4c16972d225a2cb4316857f2eba31745967c6f2b238c33724d56f28de4c008801801f003e0008830c
        else
          if i < 26 then
            if i < 24 then
              if i < 23 then
                0x2e425c81fecbfd82e2a0015fe83fd6000adf15fe9971191e0df097662ece1e50ff39fe5bfca7f92ff21fe3bfc67f8b155a2aab7c05d8c9441287a50e4a1ad4e1a9b80130304ff108c997041d8e5c0475eaec47f82f770b7f3fc06f7c5bf0b7daec12df43ac0b7c96f82dee5bc074ec8ef2dd83135fdcbfb891dd23b647648eb8a9f1539bdcb7b86f6ededa475bfb67f6abaed75d48ea7f6437d9fd8bfb07f5e006034c37b26f60deb9bd680188a9632086410c8219045b88b708cbd7f5cbae575c48e82dbebad575baeb649f293e00aa8189061c004cb6d96da2db2fea8b6b8c235d5c003c008837807340045bd40015
              else
                0x6fe8dfb9bf9b7f26fe2dfc000980130db494e0ba897502e9f15b9bf737ed1b3a5d322b6c56c8ad8ff84611c56b8ad494be2b4b7e76fccdf962b445674a52df91bf1859b0d9294a17788ee42e88bbbd776a5236fc45d1c20986c70020073d29245668aca94762b2456302a8948a2b137de6fbb15840070015001ebb9cb9e173a2e703ea861b8c9791e8bb9128c37da6fa8df65132a25e02080411bec0014048123d0b9b97352e66bb88b9917305dc323ca2af8010002923cd28fbfdf2e56ff78b9197292e505c89feebfdc7fb6ff6dbe9b7d30d7adf49be88f8e6fa0df3c11886bb8ab71568117c559575caeb4b931725
            else
              if i < 25 then
                0x2f745ee078197b7920438c5ff58e311ddf24007188d942f605ebe47fc8fe91fa07581752550701ae0392a7830500260038007000f8ae8004cbd517a95e5c5e947a22f2c7fd2bcac006af2a0e06bca979480100266003c2f1b80a2f3a5e70bcdb809001c0038a8fb5297fd05e6a47cc8f891ef23e9c0338057008e00d79006fc0df41bdc00c80190030006437cc8f92eea5e40bc717842f025dfcbbd977970025d98bb317762eea5dccbb8c8f72ed65da578317642ec65d68bb1176191ec5d7cbaf17565dfc950400b06e74a805d50ba506e500280040007800d8ae60050008000f001aff95ff245728ae21b8e2b8456f
              else
                0x304e6098c12a5704adee0a62c345858b09160c39781f54ade605cc0d98133030605e48918150e5c1cb5fff872c4ada3208395872a0e241ca5c14981430264024c088e05301e6040007000e001e003cc07180b922316046118e5f1a3afff9ffebffc30086009ffc98001cfa39fa486490f921d243401625658b00003c009800e7046e0880c4800f92165fdcbfa97dc7baf242a484bff67feae079c0ec57f7038e065c0dc57e70345fa8bedc9082fc85f85ff917dc2fb65f60beb97d02f9effbdc0a97ce2f9a5f31ff717bb2f8d241e482b8149206e051ff625588af095592aab81244f01c20384c5772f705efcbdd97b7
          else
            if i < 28 then
              if i < 27 then
                0x4b1400412c480108b22e14003740201996308d2c3af844b0c00400068017923e6228c3b98815f06be08c3c9878803c960d2c238497096004c39c875f0a90e1297c0401c8033006e00d0057098ce11d2c1258130ea61d248e4018802c88d111a38448b1e96012bfb843034006822c700130eb81d680dac91c802861be008c00e30bc6144c2ec00b80146160c27491a9233001a002985530a81d1648c491770721d1e0020d644af81d112bda57a0e8916303a3184d3098612cc24c916308e61207051847308c61057b82f758b17162a2c4c5887068e0cc00a38323080bdbcc1e183a306c60c8c17af6a305860aa0001824
              else
                0x8b3d01043cea5ad70f8e1ec009800f808100fa01e403a1904beda2cd4599924b24912d6247070f4e1e5c3c38770020005400b800f06d40da81b5036a70ec0059c3a38734b4e9698007813d70e41b34366c5978b2c62f4c5e0016002ce1c5c37afa84b40005c00bb86e70d81e452cf98bb3170be88c58492380641e2c00b38685f4096643c4801d70ce1b412cc18af315d00be017402d3154be78c54af9d5f36be7063418a7314b248601625948054be5d2c925918b2b16503bb385e8b2700a17cb2f955f286284c494026313c6276491189a5f18625cc4b4921312500847309363311cbe1649045908b2496352c6258b
            else
              if i < 29 then
                0x92586460c8cc05e322e53d875a8cf9194800416f22de329e4005403c807900206454c89991171366438ad6190c80b800057eb190a80ab016cc84c92b5fa1015cc82c05523fd24a8c800ca95f9663f4c7e18f931ecbf28678c9289252e2506d40d6331e863ce02898ef31da321464245b80adc15b42b6056b1b3a636d7e3b8918b6e97192e2a5c44b861ed400b14c34b8463a4c71afc52293013cc730cca809b0138af18010002916d9b6db89029706394c7245b531c66378c6eafc08b6516be2d645a98b4d16952de800f7112e21e023c046808a63362d240444b65010d2d8a5b0924ce20dc4138817100e1fdc3f459e
              else
                0x7e8664d8c9ac9347e8122fcaa31545326654e8c99493048af13e227cc0738b91171e279c4f448a4005000a44f10574dc0e2783f3a0056fce4a8c0030926724ca277800d001e09380bc000e6e0464c60391530325f01c5f9b85b40b6691252252dff001a003400a00d700fc0a196fe2dfb2a5724c4c9740707e6664b2035406d8b8901b17f28c682a3864a6033c0697e54fca522095186df6dbe9b7cb6f80b4d0194c942fe3324cb7c57f13f2289c51391b7936db0030975800744e3714243c800c000e001c0038007000e32486488c8bc92f80c316f22df38a08b7a90c9c4fb89e6dd6dba9b74c5bc925ab7a8c8dc060
    else
      if i < 45 then
        if i < 37 then
          if i < 33 then
            if i < 31 then
              0x23d865c8cb88ca78bb31484007c5e28bc1177a2ee45da001f1760cb7b007600d0234790158c32c46584cb030056008c00d80138bd7178e2edc59c5d17174e2e5c5c38b78a06e2d9c5ab8b46e3edc79237246f48dc91b9b8eb71c7166657d8002fff926d02262e8995c32b66568003c08b8114bffa044c088810f0218cacaffc810a65612f407e34bcebfed2f305e1715ce2b5c5625e58ba006c0ca9c08232a101f8ca5c5cd5fec55a8ab42ff45fe701ec61a8c35328064fca7c8c4d29d2bfc62e58c37185030c4aa8954f189abfc0c9eafee32741f543ea2fec80ee64dc273800e001c1f4c009c4fa80ecfd10aa3c935
            else
              if i < 32 then
                0x4c14982530426076ed49819302c0a671e4e3c5c7838ef8bdb17b1300c0a51a506628694301e3312e3b012107f5048497f92fe87f471d2e3a1c73b01b71cce395c7238e30c32e389c70b8e071bec069c6f38dd71b8e36c1201988330e661980bc0a44bf0dd31ba7a48f491c97e9c6d25f971b200622f519853308660e050c09f813b026e2f4c5238a45232e46500be2b7015f8cbf000f001ee351c6982da00300b68007b8d271a2e341c6780104be117a22f3c5e68bca97cdc6738cd4be065f0cbd997932f456c0ad7c5e432f2b89cad695ac8131025e04b40957198004400c00156e7adcf0ad3c5e3812665d0cb9c092
              else
                0x33ea67bccf599ea4c5467a400299e433c302f605e49418176e441c87c5fa8bf2e43a4a019e3607c5224a4494d3927e52a4a5480150020984808901120038209000e001333c0677ccee0c4d33b6c0e8ced45f61c06988130f86c8817117d1c85c0b86070c0e581c19cd0038956c00e081e103a003981994b82964672e2f98f50927ac0cd81919c3337e66e8cdf40b3816302c2057c0ae7204e405c8038fe71fae3f1818302c6050c0ba2f9302d6054003c007b026815866b98133025334ee3d8cd219a66044667cccc999e8be23a64cce40aa4c20d8262f8452e71e80576297a4a3068a0035216b01b001e0051306260b
          else
            if i < 35 then
              if i < 34 then
                0x612ac2510ee40ec81d6697984839376126c249339b9368c12c241847c94835666ac8d559aa9354e6a98d52c94735406a7cd4f40e481c66a60d481a97352b181e06fc0e0351a6a20d421a833501037606e0c2381b43bc4d3d9a7134e1035cd341a6434b2e4ad837b06e34c30359836c0d534ae696d8359a5a1ea0695cd2a494400126940d271a4c348e6914d20b0651ea033c4d220d1c34766900d1fc0d23478555a0689a1f345e6868d151a29819d0334d109a1f3432684630240c48c06990c420263f60a0c152062c0c84c7a98f131dc0c7723ae471c8db91b7234c140d0645fe818b0310d031a0533de67fa06099f6
              else
                0x8c3b1871354a6a872a3186e30d1b0d8216c2f230bb94a8c2c229230ac6151144094c12981f503eae53400a8015002a004000841098204c2e1ca4a69d3611041c450089f0d62004c0cb067e360e6be60829af58c28c2d985ab0b4820c6c00d7f9af961646bd58589af435d09a4d85630ab35e26bc0d7726894d16104c44a80d84d140945c9e000b81fb03f00059ac235c26b9a07cb0a381f02241341888b35c89944007888e0b9ce518d7030a035c46b84d701add35b26b54d629ad400200052307460d8c192524d691ad1359d03da07a1ac281e503c4d55c0ef81dd182533d26797276e4e9c9cc60a81d703b42ab0030
            else
              if i < 36 then
                0x36a4c3acda61b4a72eb04a60949b488250c39d8721b4461c2c38186fb0de3686c37135f26bc0b670495cb686050c0a003dcb7b970197e3985cb70c791a1632924a89b4082446110d9e1b1d82406cea318411d61b0c35608e30d661aee5a00068010002a00380169b3536692540b1f163c3663046a08c1b2b822e6ca8d91b0cc61926c88d8cb953118e6c3cd8c41148226e589cb0395e1188e569cae026b001e04a40949b176184e565ca926b54d669ac631208bc8c469ab93571b1582240be817d39568c451885860b0c118469aad355800f4d5ae55445b88b64d58e5520889b143626e54d85f410e361e6c3a086a414
              else
                0x82907064e0a1c12381e70120a21bf637e26fb0df3c14237be6f74ded9bd0624f0504de7b123827e9b7136db9937324996631f463d8c7819ec33d814f37866f0536cb11c623667de4ad463a8c726efcdde1bba377304e988b31158c6e00b209d8014376a6ebcdd71bad8c6a6ea4dd43112374e6e98dd21ba337446e7cdce413737343984dcc9b9662146e498811b8f8266c41e4ac4633002a0036098814292ae6e10dbc1b7761fe6dc24ab30fb61f26dadcc026c702cee5fc46f397e4d8c237446e801c0038003400a495636cc6d94db21b6336c26d8187a826b03202358018265248b06d70dadc95561e1254d8778d93
        else
          if i < 41 then
            if i < 39 then
              if i < 38 then
                0x38ea71fdcda0dec38fa71ec62414b8296452c87a8496000183351cd880394dfe9bf5cd8000c00729bf474cb1510018c53cd471c6e82b271b4e359c6638d43134e341c6222440030007800f001824802ef8015735a0054e301c5f38ba716ce19495e38a30558e261c4b3894245848b39ab4dee003800a001410927124e244642388a710d8a1c15482a4c50589fc14e385e70ba4aea6ec4dd69ba848526e91214e699cd2b9a47346241dcd10907734237ec6178ca818d04aac6f61c2b184600ac48226127340029c4818085733f19060a6199938525224a449c28733c00ac481000400571900e121c233845256ce10c14b
              else
                0x3990731e4b1c96273c2e781cefb9de73bce77132ca6598c949c9841d39d94e4a00344a487cd82e719260b7c17282e305c20b7b18a631705b98c51cba82db05b20b5b18682d505a4016464782d1191938ca71873a1191a0b3c16682cac60ce57b1823730e731ce5b9ce44400f080d7c645739a9c4800a496162fa729dce4b17a62f87295ce41ca43947057ce511ca1393c72747308ce13938726d8b7b16e8c889c15384315e3910c5b6322316b62d07258e439c9462c27248e48a2cf8c860038241892e0af8005400e000e62c2723d8af1c8e391872298ae802b4c26984c00e006e4e0ce6d44949c86390b0570e421c82
            else
              if i < 40 then
                0x3a750654e9a9d333a6474b8e951d298325064632931ca6392c7218e331c7638ce8106119d263a4a7490e91c18e3a43063a328b1c312c87480e8f9d1e4e969d2815d02eb74041b18363001992d31940405464f002b1939d008962831a74693a4c18b00282308450080a3a2ee7fd8de1d16637654f20c51d123a227440e87418892d0068c0d1a74512bd061c4af095e002a004ce851d053a01259a4b3863d03b1060a0c0a74001120224009a73f4e7c9cf60c01cfd39f92594e7d39f439e6e7c98d6b1ac635647fce799cf34e72c6a20be900439da73a0e721cdb82f6e7b0e709ce039b07350e699cd2633ac6718cd9cd1
              else
                0x834f0694ecd1d993b307638ecbc9713b2a7646330a77e4efac7d1d17ba3463e87614ec19d703b02e8be0d0c1a03ae0c7bd8f680130026004c009801c744ae8913b8a7704edee88dd10ba1f743a004c00980130026332064d0c9592e125be32d8010002a003400a276c4ed6759232c9d5e8339066ceaeb1e663c8e8686240c6874300055d0b80148cac21493b2276312fd0668eab1d543aa706664b688d4090825ddd09ba104ebce8386253a0d4ebac7642fc9d513aa0753cea7093e4eb825cd3ad801c0039195464d000f12e2752e4b646543a947524ea41d473a8cc758ea01d3f63a7065e0cb01b563a5194d8e8001c
          else
            if i < 43 then
              if i < 42 then
                0x3bd477b0611c1c16452c8a1d2f000e4f569ead3d509ba0022c89cef41de432064860ef18c293bc477420df41bc3bc0777e0dc9dde4f4a9e7a4bdc97a3bb6e975d2dc66f8cdae960eec322092f23dc0eea9dd68368774cee71dbe92ef25d9d23ba5274a0e93d3cc244c4c2c02300460011011a9e593caba4d02f0e93233432171894c858ee6b215642906c4ee441b00072c849d2541af064026b53c8ba494f20004dd239dc93b90c83e4bac9743b8a42ecee19dc23b8076ea4b99db6641476cced91db1835676bced741ad640d06b1d1fb205001a003c00981ca8cc8268a4b910523b4c76958ff3a3a8350c7f0ed11da1
              else
                0x3ce079bcf369e6b83d2e9f13eca7d874f6c97cf329e648d10798ce1a9e6264b47978f2ec67f4fab1a1cf1146868d0b1a12341c6828d022781d3a1e583cae795a0f3a7cd4fa49f453e827cf003827653e741e583c919fa0f1c9839308e9c53e2c9833ca3078a0f049826490c91cf25c1dd3c8e7904f1f9e2a3c7cc9159219e3a83b878e633c8e051c0b076d3e09e363c6a78d0f1941da83b2004000a3a6a74d204080080997052a004dd341e293c50789e0e91e248cef25f93de497f3c4525f8f109e20839c786a4be9e0f646c6c88f061e0a3c1078199199dfd3bf925f0efd9dfa3bf077de0e40f6c3be677c20e241c2
            else
              if i < 44 then
                0x7568eacc31bbab07559263140428087553262d40428081862ea95d5205c4015603c007846a004be8a2c50cbaa3001a003c008a8084d889b11d51469f8d3c28606160c2c500d0836106420b841508261042801840ea0013ff803c8d391a6e103420584067a3cf47420083feea6dd4d3a99753107f8f441e8783f67a1a0fd1e8383f3262634b49873cff1a5634946908d1c28020fa8f503cfc79f60fa49864fd49fa5d44326f750e004c00980130026ea180d5234a1a503278f3d1e78750aea0e0f9468c8d171a284fb89f70026004c4fb3a8383e0c9b20f8c1f0003800713f2a7e400380071d413a81750107bcf3a1e71
              else
                0x8482640cf77c995847c3134f75c994847aec09d80c23a8473264e4c8a83e75f0ebdd41ea83c75e8ebca11b1ee73dcccae0f729ee03dbe7b74f6e1edb84647b5cf6c9ed63db07b54f699ed2001e28f451e3aed75d8ebac008a83784607b38f66c22c3d992640f649ecb3d947b221141ec63d8acaaa1111ec0844d0890f5f1ebd65470888f5d32a03d667ac0f57c221653aca7210fc21e843aca6a358c21c8438a0a5414421b8432ca60f53c98e3b807a8a4c69e9d3d3f07fa10b3ad375a4eb3e35746ad503428a05133ac58d529fce353c2158429084e35346a57576eaea3523ab98d46ca29d5bc21065127a5d9443ab6
      else
        if i < 52 then
          if i < 48 then
            if i < 46 then
              0x7662ecc000780110022a1840071f4884d509be4ccc6be84daecb2137285f006909b596c93e918d109b0fa29f433e8509a2133c26684cacb5e4cc42648d70a16d42d2859764627ca35bb2d665aa7cb596932d184c509861303b1e659e118a12f32ce84bb265cf90425984a7095cf8b9f151a507c4cf8946b5001e003d427a84e84a67c3cd1832c884a2ec54f849f0984a03a761278dec3e0c3120f82000f001eec45426a84c001e004c0098a50932d0934f7e424b3df5092a124b2c23df2a114497a846001f0920f7a94c3848f0914bcb9ef21beb09121210c2300802930525b2c07610ec1c0080011001c1205d833b05
            else
              if i < 47 then
                0x3f0acbfcfc10d123efd0a2e14546cd8513269ddadc9a68510640c0014286850a000a141c282934a7dda4d23b558d98ed4c546c6cb8d8f268cfb949a293411b185430a86769227cc625287a768e7da4fb38d281a50cbce14032f23ecb09fc46c32f011b0a1e454205440026004c54188d384fa5e8613da87865deed09da0a87776811b145408a8050ec007400ea875001d2674fadc6c484f27d6a13d287250d8ecec007a87014f4004e13c9f573eaccba197500c4078e0d401923b3850d8cba1973c2773ea109d6135427465cacb91d9ba86665c629d813708500418ecd9d9a9f4c9334a192139427184e0004d431a862
              else
                0x3f944450fe4333293667f16156332f665cccb4fe228b35164a2c54580abd76f6308cfe09fc03f7f1b8c6241fbd3f791b8a155c2aa76f31b8615449b2936326c1dbb46df8dbd1b7636e46db66507eee153b2a7664c2ab64d78ab215622abd450a8a04d88cc9544f1fba3f727ee2152b32485450a8614dc29f853c3dc214ec6d6663ecc79db7c29c017c3dc0fd41fa71be70a6998e49aa6636cc664d4c2978da8cc5a369a89513fca2523691fa23f40cc5598a331300280036149a8926624ae9144885600028a241db23b638da10a48fcc9f98661e7e48fc89f909350cc248ffb3073f150a40fc3c6ce66050a3861d428d
          else
            if i < 50 then
              if i < 49 then
                0x51c8a389470a8e0777d1c463883bba776eeed1dd9800d7764eeca387c70e85851c363863bab774c0044008a8d451a71c2862528d266c41d899aec9c315b31c263843ba48e0f1c19dd1800f8e0aee8831685568e0cee8008ea8d1186230b0616062d187830b0007bb9f51a0a33d9af335d857f1c099ae335b857acd6a15c8013773203980cb3b98772ea32a15c00130026ee59dcb3b9577287fb24e0c9c0856ecd5a4dfc9be937acd4637e46fa8df0a30a37b9fe53fc6cd3a4de1f0a24130accfeeb34c855e786615749bb937526d64dc42ad3fa326de37746ed66791bb24db46eb8dd51ba545d0ac577071ba1dc149b5
              else
                0x523ccead9d533a785e400ad03420678e410bbe178c2ef6748ce8a38ec2ee85da2c2049eb3a140a8ce7a175b39c93930b99488c2e585c927224e3a90c77e4efc5df83bef16090b919cab39440930b7d0232043408080fd9c73bec6712ce2616f338b85ba80e0c2242db4065271a4e24718938b0b5e16b42d585a680be4e2202c40530b42167a0254046808500fbbd58598807900ea01c40368059009200f66decdb9006bbcd85930b210058034858e801d9b433670028a3a85748ae80020a3a5001200118628001de31ffd18627ff8ffe1ffa3ff10b14fc69ff73fec0200ffa8ae715cc19885728ae48e26a39947028e5
            else
              if i < 51 then
                0x59006246160caf1f0c32c1b8f3c2067dc82bd05620ad8642a52de0fbc1e783a2bd457a815151e0a529055431c41410c81054a0a8863f0c7a18ea9487832a51de0c3c17782d1ca9e0abc148638828ce2e20a03d76a51218d43148e471c9de07bc0e0026f0354a1a09a4132a4fd9efa097862d0c5104b209567a2cf699eba0918e46cf559ea33d1679d0c3104633c8860acf119e1c30086090c099e2803486020dc854706a2526005961802087410c821617f42fb85facf01495a92a006927381ba292952501a89dff868377fccee4a44a07c85f63ad0815a07b939aced103949cc675eceb99d68d0b85e90bcd9d64721
              else
                0x16c0d0754c8801586930d1e1a2c34386850d061a03c5d78b8f16de2d3c5978b11d4a3a8a9888ea0a618024a98553091d39a0cc9d768310cfa3a6bc4f789d1d305ac0b5a04de2d60649c9d6867b0cf219dc33a00188359e22bc447886f1080060b5686730ce219bc3368e931d214b40b4f169c2d345a5c747787c835619a34126822d0423a3340f681cd035a0620d28e8207f40aa3c397870f0dde1b47408e7f1cf9e193c318e7b1cf239cc73616742cea196295b41891cd54ad295952b00031061c73341830ca9060432893ab1cb8611a0be41791cad9f933f186490c8d10ea21d784202f87c309d3002a0b214a7294d
        else
          if i < 56 then
            if i < 54 then
              if i < 53 then
                0x4bc00794dec78336f4325c6189b9d373a6e750963447688cd111a218c4886c2d108007a126526a26fc006831993cb278e4f0a10f86be8431084b44086b6d0fe4efa105687cf1f408b435a536e003c16f29b60028a6d4469c78086ad0d521a949de41fa83ea4eea0ef41daa69da18b42f41ce83994d20015002a00554a7a9a178ecf1d5e3a3c738eed1dd61a6810578e4f1c5e383c6f53410d306e147738ee11db4009c76a8ecf276e4ed3c6e78daf1ade3547625332a6605b98b72532830b07c33c66001a003c40f0010001cf195e3234226842d081a0fc75d8eb92764e8cc75b8eb31d5e3aa8b6493b0d07a3a9bc62
              else
                0x186a32ac6123cbe797af2f23d0c7a08f3f1e795010ca419f2342c63ca14b42931e75e5dbcba7972a7f54fe29fb53f4a7e5e5a49f18f370de64f8479a8f311e55a3429f5077c2e9de5934678f28a7d54fac79493def2c000980130026a7d14a780ac428327ba4f6c9ec93d60051e573cad7958f2ada30b45e68bb0dd64f5345c68b6d169e53478d53c4a7794ed29d693d284ec634213993d084d9a2b436f86dcd14a3c4c36c7934f2614e5c78879231e1da28344f86d7279e1b50a766898a7014e1c7865384a704008035200551e161b4b44b425d0da21b349e686c6d1284b700ae8f06a6fd23643647910ee5de43a9be
            else
              if i < 55 then
                0x1a0fdc1528209001e0fd23deb48a691285824fc4395001af409e80bd001c0600363de47bb8f751ee40873cfb79f51ee23dbc7b68f6b1ed23d9c7b28f631ec21c9c391871f0e361c60df187170e2a1c4c388036cf38de703cdf79bcf3761c38c9e870d0e161c249f779b2f359e6abcd268fa30f15a5c9f642aaf33a3d43ccf799d1e9e1c1b47b42a68549507438168f50e01e650bbd016e275459147a6184631210a849f593e927cc6f88c3c3a3c747a1bf2a0c07da007000e000f177415e1505bcc768ec8539a3ab47368e4312806fc7a25412a82150380017986f309e60bcc00002062410c830f1848324c000bcbf
              else
                0x2802b4006842301fa21ad52834aa6952a93da5434a7003c28915272a4c549a2fb0007000e00220038007000e694c380c701a17c42f6004c00980130026f4e1525ca0194010ea21d3c3a68fa4d26da4d49ff93fc2fae3e747cd54811f323e5bd2b7a540b3a3e547c97a4b1f21e910be50026a8f800980136926d249a48b48942e285c23e3c3a487470e8a1d0c3a07a2c37087b41004194685b90b6c9fd17bf27f23dec39c93f6f0b23e0bd118f7e003417180640b9600380de8423022400782903d107a1ea8d90b30c49692006f4211aa355468003a4fd439a42c48285a44a161691a2f69e863d0b7a14d2321cc2a30
          else
            if i < 58 then
              if i < 57 then
                0x117a11fc007c3b87a9af53060247e48fc51f85ea5bd4a54c2f524177823a0644a53e3f03d477a8d1f7dea2bd44002a08e80070322064200500080011001c0034008801554c02fe85fc8bf8431f28010c7218d696d1f79ea1c7dd7a831f723edc7da8fb31f621dac3b47a7b0ece1d92a5b001e0034006800f0224a969a59c3b112de003da5901120020a95800a801517ea00380070011001c004400a804d001e30c1a58a180001e0034008800d002000540070011002200440088011001c380ca6a83411bfe52a45fa02860032a9545fa001987510ec21d6217d8754f4e63eb4a028fa91f4da5634971890a945a558c3c
              else
                0x1a005060a800f0022004400783536986003c4b78c93002200540800015002a0044008801100220044008800e433c004061805821882324c00a80100022004000a8011002200440088011002200380080010001a00340080c930022004400880110022003a502ca049407200a400c80087890f0d0cda19b87849e2d4de800f001e003c007c3c1697e31221e00c481878005153c85d8172a2e54609886e002a0054006801510cc09761dfb4be17a8d2f5a5e001054f02e1400808d904de003800a8011002a005400abd617ac11ffe3fdc7f854e2a9c15378c0b54dd1fc61df43bd87790eee3f643ba87731fa23f3a197
            else
              if i < 59 then
                0x22004400aa1a587932036405bd7f9014f5f9ebebd7c7af4aa59ebbaa9508fe02a423f8c1e002800f1ebb3d759012aa51eba000d001e004448308d90448003800a00110022003800a3d73001e0041eb93d7155252021eb83d6f13e6003c0eb2a8d0070037c008847f002a055d24a0014002800400088014002a00465044a07900d2015a66a1a26998d32ca54aa8805d0003d543800d001f281a1e3c3c669930f1552d800f001a00cc0198c1a4342aa18649b4c87aceaa142fe2a8400260379541aa8200220044008800d001a003da63aa81433ed319a62b4c40bf8aa0153f80de00e8f5940088010053c0034008000f
              else
                0xd35a40c4817902caaa400e2aa6554a007240ac8147b08f60e408c8107b05203e4073d817b002798006800d048e0994007800d001a00541b0800d170a00440088011

private def guardWord (i : ℕ) : ℕ :=
  (guardWordChunk (i/128) >>> (15*(i%128))) &&& 32767

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 32767) ||| (unpackChildren k (bits >>> 15) <<< 20)

private def growthGroup0Data : ℕ := 0xc1b8fc7c3a449e4743e4d8ed103

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (9*i)) &&& 511

private def growthGroup1Data : ℕ := 0x34188b61d2f8d14d84dd2

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Chunk (i : ℕ) : ℕ :=
  if 25 ≤ i then 0 else
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            0x2747809b83c00a51e004e900026f800977c000a5200255ac00234600116bc008b9a0055d40030c900183d000c1d8325e0f0022d880115b4007d1e0225940020c7800fa40008b640036910021478015a34620ca031067000207a0c2a734641b580061cc00227600104bc00ab9800560c001aa9001164864ab9831e5cd0022d6001573400abda003653001f1980183c4007ca60036721903068c9e5cc008398004510002118001764000aae800418d0030f6801193c0089e600363019aa9980154bc611c640051510022768c93634008ae80034f41960e6800f5bc00c2de0041f2001eb800185c000ac240144ed001f2a00491b4007cda00560d001ed78c835b4008b600041d3002aa7800f83c00a41e0045d3001a9980105c06189e2004571001b468c318c000a2e20050f00028d8800d6c8007b6600e553185f28801073400a9de308d331894a98c4a4cc007ce20049490060a98c4183c0172a630920e001ca70c3f7b8611ce40051ed0028f7000d84461845a0045900020f680107b8007aa6308d530022f900118a8611c660039b0
          else
            if i < 2 then
              0x2a8980144ac00d26237fd8b0034e901174c800d2660041130034e68c9323c6151200055af0032b20ca77c0006a56004e8b0026958dff8ac6fb22600610c001f0880151c400c2a630be13001a8a0010644007b5c30c1cd001b078014838006bdc0051ae0022b9000d6b800735c36b232001c3500146346d41d433c0ea1990d600129440791d400428a01e0750014a2807739800368c0082e680141a800c314004993001ec680146b0006bd80041100020ba0012a400712e800494c0020d60013750009d26003573001ee7800f1a864d4d832694c1926a6801153400ab220051f10022c880181b400abe200518a0026368cb0634007b5800486a1a6c35000d85063e49832562c0030d60c798b461d49a00390e002299800f9d0008cd8003dcc003099807f9bc03fce0324ded0026c680185d00084a800565400303500b78cc008c6030aa6d016909801184400742834a9cf00290980149b40573660051b00028b900114d00091e8005173001ed8800fa340534e4003e92001f39000da380303220181b11894b98d05648682b6430c5f0
            else
              0x1dc8c58ee11c80088e63b7d120022898c3a544006a22005111001e88802c44c61fbe2325cef187ef80c413bc61fbe6005514187ef90cf93bc00aba60055d200267a00143b80081dc003cee001a7700155b800ab1c004dcf001c39000d3bc620ade31058f00270900135480162240054ee02f0f6001083c6122a200555318d077800e53c0079e2003510001b090015a3000c31e31a1cf18d0b98014a3800ab9e00568e001aaa000e1b800a1e8005191001ef9000f7480070e000617318f91600185c80af45800528c0020380c7c5cc006ba60035f3001ca9800e74c00abdc00564e001c89800f1cc007a9c003dea0024aa001253c0073dc0039d4001ce780105cc0080e831f1920290d980106c8008c5600468b0020f60c236cc0084e433e64f1878a88c4a94c00a31c00518f0026aa0d0b938007c64004132002b3781361bc09b0d8004150002098800f4c4008260003c6f001e380c237480068dc38e16d0028a98015490008248003693002a37800d92c007d2200568b0021458013a4400ca5600692f0020958e176ac00835600422b
        else
          if i < 4 then
            0x2298000d438008b1c003593001f2700106b86118e400c1b11a50798030744007ba20035b11846e98d0b3c8006d1630be71001b3880155440082a2004153001b270013a3867c8de3290700029358015740008ba03675cc0032ba00185b861fa1c00386b189439819d3cc0079e4312211001a7980194380072d800398b002ab781781bc00851807c4f31990c8800d5c400c320003dd0001eb90c3174000cae43128f31c03058c9583000cae00065900026b80019650009b2000426b00310701df5c00083160775900020b6000f9b0007cd600426e0032c9800f6400ea9e8003e0e0030c70f233cc00cb1c0720f4001cb70f243cc00cad80734f31c1eb8800d6446523a00041d0194ee800195b80099e600657300307980193cc00c1e4004e5000308a00147d0006c680061eb00291900149c400a4660041b30032f581b762c00c516004e9200268a000f6d06244a230c5310032c580139c8007ca2003d6c18470981ab62c00c4d60050f118f88880185c4007bd60041eb001e89800d82c0082de0040f01b3ab600181ac64f2a6006510
          else
            if i < 5 then
              0x271a0c48744093ca2d656936b2949b593a4dac952600424f001d2680109bc0074da004a89001d2a000d9bc0073e000390f2032f9101774800ac60014dd20510f9000e84800c9e8003474002319001a6c800c3960069eb0500e600144c400c35638158b1904b6019d6b800a122004e8400334201b86b813ac5c09d64e001d42001a74480545c402a4e001d17000e7340098e80045510032e200115b0009b680045ae0022c5801871000d2e400610d00232980119c8007c5a00446d001c86800d54c00cb9a0045cf001ed800155b400736630c550002b0981461c800c8e200647204a83900119ac00aa200519520022a8001154c00821e0055f0001cb98015548641c9a004554190727000e550008be60045b3001cf9822655010daa8003e8e001cb680108cc0088e20039f40022ea00111c0007460003a11001a39000fa306152a630a98d012f2802258c011152608b58d0460c70010a39ab1d260035700021468c481c4009ae834a1531848a98c3054c00732000398d001b48000ea34006c2600450d1860c7000f638006ada00356e
            else
              0x1b3600149b0009cd830f1b1002a868c3f6380089dc00458d187ec780113bc65849a00559418f23980148c0007c9a004d131894d980156346f88e400450f220a89830744c61821a0035921894898c9a3cc006ba400fd8e007ec7800e4d0641b98320dec1bca39800f63c008ca2003512002afa00148d000abe600522f002917000f9b81793a431f18d1934c680182300073a20039f1002939000e54400aa1e003e2e0022e6000e6c80073a4342d8e1a50998c2a5b40074a0003a510026ca000e64c71c0e20040f31961368e381c80070e60039cc1860b980196b000821a003a53001d3900189c80083e600454c00329a00196ac00cada0044740032b780159ac64d3d833220c003097800d5c864d418006193002ac7801862c0e521a00664b00204582bf1cc6119e400653018468980146cc15d35800560f001ef98caf4bc6524a031046f002b4980874440069da31a113195e378c684cc64ba260055b4002a89000f2380071dc3e188e001a990d638c8826bd8026e4e001b27800da3c00c29e358d13002b3a000f9bc6414260039ed
      else
        if i < 9 then
          if i < 7 then
            0x24e68c309b4007be0003a0d001e95039785000b4920049b20024349143524009a2200516a072088917b6a862422236a1ea1b50f8001254c007220003e12001a87917b44c01626600352e001ae78df14c80071e200412e001e9700157440161e60055b1002ad800156cc00ab6400b0f2188278801053c007a9e00398f18632800144cc006b66308df3001cc7000d4bc00739400552e22e889800e3cc0072d2005949002c8900144b8006bd230fd2e187e9780159b80072660051e9002a99835f4cc620c2204a52d193c76800f72400b2224565c9194e980ca774c0084a60058d0001e98000e4c800835e0051af19269980119bc649ae630c2531874b98c9394c6183260061340031168018734649b260061541891388014998006c4c44acf119f317800e540007ae6325df1192636801a5b000c258320d2c001c46001523019b2680060e40668f70018a381993dc00626e001cd7801a4d00072880036320027460c835b0007ada00516c19047980114b000c41a00618d0022da00159b400c0e80045ee002307001183c009d1a003e4c
          else
            if i < 8 then
              0x32758c976c46162e630bd510020c80df15cc61842630c232002a990cf94c80083604a197100e4898e051cc0083e830f1710028f9000d1c40069e2003470001a78014e4442030d8004e14002078814e3c40a72200e5110001e38800f74c0079e045d2700028f800147408ba0d24529c92294f4925c1a4006ca0005a50002c78000e838006ba00059d20728f98c2364c61249c0e51d21894c98cf144c6b132645edd20024a80c494a8006ba20051ca19e128801453861fb660e511222b2a48da84a861829a00525419e2d50cf17280794540f5e9001e10503d7a44008b14004e8a012f180c30538006a5a003d4d0022b800115380082e2005149002d1911f643400a4a2004a32184e8680869440092a2005114001e998c48848653c64004e51001aa80ca48487c33dc30c1ee0022ca00137b4617c64309c6d00250980128280090e2004071001ea80c2a8348fb39a45d1ae1dad298c2f84865246445edae1ac5390d0b6c863cba4005192001af903a67c81d33e60052120022968ca78cc00a0e2003513001b19800f4480072e2309dcd
            else
              0x92c980ca7940652326126473002079000d4c024b4a0385ccb002069001934800c9a0006666001ec984121c86523240034d006ace9801b4cc00b1a8003670001e68001024c0083e0121573221c44801364c00cce44a197300272980199ac007aa40059731846a9047b64c998256003d69002c49117c5a470bae000587400364880145c000b2c800592b041b0880105a4006ca84c49131c033593245cc10790c005564002d0484676ac007c12006dab0036f680166a400b2cc327933002c69845f3ac00b1921175ab001f1480113a4007c2630be110020e8800d6a40083d200564d0021368e386ac987b2630bdb3002d068010524652366005a2d1c70b80ca44cc71c2e230bd330028e9801982c618be63121b31948f9801074800c98831289321c6398ed654c76b0e63129d30026e9917c22400cad24439730020aa0c2f24871c2e60044eb001ac680191b496a0e600590f22bf29801395000a9e4003c72085919842b4406121dc45d0ee001b070c3f5382133a8003a74187f370013538006ca21084f3255b190c3c4441880e000562f
        else
          if i < 10 then
            0x1b3700115b80088de324e6d1991360cf974800c3640061b0001a85a3eb34c9f21a68f9cd20a213a00164cc009cd2004e6a072a95829252c0099a4359269898149c4bfa4c00a8e40038ef6d5749b6aaa4db54526da9e9300283900157a800ab5400562a001d05000e628007354004cd40036e9801b7c800dba2005286002143000fa1800dba8003686002444801232400919400496900371504dd32426e994137549002c650012228009254004cca002c498ed6524678a541384ca0027448ed644c00845201a4f400211511433a88a1c540048e919e0e88012824987a2600f56609a8e98ca75408870d2005990002085801351809b0d213192a098cd480133248a1ce00059f40020c480169c800b4e00042700024d880124d0007b12005972003469139533c0094948ed514002b45001273c00ac1c004a72002a78000e93c0093944e3091002867801555017c268005592187e3700143c864bce2325e51013738809b94409251e05b06e012e38000d7c461b8dc30c470270904801a5bc00a8e8005074002c9a001633c00b1d20041d4
          else
            if i < 11 then
              0x1a3500101a80080de310570001cf1801193000c3c600626d002908800f4300080e41645131e47260f2344c00a8dc0071b400391a001865000ad1053f23223288981ef6d00b7b6853e9130afc9980187d0620b203105d01e47060019944a31c663c8dcc064e99801982000ab50534daf29a6d800157a000ac140066880032f4001c75000aae00056530024f5801163c00c35e320db21906d98c836bc641b60006188003309801985000cce00e954b00333880194b800cb5c004d531a169700155a0a4a3660075f40ab8b9801c50ca46c64006073003a9a0557a4c00c468004d3400307802308387918d83c8d0c0030770ca75cc00c46000424c003931801ca0c008510007653003b37001d9c00072d051f25300391600141cc00a22600492f003097000e4b800925c00392f0030a680116ac29a8da14dd0d0024b680185b429b4a00066900a69388019a440068d600656a0026c581466ac297526004df489974980153cc6582da003e2f001f18000d8bc71c0da38e1cb00323580197b400cbe60065f00022e5801564c00abe437fdeb
            else
              0x30d8801184816d1e80045d18a4d0900117480074660046330030f800188cc008ca00061f100e69a001874400c3220045f1003117800d6bc00c49e00750d003a8600181b800eae600750e003036002a6d02d0b2800a9f40b42ea00189bc008cdc30c1ed00fd3a00115cc63435e34a18e002ab9800f93c657c9e0061f3001e9905f174000c4e017c590050034450d54c64bc5e30bdf10033470019a3c0072620065f40032ea0c3f84c611a6431062f0bc91780149bc0079e6383db0194929800f7c400a2de3091920024b8001954c0092dc3091b200251980195482eb3e60065ea2ad2a915675480a7ae20811710024b9800e7ac0073d40049f3185e890014a4c00849c308d73001cf9001244800922600496a097f1580121d02e149c45ec6a001ae50c2f54ca9eae600754f003aa700181bc00ab2030fe0e001cba000ea0c00ea2851ed91003ae6001884800c3e402160f001a398f23644791ba2004511002b19800e430008218310573001eba01701b00b50dc10c291193436001894c00732800610e0028e6001c1a800c3a0329270
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            0x6f0b9800f44000c29c007574190726010aa4c0070de31f06c0bdea9800e3d061fa6600420e0020ca000e444620b5e0054f4185ef90cf98c86524e515227000df380ca764c653b6630fe5318487986834d000a2643c8dac1860c68c249c86344660055340030a8800d3c8007b24320e0c1990d80c839b000c3460061831948e9000d6386418d812c22f085ef800107c403fae659ea71185ef980118b06f89e40055ac001c7905816b833331c30c20d0100c806636c066439808b5cd001aca16594cc00822800450c001d060d2894c8bdb6631a2531ac6d996454cc0163663c8dd31e46f98cc874c0f9ba600353403e6f9864ea3c32751c0060ea00290500104cc00949c004a4f003a750c2f9c8617ca6450d73001cb900144bc791cdc3c8e6f1996f98ca77cc00c0d2331df3001ac800108bc007bdc308e53002e3800114c8009c2230dd711a16b915d783811121c575e4e003918001c8c8111418088a4c001e9a000f3d0008418098a2c04c53600149b800c4e20045f0002888375fa3804abda05c1af8a4f470c9a6bc641bda025134
          else
            if i < 14 then
              0x1c0ab9162b49c00ba4e0468730e30398c9a5b038b22600662b0e288980188b000c3dc0065ee185e888c2f5c400cb9630f0f100291600198cc007b960041cb05068a070745000cb980065130030b6000f5b8a98b6433815100329917914c800c2641bf46705f49386fb19c0e7a4e1be46705889380176cc00bace332c672c1cb9160e648b072223b91732ecaa897674c400cb22005df0002a9385fb6ccb1944e30c571002e9980191a41159d20064670032d4867544c611a24005e710dc093801499c00b4e21b74e900293497523a4006ad8005ce9003038000d62c8871d2578d2722f874843b49c368a4e0059270032c480193a400c1d2006189002cb481cf45016222800358f00283780159b000cc9e00624b001ec58f23938006ae83c8e4f0306ca000e1c400ac223091b31848c702aba4c042b1e34a1b318d0d98c416cc1558e000558b1dc8f580155b07723d807c513003307829483c0b7a283269130032c782cd4506ffa260735131948f80c9743c620a1e33e50f0028870010438007a1c004d32002a870c244c463421e003531
            else
              0x2d378015a4000ad246305730026960017624ba531200668c0f0cb602c219c1610d206806907967481a019c3c70e01e3527002cb387865ccb06ad210ec69003ab3801959c3c33165d29270f043801a01c0c568e000646c31583818ab1c00f78e0629870303a7815335ccc0cb260061131dc87607778bc00b51ee17e53059a9800194480c4ae60075301dc8758c9564800ea2433216c3132f880161cc00caa038157322931983de53c0084e26064eb3032760ccb4c8665b26308cf30032a7801954400eb203b9270192f27875b45000cc181d651400310598716cc02fc265d29902e94b807537cc3a92a03b922b0ea0f9874f5407724581d35132c64e897655c46703221d02510e7d288c487cca98a240050e92c1c89001d4446ff9d6443a6b0e81198e0662c39f46631f16c1990c900188ac00cc58006563003ab80e0f5c8707b161cd591001f05801443c7724d63b920b002871800d38c02b9dc5df2711e11390e0362c2b2ca20065cf4ad8ba00158d000746858ad67002ee880146c87721e43818f21c02b9000ea2c0078ce320992
        else
          if i < 16 then
            0x1eb414897a0a44be60070f23377190e0542c707b9615d5681028b400199a000ca1e00650b0af8b40e0f42c6ffa165355682916e4001c5a001832600716f00383588075a000cb9000706819f2f90c6874c00aa165355d31bfee899918b802e9dc66466e002f08801784c02ec5801766c0028e6826283013149800625071d54745eba3804a2e807551405b48a00735d000c3a41fb1d00fd8c8003f38c00b8da005c6c002ea980171ba2eaaa6005a8e001cb78012750611ae400566a1b50d800124c000b2a60059f3002ca907db7cc00b3d4053d3104089880124cc0073d230bcf200247900123cc25fc52003a4a0fa0a98c2f744a9ea660074f400308900113c40071d831053300308880171a8620a601644f3002eda11943cca7d1e615f97300308791438cc00ab4e58c9af2c64d800113c000aa60005e4f001af800127d000b426005a140118a480165b800b228003ceb001e76000f4503830e66065713032c880195c4b0722600586f1dc8b88ee464400bade005d8f2c1cb8960e64400cc60006611003108801753c00baa2005d50
          else
            if i < 17 then
              0x38b9000f5c400e2e267b1f100390914891cc00e2d400446b0020d881024480812e40409134d083739445380098d422346a0039199ae553806e29c0072510038a78012a20008a9e00486d0022950c7994cd6529c00486e0024d71ab84cc00e3e853566810f907801c44042dc1e14553300387a08774cc00a2d030f2510028ea00149d000a51021c533001ab40df18c800e3e4003e8b0024d9800d1a000a4960066480038a400194447030d600528b001e96086344c64ac980060eb0026c8948b6200080dc01011300390780141c000e2e000653310b039000e4a8d304646975b300328a19c74cca6ab660065880024f500129c40080d000498b001c8a000f62000e21c003988001c3400144c04230e46849681072b9884344c02022421058800313446019bc41f4600052700030a59a0d8442bb2d000716c0080b9001443000e2180061483413089a0343c00a4a00071d30038e4001c9c44173265224680f04b4082542c00e216006568001e85882764c7028d6004e88003836001ca4ca6ac2252246c002a36081482040a41600716e
            else
              0x1ac4000f92009b4dc154e4e001cc90ee444077222200718e29aac4000e9204173a6342d131890398c2364800a2dc007111001ef414d33c4a699e4534d930b1678858b3c82c5b26003db20038ca14d353c2c5a9e53554f05d68580306480073a031f19118f8c9801c4a0a6ac9051ed8f28f737802c94c007a1e004d8f003ac7801d4bc009b1c0051901948c815384c4ddba620071b302de878c821b069b25454e1711890c9800f5506641e631f0f3003a87862b5a047132633c46a0024361a128cc00e3e2004a54185ec899a25486b1ca630bd930038d780143cc00a4a63104f0002ab9000f65000a2a80062921904898c955c800ab5c31e5121be2b90c317c4315a0630b1902fa8c894895ce315cdc20edf2112e35080e7cc00e3e600710f002a3508bf1a800e214004914001ea8a6af42800e3e00071130021088d631a8067422033a300b3b18059d844a6aa1e53556f3424b788af84400931022b6110033050c3c84400e42868486a3424879a125a8d092142295720020d408a37c0415a9ee5346a0b3a3780154440082221b2570
      else
        if i < 21 then
          if i < 19 then
            0x1d340c305b4613ba63589b200232a0012748008c9c764d311328da00e61ac008c1a38e1310ad48582c45a00084a0263514002634001c40c00e42607cd0c02e086000d430657c1e51f26f04dec989837c4006cd60071920038c5897f7c4006cd09d896800323a0ee494c00ac1615a52a0026e500183a1d0a4980075f3192aa9801c5d0011b100bdc6c29aac780157ac00839e0051cf193477801543064d218007290290ab894d3620e942260049722a63198d9d43042ea9852150f0038a60c4a7cc2d9a260071900020360e06644e7abe0e7cd90003877880e94400a8e6255573001a74095344c0069d600706e19350780151c063431e0071510038c7801c54800e51800728e0a810a001342c00751025117403b28a001c64c045ade022d0f002836000d1b000c8d00065281e48d580194300078d851e9731e488989325cc00c464006213189089837554ce504e200620c0026e5801c1c8009b6600652f1c068580137ac700a160039e80ac0b7801c1cc00e22400714b38e2d982e79442e4ca2004dd20026f9000d5bc6121e430f071
          else
            if i < 20 then
              0x38c400116a071c41a0041340027158102444a492260045ca0023140012650008c1027b9131860899a1244ca3d226007211011949947c73400eb2630c26e0a98e6854c5a02a635c0046830134b809475a02dc2dc08926d0449373a8ba4ca3e35c004514003886947c5a06162e051f1502916b4000f1d01cd0d006a86800223400115a000e39a00446e0022c989ef5b4008d1052496d1948b8000e820008c1600451213beb400129ac4f30d40071b10032d889e31a800e3a20065d10024e9c6805a000951600392811108599a25a0a6aa5053552b002437800d53c0074de04094f0023178c936cc00aa9a30fd4f0022f50f866b80812660039701398e680198344e539a00662d1a16b727ba6b93cdb9a0071e8001ee68e017ac0089e80045311848d700107a000e2da5249680020e414d5438613ae69ea1cd01f8b9801c9c80084d000725300392a000f720009a20088970044488001da2c00938600416d135937801450c008b460065a318543682634c800a45a00358300328680304487c329c0035e8002105001274000e1e631a193
            else
              0x1538c98dff1bc64bb5e004dea002aa8001d82ca45b26123d330448f68a934d0008c280211ed00203680117b400aa54004d3376a549801c68d43dd1c00756e0038f1801482000e0de5249c8003a9985fe5b8009c5024c28e2dc6f7147b6b8a44ad026f9d314f93714631a806fcdc29e5cb001d4980111a88bdaa2312a330025370cf054400e35c0071ee001a94001c53800aa9c1c11af032c9a00113c800ca9a309cf2186f388a678cca3d2dc003a4e090f15947a1cc35fc561afd6d14c1198e3843415d450121e281854b8001474852d0e652496e1926b79f0b1cc00e0da0046430023018c304cc6181e631e532001c85800e1b4613a9a004a140260798c9e4346942dc30c16e029e360d2853861fadc004daf0020c180136c000ab0600e4f33dc879801460c6118e60056722dc719801d3c400744628e5332a62c9000f43451b36628c9cf1906998c3f44c00e268524988001b14001c534d094d0004968002534000e53400cb60004a4b0032a446aa5c400e3611aa1700020c4001c83400e35600662800392400126d000cb6800450b
        else
          if i < 23 then
            if i < 22 then
              0x2a7400153ac00c8de0065c30022f1801c70c611b64308df2193cf999ec4c40072242079f3002a98801d7c400eb900066630032aa001d3ac00e9d000711429aaf4147a6a0a3e49e2119ed108cd78a203cc007a90003d4b0bfc99801353c00e0e20070eb003935801ca44008bd00046342dc6e6801da3c008c460075ed0022750c276c0613be02bbd330bfcc9a0199b8009354309d4f184f3900124280099e230f1f114887880993c5de1d20ef0a90010ae78999a402d0296005632145b4880124c856e524004a9300230500119a0d09254309d6a15b0898c9353cd0922436a1110020c50cf1628009250522d1229aa898694a3c34a51a7f8511017d38801c9a00080e667b21107168685e774c0074643105920b463580135b800e49c2b047219f2d7800d7b4455d1e22ae8d064b4705fe9b87c33a60071cf19272780849340424da02124f0109378c939bc649c9a004d73156108888582c55746022162b3546b994924480202641069131550898ca454000e350003ded0038a846d1a2cd09354358d100024a69a126bc00e266149d93
            else
              0x17c38088da405cd51a00561410e6b400155c400cc5c67b1680023258c3f84805f2e2310613001c3a0010534009a062e35712925040b8b5c4a493d02a19711860f98c937c86242e200726e003936a0e864ca6aba016e86f0bfc7980be4cc2dd1e6036270005b3785fe94406c22603ed34533a9a00933d14ce9e80df534001aa6800d5380172e400b9731e4905801d72c00eb560b0874003af58ca744012121c09094e01508680a85340442200221500116a7826fa4c00e49a003d281848998c3f93800749600724b03a2f6801d5340092a409bded00234783bc3d000949b1d2a8b002528001192800ac9429f1ed00212514635484cc2a40e59521698a900128485a52a40049f2168cf688b86bc0091d0309c6a0038740b435a000cb511cee918e7548826ba4639c5231cde9101c1488c276a88bdc2430f19100250720ba7b41fa29e309dea16690980be8c80174a631055002d5070cf93c86341e6826cf305a23a0b273d05941e82c9d3416509a29427d14a13688248f3303aa7a0901cca4921a00462e2dc6a68a331d04252e207d911
          else
            if i < 24 then
              0x28858011a4c4e04d63066320022f585ba6c80074e20065af0023388e065cc6094a200454b5442882a2143e3fd2211fd90f8fd486801c9be3fa21d1fa5348fd48a00141a06031e600722d16c679a1906bc007ba8312233193d198c9e94c363bda0038eb022519011294400a8d0a92c6b1574a5aa4b4ad0c5b26003a0b002b24000e4ac00cd26324d11193c398c93448cd14641471140a389a001c1d02e6326f4bd93005c9980be3cc0082a400395211aec98c24438649a1a7725d042d8d7800e8bd0b3b26173dd00a010702a05bc009cde2f66531860a78c2a740008aa4358daf1ac6998c246c01928e08569d0029c37a0df6bccf62e200364d54427a2a214d15109e6a885330038380618a2c043d1600662f29aab90b8264c0abd100a4e8f002338024ea2000e3a40ba26f78c31905ff8386ffa1e0042081927288c938c86124a23092320449068a957b804239a05a9ae4294e821486bd500a1ea801100026a880151b400829c32bdaf013ad7b71ca210a135c024cf30126998a903cc0a7a6617fa320022b78b626c909aa262e7593
            else
              0x3107490189a03005bd510ade003a91

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Chunk (i/128) >>> (25*(i%128))) &&& 33554431

private def growthGroup3Chunk (i : ℕ) : ℕ :=
  if 44 ≤ i then 0 else
    if i < 22 then
      if i < 11 then
        if i < 5 then
          if i < 2 then
            if i < 1 then
              0x9311924d193ec193cc001ed5594d192ec1934c002ac0090c5592f0028f1874c001ac1926c002ad1922f1921055910191cc558ec0080f1916f19152008921910d190ed558b0190b019091436720022c001ec0022718fed5588d18fad4364d0028c18f4d5584d001ad0080d18ecc18eac5581018e6c1854c007f018e0718ded18dcf18daf18d9000770557f01862d18747001ef18cc718caf18c8f18c70007b018c2f0076f18be718bcc18bad18b8d18b6e557ce0072a18a6d18aed5572e557b218a8a557725574d18a2a18a10189f1435d2189aa18991003f2006d2002730026a001f1188c7188ad1888d1886e5570e0060a0020f005ca002ae187aa556ef002711874d0028d18710435900028e556ca1848e1867143551185d200290001cd001b1879925566a002701854d0020d1850a004520022a184b1434d10020e001f2
            else
              0x193ca1a4071a3ea1a3ad1a3aa192ef1a36a1a34f186301a3071a2ed69ead55ed21a2870152d7b38719f4a1a20f1a1ef1a1d043b11002471a16d001ae55eb21a10d1a0ee00dce1960c00c1200c6f00c701a02d00c0d9045100f1319fb17b2f119e6f19f4c19f2d001af19def19ecf439704395200e3219e5019d91001ea0028a19dd04391000df100dd155c9155c711990c1858755c2d00d8d55bed00d2d55bd1192c71862c0030719a4a19b1019b3019b70438711882d55b919043055b6c00c2d00c1300bf118d0d19a3055b5055b11199cc192ed199871856c001a7001e7199070020c0020755aec198914377155acd1858f198114375118f2c7b1f11978c55a8d1974f00af255a7055a4f55a2f196b000a9255a10559f2436b2437d20026d0026f0092d436d21956c1926d009331846d194ef001f0194ad1948f001b0185ed
          else
            if i < 3 then
              0x1c2a01d0a1b3ec43f4d1b3920026c87c127b6f087bf343eed43eec01c13904d143eb218f8c192aa1b2305627001bae1b1d019a901b18c1b16d1b14e5622f1b1091b0ee1b0cf1b0b001b901b0691b04e1b0307b6d0561ef1afc91afaf7b6af43e8c561d01af291af0f7b68f43e6d561b07b66d43e2c43e2d561927b5cd1adf100f717b5ac1ad9100e911acf11ad2c5616d6a08d43db1192a9002a9001a9002aa001aa1ac071abe91abce1abae1ab8f5610f1ab4d1ab326a0721aaec1aad26a052560ec560cc560ad5608d55f4e1a9f055fd155f911a98c1a96d55fb21a8ec1a91269f721a8cd55f711a8701a84c55f311a82d1882f1a7e71a7ce1a7ae1a78f55f0f1a7471a72e1a70e1a6f055ef10030a7b3cc011900171201191016b21860d87b1343c2f43c0e0164e016730162f7b3ed001ee01610015f2186ed187ed1948d
            else
              if i < 4 then
                0x5662b022f21c3cb002041862f1c371189ad7b7f16a3731c30b022ab003241c2ab0228b1c26b0226b18f2b5654b19dad0020b193eb1c18b1c16b0220f18f8b1c10b1c0f1021f10028b001eb0072b0026b564eb001ab564ab002ab1bfa41bf8b1bf70185f11bd0b1bc8b564640216f02153021301be0f1be5056491002726a30f1bdd01bdb200e72184711bd441bd30021101bcf01bcd156432003041bc707b7901b80b1bc041bbec1bbcd1bbad1bb8e440ee1bb441bb2c1bb0d1baee1bacf0070f1ba841ba6d1ba4e1ba3000e901b86f1b9111b9af564106a2b01b94d563ee19451563b21b8cd1882e1848d0206d7b76f185f0563921b7ec1b7cd1b7ad1b78e1b76f563700202e005301b6ea1b6cb1b6ac1b68c5634e1b65201fd21b60d563321b5d01b5b001f516a2921b3cf00cca01f0a0020a01cd20193301e9019f2e6a1ef
              else
                0x2ccf1d40d1d3f01d3d144452189b01d3110072e02daf0072f56ab21d2d1443d11cda91d26c443ac7ba0d1d2116a63102cb002c90029d002c131d14c6a5cc1948e187ee1d06d0292f1d08d028921d04f0286f1cf8c5692d7b90d19f2f1a16e568cd568b21cf2b1cf0d0274f1cecb1878f1984b1ce6b1cdcf1ce2c0272c1cdec0270c026ef1cd8a1cd6b1cd4d906cd5688e0264c1cccc0260f1cc8c1cc6f00dcf19f2c1948c194ec186ee1b7061cb861cb6b1cb4c1cb2d5686e1caed5684f1caae1ca8f7b8af1904b1906b1ca0b1c9ec1c9cc1c9ad1c991568311c94b1c92c1c90d1c8ed1c8cf5682f1c88b1c86b1c84c1c82d1c80e5620f001a4567c41c791025111c74f1c731567b20022b192eb1c6ab567711c1eb00284184701c0cb5672b002a4565eb1c4cd1c56b1c54d1c53202392566cb5668b1c4b1566711c4726a3d2
        else
          if i < 8 then
            if i < 6 then
              0x398b1e40b0396e1e3b10392e447b27beaf02fb103851037520341256f2c1e2b156f111de8c56eeb56ecc1e21200d721dfec025b21e192035521e14b0364c1e11203632035cb035b26a81156deb1e04b1e02b1a50c56e6b1dfd0035501df8b0352b56e2b1878b56e11192ab034911deb2034721de6f1de52034521a34c034511ddab4469018d0b1dd6e56d8f1dd2d1dd0f1dcf187f511dc6f907500030b7bdf0033910337203351033321dbad1db8f56d501db4d1db2f033101daed032ef001e9446101da6e1878e1bf6e03291006b1445f1005b3027b11d97002f711d93056c916a6d156c6b56c4f1d88f1d871005711d82b7bbec1984f1d7cf194901d78e1d7711d75202f3256c1156bef1d6cf02eef1cecf1bf6f02ed1444f156b901d5ec1bf8f1a36c1d4ac1d4f11d5501d53144491005ac6a69102e2c1d4907bb101d44e
            else
              if i < 7 then
                0x1f3cb6adab047f06ad8b6ad6c0479103f2e1f34d0080e44c1244bec0473044bcc047311f26c44b0c44b101f14b908cc046ed6ac73033ed0454e0452e57591574ec881ac1f0ad0026e44a8e880ac1f0526ab921f00b1efec1efcd1efad574cf1ef6b1ef4e1ec4e1ee0e1edee1eece042ce1edcd574ae0060d0428d5744e042320060e573ce1eced1cbed1ed4d44a4e1a50d185ef1ecce4390e1ec8b1ec6d1ec4d449f07c0b0195ee1ebd11ebb288072573b21eaf01eaef1eb0b5738c1ead2040121ea8f018cf1ea50018d01e9f1027717c0311e8494496e4498e03f6e1e90b1e90c03f501e8c91e8ae449b20080b0080c5736b1e80e5733003eb01e7b100af11e76c1e751880511e64b1e6911e6d11e6b2880121e67203eb21e63187ff17bf2f03e0c1e5b1448d21e40c03db103d8e03a92447f203a121dc8b1e46b001cb001cc
              else
                0x2042c7c50c051ed0408d203ac2038d8860d0514d051ad047720518d051720512d8858f0120b6b16b44feb6b18b050ec6b16c4516c6b14c0509100264001c444fcb200eb44fef57b6f0426e185ee2004b57b4c44fac7c36f44f7244f5244f2f57a2f57aef7c32f9098f04dac44ed16af9104d0b44eb157a6e1890d57a111ed2d1fdcb579ec6af2c579d21890e1fd2c1fd0d579ae1fcd004bf01fc8b1fc6c7c2ac0129004bd004baf03dcf5796b44e3204a3244e121a4ac579117c26b04b31578d21fa9204af2578b204a9104ad104a925784b44d9104a315783144d511de2b1f90b1f8ec1f8d07c1f01f88b1f870041901f831577b11f7f1577d11f7b17c231577b0577907c210187eb185eb883911a34b1862b1f66b1f6517c1f10494e0490d576cb1f5ab6ae6c1f56b6ad8c1f52b44ccc02a9118f2d1f4b044b111f46b6adcc
          else
            if i < 9 then
              0x2142b2140d5829105a4b213b26b5521934b2134f5820f581f2212eb212d2058722128f1e0d05818f581b22120f5816f057b21950f211842116b2114c05790210eb58151210d05813120b692106a2104f5810f20c5020fea20fcc580f1580af90a6c5809220f3020ed020ef020ed10129120e8f20e7205732580705802f20df058011453ef453cf6b44f6b42f7c6f10253357faf056b14534f4532f6b3ef57f51187906b3d10560f055ef0068f055d31846f20b4c20b2f57f2f20af0887d01c16e20a8e055917c611192ee055311da4d209cd0550e054cc57ecc4526c054732090e020ef1b8ec1cc8d186ec57de957d890378a6b2f16b2d16b231207aa90a2a2076a90a0a6b21188711886f1206ca57d312068a57d116b1f18869388673205e9205cb205ac2058c57cee1bf6d205292050b204ec204cc57ccd0522f052062044b
            else
              if i < 10 then
                0x1858e435ed1a34e1862e223aa2238c1d7ee2234c2232e22310067d0589d1589b16bbae1c3cf067935888c2220c0654f0652c00329588720590d22150458f1061b2023b25874e586ed017b3060b221f31060712200e007ee21fcf0604f0142d4576d21f4e0602e7c95121ee421ed07c93005fad03acc586cc1906c586ac187ec21dcd5863121d9105f51585ef21d2f5861121cef21ccf05e1121c8f05e0f001e421c3205e1218f8421bcb21b4d585cd21b6b585b121b304569005dec05dcc456714565121a6c21a5005db021a1000fd0219cb5858f585722196b05d4d5852b58512218eb03acd90b0b7c80d1a16c5848b05cae00eae455d205c0d58452455ad217641874b2172d217105843018f24216ad583f05836d05bcd5838c2156c58351215ce05b0e5832d1c0242154e582b105aeb214e4214cb214b0455512146b05ab1
              else
                0x58eca7cfea233f07d09018d0e7d0697d04a58e107d02a4611058eaf58e8e58e71460d106e332325006f5106e312310e230aa231ae2318f06f3058dee06ed358dcf230ef58db07cf8a2308f06e5222ef02302906e0e187e906de906d6a45fb200269001ca185e91878919e0922ed145f71186e9001c922cce22e2e22e0f58d7022dce58d5006c6f45f0e22d4e58d2f22cee58d0e0398f58cef06c12228ae7cde922c2d88ced02cad001a622bad06bd245ed206b8606b46002090414f025af002267cd2d22a6d7cd8d1858922a1002530229cd45e1106b1018629228f0002c60028902531228d2025322289058c11002491aca91bbea58bce227ca227ad2278e58bf22274e06a2f1a48a58b8f58b72226a688caf226662264e90d4e22606225ef90d2f45d0f45cef0684f002067ccce22509224ea90d0f589ea2248990cea2244e
      else
        if i < 16 then
          if i < 13 then
            if i < 12 then
              0x597ca880aa881aa22f691e9ad568b10798918609007290792a1860a242d2078b220c4a2426a24252004724678a07890078714674a90f8a90f6a2410a1be301be31240ed00dcd240b1466b10212a596b123e6a23fea07731074111876a076ad2008d23f4923f3288df26c24a01269002290762a05f4a0126a0755023e0a23df2074b219e29034aa4659023d0a1b88a194ea02cb11cfaa02c8d23c8d464ce073ca23c2923c0a23bed5948e23baa23b8a23b6d5946e23b3105d712392a90e8f5940d59332593d1593b0593926c193239f2040726c17323992003d25933159312592cf592ae0072d592910732906e2959249071ee2374a237ea7d10a237910092e237720719223731439d1236ea236ce236af591f023671591922362e234b10712e235cf235b100f91590d27d08a58f305903120b8e194ee58ef10705118910230ca
            else
              0x1c66c8b3056a6211ce253ae1beaf04deb083862532b6c88b252ef08370083122528e252707d5b0252307d5901bfe41bfeb082ab082862516b46cab2512f25112082721c02b003647d54646c8b042eb46c6b0822b7d50b081900817024f910815124f51081310811046b73080f3029d1080710804c0803002e7024e100801124dd10263124d9107ff124d4a6c74a1beac24cea6c72a24caa7d48c07fa907f8922e8924c0c24bf08911024bac59b7007ee924b5146a7124b0c6c71024aae24aaf59b3024a6c24a50890f024a09249a9249c9249aa07e8a07e1246a4e07d8a46a121ac4a59a0e599ce1a16924869248526c61205f4e1848a186ea5999201d5200c4a2474e5992f2470e7d38f19e0a598b25988a055300448a23da9468ca7d30a036a90089318969242e924549597f22451207a32244720431200712064b306212
          else
            if i < 14 then
              0x5a5f05a5cb5a5b1263cb5a59208c132636908b505a48918f29262eb470ad008095a4694708b1dac6001e65a3f05a3f100326079cb08a522616b2615208a3208a0b089f2260cb260b2089d208992089525a38b6ca8b6ca6b25fcb5a32b25f920891225f4b6ca4b5a2eb5a2ab25ecb25ead088f05a27125e50088d15a22b0746b088b05a1d25a1b022be45a1925a16b7d73025cb15a1292294446f111ac865a0e91c0a925c12086d21f6a9086f218d4908752185e40872d087115a00d086f159fee59fcb0865359fab0862f25a0b46e8b0860f259ab2598f59f922594959f6b0516e46e6646e5059f50085ee258667d6c959f2b085b22574b257c4257a646e2b257647d6ab257317d691256e446e0604109014b17d6640484959eae59e8e6c91359e0e59e690028659d910736f1846e25490254e4254c6254a959d2f59d1025444
            else
              if i < 15 then
                0x8f4609851273f109831471cf894cf894af8948f8946f8942f8940f893ef893cf6d14f6d12f6d10f8938f8936f0556a471af271ae096d0002a65aa8a096ae096510248f5aa72010cf1de0f6ce892704947649083cb01acb5aa2b094310942f023e904de426f30088704755026ecb0932b0930b26e715a97126e306cdb05a95226dd026db206c5226d695a9305a90b08c326cd504747047450091cf5a8a91948b26c2b26c1206d525a8894740926b8b26b726cd3226b3006ad10912f09109473c40917300f3347392091497da10269ef269d1473715a8112696f090d1269312691200932472cf08b04090644728b5a7f247252266cf5a7b008f92267a908f521ac845a749250e926650266d15a7304719208f30471cb471ab5a7115a6e9002c4265d05a6d1471722656b5a66b08dd22650b6cc8b7d9515a61208d9208d7326410
              else
                0x284282840b283ed283cd5b12e1bf6c283682834d2832e5b10e1cfcc282c8282ac2828e5b0ee282482822e2820f5b0cf03b0a281a82818e2816f5b0af04bab28108280f05b09005f8a28088280705b070009ab5b04c192cc27fd289932194af899108988f898f3898d3898b35b01127eaf0a31027e6f0a2f027e2327e0b27dec27dcd5afed1cfce1cfcd009ad27d2d195ed1cfad1f0cd0a29247d7247d530a1b30a1935af926d5f2897f30972a0a0ca0706a0344a6d5736d5536d5136d4f327ab26d4b25aeea27a526d4925aeaa279f26d4725ae6a279926d4525ae2a2792b279126d432278cb278b26d41202a3309cd309433091c95ad6909c0909c53228661b50a2774a09bea2770900d29276ca00d2a2768a6d24a2765009b302761009ad01858a09a4a5ac29026cb09a090999322b295ab90007305ab302741027470912f0
        else
          if i < 19 then
            if i < 17 then
              0x294317e071293ed293ce5b7d22938e5b7af5b74f2933248172292e319348292af5b7120abd329243002282920f291f189a110ab710ab520ab3300208001e3001e80aaf30aa10007ac00308199085b5d10a8d128fe328fe828fd202cd228f4300383001c3001c828ea828e8828e0828de81a82a28e6e28e4e28e300a850186ac28dcf28daf28d900a8305b5510a81128d120a7f25b5305b4f05b4d15b4b10032a28c2f28c109157028bd09155028b0f28b6d28acf28b2f5b40f5b3d05b39028aaf28a900a65028a4e28a315b371289f15b3515b32b5b30b5b2eb1926b5b2cd5b2ad5b28d0a5d38997302a8b7df112870e5b1ce0a4b2287f00a490287b005a115b1ee2874e0a4715b1b25b190286cb286ad20a4e1ed8b2863028610286110a39127d0b1960b285832856a2854b2852c2850c5b16d284c3284ab2848d2846d5b14e
            else
              if i < 18 then
                0x6dfb27e5ad5bf12002631858c5beb22a36d916ed7e50d05ad1086110b4912a2b00b4102a2700b3b02a22a0b34c0b32d0b2ed5bdf22a190487112a14a5bdca2a10a7e3ca0b268076c8029730a0e802108094730b1510afc829fca486320b12a05c120b0ca00fd31a16a1e46c29e9129eaa9164a89b71081ea044ef29e0a29d6b29dca29dab0796f1def15bc3129ccb1948a29cf289b525bbd05bbb15bb7029c481936b29a8a29bed29bd20af9229b8a5bb3203ead4848d1c02829aed29ad20aeb2003285ba71002a81de2a1bfe81a34d18f281bf6a185e8298ab5b9f1483325b9d0298f00ad52483312988f5b9b02985148291287b1297f1074b12978d7e0f24820e2974d2972e026ce296502960b296b12969205a1203a2d29631481d1295f16db312958f2950b2956f295505b8f100268294ef5b8cf449722948d2946e0088e
              else
                0x6e70a8a0d28a1f28a1d28a1936e6cb8a1729192b0bdea48e6a918eb48e4a8a1128a0f2047cb03acb03dcb7ebeb0124b0a54b0bc0b7ebab0bdcf1be2f03dce48d8b1be2e0bd520bd320a5d201c126e2eb6e2cb6e2ab2aff206ed219f2b5c2922af726e2722aef02af0f095101a0b22aeaf0bc4f0bc0f2ac887ea2a0a4722adee0bb900bb2b2ad8e0bb105c2110bab1029f20ba91040920ba720ba527e94b48bf10b9d22ac1148c912abcb2abb148c712ab7148c512ab2b2ab1148c312aaca186eb1f6aa1a16b048b20b9520b9312a9eb048b12a9b148bd22a96a2a94b5c08b6e16b047ca5c04e2a88a917ca2a86e0210e7e80b7e82b9178b0b8115c0300b7d32a76f0056f1a36e0020300283002439170d0b7915c011003030b6ec001a30b6cc5bfd12a5ac0b6b1006037e6ad5bf3102df10b5916dfd22a4522a4920575289d92
          else
            if i < 20 then
              0x2c42e5cc6e1ac830740e2c3ae0c8102c36e2c34e0c7d0199032c2e92c2cf2c2af496904964f2c2471ac472c2072c1ee5cc50002e3002c32c1692c1492c1305cc312c0e72c0d05cc115cbd2195695cb920702d2c00d0162e2bfcd074ce7efe96efef030cd0c76d6ef916ef715cb115cb2f0c7516ef3129a075cad21d1092bded5cab12bda92bd8d070ae2bd505ca722bd115ca522bcb11b8476ee71185e7002675c9895c9b05c9d16ee306ed70187495c9712bb4e2bb2f0c6d01a82e0444e0c5ee0c5ce8a5b30c56e0a9ce0c54e0c52e6ebee8a4ee0c3b201ab20a2d303df30c2b30b3f30c2528a4d25c7310c18c5c6f1491710c18e5c6cd5c6ac5c68f03f6d0beac03f6f1f0cc0beae086102b6d05c6718a2f15c6510bf8f02c4e049ac0bf6d0bf4c0bf2d0bf0d0440c0bead03f6c1860c0beaf2b4915c44c5c42e6e77148e90
            else
              if i < 21 then
                0x1b84e5d24c5d20d026722d3a32d3872d3692d34e2d32e5d1f02ce272d2c72d2a92d28e2d26f2d2500ce507f3072d1f191c912d1a32d18f5d1d12d1472d1292d1102d0f10ce312ce872d0832d0726f2d25d1b22d00c2cfac2cfcc2cfad0ce0d2cf7149af10c5910c1f32cd300cdb2192ac5d1512ce692ce4f4996f7f28e2cdf191c112cd4f2cd832cd705d1312cd31499f22ccea2cccf7f26f2cc115d0ee5d0ce5d0505d0305cf912cbca2cbae2cb8f91bef5cf6d0cc0c026732caea2cad091bd05cf4c91b712ca4a2ca3091b505cf0d00c2c7f1a30cbb1003d15cef15ced12c90c4976e2c8c35ce920c9332c8635ce520c9cf0c9ce2c7ec4976f2c7b00bc312c7700c9112c72a1b8cc2c6e3224092c6ae5ccf05cd1021887002a75ccc75cca72c5c70c88c2c58706d0c001c72c3032c50e2c4ee2c4cf0c8322c3ce2c46e08aee
              else
                0x5dc112e3712e3eb5dbac0d6ec2e391055718ab1100aee02c524a3125db521cc8e7fa092e2714a2d22e1ac013cf0d5d20d5722e1ab0d52f2e1714a2724a25006ff1006914a2310a8130aad12e0705d8b16f7f12e00b7f86c5d8712dfaf0d40f06c314a1315d8102de4c2de712ded02deb14a0d10a80c6f7b12de307f7b02dded2ddd02ddb14a0922dd715d7922dd314a0712dcec07a0c2dcad0d36d01d2c002230d2ac005ec5d68f49f120d2536f5535d6915d66d194ed5d62d5d5f25d5d22d6ee6f4f00192e0cb900cf90019305d55219c2c5d53218d4d7f4ef1848c2d92f2d9120c2f249d916f4910d0d12d8702d852019320bc702d7af19b4c49d8f49d712a3cc49d0e2d72c49cad0cf2c2d6d28a8b22d68a2d66e2d6518a8912d60a2d5ef5d3922d5aa5d37049c4a5d3312d52f5d2ef5d2d25d26f1ed0a185ea5d28d0072c
    else
      if i < 33 then
        if i < 27 then
          if i < 24 then
            if i < 23 then
              0x67f21c0232f3d26a52c092322f36c5e4eb5e4d22f30b1848b2f2eb2f2d0057304a9ac5e4870e04c0312c0dcd22f1e75e3cb2f1ab2f18c5e3902f1475e34c2f1075e32b2f0cb5e30c0df112f0675e2cc1c1e72f0075e28b5e2472efb02ef91036312ef470deb12ef070de9100e300de672ee875e1cc2ee475e1912ee0b2edec5e1724a90b5e1270de2b2ed475e0ec18f870312b0dcd100287003272eb4b5e02c7fccf5e08f5e06f4a8920dd924a8722eb705e0105dff04a8522eaef0dd4f6ffe7045690dcc94a7c9003092e9f16fd902e9d20db32185ec8ad9003709002c70174c5ddd20826c2e8ab0d8af2e86c2e8526fc322e80b2e7f26fc120d86f0d86e2e76b6fb8c2e72b6faac5dccb2e6d04a3112e68b6faec2e5eb6facb0d8106faab6fa8c02c710744f191ae2e54c4a30c2e44b91e2c0d7ce0d74e0d72f0d70f4a310
            else
              0x3623304031e1301990b1882b002a30500e5ebaf0500f003235eb8e5eb2f5eb6b5eb4b4480f4a2ae0e4f35eacb0e50b0e4eb5eaab301920e4b23014b5ea910e48b1846b0a02b300ab5ea723006e7ff4e3002f7ff4f921c72ffcc05dac2ff8b05dab2ff4e0e36e2ff0f0e36f2fed17fef12fe8b5ea0c03a6f5e9ab0d5ae0400f5e86c2e33103eae0e2ec0e2ab2fd232fd0b0e20c4abb14ab6b4ab712fc6c2fc510e1f15e82b2fbeb4ab6c2f96b070f12fa712fb4c2fb316a7512fa4b2facb5e80c2fa91005b15e7f22fa31702d15e7702f9435e7d05e791005104ab722f932005b21ea10186e35e7512f88b0e1515e72c1b3ab2f80c00d712f7cb2f7ac2f7905e6f05e6d019c2b702112f68b1cc2b2f6ab034d12f66c2f6515e6b14aa505e66e5e64e2f5ab0266c0e0a3190431e86c2f50344a925e5b22f3ec5e50c6a52b2f452
          else
            if i < 25 then
              0x5f3123140f804ef1c3c95f2635f22331372099320edaf0ed915f149804925f12303ce303cc35f112312305f0f10ed321c1e3311b05f0d00ec720ec52311233111208e12310d00ec30310900ec10310520a4521d7cb30ff00547030fb00cfb030f720c2b21d7cc5f03070932194835eff0923905ef6b4468f0eb11034131890f8026f30dab0eacb30d6c0eaac0ea920ea3230ce71e12f30ca730c8f30c720e0b230c315ef121cc2326c6380047801b030b690e83030b290e7f0800e90e9470e9270e9110e227036290e0a95eef11acc3309030e8b11c1491cc0b30943194e9194a91c02922923192e90e8471d8901c0a35eed25ee0f307e3307c9307af0e6d08002f0a0303072330709306ef5edd0306a3306893066f5edb0306233060f5ed90305c3305af5ed70305705ed30305235ecf00e6905ec6f5ec2f5ebe3304715ebd1
            else
              if i < 26 then
                0x3242a80c4a0b267076c70a0e7021070afc73234a4ba720f88a0f86a322d18b751322893222a322492b58a3220a321ef0b2af321b14ba11321695fab03202a3210a5fa92009aa1882a4b94d3204d18f2a1858d5f9d11aca731fd180a5129a4731f6a31f4f4b8ef31f0a31ef04b8f031eaa0f72f0f70d0f70c712707126f19f2a31dcf5f93031d8f5f9104367102a8931d1108c911a651809b231c0931c7131c5208c920a80d31bf1711f131b8f31b2931b6f31b505f85131b0f5f82f2d3f231aad31a8e0266e710914b74b5f78b4b74c5f7515f72c924c94b6914b671036e30f2c30dd23318c90f310318890f30f318490f3120f3335f6a9317c90f3114b4634b4435f490317320f1d2316e34b3d0316b20f1f2221c74b3ab0cf710e3734b2e380627806090f050083b003410094cf3150718d090efcf00bd05f3325f3521938b
              else
                0x1a8334114843119388333af333516042f1008f1007119f28332d03328860411100483326f332501003000bae0ff6e0ff4e0e1ae0638e0ff0e0feee71d4e8bd6e60311602d14bf11602ad6028c6026f0740d03dac0740f03dae32fb06025104a0f020ee02b2c02ecd03dad0740c03daf08ff16018c6016e32e108bb30601517192a8baf28ba728bad28ba93047c903ac903dc981209012490a5490bc09811c97184991929918e948d8a0f7120fc926e2ea6e2ca6e2aa5ffb232af2715f21e69032a8f0fc2f3284732a2e0fbf08100a0fbd20bb293298e0fbb05ff310fb520fb32328f14bc512abc9328914bc312ab2980f494bbf1247e9327c91862a2a9ea327714bbd232729327095fdaa6e1697e8092a8a90fa325fd709260d5fd510f9cc5fd315fcf10f97180d4d5fcd25fc9280ced324f00f910324aa0f8ec3246a5fc2a
        else
          if i < 30 then
            if i < 28 then
              0x3442f8198f29aa8343c8343aa3438b60bae10908342ce34308342ea1d5cb342ae3428f60b9060b51002488196f341e84c7cb107900f0513416e4c6ef106b0104b1340e84a68b4c64f3408c8186c722ef3402f722cf6096f722af33fa833f887228b0620c1066c4c5d34c58c0058c8180c33e886090b00bd30ae9333e111063133dcc608f033d880028833ccc608b133d118bf7210528608702883233c314c46f080106079233acc6076c33baf1046f33ae81044b33b2c1026c023ac0398c927cc192e84c3d2721524c3b24c3927213210192339884c3720056b816cb05d6e0d3ee0a8f30b1b3338b0816b0336683384b3383033812720b210331337a833791720f1720d23372b33711720b1336b03366b7d11003db033650816901030810208101e8335910060b3357210152335314c2511c3c833491334b21013233472100d2
            else
              if i < 29 then
                0x4ccf14ccd0353a8610e81c0a84ccab00c0c35351610b1037c83520e6108f10c4881bef4cc1201bcc4cbd20744c60faf007b31c0c8351883516a3514b60f9102acc350e8350ca350ab60f7160e8c350483502a60f5034fec34fd060f3010bd210bae34ed060ef234f0e10b8f60f1060ed034e9160e7134e50928d060e5134de834dd160ab134d8834d6a34d4b34d2c0c78e34cef34ccf34cb060e1134b2e031d37255310af10b8f24cab01892810ab34ca6f34b4801d4b34b11928b134ac834aab60d5234a6834a4b60d3110a2b349eb60ceb349a84ca2b349683494a3492b3490c07fae348c860c6e348513486a109eb60c9160c6860c522246860c2e60c0e186e81a34a1882c3470e81a0e195281952b3468834628346483462b3460b1d88d345c8345aa3458b60bee0f76b3444e3442e7246b7244860bd2291681c1e803e10
              else
                0x189a861972363eb619522d96b3638e3636e3634f6191072c6e618926186e117d38c44a3624b3622b116af1168f06c32361ce617b28218e8c251031d14d411100d1032ca820ae7299111348616713604f10a10192ea8206d35fcd35faf11331031d28c2524d2f235eae032af35ed072910615f135d0f4d2104d211728eb35df28c2124d18d11291112716153161511036b335cf081f50614ae01b8e4ca2e4d0484d03235b5135bed35bce613f235b8d35b6e613d1613b235b0b35aef35ad0727f0358e804d68495f235a1135a10359f2110b2359ad1108e3596d3594e0832e0832d613721bf6b1890b3588b358716b9b13582f6134f357eb4cfab4cf923578d612ce4cf723572d612ee10ff310e0b10ec80060810e0881ccc356283560a10d8b6118806e8a3559100c113555161172355081c0ca4cd32611313537003c9304573
          else
            if i < 31 then
              0x3742c3740e11d4f373cc373b011d313736c62190826cc3730c02dce0a812372aa3728b6216e022d13722a6212e0a870371ca620af11ce811cc802caf3710c022536db6c11c92194e8620903706f62071370320f77236fec08fb01990a3602336f6c2128e36f310923161e8a36ecf6203011c3036e71019d136e2a4c25261faa36dd27303261f5111aea825e30ac0a11bea11b8a08fea20c4f61f0a36c4361eea72f4a36c0a11aec61e7236bac61e5161e2a92a6a1890a36ad236af20f8320e1b21890c0ab9361db136a2e36a0f825af1904a369ac61d923696a61d4f8253172e8e61cae0c6b111a0e119ce61c4e61bb202cac119ae367ec61b72367ad1198e363ad2fcb061b5136712119722aa514ab7061a30366703665172cf1365ef2fab0365d203ef261a522fcb1364ac364f03651161a11364d1619f136490619d1619ab
            else
              if i < 32 then
                0x383d038410627110cf6e829301b8ce626f2828ee008a8382d0382e84dc92626b01a50b3826f626703822e3820f229af828cc381b0828b0381683814b3813162631380e8380cb380b0626103806a3804f625ef625d237fe8625a837fb17337137f6837f487334b37f0837eeb7332b37eaa37e8f37e706257011f8b37e0a37def37dd0625500246837d6837d4837d2a37d116253137cca37cab37c8b37c6f6250f37c314dbf17330f37bc81c62a37b88251ea37b4837a6b37b081bfea37ac837aab37a92732f237a4b37a30732d03798b379cc379b20ddf2624ac624913792c37911436b1731ee11ece731ef11e6f3784e4db4f3780362332377ca377ae6230f3776a622f182750622d0041ac05911005883768e6228f4da4f0c0aa376104da30375b0621b1375914da1111dae03aaf6222a621ea4578a7314a007f33744a373ea
              else
                0x126b162e8c12651738d33934c62e322498c81b2c3933162e12392f273872392b2737f239272737d262c7262c52125681f728391b04e0f139172736d24e0904e091390f1339f262b8e62b2f3906e38f313902f390111097138eeb1019338f92103d238f52121d2103d1124f162b521a16862b1138e6820a4838808736534e04f4e02e629b038d9082b1038c4b6299002af138cf04cb306297038c8e38c6f123f038c30123d06295038bce2514e18cce1950e3864f106f3063c838aec38ad2122d228f4838a6c38a4e123ae38a0e4df521236c123334df0c1230e122ee4def2628ae388ee62912008ae3888e0b5924dece628924de521a50812231387b162851387681221162811387081e488627b2208ab3869110f911e46838630829f0007286274f6273018828120d13855205d7219488384f2120321a3ab12011383a8186a8
      else
        if i < 38 then
          if i < 35 then
            if i < 34 then
              0x8320c6382c0f768006e804de812b332a4a82a4ab8317204df310bb31e12a3a2af038cf73fd30bf0c12c123a1833a1ef8312f92d110c1683a16c6372f637104e88f4e86f3a0d211852636ef4e8504e8303a03210f9292cd112bab12ba81b84f194ab6365139eef39f0f12b90636100142c73e706355139dd112b100387339df1038b24e71239d8b39d6d39d50634d06348f39cec39ccf39cb182f91634106344e6342e4e68e4e66e39bd273d524e62e4e60e39b4c39b3082ed039ae839acb39aad633f182ea86336839a286335063331399cc399af3999102d113994c3992e12a2e398cd253cd398b16331173c9373c733983102152372f2397d20c1f2129ee129cc1298c6122e3970800bcb6312f6310f4e34b1b3a84e2eb43c6e43c6f5d94e73992127d303dab39572102523950b032ab4cb2b62f510058b62e5162ef062e71
            else
              0x63f2b63f6e03f0a4f0723b3ad834cd3b2711854b2240a1d8ae63eab3b2ca4f02e3b252746ad023f10a7924f00a3b1ee026ae3b1ae3b190005708cc138cbf38cbd34ef530e753746733b0837464c3b0437462c8344c0bd480ad08115734ef13745d3745b363e68131ec0fec80b68874593745730c1a80c24863e08083cc833ec10feb1156b7452863dcc74508744e863d8c744c8131930d8d30e7933ac6392dcc3ac230574c3abe30ce0c63d033ab0363cb263c723ab28063ab7432c12f8b3aaab63bd28333292db212f28063637418c8330c3a9aa12eb212e9212e0812dec12dcc63af24eb323a78363ab13a86a3a8513a832106f2832f1832d13a7b2073323a76c639f13a6912f9103a6ec3a6d012d302e9a88ca713a443639ca639b23a5f14ea526398a639723a5714ea12832518323112cd31ac4812cb203463638b20ae63
          else
            if i < 36 then
              0x74caa6478a342481316b3c3b24c93201bcd01bce839ab00c724f6d2646f23c2ae3c29104c9138f6b3c2283c212138523c1cd3c1b1839711f70a0cd313c12d645ce3c0ed6468e8394a4f6721874864651118723c0083bfeb3bfd1012713bf283bf716463274bea645b12240d3bec83beb03be91645923be4f645704f5f0838ca18f231a163645524f58a0204a4f52a22f633bcca0bcce3bcb1644d2644b2837ea3ba0f184883ba8e644928376d100d30a4b31370e120cb64432193cb120c8836ce643d2836ee3ba4b1d7cd1a3483b9f092f103b7ce0b8933b96d135ed135c306f900374f43d0a135113b88a4f1b13b7ed835ca0424d19e08641913b7b174871134cd0606d3b72b6416d0a8720c4af3b6ad64132641126406e8356f3b608640ef640e864092748081342e09bae133cf133af6404e4f0af6402d3b4281332e1334d
            else
              if i < 37 then
                0x3d3af08468842f03d3ca651f13d391504517578e0ca4a7570e136ae4f12b3d2b00127064fed09f72142d21c1ea64fee84032840123d19003d713d1510ee9138f1064f8a83f4b752ca0714a0276a3d0524fe7264ef21416d7517364e8d64e6e05b6864e503cf308d15003fa8647ed594ee13daa3ce6a3ce5109a3183dce83d4d64c500923083daa1382d64c304fb923cd12098b20b1d064bb064b6a3cc3164b8d11252608113cbf04c2704faaf83d0a13d3313bb34fa934fa7364af164ab164acf64a8f64a4f64a2f032cf6498f06eed6492f4e48a3c98f74dcf3c90b3c92f0126f13a923c86b3c84b3c88b13a2b13a4b0b9eb3c80a83acf3c5903c7b04f8516489264852008cb4f832139b3139736482d6480e3c6704f8103c63144a7105e8d009ee3c5ad0344e93010647ee83aca647cd6474e83a8a4f7b24e5f283a2a0ad28
              else
                0x14bcd50a7184b4d0050f1a18b3e38b3e36e48b0e14bae6598e659303e2cf6597084aad0398e509ee509ce14b2e6594e3e1cf3e1af14b706592f14af303fb23e11204c5276270658d014ad17623114ad314ab35096b14a6e0a02d3dfad14a4e3df0b6586a761ad149d27614e019d26582a3de9048290149ad3de310573103d4d847d007beb0e08d1494d03d433dc71058ae138536572f1482e656ad148130bed207091026922008384663656f2656ce3dacd3db43147f20286e01bc3147ce656b13da8e656923da2d6567165652506d21a4a3845c3656283d91184548655b2845283d8f275cf23d5c33d8833d8683d84f65591211e865511018a8654a8654881468c20a4d283a8505926545165431653f13d6883944b3d64f3d630653d0652aa3b1aa186281bea81be2d3d54803f2d0d46d1f3883d4d00c8f102a6d3d4681ea08
        else
          if i < 41 then
            if i < 39 then
              0x3f431134b13f3d20d38a134b2511f0143900af1003690662306621051190153f00a4e80d1ed153886617066110661505115076b913f19208b721536d3f131660b16609166010153110bcf0152f0660313f0303f01165fd20ae328517150ff150fd11926a151cd18d0a151cf65ef276a531514d50f6e7698e65e8e1512e1510e089281860811dce1186e0bfe802b683ed11142713ecd21427250f3265e2e0420f3ec2e3e4d21260e14fd23ebab078ee65dce50e4814f6b50e337679365d6e3eaab06a0e50dad0c5ad0c5af1874a3e9eb14e8e1e48a14ead933513e952137f21056e84d505b20d65c0f3e88b0960d65b0b84d6b020d13e7ea148ea3e7aa0bfca011930445350b8d018d314d1250b8e7648e13fce1386e0354e14ccb2af0d14cae50af12af0e65a9014c6e02e4e65a0e08ad002ad0011920445214c3214bed50a91
            else
              if i < 40 then
                0x49111859ce66ef166e1166e6d66e2e66e4a042ae77a7315dee402ee77a2e402a88597051e91142d18594851e7151e5166db10332f40188779ce77988023ad4010e51dae4006a7791166d50778f166d30858cf3ffb03fff100971011b0125113ff6f66cd03ff2d66cb0858b177870778501333009ced12ccd0a58a1ac6a154ef519c8017c87737366b323fd5066b110c62b1594b518ab0d28f3fc9066a11669eb111b204451159ae3fbce517f28562e6696f3fb4a1590f3fb0b6694e6692f3fab2771121596f056121064f668af158cf6688e0574e1586b142f2516cf3f930158516668f0a88f1d10d6662e064ae1156f11333512ef512ed3f7ce515ae6656e15768155b2136d1136d0136cf009a80a588026d33f66e66472027510d0703f5ee3f5d214af200bd21554e0600d026d21552e3f4d13f4d03f4b2513122b6088da2b
              else
                0x1984e165ef67cd1413d167c920c0d38e513527b35282e5280e15213053ae5272d67b631614f8e4b3526f38622e04d53526a311eed679ae939ef048f2678f1678d10ba086785135f0e4108b4107216332410281254b40ff20c15216153524536770e40f4e676f2049b2162711622e6767285f3240e7211cb26762f40e0e40df1145d11ed0d1fd6a2896a40d52162121ed0e675311d88e161d2161b240c721619240c328e3f202a920d2930b1d30a9b240b3240b12522d2161728e3d216152195e3673f21ef2840a51673b2110532924877ef314413053b3133ef0388f77db385c2e408f1443b14089167232672124084840828671ea6712d6712f77d71520d240768671084072b670eb406ef406d0406b24c9b2670cd670af6704b15f5051f4d85a52018aa51f4f405634055215d9266f2d51f2a15e8315e634049166f1240451
          else
            if i < 42 then
              0x14d914240d0bc104230d423b1061513c1714234f015304230f07cf014d9003e0d03e0f86c104224d082ef4220d1728f421ce421b2537324216e421527905286bb11724d420d100d5106d91536714204e13cce4200d13c6d41fd013cd041f8d41f7213c7241f2d686cf12dce07faf06a8f03e0e41e6e17130869cf41e0e1711041dce6867041d8d6864f534d368611685d110d13685af6856f005af01b1041c3216f72007f210d2e029cf1434e076ae0d1cd195e816bcf8e9f352fcf52fad8e94b6827268172681528e832102d3101131689310233786b178691786718e7718e75104d718e7118e6f101c11007ae680311441167fb167f9102a0d417b18e5b1417718e59107e8d110b115eb101b11034b14169167e1102e914162f416110b9f1415ce505305298e67d32110d167caf67d0f414ef166711664f4148f166114144e
            else
              if i < 43 then
                0x535080424f182eb009ce003cf03cee0346e17d9306628544305442f113730800a4320a10eaf54c8f180ef180af1806f03fb1696ef4318f13d4f04bd354bd20066f11dcf7a84f7a80f7a7ef1024f03d6f04bd217ed20643254a8e54a7054a4f7a70b5496b17e4e17e5017e0e17e2f17e1017def5486e54850027b248e71518b111a7317c4e17c2d0094f10d1217c0809708187e87a29317b6d0ae92691f2546687a1b1691cf42b6d6910f690ef690ce690d07a06f064b0545f25405168fcf02ae8177f10526f68f2f7994b1778f68f081776e93e4f8f4930b74d1762e010f01760d05cef0bc715402f540100976d6e3880ec2e8f25114d93082cd082cf1744e174501740f0e0d14270e68b30015cd173ee13fd353a30111b01734d689b001fb011ab06892f0b5a84256e68912688b24250d424ef168b005c2b0bfcb3fc3142451
              else
                0x36ad032d212411

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Chunk (i/128) >>> (20*(i%128))) &&& 1048575

private def growthGroup4Chunk (i : ℕ) : ℕ :=
  if 19 ≤ i then 0 else
    if i < 9 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            0x1a33e4010807ab5a1d5040800487510c3f011001ead600b7010800e001e003c0408078015187e4400038617800d104002230b061600280101846003c8080090c4a1d18202004c00a8015084001c004c0b11008012001c0038210007800e002a060004c0088011084002400c0018002801302840508024009ab48186210800395a40c31084001e04f009e0048013005c00b80140098c410020080043d59f8c23200802231200068021013002800500008890c230028010404c649803000022240040620860000f001e003c02008780180030018001000800140c0001e03dc07b840201001ec03d8101008800f192a060003064a8d3600802180048009040201000240048101008801100200080428008801000220140060008004010a003000400088050018193c018004c6788c49002021430c400a0402010002200600300080d971b34005004c6250c4a03000263208641801101300300044030008800f1a6c00804280078c270080214005000780a000d00280050180009800d001a0c0004400a80100600026003c0078300011561203400200860014001a300003061f8015020401c0044641884000c0022320c2200060014001a3000034007ab02014001e0060060812000e003003040a0007000d001e6000044617800d101002234bc6958014013002200344200070011001a210003c0088011108001e003c007808200f43b687682200038c410020081003c00880116000022005000a300000d001e003c0280088d0d1a1a030001c04f2aef240001e30bc00688040110026027508000800130134880003c0098097600001ed3b404b20100130028005060000a0c41192600c003c0068c2f3000022308c0079008012190633201400060c4119fe020404c02faae7300002200cc038a00401055ca33d0c000088cec19da6000044006800f044001a3204008028000d190200401008068ce000200a000306418cb0024001a003c007802100d185e003442000880110022050003002e0c41003002032a86550060013559c30b00c0006aace195e0a000346498010048001e3268008022000f002600540c00060013002a0a000306570cae300001a013402600c000c188200401040078c3a1926040404464180110082018ab0c63e0401010187830c410800880100020180003400800140c0002630fc00a812000e002230f00600088011186e0300044616000e018002030a800700c0010556a30c4280006aab5186214000380088c2c0180020004461200c0010
          else
            0x6000c00240062c110060030003000d00190020426329c15f02001130030006002200780401860204004c0070011000602200440088003011195e31040020878c4a20ce040404c15b000f0c000240acc0068003011186000340018088c2f185e03000440078010240001e005400a830000e001e0054880008105120a20c0004415282a4500001c4128694009001318d031a00140098c9e193c006004c6579025010101e405880d818000d187830f0100808800f186e110004800880110180016af895f0844001257c4af84240009001a003403000480088011006000800380070030004001e30e82400090c2f001a200084400981b74020008004c0dba0200040030003c0280020018001e02400100088011018001800500068c00013002a00540600020c4a1894082004c6498c79060001a30fc685830000e1be237c41040090019003000c004870b800f00a0018004400c0030012003200440180090c9e001a12000347f10fe101800200040008000811300283f70004088025c0022022004412d000d1400026006400c800901100320064004809000d1f9a002044000800100010222aefd5780100110001c0038028009000f18f200c00346188c2f140002230c47d40a0001118623120900008800d185e008404461880140900020003c00780810121f3237c40008890013002618000306188f97280002030c47ca9200011194e0044084009822c0458084004c618000e014001a085c10b8210013194e00380840098c30001c020803464f021c018002600380072800013001a00340108098c31002810100400088011018002006cc02f8c00013040e0818180009020e19e850000486208c41180001e30fc6940040113002800500180080c31002810800406188014082002000380070002110003000640180070015002a00c004c0f901f00140020ae2464a822000e0026004c0180080c24002008400380f48e06082002407a063e0420012001e003c018008000f001e00c003800c8018006002607380e60090010570038041080070c95001e00c00480078e0100600243b90772090000b003206e40208090018037c01040480de00332800024003c0078101012003200402080062b6d0342008042c6f88df10004224006400c830000d029a06580050080ece1d9c300004c7670ece140002600500c400410130020061c020809000f030c010404400681850082020003c0078018012002031040108078caf187e022003c6578caf011001e30f061b8081011
        else
          if i < 3 then
            0x1c003882000500110022420002865211d1001202632908e70009013593631208800082c9b1890440004964d039c00c0026b26861800a0013056e8c700140098c31001a3000040009801100c0022004c00880a00110728b24c1800070c3f18d0220003c8e211430010212005861f830000e59220e440840070c23185e1008048624801502080140048008020800f002800340030070014001a001803c61e03880802024005000a000600e002800500030078df1070e20040440080c24004202231a000780a000f187e003c14000791942328300004c61f800f090001e46508ca0a0001358e43e180a0008ac711f0c05000416390f860280026b1c47c30140012195e32bc00600780140028040804061f800f110001e003476b0042013228645f0044004917b187806000448a1800e0110012003864b8180011195e3594002087800f001e000443c007800f600002441a41ae8041013002604a40028068c4a1894012004c6520011080402030bc0088202011195e32bc0008878c2c001a0012040007800f080401e003c007820200e001e003c08100880180030140003400c0018050001a32786498018013193c30c000a00980140688400804000683430804020004064f081001300283278108009800e193c104004c0070c9e0420026004000a060000e001c00344400098010193c024004c6580cb0000221a33e4006884000f1948003442000800111bca0050030889803900a001832c0625000420c014a003442000880a6001a210004405280a660000220044008818000c00220cc40a000600c401bec000034009801100a0018004c007200800400260055004002032c0030040044c6940c4a030002600441930101014001e320c028006001300340880034007000e03000080040008004100f00220044c000080015002a10400341308319030002430c06f88004112062c0c5830000a000f001e20800340078ca70800220003c6240200111189437c4021009800d001a208003c6208c410c0001e003c0088044012001e003c0c00090c2f001a20400446250c820042026003c0078410012001c00540c000682ff18d0001404c17f0d28000a026b0cd6190024013001e003d8000060f231e4606000300078cc80120018003c664011000c018c0a380c0006000e0032030003061182e600880260040007802200d001e003c0110072c1d05ba010044c8548e0110800160034006822000f1c0237fc0300058e38002a050002c71c00100480016b04871c021000f
          else
            0x1a00340820080014002c00204486118df10010224003c6f88008112002a00502800058dff0028104003c1ab0c4a01040264d549aa00041131948329028000800150028140004088711f6002041230f061e0040811001e4438008104800f02cc041003400c8019600001230bc0068800811001e3b58008104910e001e014002400d0480002040c45f08870010209006000c00021058e011c020c0002c00c917c0080412004c006a8000130026003d80000900100020004082569a0e01042001e37c400c8020212186230c40480088c2c18621200041694ad28020402630f06188280011189431280008898df11be200044488ab0c4a014002611346f88080112089637c40400892d1b5a340404048008000d040801a0050006840400d18f231e405000900105a20030004c008237a0002224385c0080000a0b186230c4088008910e22f8004082476b110e102001244388a500102091c0638e002010592cf1aca001803c0bd00150500026005400a800180e46deb3dc400088a36f46dc40004488ba12b6001201c4ad461e000111108500040140007800e185e60000440a98c4103000208da414ea00100e0746108c60000a0016002c60000456730180102002232bc00c804020f00dc00340208078014002890000400080010440002200e401c811001359c80ebc408008ace41846404004415b82b702200260e501ca018001359ba49e4001808927824ee000444c00b00160018018b37493a80030101ac435880c000903fe07fc06000441fd03f903000220058624006001346a80fe040080800141ac80080424007000e0300012003400b08020130024450c014004800e001c180002892092410c0001c0048678002801118540050220008001000281800050009114310100123128625000601300260f59004009362007aa808004c008800e018002048b891700c0013002200380600098c9e030a030004c006800d0014026003d65d8404012001eb2ec2040090c48189000300446118c230018024450c0090008109001e003c006008800d0026040804c0068c27204001437c46250802013596e30f01800072cb7185814000380098010060001a004c008050000d07740044110005001100220a000280080c310c000243120617800c01119488cc02800098c3100281800048618abb10210026329d65505000121858b2a4280009800f001e04200480070c31080022000386188200111001e003c0410090c30594c00a004c007800f100021c003c0078024012
      else
        if i < 6 then
          if i < 5 then
            0x2a005418000514d529aa0c0004c0068c79000421a0c28035030000b18820040108007851700f0018004ca42948506000245214a428300013290a5214c000079485290a600004000680150900028004400c0060008190600440210060569003200240502b400190012026159c00c80090110aca00640048080c23001e440004800a00190012026003c0078001111297252e40220070c3100281020040007000e410001a308c007920001200280050600007947c185810400402ae00150280018007000e0208003003a0070001088001d0038000844c625148c0028026006000c0c000100038007000c0018c3f187e003003c00c00180084014006000c001010a0030006002008500100030030002c00a0018028001614dc009009000d0a6a0048088006801800300048029b6123fa4008026004c29821000106d888fe100200980130a60880003c17cb6c34008026004471c014000b1c70004403000582b7056e108004d1f88c23280001e8fc461194000105b2214ac02008581420284108004c28f051e00480263208641001801327ccb5f8001409801a04f4000844800b00160018008dac813d0003012001e8fa0001409001a04f4000844db59027a0006026003c287900010a001e14388000848016002c0a0004c00b00160a00026004d1ed011001200268f64048009001347b41040048009a3d904200240aac283028001405560aac28000a02ab09720a0005028304b90a00028136826d028001409b4136828000a13da27b2140004c9ec13d70500026daadb5505000136d50da9c1400098c97001e60000446578caf080201e3e187c3020100e187830f00808088c2c1858020404027cc4ba000502813e225c800281409ef12e000140a000f0028500002420c8235410001400340080a00009026608d508000513aa2788000604c006800d0005020006c008000410a27864f08000c098ed6277c000c04c0081143002021431248a1800480a228645f01040048450099e00600188a180100410012450c8ac82080096d1a0040110005117c26600000c256abad5600202123b5876b000211318784e84024008801200248004025b423683050001e0048009010800e002a005414000500151846012004c64b8ef006000220034006b00001027024e0028000583f60028048001000980160048008128000a84200040020127c00140a0c2c1858002404024e849c0050026003c0078005012194832900048080e0f1c1e140002c00800100011024125824b8204012
          else
            0x4c40038040086026204c450000306498015020021b14b229580050140c580c58001087862d0192000843831602c5000421a18b407d800210c1890003c80008895d32ba42800038ae895d0280001c005000c110000d00280060820007800e001c5000031bb1b762140001c003c00c044000f001e00602800068011002228000381818623500001c0c0c311280000e2a6600540800860015002a02004306498cf9108001e005400ab00000d003a0074090007001d003a0600030a3e000f220002454cc00a810010e002a00540100870011002a05000400088011028001c006000700a001000300060a0000680110022500003017f857e0480026320c05f02200130bfc02f814000994fa29f4001404c007800f000a02801f803f000501418943128002809857e0afc0c0004c007ae260088024003d63a8021012001eb894082009000f5c4802040482bf057e0808024003c00784040125c4604ec408008800f001e044004800700100500026005400a0500013002030909000070014192e500003c007000e00c002600540070060013001e16781400090015002a0a0004800c806000a0020380c006822000f1c0600341100088ca7189400c004c00785e5240001617802f000500100bac1758400089800e1c06082002c61f8010060001c0040701808800b001c31040c000805cd1894040804c0080010020201c329c6160104010001a003cc00005001200240c000480068d2800c002600540080300012002834a0030009801500200c00044a9a95350140022005000a18000102a6654cc05000795332a66028004000e801d3000020dc0db8280a0014003a0060010087801d003a600003c00e8018010021e005400a980000e002a0054c000060010002a0c00050a9995320804018006000a00a0012185e30bc050008801d003a0c0003000683e7084001c54a000a041001300300060050006800e070612000306208c4a00a00260060038042000e1878b7d0020086001302d4810003000a0013008021c004c0b8204000e0028004c020086010a0b4402800500220044600001a320c00c002010d190600380400868018001c028003400c001801400203c8c007008200c185e0054400088857e0afc001404c00c000e0140022329c634030001318f83254041006000e0030028002000c00180140010006000c00a000f1e4600380400860e0f0080202004c00a00110060010003c007830000803ea003d000086800f001e0c00034009001500c00100054008030000b
        else
          if i < 7 then
            0x5ddc003c09000580190032044004c61880140880020003c685803000e001a30bc011008800d001a008804c61880140a00020003c00781020121f3237c40010890010002018000380070ca7008802600546538044013003200600180078c3f002a040403835901f00240020bb4464a822000f001e003c01800786aa039804400417640e01042001e5c18b830c000132e0c5c1850000980140d4a010804c00806a40084024003c3518042011001a0870021008000f001e00500480080c41004401e32bc61f808400f195e32bc0420078c3c186e02080440068cf9004401ead68b7a10200121d4430fc042007aebe02dc04100386160c2c00480200038008028000f002a005028000700180d32004404c0088c830022026003800802800110030006003000a00180d32005004c0088c830028026003c64b81020112dbc312800280996dd1894000844c61f8c3f0a00026005464b8500012192e00502800090018002805000400088014024002030f17540104013003000402200070018002010800397510c970408026003c0078401012195eba80202009800f001e0810048007800f0108024006064b840010f0030325c080088800f001e008404974f067a0420026003c007880010c001e003c1080090010002040800340080010208001800400068a000110cee19dc00280a06760cec001405033b067700c0028ba6833c00300135d34320c028009a31c056e024004c00980180060022004c00c00500116f34de6403000700e100cc018003c008801800c000603a007c00600132cf259e41800098015002a0c0004c00a0014600001e01fcb3c80140130cd40c30030008001119060500030a99801100802180060008806000e185e003440080880130026801004c00c001100c0020003d73f8480012001c0128440008800e048a28000446208cff010402600380078028010002a003c0140080da81b50000444c0200f2310800269300008240000a49800051100005000e001c06000480ae800f41000180574007a10000c003000600c00098cf019e0000444c6b10d6200a0024325461180480135cd2b99c100809162b001e0018038b19000f000c01e312800680110131a16342c0108070c241e4600840386b20d0d002202434340068808007001e003c080806800f001e0404038618000e011001a00388ac84200100066003c20080801270026100404061f8f86000421c329000688020100c6218c05000070c93002a0408034aeb15d5140001c09881310a0000c
          else
            if i < 8 then
              0x32006400c0048019003000a00243c38e0500a00261e5464100600131890003cc00008afa55f4e00240241e5b540001800e1e1c70080900120028be84006003800d001a02800440e6001400120123120c5882080135f3e0034004804843b0032003001c3c38e0501200261e080d000300101882310401800805ef0efa010804c00e801d00600201de000800420120ee41dc801800980190026006004000c80190060020006400c003000900201d90042009800f003a4200050009801d410002600400083000012001e003d800001800f184608040486160c2c0018020005400a88040070020308c0300090e0f001e4040040664000f2040020006400cb00000c00300061800005af7d0e66004804d7be8ee400440265d986188802011001a00340180048016002c00c000c00b00180402006005800c82010030e7a1cf408100987380e70040804c7030e0f024001631f0664011000c001a383c110005800d1990084003035a8ee40060022312862500021130e643b90018009181c303800c0038c0d181a006001e006462502100131dc83c8881000580180030060002c00c801900202181c9839301800111bfe3c900c0009000e001c060003038f071e000602600b00160840013187830f0002088871d0e3a000c04cb158cca00802263c90792102000b1e463c8c808006000f001e022003cb8c8c2f08020240cb40870030012189400b000a009800e001c060004461f8015021001c07e979e8c00010001c00380c00082f381b3a004804800c0ee4104001606ec00c820201200660064101009001400280140040617800f280002430bc00798000115e62bcc0009009947b28f600c0038bd62f2f0140016006000c002010b1c1e383c00208380190350048004000c0ee402400163254700803001256e85ddcc000088cc81990001041c00c06ef0220020005000a000410719f2310401800780150dda003004c0080010000820e1bac375806000f2ea645f0020804a53f0026011001c00c00190060012006000c80300076fec1b84810005b7f50dbc408002c006800f5000022dfd8370901000c6fea1b7880800600190026a00004c00b8016000a016005c00ba02000b002c0059010005800f001e0480048772001004200183b90772020100c1dc83b902008060ee40028104003177aaef00022018006400c8120013001a003401080580190032840004c007800d0042016006400ca10001200260d280108058c821904204003c007800d0022018006000c2100012
            else
              0x2620990010058013021c804002000693540050026329181e8c00013188200401200078ee4002a048004c2ca001800a001e5354702842000b29aa522411000414d51c0a088002ca6a94890840010308c61784100121c1e00400410058400102a44000402000815240001e004000a8300013291600400480040c4118820840020611800f20400243104008020200f001e004d8000090c48001e40040443fe87fc280001c324c00a810100d3320663ca0000745ef8bdc00480500828316000221e1b0c064800110e020a0b1400088686c301f60004430cc7198d280001c329000688001103318662c5000070010003024000340080018108001e00380070a0000c71dce3b4a00007000d0030090003c0068018060001a1000311b00000e080018898000070ce0002a040403000a80150102018005c00b812000e002e005c0c0006160e001e44000486700015020201c005400a802100e00300060500006801100222800030a7d14fa0024026003c007801201400fc01f800900a0c4a1894004804c007ae2600a0024003d63a8022012001eb894088009000f5c4802080482bf057e0820024c03409d8808011002407d40240080c49001a088003c624800d0440022329c6250028013001e179490000505e00bc001200403ed87db100022600388be0208009002045f004400487d61894040404c0080010020401c329c6160110010002a0040180007153332601004030c96801408080260038348048000c1882312802200980180f9210800380478551014002804cc099b00000d1e460038040806057e0afc004804c63e0c950102018003800c00a0007003000600500038010001a280003c8ac8040101002600500088024007001e003c1800038060001e8000434009001500c000e5d28ba50300013001e31e400088683140f780c000246700ce030000221edc00b000a0140f6c005800500984c7002c002804436f80160014020005000b000a013001e003c00108894b92972014003800c801800600280060772102000b710c004c00108998d25f7a0050044c682fbb0048022005400a3000003002e00402200048010003a030001d2db25b50060022005c009a020003002e004d0080018017002e808000c00b80174020006312062400300113194bee000a00898c95f6e009004400b00161010020005800b0208012002c0055020003800d1948600004000a81b700a000e00543cb0060007002006dc04800380100f2c028001c100801340002260790009a000113
    else
      if i < 14 then
        if i < 11 then
          if i < 10 then
            0x26004c2800080015002a004804800e001c0c00014006400c860000a114e22a0009009800d0020082003c4231b09042002200541f4821000829a632bc200087800d195e100043c2b000150024022007000a80120111894226c102009800d0028030004c00a0010041001e6848d090200108108c668c10800908461892084002985730ad02100266bccd7980c001035e46bc8060008801c00380048048007800f0c0002400480090600012002200380600058c271b5000104280070da800082140048009300000e002236a00020850e052912004804c6f88df10024024004800aa00800e10a29a1002800700120024c000021ca2088f002021c1708007900800e001e30dc400808800f001e0100428007800f01002140048009060001361322204040086800f189202004280078c49008021497c933b30000124be499d9800008887c10b6004803c00a0014002401e004c0098012013001e003c18000a001300260c0004d848839b040401e21184230300011108c2118180009001c0038300004c00c80191800026358c6b1830001333446688c00004001510d60100428a6a801900300100034007980000b001e219c4010089aa43546021004c00780181200020003c00c0900011189434d803000980151894021004c00a8c230108024005400a860000c194e6a3c04800980350e6e00404300d70018008402400d4430000210c0b2800600280090ca7351e020804c620885f014001e01004218804013187e00540820070c3f22f6010804c007800f180001e003c0078c0001000280034600007b06c001e020042000a000d18000203104008020100f002a004018000503e6001e00a002c007000e00240182130362801200e003800640090070e0f02fc101004000800100024018522c61881040100038007000900500181086200804c0068c8200060260040006a20001100280035200008000d1904004404e2feb921210001e007000c80120130038007140000980190032a00004e300391f210001e003c00780a001260a632542100083052192a0880044007b0511800020004c41da020010002620ed010008820d001ac00004000c083910200260040007a2000110028003d200008000f192a000c04800c0c232004024006061190100120038007180000900190032c00004800e0019002402420c42ba021000c001a003cc0000619f233e6004804c00a0195002402467a06178420012105620a80090060019001e404002000988264000218004c087200010c
          else
            0x3800608010088c2f001a2008044007082b0400218004c196a00200b001c20a81000860013065a8040021ceab9d4002401e312801c8011013189400e40018098c6818d0004803c007800f002401e00386ce900010c128200502100090940001a208004400a8d9d2000218003c634008400f001e003c0420078e03002a001802c00a0014600001c00702a2880010b002a52a400a004000f001a210002d5cf893b020401cae0849d811000e29aa37c40090090df129aa00480498ba8014014001e15002a0060000c18943128014009802303604800044006800d0050026007000a821000e1be237c4014009000f001e00a00482a0000e0880010003c007828000b001e003c18000582e70b9206000458ab8870110002205340ab818001262a421c04800088c3f02dc010404ce2d0d2810800262470e27809000c123471380300098d0b1a1600500398a4800f080402052a40078030008026c151c40100614a9290a00c00206f880400006024003c489080400e00200040300004001c001c00a004189e148510040223e1861b801200e001e534c03000900141218210004c006890b0880026003c620820800f1894534c03000980130038018004c09e000e00c0026003c0078180008002830c460000831361a1612000406118c2f081002430b06208140010003000600300058018003001800206579be000c001e36746ce801200c1be2003c0120091bc7378c0410038de29bc4010801e54cca99860000c623400b00088098ca7001a2080040624000d10400220054007910000e001c00540c0009001d002a80080386118014048002654dcdd9002010a2a6e31240100850c23001e40080486579baa010801e30bc61e0210011372e6e5c3000090c31001e280004400e801d0220010005400a8500008002431208008088012185e20040446780cf03000014005000a180000a1878003c01080880100020180002862400180110026308c0079000112001a30c00120070014001a0110038006b0e3008801c0040008040010c0030006030000980140028080043061b8c37004801c003c664080010c19489ae04080098ca41858200043000a80150024026005400aa8000134d68e56018000880150020020042935939580a00020005400a008010a117a0ed4300007801c002a404004800a80150c00010003c0078006012115422e00180098012002418000204230caf001021e22a445880120120b389a9c18000880ec4d4e140004000e00190024014004c0098300011
        else
          if i < 12 then
            0x101c34a0402009800f136e400802c00781e220200100be84bf900200b0590260c8080040806003840004382928019200021c308c611801201213681c2c009008001c00320048040415882a002401c0044007820200f0022003c08100827974f2ec00003400e801d060001626cd3ca001200f0d389e4c00900780190020010045000c80100080226003c00791000101356004412000589aa002a410005000c8015006000626a4172001801029aa38e040100680101882280003c00880110600016007000e030000a001c00383000041dac3b5618000380070c4a00c00260040634001200f22f63e1810400714d3195e004803c007800f001401c380c16e0048010001e0cac020809032b065600044480078010001021c7628ec580210133b147624012009801c0026800802c00c8013402001000540080005008001e003c06000180150020001402cebe1d7b002402675e0ebb8a000083aec75d40090099d743ae61400020008000d1400010005400a05000080030312850000980181894140004c62500181400026329ceb3008201318d075940210098ca4001a208004064b8014084001e261d3b484200131882325c30000788ac4ece048004c4c30c310600022005400a8500010001e25ec10800400190028044002000c80150820010003c03d022000b002a00644010060ee4001e400042c16202c4600001007bdd0780a000328f8005408008989720c00009002000c8600022001031a06ff8042013002a25b4401006096b0030220003c00c0018110001e004069b011001212d40040108007801c002020080284a08010042001e25a0008021000f128200540880080860002a044004000e001c30000060040008001100f00380070c0000a1d1d002a008044c00789632040028004c4b1a0200133a3074640140098019195e208003c6578019104001e30b061880120101bfe0040108007800f001e0808030007800f0420018003c007810200c001e003c0880060018122a048004000c801c0024018006000a840200b003000542080040018290a20800442ca000d1040022005400a830000c634ec6a40900080c410020088003c0ad800d0400222522ca6a80110081c1e535400180594a928f400440207018f24000601620780fc001201328f4003c0088040f24001e000c02c007000e00240269135cf3802100b19f237fc4100079cc43986004804c00980130060010004c196a0200080026004c0110058013065a808002c00a801c404001cc63d8c70030008
          else
            if i < 13 then
              0x1e52a4028004000f29120840020007947a01200106848d0900c00080020004006000a0c31186200480406188c310024022004000801040140028005008200a000d001a0048034006800d002401c039844f860000a0032006430000400190032030002000800100180014007000c801201100240048c0000700190032020042800800103000016007000e180000e295253541100040e0329aa088002ca5494d5084001038e0007009000d00220110028005000e0088024002800900123000022004800918000101c1e00502080080c23001e40040481350270018002830dc61d00c001100386688009009000f184e0100448006800d012001a004c12080060133d267a48060009000d142a08080280068a130804014007000e00c001100380070060008001100221800020007917b01002240038007108000d00220044820007148b00281008040618000e012001a0888046001201338f07a300090088da81b50180004800800140c00014c9e193b84020122dc6c9d804800409a5002280080400fc000e400402000440088c0001400220038060004000f186000204340078c30001021c30dc00e0090011186e00700480090c2c29aa004804000e001c0180028003c007805000e13dcc998008084326564c800404200070c30210001a004c008a01000800260039008004001374fe8000420009ba7f4020010004400882100120204312821000980140020084004c007000e042002433c067800c00113cce383c009008325e020440080480078102020402430c000e009000d3cb27968009009801300328040020009801c40040160038007900800f109832bc4040078015132e041002000a82950208010005400a81040080022003c8040078011001c03000446578d63001021e0044403010010a01b003618000078015002a30000386578c27001021e003c007801800f13acc92c000889801513aa001404c6498015081001ac9184e8009000d3c7078dc3000098011002203000446180d28108001c0034006805000e00220044009009800e18600600034007800f012001a20ac415001200d001e003c04100689c41be20004448f0c9e190180024003c63c888000d1846308c1040098014184600044484df881e0180022004400700c0014043a087406000589bc1be2001404800e801d018001400740068024011001c0044060005000d001a4008038007000d0140006005400a8300003001a0034801006800e001c0c0000c618000d108001c088813800c000a
            else
              0x380070c000088c31153800280406188a9c0014022007000e1800010002200440280050011002204400280068c4a00480262ab06250024013001a7ed4003009800d001a001804c61e0c3c100402630b06160802013001a003c06000780150022050003800e001c0c00026004800e001801004de2a910020098aa33424006004000780100500014522c6538102010002a00400120098015002a081004c00880110280010003c2488210008001e003c0a0008801500281400034fcb330c0408026324c00a810800d001e00400090090014184604400480080019001401a54e4616000a01002e405c80208088015001e0c00048008000d0204022003400a8012011001e003c0a000916e318600c000346498caf0080214324c658010010a14fccbdc2000890a8c1512050003800e001c02800067db4fb6014000e0bfc31282000898c3018f200600341378a82401001630c000a818000d003a0074c0000a0c2314fe120004c009001202002167d64fac00a0013002200380a000582870026020044c0090e0500420260048009004010b1ac6003804008532e965cc021004c0088011000a026005400a8005013001c00502080068014002820080380078cf1011002200388bd840010a002800540210071e9829aa004803800a8019000a02829c400e000a00e0038007180000700110022050004596e0a6e020021a00506118210013002400480a00070c3c035e108004800789c3001021c00344e1800810e11400070020087147a186e00480380070ca40204020325c6340014013192e325c008809801119f2084003c0088ca4022002030f0106842001300380070600006800f001ec00002064f0c3a000c026327864f000301300220044c0000180110022480000c6180c30000421a003c52a005000e001a243c001086917b002201004288bd800f0080214004c0098840013001c004c0208098f8618480060038006800d108001c00347c3005000e1a5034a000c00700180030300003c6250c9e0002226004dd7c80600035076ebd8050001baf50026410000c00881124000218003d41c808010d001c0050800086006001120c000380080015060001a3120a9c8024011001c00384400068015002a0c000340088011108001c007400e80c0008295252a40180040018003005000380088c83004802600440088c0000f002a52a402800409f3334404080440080caf018001e329c51881080131894312800a009800f001e1800020cd11489020202600340068200111
      else
        if i < 16 then
          if i < 15 then
            0x1e20c0012009098b0038001800c00e000e000c006003800a000600314e629cc006008801c002a201004c6118d620018024007000e0010112001c0038090004000f003244000380098019420001c819903280801120d281638040089a05d40ae0200448611800e0006024003cd090801008002a2c1c00280999ec001a20080445178b03030001a2c0c51780c000f160c2c140a000999c71894040404c007800f180001000440088140013001e003c600005a04e409a000444cce38c4a0082026004c009801200f00280034600004147a2912080404c407080e028002430c4407000c011002a324c180006801c003800480390188c2c0002220004000808040130020004080200900130026020402800880110c0001e00400080110008002000400280040af815f0600003452a8af70c0002830c400a0400110001a00343000098df1002800900480090011048001e005000a014001066e80038204009001100220500028008800e0180014003800a818000a002400480a000980120024050005141728ee0280014005400a8c0000d002400480a00042004400c050004400a8015120001a30f061e01400110026004c0a00080c48001a09000444030809002401a21f0008840010f154e2a9d80000828e37780020802c00e001c08100209a11ddf800a010121c0054100086887c002a10004340090012600001e007000e30000100038007180000880120024c000034009000d0030022003c0069400008001a0034005008800f001a480002000900ce440002200480672400010145a28b40a0008800f0022018002856d94d5201001a2b68658100800d0038003c300009000d29a64100020ff80caf208001e137432686000130038007030000a000d002400500206119a12000c0240044008860000b001a00500120040c4a002a008404c0068010004801016c4ff48202011002200540a000989eb002082000200a380144100010ee2ddc6200800b00220070420007000e00380400434a490015020401a003c006804200f291667b03000093346159410080400080011420001c05a80b5060000b002800450800070c93187804400386498c2c022001c0034006808401311b2ccc08800068c3718481800049dbf80df401001cedf40db200800e76f82afd0040073b7e157c802003800e001c0c0001e007000e060000d29165248208004001400261040021451089f004802830c4293800a0101862149c005008a8a501cc0090051452a8a20c00028039844f8600014
          else
            0x14e029c180000929a35344400043c612001c041001c0070612120000e18903120002809808d0c34001404c00a3426240001c0051a12910000d001a003cc00001801c0038004803c00e001c0024026838061f810800e13b6276800900709db13b40048040007000e000822800380071800014001c00380090078c240032080803816102c2000a0280038007880010f137c308c080089000f001c000844000989ef4100024003c008800210f002627bd020009000f0020000843800989ef4400024003c00a800210d002627bd08000920d91894100044c2de85be050001616f42df0280008002200540820058011002a042002c5ae05bd02800162d705ae028000b16b816f80a0005801c00380a0005000e001c0280028004800984010080026004c140007801200240a0003c8bd8d630300014358c6b1830000a0c9603e52000058b5714f0900002c5aa859c48000161928460a40000b52e6a5b814000a297152e605000500090012060001aa5c54b7828001400240048120007a96f52dc05000500090012060001c0048009018000d002400481400090b54005c04200485a9802e00900241f4805f020801216a202f80440090e051c0a001404c57784b702800242bbc577828001215de21440a000904b710a20a000480080012000a010004800901400120026004c14000980130026050004c00700100008214004400a800110a001c00380020853404185e014003c2ff0c3c0440022d00c617821000e680430bc088006ace4185e02400406138012001021a0044007014000a192600540880068c41188208004299fc117b020021acfd02dd010800d002400480a0008801200240a0004400a80150500022005400a840800d002a00381800068df11be200500499f68c4820200240048009a0040111882003c02400784b1195e090003c6578c97009001e004c598a004013001c0040140006a09d409a001404c5950b290280026007000c8012003017c02f8600009a0984130300004d32aa1e8028001c2be949b8024013003a0074009006a93b5274050004c0088afa408001c007000c801200d28f651ec0090070f241e48003004c00e801d002401e007000e0c00014003800700a0007147a28f4003004c62505fe00082262c88591014000b0028822c0020890013001a240004c6f8800f0240024a4b40078120012001e003c030008800d002a11000219df33bb0088026cef59de0104013002618b402200900130c5a041004800e80140900016003c0078030011
        else
          if i < 17 then
            0x179a2f300028098bcb544000280515102a20000a0282f29510000a0140032006460000400140028300002c6538c24010022031a0649804010f0bfc34a02080070c30193c1040034009800e4002026004c008a004013002600410008098013002a801004c05f0ca70820020329c6120082010001e0054880006800e001c300002c0088014060001c0050008818001000220044140007800d001c42000400068010240001c524800a8104013001c0034600006b184001e20080440080015060001000b80170c0001318483e185000070c93196024000346120c2c110002000400098a0000e002a004c48000680110026210003c0070013110002000340068005013001c0bb0208004001104dc104002000a000f080802400500078401012796f1e700050088bad1758100404c5d58807001402226cc008000810e001c0e2c300009801900281040020007000e030001a004c00700140081878005400c00880130026044003400700104002010004400aa004008001c00390008040011002280100200078014001021c00700070480013001e0050004086801c0022110004c00780140010220003c00a000810f003800542800098e061878404004400e00100c000268500625002801329245248040804147a29240110020a4914920402010a785e51a080011001c0038004088001c0038002803800989ef400401ca775e51204001100220044004087801c003800280340098947400401aa765e50a20001100200040004087001c00380028040009801c401001ca755e502100011002a0054004086801c0038002803c009801c401001a005076f900201268aa00340810068014001e00084400088011001401e005400a800a00d0c2c2e7110000702480028800404de498125480001c0360006a20000b00260050208008001c002600480483f2816a404002630b06188410010172c37c4009009000f172002400480d18c300120024324c00a818000d002200440a000909ae17200240048008001502800240050198840800b002a005406000999a22912208004c0078c93008401e0070649910000d00222a401080040011002a05000447030c3c01200220070008060000e0020003800500980140028000844000a8010060001a30f0b718012011187830f00090088c3c28f6004804400a0014028001c1c10007801201100280050140006832b001e004804402a800f002402230bc617801201100280050140007800e001c0a0004d0758c23005002621a04340005012
          else
            if i < 18 then
              0x606aa90012004000d001aa00004400c80190280022006400c82800110020003804080580150022011002c0070010040201600380068c0000f0032005440200402d1002600600401688013003001c1a5c0e300180100252071800c0070010001c0a0003400a000e02020160555ebc1800011001c00340a0008aa9315fa010043c00e001c180001615d5548a20000e002a0070084008001500220420040008801902020260814008000210f049c003c180007000f001e0a0003c007001c4100022005400e2200011001a0065001007801900320a0004c0098011500002600b860c04100131c703804c00005800d001a84000340068b593000016003c008980000b18480034108009800d001a820004400a8c16440001c15cc166830000e187e30fc00900780190032800804000c8019400401e007000e0300013001a0034060008800e001c0c00035eafc7fe2004020f57a3fe900200f7abb1ff0801006c7f78fec002803e3f4c7f9001401b1fde3f9000a010138c30308010070831170c4008035eae47f5200401d1fce3f9000a00e7aaef55800280a2a6954d00014051534bd572004028a9a1eab100201400380038400805801c0022201002dea8c7ea000a0291fa5ea8800a0140b5c27a8600005023d8fca008404c00a801c003002400340088044008022407581400088bfb1574008402c63c8c790024024324c649828000f00220044440005801c0038500004800c801905000240040007884000f00220044500005800d0020280002c00700151400016003400a8801008001c00380108058e3829aa090002c71c14d50180016327864f0012013005c30bc028009000f28f401400400080c3f01800260070008120000e002a0070840006801100224400038007000e18000100c445d504020126938081010100714d329aa030002000a801c020401a007065780c000f28f45354120004001100220a0002ca4914d504800105248a6a80c00087a5ef4bc600009bd297a50001404c008801104800140038008800501300200040021007000f33d8102003c00799ec101001e31a0a69804101334246848140007948b1894008044ca3d0c4a004022630e86580120013001c00386000080010002030000380078c2f0810024324c657884000f001c00544800068cb06916404003c00a0014000a026005017a802200b0028269c01100580140620008802c00a02f600440160034104802200b001a2f38011005800d07ee008802c00682a50044016003400a0c0000b
            else
              0x4c009801201069aad34c04100834d469a60240041a6934d1008401ed339a68805000f0d2801688080080879050e404003c040805a202001c21e4143901000d5550aa9c00280400140028050002c00a0014050001600f15520021008

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Chunk (i/128) >>> (57*(i%128))) &&& 144115188075855871

private def growthGroup5Chunk (i : ℕ) : ℕ :=
  if 21 ≤ i then 0 else
    if i < 10 then
      if i < 5 then
        if i < 2 then
          if i < 1 then
            0x1c483134402005811b001a810002c08c8e214008022acb870f084000b022c387c80200780130020801003c0098c484800024003c70b908000d565233e4a000058013441482000340098c9e4800024ac9867c940000b00268829040006220a19f2500002c00a000d4800020ac886f78a0000c441231a0880006a208001e88000486e60cf2240001eac786e4908000d00920035020007351618788008049a8a80144200024004c6dd20200041b6636c440200200fd00288100038009800f408001487ec678980000d01d403710100068013001e80800290fd8cf13000018003c6c810010091b1e363410080480135620800042800880104080018d42c009202000f6a160049010008350b00248100041a82a1ee4020024003d585100010a1ad033c882000600d119608000430066002b40002140318007a40000c018c003d40000600c6001e9000034063000f500001a879c683110000e018a003d02000621e60184820003d0f28c83410001e35406a2024000a7b4c3290804008b4fc001e900004a1ec8d492020022d3e8007a8000111a8a35101100053da51948402004405d8040400021402e469b204000743ba877100800934f4001c8080048051801848000240288008a40001201403418c00008809f190460000440098caf4200020004c618b00000f4382341088000821c11a06480003c0088c9340800180138649a20000c002602010008060013199080800340098c2a4080018004c611b00001100e4308d40000880131846a000045a720cc8202002287186151001011002601b50400060068001e88000350e28c2a2080018004c672200100c43883320800808bd9219b444000480310caf4200018017864ba00100d438232088200038cd0199e110001d0df8c8320200232080662888000c903e3304440006bd8d197a2040044008800d4080018004c007a00800f00ac003d4000078013001e8020040029800f5000020d380007a0800120026324d0400060013195c8000430009a1b7400201832b465608400100026003d0008060015001e840003000980144200018ab186460840007008a3234800806801318e4800403000980404002018004c63e2001010007c01010008060013187880040400098c72400201af620634881001000743168804004c3cd55788020048009a1af4008014d3650d7a00401218a231481040048c4d189c10200240188c422010012f61c61c880400a7b0c30d04020050013005680200240098c2f4800020f614613080400a
          else
            0x44aa308cc0000880130028840004a4238f9b1100018898863c102000b44b83120a00009225a18466000045ab02baa2400022004c008202000d44b0308cc000080013001e808003512a8c23300001c3e107c1902000b00d200410400078215186e4080034009800f400401a04a4007a08000d6aae0035200006aba01a1650000340098014404001c004c007a00200e6aaa003d200007354d0060810004800c000d4040016ae6861a882000b449430908080060f3f1e7c48000380098dff402001c07d061fa00010b0026892100100881f4187e80004300098c9a404001c07c8641102000e03c0ae4510000701e70032c0000300ef2b8f440001c07bc00c300000b44883c9cc0000881eb190482000400488e054100020890c694101000c448434a081000580131990808003802a81d9440001c07600b1220000e570a3ca481000581d71e4680800495c18f272020018074879220100120026003d00800701ce1c0a40400380098e0f402001c071c62520010120026320900080900131c0a80040480078f07200802206ec6242400012014a308d8000088f161e28101002c04480104200018adc8670888000b1e223c3c4020058f091c1420100400098c2f6000020adc8670890000b001e3bfc80200601a8001e900002c0d28e034020018adb8778850000b1dec3bd040200600131b3a800042d5b58eea0880008f7c0651884000f56d231f0840007b53b001a82000400c58c4a6000022004c6f8a008010031437c54000080189195e840003803ca22a4010022f780762850000c0020003d1000078eb91d5e10200391148c4120040220050007a40000f0026312900400881751a5044000455ad8ca51200018889464b900201000263209010009016f193480800380098c68401001c004c6f8a008011001a37c5400008b533001e88000480a7000f40002200538007a04001002b00041040007ab501d12220003c0ad8d0b2000220ad38652890000e02b433e48000883dcb5694420003c0a60c2a2800018004c008280000d02943320c00006bdca1b8c24000340098c41404001c004c62520001127b8e3718440006800d001ea0000440998c23420001837b872c080400400ae00510100073527001c801002c0948df15000016004c00ca004011025230f120000581231c708040011ee00e3710200080488008204000b0242383c8080022b381a3a210002c08e8e2f2008020387470e040400b566a325c8100058013002a80100415968c41204001600646ffa010004
        else
          if i < 3 then
            0x263c8d0008020013001a800083000980114040008438887008400107c844350410005a2b17c82802004486690cc10400088ac1615220001205d2005102000590c9219020800111582c2748000240ba4008204000b218c43144080024857217c404001000790c22040008d6e8172210000e001a003d400006801305be82000306118c6a1020008004c014208000c03368ab10400060013189480080341018011440001cd6cc007a20000d7c7a42bc802008ac182158220003160bac16202001a004c006a08001005b630dc80800222ab185440400101628c9a404001a079c707a01000f002638e100800780110060810003084c90981020008d6a4007a0001120584380d0080024440001e80200481600e0520200188a8870290100047c74308c800088a2a11948404004642a3e391040012b01883e91000096b4e0409100008b5a402048800045ad3000f4040024b00883891000096b4a040920000835a402049000041ad182b850000228a755ff1002011453a41a09000090015001e840002415a000f400021e0424159240001020c24180a00008359c20b04040031f170da4120001af8b4826090000d209630dc810005443d57e084000341510e9920100188a48824910000d57e23278880006359b187e84000341500c68600001c0a75acca00010a002007e910000780101890880003c14eb5984002014003814e208000d001c3121040006c4360056800404621a802b4000223213c815884000e451e4090840006a28e7c4c48000300be0df14010022004c0cea0010040026312980000202851860a000045143900b50000228a18805a80001100263b9100800200131dc8808001008c8e3f4100022f870802088000d200233c8810005abd81fe4210003c0cc8d0c2010022f8687ac880200f04d630c1002008a2741bca41000380468c3a408001c099c624200200d44e8385c8200073e181946210003a4258c7920100223fb4679102000b884230f10040092bcc1fce44000300070014410001b2129f0a080010f57923f682200058fdb187624000315e38d242100016094012da00011104b03805000088a26e1fa4802004812b0e03400022289b47e8200801144d63f38800087abc01926410002c12800464000222004c616200200f00a238050000880013002a820002c0288e014000222004c008a1000126aee30c10200090013001c8400049abb0c30410002406a800a300001044ceaed4a00006225818906000041ab92bb3280001808686241800010
          else
            if i < 4 then
              0x6a2a8ccd0020050223001a8800029a8aa33040080140e84006a40000a6a2ab2a9002005013b001e90000296558c4828000200e8c007a4000120026003d20000903a1001a900004119491e62010012004c007a08000d0026003901000923271a50420003400900104010012b2888ed108000d05d6003502000748797d16210003c009800f400201c00a0007a4000100028003d2000080013001e801004400981024040020004c617a100010002630dd0800068013001e8008040006800f50000200354007a80001090e6fa284400078013001e800403518c91c52004022004c1ca220000e462a47088040048393072480200381c580104020014004c6dca008004234c468020008511b4234010008281c50ca44400008b2288d90808004462241488200082c88235e202001118811b0208002046b08d588001106c0c003d0020092c84235620008411878dfb20100088c386859200004461a33e49000023605001e80080451860c2f24000080dc401cb00000406e200ad20000200c6070c802001014703704010008004c006a00200e6c0608390040020371068aa000011f4291a71400008d8086521002011234246802040048013001e80800381c0000f480001cd7fc1bfa0400110026325d004007001318828010039afd11922080020004c007a02000f05dc003d2000078373186244000286269183080021e0d9c00a200400e45f233e48040070362001a801003917c8c97201001c45946fe090000900263b5900200922f7001e800202517a90694004024004c0202004006020a457d800004a2f422b4600003daf88ca720010220d5000a210000d58ba44ec42000535f01854440003889b91361008018d7bc007a40001245de3208880006834e193c40100311770c82210001a0d3064f100800c45da3208a000068346001e84000341a5000f410001a0d28007a20000d068c003d200006be651da82800025f3211231800012f9848020a0000945bc36a088000722dd187e4800029af0833d404001c004c00aa008004002600390040020322001e8400031ae7a2cd400201e0034194280001105a80ca18000088312002ac000034191000f40200191148007a20001204d632c102000900131be280080351618ca724000228b0862414000106b9037c5001006b5c50058801004dae2030b40080260c246499004012457c31e4820007be4d1b4824000340628c9e208001c05ac00aa80000d002200390200060011002a810003000c00394040008004c6252001004
            else
              0x264ab4c4440008932a26522002010009846d40010084bac990880080447123290a00005801318628002011b30800f400022411a08fb101000647064c488800048019002c8040018170930f420002611788fb101000618464c4c402006931a26322010018012800f40800120058007a00400608b045f108000304571c1e80200191c193122200024115071c10100062608384840800493031c242040024046000f4080016079c007a01000d0890003d00800680136ca4808003497e92fb120001a0c18006a02000d25f04bdc2080022d141846410002c1d18014400801ab44870290008040026003500080592f025de4040010009801041000228dec65398000110026003d00080892eb25d42002010117000f402000c8de4652140000b001e4b988008058016088480100191bb8d64202000cb418702901000900263819008006beb825be108001168192dd08200084b786e10a0000925b84b6c402008001325b4800402c00980144000416fadc967040080e05d610cd000405800f25a444000240098e0f44000132230963080020b46e44b14800808364e6c9a880002c960914b1400016004c6f8a8000117d623b5884000302eb002a88000381298010420001cb3c96789400006001a065540000701fb1890600003821112ab2080012b3b967694000060026065540000481f9189060000240098c235000012d91db23200201100263b59001009041f001a802003e24512a32200012107494e201000600260055008008c489250640400180098c2f40200208d6893a10100126c78fa988000893639238a4008049b1f0df520040188d788e2900010c01cc003d001006040424ec8004041f52926810002188d5df51100081046aa496c80200602e3229280100301f6be9f2004024d8dc61218000116c6c30dcc0000844867d4060000381f90c2f480002112141f7a8000136c66d8d5400009b6320728800804d6678da820100120fa4006a20000e599a33c080400483c7001a90000381c6117b4010012b32891d880800c6c5c48f084000783e40028820002a240234b40040260f74678900801207b833c480400936290024800804a23facc35000014004d1a2a00201200263129800009362500808080028009800f4008024d5711a2a00201224423e0c8040048013001e80200351a18c23300001c0f38007a020004002600590001088013002480008440da8c494010026004c612210000d240c47042040022334240440400456598d23108001cd8506519400010
      else
        if i < 7 then
          if i < 6 then
            0x55600390040042db02916402000c1c10010401001000f466420200080a8e51e9008001801328f88040031b65947b4020018db28a3d201000c28d451a4a000082da828cc400403d201946340020200b60772204000a480434d9000808a40128c6800404429e8345400021614f415ba00200b0a7838e102000500751906810002d6cf8ef8102001414cc702901000c5b3a515c800807a3fc1a6c80040400e78ee44020014db24018202000a6d8e00c1010005024e001e840002c0bc000f4400016db00007a02000b049c003d0800068178001e8800035b60000f404001adb091fb200401305f28fd500200980131960800042c195800f4080016148c6ff9000111287233e8400085851f19f28400035f7b0e3112000212298769088000d914a507441000748a4283a208003a4519418104001b22889f6084000c6d7a503c810005b6bc28144100029b5d94062040016dae8a01104000a914240ac42000600d5001e900003000a000f480001922749f6888000c47d84f950010098013001ec00002c285850a4002008141c00aa04000a030200390100050501002881000289eb13d410040168f4c611910000a27a64f44401005a3d2184642000289e813ce10040168f44611940000a279a4f2c401005a3d018464800029f773eed2004016004c24724000130026b5b500080984f10728800081827293c1280001401a4237200020909b0003d10000304d7276240200251e0ad67200801613549d792000095aca319080200244ad477e800802c0098c314200014004c269b0000106d1c3b5880200584d1275880800242280010401000d12ac265a0040040994132540000884c80992c000044008000f44000128ef89d390040060026003d10000484c5001e801004026223bb4010020004c701a0001090584380d008004b676270e4010019b3abede200800c004c64ba40000447624dfc8080020010001a88000241fb001040800161280008204000b00268e71020005c497912a801002d1d4137520200080040616220000f892c003d0100090492021880020256a393692000416068800820200046cd63291010009800f1882400202d6a1935e240000c8e846ffa20000926944d40280008239919a8410003d1ca92e5208001e8e4c2412008012001e3129800009047e5a72410003c783133c1010020461099e080800f472233e4808004a37625cc40400411bc1331202002204a0237200020908ea4ab5008008132d26582002010009930f402001e11bdb322040011
          else
            0x80200350010080600001e900003405e000f480001a17fc007a40000c00b6003d200006052a0afcc00003405e000f480001e0ba82ff300000c00b6003d20000705f80afcc00003405e000f500001e17dcad6110000d0026003d0200078013001e8400034009800f4100018004c007a0100110be8003d04000605f2001e8080039b9b959e600002417c0acf20100127ec056444080053f5e2b1a2040029b9848c42010016dcba461900800b6e592308804005b72a9182402002c0098ca4402001c91b5fad900200b6e32fd6c80400595522af2220002d235800f400802417a0aba120000b0026179940000582de1a34404003e27fbf4b2020022004c2eb21000126e1a17412000092e0c19e240400442e885d040100245584aaf841000a2ab8556820800502451898440002caa98c4d1010016b819fa3841000a1846447c4040058c4d7e8e140002e27d80144100014171122ea40000b484a003d4000073f3e2a782040041225953120400220a1863e20200134890b7f504000881c3001a804000df998f681200020fccc6e10a0000f07ce342ca0000605ae2a528000441222000f40200240284a8f12000030026003d080001a442001e80400480098c3f4080018fc8ca8a100010f00260051010009150e2a1a240000e2713f212004024dbc4007a0400127e3f22c8801005858c486c80040402c78c3f4000218163121b200100f486a3d40880008242f7e348400041217bf1a440001e0b20620a02000e059031050400060584485a801002803c8583404001c01e42c1208000c6dc600350040078580001ea00003d2080f48201001653a0a74880800b0afe539480800400130afc8800028a7214e30400214fc556ed0840010211e4270410004242200288100048023000f42000100118007a2000084852536d8000052dd4194e440002d2138cf1400401afc30641104001106140045080006006a0022880003015e0c3a30000149080a65100200b48325318800088039b0a02880003db6e0df52004024903c007300000b48245300804005a40f001c880002c2b20019410001a004c00ca0001081916fc1040008405621894802003c1300c23401001e0564694200800f002651f1002008001328f88100040a5114a00808020151c00aa0100030ac00055008001adbc29364100039b6badbb404001e004ca3e201000d002651f1004006149a29302004041205147c4040024157c64f1001010001e524c802008001328f88004040009947c600001eb6c8a3d1008003
        else
          if i < 8 then
            0xd1c1a3d1000072eb018d050000343470c41440001cdea40082004012048c003d100007379a49ec82000400ad000d4200020de6927aa08001049e8003d01000924f3001e81000480ad000d420002207bc664202000e009630a90200070615001e8400039bcd2caa410002004ec007a400010002600510020092cab1890500003c1d0800d480001e93a0b5d902000d0026006100800924e6190440800362a1801444000251508006a400010002630e90800060013001e80040400d4000f50000205aa065f88200036f340061008009016218e6408000c009800f40040183bcdfcc880010a5d2231e484000606741a1680080341a70d0c2004018de6126820080106f2e003d400008c53f00fe8040049bcabf962010025238dfcb10800126f20003d000808b78f001ea00004526624cd40800180754791a02000d04d430c102000624cc499a80800340098c304080018004c791a02000d03de3321010006804b18548100031265112230000220b4c007a20000e49920ba920000924c818489000048330802b40002140178618a00200c00bc325d00100680130100800803002f0c9740040189318664108000f498a332088000706581ac44004039bc2800f410002419606b1100100f6f08003d08000924c419e2480004525e0cf12800020004c67ca80000e4980004120000524c0002888000280ae800f4100018193067ca10000e497236a08020070013189280004243230cf12008006004c6b1a000109020e003d0400078107001e840003925a8d0b2100018004c6642000109075254e10040038109085e9000040084841548000205814b02080800e6f02115520000916032be22020035bbc01da480002492c4655900800e49603a20804006a4af1948400043dbbd0207401002257c8af8880800d6ef018a110000924ae22e84800044af395e60c00012dddc007a1000126eec003d08000901ea1994400044972795dd140001eddc88fb11000106ed8004500200895de2bba280003caee15db081001a92ac6a0920001104de575180000883030c3ea00003830f0c9340800241870649a8000100b683c8d40000800531926a0000400da95c65000020145c2bf20400100c2c324d8000088078017c808004030a0f23600002216cc2bf21000100b5a324d8000088618017c820004030b8f236000022052c65230000110c22324d08000948cd2b884000445ba6148520002232330ae090001117eecfda0880006bf757ee84200031fb4bf68208001e0654006a000110
          else
            if i < 9 then
              0x76c003d20000700131904800042c0e3000e402001816d4007a08000b2f4e5e98408001a54e001e808004806f0e05300000723f0bd1902000b00263209800001b80c001a804003247d97a02020018004c007a8000030026003d00800181350e04820002d2a603ed404000e8cf4bc9908000b0e02006504000606ff0030820002c37f2f1f4002006004d2a5a0040075e3a32908100038105001a808004000c2f1b4040016004c00a2001003032c003d0080038196001e808001c00c2f174040016004c006a0010035e2a5e08808001869c001e804001d7898cc920400061a70007a0200075e225df8400801a54a1862400041c00980194002006004c00c20010035e1a32908080038105001a80400403790f2620020060520007a20000b026a1bc504000625470142804001d19e976c2100018079c00a20100075e0a3828400801a5461c0a404004037497602002006004c020200400700269515002003975d2eb8200400c0098caf400800e5d64bac08010030d9a5d55002003a537001e800044418306d540400160c1836b202000b6fd2bbe500200386cc1dc88040025bf42ef6400800e1b34ba5a0040070d963b9101000480134a468004030209aeee404001e039c64d300000b058c006108000906c8192a840002c168a52340200189494ba4101000f0026003d010005b7e22e8c440004800980154020020004c00720040126aec30fd0400090013002a8010049bef8c3f4200024065800a300001044cebb94a00006251818906000041bedabb328000189480611980001191e45cb0480006251e1f34408002dbe52ede2400022004c008202000e4a30308cc00008171e2e3a408002dbe406b5420001cdf1c359a10000e6f8c005502000906b21904408003c0f02b91440001e07795c7a20000f48425c3cc0000881eb190484000400488e054200020890c634101000c448431a081000580131990808003c02a81d9440001e07600b1220000f5d9a5c4081000586af19348080049765970f20200181ab06ffa0100120026003d00800786aa1c0a404003c0098e0f402001e004c6f8a004010036a32bd08000702a94a188010044b7f8eaf080801c942c620900101100263129002008869f1a50440004575f8ca51200018941c64b9001010002631a100200700131be28010045bde000f4400024fed0641102000d7f6632788200063fac1a50400804527bbfab20040200c38349a00201006d834a1001007836c1a508008044040800f440001cbac8831110000d
            else
              0x263321010003a5a95f60800044c0098dff402000e96a17d720001130026326901000380130f0c8000448009878640040241b4077220040070f281cb100080486cf1dc8801001c1e5a5a1400800ee0412a920080090f20068500080483cb4aa480040260192fa3100021e62e8c5a080010c316c62d040008600130028802001c3c50019400800e1e2000ca00100904463804800088af9b314610800243bf8cc8404001e62906ca080010b032c332101000780130030800042dc31800f4004024e186014b0000120eea332100800187740ee2a00004c3b995394100024be48c44901000c00261c850040082f903138408002c009877040100201030617a00010f04021cdd01000180bc0edc804000d7c59898202000696403b520200090ed6383d80000605a922f88020041c200014400402496388be28000110ed032bd004004c5902a72408002c0998c3c480001f2478c40881000c923a61e8410005b84d001e808004200c98762000224004c707a010007041a30bd8000078013192a880002c3ab8dec300001ee108653902000b30d4607c4080079869303e208003dc20000f4200025000ca989002011706e003d0010093836922a40004240098e034040006004c00a20040030026004100200180131b3a804000dc18c9142000213244cc1d901000f4aee3818808007a57618f8408003d2ba8e06204001e95d063e101000f30486084201007af682138404000c0098733400401e95cc7849100010002630c5001007a5721c0a40400312b90c822040016bd88c0f901000300261ccd0010082f601c0a408000c0098ee4400402095c4bbe920000f00266089001008254e001e808003d2b5800f402001d1608007a02000b705600b1010005a56b001e804003c009819d40040260a740cea0001130c2e0039100006256a301a400402dc14071f500002295a0007a4000120746005101000583a30028804003000c2f4f404001619f002fa0010030e344a3c8100070157002a808002c38c8c9b202001c071400aa02000b038800550080060363001e80400301b1800f404001608acbf6200201204565fad0010090013192a808002c0098e014020018055c00aa01000c00260035008007255b2fba500003075417d52040016e05c007a2000124ab830f140000801af1890a0000412ac8c2c50000225f28be408100038af6003d00100886ef001e90000300098cc8410001604f800a210000c702230bc80100801a30020840002c009800d44000220574007a20000e
    else
      if i < 15 then
        if i < 12 then
          if i < 11 then
            0x336e66d81080040013102e800803d81799af220002010004072100012001e522480800900e0101c840004181599b0240001e1000407220001201c020391000078013101a804003c00794892004024004c00e201000f335466a020100599a11c4010400213088c2342000209844611a20000f3330665c1010060166001e804003dc7a99952200022004c67ca1000110800187d80000707f3192681000483f90f23404002409bcae328000100102329180000887f01926840004a49e15c42002022dd30a99900101192765704800808bf7681324400035fbac0a22100018fda604c904000f08020035000808024a001e90000301a3000f480001e0928007a40000e068c003d4000078013001e80200443f7000f41000181fb4007a02000e02e6003500008838c832d6c0000483f3996b40080250244cb3880400a811e658c40200538c192724010029c6049382008014e2fe49b900400a717d24d8802005001319488020039236c08c2000214e2c6046100400a185055e444000525e9001e80400482f415742400014004c2f3280000a022c3468804007c5ce80f8401004400987db4200024e2a03eba4000125fea33c480200887d80fae8020048ca4194608080146514ca1840400a048a31308800049553189a20100297f7c0780810012308c88f880400a189b01e028000545ca001e82000282e2245d480001301d0a9e08040104bb854c4810008a4485fd082000443e6800d40080061f30a94a0001104bb4003d00200900342a3c480000d2ec000f40080250190a8a100010f89c4fc848008094063916440040242c625d5400402016312eaa00200f4ba3017d08000825d180be880003c1548c41404001c0aa4620a08000c0b0890b5008005389a001a802003dc4c8010401001e90407a4100800929d053a440400487c029ca401001d2e4001440800240118007a100007008c003d100003a5cc1a02c0000297e78ca72200012972c678a00100d80a632088200088314002284000303de0011440001863fc8c78500009925063c0440008a1b31908400043d0d998eb2000220e2446fa9001012481e0039800004a5c131ce4020025207800e44000121ed000b208000d0026005900008398d78094200041e2da45b340020121eb86e114000090f5a3708a0000487ac001e808000c3d5000f4040016183c007a0100034b721ead00200887aa001e80400303d3801940400061e9800c20100030f34630080200381a51894c0000312d5af7f400022696a97d92000113
          else
            0x8c226be080400741011a822020038009801040040169a50c78110001104d7040100400980138200840004d34940ff20100229a4607f10080104d1c37c5000084000f2912400802c0078e052020010003c6e2100400a001e371080008508906148800043534305c260000102245851200800d7288003d000087081e5704800042a307c0f7400021ce50d3402400012728499fd400008b941001e80400480098c4a4002024e4f000a210001281e66b004000840882002480004346119abd1008014004d84b200010a001c003504000688791894c00002c1438c4a60000100f1800a3000012020a00358000088013001e800803d33740e9200401699ba0739010008002600410080050013002a80400293360e015000010e4d58452020012002699ad010008c0e5611040080440078e012004018e4cd843110000b10c859d8c0000780133532800802a0708ce9102001e06a861e24000100cc23675001005a65f3526408002c4308c3c404002019846cea0100084cba6a4481000440de19d2200803d32d9a892400022e4c00082800011725e005140000802c80028804003132c8c7c2000220e4b442e2004012001ec1d4800085000f81b24000430d3a9a7308400160b20008201000c72590360801008885b29aa804003c08488594800020995c6b190010104cac36a0800807a65434bc410002c1e5800f4000210e4a606a200010b724c004920000939250024a0000440098c494080016004c624a00800800263125004005a650190480004204270dff4000210003c678900800b4c9f034d020009084b28f4800802c0e40f2440200109930d15940000e4c960041002009264a3436440003982d9a13240001e9924423a1000104c92003d000088a64600c48008031322802840040189918031201000c4c8a00a100800600131c0680400320641a10102001e004c40720200100026203901000881af001ea0000420629a08100401e98d8294a00200c4c6a042500100600132952800803061194d9100401c67fccd1110000e106400e580000603c633e4c000031c89262d480001102fd8230810010334867b4408006304433ce5000031c88a628404002302f9821080201033ca38c440100600132952800043000994a94004016004c701a0100084c4438c8c0000780131846a000041c86a621404002502e8cef080200c4c3e676081000419d4339c2040044ce699ce1004022059801ca01000802cc003d040007800f18d040080392b00c68220001c6718ce2020200b
        else
          if i < 13 then
            0x733803fd0200080157184884000200ab8c3742000167004e00082000e4dc26fc90100090136192a810002c0f18c2c404001e9b84df9202000f4dc06fb501000780791934810002c03c8cc840800106f2cde5042000b00260061008007a1b523fe400802d36f0c232000222e6560a0101000811ee31a1001007006018d08400038389b11f4010006018064d210000e11ea54cd01000708f42a66840003936c19f720020229b5ccfb9001010731c00b1000809c63b4dac800404800a800d420001d256609e900401107426ee0804001c13c33445000030dd99bb1120001c004c2902008003435c522881000500136220808000c00980146000018004d88720200030026003580000641382a6240200453670c2f280002104d4dc9902000362046df0110005c1343720408000c009800f4010010e61cdc5901000802246e2580000626cb2a66800803d365000f4040020004ca9ca01000882606df421000708e362004200020dba9b74240001ec3f8db908080034d9233e4a0000630fc36de402000dcc1000d40002149b20db690080030026534d40000508e036d8402000c46d8cf92010006e5ec617900010a11b43120c00005040b185e5000030daf9b5e10100060f286b1240000c11aa003d4000089b582e9a208000e4aa1b5a1800018e5d8da9940000c039467b18000050013001e802000d3620da8400402504ae095082000f001e31f080400185401f0c82000340071b49410001ac398ba6888000d11a232088200071b462e9a220003535f9b452200020233c006a08000d1a5033e4840006c12619d222000360920d94110001a9af8664104000e4d7831f0820007397300308400049cb91b42208001c94707c32010012823e6ce481000880131934c00003935c8e613000022004c6f8a80000c002630b110000600a1194e48000300508e323000018004c625200201272ca0055020009494f365820800400098ea84004006004c791a0200034ab632908100088c4d2c721040020d909b201020010e590126a001012002634a10400060c4d363c104002046430c72040006003c72990100088c5a22cd400009c62c1164a00004e31526a14200024e5487b8100010d8c3a3dc080400726ab19e2400804a30f88b360000251878459300001272a43a1080008746194d42840004a30c1980201001c1dd0006a10000a0026e5390000850013729c8040028450001442000202274006a2000114d3467b088000503749296400042934d9b042000214e52c00aa002011
          else
            if i < 14 then
              0x4e7063d4800088c17e3474208002c1f69cf620400162568e7aa02000f12b200c18000062b711890400402139d9cf420400109cf0904980000b4e74003d40000883fd12b0880003d8d39cf2204001ee7c44ac2020010634a73a480080439ef12ae820002dcf7000e404001e056c80210001104e6c6688800087273529aa400043a0bc41771000220c678a43908000873d00041010008a72e1c0680800413968e052040020003c641102000b06460055010005b9e619044000445cf2895041000100178007a08000f632a31a081000701a5001e808003d2848c68220001c253400a202000e129a00350100070734107484000382ef893c420001c004c6cea0100080026367501000439d5001e8008039cea000f402001c9c78e5c901000f4e3a72e4801007b9d5001e800803dcea000f402001e0cc8791a02000b82d072d0810005811d2e4a4040030009800f40040230588e440c0000c739670cc8008090013002880080383000c9a600001c004c00a201000e001e72b48100089cac39542008045386b17b204000624e8e53101000c4e18c5e48100018939376c400803049c0c4a404002224dc007a02001062ea325c81000709360028808003dce3893448000181e8418f2400010738a3290810008a70a001e8040049ce2000f40400250574e440c000104e12721c9000089c98339c2040045cdeb1654080024e7098b4908000f1262380d04000439c039206000039ce0b167220001ce700e48180000f7376c59102000909281894c0000384940c4a600001ee6e8007a0200127372003d01000939b862be44000384960e034200010e6dce48180000f39186738401008a659334450000418ad9999102001c003ca44900200f4e06003d01000919ac29b22008039cd999a2208002224886f8a08001105ce342d040007851f19f284000384770853410001e23b8429a10000e124237c5080008b1501ea048000200098c974200016c538694110000b06c20d85002007415a20a42200041cd70c372200020e6b061b908001092be4148420008001300308008041cd502e54004024004c625200400e4dea244d01000926f338844008030009800f4020010003ce20900200c002652a50010081c3a3872180003137841502004022c4f8e1b0600008386e5b2c4400058013001c8800030009801840040229bb874d900200c73500071100007b9a8003884000400098f864100016e675373204001205de30dd0400083134382a42000200098d284100016c4c861b908000f
            else
              0x8ce678088008088013001e8008029d308010408001ce980008208000d001e668880100541c926ea40040442908e38410001477c4679120000f4f5a003d00800902fa4da0810003817d26d0410001b0700be3888000a4f50003d00400927a6001e801004a338800f4008024c888e0a881000801bc776880800701ed1c02804002190f9c4010040160e88eeb900200e074066890010058013184680400440068c2350000229e68b7191000104f325b8c9000078034193c410000c0098c3a408000614806ffa00010d484c380d000086ba4b3b98480003d9098c9e24000160154007a00010d4f1e606580000684551926c00000c00980c5402002087a0ee39020003748a30ec8800083a441876480003c437800d40200231994617900010d3b686a78401006a425002880080493c5000f400402405a0020204000b4f1276b5020005801313468040021d1e000f410002506a8c38080800e0d1c003d08000532003b3a400802dd1c31ff400401a1474007a80000a834e767844000424101f3460000344cd9da320040160c18007a00800e00263e19001005c66363f0a000034009800e6000024004c008a004010132630c5020005c1a3223e28000353bc9d8660000191974ebca02000b4eec5214800805a774290a401002e32e1d7140400170678eb6102000b002675ad001001c19d3ad2408002c0099d684004007195c40728000136e6e746580000909853a32808004a32c31e75000019195c40730000123ab87568401001a39c63c48008048ead9d5a10040069d998f120020120026006100008408f5002a808002c49b001840040069d846ff9020012742a003d0000890013001e80100284bd0015400801015cd8ed200200c0298003d00800408c200b0800800dd05801560000249d5c00c21000123a8a7510210001b1d41c0a40080282f18940400402200d0a4590010034eaac74500100606910020804002019185a540080109d50007a0040113a6274c0410001ba0a4ea68008048e969d2c1040006e8253a8a00201274100035010009ba06001e80800493a7a74e4800018e8144b22008003740e9bd10100018013001e80200304ab94d3280002400dd8e12020008002600ad000086496a189a2008030aa91d1c1004016423ce8d88100080026522500100580131c0a8040021cfe9d1320400165548e4e082000b4e8c4e9c80100639fa0038880003e0c34185104002106120c1882000f001e5214808007800f290a400803caa91c291004016423c9b18810008
      else
        if i < 18 then
          if i < 16 then
            0x2610a1200001c22d1ee64100039d7480114800010eba00072400008002600ad2000042832001e80100499558cc82080010eb98006a00011165527b04401005a831193c410003937a1489200401602b0007a0400080026005580000680d4146a80400214180f864080011088cf5e1040008505a668888000880c519264100020f5b1eb50804018a0ac7079002011001e522480100642203d56210003a10d1ea8110001a0230007a0400088436522480080900c5001a880004610c14cd1800020a090a44900800d504652248400068ec43d48104003c44c99a24400022ca48613920000800c60cad100007329022f648000201b60704440001aeb5400e22000110ff230c104000500381860820002807f0c3040800140860618204000a143e0035010004026f0080808002c0cb0c3c4800020a034020204000e50180101040006a80b0020808002d40500144040016a00ccd1104000e4f7c668884000680130020900002000980144400010004ca54a00200a109a010101000989fe0080808004dd4b8df52004016184c008201000805f6005100800432781b8840080440cc81024004024003408128000110026522d020001801361608000434425881d440001a004ca6aa00200d0026c9c501000187351c1e8400020009801c4100020004c00720200130354003d02000701aa001e8200035935b26a20800100c00694208000b4fcc34a0840005800f3cee40004200079e772020010003cf3b10100080026004500800400134fc68000420009a7e34020010003cf3b10001083cdc308c900005a7da3cd24040040009801c440001ae9e920a20100080332004100100909eb0204a000020352001c402001b2614f30080200b8cfe770080008784831256c0000444dc09dc60000229f2cf2a904001174e6003d004007a7cb3caa42000453e5000d401001e004c71c2100011032c003d0200070196001e8200034443a7c6408001c0658008b00000f032c003980000781744f8c82000340cb000f4080014004c4eb20010134e4879388000878196184e800043e0ef900410800170778c38084000b00263e190080069e3c1a18210002dd368011400802478ec686088000b74d800390020093a6b1d084200035d338f70208001c040c007a08000d83aa78788800068704001e8200034477000f40040161a8c007a08000d83a078788800073a633c384100039d311e1b210001a03ec685a08000d646a533840800427b41854420002800799ec2004014780cf00840200a
          else
            if i < 17 then
              0x85587f1840200546e4516aa000038009801c600001aedfc625200800e76fa37c50040073b7c3f8680200394560014500001c004c006a400008002a312908000680151be284000359938c9e20800100314007a0010120158003d08000449ae185224000361519fb41400022eca06162002012185033e84200050c2819a6240002944d8c48300001c09206122200011049030dd200008289a194e600003a14c1fa41010016a25d98d1002012662e381490000428976630400804998b8e052800010004c05f200400a04de7e8d002009bb6237b04400041db29f9f220001aae9064f110000a083c1a71080006bb60001e8008041447000f4004020003c9f5900400a153c7e549000078a9d3f264800034009948b4400026329c6119200008001e7e3c808004288919484020045dae9f8d2004020cc18cea8820003511067b08200050a9a0346802003454c8ca72400010a21ca49220000f510867b081000180101862880002054b0c6822000150a3070f080800d12e07dfd1000040013002080004340098015440001a004c008a20000f0068348882000780343ef2440003453f1f5f2000222003453f280001100260071020001bb4d303a840003845d000f42000072678fb10880003768a4faca000040246001e900000c542800f480001009bcfb0200800b50e62305020007043d1894820002c0df800e4008026a1b853c210000e84f07d50820005c6c18d84801004e361c99c210001f1afe4cd908000d8d811b09040009a8671bd8420002c53b1f4d20080240f1c53ba08000b0bf87d1c80400785f93e8c402003402c000f4200016004c71c2001011032c00390000878a6d18d084000380990704400021a29b464f204000e032c0039000086a724193c410002d2770c2f280001c1558007200010d84b67cc442000742633e5c22000359699062280001f1ad8006a40001014c85224a00007a85628f4400043422b1f294400016004c707a40000f0d1c38e100008701563e5088000219649f18240001600400c0a20000f65927c308800058013001a900003596391fc1010020003c611902001176243c18800088001328f89000049d879f00200401686c0007a00010a7616a11d040009251c001e800042809e8c4a6000024004c694208000d0aac3e19040007814d0c76808000c2ab0f86410002023fc0eb202000375f4977500008608f4007280004340078c822080006ebb800a20080120ae4522880400680131f0c808000c00980d94800006004c007a400003
            else
              0x260039080001c2f840e2200800c626a06c09000110bd0ef4890001185ec81a4400805206b1bd820040280078c23200201424a0007a004012060051ed200007b3a81a48400800d48e0d0b4040022a46c618200200308b6817d800009045b40bcc0000499d19c151100006a45d02d108000b522a815888000542ec6740220002102a95541800006004c00a210000e40a66f642400018013002a82000224e542e8220001aa44d028104000f52247154880006bbf60038810003ddfa801c420001aefd000ca04000f77e60065080006c2e340984400036171204b220001a2c00657a00800d0cfc32bd080006801300328020020493001c402001403ec01ca00100b671a67b440800523852912400803857f9a1240020168e10cf6101000a121c30f100400583ed29124040029df4a9054002016efa5482a00100867083104820005b3831854440002c4a80010402001a08f0008201000f211e33684200043be31960810003ddf08c934020010a3f99bf210000d002631050080043bdf15f2804002147eb37b408001e004c61520100080cf800350400053bd61d08440002947b800f40040250b346b1100401115e4312900400733741cfa4020044436800e401002412f0007a00800d77a82bc5040005088102a48200035de9201820100230b25007100800e859080288040073bc94012402004400980114010010004c00aa00800851d6003d01000821df001e8080040575831a40020202bac5752001010778a32788200083bc418d0440004045580be40100261654007a40001000920ddd4000068013001a804002820980406000010004ca45a0020128e090b00820007c6fe85744400036380c2bc40080271bfe15da00401300262b49002009bb9302fe8008049dc90e01400402216c4a44900201077227f9c801007067b10b6c00004433d889b600002027ac0082080008028e00510400043b8b8568802002ddc50e0540040200e88cd1100200e3fc453644010070c23299e20080421581fa4100401c9b10007a00800f8de00055000087334818f2420003c0098c2c44000227f58d4f080200d002667b10010080ac91590810003c0979fce40002162838a6aa20000f770c324d080007058f187e880002c009947a440001618c4a6aa40000f770a324d080007001328f4900002ddc0a44e40002160610612201000d0c22324d080007000e1f0c82000200098c93402001c004c00720100100b1e30fd2000058251192684000399998c79210001e004c61e2400010
        else
          if i < 19 then
            0x2af1e10800068b8441d4500004a3bc247340040162e1107494000128eeea315001005bc772b14400043c00994d5400401ca694017200010f16fc8391800007001541ca84000345bea0e5600001a0041072220000e0026005180000700130028c00003401f8014400021c2a64018200800e8ec299a900008847604cd4800043e3afa66a400021d1d79335200010d44890d288800068013002a800404c00994924100024004ca49204001200265249100009474d439c840002c5ad20d742000161928460a4000080c9603e52000058b5714f0900002c5aa859c4800016a58c007a0080128662834c840005c33241a8410002e198a0d32400016f0e9a05208000b7876d02d020005bc3a6814880002de1db40b4200016004c0092004008002600490008040013017c80040294af8c494100022a578624a040011002616e9002005295d189288000440098c2f402001e004c617a01000e002630bd008006c734184648000440098015401001a02d0007a00010a0d7e003d0000854732001e8080045e15800f4040022f0a94aa204000e05f417f900080502fa017c80040284ec917b400021a004c2ff200100a05f42ce100200502fa0b74801002859b85ba401001a004c2ff200400a52a30c988000892950864a400044800985ba4002014004c008201000d4158640c4040080013002480400480088c9340800140054649a10000a166a37b0c000053c1b415680400499f3958a220001a0e0c34f204000f863631e4880008c9d1413e210003da99800f4200024004c0ff200010d002607f900008780132a3e804003c009951f402001aa4f99ef204000e00270c5500200989f82912800802c4fc0e054020010004d04a210000d8626cf6088000689f8001c8400021765147a2020006f02e189210000e002621250000878b24411e400402e187b3d2208001e27e0007204000b574851e8801001c30e679e44000344fc000e4200016c244a3d100200393a10c34840001800e1c0682000200098849400021a004ca8fa00200d0026547d001007800f2b10600002a1831b01120001c243858ea08000b0f582c710400040a8e189480100494978c23300001ea4b864b910000e525830fc8008058013001c810000de00b3bf210000607f4cf6101000e002631a10020090013193c80100483290cf94200026194863ca040013002651ed0020090034193c4100021493a926402001ca49005f2400012002600390010090b12186e600002903b147d100401ea48c0072002012
          else
            if i < 20 then
              0x54ae0d4d40000405730020840003844e94d55000022004c007a80000852745249008008293a2924804003848299a25000016108ca49280000b14485249100005aa4e1858880002d5268ca744000162fb0a45a20000b002600e50010058aa717e4800804c0098bf24008026f4d90bd10020107a6a85e48010070aa717e0800804c0098bf04008026f4cd0bc10020107a6485d88010070311291240080440098015400401cf4c452520020108fa03129004007aa4706a680080383ba087e5000022004c007a80000b029c2fa50080090013005c80100281928be84020024f47c69410800117a3c3278820008bd1d1a504800045e870c9e600001e004c63ca020008002a003d080006aa3219266000045e848c934200022062464f300000f7a1032788800093d04193c4400044009800e4400014004c008208000a0026325d0800053d051926840004c17b8c68420001a2f4d0ad200010e17a2837d00008680134572800404c009a9454008026004d4d9a00101303083c910080040013001ca0000342e485ba42000230e08e3b1080010177c324d4000042a0d193ca0000200aa0dff4200020004d2eea004013798c36408040083cc525564020039e6225dd4010026a8290a6100100a528285308020050013005c900004800980be48000242ebd0a3200200d009285190800068bae428a800803809b2145440001ca7e0649a10000e05f2534d008007028b29a681000380e88caf420001af2c400aa0001080026185d00080900130c2c801004800982404002024004c2d6a0040120026003d000809346068be400802c09e8df15000022a798611980001179550ddc801005bca886ec400802d4f0c3744100022a7761b9a04001153b30dc9100008bc9f53a480080402c7022e4004026a3147959002010173c84d0a000070013001a800803430b2133440001c092000a20010137926383d200007085b0020900003453b13eb2002010d13888f980000b141c00352000080222001a880002c3228c245000016a6f1096900800b11a816b500400580fd0028820003c4f5000f40040210d8884a0c0000e425484a46000073c865374808004a1b0a1252004022d104cd1100200b06f60035001005837b043480080461ae1489280001c045908210010125368535520000708d8005c800800c1ba00be400400612c001720020030d0602f9001001a9af4206400800d4d6a1012004006a3d907f9002003032c2271001007a4731e56400803c2ba092040040260041e3ca20000e
            else
              0x18443129800008801329aa800804000994d540200200040a6aa20000e00265355001007801529aa8400034168801941000220b4400ca20001100265355008007829d005c80100205d0800d404001001cda652004008002a003508000689b81846c000045eb40019500001e0b4400ca20000e7acc00410800070a1a0bf288000380098010480001c040061fa20000b7ac60055008008006a0020804003deb10010402001e04146f8a800011170a30a980000588d92912c00002c1378c4a600001630450cca00200e002086651000070c104330800803400aa198420001aa07152fa40000f17ee8628c0000889e20d4280400403d10253402001ca9646152800008

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Chunk (i/128) >>> (57*(i%128))) &&& 144115188075855871

private def growthGroup6Chunk (i : ℕ) : ℕ :=
  if 18 ≤ i then 0 else
    if i < 9 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            0x1e003c0078409013001a0034006b400012041a021800a3008011014c00540081300011041805d8006950001004160828006960000f1a16342c61f803200e1846003c007904401203fe07fc0180c40013002a005400a828800f1be201000fe00031127bfaae495c8023000e0032ae080f7121000e03d4ae355c600b00107bf4ae215c3823000e1894320870288300131e363c6861e0a0801356da00600d0802410b00303b9000c082400b0028004c0e001820140030006400c022400b0028003c00996000120340006400c002410b00320064006803010d00300061119030010d00320065119030010d0032006400a003010d001a00340072060012187e005400a811800e195e32bc657803100f0308004c00a807001403060054009807001402f400380ab810900e1894ad79114005801356b23a9861f812800e001e003c007b002011192e005000a041800f029a055da96818010c56a83a355a9804111002c6004000f0041110029a055da968180111001a00340073008012003000515a58430013001e003c0250430012568e00500a010081121862005000a0484010192e005000a048400f001c0038007200110e4420ad00096884400b001a003400680890120234883c6f880850120258003400a106000b0256003400a106000b6a4000540082300011002a004000a83040040032006400c8208212002a004000a0304004002a004000983040045650acb070d04420130026004400ca4800121bfe37fc6208e0000f002a37c46f880091121846003c00790a0012195e0054007814200c001e003da8ab00801100220044008808110d001e03e4007801110a440403cc079a402010440203c4078a20201100300060061862000a00300060008862000a001a003c6ce980800c001a003c658180800d0028039000c2408010196032c000781a000d001e0048007a01401301b6036c6178320011195e3104620820110f00200040008010111000300034006a30001100220034006a30001143de035406aa300013002a005400a820110f0030006000c01a00110022004400881c001143d687aded48c10013019603290f60e00013019203240630e00014018e03210f40e000130142ac0558000e000f0028005000ab08000c002a005400a821400f001a003400ab08000d1a6830c405b04420101a6430c405b0242011187e005400a810a00e185431c8693844201000203104008060400f0020004000804011100142abd1579846001287ac875404e201201387ae875004c20120130030004400c0070010013202610e9b20000f0030004400c007000f001a021800a28040110114022c042a03000f01140220042a030010010e0218006a84001155d8320d575834000c001a0060006920801200fc01f400c00700100030004403c8070010001a003400690600121906320c641834000c00220044008b80000f185e00540068828011195432a86250c80013002a006000a821800f559aab350dd188000d0026006000a809401400a00140009988000c5582010d0d8841101018d0003c007901400f00200040009060800d007000e10d8068000d186030c0618068000d00220044008868000d
          else
            0x45a608e0007208800445a608e000aa1080040026003800aa180004065c00340433800011065600e5624811400c588eb11800a9840011001c0bac00a81c00130030006000890440140022005400890440141846003c00792100120026004d16581a000d185430c0886043000d001c0038008a41000d58820044189804411200260054009a100112587ab0f1ae30824013187e30fc61f870000e0026031806326000120026004c0098602014195e30fc65780c200f0022004400a01a000458680bf401c900420c0026003c0a7b00400c019e033d15ab04000c0022004417d840501405e60054178819001321b0435c6ce819000c05c8b08c860812200e002200440089808014001a003c658182000d00220b8dada824401100220b89ada844401000220044167070000e00220044008b80000e218043006f88640012002000400080e0000e18d00040620804a013213e3804701816000b213e3804701826000b58263804620821400f0032006400c816000b0032006400c826000b059a006400a821400f05a00b401679880014058c003c00c24200130032006400c862000b0574004015d805800c002a003c0078301013002a005400a80c400f002a003c00785010130022004400780c401300c00180094b0040100022004400980c4014001e005000a10c001457f8afec6188203011001e003c00782030110022004400a80c010f189441746250121013194e003c0079001110002800340070d0000a0542044800ab01000e57dcafb5f15960000f57d6afa9f15148000d001e003400682c0013001e003400681c00130028005000a02c00110028005000a01c00110028005000a03800110028005000a0340011001a00340078380013001a003c009a802013001e0034009b002012185e003400688140111be2308c61184c00120026004c00980c010c002600500069c000140026004c00980c010b0030006000c01c000b00303b9000c102020b04f6006400c203000d0026006400ca0410040026006000c20410046b0609dc13b2c0000d0026004c00700310130030006113f80d00041878385c6f280b00111a1632c07c3048200d18f23e18658044200e1fecaf595ea00c40111c0c3fe013600b001200220044009803201418f809a47fa80b00121878385c6f2807001104c4098400880c800400220044008838000d016e02d0007864000c047608e8007868000c048802a0006a03000d04860908006a03000e1f3a30f00088a04011185830b112c18200111f3a30f000892040111862005000a060801300280050008a8080131f4030b000714040101f4030b00070c040101f3a30f00070a040111f3a30f00071204011001c30c0007108200d1894312912c0c10010001c0038618128000d6ac408d4119a6000126ac408d0119aa00011001e003c1110c10010001c0038007128000d002000400082c00010001c0044007108200d001c30c0007028200d5756089c61800a200d00260890007208200d0028004400888c00100028004400890c001044a6086001c04c00105748ae8c63c84180121a16342c6858409012002800501098310012001a00340068340011001a003c006ac00013
        else
          if i < 3 then
            0x261c380c701824400b2612380c701844400b00cc8dfc21a822400d01f08df821a842400d186230c46189c000100880443821f80580091960b4051ba803010d001e30fc964810180e001c005400a800310f185e342c217040900e001c10a861e0802111002a006800d80c0214001c0038006840211246d40039b2400c10130848004c007200900e002c0058009831001459d4308c8be1022012001c003820f0c008040378d90c00a008500f0028005000a30200110028005000a09100110032006400ca80100b03ca103c00981101141846308c1071600012186230c46188c0201024e049fc93f02011111862005000a040211024e049cc9390201111187e005400a810110e1862005000a0401110002c0034006918001107e600401d01a0000e07ce00501d01c0000e002400488a180a80091f0c492c9258e0000e001c00380068602012002c0e5400900281092286450c8a1860800900240048009060800e00240058009300400a186e0f981f2890800e002c0048008000e014002c005800b070001400800101f4d00c80092286450c8a1884800900220044008862000a194e329091a0c10010189030bc8288a100111894b3086f89004112001e003c00780c01136c46004800926000130024004800901c0014002400341eb8c10010002400341eb8a100110024004800900c010a001e003c00781c0014184e48cc613808110d001a003400680c0112468e02dc11d84c00107d2c489891284c0010001e003c007800c21246808cfd19f0e000134676484565c010a01307800f00006810901307760eec006810901300220ee0008824800e001a0034006808110d07680ed0008812201323ee0ecc1d908c001323e60e781d710c0012594c327965390a0012185e003800688440111862003d64f8a04011001e30bd64e060201200220044008864000e001c0038007068000d194800340068c02010194832906521c000101948003d64b8604012185e00440068884011001e003c0092210013001e0038007a01801358f600541c2810a00e001c0038007012800e184600400079018012189446506240068013189446286240068013001c0038007012400e1890312062411800111948329065209800100028005000a11800110020004000809800102322464461e184001118944628624006401306cc0d941b201c0013001e04a4007a0220120252003c007a102012189431a06250058013002232bc657800310f002830b06160104810229445208a40104811195e0044657800190f045c0d4c00a810900d0028005000a304000f069e003c64d044200f05b2003c791824200e069a003c63e0142011068eb154658010110d0696b150658008110d0696b14c658020110d00300d24008840110d00300c9c008820110d00300194008810110d00300d20008808110d04c40988131200c01388c4006000c200c013068eb148658040110d001a00440069120012002a004c008220200f002a004000aa104010001a0044006922001200200054008220200f0026003800a809100400260054007011100406760cec00c01c00130030006000c00a10040030006000c0121004002800510e0014100e
          else
            0x28f830dca3e0d0000e002a003400a89100030038007000e3010003002a003400a89100080026db402a8a0110130026db3c2aaa01101300260050006ac0001000260050006ac0000e28f8154c2a9002210e007a00600f982600080a9415242a4068000c085c00342a01100112074000342a011020120a6214c5b64030010d0032006400c982000b017a02f5b63030010b00220044008982000d001e069c71c0150010002a004c168030801401180518008a06000b002600401680308014185e00340068802111002a005400a820500f5b220044295806010b0a4c51046178148012003000606161060010002230b0008906001000300060657906000f002232bc008906000f185e003400688180111846003c007901801227f44fe49fc008501318f8003d6c0806401119f20034006881800f001e004c009801c01427844f8c9f1001c0136d62dac01b50061004002a005800b068000f002c003800b070000e001e005800b1004804002c005800b2280013002c005800b250001347ac14142822500013002a005400aa50000a002a005400a250000a47aa140c2812280013001c0038007228000a001c0038008228000a00b4003c007a06000a09fe1400009014100a09f80dbc00900a100a09fe13f8009044100a09f813f4009022100a09f813f0007052000a09f613ec00a82c000a255a45288a48006811225645288ac80068102624452876b00068131948003400688280101890003c007904801101cc0040006aa0000a032c0050007b40000a0024004827404018090024da5827700190040020005826f840110a00240040008000490a002000400080004a0a002400488a194080090028004000a0c20010002c0058009820c006002c0058007820c00606d411a4105820c006001e45640078018109002c005800b1804004002c005800b1030009002c005800b200110a00648ee0019200900903da0034053301001201bc003c0532810013002a005400a8a8000f002a005400a928000f002a005400a988000f001c0058008020300e002000400081a0000e6cfad9f5b3e820210e002a005401682c000a476c0048009030800e097c12f425ea28000a002400480092001109002a005400a9a0000f05f4005425a040901419f212c4620868000f0028005000a2020112001e003c00a04030120028005000a1900011001c005400803800111c5e00340078900211094e4e1825303800110948006400c841020f094609bc1378101811094409bc137840180f08ec11d8243854000b002c004c0098030804002000401fa8500814093e127c1fa8502014187838cc00b01102115a8cfb491d201208130036005800b08102110920124000b01208130036006c246302000408be005800b004480b0032006400cb00400b001a45f000c805020926684ccc887180400b188231046209a0000f1c2e385c701980020b1c2e385c701830020b002c0058234b100006263a312022e06100130028005800b02180060020005800b041800608c6118db2e060400d002c005800cb01000600220044232b00100b08c8119022430040060032006400cb04000b194e4c7422e061001303941164009860400b
      else
        if i < 6 then
          if i < 5 then
            0x5c82b900ae504201135c7eb8f8ae485001135c7ab8f0ae404801130a2c16b428b1040111004c185c0f790201110c2a185830a9100111040618502cf9080111002a003400a912000e001a0034306b002003002a01f817481a0003002a003400a918000c0030004c00700e000f00220054009816000e002a005400980a010d001c0038009814010c002a005400a980200d001c0038007180200c0026006000c01a00100022004c00881c00100026006000701a000d0c0a1815242950000d05d20ba5242148000c48fe0310062100501448fc17f42fe9005014001a004400c1005014002a0054649990000d001c0038791988000c001c320c00702c000c00300061b9c80a0108001a003c00c11100122b425680acf8015012001e003c00788050132b385658aca800d0121e483c90aca050800b1bfe37fcac8028800b8a0cdcc9b98800d012002000382f6b20000e002800542f6340000f189430bc0068500113001c003c0080380012189432900068280113002a0050007858001219f231280068500113001e003800806800121a16312800682801131be230bc00785020121be23290007828201219f237c40078502012001e00500068500113001e00400068280113002a003c0068500113001c003c006828011318480054008021100e5c30308c007901800e18480040008021100e192e325c64b9c0000f184830906121a0000e002a005400a9c0000f001c00380071a0000e1a1637c40078282012192e004000a048400f001e16780080282012002a003c00a0700012001c31a000a8380012001c00386940580012189000380080680012192e005000a060400f002a005000a858000b001e005400a960000b001e005000a130000b001e0b3005290500100bbc177400c830800e0bb6176800c8188010002a0038008030100e00200040008010900e00240048009030010a001c0038007030200a7e840054008070000e001c00386178302011001c00602ac80a20110020004000c190000348a20074007022010f002a005400c1a00003489e007400c028010f001c003800aa60000f0060003ca450c8000c187e342c0068c8000c2a4e548c6f88401112002a006000720a00130030006000c048010c186232900078d0001089d216a02d3a0a001189d016a02d3a0a0011487a0491220204010c487e049121f204010e0020006000c2c000100020006000c2c0001300300060009922000e001c0038009928000c0b3e006000810900100030003865800a010d0022004400888a000d0b2830c061d00a010d001e003c00a80a01125bd8003818c008210c002800502c700a0112001a00342c700a01110028003521b8c40013002800352170c400130026003400a2c000137e36b79d6f302a000f001e14a8294870001200300054008220100f6dc8db8800a280800f0030006000c208200c0030006000c028200c0030006000c088200c00240048007300010c002a004400a806200f00200044008006201000300061b6e80700080030006000c304000c001e003ca2280c200b00200040008340001000220044008888400d001c30c0007028400d5b8430b16e080540100038007000e0218003
          else
            0x2e6230b000a8c080102e5c30f000a8a080112e5c30f000a9208011002a30fc00a910100e002a005461f930000e1894312928c0c100106f9808d435e26000126f9808d035e2a00011002a005400a930000e001e003c1558c10010002a003800a910100e002a30fc00a830100e5dbe16ec61f812100e002605a800aa10100e00321ad800c809100f00301ad000c00a100f0020004000804021107fa8bb6176b823000f0032bb281cd921000f060abb5576a01300107fa2bb41767823000f187e005400a811400e195e32bc657803200f0d4200380ab810600e1894bb09285005401356b23a9861f812400e001e003c007b001011192e005000a041400f001e003c007884200c00300060008a0600130030004527e807001401200241bda806801306940d29bda80680130026004c00c0070003001e003c0081002110002a005061605020106f62022c00aa10101202d01a5c00c02900136f5e0908007208401202d005a000c05100136f56049c00a24010126f58022000822040120d2e058c00c051001302d0058c00c0290013002a1a4400a070000e002a004000a870000e0022004400805800102da81a0834088600132da203d411b10600120030006000c046000e187e1a08340886001318481a083409060012001e003c006a90000e0020003c007816000e001e003c006a9000100030006000c016000e5d3c32795d49030012194800340068c010101948003d74c0604012185e006000688440110030006000c004210c00220044008864000c0030004400a806800f0030006000c0a4000c0030004400a006801144140060008846001349a8011c1fea300013008e011d269b20000f1948329c03f88900130030004400c00680030030006000c00680030030006000c094000c5d0aba21fc780640130cd0199d2670070013021409980d500700140cc8199526580700130068b9f973e8680012185e0040006884801100fc197800c0070010185e005400688480112c9a59306160068010001c0038007068000c002a005400a870000c0cac19540ea01c0012497a003800aa1800130022005400a804210f187e34a07c3014400e00220044008808500d187e34a07c3014100e001c30c0007018800d001a003c006a80101300220044008a08800d00220044008888800d001e0034007b001012001c005400a808210f0028004400882c00070020004400884c00070066049c00a3001010001e004c00a340001018600038007008900d0022003c7c3104010e002200507c3044010e00220038007080210e00220038007040210e00220038007200210e00220038007100210e00220038007004210e002200347c3084010e189031206241a00011002000400081c000100026004c0098a100140c28926524d214000e010e0085bb1816000e0c4e925924aa14000e00961899bb1016000e002200440081600014002200340089c000146ec0188c311214000e00220044009960000c001a0044008894000c5c90b91cae68242012570ab918ae602220125c74b914ae383020120c3c014c30e884201003ae0a2006a88220100c22187030909020100c3616d030d08820105c86b908ae58440113
        else
          if i < 7 then
            0x32006400ca5000030ede004c3b780070135f1e325c78c040810f03cc0150245003401100285d4800680211100028443800680111100020005400a8d00010002000400a188840131948005400a0d00010002a005000c05100030092083000685010032a72005400a1500010002000400080032013194e003c00790300100030004000c1030010002a005400ab40000f003200640081030010002a005400a841800f4468325d7bf1c0000f1dc83b90772182000b192e005000a042800f002a005400a842800f003a00740080038009002e006400c043001200281d306250070013002831283a580700132292006400c0830011002e003400980b0014002e004c00680b00141890003c00798020111aca1d0c6250070013002000400080230009008054e400688101130026004c00e803201100201cf000800340030e7600400080034003002800400083800003008054e400688201135ecc60a17b300070110028005000a043000f00280034006883000f0030005400c022010b0032005400c821010c001e004dc153020003001c00380070d0000e3024bd5d7ac0042113002e005dc13b02000b002e005c00bb040007002838046f880421121c0a5d9400a0c2000b0032006400c819000700280050007a01100c00280050007a02100b0e381c700160c400130e349588bf980a800f0e329584bf8009800f5704bd2c61f811800e58eabd2861f812800e5e8ebd19ff9803201203aa1c4c007012800e045608ac009803201103901c48007011800e5e84380461f811800e0026003e2beb002011187e005400a812800e001a00352ad01a001356da00600d0802110b0026004c00c9402012037600cc0d894020122f725ee461e18020110340006400c002110b001c31286250130013001e3090083802900e001e30902ee001900e001c00340068006112001c004c0098006114001c003c0078006113001c004c00981030141c0a00500080a2000b19041bc179280241070dec37c46f8800e0125e20bc3d0e480301072ed01c0179100141072f241c017908024107185e312032409400135e20bc3d2a480301071c0a1bc178500141070c7e1ba129f8030109001e0c1800b8820111001e0b2000b8810111001a0034af1804c007001a00348be00490094a76dfd9bfa802500b4a761b8436f100500b4a76dfd9bfa801500c4a761b8436f100500c0dc4005c00b90011090dbe005800b1004107001e07700ed9030011002c1b7036d80340070340005c0d00007013001a006400680070146fde006400c20300120026005c00980070130dae005836c00340070dae005836280340074a68bbed77e002500b08761b4400b00380070d981b2c0dc00380090da0005821d80190090d9e005836700290091dc83b90ba4981000c4a5a1b29296011100c4a560bf1295011100c0030006005d182000b4a4e0161293012100b5dd830c40078450010001e003c00ca030013001e0060007a03001305161afc007870000c0d820908006a03000e0d82022c006a03000f2e5c30f00070a08011185830b128c18200112e5c30f000712080111862005000a06400130028005000728400132e6230b000a9408010
          else
            if i < 8 then
              0x2a005400a980010d001c0038007180010c011e023d2fa8b0000d05d20ba52fa0a8000c010e006000888a00100122006000c09400100042006000708a00100fde004400709400104be4031006210120144be217f42fe9012014001a004400c101201400300061c6500a1003001a003c00c110801232dc65b4cb60016012001e003c007881201322e845d0cb505080091aca3594cb302880097189174dc61801a012002000383f3320000e002800543bbb40000f2b2c5670aca801a012189430bc006850101318943290006828101319f2312800685010131a16312800682810131be230bc00785001121be23290007828011219f237c40078500112001e00500068501013001e00400068281013002a003c0068501013001c003c006828101318480054008020a00e6002308c007900c00e18480040008020a00e1a1637c40078280112192e004000a049000f001e16780080280112192e005000a061000f002a005000a858000a001e005400a960000a001e005000a130000a001e1f880529048010192e005000a049000f0bbc1f8000b030800e0a7e176800b0188010002a0038008030200e00200040008010600e001c0038007030100a001c00381070301012001c006034d00a10112a4e548c6f884021120b3e006000810840100f6230c061d00a010d5bd8003818c008110c002800503e280a0112001a00343e280a01117e36bf717ed82a000f00300054008220200f5fb0bf641a28a0800f0030006000c028100c0030006000c088100c002a004400a806100f002000440080061010002a00543dd180010a001a004462500920130024004c00980920140030006000c184000c001a00606250092013001e003cc7500c100900220044008889000d001c30c0007029000d00200041c450038009002a0055c450038009001a0035c45003800900280051c450038009002606c43829030003710ce2200d8803011300260064009801a0140026004c0d8803201300260060009802a01422924524c6980340110020007400e8070007002c003c00790c0007001e005800b20c00070f40004009b07000120092012400a8b00011001a1e803cf8d000100f3c005002f0e0000f002c005c0078405013002a00403ce2808010002a00343cda208012002c005c008000c112002c005c00a800c111002c005c006800c110002c005c00a000c10f001e003dc3ab008009001e003c007a0021135f68bece01c00301135f62bebe01b80301131be2beb57d600821125f56beaa01b001900900261b3000c80290035f52be9a01a80290090d9e1e4dc36801c00700261b3000c802c0030da01e49c35802c00700261b2c00c801c00300261b2c00c80190030f18017c00688a00112c1c44388be0089009002c0064009808c0070f0a1e112cb003011002ba003c008000a11100205e886f8808a012001e003c007a0090134b26004000802300090e0c1de911f80320130020004c0ef802601400320064009803800970bae171c2d8830013002000400098034014003a062400c8058012003a062400c0068012003a062400c80580130020004c0ee8016014192e3104620843000f70ace159c2a8038010
            else
              0x20004c009a60000f0038004800a801810f0024004800a880810f821ec30185f901201210146c401bb9012012002a0054006801210a36186c30d859802011002000340068a0800f002a007000a830201200202018094830200b0038007000a880810f00382018405021010f35f66becd7e14020120020005000a060800f002400480090c0010f6154c2a86f880c0108001e003c446830400a002400480090340014002a005400a820a00f019c033800a300800d019c0338006b00800e0026003dca03004011110e004000a820a00f1846003c00794100120022004400880c010a0204c27125780290130022004400880c400a4cf021f443d821200f4cea99d1c9c308000b4cea99d1c9c3080008002800540080b0001110ea21d000990840146122310401c820600f00320071c9a001210a0026003c00e30200110c162194d4e11200121b3ac20982a901010c1b3ac1fd826900210c0030006000c01a0010001c005400a01a00113344668a06d870000e0030006000c018011060e23104a6a825000f34c6671cd310045013003820a842900b00080026004c00998200140024004800a83020140026004c00a98400140024004842830080080024004825d300800b60ccc1a0d28804a00b002031a00068e00008002031a00068e0000b8c0420fc421100300b0020005000c860010c8bfe20fc0d61011008107a003c6f890110120cf898e807724200100cf898e4077222001108e2003531c34000100026007000ca0120130020005000e060010c106c003c6f890030120038007000e260000b0038007000e0e0000b0038007000e160000b1b3a67eccfd1c0000c33f2c129824921000c0030006000c380000c0038003c007821201300260034006a01200c0026003c007a01200c036a9895312201200c0224003c007881200c001e534c6ff81120108bea208040f9012011003200642ba8310008003200644038290008001e003d81b008a00f0032006400c818010b001e003c00781801130038007000e0180108102c007000c84120121022007000c84120120038c0a530a8a1000f0032c0c530c8a0200f71fe986040a9500012102c007000c881201171f4985c40a960001271f0004c358140201271f6004c35814100120032204c409060200f1022007000c88120110038c0a530a861000f00382028406061000f604e9850620821200f8156c09181193000121bfe37fca5483100080028005000a1a000110026004c0099404014048c091dc77016000e0b68980d302214000e011a1839c76816000e0fec98012ffa14000e002200500088e00014001e00440089a0001471d6188c311214000e0022004c0088e0000c001e0044008914000c603ab91cae682401126038b918ae602201126032b914ae383001120fe6014c30e88401100fe40a2006a88201100fe0187030909001100fe216d030d08801105c86b908ae584410135c82b900ae504210135c7eb8f8ae485010135c7ab8f0ae404810130a2c16b428b1041011004c185c0f790210110c2a185830a9101011040618502cf9081011001a0034306b000107002a01f817481a0007002a005400980a100d001c0038009814100c
    else
      if i < 13 then
        if i < 11 then
          if i < 10 then
            0x2a017802f101200c001e004c02f300200b001e004c02f301000811d8c61c61f911000e0030189c00a18080110030006000c0c20013002800340068828011630830bc007880a011630230fd38a010600e11f8202449f8812011395cc60061f910400e62fe9c4461f811400e03da30bd388002a01182c09c3d387101201262f024cce4f84140130a8015002a00a200110020004000c0a200111846003c0079002112001c0038007030400e0038006400e046000b003224b58b50490008003224b58b0051000800320064a6a94100080038007000e02600080038006400e026000b125e004c00e00c0113001e004c0621240014125e004c00e01401130038007000e011200e0032007000c811200e003224b58b0031000800320064a6a92100080038007000e0460008001c24a8009815000818900034e3f02041131846003c00792040120028004c009838000b4e002490491898001182b6c5518a98980011185e00380068842011186e0054e348184011001e0038007a042013001c325ca350184011003030c400a0c080100b58006048a08a00080028005000a001600e0038007000e00b0008001e2434653810a01000260050484a8400130026003448424400130374003c042a20800f06f8003c042a1080104dd0037c2c5a0600130072312801c80a40131846534ca69930001200260214008220200f001a003400e00241140020004000e0190008001c0038007011400e6258160d371026000f11fc052a0a18c20013029423f60a198200110032006400c80980080020005000a870000c0028003400a8d0000c11f430fc47c912000e624430fd890810600e56b2c48061f812400e623cc47461f812400e003000600099820010003000600099820011001a003c0099801014002023c80068c20010029e008c0098061014186230c40078424010001a004800a104101411d823b0dd28c200130030004c00c0b000130030004c00c0d0001319f2003c0078e0000f001e003c007860800c002000602a78281014002000603d08481014370e5214cd10a10013002a005400a03100080030006000a031000836d46da8db4980400a001a003c00a180200a0028005000a182000a003800340079024014189066886178c0101318466688cd1142001233d8003c6179401012002a00406f8830801218f8005000a041010c002a004061e032001136a854dd877100210a4d84c3a587400a100d00302348006b0001120030006000c00c010c00300061cb8860201318943128641884010c0030006135e86020130020005000a0428010824634a064f101201200300061cb606100121be237c4791908010c1990003800a838000c1990c36461f910800e05a817cc0168a100141be230b12ad8a100131d50003800a838000c61a601012ad802a01300200040008061000c001c0038409068000c822ac319862881201372c223184632600013001a230046280320148c5318a2314260001300380070009880810f8c4f189a313260001300240070009880810f00240064657900810f001e2300462803201400240070657900810f1894698cd8b0112013001e007000e018200a002a00540080620008
          else
            0x32e95000cb80000800200040008040a010002000400080418010001e00e401c805200e086810d1d28b100010002200444d50c0200f086810d1d27320000f002200450edb800011002200444d50c0201013661a704d8b20000f4f289e4c4d9320000f001e003c0078c0010d3b94c844658101010d0020003c008320000f0084004400a081101135d231280088061013187830bc0068050111001e0054649840210d001e0040615040210d196076f0edd801a00d1348005062500610130020004000e070000a001c0038007188000a002000507c3060800e001c0038007068000a001c0038009060010e1340003c15c804210b28f476a4657801a00f3b48c7e8ed0000a10e13383e188bd900810e0020004000704280101f0c0c3c8bd800a10e132826540098045014001a0034073180010b3b10761cec38025013002621fc455a0c0003002000540080d00010002a005400a8e0000f002619f8040a0050083afa759ceb380250130038007000c051000c0038006000c202100b0038007000c0a1000c0038006000c202400b002619f8040a00500b002a00540098a20013002a00540098a10013002000400098520013002a005400985100130032006413f8510008003200641418a1000808b6e8882d5a0c000b126c262800c3040010057225b1d1020c000b0bec262400c308000f126ce8784c420c000b001e006000c30400100bec20e1d0e20c000b001e006000c308000f130600504c2060100f63c2308d8f0020a01312fe00504c0060100f002a535400782180080028007000a821100f4ec00af44bd8a0200c001e003c00c320000b12ec007000aa1001137424e8453af80620030030007000c012200b003200642b0300200c0ad415a84b980c80030038007000e01300080026004c00988050141882522c020001300f002a75318ec1006012002a004000a908200a002a0070008023000f002000540bc021100f001a181400a80121120ad4004c009a030008001e181400a80121130030006008518020141894068c2b984050130038004045d821100f0030006000c070000b18823104007861000f001e006400e01120134e8e9d20e8a08240130032004c00c89200140db6003400c0120113002a0055331062000b002a005400818010080020004000a020600b0d7200e401c821200c06b000e401c811200c001e3b906208112010001e3104a4281120101862383ca458112010635e256c008022100f00320070445001210c1878c6b81d008300110028007000c881201139e2312062404060130030006000c2100113001e004c00c308000b1018007000c821201412ac25520bc801210e10b8004000784081100038007000e00910081018007000c841201400300060008110200e00300060007240200e001c367464d031000c0030006000c2100110003000640068c0200c003000700068c1000c632ac65cde200a400f632672f061f812400e632472ec61f812400e82e8c6458c8011200e8c96e775ceea0120130a7c05a800aa10400e8c98e76dced20120134e569c8139520300084e529c89394202200b00262528007210400e001c017802f101200c002a017802f201200c
        else
          if i < 12 then
            0x1e004400890c00080038007000e02c00080d221a4541080e0014186230c46188412010503ceb45d68021201111f91aa800c8114014145200723578106014503aeb39d66841201011f91aa000c81140141452007235581060140020005140e064000e0020005140d868000d503215d82bb2600008503024f849f260000b0020006400e02120110032006433e00c010a0028006400e0412010001a003540c00c200a0038007033e00c010a00200050482864000e00200050482868000d503221a84350e00008503024f849f0e0000b502e004c0098212012502e004c00984120120026007000c805200a003800700081c000100026a05400982c00110026a05400984c001013bc277851186200140028007000c841201022f645ec612180800e8d44eac9d5702120110026007000e380000d8d42eac5d568212011754ceac9d5882c0011003819f033e0442010003819f033e0482010755eeab9d5682c00110cf819f04c080c4014003219f033e0450010003219f033e04900108d42ea9dd558412010003219f033e02900110026007000e380000e754ceaa1d5384c0010003819f033e0242011003819f033e02820110cf819f050e80c4014841cca1d94310c0012650aca11404862000b002400640088124014002200441de984000e186230c46189402010753eea7937880c200a00380070008864000e00380070007068000d0026003c00981120130026004c0078112013002000400080412010141c18c415c860200b4fec08cc506a0120130f441e8c15c86100080022003808100c101200220038a4580c01120020003800884c0010002200440088d0000875142820504a04401375142820503a0840130038007000e8d0001404c400441122140003003a0038009801210d00262810008201200d13e400381122180003129009884f902c001313fc27f93f70c020140020004400e000e0030072547c4fd01120131a50c9c0a6a809201013f627e93f4001210e0038004043e001210e185e003400688810110038007000e0210108185e00340068841011002627c13f12010108002608913f0a01010800269f813efa01010801f60038112308000d0022003808100d00100f980e0c03500d000a00260ea40cf00130140a8ec9804f6029000d0032004400f02011140022003800800c0112002427a0009110010b0024277c009210010b13ca21b4134831000813c427840fb03100080032006400c81140080038007000e002410864a638e061789020113ca431a06b1900810f110e221c024b04000e02e805d0024b08000d001c003400a049000d0022004419fb04000e001c003819fb08000d1862005000a04810101860003cf18109000d1860003cf17905000e002200400080c010101862005000a0441010001ec8fc703005800e0026004c00980c1014001e003c00780c10131c023804700814200b1c023804700818200b0026004000c818200d0026004000c814200e137c37c46f8820111200220038007040810e74b89e913d1901200e0020007000c8412010034a9e893d0901200e74aa26dc4bf914000e74a807884c1914000e136ce95dd2b101200e0038e95400e380000b
          else
            0x2dc6cbd861f811200e002616e2364a084013003a007543d8144013002616e236420840130026004c0098c00114002a004400a809200d0038007000a8c0010d303a7dd4c0e809200d001e34a0007805200e003a2a2400e8106014003a007400a8c0800b186e003cfb80290008002800440088540012001c52a400701c0008001a0044008894001100727cec69402240131444005000a0540003002a324c00a891000d002a003c00c918000d139202f861180241131846003c007920011200260890020a01800d00260890152201800f001e003c0079200112185e381870308880110388004839000a1013148ca1741de01c000b00260a1c00ca005013038800480a300a1013002400480070c0800e002400480aa0c01014002438180079088011110c004400a010810d002a0044008814400a14e6004453800c200b11f823f1d97814200b002a29c8538018200b001a003400712001120032212c00c81c0014001a003400e1200112001c7d2400701c001265be30bc71c080301165be30bc702880301106d80db0537918000d00c60f4003190c000f14d40034534840501300220044008814400a18947cf0f9d800d01318947ce4f9c800d0130026004c009800d014002a005400a030200b001e0035cc1184000e0026004c00a0310014001a0034f98005200e29aa003cf96081200e0020004400e02c000b01cc005033e0e0000f14c4004018c84500080020006400702c00081be27c9cf93000d012001a7c90006809200d001a7c88006809200d002a005400a838000b04b80970007b0800080028005052e081200e1846003c007902801218587c1cf838112010001a00340089100112658a7c1400794001123e067c086250a00113185e0034006890011128f630c0618004210e1be27bdc4e88081112001e6b286b1018010a00240048007060800e002421b40078041113001e6b246b1014010a1be27bdc2e78044112186030c064f188000d001c34a195f888200d00220044008988000d00220038138108200d1c7038e062500051133dd234a061b805200e8478caf995e808500f8476caf195d8085010047c0038524908010d1882004000802a000f480ca1001b2038000d002a0054007038000d001e00b4016930000d002a06100071018014002800340070c80013058a003c00a009200d00262918522804500f0026291052180450100632004c089104010e0026003c007a00a00c001eebcc0071030003001e0044008930000e0020005541d831000e002a005400c031000e001c003800a0c800143dc67b846f8842401200220044008830800c00280040008040810d0028005400a840810d0020005451d838000d001a8a5941a04c000800220044008832001400220044007032001400220039abc00d00030030004400c009200d001eeb91d71810a00c0022007000e011200d002200440088c40008001e0044007910800c145e2074613808a00d2924327994d80d00080038007000e04021100038007000e34000100022007000e009200d00380070007308000d002000700080408110145e20748bd804a00e001aca6400682081115048a094694004a00e65287a846178a00111
      else
        if i < 15 then
          if i < 14 then
            0x29a6534c1bb860201266ec8068578009401307a00a78049814800e00220044009014800e149e2bba0e7814800e001a004400a894000a4026805100981c000a04c82bb416a81c000a0024004947881600137796ef294778148008002400494780160014073a2bb0008818800d0024004825e310000d66d8cdad0e7014800e002a005400aa30000d00220044008a24000f4c62a39c006884010f196030e861d021200d195e325c64b821200f0038004400e098000d0038004400e118000d0026003c008b0040080024004800a34000080028131400a01c000b777aeef000ab00200d00240048009200501300240048009260001300240048009300800d51bceee5ddc03400110038007000e0c400100038007000e0d0001051baeed9dda85400100038007000e0a400110038007000e0b000111018203146e064000f1174004c519a006013017c31299b2000b013186200406f8820410a186200506f8840410a51b42b80006820a01151b22b84570a14001051b02b80006840a01051aa003c007a00a0108e16eea9dd4260000b77522b742bba140012002200480089204008774e008027f2140012002200480089404008002400480088620014001e33e4075081010f1be2cd819af8007012001e004404e8043013512e2481dd0910200d002a005400a890200b188200346208043013001a003400a860201315a83128a4580460120024004c00e00460120024004c00e01060120024007000e0e0001415a83128a45810601211f823f040d061001400220044008818200d002a005400a80c200f00380070008860200b00220070008a90000d518ea325103861001300380071457861000f001a007000681c000b66aacd505688620012771e02681182084008001c0038008014800b771a04900b62084008001c003800a014800b8de82a485492600008002000505480604008001e007000781c000b0038007000e3004008001e003c00e218001305102b1c007868000f003800702a59a00011003800704399c00010666e67b00070412010001c004c00980a011403a20744009981000d001a003c009980010e001a003400ab00010d002a004444c81410130026a2bd357a10200d002a00444c581410120026a2b93fe204200f189475f8fe1000d01313e627cd3a698200146654cca6154990000d00220044008814400815742ae93a698200141862005000a04180100028005000a0418010002a005400a884800f00802aac006882011314b8005002f08060140080308c00790201120bfc17f8685862001319267eac618009010d0026004c00a990000e0888004009b08060143424684998b8160013359e004400a9140012002400485528c04014154a00480092c0000f154a00480092c0000d512c004844420180100038007000e21400101ac6358c6578c0800f002a005400ca3000130038004000800c200b154015e800a802c0130038007000a80c200b00280050008880c0111926324c6498d0000d00380040008020210b187802f8fc7000d01100220048009034000865fa324c7c3010810d0026156400e802c014002a0054008984000e151e22140b881440133ef07de910f8144013
          else
            0x2c8004c0079088012120c004c00790480120714004c007920801202ca004c0079108012005a003800a8281008001c00405ad8284008002a012400a8281008002600540098160014789af131e25838000d0026003800982810080026004c00982840080020004c0098281008002617102e2228000d18583e18657828400a0024004800a980800f00240048007180800f00240048008180800f04de1c814bca08100804de05194bc204400804de04954bba20100804de04994bb2104008019c03394b6828801216a416e862501480120bfc02f8625028801216922d2219a8148012133e003c007834000e019c03394b1014801200240048009028400800240048009014100801b11d1402481c0010005a04da3a202c000f8e860360024834000e005b1d0809b038000d0020004800801c0014002a005400902c0014002400380070340014419483250640160011418e831906282a00118e771ce813581600118e711cdc07002a00110020004000a0160011002a0044008814100a00200038007028400a0c26080c101834000a00200040008220800f1b50310461f81c00101848003c007920800e1926003c007910800d1848003c00790880101926003c007904800f417282e5055828400a417082e105b814100a2fa882cd05b028800f002acfbc008051000d1926324c649990000d184e324d9f6014010a1926358d9f5814010a002400480090141014002a324c00a851000d0022005400901410110028005000782c000f189431291220c0800f189431286250c0800f0026169c04ea24000f0026021404ea0c000f0026027404da04800f036a005400aa28001303a2074400a0c0800f192e30fc21482a0011001a0038007068000f00220054168815000300262cb0595002501300262cac594802501300262cb0595a140013151c003c559001c013526c20ac4152012003001e0c38547000e01313f0004c0079004114002200545198142003001a003400a045000e001a003400a044200e1636008c58d0121008150e008c58c012100b162e2c5d9e0800e013162c2c599d9000e0131be2312903f0890013002600ec52b800e0145244239430509400131628ceea17e001c01340f2ced81b1800e0120038007000e1880003001e12e0360012101206c2004c17c81410140bfc31288bd8209008001e018c12301410130b1a0070009011200d003800700088c0200a0038007000a8c0200a003200640088c1000a0032006400a8c1000a0126270c523200501304bc1a381de20050130026270c3472140013148c0ef051001401130a58003c17b81410130b1a0070009005200f407cce319c500121110038007000e01c0008186230c4618800c11100220054008816001004c8cde901700c200a5204a405480184000f5204a405480190000d076c025c00a240011077bea3fc523008300a00220044008208100a148c0ef004981500080026004c00a870000d031206240080150008002a0044006a18000d11720c4147d8604014001a003df1f980200d002a0054034861000377b4ef69dec814100a15ec2bd8008b01000800280040008860400300380070008060201366f428f9017018200a
        else
          if i < 16 then
            0x79a02f085e12c000088f522f01e6a230000e79a62098008201010f003200640080c0100813e825104fa03800110038007000e01050140026004d50a028010f0b74003c61e01420110b74003c6f88142012002200380088380014001a0044008990000b002200440088380013082c854420b03800130038007000a821200f00220038007832001368eed1d10a6800d013001e51e8007811800e001e534c00781180100032006400a8d00008540c08c01042a0000e540a021018fa90000d540608c004d28800105408021004ea84000f1c0a00b805f0025013176e2eda1be8e0000e17722ee21be0d0000d176e2eda1bd8c8001068de324da37010a00d68da3091a36020a00e53fef2e14ff00070140032005000a04101080026f2d9e5aa005012001c0038007828200b00220044007814200b00200f44040a00a00e78c2003800aa280008002800514fb02801140028003800722800110b741a3e1bc0290011001c004000a8284014174c00fc1ba000a110174a00fc46c000a10f174800fc1ba000a10e174600fc46c000a10d07823090031060800e07823090007860800e13b0324c294050800d13b0324c007850800d002606d80db2005013139c08c0008221000e1742021000aa11000d53c0a77c4a3b00200b53b8a76c4f7b00200b53b0a75c2a5b00200b53a8a74c2c5b00200b001a0034006b002012003830f00068212011001e003400a021800d001e003400a021800f11f6329079208820107932a7354e6200601253a0a73d4e7034000e792ef259e4aa00a0110026004c007014200b002606d811828010137928004400aa14000b001a004400a834000e002600340dd88021100022004431c080a00f036af241e47a0210135392026804ba41001053902e640db20120120092004c00a8d0000e082a2e60006a01010819260034649818200d00380044174050200b0038003830c060200b185e30bc62400d0011002a005400980e0013002a004000a80c2010001e003c008b0020100038007000e014200b002200401dd8260013002a00401dd832001300220045e40b010008002200554dc0150011001e004400a834000e1926324c008009800d187830f00078890011001e30c0008009800d001e003400a011800e001e003400a0118010003830f00068112011002200545c38142012001c00405c38282012685800405c1820a00e1602309061e08900111702324c61e08500111700309061e0a1001116fe324c61e09100110026003800a10900110026004400a10500110026004000a12100110026005400a111001153369a400b59801014005a00b5e3618080105208007000c811200e78d0f19c0da980010f15322a65e34980800e5338007000c821200f00380038007201201200380038007201201318483c905b8821200e001c0038007021200e16dc2db94c9800511416c4007106d005200f0038007000e0380012001c005400a838000d002200440080144008001c003800a828100800220044007014400800203090008120800e002a324c00a910800d5320a63c4f7a88000b531ca6344f7a84000b5318a62c4f7aa0000b5314a6244f7a90000b001c00380088281008
          else
            if i < 17 then
              0x1e00440088a80008334400340068a80008001e32bc006881800f0038007061f8d0000e001e30fca3d011800e002a00540070d00008003800706208e0000f001e04c8a6981180100038007000a8e0000f192e325d0ca02c000f432686490c89c0000f103c2079531b800011002a00555313800011001a00440068380011002000400070c0800f002200440080c0010817fa2ff01908c01008001a00501910c04008002a005410c0e0000b696a325da5a03800130022006400c984001118d086190c2928000f0032004400c88c00080032004400c8a40008001c004000a828400819f233e463402c000f875e32c0658021200e1848005000a021200e18480034006821200e1894312862503800130028003400a0c04008694ad29062500070130308061000706400080ae615cc00804c00086942d2806250007013030806100070a400080ae615cc00808c00080022a91c40f0121013031c19f800980070140032004c00980250140028003800a01c00100028005000882c000f0028005400a038000d0020005000a034000e0026004c009a14000e0026004c00982801140026004c009814011418480040008021010e1926005400a811010d7a48f48d4b1380001100220038006814801200201a90006a20200e7a42f4814b6b800011002200440068288012002a0c64006a10200d001a00345f20144013001a00345f18281013001a00346120144013001c004000800980120022005400a8058012001c0038007021801200220044008811801200240048007814401400240048007828101442de30bc617802501342d67a2a1cf8c0401300220f40443a280008022404480aa0c04014001e003c007a10011302d005a00088d0000a1894312864b89400131894312867c8540013001e0040007128000d28f431a0007884800f0d1e3e183478a0800e185432bc5ec084800f002a005463c9500012001a0a80006838000d00280050649828101317aa2f585eb068001217a82d85a43124000e00260054009838000d001a0034649828101310b0004c007a0030131c7034a00078a0800e1c703278007890800d1c70329c0078888010001c00440068288012002200440068148012002200400068288012001c00540068148012690600405e9020210e690400545e8010210d14e0a8b853801c0010146028c151682c000f54582a94552834000e1112a8ac444838000d14e0a8a853801c0010146028c151482c000f54502a94552834000e1112a89c444838000d14d600380fc01c0010001c00380080c2000b134a269400882c000f0022004400a8c2000b002029ac3b0834000e002000400070c2000b001c0bd400701c0010002200444d382c000f06200040008034000e002a0bd800a838000d001c082400701c0010002200445e702c000f07ee0040008034000e002a0a9400a838000d00271eb23d5a0050130022003400c8a1000e0022003400c891000d0456a86c5cba0081100456a8684e5200810f0456a8643d1a00810e0456a8605e3200810d0bfc2f14a6a8a1000e18602f14a6a891000d28f467b0a6a824800e8f54f3605e1a18001079ae2098007201010f003200640070c01008
            else
              0x554618b2409b400012554421e6409340001206c229bc1bc0a800081238aa7400aa10010d530a0cfc19f8a80008002200440078c001080d202c4c00c8c01013552eaa5c0078c080087af6003c0078a8001100220064008838001202240665ebcb800011001a00340088281008001c2d7c0089104008143c1c1850f0380011001e003c007a050013001e0c00007838000d183808901121c0000b00220040008020a00e0020004000a834000e0026093c519a18000d0026204c094a18000d551e306d547130000e0fca07ac0fa83800111a502dd0007809200f002a006400e1a0001100220054008838000b0022003c0078c4001300220034008838000b0032004c009980100b19268680006980400b002200540080111014001e004400a9a0000b003200646208e0000f003200640088c10008003200640070c100081848d2eda5d120200e1926d2e5a5c110200d003800700070c0100b003800700088c0400b0038007000a8c0400b003800700080c0100b001e3e18006881800e001e32c0006881800d334400340068940008001e30b00068818010001e00380070940008

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Chunk (i/128) >>> (72*(i%128))) &&& 4722366482869645213695

private def growthGroup7Chunk (i : ℕ) : ℕ :=
  if 13 ≤ i then 0 else
    if i < 6 then
      if i < 3 then
        if i < 1 then
          0x7c063be077c08a000b0404325464a90a000b449c30fc612130000e00260054008230000b90823d287a488300097bfc3cb87960c2000b448eae4c797922000e448aae455c7a03000e6a943cad5c7111000c03d43208702903000e448207640b1203000e7bf03c7c7908c1000c447cae04791121000e87fcf7d5efb103000f4478308c64a982000b4476308c700981000c0382006511d20410100368312000a24080127be2398468d0a2000b446c3290618941000c033e327864f110010d7bdc3b80771100211187f206680ce20021117bd830e864f110010d44620050007a10010d7bd4f7a5eed898000c44603b5465390011107bb43b507690c8000f03283b4462410410116a743b447681048011445e3b3c6241001111031c064c0c92041013031c06440c82041012031c063c0baa041011031c06340c6204101087ec3b2c76490480101d8c3b0075f8b0000e7bbc3b0075f8b0000e001e312062410011117bb2370870f09010101d703ad475a0d0000e7bb43ad475a0d0000e001e329c6539001110444c30bc64b910101044463a8c61f910800e020c31206179802011443e34a074d910100e444231a074d110800e7ba432a071908280101d2e346c68d841800f6a6433e461190280109070ad455a7898000d7b9e3a3c747118001087e805940b22180010906e3a147428c2000f6a58ad295a6142000f0296004000a282000d0296006000c2c0000d442c3504620930000e442a39f867c990000e442439f4685988000f442230d4612128000f6a5239a473410900127b88394c729085000c025c380471c105000c6a4c381870290500046a4a0034701a0300046a4000540082300011441a383c703104400b6a3a0054008230000d7b7a3800709085000444163814703144000b6a2e326c64d112000d1b8237086798c200100026006007aa01100a00260048009380001087bd209a41391800111b2a365064b086000a87ba35f06c0110010d87b835f06bd920010d87b635dc6bb120010c6a1431f063e13000126a1030b0008221000f6a0e036864aa0a000d43e4320c64110c000c6a0c036463ca0c000c43e0325c6b8108010c43e0325c6b6908010d1850356c6ac086000a6a0035546aa1c0000d69fc354c6a91c0000c69fe87a50f52c0001301423418641106000e1a9c35346a5046000a00b6004400aa14000c0178006000aa12000d7b4634c0655898000a69f234cc61510140127b4234c0655898000a69f034c461d101401269eef67decf960000d43bc34a061f910200e7b3a3494692098000a69ec3498615101401243b2327861d141000d1a143430684889000d01423418641106001187acabc0047201201369ccaba5574206000f69ca01dc03b206000719d631d066604600077b2833a46398860007438e320c641124000c87a68709ec9211001200ce32bc00aa14000c7b2032fc65f88c000c00b231e463c90c000c7b1c32c8659106001287a086d50daa060012437c32c46119001112009431a0620920800f7b14327064b084100c4368325c61d104100c69b83208640901401269b631a0631102100d435a30ec61d144000e435630d4612128000d434e30ac615124000e
        else
          if i < 2 then
            0x4614467861f912000e7cf63de48c2898000a461230fc694130000e461046646539002110460e30fc694150000e460c465462410021117cfa346c68d0d0000e460030c4618928000f7cf63de48c2898000945fe30fc694190000e7cea45e08bd09080097cf046088c0088400a7cee3b586b2918000906e2003c00aa18000906da45d076b101800945f833c061791080097ce645e08ba888800945f433c061b90880096bf045b48b611800096beeb18d631300100d6bec8bc5631300400d6be8f9b9f36960000645e64560634100110f45e4455c634100110f06b245488a892040066be64539f35100900d06aa45248a692040067cd0452c8a608048106be4451c8a4900481088c244b064b984000e45be325c67c9c0000645c8327864f100110d45c6327864f100110d7cc432a4654880110d45c4308c611900110d45c0327864f100110d6bb8003916e20440136bb6005516e20440136bb20ce4110302000d6bb00ce017e302000d066e088017e218000d45a63208007208800445a0326888910110046ba4444488791100047cae442c6e10c4001006344428617944001088a00c61f2a2044013889c0c55f29a04401388a20c5c18ba60000f889a0c5018a260000e6b92b10161f960000f4582324c88490041127c9e309061b960000e4580004000a260000e457e39f8884182000e6b86441061f9024012457a003c007a180011457843ec87f918000d0600003800aa18000c7c903c8c64d118000c8892003800aa18000c7c8c43d47a8100420c6b84003c01ca00420c90b238fc876900420c6b7a439487194400106b384344664106000b6b78435886a91800110026003800aa18000c455e4310611909001200260034007b80000d05c20038007260000d04443e1865820c000c7c763208641130000b88860b5816b23000116b500368008206000b1bea42046e10e0000c453831a1f1b1120009031241a4657b1000094536329c67c9c000106b3a417c82f13000097c663ad082e080410f453037ec611900410f7c5e41486e30b0000e452e3e180072088004452a3e1800720880044528325c620930000e053e312064b942000a054e31f063e112000a887439f867c990000d002607e8624340000f00260a70624340000d887240d881a100110a7c4e408080f918000d88620a3c102218000d451a406880c118000d885ef891f1090c000f451831206859840011050caf895f120c00114510402c805a0c0011450a312063c988001104fc3c98702909000404fa3b9064110a00040026006400ca0410046b0609cc1392c0000d6b024014802920801244f8343064f10c001144ee3794702906000b0424328c61d144000e6af4345068a12080121fd83fac7f908c00111fe23fc07b604c000f44e63f807ef90c000f1fba30ac6e288c000c44de31207eb9001111884089a913520c0011883e0054700a009010883e0054700a009011002632bc61fa18000d44c23e607cb160000c8822896112c260001244ba3da47c7906001044b232787c590a001002b23278618108200d90883de47bc08a000d6ab63a107b9906000e7c0c3da06e113000118808003c007a3000116aa03d807b0103000f
          else
            0x294c3430a52888400d89a4b6fc2b0a0a000d0026db382a8a01101300260050006ac0000e7dfe5214a421060003480c006066420600087dfa520ca4110600116d98b6b82a32060011480830fc61f902400e4800320c008a04200a47fe320c008a04010a47e83af86521a0000f47e039f867c99000106d7c5100a1f101800e47de4a3c6ff911000d7de8500064b0c2000d6d70325463e142000d27fe4ff46540b000088986dacd6beb00201200b4003c007a06000a01cc0040006aa0000a032c0050007b40000a895c1390271a00c0046d264efc925100c004478844ac9de9400109001e36a09da940080946384ee49db900c0067dce387d6ad900220b6d20b5811e0a0048046d1e4ead1e0a0048045ab43b589d31204006477c4ea49d4100c0067dc037089d288280106d18130df71201400600263128007b01000947743b5876b1030009477230bc9d0102801009664e25b3da408004476830fc61f928001247664e1464b960000f094a4e0d6a912040066ce6b5409bf21200046ce4b53c9bea4200046ce2b5389be20240044756329c9bd1280012093633e467c9404010474a329068d124000f09344dd89bb90108044752329c707920800626e04dbc77689008100026124000b2100810473a4d4c9a910240047d9e3da09a6084800f473430bc9a5904800f7d9a4cfc99f1088012892811f023c20880127d964b8899d08140044720443876b180100947144a4094390102066cc0b4adf641002112471038148fb104080b6cb0b49df631002112470c38148fb104080b002644ad131a1008097d86b47d69011020128922114d1c1a1020127d82b4789860a1000d6cac4c34702921000d7d7eb4749838c1000d6caa4c20702941000d7d744bfd68c090800947044c10702921000d47024c0c702941000d47003804702911000d46fa4be497c960000b5a104b90971880480425c237086e10c0800925aa4b4c9688810804258438c567c08300046c9839f461194001126c964a1894323000097d64397c62418001116c940038007a80011100260038007230000946d63718620928000f59ce4a6c94d10108046c840050006ac0000b46ce4a40830101020646cc4a4094790102066c8232bc94728100060820308c702901011246c437ec6179c0001046be3af86521a0001146b8fa9966f9042012060a33c476b100c00c46b235886b1118000a7d4649888a1098000646b04990931918000946ac35906b21180011238a4944927880c00607e245648a496000126c6247148e2960000e7d3a490091f8e0000a469e309061b960000a469c48dc678140800c6c5a0f841f0200c01200260f7c61820c00096c3e003c007a60000a036a004000a26000096c3637d46fa90c00120026009c61820c00106c32487473d9c0000443ac487090d102400443ac486c90d102400443c6486462d102800443c6486062d10280047d1e4810900100a0126c2a003c1dba00a012465e329d6561500012465a329c8f61c0000a4650327965290a00121e0c397c72f88420101e0c30ec61d8882010463030fc8cf190000e462837b0617980201146240e381c6a20800e435c3588678901400a4616309061b900600e
      else
        if i < 4 then
          0x7f0658c4b1811800098a6892e125ba18000c7f02584c61488140034966585064b940100e91a25804aff88c00096efa34c061810c000f8a6457dc76190081100c6692a031a208200c0c6692a0319208200c495292a12542a0000c6ed008b0624340000c6ec0187c310214000e7eee4fa4add984000f4866003c0fda84000f6e96006000720a00106e94004400aa140010001e32909f5900c0037ee43278ade990000d490c003c0fda90000d7ee03208ade188000c4910003c2faa88000c7edc4fa4add984000f490c003c0fda84000f7ed856e8adc982000e4910003c2faa82000e485c0034007b80000d490e0034007b80000c6e86006000720a0010001e3290ad6100900348f656a4ad5990000d48f43208ad5188000c48f256a4ad4184000f48f032087a5982000e002615f8007a21001148ea53e079190a00106e74006000720a00106e6a564cac912800120b9430fc61b95000126e68563cac715000120b943a2061212800126e671416462a81000a6e34562075f12800122b0035046a08c8000b2afa55f8abd085000e7ea655e8abc88810107ea455d86e10d0000e001e30fc61f960000b001e30dc61b930000b6e2855dcaba120100e6a5055dcaba108101048ccb84468d141000f7ea0558cab891020128a00917c291a1020127e9c55c084a0a8000f6e1e55b8a3190140117e983de4ab68a8000f6e1c55b8a319011011001e45ec6b1110010a7e92558cab1110011289fa917c2e7210011248c03131704941000a2a9c4480890050100e04dedc28aa4240800b05c033c48bd909000a074233c46b1180010a48b8358c6d4130000e00260054008230000e48b430fc612130000e7e7e41486e30b0000e48b0325c620930000e0b7e31a0a45108800f48ac005000a380000f00260054008230000389ee3e186cea0a000300260b2c163a30000e002600b02dd230000c6e004aaca8b90180036e0254b8a9610a00110154325c6209300003488e342d6fd148000c7e6453e079190a0011486631f063e10a000d89da006000720a00110b5431a0620920010f2a403b006528b00003488631a06341c000030b52003c007ac000032a3a3b006528b000037e563120a8c908801189d4003c16b208801189d21694258a0a001189d01694258a0a00117e4e3120a8b902801189ce003c2d2202801189ccfc95f9220a00086dea0040007b20000a6de80040007b20000a6de6b7c82cf280010a6de4fc85f9010a0012487443c864190600034872320c79190c000389c23e186cea0a000889c03e186cea0a000848645404a80101400a211e3c0486208a000800261604791a0a000f0026006000720a00080b0a53e079190a00086dcc90b5216a30000a6dcab788a76a20100b485853a16f010101080afa326864110600087e265364a700a0010a484631e463c920200b6dc015e96ec300010a6dbe15e56ebb00010a7e1e37fc707930000a48500134620a30000b7e1a5364a6c090010a484631e463c910200b0646b7496e8a30000b6dbc14580132060012050e0064007b01000d7e0c52f8a5d888400d00260100007201010800260100008a010108482252f0a5d108400d050e0064008221000d
        else
          if i < 5 then
            0x4afa614cc29203000300265838b0720300103084394c77c083000f05a6383c7079c000037060bd957b2103000302ce00e4703301000c704a381470310110120e42308c68598100077ff66020611901101270483814007a011012002631f070320300079218431073109800074ac658acb1911800070026003800aa1800074ac034a061f910800e4abe5fb8617980101100263208702a03000e4abcbd117a2a0300117fe25f80bef0c2000b7fe05f7cbe5942000b036a30f0387241000c2e2e3690b8b090800e7fda5f2cbe596000128af8956d2ada6000127026006400c20300107fd4338468d0a2000b4aa83290618941000c01bc3814bd218200037fce38d07db0c2000370103814707901101206e43328665100c0121d085d347dc08300100dc8320870290300116ffc1b5836aa00500b6ffa1b5836aa00500c18465d10ba088300074a5c380c77221200124a3a3e607cb160000c8ab8946128c26000124a364678b9390a00104a3434a0b92112001006f834a061f910100e4a321ad4359a03000e7fae5c60b8c16000122e2e3690b8b090100e8aae946128c26000127faa5c50b890c2000b4a2ebb64797922000f448aae455c7a03000f6f88bb58795901400c060a3208702903000f448207640b1203000f7f9e5c30b870c1000c4a28bb24791121000f7f9aff31fe0098000c4a245c2865390021107f7e3b507690c8000f06fe5c2462410420116f825c24b8410440114a225c1c62410021110d1c064c35420420130d1c0644353a0420120d1c063c34fa0420110d1c063435320420108aa84648b8190440107f843b0075f8b0000e001e312062410021117f7c370870f09020107f7e3ad475a0d0000e001e329c65390021104a1030bc64b91020104a0a3a8c61f910400e020c31206179801011443e34a074d910200e43bc31a074d110400e7f6e32a071908240102dd4346c68d841400f6f7633e461190240100d3a3250641106000e0b543250641106000e6f68003c008202800e6f68003c008204800e6f6654ccb71906000e6f6231a000aa1010126f5e34a000720840126f56312000a24010127f5a55e4abc886000e49f431a064b940200f0d28005575a2210012001e43c8641906000e2db034906e28d0000d2da05b3c6e1094000e2d9c5b346e1092000e7f4c5b2c6e290600126f4a3090612206001249e43120b5e990000e49e43120b6399000100d1033a4661144000e0d0e30ac661142000e0d080035276340000e0d080035275b40001000260060006a14000e00260044006a12000e49de31a1750940401249da31a0b5f1c0001049ce327974e903001200260060008a0600031e0c36506ca08410102d2059b8b4705100092d045a04b3f88600030cde43c864190600036f2219ad0e4a1040102ce059b8b3686100097f2430d461a90600108a7c003800720600106f1a5990b3190600106f165988b30906000e6f18ba0d74220600130068448869412800117f18592cb2509800096f0c3208641118001191b25924b23888800f91b05900b22090800e91a658f8b1e0e0000a0cae3a2061f918001249863c8c64d118000a6f064188653960000a00260034007b800003
          else
            0x71563cd0aba10820104bc8bfe868d140800f8102654884a0a8000f7154450cca7101401180fe6504ca791010128b9e977c3ef210101280fa3de4ca68a8000f715265388a190060110b9c33c467899000094bc031317f9140400a80f26504ab111001128b98977c2e7210011232784480890050200e04dee298aa4240800905c033c48bd908400a48b030fc612130000e0f9e31a0a45108800f8b923e186cea0a00036e00545c955900c00306e8325c620930000380de53e079190a00118b8a006000720a00110f9431a0620920010f32563b006528b000034bb231a06341c000030c5a003c007ac0000332543b006528b0000380d03120a8c90880118b86003c16b208801180cc3120a8b90280118b84003c2d220280118b82fc95f9220a00077144b7c82cf280010a8b803e186cea0a00078b7e3e186cea0a000748646470a80901400a31163c0486208a00070026006000720a00070f8453e079190a0007713890b5216a30000a4b9e53a17eb900410780b44fa8c818a010094b92332c64f120010a71301ef97e9b00010a712e1ef57e9300010a80ac641cc83130000948500054008230000a80a86410c8189010094b92332c64f110010a0646bf357e62300009712c0040624a00110c002663c8c78a30000a0f660058007b00400d809852f8a5d889000d00260100007200410700260100008a0041074b8052f0a5d109000d0f660058008220400d2f503430c6b089000d0f60381400ca01100c0f60320800c202100b710abefd7df103000f4b78633cc68901010c4b76633cc67102010b4b6e6330c65a03000f8b3e1ea43d4203000f8b4009f813ea03000370fa96bd2d72a00003807e329cc6398080108b3a003c3cba808010807a31a0c62940800f8b38003c3cba40800f8076308cc6192080128b36003c3cba20801280723120c5f91080118b30003c3cba10801100263320707a030007002632686ffa03000770e03b90396201800970d43b900d0a0280094b3862c8703100c0074b36381470310140074b3431207681080111805c62a0c5408300094b2a31a0634103000770cc1e0c3c0203000f4b2a31a0634103000970ca1e043c0203000f70c8628a01590090090ec4308c611900a01270c41df03bda03001270be1dc43bca03001370b23b903b8a01801309441d983b2a030009804a627cc4f883000370b055d0aba10300094b1e6254c4a203000970a44438707922000370a25d48664121000331205864c47883000f4b106230c4615000034b0a622cc459500003803a350464b95000107098005400a2500010022c332070790300077090003c3af20a0007002600400082030007708c003c3af2090007802e3814700982000b7082003c006a82000b802a5f0864a981000c708a003c006a81000c30a26140c27843000f802461b8c3608300119236380464a9030011802061a0c330430003801ebde97bc8830007022c3320707903000f30c46180c2f843000f8018332876b1802011707e332c006a8020111e0c5eacc21883001080126170c2d083000380106154c2a9030009031c32686ffa0300100e9c3828702903001070783b5866514020124afc615cc2b1030003
    else
      if i < 9 then
        if i < 7 then
          0x1e0c32a0d80881801072950408cc0100210e72923104d7d140201211303104d7b900a00b00263e1865820c000a0068371464f10c000a0068349464f10c000a4d10c2a5854101200c81f66bacd75081200c4d0e6bb4d761012011001ec299853900410a11186b90d71909000d4d0a9945850a08800d728a03b0076380000881ea3430d66088800d1106342cd65908800d359037086798c200104820381470290c000b81e06aecd5f10c001224266ae984c080410a8c1699ed33e20c001211006880a6a901200a002621f8a6aa01200a10f466b4d5b904010a10f06ad4d5b104010a10e46ad4d5a104010a4cde33c067823000080cb2358c6d413000084ce033c0678230000b0cb2358c6d4130000b43dc325cd56904010a0026367533524200084cc8326864d160000a81c468e864e0e0000a4cc6310464b960000c4cc25354d4b102801072646a51840981000872626a4983f180200b4cb86880d4710280108c0ce4ba302a04010a4cb43640d3e904010a0026522ca45a60000e34f469e4d3b884010a06f834a061f910400e0e186020702981000c34d06930d36811200d10ac697cd2e130000a10a86880a6a901200a725000c0018380000c109a1a8c382201200c4c9c68f8d1e901200c347268d4d19809200a819e68dcd1b041200c18463ee0a66881200d006868a0d13901200a344c6894d12081200a00686880a6a901200a8c0298dd324201200e7232991c422a08400f72409910422208400f723c683870290110080026007000ca012012723298d03f1a08400f72306828a44900300b8bf898c9319a01200f8184c130d00090200e1068308cd01110200e722667e0cfb902100b4c5667c4cd1180100b105e320a4a1922000b1050320a4a1122000800260034006a01200c0026003c007a01200c036ac10181fa01200c0a40534ca699c00010057a37fc70290a00128be86748ce890120110026207040db00200e4ab657d4b1d94010084c3437b0617981001106f834a061f910800e8164c0c0cd8950001271fec0b44072500012815ac0b0cd8960001271f2c0a070594020127208c0b440729000117206c0a84072a0001171f4c0a8407260001271ee66b0cd6901201104de30b0657a3000120a403268ccd92200080ffe9838400208100c0ffe98383ff208100c4c1e9839307340000c71e608186522a0000c71d6187c310214000e81464fa4cc0184000f4866003c1d0284000f001e4fac652101400781403278cc1190000d490c003c1d0290000d813c3208cc0988000c4910003c0f6a88000c81384fa4cc0184000f490c003c1d0284000f813456e8cbf982000e4910003c0f6a82000e001e3290ad610060074bde56a4cbc190000d4bdc3208cbb988000c4bda56a4cbb184000f4bd83208b0f982000e002615f8007a2080114bd453e079190a00107196006000720a0010718e65a4cb41280012006c30fc61b9500012718c6594cb21500012006c3a206121280012718b141649d280400a7164562075f12800122b0035046a08c8000a32b263c0cab084800e81086558abc8882010810665546e10d0000e001e30fc61f960000a001e30dc61b930000a71603cd0aba120200e
        else
          if i < 8 then
            0x73f07410e8190120103a046a38d47081200c0026006000c201200f0174380ca54a01200c82fec6d18d9881200c73ea310463410c0011023a31f064d1c0000c73e073c0e77180010e73da0038007201200d82f4738ce71081200d4e6ec68c617940011073d62074414a01200e4e647374e6e101200d39be6a38d47081200d73d20038007201200d39a0733ce65842100b02ce20e849e201200e4e3872dce5b101200e73b09c758c6a08400f4e3ec245765201200e73b09c798c6208400f8c909c7538f201200f73ac9c758c4a10400e43c7059ce5a901400843c70598e59901400873a630dc6859c0000873a4878d38d201400873a4878d38ba01400873a20c7018eac0000843c672c88c5910400e4e2c72c58c2912000e739f05920b1918000c43c634a0e58110400e4e2a31a0b92911000e001e31206241028011057830dc61f918000b031220e849e20120124e16c5d864b912000e7378c5918b2a1800124e0a7224e44901201138ea71d0e3905800104dfcc5598aaa180011735e3d80744104200b189a71948c7058000b4cb23a2061f918000b4df67154e2c902200e82aa30d472f8e000084df252f0e2690a000b82a64aa8955081400e4820308c611901400e82a270f8e1e0a0200c735230c4e1f91020120c2e3c9061218100084ddec4ece181022003829a6754e168b0000b4dda70b06241042011189a7098710070000882944aa8955081400e4498308c611901400e04b634a074d908200b3838706ce0c088200b4dca6688e0d1110008381c7030e04021200a4dc637b0617980801137fc6ff0dfc841200a00260054008230000c37c46f5cded041200a8c7e3255ec6106001111f036406411021003732904fa09f16000034dba3c8c64d11800084daa3254a4392200037316003800aa1800088c6c23c0477a20010c4da651e8a6991800120312003c657a02200e00263124475a00a0034d9a3290617960000c4d9830c46539c000107312004000829000087310005000a290000882646e34dc616000038c68c421884260000c0026c4183b7202100337046e00dbf082100372fa9b140b9a80200a72f031f063e130001282586d3cda708280034d1e3588da7900810c4d86312062410420111e8a53a4c9f08280034d8230c0618102100d824e6d1cda3930000c4d80005061ba08100d001e3320791940010c72de0034182a04400e001e31f0791920010c002634a064f201201282426cf8686082100d4d766cf4685902100d82366cecd9b88210110124f905cb5a02200372d2956d2adaa000118c5e9ae935ca80101172d0c35586a1a000118c5c6cd8aa9102101182323708d980c20010119230bcbea9420010365a3690b8b090800e929c6ca4d9388240100cae3a2061f918000c4d6e2028409a01200d72b6231046226000128c4ae569cad26000128c420ac4158a60000a8c406c48d88960000b00260048009260000f4d482028409a01200e4d543a10742101200e4d543dc07b8101200d72950408cc0100210d72a10428d7c100210e729e3104d8518020118210312067c91020114d3c003c450a1020110cfc005444f209000a4d33252cd82101400a92946c0e0820a10008
          else
            0x4d1a38e079220c000a7541080610120c00124ff4003d3fc208200a4ff2003d3fc204200a753a87e912c20240037538892d3fba0240038d3107f60fe160000a4d0e7a24f4690120104fea7a2cf4590c00108d2ec9ed93d260000a4fe87a14f4216000084fe4c9e4f409802011751427f05062044013751427f04ffa084013045627e5858201200d8d1a9fb13f5a0c001083e64488f3e108200b00260038a44a00a0108d12c9b9936a0c000b13e2c9a5934101010805c0c98d933901010883d679d4f3510140124fbc30c463c905000a4fba79b20f6120200b74fc30a86e2100301174fa36a13ee20140124fb630c4685909000a4fae79986e2102400374c8276c4ed201200f83cc6754634180800f4f98003c007a80800f74e47950f2990c000a4f8ac928f27910400b8cf8c93d92720c000a83c23278692120800d4f90003c61fa20800d4f8e7940649908800d4f8632ac61d144000e00c630e8f25110010a93027918f2290c0011139e34c061810c000b0158004400720c000b83b032a4f17109000d4f7e30c07b4988000d4f7c308cf16a09000d001e34a0702901800d2aa430ac6e288c000b8ce9073e0e7a01200e83a67898f1290c00128cf09ef5397a0c0012468a5364a44901200a74c8007000ca0120128ce9073e0e7a01200d00260034007b80000a4f70c8e591c10c000a4f6e7860f0b90c000a4f6a37ec611900501200262700a6aa01200a3c0a7810d1e08c00104f62383c707a0c000a838e3a24a6c888200a4f6030c06119005010838a3494692980200d4f5c30dc61ba80200d838677bcef708c000a008a5b8ca3d90c00113bda51d4c830b00003137677acef593000031372779c6e313000034f4e30c063c988000d837a3de47bc881200d4f4a7784bcc901200e8372c881911881200d136b06da0daa01200e74a80035208205000e4f3c7754eec901200e74aa0035208204200e136b06da0daa01200d74aa007000e380000b74a8006400cb80000883663ed8ee8881200d4f3a5874b0e901200e001e3814a44901200d008c5b8cb719c0000f4f24329c031b20000f74909e39908320000f4f184aacee0905000874823124624b80000e747a00ad3c421100084f0e309061b96000084f0c31a0ed511100084f0830fc694120800e7472c7f463c104010b746e767c69810410120d28004000a260000a8348766cec688600084f0476706d4100810e4efe34a0ec8108010a74607600ebfa0c00034eee75e98f910030034eeac7c4eb91006003745475bceb720c0003131c9dcceb6a042003131c9dc8eb520820034ed4758861190240124ed075806119021012742cc77ceab9220012036ac7758ee202200307da308ca44980200a4eac74f878c9022003001e36a0a999102012832874e4e9c043000883263468670883000802b8329c653900210c12ce65d8e93902200312ce66d0e9390220037406c7120c7980200a0d703104620901100f4e98534ccd110180088318c7018df881200c07e0308c61190120127400c6f98dea01200c73f8003c4b020240124ddec6e8e1810220030d723290a45903000f73f6005400aa22000b73f27424e84101200f3a0e6a38d47081200c
      else
        if i < 11 then
          if i < 10 then
            0x6e833c0678114000e50facbe0fbb9800111002651edda7a08401376967154a44901200e11b05b8c698108401284fc5228fb2181000e768c003d978a81000e84f87d8c61b950000376880034206a05000e50e87d7c6119200112767aa1bc0ba208010d7674a1bc516208010f76723129424308000f84ec7d38fa88c0010a50d23c9061d140010a84e67d38d808c0010a50d045ec678140010a50ca3c9064b940010a7668004465820c000f766638e06ffa14000e766432bc00aa18000d765acb89970914000e7656cb7996ea18000b7654cb6d96d20c000b7652309c6b1914000b50bc34a0fa0940101284d27cf8fa009400118d7233c46789140011764e7c94f9d184000e764c7ce0f9b988000d7644312942c200810d764437c542c200810d03127cccf99208010d76427cbc685960000f76403090f95988000d50aa34a0792108010d84be3278f95101200e763e30a9968201200e763a0040117284000e7638cb34612201200d76347c8c63c950001076327c8463c960000f50a47c7cabc130000a84b07c78f8e84c00081c163b0075f8b0000a84ac7c64aaa08c0008762c7c6861b960000f84a86688f8a101200e763000340e6201200e84a47c40aaa08c0008762c7c4461b950001084a038c882e0b0001114b07c28f7610280127628308c63c902801150945228f80108200d84983de4f7f085000850927bfc618108200b761c308cf7d984000e508a293c62520840127618312942430800127612308cf7b188000d848c3e6c686080a00d50883e68685900a00d184637146928e0000a848631e4f79908200d50860034526a08200d50845620685988000d84803588f78108200d72de00340f5208200d50827bb464f100a00d211e486076208500088d6908ddd81a0a000300263e18694200500f002632c064f200500f7600cae9d7fa06000375fd08e141fb08000375fa7ba0f74200a00c75e230fc612230000d507508d611a206000375e030dc01cb00010c8d66290801ca08010d3dbc327064e0b0000e507108c47c320300038d640054008230000e845e7b3cf6784c00083da0401065188c000f211e3da468608c00080158003c4e2a050003845677bcef788c0008147434a064f10c0011506a31e4405a0900035066342c405a050003844e77bcef788c00084dba34a064f10c000f75cb0895953214000e505c28e1953a00a00c146e7afd950900a00c75c4a0bc658214000e3d727ae0f5b880a00c931e7ab4f5688c000a75c27ab0f56101401275c0522ccf6160000a50524f9cf5490c0012504e5224a44960000875b6004000a260000a8d60003c007a0c000a75b45620ac4101401275b2343064f10c0008504c30e861810c000875ac003c007a0c000a75a8a08140fa60000a757eca3194720c0013757cca2d946a0c0013757aca31945a600013502c2118423380000e4f382118423380000e50260038007260000850240034007b80000d14340e7061820c0012500a7a58eff960000a8d3a7a50f4a160000e8d327a40f48160000d7542ca0d94110c000a50040035940a20200a50040035940240200a8d38c9fd93fa6000138d342848508a0c000a84087a44d541600008
          else
            0x860682209049024012780a52a444e2024012003e308c611900501209083128007b10001285fe820890490240127808380c0caa024012780681d5040184000f780481d503a190000d0026005000a2084003524a30a0614114000e11b030dd03b90900080b72005000a20060035242401061b940100a001e30dc6f6100501285ea781061791020030b92308c539a9000115240334c6119102003523e66886119102003523a003800aa1800035234819103110801085232817d02f20801125230817102d908010b031c151c528a01200300262c24a6aa01200377f63da0694148000352230baa174901200e522867b0cd11c0000810b4518ca31914000852168131025901200e52105224a449c00008521856c0ad8101200e77f0813d488304000f77dc8129485b10000d14662c0c00e210100b05a22c0800ca10100885c06eb5024081200a520e328c7b411400118e328111022901201106e830e861d114000885b880f101d081200e77d480f4611900111285b480d101989400085206423c847914000b51f431e501810c000a51f8f8fc620a00300a77c4cdf59c0214000a77bcef7616a214000a77c0cdf19bfa14000a77b8093c39a260000d77b70b481f6200411277b02a98026a14000a51f480b463c918000a404047f889c85400038e2e809d013114000e51ec54e4a9c914000a0026004400aa14000a51eacdd473e980801177a045ec8bd9140011779e804500811400118e2c21b4624a0480088e2a1738624a10800851d8800d002914000a51d0469061d1440010858831e464991400108e28004400aa14001051b60048007a0180108e16eec5dd8260000b01d47fc4ff8960000851966688cd1160000d857c7fbcff718040088e06a33805f28040088e010af215da140013773a0034006a60000f77380034006a60000d51966688cd1160000f77322b4a4e1200a0138dfa6688cd1260000b518ccd5cff41402010771e30b06122084008771a30f061ba0840088de802f805f26000088564cd34fef8c02010159c308cff01402010517c3278649910200d517a5248a6991400088de4018c29621400123fb87f6cfec890200d51783234fe910c000f5168342c685914000e76f4a2a9454a60000f76eea291451a60000d00ce31286f8b80000d8dc026f84df3800011935e5224a4491400120026004400aa14000885487edcfdb184000876e801342962840008513a33e463c914000e935acc89990894000e85407ec0fd80e0000a513833e463c914000e93587eb19901c0001076e237d46fa914000e76e034a0694160000a76dc30fc61fa60000d93567ea598e9a0001185323da47b48e0000a51323278649918000d76d63290617960000813fca2523692014013512630a8008211000876cc3128625214000a51263104008205000876c215e86ffb100010511a30c4fcb908400a76be4facfca1012010851e6418fc40920003510667b064b928000a510a7e1067c902800351063104fc19120003510430bc64b914000a51023290652114000e0c9836a06d4114000e76b45b8ca3da140010850e7df4fbe114000e76b0003c007a14001176aecbe997c914000e85087d44fbd8940003
        else
          if i < 12 then
            0x79a085510aa2c00008541c324c649928000b799831e461fa8800085420324c61fa880008541e30c0347aa0000879922eec620a30000e7990003c007a3000080b520050006ac0000e0b520050006ac0000d0b520050006ac0001078c2003800aa2800087964d19e3ca200a00b795e16e8347a280011795284fd09f1140008794e84f509e1280008002637c46f8a00501353c0a794a3d300200b53b8a790a49300200b53b0a78ca45b00200b793a84dcf6d100a00f793883dcf6d100a00d7932d151a29a006012792ef26e1b6a00a0117928004400aa14000b036aa7194e2a0210135388522463c944000f79185e650989280011025a310464b90c001286ce6b18617905001179163814006a05001186ca6b18617909001179143814006a0900118f08003c00a240800b0026004000aa0c001253763278649910200d790a007000e214000e11b030e8649914000e86bc33e867d090200d0d5033e467c910200d7900003c007a14000b8f02003c5c9a00211078fe5225084144000e1722004061fa00a00d0026d0f5a1e20050128efed0ed4d9200a0138efcd0e94d8200a0138efad0e61aa900a010535c51e8a3d11400038ef8d0e21a9900a00f53585248a4912800038ef6d0de1a8900a00e5356522ca45914000378f883e0f6d100a01078f683dcf6d100a00e06e830dc612128000d0026a67d4cf20050128ee8838c6179088010002617f85be240201216c234a0a45921000e869034a0a44920800e78c0003c007a20800e868c3278a44910800d78be003c007a10800d8688329ca44908801078bc003c007a088010867e31a0a44904800f5320d070a49288000b531cd06ca49284000b5318d068a492a0000b78ae003c007a04800f04de534da0ba10400b7890f11de23228000d04de3c91a0b208100804de38e1a0aa04400804de383da0a2201008787811f54b120a000b788211f54b6a06000b787811f54b1222000b788211f54b6a12000b0026004400aa140012866633c46789140012787a0048009214001278765224a44a28001278745224a44a14001252c28345068a28000a52c08341068214000a52c2833d067a28000a52c08339067214000a785c02f805f380000e03122cf059b2140010865230bc62412200118e620034007a220011864e30bc62412200118e600034007a220011784833c46789140011784633c467892800117844358c6b19280011864482d5059090100a529e30bc64b910100a783835899f5121000e93a682948020b0000d165e31a0829104800f4694329c694128000f529232a1053121000e93a43709052898000d7822291c620a28000d8e528270597304000f165acf8c590a041008165acf88592a1010087820cf859f021400135278cf759ee201200315f42454a6aa0120038e4c824c593310000d7818cf6549c2110003481a32bc657a0120030b6e51f0c0ca01200f1640cf58592a10100b7814cf4d49a20420037814cf4149a21020035266334d047114000b8616823470292800085264003879222800081640cf30590a04100b7810cf299e5a140013780e397c685948000d780c397c685948000d5262741c611920100a08928229044901200d
          else
            0x5564d355a6a201200e5214d349a67201200d002686908762c0000d7ad8068c007a01800e0cfc0cc41a9a2800087ad43278a44b4000127ad2324c649a2800080026004000aa0c001304562280617ac0001354f4522ca69a30000b120a66890cd280800b0026003c007a0c001154f0522c007b02000b8fe0f565eadb0020108fdef555ead300200f8fdcf565eac300200e8fdaf555eaa300200d8fd6f54dea9200a0108fccf541ea7a00a00e876e86550be904800f54ca8659529204800f8fc630046002c0000f7a7c0134026a28000b548830c0615228000854b886090c0228000b54b60cc41a9a28000854b0860402428010087a790eba1d69c0000f05f0003c007a01200e7a765628ac5101200d7a745628ac5101200d8fae85fd0bf128000f12fa5354a49205001187523c7878f101200d0b4600b80172c0000f8f9e85d10b9928000f5494d2750ba9802011549238147029c0000d17d821f871c20420118f8c0034006a1400118f8a0034006a2800118f880034006a1400117a302f9061222800117a2e2f8c649a14001104de534ca69ac0000b547085a90b49c0000b546e85a10b41c0000b02d70e6d51ca10010d8f845224a44a28000f873231a0634104800f52a0003c007a04800f5462308c649a90000a00263128625210010d17aa33c467892800117a0c85750ae128000d00262f3c617ac000138f5ed2061c9200a01017220050006ac0000b8f5cd2021c8200a00f059c0050006ac0000b8f5ad1fe1c7200a00e02960050006ac0000b543e469c612120010e543c334c649910010d0026f371e6da0050130456a8745cba0081100456a8704e5200810f0456a85c3d1a00810e542c469c612120200e1788855d0ab9c0000d8f54f3690ab2180010

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Chunk (i/128) >>> (72*(i%128))) &&& 4722366482869645213695

private def growthGroup8Chunk (i : ℕ) : ℕ :=
  if 9 ≤ i then 0 else
    if i < 4 then
      if i < 2 then
        if i < 1 then
          0x6140c2804a00110e8001cf93018201d42204264004400a000d018c055c6c000680c90192d701adf81a100405d00b9c00800143c0001a056012d801000287800035adc35b76b6c004c360006000e0026004402d8131014002a0040007000f0780018004000a44410032186001015f0010023c006420a08822a3001e0b0400ca11021320dc41b4836106b018821e005000880110028231004621e443b0410d668690005000d001c005000a030c00c0028003800a000d0618018004000a014202841a4004c819903a207240e0c008888178010a005400aa20110f04e008900088011410221a05e014b0015002a280443c1380295002200444408868012002400481492c080090024004800902924610012004800a001500244308050007000e001c00558c0008015904900318147318001057c8af8d5f1b58d1190022405080990122022409082c808100f201c403480a106000d7c468a2914498c00112018f8895f02bdf3180022006000c00180030070042c00c0018003000618081062bdc189430bc617888421188488a0d1413587406401d108c13d027a04f280c404c0d881b800320061058002001a0034006800d0c3000d04e8004c00a0014110842289e00098013001e40e0048007800f001c0045860008801000200034006b0011120032006400c801930840280934007806f883a082444400c80190032006542100980190032006400cb0420120496aeec7d8abba038202409247d82bb9577007040480088247001c09180e0809800e0022091402301c1013044230c15d48040314001a004c11100130028d04004000a22640028040848c009800e002208f811e81c1014001c0038006800e0e10028003c69400401a50218803801c003843600044341006b56501be037daafac100106ac800380070224650001a896112c356144b6306004c00a355e016e02dc6600080014002230c400a1c04010044208815d4a254314001b101c0088011043e982004e204000e001c0879304009800e001c00400081c040100022004400800103808020003c0ad01641f0c218803800a355d016e02dca60008000d001a00540083300012002a003800c0019056001eae606122b9718480c60039124801003ee07d8198007000f002a006000ca130013572830915ca8c24065001cadfd5bf2b7d6a8e40c40480de80a5446e0680a8400a3df31e0a3c380d99488012003000615b681a10640216067800c8019003220c804000c8018002201b8018186ab5e187830f15b4118801156ce30b06162b6613100203b207640c3c1d9a61200455ab8c2f56ac0034415008800f0026004c009a9800130020006110c80101038026004000c221b0020207004c00800100026004c0c4089801000308864008101c01255ca33d000c800f310202201c800c800f001e42140440950019001e003c8428088015002a005400c8350004001a006408c000f410a022006400c801900320304450007ab18001eac6002a0850da74408880dedd005110a1b4c03b1edc8da538040210f9400c001801de984004c073001343fc87f402888543e300220044076a61001301cc004d10021ff0062214033406e2b1618464184048007ab15001eac5401a08521f900cc038400804680100026004c00980131b00028320c6418c830022072003064d0c9a002432686840060cc8199000486640e0800c185430a80090c2a1c1001ad425ed93db17b5e0d8004461180c0017e003c984009000e001c0038007094200e43a2d3c0047805d44c001e8745a77008f00ba85800415730cf51890003cc48008a1c655c43328640809c01300ba0175a71a1b06280018005402b80180022258004000800540030004453000780150030006000a826800f185832bc65821bb064201a005400a8047002a348003401c003869b400483440068026004a009001184e0010
        else
          0x26004c00c801106a002830f061600190022614003800c051b06400060390006851a01b633e464b8c6000f0026004c009801318c0028006000c0018002831800500088011001a004463000a00b60a3232906188c600100a22dad11f323e56018016dab9b56c4c1001e01c40111f223e347c88f8c3c0009a3e247c28f811ef878001447bc8f751ee23db0f00028b5ec9c80c4a27bc1e0004c9eead7a27b831283c00098c4a2720b5e49ed8780013001e0aac28081a20f00026005800a0016002c3a0004c00b001600200058b80009000f002c005800b1a8001109e6004027b00145c0001213cc008001009ead80002427984f400200035d0000484f3002813c8006bc0000947981384270a3cb680800c8f2827084e14792a8100191e3ad6f4638b5b8201889b69509da0048275840910909d813ac01904ea001b0080050006800d001a30880400098013002c004c70008a21c15ac8b58c9d7102c010001e003c00b000f1c00226b5796ae84c8098e61200449cf139e001a0034146007938f271e003c007828c00f273a4e709cd939a350001e07b400680a6002cc06004806f000f0254005940c0098016002c0059b458494006002c005800b368b0c2800c4e649cc1397272c6a0003c0f6800d014c004980a00900de001e04a8009281401300240048009367e093000c004800900126cfc18600189ca139327244e44d4000780a5014c0034006b210012014a0298006800d6120024004800904bf6d02600445000a801500240054d400078015002a00540091a8000f475a8eb5b37b66e0a05028004c00783620032c402041b342398472ed99c01a402001a003411cc239030420b1dac47d86250c4a0039026004000c84660032011602c00c80190032006432040593012600380c701864400b001e0058007801600b0412109c007000e02d64d000240070014001c0050c01088800e001a0038006940211200280d6c1ada3687004022005494312a12540030484c700928225084a04b00805800d001e0fec1fd99800110028005000a00146300022b350618ab74186270400400e5000e002000517000070016002c00380098682012002400400070012228402830bc652234d18541a04034624917c6c5437c4007089234c01760f780098e001140028d57810c00381980020d8881ed822507b4b040041b1083d9010c0f6150800881b507ac8d240db200a11200500189b0eb61c0c102120034006800d24481c0804c00a001118620050e0800803d402a6b2f5125988800d88e8004400883d34c4002711d4007000e070c988004c007000e00200040e080080011002200400081c10010001e05680b20f86109201d22011a1234100be2030844006acba001a0f34c02108800d597200341e518082110024004800900126c0001447d01d82cb259621c0804c1d791f45960b2bc38100980930126004400728c0013074847b56572cad0e040240e601b883710026e010029189be87237ab240194007117f22fc0db88be019800958cc308c611ac652248024b1908b03e717ce040340346180c30196032c0140886800e001c8bb0008850110d001c00551758011050221a00540070015001c1e000308970caf225a3104e20007b5e06bbed778131212010e192e005000a00140c8401ef981f2fa2db90c6071004d16d3e5e7cbaf9708d0006800e002a8b5222c01c400c45b28b6116b82ed70800220cd4199a2d60028c0c003400880110022004580c006001100220044008bc0000d88ac8b49168b5d443200180cc0197801300260114450008801100200c84d400078011002200401901b0000e002000400098010340202800600388071058c0e40034008801100220044700807000d0026004c1488e02014062c0c58009a2c50c480280034009801301743808050008801100220044700807a2c4587c00456210144112
      else
        if i < 3 then
          0x190436746ce8d9d009a0265b48346aead5d58141404c34616d25d56b2a428280980c901920060008a8600135d4eba99752868500e202419fcb60aea45d461414048008001000200041a80008000d001e19cc64198600100020004000c001160c0022005000a00180022c18004927024e149be937c03280a127a001a00341d80c1101000ea19b000c001808842180e0c334810a04443180038685865c0cb6003c0918070cf90cb4196400780a300f187eb9ad7378c3f324001c194800724bf0ca6a4040283290015497c194544080545370ca0193dbc121880120030006000c02274c0201514d400700156f048700048007000f026c004c03600a0023001c005400721c0007187e324cafe0caf018421e57d0afc95f82290602044464b801400280040318007bf7d7ef8fded2538a8200c494a929525303f415002189295252a4a404e2520043002581ef0c4c167c0f000a0015488a0ba410d91a000d001c00e10e0021b23800189264043a4960096780003831402ea8a509260a8008680180030006000c1e0000e0022005000a001464400220234307860e0c20078005000a80180c1a0034620087b7496e90dd1dba301e0010001a003dfb58cb0360001a0034007bf6a1b3a6a00030007800f001e003c0f000906058a3e182800880e010f0c0e006000c0013540401a1824304c51d0030058043830380110022004d501006451b0c0a182000a81a010d0c0e006000c0013540401e098a28c8606001c070043030380110022004d50100700130026004c00981e0003001e003c007800f03c002015f9241ae315c605c0003405f24825c5eb8b8b40006057e48f8b8b5716164000f017c9205715ae2a2c4001c15f923e2e295c50690003dfb1a47748ec3cac50a008ae1f5c40308c611901501200320038008000f4504026006400a8014001e940804c00c8019003200643c0005001200240048009078000a0024004800900120f00026005000a800e00203a0003c0080015001c00407800070012001c0040007a2801130024005400a000f4a00226006400c801900321e0004c00a800e002800403c0009853e055617ac25c878000b001e003c007800f0f00026561cac315852b081e0004800785e400280050b02007801500200064008031100e5c1e919400785d72220224b83170715662aca103404800a801000240040184807370c002000381070160112001c003800a800e350001e1704007000e0b861c8004c00a00147e7a32bcd00087bf3c7e78915522a1b00011002000540098013060a028005000a37070026640044000a00146e0e004cd00087a45348a00ae815d03a00146e0cdc12278c4f20740028005400a801d003a6c0003000a8015001c0050e2000602c50b76913922683a001128f651ec61f8c3f3600022003c06482da0b6242880442d605ac003000619800090015002a006000c03a00117e5cb7d96fb0c2c0340220003c007000e001ea01804c007000e003000602c0086000e001c006000c068010c001e006000c000f500c02690f1b7bb6f689cac80042800805a30026004d850008000e001e544000710a010d002200442cb059871000180060a87800f0030428043400680140026004c60280a000f001a004c00998050142a0e54196f695051e0002722d4182830500602280444a8215032a04b7ac78000985870b1090c000983420145bcab794a79bf180628014004000836e105b4c200431215857b0af690a8980085241a4834906d20d84e00140ae015bc00c00110908228b721f852dcb29664250034008801100220044342006adc87e0ab724a59829400d5b8ab7116e1a40c311001e15300070015002a00a842c0068015001a007403c00a002e5b5ab6b16d5801a10c899cdb41b67855445020260038008001c00300b8000c2ab05510aaa15511480098013010c0034006a802111
        else
          0x714e0040007020e02c202400380070015001c3a0003c00800150026004c18900a00140028e290009990011000280051c520013340021e003c06482da0b6242840443e587cb00300061980009406b5becb7d861601a0110001e0038007000f5022026003c00c0018001ea04404d2ebb6f76ded1395900085000d0028004c0098c12014001e0034009801330240286480c8fafe02a0a3c0004e49701ea03d400c0450088991e323a54097ef8f000130b0e16212e900130682028bf697ed405d29e60c500292e707bf0f7e973498008505700ade006000884901145f870140c70afc6212801a0044008801100221a400357e1c04b31c2bf1014a00687b20f62004d2df8038114809301212df4927006422716c62d8388e002000e044800b00160020004028a0080016002c004000805240108b5d16b5c4680150070222005800b0015002a285003c00b0016002a0054512007c5ab8b54e2300068038110002c0058006800d0a28024005800b000d001a149004a2d445a77116005001c0878016002c005000a0a14011002c005800a0014144802204343cc800f447e00e044c0d281a50f5e004c064804c5a38b45167c00a003810f002896e000a0019084a01600512dc0014003010540302ca81b10e0a004c818801800f00320060007a0380130028005000a00141460022578cc64148a2e94001c44c00b0016002c00342a20038016002c005800a0a84007002c005800b00100a8800e5d286658ca418940094440ba51766192e31280128878016002c005800a8a84007002c00592d286cf018820e005800b25a40da0031041dc2c80130ee4e170461009b86000261dc9c2d88c201370b2004c3b9385a218402400406f88df10020040c448007800f001a0041d0000180151be237c400804031120eba325d11a25570b0402600640d000190030408442c00c2b6d0030068409088580190030003400a00350035ee4bdcd7ba3f850c42016bdc97b9af717f0a18440306188c311862005021c008383506060c0c00e8232011003200401fb80135420018e0bc3988731002a04c4039c1707300e600054098807382f705ce0b1c168c3000e0e621cc1c1600151a0201c0050007000e0028261004470187230e4495a46108058c4a0058bd457a908700137fe8bd257a417ed027001c89240fb81f6001c04e003800700190032003809c007000e001c0038007070800e0032068000c80180142216006400c80190e14384003000c0018003001ac7100058f084aae367470182700120362006400c001910e0020006400c8019034c384003179a01064aa60034d01008800f039e0b1000708380030028004000a00103c00018bbf5ff1b7fc6ff6209402d77ebfe26ff8dfec40a80637fa6ff294f529e102500b6ff0dfdd29d2539202a01894dd29ba5364a6a809402c36a06d30da4dfac01e003aefa5df0bbde47a803c0074a6694c80ee8c3c0c2021e94c5298032a1858184043dff02ef45de6bbc889800906b60020006400c811110c0d6c005000c80190222218bbacb9f06c45dd40618048b9eaee90d84bba00c30090363002a00380ac0186013001c0d8400a8245030c0260c5461fac750080648003800982ab00260051a080080014005800512908854013001c19f800a823e030c028005400a8015001a19100500078c68008031a0450807802400489470007070100e6f9c005400a816a660001cdf3406f80df6f92b04004128c2518435cdf2c628009bfda5db8bb6cb8d013100e001c0038007000e0e0201cbb0861e0c3c56d046100457638c2c1858ad984c200817022e0430f0b8298440115d7a30bd5ab000d104a022004c0098015002601c404c0098013001c004c03a00980130026005000980710136f7408e011c02385084018dee805400a80150a08803400980130020004c03a0098015002a0040008050a010
    else
      if i < 6 then
        if i < 5 then
          0xc09c9c4a5800e424801cc4f00068c2f29aa20a804632439d74e36e75c08b0072676128c25140b3003301363080034617a6591054022c4f000687cd043420a804449f093e4e260039882007316662d90578ce781c0112001a535400c800d0070210c51ce233146291240580383290015002016c9190004495c295252a4a549320012624c00407720c41047001e1a5034a3991029e680404434a06947320053ce0080800150d420054049210600e0a8015002a005406c000181c4c38986d9001cc41003841088210db20b2589000700130026004000981901080a8001802a005400320210007536a000e00c0841803a09cb11337569b3c0930070015002a003c00a8918008730ae61231901dd0c42006003c3b3883e002058400306f88df10d2c1a58b80009255b4ab6e5aa08f0a21011001a078400a8015065001c30fc61f8c3f002a0ca003800a8415002a00550090868015002a0ab400aa01210d4d6e9add35b26b6502402600ec01da6a34d441848028009001200202308405087b95f0024007004ea80810f0024004000902cd103021ee5740090019013aa02043c009001200202308805087a6b0002a1e6c00ab01201211720c4000ab9570d04014005400980131156980043c00a8015002a005431200a00100028358a088060810f002a0d8400a8015402421c005400a811d002a804843a4a688b0115822b028c008494c115c22b0456050a0100038007000a88ab0d002149a9935281290252184805020004004d469a88309005084610149a5934f829010a6176229985d30b90620214211840526964d2a094042800a817804a607d4188085269c616e6c1809903120110024383c0068caf0c1021e005400e01f5002a0450428423080a4d2c9a54148085089603fc006534680c210b0026004c009801330042280044008b93e7278031042933f0886110c003d3080098885110a0044442860410a001c00440220044018821499dc00a00150028085803d339267181d103a8609009b08d611c99b461e03280116100c20c00a0c3108520201948316801000a26040420015802b81b669f0382007305960b10329826860210c60aec15a064b0550c20218003400e0010001ac00c04932126424c82990140900981dd0654e4800e7861010c001a0064008000d6022024c13d82740c6609a18084302d58838723220dc301086262f4c5e98c53183012012003020b0416a629042421917e0196832d4c4e8c0802e2fc032d065a98991880040013001a003c009b80010c001a01e44128825122402007d40fa8821002a340802c007800f001e00700c088999d033a637c4ce78181112339102dcce53037221401c01280c5a616001e0e0044d80f8c68100a0034498008c0a98151029d306948100c002a9114174821b134001a00383fca1c0043627000301232603011a9800f0000705cb085314a13010b0010d0022004000800105840020005400c060d001a310403dc6c38d771ace3540f0008057e4906b8c5629170000d017c9209717b0112d0001815f923e2e2d6020590003c05f24815c56c03cb10007057e48f8b8a58071a4000f812897accbaa2ba1430022023e2f087eb0022038403c3f480180030004d60008687ea0fd5177c00c016100e0fd200440088013580021917740478551002a06840343f480180030004d600087805d8bb61fa000701c100c0fd200440088013580021c004c00980130026078001c007800f001e003c0f0008b0081846c0246119016012002c0038008000f4502026005800a8014001e940404c00b0016002c00583c00048012002400480090780009002c005800b00160f000261f94063039f04a61e00024caf195d2b0a56103c0009000f0bc8005000a161000f002a004000b0010060c01cbfe12f1800f0fb844104497fa994a5fee652420d009001500200048008030a00e
        else
          0x8d951b24545c6c843800262a30544a87c001c0548039da8800e001c0045680001bb50001c003800aac400032a3e7dc597a9f7302a401c0070009801313160890451d9f80a6001e003d9000893b3e14facbb5976008511300280034fa98c30183001a00446138015186e070042844300ec01d805996040070011002400480072c0800e00280034fa90103183001f1af635e46bb8d74070042c008801104e000386200878014001a02500398d4000e002a00540a6800e1a0021aa180007000e00282508044015802b005600ac0e20050f861f0c7cd4f9a181200e0026004c1800694302401a005000a001414a0b00044dd8bbb1750a2a1401e00058014001a00441380c05013002a0040007800f068401c005000a00140026e10002dd6fbade75baeb70360005000e1460003c008a08a00d0032006400c8a2b0380214eb31d65baca75920348029d643ac68d531ab030900a3ac7758e28a80ef86300080032006400c89e50380214007000e001c144e0700429d623ac414422894311005801c003800704f301c010a7586eb09d60bac001a40147a68f4d42123d366820038f4d1e9a84227a64e04007000e003200701fa009210a1440288140a026f0c6001020304063ab500226100438406080c75540038c4008680120024003800898c0011001a004c009a8070380214004c009809301f6630004050828045008285c7040068014002022fc00806220141428004800900124c400109ff93fe826a04e01b0002c50827fb4ff6283c704007327d64fc9a1cd7480e10136ed2e3d0006ba950c202109fc4f40327583ec006843634a3a9375251a4d06100589bf137e1d11d4a0c0a0107522281850303c8581002027f93f83a908d22889004dd478a050460ea39009086884d4fdeea36347a224013750c00500068a03580401aea301e40a021402870000c007801400289fb4e010058806100cea100088c4010e100c2019d42000e190021a007000e001c0038f000020008800e4fce06a807200a0c4a18469f5823a040e0133cb8c964617800d3050022108c1068014002860a0044211808600280051414008ba7874ee08481f3b0c0008002800502b1825f1980014279c4f3ba760af8c1004384f209e474ea15f18400868012002403601e830c000b3cb6c960617800d30500229f25d383a6f027207004280070350002a005480c0878189002200440cb1c0010f00220d4000a8015203021e00544438174002a071002c0d101aa01b00f403600058010001c004400804e00101390271c4e301b901a401424fc49fa7b20026031405040488094f64004c06280a000f001a006400e181200a186030c06581492052401a0360016a7b200260314050007800f003200718090068525003200340f2215000e4f4119b93d03a5a7004016003c00782fa74aa45004393cfc66c4f3ee965c08004000f001e0b21d2a114010e100c00700068905428401cc87461e321c185e2140444021001405f6005042808889b013600052333838010a0026005400a886e380021a004000880111882780003c6b18d631ac6358cd80008800e001c13edd1f1881014001c0040008000e4850020c7dc4cb31f61324111804024200df001e003d012809a6291322264000980330030030004d3be277b406400698a44c88013132000d800c00c0018001e006051008a00180030003c00c05201140f7600dc20a84051e0001800342378013002620940518f4b1ea1846308c812809000f014a003400690250120028004000a00144c0201e006400c80374ecac80043000e01760026003c03088a001812d89d6049008c40131846003c008000f261002419840df801300261094050302860500269d34c1008a09611014003c009982401400382074007800f2024218006000c000f00301c0042003d0145006030f0190088814f4e469c85314821210c
      else
        if i < 7 then
          0x26004d4be297c059001ea5d14b9297052ea0f000514b6296b78802d400a2809a96a52d22d41e1f828501352cea5994b2a96407800242d1c5698b4715a60f0002c007801311f82049809007000f00262d1457f301200d001e004c47e08126024020003c0098b4515fcc04803e197c32e865b0cc01e0009b4086812d02106681e0011680ed01da0320cc05c0022cfdda02b40541960d800454ad295952b0a5701e0008bc3016842d045a02160011001c0038008800e05802140038007000e001c0e00429e178b3f167c2cf515000880110022004400881c010a0022004400880110680214004c31b863700280d80045e16bc2c785af0b01e0008a9578656d0019fb81c80101676cffd9ff20c206c0022220947a067c52ac27000400088203002a0054102885008c002a0044548034010a002000540088a9006820149b4105fb3fb78520b2003d9fd33f952a6cfdc14088533f667eaa5499f9814410a7850f09de133c250780022f04c06f80df528cb02003c01d8556001e155802b001858d00271c90009805600386330c60a54c31702c802600ec2ab000f0aac045800c2c680138e48004c08b001801c0038007000c8c1200e86150c40701c30902c80262c7c6f88c49163c0078048395000e77f82c3c0c9006c2f040c0ce999d292801120032006400c80196280016007000e001c0038c5000204da829110f221e40c9001a90952128145dfc8164013117e22fd487001c028822614c8299290e0032051044d9c98cb0672432c008d006bbe777ccef95def0158008001e005000a28f812c002000480090011001e44280340090012002a003c825007801100220044008831200d8e251c41de08ae302a4024007000e28dc0022192002c27384e777762ae9844007801c0038a37c00a870800b3fe832c07009ff3201421a30b2161839266c63060041dd78124775c2b7d504005bbad0134eeb056fac0800b15bca35d46b000d2c080100040008000f1434050c04d9b0b36115ae10543810098ad6593230c4402940a010001e003c00780105600022003c007800f0028b4000400098013001a2a1c381009a8cc51987fb5dcf068401315aa034813103d70c600151c0637fc700036a051804c00680130026ee6c7400078ad315a6004d4668684014001a004c009bb9b1d0001aa3314661fed77341a1004c0088011002400483a000446fb5188a311dc83a00011001c025014f065f06900171be5461a8c3771cf0000400070094053c0f182a4005c6f50248026856826040088dec049004d0acf4c0801007d40fa8015001c1c2002c046008c00220044324005800d001a0044008b140012154ea305dc4a8c00780016004400a8acc8de20548038008801100220045b0000405000a0014002803600008001a0034513800d1680022cd0d9a133416680044843999fb33e666cccf40890870f861f0ccced99d191000e6672cce599c3b84311001e01cd45d801300280a0842c039a8b90026004024108581d103a2005456218a0014186030c00203335322001c0ac06858f863f9a2448038006800d13cc00346a00080ac01580ee0000ab10010d6658312855e147a0148226a2a1455a8a7514c1890050406080c4e9a004cc1400a001c00380071dbc01c200b8db22ae006f8ab643800111b6455b81b6156a870002236c0ab8156e0275c400043b75012e005000a24180108db42ad855a831f710001000440088013002a1a04050006800f1520004cc0280a00110022004c0088681014001e003c007800f0c4202801c80528a4607786500038446898b154e004430a00542958528875a14b03c000a76d4eda5db43b67428802600440088c2a15440d100280088011154200411840069f9d3f387e6cfcd114201006ae03980733b5e0a88014cc0c61e1f86510c050c04407300e6012801ccca00073b5401be037c06fac0010e
        else
          if i < 8 then
            0x262205212800e430401ad025a4b3d2742e45060049a4ab4947a4c85c8a0c0090be704982f985eb83c00117a38f46de8d3d19078002200480070012001a0720048009001200220034164009000e002400480068348012547a1a48009800e048421c004c0098013001e308404c5ef47c017baf4481c00868013001e0dbc27eb28000f17b8250c0fa8b39650001a00340070010001c2a1002a1cbb48569083128090889bcff001c11fc23fb14000b79fc004423f847f6500016f3f4008047f08fec50002de7e001508fe11fd940005a15942b10e521ca0c0501379f2f3e1e7bbcf60780024f3d5e7a3cf379e40f00045e78bcf1544cf3c06408043cef79dea899e770c4400879daf3b55133cec1c02010f3ade753ce979d00f00049e73bce679caf3901e0008aa255448a88d511000f014002800344a9058d194001600500068a570b1a318002c00a000d17921634710005bce2001a00345e4215000879c200340068bc74520010004400885ff542a320402000880111782a8547008042a125422a84de6683a001468f8003c634000f1700022f32c0068015001a8e0004c6208caf1882003c1610078014002800540070e8000800280050007000e1d00010004c009801300260f000480098bb501082a490a08050013176808c02aa228400a00262ecc0420a924282014004c5d902300aa88a10028611a14768e2d1c0a02809099f153e267c54f83c000b68d68511a35346906a001d1e645d48ba979668a2002c0e88573029c034c162004479702482ea23cb244200b0026004c009801305402291e4c2aa05540aa8e40003400a08cf53ee00502450058015002a16e83479a80011001c00380ab8014360001ca7cd4f929f153e00f0002c57e29ef53dca7b82428098afc53daa7b14f6044501315f8a7ad4f3a9e70c0a0262bf14f529e953d2141404c00980df794af29180280909f413e823f23c582c200b0022007000e001c1700022a3d9a2c29aa793c003c04c620a1321860d14424c006bc920478a7285cdac4000e791c05a94e3bc8d501401a0034006800d07e60d0404c0070011002000381e0008800f001a003400a10d0011001e003c61e000f01b0022329c6160c31422e124804000e0011002a004c2a0809435986b0a6c61ab800f0130026004c5c78b8f028a024004c0098b8f171e0a140484248b8e171c0e7c2a100989f517182e300210682013109e2e285c503cf0a84026a6a5e3d29aa6868003c04c6340caf192e83d8229007801c00202e18008320010e003800545c28015620021ad09c612342a00206820039a148c9368500054c84006c34b186e8389a1214060128ee51dc45bb8b7a3010220260800980d810964d0000c4a2001301b0212c5a0001c76f8edc2de45bc180810f130427f400989fd270000625104fe801313fa2e0000e3b6476b16ee2dd8c04087098201b0004c44391c000312880360009888713800071da63b400fb08266a0000c00809d8001c2dd41e000a001006ee00381e903c00148ecd1d94049816b32800060f0400a8b7400220f000501da801502a600441e000a065202d2004c009800d1140c5a23a00098013001a228a65d4cba996532a60104505b80b7012fa00380ac0070b6f16de25f4008829800d15302a604be801002b00202db45b6897d002a0a6003c6120c2441bc83740a50070c9319268370f28028a00d8eb429c05b58b6a50102200038007000e001c052803a3ac0a3016d22da1404087801100220044008828a00d8eac2a945b38b66501021c00400080010002005280423aa088912842d954040868015002a005400a828a00f002600394c90010270001a004c00880150aa88510020009800e00202a4914080429835304a6054c383c000b52fea6014bfa9800780028f159e2abc5478a60f0002c4a63c5278a2f1411c0006888104060c85e250681008
          else
            0x43cb5562aac0008021210e8794aabd5570015022421aaab55562aab55540f000444de857b13d82bec1e0005836c018a0b781b083c0008001e00640078019078001000640078019001e0f00021550aaa0553ea6141e000409e6001a0054571190200b001a276000aaa9e183001e0d8400882470026145004c610aa9c1840aa6d1c00068019003200640079c200080c5aaa6860faa99470001a0044008805e5530308402060e800f001e003de0000681295520093c296234000e11ee23dc00aaa8c052401e0035545838955148e0003417581675512059d1c00068010002000400080152010002a005400a8015052401e27380b5016a7a9c8e00034175aa7c0614150d1a000701f50716a9ec2a1a38000d54eea9d9537aa7507800280050006800e001c350002000a000d002200447400040014001a005400a8e80008181ea9d0605aa73078002800380070011001c3500020007000e001c00387400042a72181ca9b860683c001418100044008809338002100044008801100223a0002000a000d002000406a000400100020004400a8d40008181000440088a90380021000440088011002235000215362a6b54daa9a880380a0a700038004c1e8188100b1460007000980d830880162a9400e001304a2680402c444801c002605d0c820058c0a54cca99c604800f014001e003c007000e1a04028005400a800e002a3a00020604000e001c053ce00084000f001e00380080e800140028003400700101d00010003c00780100020340805000a000d07e80fd06090068c020c750eda1db0e8000f001e003c007800f182401a2d745ff801916be0b10020008801117fc0bec160084017402e8216dea4330000d051008e8007026e1c4001632bd0c4a188195e710003c657a187430e32bc3600078caf4308860c6579c4000f5488a97552c80191580010005400a8015002a1b0003c007825e064027785600058015002a005400a9c4000f8756d2c1a578c2f10a402231286250c4a18d00f0004c519801312e8004c00e80a015817e6003c007b28000f05a2003c0cf01f8650001e071c5f70bed11d0003c0500098aa71466004c00780a00110022004c00982a1013874ad260617b49710a40222fa85f52a41001e308044de973d2d7a56f4b01e000980130978a8fc00aa30200e

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Chunk (i/128) >>> (87*(i%128))) &&& 154742504910672534362390527

private def growthGroup9Chunk (i : ℕ) : ℕ :=
  if 4 ≤ i then 0 else
    if i < 2 then
      if i < 1 then
        0x8958b5889d693a6241800cfb8c9d113137dc24052011b3e000d001e8791c20002049e06a60ff51d6250080991264d909b19362100b00812349b28ca722b2440602e448936426c64d88402c02048d1cec329c8ac940180b892a8e641f6a396449001ed9989a31345268840508191c3ad2b5a4eb4a8b02009365025b24b6096b92180096c9e4b2061f92c724600091234080002946da8d00026246042901fe8db51a0004801300280035f572c008047d564a1c946928c2221008d8f4938927d24f65004441b1d927124de49b4a00888448446a20fb81ca28201136c580e501ca362b4c002248d28678acc7184640284491a50cf1598c308c80508944731d7c37ed65e168000d6c34003c0078c23401842311c5f4a3e932434430042a2383e927d2231688600849217242a47a490a0e080046c2e48286520c793440022d8589048c2f18f27080041b098c2b23fa30ac924007360f23ac30d474d90c20106c1c30c48ea91d43804020d8348e98c2f23a468100451918e3218744740c4100823221c6430dc8e698420106c10472c65211ca3804020d81c61591c8238e4308041b008ed32330465c8c1008b600231639d88c491820116bf2462c73b118923040220db08ba117418d0412044517f0d641ac845d08c4004b5ee58aeb16864f110110d6bdab16562c0c9e210221ad7b162bac56193c50044351750c2a193c3278880886a2e91854327864f108110d45cc31e464f0c9e240221a8b946150c9e193c50044362301115589800c11100854864222838786918d4001088be33e464b8c792a80020d76814983240674864001222b2c4a5896873d0c800635ce01d2b114192214400c88aa090412080387100009115012e025c004ae400012227be547ca68b190e0009c85c5870b0ec883114401288960c20184801142880248ae087910f421e6428401115b90f221e043c489080235be001c005400a21a0004888e06040c0be3f4d00019111816d82db7c7e9a00031ad5a2a8454e8a991a00064442439cb038701a15000c45403da46180c30210221a41ec83d107820ea3c00025ad0106620ca4190860087a29118d031a06341e0000f4520327864f0c9e390001ad63861d0c79193c70004262122bde57ba8a11019007357d1fee3fcd5ea90c40116af63fd07f9abd22188022004c6ce8e03033a80c40111390c3a186e329c860086441557643e9c73e94c0010882608ec11d0f864d0001b10486520c2f1f385a000341140c30193c30c0941006c4061d7c37ed5d4168000d6ab4342c6858d0b208421c30a07ad8f5a1eb22c04045aa70f551ea6f808980085b54c1e9a3d307a5903200e6a92f7ed5c5ab8a246001cd5187838c4856f8401c045aa180141be2003de0000843fc1c023c34784900701087f63bb87030c7c306001ed4fc6ce8e03033a80c4011a9e0d9d1c06067501880243f57baef759eea938000d02b8320863e0c7c2802218d4ac64a8ca418f85880035ee30e671cca39884808860e561ca2392c72280e4004441c38bc71f8e3f2430022883870f8e3f1c7e44600464180e321c6238c4451006a20c1c3e38cc71991180126a3e38047008e012210422d4707080e1956565204049a8d0e061c023814e02005c82c1be8327c6f988700046a3237dc6410df5226001b0fa46d50da9562e59000321f08da21b42ac50b10006a1f8905036646cc126000a6a1832086410c82238001887d86418c82190645200310fb0c831904320c86400634f37b34abc95789860011439832a06208c41244801ed39d0e6aaea00fe81c003d0e60ca818823104922007b4e219ae335866a112100d69c233086343d8c260021ad3846610c687b184c0043240e8cbb197232e098080943d200b0003c00aa301012903632dc65b0cb426020250f44007805500208c0404a40c8c9d193232608a080643ce001e012000aa14100c
      else
        0x70760064006800d4602006e0e800c000d001a8c0400dc1c1846308a31a0982001a5791846325464a982010b4af0308c7008e013020219161c00800100020f00000d2b70e061c026058e10001c9101c143828c030990007704c3be0c0398092842016959c6118c822ffe608042d2b30e88187e3c1c8c100880130028005062520320124ac8308c70297fd3020218e084bfd97f97ff0460042dc102f4e2fe45fc4894007381f5e985fbcb8d111800e70305f9cbf317e52822019241877d97c51c0a41c00462bd00190e163b91038008c9042f865f08be090700118af2006077200c240e0022e0495bdab7a1e10d0080424808efb2f6c3814838008c5760032069c77220700118aea5ec47030c7c306001e954464117ae1cfa606000dc078f071e483c90f00001830519043814783903201270163090015b5294222018e02c612002b6a52848402dc0397952f28bc8c814801c8f82f165e24bc38832010700457906241785201c022e000bb7176d5e10406400c2ab06ee1862bc09300801b7ea5df2bbd8ba5a0380078ac0bb8c73e8e7e2b00021157814586bf195e9c0003a2ae8ca4185e5cb4b8000703e3187e34a061f930100e6f86ff49769aed2246001f154dfde3fbb7f744e000362a9250049fe9409034008c55149f893ed280a0680108aa0940127fa4fe40d001f153527e24fb473881a003a47496e82dcc5b90838001c54c0d381a70337a06800e49f25b7065396e02e00024de70b558ca42394700404016f2e9529152394840885379b19d25a90b51906101000260060008a4d840d0006004c00c001149ac81a000d26910f219072384834001b7922cee59d87d3946001000260060008a4d140d0006de24b2d965a19a84908031a71165519ac3350891006a4c719503104620922400f6f10873573c807f40e001e931c6540c411882491003dbc396502c9e33508a1006453d186a397d73a968000c8a78350468eae732e0001914edfc40c48194e7800028329000e5cd8195148080545372c84590510c21880128a6a003800aa218438002492e86410c821846460404925b15882c48b990c12001b7802c043da4afd118400d6efc57ec7b495fa230201b23386e312aa2554210843a2988c411846308c821087001349229241248221010800269229244a4894420210dd146578018001c8680035ba200111f0c00550e000648c82b345668acc928010a8a1417bc2f7a473450021523186200c402b2e540042a284802e005c91c928008545048a0a91c5238200d0126e5e482467c958a380801edcb49050d0b2ae86804039b95958b185e5628c82008b7182b103290aba188101004b645ec8bd917b2604014dc24aa21544917c4c0042922d8d0b187e3090b8000737082a7efd0645e108810b48b230dc61f8c24360001c16e4006800f0028e40000c2dc800d001e0051d00001c4ee488c16c02d7a8a000d6dfe5499f9895252822010dbf06340c6818d0780003db7748b49168540098008536ef0b241640007a0a0111486853e07918f50216001113716f4ade86dd08c00429b738c481ed03708d80008c4d97e24fc456eb230200b0892358c6d42dd02620010901d6d9adb128fa4a4003226736ce7e0200b914080985560aa2155401722900136d9ab6bca42948644c000600d0a170e051904414042801a142e1c0a320882900536c1289c5134a26130010d6d8a31a0a258e0524a001edb04a25144928904c0042db5c8c371a1634a0e01005b6b918f832546411c0200a6d7231f064a8c823800214dad464d0c9519046400429b5a8c9318f23278c80085b6b9187431e464f1c0200b4520327864b0c82384001a8fb86410c8219047100031b5b0c9d18f84fdca2080636b5187e342c694190200b478ab5b09e03eec200641613809de0ed62776502202644cbee55ad2b5a080a40236915ad400411dfa00580b
    else
      if i < 3 then
        0x764a31286f89f36710001aec6cf92c25c84b66c00029d881f01658909388680043b043ddc327a11f90d000875de7ba8f710c483048022ebf05244992001ec0c000dd7d8a47001c00399800068013185832bd95d231000d75d4cac1957b2ae41a0006a0a8f570ca729127008041d6c3297652c7a94845006bad73d40ca4d94892c00088d43083d408a8104124022ea99407a80f931483080440098a1b1860a039062004469483f107de4c420c200b75225b8cb7180395810020ea3001c839c1414870000dd449c353a0479ece010073a79185e329065212101088cfa32bd92809d7430021519ec657b24d06a085004293e20c68192679348a0085467a195e00ac015a1c000a74cd075cf158e05213001b19d93ddb23d3c46834002a33aa7b96476787d06100541cc3c2c784cf09089200a8ce4c8c19178e03418401519aceee8df18370e00802e3381ddc1be306e9c08004466b1894668e0dc380200b74a706c87a80f50212401b19a990db21a64324c4002a33483200c4cc86118800546661ee63dcc95590c010a748cc8399069dc62620014e908edc0c973b6e6c00029d1d9da83b4f06a4854001ba360056765233120c010a4edc38c87008c9530600209db4c380e0618f850c003e32d31eb7432e86d809005001363b675484bc202300392d6607871b957e1e000189d687008cf919f240c403c2900c4118823d40e10004000f29a65214634102300a12be3104cd11d0d204c006e7dd8db1cff1882484803dcfb31b5188273f8909007c96439f6c6c4e7c882a00b8c9a70960bf12ab20540169cb0e611cc0397e60a0045cf13196632872f489200739ca3952c5fa0b09c10008124a71c0e378e0523200109bf08cf0c3f187e445003a0ab9c5838aa7150451005b9a718d070b4634120a00f0026522ca6994d346400249b9c6859c1f1bea460802dcc686430c84e6310c800446381b3a2328478a222003730c332063e1b8a2c02006e60cdc31b851990488400dcbe1b6861ec6d9c815001c63136b26d62097102410a72f2308c6178c2f30082152548daa941d2e9a3040431cbb8c481bf630bca08086396d199031f0da0962000e72cc308c61197cb20a40240f8c6940c3f187e44a003910c411619a832088118018013115e30f061e2118010002622b461e0c3c42140209a60d8294cd192e700043e3098cf1246e3290c88008b93d1846308cd6991050128c106abe0731aae282801899a0d511aa1610e580802932c0d28187e358c8820873927002a0041329230400a72483804d268e0120b00100f8c6940c3f29a644180381f18d281bfe30fc88a00745f81b3a3675820a30200b8bee6789311a622548001ee430634148b1c1e484803e05c981e1c6e55f87800043908606a672581a110a00e002697f12fda5fb4412006004d2fba5f64bec882400e2e924718a0a91c100d009372f241233e4ac51c1000f6e5a48286859574340401cdcacac58c2f2b146440045b8c1588194855d0c41008025b22f645ec8bd930100a714a64d203ac8be21102120c00006800f0028e40000c180000d001e0051d00001c5c64bb616c02d7a8a000d7146549a0371525280c00ee282496c92d32384c00429b7787c603a8003d050088a5d429f03c8c7a810a40078b76bf797eeb89d460021516e602cc0585fa28c040242248d6522b2b740982003b8951ac636a064f13400077124358c6d40c82264000e004c6ce8e03033a80c804e2d087a50f49010901c00780130f2e0034006a00c11000261e5c00a0014401821ee1a4c59c0348066409400dc2bb8545f1cbe35818004b85380470088c49903800f4b1a54e4a9cc0202a08016e13ca9c9539803e541002dc271887310a620ca80801b84e310061f8c3e15010038b1a61ccc392f7c3210022004ca989531002080e0025c1f11492ecc3818982001b83d22925d9863e1304003
      else
        0x7adcd3410d1b4cf470001b201deb6b4ce87908e00035eb5800f001e3c911420042a7e433a8671eb2238000d9008d309a608c14468001d200d53eb4c018288e000363ea8c4a695cd2b5940007bd37694685dda5113800127a68d27d0bbb49e2700022f4c15230caf69328e0004e3e8aa45195ea9211c0009bd15873d0e7478f128400a8f86a8f151daa3a5a00014f44d51c2a37005c8a1002a4fc8ca342c8858ce20007c7be42ca003c006a9400117a0f0e590afa15e35000231ea1e67bcce8f4eb08002de68949228f452491c0008c7a519843f807a8131000886fe853c6e312ab270001a0fb49048c481ea0708002e3d18014001a003d610005c79917542eaa1bd228800b8f2e30f10a1c9ef48840171e4c017002e005ce4000363c8b46653d0b301005088479068caa7a1a31200a10f8f1ed1914f42cc0401421d1e39a31a9e868c480284340098c4a4488a555802809478c42742e80007ac4000f8f14d15e1b8c370268001d1e19098212f3f164504021e448c4836f46e74a05005c9e44242847c6268a50008790830bd09221232814017278908da119189a2c40021e418c2f423c8470a05005c9e04228844d0888b400088f04329d08b2115268001cf1f86242107373a502802e3bd4350686b0d3c9c0006c9dc41e883c90788b800088ef283d46341a23270001b1d914cd20df68468e000363b1a99a41bed08d1c0006c756154a2db026a280810e78c651e906d948b270001b1d3106c433d682e840842e3a5a97b7892a5e91c0006c9d4185e33c467893400118e5e00346248c494680022f06868e8d1d192e5c00039e090c371862329c9600078034224434a0ac5128400a781274645918c9362800171c8a18433c9860e405800de00207d0d722c558a00093bfd40f0ced617d1106003939681b9036b3b00b040070bdc829100438ec2608029dfd204a85c70b89809007471c6736ce6a173914100b8e36ce659cc290f42820171c699cbb396521a8504021df40df585b280a082c0043be485b0ce05deea05800877ae37d6168a0282230010ee94ff91ff2858258080344e18c3c1858003530800428c81890329c67c9610008856e7f94ff5c2b31c200151bed9a9b353856ce80004637cb35266a50ad5e0000846f5187830b0ff326040088de607f4007800f4d0002526dcfeb9fc8668e3c0002a4dc9fd43f9631a0a60007c6ef1596a2d8007a4c000f8dcc7f30fe9958b2380024ee1cfe81fd03f9e580803637428b8516f1b9d31000449b43f8e7f2c63412c000f8dca151145b000f458001eedec6119fc13f80650003a36c8ab318942ae50e000446d90a3437c455a21c00088db02acc28d0caf71000111b5c007800f854c982002d44f99a2334431a0b800053b733f647ec46fa961000876e47eb4007800f528001cedb4fd5000f001ea50003a36aa897512eedb1301009288b661ccc36148914400a8d9e0d5d44483a0401a022ed654400a9165f6881042854a32fb65f802f90a20053b54189431286252c0010e8d94ed3cfba3b564380026ed387440e888502740000e4d09f6b3ede7db88e00043b4a0bfe112461821c0008933e7dacfb51f6e2380010ed202ff815b18608700021da18cab192639f48a080946c43eae7d78fae11c000850d6309c64f0d252180214a1a86940d631a504600429d971f4b1a1637b88e0005003418d03278ad8114400a

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Chunk (i/128) >>> (87*(i%128))) &&& 154742504910672534362390527

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 18953 ≤ i then 7 else
    if i < 10931 then
      if i < 30 then
        if i < 13 then
          (growthGroup0 (i-1)) * 8 + 0
        else
          (growthGroup1 (i-13)) * 8 + 2
      else
        if i < 3107 then
          (growthGroup2 (i-30)) * 8 + 3
        else
          if i < 8614 then
            (growthGroup3 (i-3107)) * 8 + 4
          else
            ((let z := growthGroup4 (i-8614); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 15749 then
        if i < 13527 then
          ((let z := growthGroup5 (i-10931); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-13527); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 17356 then
          ((let z := growthGroup7 (i-15749); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 18457 then
            ((let z := growthGroup8 (i-17356); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-18457); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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
  W402Short.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := directMatrixGrowthGuard matrixProgram growthWord 12 21 i j k E || localOK 4 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (directMatrixGrowthGuard matrixProgram growthWord 12 21) db mask 4 21 i (rowActions i) = true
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
private theorem page3 : Segment 3072 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 3200 67 :=
  by decide +kernel

private theorem allRows (i : Fin 3267) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (directMatrixGrowthGuard matrixProgram growthWord 12 21) db mask witness encoded 4 21 i
  apply enhancedPairedRow_sound (directMatrixGrowthGuard matrixProgram growthWord 12 21) db mask witness 4 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 page1) (append page2 (append page3 page4))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 4) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G := by
  apply original_short_case G connected distance (by decide) floor ordinary atA atB near
  intro K _ reachable same floorK ordinaryK atAK atBK nearK independent
  exact direct_matrix_growth_search_conclude (total := 3267) (root := 3266) K reachable (by decide)
    same cap floorK ordinaryK atAK atBK nearK independent matrixProgram growthWord 12 db witness [0,1,2,3,4]
    (by decide) (by decide +kernel) allRows

end Erdos64ShortCycles.DirectDistance4

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro V _ G _ a b connected distance cap floor ordinary atA atB near
  exact Erdos64ShortCycles.DirectDistance4.complete G connected distance cap floor ordinary atA atB near
