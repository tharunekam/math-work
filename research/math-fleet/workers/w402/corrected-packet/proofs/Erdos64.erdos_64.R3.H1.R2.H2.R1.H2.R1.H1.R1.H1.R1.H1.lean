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
# Distance 2 between two marked vertices

Quota-preserving edge minimization keeps the exact marked distance. A finite growth certificate rules out every resulting graph without a dyadic cycle.
-/

namespace W402Short

open SimpleGraph

/- Any list of names shorter than the degree misses an actual neighbor.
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
        · exact Or.inl ((congrArg (fun v => G.Adj v (labelEmbedding p y)) eq).mp edge.symm)
        · exact Or.inr ((congrArg (fun v => G.Adj v (labelEmbedding p y)) eq).mp edge.symm)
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

def sharedRanklessResidual (idx pivot neighbor : ℕ) (old : Array (List ℕ))
    (layers : W402Short.BitParallelReach.Cache) (bits : ℕ) : (Outcome × LocalWitness) × ℕ :=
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
  let layers := W402Short.BitTriangle.cache matrix pivot (if old.size < 16 then 6 else 14)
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
      rcases mark with ha | hb
      · exact (congrArg G.degree ha).trans (le_antisymm atA (floor a))
      · exact (congrArg G.degree hb).trans (le_antisymm atB (floor b))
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

namespace Erdos64ShortCycles.DirectDistance2

open SimpleGraph

private def blockLengthData : ℕ := 0x8de600000e8c8ba5f51a4d7ead623424b8cedc0b6975971d3c78d72329df250c450a5672d0a440966be31a30d5c4a52c32cb25b8ec1f50e54111934e12d911a00002b102724f31264929c231cc982827afc8263900001fbd4d6e08ed955f778c205329f5bbc6d2a79000086b9e2d2f45981ee80383b4e28b4033754c691851d0b07b174aa449c06188f1848d2edd89e44fa0000b4359004f3e9e5149d2e90c862c0d970be9790000000082531d4a52596ab55c5d98d85a93337480000259b58554ad1cc7c1f29160382e1b9d56a25900001a0c88485120f8e2c664e43c6623d462dd4e96717765522658a02f1584acb13ae3f2f067170caa00006f3997d7c2b10c469f3db488e7e4a3bcbca2933594699c73f89a1e4bd8948f1184513c63421b5a0000bf6b966cf5d4cea92f6d37e8bab3ed4f7b489595c06a2296b580619c018c561f4e9515b75edcba0000d26dd86e75327132ca3eb729a7b4008c58a7900006cd5de51e55898ac7c58ace57245dd520a3292a15b485b777a8952d31529d7959cd8d4f0344dfa3e93d54a087851d57d4226d61301327458e79c4ba00003dbac88ae63bc5362f403b06b20ada3e53a990000000053233b23304f6ebb52807ae7cb48502a8208603c02210d2e5442c14496345414892f7da51a90d7b6d945710a6280a12b94638c9730c250f4f7a00006dcc94064584108ea647968aa5b64875209e90000233ae8317e8e6fa94c655270cf5aa6d5aa88900004d9e96a6f4c950e860271ed9e4616268b19290000000067243d8972d2976e379f42781e264c68831936170613d9a15d19b9768a719a63a0e9340aba3791a461d95f61c71d99270af38cec110420b044a000040bc5fa675b1250224181b94f140f159487d90000add095e9d4a381fb3d0a211489f33ab9d92290000d4a9d5e826611ca07c4696ce882753585c8a90f08531d18650a72f4481505a3197dab641238c6a000023cc58647429e5964bfa938c4795aade3ab49000028914aa8c368f5ae6a368f16ca15546cd492900004acc46a442f964aa818bba21ae6df5ef19bf90000d34f4b70a381e1909f3db8cd8b13f4f5eb8f90000a61186e7a28985508f2098c7e3d108c8fee090000c37f8e28970bea88480a90826513c368c289900004816c4625191683c2a194af6c251c93940aa90000faae188fca8cd350491b90c8e3d43324a68d900004341e6d08b6bf5ac845f894444a291e86081900000000ce9a6e6e7c6ee96bc561f1c7e8f7d34a800000000739d475047323f7dc15f625a9c8a3c658000000003e5795c730c5e152842954266b7e80b580000321653c986046dda70279f506441d87c6e53900005739480445dbfd6b1b8bd21542f36878a86290000341c06c441ca0d5d3b8acf1bb4178bad4eb79000040188d295289bcc6b51b47510c174b3e2aef900003f4050e7f611e44a342d0746c793cac9385890000a6ed5529d2b20d24b827994ec7c422e446959000000003e4e5d9dc97eb9ac426a5434263b9063800000000998ebba255767e513a26343f64522d558000000006d3c376457722e4b771f38353a618c7980000bb8642a221d170fe8211890646d1312ca21c90000108d88ab14d90ed8532290536e667d966d65900006a4196ce2592b598bc73bd984b760b75ca6690000000094678579d03ef04039876060636c403980000000013223a66878c2b2e3a8ce02641491c218000000002c3fa9787572243f7d5299b07f9446568000000004a862538371b20232f97acff3265204f80000268c4c26033264eacc62e3ab5a77eddeb574912c79294473295f4410c49e1878188068cc32537a52e082408c3185f37130118b93dd226006f38438a00006b4da1ada1caba14ca9d42e77544e16d2644900000000e9c5ed8057303f13278674bd7b2148288000022964f2c656c04bc6c4e8e09e94478702eeb94e90d4d2479d9a95a4ce678d635c704102a3b0dda4851f7818488dce690a32e0ec3d44d07c451747aa0000743c8bec96b908f01b139953d0b1397d5a8890000b64d9389e4a381fd3e0a9fc4478580f668b8900008d24c8c5812ac956506b108b837129acac62900000000e7365b9758695ca176162b56be8aa8a6800000000572450224e1f4ab243afac2a8d40892c800006baa1e43e2a980ea8049603ce1b0b8f9a8b190000663936583d0f538b3437a1114dc5aa35ea6b900005824e7cecc34f496363f978e6a148100a43f900001210c88646ba26bc271c0907c844ab5ce09a90000168686c2642b48ec7b57af68996981e5747190000261f5dc702e1593c7b32b7d672c69aa9b4619000033a1906f11bae128b5279dc56bd40c391369900000000235a70ce50498051283e1d26897e293880000350fcbc5d2b9397a8322131425a68c7c883990000ba084a09224978d8955a39a4386d09ea0356900002043ac44d2ba64726a3511d6e9c858ec6e7a90000120d83c463f9f57c6e3f8ecc04e3da05dfa090fc4b13871074290cc3f2447f4d983541521e60ba00001e988c81f11078625b2e938dc883445f0ecf900009de5d506254bf93471439a54ec0739a47c1a900000d0683e3e3aa112ed6aceb309046039d674a9000097ba55e8438c057943759d58c624789c7a40900000000377992794d78ca333a1f3c708ecf5c37800005fbdddc7e75114d8762a229067a5927e951390000a227e78f935a692e98529f97634bab504e689000000009f8085955e998f8bac54d8646275a45180000419dda50e23c4abf0d9f23da4f46bd4da723900002090070c863b99e77e399d98ca080ba90a1e9000000003561739c7633799b7bada38230437599800004e8f04e3e30ab944d749c5d905c171e506439000000005c2544606f67b8416a862b4f4a65925080000000000007d1ca1937024cc40c66dabb353bd70000311414c9c2aa4d089963ba6311b9d5755274900001a8ccee92851950c893008070371e9d53842900003494c90522215172455b2715ed7a1ddaffbe90000ab1c9351e7742a3cf45025ddcf68d400a6dc9000000005ea3b0ed5b727460aab9614b6f404e90800006a3ba04c291c2edc211c920eca435ac510d090000932f17e850d8d0364f5a28db04439138ae3390000259c478a8321f8c8c651c903c3b0c8691e249000000003b4b4d73a07bd843415e263f94a07da48000030ab944d749c5d5e5c171e506432e09488609000000006f67b841656a2b4f4a659250363f1e238000000001b4a5b5e28434d504b3d2735388a3c79800000000263d3a50616188a0b267728b626c9b3c800001e8dc62903b22543398a5fa554e9f55ac14b9000045bb9d91080320ba9b5436cb67a3f1c964c1900003892cde402997d4e98522b980eac48b9209b90000150fc7c8d5d9f5aa9161448588128a214e5d90000000026422f861c486e731c3d583f1a383c5582f0a937847314883c0a6310eea545108c2e10857a0000742f16d0b5eb0120ad59abc7c3d0a064722f900000000478e6f749ca33f313c379e43313847858000029970cc69492a9592e231509050371c42c1a90000128c88c4b391e100823cbf1bf007124a1a58900000000303c383c8d3d477f70242d355d405cf7800000f87c5c371ca32ac1f1b8d872763b1c19b96900008dd4c9e8e33ace1b0996ca43ae192bac9e6090000332e0564421198be1d1eb492910ad6bc6879900001a9a0ae77592f18d3ae86436d1bd43098b40900006ca792d3d6bd12694945a71209e3a904e096900004fbf61cd5f2a18b8847b9914c65110c86049900000d914945d5521a570190e2efe596c99d40da9000084a8546a834211ac5639b7d90e1802b4462d9000000002f39386b8966603f303d72243a444b1b80000208f4aa60371b4461e118a4ce2329d55df39900000000b9db36446c9fb5c25660253d39ab929a800000000c1161a1b2834273e444b463dd2b5d6ba80000000058f324263c40448d3547878224373d6d80000311f22e391c93cc26b5e6182a1a0d0549442900001e21e9511a493d2c715ec35ff2590875af1d900007e984e478640f4ac543c1bc3a3361212014a96742c1a4472308b280d64dd866fe5585e4369223a00006cb82bef25ead2847442b8dfcc3e99b0846c900007a1693c5d3d315ef66a75855abe593011e22900002a148c6111d900828631405aaeda7cec6ebf9000000004f8eb8c5675f6424408c1a39ad96a9ce800000000ad232d2f2f386b8966583f303d721c28800000000343b1b1f342d3c3f4b35415170a26fbd8000072c6e58d987120d85e4f894563955a49488790000130fca055342691ab07d4e77b89f3efbe3a190000b947d31534f39d391da351e91c8c3ced46959000065c0e8e384031ac11c43d565b4a9152172a9900002491d78602caa990e371bc272a836281329c900000000ce407797e4b2b2b05747837d3575bd6f8000067b6a26686cc31e67d289f982f35bc152c3590000220ed185b42215595a3aae44a2f27acde361900005b429c59e0e99516875bdd85a392916a012f90000170dc4e3c2e1c938b0643c972b3714cd1eb79000000005e71dcd229383bcbe9c11e5bac8ad3c5800000000f72e448b1c6a5e508b89c44851621e258000000005b4a7a7eb0b81e29403b576e60a96392800000000a6f4421d23272c5e967faeb255324755800006434dad0eb58f4d880229a8865f3acb1f33497fa575d1775b52a3a53f461564ecc8304763a0d4a2a4fd4a66b3e92c449466de174a5454ccbc3450ca0000b94db48b6bc4938f7e80288ec44432e5ad569000062ab2b6873f0692e41521acd6cd6098d0a7590000aa35aee312bb868d2ebd09c8a53503c14c86900005b4f0ac556fc6a19885708d126769d371d7a96c96480cc42e88c278bc34c291f0d42fd7921475a0000c0386eae7411c9b29437248e08f080847423900001da7d5ce731984846f0e09084988f08c681990000582f9a575ad0685e18248707e2032226750c9000099699b2a65245e4690514688e563aa99fa84900007f13cc6996813cfccf6f4c8e8b9820486d34900005ecbd5cbe31cb12844681c51c3f5a08cbc54900004bbbd48190c088fc59482e638f6a2a85d92690000221ad2ed28e86c8070746c2d41b16160ec8f9000000006066756d789eba8e91aba2ef92d33b3b80000281988889542b1690049c0e0adb631f4d2489000000007d859fe53e8e1a353853791a335d8a6d800004b225ea2d1f968b46148aa9aac0a0184aa7b900000000c94252741b272d646f5a21232c406bfe8000096dc48c621d8dcae47299e591136b4ea4d37986e2175c782a4a5390ff51a41264873f0741f94aa0000772e64a8776b8d14c2e8b2552863b9749c66900001e2b160d77598174bbeaa19265b26254649290000000092d95567c5ca3d611c223459513e276c800003296d80f296372ea6783278bcac5b110a41b900001a918ac6e9b8b45a3a3e2d57516de6278f2b900008fc6b864d3328d7e4b23125c41b19b8d2321952d9608882204220ac521f472251023512772249a0000f9c8271565fb1673735057de2f5281a8d4bd90000845b13e6613110f03f1f1709e8d16068686e900006243dab83ade17debe633c0fc8b818602618900001018842917ec137d899d2404227221710e7790000d8c8f12df8b1dcce7e7c414ce5f3209080a5900000000245f244352585e77579239ad78d49f27800000c0683e39211d54ac398becc6a141221d254900001b8ec864b3f0745c4328a3d64a75da1db7f09

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (164*i)) &&& 23384026197294446691258957323460528314494920687615

private def blockStartData : ℕ := 0x82b3682af581cfd806c37f5977eeba7e10a7d4597c5fd7be577b7997b0277a4757931278924779da7673e7517474533738577208070bd26ff7b6f93f6eacc6dade6d17f6be766b5ee6afcc69bce68bdc68374676df66d2965e166532564b0263cbf62f6e6287161d956168560a75600195f5bd5ef3e5e7e05e03e5d6245ca845c0745b9165af105a8565a22d59d04597e258d225808a5798b574b756e1a568e155acc54b4a53d8a5303a5295c521a250ed84fedb4f63d4eaaa4e39a4dc2d4d68d4cc464bbf84b1f54aa6d4a0684969b48cd34879d4805c4738a46aff4632645836450d24464543a1d42fa64293441e784134240afa3fca83f22c3eafc3e2fb3dd0c3d9643cdd43c7663bbac3adc33a5e839a96392fb38c493857437da537846373c536d3335edc353ec34ab23428233e4d3335e32acd324dd31e083150730fb13086f2fbe12f2c72e34e2d75b2cd5e2c1bd2b7b82b3382ac432a48b29e95299292927b2859e27ce0268e825ba124f802467f23efe23a572358222bcd21bd420a8a1fb5c1f10d1e8851dd021d3b71c8751bf121b63d1b0111a9871a322197f01848d170cd16023156fb14a8813c7512e7a124cf11e43114dc108220fdb00f45a0e9b30e00d0d75f0cd6a0c7240be4e0b8c80ad5e09bc309003085e607fa50753a068f805e48051120417b03a8302cc60229a016bc010720085200000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (20*i)) &&& 1048575

private def blockData : ℕ := 0x362e6000068ac0001a1f0000d2bf0015e00034a6c0774e00174e00518001a94802f7e00a75c00a6580034a660424e002533023bd001299810754002578006802125001628050047760020083a60015800d29981091800800a61801299811dc80094cc083a20015801a05330212100100424200253e03b9d000afc0289600d640032fd00100062f40094cc08ed4004011da800d180a700d6c0032fb00102998108e80080211d00129f01dcc80051405380d5250b2987b03c38050a0a00f0e0152d092987b03c38043814a66041c90008020e48004606b9afe000804a002b531ae4bff80207e800ad4e6b12ffe0081fa002958500432050b524a60f608640e4295ac08ebc0051706b9afe0008046002b531ae4bff80207d800ad4e6b12ffe0081f600295850042e050b524a60f6085c0800042e054b424a60f6085c095ac08eb400570d25a512b02802460a16a494c07b048c1315300a008540a170494c1ec10a8143e34000096308e000126142295e140121061142d4929b0f60908308e000121061152d0929b0f609082988500426050b8a4a60f6084c0b23340000922000048844ac0a00970a16a494c07b04b840000970a968494c07b04b85300a008440a170494c1ec108817d29847000096242295e14012a18450b524a6c3d8254308e00012a18454b424a6c3d8254298850041e050b8a4a60f6083c0cdf3aaaa6059d544ac0a00930a16a494c07b04985954b424a603d824c298050041a050b824a60f608340bcc40e89ca306ee0a55801847000094908a57850048861142d4929b0f60910c23800048861152d0929b0f60910a621401058142e292983d820b02f55533102c9a42295e14012c61142d4929b0f6096308e00012c61152d0929b0f60962988500412050b8a4a60f608240c221e0746c9f183770529c008098050040e050b824a60f6081c0bc3c0e84a4e4f8c1abdc1f880c9f18377054908a5785004a61142d4929b0f6094c2380004a61152d0929b0f6094a621401028142e292983d820502f770f024b745f141310a0080c0a171494c1ec101815c6340000958200004b412944c42802010285c525307b04020633400009482105311539422de5ae1361598a44cd12845bcbdc26c29805004250b824a60f608782f78a5a905312939422df96b85515a905312939422df96b85715a905312929c22df96b85710000252098e02800565cd7f00042755d745312939422dcb5c2520b08f5a9283160dff7084a1b3af356a414c4a4e508b7e5ae1595a905312939422df96b85656a414c4a4a708b7e5ae15900002526eea1400500ac8a625272845b96b84a4d9d78ea4800002526380a00159735fc00109dd42800a015914c4a4e508b72d7094b675e3a12085a9253003d82b2c7014002b285a925307b0427428c4a4e508b72d70949675e3993a00004a40980500414142e092983d8212f26a6ca708a57e140149d18e05000a22e6bf80021ff002aca708a57e140149dd14c494d698c1b97b84b85847ad49418b06ffb84250d7727a94e114afc280292000014918e05000a4b9afe00087f40080000526538452bf0a00a480000524000029285002805245312535a6306e5ee12a1611eb525062c1bfee109a35dc9ee82ab539ac4bff802120292e2310f3160dff7084a5dc9ba92d94e114ade140159d129c2295f8500524000029200001494280140292298929ad318372f7094972aee4dd59d94e114afc280293a2538452bf0a00a4eea1400a014914c494d698c1b97b84a56ee4dd59d91440000a4ca908a57e140149a4000129d0a002005268624a6b4c60dcbdc2526f9b7726eacf4c93183770521c00e8b4c60ddc14870022171494c1ec10c7cc28d7a6306ee0a42801026214010942e292983d821312ea09393e116ad7079e02f4c60ddc15211527c22d5ae0f3c0489921f08b57b83cf014c028021285c125307b0425e5d4d2d4c6b92ffe00818a002b539ac4bff802062800a140a010b81b85aaea0d3147152166151005008540a3c0abe8680002220800008a82000089c08000231028501402270288028042605e6256055d91a00008bc092468be096af7078e0252948a91a298365ee11304a4448d14c1b2f70898235553312b02afc9b19300005115400011105a800004e4b24ca68a60d97b845a0585695553312b02ae220b520a49c8d14c1be5ee1499c000232b520ac23a72345306fbfb8525685149391a29837cbdc292b520a49c8d14c1be5ee1499808009c949391a298365ee11e17c64da5554cc4ac0ab98e8000232d63814002921649c4d24c1b2f708c95a5554cc4ac9c0ab98b63260000a4e8000232000009c85695553312b02ccae6204e000119d42800a01599808009c949391a298365ee11963e4da5554cc4ac0b32ba8e863828004e74553448049a02200a0109f0ea04944cf4c1abdc1f70209133d306a7707dc0915133d306af707dc0911133d306af707dc09439968d062a1405008982f06a1a48996f825abdc1f302060d46b298e0a0013a1a50c489572825b2f708ca83535340001392a699e0d49a00009c80000292c70280052400000a4a8f06ba9a00009c8d7b983d1ad00001396e204008c99746e60c9d18e0a00139d164e0f4d1a0a0d374d1ab2a200a010a1f04a1a00008c922653e096af7078408291068a60d95b8451304a37400011968314129a4329f04b53b83f41060e0b435a066989183826444d04b770513400851a096ee0a2680141a096ee0a26801440140213e04cb4344506298a943770512c00856506a968494c1ec10e114b424a60f608082315286ee0a2480110b00ac48684a14b424a60f6084800042490894c84b4bdc21248c0c54a1a5ee109324c48c2c02b5234000025898e14002588a5a125307b04240002124844a6425a5ee109246062a50d2f7084a54514c48c2c02b089a0c702800527750040084ae5d5b54514c48c2c02b288108b1ca5a12531afb05261152d09298c3d829308a968494c61ec149545092983d821252e75d5b54514c48c2c02b38e814b424a60f6084800042490894c84b4bdc21248c0c54a1a5ee1094989185807756e4686ea00801095ca8a298918580775631090299e94357b83f114b424a60f608481c55b41a4518af425abdc1f20c54a1bb828720042b1ae835a08a315e84b57b83e4a4a1e530f607c8c90b02ac6ac86b1d4001e480920a582e20ab735884fb0078f600256b0232b0014d571ed0358ea000f1c040003c7010000f24040003ef014ac5003c9016a1cc5a92fe010cf8012b581194800d766b571e641a628e2ae15e2001e380bc2003ed014e766b571e6434000111047c300011504f82578a008a82f860002350301000f140601001f58091f1a00008f08000089824ac14011304000119817880078602f0800fa405b3400011a11f0c00044413e095e2802220be180008c40c04003c101804007ce02d7775a9ca347c3f0001598cd40001599d2327c3f000159d18e028005510000f94055d25d49675ddd132a500002b3a31c05000ace8d2cebbba9264012b0050056744cebbba4c6654a0000566349c9f0fc0005674016a611c9418af6ffb8426299d77749897480c7014002b20001ee80e839d77746ace8a92b0500451d788007d40b43a84a307b7705074008f860002327c12bc500465f0c00046602001f302d0ea37c50788007c40bc2003d701ce8a1a00008e82101000f781804007aa029ce8a340001190a2a02001ed0300800f967453653c0000a4eaa6a0001f3baca2d4e23128315edff7084a51d1529b1d8a001496381400292c70280052463a8003e40000288b1c0a001496381400292c70280050845a984725062bdbfee1094ae53a6eb18ea000f9d6381400292c702800524c70280052449651d35b29e0000527746b5508e8cfa94d8ec5000a4b1c0a00149638140029218e05000a498e05000a4b1c0a001490994e8ce4e81503744ad4a6c0000acee800000a4814f29d1289d94f0000293ba00dd19d2894a6c0000aceca98000149a10000524047663a33a533b193e095f8a009ce9a0001f3193e095f8a009cee8b5388c4a0c57b7fdc212a902e9a6c64f831c95fda009cb1c140027231d4001f20000273193e0c7257f680272c7050009cb1c14002722d4c23928315edff7084a96eede05d19464f8257e2802720000272000009c80007cc64f8257e280273a000027200002722d4e23128315edff7084a665ddbc0ba5315c1eddc15fa0085c1ed5c15fa009a1dd3434101000f10601001f2fce2a1b183db382a41e2001f2f0800f9b312ee248d8c1ed9c1520808007c90b28c1ed5ce0f9b5351312ee349ab524c524e5183dbf5ce14456a498a49ca307b7eb9c292b524c52465383dbf5ce14440000f95752b00a00a23a12728c1ed5ce0f973a9a8989771a4b524c5611d39460f6fff385256a498ac23a728c1edffe70a4ad49315847465383dbffce14918ea000f96381400292c7028005258e4ac1680292c702800524611d39460f6fe707cb132aa6a2625dc79d06b43a9a89897714de519a80002b2b524c5611d39460f6fff3852740000052418474e5183dbf9c1f297a1957b7751312f0f0ae2b29b62b735884bd804031001d2562801f2b735884fb007866002ab4b3a06adcd704096002b635c10258009c2ae069a2bc5784007940a760d0000216084500008682f0800f181d86800042410ca489a0f5b57383c205e3463828004f19400042754802009495e914d18e0a001399400042400004e75200802527a45000001491a0001f26eb0a9174120080252f4b49a68c70a00129d0a028d1a19a89034d06e4a1a18e1400252d6825e4dc891a342402004a59a865e4dc9934000009c98e0a00139120100253a865e4dc996380a001598c0004275a55a197937266067adbb82b340105745068138a8341e1001f321e0dc490d6e80007c830c3c1b892344ac5003ea06a16acac681a04292152f1400f9814e5958d06800010f0495850043c1000081c0a5e2801f1039656343425605004a8694c54b2b1a341aa6405004a49f46b2b049a0000013452b014013453202802527a359582425602802722561401096380a001590000f9d0000252d58d1acac13a04c80a0094bd251acac32684ac280213a0001f2000025230d251acac32d02a56560d891a0000427400004a5ac344b2b06cc9a18e1400253a2806da3431c280048840003e494d583551a18e4ac5a0094a562801f295814012912b028025293446ba68b49984744b07a9bff384a5693122583d4deb9c252b498912c1ea6f5ce1290122583d4d5ce0f98ca235d0b49984740b17a9bff384a569312058bd4deb9c252b498902c5ea6f5ce129012058bd4d5ce0f982e7511a93a12b1400f9692b0280252e2966ba3412f1400f9ce8a0d1a4e8a1a0880802324e979274246836202008cb554bc93a32681715068243c138921a1a2643c13892340000094a5605004a49530f04e2c9a12b028025263814002920001f3a6ac5ddb54c3c138f2d0654aea068175d9cd5c9068d0bb39ab921a1a49791767357a46800004a7400008cb586a25e45d9cd5f93405735d037419bb392b9ab20d00008498e50008486ece4ae6ac868b23ca64a9b5ce1095b08e794c9537f9c212081d9c95cd591a2c8f2992a6d7384256c239e53254dfe708480a476725735a4d8c253591e53254dfae70a4c61392c8f2992a6fd7385261130000a4eb1ca001092d8473ca64a9bfce1093438523b392b9ad28c2535b08e794c9537ff9c293184e4b611cf2992a6fff3852611638d400292c702800524000212591e53254dae70848c70280052430e5523b392b9af3a0158c08ec8016c581e172406b20a0158c08eb8018cec4b03c2f481a00007ae02958500402050b524a60f60804084295ac089ac00511d9d59d8960785c441a00007aa0295850043c142d492983d821e0800043c152d092983d821e095ac089a400643c2bb3ab3b12c0f0ba8869284ac0a00950a16a494c07b04a8695300a00868285c125307b04341469795878576756762581e17911a00004b12114af0a00930c2285a925361ec12618470000930c22a5a125361ec12614c42802160a171494c1ec10b058f5330ae49a00004910958140122142d492980f609108000122152d092980f60910a60140109050b824a60f608482d795330aec800009488452bc280258c2285a925361ec12c611c000258c22a5a125361ec12c5310a00838285c525307b041c19b6754cc2bb3a12b0280248a16a494c07b0491554b424a603d8248a60140105050b824a60f60828395d44e51837705338022114af0a0094c2285a925361ec129847000094c22a5a125361ec1294c42802060a171494c1ec1030754abe9bca04c42802020a171494c1ec101057e62055c91a00004a846a26214010e142e292983d821c2f553102aec9a00004a420a622a72845bcb5c268acc5226689422de5ee1345300a0084a170494c1ec10a16bcaa988157a5b29b00002b3a0000272e7830002b3a958500425bab312939422dcb5c25283cebcaa988157e7400009481300a0084a170494c1ec109d55312702af49bae7860005276514af0a0094b77449c9318349dc2128d7755312702afc8000014994e1173d2bfca00a4ca708a57e1401499c0001294a708a57e14014994e114afc28029329c2295f850052653845285abc3c029244ca6b845a5ee1092be85dd54c49c0ab88c9318377052b8021698c1bb82a442e292983d8213a055f4680001f7028502804060461660d1cb22f8a880280402051b0d000008d0800022e0800023a0a1405008b8288028043c1d2aa3400011b0412948a91a298365ee116129112345306cbdc22c26a6574563260000a4e80002243a000009c964994d14c1b2f708c82e569532a4b4000119d73c30002920b24e269260d97b84655a54cac9b20b520a49c8d14c1be5ee1495a90573c9391a29837fbdc29338000465b3010013929272345306cbdc228a1f26d2a6559d1cf1800139d0aa655009346a1405008cb41a8680cac1e8dd73c60004e7418912ae504b65ee1195452b0649add000009c910200464e96d452b06c8000014973c30002920000149000009c91020046533eda8a560e9d1baa200a0109d04a1a00008c81488345306cadc2326560b46eb40002120a441a2983656e11938514ac11244d04b77051a802146825bb828d40141a096ee0a3500510050084e8132d0d0e5315286ee0a330042b28342968494c1ec10a118a943770518802216015890d39e60004884974802004257256461201d9d55d5955445c16c46908b9ea5a125379ec1298454b424a6c3d825308a968494d87b04a4a8a125307b0424ab53472b230900eceaaeacaaa22e0be268b539e48c0c54a1bf7b84a56a246062a50dcbdc252000021305122b315286e5ee12988bcb5a9a395918480767557565551170518414b73c90894c84b7ef7094a964844a6425b97b84a452d092983d8212592053212d4adc25301c8c6bcb5a9a39591848076755756555117053874422a5a125361ec1292a28494c1ec1092acac8c342403b3aabab2aa88b82e88d0315286ee0a250043b3aabab2aa89a8b82a883740e90902eceaaeacaaa26a2e0b221a00008cb9ec0008c824c4ac240bb3aabab2aa89a8b82e887b1ae08bf801731ae08bf8015b1ae08bf801531ae08bf8014b1ae08bf801431ae08bf801634c117f0025635c117f0024635c117f0032ceb4aaa27a6454422e261c120ba206814cc08be8010045f40094f80e7e4002300d00ac6045ec00b6603402b581179002cb81a240a0158c08bb8019834000201c02015ac08ba801986c1ee8b1bf8004885d05000244308b9ec6fe001221250a17a150a0280443c0148c6c1ee8b1a857ea012c5d0429450096308b9ec6a15fa804b14280500962428050090c0a50b501e012181000025b020000886802c2a3a1d360f7458dfc00248ba0a000491845cf637f0009220000491000009040800012c814ac0a009040a14050088580214743a83dd16350afd40252e8214a2804a61173d8d42bf50094a1402804a442805009782942d407804bc1000025702000088480331b5a3a127410a014025a0a50b501e012d06a140001107006098d468c508500a012b05285a80f00958200004a604000110500498d4d7c4a00029434a00001290400009440a5605004a41031ab65360000551575128a5a125301ec127814a16a03c024e0a56050049c15250b2981ec1197831a895802802b27c52b145005652b005005648500a012952d092980f6094800012952d092981ec11960e3b1eb4ac01401593e2958a2802b210a0140252a5a125301ec1290000252a5a125303d823331a263d4a6c0000aceb452d092980f6094a50b501e01294ac0a009482458f4021402804a54b424a603d825200004a54b424a607b0466858cc8c64ee908b9ec69f800527452d092980f609140a50b501e01294ac0a00950a928594c0f608f700c838b1e92b00a00a4ca695e0500524845cf6352b3fa00a4a56014014921402804a54b424a603d8252000049854b424a607b0465838f8ce2c6ce80000129000025295814012908263d36537410ad4500a23ba0a5a125301ec12f05285a80f0094a5605004a54942ca607b0478805e2d6ce098d94a6e8250b56a7805252b00a00a4a5601401493e29594500524428050094a968494c07b04b410000252a5a125303d8232c1c7c6b5b38263e752b00a00a49f14aca28029210a0140252a5a125301ec1290000252a5a125303d8233336b674504c74b60f7458dfc002420ba0a0004841845cf637f0009082228a5a125301ec129054942ca607b04758054590fcd491b07ba2c6a12a594dffb04b85d04254b2994f60970c22e7b1a84a96537fec12e14254b2980f6097084a000049c100004748064544c87e6ac9bb07ba2c6fe0012a17414000950c22e7b1bf8004a8400009508a5a125301ec1250400004f15250b2981ec11ce011b6b5a2643f35e5480000a4ca9800014983dd16350952ca6ffd824c2e8212a594ca7b049861173d8d4254b29bff60930a12a594c07b04984000013440000918200008e500cc71eda8990fcd79d83dd16350952ca6ffd8252e8212a594ca7b04a61173d8d4254b29bff6094a12a594c07b04a4000013900002521b6b5b4a2643f35116c1ee8b1a942d5ff804b1741285a94f0096308b9ec6a50b57fe012c5285a80f009622968494c07b04b8551321f9b1ad26ea0f7458d52d0929bff6094ba0a5a125329ec129845cf6354b424a6ffd8252a5a125301ec129000009508a2643f3635a494d285ab03c029307ba2c6a12a594dffb04a5d04254b2994f6094c22e7b1a84a96537fec1294254b2980f60948000049846351321f9b1af3ad0a5a125301ec122167e6ba35bd0000252095a43f3524dd6c00004e4000094816eeda90fcd690f88a0002b20000149d2480004a755242ca603d8252a6cebbb6a43f35e760f7458dfc002542e8280012a1845cf637f000950d288500a0124814855250b2981ec11a601596451b07ba2c6a57fd004985d04ad4a00930c22e7b1a95ff4012614ac0a009308942d4078048e052b028024702a5a125303d823440293a264d360f7458dfc002442e828001221845cf637f0009108000122115428050091408000122815250b2981ec119e011a264d41ee8b1a95ff4012c5d04ad4a0096308b9ec6a57fd004b14ac0a00962250b501e01218100000a4a560500486054b424a607b0466804b1e89909d20f7458d52d0929bff6094ba0a5a125329ec129845cf6354b424a6ffd8252a5a125301ec12912b0280241020000482045132201220f7458d42d4929bff6094ba085a925329ec129845cf6350b524a6ffd825285a925301ec1291285a80f0097828500a012f046351322033a0942d407804b413152b028025a0a968494c0f608c700c1e34ca1285a80f009582000048414ac0a009582a5a125303d8231402748a6be2500014c7500000970a1402804a40000948691529b00002b3baf88a0002b3a000027882898f49b29b00002b3af88a0002b3a00002720f1e92189d94f0000293a422e7b1a7e00149d12b028025200004a452396b40000094a1402804a40000948d241e9b29ba095ea5005275f128000a4b425605004a40000948b6b4a4836529ba0942d5a9e01494280140292f8a1450a014921400a01490942d407804a50a014025231adad2920e9d2a250b501e012614ac0a00930a4051a2480004a44264b2980f6094c3522069a050681a340e9e0d009347c4a000292d095814012900002522eeda9e0d0296be340004985d183d8dfc0024c2ca18b22a968494c0f608ab00b9635f1a000252e8c1ec6fe00129000025308b9ec6fe00129000009082000049c152d092981ec11520154f49a6c1ee8b1a7e00149740500029308b9ec69f8005274000024a08bab6a7a4643e228000acba307b1a3f000acec1eea31a7e001497505000293b40200252ef756d4f48c9b6df2a000252e8c9ec6fe001296ea771aeada9e929dd0e50e8a35eb0000129095a7a27424dd60000272c00004a42de5d53d13a5200000293a940001296c8080094bae7e3de5d53d13a08ec1ee8b1bf8004a5d0500025308b9ec6fe00129d020a8d83dd1635285abff0094ba0942d4a7804a61173d8d4a16affc0252942d407804a414f448249a7c4a000292e8c1ec69f80052760f7498dfc00252e92800129d9010012974bab6a7a241a5b07ba2c6fe0012c5d05000258c22e7b1bf8004b1d4080a3507ba2c6a968494dffb04a5d052d092994f6094c22e7b1aa5a12537fec12952d092980f6094829e8d00934f894000525d183d8d3f000a4ec1ee931bf8004a5d25000252d74bab6a7a340a5ad9a1cd950346a5614010f8142d492983d821f03f0a11168d4b0906b9ec6a57f4010e8173d8d42d4929bfd821d02e7b1be0010e8173d8d52d0929bfd821d022161a1168d4b290df152b0a0086c0a16a494c1ec10d81000086c0a968494c1ec10d81125e561a1168d4b0446ca0000968309600012d05cf6352bfa008640b9ec6a16a494dfec10c8173d8df0008640b9ec6a968494dfec10c81125e561a1168d4b044d9461373d8dff000a23092800051194e1173d8dff000a22ab9ec6a968494dfec10b8152d092983d82170232f2a14050088300a44bcac3422d1a9608a5184dcf6350aff500a4c24852828052653845cf6350aff500a4a1400a014973d8d42d4929bfd82150285a925307b042a0485002805085285a803c02842000014a10000440805858f8d2f2b0d08b46a58a3a39ec6a968494dfec10952d092983d8212d5952b00a00a6255c128307b0426044bcac342402d1a9618b7485a925307b04244280140292942d401e014900000a48000233138f8d2f2b0d0900b46a58e210b524a60f608490a00500a4a50b500780524000029255c92a307b0424e3e351cbcac342402d1a9648eca309b9ec6ff8005261250000a4ca708b9ec6ff8005275cf637c0020d020001068114b424a600f60a22a4a165303d8232a32f2b0d08b47e6a58629461373d8d4254b29bffd829309212a594ca1ec14994e1173d8d4254b29bffd829284a9653007b0525cf6350b524a6ff6084a16a494c1ec10934000029200008cd0a5e561a1168fcd4b0c765184dcf637fc00288c24a000144653845cf637fc00288aae7b1be001048100008240885002805084954942ca607b04750159979586845a2ce528c26e7b1a95ffd00526124ad428029329c22e7b1a95ffd005252b00a00a4b9ec6a57f40103814ac28020702250b5007805314ac0280298a968494c0f608ca4e5e561a1168b39d1cf637c002120001096a1400a0149d34121481028132f2b0d0902b45822dd256140109180000525a968494c0f608cc54bcac34240ad1608eb6db9ec6a57f401094ac2802126a968494c0f608ca54bcac3422d52db6e7b1a95fd004252b0a008480000149d52d092981ec1195934f2ec86a59ceb9ec6a57f4010d05cf6350b524a6ff608682e7b1be0010d05cf6354b424a6ff60868224bcb3212361273d8dbe0013a1d695cf6354b424a6ff608582a5a125307b042c10453150a02804670148a897966464d849cf6350abea0136142802804d142802804d85cf6350b524a6ff60848285a925307b042412140140272942d403c027200002620800023280b15d59d44bcb3272849cf636f8004c8400004e400004c85cf6354b424a6ff608382a5a125307b041c1000004e8400004f852b014013a14280a0118c06619175512f2cc9cec24e7b1a855f5009ca14014027210a00a01394a16a01e0139d00004658aa25e5a4192935cf6354b424a6ff6084a968494c1ec109000013900001394ac05004e4ab8a5060f60848bab5a89796906411424e7b1a855f5009ca140140272085005009ca50b500f009c800009c8000233338d75512f2d20c823a216a494c1ec1091bd00004662aa25e5a0192934e7b1aa5a12537fb04254b424a60f6084800004e400004e52b01401392ae094183d82122ead6a25e5a019045af5b62968494c03d8272a4a165303d8232a3512f2cc87f49b0939ec6df0009ceeb9ec6f8004240002122140140273aa4a165303d822a80acd44bcb321ad26c24e7b1a95dfa009ca5602802729580a009cb9ec6a57f401094ac280212250b500f009ca560280272a5a125303d822980a5dd5a544bcb321a88a1273d8dbe001390000139000013973d8df000848000424d42802804e400004e54942ca607b0451011c9bab4a8979664353121273d8d52d0929affb04e54b424a601ec13952d0929807b04e5cf6354b424a6ff6084a968494c1ec10912b014013900001391937569512f2cc8806aa3a85028040101041498342141c2c42a968494c0f60896028786800023e08000044a04000117814280a01128152d092981ec112405c9a8d19422b8a10e924f4d000004c84000027c2000026a0a14014027c21d249ea74c00005677400004cc100002290285001402a8aa39b49264ce980000aceb7a85005009c80004244280a0119d4280a011950cda49381648c8c000159d42802804e4000212d19b492658ce803a4938724dd6f40001091ea1405008ca85249c3924280140292da1400a01492140a01091a1400a014900004650b1a924e1d9d6cd1d249b9926cdcf6350b524a6ffb0467584280a01199b9ec6a16a494dff608c90a028046622924dcc94dcf6350b524a6ffb04640000293193000052584280a01199b9ec6a16a494dff608c90a028046682924dcc9d1cf6350af50084b9ec6f80042454926e449b09b9ec6cf8005263260000a4eeb9ec6f80042400021221405008cea1405008ca85249b91284dcf6350a9f500a4c6485302805250a00500a4a1400a014973d8d42bd4021285028042400004650a00500a48000232838d4926e4ce82968494c0f608cb8350d019383d1ba3410a8a4e0c934195a0a8699a10e4d07469800004a743a8934124d6deb748802804251775512682c9bd6000014900000524000029244014021279d755126834ee9948802804384f880a1ba00008c800011212200a010949840d1a340002126ea1405008ca854cc20126842802804e50a050084885005009ca14014027200008ca0d9d4cc203200000272000109000004e7400004e50a02804646459d4cc2053ba2200a010990281a1a8a00023209262050091a1284463506800010c54b424a60f60862243c331921ad8dd00004656a5e1e198d91a6c2968494c07b04a54b424a603d8252a5a125303d8232a7472f0f0cc749a37263d06b0da861e19c98d908aa4052305480a45ea90148b952029116a90148a84052265480a44e19d99d9168f4c4a84d44187c0dfd4002b3e06fea00151f037f5000a4f81bfa800507c0dfd400253e038df000b3d322a211805e401a131405d001a0f80554353214056400d1f014b424a6ec0b0e8016807a6a64280bc80359000c1d0054cc0060e802000b0d80169492807a6a64280a6201a0001619002b424a6ec0b0c8012c14a660460e002008c1c00578142d2baaa524a01e9a990a02c880d039002c2e0056e494dd81617002573023050014667645d5a57554a49403d35321405f103407200585400adc929bb02c2a004ae6046060039ddd99d9175695d55292500f4d4c850146106b60ee00082f802d7bb80020be00b16a6a12530fd823e0a9814008f82c6a968494c3f608f83e2b5cc0010750043bbb33b22ead2baaa524a01e9a990a028c21af830001261656c5dc00105d0056d0a0024a0a9ac5a125307ec125054562d51424a61fb0474154428011d063000c0bc004b16041ce002af16eeeccec8bab4aeaa9492807a6a64280a508d7c18000910800012216c5dc00105b0056d0a002460a9ac5a125307ec1230400009182c6a968494c1fb048c162d51424a61fb0465510a004663000c0b4004b16041ca002f29166049aabe030001445f2600025882e4140048415364b424a60fd82420ce5170413400b1aa5a125301fb052766f79291660ca53c0000a4ca6f86c000525f360002520b985001295366b424a60fd825329c5c11329b1aa5a125361fb052653c0000a4ca342f2522cc29d3e6c0004a41730a00252a6cd68494c1fb04a529b1aa5a125361fb052653c0000a4be2f2a6522cc296b62ee00084ada140049854d62d092983f60930b2b1aa5a125307ec126162d51424a61fb0465510a004663000c094004b16044f97948b30646ca3072d9bc004a75024f8b8208a004b2f291660c9b38c1cb66f001299900009a20027ba97948b30a538c1cb66f001299900009c8035f46ea5e522cc39d02e414004a54d92d092983f6094b4ba5e522e1cc2935f06000258ead8bb800212316a8a12530fd8232a885002331800603600258b020d3001f29271660c8d3e06000273a0000cfa0192e2e0896255142ca61fb0471529271660c9a1f3300013903669299d81924f6d292716614b7400019e402f5c5c112c4aa28594c3f608ca9794938b30a468008553c340e2800008f82f1af8180009909296d0500131040000928222a99800c952f0018078009aaa5d3455f3300013c45cc14004e7513538205e0054c9f00325fed6aa949000001497c06000292f9980009a22e60a002742000014944d4e08168015327c00c9a3dad55293a3e660002722e60a0027244d4e0897bbb5aaa565a6a087a9c10290027554ae649bb3200013913541cd5a12536dec1290d8ebaaaa5736400001498c980002933200013913541cd5a12536dec129000000a4d35d5552b9b3a0d6b4e6aa961dcd9347c0c0004e74216a7044a98be00663009aaa54124d07ccc0004e41b3494cec0c926b6aaa54165a00868958857b8324f531468010d12b10af7064d4c5343e03000149d68d39bc4cd07c16d1a800a4ada0500149000002922da05001493ac9bc4c274068ea1af83000129d0a66003254bc0067c40094751ad7c98000948224a7044a992e0064bf5551a39268014f80e22c002701ab6a8007fc0a9ac5a12533f607fc0fc2815cc0806801740033d6005570356d5000fe815358b424a67ec0fe810000fe816354b424a67ec0fe8102b98100b002e80067a400dc1b4ab68a002360a9ac5a12530fd82360d8ab7a8007ec0a9af5a12533f607ec08c8555c3400011617c16dd40046417c14d62d0929b7ec11905f0c00046417c18d52d0929b7ec11905705000fc815360b424a67ec0fc811f0c00046e049b1a0000890ada28008b82a6b168494c3f608b8200008b82c6a968494c3f608b82b7a8007dc0a9af5a12533f607dc08000046a0573400011c5f05b750011505f05358b424a6dfb045417c300011505f06354b424a6dfb045415c14003ea054d82d09299fb03ea043e180008cc0add281f0c0004620400011881740033be0058b5350929807ec15953002801596354b424a601fb0567433aeb406354b424a67ec0f8815b40500159dd5330019040233ae8c09d5b450011e15358b424a61fb04787958d52d092987ec11e15bd4003de054d7ad09299fb03de042c3a86be0b6ea002342f829ac5a12536fd82342f860002342f831aa5a12536fd82342b828007b40a9b05a12533f607b40858751a0e80064b16a6a125303f60990a9805002642c6a968494c0fd826424a21d4d07cf0001195b40a00292a6b168494c07ec149d62d53424a607ec13c553028013c4b360411a002ad5d0fa07cf000112815b40a00292a6b168494c07ec14900000a4b1aa5a125301fb05258b54d092981fb04d154c0a004d12cd81045800d35743ee83e780008c8c5aa68494c0fd8272a9814009c966c089d6d5d0e4b5b7c300011900004640003e5ad698730d364516f5000f081535eb424a67ec0f08136ba286800022e0d2a8ab828007f820557451a00008c800012610000252a602801295c14003e415d14d00000465aa600a005112a2edd3406ea8040014955005002925a302255f06edd09d0374a66003245dba1812d0000129000000a4b64722edd0c19d00004645c14003e42c2ba68d014c0280139688574d340d6aa6050027259b02255aba15d09000000149298028014900000a4aa6050027259b02269aba15d09d1705000f90b08e9a3550161dd343754c0500253a000c94bd6a801f25312f0ee8c8d6c97ad5003e4a1e15d0908b9ee08d10060e7b82344016b9ee08d10058e7b82344015b9ee08d10054e7b82344015bd4003e54d7ad09299fb03e5619b343405730233c017400335a006e069c501b70688a0000828205c343a001925301400930a5cb70464802ca31a1ba8a902801292c98112ad4f39a68000009c800009c94c02801392a40a004a4b26044ebdbaa79c6400002143aa6005002b3a000c91d0bdbaa79ca7402a40a004a4b26044ea7a59c24d000084e813051ae50001092410004a4d924a676064a169e90c09354c0a00467427650d8c000424d54428011910b2f26ec48d023a2834686c7450dd000008c89312ee848d014c028013968a9a7989774a4d8c98000293a37454c0a004e4b36044aadd5754d3cc4bba08a3260000a480000524000005240000292530050029254c0a004e4b36044dd1baaea9a798977431d0053e03827000a00b82e80d0029f01c128004330b829206c8ab69400426054d62d09298fd82130330a05730229c01547770661705a41a00010705cf5b7a0021102e7a9ac5a12537fb042205cfc0008440b9ec6a968494dfec10881057b02294012d87867770661705110d00008282b6940041e054d62d09298fd820f02000107816354b424a63f6083c0815cc08a300643c33bb8330b82888d00008182e7adbd001068173d4d62d0929bfd820d02e7e00041a05cf6354b424a6ff608340815ec08a100643c33bb8330b82889b09280005115653845cf5b7fa0028c329c22e7a9ac5a12537ffb0518653845cffc000a30ca708b9ec6a968494dffec146173d71e80082c0b9ea6c568494dfec1058113b0f0ceee0cc2e0a228c272f0000a4c6740001499461373d6dfe800a10ca309b9ea6b168494dffec14219461373ff000284328c26e7b1aa5a12537ffb05085cf5cfa0020902e7a9b35a12537fb04120445f3e1e19ddc1985c14c776125b54a002930929ac5a125329fb05261250000a4c24c6a968494ca7ec1495c8a0020702a6c968494c7ec1038113d310f0ceee0cc2e0a6200000a4ada05001495358b424a603f60a4800005258d52d092980fd8292b814004254d82d09298fd82121342621e19ddc1985c154775b6dcf5cfa00212e7a9b35a12537fb04244754cc43c33bb8330b82a8b633a0000a4aba2e05001095360b424a63f6084921e1a0dddc1985c14c519a80002b3a0000149dd5c8a002120ab9d0f0d06eee0cc2e0aa3ad16d280084b6d80064eadd4c3c341bbb8330b82a8b56d28008582a6b168494c7ec10b06c56354b424a63f60858208cca0d73d6de8008482e7a9ac5a12537fb0424173f0002120b9ec6a968494dfec1090411994356d0a002542a6b168494c1fb04a86957028008382a6c168494c7ec107042a4c4bb312361173d6dfa0024c308b9ea6b168494dffb049861173fc000930c22e7b1aa5a12537fec126173d71e8008282e7a9b15a12537fb0414112b312ecc49aaada140048854d62d092983f60910800012216354b424a60fd82442b8140040c15360b424a63f60818225e4c4bb332a4000052654c0000a4c22e7adbf4004b1845cf5358b424a6ffd8258c22e7f80012c61173d8d52d0929bff60962e7ae3d0010105cf5362b424a6ff6080822733a625d999d845cf5b7e80094c22e7a9ac5a12537fec129845cff00025308b9ec6a968494dffb04a5cf5c7a00212e7a9b15a12537fb04244bcbb989766a4f5c22e7b1aa5a12537fec1296354b424a60fd8252e7b1aa5a12537fb04258d52d09298fd8213baa66003275633ef2ee625d9b9d1702800830a9b05a12531fb04249312f06ccc8d39eb6f4004256d280084bd6d80064eb27312f06ccc9ba73d6de80084ada50010960000272db000c90000139771312f06cd486ea9801400acb9eb8f400425cf5362b424a6ff6084893cbb898978366e77436e625e0d9952937c5015cc0898eea0d18a06d7750da50000222082bba8d0000478755300a004e7400191022eea6c64c000149d9c00023424c10004d154c0a004e5b3494cec0c7813f5b3bea3260000a4800005276700008b093040013954c0a004e6935006340b68db3b93b19600009cee8d80064a7759d363260000a4ec6780002721ab9a4a6f6064ebedc3bac92d530140094e8615df46a500008c9aa90280129236a69215dd934120ddf437468d906efa34000094e800002524aaa9837764d94f0000293a00004a4000213ba053bcaaa98377a529e0000524000029200004a4000212000014900000a4a980280149051de5554c1bbd3a2281306eb2c080021c20a90f0da1a00008c80002242a60500224302000850848786d1a0000232000109dd6c0032754e1e1b4d0000119000084800009c800009ca980500272d80064800009cbb8b2877b77767068666257504b4a3f051842700008ce93a600002b3302001396ae6929bd8193b4b9771650ef6eeece0d0ccc4aea096947e0a50ea0400109121e11edddd9c1a199895d412d28fc14210d06d5b87847b77767068666257504b4a3f050846a98280109d1777068666257504b4a3f059106b9eb5359f8010973d6de80084941bdbbb83433312ba825a51f82e886839eb6f400424000212a6600327584c4ac1bdbbb83433312ba825a51f82842341cf5a9acfc0084a9828010964003254c0500252a35347312b06f6eee0d0ccc4aea096947e0a509a3c01a08414a66043d60020087ac004c814601a0d400bf6015b52537605fb0095ac087a40051701a06a005f900ada929bb02fc804ad6043ce0037035cfc000806021828505320a306b8ae86000401012c2884003226004b060472c00bb61a00008a82e7b00022a0ba180010f8100002290221000c888012c18113b1b1941c106200ca30704188030800643c00b9e3000278eb4a228112831630f70643c00a866ad538492dfe0084ad538452dfe0084c200190d002e78c0009a20000268800009b0800009ca988494c05d826c2044a0c58c3dc19218d73c18001598a00023205310929802ec159d92e2ae9080064eea988494c05d8272044a0c58c3dc1921894d6a280008c814c424a601760a4ebeb1280000149490001190464a62125330bb05263260000a4bdb3d8b7439e3000273a0092a68d74c60004e740774956873c60004e74225062c61ee0c907ca6ba180010928a21000c7e8012c18113a1d4349594117c1c103a00961d46ca000094c8400094801354d443926ca000094c8400094806ebdb2a9a887a53a600002b3a00004a40f8c1c112a621253005d82b3aeba17b6553510fcb9e300027e083352f8c3b82ea804ad7c619c175402225e1d005191a034b61ddf46800000252a62125302ec129b55530eeec9a006caa98877765a21000c98be0e0896e814332aa621dde9d73d80011616574300020e09080063a400960c08d0801b06a1ab8c1c101200c20018e7002e7980012c75d8ae0e0890225062ae1ee0c73801509883d1ab54a114b7f802130800639400b9e60004a4000094800012962a504b7d80212a62125302ec1290225062ae1ee0c9141310649a6ba2c0008c85310929805d8293ae979654131074b5080064e94c424a605d8252044a0c55c3dc1922620d8891ba16e83822470d07a1b1400046402125a1a0c91bb1400046402554b4341b26ca78000149d4200193ab741c113ae5c1c112050aa9686836529e0000524000029284003240000292b5520e4b7f80212000014962a904b7d80212a62125300bb05240316aa5a1a0e99b64e8c3b82db805ed93a30ee0b6e016364e8c3b82db8056d93a30ee0b6e016c9d183705b700a5b27461dc16dc0286c9d187705b70099b27461dc16dc0256c9d187705b7008f755312d0cec96807e6a544228261de241ae704346002f6b9c10d1800b1ae704346002b6b9c10d1800a9ae70434600296b9c10d1800a1ae704346002e800634c00b5c60868c004ae60462c00d3b2f25a01f9a95108a09b883794000c68801010c542e5c18d1002e074a0d0000850b9f80010a1000319e004043150b9706487f7b3a24374375808f7f7b3a64694c424a605d825308a988494d8bb04a42988494c0bb04a4a62125302ec1244a68e3dfdecea93400004a611c000252000004a40000948bcb7a38f7f7b3a116e81031efef6746548d000025308e00012900d2c7bfbd9d1972680018c30020218a85cb8324381d683774c5416f4b7f80212062a047a5a62a17fee1096fef6e074c86eb404a1dfdedc0ea9081f03671000bcf81b388005c7c0d9c4002c3e06ce200159f03671000a8f81b38800527c0d9c400283e06ce200129f01f5b001276684b403f352a21181471068029f01f5900122ea01ad80062e400ac5055501724068c50573022de005b1a17955405e9035ed73822b8040001e2082b981131ddd9a17955405c441a3dae7045500eea056b02254e19edddd9a17955405d44347b5ce08a601000046400011454c424a60bb04640ad6044b95867b7776685e555017711a00a621253017609cec1d34ac33dbbbb342f2aa80bc89a02b581129ddd9796590d005c9777765e59a468684aaa79777765e59113653c0000a4e86eb05e5553cbbbbb2f2c98b56d7382242b98115d003b32f681ad183bbb332f320d2dae7044a988494c2ec10900004240ad6044c143413bbb332f721a4356e08820102b5811258e940690d5b821f804056b0226683ad03594c5015341d68340002042e7e000404139ea6212536bb04041023683ad0d000086200010e12988494c2ec10e10295683a2468000425cfc000849cf5310929b5d8212052ad07449b19d000052613945cffc000a4eb9ea6212536bb04254c424a61760849bb01752ad074cb74a6212530bb042413bb41d120d73f00021273d4c424a6d760848277683a24359c040021306212530bb042745a55dda0e991acdcf8e800425cf8b10929b5d821308b9fe0004a61173d4c424a6f5d825293a9a79577683ae4d00eda19ce8906e8070f0cd0ce754868000232052b0f0cd0ce75c8d00a7c07c8400500b82e8068029f01f1f00102e0ba034e16a1490502b58108402a6c42e0a481a0001e502d760007cc0b5d8001e380b5ca62125377607cc082b98107c0258c42e0a48340003c6040003e2040003c50153109298bb03e2040ad6044b62170524340003c205aec000f7816bb0003c3016b94c424a6eec0f78102b98112e5d885c1591b09500009f0ebca62c8af2000f6817b109298bb03da0429cbb10b82b26c1f28f80009d0be2a00027420000268be2a0002620be2a00026e0be2a62125329760988312000f5818b109298bb03d60425ba97621705a509500009b0800009c800009b0800009f0800009a82a621253017609f0bc8003d205ec424a62ec0f48113397621705675f15000139d8c9f06bbf0004e6327c1aefc001398c9f06b94c424a6feec1396ba1c001f2d74188494ddd81f2251885c149360f947c0004e612a0001398c1f26bbf0004e6307c9aefc001398c1f26b94c424a6feec1396ba5c001f2d74988494ddd81f221aed885c1596be2a0002720000273193e0d77e0009cc64f835df800273193e0d72988494dfdd8272d7438003e5ae8310929bbb03e42685dcbcab24254000272000027200002720000272a621253017609cbc8003e5ec424a62ec0f90f42eea65e569dd6f8a80009cb6c4acac3e9a000027200002720000272a621253017609cbc8003e5ec424a62ec0f90ef2561c96b6f8a80009ca24001f20fb2aeba6b7af8a80009ca24001f216f255d4942450000ac800005274f2000f97b109298bb03e479f792aeacec254000273baf2000f97b109298bb03e4a55d34d8494000293a0000273a053ba95742509280005240000292000027200001495310929805d82920a3ba9574277946154c424a62ec0fe103685035aec000fa16bb0003c205ae5310929bbb03e840da141bbaf2000f97b109298bb03d8429b4286be0d77800232f835de0008cbe0d72988494df7608cb5d0e000f216ba0c424a6eec0f211192ed1a37400011900004654c424a60bb0465e4001f2f62125317607c87534f2ed0c9b380001398cf00004e5f06bbc001197c1aef000465f06b94c424a6fbb0465ae870007cb5d062125377607c8775534f2ed14b6dbe0d72988494df7608ca988494c17608cb5ca62125377607ca988494c5d81f3bac19d75534f2ed1ceb5d8001f20362d281b4a06eeecb44834000212d760007c80e1a15ddd96a90d6c06496868577765ae46b7a04a9a796868577765a3135f128000a4800009ceee95dd4d3cb4342bbbb2d2886800000a4eebc655dd4d3cb4342bbbb2d38e9505eeeecd0b4c8374000109070f0ceeecd0b5c86e93bbb39342d520de50ad6044cb2a06817aca835a0e1e196490d847000094e80007ce814a5e1e196591b08e00012900002520001f200004a54c424a605d8252052f0f0cb2c9b0898000527612c000253baa62125300bb0526408004a64c424a605d82522729e5e1e11d9c98d89652d1500fcf89814614a708f800052653c0000a4c2780004a653c0000a4ca7800014994d4c424a6c1760a4cc100094cd88494c0bb04a44ad3cbc3c23b3931b12ca5a2a01f9f13028c3a09a18d89652d1500fcf89816440dd02a7772686362594b45403f3e2605d10680004254c424a61760848287847772686362594b45403f3e2605084375a808004260c424a617608488d2f0f08eee4d0c6c4b2968a807e7c4c0a308d847000094a11c000252888004262c424a6176084883a99787847772686362594b45403f3e2605284d029f01ebd00119c00d0300680a7c07ae4004601a06034b6a8007840f8a10a181aca62ada50010b06c50000fd0452c1a000102100008082b69400424100008482a7220040410000fb045868210001098200042751b28a3411800084c500021308e0001294354ca69ba084000426080010900002525bcb9a99465a5b4a00213a0000f913aa83401abaa8680930eba340d4a8987524d2da500109d0000f9133a834036750d00692ccfa340d4a9966724e57ad8e08d05cb638234152d8e08d040003e50b63823415b0c11a09dc98d34d4a884504cc40f4b1c1064800b92c70419200296b1c1160a56c704582a4b1c1064800a12c704192002961820c90012b1810b1002ec6966a544228262206805b4050346503767240241a6b50a50b08ece481486800008c800011454e22004642948584767240e468a7044009c8000424000119d0d2ca42c23b392008915b1c11c305b1c11c2f5b1c11c2e5b1c11c2a5b1c11c295b1c11c285b1c11c2b6182384ab63823848b6382386219dd89655514f8e8cca49888684c3824610d009bbbb31b12aa6a2a01f1d1a9995149311108d0a2420d00e1e19ddd98d8955351500f8e8d4cca8a49888846851a10d847000094eb40a3150f0ceeecc6c4aa9a8a807c746a6654524c44423428f08d8470000948000129000012914e11002520d2c543c33bbb31b12aa6a2a01f1d1a9995149311108d0a4426908980005274538440094eb5c2de962a1e19ddd98d8955351500f8e8d4cca8a4988884685261108a9c68801495381100292000012953811002925381100292a3a1916f4b150f0ceeecc6c4aa9a8a807c746a6654524c4442342970e8a660415e00257800340084a801580068533020ab0015800d0021220076c053801a8e02b5c0522e00d00062280242940188a008003354015c0358dc001cac02ac0a000cd300411283158bf706698033c0a701a31d80039480650511b03463b0007270080007c6028505007c6026c1a085014022980cc2a60a5330209d001186be0c0004b8794c6860012b06c5088814022880c4040118812c58104d800a7cba8d7c18000950800012a131a18004a41000025208ca4440a01198808022f0258b020990017aa97d35f018000a22abe4c0004a756340c00298b24180049c109ca01004e766f79552e4a537c3600029329e0000525f3600025329e0000526536370c00292c9860012909802009cca78000149945e554b93a7cd800094ca7800014994d8dc3000a4b2618004a4260080272845e55544bb2d3e03000149d7cd800094b2618004a4129e00005259179554d2ecb75f2600025232418004a435feaa5e44934c6860012a1a51522205008cc4040111812c581046800fc6ee805aa537402c8a8d92000129008ea891d376480004a4035ed448929d30000159d000025237445bda89127428a072f29a340000129d595a800c1f004874b2f2849a0000094800009a20000264285005009a2d400648ee296522994e980000acee890400129d0436765dc52ca4573a0000094aad400649d2ca452c326ee890400129d046b8a5948a58a5a085005009e3ab50019274b2914aec9bba2410004a7411ae29652295e90000052400002922410004a4000029242801402921b433ae29652295c477448200094b42b52ca452bab526be0c0004a741110280466202008c962c081b40074a452d12369418ae2bc2003de048a4ca1a00008b087c300011105f0c00045417c10ac2804441804007b40934b9368d00004484000023200008ca1405008cbc2003d604b532e4c49a00008c87c30001197c30001197c10ac28046601001e9025baa99726640f821585008ca1405008ca141401f2c680c002b3a85280325aa0baa99726641f0c0004640001190000f900064b50a00280565a575532e944d4e8329e1001f2b0e4da1a0f860002242804007cacbc39312347c300011900004658d0600139d03532f0e4cc9a0784007e835cc9b434100800f922cbb9931234100800f93eb913686e81261c89891ba0324c43b9133234000094b1a18004a40955310ee44d49b29e0000527418d03000a4ea14a00c96a85e554c43b91372d00003f8400066b008443ca1a00007d08000cd2010a487b469a86bc2003e49947243c49a000009a20f8180009cc02003e495baa3921e64000009c86800009cbc2003e497547243cce81a251c9438f32680f8180009c897547250e3d4b463b00070a026c0d0085c852998101d8008c1b4a63460011304c510010084c008021e093b0d00004584c68c0022208000222084a80080426004010969851a346e954cc69a262000272c6818005275300201399802009ca7dc5ad4cc321310001396340c0029200001496cc00804e660080272fa3716b53314e86446001190d7e9881d1a63460011c7510010084c0080212d0ea1ba02cc43e8d940001290076a8988724d1940e114340000465ad4006450090e521346800008c8000094eb50019274d290849b29e00005277488800232045a694842529e0000524000029200001492220008c9a173e9a52119dd08008042600401095845ad0d394a2b10018ec024326506800010a131a60010305a800c720122423d13121a0000418400010925620031b804e5611e89991a0000424c6980042611637300094b50019274b2b08f44d49b28c26c6f98005261250000a4ca708b1be600149dd634c00212000109034b2b08f44d481408000a4ca30a31be6001498514000292ca180042417e3d2cac23d1373a00004246a00324e5611e9289a91bac6980042740ad13683508000848c8180042416c0bd2d13321a84000424640c0021236cc40bd2d1352341a800c931a5936834d050af4964cc868043ca0d0d26413d0f121a1a00008ca4bc13d0f323400004658d0600139d342a25e1209dda195892479c4d09a000233ac9830009c93004013966b8b3a897848277686562491eb1686a0030c8044dc068a29a800c2e012e06906291ea7358bfee0f30546291e87358bfee0f3048eca0d25483148e83dac5ffdc23429520c523e0e6b17ff708d090a028046854a0eca1a4a25483148e845ac5ffdc22c2088814022c227453b68d000025225483148e845ac5ffdc23212a418a47c1cd62dff70949110280464d5514ec49a124000253a12520c523e0e6b16ffb84a52a418a47c1cd62c7fdc2933d79715514ed482680004a653c0000a484d483148f839ac5bfee12994d2a418a47c1cd62f7fdc29327d0bcb8aa8a76e744a906291d08b58bffb84641110280464d3114ec48d680e4ec3da1a0000465cf60004640524ec3c48d045750342140a010211283aabe83402200a01091f611e9d55d90dd00880280424b3108f4eaaf48d0000094eb7444a998847a7557e4d00e4eaae3c4837400848275571ea434160a414917d01a000071202850a00e24045a191245d9035cfc000808222c8a90a62003310121393432248bd20d73d8df000870b1a60010e100008382c6980040e04c6a146a0103816a0032f0111b93432248bd21ae7e00042840002142000105040002050242814020502c40065a0252ae4d0c8922fc8d73d8df000830b1a600106100008182c6980040604c6a146a0101816a00324a9655c9a191245c44d0634c002120001092a850028051170800e9d7aa595726864491711039ec6f800425cfc000849cf0c000a4b9e8506280525e2003a5cf0c000a4b8f329655c9a191245cc7435cf637c00212e7e000424f1001d2e7860005250e9655c9a19591245cc400000149634c00212000109384007480000524b369655c9a19591245d474c69800424131a851a8042411edc9a19d91245f906800020e090a05008382c40064a8584726867644917310dd31a60010931a851a804245290ace48d00000252d10ea69a52159e9341148502804041620032496941a31a60010e131a851a804385a800c92845ad0d0401002122495845a246820080109325054064c95845a24d540c6c4d00212d9495845a24000014994f00002920636268010900000526925611689d009792b08b4c80e7830002b3ac6a146a010942814021267b10e6a81ea815942850074ea867de4ac22d53a000309010001d322b0ca5406120253141ae7b00023c3ca8528030701000084a142803b41d68824cd0d73d80011a100004684950a5006480004250a1401d200008c890824c246c658000273ae78c0009ceea002010980400e96ca9a190824ca4d8cb00004e400004e5cf18001390000139d00001394004021300801d32a6864209329119180002b3a0000149dd000012933d8d72900f540ac9c73aa6864209339d6f750010084c020074c648412b263234dc22c6a159a804a6116350acd4025263511350084a22a1c01d30b2104ac98c9a4294019200010942850074e882634c24375eea002010980400e96c9082634c6468000129600004a74000094a002010980400e992104c698c9a30000139dd1a800c93cc84131a632d014c35d06804908986a48680c8c1501932621130d591a09b280d28ba28423650340001e60b1ac001f60843757236241a0000f1040003e41528a15d5c8d990d00007f0b1ac001ee09f0637600116114a42bab91b5234358d6000f5040003d4169a9a69485757236113401a9a694857572653631350928000525f28c18d7b000a4ebe0c6ec0023200008c800004e75e29a5215e9d9d5a195655504d85f448494000292f9460c6bd8005240000293193e0c6bd800525f0637600119000046400002720000149a0a694857a767568655955413617d1d00007cb1ac001f2142bd3b3ab42caaa5209b0bc8868d6358003e432b0af4ecead0b2aa94826c2f6234689a169655504d85c440d0c6b0007c89d9d5a169655504d85d441a0f0200f911c2bd3b3ab42d2caaa09b0bc88683c0803e4c8bd50192e5e15e9d9d5a169655504d85ec4685a165553104d85c440d02176756859554c413617510680850af4ecead0b2aa98826c2f221a1a196857a76756859554c413617b11a068d34b42bd3b3ab42caaa6209b0be89bade8d9c500804e4874d2d0af4ecead0b2aa98826c2fa2d1102dc01aa8280030780411283154bf7060f00ca0a700d36000d4c0422e034d80035101642959140d0b15e14a660456400864506b9ec0008d0d28c510010084c0080212093991435cf600045840001161000022209a80080426004010969864d1a000012973c60004f1d5a30d4cc32126800004a5cf18001390000139d000009c8373695330c9488c8c000159d000046468000052482c7b9b4a99864e740000253a06a6634d68aa002010980100425a199343400008ce9a30cc433212374048681642434038464d0d34d1c652119091a000012973cc00094800004a43452908c8c9aca0457ba0803f41223213683400020421cfc000870bc0803ec122c33b13121a00010c400004275ee8200f9497867626646800042439f800109845cff000252f0200f949786762664d0845cff00025200004a40003e75ac12f0cec4ccb469ee8200f94777626241a1cfc000849e0401f290ceeec4cc868e7e000424000213a065e19ddd89a91a0f0200f93a3b3213120dd0387766426643404ec3da0d013609d87890d0692a6209d87991a0d000025254f4b3104ec3dc9a0c514cc08918010aca06a94035ab683750000106125c035ab121a00008a23400021272d00d6acc8d0dd196806b5664d01c03bb5ab321ba06bc1003e4e5a01ddad5a91a683c1003e498d6c6ac48340000849a3c1003e521dad8d5990d1a445626d0340001f3a05dd5898906908000f9404002120b605dd589990d0092a01a0131554124901a060555049240d1a4e2aaa092c83410020084a74138aaa824d21a2252191053173ee109026209c555412791a0d4008021369e866209c5554124c4d4de8894869414c5f9f709ca72444a433e0a62fcfb84e74894864414c5cfb84246ee86621209d5c5a1915d41245f45a04700d01c0692288581a00007b82114b06b5c60008e3a80007a82d3868448003e5b13000466201008c96c928d0890007cb6260008cc40201195aa92d340212c28680659634683434d2cb049af5e9a83e04021220dcd34b2c32d3422252834000084b490f08944868000232344bc3c225323414c503404d3141a02570f08984868dd6b44bc3c226323400001296b8600094800012900001291432f0f089949a35ae06000a4b6420004a753967432f0f0899cb5bad690f08da98c830ebe0727c005475f0393e00293af81c9f00141d7c0e4f8009d6c0e4f800956c0872018413e3329221a171331006829f01c9d00105c17400d05d04f8e85c16900683413e3a1705a40358dc001c6809a0bc82905655d04f8e85c144406b1b80038b010001c5808000edc050a1401db808acaba09f1d0b828881ae7e0004041114e17a1400071202213ab92caba09f1d0b82a8835cf637c0021c2c69800438400020502c69800436058dc001c380b1a851a804360446eae4b2ae827c742e0aa21ae7e0004284000214200010181000086408000e14050a050086408a55d5c9655d04f8e85c15c46b9ec6f80041858d30008308000402058d300085c0b1b8003a58d428d40217022a59575725957413e3a170591341cf0c000a22ab1a851a804250a05008490a1401d3aa1714b2a481cf428314029285002805258d30008480004240003a50a00500a4a071ae296559d0634c002120001090000e9d4280140292f3714b2ac6c818d428d4021285028042400001494285007480000524322e296558e9d7158d30008340b1b8003b2058d428d4020d023db3a83400020a080004160400074a140a010581142c233921aca000109634c00212c6e000ea816350a3500848a5216119d91a3531a851a804250a05008490a1401d3aa14d290b08cf49a10a00a013931a600109000084800074a14014027283674d290b08cfc8000009c98d428d40212850280425a850a00e900001390c8b3a69485846711d0634c002120001090000e942802804e5069a521611c59f93418d428d40212850280424850a00e9d509485847667a46831a600109000084800074a1402804a50686521611d99f93418d428d40212850280425a850a00e900002522d686521611d99c440c698004240002120001d200001494280500948c6b5a1948584766731d73f000202088a0001d212d2835cf637c0021c2c698004384c6e000e909694343a1800109201003a492556b4687458df000848c6c720074a56a6556893550e8600042480400e94bca9955a65480000a4ca980001490e8b1be0010918d8e400e94e6754caad33a012f2eea6556a93318d30008480004258ec001d3a85001402b2e1001d3af59f7977532ab5ce83820074b675ad06e828684675a64344500011918d8e400e924958684675aa46b9f8001021250000e924c50683a1800109402007492a628683a18001094020074acc2668d39e3000273a0001d21a9984c24d070400e96ce99a0dd030d08ce98c868380db141cf034c50000f9041e0dd0000f7050a0280471d4a154348a0007ca240008c911028046496521746914000f94480011922205008cad54a429268071854ad0d004942a51234d00a192854a64d8ce8000293ba0892870074be50c942a5328ce8000292000014900000a4be03000149044943803a692864a15299dd03a3428374000212090ed1a1a00008c8d72f0ed048d096940d0175a5068329c3ad6868dd6a852f0eb448d000004a4000094a1402804a400004a553cbc3ad326e86eec8040094912e6d69e5e1d6b96870400e943943803a54bc3b02d3235c9831aff900465a1aa21db96890d0a59b680d1a2bc2b8259b681aa280000fb040003da043b38a59b320d35650698076714b36a43463460011458d1800448418a5201d9c52cdb91a6b1a30008e200008e20000f504534a403b38a59b089a63460011900007c8807671674b36e434191180046620401f29b2500ece2ce966c22340201d9c5312cdb90d00e12900ece298966c2234d00a6979487804ce4ddd3539440009c83a5c534bca43c02608b469d18d41ba00002128c6a1a00008c8d6c6a3406aa0681735506852b3550d1ad25623551a0000094b1a18004a400004a4000094aa735d3653c0000a4ec226000149d31a18004a40d1734e6a4a536370c00292c68180052611634cc00292c68180052400004a40c395734e6ace9b348b6035d1ae4c10f571c0232d0346e35d0dd048140d0f8000f934737120241a1f0001f3b1cdc48090d34073712024694cc080c8013c341a0a480034872f03f940091a0d052400344495c101500288341a0a4800d021cbc0fe100253e03f840089198d0682b20068940514cc0808801266341a0ac80358800c2300486280308c01112570403c00b4d48331a0d05e4034021cbc0fdb00253e03f6c00ab02959574d48331a0d053101ac520cd490addc1f380a184401f380b1a8329242b7707ce024495c100b00338294cc08058010c8c4b2ae9a9066341a0ae206c428629067a4856ee0f94048791007ca024795c100900257b0201200579c5ad9189655d3520cc683416c41a0001078116e480083c09306aa4c0118404683588524859bb84610123cae08038012bd810070039c5ad9189655d3520cc683416c43496940000045f0163506524851bb845f015e716b646259574d48331a0d05b11a00004b18470000930908adda4004984460001174062c6a0ca490b37708ba0267a9716b646259574d48331a0d05d1340000948000122116e12002442000008b602c6a0ca490a37708b602d7952e2d6c8c4b2ae9a9066341a0be2000025308e00012c48456ed2002588460001164062c6a0ca490b37708b20336cea9716b646259574d48331a0d05f1d545b84800922068651b08e0001292115bb48009481aa61b4d51408c00022980c58d419492166ee114c057e614680001230401aaa634d000025212846000113c062c6a0ca490b377089e02d7755304a54a000056740000298adc900109554d012005650d6194921406ee159d31a832924280ddc2b22659f775530ce80000524a6809002b286b0ca490a03770ace98d4194921406ee159059f775549314800001495340480159435865248501bb85674c6a0ca490a03770ac859f775530cd4eca2b76900129554d02400a4a1ac32924281bb85275d31a832924281bb85244f5dd54c49b24e000094ca708adde90014994e115a9cdf6c00a4ca708ad0d730ca490befee14994e115bbd20029329c22b77a40052529c22b635c8329242fbfb852449f42eeaa624e9d9c00012994e115bbd20029329c22b539bed8014994e115a1ae61949217dfdc29294e115bbd20029294e115b1ae41949217dfdc292135dd553cc49d2d129c22b539bed8014994e115a1ae61949217dfdc29329c22b77a40052529c22b635c8329242fbfb85242f5dd5524c49d2d150363400004a56e48008494d0480139435865248506ee139d042aa5358a419a9214377094a1808804a58d41949214377094b429351b08ad8a720cd490bbfb84a6115a1ccd64025308ad8d720ca490bbfb84a508adda4004a44a493d34a6812005250d619492140ddc293ac520d2490a1bb84a58d419492140ddc292890220129272e6924c9129c22b539bed8014994e115a1ae61949217dfdc29329c22b77a400526115b14e41a692177f7094ca708ad8d720ca490befee1498456874f59009492ba1734926ce8629067a4856ee0fa8121e4401f5026775068c28110ac6a0ca490a37708c40af433be8680002210238a000008bc0b1a83292428ddc22f03a5e19dc91a00008f8232816a65e19dd9349c00023a0a9a048014450d619492140ddc288aa08f73532f0cef489c0002360a9a0480149435865248503770a480000524c6a0ca490a06ee149147b9a9978677a7403dcdad4cbc33bf246460000ace80001290000139dd02168dcdad4cbc33b88e8c520cd490a0ddc278a180440278b1a8329242837709e2d42a997867766a4d0a6812005250d619492140ddc293ac520d3490a0ddc27289811009c88d6d532f0ceecdc829a0480149435865248503770a4800005258a41a692141bb84e58d419492140ddc29289811009c9b46daa65e19dd984741ac40064eea954cbc33bb31ff268000004e54d0480139620032400004e400004e55bd4cbc33bb31f88b402cbc341bbb235280004654d0480139435865248506ee139d046a79883716b1ee4d4a00011953412004e50d619492141bb84e400004e4c6a0ca490a0ddc27235ed3cc41b8b58f088d629066a48501bb85650c008805658d4194921406ee159685a17b4f3106e2d63c63ad6cd530480139686ccca490a0ddc27252e85ed3cc49c1b8b58f28e80586716b1e64354d090025286b0ca490a1bb84a5a08b310ce2d63d48d534240094a1ac32924286ee129000012931a832924286ee12916aa6219c5ac7b9342aa6812005250d619492140ddc293a0857955310ce2d63c2200000149534090029286b0ca490a06ee14900000a498d419492140ddc29228af2aa6219c5ac78474534090029286b0ca490a06ee149d31a832924281bb85242bcaa9886716b661e3105340480159435865248501bb856755402400a4a1b432924281bb852446c9bcaa9886716b661e51645067c0856ee0f931a833e042b7707c8c520cf810addc1f2c4a0cf810addc1f287d77716b5736291e310d5ba4003ce04385218a00c72012a18114a008c0d51410f638031b80575dd41a00010304b7240040c1087b1c018d4035dd43412b2d29ab12eefa3429a12004a54d0900252b539a36004a400009494d090025287472eee49a000009480001290000252b70900129000009485c51cbbbb20a68480129534240094ad4e68d80129000025229a12004a66591472eeece8534240094e8a684801295b97776524685b8480094b412eeeb048d0012eee9848d1a0b5472eee98c9a0b83432e9ab1868534480119000044845344801195b9251a0000119000046740000464534969a14d12004663253712004e400011914d12004655ad349120dd53448011900004642ce5dad34933a1a05850d05344801191492c68d51404fd40d01119988fc785e906832921e199988fc785c4434dd0000fe1053878666623f1e17111a000012900002520001f42a68480129070f0cccc47e3c2e22690898000527400004a7428dd5cc3c333311f8f0ba88844c0002920000149000012900000a4a9a048014914375730f0cccc47e3c2ea3a03243c338b3311f8f0b98869a12625e1e19c59988fc785dc468dd0000f9053a9a7989787867166623f1e17b1340d88fc785d9034d0a5ddd188fc785f90680001095349002120c3423bba311f8f0b9886820400109d45cbca43423bba311f8f0bb88d004580d00581a10aa69200436050d61949214ddc21b03b0a6350652485377086c084983400021e0b9ea6f20043205cf4358652485f7708640b9f80010c8139ec6a0ca490beee10c810970d00008682a6920042e050d61949214ddc2170200010b8131a83292429bb842e044c6800042c173d4de4008540b9e86b0ca490beee10a8173f0002150273d8d41949217ddc21502266c24a0001445594e1173d4dfe400a50ca708b9e86b0ca490bfeee14a18bf0002120ca708b9ff80014a173d51e40084c0ca708b9ec6a0ca490bfeee14a173d0d89949217ddc213024ee8c272f0000a4c6740001499461373d4dfe400a30ca309b9e86b0ca490bfeee14619bf00020e0ca309b9ff800146173d53e4008440ca309b9ec6a0ca490bfeee146173d0d99949217ddc2110245f3d7558494d52400a4c2486b0ca490aa6ee149940004261250000a4aa4480107818498d419492154ddc29286c8ca490a6ee1078127a6140000149534090029286b0ca490a06ee14900000a4aa0480109635065248503770a4a1b03292429bb84244d098ddd6e6fc00084b73d53e40084b73d0d99949217ddc2124754cc6b400002930929aa4801498490d619492154ddc293092800052552240084c24c6a0ca490aa6ee14943646524853770849746a6609d8ce80002842a92a100010a15409002124360652485377084a412a3350000567400002932a500002a8eca000212a9120042422e7416eb4534900212cda800c9d53a982d4613a29be4801498514d52400a4d10000292a4000425542400848f9997534f054ee9a12620b4c0000292d9bf000213ae7aa7c8010973d0d99949217ddc21222e7cc4113aa6920042c14358652485377085836298d41949214ddc216088eea0d73d4de4008482e7a1ac329242fbb8424173f00021209cf6350652485f770848223bb2e86a9a12004a850d619492143770950d2aa0480107050d81949214ddc20e0889312eeecac8d845cf537e400930c22e7a1ac329242feee1261845cff00024c2e7aa3c80105061173d8d41949217f770930b9e86c4ca490beee10504959897776564d554d0900244286b0ca490a1bb848840000910aa0480103058d419492143770910a1b03292429bb840c125e4c4bbbb2d2a4000052654c0000a4c22e7a9bf2004b1845cf4358652485fddc258c22e7f80012c5cf5479002020c22e7b1a8329242feee12c5cf4362652485f77080824e674c4bbbb2d3b08b9ea6fc80129845cf4358652485fddc25308b9fe0004a5cf54790021308b9ec6a0ca490bfbb84a5cf4362652485f7708492f2ee625ddd9793d708b9ec6a0ca490bfbb84a58d41949214377094b9ec6a0ca490beee1096350652485377084ee90c50064ea867de5dcc4bbbb288e950240083090d81949214ddc2129312f04eecb48d39ea6f2004254d240084b6b6a003275939897827765a4dd39ea6f2004254d240084b000009cb6a0032400004e5dc4c4bc13bb2f21bae7aa3c80109430022015973d0d89949217ddc21249e5dc4c4bc13bb288ee866e625e09dd954f9342141306a100010f054506dc379508000868200008982171a00008883aa180440272d00064c08e6c64c000149d9c00023c29820009a244c08804e66d490a6e0c8817eb55464c00014900000a4ece00011a14c10004e489811009cd26280c781da36bbb19600009cee8d40064a585363260000a4ec6780002729880009c8d9a9242bb8325f6e16351930000524000029319e00009cea62000272369354064dd1b8582750c0440252d0c2a8d4a000119691204402528da9a38524d0904a1ba34d904a34000094e80000252955530449b29e0000527400009480004277410ef2aaa60994a7800014900000a48000129000084800005240000292430044029228ef2aaa6099d11411dd41bacb02000870844878677243400011900004486040010a14302201121121e19dc91a0000232000109d6b500193a870f0cee49a00002320001090000139000009ca180440272d40064800009cbb8b3a9a5989087867466655d57554b4833173842700008ceb75302001396cd49215dc1934b97957167534b31210f0ce8cccabaaeaa9690662eb0ea0400109243c3423a3332aeabaaa5a4198be88681b54e62421e1a11d19995755d552d20cc5c211a86088042745d9d19995755d552d20cc5e441ae7a90d67a80425cf53790021250d04ece8cccabaaeaa9690662fa21a0e7a9bc8010900004250c50064eb095908682767466655d57554b4833170846839ea4359ea010921822010962003250c0440252834b432b210d04ece8cccabaaeaa9690662e509a1e00d010e5e075c80129f01d720042814e01aac140c06f42808e2b8233804ae6046700aee0680007ec096d5000fd810238ae08ca012b981194037068e5517c548558c3420cc490a13708d0ad0d3312428edc2342833124284dc23a080002260a0cc490a137089c0b9e3400001161000044415b45001161000046c1000044a043340833124284dc232b434cc490a3b708ca0cc490a13708c8200008ca0cc490a13708c960b680a002b2833124284dc22e0e800022e0860f8060002b3ad020abd7ad2210008ceebdaca0ee8d741594340833124284dc23200008a2833124284dc2320ad2b28d01066248509b84640001194198921426e117052b29a16d1400471d545094a1a0b434cc490a3b708a2833124284dc228a0cc490a137089829294685b414004e742529a04198921426e1194947fa1a344a48251fb23468b46aa1a00001195b450011914a481a92340b6828009ce894903524d1f018000a4eb5abd29206a4be0300014900000a4800002925b40a002920000149a6b3a594866835e74194219a08090d05400008c96a4219a08191a000004a56d0a002520000464a964219a082934000008c94843342d105234088400232bb4b210cd0b441c9a16d1400467443342510321a16a6b0c81ea04654c3202a81193250cd0944148d3e06000273ad172964a19a1288393405c0d71430a04c1b0800082834a22822c2a86c20002060800022c200008f09066248509b8458459885d1a000042408331242813709ceae54cc4292680001096820cc490a04dc27200002732eaa6621594e980000ace80000149000084ee82166dd54cc42d3bad6d6d9297553310ae94b416161343400010930164c42c2123448582d0d000042402dcc42c1123404765068000213ba0850eeda1a000084800023200008c9066248509b846429387762469ad043a493877664d000004e400002724198921409b84e43bba4938776a46b6cc08004e5cccc490a04dc27252e75dd249c3bb73ba0d245950680004240000109419892144dc21321d674375b4c464bc3ac923611c000252d08e000129310b532f0eb2c9ba4a2c2f501a4198921537074ad0d331242f6e0e90000ec4a9998d6554bc5f90340003a4000722b6d000e903b3ab331acaa978b988344198921537074ad0d331242f6e0e90000e9186807675666359552f17710d02caaa5178bd20340bb331acaaa5178b8881a05ddd9998d655528bc5d441a02486847776666359554a2f17910d024c4ac3423bbb3331acaaa5178be88d00aa69e62561a11ddd9998d655528bc5c2135f388000a4c66f74a08331242fe9b8526537ba3041989217f4dc292d340d173534f312b0d08eeecccc6b2aa945e2e309f35b62a0029319bdd282d0d331242ffdb8526537ba305a1a662485ffb70a496d02800a48b6814005240b39373534f312b0d08eeecccc6b2aa945e2e50e804b00d00b01a50b30a382821e06800078c0b5d8001f102d7600078a026b90662485e6e0f881093068000784080007bc0800078602419892149b83de043c340003fc16bb0003da05aec000f0404d720cc490bcdc1ed021e3612a00013e1d794457c0007e82e2bc8003d605e66248526e0f58110f360f947c0004e5f1500013900001345f1500013e18c0007d82f8a80009a8312000f4817c50662485526e13e1899892149b83d2044b74a84a80004d8400004e400004d8400004e85f0001f20800009982f2000f3814198921409b84e85e66248526e0f3812679ebaf8a80009cec64f835df8002730760007b83193e0d77e0009cb5d0e000f98c9f06b90662485fe6e1396ba0662485e6e0f92525d4d83e51f00013984a80004e6307c9aefc0013993b0003d418c1f26bbf0004e5ae970007cc60f935c8331242ff3709cb5d2331242f3707c90d772fad7c540004e400004e6327c1aefc0013983b0003cc18c9f06bbf0004e5ae870007cc64f835c8331242ff3709cb5d0331242f3707c89a1772e4909500009c800009c800009c800009cbc8003e50662485026e139799892149b83e47a177532eceeb8c0007cbe2a000272db2561d4d6e30001f2f8a80009cc48003e41f5d54d6f630001f2f8a80009cc48003e42de3aea12280005640000293af8000f9790007c9e66248526e0f93cfbc7527612a000139dd7c0007e2f2000f9799892149b83e539a9b0928000527400004e7630001f208774e7a84940002920000149000013900000a4c60003e48331242809b852451dd39eef28c29066248526e0fe10da140d6bb0003e85aec000f08135c8331242f3707d086d0a0ddd790007b0bccc490a4dc1ec221c3c334121af835de0008cbe0d77800232d7438003e5f06b90662485f9b8465ae819892179b83e48c878668246e800023200008cbc8003e5066248509b8465e66248526e0f91c3c334126ce00004e633c0001397c1aef000465f06bbc001196ba1c001f2f835c8331242fcdc232d740cc490bcdc1f23ba87866864db6f835c8331242fcdc232833124284dc232d720cc490bcdc1f2833124293707cb7582ea1e19a19d6bb0003d410362d281b4a0dddd9689068000425aec000f1040e1e15ddd96a90d6f40c92f2d0f0aeeecb42235bd0000252092f2d0f0aeeecb4226be250001490000139d6e95dcbcb43c2bbbb2d1886800000a4b75e33b2aee5e5a1e15ddd969c755056eeecd0b4c83740002120dddd9a16990dd2777672685aa41a6292c281a7c000788215ac2834f8000fe1650d6143611c000253a0001f3a084b0a3611c00025200004a40003e40000949066248504dc252154d3ac126ca78000149dd0000253ba08573534eb0ca53847c0002930898000524000029308e000129844c000293089800052508a0cc490a626e14908ee6a69d619d076e6b1a1ba0e625dcd6191a1342c681ba089ddd9a1619068000424833124289b84244eeecd0b0c86eb6020010940cc490a26e109233bbb342c323611c000252847000094c4400212899892144dc21241bbbb342c32694f80f9e00e580a6c5c343090006af80a53e03e6802008c900591910b868652001a1380a35800d0970034000a23004e00d00602cc0356da001dc80f20a46056080a1f0051701ab6d000edc0400076e020001c8402848600e42016080a1d006e068b694004060461400143600f429c1be2970280080408a341880df60177c3400011d05cf600047412e050010f048c1800df2017c68e78c00098822288480c0223c02000088f00800042e04334d5aa328396005316ad528c1cb002989cf0c000a22aada050014c5090c01c5c03a84a280949005218d5aa328212e5e01445ab54a30425cbc02889cf42430c029284801805256d4240ac02888000e2a0142400c0288849013281c65d356a8ca084b9780525ab54a30425cbc02925b50902b00a48000e942400c02920920265e2c6ad464c000149d3552e30c60046423f56c6460000acec68c0001491402000a4ed100074931927fbad0848600e96928a026433f24fc9d0dd0001d2d0e2b27fad000011615452e30960045875a8abca6800008c800009c8a5c612c008c800009ca1200c027200001395baae5e25a00002388a5c612c008e223baf69a013800045126baae775e6401380004654d755ceebccc5f0b001ca80be0600395012e0500109110eb1a1aa7aec0072602a72ec007260219ea8345b680072203ca21c1bf1e921a2a0bb001c780b60a5cb002342d829684cbc02342474c4ac1bf1ed237516da001c680800022c28480c022c21cc4ac1bf1ed26ce00004d18cf00004d11505d800e96c14b96004485b052d09978044845b8ae9895837e3d1100a72ec0074add4003a750900180565baf3ceb8ae9895837e3d31d0d82972c008cb60a5a132f008c969a62560df8f7935a39e1800149d21203008c80002320001091775d4d312b06fc7a62d1505d800e909d06fcae7ac868a82ec0074e8d312aae7a2548d8cb00004e745b6800748e62555cf44a93746a121803a4d071bcb89895573d12110000052400000525cf0c000a4a121803a400000a48506f2e262555cf44847425042b4290b0680000862b6940043c15b5092b008782b694004160447868000104400010d050903008682000104812c68000084ada5001095b5092b0084ada500103812a9a4d3448a848180424125950685b4a0020e0ada84958041c125950d14ad445951a2115b72800930c22b6a139580498508adb94004a655654d540000122142403009108000094c5955200002932a60000524422b6e50012c6115b509cac0258a115b7280094ce675e2c93a2115b7280094c22b6a1395804a4976b3a952115b6e500159dd8456d4272b0094a1201804a5cf0600056756d424ac0212848600e94240c02120919f76b24e8240ace8d1a422b6e500129948159d374000009c908adb94004a640ace86b9e0c000acada849580425090c01d2848180425a2433e05649d04ab6940042848680a0d0000218850b06804868000084eada500102129593858340a46806bd4ac9c2c1ab207234692ca068343512160d650190d023d5068d4847aa1a1b052e5801145b052d099780451469ea894f0000293a000011942406011923d53409aae7ba1ba0a62555cf591a58542430072c0b04052700dc068214000a4a011c0d3d0003fc11467b101b2ed835c53d0003f4120f60036761a3288480c023200008c8637448400094ea361e714d000013984580004e448400094800009c800001397bd9cd6c2230000acecd00004e406b5f42f6709d1210002521a92734d847000094e9a21af28d84700009480001290000094a1201804a474cbda69a42400c0293a2b8a65e25b29e000052761130000a4e88480601290251404ca45c53332f3294d09c0300a4a1200601498450930300a4a1200601490000094812404ca0e35c53332f53a08480c0233a0eea1a1a04d2f16ee48fc1607470395802f3a381cac0171d1c0e5600b4e8e072b005090c01cc2b3a381cac01128a025e80461dbd9d347e90dd48a8a0680003e5a111d9bd5090680003e40001094240c0212243c33b37aa521a8483007ce8da15340d1874f0390802d8509a97a034b6a8007840842919d79352d9034b6940042419140015c808756f675e4d4be41a2e05001070451a0c406b202fd0efceadecebc9a96621b17c16003ec117028008282460c006ae03a625e1df9d5bd9d79352dc46b56a9461cb00272d5aa32872c009cb56a944a2809520158a99897877e756f675e4d4b9135ab54a30e5801396ad5194396004e40000268800004e56d0500139000009b08945013216753312f0efceadecebc9a97626ad528c0e5801596ad51940e5801596ad538c396004e4d9880009cada02800accc10004e5aa3e359d4cc4bc3bf3ab7b3af26a5e8e80054cc4bc3bf3ab8b7b3af26a5d89ad5aa51839600525ab5465072c00a48d34bf6753312f0efceae2decebc9a97a26ad528c1cb00292d5aa32839600524000005256d02800a48000014951ecea6625e1df9d5c5bd9d79352f474002625df9d4b2934d5aa51839600525ab5465072c00a4c5f05800f9dd5bd4003e42dd9cc4bbf3a9672356a9460e5801496ad51941cb0029317c16003e4000029200001495b40a00292b7a8007c8a3b398977e752ce754f5ac007e209d4f741ad5b54003e44283753d24374d82972c008caa0b5800f91165e560dd4f691aa280015213540d1e8001f2519ec406ca2b7a6e8347a0007c907b001b361dbd3490d250ca36121dbd3491a00004a611c00025200000910800002532a69e1dbd3693761130000a4eca00009481add73534f0ede9bc8000029329c23e00014994f00002933800025204a780001496be85cd4d3c3b7a688e80d92d0ede9ac8d00e1dbd993591a84580004e74343454d3c3b7b326f2686a89ba06e87476544d241a0c49406a94b1484cebc24481a00007b096d5000f90486e8cebc24c8340001e426a0001ee0942ba33af09521a00007e27c16dd4004656d5000f504a5e4e15d19d784844680d6a154d34bc9c2ba33af09289a00007c96d5000f928574675e3f12e4346933af2c89320685b54003e49d19d79644a90686a1c2ba33af2c89721ba0f82dba8008ca242ba33af2c897236500004a46800011970ae8cebcb225c9b3800025200004a4464f82dbea002727c16dd400465dd42ba33af2c8908a728d1f05b7f5001598cd40001599d2327c16dfd4005676327c16df50013900001395b54003e40003e5a1c33aea15d19d796448c74133ac259e8952068213a33ac259e89720dd0447467584b3d12e436300008c8d2977467584b3d12111a131500d10d50c7406875665431240d314376665431641b080008082e86000404112160dd99950c790d04240300950d2895858376665431111a83dd15b4ca7d881321740a0004c861173d6d329f6204c8495a09450132912b0b06eccca862226a0f7456d3212a7de8139741092860139845cf5b4c84a9f7a04e509006013921200c02720920265032b0b06eccca8622241ee8ada653ec409cba0500027308b9eb6994fb1027200002720000139344a28099095858376665431113e228000acba307ada650fb102b3b07ba6b6994fb1027274ca0004e49810009c9da56160dd99950c4b0c740d128a02644ac2c1bb3331aa1898923a381d6806274703ad00c0e8e075a0179d1c0eb402e3a381d6805a74703ad00b0e8e075a0159d1c0eb402a3a381d680474303ad00a51404fc09c2a3a0998f89f23447674665431a41ad1ac1015286ece8cca863486861d3c0f20ece8cca89663c8688a2800d231450034628a00d00988e28480680945013290a2988e28c80d012404ca0b1a8a6238a520680247263514c4714e41a03144a280990e4c6a2988e29c868000011104490132241c98d45311c5044680355453920e4c6a2988e28a26a2f749096c300a4ba24800149464e7a12d860149d1ac17167453920e4c6a2988e292245ee92d884b6d80525d15b096002928c9cf5b1096db00a4ad803001490b600c0052563938f7167453920e4c6a2988e29a3af9480009cba517a13b0c0273a074a29c90726352514c47147135f2900013974a2f42761804e400004e63273d09d86013904bbbaa9a29890524c35332b271b14f13e448000acba517a126c300acec64e7a126c300ace87ce40004e5d29bd09d86013929b3aeeeaa68a62414930d4ccac9c6c5021d74520004e7412a68a62421d4930d4ccac9c6c5344d014a930d4ccb0ac9c6c50c43473d0930c0248aa356098954c35332c2b271b14711a39eb62126d804a56c060025216c0600252b35349312a986a6658564e362962680b60300129599895664c35332c2b271b14911a004c4aa61e9a999615938d8a488d343854d24c4aa61e9a999615938d8a689ba074524c35332c2b271b14510d0000465cf42586011904524c35332c2b271b14511bbba2280008a317a12c3008a23a29261a999615938d8a289bae7a1230c02722280008cc5e84b0c02324aa524c35332c2b271b147134070ea4986a6658564e3628e21a21cdc0f7809800685b001a166006823c01a0d2d40341a0a6aea296480d5ba4003e6049850b2b1aba8a5d206adc90010d04d141726f656357514b11068b8240042c148a7e8580726f656357514b510d8be13001ed022e09001090400008b82d0b00e4decac6aea296a235cb54a30e98013c5cb54650e98013c62f84c007ceac6830009f0f2adf2001f22ec2c03937b2b1aba8a5a89ae5aa51874c009a2e5aa32874c009a317c26003e400004d163418004e8400004e856e090013456f9000f9161601c9bd958d5d452d44396a8ca074c00acb96a946074c00ac80002220adc04800acb1a03000aceea971853002220819b0b00e4decac6aea296e3b19600009e3ac5f09800f963418004e756f9000f92c2c03bb937b2b1aba8a5b89a8c98000293a31a0600149dd021601ddc9bd958d5d452dc423460000a49aa004005259403000a4b59f0e1601ddc9bd958d5d452e47775b00004240003e75232f0b00eee4decac6aea297226b96a8ca1d300272e5aa51874c009cc5f09800f95b824004e756f9000f92c2c03ab937b2b1aba8a5b89a72d51941d300292e5aa5183a6005240001195b81200293ad52e30a6004641753100eeeadfc8396a8d20e98014902e80900149a01000526900008c93dd4c403bbab7f3181800e7813a060039e045c12002126807d776f65a4354f5cc007a8214b3001cd022eede7e48359794b74800798231c1bbb79fb21ae82974c008cba0a5d300232e831aa5df0023254173001e2091b2d06eede7f48dd00004640001196346001192dd2001fc239683776f3fa4d9c00009cc678000272e82974c008cba0a5d300232e831aa5df0023254173001f24b99683776f3fe40e82974c008c8000233aa7ae6003e56f9000f918f3b0ee65a0dddbcfcc7758d1800464b748007c9c1b79f921a7414ba600465d06354bbe00464a82e6003e47c96836f3f646e96e9000f91c1bbb7b41fd21ad0000464a7ae6003e431cb41bbb7b41ff234d08a7aa0680001f2a529ea83400020c20618f7434342e90863d246800001294a26003a5aaaa64218f6934944c007486340c00293a05e5554c8431ef20346500c00293bacf795553210c7bceb1a60010c750b19ee835b08000f9640c00213a6483633d243400008cb1a30008cc20003e590300084800023293106c67ac8d01b634d3d241a3470ec69a7ac868019280d65064656132240d0000f216358003c84232b099120d7c3000114556358003f10d6a866561326435f06376001196346001190000f90634600119639486656132a4680007c81070ceacac2654868468656132640dd0d7a77736867615a574b4741403635322322160c0b4841ba0001090000084a848377736867615a574b4741403635322322160c0b6843740002120529250906eee6d0cec2b4ae968e82806c6a6446442c1817108d31f0363600252436302c261817c800127c0d8c800a0f81b1900131f0363200253e03cb221b1816130c0b11000de98055e40145e0006803f4400803aee0038900af0006803aea00242e06c4c00562014e001a2500a98075cc004f3001a002846004e860142300298075c40066006a97800c150045405007e48015b014e00d14cc00609802b40ac807e38013dc034533001822008001aac02740601aac02c807e2801b80d6bb0003d205214082b20aa40141b002440a7781ad7297b001e702a58c0079c080003fe054b1800f5c054b3a06c03d7015a00a0c80152c6003c78049306b5d8001e5020001e5020000fe810000f5404e80300f5405480282e0040003c6804f0d6b94bd800f18152c6003c6040001fb02a58c007a602a59d03601e980ad00505400a963001e2c0278d0d54b1800f0810000f08172b4200d4201b14e79a00000268b5ca5ec007cb5d8001f26b830004e85ae3a030c04e85c10069f00b5c18002720912e1400000272a58c007c80007c800004d84e80030136168401a7402000026e0ccfd004a7400180990b4200d91b429a01ae0c0013c5ae3a030c04f170401b23b868d002963001f20001f274000602b3a00890b868d848a0001597ca3052cf180159d035fae1a05c9d06b830004e754b1800fec040003fb01001120aca681552c6003e40003e4d080364ab55b4000000a4b5ca5ec007cb5d8001f270401b272cccbad5667401555ad0ac4909140002b2f9460a59e3002b3b193e0a59e3002b200001493a0300d952ce81b00f93a00c03e4e8601524c56b42b13a8c1f252de300292f894000526327c14b78c00a4e80ad68625665a01a3b505340000004e4e800301391dca86ba00030159d68401a0c0259973492506e6a023a2963001f102a59d03601f1023a2c281a00007bc09d00601ef02a401526e8b1a0d11452c6003da054b3a06c03da04704e8b04868000023c2d0f24e09d16191a000008c80000949d000c04a44a793827458a4d01d0003014c7568401b23b9a793827458e4001d000180ace8022432ee69e4e09d16046536000056774052c06004e5ef2ee69e4e09d1605cc740005cd3c9c13a2c2a88b6536000056400001292963001f20001f228702e69e4e09d16154c740a5bc6803e4858274665864340801007c8fd2f04e8ccb148d1229d00601f20a90056d802682a06852c6003dc152ce81b00f7056802b640137341d0681e0401f22583734124340f0200f9545ee02b5401597837341646ea052e03401f3ca8da897837341a4d0000134632c00013440a5c06803e400004e84b77512f06e683c806b80c00159d3a0300d952ce81b00f93a00c03e4e860153ba81cebba89783734111d00b53512f06e683c9a06b81800293a740601b2a59d03601f27401807c9d0c02a55d41bba9a8978373411101ae3a0186029274000c0524000d952c6003e40003e400549d000301493a0006029272c5bba9a89783734131d038c70e0365a638701b2783d0606027278296f418d809ce9bba9a89783734119312e7070158a00ae5070158a00ae3070158a00adf070158a008b441c0562802a5c06803e5306f84449a0001b2002b0c016855190e02b0c012355035ae60008683a29d018069e0274300ac10040003e5214b2e26ba0d6b98002160800042c13a0300d3404453a1805480007c80004245fdc4d490d847000091092ee99400011e15a00a952c6003e605aa3dfdc4d591b08e000129000025200004a4000094b5c30004a40000488400011a15a00a952c6003e204a923dfdc4d6934121000253b220002530960001290000139d4deda923dfdc4d7902620004a653c0000a4cc800094c2780004a67000027329e000052528d0b6a48f7f713511dd00000464a3e0f4680000114463d074680d135247a0926be0a59d18d808ceb5c60008cea963001f20001f2002241f286836260008c8a88c007cc50001197c54b3a31b011913451f68d06c4c001191511800f98a000232f8a967463602329470113aaa28f893653c0000a4e9f052ce818d80a4ebe0a59d031b0149d0d080365caaa28f894a6d763000525ae06000a49f06b94b3a07b60292d703000525f06b94b3a07b60292d70300052438200d969e5d5451f33a740601b23a1805480007ce8aaa837775a5a00aa30054b1800f9725550d0000464000119d000046400008c96802a54b1800f9526aba342519000253b14000466300008ceea5a924d549342420004a632c000139920002332800046632c0001398cb00004e517a4935525a128c80012900001398a0002331800046400004e400004e4da14926aaceb8c70e0365a638701b2b31dc05488ca834088d40d0095cdc48c90681507b80a95877f737123a4346b86000923ad197877f737123e46e86c8600094a404004a50d412f0efee6e246226b6038200d91397877f73715523111a1ca3b352fd03400003e84e80300fa137471352f641a074006022424aa40150e00a837f7471352fe43400f100c04649a4a0dfdd1c4d4bc446801e201808caa5170150600eaa92837f7471352f3134034e800180a4b4200d972aa92837f7471352f31680518ee029fc01106fee8e26a685e221a067e6a5e481a1a4e8e27e6a5f48340400202124b04fee8e27e6a5e221a0200101095460e02a6cc413fba389f9a97988d0d068401b27553312f0d04ece8d0ce947e5f6268a660032701b806804147b80d00003be05e157035c5d143dd0201ed0270a3dc1a00010505cfc00085821e0201eb02e7e00040a047d86800040c100008482195ee8100f481000080c0971a00010973f00020e08845cff0002442f0100f38173f0002125a753421173fc0009480001290000f9d6abaa1a750422e7f80012900002520001f2000014952c030029200000a480000524000029341a75d0845cff00025200004a40003e5663b80a9518ee02a434e33ad03c0403e5cfc00084ab128dd008da862d3400004e632c000139005bbbaa8626400003e54b006005674dd1cebbbaa862a741ee8100f9d57750683c0403e5cfc00084abba86e80aaeea3435d8001e20ab3a8341e0201f2e7e000424559d4341ae860807cb60ee00084a399d46e83c0403e5cfc0008496a59f4d9c00009cc6780002720d7430403e5b077000424b52cfadd1ee8100f955f50680007483990d83b8702124bea1a460007488990d83b8702128697905f246b280f55540d0000f211a5777655241a0001091a2eeecaa4868a58180129d0cbc7bbbb2ad235a94000e91520300253a7ea1978f777655e4d0e698f0e03a459d5740d08eee0ceacab4834d0a8eee0ceacab48684c06809303429530682960c008e3a81868054418011904b14a3402a20c008c85aa8ad34004bd4340dd58922fd1a14b0c008109280bea0d01500c0084824867a5f24340540300212126219e97d91a1add50a998867a5fa4d0057cbf41a004e1a097cbd90d005460e02a5cc43412f97d234d00e6a6621a097cbf934000013901cc86bdc387027236d53310d04be5e22d03990d7b870e04e4dd98c9b6a99886825f2f31d6c2ad005068023c32500680019902740c0332056802a5135291cc9900d1d00c038e04e15ad2cab26a523990880d1a29dc0c038a047ad0cab4b2ac9a948e64a20680000fb04e80300fb04ee0601d2ad0cab4b2ac9a948e64a20d0e80300f90e8180648000e93a18054b2d2a0b432ad2cab26a52399288680001f2000324e80601d2002a4e800c0464e800c04584ea3da19569655935291cc9c4687401807c8740c0324000749d0c02a7400011900004646863da19569655935291cca44d00003e4000649d00c03a40054800009c9d001808c9d001808c8d950c7b432ad2cab26a5239958a728d0e8f00c05663350000566748c8e8f00c0567403a0030119000046418d65431ed0cab4b2ac9a948e65a3a1d00601f21d0300c9168655a59564d4a473219710d00d3968655a59564d4a473217710d0036908617246806e90861724d94f0000293a01a00008c990861725af80c0005275ac6818005246a7242188c5d94a6f86c00052653c0000a4a53c0000a4ca6c6e18005244a780001494ac843118bb3a0e80601d233900e03a498d40d0e8180648000e93a18054822eee2c648343a0601920003a4e8601520bfbbb8b1b21a01dc0c03a4e3dfdddc58e91a0034501a0048caba68481a004acaba6848340d443b2ae9a321a0000c90000233b011f0ecaba6948dd000064800011900002522aa863e1d9574d044dd0087655d3423a436300008c8216421d9574d08f91a002a4b321c05491fa80345a00a934d4a3f2403474300a90a29a947e480d07365624d4a3fa40dd06eeeacac49a947e220d820004260fc00084b4e8601520c23bbab2b126a51f9886920b0828f1906680340018380a97800c7c054b3a36018f8088d3530c831900d00060a02000c7404e818063a0249a986418c80d00060602a5e0031b0152ce8d806360249a986418c81ad7d00043c1a5f159000c04066158200c640474eee89a986419c835afa0008682000106100008682c80067c0800042204e801808440b04018b809423bba26a619060886b58f7780042c1639400216080004085d000ce8163940020f02c71d0a301078170803150123948477744d4c320c311ad63dde00109058e5000848200010c5d000cd8163940020d02c71d0a30106817080313013aaa7948477744d4c320c71341cd63d4b3a3f60212c71d0a3010973d8d52ce8fd80849d003010952ce8d8062202740c032528000252817973554f2908eee89a98641962e6b1ea5fe004258e500084b9ec6a97f80109000084a97800c3c040019291d100c04a4e38b73674f4129ceb5f40010304c518200c340499d41ad63dde00101058e500080823840185809b3a868e6b1ea59d1fb01018139ec6a96747ec040604a59d1b00c2404e81806120225409667d1a39ac7a97f8010939ec6a97f80109297800c9000648e80060252732ccfa68e6b1ea59d1fb010939ec6a96747ec0424a59d1b00c93a060192d00002522599f439ac7a97f8010939ec6a97f80109297800c0c0400181808000029274003012918b2cce4e8e6b1ea59d1fb0109638e8518084b9ec6a96747ec0424e80180848258674681cd6214b348ffb8109620d23a8e0425012c33a680e6b24a59d1fb0109648e8518084a6f2c33ad7358f52ce8fd8084b1c7428c042452ce8d8066c09d0300cd8152a02d2835cd63d4bfc0084b1ca0010914bc006640800332047400c04184e611fd6890d7358f52ce8fd8084b1c7428c042452ce8d8065c09d0300cb8168000408448423fad3235cd63d4bfc0084b1ca0010914bc006480032400004a4e8018086224211fd6993434608032424211fd699000000525d000c9639400212c71d0a301097080324f3952108feb54e8297800c900064885686741ae6b1ea59d1fb0109638e85180848084805a1964341cd6454b3a3f60212c89d0a301094347c2402d0cd2253c0000a4e839ac4296689ff70212c41a2751c0848555047c2402d0c889a19000ce1608030e05252834296746c0324e818061408704a50d094a59d1b00c93a060192047a568d340000252e100649aa3d2b4d000004e5af14001390000094b840192573671e94c835e0a000acea97800c90006498640e0324665cd9c7a553a14bc006480032411ec49448d914e81806482905401aa5e0031c152ce8d8063829054034608031412482a034608030c12676541240d052ce8d80649d0300c96a03aba33b2a0d20d052f00192000c91d003010939837f7574676259554c4a4135b10d052ce8d80649d0300c92a0001091292106feeae8cec4b2aa9894826be23414bc006480032400004a4e80180848a09490837f7574676259554c4a4135084dd0540e8d8064b9ca4841bfbaba33b12caaa625209a9184236113a3018094c22e79d1e0c04a4151c0064ca54ca4841bfbaba33b12caaa625209a918c26e800012973cc0009482a0746c0325de54ca4841bfbaba33b12caaa625209a91942a4000052654c0000a4c22746030129845cf3a3c1809482a3800c99bcea99490837f7574676259554c4a41352328748829c01a00061e03ab300d985000324000d9180d6bb0003ca04a156140007440987035aec000f1810000f1810850000f4810001cf02383411400021e0a8ac08060e02d386800008f0b5c60008f08000424000113058100c1404e35ae0c00136165000044410000f1810a55351930000511546b8c001190000f9000013973680074eb85ad2ea326b99800292d7030005240000465aec000f96b830004e5c4003a5ae06000a4b4e5dad293a340001196bb0003e5ae0c0013935c0c0014991b5a5952400000292d718002320001f2000027200000a48ccb5a595675b000004a4d7e0007c80001294152ac69a059d43740001f20cea34026286e8d83e400212d412628d7c180009487c1800094c04002127c18000949eea1334d0000253a0000094c1f20010900001292bba84c24f8300012900000a487c1800094c04002127c1800094966ddd42633a14b6236019253541a314e69d1d601f276c100e96b2a068e2001d253767459241a680007498683767459a4340001d8882a0680dbb3a33b1209f720d083e080749c3bb3a33b1209f0886a8bac08064b6c0698d52ce8f601d2c6a96747b00e952cedd8064b1e0698d52ce8f601d20003a69430698d52ce8f601d20003a4000212104a1a68000e90001d2c0806488251a0000094b1aa59d1ec03a58d52ce8f601d2a59dbb00c9104a6be71000149ddd6c100074b20a59d1ec03a4e504a7ce2000292000014900000a480000525d244000a48000029304001d2c8296747b00e92825d6820a83400008484220e86a9aa03413540d18d52ce8f601d252cedd8064a076734d241a4f88f401a1d4c4a3e23640343659554c4a3e23e4068ca165553128f88f9035a0000f90767059554c4a3e233106c10002126c1800212041bb382caaa6251f11a886e86b94a49c1bb382caaa6251f11c88d000025274640009480000252aa296524e0dd9c165553128f88f44d062b2aa989447481ad02caaa62511d20d000021208459554c4a23e43616066800dac1426a58184801a5c005d2022e01e940134403e3c352c0ce401a5c005ce022e01e8c0189a94807c786a58186201a01051dacaaa6a5201f1e1a96063880d00003be05e14d9d956555352900f8f0d4b032c40d71468af740807b409c28f706800041410e7e00042c1780807ac0b9f800102811f61a0001030400004241657ba0403d204000203025c6800042439f800107061173fc000910bc0403ce05cfc00084969d4d0845cff00025200004a740001f3aaeb069d4108b9fe0004a4000094800005258d03000a480003e40000292000014900000a4d069d7421173fc0009480001296340c00293a0001f21a719d681e0201f2e7e00042558946e8046d43169a000027319600009c802dddd5431320c680c002b3a0000f96e8e75ddd543153a0f740807ceabba8341e0201f2e7e0004255dd43740657751a14e8800f10559141a0f0100f973f0002122ac8a1a0a7422403e550762004251cc8a3741e0201f2e7e000424b52c9a6ce00004e633c000139053a11201f2a83b1002125a964d6e8f740807caafa8340002121ea8385c07487abea1a00001d2732150762e042497d468650f4d140d00001e43a5777334241a0001091a2eee6684868c68600129d0cbc7bbb99a5235a1920c0025321001d3a7ea1978f777334e4d0e518e2e03a4590d340d08e6e0c868c835a0c8e6e0c868c868235501a024355034295306863460011c75010ca1a0644600119012cc454312340c88c0023205aa988a8664d0018644d0d0375a26252191191a31a60010212500bea0d0640c002120247a5fd0d0640c00212047a5fd1a1add60a97a5f24d0057d1341a004e117d1090d6807308be8848d000012901cc853dc62e04a469a117d1193400d54d08be88c9a0e6429ee31702526ec853422fa233a66a65a00683e82786a64c80340104f0d4c9900d0048b2a082786a65c80d004ad0cab2a082786a6462068394b432aca8209e1a99188343580040425fa01a195654104f0d4c9443740000114600101061d00d0cab2a082786a64a236440004a651a00025201b2a601a195654104f0d4c9c4d0d0300d0cab2a082786a64e21a1a1e20601a195654104f0d4c9c468000004a46820601a195654104f0d4ca44d00b432aca8209e1a9911a8835a020da195654104f0d4c88dc435140004641f6623e0da195654104f0d4c88ec468038f80202a8006898071d004d600344c038d8036006fc2ba0a3d80340019d02a5e0031b0152ce8d806360223c0340019b02000c6404e818063202580d0006640a97800c5c054b3a36018b809606b5f4001070495c5640032e052158200c540475835ac7bbc0020a0b1ca0010504000218ba0019502c7280040e058e3a146020702e100626024908a1ad7d00040c10000822000103059000c981000081409d00301028160803110129684d0e7b1aa587e005185ac7bbc002020b1ca0010104000212e8006440b1ca0010181638e8518080c0b840187809d2cb42126b1ca0010e1e56af0018f02e7b1aa5fe0040205cf6354b3a3f6020102a5b740186809ed9d41ad63dde0010a16be8002142f5e00325cd63d4bfc008782e6b1ea59d1fb010f054b7e8030b0136c2b3e8692b1ca00109000084b57800c973d8d52ff0021a0b9ec6a96747ec0434152dba00c2404e5e159c91ad63dde001090000252d7d000425ebc0064b9ac7a97f801097358f52ce8fd8084a96fd0064a534bc2b3b26839ac7a96747ec04258e3a1460212e7b1aa59d1fb01093a0060212a59d1b00c93a06018280b502ea9a5e159039ac7a97f80109639400212e7b1aa5fe00424000212a5e0032400181808e800180a49c716ea9a5e169d1afa0008480004246080324a5e15d99d91ae6b1ea59d1fb0109638e85180848a59d1b00cf813a06019f0265405a506b9ac7a97f80109639400212297800ce8100067408e801808109cbfad686b9ac7a96747ec04258e3a1460212296746c033604e818066c0b40002188907f5a246b9ac7a97f80109639400212297800c90006480000949d0030104450483fad32686ba00192c728004258e3a1460212e100649eace8241fd6a968297800c900064a4ad0ce835cd63d4b3a3f60212c71d0a301090100b432486839ac8a96747ec0425913a1460212868f805a19644a78000149d07358852cd13fee042588344ea381090aa8f805a19a4d0c800670b04018d0292941a14b3a360192740c03160438422568684a52ce8d80649d0300c9023e112891a6800004a5c200c9355047c22532680000272d78a0009c800004a5c200c92b9a08f844aa41af0500056754bc0064800324c32070192332e6823e112b9d0a5e00324001920757465624aa46f8a740c033c1482a00d52f0019a0a96746c03341482a01a304019609241501a296dd006482736741d0344518200c7049d9d59d05906c200021c2e86000438452dba00c5049d9d59d0590d014b3a360192740c0325a812b1eeceace83c8d014bc006480032474003012939958f76756741e4d014b3a360192740c0324a800012912b1eeceace83c8052f00192000c900000524e80060252316563dd9d59d04475f128000a4ba307b1aa59fe0052741523a360192e92b1eeceace82462294df13a3a06029329ba307b1aa59d1ffb014994ce8c0180a4ca708b9ec6a96747fec0524153c0064d2cac7bb3ab3a09188e82766741241a052ce8d80649d0300c96a042c23b33a0d21a052f00192000c91d001808c9cc2c23b33a0d23590546aa00d00062e023c6aa01a000c90c148d5406b5d8001eb02b0ac8006260330a3a6635d035aec000f4810000f4816400311010000f88108526635d068a2800043c10001dd029175a198d7434000044c16b8c00113040002120003a400008b8200008c86635d1ad7060009f0f280007ac0800011504198d74d8c98000288aa4a366180027332000f9980202260bf331aea3260000a4800005240000298be0300014c46cc30004e664001f3300404441a66635dd035e331a92d0dbd000013939b0403a4e1a378cc6ace83661800272d76cc6a498dd69ae3000465cd8201d270d1bb6635674d35d8001f20000465886a96efa00f93cb32b1a92680001090001d20666235243740423168d00001c5022108f437435f2108f4680001297c180009480000129955084649a052541a204001f3af90093a1ba204001f200008cc988f8049646b6d6b5cd8201d271a9988f8049a4d096940d00001d2d405a50680000e9680004243fad686e800008c83fad68d14a50340000e9082528340000e901fd2b434d6e9cd8201d2707f4ad1a35c30004a4d70c001296b86000949c0403a4d34cfe9449a0000129d000012900002527360807485cd33fa5321ae1800252000014935c30004a5ae180025270100e90cbb9a67f4aa759000c9d114d8f94069ab3a360192c6a96747b00e96354b3a3d807498d9d98f89035ac800648000e90001d24eceacecc7d4834000084b56746c03258d52ce8f601d2c6a96747b00e9284767567663ee4346354b3a3d80748000e9684ac7c23b3ab3b31f188d18d52ce8f601d20003a400004a4282563e11d9d59d98f944dd7c4a000293ba6494b3a3d8074c900074eba59d04ac7c23b3ab3b31f388000014994e1173d8d52ce8ffd80a4ca6e8c1ec6a96747fec05265383dd16354b3a3ff6029329c22e7b1aa59d1ffb0149326a59d1ec03a668003a653845cf6354b3a3ff602927ba167412b1f08eceacecc7d23ad59d1b00c90f249f680d0b105401a298928248068cd6559312506901bca3686659564c494111035e4001f42f750007d09280ecd0c8b4ac98826c6a645852443e220a30834000021887f7668645a564c413635322c29221f110528435a34e926feecd0c8b4ac98826c6a645852443e220a708d000012973cc000948000025295526feecd0c8b4ac98826c6a645852443e220a909a00007c8c3b34322d2b26209f1b1a991614910f88829420d00003e4211d9a19169593104f8d8d4c8b0a4887c4414e10d34cda191593104d8d4c8b0a4887c4417c40dd00003e4ddda191593104d8d4c8b0a4887c441421068000425aa19dda191593104d8d4c8b0a4887c4414610d6f40f25219dda191593104d8d4c8b0a4887c4414a11a42e06c6801300069100fda009ac0034600343d801a1500e080ade00d4c287a92a01a0003620410a492a035d0006bc0a8ab76001af021500fb0292540d3d0003cc13e000d6810f9cd2741af4000f10400035605a9c3b9a4921a7a0007c9f0006c9ac83f60011456521dcd2591a1ac83f6001190000119000074882a2521dcd269343e000d92c3b9e868004bc3b9923400da825e1dcd93401a825e1dcd908446000159d2dc04800ac9a2201e4504bc3b9b3a00001d2205849d03403705849241a01c2382c24b21ad02ecac2382c24d23400004a56e12002520b532b08e0b093c9a08b4b264563e28222203400675a59322b1f14113103406ae0ceb4b264563e2822a20d02c3b833ad2c99158f8a08b8868d70c00129d008770675a59322b1f1411711a083dcd97c0012904d430ee0ceb4b264563e2823226820f7365f0004a46bda18770675a59322b1f1411b13dcd64a9f8004a5ee6b253fc002520d7018002b3a0a80791a17b430ee0ceb4b264563e2823a3a04696643e2823480684403c94b321f1411a4068131a5990f8a08f2068274634b321f1411110680a8079308e8c696643e2822621ba0364bc9423a31a5990f8a08b88db0003456000d0d91a8006b580a3235001a0b053a0506a47a00686c292201c9a91b200d00006640ac2c4d4c40393523e40344a86007282a2826a6201c9a91f20340970c00e304355e4d4c40393523110340970c00e104aeebc9a9880726a46620dd650a532c33baf26a6201c9a91a8868000232f86000232f831bb00089083e180008b089a19dd79353100e4d48d446800023200008cb1a30008e20000089096a619dd79353100e4d48dc4d0000465f0c000465f063760011907c300011c4b75530ceebc9a9880726a472207c30001144000114412a00300567433aeaa619dd79353100e4d48ec740f86000232668677765e4d4c403935237108b9e3803a60e78e00e90e78600e94b9e3803a50e78e00e93bbb82f26a6201c9618868089353100e4d49c8c44068032ac93920681d5c195649d906800e0cab24ec86950470655927646c8400094ca0a0004a41a2a28dc195649f93401ddc195649e91a1a191ddc195649e934000004e58d060013911ddc195649e96b69304001396b52aeee0cab24f4e8121da80680bab477a03740ad0b476481a09503004274bb342d1db20d00bb342d1d95d20dd1a71878176685a3b2b110d5410983804654e7c109e3804642a084c1c02328d9291878176685a3b2b511a21ea803401ea8068034513dd01a0095a144f49034057768513d640f72a3c4008c868990f0ceed0a27a6a5862115317e017305317e0172f5317e0172e5317e017262cc02e50c5b805c9d8b700b9243a8a61e9a96118d9886805d400d01a3a39172401a02674722e480681ad1d1c8bb2035aec000fc81c8502675a3a3917a40d6bf0003ee04048e8ceb474722fc835afc000fa810474675a3a3917e43611c00024424a2280007cc084285854a979174675a3a3917311b08b5db0004b16b8600096200004b85aec000f8816b860009782d725433004bc11ae180024902674d472f22e8ceb474722ee26c2380004910000248800012a10000f781000025a0a5403004b410000048e055cd3d312845aed800252d70c00129000024c2d760007b40b5c30004ac16b92a1980256086b860009140cd65d3d313a4ad760007cb61170aa3400009480001294a806009480000252a154dd0000252d760007cb60ae2174f5b7359183d2afd8025269500c01290000094943321775cd6422f4abf60094b9ac8c1e957ec012935c950cc0121052a0180242084a506851ae6b2117fe001297359183ff000949ae180025200004a44a8060096249a7a26824d735908bd2afd80252e6b2307a55fb004a4d725433004a52a01802526800012442d69e89a1939ac845ff8004a5cd6460ffc002526b86000948000129000002929500c01290c7b5a7a268a74002b51ae6b2117fe001297359183ff000949ae180025200004a420a7a22b24d735908be484fee01297359183e484fee012935d2424670094c90901c0252276d69e88ad96b9ac845ff8004a5cd6460ffc002526b860009480001290342d69e88ae9d6c95aec000f904b5851ad80001296bb0003e741ac29b0898000527400009482b958d6b6c0000293183f8003e741cd6460ffc00253159772b04eb7a1342c68d1aec000f9035a928d35aec000f903525361130000a4e800009c8572a5a361430000a4e86c365dca913a096540da51a99d9d164906b9ec6f800425cf6352af60084873d8df00084c1c3c33b3a2cd21ba0001094a81802120000212a1e19d9d16691b2800025309600012973d8df00084b9ec6a55ec01090e7b1be0010950f0cece8b349b28c26e7b1bfe00149849400029329c22e7b1bfe00149d73d8d4abd802129503004246942ea1e19d9d16794a309b9ec6a55fec01498492a50600a4ca708b9ec6a55fec01494a80180292e7b1be0010900008484a8018029249c7ba878676745911d13b3a32acb20d60e7b1be00109550f0cece8cab3c86c20a740aa700352ac00b7c052ac00b36014d80352ac00b7404002dd011806d42a5b8016d80a0ede0151c02b980d0001d302b6254f003a6052dc00b6405cdc01514033035ec4a9e007440b98953c00e881f14002d701000b26011835e80039e05c80039e0400021a0a558016a80a558016440230d6461000950ae3062558f004a849695c80039a05cc4a9e007340bdcde00b4c05ee6f0058f00ad6358e7c6d000930ae2e7c18957bc012610000258b9e600049861173d6c4abde00930bd00072c0bd8953c00e58173dbc016880b9ede00b933a8a7d359184002442b8c189563c01221000025200004886115b12ac7802442e4001d2e6254f003a5ee6f005cbdcde00b9575514e498e7c6d000962b8b9f06255ef004b10000252e7980012c61173d6c4abde00962f4001c702f6254f0038e05cf6f005cb9ede00b99aa8a7dd646100094ae3062558f004a76115b12ac780252e4001d2e6254f003a5ee6f005ca7750a4a2727b9bfe0109639f1b400252b8b9f06255ef004a5cf300025308b9eb6255ef004a5e8003a5ec4a9e0074b9ede00b95514eee49ad3d00074bd8953c00e08173dbc0172e7b7802c18062d9d46ea00002527a000e97b12a7801d2e7b7802e5cf6f005cb67535709a548939edfde01344000094c5935250b939edffe01345c8003a5cc4a9e0074ba0007495d33eb653600005677400004e628003a75698a91273dbf7804a74b774cfba000025272000e97312a7801d2e8001d252ecfa6eeeb9927c7d00094e9f25001d3a5cb9976724000014900000a480000525cc93e3e8004a40000292b808400524f92800e900000a4a9332e65d9d9d25a572000e305cc4a9e007182f737802f205ee6f005ea02b8d941a00010c5cfc000830b9eb6255bc010617a000e105ec4a9e007082e7b7802e5cf6f005c99c3409b121a0001090000810ad8950f004085c8003b85cc4a9e00770bdcde00b97b9bc0172a5e4a1a04da91a00010973f000212e7ad8956f00425e8003a5ec4a9e0074b9ede00b973dbc0172aa29e5e4a1a04d844d1c8003a5cc4a9e0074bdcde00b99dcdb41a3d00074bd8953c00e973dbc01734340bb9b321a7a000e97b12a7801d273dbc0172bd9cdb41a3d00074bd8953c00e939ede00b970f02ce6cc8685b12a7801d2384bc943c0b39b7237c5000b38105a501a0003b414ab002e1010d0c8b4481ab7240041415158dc0143c029d9cda1916a906b2d288ab82400425906f005840971d1cd916590d00004640001161000047856e2400458570480084b20de00b949874736459a468000233a97490a8b20dff804652b92151641bff008cc18de00b935330e8e6c8b3c9ba00008c800004e4f9a50a8b20dff804675156f5330e8e6c8b2220f72d3392151641bffe01499c000232f5b93392151641bffe01499880009ca67242a2c837fe01197b9699c90a8b20dfff00a492e6dbd4cc3a39b22c98eeadc48008c9906f005ca43ba39b22cd21a000042430433a39b22cd21ad000046570480084924e19d1cd9167908545906fe00e21429cc837f00710a14c837700710ae09001094847473596435a85258b6fe00e90e8e6c84835cf5b12ade008490a4b16dfc01d22160dd1cd9290d0000213a44948583747364e4695936d01a1a33ac9b1206b419d64d89068dd358583675936a43456a006a558017b02615a80350b4f005e40b12b500d4854ab002ee045a552b2406ba00071c0b1d80038e050b4f005d408cab4aa56c81b4aa2b1d80038a06c5f14d1956954ad906b1ca0010616b1eef000830800040c174000e96394002120b1ca0010d048a1611956954af90d0000810800040416be8002042c76000e9000084800042425a1611956954ac446b1ca0010c5ac7bbc002188000425d0003a58e500084b1ca001091a5968584655a552b31341cf6354b427fc0212d63dde001096be8002120003a5cf6354b427fc0212e7b1aa5a13fe010920b9a5968584655a552b51031ca0010973d8d52d09ff00848000425f0003a5cd63d4b427fc0212e6b1ea5a13fe010921cbb9a5968584655a552b71d0000e90e5d5956954ae9069f0003a5cd63d4b427fc0212e6b1ea5a13fe0109375655a552ba4343a0007486a9775655a552be46863b00074800042400021214f2eeacab4aa5622680003a5cf6354b427fc0212e7b1aa5a13fe01093d67655a552ba41a3e00074b9ac7a9684ff80425cd63d4b427fc02126b857467594c4b41402b28710d063b000748000424215d19d65312d0500aca1c46bd4cd001d2a62800e90e8b298969482805650a20d1d0003a58e500084918474594c4b4a41402b28710d1a64e8b298969082805650a20d3400010928674594c4b4841402b28710d6bca000948000233ac76000e912f2d0ce8b29896908280565162342cac2625a0a015941880ddd1c3332acac2625a0a015943881a6394b426f803e58e52d09be00f9193ab332acac2625a0a01594488358e52d09be00f90000f9d4619d599956561312d0500aca2c4346454b426f803e624001f3a3497958675666559584c4b41402b28f11a322a5a137c01f312000f90000253a9552f2b0ceacccab2b0989682805650109a00007c80007c8867566655958544c4b41402b28d10d1853d801a0016102e00d32002e49e01a000b9514ad280d650001d216940d1e8001e4241dfc02a511c16b41a3d0003f141e6003a60fc015321dc16890d1e8001f232002e74c3b82d123746b40003e7566961dc1699346370054cb4aba068d5d96954906e82e84765a5564340001192dc48008c8508ecb4aac8d0ad1a680d0419d9568d19034056e8cecab46948346870ee8cecab469c86cd9400d3504f8d4a08a90068413e352822a4034225755413e3528221101a134332baaa09f1a94112881a0297668665755413e35282271068d05d9a1995d5504f8d4a089c4342c154006902a801a2a02a803461440aa01ad800342054da003420460aa0340d20aa06d2a8aa6d001ba0eeb0c0d6b94962ce8ff00f3058a737a003d858ea000f6100036c16b94962ce8ff00f96b94962ce8ff00f97973506a9a9001e42c539bd001e42d8003640003c415352003e54d4800f9827350d29a9001f8b5ca4b16747f807f080007e2e800365ac525cb3a3fc03e5ac525cb3a3fc03e5edcd4680001f20001f2c750007ca9b4006c80007c80007c8735345352003e58a737a003e5b0006c80007ca9a9001f2a6a4007c973568000d91ab2a81a6c001b2189d59741a29b4006c80007c842c23ab2b21a1d0006cb58a4b96747f807c94ac942c23ab2f234000365ae5258b3a3fc03e5ae5258b3a3fc03e5cac281a3a000d96b14972ce8ff00f96b14972ce8ff00f9637558d06829b4006c843423aac321a0d8003646564a1a11d56391a34b05d00d06959574b056406ee9a2caba592034a4b56745f00e9525ab3a2f8074953332acaba5d206a92d59d17c03a400074e976666559574be41a293059d17c03a602003a468eccccab2ae97c869a0003a40007484c48c23bbb32a59f1c9b1a910a090284236c000d1580034378006b580a3c00682c14e814600686c292600d00006640ac2cc0344a86007282a2860340970c00e3044ac0a06812e1801c20958141baca14a658660d0d0000465f0c000465f0637600112107c30001161134bc8c330323400011900004658d1800471000004484b532f230cc149a00008cbe180008cbe0c6ec002320f8600023896eaa65e461983903e180008a200008a2095001802b3a19d75532f230cc023a07c300011933433b30121173c70074c1cf1c01d21cf0c01d2973c70074a1cf1c01d277060352c23a43404452a0340194a740d03abbb83294b20d0021dddc194a690d2a090eeee0ca5348d908001299414000948345443bbb83294f268043b83294b234343251c3b83294d268000009cb1a0c0027225e51c3b83294f2d6d260800272d6a573ef28e1dc194a4474090ed403405d5a593b2406e815a16964ed903412a060084e97776685a593be41a01767468673c3b392b175106e86b8c3c0bb3a34339e1d9c958bc886aa084c1c0232a73e084f1c02320a821307008cc6cbc943c0bb3a34339e1d9c958be88d10f4f0e45d9006803d3c3917640340245a533d3c3917e406802568675a533d3c39173103405777468675a533d3c39177103dca8f1002321a2643c33bba3433ad299e9e1c9a960bf88454c5f805cc14c5f805cbd4c5f805cb94c5f805c98b300b94316e0172762dc02e490ee8ceb4a6987a78726a5846362fe21a0c00d025803404f00d03c06b5d8001f90390a0581ad7e0007dc0809306b5f8001f5020986c238000488494450000f9810850b0a958d845aed800258b5c30004b1000025c2d760007c40b5c30004bc16b92a198025e08d70c001248133a653611c00024880001244000095080007bc0800012d052a018025a08000024702ae69b508b5db0004a5ae180025200004985aec000f6816b860009582d725433004ac10d70c00122819acba6dd256bb0003e5b08b8551a00004a4000094a5403004a4000012954f0ba6e80001296bb0003e5b05714f0a49eb6e6b2307a55fb004a4d2a01802520000129286653c293ae6b2117a55fb004a5cd6460f4abf600949ae4a8660090829500c01210425283428d735908bff00094b9ac8c1ff8004a4d70c00129000025225403004b124d13469ae6b2117a55fb004a5cd6460f4abf600949ae4a8660094a5403004a4d000024885ad13412735908bff00094b9ac8c1ff8004a4d70c001290000252000005252a018025218f6b44d0ce80056a35cd6422ffc00252e6b2307fe0012935c30004a40000948414457a6b9ac845f2427f70094b9ac8c1f2427f700949ae921233804a648480e012913b6b44564b5cd6422ffc00252e6b2307fe0012935c30004a400009481a16b4f450ee85623ad92b5d8001f20970ee8b048d6c000094b5d8001f3a0e1dd1609361130000a4e800012905730ee8b0cb5b600001498c1fc001f3a0e6b2307fe001298acbb9877458a75bd0a1dd1a16191a35d8001f206b8774522469ad760007c81c3ba29126c226000149d00001390ae61dd14991b0a180005274361b2ee61dd14a9d04b2a06d28d4cecb3a0d73d8df00084b9ec6a55ec01090e7b1be0010983867659243740002129503004240000425433b2c9236500004a612c000252e7b1be0010973d8d4abd802121cf637c00212a19d9649365184dcf637fc00293092800052653845cf637fc00293ae7b1a957b004252a0600848d285d433b2cb29461373d8d4abfd8029309254a0c014994e1173d8d4abfd802929500300525cf637c0021200010909500300524938f750cecb34e89d99564906b073d8df00084aa8676655964361053a05522e19a006a558016f80a5580166c029900f05c319006a558016e808005ba021353100f05c33900de85000b6c04002cb8042d2aa6a6201e0b861880d0001db02956005b2029560059500867645a554d4c403c170c710358f90008782b7b98956f0043c1f152dc00b5c05076f00a86015a7367645a554d4c403c170c9106b1f20010d056f7312ade00868200010d05cf5b12ade00868296e005aa0306e00a820150ae6cec8b4aa9a9880782e19621a4ac7920012a15bdcc4a8de00950d2b2120010b056f8312ade0085831837802d3018c1bc0163c02b92f2b0ae6cec8b4aa9a9880782e19e234000096308b1fc8004986115bdcc4abde00930c23800049861173d6c4abde00930b23200109056f8b12ade00848308b7802d101845bc01726b534f2f2b0ae6cec8b4aa9a9880782e18309a00004a58f24002442b7b98951bc0122100002442e7ad8951bc01221642400212b7c18956f00426306f005cc60de00b9979534f2f2b0ae6cec8b4aa9a9880782e18508000094c22c7f20012c6115bdcc4abde0096308e00012c61173d6c4abde00962c8c80041415be2c4ab78020a0c22de00b9845bc0173399d534f2f2b0ae6cec8b4aa9a9880782e1850eb1e48004a56f7312a3780253ae7ad8951bc0129642400212b7c18956f00426306f005cc989795857367645a554d4c403c170c08422728c1bf803a61163f900094c22b7b98957bc0129847000094c22e7ad8957bc0129646400212b7c58956f00426116f005cca9a7989795857367645a554d4c403c170c284dd191900084adf16255bc010e1845bc017308b7802c1805f65613468000129d4646400212b7c58956f00426116f005cc22de00b9b2b09a680001295a54e9a2508b7f7804d17a92c9a172845bffc0268b212001095be0c4ab7802130200084a5e4ac212d94d8000159d0000139d63e400213af552689422dfbc0253a5bcebc95846740000948c848004256f8312ade0084c080021292f2b0849bbbb28b1fc8004a75344991835fc0213a5cbb97958464000014900000a4800005265163f900094800005256e04800a4a9194a0042400002929a1772f2b094eadc90010505456370052500a5a506b2d288ab82400425906f005dc0971694340001190000458400011e15b890011615c1200212c837802e52616b468000233a97490a8b20dff804652b92151641bff008cc18de00b93555330b4c9ba00008c800004e4f9a50a8b20dff804675156f555330b5483dcb4ce48545906fff80526700008cbd6e4ce48545906fff805266200027299c90a8b20dff80465ee5a67242a2c837ffc02924b9b6f555330b5ceeadc48008c9906f005ca43ad68680001090c10cb5a1ad000046570480084924e196891115418dfc01c42872a0c6fe00e2142d50637f00710ae0900109484645a2435a85258b6fe00e90b4b3a0d73d6c4ab7802124292c5b7f0074885835a596434000084e91252160d696691ae2a5b8017e0a0ede0142c02b8d94068000e5056c4a9e00728296e005e82e6e00a12019a190d890349695c80038c17312a7801c60bdcde00bb05ee6f005ae02b9d9cda190da906800043173f00020c2e7ad8956f004185e80038417b12a7801c20b9ede00b973dbc0172670d0aece6d0c86c221a0001090000810ad8950f004085c8003b85cc4a9e00770bdcde00b97b9bc0172a5e1a15d9cda190d8c468000425cfc00084b9eb6255bc01097a000e97b12a7801d2e7b7802e5cf6f005caaaa79786857673686436713472000e97312a7801d2f737802e6777673686436e41a3d00074bd8953c00e973dbc01734342bbbb39b4321b18869e8003a5ec4a9e00749cf6f005caf767368676436e41a3d00074bd8953c00e939ede00b970f0aece6d0cec86c621a16c4a9e00748e12f0f0aece6d0cec86ca234ad1b680d0d19d95696554d8ac440d6833b2ad2caa9b15888346e9ac1b3b2ad2caa9b159886b00352ac00bd8133006a169e00bc8163806a42a5580177026035d00038e058ec001c70285a7802ea04c0da55158ec001c50362f8a698358e5000830b58f7780041840002060ba00074b1ca00109058e500086824508a1a000102100008082d7d00040858ec001d200010900008484b4268d639400218b58f77800431000084ba00074b1ca0010963940021232d09a6839ec6a9684ff80425ac7bbc00212d7d00042400074b9ec6a9684ff80425cf6354b427fc0212412d09a0639400212e7b1aa5a13fe0109000084be00074b9ac7a9684ff80425cd63d4b427fc0212432d09ba0001d21cbaa834f8001d2e6b1ea5a13fe01097358f52d09ff00849c2bae86874000e90d52f0aea48d0c76000e9000084800042429e965e15d69340001d2e7b1aa5a13fe010973d8d52d09ff00849eb3a8347c000e97358f52d09ff0084b9ac7a9684ff80424d70acfa1a0c76000e900008484bc2b39235ea66800e95314007484a5068e8001d2c728004248c2256868d32485069a00008494324686b5e50004a4000119d63b000748968648246858501bba38666558240d31ca5a137c01f2c729684df007c8c9d5d1999562906b1ca5a137c01f20001f3a8c33aba3332ac721a322a5a137c01f312000f9d1a4ac33aba3332ac088d19152d09be00f9890007c8000129d4aaa59586757466655851340000f90000f910ceaccb4b2b0a8989682805651a21a30a7b0034002c205c01a64005c93c03400172a29c06b28000e90caa068f4000f2120efe015288e0cba0d1e8001f8a0f3001d307e00a990ee0ca4868f4000f91900173a61dc19491ba35a0001f3ab30ee0ca49a31b802a66555d0346aeccaaa4837417423b32aab21a00008c96e240046428476655564684d1406820ce69a0680add19cd09068d0e1dd19cd190d9b2801a69b280342a4d4b36240341352cd8901a026c49a966cc81a06eec49a966d48346830ceec49a966dc868594110612003466c6a5044194801a482806c6a5044182200db14544b494140363528220c5100d000364152d800d9048969282806c6a504418a20340d2ce969282806c6a504418e206b5d8001f434aa5b001aa0eeac674b4941403635282251035ae52f6003d854b1800f6100034c152c6003e54b1800f951730c0b241a2963001e420001e42d40034415a92e6b0e8ff00f95a92e6b0e8ff00f97283730c0b64346b94bd800fc5aec000fc5c8006cad496b98747f807cad496b98747f807cb5cac1b98605d2346bb0003e40003e54b60036740003e40003e453d0cac1b98605889a35ca5ec007ca963001f20006c800009ca963001f2a58c007c8a7a19583730c0b1168001b21cac06059206a96c006c80003e41d160302d906872001b22d413a2c0605d21a1a8006cad497358747f807c8cb413a2c0605f23489a17a01a0d29a17a03774d134302c901a525ac3a378074a92d61d1bc03a4a99d9534302e9035496b0e8de01d20003a74bb33b2a68605f20d149830e8de01d301001d234837667654d0c0b110d34000748000e9098837667654d0c0b311a381d400068b1413120764000d11c0158a098903b2000d294052462826240f48006fd028f0b09c8c504c481c44006800af6013a18057b00a1613918a09890388801a1d0300c620162052584e462826240e2200d56051d8300c5e015a055549472c2723141312075100d0003548054b600354804760c0316804000d5601a928e584e462826240ea2035aec000fe81e8552c6003f501d414c76b3180d4e0100062b008702a0a4a39613918a098903a881ad71d18601fb027401807ec0a96740d807e6027401807e602641dacce0352804e8180629009d00601e140274e0928e584e462826240ee20d6bb0003f2040003f2054b1800fc4040003f10131dacc6035180645000627008000783008c03824a39613918a098903c886b5c7461807dc09d00601f702a59d03601f7809d00601f78099076b3380d4201000045c13a060189402740180781008c7c03824a39613918a098903d88d041ccd7338e03ed0141cce6b38e03ed0152d800d3e013a00c03ed010000fb404ca59dacee034f8044ab18f807049472c272314131207b1341073296d733ee03eb0141cca5b9acfb80fac04000d3a0152ce81b00fac054b1800fac04c76b2380d3a012960300278a8a3e01c1251cb09c8c504c481ec408399ae671c07ca0e67359c701f2a5b001b3a7401807d2020001f480994b3b59dc06c800004d118f807049472c272314131207b18399ae671c07ca0e67359c701f20006ca96030027200002727401807c80007c98ed64701b21936d6b431e825e23a083994b6b99f701f280a0e652dcd67dc07ca0252ce81b00f94054b1800f940451a18fd34052d800d2a0154329676b3b80d2a01050c7e90928000525f28c0e878180a480000526327c0e878180a4883994b6cd9f701f2296798d807c92f91431e4ec24a0001445f28c0e878180a22a807ea18f41250928000525f28c0e878180a480000526327c0e878180a480a6a18f41275af583a00c03e40003e5cd60e0325c577431e4b441ccd7338e03d90141cce6b38e03d90152d800d16010ca59dacee0345805cab25e47a1a20e652dae67dc07ae0283994b7359f701eb808001a240218ed64701a240252c18011a152922f2324688399ae671c07aa028399cd671c07aa02a5b001a1c024a194b3b59dc068700800011611a4922f2364d1073296d733ee03e5073296e6b3ee03e4000d900001390c76b2380d92960c008908db5ad2491791f207c0e80c0c05675073296e6b3ee03d10141cce6b38e03d1016a001b27401807c80007cb9ac1c060700a0e67359c701f180b8f26dad69248bf9020e652dae67dc07ca0e66b99c701f2e400365ae3a30c03e5aec000f96b98380c941ccd7338e03e5a9936d6b4924ec5e23a08399ae671c07be028399cd671c07be020006ca960c008c800023218ed64701b22924904bc8e93441cca5b5ccfb80f941cca5b9acfb80f902891a868296c006f6024a194b3b59dc06f60212647a3441cca5b5ccfb80f941cca5b9acfb80f9000012c4051c99192687c0e818180a4ea0e652dcd67dc07c87401807c80007cb9ac1c064b851c991920f835c740f0c0525ae06000a4a0e652dae67dc07c8d71d18601f2d760007cb5cc1c064b4e5d1c991b3ba01f24d048c91a00004a5f03a181809480955268246c9b29e00005275f03a1818094eb5f8001f21aaf2daaa4d048f94a6f81d1b0301497c0e818180a480001297c0e818180a4be0d71d03c301496c0e8c300f9147796d55268247cea96740d807e409d00601f902641dacce036b01f14e818065e0274018079602e4aa5fa06863b598c06d2020001fa08b8b82a97b20d5154b3a06c03ea04e80300fa81320ed66701b38080007d82740c032b013a00c03c701300fee2e0aa5fc86841ccd7338e03e604a5b001b2809d00601f302329676b3b80d94044ab32100fee2e0aa5e223420e652dae67dc07c408000d952ce81b00f88118ed64701b18094b0300258a8a8e4201fdc5c154bcc4d08399ae671c07c94b6003674e80300f9194b3b59dc06c80000948d1c8403fb8b82a9798820e652dae67dc07c8000d900000a4a96740d807c8c76b2380d929606004a47228e4201fdc5c154bd47420e652dae67dc07c8a59d03601f21464201fdc5c15791a052d800d9d0ca59dacee03642924201fdc5c15444d6c042c83fb8a097d26bd602c83fb8a097d26dba8399cd671c07c80000465ae60e0325e641fdc504be9d035cf461807c9d5fdc58c90d0200401f26e977f7163646b60a5b001b2194b3b59dc06cb56353492efee2c7c9a8399ae671c07c94b60034d010ca59dacee034d0152ad11a81a83994b6b99f701f200034b010c76b2380d2c04a58c007b0a9b991e83507335cce380f9296c0069203a8652ced67701b20000f21506e646486a0e652dae67dc07c8000d9000046431dac8e0364a58c007ca9283732364686a0e652dae67dc07ca0e66b99c701f2e400345016b98380c941ccd7338e03ca050e4a0dcc8d93441ccd7338e03e452c6003e40003e40837341236435073296d733ee03e40522f23d03441cca5b5ecfb80f914b3bc6c03e49ae85e464834296c006f40ea194b3b59dc06c8c3ba1791b21ba83994b6b99f701f20000232064a1dd0bc8e91a920001291073296d933ee03e452cf21b00f9274943ba1791d268070ee8825e47486b6d0d73070192852f0ee8825e47c8d0c76b3180d9811d4b623b00d981314aa9a681a41ccd7338e03c4141cce6b38e03c4100036604940000f90705534241a1073360ce380fe140200218884001b2bcf4e0aa68c86841ccd8338e03e750080084884001b3a61e9c154d291a000012900006c8c76b2380d92154d24c3d382a9a089a0000d48104e0aa7268c835a0d106e0aa726948680001196b8c00119012106e0aa7269c8d06884001b2f949432106e0aa7268626c8a0695517d0340003dc16bb0003dc101715517241a2960c008c98a63b598c06e823b111806f82201c5545d90d2502a20c008c9fa3e01c5545e91a00004b17c1800096205441801196aa8f84805a5649471a1771340d70300052754b60036400008c8b179551f0900b4ac928e342f22035ca5836005254b00c00a48001b252c180119143939179551f0900b4ac928e342fa3a06988f84805a5649471a17711a0d7060009cea96c006c8000119162aa623e12016959251c685e44d06b94b0d8013952c06004e4000d92960c008c8a36b55311f0900b4ac928e342f6206b830004e400004e54b600367400008c816b55311f0900b4ac928e342f63a00006c82984805a564947341a17510d02c6b4ac928e342e22069aa5b001b2d1658d6959251c685c441a296180109000364a58600424528482635a5649471a17510d0a5860042400021263b598c06c8ec44601a88938482635a5649471a17710b6b1c051a025a18e028d013b060188ee4d4947221aa401acc0464400ad9808c88015330119100243301191002760c0326a4a3a2110d5201ab31dc051202a31dc05120231f0118f00270068002870111c034618ee028501366034e1400141808e06be0003ca05afc000f2811863b80a0404f0680a31dc054a90054b95670d01663b80a95a00a92960c008d0a94928d0129463b80a95200a9000022c234925a68000004e4b31dc054ad005494b060044846d6924894e51a297e0c00acc66a0000acce919297e0c00ace814b0600471000047118f808be8010045f40085ad2491200a88300228854701132d6924a299d00a5830023200008c8c7c045e4008022f200452492092680144bd4340ca024cbf4680000091080a3932f24574e80a000525b07b90c31c7c70293ad06cb6a3932f65a7405000292d83dc8618e3e38149d7c1ae430c71f1c0a4825e5b51c997d2466e85a000526336c1ee430c7bf1c0a4c6740001498cdf06b90c31efc702928ce800029211d9f936d47265fceba0a0004a5b07b90c31df1c094e81b24e11d5c58cbf91ae828001296c1ee430c77c7025200004a5f06b90c31df1c0948249c23ab8b197f26ca78000149d7c1ae430c77c70253bad7e0007c8d7093847571632fe529b5f94001496bc2800292d83dc8618ef8e04a5af0a000a4b9b078f0005240000292f8000f91af0a000a4a565c9c23ab8b19788e834150340a31dc054a90054995650541a0598ee02a56802a4a5860040854a090743434a31dc054a9005480002189938241246800001292cc770152b4015252c3002089aaa3938241a4d9461352fc3002930928000526538454bf0c00a4e82961801090000848c7c04564008022b20045e5b5551c9c12088b4014504bf41a0ca020d04bc90d0000046404941a097b2375bad06baaa49283412fe4d0000139000009c800009cb5e8618e2c70272000013907797755492506825e62000009cc25400027309500009cc24d7a1863db1c09ca12a0001390599d797755492506825ea3ad81dc197e86bd60731065e48d42c1ad001a040a1e160d6801a0017f80ca0a4402c1a2401a000323014c1454989280583548068000c8404000d4407a1495955312500b06844068005f20200069e023854cec6c4acaa9892805834e206ad83001090645000076409757167636256554c49402c1ab10682d818008b0b280003c6040089c8010faeae2cec6c4acaa9892805835a21a05c43001121043453ebab8b3b1b12b2aa624a0160d788dd02e218008c83453ebab8b3b1b12b2aa624a0160d789a6b5c0c001491a272a0001399e8a7d757167636256554c49402c1af1129e0000526536bb1800292253c0000a489900009cc9f4229f5d5c59d8d895955312500b06821dd000faeae2cec6c4acaa989280725835e21a02300008c9ac9bebab8b3b1b12b2aa624a01c960d0423402300008cdaa937d7139a4d1ba000046455b2f2aa4df5c4e79000000a480000525ae06000a480001190000029349795526fae273cd2104038606708201c303284100e1818c208070c0857e7d713965a000e279a0d000b5e9c4f090d001661e9c4f191a1ae0c00139d3214f5ee0325f00172f04036592a661e9c4f293435c18002720000273a6429ebdc064be002e5e0806ccbaa9987a713ce4000000a4ebcc85317dc06ce98100c969cdbaa9987a713c11d001e5035ae6000850d2e85c6e1ed06b5cc001061000083080004256c180084890edc3c4868b60c00425ae1800253ba1825e1db87991a0000425ae5b0780094ad80c004a56c0600252166925e1db87a9345b0600212d70c001290000253a00004a40b7a497876e1ee5096b96c1e00252b6030012900000a4ad80c004a40c9b7a497876e1e11d08ecdc3c4834d686087766e1e64345b03001192d818008c8599387766e1ea4684694068390d31f701830226c6c434481a0f6e0030204dd98d886990692834e90aecc6c435486800023881f0c000464eb2f0aecc6c435c8d0000451d000002329532f0aecc6c4342268000233193e1e00027207c30001194baa997857663621a3168090f0aecc6c435c868092f0f0aecc6c43422341a16ea65e1e15d98d8868c4d088d403745c23501a0003a56c6001d244c23d03472000e968f89847a0d1e8003a4e7e0004247586844c236437472000e9000042492f290d089847c8d00002523d000749cfc00084929e925e521a11308cc4d016c6001d3a62e20193bac5756d4f492f290d089846e2d19a28034009469a01a00b1554128d1901a011554128d1903432002e756d554128d19068e564005c8000425aaa8251a321ba000011a13609554128d191a00004a611c00025200001190000094a55504a3464d844c000293a0a955504a346442230000aceea1430000a48ef8aaaa094694e9ae78600052464a2b838c0052748a55504a341aa44226000149845cf3c000a48c92e2c300149844c00029241e72aa8251a0d73a0d2aaa09a9469486b35500340a355006824935d00de50a49ae80d328000750985a18124d590340001f2c6b0007c8000748bb3a3430249af20d1af4000f91090906ece8d0c0926a621a1f0c00046608001f21f65e52120dd9d1a18124d5c46e80000465e8001f2254d24bca4241bb3a3430249ad89a0000e916860594935a40d00249e1a9203400bb42ea49e1ad206801bbbb342ea49e1a8883431a30008ce8867771625d59554d49413c39362c2b270d2843406446001192c93867771625d59554d49413c39362c2b270d384680c88c00232955270ceee2c4bab2aa9a928278726c58564e1a909a1f018000a4e800011935a2f2e6aa4e19ddc589756555352504f0e4d8b0ac9c35a107c18d1b000a4b1a060014931a30008c8c681800525872af2e6aa4e19ddc589756555352504f0e4d8b0ac9c35e1d41016f4054380069d18049f80274601376009ec006874601372008013720080213a004600681d7804db8025980340ebc026d40162f01099003300d0fc0a0049b802301a000073d009d18049a8023034c5885634c0020f80be0a720550c1a97210040414b1ae720083a0297210041d01525eec6008082000107814b908020dc02b902a1a00010e100008340b1a600106c0400020d8094f8400870800041a8044b40e8d4b908021429635ce401064052e420083202525eec6008508000416052e420083300ba2968124d8ce8000288c2728a5de8401445573d2a3a31e020902a4bdd8c0106173d8d4a8e8f78082e02e7a547463c04170129f080106173d2a3a31e020c40301452d024a3353ea10029309ca2a4bddf8c014953c210029329c22a4bddf8c01494b90802042e531a979d1ef0105405ca4bce8c78082a02e7a547463c040e040002042e525e7463c04256791452d02ce8972100425ca6352f3a3de020980b94979d18f0104c04e7a547463c040a04000212e525e7463c04266e8a5a4a05968972100425ca6352f3a3de020880b94979d18f0104404e7a547463c040604000212e525e7463c0424f368a5a4a0691cf4a8e8c78084a92f76300425cf6352a3a3de0212e7a547463c0424a7c2004262943958e010919b75452d2503ceb9e951d18f010f05cf6352a3a3de020680b9e951d18f0103404e7a547463c0413805c5c941ae531a979d1ef0102c05ca4bce8c7808160273d2a3a31e021a0d8272d0d73d2a3a31e0216098ae7b1a951d1ef0102405cf4a8e8c7808120273d2a3a31e0208c0265e09c891a4aca9635ce40101c052e420080e0200002420800042414b908020840307472f04e4c9a00002720000264309500009ca58d73900405014b90802028080000970800041c14b9080212e8e5e09c9952534a9cf3a3e3c04f1da4269539e747c7809e2000105058d300080602000100c043328e5e09ca906340600159d644c0021283bd311f01c7402f328e5e4609cb9dd4b1ae720084a5c84010900001290000849d3d1cbc1395268c698004240002121472f2d04e549b092800052752c6b9c802129721004244b9080212ae6d28e5e5a09c8446b52ca39c802130a28000525472100424cd997369472f2d04e463ba0000810b1a60010900008484bcac2413932b2088d422a4bdde3004a52c6b9c8021297210042400010954b452f2b0904e4cac8a26ea11525eef180253ae7b20951d1ef01093a0951d18f0109315cdc52d14bcac2413932b2489c2329a54c6b9e747fbc0526309c9cf6352a3a3fde029329c22a4b1af77fb005258d03000a4b94979d18f01094b9080212e7a547463c042400021218d300084b4675cdc52d14bcac2413932b258eb94979d18f0107814b908020f02e7a547463c041e05e1431a600100e016ac1ae531a979d1ef0106814b1ae72008340b9ec6a54747bc041a058d300083408000080500b1e1ae525e7463c0416052e420082c0d8ae7a547463c04160400020b0218d300080300ac6b94c6a5e747bc0412052c6b9c802090200004a4173d8d4a8e8f7808240b1a60010481000010020159b28c26c6f98005118494000288ca708b1be600144554b8108029c2e7b1a951d1ef01038173d2a3a31e020702e573d2a3a31e0200402f3a5184d4c6bfed002930929eb08014994e11531affb400a4a9e1080149525ee0c600a50b94c6a5e747bc040a05ca4bce8c780814094f08400a50b94979d18f010951e42e8a4bdc18c01497298d4bce8f78084b94979d18f01096aa784200525ca4bce8c78084c9c129a525ee0c600a4b94c6a5e747bc0425ca4bce8c7808480000288a9e10801497292f3a31e021279b05a000005252e04200a4b9ec6a54747bc0425cf4a8e8c7808480000525c84c0eac780849cda882275a525ee0c600a4b94c6a5e747bc0424a7842005254139e86a20000525ca6512f3a3de0212d2aa3ce80c780a4ecb66c13993b28c26c6f98005261250000a4ca708b1be600149d552c6b9c802129721004244d9528c26c6bcc002b309140002b329c22c6bcc002b3b28c28c6f98005261450000a4a59473900426810001493f661b6eca309b1be600149849400029329c22c6f98005275cf6352a3a3de0212e7a547463c04241dcdb528c26a4b1af77fb0052612525ee5c600a4ca708a92c6bddfec0149525ee0c600a4b94c6a5e747bc0425ca4bce8c780848643b9b13b4a97084012e1e5729303a31e02020a608401091516946c22c6e60012618452c6bb720094c22a635fda00498611637300094b94c6a62747bc043852c6c5c802124ad4d2ad126aa000048852e1080252a7908012210000252e52607463c042853042008492f2e2a6956a95200002932a6000052611637300096308a58d76e401298454c6bfb40096308b1b98004a5ca635313a3de020c296362e401092733ae2a6956a9d8458dcc0025308a58d76e401298454c6bfb40094c22c6e6001297298d4c4e8f78084a58d8b9004249797771534ab5c9eb8458dcc0025200004a54f042005658d3000848000425a33ef2eee2a695684752e1080253ae52607463c042530420084a43ad68d29e42004a52c6b9c80212d302b5a35d0a0c82b9b225e83510a00010d810000082e02e1611912d90d53c84009140800043204a14634c0020a80a8584644b646d2c22c000266098ae2800022d029152e420082a02a50b08c896c9a000026c308b00009c800009c800009a8200008ac094f10801350400004dc14b9080212ae6e21611912f96aa6b09b00009cce00004e64964dd72008ccc40004cc1dd56f4d4e00004e69390004654f0420056662000273bb4549d3000015985180004e69000027324b28eb9004667453f1080159a080009cce980000acce980000accfdeae884d80004e6700002729880009ceeeba5d84580004e7400008c92e420084aa7534014ead14f042005664400109d548840094a6663d393a044800119136194d6800009c8000232a7884009c800009c95e5cc312d6f522000849522100252273ba9ba91000425aaa442004a4856453400004e611600013948800212000013455221002525bdb96424211180005677400004a5ae7a547463c0425e34332f6e5929d14f108013900004674d13269a6a4964dd72008caa62100273aab44c9ad847000094e9a4a972100425e93146a1173d2a3a3c78094b9e951d063c04a473d2a3a0c78094b9e951d063c04a5ca4bce8c78084b9d3d2a6126a11c00025200004a74000025200004a52e420084abab9a7a54ca4422e7a547478f012973d2a3a0c780948000052473d2a3a0c78094b9e951d063c04a5ca4bce8c78084abab9a7a54ca75b1a72644cd1a0000848634c002129a1436114b1aedc80253b08a58d76e401291ae7a547463c0425e65651a091b08a92c6bddfb004a54f210025308a92c6bddfb004a429e42004a5ca4bce8c78084a9d2d1caca34526c229635db9004a4000094ec229635db9004a4000012973d2a3a31e02126eae6968e5651a04508a92c6bddfb004a54f210025308a92c6bddfb004a4000005254f2100252e525e7463c042566645d5cd2d1caca3428e8c504b4a0d10400080823a2d286b48200043849312ab448d0000094e8000425aa5c84010952a9a598955aa4d0000094800009c8000424a7884009c800009a297210042554d2cc4aad528c8c000159d53c10801590000139d0a9a598955aa740000252a7884009ce9a9a59895645ae4d1bbaa9884009ceaa5cd4d2cc4942c0b9b8b12d2591e88000005240000292000014953c2100292a9884009c8000052692e6a696624a1605cdc589692c8f4740e6e2d0c8c4b49646620d0b9b8b432312d25919886c229635db9004a740e7a547463c0425e4b4939b8b432312d2591b88d84549635eefd80252a790801290394979d18f010951a5a3969273716864625a4b23b136114b1aedc8025200004a740e7a547463c04245d52d1cb4939b8b432312d2591e8a0b6f013e402f5b7809f20172dbc04f900b16de027c8054b6f013e40295b7809f2015b5809f2013b9b229a69a95919118820e48e00e97b923803a43921803a4b9b2311a9511f20d1c14c301a951d03c0385016352a3a378070a0271c0d3850001c180b1b800383010c1b080008140ba1800102814a8e81e01c080b1a951d1bc0381010c360f7452a3a3c7809082e82800121061173d2a3a3c780908222b1a951d1bc03be058dc001df020215a31b07ba2c6a54747ef012e17418d5c0025c308b9ec6a54747ef012e16343000970a54740f00ee810001dd0218d0c0025e0b0e6c1ee8a547478f012a17414000950c22e7a547478f012a100002542ab1a951d1bc03b6058dc001db020000096822e1507ba2c6a54747ef012617418d5c0024c308b9ec6a54747ef012616343000930800005252a3a078076408000ec810c6860012b04655c6ebe250001445d183d2a3a0f1e0288ab07ba4951d1e3c04885d250002442c6a64746f00e963659003a474b85ad4a6f8b1bd60014994dd183d8d4a8e8ff780a4ca6c6e180052653845cf6352a3a3fde029307ba6c6a54747ef012c5d36357000962999d03c03a661003a4a5b85add20f7492a3a3c78094ba4a0004a63251d08f010925c542d126dd83dd36352a3a3f78094ba6c6ae00129074d0b8a85a674256352a3a378073c0b1b80039e04d0cea34d9040012931a991d1bc03a58d96400e92159d4d6800004e6410004a4c6a64746f00e963659003a4b7acfa00001397c45000159dd74000e9743000212c6bb200748e85eb393ad0033ad68ddd49000094a41003a47ca6a5675a64d000013900001397c540004e52400025290400e925ed352b3ad52000004e5b000025308001d30800084eeb9685ed352b3ad7325b38099a018ad9c04cd00c16ce0266805eb670133402e5b38099a0131a951d1bc03bc1637000778252502e6c88f48d4a8e81e01da0b1a951d1bc03b41072506d2f298ae8001d60b8a628281722434e82547451e0234200008cba0951d147808882e831a951d17780888304a8e89e01d20ba0951d147808c964b4a392bb23400008c800023200008cb1a30008cba0007480002325532d28e4af49a3a0951d147808c8000232e82547451e0232e831a951d177808cc12a3a278074ba0951d147808c9dcd4cb4a392bf27412a3a28f011900004658d018005675f00038c1d59d73532d28e4ae22d36220008cb431675cd4cb4a39372b98eeb1a30008cba00074e943392b921a7412a3a28f01197418d4a8e8bbc04660951d13c03a45dddc95c90d0000232c68c00232e8001d253128eee4af48dd0e82547451e0232747268572434000119d0e82547451e023293128e4d0af48dd70400e9635d9003a49c9895c90d0000119d8254744f00e918e5a51c9895e91a301a50a38c0df140003c60418343140e18694a00008882018d7c0c0004e77500004640003f41256de026452a9ba4c2001197ccc0004e661000268cc2003e48db8a5d000005263260000a4930800465f330001399840009ccc2003e4a5b8a5dd8cb00004e74000084852b469ba4678000272dd465cd2b412d7c1800094e80cea3490400232f93000129d1194ccfa6802d286868ed69469a00001291d52d69b29e0000527400004e774000213a78bcaa5a2529e00005240000292000027200001497c06000292000014900008480000525417954b44e8068caa0d340212099490d0b0a0680d1cdc59d916965615d351104e4d4d0b0ac8c68e1069a0424139b8b3b22d2cac2ba6a2209c9a9a1615918d2c21bbba03a948482737167645a5958574d44413935342c2b231a68468000129847000094c22e7a547478f012984700009480aea6521209cdc59d916965615d351104e4d4d0b0ac8c69e134000094800012973d2a3a0c780948000129015e54ca424139b8b3b22d2cac2ba6a2209c9a9a1615918d442d16c0034009ec05c00693e006800132a31f80991803402cc03406b3010ae00cc0681414606bc4003c3010978a0078602706b288ad718002360d8a4bc5003c101d58c352f410044852d73dc40119052f410046415a60fc5004485e2001ff0200008f0a5e82008cb248a8d000047100004685ae300045c1000045c12e108008e2978a007f4080002322a2474d4bd0401194b5cf710045414bd04011504b4c1f8a008cbc4003e40001194bd0401197695122481f04a16a31f1f81195a60fc500465f06b9285a8c7f7e0465f04a16a31f1f81195c21001190000f97c1285a8c7c7e046582d2a2449d3e0d7250b518fefc08882f8250b518f8fc088820000fb813cc0a8692d73dc4011e14bd04011e13c4003ea045c9381d1a35c60008c80002324bc5003e4000119151270249a7c1ae4a16a31fdf811617c1285a8c7c7e045840000f8817c1285a8c7c7e046605c9434f5b5c9441463fbf02242f5a510518f8fc0890901000f7817ad28828c7c7e0465764dcb4686b8c0011c400011c44bc5003e454c9b912684b5cf71004652f4100464788007cbb4a993726469f06b9285a8c7f7e0465f04a16a31f1f811900003e5f04a16a31f1f81191695326e4ce9c504b1bc04ca5750d4480011504a50fb2aafa35b1200044c1000009308b552aae49a00004a57010800a4aad4bc5003c2042f2aa555d94a6c0000acea900004a4ba08400526810001494d1e3801f276cdc7bcaa9557e7653c0000a4eb4f1000f9579552ae4af4a5360000567654c0000a4a808001491f41800f9d75cdbcaa9582737271573f71d049591827371573f111ad1a74aa9591827371573f31340000273a000004e52f6aa564609cdc55cfd453a600002b3a0000149dd00004640b3a17b552b2304e6e2ae7ee3a650282737168573fe437751400044842e4b4139b8b42b9f888d000025200004a57042002528a0002322554b4139b8b42b9f989a0000129d0000464f1000f9d4bd0401195abcaa9682737168573f51000004a4000029200008c97010800a4bc4003e4000029297a0802334579552d04e6e2d0ae7ea3ab84200233a104eee6e2d0ae7e221ab4b5d07fa8023296b9ee2008c8c8c13bb9b8b42b9f988d12d73dc40119000008c80007cbe0942d463e3f023302a24609ddcdc5a15cfd44d07034c5915e2eb460d250f518f0f8107052d721ea31f9f020e0a50f518f0f810d040002020a50f518f0f8109648150d0000438400020a0b5cc001050400010b0400021225e07468943d463c3e04252d721ea31f9f02124a1ea31e1f021208000425287a8c787c084ba2978124d4a1ea31e1f0212d70300051154000109175452f02c835b406000a4a514518f0f8109a01004275bb26ea8a5e069d0545b1bc04c8baa2978159a519a80002b309ca2943d463be1f02b3a943d463c3e0424000029200008484065dd514bc0acf3adb50400084c2000213ba91baa297816859e5bad73000425a1c941a4a1ea31e1f021296b90f518fcf8109250f518f0f8109702e5a1ba98a1ea31f1f02120d92f02e448d0943d463c3e0425287a8c787c084a6322835a000084843b26868250f518f0f81090000465287a8c787c084b918764246e86e80a0d000084b5cc001090e1d034346b8600094e84bc3a012346b6430004a74d9450f0692887e6c68342ee26800001396b830004e5b21800252000027297b450f0692887e6c68342f22d1b30800139686cd0bda2878349443f36341a17b1d1780069ac006cb02d801aa5e0030d804d81463e022f804415006ae0aa660030c804ad054034000d54054b6003550153300185c02682a035aec000f78178552d800d4c07a1400185402582aca0a81ad7297b001ed02a58c007b408001a880a963001fb02a5e003098054b1800f2405490541ad760007ac080007ac0a96c0069e02ca0001f902000c22010000f1c04a0a86b5ca5ec007a40a963001e90200069a020000890a963001f702a5e003078054b1800f1404cbc9209235ae0c0013b06c552c6003e40003e41492f2482c9ad70300051c1052c6003e40003e5a800692020000273a70b3a4979241a40000145041ae52f6003e5aec000f972001a380b5c1800272d703000524d39767492f2483ce87a97c006cb8a5786884001b2f82978c008a824b198dd0f52f800d9000044c193e0a5f18012c5d4a9b380001398cf00004e442000d97c14bc60044410000248bbaa9d4e51a3e0a5fe3002b319a80002b33a464f8297f8c00aceb5c180027200002720cebaa927411f54680000119d752fba6b4d7060009c800009c82eaa5f496eca9800014952000029346ba1800293183dcda7e0009c91b8d7552facba9370036605d29b801b302e8cdc00d9817426e006cc0b9f370036606307b9b3fc001396b953d800fe174f002d18062e6ce5e0dcd0794d8de006660326378019980c58de006660306378019980bd8de0066602e6378019980b5000d88152f06e6ac8349a01bd43414bc8379234108003674aaa25e41bd9341080036400004e755dd44bc837d235a5446003e5288f005cb5675dd44bc837f3a0006c8a5e0032701392c281aa5b001a3020000fa117458d0686a001a102d52f800d928274582435a0006c8a5e0032465609d16191a000004a5c8006c883492b04e8b149a000004a5c8006ccd8ee006486e6925609d16394e980000aceecd8ee006480003e41999773492b04e8b063ae4a9c00d705a953801ae0a96c006c86aa068000d95a5eaf00354152c6003e85a399ae8347a54e006cbd4be0034c14bd43801ec30706e66a486e80006cad2f57801a20a963001e4225e0dccd591b280002530960001291e953801b2f52f800d94bd43801f2a925e0dccd693406a54e006cb5000d9dd385d524bc1b99af201c953801b2e400365ae06000a4b5c0c0014934dd524bc1b99af3a0001b3a4232503400007c97432d068404003e45b04e86448680003640003e7466209d0c991aa66003030169aa01a70b10a962f8018080a97800c040526a80d74000e28170800e7814b16ef0067c09767664d240d74000e18170800e6814b16ef0067409bbb3b326b20d7c300011304c50001d3a2800336075a619dd9d993690d7c30001110400011107940007480002360800332040001193250ceececc9bc8d3400074800012965d3cd1c9433bb3b326889a000009cbe060002720003a400009480000990800009c8dc51c9433bb3b32698a74c00005675f00c0005515400004f14b17c00c9000046417147250ceececc9a62b6d277003a5b284000273a9b1b4f0064936e2ce8e4a19dd9d9935475b0f860002325212f7438e0119d99b8a39286777167664d519b1bc00c6810147250ceececcac9a626800004641250ceececcb09a22374186777367664de43580003a40001190e64a19ddcda19b91ac0001d200008cb469a4a19ddcda19844d94f0000293ba4b17c00c9029a4a19ddcda19845a6a0800052654c0000a4a804008ca514e00b995c6a692867773686631d348677686635a43748880023298ab801927f250ceed0cc6bc8d4b2a034000324aaca81a0001925cd6741ba962f8019208273592435a00004658d7380324f24209cd6591a505406821686541240d1ec6f0032845d9a19505906be180008cebd8de00630842bb3432a0d21a1f1c00046467210aecd0ca83c8d0f8e0002332647801923aa90857668654111346eb40001191c6f2e2aa4215d9a195054400000292f80c000524f80c000525f0c00046472cdbcb8aa90857668654171d18522345006800302054934d00d360019e08fad2c249a32034000cd05c515a584934640da50000f5041d1696124d2906a080010616a510e00b97480745a584934e435b0400081080001198c3002e64c403a2d2c249a088d90800129946400094c10002123600193a3533100e8b4b09268626800004a758f09000a4b4000213a99a99880745a58493431131000252e9c2000525cc9be340029274e10002933400084ba708001493ae654cc403a2d2c249a28e8d76005cce8c6b4b09269c8374d30ce8c6b4b09268221ba00008cb4652b0ce8c6b4b0926862340000948000232c7920012900001291433b3a31ac26a09a189a0e2c26a09f9a52069a1d9d5613504fcd0441a1b000c9d108eceab09a827e68621a9a280346a69a680682d269a120344a1dc017299a18d6934d29034d7bb002e6777668635a4d3411068d10ceeecd0c6b49a68621a78a9400d900ab401aa620151201bcabd593100a9901a0003a56c6001d2d593100a990358b539ed427fc0218b16a7b9a84ff804315b0600218ea63e02242b262015320d62d4f735097f804658b539ed425fe011962d4e83509ff00823ab80c00424b8feac988055486b16a7b9a84bfc0232c5a9cf6a12ff008cb16a741a84ff804240001195b03001195c06002129312afeac9880542234696ab26201f15520d1a000109184564c403e2ae4375a564c402aa4068b0b888692000dd3014791910b8886d2001a1e11910b8886d20035ac05211910b8886d20068005b4802e40a48246442e221bc80349054a19c016ce00b2009cb00448155525048c885c443444034000d1c054b600347016b3002d94016401392008001a1c0356925048c885c4434c406f28c2b5000d1405cc6f005b18022ab433ad24a091910b8886b881a0001f42d760007840b5ca5ec007840b9000d0c05ac77005b08021e68675a4941232217110d710680007b080007f82a58c007f82d400341017b59c016be008b0cd0ceb4928246442e221b221a0001e42d760007e82d7297b001fa0b9000df818399c016ba008b0cd0ceb4928246442e221b2235128399f006f40a22f6b3e00de814424e67c01bd0287c5acf8037a05acc00b5b00569445ed67f007e2a4a22f6b3f803f10026fc01445ed67c01be8095553cac33b2cf26a668941ccfe00f90533445ed67f007c8299a212733f803e414cd0f8b59fc01f20a270733e00dd8144ded67c01bb0334a22f6b3f803d14a27c01721c59d553cac33b2c889ae9527b801ee0c6931c00f705ae8527b801ee0be931c00f705d49b801b902da4dc00dc819a5117b59fc01f349e005ab802468d9d553cac33b2c98ea8aa58c007a82d40036e04ad0b3a06b5d8001e60b5ca5ec007982e40036a04aecd0b2483478800788297a1b0733f803c41a516c33b342cb21a35d0d000fe14c10e7b59fc01fc2f835de0008b092a3a5e19d9a16691ba3c4003e52f4360e67f007d08000224327c1aef8002525aaa9978676685911367000027319e00009c8d7434003e530439ed67f007cbe0d7780023200004a4b7555532f0cecd0b2624d1106b99fc01f299a1ee6b3f803e532441ae67f007ca6287b9acfe00f94c10e7b59fc01f297a1b0733f803e5acc00b952c0180159d002650f7359f006c9675d5554cbc33b342ca8e86ba1a001f27c1aef000466cbc33ebb342cf234788007cb8ec6bfe0192b0cecded0b348698d8bfc02e426287b9acfe00f98bf00998b8ec6bff00d92e9786766f6859e46d8ae40034605ac77005a08022b60680007c82d40034205b000684095dd41a882dacf8037c1515acc00b3d005a95b801be0a9288359dc01ee080134200a20b6b3e00d7c0542bbe869f1c00044c14456d67c01ba0c5288359dc01ea0a511e00b921e4215dc91a7c7000111040003e495c8006d82f733802e4490857724d3dd25262882dacffe013c4f8e000232d945c00d98a5106b3b803e651c00b91ae64215dd9000001b21105b59f006cb433ee64215de99528000159ddd000013952d800d9d525106b3b803e74f19f73210aee1bce8f8e000232f8b5ca5fb0023314a20d677007cca38017269085776564d000006c84416d67c01b2d179210aeecb4b653c0000a4e9ee52f6003e774000119d415e4842bbb286f24a6f835ca5ef600525f06b94b1ec00a4a10001f2f835ca58f600525f06b94b1ec00a4be0d7297ec008cbe0d72963d801493de6de4842bbb28688a1f1733e00d6143e0e67c01ac20001f287b99b006b095ddc7435acc00b27005a95b801a4221cb6b3e00d240534281a87b5ccf803650f5b59f006c81d7168d06ba0f700365b07b801b2161dc5a090d1d07b801b3a497877168646b200983004105a9aa01b30ab637802c740115565374068000e8812852606d8aa425eb67e00e7810025f40143d2b67c01bb02b0698b0400084830425eb67e00e6814a21c0162e008ed86d2c100020e08000e5816aa30425eb67fc02220b9ace00b1500478d94000126100004785d290002530400082830425eb67e00e98c3002e4b9a00000d9087a56cf80364a8dad35518212f5b3fe01190000f95212f5b3f0074eeb8e0aeb4d546084bd6cff804640003e5484bd6cfc01d3bae01aa4a6e6aa30425eb67ff8052528b9aa9c1097ad9ffe01490000465f0003a5e1001f329b9aa8c1097ad9ffe014994dcd546084bd6cfff00a4b96406ee80002330400084c1097ad9f803a459551a0d746084bd6cff8046400021214ea69a549340003ac139ace00b91c3a868f8001d2d4989587246b40001f2a425eb67e00e969caa29a62561e9340007486c6a0d4adb076e007c9c84bd6cfc01d2385806324340000f95212f5b3f0074b505312d0b00c748d0f8001d2f0800f9422a6b9097ad9ff804a5174d47312d0b00c62268000e97359c0172441503462d2af00bea01d4dd9d104906b9ec0008cea92d61d1bc03a50a4ad9f006ca8280767441a4343a2c0008cc5095b3b0074a511e00b90ecc4841403b3a20888d00d1d9d104c9906b9f800109d0ece882641b48348b2a0341116540d6a23bba2c920d00000c9d30d00eee8b34868dd2186807774590de435a113bba31acb20d009a8ba01a296600382042141694d3515901a538c0074a50ee00bb6012cc0d29c6003a5eec00bb2014c1ab525f07738022e0ad4983ddce008b8252c18011705c5161ab5260f739c012a15a92f839ce00950ad497c5dce008ca9551060046455c6ad4983dce70049856a4be0e738024c2b525f177380232000024c2a5818012615441801192e6ca78000149d52c0c00910be0300014455d00004640007283a58bc54a6a5e06005254b00c00a4800012c5f052c6300292a5806005254b00c00a4a960c008ca966003a54b00c00a4946f17452c0c00948000119dd0bc73d68b525f0739c01295a9307b873802925a9307bb9c01195a9307b87380292578e7baf83000129d5a92f8bb9c01192a20c008c964d46eb600008ce8000e9d3449a9a0000272de800023200002720003a400004e42d64f5af8060002b3baa58300232000027298ac1c011905ac9ee852cc0072228a62868d52cc007486524d3091a06aa034034cac66a481a00b1ddd9958cd690680d90f0ceeeccac66a221ba6ea025e521e19ddd9958cd5446adc9509c01298456e4ab4e00948b725427004a56e4a84e0094a4eaa925e521e19ddd9958cd644d014141a5006805d246b403406b4a69234c80d0a58c0079c09c2867635a53491ae40d0a78c007940a50fe00b520134777167635a53491a3106853c6003c6060fc00b4e0190f0ceee2cec6b4a69234e21ab526307f1c0121056a4c22fe38024208944516294a5e521e19ddc59d8d694d246ac46ad496ba307fdc012e15a92d7422ffb8025c20000258b5c30004b85ae52c6c0097086b86000948257554d2f290f0ceee2cec6b4a69235e26ad498c1fc7004a856a4c22fe38025420000248800012a152c0c0095080000252573554d2f290f0ceee2cec6b4a692341096a4b5d183fee00930ad496ba117fdc0126100001296b86000930b5ca58d8012610d70c0012505359791554d2f290f0ceee2cec6b4a6923430ead498c1fc70048856a4c22fe38024422552c0c00910814bca43c33bb8b433b1ad29a48d688d5a92d7460ffb80252b525ae845ff7004a4d70c001296b94b1b00252054d0f06e6e2d1c9ab5263079c7005256a4c22f38e00a4ad49941fc7004a76404004a41529a1e0dcdc5a394a6b525ae8c1ffdc014994d6a4b5d08bffb80292b525ae9c1ff7004a6536bb180029329b5ca5e3600525ae98d001290a5cba6878373716811d04a0538783737159a4680000253a074f0f06e6e2b3c9b0898000527400004a4000025254f0f06e6e2b3c9b8446000159d850c00029341000253a0ad4f0f06e6e2b3ce8d050f06e6e2d0b3c8d0015c3c1b9b8aa52340074f0f06e6e2a9c9ab5261179c7005256a4c60f38e00a48a5806005274a9e1e0dcdc5539680d540da5698ad0d541ab7a551c010615b5cf4abb8020c25bd2a8e0084ade9547004260cd543740002042d73000408400010900008483551b280002530960001295bd2a8e0084adae7a55dc01092de9547004256f4aa380212a90d74d946135bd2af8e00a4c24a00014994e115bd2af8e00a4eadae7a55dc01096b98002121a70bab9a4356528c26b6b9e957f700526126b9580029329c22b6b9e957f700525ae06000a4ade9547004240002120d703000524d37573486ace8198d741ac5bd2a8e0084ade954700425d331ae86bd16f4aa380212b7a551c01094cc6ba340786ba0d686e786ba1aa5e0030d0134140d5006a99800c2c052867005c9a4a450d240354cc0061202d66005cc948a1a480d6bb0003ca04a140018380eec2ac4a450d240d6b94bd800f18152c6003c6054bc0060a02a58c007ca963001f902a2948a1a4835aec000f0810000f081514001818080007c80007dc084a450d2435ae52f6003fc152c6003fc1000044c152f0018080a963001f2a58c007d40897924a450da46c60f9297e300278be2a000278c64f8297e300278eaa58c007e820001fa0b9ace0067c0ad497359f801f2b525cd67e007cb8524bc9252286f26c60f935ca5fec009a2f8b5cb800268c64f835ca5fec009a2d7060009a3183e7e000272d7297b001f2d760007cb5cce0064ad496b99f801f2b525ae67e007c9cdcdc524bc925228698a307c94bf1801397c540004e6327c14bf18013900001398c1f3f00013952c6003e40003e5cd67003256a4b9acfc00f95a92e6b3f003e4665cdc52493a3988e9ad7297b001f2d760007cb5cce0064ad496b99f801f2b525ae67e007cc4d2493b3a39d2695000009cb5ca5ec007cb5d8001f2d73380192b525ae67e007cad496b99f801f269249d9d1ce942929ad497359efc0149952135a92e6b3df802920000272a58c007c80007cb1ede000f906652493b3a39f3a000009ca963001f20001f2c7b78003e41492d24ece8e7cb77760f6c66efc0013935ca9ec007ce90997492d24ece8e623af82978c0089092a963001f20001f2e6b38018f02b525cd67e007cad497359f801f2e1d1cd0490d7c1ae52fd8011c5ae30004716b94bd800f96bb0003e5ae67003256a4b5ccfc00f95a92d733f003e5a655d1cd0591a35c60008c8000232d7e0007c8754f2ae8e68349a7c14bc600464000119d52c6003e40003e5cd67003256a4b9acfc00f95a92e6b3f003e45d5cd3caba39a088b4d7297b001f2d760007c96a4b5ccfc00f95a92d733f003e5abb3a39a0b21a35ca5ec007cb5d8001f25a92d733f003e56a4b5ccfc00f932cece8e68348d1154bc0060c08e56140d0000fe10000f90000f5042c2835940003e54bc0064820e096090ddd5a92e6b3f003d840001196b99c00cd04799383825864680001290000252f8d0001295a92e6b3f003e40001196b99c00c90d3c9c1c12c526ce325a92e6b3fe0094ecdf25a92e6b3fe0094ad497359f801f2b525cd67e007cad497359f801f229e4e0e096296800004a4000029301000f9d2472e9e4e0e09639d1ae7af6003e43a83826658643741610740d7c0007c874b083a0d680007cb5cce00648d61e0d610590d14bc00649499281a6a97800c9132506b5c60008e3a800042419286836260008cea6491968d06c4c0011994620021200004a6554919126e81eac196868d5401ba626251a9201bab6255e006cb55a594c4a35a406a8ae5b12af801d20006c8cecab4b2989482806a56341b6206be0003cc16bf0003cc10001d2b6255e006c8eae8cecab4b2989482806a56341be20d65a56bf0003e7747108f6eae8cecab4b2989482806a56341a3086b5ea000890b9b07f80023200008b0be0003e5af5000465af500046455312b08f6eae8cecab4b2989482806a56341a708d00004640001197428001196bf0003e40001190000464151312b08f6eae8cecab4b2989482806a56341a909ad7a800232e6c1fe0008c8000232f8000f96bd4001196bd4001190dc544c4ac23dbaba33b2ad2ca62520a01a958d06ac207c1ae5b12aff00465cd83fc001197428001190000f97c1ae5b12aff00465f06b96c4abfc01191466dc544c4ac23dbaba33b2ad2ca62520a01a958d06b43a0000f907b0b08f6eae8cecab4b2989482806a56341a50868d7e0007ce8423dbb3aba33b2ad2ca62520a01a958d069421a3e0003e5af50004646625611edd9d5d19d95696531290500d4ac6835211a0cecccab4b2989482806a56341ba206ee878cecccab4b2989482806a56341ba20d35eb62557c01096bd6c4aaf802121b42bdb3b332ad2ca62520a01a958d068421a1f801a580345cc03450516035d000383015ba800706023c0d0058a306b5ea0008f0adee535884bfc023c3ca1a5dc35af500046856f729ac425fe011a100004684e7ad4d6212ff008d08000046571bab5e28002642b7b94d62123fc02724ad8a800232b7c54d6212ff008c8d2ed4a9a00002731935fa800273192dee535884eff009cc658000272d928002331939eb535884eff009cadf2535884bfc0232232c0001392ebca9d000009cb5e2800272b7b94d62123fc02720000272d8a800232e7ad4d62123fc0272b7c54d6212ff008c800001394d742a775af14001395bdca6b1091fe0139d6c540011973d6a6b1091fe01395be2a6b1097f8046416aaa74dd362a0008c96f8a9ac425fe0119356a6574d06ac2a86b403ec2a8dd0000129016aa174d1ab702400524d05e554292d05020002925d012002926cb61de5542b3b4a62add40038e0645d14615a06a835cf5a9ac427fc02020b56f774004185afa0008308000e28173d6a6b109ff008382e7ad4d6213fe010b05cf5a9ac427fc0201030306a1ab724004085ab7bba002042e8001d200010e15b9200212b7240042415b9200213152b07a34b7240043173d6a6b109ff008480004317c000e97356a7b109ff0084b9ab53d884ff8041c17356a7b109ff0084c1cac1e9a0000424000212d7d0004256ea001d200010900008480004244ac1e85b9200212d5bddd0010974000e9000084adc9001095b9200212b72400426469e560c9d0000e91cf5a9ac427fc0212e5d141a74000e90b72400425aa15d34345ba80074800042400021212d0ae848d000074b9eb535884ff80425cf5a9ac427fc0212e7ad4d6213fe01097acca0d1f0003a5cd5a9ec427fc0212e6ad4f6213fe01097356a7b109ff0084b5c2b368682dd4003a400021212f0acc48d7a976003a54b3001d210141a74000e95b92002126b0681a1a34b8f541a3400021250c7ba1ad79400129000046756ea001d200010912d0c7a48dd06c78a0d000084b5f400109050c79a1a3580dd01a01ca19d95603590344a343ab633b2ac06f20d00347d756c6765580d110d00d930faead8cecab01a62346ee8e1534f30faead8cecab01ae26e870ead8cecab0a61a220d2d4e6212be01090b60dd5b19d95614c34c4377470cecab0481a5a9cc426f803e56a73109be00f9173aba33b2ac520d680007c80007c8219d5d19d956390d16a73109be00f900004656a73109be00f90c9c33aba33b2ac088d5a9cc426f803e40003e77449c33aba33b2ac089a88837400347e00343cc00d3852c01ac800614097700d6370018302e2960358ec006040b88007283a3733b2681ae2001c6092b20019e0a9ee9800f913bb9b3b2320d5a9eecc00862c7600334171000e90000f92c13bb9b3b2521ab545eeec0082302000822b53e2eec00822c7600325702800822c800649cbcb413bb9b3b2088d5264d61d1fc03a42d4f766004240001096370019221d2cbcb413bb9b3b2189ac760031c10aeee6cec8b1483431b800c5058e4b4e8e700f92433bb9b3b22c721a06363c00c90da5e5619ddcd9d9160c46818d8f003274d552f2b0ceee6cec8b0a269f018000a4eb1d800c9725ac3a3b80749de5bd54bcac33bb9b3b22c48b58bc0064b200192880a0346400324480a068c5e00324480a0d0f800648690681a1a20bc0064e91b0681a3743e0019327c14be3002524a9834024d23f50069a5a51f9201a34ad2ca5a51fd203774d569652d28fc37901ac6a56747700e90001d2169652d28fc379034c6a56747700e96352b3a3b807498ad2ca5a51f86f20d18f4ace8ee01d2f4001d3a570ab4b296947e1a221a31e959d1dc03a5e8003a4000119d70ab4b296947e1a223468000e90001d21510ab4b296947e1a6268000009cb1a959d1dc03a58d4ace8ee01d21510ab4b296947e1a624e8e831a959d197b80acce9193a0c6a56747dee02b22747418d4ace8cbdc0566747418d4ace8cbdc0566747418d4ace8cbdc0564a1a8855a594b4a3f0d31

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x10000200002000200000080400020200200404020048420e000000000200001000110000040200010100100202010024210700000010000100400008000002010020808008010100801210838000010000400010000400080000800040400400808048090841d000020000000008000800040000402020200200404024048420e000000200000004000400020000200810100100202012024210700000000000000480008000800200020808008010100803210838008000400010004000200080010000400400400808040090845c000000400000002000100040009000200200202404020048422e00400200004000100008002000400010010010120a0100242117000001000000000000100010002401080080080101008012108b8000000000000000000800080012008400400400808040090845c000000000400001000400080000020800401002104020058420e00000000010000400020004000020040020080100201006c2107000001000020002000200020001100200100400801008036108380000000004000200008001020088010008020040080400b0845c000000040200010000000840010000010801802004020058420e000008000000000000000420008000008400c0100201002c2107200000000020002800100010000000080200600801008036108380000000001000000008000800008004010030040080400b0845d000002000000000000100004000800200020402004420058420e800000000000004002200040000201001000020401020224210710000000000000000010002000010080080001020081011210838000002000000000000000900004804004000081004080890841c000001000000000000100000010002002200040802040448420e000004000100000000000002000801001000020401020264210700000080000000000000011000440008080081020081011210838000008000100000000000000020000404004081004080890841c0000000000000000001000200010008020020408020404c8420e0000000000000000000800020008010010002004010202242117000000080000000000000010000400800a00100200810112108b8000000000000010001000004002004004000809004080890845c000000000000018000c00000080400800100404002040048620e00000000000000000040004100020040008020200102202431070000010000200020001000040010002000401010008100321883800000000040002000080002000c001000200808004080190c41c040000080020000100400080000020200800404802040048620e000000000000000000000040008010100400202401020024310700000000002000080010001000100080020010120081003218838800000000400010001000080008004001000809004080190c41c000000004200010000004020008001000082000808080048520e000008000100001000040010004000800041000404040026290700000000000000200020000020200040082080020202001214838000000000400010000000000000082001104001010100090a41c008000080000100000200000000000000082000808080048520e000002000100008000100002000400010001001000440424290700020000008000000000002000080020020080080022021214838200000000020000800100010010008000102008001081010941c0000000000000000000000000080040000810040008408084a0e000008000000000000004001004002000040803000420404250700000100000000200010001000400100012040100021020212838000000000000000000800100020008800902008001081010941d0000100004000000000000800020020020010044008408084a0e0000000400008000000800080010010008008020004204042d070000000000000004000200040001000801004018002102021683880000200004000100000008001000040080280c001081010b41c0000040000000080004000080020020020001040108408084a0e2000008000000080000000400010010010000830084204042507000000000000000000000004000800800400401000810202128b8000000100002000100200040000004002002008004081010945c0000000000000000800000200040020010010060020408084a2e800010000000000000000000000802000900800208004405250700000000000000200000000000000080040040000400020612839000020000010000401000000000000004000044020101030941c0000000000800080008000100080040020000420100808984a0e08000000008000020001002000800010080080100804040c2517000000000000000000080004000001880400400804020206128b8000000000000010000000000004000001004004022101030945c0000002000800020001000000040008020004040100c08184a2e000000000000000100000040000001001000011008040406250700000000000000200020000400200100080004080402022312838000000000100010000000000010008004000204020101118941c00000000040000000020000800100020100100201008080c5a0e04000100001000000000000800100100080080100c0404062d0700000000000800200000000000000100020080080442020316838040000400004000000000000010008000402008020181018841c000000400000000000010001008004000081004080840810428e800010000008000000000000004002100040802000420408214700800000000000000004000080200010008040100021030410a38000020000800000000000040011000800406008001081820851c000000000000000000000000000400201002004010840810428e000000200008000800080020008000100001002008420408214700000080000000000000000080010080080000880201020418a38000002000040004000200004002804004000044010081020c51c100002000020002000200002000402002800022008040810628e0000000000100002000100040008010010000110040604083147000000000000000400010002000400a0080000880203020418a38400000000000000000080004010008000024002020081820c51c000000000000000000000008008004000012801010040c10628e000000000000004000040004004002000101802008020448314702000000000000000000000000200100008040100401022418a38000002000000000000000000020008004402008020081120c51c000000000200002000000040010000000003004010040890628e000000000200000000000000004003000100802008040409214700000200001000400000400400400100088040100402020490a38020000000800002000800100001000100442008020101024851c080002000000008000080008008004000021004010080c12428e000001000000000000040008004002000200802008040609314700000000000000400000020800080100010080100602020490a38040008000100000000000040004008000804008030101024c51c0800008000000080000000080080040004020040080c0812428e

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

private def groupPresenceData : ℕ := 0x4fff61fc7f68ff81bcfdfbf83f7987dffce77e001f87df8fb0007ff2bf0cfe97ff703ef97fe0effaffe6800fff9effb009bbff61ff7c03f03fcfef7ff02ffbbdff1ff0fbf8fd863ffcfd777de03cc871e003ffdff9fdf9f3fef9ffbc1f9d07dff7ffc82ff1c1ff67f98df8f873e3c01f7fffbff1cfc7c1cf8ffc0024ff7c05ef7e1fafe3db807fe07f1fef7ff00be7fbf87abffe0602ffe7cfb1ebc001fe01ff13f73c53fff383b6ffd43ff303e61b7e6fc00ffc7fef68ee0003fefafb9f77fbffe78f781ffdfdf435cf4ff7f87f6018ffff7e1fec5f5fe7ff21ec01ffdfdf435cf03b6001fffdf81fb26dfb777fff03fc00e330f4c00fc0b9b00003fdffefd00fff7f8ff7303fffefcffe2041fffdf801f8173600007fbffdfa01ffeff71fe607fffdf9ffc4083ffbf0001923efe1f7fffaf73ef701ec7f7cf401fe1dfb1e5fc3fe0f8f800785ff07fffe1fbffff9fce007ff8fff07f7a7887cfefbbfbffffe007fb87bfffc3fbfde3e0ffb1c3f80041f8ff9c0fffef1cdffa3804ef2fdafffff7fffbffd81ffe7fffcbfe07dff9ff

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x82280e7f97e17ce7b87a779578276b7547447287167026ec6d56bd6a968f67f66e6536396276105fa5e45d65b85a759758456c55954352e5165054f04e34cf4b94a149147e46845843f42640e3fa3e83d03b83a638e37d36935633e32f32231a2ff2eb2d42bb2a629928d27725d2452352252111f71e41d11bd1a919a18316615513d12810b0fa0e00c90bc0a909308206904b033018000

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (12*i)) &&& 4095

private def guardPresenceData : ℕ := 0x200000004001108783c804ea40170101001030384181e2002010e0790303c806606000060100200008000ea8115010381000095810a000000200000804010020080100400541021400108000100005a000110000006c0003600381001c100006c083020004000200004848000810a28087000400a000001000008002008185820e2c1081e80382801c1400e100070000360000cd62063b1033788000080200c0080602128838bc4008800e10100102001d1008c22080040028002100000a800040200281001c1000004056000000200001009e82000040872002308408a000020100380801c0400e02042210000200008000008080240004000028022e0200080000400230840080000500002800014001f1200f890010020739840400c08ee1027788002080104011c0100722023000000a002c0100541003a0800104010100651000080801c0800c11006108108100100004c000000080b1c4050e20c4d000038823100198c2000e00302803a144250e20800009e1802f0000f80001000002400112000722803c0001e000001401d0000e8800e6500003401d1400e8a00408104a2800780003c0001d82000c5004000008200241000c8500780003c0009d8a00f0002760804010006000212c4009620f00107e10800004019a00c4210062080318400140050b1006708142c40082210ce10504081f1400f8a007c5003e500600003394206c4004a10825084000400c0c1070608001401f9420fca1000008301000004000030000b1008588002000090200650803284019c200802021000000c41006202001000180000180387c104360021881000004000020010401a0010c00301010402028060000800006800014082140111040c8820824400c04041008000020000100d02006210030400940c001c000100000f001043104e22000002012c000a0000198800c801208400820000a00004c4002e204020021aa0080100080000211001a8800d401002200a00042110005000886000004001020005000c62206351009e0000fc0280600a03005990051050007e00bf220000800324009928001f00600000000400280060100340801a0402e0060014004218002010014080e700073a0000800004000199400cea0030cc0004004004000a000050000544082a20000081820401c0c011c1021030088180180010b000460080080402400012010c4070000100000c0000108cc000060005b8210a06028a0802020004000120006ec003770000002020800184004c208040000b000000008092040510000001000808005041000c00001000400702080040000200012a080000400002005400f64100050000280000340401b00100009000000010000080a7c0053e0029f0028f8002200243e0000a00045001c0c00e0600590002ca000068000380041f0050f8007a0800100002800008000e30004304020a0008400000040010003300019a000e7c0073e000100000a00012c010960000340001a0480d00054008004001500200100080000440043a000d0000688003182018c10000100080601f83083c104720412902000040680000400000800024000c430000400002081a0c000082068300000080a0c0050680282400b00c0007000438007204039220000400002026c00080080000402000000800006001c3810000a0000500206800020080100000100000c0083000383001c980810200006010000240000024000134068400342400500c000200009a03ec0000f0004104005800012000890400004011000000400006000b2008341004890003060018302102002000098000000400402025180050000000400183000c1800e0c00b06000020021401048000004000020000100000a0000500002803e8400040000410007081b4180de0c0791400183020c18001c202506013830454100800208010039a081ed0400280046000000800004000008040050000800004031048000040001300410003a8007060048800004180b08002800004200231000006800434087208000900004804d000000200a0000002008030000180204800c00c001020109100008000a00022800001000000800200000220a60800004000148080a40000805421000100000900240080110400c82106a401220800080006420032100198800d84000400015000190802c84016c20832100190800c84006c20033100010000080000440002200011000088007ac000020040001008800040000220001102308000004028000020000029010148004000580102e008001000048002401000500002a4180e40202800d004108000021002042001000341400000400202012008004800034207a0003d0000802003400002000000800004804400010000200000200000b50051a8000d40016a000fd0087a8040d401168000350001a8000dd0006e807700001b2000dd00046210271005a0002d40006a002424001a0000d400068000350001a8000d9000004005c2003c10017080828404480042000004080020400382000e1005900001000408000180000d0006c000364000080020e00004000024002012000f40006e8040a40c1ba000090163401440605850020100043c80037405f908000100188804c46000ba03000000220060040340201a0100e10207881000880210900100400a0207380039c40004000020000ca30065580194a0002002001000440002200026104130800a48030000922600020000100100a0082800000101080000400002800014000680803504000100400800004010040002800014002680000406002830c1a00609000840004200001a0000d4000280001500043200080800406004400422000080000500002800114803a1001d08005000014ba00a5d0052e80517404460000380011c0070a4038120166000b32000140000ba0105d0142e801e41001000002000030003850010a0808180020800330001988039c001ae200440000080000440008c80846400600858e040c200090520a090842c400004411072000800003ca0006014c34000800004800c20008920046900200c0000020000100000800004000601ff800001081008401f400408002001000040040020c0300300000000400002000300108080c60427004081000181000c0c0200600f201079008000c00820000220011180020c00c40006281039e10188080c5040764003b600014000ca000000200020800104000020300105c0101e008080020b020008800000401004402084000080000400000202001020088280443f540010000300800040407a0203d0101d4102008405002020200000080000400002000010360201b0100d00006c00037000290001180804004044000020000180008a00046180080000208001040033c0004d000c700012610520b01d3000ed800107000580012c0015608016c000182010c100100805480000400002000008000042011800008c4004c804364010020000080b804024000010100280809200000c00006000001000008000c40380080181000188002c403ef005e00000020000180000c0000100002000098000020000101c0020c4c00000201001000008000040000200001000fc2807e0403f0a41b0100200000100001880301007c080013d0009e8120201000801ec40009c0004e41b1880d8c40009880690103c888013d0009e8104f402d000000100140028480080080000400002040070040000000800002000014108080040100748203b4121d8000005020000180000058280005000028102000000a000050200286801401008002080208200002000802000c00489200000404100000200401001004400040000200404880000401000008080804880001000008004e0002708013c5009d29e01801240000004000081c00100d88006c4000082000e000070010010001120908900800012000000420000400010001000070c000f41007a0802b04015a200a09007800003002018000c000060000304001990004040009e00030001800000c006060000200001800080c00506002b0408180000c100060800304101820082000610023080298400000100008800200003c8001e4001e200171010058042800101a0080d00606802834008020000900004002108010020001100018800300001a0000b10003880e8380761c000800042000108400204004800040400a420001000084000080200e50407a8243d000000a0400003000000d050000a00005021000000140000a040050d00280201000840040480000400100400600090a4000008088000010008080020088002000010008211004000020200000208211000020020001c0020008004004002000088000002000290001cf001f0200f81025020030000180000c10006640404f00018000c000006003030000100000c00040600283001582040c00006080030400182000c101c1000f08000182040c10002000000400302000c0000600400d0001000182c04886000600084000102004c10000110010880882c000408002440881000080000400020d00106800c340051a0000c000070002380009c000c40006100b8c403e620010800100808c040010000880000020001100021001080000240089200001000d20400040004000424000180000200001000c3008000040000204800008000028000240000b0000030008020100020020000180041290001000100000400813004001000046101140024820060000360001b2000d88006c000360009b00000200005400340008160810080001000028001a0000a4040000200061010308141841f8100fc0801000800004010d200009018f082c784008900046900434074c50010d00b314059ca00002401012085e900030808184000c200061021000000800105001c810288a001b900491000200024900014000110004090001000081100010000094000ca00359000ec8000400003200020010128000640003201021001400020840000800044009d00002100011000140000190080cc01108000040000400004000002000050010220c42c000020000040080004480010200081000100000011000048002440005200791082e88000800010000090020140000a4000520008002040001000002200010800120800280086200100000500004800016000006001004020004004000030008252000200020000080102600800200008c2022800490400c00006c000364001b1000d80006c001360000040000a8006800102c102010000200005000340001480800004000c2020610283083f0201f81002001000008081a40001200de1046f0804120020d2020680e38a0081a011e2808f94000100020a00390205114003720092200040004920002800022000812000009004048217a4000c202061000308001840840000200010220002000012800194006b2001d90000800006400040020250000c80006402042002800041080001000088013a0000420002200028000032010198022100000800008000080000040000a0020441885800004000008010000890002040010200020000002200011000048000a400f221075100080000440000400402800200000240001100024100090010a4000e08007dc03c8205406800e88000380007d22041000c000060000c4d006268020000180007280039c000020000594402aa20104010208010000190900001000008081044020000100000808005444416100930000800001040000200510011208042020000400000800344091040020000180010044000800001000008000e100070800384001c2000f100210000184000c20081800000c0000600003000098000020400000708023c0001e2000e000078001f2080f70400006000030001180004c0f8600001000984004e2000f10011000020800062200311004000000040000200640003a0000d48007a4006520004000030000e2000710003c8001d40004200221000002000010004080860402040000200001800002400012001090004480811320009000048020020188100c0000720000c50006280080080060400048000240241200100000300000040000200310801884000020010900084800f2402802000e00146c00030002982008b2004600013200234803f188000080072400392003c9008c400018a0798003ce001e6000f300000040010a000850004280063c02ed000887004a4001802000e28093a400bda0818d00c810111a0000080a530022240041200309001a9200290021124030440183200e190068c8040200010100d0900684803c2401a320010000340801a44036200061000152400ad20180200c01027008000180000c0001a0030c0000020024c0052600f190010000181400e0a0085940041000dc4003e4002e00082a0011c4000e00087000081002608004c0008d0001902020680183400c0801411400c0002038000010004080792403e920044000020001440007200259000000c0000200001000008010e400f1c02191000010000080002000190002c30000020040000c200184b00c44007085002010018081da0000c00006240068c8034e40084000420011070000040000400001000c5000820002a90000081d440105580030200182008a0000088004400102a000800006000030000142000e101052000060000360001b00000800004010020140101e600000030118001ae000000c00007011090002000000800284000280001601a440000800004000020002100028850001e0000f00014000040000080082a0000820004100432003190000c0042820401180808000200000600003201a10008624001000144200001000008002400140500300000200001800044c001260000240021201c0a0032a801954000020040200142008b10000040080a00000800024010020006000000400d40027e00000800414000400000040100881406c1f9c4820120000880842900008001040018a0002201d19400314040440183a80c1d400300001800090800042800088050a580852c0b126005100200c0000100010205049000200020400009204091000220018090422800800007000040100208400840000080000400042000210030c101b6280218409882007080083280439402da801010000004021040588200001006180038a001c7000090006808039800202004c3000000800006010030158181f1080f88400003011018048000000800004000010000080000400002000018005ac004d60016b000b58009a0004d00b494000318001ac0070008e6b0003180818c000040002800c2000752003c0604314008080008000010001448000040000a000080000810204880600000002000030000180000c00128002940074a002e5001ac8010400004200821000420012200000200001000544017e2003f1011f800c144000040008000140000c80040a2000488004a400f26005d300010800204041240002b0001580820800a00010820000800014004f020040000a800000100000404510002000050000022000108001880005200848600004000020000900044006230000040000100000c08e20000300002000010000008000050180280040000024000c00000a0000a400053000920002a0060a80

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x3655b29d936c7762db11d87ec27605b00d7c6bc75d7ae9d73eb9b5c1adbd6beb4b59faced66eb2f593ac7d61eb0357dabdd5ceadf567aafd55ea9f547a9fd4f6a77533a97d496a3b519a8bd456a23505a7bd3ae9c34d7a67d3269834b1a50d23e91b487a40d1de8cb461a2bd14e89343fa1dd0de86742da14d08e837419a08d03e81b3ff9fecfce7d33e39efcf5e79f3c79dfcef67773b99d9cec675b3a19cfce767273919c6ce2670b3779b4cd966a734d99eccae64f32398ccc3e61330597ecbd65d72e7971cb665ab2cd962caf656f2b5957cab653f293943c9fe4ef269931c96e49b23f91ec8be44b21b90cc85641f2038fdc7ce3df1e78eec73e3931bd8d8c6ae3431998c8c6162fb17b8bbc5c62cf15f8abc51e27f131896c4a623b113884c3e61ef0ed871c36e1a30cd860c2d61530a384ac2360ff071831c1560a304181bc0b604702180bc02e00eff57f1bf85fb6fd97eabf35f86fc17ddbec5f4ef9b7cbbe4df1af857c0bdf5ef2f697aebd55ea6f517a6bd15e7ef39799bcade52f2378fbc5de1ef0577ebbddde2eef776bb95dbaed7766bb1dd8aebd759ba9dd4ae9d74cba3dd12e8173eb9e5ce2e67731b95dca6e51725b905c72e33717b89dc46e1b70cb855c22e056fbb7b5bc2dd96e8b715b76daf6ceb66db26d876beb5e5aeed736b6b595abad516a6b515a82d3b697b485a3ed1d688b40d9eecf5678b3b59d2ce166bb35599acc365cb2c5952ca564eb255922c8d643b1ed8f2c75639b1a58cac57626b10d87ec3d61cb0ad836c1960ab03d80ac035feafed7e6bed5f5af9d7c2bdb5ecaf5d79abcb5e4aefd77abbb5daae95742b9d5cbae35716b875c2ae0d6eab675acad2d68eb3959aacbd64ab1b589ac25606afd578ab8d5aead5568ab3d58aabd55baacd562aaf553aa7551aa7d53da9dd4dea6552fa96549ea49522a8fd476a3951aa8ad44aa1d509a82540ea014f8a7953b29cf4e6a71d38a9c34dfa6d53669af4d2a68532e9954c6a60d2f69714b5a58d2b294d4a5a52527e93b49ca4dd26a931491a47d236913488a435216907480a3dd1d68e5470a37d1b68d7467a31d17a8b5459a2ad13a895447a22510a87d43da1dd0ea871434a17d0ae84f423a10507e83941ba0cd052825411a06d0268093ff9ff4fee7f13f79fb4fd67e73f19f7cfa27cf3e59f0cf6a7a53cb9e3cf0a77d3b99d9ceba7593aa9d1ce6e7333969cace527273909c7ce3a7133889c2ce0e6fd3799bb4dce6df36d9b5cd9e6c93609ad4d626ad3529a8cd3e69d34b9a4cd1a68534099e4cee67333699accd26673319964cae651324991cc7a63b31b98c4c5662330b983cc1a6052fe97ccbd25e72f09764b9e5c32dc96c4b5259f2ca964cb2258d2c49614b025732b895bcad25672b1957caae5552a8953ca9254129f94dca5a52b2939484a3a515284940c9f64f727993b49d64e126f936c9aa4d126492fc96a4b125592a494e4a324f9274936499247920c8f6471231915489644121c90c484a419206900c7ee3ef1f18f6c7a23c91e08eec7663ad1d28e747263911c38df46e636b1b28d846ba3591a88d2468233f19d8cdc66232918f8c7462a3131878c245fe2f31758b6c5ae2cb1608adc5662a714d8a2450e27f13989a44ca26112d894c49624111a88c445222510f884c40a20310087d43ce1db0ec87543a21cd0e286ec3661af0d1868433e1990c9864431a18b0c3860c2f61710b785ac2d21650b085742aa14f0a384f426a131096849c23e11b08a843421210307f83e41ee0f3077839c1ba0d306783041660a504b823c11208103a81ac0c2055028811c07602d010807c03a019007801c001ffcffa7fabfbdfd0fe67f2bf8dfbefda7ebbf41f9afc87e1bef9f78fb67dabebdf5afa67d2be8df40f9c7cbbe51f26f927c8be41f1cf847c13dfdef2f777babdd1ee4f6e7b63daded4f687b2bd81eb6f597ab3d49e9ef497a1bd05e7ef3d79cbcd9e66f2e7933c89e3af177883c39e14f09783bc15e08f0177e3bdddeaef1777bbb9dd6ee8773bb99dcaee37703b71da6ed2767bb35d8eec175dbae1d6aeb37593ac5d60eaf7553a95d44e9e74cba59d24e907473a35d16e88741ba09d00e7e73c39d1cdee6a7323979caee537283931c8ce4171f38e9c70e34719b8c9c62e2f71638a1c48e1e70e386dc2ce14709383dc18e0a704381dc0ce036ffb7f1bf2df56f6379dbccde46f13785bc0ddd6ee376dbaedd26e8b73db9cdcd6e6372db86dbc6da36b9b5adac6d4b699b40d9a6ca3645b1ed886c235fdaf0d716b6b5a1ac2d5b6aab539a94d496a3b50da82d4069fb4eda74d3969c34d9a66d31695b491a3cd1c68db465a28d126883439a18d0a683b409a00cfe67db3e99f0cf6678b3c19dcced675b3a19cece667133859c0cde66d33659b0cd4667b321982cbb65c32dd96ccb2656b2a194cca36503279936c9664ab24d922c90647b239912c8363eb1e18e4c6e63531a18cac63630b1798b2c57629314189cc4c624311d88ac4261f30e586cc3361830b5852c276123081836c1a60c305d824c0d604300d7febfc5fc2fd17debea5f42f997cabe25f02f797b6bd95eb2f4979cbc75dfaef9778bb95dbaed5766baf5d72eb1754ba45ceae5d72ab945c92e35716b895c3ae15706b805bdade56eeb745b9adc56deb6a5b4ad9d6ccb645b0ad816beb5b5ad2d616aeb535a92d4569ab4c5a52d2568eb465a1acf166cb305962ca9650b255902c69630b1658a2c4161eb0d5852c19602afe57dabe15eaaf25772ba55ccae2570ab815baadb56cab555a8acf5652b2158cac45602af9576ab655a2ac555caad5562aa1548a9f54d2a6152aa91546aa2950ea8053c29d94e8a70537a9b54d8a6a53429994c8a6052fa9694b2a5852aa94d4a4a51526292d494a48523a915486a4051f28f1474a3951ba8c9462a3051728a9452a255112879438a18509a839414a06500a8013fa9fa4faa7cd3e49f04f6a7a53d09e54f0a7713aa9ce4e6272d38c9c44dea6d53649ad4d4a68533a9964c726313129814bf25e92ee9744b925c52dc9694b225792b49594aaa54d2a294e4a6a5292929464a124f126c93549924c525a92a493a49124491f48f247122e915489a44521c909483241520890348124011fa8f747b23d51e88f1477a3b51d88ea47423951c48dc46aa3511a68d1467232d1908c7462a3111848c045ea2ed16e8b645a22c915e8ad455a2a51508a6450a28113e89d44ca261128891446a22d10e88243ea1e50ea870437a1b10d286443121850be85c42c215d0a8850425a11107a83b41d20d506682c4122085038818408203100a7fd3fe1fe4fe87ef3f49f94fc87e03ef1f70fb27d73ea1f30f927c53e11efcf7a7bc3dc9ee0f6a7b13d59e94f487a13d01e70f327963c99e44f1c78d3c59e18f087823c01df4ef07753ba1dccee47713b79db0ecc7653b21d8cec075e3ae1d6ceb27573aa9d48e987453a21d08e8273e39e9cece7273639a1cc0e5872438f1c60e267103849c18e0870237e1bd8dea6f33771ba0dce6e136d9b64dac6d53681b3cd9c6ca3649b20d8c6c135e1ae0d6e6b535a1ac4d5a6aa3549aa0d486a034f9a74d3469934c1a5cd2668f3459a1cd0468033e99e8cee67533999c4cdc66d33619a0cc665e32d995cca06483231910c8263e31b98d8c6462d3141898c4862030e186cc3461930b1848c1a6073011804bfe5fb2fb97c8bda5eb2f4179cbcc5e42f01778bba5db2ec975cba85d12e59724b8e5c52e096fcb765b72d996c4b5c5ac2d51698b4a5a32d11684b3a5992cc1654b2458c2c49618b0057e2bc95d0ae256d2b4157cabc5592aa1538a945462a014e4a6652d29614a4a4c52328e9458a2250d28514149fc4f627813b09ce4e627013709b24d5267933098e4c325f12e09644b025712a494849e24c125c92648e244921890247b23c11d48e046e23611a48ca464230116c8a8453227912888844221e10d886442e214909884442020e106482a411206902080a4001ff0fe87f23f71f80fa07cc3e51f10f787b23d71eb0f547a83cf1e40f0c7843c11e00ef47703b71db0ecc75a3a91d18e8473c3981cb0e487183851c18e046f837b1bd0de46ea3731b70db46ce3611af0d6c6b03561aa0d4069e34d1a58d2068834019f0ce866c33519a0cc865e3291938c9063c31c18c8c546283131880c386163061828c1060630117e0be05e82f21788bc05d82ea1740b905be2dd16c8b545a62d21680b345922c41618afc57c2bd15d8adc56a2b41590ab85542a81528a805342941498a4451c2891440a1450828214009f84fa27913909c44dc26d13609a44c625812a894c49c24d125891c48a23d11c88d845e228113089044221e10e085441e20810288084021ff0fd07e43ee1f40f807b83d41e60f287883c01dd0ed87683b21d70ea87403901c40df86ec36c1b00d4869c34c1a30cf06743321940c706303101830c085f02f61790bb05c02d21620b005702b41590ac055c2ac1550aa05482981460a004e826c132095849c24411f08b044821a10c085041c2020fb07b03d01e60f207703b41d60ea07403901c40e106f83741b60d806a03381900c206002f81760b905b02d41680b0054028413409504a024c12208e045021c10607c03a81cc0e206d03481940c406002e81700b4054029814009e04e025012408e045021810007a03801b80d806803201680b0056029012008804202000f807403201800b005002400f005802000a000

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (13*i)) &&& 8191

private def guardWordData : ℕ := 0xa265e93289880bea25d44b289451262cc5446a8920df8a2445982890511edeb9446c05e80badeb5bd6288b6f56a2243b33d257a49087a10ec21c80b5086d08ac05980af015a02a405380a42cb943ea87c002ade61bcb847a6f2811e1bcb08ed0024004c5b5801f16d600785b680140028a1ec00a801f00288451e8ea10e7a36f46a025b78e809501260242875808af46210bc21a8433086210bb0f061dcde21bc3b7861650de15435b0eb61d0841610b3d167a2addfdbbda86450c6a1880fe80120024dde1e8a3d136ee6c379e88c03d842af439e86bd0941e283b9076a0ec41d683a9074a0e841cef4098673d0150baa170588a85a0a208399072a0e441c700f186430c741c0837d06e3cfc41a8834906837638076a10d42128415080a0fc40208041008a0f941ea83c419c833610a3cf779ecf3d985c30b7616cc2d541b2836806a2c0057f803b15fd00cd062bcf561662db585940328064f3d5e7a4213806300c5baec02f8060a0c941901476eb6c2bd85720c1003c0079418824035ea6bd610920c0615ac2b1855a0bf003c007905f42116154c2a585420bd003c007a017282b50540175414b75715e882e905aa0b2415a82a6107bcf079de8285e7730a34140a07940ea81c0028a06d40d2819157200521073cec503097f540bb74c0028827de75c024841b008e106280f6e8c2b98572b74515c9008d84ca098412ef39d04b308f6118f391845208a6e7adcf80098ae0002e2b81401a085841281e5841a07779c50085b9db73a15ae2b5856a8ad34ff0f37e01027f515a081bd037401f79ba81b1e6e307e79b481a1033a06540c0c1ed02f307940b6c1e0c9830771b24183400b860d002ec1d902d307540ac8145026307284108121e69a0464082811200d07fd60de810d83720424080f342103bccf60d8f335835a030404680b1014a0288409080c19101d701e40f79b90b72060d000480098016002edc7db8f0ab98402f3213edc017802cdc69b8b001b6e24dc453ed3cc7798af311e61b06360c48071e6127d86e18806c00aa7d74fa8004d3eb06164faa2ab4009bcc1797f0045e5f400f797adc01b83b706801d0035b82400c4f98dbf9009201140108041e5d305660ab07f9e5cb05479708a61b7b36f86de8dbd01e9a008400ef2cde58c00a400256386cc3caf60a6f2ade54bca860a4f29de52bca47946c1453dd27ba4f722a89e511ffb3ff67fe9e50978a2f14dbb41b0014680062a85b7536e90036db9db7336e5029a005855036e46dc90009b71801c01e82a7d3db0a9d15389ed5b7036df0642db79b6ec0007ffe0aadb6e00c53fee7fd8ffabffd4f66c10d824bffc7ff6db61b6ba7b24f629ec1ffd0a983fe62a5800980130026ffe5ffc0a9315222a3c54727af7fee9ea93d727ad4f589eac13db6d66daadb51b699ff1608ac1103eaa7a560840070437001700249ea13d3c1fd83f907ee0fd36cf6d9adb2db64c1f983e6ffd5ffa3ff37fe6db1db638a8c151603f5b630016002cc0f581e032183f07fb48e39bdd0024004d81b30351a9c354c00a001415122a20009801283eec0e8ff63ff1606cc0d46d08da1793cf271e4d3c9883ed07d60fa41f36d8adb11b61b6c26d82ffa400e001404f60048ff1302d1a9c004d3cb0d52003c005000f0a86150c7f80fef1fdc3fb47f64fec1fd73facdb013caa794604a9e4d3c927904f20f259e4a3c927920daed811b0226042dae9b5ca790791c2f09fefbfde7fbadadc0ed81db6d6cdad53c7001b004006cc00aa78d4f189e2d3c53fdc08400efc152019f4f129e21b5a36b37fb6f2313c3b01b4f0a9e1000fb6b26d6229ddb580103011af22c63b802000409e0d36680157faaff51e453c893f907f1de443c8714d829ac533891d14cedabdb5736ae14d0297c27e36ad60227f198073fd314cec0300103c8600360391fe91fc4790ac01e0f93c8483e107ba0f6bc82790307b1e4041eb83d507a60f441e76d4eda99b51a7794ef0da95b52001e003c007800f001e003c0079b5136a14eee9ddc52f2777003c9dd845c36a0003c007852d8a5b07f67ef01a027754ee8c01400b00150ee607f01963c7f37b2004d3b9b00483cc296800980136d3c9dc9fe73c7f78fa9dc400b00164ee0da65b4c36976d2cff340a88016002c07f03b987730ee61dcc00a9fb983c82e70fdb9fb483c6f1ed800801f6d241e6852b8961003e005400f9fb23f630781e3d41e23f5abff97fe9fac83c2bff17fdaffa3f56da3423782327f962945b461fa83f4ef1dca259fa45fec45c9fe51fa33f422f71e3a1f9c3f327e5d7f92ff14ec69d85fe38a4a14949d7c1a7034e4ebcbfc17f7afee3f2a7e54fca1f933f227e3c5b18c62002a15a57f59f8b3f147e24fc39f853f04bf997f2afe46d00bf8cfc03c723ef67de4fbb9f747f807dc8fb88a341466fefdb3aa7460684d9cdb391f704e88d9c5b38366f1460d9b5fdf2fdc3ede7db8fb61f6b3ed4d9a53a11f673ecc7d95e37bc6e83bc7d8939fa73e6cc60060fb09f5f3ebcd97cfae1f5b5f94000c373bfb60b283329fdabfb47f66fec8203091c6cb4005d39cbfb116c22d857e08e9f3eac7d520ee3c6178d2f1a1b20c1db6cae2865fd6bfac6cac23d9399b6556ca824701dc84a35f72f195e31bc62002ed94d398272f002e005dfd536516ca0f184fa641da3e8e7d18fa29f403e88beb8fa0afad78b6f16a0ec272a7f49075db273fa66c9ad931b25bfa57f48f15de2abc543e72f148f9c1f373e6c7cd4f9a3c501cb4f13cf999f323e62f1320eb41d55f48be8d37d8a0c6c8ed919b22b64310f4006000c01756c88fe8938f271d4e389c6d38d27194e309c5c14882917f42f1241ff89d97890f11db203f9f07720ee5b1fbf9e6c7cd8f5fceaf9e35d07c6d7ce886002ba0abc42326fb4e20086000c8019003200640ee270f6c78281069ebc4635ccf114f8ca70d062e95d1b1d85b26c749c2d386270b00241441b1d2f9c3e2d07520e9bf9b7f34fe65fcb3f967f30fe5de21bc4278827c25fca84840098d8dc6310c621bf23a81fca1ad7788037d8f869f0c83a30749e1f88341066d8d9b1aa5695f2420c8418bf937f24d375381a7025f1c7c21e1f3c3d3e14f0f20e83c3b43e6d8c41a0363010369bf937e028900369bf44fc8487003c7c11e1d1f033dfa7becf7b1ef437066e0d7c49eef7f22353c6a7af883ddc7bb1b16362b6c42d8a84f909f16c5208d411aaf86786b072de1c8ef6839e9be17c22f8413dc9bdc4f789ef786ef0d5fc83623839d0735b10c1cc83967b80f6f1edb16c6bdec009b61c4de40e701ce001713bc005c00b9ed73da87b544eeb61b0044008800f001578667b4e0e541c9838f0718f67c1c87862fe384ecbc303d9a7b360e39eca3d8c7b20d1c1ec53d887b04f601ebf134e27504e109d33d7c5ec04e9001e003c00780f38510003c007800c9ebc5ede7ae97b72f6d3d6efe3136ea6e34db8f0bcf59bc2c3d647ac4f57c1c5372a7aa4f533c2b176a7a50f489e8c3d167a10f441e876c187a14f429e81784efe1800c801900322690f3e9e78784c79bcf359e6a3cd27990f06c1c17848f089fc1a6cc4d969b29108a2094d929b20f2e1e593c9c7958f289e523ca2fe08d7a904d35ea4134f273c203c9a7921e0e3c1a781d0701e0cc1bf782ef055e09bc12837cf0460debc10781e9b0536035fd6bf8d7ec4dc89b8002e005c00b8017002e005c00bbc0e3c76d7e92a2001e01460064f1d1e395e9c78e1afca6bf3c6e0079afc001e6bee02d0f1b3c0d3c6c78d4f1a09b21364268d35f09b21364268dafb35f53c66f02e0de1e31837478bd7a41e2e837078b5e033c056be0d7c04d8b5f40f96d7cdaf90019003213640ec09b06be27890f101e1d3c369ae002926b7003cbd0000d8012003cd7bde011e165e7ebcf4f081e0d3c10781cf031e053c0906da0da41b53c04780c00f001e6bd69ad5af526b44d669ac800f001e006021e84d4838f10940d30eff9df23bf477d979b9af535eafdf8efaaf34209a4134ef71dec19c877a8ef48bcc7efad798ef3af3100247790ef01ddc7ef4775ceea1dd13b9cd778ee29dc377f4eff53539dbc836706c8edcaf225e4276addfb3bf53b5276a00290052132c2654ed38012002426504c98014836306c1fbbbf766baed759aeab5d46ba6d7484c7bf756b9ebc65ae735cd6b98bc5dae5b5ca6b92efc978b2f154d26bc49df80b6377de76213459d853b087608ec080134d0e9a193430016003e9a14ec000126b8a004800900124d042618ebf0d4e7ee075f06242f10189075ecebd0c483af2312026400154d02005400ab5c316c62d8cebbbbec5e1cbc34eba9d7477c8ef9ddf335c07eda99b9fb635bf6b7825f1adcbf694cee99d8010097b11180060eb51d696b70759ceb2af085e0eef90eb19d5f77c47559df03be17ec425b04b5a66c4cd6fd8421f9d513aa07538ea6bf604cd0259d3339d4c7ec106b4ea51d453a86bc05defc1ac5dfd06ae0d53f5c7eb62081fad3f587eb2d6adad53bd93a6ebbe8e989d2e3a56ef60cf59d285dee7499debc1a93a427480e901d1f5dead689ad106046b46254977a1d1c3a32745ddeabbd4834cef4dde92ef35de4bbc57780bdd4ca2994400a8015002a0055de8aeef5dda743ce871d0b3a147425de70fdf1f162ed0e82bbcd3a0673ece7d1cf37796bbad7753bca6b3831884a4b59b6b3473a1de41cec778e2d8c5b18b6316c6004c0098013002673a0e739ce639c4ef10e709ce05dc07351de0bf51173c5148e688b9e5dbe73320d2b58e6b1afd3ddde358a6b12fd3931d2ed65daabb51769aed2104098e531c001e002a731dddd3bb8776d0691dd89cbf397c72e8e5b9cb6396a72d0e598920123ed501aa0001e003c03f5abebf46396472b8e563bad3946eeb0e40aebd5d78baed75d1c9d7754eea5316a62d12342469318b57a7750ee9c48e013a4c6098bc48dbf454c5c7268e4b8fd3392cfd105e60bcc166e2f306139c9139206d24e468d673916bae4e441c8417123e2ce418b63390cfd0c5b08bdf1714bade0d09be66af271bc00980130026243c487919d0ed8004c0098013002624384870733121871f4e3dbba537d471e0e3b2eb138e6ee8cb1a1c7138d671a9fa0aeab116812e84841c697742718ce30bb9f38b8988a0cfc19e5d44d5c130fa61e4c3a23f047dc19e5d427168e2c9c5738a8ee69dccae97389eee58e241c453888d5addc93b94833aee44e203b8e7718ee10e1e3b8b4c1cba317459c3b3874ba28e1c9c38386870dddc48b9f173e68b06763b87386870c57441c305d0e70b8e16bf3e385870addc09358384e7098e121c1f5cfa7058e0c9c183828702ce091c11381c7034e051c08380e701573aa6005ce8b9cce0208cf38006ffcdff1bfd7e7b066ddbf9bfa5cd8fcf03b6ae6b03ba1a94dfbae6a37e6edf8dc11bf25cd26faddbebb7a76f82d11dbdbf3a4bec97d4070a5f34be86fa46a01be734f10665aaab5547e72edddaa8b5507e7097a972f2e5d5cb8b96d72d25e74bcc1e1400a001537c46f7ddbb3b7376e2b94e0cc2e507e6cedc172741975c9afcd40a225db6a9497692ec3f3437aa37d97251bd437a46f497229bcf378a6f157221bcc1aa6354d2ebae415c80004c009b547061cd518de51bc737886f08de01bbf5c6ab8d045e08bb0038007007eb5406a80d4fdf981bbe3776edb8ddd1a2b376c6eccdd93b6b375efcb9717ae2e83266e81db41b9c372a6e50dc99b927e590648dc7bb665c3e6e24dc4808e4b9622b4456808e056ad4c8dc41b875c4aed94dc11b80195eb88c5a23b6176c6ed81f953b6201c297212e3a33076c06dd4dba3b5f36de6db8007b52e36da6da8db42e1c36c86d9170d3f2876b83fc970c836d36c46d8570c3b5b36ba6d6cdaa9b5476aeed648233b585c28b84c5b08b6142aa0abc157801800300389dab1b5176aa6d28da49b48368a6d10004bb523680fc95f92bf200036fc7df8f3f1d7e38004df8d80130026004c009bf1a7e32fc61f8b9b376a4ed499a92b5240026d48da9135217e2ad481a8fbf1416c63120444888817b82f71a8f0887110c22144423f133664b82d7052e09769ced31da4bb46768aed11da1bb420026004c009a5aa002696a400f001f003013ac00c878200300061a8d025f6a3296a1a8c35176a2cfc45f8835156a28d449f87b5137e1cecfdd9f2e045c06fc352d1a5a54b4895344289b2436466c88d90bf0c6a22d441a87350f7e16fc29f84bf08002a004c00f001f36406c7cd8f4190831f06360c72e025c02b8012d125a14b40967d2cf259d4b36967009c838910de1f243001b195bfe6c616ff3b36362efc15f7f3b337e08ecc52cb886a4b2cd404433adfa3628b7dcd893b365beeb7d9d999b0a360a6c0cd811b018314b7ca0c5adf18310d3e9a7cb4f7002c0389a7c34f836010628d7e1af835ef0618d7a41875be0b7bd2c73b304b1a9631a79b4f269e06bce0c28d361a6c0044d791aed35daecbcb1a1af04b10961df7c25864b0a96112c1a5824b0096052c03b2d18c4214440f80174afe0c4042a085309d621483c13ef77dec0ee41dcb4ea7dead3a5a743ef45bd26ba0d73ade80030006042480124af695e92bc8012003e1b9000c00180f04057442382af4abc21192bc08450032006400c8019108895dda7388431a7aecb0d733b2b35ca95d418ba5744ae216c9a7325724ae600492b9078269ccb79e0c241827de2fbc1f77beec7dd8fbb9f76bb297650ec9cd6684840098d389a720c62002e0049a718015033a0054c7a0ea07dd66b5dd930d9835ac6b560bfc180764a20d0419b4df69bc95a56ee08321062fba9f74b4dd4ace95996eb1acc7648ec8cd673b2282fcec85123b4dc0838d36c412a5604abe1f5400f00171048208c4111aca76406b20d611abd35706ad0d581ab05ba46ab9f730ede1dbcb740d56c17d82f8ec75d8e0818102e1d0c00b8017002e005c11a1aa8354d05ee0bd2dcc7db8ec61d8b9aa482f26a84d4f9a97353b05da0ba34c8698eec50d4c34c66988d30da6108070020ec4c00800105b92b720d4a9a947620ec39f6b9a9335246a44d461a8b3514fb59f6ab4b76966004c00ab4b64aa0fb51a5a00120024007dd851a8976106a1cd379a8535066a04d3d9a7934fe69f4d3e00134a74004c00a8017003e0064d3b1a7534de69b4d3699fe34e6d2c4cfe8bbf34d869acd331a4834c305c4d2e1a5934ac1fa83f487e80fce1f980098012002e007000abed17da0ec19d81416f760b05b60b6416a7d9afb2e0b4bb0382d1059e0b334a6694ad291a51a5466944951400b8017002e005c00b8017002efb31d812da9347cb69dd80ada66942b6912a1ada3003ed28000f87d5693e02d1d7fbb0075fe68ecd1d07d00fa01ee92a1349e0fa01f403dd349c693ad270d1cbafd346f0595d7d1a3375f0b660d18416375ee68b9d7b3495692a1f31a4cb4980f96d25c00c80190f941f243e4349634486884d103af3475201491d4801f5b260078009001f6928ebc8d0d2d925b20684cd069a0c3416682a0b0c15f82c0ebc1d78801f003eb635a4807be003e007c00f87be0f7e005400f801982bc6820d0399fa340467f96c519fb33f6fb28cfead882ab855703db07b569181ecd6c3ad865b0867d96c12d8082bb05716bebec27d82fb01f5f87a14a5ed21c00a87a80f52faf43d1190175dc67d0cf98b41690c004c0098fe4233a004da42819d033ad211a42001c00c6b5e16be3ebb6906b5ed6bd34826902fae0cf719ed33d8b5e16bbc15b75d69499d7519ea6900d1fda3f347d0f2afae20ac415933c6678929187894a4494840093479002ad1e1a3b801400380e75f5d039d33c22f3129034750026005000e001268ec007d28fc15875d06758a2999d575ce6741f5c3ae475c6eb89d6f19c6338a6710ce199c175af0551d6b415282a61a15f58b46d4a2a1dd83bb3eb30892fac5d6a2d665acab5916b1ad605ac4b58403c346b75a6040026307750ee8d1a9d6900120026005800b87730a8a66c4cd7bad1335aeb40cd13acf33366634ccc9989330465f9d663acb7594eb25d643ac6758efab9f56beac68c6faadf553ea968c4d1856a72d4d5a98005127aa4f449e693c800a24ef49dc1d6c5a0a4ed0eb6d17da2f0753058cd175a2e07535a94eb15d622d485a8eeb00cab995332a06538ca53abc7570eaee0a63ab949be937926e055b002a936d26d87400522eae0ca33ea81c0a3814ca42d383278b4d9d5b1937326cb4d4c9aad3232586480c95192932506499d59192568a6d139a2907260028005000a001468a2d14039887310028b4b5d57991b5a54b4a0c8c3aad7558eaadd552d240b9cd105a20343f687c05bc38ba4d449a69349f513ea1001e933d69199178296eaa0c812d1f31ee63ccc7618e631c4d0eda1d343968706371a1bb4356866d0c400cbaa27542ea81f4f3e9d7d36fa7037706fb0df01be80073e9b319c6339f4d3a9f753a6369d4d18d775303cb0c6b2d105a1ed0acc67000e68566334c66ad0d5a18ea51d493a9102040301a143427684c1b8c37134251fc6ea41d460e4c497292e16842d07751e92dc10c00de49540055f4b8bbf177e63206318bbf751cea346c03a8c7516631d6832d05496ab4105c52d034966005400a8015002aea296812d007510ea1567f2cfd7d1efa3dd43acfc59f6ea19252a4a50db292b925718b2316ce9fdd4298ac316a62d0c592cf959f062b0c4718ae31566234c533a84750492ad6792cf10d9e92a800a801531463af0c503a7f74fc6258c4d8bb43132e9f5677189259d705196752ce974f6b39d672139f30f461e4c3c18721972e9e4647ba78828b0511f443e8730d0e9d9a06340b6814d021a04b4087d0a619cc33119d492692488d086b349229241a0386b20d621ac0357be8445fe1a2035700220a8a3b788c00ede2300618d66e2cde0d5a1ab0c31185e74eab35166b185c68069235246248b6804187830e80160b809228c2cba7430b06158c2a985474d8cffd9ff24880d3a1a75f403e7f7cfcc6e98dd3a690d321a651f7b3fd6372c6e524306960d2c01cd9fe31b97cfab33d667001f003e007cc29184c74d060f8bf42ccb74cee999d32ba615990e979d31ba62490001245b1a47f67ee60d123f042400261a299fb001374c260c45f63a5d304e6098c119822303e6078c0e981b30326060c0b981574b4e964c091811828491e123b86780cee2da85b52cbd0cec19d400e001600280050084980a300c6010bf22cb830046004c0017ff59605ff8bfe97ed74a8b2d1d2b17f42fe65fc8bf8c1411688b2c43348c480cd10500333801300261548009801448e80058bf417e72fc85f88bee3a5174a091bcbeb3a4f749ee93869a97d42fa6f9e9d26ba4c67ca5f38be597c62f8a5f0d9f0ba4a748ee909d2033df67bcb28164f94272f70f9e1f3b246248c091742df86417ce8cf6d9ed919c593ab270bdb15db2f68b26d64dbe730c7418e59eca4582f665eacbd917a0747a37acbd715ce2f585728ae42c982b8ef9c1098a3f148ac5718bd580092f545e99d1d17a500125e70bcd95b12f305e599c40b4016c65e545b195a5746c5e2cbc43e6f827d04f4bc297842f005dfdf36ac8e2efae8cdd18977b4896b23400e059500440070bbd17702ed65da0bb217645910b218bae975d2eb45d5cbaa910d221a3328ba4ba2f4888910cba41748002491099e5838e00e6186830c33ca6794e8b8ba6174a2e88511006e17422e825d0008806150c28184c009801c002c006400c00122e7e5ce8b9a17322e5a5ca0b931722745a5c6d63d97152e26b1d4b882c722e1e5c30b853a2a58d85bf4b7b16eb2dc65b71d1316c72d8e5b58b6ab3c04864cefd218c13b485ccef921633bd4856cef1215413a827104da09aba1d6772cee1f313e61676ee86df2fbe5e676cf974b5b96b52d645ac0b5696ac67665aac009955b2ab2555caa9154d2a965524aa4154657d6afa4aa12aa358ae018d1e0055c049415c4a9d15372a6854cc9c3138657c054c85a20b4457bc54b5cec15212a40547d1dc23ba73accda19b3b3667c8ef91809e2bdc2a365468b5516a82d4c5a94b50969d2d345a5cb3fb3b0742b04c9d09968b2d105a1cb4296832d02005000e24150bd817ac00a001c675259f0b3d95fa2ce8904d9d32412742104bc2f133a5482290419d2001358a4010800980130026005c00900130026ce8cb37166c167304b96283a0f2cc64198b3116602cbc5974b2d965a0bb4ce8474403202cb2004d9d003ba002e14b8b2b96562c98591cb212c492c7858ee09596302c5c58a4b1296212c3c586cafe96192c2e5858b0a96142c245840b07160d2c16582920396087418b0e8b0396062c0a067520280150b9e90199cc85d000fe580e09315e82bfe2cf0aff15f52be857c4af795ee7410cd7459b8b6b2bd857a608915e8740ee8159c9b3925854b0a0a1395e07caef9551ff23fb47f016fc2df3e53671ece3d613ac2623385774aed95d8584ab0942dc05b77ca4ce351f995d72b8a5758adcba002ba65740ae715cb2b94572161115c77c9e84c51f8a3f02b8c5714004800d2b88e7f8ade94482b6a56d0ad895b02b5cce205a015ad16c62d8cad2b9fa2b405675f274120823e5668acc95952b28f93160c159273ee563cac7158e670200702ca802200385634ac3ac145826b0456078ea058183a7cac1b9f2581055d5cf7b9ec73d2e79dcf2b9e473c4e785cf0411e47aacdd51ea3374823a8f451e7b373479ccdc99b8a3cd73ba32bc6578caf2ab65564aab95522a9a552caa495482a8cafad5f495424782aa8d5f295412a8054fca9d15372a6854cc9c3138657c054c85a20b4457bc54b5cec15212a40547d1dc23ba73accda19b3b3667c8ef91809e2bdc2a365468a8c95172a2a5450a8915102a1c5434a85be417c800ee800e0014002e131800e0014002e00582b4150a2a10541a08e15042a045400a7c94f129df0464a68b36029c8f8fc2b08014003000602b02bd20028006000a00140497045d5e72bcd1682538ca7094dd73aa5364a6b39d366ba2d1059a14d4299c53355e3944a2998f8eca6514c929902da8a6214bf297c52e8a5cc1165780e740a5a14b3296052b8a5694ac295452a4a5394a6057acd68a51820a294a004d9ac83ba00380618a50949b292c523ca461488290e519ca41948128fc51e4a3c147528e90448a3914717398e72ca3823a528de51b8a36946c002a0c9c00981fc0026004c009801328c85184a2e39c966a42cd05b5945a28b1043ca2b944f289c4bc8a26944c738e512dce339c4669e4ecc9d993b32884006000c00140036006ca1f943a7382aead5d69434286835386a9001b0036005000c0018286650bdcdf942c277c4edc9deb98f7324e6460854109003c00809d913b17c54e62c67204fc09fa004c00b00120026004c00594242840e6f5cde141c2834e6ec9cbb9827302e6015c1236046e48dc5996b32c665613a1cbfb97e820d0411cbcb97882050405cbab9747c3ef879f0eb3296650f871cb9b97272e2e5c11b6a36c46d68da800933236644cc85990139272dce5bd5bca36846cecc7c01004de09ba136c010396e27204e389c6b96d46c08d80029001609b6005598e938b27144e249c4138372cae5a5cb3c0ff81fd03f607e396646ca8d911b1a362662ecc591b084d906d00c6c0ec04d809b0135dcb2937b8218f855f193e316692cd21f0cbe307368e6c9cd339b0735ce6b0a00be157354e6a5cd439a71c0a381470239a6573e4ff5cd1ab9c7344ae69cd0b99f57328e4d1c9051b6686cd091c8801747208e3d1c70e6b1cd62f7059b8b6318902dc06240b370026ae60082011a0a34046807e027700268e34990931e72664c7098d3e102630e4e1c9bb936726a4c4c988931026164c1dc99930225fe4bf097c12f525e44bc097712ec72604ba49a6133c2692e515ca1ab5b7282e501c9fb93d6606ad6607c3e116604cc0598004ba65fecbf899e133b26744ce499a393a26624cc0997932e72722cec99440f7178a4c8dc9740f625caad11c96b92c254aad01c9539297250e491c93849707e68d011a0a340070c11540840496002a037096512c625884b0095eb926566e2f6095d12b825684ac495712ad2556e49460912a81818301c9528bed17da30009520bed72484a8c950929f17ec4a6894c129756584a349451287250c4a1607a2b27564a4a01592127f001849f493e000a24ea00249370009723ce474932be0e7232ac70005126400120024930125f722e497871e391424aee6789fc924b00040024000800973380008004b99b00020025ccd13e57332e66000100097c588e191c1b9970a2a000800493de27b84f6c001399627b000049ea000100124f3c000800927964f289e49232245800089e3800127864884004921e2436e65090c121600044ef89db93bd731ee649cc8c10a8212007801013b22762f8a9cc58ce409f813f400980160024004c009800b27564e95cc33985273a4e6dcc213977304e605cc02b8246c08dc91b8b32d6658ccac274397f72fd041a082397972f1040a080b97572e8f87df0f3e1d6652cca1f0e397372e4e5c5cb8236d46d88dad1b500126646cc89990b3202724e5b9cb7ab7946d08d9d98f802009bc137426d802072dc4e409c7138d72da8d811b00052002c136c00ab31d27164e289c493882706e595cb4b96781ff03fa07ec0fc72cc8d951b2236346c4cc5d98b236109b20da018d81d809b0136026bb96526f703e5f0abe1b7c34cc49988be197c30e571cad394e72b0e559caa13587c2ae549ca8b950729e3ce879d1356729cad949a9394756c4e52d5b0394a7290ad7d1aa23530982cc25984235200388d451a8234f1cd639ac5ee0b3416c631205b68c481668004d45b0013002a005000a801c0036004c00a934c26784d25ca2b94356b6e505ca0393f727acc0d5acc0f87c22cc09980b3000974cbfd97f133c26764ce899c933472744cc4998132f265ce4e459d932881ee2f149919321263ce4cc98e131a7c204c61c9c3937726ce4d4989931126204c2c983b93326044bfc97e12f825ea4bc897812ee25d8e4c0974b92e81ec4b955a2392d72584a955a0392a7252e4a1c923927092e0fcd1a0234146800e1822a8108092c005406e12ca258c4b1096012bd724cacdc5ec12ba25704ad095892ae255a4aadc928c122550303060392a517da2fb460012a417dae49095192a1253e2fd894d1298252eacb0946928a250e4a18942c0f4564eac949402b2424fe003093e927c001449d4004926e0012e479c8e92657c1ce46558e000a24c80024004926024bee45c92f0e3c7228495dc89925524960008004800200120004004b91100020025c88390f721c490c00100097c188cad194b90c08fe0008004923e24760008671b90b246e0004919122c000448a800092262442002490f121b7212486090b000265a8cb4df0532d0463c8c75f02be047c06cb3d9673e02462c8c5118b23144624004d187a30d2422ac185e0ab057c02f80207932c97bfef7f9efe3dfa46008c01efc001608c2118196332c4720ee41490312032402480117ca2f845eee40dc8122f60806015117aa2f445e68bc88ffb90172008bbd17732c145dacb0195fb2be7be4caf195dbdf181e2110dc7f22ea55e6abca0780013656e11200da32b67bde47e48fc40ef23ec47d517280160030cac800b044023e847c5c7d2aee55d647a88f411dd23ac474c8e92ae3239cab7d56eaadb238e47188e2119d238447048df11ba236646b88d711ac235446a48d3c0ee234a46908d1b8f42340467c8cdaacb232646408c7918a7bd84611562aac322fcaae555fb8f222f245e08ba917371deaad1559c0ed1a98103c20732a40036aac9558c0ec22deaac1557b2a222da102020432a16540101c8b6116b22ca45908b02aab22b045548a9115122a045108a11140227c44f089d40e781cd03941dd22c75544aa85550112c7bb6aa7d54f2a9c553a0fb01f583ea07d2004c895912a22530392071c0e181c48b11161b2984584e3b594ba2c1457e8af994b01c106c48af41f283e4223c447088d111771d4443c88738e671cae391eec38e371c4e385c703dd77bac44255480d3c551e441954700186518007019100440030053800e001281c0e37dc6f110371bae3705b1b8db456c8ad4009a2b421fc43f487d38da456443e1942a2b145600f4487a10f421e62efc5dfaa845508aa151570e611cc20f281e480190032006487890f021dc43a487390e521c8438d540aa7f21c0437953eaa7c454e4369940a2a6454a083c1dd10d921aee35086910d02186430086090bf64fa8a89c68a29f719e2ce085e109c217242cc85790ae2156e338852909e719a4285c66327318ee006463b8e611cc2425c8499092211ea9cc843aa6d54e2a9c084240dd81b8c9c9938839d7ba0a9bd537108221020e6c1cd8017002ea9b083e105720de41a4833906520c64181534aa6820b4416c82b905120a0413dc5faa6654ca41388270386070c006000c3dcf81b4c96d531bdca64b2f72192c32577b8ef71800ab25664a4c955ee2a28145000065929103d2094412482438ba7172e2e01ba0261716ee2d9c5ab24d649889f0009b24b2084e2d1c590f8d81ad035606a38b006e00bd9922a27b002e004c00980176488c911921823c0030f70d13d227954c089dd52f324206d289d9920bdbe06be008001022760028005552e227506c689d00160015002a005552daa5a54b2a96152baa5644e089bd138226f06c20d8419d0017002c004c0090b9c1672005c00b00130024005c00b103681a5034552940cf819ce2bdedbbdb67b6aa941526aa4f549ce2b5526801405a60ac41aa801300240d52066902e205a40ac81540cb205240a0813a26944d0f6c991a834d44caf6c5ed8226406900055919034b0048c8ad91880160694898d918033e0692c8bc1a403470040c8b9916bdaf20123fa8811102102dc0079ed6801c0678407d1310fea00240d0c00922618194407480e2a4671544056064b8a8715303219143227644c0ce800e3225003ca8fdc53aa3d7b5200786242a3b714c4048808100e201a402c80538a554644018191832e44b6a8c1c51aa2e002c005c089b22244b4c885c50900520023ff87fd8ff97140e27c7f88fee1fdae275c4e0feb06460c79ed1b21c6432e26800b00176436f68990d3da11fcee265c4c0fe61fca8959c4a3896712ac86190bb2167b3ef679ece8fe35438a86c18b0c620204894d90a031502dc0c50189b21364243f807ef8fde1a9e37d87ee3d9b002c005d1290fdb06180c2c18503096422005c009814444a200540e18fda542aa8507ec0fd77126c835ecd030444a0f6641813d980136c83d907030154203f51507aa0e1fa4893c009a24f541805e000982bb002c00700f5819d1f8f030c7dfc0c1818102fc7e4c0bb7b280bddec9bd9205b8f645ec83d8f7b1cf63417b02f56418004c7e38fc61f8a3f0a05e0fbe1f763ee205f0fb71f6c3ed07d829ff817a3e9c7c629fd81783e807cec0bb0010a7e45e6b892712302e605c316f1f0ac8187c2320564080b49ec402d053e4a7c46c9bd86059a89086310042178a2d4dec28f831670e23c7c140b6711c0b2c15e3201059502d590040b405920b1dec202c50586f60dec13d8181663dfc7bb0f751ee83dcc7b88f7017943dc9ebf014b002800707b700040006000c00180037afb02c1ebcb1fa0006c7e511a2233446488c58fc0004815ee215c4238830006001000238827102e1fd8f73d7563dac7b111300041ec8e1f58f431e763ccc7958f280157ae8f5cc002222244448884146001200260a558f20004002a3d78001a21c443a000c00e001c051e0a3814682811ebaa7587ac8f581eb702a110d028a70f6c785c3d000363c00a218ef82867ae4c7700018f5417403d485cfbd7117082e107a8800400060010001b87970f0e1dc0023d707adec7518e9a2104420055800a0017002c004c071001504b600545a20b44002400480020f4d1e98000c7a50f490008e1c87a3b8711e8a00107a08f4070dc3cf479d80041e723ca079aa9c55388a70dc34800463a0c745103800404da09b1eb70015814b0291c32b86470c6c72910021fe43f8c7207908f1f1e3ca6ed8e1b1c25370c7018dfb1be637ac6f18dd800370c4c6e012e014b002e096c003825b04b600480008f1b0002f5b00018018002800600090f1a1e283c487888f101e1c3c350fca9ad43f003d812821f7002ec6d07860f081e0c3c154d540a281430281c2fb85e00280051481024e0030006008480151e003bec7758ef570ba3bcc0028ef01dcc3b9604d0ee1533a3b814ce299b812f0261c2ca1f070b0f5a18d4801500380054009801c002c00710f7b85619ce363c6b30edf16803b785a021ed43d8005d0f581fd003803f400b001670a902586b28edb1cb43b5c76b38531932e1486130ed11d543b387658ec81d8a3b0c59c80160028005800b001c002800707613850709ce10dc26384a7093024e04938480452e11dc2329935324c68411331a0633e0054111b19e1d4ee1087530ea01d4a3a8deb08e9f1d443a5074f0e93811e32647470e851d0039ee0468e765304a630001a98a5310a619c1ec08b1cb2395c7298e4a1caa394c003383b1c8a00194c129801c6d02294bfbd5e7abac6498c8bd5c52eec63d8c7318d631807f40fe318b439c87340fd001a52ea38c47178e2d1c5238987120e211c3e387470d0e181c2e8721c1aa1c702ba006800d21c6630c87180f1001e438a87110e18d7e17c2364c6a980151c2438454b6296b1c2036845ee801652d407740ee8016002c006c00e01dc1c1e38387060e098112380870040877068a5906fa8df46300c5fdeac317e002af55deab383162fae0be042c08462f8c5ed8bd3d5362f286e18bc31771be637c86f83176166837b86f68de91bd0f5486f38d4e1a9ca5806f20de01bbc376c6ec8dd88106a55c6eb29541baa37386e40dc61b88370a0410dbd529236f06dd0db71b6c36c5c148daa810036794a20d8d1b1436186c1b827704a35dc6bab8237044a4fe03e407b43448685ea73d4d030ac59d8b431670308c59949f018362ca00580c10015002ce085c0f8d701adaa4f46b58d6a52783538009817f703c86710cf001302ea05f40be0018021405d58b1c07a1ad035906b08d5f1abd01e46ae8d5c1ab6a4e06aab816702ae051c09bd4980f0c585ea431607a8ef515ea1bd427a80f4f9c092930431c86398aeb15a003c00780ad015e62b8e0486a83d3d62b6c56d8ad38111a9635286a38d461a8ae03a03bc0767018e0286a13808700ee019c02b80462a8c54c5c52186430a86190c2815602aa00506a00d3e700634f469e0bb4700034e000200040006000c0018003000701cd8a7bd3c7a768608001c072629ac5318a5b14a0006c525491b7ff524434ac001a921524085f809f291e000685f409e813b003801405ce001317ba004c00980120026005c00980130008dfe9bff00031a48dff5bfe0d1f0006347148b29156ff6c514099012f026285e548a0b340006a44c68c8d18000632654890d161a26000c64c00036ff4dfe46828d031a04dfc4680b7f76fea33f1bfa314116e0dfc808e800342e285c18a00016627e0011bf78cf219dea42d4848ce319d0334066f0cdd6fd4336148329057a74df9dbf30b63520033406640003198c000c6608003197b01c065a00046fb8df6865580046fb2df4dbebb7d6192e00110ad215942b0855c07700040126005800b00f5002c0011bea8ca3193a0011be98b530008325464a37d2192032346408c8080dd01b60358c787a6301a6034406780cd01960320c767a72f4e1e9bbd367a68f4cc0633d3151caa3914700c7151c631be031a8e018da2cd06360c6918ca3190630b12b0036005005700ad003602b1be80c5851b4df31be58c4c51b2c49d09fb126427c027546aa13c7a5af4b1e95b1220130f4a909c0c47188630fc61e4062186c30d06188c2f185430946110c1e1836306060ab7c9182430446060c0718042fb45f68c0017fc2fb5be40bfc17f42fe05fb000317d6a2f85ed8be417ac2f558898bd017a42f445e5b7c417922ef85de0bbb51762eb45d48ba617442e805ccbd296f80defdbdf4060000200045c90001171c2e31458a8af17102e1c5c30002000200045c2b10a5154a2a400d804217042df45bb8b76000400085b928a416de00085b70b6916c000045af8b5916aa00085a90b5116a02d345a58b490006dee05a38001423c847400100290050005800b0001

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (15*i)) &&& 32767

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 32767) ||| (unpackChildren k (bits >>> 15) <<< 20)

private def growthGroup0Data : ℕ := 0x168410a4691c469964490c471e0549945394c5418e6

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (10*i)) &&& 1023

private def growthGroup1Data : ℕ := 0x71250a1bd6563630a3a72

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x37b2731bd7b9800824a80a147801f639088414842d7316526988a592c55cb26007de8002ae408a57c800a3e81491ee0032fa05247b008db640825b212a2c8895174400c96222a9f1114af8801f2c46313a620d8910f3c48801224400ca5600794c1a99150b0d5446a62562afd531578a9801e62d423a5ca1212b508e96002093000dc98006e2c00412700208b800fc5c46848e156a97119c53941aa5d00bd8e15fb17001553057ab1c00554e15eee610196a400fb64008131002b170020228009a9c06fcd310de6990198a85e34562f1a4b003699001e4ac00f2d229b653003339001e9380104660078890a049708d742940649400512c6e84c737427301a81a240664a0026c480204b07f52645e3dcb2f1ec58ad463856a398dce58e4feeb4b73873000dbd09fe5693202e49901624c8092639a9930032c700126244233a600649105a6c985d3748112b24411d49158a6a001b6245619a8006dc90032e40abf5cc55fa263a61cc1578898abc5cc5b5b1c39a8d316d73700156387352661e716f0028ea001f53800f21c1e71ee002ae480157a400fc90007c8a0036e9801f4a85b5be42cd1d216c6f900155b800aade15dd6e0aeeb7b6fd73c00ab9e2f3df2003d0580205b800acd61469d00052e84001a2db70d160081f10040b4801b5c45c1c5e005c891706e9801c4ac00aa142a49121783378a904485e0cdc2e7112166a89001635130a3e29e922f003d1400b67c440945e2dc1d0002487801c4cc00a1682f762f17a8f88df68a800fad2005d2b002c9584fc82827e4940fe62a07f33506278a8313cd406ce4b14e9150a749a800b36200808914e28500204ac537a14006d69003cb990195a46a7ca0353e1214d2b4801e9a400b4523538b31170958bbf44c52fbd6297dcb1680a80750350010326005a2b003c9501e79d00f3d2600788a105b450016a200094d41e71690038858d4e7cc00dbd42949f3003749801c52c59bae204c1280260849f985b4fcb298ff1a270796ea3fc674c00f1a8004c902f607980223ac521b5e50da271482e900183bc51fb60557e27147ae900183c00114d4008a6c003ca685a694c00c5267dcd6d0045098c4d5b5b3a526037293144ab680227b42c1d260c0ccd0606a68b403cca1b28e0089af2abea380135b402b40e00720700e0f396ba79c00b3ce0054ed0044f903ff3cc00d9e20055cc17b0c89f5574c009b220060b1189b36801e2c400b968006cd407fa9a001733400db62006092003c3509d924c00b29a2838d31adc6681463346b729a0078ac1cd689904d548826b24006ccd002ad5801532c4022587712321b4259904d7b000ca543a50b30032aa001224c735be600650b1a98c5001b4a800b9540049ab1a9d390e9894c00d9d4005c946c50d8b6276c400f41e00563200244a001e74400f3e237958a1becc50252330f70a9839a9f31d28e9801359c8269d82db4ee002a4705785384efb1c0079874de2e897b059c826be43a7d4c1d3ed8904d628826ba437d9b1003d3917b081c00cc940065ea2f60c501a28c80d1426068a330345090e9f4c400cc2641351100270600195a84b3422006daa002a6600156286fb3222d11530038c5001662800bbd8353113003cb8104d5a8826ad8006d510036c882966484dbaa4006d8f0036c98e614cc826b2241355100331500127a800f35839854c1a9e8802ab2a8735a9835398a209a5500165d06a722600666a002cb600175a885a2980064aa3bb1190bd724800929c0308923b96b51dca6a82262d409ddaa002aa7801b5bc5b1b240078d21bcab70de563800a2d400518a00286a05a474c5b0c980f85d4002c9500188b40101a01691d23b0d39190152001019800598d7ee2b9086e5c84371a8007d3100250480127a46cfc14367de81b3ef5002062933aa900065aa0c64c686326b059bb24005e1406e64902eb24859bb642cdc921b3f0419019a000bbe869c212003f2500155a06cfc94367e6a35a9099d4b341ad819ed6c4d000264990473300103e62f752f208e84802035000c41200813300385a001f5c80103d0007e0d0040f480202c4010164007de905b899801f5c400f2e2005e480040a480124bc00e21246010f003c8791804440102a60061e90040b980167a400cc120065f20426c9001482400e4122cd1cf2012d485772c801029000810a0048a4001c2cc00fc120081d400405a00208a400fa5e005928002ee500148c87f64600051c9398aa789306a800b41473114f003d08801e34400f4e20054d103e0e401f07a0e5db9472edea020ce401067a0e5c39472e1ea114b3902567b9abf522fd1e91003c44001634c00c2e20e750d003049801934400bc5a006091002a6680195c800c95e1048cd16d467010284c5b519e110893121a4981768bc0b71266b50931bca4819cf2cc00fcde236132120ad98e6a6c447d1a62394d3003e5911a16c40094d0467533003e89801f33842a25821518a0028c4001f83047b9a6007e0f002f0600636284799665571a8166f0900192ccc8099e006648003c86001f4d000f368007d8a004087801c920473be6007e112ab869001c620009418006531003298001e6245a01220080ce0028f4001c530e1512600813011b3098e947b00103a6008189167b38001793c00cbd2411de90032c508d06cc59c2dc4069a9208e570c626cc5b51243c7092002a89862043800a25400712a002a95001322800a2e007c10e03e0a7010643808329c068a72117aa4001e921aa0ce2fcc6711084a4001f42800f29000522d0039168018438009b90004e68003ef700142cc6cf96422b9ca002a5708aca4800e2de0079321152a4001ea2000e414354d0a0026850d9f52000a1a60050b10084498b384c45b09660109521713268b899b45b1b26005df216d4c680e14c81c5b58004db40026ca089472c00fbd6004d53003ea9801844c00caa6006128003d35801b72800c99a007e6b0036e40d4c728bc7b9035b9ca2ab8e40d6e734aae39800490c209ad5087a4506cfc90367e4c104d250826934d93ae63c71d3003c550d6e2cc6cfba63531aa003e66801e4b0bc7b10007952003c69801f44800ca660079b2003e99801834c2bfae4006d4c7dfb36801453000b4d8fbf26d10cae90e615b000cba60058921d3e6900b37d00093960059720036b600e194c00cc2400663200a889815f94c5a0324006250003f28001925000fb900079cd003ee60d6e6a800c1285571122ab8c9081f5c800f3500054aa00249a001e2b400a95a0049c80024e6001923000f99406792c003d341ae27b400991846009335b6f6955c7b000c4280065280032b9801c4a074a1260065e8003287801fa305efc9a2f7e6d046d2682369b400cd10007d140f38e7801322000942620a97308e6f9801c43000929a0064ca1b3ec4104d4b000f1280079280026d5001343000a928557188003e460017220009354004d2c0d9c691aa9348209b5e104db0002ac9001934c0091a60070b0002b48801c23c40735e2039b01706a5880b5bc405ae02f7d4d002a85801875000db681ec2930036ea001724400da966a59310d9c9883ff9c86cfa26007e331b3ec980176ac3fdaa6007dab0032c4001f64800ca22007d9108a6e8801b6c800faa2312a5017b9190bd8944d29ba0006e5117b8858b894345ee3e42f721217aef68bd78b45ebc9a2f5e6d1714b687e47c400b42400b1f10fc299001f5306cf9a6367e280af469155c53000c96816c1f100392985b074c00ac282e7993003ce4001e4cc00cd145570d3003e8880138b000cc5000a25000264880132c40093d00049ec003e68801f34800fb5841350c2076980ede34000f9a84135331aa699801e620155910007dd4003ee8801653085a2182cf6720032440017530009298004d4c4a72c4a53862400ab1094d5880040ca002055000aae800490920968480182203c72a80081b20040d880155c400c3520082710030aa00208d001045a00824d1e39070020a2000f9a61e0093002887801342400f9101e6893002e9400141b800a51200706f003aa70794a2000aaa81e4893002494001d8c8009a50007d9300408480204b801015c1c21ee0e10e7833b9c46dc26440dd12003f2980152d01623dc2f5091003ec4001695000ba12007d7317a9088bcf43c5b5b260081b31fc929801f6cc00c45c0059b407b2fa19014c0c80a62007cb40026e5801f2cc3844a6007e720eda6980166206311260071690ed2598fec5a400e49e1d94b30038b411805a000a4282f3dcf1706d58bdf5b400d91c006d940028f580185cc5e7ba21d68b307fef700172381623a200488e0588e9054172c2a0b9a1d48b30ea2f705416ac009a560059a80030b780187405ec2a22cd193003f04001c7a48d0a50007d0f003f28801f9c45a22e40048b1002cd5801423800fada412d0d0040d400122cc00c4d02d01f31688f9119d9208cec50467608233af4119d94c8cec26004e88003f09801f2b88c0450468628002e8811a18208d0b261ca892003ef9072864c1cc3e41c9892003ee9072464c5e7ba41c8892003f19072064c1cc4641a94920e3a4900207c838d9240081d20e324900208c81a29241685890dfa4606fc2300104581c488c002916040164c5e7ae62cd49232209882134b0c86a22084d0c003e8480204a0c80a50040933002c48801b74000dca000496c002eb6001b8c000cbe00065d000332800147b000a398128d8b0762c580149301d9b16004d8b179f07801c2bc00c96000516c0038b600149b000e4d839a96c0948c58e945b000a2642db60e1cd6b600135b0373b58006dec0792d6001b7c40092e4fa658d7d30d60b6b7cc5a0adc096dae0024a7801663812db1c1b698d04b6c8001963400cb5e00658f0032d998ad6c000cc601b49ac04b6d8025b6b000c9a40065340036fa0b9e74c00b99e00656c0030d6001b7cc00da20006e13003e55801b2ac2cb29a1a854d0b2cb686a15b435fcda16594e0d7b3686a1539a074da1aea6d0b2cb706b89b4350adcd00e6d003848001623c00f9a0fa10ee002d04001c7a0009490005e28002c4a3406221a0290e004c940ca6f886a8748aaf4ce110a50004269801f84801119a008a1200446800222205ec3a4005cd3003e83a48721c0112500088d430a644001762001119c0ee4870042c38022120010ca83c71a82342e400146d05a0124006254006e498b3734800f4262f3c4f003827801c85000e1281a19f32f26c880187cc010d2600862b004305801c78833f1a62f7c4f1b4227801c13400a1da0078cd003707801e7c06b72de2f5d50003c49001e24c00b29e0079f4002b47001e7a06d09240282130030e78bcc5cc00e1a2005092004269008e84c5b509c1998501adcf7001613800c09c2d05ae168108802133432fbe62f5c4b17822580126d0329b9a1969cd00448700223b400fa1a007d68003eb3801f43800a9dc0088ee0044b397cc6b8327a1c007c940c9ae6801f240a63b5c531de70030e394c769caaf09455784b2f602380215a800f50e007a82003743a45aa2000f094007942003d1a001e85000b9d4005ceb003e25001f12c010a6400884a00442580223a800b4e4531653003cb5002294cbcec64008947177ea5801c82c00b3d60059ea02d649801e9505e62a6004a4b0036b9001b64800f4665db2322ecd298017a4c00a91007f8e8002523801399c0094a80066510c326900158d01dd1a2041271003e940b399c05b0cd82d866d00333800199c4b8f1e60cce1104f10880158440bb4225c01122dfc89802249caaf9a24160d100452a00165a000fca80049680c026a001859c00fa6401be512d74480b409c05efa1a3c727017be8791809c0037ce23c709000deb800179a0009ad00050cf1891390b448c000a3e02f527100384700177b59d5ce2ceaa7104273684599b4009c5c2db66e008529801844800a468004cce04647980143bc2cf1a6599d13002e8900188cc5ce2a600dd521680a90b4434800b1a400611101d118001983c00c926004dcc0030878bd87c400aba800711318c4c98e6a5385efc1a2cddf32abc26155e134009a28005a710042d60019a1c00cd040062870030d10018a0800ad1000568747ed44001913000cc28005cec002e76801721c00f898007c4d0042b9002213001109a004a33002f39159011c00b4a63189732b7449801621c01112056da320044c38c4d6340093da004a0d002d26801f24c00fb280059ec05b8498015a3000cca8006272003099158c74c00b1e81669d2002f1901c07502cbba8007254004443802223c00cbd80064ef00327995783c800ab6855d8f30032a60b348cc5b1ae41629340033088b398c02c3a6639aa1116704991a13a000aa66008a3400450a001943073521839a9cc002ca4001f8d000ba90007e140032a4057835000ca8e007d482ab8a400145c400e46600652e00386702367b80812e60051cf002f28001452000fd220061680030a980162400822640059f317992880147c45b84e0318a33002e873e3ea4c00c25c0051940031190b6a33400ba5c318a530044f9801c64c00e2a60071ec298ef700228bc1daa662e755300386900147cc00bc262cdd510204a98bdf54c00935e2ce552179ea9801973c00c3e00059d10026e8001f55081dc180049ee0a82b40018a2c067b900062710036b4001472001119e00524e2842d98b381c45b58e44068691bca350da11a85ce0e22cd0721fd834801270ca0c4640079930030d88b6b6c874fbe22e11f0173cd980169ac735ca62efe53168939140d34400e2e8007172280e680b379c800b9e4004cd105046980173cc730c16005c8c002b48124d84400f4a000618e0033378bd434400b29c0058d10038c7001234400f314313632004046801e2347f5112004a2900251500132480091242cdd131bec450e9f23074c11800808c003c460e6b8c85b511a39a88c0032c880126c000932013e993166e4893a66cc59c1622dacb22034548de52a86d09542e70b11668590fec2a400e5122e79cf0024e28e6b6cc6fd4640079aa0040d5001e3a8273cd2005daa0040b880129a40b1a282f3213167b198b416cc626ba62e25520040490020a4080cb920080e9011ab9801e4440102280079941a9f25101944c5a23643a522f178317029044c00ccd63a627217b9390b6b9c89b219e0051740028b9135e33800e32800719216c69980c034c00e1e60048d41cc2e5801c23059a4e42d00d10180f98b9e7cc009a1e004d12003869801344400dae800528b17986980148305dfc660065520176a88b3974400e45c2ce611002c778e613307359a639ad53002f3604a734400bb9800666c1cc2f60e6173000cbd60065cb0766c80019830730b2200662c0032d58bd83c45a03e0004913002c89001533c5ce35e2f7d8f0038aa21ee3305cf22600654f002d280b355c0244be61229f324e338801b22c244b661229b316d7270bdc92c00daa6004dab249ad88c6244c5e63622d8cd200313780127c000e2dc2dc0d0002ea7001783c59bc220051730024fa0b9e84c009be800522e00387680163b400b1dc0060ad0026c500155a800a49a00716a17be96a30b4b85e7a5c8c292d02506a00167d059cca000544e16d426801f33c00e39000712700a827001f4b800e260007d300038f9001c84800b3e40059f1002877001c73c0092dc2da90d002547801c3d00be1e8004e9000305704503d000c31e0f30ed07987700138c000ad1a00490e00271780157d00cf9660d0e1318946980149c000b1a03128d2167317801834800c41c35496a0026b5001b32c00db162f199300374100168cc010c1c005a32002d1700129c00099a800524f002ca10b6b13800a32410ba50002948042c8bc00a51e005a68002d08824b64c00e4a20060f4049c988b6a4c40099a4007da8030729801342c00b9620071ca2302f98db89a06cfa500050f30832f9801ca4c00e21a00520f0026868c627cc5b1aa600620f0038f68c776ac63bb9610358b0818c580156a800ab942f5d8b002467801862800d96600618b00365a00147c85e7a1c00718f0024f90bcf84800b19e2f5dab07f4c580186ac8a73e600596a0028f680136c45c4bda2dae0e0030f700146b800e3682f7dcf17bf07801675059ab602cd5f00029490018a4994fc66ca7a33653919b29d8cc00b5240060b21712f9001845000a2a800518f00272800157481dc968004dd11680e88bcf6bc00dbe00051d304967a00186cc1389e80065740038d980186c800e49a0051d20038e603d0a4000cc982da9cf16d4e98b6a6cc00a51a004a34455a6580187b000ca282cf630002d068018834009ca82daa7200254600143388699660058b0002c5880138cc00a41a03f6710027298018734009c9c006d8e002868801434800cb1600664b00369580198ac00cb04006d6216728883a544c00b9962e3d1318c4a9801333000b2a6005952074aa98e6162c1d1ae02f3cae179eb8001c74000d220004d54002ef700142b800a3a2005211002918001a4445e7c1c0071d2002f298018408010b9a004e34002889801444400a31c0064cc002519001444800a29c0061cc0032810019448010b982ce58f0038c6801c6b000c3da2ce5af002d3780157a800f16600558d002ad60fea7cc823c5800817420971680197b4804be640edd1208eb880195c4009ae0004dac05b8b80b3d54c00bae400521200292800149c40103d40051ea004088002044800f2200d962e06cb37001762800aae440691200388802477a800e45e0049701b42e50da173c00ab280d5dca0028a780149a81abb9e00726a1bcaf5001e53800f3dc0d49b40038a90de58cc00f412004e6a002b29a266924009228007149002724801592400f3d20078f0003949002084859ace42d8e121672a780202cc009a540cf8f30026e4801e4500099e60071d30038f503372cc00aae63685ea003c9800175400102a00049f3002d2500166c800b4d2005971002498801c3c800bc143685f1002897802073c0789e60070cf002e97832474c00bba400493016c6e90017740009422004a300024e8831c4cc00b264007913003c78801372800f1e4004e321a9ce501d372807e4a20c49cf00274780176c800f3940049c9002c5980176405b1a262d8cf302088901043c800e4e02cf533166b2800f54cc00c4e00058f3002c9780172bc009c1a3128b002406980124cc01a95e0bc4af00329680184b07e431a090d720026b880177345e63262cdd720024b880126b05c4b1a0065cd0032d60e6a6b000cadc004d8d0204f982e82bc00bb1a0b98af002ed600195c000c2982f618d16c306001863416fb5800628c0032a682dc5c85b0b580b69ac0031360b353cc5e79e60070f105aa998b419385e7a6000498e7b134982c44c1ec3d26005d8e1672898bcc74459caa62dad32179e9782c84c800951c0b193300274702c44bc00e51c0b0930002d47001c4d00bb41e2d8cb3179e598bcf5485a0a660070ee17b8590b356486253240058b2002ce680166b8159ae00061b00562c900126b8157b240049cd00289800184c000c2200059d017be8900177ac5e7a242f5d511782a880126440099660a89920030c882a06c400949a0a79920028c8802a7440094dcc7a991003059b1e964400a41600510b0036a7801472c149ae00051d000272780159c800936403812f0036f580148cc5e0c162e0d4f1eb485801b4cc142a1600810b050a88001ba24141c16005a8b170905801b42c00baa82f626d18952680144b800c25a0051930030e980146cc009be400568b002e8a0b6384c00c2da00613316c6b980186b800bb282cd56e0026d7001564c135b2800616e002cb680177cc009c2200599400267700133b400aa1a2db50e002a8700135c800c1dc004951002887001b8a800c3a4005d51002f17801c7d000d954004a6d003927001c9b800a2202e0df30038ea00e39c000ba6802351316d48701c573400e2220051cd002c97024844c59a49e007114003076804274c00f2a22cde71003d250df69a800bc68005e3300269700134bc009a68004d30002e590bdf34000921a2f7ccf00394680129440094e20051b00038978b4154c760aa608ad521d74a9822b54475c2a60065d418c469810234c5a0b262d05f3002e670013638009bdc0055d31cd4f60eb444c10f21c3ac91300331a001c8b000e49800652c18c4798e942b000c958004d13166b17001c5c000aa680051ee0032e6020f544107b62004e13003739001b5b85ee1a42cf5930024e7801373c00bb9600717100347a0d4c6ac6a6396367e33002ed98bcc94c0092960048ab002f38801234800b9a2006cca03f23281f85a800db140049d318eea5801562c00f2680074ab166e88816b74800bb62004d88424e51801d2c00f5be000714e166b07801283c00e4600079ea003ca8001b54000da140568a3438455801682c00b3e0004952003c5a001234000f2160078b2002e680b4134c00f2242d8dd30026e98d4e94c5df9a6004e8a1bcaf8801c9286d0c940071aa0024f8801754800999e0078cf0028550da15a800a21400710a003cc7001c44800e1a800520e003907001c43800e4680079b100385500126cc00f4a606e9d31a9eb501b82c18b914606d9b316729780172c000b32600599200251781b034c6dc0e436e253436451801a1bc59c96636f9121b7c398c6354c0d11640698b3034478001c2b800b15e0689b3179ef7019d28c6cfca60048b2003c85001c43c009ae63660f10026d800137c000e35e0071b0002d150b406405ce31e2d8e3216e1180c778ac6bb3e00078f31ae8a580183cc00dada2f5e2b003085801e74c00f3a40619d400390780188ac00b21631dd0b0036b8018075000b41e00499317126680186bc00b45e004e741894668bdf33400b3a6004d4f002d47801833400c168004910002f36801254c00a316004d93002b49801352c59b9a235316a00526800fc3440b3b680079f202cab5001ba280b1994004a8a02c2658012a2c00b26800a230003caa00127286a6194004992003c65001e34059c45c2ce26e0030ca00185d059ac9c31359316c6d980164c00a7aa62e71cf00270900144d00903a40051b20292e88b4094000a362005514002ef880149d000a266005d131895388c4a7446312660071b21a54f8813c4bc00bc220071d10030b90018548009b202cf5901688b98b405cc099b20004e0e173ca98b9c4c400b36000591316e0c8001c83459eae60049d00252a90b354380092a82ce6710026f980134c8624264004df117be89812044c5ce45e005991002eba0cf94c0009b24004d8f002b4900174c05ec424005e1216c71980175b800bb260059701688e9001c6c459ccde0071f3006eb98b9e93c59eca000727200248900156b800e39a005973002ec881049c8009d242f3271166f2880134c45b1a642da9930030c980129c80095222ce5b316e0f800177c000bb1e007151002e99801683800b3dc005dcf1680e800175c000ba222d11d0166b0700169b85b1be60049501798f980174c400bce02e7191002cd780166cc5a03a62ce64f002c880b408c000db9e006e2d003715801b8bc00a9a8006e2e0030f5801b93406bb9600626b0036e6801b92c00ac960299cb0034f680139bc0099a600516d003936801b938065bda00526d0034e580139ac00d2dc004e6e7a6139001b4505b549a2f064e17aee580138ac5e0b962da9ed00309a001c6ac5b5adc2f3d6e002b278c6b9c800dc9e0069af002b4780145b8009b66006dcb003136801b9ac00a4dc006dab003117801893c00daa800690f428e67801792c00bcd600524b0029358b395bc00b3962f31b3002d368016a3400bb5c0048ae0024780b3584859c4e2005931013298801693800aca0025931002728b12093c049c9e00596e002cb7801c2b4009a20004cf10038d70b44940009222005cae002b3800139c4009d2200726f002c780b3794c041c60005e4d17132980169c05b1a24005cf1002cf6801c84509919e84c8cd00f0678c016bc00aca82d1233002ee98b3784c00e19a005e510026d7801843400b2a02f7ded00267900123cc59cb9e0059cf002479001262c0099e0005cf000caf980144ac5e0b5c0071ee0038f58bc16bc59a35e005151002ed800175c588895a84a4cd002ea98b4474c5ce2e60059140038a780175cc00b320849ccd16c739001c64400bba22e3c730030a68b894c85b1b640069320026a68b6334c009b9a004db20027368013548009ba4004e72167307801294c5b1ca62de0d31670d700144b400c48600552e16dad700157345b5b5c2da9cd0028c6801263400b35800515300250a00128480093a80049d20030b800178c00094a0005e2e0025270012a4000bd20005e6e167ad98012650009264004d33

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (25*i)) &&& 33554431

private def growthGroup3Data : ℕ := 0xf1f214c12510b3510930a12b80a0f61fab8098b4220a61f8a0878a61f5250f296f2136f1f30aef304aac0de0e808330b9cf808134208861caa6f02a0ab3216411509b1163f102fef03eef1630f03faa41f28162ab11ba803d683438841e880fad241e480ce3141e0841deb11cb161b0b61aea61ad161ab061a4b61a2a61a11619f0619ab6198a619716195014b72618d2509cb41bca7a00a618ae41b6b79fcb161f2161d26188c6184e09f8b0256b41a6b6183041a2b79f4b419f079f30416b041991806d10f1d34193111d711170e15eb115f915068e06b9115f090ef290ba115056c15e8c505ce0f6ee15e6e15e4e4172f79e700c22a15e290ffaa41691805b10a5f28421015e0915de9415c90a5eb614ea504b150491614d14151180591504515043115d7115d4a15be913eea6ea0c6e9ec841b210e0a0ff49501d3501b3158490288a612ec6124e79cb24128a108ca03b0c50112500f2411f280452411ae500d24116c500b26112a4110a05a6a5005203b0e610aa15bd0067d0027090a8c940ff040fd115bb10f4b2066b2500104fff040f106109240eaa4ff924ffb215b90136c8155c814c0811b080f1e96e6a96e692159e8008880238860fb2406684064860f9279b090def20ee520238b0088b79ac960f524fe0b159b3061f379aeb40b2903eeb40aec024ae40aa91594b60e921592b1590b40a0a60e7018ee9409b14ad3179a49409504fdb00f64b4fd321eb49408a960e3060e0b0ebe90878960da97994f16a680def10ee511438b07beb166ac0ff51158511f2e8406ab158324062b15812157d2157b2405eb60d4f405b1134d160d2b40550022b08408b8406b404d20b4724049201e9260ceb156cb0ba0b156ab1568b0448b0412b6e1b2155d24032b1558e402eb1556f402a860c2a004ef0538f60b2e60aef7978903fae0b66e02232029124531103faf0b66f795c9796a92f1e84008b0722b4004b0498b05ecb17b883ff2a132ee132ef03b6f1c78a1ea6a1782a091b06db6e609ce6db4e016cb152f015292608d0607ce4f52e06c0e6076e4f4520f8906066e606704f3af4f3b16060e60610605cf605d13fc2a041913fbeb6058f3fbab6056e3fb6b605513faab6052f6050e604f1604d06049005faf05fae05fb105fb06040f604111501115010150131501214e6a091aa01d6901d6b790ca14b6b06bea3f8480548a01c8a0b96a1798a3f7a901a0b14b70020480204a3f70983cb06d28f0b2080b20a83c6f09b3383c103f54b1ae48104130a54a5ffea6d2086d1ca5ff32325d11dc6b3f4cf3f4b14ce9278eca5fe72149f24eceb1aa683f3cb3f3b2149d23f36a1bfeb0204b149ab7f92d1498a7f90c063f3281cf3f24b5fdad3f20a5fd8c3f1cf3f1b27f8b26d0f25fd505fd303f1106d1123f0cf5fd103f08b3f06d6d0ad3f02a5fcec7f8336cf536cf303ef90147503ef4f4e9703ef071472f3eecd5fc3214712146eb6ceed6ce9301b930b0735fb6d5fb4d189475facd5fa8d3ed2d6cd4d01e0d6ccf33ecb13ec927f7721040d6cc2b3ec115f9d23eb513ebab5f9ad5f971144315f91202ab113fd15f80d143ad139333ea7083bb04df711890c02e4b142f14e6521aa63178c3142ab086915f62a5f60c78c03364a316c435f5f13e85214252347031bec31422d0c65316c2a1420c3e74c01c2c5f50d141f24e4925f5321ae23207431894378990789a33e5ea141aa0700d3e58a028ca3e54c141ac1417311e2d3e4cc028cc3e48a5f4123e44c5f3f21414c10aeb0dfca0e08d0a30c4e2724e23217b0b3e3120a2120ceb23e2ad3e28f3e26f140710094c05d6a3c9f113fcf0f28f83a31787f15efec5f1aa0f6ea5f1713e0cb3e0b15f191245aa3e04b4df2d13f0c3dff24df524df2b3df8a3580a3df4c3df2c3df0d3def2068123deaa356ca3de6c3de4c3de30068105f0ec3ddaa13ecc13eac3dd713dd526c5d213dd11127102df113e72112725f0af13db313d9304a4c1378a5efcc3dbae3db8f5efb23db4f3db316c3b113c513dace4de114ddee4ddce3da4a5ef4c13b8c5ef3113b6a0f70a0c53113b0c5eed13d92a5ef0c5eeec5eeaa5ee8a3d7af3d86a3d84c5ee6f3d7f113acf4dd120a2075ee513d76a5ee2c785aa6c28a6c26a4dc8c3d6ac6334c13a0c3d60a13a0a139ea139cc3d5ca3d5ac3d58e139b03d5504db115ed8e1398a1394a3d4aa3d48c1396e3d3b13d4304daf10f02e03c0e0c64e3d39207b724dad010f4e4dab03d2f14da923d2b15ed523d26e3d2503b5f23d20f3d1ef3d1d05ed316c1f23d08d3d14f5ed100dd2a5ecf13d0cf4da505ec905ec715ec305ebef3d00a25b6c5ebd05ebaf3cf8a3cf6c3cf4d3cf315eb913ceec3cecd5eb7105cca072cc3ce4c0b64f3ce0f138703cdcc3cdad3cd92138523cced5eb4c3cd0c3cccd5eb113ccaf1382f3cc6a3cc4c1b60d4d9f14d9d11347113470134733cb6a3cb4a5eaef3cb0c3caec5eacf3caac5eaac3ca7001d302078a3ca0a1380a10f513c94a3c98a5ea8a4d8f25ea6a25bd0783ce2c7ca3c8aa3c88c03c0c4d89213770137f14d85213750136b15ea525ea320f96a10d710c6515e9af0046f014711368a1366c5e98a2078b5e96a5e94f5e92c0f9aa0a3ec1a98a1346b22e4a3c50a3450a3c4ca3c4ac135cc3c46d3c44e3c42f5e8b05e8703c3ca0464a3c38f5e8503c3526bdd23c31203f123c28b3c2303c24a3c272135b24a78a5e7d01b12a1bd6a5e76a3c18a3c16c3c14e3c12e0f8cf3c030836ce8368e836ae3c04e5e7525e7325e7114d6323bfca3bfaa3bf8f3bf72134d23bf2c3bf0c3bef0134b03be905e6b15e6714d6313be2a3be0a3bdf00e0503bdb03bcf13bd705e6313bcf05e6516bc927ef916bcb26bc723bc6d3bc4f3bc306bc503bbeb3bbcf3bbb06bc303bb6f3bb503bb30134516bc123bab104d6a6bbf13ba6d3ba4e5e5903ba0b3b9ee5e5703b9ae3b99078010008ca0192a3b90a1338f3b8ca1336f3b8920c65277f4c3b82e6bbae3b7ee5e4d13b7ae5e4b14d4ce3b74a7ef0e4d4aa08d330cd8a0a26a3b68a3b66a6bb4e166ea133103b54c10f5202391133113b4cc5e3ca062f05e40a5e3ee0386a029d14d3f210f530be8a087e80632823d286b9106b90f0b48f4d2d00eba910749131a904a5002749093e9131101310f4d2334d2134d0ef129d006d0f3b1ac4d1ec3b16d4d1cd4d19002ad33b0ef1315011af24d1526b8f06b91377db04d0f23aff24d0723afb202df2130726b889099124d03212712087c93ae0f77d6d3ae6d3ae520f1d23ae105e1927edf14ceb15e1714ce124ceb23ad303ad1177cb13acd27ecf23ac917ecd13ac5177c714ce115e0d13abcf3abb03ab916b6f13ab527ec923ab126b6d27ec725e0ac12df112d4d3656c12d4c12d2f4cd4f6b61012d104cd30835b06b6303a9285e06a6b4ef3a8d16b5f13a88812c6a5e0490b4936b5d34cc693a7883a7680b4894cb884cb6812af24cb4f5df6f3a6d13a6b24c95212ad23a6490edef3a6083a5ea5df2f3a5a93a5894aa2f3a5513a5326b4d23a4f15df113a4b16b471011894cb2912a6f5dec96b4510c09112a283a2713a3683a34817be93a3081ae693a2c93a2ad3a29212a124caf10afb00e8b002ee83a10a3a1ac3a190779f03a06d29a6a1accc3a0ef3a0d04c9b03a08c1c3ad39f903a0304c97039ff0129b00af710b4af7799039e6f5dd11208e9206e9216891714939e904c8b05dcb139e090fb89128e9128c94c8921286e4c8696b2d2128304c8524c830778d039ca839c8a127d06b29239c2a5dc915dc5139bd0127910f1d06b270077b07ea5039af039ad06b2506b23037a6839a0f39a48126aa1b428399f27ea12399ae1268f3996a3994f39932126727d46f398ce5d9f10e9ea0d64a11cef125cf3980f0a3f05d9b1397ad397908347003e0a3973083450020ca396d05d8915d8716afd17e8f13962c5d84d395ee5d80f395ac5d7f03956c395506af705d7cd394ed16e0d394ad39490073b03944c4c5903940d0344d393cd1232d6af503936d0c36d39330393121233239270392b0392921231239252084121acac391ee391cf122ef3918d5d6d1390703913205672390ed5d70d390ad0dfad5d6cd3905212272390105d6b01224d1220d38f8f5d58f38f4e5d66e0906e38eee5d64e5d62d38e905d6102c68f1216e5d5b01214e1212838dae38d8f19bf05d52e5d54f38d0838cea5d5126aeb25d4b27740c38c4811fea38c094c4a90f7ec4c48c773cc6ae0911fcc5d3e838b095d3cc38ac838aaa11e0e38a695d3690b9f15d31111dd1772e9389b13899211d5211d123892811cca388e8388c81036a77249833a94c26f4c26e771ec5d1f0060482168811c885d1b111c287e8083868f386ef386d05d130770ac386504c10c833905d0ec770505d0915d0305d07111b8c11b4911b730b1c90e36c384aa1d3e911b12384693844a5d00c3841011ab0383c9383ae383915cfd13834c4c032327ce382e920869382a95cf6a38268184ec3818a5cf31381ef10eaf1f4481d40a173ec1908838128380695cee8380c95ced04bf8d4bfad7700d1890e04c2e25b488337176ff137f510470e0cd6837f32119520c40e5cd4f37eb14bf311a7ea37d9016d8a6ab5237ded076ad37dae0882e83350168881c0ae37d115ccf21a7e81a6484be514be317e6ea37c2e37c115caf15cad14bab11682a37b6a5ca905ca2a105aa0f20a118a8068085c96f5c90a173ca36ec85c82a379ca37968379b2118925c84a5c80a3792d37910832d0378d0832b01aa48378705c6b1378305c6915c6f15c6d1377ad377905c6713770f377304ba90376f05c651376aa376908329076d703762876d885c6325c608116a81168d1166d00908008c81e3885c5a80ce4d5c58d0ce486a6f37e5b36a7130ba48373e8373c8373aa0a98d373683734d0bf6f373104b9d0372c8025a83716e83251371f176cd1108ea02ba8371d2044721160a115ca371514b991115925c4af36ef0370b14b951370682076a370305c49136fe82168a691d236f881156836f4a0c00a114e8114c8832301aa6a29f882702a03b6836e2803b715c42a205e8203081144e4b8934b87336d2c5c3ed5c3cd36ccf114305c36d36c6d114115c30f36ad036bf14b7512074a36b904b7b11f62a36b2c0bcac36aed0712d76b505c2ec1a7ec113921136d36a10369f11131107cec3698c07cf15c22d1a64c1a78c368e8368cc192cd3688f368705c1f11134c1132d1a86c7e4927e4727e4527e4320636b1124b1122b1120b7e2d24b6b24b6924b6724b6527e24b366081106a364c81ab280f38a10f480f38d10f4c3650a1050c0a2130094a1adca7e1926a2326a2126a1d283211831f1831b110e6b10e2b0ff2b10deb7664a7670d766ed4b32c4b30c3626a5bf2d3622a4b2ad4b28c4b26c0a10c1d30c3616b4b24e56aad4b22d4b20d1075210c923608a5be4d35f4a5be8d5be6d35fec35fcd10c710e0cc35f6c10c515be2d0958c830ce35e8e1d30a209aa5bdb25bd9130dea10b0f35df035dd100ad118a4a10aea0dfc80a30d10acc1094d4af924ae8d35c920f05203bf31080d082cc05d6835bd10f3914558f4ad8f105ad03e0f69c2f69c0f0405282ff1764b10f3931058d5bb4c35a0c0338f0f60c5baa8104285ba911768a359281adc8358ea4ab8d103ac358924abb24ab8a3582835808357ed357d2103723578c3576c3574d357320f212356e8356c8356b0103703566c3564c356300f210207685b9cc355885b9ec5b9ac02ab20ebf20d9d2354ec82ecc82f4c07cb1761ca35451009d135411762b1353c882f0c82ee85b96f5b9705b94f5b9500f61382e480d9d17624c7618c1002f10030352124aa524aab14aa914aa717dacf696ef6966f7612f03b91760ef0f38b5b8705b852350505b830350105b81234fd05b7f116e084a75034f505b7d134ef0205104a99034def34e8b1c3af34e2b0fed234e120f39234dd05b79119c8b349a834d4834d2b34d0c34ced5b73134ca834c8b34c6c34c4d5b71034c0b34bec34bcd5b6ee34a4e34b6b34b4d5b6cf34b0b34aed5b6af34aae34a8f0fe0f0fdf04a97004d4b349eb349cd0e84e3498b3496c3494c3492d5b68e348eb348cc348ad5b66e022710dc910fc1117a880f8710dc8f0f9681c070230085b4485b42c5b4081d3ea5b3e85b3cf5b3b2346285b36c5b352209a80f9c81b3e80f9ac0f74a1a9c81a9e834528345080f8cc344c8344ac0f8ac5b2b0344480464875e70343d21b70869272343920f8323432a34290342d2342a81d3080f8124a7885b230341c834228167a85b1c8168081b10882c2e82bee82c0e75e0e043135b171340c8340a83408f340720f7b23402c3400c33ff00af90183900f7714a7512ab8833f2833f0833ef00f7307d9080f5a90f2897d7894a5524a5320f38e0f38f33db05af3182b4d189110f2885aeb268f5333ccf0f18f33c8f0f1af75d304a49168eb10f06f04a510f06e33b8f0e62f5ae915ae7033b1182af168e535ae523396833a6f0caaf75cb1339d1339b0073b343631339915ae1175cc94a3723390e338ef00bcf75b703388f5add0338487d6e8338097d6c91890d4a2e94a2c809b130ed900ed9182a2d336f204d72829cd336924a27282a0d1fc88336081b008335c91b009335513357268d12335324a212334f05abd1334a8265e833469265e95aba35ab91178c8333c8333ae333920ecd233350759d0333035ab70332c90ed704a1a90ed08332485ab48332095ab294a1880ed09331835ab10331480ecd03310f759af5aaf2330a800a483306900a49330233300832fe816d6932fa332f8831fc91fd89203494a0c84a1284a0884a0e849e285a93132e4832e2f32e120e9f232dc832daf32d910e9d149cf349cd368b5368b2f32ccf0e9af32c8f0496f0e98f0e96f49cb232bef32bd20e95216688179e90e8ee0e8d004990757af32ac832aad32a8e5a8ae32a4d5a80f1dba8329ed5a7cf5a78d0e82832968056ed5a74d171280e7a849b2d328ad0e7703286d0e7715a6f1328120caf2327c8327b00e751179283274e3273201c527d4ce7d48e5a5893268f5a69032652073b23260f053d0325ce325b2033b2325685a62d3242f3244f324f049ad268a905a6113246e01e0e689d05a5f15a5c86898e6896e3238e02dee5a5705a5311ee890b9c90e229042930e1ec7d4095a42c322280e1c80e1b1321c90e1890e17132172687923213132112499d21d9ee320a81cd68320691cd695a40300408003e3002e3166a931f9131f720cab2499b231f085a3d231ec831ea80e0ec1b30831e4831e2931e0931ded754cd31dab063cc31d6831d4931d2d754ad31ceb0640c31ca97548d31c6b0256c7546d31c0b0902c07b8c0e0ac0e08c7d3eb0e02c7536c31b0e0de8f1904c7528f31a8b5a1cc1d3eb31a2b0dd8c319eb5a12c0dd4b0dd2b31971685523192b6852e0dc2b0dc0b05d6b3160f3186f5a02f0dbf03180f02fb0317cf59fef0db903176f0da6f3172f0db6f495af4958f1f16516c253167159f521f20518a4c0daf00daaf59ee50da301d3e5315483152e3150f314f059ed07509159eb259e92314453142c0d9af59e0f313c5313b205dd24950f313450d98d59def494cf00325312a50d98c057f22e4ec312253120d311f1006911f185311883116f3114f59d9059cad30fad0bbab16e0b17bab4944b310500d93259d120d8d130fcf0d8f230f710d8d2493f130e4c1972c30e8d30ecb1672b1668b30e7059c7030e3059c511706b17dcc0d88e0d86e6824e0d84e0d82e6820e74ece59c2d59c0e0d68e08cae59b8e30c2230c0d30bf059b5159b30284a27d0620d4921e3871938229a420d41130aaf59a5074d900772830a2230a0a309eb599af0b2d00d2103096a3094f8286f08eab4908b599910d1f00d1d23086d3084e490723080d307ee49071307aa3078f67f2f599520d1af5992f0d19200a4a0d16e0d133031f20bb2f598ef3060f598d20d0920d0720d0523056e305520d03216d620cfed67e72304b0598b148f513020f74b8e2c6ed3018d74b0d598705982f1674d3034a24acb74b5174b31302cf597f130290597d10cf73597ef597d05979148e112c6ee3018e046900ce713012d5974e300eb0ce10300a21ee8d3006a1a66b596ea2fdab74a8b74acb596ca596b1596722ff4e2ff32078d22feee0cd902feaf0cd71596520cd32065b101d6e48e52179e217dca2fd8e595ef2fd4f2fd310cc912fbcf2fcca2fcab184cd2fc6a184eb2fc2a2fc0f827ef0cc6d595cf0772b2fb672fb4b0cc4b595b25959248dd367d31002c22fa712fa5267d127cf2e0cb2e0cb0e2f9b148d310c9ee2f94d5950e2f9120c9d2224082f8b02f89148d1127cc804b6e594c70496717be72f7af0c94f033ae0ae470c9070c8e748b48003622f6b0747f0593702f64f2f630747d0003c767af12f5af59310593302f40f2f52f7476f0b5cb0b5ca184c72f48f2f47267ad22f43267ab22f3f0592d00c6110c5f22f24f2f34f592b048a902f2ea48a6a2f28b0c5ca48a4b003c27470f2f20a0b4ab003681ad882f1880c58a2f148178ca1bec8827d10c5520c5271c9072f0270c51167a31592112eff02efd1591f248987178c74896b2ef222ef072eee82eecd5918d489487cd8c2ee4a2ee32071f22ede22edd02edb00c4717cd722ed4259171008482ece2591510c43205b882ec622ec5159131590f2590b22ebc7166e82eb822eb720c3f22eb31590910c38859071488f15905147e71488d1488b100f11488322e9d20c2d22e8a82e962173882b3c258ff2002a21b70200242199282e86719948679336791201fa72e7c22e7a72e78e2e76f58fcf2e7222e70e2e6ef2e6cf2e6b00c1302e6622e4e72e6222e6072e5ee2e5cf0c24f2e5822e5672e54e2e52f0102f2e4e217bec2e4a22e48e2e46f0c22f2e4222e40e2e3ef0888f01f3358faf58f8f2e3422e332678b2487112e2cc58f4d58f317cd5158ef1004716789158e8e58e317cd31678b158df1004912e12e745702e0110c1512dff0486d22e0700c1710c1500c14f0437204371043732df822df672df472df2b2df0c2deec58d6f2dea22de8b2de6c2de4c2de2d58d4d2ddf20c1322dda72dd927ccf22dd422dd272dd072dced744ed2dcb2678322608e2dc422dc272dc0a2dbec2dbcc2dbad08eed2db622db4a2db2d0c10d2da2a2da0a744a22da822da6a2da4d028cd2d9d22d9b207bee45f92486922d971070912d92d2d911078312d8ca2d8ad0c0ed485a86776f58bb206bef0292d6774d58b9206bed484af4848d0030705c2f0806d2d6c858b2f2d688484120beac2d62858b0d2d5e8483f20856e04c28008a80be922d5272d3482d4e72d2e82d0072d48774348080ad072ed2d4078268804f0d0be4d2d387743084838d742e80be0d0742d826680332d0a8cd675cd0acad0276d0246d0bded482ed006316758d675ad2d14d2d12e0bdae2d0712d0ce0708e2d08f0772f482d208b2d675112cfe8742484828d071d02bf472cf4a2cf2b2cf0b2ceec8262c0bd0d0bced8260a0bcd10bcb1071b104b2e04fb32cdb00bc302cd700655004f930bc110bbed01e1358a2d1ce0d589f22cb0f2cc2f064102cbef2cb300bb902cb8f07890039d02cb2f0a5d00bb50825aa2caaa2ca8f589d02ca2f2ca0f2c9b05899104e100baf006e102c96b2c94c2c92c5896e673ae2c8ca2c8ac5894f2c8720bab22c82a2c80b2c7ec294ac2c7ac030cc178aa2c74c2c72c5890f179ea0468f2c6b0481b11b0302c6502c63105dd12c5ec588f02c5ab2c58c2c56d2c54f588af2c50b2c4ec2c4cd5888e2c48a2c46d2c450588702c40b2c3ed588502c3aa2c38d5882f2c34b5880f2c30f587ef587ce587ae2c08e2c26e587712c22e0ba2e2c1f00ba304812f2c18f0556f481102c13105571480b0673300ba1000ff05872f2c04e2c02e2c00f672ef5870e2bd0d2bf8b2bf6e586ee2bf2b2bf0b2beec586cc480722bd6c2be6d586af28aae5866f56f505864f2bdb148032586325860f56f4e2bcae2bcee2bccf0642f2bc8e2bc6f66a8f0b9470b92747ec800302043c82bb90740502bb482bb300b730584b02bacf2bab07403067171167ac17a8d671512b9ef584502b9a82b98f0b670584702b928012d047df00b64803fc82b72f2b8682b8512b832671320b6112b7d10b5b173faf0b5cd0b5cc0b2d32b710584100b5710b5522b54f2b66f583f047db019ce82b5ec47d8c2b58d0b52c47d6d0032273f8f2b50c0b4ad2b46c2230c25aa82b4681714c2b42800fcc1f1880b4901d3e8824110b4520b4072b2e72b2c7670910b3f1583512b2902b2715833247c870b06f003272b1cd09c71582ee0b39347c7147c4f2b10c45d8c582cd2b0ac0824c0b1c72b04d73e6f2af110b1f12aeef47b720b1cf2af6f0b2310b1ef0b1ee0b1d20b1d10b1d3580f02ae70580d004c300b1902adf0580b00b1682ad8747ae8580911798c0b0a7580711798e2aca766f2816da7298e716da82342858048002c7003e747a08003282ab4857ead2ab0857e6c57e2d0aeb32aa8f2aa720721257dec01ef32a9ee2a9d20331257dad0ae7257d8c0ae5257c90478cd0ae73478ac0ae5366e0f66dee57cd10ab8c0494c0ae2c66d91477d157c7166d712a7282a71057c502a6c82a6b057c301938d195ec57bf02a60d2a5ef2a5d00adb057bae00de80ad900ad712a510070902a4cd2a4b007f502a46e2a450033104770e73ace66d0e0ab100ad730ad5057b711e52e2a3072a1c82a2c72a1a82a1872a2677c8a82a2277c8882a1e7078887c8687c8482a16801fa82a12729fc82a0e729fa829f6753e702a0670aa282a0270ace829fe7476e80aca808b680619229f484546829f0729ee729ec829eac8236c07c4d089ad0ac8d57ac80ac7282348065d308491070ce0ac4d059ed29d0d57a8e29ccd57a6e1f0cd7c7d329c4d0868e579882269229bd14765129b8d29b6e579725794d29b11579310709329ab0475f25791229a4f16e0f299e8475d20ab71289502999029971578d25784f0ab2e5786e00287166e7002e72986d2984e2982f298100aab029727297ad2978e2977103831577d019c880aa8f0aa6e5782e0a9f0296672964f2962f577b0295ed057ae2948d2944d2956d294ae0a9ae2950d0788e0a98e294ad030ce2946e01fae0414e29407293ec293cd5778e2939208812293472932c2930d292ef5776f292a82928d5774f292520a9322920e0256f291c7291ad57730291682914d291305771028d4e290c7576f0290920a91229048576ce2900e28fef01e4f576a828f920a8f228f5145eb1739c728ee828ecf4752f19f8828e6857692576720a8ce474d2474920893201a1266ad21d12e28d2e28d0f8222f28cc728cae5764e28c6828c4c5763028c0828bec28bcd28bae1b26e28b2f28a4e576124747228aec28ace28aaf28a90073d028a2e17bae28a0f01faf25e47235a72896728947166eb2893147451166870a8500a81003fb01b70716c6728827288080a7f0287c7287a82878b575ee7c6ee2872f575d10a78b57591003875755117b8a286472862a2860b17a0c57527285b145e7128567575100a5c7574e70a767002a7574c700247574b07c6af7c68e7c673283ec283ce283b10a6312836c0a60e2832c0a60f003c3166ec0520e0168f1766c2824c0a5111d14b281eb0a4f00a4d00a4912816c668b12812c281110a47109910280ab668902806b28050098f02800f19ff20a4315736f7348c573b2021510971127f0b27ef04547027eb0572f127e500a330572d1572b10a30e0068e1dc6a27d8a27d6f27d510a2f157292471714714d039cf5726f470f208b6f470b04708c470524702e27baa184ed190aa27b4e572310804c571f146ff046fcd08b8f27a6a27a4d27a2e27a0f571af279ca279ad27990571902792d571512791157171278ca278ad27890732b02784a2782f732af277f103392276ef732700a1f16672a667090a1ca0a1a9731f06668a666691bec900267731af2760f731d00a0310a06a0a04946f2e5711009f727c4cf7c4ae09dee7c4932748c2746e2745109dd127411570f21dc6c2726c2738c09d8e2734c09d8f570d216d6c7306e46ed15703257012166ee72dee09be9271e944b6a72dae2719209b7272c6e72d8f72d6f72d4f56ed21d9f0270900259181f6f56eb00829256e9256e7156e4956e1109b5126f491a9e956daa098d21680956d902012919c8f56d7126e2f1f7f020329052101cd4b01691099ec26d4c17a8c099cb26ceb17a8b099ae1bcee0996f26c4c6618f26c0c26bef0994f0990e26b8b6616e26b4b26b2e098ee26af1219b226ab2041f21a58f56c317298c56c7204f0f0214f0970f0980f56bcf2694b097ee2690b56bae268cf56b922688f097d24308f4334f0978b097ab097ae0978e091b37276c2662b1ee8c2670c266ef008b100811008f12666b56b0f096b21cd6b56acf179eb265ae2658f2656f56ab02653056a91264ef264d0096502649202a322644f096302640b263f056a5056a2b04ccc2636b095eb569eb095cc569cb093d30958b0956c0950b2624b094eb569ab261eb261cf261b026191094512614b2612f2611156991260cb260ab2608f26072094322602b260100941025fcb25fb05697025f6b25f4b25f30093f025eec25ecf5695025e8b25e6f5691125e2b1930c25dec5693125dab5691025d6b1688c0048e25d0b568d200a4c2076b25c8f568b025c4f093b00476f25bf0047b001e1025b8f042f00938f25b31468b125af056871086cf1b0ee5685125a5025a3156831259ec259d0222912598d0934f0930d2592c2590e258f056790258ac5676e2586e2584e25830092b0257ed257ce5672e257915671165dee2572d65dce256ec256ce256b0467b2566cd25651566b22560c255ee56690183ac2558f566702554c2552e56651254ee254d24673256631253b02544d565ed25410466d1253cf565cf724702536d65daf2532c2514e5642e252cc252ae25291565b225251565512520d251ef251cf1b2502518c25170565322512e2510f56512564f1564b12508f250700927165d2e65cee0922f24fd05645217e6e24f6724f4a24f2c24f0d7244d7240f723ef24e8c24e6d5640f091d0091b124df04665081e6c563d2189ab563b224d2b16d4b7236d7234d16d6e24c4d4662d0911224c3265c1224baf1c78b1708b722af4661224b4b24b2e0260e563321a7eb04dcd24a8b24a6d4546d24a2d563112498d090b2090cd02e31562f1249422492f2490f562d0562b2465d10902f465925628f465514646d46512464ee247aa2478d1794e2474d2472e56270071ce562300804b464914646e01f2f246222460e245ee561ef08f9017aea2456a2442d2452a2450d244f072150244aa2448f7214f2445108f722440d243ee6f7ae243b0561d10804d2435056191005ea242ee5614f242ad5612e464314640f08f2f46193659b26599208db2659726595208d7255fef55fd045fcf45fb0240ab55fb100e4e2404b55f7155f3155f1155e8f42c900896d089331890a656aa55e2a55e0a55df0656ab7be0b23e6f23e5071f9023e0f71f70655f023dab0046b23d6b0544b55d2b0046a23ce871f2d45c521682b173eb23c4a23c2b01f0b23bea23bcb55d1123b8871eed23b5108711177e223aeb55cf223aa823a8d55ccf55cab23a28086ad239ed45bee55c302398d0864e086102392d45bae00d5016828238a8085ed23868085ad55aef23808237ed01cef237af55b4f2376d0854e2372f55b30071cf236cd03d0e2368d0348e236482362a2360b235ed55ab1235aa1930b55a9019eed2344f2350855a4f55a2f168cd559f2084cf084af559d00028819ee816d6844b6d00268002a82334a2332b2330f5598f232cb559512329208472559312322b0843122feb5590b081a808188231680840a558eb039e8083e8230c804f0a45ac8083cb558885584865553003885581155728557ce557b10830e0382d082b071e30556f15570d22e8a556ab71df1177ea00f0b1714b0816a081500812b555ca22d4a22d2b22d127bd7222cd17bd31554cb22c6722c5071dd02292b22bea22a0b22bb15555122b6a22b4b22b3207f5222ae722ad14595122a8a22a6b55532554f2228aa229eb5551007f6f22991554b12290a1894b07f4b228eb228d107f51554912286a2278b2282a2274b227ea81d6b227aa81d4b81d2b07e9281d0b07e3204d120247207bf207f320709207ed207eb207e9307e9107e3307e317bbd37bb3181c9181c7181c3165373224cf0778f551af6533322450011d0652b3223ef056cf223aa221eb2236a221cb2232a71d8b1712d222ca71d6b5533107731553110412d552f14573171d0b71ceb00262077324575107bed5523000e8e04b9106450551ae5518f5515207af207ad2550f2550d221eec21f8c21f6c032f121f2c032ec07a1021ecc7ba700426d5508f455cf0796c2192b21deb71b0b21dac71aec21d6d078ce0266d21d0c71acc5506c21c4c54f6c21b6b71aab078ae0786c21beb0788c6504c21b8c0386d21b4c01fac21b0b219cc2198b00e6c078330780e077f321a2b061cc219eb4548c077cc077b22196c4546c077512190b71a4f218cd0540e0770d077332184f217f071a10217ef453f00760e075ee217652174c2134d21705216eb216ce216af453d0002ac216452162e2160f075d0213ee215ae2158f07572213ce54f122150b54eec214cb54ecc2148f075702144b0758c075710752b213cf7198f1cc2b213652134c2132e2130f45390212c7212ab2128c54eb220ee7212272120b54e9071967211ab21192073922114b21132074322100b20fc7210b207412452c704a52073900277020ff2073324524b04a537188b54d7145212025f20038554d4b20eb10527120e6c20e51072f120e120527220dcc20daf20d8f451b0072b00729020d0217fac20cc21d12f20c8f20b7020c4220c2f0727020bef072504516e4514e54cf10723020b2200e70002e220acd20aaf20a8f4511007150071107182d717cc717f10708c0032a07033003090283006ef006ed00032905d6c2089006eb016dac54c502081004370207d005f3006e302076c002cc1894c06d9206d720024954ab1715d0647f01b42a647b0715d10146e1bcaa1aa692058a16daa5498a167091fbea1fc701668a04b70646f064551002a971589204097b5d20689103b115490a548f217baa00289003c91a9ea202d003b1081912047aa067722022f54750201ef54731714492018e545cf54710546f1002c954672066695462f2004a5455203eea0088f5452954510544f11ffae1ff90643f01ff4f544b01ff0f544910650f1feb044b30544711fe51064f1713ca0644f0200f5445054431003897136f002e91fd0f44b1254351712ce6430e00269062f11fc3202b521672a1738a1fbaa1fb6f1fb6a061af1fb2d6420d060cd44a12060ad010d3449f216c7002f121fa0c5414e1f9cd5412e1f99105f511f95105f3105f0c449cd540911a7ac1f88c1f86d05e911f82c1f80d5406f05e711f7ae1f791449911f74e1f7314497119cee53f905405005d4d1f66c1f64d05e3005e0c1f4f01f5d1449511f58c1682c44933448ec1d28c1cd4c1f4d1449111f49205d921f44c1670c05d4c1f3ec1f3d053f701f38d1f37053f501f33205cb21f2ec1680c1f2b205c9205c6c1f25205bd21f20c189ac1db0c1acec05bb117b0c1712c53f0e53e6e057ce4484e0084e7b1337b0f300ed2711d1057ee447f01eef053dce1ef0f1ef70447d11ef32022727afef816301edb01ee301670e1edf01edd002971166ae1edd1057711b0101ed6d0552e01fcf04f6f53a6d53a6e04af1053911ec6e1ec4e444af0226e0524e042f2443921eb8b53aef53aaf003694432f53a921eac91eab2050321ea6b173cb178cb53a704430d05013442ae1e82f1e96f53a30539d05397004f101e8cb04e521e8891e86f1e85170df153910538af04ed34416d1e79070db01e75004eb21e7091e6ef1e6d070d901e6891e67170d7104d5201c2d70ced04ded1e5ad04d4e01c2e70cee0127204d101e4e91e4d170cd104ccd1e46e04cae008ce1e408537f0537a86375063570003087ad901e32d536af1e2f1536911e2ae5366f536501670b53631535ee535d102f0843f2e535ae1e16b1e14b1e12d5358e1e0eb5354f5356f813ef43eb143ed1049f143eb21dfe81dfca1dfab1df90534b11df481df2b1df10813d043e6f0204f1de90534911de4d1de2e049b01ddcf70b91534111dd91048d11dd481dd2f8138f43e70020508134a1db28533f2166ef70b6d8132870b2d16728002c80474d16c6d5334d53331812aa17b0d1daca1daae533101da72046721938f532f1532d117a901d9ae1d98e532af1d94e1d92e532901d8ee1d8ce046511d88e0464e0462e70870045f3045921d7ce43c311d2ce176901d631045b304591045731d2ae43cae0454e04413043ee043d37089143c51043511d5b2633921d56c179ec16c6e1d50e00a4e1d4cd1d2d01d491708311d3d01d431633711d3ec002ec1d3b104311532111d34c173cc184cc0024c1668c1d2b143c320038c1d24e707ee1d212026121d18f1d0ee028f043c101d15000a501d11001fb01d0d143bd11d08d1d06e1d0501d031531f11cfed1cfcd1cfaf1cf92632f21cf4d1cf2f1cf11531d11ce2d1ceaf531b01ce7102eb10429143b910084d1930d1cdaf1cd90707d00026c0028c1cd0c1ccee1cccf1ccb053171531311cb30530f10032b1caf0530ac1cbab1ca4c1cb6b1838c16c711cb1143b111cad143af11ca91530911ca4b0344c1ca12042321c9d204212530711782b1c9501c93143a91041d11c8ce0418f1c88e1c86f041701c82e190ef1c7cf1c76b1c7b070730166ab1c74e1c72f1c710530310292f7ab7004063005f103e12012c81c60803e2f1c5c3439721c58a1c56b52e9003df01c5031c4f0439714395203db21c47052e7203dd252e5052e301c3d002ff117990002430239052e0a03d2b52dca03d0a03cf003ca503c9003c70630a500ac503bcf1c18f1c1aa52d2f52cf01c15203b5252cca1680b4382503b0503af21c07203ad21c02a03aab1bfea00a4b03a25039ca039af0364a003c51beca0394f031ef002ea630456302517a0a1be2e436af1bdee4368f16d6a52c6e00ab2167aa1680a19fca52bf017a8e52bd20028a1bc6e1bc4f1bc2f037701bbea52baf1bbaa1bb8a036f01bb4f52b7052b4f52b2f002c552ab11ba8e1ba6f52a2f035e31ba081b9f2035d21b9aa1b98e52a101b952035b2166851b8ee529f01b8af529b01b870515101b825529904361203550002e5529501b771034f21b7307055000248528f01b6ae1b68e1b66f1b65262e921b5ee17d8e1b5cf1b5af1b59062e701b3e31b5231b511435d11b4ca1b4b203432002a30340a1b4120038a435b2003c81b3af528b01b36f033901b32f03370002e81b2310334f1b29000e500332f020d0528721b1d119308431d11b19052851032cf1b0ea1b10a16c6f17d8f1b0ad1b08e5282f1b04d52810166f1032711afcf168901af8f435301af4a17b8b1af0a4350b0320f031f0031ca031ab17bea1706a1894a1adef433f00030a1ad8a18eea703ca4338a1708a52751167ad1680d17bed1ac6b1ac4d1aad01ac0d02e6e1ab0b526ce02e6d0118d5272e4330e16d4c526ee432ab02e107a94e02daa0024a002aa431ad1a9aa002ca0026a4314b0036a1a74b1a92f1a911431317020f80eaf1a8904311016dad1a831025f11a7ed166ad1768f1a76d1894d02a521a730700301a6ed1682d0204e16d6d1a66d179ed16d4d029d0029b3028f30280e0284e17a8f42fef62911523af1a4f242f721a4ae1a40e5238f523505232f1a40d0270f1a3cf1a3b100d715230f026d0026b01a2ce1a26e025cd1a2b01a291025b11a24f1a23242f12522301a1d242ed2522110256e1a14f1a130025511a0ef1a0d142e91521f00140f5218d521d06ff0d024ed024d2024b0024900246f024500243000490627b30238e0232d022f019e7142db219e2f19e106fdb019c4d5214e42d8f1740e022b219d305211119ced19cd1022d242d4e166f0173ed6fd6e19c1142d12022516fd4b199ef19b706fd3019b2d1790d19aef520f062770021f242c9219a4d5202e6fc8e178ad6fc6f020b11995019970020111993101fb1198eb1982c198ac1988d1986e51fee1794b1980d197ed51fce1738c1978e6fc0e01c4f1906d1794d194ae196ce196af51fb01966f1965142af101f1051f911688e51f52193f1166ed1955142bd151f10167ae01e2f51ef11948f51ed01944d1942f1941101e91193d2007b21938e1688f01e4e192ce1930e1680f01dee173ce190cd1926e1924f1923051e90191ed191cf01d921918e1917151e7101d6f1910d01d5100e0f167ef173ee1794c42aaf01c2f18be518fe518fd2626f201c0d51e3251e1251df251dd218d52002ab7a611017d3018b30188b00deb00c0d0186d0178b0176b51bef0172f003057a61218d0518cef18cd1015f118c314296d00245002b3429520036518bd14293151bb218b7018b5200cb21688b18af07a5f00154d014f1014d100fef1672d18a1101491189d1428910026d189717a5d1002cd013ed002b2188cb188ae1889051a501884b1882e1880e0120f187cf187b151a311876b1874d011ef011d20116f519f0519cf6236e1866d1865100f911860d519ae185cb185ae18590426f20114f5198d1851151972184ce1738f1848b1846e519501842b1840e183ef5192f183ab1838e010b11834f519100104e182eb182ce518d11828b1826d518ae1820e181ce181f200fd2181b2426721816d1814d1812e1811200f92180ce180af1808f1807000f705189100f0f17fed179ae17e30173cd17f6d5182d17f30425d117eef5180f17ead517ef00e4d17e4f00a4f6f8f017ded622af1738d17d8d167af17d4d17d2d17d0e00dcf17ccd00daf1668d17c6d17c4f00cef1668f17beb0038d17bad002af0024b17b4d17b2d00d0f002ed0030b1788f517af002b100cd2179ce00c2e179ee0038e00c4e1798f002711676b1672f1790b1668e1738b002eb1738e6f84f1712b16d6b0028b16dab0026b177ab1752e516ae1774b1772e1771151792176d1517311768e1767100a511762d1760f175ef175d000bb01758f1756f1755000b901750e174ef51712174ae1748f1747200b7217430516f2173ef168100026f00ad3002ef1732e172cd17310172f200a72172af1728f1727000a101722d1720d5168f00265171ab516701716f424b1002ad0024d008ad0088d515920080c002cb0038b1702a1700d16fed16fce5150e16f8b16f6d16f4d16f2e514ee0026316ecb16ead16e8e16e6f514cf16e2d16e0e002b051470007cd002ae0070d0024e0028d16d0316cef6f76f16cac5142d006ac0027216c2c0030c16b2c16bcc16bad16b906f73016b510067216b0d16aed16ace6f6ee16a8c16a6d1680e169af1696f169ee169cf513f0513d10062d51391005ec1690e51350423ed005ae0058e0025000570005500026e002f0167cf004d0002701676d1674e1672e002cf002ee0025116651002ce0024f0049300472

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (20*i)) &&& 1048575

private def growthGroup4Data : ℕ := 0x211a42320003049bd70020002081eded4010240000f512a0054040106079c12800028039bda00120100418decc009008020c6f62007c06000637b0003e030003000a80150140016006d447006000e050a0a14c00006288c003603000301428285300001ca221445003000e0032007c010207a888510e024003000f801f082001e005000f808040f4230845c05000980190024820002c00a0012404001611e81e1202000e08f40b21040006057702dcc00002423c03c2404001c11e0164208000c0aee04694000058bcf179e60000385e78bcf001401c005400a800a00e003c367c804004210d4218028004d085a10b0140026006c2aba02000e0036018d040006287450e4028004c00aa873404001c007000a811000c002aa1c5040006001c002a044003825d021c004082412e812b008041200242c9409000730ed61d806000300090b250300018841908400a001361d427f00c000630e7044e048003800d801b014002215482580080411002e2c680900070015002a028003c2a9021d0040822005c58d018000c002e005d04000784ef18c4140004c7350bc60120020006400a00a000a13f427e80204088b121624028002d42d801e0011022006400d802020a50b200780044088019003602008286a60d4c01400142224444804081116802dc00082080e6a178c00c00406a60d5208040142c40735042000a157e39a8050009001b0026030004800f20e20100424007800f00104101a98005c2100050013002602800485a20b4401400202cf459e80a0010177e2efc05000580190028028004000f801f01400120080010030000b5018a03000a00a280c5018005004d406280c0028024004c00980140110024004800a008851b0a3600500383ac87590028018a031406001401100400080180004403a8072005003a01c40370028018832d06580a0013003c0064014004801e0028022002400b801701400128321064180000e09b100c421000708b81170600003000f00200018010005400a840400e002e2bd421000700200040600005000f0b6d084001c00785b6882000e003c0078600006001e0026120003000f00131100018007800f0c0000e003c0054210007001e002a208003800f001e01400263548009806000a0026354806000500190456808003800a055f41000180080010001400a1aa6004803000500121aa6030002800f001e280001c0048009001400e6e9d00a0410007374e6e9c5000039ba74027104001d0095ba5802800e6e96dd2800a00740266e9400a00380100ae8104001c00803d3882000e15bc35380210050013413a00808245738ae700404262b9c5738080213004039a8801006155c1cd440080308ce919d0140026827104d80a00130040008001400400200040022002001000200140010004d04d0080209067c35380210050014003202800285a00e9f00c00202cdc59b8040811002e3a60101006001716d6080803800c801901400240d401a800a001116702d0006000820844106028004000980130840012004c00984800090040008005000500130026028004000b104709000122b6c56d00a00132f1e5e3c050005801f003e028002db9ba7f71200012006c00d80a000815a42b440500098016002e180004d84100130120018c204009803000e2ab84684050009206440c6028004902ea05c014002639a874f848000c1cd42ce02100070b6300264400048563903b05000182b1c59a822000e002c005805000480131eb420080407308b3d0a00026006400a00a001100240048050004843c015e02800247ad0f5a0084022004800900a000b002a0054050008a03e407a02800440098013014002280e501c00a001100240048050009b066350c044003800f0d9f009001020b855981800094c0c9f652000058012002406000240098d9f00a00100080009208000f002a00540c0004801c0028060004c0100012420001c007000a01800121b3e0078004104178f233a008104c00a079c210001e00703ce110000e003c367c044004001f003e060002c5538aa60300026c17182d910000e00382f3c8800070102114a001204d00780130a0001c00705b580c001200282cd00a0009200a0026120003c00f8bbf0041026004800901800111a982f041400058d4c17820c0002cbc7978f030002235306a60180011003c2efc010409801b00360600028059828e0300022006c00d8180011003c00581020058016002c060002c5c18bc10300016007000e05000136dc42a79004005801b002e420004000d8b350a00020c12d825041000f0028004d40000800160024c00003800a00163000016312062400600121738004ca000078b35002648000385ce001322000222cd40099080010024003b8030009001e1738500003c00e00170a00024004d3d30208012003c00782800040c621fc8004204c00f001e0900010c0e06cf80804133fd6367c048008001c0038044002800e001608200142e7059a0c0000f166a2dac5000070b35002428000385ce0b3712000222cd45a2088001000280050140007801c0038140003800a00140500022007000e05000101bca2efc0024098b9c1738001803c59a8b35000c01c005c5ce0c0000f002c2cd4500007001c0028018004809000ee00c0026004800ba100010002c00590800090d983f9c004204476f1fcd00210204674fe600108131b707f2c008409001b14fe802002000d8a7e4010010c07580e080020b0024007d080008178f2f1e001082c6a60d4c0008416005c00b0180009002e00580c00058f5a1fc840400246a70a6d0800826004800904200102338c0200042098a62002c028004c59b80120280026408d80300108130040004c208005001e003c0c0002000f001e1100010166811a8c00010003c007c0012080d521bec000882859b801210010223b7876f00240106d3a00590080040d4f1bec04100286a78df60108014005800b0500012002e005c0120080b3d3f66020084cfd7801e0200826004c5ce000c00f1a9c35380011050b6314a0004084c00900120008416004c6a98000c12002c2efc001409887a003c000484c21e801b0002426004d3b10400210002a00700c000900134ec0100083c00a801605000242924009040020700249d7420010800150038060004d3ad80220102024007000e01020134eb20088040809001c0038041004c07d275700024240088826822000a01f49d54000909002217ae090002c009801360000202e245c4802800d004429100802090c481712020104801100120002428008800900402140024104c02080a00120a9001040500110a400400824007800c802800d002c007810080795ba5fc00440034add2fdf042001a00880110c000101464bf780a000580220044300004d7ee826a0082016005400b200100b3ed07da01800068bdf17be00420346250c4a002101afee4514001100d7f7028980088068015002a0c0003400e001b02020202cdc59b8300011002c006c10080789a45f88028002800c8a1e001101a2cdc5e6100080d1714004c801006801800300021030fa78bd40120022005c00b828000d31fe50600084088017002e002103000c904d20400140048009009001102027c60002109001200240410044826904d0c0001827e85c5011000d3e7c318800060980190030050002c6a60b8a022001a004cf9e000880d18942e240084068bd8171200420341bc80190000c26004c00c8000612002c00580042060b3d167a030004000b001600408140060009880800c178c7c801400058df63e3e0a000285ec1f1e050001a3a7cf8e828000c029c004c820008814e002640800440a7001320200220538009900801100360078003009001b003c001804400d801e000c026006000f200200b00360079001006801e002a80400345eb80180081016006400d900400a00262f182200090bbf177e201004c009001e000c022007800f0802011209a3a7c084006104d002e10200306b70d6e0208018005c00b824001302049bec12000980120024090004c5e60bcc0180022d8cc00f240000f6c680065200007af8f13f804200300098bd8082002435306a700060131a980064018005001b003c040804c5df89d90104026413400c802040a002e0078204006104d1aa410800286240b370a000240054009090001118c47b8c0280098c623dc4014004c6fb0df60300014be0c6a988004113d3c2d0400090700140028c00001c011002220100240088011082001300440088404009904d00242020030826904d008042437945ce048000f1cd42ce02800070e6a1738120003c4ea80190042014413400c802100a0344354c10100901a21aa610080486a70d4e0c0002606887358404013002800700c000900140028180004800e001c0c00024005000e01800130038007030000981a21cd6081004c74c0e980c00024007000e0600014002800700c000a001400281800050009001300210180048009801040a00240048008406001200240041028826904d00208147a3444e8040212209a00640180050b391b42000303c74a0b39000181e00580090a0000a002c00485000060017002c06000286fb1e5f0004822353cf2f00024101a9c7974001209904d209a060003074f903b0300018005800b860000a2c7a3a6000c0061e441d30006003000f001e0014022004c00b0810011003c006c012008801c03ac0c000480eb00170c000242ce400f090001016800078600008104d209a00420305b18b3d0400426006400c80c000b0032353802100980130026004102800f001e082001e007800f0110011002435380030098d4f1aa4004102881d90b4002101826b04d508200131356413440400980190032004102800f0014011001e005000e018000a003c007804400580120024014003800d801b00a001400785ce001800f003c2e700240078017002e014003c00b8017000c0263188edc0006013115018ac18000981c201e80c0004c00b8017000c0242d10ed78120012166e76bc090009010c0686048004c2b301930240026379400a008040a118e007000030988390038000184c4c700160000c2624dc00b00006136ba2d740005006b5d16ba000280304c700160000c2424dc00b0000612003e008000500780190032002803400f801e001401abc5178984800133b26764803000980190f38050002400c079c02400120048009000a00d002400480050060c623b12120004c1c2838600c002666f0ec184800130040008000500980191312010104800c0989004082400d04c3806001300300064030004801f003c00280401b982eb00c002405bc0b7800a00d7ee2fdc8005009002000400c000447f6100906000240080010088001300400080400409801f003e0028034eb78bd401080223f9000b88100135e142d8c820008af0916c640800445e600132000422008000c811000800400064108004001e003c018002400f0d9f0030010004c4bb0020211002625d40201088015002a018002800f801f00c00123f9000904100133aae3120042009001f003e100205178207dd0060014bc105b0805000a16e0753c00300800136b62001803c4b3001302010200055ad800060103a902f741020078bdd17ba002803cea11d410000c26007c00f806001312c4318800820990471fc8002104c8258fe4001082600800100c0000f3202411c90000499012096480002400c8019600001a006000c300000c166e007c1400091d22002e082003c00980130420022640400e0108009104c31880402098bd417a8004204400f801f1400022007c00f9400010003e007c5000098bdd1b42002803c00b801702004202ce4009000c00f129e253c040409801f003e600004400f801f2800024007c00b800a00f003e007c081005094c004018000484a488d4002402625244a5801201316e00b701080098020004001800204a28944030002641e4e758010212128024fc0050099ce3384a00408480098013030002000800103000011002e007d0010050017003c802002000b001f4004014005800f2008008002a0054005007801e1152008803c00f08a9008401e007800f800a00f0024366002100780121bec012003c6fb0c620028026247400b008200f00382f3c1800070b6116c2300004c00a00140300018005000e000280d003800500c000680130026008803400a001c030001a006059b980001100260070080108001c179e002103800f8017001401c004c00b020020f1200004c0201089c5f38bc002803000a00143000014007c00f820080e38b6413400500600130028010082000a001c0300010004930a020200c002e98501010060012002e3000030009801c0080410007c00f80104131b70467000410410b41b3e0028030aae00130014018005c00f80240130fee1fdc120009001c1cd4002803000f001e0300010005c00b80082081b304670004104001f34e0080084800b9c3f0240010007c3bf80202116acefd0001100508e30040008082047100200040410007c00f8020210003e69c02001090bd417a8011004400f9ad408004261f748ce8010813002800700c000480200040060002000a00140300012005c009810800c11a8234c400209901a206e06000252ffa5fe400801a00800101400014002800504800048020004050000384670bcc2100022b9b8465804200e0026005c2001090b441adc00028405b50013108001c005800a80140125cd02d8c801006ae6816c640080380708c6200280262d0000b84200100344068850000988a5114a280004c21601fe01080100b100ff01040080858124804200402c40924041002021601fe010801410b0249008400a002a00540c000502c403fc04100281620492020801410b000a012000a085800500a00050bcf5cb202100285e7ae580208014007000a018000a002c2cd42020090b9e179e048002800b8bcf0280014b9480a0010020a00280e68082005001c0028050002000980130208010007000a014000a00ba004c0801052e475c8c041002800a801502080142d8c00b000441217383188008409801e1b3e042002059b801c2800024007c00c00108130026004c0c00069bad37584200020dd59baa210001a006000c0c00008003000700a000408b05c4e02080285b1801321000242f300099000811168822940022080016002a00420497110b632100010038463100108131b3e004c401005001e1b3e202002000c00e90180018005445180c000c0026005c2002090b39002c080103c6268bdf005001a005000b8404012002600484002088b610030012003000c0b61108001831345b0802800d209a00600240060b8a002420800345b08013104001a226c00980a000d1132b834050006801f003c008803800f801f009001c007c00c802200e003c0064024007001e003c010204c00f801f0048026006000c0008813365a20980204091b2c1b3e0090048d95881f00110242208d950006012003035b842000500192ab8208002000f87f4050001635b8826800280a1adc004c014006887910f6000a0346cf8018008401421e443c000280a6a14d425040005b5086a0e820002da81b5064100016d415a82208000b16c600788004090b63003e40100485b1801920080242d8c00c1000812003221b040800980160036880004400b801b4800020fc0df80900800d7e04fc00804006801910cc220004c00b00144400022005c00a2400010002c005c3000060019360e404004800c9b0621000242d1000992000125bdc21748010093efa69ea8800045f7d34f4480002000540afa002012003c0078024008801e003001200386fb1aec05000143660d75828000817b06ba81400068e9f35d20a000300ef00152080022193c00a902001102e800548040088855002a400804400a80152020024007800f8004811003c007c002409801e003e800203400f8015401001a007800f880080d16c62d8c1080090013002608400486b700180080814006400f1004008002637d82200090d4e1a9c201004c6310c620108026004800f8004811003e007c4004089ae30024020084caae0e9f0204018557000b840200c002e005c2800060f1c1e38041003000a80194040010004c00980c001116c631882020098b630026480004800a8105420001afb9c00fa40000f7dd00065200007801900308100020d6a0c4d0408026b75d6ec010200c00262f602040090d9f233a001204c6cf80190050010353840f80808132ab800640101040017003e1008030aae119c08400101b38367005001217982f600280088b631890001204800b0b39240001e1b3836700500110026d2f400a008801b0030014004800d801b0600024006000c03000120036006c180008801f003e300004c00f801302800166a205ea0060011003e006c0110090b370024240004459b8bd401100221fb83f6805001216882cf4c0000807df003e000284c82680190008826004c00b0808011002e0078003007801e002e008203c5b82da811000262ce45cf004801302922f30024009955c2ab8002103000c8019018001400648ce80408130026004c0041040012233a001204c5a00017090002068248ce80108130032006400410405a40a8a082003c2d20545041001c005c00e09000090024007028000487b20f62082003800b8017002101a0048009001080d0040008060000a00200030010084c00b80180081024004800c0040811002e1e9100800900120f4680400448d091a1180002646848d080500130040007c0030098020003e001804400e0014030002831887f2020021332002d0400808719e8179e108004c3c5878a03000261e2c3c501800120f10004800a0040787002400480245b180130088010004800a006000800242d1000110819d7179e108004c59e8bcf1040026b5bc3bf04400100026004c20100900130026101004800c0018000c01c468400980c00082034004c0600048015002a040104c00a00140c00026006000f808200b00400080300007001f003e001804c00f8020000c0162e0c5c1800600f049009203000099180332802800207f6198e014001265e16ab022001332f0b55011000980140028808004d6a919760050026006c00da0200130ec617b86000098014002840800502f707631800026006000d902001400262e7020200780131668201003c0098762002801e004c3b0804400f0028005101000900140028808004400b80141200012004800a050000900300060088004801b0036808003400c00184040016008001002080140036006c0a0004855f0eb2a0000242af875748000121d7c3af204000902ac0fe90080048b8317be014004c00d801b20400281d643ae08004130eae1c9020020980650184010104c00a00171000826005000904004130036006c02020980180030004104c5e78b6a0140020005000f888000d0030007c2400080bd8002800280443a4195b020041c65346cc001400816702db4008107194d1dbc005002059a8b6d002041c937400c030001349ba0060280009990100300140020c8080130028010007c00f80500090e783c7008100999012f1e005002059c8014008402046845a088200131738004c00a008801416e0000884038b001900a0026006438a80500130e26006402800980140028140003000e0014050001834bcc8b0280013003e00800030060014476c040084473098ed01200183984c73821000c1cc2638c0480060e6131c004400305ea039804008222f5037b0200411002800700c000800171cd6024003000b8e6b02200180051685812000b0038b428050005801721680240030c658b370a000242f04c64811000e0036006c048008801b0032024003400d80180120018006400c8c0000d003000606000060c481cc204400445ea0e610220024006c00d8060014003600500480088b611714408003400b8012180001600505e0908000b002e00486000070c481890001084800980170880018004c00b842000d0dae1b60030002801a0034810003000d001a404001ab3cc178005000c0032006003000a02dc18c4001084c7358b6100a0018625c00c004040c189a2d840180068019003201800140098012004081a1b2c36500600051d302f60600009988017a80011044c3e0c48000882431dcbc7800240b1680005c200408178f0036004803c35a0492000501c007c011000300e08ca0d80001407001f0d68002403801106a2001401c1248249000300e003e119400880700220a7800480381b00360000601c4684c32800900e2342619000880706a20924000603829e0360000301c004c011100100830b6b35440040800160024a00004c00b00136000024005800fa100011003e007c280003985b59a62002040011001f0006004007c00f80c00020d2e007c0018010037309c1000840b5d0014010201a35305c1810800b002800600600058c483070000604801b8d6e0001426004c5cf001008f00260070000509067d16d4030004c00c00180048022006000c00240101adc0050044006981330260c0004c5b50012100101c2da8009900080e301619d00005088d4c0038042002c00c001c0048024005800e00240121b4200500080478b370cca00028445eb8014012001a5f5c5b181010130036006c01200917b70cbc240004c329865a000601a005400f804080e002a00880204072ca90ca20208035653864c010201a004c011004100e04b60088000c070b9e0c92000284d652808d084002602b00b3200020748c21701000103801e0036006002122fa45e401001618fc322004800867ba190d020004245c48b680400281d7864200a0010cf7021d20400080c7c18f40c0003801b003c006000800f001e6000010008801100180110044008800c00905ac0c62088004400f001e00300042f185e300408111bec37d802040897900024002802c00d8d4c022001400880b580802130026004c00c007801e003c010083c00f001b003001e004c009800220721685dd0002406001f003ec00001c0090012300000e007000e300000803fa004940000980d00026c000048021004228000240b7016e140001259025d18c0000880d00026c00004407e8104500002290f80ff0402002002e005d8000040016002cc00004400b801760000205c44b86800881104d207f14000080012002e200084c00c0b6104800185bfc009890001120802d102400080c6229ae000604c00c0018060001c5b20b64030001158cab1900180042c6158c0024002162f85fc00a0010b17c5ef81100082d88557800c004001c0030050001c3028604006000e180c2bd80900074852007c00c003801c0030050002000b8016014001a005c00b00a000f1680509400840900181680204004000e0b401020020005800b000180d002c0058000c078b40233a004204c00996b31400022004cb570c0001000242da8020107001216d4010083c2f8847c0c0002400585b5004020e002c2da8020107801716d4010083800b8b6a008041e0524b470a0001121ea5a080c0006ac541712050003882c967d1800020b14d1a300050130028005018000980130026300003812c801300c001c00600098500010002e007008080900120024030003000e0b4100c002600585a08060013173c00580300098017002c300003800a0017110001e005c00b800600f002a004940000700150028820004859e801c00c00262f3c00e010400e01dc03b801800985cc16680042039617808d08080260558170200020747fa8ff101000685c5076000a00219c885c440100108fe91fca04000c0b86170802400433900b8280200211fb85c0400040e006400c0060008043c16f00c000380180032018000800f801f00c000e006400cb000008004400880300088b6300265000048011002200c00242f3000998000115842040c1020090019003201800085ec0bd800110223a7c74f80088112b500048011006801816c2050003001102dc0100426007000e00022070026004c03000780190032002083c00c801800c001e00885cf020100f00442cf41008089584284a000881cac214c5000440ece019bf910000d2b0850d800110380170032044001cabb8013110002255f459a044000f16822d0408010990260b1a0440048ab7150f000241016242c404040122aca55780009042bff57fc01200215fdabfa0210010afdc2c0002800857ee39a8044004155e2aba006002000a0019014000e15f82be80480070af815ec084003801f4798006001c00a001901400102dac5b580102122aac02340101099551011a010084caa600141010020552800e08100102a8e0050804008954500384040044aa20b39010201e2d0400b812000e2a862cd40808070412477e020203000e001c420001a005000e200080d00380fe9040006001c07f422000319b5056f420001a366000b02080112a3c2d00020108001c17be4400034a8e0b40020042015980c98c00013179e0058180007001617b0010084400b0bd800804240070009802080e003800581800068b8a16d4400203459c8016041001e00dc59b801080f002c005c30000794c5298a0880048009801406000222da800e014000e034406880180098b630026410004800b0013240001c004c0090108011002a007108000880130026004203800a8017480001e2cdc2a2000500e16c6004c8008091447288c0240040a2294450880020007c00f8090011002e50d84004078b35166a050004074f801310400222e1000988100100026005408040882fd574604800440098015020102005c55d10110010002c004c000c090017002600060489fd93fb042002214709fd0120011166e2cdc09000880160032040204407e80780201022006400ca10001100f00a042200060015002680080449f413e7080101e007000e202000d002e005d200007b2da002802100309f213df1001020005800e204000e27c44f8410040900120038802003000b001644000244f809ef8800810002c007100400700120024a0000409eb93d60401022005c00e202000d002c0059100008b33b002802100309df80130880024141400c88020130a08006420100980190030018004400c801903000202e245b1820021217122d1010010903de570a060004c7f500120420022005c00b800500a00ee8d802800090b631890080084800f0016080801c007800b820400e0024adf40030098b7016e010400405ea0bd404200222e285c5009000d16da2db40280070b892032002084800b00160012012005c00b800900956f01370041009ab71203200280455b810190014020adc480c800a01356e040640050092b6f56dc060002880c801e00120123a50009882000f1782004c4080070013002a100203c17eab69084001e004c00a840080e02e2ada020800700190026000604800d80130003024005000980018120038004c000c09134f269e024003c261134e084001e2cd059a042000f0028006420040780fd00f0100203c00c8019480001e01e0140814000c0026004c0050090bc10026084003899e8c6200030264b585ee802200f177e4c5c0024098013002605000302550e6100c00262d005a00002810167200581020078b63002640080485ee92d6008801e2e785ef806000f0928acf40204078b8a1714002203c5ee8bdd008801e0c7000b805000e0024005c2010080bdd1856011003c6008bdd008801e020400b010400d16c62d8c0028093128003804100354618079020101a2e78009804400f17be0070082006929b17be011003c59c8b39300001e0059093880400e17820050040105801b002802400485a00017088002049189208400812002400710080069244247e200204400b801c402001c49089208400812002400710040069240247e200204400b801c401001c0048009280001165b40050042006923524681002048009001c402001c005c00ba4000122444004c22000900120024a0000395838b9c180001c083c093000300b7c12f8200022073e077c0c001103413e027c0a0002609f013e0a0001308e611cc28000a047308e6280005000c00180a00026006000c0a00013462a09b4004805847308e6140004d189826d001401611cc2398a0001346228c400018058015002a140004c00a801514000268c38239000900b08a411482800098b9c002e100203c238839d4010016006000c140000200280050a00001001c003850000485e6001320008222ce459c88200100024ac04004046801f00440c0003800b0327020201c005800a008400700380c9c101007001c0028021002000e32c7000091c007c00f801800700282da8140006801416d4060003400c001806000220918123030000e08b411681800068b391668018003c59c8b4400c00202f3000a100081100380058001807001c002c0c0003800e001c048001c005800b014000e003800580018068b4455ee100404c59a2af608040262ce45a2140001016722cf46000080c4a17be000c0345b18013202002431888fe000881304ea0afc1002090442088a088004c00a00140a0001a2da859a824000e08840db811000900130026010103800932af0081020005800b008080f17062f182100058021086c008022c00904310240026004c0098021012002410c411000991c81688001104000a821721000102da85b5884000e1714ab400500098b8a559a028004c8c49188018001046388c680c0008002600701004058017003c088002c8c011800180010007c00fb00001222f6aaec081006917a557404080380098013020401a004c009810200e1a982efc01400580130026018002c009801301400162ce45eb8a0000f1a9e353c012008001c003005000380098013010081a44b4896800441322502f7c0090098b35224800c004d54d83e6180001eaa6c5b1940000f55342f7c08100700ee4580108003c5b50016048001c00540090c0000d002a0048a0000680120028108003c8908bdf00240260ee41dc8018014003800700404068b6a0038060003400d801b01800200054009a08000d07b0023840020983da0210200104c047010801800260050009a08000d166a2f7c0a00060385003284000401e900194200020007000e110000e21e442d000a00600180030030003000b80121800026005400a860000e002a005430000680120024180003800900120c0001a2d8c5b186000120026004c3000070013002618000340c9aa7930000223324865180001100240048018007001b0036300003000c8019180001642f485f003000e1cd442d00004460016002c18000085e08c7700011160e901d10180011002c00580012098017002e0009048009801303000242d8c07080408132106312000420900140028900004000e001c4800020005800b000241220fa318800420981a2002e012004c00a001c03000220e605e78180011167a2cf40c0008106b20d4021003482f105d00c001c005400ca02000d002a00610200060b3816704020038829905201080180e1c59c830001116c60b7004100980180030840004000c0018440001e0e0c59c83000110032006403000500190032008103400c001800808182f3000b01008130026004c02200600130026009003410d8013400402200480091010011206e40e4081009101a16800408048009001228000122dac81c01020120056009ca000049037201204080485b58b3502040242e705ce000501116722ce40028080b9e1738001404c00e001c1400014007000e140000a16682ce40028090de5003806000280098337000482437d86a9010080a17382f740044079025002400140408120012000a022005c00b800501000240079001009b2320040800104c00a801211000120c3c010100041464540048002808901e44c00808049524834202080140ad401000060121a9c40680408098b400026280004400f001e02100262d0000b84100100024004d4000050b9c1b42002203c00b80170120020004c5b68404012543a004c4020088da100380402028009801302100222cdc0090840011002c0058000a0900170028003004c009aa11044001a2dc059a8081010002400480810080bcc002640100445b08b6102100182d845b0810800d1cd439a80820060015003204040385b08b6102080182cdc009080801100302d84220006001316c610040385e78bcf005001c005400a200400f167200581010078bcc17980240044009a23f02008200048009004100e17ba2f3c0410078b9e1682003004c5a2001200840202d100090082010002400480600080271049603000405a00b4001800200ac815800c00100558006002020702540028020103415702ad0180016f5e000c004040e7aee005004020681300556030002c00902aa030001a0048154014000e0026004c06000782a7002e0240034153001700a001c005400a80c000f02b6006000900800131ecc01800440ad80140024020004c7b280a00110026004c0600080b84002c081002c5c2001c0500016006c00d980000e53b43d84140005a9db166a080802c00a001401040162f045e7821000e05183d80108007001353b0021003c5cf0c620a00026004800b021000f16c6004c8020090b8418ee280002c00ba21700300262f185e3008801118c43d3c09000980174428006004c5e30bc6009002200dc01b8028013168800484010080bcc0026402004400c001401800282cdc009812001200242cf401200980180028030004079f8c620048026005d1050012013178c2f180410088b44002420200407990b890048024a708137009000d1e542dac012009001c0026002803859a8b41001401c0058009801200e179e2d040090070013002a40040390ff8264200201c0058009800a00d43fa0990800807001c002600480340a38015208001c2e10009081001017382f500810088016002c400804412880160005022007000e0900011168800484020080b6a00280204034009801342000222cdc009081001116c6005c020209810217b0018004c02101020104026005800b0c0000f002a004d8000068c4816c640800486310b6310400262e7000b0300011002c2ce43000078bcf002c0a0003c59b8b3700050242ce059c000901116d62dac0048090b370024200404400c80190240026006400c812000e16d600484004070e94003804100305b18b63000c024004c0098006012167200581080078b8a171400420345b18b630018024004c735003000e0032398405000580191cc2048002c00c80140140016006400e012000b002800700c00060bcc0326080204c00a001c03000162f74643809000f179e00700880070bc1002600c003800b816b01800262f300098802011003c0078060005801b003603000285b180130804024367c00d801200a1c4a387000060800161672001803c70b001e1004020384c709910001003c2006c040405018603c0020202800d801b050001404280f0002800b003800708800050d4c1aa6408002800f0012000302607400e78000c13039637d80140098df8039204400440c781c90220022005000e088000a003c0078a000078b6b0038200803800f21b7000181e005000a088000a16d600484100070da11bca020102800980130080814004c6f2808080a002e00583000070bcf003804010394a4006c020081c2f3c00e004401316c6004c804009001e033c008800c6c58bdd008401e04080ca810041302040650100209816b003000840480bc801800420242f5c009084000b03162e244004068bd70026410002c0c58c4d200101a006000c180000b031200542010058188002a100802c0bc8179040401e35306b7005000a17122e24400406801c00380c000345c48c4d100101a05e80bc8102010166e004840200880130030100404800980130009024004c0098024012003000603000060013002600220480b5a9340280026a4b85c200440135264353c02200980131708200202c6a6001b00208142d0000b840041016c6004c8100090013002600a00494970b840108026004c6a7880080a0026004c0420090bd71708009004001b8b9c005002200dc0468022013002e00600880070018002c044003859b801210040222cdc00908200111a5e34bc00c00980121688600004000b8b9c280001e31340a08082013523e005c42000800130026041004400b8017040401c005800b020200e026e04dc0140098b390024420004000b0016040401a005c00b810200e003800700810070b7000280300040625001401800202e7000b848000f168833fc00a009001200266000040009001201080202e705ce006000f18c433e00440098b7016e001100400098013005002033ac59a8028012002400480180080b44002420400405b80b700060020007000e3000012002c0059800009010d02180c0004c5b50014010081a007000b0300012003800581800098bd4199c084004465d8b39008801e32c40098050010166a005818000700f1002c028003c07b00170220020004859e8180010166a00480280070b350024014004059a8016041001c2cd400b024000e194e00480500078b40002e10080406310c620041026c4c406c180001162600350c00008b12c01a660000440690046208002202dc0689100011625e0330c0000880ca0192404004406400c72100022318c6318300012002631800210078b630026400104805480a8300001c004c009180000b18aa3150c000088bcc17980014045894001401080160288050b00000f428285002020098c4a170820200406250b8410400202d105a2000301018902dac01400900170038040803546a28d31004020026c00b882000e62460058048007b123002e204003d88fb11e104001c2f74615804200f18022f740210078081002c04080345b18b630006024c46000e010200d002a004d8000070012166e600004459b801328000242e78009804200f17be00700810068bef17be010803c5ea0bd4000c0222e7059c809000f16da2da802800700150026c00003c5ce001700240260054009b000010171400480440068b8a1714022003400d801b30000282cc800984080121664004c20800928a2007402100345ad001308800242d185a28c0000e16882d006000080b43168430000405a00b4018000202cc80098420012

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (57*i)) &&& 144115188075855871

private def growthGroup5Data : ℕ := 0x3d837b6404001c1ec1bdb208000c08f43a61010007047a16d6820003023c0e98404001c11e05b5a08000c4226f478808004a11017b8402002108794341400010077400da20000a1656c3e08100070b2a177e4040030595b0f621000182ca85df901000e0892f4650400060ab961e6820003000a8bdd420001c23f8009a02000e11fc004d040006378a61de8080039bc48bdd42000181125e8ba02000e002a2f75040006001517ba840003143530e9204001c0670009a08000c6f04841c880006286961cc42000300ce0013404001cde0907e110000e4206c390804004286819944040025bba03e350000269f4907f110000c4fa483f488000737750a92a00004e01f0bdd404001ca18507e110000e04b22f7508000709c21bec840002020f8df6420001001446fb2100008027637d90800043d087a0e480002de833d052800014ddade8210080116ed4f40c80800800151628900002800a80654800014dda53f3a20000b6ed0a125200005376743b08020045bb3285f40200202c3542c201001050ac2d10900005a8551688500002942a0d532010022a14c6a99010010002e006d2000050b0d1bec404004142820e12100018a13c00f20800120e202e7884000630c3173c420003000a8bdd404001c15285cf108000c618061d881000504fc002e808002d41d13702010010a0e49b81008008002a008180000880150032900002800a8014480001418910651000812507083288020093760506e8010031bae3cf44100018dd7c581a00400c16042c052000060015418e800803857d0af94010010051d062202000e15ee00810040040015002e8020021bad001e5000026dd6800f3000012506082f0840006282f41764200031bac0b412100018a0b4579a02000e50582bc9010007375900268080039baa20aa28000142bb8009200081008782cdd00800480b3166e80400241c60b6d41000182ba000f200400b0f4e0079002005a816413c402002000ab09e40040140054009a00400c6e90a05101000737475026820003012f00144008018005584c200200a5014826480400400151682c00003184b30902100018dd1184aa02000e002a3549004004001516da820002800a90b44040014c245848108000c6e82004d01000703801a9c4020022105b08d104001c14bd049902001041224ed0500006420a6116220003104893b4140001cdcf4d7a90004125008004d2000050015002c820004400a801640400220625043108001079c6820050000527fe0040900004903b1c2614000140054730a080008002a2f05010004017f16d6400082c0fb8e9820004169fc9e6d910000b002a004d040004001500268080021b99205f2008016047074c202000e6e5e8150802005b7314fde9000041b9827ee4800020dcbd02a101000940a88160440005804416d68200031e6a204e1008020f34d02588040114598005d020004a7e6002e810002db9627e4404001cdcad3f2208000c4fc6005d020004bcce407840200213efbccc220001708185cf882000b840a2e7c440005801516da82000321010b9f1040016130c5ee201000e156ec19108000704c317b8804003e00a0013410001f004c009a10000e003c0049004004401060bec00003800a810240080162a9182ea10000e002a040980000780150204840003800a8102600001cdbf000e2020013154a9f2508000736fb0028808004c55227c9420001c9f21007108000f4f8a802488000736f400248001045e560bb410200209ef474510080114f76006d20000500170036900004000a8020440001efff82ada800010002a006d1000078a991708804003c4cc9ff440200122a545ce20100096db2004980000700151706800804800a8bc14004024db40ff810100094f4ac104c0000830433fde4040025b6900135000020db44ff72010009608035388040040015118a804002400a801e410001e00786d0a0080080556005900800503a1002e8040028481055b5000020c0e45b1920000e03c0004d100009001518c480400400f00013440001c2a245ce210000a15102e7120000504bb0024c00003c1b00013440001c12ec009300000e0976004980000885460026880003825d801260000200aac009a40000f4f2c3538c00008bfe70026900003dff30013440001cff94009a1000117fc8004d200007bfe300268800039ff100134200022ff84009a080010002a005d002007bfe0002682000404af001c40100222a1000a20080101430005d004007844a002488000393c78c4840004140048624280000a4f0c312100010580121890a00002dfeb301a500001620586242020010002a31dd0010050a724f0280200203ea8d4e400801000546a9201000914e0c0190040040a6e1a9c80400200098d7e2200010004c5a210800086020c03c80010402a4002490000280720b442800014c0346dc140000a04281cd1100008b6ac1680800082800a8c77401001012205dfa00800914ccc021008004801e1a9c80200205328d4f2800012006c5dfa0100096d3e0d01100004369d002c804002052c0d4e600001000546a9b00000812c237d920000808c51a9c402002c2378d4c42000109dac6a710080084ed435388040058a54003880400200ce801340040141dc4009a00200b0b342cdd20000781de1b4280200203b991804004014f1d4fcf881000a002a2d8d00100500152f1e80100280ed9fa24010016037063130000120f0a3189800009010f189080008413ae0c4848000209d68624240001000309d6102000580194eac8080029fe21f8c4000420ff0c52320020127f84291900200900164ea6880003c00cb6844040014da0c88c10002106cfa4460800107b6811712400081db3f80184000426d9e0fbe94000074e942765000809055a1672840003451b0b39440001a28c4512a10000b002a0059000805afd73eda400402c23a8a2d400101611d4516a00800b145e2d010008058a2e16e0800402dfde955f400201ad9ad7eaa10000d002a28b180000836665fa6880003400a8a2a600001e05d53a0a20000702ea9d01080003bfba16728400035fdb8b39440001a9cf01ffa0010120030d981020005806e07fe80040445100b6340100209ced7e4900800700262f18840009273a07fe800404801c8b8a4100016287c85a208000a003242d1010005001521688200029b2c8bd7400802609e816f208000b4e707d5c82000585d41438808002850d80124001016bef4ae9140000b00ba005d010006afbb3ea260000280ef8017408001800905eba0400113e9c7d344004068a1617ae81000457db15d22800016017400ba00800d5f682f18820005015b1890a0000300fa09d940800269bec6a9900200d05f2006120000500150024801002a0ec9f432001022f17cfa0080080d78bcf1744010058019090a80800282348b70440002225c05ea2400010002a2d8501000527231a7640800293900d4f20100189c8881d902000a03127cb4810006b645002e800804db218012400402600544ecb00000d10c87c9c8040068175003080200300ba8018404001424585c5200080b002431dd400006827516c6420002c5010da1200401a1a146a7100040c002a413500100980151adc80100304ff8da1200401a1a14735900040a04e63a51010005001516c2801002800a8e944200014d8cc00f240000f13fa7a4888000689fc1cd6440002846e801340400147c20f83840401013f62f5d002005067613b28008035a6d1e92202002227dc74fa40000a3de03e5c4100052f3b168040200300a880164000818d898f72120000e6c4a040900800780121890a00004400a8d53400082227a4f70a00040a13ce39ac80020509e61cd640010283db801340400140064009a02000a6c3c279520000900151cc28004029b0e0b3820004240d9400ba000207002a004908000508dd002480800293758b9c20100180054009208000a4dd42ce081000526e9173840800283dc801740400149b9cbd810010115ee03a7c808005361500248040031e171eb610008149b98f5c900080c4dca7ae080040641c45ed62800038f001af518000200e3c00ca00040a13909b4d20000826d23d124040035b073c2a2010022271874a208000b002a31dd00400600160026880003db053c282040022005463ba02000a03322d8d100007801518ee80010282408b63440001e0664009a20000f0902004d10000788dd003880800293688b392010018bd64629080800c07502fb0900006a6d016724080028009993a2001018004c992900040a00267950800205001501c280020300099e49200101826f85c2200800f137c2e1101000789bb178c802003c4dd0bc6404001e9afcd7a9004011136c0079008008bc0c31a62800029e048bc62200014004c735901000a780e37d888000635f0209a4040040009904d2008020004c82690020105e882d00810007b5e900248040041e018df91040020bd045a0101000f6bd2004901000802901b42820002d79e1e0f0820018004c6a7101000c5e78783c2080079e0e1bd4202002c0a880164000814d7b0009a0080126bd2004d01000935e8209a4200044ef99af51800020005485a200040a6bce007900800826b1209a4800045af3801e4020022fdec00920008107ef6004d0004088015002e804002800a8017408001414204cfa08000a0a10268504000526ab1b4250000413550da128000202669794210000a1334bc9d080005017d0030900002c4cc801b480001a120000e208000b09000059040005a69f1798440004134f8bcc240001eefe0ed80a0001177ee76b060000803b5002480400284cb8012402001cefd074c101000a13223189200008099118c4900003c00a8990402002600545b0a0100130ba07671100009898c1890900003c4c58c48480001e9a55df8a020013002a1851008009001518c482000481ae0c4848000269a485b194000100dc8229580000489845e1e800804800a80206000010efa0ebb090001077d075c4500007a67d00268010049322990150000220054823a040011002a412d010008a6731cd640800353390c4d208001899c04b8a8000116b6a75548200060015209a80400213331d47202001099945f090020094cc875008020078959002e880003c4ac0012440001e2080e9ea00401312be411d002004095f1fc880100203930012480001e74d0e9989000116b4e1e9d00800435a316e08008035deb9a3c100101ad69000fa1000096b462dc1001008bbd63a3a200803400aa65440200260055329a010012002a994900800880154c9880400417771a2b120001299406dc110000a77a0409c480004894c39f248000453241cf7204001a991ce7b104000c002a0b71100004bbc939ea400084400a80194400012005400c22000096b3073c8900008aee339be401003c45880164008022bb84e6f900400e127a0059002008bbc139aa1400041ddf9cce110001407f08c0200200a03f836850040040444230080080282220da14010010d63176ca00040f002a4685001005358b5dae800103c00a8de5401001020806cfa00200f03f84685001005044423428008029ac3aed1400081c1d1c6a9200080e002a460100100500151b428020021fa68b34240002224c46b7200800812564601001005092a00288008028494801c400401424a0a291008008124e2d04804004092600288008028492801c40040142490a29100800812462d04804004357f12448002045fa4bf484000422eeb8e58080200d123a3b788010070543002c9000021abe0b8920008200e9c009a20000d4c5a727c800208262d3938400104048d1c7f20010202468e3f1000810391435946000060015002e840003048a8bdd420001a245000e202000d077298b12000063578233a80010393150b392200010071059ca10000838ea71b810010426291682420002806e0b41400041010d08cea00200e4c50ee88800108001338e0400082000a801c400102209685ce24000084c4e2f28900004090738cc8100020482119d200401e240c8ce900200e1204240500100600d00026801003000a801c400401c0055310202000a11f046748010070820003e801003047a8d524040010ba7574e10080096ade2f75080007261a1738440003930cbb9b220001c23b400fa8000134c2e3660c000079c502ab8500003974b1c4e180001c9858c76900200f10dc5570c000079c4b3462200803c00abb934020022d5a9dc9a0020114c242ce0840007a612173844000397471a11200101ed59400920040106aca004d002008a60d2168808002930610b44040014d599dc5202000a4ac068bc810004bf3f77068010041ab11c2f2008020096c00e220000904b60051100004a6040026a000045ab08b442000822d580009a00400c4c0639ac8100052e7f3842420002429188d6400801c163800b21000095cf8706c41000526021fc8401003973d0b4021000120928009220000c5cf07040840004009b21688080028da98d37110001800f43aba04000911a234dc840006355e0bdc8010035aae8757400801ad56cdfc208000d5ce02dac80100685a5002480080397370db8200401a2050009200200e11926fe1001006a5fa166e500002000a8012400101e6fd8dfa040020876f434f4400104001516d68008035aab8013400402497c08c0202000a4bde468501000525ee230081000292f691a14080014d54d730a00020a002a2f3d04000435525cbe800082800a8bcf420001097a46f2a0200084bd03795020004354e5cb080008203c28bcf42000140dac5b6a004008002a2f3d0400050015179e840002813c0052420001ab954def100040e6a98004d000208839a168684000292f01638220001001745cf200020a0734052508000525d937a6440002000a8d4e400801097745e7a10000a4bb82e790800050015233a801002800a81494008014b924de9900020800ba05250200050015173c801002000a8b9e400801400545cf210000a37a26f404040042e43379c4008029aa381004000410d51808020040086a8e0401000105354502008010028461801f410001e230800f208000f44a62d04801005225316824020020460801f410001e230000f208000f43062d04801005218316824020021aa088bf4008020fcc5f9920004106a8422fd002008bf337e6480010452ea8b4420800220c8000924000107e5e1d150020093b6a1adc5000021a9d9bae200081ed4d8dd0900040e07ec6e9d08000408b2374a84000344579b8c4100010b8a46a99080008116200490400052e271aa6420002017e80124100014d4ccdc62008008370c6e10200207001700249000041db21b75100401400546a9a0800085c402cd4804004039d002880080292e10b37280001cb874db3884000c4b822cd0810006a5c036ca410003000a889f400081c96f86c0980000e01ec005d0400091b6036bc100103970b1b532080018038970aa02000d002a014900020702af113c8200030157889d4100018004c626908000c5c202cd4820006039d002880800340a01b422100010b83469a908000c06382dad040006887a00268080021a8ebb512800016d471da8140000b6a36ed3ca0000580151adc802004400a955c400402200546b72040011002639ac800405254d364c401003043e3b3d2008010d4292cf208000b6a109675040005b5034b36820002df83bb35201001afc19d9a100800d0faa004d004006059e0024810003000a80124100018fbfdd9a904000a002a0049008006027300268100031d9a9b0c102001aecd0d86088000d002a004d040006418820764040029a7b9af92020015063081d901000d69ee6be4808006befa4b1e8800045f7d213048000200054070a00201269dad3b1001009258916824080044428081f400101405d440fa00080a10902e2900020500121aa4a00003413a8b63210001420fc8c0100080d0d0a467480010600150038800203441c1180200101a1a14735900020804e63a51010004001516c2801002000a80134008010155c74a2100008002a0149080006bee7003e900003c0099a71220001a2084d6820200085bb06b44880004082b35a084000304149ad040400106b30d658404010104e35b900200434da34e2402004440e0e9f48000106abc7cb8820008002a2f510400082d8e16804008031a6c00164008010054400b200020c69b00059002006255a166e40400281ee0013440001e1520009a20000f4aac004d0080052dc717984040029a5e801340200221ffd2a8a04000b00321ff5010004253a2ab8600002cd42102810800161fe400ba0020104a9a3f8c820005b4b2003e80200483fc001240400201fdc0092002010002a007d00400834b02ab840200443fa8c774010020005400fa00800b695c1fad100008b4ad17b0a000041a5787f3500001cd2b83f9240000f695a1fc5400007b4ab0fd88400039a5507eb440001c005462421000110fca952920000785501798880003c00a8bd450000201f8d6d4240000f072c2f31400007801516e0900003c3edada8480001e1f685cf280001108f25570804008801216c6a0000416d21a3c2010022b694c7a100800c0faa007d00400887d80fae8080028011801f40100180dd400ba0200080fa4005d0010063afe34702800021d7e0df62200010004c73590080086936004d0800090b6333f6201003dd7c8d982200018d268009a10001216c667ec400407b4952ab84020040009955c2008020004caae100081075e863d041000807c2343e402003014811804100014b63cd09040800c002646748040062d8f3424102003cd081a0f1004014054400b20002080f7c007d04000800132ab8404004529d155c280001c67f0cfd8c00010002a42d1000104253a2ab84800045f64aa2c4040010fb256c2a020008002a00491000073ec75b06808002000a801b401001cfb1d6c0a020008002a0061004007001516da80800203d6079d40800221eb03cea0400126912d221010004079f75be400200c00a99f0410001e0054cf7a10000e75d836e0800088879b75ba400200c3c9badb20010061e44009a8000110024004d400008beb94a3c8008045a398db82000420d1c400e202001275ca674450000400152342800802400a8bd44080020eb69d6c88100100ef63f910200090779233a810004800999bb2000424005400ba1000130ace66ec90000882693374500004000a8016420002666e0cdc888000b337066d844000599b533662040038009c1512100016004e0a8101000e0027053c8080070013829c420002c3b887084000824943c5c190004113342667c210004876e334041000383b519972040010d19c00e200400b68cc0071001005876733164080025f5780134000424005400ba2000130026366090000780150024880004c0098db8240001e005400da00801300265e3c80400780150024880003c00a8018401001e157c3aca8000090abe1d5d200004875f0ebc810002400a801b401001eeafc642842000d49d04654810008ad4632b82008035d610d371040020939080d10020105a88b50880200407425a86800802413501104080016b5045e5104000b0ab00e09008006ad3f32a220080252718d98200401ab4f4ca4880200949c43b78801006ad3b329820080252708ede200401ab4e4ca4880200949c036608010069942327e100802526c19412040022ead0c9d8880009756864bc440004ad333266400803c00900145000010ead464c84800097566326424000486ec003e820004526a8ede2100022eac064c848000932346464201006801500268008039a250b9e2800020eab8657888000968922e7890000885ce3228401002000a8398420001800545e7a08000c002a0e61200006035c7d408008025a1ebaa9240001200545e7a20000c0b9c2d8cc000088b6331fa2400030c7d18f91004012084c00a210000c0de42cd1010005b436166884000303798b384040016d0d059c208000c0e062cd1010005b4321668a0000303810b384040016d0c059c240000c0dfa39a908000586fc1cd4820002c10e8e9448000161be4735280000b02760e8d2000083a9731a0300003dd4b18d5180001c1ba40e2a02000b49862e0c84000924c21782440004800a80144200016005400e208000b0dd21bb1010005b42056aa8080035a0fa9c24080018005525b2002012002a8cc500100880154968800803800aa4b240040170520c620820005056a63090200064147317e210001436e98bd404001afa50c5e10200057d2662e8820002be9200388080015f48801c408000a9294009a08001219ce62c4210002be8e315e408001436a0e9f240001e928c029200800f0da0004d01000584410026810002c00a8b894020018fa31d40a02000d7d16e0650200063a80313e200203d2538b8f200101eb3b47c588400054948313482000624a302048020040c4498880880018e9f0c41888000d74f461fc440006be8900268080049673187d104001a92805ce108000c49422e70840006ba7a30fe22000303628c77402001092745a210200110d56b36d000807001559be8000821a030013400201c1aad66ea00200d002a004d00010406ab59b6800403400a8013400040e1aa8009210001059b06168800401248f0d5280020403530442600002492389d99000802002a1a95800003a48930b4400200800a86a36000010e9c9d3790008100d30007d0400068015003ea00003400a8693410000400543492040002490a6134a00007b3fa308a4080045d2f8e00100101e9208009a020012002a00491000052481306e400203c00a801248000140054343a00081059886090880005b3f2006e8000845661181c12000148bf492b110001059806070500005a2fe24ac480003c33d0b39440001419e459ca10000b67de2db5040006acbb301e48000299f700374000422b2e4c04081000248ea35308800072cb02fdc140002d65b0bee140001619bc59b900080f0974443480040717fc2ff622000099f6801340400240054ba320008110cd4005900040897f02fde202003400e0b354200004cfadd29120000a7cf6004d08000933ea002684000499f23a4b400401ccf89d25a00100e0ca05f3100100697c92f8e200081c00a94c7400201a15c800e200080d002a19190001088234593480002202e3ac9a40001100f8964d20000880adcb26900004424612338800081d22fac9e4010016cf74bc9a040008002a5e4d02000400152f6e810002006e2c9a400011000540b5a00020748ace8f0800407a457747840020400098b9e200040e004cbcf10400082f323328900007b3d45922800081d9e9ac92400040e00546a9200800b002a31dd00800506260c4a80008459e823e7400042491345cf1000207002a007180000397752ee6200801c3111769200040e1888bb290002070c40543d00100397612ebe3000008290004240004105d80baf8c000020a400b7100010433cd2eb0800400821417565000004186cbaa2800002002a5d19400008804116c6a00004521f97484800024cf1c00ba010007487a0049100007a43c0024900003dd161717140001c0bc400ba00020858f0559c900004060f2e28880003963b2c7020200101830b89220000e678c90ed100007243a58e6c00003d21c8017500002090e0ad6920000e0c1c5c391000072438208c4800038306170b440001cb1b4b83180000f0ba02f5108000917052e082800039d140d53200041e5bc0b77080100a037a5a1c80040881bd2d98400203806e0b8a408001000542fe20100070c063b790080038606284a808002006e0bdd420001000545efa0100070c0a36e100800385822abe820002000a8bdf4020010f924037a0100080c000dd1000406860006e8800203c00a806f402000e0054037a010008676a167d00800433b4021680400202f981a2400101a0054624200080d002a2f51000406801517be81000382f20014400202600a817ea00080d0bbc00490004069664272620100342cd0b37480001cb13459b920000f673e004908000805d800248010044b24135021000145910a48882000b741a3a644400050417002c82000296230b372400018ce6c009202001043062cd4804006949d28ba21000291298bcf202001904a45e2888001029265244410005c12816a6220003d1298b352020019049c64c090000e58785174410006b39a1cd640040382e90016420001c173c009a400010030000592000074125184c28000390c18b39201001b0491d04884000a586857c841000685cd1670420003e0918ed8110001f04885a9888000f672a004d01000941211db0280003c00a85b1400042208d161220000880b8eb09100004403e2584880002202b72c2440001108ff5614a02000d672256ad00400423f72338800081c00a95ab40100100054aefa00800801b8b091000044001505b8800081d1f839ff200101e8fc9cff9000810002a16c500010800132b6e4020020ad90cca240001ece1d60da000207670cb07100010380152168808003400a8b8a408001816782cf200021167068f9d00010923e5173c400081dcfa95891002016b0547d1100100b0b368f7940000723df73e8800402d6090e94200201616651f0a10000d58203a50800805859847c084000356072c0d200201600545eea10000d00265618800103a3dd581684000359be8017402000eb024abf980000e0b202f51040009157e2af82400035cf80f9010004200bc85ea202000f05e42f5104000780150026810003000a8013408001c15e8aae2008007580046748040038584002680200202be0ede401000e160ca62a040008002a160100400380dc216880800202bf0d98401000e1608aafa100008002a39a900400380dc16da820002000a8e6a4010010f9242bfa00800873b85554408004028d1cd4402001dced9550101001015d05ef901000773b45554408003828d1cd44020021cec9550101000e15d05ef901000847902ce480800423c7166a40200211e22bea220001a8f0c59c108000c4784afa08400062be7167044000340cc0b9e420001ccdb90fb200401147802da9000406336d2a7840100411de8052400802215c05f711000070a9c3e88840003a3bc554682000302b72aa3410001854b4a988480007477654b08004073365199640020380098bf4200101c005400930000100742004d1000070013173c402003800a8b70400101a53c1ce90820007002a010940000881fc002e80800340fe0017404001c005401ba1000100abe2f3d080008055f166a880003d9af0013404001c15645a0910000d42c42d0480040694e029be20100382af00174080010117059c200080d002a8ec1000407335c00268080049ce894c6180001e005401ba01000702102f7d040003855a0028840003400a8209400801a02f8009a0800070aa400490020072bbf179024000341998b34200101d04547ba0900010020c004d004008149d28ba21000210c18b35200401a524ca48882000782282f144400082253179e4004030a428c9d1080011044c64c090000e28fa51ec410003be3947508002049f1c21584001024860c59c900200d82202f14440008335100268100048a1db9c2210001614f0a1c2010008473c50dc84000400cd0038800081d1cf14352020010029c00e2000207738050b8400103b34e0024800081d9a60013400040ecd2c009a000207821ae6f84010080015282c800804c00a801342000220054009a100010002a2cd14000098015282a80080495cf13fe180001814445e6140000f002a004d004007051f57365000031f168b41200102214745a0980000c01b8005d0004060015002680080459a000124004020cd00009a002011667e2cd0804008b33e002680800491c48013400101e023800ba08000d57202ce4810006b33d27b284000455c70b392080018ccf05a622000110028005d04000605120038820003000a001c41000188df4009a0008110a10004d000108c107730e20080419970bd440400248de0009a040012002a005d08000900131798400084004b0bcc28000208d805b1901000e46e0004d004009236f002680200480098b35201001a004c59c100800d09ca00490020050015002c801003400a8017400801a0054009a00400d432e46788020050015004080080481a50fe42008014cc7000b2010012002a353d080004b31a002e804004800b801348000120054009a00100a002a37d908000480151a9e820002400a900941000140054804a10000a002a004d00080480160026880002598a0b9e202002200549b7a002013002a004d20000780150026900003800a8b37500002600549b6a00201256c84d4c480006040a173c440004400a8013401002007315b0910000c7c282cf480040784c4167a600003006e001c4001018e5189a5882000f002800490400058015002680200451a6393c200101e005400ba00200f01b8004d0004078013167048000302598e94400401c12d05ee100200e002a004d008006234b1688420004402f0017400401ecbe800ca10000b56a032f8440005b2f925f4420003d97c103b220001607f000ba00080b65ec005d04000584020032800202c01780194001016e4c45e3100081072622e108004088b6d1cd6420002c00a8052401001c00545b5a04000c00262d0480800692da1cde10200391a20b442100022cbcc5a21020011002a02fd001006392418a4200803824c8bdd400101a00705eea10000d00e4004d0800068014002e820003559d0b40210001acbc400ba04000e65e00149001006001516d4800803095d8b40210001a4acc613840080c6232004d010009233c166e40100414638c1920010188cec08020040114670a3089000088494173c400203588b0052400801ec458029200400d65d8004d0400092b2b25220a000309498bb5080101a0054021202000e621c004d04000932eb002680800495930b392100018cba800b202000e25042ce48400062b23167242000300e28016404001c8ccc009a08001217362e681400062b1f24e024000351991272208001ecb94009a0200127c1e004d00400939181780600003597104874080024cb845e0a04001265bc004d01000932dc0024800803596e00134004022c718081200081065b6004d02000923260026800203d5890b9c2100016cb6491c240001056202e7080800732d8246c840004196b922e200101eac345e7904000a65ac4871080008ab0b179e402003596a9219410002209685ce240000e04b409212000070015166e900003800a8b9c480001c0d80090201000a08e0ac1100800501c10808a0000342348012400102611a40092000811002a00490040068467167288000359618012480001ecb08009240001055f8481080040522fb07a8800204557d111220010148be812b200081145f60339000408a2fa04aa800204400a8012480001e00540092400010029c2cf4c00007b8ff23fc500003c0d9a2e64000116cae000a202000b088c47dc801005a2e923ee420002d1740bdf4100020abb48f71008002087aabb100800500150026800202d57511ec201000410f021da01000a45c6004d004005807d002c840003821b801c440001c8b8400ba80000f55c846ac44000422e019ee420003557111d01100010e3d467b908000d55c04734840004042903ee800104156f11ab11000108b7867b908000d55b847284400043dee19ee420003516e119d410001a8b688de108000855b046dc84000404292370900004156b11b5210001010a400ba00040f085000590800072ad32356220002116d8b9c2400016109c00ba80000e45b446988400040014168282000359568b6a4100010cab05b5208000805380049040006bded002e808002c8c5119708200208b608ca91000110844464880040522d72318400802d955918720040168b5420aa0100080838460c8010058015006e800202916a11822004016005401ba02000a0700105500200432a9083a8400045c79917c1100014018c00ba10000d55782d04880006841b0038820004420b8bcf420001a104c5efa10000e71e045dc4200050063002c840003555b0c4d220001c063400e20400117bd4459c81000501f5082280800280fa841040400148b345e0102000a459845c081000501de16da808002c0ef0b8a4040016f7a88b3902000b069c3189400008802318c4c0000448af115c080080e0ff85eba02000a45928b2108000922c945908400041ef403fc400802445348a58400407002a452501000522c9459084000440318bcf420001af77554fb0000117bb8aa79800008bdda5538c00004594f8b354100026ca785efa040013653a2f7d080009b29c166a880004c00a8b34480001a00545e7a02000d002a445100400122ba222440010400099110201000409e8886900041107c23121040008328b1890a0000401118c624100022ca386313000011651a441c8400082a8e16c642000419460b63300002009e8009a080012002a004d000406801c002684000340e10013420001af7541d2a00041207b42da904000983d816d4810004c1ea8b89408001c0f4c5b5a08000d07908ab1000405821b2168808002d54110e622000168a981e1a04000c55004384820005a2ab21c4840003153f10e121000168aa886e210000c45520f0d02000622a80786820003153d10dd22000168a941e1a08000c002a2d8d800008b274075a802004914e801240010168a74009200080c022e005d000205831f0024800102d5391088140000e8a69c62902000b45324218a00003c0de7192400101d14a8b40410001e8a505a0210000e45264200900003c0db718c280002c14980124400022e30883a080040b64e08a31001001326f20b84008009936801440040228a141c1a04000c45082ce50200060015209a840004dee4325a600001f035c74c1010010002a0059008009227654bea00003d13c10194002020f6f952ea80000f002a3121010005036418908040041edea2734200014f6f1139210000a7b7689c50800053dba44dc84000281260b9c42000140d8859ca10000a81a640d480080880151738820002800a8b9c400801503408189001010002a004d0200048015003c900002400a801c48000120054009202000e002a004901000483511bec440002591b102340400260d386312800009002a2ce5002005225f0026801002819fa25e401001ea91480d900400e06820d014000078012003ca00002415f0b9e20080140cf06a7200800f06782e79080005023d0026801002951f0d4e201001e005400f200201254782e7888000500150038800804800a833740040240cd86a7a00400f066a353d00200783342012802003808c9009401001c005400b240000f002a005d100007801500a4820003c0898f794010012e2905cf180000a64423f910040073da60024c00002400a80135000014c88c6a9a00400f002a00592000070015002e880003800a8052420001c044c7bca00400a20003ffc5000073da444aa90000405e60fe22800020005400ba00400a06542ce50400050329173880100280e60b9e220001401ac5e7a00400a064c3fb10400050050002490000400098b412008022004c6a7100400e002a004d002008a2531a9c402003d1298b9e2200014f67150c1004011002a2f7504000500131fc4410003800a805241000120c2000bb00000e641a31288010093d9a542648000481838d3c200201c0c1459ea20000d002a004d100006aa0b17d8200403817f0b63240001ca8347e9920000e0046004d1000090023002688000390cb8b3420020200bf0009204000c05f6004901000681df003282000340ef8018410001803a400ca20000d01d20061100006320b16c6404004400c00174080018891c7da904000c04b60061040006025b003282000347d78fad080801a005400ca0020131f4a3e8c402006a2471f424080034174801740800180b9c00ba02000d1f343e60404006801c002684000381670b9e201001c0b5c5a0a40001200dc3e04c0000880441f10600004400b0013440001c89085e6140001244842d8cc0000880150026a0000440098b6b200081e004c7bd100200f05782dac8200078015166e82000418fe82ba408001cc7f415d208000d056600490200070293002482000358fe3888408001cc7edc43a08000d0568a79110000582b216d4810004014a29e244000160ac05b5208001044602f60880005a22f16d4440002d1168bd8202001e88b05b5101000f0548004d0040078013173cc00004800a8b3540040160a4c59aa08000b002a318980000900150026820003c11e8b3744000163d607ab88020110226004d002007b1da0026801004800b0017440001603c400ba20000b53a034d4440005a9cf16d642000340a200174100020a73469a884000b53982e2482000700fe002e81000414e50d351100016a7245b5908000d04f6005d04000829c71a6a210002d4e30b89208001c09cc00ba04001070d43cc042000738681e5622000358e80f2e20400240054009a01000d04c42d05002006b1c91714c0000394df0f1d280001ec71800ba00101053782d10800807b1c56356a0000414dd0f1d2800010c710009a00101004c23c71000408b1c16356a00002000a8b63401002200545b6a00400d1e303c5820100531b604a8800803d0fd8bbf200401ce184789890001053602ce4a0000431b5002c80080450fd0b40200401ce1807879100011010c00592000040ec4183842000360500ce41040017028c672082000f00262cd48010068013167a40200440098b38200401a004c5e61004010635a00dd400008a9a3166840400210fa0bcc5000016093059c208000d004e2ce1800006808c1dd8800103deb4a99e40800240054009a00200d812e2f28804006a1f170b44020021c2b8c4d202001087a86c9900200d634e2cd08400088ed41da420400210f48b412040022c69459a10080110270004d00200781190026808003deb10102440001cc689c22b00000e43c60889100009b19a1d3040400458cc001c402001ac65800b201000d43ba39d09000078e6e1cd2044001c028801240800203990731840800f43b42f048004088e621cc010200390ec8b8320010223934725844000c04260689100006021243ac810002d0e90e4c2001022390071f8120007040e00490200083d607abe800100d0e7b837200080601105b1a04001104042f3104000900150024808002800aa97a40008060578081a08001203e6004900020500150036a00000d8c83189400080607dc5b1a0400114398e0d880020180151c54800100c00a8e224004022004c7101000403002a0149020008a96f1c3242000280f601ea4000816c6214b6a80000a0156872500020181df0024800203c0ed8013400101e005400b200200a52d0382044000501d91670400102c7058df91004016a594704088000a03b22cd4800205a1bd7064400100c6f629621000806a5846f5080800e002637ac8002078013705a400100c0de0de62000806f54400f200201252b82e7080020501b90024800103c0be0b40400081406d45ce120000a0026a56080020181b4173e40400294ab0b9c2400014005c00b240000f002c2d01100005001352a6400100d4a90b402400014005400b200400f705837444004050dcb1b9220004214a70b9c200081c0054009200400f03582cd08020073d4f167040040400d48c63200202086c45b5900081016c62ce842000880151672800103a0408bc5108002036886d58810011002635388400040d901b1e10400298b70013401002486b05a2100801180fc3598400207c07d17dc20010418b20b8a4800014060459ca20000b00262efc801005219e177e60000280098d652002022f5306b2900101102e2865d010005b8181ab4400202c0122197404001ce05c6ab900080e43203550900008801502d684000490c80d54280002000546a6200401243222efc808005218d1aa2402002c00a8013401001600540ae2004012431635388040058150178a440003400a80144000826005400a200401302960531020008014b16d681000400188c48500001c05200a5204000f02902ce1020007814617a890000380a18d2e200801e04f8696140000e42fa2f6080800700150280801003c09f801740800200054626b00000f42f834a0840007a91b179022000358a38b40210001e04e800ba0400100272005d020007a917173841000398a30012408001e04bc68d902000f025e3468810007805f0024820003d8a20017410001e04bc68b902000f42ee343c84000821751a1841000460388bdf210002085cc59a1040010023e0059040007a16e19ee40100406770cec050001a33b45cf890000e6fd833a844000681010024804004066b0cca240001edf9c669880041116c6334c410008a16716c684000410b30b63440001e00505b6a08000d00280049040006b7e519a22001035be88cc2100801adf8465f080800e01f2005d100007a8fb1668404003807b80124020020c4e8009a04001201ec2d008080070016002e880003c04d8012404001e007000ba10000e01e22d01008007001c002e84000340730016420001ac4d8639180001101a42e2902000880b717ba84000440650c77402002203205b6a080011626a030920000931340182900004989980c0480002403485c52040012626402fd20000900ca18ee80400480640b6d41000240054037a001005002631cc800802801318e440040140098c70200200a00540602001005002a2dad400005801318dc400401405d0012401001a02dc5eea1000126254004d0080092148428c800203d0a3a146420001adf3dbe7082000e4284df2880400780a0002e820003404f0017410001a027800ba08000f427a0059002007001501388008040009009c5000020024400ba04000e002a2da900200580301668800804588e0017400802030d45a0108000d623402350010078c29184e100202d88c8013402002484d859b9002010010c0059004006a8c71832400202c0420082400101c84d4040200201100fe005d004007b1175184480004403d0c01400101a01dc59e980000e622c0149001007b11600a4800803400e0012420001b0185be3082000b42582f4c820007b1120026820004945d0bb205000162edc5da840080d002a0109008007311000268040049887801341000240054009a00200f17362e68140005b10d009e800203c02728b24400016013909320004037a50c42d00020180150024801003545728ad2000806012c009a00400d00922d8c802006801a5156800100c0090013500001a0069884a0004030034c421000201803f6f7a400041401fb7bc200020a0055452a00010500280059040006b1074242800041401e2121400020a00ec5b6a00400d006c00490200060b6316c420200380170017400801ca27459a904000c620a2d31100008a89b166a40800358820b4a410002200b8009200400e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (57*i)) &&& 144115188075855871

private def growthGroup6Data : ℕ := 0x3c00786cf81480080032008000a00e00140036006c00908402090036006c0099040209003622e445c001a00e003e007c00f8042209003c006c00f0240208002a185830b380000e0032005001000a020b0032006400a04a000b00322cb442904a000f0036006c00db800008098e0e5de9180a8008003c367c00f004c0086f4e004800ca02020e0032006400900602136f30004800a208020c002a006400a20a00136f34004c00ca02020e6f2e004c00a208020c002a006400a20a00126f2a007c00fa06000e6f28007c00fa0c000c002a007c00fa0a000a6f3a007800f206000e0032007800f00602086f2c007800f20c000c002a007800f20a0008003200640098060212003c00786cf80580080028005000900c02130028005000980c0212003c005000f00c02080032007c00f806020a003e005000f80c020a0032006400c808a00c0028006400c802a00e16682cd000900a04130038006c00920a000b0038004800da0a000b6f08de353fc800a4130a2013ac28800a02080674271420620a00081204011008e10a001409fc006400b88204110038005c00ba8004111098247800f800a413109800705938060413123c00700f38060413003e2c9c0f3804a0130f04108c3c100a020a0d621ed059320a000a18c431886310104813162801950ec00a400b401a840900680e00126efcddf5bbe20a001316320c7815288a001403fa2c7058f282000e03fa228c58ea88000c807edde9bbca0a00131638005c58da18000c1638005c58da12000e7a24c38187188a001316c6312062400c081218902d8c624006081200381f0400f802820800381f5800f8088208401ec37d86e852000e41f62c5c58b01a00081aa6c37186d81a0008002e007000b814020a2f1e005c5df8202813002e005c00b81a000a0e64004c02880224121becc36986c81a00081d10a15142a02a000b1992c35186984a000a16260d5400f00a801110bc083400d80b0010002c06780cf02a000b002e097412e84a000a0a2006fc00f0048811062006fc00f004881116182c2c58500e000a1fd43fa8c8080a8009617ac2f185d84a000a16082c1141a1c0000e002a005057b040220e003cc2d1063006200e09cc007800f01120141572a0cc45c042400e15ea2bd400b9c0000e00400080010001220a003c007800a8016014003c00786310016013003c007800980160134170006400a04a000a178c2f710570c0400b41582d0105580e00114148006400a08a000a003c005c00b805400e003c004c009805400e15d2a0805749c0000e1340a07c4d0001c00e003c008000d805400c002a005000a00a081415d01e9c010140400e002a0080010200600b002a006c00f201200903bc077800f00a041400400080009a02021300400080009a0802134ffc008001001a00080ae6235c57180e000a002a005400f180800815c42b8540480a8008003c007800f004220a0026004c00f280800817a83a6059b806081116d62f5059b80c08110a8c2f5184400c081117a804e1843806081140fa81f06a9801441215b22b61b9b80a0209003e007d3fb80a020915a8007c00c891000915a8007c00a0910009003e006c00f80e000b002c007c00f81a0009003e007c3c780a020b002c007c00f81a000b1680004c00984a001018c439a919800a08131596005400c81a00141596006400a81a00141cd4318919800a08130026219013d82a0009002c005800b04a0009002a006c1da2210009002a006c14aa210009002e39a885a148000c002e39a85b6942000e16882d005a008a00100026004c072b02000e16c6004c00995000121d3e004c55c00a401100262cd455c00a40101d30004c55d80a081200262dac55d80a081216802cd410b04a001016c62dac55d10a0012002c005800b04a00100024004800910a00122076004c55c00a40100abe132136d01a0014051c02cc2bb81a00146e32dc61b8b808a00f1564005400a240400b117222e400f990000e1280250000f990000e6e2adc51b89810a00e1562005400e240400b117222e400f988000f1280250000f988000f1560005000e058000b802adbfdb88058000b0038007c00f810a00e00240048009018021217062f0445281a00130026005000a118000b003c367c00f1008208002a007c00f008a00f127a22c440281a0014002a005400f81804120026004c00f8180412179e9f385b58100a120026004c6240180212002a007c00f010a00e142e285d3e6800a413003c007c00a80c4008003c007c00a81440080036005400a8380008179e975459a0080a120028007c00f808a00f60b0c1693e501a00130026005c00fa004813002a007000e211000e002a005000a209000f401a80305b181c0012002a0a400092010411002a0071b7ba90000e003e007c00f8108208002a0051b7aa88000f003e007c00f8088208002400483ce01a0013002400483ce01a0014003c367c00f0088208003c367c00f010820803442d8c5b190408121bec36846f2858000a0036006c00d820420b800d001600238000090028007000b8d0000b0028007000b950000b002c005800da08801000280051b7418002090028005000b058000b0036007000ba40400f0036005c00e21040114f6e007000b950000b0038006c00e049000f003619e800e030201100240058009900441200240048009058001000369ed0938838001100367fe182805800100040008000b30800100040008000b2880010002c005800a800a414609e2a6c00b861000f609a1b9400b860400f002a007000b8d0001000382a2400a000e00b002c2a2000a000e00b0028007000e2c0000f0028005000a2a0000e0028007000ba9000110028005000b2880010002a007000b950000e0026007000ba50000e607e27b000b848200f1324db380e20380011002a047008e228000f13242649b660580010002a011c023a50000e6d942648546868000f002a047008e22800110388db20546870000e002a011c023a500010002a005400f0510008002c005800a8014814003800700ce829000a0028005012f051000a002e005c193029000a003800701b0181000a002800500e1981000a058205353c880640140028051000b03800110038005c54285800100288005000b068000f00382a1400b870000e092c0f913c880680141738a2d80098c0200f166ab4b00098a0200e0038071400b870000e002e9e380091c0000a0366008000d881400a03e000541011c0000a003c00793c1018800809b0136000f006201414f629e800f150000814f229e000f1500008003e005400f9c0000b1aa4005800b058001300260d3c535140041400a8005400a9a0000a0040006c01000148100026004c0098014812002c005800d80640130040005400b0a8000a002a00800090b0000a003c007800f0a80008003c007800f14040080026006c06824100080026006c068241000a003c007800f0b00008033207f000b0280413033207f000b028041414ba297000f3200008002c005c00b908400a1126296452ca024010002a005400b104081402dc005800b108400a002c005800b002c010002c005800b00260101dbc35386cc100220a1dbc353c6cc020220a003c007800f0026010166e007800f080241100262e70009858001237b27ed9801900820837ae7ed5801100220a1a9e353c00b99000081b3e367c00b801c00814aa36845df811400a003629581eb008600a14a6007000d81140080038004c529801220a024c007000d811400a5fee01497fc000e00f003c007801103010130036006c0110301013002a005400a94008140026004c009a4002130026004c009a40081300240048009300021214441a8c009030100d4ea4da085210041213003000482d4044100f4ea2007800c902800d6cfeff0441000806134ea09d3c00900412140826152000903400144e98d9f051f0041213003000482d384410103eea3188fbf8c8001300240048011002900d147828ec009802900d00302dc0009114001009880c0c07803010130ab428d8009830100d16e02dc1e38805100f002a005400a8c0021417ae006000c004880b18c43189e3800510106cd8005c3a8a0802136cd800483a8a0802136cdc005c0092c00013002a00542ce005101008ea9d0c135204100b0036006000c004880b0038007000e300021001e003c1fde30002076cd0d99c00a80806131456005400aa30000d002a005400b830100d002c005800b300020f0b2c104800c011080d0b2c0f1800c021080d7f72fee0410030100d0026004c00c030100b1446288d39e830100d14441a8c00903010115f98bf31e3683010110036006c00d834000b002400480092082012002e005c00b9082011002a005c009b4000125f8abf1082680a040a0032006000c806400a209a004c009804840c003c007800f022040a1428006000b80d00110024004c00b980040c0024006000d820840c0032413400c902040a0036006400c902040a0b1c00643ea302000a10de00480092090011003c007800f182000a5f58beb1e2c062000a10f421e800f060200d0032280000c084400a003c280000c084400c10da175000a8084412002c0060009011080d02043134ed2008441313b22e297d1101080d166e00480090904011002a004800b8c00414003c007800f003400a002e005400b8c0041402043134f9480844130032413400c806040a00300060f8e1440012003000605039440012002e006000f1a000114e24007800c80680120036006c00d806800b3e2e312000980908124e149c25e22052000a5f32be5063100068135f32be6063100068133e1cbe4c826812040a00a4b7745c5011080d209a006400c802440a003c007800a8228014003c005400c82280143b4831344ec820421318ee31dc4fd010601318c431884ec81006133e0235497c5042040a002a004db16b04001113e80064009803100a3dd27ba0f738040c113dcc7b94ebe8040c12166e2cdc59b89800110024d8a1b13898001100240048009300020f00240048009300020e003c27c000c803801304b0007800c803040a0028005000a81a000a170636845e0803040a0028007010981c00135f0400644f4003040a209a279d7bf801880c209a27997bf801880c0ca41948011300020e5ef827904f1803100a3db027844f00080c11003c005400c8038007209a2770009890800c002439ac4ed004601310d2237537601a000a209a2760009888800c0024275c6a700460130bdc0058119805021016c6004c009920201216c6004c009940201206de00500092202012126a0050009240201216c6004c00994040120026271c00c807000a2168bd997b2801880c216831dc63b801880c7852bd797af0100c100026004c0098c002135ec035497b1003040a18ee354863b803040a5e6c00644d2003040a3cea271000b044800c3c862d00f2102140120024004800902280123c802d00f1f8212012003c006c00b820c00f003c006c00b822200f4d88005c00908140104d84005c0090812010003c006c00b880c00f003c006c00b882200f003c005c00f002a00f003c007800b921000f002e006400c802c00f01681f6400f0910011136a26d45df8a8000a111a223400d8a8000a003c007800b0a8000c022e00a000f2c00010022e00a000cac0001000240bc4826805040a00240048009003040a00240048009001880c0036006d35d832000a3c5600644d7803040a0036006c00d852000a0026004c00f2210013209a0048009080880c0032006400c801880c0032006400c881040a003c2d0000f0c80010003c007800f003040a16c6004c00992100121346007800c803040a3bcc77a0ef280502120038006c00e007000f0038006000e007000f0026004c00980502135e602f186f2809040a5e5e2f606f280c040a00269ab800980c800b4d58004800900d000a77fcbca5795015000a002e007000b8e0000f1bca76e86f2802840e119a9a7d34f8700012002e007000ba60000f3b4635488f4809200a16c22d845b0984000c00269a7934e840a01000269a7134d840a00f09b0005800e0b000130026fdd1fb9840a00d0026fdd1fb9840a00c002a9a6934c886001300400080010030200900400080010230000800249a6134b840a00f3b367658ecb020a0093b347664ecc820a0093b30bc6063104048100024fdd1fb9840a00d3b2e7658ecb010a0093b2e7658ecb020a0090d9e02f925500640144d129a21ae30064013208e412c7f200700124b8abc457889300009003c00786cf88880083af02d8c80c806081313022609ae083008130040008001003800124cf499e533c00602126b7cd6f533a8060208004000804be813000a00400080275015000a6b76d6e933a8060208004000804be823000a00400080275025000a7ed6fda800f006800812e825e04b980602110f0c007c009a9000130ffe007c009a500013003c367c00f00482080040008049c8c2000d0040008049c8c4000c0040008000c300400c00400080010206000900400080010106000912c825684ad0160010003e007c00fa060008003e3ac863100184135e00bbfd3310e0000f12bc195c32b8260009003e005400a8018414003e007c00f8114008206e2cdce9d12800120040008001008600090026004c010240801312a8005c00e0d00010003e007c00f8508008003e0080010010a009003e007c00f9820014206e40dc00e010a0093a242dc076f001601018c4005c63100c041318c4005863100a041339fc2f506cc001601106f600804a50212014167abba47f203020091fc840248048260009002a006400c026000939e24024804826000939de4024804820a009002c007c00f200a01312842508e750184010004000800102180013002e005c49d8c00413002e005000b8840811002400480093800011179e005c5ee808600f339e673c5e60a00413777cbb7976e802a00f777cbb7176d804a00f03fc124800f806200e03fc124800f006800e4c6e98f931e802a00e4c6e98f131d804a00e03fc124800f006800f03fc124800f806200f0396119531b800a80f04d0053800b8c008106b0624b43e5004a00f002e005400ba400813002e004c00b94008145d98bb2d31a018200a5d90bb1d31a018200a0026007c009a840013003e004800930200120028005000f01880080028007000b818200d002800711d5818200d003000613160c002130026bad0115000a40e0026004c009801481300240048009001481216dababd757000a40e00400064010060400c1d300048483000e00c1cd623d1752000e00c002623f5310908200f0026119530e110200e002657788ce0048208003e005400a8a4001411de318974d0a40013002446708ce004820811d2004c00b800e00c17a8ba497498212011002a00543df818081017982f308d082120111dbc367caae00a80080040006439f00508140040008000c81a000811c2007801000602080f70007c47010202100a7a237800b81c001447deba15743038000920320058826832000900260058010012800938523f9000b02280090040007000e0340009003800800090a400095ce02330dfe004240e0028005000f804840e0030006000c008840d00282da800a088040d16822da85b5004840e0030006000c028200d35a86b505e60a002135cccb995dbc81a000a5cc8b98ddbc81c000a002807f824900e0008003807f824901600084bd897a52f181a00084bd697a12f181c0008002807f824900e000a003807f8249016000a118e23212f1818400a002c0058009800a80f00380e68009814200a00280054146840441317a82f505e78090811002e005c00a00908110038007000b070000e0086004c00ab0040120024004800930040124bacb8fd71f008a00f4bacb8ed71d008a00f00260050009a84001300240050009302001200260048009b0200121170007c338818800816c6007000992400124ba697452e800c200f002e005000a058000d0030006000990c00086a7297452e800c200f0030006000c0d00008003e007c00fac0000d003000612e78c40008003000600099140008003e007c00b030200d1160b8a4dc8808220a003c007800f002220a0d3e0220009b000811003c367c00f08082081b3e35386cf802220a003c367c00f002820836d83188db5801481311161f5800c80a800811161e7000c00c200a10f4004c009948000b111c223400c00e000a0f38004c009948000b1116006444500e000800269578009805040a0026b83000980302084abc004c009801840d5c18004c009801220c002400480090404814003c007800f0890013003e007c00f88900130036006000c08900130036006400c8890013002600480090204814003e2dac00f002a012003e007c5b5804a01216d6007c00c8062012003c006c00fa00840d0030006000b8c8000b5c102cdc6a709080115c0e2cdc8ce89020115c0c2cdc62689400110488005c00f09080110fa4005c00f890201109fc005c00c89200110a5c005c00c094001117ae004c43a104040a1cc2004c43b90202082f1e004c43b900220c1a98004c43a100840d363a2d8c009824801236382d8c00982220123636004c5b182220120024005400c01480140f40041000f30008120024005400c812201410dc041000fb0040120f40041000c30008120024007c00a812201410dc041000cb0040120024007800a81480143634004c5b182480127df8fc05f80109000d0032006400c868000c207640ec735061000c207640ec730868000c002c005c00d870000e002c005c00a070000b16c200587358104813207642d000b028800c00243a60009029000c00361b2000b029000c098442d085a029000c003039ac735810481310b80048009b80001010b60048009b80001110b4962c42cb00201269e2007800f260000d003c007800f068000c69de006000c260000a0030006000c068000c003c39ac7358104813003c007800f006040a1adc006000c006040a002e005c00b8404810003000604249440012002a1e7040f00620124afa007c00c8062012003c007800f006200a4ae095bdd9505200085bbe20e8aae002420817386b74d6e902200f003820dc00f812020835b8b778aae01202080032007c4182020208003e006441aa00220c00a4b7745c5010840d2ab8006400c802420800620414082a48000f1aa43548413010481318c40408631011021316c6004c0099280012358c46716e984202080642005c00b048401018906aac121805021202341bd44098b0000d02341bd44098b0000b355431201218050212103420692ad8050812002e2d8c5c180b00131024204435b070000d17a86a9459b8050411166e2cdc5ea0a0020f166e2cdc5ea09002100036006c00e03100120030006000e0340012082615205e6034001100242e0c5e60092013002e2f7c5b180c201307fe0ffc5cf0e0000f07fe0ffc59e8d00010698a007000e2050013002a007005783020146982005800b20500137db0007000b23000137db2007000b2300013003800540578302014008404086310088813002e2e0c5b18092013100420092ab80540110036006c00e031001316c6006c00990a001216c6006c009908801216c60060009908801216c6006000990a00125b74b6e863b8c0801318ee2efc5df904200b0026d2d4009802a00b0026007c00c8028208002e0048009031001418ee2efc5df906000b0026004c00bb00801034e4b6f400f91080125b762d8d6dd1240012002c005800e300800d0024004800a300800b002e005c00a300800d1738005c00b840480f0024004800b300800b0024004800e300800b003e007c00f8200613003e005400f8022811002a006400c80260110026075800fa80800f0026075800fa808011003e005c00f802280f003e007c00b920800f002e006400c802600f0f861f0c6a70a800080fac1f5800f0a80008003e007c00b0a8000c00261f44aae04082080f38004c009a022011002a1f3c0442048013003e007c00f002a010003e007c00f802a01000240bc4aae004820800240048009002820800240048009000a40c003c00792a00320008345a00643e38028208003c007800f05200080026004c00fa2080132ab80048009080240c20763a6085a000a40c0032006400c82082081b703b788ce0028208003e007c00f80282080026007d29d04900120b481ed02d202280140f001eb8cfa940400d0f5e1eb8cfa980400d002e00492990c400142096412c82581c00090026008001004500120026004c009a02081333e467c462414001120038007000e001840e75da1e403ce9006011002e46700099c00008002e408c0099c0000968f81e6027821800080f321e6000a30200080f2e13c000e30200080f2c005000e2180008002e004800a8c001090026b5d859b840c01200401e3800a24040080028008000e010240e003e00480092012009003e004800a88420090026005400a2044013003e1e180099014012166e2cdccef80062110028007059b81a0008003e185800a240200900401e01a3806040080e5c005800b840a010179e007000e010440e179e007000e010240e5aceb5a923807000131680005c00b84028100024004c80d18400081680008000b84028101680005c00b84048104a22006000c2006013002a007000e0110209002a007000e0110208002894143b21220014002802b1281902801449fc93f420b8d00009052c93e527c015000949ee1d243a49208014002802b1278102801449d81d643ac280041349d61d5c3ab240041349d401943aaa04041349d200f43aa201041332d665a8cb48c200130028005000f8c008140e981d10009824020e1682005c009009800f0036006000d84120090036006000d82120097d4efa94009800640e0028640400a08840080028640400a10840081798004c00a1012011002e004c010101201100240054010204201216c6004c00a10420120028640400a0484008323e1cb1696000640e003e007c0098a0200f002c1cc000b8e000130e5e408c811800640e0e5a408c811800640e0e5605ec00a95000141cd40e61693890020c0e4e05ec00a92800141cd42f3d693088020c0e4600540bd95000141cd40e616928c0020c0e3e00540bd92800140e3c05b8009a5000130e3805b8009a2800130e34004c0b725000130e30004c0b722800131d282f3d6910a0020c0e141c2432a800620c5a3ab470c6f811080c5a36b468c6f009080c5a32b460c6e881080c5a2eb458c6d841080c0e06d0d8380012080b0be0005000b11004100e04d0d037f80a080b0742007000b10804100de4d0c837f082080b06dc005000b18004100de6d0c036a042080b03d0007000b1400410002a00540348180411002c005800a0480410002c005800e0500410498c005000e05800100dde1bb5d4a81a000b0026004c37400680050dcc004c0098260005497c1b943728190011497a92f03720062011094812911500d0000b497692e823b806200b002e005c00b890201100240a0412f08900110036006c00d818200b04bc097800a0c8000b0036006400c80144140036006000c0014414002e3188631020421300243188631020421300363188631000c21300283188631000c2130038004800a880421416720b7059b980401116c6004c009930001206e60bad0cd006080f1706004c009810240b1708004c009820240b17062efc5df810240b4936924524e000b00d00440088011004a0074936924124d001300d0044008801100520074932926124b800380d00440088011008a007492c925524a000380d0d6c00580090800a100d6a007000b8400a0f00440088011001a007002a005400a8a00213002a005400a850021309240d80011001900e004400880110098007003e007c00f80980080d4eb35cbea9200812004400880110092007003e007c00f98020070b2c1a840110003802166e004800908c001100301a7801100c08020d3c005001100c080259a2b34000f888080d0d2a1a500398824014003000505eb80c100b16e02dc0c230024810003000505eb80c008b002c004800f0002a12306a00dc5b188240130d1200600099024012002e004800f0002a12305e60b4c171600012173c004c00990c000f0030006000c01c000a002800505b5038000d0038005801b8320013002a005400a80248140030006000c02c000b00300070337008880f0038008400984240120026004cbee80c008b0cc2005000c008088d0026004c5eb820108b48d8197032d808300d67c4cf91f3c800380e04c491ac32a804280e2fa25f40be7804300e0038007032b83002070ca891a8329804180e0038007032903002087486891dd22004180e2f805ae8a6381c00077408b2916519a000115944e80d6509c000100042008400f01802070042008400d81802071a98006c00d801208a003c007800d8058014003c007800f001808827664eccbd8001a0070c70004c00aa8800130c6a006c00f02180020036007831900190020038005800d824020f0038005800f024020f0036006cbc103002110036006c00d830100b0026004d9e7b000211002600880112018013002e50d8a1b00122070c3c187522418020142ea65d48ba8980081159005d405e618008110776910030bb8000110024004800928020070026004c009b0020070032006400c844080c002a005c30682088110032006400c804480c0032006400ca04080c16c2006000c004480c0024004800918010140026004c009a0088137446b19d63300580087444b18d6310118008002a03702b58058007002a03702b581180070c041809f2481410080030006000c00a100d0038007000e00a100f0bf800582fd900c0120bf400582fc900c01207c402582630604012002c005c012060401305c2004c15b00c400c0026100c07a018400c0024098400aa01800858ac907920e898001357ae906d20d03800132d1a5a50b46018080d58aa906520c05800130bdc007000aa08800f0028005000a210800e03d6005000aa10800e00240054009b0010120024004c00aa80201300d417a82f4918000d0026004800ab0010120290052d4db0c80013008401080098c0800e0024005c00a0c0800d0026004c0c30c1000e2cde2e7800a00580132cd431886310821013002400482ed80c02110030006000980c02110030006000c008480d2c9e5938b2704c0010002400482eb280080f2c622f50b188230011002e005000c10c0011166800480090a0100f002e005c00b91020111738005c00b840300f1680005c00b8430010166e005000908210110028005000c064000e166e005800908210117408b0b96169a000115858e80d6159c000100042008400c81802070042008400c018020716c2006000c004208c0032006000c80680140032006400c806008827664eccac800620070b6c004c00aa8800130088004800ab08001200300064177006100218c4005c5b184820130038005800c020820f0038005800c820820f00300060acc03002110030006000c030100d0026004d9c13000211002600880112060013002e50d8a1b00422070b2c165800e0c002130b2c16580098c0020f003200642ca11002070032006400c940080c2076005800b020880c00e00d7c00b0a4000c00e00d7c00b0a4000e0028005000a044080c16824ecc0098058007168246740098058008580439a9600004900873beaff55fe003800873bcafe55fc0098008002a15e806e0038007002a15e806e00980070af215e5f2480a10080026015400a108080c0026016800e110080d003800701fd308000c2a7654f8a9e980401100380fe82b0088080c00380fe82b0108080c0a24007000a012400e2a5654a85ea020881118c43188a8e8208813002c005800c028080d002c005800e300400d089aaf6859b8a04011166a004d5ec8190010476a8ed15eb8e0001357aa53b8021080601316822db4a76006200e166e004800908108110024004800908108110038007000e021800f16c6004c00990210120038005000c02c000f21aa31886310830013002400482a5860020f002c0058009860020f00382d047350060213173c00585ef8060213002603b400a120800e1738005c00b841800f1680005c00b8421010168200705b5006021316c6004c00990500120028005000c832000e1680005c00b840301027664ecc9d9800a813003007f400b950000e285050a8a1384802070038034000b8c4000e0030034000b8d0000e18c414b55d200422131668ae855d0880c013189014a95d00042212002c006400c828020b0032006400b2a0000b00362cd000b025001200322cd000b84600120032004c009210081100320048009a100811179e007000e010120e0028005000a010120e16da4fc09f7806800e0038145817a80e000a080411e800e284000c006200c800e282000d0038007000e300080f002e005c00c800c20d004000540102004212003c005400f20082120024004800c000c20c0030006000c000c20d5712ae24283800c2110a16049428610042110a14011428310082110024004800c800c20d16c22d845b0800c20c16c22d845c50a0020d16c22d8485a0a0020c0026004c00cb04001109d6005c275024201309d2cca81a7904800909d2cca800b92080090026005c00b900500a0024004c009280400d0024004c009280400e17982cf42719410010167a2f30271121001116823134270909000d189a2d04270105000e002e00580099410010002c005c009921001100280060009909000d00300050009905000e1680005c00b8418010003c406400f0809009002c005c00b07000140040008001000890090204004c6a7802c0100040008001001090091688004800b88280101688004800b88240101688004800f082401016882d1026b080c01002044024009802c010003c406400f010900918c413515b50042213166ead9d5b3880c0131890028d5b30042212002a005400aa00c01200260a4026880422130032005000c828020b0032006400a288000b00362cdc00a00d001200322cdc00e01600120032006400c80422120032004c009240080f00320048009a40080f17a83a7c5ea01082110118006c009080601100382efc0ea028200b00382d040ec821200e166e2cdc00989040110038006c21e202200e0036005000d8094013003800501c8202200b002e005c00a8c2000f0036005000e0098013179812d8009014401156ae42d0999010a01256a6005807c822200f0032006400ca50000c263a4c740098c8000c26324c6400b190000c002e12a409800448110032006400cb08000c01fa004800b001900e25b84b84009814401017be2f7c5ef81a000d567e2f7d59f010480d002c005800b1018010002c005800b0410810002e005c00b9202011005a005c00b14100100026004c0098c02013002a004c00e3002011002a004c00b300400f0038007000e101800f002c005800b201801065cc124800b006400e0038007000e180400f002c005800b1802010002c005800b009021016c62d8c5b190900120036005400900b0013003611ec00d881100d0028006000ab08000b0026004d96fb00100d0036006c00d868000b002e005800b060020b1672005800b020120f0038007000e020120f0038029024100d000a002c005800b3000810071c0f2c00e281000e080411e800e288000b16802d005a01c00010080411e800a280800d005e00c000a284000a00260060009a000c1300260050009a000c13002a005400980c200b002a005400980c100b002a005401080e000b002a005400a8500413002a005400a8a004130030066000a04808020030066000a10808020028116400c04408020028116400c104080201c611a1184030041208caf7f423200824070038114000e0042407658a1111efb820300d45fe0088011022080f03640c7c00983004110030006000c028400d0030006000c018400d16682e790b21c0001008ae093917600e001008aa05d822b340000f08aa05d81892c0000f08a40f3000a208040d0806028411b200300d08060b08162200300e0772006000a20c000f0024004c0099401012002a004c00a3080002002a004800e2802002002a004800a288000216d4101117380c0810002c005800a9800814073a0e741ceb800010002c005800e050200e0028005c00b848400d002e005c0098c8000d003c10f800d9018002002a005400a128000d002e005c00a128000d002e005c00a188000d231246206cf80d0008003e007c00f80c400800380071169b100012002e03e420a02c000f06b810680e00104410002e105007c82c000f0036006c00d80c100b081a103003c00c800b17ae2f0400980c100b189045b916583010120030005000c00c100b0038004c0098a004130024005000c02044120024006000c01044120024007000a00444120024005800c00844120038005000e230000d166a005800b030100e0038007000e098000d166a007000b024100e166a2cd45e7834000e0028006000b030100e0038007000e218000d00262da800e098000d002600605e788c000f00262da800e038000d002600605e782c000f00262da800e058000d002600605e784c000f0038007000c108080d221000701ee818080d0038007000e088080d0038007000c088080d17be004d54580c100f07b68adc13d08804130026004c00980c401307b28acc1ec88404132204440888080c40127ba8006400ca0c001002180f1c8620c01013002a005400a98010140024004800930010120026004c009a8010130028005086a8030813002400481c7009400c03260d0c862060101364f8c9edee90030802041a083400d831000e076e0edc00d832000e01660ecd93c8030802002e005c00b904081101660ec593b80308020036006c00b803081145428a8193a80308020036006400b8030811002c005800b00028900036005400d800b0140034005800b00190100034005c00b801901164dc0e381c481090104512055c16e1006011071e005000ca00601200280e2c00c80d000c0032005800918100100026005c00ca0a000d0026005c00c20c000c0030006417700700100024006400b202400d0024006000b204400c002a005800b0260012002a005800b1060011002e004c00ca0a000d002e004c00c20c000c002e00640099210011002c0064009202400d002c0060009204400c002a005c00b88600100032006400c807001316880064009084801016880060009082801042d2a990826011201300242d1000918100100026004c00f20120130030006404300700110032006400c8070011002c00640090c1001006fa0bd80098015012168800480090814010002a005800b046001306f00bd800980150100026313400984c000c002639ac00984a000d0032006400c842800d0030006000c044800c0030006410d807001400300060009a022011003200600098068014002e005c00b80c2010002e005c00b80a2010002c005800b0046011002c005c00b0a2000d002ca9841b90016013002e005c00b83010120030006000c144000c0030006000c0a4000c06d4008000f210201206d0005000f2102012003c007800e014800e54a82f506d0818080a17980cdc19b804241354a62f506d0810480a003c004800e0148009002e007800f00424130024004c00ab800011003c007800e012800e06b40d6400e118000a0024004800f081101106920d2400a860401244ce00b40090405010069800480092108013003c007800e210801302b400480e581880090026007800f09800090026007000e0888009003c007800a868000900380d180092014012003c0048009082800f00380048009092000a00400080012010a0140024004800f081101017ba0af8624008c00f5480368419d818400a03000070031812400a02f80070031812400a00c6018c00e070000a06640cc4009004a0120026004c0092804013066001a8009804501300240048009300801200380cb463100490131b42a898195850400a002c007000b001c011002e005c00e0098010002e005c00b8190010002e00580100098010002e005c00b0190010002e005c00b8098010003c3f9000e0128013002e0c6800f084101100240c6000f0441012002e004800f08410110038368400e118000a062203f000928400110620007800e2108013002ea85859a920100e1738005c00b860200f0030006000c320000d02fa005c00c064000f18c40bfc7ea82410130026006000c906001116c6004c009908201253fc3eac176809201305b22f3c5b8012800e05b02cd45ee822800e05aca7d9122848101244880b50631028400f64040050167a00c01364040050169a00c013002a005800a028400f0038005000b024200f1672005800b028200f1672005800b02c000f002400480091300012173c2d0415e800d01300240058009200600b002a0acc00b220400b002a0a4c00b220400b710ca7954f182c000b446c88d510680c200b441a005800b02c000b0030096c00c084040e0028096c00a088040d00280060009805800f00300060009809800f01fc09ec00900d000f63e203c400b024200b00240a8c150a06001163de03c400b028200b00240a7c14ea0a001153a6a74d4e980e0013053405200098052010053407c0009809201063d2c7a800c00c041100280050009380000d00300060009380000e70f8a7711121180012443e2f3c5b8018200b443e2e0c63b8182010052a0a6000d828400b4440005000b028200b443ca7647af91400120516004910d830200b1708005800b030400b05120410009b00401263bc006c00b221000f050e005800b020600b0036006c00d830400b63b60a10142240800f0036004800d80a04140036006c00d890800904f409e510980e0011002c006000b0842010002c005000b0882010002a005400c2820010002a005400a282001004f8006000c002a01404f809f400c00c041404f409e510780e00101680005c00b84880101680005c00b844801016823c94009805100e16823c94009804900e440a0054063900a00e44060054063901200e16822d045b6801900e53823c894e0100600e0026005400a901800d047c031d8e3900600d0026005400a901800e002e005c00bb8000110024005c00bb400012002e005c009ac000130024a6dc0c998080115372004c1009410012002e005400b9c000140024005c009b008011002e004800c1008811002e004c00998080110024004c00aa4100120030005001e808500d0028006001e804500e536e004c08b180801104be005c009980801100282da800a088100d0026006000a08c0011002c005800da0120100028005000a020140f0026005c009a4200130026005800b004a00e1680004d0fa8a0801100262cdd0fa86040120026005c00b804600e1688004800908050101688004d0fa86080120030006000c31000100038004c00e0d0001416d4005000a008500d17122f7c5ef8b000110026004c009a0a00130038007000e00448141672005800b025000f17b02f7c5ef87000121672005800b028400f0026005000a052001218c431886310120813003200640098128013167031894c882880130032089400ca02080f0038089000a210080c002a005d0f2120800e18c4318863101210130032006400b81210110032006400c810440c16c6004c00992040121d1a01480ac01110100038007000e210080c002c005800b060080c002c005800b220080c1ce4014802100508111b702d1000b8480812166e2cdc71a1802011003608014be007000a020638cd4bd8082812002e0048009140201200e6005c009018101400e6004800b824101303fc005c00a818101201fa00480098241011003c006d8c5001810503f6006c00f0010c0a03e42cdc71994020120038007000e0002c0b02ba38500ae80188100038004c00e028080a003c007800e202800f17b8004c5b180064120038073000f10600110390071d0dd888200a038c07190dd142000f0028007000d005080a003c005400a20240120038006800aa000c0a16d62f3c5b58a0800e436c86d9c17160000f003c005c0e22012013003c004c0e22012011002e004c00f160000f002e004c00f140400f002a00540e188c000a436606f80df0130012705606a00d58009113002c005800b0444010002e005c00b8844011002e005c00b9044011008435486d2001280a1b36004c6cb01420101672005800b024200f002a004c00e3020011003000480c6081080d0030004c0c6101080d031406290d1980200b0038007063b980200b002a061400d844200b002a005400f1c0000b002a005400a830800b002c005863b980200b002a005800d820a00b002c007000a830080d003800710ce830080d02ee2ce5c0c830080d02d605ad0c8070001301c203850c7801c013002a059400da01040a002a00a000ba400410525c2efd497900c012003c007800f07000141a98006c00d801280a0024004c6a6180080a0036006c00d980080b16c600dc00b102201216c600dc00b9022012002c005c0090884010002c005c009084401016702ce059c144000e166a2cd459a8a4000e002c005000b80c401016d404080a8034000e18c4a4ad495002441318c43188698001c013002a004c05f00244140026004c009801c013002404ac018a880010002e03cc0a3248000f002805140a29018014002600540a20024413002c005800b0a0200d00240048009030200e002c0058009830200d0026005809a00e000f002c005800b830200e002e005c00e048040d00240060009020841217ba0059486848400f0024004800918040100024004c0091880010002c004800c00244110038007000e050200e19ec004808c08440100030006000c008240d0028005000a034000e51ea021459a821800e17382f5059b80340110026004c009a400413178201bc009988000b01be006000c034001401bc006c00d829001401ba006000e034001401b6006c00a029001401b2006000c034001301aa006c00d8290013019a006c00a02900130024004c00a90088140178a38400a08c000b0170006000e034001317ae005000a00c400b0038007000e019000d18a62f7c00b805200f002c005800b300201051ae004c624880301051ac005c61c080301062460059890002480e0136005c009001840f002c005800b202801000d400b004c082080e6240004c04980c200f002c005800b200881000fe007000e011200d0124005c00b891000d51a030e461c0403012002e005c00bb00800f002e005c00ba028011002a00a400b282001001120220043b00080e002c005800b3004010518601e400e0100c0d002c005800b04088100026004c0098c0401317be2f9800980c200f00c82efc00e002a013002a004c00e3004011002e005c00b8812011002a004c00b300200f002a004c00e3004010002a004c00e30020100034006988630004030024005c00b8c0800c51600134026002481300340069e939800403003800705c2190000b002c00585c19a0000b0030006000c1c0000316c62cdc5a21600012006200c800a282000d005e00c000a284000c

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (72*i)) &&& 4722366482869645213695

private def growthGroup7Data : ℕ := 0x6b8c40d88120a0009510c845908b10a00096f546de0dbc10a0009002a007000e20a00086f4e004800ca02020e6f30004800a208020c6f34004c00ca02020e6f2e004c00a208020c6f2236e06a9900a0107a38844587d8a0800816588449087920800850f0c3e587b90a000906b8c3b987aa0a000b042831885eeb10000e6f16a1c1437a0a0011042831885eeb10000c6efca191433a0a0013807ea18d43320a00136eee2d8d871182000e6eec2d8d870988000c002a1bc073520a00127a2083e907d08a000b6ee468c0d1810a000b0f0c83e107b90a00116ee283d907a90a00126eda4de06dc160000b6ee00750472a0024126ee0075023220024126edc014409da0a000b6ed883cd07990a000b6ed2a15942b20a000f4fce2d105a210a000f6ed0a15543020a000f50922d105a210a000f4fc661c0c3810a000a14ce354c6a990a000a6ecaa17800da0104106ec8a15c00da01041079fe836106e88a000b509a80d501890a000f79fa836106b88a000a509a836906c90a000f79f6497892f08a000a5098835906a90a000b509640ec59a90a000a5094427472610a000a6ec43f907f210a00116ec2c2e985c90048128068dd7a019248000c6ebac2c5062201200e805ec2c5858240400e6eac82dd05b10140125050220844120a001202502cdc59ba0a00096ea6828d05110140118054dd49ba8b40000c8052f3b1e76a01400c6e9a005000a20120096e9a005000a200600b501ec28184c90a0012002a2b7984f206000a002aa04984da0a000a002ac26019f20c000a6e86f395e7320a001203bc2db584a208800803bc42d1849a0280084120823904608a000a5002820904090a00098042f37de7090140124ff681cd03910a0009112c46708ce20a00094fec81c503810a000b6e6846708ce20a00126e66c20183f90a00084fe481a903590a000b00262dac74c10a000879b2819903490a0012803cc1f183ea0a00124fe2818903090a000b803a2b3056520a000979aa814d02910a000b80382b2456420a000b6e5c813d02790a00084fd4811d02390a000879a23cec79d88a00084fd02d105a210a0010799680dd01f88a00106e5034c469890a00086e4e219050e210400b4fc080f101d90a0008002680e873590a00086e4c36e06dc10a0010799280d901a08a00084fbc80cd01910a000b6e369f713ee2180009798c807900e91800096e1e154419da18000b6e1c6de0dbc1180009453046848c01180009002a406880d2180012002a2e785a0a1800127980806900c09800098024806500b918000b8400805900b09800096e149f2d82f218000b6e100c885552180011797650d0a1a098000a4f802f705ee118000a8016f2dde5b11800116df2004db79288000f6de89f193e3a1800116de449985b5988000f6de22f8459a190000e79688015001898000a4f888019003118000b79646680cd0098000843a82f185e3118000879603930c3809800084f86354c6a9918000b0ffc46748ce918000b795a800100009800084f7e2f705ee11800084f7c78b0f16118000b79547ffcfff898000b6dde354c6a9918000b80123530f16188000f80103530f16190000e794c35306a6118000a4f78006c00da18000a6ddc006c14c240200a6ddc006c316a40200a4f760a60316a18000a800e35306a6190000e4f703930c38118000a067a2e0c5e0a060012002a2e0c5e0a0600127fe06f4de4e91100094f3e7fa8ff4928000a7fde6f75e4d90900094f3c7fa0ff3950000a7fdc7efde4c94100094f387f98ff2928000a7fda37ade4b92100094f367f90ff1950000a792a7f505b5940400f6d7e0bf4009240400f79267f4c5b5920400e6d7c0bf4009220400e79227f485b591040116d7a0bf40092104011791e7f445b590840106d780bf40092084010791a7f40fe7950000b6d7012ec009a082010002a006c00da3000084f042f185c221800094f0035f86a791002084f002d106a99080208123a40247ad101400a4efec04d8091a0000a6d5600482d9b2000114efc367cfe19408009790635306a714040086d54006c009a40400a4ef63d68fdf14100084ef63d68fdf141000a4ef440646a7241000878fc4674fdd90082086d36004c081200820878f83538fdd100220a6d34004c081200220a4edc3b785a0140200a78f27ec0bc48c0400f6d226de06cc140400f4ed22f305e610204126d162f705b190402114ed02e105e3160000803a82efc7f2100a00b78e63d48fcd880220a4ecc2efcfcd100420b6cf67df97f1120100f4e8e2dc05b8205000f4e8a318863120500106ccabf417e9204100b6cc8bf3d7e8a04100b6cbc0ffc1ffa300007043042d000ca03000a02ea2e2800c204800b0430006485a206000a7f5ebef97de10600037f5cf19de331028003135035b86b7102040a4e6a39845eb906000a78c83b7076e082800344822f706fb140200d4e5e37d86fb102040a4e623a7cf90902400a7f52bedd7da90480034e5c2f306fb140200d4e5a37d874f90280036c826bd4826902800d78b86bd8f9e886000a05b83a605b0906000a4e547c24f8490022124ae8f12cf9f914000b4e582d84626914000b4e521214242a60000a78ac6dfcdbf960000a4e5242d085a260000a4e507cf4f9e960000a78a67cec7c5886000a4e4e2d845b0900840c6c940065e28a06000a6c929c99392a60000c7f46be9d7d31028003789c396872d08280034e422e246a792020116c822d8c6fb104021278967c94f9188280034e3e41346a7182000a4e280ffc4eca0060124e280ffc4eca0060117f4023c811a24100137f380d0c0a730100114e1c7c685c498100116c762cdc6a9910200d4adc3a7c00ba50000a4e0e2f30f8815000124e0a2d8cf4919000114e0c7c40f491c0000f4e0831346d094020124e027c2d7c8112000a4e002f305c498100116c6278b0730902800d6c603f8cf84920200d4df86bd4826902800d6c5e7c00f7f101080d4dea2e79e1c110800e0a543ea45cf128000f4dec2d05e1b10a000f09c240bc5a0930000e4dea2e79e1a112000e0a5440cc5cf128000f838c7b1cf6309800074dda41346a9982000a6c307b38f6711800117f1a27644eca1800117f1627384e8a60000c4dba39acf5a101080c4db83a6074c160000c7f12c669b08260000a83847a60f4b08280106c1a7a08f4193000126c16004c009a000c106c127a08f4193000126c1079f8f3f9300012784a79ccf388800c0f6c0e79d0f381000c0f784679845e610600117f0a9b3c009a060011784279805e610480117f089b38009a048011783e792c5b190600127f029b1c009a060012783a6bd8f23883000a4d8c3a60b1f103000a78366bd8f23083000a4d8a3a60f22903000a4a8868f4826981000f78302f305a2121000f6c0a004c0092210011782c2d8cf1e92200126c06004d7a9222001278282d8cf1e12080126c04004d7a8a2080127f002e78701a9000107efe2f30701ac000104d862f305a0281000f6bfe004d7a828200106bfc004d7a7a8080104a8868f482698100114d7a4134826901040a01ca40ec5cf10a000b837278a4f13840600f08282d006a7100601204a43a505a0206000b08283a7c6a7108201204a436845a0204800b4d78bd1cf1610840124d78bd188269082012082840ec6a710420124d72787c5c1901800c836e7854f0b881800c4d5a267c4d0a05000a77fe7724ee3905000f7ef226784cea05000f4d52bc9d794205000a77f87700edf0b0000a4d502ce0ee110c000b119a53485cf130001177f276d4ed9084800b4d4876dcedb130000e4d46386ced894400104d4476b8ed692400114d427694ed51a000114d407694ed31c000101324005800ba60000c0ba0567cecea3000130ba07654eca23000134d280080010200a00c4d1a7628ec8930001277dc7638ec610600090ba07640ec7a3000124d082e2474c10600096b84efa9df4900a00d4d0040dc81b93000094cfe65ec9ba930000a4cfe65ec9ba93000084cfc6404c80900a00d4cf87594eae91008107edd06bceb690088107ed099d133a20600097ecb06b8eb010028104ce235486a920600094cdc756ceac91008106a5e754ceaa182000d6b6a754cea9184000c6b5a74fce9f10600094cc23fb07f212020094cc03fb07f212020094cbe25204b0206000812c225204b02060008002a5570aae20600096b5074e4e9c110200a7eae004c17b22800124cb074786c094040106b4236e07f21080211834e740870e882080d4cac7344e8891200096b3e74405cf15000094caa35385e611200096b3c74405cf13000094c9e2cf459c9208008430668f08c0110200a4c9c73f48c0110200a834c7408e80082080d44a668f08c0110200a4c92bbb0e7c1a000114c8c40f069e10600096b32bb9d77320600086b2e73b8e7690204126b2a6de4e749020412778a40dc81b900a0097ea80048009200a0097ea67369de192040084c807364e6c1c0000912740080009b00401177806dbce698888008126c40bce6910880086b202e785a091800094c6e36848c0200a00e002a35488ce200a00e6b0cbb45768200a00e017c35b800e21400087772409ccae880a00e6b0a354c6dc100a00f776e730476f8a0200a4c6c2cd0e61900280e776a73047f00a080084c6a2cd0e61100880e7e98004c28fa04200f7e96004c28fa04800f7e941d14496200a00f776035388ce900a00e6b04004c009a00a00f4c6851485a091800084c66bb0476f110200e395272a0e530a4000c7756728469f8a4000c4c647280625122000d00262d8c5e61c0000c002651485a0918000c002a2d8c5e62c0000c002a22d45e7a18000c1222360459b9c0000d77482dace3c900840e6aee0048241a00840e6aec71c8e37908200a01ec36608d0908200a83407190d0b882200a4c4c5638ac711800096ae671748ce902200a105e988d751a1800094c3623e400ca08200f4c3623e400ca10200e4c304674aae10280086adc714974c950000e77307144e2509200094c2a4600aae102200a6ada2f3174a950000e772aba50e2509200096ad83660aae102200a46d8710c8ce980200a002a005000e218000846d871088ce980200a77207104d0b882200a42da2e7c76f108080f4c223b7876f108080f771a2e7cd1609200094c2070f8e1e902200a4c1e2d00d1790a00096ad02d00de290a000907ae411c823a1800086ac8ee208ce902200a4c1636e06dc160000c770c70d4d0b882200a4c122d0076f108080f4c143b7876f108080f4c1270cc8ce902200a6ac6005c00ba180009002a406880d21800086abe70a0804902400a119a7008e00988000c4bf6b9bcdfd908200d7e766fc0df710c000a76f634f4df508c00084be649985b5988000d4bf02da8626988000d4be644605c4984000e4bc636846f2a180008002a2f745b6a1800086a9a97952f2218000876ea2cfc657892000876e82cf85a09120008029a2cd40f4210400a76e46f74dee09040084bc44b845a0912000a4bc240b0ded11040084bbcb92c5e7a1200084bac6f148ce900a00e6a7c2cf476f10044114ba66ea478e104200e4ba434c86b2918000a37602f34ab3898000a6a7822dc45b218000a6a726ea478e104200e76ce6e64dcb88044116a6a2cf4dcb10044114b9a6e3571410880087e566df4dbd900a00c466036e06dc100820846606dd86a99808008002a0384452a0108124660687c6dc180200a4b8c367c8ce980800876bc6dc8db80800c117e526dcddae9000c11114837946f29808008002a005000ba4040127e4e6d68dac106000a4b763e405b0904800c4b7244605c4984000c4b702d84735984000c42aa39ac74c184000c4b6e6d4970910c000c76a86d34da588104117e4c6d39da9901041108f62da85b5184000c4b6c6d0570710c000c4b62367c826902200e4b60367c78e104800e4b5e3c705b0902200e769a37b8d98884040a768e2dacd66904040a7696467cd97882020876942dacd93102020803e8007800c204800e769034d4d97080840d768e2dacd66900840d0f88007c00ca02200e76824e60d94880220c4b5c354c6dc104040a4b5a36e06dc10202084b582e246dc100840d4b563a606a9900220c76802dacd93100220c1102007800c204800e4b4eb814d92900c00810582f3059b99000114b4c35386b7106000a10e4367c6cf902200b10dc367c78e104800b10e0367caae104800b10da3c70aae102200b7dfab7e56fda09000a7df896552cd209000a7dfcecd5d9a109000d69fe6c345b1901021269fc6c345b190802127dfaad556faa09000d76626c20d84909000d7df896412c8a09000d69e2007800f260000d765c6bc4d78904800f69d6216042c204800f4afc214440fa0048114aec35385c498080114ae22cdc6dc110080d4adc3a7c00ba50000869c42f30d6f950001269c42d8cd38990001169ca6b7cd389c0000f4ad631348c014008124ac66b496ec91200084ac42f305c4980801169b868bc826902200d69b63f8cd66920080d4abe67ecaae102200d69b26b14d61900840d69ac07a4240a30000b69aa07a4240a30000d7dc095512a9a05000a69a6206440ca05000a69a211f407ca30000b699a006c00da3000116998006000c23000114aa82efc5df93000114aa6313462693000114ab22f7c6251300011002a007000b230000b7db0007000b2300013697c200c401a05000a762261c092f0b0001169782e0c5c21300011761e61c092f0b0001169762e0c5c21300011761a2f808a50b0001169742f5c5eb930001176162f808a50b0001169722f5c5eb93000114a9eec245e3104040f4a9c512ca2590600117da4ec1d6e2105000f0ff85e3c5df94080124a8868f4aae180800f76082f3059b920800f6952004c00922080114a8e2f305a0280800f4a8868f4aae18080114a8668f0cfd90140114a825570aae10082080fa65570aae100820801ca40ec5cf10a000a82c868a8d13840480f04a43a505a0206000a06183a7c8ce9080812346ab670d1a084401104a446005a0204200a3464b664d18884081104eab65cd17908401204eab658aae1080812061840ec8ce90408124a7c688c6d0900a00c0f86b6456ca100c01282c46860d0d880a00c692248b85b19012012691e2d8c917103001200265570aae10082080a8a04cc5e7a180009002a007c0102006011002a007c00fa40400368f840687f621800080f2c005000e218000868e86778cf0118001233b66768cec8c0200982ac67496b88c0200933942f20ce4890040e0ab22d045e7910040e7d70eb75d6f900601068dceb6dd6e140401068deeb85d701402010436240dc7f210220094a343f9059b980201143623fa87f2102200968dceb75d6e1804010436236608ce90240084a32467459b9804011436236e08ce90240084a30468480d100600375b05584cbd08060030ef82f605ec100600e82aab5accdf924001168dab5a56b416000124a28005000a200600d0450412c78e100600e4a2400800103800008002a008001026000087d6066a8cd6102021133506698cd20206003829a664ccc888060030ed846007f61006003330e6618cc208060034a1665e56aa95000094a1465dd6a999000094a10b544cba911000968ca941951aa50000968ca94116a8290000968c8b53d278a14000968c0b52d278a11000932e865cccb7850200968b665a1d61910200968b0659ccb29c000087582658ccb11102009002a1d140e2a04020e32c26580cae8902009757c65606478902009020e6568cac920020e020e366076f120020e82986518ca20e0000e757446746cc101400868ae004c00ba014008002a00606312100412756e467476f101400868ac004c00b201400868aafa90c9c2082009755c64c5d598b0000849ae2d045a0900440e1c0a32bc657880440e689eeac459c100221004f62ce0c9210820091c0a2f205e4080440e689a6478c8e908200904502d045a0900440e6890d11c394a002209688cd114392a0022096888d10c390a0022096884d0f4388a0022090e2039acc8a980020c754e6418c82040600332186428c83890021149983984c7710a000b49963984c74122000b49943984c7210a000b49923984c70912000b7d3c6338c6714800107d3a6338c6719000107d366338c671480010753c3cb0796102080b685c2f3c00a209000c75383208641102080b685a2f3c00e211000c68580384070a18000b75326364641112000b685a0384070a01080c68580384070a18000c498a398499890a000b49883984998912000b43ac39a874a218000b7526634cc6908a000b49823a7cc6890a000b4980633059b9900011497e2f04c65118000b683839ac5df9030005002a004c009a06000b683c32b06269440005683a32b06269840005683831345df90500056836631862690c000575123e407c5886000549622d0474c100c0117d1e625c63590600106834004800920600057d200bc401aa06000568323a7c74f906000575066294c5210600057d1a1090212206000b68303a605c4906000b002a007000b230000c49522d885b0906000519ce3e447c78460005682e6270c4c10600053128624c7c58860005682c2f705df91100083102505ca0b8884011682a2f705df9210008682861c05df911000874ee61dcc3a8910008493c2efc5ee101200f7d0c0234090201800268085d1cc2e900300d74e6615c82c120080f68021a8000921008107d04e9c5d3820c0002002a005c00ba00300e002a005c00ba00300d6800e9b9d3690c00020d3e5314a62900300e0d3e5314a62900300d7d02e9add3520c0002002a004c009a00300e002a004c009a00300d0d36557834d2003002308e6110c2084c000274bc60b0c14880180b3076479493608c000274c860e8c1c901008f67f01a35664a01008f0d0060d8ba3100180d0b9c2d0462690c000274c060ccc19101008f67ea1765663a01008f67e82e245b510c000a0d0060a0ba3100180e7cf8cfcd23ea000a1274b66084c100b0000d48ec58dcc06130000d67e22db092b1000a1248f22db06a71000a1274ae6038c068b0000e48ec58dcc06130000e74aa5fe0bfb0b0000a0cda2f3059a9000a1174a65fac7718a4000f48e25fa859b924000f0cc02f185ee1c000102fb238f07898e0000d2fb04e186720e0000b0cc02e105e3160001248da2e105e3160000d67c6b2a88d0a08080d67ccb2aca63a08080d002a007000b23000077492e920be0910100848cc5f08325a00180d48ca4eccab1900180d67c0e918bdf1101008748a5efca6390c000704962f7c00a20c000748ce004cbde208100d48cc9194bdda10100874825ee8bdc90180117ce2004c009a01801148c8e8ec9d9904100845fe18f031da01800267b035b06a710180027ce4354c5ee101801001ec37d86fb101800202805ea0bd3901800274725e8964b902100f48aa18d0319a02100f746e35b46bd881800248a25e446a6101200a746a5e38bc6881800248a0354c6a610180087cdcb249648a01800748982e785cf1018007489c007800da01800774602f1cbbe090100b679c2e70a62910100b6798332866510012082e9e5d34ba18c020020c205c74b8e160000248704118b8c1200208486e5c20b839c0000f7cd0b1b9d149a0000e67865c04b81130001167842dac5c4a0c000a2dcc4c14b72098000a82785b60b6b8c8000274485b28b650b0000d48665b24b64930000d002a2f7562fa018007002a2e2962fa01800748503128b609008208484e2f7cb5e900820848462ce46251050007484431285ef911000774382d10a9610180077cc65ae4b5c21400087cc0004c037a01800874325a8cb51118000d7cb810141cba18000d48385a6cb4d918000d742c5a64b4c118000d7cb617c01d0a18000d74285a4cb49118000d7cb4159409da18000d482e5a3cb47918000d482859f8b3f118000d002a004c009280080f078259c02f1a0a000d741c59945f70c4000e481e31285cf160000f481c39acb1f100c00e002a0070009b10001067302d0459a903001201c22cd459c160000d2bec4e186720e0000d2bd84d949c98c8000f740c5788af090600117ca0004c009a0600114800e7f49d990090080b9031205b82a00011069831885ea340001047e816ec2dd20600026718568c73590600027ca23a605c4906001000aa3a7c74f906000247dc5700adf900500f0b5e56f0add906000273f6569cad3086000247d456a45b0904200c73f25690ad1086000247d23a605b090600087c9ab07160da06000747c82e785cf106000747cc006400c20600070b3a562cac5150000d66fc164c2c9310000d47b85604ac01c0000e7c96b029cf8990000d66f855e4abd118001147b42d045a0904080c73dc55d1cf68d0000c47b255c8ab890900101e743390672089001073d655c1cf50d0000e47b255c8ab890300101e743390672083001073d055b4a8a880220747b055b0a86100220773cc55acab5109001166f6b01085a20900110b0c2d04ab4904080c73c655a0ab3903001166f4b00c5b6a03001147ac5598aaf100220766f05590ab1944000c66ee5588ab0944000c002aafdc5b6a018007002aafdc85a2018007479652d45a9900821047944ecd5fa100480f47924ecd5f9100480e479446755f8100480f479246755f7100480e73ae549ca92094000e66d254a4a91914000e7c90004d1dca01800873a82e24a6d100c0117c78095d1d8a00c01129a8534c64e0b0001129a034d4a56088400d475a5094a129102011739e2cec91e098000d47582cf459c1500010739a3dd059d0a8000f7c742ce059a928000f474e2e785ce140800f002a005000b228001266aa2d0459a902101228b4516c5e4098001166a02d045e79050012821c2efc5df9041011738a5110a218804207474236e05b1900420773865110a218820207474036e05b1902020700262f7c5ef9c0000c7c6c467000e2004207473a2cd459a914000e669a5098a14914001027543a5c9cc098000327424e7c9cf058000309da39ac735918000327323a5c9cc098000347384db87359c0000c47362e105df9a0000b47340bf55d1a10080c03f8005c17eb40000c473005c55d1210080b088800580b8b20000b73665050a09882400f469c323874c100281173625044a08081800f43be32385ee1002810735e323c64e080280b472c3a28a07120800f735a5030a050c0080c0a4a502ca04940080c73565018a020a0080b0a445014a01920080b469c381474c100281143be38145ee1002810469c381459b900280c43be38145a2100280b734a323c771880280c472a2ecc9ff940400f0a402d049fe1c0000f469c323859b900280c0a3c3f8c5e3104020c73402cdc59b902201166140048009202201109868e5000ba00280c733a4fd89fa0e0000b6682493c9f9902801227e24fb89f6841400f27d24bac975881401047184f985ef904400c47104f8c5e7909000d5724312859a90c000c03d6005800b208800c47004f545ec104400c46f84f0059b98400117c56484c909102800d82144ebdcc6102100f82164ef1cc7102101001b84eec9dd200c007666c008000f200c00c666a4ed89da900c00746f6411c826900c00d82104ebdcc6102101046f4411c826900c00d73104eb05a0900220e7c5213fc28020600117c5013fc28020600117c4e8de4009a00220e27543a5c9cc098000527424e7c9cf058000509da39ac735918000527323a5c9cc098000546ee2f309cb121001146eaae115c1950001246e83fa87f5100900946e638146fb1208009272a40b46578c0400d272840b49c98a0400d72f8312859a90c000a002a2dac00b280800d72f42f6059c10c000a002a2dac00ba80800d46dc35389c7980400d46dc35389c7980400e002a2d0400b300400d002a2d0400bb00400d09c8004912db00800d09c8004912db00800e664e2d8c5b190c000a664c2d8c5b190c000a664a2d8c5b1960000a66482d8c5b1960000a46d23f909c8900900946cc35395bb9006012663c2d8c5b1960000d81fae5909ba880820e81f8e5a09bd080420e270e4e189c288402118200e5a09bd080420f270237a86f5080500a270033909b8882021009b433909be104021181f4e5909ba880820f26f04ddc9bb880900926e64dd09b9042021046be4db8735990000c46bc2f045df988000b064e007017eb10000c46ba0bf55b4a40080c078200500b8b08000b46b605c55b4240080b72b6339c9b5880280f46b24b9c9b6102401172b2339c9b4080280e46b037fc9b4901801172ae339c9b2880280b46ae3aa09b3108801172aa4d8c9b0890080c09984d889b0110080c72a64d749ad888080b09924d709ad108080b469c3ce874c100280f43be3ce85ee100280e469c3ce859a100280c43be3ce85b5900280b729a339c9aa080280c46ac2fc89a69104011065a2cf49a89900011098a4d405c1904020c72922cd059a102200f66140048009202200f09868d5400e200280c469c339859a100280c469a2f045df928000b72884d1c9a28c2000f660e4d189a2142000f72844d0c9a1100280f660c86110cd200280f660a4d049a0105000e66084cfc99f10c000b727c2e7059a1c0000f7c26005c0092c0000f002aad68080a04801202882efc5e0908200b65fa4cd899a940200f65f83a6059a106000b26544b5496a821200e46942efc98b114000b46924c5474f904080b46902efc73090c000b72684c50730908080b65ee12a000ca08080b72644b98973084080b468e40ec81d904080b002a31dc00da01100e725e4b9c97410c000b65ea4ba95a3a04080c25b04b5496a824800e25a84b4c968041801072564b345f7098000d01e64b305ce118000d65e42f30965900501146862ff45ef912000d4684acc0882110080d08aa2f745eea00880d467e8cf800ba08800d46743040953901080e466e2ff45ef910400d466a4a705ef910400d724249dc93b089000f65c8e481c8f909000f092035e85ee181000e091e49985b5988000b24d649a8934889000d723849a0933889000d65c8e46dc8d109000d091835e85ee181000e091649985b5988000b07542f005df909000d65c61224009b01000e722c39305e090900107c1a006c00a209001024b82f0892d888200b24b034d469a888100d722449489280c4000b65ba493c9271028012248e32b06560824011465e49145ef906000b465a48cc5e790a000b721a312859a90c000b0900005c00ba09000d03d6005c00ba08800d464a48cc59a90a000b4644488c59b98400117c16484c909101800d04ce11985b520c000f720c482890493000117bec117422e23000117208482090393000117bea117422e23000117be811605e7a28000d7be6116059aa18000d45e22cf557a9c0000f45e02e7957a9c000106572006000a20c001001b82efc09030020026568007000b250000e656210fc0fb2018002656010fc0fb201800245c8005c8f7a08080f71f0478c8f0049000223cc47948f2082080a71ec47648ec082008a08722d048ed902080b086810cc5ce250000245b231348cf1880008655030988be9420012654e8b49168a0c000a03808b41167a0c000a654c30988bb1420012459c35308b9103000a07fe45845df905000a457a2cd01cc242000d6528446062690c001265262d045f0918001271d2444c8888880410651a442c88a9080410652434f062690c001065222d045e51180010651aaa58886908041165203b6062690c0011651e2d04613118001107c0ca3515ca00441307c0ca3515ca00441207c0ca3515ca00441107c0ca3515ca0044101a762fb85f7088080d650c440087f90c0010650eaa201e6b0004126512aa241e7300041265100f341e720c00127ba8006400ca0c0010455e0070009b10000d650843b087510c000c650843b087510c000b6506438886e20c000b6506438886e20c000c81bee34c86a128000d65002f045e09c0001064fc431c86290c000c64f40048009203000e64f0005c00ba03000e64ec005c00ba03000e215442a485388300050754428c8501030005074c42747309030005719442388458a0040b45364234845120040b452e2e785a09180012002a005000e2180010002a005000e218001120f43dd05e2898000501ca2cd45e79180005718632585e40980010451e2dac5b59180010451c41d88389c0000c71803a5c74b8b0000c450e2cd059a130000c450c2cf45cf1300012717a2f945f28b0000d45062cd059a130000d06f60df0823a12000d06f60de8825a14000c44fe4118822901041164a23134821902201164a039ac6a19042011649e89f81b9a042011649c89f4175a0220117b880dcc175a060011716640e87cb8c4000c649431285a0144000c716240e86b30c2000d649240ec5a0142000d002a005c00ba0120106478a945c57280101103bc00480092108009002a0d580093040009067a007800e21080127b568978009a0140120672405c5cf944000e03bc005c00ba24000e03bc005800b244000e44ba2d0059e9c0001044b80cdc19ba600012818e4020803910800e7b4e005800ba60000f64480115517a08400f64402ce45ce160000e818c4010801908400f818a3fd87fa0c80009818830987f48b0000a71343fc07f7908400f6432353c7f4140800f643837d87f4120800f7b420c9418ea08400a7b420c88080208400f44aea87c5a09804011712ea87150f1088009642a004c18da20400e7b40895512aac00009642a004d129a180009642a894c009a08800904280c00090201100e6412a7dc7c5108400f6410a7dc7c4908401005ac3e047c4108101144822d0459c14080124480a7bc7c0120040f002a2cd462520c000b44740ae415c20c000b7af688f000c204040e7af488ec00a208040d4472a7a54f420c000b055a004800b220400b055c004800b220400b446ea7914f120c000b815c3db14f09042010815a3db14f010820108158a77d4ef10c001063dc3da07b390c000f63e4e20000c204040e445488a400ba20200b63e0e1f800a208040d4450889c00ba20200b63c62f7059a9210009048e2e7800e218001263bc006c00b221000f63b60a08141240800f442c2f307a8144000e442c2f307a7148000d63b22f305e610c000b63b009fc5ea214000e63ae055c5ea218000d63ac2dc013f204400e63aa2dc00aa208400d63a43d207a410c000b70e034f069f88c000b441c2e245c490c001002c02dc000b224000e44182f3079f144000e04a02f5000ba44000e04e02f5000ba44000e04ce2dc000b228000d44102e24798909000d440e3cb879790c0012440c2dac796105000e04d22cf45a0140801004ce2dc000b224000e639a8810131b00100d63988808131b00100d7adac72c5b6b08000d636e2cdc59b90c000804a62d045e7908800804a4005800e2088008635e33907819009011049e339078110084117ad63bbc77694100086358c6ac124b00041043e42f305b19402012048a2f2859c930000d04808778081301000804803188009b010008047e3188009b00800d70aa2cd05c490810117ace004800920810111db4361c5d0070000d1da0361c5d0070000e70a22d045ce10480127aca004c00ba04801281283af475e060400d04602d8c7601048012709a3aec74b0a0100d43d02cdc59b900901170963adc5da0c0400d045c2f3075c904801143ce2ce059c100280e43cc2dac5b5900280e04422d04759920200e7ac808a0009a02080f7ac6089c009a10080c002a006400e21200136336006400e212000e81230240754880500d1d383a6c74c85200106336006400e21200106336006400e21200111d2236206c4081100f43b639ac735109000c7078397872e062000b1cbe397472d8a2000b7074391c721091000e43a63918720911000e43a22efc5e090a000b43a036046fb1220008632638c85e61004410631238c85e6100440f7ab438558c3a002403630637e9c199020403437c2f346fc9060011437837dc6fb140400f002ae0c00e12024012002a005000a200240a01b800710dca000c0a002a0050009288000a037a2dac59c148000a036237485b19001105002a2f30631a00111003462f405e791800087050369d4a3081081162e2368c6d11010811704c35fc6be8e0000f032435f86be160000f704835ec6bc8c1000a032235e86bc141000a62da869d0d3240200a62d886950d2240200a704035cc6b9081200a43402f7c5c1901200a703a35c46b4881200a002a05f808e280200b433631285c2101200a43343134626910080d43343134626920080d4332a4ec6b29801011002a007000b230000d002a005800ba60000c432c005800ba60000b43282f3149a930001243282cf5499950001243262efd496900c01243243539498901401243182efd496900c01262b2006c00db80000a701e350069a88c001162b034c85b510c0011701a350069a88c001062ae34c85b510c0010701631345ec148000d62ac004c00ba48000d7012350c59c144000e62aa004c00ba44000e430e34c85b510c0011029a056000a211000d029a0050077211000d029a055c00a211000d029a00500aa211000d70043134625128000d62a4004c00b228000d00ea2f3059a180201180e834d069a88c0010002634b45ec102040f1a523498613858000d1a462ff464c0a4000e1a443484613094000e42f4346c68d10c000f1a20326864c868000d1a1a342c684044040f0250312008e28040106fec34005ec18800106286313400ba88001042e433f867e90440106fe633ec67d184001062840488090a840010023c2f5008ca42000f6fe02ce4625106000f627c0058009206000f6fdc2e7c67a094000e62782d0067a908400f002a2ce000ba48000d42d62d1067290a000f19c22e805d0042800f19b8336859e02c000a00ea2f3059b9802011002a044059ca300012021c2f7c625130001242ca335066a130001242c62e7059c930000e020e2e7859c920400f6fc433306668c1001042c2332c665141001001f62e7859c920200f6fbe32e865c890400d42c0320c5e5110400d6fba32746578b0000e01f432705a2130000e6fb632c06578a2000d42be2ce45cf101800e195c32b465608300116fb0a3e4650911000e42ba03d800ba11000e42b832a45ce101800e42b632a059a930000e6fa8329464b082400d42ac329859a111000e62722f3064d900a01180de322459f894000e01c82cf45a0140201018ba317062c882801062522f78613114000b6f9a31485e5094000b014a2e705ce111000d428a3144627900880f014631345e6102801151b0312859a90c000b42683040607102080e425e2ff45ef910200d425a2fc05ef910200d6f8a2f945f2898000d00d82cd059a118000d6f862ce85e5098000b42562e705ce111000e6f822f0c5e108c000b42542e245b590c000b00b22cf459a180401000b02e785ce140200f00aa2e785ce140800f42462cd859b980801142442cd859b98100116f742d99450080880e620c2d905b1900880e42402d6c59b984001142382d045a09c0000e42362cd859b9820011

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (72*i)) &&& 4722366482869645213695

private def growthGroup8Data : ℕ := 0x405c159c1bf202d84a040f00361e843d0801f70080100078010001e003c038082000d801b0036006cc050058015002a005400a980a014233a36e06cf8d9f30280110161bd437a66f4a828103c00a8015003e007c40d004c04f6f48de8dbd120a040f80aaa20d4412881414081e0054009001f003c602802602737a16f40de7d050207c04d5100a1fd43f20a040f80a2de79bce379b414081e0078597801e003c038082000a8020002a005407010a0015003e005400f900e00b003e007c00f801f3028010004c00a801f003c602802dbc9b792003e0078055007c043808ea1d143b800ac138085011943928760015827010dbc240426f06038104e023b78d808cde30070209801e0028005400aa024208003c006400a801541084100d701ae065d808803820454328015002a00540d0209001f0028005400aa02420a003e006400a801541084142c9000e0b23002a8640030591001c164200550980072865002a005400a81a04110026005c00f001f601401ef431e85b76f7a14028904942928511374c3242111052846508aa11141fbc0000a16121c50584871478000162c205838b08160ef0000245830b05160c2c15e0000580cd01b6033406dbc0000979e482cd413a8262340024136026c375d15fa608083800f001e003c007802910504d809b0dd7457d988020c1b3e00806a90d5200a4414007c010001e003c014882800f0020003c007822600400200040005400f1818008003c007800f019e002d026f3c9059a827504c4a80049411a82315da2bb005a0051023614ac291e7888b00090028005000a001400ac01c005000a00140028500883800f0020003c007820b009801e0040007800f1016011003c007800900122824012008001000120024501802d40ab09f79d43548031105309a5016f3a06a900c220a0a26084837e089305404129fe88ce119c79c006c00244b309666e6c1e3c054105a7f44fe681b5e6f00a8812002c005c56706fc0d40010010c0098015002ac28004800900120032005185000900156e5a005402a00e020b158c2b1000da7e5015102824ac00b892b4fc4038204501120214040807c0c500580124faa1dcc3b9a58000b00269f4c3b987734b00016007c00f801f003e0620820009079c0f382abc08d00700120f381e70557809a00f1b3e367c6cf801e031041107fd00a201360c0740003800b801200260054702005a7d04f9edbcdb8481c08111552dc1400e001c023401c22b045608ac1550b400039b81b702142edc040e02098c480e482a8db7809a00134f849f0417b27c00304824004cfff0013002612088280099ffd0026004c28110500133ff8004c009830420b0038005c00b36e80b04016005400e00176dd8342002c00a801c002edbaca8400582ab002c005400b001a2090036060000a801b4d0001e005800b001c002e74000241558014002e0aac00d10483a1003800581d0801a2090024004c0098a9a2029024005d82600173fe6324003c00b00140024005000710580120028005000b000e20b0028004800a00160034412c121823bca03fe4018904800a8015004a00480312090c7718eef27c6240062412002c9e5c00b00150e1001c2408338b6c715143c000383b886716d8e2a28b80007001e003c007800f05840084f429e804df001e0a280102a24544001c003814500280090b9c6068354ce020078012166ac0c86a99a0400e00242e718188d533208022004859ab02f1aa6621004000e279a003800541c1008801400289e6400a85820104f30005c00b80150d0401e1e7812f039104a81e0002800b2797002c005438100700140026005800903820110038005c00980120b04020004c00a001600241a0803c00a0013002c00481c4008801c002e004c00905880100026005000b00120d1001e0070009801700241c2003800e0013002e00483810070a810482141800f1500812603e0048009301e10284140080010002000400068824081808d204640640c11053fda7fb2ff61feb9e0000b004029f453e001e350001029ec0100a7a003c740002053e802014f800787400040a7b14f4008000f170000814ec29d400f001e2a080107f2980cb018602e005304d80b1fc9602ac05000a60983410548258400a848220a60167f1580530090015826006c00d801b14c8064082400d801b0036298c0c8104801b0036006c00db40400a6d38074c0098013780001037d86fb00161bec065002819000174ede00482c0409059a046a007000e0c0a00b2f1e07517faaff401098249d953b2887a6d140c0484d3b22764087ada2418090980150d6c1ad45258b01013003800705240406000d824291c52380164ea8c004841fe1bfc26d0cc4dc0036090a4500300060011006900b003218d400c802200e20149d393a6b4ed6cfc0d040513a4a74883be28d41a08058015002a00704af005900f5faebf645b82fd8003301a008801100170024f00004000b801c0038005c5810088a291452d98800c034100b002a289c0110022043040e005451380220044092081c00a8a24004400880a410380151448008801101182076cbad971b2db23a78000187d64fac1f593eb001e0045e362fc6002e41340582053c6b5f8e005c5eb80c880b78d4005d7e3104d01c0814bf0d7e11a09002e021184d7dfa73713b2004802860880195f707d2cfa508d00111434bee8fa8273611a0022005c00b83c5002e710002c1dc801b002e005c068408887a10f4286000f1c0080b6ca400643ea0019604081400797dc1f4b3e94234004537da6fb1426becc023109801900320064250860440a5f56bea84eca72b0c0c026007800f001e003c19800280098013002635b832800500121688abd800984c08107892f1281ff89d9180c0269c5538b001b003c301804c00b801b003c0064134009001214122820009012a00d00300060503a7122c08024281800b8013140ad100048009801b003c00641340092f955f26005c500813040a5f2abe4c0090a0102608140b713842f9418c4059002841e0018003005556200078019002a280000a816400a11a4274c00c80190260814015800a855000260b020505cf0bdd3e1e7c380740078824020a95a0226211080d067a1f5000c80194048814b7443bf0017002e1218041af4b62406209abd114005801500380050109a1a0013048409080df801e3480028007800f001e003c6900051b093611041efe2830840626e24dc49b8537007800124dbe9b7d28a26de0f000269b6936d26d94db61e00050f4d1ea03d3e7a781881070019096623904720a1040a0032006400f0015080d028005800b001e0032284102800c801300320064700205027600ae005536681c20140032006400c80190320814005800b001e0032184102800c801b0032006421820500190036006400c813040a0032bcd800c89a40260814d78dfbe3f7b0026081a04431926b04d6002d406c00780b511589abd35781d000a7802bcb97969dd601a0814007800f001e003c314002800e00160038004c180509af1d5e38efcc631039001318c4bc6d78d35d801e0026005400a801505dc03c004801000200040008018500480200040007c010030a0090040008001000206600010007c00f80200040cc0002800f80120ede261483040a002f03ac006400c1860014130026005ea1d6e300842225fc4bf8c483ad850108484bf097e189075aca02109001e003c007800f3c0000d003c007800f001e780001899d533a897a12f20d8002000c80180aee005403820a055012ee006400c3060011066611e800c801860c002425c84b90bd43ac26010844134897000320061830008805003ac006400c146001412dc99b44b6801e08218281f1c5b0904d23380188829ada35b37ebefd78032104059a046a006400c0c60009002e005dad900176088018004c009801300263180025dee265e4cbaef6c0b80042efd5dfabbf1ded006c00812aa2575ad4895c180c01a005400e021e47ee84280244aa895d6b522570603006078e0f1cfd59faab00600a0032006400f801f60c0012007c00f80170032c44004400e0256003e00784850071cdd39ba7370e6d81860100040ef08009970b30090222e785cf0b9e18c4018304c13e827d4c7e005d8081089cc85db4bb61dde808a40f7d46d61dac42637021481c24c9767092f77760d2002000b0016003c007c5005088016002c007c00f0a00a11002e005c00b80177400022005000e00141242068084800a001c0026004c0d01090014003800503c201c02140718018c00f001e03c0010005000a00140028058103874c0b44168839a800d10909160032245848a801c81400300061315855d182802619b000f801c003e028285000c801900320064f0000a260611be018d30283a00095d046b3c735830e0618018b9b45b52e7216d4022903400f84000024007c03050a001800286fc5aac80e0812002c01512fb8015002c828b9897301be376f00608829aa7b54e7e6e978c0c410400140028005000a1e0001437b26f61aa4ae4f022902623144633548118c0452050deb9bd66a92b93008a409801f003e007845f002a4120026007c00f00130054824007c00f801e1174012904c00f801f0aee22e0035007001f003e007c00c058200d37486e90dd19ba21808826006000c0018003e87000217130d9f5c56367c0541041b7e003ed4c400f004e0124b92005809800150121428005800b001e002c00a9038009a5bf073a005c23200a0019003096f0abc0066012002c006000b001600d081c6cf8d9e9b3c367e01a80482e40895112a004d02500988970026225444aa062013112c2254009889540d00260e7c44a8013112a80a804cd9d9b3a36726ce003500588446a52209da96802a80d1046223da96352b009c018d4a443b088c6a50018a02843ab52b05f2d4a8036004001e003e006000c806a012003e004c00c8577005501a007800c019e00260138030009801f00321e08031405001e00260060288006c008003c007c00c001900d4028005400a8015002a01a803800a8015002a00540350059b36366a6cd0d99806a01216c62d8c5b18b6300d40242cdc009088010fe248804459b801210fc21f44a40088844104621100a3006280a1046208c411814600d8010056843d01750a2001b002000f001f0030006403500988441088007c00f0440c0a1046208c00f001f0848410211043b001f00301023034411801e10ea00642031061b10361eb7f55aa861800c362c6c556feadf50d100186c40d87adf95bf81940030d8b1b155bf8b7ec3600060019003221ac42f061800c0032006443486fc0d10018205443408680de25840031a8004b50e240064b400059b10361ead556fc065000c361c6c38d871b0e0d2001810a8016b4fd69f81a4003000c8019003200643480060017002e005c00b0290211003c007800f001e01c0814962800c8017003221a00446240b6310a2207c20a40980180030b7ad6f514500120024213c427084d024501a005400f801f109801a082020680170026212da20009001c0cdc006000c830280d003819b800c001f064101ab7856ef0017107a04a08216f0adde002420f409410402dc4adab78063101640081078006000c07a6588001e006400a883b002a05900203fd083700320064094104001335b46b64d6c00e200f002a04152b4044c421081a1f1041800190032809082000a80190032006101600400190f5a007d2b2a0602085ba21df800b80170909020004837a88137dc82c4003400906b50d6c00711c000580120dea204df710b4000b00241ad435b001c470001a2f30009001200264c0104410a0214042808501a8009001710221ad9f6f071000d002e0690409801c47000162f505c50052166e0143045a67b4ce7634ec641a80088810101e95606310382013101a20312ac0c620704026007040508091010034805000e080604c812e006900a1a8f351e6a38d468350012697020016e307fe00d4016004859b8012003e612004400980157da6d2d58a0005801f003e007c00fb0082080ffa005c3812dc5007041069116d92db15b602b0004d6d79a435b5cb6b456000980120fc40048009081481000241f78009001210290200064d1680190f8e10a08216d61a3f5b56b6a85600098019345a00643e381282080032b62400c87bc0250410007000a801c002a01c082529ba53649ec93e862800a001c0038005400a8c20209017c005c01007b01808410005000e25342046068802400900be00401ec06021040014003894cc81181a2009004000803d40013180841094c43d587aa7d7c70080503d587aa0f50006060210425304a5efaf80100e004140030006000c0020034401294b9296879402e43010821296252c4a5694ac628004025e0f3c94a000a81a021400280080010001423040121d283a507820024c8400485e7877d059400700832072d6d0ef011003bd16400125ad81de022007352c8002400543bb8013002619010501010013002a00543202098015002a005400c26400130026039400a80150c808260ad40503ad53378190104d6af801300261dc09202090016002c007c00f860600e4a04940528024ff18a001c1d802b7801c003834080242b7876000380070681004801c0e8212dc00e015200949f893ed27b24fa18a002800701e60741003805480240170b4017141cfc320209001f003e007c00f8f0001300e001580ef825b1e00010004c009801300263c0002039c87380e6e1cd8780009801f003e007c00f9e000140032005c00e24d11a00418006400b001449a02a008307358e6b1cd639ac3c000987000dfe1bf836a0d8000c00261bbc009ad150b40016004c00986ef5a28268002c00986ed0026b44c69000586ef0026004d6890ca000b82929321263ad110b00820d091a11b42268423240031a1234236844d0846480068e6116d62efc6300308213003842d036f001c128081800705c506de0038248103400c8017216892c01580078018002e2e2925782d000f0032006400c801c055001e006400c801800380b2003c0090015002a8f9007400798b7317041e083c007800f00320064c5806d60a81020006400c00120026019084c36586cb00320064c50005827404e8006000c18c000b17082e0cc438c770604816006c00d801b003e0c0902da0786c00d7c1af0801c01340d0d761ae435b90038020044008801100221e00026005400a8015002a3c0004c00f801f003e007c7800038016002c005800b1d00010002e005c00c00143180022004800b80180028330004c00a00180044007c061801069c0d38008800f80c3002003e007c00f801f004c40e108c00a00180d22830800923e247b04c019f036000100210042006c00d860088b67cecf8d9f3045a010701a005400a80150cac0c4801df3b801e0036918d00c04406400c8a005431f00182877cea007800da4634030110190032280150c7a0060a1d22c801e0036cf6802c044019e033c007800f0c180022ba25ebc31b86363030022006c00f05960044006c00800d801e0044008800d8012c9359285e19d1a001a207002a007800d81980078028564400980137464016083c009801200380050cc0005001300260065224b0120070032006400c80195088018006400c80190032c11003000c0b610030006012240600160028005000b05900100ad615ac038801f02a041017fc0098013484c25400402ff05fd0becb16c80c40900120026005400c18180140bf00048009242122a002017dc0a485f658b4206204c00900120024006180c00900180030006000c00a180d002c005c24904030c0901a004800980130030a06004c00e001c00380051c80007001c0038007000a330000e0038007000e00146a0001c39cdd0880160b60280603c00b8012002608946120073e56003200611ffa0600880b7a171800a821e00c050ef95000c801847fe81802202de85c6002a16f0030143801900308fd59c700680880b02160400c801918c00045744aea05b50b68618004400c00190b2c00880318010018003200880110063002583ab078acdb9f800c440e006400c0056002a01d005000980132b22e7d8034107903b002c005800b030880c0af415e82c0801f0150410004c0090017002c780005000c00180030006098200680180030006000e0d40010002e005c00b80171411022005800b0014002c9c0003800b801c002e005d3400078016002c005000b0f0000e002e007000b80171d0001e005800b0014002c5c0003800b801c002e005cb40007b35f01f800480092810811002e005c00b8017501102200551d98013002a00e204c00c001808b802c81824070556578aaf1000e0138013166a005800b0016063001c007000a001400381a4003c00a001400280050384007001c0038007000e3c0000c473e8e7c29f053d312002214e429c05370a6c303003829a05330a6414d46060078012002e00780100c0c0030a58e6e1cdba3992a0101814adcdb39b5472e4c0202d98780437c5ef8b8846007b3470a52005800b128020b09a0cd1826805297400016005800b0b84002c6a0002c00b0514056a00500660062b0824282dac5b58c1400e7314e625997b33021c0022006000c00190032130083000c001800320064a2010600130026006400c306001109f013dc27b04f5181801c13cc27904f109e8303003c0090017003c008060600280120024005000a1c0800d0024004800a0014341001a004c00980140028d0100340098013002800519020068b6a16d4ade807f87200120024004800a0014581001a004800900140028a82003400900120028005030210684d372c0e57d1ae150080c09a4e579caea35a29010160a4598802910522c03004998780437c2ef858906008b30e0028029800a128020b09a0cc3426800a6710001610502630b630092003a04800a001400282f04d400058017002e005c00d8944011002e005c00b801710844222f045e08bc100284a0802c25304a51cc212b40e040580130026006c00db09000d56360ea958d126301a2024006c00d801b00360e0802c00b847e022a005004e006ab0824282dac5b58c2400e00368c7d96932d14046004006000c001800303c0004c20c0476083011d478000980140028005000a0f0001303820aec0e084741e000268c7118da31c46363c0004d18aa313462a8c4c780009a31a46328c6918c8f0001446308c5d18c23171e000264840907846e241c5003048906920c08d8482ca006092307460cac01c8408e000f460a8c0d180b2c8010611a100c02a001600380c0c039efd844446088c0c1c2006801c002c0058231806480f064ef7e51812301070801a005800b0016002cf00003c00f801c08c40058061203801c0038007022f801c40e0024004822f045d6600024004800903b90772cc0004800b001607420070188207001c0038116400b031040e08a800a4229b2bd780001e1144227844e6574838003c00b0b6a002ce3f43a0007044465661111959078000d0024004c8e580443008820007c00f801f003e63000208c291855582ab1806a00403b907720ee41dcb300011555aaab05e6001330088220ee41dc83b90772cc0004800b03fd036a006c038805001c07e62f7c1f9138000d002c2cd41f803ef268001c00701f98bdf07e41e0003400b0b3507e00fbc3a00071138226e44d889a83c001222680fe0886006007800240fdc89980ef22640f0004800e03f317be0fc85c00068016166a0fc01f78b4000e002e005c00b80170780022005000903ee0024881104800c001207da0049082209329f653cca7194e83c0013002c00481f400124108824004c009801300260f0004c1f003e0002a8aec00e20a2a950030aa5000e09c001055260061549001c23800228ae01ee03dc002c070204000c801900320064c6000603cf079ce36487a918080d076c0ed41d903b4066001c0048009001400386600014009001200280050cc0002bdce7b9af731ee59e0000f64d8c94d935b26a09c0014c9a5934326764cc099002992b326564c8c98c870005326264c2c98192f886400a7b920e001c0001320e0022007800b00120024a060041141037f06fc0b6d03800880160032006400b0861010002c006000c001610c2020c95206c38bc7176158004c1af80130026004c4380083dc27b82f701edf9e0000f00280dbc1b7001734100120a3400a036d002c70200241b7801406dc004c704004828d06da0050009160800906ce0d9800f00142890012005c0c30207002e405404400b0360042a005840a8080013030c0bd8009841501300240d801af8012042a02400541ae01de06b8262004400a835c06b80778486008b23b003cc8e800e11280096476007991d001c225001cc8e41adb23806b044a00241a9801e06a400542a80098b3744d689a9136110c01154962ccd5250b331250026008191680126458252004d91a32336466c8487400048012003c007800f0e800090026005c00b00154c40026004c00e001e002a842404c00f033f00260cf008b00900140028008000a062400a0026004c00980130d020260ce000a8015003c98080480350016002e005534000780120028004c00a88460140024007000900122092024042800b0017002a9c0003800f001e003c0078680405001254402d0059a8494010002400b400b001409280200c8401680160028125004000f001e003c007988040503190026007800f01a080a44a8004c00b80131290022004c00f0209003802a203d50caa17003836840c24050016002e0c38186860880f1fac0af07eb2a120e0801a0c0c0098013002c890404c0098013003000718240082a08540e86b8029007201116c6004c009801720580242d8c0098013002e41300495032a05449a040c0388090bcc00260048009902c0111798004c009001320980222f3000980130026405804400b80120026005c80b0088012002e005400ba0190120032006400c8019005881a006000c0018003001310315002a014422040c03900902e216c2891a05d00780110038007000e001c1c0401e005000a001500283204051901a24305a205b91420078014002e005c00ba8900110228067400a80130162028004d4f80bcc179e224404400a8176002c0059141007b1ff0024004c160380800e058205d800b0016458001ef600160001c002c9c00038009001200380054d00207a9ec00a42d0000b84940100026005000e02bb0720022a7ad4f5388d7118031802c15b82b7002a88e80630080018056c0058009204601000280ad400b0012410c020e2254f3a9e644700b1002c1560016002c00581830058254002c005800b030600b020c0a90152222b03840160a6414db1eb0026038104414b8296002800541c1005801c0038888c147188801463ba006c14200164620012005c105801753a40458042053b87670ea8848870008c0a670e8e1cd10888e0010002c005000c00160990020004d100a201638e406403800a001400282da8e40006a9a253422da85b5108500d002e006000c001711a0022006000c001800302c0803400b8017002e005c5808088012003800700090b0100d046e08e408b0edd061401a007000b01d6002e0d8004400c801900260065900407001c0038004c00e320080e00320070009a1e402450260865c200e941d3a06a00441030206040c081878000982050408353000d80d040a0024a5f80c980123080222a5f400982010026520044800da97903fea5e00492052976002604580099840111003c007800f01e64410816074800b8013038a210302800a0014002800515040070017002e007800a9508005002a005400a801e2c0101e069400a0014002a208903800a00140028005051200700140028005400a889040a1a9c31886a70c621089026007800f001e003cd20002809181230024048c0542080b630026004c00b9409012002a00540c380150851016005400a8181002a10a202c5b18013002600608288090015002a005800b190041402de05b80ad01596208024004c5a20b70168803030400098d531aa4354c0606053d46020805a80092882011002c005800b00160181820f51008201690024a20804000b8017002e005c060608816802cc05998afa7000127a8204100b200125104016007800f001e003c0303029e9f810402c40049441005001b0036006c00d80c0c0b02c0057c0afb15e4038024056c021815a02b26410051494a92816e0a49cc600082926524a2f7549214c000f6fd0a4114818cd52604024034006d00a642a6424401406800d6019c85488a080280d0017a02990a890910057a6a00550a8214f2a8002402c800d80870028074001406800cf019c85388a0802bd32002a85350a61490012003002c400e00b003a000aa3894730c7518e800b804c05900b1010e02c00e80028c5651b8a36c5ef80c0c0f0028850c00a00140301816c49509d8013005420610358922139002e0254412407213a013484e400b899000d6242025c04a8094130401aa2d800b8b9c00b410a803c02580120024004844600680410086849000d9884014

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (87*i)) &&& 154742504910672534362390527

private def growthGroup9Data : ℕ := 0x10161e913d216f52828103e027bd207a3ede65050207c0556202c4012e2a0a040f809ac3fd87f287a414081e174108530f450dc830204444b30f2509ac3c5070008835c50da8425431a06081206b8a1b5084a86c40c1022de01080a10041fe438004424dbd0f26f04de0950005a83b617ec2f9e7c10a020b8060830d06130b0702001d084505e20bb168240580320170af315e4004d00b0073755416282c10579c100098056829d05320a52150023009585130a11eb4d010039ba4b09d6138f3a505400400155022c26d40820a020a6e80825584720923400412dcfd044b086410e6800825b9e207b40f481d0854008401b40929fb13f5a2a00088032dca9b94a7e14150010dc94735a02e16805240031b920fac40562e7c91800737231cd62d11013998000c6e443eb05a22025324001cdc747359df0173e4a40031b8e27dd60cb00610c0104a7d1233a46748ce91880086e162f745eeb05c5808016dbe899a933540164700045b678b9c15062a0d08a00536cd166a1bac375a09400a6d962e705410a824828014db2459a8a87150e8850029ffb0016002c2a1dc080040015002c0058190b81000a7fe49e8d81ba7a24440824ffb000e001c1506e040029ff5801400281badc080053fea002e005c541381000a7fd0005800b0a87702001507c46a61fc11a9c6a00021fe8801b01c8004d54000541ef3f8035306a71b000087fa0172c00d801356000149df4fdf8d4c1a9e4c100213be1fbf1a98353cc4200436a9002c35486a7aa800086d5035480090d535600010135c6fb1019002c8c400204760df6203200594480040a6118ee0058fdeb4040087f9e3538fde8d4e4030412da706a700130026f000021b4a8bcc16682d8ccc0008bfcc002eda51b49a80a00f4eda36606cc0d9820580209db0f161fae60004230021b4780130a54295500c1043c783f5268b0fd00c0a00b6cecbf817ef8c4d4602016d98d7e82fcf3ec68c0402db2c104d1a9c41348302053fb03ea435b85b090680037f56005c00ba734405401afea17d91f493e9041a000db2789d910a60bbd034001bfa63e12f155e2c90680127f4e0dcc5c50b6142c0016d920f981f2e5f4a40c2035b211f283e56be8480c406b6393e24be6d7cd114400a6c707c457cbaf96228801895a86268b63189a4902049b191e925f226b4c888406a6ff209a3538826907000a13dc31206240c484081822fe3c4f5801e1aa488a002db1109ea4de89bcd114005b6205f024134f6f903040a6c3ebe008269edf206081406f46a98d5378644700045b0d104d3da27b40c90005361916d62f3cac7118800c6c2e4134f661ecb3140014d8585b58bcf2b1c468002a0e19ea33d447aac43400889cc3d507a9c6a7121040a7f107a74f4c9e9b20d0022fe1c5e61e921aa644408384d4103c209a3a7c84820536061aa67904ed9102a00f6c0878f874c1417205801ed80400f0bd4137a80a803db000bd4003226f1016007c1bb3c5478a4f19043800f7814634cd1c0bb41060814f020f1812eb35ec2141029e020b9f25d66bd844820526ba168039ac6a7109040a4d6c2f706a99e19206081426a081d903b209a5041029af6904d16c63a60c1020509a81d3e3a7c826921040a6bb876ec6f28de52140814d76ddfdaf245e466c00045aec9da23b42768084c00405d03378767cecf33000124cf636047f50fea21c001099bc59b9037206e4380021fae896516c2866903010435ac77bcef747f210640087eb423e44a2083b4009826fd604ad8944111e801304e0d41d243a463fa8885004b5a50118996400ba10a0096b4073f4d17901b201c01ed674e7e9a2f2036403803dac79be437ca2f3080a408b5847768eecddd9200a80e6b02bb29764bbaf2310010d6017632ec5775e4620021fa11c7f38fcee988e000435745d4eba98e3291a00096ae4ee75750119c6044014d5c5dce2ea02338c088029ab48bcc5d22ba40ac0008260736fe55706a710282086ab8b9c45b191fd210481ad56069b8b6a16d44221035aab1be517986f9080a408a5df20366f686a711480086a96b924009ae464210410d511db7ae3d5c784428039aa1bb6f5c72b8e0885007353d76da6ea0dd3114200e6a74eda4dd41ba6228401cd4d05b1ae2a37204220821a980d9f3458367c814104350d7678354c6dc10a200b6a18ecec6dc0db82190016d42dd9d0e981aa6432002da813b391d3036e0851005886104100cbc078a29000c69f639ac735903b258001906245e31afd1d3e4a40031f7d80170e0c005d148006086110c0217c1afa29000c69ec35b86b70e6b2c80018d3b8d7a9af535ec5820031f7c810202040409034007418335c2b7996f291440087de62d856f2084142880110604d702de35bc44510031f790f1c5bc820f90a2006256a189a2d8c62692404124ac869c56ed9ad3221081a9584aae119d2ab841a0021f72b4d7763efb850190053ee3763cd351f70a06200a7dbefb75d8db4d04064014d3485ef8c4a16c64c00849a659aa33546ec589a0005b4ca17be31285e6130041169922e0c5c20b632600824fb6cd4e1a9b82ea4c40035a600bca1672364c9c0005beda35346a660b9934000b69802f2859c8d93270001ad2fc5ef8c4a16c64c0104a0b81a5d34a051ac50240734ac34a46944744920480e82dc36e0d211a41204501efb3c00f87e00026808a0452a4955c166e3538903007c16b34804da874c102600f7d9c1f0c0098019404c0229520aae0d4e166e488203da54001f17a815d9011407864f003e2d006fb280600f694e2f503ee8019404c01e1f7000f8df61680a08203dd7d9a3625d6685c4241043af5173e4bacd0b88882084a7e2d00735919d211041094f46a98db8343a40a082129d903b20765570a0410434922ab82d8c74c18202084a763a7c74f955c2410410d2356c6155c75de6240045f63348b5afefb15a010093ec46914b5f9f61b8020114a4e67ac5e6119d3808006d1ec8ce99e9166e60500452928c9633ce6794882207251d192c6774cea110240e0f0286c50d8a1b17400010947064b0c2633a84409039f5a8c620030159d810109001375a866f8cde980600b7d68318800980136880020fac863100130026c9000440099901233a6404a021043469233a36e06dc180420868d866c881b8db83004412004cc80919d320248108212870b63332a663cc03005a4da233a4674ca397000128294644cc89190f180c0060bd05e60bcc17986018045a178bd417a80e8d0c02083e961d3e6314c4a114080e7d2a2d84c609894224101cfa28c43188531084c40021a09986e30da61b1001c01341130d661a8c34a00380267f66124934984821a0004cfc088c126616c643008492398b9e2e8c2d8cc12008b3ec0038005000e282401148e02f5c5e097df21a0004913ca1b155f2f0e4c008499e917831c905e04809103a43558d2b1a0b67948100a7ccc90c1217ac5e428400f04e4b613a212d80416001df2f96c348465ae500c10441372d7ce88071b91180077cbc5afd21116b84030410f994b5e16bb16884504021f323a1f743c2d108a080433b22d3e2e1cb4f118080d67625a58b4a94f2230101acebcb48910a2d2046020359d390c52cec59d4e02006be592ce659c8b3898c00117cb003d817e8042582001ace88b3496682ccc511003a09616531dc65948600c07b39e2ca22cdcb28140180f825458d8b1a16331860020ce70b1a8d812c6450c00412060bcf1cd63a50901807240b166a39ac81d910300e48142ce46250c4d210601ee82c657946b195e280c0392020bca17be313484180805ce17982cf5d05160800d672c2da8af80b71250801a90087b80b35166a4a020359ca15ea18942d04942006a3e8286c557cace1300212670a3f0cacb9596208440ecdd8ab00e6b5802412801df2523d347a4afd9051003b36457b02cd4a82930800e66c653d0a7994f2380101acd886c98bcc29da605004608c14e929ce539447000433611a6e53aca7510a200d7c7aaf455e82bcf460101acd6ca5c14b7296c46020351d50bd0179e2f408c0406b358179e3a50735921800e66ae2ce46268c4a213001ee7286578caf28d628600382a28016002ecd51301003b353179e31345ef921800e73902f20a298bc8120601c005400e0016634e8c0402c29d142328444e9c8c0106334a1c08e6e9cdc908c00f6674ccc49d713ad441800eccc999893ae275a843001d99bb99027724ee1086003b33266624eb89d6a20c00709f24ea49d413a723004190414626ab7f72fa4824025f118016002c2da90620054103189aadf9cbd94090097c44005c00b8b6a4188014f8845b52b7c72ee8814029f100b6a56f6e5d9202805331b26fc353c9c1120500a09aa353c7f20d4e301201213546fb0fe41a9c482402598c93791fd44dfca04804b31826fc37d89be940500a09aa353c7f20d4e2812012cc549bc900926ec4824025989935672c4e584906008be12097212ec009ae0000f65f64c945ce0b9c282401d03d494a92e325b4212203997a12dd25c02cf4922007b2e846684a045e7a0c200c24da32b09360bc3192001a11a9581ab024612d08000917591fb23f433f0c090013def088c111d174a08a00b7bde110c1a1a2e64114016cab800a001416d4ca000219528411082045c506800532a3178045c05df90d000a002a44ec8983de75802004005489c912e7bccb00200800a91312276f795c008010015225e44e5ef23800802002af78def13de14013004005489891307bc0d00400800a912f225cf77da0040122c6179e2ff4893930080d653444945c48c97320101a8b146540b392246490403915e0bfd167244808c0406b28a220a2f7c882118080d64fe3a7c1b690d641480160e7c00a001c45308604015ee8b8c801e801ad1c0008bdd1718e0e78079a58001045222f405e7907b230200af72a06cb25d64b8c18003d92f0c6218c485a5030405325342d20234046a460009002a006400c21ae40c801cc92081d8e9f207669000319238c4a18942f60a240063246208240fc81e907001264800d79136835d4290012c8f881990341b4244a002591f103320643684894007323906bc89b41aea1280097b72007818b801c4290012f6e000f03170038852003a0661030205e2d04b80004bdb401460078009a70000e7b66354c59a0d812214020f6b01a02a447156a0a003d914aa432028404c8c20053daa18c4a909520b10800e7b50a8d951aaa344c10012f695516aa2c5456981002990f0b9f16723fdce80005321d16803fcc6539a0400e8184339c7e88fcf11c0020f6447e68fcb1f6241c0039ecb8b37166e3e508380083d96166e3a7c7e691820107b2a2cdc74f8fcb2304020f63059b8b371f6241c00419050faa1f523ea08160068ce71f223e3c7c7047000f7b163e4c7cb0f9420e0020005400c801805b881c003d903b89053eaa7d0c40808c0b71f0e3e1c7c31c0100e7b1489091210042580201c0b305cf0b3916724a0803d8ff801200260109c040073d800084007000b270000e81643df87be8f7c134001ac7f85f30b6b53da430803d11e8b9e16822d04861007bd7c7116e22911d20c200b7aed02ae05540a94184020c7dc0090b380404850802d8fb001217b001d90c1005a22e054a3da87b4a1c000b63ea005d4ee8b9e4284016c7d000ba9dd173c860802d8f982a50026004d0e0005b1e217063d5859c9310009002a2db45c5003741c002200545b68b8a006e83800418e78d371e482d04848806b1ce1a6e3c905a0908900d6366a6a45b50b35211401ac6c85a029a61e0870100418d8a9a8166e3c04d04008b1b0534e2da859c108600d635ca6985a20f013808021027477b8ef71dec431003deb521f343e60409062007c09b1dd03ba077390c40107ad487cd0f9810241880203b907718ce41dc42d000218d50d8117982f30d80006b1a8002c0058009b1080086350007000e00136410010f5986b28bcc1db842210498d30b3716c62d8cb80006b84f1d6e3a5875f8cc001063482f307350e6a3240022c68c75b0eb61d6a44820398ce8eb01d603abc8908088eae1d583aac755092080e811c3a3c7458c85142201ec6647460e89166a484403e0460e7717683260608406b1951ce233285ce141080d43aa39687288e4f3090022c6507190e35707048044158c20e071c0d0220811201a1c01c0a354c7021002c0b7ab237f86ff4086204480686fc6fe8dfc1bf64089039eaa81c1038a00714600053d540028004800e289000a002a36f86ebbd504044806c5d46e00dbf529640064410d78b41179e2f3c891007407f1b34365c6c8081280a62e0367059e8d95248401e86ac6c08b371b0070020350d50d81166e3600e00406b16b62d4c59863ba31000a62d2060c0c18c774620014c589c0e381b70344c40029ea58016002e8555300406bd4416c605b0009b04201002a631286268c4d310101a054c5ec0c4d189a4a020340a98c4a189a3134a40406b15116d434d9496138000d62a02d046988cfc213001ac538009a1814300816003808f0d0442de00710c0206b7de1970327465b878000d62702d006450b34230801a85505fe8c7d51e445040160360c7118f831ecaa00093d350026a3c5478254001280d431bc63d0c792920024f4c8009a8ef51dc924004806e00da1782a3b504880280dc01ac2f7d476214100501b802f45e0a8eb412200af4d4009a8ea51bca50004406e00cf17bea3a50a0802bd320026a3a1473a890011625c02f45e0b12d412200ac47461b8b6b1790422103588a0be717be2f7c8c1006a128173c2e705ce142800f

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (87*i)) &&& 154742504910672534362390527

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 16927 ≤ i then 7 else
    if i < 10394 then
      if i < 35 then
        if i < 18 then
          (growthGroup0 (i-1)) * 8 + 0
        else
          (growthGroup1 (i-18)) * 8 + 2
      else
        if i < 2866 then
          (growthGroup2 (i-35)) * 8 + 3
        else
          if i < 8475 then
            (growthGroup3 (i-2866)) * 8 + 4
          else
            ((let z := growthGroup4 (i-8475); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 14263 then
        if i < 12548 then
          ((let z := growthGroup5 (i-10394); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-12548); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 15655 then
          ((let z := growthGroup7 (i-14263); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 16480 then
            ((let z := growthGroup8 (i-15655); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-16480); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := directMatrixGrowthGuard matrixProgram growthWord 12 21 i j k E || localOK 2 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (directMatrixGrowthGuard matrixProgram growthWord 12 21) db mask 2 21 i (rowActions i) = true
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
private theorem page4 : Segment 3200 18 :=
  by decide +kernel

private theorem allRows (i : Fin 3218) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (directMatrixGrowthGuard matrixProgram growthWord 12 21) db mask witness encoded 2 21 i
  apply enhancedPairedRow_sound (directMatrixGrowthGuard matrixProgram growthWord 12 21) db mask witness 2 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 page1) (append page2 (append page3 page4))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 2) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G := by
  apply original_short_case G connected distance (by decide) floor ordinary atA atB near
  intro K _ reachable same floorK ordinaryK atAK atBK nearK independent
  exact direct_matrix_growth_search_conclude (total := 3218) (root := 3217) K reachable (by decide)
    same cap floorK ordinaryK atAK atBK nearK independent matrixProgram growthWord 12 db witness [0,1,2]
    (by decide) (by decide +kernel) allRows

end Erdos64ShortCycles.DirectDistance2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V _ G _ a b connected distance cap floor ordinary atA atB near
  exact Erdos64ShortCycles.DirectDistance2.complete G connected distance cap floor ordinary atA atB near
