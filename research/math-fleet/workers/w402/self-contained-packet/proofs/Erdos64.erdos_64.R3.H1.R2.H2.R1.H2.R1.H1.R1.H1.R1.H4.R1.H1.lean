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

/-! The degree-constrained graph certificate for marked distance five. -/

namespace W402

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

end W402

namespace W402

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

end W402

namespace W402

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

end W402

namespace W402

open SimpleGraph

theorem placement_name_injective {V : Type*} {G : SimpleGraph V} {a b : V} {xs : List V}
    {k : ℕ} {E : EdgeList} (s : Placement G a b xs k E) {i j : ℕ} (hi : i < k) (hj : j < k)
    (eq : name xs a i = name xs a j) : i = j := by
  have ib : i < xs.length := s.size.symm ▸ hi
  have jb : j < xs.length := s.size.symm ▸ hj
  have same : xs.get ⟨i,ib⟩ = xs.get ⟨j,jb⟩ := by
    simpa only [name_at xs a ib,name_at xs a jb,List.get_eq_getElem] using eq
  exact congrArg Fin.val (s.distinct.injective_get same)

end W402

namespace W402.EdgeMinimal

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

/-- Ordinary virtual-machine computation proposes a deletion mask. Its Boolean
verifier admits every completion only through this ordinary-kernel implication. -/
theorem deletionOK_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n cutMask markMask : ℕ} {E : EdgeList}
    (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ z, G.Adj a z ∨ G.Adj b z → G.degree z = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (ok : deletionOK n E cutMask markMask = true) : Dyadic G := by
  classical
  let F := patternGraph n E
  let cut := maskSet n cutMask
  let marked := maskSet n markMask
  let f := labelEmbedding p
  have edges {i j : Fin n} (edge : F.Adj i j) : G.Adj (f i) (f j) := pattern_edge_holds p edge
  have labels := placement_names p
  have pairSize := congrArg List.length p.pair
  simp only [List.length_take, List.length_cons, List.length_nil] at pairSize
  rw [p.size] at pairSize
  have size : 2 ≤ n := by omega
  have namedSmall (i : Fin n) (small : i.val < 2) : f i = a ∨ f i = b := by
    change name xs a i.val = a ∨ name xs a i.val = b
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
    · rw [h]
      exact Or.inl labels.1
    · rw [h]
      exact Or.inr labels.2
  have checks : cut.Nonempty ∧ (∃ v, v ∉ cut) ∧ marked.card ≤ 2 ∧
      (∀ x ∈ cut, (x.val < 2 ∧ 2 ≤ F.degree x) ∨
        (3 ≤ F.degree x ∧ ∃ y, F.Adj x y ∧ (y.val < 2 ∨ 4 ≤ F.degree y))) ∧
      ∀ y ∉ cut, (if y ∈ marked then 2 else 3) + (F.neighborFinset y ∩ cut).card
        ≤ max (required y.val) (F.degree y) := by
    simpa only [deletionOK, decide_eq_true_eq] using ok
  obtain ⟨nonempty, proper, few, saturation, numeric⟩ := checks
  apply delete_certified_pattern F G f edges cut marked nonempty proper few _ (fun y => required y.val) _ _ numeric smaller
  · intro x hx
    rcases saturation x hx with ⟨small, lower⟩ | ⟨lower, y, adj, markOrHigh⟩
    · rcases namedSmall x small with ha | hb
      · rw [ha]
        exact atA.trans lower
      · rw [hb]
        exact atB.trans lower
    · rcases markOrHigh with small | large
      · have incident : G.Adj a (f x) ∨ G.Adj b (f x) := by
          rcases namedSmall y small with ha | hb
          · exact Or.inl (ha ▸ (edges adj).symm)
          · exact Or.inr (hb ▸ (edges adj).symm)
        exact (near _ incident).le.trans lower
      · have high := large.trans (degree_of_embedding F G f edges y)
        have notHigh : ¬ 4 ≤ G.degree (f x) := fun bigger => independent _ _ (edges adj) bigger high
        omega
  · intro y
    exact placement_degree G floor ordinary p y.val y.isLt
  · intro z fresh
    have zA : z ≠ a := fun eq => fresh ⟨0, by omega⟩ (labels.1.trans eq.symm)
    have zB : z ≠ b := fun eq => fresh ⟨1, by omega⟩ (labels.2.trans eq.symm)
    exact ordinary z zA zB

end W402.EdgeMinimal

namespace W402.EdgeMinimal

open SimpleGraph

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

end W402.EdgeMinimal

namespace W402.EdgeMinimal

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

end W402.EdgeMinimal

namespace W402.EdgeMinimal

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

def propagationOK (n bound : ℕ) (E : EdgeList) (steps : List (ForcedEdge n)) (last : CapacityLeaf n) : Bool :=
  match steps with
  | [] => leafOK n bound E last
  | first :: tail =>
    stepOK n bound E first &&
      propagationOK n bound ((first.first.val,first.last.val)::E) tail last

/-- Each forced edge holds in every cycle-free completion of the same named graph.
The final witness covers all remaining completions, including smaller ambient orders. -/
theorem propagation_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (steps : List (ForcedEdge n)) (last : CapacityLeaf n) (ok : propagationOK n bound E steps last = true) :
    Dyadic G := by
  by_contra noCycle
  induction steps generalizing E with
  | nil =>
    change leafOK n bound E last = true at ok
    cases last with
    | shortage x why =>
      exact noCycle (omitted_neighbor_forces_cycle G p x floor ordinary atA atB near independent cap why
        (of_decide_eq_true ok))
    | deletion cut marked =>
      exact noCycle (deletionOK_sound G p floor ordinary atA atB near independent smaller ok)
    | high x y => exact highEdgeOK_impossible G p independent ok
    | ring x y path => exact noCycle (closed_sound p path ok)
  | cons first tail ih =>
    obtain ⟨forced, rest⟩ := Bool.and_eq_true_iff.mp ok
    have expanded := forced_named_placement G p first.first first.last floor ordinary atA atB near independent
      cap first.why (of_decide_eq_true forced) noCycle
    exact ih expanded rest

end W402.EdgeMinimal

namespace W402.EdgeMinimal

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

end W402.EdgeMinimal

namespace W402.EdgeMinimal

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

theorem growth_tree_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n bound : ℕ} {E : EdgeList} (p : Placement G a b xs n E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (db : ∀ k, EdgeList → ℕ → GrowthNode k) (fuel idx : ℕ)
    (ok : growthOK bound db fuel n idx E = true) : Dyadic G := by
  induction fuel generalizing n xs idx E with
  | zero => simp only [growthOK,Bool.false_eq_true] at ok
  | succ fuel ih =>
    cases item : db n E idx with
    | invalid => simp only [growthOK,item,Bool.false_eq_true] at ok
    | terminal leaf =>
      have term : leafOK n bound E leaf = true := by simpa only [growthOK,item] using ok
      exact propagation_sound G p floor ordinary atA atB near independent cap smaller [] leaf term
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

end W402.EdgeMinimal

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

namespace W402.EdgeMinimal

open SimpleGraph

/-- Produce candidate exclusions from the current named edge list. The generic
checker separately validates every saturation or cycle certificate it uses. -/
def automaticReasons (n : ℕ) (E : EdgeList) (x : Fin n) : Fin n → Exclusion :=
  let graph := E.foldl (fun graph e =>
    let a := max e.1 e.2
    let b := min e.1 e.2
    graph ||| (1 <<< (a*(a-1)/2+b))) 0
  let matrix := W402.BitTriangle.adjacency graph n
  let row := fun v => (matrix >>> (22*v)) &&& 2097151
  let degree := fun v => (W402.BitTriangle.vertices 21 (row v)).length
  let candidates := W402.BitTriangle.cache matrix x.val (if n < 16 then 6 else 14)
  fun y =>
    if x = y then .loop
    else if (row x.val).testBit y.val then .possible
    else if decide (y.val < 2 ∧ 2 ≤ degree y.val) ||
        (decide (3 ≤ degree y.val) && (W402.BitTriangle.vertices 21 (row y.val)).any
          (fun z => decide (z < 2 ∨ 4 ≤ degree z))) then .saturated
    else match W402.BitParallelReach.search candidates x.val y.val 2 with
      | some path => .ring path
      | none => match W402.BitParallelReach.search candidates x.val y.val 6 with
        | some path => .ring path
        | none =>
          if n < 16 then .possible else
            match W402.BitParallelReach.search candidates x.val y.val 14 with
            | some path => .ring path
            | none => .possible

end W402.EdgeMinimal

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

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles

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

end Erdos64BoundedCycles

namespace W402.EdgeMinimal

/-- Find a branch in the increasing list of labels present in a 22-bit mask. -/
def growthChild (data label : ℕ) : ℕ :=
  let mask := (data >>> 5) &&& 4194303
  if mask.testBit label then
    let before := (W402.BitTriangle.vertices 22 (mask &&& ((1 <<< label) - 1))).length
    (data >>> (27 + 20*before)) &&& 1048575
  else 0

/-- The theorem checker validates every inferred edge after decoding its labels.
The zero address is reserved for absent lookup entries. -/
def decodeGrowth (bank : ℕ → ℕ) (n : ℕ) (E : EdgeList) (i : ℕ) : GrowthNode n :=
  if i = 0 then .invalid else
    let word := bank i
    let tag := word % 8
    let data := word / 8
    if tag = 1 then .terminal (.deletion (data &&& 2097151) ((data >>> 21) &&& 2097151))
    else
      let x := data % 32
      let y := (data / 32) % 32
      if hx : x < n then
        let v : Fin n := ⟨x,hx⟩
        let why := automaticReasons n E v
        if tag = 0 then
          if hy : y < n then .terminal (.high v ⟨y,hy⟩) else .invalid
        else if tag = 2 then .terminal (.shortage v why)
        else if tag = 3 then
          if hy : y < n then .known ⟨v,⟨y,hy⟩,why⟩ (data >>> 10) else .invalid
        else if tag = 4 then .grow v why (data >>> 5)
        else if tag = 5 then .named v why (fun w => growthChild data w.val)
        else if tag = 6 then .branch v why (fun w => growthChild data w.val) (growthChild data n)
        else .invalid
      else .invalid

end W402.EdgeMinimal

namespace Erdos64BoundedCycles

open SimpleGraph

def growthGuard (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel bound i j k : ℕ) (E : EdgeList) : Bool :=
  W402.EdgeMinimal.growthOK bound (W402.EdgeMinimal.decodeGrowth bank) fuel k (program i j) E

theorem growthGuard_sound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {k bound i j : ℕ} {E : EdgeList} (p : Placement G a b xs k E)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ u v, G.Adj u v → 4 ≤ G.degree u → 4 ≤ G.degree v → False)
    (cap : Fintype.card V ≤ bound)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (ok : growthGuard program bank fuel bound i j k E = true) : Dyadic G := by
  let q : W402.Placement G a b xs k E := ⟨p.size,p.distinct,p.pair,p.edges_hold⟩
  exact W402.EdgeMinimal.growth_tree_sound G q floor ordinary atA atB near independent cap smaller
    (W402.EdgeMinimal.decodeGrowth bank) fuel (program i j) ok

theorem growth_search_conclude {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d bound total root : ℕ} (connected : G.Connected) (positive : 0 < d)
    (distance : G.dist a b = d) (cap : Fintype.card V ≤ bound)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H)
    (program : ℕ → ℕ → ℕ) (bank : ℕ → ℕ) (fuel : ℕ)
    (db : ℕ → SearchRow) (advice : ℕ → ℕ → LocalWitness) (labels : List ℕ) (within : root < total)
    (start : checkedCopy (d+1) (namedPathEdges d) (db root) labels = true)
    (verified : ∀ i : Fin total, guardedRowValid db
      (fun row j k E => growthGuard program bank fuel bound row j k E || localOK d k E (advice row j)) bound i = true) : Dyadic G := by
  obtain ⟨p,_,geod⟩ := connected.exists_path_of_dist a b
  have len := geod.trans distance
  obtain ⟨xs,placed⟩ := geodesic_placement p geod (by omega)
  rw [len] at placed
  obtain ⟨ys,ready⟩ := checkedCopy_sound placed (db root) labels start
  by_contra none
  apply guarded_row_sound G floor ordinary cap db _ total _ verified none root within ys ready
  intro i j k E zs state pass
  rcases Bool.or_eq_true_iff.mp pass with removed | pass
  · exact none (growthGuard_sound G state floor ordinary atA atB near independent cap smaller program bank fuel removed)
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

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles.GrowthDistance5

open SimpleGraph

private def blockLengthData : ℕ := 0x1cb47d1a7c3700002c104aaba612ba60cccc5594d313c3353d389000058530569f67b3d0cc560a14a08c261989a9e9000055a706445592ae4cb28434596f9a3c8700fa900006b2bb0b06772f6170c732f0a03e6697900dc900003432cd8e53a9c87681511de1a5e190c8c28e900003d99986ae4a9c97e2f1d8e9985236419c46c9000058b7e58801da4caea24d41d0276479208e50900000000c07b5b216a626bbe666e841c2e66709e8000000008277fcad938e9579e8696cbb7fa433f480000a496d8c7f63cb0fa53403b466ae421309ab09000000005d838268604754994f502b34704a7af180000291fcfe411924cec76831510627389b4802b9000034928c4cb4edd67e6657bdda11a0f13ce856900005816c5861379d90ebb118d4ba6b54a6e0c7290000761a0884012108e1191f890c86f0f0b10c4490000149a87c755b8d894974a978ecc3513aad759958d689514d278314e135394650ccea169073c4f8a0000249994a8d150ccfaef5738b24ed681a8b6c2900003a2cb871df3114849c2eaad78b77aa5a1aaf9000069344acc73aba97ab0b56e938fa523ecfc4290000341dcd6753f2e562782f2dda0312bcdc962d9000000006e7c457d715395ab9af9998646d8434a80000000067cf71745da19da258705b71859e88e685bd565a525ba99719d8951c8823033454e329cf9a000051d8a50785b2ec9e716293d18c128a1db6509198bb268f74313a7d5bb2b9a12a0d37d272ac897a00002737d35277135713a14b449a95d44ab9d454900001e0fcf64c572ba6cc880371d4be5c369c2c6900005ba4a9b0daa6094e3d3927962e8229f2047e90000261654c798c930985028a9270c951aa49ac0900000000ebae4a35acfd7ccb8c27255cc9837b7680000000044324e3a68fa8951a28f423741506e2480000229cdd85027a089a776d89ca63134a69a30890000989c14e42412e03e5d110a07e3c1f2356245900001c1b0c82e2e1f1d46a6b1845a4844c84508a90000a327c46352d9a47c221292ca0b67626844219000000005b50827ec07b50b290f8265c37527b4680000161bd248f6e0a46e2e2607074a0504b4ce28900000000b75ecd5b707090718fb44c596b3d9d4c800000000956e688b6553be753c7eb35c3b3951648000000005d7563b7bc5e4e52263c943928395c428000000003e6da44dac86643f203f1f2f3f633f9b80000260b4c66a3e312602b1d1244023150c84a3790000101247c79372f47a7548261f4bd8a359468090000000053504137527a57aa7c5141357675b42980000000026343a4d255886622f535b4c6d67d7d9800003333d3b759e9995ef7684683c785029d364d900005816c5861379d90ebb118d4ba6b54a6e0c7b9000000006868443f24646f402442709f1e2c864480000149a87c755b8d894974a978ecc35131e428a9000000005eb7be31579643a22b337d85a86b579580000000046d8503f4b375c5a5c64bd363c424f308000022a1d214a83a85a45856a547c5544a7ca423900003d0e0f09c8b27a1483581495885279c956bb900000000af232339592c2225392ea64e8a22211f80000171c86a91371653ea69744aca4d321ac923f9000000006929343280a5284644486d4a2634323c80000288986e5b9630e2aa339c25044954128a05690000000060774b307a59458364db2438253087cc80000ad8c4fc6c4fa2c5c1d110bcdcfe6abf51a62900000000d39cf936448a74c9935c1f2c7642287d800005fce936232a2288c7b510704637298907c1c900001f1e0a6421015c98575db42904e2506c442f900003209c4c482f998f27d77a5e173584d7e15c5900000000c8cf98f12a7a7aba808a2bcaa68c2869800003ea30a0a978ac10cad37a3599196826d4066900000000988bc4614c894e804859244b4995e67480000121f55a815fa24b63b281d1429432ac9f927900000000a49847236ea49fba516f6d549080d35180000232684c5a48cae0b2263a35745d761696e60900000000b94d7a973b4e3543949d752197607aaa8000087a8936652fb78462921220b42521199848b900000000a6445d6e8b456046783a2a2d4c633d9280000189c958f574c645c3f2c0b4825556a688e979000000007f65428c3f7e75a2a32e61734f3a40bb80000b40c870331897168aa198845c5e66af58e7a900000000eab19495b87d841e408b48aea1c47ed18000000003585f2bee28c31deb9dd4b74206a8ac3800003418170dd13a08c61d141c8f898828e8784d9000000003d699b363b419f49425a6f83b742528680000000000003ebede0b15b6783b7534cf8ddbbd7000000000000af29bdb3a863b1469654154eabe57000000004e9a803b273c70a389491c2f644c37758000072ce0583211094b84e460fca10359e05df4590000db71a1928afce8e68938aa514dc3bbc5d693900003cdc961dc8a1f9ec7c933bd107b20290d323900007b7647a603a09d546a55190c03f2190530a09140ae0481f098310f45d1f49b238402b8a9412b8a00002811cf29c40a986c3e3094102333f1ca00cf93c9b88bd2e1e88c364741e0322b48745d390a07fa00004ba8aa0d34e0e08ba07ee8c78364d198f23b90000000049287aae75a39ed86a643f626e3b4a528000076934babe23a28f429398d12c6058befc2c99a05293014d470b21f8ee29834288324211d4888da1cc343e87d3d4fd81d74724241a8681c8240b453a00005f15c5e782e2991d288389c8022210d110469000000004d51964349253a776cf4db6c354a7b6b800000e0bcb449431a0faed7a5a8e67239158b86d9000000009b9e2329712422254f8d243e786c2134800001a8ed06624dbcc36201b964da9a6ea0d45019000062225dc94ae498c69c6a2f9cb080f1fca669900000000b17e32657e86895423356da28a277c5e800003da52166b3b9cd637a1f890dc940f888964190000000087a8548851366563a4d4898f3668e46080000672b09665412b9b62f3f19e1ade8012d7f0390000b5a152aac51a5dda404a8a0fa92120886495900002d990e48749b24a86248250f8555031e6e99900000000989047234dc384d831856a548676cb518000000005daf2c477e70d2f7399275245975747f8000040112432f95234c6354f9c9505a57a6dbeb39000000008b282b26413c21353da97d734868a4ef800000d08cd64e150b4a86b1aa2852724ac25e32b9000000003e4f22444a645f76fd73b62a3753232d8128390a83f25489234e6281ae804882a44329476a00000000bb30494585567040262550543f5b3b4a80000128e4d03f3badec92997af144f22fb70b8bd9000000008ab4493f33b3fc252d4a48843e1c2c728000000007dce93b3a95b55294a9482e678464f68800000000413a29274ad2c14a1c24685b1c22822b800001b968985c47974ccb36f4a47a551d9b07c529000022148ee7c1d20516e164bdd406e63db1fca59000024442d1463fa2178f04ab75bfa61d9218ea590000a1c092aed37a451cbf311acec3c249713307900000000272a2f8c1e301f561f564260665755518000026288eabf46c7dfc71442253267239148656900004d2595f1c232d862542d26038292e12cb2e790000774309a341d974542432af556e3a20fcbc749000000002b305c5e57708ba2e2cd90a3e3725661800002989c542524981285f3a15c627c30a460626900000000323d84461c313e597d21365258a4a3ce80000279690e8e20a0cc49b3eadd06321d905037190000cf0884a251a1049e8d32b00fa5a301e9dee2900009d275f9c8e8c5a535f9a99504684f245e0769000079a84baad3214c6e4b29ac960465b074ef54900003bd996dd888201d47a883390a92188e04e7990000242b8e32b777645a5817164cc834c1f97c86900005427c5e61180d064b787a90441d120f4ac50900000000bd1e211c3d616e6138735088cc7b91ec81d10234d0064e524c8db23090344742644c32cc4a0000b93d57c5a4471681c8452884e403c1d5cefc9000000005d72b582411e648e538174ac4842254080000000058212830a323338c2d70602c829bcad080000591c8643b20a2707b80f0884a2a188fcf64b900005010ca66235a3106c0512d64f36da2b558ce900000000c02b2d4c80722329672421254585243e800003c19042342292ceaa54dca0362018924be759

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (164*i)) &&& 23384026197294446691258957323460528314494920687615

private def blockStartData : ℕ := 0x9c01b37a2a68cb4c8289756d2b912532349dac9294723786422747a9e8e8451b64e319ac5b9a8ab1312fe61e504329084b7f0647e0872408d7800b4fb9c1f21b3d015783f0eda7dd52c3a14473196e4b11c56cb84136f952dd825b766b68096c0e4d667da9e5b4e31691a4cffa59cfb3340365188c84818e06b13b961908c1bbd7f02af4a45e0c6b9ea171892da835a8a6b2fa962552be6b5705eab1f951e2299af524f8a267140eb277cb4e1a29a56531d425bb54aa0c935ad222da3b48468988b84914b22258843fec8581103ac9fa563e3a47a2e4f0a71d41f39288709a4dc569aa3b33db665e4cc878988d7307fe5f11cb88f96a862c57456bb8a8569483e27e904def8983192611240504642089b41090d207f63e5a079b00eb921cd6437e906aa80c8b117db22ea40590e8aa831443a268984a1708e7e10d501fa9837c1867130b76c1483825f88453906e520a7c811dc01d8202c4e02b18031380000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (19*i)) &&& 524287

private def blockData : ℕ := 0x1a87c85f1718000d43f2f8f8c000d44e89c85e298003517a27c5f89cb7000dc5f89e3c801785e3001a42f44e89e85ef003485f8bd17fda00ac2f5803485f8bd17b0bd601a6b805b180536e00a8980d0000e6a8010001d6100242c9007584008000e6d400530352d220087980285848040d20040007366003e6029a402860d2e0573d8001182018205ee050000e688013d80a94c34000112a0173d800117e01000045f80400011ea010000e678014b444011ea01000022f200a63751144b411004f60645745800117a01d858c000224c0288aa53400004d18cb00004f851925b88802790319600009b82e9300022ec0319600009e40c6485e09009b8328000448805d37b79544800004e400004e844b411004ee0400004d41745800117201000013b8142c04804d418c000223c0338bdaadd6512d044013a8131550a858090099831800046633632c00013212324b711004e60632c0001310519600009cc0c6485e09009883280004662f6f3473c1800159d68acc80004e5117b79a2748cbc0001592748c90bf0480566748cbc0001593a6f6f2e4973c1800159d21600900ac9b320001397bdbcaf2748c92dc440135818cb00004c85d2600046632c000135818c90bc120132194000220c0319aa98d35500000278ba2c0008c90b012013c6300008cc554c68000029246496e220099c0c658000268ba4c0008cc65800026703192178240268ca0001198d0cfaa9867469ba889856d2e8a46496e220098c0a32c00013181226aa4f4d00001361000013b048c92dc44013081465800026103aa6aa4f400002643a25a088027e0ba2c0008c800009f83180004662aa4f674c000056744b404401596ee9eaa624c9d00001398c90bc12013912d044013b0400002760a2aa864c90d9c90bc120139d25a02200acea6400027348d0cfaaa193a7446496e22009b828cb00004dc165449a9a73c3000293a152224d473c300029200001491a0000149468e84993ae78600052741ebe4f5ad1d40c000a49aefa3a15f26ce9cf1800139d01a193d351939e85ec9009cc6485e09009c815ed9d0c9b2d6b9e0c000ac9d3180013914da19379675543272263a12d044013c5d1600046758c000233153272249a06a2a64e44968dd6d7a85a99391276614216024026280ba2c000883008a0b18000459018cd00001388154915215d26000440806500008ae0288c000026f0200001490000028e08000050e05d2600047f0142c0240287032800045501a4682e800009c828574980011942c024028503280004662a54d42c02402920000272ab9e0c000ae3a9290b2401d170034a22800040420056352a00000a4a1602402726c0001d285802402ac242c24021283b3a9d0000029285809009c885802402a88000748858480425075301a6000014942c04804e5a1600900ac800074a1600900ae3a42c240212f3a963d0000029285809009ceb9e0c000ac800074a1600900aa2c4a964194476a0dffe3a48584804260752ada000005250b012013960001d285802402b2c4a964194476a0dffe3a4858480424ea5d1589000005250b01201396b9e0c000acb1aa5906511d2837ff8e3f8010000e96354b20ca23a506fff1d242c24021332a92cd216012014900001396d8d52c83288e941bffc74a164803a40001091a9742c269285809009c8000074a963120c6a63a50b090084a4aa4837400004e408ae93000232858048050419400023314ca9d2324b7c440159d42c024029c348c9286af8ac029c2ab9e0c000ae3ace91925be2200a9090b2401d24b4a00010958d328000029348c92de2200a4a1600900acb60000e942c012015c485848042507674da2160120149a46494357c56014973c1800159d350b2401d20000848d3406b60000149a46496f1100524c0003a5e90b090084bce998f5a0000149a46496f1100525b000074b1aa5906511d2837ff8e921612010981531668000029348c92de2200a49b0000e96354b20ca23a506fff1d242c24021256d4c58480000149a46496f110052400007494b189063531d2858480426054c41ba0000272a919250d5e2b009d82e93000233280004662915a3775aa080005251348bac7adbba85a9a4d31800005259cf0c000a4b9e180014973c300029286d0cca9a467751950b01201310422a2a94d39e1800149d6932000139445ede551239e180014900000a48000029242c02402929900009cd2342f6f2a99d1cf1800139d00004674112a54d1cf18001390000139000046400004e442c04804e44bdb8a925a39e3000273a00004674aa3d329a39e30002720000272000046400004e485809009c800009cbdeddd312d39e3000273a85809009cb434cf9a6c6496e22009cee800023203a50a9bb4a728b8aa90d3400004e400004e4000013a12522aa4353a600002b3a352d11004674a800020d6009554868000027273c1800159dd68eaa415c900000293bac6a964194474a0dffe3a40003a58d52c83288e941bffc748e35520584e800004e4db5bad7aaa49025a1a45554c8126e811554d2049ba352d11004675a155534812520000293a73c1800159d0b8d0c7aaa690a75cf6000456056140001c3b002242286d28a29d1600045204989184d1a00004984000024609d1600044e052d08802460a2964610934000094896811005250b00900a23aabdede52c8c252d94f0000293a00004a468212f6f29646120796ca78000149d1a0bdbca5918480e494d8000159d1a0001d3a000014924b430af6f296461200c74079891842468027a598918464d01af4b312308ca72a700002b329b00002b20000149085802402b2d0a59891846741d1600046512b230848d1a8000119e511485a595918464d000002689cf6000465cf180013973c60004e5cf42c64804e48d7b734b2b2309c8000009c80001190000139000013942c04804e535d0cdbda595918411d06ea1602402725a595918477a4d039e3000272e78c0009cb9e858c9009c96e655dd9d91ad73d0b192013942c04804e75a859200e9d000084a4736e655dd9e935a312a5906511da837ff8e92164803a58d52c83288e941bffc74e8000424736e655dd9cff9d1a73d80011973c60004e48695676624d1a690d2acec849ba2dc28000704400a5a22008dc09d815211437941148c0002360a62114680001290000097092d088025c28c0002320c4229a00001292a96811005084000119d49487bc84d00000488400001494b408802988000232000014440000298a160120144547bc84dd12d02200a4b750b00900a49af21a1096800004a5a9681100525a7bc848325a00001296800023285804805274f7909024b408c000234313109a34118000458625613468d0000233ba90f2b09a68000013900002320000272000027285809009c9eee561091a00004650b004805677433aee56119d34968880232cc52b090249a04511b0d000008f090b04804784d2f29a344b411004f16a5aaa8979464dd042c0240292d0b9aaa89794a42900001494b40440159d6a1600900aca71857355512f29ce82160240272d155512f28c949b1930000527412beaaa25e51939119180002b3a35a21e757d5544bca3208e833a2868025e51d091a12d04401396ad54ecbca3a526e8968110052752eeaa765e51d396e800001494b40440159348b9977553b2f28e823a73d80011a4069050000edb004140a986ac2990a382ba2c0008ce02b829118d000024902000012b81000024280ba2c0008ca0200004950142c090090a028cd0000255024a21601201418108a30a96910043a8053073c1800159da4000129d2b410000a6289cb50e7830002b3b48000252da0800052672f27473c1800159d42c01201596d0400029319785bb29e000052740000916023569050aa94f00002920000149000024480800000a2242c02402888000052542855d00002523485804805242a285d6ca78000149d00002521a28540d6873c3000298ea858048050844b4ac690a748cac2324aea073c1800159dd7503000288e9118eafa1cf0600056750b00480565d40c000a4ebe3e12b93a374d22322beb46ea1601201490000e96354b20ca23a506fff1c4e80090b090084b92b966a92000014973c300029285804805240003a58d52c83288e941bffc713600242c24021342572cdd0e7860005274d55115ca341cf0c000a48000052400000a4a16012014900000a4d22b946e873c3000293a858048052763e2b9412d0e7860005274c4a964194476a0dffe389300168000424559529b00002b3a00004a7740003a58952c83288ed41bffc74b12a5906511da837ff8e91c58cadba34574580011e8121604804b4144c28d085809009b0b56524c29ba39e1800149d0000139d082bcb8982400001491cf0c000a48000052400004e4000029242c024029250af2e2609dddd03bcc2be9a00002720000272e78c0009c800009c81ef6f2615d968deb12a5906511da837ff8e912530ada68e521604804b85e55469cf1800139dd04795534e78c0009c800009c800009c885809009c8f7b792a4b9e0c000aceee9520af657439e0c000acee90b00480567457b2aae4873c1800159dd42c012015968deca94120e7830002b3a6ea25ecaab9433b4a72ba2c000884088a89351a00004a7504ba493534375a9200012943dc49e800000292000014900000527524000252f7127ba00004a5b69a929385d346e892000129479357d343752624f46b7469ca564f46842c0900970ba2c0008cf2a24546ea2160240272d248a9a39e1800149ddd26400027288b891d0e7860005240000292000014900000a490b00900a4a6400027348d0b891275510b012013968a46174d9c00009c9cf0c000a4ee847b4918525a39e3000273a42c04804e5a28a46149341a000084a9190d1a394e2a333a86800004684858240234200008a82d2f28ce48dd442c04804c874956aaa25e519e9374000004e775a415cd5544bca33f200000a48000009c80000524000029242c0240292000014950b42e6aaa25e519c4741ba10aaaa25e52199f937400008c80003a5a45d5544bca33b1f2686e7467d0d000011900004675509794746764682480008ce91eaa765e51d19f934364bca3a33945234151b6b3e8680000467420cc4ab6b3ad2372374d115b59d695d1a90d73d80011f07c54429f0547c35cf6000474100004741000022f0242c12011781000045d017c6eae78c0009b0b28c5515d1600046c148a87aa53400004d18c9cfd80013218cb00004c851960000988319600009982e930002320c6485e0900998319600009ca62a940000272e78c0009e20000278800004f8400004c417458001170485809009882000027337d0bcaa275cf18001345569d160004647cd8c9cfd8001398cb00004e519600009c9d260004647dbaa32c0001398cb00004e5d26000444146485e09009cc658000272f8aa96d3400004e4000013974580011921602402720000272f7b79552cc800004e7519600009cc658000272e930002328c90bc1201398cb00004e5f3ef6f2aa5a9dd079653741d160004484d5529a69cf1800139d1d16000465af5527a68dd3a63000272262aa4f5b173f8001198c0002328c0002328a1709008cbd545e9a3148582402260820be19436941aff0ca374000093080000094bd4c369a00004a74aa1601201496ad4c368a4000129d2810001496a6332a618942c01201590858240233ad6848a986672410b0480464000014900000524968110052478c9a986676741a5a1b46b413aa65a18935cf600044e04e14785f06a1a045b15d1600044a0430a8f06a34000012e100002520ba2c0008ca94000094bd4c1e9a000009c8ab542c900756803a0001094854c1e800001390000029200000a22859200eab0052d02200a48000052400021340a983dd000004e46a164803a7415306ac4b418952c83288ed41bffc7490b2401d2c6a964194474a0dffe3a745e1fea5360000567468d4fd0c6bc3f675cf1800139d02905341d16000464d28a3740669453400004e468d7b29a0e7830002b3a350b090084abd94d9d30000159d0c4a964194476a0dffe3a4859200e96354b20ca23a506fff1d217b287e4e83a2c0008cb49a8d3413a4d4d000004e44b411004e4d7b27a9d30000159d1a34000212917b27ba1be2d469a8d2443286800008c84b44401190000464262421891bba03554331210d49a0d08656d0d12d110044840003a494e0df3434d09f312906f8c8d000009489684401293cc4a41be326896844012939e1800149dd00004675a40de4c4a41be52d0941837c4b24346e88d312306f89748d000004a400009490b0240252d312306f89749a1cf0c000a4ee8000119d215e4c48c1be25f2d0858240232d2837c574b6434e79800129dd08b312b06f8ae97c8d39e60004a4000094800012921604804a4b312b06f8ae97c9a1cf0c000a4e90b00900a4ecbc9895837c574b116b9f8001098198510b2401cda00b1a429d2656106c05b05dc1565189f41ae7a179201088142c240211020000e6b0058d411653a4eec20c80a161201064050b090086a028383807b4627a435cfc00083c0800041e04b150b2401cd200b1a429d2656105c0400020b808000433011989383807b4627111ae7a179201068142c24020d020000e670058d411653a4eec20a808000129050b090082a02858480431012a15365184d0bf0900a23092800051194e1142fc240288aba92a1612010581634853a40cac2820800041604456250aa5184dcf42ff2402930939eb80014994e1173d0bfc900a4b9e180014900000a4b9e180014973d8d214e90f2b0a4b9e85e48041205cf634853a43cac292e7e00041205cf0c000a48d732877439e180014973d8d214e90f2b0a4b9e85e480425cf634853a43cac292e7e000425cf0c000a4c96861b5a0216120109634853a40cac292000109d4a177d68055a9d0b46919a80002b309ca285bc2402b3a39e85e48040205cf634853a43cac292e7e0004020504cba16827633a0000a4c2728a17e120149d1cf42f24021e0b9ec690a7487958525cfc000878283a1685725b19d0000526139450bf0900a4e8e7a1792010939f80010941d0b42912d0dd42c2402120001093a15fd680d150b42f92466a0000acc2728a16f0900ace8e7a1792010939f80010982cba1685f6742574300020a0822b31fa8d21142f090096308b1a822ca74e77612c5d142f24021242285e12012e193d49fe93a600002b3a000012458d214e90cac248ba18001090000094b5e5b549fb206b1a429d2032b0aca16120109634853a40656159000084ebd33eeedaa4fe9d0e86000425ba14ff46e9ae8a179201090cd530a7e49a0000272000009ceba285e48042435e5b54c29fd20690b090084e80004275899f796d530a7fce801f7b3fd1a035ea9ecfc9340001c7600bc5216120101405ed8d41a0000434142c90074b1a429d265610381000081c080004030118380632434c5000071b8020000858242c240212527210700c748d84a80004e774959400009082c690a74832b09ceb16924e420e018f93612a0001390000139000013900001390000139634853a419584e4000094b1a429d20cac2720000272b756d4927210700c66204274000273ac690a7480cac2b334000139dda466dd5b5249c841c031a8e84274000273310001399a00009cebe6dd5b57d249c841c031b8e8000012925249c841c03bb1889a02ad3a49390838076631135092800052774000025200002729716d4927210700ecc6a2d84a80004e7746ba5a493907657e4d845cf42fc90094ec22e7a17e4804a74d6b549c83a123508b9ec6a08b29d3fdd84a58d214e90cac25308b9ec6a08b29d3fdd84a58d214e90cac25231a429d219584a4c690a74865612961c9c83a126a1173d0bf24025200004a61173d0bf24025200004a74000025200002525716f2720e948845cf63504594e9feec252c690a748656129845cf63504594e9feec252c690a74865612900000a48c690a74865612931a429d219584a4ae2de4e41d29dd410b090084a3f506b610001090cc7ea1a00004658d214e9195846610001091a624cfc91ac690a7499584274ae87fa0d73d8d411653a7eec212e7a17920109243c1ba1fb21a0000384c0152c62418d4c759c00a1612010d05298c8341a00003844012963120c6a63aca0050b0900858298c83435cf300025434a52c62418d4c758c00c6035a848366a6424100008486320d1bb08b00009ceb9e3000273a6eb4d2d0b190326800009cc22c0002720000272e78c0009c800009ce80000272000027234b42c640cb4109b00009cba63000272ace00004e768f4b42c640cc28c000272ea0c0009ca900002733a600002b338bda5a16320a4085180004e5d41800139a400009cce980000accfda52d0b19053b08e000129ddd375a48146c2380004a400009480001290000253a000012900002524814d6c42580004a6440004a55dd9e20536213c0002533200025329e000052653c0000a4ca7800014993e8651013ad884f000094cc800094ca7800014994f00002932d4441ad084b000094c88000948000052400002937472a88819d58562468228a23b566fff1ddc020001ddc02c68d04514474acdffe3bb80721468509663531ddc02e6c64e3e483400020902e7e00041205891a08a288ed59bffc77500800077500b1a34114511d2b37ff8eea01000085c08d0a12cc6a63ba804d8c9c7c90d1cf3000242088a62800074e02b1526c64e3e48d1cf300025200004a4000090820001d280a5a11004841000012904d8c9c7c934150000252e7e0004252d02200a23a9e8c64e3e481cf0c000a4b9e60004a4000212e7a5a1c4014973c30002889cb9994c64e3f4e868000212e786000524956863271f65a1a00002523271fd6825a044014934ede964ddd8e94a6c0000ace9a693f36de964ddd8f9d340003a52d08802526539367d1a39e60004a7400039501129c9ad68d1a0000252e7e00040c1d252964d68934000009c9cf300025200010973c60004e495b9a5935a64000004e400004a5cfc00084e800009c9336e6964d6a9d73cc000910928000216099449a368d34748c00094b5de864d18934000013973c60004e4748c00094800004e5ef6864d1990e78c0009c9bae7e0004252d011005640000949e7a17b43268d4e9a1c9b1a3123412d088025269934620246b1234114511dab37ff8e9a010000e9a0163468228a23a566fff1d3403ca34284b31a98e96e8a0d12d110044844ace8a1ba027cbba68d000025212d08802521eaa5dd09346a5a044014900004274379552ee8cb40000749ad6e8e5a1a000008c8d0a12cc6a63a4128e8e448d73f00021e0f8a0000e7e0123f5068a29d0c00086824e3f50d000011304e8600042c14b444011305a60ff46812d044013e165e552c62418d4c7434008a9983f24d0e786000527740003a40000272935f53307ec839e180014900000a480000524000392052d02200a4800004f1a0d7d4cc1fb3a1cf0c000a4e800074800004e4d7d4cc2d1fd268d00000524000213a4acaafa9985a3fe774d684da998463f64d0000139232c00013946580002728c92dc4401390f5e54cc231fd2dd1a0db53307e50c9a1d0c000810b429fe8681504c49c2c1b2af261f8fa88d1cf1800139d0000748000094a4d0cecc49c2c1b2af261f8fc89ba0d14c49c2c1b2af26231f8fb88d25a44010e172a3332af261f8ff20d25026c33332af261f8f8886800023884b444011c4b31270ccccabc987e3ea234096822009cee854d0cc49c33332af261f8fc89a04b411004e4d3534331270ccccabc988c7e3f62682c342b332af261f8f988683742624e1a1599957930fc7dc4681ad4cccac8bc987e3e220d00001090423332b22f261f8f98869a00001093271908cccac8bc987e3ee23441b14a0c386805c2014440d6c53a30e1a01180d0000e1601216480385804000737c00bc0d73c8362b50621a0e8a382af0542c900709008881ad8a7461c240293835cf2206b62b7462160a1612010b050b090080a020001c1c029435656010140400021680906c52830e0e0121c0286b9e41b15a83109040002120800040301000042b0142c90070500a5a440100c04440d6c53a30e0a0118051ae791035b15ba3107050b09008382858480401010000e06014a1ab2b008020200010a40441b14a0c381804a014d9461342fc240288c24a0001446538450bf0900a22aeeb4a858480414100008283ca948054a309b9e440d6c57ee8c5261273c83629750629329c22e791035b15fba314973c836283506292000014973c836283506288b9e41b141a8314a173c881ad8add188182e7a4836b141ec31445cf20d8ad4188182e7906c506a0c51868b00bba1cf20d8a0d418a4b9e41b141a8314973c881ad8add1884b9e920dac507b0c525cf20d8ad41884b9e41b141a831498ac3406b40aa16120109000021238068d23350000566139450b78480567473c836283506292e791035b15ba310a139e41b15a8310a173c83628350629304cb806827633a0000a4c2728a17e120149d39e41b141a8314973c881ad8add18849cf20d8ad41884a0e01a16896825a044014942c240213a00010938067d686a5a044014942c240213a0001093805fd681a040322f92d8ce800029309ca285f8480527439e440d6c56e8c425cf20d8ad41884a0601917d2d9690b090082c0800075a0294356560105814c148362941875a0246c6a0d00001044050b2401d5808881ad8a7461d2306c7a1a42c240207020001d29435656010381000084883629418752025272106c6c8d84a80004d849596974c54a1ab2b0081409e29a39b0925b488027296822009ca5a088027296822009b0a5a088027296822009882858480406044b411004f4124f425400027200002720000272000026420000273a000027c29435656010081000004ec10e5aee9b09d00009ca68000273a83e5abee896822009ca5a088027296822009ca16120109049c8a9ad2d044013925a0880272858480425a4b411004e52381534094356560109342e4a6ee92d044013942c24021208139280000292000014984940002924b411004e50b0900848284e4ba1aa50d5958042414b5361250000a4ee90b090084800004e43ca5aa1250000a4800005240000293a42c2402120000139039697bb09500009cee8055d2f4ddd213a0001394d00004e486b8b4574b64000014900000a4c24a000149213a0001394d00004e4a6b8b4574b6746ea50d595804240285374d216120109000009c90250a00000a4a1250000a48000029242c240212000013928250ba12150b2401c1808881ad8a7461c18096356d06b9e41b14d4188c832280007020200010381106c52830e04052a0e018d5990d73c83629a8311704000117040003a7940002050220d8a5061d2527210700c6adc8dd495cf20d8a1a83139d6573c836286a0c4e5d120d8a6a0c4541d8900022a0a5e4e420e018d5b93400004e632c0001398c9cf20d8ada831398cb00004e632c0001398c9cf20d8ada8313974883629a831130632c000139910002260a62f2d24e420e018d58c400002720000272e7906c50d4189c800009c800009cb9e41b143506272e8906c535062220e800009cc480011105f42f2d24e420e018d594774d3a241b14d4188c912000465eaa4e420e018d5844d8c9cf20d8ada831398cb00004e632c0001398c9cf20d8ada8313974883629a83119465800027322000466313127210700c6ac226e874483629a8311944800119d2b27210700c6ac226c229435795804a76114a1abcac0253ad6be49c841c031ab20088d422e7a4881b56c57fe312973c83628d41894c22e7a4881b56c57fe312973c83628d418949cf20d8a350625273c83628d41894b969e924e420e018d590144d1cf20d8a350625200004a5ee8c08952d83288ed41bfffc94bdd18112a5b06511da837fff9293dd18112a5b06511da837fff92973e306246b228a23b506ffff2528b5d5a53d249c841c031ab20488422e7a4881b56c57fe3129845286af2b0094bdd0891aa4306511d2b37fff9297ba112354860ca23a566ffff2527ba112354860ca23a566ffff252e7c22c68d04514474acdfffe4a507cebab4a7a493908380635640b1d000074800021241b14a0c3a541c03331ab521bbbbbad4f938066566468000129000025200004a40000948000129680001297aa93806656a4dd2ad9100012949000094b60f79552700ccadc8000029294f000029294f0000293320002529a0001294a78000149846864de5549c0332b18eb253c0000a4cc800094a680004a529e00005265ef2aa9a4e01995845a00000526440004a6480004a400001496d1c9bcaaa69380665651d73c8362b506202088ac4a964194476a0dffe38de004859200eb058d52c83288e941bffc71bc008881ad8a7461d6093f506b9e440d6c56e8c43850b0900870b12a4106511dab37ff8e368010000e9058d52083288e959bffc71b4008836294187482a00ff434253a041b15a8310a14100021429d27007e48d21142f0900949d12206b62b74620c308a50d5e560129450b4900830c9ea64e00fd937400002527408362b50621296844012941000212d795327007f4a90000149953000029242285e1201293a2440d6c56e8c426114a1abcac02528a169201099b6764d4c9c01ff3a1d020d8ad41884a0800109d270b007ec8d34e891035b15ba31092285a4804265aa64e1600fe934c4a904194476acdffe38be0046354820ca23a566fff1c5f0024c67fa0d25a22008cb520d8cfc90d003d2d06c67ec8d00d552d06c67f49b29e00005274d1a9b79552d06c67fcb40700a2a80589883a0352d4400f1f004000714c008f80ae6028655e4c41640da4141814e8140003806005740a98e6d8cabc9883c834000213808000400804000206c020001c0100296910040d80400010b601484736c655e4c41110d096844012040400021f80cc2820a42ca4239b632af2620988d096844012f81000087a0200004a204000097c0a42969e5211cdb19579310544d294000093c0a5a044014504a2c8a30a7734f2908e6d8cabc9882e22111800056755d5410002524b408000a30a66e69e5211cdb195793105c4dd12d011005676810001499ceb9a79484736c655e4c41912111800056742810001499cdb9a79484736c655e4c4191211180005674a0800129da0400052672ee69e5211cdb195793106448446000159d4b404401596d02000293185734f2908e6d8cabc988323a4226000149d4b40880292dd4b9a7948474736c655e4c41914a6c0000ace8000052496808802b2000109d54336e5d091088c0002b3a00004a7400007c9cdb974286445ea58c48366a64260f52c6241b3532127a54b68c4836f4c7c80000525ea58c4834d4c7c866dcba1033b29e000052761130000a4e800009982c4a964194476a0dffe3a4a80003e5e37281a94f00002920000149844c0002920000149d00001396254b20ca23b506fff1d200000a480003e471ae5009d21130000a4eeac4a964194476a0dffe3862004c6a964194474a0dffe38620054b189063531c310020001ea2008dc9fe88446000159d361430000a4a810001445318d727e4e9bad09b73007e4b412d02200a48000427745cb89f9221118000567496808802b2000109d2c2b9713f67653c0000a4ec226000149d0a40c4b31a98e91e2e4ef529e0000524000029308980005240000293a148189663531d20635c9d93a12d044013968d8d4d4226000149ddd4c400094e9316cc7a422600014900000a4800005240000292988001294b408802920000149522d98f74db52d220084800009c9a795c5b3192d096844012e172a3328d84580004c8494ca09ecca6c22c0002720000272000013925a08802721ef59b4211180005675ad00007ca4742f5989211180005674c4a964194476a0dffe3a4c6a964194474a0dffe3a40001f23a17acc7eceb496822009c8f52cda6c22c000273a0f4ccda68000087c0b8b2295914694a00004a44518a364537775000042400004e5a312429da65610981db32680000292000014900000a230898000511000041301000013900000531189214ed32b084d0ed99377761130000a480002120000273a312429da6561093b8b66425bba000084800009cb4624853b4cac21276d2ac84b761130000a4e8000212189214ed32b084ab6645725bba0000849a20dd1934d0000139000013984580004e4000109000004e41dc3a3212d422c000273a00004a5ac6a964194474a0dffe3a40001f2f34f28c8b2c9a84580004e7742963120c6a63a40003e4d3ca321fb26e80001090251999091a194728c8c648d6800021200004a5a312429da65610983a494646364d000009cc22c0002720000848000129000009c8c490a769958424e9251918d921118000567400002726854928c8c6cb6db340001392726354b20ca23a506fffc84ea969251918cb29d34c6a964194474a0dffe3a4328c8c6b2c8db1411d541a0a287550d25a572a080010927463ae8d00002588000129000012a14100021296844012a1354c63a926800012925a04401496eadddc54c63ad23544000253a35d19b9777715318ea23bad410002129684401296988c75246836b2254cc463ab26e816321dd491ba2080010968c85752468ddb53190aeac9a02963120c6a63b4c014ea41a1ad8a54b68c4836f4c7ca963120c6a63a62a58c4834d4c7c80007c893752024698b628000e810052d220085826c1633a83753290800080829ecea1a00008a200004484968880224284000425e619f46800008c92d0440139000084b486a9986724d042000213e1d9f435a04f988767246842000213e159f4340000212d234c42b3923400002120000253a6a898856764d00eacfa0d02a508f8eaceb54868d0000232244b49c23e3ab3ad088d18952c83288ed41bffc7498d52c83288e941bffc748211f1d59d68ff90d6c28000733802041660d000010c8148568522e1a000021702000089c0800022b0230a5c6b5000046411545d14f34ddd4c80011181d9880009a298b650000014900000a480000525320004420740000293310001398d1b6dd355363a29bad800009cb4d225d3a6b4d0d213b3a69a000009c86800009c95a3b3a12232300005674000009c8000052481c7b4767467632c000139d00001296254b20ca23b506fff1d2d00007cbca029b19600009c800009cb4000094b12a5906511da837ff8e9000009c80003e46cd035a6eac4a964194476a0dffe3a4c6a964194474a0dffe3a6c0152c62418d4c74d8020001f24fd4d34d9900009ca620002729f667fa000002920000052664000273a9880009cbe8d99f93a0000109dd0e27fa6c658000273ba148189663531d23c1da9b19600009c800009c800009ce852062598d4c7482ccef5a1a6c6a34f752200046749f4f48c649a0aa33286eb41399946800010965d56450d6800023269b228d34dd11a9e91909340000139000004e400004e746bca7a464640000052740001190000094ee80007cbc73ef29e91929d1a00007cc0b332686b41199d69189068000212692d4400f98ceb48c4869a230001095f9795675a46a46890ab8546c1a000040e05a2800042a0761a0000236092b28459140003c8805231a000023200004a4000091080000970a5a11004884000094800078f008668dd4840009229681100525b37c253c0000a4ca780001494c400094ca696e110052529e000052651e800008ce92d0880253a0c6a346b5e505651a3752100025227ab29a000004e400004e521000253a3ded9ab12d00001196254b20ca23b506fff1cc20098d52c83288e941bffc7308024a0001e04020fd46869a9c7ea68000009c92d0440139000009cebdb33f253a600002b3a96822009c8dd6354820ca23a566fff1d26354b20ca23a506fff1d3a0001f2d17b667e4ec2380004a740002120a58c4831a98e590051028d00cce2a1a6a0d312ee248d69a0000f915343312ee349ba1ba00001392654d0cc4bb8d2dd032cc4bc238b234e5ae8a0d1a0eba28680000464db312ee848d0d2ba48a9a1989774a4d00000139000009ca5a0880272000027215343312ee94b46254b20ca23b506fff1d26354b20ca23a506fff1d3a2a686625dd0ff935193000052744b4088029268d4d0cc4bba1ff2d35336a8340ecdaa1ba0d310f00e2dad88c4e6235a090e8e2dad88c4fc83400010912d22008481d1c5b5b1189f90d2e158d214e96560f14045055415c70356140000fa81634853a59583c3010000f0c040003d30138374634853a4656117040003e605c5586844800119253149e4d468448001190000258b1a429d219584b100002420bc9a9a3e03000149dd000046400010181312f24f43e0300014900000a4800005258d214e9032b0a4800023200008040a897927ba1ba4e474686e80002320000f912723a6806b757c9c89206800000a4ed1af9391659bac0001190000424f5a3715f27234ee800008c87c938bd1a194e5076a1af83000129d000008908c32277a35f0600025200004a5a00002321aaa6913b64d35f018000a4e800009c8d70b8aaa6913ba400000525f018000a480000527400004e400000524655c5553489df3a341573bd0dd01f2555cec91a0d309d946868d00001191953b2824682635068dd1341c031921a000011900004658d214e91958465a620e018d91a31a429d232b08c9bad0000f915553310700c7c9a000023231a429d20cac272c690a74832b09c98d214e96560f9000013915f5553310700c622d18d214e96560fe1e5f149fa81add190fd41a000084b1a429d2656109000084921a11d5c4fc9c7c44342a6b243423ab89f938f888d000004a58d214e90cac25200001299514f0d08eae27e4e3ea2683643423b3ab89f938f988dd1a0ea29e1a11d9d5c4fc9c7dc4d052c62418d4c77100a27201f240d252963120c6a63a40003e43aba13900fd20dd000010935c2403aba13900f8886800008cec100021232c2403aba13900f888d00001190000253b040008496a69e1201d5d09c807d44d00e3aba3193900ff20d0243c23aba3193900f98869a1cbcb43c23aba3193900fb88da85f851182a660680007cc080007f40896a2007f4080003e1019834b140003e2046144dc34000046410000f90000442052d11004641171a12d044013e10000f6c05caa2866e800008e8296811005112ba8b07c03000159dd50800119a4000052498c95d0f80c000527740000139140568f80c0005275a2a9c7ea1f018000a480000524000014912d02200a48000052698fd747c06000293a4b40880293bab8ff5a00002326e91429a3e03000149d4c80011969bedabca090f80c0005240000293a9900023200000a49f46dabca19d014b189063531d14024814d00003e494ad0a1a00003e4543428dd00001196e953ceb4126814b189063531cf4025a0834689688802342a5484665a24344b422009480007ec0b4211996891a7c0c0004f1d74136119968934f8180009c800009c800009c92d044013916f211996991f00c000567775f330001394b4044015914d9f7908ccb54eb496822009c8b2f08ccb4c9a00007c8108ccc8b4c86b292d4400f61233ad681a03675ad06e9509b06ceb4486800023200004649688802325979683675aa46e858376675a643745050b30340000f97144dc1a00007c80004141314b0ca1a00003e44bca21946e80002126e94329a3753400084ce00004e49f6d0da0000014900000a4a6800109d9c00009c9f46da189dd69f0001f221218a346800012984700009480000949f0001f22544ec314326ca78000149d0000424dd2baa89d8628a5a052c62418d4c70f0098620d1a00007c9a219934346a3328340000f96843336868059d40d02757167241a0d74837571676435a000008cc979683757167e46c8a285135691b40d0000f7040001e30296a2007b82577755a46641a12d11004784e570ca1a34274a4368d000004a44b4220094b4a4369a00003e52d02200a4b5529486d4a6c0000ace8d520003e749f93290c4e89684401297c06000293a96a2007c8000232375a25218fc9000004a5f04b4688029296811005240003e52d110046425a04401494b40880292938f290c7ece8541864bd0dd683ec8c32592340003e468c32ba5921ad2b4281a0d5b4283404d8468d0d06acc4234123405a12f41ad07c81684b2435a066503496a2007c9ab31fe81ad09dddd598fd906800021225a4401093877775663fa43425a11004a5a52f0eeeeacc7fc8dd12d22008480001290000f91bad1554f2f0eeeeacc7e6268f05026230f9203496a2007ec0b6148cabc988c3f481b22a5a440103810e141ddd5957931187c441acb4a6290400083829cf8eeeacabc988c3e621a00008c800022c2000088824b4440116141000213a61f1ddd5957931187d446800008cea5a0880273ba45aaa9987c7775655e4c461f9134000046400004e52d044013900001390000139d2de5d5554cc3e3bbab2af26230fe8800000149d6a5a02200ac8e0cdbcbaaaa9987c7775655e4c461ff1dd25a22008ca0800109d0ef8eeeacabc988c3ea21ba20800109d0af8eeeacabc988c3ea21a00004675a22cc42be123400008c82cc42be3bb23420800109b06f9a1a6826cc41be123752d2200850a948abea0d000084a5a4401090000427561d7f4340000465ab44897875f246800008c80000948000094a5a11004a41432f0ebec9a6a5a0440149680001291a197875f65a0000232012f0ebeacc8d680007c81725fd06e928652194283400021200010900001021d38528d0dd2100010936080010945958528246800012923000109211c0002531400084a354cac294326e80b414683404ae51a0d0112155ca090d06a4c42ab94323469ba8553310aae5149a4a012d40dd69f0001f8b6bab6a5920dd00008480002127c0007cd87756d4b64340000465a0972f0eeada9748d1a242fa5e81a00003e740eae2be96c837740001f2300eae2be974868055938075715f4be4680000119d2aa938075715f4b11372814d202a2c054d4c413024068000ec6010000e670052d8801d8c020001d1200d675e4c4130a40d4b488021e808000e870050b090082f00fa0abc0a19d793104c2906b9ec00088c08c2d429182a7e1ae7b00022102000088408000233024b444011981000023080be37573c60004d8594c574580011f0562b454bd529a0000268c64e7ec000990c658000264319600009882e9300023a0a32c00013906324b711004c418cb00004e51154a000013973c60004f1000013c400004f85d1600046c1000009b8296822009f0800004e66fa179544eb9e3000268aa74580011968f9b1939fb00027319600009c9d2600046519600009c8fb758cb00004e5d26000454146580002731925b88802728cb00004e5f1552da6800009c800009cba2c0008c896822009c800004e5ef6f2aa599000009cec658000272e930002328cb00004e6324b711004e519600009cbe7dede554b53ba0f2ca69cf1800139d232c000139131552ba69cf18001390000139232c000139d22f6f2aa5596a3273d2ddc401398c92dc44013903dede55514ad2074c60004e77485802402b2a3e7dede55514af3ba1d160004511aaa4b4d8b9fc0008cc60001198c0002328a5b22008c9eaa334d31496888022608105f0ca1b4a0d7f8651ba00004984000004a5ea61b4d0000253a9681100524ae96a61b452000094a81000149d351199530c4a5a02200ac84b4440119d6b420d4c33292096888023200000a48000029242c02402923ce5d4c332b3a0d2d0da34d08d532d0c49ae7b0002270270a3c2f8550d0457458001128148a1854f8551a000012e17458001190000127069400004a5ea6174d000004e4552d8801c94024a000084ea06a6174000009c800001494b62007230080000531216012014c40002120000149a0d4c2ee825b1003a7485804805274d4c2ab9294d8000159d0d691f431ef15d9d000004e4d4b6200749a37881ad73c60004e7412454d1d1600046469551a34234aa9a000004e442c04804e5af65753a600002b3a0d0000427506f657743a2c0008c8d24a3740569253400004e434d7b25a0e7830002b3a692d220084bbd92d9d30000159d096c400e942c012015968dec92b93a35e314686a6a0c32868000023242c1201190000232662461891bba07554531230d49a0698640d0d00003a50b048044844aa15ef434348f31250af6c8d0000025242c090094bcc4942bdb26885812012939e1800149dd68000232d485e4c4942bdd2d0250857b3524346b49d31210af66b48d000004a400004a52d0880252d31210af66b49a1cf0c000a4ee80001196a4de4c4842bd9af2d0968880232d1857b3f356434e79800129dd09b31270af67e6bc8d39e60004a4000094800012925a11004a4b31270af67e6bc9a1cf0c000a4ea5a04401496cbc9893857b3f35116b9f80010104450001d280a8a085225853b72b074a028850a0d73f00021c200010e10001d180800040c1000043c142c2402060912c29db9583a63e14686b9e600048849400021a08ca66255f0a191a6ba460004a46bbd14ac292680000272e78c0009cba460004a4000009cbded14ac2b21cf18001390000213ba00004a50b00480564f3bda29585674d0e56159091a021604804a74cac293923400074e84542c24021244b0a76e560e98d0a0dd0000870830ad1a1a044a90c194476acdffe3910142c240213ab59506806e8359d0d341a620d6491a08952183288ed59bffc748a0b275a0d044a90c194476acdffe3a74100b2744868e79800129d0001d2225853b72b074a9080593a646b9f80010e1e50001c28086aea0d1d0c0008509288b0aafa1a3a18001061000047121609008e2b310aae48dd35a116a662155d93400004e48cb00004e519600009ca3242f04804e43d7953310aaf4b47430002125858357243741a2988583576468216120109d2d0afa0d0d2241342b921ae7e0004185943148a08341a1d0c00081088d04504048687430002126e988228206468d00002126b954cc4114105268000013973c60004e40000848000027256d5331045041cb400d329410120d01aa0d94a08190d035c9c1b294105234d02753c9c1b2941072680904a0809068a284d755a41206434000044c112d110044c1598755a4120a46eae78c00099092b2b9426d4cc3aad2090726800009cc64e7ec0009cc6580002731960000990a32c00013a18c92dc440132107af2a661d5690480440000272e78c0009c800009c800009e2000013614b411004f1135a998755a4120e75cf1800139dd25a08802722d554cc3aad2090089bb19600009ca32c0001398c92dc4401390fd53312ceab482402268d8d153312aeab48240226a5a22008cb7a96c400e91a90a99895755a41201f31348c0002328a5b22008cad4cc49baad2090089a0b0aeab482414869ad426cc42baad2090723400002520000253a2d54c42baad2090089a00004a5cf0c000a4e9a15e554c42baad209018b46acc49c2baad2090088d09c0b701a0003928050b1200fb404505b4146069614c854e6d506800020902f1400010b81d0f06da486800008e824aca6280003fe06c5419787836d646800008c80001290000244200004841216048048410000fe8100002523452f0f06db49a3642000491d2160120149d4ded28a5e1e0db79094f00002933100025329e000052529a17812014994f0000292945a514bc3c1b6f3a0000233a42c090094b4cbc3c1b6b2523400004649485812012210000fa81114cbc3c1b6abd23435a46a29787836d57e4d0000013921602402720000272d7b452f0f06daae221088c0002b3addd21ded14bc3c1b6ab88e8dd42532f0f06da8148d1b21000253a11e8a5e1e0db503934000009cc8400094800009cb47bda29787836d40116818d52083288e959bffc74a162401f252f0f06daae81c8d847000094e800042431a429d39583828052625c9c91a0159c94343519c946b7400007c97253741ba000027244bcb47225ba0558272d1a72d76506b4095d943400008c86d7651a0ae9a82eca68000009c800009c90b0120139000009c9bcb47625a690b0120139d2ecafa6a3260000a4e8216012014969bcb4765765ad466c50681d9b1437419b1469a105d9b341a000042485848042430f02ecd8c86c8be28452850340003dc10000fd0442c4803f415776d28241a042c12011e1e550f0ceeda514868348d31250f0ceeda502234000004a4858120129d555331250f0ceeda50a2680000f942c0240292574eaaa6624a1e19ddb4a145a21604804a5f00c00056750b1200f900000a4800011900007ceac65d554cc4943c33bb69438e88581201297c06000293a8589007c800008c80003e7562aaa6624a1e19ddb55ca1c400001297c10b18900a4a1601201490000f910b04804648589007ca16012014941c6aaa998928786776d572891d02a10f0ceeda6a51c86e8d1f662421e19ddb4d4a0c4680007c9a28786776d3f3528110dd2162401f28d051a06e8223bb6b414320d00008488584804248eed05048686a6628d03408ae6cc5048341b5cd98a090d0000119d00007c80003e4b0e6cc5048d00001190000252d0000f900007c853d0b9b314526e94a440a068f8000f9115cc8341a3e0003e4dae641a1a00000f915727320d1a340000f90000094aa7a4732064d000011934399d10123409048340d0263a2090120d0d47441202435b6825ba20901235b0000129346e8824049a01693340683675f5a4c640d65e51454c75675f5a4ca41a0000810b9e41b15a8310a139e41b15a8310305cf4906d62bd8621428b0f0ceacebeb498221a00008480004184969100418400010990f0ceacebeb4982234000084b9e41b15a8310939e41b15a8310973d241b58af61884a43c33ab3afad26089a3610001096a5a04401496ca43c33ab3afad2608b74969100424cb1ddd59d7d69339069cf20d8ad418849cf20d8ad418810b9e920dac57b0c42521e19ddd59d7d6930c43473c8362b5062123abab433afad26720d688ead0cebeb499c8680001191cf20d8ad41884925e59d5a19d7d6930c46e8475675f5e5a4ce41a11ddd59d7d796930441a0123bbab3afaf2d260886812621e19d5957d793119446835a106a6621e19d5957d793119c4d21648039101220ab01a48504148b81a0000f3810000ff812162401ff0370680001f296888023c2e53c3412a30001f24e9451a000009628c0007ca5a11004b16aa94d3469a9681100525b09795528483e030001491f018000a4be0968d100524f80c000525eb9b795528ce81a56534683423554aca126865052d4346e88b2297a340000129000025242c090094ad548a5926ca78000149d42c09009488589007ce800074b7562f2aa452d94a685e04805250b00900a4800012900003e50b00900a490b2401d242c02402928580480525071af2aa452e9d1a6c1aba5e8687c300011211f0c000465f25d5d2c91ba000011900001197532eae96c9a00002721f0c0004647c3000119775532eae9748042c4803e740003a5bab19d75532eae97ce81b9aba5921a119d40d02233a834090f0cce486812b940007040b5225e1e199d91a085812012c4859200e94a1ab0ac0258800012a142c0900949150cbc3c333d2680000124400004a400074a5a1100491000012916d432f0f0ccfc810b024025242c90074a50d585601290000244242c090094cce350cbc3c333f3a042c90074e90b0240252952f0f0ccead48d0000012902925e1e199d5b9340859200e9d000025242c0900949bcb3a49787866765635635916825a11004a40003a75a25e1e199d958cfcd4c468250d585601292164803a50b024025242c0900949a19787866765633f355134566656335640d65026b332b19ab20d000081084b488020425878666656335e434680003a5a912f0f0ccccac66a22340000129000074a5a11004a400004a450cbc3c33332b19a989a025a0440149695e59d0cbc3c33332b19ab8b4000074830eccccac66b48349850c06e8a4852660680007d820000f3814b51003ec14c1a12d110046854a5868d693651468000025200002529684401295aa94d344b4220094be03000149d4b51003e550000464dd58aa94d000004a5f04b4688029296811005240003e52d1100464000014925a04401494b40880292b55529ba1f018000a4ea5a8801f200008ce9a15528ae4b46a025a86be0c0004a75a172452f46be0c0004a40000948000094e8955229649a00003a775a2ba5e869a0000e90000464000119126ae9648d8cb00004e75f03000139d000012902924d5d2d934468503435268506869321a11a090d0000046752621a11a191a01a12f41ad07f0d02d096c8688caa06e84c6665633f641a00010912d220084a43b332b19fd21a346a4cbc3b332b19ff2352d8801de0bc5380d31427c0d0000f10496a20078823c1a12d11004584ca30ca1af83000129d6b499290da35f0600025200004a400004a400004a52d08802529290da689684401297c06000293a96a2007c80002320003a4dd689486d000004a5f04b4688029296811005240003e52d11004652d8801d225a04401494b40880292938f290c4ebe180008ceb410c97a1ad80007c810cae964868da140d0d4b42834d693c234686800008c8000119d3988468246b40d097a0dd04c80a03740007485a199009034f8000f90adddd5a199029069f0001f2d1c3bbbab43320721a85c803346007460149f9a980d3200da10150a0152700a848e7e6a603548068001b3e008001a8300242d200d41801000364a0052baaa39f9a980d0880d198172814a602a133322baaa39f9a980d2881a00007b10080007e30090b1200fc6010000f510053bb9b3322baaa39f9a980d48835ae30004760761550542c1201102010000f4f004000d90205104eee6ccc8aeaa8e7e6a6035621af83000121811851615b13000466210008ca3c5c13bb9b3322baaa39f9a980d688d7c180009040800012081000009240b6260008ca16048049206210008cbc5c13bb9b3322baaa39f9a980d689a1f018000a22a9298aa29b0006c800023502838b82777366645755473f35301ad107c1ae1e000a4b5c0c0014900000a62d703000525ae06000a182d72160d2014305d0006cb5c60008ca932e2e09ddcd99915d551cfcd4c06bc742ad703000525ae06000a49ae42c1a402926b8c00119823b28000005240000292000014921601201496c001b200008c9e63b6e87c06000288aaa5216012014a16c001b2368507c1ae1e000a4b5c0c0014935c0c00146135c85834805185d0006c8f2da3742a06ecd1a4a6c0000acee8d000011942cc766827653c0000a4e86800008ca1433b3412d1a6b818002926b90b06900a4ba000d96b8c001197a2d2b43e03000149d546c001b200008c9aca83e018000ace800005274e80036483cb59dd00a8da167494d8000159d7c03000159d00001f20006c80002328598d0b24eca78000149dd00001f20006c80001197a68635925a12b6260008ca1604804886210008cf9751ba06c3cba9ba00002720000009cbdede4b929ce9a85802402b2d5d0bdbc97675f0600024c2ca36260008cc4200119f26a34375f26000252d4793534000004e400004e5f26000252d00001397bdbc9324000005246b80c00159dd42c4803e50b4803640019200008cb0342f6f24d900000292350b1200f942d200d9000648342f6f24d5a9d1ae1800253a2169006c800324c12f27a346b86000948000129d10b48036400192155432f26c9af860002320c8a0e8003659145435f0c00046400011952874001b325a2d4491a3e06000278ea00004984940003f10100036485554f2d16a349a3e06000272000027200004a400004e40003e4000d942c04804e45796f554f2d16a22206be380008cea1600900acca308004a525cabcb7aaa7968b5131d1a0001f20006ca1602402725554f2d16eaa3c9a3e06000273a00004a40003e45554f2d16a29bc9a095f1c00046446968b675164680000252f8e00023242c090094b4b33a8a2b26842c02402920001f20006ce94b33a8a2b2d94f0000293a00004a75a148189661a98f93ccb33a8a522d2d0f8e00023269693675145a46b43a000d98eea28a486be180008b0b2885824023a08001b3a2ac3550f8e00022423f4a28d0000252f830001290f8e0002389a514d0f860002322cc4a68d07c70001192d554cc4a326d2823aa8688c00022c232cbbae8d35180004484b2eeba68d35c0c0014455000046485a401b22c4bbae8216012014935c85834805250b00900a4a1609008c8000d91071a5dd49d1a42c1201190001b3a38cbbaab12d048775d0d0d70c00129d10b4803645898877524686b90b1a402528581201290000d9106aa86621dd6934d4290312cc3531f2858240232d294a1a0000228b5c60008a2148189661a98f942c12011932695a35f03000139d08589007da02155492694c9a0520625986a63e45992b435bd06d93664a246b600004a742c9b32512680001297c06000293ba0a4d9928968a40001297d06000293402000a4896cc93664a675f0c0004441114f150b480364001921147f436943e380008f0b5fa41147c91a00004a5f0600024c21f1c000468400004a748228f9268f80c0005275ae06000a4e80007b602000046411a1425986a63e58241147c90f80c0005240000292d7030005240000293a0001f2000045c11a1425986a63e432641147d9d1f018000a4e80003e41a1425986a63e455482c920f83000129d68000052400008ca0f26aa41659d0f8e00023269890d1aca11c5435ad70c00129d0000119304bb8e8d00001296b86000948000129d00001190a4977124d00001196b81800293a00004a463bcb6a49771a40000232d7030005240000293a00004a479d796d492ee3ce9ae300046741821dc7434d7180023200008ce80938771246be180008d0d280000f0c040fd434253e380008c8db267fa340000252d70c001293e380008c96aa4cfc934d6b81800292d4840009493b55267e4894f000029329b5d8c001494a780001494c40009492da155267ece87c70001192cb499f9234d0000d9d68743fd0d00001196b8c001190000d900004644a3a1f923409307f40d6b98002070270a0260fe83465516c536000d900008140a1c13da60fb21a00002242d718002260b5c60008c82d721669008c82e800365ae600080c0aa4ac13da60fd234000047100004441000045c121609008b82d8003640002010274f2b04f6983fc9a0000232d71800232d718002326b90b3480465d0006cb5cc001093bcb8a795827b4c1f3106b5c60008c800023285802402b2d2ccbcb8a795827b4c1f51d02290b048044416c001b2704f6d0983f48686b8c0011e135c859a4023c2e800364e5609eda1307f91ad2a1169e5609eda1307c44d464d7660009ca326bb30004e51935c85e69009c93d4f2b04f6d0983e22d685a79593827b684c1f313435c60008cb5c859a402326b9800212a704f6b4983f48681b0006ca96827b5a4c1fe4686b8c0011935c859a402326b9800212a9a6259693107934d40000425aca620921a0000233a74001b2439895594c41a46800008c80001296ba000d93a79895594c41e4d0d1b42ca620b21ad045989668594c41e4680c8a298824834d090cf6a298834868858120124556c001b2e625a19ed4531044468d00004650b01201396aa69896867b514c413134d000046429896867b56514c41311a1782ac0d6b980020b02b0bb0a0001f6808001b2c828c1a2c56c18002130100084a361a000011905b060008488b0100084ec6800004b8756552a169006c80032400020980b454a9a00001290000134400004e5ae0c00139000009ca169006c8003240002121796752486eb5c06000aca62000273308001396d1ef2cea49d0000094eb5c180027242d200d900064854b8e9a375308001396b7de59d4b8b2d1ad42d200d900064854b1e9a00001296b830004e7485a401b2a58c4830d4c7c8000407011527fa680334028d1a0d5501a6b4680002122aa0340d7018002b3ba00000a4a17200c915501ba360c0010980800426c1a868683b06a3400000949b6aa0f4d0d2a85a401b2000c9345541e800000292d703000524000014942d200d900064a831aaa0c9d1ae06000a4e8a58c4830d4c7c8aa833f2529b00002b3add0000d90000425a31af2aa0decff9da5074001b2c8a2a0d000084b50e8003664328e86800008ce8000d91ea625a194591a6800023200004a40006c8a96625a19469340000d914333a8921a210001091126252199d4691ba0000c9d587751d0680004246800192000109100eea24868e500036491541a03ec222e868d0ad088ba34000012969aaa111493653c0000a4ee816f2aa11159680b795553088b4800000292d7018002b3ad11342f2aaa611179d528344d45d06800020c2d73000418404026a2921b08e000129dd0d73000425b0006c9c2624201351691b08b5db0004a5ae1800252d70c00129000010974001b269a69890804d45e4d84700009480001290000253a1ae600084b6000d90b9a69890804d4511422d76c001296b8600094b5c30004a400002920000212e80036432ee69a6242013514c74031a6a2920d68204031a6a2b21a2950b4803640019207d41a0d7d801fd0dd000002336007f46800004a75a1b2a6007c93400002520000272d7060009c800004e44baa9801f64000009cb5c06000acee800021219b7553003f4eb50000d9d687e3fa0d0000425ae60008480006c8000424421f8f921a082000425b172f28eae6827e603e62340001b21d5cd9d04fcc07c441be28000d9342b5e0680007e82d760007e820003640001eb02f068a57c0007cb6170d0f8600022c308000f93e180008cbf637500000890be0003e400008cad4a9a00002721f0c00046610001f27c30001195baa9d00d760007ce90b00480565b0006ceb8f3b2eeaa59d34d45a987d34420003e4f86000232fae6a1aa8840007c9f0c000466cc4bb992340000948254cc4bb9b268072625e1dcd91a0d955312f0ee749b29e000052746b5d8001f3a6c001b3a857955312f0ee7ca536bb1800292d703000524000005240003e5ae06000a4b5c8583480525d0006cb5c0c0014953bcaa98978773e740006c8d9d40d03a000d98cea0d02a434233921a3490d08ce48d0d36000d9d43a886846764d000001392160240272d80036400004e5dc54434233d223230000567400004a442c012015969b8a8868467a740001b268aa06822a2a834161e111490d04ae536000d921c3c2229234000012c4d70c0012a135c858d2012a174001b2394d0f088ac9a00000922000024c242c0900930b6000d91dcd343c222d2000004a4d70c00122135c858d20122174001b299d343c222b3a1a42c090094b6000d9387846845646835c300049135c858d201245d0006c9d34bcac3c2bab9b432b22598589b08980005274d08b734d2f2b0f0aeae6d0cac89661a2d1a3a000d9224bcac3c2bab9b2b22ca598488d00000491074f2f2b0f0aeae6cac8b29661626800002526ba000d93b8a79795878575736564594b30d1683452f2b0f0aeae6d0cac8b2966162341a2a4979587857573686564594b30d134245500d31052b02a122a80d000075e0242c90075e0200039480522a81a6c2920a6c15111541a0000432040002038090b090080e0200010640622a868000105c054542c090092408000e460148508aa35cf180013c7500008540a160240262084500002460a9c45d3469d31800134664001096bbdbce22920000014973c300029274c60004e66400109000005268f6f388a4e8d1aa719d1493761130000a4e800009cb442b99c6745640000149844c00029200001490000139000005248580480525457338ce8acee8000084a1602402720003a5a42c0900949b99c746745a5ad216120109000013900000a4a164803a4000025301937338e8ce8bce873c60004e74859200e90003244e252292684a65a56a1634000025273cc00094b9e60004985cf42cc900930b9e60004a52e9d4d000009480000948000122121604804884000094abaa7d000004a4e7980012973cc00096273d0b3240258b9e60004a66b329f746e90b0240253a9dd46873cc000949cf42cc900949cd9d469a099946800004a5a73cc00094a153b369a0000129000009cb5cf3000252aea9d9894e980000aceee80000524d42c90074800004a60336ea9d999d1cf300024424aa50003240fa8d34748c000962d76aaa11f24d000004e5cf18001391d23000248800004e75ed5508fb22111800056775a0003b60400004a468509663531d2e1a17b55423f4e9a1318fe8d422c000273ad00000949e2aa9d8c7d93473cc00094e80003a40fc7f4681ad28346511569434000044848582402242b312ab448d042c04804e400074e8aaa998955aa4d0e7860005275b3200084ea3575554cc4aad720e786000524000029200000a4cc800212858048052400002934d5d5553312ab5ce80001d2106b5a1a6280003a416541a000008082e15ed6490d1ab446857b59246800002488000094e9a15ed649340000949cf0c000a4e9a85c803246f215ed65968164e15ed6591a01164e15ed659341a5bd93857b59a53a600002b3a39e0c000ace8d44d0bd93857b59e7442c24021434ad4541ae7b000233a128a8683a2c0008ce89656514491a0e8b00023200004a5b656514491cf060005646e8000119d10af25651459000000a4800011900000a490b00900a4a0b36f25651469d00003a420ab28e8340000e9686160d594590d73cc00094e800023204ac9c2c1ab28f2346c2ac068e1478544c0d000079409e280007b40cc1a00007ac0f28000ea8151461a4a0001e103a00002342b1a12100025324000f96bb668d48400094c90003e40000273b000001493e018000ace8000094e885e804cea375b3628001f3a894f4ace49a1a2122a8680000232d2968b45246800008cb5a85c80324d3d2cb45a2d2682a0006481f50d035d6422c7c91a0000f9343f1fd0d0450003e44e522cfc7d91a0000f90000e90565068357615ed5890d1a00002336622e15ed5a91a0d6940d0445a50680001d3a21e156890d0d387855a24684ad4540dd07451506e8000424243c2a8921a6852f170f0aa348d0235651d036c51e15a098680d1d0003a448ceca8260c81a3a00074b63bbb33b2a098720d000072824a3150d9d4340001c60800023890b04804710000465cab3e8d1f03000139d10b012013969a6956724d01a14d2ace6ac9a1ad9d67434374444ab3ac92374000009480001290286559d659375f018000a4e8000025285c803246ce86559d6696b600000a4b400004e493c9b3a1956759e7442c120119d6cea3a1a35a501bca23685ad0340003e848589007d09b42d683410b0480465a5a16b4341a4492685a2468000009490b02402532aa49a16993442c090094be03000149d42c4803e40000464000c9d58bcaa92685aa400001297c10b18900a4a1601201490000f910b048046485c803250b00900a4a0e35e5549342d73a6d0ccb4481a0d5a1996890680f45501a0da11740d08584804274bbbb3422b20d1a44868277766845e434000023242c1201199310d04eeecd08a2234460549680604806aa0adc14514b4030240698d1a08a288e959bffc72602020ac68d04514474acdffe3b50172634b4030640d2850001c8808000766020001ff0217773634b4030e41b0800080c0ba18001018131a34114511d2b37ff8e3c040000fe8163468228a23a566fff1d880986807773634b4030310d7c6800091824a629d0c0008040ba000749456c9286807773634b4030511af7461e0004a5d0500025200004b14200021e0c2000749d050002460b5a9e4a1a01ddcd8d2d00c1c4d21173d8d1a08a288e959bfffc922e828001290000252845cf63468228a23a566ffff2420800021a0bda34114511d2b37ff8e962d3c0687ba30f00025308b9ec68d04514474acdfffe4a5f1a00025283dd163468228a23a566ffff2528c0004262d1a08a288e959bffc74b1f369e009d25108b9ec68d04514474acdfffe4a400010905ed1a08a288e959bffc74b2c34068d000012920f7458d1a08a288e959bfffc94a30001098b468228a23a566fff1d2c7a886802494df1740005640000948d845cf63468228a23a566ffff252000084bda34114511d2b37ff8e95bcbba88680a5a000025241ee8b1a34114511d2b37fff92946000213168d04514474acdffe3a5af2eea21a01d7969a743000212e8001d2d92f0d0048dd2100010984000e93a0a0004a5ba01df46be340004a77508000848db00bda35f1a00025200004a4000094ea84000424b5300bc49af894000524000094e9d0003a4ea6017890d0000252000014900001097b468228a23a566fff1d2c7995300bccebe2a000272d74000e93a985805e64d3d000025200002720000212f68d04514474acdffe3a58eeee6a616017b9698d1a08a288e959bffc734080001f2c68d04514474acdffe38f012e2a0d7418d1a08a288e959afff91705c50b04e3a1ba00008c9d0003a54ad92f2504e2c8d3a0c68d04514474acd7ffc8c80001293a0c68d04514474accbffe4985068d04514474acdffe3a5969e5e4a09c693400004a400011954e8001d20000244294f2f2504e3487418d1a08a288e959afff919000025294dd063468228a23a566d7ffca4ba0c68d04514474accbffe4b141a34114511d2b37ff8e94cca797928271e74e831a34114511d2b35fff23200004a5a41a34114511d2b37ff8e994f2f2504e2d1c9b6b6480004a748dcea7979282716811d7418d1a08a288e959afff919320d1a08a288e959bffc74ba4bc94138af5235a00008c9d0003a4ea65e4a09c57b934e831a34114511d2b35fff2320000272641a34114511d2b37ff8e977773532f2504e2bc627af75d163468228a23a566bffe46512000465ac79d7773532f2504e2bca3a6a0d1a08a288e959bffc74b2c13bb8921ba18d1a08a288e959bffc754093550340001f252b61aa83473d8d1a08a288e959bfff2127c0007c99618d7435a0000f9000021325e4a18d591a21173d8d1a08a288e959bfffc94b9ec68d04514474acdfff9093e0003e529e5e4a18d693633a0000a4b508b9ec68d04514474acdfffe4a41ad57975554ee6caac6a62213945cf63468228a23a566ffffca4a53845cf63468228a23a566ffffca48000094ca708b9ec68d04514474acdffff949061de5d5553b9b2ab1a98e86e6cabcac6b48341f0001f26373655e5635a43418d1a08a288e959bffc70c0b16036c502c6a06be0003e4128a18d1a08a288e959bffc77825c58f41ba929f0001ee08eb0d04e2c6c868000232e8500023200008e27c0007c961a09c58d91a00004510d755510d04e2c7c9a3e0003c412c3c34138b1d21a048682767163a43405d8682767163a468d161a09d9c58e934374c68d04514474acdffe3a410d04ece2c74a53600005675a0a00800525db2b061a09d9c58c475a00007a2f8e2c6984834e7b1a34114511d2b37ffe424f8000f91d5c58d3090d170346c77506b45dd4741a1850ab1fe80d7142a32ab1f920680007a823148eecaac7ec8340000808200007683ab0bbb2ab1fb21a0000425a0000eb040001144cbc93bb2ab1ff2343740001190003642aa8e5e49dd9558fcc4d001dd9558fcc290d08b1a34114511d2b37ffc7c8892f24eecaac7e60223422c68d04514474acdfff1f224bc93bb2ab1f98089b29e000052762c68d04514474acdfff1f2f80c000527435a25e49dd9558fcc04483dd29c58d1a08a288e959bffff29307ba728b1a34114511d2b37fffe524f83a728b1a34114511d2b37fffe5260f74e5163468228a23a566ffffca480007cc1ee9ca2c68d04514474acdffff9490c32f24eecaac7e6023ba064777363403f27e41a11a1958d00fc9f903400003a7585ddcda1958d00fc9cc41a340001d200010930d04eee6d0cac6807e4ee21a1a35cbc943413bb9b432b1a01f93d88d3400002523a8a7979286827773686563403f27f1342807e6a4ec80d34cd00fcd49d9035a0000f937773403f3527e41a34313bb9a01f9a93f21a822ca74dd833b01214e92b067602700d0d05cc150701a0000e2c050b2401c5808000ec404e0688ac690a74995841c171461444c1a00010e173d8d214e9f2b08282e7e000414173f0002010273d0bc900804092e1a00010a1634853a4cac2060800040c10000878242c24021e0a634000212e7b1a429d3e5610105cfc0008082e7e000434139e85e48043414cd9461373ff000288c24a000144653845cffc000a22ab9e85e48042c142c2402160b1a429d20656149d42c9007490a7495832400193aac69461373d0bfc900a4c2485a848052653845cf42ff2402928580480525cfc0008480004258d411653a40eec292858048052400074a08b29d3760c942e401928580480525038cba39f800109000084b1a822ca7481dd85250b00900a48000e9411653a6ec19242e40192918056839f800109000084e8000e969847d5ac690a749958431d4c5216120103051dd41ae7b1a429d3e5610973f000212e7e000404139e85e480404147750d0c810a74995842501000848e3ba8d39f80010a139e85e4804284eacea0dd04878667243400011939f800102139e85e480408525e5a1e199e91b09500009ceb77445a8a79796878667113612a0001390000139000009c800009c800009c90b01201395bcbaa8a7979687866751109140002b285809009ceb9e85e480425ba859200e9214e92b064b5633ef2eaa29e5e5a1e199dc742142332834000212c690a748cac22e0b8a223328680004258d214e9195845410000454152a38a8d8cb00004e7740000930eea164803a42560a871d3632c0001390000139000013900002520000272c690a74832b09c800009ca164803a4000013916750e24846780002733200013936608002733690a74832b09ca8f6750e24d2740004918cf00004e6640002720f6b6750e2cee804654388f926eeec2000212d6b263400004a61173d0bf24025308b9ec6a08b29d3fdd84a61173d0bf24025317a17920109422e7a17e4804a508b9e85f92012975a953400004a4000094b1a429d219584a4000094c2000212000025200002532f2a740000129845cf42fc90094c22e7b1a822ca74ff76129845cf42fc90094c5e85e48042508b9e85f920129422e7a17e4804a6733aa77400021211d5c74375bba22bab8e8d0000252000025200004a4000094b56a9d5c4935ec900009486ecede553ab8b2d104594e9bb06490b90064e97771d0680721a0dddc590d06c989786837771e46870a5054068a290a7495832400193e2b83320e81bca00007982429d2560c90006480007e821cd990490692907e0004284d748680736641a43400011c48200041847c3000119758680736641a468000233a41f80010900001199530d00e6cc83c9a00008cc64f8780009c904000848f860002332eaa61a01cd990445a20fc00084890f0d00e6cc83c868820004244878680736641e4686ba39b331a0b20dd0000084c878673666341e434214e92b064800327466413f240d00f7366413f641a0d70f0ce6cc827fc868dd18a1e19cd9904ff91a0000094b1a429d219584a40000948a9e5e4e1e09d1c52d1904fc9c8344d02e25a32093900ff2069a23bba25a32093900f98834000212c690a748cac233ad1868277744b464127201f710d35ad2d18c09c82901a18d214e9cac1d2c8ceca968c604e402206b40001d2dd9d19d952d18c09c81441a13028d600d000184402a58c4836a6308805601a110584156b01a0a58c4831a98e7c054b189063531c780a9e0686850000e340400073a02b068000041604a58c4831a98e6c054b189063531c580ac35f1a00024424ac68600121044552c62418d4c748000e952c6241b53193a28c6ba307a963120de6a64b1845cf52c6241bcd4c96308b9ec6a963120dfea64b861173d4b18906f35325c2a58c4831a98e90001d2000c90000256089c535f128000a4eeba028001491f2a000248b2418004a767ace73529c22e7a963120df9a994994dd183d4b18906fcd4ca4ca707ba2a58c4837e6a652653845cf52c6241bf3532923a337a963120de6a64a61173d9352c6241bfd4c94ca708b9ea58c4837e6a65264f6739ba422e7b1aa58c4837fa99221845cf52c6241bcd4c910a963120c6a63a40007480032743628d6ba05000272d21173d4b18906f353253a00004a5a285b34d31a0c00272e831a5c0027263418004e4845cf6354b18906ff53252c6830009cb1a18004a586de85b09000004e5d02800139000009ce908b9ea58c48379a9929000013900002521a1976f42d94eba0a000488494a58c4831a98e90001d902000c904551af8a80009cee8e9280012c5aed428ba6be2a00027200002720000272e8140009c8e92800129000009cebda14525a7c450001590f9a80009ccc80004e5bb4d7b428a4eee835e58d174680001290000252f8d0001290000012934cc68a49a54ca69887d4422e7a963120c79a994c40000252e828001297418d5c002523a0a0004a4394e3fa6908b9ea58c48379a992c61173d8d52c6241bfd4c96221173d4b18906f353253170c3fa3483dd152c6241bcd4c94c1ee8b1aa58c4837fa9929107ba2a58c48379a99297da8861f24d00000252c686001290000094a0af2a07c969a3a0a0004a4c92f270d04d03fc8d114914c882a0d39ea58c48366a64385cf6354b18906fd4c8708e7a963120d9a990704950543400010a1634c0021420000414144151a39ea58c48366a64185cf6354b18906fd4c830873d4b18906cd4c81831054d8ce8000292d39ea58c48366a64258d03000a4e8000e952c6241b53192a8415213945cf52c6241bf35329294e1173d4b18906fcd4ca4800042653845cf6354b18906ffd4ca4ca708b9ea58c4837e6a65254b189063531d2000c900000a48c141dd9461373d4b18906fcd4ca4c24a00014994e1173d4b18906fcd4ca4eb9ec6a963120dfa9909634c0021234d0823fa9461373d8d52c6241bff532930931aa60014994e1173d8d52c6241bff53292c681800525cf52c6241b3532120001090c681800524c394823e4e846841d0681cf52c6241b353212c8d083a1a6873d4b18906cd4c84c6841d1a1a52c62418d4c74b4d453b420b26836341d068d1118d074340000232d498976341646831a0c00273a00038c152c6241b531921534f312ec683c9a14b189063531d2346aa0340b3329a920682963120c6a63a845d1cd9994d6906e86ba4341ba39b3329a88868000232e85000232000008cc86837473666535111ba6c6000119d0cb514f0d06e8e6ccca6aa26800009c919600009cc64c6e30009cca0001198cb00004e41ebcbaa8a78683747366653591000009c80000272c6830009cc60001190000139135d0baa8a78683747366653591d245130501a000073820c98281a0443050680000e304e5260a1a06ae5e4cc091a000012963418004e74000c9d12f266049ad346b14bc9980fb26800dc9c33a32b198723401d4c9c33a32b198089b29e000052774d062bbb6a9938674656330516807219d194e8c290d06c978674653a30e46828261a0369433664130240d0000f616358003d84377664130641bbaebd0003e431c33bb32098521a00008cbe180008cbe0c6ec00232f8600023304000f90725e19dd9904c391a00008c8000232c68c0023200008cbd0003e43a99786776641301135b820007c864867776664130e4346d0cc8260c81ba68f5dda19904c2906e80004240000848611dda19904c390dd0000848194847768664130111a4b1401a160a3cb1403400034901c856b4ae58480d0142acb3ad2b96320680003aa040001e303a2873675a572ca41a04500003e43db9b3ad2b96721ad328000119d34493db9b3ad2b96088d0000129000012216b860009108000119000025214924f6e6ceb4ae58626be25000149ddd6b81800293210002522480004919da4927b73675a572c314a6f8f400052653c0000a4ca7800014994f000029329b5d8c00149988001291340002532d4924f6e6ceb4ae5863a0000046412506f6e6ceb4ae58623400001190493db9b3b32d2b96188ddd0dd7ba4927b7367665a572c513405c7b73675a57412c110d0d24c3db9b3ad2ba096188dd035175330f6e6ceb4ae8258a26800009cc6580002720000009c9dd54cc3da0d29d30000159d8cb00004e468d93cdbaa9987b41e740441f50683521c7f43611c000253a340001f225e1c7c91a19418281a00f3050680e1cc3434680003e46897873024680000252d70c0012900007c82925e1cc193404130d03741b3a39a098320d000084b5cc001090a1dd1cd04c290d20800109d08d2f0ee8e68261c8d0b91540681c3433a2920680d2d0ce8a4835a0106d0ce8ac86c480011945ec0008ce832506d0ce8b48d00000252029a4a0da19d17935a7c4a000293a000046490b6a69283686745111d244000a49cf8c9b000292e9220005252200046474ccb6a6928368674531d694a01a2f4a501ba171a19d2890340003e744777368674aa41a42f21798200a9858403422c800dff80521790bc00517e0030d4bcb08068479003568017fd002b56005ff40090bd2201585ecfcf4d4bcb0806844c401a10bd85e92d24fcf4d4bcb0806845c4034cc051d202a72d29a5a49f9e9a9796100d08d880d0001c62008962400e310040003b9c01cd0ceb4a696927e7a6a5e58403423e2068000ee50052c120085300a96180101e011e05a60500152706b9ec0008840842ec28a806004261054fc35cf600047c1000047c10000472044b024011c8154030021200008be02f8dd5cf180013616574580011d05c5162a5ea94d000013463273f60004c8632c000132174980011b0632c000135048c92cc2401350632c000139445ede5512000013973c60004f1000013c5d1600046410000133044b009004cc1000009b8337d0bdaa275cf18001345574580011903e6c64e7ec0009cc658000272e9300023207bdbcd692ba4c000898319600009c91925984802728cb00004e5f1552da6800009cba2c0008c800009c896012009c800004e5eaa5b40000273ae9300023319600009c91925984802728cb00004e5f3eaa5892324b309004e52c02401390962400e9d52c0180159000b9000084eb073eaaa2599dd07965340962400e96c002e4000213ac3512da69cf1800139d0262aa534d39e30002720000272348aa94d6c5cfe000466300008cc6000119229644802327aa8cd36c512c090046c1540300212082f8650da5038aff0ca3494000093080000094bd4c369a00004a554b00480292696f6f2a6199148000253408000a4b4d54665ede54c353a0d6a960180149000b96b0dede54c33bd2d4b009004e4d5a9978624d069686d1a6856a9968624d000004e54b01801391aa65a1890000046752c009005654b00600567746854cb43333a600002b3a346c002e5ac1a1532d0cd94ee83c64368d73d80011f07c51500c00849c2f8450d1d16000474131458a9f08a3474580011b040000908268000094be6800002722589003a5525000b9000084b2a87000002722589003b58040000292000014c54b00c00a620017200010900000a10d07d04b120074ea9601801496a52d529b00002b3a1b400800a4e95f1d2f74000013912c4801d3a00172d1405680001290000748c690a74e560e9900496090042593a80000139290611a53a7cac212c690a74e560e9a418d52c853a7fac20080d20c690a74f95840101000b90000848ca27dd1d1600046469451a342b4a29a000004e54b01801391af6f25094e980000ace834002e4000213aa3a17b7928ce86bc628d2a16194374000119049896862468d000b9146199f4340000232a5830023200172198918667646b9ec00089092a5812008e8268aa80600427423de86aae8b00023881da11ef46800012973cc00094ba2c0008a20d08f7a6ba2c0008c834bc23d923794121a11ec90d8a0002342085989686847ba46ec5000116105989686847ba44b00240159000008ce8aea00172284c4b43423dd2000008c8000014900000a4a960180149000b91e32a625a1a11ef9d0d354b00c00a48005c82625a1a11ed2f9684b0240119d3588017229cc4b43423da072d0486847b7764341ba00172284c4bc3423dbbf23409602401294a96c078025200004a58801721baaa2989786847b7731346a258240109d5384817b24340000228a960c008a22582401090000465ca49c1c0be3d98888d73c60004e752c4801cb4020296524e0e05f1ecc4c4d035c1c0be3da698f21a6da2aca49c1c0be3da698988d360000253a5aa949383817c7b4d3151340000949cf0c000a4eb45795529270702f8f69a62e2d0ea06000526900004a5400400a492d93795529270702f8f69a6323ab0a130ae783400020902e7e00041204000021102f0d0944573f00020703a28215331a000012c5cf300025c20001028173cc0009582e7a5869004b85cf300025e0a169d4d0000092200004a85cfc0008480001294b012009508000094a5d53e80000252e798001261000084b9e60004a5cf4b0d2009309cf30002560cd3329f74d6a5809004a5b1dd468e7980012939e60004a5cf4b0d200949cf300025329ddf4d21130000a4eb9e961a401294b0120094a589003a5a00172000109d61baa7772508a5862401494b00480292e7980012900002520003a496009005258801729609004252c01200a4a4f1eea9ddd9d34000212e7980012939e60004a5359d46800004a5cfc00084800012900001294a867d34000025200010973cc00094e9cf300025297350ce4a54a0000565ae798001290000253a2a59b7350cecb6d92c4801d3a000b9000084a6736e6a19d3299528000159dd844600015900000a4a589003a740000425319b7350ce614e9ba0001091319546800004a400009480004252c04802524a865d34dd098bca34000025200004a44b0120094a542f69a00001294b00480292e7e0004274eeaa17896812b74506803ce8a1a06e989374246800004a7496012009c8000425a2a6624dd19344b048021434a4e8c4a0906b9ec0008ce8304f6746251486874580011934764e09ece8c4a391a1d160004640000253b64e09ece8c4a391cf060005646ee800023212a4e09ece8c4a39000000a480000524000119258024014920b364e09ece8c4a04740001d2094746c6250c8340001d2d0a11ece8d8c4a390d73cc00094e800011904a423d9d1b1894088d124694eccac1ce80a9618010981985341460d73d80011304c50850002e400021230d72ba2c000888235da45468000094b9e60004a85d1600047840000129d22a68ab9e1800149d0001ca80e80002360924694eccac1d2a522a00000292e78600052400002920003930100000a22a58060051100004641248d29d99583a68522ba39e1800149d0001d209234a766560e952309ad0e78600052740007489234a766560e95229ba0e79800129dd00000a4800011914b2a45349d3a2c0008c869791d1a650d91435bad0000464529664d1a000025200004a400004a54b030025200008c8aaa965991934d0000464000094e8a5796f554b2cc9c800000a4800023200004a40000292a580600524a2bcb7aaa59664e774d0a4eec9a1a00008c800008ca960c008c8528eec848d39ec0008d0d28000ed81092d4343a2c0008c928ab2897a343a2c0008c800012952c0c009496512f4d0dd52c0300293202002524eca25e8253c0000a4ca7800014994d4bc0c00a4cc08009492da128964e87458001192ca49a5923435500c0084eaa3db3a5921a000008ca960c008caa018010900004664c3db3a5b234062a9182834340001010541986868e79800122125a5000021224e0cc091a6ba460004b11aed534527066149a000009cb9e3000272e918001244000009cebdbca9a2938330111088c0002b3ba00038205a00004a49234a766560e971d0bdbca9a293833031d34293836430646a116000139d340000948f3534f2706c861c9a39e60004a74000748327069660c8d047661a0d73d800119d0cb067660486b9ec0008c8000232d2cc419d9832340000253a0003a4d1ca620cecc19340001c2098d214e9cac1d1c02522750680003b84634853a72b07450094213e868a997452948427243dd1831a429d27e5614c4000025273cc00094b9ea5998012973cc0009486ea69e52109e9343dd1831a429d3f9584b17ba306354b214e9ffac2589ee8c18d214e9fcac2528c9484772764687ba11634853a7f2b094bdd08b1aa590a74ffd61293dd08b1a429d3f9584a50b2908ee4ec9a00000252a5818012900002523d4a421392d34e7980012914e5211989d91a1b8172d14680d0001cd402a58c007aa02a82ee0a002a4ad14681a91453c6003e6a1539d9b568a1906800020e0822a9e3001f200010981d0eecdab451486d2b435da5e1dd9b568a391a00004a508e0001290847000094b9e5e1dd9b568a3934000094aa0000252000004a5a5e1dd9b568a39000012994e11f0000a4a11c000252108e0001296ce9787766d5a2811d0000252847000094842380004a5a5e1e19d9b568a045aa5803002b200172d60e7de4c4bc33af3ba069775d1a0099d5cb434033ab968d6e80000f92eae5a68a78c007ce8b706945025c34000089821b71a04ba00172e551cd0000013c400004e54b0180139000b9000009c9b4500000424a5803002b3a000027231ed37406800009ca963001f3338f68604e9aa580c009cb5296a6814b00c00a4e800009c8b44bd232300005675a695400c00a4d2000212ad8368964e831a429d3958383805ec6a96429d3fac1f2f634853a79583e4002e409d4d1611435a15611468000094a9606004a45aaa98424d72853c6003e6bab66834075756cd0dd01b9d5b34680001296835554bab6326ca78000149dd02de5554bab652d016f2a9d5b19000000525aa5803002b3a26685e553ab653a52850d8a0d000020c2a586004184087816c243611c000253ad14b0c0084b56262461e05b291b08a9786004a54b030025252c0c0094800010929606004a546a68e62461e05b044d84700009480001290000129354b0c008480000948b6a9a3989187816c31422a5e18012952c0c009494b03002520000052400021252c0c00948c8b6a9a3989187816c51d00eadad880634834348102eadad88063c86848ae781a22800007b82dd141a6800043842641ba686800008c8000425a4968374246800008cb5256ba796837464d36640008cb5baff796f4f2d06e9c800000a4be030001499900023200000a4800002920000149a3de5bd3cb41ba73b19600009ceeb41e69e5a0dd1329347c0c0004e75a0000f9634853a72b0749a79683744ba4d00eba336835a0cd0ee8cc486b40001190d310ee8ccc8d0949d281ad0e8e675a0dd0000424487733a2434d065e1dcce991a04e746da06f8ab0a154c4a340d0000fd040003d2054b1800f48115dcc4a090680007ca960c0088822298a48677312864348c0007cb2aa20c008cb55a5219dcc4a291a460003e40000910a960600488551060046400004a7554a433b98947268f80c000527400008c800173a6aa5219dcc4a396c1ee94e2c690a74ff9585260f74e51634853a7fcac292a581801297c06000293ae9ca2c6a96429d3ff584a43562aa5219dcc4a09c4507ba538b1aa590a74fff585260f74e516354b214e9ffeb0a480001297c14b18c00a4a96018014974e51634853a7f2b0948296018014951c8aa94867731282731d230001f2a88300232dd29270cee6251c8d360000464458d214e9e560f935529270cee6250226834219dd30c4a290d0a58300238eac690a74e560e48110cee9662514868355106004675522e19dd2cc4a391a00000252a5818012954418011900002532aa96462d2e937740b92cc3436954b1800fa1233a81a4a788007c8a8cea0d000084a961801093c4003e490f0cce4868d0002e465e461e199e91bada010010922e5e461e199d2f91a788007c91d19f41a228acca0680943328374a80000848867b662435a280008c812c33db312340d570cf6cc96c868c690a74e560e614cc4fa0d015c3423313b21a343989186846627e46806766d03740776c6766641a962400e2c042c1556948a0901b50a1356948a090340003e6044b09003e60556948a090689612007c408000e14059545000b9d15215456948a090d00007bc0a58900383014b0240113052a5b03c011304000112162005ca5812008d8296048022702f8b4a45048d12c2400f90001c080800023880002220a960c0088820017200008c82000089408ad291412680001f2962400e94b02401194a96c0f0046400011962005ca5812008ca5812008c9ad29141207c03000159d4b024011952c0180159d000046416948a09d00003b605954b06004584002e4c515a524b2864342589003b2052c09004652a5b03c011962005ca58120088826b4a49650c8d056208008c8aab4a49650c9a119259848027319254b661e009ca64c0d004649ebcb45a524b28e5a110400464b26b4a4965149a00007ca589003a207562005ca5812008c951694900a190d12c2400f9000023200172000044c1280a340000f94b120074e8000232c400b94b02401193a240d342589003a7469681a1a128001734a4a143402694912824680000f94b120074e80002324b024011953aa94912864d00001f2962400e9000013952c06004e400011925812008c9dbda554a489472d01a594686868aa9651a342589003b410232750d0962400eb043593a8d12c2400f92960300273a00173a2949f4dd0d695294a09c93456750341142ab3a8340000870a9618010e1161e199c90d00003b84ca00173a519794878667a4680001d420000252a58180129000b900002523452f290f0ccfc9a4b120074a960180149d157452f290f0ccfc842230000ace80000292a5803002b3a1452f290f0ccfcec226000149d1aa5806005244e514bca43c333a288b40001721979487866740e468000748000b910ba33e836e14157501a10a90a2a34322b920680007f820001e702a58c0079c091a1915c9068ca0003a205880173caa2a9b4322b921a00002242a58300224200039e0588017200008d080002260b6864572468000011952c06004e7452b4322bb2681ad14ad0c8ae6149ba022295a1915cc4c39340001d2c400b96b6864574d6434000011968944dd1a0c400b9d5a3286804b288da340db288da6eb5d788007c8a68aa1a00008c9f0c000465f052f1801197c3000119808007c8725d1746800023200004654b0600464000119788007c8eaaa65d159359c04003e4547445d0d11a140d68a8d0a0d00004254b0c0084921e19a090d1a62005ce94e5e1e19a191a233281a2a06650680001c42c400b9d000084a9433db3121a69b3322e834d0f1991914906e800010904341332322d21aa59800ed074534b501a22a9c6003a456cec896481a0001fc2a58c007f0a9c6003a46cec896483414b060045859433b225921a1a544180119d548b67644b6468000012952c0c00949510600464000094c8b67644b64d14b0300252f80c00052754b1800f90000e968000232b116cec896c80000252f8296318014952c03002920001f252cc007494b00c00a4a960c008ca8c5b3b225b3a1ad19d912cc190d538c00749b3b33225b20682a33b33225b20d040100213aae19ed9d99912f90d00ceccc8966148374086826766644b30110d054a6a4989235480dd1666553524c491a110340001f217473666553524c491a5106b6d1141c13a39b332a9a926248d4886d9029040552c01a000cae0152f00195c0200061f802b00d63700070a02282a97800c9cc1468156b01ac6a97e003830152cc0070602000c952cc0076202a59800e160153c0d637000702020003810158552f001920003af010001c2402b06b1aa5f800ef8152cc0077c080004120400192a59800eb4054b3001c1c02b0d06343000950d2a966003ab010001d580800a938d0d1920c00252a91800e9d679d534000004e58d06001391920c00252a91800e900001397bd9dd0c6830009cc1ee8a963cc00acba014000acc22e7a963cc00acea966003ae0400075c0b20019200004a5568decee800002726b1aa5f800e963700074b600192c686001296340600159815eceb392014b3001d3020003a6059000c900002522f675149d0a519000c9114a328d7c540004f17460f52de6004f1d40000930b1aa5f800e78163700073c0895c6951b4d7c540004d17460f52de6004d1000013461173d4b79801344000094b1aa5f800e963700074800004e4dc52a31220f7454b1e600565d00a0005661173d4b1e600567400004e4000094a966003a4000748d0cbb8a546a75eb322a5f800e900002524ad2bb23126831aa5f800e38163700071c0852a8a3126c1ee8a97e6004a5d0500025308b9ea5f980129d05691b46be2a000272e8c1ea5bcc009cec1ee9297e6004a5d250002523ad32d23126be340004885d183d4bf30024424a0e08c8ba35f1a000252e8c1ea5f980129000025308b9ea5f980129014c8c8a49b29e00005277761173d4bf3002523a307a97e6004a5af1714c8c8aca537435000292e80a000525d014000a4bdd181e0005240000292e8c1ea5f98012921173d4bf300252e80a0005248b4332e29919179d6cd1f1d9191491bcac76000e91910541ae7a9798010a173d8d52ff002142c7a97e003a485868241243750000830b1a600106163b00074925e4e1a090691b28000248c25800049173d4bcc0084b9ec6a97f8010963d4bf001d24aaa7978683747366654c41913406340c00293aa59800e5c0400072e02000c9175554f2f0d06e8e6ccca988362d6d8f52fc0074925e5a1a0dd1cd99953105c46818d0600139d52cc00748000e9000648aaa897968683747366654c41b1358ec001d2474736866654c411106b31ea5f800e91b21a0dd1cda19995310544341aa59800e904bc341ba39b43332a620b88d0090200129548c007493554e4bc341ba39b43332a620d89a10a000c9296600389016bc068000ef054bc00648000e6812c0d9140007682000c929660038501583418a0000e4811c34088800232256e8c51a3444400119000012c74629a000009ceee8000425b000c90000464e57919a000004e40000292000014974050002920000149000084b60019200008ca857919ba00b1917a340116322f4d005bd8c8b241bba0001096c0032400011938e85ec645b3a012928686b5f6554b46800b2a0d00a81800e925837b5924340105406814e3001d248ccbc82481a685ddcd997906906902000848daeee6ccbc834869b02000849661ddcd99790791a30fb310aeee6ccbc8222346804c42bbb9b32f20889a14b3001d60a92618e80d052cc0074828c4c340d634c00202088a52f0019200039c12eee86260c83594640c002123ac3413bba1898721a0000890b9ec0008908c81800424b31270d04eee862606237748a000233a3ad4cc49c3413bba1898289a000027319600009cc64e7ec0009c92400046632c0001390f5e54cc49c3413bba189838800004e400004e5cf18001392280008c800009c935d0a9989386827774313071d190300084ac3c3413bba1898088686000084b75a6624e1e1a09ddd0c4c1446b9f800104552966003a40eee898626148341d0c000849503001d2490cf6eee8986260221a0a71800e94eee8bc986261c834d154bc0064d429c06871000e91c6665d0343880074ec6665d069ca00039c108ac2cccba1a0000232c68c002320003941000023c25999746831a0c00278ea00008d08000e581148ccca49a3e03000149d6993060013998200233acd5f48cccac87c060002920000149000005258d03000a49930600139982002320000149a6afa46665677468d89a466654664d00001398cb00004e4000009c8000013937148ccca8d4b434b332ac921a31a30008ce833329d921ba19118004647c66653b24680001297c1800094864460011925533329db26850540688a334150340003f858d6000fe11a0a83431a30008b0b2820a86b775e8001f23149c620923400004a5f06000252f831ad8004a5f0600025304000f90dd449c620b268000094800012963430009480001297a0007c8aeea25e321e19dd04c1440000252f830001297c18d6c00252f83000129820007c9359b512f190f0cee8260a3a34d21e19dd1904c390d035684130240dd0175684130641a000109061e11d5a104c390d0206261a03403130d035cfc000830b28d34743130241ae7b1be001021634c00204218d3000849861e11d0c4c290d73f0002188000431d0000109097958784743130111ae7b1be00109634c0021200004a431a6001090a59795878474313031365184d8df3000a4c24a00014994e11637cc00293ac69800424000212d6bc5c52cbcac3c23a189828b740f5d19cc4c19068000424043c2ba339898721ba000109009794878574673130311aa415202803510518901403450500034f0112c2ba0120343c28005496665585740a40d02c5656d6665585740e41a18a000010906b6b332ac2ba0721a094000d1c040003e794b6b332ac2ba07234000046740000948000e91a691b59995615d0044d000011900001396b830004e40000948000e90dbd236b332ac2ba01880000425ae03000567400004a4000c91956f48dacccab0ae80a3a0001096b8600094e806d666558574d40111ba0d90c0012925000109859c6d666558574d40313400004e611600013906c860009492800084dbd9c6d666558574d40516800008ce8686d66655857403a111a012bab6b332ac2ba0088680b312eeadacccab0ae80a2340000d90000f9d2eadba6808dad9a0d0111b5b3434046d6cd1a0ca0006ac081b5b34d05400004e4000748d0dad9a000000a4b5c0c0014900001390001d206d6cdd000001390001d206d6c6724f4d73020013999001b24636b63393a0d7060009ce81b5b13493594c51a9da81a0001e42d7600079080007c85d4ef41a35c60008ceb421e11d4ed90d7c3000119d6bb0003e5ad710f08ea7675486be0d77800232d718002320001f26b8c0011935c60008cb4cc4ac3c23a9d9d088dd1673bd034343ab39d920ddd05d59cece9906c2000212810004247d0f0ceace7675c86b5d8001f3aa69de81a24c501a0066654c240d0048d8ccca98c834d71001b235b63332a6321a68000232e2003647312cd8ccca99c8d17a0a806d289696104901ae8001cc2362d2c209206eba00071091dd696105906c080021307d000425d0003a7450f0ceeb4b083c86907d0004275cfc001d241cc4a43c33bad2c20988d204001097c1800094ba18003a47ca9a898948786775a58417134969615d2d05009c4406e933ad2c2ba5a0a0139881af8000f915bb3a33ad2c2ba5a0a013b8835f0001f3a3877674675a58574b414027910d52f001960d8a3006a96429d3d60c904853a4ac1920846500d0853a4ac192000c9d588ca03452c853a7ac192a5e003254b3001d2a2ca8da069a90a74958324001920003a432a36834000084a96429d3d60c952f00192a59800e9104ca8c48680a66003262e7f000232d12704ca8cc8d01cca8c8248341070cca8c82c86e814bc332a320d236500004a612c000252052f0cca8c8349b09280005274000094ca708b9ea5fe60052653845cf6354b214e9ffeb0a4ca708b9ea5fe6005244dcbc332a320d28c272f0000a4c6740001499c0001299461373d4bfcc00a4ca309b9ec6a96429d3ffd61499461373d4bfcc00a488d9786654641a741c62a00d02698e806829a63a0340399934c49034687674664d31a41ad064827674664d31e43400008c98e2800464498827674664d31111a01a6a69e6209d9d19934c544d34c702800526240008ce9277571534f3104ece8cc9a6322d10a74d60a8201617b0bc16138d12006885e61793f3a2c271aa401a217b0bca39f9d16138d7201b1828dc15715d551cfce8b09c68c406fc28000e8404c6a964194474a0dffe3b5011559d5d551cfce8b09c69440d7c0007f408000e7c04a140000ecc063b3a33abaaa39f9d16138d4883610001fb020001fb0200039d0139ec6a964194474a0dfff901816354b20ca23a506fff1d880930d7c6800091824a6280007e4094541c9001095cc6bdd187800129741400094800012c610001f70274140009182804004256d4ea6908b9ec6a964194474a0dfffe49174140009480001297c0007d409d1635eb20ca23a506fffc84c22e7b1aa5906511d2837fff92104a5bba7d0f7461e0004a61173d8d52c83288e941bfffc94be340004a630001f273d8d8ac83288e941bfff21307ba2c6a964194474a0dfffe4a4a7cdbba7274947c0007c409d1635eb20ca23a506fffc84c22e7b1aa5906511d2837fff9292ac328d0000129460003e4e7b1b15906511d2837ffe4260f7458d52c83288e941bfffc9494f510da4a6f8ba0002b200004a47c0007cb5d1635eb20ca23a506fffc84c22e7b1aa5906511d2837fff9292de544312d0000129460003e4e7b1b15906511d2837ffe4260f7458d52c83288e941bfffc949af2a219cd9680001f3ad41c90010992f0da37508000f93a0a0004a50080084af3ba8d7c6800094eec20003e42eb228d7c68000948000129000025308000f9d45a964d35f128000a48000129d20e480084bbba964246f400009480000525f0001f27458d7ac83288e941bfff21229e65dd4b233af8a80009cb5072400425d4c1b21269e800012900001397c0007cb7458d7ac83288e941bfff21229dcd4c1b232d0000f9045158d52c83288e941bffc71e0244d506ea0001ee09287c85844d24340001197c30001190000f90000471125a5616113691a00002289a74f2d2b0b089bc9a0001e20848685844d6434070b08cc9ac86804b2d2b0b08cc9bc8d036d54b4ac2c23326889a0c6a964194474a0dffe3a5ba1bcaa96958584664d314a6c0000aceb45001002923f63de554b4ac2c23326a8e80007a3a1f1613741a7c0007c9cf6354b20ca23a506fffc848eb0d08b09ac8686685036450001d3a280001d5031ddd9a0906b1aa5906511d2831ffe41c10001d26354b20ca23a5063ffc8582c6a964194474a0dffe3a6048eeecd0486ec2000212a540200212bb08eed048d00001298b1aa5906511d2835ffe424c6c564194474a0c7ff9098458d52c83288e941b3ffc93095aa611dda193400004a6100010954000048850080084ade54c23bb4520000094c58d52c83288e941afff21294e116354b20ca23a506f3ffca4b1b15906511d2831ffe426116354b20ca23a506cfff258973af2a611dda39d00001298b1aa5906511d2835ffe425ac6c564194474a0c7ff9092de54c241bbb4726dca000094ee8d7dcfbca98483776811d8b1aa5906511d2835ffe424d8d8ac83288e9418fff21242c240bbb43235b080008490080084caa84817768a4d000009cc58d52c83288e941afff2126c6c564194474a0c7ff90925dd54240bbb4727ad8d52c83288e9418fff212000109dd694f3eeeaa1205dda0474c6a964194474a0c7ff90444777568241a31b05906511d2831ffe4274ab0aeeead0c869a6eed09a4834d0eed09a80c83428b169406e8c6a964194474a0dffe38c145a50340003e54a2e3b2d6834f8000f91cf6354b20ca23a506fffc8495619d96890d00007ce80002124979586765aa468f8000f9422e7b1aa5906511d2837fff92939ec6a964194474a0dfff9094a7979586765ae4d8ce8000292d422e7b1aa5906511d2837fff9291a2d5d53cbcac33b2d08884e5173d8d52c83288e941bffff29294e1173d8d52c83288e941bffff2920000252129c22e7b1aa5906511d2837fffe5254791754f2f2b0cecb463a1bb322d120d3e0003e414e19d9916990d130aa48ca03430a0000e8814cecc8c481a00003c205451a5d19d99199069ca0000ff0400020608609d19d991a90d350000213a429d3582a44ac9413a33b323088dd09020042486a295928274676646313400004e6116000139090200424d7b452b2504e8cecc8ca2d1a3dd1001f3af52b2504e8ceccae8c623439e60004a4784007cb9e60004a5ce6249ddd15e934d00001291ee8800f90000252aea6249ddd15f96801ddd16090d088200424859891777458a46801ddd0d890680d8eee86c4869a11ddd0d891ba00004a4d31aa5906511d2837ff8e9226a69dddd0da93400004e632c0001390000252000009c98d52c83288e941bffc7486e2a69dddd0db91ae7830002b319600009c9a49e5dc54d3bbba1b08e83220a81a0282a0dd06d4150d8a000232d0d0546c900011900004674220a9ba000013934d22aed07549467400014900001390000029200000524a2bb41dd0476a034221da81a10ed41a0251a61a08ec90d0a800008e20989286823ba468d0000119053d14c4943411d889a00000464131250d04ae77c8d0021a08ecd990d7c1800094e81b2624a1a08ecdb91abc0ac2f61782c20d001a3120ca6296804417882f46a605840c801ab18906d314ac02a8014ac0220bff0561793f3a35302c20e401a20bd85e1251d18fce8d4c0b08144034f0535054c55534947463f3a35302c209101a00038d0112c4801c6808000ecc0634332aa9a4a3a31f9d1a9816106881a62c8aa58c48306a642a06a144cc1a00010105cfc0008382e7a963120d9a99098173f00021302e7a59a40107043b868000438400020a0a963120c1a99088100008440a582401050498d000084b9f80010305cf52c6241b35320f02e7e00041e05cf4b34802060929d4d9461373ff000288c24a000144653845cffc000a22ab9e96690040414b04802020a589003a75d18906531524a002a542ea9f528c26e7a59fa401498492c51200a4ca708b9e967e9005252c01200a4b9f80010e100008708000e94b00480292952d83120c03e994900000a22c18906d315296009005316400a9a1dd53ee8e7e0004240002120003a52c01200a4a54b60c48300fa6524c18906d31526400a993baa78125a0e7a59a401094b0480212962400e90624194c54e800a91754e964b41cfc00084800042400074ee8a7754e504b7552c624183532030230a96090043123ba835cfc000822e7a963120d9a990973f000212e7a59a4010448eea1a0a80c48306a64260080109247751b22b9ea58c48366a6434173f00021a089acea0d00008382121e199c90d000084b9ea58c48366a6424173f0002120d2925e5a1e199e91b09500009cee800012614b120074ee894a1512f2d0f0ccfc9b09500009c800009c800009c80001294b120074800009c800009ca963120c035327200001390b4a8979687866711084e80004e668000273a4c04004e5358c48300d4c9cd1ed2a25e5a1e199c46936000248c2740002733400013907b8b4a8979687866731dd0085a8979687866728113760f4b3480213bbad2a4bcb43c33933f23400004a63000109845cf4b3d20094c22e7a59e9004a61173d2a5b06241bdf4c94c22e7a59e9004a508b9e967a401293ed4cbcb43c33933889a000025307a59a40109000025200004a54b18906035325200004a400004a52f2a65e5a1e19c99cc400001298c0004261173d2cf48025308b9e967a40129845cf4a96c18906f7d325308b9e967a40129422e7a59e9004a5399d532f2d0f0ce4ce63ae7a963120d9a990973f000213a47767d06873d5018906cd4c84b9f0c400849243c33bb3b21aa28232a834000212ca13195434000212000089092c090044848caa3632c000139d840004275a265432e9b19600009c800009cc2000212000027200001394b009004e497750ca488c8c000159d4b009004e52c0900464962400e9dd1890653153a58cebba8656740002122433b3ab932ad721bb0800084eb44c86767572655ae468000129840004240000948000094e9219d9d5c9956b935ca000094e8dbb3b770ceceae4cab422d1a5ddd9c9956a906870b301aa283120ca62a7c500152e181bca0001e6083120ca62a40003f410015230692c1f80010a11a748150d00004718200041843e180008c9d605468000233b07e0004240000232902a68000233193e1e000273040008487c30001194ba81d6a0fc000848243c0e86a0800109048781d1a34e8c8a0dd000010948764d0d0624194c54e800a912d40d0134b506869c3a5e868dd14a1d2f468000025200004a54b1890603532522a9a7874b64d03214281ba08eee4504834000212a58c4830353233ba3867772286434d525a52d01a14b189063531d2b2d0ccb4a4c81a6800074a737268665a52e41b628a069401a000c9054b18906d4c6482096923448068c80064eb163120da98c96cb4aea6969235c80d1b000c963700074b563120da98c96368675a57534b491a31037519000c90001d2c58c4836a63253b393433ad2ba9a5a48d388340002123600192c6e000e96ac6241b53192a11d95c90d014b18906d4c64eac4ac23b2bb234073b2d2b920d041c33b2d2bb21ba052f0cecb4af48d9400012984b0000948153cbc33b2d2bf26c24a000149d000025329c22e7b1bfe0014994e1173d8dff000a4ca708b9ec6a963120dffa9949137754f2f0cecb4ae228c272f0000a4c6740001499c0001299461373d8dff000a4ca309b9ec6ff8005265184dcf6354b18906ffd4ca488dcfbaa79786765a5731d020280340e40500d0969034068082d20681a34b9ad20120d683641b9ad20321a0000465ae300046424c41b9ad20523403454cc41b9ad207269ad703000526240008ce893b5a99883735a40116882f105f138d6800d105e61786a604e34c801a105ec2f0fcf0d4c09c6b90068682a54b493f3c3530271a3100d3614000d2c04ac25a49f9e1a98138d2880d070a2d33b2ac25a49f9e1a98138d4881a00007940800075c0f8a1d59d95612d24fcf0d4c09c6ac41a18a0000f90c0bab3b2ac25a49f9e1a98138d6886b4ca00008c9ad12902eacecab096927e786a604e35e23400004a400004885ae1800244200008c800004a4524a40bab3b2ac25a49f9e1a98138d0426be25000149ddd6b81800292908001299200012449db6a49481756765584b493f3c3530271a18529be3d00014994f000029329e000052653c0000a4ca6d76300052531000253340002524b685b524a40bab3b2ac25a49f9e1a98138d143a000008c81290702eacecab096927e786a604e34108d000008c812902eacecccab096927e786a604e34108d7c540004e77741b6925205d59d9995612d24fcf0d4c09c686135f15000139000013900001390000139d0b7b492f2902cdcb4011c0a6e868d119029ba374000012912a605349366800027339600009c81a77753029acb7672c0001391ad23336eea605369d0090a141a0d48728d0d847000094e9a0000f918728d1a328a5a81a02696a0d01c3a5e868d0000f90d10e97a3400001296b860009480007c81490e9649a026a5e81ba0d9d5d1352d9068000425ae600084850eeae89a974869b04000848468775744d4ba4685c6ca0340d1a194d890340717574686536a41a680847574686536e435a000023219793847574686536311b240002523a4a0004a4029a5e4e11d5d1a194d944ddd1d25000252d202de9a5e4e11d5d1a194d9c4e922000525074e5a80014900000526480004a4e92200052439996f4d2f2708eae8d0ca6d23a4c540345e62a035a6d0ca62481a1a2d3b3ab43298d20d00001090423b3ab43298f21a340001090cbc8c23b3ab43298988

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x1100800819445000020000420001000000808002000200080200088040040ca228000080000100009000004040010001000401000440200206511400008000108000480000202000800080020080022010010328880000000008000020002010100140004001004001100800819444000010000400001000000808002004200080200088040040ca2280000000020000080000040400100210004010004402002065110000040001800040000002020008000800300800220100103288a0000000008000200001010100040004001804001100800819444000000400000000800010008002000200080200088840040ca220200004000100004000400040014001000401000444200206511000000000000000000020002000800080020080022012010328880000008000040010000000100000804021004001100800819444000000100010000100080008000840201080200088040040ca220100000000000000000000040000201008401000440200206511000000000020000400040000040800080020880022010010328881000020000000000002000002040004001044001100800819444000000000080004000100000102004200082200088040040ca228000000400010040004000000810001000611000440200206511000000000100000000004000800800080020880022210010328880000000101000080002000400040004001044001100900819444000000000000204000000020002004200082200088048040ca22000008000200000000000040001000100061100044024020651100000002000000000000000800001008042088002201001032888000020000c000200000020400100004001004003100800819445000000000400010000201020008000200080200188040040ca228000000000000000000000100040001000401000c48200206511400000000000000000020000002001080020080062010010328880000200004000200010000004100084001004003100800819444000004000080008000800000008004200080200188040040ca220000000000000000002000400010001000601000c40200206511002004000000000000100020000200080030080862010010328880000200008000000000001000080004001814043100800819444000010000400000008040008001000800040200088040440ca220000080002000000000200040008004000301000440202206511000004000000000000010002000400200010080022012110328880080200000000200000010100020010000844001100808819444000000000000010000000008001000800042200088040440ca220400000000000040000800100008004000201000c40202206511000000000000000800080002000800200218080022010110328880000000008000040004000100040010010804001100808819445000020000020000008200040002000800842200088040440ca220000000000000000002000400000004004201000c40202206511000002000000000100000002000200200010480022010110328880800200008000100008000000050018000824001100808819444000004000080008000400008002000800040200088840440ca220000000000000040002000050030004000201000444202206511400000000000000200010004000800200200080022014110328880000080001000100008000200040010010004001100a08819445000000400000000000000000000000800800200088050440ca2200000000000000000000000400400200040010004c0282206511000008000180004000000410004000020080200802010010b28880000200008000200002020800200001004010040100800859444000000000000000800080040010000080200802208040042ca220000080002000000000004200080000401004010048200216511000004000080000000000010004000020080200802410010b28880000000004000200010000404200081004010040100800859444000010000000000000000000010004080200802208040042ca220200000800100001002000400080020401004010048200216511010000040000000400100020004000030080200802010010b28880200200008000000008001000020011804010040100800859445000000000000000800040010002000800800802008040442ca22000000000200000000040004002000400c004010040202216511000000000000000200100020001000200200200842010110b28880000000000000100010000000080010010010040100808859444040000400200010000800000002001000801802008040442ca224000020000400000000000080000004000004010044202216511000000000000000800040010002000080020010806010010b288800000000000000400000000001000040010008403008008594440000000000800100000400800040002000c0042018040042ca220000000000000040002000200080000401004000840280216511000000000080002000000001004001020080200042014010b28880000000000000000000000000100000010010002100a08859444000000000000008000000020002001000200102008850042ca22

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

private def groupPresenceData : ℕ := 0x3fe7bff1fffffbffff1e7ff9fde3e70ffffcfbf7fff3fec7ffbf4ffffffbf83bf7f5ffffcfff1ffefdf0fe63781ffbffffcffffc7d203fffff3effef9ff4fe63ffff7fe3ffcefce7ff7fbdfbc8bfff7e77ffcc7ee5fc3fffff37e81fffbf4ffffffbfaff78fcee1fde0fff9df9c7efdff387fc47d7fe3fe3c3ef9ae1f9fc1ff7dffffffdcf7fffefdfcffffdeffdffffdd3dfffffbef9fee03fffffe3ee6ff0f7ff37b7fc7d383fffeffffd0e7d86fbdc0fb7dfffebffbbe07ffff87bbcf8328f707fbd8dc7cc0ebffdf7efffbd9f7fe1ffff37fbfefdfdfee7effcdff774f4fede7fddf3947fff6b8fe3fdf73dbf573ffbf7fffef157a7ffebfc3ecff13fc87dff18f73e787c07fff9cfbffddfd0fd3cf83401fb3ffdffbffbbe7cf0f80ffbd8dc7cf

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x3796dfd87aa348677cb790b1360cbe3762e25a6b275daaed42a5543e7b4de98f2ba4ac788c11261941b808fc1edbbd742e15b434d662c65802e95aaad951a8e4e296122a3244481cf61d236c66cc196b2a84f49290a1e6368620af13c2103585c0860a00a800

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (11*i)) &&& 2047

private def guardPresenceData : ℕ := 0x1000008004040024401921000400002040810220103000408c1580140000076100c00006080030000908200c0000600013100000810001008c408081020c00006040830204181420c0a106050830284183020c0a102040800204181020c18106050830284181420c0a102040841d00022840094200c808064840360021b2000d80086c88232401b20002000018000606000990205a500a0488202000400008390036000480003c1000c080061288000043812000040000800006c000360000b0000580179060a4c3085200424000400004200001000815804988024b2004000002c00016c0013600850004048001ac0001200600003050000880084401862000680003406019210c001000008482403c00200000806400033402290001a4080f204032000192010c9000600c3e1c009d0004e9000c800474001050000c80006480032000192000c900064080804000341001b0850408206020806004a010002000024001b0100d900004804b200119200401080010021a0410d220828006428000004013000806002008010a0004900000008000040050021a80001908206840a742110000c00000620440d0011920000008040040a2400248201a8000950020800000810200181000c48304004c20c2008460000010002000011000060046098000080002000011006080608020000010011082300004002000400010000088025f0200180000c80432840012000c80006480432401ee42103b1080588380803c0401e090084480000801c1200004004020400ec40008104240021a00022c410001000400000041c0840ef42000d08806842020000002170810780080f0840784203e2101e90800002004800434000180008c000000107c2103f10800342001a1000d081e1080f884001a1000d0800684203420180000180001d00412402020000220061008109800180000910002c80026c00108100c40821d801200008440000010010000088020d4000041020c00039040180000c41044c8010a00245400c0800462081808010440082200209000000400200042010040000100030762000900708087864020560108900800007824000001000500020001d0000e80006191046c00226840010206180038c00002000e140078a0038000182400e12000a80022500152800008100d0101f80817c841248108f418602040cc840664200f210079080014203e0201f2104068410342001a1080d080110020982280810004084120400880384010004000510c0c00206083032208191083240006c01032a00790043fa02060000320008d00000e80066400f08007c400008800748203841081c080c88006401032208411002c000008000c1a08204045c682383411b1008309005c480169410b80182480008682063410320000288812080000800084000918008602014c0080800300000810010060046a080000424c800000104200000004004801026004280011100010000340201a2100800862880020020101103050019a022dd010120080980404c8210340070800bc40000080114820520000088003040010c00087001a50c0820200400008208208040300400c41006608251080100000c801066000400000802004411c59183c00001202306200480000040000202004021022100110858880088000020001110001000000800004000d40006e00000010039000000400002025200508000c000064800740203e0100080014000000400412000030000184026601131100140000e00000010800080000430400001010101000320021d000840000100040000069042340201a0000d10046880008600184100d20820000002000010006218010000004400020000d10007c801044002100008000148800600000100000800004000886000a4100530808900064801c4300200000844000040021200000041100200400002200031003090407a0303d018288000904000100040200108000200000440002000011000088019a030080080b300059c00154002220804004141000a000000008210000100000c6000880005500418c0090000130000400003040042030910180c0000004011102000a00015041220000100000a0003080202800000200001000a0043500004c204321015b08220000188010c40006000007401800008e2000000802004054400118080d40004a40101000010101000c08006003210c081091804230000020000080000480602060020001000008200030043032004020000004002421180002000800800002000012012ec08012000098021c21002200070000388021c400000080480803404085e004800020480006420500000001021000002000018004d0082140048a4000200060100004800820000220008408862040000200020082000160001300011c400a2a004000024c0410440002000015004b0800804000c00802488016440912100800000408002440658000400002c004164008022078000030086038009000002000010080020220121000908b0480110000010002090000400002400092013e4181e20c0f1060a0800242000048000200041200001000008002904115820040000080000440000800844082410000080004000822000400401980206c20022001110000100010000444000800020a00008000004000020000984004c208080000c00006401cc830e64180020800004020820084100320c08000000010004080060400982000a10008008038400982104c1002408013044088002080002400013000f40607a4311d8100c80026600000230021187c40000100080c002100001000008800840101a4000d3000f60607b030380001200000900084c00120000080001800004000224000010000084000420000100080c00642003230000100000834202381011109180c00c06c041b0c11d06080010802002030010519000010800702003a1040e18207080188410e420000100c00800080039e0000f10407802710000080000d00803007c80408080021010001002600000200080000008000448002e401113000310021880000030000184c00000004008000060001d000203800004200000808004078040328201841012c801010002c200171000740003e0000c00047000002000190000d40006a00202000108208c4100001000008000040072300e9000000800004010001089004400000242000020809080000400c041062200010024000004000000208c9002600000080000420002100010805a8601cc1016210861042228412c420010000440401c4400042000800004040108400c42006010661040000401002004a004650000080080800080181440c00080002000014008400005a00070220381101e0880e84404800000210000040200202900016800078000008200c410402100810000080000400002100010800084010c20019184040400084000420900000000431606187230002000000800100001030009183448000080000020000100000800004001220000109840000804204220001004008002084018420080103a4001d000106a10a3c08462080000400a0200901000808106440812000800002808014443d1810000100400403002072220080005888013100001a000ca10065880810000080000200001804b0440002018c0100600000180000c201980004c8000100000a004c8000040000184008c20598006050800200001200851100000810002004010402000120000004081020005002008000200009000440000400000080000420000084c0002020000001000c00106000e0441016002090000480002000012003c4181e20c04040001200008002048000080050400140100e488002040112212091084488109820c0c102c400162000e080068220282009a088000400304000c0100c1000300401a02002d00040080608001802082d081040801000000800009000120400640150010548001008005100100010200000040000d001a00200100011000040000220000500040d0000400002000f80086e40004800000210011080008020840000200011001040001000006c20ff61887b08439400060004021004000010000a380051d0039b040100000800072c003de0403084018000c00001168404f42047a1013d080200004700023a010c0180010c100020004200021000004000020288110c4080020010100000010240080010c00002005000838000040009c40000010000080900400380001c003c2101e30800382068230341181b08c002800700203c410146840c00417002000100038800000210601103100220802ad800af410fc0107e0080000200201082808002000014010640000100080800504008580023c0021e0021c80144011e2000200040428001740093a001010000840014200490000000404140020a003f0001f80410100000800e021000400100400c020188808000801c2020088008640002000018000830000400014400008000528002940000800046000002000010000080000040040010e0000090810c8404642062d1840000208460180010c200469000004000002021200094044134210240000800006000478031021048000000800008404422020110016003024424620022010118880080000100000c00c048c10080098000009002068000040118000400000800006040023a0108d008c18000640101e00000180000c2300000001000800006000b10010620000c080060000582002c103e5181f28c0130201181004e08a600000c442f60200580042d000140000a40109a0000004266800180000210001084066000134000200001100134000002100001004008032020180110e008070040e48008400018a000c7000560002b80010800286000080000580001d0000e801080000122040d1000200000020100200c0101c30402000160c004e000060000340013440000200027000000410182100e00221000004000020000100008080440404202011010088080034208800085010000800000400120000d08041004018400180000e00324882034000100080c0000080020000140010400008e000d08206841034a081a3040820000200001a000200404906034830f10004c20c00200083000010000280011000010000040000108400842232200fc0087e00400842102010204000048820344064000001000068010040088200101000400411000040020404000880000040000200041000378c0678000020000d0000080403401002000411002880219c4044800001000350441b8208100000010426803020400022000d10016000c70026180040100090800004000020081000404003000000061041400000802000402060008f00487800804000100000c00204880804602080000800144000004000020000910006880f40607a030208100008008044050000008000020008400000400002000010000080000200023080198410044083a3000110000800070207f80088300400000f0001718003c000790843b842080200002000010000080006401032000010020f800004000020000c00200c0000400002000010000080004400399101ec880664408042020100000800080000040040200420000008000040000200246000b300099800002002020c00200040200101000010000040000210030000d18406cc2082011610081000800c00020400982000950002e800274000ba00110040080004200000010000080080401a021f3108008000080009200000100000080330001d8000ea0007000081042608204c0004020c0030000180000c002218021800001000260000c8841644200100010000050000850001c0000030021180008000390000160040b0001000002000214000010c000860004300061820084080000a0000578002bc0000002008000050000000441700000010280080a0800744400022009110908884244408541062208170000b80007001035100140044d440034000802001000000004005800d01000040008100004000010001200405040048010141000a28000e04008200240080a08020e840402201000008200010000040000101001500005041504005401010800001060402013010000884004422122104010001000144800e24000e4000400008400094000912005890020880080400580000200000a42005a110ed088708c43a8000180040108020001ce000f78200c108060003000004742013e1011f0804f84001c002010802000010000c68006360039a8801000046800236008600c0400400021000108000080000402c0210e0100100010800000020240100008c0000400300081c000080009380000020000100820800046000230001180088c10084040000500002b60015b0000002004000030000000420f00000200088080440407c8003e60020800004000780013e000004000820018002188a00000081c28000a00087000020000180008180002000084001100018280095400004000008000200040a00

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x2d25691b47da32d0f686b425a06cfb67bb3ad9cecdb66bb34599acc5660b2f596acb1657b29593ec9b649b22d902c77636b18d8b2c4f624b11587ac33614b07d82ac0b602afed7e6beb5f1af657a2bc55deaebd74ab9b5ccae5571ab835bbadb56d2b675aead556a2b475a0acd5666b29593ac9563ab15587ac255f2aeb571ab755b6ad756aab2d582ab5559aab5546a99549aa35506a7f53da9cd4dea6952fa96549ea4551fa8f546aa2b514a88d432a11503a7ed3ea9ed4f1a76d3969c14daa6bd34a99f4cca6453169834bda5cd2de9674aea55529a94749fa4f527292f492a48522e90d483a4151f68ef474a37d1ba8d7468a33518e8c145fa2f51728af453a27511e88b443a1fd0ee86d435a19d0be857427a11d08683f41ca0cd05282140ca04d02280f405a014ff67f93fb9fccfd27e53f19f74fae7d33e89f3cf967bb3db9ec4f4a7a13cd9e4cf127773b49d7ceae74d3a09ce4e6e72d3959c94e327153879c1cdfa6f937b9bd4dd66d93689b1cd866c135a9aacd3e69334299dccea6713349994cbe65d32798fcc6e62f313986cc1a6052fe97d4bd65e72f1976cba65cf2e5970cb765b72d896a4b3e5992c89614b0257b2bc95dcae65692b2957caaa5512a494fca7252f294947ca32513286941ca0a50327e93ec9f24e9272936c99a4c325d92e495a4ab253929493a49524491fc8e646f23391748b645122290fc86e42d213907c82a4112048fec7d63e11e88f2477a3b11d28e647263871bc8dbc6ca35d1a98d3c68a33d19c8cc465a3231908c5c62230717e8bcc5d62e116b8b2c5722b51578a9c53e29514589fc4f626f132896c4a624b12088ec46a23311388844222030fb87bc3c61d50e4870c3721ad0d3867c3321970c9862c30617b0bb85cc2de1690ae856c2a214f0a5852428a13d09b84c425e12708e846421e10b08283f41e20e106d834c1920c105c82b41560a104d825c12208b04181d40de06d03381840b605302480fc07a03701680ac04e021007801c001ff6ff97fc3fd9fe8ff07f6bfa1fccfe57f13f85fc0fdf7edbf59faafd17e83f3df96fc87e33f09f7afb77db3ed1f66fb07d73eadf4cfa07cf3e6df34f987cbbe51f24f907c6be21f0cf857c23dfdef4f777b9bdb9ed6f677b13d85ec0f5f7ad3d65eaef567a93d31e92f477a33d09e80f3f79f3cf5e72f357983cb5e52f237913c7de3cf1b78d3c5de2cf14788bc31e0aefe77dbbe1deeef5779bbc9de0eef776bbaddc8ee276ebb5dda6ecf766bb29d90ec7762bb11d80ebe75d3ad5d66eb0757bab1d50ea3750ba81d38e9a74b3a4dd24e90746ba29d12e887433a05cfae78738b9bdcd8e687333989cc0e5b72d3961ca8e507263921c8ce44720b8f9c74e36718b8b9c5ae2c7153895c48e23710b879c32e1770b384dc20e0e706b831c14e0270037f5beedf56f937b9bd2de86f2b785bb6dd96eb3749ba0dcf6e6b731b94dc56e136f5b78db96dbb6d5b66db06d5b6a9b52da76d23685b38d976cb3645b1cd8d6c53615b06d806be35ddae4d716b7b5b1aced666b1b579ab6d576aa353da9ad4c6a53521a88d4169e34e9a72d3669ab4cda60d276903465a2cd13688b441a1ad0c685b41da02d0067fb3f59f8cf867ab3d19e6cf067733a99c8ce266fb3799bacda66cb3599aacd4669b33d996cc9663b311978cb465932c595ccab6533295948ca264fb26d930c976493239912c8664131fd8fac7b63c31c58d2c6262fb1698aec53626b131892c476233111882c3d61c30c1850c25611b08583ac1b60d306182ec14609b04581ec0e605b01d804c016002fed7ecbf05f62f9d7c0bd95ebaf557a4bcd5e5af1d784bbc5dbaecd75abac5d4aea1742b9c5cbae49722b8e5c5ae11704b7f5bf2ded6f4b795bc2dd56e0b6b5b42d916c4b605aead716b6b595aaad4569eb4e5a62d1d684b3e59cacdd666b2e5952c95646b1f58f2c6d62eb13588ac39612b08583ac19600afb57d2be55f0af45792bbd5dcaea574ab995c2ae056f2b755b8ad756a2b4d5a2acf566ab19580abb55b2ac5556aaa553aa89540a9f54eaa6952ca93546aa31514a875412a054fea7c53ba9d94eaa73538a9b54d0a6352ea95d4aaa53529294149aa49522a90d47ea3c51d28e5470a3651a28c945ca295132891444a2050fa861420a0f5072835414a06500a8013fe9fe4fea7f13f29f84fa27c93dc9ed4f5a7a13c89e24eea7653a69cc4e3a7193869c04df26e536c9b54d926b934c9a54d1a6813349994ca264131a9884c126012fe97e4be25d92ea9704b725b12d29654b0a5812bc95a4aca5592a494d4a4251d28a94049fa4f527693949ba4d9266931497a4b925892a494a4a124c925491248123e91d48d245522290e486242d21290247da3e51ee8f6479a3c91de8ec47323911c08db46b23451988c846223011768b845922c515c8ab454229514289d44da26112a88f446222d114888442a2090fc87a43c21d50e6872438a1b90d4869433a1990c886242f21750b88564282139098849424211508884242020fd07482e413208103c81b40d206502880e40320150087fe3fa9fc4fde7ed3f39f80fb27d23e89f34f907c33e01ef8f787ba3dc9ee0f687af3d71eb0f567a83d29e90f4479e3ce9e60f2e7963c99e40f1a7873c01df0eec7703b49d9cec675d3ab9d50e9e74e3a51d24e8a74139f1cdce5e7283909c80e3c71a38c9c5ce267123881c34e1270437f9be8dec6f13779bb0dce6e136f9b74db46d736b1b4cda06ca3619b04d806bb35d1ae0d6a6b03579aa8d506a43519a84d3c69d34d1a64d2a6913481a34d1868b3451a24d1068434099f0cee66f33719a4cce66332f1974cb865932a993cc9864b3249910c7e63d31e18e8c6c63331818acc4c62330f1874c3861a30a1848c1e60d3049820c0a6043019800bf65f62f897b8bd25e72f29788bc25e02ef1768bac5d32e89734b925c02db96ccb5e5aa2d31688b345972c91640b1a5882c39604afe57d2bd15d8ae45712b795acad25682b31588abe55a2ab1544a9e54b2a31508a7a53b29b94d8a6652f29594a4a4c521290147ca3a51a28a144ca1c50a2841414a004ff27d93e89ec4f227793b89da4ec275139c9c84e126f13689b04d426993489a04cc26513189884c125d92dc96c4b325912c495e4ad254929093e499249924492048d245921890047b23a91d08e247023711b08d646a23391908be4582289138896449223110487c43d21d10e086a43321890bc85a42b21490a084e42520e905c82c41320910388184092030ffc7f83fb1fb0fbc7da3ec1f38f8c7c23dd1ed0f547a03ce1e58f287923c71e28f0c7803bd1de0ee876e3b21d60ea87523a71d18e7c73a39c1cc8e6072e3941c80e2470437f1bf0dec6f23781bb8dd46e83731b90dc46e036c1b38d906ba35b1ad0d5869c34a1a48d1467e33b19a0cb06543291940c9c64832018f8c6463031718a8c486223101878c3861830517e8bdc5e82f21788bc05de2ed1758ba85d22e81720b7c5b42d916a8b505a42d01678b385982ca1620af45742b51598ac455e2ab1538a8853a29814a8a505242911480a3851428114009fc4f827b13d09d84e226c13489984c225e12d09604ac254128093449824912208f847a23c11d08dc46823211708b4452226111088444021d10d085c42821010688304142040ff07f43f81fa0fc87d03e61f00f6879c3ca1e10ee075c3a41cd0e487143821bc0dc86cc3601ae0d686b03521a50d206883421a00ce866832e1940c806303141870c205f82f617a0bc05dc2ec1740b885b82d41660b205842be15b0ac05542a014e0a6852428814009f84f427413609884b8258129094049023e117088042821010508203f81ea0f107783b41ce0e006c834819e0cc065832818a0bf05b82d81640ad05402981480a2050828013809704b0250126090046823011408604282000fe07e03d81e00ea07203701ac0d406803101700b605a02c015c0a4051027012c08a03e01e00ec06e03101800b8056026012808003c01a00c805c028013008803c0160060028010006000

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (13*i)) &&& 8191

private def guardWordData : ℕ := 0x178a1a135bed6f5f687d9df667d95f64d6f35bb0e1e746dd13742b5bf5b7b5bb5b6ca9b2a5ca935b5d6d2d65b5909a6b58c9a47d609a2d6c5f557d509a17d4df52d6c2d60b57ed5eb57499f7d39f4e00a5f4d143865461118437d31f4b267402900a40c86109841d6bc3d003df5ae266c3d0b56f740dcfed59d6b05372658029265467b0f7802a265002d00b6d58b55d8ae1e187d50aac06bb55803200c802600b403400a417cd6af5aab55402f00c802d00b402d00b802e00a88ab00bb5a9b55329dd6a35a71e186d700a5f4200b002c264402d0a0802d00b442d264002d00a43ad00a40297b0803200d003200bc032263c9151365f4110b2d527d02d517cfad507cf5f3c263729c219273d7cec02913c04327ceb73edcf75a5dcf35a4d68f5a2d6875a060f183aca6e738b534afe2bfb2999cda7359cd2732ca62730d67272d9cb32969cbe72ed66ed479ca272791326d9d6698349c958339c93293ca47591d667598d65f595d6504402286d44d64ed431ee1f2db50ad41b50359200f672360c4a18d6449be60c373bd642cb39c82d3eb4f497a00b4026d63df27d631f247c8f28fca39f217c8671d7c81f1f7c7ad37d629f1d7c5c3ed0e1c02ad62358760b67099c6b28cdceb28b7c5ad32d616d2fca1e713ca28966ca109667c4802a00a80297c4402a00a802a00c802a00a802a00b002a00ab288ca1cb3860977399c4d825dce35837c2ad2ab4a4ad37c1ca2b7c275827c21f079c3e70ed605f0528ad08d9c3a70ddce37379c27281b47a7082561f012572d220f42d21b482d1f2559819c9ff27db476d1c7bfad19b462d17b459818605c2d70b5c7911e4402f0aad816605357f7bedefa0988028d5f802b00af57dd5edef9d5df576d5d7571b44b573d5cb571d5c356fdcdb735c9ead0dd5af56a2510948d5a49452510af9b42b568d59f566d595ef47bced02d592cffd58f734dccf275dccb731c9d3730dcbf560d57f55db3df55bd566cf4b3cecf2d563557d557554b3b5ee67b95e5f797b553d54b5519bf7550d53f54ed53754cb3af54bb3ab270b3a6ce7b396ce4b38f549d523547d51b545c9b980c602f5437b58a2b28aecd6dcb980a602726cc9ab2687b41ecfb326cd4d507540d4fecd3b34ecd2b3401c610eecceb336cccb32eccad4fb265dcb5ec79ba3264c98c2b0119ecc6b31c029d4f26e360017ffd4ee6df9b7b261c98325f9b6f72c9b5f25dc9717e7dcaf72ab30acc1c952cc0dca7535d4d2cb9d4c75305f8d7e3d4bb52d9b2e6ca9b26cb25f897e126dc9b7c94f2525f8324f9b1b24ec937727dc99eb1b2bacacd4af52ad4a3725c92a6c5d4966bf9af97ce9af57cc5f217c65f135245f097c1c910b01dc917bf9acf2415ef26afb26f5235e297b6d483240c8f46847a5d7b59aae6a89a9723ddc7f23fdc8f22e72f5cbd04dec9572f6c9417f323dc8f1e915e2b722dc87236dc6b51b7a2f720d46b518c8d322fdc6b71e9a7f233c8bf232dc76c8bb2280297a1ec897a1979bb219e85dc700340f42c850f432305e6322ddc6b22bc75178fb1fac78231ec7679f7513b1d5f8fd44ec74d44b22a1a0c68300a5c2fdc6d78d5e3178b5e28684231402d009ac7300a802a1b1402d039f2285e1b50ed43c8c41d948c305b5e77dc697855e07223c89977fc89177d5df32235def2205dbb21bc87f50dc87b50cd43350b0012c6bdc640045da0004c853214d42b718dc5f716c86b217c84f21299fe67e99f667c99e244c99eec6299ea679797de5ed423506d413502b14de5b79634fdd3ef4fac83f20d795720bdc5720ab14e6762c3e6752c3f4f6d3d74f400a74f3c827208c81f206d3c888c222c88ac817204b144b0fc80f202d3c486d21b486db13ac4dc80720021f487cb132c4b7921e497921e475d5d7565d5175399bf712d3bac4902b07cc21cc02600b486dc7f97525d4574ec7f31fac7df1f5c7d1e43c7c5e4278f31f3c7cb4e9b11ac4112a6c45b1134e800a402b00a402900a5e3cdc471f0d39c3755d0c06204a9e3778e8af95d08b3828897405d0173f5cfd73e998cc4c313173d5cf26625cec9e927a420b17b8265b0fde3500a802a00a802a00a8156d39973799831edc7b265c997972d5c957245c8d4f75c85720c7a71e8c79e657995b1e69956c3678ade2ab0eec35c796c347896c39b0e34e5b0dc86717a486600c0865056002f10357155c4d7125c45710993970f5c389f85c2a64d5c249b2218420d788c85f00981587888058270c026176803800bc02f00bc02f00bd7075c0485dc792c2f2161e1fb0b6c2bc78e648991f4e221534e1d382c28b09ac25d37d7015bd57005bf56f75bd71de5bd31ddc76e63f98fb1dcb05c851b072c1ab066636c75d6f0dc3b70fc7502d9b055e0e0099e0c782c84dc75f1d6c74e63298c56e75b871cbc746c1498b71cfdc371cd5b6e627c7256d45b5ddf477cf4d7d35b4d5b03ac0d77b5decd35262003dddea14107e113371c4c70f1c2d34f1bfc705bf4c702c0698716ceb0156cb5b2b1bec6f770b35ff1bcb00f1bac6e74cf984260fc6d96bc5aee60c5adf1b45ad56b4dc2b4ccb0031b2c6c6607c6c31af9813709dc23707afeebfaafe5ddb6d5f4c77765dd8775ddd6afe2bf708c56ad5ab16ab5aa82c42c3f1aec6b74c3afd0376204080f203880d5aa71abc6aa5fadc1b4c1dc165f5d2fb4bfd2fabe40098026009abe6afb4026d2f569d97cb1a35a6370497be5ee97b7703c685695dc04802200068477187ff1ff87fd1feebe55a51dc4770ddc277077020450114045002a04534bb979d6939798b161fe9dbf2c581271fe4127af8c127dc0719d5a49dbd9791dbcc672be2af85dbbaf82bdfc66f199dc036ffdbfb6fdaf3b195dbf36fbdbeb6f9dbe2bcdaf4c0b702debd2af46bd0af3ebce97325c559ed67bc64567959e25c959dd67659c1675af325c597125c359bd66d96f966b96f65bc59a966896e65b896d966502d41d996d65b459925b300a802800ac3840e0c06296c65b05955652594564f593a5ad593564c591f18ac6265a5592d64adbdf18b1f65d9196ac5fd1f60030af187d700b00302d00030009802900c003000c36f6dbd7187d2b87cdd2c87cdaf06bbaaecebb258f163bd2b963958e163858dd634d2b6badaeb317ed2b1d7c75df4a5d2aeb9fd2a9d7875df4a9d29b4a5d2934a2d28eba4ae7f4a2d2874a0d27f49ed27749cd26f49ad266ba2d261d6b75aaba1ae8002fa5beb9fd25c206d25b494d24f16bc5ab492dbd3490d235d62758ab97ae5ab95d23eb91d23348bd22b489d223487c59962f96676f36834b0fdbc9d58755eb80d21ab7dc597164adef163dbc5d54732023108c5d5308c76f0dbbf160c57f15ed20f15ddbbab7aade2b76add747fd1f4026009a590589eb6fad836ecdbb747bd1eab6bd1e6b66ad96b64ad8b478ad81620588b6ec5885620c56b476dbaf475ad7b474dbab472d1c346fd1b561b1e107847504a0600a0028ad5c78496065801dd4a1695ff46c00a0a162862b5695f561a95f3156c552b555865d3d95edd3c74ef6e995e25785862577585b152d1a7150c53a575c53714cdba314a95be56ec527147c51560b7495d2974a1d270b6560a1de03751ddc02800a002600b31424807140c4fb139c4f2b49d19f466db99d211dc076f1db95f8959313b95a713a57eb13957e256457d746357cd5f2db955ef95795ec957655c577f462955f131575f12f574a55057455cf573254edb895ca57249afdb8654c32255c657155c4db83460c49f126d17f45e1d2b45dace84cf5703124d17312356fe54094fcb1456f55921d0470b00d00341d0073f2e7cb9fc4895bc94f76dfd16c026009833f73e873d73e5cf8c4876dedb71cf3accf459abc07320e1eb32acc4733c48252d273652c3c00f0094af11facbc02a00a872e2c3dcf0c47b45726c95ac94a55abdb6d5aa56a25265683118566b6da565251d564dce573903a31c882531c85ce7acb1ce600a2b2bc45651a946558155c158055ff11055d9575c43b6d9c435cd9ab46ad155a1cd8ac9f454ac9802adb6710a94125085582504557e503c4234522716b22c41e502c4195595561cc97325cccac86b2100f9ccbd14470500b7450732b6d8555555329bf104c40f102d138a4bc40554ec4030ff5535549c3e70fec3f30fbd135bbd730dbbc27189c6c3eab187309cc18d2dfb2db5d54254fb0f793ae4ee54c953154c36d6db576d454b744bd12b449d1206ec54a552793a1526db4dcb600a402600b402d009f0f32775521547151bc3cb0ee546b0f0ac246e41b91cb2938eb0700b402d1b8c0e300a70ecc3ad516000b0e9544800247755102bf30e2c39f0e5543a4e0937f0e4ac19caa72a550d72a06df542d50ac36f0e053db0ded104f415405ca353fa4da53d14f153b94ec53854ea53a2b0253764d093394e4c3554dc53670d1ac02affd101c96725743dabeeafaabe54d7abe2af7abdb43cd0eb438d0deaf37225c88721dc86c3414d6db3ca0628194d5535002900a4030abc803472094d0c33f436531b0ccc32f0ca53154c4530f0c971f5c77abaeaea71f1c7baba1c7aab9dc7871dcac0280b0c892c14bec3114bb929e4ab929d4b952d94b0c2f14abc2eb0b9db386a5927e49e3c04028ab8f43400a003452a0bc452994a25290bc3528f4332aacaab00e30b764d54a1db31499525e496c2d9492523cafdc2ccf952bf148151fd480c2c70b0c2b850d1435c677198034719648f923b6ca7ec9fb21a546940fd4693ab745101440029db24f052d776c851f147b92330ab51be488477546992124825185458518248091feada5170ad000389b2516c9e95115451c29e476db1f0a5db19c5cab5f4301a1342fdb16ad81a28034166544550f5444510943d50f36c350da467c28128d50cb09e50bd42a5056462917f09cc26941c506f097c257099ab4b42c916a459ab470974582456503940b91453fc9139404c249403912d400db0b09191264474ffe4404fe708eab393f34fc53f04fbe43a4fad3e04f753e9db053e64f953d84f293d790d13714f4802a4f453d0ab2f42a4f15399d09f08ac21dc42154242c4f0642a90a7087daff089dafb07e6ee1bb8ab09bb804daac51957087c21a428909d3bdd08f422d085c3c198866200a402900a402970ed399d077084c1ff6b8daf641fc20f07fc20b6bcaafaabd00a6abc70e1c374eb6ab9dae9c3600c2ab80844211c2013aac1f76b8c1ed3a1c166ab11936aaaaaa7418d066f05193064c00a5c2faaa1c2ed062aa78a4f6b94e7d39ec1e939bd05341519186451911c2805b539a4e64550190c02d009aaa600a802a00b43890e236b84e5d393c1d30774e470754e3d38ec1d138bc1c537ec1b3070d04f06fd04b412aa7f41100276b74de0009c194009c197410dadb6b5dad306bc1a7064c18e3fe8ff63fc8fee3f68fea3f9aa523f88fddc0f703936f8fcf05c4d9f6b2dacf0590856a917025c08009860c701705cc16f0588fba3ed4d7a3e98f991a5c15534d4d2b6b04d1000b002d342c1413414afd3404cf704ec13704cd02f0496fd304bc12a3d8dab8d7fc1223d58f4f0464ca13234c8a3ce4c87044d02840e1209beb6fa931bc10b0414c66a798f363cbd021be46f8aa798f1e3bf8f163c38f063bf4c593154c52a76d0163bb8ee89be00074048eda3b94c493108ed9311d00c25e17405cf8ede3b6483f03edaab03d6f6aa6da9b53096f67401a9cea7200ab6aac0ea3a98eb9300c0e12fd4bf1bcd6f35bcf0b740df6f39bc5cffe3a94be70378e933fe2b43035a9ba3a2c0d23a04bcb6a94bb12ea29bf031c0c302fcff4ad3c0b92e3c0b702c4b852ddc09b02bc0a7028cff1bbd6f05bbc27189c6c09ea656f01bbf87321cbdaa12d64b4b0248e3e3924b092c04b07022c08701f6ed05a16ecdbb20c46a60167c2901549a948e3638cda9e1cb101e1cb167459c166e937100402910076a6483cb5dda952bd4af238a8e1d2a38e1129e4a8929b4a5112c4a692994a6237f32b92958df92974a5928c4a2d2884a15284a9752834a0b01b8dd928049f927849df3fa49cd2752d2926f26db0182853017cfe5ba000a23706e7c3ee498525d2d292534965256494f016494124f491aa4fc05636f48f923b48eb01348e30126e39b8d00b1b8c6e2b01148d923348cb00ec033010a912a43a909b82c03e3620e161cba8fea3ba8f8402a8f455e157440148a23608d7f00b8d7235d6dfaa376dec5570e2038800b802f488a35b8d6a359cfbb007153db7a6de1b776dd23588d5922148633ef6659b73099454f8d5b0058d51211cfb9218c00d216c00920e483520c8d270008d39209cfb76a4da8d20748191ff47f91fcbfe51fd6dbaffbbfeaa298cf5fb204241a6a8a2a27a898536a89451014d6a2514745328cf2a228cecad347ed1f947df3e529a91f647d233747cd1f247c91f18cd4f193c673e48cd233347b11ea28951e8bfdcc8c479632f47751dc476d1d8bfd51d500251d147411cf473aff3bfc51c647111cc04323288c9b3e3a86dfb2043232200a0514144aa1aa86451000a0029bfc11c33e691c247051bd46f36a246d8b2231d51b446cd1b046bd1ac469e3194694f8d0064019005c019005c017a84c017a84a315bfb2feb8c484f8cf7f3de005db58005c01713f04fc6d5c4d5a83f3dc466919a8c46feaa83a310da876a0005efe9da7f69e005ea06a812a0313d2a01005c027009e9fea7f69fc00669fccf54ad92b663086d24019bf9c019005d1968c1efe66d1afe5a7ef3d4a7df3d3cf48019005e3068c16fe48c11b41a7a6fe3bf8a9e86d133cfcf38019005c46c6d0b3cca7bc019005efe1bf80019005efdfbf7afdd2734019005c017462917c005c019a7929e06cedb35a78c0196ce69e200a0019a784017a78118146140194611b354609181bf6d18045fafd545f6fd8cf1efd700673c53bf0f00bf58f013c04017bf54dd545f117b005c019a76d17545cd17100a916ebf4c10c00669daa7669d800a0019a75da7a3bf0019bf4916c45ac019a75916945a0019005d167005efd1a752fd0bf3c0174596fcd45929d30fc01cf8bac02800a402f0064019005d163bf1d15ebf32fcbcef33bb005db266c88231cee80178b8a2d2bf2001700b04cd13300f9009efc7da72fc58b822df8b7915ada6b69826d76996c869caa725917132a9c8a71c02900a5158455f69730c51262a2afc1befafc0da5a9c3a70afbf00669c0a705b1c0066fbe8b622d60065151bef514d453c0192d28017005c017a6f1b0aa6ee9b9005e9b706629b3a6ca9b1a6c0017005d14aa6b91498b322cb6c351348b262c845100176c29138450514044f62c38b04017a69afba44e22bf005d137bee513544c0017a68512f2fa6fb8bedefb626d112c0064019005c019005c019005db04cecf3b6cec8019005db03a66c4a912a73b500641b8bece2af8ad4019005e999ced22b300662b1cece2afbeb8019005f3b2bebefaebeb4019005d11fbeb1afb6b900eb03ae99705980170064017447afaabeadafa0064017a6569940064017128c4a2005c48c123048c123001900bc017446c017445d11600676958aa5115444c0190066fa7444510d005d10c8a9d1024420017441c0192a289b526de98f43fc02600a802a632a2a48a8d0fabe940178a8a2a18a83694005c02800a1aef1241aee005c02a00a81b800a8253005efa343dc019005d0f6be850f1be7ef9ebe72f9bceb33aea62b3ad6badaeaa62c0198a610e443b8019438b692006401743900190064019006401700640170064017a615adb006401700bdada6b6401700b76918a46f99006401700640176b5af98435228d8a336906b4b3a9005dad16b41acf00a4029a5f697e005dace0064017be5e28b005ef96ce9f3a8005ef95a5ee97aa5e6978a5d801900040010004001432d0cd0004001ce95ac96b22f93432c001a5c627ebe440014326f90432296c0064017a5aa9680064017da3c017a5941d402be964ce8f3a207500afce8445e00d09b02c3c9b000d00260ee402800d002600a4026ce810c4430d0c2005c017da3a275005e95fbe2c0176afc017da390bd89ca274005e27342e10b789c8f0042c801700d1a389e8801700a8029114402ca57804b00d0150005e27126c802a00a802a6af9abe668739ca57401742c295b291ca4727150afda310ad42b2f89da2b689da22956a5569540064017ce6b398ce58019ce54017428109f426c0190066f83a539ab36ac9ab1be04017898c027009c43410d001742490914240019da14019005e262da1108d898694a00b443310cd08c4221085bded084420908141f625a006401703073920064017030a944a50c02d6ab694241e8efc006401741e0d7141df3912896f79da0c017005ef7741c906f41b2f75006506941940178941062005e24f416368241490514139049da0104b41180190064017bda293ebdc2f6ea4eef6c40cd03a40e5038291af6abdada996a60a6d005da9700a401900a6f6840cd03088ea23840a902840a5a9488da235d9fa1cb005e234100c140100a93710040171001022408622f88b9018405d0154048019d9f767c0066930a4bc017a4ba92da4b338b9e28017bd78017d9e6f5d8898017ce2692bd9db675005f3880fdb674bd70017d9ce220bd6c0198877671bd5a2180066f54bd4af50884f670bd3af4d3f4b66ebd31a77bd2c019a4a002b00a4130005ca47291c019ce1766d009c02b88480173fb6f49bd20019bd1ef46005da7b0dbc01900a802b005c02b00af384005c02800ac02b00a0a8a005cfe73f9801900a0028005c02b00b802f00ac02a00aef453f800173f70fdb3f60fd78834fd3bcf220cbd02f3e69d5a7469cef3da49292469c9a71bcf0afd881a20b8829a6dd9b2206bcd1a68a48620400b402d0f600173f0af333ef6f313ec0fafbcb8fa8a47af2cbcac0193e92f296981a5f697a1f487cef270d2834a6975a5c696da5abc98f9b3e64f983e5e1f03e44f94bc94f9387b4f8f3e2cf85bc88f8ad9a7668d99b6640064017cdf737ccdef37acde7378a45a9140ee8019005c231cdde9112b31a54694e1e9006401708c6910a43e1e6007b66287961e3d984019005e1e03de4f773dd8f75877af1ba43290a6934372d98037200bc3b300bc3b200bc388006690b3dbcf6bbc66f18876a1d9bc5ef166929a4787633750cfc33f0cfe90769269060ea8019005c010003ef143d90a8a2dbcf638758f603d7c9af3a8cad13d78f5d2850a1400a002700bc0280e943a100a00af009c02f0e900ae02ac0ab3d54f523d44f503d38f4b26d4f4a26dcad1a4149b200d00176908019005ef13d978f48006401700640173cf0f39bc34f38bc38f36cdc9a3e68f690168f0f34bc34f333cc21d13cbcd8700640173cb4f273c98a62cdb6f08bc249b23c84f203c7cf1e3c6ef073c3cf0d3c2cf073c1b65abc10019bc0b658006736bbc07657bc00019005da31a3e5a30a3e336a0064017281cbb500661c7d95b654d94eefe005eefdd94b651d941a2c005da2ba3d7367cd943780ddc0170ddeefc00661c687161c4005e8f40dca8f20dcb364005c1bb06ee8f300a402968a4ee13b80017cd8e1c23b7e1c3005e1c1d93e1bf86f61b9317b64e86e21b63b7336286d21b286c21af86b8eda6889a21a3a7361d93764c00668e8a39c029a39a8e5075401900a68e4a38eef9bbe28e2a3840176881a1f6879a1da3828df005ced22d28ed00d84ecf869764b3b2cec43b228dd3b18ec60064ec23af8ebb3acceba3ac6ef7bbd8eb53adc1b8bbd6ef40768eb607568d9a35c3570d5735f3abaef1bbc0019cd7aeef866cea4cd749d7275c9d7275e19838861953a880193a42194864ce99006735c2780e943a48e8a00661910064e893a20e8739fcba0bbace863a14a0e8634e7b862f64739ead888625a13862185261473590d1da120d18054014f358cabb6472824e79a3289f539dc019005ce7639d4e74861a187b61c060018034400a00288616ee927f49fb27dc00d39c0e6fcd5aee4bb9eee627a09e72796ee327889e339ba1838608e6d39b1a0f6838341a31017e0d00029a30c00c85f400c85f00140050014d914e57cd4a8c0a2d9a0b85e217785da8b6bb76edbbb6a169a2eb3500cbc32e029402a00a68b9a2e28b800528b7cd3e8b6d908e5400509c6394a17585d334ed907640bb628b385ce16bbb3aed7005216ba2c7347cd18029a2c1a00a2ba8aaa2a28a7a2980140c7f63f3938e4d39299fc67fb33909ab342cd0426a08142050934014005616b3920014bb4eecebb4b3400052ed0a288014a27a89da26289c67cd9f2043c014a26e89a67c6899a260014a25f63dbb3c02800b402900502c4d8f0e3accfb33f67c19ef67b8014a24e892bb38e39d8eeec9bb1ce310052ec53274e2e0050014a22ce2b38b4e2b38a410cbb1001400a333ba22688a005333a38a2ec2bb0c014a224aab627eec2005215b3898014a220e2538921580050e230056ec10056886bb02ebf0054e1fbaf4e1da2142fb08be15100a003100a4014a213333a20f332ccbe14b382e14d3812ebb385aebad8e99d767599d567519d36748014674732b0b8c2e30b8c2ea0ba42e300502e3ccaa14b3856149384eeb4bae2eb785199ce67359cbd8e6eb5a1ee87a00a02e400c0030005003000a002900b002ca1e4030080c0c4382e144382b638381a13e38221413810e03d8daeafbace873d8deeb2a1c6eb03807635babaead84e0dfe84dcdfb37e8df90053634005001584cf63384c8df6a1a42d100b42d137d4df037b6ea537b0dea37a40140054de1ba78dd6ba8eea2cc90015a18e85f005408f377cddea16c01583fe113ba7c01500982c3a1642ac00b2e9ed8c8dd5ba7212284849b0374b62ed8c362f84819b566d2e9b66ce855a152853a148dd0373f62d281cdcc3736e97d8b2e92ba5ae95a13684c00519aba12684b0052e92846a1190050dc5ba44dc1370c0142c88dbf005611226c802a00a802a66899a26687321a11801536f684428f4a3d2888baed8acdbb36eae9036c4db136acdab36b999a36b49cd0046e8d8437627842e10984149ddd89a1048408bb5cc7e10083fa0fc83ee0fa369c01400500143690da383ae0f183bb31a83a60e8cc7331ba0dc0d40a582950a50293005029283acda1cc62e8bba2ae890050d95ba1c014662d98c0052832cc5f31600c402e00c4138364cd94a0d2833000c2820a08205043c01400c68323648d920050d8ea0c49c627180142a289b526de830363002d662402a00aa0e28384d86ba1401583820df837b625005402800a198809d9987005402a00a80e800a825a0056e833604d80b9f2e8135f60ddd88e0dc35ea82b35e4a06660197f09ba82909b0095a098a242890c6eb9ff312836a0d9b9fa0d835dcd6f8350d6e35b4d693598d65d884d6235760cbb9dc014354ee750050d52023cd513542e73005281fb9c681ea076e70a07001565c196fa06d96e65b681a0054d4f0050d4e0558d4cd876e6f35220c500520c49e70d41350801426cae6d34ecd3a0050d2e34d001434c4014b9ac0060050d2e0050d2b0056e6734aae662d4f61b2c88d2182f80140052e640052e60a04f301cc2a810005023ecc24166054f304cc23306cc1001482e20b70050014cc0e0b682d401482d0014343c0143434d0a82a8014cc04a27b96ae59b960014341a0aa3408d000050cfe0014cfb000a0a508b0cfa001422a08ac002828ae5333e4cf4cbfca27b946e5000532feb93e0992898014824ee49b92c01433aee3fd8536139ffa7fd9ff27fb9feb2fc07249b626c89b2b92401433a4ce8005001400532fad8472f9b91ae453378cdd0050cdad840cd5334c014b904cd18214ccf0050cbd8212083331c014cbd49e03308cc032e0014820001432dccac32cee4081e00140016e3e0050ca80056e3c327cc9cb8e8c9b3254014005207100520703234c920050c9164c6e38b8df60d81b8a6d00541f864b992d9fa01f700b8015b8d8c8b3228014d83001431f6e3331d0c7131b6e302bf401900640190064014b8b80190052e2dcbbf2f2006401400ab2f1005001706eb2f0649c1e400500179f8c014005c014cbbae2cb8ac0e86495924648d92203a00280778083cbb605e006401403a2e2ab8a6e28b89f2ecb896e24b88ee22b887606d817604d80d91d6472e20d80b2eb0050015646d91a64659189f5c1d20050015b87c01400640190066053813c0199f4ee1eb87401900667d2b872e1bb86ae190064019006604a311ee17006401400640190064019d800019d7fe7cd811f5fe8118014005f2eacba590bcba32e76418014005c02600be7c76410014005f5fc0064017810c0140050c3e0066e13006604028880190064019d7eb5f9d7e2e109efa7c19f032e206d32e1cb832dfcb781aa00675f730c401730c4c2fb83801430980140064014005001580ce03680d6034d7d4019005001563e98f9cb732db00640140054c243088015cb68c2130858d70056033307cc1f3074c1c00667b526c09d4006603280c4c18006602b80c202f304c01963ce02d80b018b00658f663d58f402b8019b81cc0e0054c0bb814c0a005c0173014017d7cf5f23008017cb618ed63b18eb63aa7ae9eb40140054c002fff5f1b810bfd00500172fa75f0b80a02200e27a69ea18e5808402c63918e305c80192fc4bef2fb8a22b7fc0176384ade2af4175005f5ef2facbeab7eedfa005cbe8636adf905b67a1635d8d600ac02f00640149e82df8b7dedf22f74bdc2f5e01a8064018002800bd7ba017805c018002800b2ed0bc82f18bc1b7d0018005adf22ed0baf00640148048ba700640142e90b9e2e74b9b2e64b962e500198020b922e440192e38b88800cb842e04019005c01500640170054019005c0152de4019005c015d7b40140054b74d7b35eb617d85e9d5002a00a807501d007301c802b00ac0290054b707fe1ffa00572d563058c09e4414800575e9d7a00159e3e78e005278d9e3278b9e28014cb50014b7a75e57fc0014b7a32d29e275e200535e1cb44141b79c014d7835dfb799fe87f9c015d776de17f8addf0056dddb76dfddd772dd9b760b03d76add7626add6005678600ac02904c00142ce0b3800572ced76403100adfdc0051fd57f69fd962a35d87f56dd17f518a39e1002600980920050b43b740b3c2be0b37b736dcc0056dc9b72001462800c6005402600a80140098026cb30014009802800a00262cc00142cbcb2d005402800a0014009802600a8032009802eb71c0142c9edc62c4cb122c30b0b2c20b052c11fc4b6eedbf7f0edbe62598956252dbc9dfe77f624d892b6ecafdb6df5d60054aed005277c7efdfc00050aeb00500157ef401400572cbb6d5fbc0050015b6d00142b99fb82b96db3b6c98876229fb7621adb0622588803c80f42b88ae12b81fb67ed9fb52b79fb42b4f5d403bc0ee62100d6cb2b5d37ec6dafb6b4a2fd749fb07ebf5d1d7435cf0050015cb232c5cb0c01400572c19dbcacc7eb187f61f8014005408fb6a6da8d734014d730015023e76d9db00117ea75cc7ea1fa6d72c0140054ac1b689fa1b686da0b67dfa061ddf9f61db2bf9d9c0b302cc0b361d676602e40140054008001ed9d2ae0a8a7e74ab42aa8ab12ac09af2abca142978a412ab4a1400a00b102c003100b802800a00af02b80ab00c402e02b40ab2a90aa02a76d9b00500152a68a972a54a94b665f9a2a4e7649d8b5c9028986d028802e00b80a1028f2bd00b80149d8ca922a40a8f2a30a8a2a10a142a249af290676100c09b261b00152a20a87005001500500152a04a7eb64ca7db650a7bcaf1868619e75c6198a79b64ca7829cdf9529c8a710050a690054a632988a61cadc9b2b636d8e2968a592960a572952d8c28f0a3a28e0a3428a8014005c01500500170054014005c0152884014005c015d714019005ca1cd7135c3617d85e9d5007500a802a01d007301c802900ac02b005ca127e11f86005f2b3617185b9d4806c2839f832831f7fd700a0ab621f7d6161f7c6149851cac0065615c0640150053cabf2aed700a0928149f527d49f527ab2ad00bc02f00bc02f2718a0128009ff7dedf7ab61c060017c05e00a802a7de2d8627f49fb27dc00227b89edcaaed81b612d8327a09e72796d80278c9e227709db276ad7eb5f584e7dca749012404701200299d200292749f6f27275bf2740012

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (14*i)) &&& 16383

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 16383) ||| (unpackChildren k (bits >>> 14) <<< 20)

private def growthGroup0Data : ℕ := 0xf572b9703c458ed143f6f3799a4c26264883

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (9*i)) &&& 511

private def growthGroup1Data : ℕ := 0x420228220402044408000c84200206902010320180128221001014420000280c000418040016410804a088101011022000a204400545008002880a000a2a04000450280008a10800209020002690200022

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (31*i)) &&& 2147483647

private def growthGroup2Data : ℕ := 0x2064525ab74233a498f

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (5*i)) &&& 31

private def growthGroup3Data : ℕ := 0x2c590f2c596f7a49cf4921097d6a50d6c90b009a0e26956900ca49268d6d00ca4d2819131d207300c20e26795417be0400b2930e5dcf047d0f1431cf00c9d33dc10d3dc16d00c92b00a52b00c9ab3dc1103dc17013659000b98e00be0b00a924262c7400c90d00c96d0ec60d0ec20d7cd5247b092400b99300b56d00d1ed00c26b2a109000bd6425fdee00ba0400be5000be0800ba505649ab00c9740ee9680e1c9360ba537175ee0e990b0ee90b00c22d00a50f7c6e882c3dcf00a5af22aa6f23be7225ae7200b90400b93025a1b400b26400d1302be5b3564a7200be4f00d18d00b88f00c28f00d18900d1a400b9892bfa4f017d937c01927c013200d1241131935649f22819f300c99200d20d00d20900d22800c22b49212800c24e13bdee2409cf165de81665cb1cf9eb56497256497300c9cf00c9ee56491256491300b4940098940095920098887bd60400ba0810a07400d1c400ca0800d21400ca0b2d45d0411d7000f57022d5d00e49f01115700c4170411d130eddc809d1cb0edde809d1eb3579a900c22900ca9224a1c900b88e00c24900c93200a12400a66e24868410607424821200d29223b4740ec5d32ce212291d0b00b49000c86b00c96e00c91200b50f00c08800c20b5ff113009a04411da8403da828609000a89010489000a20823d13223c1322be5d00ec20e00c8730ec20f24168900c91004fe892be5f000d20f00b60400c18e00b89000a95400d0902c917023e97326d4907abe8923de700edc6823d67009d06b00aa0818ca70189e703dc1b000aa0b00d16400d10400d1100ec6300ec65028087300d1a900c20d00d1b100b9092859910ebd5200a14b17bd5200b62b0ec64f3dc08b4921eb00b488223d5318dd531a34932d45123c05c83c05e800a9e83c02481431933dc08800b88823412d00d2892339a900d28d0c752d0171a97a052d7a01a95e510b00a492b1de8800ba2c5e247300a4680a2c88411e6e411e6f272d9226c08f3a7a3212cdee12c5ee28088d1d8e7222e27200a57300908d136c94009a8b2b008910a1cf10a1ee1115a80e49ab272d4b411d483dc1cb00b54800b54b00d08800d08b229c94229954009132110d54228d5422896800b9c800b9eed41d0f11956fd4156f16310fd40d0f07996fd4056f20150fd3f08c009e2cd3c12dd3e56e224d0e009a322b664c00b47027295200a10e00c08c00756f29d22c29d20c29d26c007574009e0d009e14009e2d009e342b662f2b660f2b666f2b664f2b662c2b666c5d6a535d66725d627200ca5100aa5400f67221dc890e7dac275e33561d2d275a7200c98e26b9b100a88c561d9100c19000c091009c8c00a92c26b88c20919300c17300e17300c07000757300bc7000bd0f2b4d2d00a09021808f00458d00e13300b48f5c156f17098f185d8f021d8f17096eb0b96e185d6eb0a92f17096f5c096f00ca9300c87216216f1b1c942139b300e1b27821ee212d9300b5e921259300b5ed21195421155400ca4e00b65026b93026b9b000b25000b54c00bd4c00b66c009d8e3d2e2e2729b03d2e6e3da070411dae20dc7329d1b2274d33274db32889332889b309b68e09b68f00b63420b9132b7d890dcd331fc9b33579b200a11426b932009d71148e122095930099c92b418d0fc19300be9300ac8c207e1300c1ac0d793300bd12275071affd6e2d015214325114325300750e00756e20527100ca91204a5000ca9000c24f280e0d280e6d00750d00756d00787000c87000988d2bf993200653201974009a3400b63200c9af00b62f20061353f5d1561d931ff2131f25931ff2531bc5d1025493270d8f06f58f00c87400b68410c67000a98f009a122c5e09357a0900b49200a491009d6e00b08e00b52f275df22731d200c91316211400c1a400c12400b48900c9b000c96900ca1400c96f00992e00b5c900c16e00adaf00c22400ca4c00aa30009de400b1e900751400a08e00751300c9b33579b000b58f2bfa3300c23353f63300ca3353f63258f672009c8e2bfa322bfa6f00be8400ca0d00ca2d00d1cd00bd0400a5f100a5f000c28400d1b400c10449226f00c9e9280d0f7581b400ca1200ca321ad87400c98d1ca1891ad92400c98900c92d00b12d00c2301665311a29b158b13158adb100a52f1ead12009a6912011214320f00a1691a8db2152a0f152a2f00ae8414322f00d26400c98f00c18f00a58f00bc9314f5e400d21108cd681e65a900be09198da900c92f0099e400d23015c56d1e49e400c22f00ad2d00c21300d19300d1d400e1b3711e8d1e29b310c63000c93100c93000c9f200c9b400ca301091b22bf98f00d1f300a1281dfe532b7e4d1df5d300a08f014a0f014a2f00bc683d2d6f00b1f000a1e800bd84009893403e11275e11580d0e26bc9300ae3419b07419b1741db10b00d22e2b7e322b7e3300d17100ad1400c07100be5300a86800c19200a51314311300c2531d7e5014326e00b47100ad2e0099282b413300d1b30099a82891b300bda400be1200ac6828595100c1d000bdd000ad0d00ad0900b10d1d1e1300c26f49226900c1a81b9d3400c91400c93449206800ca0f4921e81d0d9400c86900c9ed564a1300c92800d1e400c1c82c3c8f00a90927347300a88f27508f143a901cda132b01a92b026900b1090e3d9400a48f00c08f2b7e1300b13014c47300d08f00c9a900b1282b010900c18400c1e400c9b200ad68403e2f403df1561d101245b300d1b0009a0800adf000999100ac8f00999228517300988f0099091c5d7100d28400b9142c8db200c10f00d18400c1722d027119e492272e4e1c35b328089227a59300b09300b0942b40931c1d332b00922aad93187d6e27592e00b52e00c1532719532b7c8d4921a81bf56e411e681a45931be99300be481be12d00b5091bd9a900b50d1bd08911d5ac1a4a901ba68f009e8400bd091bba9000c94f1bae8f081a8e00c950009d0400c15000751200c99400988c2bf9f0283d6e00ae2e270d6e26bdd10091ac1b79b32b448c2b45332b449300be3000bd51009d51009c9100c933009da9275d71009d8d009d2d28092d00bd2c009d2f009c9300a9a900ae6900ae6d03607307647314907310be0f00d13310b9f000c12d00a9cd403db100bdf400bc6f00a11000c2122c5d320c35e91759ed0c3609175a0d1ae132009a89035db20079522b7db22c5db200b12f0099e9009a0900c13100c1f300ad9426dc7300ca3400bd7100c17100bd2826d87000ac702aad923d2d720098722c5c8900c1b04921f24921722735af00ad3000bd3000d0712b41f32b7df300c10d00a1a900a07127d1f32b7d8d00c11200bd4f00c14f00c24800d17400d09300bd3327a58d00c1b300993000bde800ad0e1a1c8e2b7c8900c08e00b48e28189300a0743579e927aded00be1426d9b1271a5300c08900c08d00d1ab19d9113dc1c8411d0e00b51000988e00d16900c2723dc10f275872403d6800459300bd9200b4913dc10e00d12800d1c803b59214324f15c5e92b7c6d15c5ed03b59100ad8d00be290ec55300bd932b7c6900bc6900b55215bd0b196d6800c28b17f90b19616800b99400992d00d12f00991400d10970cd0b70c96800a46f4e992d00a15200a472aaae8900a09400ba2a00b5d43bf148291d4b00b97200a48900a88911e0694e609300458900c1d4357a6e357a6f27ad5200a13418ee51009a7126c06f27366f4e363200a10f00ad1218d1ee00c12f14c5ee27e46b18ba72155a72007c6b00a53314b47400d21200a5a800a92b00a9ab00b1343da0680c61cf0c61ee183d69070d6d27ad8d2b7dcd00b53400c1ae00c06d00c1ee2b7dc92b7de9186474186194007d1200bd34185194184994184da900bde91845a900bdc92b7ded00b68900a0702c3daf7019ee270dae10d5530ff153009a1327356f00991200a12f26d6721809f1009a7200987000459400b53300d19400c114009934008d3300d26e0ad11317dd73411e0810213310f61217cd1326c10f120d7300d24b10213200d28b00ad3200b95317ae5100c13217a65100c1b22c5d89280d8d1795ee00c18914b9ee00bd2f00e09300a5f400c2511779a900be6927ad2d2b7d332b7db3280d2d00adcf14386800bd2d00aa8d17521400a24f2759ee00888d00888900b5a90099a900f61317306800b58900be4e27ae4e00449200bd6e00449300b56800c50b00bd0e291d5300d13400a95100c56826c9123bf15327147300b9cd00bd2e00b07400b07200a14827596e27590e00c10e00d12e00b91300b5133d2d4800c10949216916b5ae357a6916ad5300c22816a55300ba4900b51416990b00b52816916800b52b00b5ae00b5d000b93200c16f0c716800c10b00d13200b99000b98f00d24900c1e8165dc800c208275d1126dd73164e1100d15326c95200a214163e3000be90272a132b7dd100b63000c07200b53100b53000c113283dae00c12e00c12849d9b116086800b1a91601b12ae60900ada92851b100ada800adab15e96d3d2d6815e10d3f410b00d06b28513100ad2b00ad282a110915c56949216815bd6800c28800c1683d2d733dc19315a993007c6802796814cd686e3d682809502b015000bc8f00b92800c09000bc9000a65000a670133d0b00a54800a90d00bd0b00a91248ad33281a3300888800a5b315516800b9a800c25000a13200c27028187328647200a13315211314323314321303b5a915217327a52d00bd8900c21400b15426c91326c9b228093126c93300b92f14f9cd00b86b00c20f2d452b00c1f027e52b00ba2900b92d00bd2b051d2d00a58900b96900b9a900b12b00c1af14bdc900ba0900c18d00b92b2a11a914a9b02d45ab27e5ab00bdd22b41b300bd7300750f00a13126bd3126c93200a9d300a92f00991347911300992b146df326d93100a9b000a93000c1b100bd3100c13026c9f2144d70009a2d14456f00b22d00a52d26ca1200c1a900bd692b7da9013a7128ada900c1f12c5da91419f22aada92b7dd300bd6f00ae71275d316cb1ec6cf20c00d1d000b9d0009d7000d20c3dc06b3dc0686d55ec6d520c009d6800b96c00d1e8a8090e00a46c29d18e13c15400d10e00d20e00a5eb00787200a690009da8009dc83b4d933b4d7306ed7206ed12275270292d0b00b87400994800b14800d1a8009a11009a30cee590cf098f00bd0d00b90d00b90e00ad53135a33280e4d00986c00b06c00b06e00b18e009df4009dae00a5b4009dcf00998e00a5cc009e4e009db1009e4d29d06c12251327360f26ddf000998d00b18d06b113009daf28098d00652b10496f12f10f272d0b00b11027e4732751100099ec00d1f000b21400b07300d18f00d10f26d47300d16f009deb00b90b2d466f009d0f00b9b4007871009e6d00ac71009d9200aa8f009d6f403daf009a8806b16f12256f403dcf00a9c800a9a800d06800987400d16d00990d1041f100ad0f2c3d6f00990b0099eb009d0b009d6d00a87000a1d000a1b000ed5200a1af26bd5200a9cc00652c00b56c009db429d1cc2b45cc00b9b200b63300b19200bd8d26c16f00987300be33009a6d437e326b616e6b610ea60d0ba60d6828515300b5b400d10a00b5cd00b5b300bdd326c9d200b8683c006827146b00c51400d1f411b57300b06800652826d9d300ad5100a17400a68800a9140e1e3000b61100b21300b1143dc1e83dc1eb00a28e0ec5f200a18800b9d3116d5300b9d400b9ab00b9f300ba4e00d25011556800ba6800d14b0ec1f200d14800d15200a18f29d1b3272d1200d1d200d1f2411d120ebdc80ebdcb0ebde80ebdeb11151200b6880e497211096800b9e800d15400d16e411d7200d11226bd1100b11200b1ee0099cf009d132af65300d1ee00b5c800b5e800d10c065dee00d1cf00ae9000787300d26f00d27000d1eb00d20b0098683bf1683c056800d16800a96800a1680061b300996800b1b327350f00b9f000ba0f2b656f009dee27315127315300b1cb00b168005c8800d17000d1d326bc7200b1b1054d68411dc8411d6810415300786800a90e00b47300795300b5b0411c6800b14b00d2343dc1483dc14b00a90b00ba342819b300d19200b9af00a50b00a10b00b60b00a90f405a3200b5eb00a21200b512009d7327591226dd1327287200bd5000652e009d1100a06d26d5120099cd009c6d28655200a91300cd6c0fa95327510f0fa153275111009dab00a11200b99227317226d87200ad110f798300b98300bdae00bdab009c6e31096d00b1ec0769f3009d8b009d6c00b50e076a720099d22731712dedf326da13275df300990f27526f00bd6d00a86c0f2d6d0099ed2b424d00996d00a06c0f196d00b20d00a19400c58f00ad6d273553005c8f00aa9100b16d00ae120ec473288c6c2b4c6d007874005c9200816800b28800d07200d07300d25400b87300d06d3dc1680ebd6800ba8800d17200d173273e7127e47003229300ba4800ae4800a22800794b3bf2530e8e7100d25300ad48291e7200ba2800bdf200d10d00bc7400b06d00d19000bc7200786c01fa130079480079502b446c00b66b00b50b00b68b272d0e00bc6d007951009e72009d8f00be72009c6c3c21d000d10b00b96800a51400d114292d4b00a1d100a2112861102751cf275230009c7400ad9127adae27adb000adae00a18e00b5f100a15300adf2280e2d00b1f10115d027ae0d00bc7300a5b10dbdf1006532009d90009d1000bdb000bd10009c6f3b4c6d00bd68009e0c00be0d3b4c6c00be2d27d26d280a4d3b3953009d8300aa0c00adec00bd9000a87400757200be63009e6300b6630d5a0e00b26e07567100a9d0009db0009db206b1f100ad9200adb200adac00d07400bd9100b172009dcd00b18f05946800991100b10f00bdb200ae4b00ac7426de70072d5200b5f000b1532c410f275dd100c63300b90f00b91000706aa295cf310e4e00b46e0cd1b400c2742e2a4f00c52300cd4f00cd6f0c99b30cb5b300c29300986e00c26e0ca5b4009e7400c18300c12a009e930b608c0c8c6f29066a29046f2c3c6f00c06b2b652c00a28300c15400c17428adb300cd5400c14900c169288db300c1f2a295ee00cd5300c06e00c06f00c07406f5ee00cd4e00c19300aa892aad732aad530934892905eb00987100a16f2ae573cce60ecae60f009e5400449100aa4e00a9d100a69200a6910bf23329da4a00b56a00b27100c14300449400b2510bd58900aa6900b0700bb12c00a26a0bc06c00a1890bb92c00a26c009db300aa6c00a89300a073009c72009e3200c1d226c1b22c5c9300ce1300a07200a9912e29d2381e1100cdd3274d2c00b21100c1b400a689009c6928199300510c281933270e6e00c194009d3400a98e00b5f30265ee26b9a926b9ac00c1cf00ad90009e30009d3000b24e00b48b0099d400b14e2905ea00996e00a55400a55037760a37720b00b14c00b16c2c41502d457000ae8b00ae8a00b28a275dcf00989026c9532719ee0ad133272e0b07c9cf0955cf26c97300b09000b60a0ab53329da0a00c54e00a93300a14f29d97300b5ee00a66f00b66935799226ca3200495326c9d303761100b96f00a55100a973285a1126be1100ad5000994f04b60e00a1b2009d2e0a3a533689d300c14c00c16c09362c26c9b300b94b0a3a7235786900b6723675d200c12c00ba6300c66300c54b00496a00494b00b5530a0d8e272e6b00b58e00c56e09fd8e29da6a27324e00a93436354e00c46936356e04b62e00a68e00b96e014db200b5b200b28b00a16e00ac892ae48900b1892ae589a0aa9300c234cc4e9300b17300546f00986f00996333b19300add300a9322aad8900c16300c06926be533578893579c93579890971b300448900a92e00b55027298e00b92e00b950291e6b2d460b273c920099b000b1d10099d100c48b2a119300a1920051092a719300995400c55300b152284e332c414f00ae0a00b94f00ad7200b17000a60f00c5f400b9f400c55428649202360f086e0f00b95400c57400b87000c46f26bd7200ae532ded5226bd73009a0f00988b00a47400994b00996a00c5ea00c49400a09128515228517200c47033b15033b17000b15004b5f000a17000b16a284df000b26f00c56a00c64a00ba4b00aa4b26c97200c57000ac9200adb000ad9300ae0f26bd322819530099b328519300b16f00992f00c65300ba5300993200993300546b00b13200b13326da5300b9ca07b27100a65400546a00c5cb00aa53284d5027e57100b970284d51284d522aa5712c41ea00b14f26dd5300ba5400c5b200a54b0099ca00aa1300a99207c96f2c420a00c63400999300b98a07b5d326da5000a25300ad3100a9940099f300b5d3009a3300b61300b64c078e0e00be4c275c6f27286e275c7127287007162f009974076952011972272a0e00a1b100cd5200a95200a97200653400a27000b22f00b55400a23300a66d00b1cd00a66c28527100a15026d6702af59226da70280d7102118f00b1cf00b64f070e0f00b68d035dcf07018f06f60e00a68f00a28f009a8e00b654005c8d00aa0d00a9ac0065332e29cf00ce4f00aa4f00597300a64e009dac06c1ac00be6c00aa6f00aa6e26c1cf2b45ac00a98d00597406a15300a18d00652300bd7200b57002e9ec034e0c00bdd400bded067ded00b28d035e0d2af5ec2b660c009dd4009dec009a0c00b20f005c94005c8c005c912b6591280db12809b106422c00b26c063a2d00b26d2af59100653126d65303619200a96f061d7400618e0615740061ae0099f10099f000997000997300997200b57200b1af00a9af00b57300cdcd2fda1100cdae00b23027ad8e27ad532b45f36381ae637dcd005c90285211275a4e27a64d26d9f300aa3300a1f200adf100a1cd2719ae00594f280ded0099af00a9f300adb10054712e961300ad7100b24f00652f26be7105614f00a1f000a20f05615005619000bc8d00bd6c00a09300a894005c8e00b1b02719932759ae00653000a251052e4e052e6e2dde5000546c005c9300a57100597200a57429d24c2b7a2c00b59227599226dd9327293200b9b000c97000546e00c59100a12b26d59200b88a0099cb00c52b00a99300a95300c08a04cdb327518f04c5b327519100ae2f00c56400a17229056a00a89200aa4a00ac930361d300c544009a8400b28400995200510f0362722b01d327509000adf300c20400b13100ca2900c5492735d300a1d2275d3200c14426c89300b9640099d300998f26ca1300b9332a708b00a88b00511400b1ea00a20b26ca7200c52a2b79b12b4d8d00a9b22865b200adb46241cf6239ee00511100b1b400b1940099f200a1d300bdcc00497200497300a17326ca3300b5cf00510e0099ee01f9b300b5f203c9b100b5d2009dd226c99300a19300ae8c00aa8c00be8900bd74009d5400ad7300996f00511300bda900a92d2b412d28919300add100bdac037e0f037a0f00ae3000ae7000511200a28d036a0f00b28f0361b327520f009a8d00a68d26c20f00a1b3009a8c26d5f000aa1200aa5003389326b98929b48a032c8a00a68a03248b00a68b00a63400c094005472006d8900511000547000ae3328523300c09200a20900b2492af49102ee5000a29000b28c02e29300a61400a9b3274e7200a9b126d65000adb30045ac274e532aae7200a27100a67202b271009e5300aa7100c22c00448a00ade900a1e90045a90045b300c254009d8900b89300c4932a118900ba8900c12b00b9d200ac8b00b89200448b005474009d2c00b54e29d12e00a69300b95100b96a00c48a0045b100c67200a49400c54f00c55000ba7200b1d028d5d000add026d9d000a53400b52d009a6e270e0e020a0e009a4e00c13426d9f000aa3226be5101e64e01e66e2859f1287e50005c8a275e6f272a6e275e4f2819d300a9f000a9f200a5d400b1d300547327322e00a59100ae1400619200a59427ae4d27d22d00bd9400a9f1015e6f00989100b08f27a66d00a1f100bdf000ae0b00b9f200ae6b00ad3400bd5400aa1100b96d00a1ae00bdcd27adcd27ae2d27ae2e00a96d00a96e00a16d00b19000aa90013a7200aa9200a9ae00aa7200a27200449001199200b60f009a2f275e2f27522f00b59400b1cc00b88b00b89400ac942735cf00b56e270dee00adee00a9cf00b16e26ddd326da3026c9f326be12009989

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (24*i)) &&& 16777215

private def growthGroup4Data : ℕ := 0x13329b5aa16b54ed6999340814f50fa62df4b5dab927d2a44ccb498e691df0197c8c1d907524b0724018525011078f685ab31061af94b498269291225f08f94a46546870f3ca36005ba455c480a899c71138da48aa70762460924477c872d58e628258904b09270a9650102555e4accc073492aed7bfe1383a27065b02b1253e2986c434d81272824ed622da458b5924890a9d248f26cd694deb29bcc82b01091c4300b023fe42dcac91a43d8c8272d1371486844b7f327af60373ce6dd44db885fe243f248f0024db52411c8807909134920297ae6536b4a6d883d7525f7104e2a10a742fd305fa240facb2596cdab09b520482a49b724d90e9b21ebefb57de959632116e6431386ad811f72272884e1909b523d5e923be7361c08ee9cd8301c4e00c7248ea83d48b9af2135da00884af9319aea4be3a26b98cd7109aba335bc48e843d3f09ad6335a497be8b33f19ac24bdda57ba8bd3715ee22f4d44b6a43d2f27a564f4a4c8e4791c4f235256494c44e691b2d5eb10250497aa411ad222aa4335c97a6909b32b1c560a22c71c5bd1097a21a025a404b68102817f102fe2c52d40ab6f1709734bc873268e6492325035b2d79192f20e0cee56403ec774118c979f24f3c4b22958d0921e3a6bc3cb51096a1d25e0904602322744ebab5de964eba577e5bceae79cdc45f457795e442e4c91c1a7bd7768aeeb2b1be4bb9bd7728bce115dc1cbb7c5e6f8e43719a425347c84636cd0b29a12590a44a074181285d922bb1cac639140eb30256bafa09c3584b5222464eb435e546059130b2243af4b1ff6aeaad99c23b89474ee890f305d41cba7c71fd89e82e21da01844f1f96e3f0c07b5aeb3b5e3d610e915d112438b486e710d8407b584f53173a663dec1c2da09536c406bc6920d51a38fb573672e6b0dc420435257329587d22b648b97c5e308ccbb25cb22f174418960a40c0625a39d3665b9140644691a8d23172284cb512d29932cb171e907bf299621329c571a80a2f05c62234ec46809904525c51f3264170b793f0c5c298b84b086278458f5c32409bca64c8cc972992a48f836649710a6fb0c1f6153c5c27810ef990df3233d6fe93c2f29915eebab6644910a6e1a8a634ece64274c83298e1f3203de1324c6f2783d216cc99359143295bb25a6dcb0574add12c15dba6d496e644c61002598f02a56e2737daec72e3317496de901c5298a646cec96da24c50977ea41ebc56d661078e77da33124483a72da2d05120136b826d790571146244154661774c2cf77922414c56c69105129855d30a3dde14865ac0b5d8155bc16c89044c10118b5cc56b84904119836240f4a60b84c14f5ac5eb59c081d88902f20720b57c16ae8cc132d311ba63134c44e98a45aa1cb53c71ac8ad4b2203252fdb65fb4ad432d30a58d4b40644e35092025ab4db03bf7ad32d1f4e32f83d69680db1297a9b2f4107f524bcad094603fa4471c4cbc49978223f8a65df8cbbc91fc272eec25db480dd3976a12ec25da78ad03218d24b38c9dad885b92161a22c449da793b452769a2ed2c65c87bb48e768de35fc2bc99bb3d0161a52e03966e7cb7f0598de7a8bf18e74b7701f7612dd4411f88fb90af21e1c3c25b288c109079da28dc165e8e319159718b2dc565a90a632596235e3c47da48c68c5951cb29c5d958cb52f594132d72718a8e3131c621cec9be5aa7bb24e1dd9e394c1646484ea90d2520a9a5d8e7cb4c9124535e14563e90f9f2762e58c2b718468f991aeba23b0c71826ac6a91839f8c02521948f7cd1a3e55c7c2b8388f6301ec203454459988e5f19659f2cabc72d48f3b31e5a23cb407939cb151962212c4465874388ed1e3a55aec878693a7c912752b0bc9d3994aed203eda3c03d61278d44f95c652b84947e42606874b646dc371444ba4c9582243bb4a56d7285ce5811d89eb876872c02e748dcdc7b809e707bce1d9dcafda0a0f40746ead19789bc4fd048ec5257d120ecbe5618cac0e3579234bc15e080ebc957a12af5c5d1588ebcd57a1a3af4075d806f701a79c10cb95e282bc31143a32adc55de24ab4f1d1a63a44c58598eb8b1d6dc5422255420e9731d6567e82075871662457416e87455ce22b9a9953deae591d0b93a14495364ae3c428d8ab87129c1a5382712a88862f7411eadf1066c2566f01c2d329f3c7307ca78994edee7bbc73a4b9ec91ce5239c3d5b24871e994d1f299bc46a82b5a91b3a1295265287ab528928df88cc5ced80e42f1ca5ee75415a28ca47132751889ac72620a34826d90acdc252294a431074da3924159678e46f947e0e72c43a3880684738e4ac7bc2197882d15631328dca51889602f56222e6fc402f22b0af5612009dc5cde9192cf55c1f2892557e22afa9945a238c26b294aaf3013662abbc1cdd82ae7155d2328a4a51390e22841ee3288c156e48e21155b1c22c4650c88e06b73697592c9cd59b9a9373464ab1c82cd92ac2c1c324aa8ac709588ecc7e3dcaadb07069399b273264e664a4fc949f725551d27d45552749f307321d27c3a4f77090cb5531c342464f47047cec3e60555a154670516e93ca3278c55418aa80e72fa4a9fc5cbd8c9d6854f22e5e48f956a58e900fa4a9b492c768557254ce27caa5cba92a3ce54c22a97cab1690ddd00819c375bc69280dd2f93a5a7c931cb56aa4ad02b1a04331cb46c9ccc5481ca8fc9cb392a3b1d1163879370ee6c9c5254623270c951371c42c00e98162b0b9f72a23172c63871406576395cd09f5836e370db729ece72924a839150678db6f4cb52a819066148db10540081a926b049b9452009c8e50c932d229f2953e1e1663cb4a6a9eb0c3660a79b94f27c9b1053c18a77b64d7749acf93564a75bf0d87a9d2c9349ea73bf0d7786d511075aa71bc37b795b295381f266c70d678da4c72662a6da41f4601cacdb4562e3c46c2455e28abca6346206b48d5df3abba7260124bf9299ab5332231a44c545b27d2289d2a63a44c578aa0892e6525c464b289f52953023257c40d84e18ce1ab27255470c27494d152e10a5bba4a38a96a8c2fd6353bd4b2807e31c2f532512dc7294942f52b1f85dbdc6f44940fc2e1ea53ac6a18294a9927163504649b58d41071ba4255c149e40b72f5272124d4549a8b8d929265f24c4a4977a92b205fa4a49c5c6b92923092562e354548e8616b005f52a45c24948a90b052212a43bd48680d2d152122e34c868c815a6951fe32484a48d9135e82751073e21479693d2833d62a3bbe4877a8eaf51d21245454724a35ad635dee312546e8c91310f562a35bd46a90737251a1f854bd466483e8d92164a31be483828a495161ea2fc2481828b495169b23f4829c828b3201464a2bc247d8138c9514dea293647c82378e5142323dc84f09c8ef271767a18a02ab707bc80279006420430715a0991b23237249f442882e5101ea1fc84f0955ac89195b235a5c5878d128ab5503434c6859a86ad50d2232a44ab942862e50c23231c942c8a85b219b24a15c84e09282af50a23230c94264284b191824a11c645e9284285082322eca45c8a4a0b3751384aa245b90cfcd2aad233f26458948af25052184a414128b89b250410a07c64559281a891521229c940a42812f502232294644f8942884f1912224244c88a3f1270d09ffc6445927fb119d23221409b741cd284fe1058daca07727eae19c9e214393f24084ee4301e3383e43d40cdee4b9da62f353ea6c87304fa1c9f3c1c4886118d4f89a9f1caacd927c32711e49efa13de8486d04f6609edb53da6c86aec22e09e5213d6727aaf4f51e9e9c03de84866d90c62d30c93cd8a798d90c249e5c5c458a792f90bde9e3b5a38697fad710a423c4c09398cd4f71024e1fcc66290cc5170f24332b86657d58334ee242ddcaaa468cbcd0495ae1ca1c39580968012d61c32465548caad136d21c4bc3866c82f219456328a065048c9ed4e8e49d1385e395566faaad2325a1c2d9385324e725a0b4b414960f2d15424320cd39448c7c9c1e13551b538a693ae84e41ae12b9b0170c711164e4572393896e0e4e4e21c31b3c2447a70b14e125550c93827a703170822025b9241760d91903e5207486285c8092900e5832c4a074981294dd229b9caa959140ed3025a73ba706048c1d30aa26e054305e426d320bd2582f2c2159143284d925a074b05741432b4d7e582baf40d926ba98fb211f5be3ea7c7d108f9e4996ae3e5847c924d510302ad32d40c0904d420301c23e38c7c514d31e9a5c3053860a498f8620de20d5e4162e8aa4111ee44a764a67902759299fa533e90bf728f6d3827c0a52447aee8f59edf7209c35266b08f5222902132e4266308f4a22902d32e5a65ae2d29e2f8bc3a978a48f26c10993bd32680be112ff502f73e3cf5a63b16fad603f3aa879d50d3d0263542ad31a71ae90178a42eea45da4857298ef5e15cb403d6a62111739a987c85cd9261ae172e31d9443d76b7b6da9c64deb4d8e39b7a524c12414dc89b540b8728eada97434ad35b7a126f364de7c85be9474cd16f5a97bb444090880d8a4dc569a239f725e284bc1c2dc39bc89473d28e764975ba39c8a5d2e8e6e0de3b92e6907af28e69d1ccb84866938cb4b81c2a84639770a9eec09a0512212da708f0e8e5a31cac52d58a5a8e6ee64969c5bb88c71e94b422ddbc8f955a59b20a7a4963a05a39259124b1d61f6c92c690b4524b0e27caa1bb59258118e3a51c5c89b0493a893275295dad2ba8b53514ae1f1c4bd2b6403aeb4ad1e959c228a8a56284ac16957bd2ae80b2d08e19e955c62928c70af37216953a92a65a54af4a91e2cac129e7a54308e0e094fc23818a53b08e020dd72d2934252a84a5d04e2a4592594969291d2947ad2925c6f6f8dea02c73528e80b1b027d1293d2d28a5a512f8de62943ae378813d6949f609412e3779375520ed1c93fc23748a346bc06a02c32c5875a4f2e8dce0938b927370b07164d9a2bfc127290a43249c22dd34926e824db26e96552d4ea599a4d316e92352bcea569b747149922dd14456290ac324981a92fbd25e8b73d14971292dbd25a8b73b14961292bc1b9c824aae4951e927452526a4a306e6e04db3524e8249b2a9565529cdb998a48f1a94a601821b988a48b049122dcbc6a517d4a0f49022dca4404b7a47af8daa19fc4123a8a4732cfde5524bdb878370b2016921cf2700e8e0191a91a61f34ea45954753154a751cc829a9a4532039a49113e35d81514d6df2351c48555946b90488102a82da6f4a43b2102a44fc240386a429226d5b1a948270946a3227e1a261c9a6f6b6e32c00562a3c89e94c6928c0010904a054698a89248224db84a3457a40a88d19e901a429b605369480122a0c91fc8dff318d0e519d491fa5c672f47e1719c411f488280f149e42934a33559e32b8cca28f7c80b7923db1478248f5bc5217a3d3014860654aea219d440f4786219dcd1e27880cf8cc221e8491de78a3922bf208ea2d1da5c65cb146928ebae32d58a32d8cad68e9ae32a780709bfce37f8c51c68a38916d6de8e5caa1e90a1d36d724286cdb5b8238b2a4d6489248a8a7a37d14701f190433e2831df22a2926373c50990a0a9141e203f3c07e495c89280d318ec11b27dfdaf8c7248d0251ae4a35ae46a5e8d5a51aa74636f46a2028140a6b4c6312469125a53803872342e614248cfb519e7462ef4672008641b5960832c6d4d827ab042d6368d24651f4f8c29ea589633cf2a79e4cc4e8709d0d463114f32db207c60716cf181e0cc14a8367136cddf17fbc1729c5fd08bf1f7ed35b339dfb2c6cc1917bc517763658c116902702d176845e9145d2426ec9172909b9245c228b7cb3b9922db2cf0a5179ba2f3686df18bc9d17936fd15c5e12bf363176b915e889a2d1345c4f4acadd5c5c3227198265b49b6645bb21325c618ad126585232131e516db04c2945aec4542116ac114e8c5a5145323168c5b166535eca6b188a3c69ab8a28b1a6aa28a1b51428b61718b1a489fc84bb9535128b15c4fca04b97a27308b0a315ec9132802e4844cd80b9304b28226318aea4895c299f787a1311b264fc2efb48457288ae162564c16699398c0f766074c81f48b5f8d129d8d7e3a2ac7df55126c9077e222ab8093cc4461056cb111562226c8aa244d92d1129093724441624d3daf2896a2844090883a04959454cc39418882311066a20b16bc24881b04937a202d44023152c73b07a1fae1249e87dc80f996d26f39a5c248bc9d86a1e30123a20abb848b694e8c8a66204ebc4877a1db08a5e14c445ae29090ad6b864242b82e38b5bf26b824871c2295821c304382023fc6986953092a60a423d2047998588b0b1114c14d0d68e7552a6066869ca97c902f0b05e108673446c808d7043321141c50ca84503189f5d7c72003143585310a2713c4a2769086120d35e2143d0ba7a172f2d95085dc84549076b210a2485938da57216b2114a4859a010c5b470f6af5d1382c14a9333cc42a5c854bd99d60550c89be42274403d5881ef014de851ba957787fce10fe3b43c2f868137c830d5001ea109a66d0cd6ad2421ec10428939c889999132b043665f00fbdf5db42c508e70294f0f41d130310868a112e897de843b10868355f241fa0841b225d720fec42020d574625b7def5089622218444288a0f28109e26b8b9073588493102660afce255920e3141c2420f4906e720daf10760835b906a8b553241a18833b9066782e4f89499128b8afc720c2c1071c0643cb0f707dce271904eb2105a720b31893a482bba24d7a0ab110522d52ba24c74496e41418827be24a8c492c27290208ba2474081ae41219122c002d44488c890e37b8b9aa08b53f24101e81fc41728881481019008a4c4059948c8bda902022d0354206ab40d240c2490324447916a5628172c9d87c477140b2311cc902442051188de5119c90258a048b88ca4811c59478c463040790587a02144203b0407231184901a85ecb0401d0806ac3fd8d269240516809c69328a022840423499c402640312e40320805ca932920110401d77b24100685ec70885df10b3ca186b517227298d44ca22591ffad887e47fdbe21e8b5092885e310b44ff6934ff23fd1e7f9c83d891fe2d8855a7f7b621469898c3fb1e7f5c2f4a81fcf03f9a01f244fe5907c710f8a510848fe269fc320f8247efb8fde8c41d12719a7e7b8fda71fb30bd1217a1bcfd679fab169e641edacfd2834ef20dca2017acfce7de74f3f1e007549a6c913a6ca48a67e3b8fc6887b310f5987e1b03d761f82e3f021101c6200913acd3ef1e7ddc61ff915a2b3ede01e9c61fe91f6b1699e47d328fb28c3f71276190fd40fad6161ec3eb210fcc0a2769f52c0361b0fb0e1f7693a8c0ee63794c43cd68790d87ca21e234f9e643e313e7145e030f9a69f2af87c147c8a8d7f19f2ac2b9210f6be1ee90096c3e42179240f8e69f1ae3e320512c0f86195f8d052984f0302038c3d8d3e11a7c1bca257877b13e02348744f7e843c913df210f14690d8c3c313de230efc690c8d2151693627b944f718521318776201720f6e843b910eba61d6ca1db8005680eb20016203a180750b0e9d70ebc0f5b81ec32691647acc0f578074b13d724d2248f5a9074523d624d21c8f569074123d5107a9b018c81e968285207a7a039f89e9b03d3241cf4802f4073483cfd07a2bc399415a283d1241cbca1d581da483d0241cb48ad761e7ac280d879dbcf3a8ecbb13cc610ea44394843a710e2d6799c0f328d2011874a4535acf2e86cb903cb1c795be1d081e52f3ca221c5c4f2475e10e0d320791b8f228071f03c49f0e7449d841e3a83c71a1c744f1641e32c26bda1c6c036e79e2ac0e322789c5a378c39af3c420d1b44f0e61e0cd3c3184e134f0a71e12f0e29f9b640f0471452d291d0781b8f027de0af00a500152038471dfaf68d2201420efa70708f3be1e1c1c0ef67346703bd1e078440d871de2e03c201c03836f786fd268ba2d16c4eea603b4d0de5a1bab4ee668108d3b91a1ba341968816af8709a76fb4ede902e5206e204dbb804661db2e68920d11c0ed66008cd0da181b22002741da2c2809855eb035f186c133b3201af40eca79d92f01fa0763bc35b89d8af0a79e761bc10c79d82a3b01675fba1a379d7ae3af1cc56bceb179d730686a00ed0da1b8837120d51c0178ceb273434e3ac23779c424e801a303ab18134b0eaa60260c3aa1a134b4ea668260d0659ed0cbcad161d4303a823b24c418098303226dd8d0c481bb9136ed3a623b244434b984d72685e4749c434a89d23103fa2747c61928b42d2065a44e6b0a1064321239fd85d030e8169d06f3a11f0c7bce829069123a0210c740e7e79cfaf050a04ebb618c84315039e20d08c09c369ce6f8619f6c3be8c979ce31a31e37722eee65c300f39a9c735c28c58430302751c5682ce66842f700cf94731a8e6279cc300cf610bcc433b80674f39722d06c4e5a59cb3168322d043da0b9066d36821c729b80a379ca2e0815e4e1b024d1863690c5d818c8c3181b3f9285a24723ba8a47b3ef20be64721c831391c8320c4a4131ca16091c7ab0c32471da830b9667d238e13448302aa4860e938d1216324e3248612938c16717bc306893aea38b24182c8e2a906092389e4181bf339942b4b856570acaaec1642ad22851c1803aebd894eca854d617d3c2f9805f310be2416d4d9e0942992385210a546eb9705cc90b95858ba49b249364a3831208630e0679c130850a2170402df8c27f22aac7b1b3eeaf7849b23801d09cc49ae4b380f84d5309a32eaa7dd4eed8d226fbb807078422e84c566f744df274260f030de6f7acdee833752378a06f5ae12e71bc6b37a20cd644de6702c0e3791e1653e12c7dd490375a2164282c478588e009d4013ac2c05857ea375d66eba89d664247226c184daac2b85c23f20ae14503b0dce5136ac26d964db282b79056b266b20158c82ae9334f03711f08bbcdc28c229137023089c4db483340e84458ccf28db571b6af36e1c01c3d99d50550a84425b14c02a58807a936c146d7c02a389b5910a923b1444daa5054720a8a40743cda67326af64d9f07ac60f3885173367a21484c2209c1d520a2e414538289741cce8395c4e28ca461941e3838e21420c28019b22e02ddc6c7c827b9138ca00c0798a38d8a58448e3622413bc8a705ec48e361164e52c1cc713aca29c1573e38ae7895723d8898cc145981950553cc4e6133bd978504833099e06b9c81eb941ad235c22c4fc4d6b7938c335a9e1314cd6a804c3135a166b3be0d38c19eb359170694025d741a290295c4e524bb55805a98335706646e79732e3164a646abbcba889aab1b9e2373a44d49481ba9a08614103ca2419a9a908416cb60cd4a903ed2831e46a32425489a8b1831a46a1c81039197523326469facd3e904a7234f161292cd3979a6cf34e2069bc425089a6b0659e0699c20c38049ea34c24cb34824e89a5b0830601262cd276135ec34a2412548d26784931349141243cd227848cf347a068fc20bd8c17903471468dbcd1a79a33004da006c2c0d8566172a04a5408c82297dcba36541772e0cd0e7c167034318685c60b096c323652a411cbc238804691040e0ca82ae571c152a26bc667faae565d013108c061178e0a793297133d46ca50d8ef1805c3652a304b44226799e2a05994677ac1665d000b9fe140188ccea94fef28241e673a60927c12322b794671a8219603fc9086a006ec40e89327cbb910666da8216899b2b336233f9442158c11713351405aaee42541111334253f7c8cce8199b1d83e21074c20d932752083244dbaccc68ec1d1082e6105499399198310812265fc4208882db232f23040c59379040b22735503fc8cb61996ac32d181013ccb219962c0805801c30cae50070b00e146558ccaa603fec26ca0653309b75194b164d24c99c8b1051942a275145cfa8c9e5173eb275d664aa8c9859932f6189e64bc20728136b03251e649bc1fa840df2324253f5481f9803f2f81b6450a2cc895990eb32222c9646e34583e32321220fac4c827c0d9232015035bcc7e503e8f31e9463dc592a898f2f31e1e0f7c0c7651360b2b91e639bcc728b253131c06637ba06a7936ef31b06591380c8918d3107b22633b8c64718cae319200f5c00c8983b8f076dc0ee44c417136ae076e050cbcc5a883b11809220ebbe029803ace8161e0ebc6057703ad0314220e7c4c4e88087107322569b204b64096d3121b3e8b4c4620394f311200e44002d1804e32861c61fc75fb89874c06e1f020b40e86c07cd30e1f971bcc307036ae06b5c0d5b00e888352e27d180d3bcc2e6185adb83db01cc4c2a6c070d30a1b01bb49eb6184b0d7da0611b014a6b1aed065d84d930c1e65c14c3065a60dbcc1a7832d0b825a60bc0c1694f672065200c9c0c1294f6523041e0c6c0ad06181ad30322c77c4bff21812426bdc0c544c0679430f8096050b3a0297c05119eae25fe389d874048e275dc5fdbcbfa8404702fe240bdc817a831cf1639a4c7148bf2902f322fc210104601f6c03ce2865a50cb8be965bf8c05c60c6a300291b11732f91a0b5b4be26829ed2f81c0b5b8bde7029ee806e25edb4bda6b1a8e634e6c694cbd5682d2d2f51cc68b98cf8b1a112f422c6744bce8b19b12f31a0b43816889793205a245e3c2df58178ad2f11a5e1bcbc2902cb22efda4d834bbe7977af2ef2005bc0bba8402b12ee1a5dab4bb66976ae2735c5d98cbb269762f2ec1f00a40bad180e122eb1c5d5bcbaa7c0270058e0061c49b0202c4d0586100790ba28b1911055e05cfb49d47c01cf803a1006c8b9a7c01902e6065cbb40d27972b0802a05c98e0098400ef801860ac409e92171a42e31c5c5be0058004c300a065c3b8b867970b1801225c1b8b828400502e0065bfba001813ac40549c0160c02b1805432de1d0003c14b8656adcad1baf53dffb93ff907fee2ffc40ade63fc2f26bd4ff03ca1859398b62ea44e529fef9316f2275165b1adfea916c2f7fa62c59c9fe18bfc1126ca25adc98ac91550f2d616fefacb565bfbcb2be9409644b52516a2a009965a44012a9314f228f553c2cca135136d02d21e5a3c41288968aa04514091a8b427168307f4a20169012283f9f22759659dbcb3a8bf9d2040de01410b367db9cf26c14599bcb3290239226c9e50a3cb2e9022920465efe6c8b2a5965320462408bc8b267964b17f2e20171002b213aef2c81e50b3ca077963b1627a458da89d46963317f1e24ec280264804c400bd401511fc68161ca2c3d4013280297961b07f16057c38b0a716130b70e0583bcb068b1372b709e581c189a9021c42c020089c81128806042bf1e57dc410c89496a00b0857bbedb9795eac04222579b010789364d7eedc577b4aee901f127efe4080b4aea6bf7d27ee9e07eb40fa915c6c03d984d7c40f1915c2e7eda0fd9c402f48056c2735a072340e2981b2c00998501b4a02695a8f2b520fd748029681a8c00bd8015340d1881a11033e206440aca8ced712b220fd3c4ac68ced512b120fd2c67698bf4717e8a2016240bf6017cc00b1805c4ca7c8016d100ad2fcf44ab6930e5226bd2559c0ab2930e322aa2055340aae930e1202c624daa402849552a00ad4553c80929154b202aa4551acaa285b39002a5254fa8a9e85b2f02a6d2018a4a436153307e720c373ca9683f3709d9213b14186d81522926d5454224a8e8951b2027a4545a409d8135f0026d254340a837db3100269201724a8283f3312a01e53fc75c8894eb07e62204941f9788124c29e2053bc675b8805aa7e5a4016b0a6b614d9029c184db38a6e83f29100a55ae3c0a6a7136af29a1c533bdf93814caf2992204944a5d71364eb635c04a40a4759482a2971c52dc00918148af7e4624ec24a56494aab02422527a4a525135eb023a0046bca4e50119129322c30c4029593dea27154523a802858054a7e41e52048a42830c1100b94045c8a3e513f2a00a1451da89c851472a28cd651bb8a3678114fcada051738a3271462f0225e4e9a49e96145ae28b1f6c5bc02949452a28a1c513b807478100f01fe20152402960054c2881cfc6bc0798656abcad17ae13df8791433100a64014c1f898005317e1e20154402c53f0902731c4fa340297141afd705efc1400677befd02821e031409af78053328120c2b4002668058d27f9efbcbe74d7ce9b027f20c2a409fa8b0a7100b1602dc09f66beeae27ada015b49f0893e2b278573a5c49cf5db02bb60d64eb3802d693d2d00a1a4ef349e669394d2791a4e5389e081398d0135a4efc404b893bad26c1c4eabad7c613b2e7dce04db3c02b78050e7dc5e0163c0286137ac010a2fb74002b5807ee00a9e015b802d58058e271e04e12ed7a80054e00a964e1b802671382e2701e4dfc003c80076e26f1cfb6bc9ba90075226e1e01cc002a80057000a204d9bc03790055226c1e0143c0288804e9

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (19*i)) &&& 524287

private def growthGroup5Data : ℕ := 0x1f3500a800018a3d8401500003147cd5ec200240280148052004804c02a22a404010a0054469008021422a48d200240296badae8020083ed73b5c8080107139a4e6801200f270c9c300880264e3135a060004c9c626b00c0009ce8a00f0018008007a74400140163780a1a0048042d6ab5a40090085ad56b4801201300b402d008800801a004c084003ad62b5840220058064019004400800a8030000441e014805e008044c02900a40220098052018002011300a47484000226924308c084002003400c0001109a490c22821000800d0adf10800120180060480003c9c3271818000713864e6828000f9d0899c022001c0150060004083c02e00981010070ae33a0808021015c6740020042056fcda00008840adf9cfc008108005e017801201300c00300300010016805a082002d83e2860028008004c015001400800a898c0020229ad30068010805002a23b480008a0068017808200f00d002f020401c1cf0e9e800082449c0efd00010489b63a7a0040040f383bf400800801a0068060002c03400b8009006805c017018000d00bc02f002401201a006806000343b100a81800070762015028000f2c90a180020420017805e0a0001002a00bc020108005c014820200f00c80320300016ac9143000408400290ee81040044e3e4bb900021200a43ba041001632a0a680048034aab2aac0090091448512001201327a402a208002538f12e00408039f1a00d0001105be3201a000220b09389710010416f8e010e8040021f1b7c6c0220058060018180001400bc03000880260178060011004803000c0022007305c50304002136b0df15200801c4b73e20c0000400347c3d800008005cf87300001000c803200280200180054200801003400b8009002006801a081000400b803010040084d8136001100489cd2734022009936001511000122c58b16002401ec11b046011002c48300a88800093042c1100440081f9c9630204016c103040600003c75725800810058eae4af01100080098026100801ac0e92ba048004c03400d0009004804c0130060012b46ed1a0088020017805e001802c02f00bc00a0040cea01800c0012127002f0108025abaeaf4004805003000c0c00007006801a180000e00d002e002401c016805a060004024e13fc140007849c27f830000e56495920108010ac92b24021002cf7060480440041ee0c08808800b26c802a204002432508d080400408450c41100005869a1d8200021022a8034402001e455006880400388a900b90010079152017200200e12f2700012001025e4dfe044002002600b40c000a158001600c000900b802e00804125600058050002402e00b8c000048060016020400b00b002c30000120160058060002c02d00980c0005805a01698000149bf0030020401c48f824c801004892204990020090052093202001215c66f60010426017005cc00001002d00b400900921801d88088013009802600240249fa0762042004c3b19bb80401080763376810021000f403d00804126af14300008840aab2bf82200048c8a01500402103578ac000a00120161394041003802c2750042007b00650c000221000c003004080160168058081002d59200b01200042b2450c000221000b802e030001001411ba100084003000b480200200546af080020800a803400044200152b24090002002d00980c000200680190012010243802c020401c01a12240c000380342860020108005c50c0040210270c026024001c0148ade8008040029027d008008005c7b8011000800b8f700120010f5811f2880003471600a804010480580160c0000400b8034002402856811e2080804cad023c4108009805801630000045f4d7d5002402601a13f2048004c02e3da0090009805c017108001000b0adf01004124db805403000409b726dc0210080c8a45a004201000c09ca04002264db843002080249ca239c00110480564da804200900ac8e701004260158054024004002b00a8041008136401510040123dc0f700008411a91003c4020053521007880400a1b4456d804401300a402900104265032f68088004c03400b800900891c0470004401300d0034008801c5032f60088004c44d113400900a13644e5888000800d040f00440244d916a224000200340ff8011009143250c8022012411cefc11000108239df824000203b100a0480009d90e145800821423348cc0088018587af34004803ca03280c009007962e58b801200f00c0030300001e01a0068c00002403400d1800006805216da00400d00a40d6408001320695084010049047411c08010704c86af10040121a349eb20800240180060011004900f411c04010780520153000008009848f0088022013005420008448bf9a44c00008935e014080021118140260088022259896200480393804e00009007247e91f801200f00bc02f03000203b19170004804803400b80090094d1c45b90020129a348b720200240160058004804c6f0143400900995a6569800420d27ac9eb002401a501940600480349b526d4009009006001801800100ec43b101100241d8876204200483b10ec4044009938601a011000e270c02e020401c451888606000503b10ec4084009ea01a7f800420d205c027001802840b004e00300534ffd3f8002106102e0178008214205802f0010428baf1398042004803000c012000214e8568880020c00a4029000841e0190064408002403200c84100048a4a013800c01422340270018028013804e2800034027009ca0000680544da804201200a89b5004402401307a004800380260098030007004c1e8014000e00b402603000185032e98002804c8752c8c2000898054015808801000a09b602002220139572004804c02f2c8c00900995be512001201300a89eb004801a0180060110001087021c800210995a6568002020d53f4b14002402653a13a800c004c02a29d002010610d655c840011300a833f001802438f805400300495872b40002106943250c800c01278c65fc008022651115a201100309b20098900009004c013044000c26c80262100024013004c108003403000a0402008805401e800031000a803d000062256f95be180003803000a0402009806001408040102b7cadf0c0001eb8b140c201004c9c300a800a0091406569810400d00a402f1008026b822c92001803d7045694021007bc3cf0e804400fb0a8776000c01d6150e5201080380291dd808800758543bb000600f00a4729012001e0148eec024003c7761ca40220078054015004400400c87e801200100190fce044002003017ac003007139a4e6901000f00c05eb000c01e7800050210004c0321f9c048004006801a060000d7829e0d000841a018006024000386d31b580220073c14f04804020900b402d6000018017805e24000385e51b4c0220078dc437100440132864a190088024568805a480003058998bc014009805a1bd004401000b0294014001a013804e011005002d00b4c00008108a42300a001400b084001400122064c5400a004c37a00b4022008005a568884001020f4f68008022053a0058410003802f3da0200088208e41c808011200b002c100401c41d9ed001004416d000a88080072d9e015101000f00c002a0088024014003c001044c028007802008984da015101000e09b402a202001e4e3005440400389cd00a8808007944851201800130098026200801c016805a300002402d00b4802006805a016904000926c89b200880244d9003c001044802a00780020893bc4413800c01300c09c3120001c01e877c108004c0260098880009139456c88100092728ad9102001a2860a18500004803000bc022002102a409801200f00c003000102284ea168010080249d72d0010800493a85a010020092c5cb1700240120180060280004403000c0a00008004c0130a00011009802628000200178792101003002f126c102006005e1e4900400c00bc49b1008018017805e004803c02800a002200793d2086006000f00a8028004041e39c9014012004c02600c8800089004c019100011028589c30140022014805a02800449d42c3c05000780544e680a000f275cb0f014001e50b1398020084402c00b005000780565a000a000f00ac028014001e01313d60200844a16280805000881c63faa01000d00a402f014002201514060280044b40270c1001072d1229d80022131d4d68600440264ea0ba0404003c7ee275cc0000780603f6810401300987ec00500264e50b9e40400389c32730c00007005a3f5800031300b49b510800200180050800804c03000b4202008006001304040100098030020801c017805e002044803026d4600008006001602400131f987e6042002657f15fc084004c02610c0220004805a206844000900c002b40040264e1805400408394fd767c1010099abc6af002020900c0026002041c0180fc2021004c02d00c0042007936e01400042101c7402801800200152ccc00900407db96dc010089136c01501400102864a1900402240861556009003c03000980500082b4a1e104400091afc6bf0020226018161e088003d64896a02200049364018040201300b002801800120181386041004c9af26bc0080890060017804401376240852100008017805a0210031d870214840002006001680c000c76145b52200018017805a0410011d8317108800060060016814000400989af1010022016935e20004449d700ac01010795f24db040011000c002f0088028013004c01100434a4d29002200a0060014090000400c002a220000801a0068011004403200c80220088064019004401000ac02b300001e01a0068180002403000b11000088060015a40001000b003400440120178058880004402f00ad200008005801a002200d00d07c204002220148052011004402b00b030000a0068017a20001100d002f480002001a0052080804403200c81100048064019042000949212480c000249242490180004c034009808010995be4d9100020f009802f02200080163ac000a005002600983000048058016060000f00ac02c0c0001e3da8058180003402c1ed4300006804c35b21000042b7cac0048001256f9580110002464f193d1000088c9e327a4000102b7ca02040801a56f9404101003402800a00220098052014804400f009802600c0012013004c00900342d5152910000785aa2a5240000f00bcadf04800120148058808003c02900ad010007805e01a005001400a853d002021001a006000500509b22864022009004c013000821300a001e02100260180060180003402900a90001090052015200200400d0034000441201a004c040804803400a4081004804c01501020092b40a0301002264db0f02040044003400a0410009806801a000c01200a0028000441e013004c04800100260098300006803c501800c0120078a190018024015004c080044477f2734400089805f2ba000420f00a802604800220151432010044802628640200890a9e3be0010108153c77b00202103bc804c004042002a00980041091364013000821200a802602004244da804c0020848a190098004109162c0130100212009802602004104d7804c00208487741dcc005009805e018004400828189af18000263b6805602800515fd57f40220072bfeaff004400e2818a06040042650c9432080084802800ac00a0040050014001011100a0030100401a018568a001802c02d00a0002088805a015860000d00ac02b008401c4f59abc011003802b00ac0030072bceaf3004401009886f0008801c015ba20100802c03000c00220040060017804400800d00340200424017805e002084803000c000410900564d8001400800ac02a002801001a0068800803802b00ac088004005601500c001000ac02a0108020018005e0110040f6a3c0400208413ae4eb804020f00a402c00082263a295804100024029009800808400640190c0001400d0508040401e0190e86041004003200c0082008136e25a820200f00a802c040041e4eb961e080083c9cd27501001078e7639d80402092c589d4040041eada161e090003c03000c0102006ca65298804020f191402a00880204d78050202004402614c4010089804c4d9008401317a402c0808010362806800c00109b200d08200090856014001011300ac9d4040401e01a00561080048adf9480100084004c014010400800a002801004102130050060004c034094c0a0009808a0158042010009871e0080224ac393a8080083c0262818020089ab0e016020020f00ac02c040041e018005000180390472858001108ca1b28602200117e1c02a0840020ab3aacc002044dcd77350004089005c018004401300b45c800c00120170060011004802d00b430000584b0016802400d00a4029008801c0178060011002c02800e0004109940c01c000821300bc02d010401727e82e2108004002a00a8022007004e017804020900a802d0024012507941e00c003802a00a8022009138c4e3004400e00c0030000841a50b142c02800446871c000220098054015001400e143002b082001c286005020400386872b7c0220098dfc37f00440121be46f7008801836281ce011003002f00b000a0072a72a9c860001300b003000a001c0148de2808002402903b502000214e853a030000c00bc02f06000180141f86020083002a00a8180006005e013800421126bc6e2014002201300580c0003802b00ac060007869401380c000f2ae4a06001042655c940c003004e4d472ac010089805e017910000c03f802f014001e503004c014004dca77298020089804c511008020c00bc02f18000180158056028003c02f26dc0021080050a7f810021300e002700280264db804e001084007e01f8030009c9a8e4f002011300bc02f240001801580580900038027009c801007004c4fa008400d00a89b7004801a368804e201003c0282b40042006806001a0008214d0fb43f0088028e4a3926011002003000c0180006805e0178300009009802c060002401300580c0004402600980800880058016020010f00c00304200022018006088000440c71529000089805235c200401100a40d740800222ed498805000245da930c12000493a8018024000f275002f040801e016004c0c0005002a49202200090d6a58b80c001353494d1008802650a13e80110044a1626bc0240088050014004801103624ba0008426286496c0400448026aba4088004004d57482100080838030002801001800600c0004803015480280040a1925a020011252f4a0601002260158d56020044802b1aa804008900580160c0000f26dc9b6000c02001438e0048004c9b6009820200815a050301001132c3cadf008801e4db8d3e030004c9d4280c021007943050c000c01000c0a03008801e58795be010803c02c00a4082007006801a000821400d003400880284f495be02008349b23da8024009a0ea03f00802130099c6100300267b81ee0012003c02626d8042008c8f123b8408012281944d001042601a0068011003e47400a8404008938a01680081132818a0600880260158056020803402b00ac00a0040060015880801300c002a000c0160158056020802402b19584010071e968238084008492104701800100158060201002002b00c0420004005a016860001426c89af0a0002450c06d004200406793c04021007084833b00120120098026002041c6af150800280449e92b4c00a006806801a010200900b49eb002801a4ea0058080043f429004481000a685000890200144f113c300240260148052008044ca064f001040098060017804401119a466900240260180060004803ca062818104009940c9dd02080130b9c2e700880282860050240004eaba11e001008a0cb432c801200a2c3d3ac008801e5a896a2011003d00f403c0220078060018300000800c0030600001601488d0800802c0290325008004005001418000149050f4b20040246af1abc0400438649411c8010090c904e5901001200d0034002402458b9abc020043c02900a9800004804c4e1890000e009830700240220130054200044463a9040c000088c6e013001201100b4026030001a31a0a6201100393804e00022007005c017018001018b85560088024018005e011004a40d18bc8020094818317904001200b002c00880265259496000842c563155002200993964e5804400b2d44b5100880164da936a011004803400d00c000800600180044014143050c01400242860a18048004850c14300500099386018014000e270c02f020801c3090c28060005050c1430090009a6dc9b68c0001326c803d18000262e28b800048039c04701c001085806801a090000e11485c5002401ee023806004042002d00b5800005005c017090000e182c60b0024026503140c004804ca1928640090091386015088000f181c42200240264d7935e0048048b1000a0001108162001400102108f823df004402601a0068060002402d00980c0004935e014080201100b402d1800010016805a300002c5d306b40c0009805a016901000800b402d20040164d913640048049bef17d401100980684e1890000e00f43be081002650b142c01100445eb17a4022008a63e98f004401301f8a060040226014005460000445e514b802200705aa2ef980000f0b545df300001c28754f84000422a78d01c80008402ca2ef9800011a9e340620002102908bbe600004402a00a850000480540150a0000d00bcadf108001201795be11000263b38ec8104008bff601504080104c213070040426dec31c6008084802e00d0009009805a2e4001800800b803400240242e2005a002802c02e00d00090070052014801200e00b8034002401a0140070008044e3aa05c42040080054015001200e0e245c0002401c507941e012003802d00a8041006805a016a00020b271802800402264e31394008044c02a00a83000070054015001201227189c6002401c01a0068000842d2484920024004142c50b008801113e84fb0024026015005401080383b100ac2200070762014084000e00d003400240280150054014003806f09f860000989f47b8001201316b85ae00240242d38b4a00480283890e20009005005c016004200e4b2d2cb0c0002601a0058014003803000c001008a00602b7012001000c056e044001e55c936400c004c9c500a800408593641d880480123c0002a0010210015326a0180048a1828080400880056015805000e283c9eb008801d1ba86f61010040a0f00a802400724e84db04400092860a180028021528d4a0011003c49e15dc0090048af62bc80120131278577002401a0148050002084126226d4006009136a93180480122b00ac00024012501140400480349f427d0009006957255c801200900c002e00180102b90ae6004804c45212bc009004a486921004400f00b803000082100170060010042123f48fc022007b7242b6800600d00a802a008021001a0054010802402e00a80280048060017804400b28612370210020dc480500400841b8b00a00801080aaa017804010900a5b88041001e2b18060001043402f00c0022008005e018004400f48d4a2b004041291a1456008082523148c02200099ee0017840200b8d8cf70048001e017005c010083d22e48b422000980444fa00802114890a1900802240140052210004d2230ec402008900444f48080212cfbdb7920040162a900984010036a34a8cc801005e7e2dba900200b00bc02f0c0002614c0098410002402acfc08010058054015000c01200c00300c000264e2938a011002c02a00a802200580562a1000c0128d04adf20200240170054840004802e00a9100009004c01480a000d2b7cadf00404122960a580c0004852844b8220009805450a080401100a89b208080248f3a25c024004c4204780048009005450100440102b0002a008802119480541010040515472824000995be569810400d2b7cad3040801a287a394120004d1c81430008109c642072805000900b402d0c0002627a885a0048034029cf64110007004e013801200f00b002c300001e01600580048038026009800900709ea216801200e13d4029020021c27a8052080043802d00b4180006085a014810010e10b4029040021c278006806000510931224011007a126244802201013c003405000284d9003c400044802c00b006000988d823600c0013460d18301800261d8803c00a004c3c105c8180005804e01380c0008009c02706000168c9140c108004c9d400b0060009367d4f2803000f00b002c018001801613a80300048026009800900695a0568030001300a802a00240208c30032003004c02f00bc180004136e4db801201000b802c042001a8bf8032003004c0340098081006805e017830000b00d002c040401a1e789ca0c0004802c00a8900007806801a030001400bc02f06000280140050100044c02c00b00090068054017a00011200bcfd001800164e5805a030002c02f00bcc00007005a016980000d134034a01800201cc8732030003c027009c030007004e01380a000d134034a018001e4e613e80300044027009c06000815a201500a000d29d002a00c001c015135e102004802900a406000995a2568808010c1300a0201800204e504b20300040a0200a80210081394015008201000b002c00240244da802e00408409b5005c0011080850214140001210a0428500002201a004c800804402e00990080088052013010200c00a4026022001855ec59404400480340098081006097c25e801201044f913e2800024013002e000884003400d0c00007805c807901000f00b8f70202001001a16a2400803e2b712b8410008a2508938100113009c02701800164d78050200044402a03a4090009003201300041138ab49b01040022890961e00c003c02a2c3c018007961e58780c000f403cb0f012001e4d80032401002111a00a00480060058016020801100980260c00028015805610200400260098300004148e00b810021200d0026002401a8859360044004802c29d0048006143200c8104012270c01d202001e00c936e001804c07e0064006009804e00b804020e009c017010041a017805e300003802d00b460000695a2015004010c29d002a0100218014005003000450ef43c0060007805514b009000f43a89eb014001a87413d60180038a0f27ac03000715a64f580a000d00aa29400a001e017805a030003c9eb00b4040086a1bc86e802801211f402d010021a23f005a020043403400d018000521b6503010011343550d8005002686b135e10004489eb0ec440008713d61d8900010e27ac9eb002401c1d88762600003802f09d5400009805e23b300001200d0034300001a23908e2004804c02b00a0600008005201a001200a00b802900240144db936a1020040a1426bc1040088058015860001200d002b30000204db0050280004402800a00090070050014001200f00d0034002401e01a0068220003c9b226c8040089e73a22b108000f00b802e03000180151396028002c02c0540020086006801a208001100d003442000221a6802e800084c3fa0c4100100882fe188201001127349c3010401e01ec4ce000844c9c3009808100744c821c100201229d0017010042053a002e040084003400d0c0000844bc0d6810200e29d0026024001c21588560c000389d400b0101007804c013004201300b002c00840264ea0032081003c0194180003007938c013001200e26d402810800204da8056200804002b00ac021008136c015844001000a802a0180020205a08e00480389b02c3c005007803200b800421000d002e00240201d88762300004003400b800900793a800c022000f275002c044001e0158056088003c02b00ac0900080050015880200a28180d811000264d900544008048a473dc0040085805c0148480008281801901080264d9135e10400489b226bc20100906de00c8204013065401702004260138032011004c02b006400a00995a255e804010c2818a14020022656894e8010043002c0064022007005e1f3804011028189b7012002600b936c0000c4cad127d001800686de00c808401300bc01700404260150054002804802a285010100887d8015001200f00a09b0010401e014135e02080449af00a04400088050014000a01126c802a220002456893a6010043002800a002100815a24f4803000d00a802a00500221ee002e00408443dc005c00810995bc015102001100b802e0050006014005828000349e92b4c018006936c015848001026c802b00a002600c9f92001804c9ca005c1001070054015840800c00a8028101001800c80500010444a47009c8080090058016000810c0098017010042656993d200c00349b7009c0a000815a64fa003000d01f807e060002601300580c00034fa327a44100069f44568102000d27a4ad1006001a1df804c05000303c900b0120006004c017804010c00b0026060001a58a95a60440034c423e480040860058016180000c00a0017020042000c802e0010850a18005c010109143000c80440120ee03b814000261dc0770500004802e3dc00180040054015008011200b802f00a00101d88762280004c02e3dc00280041da6769806000800ac02b00042204db936e300004002a00b8001088005001400021103d94f661800026016003c100042c02e0078100084004e013806000b0e7039c12000260150054000843002a00a80010868054015002010d00b402d00c002479a9e6a50000483910e44a00009004e013806001100ac02b0080218014005000804349b600ac20100815a6569802010d2b4402f008021801680580a00044efc3bf003000913644d900600123bd09d702002220dc005404004441b800a820008783b40ed0010112272802c044001c4e500580900038ad1286428000915a2171050001228509d70200222016805a0a0003002a0064022009008c023000a01300a80190048024023008c00280489d700ac21000793ae015844000f0d9436900c00221b286d2018004c027006400a009804e00c800c012009c01900280220138032003004002700a803000817125c480600122858a1600c002201780561100030e9b006404200881560b6a0100103a340190108022015003202100489b2281802800980ae4db802011300a001900280205018032021003402d07b40c000886844e5084000f26dc02b22000204d9005440200489b200748080091cac72b001801300a402900802265118028040803003000c00120090028515800210c00cc033003002851580280208024014288c001084945600a010200985a80110180024013004c006004e8ada2b002008a16f45bd024001385b19fd010021e5208054402002e16c67ec0400879482015101000a26b801400440130b50022050004831400440a00090062017001800900a4026024001c0490084006000c2c40c412000060066019801801300cc03300300250b119d8402004801400a400110480280150002209005016d00042120150054c0000249b200502010090054018a000212377402700480146ee004e009002c02600b8088006005c017180000a009803102100180188062600002c30204b4020109135e4ea020011100a8033012001e4e69c30012004c02a00a80120078050015840011000a802b08002200140054a00004002a00acc000050056015300000a00b002b0c0002601505dc40004249b226c804010985bc50c82001120b78a1908002240138054002044802700a0004089935c55580081120b609b20000624015005400204489b600ac2000880050511814001300c002a0010224014428a50000409b226c808010980600180048012009c02700900270a005bc008042402c00ac30000a135c013802010900c00300090026555802800880249d30050003006002800a800210c009c027300001416b00502200044a7629d8012007005a00a900010f009cd5e204001c013935c408002403029d08020070060018180001084bc1ad020801d430858e802002e86000e900800550ba0fda00800ba17021240200144e7955200600449b200508010090052027a08000f00b803100300220170062006003c02a26bc2200090054520800821027e402c04100164fc805400408409cb00980880070052014801801300b802e003001c01880620060038a1300a800410814ec013010800e07c8b10003001e5a884aa006003cb1000a800600796a2015001400f009c0270300014016805a180003c02a29d00440061364015104001200989c30a0001c01313860c000389c300980820070058062001020a0044a2400804260150028004804803800e0022009805000a000a01326d802b080042001c0070011004802800c40200898050017004011326c8da000102264d91b3e004044cd9c366c00c007004e015900400e271801400840264e31538012004c02a00a80140070054015003000e00c0030003001c01500540060038a1900500410091396009902000e26dc014000c0264db84e4040044027109c418000984de014080401100a8ab908400120151572208002682765f9004009d04ecbea008013098803042000201310060880003c026009800018497145030010213009812400280264d78022210004426a275018000984d0016000410a09a002600082140160188005004ca1400c004800984c06af002400e00a802a01100204d8161e011003c0310050011009806200a002201200c401400840200188028010803ca4600a00041098062018b00000b00b802e60000140151432020084801400540010891496008800820ba05a8150030006697802808080449af0050101008804c0130020210091c014010402458814da0440028b1000a8004107805201480101102860a1302800200140050006004008d086c00c007955250a0804013273ca1410080260140028800804594700500090090066117008010900a4029001022050c1a0e0500040a1827e40a000800544d780480112904a41048001e52094820500040a160050401008955250a08200132818014000c0260140028008804403308b8040086004c0130018003275002c041001e0150054006004002900a400c00793a8016024000f00a0028003001e0151364006004802800a8c000050050015180000b26c802a003002451e805600208489d4004c10200780560158c0000f275002c040801e4d7942c00208460870840808009410c10790080123324014010402205582da80100401ec0139400008997400a008201126d802b08200204db00561020040a13009800410803f800a008201126c8a0600280264d9005c41000480290050011008005200a002200f00b002c0900016013004c120002c9b200a8808009136e015012001026c802a240002400a002a00084401da31ac008109005a0f2802010d0050017000441a00c802800180440190050003008003200a000600f0064014000c01c0140032009004e0598164028009c0ad02b004801300a8019008802302b140c210004205628648200080052014084000e00a4028208001c0c2004c030004013000ac060008136400c90040122b78abd00a00224fa140400c0044019005000300a039a05a018000c07340b4030001a00cc054001084c9b626d460000803964d786000122af4abd00900213e80032011003c0280050081006321400a200200f005005c00042180db002880080401b6005100100700520e024000039f241c14800006016805a600003c02d9f180a0006140c00b801021330f4c3d180001e00c802a001044802a06c480400183640d8980001100bcad102800184e180540a0003c02f00bc108009c05400b804020ccb758f8420002196eb1f0880003c0290065002009c05c00c804401103a001920080200c60322420003418c063c840006136400a000a01200a801400140240140032009004202a006401200893a8016021000f061018300c001d013941e0440046026283c088008404e50781100138098a0f02200240158032041004016a005c004109805e01680c000c00b402d03000064d91364030004802f00bc300007005a016860000d00bc02f02800060ba02e60300030172037c30000682e406f860000e05c017000500260b782de00a004e01d0134050006805001420001112f98be618000260158050300003802b00ac60000680560140c0001300ac028180001a50b135e2400044bd92f606000098052015a40001200a402850000225e917a6600004402900a1400009805201530000128060018024001d00c00300880038167059c01400993a84eb80c000f00a802a018001e01500280088034ba1057c0900080056017844000400a003202400200140064088003c15c056cc0000a003200b800421301bc06f0420026ffc935e2800031ff926bc500007028a0a28210013031801504002260818028040804c0310054008089805600a80003132904a1300280145031428041004c02c0054008087148253b001400a00b812f0028020503136e020084c9b6005000300994824e7800820b031801501002260170028002804c02a00a8030009005450a02200110098026008801c503140c018004c02a04d401010780504d800a000f00a09af01400224d90056004084cb4c005401008993a800a020200f00a802b08800140150050210002802800540020889670018900021226bc02814000224e6802a020044c02800a00300079364015108001200b002c00880140130028020804c9af00a0480008948251e801400a2904a470010416014005000c004002c00a0500008805401500480110050111000442200a0222000884caa900a8804008806000a010200400a002c14000165239496002082c02f00bd8000070188081860000d00bc02f600001e0140050a00003402c00ac300006805e01780c000c00a802a0300024079804e21000440f5009c4200088054015018001101f8a06044002650301ca014004c02903b5040006004c4f4800c00d00b09e9001801a0148022800082c0290045000105143000a800811228600140024024062818a280004c0c50314a00009135c013802800900a802a010042454e15380060024abf2af85000098058016000421100a0028000842250a1428280004402a009c0021088054015000820b00b001108004120188062006002403000441001060054015000420a00b802700600120500140300004c09c02704400098054015000420b26b802a00a00184d7004e00c002402d00b400c00914f453d1400012025809628000240188062006004402b00ac0081050050014000820b26d802b08080205259496002082ca4100b80081053f1050a11000107e20a14220002403780de088004df8526bc500006bf0a4d78a0000e01a406904400260158054500003c05726dc006009805000a0012010280c014010401a017805a0300049f76273c048006beec4fc809000d7dd09b2202001afba136440400389b600ac210008008a014088001000b09d7280001e016808c0a0004802a270c0480079386013011000e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (55*i)) &&& 36028797018963967

private def growthGroup6Data : ℕ := 0x35ba0078800088805200f200800800a401e4010016014805480080384b10e5d00800709fe4f5a08000f12dca03420001c014a49080400404b11aa500800706764bea10000e00a4ac04020008014a08e80080404db1d3d002002079c1dfa0040049cdd83720080080149ee080080408ed1e3d00200204004c320040049cccf0021000136a5076282000367313c00880004da921d8a10000d9cad313200401237b13d6800802498527ad0080048f8c1d8a08000926103b142000136a4007a80080342850ec5040008050a1d8a1000107cc0edc210001ef9798dc4400038983292d0020020b6697f90040047cb8b14240001a014807aa0000407e200b90800070fc4587a10000e7ca8b2444000104bc305c80008489722c3d0010076b1369aa0100080aa00304020010154005c8100025ac49c65002007be20c13b0000107c3802e60000200152490404003c02a4920801007be1e01a300001000a40304080011942b04c401004042815c540000202d8f85a01001005b1f0b4004020f8312a08800039f041bfd1000073e06542220000e1e1d587500001e3c395fca00003c0f500a9400007b586c0f100400eb48f280400801cf7e805e8040021efc00bd0010058c94780a010010211403d440001620b876282000487820ec50800090052823a00201200a49cb410001001493968400022cd524b1004005d9d8c08200400400a4030400401c014807a802002ece8564904000959ccac9210001200a4af9404002448f95f2801004802915c50040098f7737a2010009115cf7060000080684de281000247f83dc10080080c5801528000107b4d03d2100020f68a07a44000404410ec504000808821d8a1000100ac091b400041215805708000825ec92728840007bd904ea110000e119dec44000224f61096a900002491828612000048052ac9200201023f52484400008015300240080109182be5200004bd80503300000800a5ebf4020020f5f1e00400804802a5ff48000893d780142040008b314aab4008016bfcafee2040041ebb00a900400900547801010010b31002a4000420bf72fda200802c43224450800070d80486a00020b089010d4000410484076288000389080ec540000492101d8a20000f00a524840040202268762820001044c0ec508000207f4823a00200405fc9cb402000847f138682000108fe270d08000200527b8200200410c83b1420001c0151e004040011eb05f59100006cd84be91040009b2897d1400801a014805c8080012ca05f45002006805201a202000415d002a4004020f53139e4800021ea55f3c8020023d46be6910000b00a4adf4008009922af9420100200292b7d10000587fe4d7a0040087a857c5200801b64f9df8400804459d15d1008008087c01a204001100a402c410001192116d421000244fe15d500100789fe2ba201000fb2709c34800024bdcaf6e10080240293dc1001004ea4400f2008013d48401e4010027a8faf6240080448e30099200004092c0152100008d4797b12020022470948e80200203fc00a90800043d2600f100801123715fb210001646da040440002c5fc00790040090c4000f200801200a401e4010025917af2424000442d95e8880200685b2bd0904000900a57a0400801a014af3e810002402928910020068052568204000900a57974080018014af2c80100308c8099500010411900842000208161801e4000216071007ac00002028b00f58000040c0445fb00001179b88bb4004024f37117680400480293dc100100900527b82010012b1b668b60000242ae15a08008026c6c9a2580000900a856820100091d8ca06400402438b3ccc800083c71679950001073cc645a2002012798c8b4402002438b4d04800083c0290ec50400080e2d340200020e00a43b14200021908aec022000432105d80480008136478288020107980f002100020015138a4040042c610ec5040007d8c01d8a10000e7970f0022000202eb80d4800083008f0075001007811e00ea01000f221ca23404001a44294468080035e4b26f8c00006bc944df180000c21ec2e840200120561628408004423179190080048462e1120100047910ad020004193352e92408001035307b520000700d0015200011178ed50c200041224500548000445e372888802006ccc8ba090400090db81ed480001d8f72e102100031e365c3481000680545681008012997cbff084001ab99ae62208003972e53884200073c5e01324000125c9d726104001cf16804c900004838300a12000083844b8f900400c78b00d4400042161dcca24010032c3599408020063c4a568104000c17a4086400401ef1381a880008445e9195d0010070b644f5980000f147ca03300001c0148bbaa00004c9b25c204200063c48b86900400d2178a0f4080019a720cae801004ac3300a90020095865618a01000e2159703404001cf0e69c2820003ec235bfc808007e3c2b7d901000f78589c640080256115842804003f1df5bd88080073c2a4e6a0400127851e11402001ef093c22804003ac1f98f5002007d83c014200200e17ac9c66000008427adde400803ec165bbc8020078052014200400fc7696f2202001ef08138c810004b70ec7608040091098512100400d2128ad020800128ab257e20100356ed5bac402006add4b748840009c7496e310400202c4907e810001083e010d02000258258e6202000e1b50027402001224a15a280800242cb20fd002002107c4d7200400477ec9cc210001131314e211000256d95b484200063bf07a5920001177d56d320800136078d9ca000044552150d0020088052284300000e20c1deb400801a41695a0410003082c289080200637f06af2400012986cdb22080023a691abc810004863d9865002008805201430000090524028600001a2f5805080400385eb00a10080078c68018280000e00a4b17400801da688da2800044c2d95b04810004e9a040fa0001132098a24200801a41195a041000242d95af48100068c6858ba00400c5ac0e8804800129001780210002402900ad0200048052501a04000c0a2c5e850000095ff4c0c80004400296fa500800701c42f3a800004d328b0f4040020014cbfca00003802997f9100007046200ea00200f00a65fe600001c014cbfc900003873100c1080002046200ea01000f00a402f40400120e993a84400032bf297e08080048e3450a201000d7724add22000181ae0054801003c04000a9002007d7df8d2201000d0d7002a408001e0200054810003e5f15a708800020d5c50b201000900a4a2b408001c40413ac4000835dc29798802006cbd85681400009201e5eb500001a4029364c000040803273501000681c6015a01000d1de01ed480001cee0162c4800049dbe2c58c000080cdc015a08000d038c7f5402001aedc9444500003a5e129a89000068228014200020e03c0aab200801c0ab1556401003ddb83178900006805201520002111e4168720004223f7805a880002402900a90100088f20b4210200111c680264400012014935e804003ddae273488000480524d7a01000e76b89c621000120a38b1090000480c000c18000080ec80183000010af547b241000095ea0f648400030153275108000480520182040004972d67c20800203f4bb3c81000481471621400008bb425ae904001010305d0402001e3ea806081000407e32861008009bb40b391200012af2d67421000095e52ce844000307d8286110000982a64e52080009094c5cf402001c0149428810003b19059b0600007631e6370a0000ec634a6a120001c3ef2cd280800386b3599d0100073b327a8940000f76609b5210001e01480588080039d9726dc9000078c7a4d7a40001007ac02841000200f58054840004002926dd0020072cbeb2e840020e5965633080801c28b161e808001047929d1000108cb58a7b880400476509ca204001a3ea805480008380292b010200073b20555902000f1f314fd4800012014804cc0000247d3270d020004bb1a501100400400a40304800024014805e900004802900b10010020052015a00200400a402842000103bebac68040022b981ef502000484678a9a100008ae3a59748000215c6cb309000042b849661100008d7052cba20001100a402f40004120148060800083434600a1002006868c01420400090b5450c440001e16a8a18900003c029280d0080048052924200400f1e78a0342000123994b1c840001079c1d1d1000078e34013201000d1cca58b42000083ca8e8e900003c0291e510800020e34013201000900a4572420000829e804c80004202dc961100100900532c2200801200a402a4200011a39ba8e8008048775751d00400900520322002009195402c4004022206805488000440290099001008005201520020041e08af9200402201480568008040029280d0020090638560200010d74e89b022000095a91b524400021d3800a900010956a0555902000400a402f400801ee97a4324800045d2e3c64a00008569e0152000112ad380344040024b06ac182100025d2c2aac900008d694e92200200e00a4a0640004243b4005a880002476800b5100006cad04fa880200f1d98ad020080232b32bec480004402900a90001093a3c50a1400012957d5f1100401e3ae8056801002c5c21a710020073a3401a2010011746402b400801c3b09448410004713457b4500007e266af48a0000fc4c95e3140001ee891386a000045d1100a9001007d68658b200011300a4b14404001f5a12724400802c6c7576d001005caa2aec100200ead0313040040163ad2bac800802e55157508010070052015200200fc4b940620040162599360800802712d4d0440800206fc6af2010004c4ac9e210200103a90ea2801003c7531d41020007805203f200020f00a407e408001e3a7236e410003dd0295150200040052398a0400101b1cf68400401e34e8068880003c749561d0020080052ac9200200900a403040040203a11404800042473e00a908000239f2add910000800b03fe440001a013005484000200291cf1000107805239e204000f94de5362004012175962c84000344822b408800020e6ead9904000f73d050a440001e1c78054810003c0291cd5000107805239aa04000f00a4734400041e014962e80100100291cd1020007b9e2ad7120000f1cc11d9208001e16ba904401004072d00990200048d18807900401273b802a408001e0148054801001252594902100022b486370a0000d568d5a108040120160ce6880003448515d1000107b9d04d91004011173cadf44000115969360410004159139f050000439c928e100201110c09d4220001001480568800034d7f945c2000842b16ac504400097384a032100022ac4ab0c110002438900a92000048e2c38aa0800091c50a2440080083890058800803f10f2d28401007ca20ab78804004943cdd4200401c2d08056804004250d55b48100080144387a02001100ac70f4800020015138a4020049cd02890802005b9a0607904000b941d56210800172834a0a41000302f41c3900200701e04eb100400d940155c10080175912aba40200483ef9405800004b99c4f5a08000c93fe4fe200801817a0e1081000380f0275882000485c450a202001016d4d5e40080182da93d6810003068e00a91000070d1c015240000e00a49ae400801a01495a2810002402900c10400040052017a080008ac7452c400401c01515a041000246fc28908020068df6568104000900a4d5e400801a01493d6810002553d54ec22000623e0a9d080400d54e15371080012a9aaa68101003002953f5010004b96ea94100020dac40ad0208001801493aca00004c1a100bd002006561a372a02000dac306e540800180148dc2810003344400b5000109560e015202001272b4ad02080019582e1c644000380292b4d0001060054568100020c1b68a16480002036c942c900004054e936480010601e186e1000209ac0cfae2800020fba973e40100314ed537c4010070416013a00400f00a40e54008018015144440800345b500a10200060052013200200e933c9d32800012e4e14468080035c9b5394c00006023c013a00400f1b3ca22204001a0148d9a80004340291b31000084805256fa00401100a4adf408002218b0a1884000446bf1431100008805258ba00401100a4a0342000120149406880002402a3c0082000880548da9040011533d4ce1080010359942c900002c4ed13b5002008810e276a00801171fca6a2200012e3f939a48000240292c5d00200955da015a004012abb24b720080220151f52404002002992d50080040d5e286210001200a64b340200103578a18880004aae192c48200088054a5f901000853064ae08200100149406810002502443dc22000485ae58a104000e1010b14200801d861c952210002002900b1002006c9509468a0000400a8ac0210001b860494a201002002900b1020004c9489468a0000400a8a022100012014805080100114af2a2850000455c8353200400f0898028400401b571a01e800084f43413b50020098052018204001200a0f4b500001e0149e96a00002469d280d08000429305450a00009009802b420001aa4b2928200802d48a52241100020d36a48101000800a469840200100148058c00002649127189000068bfa560210000eab8002a400402405215be80200400a42b7d004007d5b8015200201251e248b0220010a3b28e6041003002a289080200680527b8210000dc2a946c120001a571a8ce201003146528bc4200048052569a04000c5191462020801a4d9156a201003945551500a00048d1c568104000e516945e100801aa2d28ba210002415800bd0800048d18512100400e26c8f19108001d56cc8f48200048029513d800008c8f0531100801116cc02a40100240140054a000046ad74c80900007881c780108000d197802a40100222c3141e840002062028910800040cb056821000081038f0021000121ef941e840002246d510c401005b8b2568108000fdb130a220100232351cd0200802601d26f880100580884e32100008021c0284200011233264a200802c6843c00801007c8c8a19880200b7154a24210001ee2a00548200049429509c20800755a80152080012714402a4004024a122844104003aad300a904000938a00152002012c26c9ca2010022dc79394802004802928090800070052560210000e00a402a408001c01480548010039413504420800707ea260220000f5030add1100016162805688000345c800b100800448a0a028210009501d3fa090001a015280c400803e44d42f4280004e126981880200b00a8f0020040212252802204002467a5008a000084890555900011000a4f014004023223201e404002467718191000088052016a100009910cc7c140001184827fc40080424414fe840800480549fd900200f90fd2c40804017847a09a240003402919c508000748789f6048000890ed3ed108001201527dc400043d3dd4f70100087b8924e7908001000a466d40100203370cda90000400e700ad040004081a780100200b4f3d3ce088001321917fa201003402a289c8020075598569a040009ab3002a4008024939a790201003b4290045010009e850008a020013d0993bf20080220d4004c90000276c04efc820008b87c0089020011d0893be2008025a10a77c401004847700a90400048cc8016a8000090f2c02a4200012332004ca00002465500450100090b50008a02001200a4011404002583fa74824000442154ed0801005842a9d9901000800a53b24004016014a76280400200293c0100100580524e2a01000800a53a94020014014a750800802864e15690000848c9c0eb200010900a50c740040242780022800083409300f580000488f001eb000009180863a6000022e0f8c648010049c1f18c90200090052542200401200a4a844080024317140c801004aa9e90258000090c544e2a004008aa764076000024314938a8100020617705d0000878c2ee0b200010e70506274008024e0a0c4e8100048617900500008780522862080010185e3ff400021c0148a1884000430624dc044000860c29b8090001026c920f1008020e081448420004002a289080200800545681040010aa4c50c410001f5490a188400039c0c289088000826d49b5880200b4da93681020011b5960ba408004860a3c008010058c124e290100080854f00200401610a938a40400213654d8c401005a6c29b00810008c158c091200020014a01e80080280292d4500800526b49ac03000094d65355100401c303005680800413574d4c180004a6ac9aa881000e060002b4040020dfe148c400802dbfb29188080046d62008902001100a52484004026014a490808004c5ff4d1c801007841a9a3100200edabd3432004022015003e40080285f927148080050bf0780100200a4acd33b08040142598068a000038029403d001007266c999820200b17d1334200401c999265e08400205f24cc08080071b90994880200b4828c761020010df69364400042c40e46e0800085d4ff5402000108178450c480002553fd4fc80004200721431200009061c286240000f0c3850c480001cdeec78c4000421bdd4c608400078bb91e210001086f80a2420080242edc7844000421bdf289082000954f153ba00010801c850c5000022deec77c4000421bdd4c5c8800070bb250a210000e1439bdd40002101522626600002402a8ed48080088055b56900010803ec9d6204001a014ed58800042002adaac80008401f64eb10200098ecd30e20100201b90b94802004402b1729200008005456810200126f44f00200401ade8949240400363ad4c044080054758981101000d0ac021c400401c1bc13ac400802c5c12851004008475097d080200a8e9d2fb200401a1580b7e8040038378275880800402ec4f59010008a9b92f520400242de005a80400202508e8580000437964e5a08000ac0cd2f31010011536936441000385b5411d0010050b684e5a01000a16cc02a440001c2d980549000038029431d0010058052520a01000800a402e4000211535076280100385ac3c008010058b544e2901000800a50474004016014939680400212d14b3c208005259c966080200b4b292c91020010962a588100802aa6300a900200907687b820200100ed0f70404001f52f805480100492b98e200a00049b9695b880200a4ad52b20204014956a55004400212ac4aa82200049b96954881000a29112a010800131c1144842000200296ec10200048b28dd7a40001000a929c2080012188c6fa800802dbad482882000754bd1be204000e00a410c408001380e1ea2202003c3e200a9040008067e9431004008136128620080102c595be8010039ba92aac8400058b14016a00401000a40304100016905241e201002002900c10200080b04dd3a0001080b10a195000020dc9c6d64100025b9115ad002006b7202b6200400d15b0f00202001a2b59e00400803523c2780900007b71656fa0400106e24adf40080202aca454410002c56028614000078abe50c300000f00a49e940200100149ee0810003f3f4a8610080040ab29151040008489d2260c0001f1af1e322400041b7b27a4804007b6fe4fa1008010a8d89e9200042090924222040023008c00c8010058aa1801100200b8d5d21c1020010ccb13f0400802f0068d54402006a43c6ea0820009c012353108001290d2432202002c265485d002006821090a20400090b64a24200801a16c95a04100026fff8d3482000646984fc100800b0f14522400801a0149456801003402900e1004005dffb1a4100400c8d1d20a20800120780070802002cdc84810402005dff8900880400c082920220080179f54684804004815800bd010004805256fa01001200a402e408001201496a281000240292b7d020005e7cf511204000900a4b51402001adb595a6800802f3e66da9008009039e017a40000b0fc002f4800016db423ea600002c02914a5020007a3e08f70c0000d6d9ca142800024db313646000046a2226c88200088a3c8f190100090fec02e420001b7fb23be2400035b63476480200636c48eb104000c6a8c9f82080018c3113f04010031b61474880200600520152004010a8763274020020014804c9000026a1c8c950080078052016240000900a40e5400022401795a6810002402900852000048052568201000946fc9e0240001f18f1c1e440004429e14210800095fdc5910820010cf8402b420002518d2352208003aa162850808007a34c8d10840009a855b5a402002518b233a204003aa142850810007e7c08cda20000e065d198404001a0cba32e8080034029288d010006805227d200010ccf6d199420001ada913948400031b51270d100006369e4e5210000c6d389c344000195038068820003c029288d01000753fe01a208001013b8a4b42000117f2a32a4800049b41464c80400953d3b4e9008012a7a118d20040259e4002e40008444da45e108000609388bca10000c00b01b8440001ed9b00548800021b3400a9080005805201520020116cc802a44000160149ee08040035b2d3c00c0000580527b8200200d6cb49c530000119e2002e400084449c45e510000609b48bc220000c137c02a480002026c003240100200290065002005805200ca004008a75401e40100259df942c802004f3bd28650040098052014200800800a4f4b408001e01495a680200229d01355020007539e26aa08000da7404d4408001d4e789a882000344d328610100068658587a02000d1348a18400021a266961e80004341d527ad040008677006c2020012da691261400017b4c1862280002f69935fc500005b64000ca0040124559109110001a21d0050800043002a0064802009005200ca00400c36a4f3e108001c0b30050800043114d0064202006005400c900400c6c60a02208001cd8b939442000341d527ad04000783aa4f5a04000fa6e802842000214dc005084000429b511b1080008536825fa1000106c3d1344200024d8722688400049b0c00d1080009229000b840020d4518017080041a25a004c800043a9a900b92000095f764ec082000e12e913c240001f7dd227420080384b82b65080004227000b880020ea69402b42000214d2457c44000304b526d8900007d34601a24000128aed13620040162048834a00003c4b0377108000401c60c4a010008038c3fe40040161f29bb880800442d312b5000086b6037d9104000f0f94a474040022254c564808002c02906ed040006360400ca0040130cb1125404001ad80df62420003c0292b45010005895056ca0200110938a4b400401f15522322040035af8005c80010835e688a180000fa644ad042000257d32212204003417800a940000587b0016202000b43f10fe100401a87e17fe200803402a43e080100700544ec100200ea634ad0300001e0148054820003002900a90200060370244a10000d6b9cea3208001cd7321e442000341b806b108000735c85a8902001143880190408018d71802e400083448600a9040007b5bc00b900020e120402a408001e0149e028008028029292d008005452086e100200a0fb402a40002220a3a1b4804002838743650010055300d6a2800013a5fdad360000259d3c508400043402a3c0080100580544e2901000800a49f9402001411d1430880004c0293da100100508e050c220001311b8f0020040142334504804002802989fd00100588cd140200200a00a627f402001023293ac9000042970be4900100544f97c6900800800a402a40040140148068840004802900b9080009358201a2100012a58445d420002422e140c804004a96011650400095f1877e108000f42f10b4102001f7c51df844000390b642d040100780548589008012a5689b02040016d5e0054802004a26d429c80100883704e5a00201211343b14100022226076284000443fa00f5001008c4d084e101001106e10474020024014a08e80080442a800b54000040874013280000810e4abd40040240b90058800803294bbdf908000767294a3a10000e422d08a08040168332080440003802926c10010070772015210000e00a403d40100261dc8054820003f39241f084000900522152800011a5049d62004022d55939a4400041aaa26dc90000783af06aa400008108002c4020018210804c8040031064418c240005b53e807920000e6aa2f7320200197b920b6100803c41b27e5100004354c82b101000e054c02b4040016d52136c4040039aa13bf0900008c490826880200b6a88f00240001d12313ac40400201972759001005b54277e140001041150440804016d4fa086400803a93c3dc1040009d27820420800136a68a142800024d4d1364600004503540dc401005a06a81b081000800a903120040140151910404002902d40ac201005d2720152010012409d026082001149c00548080049a933dc102000835267b8204000f00a4a47402001149b0054808004a93500a90010095ecc64e880201003a4b0f420001680da032080802d00a4024108004351e695100010d0fe402a400021ad47200640400303f42b65010001a00400c880400e8891001200021ad45002e400084b6753ffc880008b51000ba0002120540019400801c118802e800084a21c2c6c808006350c00c9004012bd64fe31010020014804e80004400290fc90040061ff400b880020f0654017400041e0151712400803c1502b65010001b5066ea900010dbd54b5d1800020014805e808000c029009d0200058052013240000c00a402b42000187e94422202004002b009d2000079b9079f084000ba49c01940080246e41da4210002c029009d020001de825808a0000d69d8fd1280001979c1f9a2000436f3788244000869f966eb882000b69acb6f2800024d351f946000046f353f2040008680524e5a020012075402748000160dc16f4408002c1202758a000059f7e7df0a000030f543d4420001a014948e810000c0292e250100059f6c7da04200033eccfb10880006014804c8020032f2f005c400108022a4e6910000a2b8cfab18000181e80054804003691d87d4a0000606e44f518000110f3002f48000181e3805e900003291c005c800108b4b2509904000f35fcf960840006014957a802000f38000a90080090294511102000d87aca6a1200018d2b136c404003402900790000868053790200801000a401e400021801700408040020029bc750000869f027bf840010d69409b521000227ba1efa1000431a4c26d4840008876cd27a0001113dd0f7308002181da349c80004303722888804008b4984da9100011d97c9b52100022d259ed44000441a463c00804008067e7b4110000d04d802a4010020014b46c8040020f6229484040045e1e00f0808010a410f37500002347f8722a0000468ff0e452000095e16537890000ebc18f2a11000201c80056810003365b00788040089488788881000800a4f0140040160149496804002002900a90000868052015200010c0dfc019400802577f9dd6300003e8f42c8080400906e44db9008012a3c8ee2201002407513ac500003018127588800065df476b8a0000e06e00194008025475437c4200041a2636a4810006d1e10dd10800100dc4a16408001e09b00f68080035a2836a4820006344e505908001086dcedd204001c1b8037080800421b53b7482000706e00dc2040010a3ba1b3440001c0ea95a280800428ec86c510000703aa568a04001001441ac440001d4754354480003a1ad2c04410006b24276d902001001b8a16404001e09b00f68100031a262c008100068052017a20000800a402f500001001493e884000300292809040006343855e90200030d7402a44000190d118dc200803a8dc26d880008783700dc280001000a402a40800201a8433ca0000400292b45010009069f0ce280001000a4ad14080025468c332500003c1b8288882000883705111020011a33cb4a200401c01495a280800200292b450200041d2000c840400f3a38e9d110001a74e1d34220003020600650020081d1c746088000da33a07e4800024014b26c800042002982290000846c8e504880800bcd6ca0b20200216c413cc202002f35a6165400008519a0162002011a33002c400401e1a18054a00002c34300a92000059ce44f9060000aa3209c522000257709388210002eee02790420005d184015280001085fce6910800170bf15a0440003833f00a90400079cc10bd0408003399ce6404100060151cca4040034e5d396c2080056c8d76f9010011d9109b22008023b21936440800468bd0044820008ec8250a1004012d900a142008024d011c92420003c0a50045020009063400a2002009092c0144004012125802880080303202a11000085063400a200200c09359fa4200006cfc9c924400038136004502000933f10b4210000ea29401140800240148062804000c02900b9004001b3ec4d7201000367d89ae4010006162007a900003002933b1004009061e008a00020ca2500144004024153005c801000c2a600c5002001805471b900011100a8e3620002230ac002820080240b30050801004805200a200200c67900142004018014802880080268870045020009666e50b2040013ccd4a194080026014805081000240292a710040070052536a04000902bc9af6000020cf11c3688000459e238692000085d78706882000fa1f59c7400042575a1c1a201003c02b0b9d2000084290702881000e6718a24200801e0741556404003eeb63840c0000500520183000010850ca30100801cce59b1a404003c02b0b852000083394511102000e00a49d3400021343a338e80008499c6289080200701d04e9901000e00a402b50000140148056c0000280e82aac80800704a2015240000ebab0dff2100015755935c4200028029005500008782c2169a020009058425b40080194355d50840003b326a1990800071be86f9840400c37c4d57220001c014936080100380c600a9080007005201ea040013031802a410001f430858e802002e86000e900800550ba0fda00800ba1702124020014119161e88000282c9283d100005011a4e1a00800b08009c34020015991807a880004b62e37344800066c5e6bf890000c00a410c410001ecd880288008048dcb3610408005005400a10020120ac002c40200141580058802002cdc82da0404005c23063b840800e35100141004020015002840080419a42c40804005b3465a8901000a043ca41402001c0879482802003802a36f882000950864d8100800c666c02a40800250871b6440800440e835790100095d18657890000e03a0014400402541cc214420003d8f236a4804005d07b083108000f0524a16402002009b053a802002d99936a480800533304fc108000f840cda8201001c15081d0802003e10136a08080070542074201000fa0ee0ff420001c0879482802003e83a83f5080007021e520a01000f0a6812d420001d41cc1ec440003a0f926d0404005b32e656900800f0a7ca16401002014f053a80400298f226cc804005c1e90719000210cc6c296410002307941c640800428370a55040008c1e10779080010cc7b31d400042214b1b2040008460ed83b0840008507198ea0200110a54d90204002398d1b3c420004427528ad0020066632147a080011a0d428c4100022cc79444802000c2880a1d00800181261432008003663ca22402000798a9b204200044d89362c4020051b126c3880400a00a8d83200801601514e0401002e82e2918c000073308512900010aa09d97c4010026cbb8058804004d97a35e088000832ea6ba920000f65e6e7d2000214cbb004c804004c108835520000480524d93000011b9e8b7a2040014cb9955648000459732aaca0000841a04eb102000902649d640080190671ac0201003197228909000071ab86ad840400c64a4d5a200801c6ab00281008024029291d20000500525a8a08000a03a402a500001540c0054800084a81700a90020091a8800a880010b26c801410040230611a64404000c02929b5010004c180696100800300a4a4b404001212280548400028d203474104005b2c24da90100116580b10201001611303ae880003c243075910000781ba06ea20000fd85cd121010017b0d1a2020400280dd651d00400181baca3a010003037595840100070590028400802421782c50040060058015a20000f655e0af40200240180062801000c02900ad004007846c5c4940000a6548a462200020ca8948c480003f617340c404005c150680881000a6538b7a2010016ca6414c804004802700c5010001d0104d9100021100a4a4140100180149482804003280700a10001088452096a00010f03a00e8440001e0148054802003c02900a9008007839904e220000f00a4a4140100201124134880003c0292905008008500704b980001103a0a462020024074148c402004a80126c88001088052520a00800900a4a41402001267580282008024ce633944080018436509a00800cb91cce410200073fa8028800804e7f40051001009b27c619940001264f8cdf300002210883ae800082c02900ad00800780524db201000f084402a40004160148062804004802900b9004009197a00a040200f32ecca71100016665199022000281ec26c9400008840c00a200201032eccb911000173f740fc90000480292851800008005200a200201381eccb020100160468070802003207932c0808005040001c201000c81dccaf1010006c9a948c402002d93632b8808001811a01c200800b08000384020014c9a995a402000c02900ad002007991a00a0802011324401410040233f5805c810004810f292d0080054fce018a0400129f9003148000240e98056880002a06931b840200765e7718900020f07a802640002220f5005a80004401ea00ad00008783d4016200010e01a002c400021c034004c800044406800b500008800d0015a00010f077401440040220dc003280100459212b40c0000883aa023204001307541da40800260148032801003c029006500200700524d7a04000f00a401440040220148028800804002926d502000703084eba100010037c9b6480001f3eac0a040800101d000a9004001805255ea0200036458c5120400073ea409841000101ce00a9004001805250120400036454c4f20800060d5805481000320493114410002321d70c104000f00a402d480001ac850028800803e7c9071d200001836c00a200200e00a4084480000770a1880280001190230ec820006029400ba00020e00a603f40800193e180508400046e1130e4440002036c5c5280000e03a0c342010006c7f186860000440290065002001834c017a80001106949ca410001e0c113a8840003ae0c284040800265bac7da100010cb758fb440001f70596de204001202b0064402007dc10608888000d63c0c15210001ac7b98284200030029005d00010683180c6a08000d06301924100018c7980324010040029005d000106005200a200200ecb6402a402002201493ae810003802927510100074f584d7901001000a4014400401e01480568400036e012fdc880001cf4e02ba10000300ad8554800021700138c4080036dfe2b408100070052015202000d05b0a1950000233ce17ac4020044bd10060210006979e00c042000d00a4018404001c5e5003020800380290059004007cf3600a900011100a4ba9408001c0149752820003601180408800024f3400ba00020f6324ba620800185d19740104000cb9c2e3c408001b18e017a400012802cb14202000601602bc880003c15d006100800182a05c8202000f9e66df140200060ad0030804000c1590065002007cf305c49400010055002c41000096f816fc204000c15400ad04000202a0015a00020e9e59ffd280001e0a70050820004014d00a9040008029850a120000e00a402a402002201480548020042def005440008680524e6220000cb7b8015100021ac5f16da401002c0a100a9002005b17a5b5900020a04f8b1040100125b4802a2000439fee2da0802005b17200a1002012d788b672200022c5c002880080480c30055000087010e00a20020127f98b652000414c5a802a400044802900c5002008005209e204000ab790b2b10800205b00028200803c10300510010078054555902000f030cb104010012c59166a401002ede02d746000080052017200800900a40314020008014804c900002802900ad0800051606fed884001000ac031480001e59416a62040012dd52d40402005dba8fec080400b2d38b351010008c53155450000498a52d34c00008dba45a4880400b02640314800008014962c80200480e82c5080800480e24eb12000042cf8b3d180001207a8242820002c0292aad0040024f0400aa0001122ca0a3f1020008014806280400249b22c7c600008163c58e04080092c68b180820012014804c810002adc40050401008022a4e6910000db700b011400016c4b95fe5000029fc12bd8420008021256910400110418aec408001808115d8810003010026c108000701fe4e3180000d00a4028600001ac4615a044000380fc2b4088000701f606a240001002ccae4208001801480fcc0000318852b7082000601d455c908000c00a4adf410001807415a041000240292b4d020004ceea56d140000db6acad612000216d515aa280003c02927d10200060052008a00020a00a676e40800200148022800082c027006d01000480536d2a00020b2b2cac90800416c3d936a4200044ac72b1420010530d24da90800110308a14480002406030f480008458792b00800108b0f0512104001102ccab9220001605b805481000440296181010004956e55a884000c61b4a98200041405230dc80008280a2291882000830d24da91000119d7ca7c50000233ad012ca00004675a02592000095b22537890000e00ac02848000216c814cc220004004200ad0080056b8c00890400112910a43104001201494568010030029288d010004ceb0fc5140000f01f4028410002003e0054820004007a28509000070052015204001100a49af420002001480548080042d8a005c40010500524e6220000db6240171000415ae01412208002f2b2282c80800800524e1a01000d00a49c3410001b6c413cc208002f2b161654000084ea001620002119d3c02c400041e02e8056a00002c05d00ad80000580ba015280000b27cc9f20c000193a6138a4400048029272d00800680b2014208000d00a49d6402001a0250050808003802901150100073ee04ea108000c9d1c028480001e4e49390084003184b273c80010813764dc8820009

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (55*i)) &&& 36028797018963967

private def growthGroup7Data : ℕ := 0x536bc0052804803c03400d00300220428014daec014a01200e00d003400c004810a00520160058084803802919d45b0042401c0148058016021200f00a467516c0109007806801a00680110420703084401e03100104a11286fae818021400a439725d41090020a1c2870a1a060084050e14386f0030042001795be017884200900d003400d00c800a005c017005c060805065400d039e00a80081313eb207b831000e00a802a007980400411dc477005406080508ee23b80290304026fab92b24af884400800d003400d00e0002006801a006806100132a17d45bde060401d9503e9edef028200f11bc03410a00811058f1c01a0850020882c50c9d0c9b7220401c017805f94f001221300a402900780c008a00520148052411005003400980260288016013005c013006400e00a802a00780c4004005c017005888100109c3270c9c3022401cfa1805e017901200960fca0228081c0006ce7c0153e7e054003b5a6245802a004422801a005c01600121136cb019f067d00900693104c3eb3a004882403400d002d620001c0130068017011200e00d002e10c80091080068017086e004884002a00c803240240273954e5394a018801300bc02f00bc0c800a00580160022060083403400d002d0310016019005e017838000b00b402600b40c400589b2016805e044803802600b402d0310016017805e0178190013272cb4000a8105005805c0170064064005002e00b80320320026014be504bc821800800a49747c9810500580500150050700003443210dc9730304016127049d69b004600b7c6061d18740a200713864e19386051003982c60ad82a00a40124b511cc0171802004b4c49697c5088200712ce33a8068a040010456b4ac7a2600802169712d2f89910400e25a88e600b940100212ce33a8068604001002600c80321480012018006801708120040f400260099009002005201480520600450026009881100c4008013004c4b2002600400d002600bc10a0070060017804c081803b2829c3270b028802438a0068017201200400a095a256c032009006801a0068084042002800a00280224024017005c017020210b6070a0628180c00899ee07b81e023040020f703dc0a4b1804016015006001a101201400a802e00d080900a005232080520a10034954254c9520088416014834401482c000923a052f254402210406304a70b60005801031825345b0002c00801600580088180209195065419500c2002005801a0060084803892700d002e042401c0160068018021200f249c03400b8109007da17ab6ead8804802402800a48a908240284a11286f7201802149a389b23dc08110094d1a4d91ee040c004894100d002e01240084a08068017011200410a042800b40c1002095e257805a064001003400b402d042401c016004c013021200e00a002800d0811009006801a005c044803803400d002e042401c014005001a103001224084b711091400020840210927c8a0001003423f6cfb020441c01a006801a209000800d002e00b90410059278014927409004500f0013802a6040024f6e072445aa180008009802d00780c400407ae016804c860002e7030ec49b2214002538107624d911200129c0493100f481100909620de8068844003864700a802d206002419d837a017210200e10f802a00b4811009004c016bdc8062005092b24adee00308028cddbdbc49382060041b5c9267b6cc0400a4df4c0714320a8004802900c002d424000937cb01a50c832001200a4030009905000264de51594560e00048a199bde6f8044802566dbdaef6ba012009113492400a0150009049c17f8e2ea20004024e0bfc717520002166e80600180380012b37457015c10c0009005401a00544020850029248802904480243d10f45aa201a001211302a700a0190009005248f8052089004802c00b04406040008016005826cb02000400d002ec9b40090898052016805a86000408b47b3b26700a042001500540150212004b34402a00a81c0002004c016805c0608042ccf00a802a0700008013005a01a019001000d003400b00c4005805c0170058062002003400b88a3002442001a005c221801221000d003400a80c01081168f6764cc01088426ec9badecd03004122b11232f62805021000b402600a40c100a006401800602000c5002d00b402d03100104d9005401510021129b4a6d324281900074da536892060a8003d7e47ada6d0100442048409de016032000eb2f49090ec1180002006801a0068220083c908240802c054001f65d120e1d8228000400d003400d04801076a5fa99ea64804804c030240002910044204800c1e276201010800c090000a44081080504188075ea00042559200b002c0430010ac90058016020a00b7ac9eb326d40c4009806801a0058064001002826d49b500844204da939650c0050210b2b405b03456000068e2c01480524048026ca5b2aaca84024012014806801a2c0000d00a43b723e10011058052017005cb00003402909d08f64020410014805847a208020b00a402c23c104010408d42353d5c0048850a0200a95872600010f55bd576508c0400d00ac20000b809100200540150054804804c02b23b403402600087b42f867b4041010800d057f26c814010991cb358cd64024804003400d002e082401f356803d356004c013d48801ed48402600a005401509b2011083c0291708029009802764b591019d804420e00d003400c18020060bda015115480a004c59300a88a94050026015005419d804420e03cc0f37a4000908a14965033d1e200884ca4b2819e8d10044262f28052242004c01300a06c5039c422006076250c803c02a0048a47291d7a50088216780af3cbce8144008292d7995e700a2005d90f6440676011085003400bc01e008061201a0068018180400c2c3cb0fc8c4023005bd0438a0e280510021e82219071402880161e8119646500c400c0ec4a1900780940090068015003c04a0048f703dc0f7000a801134b4d2aef30044208b1f6c7ab1e50c0005d8f963d8050011082002817ac03060080240140bd2017b04001200a402d00b50220040052013004c811002008779fde7e4088019a8a03780de058000b00a402900c012200a4d28501af1c04500389c327acd5e028801c1cb803c1cb804c00823088c128640d0009005a0130050068004828b038863c0088428f38917a45e011200e79b002c00b0809009005432a0ca8460004002a14d053423000213441364f33920201200d003422c40c4005805c01711600620020461411c8af042401c231115c4e5821200e00b48aa22a4049008086421b8476060804002622a88a902240200150054015300801122908a579740c400a005a0171144034002002600b844202a00100168052016800c11400b402900b400418a0fb0013911200580387d8222402f002441c01581c41b3a03000400b00e2225d011002005636a1110814002402c1b5088640840120130052016800c114009802900b400418a0050014911e0020c4002800a488f00182201ce86fef2900043141f60027222400b00780520148052003085002b00a488802402280160052443012011400c0030009c5001060060018004e500083002600983d0002441c01307a0013001600e270c02b009c08a0071386013004c041083803021e34ed00c800801310e630f800c21299a5e3e00a805008880560148052005084c02b00bc02708c001c015005401500043116b304ca12a8024089cccef1c005403004449ae26c89b22018024ac393644d9100c012009802c00b0101108804c56c95b20810830026280ca03040841b32a0b88f14880411321a5e2803ec40a0098058016005a1000c4002900a4028100c026014805801488140132818038218c40a009cca44323c4c201044c863993d71710180260160058013070000ed37b4ddd370023007ae0cb7cadf0211004c5c2185c087008c01d61490b2f0f00b000f1708617021c023007d85842bbc3a02c003c02f00bc029308002961490aaf0d813000e00d002800d1018002006001800526010052c2700c00304c0000801800580160c08010b09003000c130000200580180058103004003000b002c28100204d900540151008212d37b4ddd3700230072df4b7cadf0211004c54e98e5935012801e2c45830014802600e00d003400a18100020052015044c045003868cb06c02a004c01e0160064016281000800aac1808980490078054014844c025003c02c00c802c30200100148050428004421328649b22ce0023009004c36281ce03100308472121dff01500281bf86fef008044114b044842b04003200200580518060801043402c1b500274080212016805a018018800c77bc83200a98080073bdc4188054c04003c82f00a9aae0828024016805aef4b00400d00b402d6ba1820004805a0133bd0070003002d009802a0304026016804cef3818400c986e61d5b342280092d9930d4c3001500449af20a402800a8023308cc278dc004411300c16c22818090109805eb5f140c048084c49d00b481b005022000f0a8e3cf800831400a5ddc00a402a007805a01684e600a044002f00c002c008c01e24c804c01300083130848026009800418907fc013004c0020c4402c00a001d1404012015805400e9410009774c0260098d00008804cee9004c700004036477343660034028ee60cae2e7814400c97e457e97a42081068050396004c280084402600b401d080c02838d0056071841020900980260099880006004e013004c4480010ac02b4c9cd214001e01600580160c8001000a07b40098500108804c016803a110805002600b402d01c001e4ea13864e180a020f009802d00b4050107bb8a17f037a828004471a00ac0e3082041a3fc00563fba0a000faf747f6094500a006d7ba05d84a28050035dba0bf819f41400235ef04a2128aa0000d00b402d00ac50800a004c016805a029003cad3270cad30060426013004c1288a1001327507f32c3c13000793943f9141e090083802900a402900106240148052014802811203a802912d812800a006001680580a1003003000b402c0608008014005414f304001009ac02a11901280098050ed50d640610011da916302b804a0012ece00503f0018400c9735da8c6481210098fd00bc3b4e090804e5c659ce5c204a0026013005a018092001000b402600c044010800600190060061005002b26d89e901c00212d7acaeb2b002420f00c002700990500020060013003a090804c7d4969d64421800120131386015001220e53f402a1d9880300969635df5778411004402a00c8028400c02401500640142042012aef403000a0c2000a004e01680500290012bbb00bc0283008028013805001680e0004d2c2bb7aed482200880520150064205004c02900c802a10a0026018576c014b040012009c02d00a8052002005f5da0052c01004802700a802d01c0008101bb14ec41044011080dd86761082200880520190050401804802900c802820840240131386014001220e53f402a1d8482100905a04d805a0208083c2d027342d0204041e18c004c018012400400c803200d0290006806801a0068601002003400d00343080010019006401a032000900c803200d0290004804c013003c180042002c00c002f048802201900643e286200141f107c375b031000a00580160068188003402c00b002c0c4001a0158060017844401000c80321f0031000a005032f8052031005002800a461e018802801a005e013020600f00d002f00982030078050014005260004500260098029320001016e81be019062000f009802600a40920023ac23940f7801a005002600b00320a800200130056019034001100a001f0099050006babc2e7846604900100260098026000c41e3278c9e394004411100c064f1cb0102088805e3278f68090044402800a0030201042401400500179008212ae26b88ae1c01300680640190060180082402c00b00260c004123db8e50019050401000c064f193c18200880603278c9e0d0004402f193c7b408802203278c9e394004411000c064f1cb020208804c41310c9e188005002800a003020180240180060017844401000c003000bd0220080050018005041200486631e6464f0c400284db2c5cb168144010d2087a675418800020060018006028004474811e95d4f620000801800600180c00110adc81261e91300009e9015ba56e6811004c73100c002642400082b2005e013212000400a402900a40320023a9cdee9364188003c02900a402c0c4001eb132c4b2c7868001310ac034752c02808a00580160058091003c02c00b002c088801f5b5084eea5012400400b002bad8c308004005601668ee184002002600980260c0801e013004c013064000f00a802a00a8122008805401500541110042b6300a802a02480080158058017860400fad8402a00a80b000200560160060190003d624588e58c0d0002601a0856ea48014114109e5661e34082109006801a004c009801002a0098032010061001481ae06ba600009751430d0c350c000400680148054041084802a00a078a600041eea03a7e3c2a20201195f802b1c7428100802a620ae8d4180083c9b03bf09b0002841026f89bc018060010d00a8ad000a8082109136c4db004c5100040a02176c9b200980240158058215862000d1de877a059432000480500140058188003402b00b01830c4001a013004c013060011200a002b00ac2220084ad83b8ba4450008484a912a4703008c0160140050014042201200a402900a408410a00600180060250002402a00a87600088222013004c013006400426bc9af26bc42200880522cf06d0088803c368102456e00a80100148ab62b7022200f1afc75600a80230070ea92a54a960310041d0500c002f048801cae14a932a4024020f170802917f801a00a143050c140405100415922bf8a2b040441201a006801a005400800ac0283c0460200400540160058080883e53a2736539008441ead2962c4ea021020f00b002c00b01820068e502350052009805046a00a846a24400280160cfba2c030400d00ac72528080a1008201e013004c043004402f00b072008804120150065595064000900980260098481002005024f005000c044402c00ac5860e00016e69810c2c3088801373585d000f844400987261c9b390188005002d00c002d110801a043010c26cb0400092718a0f272c019007006030f805a01c0038027009c025700001a0a8e20a382005401393da4f5292c0230070060018006001c002403000c003061000220180060018308001200c00301be1802006805e0178decc100025c1319f41580488028aa0935e4d7842801200c06f5d130032002004e017e1ea018043eb1300a002a7000020013805e014806010fac4402800a9c00007804e01780520180440028270c02800a401c017805e014034000e27586e8939c408089804e0138dcc00c082402f00bc65700a8008016805a016813000e009c027009c1c0006004c016141e0c4003802d00b402d046001c016805a016831000e64fc36a1b040b0007005f26f0212050083056200b0027081042036a944658b804420c93454e61b400070089432e4c0360208044c3d00f406c8008842825d8976363004421416e849d721418008a49924d795be20300464c82b7c9af10900220178d884ea120200f00bc6c427508810080d864d7940c300044e4c714309af12100232630a184d78a0801193146be03604060088052014004c203004402900980281090022016004ce42832001411a864f00d062000a1430587d5e00c0044c9af00a001e109002201482c830f0054014197c1eb00a402a00a00563580d3201300449b200a802a210802477e01b018700141120360efc198402808900600180060c10002402800a0034064002801855cc018005400800c003071e418008913640150054410084802800c0028010c0160180060013070000800a00281a900c008993640150054430004869100d2adf0184016017805e01800a020d00d0034009818800a005801300520c1003469100d2adb010c016018006001800a020906a068d00e0018109805e0183866011802c02d00bc0300188010a24a890a25005400800c003000b4c800070d10a1c286e111004c58500d059902280102aa088401a015000807481d2713c30400a136c0158056108044002900a402900504282090cda525808a00f10a53f490f809008980683360068060802c02f00bc02f060801a008c85d21680320130047429d0a001900a00540150b76004843c5fd00a4029006402756355762f1801210e00c003000d1801005061c30f005480a004c02a00a85e3002421c01800600180012209198426200a901400981e6079b874011085050c0044a1901500244f493d29db801220d28ad3b04ebc08900495a69d5a75c0448036abaaaec5e300242280180022017001030800c003000d0c01005161f840961e0058035b0819586560224012d840a8032b011200d084465319480490050a18008943204a0048030004402a025002456f95be56f8052009905a4156fc4009084d561556d5588600036aafaab80280024212014087c01a300201200a03ae00b98080090052016805a804802402900980264024013a0d03780de058000d0e1dc3170c100900513864e5a08e044803802900a4034042402920996a29d0014200e004464215b80190048c8031f9432062004802d009802803100244d90054015101201211e009318f000908a384231a8c660510039c1d00b002c20880252059364e0c920401200a858516148c000800542aa0aa8460004003000c0624034001a017805e31181a00091840d5e1888122007005a1310c3c0310040026098861e02880201670c3a0340184010186c25e27ac12200700540150054c0800446151859c0d03400280168c2201780d0009009861300bc0a8004804c1c48710024802802b00a0a0618100260150054015062001200b402d6fd9801005805a016b7eac04002002d0099bf30304014016804cdf9019000a00b402600a80c20098bec015334e110804932c2c3d32b002c01e017805e2a3818400800c003014b80e000437d02f30bc805100385e3aa0ea8201880100180060013060400d00bc02f0098320004936c4db136c111004050c14323cc2a0001c28700600178444012143050c8f28a4000780540150bb006800505d700bc5de308001201800602f0290000e00c00301781440007c7931e44778068004c50e00c002f10880222860a191e0188000f00a0a062b7c026009805401501e0209003402c00ac4f00e0001adea872627808a00136f5c5c61100450009810c0433390182005002d00d002d11040161c987262ddb010008283c9c627ac026007136c0158056102084303216dc5b600a4026de215a71cc001600e00d003400d002c004006801a0068c20004403400d0034610002401a00682d3300200b00b802e1691808004377c24f0a7c08480512d526bc9af08500242cd006149c009400d00d003400981a000a0060018004c0d00050026168003040202102cd526c018008600d00bc5911641020084c6ea4db3756103004058849f237401102162bb24d89358112013127803415d100300586402ba805c805002057e49a1267022402624f00682bea04200b14f802e15f102800437342b707100070020576492524c01240262578aea0172014008114803415d1003005b72c1c40adc00504203886e5456e00a02111b760291b6801600d00ac02800ac610009813c2998042011042002a6e3c02a009801028b005829d810c0100db006100b00a40080ac22b13710011084003000c003000444120180060018003020900a002f00b8444005805e4e2805e022802db838d989d4141001edc1c6ca4ea120800f8d90ad38bec0081868ab401400524018048f70292ca4b01140160cc02c00130a0800f00a802800a4c01005805351e004c801043402e00a402901300100cc0442013120800f00a002f00d0444004005e0179e00026002003400b802940a0011805197c2ac1840011277cf872858c0010880602a980583000840030154402c280042001501bc015940021000bc02c00b0a4000800560108056120044003000b002c290002001524202a6886000900a92101524430004940c905940c013004c02900a73ec300801a01482a6014804820b00a802c00a8026009c67f19f14960100c2c5391168538420402029c88b429c220200f00a453700b8002185805c0148052024805002e00b002c0a040204ea005800e824200f275002c00b0121007805c01300600c8002402e00b8a2404c001201600580160444010009802c00b010a007804c014804c128002402c00a402c09400131921365191902011200a402f00a005010a004c01300520c100349b200a802a202802518f0a148dd852001226d402800a0428008005a016805a04900349b500a0028100c0202808a0000b830020e00a4029cf681900068332279802e008883419913cc017006041a013004c013021200c13e44f8005c18010681d6da809ee00680504956d400eb0034028017003c27b001a01400d00340098c01006005c017004c60400304f112d1b4d0310028013804e01a18020108c2a30abfa0190007086800f006800680503db13cc017004441c0cc89e600b802220e00a402900a4c0800a07b60cc802e0c008384f112c5b4a0510028013804e01a180200f009c029005c280108004e014802e180083c02c009802e0604018da4005801620c001300d001700d0020187006800b80680200c3403400d001902280114fb53ea25d80c800c00bc02f00bc109006806801a002ec000834027009c0344080218013804e01a208010c103402a00781140098052014803c032004c4eb13a803401c0026013804e00f030010b00980260098160007804e013805e818004c027009c02d4140026016094c015221000f8bc62f1006406200423228c808d8038004c02600b29e7064002601613a8016121000f00a8027009d060009804e013802e0300841188461c01706004277ee4601180021200f1398028005c40410889ce014002e202084508e460c017060042601445fa03f980201100d04b300d0901007c5f611808142c0004e2f913884e116000264d90054015102801200d04db0f5d06000802d800cb650081802c16c0065b27040c0160b6364e00c821400845a916a015c060088804c01600560c004462ee8bbefce18100271761e967a5826000f0598166006406200a02a60a98032031005002f0e6402700940160168732013808a00b009c4ce0e643400079bb86ee13f2038002c02b457002b02a00200d609124db00e00112b44ad129d022008614e853a15a21200430027009c0270880218013804e013848010c00ad15900ac0c8008099050cb5cc03400484c61314019060802716c8032511804410c8b64019288c042086091800c804e021043048c00640270088218246091800c80c401328643956b9c0680093634d8c8032031004d14b6c55b14022402401445a000b8102210009802600b80a10060051167802e0440840026009803402a00197de459d166811201011b003400d008900600680158068054003002e00ac02e0284018d898466119b40001208cdb1208cdc00008805800c802e081082c02c006401704084104db136c00b9100210a6b5b116c40089006005001588d8c80003c02800b002c0224022507c58e00b8102210283e2c7005c088108005625a002e04408404b400640170208420015003825b823000f00ae2c0005c081108004c013005c060803002600ac0172200420015896800b81022101090026005c401108225c00c802e003084c02800a00280e000100140050896860011300a002800a0380005805000c802e0030849b066c15b07022402601480320ea800c11400b402f006406200a00522548952430003c9af00a001e1200222013804c01320c000f12844a500640620040496252037e824003c24b12901bf40a001e250093ed7c80d000f0098026bea4308004004c013002e004883510f443ca1632000220148052014842801426d89ca26d8260008136c014005411004409b626d80260980020d74b5d000c80c400c8a6a29d0064062009a1d800c802e081084402800a02e301a001e873803200b820421100bc02d6b74068007c52714935b8004844802900a401c2800228014005001430001120f7c477005c06010a00520148038300045002900b446c2500024014805a2360a8001300b802e0064c02004006801a0032601002c473006402e0028210016005801a340001000b002c00d1c0000800580160056e00004417805e297760040160160058015304000805e0178a5d580800400580160054c10002c02a00d003420240280160058016240801000b002b00ad104008805401552dc180802803400d0034600401601600580161c0001000b002cce914080040056015b58c700004296b89ee27a022402423108c200b801220ea59a969005d004109b58823008c0804803a966a59c0174010426d61837c0df201200f00a402800a070000a218c862a18a380004c9b2117c45f1c0002601400500140e00013281803d00f470000988b4016805a380003c45a00980261c0001c85d217485c860011200b0019005c202108005a01352b8062002c02d00b402d6080018014140c00b804821326c802a005c80410944da015139611080490a342990a5012401e015005400b8c0021389b1a5026bc460008c4d6d28135e250004626a112c03d10840221fd0050016884201105fc02800b4428008c4d0015208e114004802b270c9c3060401c016087821e098000805c8172022c0c1006086c21a802e060084108e27509d4012401e0148052014809200f6ac0197065c10900735600cb832e084803cb513dc0a4b06100168079ee0780830800826d89b626d82090081386013004c048803838910ac42d102401c1c48856216081200e10a507b896444008993640150054404044802600b2f74062001c0150050015013000ea4f6241890804900987621d8deda380003c02b00a0034184002881e207881d8c080136a69a9a6a6c620009804c0160058090803c02e00b80340110216016004c014830200b00d003400d0044084004c0160058094003c02a00a802a0300226017005c017018010b00d003400d00c0084005400c87f4011045222a00643f8008822710d00321fb8044112055c1b800a801900887de00b832e0100c501570dbc0280064023112002f111804031288680190fc402208993ae015002e120083c02e00ac017004441e1f0805600b803021000b09e928080580068066017805e02c003403300a4029028021801613a656f014010c00a402900a460800a440a4d9139644800489cb286401708104244ea14064ea026000f698da65005c600109805e0151f4a208804402c280cfa0026001ad2b805348d0038003009c027009cc2000607820b9002e0c0084cacf2b39a361400226013804e1cc8068008009c027a4540c0086804e013803c062002c02f00be9130300218017805e00f018800b009c0270e64034005805e568805e0300432f1f879e1e734000230f3de3d0f39c000100540150bc7000908600540150054c000448ad12b4cad3044021a015005c01705100082b44ad32b4c41008682e40b95e34004843402f2b4402f0280218631803200b800c213692005009d10010880734017805e104045002e00ba90300c401c013804e013805010c26c802a00a880500914280150054402804402700bca0f00e001c013805e016806200b00a8ad100a801808687024db1de216000400290110019402802401583d400c901401200a4101006500a009005a0160032203004c02c00b401910180264fa13e84fa068000d2b449eb27ac340006805601680582a0003c0263b8c02f0a04026016005a00b828020c3a9402b00bc281009c3810e00032019004a1bc86ec02a088021e0ea83aa0d90062010a3b436d00b021008786dc014005802880428eb0dac02c088021e1b6005001600c201086b21ab00a821008794280e4936c680004402c009c02f40c0020014004e017a06001200a40290d9ca40006805201486cc52000321a7006402f00882230d30032017804601028509f40d8c830008936a50106c4218004002b00ac02b20c0022016005801608600102af402a8690034008008c03b0032301004c9b526d49b510c002075a1712014016001300cc02d00cc0b000a51b01ad06b0604004403300cc02d02c002746b06b21ac181001100cc02d00cc0b00098066019805a0580051f8700a89b510500210d000544da8848010009c02900a48300095ddc1a700ce2180040027009c0191408027776432f0cb106001000a802900658020080052013005e480803c02900ac02f2404022014140c014001811300bc1bb26dc00c08993d600c802e021083402f00b402a0184016017805a01600c200b270c02a07b4290007004c016805a110803c9d4275c9d4190001e013004c0130c8000f00980260099804007066e19b9cb0006044eede67e99fa00b0026014805211d801811308ec02900a402c00986661999caa006044e8ada2bc211003021c0148066019901800f00a802a00a400c087004c0130054c4000382d800cc033043001c01380280188022109bb659fa67e802c00980540198066406003c02e00c401400340130b942e400881c00120c9432500440e0004ddaa1908642406004a8ada2bc2110030228018005c017002c00308468aca2ac02c00a0060018806200d000c03100c40310248014018006000a980010aa2a6895cd1400c0878060018806200d0028b512c4001400340185a8c2dc00a008a00c2c4216e005004900604f600a006200884240112de8b7a00b00247231c807229018012a28404f013d0c0006514144f8050006042403100c40310320006017005c017018800367d401467d100108493866219886046003802d0098a4b0310016014005000a180201400a402900c410c00a42c267b19d804a003802d0098a6d03200144d9148e51e901801200a80280050c0100a005c017005c0040c2830e0c3402a4048026cf6b3da016801c00300a802a00512010098614185002207000309b200a802a2030024155060e00a001a00903740dd005000d00496a2588002800680249d726c09b0103001e4d90054015124001204699e700500910048234cf280280488024ce0338012d0030422016804c01581802118552155baf862000995390a915380c200399e38540e1c280022070b802800a80421120bd00300bd885000505e801385e6421002802b00ac02a5800020179005417938000100bc59d90bbc810084806016d004e048042403000a002a210801e0180028018002221200c003300cc700009805800a002a100844002900a40290c800284db002800a840211000a002a288cc800048050015145664000300300b680270140212014802800a804211400a402900a8300109427909ddd62700004002a00a8e020c004246af145658b902020929d0a232b648021060054015005400d004d9bd66f19be01480266fb93a84ea00a400f00a402900a4052007b37604c813208900399bb0264099044801e56c935c511834000c2c5c9ae28ac1a0004936c4db136c10900409c30098026022801d4313372cdc201800f025c097005000d00a012e0188058013003003e00b802c00a801942f336ecdb201800e0a6829a005000d00a0534018805801300300e900b802c00a8019750424b092011800e00b42ac0abc284007006201880620830038ad90b082c1043001801580566e980b000f275c2be0af410c008b36415e0576806004402909d02ba403001f428805800aa00810ba14402c005500808500580158058828003c02b00acdd1015001e15b007e00a018201366b49cb286401c0095d28159838c046003ae9307182b2023001ccd5004c013011800e03100c4005000d009b352013004c04600399a82864a760070024cd3334a00a001a01300b4026a1140e0006005a016805ac040028a0600a001500a02264d9005400a9040112270c9c3270c380007421c6af005410c004802826bc011308002201800600089840014843210c005000d00942110838054104084010f043c220003801e047045e013008c00f0a80230009804a007c1f107b8054102084002900a402931000280150054015288001300a8a0f29d011200700500140050c20004802d29b4a4120204140169496520900820b01bc27e0050601009dd0c6c69b1a00e003802900a40290a800284db13f24db041801026d802800a8204108136c4db005a106004003509c1983070002655c9456515808030900c003009b46000855050cbf32fa8c0004c03000c00300100612131006001a902010a2890a06281804810980584ea0058480043ca1900ac02a00902240148054015011400300a802a00a0098007011c1228440007000c08d095c22000380070650028017001221226c8a47095880c00941920170028005803c9d42d44255043001e014005001410180120098026009810c007c19051e805400e004996b65a80140034022017005c017030800b00c403100c4088105005c0170062042082e0bf2c4002a00b001e68b1a2a68a005801200c403108fc182001805c01704760c1000e0b682d4014003402450b005000a0812011037423b005100500881ba11d002880480442372858028209002201580560140c0800b28580280050405008dcaa67e99f8086003ee5482920a3043001eca30054015021800f827c9d400a8124007c13c4ea0054094003c03100a402920300217270446111021800f00c40310050181009dc9904ac128086003c03100a808b601002401600620148108214040c02b00adc00008005c0188028006804002800a80143004028018b28810f810820b00b9943087808810500580170052044085002e00a808b6020024015004e013803800300a89b200502210090052014802a300042802900a40151800216c9f327cca00c20013275002c0050103007c11210993a8085003c03100b80314030024013003400a020600f00a8029005180100840fb03e8028006804c10f043c0140034028016004c00a830010a00c402e07bc05800500520170028021805002c00980290610016016004c00a830010b26c802e00a8824009190c0f98028021804802b00c40150440214016b24cc930d0000c0768019005c006109008c00c802e00508489af0064014020c0224da803200a0086010275e05b0064602007939502d00322810038a06273401900a8026503138c00c804c0132818a14006402a009940c4db8032013004c1d5066002642800220c202600148540010074802900b402c00a142d02940a201c004604e285a04d00e002200c8028c8a0006214313402800d860400800560160056302004002b00ac02c20900200158056015904801000b001400540210861886621c090680003d90c009810002300280e2802800a804210c03e00140054021086004e013802e600085002900a40140224028016804d3e3029000d00b402d00b5900007004c0de002802880341bb06ec1ba1880018013004c00a280200e06de03d0098480087005f015002e050083002f80a801701804180d3834e00b01880122818014005c009109805400a002e004884c02d0098016032002401540740d4018801127aca03005c0c010683440d10342320005019b066c19a19000280150056015ac00013275002c00b01240079364015005442400489d400b002c045001e014805400cb00401000a402a006580200793a80160058094003c9af0064014010c02250a140c00a00520132850a1428508c0008936a4da936a2600040c013004a163020022016802800a810210e2850a0600500190098056016002e180084cbf50064014008c024014005200c880c0132fd0019005004300900520148050610003017705d8a19214001a0148052014188000c26d8019005c202108005401531b032000358d58072df61810026015805000a8c0010d00bc02f00bc70000a0056014002a30004389b20050015200422450795a600b00c800f00bc02f00a8620006318cc62b1886000850b8a0064017040842203800e000b86002127ffdffe01ecc4000816ec00a002a00884349b600a8a191420022015135e50c060801226d402a2858308009139a00c802e401083c02a05100150028228ffa028600a80141137f90142005400a089005409d00e000a0844138043c014002c0280140274063002821100a802900a01c0008bfdcff680280058049fe404ec01500282264eb805400a048200f00ac0320050015007805201480523000851fd326c8b1621100245a0143200a0242012045801400ac005108005852393f2022082c03000b802e01104160190052014811400a00b0a3d2aa408a005004c4e180282408038105041188f0380018016005601506400120351fb9005022100800560140052304004c02900ac02b070002606f805806f1c0000f00980260098a0400a15b255e80280c080480260098029190002650301a8568140400d288cad32b44212006959e56730c0280084c03100c401100604140171482017009020a00b8a4100440181055b4efd53f546800045faab699faa380002006201896d2002420a030c0c3b68c01210580540150054c00084802e290402e022041455e002800a804211361d00bc02e90021088150053814c300084ca41292ca4b0810416015006201383200092904a4b292c4041058136017005c088085007001c2d950048416013804f3af001c00e00c403100c4018105136401500544110048a1400a802a20880225078062017003800e00c402e00b400e0061482015005400a082df8c7e2c07b310002050f003200b800c20b26d802a286452000880544d7943018800489b526d49b538000204da805450b06400122734014005480108793f24fc80543040040029009802f240041e01480560179200211281802800a001a00993d600a002a020843402f00b402a0180416017805a01600c020b270c02a011850400713ae0158026103003c02600b4013081801e0160058016282000e

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (69*i)) &&& 590295810358705651711

private def growthGroup8Data : ℕ := 0x2c826a85af402401b6b65ad6c24a00031301cad6bca8d009009beb6c24308e804804002900b802e4300010fab139a286200220e7d4057114310810073ea02b88a18820803df49273450c402041c16413304cba012009b54c993264900900200524be8068801083b29a60e18382024013aa20054015201200dd510af92be5009004e52ea23288c4048011b2c2808a024024012f9915be56fa0120047cc43b10ec50c0004805201a005c804803729226c983220202136a33e52f962050012b4fc02a2521008084be56017161e880803b58b7c89f22402400969c305ec17b800004b4d182960a08090025a5a4b34e2a821003ed33259a718410801f944ce2e4e2980200400a671400a100a007da5a4b34e2a841003b2869c58f003020008014805138a200600fb4b271200a1402006da561d8ab24c0100432822fb0bec202401e014ab0e57f20440122560efc60688420083e04212092e804801327e27189c62024008d4f0054015201200ed60327cc9ed022008011e4a82490804804c08f1bfcf704024027685da15684a012009b4208dd0b250090085a0e4a004648048042d062374940430002168285921192180010b3f1ef27bc1140007bdb84e596a286000203d700b4026430001601493f2542201400e00a49f92a1100a007d9b737c4df08048026cdd15c45714300024f6b2bb0aec1180012190403400b900900864d6c03cde04200841ed40ec5ed34100421934b00f37791002107b483b17b4508010859924f2173e460004802900c09cb40a00200148060823a042010b32167c6018809009598cf61cdce80880480297b118024024024f608b8c21221800091034b402c588c00049228bfdaff440480417f65fd57f4130001201480500142180010c96d7ec5fa840110864b4bf599522008842cc327157e92004421661a14e4d910022101a117e65f94809004bd7078013ac440802deb83c009b02104016f5b938a4eb11100087adc9c526c08480046a5f65a5966804804f52c9b1f251242001bb942faf9280a1000db2c17dc5c3c8c0005afb4becafb0260002f249c923247202401365680b6068ac0000db29724bc93100900480524fc91e680408200293da08f24004416f552fa4bea1012009d4988ec23ad600006bd527b41ed07000035ea827e49f9380001af538054be821040047a88a705f2c900105bd3c4fa2f806008025e9d26bcb65240401cf4e135ea3e921000e5ef4b3d4170409004d93334d4d328110032c97c8f801e4200224043c9e1277a04400cb24e69a9a6502200664771a8469e4110031c5d0ec43b1408801cf471df8780108400b23689d65ebc801104bd1877e1e00441002c8da26c17ae200441391aaf5abd59180012d4708d8235d0c0009591abcaaf4e428003dc5a9a7a69d2088018043cd3934da04400c7a08a032c5d022005d90734bcd30811004ac825e55793224001d6408762bc8a12000eb1ff22cc8b08c000582ac7801e004110022c7d79f1e784300016040c696fd9204400c709d09c42708220042f10a3d2a902110022c7100a802a4300017912a718bc0098000b79d89b1275c81800758e031cbce880c003b2224e30e7c1300016f3913624eb903000e73213245de08220042eeebba2ee21600041e645db576c20240136373cd6f35201200979a4a1828610090093cd1345cd128048049e645da9769202401ba84e43390c201200d00a467911890c0008005245688c286000408a89a0e681430001a01489c47b8201200e00a4f7008c100900706f04f493d246000417655d9d7660b00020bb2aec4bb085800107988f003024c800073cc2780140e620003f4f8c838892400841a014a9fa0a3280020fd3dc4d6c831002106005256f80d4a01003ec5599dc890406001f62a3ca6448205000f00a54fd22012001070052a7e8338880083802953f487f600041c16a16805a0201200f1f6002c00a150000491120158054d000026c5099d1e4d40a0013627cce6f26204200921fa67299c4830008e9dfb8a6e268180046c4a26f89cc280042443d4cdd336a060010b12010c0079080085e3f6ba693ae4220042c4721d802b4110020f22ae96ba5106000e00a402a00a92100048052015005491000131f65d189d82200223a7610e84ea2100111b11a66c99ac818007d8833334cca414003f4eb78e9e41400841ba753c80f1fa00420cb10d7485d1d0300073c724ea13606800025e335ce52502c00008078ae71330900c0125cc10f73ec423000731af8f5e3d4418003ac3d5cad72a204400961e2e52b941042009b0d971b5c64b000063c56b8dae3a6100031e2a5c6571c308001961a4ca3328118000cb0e886803ed402006e9c6f10bc40811003ac29c78b4e1400c01e034005001538000090e1d6fcc78102100705b80140054e0000103875bc71d9400c01f8edcc7731d100600eb08263a5bcc890007583b60b4c78828003ec17213ec16400c01e1c3ade38eca00600e020402800a9c000023c0f31acc684110031c5a8d4234f20880198eacc67305884400c78196ef5bbc822007810f1a5bf64811003002a2fb56ee20880240152dcab72104400f78116e0c7408480043c065012dbe4180011e02210662c4408009a6cc696fd9204400c77f884198ad120002010e42210868110011dfd5b771ca2120010efe2db85601024004dc32625c720a20004bbeeb6a93944100831df21b3802a4088022e6408602182044011732083620d5022008e37f30f4c3e4110046c0c98789b23020022ef313644d91044011b01c02a00a920800958120150054904004ac0800a802a4088024ef2ad92594140400db0116c85b1ca02006e3766eb9ca026000244d827309c323000196014c24512100410db00660e2888820084805240f8da2811004dde000989b062000238da9444b5d1004112d33882100a90020896366b5b2d64410803f4cd9828481408401e01493ac507a008110aff6608777d008106e99640d141e80a0042bfd9815dde40204135fb039a0e6a04400cafd40b402d102200657e6ecabb96811002d6a65a916a3108801cb512d40b4f084400e772969f2ae4a00104bb9450195a06400032bf0009834968000255f894324d8290000eafc00261141a0000857dc39c8fea9000826bec289169a28400095f594304ea230000ec68169026d4828004d7d001404a28410036bea28649b0520001d5f4804c2283400010af6d6915a40d00006d7bc12884a2a80003719a5a3968d100841d5ed2d1e891900420ec66168b5a28412007d7b25aa2d18409003ddb226c0aab220801ced793ac555908400fd2e167f974d82000805884eb962e84100382312730d5e410801eed3cb8eecfa240012d2d567a97298200083b364d813a84c00011d9a26c09d72a00008ecb2cc4b3096000040a889b2598081400905a8511962e8210012bc5173c7d64480024ec795fcb229240012af1164359088900023b184e6ac8244100334afaebebaf4088022014805e1c628040117608a112718c400023b0259113ba640003002900c067450800238c09558b1b081020976009b558d4808104e2fe5d0140e3400031d7f26c09d7204041f5d594303c1a01400d00a457115e90220083adc2b8942c9008041d6e15e8a1648040203a4142c50b204401075b4f6a3da9c000080b8420d140480180105c21c989f4400c0095d1cb452d0a600009d25441a1c99300004d73d2d14b429800036b9d00a002a70000100148ae22bd204401175a45712bf92000883ad22bd2b0e90004407c11068ac040840083e08e4c55ca042004d25441a1c99300006d7380140054e000022b902c3c7b342200095c8161e3c8a11000475912481efd08010900527b51ed0980003c08f965e5984088020047cb2f2cc2044011755015c0189300004399003a00ce98000200871ebc7ae408802008a936258b980400804549b1280cc2000469043d4cb28c4000134811e8e59362000095b915f2591a600013d201d52754502200980525010068814003c02900d0ac0402801eea462b2b0f91200041e3cefc3bf0b00007805250194069800025d452890a2443000118aaa23888e100c012d1ac03400d100600956a888e2238403004802900b002b4c0001ee9b62a2b0a912000474dcaab2aacb00004629e4db93605100041d3500a80264880020e9914284eb940011074d0aab5850818007b9c04e6ac2644800100e900a00284240008b082c1eb070e0000f74ac9b0c52088200405625cf93624020849d2a2aaf14622080100f8162c58b160000ddb9d609c50c882004569a01408a0840082073b2ce09cd204041f8a0939a5681120004ad2c6a41a91300006e27e5e0178024800101f027509d72c0001ab03ac0cb02888200b00a4a022b010220040ee4afd2c04420802d05e57f105c1104017a328746afca01200ec4e25679594a0010968c83b13a3c9000849d1d27195f7202401ce8c1abc55c9600009745c9e92808840084ba2c6af2bdc5100025d1435795ea280801ae89abcaaf2104400edb915d9955480a00200524f59abc81100236e395495d320a000959f3a18e86a04401108d8efc2734850004ba0e4d796364810039d0626bd2be248001d59e0e683a7a04400f740d1b8280c82008480532a28e9a804042074a950ab394400227a2eb9fd59c200031300a474c3da1120007d66c4dba9044110041cfc9504030400821b59a9cfa5cf9040209acd15b894e08220085660ad7b9e4890003dcf02e7c9cd260001188e9602ac8084020973bc9d4403ca0800900520860e54804083c0291ca872b40a001ee759df8ad3112000415409cd403c882002622eaceab382810035ce9567d59e240041f5972b32acc1080212c450a07563449000239c4807ab1c490002711231d7111120801038d94285cf9008211560d02f5608502006e8aaabd2af0410803dcdc55c95712004416e6dca1cab59420010c43250b55a484400956500152ad482200480293f40a844088024ab22432556084400b00a8e684a58822009399e4e32abc421002c70a27ac02a4108016aad1fbaa2b084400e188002d00b502200900545681448411002c7013f75456208801ce63aaa0aa7904400b7318ad000a900300580520150054811002eb1e552954b224002387eaa90a3d08440087314aab27a4822004377a4e32a8e4040821cc4922a4f32088018e604915279904400cc3e15455510422006397e4e3138c41100470f693b64ec1088018e5d93644d9104401200a402700bd030007d6220140054e00003eb0e548d522200842387895b253a108020cac2c02600b504010661de4e994284280046b0a009c02a4140023876957a53a108020cac2002c00b50401062a32a8ba1f21c0003344354515152600022014805a016a30000cc3a09c32728980007688401300588c0003b0e62ff4c3110c0012e5813ae56f114000e72bc9c3543c830004b959269a9b441800246dd937550c208041987098625fe886000472949d72b7889000761bea842a0a10108315094940b4a108021e7a0aa02a82086000f00a4a16285900210804cc4db936c50200430da53ed4fa080841aa7e22b65a5082010f72811b846e0830007b93f269a9b44180025c9d04309d340c0012e4d136ea6f1060009ac064cc53688300048d9650a142841100206ca28514d828080103649428a6c1440008abfaafdabf102200439092611e0061000470ce532f0cd182001003a9428a5f940400d53294c95320602006b90259416504c00021c8092f24bb2600010e3f297e4d91004112abacb172b00980008e18ea6116ba2100446ae552fc9b22080223862951454508440041ab49d7275c82200438ed256c9584110021c7526bd4bc2480009860936e4db904400400a402800a102200438e84d7a97448100130be52cd4b11808008354136ea5a120400e71cc9c32734a80006a95c598a95a241003469000b002b4c00012e3899324fc1140008ab889b026c0b0000402aa0151456a01003423100a002a700001185a291863708440101a6948d46e082800455c2a45936041100430b2520e4922408008e341395249a20400d00a402800a9c0000455bd8579df8801083431100a002a700001156f615a77e20402090e7402800a9c0000438c87801ed44240049c6351c5470220801ae30201ea36908200bc2a2487921842200705444d913644110049c5f91e544e3010022e2d938ca231084008717b0a4513090100580549241e96411003dc5b271944621800100151448512104400f04809cc50e8c00104e13e7801ed44050021c5600a802b4028011a16a858a17104401100a49d62759c00004283ea0f283a11100202c41a086814088016a0da2c094c084400808570985068860005b0a04f513d26100024215c2594182108016c282832555980400dab45416505c822009389c5ae935e640004402a3c009d4200441d848a7ee6bf8802210712c9d62c00801108811e016805a844002402a3c009b0200441d846a7ee9fb0c1000871289c3275884100585d477e1df84208025c46411cf002084017564c83520ca01200aab1f0880045080109070f1ca4726804802aac4906a4194024015842c7e11f7901200a70f450c143100900755809d3a772422003dc01907a41d20240141c3c83920da01200a6c20b51403d009006d56d20bc830804804aab54e9d3a5221001d55a0a189d1a10800eaacb07cc1f08c000685d451214484048026ab070b5c29430001a9cea52a96e0812009709cdb236c8809004d548015005486000370764e31392130001ae1313ae4d8904800eaa89c2418e502400760e69c6193a2600035c23275c9b1209001cde3a7109c390120094e193834dfc2c0008382a9bea6f84110022aa07071c1b4088010e0d143050c20440127062409901d022009382a9bd26f2411002f40fc19b06a40880160148c423082180010186a40290010c0005805256f8988811003802900d4adf408801c0148c3830da18001003c0a47291c8c000826ea9bba6ec16000413754dc93710b00020e091448604990000e7044a24281cc40007e0bf1fac7e82048029c0b26d936c20402200e893984da9020110700a3f28fc480900538031f847de404802b05a8f463d01024014e0023428d0901200f0e1e1cc872d00900500549b126cc4048049bff270c9c6320001cdff26b89ad901200ec15134f4d3840900737fa9a926a24480045bd48e5239340240149a494d65ff858000d0c7402800a9c00004551e4eb13604600025bf72b40ad02300013824c7b31ed10120116fc49b226c8809008d5131ec93646100046a8c00a802a488002554580540152440012aa2802a00a9009009608e6c1266e260002021827309c32300015822c7a31e8081200eaa2132a4ca880900837d48dc2640460002c02900b40264300017820243890a884400faa105e2178902200955024fc13f0411003c5d526c002a508001cdee47689861408010c0f23b14c2885000954e8015261682800480293f40f4b40240249829ba8981881200d00a92ff4bd080900925fc97120ba204803b0364be23a521040142dd141e0be208200d6f312f68e8d04100537924e3138c4120039bca27189c6209001c2d4005a016a01201200a89c53c0080900682a497120ba4048039bc64b952e4202401a118a18e2d8a00210b00a402a00a9009006d4d696f25be442004702a4b712951024012de19df852390120096ef49c64b6c820084b78514545124048029bbb8a2a2892024015812a5b296c081200a6ee89c62718809008e0471c8c7202048029bb626c89b2202402401480500153800009a98b0202aad001085805201300588c00022a61c078aab4020210020805001538000096ec4a242ae48600093758948a5204100425ba927e11a3220801152e138d80c908400d6ea127b2714804085d4b6925a4d45010036a584999265288001352a2496925140400dc05236b8db0809004d49c2b58ad88048036a4b8da0566440041f52546d22b2a20020fcfd9b856e190090093708917c6ce6040022a41a9000d8400821b80693d44f51012012cfcc02f00bd009009370091646c2600802f0094894a142080222dbe93645032840011cfc9b7c00a9020088d468ccb332c8110022a35665999640880162a723a490f900c00bc00d21c485442200581a8909a436412002c16e26dc9b62800421517a41e5121044012a8b920f2890822009545b1a8469e4110032a2a0de1aa340900179f58070569a00820ba8a98620de1006005b6df1a2192c40204233e914f234042040219f40a751a0220200f6da4a47291c822005d4482948058880803db65479a331220801adb2139e50a1120010bfd232b8cb0822005d43ec3135468110031b6047251cd32000200149430587a3000126d751c9471cd00007dfde5ae96ba2280046a1826c89b2214002208d939a568105000f46c4a8a278c640008542318a4624880043aa108c4e312440021cdab09f427da01200ccf68a23288d180006d40a51194468c000380292860b0f46000199e888d825fa01200fa7c9b4500a9110007dfc68c9ed3a40c004b3d0a7c29f046000179e589d2274a30000bbf78019005c4021045fba00c802e2010821b3f462d9174600016da013604eb130000b6cf49b027a4980005b6740dc0370804803e9df403cf6826000174ef003200ba00420b6cc49b026c0809006d3bb17d003240500333c610a44e4402401a27180500153800008a7700198be0803006032e8bc22f280480333c36ca9b294180020d9394044f5a28000b4598f512cc05800046782505940e70000433c027e0a8a380001f9df143250b2c00013135cad827a4c0400453a517545d283000429d18ba22e7418001e0149430587a30000d00a4a182c3d180007539c1cc802e8200836fc626c49b121800259dc804c01320c00122c0115d303c460008363e51115a24100431b1e2888a742100218d8e94284d79808011da5a2d88b70460008d38a8aaa2a862000369bf6a25b1b41800254df22a68a9184000ea6f62d48b4c860007d36c236097e80480429a78b1113b2300018d84a0cc7b4110200ca68a2bc27e4881006534000c802e401082e99e006401720084117da9360777902200fa6740280dbd011007d338895225240480341b84498c312180016d80a1e451110a000b6c04ea32888830005b60001522488480045afe27349cd218001ed7ea244501904010e6bf5120270c84008680520d60910830002e996447511c22400254c9939a4e690c001212740260099300004093a013004c808802e99044389b02014020d78a2144e9909000cbe910f90074428007d31c4eb003a414003efa22ff49d8150001ad76936e4e190c0010be80c3130c4460005b5ca87aa1ea430003daec30d0c2721800179d7df3a511106000e630ca223ee8808086531514e4536430003c1d506e448d41800174c3a1cc87290c000f6b5c9e12784809008b5aa86b935e6000446f9443410d0102401ad66c515144901200aa5d21cc872d009005674c867219c40480344692864f0140240140148054d63a810008a5bc02c00ad30000552da50cdf1ea00802802900a002860200102318050015380000a6b149b626d4e00008673ad1c326c804803b39f68e1936402401f9ceb470c9b201200fbe20db90078420086508400c802e4010849ab427e001e20802197c2a13c84e8c0200b6ad8bb5270c88100752a084ca130490004af82425509423000174a788760e3218000ca534f683da10c00065efe62f18bc204803a94626d49b5202401cd580810203a01200fbdf0a6a29a8409007d28c4da936a404803f393379cde523000194a293884e1918000c10949cd3da090100788464e68032481003f38f291d0712100222014883e4ea230000ea500019005c802108805201300588c00039aa7417c9c3230001082f20ba82e088200b4108a074104604007dede81ea07a700003da9e0ec43b1580001ed4e9ed081f101200f00a43b10ec5600007d275120447e700002c0292818a1970000237b499184d91408012ce30a4b00a92040095ecf11f447a2048029a962e7c9d42600022d49204080f910200b6a44b5d26bcc08008b5205ae935e60080442142718019220801c0a5144480290300116a08ad94010811008b51a4f11ff241200401b82b40ff82080221b3d445200b8c0020fd9dd000005c88010880520150032811003af5a3ff8ffc10c0016d42936e00b902020f0528a22886c81800682945111ff240c003da822b78ff8204401e7fb96627fa880810e6a049b027348200875ea67f8002e208082da803b409cd209001d7a89fe400b882020b0fac9cd00648820075e9e7f8002e208082c3e92850019280801cd3f13d200b902020b69f49e9005c810105832e0130782808804419700ac195404401ed3e1444511104010cbd18a8a3fa84200871d2c7f19fd2210043814a2888fe82060020d3d935e7f390300103f90fe3883c420087313851115a040c0036f4228bca2f108021949313d24f4904010c69e0a223f50814001de7e5111444410043292500a802a4080218c4c144456f104010c00a43c30151a000065e76607981e20c0036923274c9d3206001b79c945e517884010c69c09e927a482008634d24db136a428002da6e0064fcc200c0241ed15c84d79c0000c69a49cc275891000582947e29f8840a000ef323ee620111200194901f71101110010dd9ae1fd87f029000582264db96444140049a663eb8ad92240015796c3f07d50830003a47ca27005ca0010967047d39f4e7000031a6431b8abd248001e014879e4ea230000dbca0ad0274c818006e70201515b280c00343450f2806370000187d09f3e7ce8430003a46da5887bd090006de465111e7a410043337f00a8a034080219b351f1057e083000d01d4c6e27349800060732013805e818002da52879e1e75400022d28c3cf0f3b40001000a4027009d0c00058052016005880480336602888a2220240220148058016201200da420f69273c80108852107b3948e400844033fbc56f06220021148395a0511106000868fca222b4482008666e90ebc3aeb000040f433d08f4904c0010d209e007a390280086900f003d188240040730572135e700002002a2888a2220c001f48113ac00f1080110bc30a7427ac830008e6de016805a818004736e2b40a2220c0016d1d804e017a06001068e49ea27a4c2000634704e993a64100430f143c68e8b08802180151444568904010c0e1a1cc872d0090055e0677b98bc28080383823bd89b5240401cd191dea4eb940010fa3f21c8286504100851f50e414328808039a2f3bb4eec20c002347b95a24d91500012a3d8ad12868a800095df67739dca2a00031a2a2cc09d7280021ed129db276c106001000a402f006500a0088052017803280300401b82de8b7a20c002346d96f475c1810011a354eb4310d20800951b4621188690400480292b4ca2340c0006c5803700dc2060010a350ead3aaca80006d1a67549d4e5400032eed866619a20c001e014804e56f2060010a3401b806e1030008869a03f00fc8180041a1526c2eea2040210d0a18b800c9084012bba09f8861088100966ae0155190840804993527b09d6310001b77293d44f610c0012cd5402f00b5060009326a4f513d2610003aee226dc01922080259aa005400ca104012a3189c42734a40007b4204f21398520003c33c2918a463010016cf99b1a6c6a01800fa2f2edc004508010951767261c96806003b34c681002a42080259a8b40e015212001267ccd8d363500c007669001500548600046ed627b09b12300025459005a013218001268043240c8900c00966867279c9e806004a8a33910e4223000194508218086218000c00a4cf633b100c004b3ea00a42c68008424029292ca6d403001376693d84d89180012a24402d00990c0009047e00a0554800842424b005030740042134479c6e71b1018011bb20d7e35f840c007d11c55595564060046ec638d4e3310300234469556555901801167b0b5d0050c01008e678cf533d2806003d9e800b802e7000014cf30062018b80000b3888b3038844c0004e6707101812700003f334282ca07380001d99b143250b2c000130bf4e1e28f4c20004b3986101c1c40204499d8383ce0e2010224cec184070710081120b5e147005481008533a06c69c2444800299cf3844a22320001343e002800aa00210c00a40dd005501008533987079c1c40204482d984f40152008214ce18060018380000a00a4a3d28f5c00008338400a002a80084242d784e80152040214ce09422508902400aa1b0dfd37f0812005337f09b05a482100319bf84d82d2414001375498bc62f082400ea1949b526d48120073376168059e809003eea629a8a6a104801f432936a4da902400fcc94de737948c0005d0c84e21386460002e86284ae12a403001f42f4253094201800e00a4b0f283d0c000500521631482806003a85a284c015401021774e93d84f61018012cae402d00b500c00913666ea1522206003e85100b00154010216cd814284d7984001166bca46284c908005335c4fc802a404042b62c846a11e10300234271b946e4981000aa12a11b847100c00900520f90058806003802900b0255403001d4241b8e6e3180800ba11e116845480c0075d1e6dc8022204082a84200500152004224cce13f0008901020aa100a742b648c0005332a6d31b4a406003c0e83660d972030018cc71b2c6cb101800e6640d9a366480c00600520150054806003198d2718a24206001ccc5141e507a018003ba100133614414007505e009948e40a003ae822da8a701420014cc3136e4e59018010ba00d7f35f8610005330a6371580480043d97b2e28b7c260001207f94284d7984001109ac9cd0050901007dcf655a9ae220804299742aacaab26000234119ad8015300400e3564a073560620007e620ca531de806000ee763550d541030007b0f94485121018011d87ae74b9d080c00180545cf93a84c0002730fb9cae68403000604c94da018a00820b00a402e005101100900520170028810803ee6e2cd4b351600012cb49a8e00a901010ab9b0d4034f440810532d04e680284208045965b9aae692030006cb2148c555100820b65909c527bc8081050132525805c804082b61c2888d2921004237329a4a650090800b6588aa92c40804108661b7315cc2406000c10f075c1d6403001ec779a304d8100820c6528d1726c08081066618c77b294806000d95f2860a18402021ecae81ba06ea01800f656ca140050805008b2b450a002840480459562860a18401021f40616bb056980800bd8620ac82ac980001846a50a1712602002d94f28500142014022ca693ae4ea130000300a4cf633b100c007845a0860218806003f30033e0cf72030022ca481d0074201800fa018cf233c8e00005d00a67819e0700002ae4d825e09820300220148062509a01800fa0080e803a100c009018e0860218806003f61581dae4a20a0018ca294265549600003d84a073b92082400632845099552580000d9413388ce120900193f9c11b0461c0000bcbe193e64f9600005dc865b699b8304002993d26bccdb28200153f899a450a1810011cbd993c64ed00c001cfdb03e40f4406000e7ec81d6074403000771e994e6548808210cbd0a3d26c88041085c766511940142002cca4328c014108402171c978864d090800b64c8c5c005084100932604da991e920002992f26c0c8e490001571a802800a88021119f980140054801088b25663713a8488003ee3231d49d8106001ec9495c84db103000f07b8b4a26d4d00008dc5e63418cc2a0000d92831a8014204401f977803200a100601200a80190050803009032e50c141e8a0000c1972858b0f4a00007b0518be62f0a80003d824b21281c680001ec1062f98bc2a0000f6072c84a071a00006014808c0ed20180126480c5c0064822007b23e5f60032411003991e316c014208401f3ef13c84e512800039f74b22275ca80001cfb102a804c890003b6012b9c01422040220148028c89a00220d00a40146449001106322255e989850008300e80050c492004418c8818966251060004643cc4b3128830002005400a002e400883190d0726e1650400093e74f9e00ca04400f03e8a142c8882400965ca00a002e4008842e128108c3c21800093e2002800ba00220e6404014005c8011074f7861a186846000458fd270c9c6260001d7069856614898000c9ee8c2c00508090083186579002a41004498c3308001520402253db173e4ea130000d9ed0b9f275098000631e24e98032405003ee06006401710084233d8803200b9004211d7d0c0729a85800025c06535169434000398e926d89b6250001ec7297e65fc90c000c9ea414a05290600064f4a0160056980003a7a42fb4bec21800193d18058015a60000d63789ec2758c40006b1ba4f513d2610003b2d72f9cbe74180018c6e15bc4e99c000039e858d663650600064f3e5f297c6700003a79d2f84bdf380001b3cf00ae02bac000136330ad8280c8a00075be65e0178026000358cb26c09b0230001a5dd97725db82c000300a402f00ad2200024f2e5be938c62000118c228449cc2900018c5f96de56f142000e03a0a462db8804108b1625b6162040a00440702714b5e2028020c5e16be5b51050010d799ff30050601007ebc65b30028440804402900a8015402021d6f296c85b1081800462d09b7005080500781d05233fca402082c0e82918b5f201041ec5896bc554902800f2d70b312d6842200731604d8139a405003adde2d5c0141014008c57939a5a5905000eb770b59005040500202684e6802a440043adda2d5c0141014008099142800a940010e62aca47005080500231545238028402801010f049002640500220878206015a02800f62909b626d488400231525a7802a40804481292b909af3800014c5213ae4d8120800403a0b462d10824004db9e59dbfa0240082a7832cfdfd12108016c51148c523101400a26ccb312cc4430007db9659a9668202083edca28f4b33201041e0149496081a014010046c9b026c0830007b1424e29360405003cb2c2cadfcc102801faebbf92fe40508004044c9b72c88808109313a5889620442003589c29189c520104176e09490524081400a9e04a47291c80a0053132581148c41200258982918aa920280156de948c523101400a9e0002a00a900a005005204e0220d00002adba2924a4910104173bf147a51e900820bb6e0a48292040a0053122523948e405002adb67f08af418800200853f8256f14400109decad32b4d0c00064ef457395ce46000318862b909af380001b6d895a0568118000c9de402a00a9600006cef0015005486000327722850a1426000253bb01b006c340000db6b0ad02b409800064ee80150054b0000340d527a4ad0228001806913d2568124000c00a401b006d040106005200d8036840083187d7ea9faa5400022c3e3f54fd5340001000a403100c50c000600520160058809002802900b002c40480173b4157655e90042119da0aba274c802108cece4e2948c40600240b3b67ad902200412c39948c520901020acaf9f9e7e79500008b0de550944841200275ca0050015100422005295385421018009d724a4629188120084ec16cbdb2c409003d86b2a14a2420a0012c3514484e2902020b00a402a00a9012005ceba4eb00224200842d9229d89cb203002395c805a016a018011cae09c5291880c00600545231482404082986500c402e4030020c3194be523981000a6188a3d28f4808105149a529949410408280817e3df8e404801ac2e94224e6148000d6168a1027d0a2000730aa4f493d2540004002900bc02d41800176c293f0fbb9100212cab002a9d3108010930a04f613ac6200036d8227a89ec2180025955005e016a0c001261409ea27a4c200075afe4db8028440804b2a900a801442040253a513884ec1880010613c9d426c0d00007309a4e213ac620004004100b802e540001cc26138c4e1911000e

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (69*i)) &&& 590295810358705651711

private def growthGroup9Data : ℕ := 0x16bcdaefade04620600c4df6c7dadf6a7da400918a093c24f005201a018820b14f853e00a402e0310410fb1bec4fb0bec0444803802f19b003014b402b00813564bb5ae36b801920101c506200b202c8422401d6b65ada0393eb80048c4ed6825f89a9154c42a0085acf6b3eb664d4320200410c8437b5988450304216013134e016805a0d1003b2a2009803f2668089107005e3a400603a40056013ca7c03f009899a022441c0130e282d0004c0848839f4316cde6e79b88290049142fa4005a07b831200e00bc02f00bc02a44c00080178bae01780548980011f477d19f457d100c9009888048c8884016813200e136402600b402e026401c01a0064016005a096002273c60f403d9cec0311085a9e2e307264c4a012209b53c424125c9894024413acf005a0133e72860044f59e00b40267ce10c0089eb3ef9bbe6d6a7201220900b002c0e7849c0324026016005801780640600c26d4cb52c78f26180c90083e68f9a3e62f9981920099cb672c60db2950350026c1aca4f3931430214084002d00987ea00a80c810a005a0130e920148190213b51402f00bf5960780008017005c1c40710c60003498124649800ac01e0004005c017005c01a039000400b802e00b002c6020420014805201480580680452722ca4002a9c8418900712f64e5805450c1012210d63b58db4eed3a30240080140050014005040c804802a00a802a00a8419009be4af92da7369c981200400a402900a40290324012f8d3e3369b010e602082c02673487ad25bd0a2007006801a11582e3301800800b802e0e4c8ab6014017695be20f87be1c02c803f584b4c096d25b0849007da56f883e1ef87013200e7c35f0c9c46710302401e014da5032ada4e09500380296f4ed26b4940a90020ca80170c2201a005601314309af2864efc2034022015806001a0056c048047577d5f3573b45400918a3d04d4e0e060132206004d5db578d5cad14002462968980600186af20e1001002e00b83880e20cc0004bdf0f7b0422016a2060046c21a9c00987034428008f7bbdec01684228850012d1300c0030d5d01c2002006801a07121c4998000923a48e9b446d10310041e47491d3687da1c640083849e166094c7bd42c10080aee4a59294f7a8590010113441723b420030240124a3928c0190064064804802900d003400d10c01058052017005c0172180208251c94600c8032032402657c95f257c95f2064804c3d7245c749b4300c110864f393c64ef93b01920106a72d046a71ef40034428f7b5a06f7b3de60068851a9c7bd893fb4080c410a5a036800b8c1c9831200eb3e6cfeb3f7562022441c220927b67dd9f40a4803c02900a40291104089107010e27609d967c2018208d57893506fc43b4130010014005c014005a448044b55c24d0278071908c0040050017005001310a0112d569eed24cc9324444008016005818800580640822cf6b3d49327bb11030026aacf759260497a09200fd559eeb24b892d422401c014915445480528048842cee7ba9ee9b3c50c010859e0f743dcf677a1802107b8b2727b8c910062801cf7164e2f7092200a5003d80f9bf9eda9bec30500580580148058014984021000a402c00b0029308042039612540150054c0404489251cb072c19f42c4005bdbe2d10958494a2840047b7754a23848e14700008016005a0133db81700026ce2248ece1b385029004d9b4491d9c16702052009b37ecde0b6c2db470002566c85fef6cbdae889004acdc0bfded87b5d11200900540150054015019200400b4026b362cd70324012f6a805a01300502640042cd305b416d0718029104d9a60b682da21d805220905b416db34acce0380412451888601500540648041ecc243decb7b288180894dcd372cdc8bc484222135ffb2629b866e00824420bf9afe40e8e4bc0608840a18243003d28604211081430485807a50c085021000b002c00b002c0324009367cd9d366cd980648042cbfb2f85c60e4d409004d97965d884824ba8120090d3403400d00344700008271805c017005c8e00012cb8241acb77ad5401108596c482596af5a2810210240490100b002c0324028105841610584160648010af92be4af92be40c9009072624bafba47e01a0113d49ecabb2aaca74180413a94d953654594c830082402a00a8418119c702006811e2eb594f653301200900a802a23b44671c0801a016005801600583048040ad09b00a18c91886100811d335b3d4164f10d0010b269e990079e982098028016804c00f0060063003002d009802f00780e40063d2ce5ebd2d64c004c21300a97b39aaa6a90a006100152f65353cd4c1400c2c02e00b802e00b80a2104006801a006801a01c40080f98029b2383e600d8026bd4af52bd41432068804803400d003400d00a2105cd433514d4000f01a801200a002a23448cf30880180171ee0017005c025082002e00b8f7000b8068104005a0130d8a07381c400c00b402628aca2b03c0012016804c56995a606900340281619e7913408320090052015005e018304400800f4f0000aa693200861001e9e000154d244100c21e6d00a08ba22e4909009643a015143050c1212012c870a199a3268a2424024459916563558d206480408a3110c44013640c9008114162fd8bc44f800c31300ac02b00ac02b00c841c44f58bf62f113a0030c4802c00b002c00b0032107113962fd8bc44d800c31100a802a00a802a00c841c44d58bf62f11320030c4002800a002800a00321073cb562e804ef2c801e01400a802800ac02c3c0001ef2bd8b8f2b005e00688500292262c5bb168059007805401400560161e0000d00a4896b166c5801a401e44ad8af62b11280030c4002800a002800a0032107911c4470ec8218941200e19f067c1c9c431282401c015bca201590da104883802c00b1e5021b41091070054eb38054436901220e793ec52009de4e003c028015005001580587800038884220c8822204f00006005401400560161e0000c00a00290f983e650c00260138054015015841880481000098027009c8b0009051a0140050016047000f21bc3c01d9002b1c0801c3f287803938056380083802b00ac01d281800d08980520148052014a00621321bc0ab1d9002b1c0801c01400500160058b80002402900a402800a54060098d44017805e01305440102172c2e216c85a00cc01e043bc32f0c3c34035003c9b600ac02b00ac206108136c0158056015844821000b002c00b002c3810020014805401410a4c14002002900a885200a180a00400540148050014304400400c00301618030620801c017805e1ef805ec50003802d00b402d00b4c22007005a01403a40149440110c71e623988883810a80238e33be2ef33be021500471c520d1de620cc42a008a39531093d64e6110600e0cac74db02ec0a0388018015005436a004e070042402700a402700a5022106004e0138052014a04420c18df1b75b016bf33000223d0103e0130f40019803c02f00bc02b00ad82008880520df837e0dfa01220e00a402900b402910c8008136804e01480522510010817205c0261ae0a82002102c40b004c35c0b040047769c3d77685b00034228eea8e9a3a680566c00044811775081100b0e80008005601600540141e000047745dd0773ddce3c0002801600584059016c110044b0f97dc80097d8052107804c3cb805436800a420f7721dc7009871a168001c01300524020982038083cb0f20265f497cc070107804c015100826080e020f00b402d00b40261d0001eedacbaeeda3b660c20449db19755d9d76c014408900543f382283ef845020e168002a009821106102223ef8054381805a0a2044402a1f9c1141f7c4281074b495e18fa43e89442012968ebc31f40481280c024a7eac758c30f9c285004c02800aabc0aefcc2200a0054014d7735dc304401200a0029aec6bb05088026a7eac743e5e306294004dd7e1e85d7d1e5c22a00a13640150a183e5132001200c80320476baa3088020ebdbaf4ebc8f267000442ba9d2a2ba8d29c033002006801a006801a18440086d59d7600d46570c8801001900655d38f90611004403200caba61f1cc22008006801a574a01a192000416c05b075d4026300c008eba3ae638cbae41890035d7175c1d6f126c3300048610300babc01a062200fc5f717cc5ef17a088c0218b962e38b862f20918047178c5df176c5d4301104e2df8b762e98b6860220d7599d65c5b317330880100140052014ba1e980804802900a402a00a832200903d60160862218a44401000b002b00c02700c4801a0160056261805e198002402c00ac03400b031010a4b40503004c013182400d28665840098026304801b8b4ac64b18cb3e442084ab9bae69af4ae643a000480580140f42013002620fae52b93d23ab920c802123dd8f740193abe188083c02c00a87a10098013107e2ceb184b392cd8544010c59962f966659a06880223dcd7195c5805209180447b9ae32b8b00a42230083abaeae57143db0620114023eb86ae15d5b08882215bfd6fc2c10f669110040a061eb0038281840a089940c01c0f5450308501131ea25921e9e591004c41f5bc804c018005e2510022b77009803000bc4a2004096c01480520148164004d1f347e181448f50880115b83a9aea6009c988003c7a200a47a11958013107804c01304223d00644013adb4521009852102a80095b60a420130a420550012b69ada079bad9c0b200268ee347046634601640041e6879800a802a0c8801e4d82c3601c1432050884961d9618a1996140870092c392c194332c1010e012009802b00b00294c4001ba38d6b75ad0f18802884802c00ac02cad70381004d6b2213ba883c5a104212d1bab58750c40d42804120140050014005005088487891e200297508304109804c0148050014883801400d066c00d0026024c00801a006801a0068e010021d3374ceb51c52c3100898efc3bf3a62e9806101081dac76a1da656b34040123b58ed43b4cad468080347651614426ad1c0630058ec60148de0014a2022137472562746e563006c01caeecab2aee4ab002c044c755742402b00d1201105e2512a31e9729780541087406544950f12504a401ee800c5601a005201504207461d19cff00a462800a01cce7e8e880160124114126c153009802c048061201600580130d16380083caf994c252f94b812110780600160060016014a01092740269274a1908a0226ad3e238e766236094083c71555f251555ec06110480522768b0c01f08c4013c42c9c52715565018822559256481c9d6461a1003002d00b402dd13dc20004807c01f005f59030c000900b402d00b402d700401a2ff8e04014805a011882eb1cac6eb1aac6462200603d0016804e013a0e0013023c6f31bbeb1440c401c0478de4376d624818803b4461bcc6f272e5181007688e3778ddae5c230200e00a402900c86f030084180148052375006060108376d293964e40430134007805a016805a015870020c00b402d29d30ea0780018016004c0158dc00d008330dd540a4dc936c2061080056014392e3638c0411300bc02f039c0e71e0001001800603628d8a3c00021c927245c90723c7800046876e460d7a35e214401000c1c8e00c002b5210023a1cb91835d8d74891003c030723403000ad504008d5eae458d7206da80c011abd1c8a036c6b7509002250b497d25e942c01380446a200a002b00ac2260080056016004c014074000800c003400a402902904284d91df87a5805442500489c3270c02a00a862200738b52399e032390194008716a46f91c4f0103a0010e2bc8d278048d00650021c534a05c52c27402b007136c28d805633f846401090e09b690dc9b609104215650022e22388640c805002d009801100d00d1005005a013002201701b000a6ee1c417106ac80064226015278521248561400c2402a0098613151c280186805e017805e0178112109d08341fd07aac303404220152779213484a2200c2402a4eee424908c48018480600180060018009210d00c003000c0030022421a018006001800600648026421908801190800d400900500150cba32e181200a00c12483c0402f00b8010016804c1c48710064802802d0098a4b292c0c5005805a0131e02780819800800a04f070a8281203402401480540170068c04802403d289241200a8801184807a51248220151010309707802818c46302488025837005450c1430491004b06d286640a90209220090c4c312d53954d81c40101848614187c5bb038802001a00682780068c40803802e00b827700b98880070050015005a016998000917e842faa3aa8d0324014df60bd80158bd4213004402d009931cc10c0c4085d4fadf3b7ccdf291a0014177ea7b177dbe3720001c2efd4f42efb7c2e20003c1ad009b03f00ec6a00070ba60d68ba22e901c401200a402900a74020308210014806001800600e8005002917244f01100449009e07656815a0983009221200ac02c00b80340c2401d53854e004354de1a080285b200a417c00b400b086d4d353454cf5330c1200a26c8aab2a1002a21840251b946e22c08b0811500402c308edba1110404d00a0ad35268ad00108054108109ea4c159c42700b80119fad491523806000c843403000c003000c0189004b702017004c22d024820f00bc02f00bc02f062401a01400500140050c10044808b6dd808ba8c9c20004d46206f00420159480110022db72022ea30700801a2a60a961488a821910048087a87c545020402610580520140054014380200900a402800a8028700401a2a0005c29f8058091803c02f6db453d00a1890009005edb60a76014322001200b8402093802c448401e2988a600170058091803c9d48cdaff814ac321007b558d5601b15118c90013bfc9b5f6d78bc22640024103b2702858056e20004402900a802b140da400085415504802f9ec801230d12c44ffcf58017460041619d89fd9ee802e8c0082002c00a402713f415400580580160058016181200fa82aa09005f3d9002461d9ece7b3502d4160c4803802a00a002e00d0c0900609e45079446da601a800813c8a0f288db4b0550010016005201386da0aa002002e00b802e00b8d8000453f54fcd3f000b80e021011b046c11b0019058801025f897e25f80320b1002db47a7d29f311e4870008083220c806800b80e0213cf373cca7b80170190410da1b6874f7003c0c0842c027009c02f00bc1d0006804e013805a015308010da7b69eca7ac01701c0410013006800b89488200c2002600d001712910201845fa88c4c605180819200c6cb9b2e0f041723600028d583610d97b65e0c4805002f00bc02e00b8d800045fa88bd45eb17b029200c12bdb2b00a002f62002240160058016005803480409af06d49b00064582008935e4da81a000c8b0401100b002600bc02c144401e015804c01300322c1004402c009802f00b0311007c5cd172a2c57e503a000d8b922e34586fc906c001c0a9b64ad9236461b0003c02600980260098069007874c1d3005400f00e800b26bc02800640171018423157456cd80d330072004e99a0ee84ab12ad0e0009c568503135e4d788301118ab9b018ac299803900277d80054d7fa2462480445af76bd44196bd838800a006801a08d800b80c220b00a8ad38a78a2301a021887a144714f944603404301b8123048c00650620099446879c53c51180d010c012e98311f047b0624014017805a0150054034804c9eb3d2c0193dc00460844510869003314382160138a1a28500650d1042c026867a19e01580566048042973a5c9acb6b283090090058015805806f3c0001089e403400640172208424014876001a005c824803e9630138453114d700009c4ee01500554b1119001200d045700b002c182402001a08a422a002e00c883c03410b802c00b0a09008005a01307da00b818820b03e40f700b003e03802199ccb5722250892824803c0346aec42800ad460008e72ed5c8890223a11200e00d1aba10a002b52800234a9b5702230620a1080469526adc4440c414280088052014804c21902a200f897003d00640171018426217885c5079e020c4803907641d907541d0184089935e014005000b8828211291e2538952f760e2001c20c005020d0056214804041328180171048024189805608a033000b870020b06e00290dbc01707004221fa805400c879c01304383f56a1c0190f3802608700661ef0032017004c10e0fcc38b00a8017006441e5110050511803c0160430028009c3e600b841808680500140050014006a011009c02769b00171a004261e887a4d315e540e40034028009802600a05a00060058019805800b8412210009802600980261a4001a014803200b803c0030c52917006401700a4006189d22e00c802e014800c312a45c019005c029001862348b803200b80520030c400296954019005c0c210a34aa014803200b8184214a448019005c0290018620fd21ef6060805452004483ab2818019005c0c2109874c1d3005c1c58d100082864a1600640171808426016e6e39b80504038802c027009c027009c189007005e017805e013831200e00b402d00b402d00e401c51195a251194462140432f0a68ea1cf3c94231008005601587121c4181200a872a1c9005ceef00c061e0148052014803c006845002800bc02f005c94010886f61bb003200b818421200b402d00b0017190041e1bb139400c802e0c1084802d00b002d005c700107939450106e600b826020e286010c286001701c0421477d1dd47600a20988038ed53b54a23005ca40106005e017805e0148a90008bbca1a18684eaf10d00201a8ec950cfc33a6180040026009801900ac10b00a410474a841200c98840117e05f800064017012841a016805e00c802e221083405701989d4005ca80108005e013004c00b8d0021000b802e00bc02f01940164db00ac02a8056132004002a00b002c00bd310009805e017803200b818420d0ce0315a2468b2034802545fb414d05517c016044c2d80cc8332009c08c084b40c1620662198211800e081402e00c401500286159a6e6999a5d122070084424d0ca032800c004c086049a1940650018011810ca2d334acd240300430218016804c018064e06c000c02d009803002780d400180540148052014a058013855e17185c001402340130acc2db0b7802804680302d800a4029005001d0048050cf9063c18f031801200c031d0c7002700780060188062018806200b082c02e00b802e00b801a1056c7d768c2cb0b2013800e00f4a24857c02a201061201e94490af00544040c26eccbb2c014a23000d0848130cf58050018b08021200999e5679c014023401201333cacf3802804680300260098026009801e007935e18093ac00a0982011009803100b4026160801c015805a0168028260804402600c402d0098382007135e4d8036a00a0982011853e14e38659e10c90025998d105440e660409043d9df67799dd0bdd60008833b944033b743fbc00010ccba87eccb732c214801e16e81be01533b4192004c0280bb40290bb1c4000485d6013804e0139608009009c0270adc0270c104240180060015006018208482dd037c029672032400a50e401480520151600212a1b42d50b50015404821e0148052013059c0a5003e12d00f40140054421089dd43093c24c6f0039000a00a801102c80b204b00184d7805000a002a210844402d00982ab00540e008601f207b8058141019020aa0f283ba0e829a023801c01480520148052606005027a09f00140a6400d0848530cca332614b805811300a802a00a802a5030026148b322cc9506c016044802800a002800a180c009144707241cf744101c00e00b402d00b402d603001c01880620170062306003827a09f001409e400d0848060018049a00a801c10c00c00300244124180821506bc1b74129aec0c4084ca06097c25e0054024189824809c83ec00a021a00f083020500502200034428046804c01880580a30030cf3b98e0bb82e890c007804cca40484121221800f00a40290904240063000772f9a26caab2bc094043ee5e33ce0b982e412c007804c016660e013030820b0598166059816678000140130059982804c0c4082816605981660599e00005b2b8013047a11e025800f6565959a03a80d063000601593af0570056682003ee5b34219556550124087c142114044e112821810fb948cf382820a004b001e112ec2d04ec136486003c12b00c4031013082c0090050015005000a01260140874031013002e20b0025047411e00a40fa006884d93e64f80140054601089842e10bb27e0130e0400f82242132750014042c01e108cfe00460120c06004a082330c2090050c41008947a4e780560fe833000a26d89b526d8028382002103440cf03340ca1e0004c1e907a01e707983c000601f0016802800b821220d818e06281860640f000260f103c20f003be1e0004a06000a205f006403a009dc4d02ec0b800a005a0132818a19286001431040213e600900df038c8e000367cb00981bd0711250001cf9401303840e126200039f219096421907452001a013004c013002e0e00834ad1009802600500b1007004c013004c00a184200e00ac02b00ac0193018021015002c00b95a20120c327bd640190000a48c800881d00d9b1fe00c901c00303a008563fc01920380073df80520d7835c660004402900a40290065032009cf700d2034600ba30020d9ee41a0067801746004180c183313db802a0d0043002d00b4014005409108703100c331dc00c807401400a58db00ac029520022300b00505e5802c0b2003c14901b4014005c10910a00e0014818c00a038201100a8140010801500a821cc5b0280021002a015043811600c0032005402a087005409e8028085802a20f29b4a46004c02800a84140140062019025c203082c03100c58a7005064100980500140050014007800f03f988d0050015014421e07601ae06e01aea6000300e100b00e09ddcf00007e58ec40b101963201c00c00a4014004401500846280148028008802a8008c2402903300cccb110c010580520188062008a1c000c00a40ca032b2c24300414014805c01700228700032770005002900540211883f485618182015148021202f4a0600500150304226059016401381242c8002402e009c014009c0a1104805b95de57404b809c00c00c403100c4031064801c017005c01700620c9003802d00b402d00b401e00714da5369482536883020ab63d8647e48a600838020015005000b0056604082802b00b002600b43c000a00f003b93ae4e5078001201b806d0064014044c028fc0bf0000a002a024843402d00bc014005444108680ae03313a800a950011000bc02600980151a002200148056013004c3c0004c02f009802600bc6a0007005c017005e01780e020b26d8056015402b09c00200150058016005e982004c02f00bc01400540c108693a24e8daf60130b1000e

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (83*i)) &&& 9671406556917033397649407

private def growthGroup10Data : ℕ := 0x35b9dd0f74000790220895ab401530940152016010d6e37417d7df5e60240081c3e54e00f653c813004ad5a610002a00a90290086b5b94f143050c3012004b53c5c60e4c98a40244136a7884824b9314804882759f9cea7396e75009104da7850c005c017238000dd61b2842594965422401dac265084b292ca824803ed24ca0d81f607cc09007da3c77e30365239016010d5bb52d25149494824013ab5ead44a212909048027561604def27bc5049007d9f2c09bde0f77a21200f021ca182861eee4030411aaf12705878876826002355a9c1493724d911100259ed939926d3822206004d50a6f2247580850a0013a9ecdd5374b008460082353a5fc57f05fbc8c1005ea724dbe4b192b9380004d4e09b7c95b2552700009a9bea6c57c95f2a048026caf26dd7db5f6c9c00026a4f6526496f56a0c0209023cad07ab5eac6024013651bd553614d888148026c9d5723242c90c829004ea3a46f91bc46a2130012b24723a9a9323920c801f6486471351e46e419003ac8f7a29e8923550c0105ea324698e8a46a2122012b2317a45e8c01e2310011a8bea2da8ad900811083ec84c8c5e847a0d0a20046a22f3dbcf40142044208b1c97845e11783208821045b4d0f3432ed68700026c66b19ec689a0d009106d8c990b642b340a01220db196c67c85b219430801a1c3aebabae2eb6a18003c7f800a0352009d0111048622014005e337a0460041fe002a26c802740604136212e8b33461c64190011e3252097342888832002010e24c4696fd920c400c021c6e48d2dfb24288019609bc018e73c0081900134d85b609ca77e52480043bc6b62ad88b61918400c00a4b0f2c3cb0f402441d5fe103240c3bbad8000334c9980e602980558000669913004bff2feb50000cd3031a2c69ebe7482801ba60634d8d2d7ce90500374bcc67ebe7c679228004d7ceb4bcbccb48182020dd2ec1c600985d95c0001b5ee13944eb4bc66840035db75a225dc5a0c928007bb6cb42cbb2b41925000ed2e9682c65e5d62308009a5ce32cb404ba84610032bd89749dac59f9128007d7af2e8bb56b3f225000eaf59da097425cf4810225a5ba9998ca4b9c86100134b6c64d67d97050c20060bfa35880585032242012d2d163958fd63f2090221a59ac7eb202c7e4030443491c5a259e96750920025702ead3ab2d06a60400fadf1d567555a0d4c8001e118ac54632161e9c00023485273716258a48b000269084e6ac518b09124004d1f2b71181448f50880115b762b92c689628580012b5fc56c4b1962509200268e38ac62aeb0f200a212d1b9d4695f440d42804135a9caf58a9caf2a48001346895ce5725844b20004d698013161e501a920004ad216007481d1f41202115a22be189b626a491003eb4195585715769821007567f2a98af4aeab00600ed18402b74203d4406800959ee256ae462584150022b3b951d5c1c4a489200239f6a3eab74adc9124004db755b756d95b52480413a2d0e74e7b0e728900825cf594d55b156c089200268ac77e623388d1244011c459597565651e1880413a29e2132854a12611003ab1f4bbd55755588a2009562eaa1935e4d79828011023d52b54bab1540c401c047aa54a9661e8818803b44654ad52a93a9181007561ea922a4853a134000c1b9ca1828609b540d001fb6861a9869e1a46110010029285a4cb93292220043907260a36aa699848011db349cd52a94a9208c01fa1a80552506170811803f6cb527d49d526c641005b8daa50136e603100e01000a4a182c3cad34680013a191e0078013644c800470ac51f932951f4780006e86123aa88f853120a00fd0be470511f0a3241401e118a8965681448831002008f2b4ca2b50f9023005e85ca1de142a1c908600bab41c4cab3c67842a0013a15e1189f127c8445003742528661cc872d049005683e3300cd0331210c012d0906671988666429002555fa76c9da8022468002741cd06f6bbaacd00908780522960a581c2a010308aadf08170d5c344224013a0bb858e1580508048426aa54e593964e548091048c5b203480a9bda190008aa66a96aa6a402408821754c60cf8344800811042ea97aa5b067c1990c1005870e306c3990e5a09200a0e1c58787321cb4224014300006801a26908608029bfa8f7a3dd4d148c100568186af162f828a18200a6fc133a4ce5338230401553a93d24f4c770470002446900b402600f50d000481f6568476a4df1860009d0030398ec23af302401d53625de97725da444804aa644b5c9af26bcc14008805250c161e525a310008cfeca2428909b2261002380e956a95fa57c3c0002ea2c6188ad38d2d006105d4571a546957ff3840009a85e31f46e91b93240023506c61f187002e8c00836a0c8c3630c005d180106d4119ec461600ba30020ba802309cf5c01746004160dc231e8c70032431002369b357d15f31d8468007d39a59ea2c052390d000fa7309d62b40ade28802194e5a2b68ad936c43800429c627a49c62b78a40086676f7e25f877e110e0010a7122da8b6801921880259d8d3257d4002e804883698c26c09b026c0b40006b5da4db938c4f49480110a6250eb43a6f9a21a001f9d5c51d147b5ae804844402911d09b2005dc00106b5804d916625989112012da350bf42fd0be2c002259cf2182860a180980044b68b42ad0aebe1cb0400967368552154227a608012a56626e42a10a730840234ac2148851201c444803a95189a50a14270c28008b56a00ca13800b9006211be11097425801718044174a6211e4e3138c444803a949bdfa947a521109007672112bc4ad7bc1300108da050542719053206401d9c7354a015449880c803b38d41309c6d9fc8c1005d27e4f6002e82510403080754a182c3ca4b4620011498445b7b15ec2412044367b88aef60bd7c819007d2631160294d4120481106a30b8926dc019209801db3c445000bc44e4100c4b38a88900176a2902018903aa015136e00ca04c00e075402826d4019409801c0ea943000c8358811043802900a002f00650260076ce5111444200c9034012ce1e21c6a18019406802549544337ac5eae412043b66f3fb8a2f0078430085e70c51113a600f103010da4a4b2027340192a0801c0148050013802e808883f3838822207bcd8e10005de605908032fe50c06010a466f213e24019206800748c003200b9f044010c440290ef03bcd99d0c00868052013804e00f218800800a43bb0eef6654300218014805e017803c862002337e87aa1e8d98d038004005200c802e00f200430b00a4020008001e43100179bb003200b9ef44010c4002900a802a007950008600e47b69ed801a3800110cdcef12bc46f1020c401e014805a016805a818802e8fe2888ad12b44828086046278c1e2ed1b2310008d964efe3becef91d0001ed1a9dfa77f9df05a0003e8fd3bccef23bc0b8000751f60168058777228010fd9549b028409b020842199b480541be86f8aa0003f36831789d63ba482108666cc4e313ac774104210ca3d40282b78028404421b9b386f401406f2808843736527280280dd5011086d1e30df43745059062010a3be1b386c41ac40c401d9b043530d41da8ac000301d52b4ca23006503200451bc5111694766934000ca3481ac867a19c60c00200149d3e74f0032e0100400293a5ce960065c02007d1964d9140e4e69d00010051ce5f3978339462001b9a9d18345e8022870004432a6811a0300990a0109066ad03b4120132140212a2d49cd00a802a603001c1953408d02805a830084432a6811a0300990a0108e68976a33fecffa81800f0c44a2b859e166407001d44b007a01e80288068024e3f38f8e3c005040d004e67b0aec2b97651018111a1c0da936a4015204821543c005001550ee860042b3296726876a1d50920076650ce2b38800aa02410aa1c09b326cc01520482159938055437d0dc829002a86b37e09c6271889200750d175450cd433a22400ed8c4dd73764dd8107001d42c13a66ed9bb440e003a857275cb510054c0808550ac4eb939a4e6921800fa1409d72c4001530102179915d3574cdd30486003e84f847611d005080d0096c546db9b797471640012cc80db636d82a94c80025420c21e6d91b6660c004683f00b402600450e0006507d085420c4fc101c00fa0f20ff83f412d403801d41693ac4eb13ac584002998626dc9c528f4a0810850586be1af600a9c0010aa090ab935d0d7230082159889ac64e36c40461003282227b0d6100548041848052015005400a230200900a402800a0014460401340c948c4d81a96624002b30e2860b0f658d184005d028591148c691931000aa03cb393414d112620007981144e6849552502082e80b273c9af654d608005501459c9a0a6821308003a01012d827209a603001f97e805801599dc984000e7ff00b002b64d5310001cff20160056c9b2620003cbec02c00acced4c100073fb1428670002861080472f7289ccd7335882c0088052666199600a380201000a4cc53310014700401f3f4991e64714968c4002b60b320cc8131fc494005cfca6428028588100a2109f88c620064014280c01f3f098c200c8028481803a7e031809d626d4b40007cfbe4d818ba4d7970000e9f70c593160014380401f3ed98ae62b0028680803a7da3154c540050c81008cfb262998a400a18820109f5e0558150a184a8001d3eb322e01680589a0003f5fd26c8bed26c89c00094f9802413600e3238000d9f219058116044452001b973005401500548e0004990331049c6b854950001cf8a016e5c800a214200c9efa03c80f0c35232002207417fb01d8032407000e7c230d4c3730d8cc0008cf764fa18666191c8000f63f09f427a4ad83a000193dc033a0ce002e8c008367b030209b026d4b800074f5e602180600c91840119ebcbfe2c8001923080233d517fc590003246100458e82fa4ad0274c8a8001cf445f4dbf96fe91c000ccb58bcd006001630500233ca96ea00a002a410843279426d8b732868e040084f265b9135e4db9a100119e48b7126d4a1438100213c7dbdaffbdbd841500435e7b7adff5b7a8814107cf200743fecc58a05401062ec9b72aac01520a021daf23fe4ff88028405804b2d37fb98b9005100b00901324db805400aa05010e0264a1804b4015402821c04c936a014002a814043802900b802800550280876bbcff63fd600a9008312cb41fe662d401540106253c45bc6ff1dbc4415003b5db2d54a48004c40e002659e523002651e900c20b9e1cb2027340152a0021c0148062014002880a803f2cd7f5dfd6b74ce040025b8a590bf9400a8c20110d754af12ba4af013800193be95e457415d078000340ec280c9e9280d4c00066592c41b1056d7234000c9dccad82b5cad026800193b88028566802a4008c472c7d735fab7eb501c0048052066819bae7218020b00a403100c401143800120148028008802a8008c30029006c01b00450e0006658000a158400a90023109d94014b668015200461801480540150022b00082802900b402d00b500e0064eb2520948c520903020a023ca51294186046400133ab943a00c802e405082a75626d8a1b2868e100084eaa50b935e4db9a400119d4ca1526d4a1438400213a8938a4fc93f24b0002e74e26c8a072734e8000865504df137c4e71a10011

private def growthGroup10 (i : ℕ) : ℕ :=
  (growthGroup10Data >>> (83*i)) &&& 9671406556917033397649407

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 14149 ≤ i then 7 else
    if i < 6219 then
      if i < 38 then
        if i < 17 then
          (growthGroup0 (i-1)) * 8 + 0
        else
          (growthGroup1 (i-17)) * 8 + 1
      else
        if i < 53 then
          (growthGroup2 (i-38)) * 8 + 2
        else
          if i < 2478 then
            (growthGroup3 (i-53)) * 8 + 3
          else
            (growthGroup4 (i-2478)) * 8 + 4
    else
      if i < 11642 then
        if i < 8045 then
          ((let z := growthGroup5 (i-6219); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          if i < 10055 then
            ((let z := growthGroup6 (i-8045); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
          else
            ((let z := growthGroup7 (i-10055); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 12968 then
          ((let z := growthGroup8 (i-11642); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 13759 then
            ((let z := growthGroup9 (i-12968); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup10 (i-13759); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 10 21 i j k E || localOK 5 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 10 21) db mask 5 21 i (rowActions i) = true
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
private theorem page4 : Segment 2304 38 :=
  by decide +kernel

private theorem allRows (i : Fin 2342) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 10 21) db mask witness encoded 5 21 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 10 21) db mask witness 5 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append page0 page1) (append page2 (append page3 page4))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 5) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 2342) (root := 2341) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 10 db witness [0,1,2,3,4,5]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthDistance5

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near independent smaller
  exact Erdos64BoundedCycles.GrowthDistance5.complete G conn distance cap floor ordinary atA atB near independent smaller
