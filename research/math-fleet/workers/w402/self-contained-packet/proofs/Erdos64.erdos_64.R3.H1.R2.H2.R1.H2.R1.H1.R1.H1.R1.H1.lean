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

/-! The degree-constrained graph certificate for marked distance two. -/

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

namespace Erdos64BoundedCycles.GrowthDistance2

open SimpleGraph

private def blockLengthData : ℕ := 0x2379d60000302c9653a8b5ba955cba7ee0bb70ce86478f33c78572321e7250c44e2446e4f83f8966de4132eb0ca9aac6c9a4cc1b4359d4931cb1196e461ce2650000204e49e625096d5c5841958644f5f924c63f900010b44bfa7f855fdfe74a15daf5b2d9a0a0e1b20001cf04899c48cdd331c1d27145a01bfc46c1ce64a1b106329648e390c71163091a59ba13888e9b500000000c682599995a4c7915d5d46357479c1b4800000000c25eb4c48eb14694971db0911642c49700000dac2af588e63e0f948b01c170dceaad128d253c571f23811066a649ec192fa9e0d0522d0fe44d2889d5a1a982553671a0218944a0c52942f1650fa0000d596280c0b08211d408f3119cdad912a593d21e198ca35cb53f9505e219495254014a2f4ce3ca800022cb26a393699c2e410f10abd7f6212eb3244970623598f9be2d228c413d3930c4f23c7732c4ba0001f3240548413289c9a86144a20b623128c8b5200003c2a194af54251c93940aae58f090826baea40006a08e35208dc76825e94d1a747dcb1fd6d7ac80000000ce7ac72d2a545a8a2875c68a66667466800000001e2d786c3e38fc1df9694e73a8ea08e65000000000fdf72d75816a5208f175213ec7852b7e00003ccc8961d9904c693f2016a642ba2908b085c80006e9809e7d41910761f1b94d08bd23191cb2990000e9aad26f4cc2da7c80803e1e8f460370850f200000000f9110e4edd8a5e28e98908a878ee616e000000004cc75dd12abb3f289d131a1fb22116aac000000006d3c376457722e4b771f38353a618c7980001c9a210c88483a93524738c3c28ea192c426525322c9b0d4ae4ecee3a90d821c65b824330d1526ac71110c3d154229788805c4f9ba852cc2b98e0f500005a451d6b80fa31d0a88c3a6333a501c55266900000001af67b6dc8a3c5a3a63310d9b1652b44d000006a332baa916df130fd047f13a5cacbe8128e40004d1711a49918b025592aca0d6211706e2535c800000005662d72441753e474a9966203562d2ac8000000012d2c8e488c44883e9574a7837c551a9100001122c63a59b424218f89646234db3a664918640000686c2642b48d07b57af68996981e5747126480003ebb8e05c2b278f6656face58d355368c25f900008641bc46eb84a2d49e7715af5030e44da44720000000169c33941260144a0f8749a25f8a4e1f200000f4d067309598e8b27109325064c5c9841be480001496134532f19106ac6f466fd99393e69c729000118b6134ae991c9a8d44757a52023b1b9c849200006c1e231fcfabe331fc7660271ed16f7d40de496270e20e8521987e488fe9f326b02c440c161ed0000311903e220f0c4b65d271b9106083ddd8f1b90001b76520993205e24d528963b820e891f068352000034151114cc4755a4df1562712798e93944be40003a55e8438c057943759d58c624789c7a401bc800000007992794d78ca333a1f3c708ecf5c374380000f7771f1c84334188a0843a9e9649da444685200013f3c7c9ad34974c244fcbb1a5d5a827341ce400000004042caaf4cc7c5d62a6c32313ad228c1c00003bb4a1c478957e1b3445b41e8d7a9b4e465b900005224369b2f681e38f6866c2c222fa4687857200000001458e2990cdc625a66645b8c0ed8e1dd600000f04e3e30ab944d749c5d905c171e506432e4800000002544606f67b8416a862b4f4a6592503680000000000011ca1937024cc40c66dabb353bdc4e0000a0a64e14526844cb1dd3188dceabaa93a1de40000ccee92851950c893008070371e9d5384234c800029920a4442a2e43c35411f096624abb1d12390000938babcb82e3ca0c865c12910c06f33ae08320000000195a8ad3d29964940d8fc788cdd71adba000000002a36bbbe3bb3a9afb15a33518a0c8b1340000000037375e76883d486138427346573845778000000004a7b08cec529367e4e685f2c764e709f0000000023c7cc8f0dd81e1cbb091110119b9c4a2000000000d0d9314139f2226231ee95aeb5d2c79c0000000024263c40448d3547878224373d6d526480001171c8e4a06135af30c150d8682a4a210f10b20002950fa393d2c715ec15fb239093cd070600ae40001b8d89a4887466b83d3da718d16184463022c800000004393282c2d383a4b62707f8271f4dff880000da3441458301e10088972293d0e82120b46b20000ba40293bc3e1f168dc7284a707c6c361c9da40001087885a9466a24f4719d670583cae524f3048000332e0564421198be1d1eb492910ad6bc6879900005f2d964e49e0e06c5429151709e62563aecf200023f75ac67687588ba4292946ea4a2b46a7d4a400074b1f3962addd72db896944e0bd400c72985c8000944225ca94b944b2d63016544c871b8de12f90000000160ed51435de091130fa55165609e7f07000000001f4b5aea57e568344da7f4b054c95725e00003a56f054b0ac74314116d188d59519422513c800020aadd3514a3c9a58c0e9dd4a975fd587e5190000b65b54b02924d854504023178b4623b154b3200000002437cad4d59a7532884b8cf0f86dc7996000000005a4569def2971e458e2c22233dba9817c00000000401e255b4a7a6e96a01e33484b67909280000db4ab11b1263604c32150d0f0e8553e20041200005a332e19ce8ac848e5049c41aa126b771e626069e41d33b08c4afe951c29aa18aa2765c8dc6b53088734cf78e4f84f12a599e992d4b59d55378f3a00012eca5638cd0c84dbb390882f1203231255792000268e1635d542861627c92a43998576a72da1640001f6a8cebb8ecaed79b452b0272292520e853480003b1d1f42219ad5d0dc4f0d55a978ae4fbdc89df2ed0a9a86513c5819c71876461cc6890a2eadd40001c375709a19e8c32228cc870d0ac882d2bac640002b9ce6330908de1c12109311e118d0322219480001f3858c2b1e1595ca57a466f964d8c96d9a6900004c3ba95c12dd0568462c2c1d91e563720cfb2000114b061228fe8f4337d04cb221fd50b45f42a400000002fe3e4cfc5249a8f29acb9e18e320d23c0000291d5461a199953887572862a2d1f968d47b9000081482cd3d162890ce6c1190e0b4110a86ca920000aa40148b478503dc628f79301f09a372491e44a218f05d8f4731ac7dc1710baa361364a9b87bd51a411f086510ee2e52521ced38c8a309d134cafa0000a04ca1c68521e2795cd57098174bbeaa19272000000016d3254ca4a4b65556717287088d1654600001382a483196580f29634ad65f7f278bcb6604800021148363523158dc23168e8f8af5a4436d9190001556cc3e25b91e95936b71d86c6af551ccea739e0b09424c2a0dc4c148a41bce758d68889f767a80002a866412f1d1425dd0c771af18f1dcce7e7c480008297cc82421948b05e3795d2439569e1a8a79

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (163*i)) &&& 11692013098647223345629478661730264157247460343807

private def blockStartData : ℕ := 0x24aff495a090c891c4aa3072c59b5894970fa42179fc26de841690653e05bbbfb4c7e372f87bdec20bca7e78742ee7e9d785ba7da73d64e5c4dc7623871c6f95eddb25b85836b876bd1ad3f2da19ab371b66096ca26d902bb19eb62768c2c8180852f72a5db4cba05d6fd02d4085974eb0ea55c3dab06954aa8a6745482b289d84fdb29d221362925e384a5f493181225023ed7476168bda9146422100433d4853b90791209f44099c7fd40fc799f41c3db12785f8ec8b9d1f4397b87185cdd291b138354ac6610cc3de17b962e4885a938b0d11562329b6c518309f8b93964264944a2dc8a4f900851deca394806c960cc1517ac22d338576409ffe12c3e22fc842bd87e2d0ef281bf6830cf0520f08f90104101b5982e05042e004c1003b400000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (19*i)) &&& 524287

private def blockData : ℕ := 0x362e6000068ac0001a1f0000d41600578000d29b01e87001a1c014600068fc02e040296e00a6580034a66040f40094cc08bf8012998105a80095e001a0081d8014f0140117d0020082cc00560034a66040e400800a4d004a66045ec0094cc082c40056006814cc081b8010040dc0094f80f3e800a480a2580359000cba801000623802533022ee00401177003a700d6c0032e60040a66040cc00802066004a7c079e40074e0354942ca61ec0f0e014282803c38054b424a61ec0f0e010e0529981120089181ae6bf80021ae00ad4c6b92ffe00804c00ad4e6b12ffe00804c00a5614010c8142d492983d82190390a56b022e20051706b9afe00086a802b531ae4bff802011002b539ac4bff80201100295850042e050b524a60f6085c0800042e054b424a60f6085c095ac08b780158150d25a512b02802460a16a494c07b048c1315300a008540a170494c1ec10a8143c0a8d0000258c238000498508a57850048418450b524a6c3d82420c23800048418454b424a6c3d82420a621401098142e292983d821302c8aaa98124d00002488000122112b028025c285a925301ec12e1000025c2a5a125301ec12e14c02802110285c125307b042205eaaa60490000129847000096242295e14012a18450b524a6c3d8254308e00012a18454b424a6c3d8254298850041e050b8a4a60f6083c0cdef2aaa6059d544ac0a00930a16a494c07b04985954b424a603d824c298050041a050b824a60f608340bcc40e89ca306ee0a3500611c00025242295e14012218450b524a6c3d8244308e00012218454b424a6c3d82442988500416050b8a4a60f6082c0bd554cc40b26908a5785004b18450b524a6c3d8258c2380004b18454b424a6c3d8258a621401048142e292983d820903088781d1b27c60ddc1462008098050040e050b824a60f6081c0bc3c0e84a4e4f8c1abdc1f880c9f18377054908a5785004a61142d4929b0f6094c2380004a61152d0929b0f6094a621401028142e292983d820502f79770f02cb745f141310a0080c0a171494c1ec101815c6340000958200004b412944c42802010285c525307b04020633400009482105311539422de5ae1361598a44cd12845bcbdc26c29805004250b824a60f608782f96a414c4a4e508b7e5ae15456a414c4a4e508b7e5ae15c56a414c4a4a708b7e5ae15c4000094826380a00159735fc00109d575d14c4a4e508b72d709482c23d6a4a0c5837fdc21286d6a414c4a4e508b7e5ae1595a905312939422df96b85656a414c4a4a708b7e5ae15900002526eea1400500ac8a625272845b96b84a4ceaa000009498e02800565cd7f000427750a002805645312939422dcb5c252ce8a085a9253003d82b2c7014002b285a925307b0427428c4a4e508b72d7094939ae80001290260140105050b824a60f6084bc9a9b29c2295f850052746381400288b9afe000858802aca708a57e140149dd14c494d698c1b97b84b85847ad49418b06ffb84250d7977264a538452bf0a00a4800005246381400292e6bf800215e0080000526538452bf0a00a480000524000029285002805245312535a6306e5ee12a1611eb525062c1bfee109a3675e5dc9b3a0aad4e6b12ffe008480a4b88c43cc5837fdc2129797726eacb6538452b7850056744a708a57e14014900000a4800005250a00500a48a624a6b4c60dcbdc2525cabbaa98959381755751d94e114afc280293a2538452bf0a00a4eea1400a014914c494d698c1b97b84a56eeaa62564e05d59d5d445100002932a42295f8500526900004a74280080149a18929ad318372f70949be6ddd54c4ac9c0bab3abb8c93183770508803a2d31837705088022171494c1ec10c7cac0ab9235e98c1bb8283c01026214010942e292983d82131312f2b02af4824e4f845ab5c1e780bd31837705484549f08b56b83cf01226487c22d5ee0f3c05300a0084a170494c1ec1097aa9897958157e4d2d4c6b92ffe0086d802b539ac4bff8021b600a140a010b81b85b834c51c5485985440140215028f8680002220800008a82000089c08000231028501402270288028042605f1a00008bc092468be096af7078e0252948a91a298365ee11304a4448d14c1b2f708982352a6c64c00014455000044416a00001392c9329a298365ee11681615a54e82d4829272345306f97b8526700008cad482b08e9c8d14c1befee1495a14524e468a60df2f70a4ad4829272345306f97b852660200272524e468a60d97b84785f19369524e8000232d63814002921649c4d24c1b2f708c95a54c992d8c98000293a00008c8000027215a54b31204e000119d42800a01599808009c949391a298365ee11963e4da54b333a18e0a00139d154a069a02200a0109f0ea04944cf4c1abdc1f70209133d306a7707dc0915133d306af707dc0911133d306af707dc09439968d062a1405008982f06a1a48996f825abdc1f302060d46b298e0a0013a1a50c489572825b2f708caa283d35340001392a699eda8a0c926800027200000a4b1c0a0014900000292a3db514193a9a00009c8d7b9b6a283646b400004e5b8810023265d1b9b6a283a7463828004e745a2938324d1a0a8a0d349346aca8802804287c1286800023248994f825abdc1e1020a441a2983656e1144c128dd0000465a0c54505a690ca7c12d4ee0fd0418382d0d6819a62460e099113412ddc155c02146825bb82ab80506825bb82ab80510050084f81766b57321ee4344506298a943770555008766b57561ea41aa5a125307b0438452d092983d820208c54a1bb82a980442c03b35abab0f088684a14b424a60f6084800042490894c84b4bdc21248c0c54a1a5ee109324bc8c2c03b35abab0f288d0000096263850009622968494c1ec109000084921129909697b842491818a9434bdc212953512f230b00ecd6aeac3d226831c0a00149dd40100212b953512f230b00ecd6aeac3d220422c72968494c6bec1498454b424a630f60a4c22a5a1253187b052551424a60f608494b53512f230b00ecd6aeac3d23a052d092983d8212000109242253212d2f7084923031528697b842525e461601ddd9ad5d5879c4686ea00801095ca9a89791858077766b57561eb1090299e94357b83f114b424a60f608481d9c5ad5d587b90691462bd096af707c8315286ee0a86010ecd6aeac6a3dc835a08a315e84b57b83e4a4a1e530f607c8c90b02ecd6aeac6a3c621ac7500079202482960b882adcd6213ec01f220095ac08768014dc0d63a8003c7010000f1c040003c9010000fbc052b1400f2405a87316a4bf804144012b5810eb00370698a38ab857880078e02f0800fb4053b0d000044411f0c00045413e095e28022a0be180008d40c04003c501804007d60247c6800023c20000226092b050044c1000046605e2001e180bc2003e9016cd000046847c300011104f82578a008882f860002310301000f040601001f380b69ca347c3f0001598cd40001599d2327c3f000159d18e028005510000f94055d25d4972a500002b3a31c05000ace8d2925004ac0140159d1131654a0000566349c9f0fc0005674016a611c9418af6ffb8426289897a031c05000ac80007ba03a09aae8a92b0500451d788007d40b43a84a307b770527008f860002327c12bc500465f0c00046602001f302d0ea37c50788007c40bc2003d701ce8a1a00008e82101000f781804007aa029ce8a340001190a2a02001ed0300800f967453653c0000a4eaa6a0001f3baca2d4e23128315edff7084a52eee9d094a6c7628005258e05000a4b1c0a0014918ea000f900000a22c7028005258e05000a4b1c0a00142116a611c9418af6ffb84252b9d957774e94eb18ea000f9d6381400292c702800524c702800524496eeea51d196ca78000149dd1ad5425ddd3a33b294d8ec5000a4b1c0a00149638140029218e05000a498e05000a4b1c0a00149099552e8cece81503a9744a2529b00002b3ba00000292053caa9744a67653c0000a4ee803a974674a6529b00002b3b2a6000052684000149011d9952e8ce954ec64f8257e280273a680007cc64f8257e280273ba2d4e23128315edff7084aa54c0ba126c64f831c95fda009cb1c140027231d4001f20000273193e0c7257f680272c7050009cb1c14002722d4c23928315edff7084a96eedea605d29464f8257e2802720000272000009c80007cc64f8257e280273a000027200002722d4e23128315edff7084a665ddbd4c0ba7315c1eddc141c021707b570507009a1dd3434101000f10601001f2fce2a1b183db382a41e2001f2f0800f9b312ee248d8c1ed9c1520808007c90b28c1ed5ce0f9b51312ee2c9ab524c524e5183dbf5ce14456a498a49ca307b7eb9c292b524c52465383dbf5ce14440000f95752b00a00a23a12728c1ed5ce0f973a898977164b524c5611d39460f6fff385256a498ac23a728c1edffe70a4ad49315847465383dbffce14918ea000f96381400292c7028005258e4ac1680292c702800524611d39460f6fe707cb132aa2625dc69d06b43a89897714da519a80002b2b524c5611d39460f6fff3852740000052418474e5183dbf9c1f2979551312ee29bcdb9ac425ec0208e00e92b1400f95b9ac427d803d240155a50356e6b82184015b1ae0861004e1556540d34578af0800f2814e59506800010b0422800043417840078c0e87855924340002120865244d07adab9c1e102e1e156491a31c1400278ca000213aa401004a4af490f0ab2c9a31c14002732800084800009cea401004a4f7b77490f0ab3c800000a48d0000f937585a17b77490f0ab223a0900401297a5a4878559a4d18e1400253a1878559406468d0cd450f0ab28149a0e1e15c96590d0c70a001296b412f270f0ae4b3c8d1a120100252cd432f270f0ae4b22268000013931c14002722402004a75eddd0cbc9c3c2b92ca8818e028005663000109d695742f6ee865e4e1e15c965c6067adbb82970105745958241a04e2b2b048341e1001f321e0dc5656290d6e80007c830c3c1b8acac52344ac5003ea06a16e06810a4854bc5003e6053b06800010f0495850043c1000081c0a5e2801f103b0d095814012a1a53156341aa6405004a49f46a68000004d14ac05004d14c80a00949ef68f425602802722561401096380a001590000f9d0000252d58e85ed193a04c80a0094bd251e9a12b0a0084e80007c80000948c37b49464b40a93651a0000427400004a5ac3446da68638500094e8a01b68d0c70a0012210000f9253560d54686392b1680252958a007ca5605004a44ac0a0094a4d11ae9a2d26611d12c1ea6ffce1295a4c48960f537ae7094ad26244b07a9bd7384a4048960f5357383e632da88d490b49984740b17a9bff384a569312058bd4deb9c252b498902c5ea6f5ce129012058bd4d5ce0f982e75b511ab3a12b1400f9692b0280252e2966ba3412f1400f9ce8a0d1a4e8a1a0880802324e979274246836202008cb554bc93a32681715068243c138921a1a2643c13892340000094a5605004a49530f04e2c9a12b028025263814002920001f3a6ac5dd4c3c138d2d0654aea068175d9cd5c9068d0c3c33bb9b12eac28a524a01e9a990f0a0c21a1a4918b87867773625d58514a49403d35321e143846800004a7400008cb586aaa2462e1e19ddcd89756145292500f4d4c8785161340625d58514a49403d321e1491037419bbb9312eac28a524a01e990f0a688340002126394002121c3c33bb9312eac28a524a01e990f0a0421a2c8f2992a6d7384256c239e53254dfe7084820978b87867772625d58514a49403d321e1428468b23ca64a9b5ce1095b08e794c9537f9c21202aa925e2e1e19ddc989756145292500f4c8785121363094d64794c9537eb9c293184e4b23ca64a9bf5ce149844c000293ac72800424b611cf2992a6ff38424d0e16d55492f170f0ceee4c4bab0a29492807a643c28b0a3094d6c239e53254dffe70a4c61392d8473ca64a9bffce1498458e35000a4b1c0a00149000084964794c9536b9c21231c0a001490c3956d55492f170f0ceee4c4bab0a29492807a643c28d0b0f8185b800567c0c2dc002a3e0616e00149f030b7000a0f8185b8004a7c074d4005a01a95108c0a7200d09e0034ac0aa9801a382968494dd816a402f006b20018280a99800c140400169c02f00d0000b95a12537605ce94cc0890044e8c0681c80168c02b724a6ec0b46012b98115b0028d81a039002d08056e494dd8168402573022b200760d6c1dc00100e016bddc00100e0162d4d424a61fb045c1530280117058d52d092987ec11705c56b980020740230d7c1800091092b62ee00084ada14004b854d62d092983f60970f2b16a8a12530fd822a0aa214008a831800607400962c080f80157c6be0c0004b10000258b62ee00084ada14004a854d62d092983f60950800012a16354b424a60fd82542c5aa28494c3f608caa214008cc600181b00258b0203a005f375f018000a4be4c0004a41720a0024c2a6c968494c1fb04986728b822c8058d52d092980fd8293b37bc54a7800014994df0d8000a4be6c0004a41730a00252a6cd68494c1fb04a6538b8226536354b424a6c3f60a4ca7800014994685e6eb62ee00084ada14004b15358b424a60fd8258eac6a968494c1fb04b162d51424a61fb0465510a004663000c0a8012c58113e5d46ca3072d9bc004a74093e2e08a6012cba9a05c8280094a9b25a125307ec1296974bc3e9af83000124556c5dc0010918b545092987ec1195442801198c00301e004b160404400f9351a7c0c0004e7400018b0325c5c112c4aa28594c3f608a2a4d4dd00006240bd717044b12a8a16530fd8232a5e4f4680085533050d038a000023e0b948b30246be0600026424a5b414004c41000024a088aa66003254bc006014009aaa5948b30a4d157ccc0004e45cc14004e75135382218054c9f00325fed694c09000001497c06000292f9980009c8b9828009d080000525135382208054c9f003268f6b4a604e8f9980009c8b9828009c913538225eeed694c1969a821ea7043d009d2b998126ecc80004e44d5073568494db7b04a4363aea95ccc19000005263260000a4cc80004e44d5073568494db7b04a4000002934d754ae660ce835ad39a587733064d1f03000139d085a9c112a62f8018609a5413024d07ccc0004e41b3494cec0c926b6a5413065a00868958857b8324f530c3468010d12b10af7064daa4c3024d0f80c0005275a34e6f2a930c1907c16d1a800a4ada0500149000002922da05001493ac9bcaa4c30a74068e61a1af83000129d0a66003254bc0067380251cc346b5f2600025208929c112a64b80192fd468e6049a33f5006834a6604480227425a51f9201a0d400b7c056d494dd816f8095ac088b8014557504b4a3fa40681a8016e80ada929bb02dd012b5811150035a1755d412d28fc440d73f00020180860a1414c8287776685d57504b4a3f5106b8ae86000424b0a21000cd9004b06046d802ed0cf6eeecd0baaea096947f221a00008a82e7b00022a0ba180010900002290221000cd7004b06044e9894867b7776685d57504b4a3fd11b1941c11328c1c113080066a802e78c0009e3ad288a044a0c58c3dc19aa00a854cc4a433dbbbb342eaba825a51ff89ab54e124b7f80212b54e114b7f80213080064b9e3000268800009a2000026c20000272a621253017609b08112831630f706485954cc4a433dbbbb342eaba825a51f84235cf06000566280008c814c424a600bb056764b8b655331290cf6eeecd0baaea096947e30e9080064eea988494c05d8272044a0c58c3dc1922a6625219edddd9a189755d412d28fc2135a8a00023205310929805d8293afb655331290cf6eeecd0c4baaea096947e3080000149490001190464a62125330bb05263260000a4bdb3ecaa6625219edddd9a189755d412d28fca1d0e78c0009ce8054cc4a433dbbbb342eaba825a5249f84268d74c60004e74077b2a99894867b7776685d57504b4a493f185a1cf1800139d089418b187b832454cc4a433dbbbb342eaba825a51f9f0426ba180010928a21000cc3004b06044e8750d2565045f07040100961d46ca000094c840009480135443e9b280002532100025201baf6a21c94e980000ace800012903e307044a988494c01760acebae85ed443b2e78c0009f820cd4be30ee0bc812b5f186705e40889787401464680d2d8777d1a00000094a988494c0bb04a6d543bb926801b2f2aa1ddd96884003262f838225ba050ccbcaa8777a75cf6000458595d0c0008490800657802583022c401b06a1ab8c1c1130800656802e7980012c75d8ae0e0890225062ae1ee0cad005420d46ad528452dfe0084c200195600b9e60004a4000094800012962a504b7d80212a62125302ec1290225062ae1ee0c914107a69ae8b00023214c424a601760a4eba59504192d4200193a531092981760948112831570f706488362d1ba16e83822470d07a1b140004640212625a1a0d91bb1400046402554c4b4341d26ca78000149d4200193ab741c113ae5c1c112050bcaa98968683e529e0000524000029284003240000292b5520e4b7f80212000014962a904b7d80212a62125300bb05240316f2aa625a1a0c466d93a30ee0bb05ed93a30ee0bb058d93a30ee0bb056d93a30ee0bb05b27460dc1760a5b27461dc1760a1b27461dc176099b27461dc176095b27461dc17608f7552d0cec96807e6a544228261da241ae70434400bdae70434400b1ae70434400adae70434400a9ae70434400a5ae70434400a1ae70434400ba00193200b5c608688012b98113600d3b2f25a01f9a95108a09b883794000c97004043150b97064b802e074a0d0000850b9f80010a1000325401010c542e5c1921fdece890dd0dd602623dfdecea91a53109298176094c22a62125362ec1290a62125302ec1292988494c0bb049129a3988f7f7b3ae4d00001298470000948000012900002522de8e623dfdece845ba040cc47bfbd9d197234000094c2380004a4034b311efef6746422680019120080862a172e0c90e075a0ddd31505bd2dfe0084818a811e9698a85ffb8425bfbdb81d321bad012877f7b703aa4207c0c02c002f3e0601600171f0300b000b0f81805800567c0c02c002a3e0601600149f0300b000a0f818058004a7c079272635550453e352a26211814b106814f80e438008ce006818034053e03906002300d0301a5b54003c207c50850c0d653156d280085836280007c8a58340002042000101056d28008482000109054e440080820001f22c3410800084c1000213a8d9451a08c0004262800109847000094a1aa6534dd042000213040008480001292de54ca12d2da500109d00007c89d541a00d5d5434049875d1a06a544c3a92696d280084e80007c899d41a01b3a8680349667d1a06a54cb339272bd6c704682e5b1c11a0a96c7046820001f285b1c11a0ad8608d04ee4c69a6a544228266207a58e08498017258e08498014b58e08b052b63822c15258e08498014258e08498014b0c109300256302174017634b352a2114131103402da0281a3281bb3920120d35a8528584767240a434000046400008a2a7110023214a42c23b3920723453822004e400021200008ce8696521611d9c900448ad8e08e182d8e08e17ad8e08e172d8e08e152d8e08e14ad8e08e142d8e08e15b0c11c255b1c11c245b1c11c3108e4c69a6a544228261c13221a01376725940641a01c3c23b392ca0721b08e000129d681465e1e11d9c96500446c2380004a400009480000948a7088012906965e1e11d9c96500c4d21130000a4e8a70880129d6b85bd2cbc3c23b392ca028a11538d100292a7022005240000252a702200524a7022005254722de965e2a1e19ddd98d8955351500f8e8d4cca8a49888846852e1d14cc083c8012bc001a00420802b000d0a66041d400ac00680107a00e9c00da6051c80a45c01a000ca201214a00ca20100061b802b806b1b800395805581400186a008225062b17ee0c350074e03463b00072900ca0a236068c76000e4e010000f8c050a0a00f8c04d83410a0280453019854c14a660448c35f0600025c3ca634300095836284440a0114406202008c40962c08328014fc6be0c0004a84000095098d0c0025208000129046522205008cc4040117812c581063002f54a6be03000144557c9800094eac68180053164830009382139402009cecdef2ab529be1b00014994f0000292f9b00012994f000029329b1b860014964c30009484c01004e653c0000a4ca342f2a89d3e6c0004a653c0000a4ca6c6e1800525930c00252130040139422f2aaa0969f018000a4ebe6c0004a5930c00252094f0000292c8bcaaa625baf930001291920c002521aff5523a698d0c0025434a2a4440a0119880802230258b020ae007cba8ddd00b552fa6e8059791d1b24000252011d512f2249bb2400025201af6a25e4594e980000ace80001291ba22e85ed44bc8d3a145039451a0000094eacad40062b0090e96534d000004a400004d10000132142802804d16a003247714b284a74c00005677448200094e821b2ee296519d000004a556a00324e9651609377448200094e8235c52ca2c32d042802804f1d5a800c93a5945724ddd120800253a08d714b28aeca920000149120800252000014921400a01490da19d75714b2914ae63ba2410004a5a15a9652295d5a935f06000253a088814023310100464b16040dc00e948a5a246d28315c5784007bc09149943400011610f860002220be180008a82f82158500888300800f681269726d1a0000890800004640001194280a0119784007ac096a65c989340001190f86000232f86000232f821585008cc02003d204b532e4c481f042b0a01194280a01194282803e58d0180056750a50064b541532e4c483e180008c80002320001f2000c96a1400500acb4aa65d28999d0653c2003e561c9b4341f0c000448500800f959787262468f8600023200008cb1a0c00273a06a65e1c999340f0800fd06b9936868201001f2459773262468201001f27d7226d0dd024c391312374064988772266468000129634300094812aa621dc89a93653c0000a4e831a0600149d42940192d50bcbaaa9887722611680001fc200033701088794340000fa100019a8085243da34d435e1001f24ca3921e24d000004d107c0c0004e601001f24ad1c90f12000004e43400004e5e1001f24a3921e2740d128e4a1c7993407c0c0004e44a392871e65a31d80038501332a81a010b90a533022432a83694c68c00226098a200201098010043c127433d32921a00008b098d18004441000044410950010084c0080212d310cf4cac8d1a374aa66219e9969344c40004e58d03000a4ea60040273300401394fbab5a998867a65114c40004e58d03000a480000525b300201399802009cbe8dc5ad4cc423d08e86446001190d7e9884817a64698d1800471d4400402130020084b43c23d121ba02cc43c23d3236500004a401daa2621e11ea93465037a50d00001196b5001888090e51eb46800008c8000094eb50019274d28f449b29e00005277488800232045a6947a2529e0000524000029200001492220008c9a173e9a51e99dd080080426004010957a5ad0d394a2b1001838090c9941a00004284c6980040c16a00305012213286800010610000424958800c0c04e549b46800010931a6001098458dcc00252d400649d2ca93126ca309b1be600149849400029329c22c6f9800527758d30008480004240d2ca9312a04000526518518df3000a4c28a000149650c002120bf1e9654999d0000212350019272a944c48dd634c00213a05689b41a84000424640c002120b61205689990d420002123206001091b6621205689a91a0d4006498d2c9b41a68285844b266434021e5068693212087890d0d000046525e12087991a0000232c6830009ce9a1512f09043d49a1340004675930600139260080272cd7167512f09043c22d0d400614089a92a034514d40060c095a1958925903483148f539ac5ff707982a3148f439ac5ff7079824777668656249e41a4a906291d07b58bffb846852a418a47c1cd62ffee11a121405008d0a941ddd9a195892790d2512a418a47422d62ffee116104440a0116113a622a11e965552504c46800012912a418a47422d62ffee11909520c523e0e6b16ffb84a48881402326aaa9988a847a5955494171342480004a7424a418a47c1cd62dff7094a5483148f839ac58ffb85267af2aaa6622a11e9655525064413400025329e000052426a418a47c1cd62dff7094ca69520c523e0e6b17bfee14993e85e5554cc45423d2caaa4a0d8e89520c523a116b17ff708c822205008c9a2a11e965552504446b4072847a595549411e110d0000232e7b000232029892847a595549411e511a08b2aeaa9283481a10a05008108941d9d5655d552504441a01100500848faeceab2aeaa9282221ba011005008495d9d5655d552504446800004a75ba223b3aacabaaa4a0889a01c9d9d5655d55250478c41ba00413d3b3aacabaaa4a08f3886a705b803550500064a02089418aa5fb832501d38069b0006a60211701a6c001a880b214b81a162bc294cc0891835cf6000468694628800804260040109049d86b9ec0008b0800022c200004441350010084c0080212d8d0000094b9e3000278ead187340000252e78c0009c800009ce800004e41b45119180002b3a00008c8d00000a49058f69ba0000129d02c8a6b4550010084c0080212d0ca1a00004674d1861946e8090d03a1a01c22869a68e331290848d0000094b9e60004a400002521a9a2989484a4d65022bdd0401fa09109941a00010210e7e0004385e0401f6091619d89890d00008620000213af741007ca4bc33b1332340002121cfc00084c22e7f800129781007ca4bc33b133268422e7f80012900002520001f3ad609786762665a34f741007ca3bbb13120d0e7e000424f0200f9486777626643473f000212000109d032f0ceeec4d48d0781007c9d1d99098906e81c3bb3213321a02761ed06809b04ec3c486834953104ec3cc8d0680001292a7a59882761ee4d0628a6604485650354a01ad5b41ba8000083092e01ad5890d00004511a000109396806b5664686e8cb4035ab32680e01ddad5990dd035e0801f272d00eed6ad48d341e0801f24c6b6356241a0000424d1e0801f290ed6c6acc868d222b13681a0000f9d02eeac4c4834840007ca020010905b02eeac4cc868049500d0098aaa092480d0302aa82492068d271555049641a0801004253a09c555412690d11290c88298b9f7084813104e2aaa093c8d06a0040109b4f433104e2aaa092626a6f444a434a0a62fcfb84e5392225219f05317e7dc273a44a43220a62e7dc21235543312f0f0d04e2d6d0c4aea09a9290827c746c66341b109875f03c1c00a8ebe078380149d7c0f0700283af81e0e004eb607838012ad81130746c5244261bc8034a66041b8027b000690e5e0781801380068892b820cc0144c006810e5e077f80129f01dfe0044b0034a40a2998105e009c01ac4006270090c500627008892b820b401780680439781df2004a7c077c801d380d629066a4856ee0f9c050c2200f9c058d41949215bb83e701224ae0899c14a660448c0d8850c520cf490addc1f28090f2200f94048f2b8209c012bd8104e00af60d000083c08b7240041e049835526008c202341ac429242cddc2308091e57041280257b0209401d0ca1a4b4a0000022f80b1a83292428ddc22f80af4328d0000258c23800049848456ed20024c22300008ba03163506524859bb845d0133d554c31268000129000024422dc240048840000116c058d419492146ee116c05af2eeaaa61a900001298470000962422b7690012c42300008b203163506524859bb8459019b67e75dd554c373aa8b7090012440d310da3611c000252422b76900129035554cc43326a8a046000114c062c6a0ca490b37708a602bf8d0000246080366800012909423000089e03163506524859bb844f016d2a500002b3a000014c56e480084aaa6809002b286b0ca490a03770ace98d4194921406ee159132f400002925340480159435865248501bb85674c6a0ca490a03770ac82a4500000292a6809002b286b0ca490a03770ace98d4194921406ee159099976515bb480094aaa6812005250d619492140ddc293ae98d419492140ddc29227a4d49c00012994e115bbd20029329c22b539bed8014994e115a1ae61949217dfdc29329c22b77a400526538456ef4800a4a538456c6b90652485f7f70a4893e867c993b3800025329c22b77a400526538456a737db0029329c22b435cc329242fbfb852529c22b77a40052529c22b635c8329242fbfb852426a793d6894e115a9cdf6c00a4ca708ad0d730ca490befee14994e115bbd20029294e115b1ae41949217dfdc29217a924f5a2a069851a0000252b72400424a6824009ca1ac329242837709ce8214c29ac520cd490a1bb84a50c0440252c6a0ca490a1bb84a5a14c49e8d8456c539066a485dfdc25308ad0e66b201298456c6b90652485dfdc2528456ed200252255524c49b2694d02400a4a1ac32924281bb852758a41a49214377094b1a832924281bb85251204402524e5cd24bc9c33bf22538456a737db0029329c22b435cc329242fbfb8526538456ef4800a4c22b629c834d242efee12994e115b1ae41949217dfdc29308ad0e9eb2012925742e6925e4e19dc474314833d242b7707d4090f2200fa81360d185022158d419492146ee118815ec34000110811c50000045e058d419492146ee11781d8d000047c11940b52a69380004654d02400a2286b0ca490a06ee14455047b9a9d1380004654d02400a4a1ac32924281bb85240000292635065248503770a48a3dcd4ee807b9b5a9248c8c000159d00002520000273ba042d1b9b5a9674629066a48506ee13c50c022013c58d419492141bb84f16a154b369a14d02400a4a1ac32924281bb852758a41a692141bb84e513022013911adaa59890534090029286b0ca490a06ee14900000a4b14834d242837709cb1a832924281bb8525130220139368db54b333a0d6200327754aa598fc93400000272a6824009cb10019200002720000272adea598fd968058351a94000232a6824009ca1ac329242837709ce82353c1e9a94000232a6824009ca1ac329242837709c800009c98d419492141bb84e46bda783246b14833524280ddc2b286004402b2c6a0ca490a03770acb42d0bda783675ad9aa60900272d0d999492141bb84e4a5d0bda79383a7402c3286a9a12004a50d61949214377094b41161946a9a12004a50d61949214377094800009498d419492143770948b550da68554d02400a4a1ac32924281bb8527410af2aa189000000a4a9a0480149435865248503770a480000524c6a0ca490a06ee14914579550c4e8a6812005250d619492140ddc293a635065248503770a48579550cccc829a02400aca1ac32924280ddc2b3aaa012005250da19492140ddc2922364de55433352c8a0cf810addc1f2635067c0856ee0f918a419f0215bb83e589419f0215bb83e50faeeae6c53486add2001e7021c290c5006740950c08860103ca06a8a087b1c019b02baeee2d63cc834000206096e4800818210f638033206bbb8b58f321a0959694d58989777716b1ee468534240094a9a12004a56a7346c0094800012929a12004a50e8d4d000004a400009480001295b8480094800004a42e28f414d0900252a684801295a9cd1b0025200004a4534240094ccb228f7429a12004a74534240094adb2a8d0b7090012968161468004c51a3416a8d334d0577506865d3561dd43429a24008c8000224229a24008cadcbc93b9234000023200008ce800008c8a697927764d0a689002331929b890027200008c8a68900232ad69a5e49de906ea9a24008c80002321672ed69a5e49df9d0d03bac686829a24008c8a5e49dd6191bca027ea068088e8e27e4834348e8e27e4869ba0001e420a6e8e27e48d000009480001290000fc54d09002520e9dd1c4fd934844c000293a0000253a146e69dd1c4fe9108980005240000292000025200001495340900292286e69dd1c4fe9d03663fd034d0a5ddc598fd90680001095349002120c3c23bb8b31ff21a0810004275172f290f08eee2cc7e62343331ed00680872f0394c0094f80e53003a52d20cc79900d560a02baaa5a4198f72037a1404715c10040257302008057589755d552d20cc78c40d0000fd812daa001fb0204715c11f8095cc08fc06bbb8b12eabaaa5a4198f3883472a8be2a42ac43c33bb8b12eabaaa5a4198f588684198921426e11a15a1a6624851db84685066248509b84741000044c14198921426e1138173c68000022c200008882b68a0022c200008d820000894086681066248509b8465686998921476e1194198921426e119040001194198921426e1192c16d01400565066248509b845c1d000045c10c1f00c0005675a04157af5a44200119dd7b5941dd1ae82b28681066248509b84640001145066248509b846415a5651a020cc490a13708c8000232833124284dc22e0a565342da28008e3aa8a1294341686998921476e1145066248509b84514198921426e113052528d0b6828009ce84a5340833124284dc232928ff4346894904a3f6468d168d54340000232b68a002322949035246816d0500139d129206a49a3e03000149d6b57a5240d490f80c000524000029200000a496d02800a4800005269b2a5240d59d06502050d05400008c9688146800001295b42800948000119220534000008c92d1068d02210008caead1069a16d14004674251068685a9ac3207a8119530c80aa0464c94825103234f8180009ceb45c92904a2064d015a140d71430a0468506c20002134a22822c342b4121b0800084800022c200008f09066248509b8458459890868568a468000109020cc490a04dc273ab9534b31210d0ad022680001096820cc490a04dc27200002732ea1753a600002b3a00000524000213ba0859b750a4eeb5b5b64a5d42ba12d058584d0d0000424c0590b09a3448582d0d000042402dc2c168d011d941a000084ee82143bb686800021200008c80002324198921426e1190a624e1dd991a6b410ea692624e1ddb9340000139000009c90662485026e1390eeea692624e1dd8446b6cc08004e5cccc490a04dc27252e75dd4d24c49c3bb18ee834916541a000109000004250662485137084c8759d0dd6d3119312f0eb2c8d847000094b42380004a4c42cc4bc3acb26e928b0bd406906624854dc1d2b434cc490bdb83a40003b12a68635d2f640d0000e90001c8adb4003a40eeead0c6ba5fc8344198921537074ad0d331242f6e0e90000e9180777568635d2f110d02517e80d02ed0c6ba945f481a05a18d7528be906809211a18d7528bf90d02423431aea517f234028468635d4a2fe4d7ce200029319bdd2820cc490bfa6e14994dee8c10662485fd370a4b4d0345cc23431aea517889f35b62a0029319bdd282d0d331242ffdb8526537ba305a1a662485ffb70a496d02800a48b6814005240b3937308d0c6ba945e63a53e03e780396029b0d0cd0006af80a53e03e6802008c90059191068632001a1380a34565246441a19c800d0970034000a23004e00d00602cc0356da001dc80f20a46056080a1f0051701ab6d000edc0400076e020001c8402848600e42016080a1d006e068b694004060461400153d0a706f8a5c0a002010228d062037d805df0d0000474173d80011d04b8140043c123060037c805f1a39e3000262088a212030088f008000223c0200010b810cd356a8ca0e58014c5ab54a3072c00a6273c3000288aab68140053142430071700ea128a0252401486356a8ca084b97805116ad528c10972f00a2273d090c300a4a1200601495b50902b00a2200038a8050900300a2212404ca071974d5aa328212e5e01496ad528c10972f00a496d4240ac02920003a50900300a4824809978b1ab519300005274d54b8c318011908fd5b19180002b3b1a30000524500800293b44001d24c649feeb42121803a5a4a280990cfc93f27437400074b438ac9feb400004585514b8c25801161d6a2af29a00002320000272297184b00232000027284803009c800004e56eab97896800008e2297184b0023888eebda6804e00011449aeab9dd799004e000119535d573baf3317c2c0072a02f81800e5404b81400424443ac686a9ebb001c980a9cbb001c980867aa0d16da001c880f288706fc7a4868a82ec0071e02d82972c008d0b60a5a132f008d091d312b06fc7b48dd45b680071a0200008b0a1203008b087312b06fc7b49b38000134633c000134454176003a5b052e58011216c14b4265e0112116e2ba62560df8f444029cbb001d2b75000e9d42400601596ebcf3ae2ba62560df8f4c74360a5cb00232d829684cbc02325a69895837e3de4d68e78600052748480c023200008c80004245dd7534c4ac1bf1e98b454176003a42741bf2b9eb21a2a0bb001d3a341bf2b9eb23632c000139d16da001d239895573d12a4dd1a848600e9341c6f2e262555cf4484400001490000014973c3000292848600e900000292141bcb89895573d1211d09410ad0a42c1a0000218ada50010f056d424ac021e0ada5001058111e1a0000411000043414240c021a0800041204b1a0000212b694004256d424ac0212b6940040e04aa6934d122a120601090496541a16d28008382b6a125601070496543452b511654688456dca0024c308ada84e5601261422b6e500129955953550000048850900c0244200002531655480000a4ca98000149108adb94004b18456d4272b009628456dca00253399d78b24e88456dca0025308ada84e56012925dacea548456db940056776115b509cac025284806012973c1800159d5b5092b0084a121803a50903008482467ddac93a0902b3a346908adb94004a65205674dd00000272422b6e500129902b3a1ae7830002b2b6a1256010942430074a120601096890cf815927412ada50010a121a028340000862142c1a0121a0000213ab694004084a564e160d0291a01af52b270b06ac81c8d1a4b281a0d0d4485835940643408f541a35211ea8686c14b96004516c14b4265e011451a7aa253c0000a4e800004650901804648f54d026ab9ee86e829895573d6469615090c01cb02c10149c035344b4068214000a915e5034f4000ff04519ec406cbb2f2835c53d0003f4120f6003672f2868ca21203008c80002320bca37448400094ea361e717b4d000013984580004e448400094800009c800001397bd9c5e25b088c0002b3b3400013901ad7d0bd9c5e6744840009486a49c5e24d847000094e9a21e3611c00025200004a400002528480601291d329a690900300a4e8ae29b5b29e000052761130000a4e88480601290251404ca45c53331294d09c0300a4a1200601498450930300a4a1200601490000094812404ca0e35c533333a08480c0233a0eebda1a1a04d2f16eebcc8fc1607470395802f3a381cac0171d1c0e5600b4e8e072b005090c01cc2b3a381cac01128a025e80461dbd9d79347f90dd48bca9a0680003e5a111d9bd795190680003e40001094240c0212243c33b37af2a721a8483007ce8da17950903461d3c0e4200b61426a5e80d2daa001e10210a4674d4b240d2da5001090645000548756f674d4ba41a2e05001070451a0c406b202fd0efceadece9a96221b17c16003ec117028008282460c006ae03a625e1df9d5bd9d352d446b56a9461cb00272d5aa32872c009cb56a944a2809520158a99897877e756f674d4b7135ab54a30e5801396ad5194396004e40000268800004e56d0500139000009b08945013216753312f0efceadece9a97226ad528c0e5801596ad51940e5801596ad538c396004e4d9880009cada02800accc10004e5aa3e359d4cc4bc3bf3ab7b3a6a5d8e80054cc4bc3bf3ab8b7b3a6a5c89ad5aa51839600525ab5465072c00a48d34bf6753312f0efceae2dece9a97626ad528c1cb00292d5aa32839600524000005256d02800a48000014951ecea6625e1df9d5c5bd9d352ec74002a6625e1df9d5bd9d352cb244d356a9460e5801496ad51941cb0029317c16003e7756f5000f90b76753312efcea5822356a9460e5801496ad51941cb0029317c16003e4000029200001495b40a00292b7a8007c8a3b3a998977e752c11d53d6b001f882753dd06b56d5000f910a0dd4f490dd360a5cb00232a82d6003e445979583753da46a8a0005484d50347a0007c9467b101b28ade9ba0d1e8001f241ec006cd876f4d243494328d84876f4d24680001298470000948000024420000094ca7876f4d64dd844c000293b2800025206b75cd3c3b7a6d200000a4ca708f800052653c0000a4ce0000948129e0000525afa1734f0ede9bce80d92d0ede9ac8d00e1dbd993591a84580004e74343453c3b7b326d2686a89ba06e87476544d241a0c49406a94b1484cebc24481a00007b096d5000f90486e8cebc24c8340001e426a0001ee0942ba33af09521a00007e27c16dd4004656d5000f504a5e4e15d19d784844680d6a1534bc9c2ba33af09189a00007c96d5000f928574675e3f12e4346933af2c89320685b54003e49d19d79644a90686a1c2ba33af2c89721ba0f82dba8008ca242ba33af2c897236500004a4680001197530ae8cebcb224226ce00009480001291193e0b6fa8009c9f05b7500119775530ae8cebcb224629ca347c16dfd4005663350000566748c9f05b7f500159d8c9f05b7d4004e400004e56d5000f90000f96870cebaa98574675e591251d04cebc7a24c81a084e8ceb0967a25c8374111d19d612cf44b90d8c00023234a5dd19d612cf44844684c54034435431d01a1d59950c49034c50dd99950c5906c20002020ba1800101044858376665431e43410900c025434a256160dd99950c4446a0f7456d329f6204c85d028001321845cf5b4ca7d8813212568251404ca44e4ac2c1bb332a18989a83dd15b4c84a9f7a04e5d0424a1804e61173d6d3212a7de813942401804e484803009c824809940d9ce4ac2c1bb332a18a8907ba2b6994fb10272e8140009cc22e7ada653ec409c800009c800004e4d128a02642ce7256160dd99950c544f88a0002b2e8c1eb69943ec40acec1ee9ada653ec409c9d3280013926040027276b39c958583766654312c71d0344a280991392b0b06ecccc6a862a248e8e075a0189d1c0eb40303a381d6805e74703ad00b8e8e075a0169d1c0eb402c3a381d6805674703ad00a8e8e075a011d0c0eb402945013f0270a8e82663e27c8d11d9d19950c6906b46b04054a1bb3a332a18d21a1874f03c83b3a332a2598f21a228a00348c51400d18a28034026238a1201a0251404ca428a6238a32034049013282c6a2988e29481a0091c98d45311c5390680c5128a02643931a8a6238a721a00000444112404c8907263514c4714111a00d551483931a8a6238a189a8bdd2425b0c0292e8920005251939e84b618052746b05c51483931a8a6238a28917ba4b6212db601497456c25800a4a3273d6c425b6c0292b600c005242d8030014958e4e3dc51483931a8a6238a48ebe52000272e945e84ec3009ce81d28a41c98d4945311c5144d7ca40004e5d28bd09d86013900001398c9cf42761804e412ee8a41c98d4945311c51c5f224000565d28bd093618056763273d093618056743e72000272e94de84ec3009c94d9d777553453120c6aea4a298966a66564e362890eba29000273a09534531210ec6aea4a298966a66564e3628509a029531aba8a6259a999615938d8a58868e7a126180491546ac1312ac6aea298966a6658564e3629e23473d6c424db0094ad80c004a42d80c004a566a69262558d5d45312cd4ccb0ac9c6c50613405b0180094accc4ab331aba8a6259a999615938d8a042340098956357514c4b3d35332c2b271b1408469a1c2a69262558d5d45312cf4d4ccb0ac9c6c50a13740e8c6aea4a298966a6658564e3629a21a00008cb9e84b0c023208c6aea4a298966a6658564e3629a2377744500011462f425860114474635752514c4b35332c2b271b14d1375cf42461804e4450001198bd096180464954c6aea4a298966a6658564e3629e2680e1d8d5d4945312cd4ccb0ac9c6c53c434439b81ef013000d0b600342cc00d04780341e01a0d053c06add2001f3024c2859540d5b920021a09a282e4deca48345c12002160a453f42c03937b2d21b17c26003da045c12002120800011705a1601c9bd9691ae5aa51874c009e2e5aa32874c009e317c26003e7563418004f87956f9000f91761601c9bd96935cb54a30e9801345cb54650e98013462f84c007c800009a2c6830009d0800009d0adc1200268adf2001f22c2c03937b2d21cb546503a600565cb54a303a600564000111056e024005658d01800567754b8c2980111040cd8580726f65e7632c00013c758be13001f2c6830009ceadf2001f25858077726f65e4d464c000149d18d03000a4ee810b00eee4decbc8468c00014935400800a4b2806001496b3e1c2c03bb937b288eeeb600008480007cea465e1601ddc9bd9444d72d51943a6004e5cb54a30e9801398be13001f2b7048009ceadf2001f25858075726f65e4d396a8ca0e98014972d528c1d30029200008cadc0900149d6a971853002320858075726f65e5cb5469074c00a4817404800a4d00800293480004649eea6201ddd5bf98c0c0073c09d03001cf022e09001093403ebbb7b2d21aa7ae6003d410a59800e6811776f3f241acbca5ba4003cc118e0dddbcfd90d7414ba600465d052e9801197418d52ef801192a0b9800f1048d9683776f3fa46e800023200008cb1a30008c96e9000fe11cb41bbb79fd26ce00004e633c0001397414ba600465d052e9801197418d52ef801192a0b9800f925ccb41bbb79ff207414ba600464000119d53d73001f2b7c8007c8c79d87732d06eede7e63bac68c002325ba4003e4e0dbcfc90d3a0a5d300232e831aa5df0023254173001f23e4b41b79fb2374b748007c8e0dddbda0fe90d6800023253d73001f218e5a0dddbda0ff91a68453d50340000f95294f541a0001061030c7ba1a1a1748431e92340000094a513001d2d5553210c7b49a4a26003a431a0600149d02f2aaa64218f7901a3280600149dd67bcaaa990863de758d3000863a858cf741ad840007cb20600109d3241b19e921a00004658d180046610001f2c8180042400011949883633d64680db1a69e920d1a387634d3d643400c9406b283232b09912068000790b1ac001e42119584c8906be180008a2ab1ac001f886b54332b099321af831bb0008cb1a30008c80007c831a30008cb1ca4332b09952340003e40838675656132a43423432b0993206e86bd3432b099320dd000084800004254241bbb9b433b0ad2ba5a3a0a01b1a9911910b0605b421ba000109029492848377736867615a574b4741403635322322160c0b884698f81b0e004a486c60584c302f900024f81b0a00507c0d8500263e06c280129f01e5910d8c0b0986058880068dc02b74028bc000d0071a8010076d801ed015e000d0076c801217035fc00e9c00357c054c03b5c009e600340052e80274300a5d005300ed5003300354bc0060a8022a028038b400e9c01a299800c130056815900e2b0027b8068a6600304401000355804e80c0355805900e29003701ad760007a40a428105641548029540122053bc0d6b94bd800f38152c6003ce040001ff02a58c007ae02a59d03601eb80ad00529802a58c0078f009260d6bb0003ca040003ca040001fd020001ea809d00601ea80a9005288020001e3402786b5ca5ec0078c0a963001e3020000fd8152c6003d30152ce81b00f4c05680293c0152c6003c5804f1a1aa963001e1020001e102e568401a8403629cf34000004d16b94bd800f96bb0003e4d7060009d0b5c74061809d0b8200d3e016b830004e41225c28000004e54b1800f90000f9000009b09d0006026c2d08034e80400004dc199fa0094e80030132168401b2368534035c1800278b5c74061809e2e080364770d1a0052c6003e40003e4e8000c056740112170d1b09140002b2f9460a59e3002b3a06bf5c340b93a0d7060009cea963001f20001f2002241594d02aa58c007c80007c9a1006c956ab68000001496b94bd800f96bb0003e4e080364e599975aacce802aab5a158921228000565f28c14b3c6005676327c14b3c6005640000292740601b2a59d03601f27401807c9d0c02a498ad6856275183e4a5bc600525f128000a4c64f8296f180149d015ad0c4accb403476a0a680000009c9d000602723b950d001d000180aceb4200d06012b950dd14b1800f88152ce81b00f8811d16140d00003de04e80300f7815200a937458d0688a2963001ed02a59d03601ed0238274582434000011e168792704e8b0c8d0000046400004a4e80060252253c9c13a2c52680e800180a63ab4200d91dcd3c9c13a2c72000e8000c056740112197734f2704e8b02329b00002b3ba02960300272f797734f2704e8b02e63a0002e69e4e09d1615445b29b00002b2000009494b1800f90000f914381734f2704e8b0aa63a052de3401f242c13a332c321a0400803e47e9782746658a468914e80300f90548028540134150342963001ee0a96740d807b82b401426009b9a0e8340f0200f912c1b9a0921a0781007caa2f70141e00acbc1b9a0b2375029701a00f9e546d44bc1b9a0d26800009a319600009a2052e03401f2000027425bba897837341e4035c06000ace9d01806ca96740d807c9d00601f274300a9dd40e75dd44bc1b9a088e805a9a897837341e4d035c0c00149d3a0300d952ce81b00f93a00c03e4e860152aea0ddd4d44bc1b9a08880d71d00c301493a000602920006ca963001f20001f2002a4e800180a49d000301493962ddd4d44bc1b9a098e81c638701b2d31c380d93c1e830301393c14b7a0c6c04e74ddd4d44bc1b9a08c989738380afe015ca0e02bf805718380afe015be0e02bf8045a20e02bf8054b80d007ca60df0889340003640057d00b42a8c87015f40246aa06b5cc0010d07453a0300d3c04e86015ec020001f290a597135d06b5cc0010b0400021609d018069a02229d0c02a40003e40002122fee26a486c23800048849774ca00008f0ad0054a963001f302d51efee26ac8d8470000948000129000025200004a5ae18002520000244200008d0ad0054a963001f1025491efee26b49a090800129d9100012984b000094800009cea6f6d491efee26bc813100025329e0000526640004a613c0002533800013994f000029294685b5247bfb89a88ee8000023251f06fee26b48d000002288c7bfb8a0b2340689a923dfdc506935f052ce8c6c04675ae300046754b1800f90000f9001121fdc4f890d06c4c001191511800f98a000232f8a96746360232268a7f713e646836260008c8a88c007cc50001197c54b3a31b01194a38089d5514fee27d49b29e00005274f8296740c6c05275f052ce818d80a4e868401b2e55514fee27d4a536bb1800292d703000524f835ca59d03db01496b81800292f835ca59d03db01496b818002921c1006cb4f2eaa29fdc4fb9d3a0300d91d0c02a40003e745c55741bbbad2d0055d00a963001f2e4fee2aa486800023200008ce80002320000464b40152a58c007ca937f715564684a320004a76280008cc6000119dd4b5249bfb8aad26848400094c65800027324000466500008cc65800027319600009ca2f4926fee2ab4b42519000252000027314000466300008c800009c800009c9b42924dfdc5579d718e1c06cb4c70e0365663b80a917119d068111a81a012b991e8340a83dc054ac3b991921a35c3000491d68cbc3b991b237436430004a52020025286a097877323a4d6c070401b2272f0ee6aa4748d0e51d9a97e81a00001f427401807d09ba1a97920d03a00301121255200a8201506e86a5ec86801e201808c934941ba1a97d23400f100c0465528b80a7a01d552506e86a5fc9a01a74000c0525a1006cb9554941ba1a97f2d00a31dc0539008837435342fa4340cfcd4bc9034349d0fcd4bd90680800404249609d0fcd4be90d010008084aa307015366209d0fcd4bf91a1a0d080364eaa66209d0fcd4bc44d14cc0064e03700d00828f701a000077c0bc2ae06b8ba287ba0403da04e147b83400020a0b9f80010b043c0403d605cfc00081408fb0d000081820001090432bdd0201e902000101812e34000212e7e00041c1108b9fe0004885e0201e702e7e000424b4ea68422e7f80012900002520001f3ad575434ea0845cff00025200004a40003e40000292a580600524000014900000a480000526834eba108b9fe0004a400009480007cacc770152a31dc054869c675a0780807cb9f80010956251ba011b50c5a6800009cc65800027200b777550c4c800007ca9600c00ace9ba39d777550c54e83dd0201f3aaeea0d0780807cb9f80010957750dd0155dd4686bb0003c4156750683c0403e5cfc000848ab3a86835d0c100f96c1dc001094733a8dd0780807cb9f8001092d4b3e9b380001398cf00004e41ae860807cb60ee0008496a59f5ba3dd0201f2abea0d0000e907321b0770e042497d4348c000e911321b0770e04250d2f20be48d6501eaaa81a0001e4234aeeecaa4834000212345ddd95490d14b0300253a1978f777655a46b528001d22a406004a74fd432f1eeeecabc9a1cd31e1c0748b3aae81a11d9c19d559069a151ddc19d595690d0980d012606852a60d052c18011c75030d00a883002320962946805441801190b5515a680097a8681bab1245fa34296180102125017d41a02a01801090490cf4be48680a8060042424c433d2fb23435baa153310cf4bf49a00af97e834009c3412f97b21a00a8c1c054b9886825f2fa469a01cd4cc43412f97f268000027203990d7b870e04e46daa6621a097cbc45a07321af70e1c09c9bb31936d53310d04be5e63ad855a00a1c047864a00d00033204e81806640ad0054a26a523993201a3a018071c09c2b5a59564d4a47321101a3453b818071408f5a19569655935291cc9440d00001f609d00601f609dc0c03a55a19569655935291cc9441a1d00601f21d0300c90001d274300a965a54168655a59564d4a4732510d00003e4000649d00c03a400549d001808c9d001808b09d47b432ad2cab26a52399388d0e80300f90e8180648000e93a18054e800023200008c8d0c7b432ad2cab26a52399489a00007c8000c93a018074800a900001393a00301193a00301191b2a18f68655a59564d4a4732b14e51a1d1e0180acc66a0000acce9191d1e0180ace8074006023200008c831aca863da19569655935291ccb4743a00c03e43a0601922d0cab4b2ac9a948e6432e21a01a72d0cab4b2ac9a948e642ee21a006d20d0cab4b2ac9a948e642f223403748430b926ca78000149d00d0000464c8430b92d7c06000293ad6340c002923539210c462eca537c3600029329e000052529e0000526536370c00292253c0000a4a5642188c5d9d0740300e919c80701d24c6a068740c0324000749d0c02a411777163241a1d0300c90001d274300a905fdddc58d90d00ee0601d271efeeee2c748d001a280d0024655d34240d0025655d34241a06a21d9574d190d0000648000119d808f87655d34a46e800032400008c8000129155431f0ecaba68226e8043b2ae9a11d21b1800046410b210ecaba6847c8d001525990e02a48fd401a2d00549a6a51f9201a3a180548514d4a3f2406839b2b126a51fd206e83777565624d4a3f1106c100021307e000425a74300a90611ddd595893528fcc436162800dac1426459a0069700174808b8079e0134403c322c6401a5c005ce022e01e6806201e19163201a01051da01e1916320340000ef817853403c322c640d71468af740807b409c28f5ddcd00f0c8b3906800041410e7e00042c1780807ac0b9f800102811f433bb9a01e19160886800040c100001090595ee8100f481000080c0965e19ddcd00f0c8b0c46800042439f800107061173fc000910bc0403ce05cfc0008496aa9e5e19ddcd00f0c8b1c4d0845cff00025200004a740001f3aaeb069d4108b9fe0004a4000094800005258d03000a480003e40000292000014900000a4d069d7421173fc0009480001296340c00293a0001f21a719d681e0201f2e7e00042558946e8046d43169a000027319600009c802dddd5431320c680c002b3a0000f96e8e75ddd543153a0f740807ceabba8341e0201f2e7e0004255dd43740657751a14e8800f10559141a0f0100f973f0002122ac8a1a0a7422403e550762004251cc8a3741e0201f2e7e000424b52c9a6ce00004e633c000139053a11201f2a83b1002125a964d6e8f740807caafa8340002121ea8385c07487abea1a00001d2732150762e042497d468650f4d140d00001e43a5777334241a0001091a2eee6684868c68600129d0cbc7bbb99a5235a1920c0025321001d3a7ea1978f777334e4d0e518e2e03a4590d340d08e6e0c868c835a0c8e6e0c868c868235501a0243550342951ddccd4906863460011c7500eee66a4868191180046404b2f14eee66b48d032230008c816aa5e29ddccd793400619651104f0d4c844340dd689894865944413c3532511a31a60010212500beb282786a65c8341903000848091e97d6504f0d4c84434190300084811e97d6504f0d4c844686b7582a5e97d6504f0d4c8c4d0057d651104f0d4c8441a004e117d651104f0d4c8c435a01cc22faca2209e1a99188d000012901cc853dc62e04a469a117d651104f0d4c944d003553422faca2209e1a99289a0e6429ee31702526ec853422faca2209e1a9928e9e00683f80340300d0048a0a034012b432a812068394b432a8120d0d600101097e80686550643740000114600101061d00d0caa0c8d91000129946800094806ca980686550a4d0d0300d0caa1486868788180686550a468000004a46820601a1954393402d0caa046c835a020da195408e90d4500011907d988f8368655023111a42e069500411500069100fb40268887c449000d04e443e22c800d0f1b13910f88d2006854038202b682806c4e443e222200d4c287b8068000d88104296035d0006bc0a8ab76001af021500fb02b034f4000f304f80035a043e73506bd0003c410000d5816a6e6a1a7a0007c9f0006c9ac83f600114565e51cc91a1ac83f6001190000119000074882a25e51cd9343e000d92b9a4e8680039a4e8d0036a0734924d006a0734924211180005674b7012002b26888079140e6924e80000748816140d00dc16341a01c3c2382c321ad02ecbcac3c2382c723400004a56e12002520b532f2b0f08e0b02268215a80d0019d90ac903406ae0cec856c8340ae0cec856c868d70c00129d007067642b646820f7365f0004a41350b833b215d26820f7365f0004a46a17067642ba4f73592a7e001297b9ac94ff00094835c06000ace82a01e450b833b215d3a04696a01a1100f2569652c901a04c8c6b4b297481a09d1918d69652f90680a807930f08e8c8c6b4b296621ba0364bc943c23a3231ad2ca5b88d850474000d158003437800697028f001a0b05d1801a1b0a49803400019902b0b300d12a1801ca0a8a180d025c30038c10d57940d025c30038412af2837594294cb0cbda1a00008cbe180008cbe0c6ec0022420f8600022c2269791865e646800023200008cb1a30008e20000089096a65e46197a9340001197c30001197c18dd8004641f0c0004712dd54cbc8c32f7207c30001144000114412a00300567433aeaa65e4619784740f860002326686765e2422e78e00e9839e3803a439e1803a52e78e00e9439e3803a4ee0bc6a584748680889d406803293e81a07577706527641a0043bbb83293d21a54121dddc1949e91b21000253282800129068a88777706527e4d008770652764686864a387706527a4d0000013963418004e44bca387706527e5ada4c10004e5ad4ae7de51c3b8329388e8121da80680bab4b276480dd02b42d2c9db20682540c0109d2eeecd0b4b277c83402eeecd0b4b27656220dd1a71817776685a593b2b310d5410983804654e7c109e3804642a084c1c02328d97928781767468673b3a392b17d11a21e9d1c8bb200d007a74722ec80680345a513d3a3917e406802568675a513d3a39173103405777468675a513d3a39177103dca8f1002321a2643c33bba3433ad289e9d1c9a960bf88454c5f805cc14c5f805cbd4c5f805cb94c5f805c98b300b94316e0172762dc02e490ee8ceb4a2987a74726a5846362fe21a0c00d01ac01a02780681e035aec000f88188502c0d6bf0003de04049835afc000f68104c3611c00024424a2280007ac0c8a06152b1b08b5db0004b16b8600096200004b85aec000f4816b860009382d7254330049c11ae180024102674ca6c2380004910000248800012a10000f381000024a0a5403004941000004bc15734da845aed800252d70c00129000024c2d760007940b5c300048c16b92a1980246086b86000968335974dba4ad760007cb61170aa3400009480001294a806009480000252a9e174dd0000252d760007cb60ae29e1493d6dcd6460f4abf600949a5403004a4000025250cca785275cd6422f4abf60094b9ac8c1e957ec012935c950cc012214a806009109a506851ae6b2117fe001297359183ff000949ae180025200004a44a806009492689a34d735908bd2afd80252e6b2307a55fb004a4d725433004a52a0180252680001290b5a26824e6b2117fe001297359183ff000949ae180025200004a400000a4a5403004a431ed689a19d6c95aec000f904b5851ad80001296bb0003e741d3ac69b0898000527400009482b9a75825adb00000a4c60fe000f9d07359183ff00094c565dcd3ac33ade84d0b1a346bb0003e40d70f0ce8b2a42fc8d35aec000f903878674595217e4d844c000293a000027215d5cc3c33a2ca90b988d850c000293a1b0d9775730f0ce8b2a42ea3a085d40da51a99d85f41ae7b1be0010973d8d4abd802121cf637c0021306ec2fa1ba0001094a818021200002129d85f46ca000094c2580004a5cf637c00212e7b1a957b0042439ec6f8004253b0be9b28c26e7b1bfe00149849400029329c22e7b1bfe00149d73d8d4abd802129503004246941d85f528c26e7b1a957fb00526124a9418029329c22e7b1a957fb005252a00600a4b9ec6f80042400021212a00600a49271dd85c9d13b328b920d60e7b1be0010954ecca2e48685912800d23635222400d150f8e8d8d48a9006e88f8e8d8d48a900d6c001b2a6d001b235a59573e3a3635223101b0a0968001a28504b4001a1b1412d000d2e0518a096800d0582e81412d0034361490e8e4504990068000332056161d1c8a093201a2543003941514168e8e4504a901a04b860071822567605a3a391412110340970c00e104aeecec0b474722824620dd650a532bbb3b02d1d1c8a0918868000232f86000232f831bb00089083e180008b0899dd9d8168e8e45048c46800023200008cb1a30008e20000089096a69ddd9d8168e8e45049c4d0000465f0c000465f063760011907c300011c4b534eeecec0b474722824e2f860002288000228825400600ace8675e5d54d1cbc8c33bb02cc8e81f0c000464cd0ceeecc0b34845cf1c01d3073c70074873c30074a5cf1c01d2873c700749dddc18164d4b08c4434044b253a034019564a490340eae0cab252c834008770655929a434a8243b832ac94d236420004a65050002520d151470ee0cab2522268043bbb832ac94f234343243bbb832ac94f268000009cb1a0c00272243bbb832ac94f2d6d260800272d6a573e1dddc19564a4474090ed403405d5a3bd01ba05685a3b240d04a8180213a5d9a168ed906805d9a168ecae906e86b8c0bb342d1d95f21aa821307008ca9cf8213c7008c82a084c1c02331b252302ecd0b47656623443d5006803d500d00914cf7406802568533d240d015dda14cf5903dca8f1002321a26433bb4299e9a96088454c5f805cc14c5f805cbd4c5f805cb94c5f805c98b300b94316e0172762dc02e48a6987a6a584636221a01750034091e1c8b9200d0133c3917240340d68f0e45d901ad760007c40c428133ad1e1c8bd206b5f8001ef02024c1ad7e0007b408261b08e0001221251140003d60645030a958d845aed800258b5c30004b1000025c2d760007a40b5c300049c16b92a198024e08d70c001208133a7a6d3611c000248800012440000950800079c08000125052a018024a08000025e0ab9a7a62508b5db0004a5ae180025200004985aec000f2816b860009182d7254330048c10d70c0012d066b2e9e989d256bb0003e5b08b8551a00004a4000094a5403004a4000012950aa6e80001296bb0003e5b05710ba7adb9ac8c1e957ec012934a8060094800004a4a1990bbae6b2117a55fb004a5cd6460f4abf600949ae4a86600910a5403004884d283428d735908bff00094b9ac8c1ff8004a4d70c00129000025225403004a4934f44d049ae6b2117a55fb004a5cd6460f4abf600949ae4a8660094a5403004a4d000025216b4f44d0c9cd6422ffc00252e6b2307fe0012935c30004a4000094800001494a8060094863dad3d13453ad92b5d8001f2096b0a35b0000252d760007ce83585361130000a4e80001290572b1ad6d80000526307f0007ce839ac8c1ff8004a62b2ee5609d6f426858d1a35d8001f206b5251a6b5d8001f206a4a6c226000149d00001390ae54b46c286000149d0d86cbb95227412ca81b4a3533b3a2c920d73d8df00084b9ec6a55ec01090e7b1be00109838786767459a4374000212950300424000042543c33b3a2cd236500004a612c000252e7b1be0010973d8d4abd802121cf637c00212a1e19d9d1669365184dcf637fc00293092800052653845cf637fc00293ae7b1a957b004252a0600848d285d43c33b3a2cf29461373d8d4abfd8029309254a0c014994e1173d8d4abfd802929500300525cf637c0021200010909500300524938f750f0cece8b223a276746559641ac1cf637c00212aa1e19d9d1956790d0b2c27231413120b0731001a32c27231413120b073100348b09c8c504c482c1cc401ba2a24a39613918a09890583b88068001b2a5b001b2449472c27231413120b077101a3b0001a2f000375a015e000d27c0538006fb028f3001a002bc804e86015e4029801a1d0300c62016205380355814760c031780568155700d0003548054b600354804760c0316804000d5601b80d6bb0003fa07a154b1800fd40750531dacc603538040018ac021c0a8381ad71d18601fb027401807ec0a96740d807e6027401807e602641dacce0352804e8180629009d00601e140275835aec000fc810000fc8152c6003f1010000fc404c76b3180d991400189c020001e0c02386b5c7461807dc09d00601f702a59d03601f7809d00601f78099076b3380d9000045c13a060189402740180781008e34107335cce380fb40507339ace380fb4054b60034f804e80300fb4040003ed01329676b3b80d3e0112ac7341073296d733ee03eb0141cca5b9acfb80fac04000d3a0152ce81b00fac054b1800fac04c76b2380d3a012960300278a8adad7408399ae671c07ca0e67359c701f2a5b001b3a7401807c80007c994b3b59dc06c800004d11c9b6b524041ccd7338e03e507339ace380f90003654b018013900001393a00c03e40003e4c76b2380d90c9b6b5416741073296d733ee03e50141cca5b9acfb80f9404a59d03601f280a963001f2808a25ea680a5b001a5402a8652ced67701a540202f521250000a4be5181d0f03014900000a4c64f81d0f0301491073296d9b3ee03e452cf31b00f925f20bf761250000a22f9460743c0c05115403f2097ea1250000a4be5181d0f03014900000a4c64f81d0f030149014c825fbad7ac1d00601f20001f2e6b070192e2bb2fd688399ae671c07b2028399cd671c07b202a5b001a2c02194b3b59dc068b00b95648d43441cca5b5ccfb80f5c05073296e6b3ee03d70100034480431dac8e0344804a583002342a5251e4648d107335cce380f540507339ace380f54054b60034380494329676b3b80d0e01000022c234943251e4749a20e652dae67dc07ca0e652dcd67dc07c8001b2000027218ed64701b252c18011211b6b5a4a1928f23117c0e80c0c05675073296e6b3ee03d10141cce6b38e03d1016a001b27401807c80007cb9ac1c060700a0e67359c701f180b8f26d6924a01c15444083994b6b99f701f28399ae671c07cb9000d96b8e8c300f96bb0003e5ae60e032507335cce380f96a64dad249403b382a98e820e66b99c701f28399cd671c07c8001b2a5830023200008c863b591c06c8a4928070554123113441cca5b5ccfb80f941cca5b9acfb80f9028c0382a9791d21a0a5b001bd80928652ced67701bd80849c0382a9791f23441cca5b5ccfb80f941cca5b9acfb80f9000012901472700e0aa5e4622687c0e818180a4ea0e652dcd67dc07c87401807c80007cb9ac1c064b85b51c9c0382a97919883e0d71d03c301496b8180029283994b6b99f701f235c7461807cb5d8001f2d73070192d3976d472700e0aa5e46a3ba01f24e01c15504bc8c44680001297c0e86060252025549c0382aa09791989b29e00005275f03a1818094eb5f8001f21aaf2aa4e01c15504bc8d4529be0746c0c0525f03a0606029200004a5f03a06060292f835c740f0c0525b03a30c03e451de5549c0382aa09791a8ea96740d807e409d00601f902641dacce0367c53a060197809d00601e580b9606863b598c06c80007e822e2a0d5154b3a06c03ea04e80300fa81320ed66701b20001f609d0300cac04e80300f1c04bfb8e86841ccd7338e03e604a5b001b2809d00601f302329676b3b80d94044ab320fee248d083994b6b99f701f1020003654b3a06c03e20463b591c06c60252c0c00962a2a3907f7164d08399ae671c07c94b6003674e80300f9194b3b59dc06c80000948db51c83fb8d2083994b6b99f701f20003640000292a59d03601f231dac8e0364a581801291c8b6a3907f71e7420e652dae67dc07c8a59d03601f214641fdc4bd91a052d800d9d0ca59dacee036429241fdc4be935b010b4920fee2825fc9af580b7b4920fee2825e226dba8399cd671c07c80000465ae60e0325e742f69241fdc504bcc740d73d18601f2757f716324340801007c9ba5dfdc58d91ad8296c006c8652ced67701b2d58d4cbbfb8b1d26a0e66b99c701f252d800d3404329676b3b80d34054ab446a06a0e652dae67dc07c8000d2c0431dac8e034b012963001ec2a6e647a0d41ccd7338e03e4a5b001a480ea194b3b59dc06c80003c8541b991921a83994b6b99f701f20003640001190c76b2380d92963001f2a4a0dcc8d91a1a83994b6b99f701f28399ae671c07cb9000d96b98380c941ccd7338e03e50e924a0dcc8e93441ccd7338e03e452c6003e40003e408373554123a435073296d733ee03e4052552f23240d1073296d7b3ee03e452cef1b00f926ba2a9791b20d0a5b001bd03a8652ced67701b230ee8aa5e47486ea0e652dae67dc07c800008c81928f8774552f23111a920001291073296d933ee03e452cf21b00f92755524947c3ba2a9791a89a01c3ba2aa09791f21adb435cc1c064a14bc7c3ba2aa09791988d0c76b3180d91d4b623b00d9813149a281a41ccd7338e03c4141cce6b38e03c41000364940000f907034d06841ccd8338e03f850080084884001b2bcf4e068486841ccd8338e03e750080084884001b3a623de9c0d291a000012900006c8c76b2380d9215554cc47bd381a089a0000d48104e072684835a0d106e07268c8680001196b8c0011901211f06e07269c8d06884001b2f95543211f06e07268626c8a0691750340003dc16bb0003dc1017117d068a583002326298ed66301b23b111806c88071172434940a883002327e807117246800012c5f0600025881510600465a01c45c9340d70300052754b60036400008c8b17900e22ec80d72960d8014952c03002920006c94b060046450e45e40388bd3a0698807117646835c1800273aa5b001b20000464589880711764d06b94b0d8013952c06004e4000d92960c008c8a36b3100e22f481ae0c00139000013952d800d9d0000232064dacc40388bf3a00006c8298071341764340b18be81a6a96c006cb459716317241a296180109000364a586004245282716317643429618010900008498ed66301b23b111806c88482635a5649471a17510b6b1c0516025a18e028b013b060188ee4d4947221aa401acc043dc00ad98087b801533010f7002433010f7002760c0326a4a3a2110d5201ab31dc050e02a31dc050e0231f010f500270068002a44700d1863b80a9366034a1400152381af8000f1816bf0003c604618ee02a4f0680a31dc054a90054a95670d01663b80a95a00a92960c008b0a949c968d06a518ee02a54802a400008908d249c91268000004e4b31dc054ad005494b06004711b5a493926539468a5f83002b319a80002b33a464a5f83002b3a052c180119000046463e022401121936b4927254e8052c180119000046463e022401122924e490593400a25ea1a065005ea34000004a405197e8ae9d014000a4b60f7218638f8e05275a0d96d465e4b4e80a000525b07b90c31c7c70293af835c8618e3e3814904bcb6a32f648cdd0b4000a4c66d83dc8618f7e381498ce800029319be0d721863df8e052519d000052423b3eda8cbd9d741400094b60f721863be38129d0362097e8d741400094b60f721863be381290000252f835c8618ef8e04a412a904bc93653c0000a4ebe0d721863be38129dd6bf0003e46b85e552097b294dafca000a4b5e14001496c1ee430c77c70252d785000525cd83c780029200001497c0007c8d7850005252b2ef2a904be9d06c6a0681463b80a95200a932acbab8b1920d02cc770152b4015252c3002042a50904eae2c7486869463b80a95200a9000043130904eae2c748d00000252598ee02a56802a4a586004113470904eae2c7c9b28c26a5f86005261250000a4ca708a97e180149d052c30021200010918f808900448b6a384827571631168028bab8b197b20d065010906eae2c65fc8680000232024a0dd5c59d8d89595531250500bcb068611badd6835d24941bab8b3b1b12b2aa624a0a017960d1426800009c800004e400004e5af430c71638139000009c83bba49283757167636256554c4941402f2c1a384000013984a80004e612a000139849af430c7b63813942540002720b33aee924a0dd5c59d8d89595531250500bcb06921d6c0ee0dd5c59d8d895955312500bcb06bc435eb039883757167636256554c49402f2c1a0846a60037f050f30034002fd018c1498034000642028828ab00d00018f808001a780f4296034002f70100034d011c2ac0d5b06002120c8a0000ec81383416c0c004585940001f2004487d50d02e21800890821a29f746e81710c004641aaa29f4934d6b81800292344e540002733d795514fac894f000029329b5d8c00149129e00005244c80004e64fa1795514fb4ee8007d39d0d0118000464d64df4e491a0118000466d549be9cb268dd00002322ad9795526fa7348000005240000292d70300052400008c80000149a4bcaa937d39a6908201c303384100e18194208070c0c61040386042bf3e9c92d0003c5068005af479a1a002cc3d1e123435c1800273a6429ebdc064be002e5e0806cb254cc3d1e32686b830004e400004e74c853d7b80c97c005cbc100d99755330f4794800000149d7990a62fb80d9d3020192d39b755330f479ce800f281ad7300042869742e38b70f120d6b980020c20001061000084ad830010911d9b9887990d16c180084b5c30004a774303b37310f3234000084b5cb60f001295b0180094ad80c004a42cd23b37310f5268b60c00425ae180025200004a740000948148ecdcc43d48000084b5cb60f001295b0180094800005256c06002520523b37310f53a11b988789069ad0c0dcc43c4868b606002325b03001190b32f26dcc43d48d08d280d0721a63ee03244d8c6b40d07b7001926c635a0dd41a748785631a643400011440f86000232758785631a6468000233a000004652a61e158c6a9340485631a24340485631a2468342dd4c2b18d3268446a01ba2e11a80d0001d2b63000e923411e81a3900074b47c6823d068f4001d273f0002123ac3c33411b21ba3900074800021248786682364680001291e8003a4e7e00042494f0f0cd04749a02d8c003a74c5c40327758aeade9e1e19a08c45a33450068013128d0900d0058aaa0989469480d008d0aaa0989469c81a1900173ab6d0aaa0989469c83472b2002e4000212e1e11a155413128d0c4374000023426c14bca43c2342aa826251a388d000025308e000129000008c800004a54a423b342aa825249a9a389b089800052741532908ecd0aaa094926a68e221118000567750a1800052477c59484766855504a49353491d35cf0c000a48c9457071800a4e9152908ecd0aaa094926a68352221130000a4c22e79e0005246497161800a4c22600014920f3a5211d9a155412924d4d06ac741a611d9a15541352924d4d1c435e00681580341601b4a1c06b40003a4c2c0a0680003e58d6000f90000e917460d068d7a0007c88483746024343e180008cc10003e43ecbc1ba30323740000232f4000f912a6925e0dd1839340078a03400bae9e681a006eeba78483431a30008ce886775d3c643406446001192c9386775d3ca4680c88c0023295549270ceeba7822687c06000293a0000464d68bcb6aaa49386775d3c5107c18d1b000a4b1a060014931a30008c8c681800525872af2daaa924e19dd74f1c774e405421aa001a74601327460126e009e2c2b270d6400687460126a0080126a00802241b16159386d200681d7804998025882726c58564e1a2200d03af009310058bc044c4d494139362c2b270d5100d0ec0a004c859554d494139362c2b270d9101a0000739009d1804c86259554d494139362c2b270db1034c5785634c0020e80ba0a6a0550716259554d494139362c2b270dd106a5c840101052c6b9c8020d80a5c840106c05497bb1802020800041a052e420083300ae40b8b12caaa6a4a09c9b16159386f8868000438400020b02c698004190100008320253e10021c200010620112d050248d4b908021429635ce40105c052e420082e02525eec6008508000412052e420082f00ba296828164d8ce8000288c2728a5de8401445573d2a3a31e020702a4bdd8c0106173d8d4a8e8f78082a02e7a547463c04150129f080106173d2a3a31e020b4030173452d05034a3353ea10029309ca2a4bddf8c014953c210029329c22a4bddf8c01494b90802042e531a979d1ef0104c05ca4bce8c78082602e7a547463c040a040002042e525e7463c0425679173452d0503ce8972100425ca6352f3a3de020880b94979d18f0104404e7a547463c040604000212e525e7463c04266ee68a5a4a0a07968972100425ca6352f3a3de020780b94979d18f0103c04e7a547463c040204000212e525e7463c0424f36e68a5a4a0a044473d2a3a31e0212a4bdd8c010973d8d4a8e8f78084b9e951d18f010929f0801098a50e5638042466dd5cd14b49414098eb9e951d18f010d05cf6352a3a3de020580b9e951d18f0102c04e7a547463c0411805c5c941ae531a979d1ef0102405ca4bce8c7808120273d2a3a31e02160d7250d73d2a3a31e0212088ae7b1a951d1ef0101c05cf4a8e8c78080e0273d2a3a31e0207c0265dcb46ea4a9635ce401014052e420080a02000025c2000107052e420081d00c1d1cbb9126800009c800009e309500009ca58d73900403014b90802018080000950800041414b9080212ee68e5dc9952534a9cf3a3e3c04d1da4269539e747c7809a2000103058d300080202000100404332e68e5dca9dd4b1ae720084a5c84010900001290000849d3d1cbb93268c698004240002121472f2ce4c9b092800052752c6b9c802129721004244b9080212ad28e5e59ca96b52ca39c802130a28000525472100424cd9969472f2ce5cee80002042c6980042400021212ee4ca48d422a4bdde3004a52c6b9c802129721004240001095452ee4cac9ba845497bbc60094eb9ec8254747bc0424e82547463c0424c573452ee4cb49c2329a54c6b9e747fbc0526309c9cf6352a3a3fde029329c22a4b1af77fb005258d03000a4b94979d18f01094b9080212e7a547463c042400021218d300084b4675cd14bb932f3ae525e7463c041e052e420083c0b9e951d18f0107817850c69800425a99141ae531a979d1ef0106814b1ae72008340b9ec6a54747bc041a058d300083408000084b1c24132121ae525e7463c0416052e420082c0d8ae7a547463c04160400020b0218d300084a95848264646b94c6a5e747bc0412052c6b9c802090200004a4173d8d4a8e8f7808240b1a60010481000010954b2b0904c949b28c26c6f98005118494000288ca708b1be600144554b8108029c2e7b1a951d1ef01038173d2a3a31e020702e573d2a3a31e021f80bcdc52cac241327294613531affb400a4c24a7ac200526538454c6bfed00292a784200525497b831802942e531a979d1ef0102817292f3a31e02050253c21002942e525e7463c04254791714b2b0904c823a292f706300525ca6352f3a3de0212e525e7463c0425aa9e10801497292f3a31e021327714b2b08c949a525ee0c600a4b94c6a5e747bc0425ca4bce8c7808480000288a9e10801497292f3a31e021279b714b2b08c9c800001494b81080292e7b1a951d1ef010973d2a3a31e02120000149721303ab1e0212736e2a296561190475a525ee0c600a4b94c6a5e747bc0424a7842005255c52cac239b2721a88000149729944bce8f78084b4aa8f3a031e0293b2d9b714b2b08e6c823b28c26c6f98005261250000a4ca708b1be600149d552c6b9c802129721004246e216112cda94a309b1af3000acc2450000acca708b1af3000aceca30a31be60014985140002929651ce40109a04000524fd99710b08966dceca309b1be600149849400029329c22c6f98005275cf6352a3a3de0212e7a547463c04242e21611dd2cdb94a309a92c6bddfec0149849497b9718029329c22a4b1af77fb00525497b83180292e531a979d1ef01097292f3a31e0212191710b08ee966c23b4a97084012e1e5729303a31e02020a608401091521611692d91b08b1b98004986114b1aedc8025308a98d7f68012618458dcc00252e531a989d1ef010e14b1b172008492b534b0b08b497c9aa800012214b8420094a9e42004884000094b94981d18f010a14c10802124bca9a585845a4b115200002932a6000052611637300096308a58d76e401298454c6bfb40096308b1b98004a5ca635313a3de020c296362e401092733aa6961611692c47611637300094c229635db9004a611531afed0025308b1b98004a5ca635313a3de021296362e4010925e5dd4d2c2c22d25989eb8458dcc0025200004a54f042005658d3000848000425a33ef2eea6961611692d4752e1080253ae52607463c042530420084a43c2c22d25d234a790801294b1ae720084b4c2c240ad25d235d0a1ae6c8a0d4428000436040000212d914354f21002450200010c8128518d300084a6451b4b08b0000998262b8a00008b40a454b908020980a93229a000026c308b00009c800009c800009a8200008ac094f10801350400004dc14b9080212ae5935aa9ac26c000273380001399259375c802333100013307755b32e5909d3538000139a4e40011953c10801599880009ceed1ccb964649d3000015985180004e69000027324b28eb9004667453f1080159a080009cce980000acce980000accfe65edcb233a21360001399c00009ca62000273bbb32eae5919d84580004e7400008c92e420084aa764d3401734ec84b453c108015991000427552210025298f734ec8ce81120004644d8664d35a000027200008ca9e210027200002725790cc84b5bd4880021254884009489ceec9a6ea44001096aa910801292173400004e611600013948800212000013455221002525bd508446000159dd00001296b9e951d18f010978d0bddd14f108013900004674d129a6a4964dd72008caa62100273aab7345ad847000094e9a4a972100425ea553346a1173d2a3a3c78094b9e951d063c04a473d2a3a0c78094b9e951d063c04a5ca4bce8c78084b9d3caa6126a11c00025200004a74000025200004a52e420084abaa7954c64422e7a547478f012973d2a3a0c780948000052473d2a3a0c78094b9e951d063c04a5ca4bce8c78084accbaa7954ca75b1a7295644c246800021218d300084a6850d8452c6bb720094ec229635db9004a46b9e951d18f0109799468d1b08a92c6bddfb004a54f210025308a92c6bddfb004a429e42004a5ca4bce8c78084a9d1ca34126c229635db9004a4000094ec229635db9004a4000012973d2a3a31e02126ea8e51a19422a4b1af77ec012953c840094c22a4b1af77ec01290000014953c840094b94979d18f0109591754728d14e8c504b4a0d10400080823a2d286b4820004384930b5a340000253a0001096a9721004254aa661689340000252000027200010929e21002720000268a5c8401095735330b4ca323000056754f0420056400004e74332e6a6616a9d0000094a9e2100273a6a66191699346eeaa62100273aa9735330c8b548000005240000292000014953c2100292a9884009c8000052692e6a661916a9d0342d683430b02d0b4c86c229635db9004a740e7a547463c0425e4b42c0b42d5236115258d7bbf60094a9e42004a40e525e7463c0425468e5a1605a16b936114b1aedc8025200004a740e7a547463c04245d51cb42c0b42d08a0e48e00e97b923803a43921803a4b8a59a95320d0c14c12c8f406a54740f00e04058d4a8e8de01c0809c591892c8d9034a1400077c0b1b8003be041cdc591892c8f906c200020302e86000406052a3a07807740b1a951d1bc03ba0421605cdc591892c8cc4360f7452a3a3c7809082e82800121061173d2a3a3c780908222b1a951d1bc03b6058dc001db0235a24a1605cdc591892c8d446c1ee8b1a951d1fbc04b85d06357000970c22e7b1a951d1fbc04b858d0c0025c2951d03c03b20400076408634300094b0d2c942c0b9b8b2312591b89b07ba2951d1e3c04a85d05000254308b9e951d1e3c04a840000950aac6a54746f00eb8163700075c0800002522e2964a1605cdc591892c8e4507ba2c6a54747ef012617418d5c0024c308b9ec6a54747ef012616343000930800005252a3a078075408000ea810c68600129195710502cebe250001445d183d2a3a0f1e0288ab07ba4951d1e3c04885d250002442c6a64746f00e963659003a474b882815a6529be2c6f5800526537460f6352a3a3fde029329b1b860014994e1173d8d4a8e8ff780a4c1ee9b1a951d1fbc04b174d8d5c00258a66740f00e998400e9296e20a05699d20f7492a3a3c78094ba4a0004a63251d08f010925c544140ad526dd83dd36352a3a3f78094ba6c6ae00129074d0b8a882815ae74256352a3a378072c0b1b80039604d10502ce48d36410004a4c6a64746f00e963659003a48582816724d6800004e6410004a4c6a64746f00e963659003a4b7b0502cec800004e5f11400056775d0003a5d0c00084b1aec801d23a17b0502cf4eb4010502ceb4c8ddd49000094a41003a47ca6a58281675ae4d000013900001397c540004e52400025290400e925ed352c140b3ad08800001396c000094c200074c2000213bae5a17b4d4b0502ceb463a951d03c03ac16352a3a378075820e4a0d65a5115d0003a54531392869d04a8e8a3c045840001197412a3a28f011e17418d4a8e8bbc047860951d13c03a5d04a8e8a3c0464b25a49c891a000046400011900004658d1800465d0003a40001192a9a5969272a4d1d04a8e8a3c04640001197412a3a28f01197418d4a8e8bbc04660951d13c03a5d04a8e8a3c0464ee6a6965a49cb93a0951d147808c8000232c680c002b3af8001d3ab3ae6a6965a49c847758d1800465d0003a74a19cb434e82547451e0232e831a951d177808cc12a3a2780748bbbb9686800011963460011974000e9298927772646e87412a3a28f01193a39346868000233a1d04a8e8a3c046526249c9a191bae0801d2c6bb2007493931686800008cec12a3a2780748c72d24e4c4c8d0aea034a1470aea06f8a0001e30205750686281c15d434a50000444100949257246be06000273ba80002320001fa092b6f0132252495c937498400232f9980009ccc20004d1984007c91b714ba00000a4c64c0001492610008cbe6600027330800139984007c94b714bbb19600009ce80001090a568d3748cf00004e5ba8cb9a56825af83000129d019d46920800465f26000253a232999f4d005a50d0d1dad28d3400002523aa5ad3653c0000a4e800009cee80004274f17954b44a53c0000a48000052400004e40000292f80c000524000029200010900000a4a82f2a9689d00d19541a680424132921a16140d01a2c2834d0212096090dddd01d42412c1234000094c2380004a61173d2a3a3c78094c2380004a4057530904b0c9a00004a4000094b9e951d063c04a400009480af2a6120962968b2317d000d345856462ec800d76058d8d4b0ac8c5f900354bc0060b008b028c7c044880726c6a5856462e6200d1c154cc006090095a6a4a01c9b1a9615918bb88068001a280a96c0068a02a6600303804d69655d352500e4d8d4b0ac8c5f4406b5d8001e70270aa5b001a180d428003275659d9169655d352500e4d8d4b0ac8c5c21035ae52f6003ca054b1800f2810003410152c6003e6054bc0064a963001f2a4cec8b4b2ae9a9280726c6a5856462e10835aec000f1810000f18152d800df81650000f8810006480007c9838267645a59574d49403936352c2b231728435ae52f6003c2054b1800f08100037a04000112152c6003de054bc0064a963001f26524a0e099d9169655d352500e4d8d4b0ac8c5d211ad706000998262a963001f20001f20a49492838267645a59574d49403936352c2b2317584d6b8180029c20a58c007c80007cb5000dc810000139d3859d24a4941c133b22d2caba6a4a01c9b1a9615918bb4200000a50835ca5ec007cb5d8001f2e40036e05ae0c001396b8180029269cbb3a49492838267645a59574d49403936352c2b231778743d4be0036794ad0543442000d97c14bc60046876325d0746e87a97c006c800022c327c14be300252ea65d049367000027319e00009c884001b2f82978c008908000129775532e82ca728d1f052ff1801598cd40001599d2327c14bfc6005675ae0c0013900001390675d54cba0d2ea4dc00d58174a6e006ac0ba3370035605d09b801ab02e7cdc00d5818c1ee6cff0004e5ae54f6003f85d3c00b36018b9b383736536378019580c98de006560316378019580c18de0065602f6378019580b98de0065602d4003520541b9ab126806f41d0d0520de8248d042000d9d2aa8906f4164d042000d90000139d5775120de8348d69511800f94a23c0172d59d775120de83ce8001b2297800c9392c281aa5b001b6080003e845d1cd6090686a001b20b54be00364a0e09d1cd6290d68001b2297800c91958382747358e468000012972001b220d24ac1c13a39ac089a000004a5c8006ccd8ee006486e692560e09d1cd60c53a600002b3bb363b801920000f90665cd24ac1c13a39ac28eb92a7003785a953801bc2a5b001b21aa81a000365697abc00d952c6003e5a1aa8347a54e006cbd4be003652f50e007cc19aa86e80006cad2f57801b2a58c007c89735d1b280002530960001291e953801b2f52f800d94bd43801f2a925cd493406a54e006cb5000d9dd385d524b9ab201c953801b2e400365ae06000a4b5c0c0014934e5dd524b9ad3aa66003030169aa01a70b10a962f8018080a97800c949aa035d00038a05c20039e052c5bbc019f025d9d99349035d00038605c20039a052c5bbc019d026eee6cecc9b4835f0c00044c131400074e8a000c9d698683777367664d110d7c300011104000111079400074800023608003240001193250d06eee6cecc9a6234d0001d200004a5974f346a680000272f8180009c8000e90000252000026420000272346a9d30000159d7c0300015455000013c52c5f00324000119051aadb49dc00e96ca100009cea6c6d3c01924db3a3dd6c3e180008c9484bdd0e3804676668dc766c6f0031a04051ab69a000011902c28dd05cd43580003a40001190e5cd46b0000748000232d1a673d3653c0000a4ee92c5f003240a673d69a820001499530000292a01002329453802e6572f1a99cd9d343550dd2220008ca62ae00649f9aa8d4b2a034000324ab4332c920680006497773686659a41ba962f80192086827773686659110d68000119635ce00c93c929086827773686659511a505406821666541240d1ec6f0032845ddd9999506906be180008cebd8de0063084342bbbb3332a0888687c700011919c9484342bbbb3332a0a88d0f8e0002332647801923aa92908685777666654171346eb40001191c6f2e2aa4a421a15ddd9999506c400000292f80c000524f80c000525f0c00046472cdcbbcb8aa929086857776666541f1d18522345006800302054934d00d360019e08fad2c249a32034000cd05c5168665a584934e40da50000f5041ddd1a199696124d0c41a820004185a9443802e5d201d1610590d6c10002042000046630c00b9900e8b082c8d90800129946400094c10002123600193a300e8b082c9a0000129d63c2400292d000084ea6601d161059131000252e9c2000525cc9be340029274e10002933400084ba708001493ac03a2c20b3a35d801733a31ac20b20dd34c33a31ac20d21ba00008cb465312b0ce8c6b08222340000948000232c79200129000012914c4ac33a31ac20889a0e2c209f92069a1d56104fd90686c003274423aac209fd21ae00d1b80682d280d12877005ca668635a240d35eec00b99dda18d699068d10ceed0c6b54869e342ad003640342a2401aa6a6201a155201bcabd59353100d0ab901a0003a56c6001d2d59353100d0ab90358b539ed427fc0218b16a7b9a84ff804315b0600218ea63e02243b2b26a6201a15088358b53dcd425fe011962d4e7b5097f804658b53a0d427fc0208eae03001092e3fbb2b26a6201a151886b16a7b9a84bfc0232c5a9cf6a12ff008cb16a741a84ff804240001195b03001195c06002128feecac9a988068546234696bb2b26a6201f1a151883468000424611d959353100f8d0a944375a564d4c40342a1101a2c2e221a4800374791910b8886d2001a1e11910b8886d2003748149801a00179c02b40a580343054a19c0179402c80267f0555c034000d04054b600341016b3002f18059004c8001be80dc06f2e8ad40037e05cc6f005e1008ab81a0001f42d760007d82d7297b001f60b9000de816b1dc0177c021e7650680007b080007c82a58c007c82d40037605ed67005dd008b0ceda1a0001e42d760007b82d7297b001ee0b9000dc818399c0176c022cac8433b3235128399f006dc0a22f6b3e00db814424e67c01b70287c5acf8036e05acc00bb2015a5117b59fc01f8a9288bdacfe00fc40099445ed67c01b98095553cac8433b726a668941ccfe00f30533445ed67f00798299a212733f803cc14cd0f8b59fc01e60a270733e00da8144ded67c01b50334a22f6b3f803d14a27c01721c59d553cac8433b089ae9527b801e20c6931c00f105ae8527b801e20be931c00f105d49b801b302da4dc00d9819a5117b59fc01f349e005d50091a367554f2b210cec63bcaa58c007f0b5000d8812b4281ad760007d0b5ca5ec007d0b9000d7812bb346834788007b0a5e86c1ccfe00f61d16c33b34121a35d0d000f214c10e7b59fc01e42f835de0008cea3a5e4219d9a291ba3c4003e52f4360e67f007c800023327c1aef8002525aaa9979086766811367000027319e00009c8d7434003e530439ed67f007cbe0d7780023200004a4b7555532f210cecd0624d1106b99fc01f299a1ee6b3f803e532441ae67f007ca6287b9acfe00f94c10e7b59fc01f297a1b0733f803e5acc00b952c0180159d002650f7359f006c9675d5554cbc8433b3428ed8ae40034605ac77005c5008acb2a0680007c82d40034205b000684095dd6741a882dacf8037c1515acc00b82016a56e006f82a4a20d677007b82004ca20b6b3e00d6c0542bbac921a7c700011305115b59f006e8314a20d677007a829447802e4878577592469f1c00044410000f92572001b60bdcce00b91215dd64934f749498a20b6b3ff804f13e380008cb65170036629441acee00f9947002e46b985775964000006c84416d67c01b2d0cfb9857759a654a000056777400004e54b600367549441acee00f9d3c67dcc2bbac86f3a3e380008cbe2d7297ec008cc5288359dc01f328e005c9a15dd956593400001b21105b59f006cb45e42bbb2acd2d94f0000293a7b94bd800f9dd0000467505790aeecab21bc929be0d7297bd801497c1ae52c7b00292840007cbe0d72963d801497c1ae52c7b00292f835ca5fb00232f835ca58f600524f79b790aeecab21a2287c5ccf8035850f8399f006b080007ca1ee66c01ac257771592435acc00b56016a56e006908872dacf80345014d0b3a06a1ed733e00d943d6d67c01b2075d1c59d6536906ba0f700365b07b801b2161e01d1c59d65344434741ee006ce92625e1e01d1c59d6535446b20099e85b806bc2ad8de00b420115701a00039a04a14981b62a9097ad9f8039604009943d2b67c01b702b0698b0400084830425eb67e00e4814a21c0166c023b61b4b04000838200038e05aa8c1097ad9ff008882e6b3802cc80478d9400012610000465d290002530400084c1097ad9f803a630c00b92e68000036421e95b3e00d92a36b4d546084bd6cff804640003e5484bd6cfc01d3bae382bad35518212f5b3fe01190000f95212f5b3f0074eeb806a929b9aa8c1097ad9ffe01494a2e6aa70425eb67ff805240001197c000e9784007cca6e6aa30425eb67ff8052653735518212f5b3ffc0292e5901bba00008cc10002130425eb67e00e9165546835d18212f5b3fe0119000084853a9a69524d0000e704e6b3802e470ea1a3e00074b5262561c91ad00007ca9097ad9f803a5a72a8a6989587a4d0001d21b1a8352b6c1db801f27212f5b3f00748e16018c90d00003e5484bd6cfc01d2d414c4b42c031d2343e00074bc2003e508a9ae425eb67fe012945d351cc4b42c031889a0003a5cd67005c910540d18b4abc02e74dd9d104906b9ec0008cea92d61d1bc03a50a4ad9f006ca8280767441a4343a2c0008cc5095b3b0074a511e00b90ecc4841403b3a20888d22ca80d044595035a88eee8b2483400003274c3403bba2cd21a374861a01ddd1643790d6844d0b4b2a69a8bc8340601a29660038204214301a538c0074a50ee00b8c04b3034a71800e97bb002e1014c1ab525f07738022e0ad4983ddce008b8252c18011705c5161ab5260f739c012a15a92f839ce00950ad497c5dce008ca9551060046455c6ad4983dce70049856a4be0e738024c2b525f177380232000024c2a5818012615441801192e6ca78000149d52c0c00910be0300014455d00004640007283a58d29a97818014952c030029200004b17c14b18c00a4a96018014952c0300292a58300232a59800e952c030029251f452c0c00948000119dd073568b525f0739c01295a9307b873802925a9307bb9c01195a9307b873802924e6baf83000129d5a92f8bb9c01192a20c008c964d46eb600008ce8000e9d3449a9a0000272de800023200002720003a400004e42f2d64c96be018000aceea960c008c800009ca62b07004641796b264e852cc00748a298a1a354b3001d2194934c24681aa80d00d32b19a9206802c7776656335a41a03643c33bbb32b19a8886e9ba80979487867776656335511a1a0d2803402e9235a01a035a53491a6406852c6003c20421433b1ad29a48d7206853c6003fc14a1fc01730268eee2cec6b4a69234620d0a78c007e8307e005c40c8786777167635a53491a710d5a93183f8e009082b526117f1c0121044a228d294bca43c33bb8b3b1ad29a48d588d5a92d7460ffb8025c2b525ae845ff7004b8400004b16b86000970b5ca58d8012e10d70c001292baaa697948786777167635a53491af1356a4c60fe3802542b526117f1c012a1000012440000950a9606004a8400001292bcb9aaa697948786777167635a53491a1856a4b5d183fee00930ad496ba117fdc0126100001296b86000930b5ca58d8012610d70c001294d5343b893ab526307f1c012215a9308bf8e009108954b03002442050ee2d048d5a92d7460ffb80252b525ae845ff7004a4d70c001296b94b1b00252054d0ee2d0c9ab5263079c7005256a4c22f38e00a4ad49941fc7004a76404004a4152e69a1dc5a294a6b525ae8c1ffdc014994d6a4b5d08bffb80292b525ae9c1ff7004a6536bb180029329b5ca5e3600525ae98d001290a5cbb9a6877168e7412814e1dc56491a0000094e81d3c3b8acb26c226000149d0000129000009495cd3c3b8acd26e111800056761430000a4d0400094e82b5cd3c3b8acd3a34143b8b42cb23406aa06d2b75a399ae8356f4aa38020c2b6b9e9577004184b7a551c01095bd2a8e0084c1c1b99a921ba00010216b98002042000084800042441b99a9236500004a612c000252b7a551c01095b5cf4abb802125bd2a8e0084ade9547004255241b99ab26ca309ade957c7005261250000a4ca708ade957c70052756d73d2aee0084b5cc001090d385d5241b99ad2946135b5cf4abfb802930935cac0014994e115b5cf4abfb80292d7030005256f4aa38021200010906b8180029269baa4837335a740e6cc6a48358b7a551c01095bd2a8e0084ba837366356435e8b7a551c01095bd2a8e0084a8373663564687958d6801a482805634c80345c4a4541402b1ae40372144948a82805635c80d74000eb815ba80075c08d9d9529150500ac68c40d0058a1d59d9529150500ac69441ad7a80023c2b7b94d6212ff008f0f286975edd59d9529150500ac69c435af500046856f729ac425fe011a100004684e7ad4d6212ff008d0800004656625dedd59d9529150500ac6ac46ead78a000990adee5358848ff009c92b62a0008cadf1535884bfc023234bb53312ef6eaceca948a82805635a26800009cc64d7ea0009cc64b7b94d6213bfc027319600009cb64a0008cc64e7ad4d6213bfc0272b7c94d6212ff008c88cb00004e4baf2a6625dedd59d9529150500ac6bc40000272d78a0009cadee5358848ff009c800009cb62a0008cb9eb5358848ff009cadf1535884bfc0232000004e535d0cba998977b7567654a4541402b1a0875af14001395bdca6b1091fe0139d6c540011973d6a6b1091fe01395be2a6b1097f8046416aaa6625dedd59d9529150500ac6bc4dd362a0008c96f8a9ac425fe0119356a66255ec369341ab0af61a486b403ecc42bd86b237400004a405aa98857b0da4d1ab702400524d05e554c42bd86f2d05020002925d012002926cb61de554c42bd8688ed298ab75000eb05c5dd69835cf5a9ac427fc02020b56f774004185afa0008308000e905cf5a9ac427fc020a0b9eb535884ff80425cf5a9ac427fc02130306a1ab724004085ab7bba002042e8001d200010e15b9200212b724004256e480084c54ac1e8d2dc90010c5cf5a9ac427fc021200010c5f0003a5cd5a9ec427fc0212e6ad4f6213fe01097356a7b109ff0084c1d3cac19268000109000084b5f4001095ba8007480004240002120001091754f2b06c85b9200212d5bddd0010974000e9000084adc9001095b9200212b724004264726ea560d9d0000e91cf5a9ac427fc0212e5d141a74000e90b72400425aa15d34345ba80074800042400021212d0ae848d000074b9eb535884ff80425cf5a9ac427fc0212e7ad4d6213fe01097acca0d1f0003a5cd5a9ec427fc0212e6ad4f6213fe01097356a7b109ff0084b5c2b3686bd4bb001d2a59800e9080a0d3a00074adc900109358340d0d1ac06e80d00e50cecab01ac81a251a1d5b19d956037906801a3ebab633b2ac068886806c987d756c6765580d311a377470a9987d756c6765580d5137438756c676558530d110696a731095f008485b06ead8cecab0a61a621bba38676558240d2d4e62137c01f2b539884df007c8b9d5d19d9562906b40003e40003e410ceae8cecab1c868b539884df007c8000232b539884df007c864e19d5d19d9560446ad4e62137c01f20001f3ba29e4e19d5d19d9560c4

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x20e200008000200001000110000040200010100100202010024210700000000000000400008000002010020808008010100801210838800008000400010000400080000800040400400808048090841c000008000000008000200040000400020200200404024048420e0000000000000040004000200002008101001002020120242107000000000100000002100020000008200100400801008016108380000000000000020008001000000410008020040080400b0841c000000000000010000000840010000010801802004020058420e00000000000000000008000200040010001020100221002c210700000000000000000110002000010080080001020081011210838800008000000000000800100000804004000081004080890841c000001000000000000100080002402002000040802040448420e000000000100008000000220008000101001020401020224210700000100002000000000000000400008080081020081011210839000010000800010001800000100801000200808004080090c41c000000000000010000800080080400800100404002040048620e000000000000004000400001000200400080202001022024310701000002000800004010002000000808020010120081001218838000000000400020000000100020040401000809004080090c41c000000004200010000004020008001000082000808080048520e000008000100001000040010004000800041000404040026290700000000000000200020000020201040082080020202001214838000000000000010000000000000082001104001010100090a41c008000000000000000200000000000000082000808080048520e000002000100008000100002000000400401001000440424290700020000008000000000002000080020020080080022021214838200000000020000800100010010008000102008001081010941c0000000000000000000000000080040000810040008408084a0e000008000000000000000000004002000040803000420404250700000100000000200010001000400100012040100021020212838000000000000000000800100020008800902008001081010941d0000100004000000000000800020020020010044008408084a0e00000200000000400020000400100100100008200842040425071000004000000040000000200008000008008011042102021283a000040000000010001000000002008002002000820011014941c0000000000000002000000800000020020000220100808184a0e00000000000000400040000800400200100002100804044c250700000100002000200010000000200180080001080402020612838000020000010000400000000000000004000044020101018941c00000000008000800080001000800400200010201008088c4a0e000000200001000040008000804002000040802000420408214700000000000000000000000000200108002040100021020410a38000000000800000100000000010008000102008001081020851c000000000000000800100002008000400201004000840c10428e000000000000000000000001000200100801002008420408214700800020000000200020001000000008040080100421020410a3800000080002000000000000000000040040400c021081020851c000000000000000000040002000402002000022008040810628e000000000010001000100001000a010014000110040204083147000000000000000000080000800100800a0000880201020418a38000000000040000800080010002004004000044010181020c51c0000000000000010000400080010028020000220080c0810628e000000000000000000040004004002000100802008020448314702000040000000010010002000100100088040100401022418a3820000200040002000000000002000000400600a020081120c51c000000000400000100000000008004000201004010080812428e000004000020008000008008008002001100802008040409214700400400010000040010002000020002008840100402020490a38100000000000010000000000010008000042008020101824851c000000000000000000000020002004000402004018080812628e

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

private def groupPresenceData : ℕ := 0x1c009ffec3f8fed1ff0379fbf7f07ef30fbff9cefc11ff9effb47ffbbfff1ff83f321c7892fff7fe7f7e7dffbe7fef07e753ff67f9cdf8f80c24ff7c35ef7e1fafe7dd02f9fefe7eafff818043fc03fe27ee78afffe7276dffa87fe607cc36fcdf801ff8ffded1dc2407fdf5f73eeff7ffcf1ef03ffbfbe86b9e9feff0fec01ffdfdf435cf03b60071987a6107e05cd80001ffff7e8c20fc0b9b00003fffefd1800cc91f7fefbfffdfb9f7b8ffcff7cf405fe1dfb7cbf87fc3e3fdc1e1fffbffffefdffffcfe707fffbffc1fde9e27ff87bffd3fbfde3e0ffb1c3fa30c7cffef27fffe39bffc707bbdfb03fffffe5ff

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x4fc9df36662cad93120e34c4e87d09e06bf57bcf1ddbba371add5b0b5267ec9d87afe5d6b5561aaa5229e9332544768b10f2104047c0f31ce38a6a0c71762c85349b91f2023a8680b914222c3a8610900cc0e800

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (11*i)) &&& 2047

private def guardPresenceData : ℕ := 0x2000010000c01000000020008843c1e40275200b80808008181c20c0f1001008703c8181e40330300003008010000400075408a8081c080004ac0850000001000004020080100400802002a0810a00084000080002d00008800000360001b001c0800e080003604181000200010000242400040851404380020050000008000040010040c2c107160840f401c1400e0a0070800380001b000066b1031d8819bc40000401006004030109441c5e2004400708080081000e88046110400200140010800005400020100140800e080000202b000000100000804f4100002043900118420450000100801c0400e02007010211080001000040000040401200020000140117010004000020011842004000028000140000a000f89007c480000fa008000043000e030070f8008620c0000401a0010c0130100500c000100010d00082810428022208191041048801808082010000040000201a0400c42006080128180000e801000008040c00007081007030047040840c0220600600042c001180200201009000048043101c00004000030000042330000200010c000b7042140c0514100404000800024000dd8006ee000000404100030800984100800016000000010124080a2000000200020000100000d000068120340015002001000540080040020000110010e800340001a2000c608063040000040000200010000080040300fc1841e0823902094810000203400002000004000120006218000200001040d0600004103418000004050600283401412005806000380021c00390201c910000200001013600040040000201000000400003000e1c08000500002801034000100400800000800004000030020c000e0c00726020408000180400009000000900004d01a1000d09001403000080002680fb00003c0010410016000048002241000010044000001000018002c8020d0401224000c180060c08408008000260000001001008094600140000000100008000040001300410003a8007060048800004180b08002800004200231000006800434087208000900004804d000000200a0000002008030000020000c01024006006000810084880004000500011400000800000400100000110530400000080024010000200000200000b50051a8000d40016a000fd0087a8040d401168000350001a8000dd0006e8008000040001dc00006c800374001188409c40168000b50001a80090900068000350001a0000d40006a0003640000100170800f04005c2020a1011200108000010200081000e080038401640000400102000002000300001a000d80006c800020000120010090000008029200c00024898000800004004028020a00000040420000100000a000050001a0200d41000040100200001004010000a000050009a000020000100000406002830c1a00609000840004200001a0000d4000280001500043200080800406004400422000080000500002800114803a1001d0800000200600858e040c200090520a090842c400004411072000800003ca0006014c34000800004800c20008920046900200c0000020000100000800004000601ff800001081008401f400408002001000040040020c0300300000000800002000010001800840406302138020408000c08006060100300790083c8040006004100001100088c0010600000203100018a040e784062020314101d9000ed80005000328000000800082000410000080c00417004078020200082c080022000001004011008210000200001000000808004080220a0110fd500040000c0200010101e8080f4040750408021014008080800000200001000008000040d80806c040340001b0000dc000a400046020100101100000800006000228001186002000008200041000cf0001340031c00049841482c074c003b600041c00160004b0005582005b00006080430400402015200001000008000020000108046000023100132010d90040080000202e010090000040400a020248000000100000800c00006000001000008000c403800801b1000188002c403ef005e00000020000180000c0000100002000098000020000101c0020c4c00000201001000008000040000200001000fc2807e0403f0a41b0100200000100001880301007c080013d0009e8120201000801ec40009c0004e41b1880d8c40009880690103c888013d0009e8104f402d000000100140028480080080000400002040070040000000800002000014108080040100748203b4121d8000005020000180000058280005000028102000000a000050200286801401008002080208200002000802000c00489200000404100000200401001004400040000200404880000401000008080804880001000008004e0002708013c5009d29e01801240000004000081c00100d88006c4000082000e000070010010001120908900800012000000420000400010001000070c00040100728203d4121e8000005020000180000068280005000028108000000a0000502002868014010080042002024000020008020030004852000004044000008004040010044001000008004108802000010100000104108800010010000e0010004002002001000044000009002248000040034810001000100010900006000008000040030c020000100000812000000010100000500004800016000006001004020004004000030008252000200020000080102600800200008c2022800490400c02006c100364801b14000200005400340008160810080001000028001a0000a4040000200061010308141841f8100fc080100080040000c8000002008000028000240000b0000030008020100020020000180041290001000100000400813004001000046101140024820060100360801b2400d8a000100002a001a00040b0408040000800014000d0000520200001000308081840a0c20fc0807e0400800400100004c00001000008000e38007dc03c8205406800e88000380007d221f1000c000064000c4d006268020000180007280039c0000040000200001000040000b28805544020802041002000032120000200001010208804000020000101000a88882e241260001000002080000400a2002241008404000200008400008800344091040020000180010044000a20001000008000e100070800384001c2000f100210000184000c20081c40002000010000080000400000c00006000030000981e0cc040660001000384011e0000f1000700003c000f90407b82000030000180008c0002607c3300008004c200271000788008800000140082000188800c4401000000010000080190000e8000352001e900194800100000c000388001c4000f200075000108008840000200001000002000010084080408000040000300000480002400212000890102264001200009004004031020180000e400018a000c5001001000808006040004800024024120006000000800004006210031080000200001000010000040000200001000010008480042400792014010040000a36000180014c10045900230000990011a401f8c40000200001000008000040000400392001c9001e4804620000c503cc001e7000f300079800000200085000428002140031e0176800443802520000008000040000201802000e28093a400bda0818d00c810111a0000080a530022240041200309001a9200290021124030440183200e190068c8040200010100d0900684803c2401a320010000340801a44036200061000152400ad20180200c01027008000020000100000800004000180000c0001a0030c0000020024c0052600f190010000181400e0a0085940008000248006e2001f2001782011c4000e00087000081002608004c0008d0001902020680183400c0801411400c0002038000010004080792403e920044000020001440007200259000000200005000028000140000a00060000360001b00000800005010028140141e6000000600003808848001080000400142000140000b00d220000400002140010a01085014428000f0000780000400022800114010c800c6400030010a08100460202000080000180000c806840021890004000510800004000020009000501400c00000800006000113000498000090008480702800caa006550000080100800508022c4000010020280000200009004008001800000100350009f8000020010500010000000800004000020000100001000004000030100d81406c1f9c48000200002000410006280008807465000c5010110060ea0307500040000600003000121000000800004007140004402852c04296058930028801006000008000810282480010001020000490204880011000006006024108a0040100208400840000080000400042000210030c101b6280218409882007080083280439402da8000040080a0000020308200000800008000040000200001006180038a001c700009000680803980020200000180000c0200602b0303e2101f10800006022030000200001000544017e2003f1011f800c144000040008000140000c80040a20000180000c001260012b003c980174c0004200081010490000ac020560050000841000010000040451000200005000002200010800188000520084860

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0xfd8fd7fd5fd4fd3fd0fc7fc0fbbfb9fb3facfaafa2f9bf95f93f91f90f8af85f81f7cf79f78f77f75f73f71f6df6af68f67f63f61f5df59f55f51f4df49f48f47f43f41f3cf38f36f35f34f32f2cf25f1ff1af15f11f0ef0af02efaef1ef0eedeeaee5edcedaed5ed3eceec9ec7ec5ec3ec0ebeebbeb7eb6eb2eb1eb0ea9ea8ea3e9ee9be99e95e91e8de89e88e87e86e83e82e80e7ae79e78e73e72e70e6ee6ce65e5ee58e57e54e4fe47e43e41e3de3ae36e32e31e2de2ae26e22e1de19e16e13e12e11e0de09e06e01dfddfcdfadf8df3deede9de5de1ddfddbdd7dd5dd3dd0dcadc9dc7dc6dc1dc0dbddb6db1dacdaada9da7da0d98d97d95d92d8dd8cd89d88d84d81d80d7fd7ed7bd78d73d70d6ed6bd69d68d66d61d5ed5ad55d50d4fd4ed4dd4cd49d41d3bd35d30d2fd2cd2bd2ad28d23d22d20d1bd19d14d13d0fd0ad06d01cfecfacf5cefceecedce8ce6ce5ce4ce3ce1cdacd8cd6cd2cd1ccfcceccdccbcc8cc3cbdcbacb8cb7cb5cb3cafcabca6ca2ca1c9dc96c92c8fc8cc8ac86c85c83c82c80c7cc77c73c6fc6bc68c67c64c63c61c5cc5ac59c58c57c54c52c4dc48c45c42c3ec3cc3ac36c33c2fc29c27c25c21c20c1ec1dc1ac19c17c14c10c0ec0ac09c07c04c03c02c01bffbfabf9bf7bf6bf5bf4befbe9be5be0bd9bd2bcdbc8bc4bc0bbabb4bb3bb2bacba7ba1b9db97b93b8eb8ab86b83b7fb7cb78b74b6fb6eb69b64b5fb5bb58b56b54b52b4eb4ab46b45b43b42b40b3db39b34b33b31b2eb2db29b27b21b20b1fb1cb19b18b16b15b13b11b0db08b07b05b04b02b00afeafaaf9af8af5af1aecae8ae6ae4ae1addadbad8ad4ad2acfacdacaac9ac7ac5ac1abcab7ab6ab3aacaa9aa4a9fa9aa98a92a91a8ba89a82a81a7fa7ca78a73a70a6fa6ea6da6ca6aa60a5ea5ba55a53a51a50a4ea4aa48a47a46a45a43a40a3ba36a34a31a2da2aa24a1ea1ca1aa18a14a11a10a0da08a009fc9f79f19ea9e89e49e39e19df9de9db9d69d19cf9cb9c99c89c59c29c19c09bf9bd9ba9b69ad9ac9a99a79a199b99599298f98d98c98b98a98998497f97c97897397096c96a96896796596295d95c95a95895294e94994493e93893192d92a92692091b91891491290e90d90c90b9099069028fe8f88f68f58f08ee8ec8e98e68e58e48e28e08df8de8db8d78d28cf8cb8c28bd8bc8ba8b88b78b68b38b28b18ad8a88a78a58a48a38a28a189989288a88488388287f87c87687086a86786585e85a85584e84784383e83783182b82482081f81d81981781681581181080f80e80c8098078017fa7f47f27f17ef7ea7e87e67e47e27e07dd7d87d67d47d17d07ce7cc7c77c67c47c37c17be7bd7bc7b87b77b67b47b07af7ae7aa7a579e79779178e78d78c78878377e77c77977677477176c76b76976776676576475f75d75775074a74874774574073e73c73a73873673372e72c72a72772672472271d71c71a71971771471371270e70d70b70a7067057047006ff6fd6fc6fa6f86f46f36ee6ed6ec6e96e76e66e56e06df6de6dc6db6da6d86d66d36d16cf6cd6cc6ca6c56c46c36c16bd6bc6b86b56b16ae6a96a369d69c69969669168f68e68c68968568468167d67867166a66866766466366266065e65b65965765565465264d64c64b64964564464063d63963663162b62562462161e61961761661461160d60c6096056005f95f25f05ef5ec5eb5ea5e45dc5d65d05cb5c85c15ba5b85b55af5a95a85a65a159b59a59959859759158b58958658558057f57e57a57957857657156a56656556356255f55b55855755555354f54b54a54854554254154053c53853453052b52952652351e51d51c51b51a5185165145115095045034ff4fa4f54f24ee4e74df4dd4db4d84d54cc4cb4c74c24bd4bb4b94b74b34af4ae4ad4ac4a94a54a049a49549449248e48a48548047e47b47a47947847747447247146f46d46b46846545f45d45b45945545344f44b44744544344043e43c43843643543443042c42b42a42942842742642542241f41941641540f40d4084034003fc3f73ee3ed3ec3eb3ea3e93e43df3d93d53d13cb3c43be3b83b73b43b13ae3a83a139c39839739639539238d38637e37837436f36e36836436135d35735434f34b34634033a33833633132c32632031f31b31631130e3093033002fd2f82f72f62f52f42f22f02ed2e92e82e42df2d82d72d32ce2c82c72c42be2b82b22ad2aa2a62a42a029d29929529128c28928428227e27d27b27426c26a26926626225d25c25a25825625425224e24a24924724424023a23823523122f22e22b22922622122021d21a21621120d2092082052021fe1f91f71f31ef1ed1ec1ea1e71e31de1dd1d91d81d71d51d11cf1ce1cc1c81c41c21bf1ba1b41ae1ad1ab1a81a31a219f19e19c19a19819719318c18b18818718618518418318218117f17a17416916816716516115f15715315014914214113f13d13a13913813313112a12411d11a11711611410f10e10c1091051031010fd0f90f70f40f20f10f00ee0ec0e70df0db0d60d20cd0c70c00bf0bc0bb0b70b60b50b40b30b20ae0a90a30a109d09809609409208f08908207b07907507407306f06706005905405305205004d04904704504103c03502e02c02a02602201d01b01801701601201100f00d00b008005000

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (12*i)) &&& 4095

private def guardWordData : ℕ := 0x3e011003800e18b691518b5992d8b462cd8b162c07e362a98af130d8ae1f858ad62b214d62aa64a992614c852d8a885298a614a2453914a7539d4a751991a750512e645990e642990263f98f87dd627189b012a13784d87db84cc7db84d4644011c0462054052205404f204804c013189a0128052013144a912d444912644898de12d98da63598d189498c64469d3274f9d3a74d9d31d59755e127849a1251f461246229d54754543b9d2e444910e11e8469883620988105a8047011e117910a4418449d4790fe6299d2a43c90ee43750954225085420507d41e507541c506e43074de42f61ed87a1ea98780d2941a5065418505e62874c5d305051413504242a50214065012102989d861618185f617985d1650594165185c616d85a50094019d2642590924247485d20747dd1e615185498847921e4417a1e4261f4fe64237470812746e61e987a423908a748987661d83f261b9871850614067683e9d18745d3f5013c04f613c16b43a90ea9d1d3f47459d1574513f3013c04f4fca746744dd1274453f1013c04f9869849612005e611e0f71e113ee4fa53e64f853dd9d1241e90753d590700384f5183c60ed83a013183960e183700e004c9d0e41a60d971e60d60ec01313d390666109d0a60f9d0582d83987731dca0e51dc660f74093ce4f364154f31cf873d641273cd3c083760de011876a011476a60853bb9cf93af73b13ad904260d836e0da1d7075b1d68758605a40d98318131d513a54e9260b902d3a29029ce7902139e4e7939c4e5dce44e55ce24e49ce13eedce023303b601143b60115cdf4e45cde4e353884e0dcdb9cf537f900537d4de137b981858c736137a735d3794dde3fe9cf23fd73563fb73513674d693634d8135f9ce6738074c11b1cd828483060c000e0047011804801160bf82f803800e0038734003800e003e00e00384d5d3558fda3f500e1ccd73317f65fd003816585965fc81fe07f80384d4d3514d3e0b61fa9cc94d2d34a4d240384d1d34482bdcc4730dcc28fd133e4cf133a4cdc03897ed3354cd00381c7071b97e80385f881f382880384ccd7e182860a100e071782825f972ed3324cc532f4cb932d82700384cad32a4ca63f38fca7354c997dd5f72097012d3254c8d322824d32000e1ca90009ca600e003800f803800e131d8fbe3ee824208f823a08682346e21b880381a54695728a3e99cc63ed314673400e1ca0728070400e07051c163eb8fa65f182200389cce0869cca7314c4c0384c447ea00e004600e17d3092424901146f901140454c3530a4c2c6f88208055015404f012803872623e74c267309cbe72d9cb13059cba3e697c06f400e13034c0e72d4c012fb4bf92fd4be92f900e12f600e06ef1bb86ed1bb12f538c86eb013c04f013c1260d2804f013c0514bcdc8b4bc5c8a72252ee97bd7c05f197bf8f952ea8f892e94ba12e69cad2e04b7d2db8f852cc4b2c04200e003800e12c627780384b1086197a607600e1c84011d2c04af0038979d2b84ad52b200e206f4abd2ad8f6e3de5eb52a69c9e7264a8dc7571d12948f5e3d64a49291015c0571b486d14a40047011c6d01b3c04c00f803f00e27259c925e5979206981a2067817a06681946c4978e06271b6061818205f71ae05e817605c8f51c6a71a5799719e3d21faa3d149cd79149c126f49b526c00e178d5e3178c01200525e2d26b011e058011c047011d7871aed269225e5de499c85e719485e4999265217926421785130129786012804a81587ea1fa92628f39c637189260497e3c68f263c8814e5db5dce5da814a04f1ac604c975d77c5dec0531ac0605012d255495204b49492507175c5c8f1924e492a3c449063c28f0e5d01a7869d5dc5770973c69b48f123b48e5238973976d1a5d76c48de5ce9c8403848d523048b9c568f06720714e71f9c7a5ca972464997225c6971e03d80f23bb4885c4f486d21848563ba00e121271312108ee671d482d20a4829209712a03480d068080d46817125206480d2018ede3b69c6a3b58ed1c48711dc4671148495d61758012804a012804a8ecdc4471091f947e11f547d11f28ec0a5a285c98047ba3af47b11e347891db8eb5c4070fe3ac80b887a19de02d80b11cf8ea91d48ea47ea1fa87ea1fa8046011804601191cf47391cd47223a6471d1c670d51b98e8e5bf00e0fe346d47f270d11b000fc03846b23a046951a300e119f00e27189c5dc2f80757405d00038193c64e9c5c038467919d466d1988e6c03870991958e6518e462918980623958e5e7168e511858e4638f8e1d1808e39730706dc1a45fd17e706517d45f117245ee38c1fd87f645e11758e2917245b5c1745b1c1600e116a45a65bb459d1668e1116245851604571157703114c454515045291414521147451114344fd13d44ed1397011721700dc0244e061800ec03800e25ba96ea5b500e25b496ce5b296c404696c00460118046011a5af96ba5ad96b0038800e002800600000e1fff7ff9ffd96adffc7fee5aa00e085e180860122c48b17fe860017fc5fe17f65a900e1c006ffdbfe8dfe37d8dea3778dda3758dd237301180460119710011970f013c052012c324014454300e0038012c04b7fd817b7fd570e7fd1ff37fca5a8969dff17fc1fee9699fef96963708dbdbf96fe25a45c2570b5c297081790038446111744580387fb5fec7fa9feb968e5a296865a00128046013c0524455114444e7149c4e7119c49bf76fd9bf55c1d7065c157045c0d7025c01701176423917585d8175d10e6fd110d6fce367443259d965a36496723625bf05ce5bedfdd1729bef4425bec441e3676fb1beb8d910ff43e90f843dd0f69c39be79c3dbe69c31fd67f55fd301205c17f51fd443d670e43c403843b50ec9c290e99c2dbe56f916f38d856f25bc5fcf7f39fcc43a10e1438636043950e400ee7099c2235c8d6c5ad16b05ab011404501140450e990dd436e7079c19be196223578d590d99c150d643510cc434a7029c01fb87ede3534335fb67ed1fb37ec8598002a352002800a6f79bdd43290c98d3e34d960d0c743190c500e003842fd0be42f65829605fa97e940460129fa85b965807e98047011c0528d250bc8d1d0ba42910b942dd0b542bd0ad42cd0b142c00465b840460128045014805142ad0aa42910a2428803842a1fa300e081142850a0426d07c425a6fd424508e422c57715d857515d00380118047011404900e003815cc5727e745706f1dbc66f110786f09bc09bee6fa6ef657695d657495cc0385b51f980128565159a5711580fac8d1507641d40387e5c0460118a5f2fd40387e58193064df957e540380189bb86ef256f7e51bbb6ee9f937e4a56c41c106f41b9bb86ede6f98d096cb8d0506c7e45f907e3df8e154e56c9bda6f741a50685b205485b1d6c6011df8a0129f897e2004c01244bb95b84bb419c8615b15f86011804c01240477e1c0525b126f68cfd05c00e105b8cf905895b233b8cea3398cd505200e1051414104e413232e9bca32d9bc26f110fe5657df96b914d8536959c038959632b6e99ba56e91ba36e81ba26e842a27df232a074831414cc5327dee329011c046012004514c43de40f503b8ca10398c9d02d8c990264061024404d00c40200388c8e3228c863208c7e31d8c7a56295865607dd255f957a55d7dcc0386e39b8d6e300385a696995a6169700e16945a4c48a24756921229f717dc048a0631f6f7db848a6e2a31c8c6db886e1e31700e0fdd3f6cfd93f563138c3e3129baa3105a116835a0403801296805a0050a00e230f3f4655c24989263f4db7d3f1db7b8c34fc100e1b7a3f01b773edcfaa3ed4fb43eccfb18c24fb07d95f607d904ef013004c013004c7d8df6212ec4bb0131b728c18fa56dc1b6e3e8a3048c0e3028c05b6a111df537d49f517d40169138167859dd676955e55600256736da4fa09ba62ff3e2db653e08f7f3de0f723db9f4d7d31f4b7d28f687d25f477d15f4301462f98be22f7954e552954255112d04c112f44bf00225503d5cf57953e2f68bd0f668bc4f638bbcf613d81b576d59f3d3d5c0087cf4f563d59b546d4e2eb8ba62e8038c08f7ce9f397ce04a912a1f37297a2e78b8c95a597565c6d3db4d8b9965b12304a5593404a95308112044f5121c48118b962e428022e38b88f506d2db4a5961b492219b48595804a012804a012a2e16d1db458b7e2dc6d0db4295125448b79b416d022dd5921648126d6515944f3b3cfe2d58b70f343cf8f3d3cedb3e6cf4f343c50f363cccf133cba2db8b6564e6cddb36124564d012804a3cac9bf3ca22d58b50f1d3c889803c822d36cccf1800e26e46cc1b2f8b440386cb4c7d3c180383c14efd00e22cf3c122ce00d40329b8e6e294f653c3bda2cc00d003400d1f207c85f2094e8ef53bd003400d003458e56382f7c47058dd6367c7c46d11b046b11aa53955ec44311a40550f789d72f349d72f34ef16c95b2711a04673bc0eec8b2db1d6c7cee900d163358c96317c6c3cf0f380480e716303b9e2ca3b94ee23b84ee08b09f187c5d62e116045894d653494cddd877622bf11584565711f16775ddd758b0453114c0647c55dd794c9b186c5c05201480523b7cedb8af8ecc39c5b148af62bc8aee2b76c462b48ae62b858984461fa96257c40ec158902bb01184457c3c0468adcebe20c22b33ad0eb33ac0eaf3ab0eab3aa80343a9cea63a94ea38ac22af3a7ce9e9b8161c586c43010bc817205db0610b842d0124048013004c05b4e953a44e8f39b5b013a30e8b3a28e896be4e883a1ce768aa9afd8ab0e7e39f4e7c39ee6df1fd1afa107885e10766de1070046011841a011804c586004839c4e7039b4e6a39922a78a9961339762a58a962a43970e5a396652f8a8e2a27bf8e543944e4c392ce497bea2a08a762988a59ef87bddae96ba0cc338ea52d94ad605580d6000e6c3f094a5ef47bd0bdc6b99ae538e0d3c38d9ae46b925280fa03e77bc95fb38d4e2c38d0e268a4ce3038bc03338b403334bdae100ce52551515c657e403338b000538ace278a400330014e223884d1e3878e1c7b507f51fa8e1b1fa80338a30e11383e5249b726db3834e0c00d80369489ad838222898a1ce0657b9ad7012436e01540493814dfb37d8df337bcdec6b45acf3790de43784dde3770d4d353497e373e285579d5e63738dce011d5e57ba023b01903c90f1c03400d22843748dd03730cdf0ba4dca3724dc80f103c30f083c101180490120051012c047371cdc236f0dba36d4db036b8daa8a0cda36b10d9d3669abe365dabb3658d9336462806ad4d8435f4d72359cd6089f0d47351cd59356227989ddede7b75aab6aa4cc3350651b94655d357415cd0e6c39a945deda7b69aa86a9cbdc34f8d3c34e5aa66a983930e4a5167b615c834e0d2e34dcd2689c8d3434c803634c003634bdaa300da51351515c6571403634b8005001c03689c0d2b349cd223484d1e3474d1b7b507f534687ea1fa803689b0d0d342a5129b666d8341cd0600cc0339441a9a340626933f8cfd33f5ecf012436e015404933f0cf66a59a956a4da9126a1a8e269ccf08991a8a898a2607b24c923248c92337404b012c04c013404d3368cd58975a856a1ccd03340897237004d013404c012c04b333cccb896ccc800d4c9d3258c9c893224f893a6d59b5004f014cc91324250989209de0cd4336011804800d004601180063300cbc896625832e0cb6895ccb288fe23e88f5a7e564d5a056a9eb77ad9eb500d223c88ec0349b466cf88ea23900d26cd9b3223888de4fe00d24fd93f1eb37aca4fb00d0cb088d6255699959a5665eb1014c31c0c6c313014e23531b403631ac036564d593015c0480c4c04a7ac0caf31a0c6732b8c6288b6231894e6ca9b266c89b1e252565d59656555947aa9ea900d031808681ca07a03170c5c03488b4c5d3295a7869dda7700c8c9d3258c9c893224f893a6d59b5004f014cc91324250989209de0cd4336011804800d004601180063224c83890e24231ecc798904c7488fe23e88f5a6f564d5a0567deb77ad9eb500d223c88ec0349b466cf88ea23900d26cd9b3223888de4fe00d24fd93f1eb37aca4fb00d0c6e88d6236699959a5665eb1014c31c0c6c313014e23531b403331ac033564d593015c0480c4c04a7ac0c6931a0c673198c6288b623188be6ca9b266c89b1e22e565d59656555947aa9ea900d031808681ca07a03170c5c03488b4c5d3141a5a6961a589b126c37a91ea393e9ea27a81e9d564158f002c00b002c00b002c00b563958d563958d563004656255873109a56205002893e64f89b09e9893de4f693d64f355f157c93c40480bf42fc7a59e9488a6228002c00b002c00b30ecc3830d8c35002d57855dd576889e22600a029d0bad57555d157300a0c34889622455c156f7a4d56e7a49e917a424ed7a39e8d93b0c3230c5a479b042de888556a6919a459b000467a242e70b95e8893acc2d30b26bf30a8c295594048012de83012002830a0c258875a4168f8c1e3074c12302cc08301da36300da3268c1a2e2ff8bfd2fecbf92fd4bf72fd0bf3002c00b2fb8be92fa4be72f94be4002e6be2f88be12f862172f78028689000b002c020006cbd42f44020006e4e6002da21687cbcb6855a1b88500150084bc4004802900480126841a0f9af400b0a982a579dc00b6839a0d9af000b6831a0b79d400b0a802a079d1e73002cbbf2ef8bb82edcbb3681cbaf2eb0ba92ea0ba700480292e80b9e2e719fe2e6cb992e5cb952e4cb919ade6b69ad554e5531540553400b002c00b002d54c002c00b002c00b002d9fd67f19fb008e4df67e99f967dd9f80a502930a48291008cb8b2e28b899ad26b39ac66b2552554879ad5478845e6a5519544550de69042c212550828e0a34b7d2decb792dda20e2dc0b6f882a20988224dd881e2068816204002c00b002c00b002d9f02dad9ef008d9ee012de60012402304e004b0470049008e6b0880c00b002e2022da22018800022007153c54ec0220070b64008402187fd539002de5b54e1537002cb602d80b5f008081167919e46795535008096f09c827101440200144b5d2d70b5a2d54b532d440172d419e1677c0172d359dd677152e005de5754b552c09a40172d2801787e4b46005cb3d2cf0b3a2cd66ae2cd8b3487c88202cc4b112cb8b282c90b232c821f12c68b1387c0b1687bde4d2214051221496f25bc0162c300162c2d9d32c0d9cd67459d02c026ac9aade4c792c24a93619cf6738afe2bf4248092004501159cc2be0aeb2b2cad12b90adf2b78adc2b68ad767219c72b50ad52b28ac92b221e267199c52b1cac708d4235012c04b2b14ac4002c0150054015935e6a978d99c39349e349341e3378ca4cf933804a78c5e2d78c24cd9331e2d2af8abd2af0abb87761dc876c17f068e1da87661d878a1e27002c0467898ab9875e1d528666a59a926a3874c1a3060800b541404501180460115e207881e1f0890015005401500540159329504540d9c054059be787821b5401e1d931417f014c053540004c01299bc53fc21453f8074002c04a00559bb66e99b966e19b766d94fa53e54fa53e4211084400b011404801180471fc48070114048011804701140482ab26a19a819b29a7a69d874a4be92f64bc66c19ad66bd9ae87419ad013019b08182050118047081269c2a90aa32a84aa09a68a9e2a74a9c005401500554f353ca4b978441fd002e4b800554ef07e004a002c1fc0328015784004807ec00b783c1fa07e401507e01f7014de0e78340152a08a652a5ca96066404f002c04907c0a9453b8a65011c1f4011d4ed9a64a92002d9a7873400b9a621cb873000b7825e08781c1ec0125e06013d9a287299a092d004f002d99e0054a8b2a24a872a18a842a0e1c96654a7f07501e053a5993871d991012004505fde0353a1e028714a7e29e801529dca7587121c329b0a6929a21c18700a6607501cd92b9dfd77f21be012004577fa4ad77f64ac298a1bd86f0a6129814e486e21ba86e5dfb77e9df992aa4a992a0a5e660197f071487a002d4e100541c4066400b070ddf70054a5b2968a592270918295e4a601200455380a560054015005401506f41bc06ec1ba77d804501181b8537c04a06dc01565e400b2954a5486dddf4002c1b5537a4a506ce4a401e000b77d418565dca5265d997529414dd01194dd65cc0cf01181af002c04904a8015002ca47002e69328666919a4268f002e68b92801a3927e49e002e49d927249b926a499002c015291ca46291400b9a30a4228fc00b9a38a3c28ec00b28e59679a34a3128619659a30a2a289e68b0011961002e1b686d66890055d9c002ddee2851ded77b000b92581986569959233649406514d321e805f2068a13924c00b20821b3284a68886c81910601de9064268777a2686063c18d924818b0626491924248f9a14a102818a05281000b280ca02208c00b923017e0130049002c012002c012002c012002c012002c0129a0a68186c61b086bc00b53254c7531400b002c00b00489f8002c0127781ddf002c0127779ddd7771ddb7769dd900049f6000648a000804b013004b011c9f5002c00b27bc9ee002c9ed27b14c265294c105c016f530004577509eb279c00b00489e5002c0122791947002c01299fe67e99f400b004804c0131943002c04b012c16d002c00b278400b004a67b002c01264fc9dc64f800b99e667a86b14bb002e488773804a012404a01180490120049004a1ab276c9d9228c9d81fd49d7002d4ba52e404552e016a0124131012004886a667822889d6002c00b002e1a826721a726809d326cc9d027349ca271c9c5201c048013004801200490130049270e1a5868e199868619f867a67699d400b057619d867193764d9dc70569dc6771404a055ddc426ca198002c9a826b89ac92049a726ac9a9269800b99c899c002c995264098b99c0986649d931000992f64b592b865266e259c9652584958258c961000e192254c003649c00b002c00b002d925002c00b649094299b618d002d92391fa47d76e1db7002d91f76d5db476cddb204c00c576c549c526c00b013800b24f493b24e9499862d49802ec00c003149776b5497048804f5259495002c8bc24d88cd226804a003000c646591824d48d92124048002c0c60318048012004d012400b645c92e24b492b24a266c2494923002c00b99aa6688626188644400c0031da7769a479769404a002e4788615da4860e665002c00c768dda291d9da1523800b0030917245891476807f32448911243890c91d490b225c8976414908241090223fc8fd23f266464208fb64148fa23d400b64088ef23b400b23ae663239d8fb239a17f238a662236000b23248c623108c185f617b22d48b385e617863d000c002d47f51fa47291c40d70031d98002c0d600318f3002dd9701200d5003000b85de17522b48aa63c800c22a18f1002c04602c400c51ed47b002c05803480d1012c00c0161d94229a65e22948a4003a65d228489f002c00c002c00b002c00b85be16e85b616c91be65c764a46e764646d91ae46991a2466919216b639d47151c5d8e002c04f013c0b90031d8d85ac898002c00e002c00e225400b003a65b996a16a85a000b003a1668596164858dd8a762400b51b146b51b146b02d40b4002c00b003a162224c00b0038890223e658995e655002e45b994e6529946650993e64e002e463918a461918245e917400b916d8d663558d121fd8d421f664d634487b1fcc00b21e087421cc87075ec04d0130084020c04d002c00b003000b0032160219c00b003215f8578860002c00c75e545b75e145a01e400b0032458915e45675d0073002c00c217400c216400c9930853214400b2134847002c00c8574844210400b003083c20dc83220c400b20b000b75b882820ac82a209615b2088810203880d62f48011ff87fb1fe47f71fb6455855e156002c00c

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (14*i)) &&& 16383

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 16383) ||| (unpackChildren k (bits >>> 14) <<< 20)

private def growthGroup0Data : ℕ := 0x208a4d2712c8c4e3c998ae6

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (9*i)) &&& 511

private def growthGroup1Data : ℕ := 0x80400021c08010000870100800023c04010000870004402001c00050000870004800003c0000c000390000400021c01010000870004400009c0000a000820004400001c0000c0020900003000024000600000f0001400001c0000a000220000c00009c00006000404000000007c400000001f0000c01001c00030004070210000007c080400001f0401000007c005000001f0030000007e004000001f4010000007c00031000072010000007c008400001f1001000007c014000001f0801000007c006000001f2001000007c044000001f1010000007c204000001f4001000007c104000001f8001000007c002400001f0101000007c010400001f0081000007c00030004870005000007c00006200000000c00021c00006010000082000007c00030000470003000007c0003000007

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (42*i)) &&& 4398046511103

private def growthGroup2Data : ℕ := 0x71250c1a8ab7368f84a71

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (5*i)) &&& 31

private def growthGroup3Data : ℕ := 0x8545cc01490a8539cc0136890149cc014e4a98f28f01498e00e1f4511a0a011cd05105731f58d31af24b01298a01264c014913013da81e25930149e80129880129c81af1f225e5f30131f41f1dee0145f41f1dec01257400d9b2011d9119fd910130b119fdd10144b11efdf11931481af1f10125920125ec0145cf01190a0125f40148b121e9d3190491157091011891011c91011d130125ca2044d301452b225cb3013d4c226d8a226e2a1e8951226d2b013591013c8a01362a1cf1531ce953209d53013d8b61952e61992b61952c01148c014e4c01364c01362c014e4e014e2e01362e014a2e2f7c8e1e512e01494e2f714e614d2e986d8e1e3e2e01294c1e158e01294e1e21cc2a41a90149b201298e014d31013d48012a2e014c8a01194e1e08d3013db11758d32a422a20722b20724b0145d4013532013d2b013d691de2532a4169014672011dab013e4e014e330ced2e18950a60aa4a01452e01312c00d88983898e8389cc013cb30800d100d9b12a424a00e10e0119890119d0014d2c2995323855cb38558b0135930135d31d658e1d65cc83658e6055698361cc0135e8605d693eb1c93eb189014d933eb09325e193011d9301458e011d891d39d3011dcc014491066d931d29d20119cc0565922b01491d18d40135891d10d40135c901458b0131cb0128d10119910145c800e1121cf173267dcc1ce97320558e01216c01156e25e0d31fd5d0206e2e20566e25e1334d596d4d514c00e1d322f9f001189038c8f30154eb0154ea1ca5af33c6271c9db034262700e1d201566a01566c013d4d0e0e53012e934cd96d0124f301561321896d828e930ba6930124b41c356d0155ed0de69306d0cd06d14d1fd4f333c54734254701196d016a07012607050de7390de70121e70128ed0155f20134f10d95ab013e0f0134aa012a32011c94013dd1013df124618a0918cc4c514c25e1f300e56c26a5d33234ec2048ee5f49d138c9673235f2269d4c013e4a32358a3235d2013dca01154c013e7201466a01464a01258a0145ea38c98a00e1b003c63203c61303c63303c612269d3101461332351100e1b1011a0c01256f21c892011d4e02449201294f01356f013d6a01256e01260a21e9b30120d11fa9920130d2013cd224256e24258e01316a01318a2186510130d401196800e5d301252a01252801212a00e22d014cd000e5d200e5d4012d7200e22c0129d449c6723eb148014ccc01218d236948977d721755721754d4014931011e09011de9236a0a2369e82369ea014d8a5de9480145aa1a6d8d1a6dac20b592011613011614011df4089c9208989220b5b220b492013cb4236a083eb2680115f4429612014a4a012968236a4a236a6a32350c00d96a45c21348d8d08108cf810cd0011893011e512b00cc014df321252f014528014cd4014d33014972014de800e20d00e209014de9014cb1014cb20149e9014a7208d933014971013d71011648014d49014a54011d2f0125092f350f013d0f2f3511014a14014d53014d740121e900e1140144b40145f20531920132090126091fcdcf2a09a91818b222690a014d48014d0a0329480130b30124b3014a0900e109014dd4014cb4014e2901492f0121280115ca01323201312e299e300131c9196932014dd31961b325e1b1192cd318e8d30148b22f7db1011e6800e2132fd5330148ce19352c19358a0149c8013e8801318800e20c01289401898a3eb0cf01464801251301493401498a01194c01450f014d0f01264818f5f300e211342cd201192c0125880149d400e12f011e0c01453101453000d974013d89011d4c1fd491013d88342d4c014cce0131e80120b301254c459493014d30189e1326a5ec0101d3014d890125721f927001164f00e1e90128b400e1f201212e00e12c00e13100e5931865b320816e2a7da92b00ae00e1b30119710119b4011994011d541841cb00e1eb011953014953012d130145530144ca013dc8012d28013e6b0135ca0149480144cd014a6b0135c8226dca3855c822adca342dc822adcd342dcc014552011d0c0148d401190c342d883235aa011d4d17a114236a48236a4c17c24a17c24d236988013d5101491100f4ca00f528011e13446d7327ddd3013caa22acb32369d301194d22adaa226daa0148ca0148cd013d28013d2c385588013d52013cd3014912014533012d5200f4d200f532013db2014933012cd3013d3317457225e1cc012d3201354c96566d01314c01226c01320c96526d171dd2012d3325bd6c0122110145730145d301217101157000e110012092269cd20219f4011dcb012172011d7001356c25e4d325bdcb01461201463200e1131fd59201208f012a920124af20b671123cd24378d20aadaf0aadb0011cb10144d3011e8c0124b0012a9101248f01249001160f0121f0012d4d167daf167db020a54b16716f16717022014d012df001290b0135b415b69301290d00e1d401357401354b432d31123d310a6e72236913014a33236993013d0b0115ab1629530149ab01458801499201451101499100e1d10135b2014951224a5022c63220ba514221d001365122c50b1fa50d01216d0121ab22c5f222c61221c9ed21ca2d21ca4d21ca6d5b79895b758900e9945b6988014d94014d54012974011d092afd09012c88153154014db2014db1012971012da9014e71014e34014e2d014e4d27de0e014e880148d315009301310f01190901488815609301152801306e01328901246f01414e154a88012954154093011d28014232011928014993014d091525ee1525cf3eb12807b67123d9322ab512014a5324289101498801225401492801150901262e242a11209d0f014db3297e530149b3012e2e012e0e0121b409f9f40121b30121f33eb1303eb13100e0b40119cb14b8d301218821e8930125691fce4f0125c801264f01256801321401248e209dcf20a5ab22016d0131cf01348e01328b01354f0135940131eb012d7301148e011c8e0121a8012d6f012dd020b9511fcd93014a080125940125932f7d2801490f014a51012173014a711fd17201308e01496d012d70014da800e0b2012e681fd5f31fd1f22fd6482fd6282fd6082fd5e82fd653014a130131910131940131930115112f36282f7e280115102f7e082f7d9313cc920149f213c593090df213bc920149d213b593209dd213ac92014a3213a593090e32118092139892014df2139092014dd2138892014e3207d8920df98913108c130c8c014e2c136c8c01322c0a7193209d73206c923e653100d92c3e591100d90c014909014d2800e993012091011dd0011df00135d0013650011d6c0131f001156c0136300145f00145d00146500131ec0131cc01262c13018b0145cb09798b01324c097d8b01198b00e0ae00e0b001316c01256c01326c01266c25e16c12a98b26a56c01313225e56c01196c12b9ac0135ec09c5ac0135f1011d720145eb95398d9535ac01350b01310e01362b2055f324756e05ddae011d4f01218e05dd8e12758d05dd90011d8d01458d0145af01458f0145b33cd5b00146301251ac05ddb005ddac0144d2014534012d6d0135f41fc9d30145ac00e0ac0114cf00e0b30121ac01456c012dac012e330135f3014a340136131fa9f300e0ab11d94d11cd4d11d96d11cd6d11ee6d11d94e11e66d11cd4e11de6d11d96e00dc8711d26d11cd6e00dc880148d00148cf94e4ee0154cf0122500122080125e8011e480116280120947c78887c74870118941019f1118dd2350a670b76500150d3014a120154cd0156120154d001548820b9d20114d301490758b4870154d40115880154ce00cc870151870154480149a827dda82f7dc80131b40120ed012e5400d89320b4d2013e13209c4f21e9931fa8d301244f0126140124941fd0d21101f3386591012df301529301522b01520b0125e210e0d322004f23644f01244d012cee0130ed013ccd2055ae01360f013df022ad6f21c950013c92013c93012d6e01214f013df4013de800cc92109a130115ae0124d3012dcf00d1730124d1013092011d500150d201c613205c4e106c5022adee0124d201204e012c4e2475ae1fd6110150cd104df321c84b20504b011db41019cd1039cd01550e01290e0154ed01490d01496801496701490e0128ee0154ee0155673949ae10090e0148941001cd01489038f9ae38f9e7012dc738f9a70124ce0155f300d15135084a35084b38c84701516a013554013e87013e8201368757f688013c4a013d42013e34013e140114ea0114eb013d0a01484a01484b01513201544a01544b33d653388e3201554720454b0121eb0149540121ea013e5400d15301357200cd92013e3337de3237c65301169300cc8800d888011a540114f204c8e8011e47011a67011e54014651011e530118d30f20d2012a340f18d1011a5300d928201e6f201e7028826c28826d0146700122700146713698f3011dac07921100d9330115f30114d10ece11012a11033611361d120119f200d1d436151300d92701460c01322e3424d10115f10119d12b48d135084c35084d011914011e710122710116500151ac0695ac014687014682012e87012da2012e82012a88012a87572e8801444c0146340146140114ec0114ed01148701484c01484d01450c01517201544c01544d011a3333fc4734a093012087015490348e3201558721898d011ded011e0d01224d0148931fa58d0149940121ec012a8c01465400d193012e7200d93201563421861333edd30120f40dd1d20116320dc9d40126340dc1d401265401548701548f0145ec0144ef0144f33394f200d1b4338cf301454c0d9568012e8b0281c8012e710135680131c801364e00d0cf01324b00d0d201324e00d0d332f5b32080712054722a7c6924246a23646a1fc4711fcc72299c69011dc332d232013d930119ae012db100d97300d972013d8a218a32014c8d013c8d299489011e29011e2a011892011c9220b51324608a011d14269c8c267c8c014c8c013c8c25e632205c8d25e08c014591011db0011d900ccd9320b4913211b32080b12054b22a7ca92424aa2364aa1fc4b11fccb2299ca90126891fc9cf011dc525e5b331de32013daa014daa00d0ea014d71011e690c7914011e8a205d93014c92014e902a41c900cd73013d11014d1422724a2a41131fa93300d0e900cd721fd650011a140119f401299301198a01296a01262f22012d56152e209d2e56152d0c14d40095540121f4201e5001284e012194205c4d01252700b98f01492e01253000ad33005933012ced0130ee0125cf011d6e205d0d205d0e011e8f0124f40344f4011a900bb8f4012d8f09d4ed09d4ee0121900129f40128d41fa8b30b98b3011cb20121930084ae2248d3013270209d0e00a0ae0120d02248d2201e2f012cd223716a22154b01196a0134cb00b53301358b207193012d9101368201158f01223301520e01223201222e011e700118d401324f002d4220544e0b1e500132900b162f01328f00ac4e1fc59105e1930070af012651012cf4008d31011e6e012d940118d20119922f59100151b10ada5322150b01190b205dcd006cb323da680081280130f301250d01320f1fa9530115f0012e0f0125ed01298b2215ab2215cb0a918b0a8d8b0129aa0129ca012a54011ccf00a4b300a4b400493301258f209e1221c9ab0a5d8b012dab00a4b00131ed0125b40121d479ca3379c63379be3379c2331fd1d01fa5f2012d14002d5401318f011a50209daf0098b40090b40070b40094b4006cb41fd5d1012dd30124cd0135f00131d305e0f4012db309d0f4014574012db201264d0131d20125cc205dcf205dd301328d012dae011e3454d0cb012dec01451400812c1f92501f923001220d011a0e012e0d011a13205e720130ce007cb3007cb101320d011e4d012dcd011a4e01358e01464b01462b014582013562201d110951130114cb21e51321e9530118cc09515325bd8b094970209cae209d700125d00139100119540121ee0115ee0115cf0130ae0131d10132110139110125d4012113002db3209e0e0125d20131d00151cd011a340131130131110144cc011e32002d020145120151cc201d8f2881ac01258d0125ac012ded201daf0129ea01298d0129ac1fd2502b022c2afe2d1f91532249d12acdd10121cd0119ac01198d01452c0119341faa13013212013250013233013271014dea0131ea014d10014d12013d10085e2e085e6e01158a01162e01166e2a7d120125110125100841ea0125142365ca2365cf0129940821ca01314f01326a0821cf01266a2425ea011dae013d4e013dee0809b4012552242633013e09011a6a012a5353c249012549011a490119c9012a49013de9013cf0014e12206e721faa12201d4f0121ae01192a0118f3013d1401192f0125d30125ea0054b4002d732365ea013d12013d30011550014d50011df301224a0121b2012269011d310124f2011d1201312f014dcf05fcf30118cf0124cf0121cf01152f0755d30115d2011d301fa9d21fa9320115d0011630011e11011e30011dd1072d33012132013d13013cf10119ca013cf2011a32225dca0465ca0709cf011a8f0115b2011dc9013cca0115901fa9131fa8f30301120300f201267001313301320e206e50012e700120f301212f0054b006c0d31fc62f0124ee01452d012d2c218593002d7425e1ac002d6e038df3012d4c28820c012e8c01454d002d72206cf3209cf30124f106793324764e0118f2209d30011d8e062930012a9392569301158e201d130115932185d101250f201d53205532209d2f063932011e8e063133011a8e06292f01268e06213001228e01253403360f0054af0054b3209d52002d71011cf3247533002d700131b2002ced011972011d5101292e01312d0131cd011551002cee01264e01266e01311005c670201e4f011533011534002cf00129ae017dd3011634011cd20119932200d02200cf01268d0048b20119d301199001252f24755301153000415321e8d3038cd32475932475f30114ce01198e0119ee0129d30048ac012914011913011e90012ccd012934011933011a72011e910125910131ee0145cc0521510521b100461301367201356e22c4d21f91930121500119cf0115cb0125710138f4003dab003dcb1fce32011a51236a33011dd20119d21faa320115b3218653011d4b0115b1011671011e72002cd2011dd31faa33218671013d3404a9f001254e206e0f011e0f012630013dea013d5001350a02e4a30030ab01220b011d520030b40030b20120f0011a121fa9d3225e53011a8a0030aa225d530119112425f1011df101155221e4f30030b10130aa23656a0030ae01251201260e01250e0124aa011573011932011db3013e530411d322716a03c0b00405b3201d2f0114b00119f1012192011e2f23da5301386f201cb323a51221c55303c4b203d4b303c4f0201dcf0120af03c5b3209dee0030a3236a530119732348f10119b00119af0119f00115910125af01153101211001222a0125d120b65122fa3022162b22d1f0013cf322c94b012cf321ca2b013dd3013dd20361d401260f012e2b01210b013570034dd401220f012daf01222f011a740121d301194f01228f011d1001166d011d3201194b226d6a1fd630002cd0002cd1030db4013df203056a01368a011a92002ccb01213402f230011690011dca011952002cca20822e206e0e20826e003194012d74013134206e4e0031931fa9b30135cf002cd4012deb02adcb012e6b0135cd012a4b029dcb01326b012e6d01266f0139ed011a6d011a6f002cd301316d01266d0275ed01326d01366b01326e0139cb011a6b01396e011a6e013514205e4d2201ed1fcdaf20524e21c9cb011a2b2051cb205ded012d340125ab20556e209d6e012a4f0139af01316e0135cb0135ab012e2f012e4f01390f01312b01164b01166b0121cb2185b301226d01228d011cf0206e1201213101d93101224e011cf2011e50012a50011dd40125ae011d110034ae012a70011a71011a9120b65301a63001164d0121ed012611002ccf1fd2330116512051ae0125ee0125eb2051af201e0f0115710115531fd1d31fc57301254f0030ad002ccd1faa720115d1

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (24*i)) &&& 16777215

private def growthGroup4Data : ℕ := 0xa9b21d564c514d8a198686b98f1eeb32e6385a88ca7595416b29d6393130984be70974c606982e8c12d9d316cc4477cc59350e90ea72a12050ed321f1a23a93c12f78f74805a9c3dbbc16a50f68850b903d9ac62b40254850a903184942840c15250990214c542442846b18ea2ea0add4053a7f174fa0e9dadd3a53a73174e20e9b2dd3553a69174ce03d3c9d2f930d8b5049521729d2e7281eb90b163d2c87a493a5ac74adc19aac4cf5a80eb74aa0a02ae4285a8070909e09f4c14008cc451153269fec464388f0ee1e1623c7458527041b11e29229d246c18b092c1e118c263864270f06e1e05c9f6be4218077ca1e0122c6293e88cc3310d3e53a2c077f48efc94f8921a7add10530871610a2e87c53dc8cc31161022c1fc477988eeea1da123bb2a0f0641dec9d0a42ed2982c9b057306e14e8031cfb7482724f2943a72873e6304d2609649e2ca60e92786e609249e0b1823939e4a4ef940cda982090e7ce73b943b3401fa802c691d9529dac13b488ec91158e40f34981e8303b04eba0e76c93ab530352606e43b1c076040ebe81d55032d2054d4c1aa9835243a9a0138405748739a49b4a1ce59480c912f24298482ba58270b90112e71c980e58ea1307027202ad3904825eb4e3980843938c48e98b737643a5ac7495a70ea73720442a53848b0171900129c0c180a80adeb601a47ff2537c4b9b507365628f242d64b9ac98fe1e509a04bc88a611047203a02c3ab59036c1626239fc4a23426d6b1cf649b42c5b590e7724d996e69bd36488e731734969b0c073884e72b9ce169aec837f926b7209364e68ad3588099301cc973023473154c06c4d496e65b535053994c4d39e9a6ca60094167273220e63c13488416b24d1969a2b60b16a686a731992fe4e0a78267f01c8e099ebd7e68267671c89e99cb5cc090e4321c817052b60a3985d330de66e5d35cb969124772d5ae59b532c6c13ad826e6994c532894bed21925b04aad3248b95b24c7e2990adcac6b9551729e40209d31c8a637282464307c416988c1f27285e381cc7029848cc1bf54e4d313107a61f1820e236d3930c72fa315f41cbe7b93085392cc1bdd8e4ac46f650c64a0f722379b1c928a5fea72518e49b09a753922a7241497a3d2f8525eec723de3783c34a3b91d14bc94e46b23e3540f6a81e94be3b12ec63b80c1ba18973a86e850dcea1b998972a92e4625c6e1b960970c17bb8a590e7221c372286e152f7524b69496cb06e3725af05ee622a1385a370d36e5ee202f4397b78259f15eda4966c5c8691300e4b29c964c12989258f15ed62962c1c848b90b181d2503aca0739257ed4af9e95ec207282576b4ae9e95cc20718256d110b15038452b46a566e71fe0958ad2b0738fd04aba436d4a3db62556e81b9c954b9c798a54ee71e22bd6392a454bcce5ead41824c42250daca4a79494eaa06b7105aa0aea036ac129360bd120aea236ac492f638e2a071a0e39a9c727036ea5e964366282db4039084a2900a8283179c0b70816debce4051c48b8a91b1d2361a46c248d7d01af9ebcbcd7969af1af19f2010d3d27862f2ac49d9abca3579280579349c9e3604062592f212816a102dce3cf82f1b249aa4bc4c9268902d321ae2502ba451392f0d2198a416ca525b7c79ad4979a92ec854c924b70718652eec577a8b8c115dd64bbd49254824a718f1e2928ca5d59249f197522926c63c58aeeb1716e2924bd2488248f1812a2922ca5d2924872812652e8c9c5a60d4311a69a88fb069a60d32f5dbdf0214069882edd09c861021c1234438b0a80e5e918c60418a45e81a494e2ba43809c08135da121cc4d2264244a80e012bb1a176240d0f25d85ee283d2208a43f25d424342c921c48d0cf4869090ca9c4e7a42e948592b733d2148a427280e24908c5c4d8a41f180d620382576048d04f712d301a4468088cfe847f62902a120441100948090458252004a3fed47fa433f4975e88909014360067211f1523eec47da11d8c11ec6a3e6a3b91e451b11f07a3df05d4e08f6b10146a3cb047aa0ba8c11e880cf7019ea21c13e3ae8179a8476dee1ec4ac04955a92ca52443251dc82e99070ea28ec2467548ce8919cd2ba5c867072e94980a243374066d42e9325d2211d4411cc42396a19aa032d4a0269238ea70e62e1bc51c480ccf1199a1012c25c08237b046f200654602484047046e903f9291b47954a846d9032fa88d942367296fa48d8b865d7a35ea46b9e8d6c865c92356846a94e19ca0219386128e7d8329451a440ca2a46892ba22463962e86c80752e16a119c4b858c466908cca86477232e970a52322c639a4a3271464a43204863e9231e818f148c6a118c40c76a323511caa67164ae6cf5cd9d1c931c1e80fc8818e10594a063743839118cd12dea11727a2f6f45ea0e0c408da4112e82371044e207f774710c267d08b7c172960ab539c560594a9c166470b0704e2e0841c1288adac18a9831424629986ce9139188afc515d5134e9457a41c6c8626922b6945694e07b115880c450455928aab91548b81b145498b914914e7229e92ae928a6c061f8a2969702948a4a0e6b62284a702228a2bc61d79458826a143fb3114041046c44f9089ba5c0640c37244e92e02c171d6ae3cd8e0da42f3817c74b73296e252dbca5b690394b18396306ac60c5ae3725c6a4b8cc97189224e817ed440aa111a40bf284489040bb055a50bd081569a2f43111c50becc0d2a62f2a88ab53fdb27fb24ff54a7148ce2719c4622eeac5db58b10b175971b1aa3696c6d0d5bf98b7eb1108537dcd44194b7d356f962df0c0d0984cfb11005adeee6d39ab7b356f568b8b21712487ca9be76a1dea6fa5adf4350f4621e6d17022268310f060b7f16f99a2dcb270a721d2e267d4646a9be2921cea20bd82da3c8bf821c70438a202d44f39501692147a4247c90dc64e04c9c1981474634d521af1168a286ac63548a1a689c119381a1be07b7c106f7dedefc056d9cdfc8123e31a8b234b6103ab1645e2c8c10c492dcf25baa2b74c56e889100b9609efd4bdfa57c690f163631a33dbd8837af242da0deb410b4837ab242ca0dea448be42dc3042ba0de9c50ac82dc104291e854ad0147a14cb16164852c855a9214706f4624ef2d0814213e84279684eb109c6b79d14269084cad0986212ed6f36084aad09462126d6f31c843b90905a11ed6f2de846ad08c6b794f4229c844bc57f78afd05b7e02bdad0845a106d15e9c4cbb90805a0fec41f9883eb5bc9720f6b41e9883cb5bc874af8815a922a9265704ad9f25b3a42ad3855a7a0df06ee6337c3485e88aa486ed64fc5ce34082d9317e1a22a23c24688a88e4189e25dbdbb48b7670417a337ac5f839b76524151119e450578a0ad05af6282ac5bb08c67a95b025199410507b75d02f7d0826a256b42096995a9242f356bb4ad74814b60296c66ef6a087210b253763504092d6f29bb9a52fa103c41400840e92500250368a06f27de6481ac96b49206706e7a2818a102e4205e940b92413adb9d1b739120710814a10287204f214a24812c23258204636e6e0810a452c82d62914a5080ea1b9a4203696e652b58205294a02e36e62080aa0528810c304049f1923db979201e8015d0806a40574a016340290804a08154a00e3401907c4a4a674953e95aa90b56a16a842d5685a590026a5b8989ff72114647fca0ff879fef2146647faa0ff479fe7114622b464d68b9bed937dade7f6bc51779fd6f05e1e28b3c5157ad1523f99e7f2c851490fe682125c413a451070a1f0084e118a3cfdc6b70af3f69adc1bdb8168a1683f590283b5b7f68fd2812290b3f34fd068a0b03f39a282c5b7c89f972102a47e4a0fc880a091208903fb38fc471f872039a52ad3a55871f7ef6de607dec84bb91f76f13f607dcb8fb89032723ed90dbb34fab79f5af3eca0b3d49f66836eb13eb9c27d39f60800a686dd22db9a1f5e73ebae3e99c0b4b9b71836df128112223a4155989b490546626c325554b6cec3e69026ba04d689f2e91355226a44f9493e9d23e4a27c8c9672913a2e3e3904bca0f8c492f296d9860290c81b49f0f13e1a42044967191f0686d9247c0a0f8040774c3df907bea4f7c49ef6d8bf5a7bcac1cd61eee83dd927bab62fc69ee6b073d87b8a62fb69edeb133d917d34f6c5899cc0a058266b04cc64aa8b1321917930f6470974f3d898063bc0c7745d6f3d796daab09a759eb6b12c984bcacf585b6a0c12c562582cf548be7923d496f9db84a458946b0899679c3cf4c7b68cf128a07a4bc0d281e8ef6d11e24fc0f447892af3d09e24f3d6507ac9ef285ca51014f3c8b67f22870a79cb0807689330125ded9e144938134e53cc90798b8f3079e5f06cee116dc5b3a9367323ca8a794b048e7b66af2881879294f249091b2592de7909448b6b668f5925e02894f1c28916c122a46d7b004b29e2e53c59a78ac44898943053c490788bcf107b66301219645f2c8495ac8ab3c2a0242c9b2e91e0ef120e477eb0eff69e00f3c096403ac7f35890523bfa0d9640efc83657120a562403847f708fce11f5d16639b2a6b652e11c9c238b9b2571dde23bb9a776c1b238b645023d846608a538108bf23b9843fa3cee41117cf116e2770bdb1b8458503b78476ea8edc5b62cf3b69476cbe6e17889ab205d6b152db15888990112e4768b4ed072c5323b39a766b962989d96a3b29ef893db13910c4b1129ed893c449900aea1121c2224c0df90884f6c41e75ebdb0f9087d210f6421e48eb871d6f210ee440a884396be1923aca0d874562089d38f8ac9c74cb4e976c55cd6c320d853c34e6903cd8ac23157c4ea47b61113a8a0d83c443498866d6c21ed83c08157360b15852274cb83a679d2ee0e9a021544e946b606e3a49621440e9011408d3a394746ac8276b600a39d971552e2ac5b5fea6bfa2d7e48e8471d07209b24740b842281cfef10862d7dc841e903bf11081cb0b488271105ea20b5673ab9af879ce6f39ca220c44e6679cdea39b964d034e6c51cd6b2681c734a8e687cdbaf105dad7bbc26259cc673989620b2daf691040b6bd64b094df028902ad0120472cc4e5893e03294b9c2063840b71ca715836220138e506b5e2e393a4200c8b7f41c970392a2b0644e4840228f0fe5c71f1daef382f07012ce4401ce40787faf064dc0261c3fb387f070fdceafea004d11c6f08a560d7240e3479c6708a5200279def088fc8a38b9ed70c1ae281c4cf38a9f148bc38b58716a2680e712c1adf807c510f86470c3ce207b5bd057de070ea95f651c34b0f814afaac04f1451cf385941c12c04d411528384901efa8e1041038a9b7221ee1c95639c1270f6e2f7645ad98abde72070eaf72ce0411c06738090700b5ad66abda8948586fea8dfc90479237e846fcc0df8807af1948246fa89ad5880be837c84d6a443d59046c837b846f6c5ad389bd6237aa2d69443d2435a126b3a46f29c82d41bc62378a41e848de08b59b10f350d66455ea8b597157222af4c55e8885451011c4af248dd49078b2373506e8887f141a1826b2240250897d41b96725f90f73cdee6902627371846e29cdc471b86f6b1de6e088dc071b7ef36f9e6dec03b081b76236bce6dc88db839b6ee36d9e1e03cdb411b66736c9c6d8bc3bf79b5e2220186d688dac71b56f0ef9e6d488da871b4ef0b7de1564dac67b58af368846d0c9ee392bb9136798d61b5ac28ca3f12185cd60443ba8bdc516af5cd5d4651e8bdc716ae221bd44d90745030361e21d8c4d8682bb52362a01da443b180762f08964112c422599b0623608e6c09cd8059afec35f98d5a3cd7c11af6b35e986bcb0d786b566d35da41d848d7439ae72947246b888d7039ade735b9b13eb4d6c93dbf235a5e6b4b8d689075f2359846b29cd6451ac6c358986b0b43ae69abe2357946aeb43ad684673355146a9aa27b11aae2355946aab43ac69a9f2353a46a8b823370756e575a4aec4804611a97108ce26a4b4d48884cf1351946a2b43aa6875270ea0e0291d5cb4009620e61069ec227481a76834ea01ca41aa681a6ef34da1139c1ed688fc8c7b562698bdaa3835490571206933cd2c88715189bde1c5b438b606df31fcce692c1aa18071110e1e468bbcd207b5410570a04eda0d1c62b82c3465a1c3315c0680a2289b9e68ab038269a20c2ddd811330d104110cc3439003430a184134e80145136cc4048386fa7340ce6811c37c8bda110dee2d4dc55ba386f2f0144e67eb43788b532e0dda6adcc55b8799eec55b58d4c34045399e6c0aa981b39c049399ded8995e672c4368899c8f56c641b3bcce8786d510da1e1b438367906cf10d9e61b340364806bb023d8e3f51ccdc399b680d8e066c9ccd8419aeb6a25d28738cd47b51110d7d6d4345a8489162a3338e666a8ccc59050c6a0ce664c55738998e76a0a01a69da81386b870128ed401c0473b4ff09431f285ba50a99976c32e9c65cc43518996ec0d41c65ab03507809e320b5912b395ab8c4aae8945d12a3da7d91955069f241a645a7b8994ef329a01a5c5a7a5194633289e650bcca0834f31312466228cc967c4a100d262f61a9ec248690a0d1d312641ebe53d7a9246120231e24a7991ef892e019d4405150678a0ced2ad339a758066929415f2823832874a07332098640b8c808864f131fa2d3a489df618dec31e98192b8c786064af013cad39c881564480e56922d37487f4734db220b5d11b38c6c4aab2a31aa4189ca22b74468f88cdf1193da63913a30317a13633c2ad934c526985218cc4c5c4913896979418a487f54950492779ed2ec4c54798a700c4a2548240e37b4b8a3138a626bcc4c798970696e262494c487988f06966062294c4471886f695deac34de9c93d3720c264f4d49e999060f230e96d28c40eb7186eb693e2d26c5a4c8b490f55b211111c020105d5321794f4329a4453486a690a0f432e4ea5984ef309a110fc0c247c43d07a020610ac2d75983eb0b516d1e2cc1c44438d558a448eac7f65982ea305961692cc1451826b68ee2608a221a6981f10b42240888c0c5b475230290604b5a397b470b30190166b4c046aabee68d20600b42ca717fed5575c48ea0bfc40590d2fe9016334bf840588d2fd91273b40464345af2fc905f8b42c3797ded0b05c5f6a0bec517d6b2fa9ad15c4be851194b68aa05edb4be0797c6868a1ed13c82be7b44d0013105eda15596809480ae9cd11bcbd8417aeb0ae5615c4002a1344512f49615ac4bcc5aab0868810d0f2004943439168550d0d39a198855ee042dad09c5a1469786a684561512c886585430682945dea8bbc597772939645dcc64e38b404b2ed8e5dac221281746b2ec945d3acbb08b40d12eb8e5d6c555189756a2ea96d02c9a0391742a2e996d0240ba48b40310a5d64492da008973e82e7185ceb19fe733fed2e6945c9acb9851722b2e59535dacb9454d74b9ae5614b4a6b85852b20a5a614b442959852b19ad23359c66b18bcdd32e19e1323d9ed78520e79b265c0c007183cd132df9e1143cb7c516e0b2de945b7acb7854420b1fa5a5baaa20f5b3e9167ce20a1359f28c418b882d61413802612a7f12249acf6b99ec7b3d5209f24cf3c99e6916c6c2d89926d4014c6b3c8f54d5e139b0b43596b6b87f565acb21fc616aed09b1c135b4b54643f6c678d85a7b19db643f4b09a9c13431e5861696c06dda5a4acb44604cf30999c5a2ac266604cac2d0970fbbcb40684c6e0985a1314cb3c69676e6765e59cbcb348028d0098210f9c0b347aa4f00975c12e38b302965ec2c3da59694b2c59656e2ca9ea934004a6164e52c99c592bc25b81628e2c89c590bc25891626e675a458ead9d561636b6751858cbc2588162eb0965812c4425659626f87bde4b7acb102961ec2c39c586bd524815e6787b8e584acb089049322c196582c8250915f8b2be8e580c824f92a3c7091a4124c00e4815f72091e4a8d2c2469c3ceb672e2a8c4824590092567296578c4241895dec2bba212144aec9048322ba9ace4bcae88aa2b108e9e11c3c01c115c6c2b89e570bd514804810006c456e88997795b6f2b56056c88ad87847f02b59e11f4023d815a620192002288ad06959ef2b39ea894023a804710006450f2361e1643c5108cd83f9b49ff4158672b092ce228231980a29012d2115c022a804530060a0409319c28156f00896055ac01ad81566c0121844930ab0804472087a410ec80474b36b187460f0dc08d953c3308746203eb89095113492a894409299ac5104090131252d28a5e80fe6a784e0f05c404a481953873d254aa64b7903eb107a22cd4288495009e92a3a00f4401ee503db22a29eccec0a887b339187192542b99917b3370666a202425996903c896651e53da998d9025ea04e1ecc62598b83315129d9ecc4c0a747b3111076de538c14e78330f129ba20ecc417f7c384a074de0e93d9868330b1012530dfbc045494c6f539a4cbf461ba73bf6e011920e344a5c9037f2201d43f8a8a58514acf295940df3c1b66a9bd204766a6ec87ea8019f229398cb8b8a4c6b2e0e292a20d744a488835b165ae2449b0a4461486d06b22520b8a408a9b7128f9c51ec54da8b2c9065aa00d434a318146f15366251ab091d629aec26a584bc30a308a9b1128ba40d4c8a2c61040c06a18514b0a28832c702899a512c196281446c1fd58510c81a790096c287a40d248a1c610c4c28698417341a38905cc1fa58cb03995b7492b31fd5d0d9441847140f00605ecab38a0879417053422504c817f9491af9a0e0500c0a0381040e05fa240db8a008026f127f904fea5953502ecd2475a4fcb817d73bb10012d1245409f46b2a0f27ca2ca7c49f07329cf65362ca5b94c273294e27a964f4ac9e86b292e27996ca3bd9487ccf8f52fe2a5fca67b53283220b5e416c21ae6c358d276a2097488ca4100e801210c9eb41656b279164ee2c9d4490a8139ee2739cc9cbc9cc71396e64e204e4b89c8702c512719c0b13816170fc8e866604e0b94b589360e260204dcc49af72962e0579c416b619a8a961126da4ee1489b46104ec1fa9c4d8b49b08135f152be44d6c61978934d026aa2ee0c40496134ec011584d2c41568b26b1268983f9309a060fe2f011d83f9b099a79194e05560a5740998800af0265a0098c099469326e264a04c8c59348931ed2639a4c6bc98c93b7b22629a4c4bc9888b26712605a4c2bd932813071054a20a8c54ac892ff1015e24bec4131892f6f25ea10cac004660098c25d984bab8974792e7064c22c9744967832591014564b2c192a612d6b258184b4ac84260fd51259a2a54449648a94f1258a2c94c4960581e2c257a40a54895c90293264a2240a2c958812af1528e20a3c49547028af2549c4a8bc14480fe4e2539c4a6bc14379294f251d64a4c219081036b2519c4a2bc9448324d11fc9123e4013b40274304e62099c991d50250b646d4093a8126802490048e03f9bc11f7a929204764498c00c58125ea04722495bc92c5322cf64520494c80c693226a1fd5608dc892450234b2489402bac1178822ca04514089bc046710c2f246140883c0df7808aa20a1448ab948d79226e5231e40aa99107021321fd54486a81088321b02429c0254404c5120ee2419e482bc10581206a6431e480a890050205023f9ec85419097b20af641a247cb88f87b208f03f06023a08f4511e6e640e0478c80fb90fe6523b9cc80c08ec7b1ff023a8ac7f400452a913263f20472c40f6911c70860204708c8e08a91112379446ec80f090094a03bd4027a0049511aef63e6046abc0ee811a6f03b60022a08cb881d8f233a0075c00ea781d3063e243fabc8c8831ef10395e462a883079186d2309cc7b3c8c06b1eb020b62025408bc78fe9022e9ea42408b851162b22d94a422c0e0781bf00379406eac04759100a20a54449288ac7a8f90012d4454a8885528f6a207544522d8ee8b1e111fd5a440348a068198e22796c76b80c950090a01354023a94706912ca01194a36ae65979024d2245a024340b0910dc52238a446c9d8790fe4d02bdac71498e1931c12637e40253404a5811b3025a604aac09458092d024da0493408b58114b6341e0254c046290ee521d9e43ac4085890e115185a025ac0472a8c120134a436c545f8b19d221aa0434c808190fe8b219a122d40066690c7101fa202334046890bf1916620254885c590b6e216a0c6540858790af163262038c806f7b18f06319eeb8b88506909f1019a2037b484c59096e212a0a2b4804a780dcf6315a422c58c491086b2109c035c48407b187020f9c41ec806891076d20e9a41cb8838900cd220d9c41abc83479067001620c60c483068fc8f1fc5a022b404789032f2099c030380495904ee0125c030b88245903ce201de410ac7f37008ae1fc56403b80485808ab0121c3f8ba15978fd2b0131a40aac04770098b20496025380465901eb1ff9cc5bb880c59016e202a2c5f488088b17710121e402b480479006f200a002f4080078ffef1fc203feb87fc7b17521fe9c3f63c7f88317321fd9e3fac00458008f0011de0233c045780b301fb5c3f4347ec80fd72016240234804768fcef1f99e3f2c00568008d0

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (19*i)) &&& 524287

private def growthGroup5Data : ℕ := 0x1450513c000609429a020001040f8550040480001ec590094020083055a19b000500742a6023808020c854804701004190a800a4030003214f0148060006009402500a000b01358ab00c001c3f00fc060000318a901340600060fc03f0180000e62958a7006001c02880a4008103d8a5629004800600a4029041000f0130052010081ea27289a028004c051011d0400058098023a02000b181819960000123ed8b5280800387db06390400060c0c2d9280000b209c827300001c413904e002803804a0128005007009e46d1008008510d4420140026a20a882028004c04d1ef1010007009a031208000c624d89101400260253124808003804901280880060094c48208000c012404a022001c2128fa8008104842505d4040209008e3e6812000e7559d5503000180238f9a060003143c50f8050009baa63e6018000c754015b024001c026809a028004441a14fc040208808a3df012000e012804a014001e20d098400810440451ef80c0006008a022a08000f236804f001041019410f4140004c978207004800800a202600a000a1eb07ac00810223d58f56028002d879013c00440880a2026802020a61dc04f0011022028809a020082889b226c0500050c0430100408111fd48be00208204bc103800c004089b23702010050f524bc042000a1cf09780140024026808c030004804f5058040109009e0278010410226c0450840014023008c02800487f41fd00500080fc83f200a00102044811014001602880980280040052014805000480a6029830000b60a982a0028028c153054005004d82a60a800a009008c0230014011011c04700280223cf0f3c005003851b146c00a0063054c150014011014c05306000113134c4a005003a624988c00a00627fe9ff80a0013013c0510050012027809802200240450114050004a7f89fe180000e0c5e61d084001c3c38f0e600003004f014c0060040094025040400e0114785084001c02980a6600005004f2048210007009e409082000e013c04f1800018027808c120003004f0118440006009e0278c0000e013c04a084001c0278094208003804f013c05000991b8023006000a01188dc01800140288efa808003804c13f104000600a6029801400a226804700c00140239134030002804f013ca00007008e023801400e83ba614104001d07741dc500003a0ee984c4100074c23075802800e83ae0ea002801d30941d400a00380531dd041000700a62b2082000e1d980380084014023006c008082476e00d80101098edc01b0080213014c038200401868592f04008030bf52fd4050009a7a29e800a0013014c053005001002980a60220020053014c050004008c01b008020907e8038008401402600a20280028036269c030008105a416804081101140380404018022807008080380510144050009040010000a0011208003601800209dd277202800400460118210004808c0230480009014c0530140014023008c02800400482b002400048ec43b080a00133854e15014001602900a4028002e0d76054480004809a02680a00081d5c7560140026024008a180004dceb011804800639d4023003000e342cbdf01400249cda73402800493944e4c05000992f04d3848000c25e0820084001c3f5008c48000487ea01188800090e90559828000c1d2081b044001c024009002800240463ff840100812de3f20500013014404c0140022023808e02800242d602140500049ffc01c0042011011c0470140016025009402800453754dd0050008808c02300a00114dbd36e0140022023808e028004c5e8013c00090985b00268001213733c0380300026e6700700a0004c0465fd4200108009401c018001201197f3080041e02500700a00048730011c2001038e5ebf800012120154c8d0440014397afdc000484805521c8120005808c02330000101fd07e4000242002a8e5404010480381fa4040209008e1558041014011c59b008202802a8e50080104804f01440140068090027820100f34a1cbf022001a694397c084003471972f40a0005b9782bd804100b01280484002016440110000420348922248008406cbe8388001100d97cc70e002201a02500940c000340490134080808105a4168300011012004d040201e01c262c014004c0384c54028009923048c018000a727c89a1000822987123a000483804c013180000380aa02a90080120154055104002602a80aa202004c038323402010912123f8848000f25e08200a0001c4bc0fe2120003cc8d014401080501e244d020201203c489a080402444b912e180004c0f125e420200980980248180012013004c0c000240248092180004804c01240c00098092024860001303c497904080264cf933e1800048049012430000a00980248180014013004c0c00028023808c00420300510144008205008e023001040a011c0470021018023808e0041028c8d32340082050fd4023108001201300490300014023808e014003804d0134028005009e3f8801800f013c7f1009001e022808a014003c0380114003009807095100060131b603dd0600026086049a0c0004c03801140030090fe894c012001220b5298024002413703e8048004c6ce04dc0900099212026008040a1b280490000c263648092000184c6c801200003098cc202400006138192063001401b03240c600280306c801200003090cc202400006120148053001401e029009e002803405101440050068070e34048001349f927d00c00260288ab4050002404b1568090004808e023800a00d011c047001401801c24e8120004c23408d403000980709370480013014c05300140260288d7e010104804b1afc010209091235e8060013012c05100c0012029009e0028040227089803000902d20b4800a00d013c8da10100112efcbc00028048053014c18000894ce5410300012014c053110002602980a6200204c0520148005006a4b401c0084011297c0451020026e2f8fd44100045c5e1fa881000890c20231000211014c051022001002980a2084002004f013c030004809e46d001800801186a900404220230d50010084404a012803000500a40290060009297c047082002692100700210048052014820040a38b2317803000a7164a2000a001445f24740018040046810c0030078d2c0230100810012a042000c0209199092081003c8492124005007a45a9160000613014805200c002656014be002104cabf297c00420980a60298c0000f3eb0038240001202880a2c00003404b012d800006007002902800124830045041001e01c008c0840044fac01240840048be043d0080413242890a002102202900a428000440520148a0000800a40290a0001321248d9001401e022808a040084080700e0006007905a023882001119f467d010102602900a460000440520148a0000900a4022800a00f0148052020401433c80a6180004867700e0009009917c11b0210013014c05300c00103390ce2060004caf5474c0081090cd8335800a01347251ca0020424023008c0600040053014d8000088ca6023004021146851a000140180260098600002804601300201040098024818000800e1738040401802300920100820052014800820991ec5ee00082082ca48da0014018685808c0028030045014801200980702c30240012013c04f030001048512140840044045011400410411a45ee000820822f80380088020029214a0800848045460c09000400a41a6002021180525bd004401431b00a60080820635014c01010411b4028802800801480520040420029214a100084890a00e002200880a48b8040021318bcbf5002102602600920600024053014c0c000400980260180009011404602100183108c42200104c0382ab40c0004ae40b8fa00400d014c053280002802600982400024053014ca000070c2e4309080011342c0510040410029009e0088038052014802400700a4028802200e013c051009001c027809e010204c05201480120098096025800881344845f0008102489011b4009004911f17e00044090bee88f0006012012c8ab10800140289a162080020052160c1400059156646800280a22ac046005001a2f38bd2000a0348da012c0210050bce2f3000280a20b40381200022ff33fca820002dfe47f8d040005bfbeff1208000b7f85fe041000163f5009e40020487ea01488020090fd402890040121fa804b20010240288ba4204004c0480135100008808a026a400010966e599201001b2cd4b304020034051172444000980900262200011011404c4800020024008a180003005143f080800900a287d90800121fd00462400024df18070400804a5927f45100008cb24fe8240001001280384004024247891e014004886120b80280088fd442f0004812123c48f00a00220233f5a005004404d012c028009009a0268300012012c04b0600024026809a0c00044052014860000980a4023014000b42ec90a00c0022029009a008804882d011c48000880a2028800820800e090a01100222be8af801400483800f7810400787001ef020800e011404912000120238092140002456f15b8104007008a022801080d011c047002101a02980a63000050053012c020109808a0258040812011c04b00810220228ac48040048047158500800897be5ef8c000132f7cbdf00a002602980a4001804c05301480030088092026018001421e803a04004267c5123a004043906a209c2100098a962a50180013152c54a03000242a3808e0050020546011c0090048fd40230044008011c04c00c00100238fe8000884105d209c2100098fc841388200136ebc53e0880020023008c10080480460118202009104e01c010040e012c04b000c01c5ef808c0300020a9f0118060004809401c0100413013004c0c0002602580a4020802c053014c30000700a402900060130148053000c0164149052001803c52b14ac300009979a80f80a0008299d0190140012801372c088004d0026e50110009809802620200136e490000050026026809a808004c52514986000098098026102001414985251800026025809a40800500461fc4202007808c3f9880400f0118524002801e0230a46011003c04c013101000900980262020011011404c12000120238098140002404b012c088004809a026a02000d012c04b4040016026809a05000244fc146d40000489f828d2400009147851d408001215e052e80400248292200028009809a0269020014146c038100082628d0070100104c08100e0020209809801c0800413013003808008260268070010104c04b00e0008209904e40b80a00100130052110001a02580a4120004082e01300050088a227f0810020e3f608d2002801041010240040838fd8275c00a0041036409001020e5a0804b0600026b410096140004cfac012c0280041f580230014008014805200a001228313ee040804cfac385400a004100e02600420101fd404508800205ef923a208004c7f1011800a008809845f0002210137c05100a002602889bc014004c4dc01440280098098026050000c012404c05000187d09f3e0a0004c052014c0030060098b380100211209c048060001c4b79ef2024003096f3dcc10800612de7b7809000c25bcf6c02200184850070080104404c01240c0008008a4bc809000c0114979022001802636a4048002c0496d44050005808a594809000c3d5082d0a0002440a1ea4044003804d0134048008809a028809000d013404b012001802880a2300003404b012c60000610bc4b78110011242896f0220024026809a018005004d0130048008809a02600900122880886204001a022808e300002c04c2050840005808a0238c0000e217885e0008424023008a11000300460114210006893224d0060005013804e4080018027009c8080035b380e0402800600a2025806001408d803600084264bc94400140030f1e012c02020610c4510003000d014405100c000a02300700081034488121c030002933e4170c000131fd4045080102070a809a004803c47211b800140700a402a800300e11c430b000501c02908e40024038055117400500708dc237000300e0148471002201c02a88de004803830b0c2c00180717be779800900e2f7cef2002201c22e88dc000603846f0c2c000c07008c02a90010083ba1b1e1001020024008ea00004c04801198000090090029210001101480520a0000e77436382002040055014800180100a402900c00021150052000600415a00661000840e4301300408069136414810800b013004b018001642f1d8a00060482b400cc000509808c3f9001008f0118033000142421b902e030004c04b012c0120088096025802401022ac04c011001a026102e060003404c205c1400069d427508300013205c047100101c40b808c4002038e9610ac0005089136024810800b012c0490048024024009200900488d90130008047905a20c8000a1121c804c012001a72f0fd4040404c04d01340120091c722090900013101840e000601a02500a4010203804a015402040735e4202008200d6bc03ff010201a41680682020044046015402080707f202a800180e1fc83fc0001426d770066108004c3f40309000103ac081ce2000207013c04d0030010b012c02802002c3ee0fcc0240043dec1f9204000857fd5fe402001412e07e20140021ef50b4d02000407da1f60180007013404f0030004027809ec000020055015400c00880aa02a80180120e240330440022027809e006000881c2070020408923048c0040811385804700140160269136044002805500d8040109808c023001800f013c04f008041e027809a006003c046011800110396526ff800480c0148052600000e023808e600001c049012580000402d4023a8000130f28046600002402f80be500004823608d8a0000935946eb98000110f280466000022af102641008008045011580000400900243000011011404560000206cc1b2800220443b90ee1400008008e0228800213012ca2004800186c3008c2400044ab700d024000810f46ae0001813012c04b060001c6a41a900c0004404b012c180008b56001b04040130af03a2400040eae92ba280800343a109740140043db81d02008008573d5ce40800181cf873c0120021edb0e750040042b981ce2000207014404b00c00101cc072e060001c04b014403000100a402900600070144051600001002a80aa01800447ea0118a0000900aa02a806001221840463000022d51006c08100480510144030001105c4170008811269c9a7001102268a808e008803404b28800a000600aa0198080213011804600c001e02880a2002083c051012c03000780aa3f9020100f01547e404020226791982000881ccf233d4001103bd9cf66910000d33c8cf1000440e02280a2044001cce4011844000899d401a044000f3388ce1012002067019c011000400520148048008808a01a080080f206c81b02800203f4806c08008487ea00d81001090fd201b00082120cf8051100402619e80a2100804c051012c03000880a202881800101fa4033040042414234e4060004ca65011c108008808a01a000500a01955930a000243f50066080084804f0120202007009e022820400e011da6a000c0263f48066002084804800d0004804808a01a0009009699431a0104026d3015200028045a5f2a4000500834c0548000a013697ca9000140245480068002402402b00c4002207002c018800440d00ac02c000881c00b003a001103400b0c380048058016187000a00b562d58a00060160250094140004c04a0128500009ab10186800900b0b802e00a000263f8808a100203c30c0b810040058060017940000221840462000822403900e2080040047694c00404680a402a830000e01201d9020201c0240098021001c0490764101007009202600840080125e97000091c02900a4006001c2f90be418000705f017c030000d201c7f300c001e4038fe8018004086101308004088092024030000e0124049048001c024009005000387f4692c2008098fe6d250402013201c7f428000204038fc8300004089222000018068fd40231010012205c028010081a43d1860002204c2230ba010020905ba1710220013013004c0a0001a40b903609000382dd0884110009008c014004040e011de8000810200240090020203c829207021000580a8167002008b011c2c90240026023008c00840480470b24110009802a01080044100128154210001040b902a210003888668940500098fea0228410010002c04904010165e6979a030002005201498000091790d0b810200d2f1da16020401c023008c018002c046011805000591380090024010012404b028001c02300520201034018009c00220a004400e0004411006802600088265c41100004804c81b2e0c018009b3ec1478c0000f67d87ea280001ecfa910004080380b75514210007902e024024000e0128047180001a025008e5000034047013021000797004400012013007802400088240248092020203404d01340600080094023208000d09f401c100082613f8038200104c04c01190400069036440014000c08d0051420002013c00a28400040049012488000716bc010001400c012c04b0180018022808e300004c04a01283000070094025060000d011c0470c0001c023808e18000347ea1fa8300009008c023060000e01180460c0001a4b7808e220002c047011c018007009a0268c0000c01440511800016599166600c00389782ca4000446009002406000022050885000111612984a206000440480120001209808a022800241201180460300024005818e010204caff0074004209009802624000100124049480002002400900009048af900740042098016022804801301300490300022121904e06000447e41f900c000815ce573008400c2b34ae0010801a41010404020038acd2b30042006046e4038300011002c23601040260258096840004004b012d10000784644038300011014405100c00143fa001620400400510054010206809600a804040c21840480201026023008c01100300460118012006808e00590100112ab4aaf020402454f8fea0408048047011ca00004902a55701020120858215280001255695040408048815206c0810090fe23f88005011201c807000a0203f90fe2001404c04901245000050092024940000a1fcc807000a024484809206000280460054001209123046e010080a1fc4849001101e54d808e0014040a9a011c002808808a0228005010011c04f4004026025008e2200025e0b011c0028089526a76020201266a41f302080140f900a600180487f501185000088fea0058410010011c04650000143f891b2002203c045002c048008008c40904040126604046100802246c809204020280460118084008905a0238840011012001500028240228098003004c04665e0110006917c40d80810100118046004802451014400420030a20288008400692f04bc010400c2880a200208018416808e20200440461fa8200807104e413802800e012804c400801e4038090080803c861002c048008808c00a81004102124827010401e3f9123a003004c0490118005007103648e800a00e0120046002401c413923a0048038046002c8008072990005900100e0120046001401aa6300164004038049011800900682aa025104000e207404710200203f892140408044048012080100882e402400028110124049120002240b801602040347ea004802020981c64170060013201c048042001e02f81c6020804c85e1fa881000910f43f508200131fc40480600022024100e180003c82701201400079352009810400c20b482d000502441000160024044815002c004809105a00588010112054047100101c4d4809204100307ea1fa8003009110c443001080d1fa87ea001802402312f000c003805125bc05000580a24b7812000b014404c01400160288092048002c04c01240c0006002009b8200813209c049022001c0260092060002c84925340480079028023003000e04f004708040260228190030004c82d20b404100910c20230802011013c04f0180016026809a0300028048201c0030079272027880201024dc9372200020090801602020280d8002c040405009a026828000a24cc00b04010220278016000604c00b003000060980cc48c0028013246810f022002206f821e044004400b003000060791b2484808040a0118046008081402300160202028827012408020731f407a010040e1fa804620100244639092010803c0e3003808020981c60070200413003004b0042024439008e210002c0dc002c40040690e4023104000b037000b200101a06d8094100802c0da012820100580b002c020200f226c8ab00a00143f4801620020340580160081008105a0238804011011804b080202406431d6050004d8e52074022009b1d244e0044013011800b100101644d801c00410287f500382002080fd4006102001200300460050024c72903a021004c046002c400405008c0230084012011404b022001c0258090044003887a002c010409bb02056180001176000a93000022ebe015060000440a4028c8200088110051110001175fc09e300002204d01324040044098025c84000880184388300012011886f008401e3f5001a400104808001fcc0000710c2430800501101f007b600001e3fa0fe8000c04085e205401400900f0022882000e75d4048012001eeba808a204003c84921200210078fd43f50003012011c82d3000022416808c50000487f1201c048007902440b805000e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (55*i)) &&& 36028797018963967

private def growthGroup6Data : ℕ := 0x15b6155404001c2b6c2aa82000307db267d0100070fb640aa08000c512644c2020012a231162402002144533405000040fb2026a20000a1f61d61204001c3eb902240400307d8757c8400060fae408901000e0baa44741000183c4bab8820003004a21250800070fa6023202000e1f4c0464100019094bab0808003a128212508000605d5222a02000e0128849410001802510928400031889754881000701dc023208000c848543d2200018c443a9e42000300ee01190100074242a19110000e50e5d4d2010010c4392fc40400261130a31400009b100a1b110000c6201435220001d08a0f76a00004e62a212501000730fea19110000e1ee4849420001c376923084000207b12461080004029a48c21000080390918420001121b486a480002e43490cca0000542152191008011842643120200200250f5e900002804a02052000054210c02220000b841d86748000150832950802004610561f50080080f44c3b201001061d07f42400016c398fe850000298722268804008b0e244d1010010011404d48000143d11230404004186e505484000630da027a08001213647f22100018e960fe4420003004a21250100070f463f9108000c74a4f02204001419a808a808002d858314880400430ae62910080080128053600002202500a2900002804a013120000507b09ff100081261593fe200802507fb0aa80100320fb908904000641fc3cb200400c1e54793480001802527f6800803878c1e2d0040040cec9fc202000e1e200534010010025008a80200220f9013d400009c1f2027b00001261393f02100018c26a7de42000320f7247484000630963c1a02000e6128781404001d07c008c808003a0f44f78a000050ef8023a0008100b5882d4020012043105a8040024774013d0020058ac8027a00400b60d13d220100100253a10800802804a011900200641d0c19202000e839d83141000183b3809880100304a601310020060094e80a00200a60a13cf2010010025123ac000031cff73e484000641c8e7f202000e01288dc40100100251024820002804a2ca501000539f4e7c908000c8384046404001c3b5912e402002274073d8410007069e9e490200104f1cc93140001939fb9e822000313c7324c50000741ba8751000412608804648000140250090820004404a012101000881b69de108001090453b61400014c0e00a690000493ac458050000500944b7a080008012881440400103a9102a400082c12f267c800105b021204910000b01280464100010025008c80800220d24e5880200585744cfa02000e833d38b2008017068b01a90000420d06031200008419e9c590100094e2d38f110001609c102a82000324024e1440200848029c1080401155480454080012c01808a810002e0cc60050100074196c00a08000c600004540800131fe26e440200217fc8fe8880005ce763fb082000b9ce87f6110001739b8fec208002c04300f0040103809401b240000f0128036480002017490f4c00004862021e98000090096bf8a04000b01457ef40400152ffa69880008425fe1cb50010094bfa396a00401201460b040400143248070820004e0ae2ddc80010841545bb900020f82b07e9200040f0532680500001d7e51bd100080907f4403a10000d1c78807440001a38c0e1a840002c04a0121000805b96c998100100b113471440010162268e28802002c7161fd50008058e2a45f200100b97e0d09400201b04f3968840003404a1c4d8000084134e59220000d0128712600001e0a92fbe880001c1525f79080003cbea403a10000d97c8807440001abed0536800404804b8251020005833a14da0010111c247ea4010020becb950402001c04600e08400092fb014da0010128fc131e00a00060230070410004804600e0820008809401c20400138231317240001d04581c6804003c0472179400008809444d20004111c01314400081437f12f240010286fc25e48002050c84023202000a0144046404001402512de800402a730725c5000038fd401c0840011085c039400040e025008e840002862b011d0100052f9a3f8900800c01280474100014be6104040800297cb1fc48100050de2022a02000a5f28e322002022e46006c404002a07c00d900800647c8976880040a5f252f02001018be425de400203272a721c50000725b88750c0001008f005140008152f4008e80020425e801190004088094022a01000a012804540800141a10dba82000283421b7d0400052f6246c94000105ec08d9280002036e38f684000286dc71e908000501a4025a40000b1b6c04d480001a36c8092820002c6d90121040005af4a43091000105e94861240001f1eca53228000463d84a546000080da8023a01000a1b4c047402001d1ea933e40400286cb00e12000080d9601c240000f01280364020026360a50c880004c6c600e12000078d8a01c240000f5e6a3d34040026025006c804004820d00e1200009af3001c140001012ac6bc600001235cb8c8800804804a014d800004479493089000108f2925c140001ebc1008c801004974c3eb1400008809456020400110128abf4040022bbc12f2408003577721888200062eea351a800011811d2402080018025191a804002176b48c88080042ed449b10020095da522b200801e3448070880003c68800e11000078c92913a0040131a3cac0400801034794be80100204ef011d200007a43c90e890001180e4564402001101a917c80080363b94790400406c06c029210000980d48be40040231dc240e200803404a5d6d0080098094bad2010012012975940200220252ea48040041c4345d8480004aeae47b110000a8ec8a9c120001233ca3c2480004574e477c810006ae9c8ef104000c012823644000131d5a3ba400084404a01451000048094025a20000980a91da2400022e1c238a401003c6690121002008b86c8e2900400e19a004840080231d1a37614000423a146c84400050cb68d4a040008195cbf5200401e32b17ea400803865519510010060094ba0a02000a1924052400801832411b88080021c2b70a8804004c038424a10000e5cf47f1220001cb9e473844000386440149400009ae74469180000f7095194180001cb9c9ef2400803c5d5342cc00007a3228c5880200f012a396402002300bc72c80080457352080840007ae6a3f8910000e7075184200101f009008e80100420120119002008ae5e594a02000a5cb8b294040015009c71a808002972d45e4810004cb791c32004010803d16b20080200bb809288000241770131100004ae4a023280001180387f42000823006808c801003172425e4810005381c8ac90800091890623400801c1b380908400025c0b454c4100052e4652f900400e70247f5210001230f008e8800031c0745188400040c38594a02000a44f09fb11000180bc8a34810002461a27ec8400064016293200400d802851a400801a2f4008c8080021ff98e08a00005bff11c0940000b7fde38028000160251156802004404a342d0010088094455a04001101189792001014b84223440100305ea8db88020043fccb81a08000b7f917024100016fefae00820002e59f8d98804006cb3d1b2900800d174c04640100182e8008e810003004a011d0400064b2f1b3104000a012804740200182e4008c81000323664404408006c6ca880888000d0128046410001938615664040029fd343b88080054e20559901000d7f4d0ee202001b2c92de88800046592514d200008009401c20020127f240384004024b77105a404002828101191000078b36023220000f5bac0464020014dee10c24040029fad01190080088b1eb73204000b014458c4040010b709a16600002d0b82a744200058b10022a0020105b88a5e2080016fd200a48020048587011d0100080b0c023a00201001280524010020fd11a16402004458422150040080094029200800b7e785784400022fd0105ca000041fa116094000073f3c2c0a40000f7e80580500001efcf0af28400039f9e15e11000074afacc7a02000895f5bc54040010025008e880003a57b6f0d0100040094026a00800e95edbc140400100250096802003804a00e90100040ad22ada04001115a455b4080024fcd3f32808002055d8cd88004018094839208000f0129071420001d1a191ec40004445598cd08004018aa31991000803153c0465000022023808ca00004656d5b0d001008bf0847b10002107e08049404002519e20b2280002004a2f7d001004809448520400108cc6330102002029e14be810004853a2fd5020009008c82390002120128045420002629a208e48000443b94118a0000800940242100013411104511000168222084220002d04140fc408007008d377908000b011a6ee202001c0234dda40400380469bb0840005891401c20004125acc03820008228162054108002452f40ac820007091481110200087de00494008016fbb8092800802c48a4058810004cac602320002120128045440002602311a4480003c04a011d100009808c47b120000f012804d40100260231c2a402003c04a011d1000078094025a00800f13f051b500001227e0a34900002451e14750200048094026a00800f8c58fc6084001ab469ff84080045b863f88401006c6324fd88200105a24a9f2004020dc21fae20080256882348801006b7047ea08020095a1c9d7200401adc01fae2008025686275c801006b6fc7ea08020095a148d2200401a7e69f94100802567d3f30810008c6167e288800098c2cfba1100012dbc1f7c400803c047013140000446184ce04800098c2899c090001225900a48200045679275c840008c60e4ce04800093e90fa3080401afae0fe4500004230531c4440004beb63f91200011111cf9d20080100250486840003004a209d0400060094121a40000c08365554004012fa7c600480002404a209d10000609a23f518000111fa8f8812000187c29f08200802414c013108000609703f9a02000b7d207f3420001825c9040808002df46208104000609963f9a02000b7d107f350000182649040808002df42208120000609884bc210000b130c97841000162611352900002c4be25e1400005c5dc7ac8c0000f8bb4f5f180001c258021a808002d66720a48400092ccc40a1100012012804c42000160250092820002c4b012c9010005be64da7202000d01280464020018f98b698810003004a01190080068094b2d2002012012965940040220252cae800803804a5955001005cdcc7a6882000507c8f4b40800193729e9021000144a03d19010006ca927a290200059520f43208000b2a3809280800165460125020002ac900232080012276cf3a084000b2a19e6e4080014496269c900007ac8c02ba00800f1248046404001616e008c810002c04a1fa50080064a8316c202000d95022d7408001916b1e4c200203d64a21e4800407b66450b8840005591c8622080018b2301c680200422d23c2c440006c5a0784088000d94f804640400251681e10220003048122150080042c863fa10200111199b24400201c02536508000821f1e011900080708ccd93200200d012804640004102333648800403404a011900010388ca023a1000106c840342001004b1a88c880020404610b758000092c6801a10008020128460600000eb178068400200804a1179800004459116290008101154052410001a02500a4a00003404a11410400010094227a04000258ace92280001ef899da640800462b5248c400407ac50023202001201280474400014b139d88400203c04a011d2000050094220a0008106c34eb12200016f8585688000845b0b3aa04800052c3e75491000106c24ea81400016b0f1d52480003c432201d1000050862403a10000b7c20812410001ad821d364800029f070ad1000108b6047498810002586489b220001cd7c9cf0140002daff20bc500005884e416900080f1094d4d200101c7431d0a2200009f06011901000900946eba000811107c048400102273d1cf22020034049206d0800013e09154120000a94c00464200024f81808c8400049efd8a850010073df7150a00100e100ce52400401a7279c9a200081c04a38f900080687f6024a00080d01283f640004221d335c680002203a56b8d0000440516d71a0000880e91ae34000110b0217b8800081d6026b9d004005bdec70ca0400080128e1940800100251c7281000202e96b8d0000440094064200020757e6292200101eafd452440020400461fc8800103808c7121040008387c97e240001ef77b5b4800081deee6b6d000103809446e200800b012888540200141ed07b280008455f01fc88001038094024b0000073800dfe100400e1eb1be8400081c3d637c080010387a86f4a0020070f4cde9400400e6f41bcc30000083d1017d0001041bce6f30c000020f442364000410f751bbe80040082c0377540000107986eda8000020128dd750000221e58fd4a0000455e337392000093dca022a0100075784047440001eaf0008e900003e282367c5000070778022a0002086b04d9b24000101dd9b388800039abf6ae4808004076a6cca20000e7b915df440001caef3578c00003d5dd01154000082bb868d120000e0edcd95440001caee1a2448000383b53649100007356c6c6980000f0ec890a42000246c61b16280003a27e00d88001079aee6ba880100a041cd5220010220839a98400203804a0e31000108874cd52a0000880e95aa54000110145b54a80002203a46a950000442ba4d55202000d7b70d184010010ae617b8800081c04a346100400400946a020080080ba5aa54000110025046c800081d5c589c4800407ab8f1389000810012838c40004200231a484020020d1f25f8900007bda6d4e20002077b49a9d400040e0251652808003404a221902000606f41bd200021156ec7f2200040f13399f0200402da9728b080080586eaada280000e56d62664002016d4a1352400402c37356dd080006b5244d4900100b0dc55b6420001ad48351e400402c04a2125080006808c67a100020756cda8d420001af65808a804001da8b33b0c0000706d2485208001233acce9120001a66b44bc420002c35f334d0080042b5a66910800080d80049400040ead699a2404002035e0125000103c4b866508002077b20047400040ef63008c800081dec50119000103cdaf12d0802010564c036202001cf57806c8040049ead00d90080093d4e01b1010011329003501002040e710e48080028c9f00d4080081193c01a80801020d08046400042336944882008041eb824290100092b4a02320400120128045420002402310c2400084013b2184a000082b26019901000e56780464010024ace808c8020048046206c804006808c410100800d0c8004740080140250090801003404a01150020068094023200400d5370bdd200801402500a680080481fb297c8020053d5e019a0100127ab403340200240250068800402804a2461080004809444e208000901280344002012f5380664040044c4f00c8040201039c510201000a31280320200804f5300ae800203cc4600c80402013d4a3f2100080e0c2c1b04020014182008e800204c304011d0004088094023a00800d0c08807440001ad281872400202957a09e9000408b49c5b9100080a55e41754001022abd013e800204557905d10004088094023a40000f0128047480002008e0fc8600003e22330cca000078044015848000203f95664000116f450098808002c2e330ac801005aad2615908000b55a08804100020d20184440200082d868fd0080050094023200080b68f4c20201000416b05aa8040029563011900400580ce024210000e0b3c049440001cab0808aa00003da372f984400042ac05ed908000d68d4c05110001110c17b64200035a3330088400040584097a00041068c4be61100010aaf17b64200035a2f300044000449d05ed908000d5570bf5410001ad1617e042000202c200710002078580024210000e68a4be61100010aad8fe2480002c2bf01154000073cfc40ba08000879f4817410001015e808e8200034bda2f54090005442c5ec840040f0adcbd32001014158979e400802c04a0ad10004052aae5e7100200b01282b4404001415980408010021e7c0ac9080008c42a5e4888000a0188045420001ad0c123a44000342b00125040008855c413a10000d0aac880420001d109978c21000280620121080006b424431110000e03740494080023272177440800282a90aa10100050552153a02000a554c8132040014aa91782408002829f2049010005853e443202000b9390bba20400160ff10f4a00004429e21e9800008976201484004070a688724040014aa82a9e8400049550553d08000849c400920040122e94029080080e02517468080029550553d08000880400058200802008000b0402005270b3f4c0000464e067e5800008c9bccfbb00001179c881b4100026f389100810004de702201080009bcde40da20001301287f3480001a025104e8080034027002d0040012a7e5b91000410009800b201000414196da40010459ee1fa88400083cc03f518000100a0c0464100024025008c800203404901190800068218023210000d937001c400082413f902e820004c27d205d02000984f63f4a04000e09e4815410001a1382a66800202c26f2ca5010005b3c45a9110000b54b42684080018cf0169c410002d5322d3d08000633bc5a7108000b54c4b4b4200018a9804d0810003152f09a104000633b45a6110000b54b02684100018cec43e8240003a1f687d48400078296028a80000b793825a4010024a92808e800202d525011d00040633a45820a00007548a1e82040016a909604500001e6ad87b0800203aa3a3faa08000f54707f5420001ca8d95f8480001e6aa87a45000058482023a2000118794af0100081657495ca100102de4a002d0010013c920059002002543c2324080018a87100e8100030016005c02100149a0f1ab00000f9a9800b20200200250016804004950066fd400007aa04548200101093159bd500001e02510bc80800281a3002d0080084988a7ea10000a930d4fc420001526129f6840002a4c153e108000504263f8a10000a084880742000153511556400404404a1fc504000500943f8a00400a9a7caa72002020025008c810002404a013d2000048094024a4000090128047404001c025008e80800242012460880004bc2454ca02001307f887a5000012025100e80100294eb0119002005334c548900400e06101f1500001e023809ea0000241841fc880200503dc023200400a6684897201001e025009e800804999f1fc88800050094024a00201201281e940040240f39138801003c1e6227100200783ca541200800e0580a82401001c0250090900003c04a0115100007809402ba08000f05fca0940100130e40fe46000029e02297d0040074962023b00000901280465000014f021134801003c04a01212000070094022a20000e0128057420001c0bf94128010028a7929e0500007495ea71a4000102184a5d28000200ee900e82000281dc1fc500200503b43f9110000a076082740080140eb94ce8200028056011d200008008c48e90040110118897200801c025008c80100454e1225c804007a9c23f9110000a929d97c2008022025109282000280462974820007009402ba08000906e4045600001cefa1124400804804a0119100006b2e4418080100e06c47ea240001ccba14a24800038150011910000902a0023220000e53707f320020200c2808e8100030185011d0100068240028a08000d048004b410001807380a288000340e7012d1000063be60059010011535ca3a20800180bb809682000301770145040006947051b040400d01280514004026517945a20100354d728ac810006830a022a04000c0614045404001a505144820200340490119080007032c3f9100800e068091d48000240ce942260000441382844c000088090023220000e534c8612800024a698fd4600004404a0119400008808c00a900040f0118a0a200401e0c0102a410003c04a20b5040008002c009004100205f09f740010220250fd480200449f327c42010053bac0b9a00200f5310811200401cca6100e5000021dd50121001008a9863fa900200e05b804848000104e31084420003667d2778410005cd004ef082000f011881b200401a0230fc8402004404620808010068098409208000d01188612008021244b280810004804a0119001006ccf2411900800d52f61ad2010010a5b919a4008035dcc1fcc840008a96c48e9020011772c7f320100220b1808c801003c1600119010007c904071a20000e772219b600001cee0133e4040045dbe0125008006bb78024201000d52b4984240001e4be12ee044001c14d011d02000812e44b8840800f52a881420010224b812dc10200394a920a480040892b64ac844000c05300f144000180a5a94c810002d4a4256880040892984a581200070500047408002124048fe800100e18f0030400201a93a006100040304e07ea408002209b10c2820004804a011d0100053b6c006200040304bc7ea4080022c8e1278420002812b04a5000205bb5ec8d280000a020949a40008060900016800203c11e002d000407c314495860000f645492711000140509040400102c92a246c401005b224493888000a028481b2000816a48430c400100c910643c400201b21c487880800e011800d200081e0830018400100d90b1fc48002050206023a00040f03447f540008140800fe248000299071fc4900005008a024240000f01207f544000140230018400100e182002c40040511e44780800108239000c0400806c800fe2400103804a011d00200781f43f9900400e91cc820200202007c10e2400404148a002c8004080fd440f08400110128807400081c023112e4200021d9b0119004009290e3fa1008011998000e100081f32f801c2001041d96221920000501a8403a20000b01188112004014a3d9022600002a1730030810008808c451100101191c08a220020220650018808003947322749000088094064210001251cc89d280002002511368010049474204480800528e044c900800b012804640100160250172801004946e225c804005bb0c4409800011029088640800220441092840004409a22150080088130409208001176140914800024ec201209000049d83023d20000901484432040012760808e480002404d110a80400480982049040009009404a20010050118882200200a0231102400401404621f88008028094047a0010050128815500001602310f84004014089011d0040068110424a10001275e80464020024a2f0016800203c07a011504000680f4022a08000f0164045408001c025102e801002c0721fcd001008bae4022a00401021487f5210001a4230016100202dd7001190080093184005900080b01a800b400101ceb7b17e4800044066002d00040680ca3f2180000e75b40464100024c5e100c0a0002c809002c200406809402fa01000e75b00464020024eb5808c820004804a01190010078fde3f7028000b

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (55*i)) &&& 36028797018963967

private def growthGroup7Data : ℕ := 0x9e02791b4052002005100d804c01c0028026809a0238840209013404d0118820104809a3f10f0e006803805201480520084412027809a027824020801285411505c0000700a2026006c028082c051014404c09400160288fb83ef84a000f013404d0135c000040f7a12148a202a002004f236804f00980110a3008e028a02020e0144051011c030109c26e0238098820083004a014404c414002709c808c028a02020e84d8046013104010600940288098828004a134014805240c001d09980a402920c000c012805201490500054278027809e8180038051013c04f00c041109a809e027a0c000c012804f013d05000400a2028808c018084804f013c8da00b0010026009802380c0213013004c0118060109009e026009e0300820051014805200c0414029009802900c020a01440510144045006009802880a200a80387f31fcc0470140826024809a023a0a000b01240470135050005c247096302e002904c34a0c9003601404100f60faa151a0a000819541380ae885000a066e028808a2081044049011404550008223e907a6029000a4131f480491f4003020987a6024824c018104c0521f4012600940262a188a201b00a020a11b07cf1f3905000510f443d10f4041204c7af02054a80148016a1c006ca1c00e0012847611c846d0500098f700e68f8a228005016a1f047c4504001c0b50f863e1288000c98ae11984610500098f820228f8086000307c101147c0424001d2203a92ea608a00131fa885e217806040910bc3f510bc018204804918c005200504100248c14029008820850cdd48751829000728623db0f6a068002089a7515d4403400100228092022814020a38540452044101409808a022808a06800284fe011814d004482448c3a86ea101a0008265987261c815000592fae9eba7812800287ad081404f01500222dd028c02680b001001203e90fa4150005808a3d30f4c128002834a1e0804f00910223790f0402780488111e847a01e7c07000514ca5329f5802a0025d267495d2409400143cb8f2ec291c0000e012804c1e18201107009ee8ea7f40188038321013c04f02240283c4b0a23c3842400e1e147850114e0000700a601c00a6004882804f013c038002c028027809e01c00160134fb005101302500051038458a7c4301002d3e01fd53df01c00229ec00a202608a000a013c045011402a007009e023008c015003877560f8775380001c36f307a36f001c00e013c053013402a0060094026009802820507741590053280801c02500a601c200600b012804d00e10090048d4a352809e0281050053014c036404042602980a601b20802136070053014c0d00040ee03128ede038002804a012804f30100103b68ed8c1380a8008013c038013c021105008c023009ea02002090a267c82d00c102240a921441680c08111d9490a73c406040892140b1b9e001820453b34ec889a00288243af0ebb06b80a0209014805260540501048eb202900a22440024759014804c1220012029006c02900e000b012005201480d000480a40290a9a028082c048014805203400163fa808c02304a001021e897859f00504098e9a02500a2068005074d014404a03400284bc10f4b3e00a081301185c413ec15000480900240090128002404a01347434420012025009a3a1221000901149782ca4a40006008a4bc102450800387f41fd47f51140020023008c29ab02000e1fa80460118a80009134e0230e660290044046206c73301480204cf808c39b80a081201188151cdc0504090fea40d8e6a12800407ea20547342140024024009002404a0010011c047011c85000915660230e66029004004f013c0550602026026809a02a83010130dbc03801180c020986de01c008c060204c36f00e004605008261b78070023028081321e80385fb024010980940250094500205004601180464800826023006c023240021301180460119200409808e023808ec00084870a1178047060201a01c2684e6280806135fae0ad1c980209098096023870a110403d7ea013c051205001a1558b3602383400145f9e0a91c9802090980960238708110404133821e803819000263928e48023002900d012c8be011c8a00080e3e0da09f40c0404c3fa1c78046060201a02500940250c0021421c804b012c024405c13e01c0e10820084c44d5f8057b40820160268096025804880b0124049012580010809f427d4beec00081c038826c04a0100c260250094022830100d0120048012180010786de1550096044203436f09b004b042101b2fa4be6324830100d0118046012c1808058e16385afb60c0403470a11780470602022e55b9571f88301011013404d01341a000580940230070c1000440384c69319008182201c26309340040c12728c03800d8120109905a416905a260004404f1c1c0510070026383009e028803040a013c04f013c01820500980260094068002882923648140060814026009201c01c001372780511bfc018205191a37f39360062030c8d1bf1c9b0031018e4c8df637d003100a013c04a014401c003991a37b808c242003003825e46e2008c0262e68c56be701a000a32346f301184440060070371112e011804c03800d86ea00a04203f5008c02312020121fa80460118a010090444026008e880804865f013004748040243f5008c02314040124b092c34b040281090092026809201c003c049012c04900e001e023008c0230050213720c81c24240482053904417121203010297b2011c04701a00151efb8f8e3e815000a011404901147000079212952121200a10386d75e957a50e000240228092022a60000f4a388dc4a280490050070bd22f4610280400385e897a1081401e18b80900248b0001300e25e297842050060094bd02f3e218004c053014c053060401202980a6029a30000800e179e5e74205007a50a940a50208280252844a0d283041401201c38d843d040481000e25e29784205006a504940a50204280252824a052810414012248811ab2680640145e3d78e8164032009958055f94be01c00497887199c662600012027809e46d0888008498c7ea2a400304098d6c35bc0a80c0204c053014c0530700024bbfaefcbbe806021281460505de803010400a60298d6404c0028053014c32302a0015027409abbd0060208014c0531ac811800500a60298646094002a5d9976004f00d00103538d5a3530060211151405201194800098b1e029008c940004c04f236804f005041002791b40278048208014c053198c61000680a60298cc63100030053014c04b600801802980a6029a060009014c053014c8300048d263450d140580040052014805240c0010029245443d00184137155c5400e0700007807020508140980024052012804a003082802900a402901140082ab4038489094000900a602980a6218002404601180534810026341808a0248d000100148052014828400400a402980a6042802405201480523040028556955a024810a00947f0038275c00b00810f402290f4030104c87a012087a01408268f38070469001601119e005300e010900a0fc8e1f00700c08024a5f2a08a8204c001202500a202582600094764a822a08130004a3ae54115040828024048014804f40140263378cde8e90184010014c053014d0c0009808a0228cca300104c04501300451081022023808e023b800011209c04500e004300780a602880a6181003099f011c659001c0180230ca0ba1108200f01184715cfc881007008c69f97b8012082005200e004a14800283230070e140a40013011cbdc2f700241040c7e023008a003803090a7085c220424022025009431c818081000e08612f7c10900893ae46d1a1602a0020053014450800a102802980a602881a000818cc04f014c0301040c640290c62408084036118b40450380028ae23828e0a83800092a400483234190004808c02400a604a0025164297c0480450012029809201c0340009012405300e05200048c0830500a202a0020604156804b01840142f4008c023148000b1820607012c0700050ab4023008c520002c604014460301c00100232e38023005040a0119c0101180181042e38023008c0061035c0101180460024418023808e0238404814013c04f013c44800980a402900a4224004c04d012c04b112002602680a202888900130118047011c10240a00a440a809e00a80480520148815009402440a80a40288062012013c04d01490042068096025808a320002dbfd00e08971210022dfe00705fa89020116fec03821884a00088bde01c009e24200445ee00e0052120402219b807002889200110d34038012c4a000890e40230bbc410102896f01185e3204041070a808c2f1900220c226c0461778804206a2243f5008c09200491111fa80460444024888008c3f5022201200e004a012c0a400a0abc060009ec002048038012805102440282ea8180029300401215780c0012d8004090070029009404880505d50300051600802401c009e0250148014443c0461fa81240094b292cccb30424003405101440510d0001855995664bc061000c2accab325bc3400060090022809a1c00038048011404c0e0001651000904bc81048132accb290120144006008e4cf808e0a4003004d170404805200182dc1652594829000c012c97925e40824098b6e023808ce0000405b6011c04670000222daade001c30020127f3404f013d300006809e027809e1a00031fcb012c04b4c000140258096025868000c013c97925e4082409809e027809e01810280450114045080902042f21c02d8005021216c85b116a05800068b642d88b502c0002d0df21785b000a04242d78b5eb77805081200e07ea20a40580098b4e2d30b4a1c0003490a436882d00a0822416905a4850a0020f20b482d2428480108009a02680920c4004804b012c04906800241558b36430834001100e0829218404900980704400fd4030804c29b0a6c7f21c0001e14d85363f20d000107ed404901250280098094024810a0c08051fb1012004840a00272c200920242300013961404901211800098092025010a0c08050038038c87a011102601c10523f5009201316485925bb002a008809a02680920c4004c7ea00e004621100243f5007002310a00126f3dbcf2214604009910a4089022410802c0467e9c046005401602300a402880282080114047011c18800a110a4089022418002c04601180456010020853b7a402911080126f407ea6f3c92000900900240070c0200340450114038601001a3f8808a022840480f011c04700e18040058ae201d0ae208a005054015ad077280801a2b60ad683b980400d01140475b5c62000a157e55f957e0700024046014c05308a0024023008c023202081341d10732178a0008900920248070006103a344153855b200c02202297b80231c000080114a990118e00004bf1a2ab06528600020557155804c60400102aa8652024b020008155004c01250c0004008a023809430004240466ed882d08180240298a980262404008013005300e008120700a4023808e8048024052011c04a1084012023009402620440130148545011880a009105a416a0ca001884404c012482d03400100290a820262402009014c5407e0430200409ee024008a10280408270124038020881c413809201c010240e6e9dbaa58503800098fea022808a100a0400470118a9f30800103fa80a602284028101fd404501142024082d6a0258096801804c04a012404902204120250092024811020801316a9149c91000a00981fa2d4e40a00516a25a842ae1a0001228fad3ab4e015000901303f45a5481400a2d2228d8070a00104d69014680384800826b47810201c20404135a3817900e10082099fe47f89fe0308004c04c0130052180102828b0a18023024020e2474045011c04c007809a025809a104802404d012c04d04240132adcab201c000640e0130fac013044200400987d600984210020861011804c2024022022808c0299012011011c04a014d0210090fd40230098410804804c3eb004c09080107d489ea01c000640e01480520118501007809027c808a380004c4f82a64038000c81c27b153201c000640e13d00d00128a8000a12f0121b6da24008304f0034004a25000284bc104edb6088020c13b004a0340a8000a12f0121b6d630008304e801280d02500028273833202325000131394199011914000989c60230332940004c4e1011819945000264d4904edb40a0020c134c4d2102000310636c6db11ed60442031b616d80f6a0121018dafb6bc7b4881080c6d75b5c3d9c2084060996fa4098e048202c4ca01300382200820264be8c26300a080b094004900e08402080970fa2098a208202c2210130038300082025cbe8424b042080b049c04900e0a0020800940250070060104404801200380900820024009001c050041059a804c01242c0008096a259c5d8068002c04601184af00d000a256808c023026000559884ac12b00c8008acc2b30095601880444aa12a95281a00016b2facbc1d7006200b01140450114481008808e253894c224004404d013404d0304016253094c0260c8000b013405100e000a20a009a0258070005105004521e887a040842602390f443d0204213013487a21e8006109809843d10f4003084c049011c04a1008428403846c41698040111fa80460118980009044e11328f2018203c8290118038020481640e808c01c020240b20a481100e0081205ac82b1bac84002c03564158d9640002601ab1fac7cb1e800380d58f163b58e8001c0680940250094280084c04a012804a0a00426237061602a801900e0154055015404c00380a402900a402600204626c80e5b240102402900a402918020070dbc45c00d0001c01105a023808e230004404b1164034018100422c809801a00c08026c69b19014844040688a4019806c209005004b0130872018201645f117c76a0024810012c04c21c80600458090023809e000a848ec20ad07ea1048026222009602310240120114047013c0015091d7875d1d7658000487f20118046218001e025809602581c000a013004c205c1c0006809202400660c8004c04a012804a0049028025809602582c000b012c0491090044407809202a008c10900480460118e65018011620a8098025808088d011804621c8100845ac20208081e020c035efb7bf652e000701c206ac1e204004280e395ce563954021807009202488140c0081c4075838406008301c024809220283002088a6560b8a68020c071c887219c7c070001e2766bb5aec3400022d75c4ead751c000100150054013c0c010380a802a009a060081c89b013404d0024114027809e0268058014013c04f013c00c04419246491c64006801c3e6011804a51000260248090026824020f0124048013c120107809a0269c140c0084404d013404d060201602299e267880122070f3c3ce57acc0100a1bb46ec9bb06002045ac937588613001022023808e023a8020070118046011980100380a202880a2110203004a01143b6041102202880a2028804480c01440510145020406144002580960112030047011c0473002028023008c023200881389d9aaf6ab8d00008b55b13ab55870000400540150051030040e02a00a80258180207288004b012c02104600a202580a201a0050051014405100c0110649192467f80620070e40046012944000982700238094c20004887a01147ea09040260248090025820820f0124048014410410780960259a080c0084404b012c04b060201a02299e267880422070dbc36f012460010986de1b7808c300083c051014436d220040e02880a2028940080c2acc048012010440619246490068002a04c04b0d740452a0001c662198c6618480207012435b011462000700961ad808a34000380450114051001841a0298094029a004212013c04a013d004109008e0238096003083004b012c04b001841ad3b34ec1a0800c2110d141080d18802108868805d06804020844047011c051001841a5101440510000c20c2880a20221850010694405101652280083004601180516080022192008a19182420130c89eb407fc8240048644f5a008a48200240460114034200a014023808c023a80400d011c046011d4020070fea022808a106004004801140480e0002802980a601a0089009038c046227001600800a6029806804240247f4011c04510500203fa008e02288240101fd0047013c4120080fe83fa062c20300400e32a080460058020027952001a01090090114047011da000090622416905a6800044046012c046400182602300980232000c130c41e9f7a84010845861c1872b16148004c30f7a7de9e0044116ac92b2200580e00020c3830e5628510009809402500a8038002c04b03a000b090100402581d0005908080201302f7002c220401009817b801641020081710c0d584060082402485fc01600424077a542df93c0101806aaf602a80aa088203c0fd073802606008223f98fe4ab61c000100bd42f455b407000805e406685e6d00003c2f203341c2580001e17004ea014208040d0a7407b0599001806853a0c40314800c038262012c04c418001e023808c02314010120128046013184000100940238016a00800804a011c04c510000417205c81723800010205c2e1559c0604080090024009460020502e00b802e070000200240090024850200e01300450060242006808a022808c320003404f0b6404d20300040250094026128000d01140450130940006808a0228098620003404901255566200024022855815682c000f08340150084082208008a15685580b0003c04d013400b0182016152054615100c800b21c8814002c06080590bc5e000160c0404804b013000b0182016024808c0148a00413011c02300a0102209008e01180500411048047008c028008882402380460140084412012404c0125180006903602400900c040380490124049130001a40d8092024024100e206c81b209c1a0007009802580900c040380490124049430001a023102e024898000d011804b209c460007808c40b80920e00034046012c827058001e5b70092145018080d011881701242c0006808c025904e130003c0490124049110101a440008ccf580c100f0a0153d007044020984fca9d0038210104cb672d9c022018802526d80a2028a0c001009b826d2cf8600809809402500946004050047011c0476002024023008c0232801013013004c2d20018409808e023802e025003013707d0b3e0c02026043aa54043818101054acb3825bc18800733ae59b92de0c80038086097800b0061004a94aa50005803080201200480120001448009a025009a002c05004e01200480032020027008a0228019011792023b08e40848082a2600d046c401804423c0060051400c0240288090005981001001180450145050006808c0228096830003004b014400b00e002002380a2024202400d011c04b012102200600940240090098004804a012004820c0022022808c028a0a000d0114046012d060006008a028801648400440480144047404801a0240096023a04400c0128045011443000800a2028801601c004c7f4014404710900203fa00960238828010542c00b2b04089009808e3fa00166040040046002c04f402402602580a200580700110144051002c03800880900288016304004000b0608046002a0243fa001602388140100128048012023000980160c1008c00540400462188046098001802312f202304a000d0144051014421400680960258096112003004b014400b00e002802580960232022011014404b011803400a008a022808a03080400450114045014402002400900240046011012004501205100068016ce082fe005804c04b012c04b288001802580960258a4000c0870053013d0810090434026009e840804804f013c049029001ccda121446c818080a21841e90054021209b36648511b2041202804f011c0490290012022809e00a8042413011c0460129c00008809e027809204a003820b082804923000140238016027881101107e41f9012830200929e20e8008e1014040046013c04f130001202300920248888009012400b011d00a009009e023808e20a003c049011c04712400140238016027881101021241842178046007b34646c83da06100280d3012406202480140688092031012400a0188062012438000503c60f1008e0128048046011804750080260f080ea0230045013011c047011d80400900920ef90f4012404c00b0124048003802202280160248098010011400b014c04c008008a02280160640040045002c045013002002794be024812801301141c9013c420808808e0e3809e1104048045011c04f10820220e0829c023a840011011597a206c90080701a40228096190003c87a06c8a5304820263f5008c0231082012659800b06a80490098344413917c04a00381a1206c849045001c0cfb2bca6b0481012535419c21e8142007bbd4026032e803004ddea013019b40180260250090026028400f012404c0120121007900e02400900a0803c8070120048058001e023808e02393000121fc891d060c006809923a4fe0016014403891d27f000b009201ca67009404b900a00e533004a025c809007123a48e8016006403804765441373010022ca9008c09a9410012011c0450119804008808a0238096402204404501180463010022023808c0252410012012c04c002c042806809802580160114039951011812e30100220bd808a02318080110120048013500900800980058024080503c046011404648400260230090024004a00e1fd404652fc504008808c416a97e18100480460114045008c01c3fa008ca5f860801201180460119050009809202480920112050807012004804a001e4038090024028400f011804c013029000910f443d10f4048204c0510144046025002641010f400802880130144159014501040780920ac0098840203004a0114010241001c43d10f400581210130144051002c09080880a2028802404110307ea011804624080244cd80ae005811101001240490125080406009002400901802030048012004844010184c100ae02f805081123d87f4002c24040900ae49f8016010a04404d04d192000e0014096927c00580828120114047011ca0100900c8022808e0604050064011c0450482026099008a025018101204c40470118120808809e026bb6000604140b9002c00c002181402480160248002c0b02ec938002c00c408009202300160a020288b101187ea000c824027809e43c8501013218411802840a100890920888018101103c049019804f20c00220260092005805080a013c04a0131012009009200580948003028815209c815141001c027808a0572012013013c04602b9009008808a023009e580003d48b042810a02600250c081ee07c8009113017c8dc002c00940511aa02311a005080408070120048048401e025008c024b020011012c047002c40840680960230016404203404a012804f38000160250090026820a00b0120049002c180406819c40380160c02034049012400b060101a43d018e007090041303200c851cc380009818e063a8e4007004c04a030400e40208140250178007240041063948116398806009009e027809e1c0005004801140471108020024008a023884401020808202080a20007103640d9036290003804801300450188020023008c006a40041320500940118c40005801802580960d0005000c013404d052002800600960248340014003004d013014800a001802580960d0004c00c013404d0520026006009a0260290013011c046002c80440a0116c690098230002c00c012c0490680026439009802600c400b012404901240c8006b198023109c200c0418cb01148551006020eba8090005802480e01e0045003000c2078090024009080a004007501d000b104101cc6410ac42a840301201140450115804007808a022808a80a004406d01b000b600101cc6000160060100c0d018c811012401500980940230092c01004404a0118048600401e025008c024b004010

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (69*i)) &&& 590295810358705651711

private def growthGroup8Data : ℕ := 0x41aeb53ad282800258a3513144c21400130a4a868a1a10a000901280490125050004428c02380a2808083a137011c04c410041909c808c028a02020e84d80460131040106426047b1134402804244a511dd6414100103ed2890a229208008625dd627580850004841aeabbabc828002c15121e8849620001d095311ec4720a0011054487a2125880006423ac41b10c828004e62b6209885414002708b0fd4ea5982000e84547ea7528c40006009425b12f0828004a43e50bd42f1140017088a860a1810a000b151542d50b0850008c220a15a852428004a10c31688f62c000170878f6031d2002412843c7b014a9001209421a0a681c8828002e10b509d427214001708430e8c3a20a000f60107f41fd0850007c20ec39b0fc828003d8671fd07f4214001ec001df677d90a000a1eb889a22688500054208c3e009a804104210361d404d4020821216a818a0888a000b61ad36b4da0850007c856a062816228002986b503940d214001f214a19086408a000a61a940a5024850005b0d2559903642800298682c4895a214001508094be52f90a00118401d2374888024094c4107ecc3c92000320fc74693f8402401d30dba34e8ca40400e83d93eb4fa880a009308c2fb8bee828004861220b482d4140013079a7ae9eb1014011985a0f283c5a000064c2b20d483680500320ed01300384024013076809801c200600b60b5d0a740885000900943b33a10818002804a60c1d0541400140253a020fd20c000a838e41390510500090d4a40939fa82200206a52ca5cfc40500109e327889e108a000a607d3b84edc850004cc1b206c81e40500498194ea53a8214001230997b85ee20a000960513a74e98850005c1a85ee17b8828004a0d373a5ce82140010c0827409d090a000b0118815267c850004480e9cea73e428004a60a7395ce64140024c07a7329cc10a000b982474f1d31050004c8069c52712428002e6081d2c7494140017067270c9c310a0008601d37e4df885000447fe558956222800218051fd07f421400211fca6da9bb08a001083213734dcc850004418e2e20e80841002d7fd4dc9371214001002326e04bc90a000883188f623d885000847ee9b626d422800217fb4da5369214001730110bcbfc2400210980485e5fdd200107c1509a0b982480403e09972bdcb1408201704c395ce58204100b824829b0a6d18000380860208078030081e09072948bf240040f047b94841692002075f587f28fb08840070c2c5198fe44a0003d7d724763ea214001e30b154a48e930000e5f587f28fa08900070c2c5548fe44a0003e72c4bf12fb130000f03fa608982118001197b86e61ba53000062f804bca5d640420317bf267c99f2c000192f63b8103ba60000a9ca12d04b384140082f6636e8dbe81400297af71e9c7b40a00151eea5549540b0000a5eb88204ab08600058dae7720fe44c000463da4a7d29c1090016bd52542950130000e5ea529b4a68a200082f5094ba52c49000457a74a3d2933400022bd3251e4979c000101b3404801153000060d8294024fe8c0004d79b014c0534014018bc9a4ea93e13000128f4127949dc8300048d8293da4f48c0004978a1fa499f20c001302ac7991e5900a00d5e14aad2ab4980004af0880298b04c000297844014c582600010bc19f587d6100a00d5e0525049208804084bb9391a4b040220425d65de577940c00132e9ce4492590028105dd88dc2371030004aee69232488440204204848f923f304001b023a47c91e984000c80fd22948a0830004aece01c14be480802576600e0a5f2404012bb28d16345a0600081a4068b1a2d03000400946859a16818002603a488d22222040152e2807030aa2800125d7d20822fca02008406647b14be420084671b47ad014104101abaea36a8fd912000980c51fa1fc8a80004aeb844b90c2448002603047e87f22600012bab0fc840392080085d551e42f348810052ea88f3179a440802a71a47ad1e9104101aa70a3c85e6910200a5d3dc414780d00008ae9a55a16d6418002602b70f1c3b40c0011014a3ac8ea9020412809d1d14740810209474e556955a40280265c2011c04740140132e0a3831d292040085d1d1c046fce000048cc8029808cc0100463a246e11b71110010330154a8db108800880887f224748c0004ce328d3a2e6208802974546991a62300012b9f0c94028a08200f5cf864a01450810072e765fa9a1640a002201b4659c272a0001d00d10c2e12150000e8e61c234640490004c0324691a1640880297374620bf530040140250098024a1800085cdd1872fd4c0100547268c322e620880297341fd89d7210101eb9993ae4eb908080f8e407f645e0490004ae648c1230240880297311fd5179214001300a8fea8bb90a000918d0ac02b010c000440231c597ea408802972c23d88f62c000191c4a2e88b9882200a5ca87f5275c840407ae564eb93ae420203d72a45c4bf52044015008008a022a1800090128a9f2a7d0c000440188b19504409002861644d91353100018b8b91b4646902200e5c588da27dc8240072e2a4fb9440408803a37e244912810808151bc102a892104040a8df1126449441010446f640aa234408082012c013c04b409001d1bc9cb8891880840d8de081544908042068bf402900a2808803a37231d511d1004418b8a113447b104040a5c4c8f623d88101042e243f491ec4021035711267c89a20044191b8902a88d100220c17d404f012d0240072e1adfd223240300205eb21840383200022b86112e455906000a17708da23688110058baa46d13ee412002c5da2368d0b20900162ea13ee685902200b9655bee6fc10480054b28b7d2dfe824002a5968d9a365212001afeda2043f510102127f691021fa88401094b2ada737d4824003636243f50fe212001b2ca2deab7b209000d7f3404f013d300006c6be87321cc412003dfc816d05b4409001efe30250267230000b7f141281339180006cb18b74add08140029fc316b85ae40a0014fe08b48156230000b7ef404d0135180008bf7802580968c000456e920448112600022b7410c443113000115bb48802248980008809402480908c0002e58401240484600026fd70b262c9a05000a8d40efb4320580008bf56414903a4c0004634e3bed0c81600022fd6105240e93000118d310c02e88580008bf5843910e44c0004634a4300ba21600022fd590e443913000115b923482070820207adc673b9cee418004657e8d19bd920a001e2c59c2a40894080120f7826b209d0c0004809402900a6801804404a01480524808006fc6953e533a180008155004c01250c00043f0a83220cc4600049061418105f180401337a20b4dd88c02009414c82100e04802070a2448e8070440103a56c8cd2336200c020fbfc66519994040107e023388cdca010082d7a55694be40880256bf297c82d3004022b5e94ca52f90220097dfe3348cccc020082d7a46917ea40900216be2fd482d3008022b5e91ec5fa90240085af0bdf2a7c803001c65e827a008201800c4d120b882e200c01d379b75682512400117df9ba96ea0b000092d700260098801803415c2afc9f7200c01cb5b00a6029b8000080128053014d3000044ac881b2070408084503440c9030040c007375a03c80e080600314b4bcd299c803001a022808201c201800d6af400db952a00012b572002dc999000095ab1b913ffc888004beecb5533309400025f765aa1b905200012fbab71eb4b21400097dc9b8b5a590880049ffa7fd1fec1408025f6d3fbe31a2204012fb51fdc7f61c000088c60fea3fa48810048094286821a8100838fe83f9cfe4120401318a9fbc78209020091438fe03f7c9001070a1c46913ae480083a6ea3f44fcf1c0001d18897ea46910140087da4046011500a00400940258070840104a30e2fd49d72028010fb4008c02420140087d9e5583f09041004c60a7de46142c0002167b2474038200881c49318e201c080440e7d86308208080110809f64101f5e42080249262084038100881cfaf9f507d39082009057091d00e08022073eb4fac89e48008825f587d5c4ee4004412fab3eaa27520022097d51f4f136900110489b24bc9f3c60008322fe3e3cf8d080c0067ca9f267c8090021159bc96f3de8850005acdc4b79ee8488002d66d25bcf702140016b3612de7b6912000b954cf573d5ca400084aa47ab9eae64000425503d5cf57290002117a9ec27b0902080b7d00827013104800645e67b11ec4408202df3f209c0494220018f9f018e063a18000b8bc0f653d88890005be7e063818e8042031f3e031c0c74300018b3492de7ad10a000b59a096f3d68890005a94c4bc1352860002e2ea3d74f5c1140016b32934e7ad90a000b5990f5520b4c80008acc640a1ea6460002df2e25e4811206000a025008c023206000b7cc09ba2188a20002be5e4dd10c46100015f2e218881120a000af969e9e43110c00058b80a1c285c430002aca848e933e40300465443c78f1920c0020f96008e023a06000595143bc1271030002be564d3934e41800162da3cb4f2c20c000b2a1057615da06000b7ca899f1fa4830005809402480908c0003004a0124048460001ab261e4e5101060005276ca1d286c230002be527919e3e4180014f1b3c68a1710c000af94116240891100083c24cb332cc442008be4e45890224840021f263bec81122200111669e067808910008591081122c4809007ca7601a00688060009f1c3baceea200601b1649dc6569120080f7c6845b011d0804084a6f163c58c830000804a0114045400601c025008a022a00300d7c662c48b0c86000108b467a99ea400c03845a33d4cf5200601b29b458316020c0002012804601190018070094023008c800c03445735083d4400600476a9da476784c00028ad0eb93ad8400c059d9260d1d90230000a2ba3b1cec6202011ef888894d89201008f10e8ec3375c800c06888e48e90c4430000a2b63b00ebf202011ef870884d88201008f7c347e9205c860005087475a9bae400603a5317c3162340014251589d5c7568b0000d5868e993a5c980006be147500066400284961d3a8003620014251569d3474c0b0000e5868e993a5c98000745567411d002c00028423218481b20014231549ce84ef8a4000f5854e7320b4920007882840e11627000040e612520e601c0001a72f98c84ef0e0000b105081d2070b000092c2240e90385800035efc6bccbdf410101af7fb5e871f208080d01280490121180003c53f14f1c8a4404021609391c3fe400301ab041924723100180d7be629c390488080445367211c7c430001c178220004c418000eb05008c71fa08100d582560838f5080804452e71e1c76406004652601180464030022b03c522649104100855ec3eb0fa900c0013de2454912e406000a52722688b120300200b8123048c10180020ee8e2938a080c001451e019b5c0408403d5f800cc3e3404201f146915445c881800257d0e17226c809005451670a1c2620600095f3226889b2030011291b5b6d6d201800757bc7f21fc880c003abe2027809a806001e286207ce071202016f758fe267a910100b7ba403425f88009041baa6e99b9630080083bd3694da42c00004aee1a246d01200208576cd8f3638e00007ca3ad5bc4fe6800039ee13620d892600022f70102a3f4a0c000a35b4d6b35a84c00054db46ad9ab4320000a27a3528d4a160001aaeb9a926a4930000d89e0d44350c830008ca28023008c81800455d589bcc9220120101d390bc45f2a000110cfc87a2429a000082b921cb072a8180009ed7344097920c000528a933e3f4906001004249a7269c8300012b8601b1a5a401403c31934a8d2920c00051369a28689886000256fcd16288082100644d66889a1e21800095be267ca2020c0011288b53ad4e206000756e87f21fc8830003ab780288096818001c37733e8cf92a0001af6606d81b5b10000d56c8cee33b4e000074a1ed4644c66400035eca3398ce7230002313099be66f080420756c08f61fa8802103c4be66f99bc208081d5af23d87ea204040e02311004401c0000c9434bdc0125002103ab5840d90364500039ec73308cc52280020644133c63a898000331fcc7d31f02c0001864c4bc92f2460000cc762678c751300006ad590c2658921001156a4a5f00d0804804995a63219582100844cab2778ca710404201a613bc655104021132a4c5732a02101084daa6474492408403e6d6326e24b2042020174993464ca00c0077b00053013d0060063d7e64a9928403001d5a82b00c8d201801b369991d1249021010569cac03234806006c48a645123a400883a5080ce033940c0023283867019ca06001194195a6011900110719104cf18ea2600014c7f31f4c7c0b0000a19312f24bc918000531d899e31d44c0002ab4843098e648400455a369c5a702a00024ad114ca01a10090095684926246090400498e455198e23010034c702a8cc6f140801aace112e636180400d567089731b0c02007063e023aab2c02003431f011d559601001cacd94be01a1009009566089769908030094d9111618b0202083a6c788c0c5c100841c63298c863188402119b2e230317040210798c248780682014028c602778c54104042018c93bc62f10402119b1622c316040410798b462c80682024024c56315cc550840420180860040ba0c000f0bec02b00b080220705f400b003a40110364ef0bd8827450001b27705ec40da18000d55c87e46924e00007aae23f934927000041e8b012c04c4180020010005600b82820020ba4811002d8010013d0a02480909400039e820b6c2da4030004f4085b616d20180025590045308d040407c43660c182a1240008c1b3068c19104101510c981c606882008a0b4491d304081040585981658fe2940000955a2188bdd310001000f005600b08c000279ec9a02f28a100093cf4aaaaaa88300029e792680bc5284002414d9768408905000a55087f3090d210006bcce5bb90c44300049e662474936230002510696e65b88880410798cb6c2dd08402083cca5b590c44300041e6424748232300020f31b3e25b690804117988a1a2188860008bcc248e9340460004428900680264008826144003c01220044120a1c0220071002208850a0100036801104089120bc82f110101af2e16cc5b290c001079759e800718002093cbccf48038c00104a4db01440514180020a9b0092023310000d7968b582d588600063cb45ac16ac430002de592d3cb4b4180016f2c969e5a5a0c000c9abe1f82d1c940006bcac40a10287000041e542d04b3f218001800c002800aa03000200680140054818001003c00a002a20c0009e500114045406001cf27808a022a03000e2c7cb1e2c7041800284ae58c162a40c00142552c4896f206000b0f696145838a0040b548cb092c18900205aa3e3f9123a460004804a013004943000200250098024a1800112bd8a0420684c0002848840d904e46000161e625408211300020a8b902a40a91800105458af22bb4e0000643c64cf133c2c000315111fcc7f32600018a880fc83f913000128780ac62b18580006aa1a3f98fe64c000341ab08b4ac0424001a0d5845855fa14000c542000b0054808208bc5843115744088045e2b25e48942084022f152a0e113a04201178a55060899011008c996113844c81800461d62ac8a231880018f1291243fa944000c8750ab2228c610006bc485598fea508003404a002c0454024020f0c33630e8a80101107ac047011d0840048094103808ec1000241ef013c049421002525a801602320140120610a8f1fd8a2000703d6022808a89000381eb0120048488001ca750fea3f21c000109a5ca812a008840074964024008a980003de0502e9992410801ef00900e3f8960000e9a58a7d29f0842007cd2a53914e032000266942680a6416000150df14d6535108400f77f089c298ca04007bbfa48c14c6482003e4ac07581cc410801525603a60e9208400f53959832474c02008c376cc033044220025df801181ca440801d255a9c6a71ac0000977e004653850c0004bbf0a70808c8220024151002c1b0402201cef8b2be50b108400f77c195f2854842008033e508942242040454d224748202810024a68b2ae00a920040f778d4cd002d800806bbc4a658016c00403648b7784812610001aa5f10c23f5140201205b0823201c98000682d6a5e01c6c0400221aa1fcc00b2102023243808e005a08101127508c51fdc38000693a44628fee1c0003a1a624747f12090025242808c022a04801299dc9c026fc30200682be3f50020412004a1a226f800b140201aa5a105a005900901186809bd260060200682be430802041200454b32080820200501ca59102a40a900280e921015c0119010407c9060ad808c840203004a01440494240026ee080a2024a12000e99d2673002c40280693484d193421480041dc101440494240020ee080a2024a12001152ac97925e084800643264b612d4188002c96d25ac96914400170c892aa4a7891000e5288954253888800729424089028428002d4a0250c00b2009020a4f917e48c122000876e482d8630803008293c416905a410804647b0031dae400480649a12644980a0200b044800c9998801201bb50006430e408100d491247091b20c0022a47923248c140400f012a18404310120090094026001880090280ae002c00c400181405091ee3f51001105012886121c500088801e4414104e460002217e237c00b1021022ecf11b6005901081185f08bd22ec70000781c445e1174580003e17a22e48b71820014070917045b141000a766948352092010053b32a40a900900802a17622c08af1024014a3e9100414901200a85d08ae229c40900528f4449103a4048029d9401600584600014a3c90c4005910080d51e4862002c900406a8f0c779144600404547721858ec2600024a3b8fc8c75150001251d8811639080600928ea44bb1d0405004946f20458e420180250b490c4417148000d76300460115240006c2ce44a10405100039d8b0118045488001c0598170026211000d02cc04c02dd088006816605b009884400340b301300b2422001b0b090c4449128000d7620046012114000690d843590d020a004145d219000b201101e03e90c44309028011857083f002c410405a8aa41f0016408203a15a20788231300016a290fe23f8911000e85608182058460005a8a23f4902a430002c05c1f907f3300802002d8fe43f8940200f

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (69*i)) &&& 590295810358705651711

private def growthGroup9Data : ℕ := 0x13240ea2261cc8e128103c04d157c55f0149c02004009e029809e02780e0208013404d013404d3014016025009402500946028050bf523d88da2368c0a0044c890a3c28b0a220a040f012804a0148052103401331dc2870a14282828103e641627d89e6281050207809402380a4027980a00998ea14084fe13e414081f31cb13ec4f313a828103e63d84f613b84e9050207809e3ef009e02780e02080128036012804a01c042802500a402500a4403802c05201480520148c0a004008c02500a4027980a00b84ca131014804f015401f317cc66c49b12c002b04e62e98c98916254005609cc5f091cc5d09100e041398ce12c98ca12b01c082602780980250094809082004f014404a0129042104041a106882331800e0811621004a012804a0340824029009802500948090828052014404a01290421050f960248f94025219000c1f240491f2004a426001cc42009402500940681044046011404f0149805007c87521cc21d21c00a241261c186f1ea1d320844414c3230c6c3130baf00002879d137479d1375e000058f383cd8f383cdbc000091e687991e6879978000161b00f301b00f30f0000264204f9d84561108d0009062e18bc1f83c7982020e013c04f013c04f00a441418b862f07e0f1a62008308da014c8dc237002910500a4029809e027805220a013c053013c04f089801002980a6025009e606002004f013c04f0fa400b409c8409f3b08ac2212a001261058411dec77a016801454cba1ce86c83e22c002404c013004c00e002b00700980260070026140220e013c053013c038082c02602780a60278070405804404f013c04700e0a0900480a6029808e01c140600b60cdd0990608dc00c4414e81b05320b11b803088286d6052c4c3183c150104b0305ee17b920701b00091a58696835854d0150416c0930229d1c81802a20480480114751130c350004029e023009402530a0012011c047014404c6140024025419a02505d6038082c7471d1404d600805440a0e820228e82bff80e08115fe97fa17a20bc0602426bfcaff216c41760c0484c03882ea0b90154043809007105c416e02a80870121cb872e01217ed60024212ff4bfb0594168001b04872c012c04b015403480580a239580a202a807100a5fa57e87f260ab0682028bf22fc739b0e3a0d0402c04a01280491c6802c807b96ce5c117ce5b801980d0154055011404778000200228092024808a2c080447111c46096012c1a0805809438780aa02a8218207012870f0154055049040e0250e1802a80aa052081c04a1c30055015408c103c1150448de4bda222800b1bd46f51b88038348002903cc0f0134cbda18420317c55f157c45f0c3c00092f84be12d70be087800135ef57bd5ef17be0f0002896925ac96aa5a80c4083805117f063718dc50820540e601c4bd00230206811021c6e05ed17b403a00151f03902e40256e034102804901200490118180509b8e0e37807243d039001321e9c6e71b803601e00260250094025006c03c0048053014c053014c18500480a602980a4029830a009014c053014c053660001002900a402980a6cc00028052011c6861ae883040a02720b200a202598600141ad46b52429259300842235a0d6842f24ae50108486b31acc85e4958a02109009e027809e027bc0000d013c04f013c04f7800018bbd2ef43578d5c0d80020051012c606012803820a0d5835580a2025b06001107906aa014404b60c00243520d48485249860108443b91a88051012d83000880ac0b200a202594600141a817721a7c04f082182834e1440646806c018882a04681165cd973003210406e834a80a20258c60009011404581100456088018023008c023008c31800263be5d917648ef40b800438a4e2938a31de006c0081a1068e80ec68d180c01a02500921cc2b9884280246841a3a03b1a346030060a982a64b892e1b00600a0144051014805260c001202900a402280a2c44004404905d4052013c48500723868e1a38401c0186010014e3a401191be30090223f90fe43f910f4018304c65e1979746011580810880a202880a20289e000145c9c62e01897260740012e08a2d04bc8c580c3003113344c913144d0035009074e3088c22023204a0131850046184461140c40263098c220230c2281a004c24e18440461845015009a260897a25c896806a00b178a005182e009005501a2f00c13004400e0138032005178460580100314050bbf003835b003006c008013c052012c05100d4024029008c0288c0c00aa03404f012c3e90118027006008c02900a22a1806280a013c046012c34a00d80100250094025009401a803804a012804a0128035005a258895a254894806a01220b403817d05f3124402241680702f90be225200445ed17805ed00f40314050bd82f60bd801e806c00806fc5e8054834a00d80102f10bc4029009e11030285e0178004f01482121040bc42f080a40258408c0d178004f177c051080c418882a208df9369c186003110b4429bf26fa8344006220a88237dcdf8865000c442d10a6fc5bf00d8001802880a22e78b74186003005101445cd130c3440060b542e60b9825b961000c7f705cb136c0512d00016882a208da737da1940031103440d103440c3480060b8c0e83fb2fec069000c014405101440510d20018022808a02280900a4084404f013c04f013c070205008e2d88b512c80b1000d011c5b3169403847000160238b622d44b1c2d0002c04716cc5a500e11c000690c2023808e02313004110544151054415106a00240228b4c2d2cb141c4003404503cc5a800e11c0005921444300ae4168050c117efdfbe8d6635806a00222d08b4001c10f40e0804c59e167403821e81c100980702cd0b2c2cc80d201400e0596165c59501a4028861a18686121820d40049faa1641bdb1638035005808e416808e0291848011011804a95fdfa7628001602900a402900a4c02082058c01144c96f6801c1040092025009202500702095b716db5a6d69e18a002802480920250094308082408d011405315b46021040098024adb254c81a2009011c08d014c56d18084100260092b6c15320688024053014c56501186021042dac2b40acf2b91c0201415a0567159404b1808410b6aada92b90070380105004b012c04b014c0d1004ada6b690aa40658c042085b456d15b416d018a00102530ab8b668094068085004c014c05301308c10048a2828a0a86023b210012209c53d0640038020c81cdd68a7229c0a765900049bac14e453813fcb20009009429b808c01c064041404d804601280380c8082602500940250096990004c04614d404a00e032020983e4213465801c06404136e7c04601180382480824024009002900a418180396a65a956a45a8c6280070a4229100920248d02009148852101240491a040120248a16290009205480256a05a7d69b5a7862800a009213a8a16024815200914247f522180380c8082402900a402900a43c0004c143016812005dc780004008c023008c0230f00008140c50214045001e00026028808a024acea3400830051012004c59d054010612f24bc92f24bc8780013131c4c613144961b00018023096a02336b6168002c04601184b56d684d0005808c259808cdac8d2000b12d40460119b581940017373acd6b3580701601041f367cd5f347ccc6480063e6cf9abe68f998c9000d25bc815204486f061042602496522508070250103004922184a100e049020680a20229652b2982b000f012c045221965205a001e02880a202880920aa003c051014404b0124164007808e0250094add00e800f3d00f412bd0af400f001e02880a279c09301502040051012c0470118032109891024400a202898a000b1240490012c04b318001640e905278780700c0902c04d013404d00e0181205be4623e08f401a10038027c8847811d4034200700402a80aa02a80aa3c0004c04a012804a012878000980a402900a40290f00007012004801200483a00020022808a02580986300044047011404b0130660009809802580aa02900c30020f143c50154052018600402900a402900a4009881c451013004b11390610012c44b10886c21a86c00020150054013404d0c01116f803df8f7f85f0020e03404a012804a1024189003ca58027809ab0320180880fbc3f501283ed003050f295009e026ac0c80602203ef0fd404a0fb000c143abf8027809af7980580880fa43e9013c04f18300046999c621f287c8606004404d013c36f015400d801009a02780aa02a801b0026b71add383a28a003440e019809e026806c00f0050d0001180468a2002c107808c0238092026198000a011804601455ec602400e02880a202880a2a1100300510144051014582200600965100096025824480c012004c01300480b2002128d00a2025aba881802203990e8c04a0e60030143ca300288096aea20600880e643a3012839700c050e0288096ae53db201a02203910e4405101446300011a6669a871e1c71860011012c0510dbc05500c600402580a202a80aa018c009a9e6a7cd0889a803110380a2025806601b00740140118046340226800d041e559809002400900c2203004901240490125e000062b5cad706c41b098900110d643580d5c356181801c1aa06a61a906aa303003c047011404f014c606001c48f1233d72f5d10e0011012c04b01440510980418025809602880a251008300460118051012d8300088662198065e1970c0c00e0cb032b0ca832d181801e023808a02780a63030014047011c04c0130e04006808e02380980261a0800d0118046013004c680801a023008c0260098c810034817205da670c74390009008e02380980262c0800d011c047013004c541001a023808e0260098181083404d002c00b002d0118011882620061461f9400c1230f8c3d0c20c3c2801824ac1ab04d294454238003d58155fd57d0058041846c9e816fab00abf838400d012404801202ff00c901e0ecc9e4abf2afa0e1003404801200480121e0000780a4024858802400c2407012404900ac02c003881c024009012800500c4103804901242f700a018820705e20a985e0f47bc0000f0bbc2ed0bb1e8c41c001e16fbd0e16fbd061e00034048205c04888803a000705bef4205bef41878000d011c04600540213008820023008c01580580071038bd02f41a1d008006a00404c413104c413133000116825a080048029300882213104c413104c4cc000480480a64298002c038805009802380460142204412012c047008c0284208824f393ce2f37bce00f0004c048011c02300a1042209050c1430030013801c41454f82810a04048038102002880a202880a2630003027709da1fe2d848c0406808e02380980249980005011c047013004c330000b26b49ab26a49a6780003de4778b9e4679142700053c88f21bc84f20826400a78c5e4078fde3e21c0014f1ebc78f1dbc74219002a4d10610184002c838008809e0240016023a818010543023008bc00b40e002202400a202880902184040048012c04b01204308083c5f353c3bf0ef05600135429509002c01500e08220bf808c023001621c00424c993224c79318f00007809811104420229a08009088004c087c04838100121110098110808c3820024220087c04c011cb04004843210c009e0261448009011400b0608045202a02202400160bf80902054040046002c182011820a809808e00582fe0238215012012820d07ac20d1310022025041a10683d62430045e17013de160124894004bc2e027bc2c024912800e785420c78502092250012101809e1010016154004c82d53d54f453d8886008b35654c335454c0928013014de0d011de0c1290026023008a0240094988004c04f002c04607c008b009009802600a6026062400a07a804a012804f4c0402403a809002280949a0003c0470130046012842300a008e024808e02390490120778048011404a4e0001c027809e027809e3402028047661000b206c24a008008e0e80016026049401007441d0002c04c0928020027809e027809ec4020281c8011804f013c0d040529c4023008a0230948011011804f0508049015101ecbeb2f602491b20612028048011418406f83044078368023008c02422410130118046012c0496090020cb7b2dc00580ae01c80447ea011804601148160090fd4023008c022904c01265b596c002c12d00e2024430808c023808c40b00448610118047011882600890c2005808c0231016011011400b0118045202c0220238016025008a8064048051014405100540162068096025809600a804c40c65a1969002c12d00e40240d31440005cd1401e0045deb535019a06651420078098022808a005a8900110654193002c046016202802332b0005904e224404404a03340480121141007bbce023808c0c3380800e061c0cd0120048458001f247030c02480909c00038047011c0490054d00207b2a802b80160228494010011804c012400b07200220232994a650016406403804c013004c205ce40006809602580960258b0200d0114045011400b1602022023809202480162c0403416705a012e2754185006809202402c8022836001101440510118051640101c02480920230092c8020380510124046004009140982ad0cb13524d281a801104fc13f04fc13f1e0002609f027a44d801a03410280476488137011cc20088b242023026a0231480112647804604b80463080222027809e027824a882102c115011400b0434420605009802600980262a0800e012804a012800b2c0101e08700980260018208903804c013004a0030448205112e43d112e005884481303fc0ff011c00c01508203f5008c023008a502404804a00300d9002c214405809400601a8005842880b1fa8046011804b20a20240230fe8005801c0303040046226800b003806060548d8060018c023a8820110120048002c00e01818212350180062808ea208040045011400b003806060881880610184ec82700012919c0c002e40475104016027809e005801c030302a46503000bf011d441005009a026801600700c0c0b02f80bd02f5d8f4038024050815a053a8d242440140a102a809f51a08a08028142046014ea339091005917c04a51994652a80024053009a052809807400140a1028009f51908a0802c8b802528c6a311490012012c09c012409b03a000ac69b1ae442110600b804c865633400b00300606078098a2e00160060180c0b75dd459011800c103081aebb28ae0228016209203945801dd45701144c8006b1700228fe202e842a00f

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (83*i)) &&& 9671406556917033397649407

private def growthGroup10Data : ℕ := 0x9912450913e148414081f31dc89d226c270828103e64175a1d675e21050207cc72eb43acec4ca0a040f1b05440757588d4181022309bab601b3ab4838004420d623143f6209030409041ac46287ec45a060811847d43700d943721c00223d9487a62d18b44a8002d85974a1d279098850105cc389fba7ece8cb81000e9d193f04fbc91d202c01930d0f063c0808c805803a0f54f953e44f8ce08004cc2e9eda7b49ec90a80119845d0c742cffe680801d074ba0ee83482e82a002004a60bdd0460b905010541c09e5b9ee9e41a00209837d3bf73bd3bd340041306e27629d8275442a00426074e0180960211500044c0b0654192bff20a800883149794d947f52920019062146a9b10fec48c003a0c325e47f44d78cc0006418451a8fe89ae192000e82f49794d647f62520019052397ee5f10c48c0402e09772bdcae4c9d1808058e0801c10bc42f2040c11821c7015f557d44450017042b93a646a62440c102a0847270c8d4c488182050c2c44d113401c11c00118204c8d4c1d3063240015040102a41399fa462003207e32353024c04c5000540fa40a904e67e91a000a9ca40384b612e210d002237225bc96e912e484102a5eb00e12d14b4c834008cbd4430a59244d111020e81b52a52424909214081503647b8e3bb8ec6c0004606a4a3528c4a2c84c0040d82944a510943b3000125e008bf2994a6521c0010bba105a556955a43800225cb1a50a2051e5030104407d1e0477e52f9064008972064a1a2c69140098272e30d183458c12801304e71c483920d2994885004c06e0382ec0022a10a00980c91e600e0a91201c01f017a3cc01c1522403803e02070c9c3146a08d0004c03f1cf385c5ee302200a807a39d70b8bdc604401500b10c2e10383e560004172845b8d0b225c8141043fd31b6913447b10a200b7fa236c23d88f62190016ff3c6d64cf9134432002dfde8da899f23d88510058b7c0a08b862e1229000c7f5c97925e4ab325800193869038879134e4a4003259301144d001151480060b7c2de8b782dda29000c7f488ab22ac9792c80018fe521d487521d658200325917f1e35e96350190054b1f1aebf892c6a06200a962e5898d69fc04064014fe111004490fd44c00849fbb43610d88d549a0005bf74440112443093004117ee482920747ea26008252c3a1a28684e024c40035fb0208c80700e09c0005cb0c867a19d37f934000b7ec0823201c038270001afd791004490fd44c0104a6fc424908542085024073f3e843a10c4cb920480e95e9f9c6efe57968040252bc3f36ddf4aeee0080456cc41b48612fd4e02001bf185faa0d641698140115b28950418c038220881cb6112a0831807044090385425af56bd5af5d000042d824a8134001c110240e95a487a012c53460404240234656824a090601802e56821e80460119a200084acc43d008c02332400110118fac2fd4fac2808410fbd17ea47b11ec6010821f7d40f8aad23d8c01104808c7d617ea7d612042085ac87ea408101a300c016b3f97ea5fa9fa45c0004a6e83e70f9b3e60603001835843090c243098060117d0490a242803843008212a5934e7a71e36450203a54a2880f4a3c6c8904074a7e7871e1a78613100087c94efa3be40344007004f921df077b8068800e009f143b60ed73b588680013e125bb9d3a3f510c0212585c7f2375c7ea3048022f8280920260092a09004561421c8814399c8680012be46789a1201b13002127bb4e0b2558e09202440eaecb564d589aa052040295bd33c4d0900cc9801093da26829a0668110422070d68cbf32f8c852300418f623d766461916883001debc7aecc8c322d086003bd83126993064ba10c0077af1ebb3230c8b441800e199190e643190a46008326d02189a6c00d0904804ca04024009040ba0c400a9b3886269ac0342812013280808a022902e831002a500205da6900d110280549fe40bb4d001a240500a7ab8c5f2270034240a01418a913852f806860240243152460a5f00d0904804bd5862d94ca01a14090097aacc5f2460034280a01418a913852f80685024025ea8316ca8200d09048048044015802c00584c0802007802b005800b118100418334aad2a0016d08000956b30bcc2e002cc0900149d21718016ab4a08a00b93a42de002d5664114016f3f8098026102eca00021e780aa02a72f090680053cec409978240890d000a0128b922e3800b580200402517205c60016b00200804a2e3cb92002dc0080100945c69720005b800802012800b002c00b4013004025171e5c70016d00400804a2e34b8c002da004012a9641391185c3930080d79b4b851fa4b84320101aaa513884039704490403954122308072dfc8c0406bcbe5b511005b4918080d79549a7087c0174148016f29bca4f28801680c200824e013004954810c0802c9b30f5849a0ec238001193661ea093024b4b00020a8c905041395ee46040164d29aa1e3878dd830007bc7243d10f4a85a06080a78b950b08b822e48c001202500a2025a9108190039e232acc9a72accd200063c444491124417144800c7884ab82ad800b20e0024f0e041ea7b841c8520025e1a2aa4aaa2364894004bc34554955046c912800e785420f53dc20e4250013260009e0e3009285200264bf013c1c601250a40074d36553154a48e970000992ec07d013c0464e0001d25d11343f9917e44280424b607c59a58739414007bc14cd2151a546118400a92cd99966619974c100132583320cc7b31c9810029e001fd880729cce800053bfe3fa94de5369a0400e9a489db293ca4d11c002124e9496524801641c003a4a320b482d002c8380084944416934e5259182010928482d269ca49230402124c105a416801641c0041df228d0a3328c881600693b650e9436005847000f925ca1f288800b20e002002500a2025801681c003ddef86d195d6570c4080883243f9100e403928200f779c047011805f701001d24700be02480909c0003a6842838a0d28304d0006bbcc507902acaa90c200f533c7f2247491d218401eef293f64fd00164244035de427ec9fa002c844806bba6ca3102e40d908a00d77487f565089e33808020ee8b28a41693c46820045dd065108172080843006bb9eca10fe84f11c0401027809df27789dd1680010ee68090024008cc420021dcd01240490119904004490c45110c2009108841286909bd26c09c21980020ee510c24bc12f06480045dc926f09bc26ec8904073b864dc1370005912101126dc9b526d09b3124101d338933a4cc8016284403ddbf2668997002c908807ccde4c393004650c1080d76ec98125f87f1282101aa5292d04af92ba6120045dba25049408638900882bb5800600193359022403524c926002c00c2005816ed580180064cd2408900ddaa24849200030a10207c8f400600193339022403524891f247800c204481ced4923a48e8018602103a477042c10d01254600050094006001923a2022403767c8e8002d8fd200322133091a84688016204a029d9d23587e4233c921007a90c45f905a0059c0080d52148bf20b400b380101aecac2e50b8c2e04c40029d931fd87f5002cb00406c8d43f5018a023304201002c4892218800b310101a058905c43100164a020340b12248862002ca40406a8d44461116c719141005995887f22288892a8002522f808cc7131c2950004a65421f4888221ca4800948b802331c0c6fa49001202b80ad20518de412200a057015444031ba85040140ae02308146371048802c8be02331b6c67a94001102b80a022018da428200b22e008cc6cb1b0a240045d7e023081475f5048802bae642a102a006108840d

private def growthGroup10 (i : ℕ) : ℕ :=
  (growthGroup10Data >>> (83*i)) &&& 9671406556917033397649407

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 10068 ≤ i then 7 else
    if i < 5201 then
      if i < 69 then
        if i < 11 then
          (growthGroup0 (i-1)) * 8 + 0
        else
          (growthGroup1 (i-11)) * 8 + 1
      else
        if i < 86 then
          (growthGroup2 (i-69)) * 8 + 2
        else
          if i < 2020 then
            (growthGroup3 (i-86)) * 8 + 3
          else
            (growthGroup4 (i-2020)) * 8 + 4
    else
      if i < 8534 then
        if i < 6327 then
          ((let z := growthGroup5 (i-5201); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          if i < 7531 then
            ((let z := growthGroup6 (i-6327); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
          else
            ((let z := growthGroup7 (i-7531); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 9301 then
          ((let z := growthGroup8 (i-8534); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 9804 then
            ((let z := growthGroup9 (i-9301); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup10 (i-9804); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 12 21 i j k E || localOK 2 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 12 21) db mask 2 21 i (rowActions i) = true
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
private theorem page1 : Segment 1024 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page2 : Segment 1152 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page3 : Segment 1280 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page4 : Segment 1408 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page5 : Segment 1536 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page6 : Segment 1664 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page7 : Segment 1792 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page8 : Segment 1920 3 :=
  by decide +kernel

private theorem allRows (i : Fin 1923) : guardedRowValid db guard 21 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 12 21) db mask witness encoded 2 21 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 12 21) db mask witness 2 21 i (rowActions i) rfl (fun _ => rfl)
  simpa using (append (append (append page0 page1) (append page2 page3)) (append (append page4 page5) (append page6 (append page7 page8)))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 2) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 1923) (root := 1922) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 12 db witness [0,1,2]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthDistance2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near independent smaller
  exact Erdos64BoundedCycles.GrowthDistance2.complete G conn distance cap floor ordinary atA atB near independent smaller
