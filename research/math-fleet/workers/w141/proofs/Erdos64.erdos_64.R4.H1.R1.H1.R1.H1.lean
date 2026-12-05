import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1
import Mathlib


/-!
# Eight-cycles in graphs of degree four and order at most twenty

Assume there are no squares or eight-cycles. Starting with one named vertex, enumerate every possible way to expose the four neighbors of each pivot. Certified paths rule out closing edges, and the remaining branches exceed the vertex bound or contain a forbidden cycle.
-/

namespace W141

open SimpleGraph

/-- Extend a list of distinct named vertices by precisely the as yet unnamed neighbors of
`c`. The number of old and new neighbors is the full degree. -/
theorem name_new_neighbors {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (c : W) :
    ∃ ys : List W,
      (xs ++ ys).Nodup ∧
      (∀ w, w ∈ ys ↔ G.Adj c w ∧ w ∉ xs) ∧
      (xs.filter (fun w => decide (G.Adj c w))).length + ys.length = G.degree c ∧
      (xs ++ ys).length ≤ Fintype.card W := by
  classical
  let fresh := G.neighborFinset c \ xs.toFinset
  let ys := fresh.toList
  let old := xs.filter (fun w => decide (G.Adj c w))
  have hy (w : W) : w ∈ ys ↔ G.Adj c w ∧ w ∉ xs := by
    simp [ys, fresh, SimpleGraph.mem_neighborFinset]
  have disj (a : W) (ha : a ∈ xs) (b : W) (hb : b ∈ ys) : a ≠ b := by
    rintro rfl
    exact ((hy a).mp hb).2 ha
  have hxy : (xs ++ ys).Nodup := List.nodup_append.mpr ⟨hx, fresh.nodup_toList, disj⟩
  have ho (w : W) : w ∈ old ↔ w ∈ xs ∧ G.Adj c w := by simp [old]
  have hold : old.Nodup := List.Pairwise.filter _ hx
  have hboth : (old ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨hold, fresh.nodup_toList, ?_⟩
    exact fun a ha => disj a ((ho a).mp ha).1
  have heq : (old ++ ys).toFinset = G.neighborFinset c := by
    ext w
    simp only [List.mem_toFinset, List.mem_append, ho, hy, SimpleGraph.mem_neighborFinset]
    tauto
  have hcount := congrArg Finset.card heq
  rw [List.toFinset_card_of_nodup hboth, List.length_append,
    SimpleGraph.card_neighborFinset_eq_degree] at hcount
  have hbound := Finset.card_le_univ (xs ++ ys).toFinset
  rw [List.toFinset_card_of_nodup hxy] at hbound
  exact ⟨ys, hxy, hy, hcount, hbound⟩

end W141

namespace W141

open SimpleGraph

/-- Interpret a numerical vertex name. Every name used in a witness is in range. -/
def named {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V :=
  (xs[i]?).getD fallback

theorem named_of_lt {V : Type*} (xs : List V) (fallback : V) {i : ℕ} (hi : i < xs.length) :
    named xs fallback i = xs[i] := by
  have h : xs[i]? = some xs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact congrArg (fun x : Option V => x.getD fallback) h

theorem named_injective_on_indices {V : Type*} {xs : List V} (hx : xs.Nodup)
    (fallback : V) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length)
    (h : named xs fallback i = named xs fallback j) : i = j := by
  have eq : xs.get ⟨i, hi⟩ = xs.get ⟨j, hj⟩ := by
    simpa only [named_of_lt xs fallback hi, named_of_lt xs fallback hj, List.get_eq_getElem] using h
  exact congrArg Fin.val (hx.injective_get eq)

/-- A simple path on four or eight named vertices forbids the closing edge in a graph
with neither cycle. Only witness vertices and edges enter the argument. -/
theorem no_closing_edge {V : Type*} (G : SimpleGraph V)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G)
    {xs : List V} (hx : xs.Nodup) (fallback : V)
    (p : List ℕ) (hne : p ≠ []) (hlen : p.length = 4 ∨ p.length = 8)
    (hd : p.Nodup) (bound : ∀ i ∈ p, i < xs.length)
    (chain : p.IsChain (fun i j => G.Adj (named xs fallback i) (named xs fallback j))) :
    ¬ G.Adj (named xs fallback (p.head hne)) (named xs fallback (p.getLast hne)) := by
  intro closing
  let f := named xs fallback
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hd
    intro i j hi hj hij heq
    exact hij (named_injective_on_indices hx fallback (bound i hi) (bound j hj) heq)
  have ring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G (p.map f)
    (by rw [List.length_map]; omega) mapped ((List.isChain_map f).mpr chain)
    (fun h => by simpa only [List.getLast_map, List.head_map] using closing.symm)
  rw [List.length_map] at ring
  rcases hlen with h | h
  · rw [h] at ring
    exact h4 ring
  · rw [h] at ring
    exact h8 ring

end W141

namespace W141

open SimpleGraph

/-- Numerical names for the previously encountered neighbors of a vertex. -/
def oldNeighborIds {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) : Finset ℕ :=
  (Finset.range xs.length).filter (fun i => G.Adj c (named xs fallback i))

theorem oldNeighborIds_spec {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (fallback c : W) (i : ℕ) :
    i ∈ oldNeighborIds G xs fallback c ↔ i < xs.length ∧ G.Adj c (named xs fallback i) := by
  simp [oldNeighborIds]

theorem named_mem {W : Type*} (xs : List W) (fallback : W) {i : ℕ}
    (hi : i < xs.length) : named xs fallback i ∈ xs := by
  rw [named_of_lt xs fallback hi]
  exact List.getElem_mem hi

theorem exists_named {W : Type*} (xs : List W) (fallback : W) {w : W}
    (hw : w ∈ xs) : ∃ i < xs.length, named xs fallback i = w := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hw
  exact ⟨i, hi, (named_of_lt xs fallback hi).trans heq⟩

theorem oldNeighborIds_count {W : Type*} (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (hx : xs.Nodup) (fallback c : W) :
    (oldNeighborIds G xs fallback c).card =
      (xs.filter (fun w => decide (G.Adj c w))).length := by
  classical
  let f := named xs fallback
  let ids := oldNeighborIds G xs fallback c
  let old := xs.filter (fun w => decide (G.Adj c w))
  have inj : Set.InjOn f (ids : Set ℕ) := by
    intro i hi j hj h
    exact named_injective_on_indices hx fallback
      ((oldNeighborIds_spec G xs fallback c i).mp hi).1
      ((oldNeighborIds_spec G xs fallback c j).mp hj).1 h
  have image : ids.image f = old.toFinset := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨bound, adj⟩ := (oldNeighborIds_spec G xs fallback c i).mp hi
      simpa [old, f, adj] using named_mem xs fallback bound
    · intro hw
      have h : w ∈ xs ∧ G.Adj c w := by simpa [old] using hw
      obtain ⟨i, bound, hi⟩ := exists_named xs fallback h.1
      exact Finset.mem_image.mpr ⟨i, (oldNeighborIds_spec G xs fallback c i).mpr
        ⟨bound, hi.symm ▸ h.2⟩, hi⟩
  have hcard := congrArg Finset.card image
  rw [Finset.card_image_iff.mpr inj, List.toFinset_card_of_nodup (List.Pairwise.filter _ hx)] at hcard
  exact hcard

/-- Split the four actual neighbors into old numerical names and a fresh list. -/
theorem exact_growth {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    (xs : List W) (hx : xs.Nodup) (fallback c : W) :
    ∃ ys : List W,
      (xs ++ ys).Nodup ∧ (∀ w, w ∈ ys ↔ G.Adj c w ∧ w ∉ xs) ∧
      (oldNeighborIds G xs fallback c).card + ys.length = 4 ∧ (xs ++ ys).length ≤ 20 := by
  obtain ⟨ys, hxy, hmem, hdegree, hbound⟩ := name_new_neighbors G xs hx c
  refine ⟨ys, hxy, hmem, ?_, hbound.trans limit⟩
  rwa [oldNeighborIds_count G xs hx fallback c, ← regular c]

end W141

namespace W141

open SimpleGraph

/-- Four distinct known neighbor names exhaust the neighbors of a degree-four vertex. -/
theorem oldNeighborIds_eq_of_four {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (fallback c : W)
    (degree : G.degree c = 4) {known : Finset ℕ}
    (sub : known ⊆ oldNeighborIds G xs fallback c) (full : known.card = 4) :
    oldNeighborIds G xs fallback c = known := by
  obtain ⟨ys, _, _, count, _⟩ := name_new_neighbors G xs hx c
  refine (Finset.eq_of_subset_of_card_le sub ?_).symm
  rw [oldNeighborIds_count G xs hx fallback c, full]
  omega

theorem no_additional_neighbor {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (xs : List W) (hx : xs.Nodup) (fallback c : W)
    (degree : G.degree c = 4) {known : Finset ℕ}
    (sub : known ⊆ oldNeighborIds G xs fallback c) (full : known.card = 4)
    {i : ℕ} (hi : i < xs.length) (absent : i ∉ known) :
    ¬ G.Adj c (named xs fallback i) := by
  intro h
  have mem := (oldNeighborIds_spec G xs fallback c i).mpr ⟨hi, h⟩
  rw [oldNeighborIds_eq_of_four G xs hx fallback c degree sub full] at mem
  exact absent mem

end W141

namespace W141

open SimpleGraph

abbrev Edges := List (ℕ × ℕ)

/-- Every recorded ordered pair names an actual edge between vertices already discovered. -/
structure Realizes {W : Type*} (G : SimpleGraph W) (xs : List W) (fb : W)
    (k : ℕ) (E : Edges) : Prop where
  length_eq : xs.length = k
  nodup : xs.Nodup
  edge : ∀ e ∈ E, e.1 < k ∧ e.2 < k ∧ G.Adj (named xs fb e.1) (named xs fb e.2)

/-- Add the pivot's old neighbors in increasing order, then its freshly named neighbors. -/
def growEdges (E : Edges) (i k : ℕ) (B : Finset ℕ) : Edges :=
  E ++ ((List.range k).filter (fun j => decide (j ∈ B))).map (fun j => (i, j)) ++
    (List.range (4 - B.card)).map (fun j => (i, k + j))

theorem named_append_old {W : Type*} {xs : List W} (ys : List W) (fb : W) {j : ℕ}
    (hj : j < xs.length) : named (xs ++ ys) fb j = named xs fb j := by
  simp only [named, List.getElem?_append_left hj]

theorem named_append_new {W : Type*} (xs ys : List W) (fb : W) (j : ℕ) :
    named (xs ++ ys) fb (xs.length + j) = named ys fb j := by
  have bound : xs.length ≤ xs.length + j := by omega
  have index : xs.length + j - xs.length = j := by omega
  simp only [named, List.getElem?_append_right bound, index]

/-- A realization extends by processing a pivot and naming all its fresh neighbors. -/
theorem realize_growth {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    {xs : List W} {fb : W} {k i : ℕ} {E : Edges}
    (state : Realizes G xs fb k E) (hi : i < k) :
    let B := oldNeighborIds G xs fb (named xs fb i)
    ∃ ys : List W, Realizes G (xs ++ ys) fb (k + (4 - B.card)) (growEdges E i k B) ∧
      k + (4 - B.card) ≤ 20 := by
  let B := oldNeighborIds G xs fb (named xs fb i)
  change ∃ ys : List W, Realizes G (xs ++ ys) fb (k + (4 - B.card)) (growEdges E i k B) ∧
    k + (4 - B.card) ≤ 20
  obtain ⟨ys, hxy, fresh, degree, limit'⟩ :=
    exact_growth G regular limit xs state.nodup fb (named xs fb i)
  change B.card + ys.length = 4 at degree
  have count : ys.length = 4 - B.card := by omega
  have size : (xs ++ ys).length = k + (4 - B.card) := by
    rw [List.length_append, state.length_eq, count]
  have old (j : ℕ) (hj : j < k) : named (xs ++ ys) fb j = named xs fb j :=
    named_append_old ys fb (state.length_eq.symm ▸ hj)
  refine ⟨ys, ⟨size, hxy, ?_⟩, size ▸ limit'⟩
  intro e he
  simp only [growEdges, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨first, second, hedge⟩ := state.edge e he
    exact ⟨by omega, by omega, by rwa [old e.1 first, old e.2 second]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hjB : j ∈ B := of_decide_eq_true (List.mem_filter.mp hj).2
    obtain ⟨jl, hadj⟩ := (oldNeighborIds_spec G xs fb (named xs fb i) j).mp hjB
    have jk : j < k := state.length_eq ▸ jl
    exact ⟨by change i < k + (4 - B.card); omega,
      by change j < k + (4 - B.card); omega,
      by
        change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb j)
        rwa [old i hi, old j jk]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have jbound := List.mem_range.mp hj
    have jlen : j < ys.length := by omega
    have hadj := ((fresh _).mp (named_mem ys fb jlen)).1
    refine ⟨by change i < k + (4 - B.card); omega,
      by change k + j < k + (4 - B.card); omega, ?_⟩
    change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb (k + j))
    rw [old i hi, ← state.length_eq, named_append_new]
    exact hadj

end W141

namespace W141

open SimpleGraph Finset

def linked (E : Edges) (i j : ℕ) : Bool :=
  E.contains (i,j) || E.contains (j,i)

def neighbors (k : ℕ) (E : Edges) (i : ℕ) : Finset ℕ :=
  (range k).filter fun j => linked E i j

theorem linked_sound {W : Type*} {G : SimpleGraph W} {xs : List W} {fb : W}
    {k : ℕ} {E : Edges} (h : Realizes G xs fb k E) {i j : ℕ} (edge : linked E i j) :
    G.Adj (named xs fb i) (named xs fb j) := by
  have alternatives : (i,j) ∈ E ∨ (j,i) ∈ E := by simpa [linked] using edge
  rcases alternatives with f | b
  · exact (h.edge _ f).2.2
  · exact (h.edge _ b).2.2.symm

theorem neighbors_sub {W : Type*} {G : SimpleGraph W} [DecidableRel G.Adj]
    {xs : List W} {fb : W} {k : ℕ} {E : Edges} (h : Realizes G xs fb k E) (i : ℕ) :
    neighbors k E i ⊆ oldNeighborIds G xs fb (named xs fb i) := by
  intro j hj
  obtain ⟨hj, edge⟩ := mem_filter.mp hj
  exact (oldNeighborIds_spec _ _ _ _ _).mpr ⟨h.length_eq.symm ▸ mem_range.mp hj, linked_sound h edge⟩

/-- A word whose consecutive pairs are recorded graph edges. Its last vertex cannot
also be adjacent to its first when neither a four-cycle nor an eight-cycle exists. -/
def witnessed (k : ℕ) (E : Edges) (i j : ℕ) (word : List ℕ) : Bool :=
  decide (word.length = 4 ∨ word.length = 8) && decide word.Nodup &&
  word.all (fun t => decide (t < k)) && decide (word.IsChain (fun a b => linked E a b = true)) &&
  decide (word.head? = some i) && decide (word.getLast? = some j)

theorem witnessed_sound {W : Type*} {G : SimpleGraph W} {xs : List W} {fb : W}
    {k : ℕ} {E : Edges} (h : Realizes G xs fb k E)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G) {i j : ℕ} {word : List ℕ}
    (hw : witnessed k E i j word) : ¬ G.Adj (named xs fb i) (named xs fb j) := by
  simp only [witnessed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨len, nodup⟩, bound⟩, chain⟩, start⟩, finish⟩ := hw
  have nonempty : word ≠ [] := by intro eq; simp [eq] at len
  have hstart : word.head nonempty = i := by
    simpa [List.head?_eq_some_head nonempty] using start
  have hend : word.getLast nonempty = j := by
    simpa [List.getLast?_eq_some_getLast nonempty] using finish
  have excluded := no_closing_edge G h4 h8 h.nodup fb word nonempty len nodup
    (fun a ha => h.length_eq.symm ▸ bound a ha) (chain.imp (fun _ _ he => linked_sound h he))
  simpa [hstart, hend] using excluded

abbrev Blockers := List (ℕ × List ℕ)

def blockedIds (blocks : Blockers) : Finset ℕ := (blocks.map Prod.fst).toFinset

def allowed (k : ℕ) (E : Edges) (i : ℕ) (blocks : Blockers) : Finset ℕ :=
  (range k).filter (fun j =>
    j ≠ i ∧ j ∉ blockedIds blocks ∧
      (linked E i j = true ∨ (neighbors k E j).card ≠ 4))

def oldChoices (k : ℕ) (E : Edges) (i : ℕ) (blocks : Blockers) : Finset (Finset ℕ) :=
  let K := neighbors k E i
  let extras := allowed k E i blocks \ K
  (extras.powerset.filter (fun S =>
    let B := K ∪ S
    B.card ≤ 4 ∧ k + (4 - B.card) ≤ 20)).image (fun S => K ∪ S)

/-- Every realization contributes one of these concrete choices. Positive neighbors,
full vertices, and certified paths suffice to make the finite set small. -/
theorem oldChoices_complete {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    {xs : List W} {fb : W} {k : ℕ} {E : Edges} (h : Realizes G xs fb k E)
    {i : ℕ} (hi : i < k) (blocks : Blockers)
    (verified : ∀ b ∈ blocks, witnessed k E i b.1 b.2) :
    oldNeighborIds G xs fb (named xs fb i) ∈ oldChoices k E i blocks := by
  classical
  let B := oldNeighborIds G xs fb (named xs fb i)
  let K := neighbors k E i
  have hKB : K ⊆ B := neighbors_sub h i
  have hallow : B ⊆ allowed k E i blocks := by
    intro j hj
    obtain ⟨jbound, adj⟩ := (oldNeighborIds_spec _ _ _ _ _).mp hj
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (h.length_eq ▸ jbound), ?_, ?_, ?_⟩
    · rintro rfl
      exact (G.loopless.irrefl _) adj
    · intro hb
      have hmem : j ∈ blocks.map Prod.fst := by simpa [blockedIds] using hb
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
      exact witnessed_sound h h4 h8 (verified b hb) (he.symm ▸ adj)
    · by_cases full : (neighbors k E j).card = 4
      · left
        have eq := oldNeighborIds_eq_of_four G xs h.nodup fb (named xs fb j)
          (regular _) (neighbors_sub h j) full
        have mem := (oldNeighborIds_spec G xs fb (named xs fb j) i).mpr
          ⟨h.length_eq.symm ▸ hi, adj.symm⟩
        rw [eq] at mem
        have back : linked E j i := (mem_filter.mp mem).2
        simpa [linked, Bool.or_comm] using back
      · exact Or.inr full
  have hs : B \ K ⊆ allowed k E i blocks \ K := sdiff_subset_sdiff hallow (Subset.rfl)
  have decomp : K ∪ (B \ K) = B := by ext a; simp only [mem_union, mem_sdiff]; grind
  obtain ⟨ys, _, _, hcard, hlen⟩ := exact_growth G regular limit xs h.nodup fb (named xs fb i)
  change B.card + ys.length = 4 at hcard
  rw [List.length_append, h.length_eq] at hlen
  have capacity : B.card ≤ 4 ∧ k + (4 - B.card) ≤ 20 := by omega
  refine mem_image.mpr ⟨B \ K, mem_filter.mpr ⟨mem_powerset.mpr hs, ?_⟩, decomp⟩
  change (K ∪ (B \ K)).card ≤ 4 ∧ k + (4 - (K ∪ (B \ K)).card) ≤ 20
  simpa only [decomp] using capacity

end W141

namespace W141

open Finset SimpleGraph

structure Advice where
  pivot : ℕ
  denials : List ℕ
  table : List (ℕ × ℕ)
  deriving Inhabited

def wordLen (w : ℕ) : ℕ := if 2 ^ 40 ≤ w then 8 else 4

def wordAt (w idx : ℕ) : ℕ := w / (32 ^ idx) % 32

def decodePath (w : ℕ) : List ℕ := (List.range (wordLen w)).map (wordAt w)

def firstId (w : ℕ) : ℕ := wordAt w 0

def lastId (w : ℕ) : ℕ := wordAt w (wordLen w - 1)

def Advice.blocks (r : Advice) : Blockers := r.denials.map fun w => (lastId w, decodePath w)

def cycleWitness (k : ℕ) (E : Edges) (w : ℕ) : Bool :=
  witnessed k E (firstId w) (lastId w) (decodePath w) && linked E (firstId w) (lastId w)

/-- All reachable names are below twenty. Enumerate them directly in the kernel. -/
def stateKey (B : Finset ℕ) : ℕ :=
  (List.range 20).foldl (fun acc i => if i ∈ B then acc + 2 ^ i else acc) 0

def lookupAction (r : Advice) (B : Finset ℕ) : ℕ :=
  ((r.table.find? (fun p => p.1 == stateKey B)).map Prod.snd).getD 0

abbrev Checker := ℕ → ℕ → Edges → Bool

def runAction (next : Checker) (r : Advice) (k : ℕ) (E : Edges) (B : Finset ℕ) : Bool :=
  let code := lookupAction r B
  let count := k + (4 - B.card)
  let edges := growEdges E r.pivot k B
  if code % 2 = 0 then next (code/2) count edges
  else cycleWitness count edges (code/2)

def stepOK (next : Checker) (r : Advice) (k : ℕ) (E : Edges) : Bool :=
  decide (r.pivot < k) &&
    r.blocks.all (fun b => witnessed k E r.pivot b.1 b.2) &&
    decide (∀ B ∈ oldChoices k E r.pivot r.blocks, runAction next r k E B = true)

def checkTree (db : ℕ → Advice) : ℕ → Checker
  | 0 => fun _ _ _ => false
  | n+1 => fun idx k E => stepOK (checkTree db n) (db idx) k E

theorem checkTree_sound {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G) (db : ℕ → Advice) (fb : W) :
    ∀ (fuel idx k : ℕ) (E : Edges) (xs : List W), Realizes G xs fb k E →
      checkTree db fuel idx k E = true → False := by
  intro fuel
  induction fuel with
  | zero => simp [checkTree]
  | succ n ih =>
    intro idx k E xs h checked
    let r := db idx
    change stepOK (checkTree db n) r k E = true at checked
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
    obtain ⟨⟨hp, blockers⟩, every⟩ := checked
    let B := oldNeighborIds G xs fb (named xs fb r.pivot)
    have membership : B ∈ oldChoices k E r.pivot r.blocks :=
      oldChoices_complete G regular limit h4 h8 h hp r.blocks blockers
    have chosen := every B membership
    obtain ⟨ys, child, _⟩ := realize_growth G regular limit h hp
    change Realizes G (xs ++ ys) fb (k + (4-B.card)) (growEdges E r.pivot k B) at child
    let code := lookupAction r B
    let count := k + (4 - B.card)
    let edges := growEdges E r.pivot k B
    change (if code % 2 = 0 then checkTree db n (code / 2) count edges
      else cycleWitness count edges (code / 2)) = true at chosen
    by_cases even : code % 2 = 0
    · rw [if_pos even] at chosen
      exact ih _ _ _ _ child chosen
    · rw [if_neg even] at chosen
      simp only [cycleWitness, Bool.and_eq_true] at chosen
      exact witnessed_sound child h4 h8 chosen.1 (linked_sound child chosen.2)

theorem completeOfTree (db : ℕ → Advice) (fuel : ℕ) (checked : checkTree db fuel 0 1 [] = true) :
    OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := by
  intro W G _ _ _ regular h4 lower upper
  by_contra h8
  obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have root : Realizes G [v] v 1 [] := ⟨rfl, by simp, by simp⟩
  exact checkTree_sound G regular upper h4 h8 db v fuel 0 1 [] [v] root checked

end W141

namespace W141

/-- Checked local edge and cycle witnesses for the graph extension search. -/

private def rows0 : Array Advice := #[
  ⟨0,[],[(0,2)]⟩,
  ⟨1,[],[(1,4),(5,2212),(9,2730),(17,3240),(13,196739),(21,262275),(25,262339),(29,196739)]⟩,
  ⟨2,[164866,197634,230402],[(1,6),(9,1396),(17,1804),(25,262341)]⟩,
  ⟨3,[164867,197635,230403,264195,296963,329731],[(1,8),(17,990)]⟩,
  ⟨4,[164868,197636,230404,264196,296964,329732,363524,396292,429060],[(1,10)]⟩,
  ⟨5,[],[(2,12),(66,122),(130,232),(258,342),(514,348),(1026,354),(2050,360),(4098,366),(8194,372),(16386,378),(32770,384),(65538,390),(194,461195),(322,396),(578,402),(1090,408),(2114,414),(4162,420),(8258,426),(16450,432),(32834,438),(65602,444),(386,450),(642,456),(1154,462),(2178,468),(4226,474),(8322,480),(16514,486),(32898,492),(65666,498),(770,594443),(1282,659979),(2306,504),(4354,508),(8450,512),(16642,516),(33026,520),(65794,524),(1538,660043),(2562,528),(4610,532),(8706,536),(16898,540),(33282,544),(66050,548),(3074,552),(5122,556),(9218,560),(17410,564),(33794,568),(66562,572),(6146,793291),(10242,858827),(18434,576),(34818,580),(67586,584),(12290,858891),(20482,588),(36866,592),(69634,596),(24578,600),(40962,604),(73730,608),(49154,992139),(81922,1057675),(98306,1057739),(450,461195),(706,461195),(1218,461195),(2242,461195),(4290,461195),(8386,461195),(16578,461195),(32962,461195),(65730,461195),(834,594443),(1346,659979),(2370,612),(4418,616),(8514,620),(16706,624),(33090,628),(65858,632),(1602,660043),(2626,636),(4674,640),(8770,644),(16962,648),(33346,652),(66114,656),(3138,660),(5186,664),(9282,668),(17474,672),(33858,676),(66626,680),(6210,793291),(10306,858827),(18498,684),(34882,688),(67650,692),(12354,858891),(20546,696),(36930,700),(69698,704),(24642,708),(41026,712),(73794,716),(49218,992139),(81986,1057675),(98370,1057739),(898,594443),(1410,659979),(2434,720),(4482,724),(8578,728),(16770,732),(33154,736),(65922,740),(1666,660043),(2690,744),(4738,748),(8834,752),(17026,756),(33410,760),(66178,764),(3202,768),(5250,772),(9346,776),(17538,780),(33922,784),(66690,788),(6274,793291),(10370,858827),(18562,792),(34946,796),(67714,800),(12418,858891),(20610,804),(36994,808),(69762,812),(24706,816),(41090,820),(73858,824),(49282,992139),(82050,1057675),(98434,1057739),(1794,594443),(2818,594443),(4866,594443),(8962,594443),(17154,594443),(33538,594443),(66306,594443),(3330,659979),(5378,659979),(9474,659979),(17666,659979),(34050,659979),(66818,659979),(6402,793291),(10498,858827),(18690,828),(35074,834),(67842,840),(12546,858891),(20738,846),(37122,852),(69890,858),(24834,864),(41218,870),(73986,876),(49410,992139),(82178,1057675),(98562,1057739),(3586,660043),(5634,660043),(9730,660043),(17922,660043),(34306,660043),(67074,660043),(6658,793291),(10754,858827),(18946,882),(35330,888),(68098,894),(12802,858891),(20994,900),(37378,906),(70146,912),(25090,918),(41474,924),(74242,930),(49666,992139),(82434,1057675),(98818,1057739),(7170,793291),(11266,858827),(19458,936),(35842,942),(68610,948),(13314,858891),(21506,954),(37890,960),(70658,966),(25602,972),(41986,978),(74754,984),(50178,992139),(82946,1057675),(99330,1057739),(14338,793291),(22530,793291),(38914,793291),(71682,793291),(26626,858827),(43010,858827),(75778,858827),(51202,992139),(83970,1057675),(100354,1057739),(28674,858891),(45058,858891),(77826,858891),(53250,992139),(86018,1057675),(102402,1057739),(57346,992139),(90114,1057675),(106498,1057739),(114690,992139)]⟩,
  ⟨6,[562214,594982,627750],[(898,594445),(1410,659981),(2434,14),(4482,16),(8578,18),(16770,20),(33154,22),(65922,24),(1666,660045),(2690,26),(4738,28),(8834,30),(17026,32),(33410,34),(66178,36),(3202,38),(5250,40),(9346,42),(17538,44),(33922,46),(66690,48),(6274,793293),(10370,858829),(18562,50),(34946,52),(67714,54),(12418,858893),(20610,56),(36994,58),(69762,60),(24706,62),(41090,64),(73858,66),(49282,992141),(82050,1057677),(98434,1057741),(1794,594445),(2818,594445),(4866,594445),(8962,594445),(17154,594445),(33538,594445),(66306,594445),(3330,659981),(5378,659981),(9474,659981),(17666,659981),(34050,659981),(66818,659981),(6402,793293),(10498,858829),(18690,68),(35074,70),(67842,72),(12546,858893),(20738,74),(37122,76),(69890,78),(24834,80),(41218,82),(73986,84),(49410,992141),(82178,1057677),(98562,1057741),(3586,660045),(5634,660045),(9730,660045),(17922,660045),(34306,660045),(67074,660045),(6658,793293),(10754,858829),(18946,86),(35330,88),(68098,90),(12802,858893),(20994,92),(37378,94),(70146,96),(25090,98),(41474,100),(74242,102),(49666,992141),(82434,1057677),(98818,1057741),(7170,793293),(11266,858829),(19458,104),(35842,106),(68610,108),(13314,858893),(21506,110),(37890,112),(70658,114),(25602,116),(41986,118),(74754,120),(50178,992141),(82946,1057677),(99330,1057741),(14338,793293),(22530,793293),(38914,793293),(71682,793293),(26626,858829),(43010,858829),(75778,858829),(51202,992141),(83970,1057677),(100354,1057741),(28674,858893),(45058,858893),(77826,858893),(53250,992141),(86018,1057677),(102402,1057741),(57346,992141),(90114,1057677),(106498,1057741),(114690,992141)]⟩,
  ⟨7,[268327,366631,562215,594983,627751,1410900269095,1445260007463,1515052079143,1549411817511,1584846444583,1619206182951],[]⟩,
  ⟨7,[268327,399399,562215,594983,627751,1410900301863,1445260040231,1480692340775,1549411817511,1584846477351,1619206215719],[]⟩,
  ⟨7,[268327,432167,562215,594983,627751,1410900334631,1445260072999,1480692340775,1515052079143,1584846510119,1619206248487],[]⟩,
  ⟨7,[268327,464935,562215,594983,627751,1410901415975,1445261154343,1480694634535,1515054372903,1549414111271,1619205036071],[]⟩,
  ⟨7,[268327,497703,562215,594983,627751,1410901448743,1445261187111,1480694667303,1515054405671,1549414144039,1584845297703],[]⟩,
  ⟨7,[268327,530471,562215,594983,627751,1410901481511,1445261219879,1480694700071,1515054438439,1549414176807,1584845297703],[]⟩,
  ⟨7,[301095,366631,562215,594983,627751,1376540530727,1445260007463,1515052111911,1549411850279,1584846444583,1619206182951],[]⟩,
  ⟨7,[301095,399399,562215,594983,627751,1376540563495,1445260040231,1480692373543,1549411850279,1584846477351,1619206215719],[]⟩,
  ⟨7,[301095,432167,562215,594983,627751,1376540596263,1445260072999,1480692373543,1515052111911,1584846510119,1619206248487],[]⟩,
  ⟨7,[301095,464935,562215,594983,627751,1376541677607,1445261154343,1480694634535,1515054372903,1549414111271,1619205068839],[]⟩,
  ⟨7,[301095,497703,562215,594983,627751,1376541710375,1445261187111,1480694667303,1515054405671,1549414144039,1584845330471],[]⟩,
  ⟨7,[301095,530471,562215,594983,627751,1376541743143,1445261219879,1480694700071,1515054438439,1549414176807,1584845330471],[]⟩,
  ⟨7,[333863,366631,562215,594983,627751,1376540530727,1410900269095,1515052144679,1549411883047,1584846444583,1619206182951],[]⟩,
  ⟨7,[333863,399399,562215,594983,627751,1376540563495,1410900301863,1480692406311,1549411883047,1584846477351,1619206215719],[]⟩,
  ⟨7,[333863,432167,562215,594983,627751,1376540596263,1410900334631,1480692406311,1515052144679,1584846510119,1619206248487],[]⟩,
  ⟨7,[333863,464935,562215,594983,627751,1376541677607,1410901415975,1480694634535,1515054372903,1549414111271,1619205101607],[]⟩,
  ⟨7,[333863,497703,562215,594983,627751,1376541710375,1410901448743,1480694667303,1515054405671,1549414144039,1584845363239],[]⟩
]

private def rows1 : Array Advice := #[
  ⟨7,[333863,530471,562215,594983,627751,1376541743143,1410901481511,1480694700071,1515054438439,1549414176807,1584845363239],[]⟩,
  ⟨7,[366631,464935,562215,594983,627751,1376541677607,1410901415975,1445261154343,1515054372903,1549414111271,1619206182951],[]⟩,
  ⟨7,[366631,497703,562215,594983,627751,1376541710375,1410901448743,1445261187111,1515054405671,1549414144039,1584846444583],[]⟩,
  ⟨7,[366631,530471,562215,594983,627751,1376541743143,1410901481511,1445261219879,1515054438439,1549414176807,1584846444583],[]⟩,
  ⟨7,[399399,464935,562215,594983,627751,1376541677607,1410901415975,1445261154343,1480694634535,1549414111271,1619206215719],[]⟩,
  ⟨7,[399399,497703,562215,594983,627751,1376541710375,1410901448743,1445261187111,1480694667303,1549414144039,1584846477351],[]⟩,
  ⟨7,[399399,530471,562215,594983,627751,1376541743143,1410901481511,1445261219879,1480694700071,1549414176807,1584846477351],[]⟩,
  ⟨7,[432167,464935,562215,594983,627751,1376541677607,1410901415975,1445261154343,1480694634535,1515054372903,1619206248487],[]⟩,
  ⟨7,[432167,497703,562215,594983,627751,1376541710375,1410901448743,1445261187111,1480694667303,1515054405671,1584846510119],[]⟩,
  ⟨7,[432167,530471,562215,594983,627751,1376541743143,1410901481511,1445261219879,1480694700071,1515054438439,1584846510119],[]⟩,
  ⟨7,[268327,366631,464935,562215,594983,627751,1410901415975,1445261154343,1515054372903,1549414111271],[]⟩,
  ⟨7,[268327,366631,497703,562215,594983,627751,1410901448743,1445261187111,1515054405671,1549414144039],[]⟩,
  ⟨7,[268327,366631,530471,562215,594983,627751,1410901481511,1445261219879,1515054438439,1549414176807],[]⟩,
  ⟨7,[268327,399399,464935,562215,594983,627751,1410901415975,1445261154343,1480694634535,1549414111271],[]⟩,
  ⟨7,[268327,399399,497703,562215,594983,627751,1410901448743,1445261187111,1480694667303,1549414144039],[]⟩,
  ⟨7,[268327,399399,530471,562215,594983,627751,1410901481511,1445261219879,1480694700071,1549414176807],[]⟩,
  ⟨7,[268327,432167,464935,562215,594983,627751,1410901415975,1445261154343,1480694634535,1515054372903],[]⟩,
  ⟨7,[268327,432167,497703,562215,594983,627751,1410901448743,1445261187111,1480694667303,1515054405671],[]⟩,
  ⟨7,[268327,432167,530471,562215,594983,627751,1410901481511,1445261219879,1480694700071,1515054438439],[]⟩,
  ⟨7,[301095,366631,464935,562215,594983,627751,1376541677607,1445261154343,1515054372903,1549414111271],[]⟩,
  ⟨7,[301095,366631,497703,562215,594983,627751,1376541710375,1445261187111,1515054405671,1549414144039],[]⟩,
  ⟨7,[301095,366631,530471,562215,594983,627751,1376541743143,1445261219879,1515054438439,1549414176807],[]⟩,
  ⟨7,[301095,399399,464935,562215,594983,627751,1376541677607,1445261154343,1480694634535,1549414111271],[]⟩,
  ⟨7,[301095,399399,497703,562215,594983,627751,1376541710375,1445261187111,1480694667303,1549414144039],[]⟩
]

private def rows2 : Array Advice := #[
  ⟨7,[301095,399399,530471,562215,594983,627751,1376541743143,1445261219879,1480694700071,1549414176807],[]⟩,
  ⟨7,[301095,432167,464935,562215,594983,627751,1376541677607,1445261154343,1480694634535,1515054372903],[]⟩,
  ⟨7,[301095,432167,497703,562215,594983,627751,1376541710375,1445261187111,1480694667303,1515054405671],[]⟩,
  ⟨7,[301095,432167,530471,562215,594983,627751,1376541743143,1445261219879,1480694700071,1515054438439],[]⟩,
  ⟨7,[333863,366631,464935,562215,594983,627751,1376541677607,1410901415975,1515054372903,1549414111271],[]⟩,
  ⟨7,[333863,366631,497703,562215,594983,627751,1376541710375,1410901448743,1515054405671,1549414144039],[]⟩,
  ⟨7,[333863,366631,530471,562215,594983,627751,1376541743143,1410901481511,1515054438439,1549414176807],[]⟩,
  ⟨7,[333863,399399,464935,562215,594983,627751,1376541677607,1410901415975,1480694634535,1549414111271],[]⟩,
  ⟨7,[333863,399399,497703,562215,594983,627751,1376541710375,1410901448743,1480694667303,1549414144039],[]⟩,
  ⟨7,[333863,399399,530471,562215,594983,627751,1376541743143,1410901481511,1480694700071,1549414176807],[]⟩,
  ⟨7,[333863,432167,464935,562215,594983,627751,1376541677607,1410901415975,1480694634535,1515054372903],[]⟩,
  ⟨7,[333863,432167,497703,562215,594983,627751,1376541710375,1410901448743,1480694667303,1515054405671],[]⟩,
  ⟨7,[333863,432167,530471,562215,594983,627751,1376541743143,1410901481511,1480694700071,1515054438439],[]⟩,
  ⟨7,[201767,562215,594983],[(770,594447),(1282,659983),(2306,124),(4354,126),(8450,128),(16642,130),(33026,132),(65794,134),(1538,660047),(2562,136),(4610,138),(8706,140),(16898,142),(33282,144),(66050,146),(3074,148),(5122,150),(9218,152),(17410,154),(33794,156),(66562,158),(6146,793295),(10242,858831),(18434,160),(34818,162),(67586,164),(12290,858895),(20482,166),(36866,168),(69634,170),(24578,172),(40962,174),(73730,176),(49154,992143),(81922,1057679),(98306,1057743),(1794,594447),(2818,594447),(4866,594447),(8962,594447),(17154,594447),(33538,594447),(66306,594447),(3330,659983),(5378,659983),(9474,659983),(17666,659983),(34050,659983),(66818,659983),(6402,793295),(10498,858831),(18690,178),(35074,180),(67842,182),(12546,858895),(20738,184),(37122,186),(69890,188),(24834,190),(41218,192),(73986,194),(49410,992143),(82178,1057679),(98562,1057743),(3586,660047),(5634,660047),(9730,660047),(17922,660047),(34306,660047),(67074,660047),(6658,793295),(10754,858831),(18946,196),(35330,198),(68098,200),(12802,858895),(20994,202),(37378,204),(70146,206),(25090,208),(41474,210),(74242,212),(49666,992143),(82434,1057679),(98818,1057743),(7170,793295),(11266,858831),(19458,214),(35842,216),(68610,218),(13314,858895),(21506,220),(37890,222),(70658,224),(25602,226),(41986,228),(74754,230),(50178,992143),(82946,1057679),(99330,1057743),(14338,793295),(22530,793295),(38914,793295),(71682,793295),(26626,858831),(43010,858831),(75778,858831),(51202,992143),(83970,1057679),(100354,1057743),(28674,858895),(45058,858895),(77826,858895),(53250,992143),(86018,1057679),(102402,1057743),(57346,992143),(90114,1057679),(106498,1057743),(114690,992143)]⟩,
  ⟨6,[269350,367654,562214,594982,629798,1410900270118,1445260008486,1515052080166,1549411818534,1584846445606,1619206183974],[]⟩,
  ⟨6,[269350,400422,562214,594982,629798,1410900302886,1445260041254,1480692341798,1549411818534,1584846478374,1619206216742],[]⟩,
  ⟨6,[269350,433190,562214,594982,629798,1410900335654,1445260074022,1480692341798,1515052080166,1584846511142,1619206249510],[]⟩,
  ⟨6,[269350,465958,562214,594982,629798,1410901416998,1445261155366,1480694635558,1515054373926,1549414112294,1619205037094],[]⟩,
  ⟨6,[269350,498726,562214,594982,629798,1410901449766,1445261188134,1480694668326,1515054406694,1549414145062,1584845298726],[]⟩,
  ⟨6,[269350,531494,562214,594982,629798,1410901482534,1445261220902,1480694701094,1515054439462,1549414177830,1584845298726],[]⟩,
  ⟨6,[302118,367654,562214,594982,629798,1376540531750,1445260008486,1515052112934,1549411851302,1584846445606,1619206183974],[]⟩,
  ⟨6,[302118,400422,562214,594982,629798,1376540564518,1445260041254,1480692374566,1549411851302,1584846478374,1619206216742],[]⟩,
  ⟨6,[302118,433190,562214,594982,629798,1376540597286,1445260074022,1480692374566,1515052112934,1584846511142,1619206249510],[]⟩,
  ⟨6,[302118,465958,562214,594982,629798,1376541678630,1445261155366,1480694635558,1515054373926,1549414112294,1619205069862],[]⟩
]

private def rows3 : Array Advice := #[
  ⟨6,[302118,498726,562214,594982,629798,1376541711398,1445261188134,1480694668326,1515054406694,1549414145062,1584845331494],[]⟩,
  ⟨6,[302118,531494,562214,594982,629798,1376541744166,1445261220902,1480694701094,1515054439462,1549414177830,1584845331494],[]⟩,
  ⟨6,[334886,367654,562214,594982,629798,1376540531750,1410900270118,1515052145702,1549411884070,1584846445606,1619206183974],[]⟩,
  ⟨6,[334886,400422,562214,594982,629798,1376540564518,1410900302886,1480692407334,1549411884070,1584846478374,1619206216742],[]⟩,
  ⟨6,[334886,433190,562214,594982,629798,1376540597286,1410900335654,1480692407334,1515052145702,1584846511142,1619206249510],[]⟩,
  ⟨6,[334886,465958,562214,594982,629798,1376541678630,1410901416998,1480694635558,1515054373926,1549414112294,1619205102630],[]⟩,
  ⟨6,[334886,498726,562214,594982,629798,1376541711398,1410901449766,1480694668326,1515054406694,1549414145062,1584845364262],[]⟩,
  ⟨6,[334886,531494,562214,594982,629798,1376541744166,1410901482534,1480694701094,1515054439462,1549414177830,1584845364262],[]⟩,
  ⟨6,[367654,465958,562214,594982,629798,1376541678630,1410901416998,1445261155366,1515054373926,1549414112294,1619206183974],[]⟩,
  ⟨6,[367654,498726,562214,594982,629798,1376541711398,1410901449766,1445261188134,1515054406694,1549414145062,1584846445606],[]⟩,
  ⟨6,[367654,531494,562214,594982,629798,1376541744166,1410901482534,1445261220902,1515054439462,1549414177830,1584846445606],[]⟩,
  ⟨6,[400422,465958,562214,594982,629798,1376541678630,1410901416998,1445261155366,1480694635558,1549414112294,1619206216742],[]⟩,
  ⟨6,[400422,498726,562214,594982,629798,1376541711398,1410901449766,1445261188134,1480694668326,1549414145062,1584846478374],[]⟩,
  ⟨6,[400422,531494,562214,594982,629798,1376541744166,1410901482534,1445261220902,1480694701094,1549414177830,1584846478374],[]⟩,
  ⟨6,[433190,465958,562214,594982,629798,1376541678630,1410901416998,1445261155366,1480694635558,1515054373926,1619206249510],[]⟩,
  ⟨6,[433190,498726,562214,594982,629798,1376541711398,1410901449766,1445261188134,1480694668326,1515054406694,1584846511142],[]⟩,
  ⟨6,[433190,531494,562214,594982,629798,1376541744166,1410901482534,1445261220902,1480694701094,1515054439462,1584846511142],[]⟩,
  ⟨6,[269350,367654,465958,562214,594982,1410901416998,1445261155366,1515054373926,1549414112294,1619206183974,1653565922342],[]⟩,
  ⟨6,[269350,367654,498726,562214,594982,1410901449766,1445261188134,1515054406694,1549414145062,1584846445606,1653565922342],[]⟩,
  ⟨6,[269350,367654,531494,562214,594982,1410901482534,1445261220902,1515054439462,1549414177830,1584846445606,1619206183974],[]⟩,
  ⟨6,[269350,400422,465958,562214,594982,1410901416998,1445261155366,1480694635558,1549414112294,1619206216742,1653565955110],[]⟩,
  ⟨6,[269350,400422,498726,562214,594982,1410901449766,1445261188134,1480694668326,1549414145062,1584846478374,1653565955110],[]⟩,
  ⟨6,[269350,400422,531494,562214,594982,1410901482534,1445261220902,1480694701094,1549414177830,1584846478374,1619206216742],[]⟩,
  ⟨6,[269350,433190,465958,562214,594982,1410901416998,1445261155366,1480694635558,1515054373926,1619206249510,1653565987878],[]⟩
]

private def rows4 : Array Advice := #[
  ⟨6,[269350,433190,498726,562214,594982,1410901449766,1445261188134,1480694668326,1515054406694,1584846511142,1653565987878],[]⟩,
  ⟨6,[269350,433190,531494,562214,594982,1410901482534,1445261220902,1480694701094,1515054439462,1584846511142,1619206249510],[]⟩,
  ⟨6,[302118,367654,465958,562214,594982,1376541678630,1445261155366,1515054373926,1549414112294,1619206183974,1653565922342],[]⟩,
  ⟨6,[302118,367654,498726,562214,594982,1376541711398,1445261188134,1515054406694,1549414145062,1584846445606,1653565922342],[]⟩,
  ⟨6,[302118,367654,531494,562214,594982,1376541744166,1445261220902,1515054439462,1549414177830,1584846445606,1619206183974],[]⟩,
  ⟨6,[302118,400422,465958,562214,594982,1376541678630,1445261155366,1480694635558,1549414112294,1619206216742,1653565955110],[]⟩,
  ⟨6,[302118,400422,498726,562214,594982,1376541711398,1445261188134,1480694668326,1549414145062,1584846478374,1653565955110],[]⟩,
  ⟨6,[302118,400422,531494,562214,594982,1376541744166,1445261220902,1480694701094,1549414177830,1584846478374,1619206216742],[]⟩,
  ⟨6,[302118,433190,465958,562214,594982,1376541678630,1445261155366,1480694635558,1515054373926,1619206249510,1653565987878],[]⟩,
  ⟨6,[302118,433190,498726,562214,594982,1376541711398,1445261188134,1480694668326,1515054406694,1584846511142,1653565987878],[]⟩,
  ⟨6,[302118,433190,531494,562214,594982,1376541744166,1445261220902,1480694701094,1515054439462,1584846511142,1619206249510],[]⟩,
  ⟨6,[334886,367654,465958,562214,594982,1376541678630,1410901416998,1515054373926,1549414112294,1619206183974,1653565922342],[]⟩,
  ⟨6,[334886,367654,498726,562214,594982,1376541711398,1410901449766,1515054406694,1549414145062,1584846445606,1653565922342],[]⟩,
  ⟨6,[334886,367654,531494,562214,594982,1376541744166,1410901482534,1515054439462,1549414177830,1584846445606,1619206183974],[]⟩,
  ⟨6,[334886,400422,465958,562214,594982,1376541678630,1410901416998,1480694635558,1549414112294,1619206216742,1653565955110],[]⟩,
  ⟨6,[334886,400422,498726,562214,594982,1376541711398,1410901449766,1480694668326,1549414145062,1584846478374,1653565955110],[]⟩,
  ⟨6,[334886,400422,531494,562214,594982,1376541744166,1410901482534,1480694701094,1549414177830,1584846478374,1619206216742],[]⟩,
  ⟨6,[334886,433190,465958,562214,594982,1376541678630,1410901416998,1480694635558,1515054373926,1619206249510,1653565987878],[]⟩,
  ⟨6,[334886,433190,498726,562214,594982,1376541711398,1410901449766,1480694668326,1515054406694,1584846511142,1653565987878],[]⟩,
  ⟨6,[334886,433190,531494,562214,594982,1376541744166,1410901482534,1480694701094,1515054439462,1584846511142,1619206249510],[]⟩,
  ⟨6,[234534,562214,594982],[(770,594445),(1282,659981),(2306,234),(4354,236),(8450,238),(16642,240),(33026,242),(65794,244),(1538,660045),(2562,246),(4610,248),(8706,250),(16898,252),(33282,254),(66050,256),(3074,258),(5122,260),(9218,262),(17410,264),(33794,266),(66562,268),(6146,793293),(10242,858829),(18434,270),(34818,272),(67586,274),(12290,858893),(20482,276),(36866,278),(69634,280),(24578,282),(40962,284),(73730,286),(49154,992141),(81922,1057677),(98306,1057741),(1794,594445),(2818,594445),(4866,594445),(8962,594445),(17154,594445),(33538,594445),(66306,594445),(3330,659981),(5378,659981),(9474,659981),(17666,659981),(34050,659981),(66818,659981),(6402,793293),(10498,858829),(18690,288),(35074,290),(67842,292),(12546,858893),(20738,294),(37122,296),(69890,298),(24834,300),(41218,302),(73986,304),(49410,992141),(82178,1057677),(98562,1057741),(3586,660045),(5634,660045),(9730,660045),(17922,660045),(34306,660045),(67074,660045),(6658,793293),(10754,858829),(18946,306),(35330,308),(68098,310),(12802,858893),(20994,312),(37378,314),(70146,316),(25090,318),(41474,320),(74242,322),(49666,992141),(82434,1057677),(98818,1057741),(7170,793293),(11266,858829),(19458,324),(35842,326),(68610,328),(13314,858893),(21506,330),(37890,332),(70658,334),(25602,336),(41986,338),(74754,340),(50178,992141),(82946,1057677),(99330,1057741),(14338,793293),(22530,793293),(38914,793293),(71682,793293),(26626,858829),(43010,858829),(75778,858829),(51202,992141),(83970,1057677),(100354,1057741),(28674,858893),(45058,858893),(77826,858893),(53250,992141),(86018,1057677),(102402,1057741),(57346,992141),(90114,1057677),(106498,1057741),(114690,992141)]⟩,
  ⟨7,[268327,366631,562215,594983,628775,1410900269095,1445260007463,1515052079143,1549411817511,1584846444583,1619206182951],[]⟩,
  ⟨7,[268327,399399,562215,594983,628775,1410900301863,1445260040231,1480692340775,1549411817511,1584846477351,1619206215719],[]⟩,
  ⟨7,[268327,432167,562215,594983,628775,1410900334631,1445260072999,1480692340775,1515052079143,1584846510119,1619206248487],[]⟩
]

private def rows5 : Array Advice := #[
  ⟨7,[268327,464935,562215,594983,628775,1410901415975,1445261154343,1480694634535,1515054372903,1549414111271,1619205036071],[]⟩,
  ⟨7,[268327,497703,562215,594983,628775,1410901448743,1445261187111,1480694667303,1515054405671,1549414144039,1584845297703],[]⟩,
  ⟨7,[268327,530471,562215,594983,628775,1410901481511,1445261219879,1480694700071,1515054438439,1549414176807,1584845297703],[]⟩,
  ⟨7,[301095,366631,562215,594983,628775,1376540530727,1445260007463,1515052111911,1549411850279,1584846444583,1619206182951],[]⟩,
  ⟨7,[301095,399399,562215,594983,628775,1376540563495,1445260040231,1480692373543,1549411850279,1584846477351,1619206215719],[]⟩,
  ⟨7,[301095,432167,562215,594983,628775,1376540596263,1445260072999,1480692373543,1515052111911,1584846510119,1619206248487],[]⟩,
  ⟨7,[301095,464935,562215,594983,628775,1376541677607,1445261154343,1480694634535,1515054372903,1549414111271,1619205068839],[]⟩,
  ⟨7,[301095,497703,562215,594983,628775,1376541710375,1445261187111,1480694667303,1515054405671,1549414144039,1584845330471],[]⟩,
  ⟨7,[301095,530471,562215,594983,628775,1376541743143,1445261219879,1480694700071,1515054438439,1549414176807,1584845330471],[]⟩,
  ⟨7,[333863,366631,562215,594983,628775,1376540530727,1410900269095,1515052144679,1549411883047,1584846444583,1619206182951],[]⟩,
  ⟨7,[333863,399399,562215,594983,628775,1376540563495,1410900301863,1480692406311,1549411883047,1584846477351,1619206215719],[]⟩,
  ⟨7,[333863,432167,562215,594983,628775,1376540596263,1410900334631,1480692406311,1515052144679,1584846510119,1619206248487],[]⟩,
  ⟨7,[333863,464935,562215,594983,628775,1376541677607,1410901415975,1480694634535,1515054372903,1549414111271,1619205101607],[]⟩,
  ⟨7,[333863,497703,562215,594983,628775,1376541710375,1410901448743,1480694667303,1515054405671,1549414144039,1584845363239],[]⟩,
  ⟨7,[333863,530471,562215,594983,628775,1376541743143,1410901481511,1480694700071,1515054438439,1549414176807,1584845363239],[]⟩,
  ⟨7,[366631,464935,562215,594983,628775,1376541677607,1410901415975,1445261154343,1515054372903,1549414111271,1619206182951],[]⟩,
  ⟨7,[366631,497703,562215,594983,628775,1376541710375,1410901448743,1445261187111,1515054405671,1549414144039,1584846444583],[]⟩,
  ⟨7,[366631,530471,562215,594983,628775,1376541743143,1410901481511,1445261219879,1515054438439,1549414176807,1584846444583],[]⟩,
  ⟨7,[399399,464935,562215,594983,628775,1376541677607,1410901415975,1445261154343,1480694634535,1549414111271,1619206215719],[]⟩,
  ⟨7,[399399,497703,562215,594983,628775,1376541710375,1410901448743,1445261187111,1480694667303,1549414144039,1584846477351],[]⟩,
  ⟨7,[399399,530471,562215,594983,628775,1376541743143,1410901481511,1445261219879,1480694700071,1549414176807,1584846477351],[]⟩,
  ⟨7,[432167,464935,562215,594983,628775,1376541677607,1410901415975,1445261154343,1480694634535,1515054372903,1619206248487],[]⟩,
  ⟨7,[432167,497703,562215,594983,628775,1376541710375,1410901448743,1445261187111,1480694667303,1515054405671,1584846510119],[]⟩,
  ⟨7,[432167,530471,562215,594983,628775,1376541743143,1410901481511,1445261219879,1480694700071,1515054438439,1584846510119],[]⟩
]

private def rows6 : Array Advice := #[
  ⟨7,[268327,366631,464935,562215,594983,1410901415975,1445261154343,1515054372903,1549414111271,1619206182951,1653565921319],[]⟩,
  ⟨7,[268327,366631,497703,562215,594983,1410901448743,1445261187111,1515054405671,1549414144039,1584846444583,1653565921319],[]⟩,
  ⟨7,[268327,366631,530471,562215,594983,1410901481511,1445261219879,1515054438439,1549414176807,1584846444583,1619206182951],[]⟩,
  ⟨7,[268327,399399,464935,562215,594983,1410901415975,1445261154343,1480694634535,1549414111271,1619206215719,1653565954087],[]⟩,
  ⟨7,[268327,399399,497703,562215,594983,1410901448743,1445261187111,1480694667303,1549414144039,1584846477351,1653565954087],[]⟩,
  ⟨7,[268327,399399,530471,562215,594983,1410901481511,1445261219879,1480694700071,1549414176807,1584846477351,1619206215719],[]⟩,
  ⟨7,[268327,432167,464935,562215,594983,1410901415975,1445261154343,1480694634535,1515054372903,1619206248487,1653565986855],[]⟩,
  ⟨7,[268327,432167,497703,562215,594983,1410901448743,1445261187111,1480694667303,1515054405671,1584846510119,1653565986855],[]⟩,
  ⟨7,[268327,432167,530471,562215,594983,1410901481511,1445261219879,1480694700071,1515054438439,1584846510119,1619206248487],[]⟩,
  ⟨7,[301095,366631,464935,562215,594983,1376541677607,1445261154343,1515054372903,1549414111271,1619206182951,1653565921319],[]⟩,
  ⟨7,[301095,366631,497703,562215,594983,1376541710375,1445261187111,1515054405671,1549414144039,1584846444583,1653565921319],[]⟩,
  ⟨7,[301095,366631,530471,562215,594983,1376541743143,1445261219879,1515054438439,1549414176807,1584846444583,1619206182951],[]⟩,
  ⟨7,[301095,399399,464935,562215,594983,1376541677607,1445261154343,1480694634535,1549414111271,1619206215719,1653565954087],[]⟩,
  ⟨7,[301095,399399,497703,562215,594983,1376541710375,1445261187111,1480694667303,1549414144039,1584846477351,1653565954087],[]⟩,
  ⟨7,[301095,399399,530471,562215,594983,1376541743143,1445261219879,1480694700071,1549414176807,1584846477351,1619206215719],[]⟩,
  ⟨7,[301095,432167,464935,562215,594983,1376541677607,1445261154343,1480694634535,1515054372903,1619206248487,1653565986855],[]⟩,
  ⟨7,[301095,432167,497703,562215,594983,1376541710375,1445261187111,1480694667303,1515054405671,1584846510119,1653565986855],[]⟩,
  ⟨7,[301095,432167,530471,562215,594983,1376541743143,1445261219879,1480694700071,1515054438439,1584846510119,1619206248487],[]⟩,
  ⟨7,[333863,366631,464935,562215,594983,1376541677607,1410901415975,1515054372903,1549414111271,1619206182951,1653565921319],[]⟩,
  ⟨7,[333863,366631,497703,562215,594983,1376541710375,1410901448743,1515054405671,1549414144039,1584846444583,1653565921319],[]⟩,
  ⟨7,[333863,366631,530471,562215,594983,1376541743143,1410901481511,1515054438439,1549414176807,1584846444583,1619206182951],[]⟩,
  ⟨7,[333863,399399,464935,562215,594983,1376541677607,1410901415975,1480694634535,1549414111271,1619206215719,1653565954087],[]⟩,
  ⟨7,[333863,399399,497703,562215,594983,1376541710375,1410901448743,1480694667303,1549414144039,1584846477351,1653565954087],[]⟩,
  ⟨7,[333863,399399,530471,562215,594983,1376541743143,1410901481511,1480694700071,1549414176807,1584846477351,1619206215719],[]⟩
]

private def rows7 : Array Advice := #[
  ⟨7,[333863,432167,464935,562215,594983,1376541677607,1410901415975,1480694634535,1515054372903,1619206248487,1653565986855],[]⟩,
  ⟨7,[333863,432167,497703,562215,594983,1376541710375,1410901448743,1480694667303,1515054405671,1584846510119,1653565986855],[]⟩,
  ⟨7,[333863,432167,530471,562215,594983,1376541743143,1410901481511,1480694700071,1515054438439,1584846510119,1619206248487],[]⟩,
  ⟨6,[267302,1480692339750,1515052078118,1549411816486,1584845296678,1619205035046,1653564773414,562214,594982],[(642,344),(1154,346),(1538,660045),(1666,660045)]⟩,
  ⟨7,[267303,301095,562215,594983,628775,1480692373543,1515052111911,1549411850279,1584845330471,1619205068839,1653564807207],[]⟩,
  ⟨7,[267303,333863,562215,594983,628775,1480692406311,1515052144679,1549411883047,1584845363239,1619205101607,1653564839975],[]⟩,
  ⟨6,[300070,1480692372518,1515052110886,1549411849254,1584845329446,1619205067814,1653564806182,562214,594982],[(386,350),(1154,352),(1282,659981),(1410,659981)]⟩,
  ⟨7,[268327,300071,562215,594983,628775,1480692340775,1515052079143,1549411817511,1584845297703,1619205036071,1653564774439],[]⟩,
  ⟨7,[300071,333863,562215,594983,628775,1480692406311,1515052144679,1549411883047,1584845363239,1619205101607,1653564839975],[]⟩,
  ⟨6,[332838,1480692405286,1515052143654,1549411882022,1584845362214,1619205100582,1653564838950,562214,594982],[(386,356),(642,358),(770,594445),(898,594445)]⟩,
  ⟨7,[268327,332839,562215,594983,628775,1480692340775,1515052079143,1549411817511,1584845297703,1619205036071,1653564774439],[]⟩,
  ⟨7,[301095,332839,562215,594983,628775,1480692373543,1515052111911,1549411850279,1584845330471,1619205068839,1653564807207],[]⟩,
  ⟨6,[1376540529702,1410900268070,1445260006438,365606,1584846443558,1619206181926,1653565920294,562214,594982],[(4226,362),(8322,364),(12290,858893),(12418,858893)]⟩,
  ⟨7,[365607,399399,562215,594983,628775,1376540563495,1410900301863,1445260040231,1584846477351,1619206215719,1653565954087],[]⟩,
  ⟨7,[365607,432167,562215,594983,628775,1376540596263,1410900334631,1445260072999,1584846510119,1619206248487,1653565986855],[]⟩,
  ⟨6,[1376540562470,1410900300838,1445260039206,398374,1584846476326,1619206214694,1653565953062,562214,594982],[(2178,368),(8322,370),(10242,858829),(10370,858829)]⟩,
  ⟨7,[366631,398375,562215,594983,628775,1376540530727,1410900269095,1445260007463,1584846444583,1619206182951,1653565921319],[]⟩,
  ⟨7,[398375,432167,562215,594983,628775,1376540596263,1410900334631,1445260072999,1584846510119,1619206248487,1653565986855],[]⟩,
  ⟨6,[1376540595238,1410900333606,1445260071974,431142,1584846509094,1619206247462,1653565985830,562214,594982],[(2178,374),(4226,376),(6146,793293),(6274,793293)]⟩,
  ⟨7,[366631,431143,562215,594983,628775,1376540530727,1410900269095,1445260007463,1584846444583,1619206182951,1653565921319],[]⟩,
  ⟨7,[399399,431143,562215,594983,628775,1376540563495,1410900301863,1445260040231,1584846477351,1619206215719,1653565954087],[]⟩,
  ⟨6,[1376541676582,1410901414950,1445261153318,1480694633510,1515054371878,1549414110246,463910,562214,594982],[(32898,380),(65666,382),(98306,1057741),(98434,1057741)]⟩,
  ⟨7,[463911,497703,562215,594983,628775,1376541710375,1410901448743,1445261187111,1480694667303,1515054405671,1549414144039],[]⟩,
  ⟨7,[463911,530471,562215,594983,628775,1376541743143,1410901481511,1445261219879,1480694700071,1515054438439,1549414176807],[]⟩
]

private def rows8 : Array Advice := #[
  ⟨6,[1376541709350,1410901447718,1445261186086,1480694666278,1515054404646,1549414143014,496678,562214,594982],[(16514,386),(65666,388),(81922,1057677),(82050,1057677)]⟩,
  ⟨7,[464935,496679,562215,594983,628775,1376541677607,1410901415975,1445261154343,1480694634535,1515054372903,1549414111271],[]⟩,
  ⟨7,[496679,530471,562215,594983,628775,1376541743143,1410901481511,1445261219879,1480694700071,1515054438439,1549414176807],[]⟩,
  ⟨6,[1376541742118,1410901480486,1445261218854,1480694699046,1515054437414,1549414175782,529446,562214,594982],[(16514,392),(32898,394),(49154,992141),(49282,992141)]⟩,
  ⟨7,[464935,529447,562215,594983,628775,1376541677607,1410901415975,1445261154343,1480694634535,1515054372903,1549414111271],[]⟩,
  ⟨7,[497703,529447,562215,594983,628775,1376541710375,1410901448743,1445261187111,1480694667303,1515054405671,1549414144039],[]⟩,
  ⟨7,[201767,267303,1480692339751,1515052078119,1549411816487,1584845296679,1619205035047,1653564773415,562215],[(514,398),(1026,400),(1538,660047)]⟩,
  ⟨6,[267302,302118,562214,597030,629798,1480692374566,1515052112934,1549411851302,1584845331494,1619205069862,1653564808230],[]⟩,
  ⟨6,[267302,334886,562214,597030,629798,1480692407334,1515052145702,1549411884070,1584845364262,1619205102630,1653564840998],[]⟩,
  ⟨7,[201767,300071,1480692372519,1515052110887,1549411849255,1584845329447,1619205067815,1653564806183,562215],[(258,404),(1026,406),(1282,659983)]⟩,
  ⟨6,[269350,300070,562214,597030,629798,1480692341798,1515052080166,1549411818534,1584845298726,1619205037094,1653564775462],[]⟩,
  ⟨6,[300070,334886,562214,597030,629798,1480692407334,1515052145702,1549411884070,1584845364262,1619205102630,1653564840998],[]⟩,
  ⟨7,[201767,332839,1480692405287,1515052143655,1549411882023,1584845362215,1619205100583,1653564838951,562215],[(258,410),(514,412),(770,594447)]⟩,
  ⟨6,[269350,332838,562214,597030,629798,1480692341798,1515052080166,1549411818534,1584845298726,1619205037094,1653564775462],[]⟩,
  ⟨6,[302118,332838,562214,597030,629798,1480692374566,1515052112934,1549411851302,1584845331494,1619205069862,1653564808230],[]⟩,
  ⟨7,[201767,1376540529703,1410900268071,1445260006439,365607,1584846443559,1619206181927,1653565920295,562215],[(4098,416),(8194,418),(12290,858895)]⟩,
  ⟨6,[365606,400422,562214,597030,629798,1376540564518,1410900302886,1445260041254,1584846478374,1619206216742,1653565955110],[]⟩,
  ⟨6,[365606,433190,562214,597030,629798,1376540597286,1410900335654,1445260074022,1584846511142,1619206249510,1653565987878],[]⟩,
  ⟨7,[201767,1376540562471,1410900300839,1445260039207,398375,1584846476327,1619206214695,1653565953063,562215],[(2050,422),(8194,424),(10242,858831)]⟩,
  ⟨6,[367654,398374,562214,597030,629798,1376540531750,1410900270118,1445260008486,1584846445606,1619206183974,1653565922342],[]⟩,
  ⟨6,[398374,433190,562214,597030,629798,1376540597286,1410900335654,1445260074022,1584846511142,1619206249510,1653565987878],[]⟩,
  ⟨7,[201767,1376540595239,1410900333607,1445260071975,431143,1584846509095,1619206247463,1653565985831,562215],[(2050,428),(4098,430),(6146,793295)]⟩,
  ⟨6,[367654,431142,562214,597030,629798,1376540531750,1410900270118,1445260008486,1584846445606,1619206183974,1653565922342],[]⟩,
  ⟨6,[400422,431142,562214,597030,629798,1376540564518,1410900302886,1445260041254,1584846478374,1619206216742,1653565955110],[]⟩
]

private def rows9 : Array Advice := #[
  ⟨7,[201767,1376541676583,1410901414951,1445261153319,1480694633511,1515054371879,1549414110247,463911,562215],[(32770,434),(65538,436),(98306,1057743)]⟩,
  ⟨6,[463910,498726,562214,597030,629798,1376541711398,1410901449766,1445261188134,1480694668326,1515054406694,1549414145062],[]⟩,
  ⟨6,[463910,531494,562214,597030,629798,1376541744166,1410901482534,1445261220902,1480694701094,1515054439462,1549414177830],[]⟩,
  ⟨7,[201767,1376541709351,1410901447719,1445261186087,1480694666279,1515054404647,1549414143015,496679,562215],[(16386,440),(65538,442),(81922,1057679)]⟩,
  ⟨6,[465958,496678,562214,597030,629798,1376541678630,1410901416998,1445261155366,1480694635558,1515054373926,1549414112294],[]⟩,
  ⟨6,[496678,531494,562214,597030,629798,1376541744166,1410901482534,1445261220902,1480694701094,1515054439462,1549414177830],[]⟩,
  ⟨7,[201767,1376541742119,1410901480487,1445261218855,1480694699047,1515054437415,1549414175783,529447,562215],[(16386,446),(32770,448),(49154,992143)]⟩,
  ⟨6,[465958,529446,562214,597030,629798,1376541678630,1410901416998,1445261155366,1480694635558,1515054373926,1549414112294],[]⟩,
  ⟨6,[498726,529446,562214,597030,629798,1376541711398,1410901449766,1445261188134,1480694668326,1515054406694,1549414145062],[]⟩,
  ⟨6,[234534,267302,1480692339750,1515052078118,1549411816486,1584845296678,1619205035046,1653564773414,562214],[(514,452),(1026,454),(1538,660045)]⟩,
  ⟨7,[267303,301095,562215,596007,628775,1480692373543,1515052111911,1549411850279,1584845330471,1619205068839,1653564807207],[]⟩,
  ⟨7,[267303,333863,562215,596007,628775,1480692406311,1515052144679,1549411883047,1584845363239,1619205101607,1653564839975],[]⟩,
  ⟨6,[234534,300070,1480692372518,1515052110886,1549411849254,1584845329446,1619205067814,1653564806182,562214],[(258,458),(1026,460),(1282,659981)]⟩,
  ⟨7,[268327,300071,562215,596007,628775,1480692340775,1515052079143,1549411817511,1584845297703,1619205036071,1653564774439],[]⟩,
  ⟨7,[300071,333863,562215,596007,628775,1480692406311,1515052144679,1549411883047,1584845363239,1619205101607,1653564839975],[]⟩,
  ⟨6,[234534,332838,1480692405286,1515052143654,1549411882022,1584845362214,1619205100582,1653564838950,562214],[(258,464),(514,466),(770,594445)]⟩,
  ⟨7,[268327,332839,562215,596007,628775,1480692340775,1515052079143,1549411817511,1584845297703,1619205036071,1653564774439],[]⟩,
  ⟨7,[301095,332839,562215,596007,628775,1480692373543,1515052111911,1549411850279,1584845330471,1619205068839,1653564807207],[]⟩,
  ⟨6,[234534,1376540529702,1410900268070,1445260006438,365606,1584846443558,1619206181926,1653565920294,562214],[(4098,470),(8194,472),(12290,858893)]⟩,
  ⟨7,[365607,399399,562215,596007,628775,1376540563495,1410900301863,1445260040231,1584846477351,1619206215719,1653565954087],[]⟩,
  ⟨7,[365607,432167,562215,596007,628775,1376540596263,1410900334631,1445260072999,1584846510119,1619206248487,1653565986855],[]⟩,
  ⟨6,[234534,1376540562470,1410900300838,1445260039206,398374,1584846476326,1619206214694,1653565953062,562214],[(2050,476),(8194,478),(10242,858829)]⟩,
  ⟨7,[366631,398375,562215,596007,628775,1376540530727,1410900269095,1445260007463,1584846444583,1619206182951,1653565921319],[]⟩,
  ⟨7,[398375,432167,562215,596007,628775,1376540596263,1410900334631,1445260072999,1584846510119,1619206248487,1653565986855],[]⟩
]

private def rows10 : Array Advice := #[
  ⟨6,[234534,1376540595238,1410900333606,1445260071974,431142,1584846509094,1619206247462,1653565985830,562214],[(2050,482),(4098,484),(6146,793293)]⟩,
  ⟨7,[366631,431143,562215,596007,628775,1376540530727,1410900269095,1445260007463,1584846444583,1619206182951,1653565921319],[]⟩,
  ⟨7,[399399,431143,562215,596007,628775,1376540563495,1410900301863,1445260040231,1584846477351,1619206215719,1653565954087],[]⟩,
  ⟨6,[234534,1376541676582,1410901414950,1445261153318,1480694633510,1515054371878,1549414110246,463910,562214],[(32770,488),(65538,490),(98306,1057741)]⟩,
  ⟨7,[463911,497703,562215,596007,628775,1376541710375,1410901448743,1445261187111,1480694667303,1515054405671,1549414144039],[]⟩,
  ⟨7,[463911,530471,562215,596007,628775,1376541743143,1410901481511,1445261219879,1480694700071,1515054438439,1549414176807],[]⟩,
  ⟨6,[234534,1376541709350,1410901447718,1445261186086,1480694666278,1515054404646,1549414143014,496678,562214],[(16386,494),(65538,496),(81922,1057677)]⟩,
  ⟨7,[464935,496679,562215,596007,628775,1376541677607,1410901415975,1445261154343,1480694634535,1515054372903,1549414111271],[]⟩,
  ⟨7,[496679,530471,562215,596007,628775,1376541743143,1410901481511,1445261219879,1480694700071,1515054438439,1549414176807],[]⟩,
  ⟨6,[234534,1376541742118,1410901480486,1445261218854,1480694699046,1515054437414,1549414175782,529446,562214],[(16386,500),(32770,502),(49154,992141)]⟩,
  ⟨7,[464935,529447,562215,596007,628775,1376541677607,1410901415975,1445261154343,1480694634535,1515054372903,1549414111271],[]⟩,
  ⟨7,[497703,529447,562215,596007,628775,1376541710375,1410901448743,1445261187111,1480694667303,1515054405671,1549414144039],[]⟩,
  ⟨6,[267302,1410900268070,1445260006438,365606,1515052078118,1549411816486,1584846443558,1619206181926,1653565920294,562214],[(130,506)]⟩,
  ⟨7,[267303,365607,562215,596007,628775,1410900268071,1445260006439,1515052078119,1549411816487,1584846443559,1619206181927],[]⟩,
  ⟨6,[267302,1410900300838,1445260039206,1480692339750,398374,1549411816486,1584846476326,1619206214694,1653565953062,562214],[(130,510)]⟩,
  ⟨7,[267303,398375,562215,596007,628775,1410900300839,1445260039207,1480692339751,1549411816487,1584846476327,1619206214695],[]⟩,
  ⟨6,[267302,1410900333606,1445260071974,1480692339750,1515052078118,431142,1584846509094,1619206247462,1653565985830,562214],[(130,514)]⟩,
  ⟨7,[267303,431143,562215,596007,628775,1410900333607,1445260071975,1480692339751,1515052078119,1584846509095,1619206247463],[]⟩,
  ⟨6,[267302,1410901414950,1445261153318,1480694633510,1515054371878,1549414110246,463910,1619205035046,1653564773414,562214],[(130,518)]⟩,
  ⟨7,[267303,463911,562215,596007,628775,1410901414951,1445261153319,1480694633511,1515054371879,1549414110247,1619205035047],[]⟩,
  ⟨6,[267302,1410901447718,1445261186086,1480694666278,1515054404646,1549414143014,1584845296678,496678,1653564773414,562214],[(130,522)]⟩,
  ⟨7,[267303,496679,562215,596007,628775,1410901447719,1445261186087,1480694666279,1515054404647,1549414143015,1584845296679],[]⟩,
  ⟨6,[267302,1410901480486,1445261218854,1480694699046,1515054437414,1549414175782,1584845296678,1619205035046,529446,562214],[(130,526)]⟩,
  ⟨7,[267303,529447,562215,596007,628775,1410901480487,1445261218855,1480694699047,1515054437415,1549414175783,1584845296679],[]⟩
]

private def rows11 : Array Advice := #[
  ⟨6,[1376540529702,300070,1445260006438,365606,1515052110886,1549411849254,1584846443558,1619206181926,1653565920294,562214],[(130,530)]⟩,
  ⟨7,[300071,365607,562215,596007,628775,1376540529703,1445260006439,1515052110887,1549411849255,1584846443559,1619206181927],[]⟩,
  ⟨6,[1376540562470,300070,1445260039206,1480692372518,398374,1549411849254,1584846476326,1619206214694,1653565953062,562214],[(130,534)]⟩,
  ⟨7,[300071,398375,562215,596007,628775,1376540562471,1445260039207,1480692372519,1549411849255,1584846476327,1619206214695],[]⟩,
  ⟨6,[1376540595238,300070,1445260071974,1480692372518,1515052110886,431142,1584846509094,1619206247462,1653565985830,562214],[(130,538)]⟩,
  ⟨7,[300071,431143,562215,596007,628775,1376540595239,1445260071975,1480692372519,1515052110887,1584846509095,1619206247463],[]⟩,
  ⟨6,[1376541676582,300070,1445261153318,1480694633510,1515054371878,1549414110246,463910,1619205067814,1653564806182,562214],[(130,542)]⟩,
  ⟨7,[300071,463911,562215,596007,628775,1376541676583,1445261153319,1480694633511,1515054371879,1549414110247,1619205067815],[]⟩,
  ⟨6,[1376541709350,300070,1445261186086,1480694666278,1515054404646,1549414143014,1584845329446,496678,1653564806182,562214],[(130,546)]⟩,
  ⟨7,[300071,496679,562215,596007,628775,1376541709351,1445261186087,1480694666279,1515054404647,1549414143015,1584845329447],[]⟩,
  ⟨6,[1376541742118,300070,1445261218854,1480694699046,1515054437414,1549414175782,1584845329446,1619205067814,529446,562214],[(130,550)]⟩,
  ⟨7,[300071,529447,562215,596007,628775,1376541742119,1445261218855,1480694699047,1515054437415,1549414175783,1584845329447],[]⟩,
  ⟨6,[1376540529702,1410900268070,332838,365606,1515052143654,1549411882022,1584846443558,1619206181926,1653565920294,562214],[(130,554)]⟩,
  ⟨7,[332839,365607,562215,596007,628775,1376540529703,1410900268071,1515052143655,1549411882023,1584846443559,1619206181927],[]⟩,
  ⟨6,[1376540562470,1410900300838,332838,1480692405286,398374,1549411882022,1584846476326,1619206214694,1653565953062,562214],[(130,558)]⟩,
  ⟨7,[332839,398375,562215,596007,628775,1376540562471,1410900300839,1480692405287,1549411882023,1584846476327,1619206214695],[]⟩,
  ⟨6,[1376540595238,1410900333606,332838,1480692405286,1515052143654,431142,1584846509094,1619206247462,1653565985830,562214],[(130,562)]⟩,
  ⟨7,[332839,431143,562215,596007,628775,1376540595239,1410900333607,1480692405287,1515052143655,1584846509095,1619206247463],[]⟩,
  ⟨6,[1376541676582,1410901414950,332838,1480694633510,1515054371878,1549414110246,463910,1619205100582,1653564838950,562214],[(130,566)]⟩,
  ⟨7,[332839,463911,562215,596007,628775,1376541676583,1410901414951,1480694633511,1515054371879,1549414110247,1619205100583],[]⟩,
  ⟨6,[1376541709350,1410901447718,332838,1480694666278,1515054404646,1549414143014,1584845362214,496678,1653564838950,562214],[(130,570)]⟩,
  ⟨7,[332839,496679,562215,596007,628775,1376541709351,1410901447719,1480694666279,1515054404647,1549414143015,1584845362215],[]⟩,
  ⟨6,[1376541742118,1410901480486,332838,1480694699046,1515054437414,1549414175782,1584845362214,1619205100582,529446,562214],[(130,574)]⟩,
  ⟨7,[332839,529447,562215,596007,628775,1376541742119,1410901480487,1480694699047,1515054437415,1549414175783,1584845362215],[]⟩
]

private def rows12 : Array Advice := #[
  ⟨6,[1376541676582,1410901414950,1445261153318,365606,1515054371878,1549414110246,463910,1619206181926,1653565920294,562214],[(130,578)]⟩,
  ⟨7,[365607,463911,562215,596007,628775,1376541676583,1410901414951,1445261153319,1515054371879,1549414110247,1619206181927],[]⟩,
  ⟨6,[1376541709350,1410901447718,1445261186086,365606,1515054404646,1549414143014,1584846443558,496678,1653565920294,562214],[(130,582)]⟩,
  ⟨7,[365607,496679,562215,596007,628775,1376541709351,1410901447719,1445261186087,1515054404647,1549414143015,1584846443559],[]⟩,
  ⟨6,[1376541742118,1410901480486,1445261218854,365606,1515054437414,1549414175782,1584846443558,1619206181926,529446,562214],[(130,586)]⟩,
  ⟨7,[365607,529447,562215,596007,628775,1376541742119,1410901480487,1445261218855,1515054437415,1549414175783,1584846443559],[]⟩,
  ⟨6,[1376541676582,1410901414950,1445261153318,1480694633510,398374,1549414110246,463910,1619206214694,1653565953062,562214],[(130,590)]⟩,
  ⟨7,[398375,463911,562215,596007,628775,1376541676583,1410901414951,1445261153319,1480694633511,1549414110247,1619206214695],[]⟩,
  ⟨6,[1376541709350,1410901447718,1445261186086,1480694666278,398374,1549414143014,1584846476326,496678,1653565953062,562214],[(130,594)]⟩,
  ⟨7,[398375,496679,562215,596007,628775,1376541709351,1410901447719,1445261186087,1480694666279,1549414143015,1584846476327],[]⟩,
  ⟨6,[1376541742118,1410901480486,1445261218854,1480694699046,398374,1549414175782,1584846476326,1619206214694,529446,562214],[(130,598)]⟩,
  ⟨7,[398375,529447,562215,596007,628775,1376541742119,1410901480487,1445261218855,1480694699047,1549414175783,1584846476327],[]⟩,
  ⟨6,[1376541676582,1410901414950,1445261153318,1480694633510,1515054371878,431142,463910,1619206247462,1653565985830,562214],[(130,602)]⟩,
  ⟨7,[431143,463911,562215,596007,628775,1376541676583,1410901414951,1445261153319,1480694633511,1515054371879,1619206247463],[]⟩,
  ⟨6,[1376541709350,1410901447718,1445261186086,1480694666278,1515054404646,431142,1584846509094,496678,1653565985830,562214],[(130,606)]⟩,
  ⟨7,[431143,496679,562215,596007,628775,1376541709351,1410901447719,1445261186087,1480694666279,1515054404647,1584846509095],[]⟩,
  ⟨6,[1376541742118,1410901480486,1445261218854,1480694699046,1515054437414,431142,1584846509094,1619206247462,529446,562214],[(130,610)]⟩,
  ⟨7,[431143,529447,562215,596007,628775,1376541742119,1410901480487,1445261218855,1480694699047,1515054437415,1584846509095],[]⟩,
  ⟨7,[201767,267303,1410900268071,1445260006439,365607,1515052078119,1549411816487,1584846443559,1619206181927,1653565920295],[(2,614)]⟩,
  ⟨6,[267302,365606,564262,597030,629798,1410900268070,1445260006438,1515052078118,1549411816486,1584846443558,1619206181926],[]⟩,
  ⟨7,[201767,267303,1410900300839,1445260039207,1480692339751,398375,1549411816487,1584846476327,1619206214695,1653565953063],[(2,618)]⟩,
  ⟨6,[267302,398374,564262,597030,629798,1410900300838,1445260039206,1480692339750,1549411816486,1584846476326,1619206214694],[]⟩,
  ⟨7,[201767,267303,1410900333607,1445260071975,1480692339751,1515052078119,431143,1584846509095,1619206247463,1653565985831],[(2,622)]⟩,
  ⟨6,[267302,431142,564262,597030,629798,1410900333606,1445260071974,1480692339750,1515052078118,1584846509094,1619206247462],[]⟩
]

private def rows13 : Array Advice := #[
  ⟨7,[201767,267303,1410901414951,1445261153319,1480694633511,1515054371879,1549414110247,463911,1619205035047,1653564773415],[(2,626)]⟩,
  ⟨6,[267302,463910,564262,597030,629798,1410901414950,1445261153318,1480694633510,1515054371878,1549414110246,1619205035046],[]⟩,
  ⟨7,[201767,267303,1410901447719,1445261186087,1480694666279,1515054404647,1549414143015,1584845296679,496679,1653564773415],[(2,630)]⟩,
  ⟨6,[267302,496678,564262,597030,629798,1410901447718,1445261186086,1480694666278,1515054404646,1549414143014,1584845296678],[]⟩,
  ⟨7,[201767,267303,1410901480487,1445261218855,1480694699047,1515054437415,1549414175783,1584845296679,1619205035047,529447],[(2,634)]⟩,
  ⟨6,[267302,529446,564262,597030,629798,1410901480486,1445261218854,1480694699046,1515054437414,1549414175782,1584845296678],[]⟩,
  ⟨7,[201767,1376540529703,300071,1445260006439,365607,1515052110887,1549411849255,1584846443559,1619206181927,1653565920295],[(2,638)]⟩,
  ⟨6,[300070,365606,564262,597030,629798,1376540529702,1445260006438,1515052110886,1549411849254,1584846443558,1619206181926],[]⟩,
  ⟨7,[201767,1376540562471,300071,1445260039207,1480692372519,398375,1549411849255,1584846476327,1619206214695,1653565953063],[(2,642)]⟩,
  ⟨6,[300070,398374,564262,597030,629798,1376540562470,1445260039206,1480692372518,1549411849254,1584846476326,1619206214694],[]⟩,
  ⟨7,[201767,1376540595239,300071,1445260071975,1480692372519,1515052110887,431143,1584846509095,1619206247463,1653565985831],[(2,646)]⟩,
  ⟨6,[300070,431142,564262,597030,629798,1376540595238,1445260071974,1480692372518,1515052110886,1584846509094,1619206247462],[]⟩,
  ⟨7,[201767,1376541676583,300071,1445261153319,1480694633511,1515054371879,1549414110247,463911,1619205067815,1653564806183],[(2,650)]⟩,
  ⟨6,[300070,463910,564262,597030,629798,1376541676582,1445261153318,1480694633510,1515054371878,1549414110246,1619205067814],[]⟩,
  ⟨7,[201767,1376541709351,300071,1445261186087,1480694666279,1515054404647,1549414143015,1584845329447,496679,1653564806183],[(2,654)]⟩,
  ⟨6,[300070,496678,564262,597030,629798,1376541709350,1445261186086,1480694666278,1515054404646,1549414143014,1584845329446],[]⟩,
  ⟨7,[201767,1376541742119,300071,1445261218855,1480694699047,1515054437415,1549414175783,1584845329447,1619205067815,529447],[(2,658)]⟩,
  ⟨6,[300070,529446,564262,597030,629798,1376541742118,1445261218854,1480694699046,1515054437414,1549414175782,1584845329446],[]⟩,
  ⟨7,[201767,1376540529703,1410900268071,332839,365607,1515052143655,1549411882023,1584846443559,1619206181927,1653565920295],[(2,662)]⟩,
  ⟨6,[332838,365606,564262,597030,629798,1376540529702,1410900268070,1515052143654,1549411882022,1584846443558,1619206181926],[]⟩,
  ⟨7,[201767,1376540562471,1410900300839,332839,1480692405287,398375,1549411882023,1584846476327,1619206214695,1653565953063],[(2,666)]⟩,
  ⟨6,[332838,398374,564262,597030,629798,1376540562470,1410900300838,1480692405286,1549411882022,1584846476326,1619206214694],[]⟩,
  ⟨7,[201767,1376540595239,1410900333607,332839,1480692405287,1515052143655,431143,1584846509095,1619206247463,1653565985831],[(2,670)]⟩,
  ⟨6,[332838,431142,564262,597030,629798,1376540595238,1410900333606,1480692405286,1515052143654,1584846509094,1619206247462],[]⟩
]

private def rows14 : Array Advice := #[
  ⟨7,[201767,1376541676583,1410901414951,332839,1480694633511,1515054371879,1549414110247,463911,1619205100583,1653564838951],[(2,674)]⟩,
  ⟨6,[332838,463910,564262,597030,629798,1376541676582,1410901414950,1480694633510,1515054371878,1549414110246,1619205100582],[]⟩,
  ⟨7,[201767,1376541709351,1410901447719,332839,1480694666279,1515054404647,1549414143015,1584845362215,496679,1653564838951],[(2,678)]⟩,
  ⟨6,[332838,496678,564262,597030,629798,1376541709350,1410901447718,1480694666278,1515054404646,1549414143014,1584845362214],[]⟩,
  ⟨7,[201767,1376541742119,1410901480487,332839,1480694699047,1515054437415,1549414175783,1584845362215,1619205100583,529447],[(2,682)]⟩,
  ⟨6,[332838,529446,564262,597030,629798,1376541742118,1410901480486,1480694699046,1515054437414,1549414175782,1584845362214],[]⟩,
  ⟨7,[201767,1376541676583,1410901414951,1445261153319,365607,1515054371879,1549414110247,463911,1619206181927,1653565920295],[(2,686)]⟩,
  ⟨6,[365606,463910,564262,597030,629798,1376541676582,1410901414950,1445261153318,1515054371878,1549414110246,1619206181926],[]⟩,
  ⟨7,[201767,1376541709351,1410901447719,1445261186087,365607,1515054404647,1549414143015,1584846443559,496679,1653565920295],[(2,690)]⟩,
  ⟨6,[365606,496678,564262,597030,629798,1376541709350,1410901447718,1445261186086,1515054404646,1549414143014,1584846443558],[]⟩,
  ⟨7,[201767,1376541742119,1410901480487,1445261218855,365607,1515054437415,1549414175783,1584846443559,1619206181927,529447],[(2,694)]⟩,
  ⟨6,[365606,529446,564262,597030,629798,1376541742118,1410901480486,1445261218854,1515054437414,1549414175782,1584846443558],[]⟩,
  ⟨7,[201767,1376541676583,1410901414951,1445261153319,1480694633511,398375,1549414110247,463911,1619206214695,1653565953063],[(2,698)]⟩,
  ⟨6,[398374,463910,564262,597030,629798,1376541676582,1410901414950,1445261153318,1480694633510,1549414110246,1619206214694],[]⟩,
  ⟨7,[201767,1376541709351,1410901447719,1445261186087,1480694666279,398375,1549414143015,1584846476327,496679,1653565953063],[(2,702)]⟩,
  ⟨6,[398374,496678,564262,597030,629798,1376541709350,1410901447718,1445261186086,1480694666278,1549414143014,1584846476326],[]⟩,
  ⟨7,[201767,1376541742119,1410901480487,1445261218855,1480694699047,398375,1549414175783,1584846476327,1619206214695,529447],[(2,706)]⟩,
  ⟨6,[398374,529446,564262,597030,629798,1376541742118,1410901480486,1445261218854,1480694699046,1549414175782,1584846476326],[]⟩,
  ⟨7,[201767,1376541676583,1410901414951,1445261153319,1480694633511,1515054371879,431143,463911,1619206247463,1653565985831],[(2,710)]⟩,
  ⟨6,[431142,463910,564262,597030,629798,1376541676582,1410901414950,1445261153318,1480694633510,1515054371878,1619206247462],[]⟩,
  ⟨7,[201767,1376541709351,1410901447719,1445261186087,1480694666279,1515054404647,431143,1584846509095,496679,1653565985831],[(2,714)]⟩,
  ⟨6,[431142,496678,564262,597030,629798,1376541709350,1410901447718,1445261186086,1480694666278,1515054404646,1584846509094],[]⟩,
  ⟨7,[201767,1376541742119,1410901480487,1445261218855,1480694699047,1515054437415,431143,1584846509095,1619206247463,529447],[(2,718)]⟩,
  ⟨6,[431142,529446,564262,597030,629798,1376541742118,1410901480486,1445261218854,1480694699046,1515054437414,1584846509094],[]⟩
]

private def rows15 : Array Advice := #[
  ⟨6,[234534,267302,1410900268070,1445260006438,365606,1515052078118,1549411816486,1584846443558,1619206181926,1653565920294],[(2,722)]⟩,
  ⟨7,[267303,365607,563239,596007,628775,1410900268071,1445260006439,1515052078119,1549411816487,1584846443559,1619206181927],[]⟩,
  ⟨6,[234534,267302,1410900300838,1445260039206,1480692339750,398374,1549411816486,1584846476326,1619206214694,1653565953062],[(2,726)]⟩,
  ⟨7,[267303,398375,563239,596007,628775,1410900300839,1445260039207,1480692339751,1549411816487,1584846476327,1619206214695],[]⟩,
  ⟨6,[234534,267302,1410900333606,1445260071974,1480692339750,1515052078118,431142,1584846509094,1619206247462,1653565985830],[(2,730)]⟩,
  ⟨7,[267303,431143,563239,596007,628775,1410900333607,1445260071975,1480692339751,1515052078119,1584846509095,1619206247463],[]⟩,
  ⟨6,[234534,267302,1410901414950,1445261153318,1480694633510,1515054371878,1549414110246,463910,1619205035046,1653564773414],[(2,734)]⟩,
  ⟨7,[267303,463911,563239,596007,628775,1410901414951,1445261153319,1480694633511,1515054371879,1549414110247,1619205035047],[]⟩,
  ⟨6,[234534,267302,1410901447718,1445261186086,1480694666278,1515054404646,1549414143014,1584845296678,496678,1653564773414],[(2,738)]⟩,
  ⟨7,[267303,496679,563239,596007,628775,1410901447719,1445261186087,1480694666279,1515054404647,1549414143015,1584845296679],[]⟩,
  ⟨6,[234534,267302,1410901480486,1445261218854,1480694699046,1515054437414,1549414175782,1584845296678,1619205035046,529446],[(2,742)]⟩,
  ⟨7,[267303,529447,563239,596007,628775,1410901480487,1445261218855,1480694699047,1515054437415,1549414175783,1584845296679],[]⟩,
  ⟨6,[234534,1376540529702,300070,1445260006438,365606,1515052110886,1549411849254,1584846443558,1619206181926,1653565920294],[(2,746)]⟩,
  ⟨7,[300071,365607,563239,596007,628775,1376540529703,1445260006439,1515052110887,1549411849255,1584846443559,1619206181927],[]⟩,
  ⟨6,[234534,1376540562470,300070,1445260039206,1480692372518,398374,1549411849254,1584846476326,1619206214694,1653565953062],[(2,750)]⟩,
  ⟨7,[300071,398375,563239,596007,628775,1376540562471,1445260039207,1480692372519,1549411849255,1584846476327,1619206214695],[]⟩,
  ⟨6,[234534,1376540595238,300070,1445260071974,1480692372518,1515052110886,431142,1584846509094,1619206247462,1653565985830],[(2,754)]⟩,
  ⟨7,[300071,431143,563239,596007,628775,1376540595239,1445260071975,1480692372519,1515052110887,1584846509095,1619206247463],[]⟩,
  ⟨6,[234534,1376541676582,300070,1445261153318,1480694633510,1515054371878,1549414110246,463910,1619205067814,1653564806182],[(2,758)]⟩,
  ⟨7,[300071,463911,563239,596007,628775,1376541676583,1445261153319,1480694633511,1515054371879,1549414110247,1619205067815],[]⟩,
  ⟨6,[234534,1376541709350,300070,1445261186086,1480694666278,1515054404646,1549414143014,1584845329446,496678,1653564806182],[(2,762)]⟩,
  ⟨7,[300071,496679,563239,596007,628775,1376541709351,1445261186087,1480694666279,1515054404647,1549414143015,1584845329447],[]⟩,
  ⟨6,[234534,1376541742118,300070,1445261218854,1480694699046,1515054437414,1549414175782,1584845329446,1619205067814,529446],[(2,766)]⟩,
  ⟨7,[300071,529447,563239,596007,628775,1376541742119,1445261218855,1480694699047,1515054437415,1549414175783,1584845329447],[]⟩
]

private def rows16 : Array Advice := #[
  ⟨6,[234534,1376540529702,1410900268070,332838,365606,1515052143654,1549411882022,1584846443558,1619206181926,1653565920294],[(2,770)]⟩,
  ⟨7,[332839,365607,563239,596007,628775,1376540529703,1410900268071,1515052143655,1549411882023,1584846443559,1619206181927],[]⟩,
  ⟨6,[234534,1376540562470,1410900300838,332838,1480692405286,398374,1549411882022,1584846476326,1619206214694,1653565953062],[(2,774)]⟩,
  ⟨7,[332839,398375,563239,596007,628775,1376540562471,1410900300839,1480692405287,1549411882023,1584846476327,1619206214695],[]⟩,
  ⟨6,[234534,1376540595238,1410900333606,332838,1480692405286,1515052143654,431142,1584846509094,1619206247462,1653565985830],[(2,778)]⟩,
  ⟨7,[332839,431143,563239,596007,628775,1376540595239,1410900333607,1480692405287,1515052143655,1584846509095,1619206247463],[]⟩,
  ⟨6,[234534,1376541676582,1410901414950,332838,1480694633510,1515054371878,1549414110246,463910,1619205100582,1653564838950],[(2,782)]⟩,
  ⟨7,[332839,463911,563239,596007,628775,1376541676583,1410901414951,1480694633511,1515054371879,1549414110247,1619205100583],[]⟩,
  ⟨6,[234534,1376541709350,1410901447718,332838,1480694666278,1515054404646,1549414143014,1584845362214,496678,1653564838950],[(2,786)]⟩,
  ⟨7,[332839,496679,563239,596007,628775,1376541709351,1410901447719,1480694666279,1515054404647,1549414143015,1584845362215],[]⟩,
  ⟨6,[234534,1376541742118,1410901480486,332838,1480694699046,1515054437414,1549414175782,1584845362214,1619205100582,529446],[(2,790)]⟩,
  ⟨7,[332839,529447,563239,596007,628775,1376541742119,1410901480487,1480694699047,1515054437415,1549414175783,1584845362215],[]⟩,
  ⟨6,[234534,1376541676582,1410901414950,1445261153318,365606,1515054371878,1549414110246,463910,1619206181926,1653565920294],[(2,794)]⟩,
  ⟨7,[365607,463911,563239,596007,628775,1376541676583,1410901414951,1445261153319,1515054371879,1549414110247,1619206181927],[]⟩,
  ⟨6,[234534,1376541709350,1410901447718,1445261186086,365606,1515054404646,1549414143014,1584846443558,496678,1653565920294],[(2,798)]⟩,
  ⟨7,[365607,496679,563239,596007,628775,1376541709351,1410901447719,1445261186087,1515054404647,1549414143015,1584846443559],[]⟩,
  ⟨6,[234534,1376541742118,1410901480486,1445261218854,365606,1515054437414,1549414175782,1584846443558,1619206181926,529446],[(2,802)]⟩,
  ⟨7,[365607,529447,563239,596007,628775,1376541742119,1410901480487,1445261218855,1515054437415,1549414175783,1584846443559],[]⟩,
  ⟨6,[234534,1376541676582,1410901414950,1445261153318,1480694633510,398374,1549414110246,463910,1619206214694,1653565953062],[(2,806)]⟩,
  ⟨7,[398375,463911,563239,596007,628775,1376541676583,1410901414951,1445261153319,1480694633511,1549414110247,1619206214695],[]⟩,
  ⟨6,[234534,1376541709350,1410901447718,1445261186086,1480694666278,398374,1549414143014,1584846476326,496678,1653565953062],[(2,810)]⟩,
  ⟨7,[398375,496679,563239,596007,628775,1376541709351,1410901447719,1445261186087,1480694666279,1549414143015,1584846476327],[]⟩,
  ⟨6,[234534,1376541742118,1410901480486,1445261218854,1480694699046,398374,1549414175782,1584846476326,1619206214694,529446],[(2,814)]⟩,
  ⟨7,[398375,529447,563239,596007,628775,1376541742119,1410901480487,1445261218855,1480694699047,1549414175783,1584846476327],[]⟩
]

private def rows17 : Array Advice := #[
  ⟨6,[234534,1376541676582,1410901414950,1445261153318,1480694633510,1515054371878,431142,463910,1619206247462,1653565985830],[(2,818)]⟩,
  ⟨7,[431143,463911,563239,596007,628775,1376541676583,1410901414951,1445261153319,1480694633511,1515054371879,1619206247463],[]⟩,
  ⟨6,[234534,1376541709350,1410901447718,1445261186086,1480694666278,1515054404646,431142,1584846509094,496678,1653565985830],[(2,822)]⟩,
  ⟨7,[431143,496679,563239,596007,628775,1376541709351,1410901447719,1445261186087,1480694666279,1515054404647,1584846509095],[]⟩,
  ⟨6,[234534,1376541742118,1410901480486,1445261218854,1480694699046,1515054437414,431142,1584846509094,1619206247462,529446],[(2,826)]⟩,
  ⟨7,[431143,529447,563239,596007,628775,1376541742119,1410901480487,1445261218855,1480694699047,1515054437415,1584846509095],[]⟩,
  ⟨6,[267302,1410901414950,1445261153318,365606,1515054371878,1549414110246,463910,1619206181926,1653565920294],[(2,830),(130,832)]⟩,
  ⟨7,[267303,365607,463911,563239,596007,628775,1410901414951,1445261153319,1515054371879,1549414110247],[]⟩,
  ⟨7,[267303,365607,463911,563239,596007,1410901414951,1445261153319,1515054371879,1549414110247,1619206181927,1653565920295],[]⟩,
  ⟨6,[267302,1410901447718,1445261186086,365606,1515054404646,1549414143014,1584846443558,496678,1653565920294],[(2,836),(130,838)]⟩,
  ⟨7,[267303,365607,496679,563239,596007,628775,1410901447719,1445261186087,1515054404647,1549414143015],[]⟩,
  ⟨7,[267303,365607,496679,563239,596007,1410901447719,1445261186087,1515054404647,1549414143015,1584846443559,1653565920295],[]⟩,
  ⟨6,[267302,1410901480486,1445261218854,365606,1515054437414,1549414175782,1584846443558,1619206181926,529446],[(2,842),(130,844)]⟩,
  ⟨7,[267303,365607,529447,563239,596007,628775,1410901480487,1445261218855,1515054437415,1549414175783],[]⟩,
  ⟨7,[267303,365607,529447,563239,596007,1410901480487,1445261218855,1515054437415,1549414175783,1584846443559,1619206181927],[]⟩,
  ⟨6,[267302,1410901414950,1445261153318,1480694633510,398374,1549414110246,463910,1619206214694,1653565953062],[(2,848),(130,850)]⟩,
  ⟨7,[267303,398375,463911,563239,596007,628775,1410901414951,1445261153319,1480694633511,1549414110247],[]⟩,
  ⟨7,[267303,398375,463911,563239,596007,1410901414951,1445261153319,1480694633511,1549414110247,1619206214695,1653565953063],[]⟩,
  ⟨6,[267302,1410901447718,1445261186086,1480694666278,398374,1549414143014,1584846476326,496678,1653565953062],[(2,854),(130,856)]⟩,
  ⟨7,[267303,398375,496679,563239,596007,628775,1410901447719,1445261186087,1480694666279,1549414143015],[]⟩,
  ⟨7,[267303,398375,496679,563239,596007,1410901447719,1445261186087,1480694666279,1549414143015,1584846476327,1653565953063],[]⟩,
  ⟨6,[267302,1410901480486,1445261218854,1480694699046,398374,1549414175782,1584846476326,1619206214694,529446],[(2,860),(130,862)]⟩,
  ⟨7,[267303,398375,529447,563239,596007,628775,1410901480487,1445261218855,1480694699047,1549414175783],[]⟩,
  ⟨7,[267303,398375,529447,563239,596007,1410901480487,1445261218855,1480694699047,1549414175783,1584846476327,1619206214695],[]⟩
]

private def rows18 : Array Advice := #[
  ⟨6,[267302,1410901414950,1445261153318,1480694633510,1515054371878,431142,463910,1619206247462,1653565985830],[(2,866),(130,868)]⟩,
  ⟨7,[267303,431143,463911,563239,596007,628775,1410901414951,1445261153319,1480694633511,1515054371879],[]⟩,
  ⟨7,[267303,431143,463911,563239,596007,1410901414951,1445261153319,1480694633511,1515054371879,1619206247463,1653565985831],[]⟩,
  ⟨6,[267302,1410901447718,1445261186086,1480694666278,1515054404646,431142,1584846509094,496678,1653565985830],[(2,872),(130,874)]⟩,
  ⟨7,[267303,431143,496679,563239,596007,628775,1410901447719,1445261186087,1480694666279,1515054404647],[]⟩,
  ⟨7,[267303,431143,496679,563239,596007,1410901447719,1445261186087,1480694666279,1515054404647,1584846509095,1653565985831],[]⟩,
  ⟨6,[267302,1410901480486,1445261218854,1480694699046,1515054437414,431142,1584846509094,1619206247462,529446],[(2,878),(130,880)]⟩,
  ⟨7,[267303,431143,529447,563239,596007,628775,1410901480487,1445261218855,1480694699047,1515054437415],[]⟩,
  ⟨7,[267303,431143,529447,563239,596007,1410901480487,1445261218855,1480694699047,1515054437415,1584846509095,1619206247463],[]⟩,
  ⟨6,[1376541676582,300070,1445261153318,365606,1515054371878,1549414110246,463910,1619206181926,1653565920294],[(2,884),(130,886)]⟩,
  ⟨7,[300071,365607,463911,563239,596007,628775,1376541676583,1445261153319,1515054371879,1549414110247],[]⟩,
  ⟨7,[300071,365607,463911,563239,596007,1376541676583,1445261153319,1515054371879,1549414110247,1619206181927,1653565920295],[]⟩,
  ⟨6,[1376541709350,300070,1445261186086,365606,1515054404646,1549414143014,1584846443558,496678,1653565920294],[(2,890),(130,892)]⟩,
  ⟨7,[300071,365607,496679,563239,596007,628775,1376541709351,1445261186087,1515054404647,1549414143015],[]⟩,
  ⟨7,[300071,365607,496679,563239,596007,1376541709351,1445261186087,1515054404647,1549414143015,1584846443559,1653565920295],[]⟩,
  ⟨6,[1376541742118,300070,1445261218854,365606,1515054437414,1549414175782,1584846443558,1619206181926,529446],[(2,896),(130,898)]⟩,
  ⟨7,[300071,365607,529447,563239,596007,628775,1376541742119,1445261218855,1515054437415,1549414175783],[]⟩,
  ⟨7,[300071,365607,529447,563239,596007,1376541742119,1445261218855,1515054437415,1549414175783,1584846443559,1619206181927],[]⟩,
  ⟨6,[1376541676582,300070,1445261153318,1480694633510,398374,1549414110246,463910,1619206214694,1653565953062],[(2,902),(130,904)]⟩,
  ⟨7,[300071,398375,463911,563239,596007,628775,1376541676583,1445261153319,1480694633511,1549414110247],[]⟩,
  ⟨7,[300071,398375,463911,563239,596007,1376541676583,1445261153319,1480694633511,1549414110247,1619206214695,1653565953063],[]⟩,
  ⟨6,[1376541709350,300070,1445261186086,1480694666278,398374,1549414143014,1584846476326,496678,1653565953062],[(2,908),(130,910)]⟩,
  ⟨7,[300071,398375,496679,563239,596007,628775,1376541709351,1445261186087,1480694666279,1549414143015],[]⟩,
  ⟨7,[300071,398375,496679,563239,596007,1376541709351,1445261186087,1480694666279,1549414143015,1584846476327,1653565953063],[]⟩
]

private def rows19 : Array Advice := #[
  ⟨6,[1376541742118,300070,1445261218854,1480694699046,398374,1549414175782,1584846476326,1619206214694,529446],[(2,914),(130,916)]⟩,
  ⟨7,[300071,398375,529447,563239,596007,628775,1376541742119,1445261218855,1480694699047,1549414175783],[]⟩,
  ⟨7,[300071,398375,529447,563239,596007,1376541742119,1445261218855,1480694699047,1549414175783,1584846476327,1619206214695],[]⟩,
  ⟨6,[1376541676582,300070,1445261153318,1480694633510,1515054371878,431142,463910,1619206247462,1653565985830],[(2,920),(130,922)]⟩,
  ⟨7,[300071,431143,463911,563239,596007,628775,1376541676583,1445261153319,1480694633511,1515054371879],[]⟩,
  ⟨7,[300071,431143,463911,563239,596007,1376541676583,1445261153319,1480694633511,1515054371879,1619206247463,1653565985831],[]⟩,
  ⟨6,[1376541709350,300070,1445261186086,1480694666278,1515054404646,431142,1584846509094,496678,1653565985830],[(2,926),(130,928)]⟩,
  ⟨7,[300071,431143,496679,563239,596007,628775,1376541709351,1445261186087,1480694666279,1515054404647],[]⟩,
  ⟨7,[300071,431143,496679,563239,596007,1376541709351,1445261186087,1480694666279,1515054404647,1584846509095,1653565985831],[]⟩,
  ⟨6,[1376541742118,300070,1445261218854,1480694699046,1515054437414,431142,1584846509094,1619206247462,529446],[(2,932),(130,934)]⟩,
  ⟨7,[300071,431143,529447,563239,596007,628775,1376541742119,1445261218855,1480694699047,1515054437415],[]⟩,
  ⟨7,[300071,431143,529447,563239,596007,1376541742119,1445261218855,1480694699047,1515054437415,1584846509095,1619206247463],[]⟩,
  ⟨6,[1376541676582,1410901414950,332838,365606,1515054371878,1549414110246,463910,1619206181926,1653565920294],[(2,938),(130,940)]⟩,
  ⟨7,[332839,365607,463911,563239,596007,628775,1376541676583,1410901414951,1515054371879,1549414110247],[]⟩,
  ⟨7,[332839,365607,463911,563239,596007,1376541676583,1410901414951,1515054371879,1549414110247,1619206181927,1653565920295],[]⟩,
  ⟨6,[1376541709350,1410901447718,332838,365606,1515054404646,1549414143014,1584846443558,496678,1653565920294],[(2,944),(130,946)]⟩,
  ⟨7,[332839,365607,496679,563239,596007,628775,1376541709351,1410901447719,1515054404647,1549414143015],[]⟩,
  ⟨7,[332839,365607,496679,563239,596007,1376541709351,1410901447719,1515054404647,1549414143015,1584846443559,1653565920295],[]⟩,
  ⟨6,[1376541742118,1410901480486,332838,365606,1515054437414,1549414175782,1584846443558,1619206181926,529446],[(2,950),(130,952)]⟩,
  ⟨7,[332839,365607,529447,563239,596007,628775,1376541742119,1410901480487,1515054437415,1549414175783],[]⟩,
  ⟨7,[332839,365607,529447,563239,596007,1376541742119,1410901480487,1515054437415,1549414175783,1584846443559,1619206181927],[]⟩,
  ⟨6,[1376541676582,1410901414950,332838,1480694633510,398374,1549414110246,463910,1619206214694,1653565953062],[(2,956),(130,958)]⟩,
  ⟨7,[332839,398375,463911,563239,596007,628775,1376541676583,1410901414951,1480694633511,1549414110247],[]⟩,
  ⟨7,[332839,398375,463911,563239,596007,1376541676583,1410901414951,1480694633511,1549414110247,1619206214695,1653565953063],[]⟩
]

private def rows20 : Array Advice := #[
  ⟨6,[1376541709350,1410901447718,332838,1480694666278,398374,1549414143014,1584846476326,496678,1653565953062],[(2,962),(130,964)]⟩,
  ⟨7,[332839,398375,496679,563239,596007,628775,1376541709351,1410901447719,1480694666279,1549414143015],[]⟩,
  ⟨7,[332839,398375,496679,563239,596007,1376541709351,1410901447719,1480694666279,1549414143015,1584846476327,1653565953063],[]⟩,
  ⟨6,[1376541742118,1410901480486,332838,1480694699046,398374,1549414175782,1584846476326,1619206214694,529446],[(2,968),(130,970)]⟩,
  ⟨7,[332839,398375,529447,563239,596007,628775,1376541742119,1410901480487,1480694699047,1549414175783],[]⟩,
  ⟨7,[332839,398375,529447,563239,596007,1376541742119,1410901480487,1480694699047,1549414175783,1584846476327,1619206214695],[]⟩,
  ⟨6,[1376541676582,1410901414950,332838,1480694633510,1515054371878,431142,463910,1619206247462,1653565985830],[(2,974),(130,976)]⟩,
  ⟨7,[332839,431143,463911,563239,596007,628775,1376541676583,1410901414951,1480694633511,1515054371879],[]⟩,
  ⟨7,[332839,431143,463911,563239,596007,1376541676583,1410901414951,1480694633511,1515054371879,1619206247463,1653565985831],[]⟩,
  ⟨6,[1376541709350,1410901447718,332838,1480694666278,1515054404646,431142,1584846509094,496678,1653565985830],[(2,980),(130,982)]⟩,
  ⟨7,[332839,431143,496679,563239,596007,628775,1376541709351,1410901447719,1480694666279,1515054404647],[]⟩,
  ⟨7,[332839,431143,496679,563239,596007,1376541709351,1410901447719,1480694666279,1515054404647,1584846509095,1653565985831],[]⟩,
  ⟨6,[1376541742118,1410901480486,332838,1480694699046,1515054437414,431142,1584846509094,1619206247462,529446],[(2,986),(130,988)]⟩,
  ⟨7,[332839,431143,529447,563239,596007,628775,1376541742119,1410901480487,1480694699047,1515054437415],[]⟩,
  ⟨7,[332839,431143,529447,563239,596007,1376541742119,1410901480487,1480694699047,1515054437415,1584846509095,1619206247463],[]⟩,
  ⟨4,[164868,197636,230404,264196,296964,329732,363524,396292],[(9,992)]⟩,
  ⟨11,[430187,462955],[(8,994),(40,1080),(72,1100),(136,1120),(264,1140),(520,1160),(1032,1180),(4104,1200),(104,395607),(168,461143),(296,1210),(552,1220),(1064,1230),(4136,1240),(200,461207),(328,1244),(584,1254),(1096,1264),(4168,1274),(392,1278),(648,1288),(1160,1298),(4232,1308),(776,594455),(1288,659991),(4360,1312),(1544,660055),(4616,1316),(5128,1320),(232,395607),(360,395607),(616,395607),(1128,395607),(4200,395607),(424,461143),(680,461143),(1192,461143),(4264,461143),(808,594455),(1320,659991),(4392,1324),(1576,660055),(4648,1332),(5160,1340),(456,461207),(712,461207),(1224,461207),(4296,461207),(840,594455),(1352,659991),(4424,1348),(1608,660055),(4680,1356),(5192,1364),(904,594455),(1416,659991),(4488,1372),(1672,660055),(4744,1380),(5256,1388),(1800,594455),(4872,594455),(5384,659991),(5640,660055)]⟩,
  ⟨12,[430188,462956,502892,535660,568428],[(40,996),(72,998),(136,1000),(264,1002),(520,1004),(1032,1006),(104,395609),(168,461145),(296,1008),(552,1016),(1064,1024),(200,461209),(328,1032),(584,1040),(1096,1048),(392,1056),(648,1064),(1160,1072),(776,594457),(1288,659993),(1544,660057),(232,395609),(360,395609),(616,395609),(1128,395609),(424,461145),(680,461145),(1192,461145),(808,594457),(1320,659993),(1576,660057),(456,461209),(712,461209),(1224,461209),(840,594457),(1352,659993),(1608,660057),(904,594457),(1416,659993),(1672,660057),(1800,594457)]⟩,
  ⟨6,[1376540562470,1410900300838,1445260039206,1550486737958,1584846476326],[(32930,461133),(65698,461133),(131234,461133),(262306,461133),(524450,461133),(98338,3253647444301),(163874,3253647444301),(294946,3253647444301),(557090,3253647444301),(196642,3322366921037),(327714,3322366921037),(589858,3322366921037),(393250,3391086397773),(655394,3391086397773),(786466,1204557),(98434,3253664549325),(163970,3253664549325),(295042,3253664549325),(557186,3253664549325),(196738,3322384026061),(327810,3322384026061),(589954,3322384026061),(393346,3391103502797),(655490,3391103502797),(786562,3461953358285),(229378,1072077),(360450,1072077),(622594,1072077),(425986,1137613),(688130,1137613),(819202,1270925),(458754,1137677),(720898,1137677),(851970,1270925),(917506,1270925)]⟩,
  ⟨5,[1376540563493,1410900301861,1445260040229,1550486738981,1584846477349],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3253647444363),(163906,3253647444363),(294978,3253647444363),(557122,3253647444363),(196674,3322366921099),(327746,3322366921099),(589890,3322366921099),(393282,3391086397835),(655426,3391086397835),(786498,1204619),(98434,3253664614859),(163970,3253664614859),(295042,3253664614859),(557186,3253664614859),(196738,3322384091595),(327810,3322384091595),(589954,3322384091595),(393346,3391103568331),(655490,3391103568331),(786562,3461953358283),(229378,1072075),(360450,1072075),(622594,1072075),(425986,1137611),(688130,1137611),(819202,1270923),(458754,1137675),(720898,1137675),(851970,1270923),(917506,1270923)]⟩,
  ⟨5,[1376540564517,1410900302885,1445260041253,1550486740005,1584846478373],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3253664680331),(163906,3253664680331),(294978,3253664680331),(557122,3253664680331),(196674,3322384157067),(327746,3322384157067),(589890,3322384157067),(393282,3391103633803),(655426,3391103633803),(786498,3461953358219),(98434,3253647444427),(163970,3253647444427),(295042,3253647444427),(557186,3253647444427),(196738,3322366921163),(327810,3322366921163),(589954,3322366921163),(393346,3391086397899),(655490,3391086397899),(786562,1204683),(229378,1072075),(360450,1072075),(622594,1072075),(425986,1137611),(688130,1137611),(819202,1270923),(458754,1137675),(720898,1137675),(851970,1270923),(917506,1270923)]⟩,
  ⟨9,[1272387608649,1306747347017,1341107085385,1550486741065,1584846479433],[(34052,659987),(66820,659987),(132356,659987),(263428,659987),(525572,659987),(98564,3253647446547),(164100,3253647446547),(295172,3253647446547),(557316,3253647446547),(196868,3322366923283),(327940,3322366923283),(590084,3322366923283),(393476,3391086400019),(655620,3391086400019),(786692,1204755),(99332,3253664748179),(164868,3253664748179),(295940,3253664748179),(558084,3253664748179),(197636,3322384224915),(328708,3322384224915),(590852,3322384224915),(394244,3391103701651),(656388,3391103701651),(787460,3461953360531),(229380,1072083),(360452,1072083),(622596,1072083),(425988,1137619),(688132,1137619),(819204,1270931),(458756,1137683),(720900,1137683),(851972,1270931),(917508,1270931)]⟩,
  ⟨8,[1272387609672,1306747348040,1341107086408,1550486742088,1584846480456],[(34308,660049),(67076,660049),(132612,660049),(263684,660049),(525828,660049),(98820,3253647446609),(164356,3253647446609),(295428,3253647446609),(557572,3253647446609),(197124,3322366923345),(328196,3322366923345),(590340,3322366923345),(393732,3391086400081),(655876,3391086400081),(786948,1204817),(99332,3253664813713),(164868,3253664813713),(295940,3253664813713),(558084,3253664813713),(197636,3322384290449),(328708,3322384290449),(590852,3322384290449),(394244,3391103767185),(656388,3391103767185),(787460,3461953360529),(229380,1072081),(360452,1072081),(622596,1072081),(425988,1137617),(688132,1137617),(819204,1270929),(458756,1137681),(720900,1137681),(851972,1270929),(917508,1270929)]⟩,
  ⟨8,[1272387610696,1306747349064,1341107087432,1550486743112,1584846481480],[(34308,660049),(67076,660049),(132612,660049),(263684,660049),(525828,660049),(98820,3253664879185),(164356,3253664879185),(295428,3253664879185),(557572,3253664879185),(197124,3322384355921),(328196,3322384355921),(590340,3322384355921),(393732,3391103832657),(655876,3391103832657),(786948,3461953360465),(99332,3253647446673),(164868,3253647446673),(295940,3253647446673),(558084,3253647446673),(197636,3322366923409),(328708,3322366923409),(590852,3322366923409),(394244,3391086400145),(656388,3391086400145),(787460,1204881),(229380,1072081),(360452,1072081),(622596,1072081),(425988,1137617),(688132,1137617),(819204,1270929),(458756,1137681),(720900,1137681),(851972,1270929),(917508,1270929)]⟩
]

private def rows21 : Array Advice := #[
  ⟨13,[1284465757325,1306924253325,1341283991693,1387443260557,1411177873549,1445537611917,1731142356109],[(49168,1010),(81936,1012),(147472,1014),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1284300521839,1306748436847,1341108175215,1387379736943,1410901393775,1445261132143,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1284300522863,1306748437871,1341108176239,1387379737967,1410901394799,1445261133167,1698059783535,1730977121647,1766779260271],[]⟩,
  ⟨13,[1284499311757,1306924253325,1341283991693,1376851689613,1421802998925,1445571166349,1731175910541],[(49168,1018),(81936,1020),(147472,1022),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1284300521839,1306748436847,1341108175215,1376541655407,1421739475311,1445261132143,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1284300522863,1306748437871,1341108176239,1376541656431,1421739476335,1445261133167,1698059783535,1730977121647,1766779260271],[]⟩,
  ⟨13,[1284532866189,1306924253325,1341283991693,1376885244045,1411244982413,1456162737293,1731209464973],[(49168,1026),(81936,1028),(147472,1030),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1284300521839,1306748436847,1341108175215,1376541655407,1410901393775,1456099213679,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1284300522863,1306748437871,1341108176239,1376541656431,1410901394799,1456099214703,1698059783535,1730977121647,1766779260271],[]⟩,
  ⟨13,[1272598069389,1318825495693,1341317546125,1387476814989,1411177873549,1445537611917,1731142356109],[(49168,1034),(81936,1036),(147472,1038),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1272388698479,1318660260207,1341108175215,1387379736943,1410901393775,1445261132143,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1272388699503,1318660261231,1341108176239,1387379737967,1410901394799,1445261133167,1698059783535,1730977121647,1766779260271],[]⟩,
  ⟨13,[1272598069389,1318859050125,1341317546125,1376851689613,1421836553357,1445571166349,1731175910541],[(49168,1042),(81936,1044),(147472,1046),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1272388698479,1318660260207,1341108175215,1376541655407,1421739475311,1445261132143,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1272388699503,1318660261231,1341108176239,1376541656431,1421739476335,1445261133167,1698059783535,1730977121647,1766779260271],[]⟩,
  ⟨13,[1272598069389,1318892604557,1341317546125,1376885244045,1411244982413,1456196291725,1731209464973],[(49168,1050),(81936,1052),(147472,1054),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1272388698479,1318660260207,1341108175215,1376541655407,1410901393775,1456099213679,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1272388699503,1318660261231,1341108176239,1376541656431,1410901394799,1456099214703,1698059783535,1730977121647,1766779260271],[]⟩
]

private def rows22 : Array Advice := #[
  ⟨13,[1272631623821,1306991362189,1353185234061,1387510369421,1411177873549,1445537611917,1731142356109],[(49168,1058),(81936,1060),(147472,1062),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1272388698479,1306748436847,1353019998575,1387379736943,1410901393775,1445261132143,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1272388699503,1306748437871,1353019999599,1387379737967,1410901394799,1445261133167,1698059783535,1730977121647,1766779260271],[]⟩,
  ⟨13,[1272631623821,1306991362189,1353218788493,1376851689613,1421870107789,1445571166349,1731175910541],[(49168,1066),(81936,1068),(147472,1070),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1272388698479,1306748436847,1353019998575,1376541655407,1421739475311,1445261132143,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1272388699503,1306748437871,1353019999599,1376541656431,1421739476335,1445261133167,1698059783535,1730977121647,1766779260271],[]⟩,
  ⟨13,[1272631623821,1306991362189,1353252342925,1376885244045,1411244982413,1456229846157,1731209464973],[(49168,1074),(81936,1076),(147472,1078),(98320,1072091),(163856,1137627),(196624,1137691),(114704,1072091),(180240,1137627),(213008,1137691),(229392,1072091)]⟩,
  ⟨15,[463279,1272387353007,1306747091375,1341106829743,1376540309935,1410900048303,1445259786671,1661179410863,1695539149231,1730972629423],[]⟩,
  ⟨15,[1272388698479,1306748436847,1353019998575,1376541655407,1410901393775,1456099213679,1663700045167,1730977120623,1766779260271],[]⟩,
  ⟨15,[1272388699503,1306748437871,1353019999599,1376541656431,1410901394799,1456099214703,1698059783535,1730977121647,1766779260271],[]⟩,
  ⟨12,[175212,1376538242156,1410897980524,1445257718892,430188,462956,502892,535660],[(8,1082),(72,1084),(136,1092),(200,461209)]⟩,
  ⟨6,[1376540529702,1410900268070,1445260006438,1550486705190,1584846443558],[(32930,461133),(65698,461133),(131234,461133),(262306,461133),(524450,461133),(98338,1005901),(163874,1005901),(294946,1005901),(557090,1005901),(196642,1071437),(327714,1071437),(589858,1071437),(393250,3393233881421),(655394,3393233881421),(786466,3461953358157),(98434,3253647444429),(163970,3253647444429),(295042,3253647444429),(557186,3253647444429),(196738,3322366921165),(327810,3322366921165),(589954,3322366921165),(393346,3393248889293),(655490,3393248889293),(786562,3461968366029),(229378,1072077),(360450,1072077),(622594,1072077),(425986,1205325),(688130,1270861),(819202,1270925),(458754,1205325),(720898,1270861),(851970,1270925),(917506,1205325)]⟩,
  ⟨13,[1272598069389,1306923204749,1341317546125,1626887687309,1661247425677,1696714460301,1731074198669],[(784,594459),(1296,659995),(16656,1086),(1552,660059),(16912,1088),(17424,1090),(1808,594459),(17168,594459),(17680,659995),(17936,660059)]⟩,
  ⟨8,[463272,1272387353000,1306747091368,1341106829736,1410900048296,1445259786664,1626819672488,1661179410856,1696612891048,1730972629416],[]⟩,
  ⟨8,[1283226772552,1318660252744,1341108167752,1423181971528,1626824156232,1661183894600,1696617374792,1730977113160,1766779355208],[]⟩,
  ⟨8,[1283226773576,1318660253768,1341108168776,1457541709896,1626824157256,1661183895624,1696617375816,1730977114184,1766779355208],[]⟩,
  ⟨13,[1272631623821,1306991362189,1341282943117,1626887687309,1661247425677,1696748014733,1731107753101],[(784,594459),(1296,659995),(16656,1094),(1552,660059),(16912,1096),(17424,1098),(1808,594459),(17168,594459),(17680,659995),(17936,660059)]⟩,
  ⟨8,[463272,1272387353000,1306747091368,1341106829736,1410900048296,1445259786664,1626819672488,1661179410856,1696612891048,1730972629416],[]⟩,
  ⟨8,[1283226772552,1306748429384,1353019991112,1423181971528,1626824156232,1661183894600,1696617374792,1730977113160,1766779355208],[]⟩,
  ⟨8,[1283226773576,1306748430408,1353019992136,1457541709896,1626824157256,1661183895624,1696617375816,1730977114184,1766779355208],[]⟩,
  ⟨12,[207980,1376538274924,1410898013292,1445257751660,430188,462956,502892,535660],[(8,1102),(40,1104),(136,1112),(168,461145)]⟩,
  ⟨5,[1376540530725,1410900269093,1445260007461,1550486706213,1584846444581],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,1005963),(163906,1005963),(294978,1005963),(557122,1005963),(196674,1071499),(327746,1071499),(589890,1071499),(393282,3393233881483),(655426,3393233881483),(786498,3461953358219),(98434,3253647444427),(163970,3253647444427),(295042,3253647444427),(557186,3253647444427),(196738,3322366921163),(327810,3322366921163),(589954,3322366921163),(393346,3393248954827),(655490,3393248954827),(786562,3461968431563),(229378,1072075),(360450,1072075),(622594,1072075),(425986,1205323),(688130,1270859),(819202,1270923),(458754,1205323),(720898,1270859),(851970,1270923),(917506,1205323)]⟩
]

private def rows23 : Array Advice := #[
  ⟨13,[1272597020813,1306924253325,1341283991693,1626921241741,1661280980109,1696680905869,1731040644237],[(784,594459),(1296,659995),(16656,1106),(1552,660059),(16912,1108),(17424,1110),(1808,594459),(17168,594459),(17680,659995),(17936,660059)]⟩,
  ⟨8,[463272,1272387353000,1306747091368,1341106829736,1410900048296,1445259786664,1626819672488,1661179410856,1696612891048,1730972629416],[]⟩,
  ⟨8,[1284300514376,1317586510920,1341108167752,1423181971528,1626824156232,1661183894600,1696617374792,1730977113160,1766779355208],[]⟩,
  ⟨8,[1284300515400,1317586511944,1341108168776,1457541709896,1626824157256,1661183895624,1696617375816,1730977114184,1766779355208],[]⟩,
  ⟨13,[1272631623821,1306991362189,1341316497549,1626921241741,1661280980109,1696748014733,1731107753101],[(784,594459),(1296,659995),(16656,1114),(1552,660059),(16912,1116),(17424,1118),(1808,594459),(17168,594459),(17680,659995),(17936,660059)]⟩,
  ⟨8,[463272,1272387353000,1306747091368,1341106829736,1410900048296,1445259786664,1626819672488,1661179410856,1696612891048,1730972629416],[]⟩,
  ⟨8,[1272388691016,1317586510920,1353019991112,1423181971528,1626824156232,1661183894600,1696617374792,1730977113160,1766779355208],[]⟩,
  ⟨8,[1272388692040,1317586511944,1353019992136,1457541709896,1626824157256,1661183895624,1696617375816,1730977114184,1766779355208],[]⟩,
  ⟨12,[240748,1376538307692,1410898046060,1445257784428,430188,462956,502892,535660],[(8,1122),(40,1124),(72,1132),(104,395609)]⟩,
  ⟨5,[1376540531749,1410900270117,1445260008485,1550486707237,1584846445605],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3253647444363),(163906,3253647444363),(294978,3253647444363),(557122,3253647444363),(196674,3322366921099),(327746,3322366921099),(589890,3322366921099),(393282,3393249020299),(655426,3393249020299),(786498,3461968497035),(98434,1006027),(163970,1006027),(295042,1006027),(557186,1006027),(196738,1071563),(327810,1071563),(589954,1071563),(393346,3393233881547),(655490,3393233881547),(786562,3461953358283),(229378,1072075),(360450,1072075),(622594,1072075),(425986,1205323),(688130,1270859),(819202,1270923),(458754,1205323),(720898,1270859),(851970,1270923),(917506,1205323)]⟩,
  ⟨13,[1272630575245,1306924253325,1341283991693,1626954796173,1661314534541,1696680905869,1731040644237],[(784,594459),(1296,659995),(16656,1126),(1552,660059),(16912,1128),(17424,1130),(1808,594459),(17168,594459),(17680,659995),(17936,660059)]⟩,
  ⟨8,[463272,1272387353000,1306747091368,1341106829736,1410900048296,1445259786664,1626819672488,1661179410856,1696612891048,1730972629416],[]⟩,
  ⟨8,[1284300514376,1306748429384,1351946249288,1423181971528,1626824156232,1661183894600,1696617374792,1730977113160,1766779355208],[]⟩,
  ⟨8,[1284300515400,1306748430408,1351946250312,1457541709896,1626824157256,1661183895624,1696617375816,1730977114184,1766779355208],[]⟩,
  ⟨13,[1272598069389,1306990313613,1341317546125,1626954796173,1661314534541,1696714460301,1731074198669],[(784,594459),(1296,659995),(16656,1134),(1552,660059),(16912,1136),(17424,1138),(1808,594459),(17168,594459),(17680,659995),(17936,660059)]⟩,
  ⟨8,[463272,1272387353000,1306747091368,1341106829736,1410900048296,1445259786664,1626819672488,1661179410856,1696612891048,1730972629416],[]⟩,
  ⟨8,[1272388691016,1318660252744,1351946249288,1423181971528,1626824156232,1661183894600,1696617374792,1730977113160,1766779355208],[]⟩,
  ⟨8,[1272388692040,1318660253768,1351946250312,1457541709896,1626824157256,1661183895624,1696617375816,1730977114184,1766779355208],[]⟩,
  ⟨12,[1272386432108,1306746170476,1341105908844,273516,430188,462956,502892,535660],[(8,1142),(520,1144),(1032,1152),(1544,660057)]⟩,
  ⟨9,[1272387575881,1306747314249,1341107052617,1550486708297,1584846446665],[(34052,659987),(66820,659987),(132356,659987),(263428,659987),(525572,659987),(98564,1006099),(164100,1006099),(295172,1006099),(557316,1006099),(196868,1071635),(327940,1071635),(590084,1071635),(393476,3393233883667),(655620,3393233883667),(786692,3461953360403),(99332,3253647446675),(164868,3253647446675),(295940,3253647446675),(558084,3253647446675),(197636,3322366923411),(328708,3322366923411),(590852,3322366923411),(394244,3393249088147),(656388,3393249088147),(787460,3461968564883),(229380,1072083),(360452,1072083),(622596,1072083),(425988,1205331),(688132,1270867),(819204,1270931),(458756,1205331),(720900,1270867),(851972,1270931),(917508,1205331)]⟩,
  ⟨13,[1376851689613,1411176824973,1445571166349,1626989399181,1661349137549,1696816172173,1731175910541],[(112,395611),(176,461147),(16432,1146),(208,461211),(16464,1148),(16528,1150),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306747091365,1341106829733,1376540309925,1410900048293,1445259786661,1626819672485,1661179410853,1696612891045,1730972629413],[]⟩,
  ⟨5,[1320102756389,1386305984549,1421739464741,1445261121573,1626824153125,1661183891493,1696617371685,1730977110053,1766779355173],[]⟩,
  ⟨5,[1354462494757,1386305985573,1421739465765,1445261122597,1626824154149,1661183892517,1696617372709,1730977111077,1766779355173],[]⟩
]

private def rows24 : Array Advice := #[
  ⟨13,[1376885244045,1411244982413,1445536563341,1626989399181,1661349137549,1696849726605,1731209464973],[(112,395611),(176,461147),(16432,1154),(208,461211),(16464,1156),(16528,1158),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306747091365,1341106829733,1376540309925,1410900048293,1445259786661,1626819672485,1661179410853,1696612891045,1730972629413],[]⟩,
  ⟨5,[1320102756389,1386305984549,1410901383205,1456099203109,1626824153125,1661183891493,1696617371685,1730977110053,1766779355173],[]⟩,
  ⟨5,[1354462494757,1386305985573,1410901384229,1456099204133,1626824154149,1661183892517,1696617372709,1730977111077,1766779355173],[]⟩,
  ⟨12,[1272386464876,1306746203244,1341105941612,306284,430188,462956,502892,535660],[(8,1162),(264,1164),(1032,1172),(1288,659993)]⟩,
  ⟨8,[1272387576904,1306747315272,1341107053640,1550486709320,1584846447688],[(34308,660049),(67076,660049),(132612,660049),(263684,660049),(525828,660049),(98820,1006161),(164356,1006161),(295428,1006161),(557572,1006161),(197124,1071697),(328196,1071697),(590340,1071697),(393732,3393233883729),(655876,3393233883729),(786948,3461953360465),(99332,3253647446673),(164868,3253647446673),(295940,3253647446673),(558084,3253647446673),(197636,3322366923409),(328708,3322366923409),(590852,3322366923409),(394244,3393249153681),(656388,3393249153681),(787460,3461968630417),(229380,1072081),(360452,1072081),(622596,1072081),(425988,1205329),(688132,1270865),(819204,1270929),(458756,1205329),(720900,1270865),(851972,1270929),(917508,1205329)]⟩,
  ⟨13,[1376850641037,1411177873549,1445537611917,1627022953613,1661382691981,1696782617741,1731142356109],[(112,395611),(176,461147),(16432,1166),(208,461211),(16464,1168),(16528,1170),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306747091365,1341106829733,1376540309925,1410900048293,1445259786661,1626819672485,1661179410853,1696612891045,1730972629413],[]⟩,
  ⟨5,[1320102756389,1387379726373,1420665722917,1445261121573,1626824153125,1661183891493,1696617371685,1730977110053,1766779355173],[]⟩,
  ⟨5,[1354462494757,1387379727397,1420665723941,1445261122597,1626824154149,1661183892517,1696617372709,1730977111077,1766779355173],[]⟩,
  ⟨13,[1376885244045,1411244982413,1445570117773,1627022953613,1661382691981,1696849726605,1731209464973],[(112,395611),(176,461147),(16432,1174),(208,461211),(16464,1176),(16528,1178),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306747091365,1341106829733,1376540309925,1410900048293,1445259786661,1626819672485,1661179410853,1696612891045,1730972629413],[]⟩,
  ⟨5,[1320102756389,1376541644837,1420665722917,1456099203109,1626824153125,1661183891493,1696617371685,1730977110053,1766779355173],[]⟩,
  ⟨5,[1354462494757,1376541645861,1420665723941,1456099204133,1626824154149,1661183892517,1696617372709,1730977111077,1766779355173],[]⟩,
  ⟨12,[1272386497644,1306746236012,1341105974380,339052,430188,462956,502892,535660],[(8,1182),(264,1184),(520,1192),(776,594457)]⟩,
  ⟨8,[1272387577928,1306747316296,1341107054664,1550486710344,1584846448712],[(34308,660049),(67076,660049),(132612,660049),(263684,660049),(525828,660049),(98820,3253647446609),(164356,3253647446609),(295428,3253647446609),(557572,3253647446609),(197124,3322366923345),(328196,3322366923345),(590340,3322366923345),(393732,3393249219153),(655876,3393249219153),(786948,3461968695889),(99332,1006225),(164868,1006225),(295940,1006225),(558084,1006225),(197636,1071761),(328708,1071761),(590852,1071761),(394244,3393233883793),(656388,3393233883793),(787460,3461953360529),(229380,1072081),(360452,1072081),(622596,1072081),(425988,1205329),(688132,1270865),(819204,1270929),(458756,1205329),(720900,1270865),(851972,1270929),(917508,1205329)]⟩,
  ⟨13,[1376884195469,1411177873549,1445537611917,1627056508045,1661416246413,1696782617741,1731142356109],[(112,395611),(176,461147),(16432,1186),(208,461211),(16464,1188),(16528,1190),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306747091365,1341106829733,1376540309925,1410900048293,1445259786661,1626819672485,1661179410853,1696612891045,1730972629413],[]⟩,
  ⟨5,[1320102756389,1387379726373,1410901383205,1455025461285,1626824153125,1661183891493,1696617371685,1730977110053,1766779355173],[]⟩,
  ⟨5,[1354462494757,1387379727397,1410901384229,1455025462309,1626824154149,1661183892517,1696617372709,1730977111077,1766779355173],[]⟩,
  ⟨13,[1376851689613,1411243933837,1445571166349,1627056508045,1661416246413,1696816172173,1731175910541],[(112,395611),(176,461147),(16432,1194),(208,461211),(16464,1196),(16528,1198),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306747091365,1341106829733,1376540309925,1410900048293,1445259786661,1626819672485,1661179410853,1696612891045,1730972629413],[]⟩,
  ⟨5,[1320102756389,1376541644837,1421739464741,1455025461285,1626824153125,1661183891493,1696617371685,1730977110053,1766779355173],[]⟩,
  ⟨5,[1354462494757,1376541645861,1421739465765,1455025462309,1626824154149,1661183892517,1696617372709,1730977111077,1766779355173],[]⟩
]

private def rows25 : Array Advice := #[
  ⟨15,[1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655],[(2048,1202),(10240,1204),(18432,1206),(67584,1208),(26624,926559),(75776,3322968810335),(83968,3322968810399),(92160,926559)]⟩,
  ⟨16,[396656,572784,605552,638320,1272388366704,1306748105072,1341107843440,1376541323632,1410901062000,1445260800368],[]⟩,
  ⟨12,[441708,462956,535660,572780,605548,1272388697452,1306748435820,1341108174188,1376541654380,1410901392748,1445261131116],[]⟩,
  ⟨12,[430188,474476,535660,572780,605548,1272388730220,1306748468588,1341108206956,1376541687148,1410901425516,1445261163884],[]⟩,
  ⟨16,[404976,572784,605552,1272387612144,1306747350512,1341107088880,1376540569072,1410900307440,1445260045808,1550486744560,1584846482928],[]⟩,
  ⟨12,[175212,1306746170476,1341105908844,273516,1410897980524,1445257718892,430188,462956,502892],[(8,1212)]⟩,
  ⟨13,[1283392015501,1306923204749,1341282943117,1386369518733,1411176824973,1445536563341,1626989399181],[(81936,1214),(147472,1216),(278544,1218),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩,
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1283226781072,1306748437904,1341108176272,1386305996176,1410901394832,1445261133200,1626824164752,1698059783568,1766779260304],[]⟩,
  ⟨16,[1283226782096,1306748438928,1341108177296,1386305997200,1410901395856,1445261134224,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨12,[175212,1306746203244,1341105941612,1376538242156,306284,1445257718892,430188,462956,502892],[(8,1222)]⟩,
  ⟨13,[1283425569933,1306923204749,1341282943117,1376850641037,1420729257101,1445570117773,1627022953613],[(81936,1224),(147472,1226),(278544,1228),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩,
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1283226781072,1306748437904,1341108176272,1376541656464,1420665734544,1445261133200,1626824164752,1698059783568,1766779260304],[]⟩,
  ⟨16,[1283226782096,1306748438928,1341108177296,1376541657488,1420665735568,1445261134224,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨12,[175212,1306746236012,1341105974380,1376538242156,1410897980524,339052,430188,462956,502892],[(8,1232)]⟩,
  ⟨13,[1283459124365,1306923204749,1341282943117,1376884195469,1411243933837,1455088995469,1627056508045],[(81936,1234),(147472,1236),(278544,1238),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩,
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1283226781072,1306748437904,1341108176272,1376541656464,1410901394832,1455025472912,1626824164752,1698059783568,1766779260304],[]⟩,
  ⟨16,[1283226782096,1306748438928,1341108177296,1376541657488,1410901395856,1455025473936,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨15,[1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583895407,1584943633775],[(2048,1242)]⟩,
  ⟨6,[1283527409702,1376540529702,1410900268070,1445260006438,1550596805670,1584956544038,1665745944614,1700105682982,1734465421350],[(4226,3047489014221)]⟩,
  ⟨12,[1272386432108,207980,1341105908844,273516,1410898013292,1445257751660,430188,462956,502892],[(8,1246)]⟩,
  ⟨13,[1272597020813,1317751753869,1341316497549,1386403073165,1411176824973,1445536563341,1626989399181],[(81936,1248),(147472,1250),(278544,1252),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩
]

private def rows26 : Array Advice := #[
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1272388699536,1317586519440,1341108176272,1386305996176,1410901394832,1445261133200,1626824164752,1698059783568,1766779260304],[]⟩,
  ⟨16,[1272388700560,1317586520464,1341108177296,1386305997200,1410901395856,1445261134224,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨12,[1272386464876,207980,1341105941612,1376538274924,306284,1445257751660,430188,462956,502892],[(8,1256)]⟩,
  ⟨13,[1272597020813,1317785308301,1341316497549,1376850641037,1420762811533,1445570117773,1627022953613],[(81936,1258),(147472,1260),(278544,1262),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩,
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1272388699536,1317586519440,1341108176272,1376541656464,1420665734544,1445261133200,1626824164752,1698059783568,1766779260304],[]⟩,
  ⟨16,[1272388700560,1317586520464,1341108177296,1376541657488,1420665735568,1445261134224,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨12,[1272386497644,207980,1341105974380,1376538274924,1410898013292,339052,430188,462956,502892],[(8,1266)]⟩,
  ⟨13,[1272597020813,1317818862733,1341316497549,1376884195469,1411243933837,1455122549901,1627056508045],[(81936,1268),(147472,1270),(278544,1272),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩,
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1272388699536,1317586519440,1341108176272,1376541656464,1410901394832,1455025472912,1626824164752,1698059783568,1766779260304],[]⟩,
  ⟨16,[1272388700560,1317586520464,1341108177296,1376541657488,1410901395856,1455025473936,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨15,[1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583896431,1584943634799],[(2048,1276)]⟩,
  ⟨5,[1317887148069,1376540530725,1410900269093,1445260007461,1550596806693,1584956545061,1665745944613,1700105682981,1734465421349],[(4226,3047489014219)]⟩,
  ⟨12,[1272386432108,1306746170476,240748,273516,1410898046060,1445257784428,430188,462956,502892],[(8,1280)]⟩,
  ⟨13,[1272630575245,1306990313613,1352111492237,1386436627597,1411176824973,1445536563341,1626989399181],[(81936,1282),(147472,1284),(278544,1286),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩,
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1272388699536,1306748437904,1351946257808,1386305996176,1410901394832,1445261133200,1626824164752,1698059783568,1766779260304],[]⟩,
  ⟨16,[1272388700560,1306748438928,1351946258832,1386305997200,1410901395856,1445261134224,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨12,[1272386464876,1306746203244,240748,1376538307692,306284,1445257784428,430188,462956,502892],[(8,1290)]⟩,
  ⟨13,[1272630575245,1306990313613,1352145046669,1376850641037,1420796365965,1445570117773,1627022953613],[(81936,1292),(147472,1294),(278544,1296),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩,
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1272388699536,1306748437904,1351946257808,1376541656464,1420665734544,1445261133200,1626824164752,1698059783568,1766779260304],[]⟩
]

private def rows27 : Array Advice := #[
  ⟨16,[1272388700560,1306748438928,1351946258832,1376541657488,1420665735568,1445261134224,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨12,[1272386497644,1306746236012,240748,1376538307692,1410898046060,339052,430188,462956,502892],[(8,1300)]⟩,
  ⟨13,[1272630575245,1306990313613,1352178601101,1376884195469,1411243933837,1455156104333,1627056508045],[(81936,1302),(147472,1304),(278544,1306),(196624,1139739),(327696,1205275),(393232,1205339),(213008,1139739),(344080,1205275),(409616,1205339),(458768,1139739)]⟩,
  ⟨16,[463280,1272387353008,1306747091376,1341106829744,1376540309936,1410900048304,1445259786672,1626819672496,1696612891056,1730972629424],[]⟩,
  ⟨16,[1272388699536,1306748437904,1351946257808,1376541656464,1410901394832,1455025472912,1626824164752,1698059783568,1766779260304],[]⟩,
  ⟨16,[1272388700560,1306748438928,1351946258832,1376541657488,1410901395856,1455025473936,1626824165776,1732419521936,1766779260304],[]⟩,
  ⟨15,[1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583897455,1584943635823],[(2048,1310)]⟩,
  ⟨5,[1352246886437,1376540531749,1410900270117,1445260008485,1550596807717,1584956546085,1665745944613,1700105682981,1734465421349],[(4162,3047489014155)]⟩,
  ⟨15,[1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583931247,1584943669615],[(2048,1314)]⟩,
  ⟨9,[1272387575881,1306747314249,1341107052617,1386606624841,1550596808777,1584956547145,1665745944649,1700105683017,1734465421385],[(5124,3047489016467)]⟩,
  ⟨15,[1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583932271,1584943670639],[(2048,1318)]⟩,
  ⟨8,[1272387576904,1306747315272,1341107053640,1420966363208,1550596809800,1584956548168,1665745944648,1700105683016,1734465421384],[(5124,3047489016465)]⟩,
  ⟨15,[1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583933295,1584943671663],[(2048,1322)]⟩,
  ⟨8,[1272387577928,1306747316296,1341107054664,1455326101576,1550596810824,1584956549192,1665745944648,1700105683016,1734465421384],[(4612,3047489016401)]⟩,
  ⟨5,[1306748105061,1341107843429,1376541323621,1410901061989,1445260800357,396645,1550583931237,1584943669605],[(2050,1326)]⟩,
  ⟨6,[1376540529702,1410900268070,1445260006438,1515427266598,1550596805670,1584956544038,496678,529446],[(2,1328),(130,1330)]⟩,
  ⟨7,[496679,529447,563239,596007,628775,1376540529703,1410900268071,1445260006439,1515427266599],[]⟩,
  ⟨7,[496679,529447,563239,596007,1386305553607,1411176891591,1445536629959,1523744507079,1550595556551,1584955294919],[]⟩,
  ⟨5,[1306748105061,1341107843429,1376541323621,1410901061989,1445260800357,396645,1550583932261,1584943670629],[(2050,1334)]⟩,
  ⟨6,[1376540529702,1410900268070,1445260006438,1515428315174,1550596805670,1584956544038,496678,529446],[(2,1336),(130,1338)]⟩,
  ⟨7,[496679,529447,563239,596007,628775,1376540529703,1410900268071,1445260006439,1515428315175],[]⟩,
  ⟨7,[496679,529447,563239,596007,1376850707655,1420665291975,1445570184391,1523744507079,1550595556551,1584955294919],[]⟩,
  ⟨5,[1306748105061,1341107843429,1376541323621,1410901061989,1445260800357,396645,1550583933285,1584943671653],[(2050,1342)]⟩,
  ⟨6,[1376540529702,1410900268070,1445260006438,1515429363750,1550596805670,1584956544038,496678,529446],[(2,1344),(130,1346)]⟩
]

private def rows28 : Array Advice := #[
  ⟨7,[496679,529447,563239,596007,628775,1376540529703,1410900268071,1445260006439,1515429363751],[]⟩,
  ⟨7,[496679,529447,563239,596007,1376884262087,1411244000455,1455025030343,1523744507079,1550595556551,1584955294919],[]⟩,
  ⟨5,[1317887148069,1376540530725,1410900269093,1445260007461,1515427266597,1550596806693,1584956545061],[(2,1350),(130,1352)]⟩,
  ⟨7,[496679,529447,562215,1317887148071,1376540530727,1410900269095,1445260007463,1515427266599,1550596806695,1584956545063],[]⟩,
  ⟨6,[234534,1376541323622,1410901061990,1445260800358,396646,1550583931238,1584943669606,496678,529446],[(2050,1354)]⟩,
  ⟨7,[496679,529447,563239,596007,1386305553575,1411176924327,1445536662695,1523744507047,1550595589287,1584955327655],[]⟩,
  ⟨5,[1317887148069,1376540530725,1410900269093,1445260007461,1515428315173,1550596806693,1584956545061],[(2,1358),(130,1360)]⟩,
  ⟨7,[496679,529447,562215,1317887148071,1376540530727,1410900269095,1445260007463,1515428315175,1550596806695,1584956545063],[]⟩,
  ⟨6,[234534,1376541323622,1410901061990,1445260800358,396646,1550583932262,1584943670630,496678,529446],[(2050,1362)]⟩,
  ⟨7,[496679,529447,563239,596007,1376850740391,1420665291943,1445570217127,1523744507047,1550595589287,1584955327655],[]⟩,
  ⟨5,[1317887148069,1376540530725,1410900269093,1445260007461,1515429363749,1550596806693,1584956545061],[(2,1366),(130,1368)]⟩,
  ⟨7,[496679,529447,562215,1317887148071,1376540530727,1410900269095,1445260007463,1515429363751,1550596806695,1584956545063],[]⟩,
  ⟨6,[234534,1376541323622,1410901061990,1445260800358,396646,1550583933286,1584943671654,496678,529446],[(2050,1370)]⟩,
  ⟨7,[496679,529447,563239,596007,1376884294823,1411244033191,1455025030311,1523744507047,1550595589287,1584955327655],[]⟩,
  ⟨5,[1352246886437,1376540531749,1410900270117,1445260008485,1515427266597,1550596807717,1584956546085],[(2,1374),(66,1376)]⟩,
  ⟨6,[496678,529446,562214,1352246886438,1376540531750,1410900270118,1445260008486,1515427266598,1550596807718,1584956546086],[]⟩,
  ⟨6,[230566,1386305553574,1411176957094,1445536695462,1523744507046,1550595622054,1584955360422,496678,529446],[(34,1378)]⟩,
  ⟨7,[396647,496679,529447,563239,596007,1376541323623,1410901061991,1445260800359,1550583931239,1584943669607],[]⟩,
  ⟨5,[1352246886437,1376540531749,1410900270117,1445260008485,1515428315173,1550596807717,1584956546085],[(2,1382),(66,1384)]⟩,
  ⟨6,[496678,529446,562214,1352246886438,1376540531750,1410900270118,1445260008486,1515428315174,1550596807718,1584956546086],[]⟩,
  ⟨6,[230566,1376850773158,1420665291942,1445570249894,1523744507046,1550595622054,1584955360422,496678,529446],[(34,1386)]⟩,
  ⟨7,[396647,496679,529447,563239,596007,1376541323623,1410901061991,1445260800359,1550583932263,1584943670631],[]⟩,
  ⟨5,[1352246886437,1376540531749,1410900270117,1445260008485,1515429363749,1550596807717,1584956546085],[(2,1390),(66,1392)]⟩,
  ⟨6,[496678,529446,562214,1352246886438,1376540531750,1410900270118,1445260008486,1515429363750,1550596807718,1584956546086],[]⟩
]

private def rows29 : Array Advice := #[
  ⟨6,[230566,1376884327590,1411244065958,1455025030310,1523744507046,1550595622054,1584955360422,496678,529446],[(34,1394)]⟩,
  ⟨7,[396647,496679,529447,563239,596007,1376541323623,1410901061991,1445260800359,1550583933287,1584943671655],[]⟩,
  ⟨4,[100356,164868,197636,230404,264196,296964],[(1,1398)]⟩,
  ⟨3,[164867,197635,230403,264195,296963,331779,364547,397315],[(5,1400)]⟩,
  ⟨8,[429128,461896],[(4,1402),(36,1488),(68,1508),(132,1528),(516,1548),(1028,1558),(2052,1578),(4100,1598),(100,395601),(164,461137),(548,1618),(1060,1622),(2084,1632),(4132,1642),(196,461201),(580,1652),(1092,1656),(2116,1666),(4164,1676),(644,1686),(1156,1690),(2180,1700),(4228,1710),(1540,1720),(2564,1724),(4612,1728),(3076,729745),(5124,795281),(6148,795345),(228,395601),(612,395601),(1124,395601),(2148,395601),(4196,395601),(676,461137),(1188,461137),(2212,461137),(4260,461137),(1572,1732),(2596,1740),(4644,1748),(3108,729745),(5156,795281),(6180,795345),(708,461201),(1220,461201),(2244,461201),(4292,461201),(1604,1756),(2628,1764),(4676,1772),(3140,729745),(5188,795281),(6212,795345),(1668,1780),(2692,1788),(4740,1796),(3204,729745),(5252,795281),(6276,795345),(3588,729745),(5636,795281),(6660,795345),(7172,729745)]⟩,
  ⟨9,[429129,461897,499785,532553,565321],[(36,1404),(68,1406),(132,1408),(1028,1410),(2052,1412),(4100,1414),(100,395603),(164,461139),(1060,1416),(2084,1424),(4132,1432),(196,461203),(1092,1440),(2116,1448),(4164,1456),(1156,1464),(2180,1472),(4228,1480),(3076,729747),(5124,795283),(6148,795347),(228,395603),(1124,395603),(2148,395603),(4196,395603),(1188,461139),(2212,461139),(4260,461139),(3108,729747),(5156,795283),(6180,795347),(1220,461203),(2244,461203),(4292,461203),(3140,729747),(5188,795283),(6212,795347),(3204,729747),(5252,795283),(6276,795347),(7172,729747)]⟩,
  ⟨6,[1447406375974,1481766114342,1516125852710,1549411849254,1583771587622],[(32930,461133),(65698,461133),(131234,461133),(262306,461133),(524450,461133),(98338,3247135787341),(163874,3247135787341),(294946,3247135787341),(557090,3247135787341),(196642,3315855264077),(327714,3315855264077),(589858,3315855264077),(393250,3384574740813),(655394,3384574740813),(786466,1198413),(98434,3247148698061),(163970,3247148698061),(295042,3247148698061),(557186,3247148698061),(196738,3315868174797),(327810,3315868174797),(589954,3315868174797),(393346,3384587651533),(655490,3384587651533),(786562,3455441701325),(229378,1065933),(360450,1065933),(622594,1065933),(425986,1131469),(688130,1131469),(819202,1264781),(458754,1131533),(720898,1131533),(851970,1264781),(917506,1264781)]⟩,
  ⟨5,[1447406376997,1481766115365,1516125853733,1549411850277,1583771588645],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3247135787403),(163906,3247135787403),(294978,3247135787403),(557122,3247135787403),(196674,3315855264139),(327746,3315855264139),(589890,3315855264139),(393282,3384574740875),(655426,3384574740875),(786498,1198475),(98434,3247148763595),(163970,3247148763595),(295042,3247148763595),(557186,3247148763595),(196738,3315868240331),(327810,3315868240331),(589954,3315868240331),(393346,3384587717067),(655490,3384587717067),(786562,3455441701323),(229378,1065931),(360450,1065931),(622594,1065931),(425986,1131467),(688130,1131467),(819202,1264779),(458754,1131531),(720898,1131531),(851970,1264779),(917506,1264779)]⟩,
  ⟨5,[1447406378021,1481766116389,1516125854757,1549411851301,1583771589669],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3247148829067),(163906,3247148829067),(294978,3247148829067),(557122,3247148829067),(196674,3315868305803),(327746,3315868305803),(589890,3315868305803),(393282,3384587782539),(655426,3384587782539),(786498,3455441701259),(98434,3247135787467),(163970,3247135787467),(295042,3247135787467),(557186,3247135787467),(196738,3315855264203),(327810,3315855264203),(589954,3315855264203),(393346,3384574740939),(655490,3384574740939),(786562,1198539),(229378,1065931),(360450,1065931),(622594,1065931),(425986,1131467),(688130,1131467),(819202,1264779),(458754,1131531),(720898,1131531),(851970,1264779),(917506,1264779)]⟩,
  ⟨11,[1272386463883,1306746202251,1341105940619,1549411854475,1583771592843],[(37904,795287),(70672,795287),(136208,795287),(267280,795287),(529424,795287),(99344,3247135793815),(164880,3247135793815),(295952,3247135793815),(558096,3247135793815),(197648,3315855270551),(328720,3315855270551),(590864,3315855270551),(394256,3384574747287),(656400,3384574747287),(787472,1198743),(102416,3247149032215),(167952,3247149032215),(299024,3247149032215),(561168,3247149032215),(200720,3315868508951),(331792,3315868508951),(593936,3315868508951),(397328,3384587985687),(659472,3384587985687),(790544,3455441707799),(229392,1065943),(360464,1065943),(622608,1065943),(426000,1131479),(688144,1131479),(819216,1264791),(458768,1131543),(720912,1131543),(851984,1264791),(917520,1264791)]⟩,
  ⟨10,[1272386464906,1306746203274,1341105941642,1549411855498,1583771593866],[(38928,795349),(71696,795349),(137232,795349),(268304,795349),(530448,795349),(100368,3247135793877),(165904,3247135793877),(296976,3247135793877),(559120,3247135793877),(198672,3315855270613),(329744,3315855270613),(591888,3315855270613),(395280,3384574747349),(657424,3384574747349),(788496,1198805),(102416,3247149097749),(167952,3247149097749),(299024,3247149097749),(561168,3247149097749),(200720,3315868574485),(331792,3315868574485),(593936,3315868574485),(397328,3384588051221),(659472,3384588051221),(790544,3455441707797),(229392,1065941),(360464,1065941),(622608,1065941),(426000,1131477),(688144,1131477),(819216,1264789),(458768,1131541),(720912,1131541),(851984,1264789),(917520,1264789)]⟩,
  ⟨10,[1272386465930,1306746204298,1341105942666,1549411856522,1583771594890],[(38928,795349),(71696,795349),(137232,795349),(268304,795349),(530448,795349),(100368,3247149163221),(165904,3247149163221),(296976,3247149163221),(559120,3247149163221),(198672,3315868639957),(329744,3315868639957),(591888,3315868639957),(395280,3384588116693),(657424,3384588116693),(788496,3455441707733),(102416,3247135793941),(167952,3247135793941),(299024,3247135793941),(561168,3247135793941),(200720,3315855270677),(331792,3315855270677),(593936,3315855270677),(397328,3384574747413),(659472,3384574747413),(790544,1198869),(229392,1065941),(360464,1065941),(622608,1065941),(426000,1131477),(688144,1131477),(819216,1264789),(458768,1131541),(720912,1131541),(851984,1264789),(917520,1264789)]⟩,
  ⟨13,[1281313736813,1306921074797,1341280813165,1452941510765,1482108764269,1516468502637,1727990335597],[(49160,1418),(81928,1420),(147464,1422),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1281044693263,1306747388175,1341107126543,1452843385103,1481767305487,1516127043855,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1281044694287,1306747389199,1341107127567,1452843386127,1481767306511,1516127044879,1698058733839,1727721293071,1766778210575],[]⟩,
  ⟨13,[1281347291245,1306921074797,1341280813165,1447782580333,1487301249133,1516502057069,1728023890029],[(49160,1426),(81928,1428),(147464,1430),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1281044693263,1306747388175,1341107126543,1447407567119,1487203123471,1516127043855,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1281044694287,1306747389199,1341107127567,1447407568143,1487203124495,1516127044879,1698058733839,1727721293071,1766778210575],[]⟩,
  ⟨13,[1281380845677,1306921074797,1341280813165,1447816134765,1482175873133,1521660987501,1728057444461],[(49160,1434),(81928,1436),(147464,1438),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1281044693263,1306747388175,1341107126543,1447407567119,1481767305487,1521562861839,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1281044694287,1306747389199,1341107127567,1447407568143,1481767306511,1521562862863,1698058733839,1727721293071,1766778210575],[]⟩
]

private def rows30 : Array Advice := #[
  ⟨13,[1272594890861,1315673475181,1341314367597,1452975065197,1482108764269,1516468502637,1727990335597],[(49160,1442),(81928,1444),(147464,1446),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1272387649807,1315404431631,1341107126543,1452843385103,1481767305487,1516127043855,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1272387650831,1315404432655,1341107127567,1452843386127,1481767306511,1516127044879,1698058733839,1727721293071,1766778210575],[]⟩,
  ⟨13,[1272594890861,1315707029613,1341314367597,1447782580333,1487334803565,1516502057069,1728023890029],[(49160,1450),(81928,1452),(147464,1454),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1272387649807,1315404431631,1341107126543,1447407567119,1487203123471,1516127043855,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1272387650831,1315404432655,1341107127567,1447407568143,1487203124495,1516127044879,1698058733839,1727721293071,1766778210575],[]⟩,
  ⟨13,[1272594890861,1315740584045,1341314367597,1447816134765,1482175873133,1521694541933,1728057444461],[(49160,1458),(81928,1460),(147464,1462),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1272387649807,1315404431631,1341107126543,1447407567119,1481767305487,1521562861839,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1272387650831,1315404432655,1341107127567,1447407568143,1481767306511,1521562862863,1698058733839,1727721293071,1766778210575],[]⟩,
  ⟨13,[1272628445293,1306988183661,1350033213549,1453008619629,1482108764269,1516468502637,1727990335597],[(49160,1466),(81928,1468),(147464,1470),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1272387649807,1306747388175,1349764169999,1452843385103,1481767305487,1516127043855,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1272387650831,1306747389199,1349764171023,1452843386127,1481767306511,1516127044879,1698058733839,1727721293071,1766778210575],[]⟩,
  ⟨13,[1272628445293,1306988183661,1350066767981,1447782580333,1487368357997,1516502057069,1728023890029],[(49160,1474),(81928,1476),(147464,1478),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1272387649807,1306747388175,1349764169999,1447407567119,1487203123471,1516127043855,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1272387650831,1306747389199,1349764171023,1447407568143,1487203124495,1516127044879,1698058733839,1727721293071,1766778210575],[]⟩,
  ⟨13,[1272628445293,1306988183661,1350100322413,1447816134765,1482175873133,1521728096365,1728057444461],[(49160,1482),(81928,1484),(147464,1486),(98312,1065947),(163848,1131483),(196616,1131547),(114696,1065947),(180232,1131483),(213000,1131547),(229384,1065947)]⟩,
  ⟨15,[462255,1272386271663,1306746010031,1341105748399,1447406188975,1481765927343,1516125665711,1657924598191,1692284336559,1727717816751],[]⟩,
  ⟨15,[1272387649807,1306747388175,1349764169999,1447407567119,1481767305487,1521562861839,1663698995471,1727721292047,1766778210575],[]⟩,
  ⟨15,[1272387650831,1306747389199,1349764171023,1447407568143,1481767306511,1521562862863,1698058733839,1727721293071,1766778210575],[]⟩
]

private def rows31 : Array Advice := #[
  ⟨9,[172105,1447405199433,1481764937801,1516124676169,429129,461897,499785,532553],[(4,1490),(68,1492),(132,1500),(196,461203)]⟩,
  ⟨6,[1447406343206,1481766081574,1516125819942,1549411816486,1583771554854],[(32930,461133),(65698,461133),(131234,461133),(262306,461133),(524450,461133),(98338,999757),(163874,999757),(294946,999757),(557090,999757),(196642,1065293),(327714,1065293),(589858,1065293),(393250,3386722224461),(655394,3386722224461),(786466,3455441701197),(98434,3247135787469),(163970,3247135787469),(295042,3247135787469),(557186,3247135787469),(196738,3315855264205),(327810,3315855264205),(589954,3315855264205),(393346,3386733038029),(655490,3386733038029),(786562,3455452514765),(229378,1065933),(360450,1065933),(622594,1065933),(425986,1199181),(688130,1264717),(819202,1264781),(458754,1199181),(720898,1264717),(851970,1264781),(917506,1199181)]⟩,
  ⟨13,[1272594890861,1306920026221,1341314367597,1623666460781,1658026199149,1693493233773,1727852972141],[(3080,729755),(5128,795291),(17416,1494),(6152,795355),(18440,1496),(20488,1498),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1272386271658,1306746010026,1341105748394,1481765927338,1516125665706,1623564859818,1657924598186,1693358078378,1727717816746],[]⟩,
  ⟨10,[1279970946186,1315404426378,1341107121290,1491900366986,1623568329866,1657928068234,1693361548426,1727721286794,1766778273930],[]⟩,
  ⟨10,[1279970947210,1315404427402,1341107122314,1526260105354,1623568330890,1657928069258,1693361549450,1727721287818,1766778273930],[]⟩,
  ⟨13,[1272628445293,1306988183661,1341279764589,1623666460781,1658026199149,1693526788205,1727886526573],[(3080,729755),(5128,795291),(17416,1502),(6152,795355),(18440,1504),(20488,1506),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1272386271658,1306746010026,1341105748394,1481765927338,1516125665706,1623564859818,1657924598186,1693358078378,1727717816746],[]⟩,
  ⟨10,[1279970946186,1306747382922,1349764164746,1491900366986,1623568329866,1657928068234,1693361548426,1727721286794,1766778273930],[]⟩,
  ⟨10,[1279970947210,1306747383946,1349764165770,1526260105354,1623568330890,1657928069258,1693361549450,1727721287818,1766778273930],[]⟩,
  ⟨9,[204873,1447405232201,1481764970569,1516124708937,429129,461897,499785,532553],[(4,1510),(36,1512),(132,1520),(164,461139)]⟩,
  ⟨5,[1447406344229,1481766082597,1516125820965,1549411817509,1583771555877],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,999819),(163906,999819),(294978,999819),(557122,999819),(196674,1065355),(327746,1065355),(589890,1065355),(393282,3386722224523),(655426,3386722224523),(786498,3455441701259),(98434,3247135787467),(163970,3247135787467),(295042,3247135787467),(557186,3247135787467),(196738,3315855264203),(327810,3315855264203),(589954,3315855264203),(393346,3386733103563),(655490,3386733103563),(786562,3455452580299),(229378,1065931),(360450,1065931),(622594,1065931),(425986,1199179),(688130,1264715),(819202,1264779),(458754,1199179),(720898,1264715),(851970,1264779),(917506,1199179)]⟩,
  ⟨13,[1272593842285,1306921074797,1341280813165,1623700015213,1658059753581,1693459679341,1727819417709],[(3080,729755),(5128,795291),(17416,1514),(6152,795355),(18440,1516),(20488,1518),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1272386271658,1306746010026,1341105748394,1481765927338,1516125665706,1623564859818,1657924598186,1693358078378,1727717816746],[]⟩,
  ⟨10,[1281044688010,1314330684554,1341107121290,1491900366986,1623568329866,1657928068234,1693361548426,1727721286794,1766778273930],[]⟩,
  ⟨10,[1281044689034,1314330685578,1341107122314,1526260105354,1623568330890,1657928069258,1693361549450,1727721287818,1766778273930],[]⟩,
  ⟨13,[1272628445293,1306988183661,1341313319021,1623700015213,1658059753581,1693526788205,1727886526573],[(3080,729755),(5128,795291),(17416,1522),(6152,795355),(18440,1524),(20488,1526),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1272386271658,1306746010026,1341105748394,1481765927338,1516125665706,1623564859818,1657924598186,1693358078378,1727717816746],[]⟩,
  ⟨10,[1272387644554,1314330684554,1349764164746,1491900366986,1623568329866,1657928068234,1693361548426,1727721286794,1766778273930],[]⟩,
  ⟨10,[1272387645578,1314330685578,1349764165770,1526260105354,1623568330890,1657928069258,1693361549450,1727721287818,1766778273930],[]⟩,
  ⟨9,[237641,1447405264969,1481765003337,1516124741705,429129,461897,499785,532553],[(4,1530),(36,1532),(68,1540),(100,395603)]⟩,
  ⟨5,[1447406345253,1481766083621,1516125821989,1549411818533,1583771556901],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3247135787403),(163906,3247135787403),(294978,3247135787403),(557122,3247135787403),(196674,3315855264139),(327746,3315855264139),(589890,3315855264139),(393282,3386733169035),(655426,3386733169035),(786498,3455452645771),(98434,999883),(163970,999883),(295042,999883),(557186,999883),(196738,1065419),(327810,1065419),(589954,1065419),(393346,3386722224587),(655490,3386722224587),(786562,3455441701323),(229378,1065931),(360450,1065931),(622594,1065931),(425986,1199179),(688130,1264715),(819202,1264779),(458754,1199179),(720898,1264715),(851970,1264779),(917506,1199179)]⟩,
  ⟨13,[1272627396717,1306921074797,1341280813165,1623733569645,1658093308013,1693459679341,1727819417709],[(3080,729755),(5128,795291),(17416,1534),(6152,795355),(18440,1536),(20488,1538),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1272386271658,1306746010026,1341105748394,1481765927338,1516125665706,1623564859818,1657924598186,1693358078378,1727717816746],[]⟩
]

private def rows32 : Array Advice := #[
  ⟨10,[1281044688010,1306747382922,1348690422922,1491900366986,1623568329866,1657928068234,1693361548426,1727721286794,1766778273930],[]⟩,
  ⟨10,[1281044689034,1306747383946,1348690423946,1526260105354,1623568330890,1657928069258,1693361549450,1727721287818,1766778273930],[]⟩,
  ⟨13,[1272594890861,1306987135085,1341314367597,1623733569645,1658093308013,1693493233773,1727852972141],[(3080,729755),(5128,795291),(17416,1542),(6152,795355),(18440,1544),(20488,1546),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1272386271658,1306746010026,1341105748394,1481765927338,1516125665706,1623564859818,1657924598186,1693358078378,1727717816746],[]⟩,
  ⟨10,[1272387644554,1315404426378,1348690422922,1491900366986,1623568329866,1657928068234,1693361548426,1727721286794,1766778273930],[]⟩,
  ⟨10,[1272387645578,1315404427402,1348690423946,1526260105354,1623568330890,1657928069258,1693361549450,1727721287818,1766778273930],[]⟩,
  ⟨15,[1272387282191,1306747020559,1341106758927,297231,1447407199503,1481766937871,1516126676239],[(256,1550),(8448,1552),(16640,1554),(65792,1556),(24832,924511),(73984,3316322933599),(82176,3316322933663),(90368,924511)]⟩,
  ⟨16,[297232,572688,605456,638224,1272387282192,1306747020560,1341106758928,1447407199504,1481766937872,1516126676240],[]⟩,
  ⟨9,[441609,461897,532553,572681,605449,1272387648777,1306747387145,1341107125513,1447407566089,1481767304457,1516127042825],[]⟩,
  ⟨9,[429129,474377,532553,572681,605449,1272387681545,1306747419913,1341107158281,1447407598857,1481767337225,1516127075593],[]⟩,
  ⟨16,[303600,572688,605456,1272386462192,1306746200560,1341105938928,1447406379504,1481766117872,1516125856240,1549411852784,1583771591152],[]⟩,
  ⟨9,[1272388591689,1306748330057,1341108068425,335945,429129,461897,499785,532553],[(4,1560),(2052,1562),(4100,1570),(6148,795347)]⟩,
  ⟨11,[1272386431115,1306746169483,1341105907851,1549411821707,1583771560075],[(37904,795287),(70672,795287),(136208,795287),(267280,795287),(529424,795287),(99344,1000087),(164880,1000087),(295952,1000087),(558096,1000087),(197648,1065623),(328720,1065623),(590864,1065623),(394256,3386722230935),(656400,3386722230935),(787472,3455441707671),(102416,3247135793943),(167952,3247135793943),(299024,3247135793943),(561168,3247135793943),(200720,3315855270679),(331792,3315855270679),(593936,3315855270679),(397328,3386733372183),(659472,3386733372183),(790544,3455452848919),(229392,1065943),(360464,1065943),(622608,1065943),(426000,1199191),(688144,1264727),(819216,1264791),(458768,1199191),(720912,1264727),(851984,1264791),(917520,1199191)]⟩,
  ⟨13,[1447782580333,1482107715693,1516502057069,1623837378669,1658197117037,1693664151661,1728023890029],[(104,395611),(168,461147),(16424,1564),(200,461211),(16456,1566),(16520,1568),(232,395611),(16488,395611),(16552,461147),(16584,461211)]⟩,
  ⟨5,[462245,1306746010021,1341105748389,1447406188965,1481765927333,1516125665701,1623564859813,1657924598181,1693358078373,1727717816741],[]⟩,
  ⟨5,[1320101675045,1451769632805,1487203112997,1516127033381,1623568324645,1657928063013,1693361543205,1727721281573,1766778273829],[]⟩,
  ⟨5,[1354461413413,1451769633829,1487203114021,1516127034405,1623568325669,1657928064037,1693361544229,1727721282597,1766778273829],[]⟩,
  ⟨13,[1447816134765,1482175873133,1516467454061,1623837378669,1658197117037,1693697706093,1728057444461],[(104,395611),(168,461147),(16424,1572),(200,461211),(16456,1574),(16520,1576),(232,395611),(16488,395611),(16552,461147),(16584,461211)]⟩,
  ⟨5,[462245,1306746010021,1341105748389,1447406188965,1481765927333,1516125665701,1623564859813,1657924598181,1693358078373,1727717816741],[]⟩,
  ⟨5,[1320101675045,1451769632805,1481767295013,1521562851365,1623568324645,1657928063013,1693361543205,1727721281573,1766778273829],[]⟩,
  ⟨5,[1354461413413,1451769633829,1481767296037,1521562852389,1623568325669,1657928064037,1693361544229,1727721282597,1766778273829],[]⟩,
  ⟨9,[1272388624457,1306748362825,1341108101193,368713,429129,461897,499785,532553],[(4,1580),(1028,1582),(4100,1590),(5124,795283)]⟩,
  ⟨10,[1272386432138,1306746170506,1341105908874,1549411822730,1583771561098],[(38928,795349),(71696,795349),(137232,795349),(268304,795349),(530448,795349),(100368,1000149),(165904,1000149),(296976,1000149),(559120,1000149),(198672,1065685),(329744,1065685),(591888,1065685),(395280,3386722230997),(657424,3386722230997),(788496,3455441707733),(102416,3247135793941),(167952,3247135793941),(299024,3247135793941),(561168,3247135793941),(200720,3315855270677),(331792,3315855270677),(593936,3315855270677),(397328,3386733437717),(659472,3386733437717),(790544,3455452914453),(229392,1065941),(360464,1065941),(622608,1065941),(426000,1199189),(688144,1264725),(819216,1264789),(458768,1199189),(720912,1264725),(851984,1264789),(917520,1199189)]⟩,
  ⟨13,[1447781531757,1482108764269,1516468502637,1623870933101,1658230671469,1693630597229,1727990335597],[(104,395611),(168,461147),(16424,1584),(200,461211),(16456,1586),(16520,1588),(232,395611),(16488,395611),(16552,461147),(16584,461211)]⟩
]

private def rows33 : Array Advice := #[
  ⟨5,[462245,1306746010021,1341105748389,1447406188965,1481765927333,1516125665701,1623564859813,1657924598181,1693358078373,1727717816741],[]⟩,
  ⟨5,[1320101675045,1452843374629,1486129371173,1516127033381,1623568324645,1657928063013,1693361543205,1727721281573,1766778273829],[]⟩,
  ⟨5,[1354461413413,1452843375653,1486129372197,1516127034405,1623568325669,1657928064037,1693361544229,1727721282597,1766778273829],[]⟩,
  ⟨13,[1447816134765,1482175873133,1516501008493,1623870933101,1658230671469,1693697706093,1728057444461],[(104,395611),(168,461147),(16424,1592),(200,461211),(16456,1594),(16520,1596),(232,395611),(16488,395611),(16552,461147),(16584,461211)]⟩,
  ⟨5,[462245,1306746010021,1341105748389,1447406188965,1481765927333,1516125665701,1623564859813,1657924598181,1693358078373,1727717816741],[]⟩,
  ⟨5,[1320101675045,1447407556645,1486129371173,1521562851365,1623568324645,1657928063013,1693361543205,1727721281573,1766778273829],[]⟩,
  ⟨5,[1354461413413,1447407557669,1486129372197,1521562852389,1623568325669,1657928064037,1693361544229,1727721282597,1766778273829],[]⟩,
  ⟨9,[1272388657225,1306748395593,1341108133961,401481,429129,461897,499785,532553],[(4,1600),(1028,1602),(2052,1610),(3076,729747)]⟩,
  ⟨10,[1272386433162,1306746171530,1341105909898,1549411823754,1583771562122],[(38928,795349),(71696,795349),(137232,795349),(268304,795349),(530448,795349),(100368,3247135793877),(165904,3247135793877),(296976,3247135793877),(559120,3247135793877),(198672,3315855270613),(329744,3315855270613),(591888,3315855270613),(395280,3386733503189),(657424,3386733503189),(788496,3455452979925),(102416,1000213),(167952,1000213),(299024,1000213),(561168,1000213),(200720,1065749),(331792,1065749),(593936,1065749),(397328,3386722231061),(659472,3386722231061),(790544,3455441707797),(229392,1065941),(360464,1065941),(622608,1065941),(426000,1199189),(688144,1264725),(819216,1264789),(458768,1199189),(720912,1264725),(851984,1264789),(917520,1199189)]⟩,
  ⟨13,[1447815086189,1482108764269,1516468502637,1623904487533,1658264225901,1693630597229,1727990335597],[(104,395611),(168,461147),(16424,1604),(200,461211),(16456,1606),(16520,1608),(232,395611),(16488,395611),(16552,461147),(16584,461211)]⟩,
  ⟨5,[462245,1306746010021,1341105748389,1447406188965,1481765927333,1516125665701,1623564859813,1657924598181,1693358078373,1727717816741],[]⟩,
  ⟨5,[1320101675045,1452843374629,1481767295013,1520489109541,1623568324645,1657928063013,1693361543205,1727721281573,1766778273829],[]⟩,
  ⟨5,[1354461413413,1452843375653,1481767296037,1520489110565,1623568325669,1657928064037,1693361544229,1727721282597,1766778273829],[]⟩,
  ⟨13,[1447782580333,1482174824557,1516502057069,1623904487533,1658264225901,1693664151661,1728023890029],[(104,395611),(168,461147),(16424,1612),(200,461211),(16456,1614),(16520,1616),(232,395611),(16488,395611),(16552,461147),(16584,461211)]⟩,
  ⟨5,[462245,1306746010021,1341105748389,1447406188965,1481765927333,1516125665701,1623564859813,1657924598181,1693358078373,1727717816741],[]⟩,
  ⟨5,[1320101675045,1447407556645,1487203112997,1520489109541,1623568324645,1657928063013,1693361543205,1727721281573,1766778273829],[]⟩,
  ⟨5,[1354461413413,1447407557669,1487203114021,1520489110565,1623568325669,1657928064037,1693361544229,1727721282597,1766778273829],[]⟩,
  ⟨15,[1272387282191,1306747020559,1341106758927,297231,1447407199503,1481766937871,1516126676239,1549476599055,1583836337423],[(256,1620)]⟩,
  ⟨6,[1280204439590,1447406343206,1481766081574,1516125819942,1549486265382,1583846003750,1665644199974,1700003938342,1734363676710],[(642,2834818927053)]⟩,
  ⟨9,[172105,1306748330057,1341108068425,335945,1481764937801,1516124676169,429129,461897,499785],[(4,1624)]⟩,
  ⟨13,[1280239994989,1306920026221,1341279764589,1451867768941,1482107715693,1516467454061,1623837378669],[(81928,1626),(147464,1628),(278536,1630),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩,
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1279970952496,1306747389232,1341107127600,1451769644336,1481767306544,1516127044912,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1279970953520,1306747390256,1341107128624,1451769645360,1481767307568,1516127045936,1623568337200,1732418472240,1766778210608],[]⟩
]

private def rows34 : Array Advice := #[
  ⟨9,[172105,1306748362825,1341108101193,1447405199433,368713,1516124676169,429129,461897,499785],[(4,1634)]⟩,
  ⟨13,[1280273549421,1306920026221,1341279764589,1447781531757,1486227507309,1516501008493,1623870933101],[(81928,1636),(147464,1638),(278536,1640),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩,
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1279970952496,1306747389232,1341107127600,1447407568176,1486129382704,1516127044912,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1279970953520,1306747390256,1341107128624,1447407569200,1486129383728,1516127045936,1623568337200,1732418472240,1766778210608],[]⟩,
  ⟨9,[172105,1306748395593,1341108133961,1447405199433,1481764937801,401481,429129,461897,499785],[(4,1644)]⟩,
  ⟨13,[1280307103853,1306920026221,1341279764589,1447815086189,1482174824557,1520587245677,1623904487533],[(81928,1646),(147464,1648),(278536,1650),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩,
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1279970952496,1306747389232,1341107127600,1447407568176,1481767306544,1520489121072,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1279970953520,1306747390256,1341107128624,1447407569200,1481767307568,1520489122096,1623568337200,1732418472240,1766778210608],[]⟩,
  ⟨15,[1272387282191,1306747020559,1341106758927,297231,1447407199503,1481766937871,1516126676239,1549476600079,1583836338447],[(256,1654)]⟩,
  ⟨5,[1314564177957,1447406344229,1481766082597,1516125820965,1549486266405,1583846004773,1665644199973,1700003938341,1734363676709],[(642,2834818927051)]⟩,
  ⟨9,[1272388591689,204873,1341108068425,335945,1481764970569,1516124708937,429129,461897,499785],[(4,1658)]⟩,
  ⟨13,[1272593842285,1314599733357,1341313319021,1451901323373,1482107715693,1516467454061,1623837378669],[(81928,1660),(147464,1662),(278536,1664),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩,
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1272387650864,1314330690864,1341107127600,1451769644336,1481767306544,1516127044912,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1272387651888,1314330691888,1341107128624,1451769645360,1481767307568,1516127045936,1623568337200,1732418472240,1766778210608],[]⟩,
  ⟨9,[1272388624457,204873,1341108101193,1447405232201,368713,1516124708937,429129,461897,499785],[(4,1668)]⟩,
  ⟨13,[1272593842285,1314633287789,1341313319021,1447781531757,1486261061741,1516501008493,1623870933101],[(81928,1670),(147464,1672),(278536,1674),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩,
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1272387650864,1314330690864,1341107127600,1447407568176,1486129382704,1516127044912,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1272387651888,1314330691888,1341107128624,1447407569200,1486129383728,1516127045936,1623568337200,1732418472240,1766778210608],[]⟩,
  ⟨9,[1272388657225,204873,1341108133961,1447405232201,1481764970569,401481,429129,461897,499785],[(4,1678)]⟩,
  ⟨13,[1272593842285,1314666842221,1341313319021,1447815086189,1482174824557,1520620800109,1623904487533],[(81928,1680),(147464,1682),(278536,1684),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩
]

private def rows35 : Array Advice := #[
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1272387650864,1314330690864,1341107127600,1447407568176,1481767306544,1520489121072,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1272387651888,1314330691888,1341107128624,1447407569200,1481767307568,1520489122096,1623568337200,1732418472240,1766778210608],[]⟩,
  ⟨15,[1272387282191,1306747020559,1341106758927,297231,1447407199503,1481766937871,1516126676239,1549476601103,1583836339471],[(256,1688)]⟩,
  ⟨5,[1348923916325,1447406345253,1481766083621,1516125821989,1549486267429,1583846005797,1665644199973,1700003938341,1734363676709],[(578,2834818926987)]⟩,
  ⟨9,[1272388591689,1306748330057,237641,335945,1481765003337,1516124741705,429129,461897,499785],[(4,1692)]⟩,
  ⟨13,[1272627396717,1306987135085,1348959471725,1451934877805,1482107715693,1516467454061,1623837378669],[(81928,1694),(147464,1696),(278536,1698),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩,
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1272387650864,1306747389232,1348690429232,1451769644336,1481767306544,1516127044912,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1272387651888,1306747390256,1348690430256,1451769645360,1481767307568,1516127045936,1623568337200,1732418472240,1766778210608],[]⟩,
  ⟨9,[1272388624457,1306748362825,237641,1447405264969,368713,1516124741705,429129,461897,499785],[(4,1702)]⟩,
  ⟨13,[1272627396717,1306987135085,1348993026157,1447781531757,1486294616173,1516501008493,1623870933101],[(81928,1704),(147464,1706),(278536,1708),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩,
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1272387650864,1306747389232,1348690429232,1447407568176,1486129382704,1516127044912,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1272387651888,1306747390256,1348690430256,1447407569200,1486129383728,1516127045936,1623568337200,1732418472240,1766778210608],[]⟩,
  ⟨9,[1272388657225,1306748395593,237641,1447405264969,1481765003337,401481,429129,461897,499785],[(4,1712)]⟩,
  ⟨13,[1272627396717,1306987135085,1349026580589,1447815086189,1482174824557,1520654354541,1623904487533],[(81928,1714),(147464,1716),(278536,1718),(196616,1133595),(327688,1199131),(393224,1199195),(213000,1133595),(344072,1199131),(409608,1199195),(458760,1133595)]⟩,
  ⟨16,[462256,1272386271664,1306746010032,1341105748400,1447406188976,1481765927344,1516125665712,1623564859824,1693358078384,1727717816752],[]⟩,
  ⟨16,[1272387650864,1306747389232,1348690429232,1447407568176,1481767306544,1520489121072,1623568336176,1698058733872,1766778210608],[]⟩,
  ⟨16,[1272387651888,1306747390256,1348690430256,1447407569200,1481767307568,1520489122096,1623568337200,1732418472240,1766778210608],[]⟩,
  ⟨15,[1272387282191,1306747020559,1341106758927,297231,1447407199503,1481766937871,1516126676239,1549476702479,1583836440847],[(256,1722)]⟩,
  ⟨11,[1272386431115,1306746169483,1341105907851,1452003131531,1549486270603,1583846008971,1665644200075,1700003938443,1734363676811],[(4624,3032253350487)]⟩,
  ⟨15,[1272387282191,1306747020559,1341106758927,297231,1447407199503,1481766937871,1516126676239,1549476703503,1583836441871],[(256,1726)]⟩,
  ⟨10,[1272386432138,1306746170506,1341105908874,1486362869898,1549486271626,1583846009994,1665644200074,1700003938442,1734363676810],[(4624,3032253350485)]⟩
]

private def rows36 : Array Advice := #[
  ⟨15,[1272387282191,1306747020559,1341106758927,297231,1447407199503,1481766937871,1516126676239,1549476704527,1583836442895],[(256,1730)]⟩,
  ⟨10,[1272386433162,1306746171530,1341105909898,1520722608266,1549486272650,1583846011018,1665644200074,1700003938442,1734363676810],[(2576,2963533873749)]⟩,
  ⟨5,[1306747020549,1341106758917,297221,1447407199493,1481766937861,1516126676229,1549476702469,1583836440837],[(258,1734)]⟩,
  ⟨6,[1411175809062,1447406343206,1481766081574,1516125819942,1549486265382,1583846003750,496678,529446],[(2,1736),(130,1738)]⟩,
  ⟨7,[496679,529447,563239,596007,628775,1411175809063,1447406343207,1481766081575,1516125819943],[]⟩,
  ⟨7,[496679,529447,563239,596007,1417678947527,1451769201863,1482107815111,1516467553479,1549485114567,1583844852935],[]⟩,
  ⟨5,[1306747020549,1341106758917,297221,1447407199493,1481766937861,1516126676229,1549476703493,1583836441861],[(258,1742)]⟩,
  ⟨6,[1411176857638,1447406343206,1481766081574,1516125819942,1549486265382,1583846003750,496678,529446],[(2,1744),(130,1746)]⟩,
  ⟨7,[496679,529447,563239,596007,628775,1411176857639,1447406343207,1481766081575,1516125819943],[]⟩,
  ⟨7,[496679,529447,563239,596007,1417712501959,1447781631175,1486128940231,1516501107911,1549485114567,1583844852935],[]⟩,
  ⟨5,[1306747020549,1341106758917,297221,1447407199493,1481766937861,1516126676229,1549476704517,1583836442885],[(258,1750)]⟩,
  ⟨6,[1411177906214,1447406343206,1481766081574,1516125819942,1549486265382,1583846003750,496678,529446],[(2,1752),(130,1754)]⟩,
  ⟨7,[496679,529447,563239,596007,628775,1411177906215,1447406343207,1481766081575,1516125819943],[]⟩,
  ⟨7,[496679,529447,563239,596007,1417746056391,1447815185607,1482174923975,1520488678599,1549485114567,1583844852935],[]⟩,
  ⟨5,[1314564177957,1411175809061,1447406344229,1481766082597,1516125820965,1549486266405,1583846004773],[(2,1758),(130,1760)]⟩,
  ⟨7,[496679,529447,562215,1314564177959,1411175809063,1447406344231,1481766082599,1516125820967,1549486266407,1583846004775],[]⟩,
  ⟨6,[234534,297222,1447407199494,1481766937862,1516126676230,1549476702470,1583836440838,496678,529446],[(258,1762)]⟩,
  ⟨7,[496679,529447,563239,596007,1417678947495,1451769201831,1482107847847,1516467586215,1549485147303,1583844885671],[]⟩,
  ⟨5,[1314564177957,1411176857637,1447406344229,1481766082597,1516125820965,1549486266405,1583846004773],[(2,1766),(130,1768)]⟩,
  ⟨7,[496679,529447,562215,1314564177959,1411176857639,1447406344231,1481766082599,1516125820967,1549486266407,1583846004775],[]⟩,
  ⟨6,[234534,297222,1447407199494,1481766937862,1516126676230,1549476703494,1583836441862,496678,529446],[(258,1770)]⟩,
  ⟨7,[496679,529447,563239,596007,1417712501927,1447781663911,1486128940199,1516501140647,1549485147303,1583844885671],[]⟩,
  ⟨5,[1314564177957,1411177906213,1447406344229,1481766082597,1516125820965,1549486266405,1583846004773],[(2,1774),(130,1776)]⟩,
  ⟨7,[496679,529447,562215,1314564177959,1411177906215,1447406344231,1481766082599,1516125820967,1549486266407,1583846004775],[]⟩
]

private def rows37 : Array Advice := #[
  ⟨6,[234534,297222,1447407199494,1481766937862,1516126676230,1549476704518,1583836442886,496678,529446],[(258,1778)]⟩,
  ⟨7,[496679,529447,563239,596007,1417746056359,1447815218343,1482174956711,1520488678567,1549485147303,1583844885671],[]⟩,
  ⟨5,[1348923916325,1411175809061,1447406345253,1481766083621,1516125821989,1549486267429,1583846005797],[(2,1782),(66,1784)]⟩,
  ⟨6,[496678,529446,562214,1348923916326,1411175809062,1447406345254,1481766083622,1516125821990,1549486267430,1583846005798],[]⟩,
  ⟨6,[230566,1417678947494,1451769201830,1482107880614,1516467618982,1549485180070,1583844918438,496678,529446],[(34,1786)]⟩,
  ⟨7,[297223,496679,529447,563239,596007,1447407199495,1481766937863,1516126676231,1549476702471,1583836440839],[]⟩,
  ⟨5,[1348923916325,1411176857637,1447406345253,1481766083621,1516125821989,1549486267429,1583846005797],[(2,1790),(66,1792)]⟩,
  ⟨6,[496678,529446,562214,1348923916326,1411176857638,1447406345254,1481766083622,1516125821990,1549486267430,1583846005798],[]⟩,
  ⟨6,[230566,1417712501926,1447781696678,1486128940198,1516501173414,1549485180070,1583844918438,496678,529446],[(34,1794)]⟩,
  ⟨7,[297223,496679,529447,563239,596007,1447407199495,1481766937863,1516126676231,1549476703495,1583836441863],[]⟩,
  ⟨5,[1348923916325,1411177906213,1447406345253,1481766083621,1516125821989,1549486267429,1583846005797],[(2,1798),(66,1800)]⟩,
  ⟨6,[496678,529446,562214,1348923916326,1411177906214,1447406345254,1481766083622,1516125821990,1549486267430,1583846005798],[]⟩,
  ⟨6,[230566,1417746056358,1447815251110,1482174989478,1520488678566,1549485180070,1583844918438,496678,529446],[(34,1802)]⟩,
  ⟨7,[297223,496679,529447,563239,596007,1447407199495,1481766937863,1516126676231,1549476704519,1583836442887],[]⟩,
  ⟨3,[133123,164867,197635,230403,264195,296963],[(1,1806)]⟩,
  ⟨4,[164868,197636,230404,264196,296964,330756,363524,396292],[(5,1808)]⟩,
  ⟨8,[430152,462920],[(4,1810),(36,1896),(68,1916),(132,1936),(516,1956),(1028,1966),(2052,1986),(4100,2006),(100,395601),(164,461137),(548,2026),(1060,2030),(2084,2040),(4132,2050),(196,461201),(580,2060),(1092,2064),(2116,2074),(4164,2084),(644,2094),(1156,2098),(2180,2108),(4228,2118),(1540,2128),(2564,2132),(4612,2136),(3076,727697),(5124,793233),(6148,793297),(228,395601),(612,395601),(1124,395601),(2148,395601),(4196,395601),(676,461137),(1188,461137),(2212,461137),(4260,461137),(1572,2140),(2596,2148),(4644,2156),(3108,727697),(5156,793233),(6180,793297),(708,461201),(1220,461201),(2244,461201),(4292,461201),(1604,2164),(2628,2172),(4676,2180),(3140,727697),(5188,793233),(6212,793297),(1668,2188),(2692,2196),(4740,2204),(3204,727697),(5252,793233),(6276,793297),(3588,727697),(5636,793233),(6660,793297),(7172,727697)]⟩,
  ⟨9,[430153,462921,499785,532553,565321],[(36,1812),(68,1814),(132,1816),(1028,1818),(2052,1820),(4100,1822),(100,395603),(164,461139),(1060,1824),(2084,1832),(4132,1840),(196,461203),(1092,1848),(2116,1856),(4164,1864),(1156,1872),(2180,1880),(4228,1888),(3076,727699),(5124,793235),(6148,793299),(228,395603),(1124,395603),(2148,395603),(4196,395603),(1188,461139),(2212,461139),(4260,461139),(3108,727699),(5156,793235),(6180,793299),(1220,461203),(2244,461203),(4292,461203),(3140,727699),(5188,793235),(6212,793299),(3204,727699),(5252,793235),(6276,793299),(7172,727699)]⟩,
  ⟨6,[1446332634150,1480692372518,1515052110886,1550485591078,1584845329446],[(32930,461133),(65698,461133),(131234,461133),(262306,461133),(524450,461133),(98338,3247137884493),(163874,3247137884493),(294946,3247137884493),(557090,3247137884493),(196642,3315857361229),(327714,3315857361229),(589858,3315857361229),(393250,3384576837965),(655394,3384576837965),(786466,1198413),(98434,3247148698061),(163970,3247148698061),(295042,3247148698061),(557186,3247148698061),(196738,3315868174797),(327810,3315868174797),(589954,3315868174797),(393346,3384587651533),(655490,3384587651533),(786562,3455443798477),(229378,1065933),(360450,1065933),(622594,1065933),(425986,1131469),(688130,1131469),(819202,1264781),(458754,1131533),(720898,1131533),(851970,1264781),(917506,1264781)]⟩,
  ⟨5,[1446332635173,1480692373541,1515052111909,1550485592101,1584845330469],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3247137884555),(163906,3247137884555),(294978,3247137884555),(557122,3247137884555),(196674,3315857361291),(327746,3315857361291),(589890,3315857361291),(393282,3384576838027),(655426,3384576838027),(786498,1198475),(98434,3247148763595),(163970,3247148763595),(295042,3247148763595),(557186,3247148763595),(196738,3315868240331),(327810,3315868240331),(589954,3315868240331),(393346,3384587717067),(655490,3384587717067),(786562,3455443798475),(229378,1065931),(360450,1065931),(622594,1065931),(425986,1131467),(688130,1131467),(819202,1264779),(458754,1131531),(720898,1131531),(851970,1264779),(917506,1264779)]⟩,
  ⟨5,[1446332636197,1480692374565,1515052112933,1550485593125,1584845331493],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3247148829067),(163906,3247148829067),(294978,3247148829067),(557122,3247148829067),(196674,3315868305803),(327746,3315868305803),(589890,3315868305803),(393282,3384587782539),(655426,3384587782539),(786498,3455443798411),(98434,3247137884619),(163970,3247137884619),(295042,3247137884619),(557186,3247137884619),(196738,3315857361355),(327810,3315857361355),(589954,3315857361355),(393346,3384576838091),(655490,3384576838091),(786562,1198539),(229378,1065931),(360450,1065931),(622594,1065931),(425986,1131467),(688130,1131467),(819202,1264779),(458754,1131531),(720898,1131531),(851970,1264779),(917506,1264779)]⟩,
  ⟨11,[1272386463851,1306746202219,1341105940587,1550485596267,1584845334635],[(37896,793239),(70664,793239),(136200,793239),(267272,793239),(529416,793239),(99336,3247137888919),(164872,3247137888919),(295944,3247137888919),(558088,3247137888919),(197640,3315857365655),(328712,3315857365655),(590856,3315857365655),(394248,3384576842391),(656392,3384576842391),(787464,1198743),(102408,3247149030167),(167944,3247149030167),(299016,3247149030167),(561160,3247149030167),(200712,3315868506903),(331784,3315868506903),(593928,3315868506903),(397320,3384587983639),(659464,3384587983639),(790536,3455443802903),(229384,1065943),(360456,1065943),(622600,1065943),(425992,1131479),(688136,1131479),(819208,1264791),(458760,1131543),(720904,1131543),(851976,1264791),(917512,1264791)]⟩,
  ⟨10,[1272386464874,1306746203242,1341105941610,1550485597290,1584845335658],[(38920,793301),(71688,793301),(137224,793301),(268296,793301),(530440,793301),(100360,3247137888981),(165896,3247137888981),(296968,3247137888981),(559112,3247137888981),(198664,3315857365717),(329736,3315857365717),(591880,3315857365717),(395272,3384576842453),(657416,3384576842453),(788488,1198805),(102408,3247149095701),(167944,3247149095701),(299016,3247149095701),(561160,3247149095701),(200712,3315868572437),(331784,3315868572437),(593928,3315868572437),(397320,3384588049173),(659464,3384588049173),(790536,3455443802901),(229384,1065941),(360456,1065941),(622600,1065941),(425992,1131477),(688136,1131477),(819208,1264789),(458760,1131541),(720904,1131541),(851976,1264789),(917512,1264789)]⟩,
  ⟨10,[1272386465898,1306746204266,1341105942634,1550485598314,1584845336682],[(38920,793301),(71688,793301),(137224,793301),(268296,793301),(530440,793301),(100360,3247149161173),(165896,3247149161173),(296968,3247149161173),(559112,3247149161173),(198664,3315868637909),(329736,3315868637909),(591880,3315868637909),(395272,3384588114645),(657416,3384588114645),(788488,3455443802837),(102408,3247137889045),(167944,3247137889045),(299016,3247137889045),(561160,3247137889045),(200712,3315857365781),(331784,3315857365781),(593928,3315857365781),(397320,3384576842517),(659464,3384576842517),(790536,1198869),(229384,1065941),(360456,1065941),(622600,1065941),(425992,1131477),(688136,1131477),(819208,1264789),(458760,1131541),(720904,1131541),(851976,1264789),(917512,1264789)]⟩
]

private def rows38 : Array Advice := #[
  ⟨13,[1281312688269,1306921074829,1341280813197,1452941510797,1481035022477,1515394760845,1727989287053],[(49168,1826),(81936,1828),(147472,1830),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1281045741839,1306748436751,1341108175119,1452844433679,1480694612239,1515054350607,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1281045742863,1306748437775,1341108176143,1452844434703,1480694613263,1515054351631,1698059782415,1727722341647,1766779259151],[]⟩,
  ⟨13,[1281346242701,1306921074829,1341280813197,1446708838541,1487301249165,1515428315277,1728022841485],[(49168,1834),(81936,1836),(147472,1838),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1281045741839,1306748436751,1341108175119,1446334873871,1487204172047,1515054350607,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1281045742863,1306748437775,1341108176143,1446334874895,1487204173071,1515054351631,1698059782415,1727722341647,1766779259151],[]⟩,
  ⟨13,[1281379797133,1306921074829,1341280813197,1446742392973,1481102131341,1521660987533,1728056395917],[(49168,1842),(81936,1844),(147472,1846),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1281045741839,1306748436751,1341108175119,1446334873871,1480694612239,1521563910415,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1281045742863,1306748437775,1341108176143,1446334874895,1480694613263,1521563911439,1698059782415,1727722341647,1766779259151],[]⟩,
  ⟨13,[1272594890893,1315672426637,1341314367629,1452975065229,1481035022477,1515394760845,1727989287053],[(49168,1850),(81936,1852),(147472,1854),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1272388698383,1315405480207,1341108175119,1452844433679,1480694612239,1515054350607,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1272388699407,1315405481231,1341108176143,1452844434703,1480694613263,1515054351631,1698059782415,1727722341647,1766779259151],[]⟩,
  ⟨13,[1272594890893,1315705981069,1341314367629,1446708838541,1487334803597,1515428315277,1728022841485],[(49168,1858),(81936,1860),(147472,1862),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1272388698383,1315405480207,1341108175119,1446334873871,1487204172047,1515054350607,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1272388699407,1315405481231,1341108176143,1446334874895,1487204173071,1515054351631,1698059782415,1727722341647,1766779259151],[]⟩,
  ⟨13,[1272594890893,1315739535501,1341314367629,1446742392973,1481102131341,1521694541965,1728056395917],[(49168,1866),(81936,1868),(147472,1870),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1272388698383,1315405480207,1341108175119,1446334873871,1480694612239,1521563910415,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1272388699407,1315405481231,1341108176143,1446334874895,1480694613263,1521563911439,1698059782415,1727722341647,1766779259151],[]⟩
]

private def rows39 : Array Advice := #[
  ⟨13,[1272628445325,1306988183693,1350032165005,1453008619661,1481035022477,1515394760845,1727989287053],[(49168,1874),(81936,1876),(147472,1878),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1272388698383,1306748436751,1349765218575,1452844433679,1480694612239,1515054350607,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1272388699407,1306748437775,1349765219599,1452844434703,1480694613263,1515054351631,1698059782415,1727722341647,1766779259151],[]⟩,
  ⟨13,[1272628445325,1306988183693,1350065719437,1446708838541,1487368358029,1515428315277,1728022841485],[(49168,1882),(81936,1884),(147472,1886),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1272388698383,1306748436751,1349765218575,1446334873871,1487204172047,1515054350607,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1272388699407,1306748437775,1349765219599,1446334874895,1487204173071,1515054351631,1698059782415,1727722341647,1766779259151],[]⟩,
  ⟨13,[1272628445325,1306988183693,1350099273869,1446742392973,1481102131341,1521728096397,1728056395917],[(49168,1890),(81936,1892),(147472,1894),(98320,1065947),(163856,1131483),(196624,1131547),(114704,1065947),(180240,1131483),(213008,1131547),(229392,1065947)]⟩,
  ⟨15,[463279,1272386304431,1306746042799,1341105781167,1446332479919,1480692218287,1515051956655,1657924630959,1692284369327,1727717849519],[]⟩,
  ⟨15,[1272388698383,1306748436751,1349765218575,1446334873871,1480694612239,1521563910415,1663700044047,1727722340623,1766779259151],[]⟩,
  ⟨15,[1272388699407,1306748437775,1349765219599,1446334874895,1480694613263,1521563911439,1698059782415,1727722341647,1766779259151],[]⟩,
  ⟨9,[172105,1446331457609,1480691195977,1515050934345,430153,462921,499785,532553],[(4,1898),(68,1900),(132,1908),(196,461203)]⟩,
  ⟨6,[1446332601382,1480692339750,1515052078118,1550485558310,1584845296678],[(32930,461133),(65698,461133),(131234,461133),(262306,461133),(524450,461133),(98338,999757),(163874,999757),(294946,999757),(557090,999757),(196642,1065293),(327714,1065293),(589858,1065293),(393250,3386724321613),(655394,3386724321613),(786466,3455443798349),(98434,3247137884621),(163970,3247137884621),(295042,3247137884621),(557186,3247137884621),(196738,3315857361357),(327810,3315857361357),(589954,3315857361357),(393346,3386733038029),(655490,3386733038029),(786562,3455452514765),(229378,1065933),(360450,1065933),(622594,1065933),(425986,1199181),(688130,1264717),(819202,1264781),(458754,1199181),(720898,1264717),(851970,1264781),(917506,1199181)]⟩,
  ⟨13,[1272594890893,1306920026253,1341314367629,1623666460813,1658026199181,1693493233805,1727852972173],[(3088,727707),(5136,793243),(17424,1902),(6160,793307),(18448,1904),(20496,1906),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1272386304426,1306746042794,1341105781162,1480692218282,1515051956650,1623564892586,1657924630954,1693358111146,1727717849514],[]⟩,
  ⟨10,[1279971994730,1315405474922,1341108169834,1491901415530,1623569378410,1657929116778,1693362596970,1727722335338,1766779322474],[]⟩,
  ⟨10,[1279971995754,1315405475946,1341108170858,1526261153898,1623569379434,1657929117802,1693362597994,1727722336362,1766779322474],[]⟩,
  ⟨13,[1272628445325,1306988183693,1341279764621,1623666460813,1658026199181,1693526788237,1727886526605],[(3088,727707),(5136,793243),(17424,1910),(6160,793307),(18448,1912),(20496,1914),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1272386304426,1306746042794,1341105781162,1480692218282,1515051956650,1623564892586,1657924630954,1693358111146,1727717849514],[]⟩,
  ⟨10,[1279971994730,1306748431466,1349765213290,1491901415530,1623569378410,1657929116778,1693362596970,1727722335338,1766779322474],[]⟩,
  ⟨10,[1279971995754,1306748432490,1349765214314,1526261153898,1623569379434,1657929117802,1693362597994,1727722336362,1766779322474],[]⟩,
  ⟨9,[204873,1446331490377,1480691228745,1515050967113,430153,462921,499785,532553],[(4,1918),(36,1920),(132,1928),(164,461139)]⟩,
  ⟨5,[1446332602405,1480692340773,1515052079141,1550485559333,1584845297701],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,999819),(163906,999819),(294978,999819),(557122,999819),(196674,1065355),(327746,1065355),(589890,1065355),(393282,3386724321675),(655426,3386724321675),(786498,3455443798411),(98434,3247137884619),(163970,3247137884619),(295042,3247137884619),(557186,3247137884619),(196738,3315857361355),(327810,3315857361355),(589954,3315857361355),(393346,3386733103563),(655490,3386733103563),(786562,3455452580299),(229378,1065931),(360450,1065931),(622594,1065931),(425986,1199179),(688130,1264715),(819202,1264779),(458754,1199179),(720898,1264715),(851970,1264779),(917506,1199179)]⟩
]

private def rows40 : Array Advice := #[
  ⟨13,[1272593842317,1306921074829,1341280813197,1623700015245,1658059753613,1693459679373,1727819417741],[(3088,727707),(5136,793243),(17424,1922),(6160,793307),(18448,1924),(20496,1926),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1272386304426,1306746042794,1341105781162,1480692218282,1515051956650,1623564892586,1657924630954,1693358111146,1727717849514],[]⟩,
  ⟨10,[1281045736554,1314331733098,1341108169834,1491901415530,1623569378410,1657929116778,1693362596970,1727722335338,1766779322474],[]⟩,
  ⟨10,[1281045737578,1314331734122,1341108170858,1526261153898,1623569379434,1657929117802,1693362597994,1727722336362,1766779322474],[]⟩,
  ⟨13,[1272628445325,1306988183693,1341313319053,1623700015245,1658059753613,1693526788237,1727886526605],[(3088,727707),(5136,793243),(17424,1930),(6160,793307),(18448,1932),(20496,1934),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1272386304426,1306746042794,1341105781162,1480692218282,1515051956650,1623564892586,1657924630954,1693358111146,1727717849514],[]⟩,
  ⟨10,[1272388693098,1314331733098,1349765213290,1491901415530,1623569378410,1657929116778,1693362596970,1727722335338,1766779322474],[]⟩,
  ⟨10,[1272388694122,1314331734122,1349765214314,1526261153898,1623569379434,1657929117802,1693362597994,1727722336362,1766779322474],[]⟩,
  ⟨9,[237641,1446331523145,1480691261513,1515050999881,430153,462921,499785,532553],[(4,1938),(36,1940),(68,1948),(100,395603)]⟩,
  ⟨5,[1446332603429,1480692341797,1515052080165,1550485560357,1584845298725],[(32962,461195),(65730,461195),(131266,461195),(262338,461195),(524482,461195),(98370,3247137884555),(163906,3247137884555),(294978,3247137884555),(557122,3247137884555),(196674,3315857361291),(327746,3315857361291),(589890,3315857361291),(393282,3386733169035),(655426,3386733169035),(786498,3455452645771),(98434,999883),(163970,999883),(295042,999883),(557186,999883),(196738,1065419),(327810,1065419),(589954,1065419),(393346,3386724321739),(655490,3386724321739),(786562,3455443798475),(229378,1065931),(360450,1065931),(622594,1065931),(425986,1199179),(688130,1264715),(819202,1264779),(458754,1199179),(720898,1264715),(851970,1264779),(917506,1199179)]⟩,
  ⟨13,[1272627396749,1306921074829,1341280813197,1623733569677,1658093308045,1693459679373,1727819417741],[(3088,727707),(5136,793243),(17424,1942),(6160,793307),(18448,1944),(20496,1946),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1272386304426,1306746042794,1341105781162,1480692218282,1515051956650,1623564892586,1657924630954,1693358111146,1727717849514],[]⟩,
  ⟨10,[1281045736554,1306748431466,1348691471466,1491901415530,1623569378410,1657929116778,1693362596970,1727722335338,1766779322474],[]⟩,
  ⟨10,[1281045737578,1306748432490,1348691472490,1526261153898,1623569379434,1657929117802,1693362597994,1727722336362,1766779322474],[]⟩,
  ⟨13,[1272594890893,1306987135117,1341314367629,1623733569677,1658093308045,1693493233805,1727852972173],[(3088,727707),(5136,793243),(17424,1950),(6160,793307),(18448,1952),(20496,1954),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1272386304426,1306746042794,1341105781162,1480692218282,1515051956650,1623564892586,1657924630954,1693358111146,1727717849514],[]⟩,
  ⟨10,[1272388693098,1315405474922,1348691471466,1491901415530,1623569378410,1657929116778,1693362596970,1727722335338,1766779322474],[]⟩,
  ⟨10,[1272388694122,1315405475946,1348691472490,1526261153898,1623569379434,1657929117802,1693362597994,1727722336362,1766779322474],[]⟩,
  ⟨15,[1272388330767,1306748069135,1341107807503,297231,1446334506255,1480694244623,1515053982991],[(256,1958),(8448,1960),(16640,1962),(65792,1964),(24832,926559),(73984,3316322935647),(82176,3316322935711),(90368,926559)]⟩,
  ⟨16,[297232,572688,605456,638224,1272388330768,1306748069136,1341107807504,1446334506256,1480694244624,1515053982992],[]⟩,
  ⟨9,[441609,462921,532553,572681,605449,1272388697353,1306748435721,1341108174089,1446334872841,1480694611209,1515054349577],[]⟩,
  ⟨9,[430153,474377,532553,572681,605449,1272388730121,1306748468489,1341108206857,1446334905609,1480694643977,1515054382345],[]⟩,
  ⟨16,[303600,572688,605456,1272386462192,1306746200560,1341105938928,1446332637680,1480692376048,1515052114416,1550485594608,1584845332976],[]⟩,
  ⟨9,[1272387543113,1306747281481,1341107019849,335945,430153,462921,499785,532553],[(4,1968),(2052,1970),(4100,1978),(6148,793299)]⟩
]

private def rows41 : Array Advice := #[
  ⟨11,[1272386431083,1306746169451,1341105907819,1550485563499,1584845301867],[(37896,793239),(70664,793239),(136200,793239),(267272,793239),(529416,793239),(99336,1000087),(164872,1000087),(295944,1000087),(558088,1000087),(197640,1065623),(328712,1065623),(590856,1065623),(394248,3386724326039),(656392,3386724326039),(787464,3455443802775),(102408,3247137889047),(167944,3247137889047),(299016,3247137889047),(561160,3247137889047),(200712,3315857365783),(331784,3315857365783),(593928,3315857365783),(397320,3386733370135),(659464,3386733370135),(790536,3455452846871),(229384,1065943),(360456,1065943),(622600,1065943),(425992,1199191),(688136,1264727),(819208,1264791),(458760,1199191),(720904,1264727),(851976,1264791),(917512,1199191)]⟩,
  ⟨13,[1446708838541,1481033973901,1515428315277,1623836330125,1658196068493,1693663103117,1728022841485],[(112,395611),(176,461147),(16432,1972),(208,461211),(16464,1974),(16528,1976),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306746042789,1341105781157,1446332479909,1480692218277,1515051956645,1623564892581,1657924630949,1693358111141,1727717849509],[]⟩,
  ⟨5,[1320102723621,1451770681381,1487204161573,1515054340133,1623569373221,1657929111589,1693362591781,1727722330149,1766779322405],[]⟩,
  ⟨5,[1354462461989,1451770682405,1487204162597,1515054341157,1623569374245,1657929112613,1693362592805,1727722331173,1766779322405],[]⟩,
  ⟨13,[1446742392973,1481102131341,1515393712269,1623836330125,1658196068493,1693696657549,1728056395917],[(112,395611),(176,461147),(16432,1980),(208,461211),(16464,1982),(16528,1984),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306746042789,1341105781157,1446332479909,1480692218277,1515051956645,1623564892581,1657924630949,1693358111141,1727717849509],[]⟩,
  ⟨5,[1320102723621,1451770681381,1480694601765,1521563899941,1623569373221,1657929111589,1693362591781,1727722330149,1766779322405],[]⟩,
  ⟨5,[1354462461989,1451770682405,1480694602789,1521563900965,1623569374245,1657929112613,1693362592805,1727722331173,1766779322405],[]⟩,
  ⟨9,[1272387575881,1306747314249,1341107052617,368713,430153,462921,499785,532553],[(4,1988),(1028,1990),(4100,1998),(5124,793235)]⟩,
  ⟨10,[1272386432106,1306746170474,1341105908842,1550485564522,1584845302890],[(38920,793301),(71688,793301),(137224,793301),(268296,793301),(530440,793301),(100360,1000149),(165896,1000149),(296968,1000149),(559112,1000149),(198664,1065685),(329736,1065685),(591880,1065685),(395272,3386724326101),(657416,3386724326101),(788488,3455443802837),(102408,3247137889045),(167944,3247137889045),(299016,3247137889045),(561160,3247137889045),(200712,3315857365781),(331784,3315857365781),(593928,3315857365781),(397320,3386733435669),(659464,3386733435669),(790536,3455452912405),(229384,1065941),(360456,1065941),(622600,1065941),(425992,1199189),(688136,1264725),(819208,1264789),(458760,1199189),(720904,1264725),(851976,1264789),(917512,1199189)]⟩,
  ⟨13,[1446707789965,1481035022477,1515394760845,1623869884557,1658229622925,1693629548685,1727989287053],[(112,395611),(176,461147),(16432,1992),(208,461211),(16464,1994),(16528,1996),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306746042789,1341105781157,1446332479909,1480692218277,1515051956645,1623564892581,1657924630949,1693358111141,1727717849509],[]⟩,
  ⟨5,[1320102723621,1452844423205,1486130419749,1515054340133,1623569373221,1657929111589,1693362591781,1727722330149,1766779322405],[]⟩,
  ⟨5,[1354462461989,1452844424229,1486130420773,1515054341157,1623569374245,1657929112613,1693362592805,1727722331173,1766779322405],[]⟩,
  ⟨13,[1446742392973,1481102131341,1515427266701,1623869884557,1658229622925,1693696657549,1728056395917],[(112,395611),(176,461147),(16432,2000),(208,461211),(16464,2002),(16528,2004),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306746042789,1341105781157,1446332479909,1480692218277,1515051956645,1623564892581,1657924630949,1693358111141,1727717849509],[]⟩,
  ⟨5,[1320102723621,1446334863397,1486130419749,1521563899941,1623569373221,1657929111589,1693362591781,1727722330149,1766779322405],[]⟩,
  ⟨5,[1354462461989,1446334864421,1486130420773,1521563900965,1623569374245,1657929112613,1693362592805,1727722331173,1766779322405],[]⟩,
  ⟨9,[1272387608649,1306747347017,1341107085385,401481,430153,462921,499785,532553],[(4,2008),(1028,2010),(2052,2018),(3076,727699)]⟩,
  ⟨10,[1272386433130,1306746171498,1341105909866,1550485565546,1584845303914],[(38920,793301),(71688,793301),(137224,793301),(268296,793301),(530440,793301),(100360,3247137888981),(165896,3247137888981),(296968,3247137888981),(559112,3247137888981),(198664,3315857365717),(329736,3315857365717),(591880,3315857365717),(395272,3386733501141),(657416,3386733501141),(788488,3455452977877),(102408,1000213),(167944,1000213),(299016,1000213),(561160,1000213),(200712,1065749),(331784,1065749),(593928,1065749),(397320,3386724326165),(659464,3386724326165),(790536,3455443802901),(229384,1065941),(360456,1065941),(622600,1065941),(425992,1199189),(688136,1264725),(819208,1264789),(458760,1199189),(720904,1264725),(851976,1264789),(917512,1199189)]⟩,
  ⟨13,[1446741344397,1481035022477,1515394760845,1623903438989,1658263177357,1693629548685,1727989287053],[(112,395611),(176,461147),(16432,2012),(208,461211),(16464,2014),(16528,2016),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306746042789,1341105781157,1446332479909,1480692218277,1515051956645,1623564892581,1657924630949,1693358111141,1727717849509],[]⟩,
  ⟨5,[1320102723621,1452844423205,1480694601765,1520490158117,1623569373221,1657929111589,1693362591781,1727722330149,1766779322405],[]⟩
]

private def rows42 : Array Advice := #[
  ⟨5,[1354462461989,1452844424229,1480694602789,1520490159141,1623569374245,1657929112613,1693362592805,1727722331173,1766779322405],[]⟩,
  ⟨13,[1446708838541,1481101082765,1515428315277,1623903438989,1658263177357,1693663103117,1728022841485],[(112,395611),(176,461147),(16432,2020),(208,461211),(16464,2022),(16528,2024),(240,395611),(16496,395611),(16560,461147),(16592,461211)]⟩,
  ⟨5,[463269,1306746042789,1341105781157,1446332479909,1480692218277,1515051956645,1623564892581,1657924630949,1693358111141,1727717849509],[]⟩,
  ⟨5,[1320102723621,1446334863397,1487204161573,1520490158117,1623569373221,1657929111589,1693362591781,1727722330149,1766779322405],[]⟩,
  ⟨5,[1354462461989,1446334864421,1487204162597,1520490159141,1623569374245,1657929112613,1693362592805,1727722331173,1766779322405],[]⟩,
  ⟨15,[1272388330767,1306748069135,1341107807503,297231,1446334506255,1480694244623,1515053982991,1550550340879,1584910079247],[(256,2028)]⟩,
  ⟨6,[1280204472358,1446332601382,1480692339750,1515052078118,1550560007206,1584919745574,1665644232742,1700003971110,1734363709478],[(642,2834821024205)]⟩,
  ⟨9,[172105,1306747281481,1341107019849,335945,1480691195977,1515050934345,430153,462921,499785],[(4,2032)]⟩,
  ⟨13,[1280238946445,1306920026253,1341279764621,1451867768973,1481033973901,1515393712269,1623836330125],[(81936,2034),(147472,2036),(278544,2038),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩,
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1279972001072,1306748437808,1341108176176,1451770692912,1480694613296,1515054351664,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1279972002096,1306748438832,1341108177200,1451770693936,1480694614320,1515054352688,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨9,[172105,1306747314249,1341107052617,1446331457609,368713,1515050934345,430153,462921,499785],[(4,2042)]⟩,
  ⟨13,[1280272500877,1306920026253,1341279764621,1446707789965,1486227507341,1515427266701,1623869884557],[(81936,2044),(147472,2046),(278544,2048),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩,
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1279972001072,1306748437808,1341108176176,1446334874928,1486130431280,1515054351664,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1279972002096,1306748438832,1341108177200,1446334875952,1486130432304,1515054352688,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨9,[172105,1306747347017,1341107085385,1446331457609,1480691195977,401481,430153,462921,499785],[(4,2052)]⟩,
  ⟨13,[1280306055309,1306920026253,1341279764621,1446741344397,1481101082765,1520587245709,1623903438989],[(81936,2054),(147472,2056),(278544,2058),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩,
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1279972001072,1306748437808,1341108176176,1446334874928,1480694613296,1520490169648,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1279972002096,1306748438832,1341108177200,1446334875952,1480694614320,1520490170672,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨15,[1272388330767,1306748069135,1341107807503,297231,1446334506255,1480694244623,1515053982991,1550550341903,1584910080271],[(256,2062)]⟩,
  ⟨5,[1314564210725,1446332602405,1480692340773,1515052079141,1550560008229,1584919746597,1665644232741,1700003971109,1734363709477],[(642,2834821024203)]⟩
]

private def rows43 : Array Advice := #[
  ⟨9,[1272387543113,204873,1341107019849,335945,1480691228745,1515050967113,430153,462921,499785],[(4,2066)]⟩,
  ⟨13,[1272593842317,1314598684813,1341313319053,1451901323405,1481033973901,1515393712269,1623836330125],[(81936,2068),(147472,2070),(278544,2072),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩,
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1272388699440,1314331739440,1341108176176,1451770692912,1480694613296,1515054351664,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1272388700464,1314331740464,1341108177200,1451770693936,1480694614320,1515054352688,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨9,[1272387575881,204873,1341107052617,1446331490377,368713,1515050967113,430153,462921,499785],[(4,2076)]⟩,
  ⟨13,[1272593842317,1314632239245,1341313319053,1446707789965,1486261061773,1515427266701,1623869884557],[(81936,2078),(147472,2080),(278544,2082),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩,
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1272388699440,1314331739440,1341108176176,1446334874928,1486130431280,1515054351664,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1272388700464,1314331740464,1341108177200,1446334875952,1486130432304,1515054352688,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨9,[1272387608649,204873,1341107085385,1446331490377,1480691228745,401481,430153,462921,499785],[(4,2086)]⟩,
  ⟨13,[1272593842317,1314665793677,1341313319053,1446741344397,1481101082765,1520620800141,1623903438989],[(81936,2088),(147472,2090),(278544,2092),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩,
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1272388699440,1314331739440,1341108176176,1446334874928,1480694613296,1520490169648,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1272388700464,1314331740464,1341108177200,1446334875952,1480694614320,1520490170672,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨15,[1272388330767,1306748069135,1341107807503,297231,1446334506255,1480694244623,1515053982991,1550550342927,1584910081295],[(256,2096)]⟩,
  ⟨5,[1348923949093,1446332603429,1480692341797,1515052080165,1550560009253,1584919747621,1665644232741,1700003971109,1734363709477],[(578,2834821024139)]⟩,
  ⟨9,[1272387543113,1306747281481,237641,335945,1480691261513,1515050999881,430153,462921,499785],[(4,2100)]⟩,
  ⟨13,[1272627396749,1306987135117,1348958423181,1451934877837,1481033973901,1515393712269,1623836330125],[(81936,2102),(147472,2104),(278544,2106),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩,
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1272388699440,1306748437808,1348691477808,1451770692912,1480694613296,1515054351664,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1272388700464,1306748438832,1348691478832,1451770693936,1480694614320,1515054352688,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨9,[1272387575881,1306747314249,237641,1446331523145,368713,1515050999881,430153,462921,499785],[(4,2110)]⟩,
  ⟨13,[1272627396749,1306987135117,1348991977613,1446707789965,1486294616205,1515427266701,1623869884557],[(81936,2112),(147472,2114),(278544,2116),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩
]

private def rows44 : Array Advice := #[
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1272388699440,1306748437808,1348691477808,1446334874928,1486130431280,1515054351664,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1272388700464,1306748438832,1348691478832,1446334875952,1486130432304,1515054352688,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨9,[1272387608649,1306747347017,237641,1446331523145,1480691261513,401481,430153,462921,499785],[(4,2120)]⟩,
  ⟨13,[1272627396749,1306987135117,1349025532045,1446741344397,1481101082765,1520654354573,1623903438989],[(81936,2122),(147472,2124),(278544,2126),(196624,1133595),(327696,1199131),(393232,1199195),(213008,1133595),(344080,1199131),(409616,1199195),(458768,1133595)]⟩,
  ⟨16,[463280,1272386304432,1306746042800,1341105781168,1446332479920,1480692218288,1515051956656,1623564892592,1693358111152,1727717849520],[]⟩,
  ⟨16,[1272388699440,1306748437808,1348691477808,1446334874928,1480694613296,1520490169648,1623569384752,1698059782448,1766779259184],[]⟩,
  ⟨16,[1272388700464,1306748438832,1348691478832,1446334875952,1480694614320,1520490170672,1623569385776,1732419520816,1766779259184],[]⟩,
  ⟨15,[1272388330767,1306748069135,1341107807503,297231,1446334506255,1480694244623,1515053982991,1550550411535,1584910149903],[(256,2130)]⟩,
  ⟨11,[1272386431083,1306746169451,1341105907819,1452003164267,1550560012395,1584919750763,1665644232811,1700003971179,1734363709547],[(4616,3030107963991)]⟩,
  ⟨15,[1272388330767,1306748069135,1341107807503,297231,1446334506255,1480694244623,1515053982991,1550550412559,1584910150927],[(256,2134)]⟩,
  ⟨10,[1272386432106,1306746170474,1341105908842,1486362902634,1550560013418,1584919751786,1665644232810,1700003971178,1734363709546],[(4616,3030107963989)]⟩,
  ⟨15,[1272388330767,1306748069135,1341107807503,297231,1446334506255,1480694244623,1515053982991,1550550413583,1584910151951],[(256,2138)]⟩,
  ⟨10,[1272386433130,1306746171498,1341105909866,1520722641002,1550560014442,1584919752810,1665644232810,1700003971178,1734363709546],[(2568,2961388487253)]⟩,
  ⟨5,[1306748069125,1341107807493,297221,1446334506245,1480694244613,1515053982981,1550550411525,1584910149893],[(258,2142)]⟩,
  ⟨6,[1411175776294,1446332601382,1480692339750,1515052078118,1550560007206,1584919745574,496678,529446],[(2,2144),(130,2146)]⟩,
  ⟨7,[496679,529447,563239,596007,628775,1411175776295,1446332601383,1480692339751,1515052078119],[]⟩,
  ⟨7,[496679,529447,563239,596007,1417410512071,1451770250439,1481034073287,1515393811655,1550558856391,1584918594759],[]⟩,
  ⟨5,[1306748069125,1341107807493,297221,1446334506245,1480694244613,1515053982981,1550550412549,1584910150917],[(258,2150)]⟩,
  ⟨6,[1411176824870,1446332601382,1480692339750,1515052078118,1550560007206,1584919745574,496678,529446],[(2,2152),(130,2154)]⟩,
  ⟨7,[496679,529447,563239,596007,628775,1411176824871,1446332601383,1480692339751,1515052078119],[]⟩,
  ⟨7,[496679,529447,563239,596007,1417410512071,1446707889351,1486129988807,1515427366087,1550558856391,1584918594759],[]⟩,
  ⟨5,[1306748069125,1341107807493,297221,1446334506245,1480694244613,1515053982981,1550550413573,1584910151941],[(258,2158)]⟩,
  ⟨6,[1411177873446,1446332601382,1480692339750,1515052078118,1550560007206,1584919745574,496678,529446],[(2,2160),(130,2162)]⟩
]

private def rows45 : Array Advice := #[
  ⟨7,[496679,529447,563239,596007,628775,1411177873447,1446332601383,1480692339751,1515052078119],[]⟩,
  ⟨7,[496679,529447,563239,596007,1417410512071,1446741443783,1481101182151,1520489727175,1550558856391,1584918594759],[]⟩,
  ⟨5,[1314564210725,1411175776293,1446332602405,1480692340773,1515052079141,1550560008229,1584919746597],[(2,2166),(130,2168)]⟩,
  ⟨7,[496679,529447,562215,1314564210727,1411175776295,1446332602407,1480692340775,1515052079143,1550560008231,1584919746599],[]⟩,
  ⟨6,[234534,297222,1446334506246,1480694244614,1515053982982,1550550411526,1584910149894,496678,529446],[(258,2170)]⟩,
  ⟨7,[496679,529447,563239,596007,1417410512039,1451770250407,1481034106023,1515393844391,1550558889127,1584918627495],[]⟩,
  ⟨5,[1314564210725,1411176824869,1446332602405,1480692340773,1515052079141,1550560008229,1584919746597],[(2,2174),(130,2176)]⟩,
  ⟨7,[496679,529447,562215,1314564210727,1411176824871,1446332602407,1480692340775,1515052079143,1550560008231,1584919746599],[]⟩,
  ⟨6,[234534,297222,1446334506246,1480694244614,1515053982982,1550550412550,1584910150918,496678,529446],[(258,2178)]⟩,
  ⟨7,[496679,529447,563239,596007,1417410512039,1446707922087,1486129988775,1515427398823,1550558889127,1584918627495],[]⟩,
  ⟨5,[1314564210725,1411177873445,1446332602405,1480692340773,1515052079141,1550560008229,1584919746597],[(2,2182),(130,2184)]⟩,
  ⟨7,[496679,529447,562215,1314564210727,1411177873447,1446332602407,1480692340775,1515052079143,1550560008231,1584919746599],[]⟩,
  ⟨6,[234534,297222,1446334506246,1480694244614,1515053982982,1550550413574,1584910151942,496678,529446],[(258,2186)]⟩,
  ⟨7,[496679,529447,563239,596007,1417410512039,1446741476519,1481101214887,1520489727143,1550558889127,1584918627495],[]⟩,
  ⟨5,[1348923949093,1411175776293,1446332603429,1480692341797,1515052080165,1550560009253,1584919747621],[(2,2190),(66,2192)]⟩,
  ⟨6,[496678,529446,562214,1348923949094,1411175776294,1446332603430,1480692341798,1515052080166,1550560009254,1584919747622],[]⟩,
  ⟨6,[230566,1417410512038,1451770250406,1481034138790,1515393877158,1550558921894,1584918660262,496678,529446],[(34,2194)]⟩,
  ⟨7,[297223,496679,529447,563239,596007,1446334506247,1480694244615,1515053982983,1550550411527,1584910149895],[]⟩,
  ⟨5,[1348923949093,1411176824869,1446332603429,1480692341797,1515052080165,1550560009253,1584919747621],[(2,2198),(66,2200)]⟩,
  ⟨6,[496678,529446,562214,1348923949094,1411176824870,1446332603430,1480692341798,1515052080166,1550560009254,1584919747622],[]⟩,
  ⟨6,[230566,1417410512038,1446707954854,1486129988774,1515427431590,1550558921894,1584918660262,496678,529446],[(34,2202)]⟩,
  ⟨7,[297223,496679,529447,563239,596007,1446334506247,1480694244615,1515053982983,1550550412551,1584910150919],[]⟩,
  ⟨5,[1348923949093,1411177873445,1446332603429,1480692341797,1515052080165,1550560009253,1584919747621],[(2,2206),(66,2208)]⟩,
  ⟨6,[496678,529446,562214,1348923949094,1411177873446,1446332603430,1480692341798,1515052080166,1550560009254,1584919747622],[]⟩
]

private def rows46 : Array Advice := #[
  ⟨6,[230566,1417410512038,1446741509286,1481101247654,1520489727142,1550558921894,1584918660262,496678,529446],[(34,2210)]⟩,
  ⟨7,[297223,496679,529447,563239,596007,1446334506247,1480694244615,1515053982983,1550550413575,1584910151943],[]⟩,
  ⟨2,[98338,131106,164866,197634],[(3,2214)]⟩,
  ⟨3,[164867,197635,231427,264195],[(1,2216),(17,2622)]⟩,
  ⟨4,[164868,197636,231428,264196,297988,330756,363524],[(1,2218)]⟩,
  ⟨5,[231461,264229],[(2,2220),(66,2306),(514,2316),(1026,2336),(2050,2356),(4098,2376),(8194,2396),(16386,2416),(578,2436),(1090,2440),(2114,2444),(4162,2448),(8258,2452),(16450,2456),(1538,662091),(2562,727627),(4610,2460),(8706,2470),(16898,2480),(3074,727691),(5122,2490),(9218,2500),(17410,2510),(6146,2520),(10242,2530),(18434,2540),(12290,860939),(20482,926475),(24578,926539),(1602,662091),(2626,727627),(4674,2550),(8770,2558),(16962,2566),(3138,727691),(5186,2574),(9282,2582),(17474,2590),(6210,2598),(10306,2606),(18498,2614),(12354,860939),(20546,926475),(24642,926539),(3586,662091),(5634,662091),(9730,662091),(17922,662091),(6658,727627),(10754,727627),(18946,727627),(12802,860939),(20994,926475),(25090,926539),(7170,727691),(11266,727691),(19458,727691),(13314,860939),(21506,926475),(25602,926539),(14338,860939),(22530,926475),(26626,926539),(28674,860939)]⟩,
  ⟨6,[231462,264230,496678,529446,562214],[(514,2222),(1026,2224),(2050,2226),(4098,2228),(8194,2230),(16386,2232),(1538,662093),(2562,727629),(4610,2234),(8706,2242),(16898,2250),(3074,727693),(5122,2258),(9218,2266),(17410,2274),(6146,2282),(10242,2290),(18434,2298),(12290,860941),(20482,926477),(24578,926541),(3586,662093),(5634,662093),(9730,662093),(17922,662093),(6658,727629),(10754,727629),(18946,727629),(12802,860941),(20994,926477),(25090,926541),(7170,727693),(11266,727693),(19458,727693),(13314,860941),(21506,926477),(25602,926541),(14338,860941),(22530,926477),(26626,926541),(28674,860941)]⟩,
  ⟨10,[1342178534506,1376538272874,1516124709994,1550484448362,1584844186730],[(35336,727637),(68104,727637),(133640,727637),(264712,727637),(526856,727637),(98824,3240624134741),(164360,3240624134741),(295432,3240624134741),(557576,3240624134741),(197128,3309343611477),(328200,3309343611477),(590344,3309343611477),(393736,3378063088213),(655880,3378063088213),(786952,1192533),(100360,3240633113301),(165896,3240633113301),(296968,3240633113301),(559112,3240633113301),(198664,3309352590037),(329736,3309352590037),(591880,3309352590037),(395272,3378072066773),(657416,3378072066773),(788488,3448930048725),(229384,1059797),(360456,1059797),(622600,1059797),(425992,1125333),(688136,1125333),(819208,1258645),(458760,1125397),(720904,1125397),(851976,1258645),(917512,1258645)]⟩,
  ⟨9,[1342178535529,1376538273897,1516124711017,1550484449385,1584844187753],[(35848,727699),(68616,727699),(134152,727699),(265224,727699),(527368,727699),(99336,3240624134803),(164872,3240624134803),(295944,3240624134803),(558088,3240624134803),(197640,3309343611539),(328712,3309343611539),(590856,3309343611539),(394248,3378063088275),(656392,3378063088275),(787464,1192595),(100360,3240633178835),(165896,3240633178835),(296968,3240633178835),(559112,3240633178835),(198664,3309352655571),(329736,3309352655571),(591880,3309352655571),(395272,3378072132307),(657416,3378072132307),(788488,3448930048723),(229384,1059795),(360456,1059795),(622600,1059795),(425992,1125331),(688136,1125331),(819208,1258643),(458760,1125395),(720904,1125395),(851976,1258643),(917512,1258643)]⟩,
  ⟨9,[1342178536553,1376538274921,1516124712041,1550484450409,1584844188777],[(35848,727699),(68616,727699),(134152,727699),(265224,727699),(527368,727699),(99336,3240633244307),(164872,3240633244307),(295944,3240633244307),(558088,3240633244307),(197640,3309352721043),(328712,3309352721043),(590856,3309352721043),(394248,3378072197779),(656392,3378072197779),(787464,3448930048659),(100360,3240624134867),(165896,3240624134867),(296968,3240624134867),(559112,3240624134867),(198664,3309343611603),(329736,3309343611603),(591880,3309343611603),(395272,3378063088339),(657416,3378063088339),(788488,1192659),(229384,1059795),(360456,1059795),(622600,1059795),(425992,1125331),(688136,1125331),(819208,1258643),(458760,1125395),(720904,1125395),(851976,1258643),(917512,1258643)]⟩,
  ⟨13,[1342178537613,1376538275981,1411971756173,1446331494541,1480691232909],[(53264,926491),(86032,926491),(151568,926491),(282640,926491),(544784,926491),(102416,3240624136987),(167952,3240624136987),(299024,3240624136987),(561168,3240624136987),(200720,3309343613723),(331792,3309343613723),(593936,3309343613723),(397328,3378063090459),(659472,3378063090459),(790544,1192731),(114704,3240633312155),(180240,3240633312155),(311312,3240633312155),(573456,3240633312155),(213008,3309352788891),(344080,3309352788891),(606224,3309352788891),(409616,3378072265627),(671760,3378072265627),(802832,3448930050971),(229392,1059803),(360464,1059803),(622608,1059803),(426000,1125339),(688144,1125339),(819216,1258651),(458768,1125403),(720912,1125403),(851984,1258651),(917520,1258651)]⟩,
  ⟨12,[1342178538636,1376538277004,1411971757196,1446331495564,1480691233932],[(57360,926553),(90128,926553),(155664,926553),(286736,926553),(548880,926553),(106512,3240624137049),(172048,3240624137049),(303120,3240624137049),(565264,3240624137049),(204816,3309343613785),(335888,3309343613785),(598032,3309343613785),(401424,3378063090521),(663568,3378063090521),(794640,1192793),(114704,3240633377689),(180240,3240633377689),(311312,3240633377689),(573456,3240633377689),(213008,3309352854425),(344080,3309352854425),(606224,3309352854425),(409616,3378072331161),(671760,3378072331161),(802832,3448930050969),(229392,1059801),(360464,1059801),(622608,1059801),(426000,1125337),(688144,1125337),(819216,1258649),(458768,1125401),(720912,1125401),(851984,1258649),(917520,1258649)]⟩,
  ⟨12,[1342178539660,1376538278028,1411971758220,1446331496588,1480691234956],[(57360,926553),(90128,926553),(155664,926553),(286736,926553),(548880,926553),(106512,3240633443161),(172048,3240633443161),(303120,3240633443161),(565264,3240633443161),(204816,3309352919897),(335888,3309352919897),(598032,3309352919897),(401424,3378072396633),(663568,3378072396633),(794640,3448930050905),(114704,3240624137113),(180240,3240624137113),(311312,3240624137113),(573456,3240624137113),(213008,3309343613849),(344080,3309343613849),(606224,3309343613849),(409616,3378063090585),(671760,3378063090585),(802832,1192857),(229392,1059801),(360464,1059801),(622608,1059801),(426000,1125337),(688144,1125337),(819216,1258649),(458768,1125401),(720912,1125401),(851984,1258649),(917520,1258649)]⟩,
  ⟨7,[1415598572615,1446638551111,1480998289479,1518576075847,1550892171335,1585251909703,1724836217927],[(33028,2236),(65796,2238),(131332,2240),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1415227621551,1446332580015,1480692318383,1518306836655,1550485536943,1584845275311,1657054168239,1724465266863,1760133383343],[]⟩,
  ⟨15,[1415227622575,1446332581039,1480692319407,1518306837679,1550485537967,1584845276335,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨7,[1415632127047,1446638551111,1480998289479,1516565987399,1552935814215,1585285464135,1724869772359],[(33028,2244),(65796,2246),(131332,2248),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1415227621551,1446332580015,1480692318383,1516125798575,1552666575023,1584845275311,1657054168239,1724465266863,1760133383343],[]⟩,
  ⟨15,[1415227622575,1446332581039,1480692319407,1516125799599,1552666576047,1584845276335,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨7,[1415665681479,1446638551111,1480998289479,1516599541831,1550959280199,1587295552583,1724903326791],[(33028,2252),(65796,2254),(131332,2256),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1415227621551,1446332580015,1480692318383,1516125798575,1550485536943,1587026313391,1657054168239,1724465266863,1760133383343],[]⟩
]

private def rows47 : Array Advice := #[
  ⟨15,[1415227622575,1446332581039,1480692319407,1516125799599,1550485537967,1587026314415,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨7,[1412312367175,1449958310983,1481031843911,1518609630279,1550892171335,1585251909703,1724836217927],[(33028,2260),(65796,2262),(131332,2264),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1411972841647,1449587359919,1480692318383,1518306836655,1550485536943,1584845275311,1657054168239,1724465266863,1760133383343],[]⟩,
  ⟨15,[1411972842671,1449587360943,1480692319407,1518306837679,1550485537967,1584845276335,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨7,[1412312367175,1449991865415,1481031843911,1516565987399,1552969368647,1585285464135,1724869772359],[(33028,2268),(65796,2270),(131332,2272),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1411972841647,1449587359919,1480692318383,1516125798575,1552666575023,1584845275311,1657054168239,1724465266863,1760133383343],[]⟩,
  ⟨15,[1411972842671,1449587360943,1480692319407,1516125799599,1552666576047,1584845276335,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨7,[1412312367175,1450025419847,1481031843911,1516599541831,1550959280199,1587329107015,1724903326791],[(33028,2276),(65796,2278),(131332,2280),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1411972841647,1449587359919,1480692318383,1516125798575,1550485536943,1587026313391,1657054168239,1724465266863,1760133383343],[]⟩,
  ⟨15,[1411972842671,1449587360943,1480692319407,1516125799599,1550485537967,1587026314415,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨7,[1412345921607,1446705659975,1484318049351,1518643184711,1550892171335,1585251909703,1724836217927],[(33028,2284),(65796,2286),(131332,2288),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1411972841647,1446332580015,1483947098287,1518306836655,1550485536943,1584845275311,1657054168239,1724465266863,1760133383343],[]⟩,
  ⟨15,[1411972842671,1446332581039,1483947099311,1518306837679,1550485537967,1584845276335,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨7,[1412345921607,1446705659975,1484351603783,1516565987399,1553002923079,1585285464135,1724869772359],[(33028,2292),(65796,2294),(131332,2296),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1411972841647,1446332580015,1483947098287,1516125798575,1552666575023,1584845275311,1657054168239,1724465266863,1760133383343],[]⟩,
  ⟨15,[1411972842671,1446332581039,1483947099311,1516125799599,1552666576047,1584845276335,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨7,[1412345921607,1446705659975,1484385158215,1516599541831,1550959280199,1587362661447,1724903326791],[(33028,2300),(65796,2302),(131332,2304),(98308,1059791),(163844,1125327),(196612,1125391),(98564,1059791),(164100,1125327),(196868,1125391),(229380,1059791)]⟩,
  ⟨15,[264431,1411971621103,1446331359471,1480691097839,1516124578031,1550484316399,1584844054767,1654669779183,1689029517551,1724462997743],[]⟩,
  ⟨15,[1411972841647,1446332580015,1483947098287,1516125798575,1550485536943,1587026313391,1657054168239,1724465266863,1760133383343],[]⟩
]

private def rows48 : Array Advice := #[
  ⟨15,[1411972842671,1446332581039,1483947099311,1516125799599,1550485537967,1587026314415,1691413906607,1724465267887,1760133383343],[]⟩,
  ⟨15,[197807,1411972634799,1446332373167,1480692111535,1516125591727,1550485330095,1584845068463],[(32,2308),(160,2310),(288,2312),(65568,2314),(416,528863),(65696,3309677056479),(65824,3309677056543),(65952,528863)]⟩,
  ⟨16,[197808,572592,605360,638128,1411972634800,1446332373168,1480692111536,1516125591728,1550485330096,1584845068464],[]⟩,
  ⟨6,[244902,264230,529446,572582,605350,1411972840614,1446332578982,1480692317350,1516125797542,1550485535910,1584845274278],[]⟩,
  ⟨6,[231462,277670,529446,572582,605350,1411972873382,1446332611750,1480692350118,1516125830310,1550485568678,1584845307046],[]⟩,
  ⟨16,[202224,572592,605360,1342178530800,1376538269168,1411971749360,1446331487728,1480691226096,1516124706288,1550484444656,1584844183024],[]⟩,
  ⟨6,[231462,264230,300070,1516126901286,1550486639654,1584846378022,496678,529446],[(2,2318),(1026,2320),(2050,2328),(3074,727693)]⟩,
  ⟨10,[1342178501738,1376538240106,1516124677226,1550484415594,1584844153962],[(35336,727637),(68104,727637),(133640,727637),(264712,727637),(526856,727637),(98824,993877),(164360,993877),(295432,993877),(557576,993877),(197128,1059413),(328200,1059413),(590344,1059413),(393736,3380210571861),(655880,3380210571861),(786952,3448930048597),(100360,3240624134869),(165896,3240624134869),(296968,3240624134869),(559112,3240624134869),(198664,3309343611605),(329736,3309343611605),(591880,3309343611605),(395272,3380217453269),(657416,3380217453269),(788488,3448936930005),(229384,1059797),(360456,1059797),(622600,1059797),(425992,1193045),(688136,1258581),(819208,1258645),(458760,1193045),(720904,1258581),(851976,1258645),(917512,1193045)]⟩,
  ⟨7,[1412312367175,1446637502535,1481031843911,1620581549127,1654941287495,1690408322119,1724768060487],[(4356,2322),(8452,2324),(16644,2326),(12292,860943),(20484,926479),(24580,926543),(12548,860943),(20740,926479),(24836,926543),(28676,860943)]⟩,
  ⟨12,[264428,1411971621100,1446331359468,1480691097836,1550484316396,1584844054764,1620310040812,1654669779180,1690103259372,1724462997740],[]⟩,
  ⟨12,[1414153876620,1449587356812,1480692315276,1553974984844,1620312306828,1654672045196,1690105525388,1724465263756,1760133415052],[]⟩,
  ⟨12,[1414153877644,1449587357836,1480692316300,1588334723212,1620312307852,1654672046220,1690105526412,1724465264780,1760133415052],[]⟩,
  ⟨7,[1412345921607,1446705659975,1480997240903,1620581549127,1654941287495,1690441876551,1724801614919],[(4356,2330),(8452,2332),(16644,2334),(12292,860943),(20484,926479),(24580,926543),(12548,860943),(20740,926479),(24836,926543),(28676,860943)]⟩,
  ⟨12,[264428,1411971621100,1446331359468,1480691097836,1550484316396,1584844054764,1620310040812,1654669779180,1690103259372,1724462997740],[]⟩,
  ⟨12,[1414153876620,1446332576908,1483947095180,1553974984844,1620312306828,1654672045196,1690105525388,1724465263756,1760133415052],[]⟩,
  ⟨12,[1414153877644,1446332577932,1483947096204,1588334723212,1620312307852,1654672046220,1690105526412,1724465264780,1760133415052],[]⟩,
  ⟨6,[231462,264230,332838,1516126934054,1550486672422,1584846410790,496678,529446],[(2,2338),(514,2340),(2050,2348),(2562,727629)]⟩,
  ⟨9,[1342178502761,1376538241129,1516124678249,1550484416617,1584844154985],[(35848,727699),(68616,727699),(134152,727699),(265224,727699),(527368,727699),(99336,993939),(164872,993939),(295944,993939),(558088,993939),(197640,1059475),(328712,1059475),(590856,1059475),(394248,3380210571923),(656392,3380210571923),(787464,3448930048659),(100360,3240624134867),(165896,3240624134867),(296968,3240624134867),(559112,3240624134867),(198664,3309343611603),(329736,3309343611603),(591880,3309343611603),(395272,3380217518803),(657416,3380217518803),(788488,3448936995539),(229384,1059795),(360456,1059795),(622600,1059795),(425992,1193043),(688136,1258579),(819208,1258643),(458760,1193043),(720904,1258579),(851976,1258643),(917512,1193043)]⟩,
  ⟨7,[1412311318599,1446638551111,1480998289479,1620615103559,1654974841927,1690374767687,1724734506055],[(4356,2342),(8452,2344),(16644,2346),(12292,860943),(20484,926479),(24580,926543),(12548,860943),(20740,926479),(24836,926543),(28676,860943)]⟩,
  ⟨12,[264428,1411971621100,1446331359468,1480691097836,1550484316396,1584844054764,1620310040812,1654669779180,1690103259372,1724462997740],[]⟩,
  ⟨12,[1415227618444,1448513614988,1480692315276,1553974984844,1620312306828,1654672045196,1690105525388,1724465263756,1760133415052],[]⟩,
  ⟨12,[1415227619468,1448513616012,1480692316300,1588334723212,1620312307852,1654672046220,1690105526412,1724465264780,1760133415052],[]⟩,
  ⟨7,[1412345921607,1446705659975,1481030795335,1620615103559,1654974841927,1690441876551,1724801614919],[(4356,2350),(8452,2352),(16644,2354),(12292,860943),(20484,926479),(24580,926543),(12548,860943),(20740,926479),(24836,926543),(28676,860943)]⟩,
  ⟨12,[264428,1411971621100,1446331359468,1480691097836,1550484316396,1584844054764,1620310040812,1654669779180,1690103259372,1724462997740],[]⟩
]

private def rows49 : Array Advice := #[
  ⟨12,[1411972838540,1448513614988,1483947095180,1553974984844,1620312306828,1654672045196,1690105525388,1724465263756,1760133415052],[]⟩,
  ⟨12,[1411972839564,1448513616012,1483947096204,1588334723212,1620312307852,1654672046220,1690105526412,1724465264780,1760133415052],[]⟩,
  ⟨6,[231462,264230,365606,1516126966822,1550486705190,1584846443558,496678,529446],[(2,2358),(514,2360),(1026,2368),(1538,662093)]⟩,
  ⟨9,[1342178503785,1376538242153,1516124679273,1550484417641,1584844156009],[(35848,727699),(68616,727699),(134152,727699),(265224,727699),(527368,727699),(99336,3240624134803),(164872,3240624134803),(295944,3240624134803),(558088,3240624134803),(197640,3309343611539),(328712,3309343611539),(590856,3309343611539),(394248,3380217584275),(656392,3380217584275),(787464,3448937061011),(100360,994003),(165896,994003),(296968,994003),(559112,994003),(198664,1059539),(329736,1059539),(591880,1059539),(395272,3380210571987),(657416,3380210571987),(788488,3448930048723),(229384,1059795),(360456,1059795),(622600,1059795),(425992,1193043),(688136,1258579),(819208,1258643),(458760,1193043),(720904,1258579),(851976,1258643),(917512,1193043)]⟩,
  ⟨7,[1412344873031,1446638551111,1480998289479,1620648657991,1655008396359,1690374767687,1724734506055],[(4356,2362),(8452,2364),(16644,2366),(12292,860943),(20484,926479),(24580,926543),(12548,860943),(20740,926479),(24836,926543),(28676,860943)]⟩,
  ⟨12,[264428,1411971621100,1446331359468,1480691097836,1550484316396,1584844054764,1620310040812,1654669779180,1690103259372,1724462997740],[]⟩,
  ⟨12,[1415227618444,1446332576908,1482873353356,1553974984844,1620312306828,1654672045196,1690105525388,1724465263756,1760133415052],[]⟩,
  ⟨12,[1415227619468,1446332577932,1482873354380,1588334723212,1620312307852,1654672046220,1690105526412,1724465264780,1760133415052],[]⟩,
  ⟨7,[1412312367175,1446704611399,1481031843911,1620648657991,1655008396359,1690408322119,1724768060487],[(4356,2370),(8452,2372),(16644,2374),(12292,860943),(20484,926479),(24580,926543),(12548,860943),(20740,926479),(24836,926543),(28676,860943)]⟩,
  ⟨12,[264428,1411971621100,1446331359468,1480691097836,1550484316396,1584844054764,1620310040812,1654669779180,1690103259372,1724462997740],[]⟩,
  ⟨12,[1411972838540,1449587356812,1482873353356,1553974984844,1620312306828,1654672045196,1690105525388,1724465263756,1760133415052],[]⟩,
  ⟨12,[1411972839564,1449587357836,1482873354380,1588334723212,1620312307852,1654672046220,1690105526412,1724465264780,1760133415052],[]⟩,
  ⟨6,[231462,264230,1411975091238,1446334829606,1480694567974,398374,496678,529446],[(2,2378),(8194,2380),(16386,2388),(24578,926541)]⟩,
  ⟨13,[1342178504845,1376538243213,1411971723405,1446331461773,1480691200141],[(53264,926491),(86032,926491),(151568,926491),(282640,926491),(544784,926491),(102416,994075),(167952,994075),(299024,994075),(561168,994075),(200720,1059611),(331792,1059611),(593936,1059611),(397328,3380210574107),(659472,3380210574107),(790544,3448930050843),(114704,3240624137115),(180240,3240624137115),(311312,3240624137115),(573456,3240624137115),(213008,3309343613851),(344080,3309343613851),(606224,3309343613851),(409616,3380217652123),(671760,3380217652123),(802832,3448937128859),(229392,1059803),(360464,1059803),(622608,1059803),(426000,1193051),(688144,1258587),(819216,1258651),(458768,1193051),(720912,1258587),(851984,1258651),(917520,1193051)]⟩,
  ⟨7,[1516565987399,1550891122759,1585285464135,1620683260999,1655042999367,1690510033991,1724869772359],[(772,2382),(1284,2384),(2308,2386),(1540,662095),(2564,727631),(3076,727695),(1796,662095),(2820,727631),(3332,727695),(3588,662095)]⟩,
  ⟨9,[264425,1446331359465,1480691097833,1516124578025,1550484316393,1584844054761,1620310040809,1654669779177,1690103259369,1724462997737],[]⟩,
  ⟨9,[1450895769705,1517233088617,1552666568809,1584845269097,1620312303721,1654672042089,1690105522281,1724465260649,1760133415017],[]⟩,
  ⟨9,[1485255508073,1517233089641,1552666569833,1584845270121,1620312304745,1654672043113,1690105523305,1724465261673,1760133415017],[]⟩,
  ⟨7,[1516599541831,1550959280199,1585250861127,1620683260999,1655042999367,1690543588423,1724903326791],[(772,2390),(1284,2392),(2308,2394),(1540,662095),(2564,727631),(3076,727695),(1796,662095),(2820,727631),(3332,727695),(3588,662095)]⟩,
  ⟨9,[264425,1446331359465,1480691097833,1516124578025,1550484316393,1584844054761,1620310040809,1654669779177,1690103259369,1724462997737],[]⟩,
  ⟨9,[1450895769705,1517233088617,1550485530729,1587026307177,1620312303721,1654672042089,1690105522281,1724465260649,1760133415017],[]⟩,
  ⟨9,[1485255508073,1517233089641,1550485531753,1587026308201,1620312304745,1654672043113,1690105523305,1724465261673,1760133415017],[]⟩,
  ⟨6,[231462,264230,1411975124006,1446334862374,1480694600742,431142,496678,529446],[(2,2398),(4098,2400),(16386,2408),(20482,926477)]⟩,
  ⟨12,[1342178505868,1376538244236,1411971724428,1446331462796,1480691201164],[(57360,926553),(90128,926553),(155664,926553),(286736,926553),(548880,926553),(106512,994137),(172048,994137),(303120,994137),(565264,994137),(204816,1059673),(335888,1059673),(598032,1059673),(401424,3380210574169),(663568,3380210574169),(794640,3448930050905),(114704,3240624137113),(180240,3240624137113),(311312,3240624137113),(573456,3240624137113),(213008,3309343613849),(344080,3309343613849),(606224,3309343613849),(409616,3380217717657),(671760,3380217717657),(802832,3448937194393),(229392,1059801),(360464,1059801),(622608,1059801),(426000,1193049),(688144,1258585),(819216,1258649),(458768,1193049),(720912,1258585),(851984,1258649),(917520,1193049)]⟩
]

private def rows50 : Array Advice := #[
  ⟨7,[1516564938823,1550892171335,1585251909703,1620716815431,1655076553799,1690476479559,1724836217927],[(772,2402),(1284,2404),(2308,2406),(1540,662095),(2564,727631),(3076,727695),(1796,662095),(2820,727631),(3332,727695),(3588,662095)]⟩,
  ⟨9,[264425,1446331359465,1480691097833,1516124578025,1550484316393,1584844054761,1620310040809,1654669779177,1690103259369,1724462997737],[]⟩,
  ⟨9,[1450895769705,1518306830441,1551592826985,1584845269097,1620312303721,1654672042089,1690105522281,1724465260649,1760133415017],[]⟩,
  ⟨9,[1485255508073,1518306831465,1551592828009,1584845270121,1620312304745,1654672043113,1690105523305,1724465261673,1760133415017],[]⟩,
  ⟨7,[1516599541831,1550959280199,1585284415559,1620716815431,1655076553799,1690543588423,1724903326791],[(772,2410),(1284,2412),(2308,2414),(1540,662095),(2564,727631),(3076,727695),(1796,662095),(2820,727631),(3332,727695),(3588,662095)]⟩,
  ⟨9,[264425,1446331359465,1480691097833,1516124578025,1550484316393,1584844054761,1620310040809,1654669779177,1690103259369,1724462997737],[]⟩,
  ⟨9,[1450895769705,1516125792361,1551592826985,1587026307177,1620312303721,1654672042089,1690105522281,1724465260649,1760133415017],[]⟩,
  ⟨9,[1485255508073,1516125793385,1551592828009,1587026308201,1620312304745,1654672043113,1690105523305,1724465261673,1760133415017],[]⟩,
  ⟨6,[231462,264230,1411975156774,1446334895142,1480694633510,463910,496678,529446],[(2,2418),(4098,2420),(8194,2428),(12290,860941)]⟩,
  ⟨12,[1342178506892,1376538245260,1411971725452,1446331463820,1480691202188],[(57360,926553),(90128,926553),(155664,926553),(286736,926553),(548880,926553),(106512,3240624137049),(172048,3240624137049),(303120,3240624137049),(565264,3240624137049),(204816,3309343613785),(335888,3309343613785),(598032,3309343613785),(401424,3380217783129),(663568,3380217783129),(794640,3448937259865),(114704,994201),(180240,994201),(311312,994201),(573456,994201),(213008,1059737),(344080,1059737),(606224,1059737),(409616,3380210574233),(671760,3380210574233),(802832,3448930050969),(229392,1059801),(360464,1059801),(622608,1059801),(426000,1193049),(688144,1258585),(819216,1258649),(458768,1193049),(720912,1258585),(851984,1258649),(917520,1193049)]⟩,
  ⟨7,[1516598493255,1550892171335,1585251909703,1620750369863,1655110108231,1690476479559,1724836217927],[(772,2422),(1284,2424),(2308,2426),(1540,662095),(2564,727631),(3076,727695),(1796,662095),(2820,727631),(3332,727695),(3588,662095)]⟩,
  ⟨9,[264425,1446331359465,1480691097833,1516124578025,1550484316393,1584844054761,1620310040809,1654669779177,1690103259369,1724462997737],[]⟩,
  ⟨9,[1450895769705,1518306830441,1550485530729,1585952565353,1620312303721,1654672042089,1690105522281,1724465260649,1760133415017],[]⟩,
  ⟨9,[1485255508073,1518306831465,1550485531753,1585952566377,1620312304745,1654672043113,1690105523305,1724465261673,1760133415017],[]⟩,
  ⟨7,[1516565987399,1550958231623,1585285464135,1620750369863,1655110108231,1690510033991,1724869772359],[(772,2430),(1284,2432),(2308,2434),(1540,662095),(2564,727631),(3076,727695),(1796,662095),(2820,727631),(3332,727695),(3588,662095)]⟩,
  ⟨9,[264425,1446331359465,1480691097833,1516124578025,1550484316393,1584844054761,1620310040809,1654669779177,1690103259369,1724462997737],[]⟩,
  ⟨9,[1450895769705,1516125792361,1552666568809,1585952565353,1620312303721,1654672042089,1690105522281,1724465260649,1760133415017],[]⟩,
  ⟨9,[1485255508073,1516125793385,1552666569833,1585952566377,1620312304745,1654672043113,1690105523305,1724465261673,1760133415017],[]⟩,
  ⟨15,[197807,1342210942127,1376570680495,1411972634799,1446332373167,1480692111535,1516125591727,1550485330095,1584845068463],[(32,2438)]⟩,
  ⟨10,[1342217299050,1376577037418,1414320423018,1516124677226,1550484415594,1584844153962,1665542455402,1699902193770,1734261932138],[(2120,2961384221077)]⟩,
  ⟨15,[197807,1342210943151,1376570681519,1411972634799,1446332373167,1480692111535,1516125591727,1550485330095,1584845068463],[(32,2442)]⟩,
  ⟨9,[1342217300073,1376577038441,1448680161385,1516124678249,1550484416617,1584844154985,1665542455401,1699902193769,1734261932137],[(2120,2961384221075)]⟩,
  ⟨15,[197807,1342210944175,1376570682543,1411972634799,1446332373167,1480692111535,1516125591727,1550485330095,1584845068463],[(32,2446)]⟩,
  ⟨9,[1342217301097,1376577039465,1483039899753,1516124679273,1550484417641,1584844156009,1665542455401,1699902193769,1734261932137],[(1096,2892664744339)]⟩
]

private def rows51 : Array Advice := #[
  ⟨15,[197807,1342210977967,1376570716335,1411972634799,1446332373167,1480692111535,1516125591727,1550485330095,1584845068463],[(32,2450)]⟩,
  ⟨13,[1342217302157,1376577040525,1411971723405,1446331461773,1480691200141,1517399638157,1665542455437,1699902193805,1734261932173],[(16464,3169690134939)]⟩,
  ⟨15,[197807,1342210978991,1376570717359,1411972634799,1446332373167,1480692111535,1516125591727,1550485330095,1584845068463],[(32,2454)]⟩,
  ⟨12,[1342217303180,1376577041548,1411971724428,1446331462796,1480691201164,1551759376524,1665542455436,1699902193804,1734261932172],[(16464,3169690134937)]⟩,
  ⟨15,[197807,1342210980015,1376570718383,1411972634799,1446332373167,1480692111535,1516125591727,1550485330095,1584845068463],[(32,2458)]⟩,
  ⟨12,[1342217304204,1376577042572,1411971725452,1446331463820,1480691202188,1586119114892,1665542455436,1699902193804,1734261932172],[(8272,3100970658201)]⟩,
  ⟨6,[231462,264230,300070,1446334829606,1480694567974,398374,1550486639654,1584846378022,496678],[(2,2462)]⟩,
  ⟨7,[1414524830791,1446637502535,1480997240903,1517502334023,1550891122759,1585250861127,1620683260999],[(65796,2464),(131332,2466),(262404,2468),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩,
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩,
  ⟨16,[1414153880784,1446332581072,1480692319440,1517233095888,1550485538000,1584845276368,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1414153881808,1446332582096,1480692320464,1517233096912,1550485539024,1584845277392,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,300070,1446334862374,1480694600742,1516126901286,431142,1584846378022,496678],[(2,2472)]⟩,
  ⟨7,[1414558385223,1446637502535,1480997240903,1516564938823,1551862072391,1585284415559,1620716815431],[(65796,2474),(131332,2476),(262404,2478),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩,
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩,
  ⟨16,[1414153880784,1446332581072,1480692319440,1516125799632,1551592834256,1584845276368,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1414153881808,1446332582096,1480692320464,1516125800656,1551592835280,1584845277392,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,300070,1446334895142,1480694633510,1516126901286,1550486639654,463910,496678],[(2,2482)]⟩,
  ⟨7,[1414591939655,1446637502535,1480997240903,1516598493255,1550958231623,1586221810759,1620750369863],[(65796,2484),(131332,2486),(262404,2488),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩,
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩,
  ⟨16,[1414153880784,1446332581072,1480692319440,1516125799632,1550485538000,1585952572624,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1414153881808,1446332582096,1480692320464,1516125800656,1550485539024,1585952573648,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,1411975091238,332838,1480694567974,398374,1550486672422,1584846410790,496678],[(2,2492)]⟩,
  ⟨7,[1412311318599,1448884569159,1481030795335,1517535888455,1550891122759,1585250861127,1620683260999],[(65796,2494),(131332,2496),(262404,2498),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩,
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩
]

private def rows52 : Array Advice := #[
  ⟨16,[1411972842704,1448513619152,1480692319440,1517233095888,1550485538000,1584845276368,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1411972843728,1448513620176,1480692320464,1517233096912,1550485539024,1584845277392,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,1411975124006,332838,1480694600742,1516126934054,431142,1584846410790,496678],[(2,2502)]⟩,
  ⟨7,[1412311318599,1448918123591,1481030795335,1516564938823,1551895626823,1585284415559,1620716815431],[(65796,2504),(131332,2506),(262404,2508),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩,
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩,
  ⟨16,[1411972842704,1448513619152,1480692319440,1516125799632,1551592834256,1584845276368,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1411972843728,1448513620176,1480692320464,1516125800656,1551592835280,1584845277392,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,1411975156774,332838,1480694633510,1516126934054,1550486672422,463910,496678],[(2,2512)]⟩,
  ⟨7,[1412311318599,1448951678023,1481030795335,1516598493255,1550958231623,1586255365191,1620750369863],[(65796,2514),(131332,2516),(262404,2518),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩,
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩,
  ⟨16,[1411972842704,1448513619152,1480692319440,1516125799632,1550485538000,1585952572624,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1411972843728,1448513620176,1480692320464,1516125800656,1550485539024,1585952573648,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,1411975091238,1446334829606,365606,398374,1550486705190,1584846443558,496678],[(2,2522)]⟩,
  ⟨7,[1412344873031,1446704611399,1483244307527,1517569442887,1550891122759,1585250861127,1620683260999],[(65796,2524),(131332,2526),(262404,2528),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩,
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩,
  ⟨16,[1411972842704,1446332581072,1482873357520,1517233095888,1550485538000,1584845276368,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1411972843728,1446332582096,1482873358544,1517233096912,1550485539024,1584845277392,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,1411975124006,1446334862374,365606,1516126966822,431142,1584846443558,496678],[(2,2532)]⟩,
  ⟨7,[1412344873031,1446704611399,1483277861959,1516564938823,1551929181255,1585284415559,1620716815431],[(65796,2534),(131332,2536),(262404,2538),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩,
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩,
  ⟨16,[1411972842704,1446332581072,1482873357520,1516125799632,1551592834256,1584845276368,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1411972843728,1446332582096,1482873358544,1516125800656,1551592835280,1584845277392,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,1411975156774,1446334895142,365606,1516126966822,1550486705190,463910,496678],[(2,2542)]⟩,
  ⟨7,[1412344873031,1446704611399,1483311416391,1516598493255,1550958231623,1586288919623,1620750369863],[(65796,2544),(131332,2546),(262404,2548),(196612,1127439),(327684,1192975),(393220,1193039),(196868,1127439),(327940,1192975),(393476,1193039),(458756,1127439)]⟩
]

private def rows53 : Array Advice := #[
  ⟨16,[264432,1411971621104,1446331359472,1480691097840,1516124578032,1550484316400,1584844054768,1620310040816,1690103259376,1724462997744],[]⟩,
  ⟨16,[1411972842704,1446332581072,1482873357520,1516125799632,1550485538000,1585952572624,1620312310992,1691413906640,1760133383376],[]⟩,
  ⟨16,[1411972843728,1446332582096,1482873358544,1516125800656,1550485539024,1585952573648,1620312312016,1725773645008,1760133383376],[]⟩,
  ⟨6,[231462,264230,300070,1446334829606,1480694567974,398374,1550486639654,1584846378022],[(34,2552)]⟩,
  ⟨7,[1414524830791,1446637667399,1480997405767,1517502334023,1550891287623,1585251025991,1621530640455,1655890378823],[(4,2554),(260,2556)]⟩,
  ⟨8,[564296,597064,629832,1414524830792,1446637667400,1480997405768,1517502334024,1550891287624,1585251025992],[]⟩,
  ⟨8,[564296,597064,1414524831976,1446637504744,1480997243112,1517502335208,1550891124968,1585250863336,1621518977256,1655878715624],[]⟩,
  ⟨6,[231462,264230,300070,1446334862374,1480694600742,1516126901286,431142,1584846378022],[(34,2560)]⟩,
  ⟨7,[1414558385223,1446637667399,1480997405767,1516565103687,1551862072391,1585284580423,1621531689031,1655891427399],[(4,2562),(260,2564)]⟩,
  ⟨8,[564296,597064,629832,1414558385224,1446637667400,1480997405768,1516565103688,1551862072392,1585284580424],[]⟩,
  ⟨8,[564296,597064,1414558386408,1446637504744,1480997243112,1516564941032,1551862073576,1585284417768,1621518977256,1655878715624],[]⟩,
  ⟨6,[231462,264230,300070,1446334895142,1480694633510,1516126901286,1550486639654,463910],[(34,2568)]⟩,
  ⟨7,[1414591939655,1446637667399,1480997405767,1516598658119,1550958396487,1586221810759,1621532737607,1655892475975],[(4,2570),(260,2572)]⟩,
  ⟨8,[564296,597064,629832,1414591939656,1446637667400,1480997405768,1516598658120,1550958396488,1586221810760],[]⟩,
  ⟨8,[564296,597064,1414591940840,1446637504744,1480997243112,1516598495464,1550958233832,1586221811944,1621518977256,1655878715624],[]⟩,
  ⟨6,[231462,264230,1411975091238,332838,1480694567974,398374,1550486672422,1584846410790],[(34,2576)]⟩,
  ⟨7,[1412311483463,1448884569159,1481030960199,1517535888455,1550891287623,1585251025991,1621530640455,1655890378823],[(4,2578),(260,2580)]⟩,
  ⟨8,[564296,597064,629832,1412311483464,1448884569160,1481030960200,1517535888456,1550891287624,1585251025992],[]⟩,
  ⟨8,[564296,597064,1412311320808,1448884570344,1481030797544,1517535889640,1550891124968,1585250863336,1621518977256,1655878715624],[]⟩,
  ⟨6,[231462,264230,1411975124006,332838,1480694600742,1516126934054,431142,1584846410790],[(34,2584)]⟩,
  ⟨7,[1412311483463,1448918123591,1481030960199,1516565103687,1551895626823,1585284580423,1621531689031,1655891427399],[(4,2586),(260,2588)]⟩,
  ⟨8,[564296,597064,629832,1412311483464,1448918123592,1481030960200,1516565103688,1551895626824,1585284580424],[]⟩,
  ⟨8,[564296,597064,1412311320808,1448918124776,1481030797544,1516564941032,1551895628008,1585284417768,1621518977256,1655878715624],[]⟩,
  ⟨6,[231462,264230,1411975156774,332838,1480694633510,1516126934054,1550486672422,463910],[(34,2592)]⟩
]

private def rows54 : Array Advice := #[
  ⟨7,[1412311483463,1448951678023,1481030960199,1516598658119,1550958396487,1586255365191,1621532737607,1655892475975],[(4,2594),(260,2596)]⟩,
  ⟨8,[564296,597064,629832,1412311483464,1448951678024,1481030960200,1516598658120,1550958396488,1586255365192],[]⟩,
  ⟨8,[564296,597064,1412311320808,1448951679208,1481030797544,1516598495464,1550958233832,1586255366376,1621518977256,1655878715624],[]⟩,
  ⟨6,[231462,264230,1411975091238,1446334829606,365606,398374,1550486705190,1584846443558],[(34,2600)]⟩,
  ⟨7,[1412345037895,1446704776263,1483244307527,1517569442887,1550891287623,1585251025991,1621530640455,1655890378823],[(4,2602),(260,2604)]⟩,
  ⟨8,[564296,597064,629832,1412345037896,1446704776264,1483244307528,1517569442888,1550891287624,1585251025992],[]⟩,
  ⟨8,[564296,597064,1412344875240,1446704613608,1483244308712,1517569444072,1550891124968,1585250863336,1621518977256,1655878715624],[]⟩,
  ⟨6,[231462,264230,1411975124006,1446334862374,365606,1516126966822,431142,1584846443558],[(34,2608)]⟩,
  ⟨7,[1412345037895,1446704776263,1483277861959,1516565103687,1551929181255,1585284580423,1621531689031,1655891427399],[(4,2610),(260,2612)]⟩,
  ⟨8,[564296,597064,629832,1412345037896,1446704776264,1483277861960,1516565103688,1551929181256,1585284580424],[]⟩,
  ⟨8,[564296,597064,1412344875240,1446704613608,1483277863144,1516564941032,1551929182440,1585284417768,1621518977256,1655878715624],[]⟩,
  ⟨6,[231462,264230,1411975156774,1446334895142,365606,1516126966822,1550486705190,463910],[(34,2616)]⟩,
  ⟨7,[1412345037895,1446704776263,1483311416391,1516598658119,1550958396487,1586288919623,1621532737607,1655892475975],[(4,2618),(260,2620)]⟩,
  ⟨8,[564296,597064,629832,1412345037896,1446704776264,1483311416392,1516598658120,1550958396488,1586288919624],[]⟩,
  ⟨8,[564296,597064,1412344875240,1446704613608,1483311417576,1516598495464,1550958233832,1586288920808,1621518977256,1655878715624],[]⟩,
  ⟨4,[164868,197636,231428,264196,297988,330756],[(9,2624)]⟩,
  ⟨5,[231461,264229],[(2,2626),(66,2654),(514,2666),(1026,2676),(2050,2686),(4098,2696),(578,2824209566091),(1090,2892929042827),(2114,2963728894347),(4162,3032448371083),(1538,662091),(2562,2706),(4610,2712),(3074,2718),(5122,2724),(6146,795339),(1602,2824209566091),(2626,2824209566091),(4674,2824209566091),(3138,2892929042827),(5186,2892929042827),(6210,2963728894347),(3586,662091),(5634,662091),(6658,795339),(7170,795339)]⟩,
  ⟨6,[231462,264230,431142,463910,496678],[(2,2628),(514,2630),(1026,2632),(2050,2634),(4098,2636),(1538,662093),(2562,2638),(4610,2642),(3074,2646),(5122,2650),(6146,795341),(3586,662093),(5634,662093),(6658,795341),(7170,795341)]⟩,
  ⟨9,[364649,397417,1551592591465,1585952329833,1620312068201,1655745548393,1690105286761,1724465025129],[(392,528851),(1160,2892928979411),(1288,2892928979475),(1416,528851)]⟩,
  ⟨10,[364650,397418,1342178534506,1376538272874,1415227379818,1551592591466,1585952329834,1620312068202,1655745548394,1690105286762],[]⟩,
  ⟨9,[364649,397417,1342178535529,1376538273897,1449587118185,1551592591465,1585952329833,1620312068201,1655745548393,1690105286761],[]⟩,
  ⟨12,[298124,330892,1342178536588,1376538274956,1483946855564,1551592590476,1585952328844,1620312067212,1655745547404,1690105285772],[]⟩,
  ⟨11,[298123,330891,1342178537611,1376538275979,1518306593931,1551592590475,1585952328843,1620312067211,1655745547403,1690105285771],[]⟩,
  ⟨10,[1342178534506,1376538272874,1415227379818,364650,397418,1551597146218,1585956884586,1620316622954,1655745548394],[(8,2640)]⟩
]

private def rows55 : Array Advice := #[
  ⟨9,[364649,397417,567401,600169,632937,1342180568265,1376540306633,1551590632649,1585950371017,1620310109385],[]⟩,
  ⟨10,[1342178534506,1376538272874,1415227379818,364650,397418,1551597178986,1585956917354,1620316655722,1655745548394],[(8,2644)]⟩,
  ⟨9,[364649,397417,567401,600169,632937,1342180569289,1376540307657,1551590633673,1585950372041,1620310110409],[]⟩,
  ⟨9,[1342178535529,1376538273897,1449587118185,364649,397417,1551597146217,1585956884585,1620316622953,1655745548393],[(8,2648)]⟩,
  ⟨10,[364650,397418,566378,599146,631914,1342180568266,1376540306634,1551590632650,1585950371018,1620310109386],[]⟩,
  ⟨9,[1342178535529,1376538273897,1449587118185,364649,397417,1551597178985,1585956917353,1620316655721,1655745548393],[(8,2652)]⟩,
  ⟨10,[364650,397418,566378,599146,631914,1342180569290,1376540307658,1551590633674,1585950372042,1620310110410],[]⟩,
  ⟨6,[231462,264230,1412104783014,1446464521382,1481864447142,1516224185510,431142,463910],[(34,2656)]⟩,
  ⟨9,[364649,397417,1551592591465,1585952329833,1621385810025,1655745548393],[(8,2658),(136,2660),(264,2662),(1032,2664),(392,528851),(1160,2892928979411),(1288,2892928979475),(1416,528851)]⟩,
  ⟨10,[364650,397418,566378,599146,631914,1551592591466,1585952329834,1621385810026,1655745548394],[]⟩,
  ⟨10,[238698,364650,397418,566378,599146,1551592825962,1585952564330,1621386044522,1655745782890],[]⟩,
  ⟨10,[271466,364650,397418,566378,599146,1551592858730,1585952597098,1621386077290,1655745815658],[]⟩,
  ⟨10,[364650,397418,566378,599146,1342210968874,1376570707242,1551590624554,1585950362922,1621383843114,1655743581482],[]⟩,
  ⟨6,[231462,264230,300070,1481767162918,1516126901286,431142,463910],[(2,2668),(1026,2670)]⟩,
  ⟨10,[364650,397418,1342178501738,1376538240106,1414153637994,1551592591466,1585952329834,1621385810026,1655745548394,1690105286762],[]⟩,
  ⟨7,[1412312367175,1446637502535,1481875063879,1516234802247,1551862072391,1586221810759,1621688845383,1656048583751],[(4,2672),(260,2674)]⟩,
  ⟨8,[564296,597064,629832,1412312367176,1446637502536,1481875063880,1516234802248,1551862072392,1586221810760],[]⟩,
  ⟨8,[564296,597064,1412312369384,1446637504744,1481864415464,1516224153832,1551862073576,1586221811944,1621688846568,1656048584936],[]⟩,
  ⟨6,[231462,264230,332838,1481767195686,1516126934054,431142,463910],[(2,2678),(514,2680)]⟩,
  ⟨9,[364649,397417,1342178502761,1376538241129,1448513376361,1551592591465,1585952329833,1621385810025,1655745548393,1690105286761],[]⟩,
  ⟨7,[1412311318599,1446638551111,1481874015303,1516233753671,1551895626823,1586255365191,1621655290951,1656015029319],[(4,2682),(260,2684)]⟩,
  ⟨8,[564296,597064,629832,1412311318600,1446638551112,1481874015304,1516233753672,1551895626824,1586255365192],[]⟩,
  ⟨8,[564296,597064,1412311320808,1446638553320,1481864415464,1516224153832,1551895628008,1586255366376,1621655292136,1656015030504],[]⟩,
  ⟨6,[231462,264230,1411975058470,1446334796838,365606,431142,463910],[(2,2688),(4098,2690)]⟩
]

private def rows56 : Array Advice := #[
  ⟨12,[298124,330892,1342178503820,1376538242188,1482873113740,1551592590476,1585952328844,1621385809036,1655745547404,1690105285772],[]⟩,
  ⟨7,[1412117496903,1446477235271,1482172694599,1516497829959,1551930229831,1586289968199,1621757002823,1656116741191],[(4,2692),(260,2694)]⟩,
  ⟨8,[564296,597064,629832,1412117496904,1446477235272,1482172694600,1516497829960,1551930229832,1586289968200],[]⟩,
  ⟨8,[564296,597064,1412104751336,1446464489704,1482172696808,1516497832168,1551930231016,1586289969384,1621757004008,1656116742376],[]⟩,
  ⟨6,[231462,264230,1411975091238,1446334829606,398374,431142,463910],[(2,2698),(2050,2700)]⟩,
  ⟨11,[298123,330891,1342178504843,1376538243211,1517232852107,1551592590475,1585952328843,1621385809035,1655745547403,1690105285771],[]⟩,
  ⟨7,[1412116448327,1446476186695,1482171646023,1516498878535,1551963784263,1586323522631,1621723448391,1656083186759],[(4,2702),(260,2704)]⟩,
  ⟨8,[564296,597064,629832,1412116448328,1446476186696,1482171646024,1516498878536,1551963784264,1586323522632],[]⟩,
  ⟨8,[564296,597064,1412104751336,1446464489704,1482171648232,1516498880744,1551963785448,1586323523816,1621723449576,1656083187944],[]⟩,
  ⟨6,[231462,264230,300070,1446334796838,365606,1516126901286,431142],[(2,2708)]⟩,
  ⟨10,[1342178501738,1376538240106,1414153637994,364650,397418,1551592591466,1587029577834,1621389316202,1655749054570],[(8,2710)]⟩,
  ⟨9,[364649,397417,567401,600169,632937,1342180568233,1376540306601,1551592591465,1587024112809,1621383851177],[]⟩,
  ⟨6,[231462,264230,300070,1446334829606,1481767162918,398374,431142],[(2,2714)]⟩,
  ⟨10,[1342178501738,1376538240106,1414153637994,364650,397418,1551592591466,1587029610602,1621389348970,1655749087338],[(8,2716)]⟩,
  ⟨9,[364649,397417,567401,600169,632937,1342180569257,1376540307625,1551592591465,1587024113833,1621383852201],[]⟩,
  ⟨6,[231462,264230,1411975058470,332838,365606,1516126934054,431142],[(2,2720)]⟩,
  ⟨9,[1342178502761,1376538241129,1448513376361,364649,397417,1551592591465,1587029577833,1621389316201,1655749054569],[(8,2722)]⟩,
  ⟨10,[364650,397418,566378,599146,631914,1342180568234,1376540306602,1551592591466,1587024112810,1621383851178],[]⟩,
  ⟨6,[231462,264230,1411975091238,332838,1481767195686,398374,431142],[(2,2726)]⟩,
  ⟨9,[1342178502761,1376538241129,1448513376361,364649,397417,1551592591465,1587029610601,1621389348969,1655749087337],[(8,2728)]⟩,
  ⟨10,[364650,397418,566378,599146,631914,1342180569258,1376540307626,1551592591466,1587024113834,1621383852202],[]⟩,
  ⟨2,[99330,164866,197634],[(1,2732),(17,3134)]⟩,
  ⟨4,[99332,164868,197636,231428,264196,296964],[(1,2734)]⟩,
  ⟨3,[164867,197635,231427,264195,296963,331779,364547,397315],[(3,2736)]⟩
]

private def rows57 : Array Advice := #[
  ⟨5,[429093,461861],[(2,2738),(66,2824),(130,2834),(258,2854),(514,2874),(1026,2894),(2050,2914),(4098,2934),(194,2954),(322,2958),(578,2962),(1090,2966),(2114,2970),(4162,2974),(386,528843),(642,594379),(1154,2978),(2178,2988),(4226,2998),(770,594443),(1282,3008),(2306,3018),(4354,3028),(1538,3038),(2562,3048),(4610,3058),(3074,729739),(5122,795275),(6146,795339),(450,528843),(706,594379),(1218,3068),(2242,3074),(4290,3080),(834,594443),(1346,3086),(2370,3094),(4418,3102),(1602,3110),(2626,3118),(4674,3126),(3138,729739),(5186,795275),(6210,795339),(898,528843),(1410,528843),(2434,528843),(4482,528843),(1666,594379),(2690,594379),(4738,594379),(3202,729739),(5250,795275),(6274,795339),(1794,594443),(2818,594443),(4866,594443),(3330,729739),(5378,795275),(6402,795339),(3586,729739),(5634,795275),(6658,795339),(7170,729739)]⟩,
  ⟨6,[429094,461862,496678,529446,562214],[(130,2740),(258,2742),(514,2744),(1026,2746),(2050,2748),(4098,2750),(386,528845),(642,594381),(1154,2752),(2178,2760),(4226,2768),(770,594445),(1282,2776),(2306,2784),(4354,2792),(1538,2800),(2562,2808),(4610,2816),(3074,729741),(5122,795277),(6146,795341),(898,528845),(1410,528845),(2434,528845),(4482,528845),(1666,594381),(2690,594381),(4738,594381),(3202,729741),(5250,795277),(6274,795341),(1794,594445),(2818,594445),(4866,594445),(3330,729741),(5378,795277),(6402,795341),(3586,729741),(5634,795277),(6658,795341),(7170,729741)]⟩,
  ⟨8,[1447405231176,1481764969544,1516124707912,1549410704456,1583770442824],[(33412,594385),(66180,594385),(131716,594385),(262788,594385),(524932,594385),(98436,3240626229713),(163972,3240626229713),(295044,3240626229713),(557188,3240626229713),(196740,3309345706449),(327812,3309345706449),(589956,3309345706449),(393348,3378065183185),(655492,3378065183185),(786564,1192401),(98820,3240632980049),(164356,3240632980049),(295428,3240632980049),(557572,3240632980049),(197124,3309352456785),(328196,3309352456785),(590340,3309352456785),(393732,3378071933521),(655876,3378071933521),(786948,3448932143697),(229380,1059793),(360452,1059793),(622596,1059793),(425988,1125329),(688132,1125329),(819204,1258641),(458756,1125393),(720900,1125393),(851972,1258641),(917508,1258641)]⟩,
  ⟨7,[1447405232199,1481764970567,1516124708935,1549410705479,1583770443847],[(33540,594447),(66308,594447),(131844,594447),(262916,594447),(525060,594447),(98564,3240626229775),(164100,3240626229775),(295172,3240626229775),(557316,3240626229775),(196868,3309345706511),(327940,3309345706511),(590084,3309345706511),(393476,3378065183247),(655620,3378065183247),(786692,1192463),(98820,3240633045583),(164356,3240633045583),(295428,3240633045583),(557572,3240633045583),(197124,3309352522319),(328196,3309352522319),(590340,3309352522319),(393732,3378071999055),(655876,3378071999055),(786948,3448932143695),(229380,1059791),(360452,1059791),(622596,1059791),(425988,1125327),(688132,1125327),(819204,1258639),(458756,1125391),(720900,1125391),(851972,1258639),(917508,1258639)]⟩,
  ⟨7,[1447405233223,1481764971591,1516124709959,1549410706503,1583770444871],[(33540,594447),(66308,594447),(131844,594447),(262916,594447),(525060,594447),(98564,3240633111055),(164100,3240633111055),(295172,3240633111055),(557316,3240633111055),(196868,3309352587791),(327940,3309352587791),(590084,3309352587791),(393476,3378072064527),(655620,3378072064527),(786692,3448932143631),(98820,3240626229839),(164356,3240626229839),(295428,3240626229839),(557572,3240626229839),(197124,3309345706575),(328196,3309345706575),(590340,3309345706575),(393732,3378065183311),(655876,3378065183311),(786948,1192527),(229380,1059791),(360452,1059791),(622596,1059791),(425988,1125327),(688132,1125327),(819204,1258639),(458756,1125391),(720900,1125391),(851972,1258639),(917508,1258639)]⟩,
  ⟨11,[1342178535563,1376538273931,1410898012299,1549410707595,1583770445963],[(37904,795287),(70672,795287),(136208,795287),(267280,795287),(529424,795287),(99344,3240626234007),(164880,3240626234007),(295952,3240626234007),(558096,3240626234007),(197648,3309345710743),(328720,3309345710743),(590864,3309345710743),(394256,3378065187479),(656400,3378065187479),(787472,1192599),(102416,3240633180951),(167952,3240633180951),(299024,3240633180951),(561168,3240633180951),(200720,3309352657687),(331792,3309352657687),(593936,3309352657687),(397328,3378072134423),(659472,3378072134423),(790544,3448932147991),(229392,1059799),(360464,1059799),(622608,1059799),(426000,1125335),(688144,1125335),(819216,1258647),(458768,1125399),(720912,1125399),(851984,1258647),(917520,1258647)]⟩,
  ⟨10,[1342178536586,1376538274954,1410898013322,1549410708618,1583770446986],[(38928,795349),(71696,795349),(137232,795349),(268304,795349),(530448,795349),(100368,3240626234069),(165904,3240626234069),(296976,3240626234069),(559120,3240626234069),(198672,3309345710805),(329744,3309345710805),(591888,3309345710805),(395280,3378065187541),(657424,3378065187541),(788496,1192661),(102416,3240633246485),(167952,3240633246485),(299024,3240633246485),(561168,3240633246485),(200720,3309352723221),(331792,3309352723221),(593936,3309352723221),(397328,3378072199957),(659472,3378072199957),(790544,3448932147989),(229392,1059797),(360464,1059797),(622608,1059797),(426000,1125333),(688144,1125333),(819216,1258645),(458768,1125397),(720912,1125397),(851984,1258645),(917520,1258645)]⟩,
  ⟨10,[1342178537610,1376538275978,1410898014346,1549410709642,1583770448010],[(38928,795349),(71696,795349),(137232,795349),(268304,795349),(530448,795349),(100368,3240633311957),(165904,3240633311957),(296976,3240633311957),(559120,3240633311957),(198672,3309352788693),(329744,3309352788693),(591888,3309352788693),(395280,3378072265429),(657424,3378072265429),(788496,3448932147925),(102416,3240626234133),(167952,3240626234133),(299024,3240626234133),(561168,3240626234133),(200720,3309345710869),(331792,3309345710869),(593936,3309345710869),(397328,3378065187605),(659472,3378065187605),(790544,1192725),(229392,1059797),(360464,1059797),(622608,1059797),(426000,1125333),(688144,1125333),(819216,1258645),(458768,1125397),(720912,1125397),(851984,1258645),(917520,1258645)]⟩,
  ⟨13,[1346811987053,1376778223725,1411137962093,1449788441709,1482105585773,1516465324141,1724769109101],[(49160,2754),(81928,2756),(147464,2758),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1346509389999,1376540606639,1410900345007,1449588605103,1481767305391,1516127043759,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1346509391023,1376540607663,1410900346031,1449588606127,1481767306415,1516127044783,1698058732719,1724466513071,1766778209455],[]⟩,
  ⟨13,[1346845541485,1376778223725,1411137962093,1447779401837,1484148180077,1516498878573,1724802663533],[(49160,2762),(81928,2764),(147464,2766),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1346509389999,1376540606639,1410900345007,1447407567023,1483948343471,1516127043759,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1346509391023,1376540607663,1410900346031,1447407568047,1483948344495,1516127044783,1698058732719,1724466513071,1766778209455],[]⟩,
  ⟨13,[1346879095917,1376778223725,1411137962093,1447812956269,1482172694637,1518507918445,1724836217965],[(49160,2770),(81928,2772),(147464,2774),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1346509389999,1376540606639,1410900345007,1447407567023,1481767305391,1518308081839,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1346509391023,1376540607663,1410900346031,1447407568047,1481767306415,1518308082863,1698058732719,1724466513071,1766778209455],[]⟩,
  ⟨13,[1342452039789,1381171725421,1411171516525,1449821996141,1482105585773,1516465324141,1724769109101],[(49160,2778),(81928,2780),(147464,2782),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1342180868271,1380869128367,1410900345007,1449588605103,1481767305391,1516127043759,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1342180869295,1380869129391,1410900346031,1449588606127,1481767306415,1516127044783,1698058732719,1724466513071,1766778209455],[]⟩
]

private def rows58 : Array Advice := #[
  ⟨13,[1342452039789,1381205279853,1411171516525,1447779401837,1484181734509,1516498878573,1724802663533],[(49160,2786),(81928,2788),(147464,2790),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1342180868271,1380869128367,1410900345007,1447407567023,1483948343471,1516127043759,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1342180869295,1380869129391,1410900346031,1447407568047,1483948344495,1516127044783,1698058732719,1724466513071,1766778209455],[]⟩,
  ⟨13,[1342452039789,1381238834285,1411171516525,1447812956269,1482172694637,1518541472877,1724836217965],[(49160,2794),(81928,2796),(147464,2798),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1342180868271,1380869128367,1410900345007,1447407567023,1481767305391,1518308081839,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1342180869295,1380869129391,1410900346031,1447407568047,1481767306415,1518308082863,1698058732719,1724466513071,1766778209455],[]⟩,
  ⟨13,[1342485594221,1376845332589,1415531463789,1449855550573,1482105585773,1516465324141,1724769109101],[(49160,2802),(81928,2804),(147464,2806),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1342180868271,1376540606639,1415228866735,1449588605103,1481767305391,1516127043759,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1342180869295,1376540607663,1415228867759,1449588606127,1481767306415,1516127044783,1698058732719,1724466513071,1766778209455],[]⟩,
  ⟨13,[1342485594221,1376845332589,1415565018221,1447779401837,1484215288941,1516498878573,1724802663533],[(49160,2810),(81928,2812),(147464,2814),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1342180868271,1376540606639,1415228866735,1447407567023,1483948343471,1516127043759,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1342180869295,1376540607663,1415228867759,1447407568047,1483948344495,1516127044783,1698058732719,1724466513071,1766778209455],[]⟩,
  ⟨13,[1342485594221,1376845332589,1415598572653,1447812956269,1482172694637,1518575027309,1724836217965],[(49160,2818),(81928,2820),(147464,2822),(98312,1059803),(163848,1125339),(196616,1125403),(114696,1059803),(180232,1125339),(213000,1125403),(229384,1059803)]⟩,
  ⟨15,[462255,1342178441647,1376538180015,1410897918383,1447405140399,1481764878767,1516124617135,1654669818287,1689029556655,1724463036847],[]⟩,
  ⟨15,[1342180868271,1376540606639,1415228866735,1447407567023,1481767305391,1518308081839,1663698994351,1724466512047,1766778209455],[]⟩,
  ⟨15,[1342180869295,1376540607663,1415228867759,1447407568047,1481767306415,1518308082863,1698058732719,1724466513071,1766778209455],[]⟩,
  ⟨15,[197807,1342180464815,1376540203183,1410899941551,1447407163567,1481766901935,1516126640303],[(32,2826),(8224,2828),(16416,2830),(65568,2832),(24608,924511),(73760,3309677058911),(81952,3309677058975),(90144,924511)]⟩,
  ⟨16,[197808,572592,605360,638128,1342180464816,1376540203184,1410899941552,1447407163568,1481766901936,1516126640304],[]⟩,
  ⟨6,[441510,461862,529446,572582,605350,1342180867238,1376540605606,1410900343974,1447407565990,1481767304358,1516127042726],[]⟩,
  ⟨6,[429094,474278,529446,572582,605350,1342180900006,1376540638374,1410900376742,1447407598758,1481767337126,1516127075494],[]⟩
]

private def rows59 : Array Advice := #[
  ⟨16,[202224,572592,605360,1342178530800,1376538269168,1410898007536,1447405229552,1481764967920,1516124706288,1549410702832,1583770441200],[]⟩,
  ⟨6,[234534,1447406310438,1481766048806,1516125787174,429094,461862,496678,529446],[(2,2836),(258,2838),(514,2846),(770,594445)]⟩,
  ⟨8,[1447405198408,1481764936776,1516124675144,1549410671688,1583770410056],[(33412,594385),(66180,594385),(131716,594385),(262788,594385),(524932,594385),(98436,993745),(163972,993745),(295044,993745),(557188,993745),(196740,1059281),(327812,1059281),(589956,1059281),(393348,3380212666833),(655492,3380212666833),(786564,3448932143569),(98820,3240626229841),(164356,3240626229841),(295428,3240626229841),(557572,3240626229841),(197124,3309345706577),(328196,3309345706577),(590340,3309345706577),(393732,3380217320017),(655876,3380217320017),(786948,3448936796753),(229380,1059793),(360452,1059793),(622596,1059793),(425988,1193041),(688132,1258577),(819204,1258641),(458756,1193041),(720900,1258577),(851972,1258641),(917508,1193041)]⟩,
  ⟨13,[1342452039789,1376777175149,1411171516525,1620513391725,1654873130093,1690340164717,1724699903085],[(3080,729755),(5128,795291),(17416,2840),(6152,795355),(18440,2842),(20488,2844),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1342178441642,1376538180010,1410897918378,1481764878762,1516124617130,1620310079914,1654669818282,1690103298474,1724463036842],[]⟩,
  ⟨10,[1345435643018,1380869123210,1410900339850,1491900334218,1620313549962,1654673288330,1690106768522,1724466506890,1766778241162],[]⟩,
  ⟨10,[1345435644042,1380869124234,1410900340874,1526260072586,1620313550986,1654673289354,1690106769546,1724466507914,1766778241162],[]⟩,
  ⟨13,[1342485594221,1376845332589,1411136913517,1620513391725,1654873130093,1690373719149,1724733457517],[(3080,729755),(5128,795291),(17416,2848),(6152,795355),(18440,2850),(20488,2852),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1342178441642,1376538180010,1410897918378,1481764878762,1516124617130,1620310079914,1654669818282,1690103298474,1724463036842],[]⟩,
  ⟨10,[1345435643018,1376540601482,1415228861578,1491900334218,1620313549962,1654673288330,1690106768522,1724466506890,1766778241162],[]⟩,
  ⟨10,[1345435644042,1376540602506,1415228862602,1526260072586,1620313550986,1654673289354,1690106769546,1724466507914,1766778241162],[]⟩,
  ⟨6,[267302,1447406343206,1481766081574,1516125819942,429094,461862,496678,529446],[(2,2856),(130,2858),(514,2866),(642,594381)]⟩,
  ⟨7,[1447405199431,1481764937799,1516124676167,1549410672711,1583770411079],[(33540,594447),(66308,594447),(131844,594447),(262916,594447),(525060,594447),(98564,993807),(164100,993807),(295172,993807),(557316,993807),(196868,1059343),(327940,1059343),(590084,1059343),(393476,3380212666895),(655620,3380212666895),(786692,3448932143631),(98820,3240626229839),(164356,3240626229839),(295428,3240626229839),(557572,3240626229839),(197124,3309345706575),(328196,3309345706575),(590340,3309345706575),(393732,3380217385551),(655876,3380217385551),(786948,3448936862287),(229380,1059791),(360452,1059791),(622596,1059791),(425988,1193039),(688132,1258575),(819204,1258639),(458756,1193039),(720900,1258575),(851972,1258639),(917508,1193039)]⟩,
  ⟨13,[1342450991213,1376778223725,1411137962093,1620546946157,1654906684525,1690306610285,1724666348653],[(3080,729755),(5128,795291),(17416,2860),(6152,795355),(18440,2862),(20488,2864),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1342178441642,1376538180010,1410897918378,1481764878762,1516124617130,1620310079914,1654669818282,1690103298474,1724463036842],[]⟩,
  ⟨10,[1346509384842,1379795381386,1410900339850,1491900334218,1620313549962,1654673288330,1690106768522,1724466506890,1766778241162],[]⟩,
  ⟨10,[1346509385866,1379795382410,1410900340874,1526260072586,1620313550986,1654673289354,1690106769546,1724466507914,1766778241162],[]⟩,
  ⟨13,[1342485594221,1376845332589,1411170467949,1620546946157,1654906684525,1690373719149,1724733457517],[(3080,729755),(5128,795291),(17416,2868),(6152,795355),(18440,2870),(20488,2872),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1342178441642,1376538180010,1410897918378,1481764878762,1516124617130,1620310079914,1654669818282,1690103298474,1724463036842],[]⟩,
  ⟨10,[1342180863114,1379795381386,1415228861578,1491900334218,1620313549962,1654673288330,1690106768522,1724466506890,1766778241162],[]⟩,
  ⟨10,[1342180864138,1379795382410,1415228862602,1526260072586,1620313550986,1654673289354,1690106769546,1724466507914,1766778241162],[]⟩,
  ⟨6,[300070,1447406375974,1481766114342,1516125852710,429094,461862,496678,529446],[(2,2876),(130,2878),(258,2886),(386,528845)]⟩,
  ⟨7,[1447405200455,1481764938823,1516124677191,1549410673735,1583770412103],[(33540,594447),(66308,594447),(131844,594447),(262916,594447),(525060,594447),(98564,3240626229775),(164100,3240626229775),(295172,3240626229775),(557316,3240626229775),(196868,3309345706511),(327940,3309345706511),(590084,3309345706511),(393476,3380217451023),(655620,3380217451023),(786692,3448936927759),(98820,993871),(164356,993871),(295428,993871),(557572,993871),(197124,1059407),(328196,1059407),(590340,1059407),(393732,3380212666959),(655876,3380212666959),(786948,3448932143695),(229380,1059791),(360452,1059791),(622596,1059791),(425988,1193039),(688132,1258575),(819204,1258639),(458756,1193039),(720900,1258575),(851972,1258639),(917508,1193039)]⟩,
  ⟨13,[1342484545645,1376778223725,1411137962093,1620580500589,1654940238957,1690306610285,1724666348653],[(3080,729755),(5128,795291),(17416,2880),(6152,795355),(18440,2882),(20488,2884),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩
]

private def rows60 : Array Advice := #[
  ⟨10,[462250,1342178441642,1376538180010,1410897918378,1481764878762,1516124617130,1620310079914,1654669818282,1690103298474,1724463036842],[]⟩,
  ⟨10,[1346509384842,1376540601482,1414155119754,1491900334218,1620313549962,1654673288330,1690106768522,1724466506890,1766778241162],[]⟩,
  ⟨10,[1346509385866,1376540602506,1414155120778,1526260072586,1620313550986,1654673289354,1690106769546,1724466507914,1766778241162],[]⟩,
  ⟨13,[1342452039789,1376844284013,1411171516525,1620580500589,1654940238957,1690340164717,1724699903085],[(3080,729755),(5128,795291),(17416,2888),(6152,795355),(18440,2890),(20488,2892),(7176,729755),(19464,729755),(21512,795291),(22536,795355)]⟩,
  ⟨10,[462250,1342178441642,1376538180010,1410897918378,1481764878762,1516124617130,1620310079914,1654669818282,1690103298474,1724463036842],[]⟩,
  ⟨10,[1342180863114,1380869123210,1414155119754,1491900334218,1620313549962,1654673288330,1690106768522,1724466506890,1766778241162],[]⟩,
  ⟨10,[1342180864138,1380869124234,1414155120778,1526260072586,1620313550986,1654673289354,1690106769546,1724466507914,1766778241162],[]⟩,
  ⟨6,[1342181807142,1376541545510,1410901283878,332838,429094,461862,496678,529446],[(2,2896),(2050,2898),(4098,2906),(6146,795341)]⟩,
  ⟨11,[1342178502795,1376538241163,1410897979531,1549410674827,1583770413195],[(37904,795287),(70672,795287),(136208,795287),(267280,795287),(529424,795287),(99344,993943),(164880,993943),(295952,993943),(558096,993943),(197648,1059479),(328720,1059479),(590864,1059479),(394256,3380212671127),(656400,3380212671127),(787472,3448932147863),(102416,3240626234135),(167952,3240626234135),(299024,3240626234135),(561168,3240626234135),(200720,3309345710871),(331792,3309345710871),(593936,3309345710871),(397328,3380217520919),(659472,3380217520919),(790544,3448936997655),(229392,1059799),(360464,1059799),(622608,1059799),(426000,1193047),(688144,1258583),(819216,1258647),(458768,1193047),(720912,1258583),(851984,1258647),(917520,1193047)]⟩,
  ⟨13,[1447779401837,1482104537197,1516498878573,1620616152173,1654975890541,1690442925165,1724802663533],[(392,528859),(648,594395),(16520,2900),(776,594459),(16648,2902),(16904,2904),(904,528859),(16776,528859),(17032,594395),(17160,594459)]⟩,
  ⟨7,[462247,1376538180007,1410897918375,1447405140391,1481764878759,1516124617127,1620310079911,1654669818279,1690103298471,1724463036839],[]⟩,
  ⟨7,[1388821119047,1448514854983,1483948335175,1516127035463,1620313546823,1654673285191,1690106765383,1724466503751,1766778241095],[]⟩,
  ⟨7,[1423180857415,1448514856007,1483948336199,1516127036487,1620313547847,1654673286215,1690106766407,1724466504775,1766778241095],[]⟩,
  ⟨13,[1447812956269,1482172694637,1516464275565,1620616152173,1654975890541,1690476479597,1724836217965],[(392,528859),(648,594395),(16520,2908),(776,594459),(16648,2910),(16904,2912),(904,528859),(16776,528859),(17032,594395),(17160,594459)]⟩,
  ⟨7,[462247,1376538180007,1410897918375,1447405140391,1481764878759,1516124617127,1620310079911,1654669818279,1690103298471,1724463036839],[]⟩,
  ⟨7,[1388821119047,1448514854983,1481767297095,1518308073543,1620313546823,1654673285191,1690106765383,1724466503751,1766778241095],[]⟩,
  ⟨7,[1423180857415,1448514856007,1481767298119,1518308074567,1620313547847,1654673286215,1690106766407,1724466504775,1766778241095],[]⟩,
  ⟨6,[1342181839910,1376541578278,1410901316646,365606,429094,461862,496678,529446],[(2,2916),(1026,2918),(4098,2926),(5122,795277)]⟩,
  ⟨10,[1342178503818,1376538242186,1410897980554,1549410675850,1583770414218],[(38928,795349),(71696,795349),(137232,795349),(268304,795349),(530448,795349),(100368,994005),(165904,994005),(296976,994005),(559120,994005),(198672,1059541),(329744,1059541),(591888,1059541),(395280,3380212671189),(657424,3380212671189),(788496,3448932147925),(102416,3240626234133),(167952,3240626234133),(299024,3240626234133),(561168,3240626234133),(200720,3309345710869),(331792,3309345710869),(593936,3309345710869),(397328,3380217586453),(659472,3380217586453),(790544,3448937063189),(229392,1059797),(360464,1059797),(622608,1059797),(426000,1193045),(688144,1258581),(819216,1258645),(458768,1193045),(720912,1258581),(851984,1258645),(917520,1193045)]⟩,
  ⟨13,[1447778353261,1482105585773,1516465324141,1620649706605,1655009444973,1690409370733,1724769109101],[(392,528859),(648,594395),(16520,2920),(776,594459),(16648,2922),(16904,2924),(904,528859),(16776,528859),(17032,594395),(17160,594459)]⟩,
  ⟨7,[462247,1376538180007,1410897918375,1447405140391,1481764878759,1516124617127,1620310079911,1654669818279,1690103298471,1724463036839],[]⟩,
  ⟨7,[1388821119047,1449588596807,1482874593351,1516127035463,1620313546823,1654673285191,1690106765383,1724466503751,1766778241095],[]⟩,
  ⟨7,[1423180857415,1449588597831,1482874594375,1516127036487,1620313547847,1654673286215,1690106766407,1724466504775,1766778241095],[]⟩,
  ⟨13,[1447812956269,1482172694637,1516497829997,1620649706605,1655009444973,1690476479597,1724836217965],[(392,528859),(648,594395),(16520,2928),(776,594459),(16648,2930),(16904,2932),(904,528859),(16776,528859),(17032,594395),(17160,594459)]⟩
]

private def rows61 : Array Advice := #[
  ⟨7,[462247,1376538180007,1410897918375,1447405140391,1481764878759,1516124617127,1620310079911,1654669818279,1690103298471,1724463036839],[]⟩,
  ⟨7,[1388821119047,1447407558727,1482874593351,1518308073543,1620313546823,1654673285191,1690106765383,1724466503751,1766778241095],[]⟩,
  ⟨7,[1423180857415,1447407559751,1482874594375,1518308074567,1620313547847,1654673286215,1690106766407,1724466504775,1766778241095],[]⟩,
  ⟨6,[1342181872678,1376541611046,1410901349414,398374,429094,461862,496678,529446],[(2,2936),(1026,2938),(2050,2946),(3074,729741)]⟩,
  ⟨10,[1342178504842,1376538243210,1410897981578,1549410676874,1583770415242],[(38928,795349),(71696,795349),(137232,795349),(268304,795349),(530448,795349),(100368,3240626234069),(165904,3240626234069),(296976,3240626234069),(559120,3240626234069),(198672,3309345710805),(329744,3309345710805),(591888,3309345710805),(395280,3380217651925),(657424,3380217651925),(788496,3448937128661),(102416,994069),(167952,994069),(299024,994069),(561168,994069),(200720,1059605),(331792,1059605),(593936,1059605),(397328,3380212671253),(659472,3380212671253),(790544,3448932147989),(229392,1059797),(360464,1059797),(622608,1059797),(426000,1193045),(688144,1258581),(819216,1258645),(458768,1193045),(720912,1258581),(851984,1258645),(917520,1193045)]⟩,
  ⟨13,[1447811907693,1482105585773,1516465324141,1620683261037,1655042999405,1690409370733,1724769109101],[(392,528859),(648,594395),(16520,2940),(776,594459),(16648,2942),(16904,2944),(904,528859),(16776,528859),(17032,594395),(17160,594459)]⟩,
  ⟨7,[462247,1376538180007,1410897918375,1447405140391,1481764878759,1516124617127,1620310079911,1654669818279,1690103298471,1724463036839],[]⟩,
  ⟨7,[1388821119047,1449588596807,1481767297095,1517234331719,1620313546823,1654673285191,1690106765383,1724466503751,1766778241095],[]⟩,
  ⟨7,[1423180857415,1449588597831,1481767298119,1517234332743,1620313547847,1654673286215,1690106766407,1724466504775,1766778241095],[]⟩,
  ⟨13,[1447779401837,1482171646061,1516498878573,1620683261037,1655042999405,1690442925165,1724802663533],[(392,528859),(648,594395),(16520,2948),(776,594459),(16648,2950),(16904,2952),(904,528859),(16776,528859),(17032,594395),(17160,594459)]⟩,
  ⟨7,[462247,1376538180007,1410897918375,1447405140391,1481764878759,1516124617127,1620310079911,1654669818279,1690103298471,1724463036839],[]⟩,
  ⟨7,[1388821119047,1447407558727,1483948335175,1517234331719,1620313546823,1654673285191,1690106765383,1724466503751,1766778241095],[]⟩,
  ⟨7,[1423180857415,1447407559751,1483948336199,1517234332743,1620313547847,1654673286215,1690106766407,1724466504775,1766778241095],[]⟩,
  ⟨15,[197807,1342180464815,1376540203183,1410899941551,1447407163567,1481766901935,1516126640303,1549443079343,1583802817711],[(32,2956)]⟩,
  ⟨8,[1345600979016,1447405198408,1481764936776,1516124675144,1549449469000,1583809207368,1665542488136,1699902226504,1734261964872],[(580,2821799881105)]⟩,
  ⟨15,[197807,1342180464815,1376540203183,1410899941551,1447407163567,1481766901935,1516126640303,1549443080367,1583802818735],[(32,2960)]⟩,
  ⟨7,[1379960717383,1447405199431,1481764937799,1516124676167,1549449470023,1583809208391,1665542488135,1699902226503,1734261964871],[(580,2821799881103)]⟩,
  ⟨15,[197807,1342180464815,1376540203183,1410899941551,1447407163567,1481766901935,1516126640303,1549443081391,1583802819759],[(32,2964)]⟩,
  ⟨7,[1414320455751,1447405200455,1481764938823,1516124677191,1549449471047,1583809209415,1665542488135,1699902226503,1734261964871],[(324,2753080404367)]⟩,
  ⟨15,[197807,1342180464815,1376540203183,1410899941551,1447407163567,1481766901935,1516126640303,1549443147951,1583802886319],[(32,2968)]⟩,
  ⟨11,[1342178502795,1376538241163,1410897979531,1448680194187,1549449472139,1583809210507,1665542488203,1699902226571,1734261964939],[(4176,3032253278615)]⟩,
  ⟨15,[197807,1342180464815,1376540203183,1410899941551,1447407163567,1481766901935,1516126640303,1549443148975,1583802887343],[(32,2972)]⟩,
  ⟨10,[1342178503818,1376538242186,1410897980554,1483039932554,1549449473162,1583809211530,1665542488202,1699902226570,1734261964938],[(4176,3032253278613)]⟩,
  ⟨15,[197807,1342180464815,1376540203183,1410899941551,1447407163567,1481766901935,1516126640303,1549443149999,1583802888367],[(32,2976)]⟩
]

private def rows62 : Array Advice := #[
  ⟨10,[1342178504842,1376538243210,1410897981578,1517399670922,1549449474186,1583809212554,1665542488202,1699902226570,1734261964938],[(2128,2963533801877)]⟩,
  ⟨6,[234534,1376541545510,1410901283878,332838,1481766048806,1516125787174,429094,461862,496678],[(2,2980)]⟩,
  ⟨13,[1345738245229,1376777175149,1411136913517,1448714699885,1482104537197,1516464275565,1620616152173],[(81928,2982),(147464,2984),(278536,2986),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩,
  ⟨16,[1345435649232,1376540607696,1410900346064,1448514864336,1481767306448,1516127044816,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1345435650256,1376540608720,1410900347088,1448514865360,1481767307472,1516127045840,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[234534,1376541578278,1410901316646,1447406310438,365606,1516125787174,429094,461862,496678],[(2,2990)]⟩,
  ⟨13,[1345771799661,1376777175149,1411136913517,1447778353261,1483074438253,1516497829997,1620649706605],[(81928,2992),(147464,2994),(278536,2996),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩,
  ⟨16,[1345435649232,1376540607696,1410900346064,1447407568080,1482874602704,1516127044816,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1345435650256,1376540608720,1410900347088,1447407569104,1482874603728,1516127045840,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[234534,1376541611046,1410901349414,1447406310438,1481766048806,398374,429094,461862,496678],[(2,3000)]⟩,
  ⟨13,[1345805354093,1376777175149,1411136913517,1447811907693,1482171646061,1517434176621,1620683261037],[(81928,3002),(147464,3004),(278536,3006),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩,
  ⟨16,[1345435649232,1376540607696,1410900346064,1447407568080,1481767306448,1517234341072,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1345435650256,1376540608720,1410900347088,1447407569104,1481767307472,1517234342096,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[1342181807142,267302,1410901283878,332838,1481766081574,1516125819942,429094,461862,496678],[(2,3010)]⟩,
  ⟨13,[1342450991213,1380097983597,1411170467949,1448748254317,1482104537197,1516464275565,1620616152173],[(81928,3012),(147464,3014),(278536,3016),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩,
  ⟨16,[1342180869328,1379795387600,1410900346064,1448514864336,1481767306448,1516127044816,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1342180870352,1379795388624,1410900347088,1448514865360,1481767307472,1516127045840,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[1342181839910,267302,1410901316646,1447406343206,365606,1516125819942,429094,461862,496678],[(2,3020)]⟩,
  ⟨13,[1342450991213,1380131538029,1411170467949,1447778353261,1483107992685,1516497829997,1620649706605],[(81928,3022),(147464,3024),(278536,3026),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩
]

private def rows63 : Array Advice := #[
  ⟨16,[1342180869328,1379795387600,1410900346064,1447407568080,1482874602704,1516127044816,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1342180870352,1379795388624,1410900347088,1447407569104,1482874603728,1516127045840,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[1342181872678,267302,1410901349414,1447406343206,1481766081574,398374,429094,461862,496678],[(2,3030)]⟩,
  ⟨13,[1342450991213,1380165092461,1411170467949,1447811907693,1482171646061,1517467731053,1620683261037],[(81928,3032),(147464,3034),(278536,3036),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩,
  ⟨16,[1342180869328,1379795387600,1410900346064,1447407568080,1481767306448,1517234341072,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1342180870352,1379795388624,1410900347088,1447407569104,1481767307472,1517234342096,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[1342181807142,1376541545510,300070,332838,1481766114342,1516125852710,429094,461862,496678],[(2,3040)]⟩,
  ⟨13,[1342484545645,1376844284013,1414457721965,1448781808749,1482104537197,1516464275565,1620616152173],[(81928,3042),(147464,3044),(278536,3046),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩,
  ⟨16,[1342180869328,1376540607696,1414155125968,1448514864336,1481767306448,1516127044816,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1342180870352,1376540608720,1414155126992,1448514865360,1481767307472,1516127045840,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[1342181839910,1376541578278,300070,1447406375974,365606,1516125852710,429094,461862,496678],[(2,3050)]⟩,
  ⟨13,[1342484545645,1376844284013,1414491276397,1447778353261,1483141547117,1516497829997,1620649706605],[(81928,3052),(147464,3054),(278536,3056),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩,
  ⟨16,[1342180869328,1376540607696,1414155125968,1447407568080,1482874602704,1516127044816,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1342180870352,1376540608720,1414155126992,1447407569104,1482874603728,1516127045840,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[1342181872678,1376541611046,300070,1447406375974,1481766114342,398374,429094,461862,496678],[(2,3060)]⟩,
  ⟨13,[1342484545645,1376844284013,1414524830829,1447811907693,1482171646061,1517501285485,1620683261037],[(81928,3062),(147464,3064),(278536,3066),(196616,1127451),(327688,1192987),(393224,1193051),(213000,1127451),(344072,1192987),(409608,1193051),(458760,1127451)]⟩,
  ⟨16,[462256,1342178441648,1376538180016,1410897918384,1447405140400,1481764878768,1516124617136,1620310079920,1690103298480,1724463036848],[]⟩,
  ⟨16,[1342180869328,1376540607696,1414155125968,1447407568080,1481767306448,1517234341072,1620313556176,1698058732752,1766778209488],[]⟩,
  ⟨16,[1342180870352,1376540608720,1414155126992,1447407569104,1481767307472,1517234342096,1620313557200,1732418471120,1766778209488],[]⟩,
  ⟨6,[234534,1376541545510,1410901283878,332838,1481766048806,1516125787174,429094,461862],[(34,3070)]⟩,
  ⟨7,[1376540203175,1410899941543,1447407163559,1481766901927,1516126640295,1549443147943,1583802886311,497831,530599],[(36,3072)]⟩
]

private def rows64 : Array Advice := #[
  ⟨8,[564296,597064,1447405198408,1481764936776,1516124675144,1549449469000,1583809207368,1621528543304,1655888281672],[]⟩,
  ⟨6,[234534,1376541578278,1410901316646,1447406310438,365606,1516125787174,429094,461862],[(34,3076)]⟩,
  ⟨7,[1376540203175,1410899941543,1447407163559,1481766901927,1516126640295,1549443148967,1583802887335,497831,530599],[(36,3078)]⟩,
  ⟨8,[564296,597064,1447405198408,1481764936776,1516124675144,1549449469000,1583809207368,1621529591880,1655889330248],[]⟩,
  ⟨6,[234534,1376541611046,1410901349414,1447406310438,1481766048806,398374,429094,461862],[(34,3082)]⟩,
  ⟨7,[1376540203175,1410899941543,1447407163559,1481766901927,1516126640295,1549443149991,1583802888359,497831,530599],[(36,3084)]⟩,
  ⟨8,[564296,597064,1447405198408,1481764936776,1516124675144,1549449469000,1583809207368,1621530640456,1655890378824],[]⟩,
  ⟨6,[1342181807142,267302,1410901283878,332838,1481766081574,1516125819942,429094,461862],[(34,3088)]⟩,
  ⟨7,[1379960717383,1447405199431,1481764937799,1516124676167,1549449470023,1583809208391,1621528543303,1655888281671],[(4,3090),(516,3092)]⟩,
  ⟨8,[497832,530600,564296,597064,629832,1410899941544,1447407163560,1481766901928,1516126640296,1549443147944],[]⟩,
  ⟨8,[302152,497832,530600,564296,597064,1447407163560,1481766901928,1516126640296,1549443147944,1583802886312],[]⟩,
  ⟨6,[1342181839910,267302,1410901316646,1447406343206,365606,1516125819942,429094,461862],[(34,3096)]⟩,
  ⟨7,[1379960717383,1447405199431,1481764937799,1516124676167,1549449470023,1583809208391,1621529591879,1655889330247],[(4,3098),(516,3100)]⟩,
  ⟨8,[497832,530600,564296,597064,629832,1410899941544,1447407163560,1481766901928,1516126640296,1549443148968],[]⟩,
  ⟨8,[302152,497832,530600,564296,597064,1447407163560,1481766901928,1516126640296,1549443148968,1583802887336],[]⟩,
  ⟨6,[1342181872678,267302,1410901349414,1447406343206,1481766081574,398374,429094,461862],[(34,3104)]⟩,
  ⟨7,[1379960717383,1447405199431,1481764937799,1516124676167,1549449470023,1583809208391,1621530640455,1655890378823],[(4,3106),(516,3108)]⟩,
  ⟨8,[497832,530600,564296,597064,629832,1410899941544,1447407163560,1481766901928,1516126640296,1549443149992],[]⟩,
  ⟨8,[302152,497832,530600,564296,597064,1447407163560,1481766901928,1516126640296,1549443149992,1583802888360],[]⟩,
  ⟨6,[1342181807142,1376541545510,300070,332838,1481766114342,1516125852710,429094,461862],[(34,3112)]⟩,
  ⟨7,[1414320455751,1447405200455,1481764938823,1516124677191,1549449471047,1583809209415,1621528543303,1655888281671],[(4,3114),(260,3116)]⟩,
  ⟨8,[564296,597064,629832,1414320455752,1447405200456,1481764938824,1516124677192,1549449471048,1583809209416],[]⟩,
  ⟨8,[297192,564296,597064,1448514423016,1482104801512,1516464539880,1549448546536,1583808284904,1621389248744,1655748987112],[]⟩,
  ⟨6,[1342181839910,1376541578278,300070,1447406375974,365606,1516125852710,429094,461862],[(34,3120)]⟩
]

private def rows65 : Array Advice := #[
  ⟨7,[1414320455751,1447405200455,1481764938823,1516124677191,1549449471047,1583809209415,1621529591879,1655889330247],[(4,3122),(260,3124)]⟩,
  ⟨8,[564296,597064,629832,1414320455752,1447405200456,1481764938824,1516124677192,1549449471048,1583809209416],[]⟩,
  ⟨8,[297192,564296,597064,1447778617576,1482874161384,1516498094312,1549448546536,1583808284904,1621389248744,1655748987112],[]⟩,
  ⟨6,[1342181872678,1376541611046,300070,1447406375974,1481766114342,398374,429094,461862],[(34,3128)]⟩,
  ⟨7,[1414320455751,1447405200455,1481764938823,1516124677191,1549449471047,1583809209415,1621530640455,1655890378823],[(4,3130),(260,3132)]⟩,
  ⟨8,[564296,597064,629832,1414320455752,1447405200456,1481764938824,1516124677192,1549449471048,1583809209416],[]⟩,
  ⟨8,[297192,564296,597064,1447812172008,1482171910376,1517233899752,1549448546536,1583808284904,1621389248744,1655748987112],[]⟩,
  ⟨3,[131107,164867,197635,231427,264195],[(3,3136)]⟩,
  ⟨4,[164868,197636,231428,264196,297988,330756],[(5,3138)]⟩,
  ⟨5,[298021,330789],[(2,3140),(66,3168),(130,3180),(258,3188),(2050,3196),(4098,3206),(194,2684623194507),(322,2753342671243),(2114,2963661851019),(4162,3032381327755),(386,528843),(2178,3216),(4226,3222),(2306,3228),(4354,3234),(6146,795339),(450,2684623194507),(2242,2684623194507),(4290,2684623194507),(2370,2753342671243),(4418,2753342671243),(6210,2963661851019),(2434,528843),(4482,528843),(6274,795339),(6402,795339)]⟩,
  ⟨6,[298022,330790,431142,463910,496678],[(2,3142),(130,3144),(258,3146),(2050,3148),(4098,3150),(386,528845),(2178,3152),(4226,3156),(2306,3160),(4354,3164),(6146,795341),(2434,528845),(4482,528845),(6274,795341),(6402,795341)]⟩,
  ⟨7,[364615,397383,1551593640007,1585953378375,1620313116743,1655746596935,1690106335303,1724466073671],[(772,2824008372751),(1284,2892727849487),(1540,662095),(1796,2824008372751)]⟩,
  ⟨8,[364616,397384,1346508951624,1411971750984,1446331489352,1551593640008,1585953378376,1620313116744,1655746596936,1690106335304],[]⟩,
  ⟨7,[364615,397383,1380868689991,1411971752007,1446331490375,1551593640007,1585953378375,1620313116743,1655746596935,1690106335303],[]⟩,
  ⟨12,[231564,264332,1411971755148,1446331493516,1483947903116,1551593638028,1585953376396,1620313114764,1655746594956,1690106333324],[]⟩,
  ⟨11,[231563,264331,1411971756171,1446331494539,1518307641483,1551593638027,1585953376395,1620313114763,1655746594955,1690106333323],[]⟩,
  ⟨8,[1346508951624,1411971750984,1446331489352,364616,397384,1551597146184,1585956884552,1620316622920,1655746596936],[(4,3154)]⟩,
  ⟨7,[364615,397383,565319,598087,630855,1411972738247,1446332476615,1551590632647,1585950371015,1620310109383],[]⟩,
  ⟨8,[1346508951624,1411971750984,1446331489352,364616,397384,1551597178952,1585956917320,1620316655688,1655746596936],[(4,3158)]⟩,
  ⟨7,[364615,397383,565319,598087,630855,1411972739271,1446332477639,1551590633671,1585950372039,1620310110407],[]⟩,
  ⟨7,[1380868689991,1411971752007,1446331490375,364615,397383,1551597146183,1585956884551,1620316622919,1655746596935],[(4,3162)]⟩,
  ⟨8,[364616,397384,564296,597064,629832,1411972738248,1446332476616,1551590632648,1585950371016,1620310109384],[]⟩,
  ⟨7,[1380868689991,1411971752007,1446331490375,364615,397383,1551597178951,1585956917319,1620316655687,1655746596935],[(4,3166)]⟩,
  ⟨8,[364616,397384,564296,597064,629832,1411972739272,1446332477640,1551590633672,1585950372040,1620310110408],[]⟩
]

private def rows66 : Array Advice := #[
  ⟨6,[1342311597222,1376671335590,298022,330790,1481830925478,1516190663846,431142,463910],[(34,3170)]⟩,
  ⟨7,[364615,397383,1551593640007,1585953378375,1621386858567,1655746596935],[(4,3172),(260,3174),(516,3176),(1028,3178),(772,2824008372751),(1284,2892727849487),(1540,662095),(1796,2824008372751)]⟩,
  ⟨8,[364616,397384,564296,597064,629832,1551593640008,1585953378376,1621386858568,1655746596936],[]⟩,
  ⟨8,[364616,397384,564296,597064,1412004186344,1446363924712,1551590623464,1585950361832,1621383842024,1655743580392],[]⟩,
  ⟨8,[302152,364616,397384,564296,597064,1551593937992,1585953676360,1621387156552,1655746894920],[]⟩,
  ⟨8,[334920,364616,397384,564296,597064,1551593970760,1585953709128,1621387189320,1655746927688],[]⟩,
  ⟨6,[234534,298022,330790,1481766048806,1516125787174,431142,463910],[(2,3182),(258,3184)]⟩,
  ⟨8,[364616,397384,1345435209800,1411971718216,1446331456584,1551593640008,1585953378376,1621386858568,1655746596936,1690106335304],[]⟩,
  ⟨7,[1376671335591,1411971752007,1446331490375,364615,397383,1551593640007,1585953378375,1621620688039,1655980426407],[(36,3186)]⟩,
  ⟨8,[364616,397384,564296,597064,1411971718216,1446331456584,1551793915080,1586153653448,1621386858568,1655746596936],[]⟩,
  ⟨6,[267302,298022,330790,1481766081574,1516125819942,431142,463910],[(2,3190),(130,3192)]⟩,
  ⟨7,[364615,397383,1379794948167,1411971719239,1446331457607,1551593640007,1585953378375,1621386858567,1655746596935,1690106335303],[]⟩,
  ⟨7,[1376671335623,1411971719239,1446331457607,364615,397383,1551827469511,1586187207879,1621386858567,1655746596935],[(68,3194)]⟩,
  ⟨8,[364616,397384,564296,597064,1411971750984,1446331489352,1551593640008,1585953378376,1621587133608,1655946871976],[]⟩,
  ⟨6,[1342181839910,1376541578278,298022,330790,365606,431142,463910],[(2,3198),(4098,3200)]⟩,
  ⟨12,[231564,264332,1411971722380,1446331460748,1482874161292,1551593638028,1585953376396,1621386856588,1655746594956,1690106333324],[]⟩,
  ⟨7,[1412010741831,1446370480199,364615,397383,1551597178951,1585956917319,1621389316167,1655749054535],[(4,3202),(260,3204)]⟩,
  ⟨8,[364616,397384,564296,597064,629832,1412010741832,1446370480200,1551597178952,1585956917320],[]⟩,
  ⟨8,[364616,397384,564296,597064,1412004186344,1446363924712,1551590623464,1585950361832,1621383842024,1655743580392],[]⟩,
  ⟨6,[1342181872678,1376541611046,298022,330790,398374,431142,463910],[(2,3208),(2050,3210)]⟩,
  ⟨11,[231563,264331,1411971723403,1446331461771,1517233899659,1551593638027,1585953376395,1621386856587,1655746594955,1690106333323],[]⟩,
  ⟨7,[1412009693255,1446369431623,364615,397383,1551597146183,1585956884551,1621389348935,1655749087303],[(4,3212),(260,3214)]⟩,
  ⟨8,[364616,397384,564296,597064,629832,1412009693256,1446369431624,1551597146184,1585956884552],[]⟩,
  ⟨8,[364616,397384,564296,597064,1412004186344,1446363924712,1551590623464,1585950361832,1621383842024,1655743580392],[]⟩
]

private def rows67 : Array Advice := #[
  ⟨6,[234534,1376541578278,298022,330790,365606,1516125787174,431142],[(2,3218)]⟩,
  ⟨8,[1345435209800,1411971718216,1446331456584,364616,397384,1551593640008,1587029577800,1621389316168,1655749054536],[(4,3220)]⟩,
  ⟨7,[364615,397383,565319,598087,630855,1411972738215,1446332476583,1551593640007,1587024112807,1621383851175],[]⟩,
  ⟨6,[234534,1376541611046,298022,330790,1481766048806,398374,431142],[(2,3224)]⟩,
  ⟨8,[1345435209800,1411971718216,1446331456584,364616,397384,1551593640008,1587029610568,1621389348936,1655749087304],[(4,3226)]⟩,
  ⟨7,[364615,397383,565319,598087,630855,1411972739239,1446332477607,1551593640007,1587024113831,1621383852199],[]⟩,
  ⟨6,[1342181839910,267302,298022,330790,365606,1516125819942,431142],[(2,3230)]⟩,
  ⟨7,[1379794948167,1411971719239,1446331457607,364615,397383,1551593640007,1587029577799,1621389316167,1655749054535],[(4,3232)]⟩,
  ⟨8,[364616,397384,564296,597064,629832,1411972738216,1446332476584,1551593640008,1587024112808,1621383851176],[]⟩,
  ⟨6,[1342181872678,267302,298022,330790,1481766081574,398374,431142],[(2,3236)]⟩,
  ⟨7,[1379794948167,1411971719239,1446331457607,364615,397383,1551593640007,1587029610567,1621389348935,1655749087303],[(4,3238)]⟩,
  ⟨8,[364616,397384,564296,597064,629832,1411972739240,1446332477608,1551593640008,1587024113832,1621383852200],[]⟩,
  ⟨2,[132098,164866,197634],[(1,3242),(9,3644)]⟩,
  ⟨3,[132099,164867,197635,231427,264195,296963],[(1,3244)]⟩,
  ⟨4,[164868,197636,231428,264196,296964,330756,363524,396292],[(3,3246)]⟩,
  ⟨5,[430117,462885],[(2,3248),(66,3334),(130,3344),(258,3364),(514,3384),(1026,3404),(2050,3424),(4098,3444),(194,3464),(322,3468),(578,3472),(1090,3476),(2114,3480),(4162,3484),(386,528843),(642,594379),(1154,3488),(2178,3498),(4226,3508),(770,594443),(1282,3518),(2306,3528),(4354,3538),(1538,3548),(2562,3558),(4610,3568),(3074,727691),(5122,793227),(6146,793291),(450,528843),(706,594379),(1218,3578),(2242,3584),(4290,3590),(834,594443),(1346,3596),(2370,3604),(4418,3612),(1602,3620),(2626,3628),(4674,3636),(3138,727691),(5186,793227),(6210,793291),(898,528843),(1410,528843),(2434,528843),(4482,528843),(1666,594379),(2690,594379),(4738,594379),(3202,727691),(5250,793227),(6274,793291),(1794,594443),(2818,594443),(4866,594443),(3330,727691),(5378,793227),(6402,793291),(3586,727691),(5634,793227),(6658,793291),(7170,727691)]⟩,
  ⟨6,[430118,462886,496678,529446,562214],[(130,3250),(258,3252),(514,3254),(1026,3256),(2050,3258),(4098,3260),(386,528845),(642,594381),(1154,3262),(2178,3270),(4226,3278),(770,594445),(1282,3286),(2306,3294),(4354,3302),(1538,3310),(2562,3318),(4610,3326),(3074,727693),(5122,793229),(6146,793293),(898,528845),(1410,528845),(2434,528845),(4482,528845),(1666,594381),(2690,594381),(4738,594381),(3202,727693),(5250,793229),(6274,793293),(1794,594445),(2818,594445),(4866,594445),(3330,727693),(5378,793229),(6402,793293),(3586,727693),(5634,793229),(6658,793293),(7170,727693)]⟩,
  ⟨8,[1446331489352,1480691227720,1515050966088,1550484446280,1584844184648],[(33412,594385),(66180,594385),(131716,594385),(262788,594385),(524932,594385),(98436,3240628326865),(163972,3240628326865),(295044,3240628326865),(557188,3240628326865),(196740,3309347803601),(327812,3309347803601),(589956,3309347803601),(393348,3378067280337),(655492,3378067280337),(786564,1192401),(98820,3240632980049),(164356,3240632980049),(295428,3240632980049),(557572,3240632980049),(197124,3309352456785),(328196,3309352456785),(590340,3309352456785),(393732,3378071933521),(655876,3378071933521),(786948,3448934240849),(229380,1059793),(360452,1059793),(622596,1059793),(425988,1125329),(688132,1125329),(819204,1258641),(458756,1125393),(720900,1125393),(851972,1258641),(917508,1258641)]⟩,
  ⟨7,[1446331490375,1480691228743,1515050967111,1550484447303,1584844185671],[(33540,594447),(66308,594447),(131844,594447),(262916,594447),(525060,594447),(98564,3240628326927),(164100,3240628326927),(295172,3240628326927),(557316,3240628326927),(196868,3309347803663),(327940,3309347803663),(590084,3309347803663),(393476,3378067280399),(655620,3378067280399),(786692,1192463),(98820,3240633045583),(164356,3240633045583),(295428,3240633045583),(557572,3240633045583),(197124,3309352522319),(328196,3309352522319),(590340,3309352522319),(393732,3378071999055),(655876,3378071999055),(786948,3448934240847),(229380,1059791),(360452,1059791),(622596,1059791),(425988,1125327),(688132,1125327),(819204,1258639),(458756,1125391),(720900,1125391),(851972,1258639),(917508,1258639)]⟩,
  ⟨7,[1446331491399,1480691229767,1515050968135,1550484448327,1584844186695],[(33540,594447),(66308,594447),(131844,594447),(262916,594447),(525060,594447),(98564,3240633111055),(164100,3240633111055),(295172,3240633111055),(557316,3240633111055),(196868,3309352587791),(327940,3309352587791),(590084,3309352587791),(393476,3378072064527),(655620,3378072064527),(786692,3448934240783),(98820,3240628326991),(164356,3240628326991),(295428,3240628326991),(557572,3240628326991),(197124,3309347803727),(328196,3309347803727),(590340,3309347803727),(393732,3378067280463),(655876,3378067280463),(786948,1192527),(229380,1059791),(360452,1059791),(622596,1059791),(425988,1125327),(688132,1125327),(819204,1258639),(458756,1125391),(720900,1125391),(851972,1258639),(917508,1258639)]⟩,
  ⟨11,[1342178535531,1376538273899,1410898012267,1550484449387,1584844187755],[(37896,793239),(70664,793239),(136200,793239),(267272,793239),(529416,793239),(99336,3240628329111),(164872,3240628329111),(295944,3240628329111),(558088,3240628329111),(197640,3309347805847),(328712,3309347805847),(590856,3309347805847),(394248,3378067282583),(656392,3378067282583),(787464,1192599),(102408,3240633178903),(167944,3240633178903),(299016,3240633178903),(561160,3240633178903),(200712,3309352655639),(331784,3309352655639),(593928,3309352655639),(397320,3378072132375),(659464,3378072132375),(790536,3448934243095),(229384,1059799),(360456,1059799),(622600,1059799),(425992,1125335),(688136,1125335),(819208,1258647),(458760,1125399),(720904,1125399),(851976,1258647),(917512,1258647)]⟩,
  ⟨10,[1342178536554,1376538274922,1410898013290,1550484450410,1584844188778],[(38920,793301),(71688,793301),(137224,793301),(268296,793301),(530440,793301),(100360,3240628329173),(165896,3240628329173),(296968,3240628329173),(559112,3240628329173),(198664,3309347805909),(329736,3309347805909),(591880,3309347805909),(395272,3378067282645),(657416,3378067282645),(788488,1192661),(102408,3240633244437),(167944,3240633244437),(299016,3240633244437),(561160,3240633244437),(200712,3309352721173),(331784,3309352721173),(593928,3309352721173),(397320,3378072197909),(659464,3378072197909),(790536,3448934243093),(229384,1059797),(360456,1059797),(622600,1059797),(425992,1125333),(688136,1125333),(819208,1258645),(458760,1125397),(720904,1125397),(851976,1258645),(917512,1258645)]⟩,
  ⟨10,[1342178537578,1376538275946,1410898014314,1550484451434,1584844189802],[(38920,793301),(71688,793301),(137224,793301),(268296,793301),(530440,793301),(100360,3240633309909),(165896,3240633309909),(296968,3240633309909),(559112,3240633309909),(198664,3309352786645),(329736,3309352786645),(591880,3309352786645),(395272,3378072263381),(657416,3378072263381),(788488,3448934243029),(102408,3240628329237),(167944,3240628329237),(299016,3240628329237),(561160,3240628329237),(200712,3309347805973),(331784,3309347805973),(593928,3309347805973),(397320,3378067282709),(659464,3378067282709),(790536,1192725),(229384,1059797),(360456,1059797),(622600,1059797),(425992,1125333),(688136,1125333),(819208,1258645),(458760,1125397),(720904,1125397),(851976,1258645),(917512,1258645)]⟩,
  ⟨13,[1346810938509,1376778223757,1411137962125,1449788441741,1481031843981,1515391582349,1724768060557],[(49168,3264),(81936,3266),(147472,3268),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩
]

private def rows68 : Array Advice := #[
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1346510438575,1376541655215,1410901393583,1449589653679,1480694612143,1515054350511,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1346510439599,1376541656239,1410901394607,1449589654703,1480694613167,1515054351535,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨13,[1346844492941,1376778223757,1411137962125,1446705660045,1484148180109,1515425136781,1724801614989],[(49168,3272),(81936,3274),(147472,3276),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩,
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1346510438575,1376541655215,1410901393583,1446334873775,1483949392047,1515054350511,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1346510439599,1376541656239,1410901394607,1446334874799,1483949393071,1515054351535,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨13,[1346878047373,1376778223757,1411137962125,1446739214477,1481098952845,1518507918477,1724835169421],[(49168,3280),(81936,3282),(147472,3284),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩,
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1346510438575,1376541655215,1410901393583,1446334873775,1480694612143,1518309130415,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1346510439599,1376541656239,1410901394607,1446334874799,1480694613167,1518309131439,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨13,[1342452039821,1381170676877,1411171516557,1449821996173,1481031843981,1515391582349,1724768060557],[(49168,3288),(81936,3290),(147472,3292),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩,
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1342181916847,1380870176943,1410901393583,1449589653679,1480694612143,1515054350511,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1342181917871,1380870177967,1410901394607,1449589654703,1480694613167,1515054351535,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨13,[1342452039821,1381204231309,1411171516557,1446705660045,1484181734541,1515425136781,1724801614989],[(49168,3296),(81936,3298),(147472,3300),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩,
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1342181916847,1380870176943,1410901393583,1446334873775,1483949392047,1515054350511,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1342181917871,1380870177967,1410901394607,1446334874799,1483949393071,1515054351535,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨13,[1342452039821,1381237785741,1411171516557,1446739214477,1481098952845,1518541472909,1724835169421],[(49168,3304),(81936,3306),(147472,3308),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩,
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1342181916847,1380870176943,1410901393583,1446334873775,1480694612143,1518309130415,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1342181917871,1380870177967,1410901394607,1446334874799,1480694613167,1518309131439,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨13,[1342485594253,1376845332621,1415530415245,1449855550605,1481031843981,1515391582349,1724768060557],[(49168,3312),(81936,3314),(147472,3316),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩
]

private def rows69 : Array Advice := #[
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1342181916847,1376541655215,1415229915311,1449589653679,1480694612143,1515054350511,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1342181917871,1376541656239,1415229916335,1449589654703,1480694613167,1515054351535,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨13,[1342485594253,1376845332621,1415563969677,1446705660045,1484215288973,1515425136781,1724801614989],[(49168,3320),(81936,3322),(147472,3324),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩,
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1342181916847,1376541655215,1415229915311,1446334873775,1483949392047,1515054350511,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1342181917871,1376541656239,1415229916335,1446334874799,1483949393071,1515054351535,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨13,[1342485594253,1376845332621,1415597524109,1446739214477,1481098952845,1518575027341,1724835169421],[(49168,3328),(81936,3330),(147472,3332),(98320,1059803),(163856,1125339),(196624,1125403),(114704,1059803),(180240,1125339),(213008,1125403),(229392,1059803)]⟩,
  ⟨15,[463279,1342178474415,1376538212783,1410897951151,1446331431343,1480691169711,1515050908079,1654669851055,1689029589423,1724463069615],[]⟩,
  ⟨15,[1342181916847,1376541655215,1415229915311,1446334873775,1480694612143,1518309130415,1663700042927,1724467560623,1766779258031],[]⟩,
  ⟨15,[1342181917871,1376541656239,1415229916335,1446334874799,1480694613167,1518309131439,1698059781295,1724467561647,1766779258031],[]⟩,
  ⟨15,[197807,1342181513391,1376541251759,1410900990127,1446334470319,1480694208687,1515053947055],[(32,3336),(8224,3338),(16416,3340),(65568,3342),(24608,926559),(73760,3309677060959),(81952,3309677061023),(90144,926559)]⟩,
  ⟨16,[197808,572592,605360,638128,1342181513392,1376541251760,1410900990128,1446334470320,1480694208688,1515053947056],[]⟩,
  ⟨6,[441510,462886,529446,572582,605350,1342181915814,1376541654182,1410901392550,1446334872742,1480694611110,1515054349478],[]⟩,
  ⟨6,[430118,474278,529446,572582,605350,1342181948582,1376541686950,1410901425318,1446334905510,1480694643878,1515054382246],[]⟩,
  ⟨16,[202224,572592,605360,1342178530800,1376538269168,1410898007536,1446331487728,1480691226096,1515050964464,1550484444656,1584844183024],[]⟩,
  ⟨6,[234534,1446332568614,1480692306982,1515052045350,430118,462886,496678,529446],[(2,3346),(258,3348),(514,3356),(770,594445)]⟩,
  ⟨8,[1446331456584,1480691194952,1515050933320,1550484413512,1584844151880],[(33412,594385),(66180,594385),(131716,594385),(262788,594385),(524932,594385),(98436,993745),(163972,993745),(295044,993745),(557188,993745),(196740,1059281),(327812,1059281),(589956,1059281),(393348,3380214763985),(655492,3380214763985),(786564,3448934240721),(98820,3240628326993),(164356,3240628326993),(295428,3240628326993),(557572,3240628326993),(197124,3309347803729),(328196,3309347803729),(590340,3309347803729),(393732,3380217320017),(655876,3380217320017),(786948,3448936796753),(229380,1059793),(360452,1059793),(622596,1059793),(425988,1193041),(688132,1258577),(819204,1258641),(458756,1193041),(720900,1258577),(851972,1258641),(917508,1193041)]⟩,
  ⟨13,[1342452039821,1376777175181,1411171516557,1620513391757,1654873130125,1690340164749,1724699903117],[(3088,727707),(5136,793243),(17424,3350),(6160,793307),(18448,3352),(20496,3354),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1342178474410,1376538212778,1410897951146,1480691169706,1515050908074,1620310112682,1654669851050,1690103331242,1724463069610],[]⟩,
  ⟨10,[1345436691562,1380870171754,1410901388394,1491901382762,1620314598506,1654674336874,1690107817066,1724467555434,1766779289706],[]⟩,
  ⟨10,[1345436692586,1380870172778,1410901389418,1526261121130,1620314599530,1654674337898,1690107818090,1724467556458,1766779289706],[]⟩,
  ⟨13,[1342485594253,1376845332621,1411136913549,1620513391757,1654873130125,1690373719181,1724733457549],[(3088,727707),(5136,793243),(17424,3358),(6160,793307),(18448,3360),(20496,3362),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1342178474410,1376538212778,1410897951146,1480691169706,1515050908074,1620310112682,1654669851050,1690103331242,1724463069610],[]⟩
]

private def rows70 : Array Advice := #[
  ⟨10,[1345436691562,1376541650026,1415229910122,1491901382762,1620314598506,1654674336874,1690107817066,1724467555434,1766779289706],[]⟩,
  ⟨10,[1345436692586,1376541651050,1415229911146,1526261121130,1620314599530,1654674337898,1690107818090,1724467556458,1766779289706],[]⟩,
  ⟨6,[267302,1446332601382,1480692339750,1515052078118,430118,462886,496678,529446],[(2,3366),(130,3368),(514,3376),(642,594381)]⟩,
  ⟨7,[1446331457607,1480691195975,1515050934343,1550484414535,1584844152903],[(33540,594447),(66308,594447),(131844,594447),(262916,594447),(525060,594447),(98564,993807),(164100,993807),(295172,993807),(557316,993807),(196868,1059343),(327940,1059343),(590084,1059343),(393476,3380214764047),(655620,3380214764047),(786692,3448934240783),(98820,3240628326991),(164356,3240628326991),(295428,3240628326991),(557572,3240628326991),(197124,3309347803727),(328196,3309347803727),(590340,3309347803727),(393732,3380217385551),(655876,3380217385551),(786948,3448936862287),(229380,1059791),(360452,1059791),(622596,1059791),(425988,1193039),(688132,1258575),(819204,1258639),(458756,1193039),(720900,1258575),(851972,1258639),(917508,1193039)]⟩,
  ⟨13,[1342450991245,1376778223757,1411137962125,1620546946189,1654906684557,1690306610317,1724666348685],[(3088,727707),(5136,793243),(17424,3370),(6160,793307),(18448,3372),(20496,3374),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1342178474410,1376538212778,1410897951146,1480691169706,1515050908074,1620310112682,1654669851050,1690103331242,1724463069610],[]⟩,
  ⟨10,[1346510433386,1379796429930,1410901388394,1491901382762,1620314598506,1654674336874,1690107817066,1724467555434,1766779289706],[]⟩,
  ⟨10,[1346510434410,1379796430954,1410901389418,1526261121130,1620314599530,1654674337898,1690107818090,1724467556458,1766779289706],[]⟩,
  ⟨13,[1342485594253,1376845332621,1411170467981,1620546946189,1654906684557,1690373719181,1724733457549],[(3088,727707),(5136,793243),(17424,3378),(6160,793307),(18448,3380),(20496,3382),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1342178474410,1376538212778,1410897951146,1480691169706,1515050908074,1620310112682,1654669851050,1690103331242,1724463069610],[]⟩,
  ⟨10,[1342181911658,1379796429930,1415229910122,1491901382762,1620314598506,1654674336874,1690107817066,1724467555434,1766779289706],[]⟩,
  ⟨10,[1342181912682,1379796430954,1415229911146,1526261121130,1620314599530,1654674337898,1690107818090,1724467556458,1766779289706],[]⟩,
  ⟨6,[300070,1446332634150,1480692372518,1515052110886,430118,462886,496678,529446],[(2,3386),(130,3388),(258,3396),(386,528845)]⟩,
  ⟨7,[1446331458631,1480691196999,1515050935367,1550484415559,1584844153927],[(33540,594447),(66308,594447),(131844,594447),(262916,594447),(525060,594447),(98564,3240628326927),(164100,3240628326927),(295172,3240628326927),(557316,3240628326927),(196868,3309347803663),(327940,3309347803663),(590084,3309347803663),(393476,3380217451023),(655620,3380217451023),(786692,3448936927759),(98820,993871),(164356,993871),(295428,993871),(557572,993871),(197124,1059407),(328196,1059407),(590340,1059407),(393732,3380214764111),(655876,3380214764111),(786948,3448934240847),(229380,1059791),(360452,1059791),(622596,1059791),(425988,1193039),(688132,1258575),(819204,1258639),(458756,1193039),(720900,1258575),(851972,1258639),(917508,1193039)]⟩,
  ⟨13,[1342484545677,1376778223757,1411137962125,1620580500621,1654940238989,1690306610317,1724666348685],[(3088,727707),(5136,793243),(17424,3390),(6160,793307),(18448,3392),(20496,3394),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1342178474410,1376538212778,1410897951146,1480691169706,1515050908074,1620310112682,1654669851050,1690103331242,1724463069610],[]⟩,
  ⟨10,[1346510433386,1376541650026,1414156168298,1491901382762,1620314598506,1654674336874,1690107817066,1724467555434,1766779289706],[]⟩,
  ⟨10,[1346510434410,1376541651050,1414156169322,1526261121130,1620314599530,1654674337898,1690107818090,1724467556458,1766779289706],[]⟩,
  ⟨13,[1342452039821,1376844284045,1411171516557,1620580500621,1654940238989,1690340164749,1724699903117],[(3088,727707),(5136,793243),(17424,3398),(6160,793307),(18448,3400),(20496,3402),(7184,727707),(19472,727707),(21520,793243),(22544,793307)]⟩,
  ⟨10,[463274,1342178474410,1376538212778,1410897951146,1480691169706,1515050908074,1620310112682,1654669851050,1690103331242,1724463069610],[]⟩,
  ⟨10,[1342181911658,1380870171754,1414156168298,1491901382762,1620314598506,1654674336874,1690107817066,1724467555434,1766779289706],[]⟩,
  ⟨10,[1342181912682,1380870172778,1414156169322,1526261121130,1620314599530,1654674337898,1690107818090,1724467556458,1766779289706],[]⟩,
  ⟨6,[1342180758566,1376540496934,1410900235302,332838,430118,462886,496678,529446],[(2,3406),(2050,3408),(4098,3416),(6146,793293)]⟩,
  ⟨11,[1342178502763,1376538241131,1410897979499,1550484416619,1584844154987],[(37896,793239),(70664,793239),(136200,793239),(267272,793239),(529416,793239),(99336,993943),(164872,993943),(295944,993943),(558088,993943),(197640,1059479),(328712,1059479),(590856,1059479),(394248,3380214766231),(656392,3380214766231),(787464,3448934242967),(102408,3240628329239),(167944,3240628329239),(299016,3240628329239),(561160,3240628329239),(200712,3309347805975),(331784,3309347805975),(593928,3309347805975),(397320,3380217518871),(659464,3380217518871),(790536,3448936995607),(229384,1059799),(360456,1059799),(622600,1059799),(425992,1193047),(688136,1258583),(819208,1258647),(458760,1193047),(720904,1258583),(851976,1258647),(917512,1193047)]⟩
]

private def rows71 : Array Advice := #[
  ⟨13,[1446705660045,1481030795405,1515425136781,1620615103629,1654974841997,1690441876621,1724801614989],[(400,528859),(656,594395),(16528,3410),(784,594459),(16656,3412),(16912,3414),(912,528859),(16784,528859),(17040,594395),(17168,594459)]⟩,
  ⟨7,[463271,1376538212775,1410897951143,1446331431335,1480691169703,1515050908071,1620310112679,1654669851047,1690103331239,1724463069607],[]⟩,
  ⟨7,[1388822167623,1448515903559,1483949383751,1515054342215,1620314595399,1654674333767,1690107813959,1724467552327,1766779289671],[]⟩,
  ⟨7,[1423181905991,1448515904583,1483949384775,1515054343239,1620314596423,1654674334791,1690107814983,1724467553351,1766779289671],[]⟩,
  ⟨13,[1446739214477,1481098952845,1515390533773,1620615103629,1654974841997,1690475431053,1724835169421],[(400,528859),(656,594395),(16528,3418),(784,594459),(16656,3420),(16912,3422),(912,528859),(16784,528859),(17040,594395),(17168,594459)]⟩,
  ⟨7,[463271,1376538212775,1410897951143,1446331431335,1480691169703,1515050908071,1620310112679,1654669851047,1690103331239,1724463069607],[]⟩,
  ⟨7,[1388822167623,1448515903559,1480694603847,1518309122119,1620314595399,1654674333767,1690107813959,1724467552327,1766779289671],[]⟩,
  ⟨7,[1423181905991,1448515904583,1480694604871,1518309123143,1620314596423,1654674334791,1690107814983,1724467553351,1766779289671],[]⟩,
  ⟨6,[1342180791334,1376540529702,1410900268070,365606,430118,462886,496678,529446],[(2,3426),(1026,3428),(4098,3436),(5122,793229)]⟩,
  ⟨10,[1342178503786,1376538242154,1410897980522,1550484417642,1584844156010],[(38920,793301),(71688,793301),(137224,793301),(268296,793301),(530440,793301),(100360,994005),(165896,994005),(296968,994005),(559112,994005),(198664,1059541),(329736,1059541),(591880,1059541),(395272,3380214766293),(657416,3380214766293),(788488,3448934243029),(102408,3240628329237),(167944,3240628329237),(299016,3240628329237),(561160,3240628329237),(200712,3309347805973),(331784,3309347805973),(593928,3309347805973),(397320,3380217584405),(659464,3380217584405),(790536,3448937061141),(229384,1059797),(360456,1059797),(622600,1059797),(425992,1193045),(688136,1258581),(819208,1258645),(458760,1193045),(720904,1258581),(851976,1258645),(917512,1193045)]⟩,
  ⟨13,[1446704611469,1481031843981,1515391582349,1620648658061,1655008396429,1690408322189,1724768060557],[(400,528859),(656,594395),(16528,3430),(784,594459),(16656,3432),(16912,3434),(912,528859),(16784,528859),(17040,594395),(17168,594459)]⟩,
  ⟨7,[463271,1376538212775,1410897951143,1446331431335,1480691169703,1515050908071,1620310112679,1654669851047,1690103331239,1724463069607],[]⟩,
  ⟨7,[1388822167623,1449589645383,1482875641927,1515054342215,1620314595399,1654674333767,1690107813959,1724467552327,1766779289671],[]⟩,
  ⟨7,[1423181905991,1449589646407,1482875642951,1515054343239,1620314596423,1654674334791,1690107814983,1724467553351,1766779289671],[]⟩,
  ⟨13,[1446739214477,1481098952845,1515424088205,1620648658061,1655008396429,1690475431053,1724835169421],[(400,528859),(656,594395),(16528,3438),(784,594459),(16656,3440),(16912,3442),(912,528859),(16784,528859),(17040,594395),(17168,594459)]⟩,
  ⟨7,[463271,1376538212775,1410897951143,1446331431335,1480691169703,1515050908071,1620310112679,1654669851047,1690103331239,1724463069607],[]⟩,
  ⟨7,[1388822167623,1446334865479,1482875641927,1518309122119,1620314595399,1654674333767,1690107813959,1724467552327,1766779289671],[]⟩,
  ⟨7,[1423181905991,1446334866503,1482875642951,1518309123143,1620314596423,1654674334791,1690107814983,1724467553351,1766779289671],[]⟩,
  ⟨6,[1342180824102,1376540562470,1410900300838,398374,430118,462886,496678,529446],[(2,3446),(1026,3448),(2050,3456),(3074,727693)]⟩,
  ⟨10,[1342178504810,1376538243178,1410897981546,1550484418666,1584844157034],[(38920,793301),(71688,793301),(137224,793301),(268296,793301),(530440,793301),(100360,3240628329173),(165896,3240628329173),(296968,3240628329173),(559112,3240628329173),(198664,3309347805909),(329736,3309347805909),(591880,3309347805909),(395272,3380217649877),(657416,3380217649877),(788488,3448937126613),(102408,994069),(167944,994069),(299016,994069),(561160,994069),(200712,1059605),(331784,1059605),(593928,1059605),(397320,3380214766357),(659464,3380214766357),(790536,3448934243093),(229384,1059797),(360456,1059797),(622600,1059797),(425992,1193045),(688136,1258581),(819208,1258645),(458760,1193045),(720904,1258581),(851976,1258645),(917512,1193045)]⟩,
  ⟨13,[1446738165901,1481031843981,1515391582349,1620682212493,1655041950861,1690408322189,1724768060557],[(400,528859),(656,594395),(16528,3450),(784,594459),(16656,3452),(16912,3454),(912,528859),(16784,528859),(17040,594395),(17168,594459)]⟩,
  ⟨7,[463271,1376538212775,1410897951143,1446331431335,1480691169703,1515050908071,1620310112679,1654669851047,1690103331239,1724463069607],[]⟩,
  ⟨7,[1388822167623,1449589645383,1480694603847,1517235380295,1620314595399,1654674333767,1690107813959,1724467552327,1766779289671],[]⟩,
  ⟨7,[1423181905991,1449589646407,1480694604871,1517235381319,1620314596423,1654674334791,1690107814983,1724467553351,1766779289671],[]⟩
]

private def rows72 : Array Advice := #[
  ⟨13,[1446705660045,1481097904269,1515425136781,1620682212493,1655041950861,1690441876621,1724801614989],[(400,528859),(656,594395),(16528,3458),(784,594459),(16656,3460),(16912,3462),(912,528859),(16784,528859),(17040,594395),(17168,594459)]⟩,
  ⟨7,[463271,1376538212775,1410897951143,1446331431335,1480691169703,1515050908071,1620310112679,1654669851047,1690103331239,1724463069607],[]⟩,
  ⟨7,[1388822167623,1446334865479,1483949383751,1517235380295,1620314595399,1654674333767,1690107813959,1724467552327,1766779289671],[]⟩,
  ⟨7,[1423181905991,1446334866503,1483949384775,1517235381319,1620314596423,1654674334791,1690107814983,1724467553351,1766779289671],[]⟩,
  ⟨15,[197807,1342181513391,1376541251759,1410900990127,1446334470319,1480694208687,1515053947055,1550516821167,1584876559535],[(32,3466)]⟩,
  ⟨8,[1345601011784,1446331456584,1480691194952,1515050933320,1550523210824,1584882949192,1665542520904,1699902259272,1734261997640],[(580,2821801978257)]⟩,
  ⟨15,[197807,1342181513391,1376541251759,1410900990127,1446334470319,1480694208687,1515053947055,1550516822191,1584876560559],[(32,3470)]⟩,
  ⟨7,[1379960750151,1446331457607,1480691195975,1515050934343,1550523211847,1584882950215,1665542520903,1699902259271,1734261997639],[(580,2821801978255)]⟩,
  ⟨15,[197807,1342181513391,1376541251759,1410900990127,1446334470319,1480694208687,1515053947055,1550516823215,1584876561583],[(32,3474)]⟩,
  ⟨7,[1414320488519,1446331458631,1480691196999,1515050935367,1550523212871,1584882951239,1665542520903,1699902259271,1734261997639],[(324,2753082501519)]⟩,
  ⟨15,[197807,1342181513391,1376541251759,1410900990127,1446334470319,1480694208687,1515053947055,1550516857007,1584876595375],[(32,3478)]⟩,
  ⟨11,[1342178502763,1376538241131,1410897979499,1448680226923,1550523213931,1584882952299,1665542520939,1699902259307,1734261997675],[(4168,3030107892119)]⟩,
  ⟨15,[197807,1342181513391,1376541251759,1410900990127,1446334470319,1480694208687,1515053947055,1550516858031,1584876596399],[(32,3482)]⟩,
  ⟨10,[1342178503786,1376538242154,1410897980522,1483039965290,1550523214954,1584882953322,1665542520938,1699902259306,1734261997674],[(4168,3030107892117)]⟩,
  ⟨15,[197807,1342181513391,1376541251759,1410900990127,1446334470319,1480694208687,1515053947055,1550516859055,1584876597423],[(32,3486)]⟩,
  ⟨10,[1342178504810,1376538243178,1410897981546,1517399703658,1550523215978,1584882954346,1665542520938,1699902259306,1734261997674],[(2120,2961388415381)]⟩,
  ⟨6,[234534,1376540496934,1410900235302,332838,1480692306982,1515052045350,430118,462886,496678],[(2,3490)]⟩,
  ⟨13,[1345737196685,1376777175181,1411136913549,1448714699917,1481030795405,1515390533773,1620615103629],[(81936,3492),(147472,3494),(278544,3496),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩,
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩,
  ⟨16,[1345436697808,1376541656272,1410901394640,1448515912912,1480694613200,1515054351568,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1345436698832,1376541657296,1410901395664,1448515913936,1480694614224,1515054352592,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[234534,1376540529702,1410900268070,1446332568614,365606,1515052045350,430118,462886,496678],[(2,3500)]⟩,
  ⟨13,[1345770751117,1376777175181,1411136913549,1446704611469,1483074438285,1515424088205,1620648658061],[(81936,3502),(147472,3504),(278544,3506),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩,
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩
]

private def rows73 : Array Advice := #[
  ⟨16,[1345436697808,1376541656272,1410901394640,1446334874832,1482875651280,1515054351568,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1345436698832,1376541657296,1410901395664,1446334875856,1482875652304,1515054352592,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[234534,1376540562470,1410900300838,1446332568614,1480692306982,398374,430118,462886,496678],[(2,3510)]⟩,
  ⟨13,[1345804305549,1376777175181,1411136913549,1446738165901,1481097904269,1517434176653,1620682212493],[(81936,3512),(147472,3514),(278544,3516),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩,
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩,
  ⟨16,[1345436697808,1376541656272,1410901394640,1446334874832,1480694613200,1517235389648,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1345436698832,1376541657296,1410901395664,1446334875856,1480694614224,1517235390672,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[1342180758566,267302,1410900235302,332838,1480692339750,1515052078118,430118,462886,496678],[(2,3520)]⟩,
  ⟨13,[1342450991245,1380096935053,1411170467981,1448748254349,1481030795405,1515390533773,1620615103629],[(81936,3522),(147472,3524),(278544,3526),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩,
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩,
  ⟨16,[1342181917904,1379796436176,1410901394640,1448515912912,1480694613200,1515054351568,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1342181918928,1379796437200,1410901395664,1448515913936,1480694614224,1515054352592,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[1342180791334,267302,1410900268070,1446332601382,365606,1515052078118,430118,462886,496678],[(2,3530)]⟩,
  ⟨13,[1342450991245,1380130489485,1411170467981,1446704611469,1483107992717,1515424088205,1620648658061],[(81936,3532),(147472,3534),(278544,3536),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩,
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩,
  ⟨16,[1342181917904,1379796436176,1410901394640,1446334874832,1482875651280,1515054351568,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1342181918928,1379796437200,1410901395664,1446334875856,1482875652304,1515054352592,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[1342180824102,267302,1410900300838,1446332601382,1480692339750,398374,430118,462886,496678],[(2,3540)]⟩,
  ⟨13,[1342450991245,1380164043917,1411170467981,1446738165901,1481097904269,1517467731085,1620682212493],[(81936,3542),(147472,3544),(278544,3546),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩,
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩,
  ⟨16,[1342181917904,1379796436176,1410901394640,1446334874832,1480694613200,1517235389648,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1342181918928,1379796437200,1410901395664,1446334875856,1480694614224,1517235390672,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[1342180758566,1376540496934,300070,332838,1480692372518,1515052110886,430118,462886,496678],[(2,3550)]⟩,
  ⟨13,[1342484545677,1376844284045,1414456673421,1448781808781,1481030795405,1515390533773,1620615103629],[(81936,3552),(147472,3554),(278544,3556),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩
]

private def rows74 : Array Advice := #[
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩,
  ⟨16,[1342181917904,1376541656272,1414156174544,1448515912912,1480694613200,1515054351568,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1342181918928,1376541657296,1414156175568,1448515913936,1480694614224,1515054352592,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[1342180791334,1376540529702,300070,1446332634150,365606,1515052110886,430118,462886,496678],[(2,3560)]⟩,
  ⟨13,[1342484545677,1376844284045,1414490227853,1446704611469,1483141547149,1515424088205,1620648658061],[(81936,3562),(147472,3564),(278544,3566),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩,
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩,
  ⟨16,[1342181917904,1376541656272,1414156174544,1446334874832,1482875651280,1515054351568,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1342181918928,1376541657296,1414156175568,1446334875856,1482875652304,1515054352592,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[1342180824102,1376540562470,300070,1446332634150,1480692372518,398374,430118,462886,496678],[(2,3570)]⟩,
  ⟨13,[1342484545677,1376844284045,1414523782285,1446738165901,1481097904269,1517501285517,1620682212493],[(81936,3572),(147472,3574),(278544,3576),(196624,1127451),(327696,1192987),(393232,1193051),(213008,1127451),(344080,1192987),(409616,1193051),(458768,1127451)]⟩,
  ⟨16,[463280,1342178474416,1376538212784,1410897951152,1446331431344,1480691169712,1515050908080,1620310112688,1690103331248,1724463069616],[]⟩,
  ⟨16,[1342181917904,1376541656272,1414156174544,1446334874832,1480694613200,1517235389648,1620314604752,1698059781328,1766779258064],[]⟩,
  ⟨16,[1342181918928,1376541657296,1414156175568,1446334875856,1480694614224,1517235390672,1620314605776,1732419519696,1766779258064],[]⟩,
  ⟨6,[234534,1376540496934,1410900235302,332838,1480692306982,1515052045350,430118,462886],[(34,3580)]⟩,
  ⟨7,[1376541251751,1410900990119,1446334470311,1480694208679,1515053947047,1550516856999,1584876595367,497831,530599],[(36,3582)]⟩,
  ⟨8,[564296,597064,1446331456584,1480691194952,1515050933320,1550523210824,1584882949192,1621519106120,1655878844488],[]⟩,
  ⟨6,[234534,1376540529702,1410900268070,1446332568614,365606,1515052045350,430118,462886],[(34,3586)]⟩,
  ⟨7,[1376541251751,1410900990119,1446334470311,1480694208679,1515053947047,1550516858023,1584876596391,497831,530599],[(36,3588)]⟩,
  ⟨8,[564296,597064,1446331456584,1480691194952,1515050933320,1550523210824,1584882949192,1621519106120,1655878844488],[]⟩,
  ⟨6,[234534,1376540562470,1410900300838,1446332568614,1480692306982,398374,430118,462886],[(34,3592)]⟩,
  ⟨7,[1376541251751,1410900990119,1446334470311,1480694208679,1515053947047,1550516859047,1584876597415,497831,530599],[(36,3594)]⟩,
  ⟨8,[564296,597064,1446331456584,1480691194952,1515050933320,1550523210824,1584882949192,1621519106120,1655878844488],[]⟩,
  ⟨6,[1342180758566,267302,1410900235302,332838,1480692339750,1515052078118,430118,462886],[(34,3598)]⟩,
  ⟨7,[1379960750151,1446331457607,1480691195975,1515050934343,1550523211847,1584882950215,1621519106119,1655878844487],[(4,3600),(516,3602)]⟩
]

private def rows75 : Array Advice := #[
  ⟨8,[497832,530600,564296,597064,629832,1410900990120,1446334470312,1480694208680,1515053947048,1550516857000],[]⟩,
  ⟨8,[302152,497832,530600,564296,597064,1446334470312,1480694208680,1515053947048,1550516857000,1584876595368],[]⟩,
  ⟨6,[1342180791334,267302,1410900268070,1446332601382,365606,1515052078118,430118,462886],[(34,3606)]⟩,
  ⟨7,[1379960750151,1446331457607,1480691195975,1515050934343,1550523211847,1584882950215,1621519106119,1655878844487],[(4,3608),(516,3610)]⟩,
  ⟨8,[497832,530600,564296,597064,629832,1410900990120,1446334470312,1480694208680,1515053947048,1550516858024],[]⟩,
  ⟨8,[302152,497832,530600,564296,597064,1446334470312,1480694208680,1515053947048,1550516858024,1584876596392],[]⟩,
  ⟨6,[1342180824102,267302,1410900300838,1446332601382,1480692339750,398374,430118,462886],[(34,3614)]⟩,
  ⟨7,[1379960750151,1446331457607,1480691195975,1515050934343,1550523211847,1584882950215,1621519106119,1655878844487],[(4,3616),(516,3618)]⟩,
  ⟨8,[497832,530600,564296,597064,629832,1410900990120,1446334470312,1480694208680,1515053947048,1550516859048],[]⟩,
  ⟨8,[302152,497832,530600,564296,597064,1446334470312,1480694208680,1515053947048,1550516859048,1584876597416],[]⟩,
  ⟨6,[1342180758566,1376540496934,300070,332838,1480692372518,1515052110886,430118,462886],[(34,3622)]⟩,
  ⟨7,[1414320488519,1446331458631,1480691196999,1515050935367,1550523212871,1584882951239,1621519106119,1655878844487],[(4,3624),(260,3626)]⟩,
  ⟨8,[564296,597064,629832,1414320488520,1446331458632,1480691197000,1515050935368,1550523212872,1584882951240],[]⟩,
  ⟨8,[297192,564296,597064,1448515471592,1481031059688,1515390798056,1550522288360,1584882026728,1621389248744,1655748987112],[]⟩,
  ⟨6,[1342180791334,1376540529702,300070,1446332634150,365606,1515052110886,430118,462886],[(34,3630)]⟩,
  ⟨7,[1414320488519,1446331458631,1480691196999,1515050935367,1550523212871,1584882951239,1621519106119,1655878844487],[(4,3632),(260,3634)]⟩,
  ⟨8,[564296,597064,629832,1414320488520,1446331458632,1480691197000,1515050935368,1550523212872,1584882951240],[]⟩,
  ⟨8,[297192,564296,597064,1446704875752,1482875209960,1515424352488,1550522288360,1584882026728,1621389248744,1655748987112],[]⟩,
  ⟨6,[1342180824102,1376540562470,300070,1446332634150,1480692372518,398374,430118,462886],[(34,3638)]⟩,
  ⟨7,[1414320488519,1446331458631,1480691196999,1515050935367,1550523212871,1584882951239,1621519106119,1655878844487],[(4,3640),(260,3642)]⟩,
  ⟨8,[564296,597064,629832,1414320488520,1446331458632,1480691197000,1515050935368,1550523212872,1584882951240],[]⟩,
  ⟨8,[297192,564296,597064,1446738430184,1481098168552,1517234948328,1550522288360,1584882026728,1621389248744,1655748987112],[]⟩,
  ⟨3,[131139,164867,197635,231427,264195],[(5,3646)]⟩,
  ⟨4,[164868,197636,231428,264196,297988,330756],[(3,3648)]⟩
]

private def rows76 : Array Advice := #[
  ⟨5,[364581,397349],[(2,3650),(66,3678),(130,3690),(258,3698),(514,3706),(1026,3716),(194,2684556151179),(322,2753275627915),(578,2824075479435),(1090,2892794956171),(386,528843),(642,3726),(1154,3732),(770,3738),(1282,3744),(1538,662091),(450,2684556151179),(706,2684556151179),(1218,2684556151179),(834,2753275627915),(1346,2753275627915),(1602,2824075479435),(898,528843),(1410,528843),(1666,662091),(1794,662091)]⟩,
  ⟨6,[364582,397350,431142,463910,496678],[(2,3652),(130,3654),(258,3656),(514,3658),(1026,3660),(386,528845),(642,3662),(1154,3666),(770,3670),(1282,3674),(1538,662093),(898,528845),(1410,528845),(1666,662093),(1794,662093)]⟩,
  ⟨7,[298055,330823,1551594687559,1585954425927,1620314164295,1655747644487,1690107382855,1724467121223],[(2308,2963594744335),(4356,3032314221071),(6148,795343),(6404,2963594744335)]⟩,
  ⟨8,[298056,330824,1346509999176,1481764969544,1516124707912,1551594687560,1585954425928,1620314164296,1655747644488,1690107382856],[]⟩,
  ⟨7,[298055,330823,1380869737543,1481764970567,1516124708935,1551594687559,1585954425927,1620314164295,1655747644487,1690107382855],[]⟩,
  ⟨10,[231530,264298,1415229474922,1481764971626,1516124709994,1551594686570,1585954424938,1620314163306,1655747643498,1690107381866],[]⟩,
  ⟨9,[231529,264297,1449589213289,1481764972649,1516124711017,1551594686569,1585954424937,1620314163305,1655747643497,1690107381865],[]⟩,
  ⟨8,[1346509999176,298056,330824,1481764969544,1516124707912,1551597079624,1585956817992,1620316556360,1655747644488],[(4,3664)]⟩,
  ⟨7,[298055,330823,565319,598087,630855,1481765921991,1516125660359,1551590597831,1585950336199,1620310074567],[]⟩,
  ⟨8,[1346509999176,298056,330824,1481764969544,1516124707912,1551597112392,1585956850760,1620316589128,1655747644488],[(4,3668)]⟩,
  ⟨7,[298055,330823,565319,598087,630855,1481765923015,1516125661383,1551590598855,1585950337223,1620310075591],[]⟩,
  ⟨7,[1380869737543,298055,330823,1481764970567,1516124708935,1551597079623,1585956817991,1620316556359,1655747644487],[(4,3672)]⟩,
  ⟨8,[298056,330824,564296,597064,629832,1481765921992,1516125660360,1551590597832,1585950336200,1620310074568],[]⟩,
  ⟨7,[1380869737543,298055,330823,1481764970567,1516124708935,1551597112391,1585956850759,1620316589127,1655747644487],[(4,3676)]⟩,
  ⟨8,[298056,330824,564296,597064,629832,1481765923016,1516125661384,1551590598856,1585950337224,1620310075592],[]⟩,
  ⟨6,[1342278075558,1376637813926,1412037739686,1446397478054,364582,397350,431142,463910],[(34,3680)]⟩,
  ⟨7,[298055,330823,1551594687559,1585954425927,1621387906119,1655747644487],[(4,3682),(260,3684),(2052,3686),(4100,3688),(2308,2963594744335),(4356,3032314221071),(6148,795343),(6404,2963594744335)]⟩,
  ⟨8,[298056,330824,564296,597064,629832,1551594687560,1585954425928,1621387906120,1655747644488],[]⟩,
  ⟨8,[298056,330824,564296,597064,1481797372136,1516157110504,1551590590696,1585950329064,1621383809256,1655743547624],[]⟩,
  ⟨8,[298056,330824,367688,564296,597064,1551595052104,1585954790472,1621388270664,1655748009032],[]⟩,
  ⟨8,[298056,330824,400456,564296,597064,1551595084872,1585954823240,1621388303432,1655748041800],[]⟩,
  ⟨6,[234534,1411972830246,1446332568614,364582,397350,431142,463910],[(2,3692),(258,3694)]⟩,
  ⟨8,[298056,330824,1345436257352,1481764936776,1516124675144,1551594687560,1585954425928,1621387906120,1655747644488,1690107382856],[]⟩,
  ⟨7,[1376637813927,298055,330823,1481764970567,1516124708935,1551594687559,1585954425927,1621620688039,1655980426407],[(36,3696)]⟩
]

private def rows77 : Array Advice := #[
  ⟨8,[298056,330824,564296,597064,1481764936776,1516124675144,1551793915080,1586153653448,1621387906120,1655747644488],[]⟩,
  ⟨6,[267302,1411972863014,1446332601382,364582,397350,431142,463910],[(2,3700),(130,3702)]⟩,
  ⟨7,[298055,330823,1379795995719,1481764937799,1516124676167,1551594687559,1585954425927,1621387906119,1655747644487,1690107382855],[]⟩,
  ⟨7,[1376637813959,298055,330823,1481764937799,1516124676167,1551827469511,1586187207879,1621387906119,1655747644487],[(68,3704)]⟩,
  ⟨8,[298056,330824,564296,597064,1481764969544,1516124707912,1551594687560,1585954425928,1621587133608,1655946871976],[]⟩,
  ⟨6,[1342180725798,1376540464166,300070,364582,397350,431142,463910],[(2,3708),(1026,3710)]⟩,
  ⟨10,[231530,264298,1414155733098,1481764938858,1516124677226,1551594686570,1585954424938,1621387905130,1655747643498,1690107381866],[]⟩,
  ⟨7,[298055,330823,1481803893831,1516163632199,1551597112391,1585956850759,1621389249607,1655748987975],[(4,3712),(260,3714)]⟩,
  ⟨8,[298056,330824,564296,597064,629832,1481803893832,1516163632200,1551597112392,1585956850760],[]⟩,
  ⟨8,[298056,330824,564296,597064,1481797372136,1516157110504,1551590590696,1585950329064,1621383809256,1655743547624],[]⟩,
  ⟨6,[1342180758566,1376540496934,332838,364582,397350,431142,463910],[(2,3718),(514,3720)]⟩,
  ⟨9,[231529,264297,1448515471465,1481764939881,1516124678249,1551594686569,1585954424937,1621387905129,1655747643497,1690107381865],[]⟩,
  ⟨7,[298055,330823,1481802845255,1516162583623,1551597079623,1585956817991,1621389282375,1655749020743],[(4,3722),(260,3724)]⟩,
  ⟨8,[298056,330824,564296,597064,629832,1481802845256,1516162583624,1551597079624,1585956817992],[]⟩,
  ⟨8,[298056,330824,564296,597064,1481797372136,1516157110504,1551590590696,1585950329064,1621383809256,1655743547624],[]⟩,
  ⟨6,[234534,1376540464166,300070,1446332568614,364582,397350,431142],[(2,3728)]⟩,
  ⟨8,[1345436257352,298056,330824,1481764936776,1516124675144,1551594687560,1587029511240,1621389249608,1655748987976],[(4,3730)]⟩,
  ⟨7,[298055,330823,565319,598087,630855,1481765921959,1516125660327,1551594687559,1587024077991,1621383816359],[]⟩,
  ⟨6,[234534,1376540496934,1411972830246,332838,364582,397350,431142],[(2,3734)]⟩,
  ⟨8,[1345436257352,298056,330824,1481764936776,1516124675144,1551594687560,1587029544008,1621389282376,1655749020744],[(4,3736)]⟩,
  ⟨7,[298055,330823,565319,598087,630855,1481765922983,1516125661351,1551594687559,1587024079015,1621383817383],[]⟩,
  ⟨6,[1342180725798,267302,300070,1446332601382,364582,397350,431142],[(2,3740)]⟩,
  ⟨7,[1379795995719,298055,330823,1481764937799,1516124676167,1551594687559,1587029511239,1621389249607,1655748987975],[(4,3742)]⟩,
  ⟨8,[298056,330824,564296,597064,629832,1481765921960,1516125660328,1551594687560,1587024077992,1621383816360],[]⟩
]

private def rows78 : Array Advice := #[
  ⟨6,[1342180758566,267302,1411972863014,332838,364582,397350,431142],[(2,3746)]⟩,
  ⟨7,[1379795995719,298055,330823,1481764937799,1516124676167,1551594687559,1587029544007,1621389282375,1655749020743],[(4,3748)]⟩,
  ⟨8,[298056,330824,564296,597064,629832,1481765922984,1516125661352,1551594687560,1587024079016,1621383817384],[]⟩
]

private def advice (i : ℕ) : Advice :=
  match i / 24 with
  | 0 => rows0[i % 24]?.getD default
  | 1 => rows1[i % 24]?.getD default
  | 2 => rows2[i % 24]?.getD default
  | 3 => rows3[i % 24]?.getD default
  | 4 => rows4[i % 24]?.getD default
  | 5 => rows5[i % 24]?.getD default
  | 6 => rows6[i % 24]?.getD default
  | 7 => rows7[i % 24]?.getD default
  | 8 => rows8[i % 24]?.getD default
  | 9 => rows9[i % 24]?.getD default
  | 10 => rows10[i % 24]?.getD default
  | 11 => rows11[i % 24]?.getD default
  | 12 => rows12[i % 24]?.getD default
  | 13 => rows13[i % 24]?.getD default
  | 14 => rows14[i % 24]?.getD default
  | 15 => rows15[i % 24]?.getD default
  | 16 => rows16[i % 24]?.getD default
  | 17 => rows17[i % 24]?.getD default
  | 18 => rows18[i % 24]?.getD default
  | 19 => rows19[i % 24]?.getD default
  | 20 => rows20[i % 24]?.getD default
  | 21 => rows21[i % 24]?.getD default
  | 22 => rows22[i % 24]?.getD default
  | 23 => rows23[i % 24]?.getD default
  | 24 => rows24[i % 24]?.getD default
  | 25 => rows25[i % 24]?.getD default
  | 26 => rows26[i % 24]?.getD default
  | 27 => rows27[i % 24]?.getD default
  | 28 => rows28[i % 24]?.getD default
  | 29 => rows29[i % 24]?.getD default
  | 30 => rows30[i % 24]?.getD default
  | 31 => rows31[i % 24]?.getD default
  | 32 => rows32[i % 24]?.getD default
  | 33 => rows33[i % 24]?.getD default
  | 34 => rows34[i % 24]?.getD default
  | 35 => rows35[i % 24]?.getD default
  | 36 => rows36[i % 24]?.getD default
  | 37 => rows37[i % 24]?.getD default
  | 38 => rows38[i % 24]?.getD default
  | 39 => rows39[i % 24]?.getD default
  | 40 => rows40[i % 24]?.getD default
  | 41 => rows41[i % 24]?.getD default
  | 42 => rows42[i % 24]?.getD default
  | 43 => rows43[i % 24]?.getD default
  | 44 => rows44[i % 24]?.getD default
  | 45 => rows45[i % 24]?.getD default
  | 46 => rows46[i % 24]?.getD default
  | 47 => rows47[i % 24]?.getD default
  | 48 => rows48[i % 24]?.getD default
  | 49 => rows49[i % 24]?.getD default
  | 50 => rows50[i % 24]?.getD default
  | 51 => rows51[i % 24]?.getD default
  | 52 => rows52[i % 24]?.getD default
  | 53 => rows53[i % 24]?.getD default
  | 54 => rows54[i % 24]?.getD default
  | 55 => rows55[i % 24]?.getD default
  | 56 => rows56[i % 24]?.getD default
  | 57 => rows57[i % 24]?.getD default
  | 58 => rows58[i % 24]?.getD default
  | 59 => rows59[i % 24]?.getD default
  | 60 => rows60[i % 24]?.getD default
  | 61 => rows61[i % 24]?.getD default
  | 62 => rows62[i % 24]?.getD default
  | 63 => rows63[i % 24]?.getD default
  | 64 => rows64[i % 24]?.getD default
  | 65 => rows65[i % 24]?.getD default
  | 66 => rows66[i % 24]?.getD default
  | 67 => rows67[i % 24]?.getD default
  | 68 => rows68[i % 24]?.getD default
  | 69 => rows69[i % 24]?.getD default
  | 70 => rows70[i % 24]?.getD default
  | 71 => rows71[i % 24]?.getD default
  | 72 => rows72[i % 24]?.getD default
  | 73 => rows73[i % 24]?.getD default
  | 74 => rows74[i % 24]?.getD default
  | 75 => rows75[i % 24]?.getD default
  | 76 => rows76[i % 24]?.getD default
  | 77 => rows77[i % 24]?.getD default
  | 78 => rows78[i % 24]?.getD default
  | _ => default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem whole : checkTree advice 9 0 1 [] = true := by
  decide +kernel

end W141

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 :=
  W141.completeOfTree W141.advice 9 W141.whole
