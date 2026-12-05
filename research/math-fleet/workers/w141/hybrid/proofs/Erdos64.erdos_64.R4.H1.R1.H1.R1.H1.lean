import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1
import Mathlib

/-! A triangle-free vertex forces an eight-cycle at these orders. For the remaining case, name a triangle and its six distinct external neighbors, then check every extension through 23 finite representatives. -/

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

end W141

namespace W141

open SimpleGraph

/-- A certificate can reuse an already refuted state after naming its vertices
by a duplicate-free list of indices in the current state. Only recorded edges
need to be preserved. -/
theorem realizes_relabel {V : Type*} {G : SimpleGraph V} {xs : List V} {fb : V}
    {k : ℕ} {E : Edges} (r : Realizes G xs fb k E) (names : List ℕ)
    (distinct : names.Nodup) (bound : ∀ j ∈ names, j < k)
    (target : Edges)
    (edges : ∀ e ∈ target,
      e.1 < names.length ∧ e.2 < names.length ∧
      ((named names 0 e.1, named names 0 e.2) ∈ E ∨
       (named names 0 e.2, named names 0 e.1) ∈ E)) :
    Realizes G (names.map (named xs fb)) fb names.length target := by
  let f := named xs fb
  have at_index (j : ℕ) (hj : j < names.length) :
      named (names.map f) fb j = f (named names 0 j) := by
    have hmap : j < (names.map f).length := by simpa using hj
    rw [named_of_lt (names.map f) fb hmap, named_of_lt names 0 hj, List.getElem_map]
  constructor
  · simp
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ distinct
    intro i j hi hj hij eq
    exact hij (named_injective_on_indices r.nodup fb
      (r.length_eq.symm ▸ bound i hi) (r.length_eq.symm ▸ bound j hj) eq)
  · intro e he
    obtain ⟨ha, hb, h⟩ := edges e he
    refine ⟨ha, hb, ?_⟩
    change G.Adj (named (names.map f) fb e.1) (named (names.map f) fb e.2)
    rw [at_index e.1 ha, at_index e.2 hb]
    rcases h with h | h
    · exact (r.edge _ h).2.2
    · exact (r.edge _ h).2.2.symm

end W141

namespace W141

open SimpleGraph Finset

/-- One numerically named representative of a graph-extension state. Each transition
contains a mask of old neighbors, an action code, and a relabeling word. Odd action
codes witness a cycle. Even action codes reference a preceding representative. -/
structure QuotientRow where
  order : ℕ
  edges : Edges
  pivot : ℕ
  denials : List ℕ
  transitions : List (ℕ × ℕ × ℕ)
  deriving Inhabited

def QuotientRow.blocks (r : QuotientRow) : Blockers :=
  r.denials.map fun w => (lastId w, decodePath w)

def relabelNames (n code : ℕ) : List ℕ :=
  if code = 0 then List.range n else (List.range n).map (wordAt code)

@[simp] theorem relabelNames_length (n code : ℕ) : (relabelNames n code).length = n := by
  unfold relabelNames
  split <;> simp

def copyOK (k : ℕ) (E : Edges) (child : QuotientRow) (code : ℕ) : Bool :=
  let names := relabelNames child.order code
  decide names.Nodup && names.all (fun x => decide (x < k)) &&
  child.edges.all (fun e => decide (e.1 < child.order ∧ e.2 < child.order) &&
    linked E (named names 0 e.1) (named names 0 e.2))

theorem copyOK_sound {V : Type*} {G : SimpleGraph V} {xs : List V} {fb : V}
    {k : ℕ} {E : Edges} (r : Realizes G xs fb k E) (child : QuotientRow) (code : ℕ)
    (cert : copyOK k E child code) :
    ∃ ys, Realizes G ys fb child.order child.edges := by
  let names := relabelNames child.order code
  change ((decide names.Nodup && names.all (fun x => decide (x < k))) &&
    child.edges.all (fun e => decide (e.1 < child.order ∧ e.2 < child.order) &&
      linked E (named names 0 e.1) (named names 0 e.2))) = true at cert
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at cert
  obtain ⟨⟨distinct, bounds⟩, allEdges⟩ := cert
  have size : names.length = child.order := relabelNames_length _ _
  refine ⟨names.map (named xs fb), ?_⟩
  rw [← size]
  refine realizes_relabel r names distinct bounds child.edges ?_
  intro e he
  obtain ⟨⟨hu, hv⟩, edge⟩ := allEdges e he
  exact ⟨size.symm ▸ hu, size.symm ▸ hv, by simpa [linked] using edge⟩

def actionOK (db : ℕ → QuotientRow) (idx : ℕ) (row : QuotientRow) (B : Finset ℕ) : Bool :=
  let action := ((row.transitions.find? (fun a => a.1 == stateKey B)).map Prod.snd).getD (1,0)
  let k := row.order + (4 - B.card)
  let E := growEdges row.edges row.pivot row.order B
  if action.1 % 2 = 1 then cycleWitness k E (action.1 / 2)
  else decide (action.1 / 2 < idx) && copyOK k E (db (action.1 / 2)) action.2

def quotientOK (db : ℕ → QuotientRow) (idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order) &&
    r.blocks.all (fun b => witnessed r.order r.edges r.pivot b.1 b.2) &&
    decide (∀ B ∈ oldChoices r.order r.edges r.pivot r.blocks, actionOK db idx r B = true)

theorem quotient_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, G.degree v = 4) (limit : Fintype.card V ≤ 20)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (db : ℕ → QuotientRow) (total : ℕ) (allGood : ∀ i : Fin total, quotientOK db i = true)
    (fb : V) : ∀ idx < total, ∀ xs,
      Realizes G xs fb (db idx).order (db idx).edges → False := by
  intro idx
  refine Nat.strong_induction_on idx ?_
  intro idx ih hi xs state
  let r := db idx
  have ok := allGood ⟨idx, hi⟩
  change ((decide (r.pivot < r.order) &&
      r.blocks.all (fun b => witnessed r.order r.edges r.pivot b.1 b.2)) &&
      decide (∀ B ∈ oldChoices r.order r.edges r.pivot r.blocks, actionOK db idx r B = true)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨hp, hblocks⟩, choices⟩ := ok
  let B := oldNeighborIds G xs fb (named xs fb r.pivot)
  have mem : B ∈ oldChoices r.order r.edges r.pivot r.blocks :=
    oldChoices_complete G hd limit h4 h8 state hp r.blocks hblocks
  have checked := choices B mem
  obtain ⟨ys, grown, _⟩ := realize_growth G hd limit state hp
  change Realizes G (xs ++ ys) fb (r.order + (4 - B.card))
    (growEdges r.edges r.pivot r.order B) at grown
  let a : ℕ × ℕ :=
    ((r.transitions.find? (fun t => t.1 == stateKey B)).map Prod.snd).getD (1, 0)
  let k := r.order + (4 - B.card)
  let edges := growEdges r.edges r.pivot r.order B
  change (if a.1 % 2 = 1 then cycleWitness k edges (a.1 / 2)
    else decide (a.1 / 2 < idx) && copyOK k edges (db (a.1 / 2)) a.2) = true at checked
  by_cases odd : a.1 % 2 = 1
  · rw [if_pos odd] at checked
    simp only [cycleWitness, Bool.and_eq_true] at checked
    exact witnessed_sound grown h4 h8 checked.1 (linked_sound grown checked.2)
  · rw [if_neg odd] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨less, copy⟩ := checked
    have earlier := of_decide_eq_true less
    obtain ⟨zs, sub⟩ := copyOK_sound grown _ _ copy
    exact ih _ earlier (lt_trans earlier hi) zs sub

theorem completeOfQuotient (db : ℕ → QuotientRow) (total root : ℕ)
    (within : root < total) (unitOrder : (db root).order = 1) (empty : (db root).edges = [])
    (checked : ∀ i : Fin total, quotientOK db i = true) :
    OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := by
  intro V G _ _ _ hd h4 lower upper
  by_contra h8
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have rootState : Realizes G [v] v (db root).order (db root).edges := by
    rw [unitOrder, empty]
    exact ⟨rfl, by simp, by simp⟩
  exact quotient_sound G hd upper h4 h8 db total checked v root within [v] rootState

end W141

/-! A four-edge path outside the closed neighborhood of a root closes through
the root when its endpoints have distinct parents. This applies both to paths
inside the second layer and to paths through an exterior vertex. -/

namespace W141.LeafPaths

open SimpleGraph Finset

def Away {V : Type*} (G : SimpleGraph V) (v x : V) : Prop :=
  x ≠ v ∧ ¬ G.Adj v x

theorem cycle_of_leaf_path {V : Type*} (G : SimpleGraph V)
    {v left right a b c d e : V}
    (vleft : G.Adj v left) (vright : G.Adj v right)
    (la : G.Adj left a) (er : G.Adj e right) (parents : left ≠ right)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (distinct : [a,b,c,d,e].Nodup)
    (away : ∀ x ∈ [a,b,c,d,e], Away G v x) : cycleGraph 8 ⊑ G := by
  have nd : ([a,b,c,d,e] ++ [right,v,left]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinct, ?_, ?_⟩
    · simp [vright.ne.symm, parents.symm, vleft.ne]
    · intro x hx y hy eq
      have h := away x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact h.2 (eq.symm ▸ vright)
      · exact h.1 eq
      · exact h.2 (eq.symm ▸ vleft)
  have ring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [a,b,c,d,e,right,v,left]
    (by simp) nd (by simp [ab, bc, cd, de, er, vright.symm, vleft]) (by simpa using la)
  simpa using ring

/-- Four vertices with different parent labels leave a choice after excluding
two vertices and one label. -/
theorem fourth_group {V P : Type*} (T : Finset V) (label : V → P)
    (size : T.card = 4) (inj : Set.InjOn label (T : Set V)) (a b c : V) :
    ∃ d ∈ T, d ≠ a ∧ d ≠ b ∧ label d ≠ label c := by
  classical
  by_contra none
  let S := (T.erase a).erase b
  have facts {x : V} (hx : x ∈ S) : x ∈ T ∧ x ≠ a ∧ x ≠ b := by
    obtain ⟨hb, ha⟩ := Finset.mem_erase.mp hx
    obtain ⟨ha, ht⟩ := Finset.mem_erase.mp ha
    exact ⟨ht, ha, hb⟩
  have same {x : V} (hx : x ∈ S) : label x = label c := by
    by_contra ne
    obtain ⟨ht, ha, hb⟩ := facts hx
    exact none ⟨x, ht, ha, hb, ne⟩
  have small : S.card ≤ 1 := Finset.card_le_one.mpr (by
    intro x hx y hy
    exact inj (facts hx).1 (facts hy).1 ((same hx).trans (same hy).symm))
  have erase_bound (A : Finset V) (x : V) : A.card ≤ (A.erase x).card + 1 := by
    by_cases hx : x ∈ A
    · rw [Finset.card_erase_of_mem hx]
      omega
    · simp [hx]
  have h₁ := erase_bound T a
  have h₂ := erase_bound (T.erase a) b
  change ((T.erase a).erase b).card ≤ 1 at small
  omega

/-- One exterior vertex reaching all four groups forbids a two-edge path from
any of its leaf neighbors. -/
theorem exterior_path_closes {V : Type*} (G : SimpleGraph V)
    {v q a b c : V} (T : Finset V) (parent : V → V)
    (size : T.card = 4) (inj : Set.InjOn parent (T : Set V))
    (targets : ∀ d ∈ T, G.Adj q d ∧ Away G v d ∧ G.Adj v (parent d) ∧ G.Adj (parent d) d)
    (vc : G.Adj v (parent c)) (pc : G.Adj (parent c) c)
    (qa : G.Adj q a) (ab : G.Adj a b) (bc : G.Adj b c)
    (distinct : [c,b,a,q].Nodup) (away : ∀ x ∈ [c,b,a,q], Away G v x) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨d, hd, hda, hdb, groups⟩ := fourth_group T parent size inj a b c
  obtain ⟨qd, dAway, vd, pd⟩ := targets d hd
  have hdc : d ≠ c := fun h => groups (congrArg parent h)
  have nd : ([c,b,a,q] ++ [d]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨distinct, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hdc.symm
    · exact hdb.symm
    · exact hda.symm
    · exact qd.ne
  refine cycle_of_leaf_path G vc vd pc pd.symm groups.symm bc.symm ab.symm qa.symm qd nd ?_
  intro x hx
  change x ∈ [c,b,a,q] ++ [d] at hx
  rcases List.mem_append.mp hx with h | h
  · exact away x h
  · obtain rfl := List.mem_singleton.mp h
    exact dAway

end W141.LeafPaths

/-! A minimum-degree-two subgraph of the leaf layer cannot contain a branch.
The argument uses the four-edge path obstruction and uniqueness of a neighbor
of a given parent label. -/

namespace W141.LeafPaths

open SimpleGraph

theorem no_branch_in_leaf_core {V P : Type*} (G : SimpleGraph V) (group : V → P)
    (square : ¬cycleGraph 4 ⊑ G)
    (different : ∀ {d e f}, G.Adj d e → G.Adj d f → group e = group f → e = f)
    (paths : ∀ {a b c d e}, G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → [a,b,c,d,e].Nodup → group a = group e)
    {d x y z : V} (dx : G.Adj d x) (dy : G.Adj d y) (dz : G.Adj d z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (cover : ∀ w, G.Adj d w → w = x ∨ w = y ∨ w = z)
    (first : ∀ c, G.Adj d c → ∃ b, G.Adj c b ∧ b ≠ d)
    (second : ∀ c b, G.Adj d c → G.Adj c b → ∃ a, G.Adj b a ∧ a ≠ c) : False := by
  have isolated {r s t : V} (dr : G.Adj d r) (ds : G.Adj d s) (dt : G.Adj d t)
      (rs : G.Adj r s) (tr : t ≠ r) (ts : t ≠ s)
      (all : ∀ w, G.Adj d w → w = r ∨ w = s ∨ w = t) :
      ∀ w, G.Adj d w → ¬ G.Adj t w := by
    intro w hw edge
    rcases all w hw with rfl | rfl | rfl
    · exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four dt edge rs ds.symm dr.ne ts)
    · exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four dt edge rs.symm dr.symm ds.ne tr)
    · exact edge.ne rfl
  obtain ⟨c, dc, unmatched⟩ :
      ∃ c, G.Adj d c ∧ ∀ w, G.Adj d w → ¬ G.Adj c w := by
    by_cases adj : G.Adj x y
    · exact ⟨z, dz, isolated dx dy dz adj xz.symm yz.symm cover⟩
    by_cases adj' : G.Adj x z
    · refine ⟨y, dy, isolated dx dz dy adj' xy.symm yz ?_⟩
      intro w hw
      rcases cover w hw with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · refine ⟨x, dx, ?_⟩
      intro w hw edge
      rcases cover w hw with rfl | rfl | rfl
      · exact edge.ne rfl
      · exact adj edge
      · exact adj' edge
  obtain ⟨b, cb, bd⟩ := first c dc
  obtain ⟨a, ba, ac⟩ := second c b dc cb
  have noBD : ¬ G.Adj b d := fun h => unmatched b h.symm cb
  have ad : a ≠ d := by
    rintro rfl
    exact noBD ba
  have noAD : ¬ G.Adj a d := fun h => square
    (OMA.R_Erdos64_erdos_64_R4.square_of_four ba.symm cb.symm dc.symm h.symm ac bd)
  have endpoint {w : V} (dw : G.Adj d w) (cw : c ≠ w) : group a = group w := by
    have aw : a ≠ w := by
      rintro rfl
      exact noAD dw.symm
    have bw : b ≠ w := by
      rintro rfl
      exact noBD dw.symm
    apply paths ba.symm cb.symm dc.symm dw
    simp [ba.ne.symm, ac, ad, aw, cb.ne.symm, bd, bw, dc.ne.symm, cw, dw.ne]
  rcases cover c dc with rfl | rfl | rfl
  · exact yz (different dy dz ((endpoint dy xy).symm.trans (endpoint dz xz)))
  · exact xz (different dx dz ((endpoint dx xy.symm).symm.trans (endpoint dz yz)))
  · exact xy (different dx dy ((endpoint dx xz.symm).symm.trans (endpoint dy yz.symm)))

theorem exterior_count {r internal exterior cross : ℕ}
    (leaf_degrees : 2 * internal + cross = 36)
    (exterior_degrees : 2 * exterior + cross = 4 * r)
    (sparse : internal ≤ 12) : 3 ≤ r ∧ (r = 3 → exterior = 0 ∧ internal = 12) := by
  omega

theorem no_local_degree_three {V P : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (group : V → P) (square : ¬cycleGraph 4 ⊑ G)
    (different : ∀ {d e f}, G.Adj d e → G.Adj d f → group e = group f → e = f)
    (paths : ∀ {a b c d e}, G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → [a,b,c,d,e].Nodup → group a = group e)
    {d : V} (deg : G.degree d = 3)
    (first : ∀ c, G.Adj d c → 2 ≤ G.degree c)
    (second : ∀ c b, G.Adj d c → G.Adj c b → 2 ≤ G.degree b) : False := by
  classical
  have dsize : (G.neighborFinset d).card = 3 := by rw [card_neighborFinset_eq_degree, deg]
  obtain ⟨x, y, z, xy, xz, yz, parts⟩ := Finset.card_eq_three.mp dsize
  have part (w : V) : G.Adj d w ↔ w = x ∨ w = y ∨ w = z := by
    rw [← G.mem_neighborFinset d w, parts]
    simp
  have another {u v : V} (edge : G.Adj u v) (room : 2 ≤ G.degree u) :
      ∃ w, G.Adj u w ∧ w ≠ v := by
    have pos : 0 < ((G.neighborFinset u).erase v).card := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr edge),
        card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp pos
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hw
    exact ⟨w, (G.mem_neighborFinset u w).mp mem, ne⟩
  apply no_branch_in_leaf_core G group square different paths
    ((part x).mpr (Or.inl rfl)) ((part y).mpr (Or.inr (Or.inl rfl)))
    ((part z).mpr (Or.inr (Or.inr rfl))) xy xz yz (fun w => (part w).mp)
  · intro c dc
    exact another dc.symm (first c dc)
  · intro c b dc cb
    exact another cb.symm (second c b dc cb)

/-- At equality an exterior neighbor cannot start a two-edge leaf path.
Consequently every neighbor of a vertex of degree at least two has degree
three. Such a configuration contradicts the local branching obstruction. -/
theorem no_propagating_leaf_degrees {V P : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (group : V → P) (square : ¬cycleGraph 4 ⊑ G)
    (different : ∀ {d e f}, G.Adj d e → G.Adj d f → group e = group f → e = f)
    (paths : ∀ {a b c d e}, G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → [a,b,c,d,e].Nodup → group a = group e)
    (propagate : ∀ {x y}, G.Adj x y → 2 ≤ G.degree x → G.degree y = 3)
    {start : V} (high : 2 ≤ G.degree start) : False := by
  classical
  obtain ⟨d, hd⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset start).card by rw [card_neighborFinset_eq_degree]; omega)
  have deg := propagate ((G.mem_neighborFinset start d).mp hd) high
  apply no_local_degree_three G group square different paths deg
  · intro c dc
    have hc := propagate dc (by omega)
    omega
  · intro c b dc cb
    have hc := propagate dc (by omega)
    have hb := propagate cb (by omega)
    omega

end W141.LeafPaths

/-! The second layer of a triangle-free vertex in a four-regular graph.
Every leaf has a unique parent. Parent labels distinguish the neighbors of
any other vertex outside the root's closed neighborhood. -/

namespace W141.LeafPaths

open SimpleGraph Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (v : V)

def secondLayer : Finset V :=
  (G.neighborFinset v).biUnion fun p => (G.neighborFinset p).erase v

theorem layer_membership {x : V} :
    x ∈ secondLayer G v ↔ x ≠ v ∧ ∃ p, G.Adj v p ∧ G.Adj p x := by
  constructor
  · intro hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
    exact ⟨ne, p, (G.mem_neighborFinset v p).mp hp, (G.mem_neighborFinset p x).mp mem⟩
  · rintro ⟨ne, p, vp, px⟩
    exact Finset.mem_biUnion.mpr ⟨p, (G.mem_neighborFinset v p).mpr vp,
      Finset.mem_erase.mpr ⟨ne, (G.mem_neighborFinset p x).mpr px⟩⟩

theorem layer_away (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    {x : V} (hx : x ∈ secondLayer G v) : Away G v x := by
  obtain ⟨ne, p, vp, px⟩ := (layer_membership G v).mp hx
  exact ⟨ne, triangle p x vp px⟩

theorem parents_unique (square : ¬cycleGraph 4 ⊑ G) {x : V}
    (hx : x ∈ secondLayer G v) : ∃! p, G.Adj v p ∧ G.Adj p x := by
  obtain ⟨ne, p, vp, px⟩ := (layer_membership G v).mp hx
  refine ⟨p, ⟨vp, px⟩, ?_⟩
  intro q hq
  by_contra qp
  exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four hq.1 hq.2 px.symm vp.symm ne.symm qp)

noncomputable def rootParent (square : ¬cycleGraph 4 ⊑ G) (x : ↥(secondLayer G v)) : V :=
  Classical.choose (parents_unique G v square x.property).exists

theorem rootParent_edges (square : ¬cycleGraph 4 ⊑ G) (x : ↥(secondLayer G v)) :
    G.Adj v (rootParent G v square x) ∧ G.Adj (rootParent G v square x) x.val :=
  Classical.choose_spec (parents_unique G v square x.property).exists

theorem distinct_neighbor_groups (square : ¬cycleGraph 4 ⊑ G) {u : V}
    (outside : Away G v u) {x y : ↥(secondLayer G v)} (ux : G.Adj u x.val)
    (uy : G.Adj u y.val) (same : rootParent G v square x = rootParent G v square y) :
    x = y := by
  obtain ⟨vp, px⟩ := rootParent_edges G v square x
  have py := (rootParent_edges G v square y).2
  rw [← same] at py
  apply Subtype.ext
  by_contra distinct
  have up : u ≠ rootParent G v square x := by
    intro eq
    exact outside.2 (eq.symm ▸ vp)
  exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four ux px.symm py uy.symm up distinct)

theorem twelve_leaves (degree : ∀ u, G.degree u = 4) (square : ¬cycleGraph 4 ⊑ G) :
    (secondLayer G v).card = 12 := by
  let S := G.neighborFinset v
  let branch (p : V) := (G.neighborFinset p).erase v
  have three (p : V) (hp : p ∈ S) : (branch p).card = 3 := by
    have pv := ((G.mem_neighborFinset v p).mp hp).symm
    rw [show branch p = (G.neighborFinset p).erase v from rfl,
      Finset.card_erase_of_mem ((G.mem_neighborFinset p v).mpr pv),
      card_neighborFinset_eq_degree, degree p]
  have separate : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (branch p) (branch q) := by
    intro p hp q hq pq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨nv, px⟩ := Finset.mem_erase.mp hx
    obtain ⟨_, qx⟩ := Finset.mem_erase.mp hy
    exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four
      ((G.mem_neighborFinset v p).mp hp) ((G.mem_neighborFinset p x).mp px)
      ((G.mem_neighborFinset q x).mp qx).symm ((G.mem_neighborFinset v q).mp hq).symm nv.symm pq)
  change (S.biUnion branch).card = 12
  rw [Finset.card_biUnion separate, Finset.sum_congr rfl (fun p hp => three p hp),
    Finset.sum_const, smul_eq_mul]
  change (G.neighborFinset v).card * 3 = 12
  rw [card_neighborFinset_eq_degree, degree v]

theorem closed_ball_card (degree : ∀ u, G.degree u = 4) (square : ¬cycleGraph 4 ⊑ G)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x) :
    (insert v (G.neighborFinset v ∪ secondLayer G v)).card = 17 := by
  have disjoint : Disjoint (G.neighborFinset v) (secondLayer G v) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (layer_away G v triangle h).2 ((G.mem_neighborFinset v x).mp hx)
  have outside : v ∉ G.neighborFinset v ∪ secondLayer G v := by
    intro present
    rcases Finset.mem_union.mp present with h | h
    · exact (G.loopless.irrefl v) ((G.mem_neighborFinset v v).mp h)
    · exact ((layer_membership G v).mp h).1 rfl
  rw [Finset.card_insert_of_notMem outside, Finset.card_union_of_disjoint disjoint,
    card_neighborFinset_eq_degree, degree v, twelve_leaves G v degree square]

end

end W141.LeafPaths

/-! Ordered incidences of a leaf graph. Removing a vertex of degree at most
one preserves the inequality needed to extract a branching two-core. -/

namespace W141.LeafPaths

open SimpleGraph Finset

section

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edgeWeight (u v : V) : ℕ := if G.Adj u v then 1 else 0

def degreeIn (S : Finset V) (v : V) : ℕ := ∑ w ∈ S, edgeWeight G v w

def incidence (S T : Finset V) : ℕ := ∑ v ∈ S, degreeIn G T v

theorem edgeWeight_symm (u v : V) : edgeWeight G u v = edgeWeight G v u := by
  by_cases h : G.Adj u v
  · simp [edgeWeight, h, h.symm]
  · have reverse : ¬ G.Adj v u := fun edge => h edge.symm
    simp [edgeWeight, h, reverse]

theorem degreeIn_eq_card (S : Finset V) (v : V) :
    degreeIn G S v = (S.filter (G.Adj v)).card := by
  unfold degreeIn edgeWeight
  rw [← Finset.sum_filter]
  simp

theorem incidence_symm (S T : Finset V) : incidence G S T = incidence G T S := by
  unfold incidence degreeIn
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => edgeWeight_symm G w v))

theorem degreeIn_insert {S : Finset V} {u : V} (hu : u ∉ S) (v : V) :
    degreeIn G (insert u S) v = edgeWeight G v u + degreeIn G S v := by
  simp [degreeIn, hu]

theorem incidence_insert {S : Finset V} {u : V} (hu : u ∉ S) :
    incidence G (insert u S) (insert u S) = incidence G S S + 2 * degreeIn G S u := by
  unfold incidence
  rw [Finset.sum_insert hu]
  simp only [degreeIn_insert G hu, Finset.sum_add_distrib]
  have zero : edgeWeight G u u = 0 := by simp [edgeWeight]
  have reversed : (∑ x ∈ S, edgeWeight G x u) = degreeIn G S u :=
    Finset.sum_congr rfl (fun x _ => edgeWeight_symm G x u)
  rw [zero, reversed]
  omega

/-- If every induced subgraph with minimum degree at least two has maximum
degree at most two, there are at most two ordered incident edges per vertex
on average. -/
theorem sparse_of_no_branching_core (A : Finset V)
    (core : ∀ S ⊆ A, (∀ v ∈ S, 2 ≤ degreeIn G S v) → ∀ v ∈ S, degreeIn G S v ≤ 2) :
    incidence G A A ≤ 2 * A.card := by
  suffices bound : ∀ n (S : Finset V), S ⊆ A → S.card = n →
      incidence G S S ≤ 2 * S.card from bound A.card A (fun _ h => h) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S sub size
    by_cases minimum : ∀ x ∈ S, 2 ≤ degreeIn G S x
    · calc
        incidence G S S ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum (core S sub minimum)
        _ = 2 * S.card := by simp [mul_comm]
    · push_neg at minimum
      obtain ⟨x, hx, low⟩ := minimum
      let B := S.erase x
      have absent : x ∉ B := by simp [B]
      have restore : insert x B = S := Finset.insert_erase hx
      have less : B.card < n := by
        rw [← size]
        exact Finset.card_erase_lt_of_mem hx
      have inductionBound := ih B.card less B (fun _ h => sub (Finset.mem_of_mem_erase h)) rfl
      have count := incidence_insert G absent
      have card := Finset.card_insert_of_notMem absent
      have unchanged := degreeIn_insert G absent x
      rw [restore] at count card unchanged
      have zero : edgeWeight G x x = 0 := by simp [edgeWeight]
      omega

end

end W141.LeafPaths

/-! The second-layer incidence bound for the actual graph. Restricting to an
arbitrary subset of leaves preserves the parent-label and four-path obstructions. -/

namespace W141.LeafPaths

open SimpleGraph Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degreeIn_eq_induced (S : Finset V) (x : ↥S) :
    degreeIn G S x.val = (G.induce (S : Set V)).degree x := by
  classical
  have eq := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce
    (G := G) (s := (S : Set V)) x)
  have filter : S.filter (G.Adj x.val) = G.neighborFinset x.val ∩ S := by
    ext y
    simp [and_comm]
  simp [card_neighborFinset_eq_degree] at eq
  rw [degreeIn_eq_card, filter]
  have changeInstance (H : SimpleGraph ↥S) (z : ↥S)
      (I J : Fintype (H.neighborSet z)) :
      @SimpleGraph.degree _ H z I = @SimpleGraph.degree _ H z J := by
    rw [Subsingleton.elim I J]
  exact eq.symm.trans (changeInstance _ _ _ _)

theorem leaf_degreeIn_le_three (v : V) (regular : ∀ w, G.degree w = 4)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    (S : Finset V) (sub : S ⊆ secondLayer G v) {x : V} (hx : x ∈ S) :
    degreeIn G S x ≤ 3 := by
  obtain ⟨_, p, vp, px⟩ := (layer_membership G v).mp (sub hx)
  have inc : S.filter (G.Adj x) ⊆ (G.neighborFinset x).erase p := by
    intro y hy
    obtain ⟨hs, xy⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_erase.mpr
    refine ⟨?_, (G.mem_neighborFinset x y).mpr xy⟩
    rintro rfl
    exact (layer_away G v triangle (sub hs)).2 vp
  have upper := Finset.card_le_card inc
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x p).mpr px.symm),
    card_neighborFinset_eq_degree, regular x] at upper
  exact (degreeIn_eq_card G S x).le.trans upper

theorem secondLayer_incidence (v : V) (regular : ∀ w, G.degree w = 4)
    (square : ¬cycleGraph 4 ⊑ G) (eight : ¬cycleGraph 8 ⊑ G)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x) :
    incidence G (secondLayer G v) (secondLayer G v) ≤ 24 := by
  classical
  have bound := sparse_of_no_branching_core G (secondLayer G v)
  rw [twelve_leaves G v regular square] at bound
  apply bound
  intro S sub minimum x hx
  by_contra failure
  let F := G.induce (S : Set V)
  let leaf (t : ↥S) : ↥(secondLayer G v) := ⟨t.val, sub t.property⟩
  let parent (t : ↥S) := rootParent G v square (leaf t)
  have noSquare : ¬cycleGraph 4 ⊑ F := fun copy => square
    (copy.trans (show F ⊑ G from ⟨SimpleGraph.Copy.induce G (S : Set V)⟩))
  have sep : ∀ {d e f : ↥S}, F.Adj d e → F.Adj d f → parent e = parent f → e = f := by
    intro d e f de df eq
    have same : leaf e = leaf f := distinct_neighbor_groups G v square
      (layer_away G v triangle (sub d.property)) de df eq
    apply Subtype.ext
    exact congrArg (fun z : ↥(secondLayer G v) => z.val) same
  have paths : ∀ {a b c d e : ↥S}, F.Adj a b → F.Adj b c → F.Adj c d →
      F.Adj d e → [a,b,c,d,e].Nodup → parent a = parent e := by
    intro a b c d e ab bc cd de nd
    by_contra groups
    obtain ⟨va, pa⟩ := rootParent_edges G v square (leaf a)
    obtain ⟨ve, pe⟩ := rootParent_edges G v square (leaf e)
    apply eight
    apply cycle_of_leaf_path G va ve pa pe.symm groups ab bc cd de
    · change [a.val,b.val,c.val,d.val,e.val].Nodup
      simpa only [List.map_cons, List.map_nil] using
        (List.Nodup.map (f := (Subtype.val : ↥S → V)) Subtype.val_injective nd)
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact layer_away G v triangle (sub a.property)
      · exact layer_away G v triangle (sub b.property)
      · exact layer_away G v triangle (sub c.property)
      · exact layer_away G v triangle (sub d.property)
      · exact layer_away G v triangle (sub e.property)
  let atX : ↥S := ⟨x, hx⟩
  have upper := leaf_degreeIn_le_three G v regular triangle S sub hx
  have deg : F.degree atX = 3 := by
    change (G.induce (S : Set V)).degree atX = 3
    rw [← degreeIn_eq_induced G S atX]
    change degreeIn G S x = 3
    omega
  have two (u : ↥S) : 2 ≤ F.degree u := (minimum u.val u.property).trans
    (degreeIn_eq_induced G S u).le
  exact no_local_degree_three F parent noSquare sep paths deg
    (fun c _ => two c) (fun _ b _ _ => two b)

end

end W141.LeafPaths

/-! Vertex and incidence counts outside the closed two-ball. At order at most
twenty, the exterior consists of three independent vertices. -/

namespace W141.LeafPaths

open SimpleGraph Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (v : V)

def exterior : Finset V :=
  Finset.univ \ insert v (G.neighborFinset v ∪ secondLayer G v)

theorem mem_exterior {w : V} :
    w ∈ exterior G v ↔ Away G v w ∧ w ∉ secondLayer G v := by
  simp [exterior, Away, not_or, and_assoc]

theorem exterior_card (regular : ∀ x, G.degree x = 4) (square : ¬cycleGraph 4 ⊑ G)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x) :
    (exterior G v).card = Fintype.card V - 17 := by
  rw [exterior, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    closed_ball_card G v regular square triangle]

private theorem region_degree_sum (x : V) (N : Finset V)
    (partition : (secondLayer G v).filter (G.Adj x) ∪
      (exterior G v).filter (G.Adj x) = N) :
    degreeIn G (secondLayer G v) x + degreeIn G (exterior G v) x = N.card := by
  have separate : Disjoint ((secondLayer G v).filter (G.Adj x)) ((exterior G v).filter (G.Adj x)) := by
    apply Finset.disjoint_left.mpr
    intro y h u
    exact ((mem_exterior G v).mp (Finset.mem_filter.mp u).1).2 (Finset.mem_filter.mp h).1
  rw [degreeIn_eq_card, degreeIn_eq_card, ← Finset.card_union_of_disjoint separate, partition]

theorem leaf_nonparent_degree (regular : ∀ x, G.degree x = 4) (square : ¬cycleGraph 4 ⊑ G)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    {x : V} (hx : x ∈ secondLayer G v) :
    degreeIn G (secondLayer G v) x + degreeIn G (exterior G v) x = 3 := by
  obtain ⟨p, ⟨vp, px⟩, unique⟩ := parents_unique G v square hx
  have sum := region_degree_sum G v x ((G.neighborFinset x).erase p) (by
    ext y
    constructor
    · intro belongs
      have toErase (out : Away G v y) (adj : G.Adj x y) : y ∈ (G.neighborFinset x).erase p := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, (G.mem_neighborFinset x y).mpr adj⟩
        rintro rfl
        exact out.2 vp
      rcases Finset.mem_union.mp belongs with l | u
      · obtain ⟨h, e⟩ := Finset.mem_filter.mp l
        exact toErase (layer_away G v triangle h) e
      · obtain ⟨h, e⟩ := Finset.mem_filter.mp u
        exact toErase ((mem_exterior G v).mp h).1 e
    · intro belongs
      obtain ⟨yp, adj⟩ := Finset.mem_erase.mp belongs
      have xy := (G.mem_neighborFinset x y).mp adj
      by_cases l : y ∈ secondLayer G v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨l, xy⟩)
      · have apart : Away G v y := by
          refine ⟨?_, ?_⟩
          · intro equal
            exact (layer_away G v triangle hx).2 (equal ▸ xy.symm)
          · intro vy
            exact yp (unique y ⟨vy, xy.symm⟩)
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(mem_exterior G v).mpr ⟨apart, l⟩, xy⟩))
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x p).mpr px.symm),
    card_neighborFinset_eq_degree, regular x] at sum
  exact sum

theorem outside_degree (regular : ∀ x, G.degree x = 4) {x : V} (hx : x ∈ exterior G v) :
    degreeIn G (secondLayer G v) x + degreeIn G (exterior G v) x = 4 := by
  obtain ⟨outside, far⟩ := (mem_exterior G v).mp hx
  have sum := region_degree_sum G v x (G.neighborFinset x) (by
    ext y
    constructor
    · intro belongs
      rcases Finset.mem_union.mp belongs with h | h <;>
        exact (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp h).2
    · intro belongs
      have xy := (G.mem_neighborFinset x y).mp belongs
      by_cases l : y ∈ secondLayer G v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨l, xy⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨(mem_exterior G v).mpr ⟨⟨?_, ?_⟩, l⟩, xy⟩
        · rintro rfl
          exact outside.2 xy.symm
        · intro vy
          exact far ((layer_membership G v).mpr ⟨outside.1, y, vy, xy.symm⟩))
  rwa [card_neighborFinset_eq_degree, regular x] at sum

theorem exterior_balance (regular : ∀ x, G.degree x = 4) (square : ¬cycleGraph 4 ⊑ G)
    (eight : ¬cycleGraph 8 ⊑ G) (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    (order : Fintype.card V ≤ 20) :
    (exterior G v).card = 3 ∧ incidence G (exterior G v) (exterior G v) = 0 ∧
      incidence G (secondLayer G v) (secondLayer G v) = 24 := by
  let L := secondLayer G v
  let U := exterior G v
  have twelve : L.card = 12 := twelve_leaves G v regular square
  have exteriorSize : U.card = Fintype.card V - 17 := exterior_card G v regular square triangle
  have first : incidence G L L + incidence G L U = 36 := by
    unfold incidence
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ L, 3 := Finset.sum_congr rfl (fun x hx => leaf_nonparent_degree G v regular square triangle hx)
      _ = 36 := by simp [twelve]
  have second : incidence G U L + incidence G U U = 4 * U.card := by
    unfold incidence
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ U, 4 := Finset.sum_congr rfl (fun x hx => outside_degree G v regular hx)
      _ = 4 * U.card := by simp [mul_comm]
  rw [incidence_symm G U L] at second
  have sparse : incidence G L L ≤ 24 := secondLayer_incidence G v regular square eight triangle
  change U.card = 3 ∧ incidence G U U = 0 ∧ incidence G L L = 24
  omega

end

end W141.LeafPaths

/-! The triangle-free-root subcase at all orders up to twenty. -/

namespace W141.LeafPaths

open SimpleGraph Finset

theorem triangle_free_vertex_forces_eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (regular : ∀ x, G.degree x = 4)
    (square : ¬cycleGraph 4 ⊑ G) (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    (order : Fintype.card V ≤ 20) : cycleGraph 8 ⊑ G := by
  classical
  by_contra eight
  let L := secondLayer G v
  let U := exterior G v
  let F := G.induce (L : Set V)
  let label (w : V) := if h : w ∈ L then rootParent G v square ⟨w, h⟩ else v
  let group (w : ↥L) := label w.val
  have labelEdges {w : V} (hw : w ∈ L) : G.Adj v (label w) ∧ G.Adj (label w) w := by
    simpa [label, hw] using rootParent_edges G v square ⟨w, hw⟩
  have uniqueGroup {u x y : V} (out : Away G v u) (hx : x ∈ L) (hy : y ∈ L)
      (ux : G.Adj u x) (uy : G.Adj u y) (same : label x = label y) : x = y := by
    have eq : (⟨x,hx⟩ : ↥L) = ⟨y,hy⟩ := distinct_neighbor_groups G v square out ux uy
      (by simpa [label, hx, hy] using same)
    exact congrArg (fun z : ↥L => z.val) eq
  have sep : ∀ {d e f : ↥L}, F.Adj d e → F.Adj d f → group e = group f → e = f := by
    intro d e f de df same
    exact Subtype.ext (uniqueGroup (layer_away G v triangle d.property) e.property f.property de df same)
  have paths : ∀ {a b c d e : ↥L}, F.Adj a b → F.Adj b c → F.Adj c d →
      F.Adj d e → [a,b,c,d,e].Nodup → group a = group e := by
    intro a b c d e ab bc cd de nd
    by_contra different
    obtain ⟨va, pa⟩ := labelEdges a.property
    obtain ⟨ve, pe⟩ := labelEdges e.property
    apply eight
    apply cycle_of_leaf_path G va ve pa pe.symm different ab bc cd de
    · change [a.val,b.val,c.val,d.val,e.val].Nodup
      simpa only [List.map_cons, List.map_nil] using
        (List.Nodup.map (f := (Subtype.val : ↥L → V)) Subtype.val_injective nd)
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact layer_away G v triangle a.property
      · exact layer_away G v triangle b.property
      · exact layer_away G v triangle c.property
      · exact layer_away G v triangle d.property
      · exact layer_away G v triangle e.property
  obtain ⟨_, empty, count⟩ := exterior_balance G v regular square eight triangle order
  change incidence G U U = 0 at empty
  change incidence G L L = 24 at count
  have twelve : L.card = 12 := twelve_leaves G v regular square
  have outsideNeighbors {q : V} (hq : q ∈ U) : G.neighborFinset q ⊆ L := by
    have single : degreeIn G U q ≤ incidence G U U :=
      Finset.single_le_sum (fun u _ => Nat.zero_le (degreeIn G U u)) hq
    have total := outside_degree G v regular hq
    change degreeIn G L q + degreeIn G U q = 4 at total
    have allFour : (L.filter (G.Adj q)).card = 4 := by
      rw [← degreeIn_eq_card G L q]
      omega
    have subset : L.filter (G.Adj q) ⊆ G.neighborFinset q :=
      fun _ h => (G.mem_neighborFinset q _).mpr (Finset.mem_filter.mp h).2
    have eq := Finset.eq_of_subset_of_card_le subset
      (show (G.neighborFinset q).card ≤ (L.filter (G.Adj q)).card by
        rw [card_neighborFinset_eq_degree, regular q, allFour])
    rw [← eq]
    exact Finset.filter_subset _ _
  have high : ∃ w ∈ L, 2 ≤ degreeIn G L w := by
    by_contra none
    have thin (w : V) (hw : w ∈ L) : degreeIn G L w ≤ 1 := by
      by_contra fail
      exact none ⟨w, hw, by omega⟩
    have small : incidence G L L ≤ L.card := calc
      incidence G L L ≤ ∑ _ ∈ L, 1 := Finset.sum_le_sum thin
      _ = L.card := by simp
    omega
  obtain ⟨w, hw, large⟩ := high
  let start : ↥L := ⟨w,hw⟩
  have startHigh : 2 ≤ F.degree start := large.trans (degreeIn_eq_induced G L start).le
  have noSquare : ¬cycleGraph 4 ⊑ F := fun copy => square
    (copy.trans (show F ⊑ G from ⟨SimpleGraph.Copy.induce G (L : Set V)⟩))
  apply no_propagating_leaf_degrees F group noSquare sep paths _ startHigh
  intro x y xy many
  by_contra wrong
  have ys := leaf_nonparent_degree G v regular square triangle y.property
  change degreeIn G L y.val + degreeIn G U y.val = 3 at ys
  have cap : degreeIn G L y.val = F.degree y := degreeIn_eq_induced G L y
  have pos : 0 < (U.filter (G.Adj y.val)).card := by
    rw [← degreeIn_eq_card G U y.val]
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp pos
  obtain ⟨inU, yq⟩ := Finset.mem_filter.mp hq
  obtain ⟨out, noLeaf⟩ := (mem_exterior G v).mp inU
  have last : 0 < ((F.neighborFinset x).erase y).card := by
    rw [Finset.card_erase_of_mem ((F.mem_neighborFinset x y).mpr xy), card_neighborFinset_eq_degree]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp last
  obtain ⟨cy, xc'⟩ := Finset.mem_erase.mp hc
  have xc : F.Adj x c := (F.mem_neighborFinset x c).mp xc'
  have cyV : c.val ≠ y.val := fun eq => cy (Subtype.ext eq)
  have outsideEach (t : ↥L) : t.val ≠ q := fun eq => noLeaf (eq ▸ t.property)
  have nd : [c.val,x.val,y.val,q].Nodup := by
    have cx : c.val ≠ x.val := (show G.Adj x.val c.val from xc).ne.symm
    have xy' : x.val ≠ y.val := (show G.Adj x.val y.val from xy).ne
    simp [cx, cyV, outsideEach c, xy', outsideEach x, outsideEach y]
  apply eight
  apply exterior_path_closes G (v := v) (q := q) (a := y.val) (b := x.val) (c := c.val)
    (G.neighborFinset q) label
    (by rw [card_neighborFinset_eq_degree, regular q])
  · intro i hi j hj eq
    exact uniqueGroup out (outsideNeighbors inU hi) (outsideNeighbors inU hj)
      ((G.mem_neighborFinset q i).mp hi) ((G.mem_neighborFinset q j).mp hj) eq
  · intro i hi
    have leaf := outsideNeighbors inU hi
    exact ⟨(G.mem_neighborFinset q i).mp hi, layer_away G v triangle leaf, labelEdges leaf⟩
  · exact (labelEdges c.property).1
  · exact (labelEdges c.property).2
  · exact yq.symm
  · exact (show G.Adj x.val y.val from xy).symm
  · exact xc
  · exact nd
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact layer_away G v triangle c.property
    · exact layer_away G v triangle x.property
    · exact layer_away G v triangle y.property
    · exact out

end W141.LeafPaths

/-! Every triangle in a four-regular square-free graph realizes the nine-vertex
partial graph at row 22 of the compact certificate. -/

namespace W141

open SimpleGraph

def triangleNineEdges : Edges :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,5), (1,6), (2,7), (2,8)]

private theorem two_fresh_at_triangle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (base : List V) (nd : base.Nodup) (u : V)
    (old : (base.filter (fun w => decide (G.Adj u w))).length = 2)
    (quartic : G.degree u = 4) :
    ∃ x y, [x,y].Nodup ∧ ∀ z ∈ [x,y], G.Adj u z ∧ z ∉ base := by
  obtain ⟨fresh, distinct, members, count, _⟩ := name_new_neighbors G base nd u
  rw [old, quartic] at count
  have len : fresh.length = 2 := by omega
  rcases fresh with _ | ⟨x, rest⟩
  · simp at len
  rcases rest with _ | ⟨y, rest⟩
  · simp at len
  have empty : rest = [] := by
    have zero : rest.length = 0 := by
      simp only [List.length_cons] at len
      omega
    simpa using zero
  subst rest
  exact ⟨x, y, (List.nodup_append.mp distinct).2.1, fun z hz => (members z).mp hz⟩

private theorem extend_distinct {V : Type*} {s t : List V} (hs : s.Nodup) (ht : t.Nodup)
    (fresh : ∀ x ∈ t, x ∉ s) : (s ++ t).Nodup := by
  exact List.nodup_append.mpr ⟨hs, ht, fun a ha b hb eq => fresh b hb (eq ▸ ha)⟩

theorem realizes_triangle_nine {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ x, G.degree x = 4) (square : ¬ cycleGraph 4 ⊑ G)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) :
    ∃ xs, Realizes G xs a 9 triangleNineEdges := by
  classical
  let base := [a,b,c]
  have baseND : base.Nodup := by simp [base, ab.ne, ac.ne, bc.ne]
  obtain ⟨a0,a1,ad,ha⟩ := two_fresh_at_triangle G base baseND a (by simp [base, ab, ac]) (regular a)
  obtain ⟨b0,b1,bd,hb⟩ := two_fresh_at_triangle G base baseND b (by simp [base, ab.symm, bc]) (regular b)
  obtain ⟨c0,c1,cd,hc⟩ := two_fresh_at_triangle G base baseND c (by simp [base, ac.symm, bc.symm]) (regular c)
  have separate {p q r : V} (pr : G.Adj p r) (qr : G.Adj q r) (pq : p ≠ q) (hr : r ∈ base)
      {s t : List V} (left : ∀ z ∈ s, G.Adj p z ∧ z ∉ base)
      (right : ∀ z ∈ t, G.Adj q z ∧ z ∉ base) {x : V} (hx : x ∈ s) (hy : x ∈ t) : False := by
    have rx : r ≠ x := fun eq => (left x hx).2 (eq ▸ hr)
    exact square (OMA.R_Erdos64_erdos_64_R4.square_of_four
      pr qr.symm (right x hy).1 (left x hx).1.symm pq rx)
  have nad := extend_distinct baseND ad (fun x hx => (ha x hx).2)
  have nab := extend_distinct nad bd (by
    intro x hx hold
    rcases List.mem_append.mp hold with h | h
    · exact (hb x hx).2 h
    · exact separate ac bc ab.ne (by simp [base]) ha hb h hx)
  have nall := extend_distinct nab cd (by
    intro x hx hold
    rcases List.mem_append.mp hold with prior | h
    · rcases List.mem_append.mp prior with h | h
      · exact (hc x hx).2 h
      · exact separate ab bc.symm ac.ne (by simp [base]) ha hc h hx
    · exact separate ab.symm ac.symm bc.ne (by simp [base]) hb hc h hx)
  refine ⟨[a,b,c,a0,a1,b0,b1,c0,c1], rfl, nall, ?_⟩
  intro e he
  simp only [triangleNineEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by decide, ab⟩
  · exact ⟨by decide, by decide, ac⟩
  · exact ⟨by decide, by decide, (ha a0 (by simp)).1⟩
  · exact ⟨by decide, by decide, (ha a1 (by simp)).1⟩
  · exact ⟨by decide, by decide, bc⟩
  · exact ⟨by decide, by decide, (hb b0 (by simp)).1⟩
  · exact ⟨by decide, by decide, (hb b1 (by simp)).1⟩
  · exact ⟨by decide, by decide, (hc c0 (by simp)).1⟩
  · exact ⟨by decide, by decide, (hc c1 (by simp)).1⟩

theorem quotient_from_triangle {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ x, G.degree x = 4) (order : Fintype.card V ≤ 20)
    (square : ¬ cycleGraph 4 ⊑ G) (eight : ¬ cycleGraph 8 ⊑ G)
    (db : ℕ → QuotientRow) (total root : ℕ) (within : root < total)
    (size : (db root).order = 9) (edges : (db root).edges = triangleNineEdges)
    (checked : ∀ i : Fin total, quotientOK db i = true)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
  obtain ⟨xs, realization⟩ := realizes_triangle_nine G regular square ab ac bc
  apply quotient_sound G regular order square eight db total checked a root within xs
  simpa only [size, edges] using realization

end W141

/-! The triangle-free-root proof and finite certificate for graphs containing a triangle. -/

namespace W141.Hybrid

open SimpleGraph

private def cardRow0 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,12),(11,15),(11,16),(11,17),(12,18),(12,19)], 6, [1376540562470,1410900300838,1445260039206,1550486737958,1584846476326], [(32930,461133,0),(65698,461133,0),(131234,461133,0),(262306,461133,0),(524450,461133,0),(98338,3253647444301,0),(163874,3253647444301,0),(294946,3253647444301,0),(557090,3253647444301,0),(196642,3322366921037,0),(327714,3322366921037,0),(589858,3322366921037,0),(393250,3391086397773,0),(655394,3391086397773,0),(786466,1204557,0),(98434,3253664549325,0),(163970,3253664549325,0),(295042,3253664549325,0),(557186,3253664549325,0),(196738,3322384026061,0),(327810,3322384026061,0),(589954,3322384026061,0),(393346,3391103502797,0),(655490,3391103502797,0),(786562,3461953358285,0),(229378,1072077,0),(360450,1072077,0),(622594,1072077,0),(425986,1137613,0),(688130,1137613,0),(819202,1270925,0),(458754,1137677,0),(720898,1137677,0),(851970,1270925,0),(917506,1270925,0)]⟩

private def cardRow1 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,12),(11,15),(15,16),(15,17),(15,18)], 6, [1283527409702,1376540529702,1410900268070,1445260006438,1550596805670,1584956544038,1665745944614,1700105682982,1734465421350], [(4226,3047489014221,0)]⟩

private def cardRow2 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,12),(11,15)], 15, [1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655,1550583895407,1584943633775], [(2048,2,0)]⟩

private def cardRow3 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,12),(8,12),(11,15),(11,16),(11,17),(12,18)], 13, [1284465757325,1306924253325,1341283991693,1387443260557,1411177873549,1445537611917,1731142356109], [(49168,4,720214411954966713479523),(81936,4,720214411954965673292131),(147472,4,720214411954931347108195),(98320,1072091,0),(163856,1137627,0),(196624,1137691,0),(114704,1072091,0),(180240,1137627,0),(213008,1137691,0),(229392,1072091,0)]⟩

private def cardRow4 : QuotientRow :=
  ⟨18, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,15),(11,16),(11,17)], 12, [430188,462956,502892,535660,568428], [(40,0,0),(72,0,775628046757751184265412970528),(136,0,775628046757751184231086786592),(264,0,775628046757747697821482583104),(520,0,775628046757747697820442395712),(1032,0,775628046757747697786116211776),(104,395609,0),(168,461145,0),(296,6,0),(552,6,22960502872239943042925168672),(1064,6,22960502872238818242529953824),(200,461209,0),(328,6,22960502872239977126745442336),(584,6,22960502872239943041884981280),(1096,6,22960502872238818241489766432),(392,6,22960502872239977092419258400),(648,6,22960502872239943007558797344),(1160,6,22960502872238818207163582496),(776,594457,0),(1288,659993,0),(1544,660057,0),(232,395609,0),(360,395609,0),(616,395609,0),(1128,395609,0),(424,461145,0),(680,461145,0),(1192,461145,0),(808,594457,0),(1320,659993,0),(1576,660057,0),(456,461209,0),(712,461209,0),(1224,461209,0),(840,594457,0),(1352,659993,0),(1608,660057,0),(904,594457,0),(1416,659993,0),(1672,660057,0),(1800,594457,0)]⟩

private def cardRow5 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(11,15),(11,16)], 12, [175212,1376538242156,1410897980524,1445257718892,430188,462956,502892,535660], [(8,0,653151847529339935783706003488),(72,6,9063636110249665134669607267),(136,6,7825696070964285959282110819),(200,461209,0)]⟩

private def cardRow6 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(15,17),(15,18),(15,19)], 16, [396656,572784,605552,638320,1272388366704,1306748105072,1341107843440,1376541323632,1410901062000,1445260800368], []⟩

private def cardRow7 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(13,15),(15,17),(15,18)], 12, [462956,535660,441708,572780,605548,1272388697452,1306748435820,1341108174188,1376541654380,1410901392748,1445261131116], []⟩

private def cardRow8 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16),(15,16),(15,17),(15,18)], 16, [572784,605552,404976,1272387612144,1306747350512,1341107088880,1376540569072,1410900307440,1445260045808,1550486744560,1584846482928], []⟩

private def cardRow9 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(11,12),(11,15),(11,16)], 15, [1272388366703,1306748105071,1341107843439,1376541323631,1410901061999,1445260800367,396655], [(2048,12,0),(10240,14,0),(18432,14,22960501728541844557793429536),(67584,16,0),(26624,926559,0),(75776,3322968810335,0),(83968,3322968810399,0),(92160,926559,0)]⟩

private def cardRow10 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(8,11),(11,15)], 12, [175212,1306746170476,1341105908844,273516,1410897980524,1445257718892,430188,462956,502892], [(8,6,19286615084246089315427387424)]⟩

private def cardRow11 : QuotientRow :=
  ⟨20, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(6,17),(6,18),(6,19),(8,11),(11,12)], 7, [496679,529447,563239,596007,628775,1515427266599,1376540529703,1410900268071,1445260006439], []⟩

private def cardRow12 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(6,7),(6,17),(6,18),(8,11),(11,12)], 7, [496679,529447,563239,596007,1386305553607,1523744507079,1550595556551,1584955294919,1411176891591,1445536629959], []⟩

private def cardRow13 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(5,15),(5,16),(8,11),(11,12)], 6, [1376540529702,1410900268070,1445260006438,1515427266598,1550596805670,1584956544038,496678,529446], [(2,22,0),(130,24,0)]⟩

private def cardRow14 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14),(5,11),(8,11),(11,12)], 5, [1306748105061,1341107843429,1376541323621,1410901061989,1445260800357,396645,1550583931237,1584943669605], [(2050,26,0)]⟩

private def cardRow15 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(2,9),(2,10),(3,4),(3,11),(3,12),(4,13),(4,14)], 11, [430187,462955], [(8,8,0),(40,10,0),(72,10,19926519232773907521046560),(136,10,19926519232773873194862624),(264,10,19926519229287463590659136),(520,10,19926519229287462550471744),(1032,10,19926519229287428224287808),(4104,18,0),(104,395607,0),(168,461143,0),(296,20,0),(552,20,583706118905756905474080),(1064,20,583706117780956510259232),(4136,4,0),(200,461207,0),(328,20,583706118939840725747744),(584,20,583706118905755865286688),(1096,20,583706117780955470071840),(4168,4,583706118939840725747744),(392,20,583706118939806399563808),(648,20,583706118905721539102752),(1160,20,583706117780921143887904),(4232,4,583706118939806399563808),(776,594455,0),(1288,659991,0),(4360,4,583706115453396795360320),(1544,660055,0),(4616,4,583706115453395755172928),(5128,4,583706115453361428988992),(232,395607,0),(360,395607,0),(616,395607,0),(1128,395607,0),(4200,395607,0),(424,461143,0),(680,461143,0),(1192,461143,0),(4264,461143,0),(808,594455,0),(1320,659991,0),(4392,28,0),(1576,660055,0),(4648,28,17022140961399479830560),(5160,28,17022139836599084615712),(456,461207,0),(712,461207,0),(1224,461207,0),(4296,461207,0),(840,594455,0),(1352,659991,0),(4424,28,17022140995483300104224),(1608,660055,0),(4680,28,17022140961398439643168),(5192,28,17022139836598044428320),(904,594455,0),(1416,659991,0),(4488,28,17022140995448973920288),(1672,660055,0),(4744,28,17022140961364113459232),(5256,28,17022139836563718244384),(1800,594455,0),(4872,594455,0),(5384,659991,0),(5640,660055,0)]⟩

private def cardRow16 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(3,11)], 4, [164868,197636,231428,264196,297988,330756,363524], [(1,30,9710101289362631200864)]⟩

private def cardRow17 : QuotientRow :=
  ⟨19, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14),(6,15),(6,16),(9,10),(9,17),(9,18)], 10, [364650,397418,566378,599146,1342210968874,1376570707242,1551590624554,1585950362922,1621383843114,1655743581482], []⟩

private def cardRow18 : QuotientRow :=
  ⟨17, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14),(6,15),(6,16)], 9, [364649,397417,1551592591465,1585952329833,1621385810025,1655745548393], [(8,32,705425050297470979),(136,32,667918509650776067),(264,32,667953694022864899),(1032,34,0),(392,528851,0),(1160,2892928979411,0),(1288,2892928979475,0),(1416,528851,0)]⟩

private def cardRow19 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12),(5,6),(5,13),(5,14)], 6, [231462,264230,1412104783014,1446464521382,1481864447142,1516224185510,431142,463910], [(34,36,0)]⟩

private def cardRow20 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10),(4,11),(4,12)], 5, [231461,264229], [(2,32,556660991830689793),(66,38,0),(514,32,519365557416527873),(1026,32,519400741788616705),(2050,32,519435925120518145),(4098,32,519471109492606977),(578,2824209566091,0),(1090,2892929042827,0),(2114,2963728894347,0),(4162,3032448371083,0),(1538,662091,0),(2562,32,481084960583878657),(4610,32,482210860490721281),(3074,32,481120144955967489),(5122,32,482246044862810113),(6146,795339,0),(1602,2824209566091,0),(2626,2824209566091,0),(4674,2824209566091,0),(3138,2892929042827,0),(5186,2892929042827,0),(6210,2963728894347,0),(3586,662091,0),(5634,662091,0),(6658,795339,0),(7170,795339,0)]⟩

private def cardRow21 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,9),(3,10)], 4, [164868,197636,231428,264196,297988,330756], [(9,40,0)]⟩

private def cardRow22 : QuotientRow :=
  ⟨9, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(2,7),(2,8)], 3, [164867,197635,231427,264195], [(1,32,0),(17,42,0)]⟩

private def representatives : Array QuotientRow := #[
cardRow0, cardRow1, cardRow2, cardRow3, cardRow4, cardRow5, cardRow6, cardRow7, cardRow8, cardRow9, cardRow10, cardRow11, cardRow12, cardRow13, cardRow14, cardRow15, cardRow16, cardRow17, cardRow18, cardRow19, cardRow20, cardRow21, cardRow22
]

private def representative (i : ℕ) := representatives.getD i default

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow0 : quotientOK representative 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow1 : quotientOK representative 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow2 : quotientOK representative 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow3 : quotientOK representative 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow4 : quotientOK representative 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow5 : quotientOK representative 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow6 : quotientOK representative 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow7 : quotientOK representative 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow8 : quotientOK representative 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow9 : quotientOK representative 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow10 : quotientOK representative 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow11 : quotientOK representative 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow12 : quotientOK representative 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow13 : quotientOK representative 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow14 : quotientOK representative 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow15 : quotientOK representative 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow16 : quotientOK representative 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow17 : quotientOK representative 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow18 : quotientOK representative 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow19 : quotientOK representative 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow20 : quotientOK representative 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow21 : quotientOK representative 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedRow22 : quotientOK representative 22 = true := by decide +kernel

private theorem checkedRows (i : Fin 23) : quotientOK representative i = true := by
  fin_cases i
  · exact checkedRow0
  · exact checkedRow1
  · exact checkedRow2
  · exact checkedRow3
  · exact checkedRow4
  · exact checkedRow5
  · exact checkedRow6
  · exact checkedRow7
  · exact checkedRow8
  · exact checkedRow9
  · exact checkedRow10
  · exact checkedRow11
  · exact checkedRow12
  · exact checkedRow13
  · exact checkedRow14
  · exact checkedRow15
  · exact checkedRow16
  · exact checkedRow17
  · exact checkedRow18
  · exact checkedRow19
  · exact checkedRow20
  · exact checkedRow21
  · exact checkedRow22

theorem finiteCase : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := by
  intro V G _ _ _ regular square lower upper
  by_contra eight
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have tri : ∃ p q, G.Adj v p ∧ G.Adj v q ∧ G.Adj p q := by
    by_contra missing
    apply eight
    apply LeafPaths.triangle_free_vertex_forces_eight G v regular square _ upper
    intro p q vp pq vq
    exact missing ⟨p, q, vp, vq, pq⟩
  obtain ⟨p, q, vp, vq, pq⟩ := tri
  exact quotient_from_triangle G regular upper square eight representative 23 22 (by decide) rfl rfl checkedRows vp vq pq

end W141.Hybrid

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := W141.Hybrid.finiteCase
