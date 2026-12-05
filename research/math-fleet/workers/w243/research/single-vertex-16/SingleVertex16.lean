import Mathlib

/-! A 444-state graph-growth proof for nonempty graphs through order sixteen.
The search starts at one vertex and uses the degree lower bound at each pivot.
The named-vertex and recorded-edge lemmas adapt W141's four-regular graph checker
from math-work commit 0e5c0461829a7165e4342af83c4b0047935cb988. The bounded candidate filter
and sorted range enumeration follow W141 commit ddf824c13713674aa25306ff29b6432bf402708e.
The cycle-from-list lemma
is credited to the canonical Erdős 64 reduction R4 (blob b95f27cb00fe32aad7e3e1dc6079854615a4ed93).
The small-order assertion was previously checked by Daniel Garcia (Zenodo 10.5281/zenodo.22180583).
-/

namespace W243Singleton
open SimpleGraph Finset Function Fin.NatCast

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get,?_⟩,distinct.injective_get⟩⟩
  intro i j adj
  have diff : i-j=1 ∨ j-i=1 := by
    simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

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
    (List.range (3 - B.card)).map (fun j => (i, k + j))

theorem named_append_old {W : Type*} {xs : List W} (ys : List W) (fb : W) {j : ℕ}
    (hj : j < xs.length) : named (xs ++ ys) fb j = named xs fb j := by
  simp only [named, List.getElem?_append_left hj]

theorem named_append_new {W : Type*} (xs ys : List W) (fb : W) (j : ℕ) :
    named (xs ++ ys) fb (xs.length + j) = named ys fb j := by
  have bound : xs.length ≤ xs.length + j := by omega
  have index : xs.length + j - xs.length = j := by omega
  simp only [named, List.getElem?_append_right bound, index]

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

/-- Bounding every codegree by one rules out a copy of the four-cycle. -/
theorem noFour {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (codeg : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) :
    ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨f⟩
  let g := f.toHom
  have h02 : g 0 ≠ g 2 := fun eq => (by decide : (0 : Fin 4) ≠ 2) (f.injective eq)
  have h13 : g 1 ≠ g 3 := fun eq => (by decide : (1 : Fin 4) ≠ 3) (f.injective eq)
  have mem (i : Fin 4) (a : (cycleGraph 4).Adj 0 i) (b : (cycleGraph 4).Adj 2 i) :
      g i ∈ G.neighborFinset (g 0) ∩ G.neighborFinset (g 2) := by
    exact Finset.mem_inter.mpr ⟨by simpa only [SimpleGraph.mem_neighborFinset] using g.map_adj a,
      by simpa only [SimpleGraph.mem_neighborFinset] using g.map_adj b⟩
  exact h13 (Finset.card_le_one.mp (codeg _ _ h02) _ (mem 1 (by decide) (by decide))
    _ (mem 3 (by decide) (by decide)))

/-- Choose exactly three neighbors of the pivot, retaining all known neighbors.
If fewer than three named vertices are adjacent to it, take the missing number
from the list of as yet unnamed neighbors. -/
theorem selectThree {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (xs : List W) (hx : xs.Nodup) (fb c : W) (known : Finset ℕ)
    (known_actual : known ⊆ oldNeighborIds G xs fb c) (small : known.card ≤ 3)
    (enough : 3 ≤ G.degree c) :
    ∃ (B : Finset ℕ) (ys : List W),
      known ⊆ B ∧ B ⊆ oldNeighborIds G xs fb c ∧ B.card ≤ 3 ∧
      ys.length = 3 - B.card ∧ (xs ++ ys).Nodup ∧
      (∀ w ∈ ys, G.Adj c w) ∧ (xs ++ ys).length ≤ Fintype.card W := by
  classical
  let A := oldNeighborIds G xs fb c
  obtain ⟨fresh, allDistinct, adj, count, bound⟩ := name_new_neighbors G xs hx c
  have total : A.card + fresh.length = G.degree c := by
    simpa only [A, oldNeighborIds_count G xs hx fb c] using count
  by_cases many : 3 ≤ A.card
  · obtain ⟨B, contain, subset, size⟩ := Finset.exists_subsuperset_card_eq known_actual small many
    refine ⟨B, [], contain, subset, size.le, by simp [size], by simpa using hx, by simp, ?_⟩
    simpa using (show xs.length ≤ Fintype.card W by rw [List.length_append] at bound; omega)
  · have need : 3 - A.card ≤ fresh.length := by omega
    have short : (fresh.take (3 - A.card)).Sublist fresh := List.take_sublist _ _
    have incl := short.append_left xs
    refine ⟨A, fresh.take (3 - A.card), known_actual, fun _ h => h, by omega,
      List.length_take_of_le need, List.Nodup.sublist incl allDistinct, ?_, incl.length_le.trans bound⟩
    exact fun w hw => ((adj w).mp (short.subset hw)).1

theorem realize_growth {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card W ≤ 16)
    {xs : List W} {fb : W} {k i : ℕ} {E : Edges}
    (state : Realizes G xs fb k E) (hi : i < k) (few : (neighbors k E i).card ≤ 3) :
    ∃ (B : Finset ℕ) (ys : List W),
      neighbors k E i ⊆ B ∧ B ⊆ oldNeighborIds G xs fb (named xs fb i) ∧ B.card ≤ 3 ∧
      Realizes G (xs ++ ys) fb (k + (3 - B.card)) (growEdges E i k B) ∧
      k + (3 - B.card) ≤ 16 := by
  obtain ⟨B, ys, retain, actual, atMost, count, hxy, fresh, bound⟩ :=
    selectThree G xs state.nodup fb (named xs fb i) (neighbors k E i)
      (neighbors_sub state i) few (minimum _)
  have limit' := bound.trans limit
  have size : (xs ++ ys).length = k + (3 - B.card) := by
    rw [List.length_append, state.length_eq, count]
  have old (j : ℕ) (hj : j < k) : named (xs ++ ys) fb j = named xs fb j :=
    named_append_old ys fb (state.length_eq.symm ▸ hj)
  refine ⟨B, ys, retain, actual, atMost, ⟨size, hxy, ?_⟩, size ▸ limit'⟩
  intro e he
  simp only [growEdges, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨first, second, hedge⟩ := state.edge e he
    exact ⟨by omega, by omega, by rwa [old e.1 first, old e.2 second]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have hjB : j ∈ B := of_decide_eq_true (List.mem_filter.mp hj).2
    obtain ⟨jl, hadj⟩ := (oldNeighborIds_spec G xs fb (named xs fb i) j).mp (actual hjB)
    have jk : j < k := state.length_eq ▸ jl
    exact ⟨by change i < k + (3 - B.card); omega,
      by change j < k + (3 - B.card); omega,
      by
        change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb j)
        rwa [old i hi, old j jk]⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    have jbound := List.mem_range.mp hj
    have jlen : j < ys.length := by omega
    have hadj := fresh _ (named_mem ys fb jlen)
    refine ⟨by change i < k + (3 - B.card); omega,
      by change k + j < k + (3 - B.card); omega, ?_⟩
    change G.Adj (named (xs ++ ys) fb i) (named (xs ++ ys) fb (k + j))
    rw [old i hi, ← state.length_eq, named_append_new]
    exact hadj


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
  have ring := cycle_of_ring G (p.map f)
    (by rw [List.length_map]; omega) mapped ((List.isChain_map f).mpr chain)
    (fun h => by simpa only [List.getLast_map, List.head_map] using closing.symm)
  rw [List.length_map] at ring
  rcases hlen with h | h
  · rw [h] at ring
    exact h4 ring
  · rw [h] at ring
    exact h8 ring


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

def allowed (k i : ℕ) (blocks : Blockers) : Finset ℕ :=
  (range k).filter fun j => j ≠ i ∧ j ∉ blockedIds blocks

def oldChoices (k : ℕ) (E : Edges) (i : ℕ) (blocks : Blockers) : Finset (Finset ℕ) :=
  let K := neighbors k E i
  let extras := allowed k i blocks \ K
  (extras.powerset.filter (fun S =>
    let B := K ∪ S
    B.card ≤ 3 ∧ k + (3 - B.card) ≤ 16)).image (fun S => K ∪ S)

theorem oldChoices_complete {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    {xs : List W} {fb : W} {k i : ℕ} {E : Edges} (h : Realizes G xs fb k E) (blocks : Blockers)
    (verified : ∀ b ∈ blocks, witnessed k E i b.1 b.2)
    (B : Finset ℕ) (retain : neighbors k E i ⊆ B)
    (actual : B ⊆ oldNeighborIds G xs fb (named xs fb i)) (atMost : B.card ≤ 3)
    (capacity : k + (3-B.card) ≤ 16) : B ∈ oldChoices k E i blocks := by
  classical
  let K := neighbors k E i
  have hallow : B ⊆ allowed k i blocks := by
    intro j hj
    obtain ⟨jbound, adj⟩ := (oldNeighborIds_spec _ _ _ _ _).mp (actual hj)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (h.length_eq ▸ jbound), ?_, ?_⟩
    · rintro rfl
      exact (G.loopless.irrefl _) adj
    · intro hb
      have hmem : j ∈ blocks.map Prod.fst := by simpa [blockedIds] using hb
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
      exact witnessed_sound h h4 h8 (verified b hb) (he.symm ▸ adj)
  have hKB : K ⊆ B := retain
  have hs : B \ K ⊆ allowed k i blocks \ K := sdiff_subset_sdiff hallow (Subset.rfl)
  have decomp : K ∪ (B \ K) = B := by ext a; simp only [mem_union, mem_sdiff]; grind
  refine mem_image.mpr ⟨B \ K, mem_filter.mpr ⟨mem_powerset.mpr hs, ?_⟩, decomp⟩
  change (K ∪ (B \ K)).card ≤ 3 ∧ k + (3 - (K ∪ (B \ K)).card) ≤ 16
  simpa only [decomp] using And.intro atMost capacity


def wordLen (w : ℕ) : ℕ := if 2 ^ 40 ≤ w then 8 else 4

def wordAt (w idx : ℕ) : ℕ := w / (32 ^ idx) % 32

def decodePath (w : ℕ) : List ℕ := (List.range (wordLen w)).map (wordAt w)

def firstId (w : ℕ) : ℕ := wordAt w 0

def lastId (w : ℕ) : ℕ := wordAt w (wordLen w - 1)

def cycleWitness (k : ℕ) (E : Edges) (w : ℕ) : Bool :=
  witnessed k E (firstId w) (lastId w) (decodePath w) && linked E (firstId w) (lastId w)

def stateKey (B : Finset ℕ) : ℕ := ∑ i ∈ B, 2 ^ i

end W243Singleton

namespace W243Singleton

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

end W243Singleton

namespace W243Singleton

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
  let k := row.order + (3 - B.card)
  let E := growEdges row.edges row.pivot row.order B
  if action.1 % 2 = 1 then cycleWitness k E (action.1 / 2)
  else decide (action.1 / 2 < idx) && copyOK k E (db (action.1 / 2)) action.2

def quotientOK (db : ℕ → QuotientRow) (idx : ℕ) : Bool :=
  let r := db idx
  decide (r.pivot < r.order ∧ (neighbors r.order r.edges r.pivot).card ≤ 3) &&
    r.blocks.all (fun b => witnessed r.order r.edges r.pivot b.1 b.2) &&
    decide (∀ B ∈ oldChoices r.order r.edges r.pivot r.blocks, actionOK db idx r B = true)

theorem quotient_sound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card V ≤ 16)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G)
    (db : ℕ → QuotientRow) (total : ℕ) (allGood : ∀ i : Fin total, quotientOK db i = true)
    (fb : V) : ∀ idx < total, ∀ xs,
      Realizes G xs fb (db idx).order (db idx).edges → False := by
  intro idx
  refine Nat.strongRecOn idx ?_
  intro idx ih hi xs state
  let r := db idx
  have ok := allGood ⟨idx, hi⟩
  change ((decide (r.pivot < r.order ∧ (neighbors r.order r.edges r.pivot).card ≤ 3) &&
      r.blocks.all (fun b => witnessed r.order r.edges r.pivot b.1 b.2)) &&
      decide (∀ B ∈ oldChoices r.order r.edges r.pivot r.blocks, actionOK db idx r B = true)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨hp, few⟩, blockers⟩, choices⟩ := ok
  obtain ⟨B, ys, retain, actual, small, grown, capacity⟩ := realize_growth G minimum limit state hp few
  have checked := choices B (oldChoices_complete G h4 h8 state r.blocks blockers B retain actual small capacity)
  let action := ((r.transitions.find? (fun a => a.1 == stateKey B)).map Prod.snd).getD (1,0)
  let nextOrder := r.order + (3 - B.card)
  let nextEdges := growEdges r.edges r.pivot r.order B
  change (if action.1 % 2 = 1 then cycleWitness nextOrder nextEdges (action.1 / 2)
    else decide (action.1 / 2 < idx) && copyOK nextOrder nextEdges (db (action.1 / 2)) action.2) = true at checked
  by_cases odd : action.1 % 2 = 1
  · rw [if_pos odd] at checked
    simp only [cycleWitness, Bool.and_eq_true] at checked
    exact witnessed_sound grown h4 h8 checked.1 (linked_sound grown checked.2)
  · rw [if_neg odd] at checked
    simp only [Bool.and_eq_true] at checked
    obtain ⟨less, copy⟩ := checked
    have earlier := of_decide_eq_true less
    obtain ⟨zs, sub⟩ := copyOK_sound grown _ _ copy
    exact ih _ earlier (lt_trans earlier hi) zs sub


private def certRow0 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,11),(7,13),(10,11)], 10, [1162,37226,73066,165002,240778,433514,1202630073706,1308066219146,1377613098122,1411972836490,1517230824810,1587057561962,1621417300330], []⟩

private def certRow1 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,11),(7,13),(11,15)], 13, [1197,1138551359725,1175188538541,1202664746221,132269,198893,1377611951341,1411971689709,1447789005037,1493778302125,1587505398957,503021], [(4256,0,583630100429931533142048)]⟩

private def certRow2 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,12),(12,13)], 14, [2254,177358,231630,406734,1139689097422,1168270308558,1202630046926,1238204909774,1377611986126,1411971724494,1447443182798,1481802921166,1559241951438], []⟩

private def certRow3 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,11),(7,13),(11,12)], 12, [1196,37228,73068,132268,242860,332140,433516,1202630073708,1308064089260,1377613100204,1411972838572,1587057561964,1621417300332], []⟩

private def certRow4 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(6,13),(6,14),(7,11),(9,11)], 12, [1196,107692,132268,369836,1133946184876,1168269223084,1308064089260,1352146093228,1377924416684,1420797412524,1447437640876,1552697894060,1587057632428], []⟩

private def certRow5 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,11),(9,11)], 6, [1100762946630,32838,98374,1249069006918,1281347321926,1352148222022,1377918025798,1414156098630,1447782613062,367686,1517235313734], [(4,8,0)]⟩

private def certRow6 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,11),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,11),(7,13)], 12, [1196,1138537772204,1202669618348,132268,1308064089260,242860,1377613100204,1411972838572,1447775175852,1554075616428,1587069191340,1621428929708], [(2084,735385,0)]⟩

private def certRow7 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,13),(9,13)], 8, [32872,65640,1238205956200,1272391836776,1307825316968,229480,1447443211368,1481802949736,1517640810600,435304,1587065300072,1621425038440], [(521,595985,0)]⟩

private def certRow8 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,11),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13)], 10, [1162,44170,1175115050122,1202664604810,165002,208010,1342392403082,1377613065354,1411972803722,361610,1517640057994,1552697830538], [(16,14,583442025751170113507329)]⟩

private def certRow9 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,11),(7,13)], 11, [1163,165003,198891,1377611986155,1411971724523], [(32912,2,0),(16528,2,547107778697602015528992),(8336,4,12227289076541369189440),(4240,6,0),(1168,0,0),(152,10,9482727498302231553),(148,12,0),(146,16,493858305407296047136)]⟩

private def certRow10 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,9),(7,13),(9,13)], 8, [32872,65640,238696,435304,1100767011944,1238026658920,1285578358888,1416706949224,1447443211368,1481802949736,1517640810600,1587065300072,1621425038440], []⟩

private def certRow11 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,9),(7,13),(8,13)], 8, [32872,65640,238696,302504,398760,1100767011944,1238026658920,1272386397288,1307820989864,1447437606312,1481797344680,1587057563048,1621417301416], []⟩

private def certRow12 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,9),(7,13)], 8, [1100767011944,32872,65640,1238467936360,1272827674728,1308066087016,238696,1416706949224,1447451403368,1481811141736,1517640810600,1547264304232], [(49160,996241,0)]⟩

private def certRow13 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,9),(7,13)], 13, [1197,1176052434093,107757,132269,198893,1447437640941,1481797379309,1517230859501,1587057632493,1621417370861], [(672,20,0),(416,22,0),(162,24,0)]⟩

private def certRow14 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13),(10,11),(10,14)], 14, [37198,142670,208206,364878,1100766981454,1175115043150,1202664608078,1272386366798,1342178471246,1377611951438,1411971689806,1517640061262,1552697823566], []⟩

private def certRow15 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(12,13),(12,15)], 14, [2254,1168270308558,1202630046926,177358,231630,1377611986126,1411971724494,1447443182798,1481802921166,406734,1559241951438,1627961428174], [(82,28,18237394570733776111648)]⟩

private def certRow16 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,10),(4,11),(5,12),(5,13),(6,7),(6,14),(7,13)], 12, [1196,111788,132268,242860,1133945009324,1176186651820,1313625605292,1377613100204,1411972838572,1447437644972,1481797383340,1553907844268,1587227395244], []⟩

private def certRow17 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,10),(3,11),(4,5),(4,10),(5,11),(8,13),(8,14),(9,11),(10,12)], 12, [3404,37196,168268,265548,298316,363852,1168270265676,1212628898124,1238203927884,1307818758476,1342178496844,1554878861644,1589238600012], []⟩

private def certRow18 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,14),(7,13)], 14, [2254,72910,1202638260430,1238205958350,1285302590670,231630,1377612242126,1411971980494,1447451396302,1481811134670,1517634455758,433358], [(66,34,13373220849532736146496)]⟩

private def certRow19 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,14),(7,13)], 13, [1197,71917,132269,198893,1447437605101,1481797343469,1517230823661,465133], [(160,30,546879426003042988856321),(672,28,16869806810835546412033),(416,28,16834066244192734155777),(168,32,0),(162,36,0)]⟩

private def certRow20 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,14),(7,9),(8,14),(14,15)], 15, [72143,106959,235983,1103042255311,1133981702607,1238026656207,1272386394575,1313253466575,1377920162255,1411972831695,1447437605327,1481797343695,1517230823887], []⟩

private def certRow21 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(7,8),(7,15),(8,9)], 14, [2254,1133980649678,107726,1238027740366,1272387478734,231630,271566,1447437640910,1481797379278,1517230859470,1551590597838,1622695479502], [(580,602269,0)]⟩

private def certRow22 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(8,9),(8,15)], 15, [3343,1133945064719,107791,1238026626319,1272386364687,206095,298255,1447437640975,1481797379343,1517230859535,1551590597903,1587057632527], [(388,42,281474664036459350165536)]⟩

private def certRow23 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(7,8),(8,9)], 7, [3335,32839,98375,1238027769927,1272387508295,206087,301127,1447437640967,1481797379335,1517230859527,1551590597895,464967], [(260,42,0)]⟩

private def certRow24 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,14),(7,9)], 14, [2254,1133981698254,72910,1238027771086,1272387509454,231630,302286,1447437606094,1481797344462,1517230824654,1551590563022], [(320,40,0),(72,44,358213119276206528728096),(328,46,9938591164604553956384)]⟩

private def certRow25 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,12),(5,13),(6,14),(6,15),(7,13),(9,13)], 8, [1101899670632,32872,65640,1238199500904,1308057698408,1422948073576,1447443211368,1481802949736,1517640810600,435304,1587065300072,1621425038440], [(168,485713,0)]⟩

private def certRow26 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,10),(4,11),(5,7),(5,12),(5,13),(6,14),(6,15),(7,13)], 12, [1196,72876,111788,132268,242860,433324,1307821120684,1377613100204,1411972838572,1447437606060,1481797344428,1587057636524,1621417374892], []⟩

private def certRow27 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,12),(5,13),(6,14),(6,15),(7,13)], 13, [1197,38125,72877,132269,198893,1447437606061,1481797344429,398573,1587057562861,1621417301229], [(672,50,0),(416,50,583706118905756905474080),(168,52,0)]⟩

private def certRow28 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,12),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(8,14),(9,13),(12,14)], 13, [3373,38189,265517,398637,1168269118765,1211663160621,1238441921837,1284233235757,1307818988845,1342178727213,1447687492909,1482047231277,1589273169197], []⟩

private def certRow29 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,12),(5,13),(6,14),(6,15),(7,11)], 10, [1162,1168270142602,1202665456778,165002,240778,1377613098122,1411972836490,1517434176650,1551793915018,1587065029770,1621424768138], [(2128,2970307531157,0),(2066,729173,0),(82,56,13508110452254930177056)]⟩

private def certRow30 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,13),(6,14),(7,12),(8,9),(8,11)], 10, [1162,165002,273546,1139545484426,1168341369994,1202665456778,1307820960906,1345703642250,1414354961546,1486363821194,1519522163850,1552705291402,1587065029770], []⟩

private def certRow31 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,12),(5,13),(6,14),(6,15),(7,9),(8,9)], 8, [3368,32872,65640,1238199500904,171304,1308057698408,238696,1447443014760,1481802753128,1517434178856,1551793917224], [(33288,60,13369834287606754542656),(16904,60,13369799384709642421312)]⟩

private def certRow32 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(5,12),(5,13),(6,14),(6,15),(7,9)], 8, [32872,65640,1238199500904,173160,1308057698408,238696,1447443014760,1481802753128,1517506592872,1551866331240,1587065037928,1621424776296], [(521,595985,0)]⟩

private def certRow33 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,12),(5,13),(6,14),(6,15),(7,9)], 9, [2281,32873,65641,1238199500905,198889,398569,431337,1587057562857,1621417301225], [(2184,10,7251055273575616513),(1160,10,7251055240289619969),(392,62,0),(168,64,0)]⟩

private def certRow34 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,8),(5,14),(8,9),(9,10),(10,11),(11,12),(11,13)], 14, [1198,106670,132270,303278,1138511421614,1168341337262,1307820990638,1342180729006,1377923368110,1453044270254,1488511304878,1523984762030,1558344500398], []⟩

private def certRow35 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,12),(12,13),(13,14),(13,15)], 8, [32872,65640,173160,1307818763368,1342178501736,1447443178600,1481802916968,402536,1559380394088,1594914537576,1629274275944], [(536,68,12375941641312566085664),(521,595985,0),(25,264209,0)]⟩

private def certRow36 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,13),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,12),(12,13),(13,14)], 14, [2478,176558,199086,231854,307630,1139545213358,1168341381550,1212423342510,1238027776430,1377611985326,1447443083694,1481802822062,1521660987822], []⟩

private def certRow37 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,10),(4,5),(4,10),(4,11),(5,9),(8,13),(8,14),(9,12),(10,11)], 12, [3372,38188,136492,265516,331052,1168269184300,1213701592364,1272530144556,1307818726700,1342178465068,1488341437740,1554878862636,1589238601004], []⟩

private def certRow38 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,13),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,12),(12,13),(13,14)], 8, [32872,65640,1238205104232,173160,1307818763368,1342178501736,1447443178600,1481802916968,402536,426088,1594914537576], [(520,74,8501935243031728885921),(9,34,8501766182123744530593),(521,595985,0)]⟩

private def certRow39 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(6,13),(6,14),(7,12),(9,12)], 8, [32872,65640,173160,229480,402536,1101906748520,1238204907624,1307818763368,1414528041064,1447443178600,1481802916968,1552705528936,1587065267304], []⟩

private def certRow40 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,12),(9,12)], 6, [7238,32838,98374,1238201630790,1284500364358,229446,1377918025798,1421803002950,1447443176518,1481802914886,400454], [(4,78,0)]⟩

private def certRow41 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,12),(12,13)], 13, [38285,107917,1238027769229,173453,1307820987789,1342180726157,1377611982221,300429,1447437641101,1481797379469], [(4096,70,0),(4100,72,0),(4097,76,0),(4101,80,14242959730292131872)]⟩

private def certRow42 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,13),(12,13)], 12, [1196,38316,73132,132268,1308052460972,242860,1377613100204,1411972838572,1447437776044,1481797514412,1587064865964,1621424604332], [(8232,78,18240779131406893811744)]⟩

private def certRow43 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(8,13),(8,14),(9,12),(12,13)], 14, [3342,298254,406798,1134052019470,1168411757838,1202630046990,1238204976398,1271420826894,1307823191310,1342182929678,1447442779406,1481802517774,1559241952526], []⟩

private def certRow44 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,13)], 13, [1197,33005,65773,98541,132269,198893,1587064865965,1621424604333], [(4256,84,0),(2208,86,12227288931547568180288),(1184,86,13370987064117560380480),(672,14,0),(416,14,583706118905756905474080)]⟩

private def certRow45 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15)], 7, [32839,98375,464967,497735], [(12292,862991,0),(10244,18,0),(6148,18,583670378373198953678880),(9220,18,583706084036944653813792),(5124,18,583670343470301841557536),(3076,729743,0),(8708,26,0),(4612,26,583670378373198953678880),(2564,26,583630100429931533142048),(1540,26,583594359863288720885792),(8452,26,583706118905756905474080),(4356,26,583670378339114093217824),(2308,26,583630100395846672680992),(1284,26,583594359829203860424736),(772,596495,0),(8260,38,0),(4164,38,16986400428841528035360),(2116,38,16946122485574107498528),(1092,38,16910381918931295242272),(580,48,0),(324,48,17022140961399479830560),(8228,54,0),(4132,54,583670378373198953678880),(2084,58,0),(1060,58,583706084036944653813792),(548,66,0),(292,66,583706118905756905474080),(100,82,523759889337443061761),(8212,58,583630100429931533142048),(4116,58,583630065527034421020704),(2068,54,583630100429931533142048),(1044,54,583594359863288720885792),(532,66,583630100429931533142048),(276,66,583630100395846672680992),(84,82,523759887209286734849),(52,329999,0),(8197,88,0),(4101,88,583670378373198953678880),(2053,88,583630100429931533142048),(1029,88,583594359863288720885792),(517,595983,0),(261,530447,0),(69,397327,0),(37,329743,0),(21,264207,0)]⟩

private def certRow46 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,9),(7,12),(13,15)], 8, [1100765963368,32872,65640,1238026658920,1272386397288,1319809295464,238696,1416673394792,1517639762024,1551966994536,1587431899240,1629070009448], [(3080,729745,0)]⟩

private def certRow47 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,12),(5,13),(6,13),(6,14),(7,12),(13,15)], 12, [1196,38124,72876,132268,210092,431340,505004,1202664674540,1377613067436,1411972805804,1447437606060,1481797344428,1587057562860], []⟩

private def certRow48 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,12),(13,15)], 12, [1196,37100,132268,210092,332012,364780,505004,1175115043052,1202665424044,1377613067436,1411972805804,1552705258668,1587064997036], []⟩

private def certRow49 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,9),(13,15)], 12, [1196,132268,210092,505004,1138403521708,1176052434092,1212491498668,1377920222380,1411972805804,1447640958124,1482000696492,1552705258668,1587064997036], []⟩

private def certRow50 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,12),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(12,13)], 14, [2254,177358,231630,406734,1139645876430,1168344528078,1215644567758,1238027875534,1377611986126,1411971724494,1447443182798,1481802921166,1559241951438], []⟩

private def certRow51 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,15),(13,15)], 14, [2254,177358,231630,505038,1139692243150,1175748523214,1202665796814,1238032168142,1377611986126,1411971724494,1447437764814,1481797503182,1517230983374], []⟩

private def certRow52 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,12),(13,15)], 14, [2254,177358,231630,505038,1139650070734,1175748523214,1202838484174,1238204909774,1377611986126,1411971724494,1447437764814,1481797503182,1517230983374], []⟩

private def certRow53 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(13,15)], 7, [32839,98375,1447443208263,1481802946631,432199,464967], [(36868,6,427834666842632742863936),(33284,3258070342223,0),(4612,92,0),(33028,3258070342159,0),(4356,92,583706118905756905474080),(772,596495,0),(32836,1010063,0),(4164,4,17938639354999912666113),(580,2823943448975,0),(324,2755223972239,0),(32804,1009999,0),(4132,94,0),(548,2823945611599,0),(292,2755226134863,0),(100,420175,0),(32788,3258139543823,0),(4116,96,0),(532,98,0),(276,98,583706118905756905474080),(84,100,17938639354999912666113),(52,329999,0),(32773,102,0),(4101,104,0),(517,595983,0),(261,530447,0),(69,397327,0),(37,329743,0),(21,264207,0)]⟩

private def certRow54 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(13,14),(14,15)], 15, [72143,1202630072783,1238026630607,177615,210383,1342178506191,1377611986383,1411971724751,1447437605327,1481797343695,1517230823887,432591], [(16387,2279382323231,0)]⟩

private def certRow55 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13),(10,12),(10,14),(11,13)], 14, [37198,176462,364878,1100767138126,1175115043150,1202664608078,1248976875854,1317922705742,1342392602958,1377611985230,1411971723598,1517640061262,1552697823566], []⟩

private def certRow56 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13),(11,13)], 10, [1162,1133945203850,1175056450698,1202630077578,165002,208010,1342392403082,1377613065354,1411972803722,1491630818442,437386], [(16,20,583442025751170113507329),(4112,110,0)]⟩

private def certRow57 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(13,14)], 14, [2254,38318,72110,177358,231630,1377611986126,1411971724494,1447437605294,1481797343662,398766], [(8256,108,0),(8272,112,493966391831638935584),(8264,112,525956658631771558913)]⟩

private def certRow58 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(12,13)], 12, [1196,38316,72108,132268,210092,1377613067436,1411972805804,1447437605292,1481797343660,465324], [(8224,30,0),(8352,4,0),(8232,100,0)]⟩

private def certRow59 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,9),(7,12),(11,13),(11,15)], 8, [32872,65640,238696,1100765963368,1249203224680,1285642289256,1320002027624,1416673394792,1491631055976,1517639762024,1551966994536,1587431899240,1627160346728], []⟩

private def certRow60 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(11,13),(11,15)], 7, [1100731553863,32839,98375,1249203224647,1285642289223,1320002027591,1447443208263,1481802946631,432199,464967,1627160346695], [(4612,118,0),(4356,118,583706118905756905474080),(772,596495,0)]⟩

private def certRow61 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,12),(7,15),(9,11),(11,13)], 8, [32872,65640,369768,1100767143016,1249203224680,1285642289256,1320002027624,1353096471656,1421001916520,1517639762024,1551966994536,1587431899240,1622831825000], []⟩

private def certRow62 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(9,11),(11,13)], 7, [1100731553863,32839,98375,1249203224647,1285642289223,1320002027591,1377924716615,1421001916487,1447782613063,1481802946631,432199,464967], [(4100,122,0)]⟩

private def certRow63 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(11,13)], 11, [1163,38315,72107,165003,1342392403083,1447437605291,398763,465323], [(8208,120,0),(8720,124,0),(8464,124,17022140961399479830560),(8272,112,0),(8216,10,12011496244197296160)]⟩

private def certRow64 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(9,13),(9,15)], 7, [32839,98375,1447443208263,1481802946631,1517642940487,432199,464967,1625012863047], [(772,596495,0),(580,616847,0),(324,2755223972239,0),(548,616783,0),(292,2755226134863,0),(100,420175,0),(532,2845822683407,0),(276,2755853093135,0),(84,2639867676943,0),(52,329999,0),(517,595983,0),(261,530447,0),(69,397327,0),(37,329743,0),(21,264207,0)]⟩

private def certRow65 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13),(10,11)], 10, [1162,37226,72042,1202630072682,165002,208010,1342392403082,1377613065354,1411972803722,1517230823786,432490], [(2064,28,0)]⟩

private def certRow66 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13),(11,12),(12,14)], 14, [38286,142734,208270,431502,1100766981518,1175046886798,1202664674702,1272386366862,1342178471310,1377611951502,1411971689870,1447779800462,1483978347918], []⟩

private def certRow67 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13),(11,12)], 12, [1196,37228,72044,1202630072684,132268,210092,1342390273196,1377613067436,1411972805804,332140,432492], [(2080,132,0)]⟩

private def certRow68 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,12),(7,13),(9,12),(13,14),(13,15)], 8, [32872,65640,173160,402536,1101906748520,1307818763368,1353221963880,1414528041064,1447443178600,1481802916968,1554112348264,1594754245736,1629113984104], []⟩

private def certRow69 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,12),(7,13),(9,12)], 13, [2285,1139545213165,1168341381357,1212423342317,1238027776237,176365,198893,1377611985133,307437,1447443083501,1481802821869,1521660987629], [(128,136,0)]⟩

private def certRow70 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(9,13)], 9, [32873,65641,1447437605289,1481797343657,398761,465321], [(8200,128,0),(8456,130,229765044238743114753),(8328,134,229765044238743114753),(8264,112,341489217894676042753),(8232,138,531904715059321997344),(8216,10,12011425875453118496),(8201,16,229765044238743114753)]⟩

private def certRow71 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,11),(4,10),(4,11),(5,12),(5,13),(6,14),(6,15),(7,11),(7,13)], 10, [1162,1176119542922,109706,165002,1308066219146,240778,1377613098122,1411972836490,1517230861450,1554076664970,1587057634442,1621417372810], [(2066,729173,0)]⟩

private def certRow72 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,15)], 12, [1196,111788,132268,210092,1134108554412,1175112909996,1377613067436,1411972805804,1447437644972,1481797383340,1552705127596,1587429770412,1622491116716], []⟩

private def certRow73 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,12)], 14, [2254,111822,177358,231630,1139679430862,1175748523214,1238204909774,1377611986126,1411971724494,1447437764814,1481797503182,1517636552910,1551966931150], []⟩

private def certRow74 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14)], 7, [32839,98375,1238205825095,1272387639367,1378052243527,1412411981895,1447443208263,1481802946631,432199,464967], [(4100,142,427834666842632742863936),(68,32,18202732616168465598496),(4164,3035273105807,0),(5,144,0),(4101,146,0),(69,397327,0)]⟩

private def certRow75 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,11),(7,14),(7,15),(10,11)], 10, [1162,37226,72042,165002,208010,1202664408202,1342383886698,1377613065354,1411972803722,1517400622218,1551760360586,1588137723018,1622497461386], []⟩

private def certRow76 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,11),(10,11)], 7, [1100730439751,32839,98375,1248968343623,170055,1317820989511,1377611978823,1411971717191,1455126773831,366663,1517235312711,1551595051079], [(4,150,0)]⟩

private def certRow77 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,10),(4,11),(5,6),(5,12),(5,13),(6,13),(12,14),(12,15)], 7, [32839,98375,1238205825095,170055,1378052243527,1412411981895,1447443208263,1481802946631,1517412253767,432199,1593614368839,1627974107207], [(69,397327,0)]⟩

private def certRow78 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,12),(5,13),(6,14),(7,11)], 10, [1162,165002,240778,1134075030666,1168270142602,1202665456778,1305744671882,1377613098122,1411972836490,1485058344074,1517434176650,1551793915018,1587065029770], []⟩

private def certRow79 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,10),(4,11),(5,6),(5,12),(5,13),(6,13)], 12, [1196,71852,111788,132268,210092,1342180858028,1377613067436,1411972805804,1447437605036,1481797343404,432300], [(32,154,0),(34,156,16869771907971720287233)]⟩

private def certRow80 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,11)], 11, [1163,38091,1202664408203,165003,231627,398539,431307], [(80,148,16758047806779401867265),(1104,152,0),(592,10,14242852942372736032),(336,10,14242852909086739488),(84,158,229765116735643619329)]⟩

private def certRow81 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(11,12),(12,15)], 7, [32839,98375,1249169670215,1284568547399,1377612240967,1411971979335,1447443208263,1490535088199,1523775346759,432199,464967,1628165931079], [(69,397327,0)]⟩

private def certRow82 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,12),(12,15)], 15, [38287,73103,431503,1101874107791,1202664674703,1238466895247,1285302590863,1307819021711,1342392276367,1377612240271,1411971978639,1447437606287,1481797344655], []⟩

private def certRow83 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(2,12),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(12,15)], 14, [2254,46286,1202630035662,1238466169038,177358,231630,1377611986126,1411971724494,1447443171534,1481802909902,395470,1627961428174], [(8260,864413,0)]⟩

private def certRow84 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(2,12),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(7,12)], 14, [2254,46286,177358,231630,395470,1176155239630,1202630035662,1238204909774,1377611986126,1411971724494,1447443171534,1481802909902,1547442555086], []⟩

private def certRow85 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14)], 12, [1196,46252,1202664670380,132268,210092,1377613067436,1411972805804,427180,1587057570988], [(2080,162,0),(1056,162,583706084036944653813792),(3104,729753,0),(160,164,0),(2208,2963622203865,0),(1184,2894902727129,0),(36,166,0),(2084,2963605893273,0),(1060,2894886416537,0),(164,168,0)]⟩

private def certRow86 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14)], 13, [1197,132269,231629], [(96,106,0),(16480,114,0),(4192,116,0),(2144,126,0),(1120,126,17022106092587228170272),(608,140,0),(352,140,17022140961399479830560),(104,160,341489217894676042753),(100,82,523760100443675594753),(98,170,0)]⟩

private def certRow87 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,14),(7,11),(7,13)], 10, [1162,165002,240778,1139443739786,1174855199882,1202664408202,1308066219146,1377613098122,1411972836490,1485058507914,1517400622218,1551760360586,1587172060298], []⟩

private def certRow88 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,11),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13)], 7, [1100766981191,32839,98375,142407,207943,1377611951175,1411971689543,1447443208263,366663,1517235312711,432199], [(4,12,583706118939808479938592),(36,174,17022140995451054295072)]⟩

private def certRow89 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,11),(6,13)], 11, [1163,165003,231627,1377611986123,1411971724491], [(80,140,16758047806779401867265),(8272,112,0),(4176,134,0),(1104,130,0),(88,10,9447824601190110209),(84,176,0),(82,16,0)]⟩

private def certRow90 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(5,14),(6,9),(6,14),(9,14),(9,15)], 7, [32839,98375,301127,464967,1100768122951,1238027769927,1286553567303,1315808772167,1447443241031,1481802979399,1517676494919,1552036233287,1625046417479], []⟩

private def certRow91 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,14),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(8,14),(9,15)], 8, [2504,32872,65640,205928,231880,301512,500840,1238026626152,1272386364520,1447437605320,1481797343688,1517230823880,1551590562248], []⟩

private def certRow92 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,14),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(9,14),(9,15)], 15, [3375,47407,71983,211247,265519,465199,1238026631471,1272386369839,1342178793775,1447437605167,1481797343535,1517230823727,1551590562095], []⟩

private def certRow93 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(9,13)], 7, [32839,98375,301127,464967,1100767074375,1238470066247,1272829804615,1315775217735,1377926414407,1447451465799,1481811204167,1517642940487,1547265415239], []⟩

private def certRow94 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(9,15)], 14, [2254,107726,231630,1447437640910,1481797379278,1517230859470,1551590597838,500942], [(832,596509,0),(608,180,0),(352,132,18014622962014107079681),(592,180,583630100429931533142048),(336,132,18014623034513155067905),(112,330013,0),(580,602269,0),(324,182,0),(100,2544775016605,0),(84,2476055539869,0),(578,184,0),(322,2755838214237,0),(98,186,18239625997734123736096),(82,186,18237394464118729149472),(70,131165,0)]⟩

private def certRow95 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(9,14),(14,15)], 15, [72143,107983,1238027770319,1272387508687,206287,1342180727247,1377613063631,301519,1447437605327,1481797343695,1517230823887,1551590562255], [(16387,42,310989454449524416643119)]⟩

private def certRow96 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,13),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,12),(5,11),(10,12),(10,13),(11,13),(12,14)], 14, [37262,141710,168334,332174,436622,1113844650382,1168679014798,1203038753166,1307818758542,1342178496910,1377611977102,1411971715470,1491428610446], []⟩

private def certRow97 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(11,12),(11,14),(12,14)], 13, [37197,168269,373069,471373,1100725203277,1168270274893,1202630013261,1238204100941,1307818758477,1342178496845,1377611977037,1411971715405,1527235252557], []⟩

private def certRow98 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,14),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(9,14)], 7, [32839,98375,1238503620679,1272863359047,1377927462983,301127,1447452514375,1481812252743,1517245732935,1551605471303,464967], [(68,192,17717055570464267735489),(5,194,8559365156474872566209),(69,397327,0)]⟩

private def certRow99 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(9,14)], 14, [2254,71982,107726,231630,265518,1447437640910,1481797379278,1517230859470,1551590597838], [(576,190,0),(608,112,341489217895749784577),(592,112,341489290394797772801),(578,196,0)]⟩

private def certRow100 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(9,13)], 13, [1197,71981,1212457944237,132269,265517,1447437605165,1481797343533,1517230823725,465197], [(544,120,546955409610056109528065),(672,132,16793788300925313618945),(608,112,341489217894676042753),(546,186,0)]⟩

private def certRow101 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14),(8,9)], 8, [3368,32872,65640,1238026626152,1272386364520,205928,1447437605160,1481797343528,1517230823720,1551590562088,465192], [(520,44,0),(648,46,0)]⟩

private def certRow102 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(5,13),(6,9),(6,14),(9,14),(14,15)], 7, [1100763043911,32839,98375,1238201630791,1272387508295,1321009709127,1377918025799,301127,1447443077191,1481802815559,464967,1630247354439], [(12292,862991,0)]⟩

private def certRow103 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,11),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(11,13)], 7, [32839,98375,432199,464967,1100731553863,1249203224647,1285642289223,1320002027591,1377984086087,1412343824455,1447443208263,1481802946631,1517645037639], []⟩

private def certRow104 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(4,14),(5,9),(5,12),(5,13),(6,9),(6,14),(9,14)], 7, [32839,98375,301127,464967,1100734568519,1252290232391,1281447985223,1315807723591,1377918025799,1447883276359,1482243014727,1517235411015,1551595149383], []⟩

private def certRow105 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,14),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(5,13),(6,9),(6,14),(14,15)], 15, [2511,72143,199119,231887,301519,1139545213391,1212423342543,1238201731535,1281074731471,1447437605327,1481797343695,1517502335439,1551862073807], []⟩

private def certRow106 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(5,13),(6,9),(6,14)], 14, [2254,1139545213134,107726,173262,231630,1377611982030,1447437640910,1481797379278,1517502335182,1551862073550], [(576,204,0),(80,206,17938639427500034396161),(592,208,0),(68,210,0),(580,602269,0),(84,2476403261597,0)]⟩

private def certRow107 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,14)], 9, [2249,32873,65641,231625], [(72,188,0),(16456,198,0),(8264,200,0),(4168,200,16986400428841528035360),(2120,200,16946122485574107498528),(1096,200,16910381918931295242272),(328,202,0),(104,212,0),(88,212,16946122485574107498528)]⟩

private def certRow108 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,13),(8,14),(8,15),(9,11)], 11, [1163,71979,165003,265515,427147,1148033436971,1212457944203,1319797525803,1342392403083,1447437605163,1517634456875,1589238634795,1623598373163], []⟩

private def certRow109 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,13),(8,14),(8,15)], 9, [2249,32873,65641,1238466887785,177353,231625,1377611986121,1517639762025,467049,499817], [(8264,20,583706118833260004969504),(2120,216,0),(1096,216,583706084036944653813792)]⟩

private def certRow110 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,13)], 8, [1100766979176,32872,65640,1238466887784,1272826626152,205928,1342392270952,1415633207400,1447451370600,1481811108968,1517639762024,1547264271464], [(8,218,0)]⟩

private def certRow111 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,9),(6,13)], 13, [1197,1174978692269,107725,132269,231629,1447437640909,1481797379277,1517230859469], [(96,126,16758047734282501362689),(608,112,341489217894676042753),(352,134,305748651251863786497),(98,220,0)]⟩

private def certRow112 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,14),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,14),(7,15),(9,14)], 9, [1481,32873,65641,132553,165321,235977,1377613093321,1447437605321,1481797343689,1517230823881,1551590562249,1622639935593], [(16456,192,17717055570464267735489)]⟩

private def certRow113 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,14),(7,15)], 14, [2254,72910,231630,1447437606094,1481797344462,1517230824654,1551590563022,498894], [(832,596509,0),(608,28,18050363528656919335937),(352,28,18014622962014107079681),(592,28,18050363601155967324161),(336,28,18014623034513155067905),(112,330013,0),(584,44,577803160729645031164960),(328,44,576622569108961979599904),(104,32,18239626104315884701728),(88,32,18237394570700490115104),(578,224,0),(322,224,583706118905756905474080),(98,36,18239626104315884701728),(82,36,18237394570700490115104),(74,196701,0)]⟩

private def certRow114 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,14)], 7, [2247,32839,98375,464967], [(68,226,0),(8260,38,0),(4164,38,16986400428841528035360),(2116,38,16946122485574107498528),(1092,38,16910381918931295242272),(580,48,0),(324,48,17022140961399479830560),(100,82,523759889337443061761),(84,82,523759887209286734849)]⟩

private def certRow115 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,13),(7,12)], 12, [1196,1133946025132,71916,1202665501868,132268,210092,1377613067436,1411972805804,1447437605100,1481797343468,432364], [(160,4,16793788300958599615489)]⟩

private def certRow116 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,12),(9,12)], 7, [32839,98375,1238201630791,173447,1307820987783,1377918025799,300423,1447437641095,1481797379463], [(4100,138,0),(4101,80,0)]⟩

private def certRow117 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,13)], 7, [2247,32839,98375,177351,1377611986119,1411971724487,1447443208263,1481802946631,432199], [(68,38,17022140995451054295072),(4164,230,0),(84,232,7251053145419289601)]⟩

private def certRow118 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,9),(7,8)], 8, [2280,32872,65640,1238026626152,1272386364520,205928,301288,1447437605096,1481797343464,1517230823656,1551590562024], [(136,46,17022140922987439787040)]⟩

private def certRow119 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,7),(6,9)], 7, [2247,32839,98375,1238027769927,1272387508295,301127,1447437640903,1481797379271,1517230859463,1551590597831], [(68,48,17022140995451054295072),(324,236,0)]⟩

private def certRow120 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,14),(7,13),(7,15),(13,15)], 12, [1196,71852,132268,242860,465068,505004,1133946320044,1202665796780,1377613100204,1411972838572,1447437605036,1481797343404,1562531333292], []⟩

private def certRow121 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,14),(7,13),(7,15),(12,13)], 15, [2287,177391,198895,406767,1133944943855,1168270308591,1202629839087,1377611986159,1411971724527,1447442974959,1481802713327,1559241951471,1587159238895], []⟩

private def certRow122 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,12),(8,12),(8,14),(9,13)], 6, [32838,98374,400454,1103040486470,1238201630790,1281083448390,1353092005958,1377918025798,1414529122374,1447443176518,1481802914886,1555961355334,1589545828422], []⟩

private def certRow123 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,14),(7,13),(7,15)], 12, [1196,46252,71852,132268,242860,427180,465068,1202665718956,1377613100204,1411972838572,1447437605036,1481797343404,1622491051180], []⟩

private def certRow124 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,14),(7,13),(7,15)], 13, [1197,71853,1202629839085,132269,198893,1447437605037,1481797343405,465069], [(32928,240,0),(4256,242,0),(672,244,18240778919272016579616),(416,244,18240778919238730583072),(162,246,0)]⟩

private def certRow125 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,14),(7,11),(7,15)], 10, [1162,1139443739786,1202664408202,165002,240778,1377613098122,1411972836490,1485058507914,1517400622218,1551760360586,1622497461386], [(16464,244,16975949687514717166594),(16404,929941,0),(84,2622153767061,0)]⟩

private def certRow126 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,14),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(5,14),(6,7),(6,14),(7,15)], 15, [2287,71919,198895,465135,1202639276271,1238206974191,1286376331503,1377612273903,1411972012271,1447452412143,1481812150511,1517668010223,1552027748591], []⟩

private def certRow127 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,7),(6,14),(7,15)], 15, [2287,71919,1202629839087,170223,198895,1377611978991,1411971717359,1447442974959,1481802713327,1517230823663,1551590562031,465135], [(146,252,547031760187658496739360)]⟩

private def certRow128 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,11),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,7),(6,14),(7,11)], 10, [1162,44170,165002,240778,361610,1175953910922,1202664408202,1313253403786,1377613098122,1411972836490,1517400622218,1551760360586,1587227395210], []⟩

private def certRow129 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,7),(6,14),(7,11)], 11, [1163,71915,1202664408203,165003,198891,1377611978987,1411971717355,1447442974955,1517400622219,1551760360587,465131], [(144,100,17974379994139625426945),(146,256,0)]⟩

private def certRow130 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,9),(7,11),(8,13),(8,14)], 10, [1162,165002,240778,1133981707402,1176052434058,1212491498634,1308062024842,1377613098122,1411972836490,1485290079370,1517502334090,1554888426634,1589248165002], []⟩

private def certRow131 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(8,14),(9,12),(9,13),(12,15)], 15, [38287,107919,173455,300431,435599,1103005521295,1245641217423,1307820987791,1342180726159,1378718164367,1447675860367,1482035598735,1589238601103], []⟩

private def certRow132 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(7,12),(8,14),(9,13),(12,15)], 7, [32839,98375,300423,1103005521287,1238201630791,1272526766151,1307820987783,1377918025799,1447675860359,1482035598727,1555952604551,1589238601095,1627969912903], []⟩

private def certRow133 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(7,12),(8,14),(9,12),(9,13)], 6, [32838,98374,400454,1103040486470,1238201630790,1272526766150,1353221963846,1377918025798,1412243161158,1447443176518,1481802914886,1556259831878,1589248400454], []⟩

private def certRow134 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,12),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(8,14),(9,13),(12,15)], 13, [3373,38189,1168269118765,1211316442413,1245641217325,1284233235757,1307818988845,1342178727213,265517,398637,1589273169197,1627961429293], [(3584,729755,0)]⟩

private def certRow135 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(8,14),(9,13)], 12, [1196,1168340288684,107692,132268,1378718164140,1447675561132,1482035299500,435372], [(16416,260,8501011653161220313249),(544,262,0),(16928,3178546338393,0),(160,264,0),(16544,3178546336217,0),(672,266,0),(96,264,583706118939808479938592),(16480,3178546336153,0),(608,266,17022140995451054295072),(224,463257,0),(34,268,0),(16418,56,0),(546,600153,0),(162,2684361384025,0),(98,2615641907289,0)]⟩

private def certRow136 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,10),(4,11),(5,6),(5,12),(5,13),(6,7),(8,14),(8,15)], 9, [32873,65641,1244673376361,1277991878761,1308056649833,1342383882345,1447645216873,1482004955241,1517405929577,1551765667945,467049,499817], [(265,530451,0)]⟩

private def certRow137 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,10),(4,11),(5,6),(5,12),(5,13),(6,7),(8,9),(8,14)], 14, [3342,107790,298254,1139443502350,1175882566926,1244670201102,1277989752078,1313321520398,1346641071374,1447640960270,1482000698638,1517400624398,1551760362766], []⟩

private def certRow138 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,10),(4,11),(5,6),(5,12),(5,13),(6,7),(8,14)], 9, [8297,32873,65641,262249,467049,1244673376361,1277991878761,1308056649833,1342383882345,1447645216873,1482004955241,1517405929577,1551765667945], []⟩

private def certRow139 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,10),(4,11),(5,6),(5,12),(5,13),(6,7)], 8, [32872,65640,1244673376360,1277991878760,1308056649832,1342383882344,1447645216872,1482004955240,1517405929576,1551765667944], [(8,272,0),(520,274,0),(9,276,0),(521,595985,0)]⟩

private def certRow140 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,14)], 7, [32839,98375,170055,1377611978823,1411971717191,464967], [(8196,248,0),(4100,248,583670378373198953678880),(12292,862991,0),(2052,250,0),(10244,174,0),(6148,174,16986400428841528035360),(1028,250,583706084036944653813792),(9220,174,17022106092587228170272),(5124,174,16986365525944415914016),(3076,729743,0),(68,254,0),(8260,862607,0),(4164,797071,0),(2116,258,0),(1092,258,17022106092587228170272),(20,270,18239625997767409732640),(8212,3103520721167,0),(4116,3034801244431,0),(2068,270,16946122413077206993952),(1044,270,16910381846434394737696),(84,278,0),(5,170,16619697153722331304961),(8197,170,16617391310713117611009),(4101,170,16616238389242870502401),(2053,2963605426191,0),(1029,2894885949455,0),(69,397327,0),(21,264207,0)]⟩

private def certRow141 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,14),(2,6),(2,7),(2,13),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14),(14,15)], 7, [32839,98375,177223,209991,1377612273735,1411972012103,1447443208263,1481802946631,1517245641799,432199,464967,1629979318343], [(21,264207,0)]⟩

private def certRow142 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,14),(2,6),(2,7),(2,13),(3,8),(3,9),(4,10),(4,11),(4,14),(5,12),(5,13),(6,13),(6,14)], 7, [32839,98375,177223,209991,432199,464967,1100734477383,1252022196295,1377612273735,1411972012103,1447443208263,1481802946631,1517235411015], []⟩

private def certRow143 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,13),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(6,14)], 14, [2254,79054,1202630068430,177358,231630,1377611986126,1411971724494,1447443204302,1481802942670,1517230830798,428238], [(80,72,18232634411204845146113),(66,282,0),(82,284,0)]⟩

private def certRow144 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,6),(5,12),(5,13),(6,13)], 13, [1197,38093,71853,132269,231629,1447437605037,1481797343405,398541], [(96,286,16758047734282501362689),(608,176,341489217894676042753),(352,176,305748651251863786497),(104,158,0)]⟩

private def certRow145 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,12),(8,14),(9,13),(12,15)], 14, [3342,1133981643022,1168270200078,176398,1307818766606,1342178504974,298254,1447443074318,1481802812686,1556020727054,504078], [(4368,3035004668189,0),(4360,803037,0),(280,244,18197972316038411489281)]⟩

private def certRow146 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,9),(8,14),(9,11),(11,13)], 10, [1162,1133980724362,1168341369994,1202629946506,165002,1307820993674,1342180732042,306314,1487404008586,1517502334090,437386,1589443036298], [(272,244,15795283758467531448323)]⟩

private def certRow147 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,9),(8,10),(9,11),(11,13)], 10, [1162,1133980724362,1168341369994,107786,165002,1307820993674,1342180732042,306314,369930,1517502334090,437386], [(272,8,8500794576400225042561)]⟩

private def certRow148 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,11),(11,13)], 8, [32872,65640,1249069006952,173160,1307818763368,1342178501736,369768,1517235315816,1558306652264], [(8,290,503387990795058078058592),(1032,244,15795283758467531448323),(520,292,0),(1544,294,0),(9,186,15474771722020841492481),(1033,2895565359121,0),(521,595985,0)]⟩

private def certRow149 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,12),(8,14),(9,13),(12,14),(14,15)], 15, [106959,176591,274895,401871,1100762685903,1133981643215,1168270303695,1238201639375,1307818766799,1342178505167,1414151643599,1447437640143,1481797378511], []⟩

private def certRow150 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,12),(8,14),(9,13),(12,14)], 14, [3342,38286,1168270200078,106894,1238027769230,176398,1307818766606,1342178504974,298254,1447443074318,1481802812686,1556020727054], [(4352,298,0)]⟩

private def certRow151 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,11),(10,11)], 8, [1100730442856,32872,65640,1249069006952,173160,1307818763368,1342178501736,1420900204648,1455227437160,369768,1517235315816], [(8,300,12261839421918050027616)]⟩

private def certRow152 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,12),(6,13),(7,9),(8,14),(8,15)], 10, [1162,1176052434058,1212491498634,165002,1308062024842,1345703642250,1377920255114,1414354961546,1518345553034,1552705291402,1589248165002,1623607903370], [(2066,729173,0)]⟩

private def certRow153 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,12),(6,13),(7,9),(8,9),(8,14)], 14, [3342,107790,173326,238862,298254,1139477056782,1175916121358,1238199733518,1308057963790,1447443074318,1481802812686,1518345686286,1552705424654], []⟩

private def certRow154 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,9),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,12),(6,13),(6,14),(7,12),(9,12)], 8, [9320,32872,65640,295016,402536,1238199500904,1284432209000,1308057698408,1353083528296,1447443178600,1481802916968,1552705528936,1587065267304], []⟩

private def certRow155 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,12),(6,13),(7,9)], 8, [32872,65640,1238199500904,173160,1308057698408,238696,1447443014760,1481802753128,1518345561192,1552705299560], [(8,304,0),(520,306,0),(9,308,15801196917596526741536),(521,595985,0)]⟩

private def certRow156 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,7),(6,12),(7,9)], 8, [1101867951208,32872,65640,1238199500904,173160,1308057698408,238696,1414359220328,1447443014760,1481802753128,1518511095912], [(8,306,14699004091204643130400)]⟩

private def certRow157 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(7,9)], 6, [32838,98374,1238201630790,171078,1377918025798,302150,1447443078214,1481802816582], [(4,310,0),(132,312,0),(5,80,8478351835743229984),(133,462861,0)]⟩

private def certRow158 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,11)], 11, [1163,38187,1168341369995,165003,265515,398635], [(528,296,0),(1552,302,0),(656,10,0),(592,10,14242959490847705120),(536,314,259287220859604993)]⟩

private def certRow159 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,12)], 12, [1196,38188,107692,132268,265516,1447437640876,1481797379244], [(544,82,0),(672,232,0),(608,232,14242959490847705120),(548,314,407901640650229792)]⟩

private def certRow160 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,9),(7,13)], 8, [32872,65640,140392,196712,238696,1100767011944,1285506138216,1416706949224,1447713374312,1482073112680,1517640810600,1554010636392,1586991604840], []⟩

private def certRow161 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,13),(7,15)], 15, [2287,1174674781423,177391,198895,1377611986159,1411971724527,1447437732079,1481797470447,1517230950639,1551590689007,1586991641839], [(152,320,17022141206590572824608),(146,24,427464428314270645795841),(138,196703,0)]⟩

private def certRow162 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,11),(7,13),(10,12),(10,15)], 11, [1163,165003,198891,403595,501899,1138514638059,1168270305419,1202630043787,1377611986155,1411971724523,1456162736363,1553777820811,1586991641835], []⟩

private def certRow163 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(2,10),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,11),(7,13),(10,15)], 11, [1163,75915,165003,198891,329963,501899,1139683698827,1202628921579,1377617127563,1411976865931,1517230827659,1553777820811,1586991641835], []⟩

private def certRow164 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,11),(7,13)], 10, [1162,1134075030666,1202794507402,165002,1308066219146,240778,1377613098122,1411972836490,1485058344074,1553777820810,1586992753802], [(4112,324,0),(20,326,0),(4116,3034470627477,0)]⟩

private def certRow165 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,9),(7,15),(9,15)], 15, [2287,73007,107759,1238030687535,1272390425903,198895,265519,1447437732079,1481797470447,1517230950639,1551590689007,1587057632495], [(642,194,7378773535757494817249)]⟩

private def certRow166 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,9),(7,15),(8,9)], 8, [3368,32872,65640,196712,238696,498984,1238026658920,1272386397288,1447437606184,1481797344552,1517230824744,1551590563112,1586992751720], []⟩

private def certRow167 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,9),(7,15)], 9, [2281,32873,65641,196713,1447437732073,1481797470441,1517230950633,1551590689001], [(32904,330,0),(16520,188,547107778697568729532448),(392,332,0),(168,212,18202732616168465598496),(152,212,18126714106258232805408)]⟩

private def certRow168 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,9),(7,13),(9,15)], 12, [1196,1134075032748,1176052434092,1212491498668,132268,1305780401324,242860,1377613100204,1416338867372,1554009556140,1586992755884,1624808359084], [(3104,729753,0)]⟩

private def certRow169 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14),(7,9),(7,13)], 9, [2281,32873,65641,177385,196713,1377611986153,1447437732073,1481797470441,1517640810601,1551590689001,1586991641833], [(136,336,0),(152,320,0)]⟩

private def certRow170 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,14)], 7, [6215,32839,98375,196679,464967], [(8196,322,0),(4100,322,583670378373198953678880),(12292,862991,0),(2052,322,583630100429931533142048),(10244,328,0),(6148,328,16986400428841528035360),(1028,322,583594359863288720885792),(9220,328,17022106092587228170272),(5124,328,16986365525944415914016),(3076,729743,0),(516,334,0),(8708,338,0),(4612,338,16986400428841528035360),(2564,338,16946122485574107498528),(1540,338,16910381918931295242272),(260,334,583706118905756905474080),(8452,338,17022140961399479830560),(4356,338,16986400394756667574304),(2308,338,16946122451489247037472),(1284,338,16910381884846434781216),(772,596495,0),(36,170,17799135852936175948801),(8228,170,15437952611501353341953),(4132,170,14257360990818301776897),(2084,156,0),(1060,156,17022106092587228170272),(548,16,341352983999509828609),(292,16,305612417356697572353),(20,170,17799135925435223937025),(8212,156,16946122485574107498528),(4116,156,16946087582676995377184),(2068,170,13076769442565578723329),(1044,170,11896177821882527158273),(532,16,341353056498557816833),(276,16,305612489855745560577),(52,329999,0)]⟩

private def certRow171 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13),(12,13)], 12, [1196,38316,72108,132268,210092,1342378644908,1377613067436,1411972805804,1447437743276,1481797481644], [(8224,36,16758047734315787359233),(8232,80,15395986548570818592)]⟩

private def certRow172 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13),(6,13)], 13, [1197,32973,65741,98509,132269,231629], [(96,170,16758047734282501362689),(4192,342,0),(2144,220,229765044238743114753),(1120,220,229765010153882653697),(608,16,341489217894676042753),(352,16,305748651251863786497)]⟩

private def certRow173 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(5,13)], 6, [32838,98374], [(4,90,0),(8196,172,0),(4100,172,16986400428841528035360),(12292,862989,0),(2052,172,16946122485574107498528),(10244,178,0),(6148,178,458117738797769787424),(1028,172,16910381918931295242272),(9220,178,493823402543469922336),(5124,178,458082835900657666080),(3076,729741,0),(516,214,0),(8708,222,0),(4612,222,458117738797769787424),(2564,222,417839795530349250592),(1540,222,382099228887536994336),(260,214,17022140961399479830560),(8452,222,493858271355721582624),(4356,222,458117704712909326368),(2308,222,417839761445488789536),(1284,222,382099194802676533280),(772,596493,0),(132,228,0),(8324,234,0),(4228,234,458117738797769787424),(2180,234,417839795530349250592),(1156,234,382099228887536994336),(644,238,0),(388,238,493858271355721582624),(36,280,0),(8228,288,0),(4132,288,458117738797769787424),(2084,160,0),(1060,160,493823402543469922336),(548,316,8403941593810374657),(292,316,8369038696698253313),(164,318,8403941593810374657),(20,280,16946122485574107498528),(8212,160,417839795530349250592),(4116,160,417804892633237129248),(2068,288,417839795530349250592),(1044,288,382099228887536994336),(532,316,8403939465654047745),(276,316,8369036568541926401),(148,318,8403939465654047745),(52,329997,0),(5,340,0),(8197,344,0),(4101,344,458117738797769787424),(2053,344,417839795530349250592),(1029,344,382099228887536994336),(517,595981,0),(261,530445,0),(133,462861,0),(37,329741,0),(21,264205,0)]⟩

private def certRow174 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,10),(7,12),(8,14),(8,15),(9,13),(10,11)], 11, [1163,37195,73035,165003,239755,400715,1212435114123,1308065170571,1377613097099,1411972835467,1556032497803,1589248165003,1623607903371], []⟩

private def certRow175 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,10),(8,14),(8,15),(9,13),(10,11)], 7, [1103040123207,32839,98375,142663,1281074696519,1307818732871,1377918025799,1411971689799,364871,1555952603463,1589238600007,1623598338375], [(5124,348,0)]⟩

private def certRow176 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,10),(8,10),(8,14),(8,15),(9,13)], 13, [3373,38189,265517,398637,1176087074093,1211520554285,1247924981037,1272529030445,1308063173933,1350902484269,1450692351277,1589238601005,1623598339373], []⟩

private def certRow177 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,10),(4,10),(4,11),(5,9),(5,12),(8,14),(8,15),(9,13),(10,11)], 12, [1196,1138546025644,1168342385836,107692,132268,1377957971116,1412317709484,1447437640876,1482102408364,435372,1589249180844,1623608919212], [(224,463257,0)]⟩

private def certRow178 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,11),(4,10),(4,11),(5,9),(5,12),(8,11),(8,14),(9,13)], 10, [1162,1139545484426,1168341369994,109706,165002,1307820960906,1342180699274,273546,1414151646346,1486168949898,1517502334090,1589510145162], [(8208,260,8495211016877739349121)]⟩

private def certRow179 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,10),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,14),(8,15),(9,13),(10,13)], 13, [3373,38189,1168341370189,132429,165197,265517,364877,398637,1589238601005,1623598339373], [(1664,28,13252045108865486038019),(1600,28,13216304542222673781763),(1544,168,14511226504566683010144)]⟩

private def certRow180 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,14),(8,15),(9,13)], 10, [1162,1168341369994,165002,1517502334090,1589248165002,1623607903370], [(10256,3111905206997,0),(8720,242,430119829249756567241824),(2576,240,430119829249756567241824),(8464,3112041454101,0),(2320,2963605625365,0),(784,596501,0),(8336,3112041451989,0),(2192,350,0),(656,244,13441315275827780290656),(400,352,0),(8272,3112041451925,0),(2128,350,583706118939808479938592),(592,244,13441315275794494294112),(336,352,583706118939808479938592),(208,463253,0),(8216,870613,0),(2072,354,0),(536,246,430119829249756567241824),(280,356,17022106092587228170272),(152,2684357003477,0),(88,2615637526741,0),(8210,358,0),(2066,729173,0),(530,600149,0),(274,356,13444593896356506011744),(146,2684361451605,0),(82,2615641974869,0),(26,196693,0)]⟩

private def certRow181 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,12),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,12),(8,14),(9,13)], 13, [3373,38189,1168277507373,1238204943661,1307818988845,1342178727213,265517,1447450381613,1481810119981,398637,1589541604653], [(544,164,583670378300702053174304),(520,168,16981788670463639096352),(552,346331,0)]⟩

private def certRow182 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,12),(8,14),(9,13)], 12, [1196,1168270200076,107692,132268,298252,1447437640876,1481797379244,435372], [(288,290,0),(16672,300,0),(416,244,0),(352,244,17022140995451054295072),(290,362,0)]⟩

private def certRow183 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,11),(8,14),(9,13),(11,15)], 10, [1162,1139545484426,1168341369994,165002,1307820960906,1342180699274,273546,1486168949898,1517502334090,1589248165002,502922], [(8720,244,15795283757402379558915),(8216,870613,0),(536,2828312199381,0)]⟩

private def certRow184 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,11),(8,11),(8,14),(9,13),(12,14),(12,15)], 13, [3373,38189,265517,398637,1176120628525,1211554108717,1248998722861,1272530079021,1308064222509,1351976226093,1485052089645,1593601690925,1627961429293], []⟩

private def certRow185 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(7,11),(8,11),(8,14),(9,13)], 12, [1196,1138543928492,1176124892332,107692,132268,1308064089260,1352112538796,1386437674156,1412250600620,1447437640876,1481797379244,435372], [(16416,368,0)]⟩

private def certRow186 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,11),(8,14),(9,13)], 11, [1163,1168341369995,165003,298251,1447443074315,1517502334091,1556020727051,1589248165003], [(272,366,0),(400,370,0),(336,370,17022140995451054295072),(280,356,0),(274,356,12264038304436113672288)]⟩

private def certRow187 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,11),(8,12),(9,13),(10,14),(10,15)], 12, [1196,107692,132268,298252,435372,1138543928492,1168270200076,1307818732812,1342178471180,1447437640876,1481797379244,1591420652812,1625780391180], []⟩

private def certRow188 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,11),(8,12),(9,13)], 10, [1162,1139545484426,1168341369994,1212435147914,165002,1307820960906,1342180699274,273546,1412251681930,1486168949898,1517502334090,1556032531594], [(16,374,0)]⟩

private def certRow189 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(8,11),(9,13),(10,14),(10,15)], 12, [1196,1138543928492,1168340288684,107692,132268,1378718164140,1412250600620,1447675561132,1482035299500,435372,1591428097196,1625787835564], [(224,463257,0)]⟩

private def certRow190 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(8,11),(9,13)], 10, [1162,1139545484426,1168341369994,106634,165002,1307820960906,1342180699274,273546,1414151643274,368778,1517502334090], [(16,378,0),(8208,260,8498668655491552384129)]⟩

private def certRow191 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(8,12),(9,13)], 12, [1196,33036,65804,107692,132268,1307826037932,1342185776300,298252,1447437640876,1481797379244,435372], [(288,362,15867918057379643691009)]⟩

private def certRow192 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(9,13)], 8, [32872,65640,173160,1307818763368,1342178501736,435304], [(8,360,0),(4104,364,0),(2056,372,0),(6152,376,0),(1032,372,17022106092587228170272),(5128,376,493823402543469922336),(3080,729745,0),(520,82,525991493321581826049),(4616,797265,0),(2568,232,9482659257714380801),(1544,232,9482659224428384257),(24,270,0),(4120,3035004668177,0),(2072,380,0),(1048,380,493823402543469922336),(536,314,259287117780389889),(9,170,15474771790257134375937),(4105,382,0),(2057,2963605624849,0),(1033,2894886148113,0),(521,595985,0),(25,264209,0)]⟩

private def certRow193 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12)], 9, [1193,32873,65641,132265], [(40,384,0),(4136,318,0),(2088,316,0),(1064,316,14208056627021580320),(296,318,9482659257714380801),(168,316,9482659257714380801),(104,316,9447756360602259457)]⟩

private def certRow194 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,14),(6,15),(7,12),(8,12),(9,13)], 12, [2284,38124,65804,98572,198892,300268,1238027769068,1281083050220,1447443074316,1481802812684,1556020725996,1587057562860,1621417301228], []⟩

private def certRow195 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,14),(6,15),(7,12),(9,13)], 8, [32872,65640,1238199500904,173160,1308057698408,1342178501736,435304,1587065037928,1621424776296], [(6152,3038823654097,0),(5128,3038823654033,0),(3080,729745,0),(4616,3039027010129,0),(2568,60,18239626104349170698272),(1544,60,18239591201452058576928),(4105,388,0),(2057,2963605491729,0),(1033,2894886014993,0),(521,595985,0)]⟩

private def certRow196 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,11),(6,14),(7,12),(9,13),(11,15)], 14, [2254,142542,231630,502990,1139545213134,1175916260558,1212423342286,1377918224590,1411971689678,1447443007694,1481802746062,1519513503950,1556020725966], []⟩

private def certRow197 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,11),(6,14),(7,12),(9,13)], 11, [1163,1139545213131,1168341369995,1202665456779,165003,231627,1377918224587,1414354961547,1447443007691,1519513503947,1556020725963,1587065029771], [(80,392,0)]⟩

private def certRow198 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(7,12),(9,13)], 6, [32838,98374,1238201630790,171078,1377918025798,1411971718214,400454], [(4,390,0),(8196,260,13369762085018915605568),(2052,394,0),(10244,3111905206989,0),(1028,394,17022106092587228170272),(9220,3111905206925,0),(3076,729741,0),(132,380,310365676461381128353),(8324,3112041451981,0),(2180,380,310365676461381128353),(1156,380,310365676461381128353),(5,356,16838504255715110031521),(8197,376,310221565671351783585),(2053,2963605491725,0),(1029,2894886014989,0),(133,462861,0)]⟩

private def certRow199 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(7,12),(8,9),(8,13),(13,14),(13,15)], 6, [1103010896966,32838,98374,1238201630790,171078,1345708982342,1377918025798,1411971718214,400454,1555085426758,1594784579654,1629144318022], [(3076,729741,0)]⟩

private def certRow200 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(4,13),(5,7),(5,9),(7,12),(8,9),(8,13),(13,14)], 6, [32838,98374,171078,400454,1103010896966,1238201630790,1345708982342,1377918025798,1417779642438,1447848673350,1482208411718,1555085426758,1594784579654], []⟩

private def certRow201 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(7,12),(8,9),(8,13)], 13, [3341,1139477056781,1175916121357,107789,173325,1308057963789,1345432167693,298253,1447443074317,1481802812685,1519513505037], [(256,398,0),(272,400,0)]⟩

private def certRow202 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(7,12),(8,9),(8,11)], 6, [1103010896966,32838,98374,1238201630790,171078,1345708982342,1377918025798,1417712533574,1447781564486,1486365950022,400454], [(4,60,0)]⟩

private def certRow203 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(7,12),(8,9)], 8, [3368,32872,65640,1238199500904,173160,1308057698408,234792,1519513505064], [(520,402,0),(2568,404,0),(1544,404,14208056627021580320)]⟩

private def certRow204 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(7,12)], 9, [1193,32873,65641,132265,1308057698409,1447437606057,1481797344425,400553], [(40,396,0),(296,406,0),(168,314,0)]⟩

private def certRow205 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9),(6,7)], 9, [1193,32873,65641,132265,203945,1377613061289,1447437606057,1481797344425], [(40,406,14242887027233197088),(168,314,0)]⟩

private def certRow206 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,7),(5,9)], 7, [1191,32839,98375,132263,1377918025799,1447437640871,1481797379239], [(36,408,0),(548,314,0),(100,410,0)]⟩

private def certRow207 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(11,12),(12,13)], 11, [1195,37035,1168270043531,1202629781899,132267,1307818731915,1342178470283,1377611950475,1411971688843,331947,436619], [(4128,194,15878407960017203464224)]⟩

private def certRow208 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(9,11),(10,12),(11,13),(12,13),(12,14)], 14, [141710,305550,374158,1100764981646,1138345945486,1168270043534,1202629781902,1272387512718,1307818731918,1342178470286,1377611950478,1447443150222,1558168349070], []⟩

private def certRow209 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,5),(4,10),(5,11),(10,12),(10,13),(11,13),(12,14),(12,15)], 11, [1195,37035,1168345731243,1202629781931,132267,1307818731947,1342178470315,265643,298411,331947,403883], [(40992,416,17095928112516666853408),(24608,416,18239626245086659053600)]⟩

private def certRow210 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,5),(4,10),(4,13),(5,11),(10,12),(10,13),(12,14),(12,15)], 11, [1195,37035,132267,331947,430251,1168345531563,1307821117611,1342180855979,1378057585835,1412417324203,1523005260971,1593782174891,1628141913259], []⟩

private def certRow211 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,11),(5,12),(12,13),(12,14),(13,14),(13,15)], 15, [1100725238191,1168269029807,1202628768175,176559,1307818766767,1342178505135,1377611985327,1411971723695,1447443184047,1481802922415,407983,471471], [(8210,272479,0)]⟩

private def certRow212 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,13),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(11,13),(12,14),(12,15)], 11, [1195,37035,65963,98731,132267,331947,403883,1307831505067,1342191243435,1377624723627,1411984461995,1593782043819,1628141782187], []⟩

private def certRow213 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,13),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,5),(4,10),(5,11),(10,12),(10,13),(12,14),(12,15)], 11, [1195,37035,132267,331947,1168677930155,1203037668523,1307831505067,1342191243435,1378057585835,1412417324203,1523005260971,1593782043819,1628141782187], []⟩

private def certRow214 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(12,14),(12,15)], 13, [37197,168269,1307818758477,1342178496845,1377611977037,1411971715405,471373,504141], [(7168,414,458117738797769787424),(5136,807195,0),(3088,731419,0),(5128,3045410799835,0),(3080,418,0),(1048,420,0),(5124,3045410799771,0),(3076,418,583706118867344865430560),(1044,420,583706118867344865430560),(1036,196763,0),(5121,422,416938477760258443938208),(3073,424,0),(1041,264219,0),(1033,426,0),(1029,426,583706118867344865430560)]⟩

private def certRow215 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(12,13),(12,14),(13,15)], 14, [1100757677454,1168270043534,1202629781902,141710,1307818731918,1342178470286,1377611950478,1411971688846,341390,1482875549070,436622,505230], [(4130,335965,0)]⟩

private def certRow216 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,13),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(12,13),(12,14)], 11, [1195,37035,1168677930155,1203037668523,132267,1307831505067,1342191243435,1377624723627,1411984461995,331947,1523002151083,1593782043819], [(8224,194,14735862748951818111008)]⟩

private def certRow217 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(12,13),(12,14)], 13, [37197,1168270043533,1202629781901,141709,168269,1307818758477,1342178496845,1377611977037,1411971715405,471373], [(5120,430,0),(7168,414,458117738797769787424),(5121,432,0)]⟩

private def certRow218 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,11),(5,12),(10,11),(11,13),(12,13),(12,14),(13,15)], 14, [38286,136590,374158,505230,1100757710222,1168269227406,1202628965774,1272529139086,1307818726798,1342178465166,1377611945358,1411971683726,1558339163534], []⟩

private def certRow219 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(11,12),(11,15),(12,14)], 13, [1100725203277,37197,1168270274893,1202630013261,168269,1307818758477,1342178496845,1377611977037,1411971715405,373069,471373], [(37888,1006363,0),(33808,436,547069699636852691142688),(5136,807195,0)]⟩

private def certRow220 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(11,12),(12,14)], 11, [1195,37035,1168270043531,1202629781899,132267,1307818731915,1342178470283,1377611950475,1411971688843,331947,436619], [(4128,438,0),(20512,194,0)]⟩

private def certRow221 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,12),(5,11),(10,12),(10,13),(11,13),(12,14),(13,15)], 14, [37262,141710,168334,332174,436622,1100765112718,1168270043534,1202629781902,1307818758542,1342178496910,1377611977102,1411971715470,1629240725902], []⟩

private def certRow222 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,13),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,12),(5,11),(10,12),(10,13),(12,14),(13,15)], 11, [1195,37035,132267,331947,397483,1168677930155,1203037668523,1307831505067,1342191243435,1377624723627,1411984461995,1593782043819,1629214606507], []⟩

private def certRow223 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,12),(5,11),(10,12),(10,13),(12,14)], 13, [37197,1168270045517,1202629783885,143693,168269,1307818758477,1342178496845,1377611977037,1411971715405,397645,471373], [(3072,442,0),(1025,444,0),(3073,192,0)]⟩

private def certRow224 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,12),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(9,13),(10,12),(12,14)], 11, [1195,37035,132267,331947,1168341536939,1202670866603,1308230812843,1342590551211,1377923368107,1419891442859,1522871043243,1555952603307,1593500012715], []⟩

private def certRow225 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,12),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(9,13),(10,12),(12,14)], 8, [32872,65640,337000,393320,435304,1100757673064,1238037242984,1272529158248,1307830461544,1342190199912,1419626184808,1482982555752,1593772638312], []⟩

private def certRow226 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,13),(1,4),(1,5),(2,6),(2,7),(2,13),(3,8),(3,9),(3,12),(4,5),(4,10),(5,11),(10,12),(10,13),(12,14)], 11, [1195,37035,132267,331947,1168677930155,1215824921771,1308264367275,1342624105643,1378024031403,1412383769771,1523004212395,1557331444907,1593782043819], []⟩

private def certRow227 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,12),(4,5),(4,10),(5,11),(10,12),(10,13),(12,14)], 13, [37197,110925,1242352955725,168269,1307818758477,1342178496845,1377611977037,1411971715405,1482871124301,1515050930509,471373], [(1028,448,18240779131406893811744),(1025,450,18240779131406893811744),(1029,452,0)]⟩

private def certRow228 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(9,11),(10,12),(11,13)], 12, [1103046545740,37196,1168270271820,107852,1242352952652,168268,1307818758476,1342178496844,1377611977036,1411971715404,369996], [(1024,136,271611569047582273801545),(9216,416,0)]⟩

private def certRow229 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(9,11),(10,12)], 11, [1195,37035,1168341536939,1202629781803,132267,1307818731819,1342178470187,265515,331947,403755], [(544,456,0)]⟩

private def certRow230 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,12),(4,5),(4,10),(4,12),(5,11),(10,12),(10,13),(11,14),(11,15)], 13, [37197,110925,143693,168269,397645,1168270045517,1307818758477,1342178496845,1377611977037,1411971715405,1482871124301,1592528089421,1626887827789], []⟩

private def certRow231 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,11),(3,12),(4,5),(4,10),(4,12),(5,11),(10,12),(10,13),(11,14)], 13, [37197,110925,143693,168269,397645,1103107232077,1168343470413,1307818758477,1342178496845,1377985139021,1412344877389,1480691192141,1592459825485], []⟩

private def certRow232 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,12),(4,5),(4,10),(4,12),(5,11),(10,12),(10,13)], 11, [1195,37035,1168344482987,132267,1307821084843,1342180823211,1378024031403,1412383769771,331947,397483,1557331444907], [(32,460,0),(40,462,0)]⟩

private def certRow233 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,12),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(11,14),(11,15),(12,14)], 15, [38255,136559,407919,1112736306543,1168644380015,1203004118383,1275639249263,1307818726767,1342178465135,1377611945327,1411971683695,1455995098479,1557328336239], []⟩

private def certRow234 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,12),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(11,12),(11,15),(12,14)], 13, [12621,37197,1168645460301,1203005198669,168269,1307818758477,1342178496845,1377611977037,1411971715405,373069,471373,1627121553741], [(5136,807195,0)]⟩

private def certRow235 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,12),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(12,14)], 11, [1195,37035,1168644375723,1203004114091,132267,1307830456491,1342190194859,1377623675051,1411983413419,331947,1557328335019], [(16416,466,0),(4128,468,0),(20512,194,0)]⟩

private def certRow236 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,12),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(12,13)], 13, [12621,37197,65933,98701,141709,168269,1307818758477,1342178496845,1377611977037,1411971715405,1482972737869], [(5120,432,16986400428841528035360)]⟩

private def certRow237 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,12),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13),(11,12)], 11, [1195,37035,65931,98699,132267,1307830456491,1342190194859,1377623675051,1411983413419,331947,436619], [(4128,196,1522115534825709742092)]⟩

private def certRow238 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(10,12),(10,13)], 12, [37196,168268,1307818758476,1342178496844,1377611977036,1411971715404], [(1024,428,0),(9216,434,0),(3072,440,0),(11264,414,0),(1040,446,0),(9232,872729,0),(3088,731417,0),(1032,454,0),(9224,3114130276569,0),(3080,458,15395986581856815136),(1048,464,0),(1028,454,17022140922987439787040),(9220,3114130276505,0),(3076,458,15395984453700488224),(1044,464,493858232943681539104),(1036,196761,0),(1025,470,0),(9217,472,0),(3073,474,0),(1041,264217,0),(1033,82,411852089472221252620),(1029,82,411926398795206952972)]⟩

private def certRow239 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(9,13),(10,12),(12,14),(12,15)], 8, [1100757673064,32872,65640,1419626184808,337000,1482875544680,1522705399912,435304,1593772638312,1628132376680], [(200,463249,0),(168,416,7344398335099131965578),(104,416,8488096467669124165770),(152,2684361462033,0),(88,2615641985297,0),(56,330001,0)]⟩

private def certRow240 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(9,13),(10,12)], 12, [37196,107852,1242352952652,168268,1307818758476,1342178496844,1377611977036,1411971715404,1482871121228,435532], [(1024,478,0),(1028,448,0),(1025,450,0),(1029,402,421075452713284701568)]⟩

private def certRow241 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,9),(4,10),(5,11),(8,13),(8,14),(9,10),(10,12)], 11, [1195,37035,1168341337259,132267,1307820986539,1342180724907,1377923368107,299179,331947,1522871043243,1554888393899,1589248132267], [(40,74,17025562675669979203616)]⟩

private def certRow242 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,9),(4,10),(5,11),(9,10),(10,12)], 8, [1100757673064,32872,65640,140392,1307818730600,1342178468968,1419626184808,337000,1482875544680,1522872123496], [(8,482,0),(40,312,14094205397579867139)]⟩

private def certRow243 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,10),(3,8),(3,9),(4,9),(4,10),(8,9),(8,11),(10,14),(11,12),(11,13)], 14, [2382,37198,198990,231758,299342,1168340455758,1212389787982,1246885841230,1272387506510,1384188479822,1486363822414,1523911231822,1558270970190], []⟩

private def certRow244 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,9),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(10,12),(11,13),(11,14)], 12, [9548,37196,107852,1242352952652,168268,1307818758476,1342178496844,1377912787276,1411971715404,1482972734796,1558168216908,1592527955276], [(1028,486,18240781098433135020320)]⟩

private def certRow245 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,9),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(10,12)], 11, [1195,37035,1168543712427,1202903450795,132267,1307827310763,1342187049131,1377923368107,331947,1522871043243], [(32,488,0),(544,456,0)]⟩

private def certRow246 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(9,10),(10,12)], 9, [32873,65641,168265,1307818758473,1342178496841,1377611977033,1522705399913], [(1032,480,0),(3080,458,0),(1048,484,0),(1033,490,0)]⟩

private def certRow247 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,14),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(7,10),(7,14),(9,10),(11,12),(11,13),(14,15)], 6, [32838,98374,334918,465990,1100757670982,1247937593414,1275950366790,1350906708038,1377612274758,1419626184774,1482875542598,1523811647558,1558171385926], []⟩

private def certRow248 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(7,10),(7,14),(9,10),(11,12),(11,13)], 14, [2286,1168270043374,1202629781742,141550,1272387512558,198894,1377611950318,305390,1447572801774,1482972727534,1523808471278,1558168209646], [(130,494,0)]⟩

private def certRow249 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(6,14),(6,15),(7,10),(9,10),(11,12),(11,13)], 8, [32872,65640,229480,337000,1100757673064,1238032000104,1275948236904,1307825218664,1419626184808,1482982391912,1523811647592,1558171385960,1587065201768], []⟩

private def certRow250 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(7,10),(9,10),(11,12),(11,13)], 6, [7238,32838,98374,1247993142342,1275950366790,229446,1377923465286,1419626184774,334918,1482982391878,1523811647558,1558171385926], [(4,498,0)]⟩

private def certRow251 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(7,10),(9,10),(11,12),(11,13)], 7, [32839,98375,1242352952647,168263,1307818758471,1377611977031,1419626184775,1482871121223,1523811647559,1558171385927], [(1028,496,0),(1029,500,0)]⟩

private def certRow252 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11),(7,10),(9,10)], 11, [1195,37035,1168341536939,1202665623723,132267,1308063040683,1351072351403,1377923368107,1419723670699,331947], [(32,502,0)]⟩

private def certRow253 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(8,9),(8,11),(10,14),(10,15),(11,12),(11,13)], 12, [1100729131372,1168269156716,106860,1238027772268,1272527823212,1307820990828,1342180729196,303468,1447437640044,1591429144940,1625788883308], [(10496,875033,0),(10242,3116554715225,0),(2306,306,15917493543470385991681)]⟩

private def certRow254 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,8),(5,15),(8,9),(8,11),(9,10),(10,14),(11,12),(11,13)], 14, [37198,107854,140622,271694,299342,1103006568782,1168340455758,1280000954702,1307820986702,1342180725070,1486159384910,1523913363790,1558273102158], []⟩

private def certRow255 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(8,9),(8,11),(9,10),(10,14),(11,12),(11,13)], 5, [1103011057701,65573,98341,1247998476325,1307820986405,1342180724773,299045,331813,1486169116709,1523917619237,1558277357605,1591595860005], [(258,508,0)]⟩

private def certRow256 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(6,7),(6,10),(7,9),(8,9),(8,10),(9,11),(10,12)], 11, [1103011978539,1133974330667,73003,106795,1238027541803,1272387280171,204075,1346539462955,1377613061419,336171,1522837560619], [(512,68,14356214681622625365257)]⟩

private def certRow257 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,9),(8,9),(8,11),(10,12),(10,13),(11,14),(11,15)], 12, [1103040123212,37196,1168341373260,1211488047436,168268,1307818758476,1342178496844,1384153911628,1417439908172,1486159384908,1592637165900,1626996904268], [(9232,872729,0)]⟩

private def certRow258 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,9),(8,9),(8,11),(10,12),(10,13)], 11, [3339,1168270200075,107787,1242352952587,173323,1307818763531,1342178501899,298251,1447572802827,1522701176075,1557060914443], [(256,514,0),(258,78,15801048474666190344193)]⟩

private def certRow259 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(8,9),(8,11),(11,12),(11,13)], 10, [1162,107658,165002,1307820958858,1342180697226,271498,1486363821194,1523911230602,1558270968970], [(16,506,0),(528,510,0),(20,486,0),(532,512,5981976922140288360),(18,516,493967344008846936160),(530,598101,0),(22,131157,0)]⟩

private def certRow260 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,10),(4,5),(4,10),(5,11),(10,12)], 11, [1195,37035,1168342385835,132267,1307821019307,1342180757675,331947,1522666606763], [(32,518,531906787672133240928),(544,518,490401613506286749792),(288,518,489248692001713457248),(800,596503,0),(40,314,259147344445286403),(552,314,259142946398775299),(296,314,259141846887147523)]⟩

private def certRow261 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,9),(8,9),(8,11)], 10, [1162,38026,1168341369994,165002,1307820987530,1342180725898,1384153912458,300170,1486363821194], [(16,516,0),(24,80,6023718754320719875)]⟩

private def certRow262 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,9),(8,9)], 8, [3368,32872,65640,136488,173160,1307818763368,1342178501736,1447572802856], [(520,522,0)]⟩

private def certRow263 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,9),(5,12),(6,7),(6,13),(7,9)], 12, [1196,1133945005228,1176052434092,107692,132268,1313491387564,238764,1377613096108,1416468890796,1447437640876,1481797379244,1552867656876], [(32,298,498513438601154299695265)]⟩

private def certRow264 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,9),(6,7),(6,10),(8,11),(8,12)], 9, [1161,32873,65641,165001,203913,1377613061257,1449790570601,368745,401513], [(24,526,384367737979600406624),(152,312,11974091991588833376)]⟩

private def certRow265 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,9),(6,7),(6,10)], 8, [1101867918440,32872,65640,140392,1272525684840,1308056649832,1342178468968,1413285478504,1449790570600], [(8,528,0)]⟩

private def certRow266 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,11)], 10, [1162,38026,165002,365706], [(16,476,0),(528,492,0),(272,492,14242925439273240608),(784,596501,0),(144,492,14242887027233197088),(656,504,0),(400,504,407867383991076896),(80,492,14242852942372736032),(592,504,407901435565541408),(336,504,407867350705080352),(208,463253,0),(24,520,0),(536,524,12746885400987680),(280,524,12745785889359904),(152,530,12637929736307808),(88,530,12603844875846752),(20,520,14242887027233197088),(532,530,12710497436664896),(276,530,12676412576203840),(148,524,12744757244660768),(84,524,12743657733032992),(28,196757,0)]⟩

private def certRow267 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,10),(3,8),(3,9),(4,9),(4,10),(5,11),(8,9),(8,11),(10,15),(11,12),(12,13),(12,14)], 5, [65573,98341,299045,331813,438629,471397,1100729131365,1247755215205,1307820986405,1342180724773,1384197980197,1523917619237,1625788874789], []⟩

private def certRow268 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,11),(8,9),(8,11),(11,12),(12,13),(12,14)], 10, [1162,1139617670282,107658,165002,1307820958858,1342180697226,271498,1412250633354,1486363821194,1523911230602,1559450723466,1593810461834], [(20,534,0)]⟩

private def certRow269 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,11),(8,9),(8,11),(11,12)], 12, [1103039075692,38252,1168269156716,106860,1246714959212,1272527823212,1307820990828,1342180729196,1384153912684,303468,1447437640044], [(2048,536,0)]⟩

private def certRow270 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,11),(5,9),(9,12)], 10, [1162,38026,1168341369994,165002,1307820987530,1342180725898,300170,1521592865930], [(16,518,531870792959973689440),(2064,518,492671461803340892256),(272,538,15361958896106244192),(2320,2963865082389,0),(24,314,259112194432902147),(2072,314,259109995409646595),(280,314,259106696874763267)]⟩

private def certRow271 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,11),(5,9)], 9, [1193,32873,65641,132265,331945,364713], [(40,540,0),(296,524,0),(168,530,11512063114413152),(104,530,11477978253952096)]⟩

private def certRow272 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,14),(6,15),(12,13),(12,14)], 15, [2255,1168270309583,1202630047951,1238029973711,231631,1377616410831,1411976149199,1447442778319,1481802516687,407759,1559241951439,1593601689807], [(98,327775,0)]⟩

private def certRow273 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,12),(4,12),(4,13),(4,14),(6,8),(6,9),(7,10),(7,11),(12,14),(14,15)], 5, [65573,98341,397349,430117,462885,1101772820517,1252388831269,1307821084709,1380902637605,1415262375973,1450738913317,1485098651685,1630345953317], []⟩

private def certRow274 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,12),(3,14),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,14),(14,15)], 5, [1101774852133,65573,98341,1250308456485,1307821084709,1380902637605,1415262375973,1450740944933,1485100683301,397349,430117,1630345953317], [(16514,924107,0)]⟩

private def certRow275 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(8,13),(9,12),(9,14),(12,13)], 14, [3374,176430,265518,438574,1139656625454,1168340594990,1211182002478,1238192360750,1307818766638,1342178505006,1447442779438,1481802517806,1517231017262], []⟩

private def certRow276 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,12),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,14)], 14, [3470,37262,69006,1307918242190,232846,1380899131790,1415258870158,1450725904782,1485085643150,430478], [(4128,86,17894828095894649707587),(4112,546,0),(4144,330013,0),(4104,548,0),(4136,550,15533644854459827100739),(4120,286941,0)]⟩

private def certRow277 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,11),(6,12),(12,13),(12,14)], 10, [1162,165002,208010,1139242380426,1175081452682,1202771405962,1342391354506,1377613065354,1411972803722,1484319097994,1518338213002,1559276553354,1593636291722], []⟩

private def certRow278 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,9),(6,15),(9,15),(12,13),(12,14)], 15, [2255,71983,107727,1238192202959,231631,265519,1447442778319,1481802516687,1517230859471,1559241951439,1593601689807], [(608,4,8496398005433861800097),(578,4,8496286650194727403557)]⟩

private def certRow279 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,9),(6,15),(9,12),(12,13),(12,14)], 15, [2255,107727,231631,402639,1168270304463,1238192202959,1284500359375,1377616405711,1421802997967,1447442778319,1481802516687,1559241951439,1593601689807], []⟩

private def certRow280 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,5),(4,12),(5,13),(6,8),(6,9),(7,10),(7,11),(12,14),(12,15)], 13, [1197,37037,132269,1307918241965,1343318167725,1380902241453,1415261979821,1450727965869,1485087704237,397485], [(49184,1008539,0),(32808,3255864197339,0),(16424,3187144720603,0),(32804,3255864197275,0),(16420,3187144720539,0),(44,196763,0)]⟩

private def certRow281 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,9),(6,15),(8,9),(12,13),(12,14)], 8, [3368,32872,65640,1238026626152,163944,205928,1447442779432,1481802517800,1517199500392,1559241952552,1593601690920,497960], [(648,560,569310852570148976624736)]⟩

private def certRow282 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,9),(6,15),(12,13),(12,14)], 9, [2249,32873,65641,163945,231625,1447442778313,1481802516681,1559241951433,1593601689801], [(32840,556,0),(4168,558,0),(328,562,0),(88,558,580044551705301071530144)]⟩

private def certRow283 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(6,15),(7,12),(12,13),(12,14)], 15, [2255,72911,231631,400591,1134051952847,1202771429583,1238204909775,1377616403663,1411976142031,1447442778319,1481802516687,1559241951439,1593601689807], []⟩

private def certRow284 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,9),(6,12),(7,15),(12,13),(12,14)], 9, [2249,32873,65641,163945,229481,438473,471241,1238192326857,1377611985097,1447442778313,1481802516681,1517230983369,1622491181257], []⟩

private def certRow285 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,9),(6,12),(12,13),(12,14)], 7, [32839,98375,1238027769927,163911,1377616402503,301127,1447443175495,1481802913863,399431,1559283990599,1593643728967], [(68,566,583706118939808479938592),(5,568,0),(69,397327,0)]⟩

private def certRow286 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(6,15),(7,9),(12,13),(12,14)], 9, [2281,32873,65641,1238192167145,163945,198889,1447442778345,1481802516713,1517230823657,1559241951465,1593601689833,497897], [(392,560,306337527819859360121920)]⟩

private def certRow287 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(6,15),(12,13),(12,14)], 7, [2247,32839,98375,163911,1447442778311,1481802516679,1559241951431,1593601689799,497735], [(4164,566,0),(580,572,0),(324,572,583706118905756905474080),(84,566,580044551705301071530144)]⟩

private def certRow288 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(6,12),(12,13),(12,14)], 7, [2247,32839,98375,1238029965383,163911,1377616402503,1411976140871,1447443175495,1481802913863,399431,438471,471239], [(68,566,583706118939808479938592)]⟩

private def certRow289 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,12),(4,5),(4,12),(5,13),(6,8),(6,9),(7,10),(7,11),(12,14)], 14, [3470,37262,69006,168334,232846,1204739543438,1242352913806,1307918242190,1380899131790,1415258870158,1450725904782,1485085643150,1551692205454], []⟩

private def certRow290 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,5),(4,12),(5,13),(6,8),(6,9),(7,10),(7,11)], 12, [1164,38028,165004,1307918242956,1343318168716,1380902241420,1415261979788,1450727965836,1485087704204,431244], [(16,560,0),(24,578,0),(20,578,17022066758624970083360),(28,196761,0)]⟩

private def certRow291 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(6,9),(12,13),(12,14)], 7, [2247,32839,98375,1238027769927,163911,301127,1447442778311,1481802516679,1517200644167,1559241951431,1593601689799], [(68,572,583706118939808479938592),(324,580,306043637017931318336)]⟩

private def certRow292 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,8),(4,10),(4,11),(5,9),(5,12),(8,9),(9,13),(13,14),(13,15)], 6, [32838,98374,1245847781446,1281246658630,1377918025798,1412243161158,1447681949766,1482041688134,1517507674182,1556124565574,1594813874246,1629173612614], [(133,462861,0)]⟩

private def certRow293 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,10),(2,3),(2,6),(2,7),(3,8),(6,10),(6,11),(7,12),(7,13),(8,9),(8,10)], 9, [3337,43273,68873,1238366227721,1272725966089,207113,1342277986569,1484247797001,1519411833097,1553771571465], [(256,584,505564334939118744216904),(1280,578,13510416256704972914947),(264,32,16910381773833410481216),(1288,671955,0)]⟩

private def certRow294 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(0,7),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,6),(4,10),(4,11),(5,12),(6,12),(7,15),(12,13),(12,14)], 10, [1162,71818,165002,399498,1139247487114,1202630039690,1308052587658,1342391354506,1377618172042,1411977910410,1559276553354,1593636291722,1622491169930], []⟩

private def certRow295 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,15),(12,13),(12,14)], 7, [6215,32839,98375,163911,196679,1447442782279,1481802520647,1559241955399,1593601693767,497735], [(4612,568,583706118939808479938592),(4356,568,583706118905723619477536),(772,596495,0),(4116,588,583706118939808479938592),(532,568,580044551705267785533600),(276,568,580044551671182925072544)]⟩

private def certRow296 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,13),(4,10),(4,11),(5,12),(6,14),(12,13),(12,14),(13,15)], 7, [6215,32839,98375,163911,196679,464967,1238205143111,1378059714631,1412419452999,1447442782279,1481802520647,1559241955399,1629274275911], []⟩

private def certRow297 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,14),(12,13),(12,14)], 13, [5517,38285,1238192306573,1272386369933,211341,1342378644877,1377613068685,1411972807053,1447437744525,1481797482893,1587057563021], [(4104,592,0),(4100,86,8757999819858118904864),(4108,196763,0)]⟩

private def certRow298 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(12,13),(12,14)], 6, [32838,98374,163910], [(16388,544,0),(8196,544,582562420807271773734944),(24580,942925,0),(4100,552,8820183174745830720901),(20484,552,8783289686598411617669),(12292,552,8746396198451026068869),(2052,544,580044551705301071530144),(18436,3187201352397,0),(10244,3118481875661,0),(6148,554,0),(1028,544,578900853572731079329952),(17412,3187201352333,0),(9220,3118481875597,0),(5124,554,17022106092587228170272),(3076,729741,0),(516,564,0),(16900,3187203381837,0),(8708,3118483905101,0),(4612,570,0),(2564,2963605035597,0),(1540,2894885558861,0),(260,564,583706118905756905474080),(16644,3187203381773,0),(8452,3118483905037,0),(4356,570,17022140961399479830560),(2308,2963605035533,0),(1284,2894885558797,0),(772,596493,0),(132,574,0),(16516,3187203379661,0),(8324,3118483902925,0),(4228,576,0),(2180,2963605033421,0),(1156,2894885556685,0),(644,582,0),(388,582,17022140961399479830560),(20,552,8820183283605971145857),(16404,554,13360573760943645886624),(8212,554,13360538858046533765280),(4116,586,341524193038783643777),(2068,552,8672609331016294732929),(1044,552,8635715842868909184129),(532,570,13360573760943645886624),(276,570,13360573726858785425568),(148,576,13360573760943645886624),(5,590,0),(16389,594,0),(8197,594,15878442862914348091424),(4101,796685,0),(2053,594,13360573760943645886624),(1029,594,12216875628373653686432),(517,595981,0),(261,530445,0),(133,462861,0),(21,264205,0)]⟩

private def certRow299 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(10,13),(10,14),(11,12),(12,13)], 14, [37198,364878,406862,1100766089550,1168411824462,1202771562830,1238029972814,1272530220366,1307822821710,1342182560078,1377616040270,1411975778638,1559240937806], []⟩

private def certRow300 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(10,14),(10,15),(11,12),(12,13)], 13, [5517,38285,1168400067981,1202759806349,142733,1307818732941,1342178471309,1377611951501,1411971689869,1591420654989,1625780393357], [(7168,729755,0),(6176,745819,0),(5152,598,0)]⟩

private def certRow301 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(10,11),(10,14),(11,12),(12,13)], 13, [5517,38285,142733,339341,1168400067981,1202759806349,1271348407693,1307818732941,1342178471309,1377611951501,1411971689869,1488341439885,1591420654989], []⟩

private def certRow302 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(1,10),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(10,14),(11,12),(12,13)], 13, [5517,38285,1168400067981,1202759806349,142733,1271354502541,1307818732941,1342178471309,1377611951501,1411971689869,1482100315533,1591420654989], [(5120,598,0)]⟩

private def certRow303 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(1,10),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(10,13),(11,12),(12,13)], 11, [1163,43147,1168411895947,1202771634315,165003,1307822827659,1342182566027,1377616046219,1411975784587,328843,436363], [(4112,598,16687866942642173610144)]⟩

private def certRow304 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(11,12),(12,13)], 10, [1162,1168270306442,1202630044810,165002,1307823189130,1342182927498,1377616407690,1411976146058,404618], [(16,600,0),(8208,598,0),(2064,602,0),(10256,877269,0),(18,604,0),(8210,606,0),(2066,729173,0)]⟩

private def certRow305 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(8,9),(8,14),(8,15),(9,12),(12,13)], 13, [5517,38285,107917,271757,1238192203149,1272387478925,1307820959117,1342180697485,1417439909261,1447437641101,1481797379469,1589443040653,1623802779021], []⟩

private def certRow306 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(7,9),(8,14),(8,15),(9,12),(12,13)], 13, [5517,38285,107917,238989,1176052438413,1238192203149,1272386397581,1377613096333,1416332613005,1447437641101,1481797379469,1589238601101,1623598339469], []⟩

private def certRow307 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(8,14),(8,15),(9,12),(12,13)], 9, [5513,32873,65641,163945,467049,499817], [(12296,84,427832432984649868837984),(6152,164,393326348326181682816003),(5128,164,431105280189104484787203),(4360,610,0),(4232,612,0),(4168,612,583706118939808479938592),(4120,154,271575828689190475935849)]⟩

private def certRow308 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(8,13),(9,12),(12,13)], 9, [8297,32873,65641,1238205112425,163945,1307820963209,1342180701577,262249,1447442784361,1481802522729,434281], [(4104,550,0)]⟩

private def certRow309 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(9,12),(12,13)], 8, [32872,65640,1238029968488,163944,1307823187048,1342182925416,1447443178600,1481802916968,402536], [(8,614,0),(8200,86,0),(520,490,15506074084182100064),(8712,877137,0),(9,594,11119182819566813257760),(8201,616,0),(521,595985,0)]⟩

private def certRow310 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(6,13),(7,12),(8,12),(8,14)], 9, [32873,65641,163945,401513,467049,1101868179561,1238029967465,1313594179689,1342182924393,1387515674729,1447443177577,1481802915945,1552878305385], []⟩

private def certRow311 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(0,6),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,15),(7,12),(7,13),(9,12),(9,14)], 8, [32872,65640,163944,196712,402536,468072,1106028930152,1238029968488,1342182925416,1421871349864,1447443178600,1481802916968,1554112348264], []⟩

private def certRow312 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(7,12),(7,13),(9,12),(9,14)], 6, [32838,98374,1238029966406,163910,1377925496902,1411976141894,1447443176518,1481802914886,400454,433222,1590619570246], [(132,620,17095927937694318037024),(5,622,0),(133,462861,0)]⟩

private def certRow313 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(7,12),(7,13),(8,9),(9,12)], 6, [1103011126342,32838,98374,1238029966406,163910,1353225175110,1384461140038,1411976141894,1447443176518,1481802914886,400454,433222], [(4,14,427832433057217567097920)]⟩

private def certRow314 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(7,9),(7,12),(9,12)], 6, [1100766026822,32838,98374,1238027770950,163910,1350101401670,1377925496902,302150,1447443176518,1481802914886,400454], [(4,78,13369797132909828736064)]⟩

private def certRow315 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(7,12),(7,13),(9,12)], 9, [5513,32873,65641,1238192168329,163945,1308065169513,1447437606281,1481797344649,433545], [(4104,624,0),(4360,626,0),(4232,628,0)]⟩

private def certRow316 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(6,13),(7,12),(8,14),(8,15),(9,12)], 9, [5513,32873,65641,163945,204169,467049,499817,1238192168329,1346539394441,1377613061513,1447437606281,1481797344649,1552878305385], []⟩

private def certRow317 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(6,13),(7,12),(9,12)], 8, [1101868180584,32872,65640,1238029968488,163944,1313594179688,1342182925416,1421875413096,1447443178600,1481802916968,402536,1552878305384], [(8,632,0)]⟩

private def certRow318 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(6,7),(7,12),(9,12)], 6, [2278,32838,98374,1238029966406,163910,1377925496902,307430,1447443176518,1481802914886,400454], [(132,634,0)]⟩

private def certRow319 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(7,12),(9,12)], 7, [5511,32839,98375,1238192203143,163911,1377925496903,1447437641095,1481797379463], [(4100,630,0),(4612,628,0),(4164,636,0)]⟩

private def certRow320 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12)], 12, [1196,32940,65708,98476,132268], [(32,596,0),(2080,608,0),(1056,608,493823402543469922336),(3104,729753,0),(544,618,0),(2592,2963605035609,0),(1568,2894885558873,0),(288,618,493858271355721582624),(2336,2963605035545,0),(1312,2894885558809,0),(800,596505,0),(160,618,493858232943681539104),(2208,2963605033433,0),(1184,2894885556697,0),(672,638,0),(416,638,14242925439273240608),(96,618,493858198858821078048),(2144,2963605033369,0),(1120,2894885556633,0),(608,638,14242959490847705120),(352,638,14242925405987244064),(224,463257,0)]⟩

private def certRow321 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11)], 5, [65573,98341,331813,364581], [(2,346,0),(514,386,0),(258,386,14242925439273240608),(770,596491,0),(130,386,14242887027233197088),(642,412,0),(386,412,407867383991076896),(66,386,14242852942372736032),(578,412,407901435565541408),(322,412,407867350705080352),(194,463243,0),(18,532,443930265870501920),(530,542,0),(274,542,407867383991076896),(146,542,407828971951033376),(82,542,407794887090572320),(3,640,0),(515,595979,0),(259,530443,0),(131,462859,0),(67,397323,0),(19,264203,0)]⟩

private def certRow322 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,9),(4,10),(5,12),(9,11)], 12, [1196,37036,1168341337260,132268,1307820986540,1342180724908,299180,331948,1487233126572], [(32,518,531941690569244313696),(288,538,15432856505376868448),(40,314,259147343371576323),(296,314,259141845813437443)]⟩

private def certRow323 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,8),(8,9)], 5, [3333,65573,98341,140549,1307820986405,1342180724773,299045,331813], [(258,314,259250868256411649)]⟩

private def certRow324 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,5),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,12),(8,13),(9,11),(10,14),(10,15)], 11, [3371,37163,1211186057515,1238192360747,1307822821675,1342182560043,265515,332075,1517231017259,1554878861611,1591420652843,1625780391211], [(548,327831,0)]⟩

private def certRow325 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(0,8),(1,4),(1,5),(2,6),(2,7),(2,10),(3,8),(3,9),(4,9),(4,10),(5,12),(8,13),(9,11),(10,14)], 11, [3371,37163,265515,332075,1179103792427,1211186057515,1247755373867,1272386490667,1307822821675,1342182560043,1517231017259,1554878861611,1591420652843], []⟩

private def certRow326 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,12),(8,13),(9,11)], 10, [1162,1139248571530,107658,165002,1307826037898,1342185776266,1412239099018,369802,1517230859402,1554878989450], [(16,648,0),(272,186,16579270346514733768707),(20,650,0),(276,524437,0)]⟩

private def certRow327 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,11),(5,9),(8,11),(9,12),(10,13),(10,14),(11,15)], 12, [3372,38188,136492,265516,1211554108716,1272530079020,1307818726700,1342178465068,1447572802860,1481932541228,1557060914476,1591420652844,1626854133036], []⟩

private def certRow328 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,12),(8,10),(9,11),(10,13)], 11, [3371,37163,1168340488491,1211186057515,1238192360747,1272529030443,1307822821675,1342182560043,265515,332075,1517231017259,1557060914475], [(512,654,461847855358211061329001)]⟩

private def certRow329 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,5),(0,8),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,12),(8,10),(9,11)], 10, [1162,33034,65802,107658,165002,1307826037898,1342185776266,298250,369802,1517230859402], [(272,656,0)]⟩

private def certRow330 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,12),(9,11)], 8, [32872,65640,140392,163944,1307818730600,1342178468968,369768,1517198386280], [(8,170,11856904217612670739459),(1032,220,50987869701069349891),(520,490,12002141632692652128),(1544,664145,0),(9,652,0),(1033,658,0),(521,595985,0)]⟩

private def certRow331 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(3,11),(4,5),(4,10),(4,11),(5,9),(8,11),(9,12),(10,13),(10,14)], 12, [3372,38188,136492,265516,363820,1168269217068,1211554108716,1272530079020,1307818726700,1342178465068,1447572802860,1557060914476,1591420652844], []⟩

private def certRow332 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,11),(8,9),(8,13),(9,11),(11,12)], 10, [1162,1139243492490,1168270271626,107658,165002,1307820958858,1342180697226,271498,1417440035978,369802,1523944785034,1555083297930], [(16,662,8499448066507329021988)]⟩

private def certRow333 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,11),(9,11),(11,12)], 8, [32872,65640,140392,163944,1307818730600,1342178468968,1447717666920,369768,1523945865320], [(8,362,12250050335347627565059),(520,664,0),(9,656,458082656680368179296),(521,595985,0)]⟩

private def certRow334 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,11),(9,11)], 11, [1195,32939,65707,98475,132267,1307822821675,1342182560043,265515,332075], [(544,666,0)]⟩

private def certRow335 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(9,11)], 5, [65573,98341,1307820986405,1342180724773,299045,331813], [(2,384,417839795530349250592),(2050,316,11939368314701187104),(258,408,12941388518443356161),(2306,2974535391755,0),(18,644,0),(2066,739595,0),(274,646,12531381260290144),(3,660,0),(2051,668,0),(259,530443,0),(19,264203,0)]⟩

private def certRow336 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,8),(5,14),(9,10),(10,11),(11,12),(11,13)], 8, [1192,32872,65640,140392,1307818730600,1342178468968,337000,1488512385128,1523979419752,1558339158120,1585954759784], [(40,398,505716595144165802775553),(552,68,0)]⟩

private def certRow337 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,9),(4,10),(5,14),(9,10),(10,11),(11,12),(11,13)], 8, [1100757673064,32872,65640,140392,1307818730600,1342178468968,1419626184808,337000,1488512385128,1523979419752,1558339158120,1585954759784], [(40,68,18202732436981462108256)]⟩

private def certRow338 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,9),(4,10),(5,8),(9,10),(10,11),(11,12),(11,13)], 8, [1192,32872,65640,140392,1307818730600,1342178468968,299176,337000,1488512385128,1523979419752,1558339158120], [(40,68,17022140816264050804832)]⟩

private def certRow339 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,14),(9,10),(10,11),(11,12),(11,13)], 8, [32872,65640,140392,163944,337000,1104918422632,1307818730600,1342178468968,1419622121576,1488512385128,1523979419752,1558339158120,1585917863016], []⟩

private def certRow340 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(9,10),(10,11),(11,12),(11,13)], 5, [65573,98341,1307820986405,1342180724773,299045,331813,1488349921317,1523984728101,1558344466469], [(2,70,505711127771976238729248),(258,672,0),(18,674,0),(274,676,0),(3,678,0),(259,530443,0),(19,264203,0)]⟩

private def certRow341 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(2,11),(3,8),(3,9),(4,9),(4,10),(9,10),(10,11),(11,12)], 12, [2412,1138471471468,1168341346668,1212389788012,141676,1272387512684,199020,231788,1377611950444,305516,1452907956588], [(2048,456,301021732085721805131)]⟩

private def certRow342 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,11),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,9),(4,10),(5,13),(9,10),(10,11),(11,12)], 8, [1100757673064,32872,65640,140392,1272529125480,1307818730600,1342178468968,1419626184808,337000,360552,1523979419752,1551701999720], [(8,74,8499518991604562010403)]⟩

private def certRow343 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,5),(0,11),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,13),(9,10),(10,11),(11,12)], 8, [1104918422632,32872,65640,140392,163944,1307818730600,1342178468968,1419622121576,337000,360552,1523979419752,1551558124648], [(8,34,8499385924309127012643)]⟩

private def certRow344 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,11),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(9,10),(10,11),(11,12)], 5, [65573,98341,1307820986405,1342180724773,1377923596325,299045,331813,360485,1523984728101], [(2,76,14584976398836210698272),(18,684,0),(3,686,0),(19,264203,0)]⟩

private def certRow345 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(9,10),(10,11)], 11, [37195,107851,140619,1272387506507,1307820986699,1342180725067,1377611949387,299339], [(1024,680,0),(1028,682,0),(1025,688,0),(1029,314,259282577161028960)]⟩

private def certRow346 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,8),(5,11),(6,12),(6,13),(7,10),(9,10)], 7, [1103006568775,32839,98375,140615,1272527814727,1307820986695,1377916977223,299335,1483109339463,399431,432199], [(1028,110,13327922809025613470722)]⟩

private def certRow347 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(5,8),(5,11),(7,10),(9,10)], 6, [1103039372358,32838,98374,1238200582214,1272527814726,1351073431622,1377916977222,1412244209734,334918,1482875542598], [(4,692,0)]⟩

private def certRow348 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(7,10),(9,10)], 5, [1101904777253,65573,98341,1246957207589,1307820986405,1350910967845,299045,331813], [(2,232,11974271211813308448),(258,694,0)]⟩

private def certRow349 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,7),(4,9),(5,10),(7,9)], 6, [1100757638214,32838,98374,138310,1272527814726,1349832966214,1377916977222,302150,1448621473862], [(4,312,11974271107762062400)]⟩

private def certRow350 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,9),(5,10),(7,9)], 6, [1104918387782,32838,98374,138310,163910,1349828902982,1377916977222,302150,1448478907462], [(4,80,5056741982410478656)]⟩

private def certRow351 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,9),(7,9)], 5, [65573,98341,1308061958181,233509,1377920155685,299045], [(2,314,407901468819032096),(18,698,0),(3,700,0),(19,264203,0)]⟩

private def certRow352 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(9,10)], 10, [1162,37162,107658,165002,265514], [(528,690,0),(656,696,0),(592,696,11584668356937760),(532,702,325805653723168)]⟩

private def certRow353 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(8,9),(8,11)], 11, [3339,1168269151499,107787,140555,1307818730763,1342178469131,298251,1447437640971], [(256,518,0),(288,538,0),(258,314,259251967768236033),(290,314,259244271186841601)]⟩

private def certRow354 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(8,9)], 8, [3368,32872,65640,140392,1307818730600,1342178468968,332072], [(520,706,0),(552,646,0)]⟩

private def certRow355 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(7,9),(7,11),(8,9),(8,12)], 12, [3340,1133946113292,1168269151500,107788,140556,1272386397452,1307818730764,238860,298252,1447437640972,1485052159244], [(256,624,7268536287407200506121)]⟩

private def certRow356 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(7,9),(7,11)], 8, [32872,65640,140392,1272386397288,1307818730600,238696,1447713374312,1485291159656], [(8,396,417839722858599744608),(520,710,0),(9,710,14056869213890518153),(521,595985,0)]⟩

private def certRow357 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(6,7),(7,9)], 5, [1101868077093,65573,98341,1246855495717,1308061958181,1342180724773,1377920155685,299045,331813], [(2,302,9482657094124573697)]⟩

private def certRow358 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10),(7,9)], 7, [3367,32839,98375,1272527814727,265511,332071], [(516,712,0),(580,714,0),(532,702,0)]⟩

private def certRow359 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,9),(6,7)], 6, [2278,32838,98374,138310,1272527814726,1377916977222,299238], [(132,530,0)]⟩

private def certRow360 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,7),(4,9)], 7, [1159,32839,98375,164999,1377916977223], [(20,716,11405552151202880),(532,702,0),(84,718,0)]⟩

private def certRow361 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,9),(4,10)], 9, [1161,32873,65641,165001], [(24,670,0),(1048,704,0),(280,708,0),(152,720,253030759990368),(88,720,218945899529312)]⟩

private def certRow362 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(5,9)], 9, [1193,32873,65641,132265,331945], [(40,706,372853436310390880),(296,524,0),(168,530,11512063114413152),(104,530,11477978253952096)]⟩

private def certRow363 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10)], 5, [1157,65573,98341,331813], [(18,532,0),(530,724,0),(274,724,11550616782473248),(146,724,11512204742429728),(82,724,11478119881968672)]⟩

private def certRow364 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,9),(5,8)], 8, [1192,32872,65640,140392,1307818730600,1342178468968,299176], [(40,646,11439566246414432)]⟩

private def certRow365 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,9)], 5, [1157,65573,98341,1307820986405,1342180724773,299045], [(18,724,11584701610428448),(274,728,0)]⟩

private def certRow366 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11),(9,11)], 8, [1103845762152,32872,65640,131176,173160,1307818763368,1342178501736,1420729385064,1447405200488,369768], [(8,342,197631715680555438176)]⟩

private def certRow367 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11),(8,9)], 8, [3368,32872,65640,131176,173160,1307818763368,1342178501736,1447405200488,365864], [(520,490,13120158041164089440)]⟩

private def certRow368 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11),(6,12),(6,13),(7,9),(7,10),(11,14),(11,15)], 10, [1162,32906,65674,98442,165002,198890,1377918025866,1414155733226,1483146854538,1518338155754,1552697894122,1592536432778,1626896171146], []⟩

private def certRow369 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11),(6,12),(6,13),(7,9),(11,14),(11,15)], 7, [3367,32839,98375,131143,1307821774119,265511,365863,399431,432199,1592536432711,1626896171079], [(1540,736,0),(548,662,18234655040968917522658)]⟩

private def certRow370 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11),(6,11),(6,12),(6,13),(7,9),(11,14)], 8, [32872,65640,131176,173160,238696,1101872145512,1317650169960,1414493438056,1447405200488,1483146854504,1518645313640,1553005052008,1592528076904], []⟩

private def certRow371 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11),(6,12),(6,13),(7,9)], 11, [1195,1138168669355,1176052434091,107691,132267,238763,1377613096107,1416332706987,1447437640875,1518338180267,1552697918635], [(32,738,0),(96,740,0)]⟩

private def certRow372 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11),(6,11),(6,12),(7,9)], 7, [3367,32839,98375,131143,1283324906791,1317658525767,265511,1447443142727,366663,399431], [(516,10,9408350965520898050)]⟩

private def certRow373 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11),(7,9)], 6, [1103845694534,32838,98374,131142,1272387509318,1349862424646,1377918025798,302150,1447407426630], [(4,742,0),(2052,744,0)]⟩

private def certRow374 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,9),(5,11)], 9, [1193,32873,65641,131177], [(40,660,11974271211813308448),(2088,732,0),(1064,668,372998571706910752),(296,734,0),(168,746,0),(104,746,407901435565541408)]⟩

private def certRow375 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(5,7),(5,9)], 10, [1162,32906,65674,98442,165002,1308057698442,1345703642250,1377918025866,1414354961546], [(16,638,6209663688683653248)]⟩

private def certRow376 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10)], 5, [4133,65573,98341,131109,331813], [(2,640,11974271211813308448),(514,748,0),(258,748,407867383991076896),(770,596491,0),(130,748,407828971951033376),(642,750,0),(386,750,11550616782473248),(66,748,407794887090572320),(578,750,11584668356937760),(322,750,11550583496476704),(194,463243,0)]⟩

private def certRow377 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9)], 4, [65572,98340], [(2,642,0),(514,722,0),(258,722,11550616782473248),(770,596489,0),(130,722,11512204742429728),(642,720,0),(386,720,291617714047008),(66,722,11478119881968672),(578,720,325669288511520),(322,720,291584428050464),(194,463241,0),(34,726,0),(546,730,0),(290,730,291617714047008),(162,730,253205674003488),(98,730,219120813542432),(3,752,0),(515,595977,0),(259,530441,0),(131,462857,0),(67,397321,0),(35,329737,0)]⟩

private def certRow378 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(6,13),(7,10),(7,11),(7,13),(12,14),(12,15)], 5, [1102806683685,65573,98341,1251147317285,1319866794021,1354191962149,1381275631653,1415635370021,1451067768869,1485427507237,397349,430117], [(49154,1008523,0)]⟩

private def certRow379 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,5),(4,10),(4,11),(5,9),(5,12),(9,12),(12,13),(13,14),(13,15)], 8, [32872,65640,173160,402536,1100725232744,1307818763368,1342178501736,1421806174312,1447443178600,1481802916968,1559245127784,1594914537576,1629274275944], []⟩

private def certRow380 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,13),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(7,13),(12,14),(12,15)], 8, [2248,1148068038856,100552,1251147253960,1272827709640,1354123708616,1451062462664,1485422201032,1516560713928,1550516848840,1593568135368,1627927873736], [(580,602257,0)]⟩

private def certRow381 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,14),(12,15)], 13, [1165,165005,1380902241421,1415261979789,1450727965837,1485087704205,471181,503949], [(4240,3032314157531,0),(4176,3032314220955,0),(208,756,0),(4120,610,583398214417335640824899),(152,758,349679194086041845805476),(88,397531,0),(4116,610,583398288726658626525282),(148,465051,0),(84,758,427636213153649131565476),(28,196763,0),(4114,794715,0),(146,760,0),(82,760,583706044702982395726880),(26,196699,0),(22,131163,0)]⟩

private def certRow382 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,13),(12,14),(13,15)], 14, [37262,1171453523342,1204739519886,144782,1307918242190,1343318167950,1380899131790,1415258870158,1450725904782,1485085643150,430478,505230], [(4129,329757,0)]⟩

private def certRow383 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9),(4,10),(4,11),(5,12),(8,9),(8,14),(9,12),(12,13)], 13, [5517,38285,107917,1238192203149,1272387478925,1307820959117,1342180697485,271757,1417439909261,1447437641101,1481797379469,1589443040653], [(4100,620,18239626004364479499296)]⟩

private def certRow384 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,13),(12,14)], 13, [1165,37261,165005,1307918242189,1343318167949,1380902241421,1415261979789,1450727965837,1485087704205,471181], [(4112,764,0),(4120,766,16714236472978215181379),(4116,766,16714310782301200881762)]⟩

private def certRow385 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,13),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(7,12),(12,14),(13,15)], 14, [37262,105870,335246,368014,430478,1100733324686,1238026526094,1272387637646,1307918242190,1343318167950,1380899131790,1415258870158,1628967047566], []⟩

private def certRow386 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,12),(3,7),(4,11),(4,12),(6,8),(6,9),(7,10),(7,11),(11,13),(12,14)], 10, [3306,68842,142570,437482,1138571087082,1204739517674,1272530930922,1307818732778,1380911820010,1415271558378,1482168470762,1516157078762,1593568136426], []⟩

private def certRow387 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(7,12),(12,14)], 13, [1165,1133941862541,165005,1307820929165,241805,1380902241421,1415261979789,1450727965837,1485087704205,1519447442573,471181], [(24,770,0),(20,772,18240815054650796509216),(28,196763,0)]⟩

private def certRow388 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(5,14),(5,15),(6,8),(6,9),(6,12),(7,10),(7,11),(7,12)], 8, [2248,1138576427208,1171453522120,100552,143560,1272387449032,241864,1516157110472,1550516848840,1585950329032,1620310067400], [(3136,735889,0),(2624,2970171355729,0),(1600,2901451878993,0)]⟩

private def certRow389 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(6,12),(7,10),(7,11),(7,12)], 5, [1102806650917,65573,98341,1250073575461,1318793052197,1353118220325,1381242077221,1415601815589,1451034214437,1485393952805,397349,430117], [(2,776,0)]⟩

private def certRow390 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,12),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11),(12,13)], 13, [1165,37261,69005,110733,165005,1307918242189,232845,1380902241421,1415261979789,1450727965837,1485087704205], [(4112,766,16714236474077726776387)]⟩

private def certRow391 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,5),(4,12),(5,7),(6,8),(6,9),(7,10),(7,11)], 10, [3306,38122,68842,1204739511530,136426,1275638910186,1307918243050,1380899132650,1415258871018,1516292279530], [(128,516,341703906404711180391),(2176,516,341703906368203958375)]⟩

private def certRow392 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(7,10),(7,11)], 12, [1164,165004,1380902241420,1415261979788,1450727965836,1485087704204], [(16,762,0),(8208,768,0),(144,774,0),(8336,3101033634265,0),(80,774,17022066758624970083360),(8272,3101033697689,0),(208,778,0),(24,552,0),(8216,780,0),(152,518,341486570233429859468),(88,397529,0),(20,552,17022066758624970083360),(8212,780,493784068581211835424),(148,465049,0),(84,518,417615419363145357452),(28,196761,0),(18,580,531904715092842874912),(8210,860249,0),(146,782,15395881028975429664),(82,782,15321644169605221408),(26,196697,0),(22,131161,0)]⟩

private def certRow393 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,11),(4,12),(6,8),(6,9),(7,10),(7,11),(11,13),(12,14),(12,15)], 8, [2248,1138542872776,100552,1248999770312,1351976224968,1481797372104,1516157110472,1558134655176,1593568135368,1627927873736], [(1600,2901451878993,0),(1120,2901455931729,0),(608,2830523959633,0),(1092,2901997060241,0),(580,602257,0),(100,2545060092049,0)]⟩

private def certRow394 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,12),(4,11),(4,12),(5,10),(5,15),(6,8),(6,9),(7,10),(7,11),(11,13),(12,14)], 10, [1194,68842,132266,396522,437482,1133984754922,1204739517674,1307930920106,1380902241450,1415261979818,1485087704234,1593535628458,1620310035690], []⟩

private def certRow395 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,12),(4,11),(4,12),(6,8),(6,9),(7,10),(7,11),(11,13),(12,14)], 5, [1101767479333,65573,98341,1248999833637,1307925909541,1351987855397,1380902637605,1415262375973,364581,397349,1558237478949,1593541234725], [(1026,788,0)]⟩

private def certRow396 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,11),(4,12),(6,8),(6,9),(7,10),(7,11),(11,13)], 12, [1164,1133941861516,165004,1307820928140,240780,1380902241420,1415261979788,1450727965836,1485087704204,437388], [(16,786,0),(24,790,0),(20,772,0),(28,196761,0)]⟩

private def certRow397 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,11),(4,12),(6,8),(6,9),(6,11),(7,10),(7,11)], 5, [1102806618149,65573,98341,1248999833637,1317719310373,1352044478501,1381208522789,1415568261157,1451000660005,364581,397349], [(2,456,378417611206949999617)]⟩

private def certRow398 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(6,7),(6,9),(7,11),(8,9),(8,10),(9,12)], 10, [3338,1133974332682,68874,1202665497866,1238026626314,1272386364682,206090,1415428705546,1485188369674,402698], [(256,510,13175630935607562316072),(384,512,14313926402636875808)]⟩

private def certRow399 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(1,11),(2,3),(2,6),(3,7),(4,11),(4,12),(6,8),(6,9),(7,10),(7,11)], 5, [1101767479333,65573,98341,142373,1307925909541,240677,1380902480933,1415262219301,364581,397349], [(2,488,10932226161480882590721),(1026,500,341489185973372882945)]⟩

private def certRow400 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,11),(4,12),(6,8),(6,9),(7,10),(7,11)], 11, [1163,68843,165003,1380902241419,1415261979787,1450727965835,1516157078763], [(144,792,0),(208,794,0),(152,796,14201117614645710018),(146,798,0)]⟩

private def certRow401 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,7),(4,12),(6,8),(6,9),(7,10),(7,11),(8,9),(8,13),(8,14),(9,15)], 15, [1138404432175,71983,1244567509295,1272387279151,205103,1344358390063,268591,1450725939503,1485085677871,1516157081903,434479,467247], [(521,200735,0)]⟩

private def certRow402 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,7),(4,9),(4,12),(6,8),(6,9),(7,10),(7,11),(8,13),(8,14),(9,15)], 12, [1164,105612,165004,205964,334988,367756,500876,1133974332556,1343253324940,1380902241420,1415261979788,1554981586060,1589341324428], []⟩

private def certRow403 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,9),(3,7),(4,7),(4,12),(6,8),(6,9),(7,10),(7,11),(8,13),(8,14),(9,15)], 15, [2351,1138404362543,71983,100655,1244567509295,1272525719855,198959,1344358418735,268591,1450760472879,1485120211247,1516361484591], [(25088,934751,0)]⟩

private def certRow404 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,9),(3,7),(4,7),(4,9),(4,12),(6,8),(6,9),(7,10),(7,11),(8,13),(8,14)], 5, [65573,98341,233509,299045,397349,1102806552613,1246817779749,1315475390501,1381136171045,1450768924709,1485128663077,1554988990501,1589348728869], []⟩

private def certRow405 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,7),(4,12),(6,8),(6,9),(7,10),(7,11),(8,13),(8,14)], 9, [2249,1138404362441,100553,1272525719753,1344358418633,1450760472777,1485120211145,1516361484489,434377,467145], [(320,802,0),(80,804,0),(336,2761804482835,0),(68,806,0),(324,536723,0),(84,808,0)]⟩

private def certRow406 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,7),(4,12),(6,8),(6,9),(7,10),(7,11),(8,9),(8,13)], 9, [2249,1138404362441,71945,100553,1244567509257,1272525719753,1344358418633,1450760472777,1485120211145,1516361484489,434377], [(320,580,531904569951842828482)]⟩

private def certRow407 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,8),(3,7),(4,7),(4,12),(6,8),(6,9),(7,10),(7,11),(8,13)], 9, [2249,1138404362441,73929,100553,1244567511241,1272525719753,1344358418633,264393,1450760472777,1485120211145,1516361484489,434377], [(64,806,509365740288707412461600)]⟩

private def certRow408 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,7),(4,12),(6,8),(6,9),(7,10),(7,11)], 8, [2248,1138404362440,100552,1272525719752,1344358418632,1450760472776,1485120211144,1516361484488], [(64,810,0),(576,812,0),(80,792,493749165684099714080),(592,2830523959569,0),(68,814,0),(580,602257,0),(84,698,10249652966491396)]⟩

private def certRow409 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(6,8),(6,9),(7,9),(7,10),(8,11),(8,12),(9,10)], 10, [3306,1133974332650,68842,105770,1238026626282,1272386364650,206058,268586,1486262111466,1520621849834], [(640,516,189548884726626164806)]⟩

private def certRow410 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(6,8),(6,9),(7,9),(7,10),(9,10)], 8, [2248,1133941859528,1168339444936,100552,1238027707592,1272387445960,238792,1419724720328,337096], [(64,818,0)]⟩

private def certRow411 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,11),(4,12),(5,9),(6,8),(6,9),(7,9),(7,10)], 5, [65573,98341,1238027540773,1315571826725,1349896994853,268581,335141,364581,397349], [(514,456,378417541866850521089),(515,512,9590671698335793281)]⟩

private def certRow412 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(5,9),(6,8),(6,9),(7,9),(7,10)], 4, [1102806553636,65572,98340,1281212088356,1315571826724,1349896994852,1381141413924,300068,1450933551140], [(2,822,0)]⟩

private def certRow413 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,5),(4,12),(6,8),(6,9),(7,10),(7,11)], 5, [1157,65573,98341,1380902241413,1415261979781,1450727965829,1485087704197,397349], [(18,580,0),(146,782,0),(82,782,14168722664763493408)]⟩

private def certRow414 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(6,7),(6,11),(7,14),(8,9),(8,10),(11,12),(11,13),(13,14),(14,15)], 12, [1102807774572,1133974362476,72044,1202665764204,1238027540844,1272387279212,235884,1377613093228,1417439943020,1451799681388,472428], [(43008,1012569,0),(34880,764,582487443609669163122914),(10304,874905,0)]⟩

private def certRow415 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(6,7),(6,11),(7,14),(8,9),(8,10),(8,14),(11,12),(11,13),(14,15)], 15, [73167,106959,204239,303567,336335,1133974330831,1238027541967,1272387280335,1346539463119,1377613061583,1483978416591,1523843178959,1558202917327], []⟩

private def certRow416 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(6,7),(6,11),(7,14),(8,9),(8,10),(11,12),(11,13)], 14, [2286,71918,100590,1238027540718,1272387279086,198894,1417439942894,1451799681262,366830], [(8320,828,0),(4224,828,583670378373198953678880),(12416,875293,0),(384,830,0),(8576,3116405627421,0),(4480,3047686150685,0),(130,830,583706113126723962800387),(8322,3116416237661,0),(4226,3047696760925,0),(386,512,4937368063172643174)]⟩

private def certRow417 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(6,8),(6,9),(7,10),(7,11)], 5, [4133,65573,98341,131109,1380902244389,1415261982757,1450727968805,1485087707173,397349], [(2,832,14698789150795887640770),(130,796,15431767880450015426),(66,796,15429514981193875683),(194,698,13627424558520357)]⟩

private def certRow418 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(6,7),(6,10),(7,11),(8,9),(8,10),(9,12),(9,13)], 10, [2250,72906,100554,1238027541706,1272387280074,231626,1417439943882,367818,402698,435466], [(320,510,13175630935572195943752),(322,312,13164026185196280074)]⟩

private def certRow419 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(6,7),(6,10),(7,9),(8,9),(8,10),(9,11)], 10, [2250,1133980720330,72906,100554,1238027541706,1272387280074,231626,302282,369930], [(320,512,0)]⟩

private def certRow420 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(6,7),(6,10),(7,11),(8,9),(8,10)], 9, [3337,1133974333705,68873,1202665498889,1238026627337,1272386365705,207113,1449788443913,1485188369673], [(256,836,0),(384,838,443930265870501920)]⟩

private def certRow421 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(6,8),(6,9),(7,10),(7,11)], 4, [65572,98340], [(2,784,0),(2050,800,0),(1026,800,14208056627021580320),(3074,735881,0),(514,800,14168722664763493408),(2562,2970171355721,0),(1538,2901451878985,0),(258,800,14133819767651372064),(2306,2970171355657,0),(1282,2901451878921,0),(770,602633,0),(130,816,0),(2178,820,12531375924150466),(1154,820,11405476017307842),(642,824,11405476017307842),(386,824,11405475984801986),(66,816,14168722664763493408),(2114,824,9153641913057507),(1090,824,9153641880551651),(578,820,10279541819900131),(322,820,9153641913057507),(194,702,116625709963300),(34,826,0),(2082,2970175408457,0),(1058,2901455931721,0),(546,2830523959625,0),(290,2761804482889,0),(162,820,5781274325159106),(98,820,5779074297366755),(3,834,0),(2051,840,192888463337554114),(1027,840,191797747802800322),(515,840,190565195337236707),(259,840,189474479802482915),(131,464905,0),(67,397321,0),(35,329737,0)]⟩

private def certRow422 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,8),(3,7),(4,5),(4,12),(5,13),(6,8),(6,9),(7,9),(7,10),(8,10),(9,11),(12,14),(12,15)], 10, [3306,68842,100618,206058,301322,369898,1133974332650,1242352913642,1275638910186,1516292279530,1551692205290,1593568136426,1627927874794], []⟩

private def certRow423 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,5),(4,12),(5,13),(6,8),(6,9),(7,9),(7,10),(9,11),(12,14),(12,15)], 8, [2248,1133941859528,100552,1242352945352,1275638941896,238792,369864,1516292278472,1551692204232,1593568135368,1627927873736], [(1600,670289,0),(1092,844,0),(580,602257,0)]⟩

private def certRow424 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(3,12),(4,5),(4,12),(5,13),(6,8),(6,9),(7,9),(7,10),(9,11),(12,14)], 14, [3470,37262,69006,168334,232846,1204739543438,1242352913806,1307918242190,1380899131790,1415258870158,1450933554574,1487335853454,1551692205454], []⟩

private def certRow425 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,5),(4,12),(5,13),(6,8),(6,9),(7,9),(7,10),(9,11)], 12, [1164,38028,165004,1315571762316,1349896897676,1380902241420,1416368227468,1450727965836,1487335851148,431244], [(16,846,0),(24,848,0),(20,848,17022138745850263833632),(28,196761,0)]⟩

private def certRow426 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(4,9),(5,8),(5,15),(6,7),(6,10),(7,13),(8,9),(10,11),(10,12),(12,13),(13,14)], 9, [1161,32905,65673,98441,165001,496905,1313256506505,1346542503049,1456437526665,1488414900361,1526028370057,1559415029897,1594747846793], []⟩

private def certRow427 : QuotientRow :=
  ⟨16, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(2,7),(3,8),(5,8),(5,15),(6,7),(6,10),(7,13),(8,9),(10,11),(10,12),(12,13),(13,14)], 4, [65572,98340,1307820954660,1342180693028,267300,1456437526564,1488414900260,1526028369956,1559415029796,1594747846692,496676], [(546,606537,0),(515,852,0),(35,329737,0)]⟩

private def certRow428 : QuotientRow :=
  ⟨15, [(0,1),(0,2),(0,3),(0,5),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(5,14),(6,8),(6,9),(7,9),(7,10),(9,11)], 14, [1198,32942,65710,98478,132270,1315571826862,1349896994990,1381141414062,1416368227502,1450933551278,1487370518702], [(8224,854,433809058825791044944066),(4128,854,433807941933083457061058),(12320,860957,0)]⟩

private def certRow429 : QuotientRow :=
  ⟨14, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(4,13),(6,8),(6,9),(7,9),(7,10),(9,11)], 5, [65573,98341,1315571826725,1349896994853,1381141413925,1450933551141,1487370518565,397349,430117], [(2,438,391081610156780938235905),(514,456,378417543001795629057),(18,850,530751793588001146912),(530,2832736454923,0),(3,856,0),(515,512,9590671698370396289),(19,264203,0)]⟩

private def certRow430 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(4,5),(4,12),(6,8),(6,9),(7,9),(7,10),(9,11)], 5, [1157,65573,98341,1315571826725,1349896994853,1381141413925,1416368227461,1450933551141,1487370518565,397349], [(18,850,0)]⟩

private def certRow431 : QuotientRow :=
  ⟨13, [(0,1),(0,2),(0,3),(0,4),(1,4),(1,5),(2,3),(2,6),(3,7),(4,12),(6,8),(6,9),(7,9),(7,10),(9,11)], 5, [4133,65573,98341,131109,1315571826725,1349896994853,1381141413925,1416368230437,1450933551141,1487370518565,397349], [(2,856,14699004163701511129120)]⟩

private def certRow432 : QuotientRow :=
  ⟨12, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(6,8),(6,9),(7,9),(7,10),(9,11)], 4, [65572,98340,1315571826724,1349896994852,1381141413924,1450933551140,1487370518564], [(2,858,0),(514,824,11584701610428448),(34,860,0),(546,2832736454985,0),(3,862,0),(515,698,5746125109958793),(35,329737,0)]⟩

private def certRow433 : QuotientRow :=
  ⟨11, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(6,8),(6,9),(7,9),(7,10)], 9, [2249,68841,100553], [(192,864,0),(1216,820,0),(448,820,9335067566476320),(224,824,0),(208,824,11584701610428448),(194,702,116625676408873)]⟩

private def certRow434 : QuotientRow :=
  ⟨10, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(6,8),(6,9)], 7, [2151,32871,65639,198759], [(8,842,0),(520,866,0),(264,866,11550616782473248),(776,602639,0),(40,866,11439560877768898),(552,2830523959631,0),(296,2761804482895,0),(24,866,11405476017307842),(536,2830523959567,0),(280,2761804482831,0),(56,329999,0)]⟩

private def certRow435 : QuotientRow :=
  ⟨9, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7),(5,6),(6,8)], 7, [2151,32871,65639,1238198452327,198759,1381000808551], [(8,866,9187726738915555),(40,702,115526164781093)]⟩

private def certRow436 : QuotientRow :=
  ⟨8, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(3,7)], 6, [3142,32838,98374,232518], [(4,868,0),(36,870,0),(20,870,9043193202720),(52,329997,0)]⟩

private def certRow437 : QuotientRow :=
  ⟨8, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7)], 3, [132099,164867,198659,231427], [(1,754,0),(5,872,281492424736),(3,872,279414146112),(7,131143,0)]⟩

private def certRow438 : QuotientRow :=
  ⟨7, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6)], 3, [32835,132099,164867,198659], [(5,872,0)]⟩

private def certRow439 : QuotientRow :=
  ⟨7, [(0,1),(0,2),(0,3),(1,2),(1,4),(1,5),(2,6)], 3, [34819,66563,132099,164867,198659], [(1,872,210729239648)]⟩

private def certRow440 : QuotientRow :=
  ⟨6, [(0,1),(0,2),(0,3),(1,4),(1,5)], 2, [132098,164866], [(1,874,0),(9,876,0),(3,878,0),(11,196677,0)]⟩

private def certRow441 : QuotientRow :=
  ⟨5, [(0,1),(0,2),(0,3),(1,3),(1,4)], 2, [35842,99330,132098], [(1,876,4501636160)]⟩

private def certRow442 : QuotientRow :=
  ⟨4, [(0,1),(0,2),(0,3)], 1, [], [(1,880,0),(9,882,0),(5,882,4262944),(13,196739,0)]⟩

private def certRow443 : QuotientRow :=
  ⟨1, [], 0, [], [(0,884,0)]⟩

private def certificateRows : Array QuotientRow := #[certRow0,certRow1,certRow2,certRow3,certRow4,certRow5,certRow6,certRow7,certRow8,certRow9,certRow10,certRow11,certRow12,certRow13,certRow14,certRow15,certRow16,certRow17,certRow18,certRow19,certRow20,certRow21,certRow22,certRow23,certRow24,certRow25,certRow26,certRow27,certRow28,certRow29,certRow30,certRow31,certRow32,certRow33,certRow34,certRow35,certRow36,certRow37,certRow38,certRow39,certRow40,certRow41,certRow42,certRow43,certRow44,certRow45,certRow46,certRow47,certRow48,certRow49,certRow50,certRow51,certRow52,certRow53,certRow54,certRow55,certRow56,certRow57,certRow58,certRow59,certRow60,certRow61,certRow62,certRow63,certRow64,certRow65,certRow66,certRow67,certRow68,certRow69,certRow70,certRow71,certRow72,certRow73,certRow74,certRow75,certRow76,certRow77,certRow78,certRow79,certRow80,certRow81,certRow82,certRow83,certRow84,certRow85,certRow86,certRow87,certRow88,certRow89,certRow90,certRow91,certRow92,certRow93,certRow94,certRow95,certRow96,certRow97,certRow98,certRow99,certRow100,certRow101,certRow102,certRow103,certRow104,certRow105,certRow106,certRow107,certRow108,certRow109,certRow110,certRow111,certRow112,certRow113,certRow114,certRow115,certRow116,certRow117,certRow118,certRow119,certRow120,certRow121,certRow122,certRow123,certRow124,certRow125,certRow126,certRow127,certRow128,certRow129,certRow130,certRow131,certRow132,certRow133,certRow134,certRow135,certRow136,certRow137,certRow138,certRow139,certRow140,certRow141,certRow142,certRow143,certRow144,certRow145,certRow146,certRow147,certRow148,certRow149,certRow150,certRow151,certRow152,certRow153,certRow154,certRow155,certRow156,certRow157,certRow158,certRow159,certRow160,certRow161,certRow162,certRow163,certRow164,certRow165,certRow166,certRow167,certRow168,certRow169,certRow170,certRow171,certRow172,certRow173,certRow174,certRow175,certRow176,certRow177,certRow178,certRow179,certRow180,certRow181,certRow182,certRow183,certRow184,certRow185,certRow186,certRow187,certRow188,certRow189,certRow190,certRow191,certRow192,certRow193,certRow194,certRow195,certRow196,certRow197,certRow198,certRow199,certRow200,certRow201,certRow202,certRow203,certRow204,certRow205,certRow206,certRow207,certRow208,certRow209,certRow210,certRow211,certRow212,certRow213,certRow214,certRow215,certRow216,certRow217,certRow218,certRow219,certRow220,certRow221,certRow222,certRow223,certRow224,certRow225,certRow226,certRow227,certRow228,certRow229,certRow230,certRow231,certRow232,certRow233,certRow234,certRow235,certRow236,certRow237,certRow238,certRow239,certRow240,certRow241,certRow242,certRow243,certRow244,certRow245,certRow246,certRow247,certRow248,certRow249,certRow250,certRow251,certRow252,certRow253,certRow254,certRow255,certRow256,certRow257,certRow258,certRow259,certRow260,certRow261,certRow262,certRow263,certRow264,certRow265,certRow266,certRow267,certRow268,certRow269,certRow270,certRow271,certRow272,certRow273,certRow274,certRow275,certRow276,certRow277,certRow278,certRow279,certRow280,certRow281,certRow282,certRow283,certRow284,certRow285,certRow286,certRow287,certRow288,certRow289,certRow290,certRow291,certRow292,certRow293,certRow294,certRow295,certRow296,certRow297,certRow298,certRow299,certRow300,certRow301,certRow302,certRow303,certRow304,certRow305,certRow306,certRow307,certRow308,certRow309,certRow310,certRow311,certRow312,certRow313,certRow314,certRow315,certRow316,certRow317,certRow318,certRow319,certRow320,certRow321,certRow322,certRow323,certRow324,certRow325,certRow326,certRow327,certRow328,certRow329,certRow330,certRow331,certRow332,certRow333,certRow334,certRow335,certRow336,certRow337,certRow338,certRow339,certRow340,certRow341,certRow342,certRow343,certRow344,certRow345,certRow346,certRow347,certRow348,certRow349,certRow350,certRow351,certRow352,certRow353,certRow354,certRow355,certRow356,certRow357,certRow358,certRow359,certRow360,certRow361,certRow362,certRow363,certRow364,certRow365,certRow366,certRow367,certRow368,certRow369,certRow370,certRow371,certRow372,certRow373,certRow374,certRow375,certRow376,certRow377,certRow378,certRow379,certRow380,certRow381,certRow382,certRow383,certRow384,certRow385,certRow386,certRow387,certRow388,certRow389,certRow390,certRow391,certRow392,certRow393,certRow394,certRow395,certRow396,certRow397,certRow398,certRow399,certRow400,certRow401,certRow402,certRow403,certRow404,certRow405,certRow406,certRow407,certRow408,certRow409,certRow410,certRow411,certRow412,certRow413,certRow414,certRow415,certRow416,certRow417,certRow418,certRow419,certRow420,certRow421,certRow422,certRow423,certRow424,certRow425,certRow426,certRow427,certRow428,certRow429,certRow430,certRow431,certRow432,certRow433,certRow434,certRow435,certRow436,certRow437,certRow438,certRow439,certRow440,certRow441,certRow442,certRow443]

private def certificateDB (i : Nat) : QuotientRow := certificateRows.getD i default

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem verified0 : quotientOK certificateDB 0 = true := by decide +kernel
private theorem verified1 : quotientOK certificateDB 1 = true := by decide +kernel
private theorem verified2 : quotientOK certificateDB 2 = true := by decide +kernel
private theorem verified3 : quotientOK certificateDB 3 = true := by decide +kernel
private theorem verified4 : quotientOK certificateDB 4 = true := by decide +kernel
private theorem verified5 : quotientOK certificateDB 5 = true := by decide +kernel
private theorem verified6 : quotientOK certificateDB 6 = true := by decide +kernel
private theorem verified7 : quotientOK certificateDB 7 = true := by decide +kernel
private theorem verified8 : quotientOK certificateDB 8 = true := by decide +kernel
private theorem verified9 : quotientOK certificateDB 9 = true := by decide +kernel
private theorem verified10 : quotientOK certificateDB 10 = true := by decide +kernel
private theorem verified11 : quotientOK certificateDB 11 = true := by decide +kernel
private theorem verified12 : quotientOK certificateDB 12 = true := by decide +kernel
private theorem verified13 : quotientOK certificateDB 13 = true := by decide +kernel
private theorem verified14 : quotientOK certificateDB 14 = true := by decide +kernel
private theorem verified15 : quotientOK certificateDB 15 = true := by decide +kernel
private theorem verified16 : quotientOK certificateDB 16 = true := by decide +kernel
private theorem verified17 : quotientOK certificateDB 17 = true := by decide +kernel
private theorem verified18 : quotientOK certificateDB 18 = true := by decide +kernel
private theorem verified19 : quotientOK certificateDB 19 = true := by decide +kernel
private theorem verified20 : quotientOK certificateDB 20 = true := by decide +kernel
private theorem verified21 : quotientOK certificateDB 21 = true := by decide +kernel
private theorem verified22 : quotientOK certificateDB 22 = true := by decide +kernel
private theorem verified23 : quotientOK certificateDB 23 = true := by decide +kernel
private theorem verified24 : quotientOK certificateDB 24 = true := by decide +kernel
private theorem verified25 : quotientOK certificateDB 25 = true := by decide +kernel
private theorem verified26 : quotientOK certificateDB 26 = true := by decide +kernel
private theorem verified27 : quotientOK certificateDB 27 = true := by decide +kernel
private theorem verified28 : quotientOK certificateDB 28 = true := by decide +kernel
private theorem verified29 : quotientOK certificateDB 29 = true := by decide +kernel
private theorem verified30 : quotientOK certificateDB 30 = true := by decide +kernel
private theorem verified31 : quotientOK certificateDB 31 = true := by decide +kernel
private theorem verified32 : quotientOK certificateDB 32 = true := by decide +kernel
private theorem verified33 : quotientOK certificateDB 33 = true := by decide +kernel
private theorem verified34 : quotientOK certificateDB 34 = true := by decide +kernel
private theorem verified35 : quotientOK certificateDB 35 = true := by decide +kernel
private theorem verified36 : quotientOK certificateDB 36 = true := by decide +kernel
private theorem verified37 : quotientOK certificateDB 37 = true := by decide +kernel
private theorem verified38 : quotientOK certificateDB 38 = true := by decide +kernel
private theorem verified39 : quotientOK certificateDB 39 = true := by decide +kernel
private theorem verified40 : quotientOK certificateDB 40 = true := by decide +kernel
private theorem verified41 : quotientOK certificateDB 41 = true := by decide +kernel
private theorem verified42 : quotientOK certificateDB 42 = true := by decide +kernel
private theorem verified43 : quotientOK certificateDB 43 = true := by decide +kernel
private theorem verified44 : quotientOK certificateDB 44 = true := by decide +kernel
private theorem verified45 : quotientOK certificateDB 45 = true := by decide +kernel
private theorem verified46 : quotientOK certificateDB 46 = true := by decide +kernel
private theorem verified47 : quotientOK certificateDB 47 = true := by decide +kernel
private theorem verified48 : quotientOK certificateDB 48 = true := by decide +kernel
private theorem verified49 : quotientOK certificateDB 49 = true := by decide +kernel
private theorem verified50 : quotientOK certificateDB 50 = true := by decide +kernel
private theorem verified51 : quotientOK certificateDB 51 = true := by decide +kernel
private theorem verified52 : quotientOK certificateDB 52 = true := by decide +kernel
private theorem verified53 : quotientOK certificateDB 53 = true := by decide +kernel
private theorem verified54 : quotientOK certificateDB 54 = true := by decide +kernel
private theorem verified55 : quotientOK certificateDB 55 = true := by decide +kernel
private theorem verified56 : quotientOK certificateDB 56 = true := by decide +kernel
private theorem verified57 : quotientOK certificateDB 57 = true := by decide +kernel
private theorem verified58 : quotientOK certificateDB 58 = true := by decide +kernel
private theorem verified59 : quotientOK certificateDB 59 = true := by decide +kernel
private theorem verified60 : quotientOK certificateDB 60 = true := by decide +kernel
private theorem verified61 : quotientOK certificateDB 61 = true := by decide +kernel
private theorem verified62 : quotientOK certificateDB 62 = true := by decide +kernel
private theorem verified63 : quotientOK certificateDB 63 = true := by decide +kernel
private theorem verified64 : quotientOK certificateDB 64 = true := by decide +kernel
private theorem verified65 : quotientOK certificateDB 65 = true := by decide +kernel
private theorem verified66 : quotientOK certificateDB 66 = true := by decide +kernel
private theorem verified67 : quotientOK certificateDB 67 = true := by decide +kernel
private theorem verified68 : quotientOK certificateDB 68 = true := by decide +kernel
private theorem verified69 : quotientOK certificateDB 69 = true := by decide +kernel
private theorem verified70 : quotientOK certificateDB 70 = true := by decide +kernel
private theorem verified71 : quotientOK certificateDB 71 = true := by decide +kernel
private theorem verified72 : quotientOK certificateDB 72 = true := by decide +kernel
private theorem verified73 : quotientOK certificateDB 73 = true := by decide +kernel
private theorem verified74 : quotientOK certificateDB 74 = true := by decide +kernel
private theorem verified75 : quotientOK certificateDB 75 = true := by decide +kernel
private theorem verified76 : quotientOK certificateDB 76 = true := by decide +kernel
private theorem verified77 : quotientOK certificateDB 77 = true := by decide +kernel
private theorem verified78 : quotientOK certificateDB 78 = true := by decide +kernel
private theorem verified79 : quotientOK certificateDB 79 = true := by decide +kernel
private theorem verified80 : quotientOK certificateDB 80 = true := by decide +kernel
private theorem verified81 : quotientOK certificateDB 81 = true := by decide +kernel
private theorem verified82 : quotientOK certificateDB 82 = true := by decide +kernel
private theorem verified83 : quotientOK certificateDB 83 = true := by decide +kernel
private theorem verified84 : quotientOK certificateDB 84 = true := by decide +kernel
private theorem verified85 : quotientOK certificateDB 85 = true := by decide +kernel
private theorem verified86 : quotientOK certificateDB 86 = true := by decide +kernel
private theorem verified87 : quotientOK certificateDB 87 = true := by decide +kernel
private theorem verified88 : quotientOK certificateDB 88 = true := by decide +kernel
private theorem verified89 : quotientOK certificateDB 89 = true := by decide +kernel
private theorem verified90 : quotientOK certificateDB 90 = true := by decide +kernel
private theorem verified91 : quotientOK certificateDB 91 = true := by decide +kernel
private theorem verified92 : quotientOK certificateDB 92 = true := by decide +kernel
private theorem verified93 : quotientOK certificateDB 93 = true := by decide +kernel
private theorem verified94 : quotientOK certificateDB 94 = true := by decide +kernel
private theorem verified95 : quotientOK certificateDB 95 = true := by decide +kernel
private theorem verified96 : quotientOK certificateDB 96 = true := by decide +kernel
private theorem verified97 : quotientOK certificateDB 97 = true := by decide +kernel
private theorem verified98 : quotientOK certificateDB 98 = true := by decide +kernel
private theorem verified99 : quotientOK certificateDB 99 = true := by decide +kernel
private theorem verified100 : quotientOK certificateDB 100 = true := by decide +kernel
private theorem verified101 : quotientOK certificateDB 101 = true := by decide +kernel
private theorem verified102 : quotientOK certificateDB 102 = true := by decide +kernel
private theorem verified103 : quotientOK certificateDB 103 = true := by decide +kernel
private theorem verified104 : quotientOK certificateDB 104 = true := by decide +kernel
private theorem verified105 : quotientOK certificateDB 105 = true := by decide +kernel
private theorem verified106 : quotientOK certificateDB 106 = true := by decide +kernel
private theorem verified107 : quotientOK certificateDB 107 = true := by decide +kernel
private theorem verified108 : quotientOK certificateDB 108 = true := by decide +kernel
private theorem verified109 : quotientOK certificateDB 109 = true := by decide +kernel
private theorem verified110 : quotientOK certificateDB 110 = true := by decide +kernel
private theorem verified111 : quotientOK certificateDB 111 = true := by decide +kernel
private theorem verified112 : quotientOK certificateDB 112 = true := by decide +kernel
private theorem verified113 : quotientOK certificateDB 113 = true := by decide +kernel
private theorem verified114 : quotientOK certificateDB 114 = true := by decide +kernel
private theorem verified115 : quotientOK certificateDB 115 = true := by decide +kernel
private theorem verified116 : quotientOK certificateDB 116 = true := by decide +kernel
private theorem verified117 : quotientOK certificateDB 117 = true := by decide +kernel
private theorem verified118 : quotientOK certificateDB 118 = true := by decide +kernel
private theorem verified119 : quotientOK certificateDB 119 = true := by decide +kernel
private theorem verified120 : quotientOK certificateDB 120 = true := by decide +kernel
private theorem verified121 : quotientOK certificateDB 121 = true := by decide +kernel
private theorem verified122 : quotientOK certificateDB 122 = true := by decide +kernel
private theorem verified123 : quotientOK certificateDB 123 = true := by decide +kernel
private theorem verified124 : quotientOK certificateDB 124 = true := by decide +kernel
private theorem verified125 : quotientOK certificateDB 125 = true := by decide +kernel
private theorem verified126 : quotientOK certificateDB 126 = true := by decide +kernel
private theorem verified127 : quotientOK certificateDB 127 = true := by decide +kernel
private theorem verified128 : quotientOK certificateDB 128 = true := by decide +kernel
private theorem verified129 : quotientOK certificateDB 129 = true := by decide +kernel
private theorem verified130 : quotientOK certificateDB 130 = true := by decide +kernel
private theorem verified131 : quotientOK certificateDB 131 = true := by decide +kernel
private theorem verified132 : quotientOK certificateDB 132 = true := by decide +kernel
private theorem verified133 : quotientOK certificateDB 133 = true := by decide +kernel
private theorem verified134 : quotientOK certificateDB 134 = true := by decide +kernel
private theorem verified135 : quotientOK certificateDB 135 = true := by decide +kernel
private theorem verified136 : quotientOK certificateDB 136 = true := by decide +kernel
private theorem verified137 : quotientOK certificateDB 137 = true := by decide +kernel
private theorem verified138 : quotientOK certificateDB 138 = true := by decide +kernel
private theorem verified139 : quotientOK certificateDB 139 = true := by decide +kernel
private theorem verified140 : quotientOK certificateDB 140 = true := by decide +kernel
private theorem verified141 : quotientOK certificateDB 141 = true := by decide +kernel
private theorem verified142 : quotientOK certificateDB 142 = true := by decide +kernel
private theorem verified143 : quotientOK certificateDB 143 = true := by decide +kernel
private theorem verified144 : quotientOK certificateDB 144 = true := by decide +kernel
private theorem verified145 : quotientOK certificateDB 145 = true := by decide +kernel
private theorem verified146 : quotientOK certificateDB 146 = true := by decide +kernel
private theorem verified147 : quotientOK certificateDB 147 = true := by decide +kernel
private theorem verified148 : quotientOK certificateDB 148 = true := by decide +kernel
private theorem verified149 : quotientOK certificateDB 149 = true := by decide +kernel
private theorem verified150 : quotientOK certificateDB 150 = true := by decide +kernel
private theorem verified151 : quotientOK certificateDB 151 = true := by decide +kernel
private theorem verified152 : quotientOK certificateDB 152 = true := by decide +kernel
private theorem verified153 : quotientOK certificateDB 153 = true := by decide +kernel
private theorem verified154 : quotientOK certificateDB 154 = true := by decide +kernel
private theorem verified155 : quotientOK certificateDB 155 = true := by decide +kernel
private theorem verified156 : quotientOK certificateDB 156 = true := by decide +kernel
private theorem verified157 : quotientOK certificateDB 157 = true := by decide +kernel
private theorem verified158 : quotientOK certificateDB 158 = true := by decide +kernel
private theorem verified159 : quotientOK certificateDB 159 = true := by decide +kernel
private theorem verified160 : quotientOK certificateDB 160 = true := by decide +kernel
private theorem verified161 : quotientOK certificateDB 161 = true := by decide +kernel
private theorem verified162 : quotientOK certificateDB 162 = true := by decide +kernel
private theorem verified163 : quotientOK certificateDB 163 = true := by decide +kernel
private theorem verified164 : quotientOK certificateDB 164 = true := by decide +kernel
private theorem verified165 : quotientOK certificateDB 165 = true := by decide +kernel
private theorem verified166 : quotientOK certificateDB 166 = true := by decide +kernel
private theorem verified167 : quotientOK certificateDB 167 = true := by decide +kernel
private theorem verified168 : quotientOK certificateDB 168 = true := by decide +kernel
private theorem verified169 : quotientOK certificateDB 169 = true := by decide +kernel
private theorem verified170 : quotientOK certificateDB 170 = true := by decide +kernel
private theorem verified171 : quotientOK certificateDB 171 = true := by decide +kernel
private theorem verified172 : quotientOK certificateDB 172 = true := by decide +kernel
private theorem verified173 : quotientOK certificateDB 173 = true := by decide +kernel
private theorem verified174 : quotientOK certificateDB 174 = true := by decide +kernel
private theorem verified175 : quotientOK certificateDB 175 = true := by decide +kernel
private theorem verified176 : quotientOK certificateDB 176 = true := by decide +kernel
private theorem verified177 : quotientOK certificateDB 177 = true := by decide +kernel
private theorem verified178 : quotientOK certificateDB 178 = true := by decide +kernel
private theorem verified179 : quotientOK certificateDB 179 = true := by decide +kernel
private theorem verified180 : quotientOK certificateDB 180 = true := by decide +kernel
private theorem verified181 : quotientOK certificateDB 181 = true := by decide +kernel
private theorem verified182 : quotientOK certificateDB 182 = true := by decide +kernel
private theorem verified183 : quotientOK certificateDB 183 = true := by decide +kernel
private theorem verified184 : quotientOK certificateDB 184 = true := by decide +kernel
private theorem verified185 : quotientOK certificateDB 185 = true := by decide +kernel
private theorem verified186 : quotientOK certificateDB 186 = true := by decide +kernel
private theorem verified187 : quotientOK certificateDB 187 = true := by decide +kernel
private theorem verified188 : quotientOK certificateDB 188 = true := by decide +kernel
private theorem verified189 : quotientOK certificateDB 189 = true := by decide +kernel
private theorem verified190 : quotientOK certificateDB 190 = true := by decide +kernel
private theorem verified191 : quotientOK certificateDB 191 = true := by decide +kernel
private theorem verified192 : quotientOK certificateDB 192 = true := by decide +kernel
private theorem verified193 : quotientOK certificateDB 193 = true := by decide +kernel
private theorem verified194 : quotientOK certificateDB 194 = true := by decide +kernel
private theorem verified195 : quotientOK certificateDB 195 = true := by decide +kernel
private theorem verified196 : quotientOK certificateDB 196 = true := by decide +kernel
private theorem verified197 : quotientOK certificateDB 197 = true := by decide +kernel
private theorem verified198 : quotientOK certificateDB 198 = true := by decide +kernel
private theorem verified199 : quotientOK certificateDB 199 = true := by decide +kernel
private theorem verified200 : quotientOK certificateDB 200 = true := by decide +kernel
private theorem verified201 : quotientOK certificateDB 201 = true := by decide +kernel
private theorem verified202 : quotientOK certificateDB 202 = true := by decide +kernel
private theorem verified203 : quotientOK certificateDB 203 = true := by decide +kernel
private theorem verified204 : quotientOK certificateDB 204 = true := by decide +kernel
private theorem verified205 : quotientOK certificateDB 205 = true := by decide +kernel
private theorem verified206 : quotientOK certificateDB 206 = true := by decide +kernel
private theorem verified207 : quotientOK certificateDB 207 = true := by decide +kernel
private theorem verified208 : quotientOK certificateDB 208 = true := by decide +kernel
private theorem verified209 : quotientOK certificateDB 209 = true := by decide +kernel
private theorem verified210 : quotientOK certificateDB 210 = true := by decide +kernel
private theorem verified211 : quotientOK certificateDB 211 = true := by decide +kernel
private theorem verified212 : quotientOK certificateDB 212 = true := by decide +kernel
private theorem verified213 : quotientOK certificateDB 213 = true := by decide +kernel
private theorem verified214 : quotientOK certificateDB 214 = true := by decide +kernel
private theorem verified215 : quotientOK certificateDB 215 = true := by decide +kernel
private theorem verified216 : quotientOK certificateDB 216 = true := by decide +kernel
private theorem verified217 : quotientOK certificateDB 217 = true := by decide +kernel
private theorem verified218 : quotientOK certificateDB 218 = true := by decide +kernel
private theorem verified219 : quotientOK certificateDB 219 = true := by decide +kernel
private theorem verified220 : quotientOK certificateDB 220 = true := by decide +kernel
private theorem verified221 : quotientOK certificateDB 221 = true := by decide +kernel
private theorem verified222 : quotientOK certificateDB 222 = true := by decide +kernel
private theorem verified223 : quotientOK certificateDB 223 = true := by decide +kernel
private theorem verified224 : quotientOK certificateDB 224 = true := by decide +kernel
private theorem verified225 : quotientOK certificateDB 225 = true := by decide +kernel
private theorem verified226 : quotientOK certificateDB 226 = true := by decide +kernel
private theorem verified227 : quotientOK certificateDB 227 = true := by decide +kernel
private theorem verified228 : quotientOK certificateDB 228 = true := by decide +kernel
private theorem verified229 : quotientOK certificateDB 229 = true := by decide +kernel
private theorem verified230 : quotientOK certificateDB 230 = true := by decide +kernel
private theorem verified231 : quotientOK certificateDB 231 = true := by decide +kernel
private theorem verified232 : quotientOK certificateDB 232 = true := by decide +kernel
private theorem verified233 : quotientOK certificateDB 233 = true := by decide +kernel
private theorem verified234 : quotientOK certificateDB 234 = true := by decide +kernel
private theorem verified235 : quotientOK certificateDB 235 = true := by decide +kernel
private theorem verified236 : quotientOK certificateDB 236 = true := by decide +kernel
private theorem verified237 : quotientOK certificateDB 237 = true := by decide +kernel
private theorem verified238 : quotientOK certificateDB 238 = true := by decide +kernel
private theorem verified239 : quotientOK certificateDB 239 = true := by decide +kernel
private theorem verified240 : quotientOK certificateDB 240 = true := by decide +kernel
private theorem verified241 : quotientOK certificateDB 241 = true := by decide +kernel
private theorem verified242 : quotientOK certificateDB 242 = true := by decide +kernel
private theorem verified243 : quotientOK certificateDB 243 = true := by decide +kernel
private theorem verified244 : quotientOK certificateDB 244 = true := by decide +kernel
private theorem verified245 : quotientOK certificateDB 245 = true := by decide +kernel
private theorem verified246 : quotientOK certificateDB 246 = true := by decide +kernel
private theorem verified247 : quotientOK certificateDB 247 = true := by decide +kernel
private theorem verified248 : quotientOK certificateDB 248 = true := by decide +kernel
private theorem verified249 : quotientOK certificateDB 249 = true := by decide +kernel
private theorem verified250 : quotientOK certificateDB 250 = true := by decide +kernel
private theorem verified251 : quotientOK certificateDB 251 = true := by decide +kernel
private theorem verified252 : quotientOK certificateDB 252 = true := by decide +kernel
private theorem verified253 : quotientOK certificateDB 253 = true := by decide +kernel
private theorem verified254 : quotientOK certificateDB 254 = true := by decide +kernel
private theorem verified255 : quotientOK certificateDB 255 = true := by decide +kernel
private theorem verified256 : quotientOK certificateDB 256 = true := by decide +kernel
private theorem verified257 : quotientOK certificateDB 257 = true := by decide +kernel
private theorem verified258 : quotientOK certificateDB 258 = true := by decide +kernel
private theorem verified259 : quotientOK certificateDB 259 = true := by decide +kernel
private theorem verified260 : quotientOK certificateDB 260 = true := by decide +kernel
private theorem verified261 : quotientOK certificateDB 261 = true := by decide +kernel
private theorem verified262 : quotientOK certificateDB 262 = true := by decide +kernel
private theorem verified263 : quotientOK certificateDB 263 = true := by decide +kernel
private theorem verified264 : quotientOK certificateDB 264 = true := by decide +kernel
private theorem verified265 : quotientOK certificateDB 265 = true := by decide +kernel
private theorem verified266 : quotientOK certificateDB 266 = true := by decide +kernel
private theorem verified267 : quotientOK certificateDB 267 = true := by decide +kernel
private theorem verified268 : quotientOK certificateDB 268 = true := by decide +kernel
private theorem verified269 : quotientOK certificateDB 269 = true := by decide +kernel
private theorem verified270 : quotientOK certificateDB 270 = true := by decide +kernel
private theorem verified271 : quotientOK certificateDB 271 = true := by decide +kernel
private theorem verified272 : quotientOK certificateDB 272 = true := by decide +kernel
private theorem verified273 : quotientOK certificateDB 273 = true := by decide +kernel
private theorem verified274 : quotientOK certificateDB 274 = true := by decide +kernel
private theorem verified275 : quotientOK certificateDB 275 = true := by decide +kernel
private theorem verified276 : quotientOK certificateDB 276 = true := by decide +kernel
private theorem verified277 : quotientOK certificateDB 277 = true := by decide +kernel
private theorem verified278 : quotientOK certificateDB 278 = true := by decide +kernel
private theorem verified279 : quotientOK certificateDB 279 = true := by decide +kernel
private theorem verified280 : quotientOK certificateDB 280 = true := by decide +kernel
private theorem verified281 : quotientOK certificateDB 281 = true := by decide +kernel
private theorem verified282 : quotientOK certificateDB 282 = true := by decide +kernel
private theorem verified283 : quotientOK certificateDB 283 = true := by decide +kernel
private theorem verified284 : quotientOK certificateDB 284 = true := by decide +kernel
private theorem verified285 : quotientOK certificateDB 285 = true := by decide +kernel
private theorem verified286 : quotientOK certificateDB 286 = true := by decide +kernel
private theorem verified287 : quotientOK certificateDB 287 = true := by decide +kernel
private theorem verified288 : quotientOK certificateDB 288 = true := by decide +kernel
private theorem verified289 : quotientOK certificateDB 289 = true := by decide +kernel
private theorem verified290 : quotientOK certificateDB 290 = true := by decide +kernel
private theorem verified291 : quotientOK certificateDB 291 = true := by decide +kernel
private theorem verified292 : quotientOK certificateDB 292 = true := by decide +kernel
private theorem verified293 : quotientOK certificateDB 293 = true := by decide +kernel
private theorem verified294 : quotientOK certificateDB 294 = true := by decide +kernel
private theorem verified295 : quotientOK certificateDB 295 = true := by decide +kernel
private theorem verified296 : quotientOK certificateDB 296 = true := by decide +kernel
private theorem verified297 : quotientOK certificateDB 297 = true := by decide +kernel
private theorem verified298 : quotientOK certificateDB 298 = true := by decide +kernel
private theorem verified299 : quotientOK certificateDB 299 = true := by decide +kernel
private theorem verified300 : quotientOK certificateDB 300 = true := by decide +kernel
private theorem verified301 : quotientOK certificateDB 301 = true := by decide +kernel
private theorem verified302 : quotientOK certificateDB 302 = true := by decide +kernel
private theorem verified303 : quotientOK certificateDB 303 = true := by decide +kernel
private theorem verified304 : quotientOK certificateDB 304 = true := by decide +kernel
private theorem verified305 : quotientOK certificateDB 305 = true := by decide +kernel
private theorem verified306 : quotientOK certificateDB 306 = true := by decide +kernel
private theorem verified307 : quotientOK certificateDB 307 = true := by decide +kernel
private theorem verified308 : quotientOK certificateDB 308 = true := by decide +kernel
private theorem verified309 : quotientOK certificateDB 309 = true := by decide +kernel
private theorem verified310 : quotientOK certificateDB 310 = true := by decide +kernel
private theorem verified311 : quotientOK certificateDB 311 = true := by decide +kernel
private theorem verified312 : quotientOK certificateDB 312 = true := by decide +kernel
private theorem verified313 : quotientOK certificateDB 313 = true := by decide +kernel
private theorem verified314 : quotientOK certificateDB 314 = true := by decide +kernel
private theorem verified315 : quotientOK certificateDB 315 = true := by decide +kernel
private theorem verified316 : quotientOK certificateDB 316 = true := by decide +kernel
private theorem verified317 : quotientOK certificateDB 317 = true := by decide +kernel
private theorem verified318 : quotientOK certificateDB 318 = true := by decide +kernel
private theorem verified319 : quotientOK certificateDB 319 = true := by decide +kernel
private theorem verified320 : quotientOK certificateDB 320 = true := by decide +kernel
private theorem verified321 : quotientOK certificateDB 321 = true := by decide +kernel
private theorem verified322 : quotientOK certificateDB 322 = true := by decide +kernel
private theorem verified323 : quotientOK certificateDB 323 = true := by decide +kernel
private theorem verified324 : quotientOK certificateDB 324 = true := by decide +kernel
private theorem verified325 : quotientOK certificateDB 325 = true := by decide +kernel
private theorem verified326 : quotientOK certificateDB 326 = true := by decide +kernel
private theorem verified327 : quotientOK certificateDB 327 = true := by decide +kernel
private theorem verified328 : quotientOK certificateDB 328 = true := by decide +kernel
private theorem verified329 : quotientOK certificateDB 329 = true := by decide +kernel
private theorem verified330 : quotientOK certificateDB 330 = true := by decide +kernel
private theorem verified331 : quotientOK certificateDB 331 = true := by decide +kernel
private theorem verified332 : quotientOK certificateDB 332 = true := by decide +kernel
private theorem verified333 : quotientOK certificateDB 333 = true := by decide +kernel
private theorem verified334 : quotientOK certificateDB 334 = true := by decide +kernel
private theorem verified335 : quotientOK certificateDB 335 = true := by decide +kernel
private theorem verified336 : quotientOK certificateDB 336 = true := by decide +kernel
private theorem verified337 : quotientOK certificateDB 337 = true := by decide +kernel
private theorem verified338 : quotientOK certificateDB 338 = true := by decide +kernel
private theorem verified339 : quotientOK certificateDB 339 = true := by decide +kernel
private theorem verified340 : quotientOK certificateDB 340 = true := by decide +kernel
private theorem verified341 : quotientOK certificateDB 341 = true := by decide +kernel
private theorem verified342 : quotientOK certificateDB 342 = true := by decide +kernel
private theorem verified343 : quotientOK certificateDB 343 = true := by decide +kernel
private theorem verified344 : quotientOK certificateDB 344 = true := by decide +kernel
private theorem verified345 : quotientOK certificateDB 345 = true := by decide +kernel
private theorem verified346 : quotientOK certificateDB 346 = true := by decide +kernel
private theorem verified347 : quotientOK certificateDB 347 = true := by decide +kernel
private theorem verified348 : quotientOK certificateDB 348 = true := by decide +kernel
private theorem verified349 : quotientOK certificateDB 349 = true := by decide +kernel
private theorem verified350 : quotientOK certificateDB 350 = true := by decide +kernel
private theorem verified351 : quotientOK certificateDB 351 = true := by decide +kernel
private theorem verified352 : quotientOK certificateDB 352 = true := by decide +kernel
private theorem verified353 : quotientOK certificateDB 353 = true := by decide +kernel
private theorem verified354 : quotientOK certificateDB 354 = true := by decide +kernel
private theorem verified355 : quotientOK certificateDB 355 = true := by decide +kernel
private theorem verified356 : quotientOK certificateDB 356 = true := by decide +kernel
private theorem verified357 : quotientOK certificateDB 357 = true := by decide +kernel
private theorem verified358 : quotientOK certificateDB 358 = true := by decide +kernel
private theorem verified359 : quotientOK certificateDB 359 = true := by decide +kernel
private theorem verified360 : quotientOK certificateDB 360 = true := by decide +kernel
private theorem verified361 : quotientOK certificateDB 361 = true := by decide +kernel
private theorem verified362 : quotientOK certificateDB 362 = true := by decide +kernel
private theorem verified363 : quotientOK certificateDB 363 = true := by decide +kernel
private theorem verified364 : quotientOK certificateDB 364 = true := by decide +kernel
private theorem verified365 : quotientOK certificateDB 365 = true := by decide +kernel
private theorem verified366 : quotientOK certificateDB 366 = true := by decide +kernel
private theorem verified367 : quotientOK certificateDB 367 = true := by decide +kernel
private theorem verified368 : quotientOK certificateDB 368 = true := by decide +kernel
private theorem verified369 : quotientOK certificateDB 369 = true := by decide +kernel
private theorem verified370 : quotientOK certificateDB 370 = true := by decide +kernel
private theorem verified371 : quotientOK certificateDB 371 = true := by decide +kernel
private theorem verified372 : quotientOK certificateDB 372 = true := by decide +kernel
private theorem verified373 : quotientOK certificateDB 373 = true := by decide +kernel
private theorem verified374 : quotientOK certificateDB 374 = true := by decide +kernel
private theorem verified375 : quotientOK certificateDB 375 = true := by decide +kernel
private theorem verified376 : quotientOK certificateDB 376 = true := by decide +kernel
private theorem verified377 : quotientOK certificateDB 377 = true := by decide +kernel
private theorem verified378 : quotientOK certificateDB 378 = true := by decide +kernel
private theorem verified379 : quotientOK certificateDB 379 = true := by decide +kernel
private theorem verified380 : quotientOK certificateDB 380 = true := by decide +kernel
private theorem verified381 : quotientOK certificateDB 381 = true := by decide +kernel
private theorem verified382 : quotientOK certificateDB 382 = true := by decide +kernel
private theorem verified383 : quotientOK certificateDB 383 = true := by decide +kernel
private theorem verified384 : quotientOK certificateDB 384 = true := by decide +kernel
private theorem verified385 : quotientOK certificateDB 385 = true := by decide +kernel
private theorem verified386 : quotientOK certificateDB 386 = true := by decide +kernel
private theorem verified387 : quotientOK certificateDB 387 = true := by decide +kernel
private theorem verified388 : quotientOK certificateDB 388 = true := by decide +kernel
private theorem verified389 : quotientOK certificateDB 389 = true := by decide +kernel
private theorem verified390 : quotientOK certificateDB 390 = true := by decide +kernel
private theorem verified391 : quotientOK certificateDB 391 = true := by decide +kernel
private theorem verified392 : quotientOK certificateDB 392 = true := by decide +kernel
private theorem verified393 : quotientOK certificateDB 393 = true := by decide +kernel
private theorem verified394 : quotientOK certificateDB 394 = true := by decide +kernel
private theorem verified395 : quotientOK certificateDB 395 = true := by decide +kernel
private theorem verified396 : quotientOK certificateDB 396 = true := by decide +kernel
private theorem verified397 : quotientOK certificateDB 397 = true := by decide +kernel
private theorem verified398 : quotientOK certificateDB 398 = true := by decide +kernel
private theorem verified399 : quotientOK certificateDB 399 = true := by decide +kernel
private theorem verified400 : quotientOK certificateDB 400 = true := by decide +kernel
private theorem verified401 : quotientOK certificateDB 401 = true := by decide +kernel
private theorem verified402 : quotientOK certificateDB 402 = true := by decide +kernel
private theorem verified403 : quotientOK certificateDB 403 = true := by decide +kernel
private theorem verified404 : quotientOK certificateDB 404 = true := by decide +kernel
private theorem verified405 : quotientOK certificateDB 405 = true := by decide +kernel
private theorem verified406 : quotientOK certificateDB 406 = true := by decide +kernel
private theorem verified407 : quotientOK certificateDB 407 = true := by decide +kernel
private theorem verified408 : quotientOK certificateDB 408 = true := by decide +kernel
private theorem verified409 : quotientOK certificateDB 409 = true := by decide +kernel
private theorem verified410 : quotientOK certificateDB 410 = true := by decide +kernel
private theorem verified411 : quotientOK certificateDB 411 = true := by decide +kernel
private theorem verified412 : quotientOK certificateDB 412 = true := by decide +kernel
private theorem verified413 : quotientOK certificateDB 413 = true := by decide +kernel
private theorem verified414 : quotientOK certificateDB 414 = true := by decide +kernel
private theorem verified415 : quotientOK certificateDB 415 = true := by decide +kernel
private theorem verified416 : quotientOK certificateDB 416 = true := by decide +kernel
private theorem verified417 : quotientOK certificateDB 417 = true := by decide +kernel
private theorem verified418 : quotientOK certificateDB 418 = true := by decide +kernel
private theorem verified419 : quotientOK certificateDB 419 = true := by decide +kernel
private theorem verified420 : quotientOK certificateDB 420 = true := by decide +kernel
private theorem verified421 : quotientOK certificateDB 421 = true := by decide +kernel
private theorem verified422 : quotientOK certificateDB 422 = true := by decide +kernel
private theorem verified423 : quotientOK certificateDB 423 = true := by decide +kernel
private theorem verified424 : quotientOK certificateDB 424 = true := by decide +kernel
private theorem verified425 : quotientOK certificateDB 425 = true := by decide +kernel
private theorem verified426 : quotientOK certificateDB 426 = true := by decide +kernel
private theorem verified427 : quotientOK certificateDB 427 = true := by decide +kernel
private theorem verified428 : quotientOK certificateDB 428 = true := by decide +kernel
private theorem verified429 : quotientOK certificateDB 429 = true := by decide +kernel
private theorem verified430 : quotientOK certificateDB 430 = true := by decide +kernel
private theorem verified431 : quotientOK certificateDB 431 = true := by decide +kernel
private theorem verified432 : quotientOK certificateDB 432 = true := by decide +kernel
private theorem verified433 : quotientOK certificateDB 433 = true := by decide +kernel
private theorem verified434 : quotientOK certificateDB 434 = true := by decide +kernel
private theorem verified435 : quotientOK certificateDB 435 = true := by decide +kernel
private theorem verified436 : quotientOK certificateDB 436 = true := by decide +kernel
private theorem verified437 : quotientOK certificateDB 437 = true := by decide +kernel
private theorem verified438 : quotientOK certificateDB 438 = true := by decide +kernel
private theorem verified439 : quotientOK certificateDB 439 = true := by decide +kernel
private theorem verified440 : quotientOK certificateDB 440 = true := by decide +kernel
private theorem verified441 : quotientOK certificateDB 441 = true := by decide +kernel
private theorem verified442 : quotientOK certificateDB 442 = true := by decide +kernel
private theorem verified443 : quotientOK certificateDB 443 = true := by decide +kernel

private theorem verifiedRows (i : Fin 444) : quotientOK certificateDB i = true := by
  fin_cases i
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3
  · exact verified4
  · exact verified5
  · exact verified6
  · exact verified7
  · exact verified8
  · exact verified9
  · exact verified10
  · exact verified11
  · exact verified12
  · exact verified13
  · exact verified14
  · exact verified15
  · exact verified16
  · exact verified17
  · exact verified18
  · exact verified19
  · exact verified20
  · exact verified21
  · exact verified22
  · exact verified23
  · exact verified24
  · exact verified25
  · exact verified26
  · exact verified27
  · exact verified28
  · exact verified29
  · exact verified30
  · exact verified31
  · exact verified32
  · exact verified33
  · exact verified34
  · exact verified35
  · exact verified36
  · exact verified37
  · exact verified38
  · exact verified39
  · exact verified40
  · exact verified41
  · exact verified42
  · exact verified43
  · exact verified44
  · exact verified45
  · exact verified46
  · exact verified47
  · exact verified48
  · exact verified49
  · exact verified50
  · exact verified51
  · exact verified52
  · exact verified53
  · exact verified54
  · exact verified55
  · exact verified56
  · exact verified57
  · exact verified58
  · exact verified59
  · exact verified60
  · exact verified61
  · exact verified62
  · exact verified63
  · exact verified64
  · exact verified65
  · exact verified66
  · exact verified67
  · exact verified68
  · exact verified69
  · exact verified70
  · exact verified71
  · exact verified72
  · exact verified73
  · exact verified74
  · exact verified75
  · exact verified76
  · exact verified77
  · exact verified78
  · exact verified79
  · exact verified80
  · exact verified81
  · exact verified82
  · exact verified83
  · exact verified84
  · exact verified85
  · exact verified86
  · exact verified87
  · exact verified88
  · exact verified89
  · exact verified90
  · exact verified91
  · exact verified92
  · exact verified93
  · exact verified94
  · exact verified95
  · exact verified96
  · exact verified97
  · exact verified98
  · exact verified99
  · exact verified100
  · exact verified101
  · exact verified102
  · exact verified103
  · exact verified104
  · exact verified105
  · exact verified106
  · exact verified107
  · exact verified108
  · exact verified109
  · exact verified110
  · exact verified111
  · exact verified112
  · exact verified113
  · exact verified114
  · exact verified115
  · exact verified116
  · exact verified117
  · exact verified118
  · exact verified119
  · exact verified120
  · exact verified121
  · exact verified122
  · exact verified123
  · exact verified124
  · exact verified125
  · exact verified126
  · exact verified127
  · exact verified128
  · exact verified129
  · exact verified130
  · exact verified131
  · exact verified132
  · exact verified133
  · exact verified134
  · exact verified135
  · exact verified136
  · exact verified137
  · exact verified138
  · exact verified139
  · exact verified140
  · exact verified141
  · exact verified142
  · exact verified143
  · exact verified144
  · exact verified145
  · exact verified146
  · exact verified147
  · exact verified148
  · exact verified149
  · exact verified150
  · exact verified151
  · exact verified152
  · exact verified153
  · exact verified154
  · exact verified155
  · exact verified156
  · exact verified157
  · exact verified158
  · exact verified159
  · exact verified160
  · exact verified161
  · exact verified162
  · exact verified163
  · exact verified164
  · exact verified165
  · exact verified166
  · exact verified167
  · exact verified168
  · exact verified169
  · exact verified170
  · exact verified171
  · exact verified172
  · exact verified173
  · exact verified174
  · exact verified175
  · exact verified176
  · exact verified177
  · exact verified178
  · exact verified179
  · exact verified180
  · exact verified181
  · exact verified182
  · exact verified183
  · exact verified184
  · exact verified185
  · exact verified186
  · exact verified187
  · exact verified188
  · exact verified189
  · exact verified190
  · exact verified191
  · exact verified192
  · exact verified193
  · exact verified194
  · exact verified195
  · exact verified196
  · exact verified197
  · exact verified198
  · exact verified199
  · exact verified200
  · exact verified201
  · exact verified202
  · exact verified203
  · exact verified204
  · exact verified205
  · exact verified206
  · exact verified207
  · exact verified208
  · exact verified209
  · exact verified210
  · exact verified211
  · exact verified212
  · exact verified213
  · exact verified214
  · exact verified215
  · exact verified216
  · exact verified217
  · exact verified218
  · exact verified219
  · exact verified220
  · exact verified221
  · exact verified222
  · exact verified223
  · exact verified224
  · exact verified225
  · exact verified226
  · exact verified227
  · exact verified228
  · exact verified229
  · exact verified230
  · exact verified231
  · exact verified232
  · exact verified233
  · exact verified234
  · exact verified235
  · exact verified236
  · exact verified237
  · exact verified238
  · exact verified239
  · exact verified240
  · exact verified241
  · exact verified242
  · exact verified243
  · exact verified244
  · exact verified245
  · exact verified246
  · exact verified247
  · exact verified248
  · exact verified249
  · exact verified250
  · exact verified251
  · exact verified252
  · exact verified253
  · exact verified254
  · exact verified255
  · exact verified256
  · exact verified257
  · exact verified258
  · exact verified259
  · exact verified260
  · exact verified261
  · exact verified262
  · exact verified263
  · exact verified264
  · exact verified265
  · exact verified266
  · exact verified267
  · exact verified268
  · exact verified269
  · exact verified270
  · exact verified271
  · exact verified272
  · exact verified273
  · exact verified274
  · exact verified275
  · exact verified276
  · exact verified277
  · exact verified278
  · exact verified279
  · exact verified280
  · exact verified281
  · exact verified282
  · exact verified283
  · exact verified284
  · exact verified285
  · exact verified286
  · exact verified287
  · exact verified288
  · exact verified289
  · exact verified290
  · exact verified291
  · exact verified292
  · exact verified293
  · exact verified294
  · exact verified295
  · exact verified296
  · exact verified297
  · exact verified298
  · exact verified299
  · exact verified300
  · exact verified301
  · exact verified302
  · exact verified303
  · exact verified304
  · exact verified305
  · exact verified306
  · exact verified307
  · exact verified308
  · exact verified309
  · exact verified310
  · exact verified311
  · exact verified312
  · exact verified313
  · exact verified314
  · exact verified315
  · exact verified316
  · exact verified317
  · exact verified318
  · exact verified319
  · exact verified320
  · exact verified321
  · exact verified322
  · exact verified323
  · exact verified324
  · exact verified325
  · exact verified326
  · exact verified327
  · exact verified328
  · exact verified329
  · exact verified330
  · exact verified331
  · exact verified332
  · exact verified333
  · exact verified334
  · exact verified335
  · exact verified336
  · exact verified337
  · exact verified338
  · exact verified339
  · exact verified340
  · exact verified341
  · exact verified342
  · exact verified343
  · exact verified344
  · exact verified345
  · exact verified346
  · exact verified347
  · exact verified348
  · exact verified349
  · exact verified350
  · exact verified351
  · exact verified352
  · exact verified353
  · exact verified354
  · exact verified355
  · exact verified356
  · exact verified357
  · exact verified358
  · exact verified359
  · exact verified360
  · exact verified361
  · exact verified362
  · exact verified363
  · exact verified364
  · exact verified365
  · exact verified366
  · exact verified367
  · exact verified368
  · exact verified369
  · exact verified370
  · exact verified371
  · exact verified372
  · exact verified373
  · exact verified374
  · exact verified375
  · exact verified376
  · exact verified377
  · exact verified378
  · exact verified379
  · exact verified380
  · exact verified381
  · exact verified382
  · exact verified383
  · exact verified384
  · exact verified385
  · exact verified386
  · exact verified387
  · exact verified388
  · exact verified389
  · exact verified390
  · exact verified391
  · exact verified392
  · exact verified393
  · exact verified394
  · exact verified395
  · exact verified396
  · exact verified397
  · exact verified398
  · exact verified399
  · exact verified400
  · exact verified401
  · exact verified402
  · exact verified403
  · exact verified404
  · exact verified405
  · exact verified406
  · exact verified407
  · exact verified408
  · exact verified409
  · exact verified410
  · exact verified411
  · exact verified412
  · exact verified413
  · exact verified414
  · exact verified415
  · exact verified416
  · exact verified417
  · exact verified418
  · exact verified419
  · exact verified420
  · exact verified421
  · exact verified422
  · exact verified423
  · exact verified424
  · exact verified425
  · exact verified426
  · exact verified427
  · exact verified428
  · exact verified429
  · exact verified430
  · exact verified431
  · exact verified432
  · exact verified433
  · exact verified434
  · exact verified435
  · exact verified436
  · exact verified437
  · exact verified438
  · exact verified439
  · exact verified440
  · exact verified441
  · exact verified442
  · exact verified443

/-- Every nonempty square-free finite graph of minimum degree at least three on
at most sixteen vertices contains an eight-cycle. An explicit vertex supplies a seed. -/
theorem degree_three_small_order_has_eight_cycle {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card V ≤ 16)
    (noFour : ¬ cycleGraph 4 ⊑ G) : cycleGraph 8 ⊑ G := by
  by_contra noEight
  have order : (certificateDB 443).order = 1 := by decide +kernel
  have edges : (certificateDB 443).edges = [] := by decide +kernel
  have seed : Realizes G [a] a (certificateDB 443).order (certificateDB 443).edges := by
    rw [order, edges]
    exact ⟨rfl, by simp, fun _ h => False.elim (List.not_mem_nil h)⟩
  exact quotient_sound G minimum limit noFour noEight certificateDB 444 verifiedRows
    a 443 (by decide) [a] seed

end W243Singleton
