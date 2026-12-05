import Transition
import Capacity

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
