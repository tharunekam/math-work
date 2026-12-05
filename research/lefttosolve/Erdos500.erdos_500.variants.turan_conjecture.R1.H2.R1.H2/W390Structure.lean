import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Tactic

/-!
# Compatible colorings of a triple system

A lower family forces present triples. An upper family contains every permitted
present triple. The criterion below characterizes when all colorings of those
triples avoid the tetrahedron and the four-vertex configuration with one edge.
-/

namespace W390Structure

variable {V : Type*} [DecidableEq V]

def Clean (G : Finset (Finset V)) : Prop :=
  ¬ G.ContainsCompleteHypergraph 3 4 ∧
    ∀ S : Finset V, S.card = 4 → (G.hypergraphInduce S).card ≠ 1

def SafePalette (L U : Finset (Finset V)) : Prop :=
  ¬ U.ContainsCompleteHypergraph 3 4 ∧
    ∀ S : Finset V, S.card = 4 →
      U.hypergraphInduce S = ∅ ∨ 2 ≤ (L.hypergraphInduce S).card

private theorem induce_mono {A B : Finset (Finset V)} (h : A ⊆ B) (S : Finset V) :
    A.hypergraphInduce S ⊆ B.hypergraphInduce S := by
  intro e he
  obtain ⟨ha, hs⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h ha, hs⟩

/-- Checking the two endpoint families suffices to certify every allowed choice. -/
theorem clean_of_safePalette {L U G : Finset (Finset V)} (hp : SafePalette L U)
    (hl : L ⊆ G) (hu : G ⊆ U) : Clean G := by
  obtain ⟨hfour, hlower⟩ := hp
  constructor
  · rintro ⟨S, hs, hall⟩
    exact hfour ⟨S, hs, fun e he => hu (hall he)⟩
  · intro S hs
    rcases hlower S hs with hempty | htwo
    · have hcard := Finset.card_le_card (induce_mono hu S)
      rw [hempty, Finset.card_empty] at hcard
      omega
    · have hcard := Finset.card_le_card (induce_mono hl S)
      omega

/-- The endpoint test is necessary as well. If the lower family has no edge on
a four-set, adding just one available edge gives a witness against safety. -/
theorem safePalette_iff {L U : Finset (Finset V)} (hlu : L ⊆ U) :
    SafePalette L U ↔ ∀ G : Finset (Finset V), L ⊆ G → G ⊆ U → Clean G := by
  constructor
  · intro hp G hl hu
    exact clean_of_safePalette hp hl hu
  · intro h
    refine ⟨(h U hlu (fun _ he => he)).1, ?_⟩
    intro S hs
    by_cases hempty : U.hypergraphInduce S = ∅
    · exact Or.inl hempty
    right
    by_contra hsmall
    have hne := (h L (fun _ he => he) hlu).2 S hs
    have hzero : L.hypergraphInduce S = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨heu, hes⟩ := Finset.mem_filter.mp he
    have hupper : insert e L ⊆ U := by
      intro f hf
      rcases Finset.mem_insert.mp hf with hfe | hfl
      · subst f
        exact heu
      · exact hlu hfl
    have hbad := (h (insert e L) (Finset.subset_insert e L) hupper).2 S hs
    have hone : (insert e L).hypergraphInduce S = {e} := by
      ext f
      constructor
      · intro hf
        obtain ⟨hin, hfs⟩ := Finset.mem_filter.mp hf
        rcases Finset.mem_insert.mp hin with hfe | hfl
        · exact Finset.mem_singleton.mpr hfe
        · have hfalse : f ∈ L.hypergraphInduce S := Finset.mem_filter.mpr ⟨hfl, hfs⟩
          rw [hzero] at hfalse
          simp at hfalse
      · intro hf
        have hfe := Finset.mem_singleton.mp hf
        subst f
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self e L, hes⟩
    exact hbad (by rw [hone, Finset.card_singleton])

/-- Keep the original edge decision whenever the palette permits it. -/
def clip (H L U : Finset (Finset V)) : Finset (Finset V) := (H ∩ U) ∪ L

theorem clip_compatible (H : Finset (Finset V)) {L U : Finset (Finset V)} (hlu : L ⊆ U) :
    L ⊆ clip H L U ∧ clip H L U ⊆ U := by
  constructor
  · intro e he
    exact Finset.mem_union_right _ he
  · intro e he
    rcases Finset.mem_union.mp he with hh | hl
    · exact (Finset.mem_inter.mp hh).2
    · exact hlu hl

/-- The distance to the clipped coloring counts exactly the forced edits. -/
theorem clip_edit_count (H : Finset (Finset V)) {L U : Finset (Finset V)} (hlu : L ⊆ U) :
    (H \ clip H L U).card + (clip H L U \ H).card = (H \ U).card + (L \ H).card := by
  have hremove : H \ clip H L U = H \ U := by
    ext e
    have himp : e ∈ L → e ∈ U := fun he => hlu he
    simp only [clip, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hadd : clip H L U \ H = L \ H := by
    ext e
    simp only [clip, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  rw [hremove, hadd]

/-- Every compatible coloring must make each of the forced edits. -/
theorem forced_edits_le (H : Finset (Finset V)) {L U G : Finset (Finset V)}
    (hl : L ⊆ G) (hu : G ⊆ U) :
    (H \ U).card + (L \ H).card ≤ (H \ G).card + (G \ H).card := by
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro e he
    obtain ⟨hh, hnu⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨hh, fun hg => hnu (hu hg)⟩
  · apply Finset.card_le_card
    intro e he
    obtain ⟨heL, heH⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨hl heL, heH⟩

/-- A safe palette produces a uniform admissible repair with exact cost. -/
theorem repair_of_safePalette [Fintype V] (H : Finset (Finset V))
    {L U : Finset (Finset V)} (hlu : L ⊆ U) (htriple : U ⊆ Finset.univ.powersetCard 3)
    (hsafe : SafePalette L U) :
    ∃ G : Finset (Finset V), G ⊆ Finset.univ.powersetCard 3 ∧ Clean G ∧
      (H \ G).card + (G \ H).card = (H \ U).card + (L \ H).card := by
  obtain ⟨hl, hu⟩ := clip_compatible H hlu
  exact ⟨clip H L U, fun _ he => htriple (hu he), clean_of_safePalette hsafe hl hu,
    clip_edit_count H hlu⟩

end W390Structure
