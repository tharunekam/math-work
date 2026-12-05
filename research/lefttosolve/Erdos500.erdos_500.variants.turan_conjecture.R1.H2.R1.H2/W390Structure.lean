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

section FreeTriples

variable [Fintype V]

private theorem induced_card_le_three {U : Finset (Finset V)}
    (hunif : U ⊆ Finset.univ.powersetCard 3) (htet : ¬ U.ContainsCompleteHypergraph 3 4)
    (S : Finset V) (hs : S.card = 4) : (U.hypergraphInduce S).card ≤ 3 := by
  have hsub : U.hypergraphInduce S ⊆ S.powersetCard 3 := by
    intro e he
    obtain ⟨heu, hes⟩ := Finset.mem_filter.mp he
    exact Finset.mem_powersetCard.mpr ⟨hes, (Finset.mem_powersetCard.mp (hunif heu)).2⟩
  have hcard : (S.powersetCard 3).card = 4 := by
    simpa only [Finset.card_powersetCard, hs] using (show (4 : ℕ).choose 3 = 4 by decide)
  by_contra h
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  apply htet
  refine ⟨S, hs, ?_⟩
  intro e he
  rw [← heq] at he
  exact (Finset.mem_filter.mp he).1

/-- At most one triple on any four vertices can be varied independently. -/
theorem optional_induced_card_le_one {L U : Finset (Finset V)} (hlu : L ⊆ U)
    (hunif : U ⊆ Finset.univ.powersetCard 3) (hp : SafePalette L U)
    (S : Finset V) (hs : S.card = 4) : ((U \ L).hypergraphInduce S).card ≤ 1 := by
  have heq : (U \ L).hypergraphInduce S = U.hypergraphInduce S \ L.hypergraphInduce S := by
    ext e
    simp only [Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [heq]
  have hadd := Finset.card_sdiff_add_card_eq_card (induce_mono hlu S)
  have hu := induced_card_le_three hunif hp.1 S hs
  rcases hp.2 S hs with hzero | htwo
  · rw [hzero, Finset.card_empty] at hadd
    omega
  · omega

/-- Two optional triples cannot share a pair. -/
theorem optional_pairs_disjoint {L U : Finset (Finset V)} (hlu : L ⊆ U)
    (hunif : U ⊆ Finset.univ.powersetCard 3) (hp : SafePalette L U) :
    ((U \ L : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      (fun e => e.powersetCard 2) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro p hpa hpb
  obtain ⟨hpa, hp2⟩ := Finset.mem_powersetCard.mp hpa
  obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hpb
  have ha3 := (Finset.mem_powersetCard.mp (hunif (Finset.mem_sdiff.mp ha).1)).2
  have hb3 := (Finset.mem_powersetCard.mp (hunif (Finset.mem_sdiff.mp hb).1)).2
  have hpab : p ⊆ a ∩ b := fun x hx => Finset.mem_inter.mpr ⟨hpa hx, hpb hx⟩
  have hle := Finset.card_le_card hpab
  have hsum := Finset.card_union_add_card_inter a b
  have hab4 : (a ∪ b).card = 4 := by
    by_contra h
    have hsmall : (a ∪ b).card ≤ 3 := by omega
    have hleft := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : a ⊆ a ∪ b)
      (by omega)
    have hright := Finset.eq_of_subset_of_card_le (Finset.subset_union_right : b ⊆ a ∪ b)
      (by omega)
    exact hab (hleft.trans hright.symm)
  have hw := optional_induced_card_le_one hlu hunif hp (a ∪ b) hab4
  have htwo : ({a, b} : Finset (Finset V)) ⊆ (U \ L).hypergraphInduce (a ∪ b) := by
    intro e he
    rcases Finset.mem_insert.mp he with hea | heb
    · subst e
      exact Finset.mem_filter.mpr ⟨ha, Finset.subset_union_left⟩
    · have heb' := Finset.mem_singleton.mp heb
      subst e
      exact Finset.mem_filter.mpr ⟨hb, Finset.subset_union_right⟩
  have hcard := Finset.card_le_card htwo
  have hpair : ({a,b} : Finset (Finset V)).card = 2 := by simp [hab]
  omega

/-- A safe palette has at most one optional decision per three distinct pairs. -/
theorem optional_card_bound {L U : Finset (Finset V)} (hlu : L ⊆ U)
    (hunif : U ⊆ Finset.univ.powersetCard 3) (hp : SafePalette L U) :
    3 * (U \ L).card ≤ (Fintype.card V).choose 2 := by
  have hd := optional_pairs_disjoint hlu hunif hp
  have hsub : (U \ L).biUnion (fun e => e.powersetCard 2) ⊆ Finset.univ.powersetCard 2 := by
    intro p h
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
  calc
    3 * (U \ L).card = ∑ _e ∈ U \ L, 3 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ U \ L, (e.powersetCard 2).card := by
      apply Finset.sum_congr rfl
      intro e he
      have hc := (Finset.mem_powersetCard.mp (hunif (Finset.mem_sdiff.mp he).1)).2
      simpa only [Finset.card_powersetCard, hc] using (show 3 = (3 : ℕ).choose 2 by decide)
    _ = ((U \ L).biUnion (fun e => e.powersetCard 2)).card := (Finset.card_biUnion hd).symm
    _ ≤ (Finset.univ.powersetCard 2 : Finset (Finset V)).card := Finset.card_le_card hsub
    _ = (Fintype.card V).choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ]

end FreeTriples

section Links

variable [Fintype V]

/-- Pairs extending to a triple with the distinguished vertex. -/
def link (H : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  (Finset.univ.powersetCard 2).filter (fun p => v ∉ p ∧ insert v p ∈ H)

private theorem induce_insert_of_missing
    {H : Finset (Finset V)} (hH : H ⊆ Finset.univ.powersetCard 3)
    {v : V} {T : Finset V} (hT : T.card = 3) (hmissing : T ∉ H) :
    H.hypergraphInduce (insert v T) =
      ((link H v).hypergraphInduce T).image (fun p => insert v p) := by
  ext e
  constructor
  · intro he
    obtain ⟨heH, her⟩ := Finset.mem_filter.mp he
    have he3 := (Finset.mem_powersetCard.mp (hH heH)).2
    have hve : v ∈ e := by
      by_contra hnv
      have hes : e ⊆ T := by
        intro x hx
        rcases Finset.mem_insert.mp (her hx) with h | h
        · subst x
          exact (hnv hx).elim
        · exact h
      have heq := Finset.eq_of_subset_of_card_le hes (by omega)
      exact hmissing (heq ▸ heH)
    have hes : e.erase v ⊆ T := by
      intro x hx
      obtain ⟨hneq, hxe⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (her hxe)).resolve_left hneq
    have hp2 : (e.erase v).card = 2 := by rw [Finset.card_erase_of_mem hve, he3]
    have hlink : e.erase v ∈ link H v := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hp2⟩, ?_⟩
      exact ⟨Finset.notMem_erase _ _, by simpa only [Finset.insert_erase hve] using heH⟩
    exact Finset.mem_image.mpr ⟨e.erase v, Finset.mem_filter.mpr ⟨hlink, hes⟩,
      Finset.insert_erase hve⟩
  · intro he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl, hpt⟩ := Finset.mem_filter.mp hp
    have hin := (Finset.mem_filter.mp hl).2.2
    exact Finset.mem_filter.mpr ⟨hin, Finset.insert_subset_insert v hpt⟩

/-- When the triple opposite the distinguished vertex is absent, all induced
edges of the resulting four-set correspond to link edges on that triple. -/
theorem card_induce_insert_of_missing
    {H : Finset (Finset V)} (hH : H ⊆ Finset.univ.powersetCard 3)
    {v : V} {T : Finset V} (hT : T.card = 3) (hv : v ∉ T) (hmissing : T ∉ H) :
    (H.hypergraphInduce (insert v T)).card = ((link H v).hypergraphInduce T).card := by
  rw [induce_insert_of_missing hH hT hmissing]
  apply Finset.card_image_iff.mpr
  intro p hp q hq heq
  have hnp : v ∉ p := fun h => hv ((Finset.mem_filter.mp hp).2 h)
  have hnq : v ∉ q := fun h => hv ((Finset.mem_filter.mp hq).2 h)
  have h := congrArg (fun z : Finset V => z.erase v) heq
  simpa only [Finset.erase_insert hnp, Finset.erase_insert hnq] using h

/-- A graph on four vertices is an induced matching of two pairs exactly when
each of its three-vertex subsets contains one edge. We use the latter condition. -/
def MatchingLinkOn (H : Finset (Finset V)) (v : V) (S : Finset V) : Prop :=
  ∀ T ∈ S.powersetCard 3, ((link H v).hypergraphInduce T).card = 1

/-- Any induced matching in a link of a tetrahedron-free triple system points
to a specific one-edge four-set through the distinguished vertex. -/
theorem singleton_of_matchingLink
    {H : Finset (Finset V)} (hH : H ⊆ Finset.univ.powersetCard 3)
    (htet : ¬ H.ContainsCompleteHypergraph 3 4) {v : V} {S : Finset V}
    (hS : S.card = 4) (hv : v ∉ S) (hm : MatchingLinkOn H v S) :
    ∃ T ∈ S.powersetCard 3, T ∉ H ∧ (insert v T).card = 4 ∧
      (H.hypergraphInduce (insert v T)).card = 1 := by
  have hmiss : ¬ S.powersetCard 3 ⊆ H := fun h => htet ⟨S, hS, h⟩
  obtain ⟨T, hTS, hTH⟩ := Finset.not_subset.mp hmiss
  obtain ⟨hsub, hthree⟩ := Finset.mem_powersetCard.mp hTS
  have hvT : v ∉ T := fun h => hv (hsub h)
  refine ⟨T, hTS, hTH, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hvT, hthree]
  · exact (card_induce_insert_of_missing hH hthree hvT hTH).trans (hm T hTS)

/-- Every link in a clean triple system avoids an induced pair of disjoint edges. -/
theorem clean_links_avoid_matching
    {H : Finset (Finset V)} (hH : H ⊆ Finset.univ.powersetCard 3)
    (hclean : Clean H) {v : V} {S : Finset V} (hS : S.card = 4) (hv : v ∉ S) :
    ¬ MatchingLinkOn H v S := by
  intro hm
  obtain ⟨T, _, _, hcard, heq⟩ := singleton_of_matchingLink hH hclean.1 hS hv hm
  exact hclean.2 (insert v T) hcard heq

end Links

end W390Structure
