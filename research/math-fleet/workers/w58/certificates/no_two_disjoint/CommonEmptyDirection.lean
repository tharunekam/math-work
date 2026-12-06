import CoordinateFour
import SharpFaceLocalization

/-! Common moving direction for the empty squares of an actual cube
graph of arbitrary finite dimension at empty incidence at most two. -/

namespace MathFleet.W58.CommonEmptyDirection

open FaceLocalization CoordinateFaceGraph CoordinatePrisms

def quad {I : Type*} (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ I where
  toFun := ![a,b,c,d]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

/-- An intersecting pair of actual empty squares with disjoint sets of
moving coordinates would contradict the four-cube classification in
their common coordinate span. -/
theorem zero_gap_impossible {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph (Vertex I)) (ha : AllowedSquares H)
    (hc : ∀ x, (incident (family H) x).card ≤ 2)
    (f g : Face I) (hf : f ∈ family H) (hg : g ∈ family H)
    (hs : Separate f g) (hz : gap f g = ∅) : False := by
  classical
  obtain ⟨a,b,hab,hF⟩ := Finset.card_eq_two.mp ((mem_family H f).mp hf).1
  obtain ⟨c,d,hcd,hG⟩ := Finset.card_eq_two.mp ((mem_family H g).mp hg).1
  have dis (i j : I) (hi : i ∈ ({a,b} : Finset I)) (hj : j ∈ ({c,d} : Finset I)) : i ≠ j := by
    intro he
    subst j
    have hfi : f i = none := (Finset.mem_filter.mp (hF.symm ▸ hi)).2
    have hgi : g i = none := (Finset.mem_filter.mp (hG.symm ▸ hj)).2
    exact hs i hfi hgi
  let p : Frame (Fin 4) I := ⟨quad a b c d hab (dis a c (by simp) (by simp))
    (dis a d (by simp) (by simp)) (dis b c (by simp) (by simp)) (dis b d (by simp) (by simp)) hcd,
    fun i => (f i).getD false⟩
  have h0 : p.axis 0 = a := rfl
  have h1 : p.axis 1 = b := rfl
  have h2 : p.axis 2 = c := rfl
  have h3 : p.axis 3 = d := rfl
  have outside (i : I) (ho : ¬ ∃ j, p.axis j = i) :
      f i ≠ none ∧ g i ≠ none ∧ f i = g i := by
    have hfi : f i ≠ none := by
      intro h
      have hm : i ∈ moving f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [hF, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | he
      · exact ho ⟨0,h0.trans he.symm⟩
      · exact ho ⟨1,h1.trans he.symm⟩
    have hgi : g i ≠ none := by
      intro h
      have hm : i ∈ moving g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [hG, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | he
      · exact ho ⟨2,h2.trans he.symm⟩
      · exact ho ⟨3,h3.trans he.symm⟩
    refine ⟨hfi,hgi,?_⟩
    by_contra he
    have hgap := (in_gap f g i).mpr ⟨hfi,hgi,he⟩
    simpa only [hz,Finset.notMem_empty] using hgap
  have base (i : I) (hi : ¬ ∃ j, p.axis j = i) : f i = some (p.origin i) := by
    have hn := (outside i hi).1
    change f i = some ((f i).getD false)
    cases e : f i <;> simp_all
  have rf := cell_recover p f base
  have rg := cell_recover p g (fun i hi => ((outside i hi).2.2).symm.trans (base i hi))
  have pf := (p.family_iff H (f ∘ p.axis)).mpr (rf.symm ▸ hf)
  have pg := (p.family_iff H (g ∘ p.axis)).mpr (rg.symm ▸ hg)
  obtain ⟨j,hj⟩ := CoordinateFour.common_axis (p.graph H) (p.allowed H ha)
    (fun x => (p.incidence_le H x).trans (hc _))
  exact hs (p.axis j) (hj _ pf) (hj _ pg)

/-- A cube graph whose square sizes are zero, one or three, with at most
two empty squares through each vertex, has a common moving direction
whenever it has an empty square. -/
theorem common_axis {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph (Vertex I)) (ha : AllowedSquares H)
    (hc : ∀ x, (incident (family H) x).card ≤ 2) (hne : (family H).Nonempty) :
    ∃ i, ∀ f ∈ family H, f i = none := by
  obtain ⟨i,hi⟩ := SharpFaceLocalization.common_of_zero_gap_exclusion (family H) hne
    (actual_partners H ha) hc (fun f hf => ((mem_family H f).mp hf).1)
    (fun f hf g hg hs hz => zero_gap_impossible H ha hc f g hf hg hs hz)
  exact ⟨i,fun f hf => (Finset.mem_filter.mp (hi f hf)).2⟩

#print axioms zero_gap_impossible
#print axioms common_axis

end MathFleet.W58.CommonEmptyDirection
