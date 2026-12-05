import SixMain
import AllDiameter
import FrequencyBudget

namespace Erdos132.SevenFrequency
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The six-site geometric obstruction also excludes any seven-site set
using at most two distances, independently of their multiplicities. -/
theorem seven_not_two_lengths (A : Finset Plane) (hn : A.card=7)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (htwo : Erdos132.SixGeometry.UsesTwo A a b) : False := by
  classical
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<A.card)
  let S := A.erase z
  have hs : S.card=6 := by rw [show S=A.erase z by rfl,card_erase_of_mem hz,hn]
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1<S.card)
  have reg : Erdos132.SixGeometry.RegularFive := by
    intro T c d ht hc hd _ hT x hx
    exact Erdos132.CycleOnSet.classifier_to_finset Erdos132.FiveColors.no_five_pattern
      Erdos132.FiveColors.cycle_of_five_light T c d ht hc hd hT x hx
  exact Erdos132.SixGeometry.no_six_almost_two reg hs hu hv huv ha hb hab
    (fun x hx y hy hxy _ _ => htwo x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)

/-- A seven-site counterexample has exactly three positive distances.
The unique rare length is the diameter, with at most five unordered pairs;
the other two lengths occur at least eight times each. -/
theorem seven_failure_spectrum (A : Finset Plane) (hn : A.card=7)
    (hr : (rareDistances A).card<2) :
    ∃ a b d : ℝ, 0<a ∧ a<b ∧ b<d ∧
      8≤pairMultiplicity A a ∧ 8≤pairMultiplicity A b ∧
      pairMultiplicity A d≤5 ∧
      ∀ x ∈ A, ∀ y ∈ A, x≠y →
        dist x y=a ∨ dist x y=b ∨ dist x y=d := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  have hpos (d : ℝ) (hd : d ∈ D) : 0<d := by
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hd
    exact dist_pos.mpr (mem_offDiag.mp h).2.2
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (by omega : 1<A.card)
  have hD : D.Nonempty := ⟨dist u v,mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,huv⟩,rfl⟩⟩
  let d := D.max' hD
  have hd : d ∈ D := max'_mem D hD
  have hdpos := hpos d hd
  have upper (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) : dist x y≤d := by
    by_cases h : x=y
    · simpa [h] using hdpos.le
    · exact le_max' D _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,h⟩,rfl⟩)
  have hdrare : d∈rareDistances A := mem_filter.mpr ⟨hd,
    Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A d hdpos upper)⟩
  have rare_eq : rareDistances A = {d} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hdrare)
    simpa using (by omega : (rareDistances A).card≤1)
  have cardUpper : D.card≤3 := by
    have h := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
    change D.card < (rareDistances A).card + A.card/2 at h
    omega
  let F := D.erase d
  have cardF : F.card≤2 := by
    change (D.erase d).card≤2
    rw [card_erase_of_mem hd]
    omega
  have twoF : 1<F.card := by
    by_contra! hc
    by_cases he : F.Nonempty
    · obtain ⟨c,hcF⟩ := he
      have hcD := (mem_erase.mp hcF).2
      have hcd := (mem_erase.mp hcF).1
      apply seven_not_two_lengths A hn c d (hpos c hcD) hdpos hcd
      intro x hx y hy hxy
      let t := dist x y
      have ht : t∈D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩
      by_cases htd : t=d
      · exact Or.inr htd
      · exact Or.inl (card_le_one.mp hc t (mem_erase.mpr ⟨htd,ht⟩) c hcF)
    · apply seven_not_two_lengths A hn d (d+1) hdpos (by linarith) (by linarith)
      intro x hx y hy hxy
      left
      by_contra h
      exact he ⟨dist x y,mem_erase.mpr ⟨h,
        mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩⟩⟩
  obtain ⟨c,hc,e,he,hce⟩ := one_lt_card.mp twoF
  have f_eq : F={c,e} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset hc (singleton_subset_iff.mpr he))
    simpa [hce] using cardF
  let a := min c e
  let b := max c e
  have hab : a<b := by
    rcases lt_or_gt_of_ne hce with h|h
    · simpa [a,b,min_eq_left h.le,max_eq_right h.le] using h
    · simpa [a,b,min_eq_right h.le,max_eq_left h.le] using h
  have haF : a∈F := by
    rcases le_total c e with h|h
    · simpa only [a,min_eq_left h] using hc
    · simpa only [a,min_eq_right h] using he
  have hbF : b∈F := by
    rcases le_total c e with h|h
    · simpa only [b,max_eq_right h] using he
    · simpa only [b,max_eq_left h] using hc
  have haD := (mem_erase.mp haF).2
  have hbD := (mem_erase.mp hbF).2
  have hbd : b<d := lt_of_le_of_ne (le_max' D _ hbD) (mem_erase.mp hbF).1
  have frequent (t : ℝ) (ht : t∈F) : 8≤pairMultiplicity A t := by
    by_contra! h
    have hR : t∈rareDistances A := mem_filter.mpr ⟨(mem_erase.mp ht).2,
      Erdos132.CollinearRare.realized_pos (mem_erase.mp ht).2,by omega⟩
    rw [rare_eq,mem_singleton] at hR
    exact (mem_erase.mp ht).1 hR
  have ha8 := frequent a haF
  have hb8 := frequent b hbF
  let E (t : ℝ) := A.offDiag.filter (fun p => dist p.1 p.2=t)
  have disj (s t : ℝ) (h : s≠t) : Disjoint (E s) (E t) := by
    exact disjoint_left.mpr (fun z h₁ h₂ => h ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2))
  have disjAB := disj a b hab.ne
  have disjAD := disj a d (hab.trans hbd).ne
  have disjBD := disj b d hbd.ne
  have hdisj : Disjoint (E a ∪ E b) (E d) := by
    exact disjoint_union_left.mpr ⟨disjAD,disjBD⟩
  have hsum : (E a).card+(E b).card+(E d).card≤42 := by
    have sub : E a ∪ E b ∪ E d ⊆ A.offDiag :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have h := card_le_card sub
    rw [card_union_of_disjoint hdisj,card_union_of_disjoint disjAB,offDiag_card,hn] at h
    norm_num at h
    exact h
  change 8≤(E a).card/2 at ha8
  change 8≤(E b).card/2 at hb8
  have hd5 : pairMultiplicity A d≤5 := by
    change (E d).card/2≤5
    omega
  refine ⟨a,b,d,hpos a haD,hab,hbd,ha8,hb8,hd5,?_⟩
  intro x hx y hy hxy
  let t := dist x y
  have ht : t∈D := mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,hxy⟩,rfl⟩
  by_cases h : t=d
  · exact Or.inr (Or.inr h)
  · have hF : t∈F := mem_erase.mpr ⟨h,ht⟩
    rw [f_eq] at hF
    simp only [mem_insert,mem_singleton] at hF
    rcases hF with hF|hF <;> rcases le_total c e with hle|hle
    · exact Or.inl (by simpa [a,min_eq_left hle] using hF)
    · exact Or.inr (Or.inl (by simpa [b,max_eq_left hle] using hF))
    · exact Or.inr (Or.inl (by simpa [b,max_eq_right hle] using hF))
    · exact Or.inl (by simpa [a,min_eq_right hle] using hF)

end Erdos132.SevenFrequency
#print axioms Erdos132.SevenFrequency.seven_not_two_lengths
#print axioms Erdos132.SevenFrequency.seven_failure_spectrum
