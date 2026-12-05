import FinitePaletteCensus
import SpectrumPacking

namespace Erdos132.PackedTriangle

open Erdos132.ThirteenCuts (colour)
open Erdos132.ExtensionCensus (octalDigit)

private theorem digitSuccessor (w j : ℕ) : octalDigit w (j+1) = octalDigit (w/8) j := by
  have shift : 3*(j+1) = 3+3*j := by omega
  unfold octalDigit
  rw [shift,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow w 3]

/-- Below 8^n the first n octal digits uniquely determine a natural number. -/
theorem ext_octalDigits : ∀ n u v : ℕ, u < 8^n → v < 8^n →
    (∀ t : Fin n, octalDigit u t.val = octalDigit v t.val) → u = v := by
  intro n
  induction n with
  | zero =>
    intro u v hu hv _
    simp only [pow_zero] at hu hv
    omega
  | succ n ih =>
    intro u v hu hv same
    rw [pow_succ] at hu hv
    have low := same 0
    change u%8 = v%8 at low
    have tail (j : Fin n) : octalDigit (u/8) j.val = octalDigit (v/8) j.val := by
      have h := same j.succ
      change octalDigit u (j.val+1) = octalDigit v (j.val+1) at h
      simpa only [digitSuccessor] using h
    have high := ih (u/8) (v/8) (by omega) (by omega) tail
    omega

/-- An inventory word can be identified by checking its 78 edge colours
against the constructed assignment. -/
theorem ext_colours {u v : ℕ} (hu : u < 8^78) (hv : v < 8^78)
    (same : ∀ e : Edge, colour u e.val.1 e.val.2 = colour v e.val.1 e.val.2) : u = v := by
  apply ext_octalDigits 78 u v hu hv
  intro t
  have h := same (edgeAt t)
  change octalDigit u (slotOf (edgeAt t)).val = octalDigit v (slotOf (edgeAt t)).val at h
  rwa [slotOf_edgeAt] at h

theorem packLabels_eq_of_colours {k : ℕ} (bound : k ≤ 8) (label : Edge → Fin k)
    {w : ℕ} (hw : w < 8^78)
    (same : ∀ e : Edge, colour w e.val.1 e.val.2 = (label e).val) :
    packLabels bound label = w :=
  ext_colours (packLabels_bound bound label) hw
    (fun e => (colour_packLabels bound label e).trans (same e).symm)


end Erdos132.PackedTriangle

namespace Erdos132.ExtensionCensus

open Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- If the numbering includes all realized distances, the frequency count is
exact. Extra unused palette entries contribute zero. -/
theorem frequency_exact {A : Finset Plane} {n k word : ℕ} (data : Encoding A n k word)
    (covers : ∀ r ∈ A.offDiag.image (fun p => dist p.1 p.2), ∃ i < k, data.length i = r) :
    rareCount n k word = (rareDistances A).card := by
  classical
  apply Nat.le_antisymm (frequency_transport data)
  let ids := (List.range k).filter fun i => decide
    (0 < occurrences i (n*(n-1)/2) word ∧ occurrences i (n*(n-1)/2) word ≤ n)
  have nodup : ids.Nodup := List.nodup_range.filter _
  have included : rareDistances A ⊆ ids.toFinset.map data.length := by
    intro r hr
    obtain ⟨realized,count⟩ := mem_filter.mp hr
    obtain ⟨i,ik,rfl⟩ := covers r realized
    change 0 < (A.offDiag.filter (fun p => dist p.1 p.2 = data.length i)).card / 2 ∧
      (A.offDiag.filter (fun p => dist p.1 p.2 = data.length i)).card / 2 ≤ A.card at count
    rw [data.counts i ik,data.size] at count
    apply mem_map.mpr
    refine ⟨i,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr ik,?_⟩),rfl⟩
    apply decide_eq_true
    omega
  have bound := card_le_card included
  rw [card_map,List.toFinset_card_of_nodup nodup] at bound
  exact bound

end Erdos132.ExtensionCensus

namespace Erdos132.SpectrumPacking

open Finset
open Erdos132.ExtensionCensus (Plane rareCount)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- The octal word packed from an unlabelled set recovers its exact number
of rare distances. This includes the zero contribution from unused labels
when the count is computed uniformly over seven labels. -/
theorem Presentation.exact_count {A : Finset Plane} (p : Presentation A)
    {k : ℕ} (covers : p.count ≤ k) : rareCount 13 k p.word = (rareDistances A).card := by
  classical
  obtain ⟨full,agree⟩ := Erdos132.ExtensionCensus.extend_finite_lengths p.length
  have metric (i j : Erdos132.ThirteenCuts.Vertex) (lt : i < j) :
      dist (p.site i) (p.site j) = full (Erdos132.ThirteenCuts.colour p.word i j) := by
    obtain ⟨c,tag,eq⟩ := p.measurements i j lt
    rw [tag,agree,eq]
  let enc := Erdos132.ExtensionCensus.ofRealization p.word k p.site full metric
  have covers' (r : ℝ) (hr : r ∈ (univ.map p.site).offDiag.image (fun e => dist e.1 e.2)) :
      ∃ i < k, enc.length i = r := by
    rw [p.site_range,←p.length_range] at hr
    obtain ⟨c,_,rfl⟩ := mem_map.mp hr
    exact ⟨c.val,c.isLt.trans_le covers,agree c⟩
  have exact_frequency := Erdos132.ExtensionCensus.frequency_exact enc covers'
  simpa only [p.site_range] using exact_frequency

theorem Presentation.seven_count {A : Finset Plane} (p : Presentation A) :
    rareCount 13 7 p.word = (rareDistances A).card := p.exact_count p.count_le

end Erdos132.SpectrumPacking

#print axioms Erdos132.ExtensionCensus.frequency_exact
#print axioms Erdos132.SpectrumPacking.Presentation.exact_count
#print axioms Erdos132.SpectrumPacking.Presentation.seven_count
#print axioms Erdos132.PackedTriangle.ext_octalDigits
#print axioms Erdos132.PackedTriangle.ext_colours
#print axioms Erdos132.PackedTriangle.packLabels_eq_of_colours
