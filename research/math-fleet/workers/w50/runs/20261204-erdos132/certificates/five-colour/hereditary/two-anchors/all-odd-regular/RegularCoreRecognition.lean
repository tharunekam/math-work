import PinnedIncidences
import RegularRingCoordinates
import ConcyclicChordProduct

namespace Erdos132.RegularCoreRecognition
open Finset ComplexConjugate
open Erdos132.CircleIncidence (Plane)
open Erdos132.PinnedIncidences (deg neighbors)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.RegularRingCoordinates (chart rootValue site polygon)
open scoped Classical

noncomputable def relative (o x : Plane) : ℂ := chart.symm x-chart.symm o

private theorem relative_inj (o : Plane) : Function.Injective (relative o) := by
  intro x y h
  apply chart.symm.injective
  change chart.symm x-chart.symm o=chart.symm y-chart.symm o at h
  linear_combination h

private theorem relative_norm (o x : Plane) : ‖relative o x‖=dist o x := by
  rw [relative,←dist_eq_norm,chart.symm.dist_map,dist_comm]

private theorem relative_chord (o x y : Plane) : ‖relative o x-relative o y‖=dist x y := by
  have h : relative o x-relative o y=chart.symm x-chart.symm y := by dsimp [relative];ring
  rw [h,←dist_eq_norm,chart.symm.dist_map]

/-- Taking the product of the m two-point chord fibers at x gives the
same (2m+1)-st power for each site, without choosing a circular ordering. -/
theorem site_power {B : Finset Plane} {o : Plane} {r : ℝ}
    (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (rows : ∀u∈B,∀d∈spectrum B,deg B u d=2) {x : Plane} (hx : x∈B) :
    (relative o x)^B.card=∏y∈B,relative o y := by
  classical
  have norm_value (z : Plane) (hz : z∈B) : ‖relative o z‖=r := (relative_norm o z).trans (circle z hz)
  have nonzero : relative o x≠0 := by
    intro zero
    have t:=norm_value x hx
    rw [zero,norm_zero] at t
    linarith
  have partition (d : ℝ) (hd : d∈spectrum B) :
      (∏y∈(B.erase x).filter (fun z => dist x z=d),relative o y)=(relative o x)^2 := by
    let F := (B.erase x).filter (fun z => dist x z=d)
    have cardF : F.card=2 := rows x hx d hd
    obtain ⟨u,v,different,pair⟩ := card_eq_two.mp cardF
    have uF : u∈F := by rw [pair];simp
    have vF : v∈F := by rw [pair];simp
    obtain ⟨eu,ru⟩ := mem_filter.mp uF
    obtain ⟨ev,rv⟩ := mem_filter.mp vF
    change (∏y∈F,relative o y)=_
    rw [pair,prod_pair different]
    apply chord_pair nonzero ((relative_inj o).ne different)
    · exact (norm_value u (mem_erase.mp eu).2).trans (norm_value x hx).symm
    · exact (norm_value v (mem_erase.mp ev).2).trans (norm_value x hx).symm
    · rw [relative_chord,relative_chord,ru,rv]
  have contains (y : Plane) (hy : y∈B.erase x) : dist x y∈spectrum B :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm⟩,rfl⟩
  have collect := prod_fiberwise_of_maps_to contains (relative o)
  have product : (∏y∈B.erase x,relative o y)=((relative o x)^2)^(spectrum B).card := by
    calc
      _ = ∏d∈spectrum B, ∏y∈(B.erase x).filter (fun z => dist x z=d),relative o y := collect.symm
      _ = ∏_d∈spectrum B,(relative o x)^2 := prod_congr rfl partition
      _ = _ := prod_const _
  have total := PinnedIncidences.row B hx
  have row : (∑d∈spectrum B,deg B x d)=∑_d∈spectrum B,(2:ℕ) :=
    sum_congr rfl (fun d hd => rows x hx d hd)
  rw [row] at total
  simp only [sum_const,nsmul_eq_mul] at total
  have nonempty := card_pos.mpr ⟨x,hx⟩
  have card : B.card=2*(spectrum B).card+1 := by omega
  calc
    (relative o x)^B.card = ((relative o x)^2)^(spectrum B).card * relative o x := by
      rw [card,pow_succ,pow_mul]
    _ = (∏y∈B.erase x,relative o y)*relative o x := by rw [product]
    _ = _ := prod_erase_mul B (relative o) hx

/-- Finite equal two-neighbor profiles on a circle characterize its full
regular polygon, including the exact point set up to its scale and phase. -/
theorem regular {n : ℕ} [NeZero n] {B : Finset Plane} {o : Plane} {r : ℝ}
    (size : B.card=n) (positive : 0<r) (circle : ∀y∈B,dist o y=r)
    (rows : ∀x∈B,∀d∈spectrum B,deg B x d=2) :
    ∃ a : ℂ, ∃ ha : a≠0, B=polygon n (chart.symm o) a ha := by
  classical
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<B.card by rw [size];exact NeZero.pos n)
  let a := relative o v
  have nonzero (x : Plane) (hx : x∈B) : relative o x≠0 := by
    intro zero
    have t := (relative_norm o x).trans (circle x hx)
    rw [zero,norm_zero] at t
    linarith
  have ha : a≠0 := nonzero v hv
  refine ⟨a,ha,?_⟩
  apply eq_of_subset_of_card_le _ (le_of_eq ((RegularRingCoordinates.polygon_card n _ a ha).trans size.symm))
  intro x hx
  let q : ℂˣ := Units.mk0 (relative o x/a) (div_ne_zero (nonzero x hx) ha)
  have uniform := (site_power positive circle rows hx).trans (site_power positive circle rows hv).symm
  rw [size] at uniform
  have isroot : q∈rootsOfUnity n ℂ := by
    apply (mem_rootsOfUnity' n q).mpr
    change (relative o x/a)^n=1
    rw [div_pow,uniform,div_self (pow_ne_zero n ha)]
  let u : rootsOfUnity n ℂ := ⟨q,isroot⟩
  apply mem_map.mpr
  refine ⟨u,mem_univ _,?_⟩
  change chart (chart.symm o+a*(relative o x/a))=x
  have cancel : a*(relative o x/a)=relative o x := by field_simp [ha] <;> ring
  have translate : chart.symm o+relative o x=chart.symm x := by dsimp [relative];ring
  rw [cancel,translate,chart.apply_symm_apply]

end Erdos132.RegularCoreRecognition
#print axioms Erdos132.RegularCoreRecognition.site_power
#print axioms Erdos132.RegularCoreRecognition.regular
