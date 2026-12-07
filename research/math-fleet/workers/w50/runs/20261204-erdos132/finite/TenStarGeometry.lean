import TenSpokeMeasurement

namespace Erdos132.TenPhysicalProfile
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.ElevenAxialCharts (Hue)
open Erdos132.ElevenTemplateBudget
open Erdos132.TwelveTriangular (lengths RegularRows)
open Erdos132.TenStarCounts (row insert_row insert_count erase_count)
open OMA.S_erdos_132 (pairMultiplicity)
noncomputable section
open scoped Classical

private theorem relabel_equal_sets {S T : Finset ℝ} (eq : S=T) (d : Hue ≃ S) :
    ∃ e : Hue ≃ T, ∀ h, (e h).val=(d h).val := by
  subst T
  exact ⟨d,fun _ => rfl⟩

/-- When every deletion retains the five distances and has a nontriangular
ten-site profile, every vertex has two neighbours at each actual distance. -/
theorem regular_of_profiles {A : Finset Plane} {z : Plane} (hz : z∈A)
    (kept : ∀ x∈A, lengths (A.erase x)=lengths A)
    (profile : ∀ x∈A, HasProfile (A.erase x)) : RegularRows A := by
  classical
  let B := A.erase z
  have zB : z∉B := by simp [B]
  have rebuild : insert z B=A := insert_erase hz
  have same : lengths B=lengths A := kept z hz
  have sub : B⊆A := erase_subset z A
  obtain ⟨m,hm,p,d,base,rows⟩ := profile z hz
  let sites := List.ofFn (fun i => (p i).val)
  obtain ⟨nd,listed⟩ := enumerate_ten p
  have membership (x : Plane) : x∈sites ↔ x∈B := by
    rw [←listed,List.mem_toFinset]
  let colour (x : Plane) : Hue := if h : dist z x∈lengths B then d.symm ⟨_,h⟩ else 0
  have edge (x : Plane) (hx : x∈B) (h : Hue) : colour x=h ↔ dist z x=(d h).val := by
    have realised : dist z x∈lengths B := by
      rw [same]
      exact mem_image.mpr ⟨(z,x),mem_offDiag.mpr ⟨hz,sub hx,(mem_erase.mp hx).1.symm⟩,rfl⟩
    have val : (d (colour x)).val=dist z x := by simp [colour,realised]
    exact ⟨fun eq => eq ▸ val.symm,fun eq => d.injective (Subtype.ext (val.trans eq))⟩
  have positive (h : Hue) : 0<(d h).val := by
    obtain ⟨⟨a,b⟩,he,eq⟩ := mem_image.mp (d h).property
    exact eq ▸ dist_pos.mpr (mem_offDiag.mp he).2.2
  let old (x : Plane) (h : Hue) := row B x (d h).val
  let oldRow (x : Plane) := counts (old x)
  let xs := spokeAssignment sites oldRow colour
  have assigned_eqn : assigned xs=counts (fun h => row B z (d h).val) :=
    measure_assignment nd listed z _ oldRow colour edge
  have full : add m.base (assigned xs)=counts (fun h => pairMultiplicity A (d h).val) := by
    rw [base,assigned_eqn,add_counts]
    apply congrArg counts
    funext h
    have eq := insert_count B zB (d h).val
    rw [rebuild] at eq
    exact eq.symm
  have actualRow (x : Plane) (hx : x∈B) (h : Hue) :
      row A x (d h).val=old x h+(if colour x=h then 1 else 0) := by
    have eq := insert_row B zB x (d h).val
    rw [rebuild,dist_comm x z,←edge x hx h] at eq
    exact eq
  have actualCard (x : Plane) (hx : x∈B) :
      deleted (add m.base (assigned xs)) (oldRow x) (colour x).val =
        counts (fun h => pairMultiplicity (A.erase x) (d h).val) := by
    rw [full]
    change deleted _ (counts (old x)) _=_
    rw [delete_counts]
    apply congrArg counts
    funext h
    have eq := erase_count A (sub hx) (positive h)
    rw [actualRow x hx h] at eq
    omega
  have ten : xs.length=10 := by simp [xs,spokeAssignment,sites]
  have oldRows : m.rows=xs.map Prod.fst := by
    rw [rows]
    simp [xs,spokeAssignment,sites,oldRow,old,row,List.map_map,List.map_ofFn,Function.comp_def]
  have valid : ∀ pair∈xs, pair.2∈colors := by
    intro pair member
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
    change (colour x).val∈colors
    generalize colour x=k
    fin_cases k <;> decide
  have cards : ∀ pair∈xs, Nontriangular.signature
      (deleted (add m.base (assigned xs)) pair.1 pair.2)∈Nontriangular.signatures := by
    intro pair member
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
    have xB := (membership x).mp hx
    change Nontriangular.signature (deleted _ (oldRow x) (colour x).val)∈_
    rw [actualCard x xB]
    obtain ⟨e,he⟩ := relabel_equal_sets (same.trans (kept x (sub xB)).symm) d
    simpa only [he] using signature_of_profile (profile x (sub xB)) e
  obtain ⟨q,_,each⟩ := Nontriangular.regular_assignment m hm xs ten oldRows valid cards
  intro x hx t ht
  have tB : t∈lengths B := same.symm ▸ ht
  let h := d.symm ⟨t,tB⟩
  have val : (d h).val=t := congrArg Subtype.val (d.apply_symm_apply ⟨t,tB⟩)
  change row A x t=2
  rw [←val]
  by_cases xz : x=z
  · subst x
    have star := all_two (assigned_eqn.symm.trans q) h
    have eq := insert_row B zB z (d h).val
    rw [rebuild,dist_self,if_neg (ne_of_lt (positive h)),Nat.add_zero] at eq
    exact eq.trans star
  · have xB : x∈B := mem_erase.mpr ⟨xz,hx⟩
    have inList : (oldRow x,(colour x).val)∈xs :=
      List.mem_map.mpr ⟨x,(membership x).mpr xB,rfl⟩
    have regular := each _ inList
    change insertColour (counts (old x)) (colour x).val=twos at regular
    rw [insert_counts] at regular
    exact (actualRow x xB h).trans (all_two regular h)

end
end Erdos132.TenPhysicalProfile

#print axioms Erdos132.TenPhysicalProfile.regular_of_profiles
