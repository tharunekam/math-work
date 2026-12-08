import ThreeUnmatchedConcyclicComplete

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical Pointwise BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.CircleRootEnclosure (units polygonOf)
open Erdos132.RegularRingCoordinates (chart)
open Erdos132.PinnedIncidences (edges twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

theorem matching_edges_mono {T S : Finset Plane} (sub : T⊆S) (d : ℝ) : edges T d⊆edges S d := by
  intro e he
  obtain ⟨off,len⟩ := mem_filter.mp he
  obtain ⟨h1,h2,ne⟩ := mem_offDiag.mp off
  exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨sub h1,sub h2,ne⟩,len⟩

/-- At the borderline of the concyclic chord lower bound, the quotient order
is exactly fifteen. The core accounts for all nine diameters of the whole
configuration, and every short length has exactly sixteen witnesses. -/
theorem six_diameter_circle_equality (S : Finset Plane) (size : S.card=15) (D : ℝ)
    (a : (Fin 6 × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1)
    (O : Plane) (R : ℝ) (circle : ∀p∈ends a,dist O p=R) (off : D≠2*R) :
    (units (ends a) O / units (ends a) O).card=15 ∧
    pairMultiplicity (ends a) D=9 ∧ pairMultiplicity S D=9 ∧
    (∀x∈S\ends a,∀y∈S,dist x y≠D) ∧
    (∀d∈(spectrum S).erase D,pairMultiplicity S d=16) ∧
    ∃b : ℂ,∃ hb : b≠0, ‖b‖=R ∧
      ends a⊆polygonOf 15 (by decide) (chart.symm O) b hb ∧
      spectrum (ends a)=spectrum (polygonOf 15 (by decide) (chart.symm O) b hb) := by
  classical
  let T := ends a
  have countT : T.card=12 := ends_card a
  have sub : T⊆S := ends_subset inside
  have size' : S.card=2*6+3 := size
  obtain ⟨palette,_,few,slack,high⟩ := three_unmatched_surplus S 6 (by decide) size' D a inside pairs upper scarce
  let i : Fin 6 := 0
  have hx : a (i,false)∈T := end_mem a _
  have hy : a (i,true)∈T := end_mem a _
  have sep : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have dp : 0<D := (pairs i) ▸ dist_pos.mpr sep
  have tri := dist_triangle (a (i,false)) O (a (i,true))
  rw [pairs i,dist_comm (a (i,false)) O,circle _ hx,circle _ hy] at tri
  have pos : 0<R := by linarith
  have lower := nonantipodal_quotient_multiplicity (S:=T) (T:=T) (Subset.rfl) pos circle hx hy sep
    (fun h=>off ((pairs i).symm.trans h))
  rw [pairs i,countT] at lower
  have pal := card_le_card (matching_spectrum_mono sub)
  have cap := Erdos132.CircleRootEnclosure.quotient_card pos circle
  change (units T O / units T O).card≤2*(spectrum T).card+1 at cap
  have mono := card_le_card (matching_edges_mono sub D)
  rw [twice_multiplicity,twice_multiplicity] at mono
  have period : (units T O / units T O).card=15 := by omega
  have core : pairMultiplicity T D=9 := by omega
  have allD : pairMultiplicity S D=9 := by omega
  have equal : edges T D=edges S D := by
    apply eq_of_subset_of_card_le (matching_edges_mono sub D)
    rw [twice_multiplicity,twice_multiplicity,core,allD]
  refine ⟨period,core,allD,?_,?_,?_⟩
  · intro x hx y hy hit
    have diff : x≠y := by intro e; rw [e,dist_self] at hit; linarith only [dp,hit]
    have mem : (x,y)∈edges S D := mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨(mem_sdiff.mp hx).1,hy,diff⟩,hit⟩
    rw [←equal] at mem
    exact (mem_sdiff.mp hx).2 (mem_offDiag.mp (mem_filter.mp mem).1).1
  · intro d hd
    have each := single_le_sum (fun e (_ : e∈(spectrum S).erase D)=>
      Nat.zero_le (pairMultiplicity S e-(S.card+1))) hd
    have base := (high d hd).1
    omega
  · have n : (units T O).card=12 := (Erdos132.CircleRootEnclosure.units_card pos circle).trans countT
    have someT : T.Nonempty := ⟨_,hx⟩
    obtain ⟨hn,b,hb,norm,placement,full⟩ := Erdos132.CircleRootEnclosure.cover_with_full_spectrum
      pos circle someT (by omega)
    have transport (n : ℕ) (eq : n=15) (posN : 0<n)
        (place : T⊆polygonOf n posN (chart.symm O) b hb)
        (spectrumEq : spectrum T=spectrum (polygonOf n posN (chart.symm O) b hb)) :
        T⊆polygonOf 15 (by decide) (chart.symm O) b hb ∧
        spectrum T=spectrum (polygonOf 15 (by decide) (chart.symm O) b hb) := by
      subst n
      exact ⟨place,spectrumEq⟩
    exact ⟨b,hb,norm,transport _ period hn placement full⟩

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.six_diameter_circle_equality
