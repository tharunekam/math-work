import DoubleObserverRegularReflection

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.RegularRingCoordinates (chart polygon site internal_distance rootsFintype)
open OMA.S_erdos_132 (pairMultiplicity)

attribute [local instance] rootsFintype

/-- A twelve-vertex subset with three scalene holes in a regular 15-gon
cannot have a noncentral observer for whom every spoke has a companion. -/
theorem scalene_holes_exclude_observer (c b : ℂ) (hb : b≠0)
    (T : Finset Plane) (grid : T⊆polygon 15 c b hb) (nT : T.card=12)
    (x : Plane) (off : x≠chart c) (twins : ∀p∈T,∃q∈T,p≠q ∧ dist x p=dist x q)
    (rare : ∀d∈spectrum (polygon 15 c b hb),pairMultiplicity (polygon 15 c b hb\T) d≤1) : False := by
  classical
  let P := polygon 15 c b hb
  let f := site 15 c b hb
  let H := univ.filter (fun i : rootsOfUnity 15 ℂ=>f i∉T)
  have physical : H.map f=P\T := by
    ext y
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_sdiff.mpr ⟨mem_map.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨yp,yt⟩ := mem_sdiff.mp h
      obtain ⟨i,_,iy⟩ := mem_map.mp yp
      change f i=y at iy
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun eq=>yt (iy ▸ eq)⟩,iy⟩
  have nP : P.card=15 := Erdos132.RegularRingCoordinates.polygon_card _ _ _ _
  have size : H.card=3 := by
    have count := congrArg Finset.card physical
    rw [card_map,card_sdiff_of_subset grid,nP,nT] at count
    exact count
  have inhabited : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨k,keep⟩ := double_observer_regular_reflection c b hb T grid inhabited x off twins
  let mirror (i : rootsOfUnity 15 ℂ) := k/i
  have invol (i : rootsOfUnity 15 ℂ) : mirror (mirror i)=i := by
    simp [mirror,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]
  have inside (i : rootsOfUnity 15 ℂ) (hi : i∈H) : mirror i∈H := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro yes
    have back := keep (mirror i) yes
    change f (mirror (mirror i))∈T at back
    exact (mem_filter.mp hi).2 (invol i ▸ back)
  have iso (i j : rootsOfUnity 15 ℂ) : dist (f (mirror i)) (f (mirror j))=dist (f i) (f j) := by
    rw [dist_comm (f i) (f j)]
    change dist (site 15 c b hb (k/i)) (site 15 c b hb (k/j))=dist (site 15 c b hb j) (site 15 c b hb i)
    rw [internal_distance,internal_distance,show k/i/(k/j)=j/i by
      simp [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm]]
  have small (d : ℝ) (hd : d∈spectrum (H.map f)) : pairMultiplicity (H.map f) d≤1 := by
    rw [physical] at hd ⊢
    exact rare d (matching_spectrum_mono (show P\T⊆P from sdiff_subset) hd)
  have fixed := sparse_triangle_fixed H size mirror inside invol f iso small
  obtain ⟨u,hu,v,hv,diff⟩ := one_lt_card.mp (by omega : 1<H.card)
  have square (i : rootsOfUnity 15 ℂ) (hi : i∈H) : i^2=k := by
    calc
      i^2 = i*i := pow_two _
      _ = (k/i)*i := congrArg (fun z=>z*i) (fixed i hi).symm
      _ = k := by simp
  have power (i : rootsOfUnity 15 ℂ) : i^15=1 := Subtype.ext ((mem_rootsOfUnity 15 i.val).mp i.property)
  have recover (i : rootsOfUnity 15 ℂ) : (i^2)^8=i := by
    rw [←pow_mul,show 2*8=15+1 by decide,pow_succ,power,one_mul]
  have eq := congrArg (fun z : rootsOfUnity 15 ℂ=>z^8) ((square u hu).trans (square v hv).symm)
  exact diff (by simpa only [recover] using eq)

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.scalene_holes_exclude_observer
