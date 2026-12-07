import CirclePhysicalSpokes
import CircleSingleObserver
import RegularRingCoordinates

namespace Erdos132.CircleSignedGrid
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.RegularRingCoordinates (chart)
open Erdos132.CircleOutlierBudget (spokes internal_size)
open Erdos132.TwoRingGeometry (spectrum)
open scoped Classical

noncomputable def coord (o x : Plane) : ℂ := chart.symm (x-o)
noncomputable def complexSites (o : Plane) (A : Finset Plane) := A.image (coord o)

private theorem coord_dist (o x y : Plane) : dist (coord o x) (coord o y)=dist x y := by
  unfold coord
  rw [chart.symm.dist_map]
  simp only [dist_eq_norm]
  congr 1
  abel

private theorem coord_norm (o x : Plane) : ‖coord o x‖=dist x o := by
  have same : coord o o=0 := by simp [coord]
  simpa only [same,dist_zero_right] using coord_dist o x o

private theorem coord_inj (o : Plane) : Function.Injective (coord o) := by
  intro x y eq
  apply dist_eq_zero.mp
  rw [←coord_dist o x y,eq,dist_self]

private theorem coord_spectrum (o : Plane) (B : Finset Plane) :
    complexSpectrum (complexSites o B)=spectrum B := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨⟨z,w⟩,pair,eq⟩ := mem_image.mp hd
    obtain ⟨hz,hw,ne⟩ := mem_offDiag.mp pair
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun eq => ne (congrArg _ eq)⟩,
      (coord_dist o x y).symm.trans eq⟩
  · intro hd
    obtain ⟨⟨x,y⟩,pair,eq⟩ := mem_image.mp hd
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
    exact mem_image.mpr ⟨(coord o x,coord o y),mem_offDiag.mpr
      ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,(coord_inj o).ne ne⟩,(coord_dist o x y).trans eq⟩

/-- The bound depends only on the core's internal chord count. The two
observers are arbitrary points at different positive radial distances. -/
theorem planar_spoke_overlap (B : Finset Plane) (o : Plane) (r : ℝ) (rp : 0<r)
    (circle : ∀z∈B,dist z o=r) (many : 3≤B.card) (p q : Plane)
    (pp : p≠o) (qp : q≠o) (different : dist p o≠dist q o) :
    (spokes B p ∩ spokes B q).card^3*B.card^2≤(220:ℕ)^3*(spectrum B).card^4 := by
  classical
  let C := complexSites o B
  have size : C.card=B.card := card_image_of_injective _ (coord_inj o)
  have core := internal_size B o r rp circle (card_pos.mp (by omega))
  have spectrumEq : complexSpectrum C=spectrum B := coord_spectrum o B
  have bounded (z : ℂ) (hz : z∈C) : ‖z‖=r := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (coord_norm o w).trans (circle w hw)
  have away {x : Plane} (hx : x≠o) : coord o x≠0 := by
    apply norm_ne_zero_iff.mp
    rw [coord_norm]
    exact (dist_pos.mpr hx).ne'
  have diff : ‖coord o p‖≠‖coord o q‖ := by simpa only [coord_norm] using different
  have bound := complex_spoke_overlap C C (fun _ h => h) r rp bounded (coord o p) (coord o q)
    (away pp) (away qp) diff (by rw [spectrumEq]; omega) (by rw [spectrumEq,size]; omega)
  rw [spectrumEq,size] at bound
  let W := spokes B p ∩ spokes B q
  let V := squaredSpokes C (coord o p) ∩ squaredSpokes C (coord o q)
  have square {t : ℝ} {u : Plane} (h : t∈spokes B u) : t^2∈squaredSpokes C (coord o u) := by
    obtain ⟨b,hb,eq⟩ := mem_image.mp h
    exact mem_image.mpr ⟨coord o b,mem_image_of_mem _ hb,congrArg (fun v : ℝ => v^2)
      ((coord_dist o b u).trans eq)⟩
  have nn {d : ℝ} (hd : d∈W) : 0≤d := by
    obtain ⟨b,_,eq⟩ := mem_image.mp (mem_inter.mp hd).1
    exact eq ▸ dist_nonneg
  have maps : Set.MapsTo (fun v : ℝ => v^2) (↑W) (↑V) :=
    fun _ h => mem_inter.mpr ⟨square (mem_inter.mp h).1,square (mem_inter.mp h).2⟩
  have inj : (↑W : Set ℝ).InjOn (fun v : ℝ => v^2) :=
    fun _ hi _ hj h => (sq_eq_sq₀ (nn hi) (nn hj)).mp h
  have card := card_le_card_of_injOn _ maps inj
  exact (Nat.mul_le_mul_right (B.card^2) (Nat.pow_le_pow_left card 3)).trans bound

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.planar_spoke_overlap
