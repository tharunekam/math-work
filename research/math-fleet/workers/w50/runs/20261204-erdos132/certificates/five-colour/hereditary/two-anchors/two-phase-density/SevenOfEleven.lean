import AngularGridCoordinates
import ElevenQuotients

namespace Erdos132.SevenOfEleven
open Finset CircleRootEnclosure RegularCoreRecognition
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open TwoPhaseCircle (grid)
open OMA.S_erdos_132 (rareDistances)
open TwoRingGeometry (spectrum)
open scoped Classical Pointwise

/-- Seven or more points on a circle among eleven ambient sites force the
complete chord spectrum of a single regular polygon if at most one length is
rare. The eleven-difference boundary uses the prime-order quotient theorem. -/
theorem polygon {A B : Finset Plane} {o : Plane} {r : ℝ} (sub : B⊆A)
    (eleven : A.card=11) (seven : 7≤B.card) (hr : 0<r)
    (circle : ∀x∈B,dist o x=r) (rare : (rareDistances A).card≤1) :
    ∃t : ℕ, ∃ht : 0<t, B.card≤t ∧ t≤11 ∧ ∃u : ℂˣ, ‖(u:ℂ)‖=r ∧
      B⊆grid t ht o u ∧ spectrum B=spectrum (grid t ht o u) := by
  classical
  let X:=units B o
  let t:=(X/X).card
  have xCard : X.card=B.card:=units_card hr circle
  have cap : t≤11 := by
    have b:=TwoPhaseCircle.order_le_ambient sub (by omega) (by omega) hr circle rare
    omega
  have nonempty : B.Nonempty:=card_pos.mp (by omega)
  by_cases small : 2*t<3*X.card
  · obtain ⟨ht,a,nz,radius,subpoly⟩:=group_cover hr circle nonempty small
    let u:=Units.mk0 a nz
    have fits:=card_le_card subpoly
    rw [polygonOf_card] at fits
    change B.card≤t at fits
    exact ⟨t,ht,fits,cap,u,radius,subpoly,DenseRegularPolygon.spectrum_full ht o nz B subpoly (by omega)⟩
  · have sevenX : X.card=7 := by omega
    have elevenQ : (X/X).card=11 := by change t=11;omega
    obtain ⟨x,hx⟩:=nonempty
    let u:=encode o x
    have unorm : ‖(u:ℂ)‖=r := by
      dsimp only [u];rw [value hr circle hx,relative_norm,circle x hx]
    have cover : B⊆grid 11 (by decide) o u := by
      intro y hy
      have inQ : encode o y/u∈X/X := mem_div.mpr ⟨_,mem_image_of_mem _ hy,_,mem_image_of_mem _ hx,rfl⟩
      have pow:=ElevenQuotients.powers X sevenX elevenQ _ inQ
      rw [div_pow,div_eq_one] at pow
      exact (TwoPhaseCircle.grid_iff _ _ _ _ _).mpr ⟨TwoPhaseCircle.coordinate_ne hr circle hy,pow⟩
    exact ⟨11,by decide,by omega,by decide,u,unorm,cover,
      DenseRegularPolygon.spectrum_full (by decide) o u.ne_zero B cover (by omega)⟩

end Erdos132.SevenOfEleven
#print axioms Erdos132.SevenOfEleven.polygon
