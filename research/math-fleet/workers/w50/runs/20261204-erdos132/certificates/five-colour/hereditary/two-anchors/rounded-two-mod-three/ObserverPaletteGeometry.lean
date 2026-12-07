import CirclePhase
import NormalizedObserver
import ObserverPaletteCut
import OldSpokeCosines
import AngularGridCoordinates

namespace Erdos132.ObserverPaletteGeometry
open Finset CircleRootEnclosure OldSpokeCosines
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open TwoRingGeometry (spectrum)
open scoped Classical Pointwise

theorem spectrum_mono {B U : Finset Plane} (sub : B⊆U) : spectrum B⊆spectrum U := by
  intro d hd
  obtain ⟨⟨x,y⟩,off,eq⟩:=mem_image.mp hd
  obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,eq⟩

/-- An actual Euclidean observer outside the circle forces this palette
inequality, for any order at least seven and any more-than-half-full polygon. -/
theorem no_observer {U B : Finset Plane} {p o : Plane} {r : ℝ} {t : ℕ} (ht : 0<t)
    (lo : 7≤t) (u : ℂˣ) (ur : ‖(u:ℂ)‖=r) (positive : 0<r)
    (sub : B⊆U) (circle : ∀y∈B,dist o y=r) (cover : B⊆TwoPhaseCircle.grid t ht o u)
    (half : t<2*B.card) (deficit : 2*(spectrum U).card < B.card+t/2)
    (hp : p∈U) (nc : p≠o) (far : dist p o≠r) : False := by
  classical
  have count : (spectrum B).card=t/2 := by
    rw [DenseRegularPolygon.spectrum_full ht o u.ne_zero B cover half]
    exact DenseRegularPolygon.number ht o u.ne_zero
  have smaller:=spectrum_mono sub
  have monotone:=card_le_card smaller
  rw [count] at monotone
  have missing : p∉B := fun h=>far ((dist_comm p o).trans (circle p h))
  have off : dist o p≠r := by simpa only [dist_comm o p] using far
  have charge:=OldSpokeLower.charging sub cover circle hp missing nc
  rw [card_sdiff_of_subset smaller,count] at charge
  have hit := OldSpokeCosines.grid_of_hit_count ht u.ne_zero cover (x:=p) (by omega)
  let w:=relative o p/(u:ℂ)
  have nonzero : w≠0 := by
    apply div_ne_zero _ u.ne_zero
    intro eq
    have dist_eq:=relative_norm o p
    rw [eq,norm_zero] at dist_eq
    exact nc (dist_eq_zero.mp dist_eq.symm).symm
  have outside : ‖w‖≠1 := by
    dsimp only [w]
    rw [norm_div,relative_norm,ur]
    intro eq
    exact off (((div_eq_iff positive.ne').mp eq).trans (one_mul r))
  have limited : t≤51 := by
    apply CirclePhase.order_from_hits ht (matches t w) ‖w‖ w.arg
      (norm_pos_iff.mpr nonzero) outside (Complex.neg_pi_lt_arg w).le (Complex.arg_le_pi w) _ hit
    intro j hj
    obtain ⟨e,_,he,eq⟩:=(mem_filter.mp hj).2
    exact ⟨e,he,eq⟩
  have noC : p≠chart (chart.symm o) := by simpa only [chart.apply_symm_apply] using nc
  have noR : dist p (chart (chart.symm o))≠‖(u:ℂ)‖ := by simpa only [chart.apply_symm_apply,ur] using far
  have labels (x : Plane) (hx : x∈U) (y : Plane) (hy : y∈U) (ne : x≠y) : dist x y∈spectrum U :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  obtain ⟨z,hz,S,x,len,sites,nc,oc,lc,edges,spokes⟩:=
    NormalizedObserver.extract sub ht (chart.symm o) (u:ℂ) u.ne_zero cover (spectrum U) labels hp noC noR
  exact ObserverPaletteCut.no_observer lo limited hz S (by omega) x nc oc len (by omega) edges spokes

end Erdos132.ObserverPaletteGeometry
#print axioms Erdos132.ObserverPaletteGeometry.no_observer
