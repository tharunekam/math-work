import CenteredNestedOriginalPlaneGeometry
import OriginalSpatialBoxProjection
import OriginalVectorChartSingleModel
import ExtendOriginalMarkedRowsAlongStride

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher
open scoped BigOperators

/-- Lift one already extracted two-prime planar chart to a genuine new
three-dimensional physical box. Its retained original triples satisfy
one single vector-valued biaffine model of the requested planar function.
The new box and the model are in the original prime. -/
theorem lift_centered_original_spatial_chart {I : Type} {p P B B₀ : ℕ} [Fact p.Prime] [Fact P.Prime]
    {A : Set (Fin 3 → ZMod p)} {d η θ λ₀ : ℝ} (C : OriginalPhysicalSpatialBox p B₀ A d)
    (lo : 24*C.K≤P) (hi : P≤48*C.K) (ep : 0<η) (tp : 0<θ) (lp : 0≤λ₀)
    (T : Finset (Fin (C.len 0) × Fin (C.len 1)))
    (U : (Fin (C.len 0) × Fin (C.len 1)) → Finset (Fin (C.len 2)))
    (fibers : ∀ z ∈ T, λ₀*(C.len 2:ℝ)≤(U z).card)
    (valid : ∀ z ∈ T, ∀ k ∈ U z,
      (![C.base 0+z.1.val • C.step,C.base 1+z.2.val • C.step,C.base 2+k.val • C.step] : Fin 3 → ZMod p) ∈ A)
    (F : (Fin 2 → ZMod p) → I → ZMod p)
    (Γ : OriginalVectorPlanarChart P p B (T.image (centeredOriginalPlaneIndex (P:=P) C.K))
      (fun x => F (centeredOriginalPlaneValue C.K ![C.base 0,C.base 1] C.step x)) θ)
    (count : (Γ.J:ℝ)*η^3≤8192) :
    ∃ a b c e : I → ZMod p, Nonempty (OriginalPhysicalSpatialBox p B
      {v | v ∈ A ∧ ∀ i, F ![v 0,v 1] i=a i+v 0*b i+v 1*c i+(v 0*v 1)*e i}
      ((θ*η^3/8192)*λ₀)) := by
  classical
  obtain ⟨j,S,_,mass,faith⟩ := original_vector_chart_single_model Γ tp.le ep count
  let X := Fin Γ.w × Fin Γ.h
  let site (z : X) : Fin 2 → ZMod P := ![Γ.base 0+Γ.q*(z.1.val:ZMod P),Γ.base 1+Γ.q*(z.2.val:ZMod P)]
  have pick (z : X) (hz : z ∈ S) : ∃ k ∈ T, centeredOriginalPlaneIndex (P:=P) C.K k=site z :=
    mem_image.mp (faith z hz).1
  let dummy : Fin (C.len 0) × Fin (C.len 1) :=
    (⟨0,C.positive.trans_le (C.shape 0).1⟩,⟨0,C.positive.trans_le (C.shape 1).1⟩)
  let old (z : X) := if h : z ∈ S then Classical.choose (pick z h) else dummy
  have spec (z : X) (hz : z ∈ S) : old z ∈ T ∧ centeredOriginalPlaneIndex (P:=P) C.K (old z)=site z := by
    simpa only [old,dif_pos hz] using Classical.choose_spec (pick z hz)
  have positiveVol : 0<Γ.w*Γ.h := Nat.mul_pos (Γ.positive.trans_le Γ.xspan.1) (Γ.positive.trans_le Γ.yspan.1)
  have pop : S.Nonempty := Finset.card_pos.mp (by
    have pos : 0<(θ*η^3/8192)*((Γ.w*Γ.h:ℕ):ℝ) := by positivity
    exact_mod_cast pos.trans_le mass)
  let step := C.step*(Γ.q.val:ZMod p)
  obtain ⟨rp,fit,nz,drift,x,y,coords⟩ := centered_nested_original_plane_geometry C.positive Γ.positive lo hi
    (C.shape 0).2.le (C.shape 1).2.le Γ.xspan.2.le Γ.yspan.2.le ![C.base 0,C.base 1] C.step C.nonzero
    C.drift Γ.base Γ.q Γ.qne Γ.drift S pop old (fun z hz => (spec z hz).2)
  obtain ⟨a,b,c,e,absLaw⟩ := biaffine_on_original_physical_coordinates x y step nz
    (Γ.a j) (Γ.b j) (Γ.c j) (Γ.e j)
  have law (z : X) (hz : z ∈ S) (i : I) :
      let X₀ := x+z.1.val • step
      let Y₀ := y+z.2.val • step
      F ![X₀,Y₀] i=a i+X₀*b i+Y₀*c i+(X₀*Y₀)*e i := by
    intro X₀ Y₀
    have faithful := (faith z hz).2 i
    change F (centeredOriginalPlaneValue C.K ![C.base 0,C.base 1] C.step (site z)) i=_ at faithful
    rw [←(spec z hz).2,centered_original_plane_value_at_index C.positive lo (C.shape 0).2.le (C.shape 1).2.le] at faithful
    obtain ⟨xr,yr⟩ := coords z hz
    change C.base 0+(old z).1.val • C.step=X₀ at xr
    change C.base 1+(old z).2.val • C.step=Y₀ at yr
    change F ![C.base 0+(old z).1.val • C.step,C.base 1+(old z).2.val • C.step] i=_ at faithful
    rw [xr,yr] at faithful
    exact faithful.trans (by simpa only [X₀,Y₀,nsmul_eq_mul] using absLaw i (z.1.val:ZMod p) (z.2.val:ZMod p))
  have cm : (θ*η^3/8192)*(Fintype.card X:ℝ)≤S.card := by
    simpa only [X,Fintype.card_prod,Fintype.card_fin] using mass
  obtain ⟨t,N,nlo,nhi,R,vol,real⟩ := extend_original_marked_rows_along_stride rp Γ.positive
    (fit.trans (C.shape 2).1) S (fun z => U (old z)) lp cm (fun z hz => fibers _ (spec z hz).1)
  let z₀ := C.base 2+t • C.step
  refine ⟨a,b,c,e,spatial_box_of_original_triples Γ.positive Γ.width Γ.xspan Γ.yspan ⟨nlo,nhi⟩ x y z₀ step nz drift
    R (by simpa [X,Fintype.card_prod,Nat.cast_mul,mul_assoc] using vol) _ ?_⟩
  intro u hu
  obtain ⟨hs,k,hk,ord⟩ := real u hu
  have before := valid _ (spec u.1 hs).1 k hk
  have height : C.base 2+k.val • C.step=z₀+u.2.val • step := by
    rw [ord]
    dsimp only [z₀,step]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_mul]
    ring
  obtain ⟨xr,yr⟩ := coords u.1 hs
  change C.base 0+(old u.1).1.val • C.step=x+u.1.1.val • step at xr
  change C.base 1+(old u.1).2.val • C.step=y+u.1.2.val • step at yr
  rw [xr,yr,height] at before
  exact ⟨before,law u.1 hs⟩

end E138Regularity.PhysicalProbeSampling
