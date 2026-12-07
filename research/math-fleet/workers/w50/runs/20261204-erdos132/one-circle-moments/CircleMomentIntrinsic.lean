import CircleMomentBalance

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open scoped Classical

noncomputable def mean (C : Finset Plane) : Plane :=
  !₂[(∑x∈C,x 0)/(C.card:ℝ),(∑x∈C,x 1)/(C.card:ℝ)]

theorem first_general (C : Finset Plane) (a : Plane) :
    first C a=first C 0+(C.card:ℝ)*sqDist a 0-2*dot a (total C id) := by
  calc
    _=∑x∈C,((sqDist x 0+sqDist a 0)-2*dot a (id x)) := sum_congr rfl (fun x _=>squared x a)
    _=_ := by
      rw [sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,dot_sum]
      simp [nsmul_eq_mul,first]

theorem common_radius {C : Finset Plane} (positive : 0<C.card) {a b : Plane}
    (rows : first C a=first C b) : sqDist a (mean C)=sqDist b (mean C) := by
  have nz : (C.card:ℝ)≠0 := (Nat.cast_pos.mpr positive).ne'
  have scale (z : Plane) : (C.card:ℝ)*dot (mean C) z=dot z (total C id) := by
    change (C.card:ℝ)*(((∑x∈C,x 0)/(C.card:ℝ))*z 0+((∑x∈C,x 1)/(C.card:ℝ))*z 1)=
      z 0*(∑x∈C,x 0)+z 1*(∑x∈C,x 1)
    field_simp [nz] <;> ring
  rw [first_general C a,first_general C b] at rows
  apply mul_left_cancel₀ nz
  rw [squared a (mean C),squared b (mean C)]
  linear_combination rows-2*scale a+2*scale b

noncomputable def shift (C : Finset Plane) (g : Plane) := C.image (fun x=>x-g)

theorem shift_injective (g : Plane) : Function.Injective (fun x : Plane=>x-g) :=
  fun _ _ eq=>by simpa only [sub_add_cancel] using congrArg (fun z : Plane=>z+g) eq

theorem shift_card (C : Finset Plane) (g : Plane) : (shift C g).card=C.card :=
  card_image_of_injective _ (shift_injective g)

theorem square_shift (x a g : Plane) : sqDist (x-g) (a-g)=sqDist x a := by
  simp only [sqDist_coords,PiLp.sub_apply]
  ring

theorem distance_shift (x a g : Plane) : dist (x-g) (a-g)=dist x a :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (square_shift x a g)

theorem first_shift (C : Finset Plane) (a g : Plane) : first (shift C g) (a-g)=first C a := by
  classical
  unfold first shift
  rw [sum_image (fun _ _ _ _ h=>shift_injective g h)]
  exact sum_congr rfl (fun x _=>square_shift x a g)

theorem second_shift (C : Finset Plane) (a g : Plane) : second (shift C g) (a-g)=second C a := by
  classical
  unfold second shift
  rw [sum_image (fun _ _ _ _ h=>shift_injective g h)]
  exact sum_congr rfl (fun x _=>congrArg (fun t : ℝ=>t^2) (square_shift x a g))

/-- Intrinsic moment obstruction without a circle or symmetry assumption
on the original point set. -/
theorem no_intrinsic_replacement (C : Finset Plane) (many : 5≤C.card) (v : Plane)
    {e : ℝ} (ep : 0<e) (spoke : ∃x∈C,dist x v=e)
    (one : ∀x∈C,first C v=first C x+e^2)
    (two : ∀x∈C,second C v=second C x+e^4) : False := by
  classical
  obtain ⟨a,ha,ea⟩ := spoke
  let g := mean C
  let r := dist a g
  have rad (x : Plane) (hx : x∈C) : dist x g=r :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (common_radius (by omega : 0<C.card)
      (by linarith only [one x hx,one a ha] : first C x=first C a))
  have rp : 0<r := by
    by_contra! nr
    have only : C⊆{g} := by
      intro x hx
      apply mem_singleton.mpr
      exact dist_eq_zero.mp (le_antisymm ((rad x hx).le.trans nr) dist_nonneg)
    have size := card_le_card only
    rw [card_singleton] at size
    omega
  apply no_replaced_zero (shift C g) (by simpa only [shift_card] using many) rp
    (v:=v-g) (e:=e)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa only [sub_self] using (distance_shift x g g).trans (rad x hx)
  · exact ep
  · exact ⟨a-g,mem_image_of_mem _ ha,(distance_shift a v g).trans ea⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa only [first_shift] using one x hx
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa only [second_shift] using two x hx

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.first_general
#print axioms Erdos132.CircleRowMoments.common_radius
#print axioms Erdos132.CircleRowMoments.no_intrinsic_replacement
