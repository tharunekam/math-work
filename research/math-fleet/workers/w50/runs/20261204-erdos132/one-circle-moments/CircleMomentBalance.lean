import CircleMomentAlgebra

namespace Erdos132.CircleRowMoments
open Finset Erdos132.PlanarGram
open scoped Classical

private theorem zero_sq {x y : Plane} (h : sqDist x y=0) : x=y := by
  by_contra ne
  exact (ne_of_gt (sqDist_pos ne)) h

theorem double_radius (x : Plane) : sqDist (doubleAngle x) 0=(sqDist x 0)^2 := by
  simp only [sqDist_coords,PiLp.zero_apply,sub_zero]
  change ((x 0)^2-(x 1)^2)^2+(2*x 0*x 1)^2=((x 0)^2+(x 1)^2)^2
  ring

theorem double_fibres {x y : Plane} (eq : doubleAngle x=doubleAngle y) : x=y ∨ x= -y := by
  have product : sqDist x y*sqDist x (-y)=sqDist (doubleAngle x) (doubleAngle y) := by
    simp only [sqDist_coords,PiLp.neg_apply]
    change (((x 0-y 0)^2+(x 1-y 1)^2)*((x 0- -y 0)^2+(x 1- -y 1)^2))=
      (((x 0)^2-(x 1)^2)-((y 0)^2-(y 1)^2))^2+
        (2*x 0*x 1-2*y 0*y 1)^2
    ring
  rw [eq] at product
  have zero : sqDist x y*sqDist x (-y)=0 := by simpa [sqDist] using product
  exact (mul_eq_zero.mp zero).imp zero_sq zero_sq

theorem double_card (C : Finset Plane) : C.card≤2*(C.image doubleAngle).card := by
  classical
  have fibre (v : Plane) (hv : v∈C.image doubleAngle) :
      (C.filter (fun x=>doubleAngle x=v)).card≤2 := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    have sub : C.filter (fun x=>doubleAngle x=doubleAngle y)⊆{y,-y} := by
      intro x hx
      rcases double_fibres (mem_filter.mp hx).2 with h|h <;> simp [h]
    calc
      _≤({y,-y}:Finset Plane).card := card_le_card sub
      _≤({-y}:Finset Plane).card+1 := card_insert_le _ _
      _=2 := by simp
  exact card_le_mul_card_image_of_maps_to (fun x hx=>mem_image_of_mem doubleAngle hx) 2 fibre

/-- A nonconstant linear functional cannot be constant on three
different points of one circle. -/
theorem constant_dot (C : Finset Plane) (three : 2<C.card) (R : ℝ)
    (radius : ∀x∈C,sqDist x 0=R) (t : Plane)
    (same : ∀x∈C,∀y∈C,dot x t=dot y t) : t=0 := by
  by_contra ne
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp three
  have centre (x : Plane) (hx : x∈C) : dist x 0=dist a 0 :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((radius x hx).trans (radius a ha).symm)
  have other (x : Plane) (hx : x∈C) : dist x t=dist a t := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    change sqDist x t=sqDist a t
    rw [squared x t,squared a t,radius x hx,radius a ha]
    have h := same x hx a ha
    dsimp [dot] at h ⊢
    nlinarith only [h]
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V:=Plane) finrank_euclideanSpace_fin (Ne.symm ne) ab rfl
    (centre b hb) (centre c hc) rfl (other b hb) (other c hc)).elim
      (Ne.symm ac) (Ne.symm bc)

/-- Equal second and fourth distance sums at all base points force both
the centroid and the second circular harmonic to vanish. -/
theorem harmonic_balance (C : Finset Plane) (many : 5≤C.card) (R : ℝ)
    (radius : ∀x∈C,sqDist x 0=R)
    (common₁ : ∀x∈C,∀y∈C,first C x=first C y)
    (common₂ : ∀x∈C,∀y∈C,second C x=second C y) :
    total C id=0 ∧ total C doubleAngle=0 := by
  have zero₁ : total C id=0 := by
    apply constant_dot C (by omega) R radius
    intro x hx y hy
    have h := common₁ x hx y hy
    rw [shell_first C x R radius,shell_first C y R radius,radius x hx,radius y hy] at h
    linarith only [h]
  have dg := double_card C
  have manyD : 2<(C.image doubleAngle).card := by omega
  refine ⟨zero₁,constant_dot (C.image doubleAngle) manyD (R^2) ?_ _ ?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [double_radius,radius x hx]
  · intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    have h := common₂ x hx y hy
    rw [shell_second C x R radius,shell_second C y R radius,radius x hx,radius y hy,zero₁,
      dot_zero x,dot_zero y] at h
    linarith only [h]

/-- The distance row from v cannot differ from every shell basepoint
row by the positive replacement of zero by one v-spoke. The hypotheses
only ask for the two moment identities implied by this replacement. -/
theorem no_replaced_zero (C : Finset Plane) (many : 5≤C.card) {r e : ℝ} (rp : 0<r)
    (radius : ∀x∈C,dist x 0=r) (v : Plane) (ep : 0<e) (spoke : ∃x∈C,dist x v=e)
    (one : ∀x∈C,first C v=first C x+e^2)
    (two : ∀x∈C,second C v=second C x+e^4) : False := by
  obtain ⟨a,ha,measured⟩ := spoke
  have shell (x : Plane) (hx : x∈C) : sqDist x 0=r^2 :=
    congrArg (fun z : ℝ=>z^2) (radius x hx)
  obtain ⟨h₁,h₂⟩ := harmonic_balance C many (r^2) shell
    (fun x hx y hy=>by linarith only [one x hx,one y hy])
    (fun x hx y hy=>by linarith only [two x hx,two y hy])
  let s := dist v 0
  have sv : sqDist v 0=s^2 := rfl
  have a₁ := one a ha
  have a₂ := two a ha
  rw [shell_first C v _ shell,shell_first C a _ shell,h₁,dot_zero v,dot_zero a,sv,shell a ha] at a₁
  rw [shell_second C v _ shell,shell_second C a _ shell,h₁,h₂,dot_zero v,dot_zero a,
    dot_zero (doubleAngle v),dot_zero (doubleAngle a),sv,shell a ha] at a₂
  have id₁ : e^2=(C.card:ℝ)*(s^2-r^2) := by nlinarith only [a₁]
  have id₂ : e^4=((C.card:ℝ)*(s^2-r^2))*(s^2+5*r^2) := by nlinarith only [a₂]
  have reach := dist_triangle a 0 v
  rw [measured,radius a ha,dist_comm (0:Plane) v] at reach
  exact scalar_obstruction (by omega : 4≤C.card) rp (dist_nonneg : 0≤s) ep
    (by simpa only [add_comm] using reach) id₁ id₂

end Erdos132.CircleRowMoments
#print axioms Erdos132.CircleRowMoments.double_card
#print axioms Erdos132.CircleRowMoments.harmonic_balance
#print axioms Erdos132.CircleRowMoments.no_replaced_zero
