/- Append after canonical R2, RankOneInner, and the separately imported InnerArcAlgebra. -/
namespace Erdos132.InnerThreeOuter

open Finset Erdos132.RankOneInner
open OMA.R_erdos_132_R2 (dist_sq_coords card_circle_inter_le_two)
open scoped Classical

noncomputable def X (v b z : Plane) : ℝ :=
  (b 0-v 0)*(z 0-v 0)+(b 1-v 1)*(z 1-v 1)

noncomputable def Y (v b z : Plane) : ℝ :=
  (b 0-v 0)*(z 1-v 1)-(b 1-v 1)*(z 0-v 0)

private theorem chart_norm (v b z : Plane) :
    (X v b z)^2+(Y v b z)^2=(dist b v)^2*(dist z v)^2 := by
  simp only [X,Y,dist_sq_coords]
  ring

private theorem chart_inner (v b z u : Plane) :
    2*(X v b z*X v b u+Y v b z*Y v b u)=
      (dist b v)^2*((dist z v)^2+(dist u v)^2-(dist z u)^2) := by
  simp only [X,Y,dist_sq_coords]
  ring

private theorem chart_proj (v b u : Plane) :
    2*X v b u=(dist b v)^2+(dist u v)^2-(dist b u)^2 := by
  simp only [X,dist_sq_coords]
  ring

/-- A finite hull point has a distinct site on the nonpositive side of
each through-point linear functional, including a supporting-boundary tie. -/
theorem support_nonpos {S : Finset Plane} {v : Plane} (inside : Inner S v) (b : Plane) :
    ∃ z ∈ S.erase v, X v b z≤0 := by
  classical
  let L (z : Plane) := (b 0-v 0)*z 0+(b 1-v 1)*z 1
  have linear : IsLinearMap ℝ L := by
    constructor
    · intro x y
      change _*((x 0)+(y 0))+_*((x 1)+(y 1))=L x+L y
      dsimp [L]
      ring
    · intro a x
      change _*(a*x 0)+_*(a*x 1)=a*L x
      dsimp [L]
      ring
  by_contra! allpos
  have sub : ((S.erase v : Finset Plane) : Set Plane) ⊆ {u | L v<L u} := by
    intro z hz
    have h := allpos z hz
    change L v<L z
    dsimp only [X] at h
    dsimp only [L]
    linarith only [h]
  have bad := convexHull_min sub (convex_halfSpace_gt linear (L v)) inside
  exact (lt_irrefl (L v)) bad

private theorem red_equal {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rank : (upper S d).card≤1) {x a b : Plane}
    (hx : x∈S) (ha : a∈S) (hb : b∈S) (farA : d<dist x a) (farB : d<dist x b) :
    dist x a=dist x b :=
  (card_le_one.mp rank) _ (realized_upper hx ha farA hd) _ (realized_upper hx hb farB hd)

/-- A site other than v is beyond the second-largest radius from at most
two boundary sites of the d-circle about v. -/
theorem far_boundary_le_two {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rank : (upper S d).card≤1) (v z : Plane) (hz : z∈S) (ne : v≠z) :
    (S.filter (fun a => dist a v=d ∧ d<dist z a)).card≤2 := by
  classical
  let F := S.filter (fun a => dist a v=d ∧ d<dist z a)
  rcases F.eq_empty_or_nonempty with emp | yes
  · change F.card≤2
    simp [emp]
  obtain ⟨a,ha⟩ := yes
  obtain ⟨aS,_,farA⟩ := mem_filter.mp ha
  apply le_trans _ (card_circle_inter_le_two S v z ne d (dist z a))
  apply card_le_card
  intro t ht
  obtain ⟨tS,tv,farT⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨tS,tv,(dist_comm _ _).trans (red_equal hd rank hz tS aS farT farA)⟩

/-- The two short flanks of a sandwich on the second-distance circle force
all three blue neighbors onto a second circle about a different site. -/
theorem short_sandwich_impossible {S : Finset Plane} {d : ℝ} (hd : 0<d)
    (rank : (upper S d).card≤1) {v a b c : Plane} (inside : Inner S v)
    (aS : a∈S) (bS : b∈S) (cS : c∈S)
    (av : dist a v=d) (bv : dist b v=d) (cv : dist c v=d)
    (shortA : dist b a≤d) (shortC : dist b c≤d)
    (negA : Y v b a<0) (posC : 0<Y v b c) : False := by
  classical
  obtain ⟨z,hz,xleft⟩ := support_nonpos inside b
  obtain ⟨zv,zS⟩ := mem_erase.mp hz
  let K := d^2
  have k : 0<K := sq_pos_of_pos hd
  have xb : X v b b=K := by
    change X v b b=d^2
    rw [←bv,dist_sq_coords]
    unfold X
    ring
  have yb : Y v b b=0 := by unfold Y; ring
  have near (u : Plane) (uv : dist u v=d) (small : dist b u≤d) : K≤2*X v b u := by
    have h := chart_proj v b u
    rw [bv,uv] at h
    have sq := (sq_le_sq₀ dist_nonneg hd.le).mpr small
    dsimp only [K]
    linarith
  have ap := near a av shortA
  have cp := near c cv shortC
  have norm (u : Plane) (uv : dist u v=d) : (Y v b u)^2=K^2-(X v b u)^2 := by
    have h := chart_norm v b u
    rw [bv,uv] at h
    dsimp only [K]
    nlinarith only [h]
  have far (u : Plane) (uv : dist u v=d)
      (proj : X v b z*X v b u+Y v b z*Y v b u≤0) : d<dist z u := by
    have h := chart_inner v b z u
    rw [bv,uv] at h
    have zpos := sq_pos_of_pos (dist_pos.mpr zv)
    apply (sq_lt_sq₀ hd.le dist_nonneg).mp
    by_contra! no
    have prod := mul_pos (sq_pos_of_pos hd)
      (show 0<(dist z v)^2+d^2-(dist z u)^2 by linarith)
    linarith only [h,proj,prod]
  have fb : d<dist z b := far b bv (by
    rw [xb,yb,mul_zero,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg xleft k.le)
  have tie (u : Plane) (hu : u∈S) (uv : dist u v=d) (fu : d<dist z u) :
      X v b z*X v b u+Y v b z*Y v b u=K*X v b z := by
    have he := red_equal hd rank zS hu bS fu fb
    have h := chart_inner v b z u
    have g := chart_inner v b z b
    rw [uv,bv,he] at h
    rw [bv,xb,yb] at g
    linarith only [h,g]
  have both : d<dist z a ∧ d<dist z c := by
    by_cases up : 0≤Y v b z
    · have fa := far a av (add_nonpos (mul_nonpos_of_nonpos_of_nonneg xleft (by linarith only [ap,k]))
        (mul_nonpos_of_nonneg_of_nonpos up negA.le))
      have h := Erdos132.InnerArcAlgebra.other_nonpositive k ap cp (neg_pos.mpr negA)
        posC.le (by simpa using norm a av) (norm c cv) xleft
        (show X v b a*X v b z-(-Y v b a)*Y v b z=K*X v b z by linarith only [tie a aS av fa])
      exact ⟨fa,far c cv (by linarith only [h])⟩
    · have down : Y v b z≤0 := (lt_of_not_ge up).le
      have fc := far c cv (add_nonpos (mul_nonpos_of_nonpos_of_nonneg xleft (by linarith only [cp,k]))
        (mul_nonpos_of_nonpos_of_nonneg down posC.le))
      have h := Erdos132.InnerArcAlgebra.other_nonpositive k cp ap posC
        (neg_nonneg.mpr negA.le) (norm c cv) (by simpa using norm a av) xleft
        (show X v b c*X v b z-Y v b c*(-Y v b z)=K*X v b z by linarith only [tie c cS cv fc])
      exact ⟨far a av (by linarith only [h]),fc⟩
  let F := S.filter (fun u => dist u v=d ∧ d<dist z u)
  have inc : ({a,b,c} : Finset Plane) ⊆ F := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_filter.mpr ⟨aS,av,both.1⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_filter.mpr ⟨bS,bv,fb⟩
    have eq := mem_singleton.mp hu
    subst u
    exact mem_filter.mpr ⟨cS,cv,both.2⟩
  have ab : a≠b := fun h => lt_irrefl (0:ℝ) (by simpa only [h,yb] using negA)
  have ac : a≠c := fun h => (not_lt_of_ge posC.le) (h ▸ negA)
  have bc : b≠c := fun h => lt_irrefl (0:ℝ) (by simpa only [←h,yb] using posC)
  have count := (card_le_card inc).trans (far_boundary_le_two hd rank v z zS zv.symm)
  simpa [ab,ac,bc] using count

end Erdos132.InnerThreeOuter

#print axioms Erdos132.InnerThreeOuter.support_nonpos
#print axioms Erdos132.InnerThreeOuter.far_boundary_le_two
#print axioms Erdos132.InnerThreeOuter.short_sandwich_impossible
