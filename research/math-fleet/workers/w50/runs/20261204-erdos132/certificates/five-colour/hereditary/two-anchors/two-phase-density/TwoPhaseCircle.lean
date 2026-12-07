import AngularGridCoordinates
import AngularCosetStructure

namespace Erdos132.TwoPhaseCircle
open Finset CircleRootEnclosure RegularCoreRecognition
open CircleIncidence (Plane)
open RegularRingCoordinates (chart rootValue site)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

/-- At density 15/23, a single rare label forces one ordinary regular
polygon or two nearly complete regular polygons of equal order on exactly
the original geometric circle. The integer defect in the second alternative
is at most one point for each 23 vertices of one regular polygon. -/
theorem dichotomy {A B : Finset Plane} {o : Plane} {r : ℝ} (sub : B⊆A)
    (size : 10≤A.card) (dense : 15*A.card≤23*B.card) (hr : 0<r)
    (circle : ∀x∈B,dist o x=r) (rare : (rareDistances A).card≤1) :
    (∃m : ℕ, ∃hm : 0<m, B.card≤m ∧ m≤A.card ∧ ∃u : ℂˣ, ‖(u:ℂ)‖=r ∧
      B⊆grid m hm o u ∧ spectrum B=spectrum (grid m hm o u)) ∨
    (∃m : ℕ, ∃hm : 0<m, 3*m=(units B o/units B o).card ∧ 3*m≤A.card ∧
      ∃u v : ℂˣ, ‖(u:ℂ)‖=r ∧ ‖(v:ℂ)‖=r ∧ Disjoint (grid m hm o u) (grid m hm o v) ∧
        B⊆grid m hm o u∪grid m hm o v ∧
        spectrum B=spectrum (grid m hm o u∪grid m hm o v) ∧
        15*(A.card-3*m)+23*((grid m hm o u∪grid m hm o v) \ B).card≤m) := by
  classical
  let X:=units B o
  let Q:=X/X
  obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0<B.card)
  let h:=encode o x
  have belongs : h∈X := mem_image_of_mem _ hx
  have nonempty : X.Nonempty := ⟨h,belongs⟩
  have cardX : X.card=B.card := units_card hr circle
  have cap : Q.card≤A.card := order_le_ambient sub (by omega) (by omega) hr circle rare
  have unit_norm {u : ℂˣ} (hu : u∈X) : ‖(u:ℂ)‖=r := by
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hu
    rw [value hr circle hy,relative_norm,circle y hy]
  rcases AngularCosetStructure.dichotomy X nonempty (by omega) with powers|exceptional
  · left
    have one : (1:ℂˣ)∈Q := mem_div.mpr ⟨h,belongs,h,belongs,div_self _⟩
    have positive : 0<Q.card := card_pos.mpr ⟨1,one⟩
    have cover : B⊆grid Q.card positive o h := by
      intro y hy
      have included : encode o y/h∈Q := mem_div.mpr ⟨_,mem_image_of_mem _ hy,h,belongs,rfl⟩
      have equal:=powers _ included
      rw [div_pow,div_eq_one] at equal
      exact (grid_iff _ _ _ _ _).mpr ⟨coordinate_ne hr circle hy,equal⟩
    have fits:=card_le_card cover
    rw [grid_card] at fits
    exact ⟨Q.card,positive,fits,cap,h,unit_norm belongs,cover,
      DenseRegularPolygon.spectrum_full positive o h.ne_zero B cover (by omega)⟩
  · right
    obtain ⟨m,hm,order,two,allPowers⟩:=exceptional
    let T:=X.image (fun u=>u^m)
    obtain ⟨p,q,different,Tpq⟩:=card_eq_two.mp two
    have pT : p∈T := by rw [show T={p,q} from Tpq];exact mem_insert_self _ _
    have qT : q∈T := by rw [show T={p,q} from Tpq];exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨u,hu,up⟩:=mem_image.mp pT
    obtain ⟨v,hv,vq⟩:=mem_image.mp qT
    let U:=grid m hm o u
    let V:=grid m hm o v
    have dis : Disjoint U V := by
      apply disjoint_left.mpr
      intro y yu yv
      have left:=((grid_iff m hm o u y).mp yu).2
      have right:=((grid_iff m hm o v y).mp yv).2
      exact different (((up.symm.trans left.symm).trans right).trans vq)
    have cover : B⊆U∪V := by
      intro y hy
      have power : (encode o y)^m∈T := mem_image_of_mem _ (mem_image_of_mem _ hy)
      rw [show T={p,q} from Tpq,mem_insert,mem_singleton] at power
      have nz:=coordinate_ne hr circle hy
      rcases power with first|second
      · exact mem_union_left _ ((grid_iff m hm o u y).mpr ⟨nz,first.trans up.symm⟩)
      · exact mem_union_right _ ((grid_iff m hm o v y).mpr ⟨nz,second.trans vq.symm⟩)
    have cU : U.card=m := grid_card _ _ _ _
    have cV : V.card=m := grid_card _ _ _ _
    have full : (U∪V).card=m+m := by rw [card_union_of_disjoint dis,cU,cV]
    have onCircle (y : Plane) (hy : y∈U∪V) : dist o y=r := by
      letI : NeZero m:=⟨hm.ne'⟩
      rcases mem_union.mp hy with first|second
      · have eq:=RegularRingCoordinates.polygon_circle m (chart.symm o) (u:ℂ) u.ne_zero y first
        rw [chart.apply_symm_apply,unit_norm hu] at eq
        exact (dist_comm o y).trans eq
      · have eq:=RegularRingCoordinates.polygon_circle m (chart.symm o) (v:ℂ) v.ne_zero y second
        rw [chart.apply_symm_apply,unit_norm hv] at eq
        exact (dist_comm o y).trans eq
    have powerT (y : Plane) (hy : y∈U∪V) : (encode o y)^m∈T := by
      rcases mem_union.mp hy with first|second
      · have eq:=((grid_iff m hm o u y).mp first).2
        rw [eq,up];exact pT
      · have eq:=((grid_iff m hm o v y).mp second).2
        rw [eq,vq];exact qT
    have same : spectrum B=spectrum (U∪V) := by
      apply spectrum_eq_of_quotients hr onCircle cover
      intro w hw
      obtain ⟨a,ha,b,hb,rfl⟩:=mem_div.mp hw
      obtain ⟨i,hi,rfl⟩:=mem_image.mp ha
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
      apply (allPowers _).mpr
      rw [div_pow]
      exact mem_div.mpr ⟨_,powerT i hi,_,powerT j hj,rfl⟩
    refine ⟨m,hm,order.symm,by omega,u,v,unit_norm hu,unit_norm hv,dis,cover,same,?_⟩
    change 15*(A.card-3*m)+23*((U∪V) \ B).card≤m
    rw [card_sdiff_of_subset cover,full]
    omega

/-- Below 45 ambient sites the exceptional alternative forces two complete
regular polygons, a precise two-thirds circular part and an ambient multiple
of three. -/
theorem below_forty_five {A B : Finset Plane} {o : Plane} {r : ℝ} (sub : B⊆A)
    (size : 10≤A.card) (upper : A.card<45) (dense : 15*A.card≤23*B.card) (hr : 0<r)
    (circle : ∀x∈B,dist o x=r) (rare : (rareDistances A).card≤1) :
    (∃m : ℕ, ∃hm : 0<m, B.card≤m ∧ m≤A.card ∧ ∃u : ℂˣ, ‖(u:ℂ)‖=r ∧
      B⊆grid m hm o u ∧ spectrum B=spectrum (grid m hm o u)) ∨
    (∃m : ℕ, ∃hm : 0<m, A.card=3*m ∧ B.card=2*m ∧ ∃u v : ℂˣ,
      ‖(u:ℂ)‖=r ∧ ‖(v:ℂ)‖=r ∧ Disjoint (grid m hm o u) (grid m hm o v) ∧
      B=grid m hm o u∪grid m hm o v) := by
  rcases dichotomy sub size dense hr circle rare with first|second
  · exact Or.inl first
  · right
    obtain ⟨m,hm,_,cap,u,v,ur,vr,dis,sub,_,joint⟩:=second
    have full : (grid m hm o u∪grid m hm o v).card=m+m := by
      rw [card_union_of_disjoint dis,grid_card,grid_card]
    rw [card_sdiff_of_subset sub,full] at joint
    have card:=card_le_card sub
    rw [full] at card
    exact ⟨m,hm,by omega,by omega,u,v,ur,vr,dis,eq_of_subset_of_card_le sub (by rw [full];omega)⟩

end Erdos132.TwoPhaseCircle
#print axioms Erdos132.TwoPhaseCircle.order_le_ambient
#print axioms Erdos132.TwoPhaseCircle.grid_iff
#print axioms Erdos132.TwoPhaseCircle.dichotomy
#print axioms Erdos132.TwoPhaseCircle.below_forty_five
