import DenseRegularPolygon

namespace Erdos132.TwoPhaseCircle
open Finset CircleRootEnclosure RegularCoreRecognition
open CircleIncidence (Plane)
open RegularRingCoordinates (chart rootValue site)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

/-- The correction afforded by an ambient singleton requires only three
extra points in the doubled circle count, including the even-order limit. -/
theorem order_le_ambient {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B⊆A) (size : 2≤A.card) (heavy : A.card+3≤2*B.card)
    (hr : 0<r) (circle : ∀x∈B,dist o x=r) (rare : (rareDistances A).card≤1) :
    (units B o/units B o).card≤A.card := by
  have palette:=FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(rareDistances A).card+A.card/2 at palette
  have subPal : spectrum B⊆spectrum A := by
    intro d hd
    obtain ⟨⟨x,y⟩,off,atD⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,atD⟩
  have sc:=card_le_card subPal
  have cap:=quotient_card hr circle
  by_contra! too_large
  let m:=A.card/2
  have even : A.card=2*m := by dsimp [m];omega
  have tight : (spectrum A).card=m := by dsimp [m];omega
  obtain ⟨d,used,once⟩:=AngularChordMultiplicity.singleton_of_tight (by omega) even tight rare
  have improved:=AngularChordMultiplicity.quotient_card_of_singleton sub hr circle used once (by omega)
  omega

/-- A regular polygon with scale expressed as a nonzero complex unit.
The unit need not have norm one: its norm is the physical radius. -/
noncomputable def grid (m : ℕ) (hm : 0<m) (o : Plane) (u : ℂˣ) : Finset Plane :=
  polygonOf m hm (chart.symm o) (u:ℂ) u.ne_zero

theorem grid_card (m : ℕ) (hm : 0<m) (o : Plane) (u : ℂˣ) : (grid m hm o u).card=m :=
  polygonOf_card m hm _ _ _

theorem marked_coordinate {o x : Plane} (nz : relative o x≠0) :
    (encode o x:ℂ)=relative o x := by simp [encode,nz]

/-- Reading the m-th power loses exactly the choice of vertex in one regular
m-gon. The nonzero clause excludes the geometric center itself. -/
theorem grid_iff (m : ℕ) (hm : 0<m) (o : Plane) (u : ℂˣ) (x : Plane) :
    x∈grid m hm o u ↔ relative o x≠0 ∧ (encode o x)^m=u^m := by
  classical
  letI : NeZero m:=⟨hm.ne'⟩
  constructor
  · intro hx
    obtain ⟨v,_,rfl⟩:=mem_map.mp hx
    have coordinate : relative o (site m (chart.symm o) (u:ℂ) u.ne_zero v)=(u:ℂ)*rootValue v := by
      change chart.symm (chart (chart.symm o+(u:ℂ)*rootValue v))-chart.symm o=(u:ℂ)*rootValue v
      rw [chart.symm_apply_apply,add_sub_cancel_left]
    have nz : relative o (site m (chart.symm o) (u:ℂ) u.ne_zero v)≠0 :=
      coordinate.symm ▸ mul_ne_zero u.ne_zero (RegularRingCoordinates.root_ne_zero v)
    refine ⟨nz,Units.ext ?_⟩
    have power : (rootValue v)^m=1 := (mem_rootsOfUnity' m (v:ℂˣ)).mp v.property
    simp only [Units.val_pow_eq_pow_val,marked_coordinate nz,coordinate,mul_pow,power,mul_one]
  · rintro ⟨nz,power⟩
    let q:=encode o x/u
    have isRoot : q^m=1 := by dsimp only [q];rw [div_pow,power,div_self]
    let v : rootsOfUnity m ℂ:=⟨q,(mem_rootsOfUnity m q).mpr isRoot⟩
    refine mem_map.mpr ⟨v,mem_univ _,?_⟩
    change chart (chart.symm o+(u:ℂ)*(q:ℂ))=x
    have eq : (u:ℂ)*(q:ℂ)=relative o x := by
      rw [show (q:ℂ)=(encode o x:ℂ)/(u:ℂ) by dsimp only [q];rw [Units.val_div_eq_div_val],marked_coordinate nz]
      field_simp [u.ne_zero] <;> ring
    rw [eq]
    have cancel : chart.symm o+relative o x=chart.symm x := by dsimp only [relative];ring
    rw [cancel,chart.apply_symm_apply]

theorem coordinate_ne {B : Finset Plane} {o : Plane} {r : ℝ}
    (hr : 0<r) (circle : ∀x∈B,dist o x=r) {x : Plane} (hx : x∈B) : relative o x≠0 := by
  intro eq
  have h:=(relative_norm o x).trans (circle x hx)
  rw [eq,norm_zero] at h
  linarith


theorem spectrum_eq_of_quotients {B C : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀x∈C,dist o x=r) (sub : B⊆C)
    (quotients : units C o/units C o⊆units B o/units B o) : spectrum B=spectrum C := by
  have old_circle (x : Plane) (hx : x∈B) : dist o x=r := circle x (sub hx)
  apply subset_antisymm
  · intro d hd
    obtain ⟨⟨x,y⟩,off,atD⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,atD⟩
  · intro d hd
    obtain ⟨⟨x,y⟩,off,atD⟩:=mem_image.mp hd
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp off
    let q:=encode o x/encode o y
    have inside : q∈units C o/units C o :=
      mem_div.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,rfl⟩
    have q1 : q≠1 := by
      intro eq
      have same : encode o x=encode o y := div_eq_one.mp eq
      exact ne (relative_inj o (by simpa only [value hr circle hx,value hr circle hy] using
        congrArg (fun z : ℂˣ=>(z:ℂ)) same))
    have old:=(data_quotient hr old_circle (quotients inside)).2 q1
    change dist x y=d at atD
    have len : dist x y=r*‖(q:ℂ)-1‖ := by
      rw [←relative_chord o x y]
      have factor : relative o x-relative o y=((q:ℂ)-1)*relative o y := by
        dsimp only [q]
        rw [Units.val_div_eq_div_val,value hr circle hx,value hr circle hy]
        field_simp [coordinate_ne hr circle hy] <;> ring
      rw [factor,norm_mul,relative_norm,circle y hy,mul_comm]
    exact (len.symm.trans atD) ▸ old

end Erdos132.TwoPhaseCircle
#print axioms Erdos132.TwoPhaseCircle.order_le_ambient
#print axioms Erdos132.TwoPhaseCircle.grid_iff
#print axioms Erdos132.TwoPhaseCircle.spectrum_eq_of_quotients
