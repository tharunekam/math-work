import DiameterStarMirrorRows

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Finset Erdos132.TwoRadiusDiameterObservers

/-- If each terminal of a physical diameter sees at most k ordinary lengths
on k further diameter pairs, every other endpoint has a distinct twin with
the very same two ordinary distances to the distinguished terminals. A twin
is its Euclidean mirror across the pin line. The palettes may differ. -/
theorem physical_mirror_twins {k : ℕ} (S : Finset Plane) (P Q : Plane)
    (Pmem : P∈S) (Qmem : Q∈S) (distinct : P≠Q)
    (diam : ∀p∈S,∀q∈S,dist p q≤dist P Q)
    (a : (Fin k × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pins : ∀t,a t≠P ∧ a t≠Q)
    (edge : ∀i,dist (a (i,false)) (a (i,true))=dist P Q)
    (leftPalette rightPalette : Finset ℝ) (leftSize : leftPalette.card≤k) (rightSize : rightPalette.card≤k)
    (allowed : ∀t,dist (a t) P∈leftPalette ∧ dist (a t) Q∈rightPalette) :
    ∀t,∃s,s≠t ∧ dist (a t) P=dist (a s) P ∧ dist (a t) Q=dist (a s) Q := by
  classical
  obtain ⟨f,fi,fp,fq,measure,reflect⟩ := native_chart P Q distinct
  let T := S.image f
  let A : (Fin k × Bool) ↪ Point := a.trans ⟨f,fi⟩
  have mem {x : Plane} (hx : x∈S) : f x∈T := mem_image.mpr ⟨x,hx,rfl⟩
  have L : leftPin∈T := fp ▸ mem Pmem
  have R : rightPin∈T := fq ▸ mem Qmem
  have hd : 0<dist P Q^2 := pow_pos (dist_pos.mpr distinct) 2
  have cap : ∀x∈T,∀y∈T,squareDist x y≤1 := by
    intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    rw [measure]
    apply (div_le_one hd).mpr
    have d := diam v hv w hw
    nlinarith [mul_nonneg (sub_nonneg.mpr d)
      (add_nonneg (dist_nonneg : 0≤dist P Q) (dist_nonneg : 0≤dist v w))]
  have amem (t) : A t∈T := mem (inside t)
  have separate (t) : A t≠leftPin ∧ A t≠rightPin :=
    ⟨fun h=>(pins t).1 (fi (h.trans fp.symm)),fun h=>(pins t).2 (fi (h.trans fq.symm))⟩
  have dia (i) : squareDist (A (i,false)) (A (i,true))=1 := by
    change squareDist (f (a (i,false))) (f (a (i,true)))=1
    rw [measure,edge,div_self hd.ne']
  obtain ⟨b,sides⟩ := oriented_indices T L R cap A amem separate dia
  let u (i : Fin k) := A (i,b i)
  let m (i : Fin k) := A (i,!(b i))
  have lens (t) := interior (separate t).1 (separate t).2 (cap _ (amem t) _ L) (cap _ (amem t) _ R)
  have um (i) : squareDist (u i) (m i)=1 := by
    dsimp [u,m]
    cases e : b i with
    | false => exact dia i
    | true => exact (square_comm _ _).trans (dia i)
  have bound (i j) : squareDist (u i) (m j)≤1 := cap _ (amem _) _ (amem _)
  have U : Facing u m :=
    ⟨fun i=>lens (i,b i),fun i=>lens (i,!(b i)),fun i=>(sides i).1,fun i=>(sides i).2,
      fun i j h=>congrArg Prod.fst (A.injective h),fun i j=> (bound i j).trans_eq (um j).symm⟩
  have mi : Function.Injective m := fun i j h=>congrArg Prod.fst (A.injective h)
  let scale := fun r : ℝ=>r^2/dist P Q^2
  let BL := leftPalette.image scale
  let BR := rightPalette.image scale
  have lsize : BL.card≤k := (Finset.card_image_le : BL.card≤leftPalette.card).trans leftSize
  have rsize : BR.card≤k := (Finset.card_image_le : BR.card≤rightPalette.card).trans rightSize
  have lval (t) : leftRange (A t)=scale (dist (a t) P) := by
    change squareDist (f (a t)) leftPin=_
    rw [←fp,measure]
  have rval (t) : rightRange (A t)=scale (dist (a t) Q) := by
    change squareDist (f (a t)) rightPin=_
    rw [←fq,measure]
  have left (t) : leftRange (A t)∈BL := (lval t).symm ▸ mem_image_of_mem scale (allowed t).1
  have right (t) : rightRange (A t)∈BR := (rval t).symm ▸ mem_image_of_mem scale (allowed t).2
  have result := mirror_rows_of_separate_palettes U mi um bound BL BR lsize rsize
    (fun i=>left (i,b i)) (fun i=>right (i,b i)) (fun i=>left (i,!(b i))) (fun i=>right (i,!(b i)))
  have unscale {c d : ℝ} (c0 : 0≤c) (d0 : 0≤d) (eq : scale c=scale d) : c=d := by
    change c^2/dist P Q^2=d^2/dist P Q^2 at eq
    have sq := congrArg (fun z : ℝ=>z*dist P Q^2) eq
    simp only [div_mul_cancel₀ _ hd.ne'] at sq
    simpa only [Real.sqrt_sq c0,Real.sqrt_sq d0] using congrArg Real.sqrt sq
  have twins (t s : Fin k × Bool) (off : (A t).2≠0) (reflects : acrossDiameter (A t)=A s) :
      s≠t ∧ dist (a t) P=dist (a s) P ∧ dist (a t) Q=dist (a s) Q := by
    have leq := congrArg leftRange reflects
    have req := congrArg rightRange reflects
    rw [across_left,lval,lval] at leq
    rw [across_right,rval,rval] at req
    refine ⟨?_,unscale dist_nonneg dist_nonneg leq,unscale dist_nonneg dist_nonneg req⟩
    intro st
    rw [st] at reflects
    have y := congrArg Prod.snd reflects
    change -(A t).2=(A t).2 at y
    exact off (by linarith)
  rintro ⟨i,c⟩
  by_cases e : c=b i
  · subst c
    obtain ⟨j,h⟩ := result.1 i
    exact ⟨(j,!(b j)),twins (i,b i) (j,!(b j)) (ne_of_gt (sides i).1) h⟩
  · have e' : c= !(b i) := by cases c <;> cases h : b i <;> simp_all
    subst c
    obtain ⟨j,h⟩ := result.2 i
    exact ⟨(j,b j),twins (i,!(b i)) (j,b j) (ne_of_lt (sides i).2) h⟩

end Erdos132.SaturatedDiameterStar
#print axioms Erdos132.SaturatedDiameterStar.physical_mirror_twins
