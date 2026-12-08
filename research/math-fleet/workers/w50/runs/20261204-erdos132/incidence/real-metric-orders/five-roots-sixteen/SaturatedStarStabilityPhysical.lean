import SaturatedStarStability

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Finset Erdos132.TwoRadiusDiameterObservers

/-- The error here uses twice the actual midpoint displacement for each segment. -/
theorem doubled_midpoint_error {k e : ℕ} (S : Finset Plane) (P Q : Plane)
    (Pmem : P∈S) (Qmem : Q∈S) (distinct : P≠Q)
    (diam : ∀p∈S,∀q∈S,dist p q≤dist P Q)
    (a : (Fin k × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pins : ∀t,a t≠P ∧ a t≠Q)
    (edge : ∀i,dist (a (i,false)) (a (i,true))=dist P Q)
    (palette : Finset ℝ) (size : palette.card≤k+e)
    (allowed : ∀t,dist (a t) P∈palette ∧ dist (a t) Q∈palette) :
    (∑i,dist (a (i,false)) (P+Q-a (i,true))^2) ≤ 2*(e:ℝ)*dist P Q^2 := by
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
  let B := (palette.image scale).filter (fun x=>0≤x ∧ x≤1)
  have bs : B.card≤k+e := (card_filter_le _ _).trans (card_image_le.trans size)
  have bbox : ∀x∈B,0≤x ∧ x≤1 := fun _ hx=>(mem_filter.mp hx).2
  have sq0 (p q : Point) : 0≤squareDist p q := by
    dsimp [squareDist]
    positivity
  have left (t) : leftRange (A t)∈B := by
    apply mem_filter.mpr
    refine ⟨?_,sq0 _ _,cap _ (amem t) _ L⟩
    change squareDist (f (a t)) leftPin∈palette.image scale
    rw [←fp,measure]
    exact mem_image.mpr ⟨_,(allowed t).1,rfl⟩
  have right (t) : rightRange (A t)∈B := by
    apply mem_filter.mpr
    refine ⟨?_,sq0 _ _,cap _ (amem t) _ R⟩
    change squareDist (f (a t)) rightPin∈palette.image scale
    rw [←fq,measure]
    exact mem_image.mpr ⟨_,(allowed t).2,rfl⟩
  have h := coordinate_stability U mi um bound B bs bbox (fun j=>left (j,b j)) (fun j=>right (j,b j))
    (fun j=>left (j,!(b j))) (fun j=>right (j,!(b j)))
  have error (x y : Plane) : sumSq (f x) (f y)=dist x (P+Q-y)^2/dist P Q^2 := by
    rw [sumSq_dist]
    change squareDist (f x) (-f y)=_
    rw [←reflect,measure]
  have term (i : Fin k) : sumSq (u i) (m i)=dist (a (i,false)) (P+Q-a (i,true))^2/dist P Q^2 := by
    dsimp only [u,m]
    cases hi : b i with
    | false => exact error _ _
    | true =>
      have comm (x y : Point) : sumSq x y=sumSq y x := by dsimp [sumSq]; ring
      rw [comm]
      exact error _ _
  simp_rw [term] at h
  rw [←sum_div] at h
  exact (div_le_iff₀ hd).mp h

/-- The sum of squared distances between the selected midpoints and the pin
midpoint is bounded by one half the squared diameter per extra spoke length. -/
theorem physical_stability {k e : ℕ} (S : Finset Plane) (P Q : Plane)
    (Pmem : P∈S) (Qmem : Q∈S) (distinct : P≠Q)
    (diam : ∀p∈S,∀q∈S,dist p q≤dist P Q)
    (a : (Fin k × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pins : ∀t,a t≠P ∧ a t≠Q)
    (edge : ∀i,dist (a (i,false)) (a (i,true))=dist P Q)
    (palette : Finset ℝ) (size : palette.card≤k+e)
    (allowed : ∀t,dist (a t) P∈palette ∧ dist (a t) Q∈palette) :
    (∑i,dist ((1/2:ℝ) • (a (i,false)+a (i,true))) ((1/2:ℝ) • (P+Q))^2)
       ≤ (e:ℝ)*dist P Q^2/2 := by
  have bound := doubled_midpoint_error S P Q Pmem Qmem distinct diam a inside pins edge palette size allowed
  have term (x y : Plane) : dist ((1/2:ℝ) • (x+y)) ((1/2:ℝ) • (P+Q))^2=
      (1/4:ℝ)*dist x (P+Q-y)^2 := by
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),
      dist_eq_norm,show x-(P+Q-y)=x+y-(P+Q) by abel]
    ring
  simp_rw [term]
  rw [←mul_sum]
  linarith only [bound]

end Erdos132.SaturatedDiameterStar
#print axioms Erdos132.SaturatedDiameterStar.physical_stability
