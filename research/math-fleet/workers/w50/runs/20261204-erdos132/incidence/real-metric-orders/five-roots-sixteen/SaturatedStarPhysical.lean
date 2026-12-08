import SaturatedStarMidpoints

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Finset Erdos132.TwoRadiusDiameterObservers

/-- Any matching of k further global diameters whose spokes to both endpoints
of a fixed diameter occupy at most k values is concentric with that diameter. -/
theorem physical {k : ℕ} (S : Finset Plane) (P Q : Plane)
    (Pmem : P∈S) (Qmem : Q∈S) (distinct : P≠Q)
    (diam : ∀p∈S,∀q∈S,dist p q≤dist P Q)
    (a : (Fin k × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pins : ∀t,a t≠P ∧ a t≠Q)
    (edge : ∀i,dist (a (i,false)) (a (i,true))=dist P Q)
    (palette : Finset ℝ) (size : palette.card≤k)
    (allowed : ∀t,dist (a t) P∈palette ∧ dist (a t) Q∈palette) :
    ∀i,a (i,true)=P+Q-a (i,false) := by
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
  let B := palette.image scale
  have bs : B.card≤k := (Finset.card_image_le : B.card≤palette.card).trans size
  have left (t) : leftRange (A t)∈B := by
    change squareDist (f (a t)) leftPin∈B
    rw [←fp,measure]
    exact mem_image.mpr ⟨_,(allowed t).1,rfl⟩
  have right (t) : rightRange (A t)∈B := by
    change squareDist (f (a t)) rightPin∈B
    rw [←fq,measure]
    exact mem_image.mpr ⟨_,(allowed t).2,rfl⟩
  intro i
  have h := antipodal U mi um bound B bs (fun j=>left (j,b j)) (fun j=>right (j,b j))
    (fun j=>left (j,!(b j))) (fun j=>right (j,!(b j))) i
  apply fi
  rw [reflect]
  change A (i,true)=turn (A (i,false))
  dsimp only [u,m] at h
  cases e : b i with
  | false => simpa only [e,Bool.not_false] using h
  | true =>
    have rev : A (i,false)=turn (A (i,true)) := by simpa only [e,Bool.not_true] using h
    simpa only [turn_involution] using (congrArg turn rev).symm

end Erdos132.SaturatedDiameterStar

#print axioms Erdos132.SaturatedDiameterStar.physical
