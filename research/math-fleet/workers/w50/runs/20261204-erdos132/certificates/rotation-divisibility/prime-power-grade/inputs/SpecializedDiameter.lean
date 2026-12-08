import CongruenceDiameter

namespace Erdos132.SpecializedDiameter

open Finset DiameterArc
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- Length d is measured in the original set. Its images attain the common upper bound
D for all distances within individual planar charts. Images from different blocks may coincide. -/
theorem transferred_bound {ι : Type*} (A : Finset Plane) (tag : Plane → ι) (f : Plane → Plane)
    (d D : ℝ) (pos : 0 < D)
    (inj : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → f x = f y → x = y)
    (upper : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → dist (f x) (f y) ≤ D)
    (hit : ∀ x ∈ A, ∀ y ∈ A, dist x y = d → tag x = tag y ∧ dist (f x) (f y) = D) :
    pairMultiplicity A d ≤ A.card := by
  classical
  let C (i : ι) := A.filter (fun x => tag x = i)
  let I := A.image tag
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  let T (i : ι) := E.filter (fun p => tag p.1 = i)
  have facts {i : ι} {p : Plane × Plane} (h : p ∈ T i) :
      p.1 ∈ C i ∧ p.2 ∈ C i ∧ p.1 ≠ p.2 ∧ dist (f p.1) (f p.2) = D := by
    obtain ⟨he,hi⟩ := mem_filter.mp h
    obtain ⟨off,hd⟩ := mem_filter.mp he
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
    obtain ⟨eq,hD⟩ := hit _ hx _ hy hd
    exact ⟨mem_filter.mpr ⟨hx,hi⟩,mem_filter.mpr ⟨hy,eq.symm.trans hi⟩,ne,hD⟩
  have bound (i : ι) : (T i).card ≤ 2*(C i).card := by
    let B := (C i).image f
    have within {x y : Plane} (hx : x ∈ C i) (hy : y ∈ C i) : tag x = tag y :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have one {x y : Plane} (hx : x ∈ C i) (hy : y ∈ C i) (eq : f x = f y) : x = y :=
      inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (within hx hy) eq
    have compare : (T i).card ≤ (B.offDiag.filter (fun p => dist p.1 p.2 = D)).card := by
      apply card_le_card_of_injOn (fun p : Plane × Plane => (f p.1,f p.2))
      · intro p hp
        obtain ⟨x,y,ne,hD⟩ := facts hp
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ x,mem_image_of_mem _ y,
          fun e => ne (one x y e)⟩,hD⟩
      · intro p hp q hq eq
        obtain ⟨px,py,_,_⟩ := facts hp
        obtain ⟨qx,qy,_,_⟩ := facts hq
        exact Prod.ext (one px qx (congrArg Prod.fst eq)) (one py qy (congrArg Prod.snd eq))
    have geom := diameter_edges B D pos (by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact upper a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (within ha hb))
    exact compare.trans (geom.trans (Nat.mul_le_mul_left 2 card_image_le))
  have classes : A.card = ∑ i ∈ I, (C i).card := card_eq_sum_card_image tag A
  have total : E.card ≤ 2*A.card := calc
    _ = ∑ i ∈ I, (T i).card := card_eq_sum_card_fiberwise
      (fun e he => mem_image_of_mem tag (mem_offDiag.mp (mem_filter.mp he).1).1)
    _ ≤ ∑ i ∈ I, 2*(C i).card := sum_le_sum (fun i _ => bound i)
    _ = 2 * ∑ i ∈ I, (C i).card := by rw [mul_sum]
    _ = _ := by rw [←classes]
  exact Nat.div_le_of_le_mul total

/-- The unique original rare label bounds every surviving distance in the new charts.
The anchor edge has original and chart length 1. -/
theorem gap {ι : Type*} (A : Finset Plane) (tag : Plane → ι) (f : Plane → Plane)
    (inj : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → f x = f y → x = y)
    (copies : ∀ x ∈ A, ∀ y ∈ A, ∀ a ∈ A, ∀ b ∈ A, x ≠ y →
      dist a b = dist x y → tag x = tag y →
      tag a = tag b ∧ dist (f a) (f b) = dist (f x) (f y))
    (anchor : ∃ x ∈ A, ∃ y ∈ A, dist x y = 1 ∧ tag x = tag y ∧ dist (f x) (f y) = 1)
    (oneRare : (1:ℝ) ∈ rareDistances A) (few : (rareDistances A).card ≤ 1) :
    ∀ a ∈ A, ∀ b ∈ A, tag a = tag b → dist (f a) (f b) ≤ 1 := by
  classical
  obtain ⟨u,hu,v,hv,uv,tuv,fuv⟩ := anchor
  let pairs := A.offDiag.filter (fun p => tag p.1 = tag p.2)
  let scale (p : Plane × Plane) := dist (f p.1) (f p.2)
  let sizes := pairs.image scale
  have une : u ≠ v := by intro e; rw [e,dist_self] at uv; norm_num at uv
  have unit : (1:ℝ) ∈ sizes := mem_image.mpr
    ⟨(u,v),mem_filter.mpr ⟨mem_offDiag.mpr ⟨hu,hv,une⟩,tuv⟩,fuv⟩
  let D := sizes.max' ⟨1,unit⟩
  have memD : D ∈ sizes := max'_mem _ _
  have pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max' _ _ unit)
  obtain ⟨⟨x,y⟩,inside,hD⟩ := mem_image.mp memD
  obtain ⟨off,shared⟩ := mem_filter.mp inside
  obtain ⟨xa,ya,ne⟩ := mem_offDiag.mp off
  have upper (a : Plane) (ha : a ∈ A) (b : Plane) (hb : b ∈ A) (ht : tag a = tag b) :
      dist (f a) (f b) ≤ D := by
    by_cases ab : a = b
    · simpa [ab] using pos.le
    apply le_max' sizes
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ha,hb,ab⟩,ht⟩,rfl⟩
  have bound := transferred_bound A tag f (dist x y) D pos inj upper (by
    intro a ha b hb eq
    obtain ⟨t,c⟩ := copies x xa y ya a ha b hb ne eq shared
    exact ⟨t,c.trans hD⟩)
  have realized : dist x y ∈ A.offDiag.image (fun p => dist p.1 p.2) :=
    mem_image.mpr ⟨(x,y),off,rfl⟩
  have rare : dist x y ∈ rareDistances A :=
    mem_filter.mpr ⟨realized,CollinearRare.realized_pos realized,bound⟩
  have original : dist x y = 1 := card_le_one.mp few _ rare _ oneRare
  have applied := (copies x xa y ya u hu v hv ne (uv.trans original.symm) shared).2
  have same : D = 1 := hD.symm.trans (applied.symm.trans fuv)
  intro a ha b hb ht
  simpa only [←same] using upper a ha b hb ht

#print axioms transferred_bound
#print axioms gap

end Erdos132.SpecializedDiameter
