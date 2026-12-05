import RamifiedPinnedCounting
import ContractedRationalGraph

namespace Erdos132.ContractedRationalGraph

open Finset Erdos132.PlanarGram
open Erdos132.RamifiedPinned (neighbors multiplicity_le_of_degree)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- A metric realization of a rational graph with p-integral slopes has at
most two sites at any given distance from each occupied center, whenever its
vertical squared coefficient is p-adically contracted at an odd prime. -/
theorem metric_degree (hp : 2 < p) (A : Finset Plane) (D : ℚ) (hD : padicNorm p D < 1)
    (scale : ℝ) (hs : 0 < scale) (mark : Plane → ℚ × ℚ)
    (slope : ∀ x ∈ A, ∀ y ∈ A, IntegralSlope p (mark x) (mark y))
    (metric : ∀ x ∈ A, ∀ y ∈ A, (radius D (mark x) (mark y) : ℝ) = scale*(dist x y)^2)
    (o : Plane) (ho : o ∈ A) (d : ℝ) : (neighbors A o d).card ≤ 2 := by
  classical
  have inject (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) (ne : x ≠ y) :
      (mark x).1 ≠ (mark y).1 := by
    intro same
    obtain ⟨m,_,hm⟩ := slope x hx y hy
    have v : (mark x).2-(mark y).2=0 := by rw [hm,same,sub_self,mul_zero]
    have z : radius D (mark x) (mark y)=0 := by
      unfold radius
      rw [same,sub_self,v]
      ring
    have h := metric x hx y hy
    rw [z,Rat.cast_zero] at h
    exact (mul_ne_zero hs.ne' (pow_ne_zero 2 (dist_pos.mpr ne).ne')) h.symm
  by_contra! many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
  obtain ⟨ha,ao,da⟩ := mem_filter.mp ha
  obtain ⟨hb,_,db⟩ := mem_filter.mp hb
  obtain ⟨hc,_,dc⟩ := mem_filter.mp hc
  have eqr (x : Plane) (hx : x ∈ A) (dx : dist x o = d) :
      radius D (mark a) (mark o)=radius D (mark x) (mark o) := by
    apply Rat.cast_injective (α:=ℝ)
    rw [metric a ha o ho,metric x hx o ho,da,dx]
  exact three_impossible hp hD (mark o) (mark a) (mark b) (mark c)
    (inject a ha o ho ao) (inject a ha b hb ab) (inject a ha c hc ac) (inject b hb c hc bc)
    (slope a ha o ho) (slope b hb o ho) (slope c hc o ho)
    (slope a ha b hb) (slope a ha c hc) (slope b hb c hc) (eqr b hb db) (eqr c hc dc)

private theorem all_rare_of_degree (A : Finset Plane)
    (deg : ∀ o ∈ A, ∀ d, (neighbors A o d).card ≤ 2) :
    rareDistances A=A.offDiag.image (fun pair => dist pair.1 pair.2) ∧
    A.card-1 ≤ 2*(rareDistances A).card := by
  classical
  have all : rareDistances A=A.offDiag.image (fun pair => dist pair.1 pair.2) := by
    apply Subset.antisymm (filter_subset _ _)
    intro r hr
    exact mem_filter.mpr ⟨hr,Erdos132.CollinearRare.realized_pos hr,
      multiplicity_le_of_degree A r (fun x hx => deg x hx r)⟩
  refine ⟨all,?_⟩
  rcases A.eq_empty_or_nonempty with empty | ⟨o,ho⟩
  · simp [empty]
  let B := A.erase o
  calc
    A.card-1 = B.card := (card_erase_of_mem ho).symm
    _ = ∑ d ∈ rareDistances A, (B.filter fun y => dist y o=d).card :=
      card_eq_sum_card_fiberwise (f:=fun y => dist y o) (by
        intro y hy
        rw [all]
        exact mem_image.mpr ⟨(y,o),mem_offDiag.mpr ⟨(mem_erase.mp hy).2,ho,(mem_erase.mp hy).1⟩,rfl⟩)
    _ ≤ ∑ _ ∈ rareDistances A, 2 := by
      apply sum_le_sum
      intro d _
      refine le_trans ?_ (deg o ho d)
      apply card_le_card
      intro y hy
      obtain ⟨he,e⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_erase.mp he).2,(mem_erase.mp he).1,e⟩
    _ = 2*(rareDistances A).card := by simp [Nat.mul_comm]

noncomputable def graph (D : ℚ) (f : ℚ → ℚ) (x : ℚ) : Plane :=
  !₂[(x:ℝ),Real.sqrt (D:ℝ)*(f x:ℝ)]

private theorem graph_injective (D : ℚ) (f : ℚ → ℚ) : Function.Injective (graph D f) := by
  intro x y e
  have first := congrArg (fun z : Plane => z 0) e
  have h : (x:ℝ)=(y:ℝ) := by simpa [graph] using first
  exact_mod_cast h

private theorem graph_radius (D : ℚ) (nn : 0≤D) (f : ℚ → ℚ) (x y : ℚ) :
    (radius D (x,f x) (y,f y) : ℝ)=(dist (graph D f x) (graph D f y))^2 := by
  have coord : (dist (graph D f x) (graph D f y))^2 =
      ((graph D f x) 0-(graph D f y) 0)^2+((graph D f x) 1-(graph D f y) 1)^2 :=
    sqDist_coords _ _
  rw [coord]
  simp [graph,radius]
  linear_combination -((f x:ℝ)-(f y:ℝ))^2 * Real.sq_sqrt (show 0≤(D:ℝ) by exact_mod_cast nn)

/-- Every Euclidean distance is rare on a finite graph of p-adic integral
secants, with a contracted vertical squared metric coefficient. The family
includes arbitrary finite domains, unrestricted heights, and p=3. -/
theorem graph_all_rare (hp : 2 < p) (D : ℚ) (nn : 0≤D) (hD : padicNorm p D < 1)
    (T : Finset ℚ) (f : ℚ → ℚ)
    (lip : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → padicNorm p ((f i-f j)/(i-j)) ≤ 1) :
    let A := T.image (graph D f)
    rareDistances A=A.offDiag.image (fun pair => dist pair.1 pair.2) ∧
    A.card-1 ≤ 2*(rareDistances A).card := by
  classical
  let inv := Function.invFun (graph D f)
  have recover (i : ℚ) : inv (graph D f i)=i := Function.leftInverse_invFun (graph_injective D f) i
  let mark := fun z : Plane => (inv z,f (inv z))
  apply all_rare_of_degree
  intro o ho d
  apply metric_degree hp _ D hD 1 zero_lt_one mark _ _ o ho d
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    change IntegralSlope p (inv (graph D f i),f (inv (graph D f i)))
      (inv (graph D f j),f (inv (graph D f j)))
    rw [recover,recover]
    by_cases e : i=j
    · subst j
      exact ⟨0,by simp,by simp⟩
    · refine ⟨(f i-f j)/(i-j),lip i hi j hj e,?_⟩
      change f i-f j=(f i-f j)/(i-j)*(i-j)
      field_simp [sub_ne_zero.mpr e]
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    simpa only [mark,recover,one_mul] using graph_radius D nn f i j

end Erdos132.ContractedRationalGraph

#print axioms Erdos132.ContractedRationalGraph.metric_degree
#print axioms Erdos132.ContractedRationalGraph.graph_all_rare
