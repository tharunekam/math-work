import CircumcenterFieldLinear
import CircumcenterReconstruction
import PlanarGram

namespace Erdos132.CircumcenterField

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.CircumcenterReconstruction (Closed)
open Erdos132.PopularCircumcenters (popular centers)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Cartesian points defined over the given subfield of the reals. -/
def locus (K : Subfield ℝ) : Set Plane := {x | x 0 ∈ K ∧ x 1 ∈ K}

private noncomputable def delta (a b : Plane) (i : Fin 2) := 2 * (b i - a i)
private noncomputable def rhs (a b : Plane) := (b 0)^2 + (b 1)^2 - ((a 0)^2 + (a 1)^2)

private theorem bisector (a b x : Plane) :
    dist a x = dist b x ↔ delta a b 0 * x 0 + delta a b 1 * x 1 = rhs a b := by
  have pa := PlanarGram.sqDist_coords a x
  have pb := PlanarGram.sqDist_coords b x
  change dist a x ^ 2 = _ at pa
  change dist b x ^ 2 = _ at pb
  dsimp only [delta,rhs]
  constructor
  · intro same
    rw [same] at pa
    nlinarith only [pa,pb]
  · intro line
    have sq : dist a x ^ 2 = dist b x ^ 2 := by nlinarith only [line,pa,pb]
    nlinarith only [sq,(dist_nonneg : 0 ≤ dist a x),(dist_nonneg : 0 ≤ dist b x)]

private theorem rhs_mem {K : Subfield ℝ} {a b : Plane} (ha : a ∈ locus K) (hb : b ∈ locus K) :
    rhs a b ∈ K := K.sub_mem (K.add_mem (K.pow_mem hb.1 2) (K.pow_mem hb.2 2))
      (K.add_mem (K.pow_mem ha.1 2) (K.pow_mem ha.2 2))

/-- Every real subfield is closed under circumcenters of three distinct
Cartesian points. This uses rational operations and does not adjoin a radius. -/
theorem closed_locus (K : Subfield ℝ) : Closed (locus K) := by
  classical
  intro S three coords x r circle
  obtain ⟨a,b,c,ab,_,_,hS⟩ := card_eq_three.mp three
  subst S
  have ha : a ∈ ({a,b,c} : Finset Plane) := by simp
  have hb : b ∈ ({a,b,c} : Finset Plane) := by simp
  have hc : c ∈ ({a,b,c} : Finset Plane) := by simp
  have ak := coords a ha
  have bk := coords b hb
  have ck := coords c hc
  have row_ne : delta a b 0 ≠ 0 ∨ delta a b 1 ≠ 0 := by
    by_contra! both
    obtain ⟨h₀,h₁⟩ := both
    dsimp only [delta] at h₀ h₁
    apply ab
    ext i
    fin_cases i
    · change a 0 = b 0
      linarith only [h₀]
    · change a 1 = b 1
      linarith only [h₁]
  have two : (2 : ℝ) ∈ K := by
    convert K.add_mem K.one_mem K.one_mem using 1 <;> norm_num
  apply CircumcenterFieldLinear.unique_solution K
    (K.mul_mem two (K.sub_mem bk.1 ak.1)) (K.mul_mem two (K.sub_mem bk.2 ak.2))
    (K.mul_mem two (K.sub_mem ck.1 ak.1)) (K.mul_mem two (K.sub_mem ck.2 ak.2))
    (rhs_mem ak bk) (rhs_mem ak ck) row_ne
    ((bisector a b x).mp ((circle a ha).trans (circle b hb).symm))
    ((bisector a c x).mp ((circle a ha).trans (circle c hc).symm))
  intro u v first second
  let y : Plane := WithLp.toLp 2 ![u,v]
  have yb : dist a y = dist b y := (bisector a b y).mpr first
  have yc : dist a y = dist c y := (bisector a c y).mpr second
  have same : y = x := CircumcenterReconstruction.unique_center three (x:=y) (z:=x)
    (r:=dist a y) (t:=r) (by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · rfl
      · exact yb.symm
      · exact yc.symm) circle
  exact ⟨congrArg (fun p : Plane => p 0) same,congrArg (fun p : Plane => p 1) same⟩

/-- Coordinates of the retained sites generate every coordinate of A under
field operations, simultaneously for every real subfield. -/
theorem generators (A : Finset Plane) :
    ∃ E : Finset Plane, E ⊆ centers A (popular A) ∧ (centers A (popular A)).card ≤ 4*E.card ∧
      ∀ K : Subfield ℝ, (∀ y ∈ A \ E, y ∈ locus K) → ∀ y ∈ A, y ∈ locus K := by
  obtain ⟨E,sub,cost,closure⟩ := CircumcenterReconstruction.erase_and_recover A
  exact ⟨E,sub,cost,fun K seed => closure _ (closed_locus K) seed⟩

/-- All scalar coordinates occurring among a finite set of points. -/
noncomputable def values (A : Finset Plane) : Finset ℝ :=
  A.image (fun x => x 0) ∪ A.image (fun x => x 1)

theorem values_card (A : Finset Plane) : (values A).card ≤ 2*A.card := by
  apply (Finset.card_union_le _ _).trans
  have first := Finset.card_image_le (s:=A) (f:=fun x : Plane => x 0)
  have second := Finset.card_image_le (s:=A) (f:=fun x : Plane => x 1)
  omega

private theorem values_in (A : Finset Plane) (K : Subfield ℝ) :
    (↑(values A) : Set ℝ) ⊆ K ↔ ∀ x ∈ A, x ∈ locus K := by
  constructor
  · intro h x hx
    exact ⟨h (mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩)),
      h (mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩))⟩
  · intro h d hd
    rcases mem_union.mp hd with first|second
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp first
      exact (h x hx).1
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp second
      exact (h x hx).2

/-- A single set of scalar generators suffices for the whole coordinate
field. Its integer size bound charges at least two scalar slots per erasure. -/
theorem coordinate_field (A : Finset Plane) :
    ∃ E : Finset Plane, E ⊆ A ∧ (centers A (popular A)).card ≤ 4*E.card ∧
      (values (A \ E)).card + 2*E.card ≤ 2*A.card ∧
      Subfield.closure (values A : Set ℝ) = Subfield.closure (values (A \ E) : Set ℝ) := by
  obtain ⟨E,within,cost,gen⟩ := generators A
  have sub : E ⊆ A := within.trans (filter_subset _ _)
  have partition := card_sdiff_add_card_eq_card sub
  have small := values_card (A \ E)
  refine ⟨E,sub,cost,(by omega),le_antisymm ?_ ?_⟩
  · apply Subfield.closure_le.mpr
    apply (values_in A _).mpr
    exact gen _ ((values_in (A \ E) _).mp Subfield.subset_closure)
  · apply Subfield.closure_le.mpr
    apply (values_in (A \ E) _).mpr
    have all := (values_in A _).mp (Subfield.subset_closure (s:=(values A : Set ℝ)))
    exact fun x hx => all x (mem_sdiff.mp hx).1

end Erdos132.CircumcenterField
#print axioms Erdos132.CircumcenterField.closed_locus
#print axioms Erdos132.CircumcenterField.generators
#print axioms Erdos132.CircumcenterField.coordinate_field
