import CircumcenterField
import SubfieldCenters

namespace Erdos132.DistanceFieldGenerators

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.CircumcenterField (locus values)
open Erdos132.PlanarGram (sqDist sqDist_coords)
open Erdos132.SubfieldCenters (orient center_mem_of_differences)
open Erdos132.TwoRingGeometry (spectrum)
open scoped Classical

noncomputable def squares (A : Finset Plane) : Finset ℝ :=
  (spectrum A).image (fun d => d^2)

theorem square_mem {A : Finset Plane} {x y : Plane} (hx : x ∈ A) (hy : y ∈ A)
    (K : Subfield ℝ) (h : (squares A : Set ℝ) ⊆ K) : sqDist x y ∈ K := by
  by_cases same : x=y
  · simpa [same,PlanarGram.sqDist] using K.zero_mem
  · apply h
    exact mem_image.mpr ⟨dist x y,mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,same⟩,rfl⟩,rfl⟩

private theorem anchor_coords {B : Finset Plane} {K : Subfield ℝ}
    (all : (values B : Set ℝ) ⊆ K) (x : Plane) (hx : x ∈ B) : x ∈ locus K :=
  ⟨all (mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩)),
    all (mem_union_right _ (mem_image.mpr ⟨x,hx,rfl⟩))⟩

/-- On a line, two anchored sites suffice. Add the quarter-turn of b about a
as an auxiliary third reference; its distance difference is constant on the line. -/
private theorem collinear_coords (K : Subfield ℝ) {a b x : Plane} (ab : a ≠ b)
    (ak : a ∈ locus K) (bk : b ∈ locus K) (line : orient a b x = 0)
    (sab : sqDist a b ∈ K) (diff : sqDist x a - sqDist x b ∈ K) : x ∈ locus K := by
  let c : Plane := WithLp.toLp 2 ![a 0-(b 1-a 1),a 1+(b 0-a 0)]
  have ck : c ∈ locus K := ⟨K.sub_mem ak.1 (K.sub_mem bk.2 ak.2),
    K.add_mem ak.2 (K.sub_mem bk.1 ak.1)⟩
  have turn : orient a b c = sqDist a b := by
    rw [sqDist_coords]
    change (b 0-a 0)*((a 1+(b 0-a 0))-a 1)-(b 1-a 1)*((a 0-(b 1-a 1))-a 0) = _
    ring
  have constant : sqDist x a - sqDist x c = -sqDist a b := by
    simp only [sqDist_coords]
    change (x 0-a 0)^2+(x 1-a 1)^2-((x 0-(a 0-(b 1-a 1)))^2+(x 1-(a 1+(b 0-a 0)))^2) = _
    dsimp only [orient] at line
    linear_combination 2*line
  exact center_mem_of_differences K x a b c ak bk ck diff (by rw [constant]; exact K.neg_mem sab)
    (by rw [turn]; exact (PlanarGram.sqDist_pos ab).ne')

/-- At most three actual sites, together with all squared distance values,
generate both coordinates of every site. All configurations are admitted. -/
theorem anchors (A : Finset Plane) :
    ∃ B : Finset Plane, B ⊆ A ∧ B.card ≤ 3 ∧ ∀ K : Subfield ℝ,
      (values B : Set ℝ) ⊆ K → (squares A : Set ℝ) ⊆ K → ∀ x ∈ A, x ∈ locus K := by
  classical
  by_cases small : A.card ≤ 1
  · exact ⟨A,fun _ h => h,by omega,fun _ h _ => anchor_coords h⟩
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (by omega : 1 < A.card)
  by_cases full : ∃ c ∈ A, orient a b c ≠ 0
  · obtain ⟨c,hc,straight⟩ := full
    refine ⟨{a,b,c},insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)),card_le_three,?_⟩
    intro K coords lens x hx
    exact center_mem_of_differences K x a b c (anchor_coords coords a (by simp))
      (anchor_coords coords b (by simp)) (anchor_coords coords c (by simp))
      (K.sub_mem (square_mem hx ha K lens) (square_mem hx hb K lens))
      (K.sub_mem (square_mem hx ha K lens) (square_mem hx hc K lens)) straight
  · refine ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),(by have h := card_le_two (a:=a) (b:=b); omega),?_⟩
    intro K coords lens x hx
    apply collinear_coords K ab (anchor_coords coords a (by simp)) (anchor_coords coords b (by simp))
      (not_not.mp (fun bad => full ⟨x,hx,bad⟩)) (square_mem ha hb K lens)
      (K.sub_mem (square_mem hx ha K lens) (square_mem hx hb K lens))

theorem contains_values {A : Finset Plane} {K : Subfield ℝ}
    (h : ∀ x ∈ A, x ∈ locus K) : (values A : Set ℝ) ⊆ K := by
  intro t ht
  rcases mem_union.mp ht with f|g
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp f
    exact (h x hx).1
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp g
    exact (h x hx).2

/-- The coordinate field has a generating set with at most six more scalars
than the number of distinct distances. Squaring each distance keeps every
generator inside the original coordinate field. -/
theorem scalar_generators (A : Finset Plane) :
    ∃ S : Finset ℝ, S.card ≤ (spectrum A).card + 6 ∧
      Subfield.closure (values A : Set ℝ) = Subfield.closure (S : Set ℝ) := by
  classical
  obtain ⟨B,sub,three,generate⟩ := anchors A
  let S := values B ∪ squares A
  have count := card_union_le (values B) (squares A)
  have anchors_count := CircumcenterField.values_card B
  have q : (squares A).card ≤ (spectrum A).card := card_image_le
  refine ⟨S,(by dsimp only [S]; omega),le_antisymm ?_ ?_⟩
  · apply Subfield.closure_le.mpr
    apply contains_values
    apply generate (Subfield.closure (S : Set ℝ))
    · exact fun t ht => Subfield.subset_closure (mem_union_left _ ht)
    · exact fun t ht => Subfield.subset_closure (mem_union_right _ ht)
  · apply Subfield.closure_le.mpr
    let F := Subfield.closure (values A : Set ℝ)
    have all (x : Plane) (hx : x ∈ A) : x ∈ locus F := anchor_coords Subfield.subset_closure x hx
    intro t ht
    rcases mem_union.mp ht with anchor|length
    · exact contains_values (fun x hx => all x (sub hx)) anchor
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp length
      obtain ⟨⟨x,y⟩,off,rfl⟩ := mem_image.mp hd
      have pair := mem_offDiag.mp off
      have xk := all x pair.1
      have yk := all y pair.2.1
      change sqDist x y ∈ F
      rw [sqDist_coords]
      exact F.add_mem (F.pow_mem (F.sub_mem xk.1 yk.1) 2) (F.pow_mem (F.sub_mem xk.2 yk.2) 2)

end Erdos132.DistanceFieldGenerators
#print axioms Erdos132.DistanceFieldGenerators.anchors
#print axioms Erdos132.DistanceFieldGenerators.scalar_generators
