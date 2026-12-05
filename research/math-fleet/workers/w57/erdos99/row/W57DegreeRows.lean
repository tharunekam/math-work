import W57LocalizedRows
import W57GraphBall

/-! Row counts and diameter chords in triangle-free optimizers of bounded contact degree. -/

open Set Metric EuclideanGeometry
open scoped Classical
open E99.ContactMinimal E99.Skeleton

namespace W57.DegreeRows

/-- Every diametral chord of a dominated set is the image of an original chord. -/
theorem diamPairs_card_mono {A B : Finset ℝ²} (hAB : W57.Active.Dominates A B) :
    (Erdos99.diamPairs B).card ≤ (Erdos99.diamPairs A).card := by
  classical
  obtain ⟨f,hf,_,_,_,hT⟩ := hAB
  have sub : Erdos99.diamPairs B ⊆ (Erdos99.diamPairs A).image (Sym2.map f) := by
    intro e he
    obtain ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hne,hd⟩,rfl⟩ := mem_diamPairs_iff.mp he
    change x ∈ B at hx
    change y ∈ B at hy
    rw [← hf] at hx hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨s(p,q),?_,rfl⟩
    exact mem_diamPairs_iff.mpr ⟨(p,q),⟨⟨hp,hq⟩,fun h => hne (congrArg f h),
      hT p hp q hq hd⟩,rfl⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- Upper bounds for contact degrees are hereditary under both relabeling and restriction. -/
theorem degree_bound_mono {A B S : Finset ℝ²} {k : ℕ} (hAB : W57.Active.Dominates A B)
    (hSB : S ⊆ B) (hdeg : ∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ k) :
    ∀ p ∈ S, (S.filter (fun q => dist p q = 1)).card ≤ k := by
  classical
  obtain ⟨f,hf,_,_,hU,_⟩ := hAB
  intro p hp
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hf.symm ▸ hSB hp)
  have sub : S.filter (fun q => dist (f a) q = 1) ⊆
      (A.filter (fun q => dist a q = 1)).image f := by
    intro y hy
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (hf.symm ▸ hSB hy)
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb,hU a ha b hb he⟩, rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (hdeg a ha))

/-- Sum the point degrees, counting both orientations of each unit edge. -/
theorem edges_le_of_degree_bound (S : Finset ℝ²) (k : ℕ)
    (hdeg : ∀ p ∈ S, (S.filter (fun q => dist p q = 1)).card ≤ k) :
    2 * (Erdos99.unitEdges S).card ≤ k * S.card := by
  classical
  let E := (S ×ˢ S).filter (fun z : ℝ² × ℝ² => dist z.1 z.2 = 1)
  have hhand := sum_eq_two_mul_sum_sym2 E (Erdos99.unitEdges S)
    (fun e => by simp only [E, Erdos99.unitEdges, Finset.mem_image])
    (fun z hz => by
      obtain ⟨h,h1⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,(dist_comm _ _).trans h1⟩)
    (fun z hz h => by
      have h1 := (Finset.mem_filter.mp hz).2
      change dist z.1 z.2 = 1 at h1
      rw [h,dist_self] at h1
      exact zero_ne_one h1)
    (fun _ => (1 : ℝ))
  have htwice : E.card = 2 * (Erdos99.unitEdges S).card := by
    exact_mod_cast (by simpa using hhand :
      (E.card : ℝ) = 2 * ((Erdos99.unitEdges S).card : ℝ))
  have hsum := Finset.sum_finset_product E S (fun p => S.filter (fun q => dist p q = 1))
    (fun p => by simp only [E, Finset.mem_filter, Finset.mem_product, and_assoc])
    (f := fun _ => (1 : ℕ))
  have hcard : E.card = ∑ p ∈ S, (S.filter (fun q => dist p q = 1)).card := by
    simpa using hsum
  calc
    2 * (Erdos99.unitEdges S).card = E.card := htwice.symm
    _ = _ := hcard
    _ ≤ ∑ _p ∈ S, k := Finset.sum_le_sum hdeg
    _ = k * S.card := by simp [Nat.mul_comm]

/-- The connected skeleton of a hereditary-minimal optimizer has at least
one more vertex than its Euclidean diameter. -/
theorem diameter_add_one_le_skeleton {n : ℕ} {B : Finset ℝ²} (hB : W57.Active.IsMinimal n B) :
    diam (B : Set ℝ²) + 1 ≤ ((skeleton B).card : ℝ) := by
  classical
  obtain ⟨o,ho⟩ := W57.GraphBall.connected_enclosing_ball (Erdos99.contactGraph (skeleton B))
    (skeleton_connected_w57Active hB) (fun v => v.val)
    (fun {_ _} h => (show dist _ _ = 1 from h).le)
  obtain ⟨a,ha,b,hb,hab⟩ := hB.1.2.1.2
  obtain ⟨p,hp,q,hq,hd⟩ := exists_dist_eq_diam (A := B) ⟨a,ha⟩
  obtain ⟨hpS,hqS⟩ := mem_skeleton_of_dist_eq_diam_w57Active hB hp hq hd
  have hpo := ho (⟨p,hpS⟩ : ↥(skeleton B))
  have hqo := ho (⟨q,hqS⟩ : ↥(skeleton B))
  simp only [Fintype.card_coe] at hpo hqo
  have htri := dist_triangle_right p q o
  change dist p o ≤ _ at hpo
  change dist q o ≤ _ at hqo
  linarith

/-- It suffices to bound the average degree of the chosen dominated skeleton by three. -/
theorem diameter_le_twice_chords_add_three_of_edge_bound {n : ℕ} {A B : Finset ℝ²}
    (hAB : W57.Active.Dominates A B) (hB : W57.Active.IsMinimal n B) (hn : 3 ≤ n)
    (hdeg : 2 * (Erdos99.unitEdges (skeleton B)).card ≤ 3 * (skeleton B).card) :
    diam (A : Set ℝ²) ≤ 2 * ((Erdos99.diamPairs A).card : ℝ) + 3 := by
  have hrow := E99.SkeletonMain.skeleton_rowCount_w57Active hB hn
  rw [diamPairs_edges_skeleton_w57Active hB] at hrow
  have hsub := diamPairs_card_mono hAB
  have hnat : (skeleton B).card ≤ 2 * (Erdos99.diamPairs A).card + 4 := by omega
  have hreal : ((skeleton B).card : ℝ) ≤ 2 * ((Erdos99.diamPairs A).card : ℝ) + 4 := by
    exact_mod_cast hnat
  obtain ⟨_,_,_,hD,_,_⟩ := hAB
  linarith [diameter_add_one_le_skeleton hB]

/-- If each original point has at most three unit neighbors, then the original
triangle-free diameter minimizer has at least (D - 3)/2 unordered diameter chords. -/
theorem diameter_le_twice_chords_add_three {n : ℕ} {A : Finset ℝ²}
    (hA : TriangleFreeMinimizer n A) (hn : 3 ≤ n)
    (hdeg : ∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 3) :
    diam (A : Set ℝ²) ≤ 2 * ((Erdos99.diamPairs A).card : ℝ) + 3 := by
  obtain ⟨B,hAB,hB⟩ := W57.Active.exists_minimal hA
  exact diameter_le_twice_chords_add_three_of_edge_bound hAB hB hn
    (edges_le_of_degree_bound _ 3 (degree_bound_mono hAB (skeleton_subset B) hdeg))

#print axioms diamPairs_card_mono
#print axioms degree_bound_mono
#print axioms edges_le_of_degree_bound
#print axioms diameter_add_one_le_skeleton
#print axioms diameter_le_twice_chords_add_three_of_edge_bound
#print axioms diameter_le_twice_chords_add_three

end W57.DegreeRows
