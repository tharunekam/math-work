import W57TriangleFreeLexicographic
import SkeletonChain.ContactMinimal

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.ActiveConnectivity

/-- If a diameter-minimizing set is triangle-free, it has a triangle-free minimizing
representative with the same cardinality and diameter, maximal against all further
feasible triangle-free replacements preserving its unit vectors. The labels identify
every original unit edge with an edge of the new placement of identical displacement. -/
theorem exists_relative_lex_optimizer {A : Finset ℝ²} {n : ℕ}
    (hc : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} A)
    (htri : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ¬ Erdos99.FormsEquilateralTriangle p q r) :
    ∃ (B : Finset ℝ²) (Q : A → ℂ),
      B = Finset.univ.image (fun i => Complex.orthonormalBasisOneI.repr (Q i)) ∧
      B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      (∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ¬ Erdos99.FormsEquilateralTriangle p q r) ∧
      TriangleFreeLexMaximal Q (diam (B : Set ℝ²)) ∧
      KeepsUnitVectors (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) Q := by
  classical
  let e := Complex.orthonormalBasisOneI.repr
  let P (i : A) := e.symm i.val
  let D := diam (A : Set ℝ²)
  have hd (i j : A) : dist (P i) (P j) = dist i.val j.val := e.symm.dist_map _ _
  have hp : Feasible P D := by
    intro i j hn
    rw [hd]
    exact ⟨hA.1 _ i.property _ j.property (fun he => hn (Subtype.ext he)),
      dist_le_diam_of_mem A.finite_toSet.isBounded i.property j.property⟩
  have ht : NoUnitTriangle P := by
    intro i j k hij hjk hik
    exact htri i i.property j j.property k k.property
      ⟨(hd i j).symm.trans hij, (hd j k).symm.trans hjk, (hd i k).symm.trans hik⟩
  obtain ⟨Q, hLex, hv⟩ := exists_triangleFreeLexMaximal hp ht
  have hQ := hLex.1
  let F (i : A) := e (Q i)
  have hdist (i j : A) : dist (F i) (F j) = dist (Q i) (Q j) := e.dist_map _ _
  have hinj : Function.Injective F := by
    intro i j h
    by_contra hn
    have hsep := (hQ.1 i j hn).1
    rw [← hdist, h, dist_self] at hsep
    linarith
  let B := Finset.univ.image F
  have hindex {p : ℝ²} (hp : p ∈ B) : ∃ i : A, F i = p := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    exact ⟨i, hi⟩
  have hcard : B.card = A.card := by simp [B, Finset.card_image_of_injective _ hinj]
  have hsep (p : ℝ²) (hp : p ∈ B) (q : ℝ²) (hq : q ∈ B) (hne : p ≠ q) : 1 ≤ dist p q := by
    obtain ⟨i, rfl⟩ := hindex hp
    obtain ⟨j, rfl⟩ := hindex hq
    exact (hQ.1 i j (fun he => hne (congrArg F he))).1.trans_eq (hdist i j).symm
  have hle : diam (B : Set ℝ²) ≤ D := by
    apply diam_le_of_forall_dist_le diam_nonneg
    intro p hp q hq
    obtain ⟨i, rfl⟩ := hindex hp
    obtain ⟨j, rfl⟩ := hindex hq
    by_cases hij : i = j
    · rw [hij, dist_self]
      exact diam_nonneg
    · exact (hdist i j).le.trans (hQ.1 i j hij).2
  have hm : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = A.card ∧ Erdos99.HasMinDist1 C} A := by rwa [hc]
  obtain ⟨hB, he⟩ := E99.ContactMinimal.minimizer_of_sep_of_diam_le hA hm hcard hsep hle
  refine ⟨B, Q, rfl, hcard.trans hc, hB, fun C hC => he.le.trans (hmin hC), he, ?_, (by simpa only [he] using hLex), hv⟩
  intro p hp q hq r hr h
  obtain ⟨i, rfl⟩ := hindex hp
  obtain ⟨j, rfl⟩ := hindex hq
  obtain ⟨k, rfl⟩ := hindex hr
  exact hQ.2.1 i j k ((hdist i j).symm.trans h.1) ((hdist j k).symm.trans h.2.1)
    ((hdist i k).symm.trans h.2.2)

/-- Retain the unit-maximal consequence without the secondary diameter statistic. -/
theorem exists_relative_triangle_free_optimizer {A : Finset ℝ²} {n : ℕ}
    (hc : A.card = n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
      {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} A)
    (htri : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ¬ Erdos99.FormsEquilateralTriangle p q r) :
    ∃ (B : Finset ℝ²) (Q : A → ℂ),
      B = Finset.univ.image (fun i => Complex.orthonormalBasisOneI.repr (Q i)) ∧
      B.card = n ∧ Erdos99.HasMinDist1 B ∧
      IsMinOn (fun C : Finset ℝ² => diam (C : Set ℝ²))
        {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
      diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      (∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ¬ Erdos99.FormsEquilateralTriangle p q r) ∧
      TriangleFreeMaximal Q (diam (B : Set ℝ²)) ∧
      KeepsUnitVectors (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) Q := by
  obtain ⟨B,Q,himage,hcard,hsep,hminB,hdiam,htB,hlex,hv⟩ :=
    exists_relative_lex_optimizer hc hA hmin htri
  exact ⟨B,Q,himage,hcard,hsep,hminB,hdiam,htB,hlex.1,hv⟩

#print axioms exists_relative_lex_optimizer
#print axioms exists_relative_triangle_free_optimizer

end W57.ActiveConnectivity
