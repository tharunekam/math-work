import W57NearFaceOptimizer
import W57QuantizedPackingFourteen

open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.NearUnitQuantization

/-- A canonical optimum with at least 23,801 sites and a bounded-denominator
short-pair square spectrum outside at most n/14 sites contains an exact unit triangle. -/
theorem exact_optimizer_of_quantized_squares_fourteen {n : ℕ} {A : Finset ℝ²} (hn : 23801 ≤ n)
    (hcard : A.card=n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A)
    (B : Finset ℝ²) (hbad : 14*B.card ≤ n) {q : ℕ} (hq : 0 < q)
    (hD : 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < diam (A : Set ℝ²))
    (hnum : ∀ x∈A, x∉B → ∀ y∈A, y∉B → dist x y ≤ 1+8/diam (A : Set ℝ²) →
      ∃ k : ℤ, (q:ℝ)*(dist x y)^2=(k:ℝ)) :
    ∃ p∈A, ∃ r∈A, ∃ s∈A, dist p r=1 ∧ dist r s=1 ∧ dist p s=1 := by
  obtain ⟨L,hpair,htri,hlen⟩ := W57.NearFaceOptimizer.optimizer_many_near_unit_triangles_of_card
    hn hcard hA hmin
  apply exact_of_disjoint_near_triangles_fourteen A B hq hD hA.1 hnum L hpair _ (by simpa only [hcard] using hlen) (by simpa only [hcard] using hbad)
  intro T hT
  obtain ⟨hTA,h3,hs⟩ := htri T hT
  obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := Finset.card_eq_three.mp h3
  have ha : a∈T := by rw [heq]; simp
  have hb : b∈T := by rw [heq]; simp
  have hc : c∈T := by rw [heq]; simp
  refine ⟨hTA,a,b,c,hab,hac,hbc,?_,(hs a ha b hb hab).2,(hs a ha c hc hac).2,(hs b hb c hc hbc).2⟩
  ext x
  rw [heq] <;> simp only [Finset.mem_insert, Finset.mem_singleton]

#print axioms exact_optimizer_of_quantized_squares_fourteen
end W57.NearUnitQuantization
