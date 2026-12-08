import W57NearFaceOptimizer
import W57NearUnitQuantization

open Set Metric EuclideanGeometry
open scoped Classical
namespace W57.NearUnitQuantization

/-- A vertex-disjoint matching of strictly nonunit sides, each of which simultaneously
excludes all denominators q below the sharp cutoff for the original diameter. -/
theorem nonunit_matching_of_optimizer_fourteen {n : ℕ} {A : Finset ℝ²} (hn : 23801 ≤ n)
    (hcard : A.card=n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A)
    (hnot : ¬ ∃ p∈A, ∃ r∈A, ∃ s∈A, dist p r=1 ∧ dist r s=1 ∧ dist p s=1) :
    ∃ M : List (Finset ℝ²), M.Pairwise Disjoint ∧ n < 14*M.length ∧
      ∀ U∈M, ∃ x∈A, ∃ y∈A, x≠y ∧ U={x,y} ∧
        1 < dist x y ∧ dist x y ≤ 1+8/diam (A : Set ℝ²) ∧
        ∀ q : ℕ, 0 < q → 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < diam (A : Set ℝ²) →
          ∀ k : ℤ, (q:ℝ)*(dist x y)^2 ≠ (k:ℝ) := by
  classical
  obtain ⟨L,hL,htri,hlen⟩ := W57.NearFaceOptimizer.optimizer_many_near_unit_triangles_of_card
    hn hcard hA hmin
  let D := diam (A : Set ℝ²)
  let P (U : Finset ℝ²) := ∃ x∈A, ∃ y∈A, x≠y ∧ U={x,y} ∧ 1 < dist x y ∧ dist x y ≤ 1+8/D
  have choose_edge (T : Finset ℝ²) (hT : T∈L) : ∃ U ⊆ T, P U := by
    obtain ⟨hTA,h3,hs⟩ := htri T hT
    obtain ⟨a,b,c,hab,hac,hbc,heq⟩ := Finset.card_eq_three.mp h3
    have ha : a∈T := by rw [heq]; simp
    have hb : b∈T := by rw [heq]; simp
    have hc : c∈T := by rw [heq]; simp
    have select (x y : ℝ²) (hx : x∈T) (hy : y∈T) (hne : x≠y) (hn1 : dist x y≠1) :
        ∃ U ⊆ T, P U := by
      have hbounds := hs x hx y hy hne
      refine ⟨{x,y},?_,x,hTA hx,y,hTA hy,hne,rfl,lt_of_le_of_ne hbounds.1 (Ne.symm hn1),hbounds.2⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hx
      · simpa only [Finset.mem_singleton.mp hz] using hy
    by_cases h₁ : dist a b=1
    · by_cases h₂ : dist a c=1
      · exact select b c hb hc hbc (fun h₃ => hnot ⟨a,hTA ha,b,hTA hb,c,hTA hc,h₁,h₃,h₂⟩)
      · exact select a c ha hc hac h₂
    · exact select a b ha hb hab h₁
  let f (T : Finset ℝ²) := if h : T∈L then (choose_edge T h).choose else ∅
  have sub (T : Finset ℝ²) : f T ⊆ T := by
    by_cases h : T∈L
    · simpa only [f,dif_pos h] using (choose_edge T h).choose_spec.1
    · simp [f,h]
  have good (T : Finset ℝ²) (hT : T∈L) : P (f T) := by
    simpa only [f,dif_pos hT] using (choose_edge T hT).choose_spec.2
  refine ⟨L.map f,List.pairwise_map.mpr (hL.imp (fun h => h.mono (sub _) (sub _))),by simpa using hlen,?_⟩
  intro U hU
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hU
  obtain ⟨x,hx,y,hy,hne,hset,hlo,hhi⟩ := good T hT
  refine ⟨x,hx,y,hy,hne,hset,hlo,hhi,?_⟩
  intro q hq hD k hk
  exact hlo.ne' (short_side_eq_one hq hD hlo.le hhi ⟨k,hk⟩)

#print axioms nonunit_matching_of_optimizer_fourteen
end W57.NearUnitQuantization
