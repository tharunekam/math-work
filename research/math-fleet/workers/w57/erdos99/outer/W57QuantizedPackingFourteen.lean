import W57NearUnitGraphAdapter
import W57NearUnitQuantization

open Finset
open scoped Classical
namespace W57.NearUnitQuantization

private theorem disjoint_from_exceptions {α : Type*} [DecidableEq α]
    (L : List (Finset α)) (B : Finset α) (hL : L.Pairwise Disjoint) (hB : B.card < L.length) :
    ∃ T ∈ L, Disjoint T B := by
  induction L generalizing B with
  | nil => simp at hB
  | cons A L ih =>
    by_cases h : Disjoint A B
    · exact ⟨A,List.mem_cons_self,h⟩
    obtain ⟨x,hxA,hxB⟩ := Finset.not_disjoint_iff.mp h
    have hcard := Finset.card_erase_add_one hxB
    have hlen : (B.erase x).card < L.length := by simp only [List.length_cons] at hB; omega
    obtain ⟨T,hT,hTB⟩ := ih (B.erase x) (List.pairwise_cons.mp hL).2 hlen
    refine ⟨T,List.mem_cons_of_mem _ hT,Finset.disjoint_left.mpr ?_⟩
    intro y hyT hyB
    have hne : y≠x := by
      rintro rfl
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hL).1 T hT) hxA hyT
    exact Finset.disjoint_left.mp hTB hyT (Finset.mem_erase.mpr ⟨hne,hyB⟩)

/-- More than n/14 disjoint near-unit triangles turn into an exact unit triangle when
at most n/14 exceptional sites lie outside the short-pair quantization hypothesis. -/
theorem exact_of_disjoint_near_triangles_fourteen {X : Type*} [MetricSpace X] (A B : Finset X)
    {q : ℕ} {D : ℝ} (hq : 0 < q) (hD : 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < D)
    (sep : ∀ x∈A, ∀ y∈A, x≠y → 1 ≤ dist x y)
    (quant : ∀ x∈A, x∉B → ∀ y∈A, y∉B → dist x y ≤ 1+8/D →
      ∃ k : ℤ, (q:ℝ)*(dist x y)^2=(k:ℝ))
    (L : List (Finset X)) (disj : L.Pairwise Disjoint)
    (tri : ∀ T∈L, T ⊆ A ∧ W57.NearUnitTriangles.Triple (1+8/D) T)
    (many : A.card < 14*L.length) (bad : 14*B.card ≤ A.card) :
    ∃ x∈A, ∃ y∈A, ∃ z∈A, dist x y=1 ∧ dist y z=1 ∧ dist x z=1 := by
  classical
  obtain ⟨T,hT,hgood⟩ := disjoint_from_exceptions L B disj (by omega)
  obtain ⟨hTA,x,y,z,hxy,hxz,hyz,hset,dxy,dxz,dyz⟩ := tri T hT
  have hx : x∈T := by rw [hset]; simp
  have hy : y∈T := by rw [hset]; simp
  have hz : z∈T := by rw [hset]; simp
  have good (p : X) (hp : p∈T) : p∉B := fun hb => Finset.disjoint_left.mp hgood hp hb
  have num (p r : X) (hp : p∈T) (hr : r∈T) (hd : dist p r ≤ 1+8/D) :=
    quant p (hTA hp) (good p hp) r (hTA hr) (good r hr) hd
  exact ⟨x,hTA hx,y,hTA hy,z,hTA hz,exact_triangle hq hD
    ⟨sep _ (hTA hx) _ (hTA hy) hxy,dxy,num _ _ hx hy dxy⟩
    ⟨sep _ (hTA hx) _ (hTA hz) hxz,dxz,num _ _ hx hz dxz⟩
    ⟨sep _ (hTA hy) _ (hTA hz) hyz,dyz,num _ _ hy hz dyz⟩⟩

#print axioms exact_of_disjoint_near_triangles_fourteen
end W57.NearUnitQuantization
