import OMAStatements.S_erdos_132
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Erdos132.DiskClusters

open Finset Metric
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A fixed finite net works simultaneously at every scale after recentering and normalization. -/
private theorem net (ε : ℝ) (pos : 0 < ε) :
    ∃ C : Finset Plane, ∀ x : Plane, ‖x‖ ≤ 1 → ∃ c ∈ C, dist x c < ε/2 := by
  classical
  obtain ⟨T,fin,cover⟩ := (Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : Plane) (1 : ℝ)).totallyBounded) (ε/2) (by positivity)
  refine ⟨fin.toFinset,?_⟩
  intro x hx
  have mem : x ∈ Metric.closedBall (0 : Plane) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp (cover mem)
  obtain ⟨ct,xc⟩ := Set.mem_iUnion.mp hc
  exact ⟨c,fin.mem_toFinset.mpr ct,Metric.mem_ball.mp xc⟩

/-- A bound for every sufficiently small cluster of sites gives a uniform bound
for every planar configuration contained in a disk, at every center and scale. -/
theorem cover_bound (ε : ℝ) (pos : 0 < ε) :
    ∃ M : ℕ, ∀ (A : Finset Plane) (o : Plane) (r : ℝ) (B : ℕ),
      0 < r → (∀ x ∈ A, dist x o ≤ r) →
      (∀ S : Finset Plane, S ⊆ A → (∀ x ∈ S, ∀ y ∈ S, dist x y < ε*r) → S.card ≤ B) →
      A.card ≤ M*B := by
  classical
  obtain ⟨C,cover⟩ := net ε pos
  refine ⟨C.card,?_⟩
  intro A o r B positive bounded local_bound
  let scaled (x : Plane) := r⁻¹ • (x-o)
  have metric (x y : Plane) : dist (scaled x) (scaled y) = r⁻¹*dist x y := by
    simp only [scaled,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr positive),dist_sub_right]
  have unit (x : Plane) (hx : x ∈ A) : ‖scaled x‖ ≤ 1 := by
    have ho : scaled o = 0 := by simp [scaled]
    have v := metric x o
    rw [ho,dist_zero_right] at v
    rw [v,← div_eq_inv_mul]
    exact (div_le_one positive).mpr (bounded x hx)
  let cell (c : Plane) := A.filter (fun x => dist (scaled x) c < ε/2)
  have union : A ⊆ C.biUnion cell := by
    intro x hx
    obtain ⟨c,hc,near⟩ := cover _ (unit x hx)
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hx,near⟩⟩
  have each (c : Plane) : (cell c).card ≤ B := by
    apply local_bound (cell c) (filter_subset _ _)
    intro x hx y hy
    have xnear := (mem_filter.mp hx).2
    have ynear := (mem_filter.mp hy).2
    change dist (scaled x) c < ε/2 at xnear
    change dist (scaled y) c < ε/2 at ynear
    have close := dist_triangle (scaled x) c (scaled y)
    rw [dist_comm c (scaled y)] at close
    have scaled_lt : dist (scaled x) (scaled y) < ε := by linarith
    rw [metric,← div_eq_inv_mul] at scaled_lt
    exact (div_lt_iff₀ positive).mp scaled_lt
  calc
    A.card ≤ (C.biUnion cell).card := card_le_card union
    _ ≤ ∑ c ∈ C, (cell c).card := card_biUnion_le
    _ ≤ ∑ _ ∈ C, B := sum_le_sum (fun c _ => each c)
    _ = _ := by simp

end Erdos132.DiskClusters

#print axioms Erdos132.DiskClusters.cover_bound
