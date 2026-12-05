import SeparatedCircles
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Erdos132.SeparatedCircles

open Erdos132.CircleIncidence Finset Metric
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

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

/-- Uniform linear growth of the number of rare distances on concentric circles
whose occupied radii are separated by a fixed fraction of the enclosing radius.
The center is allowed as a site. The constant depends only on that fraction. -/
theorem cardinal_bound (ε : ℝ) (pos : 0 < ε) :
    ∃ M : ℕ, ∀ (A : Finset Plane) (o : Plane) (r : ℝ) (H : Finset ℝ),
      0 < r → (∀ x ∈ A, dist x o ≤ r) → (∀ x ∈ A, dist x o ∈ H) →
      (∀ s ∈ H, ∀ t ∈ H, s ≠ t → ε*r ≤ |s-t|) →
      A.card ≤ M*(2*(rareDistances A).card+1) := by
  classical
  obtain ⟨C,cover⟩ := net ε pos
  refine ⟨C.card,?_⟩
  intro A o r H positive bounded levels apart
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
  have each (c : Plane) : (cell c).card ≤ 2*(rareDistances A).card+1 := by
    apply cluster A (cell c) o H (ε*r) levels apart (filter_subset _ _)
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
    _ ≤ ∑ _ ∈ C, (2*(rareDistances A).card+1) := sum_le_sum (fun c _ => each c)
    _ = _ := by simp

theorem divergence (ε : ℝ) (pos : 0 < ε) (k : ℕ) :
    ∃ N : ℕ, ∀ (A : Finset Plane) (o : Plane) (r : ℝ) (H : Finset ℝ),
      N ≤ A.card → 0 < r → (∀ x ∈ A, dist x o ≤ r) → (∀ x ∈ A, dist x o ∈ H) →
      (∀ s ∈ H, ∀ t ∈ H, s ≠ t → ε*r ≤ |s-t|) → k ≤ (rareDistances A).card := by
  obtain ⟨M,bound⟩ := cardinal_bound ε pos
  refine ⟨M*(2*k+1)+1,?_⟩
  intro A o r H large positive bounded levels apart
  by_contra! few
  have h := bound A o r H positive bounded levels apart
  have cap := Nat.mul_le_mul_left M (show 2*(rareDistances A).card+1 ≤ 2*k+1 by omega)
  omega

end Erdos132.SeparatedCircles

#print axioms Erdos132.SeparatedCircles.cardinal_bound
#print axioms Erdos132.SeparatedCircles.divergence
