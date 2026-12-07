import W57UnitSweepMotion
import W57SweepCrossing

open Set Metric E99.Release
open scoped Classical

namespace W57.UnitSweepMotion

open W57.ActiveConnectivity

/-- No disconnected component of a relatively maximal placement can have a vertical
sweep connecting opposite boundary arcs of a strictly convex diameter container. -/
theorem no_crossing_cut {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) (S : Finset ι)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, dist (P i) (P j) ≠ 1)
    {K : Set ℂ} (hK : StrictConvex ℝ K) (hsite : ∀ i, P i ∈ K)
    (hwidth : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (v : ℂ) {lo hi : ℝ} (hlh : lo ≤ hi)
    (hfits : ∀ t ∈ Icc lo hi, ∀ i ∈ S, P i+t • v ∈ K)
    {a d : ι} (fixedTail : List ι) (hout : ∀ i ∈ a::fixedTail, i ∉ S)
    (hf : (a::fixedTail).IsChain (fun i j => dist (P i) (P j) = 1))
    (hfl : (a::fixedTail).getLast (by simp) = d)
    {b e : ι} (movingTail : List ι) (hin : ∀ i ∈ b::movingTail, i ∈ S)
    (hm : (b::movingTail).IsChain (fun i j => dist (P i) (P j) = 1))
    (hml : (b::movingTail).getLast (by simp) = e)
    (ha : P a ∉ interior K) (hd : P d ∉ interior K)
    (hb : P b+hi • v ∉ interior K) (he : P e+lo • v ∉ interior K)
    {o : ℂ} (ho : o ∈ openSegment ℝ (P a) (P d))
    (hpos : 0 < ccr (P d-o) (P b+hi • v-o))
    (hneg : ccr (P d-o) (P e+lo • v-o) < 0) : False := by
  have hu (t : ℝ) (ht : t ∈ Icc lo hi) (i : ι) (hiS : i ∈ S) (j : ι) (_ : j ∉ S) :
      dist (P i+t • v) (P j) ≤ D := hwidth _ (hfits _ ht _ hiS) _ (hsite j)
  have hdis := sweep_disjoint_of_maximal hM S hcut v hlh hu (a::fixedTail) hout hf
    b movingTail hin hm
  let f (i : ι) := P i+lo • v
  have hfK (z : ℂ) (hz : z ∈ P a :: fixedTail.map P) : z ∈ K := by
    change z ∈ (a::fixedTail).map P at hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact hsite i
  have hmK (z : ℂ) (hz : z ∈ (P b+hi • v)::((b::movingTail).map f)) : z ∈ K := by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hfits hi ⟨hlh,le_rfl⟩ b (hin b (by simp))
    · obtain ⟨i,hiS,rfl⟩ := List.mem_map.mp hz
      exact hfits lo ⟨le_rfl,hlh⟩ i (hin _ hiS)
  have hfend : (P a::fixedTail.map P).getLast (by simp) = P d := by
    change ((a::fixedTail).map P).getLast _ = _
    rw [List.getLast_map (by simp),hfl]
  have hmend : ((P b+hi • v)::((b::movingTail).map f)).getLast (by simp) = P e+lo • v := by
    rw [List.getLast_cons (by simp),List.getLast_map (by simp),hml]
  obtain ⟨z,hzf,hzm⟩ := W57.SweepCrossing.polylines_meet_of_container hK hfK hfend
    hmK hmend ha hd hb he ho hpos hneg
  exact Set.disjoint_left.mp hdis hzf hzm

#print axioms no_crossing_cut

end W57.UnitSweepMotion
