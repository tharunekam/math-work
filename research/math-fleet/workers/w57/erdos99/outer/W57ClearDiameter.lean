import Mathlib

open Set Filter Metric
open scoped Topology

namespace W57.ClearDiameter

/-- A diameter endpoint of a bounded plane set cannot belong to its interior. -/
theorem lt_of_interior {K : Set ℂ} {D : ℝ} (hD : 0<D) (hw : ∀ x∈K, ∀ y∈K, dist x y≤D)
    {p q : ℂ} (hp : p∈interior K) (hq : q∈K) : dist p q<D := by
  have hle := hw p (interior_subset hp) q hq
  by_contra! h
  have heq := le_antisymm hle h
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let s := r/(2*D)
  have hs : 0<s := by dsimp [s]; positivity
  have hsd : s*D=r/2 := by dsimp [s]; field_simp <;> ring
  let z := p+s • (p-q)
  have hzp : dist z p=s*D := by
    rw [dist_eq_norm,show z-p=s • (p-q) by dsimp [z]; abel,norm_smul,Real.norm_eq_abs,
      abs_of_pos hs,←dist_eq_norm,heq]
  have hzq : dist z q=(1+s)*D := by
    rw [dist_eq_norm,show z-q=(1+s) • (p-q) by rw [add_smul,one_smul]; dsimp [z]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),←dist_eq_norm,heq]
  have hzk : z∈K := hrb (Metric.mem_ball.mpr (by rw [hzp,hsd]; linarith))
  have bound := hw z hzk q hq
  rw [hzq] at bound
  nlinarith only [bound,mul_pos hs hD]

/-- Given one nonzero interior-making translation for each nonstationary component,
one simultaneous arbitrarily small interpolation removes every diameter incident to
those components, preserving all original unit vectors. -/
theorem simultaneous {ι : Type*} [Fintype ι] {K : Set ℂ} {D : ℝ}
    (hD : 0<D) (hk : StrictConvex ℝ K) (hw : ∀ x∈K, ∀ y∈K, dist x y≤D)
    (P V : ι → ℂ) (hP : ∀ i, P i∈K) (hfit : ∀ i, P i+V i∈K)
    (hsep : ∀ i j, i≠j → 1≤dist (P i) (P j))
    (hunit : ∀ i j, dist (P i) (P j)=1 → V i=V j) :
    ∀ ε : ℝ, 0<ε → ∃ t : ℝ, 0<t ∧ t<ε ∧
      (∀ i j, i≠j → 1≤dist (P i+t • V i) (P j+t • V j)) ∧
      (∀ i j, dist (P i) (P j)=1 → (P i+t • V i)-(P j+t • V j)=P i-P j) ∧
      (∀ i, V i≠0 → ∀ j, dist (P i+t • V i) (P j+t • V j)<D) ∧
      (∀ i, P i+t • V i∈K) := by
  classical
  intro ε hε
  let Q (t : ℝ) (i : ι) := P i+t • V i
  have all : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, i≠j → 1≤dist (Q t i) (Q t j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases he : i=j
    · exact Eventually.of_forall fun _ hij => (hij he).elim
    rcases (hsep i j he).lt_or_eq with h|h
    · have hc : Continuous (fun t => dist (Q t i) (Q t j)) := by dsimp [Q]; fun_prop
      have h₀ : 1<dist (Q 0 i) (Q 0 j) := by simpa only [Q,zero_smul,add_zero] using h
      exact (hc.continuousAt.eventually (lt_mem_nhds h₀)).mono (fun _ ht _ => ht.le)
    · exact Eventually.of_forall fun t _ => by
        simpa only [Q,hunit i j h.symm,dist_add_right] using h.le
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp all
  let t := min (min (r/2) (ε/2)) (1/2)
  have ht : 0<t := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have ht1 : t<1 := (min_le_right _ _).trans_lt (by norm_num)
  have htr : t<r := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hte : t<ε := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have inSeg (i : ι) : Q t i∈openSegment ℝ (P i) (P i+V i) := by
    refine ⟨1-t,t,by linarith,ht,by ring,?_⟩
    dsimp [Q]
    push_cast
    ring
  have inK (i : ι) : Q t i∈K := hk.convex.segment_subset (hP i) (hfit i)
    (openSegment_subset_segment _ _ _ (inSeg i))
  refine ⟨t,ht,hte,hb (y:=t) (by simpa [Real.dist_eq,abs_of_pos ht] using htr),?_,?_,inK⟩
  · intro i j he
    rw [hunit i j he,add_sub_add_right_eq_sub]
  · intro i hV j
    have hne : P i≠P i+V i := by
      intro e
      apply hV
      simpa using (congrArg (fun z : ℂ => z-P i) e.symm)
    exact lt_of_interior hD hw (hk.openSegment_subset (hP i) (hfit i) hne (inSeg i)) (inK j)

#print axioms simultaneous
end W57.ClearDiameter
