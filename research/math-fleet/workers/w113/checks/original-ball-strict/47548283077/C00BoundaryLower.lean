import C5Polynomial
import ThreeColors
import AnchorRadius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace VegaC00Sharp
abbrev V := Fin 13
def registered (i j : V) : Prop := Vega13Colors.edge13 i j = true
instance : DecidableRel registered := fun _ _ => inferInstanceAs (Decidable (_ = true))
def cycleSupport : Finset V := {0,5,6,7,8}
noncomputable def boundary (i : V) : ℝ := if i∈cycleSupport then 1/5 else 0
noncomputable def uniform (_ : V) : ℝ := 1/13
noncomputable def ray (e : ℝ) (i : V) : ℝ := (1-e)*boundary i+e*uniform i

private theorem on_support (f : V → ℝ) (h : ∀ i, i∉cycleSupport → f i=0) :
    (∑ i, f i) = ∑ i ∈ cycleSupport, f i :=
  (Finset.sum_subset (Finset.subset_univ cycleSupport) (fun i _ hi => h i hi)).symm

/-- Lower bound on every real half of the balanced induced cycle in the original graph. -/
theorem original_boundary_lower (s : V → ℝ) (hs : ∀ i, 0≤s i ∧ s i≤boundary i)
    (hm : ∑ i,s i=1/2) : 1/25 ≤ VegaTransport.form registered s s := by
  have off (i : V) (hi : i∉cycleSupport) : s i=0 := by
    exact le_antisymm (by simpa [boundary,hi] using (hs i).2) (hs i).1
  have cap (i : V) : 0≤s i ∧ s i≤1/5 := by
    refine ⟨(hs i).1,(hs i).2.trans ?_⟩
    unfold boundary
    split <;> norm_num
  have mass : s 0+s 5+s 6+s 7+s 8=1/2 := by
    rw [on_support s off] at hm
    norm_num [cycleSupport] at hm
    linarith
  have cost : VegaTransport.form registered s s =
      2*(s 0*s 5+s 5*s 6+s 6*s 7+s 7*s 8+s 8*s 0) := by
    unfold VegaTransport.form
    calc
      _ = ∑ i ∈ cycleSupport, ∑ j : V, if registered i j then s i*s j else 0 := by
        apply on_support
        intro i hi
        simp [off i hi]
      _ = ∑ i ∈ cycleSupport, ∑ j ∈ cycleSupport, if registered i j then s i*s j else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply on_support
        intro j hj
        simp [off j hj]
      _ = _ := by
        norm_num [cycleSupport,registered,Vega13Colors.edge13,Vega13Colors.crossAdj,
          Vega13Colors.exteriorAdj]
        <;> ring
  rw [cost]
  linarith [balanced_cycle_half_lower _ _ _ _ _ (cap 0) (cap 5) (cap 6) (cap 7) (cap 8) mass]

private theorem boundary_mass : (∑ i : V, boundary i)=1 := by
  rw [on_support boundary (by intro i hi; simp [boundary,hi])]
  norm_num [boundary,cycleSupport]

private theorem distance : (∑ i : V, |uniform i - boundary i|)=16/13 := by
  norm_num [Fin.sum_univ_succ,uniform,boundary,cycleSupport]

/-- A uniform positive gap below 1/50 is impossible on the fully positive ray.
The conclusion uses the ordered graph energy, which is twice the unordered cost. -/
theorem original_ray_lower (e : ℝ) (he : 0≤e) (s : V → ℝ)
    (hs : ∀ i, 0≤s i ∧ s i≤ray e i) (hm : ∑ i,s i=1/2) :
    1/25-(8/13)*e ≤ VegaTransport.form registered s s := by
  have hu : (∑ i : V, uniform i)=1 := by norm_num [uniform]
  have hw : (∑ i : V,ray e i)=1 := by
    simp only [ray,Finset.sum_add_distrib,← Finset.mul_sum,boundary_mass,hu]
    ring
  have diff (i : V) : |ray e i-boundary i|=e*|uniform i-boundary i| := by
    have hh : ray e i-boundary i=e*(uniform i-boundary i) := by unfold ray; ring
    rw [hh,abs_mul,abs_of_nonneg he]
  have dist : (∑ i : V, |ray e i-boundary i|)=(16/13)*e := by
    simp_rw [diff,← Finset.mul_sum,distance]
    ring
  have cb (i : V) : 0≤boundary i := by unfold boundary; split <;> norm_num
  obtain ⟨t,ht,htm,hcost⟩ := VegaTransport.transfer registered s boundary
    (fun i => (hs i).1) cb hm boundary_mass
  have hl := VegaTransport.deficit_le_half_l1 (ray e) boundary s (fun i => (hs i).2) hw boundary_mass
  rw [dist] at hl
  linarith [original_boundary_lower t ht htm]

end VegaC00Sharp
#print axioms VegaC00Sharp.original_boundary_lower
#print axioms VegaC00Sharp.original_ray_lower
