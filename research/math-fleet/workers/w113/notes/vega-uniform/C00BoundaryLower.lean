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

private theorem sum_cycle (f : V → ℝ) :
    (∑ i ∈ cycleSupport, f i) = f 0 + f 5 + f 6 + f 7 + f 8 := by
  unfold cycleSupport
  rw [Finset.sum_insert (by decide : (0 : V) ∉ ({5,6,7,8} : Finset V)),
    Finset.sum_insert (by decide : (5 : V) ∉ ({6,7,8} : Finset V)),
    Finset.sum_insert (by decide : (6 : V) ∉ ({7,8} : Finset V)),
    Finset.sum_insert (by decide : (7 : V) ∉ ({8} : Finset V)), Finset.sum_singleton]
  ring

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
    rw [on_support s off, sum_cycle] at hm
    exact hm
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
        simp only [sum_cycle,
          if_neg (by decide : ¬ registered 0 0),
          if_pos (by decide : registered 0 5),
          if_neg (by decide : ¬ registered 0 6),
          if_neg (by decide : ¬ registered 0 7),
          if_pos (by decide : registered 0 8),
          if_pos (by decide : registered 5 0),
          if_neg (by decide : ¬ registered 5 5),
          if_pos (by decide : registered 5 6),
          if_neg (by decide : ¬ registered 5 7),
          if_neg (by decide : ¬ registered 5 8),
          if_neg (by decide : ¬ registered 6 0),
          if_pos (by decide : registered 6 5),
          if_neg (by decide : ¬ registered 6 6),
          if_pos (by decide : registered 6 7),
          if_neg (by decide : ¬ registered 6 8),
          if_neg (by decide : ¬ registered 7 0),
          if_neg (by decide : ¬ registered 7 5),
          if_pos (by decide : registered 7 6),
          if_neg (by decide : ¬ registered 7 7),
          if_pos (by decide : registered 7 8),
          if_pos (by decide : registered 8 0),
          if_neg (by decide : ¬ registered 8 5),
          if_neg (by decide : ¬ registered 8 6),
          if_pos (by decide : registered 8 7),
          if_neg (by decide : ¬ registered 8 8)]
        <;> ring
  rw [cost]
  linarith [balanced_cycle_half_lower _ _ _ _ _ (cap 0) (cap 5) (cap 6) (cap 7) (cap 8) mass]

private theorem boundary_mass : (∑ i : V, boundary i)=1 := by
  rw [on_support boundary (by intro i hi; simp [boundary,hi])]
  rw [sum_cycle]
  norm_num [boundary,
    show (0 : V) ∈ cycleSupport by decide,
    show (5 : V) ∈ cycleSupport by decide,
    show (6 : V) ∈ cycleSupport by decide,
    show (7 : V) ∈ cycleSupport by decide,
    show (8 : V) ∈ cycleSupport by decide]

private theorem distance : (∑ i : V, |uniform i - boundary i|)=16/13 := by
  have hu : (∑ i : V, uniform i) = 1 := by norm_num [uniform]
  have point (i : V) : |uniform i - boundary i| = uniform i + (3/13)*boundary i := by
    by_cases h : i ∈ cycleSupport <;> norm_num [uniform,boundary,h]
  simp only [point, Finset.sum_add_distrib, ← Finset.mul_sum, hu, boundary_mass]
  norm_num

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
