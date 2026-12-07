import QuadAnchors
import OMAStatements.S_erdos_132

namespace Erdos132.QuadraticPalette
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)

theorem ordered_bound_with (A : Finset Plane) (values : HasPalette A) (d : K)
    (grade : TargetBudget d) :
    (A.offDiag.filter (fun e => scaled e.1 e.2=ev d)).card ≤ 2*A.card := by
  classical
  let edges := A.offDiag.filter (fun e => scaled e.1 e.2=ev d)
  by_cases h : edges.Nonempty
  · obtain ⟨⟨a,b⟩,hp⟩ := h
    obtain ⟨hpair,hab⟩ := mem_filter.mp hp
    obtain ⟨ha,hb,ab⟩ := mem_offDiag.mp hpair
    have dn : ev d≠0 := by
      rw [←hab]
      exact (mul_pos (by norm_num : (0:ℝ)<2) (sqDist_pos ab)).ne'
    obtain ⟨one,two⟩ := grade
    by_cases full : ∃c∈A, gram a b c≠0
    · obtain ⟨c,hc,gr⟩ := full
      have ca : c≠a := by
        intro eq
        subst c
        apply gr
        simp [gram_wedge,wedge]
      have cb : c≠b := by
        intro eq
        subst c
        apply gr
        rw [gram_wedge]
        have w : wedge a b b=0 := by unfold wedge; ring
        simp [w]
      obtain ⟨e,he,hac⟩ := values a ha c hc ca.symm
      obtain ⟨m,hm,hbc⟩ := values b hb c hc cb.symm
      let f : Frame := ⟨d,e,m,false⟩
      have nonzero : f.den≠0 := by
        intro bad
        apply gr
        have q := congrArg ev bad
        simpa only [f,Frame.den,Frame.det,Frame.cross,Bool.false_eq_true,if_false,
          map_mul,map_pow,map_add,map_sub,map_ofNat,map_zero,←hab,←hac,←hbc,gram] using q
      apply anchored A values a b c ha hb hc f hab.symm hac.symm hbc.symm _ nonzero
        (two e he m hm)
      simp [f]
    · let f : Frame := ⟨d,0,d,true⟩
      have nonzero : f.den≠0 := by
        intro bad
        have q := congrArg ev bad
        have eq : (4:ℝ)*ev d=0 := by
          simpa only [f,Frame.den,if_true,map_mul,map_zero,map_ofNat] using q
        exact (mul_ne_zero (by norm_num) dn) eq
      apply anchored A values a b a ha hb ha f hab.symm (by simp [f])
        (hab.symm.trans (scaled_symm a b)) _ nonzero one
      exact fun _ => ⟨rfl,fun x hx => Classical.byContradiction
        (fun ne => full ⟨x,hx,ne⟩)⟩
  · have empty := eq_empty_of_not_nonempty h
    change edges.card≤_
    simp [empty]

theorem frequency_with (A : Finset Plane) (values : HasPalette A) (d : K)
    (grade : TargetBudget d) (r : ℝ) (hr : 2*r^2=ev d) :
    pairMultiplicity A r ≤ A.card := by
  classical
  have sub : A.offDiag.filter (fun p => dist p.1 p.2=r) ⊆
      A.offDiag.filter (fun p => scaled p.1 p.2=ev d) := by
    intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem,by simpa only [scaled,sqDist,eq] using hr⟩
  exact Nat.div_le_of_le_mul ((card_le_card sub).trans (ordered_bound_with A values d grade))

/-- Both extreme cross lengths of the five-value quadratic palette have
at most one unordered occurrence per site on average. This holds for
every finite Euclidean plane configuration, with no partition assumptions. -/
theorem extremes_with (A : Finset Plane) (low_budget : TargetBudget low)
    (high_budget : TargetBudget high)
    (values : ∀ x∈A, ∀ y∈A, x≠y →
      2*(dist x y)^2∈([2-Real.sqrt 3,1,2,2+Real.sqrt 3,6] : List ℝ)) :
    pairMultiplicity A (Real.sqrt ((2-Real.sqrt 3)/2)) ≤ A.card ∧
    pairMultiplicity A (Real.sqrt ((2+Real.sqrt 3)/2)) ≤ A.card := by
  have pal : HasPalette A := by
    intro x hx y hy ne
    have h := values x hx y hy ne
    have map_eq : palette.map (fun t => ev t) =
        ([2-Real.sqrt 3,1,2,2+Real.sqrt 3,6] : List ℝ) := by simp [palette]
    rw [←map_eq] at h
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
    exact ⟨d,hd,eq.symm⟩
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have sl : 0≤(2-Real.sqrt 3)/2 := by nlinarith [sq_nonneg (Real.sqrt 3-2)]
  have sh : 0≤(2+Real.sqrt 3)/2 := by positivity
  constructor
  · apply frequency_with A pal low low_budget
    rw [Real.sq_sqrt sl,ev_low]
    ring
  · apply frequency_with A pal high high_budget
    rw [Real.sq_sqrt sh,ev_high]
    ring

#print axioms ordered_bound_with
#print axioms frequency_with
#print axioms extremes_with
end Erdos132.QuadraticPalette
