import ThirdGradePhysical
import OMAStatements.S_erdos_132

namespace Erdos132.ThirdGradeGeometry
open Finset Erdos132.PlanarGram Erdos132.ThirdGradeKernel
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- A verified finite palette imposes the corresponding cardinality or
frequency bound on every actual planar set with that squared spectrum.
The hypothesis allows arbitrary proper subsets of the tested palette. -/
theorem palette_actual (A : Finset Plane) (palette : List Nat) (d : Nat)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y →
      ∃ t∈palette, sqDist x y=(t:ℝ))
    (grade : paletteCheck palette d=true) :
    if d=0 then A.card≤4 else
      (A.offDiag.filter (fun e => sqDist e.1 e.2=(d:ℝ))).card≤2*A.card := by
  classical
  by_cases few : A.card≤1
  · have e : A.card=0 ∨ A.card=1 := by omega
    have zero : A.offDiag.card=0 := by
      rw [offDiag_card]
      rcases e with h|h <;> simp [h]
    have count := card_filter_le A.offDiag (fun e => sqDist e.1 e.2=(d:ℝ))
    split <;> omega
  · let R := palette.toFinset.filter (fun t =>
        ∃ e∈A.offDiag, sqDist e.1 e.2=(t:ℝ))
    have realized {x y : Plane} (hx : x∈A) (hy : y∈A) (ne : x≠y) :
        ∃ t∈R, sqDist x y=t := by
      obtain ⟨t,ht,eq⟩ := realizes x hx y hy ne
      exact ⟨t,mem_filter.mpr ⟨List.mem_toFinset.mpr ht,(x,y),
        mem_offDiag.mpr ⟨hx,hy,ne⟩,eq⟩,eq⟩
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1<A.card by omega)
    obtain ⟨w,hw,_⟩ := realized hx hy ne
    have nr : R.Nonempty := ⟨w,hw⟩
    let m := R.max' nr
    have mr : m∈R := max'_mem R nr
    have mp : m∈palette := List.mem_toFinset.mp (mem_filter.mp mr).1
    obtain ⟨⟨a,b⟩,hp,hab⟩ := (mem_filter.mp mr).2
    obtain ⟨ha,hb,ab⟩ := mem_offDiag.mp hp
    have pos : 0<(m:ℝ) := (sqDist_pos ab).trans_eq hab
    have mpos : 0<m := by exact_mod_cast pos
    apply anchored A palette m d a b ha hb ab mpos mp hab _ grade
    intro z hz v hv ne
    obtain ⟨t,ht,eq⟩ := realized hz hv ne
    exact ⟨t,List.mem_toFinset.mp (mem_filter.mp ht).1,le_max' R t ht,eq⟩

/-- The canonical unordered Euclidean pair count, at the actual distance
whose square is the certified target. -/
theorem canonical_frequency (A : Finset Plane) (palette : List Nat) {d : Nat}
    (pos : d≠0) (r : ℝ) (square : r^2=(d:ℝ))
    (realizes : ∀ x∈A, ∀ y∈A, x≠y → ∃ t∈palette, sqDist x y=(t:ℝ))
    (grade : paletteCheck palette d=true) : pairMultiplicity A r≤A.card := by
  have bound := palette_actual A palette d realizes grade
  rw [if_neg pos] at bound
  have sub : A.offDiag.filter (fun e => dist e.1 e.2=r) ⊆
      A.offDiag.filter (fun e => sqDist e.1 e.2=(d:ℝ)) := by
    intro e he
    obtain ⟨hm,eq⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hm,by rw [sqDist,eq,square]⟩
  exact Nat.div_le_of_le_mul ((card_le_card sub).trans bound)

theorem first_palette (A : Finset Plane)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y → ∃ t∈([1,3,4,9]:List Nat), sqDist x y=(t:ℝ)) :
    pairMultiplicity A 2≤A.card :=
  canonical_frequency A _ (by decide : 4≠0) 2 (by norm_num) realizes two_colors_first

theorem second_palette (A : Finset Plane)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y → ∃ t∈([1,3,7,9]:List Nat), sqDist x y=(t:ℝ)) :
    pairMultiplicity A (Real.sqrt 7)≤A.card :=
  canonical_frequency A _ (by decide : 7≠0) _ (Real.sq_sqrt (by norm_num)) realizes two_colors_second

theorem third_palette (A : Finset Plane)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y → ∃ t∈([1,3,4,7,9]:List Nat), sqDist x y=(t:ℝ)) :
    pairMultiplicity A 2≤A.card :=
  canonical_frequency A _ (by decide : 4≠0) 2 (by norm_num) realizes three_colors

#print axioms palette_actual
#print axioms canonical_frequency
#print axioms first_palette
#print axioms second_palette
#print axioms third_palette
end Erdos132.ThirdGradeGeometry
