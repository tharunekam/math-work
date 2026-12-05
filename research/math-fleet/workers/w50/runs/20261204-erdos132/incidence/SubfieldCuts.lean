module

public import PlanarGram
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.LinearCombination

public section
namespace Erdos132.SubfieldCuts

open Erdos132.PlanarGram Finset
open scoped Classical

@[expose] noncomputable def denominator (a b c : ℝ) := 2*(a*b+a*c+b*c)-a^2-b^2-c^2

/-- Squared circumradius as a rational expression in the squared chord lengths. -/
@[expose] noncomputable def squaredCircumradius (x y z : ℝ) : ℝ :=
  x*y*z / denominator x y z

/-- Three different sites on the same circle determine its squared radius. -/
theorem squared_radius_formula (o a b c : Plane) (d : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : sqDist o a = d) (hb : sqDist o b = d) (hc : sqDist o c = d) :
    d = squaredCircumradius (sqDist a b) (sqDist a c) (sqDist b c) := by
  let x := sqDist a b
  let y := sqDist a c
  let z := sqDist b c
  have gram := gram_eq_zero o a b c
  rw [ha,hb,hc] at gram
  change gramPolynomial d d d x y z = 0 at gram
  have identity : d * denominator x y z = x*y*z := by
    dsimp [gramPolynomial] at gram
    unfold denominator
    linear_combination gram / 2
  have pos : 0 < x*y*z := mul_pos (mul_pos (sqDist_pos hab) (sqDist_pos hac)) (sqDist_pos hbc)
  have nonzero : denominator x y z ≠ 0 := by
    intro h
    rw [h,mul_zero] at identity
    exact pos.ne' identity.symm
  exact (eq_div_iff nonzero).mpr identity

theorem squaredCircumradius_mem (K : Subfield ℝ) {x y z : ℝ}
    (A : x ∈ K) (B : y ∈ K) (C : z ∈ K) : squaredCircumradius x y z ∈ K := by
  have denK : denominator x y z ∈ K :=
    K.sub_mem (K.sub_mem (K.sub_mem
      (K.mul_mem (natCast_mem K 2) (K.add_mem (K.add_mem (K.mul_mem A B) (K.mul_mem A C))
        (K.mul_mem B C))) (K.pow_mem A 2)) (K.pow_mem B 2)) (K.pow_mem C 2)
  exact K.div_mem (K.mul_mem (K.mul_mem A B) C) denK

theorem squared_radius_mem (K : Subfield ℝ) (o a b c : Plane) (d : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : sqDist o a = d) (hb : sqDist o b = d) (hc : sqDist o c = d)
    (A : sqDist a b ∈ K) (B : sqDist a c ∈ K) (C : sqDist b c ∈ K) : d ∈ K := by
  rw [squared_radius_formula o a b c d hab hac hbc ha hb hc]
  exact squaredCircumradius_mem K A B C

/-- If a squared radius is absent from the circumradius palette of a set,
any circle with this squared radius contains at most two of its sites. -/
theorem circle_le_two_of_excluded (B : Finset Plane) (o : Plane) (d : ℝ)
    (exclude : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → a ≠ c → b ≠ c →
      d ≠ squaredCircumradius (sqDist a b) (sqDist a c) (sqDist b c)) :
    (B.filter (fun z => sqDist o z = d)).card ≤ 2 := by
  classical
  let S := B.filter (fun z => sqDist o z = d)
  change S.card ≤ 2
  by_cases h : S.card ≤ 1
  · omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
  have get {v : Plane} (hv : v ∈ S) : v ∈ B ∧ sqDist o v = d := mem_filter.mp hv
  apply (card_le_card (t := {a,b}) ?_).trans card_le_two
  intro c hc
  by_contra hnot
  simp only [mem_insert,mem_singleton,not_or] at hnot
  have hac : a ≠ c := Ne.symm (show c ≠ a from hnot.1)
  have hbc : b ≠ c := Ne.symm (show c ≠ b from hnot.2)
  exact exclude a (get ha).1 b (get hb).1 c (get hc).1 hab hac hbc
    (squared_radius_formula o a b c d hab hac hbc
      (get ha).2 (get hb).2 (get hc).2)

/-- A circle of squared radius outside the internal squared-distance field
contains at most two sites. -/
theorem external_circle_le_two (K : Subfield ℝ) (B : Finset Plane) (o : Plane) (d : ℝ)
    (hd : d ∉ K) (internal : ∀ x ∈ B, ∀ y ∈ B, sqDist x y ∈ K) :
    (B.filter (fun z => sqDist o z = d)).card ≤ 2 := by
  apply circle_le_two_of_excluded
  intro a ha b hb c hc _ _ _ heq
  rw [heq] at hd
  exact hd (squaredCircumradius_mem K (internal a ha b hb) (internal a ha c hc)
    (internal b hb c hc))

/-- Distances from a fixed site whose squares fall outside the internal
field each account for at most two opposite sites. -/
theorem external_pin_count (K : Subfield ℝ) (B : Finset Plane) (p : Plane)
    (internal : ∀ x ∈ B, ∀ y ∈ B, sqDist x y ∈ K) :
    (B.filter (fun z => sqDist p z ∉ K)).card ≤
      ((B.filter (fun z => sqDist p z ∉ K)).image (fun z => sqDist p z)).card * 2 := by
  classical
  let E := B.filter (fun z => sqDist p z ∉ K)
  let D := E.image (fun z => sqDist p z)
  change E.card ≤ D.card * 2
  calc
    E.card = ∑ d ∈ D, (E.filter (fun z => sqDist p z = d)).card :=
      card_eq_sum_card_fiberwise (fun z hz => mem_image_of_mem _ hz)
    _ ≤ ∑ _d ∈ D, 2 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
      apply (card_le_card (t := B.filter (fun w => sqDist p w = sqDist p z)) ?_).trans
        (external_circle_le_two K B p (sqDist p z) (mem_filter.mp hz).2 internal)
      intro w hw
      obtain ⟨hwE,hweq⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hwE).1,hweq⟩
    _ = D.card * 2 := by simp

/-- A squared distance absent from both monochromatic chords and monochromatic
triangle circumradii has upstream unordered multiplicity at most the site count. -/
theorem excluded_length_rare_bound (A : Finset Plane) (tag : Plane → Bool) (d : ℝ)
    (internal : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → sqDist x y ≠ d^2)
    (triangles : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, tag a = tag b → tag a = tag c →
      a ≠ b → a ≠ c → b ≠ c →
      d^2 ≠ squaredCircumradius (sqDist a b) (sqDist a c) (sqDist b c)) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2 ≤ A.card := by
  classical
  let E := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have bounds (x : Plane) (hx : x ∈ A) : (E.filter (fun p => p.1 = x)).card ≤ 2 := by
    let B := A.filter (fun z => tag z ≠ tag x)
    let Q := B.filter (fun z => sqDist x z = d^2)
    have equal_tags {z w : Plane} (hz : z ∈ B) (hw : w ∈ B) : tag z = tag w := by
      have zt : tag z ≠ tag x := (mem_filter.mp hz).2
      have wt : tag w ≠ tag x := (mem_filter.mp hw).2
      cases tx : tag x <;> cases tz : tag z <;> cases tw : tag w <;> simp_all
    have bound : Q.card ≤ 2 := by
      apply circle_le_two_of_excluded
      intro a ha b hb c hc
      exact triangles a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1
        (equal_tags ha hb) (equal_tags ha hc)
    have incl : E.filter (fun p => p.1 = x) ⊆ Q.image (fun y => (x,y)) := by
      rintro ⟨z,y⟩ hz
      obtain ⟨inE,hzx⟩ := mem_filter.mp hz
      change z = x at hzx
      subst z
      obtain ⟨inA,len⟩ := mem_filter.mp inE
      obtain ⟨_,yA,_⟩ := mem_offDiag.mp inA
      have sq : sqDist x y = d^2 := congrArg (fun s : ℝ => s^2) len
      have different : tag y ≠ tag x := by
        intro htag
        exact internal x hx y yA htag.symm sq
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨yA,different⟩,sq⟩,rfl⟩
    exact (card_le_card incl).trans (card_image_le.trans bound)
  have total : E.card ≤ A.card * 2 := calc
    E.card = ∑ x ∈ A, (E.filter (fun p => p.1 = x)).card :=
      card_eq_sum_card_fiberwise (fun p hp => (mem_offDiag.mp (mem_filter.mp hp).1).1)
    _ ≤ ∑ _x ∈ A, 2 := sum_le_sum bounds
    _ = A.card * 2 := by simp
  change E.card / 2 ≤ A.card
  omega

/-- The subfield version of the finite-palette multiplicity bound. -/
theorem external_length_rare_bound (K : Subfield ℝ) (A : Finset Plane) (tag : Plane → Bool)
    (d : ℝ) (hd : d^2 ∉ K)
    (same : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → sqDist x y ∈ K) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2 ≤ A.card := by
  apply excluded_length_rare_bound A tag d
  · intro x hx y hy ht heq
    exact hd (heq ▸ same x hx y hy ht)
  · intro a ha b hb c hc ht1 ht2 _ _ _ heq
    rw [heq] at hd
    exact hd (squaredCircumradius_mem K (same a ha b hb ht1) (same a ha c hc ht2)
      (same b hb c hc (ht1.symm.trans ht2)))

end Erdos132.SubfieldCuts

#print axioms Erdos132.SubfieldCuts.squared_radius_formula
#print axioms Erdos132.SubfieldCuts.squared_radius_mem
#print axioms Erdos132.SubfieldCuts.excluded_length_rare_bound
#print axioms Erdos132.SubfieldCuts.external_circle_le_two
#print axioms Erdos132.SubfieldCuts.external_pin_count
#print axioms Erdos132.SubfieldCuts.external_length_rare_bound
