import Mathlib

/-! Transplant the integer midpoint identities and terminal sparse halves across a certified subdivision. -/
namespace W160CellCover
open W160NinePacket W160NineMeaning W160Subdivision
open scoped BigOperators

def Good (weights : Array ℕ) : Prop :=
  ∀ w : V → ℝ, Covers (mass weights) w → ∃ t : V → ℝ,
    (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧ (∑ x, t x) = 1/2 ∧ W160Interpolation.edge rel t t ≤ 1/25

theorem terminal (weights : Array ℕ) (policies : List (ℕ × ℕ))
    (hb : ∀ k, k < bank.size → bankOK k = true) (h : leafOK weights policies = true) :
    Good weights := by
  intro w hw
  obtain ⟨a,ha,h1,hcoords⟩ := hw
  obtain ⟨t,ht,hm,he⟩ := decoded_leaf weights policies hb h a ha h1
  refine ⟨t, fun x => ⟨(ht x).1, ?_⟩, hm, he⟩
  simpa only [W160Interpolation.mix, hcoords x] using (ht x).2

def midOK (src dst : Array ℕ) (p q : ℕ) : Bool :=
  (List.range 9).all fun i => (List.range 9).all fun x =>
    if i = p then decide (2 * digit dst[i]! x = digit src[p]! x + digit src[q]! x)
    else decide (digit dst[i]! x = digit src[i]! x)

theorem mid_eq (src dst : Array ℕ) (p q : V) (h : midOK src dst p.val q.val = true) :
    replaceEndpoint (mass src) p q = mass dst := by
  simp only [midOK, List.all_eq_true, List.mem_range] at h
  funext i x
  have hi := h i.val i.isLt x.val x.isLt
  by_cases hip : i = p
  · subst i
    simp only [if_pos rfl, decide_eq_true_eq] at hi
    have hn : 2 * (digit dst[p.val]! x.val : ℝ) =
        (digit src[p.val]! x.val : ℝ) + (digit src[q.val]! x.val : ℝ) := by exact_mod_cast hi
    simp only [replaceEndpoint, if_pos rfl, mass]
    linarith
  · have hne : i.val ≠ p.val := fun he => hip (Fin.ext he)
    simp only [if_neg hne, decide_eq_true_eq] at hi
    simp only [replaceEndpoint, if_neg hip, mass, hi]

theorem glue (src first second : Array ℕ) (p q : V) (hpq : p ≠ q)
    (hfirst : midOK src first p.val q.val = true) (hsecond : midOK src second q.val p.val = true)
    (goodFirst : Good first) (goodSecond : Good second) : Good src := by
  intro w hw
  rcases midpoint_covers (mass src) w p q hpq hw with h | h
  · exact goodFirst w ((mid_eq _ _ _ _ hfirst) ▸ h)
  · exact goodSecond w ((mid_eq _ _ _ _ hsecond) ▸ h)

end W160CellCover
