import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace Erdos203.IndependentLift

/-- The flags specify which of the two translates in a direction are available. -/
def lineFlag (low high bit : Bool) : Bool := if bit then high else low

/-- A cover of the four points of the affine plane over F₂ either contains
opposite parallel lines or contains the full three-line pencil through a point. -/
theorem binary_cover_iff (x0 x1 y0 y1 d0 d1 : Bool) :
    (∀ k l : Bool,
      (lineFlag x0 x1 k || lineFlag y0 y1 l || lineFlag d0 d1 (Bool.xor k l)) = true) ↔
    ((x0 && x1 || y0 && y1 || d0 && d1) = true ∨
      ∃ k l : Bool,
        (lineFlag x0 x1 k && lineFlag y0 y1 l && lineFlag d0 d1 (Bool.xor k l)) = true) := by
  revert x0 x1 y0 y1 d0 d1
  decide

/-- The vertical line and the family of finite slopes through the origin
cover a two-dimensional vector space over any field. -/
theorem pencil_covers {K : Type*} [Field K] (u v : K) :
    u = 0 ∨ ∃ s : K, s * u + v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  · right
    refine ⟨-v / u, ?_⟩
    rw [div_mul_cancel₀ _ hu]
    exact neg_add_cancel _

/-- Solving a normalized affine character for its second coordinate. -/
def lineEquiv {K : Type*} [Field K] (a c : K) :
    {z : K × K // a * z.1 + z.2 = c} ≃ K where
  toFun z := z.1.1
  invFun k := ⟨(k, c - a * k), by dsimp; abel⟩
  left_inv := by
    rintro ⟨⟨k, l⟩, h⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp at h ⊢
      rw [← h]
      abel
  right_inv _ := rfl

/-- A normalized prime-field row has q²−q escaping children. -/
theorem line_escape_count {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a c : K) :
    Fintype.card {z : K × K // ¬ a * z.1 + z.2 = c} =
      Fintype.card K * Fintype.card K - Fintype.card K := by
  rw [Fintype.card_subtype_compl (fun z : K × K => a * z.1 + z.2 = c),
    Fintype.card_prod, Fintype.card_congr (lineEquiv a c)]

/-- Once independent CRT coordinates are identified, exact joint escape counts
multiply even for different coordinate types and different local predicates. -/
theorem independent_escape_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (hit : (i : ι) → X i → Bool) :
    Fintype.card {f : (i : ι) → X i // ∀ i, hit i (f i) = false} =
      ∏ i, Fintype.card {x : X i // hit i x = false} := by
  classical
  let e : {f : (i : ι) → X i // ∀ i, hit i (f i) = false} ≃
      ((i : ι) → {x : X i // hit i x = false}) := {
    toFun := fun f i => ⟨f.val i, f.property i⟩
    invFun := fun g => ⟨fun i => (g i).val, fun i => (g i).property⟩
    left_inv := by
      intro f
      apply Subtype.ext
      rfl
    right_inv := by
      intro g
      funext i
      apply Subtype.ext
      rfl }
  exact (Fintype.card_congr e).trans Fintype.card_pi

end Erdos203.IndependentLift
