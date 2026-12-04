/- SPDX-License-Identifier: Apache-2.0
A countable limit representation with its outer thin coordinate exposed.
Full subsets retain arbitrarily large genuine seeds with a large fiber.
-/
import W19RelativeRepresentation
import W19BranchRank
namespace W19ThinTop
open Ordinal Set Cardinal W19RelativeTree

theorem exists_thin {A : Type} [LinearOrder A] [WellFoundedLT A] (base r : Ordinal.{0})
    (hA : typeLT A=ω^base) (hp : 0<base) (hc : r.card ≤ ℵ₀) (hr : Order.IsSuccLimit r) :
    ∃ f : ℕ → Tree A, Fits (.thin f) r ∧ typeLT (Leaf (.thin f))=(typeLT A)^r ∧
      ∀ i, typeLT (Leaf (f i)) < (typeLT A)^r := by
  have ha : 1<typeLT A := by rw [hA]; exact Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0,hp.ne'⟩
  obtain ⟨s,hs,cof⟩ := W19LimitAlphabetSum.enumerate r hr.bot_lt hc
  have H (i : ℕ) := W19RelativeRepresentation.represents base hA hp (s i)
    ((Ordinal.card_le_card (hs i).le).trans hc)
  choose f ht he using H
  have pr : IsPrincipal (· + ·) ((typeLT A)^r) := by
    rw [hA,←Ordinal.opow_mul]; exact Ordinal.isPrincipal_add_omega0_opow _
  exact ⟨f,Fits.thin (fun i => ⟨s i,hs i,ht i⟩),
    W19LimitAlphabetSum.cofinal_sum (fun i => Leaf (f i)) (typeLT A) r ha hr pr s hs cof he,
    fun i => (he i).trans_lt ((Ordinal.opow_lt_opow_iff_right ha).mpr (hs i))⟩

theorem fresh_fiber {Z : ℕ → Type} [∀ i,LinearOrder (Z i)] [∀ i,WellFoundedLT (Z i)]
    (S : Set (Σₗ i : ℕ, Z i)) (lo hi : Ordinal.{0}) (hl : 0<lo) (lh : lo<hi)
    (pl : IsPrincipal (· + ·) lo) (ph : IsPrincipal (· + ·) hi)
    (large : hi ≤ typeLT S) (small : ∀ i,typeLT (Z i)<hi) :
    ∀ t, ∃ i>t, lo ≤ typeLT {x : S | W19LimitAlphabetSum.key x.1=i} := by
  let key : S → ℕ := fun x => W19LimitAlphabetSum.key x.1
  have mono : Monotone key := by
    intro x y h
    rcases Sigma.Lex.le_def.mp h with h|⟨h,_⟩
    · exact h.le
    · exact h.le
  rcases W19BranchRank.rank_split key mono lo hi hl lh pl ph large with ⟨i,h⟩ | h
  · have sub : {x : (Σₗ j : ℕ, Z j) | x∈S ∧ W19LimitAlphabetSum.key x=i} ⊆
        {x | W19LimitAlphabetSum.key x=i} := fun _ hx => hx.2
    have hh := W19PinningLimit.type_subtype_filter S (fun x => W19LimitAlphabetSum.key x=i)
    have smallFiber := ((Ordinal.type_mono sub).trans_eq (W19LimitAlphabetSum.fiber Z i)).trans_lt (small i)
    exact (not_le_of_gt (hh.trans_lt smallFiber) h).elim
  · exact h
end W19ThinTop
