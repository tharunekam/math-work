/- SPDX-License-Identifier: Apache-2.0
A rank-controlled wide/thin leaf representation for transfinite powers
of omega-power alphabets, preserving the original ordinal order type.
-/
import W19LimitAlphabetSum
import W19RelativeTree
import W19PinningLimit
namespace W19RelativeRepresentation
open Ordinal Set Cardinal W19RelativeTree
theorem constant_wide {A : Type} [LinearOrder A] [WellFoundedLT A] (t : Tree A) :
    typeLT (Leaf (.wide (fun _ : A => t))) = (typeLT (Leaf t)) * typeLT A := by
  let e : Leaf (.wide (fun _ : A => t)) ≃o A ×ₗ Leaf t :=
    { toFun := fun ⟨i,x⟩ => toLex (i,x)
      invFun := fun ⟨i,x⟩ => ofWide i x
      left_inv := by rintro ⟨i,x⟩; rfl
      right_inv := by rintro ⟨i,x⟩; rfl
      map_rel_iff' := by
        rintro ⟨i,x⟩ ⟨j,y⟩
        change toLex (i,x) ≤ toLex (j,y) ↔
          toLex (⟨i,x⟩ : Sigma (fun _ : A => Leaf t)) ≤ toLex ⟨j,y⟩
        rw [Prod.Lex.toLex_le_toLex,Sigma.Lex.le_def]
        constructor
        · rintro (h|⟨h,hh⟩)
          · exact Or.inl h
          · change i=j at h
            subst j; exact Or.inr ⟨rfl,hh⟩
        · rintro (h|⟨h,hh⟩)
          · exact Or.inl h
          · change i=j at h
            subst j; exact Or.inr ⟨rfl,hh⟩ }
  exact e.ordinalType_congr.trans (W19PinningLimit.type_lexProduct A (Leaf t))

theorem represents {A : Type} [LinearOrder A] [WellFoundedLT A]
    (base : Ordinal.{0}) (hA : typeLT A = ω^base) (hp : 0<base)
    (r : Ordinal.{0}) (hc : r.card ≤ ℵ₀) :
    ∃ t : Tree A, Fits t r ∧ typeLT (Leaf t)=(typeLT A)^r := by
  classical
  have ha : 1<typeLT A := by rw [hA]; exact Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0,hp.ne'⟩
  induction r using Ordinal.limitRecOn with
  | zero => exact ⟨.leaf,Fits.leaf,by rw [Ordinal.opow_zero,type_leaf]⟩
  | add_one r ih =>
    have hr : r<r+1 := by exact Order.lt_succ _
    obtain ⟨t,ht,he⟩ := ih ((Ordinal.card_le_card hr.le).trans hc)
    exact ⟨.wide (fun _ => t),Fits.wide (fun _ => ⟨r,hr,ht⟩),
      by rw [constant_wide,he,Ordinal.opow_add_one]⟩
  | limit r hr ih =>
    obtain ⟨s,hs,cof⟩ := W19LimitAlphabetSum.enumerate r hr.bot_lt hc
    have H (i : ℕ) := ih (s i) (hs i) ((Ordinal.card_le_card (hs i).le).trans hc)
    choose t ht he using H
    refine ⟨.thin t,Fits.thin (fun i => ⟨s i,hs i,ht i⟩),?_⟩
    have pr : IsPrincipal (· + ·) ((typeLT A)^r) := by
      rw [hA,←Ordinal.opow_mul]
      exact Ordinal.isPrincipal_add_omega0_opow _
    exact W19LimitAlphabetSum.cofinal_sum (fun i => Leaf (t i)) (typeLT A) r ha hr pr s hs cof he
end W19RelativeRepresentation
