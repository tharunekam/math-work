/-
SPDX-License-Identifier: Apache-2.0
Three ordinary high word layers over any complete encoded lowest word
model. The model's finite natural-word bound is explicit in this interface.
-/
import W19SuffixBudget
namespace W19ThreeOuterBudget
open Ordinal Set W19FreedomProgram W19BoundedFreedom W19ShortlexFreedom W19FreedomBounds
open W19MarkedForest W19ForestExtraction W19SuffixAlphabet W19FourLevelExtraction W19SuffixBudget

def pathModel {X : Type} (e : X → W1) : Model 1 X where
  raw x := m1.raw (e x)
  paint x ts sh := m1.paint (e x) ts sh
  filler x := m1.filler (e x)
  faithful := by intro x ts sh h; exact m1.faithful h

abbrev outerModel {X : Type} (e : X → W1) := wordModel (wordModel (wordModel (pathModel e)))
abbrev encode3 {X : Type} (e : X → W1) : Tower3 X → W4 := wordMap (wordMap (wordMap e))

def Bottom {X : Type} [LinearOrder X] [WellFoundedLT X] (e : X → W1) : Prop :=
  ∀ (J : Set X) (c : Shape 0) (cs : List (Shape 0)),
    (ω : Ordinal.{0}) ^ ((cs.length+1 : ℕ) : Ordinal.{0}) ≤ typeLT J →
    Builds (pathModel e) J (c::cs)

theorem encoded {X : Type} (e : X → W1) (w : Tower3 X) (ts sh)
    (h : (outerModel e).paint w ts sh) : m4.paint (encode3 e w) ts sh :=
  word_paint_map _ (word_paint_map _ (word_paint_map e (fun _ _ _ h => h))) w ts sh h

theorem base_budget (δ : Ordinal.{0}) (hδ : 0 < δ) (e : Input δ → W1) (hbottom : Bottom e) :
    W19SuffixBudget.Budget δ 7 0 1 (wordModel (pathModel e)) := by
  intro S cs hproper hlarge
  rcases cs with _ | ⟨c,cs⟩
  · exact (hproper.1 rfl).elim
  · have hcast : (7 : Ordinal.{0}) < ω := by simpa using Ordinal.natCast_lt_omega0 7
    have one : 1 ≤ δ + (0 : ℕ) := by simpa only [Nat.cast_zero,add_zero] using Order.one_le_iff_pos.mpr hδ
    have hω : (ω : Ordinal.{0}) ≤ expn δ 0 := by
      simpa only [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ordinal.omega0_pos one
    apply builds_upper_word (pathModel e) (expn δ 0) (7 : Ordinal.{0}) (typeInput δ)
      (rank_big δ 0) (Ordinal.one_lt_opow.mpr ⟨Ordinal.one_lt_omega0,by norm_num⟩)
      ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (hcast.trans_le hω))
      (rank_principal δ 0) S c cs hlarge
    intro d hd J hh
    have hg : Proper 7 1 d := hproper.2.2 d hd
    rcases d with _ | ⟨x,xs⟩
    · exact (hg.1 rfl).elim
    · apply hbottom J x xs
      exact ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        (show ((xs.length+1 : ℕ) : Ordinal.{0}) < 7 by exact_mod_cast hg.2.1)).le.trans hh

theorem prev (δ : Ordinal.{0}) (hδ : 0 < δ) (e : Input δ → W1) (hb : Bottom e) :
    W19SuffixBudget.Budget δ 7 1 2 (wordModel (wordModel (pathModel e))) :=
  W19SuffixBudget.step δ 7 0 1 (by decide) _ (typeTower1 δ) (base_budget δ hδ e hb)

theorem seed_image3 {X : Type} (e : X → W1) (S : Set (Tower3 X)) (b : ℕ) (sh : Shape 4)
    (p : Program S (weight 4 sh))
    (hp : ∀ ts r, p.Runs ts r → r.1.len=b ∧ (outerModel e).paint r.1 ts (some sh)) :
    ∃ q : Program (encode3 e '' S) (weight 4 sh),
      W19FixedLengthPrograms.SeedSpec (encode3 e '' S) b sh q := by
  let f : S → encode3 e '' S := fun x => ⟨encode3 e x.1,Set.mem_image_of_mem _ x.2⟩
  refine ⟨p.map f,?_⟩
  intro ts r hr
  obtain ⟨x,hx,rfl⟩ := Program.runs_map hr
  obtain ⟨hlen,paint⟩ := hp _ _ hx
  exact ⟨hlen,encoded e _ _ _ paint⟩
end W19ThreeOuterBudget
