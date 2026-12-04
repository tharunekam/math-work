/- SPDX-License-Identifier: Apache-2.0
One sorted CNF increment as an ordinal representation with its physical
code and inherited uniform large-family budget.
-/
import W19FourBlockParameters
import W19RelativeLayer
import W19ThinTop
namespace W19ChainStage
open Ordinal Cardinal W19FourBlockParameters W19RelativeTree W19RelativeLayer W19MarkedForest
open W19FourLevelExtraction W19ShortlexFreedom

theorem stage {X Y : Type} [LinearOrder X] [WellFoundedLT X] {h : ℕ}
    (p t b : Ordinal.{0}) (P : Step p t b) (hc : t.card ≤ ℵ₀)
    (hX : typeLT X=A p) (m : Model h Y) (e : X → Y) (prev : budget m e (ω^b)) :
    ∃ tree : Tree X, typeLT (Leaf tree)=A (p+ω^t) ∧
      budget (wordModel m) (encode e tree) ((A p)^(10 : ℕ)) := by
  obtain ⟨tree,ft,he⟩ := W19RelativeRepresentation.represents (ω^p) hX
    (Ordinal.opow_pos _ Ordinal.omega0_pos) (cap t) (cap_countable hc)
  exact ⟨tree,by rw [he,hX,P.output],
    step m e (ω^p) b hX P.big P.omega_lt P.threshold_lt P.principal prev tree (cap t) ft
      (P.capacity _ le_rfl)⟩

theorem top {X Y : Type} [LinearOrder X] [WellFoundedLT X] {h : ℕ}
    (p t b : Ordinal.{0}) (P : Step p t b) (hc : t.card ≤ ℵ₀)
    (hX : typeLT X=A p) (m : Model h Y) (e : X → Y) (prev : budget m e (ω^b)) :
    ∃ f : ℕ → Tree X, typeLT (Leaf (.thin f))=A (p+ω^t) ∧
      (∀ i,typeLT (Leaf (f i))<A (p+ω^t)) ∧
      budget (wordModel m) (encode e (.thin f)) ((A p)^(10 : ℕ)) := by
  obtain ⟨f,fit,he,hsmall⟩ := W19ThinTop.exists_thin (ω^p) (cap t) hX
    (Ordinal.opow_pos _ Ordinal.omega0_pos) (cap_countable hc) (cap_limit t)
  refine ⟨f,by rw [he,hX,P.output],?_,?_⟩
  · intro i; simpa only [hX,P.output] using hsmall i
  · exact step m e (ω^p) b hX P.big P.omega_lt P.threshold_lt P.principal prev _ _ fit
      (P.capacity _ le_rfl)
end W19ChainStage
