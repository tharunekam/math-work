/-
SPDX-License-Identifier: Apache-2.0
Ordered bounds for actual subsets of dependent lexicographic sums.
Used for both wide alphabet nodes and countable structural thin nodes.
-/
import W19RelativeTree
import W19FreedomBounds
namespace W19RelativeFibers
open Ordinal Set W19RelativeTree
variable {I : Type} [LinearOrder I] [WellFoundedLT I] {Z : I → Type}
variable [∀ i,LinearOrder (Z i)] [∀ i,WellFoundedLT (Z i)]
local instance : WellFoundedLT (Σₗ i : I,Z i) := sigmaWF Z

def fiber (S : Set (Σₗ i : I,Z i)) (i : I) : Set (Z i) := {x | toLex ⟨i,x⟩ ∈ S}

theorem restricted (S : Set (Σₗ i : I,Z i)) (J : Set I) (θ : Ordinal.{0})
    (hfirst : ∀ p ∈ S, (ofLex p).1 ∈ J)
    (hf : ∀ i ∈ J, typeLT (fiber S i) ≤ θ) :
    typeLT S ≤ θ * typeLT J := by
  classical
  have fit (i : J) : ∃ g : fiber S i.1 → θ.ToType, StrictMono g := by
    obtain ⟨f⟩ := Ordinal.type_le_iff'.mp ((hf i.1 i.2).trans_eq (Ordinal.type_toType θ).symm)
    exact ⟨f,fun _ _ h => f.map_rel_iff.mpr h⟩
  choose e he using fit
  let g (p : S) : J ×ₗ θ.ToType :=
    toLex (⟨(ofLex p.1).1,hfirst _ p.2⟩,e ⟨(ofLex p.1).1,hfirst _ p.2⟩ ⟨(ofLex p.1).2,p.2⟩)
  have mono : StrictMono g := by
    rintro ⟨⟨i,x⟩,hx⟩ ⟨⟨j,y⟩,hy⟩ hxy
    change Sigma.Lex (· < ·) (fun k (u v : Z k) => u<v) ⟨i,x⟩ ⟨j,y⟩ at hxy
    cases hxy with
    | left x y hij =>
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hij)
    | right x y h =>
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,he _ h⟩)
  have h := (RelEmbedding.ofMonotone g mono).ordinal_type_le
  simpa only [W19PinningLimit.type_lexProduct,Ordinal.type_toType] using h

theorem total (S : Set (Σₗ i : I,Z i)) (θ : Ordinal.{0})
    (hf : ∀ i, typeLT (fiber S i) ≤ θ) :
    typeLT S ≤ θ * typeLT I := by
  have u : typeLT (Set.univ : Set I) = typeLT I := (OrderIso.Set.univ (α := I)).ordinalType_congr
  simpa only [u] using restricted S Set.univ θ (fun _ _ => Set.mem_univ _) (fun i _ => hf i)

end W19RelativeFibers
