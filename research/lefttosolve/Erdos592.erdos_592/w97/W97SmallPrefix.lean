/- SPDX-License-Identifier: Apache-2.0 -/
import W19SpeckerNegative
import W19NeighborhoodPruning
import W19CliqueSubdivision

/-! An order-free countable induced-subgraph requirement may be inserted into
a small initial segment of Specker's counterexample. -/
namespace W97SmallPrefix
open Ordinal Set SimpleGraph
open scoped SimpleGraph

variable {U V : Type*}

/-- Retain the old graph outside P. Within P keep precisely the edges carried
by e, leaving unused prefix vertices isolated. -/
private def plant (H : SimpleGraph U) (G : SimpleGraph V) (P : Set V) (e : U ↪ V) :
    SimpleGraph V where
  Adj x y := (∃ i j : U, e i = x ∧ e j = y ∧ H.Adj i j) ∨
    (x ∉ P ∧ y ∉ P ∧ G.Adj x y)
  symm.symm x y h := by
    rcases h with ⟨i,j,hi,hj,ij⟩ | ⟨hx,hy,xy⟩
    · exact Or.inl ⟨j,i,hj,hi,ij.symm⟩
    · exact Or.inr ⟨hy,hx,xy.symm⟩
  loopless.irrefl x h := by
    rcases h with ⟨i,j,hi,hj,ij⟩ | ⟨_,_,xx⟩
    · exact ij.ne (e.injective (hi.trans hj.symm))
    · exact xx.ne rfl

private theorem on_image (H : SimpleGraph U) (G : SimpleGraph V) (P : Set V)
    (e : U ↪ V) (he : ∀ i, e i ∈ P) (i j : U) :
    (plant H G P e).Adj (e i) (e j) ↔ H.Adj i j := by
  constructor
  · rintro (⟨a,b,ha,hb,ab⟩ | ⟨hi,_,_⟩)
    · simpa only [e.injective ha, e.injective hb] using ab
    · exact (hi (he i)).elim
  · intro h
    exact Or.inl ⟨i,j,rfl,rfl,h⟩

private theorem triangle_free (H : SimpleGraph U) (G : SimpleGraph V) (P : Set V)
    (e : U ↪ V) (he : ∀ i, e i ∈ P) (hH : H.CliqueFree 3) (hG : G.CliqueFree 3) :
    (plant H G P e).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases xy with ⟨i,j,rfl,rfl,ij⟩ | ⟨hx,hy,gxy⟩
  · rcases xz with ⟨a,k,ha,rfl,ak⟩ | ⟨hx,_,_⟩
    · exact hH {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨ij, (e.injective ha) ▸ ak,
          (on_image H G P e he j k).mp yz⟩)
    · exact hx (he i)
  · rcases xz with ⟨i,_,hi,_,_⟩ | ⟨_,_,gxz⟩
    · exact hx (hi ▸ he i)
    · rcases yz with ⟨j,_,hj,_,_⟩ | ⟨_,_,gyz⟩
      · exact hy (hj ▸ he j)
      · exact hG {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨gxy,gxz,gyz⟩)

/-- On the canonical ordinal carrier, every triangle-free countable graph H
can occur induced inside an initial segment of type omega, while the ambient
graph is triangle-free and has no independent set of the full order type.
This holds for every negative principal partition ordinal above omega. -/
theorem prefix_obstruction {β : Ordinal.{0}} (hω : ω < ω ^ β)
    (negative : ¬ OrdinalCardinalRamsey (ω ^ β) (ω ^ β) 3)
    (H : SimpleGraph U) [Countable U] (hH : H.CliqueFree 3) :
    ∃ (G : SimpleGraph (ω ^ β).ToType) (z : (ω ^ β).ToType) (f : H ↪g G),
      typeLT (Iio z) = ω ∧ (∀ i, f i < z) ∧ G.CliqueFree 3 ∧
      ∀ S : Set (ω ^ β).ToType, G.IsIndepSet S → typeLT S ≠ ω ^ β := by
  classical
  let V := (ω ^ β).ToType
  have hV : typeLT V = ω ^ β := type_toType _
  have neg := mt (W19OrdinalCoreNarrow.ordinalCardinalRamsey_triangle_iff (ω ^ β)).mpr negative
  push Not at neg
  obtain ⟨G,hG,bad⟩ := neg
  obtain ⟨z,hz⟩ := typein_surj (α := V) LT.lt (hω.trans_eq hV.symm)
  let P : Set V := Iio z
  have hP : typeLT P = ω := (type_Iio_lt z).trans hz
  obtain ⟨o⟩ := type_eq.mp (type_nat_lt.trans hP.symm)
  obtain ⟨code,hcode⟩ := exists_injective_nat U
  let e : U ↪ V := ⟨fun i => (o (code i)).val,
    Subtype.val_injective.comp (o.injective.comp hcode)⟩
  have he (i : U) : e i ∈ P := (o (code i)).property
  let f : H ↪g plant H G P e := ⟨e, fun {i j} => on_image H G P e he i j⟩
  refine ⟨plant H G P e,z,f,hP,he,triangle_free H G P e he hH hG,?_⟩
  intro S hS hfull
  have hind : G.IsIndepSet (S \ P) := by
    intro x hx y hy ne adj
    exact hS hx.1 hy.1 ne (Or.inr ⟨hx.2,hy.2,adj⟩)
  exact bad (S \ P) hind
    (W19NeighborhoodPruning.delete_small hV S hfull P (hP.trans_lt hω))

/-- Specker provides the negative example at exponent three. -/
theorem at_omega_cubed (H : SimpleGraph U) [Countable U] (hH : H.CliqueFree 3) :
    ∃ (G : SimpleGraph (ω ^ (3 : Ordinal.{0})).ToType)
      (z : (ω ^ (3 : Ordinal.{0})).ToType) (f : H ↪g G),
      typeLT (Iio z) = ω ∧ (∀ i, f i < z) ∧ G.CliqueFree 3 ∧
      ∀ S : Set (ω ^ (3 : Ordinal.{0})).ToType,
        G.IsIndepSet S → typeLT S ≠ ω ^ (3 : Ordinal.{0}) := by
  refine prefix_obstruction ?_ W19SpeckerNegative.not_Ramsey_three H hH
  calc
    ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
    _ < ω ^ (3 : Ordinal.{0}) := (opow_lt_opow_iff_right one_lt_omega0).mpr (by norm_num)

/-- W19's exact once-subdivided clique appears inside the initial omega. -/
theorem specker_with_induced_subdivision :
    ∃ (G : SimpleGraph (ω ^ (3 : Ordinal.{0})).ToType)
      (z : (ω ^ (3 : Ordinal.{0})).ToType)
      (f : W19CliqueSubdivision.subdivision ↪g G),
      typeLT (Iio z) = ω ∧ (∀ i, f i < z) ∧ G.CliqueFree 3 ∧
      ∀ S : Set (ω ^ (3 : Ordinal.{0})).ToType,
        G.IsIndepSet S → typeLT S ≠ ω ^ (3 : Ordinal.{0}) := by
  apply at_omega_cubed
  classical
  intro s hs
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  cases a <;> cases b <;> cases c <;>
    simp [W19CliqueSubdivision.subdivision, W19CliqueSubdivision.incidence] at *

end W97SmallPrefix
