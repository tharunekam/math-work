import LinearizeTruePhysicalRow
import DisjointFrozenPlanarRows
import CompleteVariableStepPlanarBoxes

open Finset OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- All true marked heights of a row in one of the physical rectangles
obey a single affine mixed-difference law. Only one marked height is
needed to select its original generator dictionary. -/
theorem frozen_original_planar_box_law {I : Type*} {p m H pOut : ℕ} [Fact p.Prime]
    (A : Finset ((Fin 1 → ZMod p) × ZMod p))
    (F : (Fin 1 → ZMod p) → ZMod p → (I → ZMod pOut)) (axes : List (Equiv.Perm (Fin 1)))
    (v : ℕ) (r : ℝ) (c : TruePhysicalChartPackage 0 p I pOut) (genuine : c.genuine A F axes v r)
    (P : OrdinaryAPPartition H) (b : P.Label) (j : Fin (P.length b)) (a slope : Fin m → ZMod p)
    (q y : ZMod p) (K L : ℕ) (kp : 2≤K) (length : K≤2*L) (x : Fin 1 → ZMod p)
    (listed : ∀ z, (x,z) ∈ c.sites → ∀ χ ∈ c.generators (x-c.origin), ∃ i,
      AddChar.zmodAddEquiv.symm χ=a i+(P.index ⟨b,j⟩).val • slope i)
    (flat : ∀ i (k : Fin (2*L)), ‖AddChar.zmodAddEquiv (a i+(P.index ⟨b,j⟩).val • slope i)
      (k.val • ((P.stride b:ZMod p)*q))-1‖≤1) :
    let step := (P.stride b:ZMod p)*q
    let h := x-c.origin
    ∃ B : I → ZMod pOut, ∀ t : Fin K, (x,y+t.val • step) ∈ c.sites →
      mixed (fun w => F w (y+t.val • step)) c.origin h = B+t.val • c.vertical h step := by
  classical
  intro step h
  let J := univ.filter (fun t : Fin K => (x,y+t.val • step) ∈ c.sites)
  let f := fun i : Fin m => a i+(P.index ⟨b,j⟩).val • slope i
  let values := univ.image f
  have orig (t : Fin K) (ht : t ∈ J) : (x,y+t.val • step) ∈ c.sites := (mem_filter.mp ht).2
  have dict (nonempty : J.Nonempty) (χ) (hχ : χ ∈ c.generators (x-c.origin)) :
      AddChar.zmodAddEquiv.symm χ ∈ values := by
    obtain ⟨t,ht⟩ := nonempty
    obtain ⟨i,hi⟩ := listed _ (orig t ht) χ hχ
    exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
  have frozen (u : ZMod p) (hu : u ∈ values) (k : ℕ) (hk : k<K) :
      ‖AddChar.zmodAddEquiv u (k • step)-1‖≤1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact flat i ⟨k,hk.trans_le length⟩
  obtain ⟨B,law⟩ := linearize_true_physical_row A F axes v r c genuine x y step K kp J values orig dict frozen
  exact ⟨B,fun t ht => law t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

end E138Regularity.PhysicalProbeSampling
