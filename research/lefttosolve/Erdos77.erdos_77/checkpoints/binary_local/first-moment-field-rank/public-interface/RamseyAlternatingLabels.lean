module
public import RamseyAlternatingRank
public import Mathlib.LinearAlgebra.Dimension.Free

public section

namespace Erdos77Alternating

open LinearMap Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Every vector has a label consisting of half the rank in coordinates
and one extra field value. Equal labels force orthogonality. -/
theorem exists_orthogonal_labels (B : LinearMap.BilinForm K V) (alt : B.IsAlt) :
    ∃ d : ℕ, 2*d=finrank K (LinearMap.range B) ∧
      ∃ label : V → (Fin d → K)×K, ∀ x y,label x=label y → B x y=0 := by
  classical
  obtain ⟨W,self,rank⟩ := exists_half_rank_quotient B alt
  let b := Module.finBasis K (V ⧸ W)
  let rep (q : V ⧸ W) : V := Classical.choose (W.mkQ_surjective q)
  have right (q : V ⧸ W) : W.mkQ (rep q)=q := Classical.choose_spec (W.mkQ_surjective q)
  let label (x : V) := (b.equivFun (W.mkQ x),B (rep (W.mkQ x)) x)
  refine ⟨_,rank,label,?_⟩
  intro x y equal
  have coset : W.mkQ x=W.mkQ y := b.equivFun.injective (congrArg Prod.fst equal)
  let z := rep (W.mkQ x)
  have trace := congrArg Prod.snd equal
  change B z x=B (rep (W.mkQ y)) y at trace
  rw [←coset] at trace
  have inside {a c : V} (h : W.mkQ a=W.mkQ c) : a-c∈W := by
    rw [←W.ker_mkQ]
    change W.mkQ (a-c)=0
    rw [map_sub,h,sub_self]
  have xz : x-z∈W := inside (right _).symm
  have xy : x-y∈B.orthogonal W := by
    rw [self]
    exact inside coset
  have h : B (x-z) (x-y)=0 := xy (x-z) xz
  have zero : B z (x-y)=0 := by rw [map_sub,trace,sub_self]
  rw [map_sub,LinearMap.sub_apply,zero,sub_zero,map_sub,alt.self_eq_zero,zero_sub,neg_eq_zero] at h
  exact h

end Erdos77Alternating

#print axioms Erdos77Alternating.exists_orthogonal_labels
