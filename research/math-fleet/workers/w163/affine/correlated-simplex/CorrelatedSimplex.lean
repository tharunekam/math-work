import Mathlib

namespace W163.CorrelatedSimplex

-- The projection argument: an injective restriction into a span of a finite
-- list of rows bounds the rank of the common evaluation space.
theorem projectedRank {K V W I : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Fintype I] (S : Submodule K V) (P : V →ₗ[K] W) (b : I → W)
    (hinj : Set.InjOn P (S : Set V))
    (hs : ∀ x ∈ S, P x ∈ Submodule.span K (Set.range b)) :
    Module.finrank K S ≤ Fintype.card I := by
  let f : S →ₗ[K] Submodule.span K (Set.range b) :=
    (P.comp S.subtype).codRestrict _ (fun x => hs x x.property)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply hinj x.property y.property
    exact congrArg Subtype.val h
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans
    (finrank_range_le_card (R := K) b)

theorem commonSpanBudget {K V W I J : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Fintype J] (S : Submodule K V) (P : V →ₗ[K] W)
    (a : I → V) (b : J → W)
    (hS : S ≤ Submodule.span K (Set.range a))
    (hinj : Set.InjOn P (S : Set V))
    (hrow : ∀ i, P (a i) ∈ Submodule.span K (Set.range b)) :
    Module.finrank K S ≤ Fintype.card J := by
  have hm : Submodule.span K (Set.range a) ≤
      (Submodule.span K (Set.range b)).comap P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hrow i
  exact projectedRank S P b hinj (fun x hx => hm (hS hx))

-- A collapsed simplex triangle contributes the zero row.
theorem collapsedTriangle {A B W : Type*} [Zero W]
    (f : A → B) (g : B → B → B → W)
    (h12 : ∀ a c, g a a c = 0)
    (h13 : ∀ a b, g a b a = 0)
    (h23 : ∀ a b, g a b b = 0)
    (x y z : A) :
    g (f x) (f y) (f z) = 0 ∨
      (f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z) := by
  classical
  by_cases hxy : f x = f y
  · left
    rw [hxy]
    exact h12 _ _
  by_cases hxz : f x = f z
  · left
    rw [hxz]
    exact h13 _ _
  by_cases hyz : f y = f z
  · left
    rw [hyz]
    exact h23 _ _
  exact Or.inr ⟨hxy, hxz, hyz⟩

-- The cubic exponent in the overlap second moment.
theorem overlapCubic (t k : ℤ) (ht : 0 ≤ t) (hk : t ≤ k) :
    t*(t^2-1) ≤ t*(k^2-1) := by
  have ha : 0 ≤ k-t := by omega
  have hb : 0 ≤ k+t := by omega
  have hc : t^2 ≤ k^2 := by nlinarith [mul_nonneg ha hb]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hc 1) ht

theorem overlapGap (t h c : ℤ) :
    -6*t*h+t*(t^2-1) = -t*(6*h-t^2+1) := by ring

#print axioms projectedRank
#print axioms commonSpanBudget
#print axioms collapsedTriangle
#print axioms overlapCubic
#print axioms overlapGap

end W163.CorrelatedSimplex
