import IntegralTranspose

/-! Recovering exactness of a finite free integral chain segment from exactness
of the two neighboring dual segments. -/
namespace W112.BidualExact

open LinearMap Module

variable {R : Type*} [CommRing R] {E A B C : Type*}
  [AddCommGroup E] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R E] [Module R A] [Module R B] [Module R C]

/-- Evaluation intertwines a map with its double transpose on each vector. -/
theorem evaluate_map (f : A →ₗ[R] B) (a : A) :
    f.dualMap.dualMap (Dual.eval R A a) = Dual.eval R B (f a) := rfl

/-- An exact pair of double transposes descends to the original pair
when the source evaluation is onto and the other evaluations are injective. -/
theorem exact_of_bidual (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (ha : Function.Surjective (Dual.eval R A))
    (hb : Function.Injective (Dual.eval R B))
    (hc : Function.Injective (Dual.eval R C))
    (exactness : Function.Exact f.dualMap.dualMap g.dualMap.dualMap) :
    Function.Exact f g := by
  intro b
  constructor
  · intro z
    have zb : g.dualMap.dualMap (Dual.eval R B b) = 0 := by
      rw [evaluate_map,z,map_zero]
    obtain ⟨u,hu⟩ := (exactness _).mp zb
    obtain ⟨a,rfl⟩ := ha u
    rw [evaluate_map] at hu
    exact ⟨a,hb hu⟩
  · rintro ⟨a,rfl⟩
    apply hc
    rw [map_zero,←evaluate_map]
    exact (exactness _).mpr ⟨Dual.eval R A a,evaluate_map f a⟩

/-- Consecutively exact duals of a finite free complex over a PID imply
exactness of the original integral chain segment. -/
theorem finite_free_exact_of_dual [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R E] [Module.Free R E] [Module.Finite R A] [Module.Free R A]
    [Module.IsReflexive R B] [Module.IsReflexive R C]
    (e : E →ₗ[R] A) (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (gf : Function.Exact g.dualMap f.dualMap)
    (fe : Function.Exact f.dualMap e.dualMap) : Function.Exact f g := by
  have bid := W112.IntegralTranspose.finite_free_dual_exact g.dualMap f.dualMap e.dualMap gf fe
  exact exact_of_bidual f g (Module.bijective_dual_eval R A).surjective
    (Module.bijective_dual_eval R B).injective (Module.bijective_dual_eval R C).injective bid

end W112.BidualExact
