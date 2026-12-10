import Mathlib

namespace Erdos552

/-- The even/odd walk generators associated to an operator and a prescribed image. -/
def rootWalkGenerators {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (P : V →ₗ[𝕜] V) (x y : V) : Set V :=
  {v | ∃ n : ℕ, v = (P : V → V)^[n] x ∨ v = (P : V → V)^[n] y}

/-- Squaring an endomorphism forces it to commute with its square. -/
theorem root_commutes_with_square {V : Type*}
    (P R : V → V) (hR : ∀ v, R (R v) = P v) (v : V) :
    R (P v) = P (R v) := by
  rw [← hR v, ← hR (R v)]

/-- Equal images propagate through every iterate of a common commuting operator. -/
theorem root_walk_agrees {V : Type*}
    (P R T : V → V)
    (hR : ∀ v, R (P v) = P (R v))
    (hT : ∀ v, T (P v) = P (T v))
    (v : V) (h : R v = T v) (n : ℕ) :
    R (P^[n] v) = T (P^[n] v) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [Function.iterate_succ_apply', hR, hT, ih]

/-- Linear maps agreeing on a set agree on its entire linear span. -/
theorem root_agrees_on_span {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (R T : V →ₗ[𝕜] V) (S : Set V)
    (h : ∀ v ∈ S, R v = T v)
    (v : V) (hv : v ∈ Submodule.span 𝕜 S) : R v = T v := by
  have hle : Submodule.span 𝕜 S ≤ LinearMap.ker (R - T) := by
    apply Submodule.span_le.mpr
    intro w hw
    apply LinearMap.mem_ker.mpr
    change R w - T w = 0
    exact sub_eq_zero.mpr (h w hw)
  have hw := LinearMap.mem_ker.mp (hle hv)
  change R v - T v = 0 at hw
  exact sub_eq_zero.mp hw

/-- Prescribing one image of a square root fixes the whole even/odd Krylov span.
    This does not assume positivity, symmetry, finite dimension or invertibility. -/
theorem root_forced_on_walk_span {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (P R T : V →ₗ[𝕜] V) (x y : V)
    (hR : ∀ v, R (R v) = P v) (hT : ∀ v, T (T v) = P v)
    (hxR : R x = y) (hxT : T x = y)
    (v : V) (hv : v ∈ Submodule.span 𝕜 (rootWalkGenerators P x y)) :
    R v = T v := by
  have hx : R x = T x := hxR.trans hxT.symm
  have hy : R y = T y := by
    calc
      R y = R (R x) := congrArg R hxR.symm
      _ = P x := hR x
      _ = T (T x) := (hT x).symm
      _ = T y := congrArg T hxT
  apply root_agrees_on_span R T (rootWalkGenerators P x y) _ v hv
  intro w hw
  obtain ⟨n, hn⟩ := hw
  rcases hn with e | e
  · rw [e]
    exact root_walk_agrees P R T (root_commutes_with_square P R hR)
      (root_commutes_with_square P T hT) x hx n
  · rw [e]
    exact root_walk_agrees P R T (root_commutes_with_square P R hR)
      (root_commutes_with_square P T hT) y hy n

/-- Full even/odd walk span gives uniqueness of every linear square root
    with the prescribed image, including irregular graph adjacency roots. -/
theorem root_unique_of_full_walk_span {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (P R T : V →ₗ[𝕜] V) (x y : V)
    (hR : ∀ v, R (R v) = P v) (hT : ∀ v, T (T v) = P v)
    (hxR : R x = y) (hxT : T x = y)
    (hspan : Submodule.span 𝕜 (rootWalkGenerators P x y) = ⊤) :
    R = T := by
  apply LinearMap.ext
  intro v
  apply root_forced_on_walk_span P R T x y hR hT hxR hxT
  rw [hspan]
  exact Submodule.mem_top

end Erdos552

#print axioms Erdos552.root_commutes_with_square
#print axioms Erdos552.root_walk_agrees
#print axioms Erdos552.root_agrees_on_span
#print axioms Erdos552.root_forced_on_walk_span
#print axioms Erdos552.root_unique_of_full_walk_span
