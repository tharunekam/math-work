import ThreeAbsoluteInertia
import CMInertiaSubspace

namespace BealCM

/-- The wild elliptic quotient cannot have the unramified quadratic CM
self-twist. This combines the intrinsic elliptic operator identities with the
proper invariant eigenspace forced by the intertwiner at an inert Frobenius. -/
theorem wild_three_incompatible_with_CM {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (h₂ : (2:K)≠0) (h₃ : (3:K)≠0) (hd : Module.finrank K V=2)
    (T Q : V →ₗ[K] V) (hN : ∀ v, T (T v)+T v+v=0) (hQ : ∀ v, Q (Q v)= -v)
    (hC : ∀ v, Q (T v)=T (T (Q v)))
    (S R : V ≃ₗ[K] V) (anti : ∀ v, S (R v)= -(R (S v)))
    (hST : ∀ v, S (T v)=T (S v)) (hSQ : ∀ v, S (Q v)=Q (S v)) : False := by
  let family : Bool → Module.End K V := fun b => if b then Q else T
  have hs (b : Bool) (v : V) : S (family b v)=family b (S v) := by
    cases b
    · exact hST v
    · exact hSQ v
  obtain ⟨W,hb,ht,hW⟩ := BealFiveThree.proper_inertia_subspace h₂ S R family anti hs
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hb
  have hp : 0<Module.finrank K W := Module.finrank_pos
  have hlt := Submodule.finrank_lt ht
  rw [hd] at hlt
  exact dicyclic_no_invariant_line h₃ T Q hN hQ hC W (by omega) (hW false) (hW true)

#print axioms wild_three_incompatible_with_CM
end BealCM
