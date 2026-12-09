import ThreeQuarticInertia
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.FieldTheory.Normal.Basic

open Polynomial

namespace BealCM

/-- The value group Z over the unramified base rules out a square root of
any element whose additive valuation is one (including its negative). -/
theorem no_square_at_value_one {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (a : K) (ha : v a=1) (b : K) : b^2≠a := by
  intro h
  have hp : 2 • v b=1 := by rw [← v.map_pow,h,ha]
  have ht : v b≠⊤ := by intro ht; simp [ht] at hp
  let d := (v b).untop ht
  have hd : (d:WithTop ℤ)=v b := WithTop.coe_untop _ _
  rw [← hd,← WithTop.coe_nsmul,← WithTop.coe_one,WithTop.coe_inj] at hp
  rw [nsmul_eq_mul] at hp
  omega

/-- The quartic Kummer polynomial stays irreducible over every extension
whose value group remains Z and where v(3)=1. This includes the unramified
base used when extracting the geometric inertia action. -/
theorem three_quartic_over_unramified_base {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (h₃ : v (3:K)=1) :
    Irreducible ((X:K[X])^4-C 3) :=
  quartic_irreducible_of_signed_nonsquares _ (no_square_at_value_one v _ h₃)
    (no_square_at_value_one v _ (by rw [v.map_neg,h₃]))

/-- A quartic generator over that unramified base extends to an actual
automorphism of any normal field containing the Frey branch points as well
as kappa. It retains its exact action on the scaled differential. -/
theorem three_unramified_generator_on_normal_field {K L E : Type*}
    [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E] [Algebra L E]
    [IsScalarTower K L E] [Normal K E]
    [IsSplittingField K L ((X:K[X])^4-C 3)] (v : AddValuation K (WithTop ℤ))
    (h₃ : v (3:K)=1) (i : K) (hi : IsPrimitiveRoot i 4)
    (κ : L) (hk : κ^4=algebraMap K L 3) :
    ∃ σ : E ≃ₐ[K] E, σ (algebraMap L E κ)=algebraMap K E i*algebraMap L E κ ∧
      IsPrimitiveRoot (σ (algebraMap L E κ)/algebraMap L E κ) 4 := by
  have H := three_quartic_over_unramified_base v h₃
  let e := autEquivZmod H L hi
  let τ := e.symm (Multiplicative.ofAdd (1:ZMod 4))
  have hτ : τ κ=algebraMap K L i*κ := by
    simpa [τ,e,Algebra.smul_def] using autEquivZmod_symm_apply_intCast H L hk hi (1:ℤ)
  let σ := τ.liftNormal E
  have hσ : σ (algebraMap L E κ)=algebraMap K E i*algebraMap L E κ := by
    change τ.liftNormal E (algebraMap L E κ)=_
    rw [AlgEquiv.liftNormal_commutes,hτ,map_mul,← IsScalarTower.algebraMap_apply]
  have hn₃ : (3:K)≠0 := by intro h; rw [h,v.map_zero] at h₃; simpa using h₃
  have hnκ : κ≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at hk
    exact hn₃ ((algebraMap K L).injective (by simpa using hk.symm))
  have hn : algebraMap L E κ≠0 := fun h => hnκ ((algebraMap L E).injective (by simpa using h))
  refine ⟨σ,hσ,?_⟩
  rw [hσ,mul_div_cancel_right₀ _ hn]
  exact hi.map_of_injective (algebraMap K E).injective

/-- The fourth-root scalar survives passage to the characteristic-three
residue field: its square is -1, which remains distinct from 1. -/
theorem quartic_scalar_on_special_fibre {O k : Type*} [CommRing O] [Field k] [CharP k 3]
    (red : O →+* k) (i : O) (hi : i^2=-1) : IsPrimitiveRoot (red i) 4 := by
  have h₂ : (red i)^2=-1 := by simpa using congrArg red hi
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  have hne : (-1:k)≠1 := by
    intro h
    have hz : (1:k)=0 := by linear_combination h₃+h
    exact one_ne_zero hz
  have h₄ : (red i)^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,h₂]; norm_num
  have hd := orderOf_dvd_of_pow_eq_one h₄
  have hn : ¬orderOf (red i)∣2 := fun h => hne (h₂.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hle := Nat.le_of_dvd (by decide : 0<4) hd
  generalize hk : orderOf (red i)=n at *
  interval_cases n <;> norm_num at *

#print axioms three_quartic_over_unramified_base
#print axioms three_unramified_generator_on_normal_field
#print axioms quartic_scalar_on_special_fibre
end BealCM
