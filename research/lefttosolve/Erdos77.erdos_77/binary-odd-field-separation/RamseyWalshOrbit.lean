import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RamseyWalshOrbit

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- Double counting translates of a test set converts a uniform intersection
cap into an upper bound for the fraction of occupied positions. -/
theorem translated_occupancy (S T : Finset G) (d : ℕ)
    (hcap : ∀ g : G, (S.filter (fun b => g+b ∈ T)).card ≤ d) :
    S.card*T.card ≤ Fintype.card G*d := by
  classical
  have columns (b : G) : (∑ g : G, if g+b ∈ T then (1 : ℕ) else 0) = T.card := by
    calc
      _ = ∑ g : G, if g ∈ T then (1 : ℕ) else 0 :=
        (Equiv.addRight b).sum_comp (fun g : G => if g ∈ T then (1 : ℕ) else 0)
      _ = _ := by simp [← Finset.sum_filter]
  have rows (g : G) : (∑ b ∈ S, if g+b ∈ T then (1 : ℕ) else 0) =
      (S.filter (fun b => g+b ∈ T)).card := by simp [← Finset.sum_filter]
  calc
    _ = ∑ b ∈ S, ∑ g : G, if g+b ∈ T then (1 : ℕ) else 0 := by
      simp [columns, nsmul_eq_mul]
    _ = ∑ g : G, ∑ b ∈ S, if g+b ∈ T then (1 : ℕ) else 0 := Finset.sum_comm
    _ ≤ ∑ _g : G, d := Finset.sum_le_sum (fun g _ => (rows g).le.trans (hcap g))
    _ = _ := by simp [nsmul_eq_mul]

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- The labels whose column lies in the given linear subspace. -/
noncomputable def flatPoints (v : G → V) (U : Submodule F V) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => v g ∈ U)

/-- A translated linearly independent family bounds every subspace intersection
by the actual finite dimension of that subspace. -/
theorem translated_rank_bound (v : G → V) (U : Submodule F V) (S : Finset G)
    (hli : ∀ g : G, LinearIndependent F (fun b : S => v (g + (b : G)))) :
    S.card*(flatPoints v U).card ≤ Fintype.card G*Module.finrank F U := by
  classical
  apply translated_occupancy
  intro g
  let A := S.filter (fun b => g+b ∈ flatPoints v U)
  let inclusion : A → S := fun a => ⟨a.val, (Finset.mem_filter.mp a.property).1⟩
  have hinj : Function.Injective inclusion := by
    intro a b h
    exact Subtype.ext (congrArg Subtype.val h)
  have subset : ∀ a : A, v (g+(a : G)) ∈ U := by
    intro a
    have h := (Finset.mem_filter.mp a.property).2
    simpa only [flatPoints, Finset.mem_filter, Finset.mem_univ, true_and] using h
  let f : A → U := fun a => ⟨v (g+(a : G)), subset a⟩
  have hcols : LinearIndependent F (U.subtype ∘ f) := (hli g).comp inclusion hinj
  have hU : LinearIndependent F f := LinearIndependent.of_comp U.subtype hcols
  change A.card ≤ Module.finrank F U
  rw [← Fintype.card_coe]
  exact hU.fintype_card_le_finrank

/-- Linear symmetries preserving the column orbit transport one known
independent family to all its translates. -/
theorem orbit_rank_bound (v : G → V) (U : Submodule F V) (S : Finset G)
    (hli : LinearIndependent F (fun b : S => v (b : G)))
    (action : G → V ≃ₗ[F] V) (orbit : ∀ g b : G, v (g+b) = action g (v b)) :
    S.card*(flatPoints v U).card ≤ Fintype.card G*Module.finrank F U := by
  apply translated_rank_bound
  intro g
  have hinj : LinearMap.ker (action g).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (action g).injective
  have heq : (fun b : S => v (g+(b : G))) =
      (action g).toLinearMap ∘ (fun b : S => v (b : G)) := by
    funext b
    exact orbit g (b : G)
  rw [heq]
  exact hli.map' (action g).toLinearMap hinj

end RamseyWalshOrbit

#print axioms RamseyWalshOrbit.translated_occupancy
#print axioms RamseyWalshOrbit.translated_rank_bound
#print axioms RamseyWalshOrbit.orbit_rank_bound
