import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem dim_isotropic_restriction_bound (B : V →ₗ[F] Module.Dual F V) (W : Submodule F V)
    (h : ∀ u ∈ W, ∀ v ∈ W, B u v = 0) :
    Module.finrank F W ≤ Module.finrank F B.ker + Module.finrank F W.dualAnnihilator := by
  let L := B.domRestrict W
  have hr : L.range ≤ W.dualAnnihilator := by
    rintro f ⟨u,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (h u u.property)
  let I : L.ker →ₗ[F] B.ker :=
    { toFun := fun u => ⟨(u.val : V), u.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective I := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : B.ker => (z : V)) huv
  have h1 := Submodule.finrank_mono hr
  have h2 := LinearMap.finrank_le_finrank_of_injective hi
  have h3 := L.finrank_range_add_finrank_ker
  omega

theorem exists_nonzero_polar_on_large_slice (B : V →ₗ[F] Module.Dual F V) (W : Submodule F V)
    (r c : ℕ) (hk : Module.finrank F B.ker ≤ r)
    (hc : Module.finrank F V ≤ Module.finrank F W + c)
    (hgap : r + 2*c < Module.finrank F V) :
    ∃ u ∈ W, ∃ v ∈ W, B u v ≠ 0 := by
  by_contra! h
  have h1 := dim_isotropic_restriction_bound B W h
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

theorem exists_nonzero_polar_on_two_linear_constraints (B : V →ₗ[F] Module.Dual F V)
    (T U : V →ₗ[F] F) (r : ℕ) (hk : Module.finrank F B.ker ≤ r)
    (hgap : r + 4 < Module.finrank F V) :
    ∃ u : V, T u = 0 ∧ U u = 0 ∧ ∃ v : V, T v = 0 ∧ U v = 0 ∧ B u v ≠ 0 := by
  let L := T.prod U
  have hr : Module.finrank F L.range ≤ 2 := by
    calc
      _ ≤ Module.finrank F (F × F) := Submodule.finrank_le _
      _ = 2 := by simp
  have hc : Module.finrank F V ≤ Module.finrank F L.ker + 2 := by
    have hh := L.finrank_range_add_finrank_ker
    omega
  obtain ⟨u,hu,v,hv,hb⟩ := exists_nonzero_polar_on_large_slice B L.ker r 2 hk hc hgap
  change (T u,U u) = (0,0) at hu
  change (T v,U v) = (0,0) at hv
  exact ⟨u, congrArg Prod.fst hu, congrArg Prod.snd hu, v,
    congrArg Prod.fst hv, congrArg Prod.snd hv, hb⟩

end MathFleet.W23.A401119
