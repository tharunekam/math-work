import Mathlib

namespace W68PrimeOrder

/-- A transitive permutation subgroup on p points admits a labeling in which
every translation is induced by one of its elements. -/
theorem primeCyclicLabel {p : ℕ} [Fact p.Prime] [NeZero p]
    {V : Type*} [Fintype V] (size : Fintype.card V = p)
    (H : Subgroup (Equiv.Perm V))
    (transitive : ∀ x y : V, ∃ σ : H, (σ : Equiv.Perm V) x = y) :
    ∃ e : Fin p ≃ V, ∀ d : Fin p, ∃ σ : H,
      ∀ i : Fin p, e (i+d) = (σ : Equiv.Perm V) (e i) := by
  classical
  have pos : 0 < Fintype.card V := size.symm ▸ (Fact.out : p.Prime).pos
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp pos
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (MulAction.orbit H x₀) := Fintype.ofFinite _
  letI : Fintype (MulAction.stabilizer H x₀) := Fintype.ofFinite _
  have all (y : V) : y ∈ MulAction.orbit H x₀ := by
    obtain ⟨σ, h⟩ := transitive x₀ y
    exact ⟨σ, h⟩
  let orbitEquiv : MulAction.orbit H x₀ ≃ V :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun y => ⟨⟨y, all y⟩, rfl⟩⟩
  have count := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x₀
  rw [Fintype.card_congr orbitEquiv, size] at count
  have divides : p ∣ Fintype.card H := ⟨_, count.symm⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card (G:=H) p divides
  have order : orderOf (σ : Equiv.Perm V) = p := (Subgroup.orderOf_coe σ).trans hσ
  have order_card := order.trans size.symm
  have prime_card : (Fintype.card V).Prime := size.symm ▸ (Fact.out : p.Prime)
  have cycle := Equiv.Perm.isCycle_of_prime_order'' prime_card order_card
  have support : (σ : Equiv.Perm V).support = Finset.univ :=
    Finset.eq_univ_of_card _ (cycle.orderOf.symm.trans order_card)
  have moved (y : V) : (σ : Equiv.Perm V) y ≠ y :=
    Equiv.Perm.mem_support.mp (by rw [support]; exact Finset.mem_univ _)
  let f (i : Fin p) := ((σ : Equiv.Perm V)^i.val) x₀
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨t, lt, hits⟩ := (cycle.sameCycle (moved x₀) (moved y)).exists_pow_eq'
    exact ⟨⟨t, order ▸ lt⟩, hits⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surj, (Fintype.card_fin p).trans size.symm⟩)
  refine ⟨e, ?_⟩
  intro d
  refine ⟨σ^d.val, ?_⟩
  intro i
  change ((σ : Equiv.Perm V)^(i+d).val) x₀ =
    ((σ^d.val : H) : Equiv.Perm V) (((σ : Equiv.Perm V)^i.val) x₀)
  have reduced : (σ : Equiv.Perm V)^((i.val+d.val)%p) = (σ : Equiv.Perm V)^(i.val+d.val) := by
    simpa only [order] using pow_mod_orderOf (σ : Equiv.Perm V) (i.val+d.val)
  rw [Fin.val_add, reduced, Nat.add_comm i.val d.val, pow_add, Subgroup.coe_pow] <;> rfl

/-- Permutations preserving a given binary relation form a subgroup. -/
def relationStabilizer {V : Type*} (R : V → V → Prop) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ u v, R (σ u) (σ v) ↔ R u v}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {a b} ha hb u v => (ha (b u) (b v)).trans (hb u v)
  inv_mem' := by
    intro σ h u v
    simpa using (h (σ⁻¹ u) (σ⁻¹ v)).symm

/-- At prime order every transitive binary relation can be relabeled as a
translation-invariant relation on residues. -/
theorem transitiveRelationCyclic {p : ℕ} [Fact p.Prime] [NeZero p]
    {V : Type*} [Fintype V] (size : Fintype.card V = p) (R : V → V → Prop)
    (transitive : ∀ x y, ∃ σ : Equiv.Perm V,
      (∀ u v, R (σ u) (σ v) ↔ R u v) ∧ σ x = y) :
    ∃ e : Fin p ≃ V, ∀ d i j : Fin p,
      R (e (i+d)) (e (j+d)) ↔ R (e i) (e j) := by
  let H := relationStabilizer R
  have acts (x y : V) : ∃ σ : H, (σ : Equiv.Perm V) x = y := by
    obtain ⟨σ, preserves, move⟩ := transitive x y
    exact ⟨⟨σ, preserves⟩, move⟩
  obtain ⟨e, lifts⟩ := primeCyclicLabel size H acts
  refine ⟨e, ?_⟩
  intro d i j
  obtain ⟨σ, action⟩ := lifts d
  rw [action i, action j]
  exact σ.property (e i) (e j)

end W68PrimeOrder
