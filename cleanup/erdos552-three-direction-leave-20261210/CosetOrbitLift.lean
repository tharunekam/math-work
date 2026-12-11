import Mathlib

/-! Linear-algebra and counting components of the coset-lifted polarity repair.
These do not assert the graph construction or the existence of forbidden orders. -/
namespace Erdos552.CosetOrbitLift

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem coset_label_unique (H : Submodule F V) (v : V) (hv : v ∉ H)
    {x y : V} {a b : F} (hx : x ∈ H) (hy : y ∈ H)
    (heq : x + a • v = y + b • v) : x = y ∧ a = b := by
  have hdiff : (a - b) • v = y - x := by
    rw [sub_smul]
    calc
      a • v - b • v = (x + a • v) - (x + b • v) := by abel
      _ = (y + b • v) - (x + b • v) := by rw [heq]
      _ = y - x := by abel
  have hab : a = b := by
    by_contra hn
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hn
    have hm : (a - b) • v ∈ H := by
      rw [hdiff]
      exact H.sub_mem hy hx
    have hm' := H.smul_mem (a - b)⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hm'
    exact hv hm'
  subst b
  exact ⟨add_right_cancel heq, rfl⟩

theorem coset_sub (v x y : V) (a b : F) :
    (x + a • v) - (y + b • v) = (x - y) + (a - b) • v := by
  rw [sub_smul]
  abel

theorem coset_injective (H : Submodule F V) (v : V) (hv : v ∉ H) :
    Function.Injective (fun t : H × F => (t.1 : V) + t.2 • v) := by
  intro a b heq
  obtain ⟨h1, h2⟩ := coset_label_unique H v hv a.1.property b.1.property heq
  exact Prod.ext (Subtype.ext h1) h2

theorem lifted_loss (Q h L E B T : ℤ)
    (hB : 2 * B = h * (2 * L + 1) - 1) (hT : T = h * E) :
    Q - 1 - (2 * B + 2 * T) = Q - h * (2 * L + 1 + 2 * E) := by
  rw [hB, hT]
  ring

theorem average_capacity (K k x y : ℤ) (hk : k ≤ K) (hs : x + y = 2*K) :
    k ≤ x ∨ k ≤ y := by omega

end Erdos552.CosetOrbitLift

#print axioms Erdos552.CosetOrbitLift.coset_label_unique
#print axioms Erdos552.CosetOrbitLift.coset_sub
#print axioms Erdos552.CosetOrbitLift.coset_injective
#print axioms Erdos552.CosetOrbitLift.lifted_loss
#print axioms Erdos552.CosetOrbitLift.average_capacity
