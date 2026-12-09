import ThreeEllipticInertiaOrders
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.GroupTheory.GroupAction.Basic

open WeierstrassCurve

namespace BealCM

/-- Apply the model calculation to an arbitrary elliptic component over the
separably closed characteristic-three residue field. An order-four differential
forces j=0, identifies the component with Y²=X³-X by a genuine variable change,
and leaves exactly the cyclic and full inertia possibilities in Lemma 6.2(e). -/
theorem three_elliptic_component_inertia {K : Type*} [Field K] [CharP K 3] [IsSepClosed K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (H : Subgroup (MulAction.stabilizer (VariableChange K) E)) (g : H)
    (horder : orderOf g.val.val.u=4) :
    E.j=0 ∧ (∃ C : VariableChange K, C • E=threeSpecialElliptic K) ∧
      ((Nat.card H=4 ∧ Subgroup.zpowers g=⊤) ∨ (Nat.card H=12 ∧ H=⊤)) := by
  let u := g.val.val.u
  have hprim : IsPrimitiveRoot u 4 := IsPrimitiveRoot.iff_orderOf.mpr horder
  have hune : (u:K)^2≠1 := by
    intro h
    have h' : u^2=1 := Units.ext (by simpa using h)
    have hd := hprim.dvd_of_pow_eq_one 2 h'
    norm_num at hd
  have hj := elliptic_three_j_of_differential E g.val.val g.val.property hune
  have hj₀ : (threeSpecialElliptic K).j=0 := by
    apply (threeSpecialElliptic K).j_eq_zero_of_char_three
    simp [WeierstrassCurve.b₂_of_char_three,threeSpecialElliptic]
  obtain ⟨C,hC⟩ := E.exists_variableChange_of_j_eq (threeSpecialElliptic K) (hj.trans hj₀.symm)
  refine ⟨hj,⟨C,hC⟩,?_⟩
  have hfull : Nat.card (MulAction.stabilizer (VariableChange K) E)=12 := by
    calc
      _ = Nat.card (MulAction.stabilizer (VariableChange K) (threeSpecialElliptic K)) :=
        Nat.card_congr (MulAction.stabilizerEquivStabilizer hC.symm).toEquiv
      _ = 12 := three_special_stabilizer_order (u:K) (IsPrimitiveRoot.coe_units_iff.mpr hprim)
  let G := MulAction.stabilizer (VariableChange K) E
  let φ : H →* Kˣ := ((ellipticChangeScalar K).comp G.subtype).comp H.subtype
  have hφ : orderOf (φ g)=4 := horder
  have hgo : 4∣orderOf g := by rw [← hφ]; exact orderOf_map_dvd φ g
  have hgH := orderOf_dvd_natCard g
  have h₄ : 4∣Nat.card H := hgo.trans hgH
  have h₁₂ : Nat.card H∣12 := hfull ▸ H.card_subgroup_dvd_card
  have hcases : Nat.card H=4 ∨ Nat.card H=12 := by
    have hle := Nat.le_of_dvd (by decide : 0<12) h₁₂
    generalize hN : Nat.card H=n at *
    interval_cases n <;> norm_num at *
  rcases hcases with h|h
  · left; refine ⟨h,?_⟩
    rw [h] at hgH
    have hgo' := Nat.dvd_antisymm hgH hgo
    apply (Subgroup.zpowers g).index_eq_one.mp
    have hi := (Subgroup.zpowers g).index_mul_card
    rw [Nat.card_zpowers,hgo',h] at hi
    omega
  · right; refine ⟨h,?_⟩
    apply H.index_eq_one.mp
    have hi := H.index_mul_card
    rw [h,hfull] at hi
    omega

#print axioms three_elliptic_component_inertia
end BealCM
