import Mathlib
import FullLiftGap
import SubgroupLiftsSupport

namespace A226014

private theorem oddPowers_cast_card {n : ℕ} (u : (ZMod n)ˣ) :
    Nat.card (oddPowers u) =
      Nat.card {w : Subgroup.zpowers u⁻¹ // (w.val : ZMod n).val % 2 = 1} := by
  let e : oddPowers u ≃ {w : Subgroup.zpowers u⁻¹ // (w.val : ZMod n).val % 2 = 1} :=
    { toFun := fun w => ⟨⟨w.val,w.property.1⟩,w.property.2⟩
      invFun := fun w => ⟨w.val.val,w.val.property,w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

private theorem full_oddPowers_pos {n : ℕ} [NeZero n] (hn : 1 < n) (u : (ZMod n)ˣ) :
    0 < Nat.card (oddPowers u) := by
  classical
  letI : Fintype (oddPowers u) := by unfold oddPowers; infer_instance
  letI : Nonempty (oddPowers u) :=
    ⟨⟨1,(Subgroup.zpowers u⁻¹).one_mem,by
      change (1 : ZMod n).val % 2 = 1
      rw [ZMod.val_one'' (by omega : n ≠ 1)] <;> decide⟩⟩
  exact Nat.card_pos

theorem full_lift_orbit_impossible (R m c x : ℕ) (hR : 2 < R) (hRo : Odd R)
    (hmo : Odd m) (hmR : R ≤ m) (hS : ∀ z : ℕ, z.Coprime R → z.Coprime m)
    (hord : orderOf (2 : ZMod (m*R)) = m * orderOf (2 : ZMod R))
    (hc : 0 < c) (hx : 0 < x) (hr : (oddStep (m*R))^[c] 1 = 1)
    (hm : ∀ j, 0 < j → j < c → (oddStep (m*R))^[j] 1 ≠ 1)
    (hmatch : m*R-1=2^x*c) : False := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2*k+1 := by obtain ⟨k,h⟩ := hmo; exact ⟨k,by omega⟩
  letI : NeZero R := ⟨by omega⟩
  letI : NeZero (2*k+1) := ⟨by omega⟩
  have hNodd : Odd ((2*k+1)*R) := hmo.mul hRo
  have hN : 1 < (2*k+1)*R := by
    have hl := Nat.mul_le_mul_right R (show 1 ≤ 2*k+1 by omega)
    simpa only [one_mul] using (lt_of_lt_of_le (by omega : 1 < 1*R) hl)
  let u := ZMod.unitOfCoprime 2 hNodd.coprime_two_left
  have hu : (u : ZMod ((2*k+1)*R)) = 2 := by simp [u, ZMod.coe_unitOfCoprime]
  let f := reduceUnit R (2*k+1)
  let v := f u
  have hv : (v : ZMod R) = 2 := by
    change (ZMod.castHom (dvd_mul_left R (2*k+1)) (ZMod R)) (u : ZMod ((2*k+1)*R)) = 2
    rw [hu]
    exact map_ofNat (ZMod.castHom (dvd_mul_left R (2*k+1)) (ZMod R)) 2
  let H := Subgroup.zpowers u⁻¹
  have him : H.map f = Subgroup.zpowers v⁻¹ := by
    change (Subgroup.zpowers u⁻¹).map f = Subgroup.zpowers (f u)⁻¹
    rw [MonoidHom.map_zpowers, map_inv]
  have ch : Nat.card H = orderOf (2 : ZMod ((2*k+1)*R)) := by
    simp only [H, Nat.card_eq_fintype_card, Fintype.card_zpowers, orderOf_inv, ← hu, orderOf_units]
  have cv : Nat.card (H.map f) = orderOf (2 : ZMod R) := by
    rw [him]
    simp only [Nat.card_eq_fintype_card, Fintype.card_zpowers, orderOf_inv, ← hv, orderOf_units]
  have hker := Support.kernel_le_of_full_card R (2*k+1) hS H (by
    change Nat.card H = (2*k+1)*Nat.card (H.map f)
    rw [ch, cv, hord])
  have hRo' : R % 2 = 1 := by obtain ⟨z,h⟩ := hRo; omega
  have hNo' : ((2*k+1)*R) % 2 = 1 := by obtain ⟨z,h⟩ := hNodd; omega
  have hret := odd_powers_card _ c hN hNo' u hu hc hr hm
  have hpar := Support.subgroup_parity_lifts R k hS hRo' H hker
  change Nat.card {w : H // (w.val : ZMod ((2*k+1)*R)).val % 2 = 1} =
    k * Nat.card (H.map f) + Nat.card {w : H.map f // (w.val : ZMod R).val % 2 = 1} at hpar
  rw [cv, him] at hpar
  change Nat.card {w : Subgroup.zpowers u⁻¹ // (w.val : ZMod ((2*k+1)*R)).val % 2 = 1} = _ at hpar
  rw [← oddPowers_cast_card u, ← oddPowers_cast_card v, hret] at hpar
  have hcV : Nat.card (oddPowers v) < orderOf (2 : ZMod R) := by
    rw [← hv, orderOf_units]
    exact odd_count_lt_order R hR v hv
  apply W9061581.oddFullLiftImpossible R (2*k+1) (orderOf (2 : ZMod R)) (Nat.card (oddPowers v))
    c x hRo' hmR (ZMod.orderOf_lt (by omega) _) (full_oddPowers_pos (by omega) v) hcV hx _ hmatch
  have hsub : 2*k+1-1=2*k := by omega
  rw [hsub, hpar]
  ring

end A226014
