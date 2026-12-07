import GroupOrbit

namespace A226014

theorem odd_count_lt_order (n : ℕ) [NeZero n] (hn : 2 < n)
    (u : (ZMod n)ˣ) (hu : (u : ZMod n) = 2) :
    Nat.card (oddPowers u) < orderOf u := by
  classical
  let H := Subgroup.zpowers u⁻¹
  let f (w : oddPowers u) : H := ⟨w.val, w.property.1⟩
  letI : Fintype (oddPowers u) := by unfold oddPowers; infer_instance
  have hi : Function.Injective f := by
    intro i j he
    have he' := congrArg (fun w : H => w.val) he
    exact Subtype.ext he'
  have hgen : u⁻¹ ∈ H := Subgroup.mem_zpowers _
  have huH : u ∈ H := by simpa using H.inv_mem hgen
  have hns : ¬ Function.Surjective f := by
    intro surj
    obtain ⟨w, hw⟩ := surj ⟨u, huH⟩
    have he : w.val = u := congrArg Subtype.val hw
    have hp := w.property.2
    rw [he, hu] at hp
    have hv : (2 : ZMod n).val = 2 := ZMod.val_natCast_of_lt hn
    omega
  have hcard := Fintype.card_lt_of_injective_not_surjective f hi hns
  simpa [Nat.card_eq_fintype_card, H, Fintype.card_zpowers, orderOf_inv] using hcard

theorem card_odd_of_flip {α : Type*} [Fintype α] (P : α → Prop) (f : α → α)
    (hf : ∀ a, f (f a) = a) (hp : ∀ a, P (f a) ↔ ¬ P a) :
    2 * Nat.card {a : α // P a} = Nat.card α := by
  classical
  let e : {a : α // P a} ≃ {a : α // ¬ P a} := {
    toFun := fun a => ⟨f a.val, fun h => (hp a.val).mp h a.property⟩
    invFun := fun a => ⟨f a.val, (hp a.val).mpr a.property⟩
    left_inv := fun a => Subtype.ext (hf a.val)
    right_inv := fun a => Subtype.ext (hf a.val) }
  have he := Fintype.card_congr e
  have hc := Fintype.card_subtype_compl P
  have hl := Fintype.card_subtype_le P
  simp only [Nat.card_eq_fintype_card]
  omega

theorem odd_count_of_neg_mem (n : ℕ) [NeZero n] [Nontrivial (ZMod n)] (ho : n % 2 = 1)
    (u : (ZMod n)ˣ) (hneg : (-1 : (ZMod n)ˣ) ∈ Subgroup.zpowers u⁻¹) :
    2 * Nat.card (oddPowers u) = orderOf u := by
  classical
  let H := Subgroup.zpowers u⁻¹
  let P (w : H) := (w.val : ZMod n).val % 2 = 1
  let f (w : H) : H := ⟨-w.val, by simpa using H.mul_mem hneg w.property⟩
  have hf (a : H) : f (f a) = a := by apply Subtype.ext; simp [f]
  have hp (a : H) : P (f a) ↔ ¬ P a := by
    have hlt := ZMod.val_lt (a.val : ZMod n)
    change (-(a.val : ZMod n)).val % 2 = 1 ↔ ¬ (a.val : ZMod n).val % 2 = 1
    rw [ZMod.val_neg_of_ne_zero (a.val : ZMod n)]
    omega
  let e : oddPowers u ≃ {a : H // P a} := {
    toFun := fun w => ⟨⟨w.val, w.property.1⟩, w.property.2⟩
    invFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_odd_of_flip P f hf hp]
  simp [H, Nat.card_eq_fintype_card, Fintype.card_zpowers]

/-- Arithmetic conclusion of the radical lifting argument at arbitrary power-of-two index.
The equation for lifted counts is written without natural number subtraction. -/
theorem no_repeated_factor_at_matching_index
    (m r k d cR cN p s : ℕ) (hindex : 0 < k) (hc : cR < d) (hclasses : k * d < r)
    (hproduct : m * r = 2 * k * cN + 1)
    (hlift : m * d + 2 * cR = 2 * cN + d)
    (hfactor : p * s = r) (hnonunits : k * d + s ≤ r)
    (hrepeat : m ≠ 1 → p ≤ m) : m = 1 := by
  by_contra hm
  have h1 := Nat.mul_le_mul_left m hnonunits
  rw [Nat.mul_add] at h1
  have h2 := Nat.mul_le_mul_right s (hrepeat hm)
  rw [hfactor] at h2
  have h3 := congrArg (fun a : ℕ => k * a) hlift
  simp only [Nat.mul_add] at h3
  have h4 := Nat.mul_lt_mul_of_pos_left hc hindex
  have h5 : m * (k * d) = k * (m * d) := by ac_rfl
  have h6 : k * (2 * cR) = 2 * (k * cR) := by ac_rfl
  have h7 : k * (2 * cN) = 2 * k * cN := by ac_rfl
  rw [h5] at h1
  rw [h6, h7] at h3
  omega

end A226014

#print axioms A226014.odd_count_lt_order
#print axioms A226014.odd_count_of_neg_mem
#print axioms A226014.no_repeated_factor_at_matching_index
