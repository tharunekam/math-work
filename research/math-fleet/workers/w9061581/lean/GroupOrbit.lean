import OrbitCount
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace A226014

theorem inverse_half_mul (n t : ℕ) (hn : n % 2 = 1) :
    (2 : ZMod n) * (inverseHalf n t : ℕ) = t := by
  by_cases he : t % 2 = 0
  · have h : 2 * (t / 2) = t := by omega
    simpa [inverseHalf, he] using congrArg (fun a : ℕ => (a : ZMod n)) h
  · have h : 2 * ((t + n) / 2) = t + n := by omega
    simpa [inverseHalf, he] using congrArg (fun a : ℕ => (a : ZMod n)) h

theorem inverse_half_cast (n t : ℕ) (hn : n % 2 = 1) (u : (ZMod n)ˣ)
    (hu : (u : ZMod n) = 2) :
    (inverseHalf n t : ℕ) = (↑u⁻¹ : ZMod n) * t := by
  calc
    _ = ((↑u⁻¹ : ZMod n) * (u : ZMod n)) * (inverseHalf n t : ℕ) := by simp
    _ = (↑u⁻¹ : ZMod n) * ((u : ZMod n) * (inverseHalf n t : ℕ)) := mul_assoc _ _ _
    _ = _ := by rw [hu, inverse_half_mul n t hn]

theorem inverse_iterate_cast (n : ℕ) (hn : n % 2 = 1) (u : (ZMod n)ˣ)
    (hu : (u : ZMod n) = 2) (k : ℕ) :
    (((inverseHalf n)^[k] 1 : ℕ) : ZMod n) = ((u⁻¹ ^ k : (ZMod n)ˣ) : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', inverse_half_cast n _ hn u hu, ih, pow_succ']
    rfl

theorem inverse_iterate_lt (n : ℕ) (hn : 1 < n) (k : ℕ) :
    (inverseHalf n)^[k] 1 < n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply', inverseHalf]
    split <;> omega

def oddPowers {n : ℕ} (u : (ZMod n)ˣ) :=
  {w : (ZMod n)ˣ // w ∈ Subgroup.zpowers u⁻¹ ∧ (w : ZMod n).val % 2 = 1}

theorem inverse_iterate_value (n : ℕ) (hn : 1 < n) (ho : n % 2 = 1)
    (u : (ZMod n)ˣ) (hu : (u : ZMod n) = 2) (k : ℕ) :
    ((u⁻¹ ^ k : (ZMod n)ˣ) : ZMod n).val = (inverseHalf n)^[k] 1 := by
  rw [← inverse_iterate_cast n ho u hu k, ZMod.val_natCast_of_lt (inverse_iterate_lt n hn k)]

theorem odd_powers_card (n c : ℕ) [NeZero n] (hn : 1 < n) (ho : n % 2 = 1)
    (u : (ZMod n)ˣ) (hu : (u : ZMod n) = 2)
    (hc : 0 < c) (hr : (oddStep n)^[c] 1 = 1)
    (hm : ∀ k, 0 < k → k < c → (oddStep n)^[k] 1 ≠ 1) :
    Nat.card (oddPowers u) = c := by
  have hf : IsOfFinOrder (u⁻¹) := isOfFinOrder_of_finite _
  let f (w : oddPowers u) : oddVisited n := ⟨(w.val : ZMod n).val, w.property.2, by
    obtain ⟨k, hk⟩ := hf.mem_powers_iff_mem_zpowers.mpr w.property.1
    refine ⟨k, ?_⟩
    simpa only [hk] using (inverse_iterate_value n hn ho u hu k).symm⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      apply Subtype.ext
      apply Units.ext
      apply ZMod.val_injective
      exact congrArg Subtype.val he
    · intro v
      obtain ⟨k, hk⟩ := v.property.2
      let w : (ZMod n)ˣ := u⁻¹ ^ k
      have hw : w ∈ Subgroup.zpowers u⁻¹ := hf.mem_powers_iff_mem_zpowers.mp ⟨k, rfl⟩
      have hv : (w : ZMod n).val = v.val := (inverse_iterate_value n hn ho u hu k).trans hk
      exact ⟨⟨w, hw, hv ▸ v.property.1⟩, Subtype.ext hv⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).trans (odd_visited_card n c hn ho hc hr hm)

end A226014

#print axioms A226014.odd_powers_card
