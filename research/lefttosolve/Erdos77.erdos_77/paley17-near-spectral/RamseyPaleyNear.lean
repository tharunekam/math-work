import Mathlib

namespace Erdos77PaleyNear

abbrev Bits := Fin 5 → Bool

def weight (s : Bits) : ℕ := (Finset.univ.filter fun i => s i = true).card

def permitted (a b : Bits) : Prop :=
  (∀ i, a i = true ∨ b i = true) ∧
    (∀ s : Bits, weight s = 2 ∨ weight s = 3 →
      ∃ i, (if s i then a i else b i) = false)

instance (a b : Bits) : Decidable (permitted a b) := by
  unfold permitted
  infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem cube_support (a b : Bits) (h : permitted a b) : weight a ≤ 1 ∨ weight b ≤ 1 :=
  (by decide +kernel : ∀ x y : Bits, permitted x y → weight x ≤ 1 ∨ weight y ≤ 1) a b h

theorem exceptions_coincide {ι K : Type*} [Field K] (d : ι → K) (z : K)
    (a b : ι) (hab : a ≠ b) (ha : d a = z) (hb : d b = z)
    (h : ∀ i j k l : ι, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      (d i-d j)*(d k-d l) = 0) (u v : ι) (hu : d u ≠ z) (hv : d v ≠ z) : u = v := by
  by_contra huv
  have ua : u ≠ a := fun eq => hu ((congrArg d eq).trans ha)
  have ub : u ≠ b := fun eq => hu ((congrArg d eq).trans hb)
  have va : v ≠ a := fun eq => hv ((congrArg d eq).trans ha)
  have vb : v ≠ b := fun eq => hv ((congrArg d eq).trans hb)
  have eq := h u a v b ua huv ub (Ne.symm va) hab vb
  rw [ha,hb] at eq
  exact mul_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv) eq

def finiteEntry (i j : Fin 17) : ZMod 17 :=
  if i=j then 9
  else if ([1,2,4,8,9,13,15,16] : List ℕ).contains ((i.val+17-j.val)%17) then 1 else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem characteristic_seventeen_polynomial (i j : Fin 17) :
    2*finiteEntry i j = 1+((i.val : ZMod 17)-(j.val : ZMod 17))^8 :=
  (by decide +kernel : ∀ u v : Fin 17,
    2*finiteEntry u v = 1+((u.val : ZMod 17)-(v.val : ZMod 17))^8) i j

open scoped BigOperators

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem evaluation_in_radical (i : Fin 17) (e : Fin 8) :
    (∑ j : Fin 17, finiteEntry i j * (j.val : ZMod 17)^e.val) = 0 :=
  (by decide +kernel : ∀ (u : Fin 17) (t : Fin 8),
    (∑ j : Fin 17, finiteEntry u j * (j.val : ZMod 17)^t.val) = 0) i e

theorem seven_window_support (s r : ℕ) (hn : 7*s ≤ 85)
    (hr : 2*min 17 (9+s) ≤ r+(9+s)) (limit : r ≤ 11) : s ≤ 2 := by
  by_cases h : 9+s ≤ 17
  · rw [Nat.min_eq_right h] at hr
    omega
  · rw [Nat.min_eq_left (by omega : 17 ≤ 9+s)] at hr
    omega

end Erdos77PaleyNear

#print axioms Erdos77PaleyNear.cube_support
#print axioms Erdos77PaleyNear.exceptions_coincide
#print axioms Erdos77PaleyNear.characteristic_seventeen_polynomial
#print axioms Erdos77PaleyNear.evaluation_in_radical
#print axioms Erdos77PaleyNear.seven_window_support
