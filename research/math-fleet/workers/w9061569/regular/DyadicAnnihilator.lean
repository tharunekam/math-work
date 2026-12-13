import Mathlib

namespace Erdos552

open scoped BigOperators

-- One-step exact coefficient lifting, with the already verified residual divided out.
theorem dyadic_cancel_scale (p r z : ℤ) (hp : p ≠ 0) :
    2 * p ∣ p * r + p * z ↔ 2 ∣ r + z := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ hp
    linear_combination hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    linear_combination p * hk

theorem dyadic_four_row_certificate (c0 c1 c2 c3 c4 c5 : ℤ)
    (h1 : 8 ∣ 88 + 3*c3 + 6*c4 + 34*c5)
    (h2 : 8 ∣ 104 + c2 + 3*c3 + 10*c4 + 34*c5)
    (h3 : 8 ∣ 124 + c0 + 3*c2 + 2*c3 + 16*c4 + 28*c5)
    (h4 : 8 ∣ 192 + c0 + 4*c2 + 4*c3 + 24*c4 + 48*c5) : False := by
  obtain ⟨k1, h1⟩ := h1
  obtain ⟨k2, h2⟩ := h2
  obtain ⟨k3, h3⟩ := h3
  obtain ⟨k4, h4⟩ := h4
  have h : -724 - 8*c0 - 24*c2 - 8*c3 - 112*c4 - 120*c5 =
      8*(k1 + 5*k2 - 3*k3 - 5*k4) := by
    linear_combination h1 + 5*h2 - 3*h3 - 5*h4
  omega

def dyadicAdjNat : Matrix (Fin 10) (Fin 10) ℕ :=
  !![0, 1, 1, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 1, 0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 1, 0, 0, 1, 0;
     1, 1, 0, 0, 0, 0, 1, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 1, 1, 0, 0;
     0, 0, 1, 0, 1, 0, 0, 1, 1, 0;
     0, 0, 0, 1, 1, 0, 0, 0, 0, 1;
     0, 1, 0, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 1, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 0, 1, 0, 1, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_graph_data :
    (∀ i j, dyadicAdjNat i j ≤ 1 ∧ dyadicAdjNat i j = dyadicAdjNat j i) ∧
    (∀ i, dyadicAdjNat i i = 0) ∧
    (∀ i : Fin 10, 3 ≤ (∑ j : Fin 10, dyadicAdjNat i j) ∧
      (∑ j : Fin 10, dyadicAdjNat i j) ≤ 4) ∧
    (∃ i : Fin 10, (∑ j : Fin 10, dyadicAdjNat i j) = 3) ∧
    (∀ i j : Fin 10, i ≠ j → (∑ k : Fin 10, dyadicAdjNat i k * dyadicAdjNat k j) ≤ 1) := by
  refine ⟨?_, ?_, ?_, ⟨0, ?_⟩, ?_⟩
  · intro i j
    constructor <;> fin_cases i <;> fin_cases j <;> decide
  · decide
  · decide
  · decide
  · decide

def dyadicAdj : Matrix (Fin 10) (Fin 10) (ZMod 8) :=
  fun i j => (dyadicAdjNat i j : ZMod 8)

private def dyadicRow0 : ℕ → Fin 10 → ZMod 8
  | 0 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 1, 1, 0, 0, 0, 0, 0, 0]
  | 2 => ![3, 1, 0, 1, 0, 1, 1, 1, 1, 1]
  | 3 => ![2, 5, 5, 6, 3, 2, 2, 2, 2, 3]
  | 4 => ![0, 2, 6, 4, 6, 4, 4, 2, 2, 2]
  | 5 => ![4, 6, 6, 0, 2, 0, 4, 4, 4, 2]
  | 6 => ![4, 0, 0, 0, 0, 0, 4, 0, 0, 0]
  | _ => 0

private def dyadicRow5 : ℕ → Fin 10 → ZMod 8
  | 0 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
  | 1 => ![0, 0, 1, 0, 1, 0, 0, 1, 1, 0]
  | 2 => ![1, 1, 1, 0, 1, 4, 1, 1, 1, 1]
  | 3 => ![2, 2, 6, 4, 6, 4, 2, 6, 6, 2]
  | 4 => ![4, 4, 4, 0, 4, 0, 4, 4, 4, 4]
  | 5 => 0
  | 6 => 0
  | _ => 0

private def dyadicRow (v : Bool) : ℕ → Fin 10 → ZMod 8 :=
  if v then dyadicRow5 else dyadicRow0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem dyadic_row_init :
    ∀ (v : Bool) (j : Fin 10), dyadicRow v 0 j =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 8)) (if v then 5 else 0) j := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem dyadic_row_step :
    ∀ (v : Bool) (k : Fin 6) (j : Fin 10), dyadicRow v (k.val + 1) j =
      ∑ l : Fin 10, dyadicRow v k.val l * dyadicAdj l j := by
  decide

private theorem dyadic_row_pow (v : Bool) (k : ℕ) (hk : k ≤ 6) (j : Fin 10) :
    (dyadicAdj ^ k) (if v then 5 else 0) j = dyadicRow v k j := by
  induction k generalizing j with
  | zero => simpa only [pow_zero] using (dyadic_row_init v j).symm
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hs := dyadic_row_step v ⟨k, by omega⟩ j
    change dyadicRow v (k+1) j = ∑ l : Fin 10, dyadicRow v k l * dyadicAdj l j at hs
    rw [hs]
    apply Finset.sum_congr rfl
    intro l _
    rw [ih (by omega) l]

def dyadicFunctional : Matrix (Fin 10) (Fin 10) (ZMod 8) →ₗ[ZMod 8] ZMod 8 where
  toFun M := M 0 4 + 5*M 0 9 - 3*M 0 0 - 5*M 5 5
  map_add' M N := by simp only [Matrix.add_apply]; ring
  map_smul' a M := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem dyadic_fun_pow (k : ℕ) (hk : k ≤ 6) :
    dyadicFunctional (dyadicAdj ^ k) =
      dyadicRow false k 4 + 5*dyadicRow false k 9 -
      3*dyadicRow false k 0 - 5*dyadicRow true k 5 := by
  change (dyadicAdj ^ k) 0 4 + 5*(dyadicAdj ^ k) 0 9 -
    3*(dyadicAdj ^ k) 0 0 - 5*(dyadicAdj ^ k) 5 5 = _
  have h04 : (dyadicAdj ^ k) 0 4 = dyadicRow false k 4 := by
    simpa using dyadic_row_pow false k hk 4
  have h09 : (dyadicAdj ^ k) 0 9 = dyadicRow false k 9 := by
    simpa using dyadic_row_pow false k hk 9
  have h00 : (dyadicAdj ^ k) 0 0 = dyadicRow false k 0 := by
    simpa using dyadic_row_pow false k hk 0
  have h55 : (dyadicAdj ^ k) 5 5 = dyadicRow true k 5 := by
    simpa using dyadic_row_pow true k hk 5
  rw [h04, h09, h00, h55]

theorem dyadic_no_monic_sextic (c : Fin 6 → ZMod 8)
    (h : dyadicAdj ^ 6 + ∑ k : Fin 6, c k • dyadicAdj ^ k.val = 0) : False := by
  have hsmall (k : Fin 6) : dyadicFunctional (dyadicAdj ^ k.val) = 0 := by
    rw [dyadic_fun_pow k.val (by omega)]
    exact (show ∀ k : Fin 6, dyadicRow false k.val 4 +
        5*dyadicRow false k.val 9 - 3*dyadicRow false k.val 0 -
        5*dyadicRow true k.val 5 = 0 by decide) k
  have hlarge : dyadicFunctional (dyadicAdj ^ 6) = 4 := by
    rw [dyadic_fun_pow 6 (by decide)]
    decide
  have hc := congrArg dyadicFunctional h
  simp only [map_add, map_sum, map_smul, hsmall, smul_zero,
    Finset.sum_const_zero, add_zero, map_zero, hlarge] at hc
  exact (by decide : (4 : ZMod 8) ≠ 0) hc

end Erdos552

#print axioms Erdos552.dyadic_cancel_scale
#print axioms Erdos552.dyadic_four_row_certificate
#print axioms Erdos552.dyadic_graph_data
#print axioms Erdos552.dyadic_no_monic_sextic
