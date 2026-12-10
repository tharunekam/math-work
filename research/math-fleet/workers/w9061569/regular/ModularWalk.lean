import Mathlib

namespace Erdos552

/-- Equality of square-walks of one input propagates to its prescribed image. -/
theorem modular_walk_transfer {V : Type*} (P R : V → V)
    (hR : ∀ v, R (R v) = P v) (x y : V) (hx : R x = y)
    (i j : ℕ) (he : (P^[i]) x = (P^[j]) x) : (P^[i]) y = (P^[j]) y := by
  have hc (v : V) : R (P v) = P (R v) := by
    rw [← hR v, ← hR (R v)]
  have hi (n : ℕ) : R ((P^[n]) x) = (P^[n]) y := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simp only [Function.iterate_succ_apply', hc, ih]
  rw [← hi i, ← hi j, he]

/-- Any relation among input columns must hold among their images. -/
theorem modular_walk_relation {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [Fintype ι] (R : V →ₗ[𝕜] V) (v : ι → V) (c : ι → 𝕜)
    (h : ∑ i, c i • v i = 0) : ∑ i, c i • R (v i) = 0 := by
  simpa only [map_sum, map_smul, map_zero] using congrArg R h

/-- A degree gap gives the exact high-degree class image before modular reduction. -/
theorem modular_degree_class_image {V : Type*} [AddCommGroup V] [Module ℤ V]
    (P R : V →ₗ[ℤ] V) (hR : ∀ v, R (R v) = P v)
    (one g x : V) (d δ : ℤ) (hx : R one = g) (hg : g = d • one + δ • x) :
    P one - d • g = δ • R x := by
  have h : R g = d • g + δ • R x := calc
    R g = R (d • one + δ • x) := congrArg R hg
    _ = d • g + δ • R x := by simp [hx]
  rw [← hR one, hx, h]
  abel

private def modularRows : List ℕ :=
  [598017,525442,66580,8344,533276,2496,147616,7922922,535088,1614096,
   4841606,4206880,6563840,7937945,4883648,5785216,74757,4472896,
   6426624,4253587,2138752,1323136,5176448]

private def modularStepNat (x : ℕ) : ℕ :=
  ((List.range 23).map fun i =>
    if ((List.range 23).filter (fun j =>
      ((modularRows[i]?).getD 0).testBit j && x.testBit j)).length % 2 == 1
    then 2^i else 0).sum

private def modularStep (x : Fin 8388608) : Fin 8388608 :=
  ⟨modularStepNat x.val % 8388608, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Exact parity walk certificate, with all masks computed from the same row data. -/
theorem modular_mask_ledger :
    modularStep 8388607 = 7986320 ∧ modularStep 7986320 = 3428614 ∧
    modularStep 3428614 = 7930982 ∧ modularStep 7930982 = 7930982 ∧
    modularStep 4259999 = 4136828 ∧ modularStep 4136828 = 2440608 ∧
    modularStep 2440608 = 1254816 ∧ modularStep 1254816 = 2490048 := by
  repeat' apply And.intro
  all_goals decide

/-- The explicit parity operator admits no functional square root with the required image. -/
theorem modular_mask_no_root (R : Fin 8388608 → Fin 8388608)
    (hR : ∀ v, R (R v) = modularStep v) (hx : R 8388607 = 4259999) : False := by
  rcases modular_mask_ledger with ⟨a,b,c,d,e,f,g,h⟩
  have he : (modularStep^[3]) (8388607 : Fin 8388608) =
      (modularStep^[4]) (8388607 : Fin 8388608) := by
    change modularStep (modularStep (modularStep 8388607)) =
      modularStep (modularStep (modularStep (modularStep 8388607)))
    simp only [a,b,c,d]
  have hh := modular_walk_transfer modularStep R hR 8388607 4259999 hx 3 4 he
  change modularStep (modularStep (modularStep 4259999)) =
    modularStep (modularStep (modularStep (modularStep 4259999))) at hh
  rw [e,f,g,h] at hh
  exact (by decide : (1254816 : Fin 8388608) ≠ 2490048) hh

end Erdos552

#print axioms Erdos552.modular_walk_transfer
#print axioms Erdos552.modular_walk_relation
#print axioms Erdos552.modular_degree_class_image
#print axioms Erdos552.modular_mask_ledger
#print axioms Erdos552.modular_mask_no_root
