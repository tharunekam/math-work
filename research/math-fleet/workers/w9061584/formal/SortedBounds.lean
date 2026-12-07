import Sorted

namespace W9061584.Sorted

open Finset ArithmeticFunction

private theorem ratio_floor {b p : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hle : b ≤ p) (e : ℕ) :
    sigma 1 (p^e)*(b-1) ≤ p^e*b := by
  have hcross : p*(b-1) ≤ b*(p-1) := by
    zify [hb,show 1 ≤ p by omega]
    nlinarith only [show (b : ℤ) ≤ p by exact_mod_cast hle]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 by have := hp.two_le; omega)
  calc
    sigma 1 (p^e)*(b-1)*(p-1) = (sigma 1 (p^e)*(p-1))*(b-1) := by ring
    _ ≤ (p^e*p)*(b-1) := Nat.mul_le_mul_right _ (sigma_prime_pow_mul_pred_lt hp e).le
    _ ≤ p^e*b*(p-1) := by simpa only [mul_assoc] using Nat.mul_le_mul_left (p^e) hcross

/-- Any certified increasing prime floor table can be used for either pruning bound. -/
theorem Rest.floor_bounds {n A : ℕ} {ps floor : List ℕ} (h : Rest n A ps)
    (hm : List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) floor ps) :
    floor.prod ≤ numProd n ps ∧
    sigProd n ps * (floor.map (fun b => b-1)).prod ≤ numProd n ps * floor.prod := by
  induction ps generalizing A floor with
  | nil =>
    cases hm
    simp [sigProd,numProd]
  | cons p ps ih =>
    cases floor with
    | nil => cases hm
    | cons b bs =>
      cases hm with
      | cons hb ht =>
        obtain ⟨hN,hS⟩ := ih h.push ht
        have hp := h.prime p (by simp)
        have he := h.exp p (by simp)
        have hv := hb.2.trans (Nat.le_self_pow (by omega : n.factorization p ≠ 0) p)
        have hx := ratio_floor hp hb.1 hb.2 (n.factorization p)
        simp only [List.prod_cons, List.map_cons, numProd, sigProd] at *
        refine ⟨Nat.mul_le_mul hv hN,?_⟩
        calc
          _ = (sigma 1 (p^(n.factorization p))*(b-1)) *
              ((ps.map fun q => sigma 1 (q^(n.factorization q))).prod * (bs.map (fun j => j-1)).prod) := by ring
          _ ≤ (p^(n.factorization p)*b) * ((ps.map fun q => q^(n.factorization q)).prod*bs.prod) :=
              Nat.mul_le_mul hx hS
          _ = _ := by ring

theorem Rest.excludes_floor {n A : ℕ} {ps floor : List ℕ} (h : Rest n A ps)
    (P : Problem n)
    (hpos : 0 < (floor.map (fun b => b-1)).prod)
    (hm : List.Forall₂ (fun b p => 1 ≤ b ∧ b ≤ p) floor ps)
    (cut : LIMIT ≤ A*floor.prod ∨ sigma 1 A * floor.prod ≤ 2*A*(floor.map (fun b => b-1)).prod) :
    False := by
  obtain ⟨hN,hS⟩ := h.floor_bounds hm
  rcases cut with hc|hc
  · exact (not_le_of_gt P.size) (h.eq_mul ▸ hc.trans (Nat.mul_le_mul_left A hN))
  · have hx := Nat.mul_lt_mul_of_pos_right P.abund hpos
    rw [h.sigma_eq] at hx
    nth_rw 1 [h.eq_mul] at hx
    have hy := Nat.mul_le_mul_left (sigma 1 A) hS
    have hz := Nat.mul_le_mul_right (numProd n ps) hc
    linarith only [hx,hy,hz]

end W9061584.Sorted
