import MuirheadTransfer
import Elementary

namespace MO121687.Full
open Finset MvPolynomial

private theorem sum_pair {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k,f k) = (∑ k ∈ (univ.erase i).erase j,f k) + (f i+f j) := by
  rw [←sum_erase_add _ f (mem_univ i), ←sum_erase_add _ f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  omega

private theorem move_pair {n : ℕ} (f : ℕ → ℕ) (e : Fin n → ℕ) {i j : Fin n} (h : i≠j) :
    (∑ k, f (move e i j k)) =
      (∑ k∈(univ.erase i).erase j,f (e k)) + (f (e i-1) + f (e j+1)) := by
  rw [sum_pair _ h]
  congr 1
  · apply sum_congr rfl
    intro k hk
    obtain ⟨hkj,hki,_⟩ := (show k ≠ j ∧ k ≠ i ∧ k∈(univ:Finset (Fin n)) from
      by simpa only [mem_erase] using hk)
    simp [move,hki,hkj]
  · simp [move,h]

private theorem both_sides {n r : ℕ} (e : Fin n → ℕ) (hm : ∑ k,e k = n*r)
    (hne : ¬ ∀ i, e i = r) : (∃ i, r<e i) ∧ ∃ j, e j<r := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp hne
  have hconst : ∑ _ : Fin n, r = n*r := by simp
  constructor
  · by_contra! h
    have hs := sum_lt_sum (g:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) hk⟩
    omega
  · by_contra! h
    have hs := sum_lt_sum (f:=fun _ : Fin n => r) (s:=univ) (fun i _ => h i)
      ⟨k,mem_univ k,lt_of_le_of_ne (h k) (Ne.symm hk)⟩
    omega

/-- Any exponent vector with average r dominates the balanced orbit. -/
theorem orbit_balanced {n : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j))
    (r : ℕ) (e : Fin n → ℕ) (hm : ∑i,e i=n*r) :
    Below (orbitSum A (fun _=>r)) (orbitSum A e) := by
  classical
  by_cases he : ∀ i, e i=r
  · rw [show e=(fun _=>r) from funext he]; exact Below.refl _
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := both_sides e hm he
  have hij : i≠j := by rintro rfl; omega
  have hsum : ∑ k, move e i j k = n*r := by
    have h := move_pair id e hij
    simp only [id_eq] at h
    rw [h,←hm,sum_pair e hij]
    omega
  have hdec : (∑ k,(move e i j k-r)) < ∑ k,(e k-r) := by
    rw [move_pair (fun l=>l-r) e hij,sum_pair (fun k=>e k-r) hij]
    omega
  exact (orbit_balanced A hp hchain r (move e i j) hsum).trans
    (orbit_transfer A hp hchain e i j (by omega))
termination_by ∑ k,(e k-r)
decreasing_by exact hdec

private theorem elem_perm {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (p : PermN n) (r : ℕ) :
    elem (List.ofFn fun i => A (p i)) r = elem (List.ofFn A) r := by
  rw [←selector_coeff,←selector_coeff]
  congr 1
  simp only [selector,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact Equiv.prod_comp p (fun i => 1+Polynomial.C (A i)*Polynomial.X)

private theorem sym_const {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    orbitSum A (fun _ => r) = (Fintype.card (PermN n):Poly σ)*(∏ i,A i)^r := by
  have H (p : PermN n) : orbitTerm A (fun _ => r) p = (∏ i,A i)^r := by
    unfold orbitTerm
    rw [Finset.prod_pow,Equiv.prod_comp p A]
  simp only [orbitSum,H,sum_const,card_univ,nsmul_eq_mul]

private theorem orbit_rectangles {n : ℕ} {σ : Type*} (A : Fin n → Poly σ) (r : ℕ) :
    (∑ t∈(univ : Finset (Fin n)).powersetCard r, orbitSum A (fun i=>if i∈t then n else 0)) =
      (Fintype.card (PermN n):Poly σ) * elem (List.ofFn fun i=>A i^n) r := by
  classical
  unfold orbitSum
  rw [sum_comm]
  have H (p : PermN n) :
      (∑ t∈(univ : Finset (Fin n)).powersetCard r,
        orbitTerm A (fun i => if i∈t then n else 0) p) =
      elem (List.ofFn fun i=>A i^n) r := by
    rw [←elem_perm (fun i=>A i^n) p,elem_ofFn]
    apply sum_congr rfl
    intro t _
    unfold orbitTerm
    calc
      _ = ∏ i, if i∈t then A (p i)^n else 1 := by
        apply prod_congr rfl; intro i _; split <;> simp_all
      _ = _ := by rw [←prod_filter]; simp
  simp only [H,sum_const,card_univ,nsmul_eq_mul]

/-- Rectangular Muirhead inequality for arbitrary coefficientwise ordered
nonnegative polynomial inputs, in the exact normalization required by H1. -/
theorem rectangular {n r : ℕ} {σ : Type*} (A : Fin n → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j)) (hr : r≤n) :
    Below ((∏ i,A i)^r)
      (C (1/(n.choose r:ℚ)) * ∑ t∈(univ : Finset (Fin n)).powersetCard r, ∏ i∈t,A i^n) := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard r
  have H (t : Finset (Fin n)) (ht : t∈S) :
      Below (orbitSum A (fun _=>r)) (orbitSum A (fun i=>if i∈t then n else 0)) := by
    apply orbit_balanced A hp hchain
    rw [←sum_filter]
    simp [(mem_powersetCard.mp ht).2,Nat.mul_comm]
  have Htot (m) := sum_le_sum (fun t (ht : t∈S) => H t ht m)
  have Hpoly : Below (∑ _t∈S,orbitSum A (fun _=>r))
      (∑ t∈S,orbitSum A (fun i=>if i∈t then n else 0)) := by
    intro m; simpa only [coeff_sum] using Htot m
  rw [show S=(univ : Finset (Fin n)).powersetCard r from rfl,orbit_rectangles,sym_const,
    sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul] at Hpoly
  intro m
  have h := Hpoly m
  simp only [←MvPolynomial.C_eq_coe_nat,coeff_C_mul] at h
  rw [coeff_C_mul,←elem_ofFn]
  have hcard : (0:ℚ) < Fintype.card (PermN n) := by exact_mod_cast Fintype.card_pos
  have hchoose : (0:ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos hr
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ hchoose]
  apply le_of_mul_le_mul_right (a:= (Fintype.card (PermN n):ℚ)) _ hcard
  linarith only [h]

#print axioms orbit_balanced
#print axioms rectangular
end MO121687.Full
