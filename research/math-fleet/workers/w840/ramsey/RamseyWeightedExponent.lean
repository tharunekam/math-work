import RamseyWeightedFortyOne
import RamseyCellExponent

namespace Erdos77WeightedCells

open Erdos77Rules Erdos77CellRules Finset

theorem weighted_exponential_certificate {k q : ℕ} (big : 2^40 ≤ k) (few : q ≤ 2^(k/191)) :
    let l := (k+40)/41
    let A := (k+39).choose 40
    (4*q)^41 * (A.choose 41) * (3258^l+40*(2*l)+A+82) ≤ 2^((k-6)/2) := by
  let l := (k+40)/41
  let A := (k+39).choose 40
  let P := k+100
  let m := k/7831
  change (4*q)^41*(A.choose 41)*(3258^l+40*(2*l)+A+82) ≤ 2^((k-6)/2)
  have huge : 1099511627776 ≤ k := big
  have pp : 100 ≤ P := by dsimp [P]; omega
  have ppos : 0 < P := by omega
  have lp : l ≤ k := by dsimp [l]; omega
  have ab : A ≤ P^40 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by dsimp [P]; omega) _)
  have pc : A.choose 41 ≤ P^1640 := by
    calc
      A.choose 41 ≤ A^41 := Nat.choose_le_pow _ _
      _ ≤ (P^40)^41 := Nat.pow_le_pow_left ab _
      _ = P^1640 := (pow_mul P 40 41).symm
  have extra : 40*(2*l)+83 ≤ P^2 := by
    have z := Nat.mul_le_mul_right P pp
    dsimp only [P] at z ⊢
    nlinarith only [lp,z]
  have sq : P^2 ≤ P^40 := Nat.pow_le_pow_right ppos (by decide)
  have two : 2*P^40 ≤ P^41 := by
    rw [show (41:ℕ)=40+1 by decide, pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have additive : 1+40*(2*l)+A+82 ≤ P^41 := by omega
  have positive : 0 < (3258:ℕ)^l := Nat.pow_pos (by decide)
  have allF : 3258^l+40*(2*l)+A+82 ≤ 3258^l*P^41 := by
    have h := Nat.mul_le_mul_right (40*(2*l)+A+82) (show 1≤(3258:ℕ)^l from positive)
    have u := Nat.mul_le_mul_left ((3258:ℕ)^l) additive
    nlinarith only [h,u]
  have cap : (4*q)^41*(A.choose 41)*(3258^l+40*(2*l)+A+82) ≤ (4*q)^41*3258^l*P^1681 := by
    calc
      _ ≤ (4*q)^41*P^1640*(3258^l*P^41) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ pc) allF
      _ = (4*q)^41*3258^l*(P^1640*P^41) := by ac_rfl
      _ = _ := by rw [←pow_add]
  have qu : q ≤ 2^(41*(m+1)) :=
    few.trans (Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega))
  have su : 3258^l ≤ 3258^(191*(m+1)) :=
    Nat.pow_le_pow_right (by decide) (by dsimp [l,m]; omega)
  have packet : ((4:ℕ)*2^(41*(m+1)))^41*3258^(191*(m+1)) =
      2^82*(2^1681*3258^191)^(m+1) := by
    rw [mul_pow, mul_pow _ _ (m+1), ←pow_mul, ←pow_mul, ←pow_mul,
      show 41*(m+1)*41=1681*(m+1) by omega, show (4:ℕ)^41=2^82 by decide]
    ac_rfl
  have rate : (2:ℕ)^1681*3258^191 ≤ 2^3910 := by decide
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 qu) 41) su
  rw [packet] at h
  have expo : (4*q)^41*3258^l ≤ 2^(82+3910*(m+1)) := by
    calc
      _ ≤ 2^82*(2^1681*3258^191)^(m+1) := h
      _ ≤ 2^82*(2^3910)^(m+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rate _)
      _ = _ := by rw [←pow_mul, ←pow_add]
  have poly : P^1681 ≤ 2^(k/4200) :=
    (Nat.pow_le_pow_right ppos (by decide : 1681≤1765)).trans (polynomial_absorbed big)
  have bits : 82+3910*(m+1)+k/4200 ≤ (k-6)/2 := by dsimp [m]; omega
  calc
    _ ≤ (4*q)^41*3258^l*P^1681 := cap
    _ ≤ 2^(82+3910*(m+1))*2^(k/4200) := Nat.mul_le_mul expo poly
    _ = 2^(82+3910*(m+1)+k/4200) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) bits

theorem single_atom_doubling {Label : Type*} [DecidableEq Label]
    {N k q : ℕ} (big : 2^40 ≤ k) (qp : 0<q) (few : q ≤ 2^(k/191))
    (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (f : Label → Label → Bool → Bool → Bool) (a : Label)
    (density : N*N ≤ q*(∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card)) :
    ∃ c, ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono (cellRule (colorOf G) (colorOf H) lab f) c e := by
  let l := (k+40)/41
  have huge : 1099511627776 ≤ k := big
  exact doubling_of_one_heavy_label N k q l (by omega) qp (by dsimp [l]; omega)
    ((weighted_exponential_certificate big few).trans size) G H gr gb hr hb lab f a density

theorem every_successful_label_is_sparse {Label : Type*} [DecidableEq Label]
    {N k : ℕ} (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (f : Label → Label → Bool → Bool → Bool)
    (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N,
      mono (cellRule (colorOf G) (colorOf H) lab f) c e) (a : Label) :
    2^(k/191)*(∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card) < N*N := by
  by_contra! dense
  obtain ⟨c, hit⟩ := single_atom_doubling big (Nat.pow_pos (by decide)) (le_refl _) size
    G H gr gb hr hb lab f a dense
  exact avoid c hit

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.weighted_exponential_certificate
#print axioms Erdos77WeightedCells.single_atom_doubling
#print axioms Erdos77WeightedCells.every_successful_label_is_sparse
