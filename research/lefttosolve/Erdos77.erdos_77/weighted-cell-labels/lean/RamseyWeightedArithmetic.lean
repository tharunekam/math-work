import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Integral entropy and polynomial bounds for the 41-row Ramsey grid.
Dividing only the column exponent into 191-blocks bounds the remainder by
twelve bits per column. This permits the cutoff 2^26 for denominator 191. -/

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

namespace Erdos77WeightedCells

open Finset

theorem choose_forty_three (l : ℕ) : (43*l).choose (2*l) ≤ 3258^l := by
  let n := 43*l
  have inRange : 2*l<n+1 := by dsimp only [n];omega
  have term : (2:ℕ)^(2*l)*41^(n-2*l)*(n.choose (2*l)) ≤
      ∑ i ∈ range (n+1), (2:ℕ)^i * 41^(n-i) * n.choose i :=
    Finset.single_le_sum (f:=fun i : ℕ => (2:ℕ)^i * 41^(n-i) * n.choose i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr inRange)
  have total : (∑ i ∈ range (n+1), (2:ℕ)^i * 41^(n-i) * n.choose i) = (2+41)^n := by
    simpa only [Nat.cast_id] using (add_pow (2:ℕ) 41 n).symm
  rw [total] at term
  have cut : n-2*l = 41*l := by try dsimp only [n]; omega
  have weight : (2:ℕ)^(2*l)*41^(41*l) = (4*41^41)^l := by
    rw [pow_mul, pow_mul, mul_pow, show (2:ℕ)^2=4 by decide]
  rw [cut, weight] at term
  have lhs : ((4:ℕ)*41^41)^l * (43*l).choose (2*l) ≤ (43^43)^l := by
    simpa only [n, show (2:ℕ)+41=43 by decide, pow_mul] using term
  have base : (43:ℕ)^43 ≤ (4*41^41)*3258 := by decide
  have h := lhs.trans (Nat.pow_le_pow_left base l)
  rw [mul_pow ((4:ℕ)*41^41) 3258 l] at h
  have factor_pos : 0<((4:ℕ)*41^41)^l := Nat.pow_pos (by decide)
  by_contra! bad
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left bad factor_pos)

theorem polynomial_absorbed_26 {k : ℕ} (big : 2^26 ≤ k) :
    (k+100)^1681 ≤ 2^(k/1450) := by
  let z := Nat.log 2 (k+100)
  have large : 26 ≤ z := Nat.le_log_of_pow_le (by decide) (big.trans (by omega))
  have budget : ∀ j : ℕ, 26 ≤ j → 1450*1681*(j+1)+100 ≤ 2^j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have low : 2^z ≤ k+100 := Nat.pow_log_le_self _ (by omega)
  have exp : (z+1)*1681 ≤ k/1450 := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    have bound := (budget z large).trans low
    omega
  have high : k+100 < 2^(z+1) := Nat.lt_pow_succ_log_self (by decide) _
  calc
    _ ≤ (2^(z+1))^1681 := Nat.pow_le_pow_left high.le _
    _ = 2^((z+1)*1681) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp

theorem binomial_block_191 (l : ℕ) :
    3258^l ≤ 2^(2229*(l/191)+12*(l%191)) := by
  have cut : l = 191*(l/191) + l%191 := by omega
  have bulk : (3258:ℕ)^191 ≤ 2^2229 := by decide
  have rest : (3258:ℕ) ≤ 2^12 := by decide
  calc
    _ = (3258^191)^(l/191) * 3258^(l%191) := by
      conv_lhs => rw [cut]
      rw [pow_add,pow_mul]
    _ ≤ (2^2229)^(l/191) * (2^12)^(l%191) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left bulk _) (Nat.pow_le_pow_left rest _)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]

theorem weighted_exponential_certificate_26 {k q : ℕ} (big : 2^26 ≤ k) (few : q ≤ 2^(k/191)) :
    let l := (k+40)/41
    let A := (k+39).choose 40
    (4*q)^41 * (A.choose 41) * (3258^l+40*(2*l)+A+82) ≤ 2^((k-6)/2) := by
  let l := (k+40)/41
  let A := (k+39).choose 40
  let P := k+100
  change (4*q)^41*(A.choose 41)*(3258^l+40*(2*l)+A+82) ≤ 2^((k-6)/2)
  have pp : 100 ≤ P := by try dsimp only [P]; omega
  have ppos : 0 < P := by omega
  have lp : l ≤ k := by try dsimp only [l]; omega
  have ab : A ≤ P^40 :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by try dsimp only [P]; omega) _)
  have pc : A.choose 41 ≤ P^1640 := by
    calc
      A.choose 41 ≤ A^41 := Nat.choose_le_pow _ _
      _ ≤ (P^40)^41 := Nat.pow_le_pow_left ab _
      _ = P^1640 := (pow_mul P 40 41).symm
  have extra : 40*(2*l)+83 ≤ P^2 := by
    have linear : 40*(2*l)+83 ≤ 100*P := by try dsimp only [P]; omega
    exact linear.trans (by simpa only [pow_two] using Nat.mul_le_mul_right P pp)
  have sq : P^2 ≤ P^40 := Nat.pow_le_pow_right ppos (by decide)
  have two : 2*P^40 ≤ P^41 := by
    calc
      2*P^40 ≤ P*P^40 := Nat.mul_le_mul_right _ ((by decide : 2≤100).trans pp)
      _ = P^40*P := Nat.mul_comm _ _
      _ = P^41 := (pow_succ P 40).symm
  have additive : 1+40*(2*l)+A+82 ≤ P^41 := by
    calc
      _ = (40*(2*l)+83)+A := by omega
      _ ≤ P^40+P^40 := Nat.add_le_add (extra.trans sq) ab
      _ = 2*P^40 := (two_mul _).symm
      _ ≤ _ := two
  have positive : 0 < (3258:ℕ)^l := Nat.pow_pos (by decide)
  have allF : 3258^l+40*(2*l)+A+82 ≤ 3258^l*P^41 := by
    let rest := 40*(2*l)+A+82
    have grow : rest ≤ (3258:ℕ)^l*rest := by
      simpa only [one_mul] using Nat.mul_le_mul_right rest (show 1≤(3258:ℕ)^l from positive)
    calc
      _ = 3258^l+rest := by try dsimp only [rest]; omega
      _ ≤ 3258^l+3258^l*rest := Nat.add_le_add_left grow _
      _ = 3258^l*(1+rest) :=
        (congrArg (fun x : ℕ => x+3258^l*rest) (Nat.mul_one (3258^l))).symm.trans
          (Nat.mul_add (3258^l) 1 rest).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [rest,Nat.add_assoc] using additive)
  have cap : (4*q)^41*(A.choose 41)*(3258^l+40*(2*l)+A+82) ≤ (4*q)^41*3258^l*P^1681 := by
    calc
      _ ≤ (4*q)^41*P^1640*(3258^l*P^41) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ pc) allF
      _ = (4*q)^41*3258^l*(P^1640*P^41) := mul_mul_mul_comm _ _ _ _
      _ = _ := congrArg (fun x : ℕ => (4*q)^41*3258^l*x) (pow_add P 1640 41).symm
  have labels : (4*q)^41 ≤ 2^(82+41*(k/191)) := by
    calc
      _ ≤ (4*2^(k/191))^41 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ few) _
      _ = _ := by
        rw [mul_pow, ← pow_mul, show (4:ℕ)^41=2^82 by decide, ← pow_add,
          Nat.mul_comm (k/191) 41]
  have entropy := binomial_block_191 l
  have poly : P^1681 ≤ 2^(k/1450) := polynomial_absorbed_26 big
  have huge : 67108864 ≤ k := big
  have reduced : 191*(2229*(l/191)+12*(l%191)) ≤ 2229*l+11970 := by omega
  have ceilings : 41*l ≤ k+40 := by try dsimp only [l]; omega
  have bits : 82+41*(k/191)+(2229*(l/191)+12*(l%191))+k/1450 ≤ (k-6)/2 := by
    omega
  calc
    _ ≤ (4*q)^41*3258^l*P^1681 := cap
    _ ≤ (2^(82+41*(k/191))*2^(2229*(l/191)+12*(l%191)))*2^(k/1450) :=
      Nat.mul_le_mul (Nat.mul_le_mul labels entropy) poly
    _ = 2^(82+41*(k/191)+(2229*(l/191)+12*(l%191))+k/1450) := by rw [←pow_add, ←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) bits

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.choose_forty_three
#print axioms Erdos77WeightedCells.polynomial_absorbed_26
#print axioms Erdos77WeightedCells.binomial_block_191
#print axioms Erdos77WeightedCells.weighted_exponential_certificate_26
