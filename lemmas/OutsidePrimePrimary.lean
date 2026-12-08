import OutsidePrimeBinary
import Mathlib.Data.Nat.Squarefree

/-! Arithmetic of the odd half of the repeated-prime component for Erdős 1052. -/
namespace OutsidePrimePrimary

open OutsidePrimeBalance

structure PrimaryFacts (n X R : ℕ) : Prop where
  odd_mod : R % 2 = 1
  dvd_component : R ∣ component n 53
  dvd_n : R ∣ n
  squarefree : Squarefree R
  not_three : ¬ 3 ∣ R
  not_five : ¬ 5 ∣ R
  not_fiftythree : ¬ 53 ∣ R
  square_plus_one : ∃ x : ℕ, R ∣ x^2 + 1
  positive : 0 < R
  base_ge_three : 3 ≤ X
  twice : 2*R = component n 53

/-- Every natural t is allowed. Oddness of t is needed only in the subsequent
partition into the odd-divisor cyclotomic sectors. -/
theorem facts {n k t : ℕ} (hn : n ≠ 0) (balance : Balance n) (unique : Unique53 n)
    (am : n.factorization 2 % 4 = 2) (hk : 2 ≤ k)
    (level : n.factorization 53 = 2^k*t) :
    PrimaryFacts n (53^(2^k)) (((53^(2^k))^t+1)/2) := by
  let X : ℕ := 53^(2^k)
  let R : ℕ := (X^t+1)/2
  change PrimaryFacts n X R
  have rep : component n 53 = X^t+1 := by
    simp only [component, level, pow_mul, X, Nat.add_comm 1]
  have m4 : X^t % 4 = 1 := by
    have h := ((show 53 ≡ 1 [MOD 4] by decide).pow (2^k)).pow t
    have hc : X^t ≡ 1 [MOD 4] := by simpa only [X, one_pow] using h
    change X^t % 4 = 1 % 4 at hc
    exact hc
  have odd : R%2=1 := by dsimp only [R]; omega
  have twice : 2*R = component n 53 := by rw [rep]; dsimp only [R]; omega
  have inC : R ∣ component n 53 := twice ▸ Nat.dvd_mul_left R 2
  have source := single_dvd balance (repeat_mem hn unique)
  have inN : R ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (twice ▸ source)
  obtain ⟨not3,not5,not53⟩ := OutsidePrimeBinary.three_outside hn balance unique am
  have outside53 : ¬53 ∣ R := fun h => not53 (h.trans inC)
  have pos : 0 < R := by omega
  have squarefree : Squarefree R := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp square
    have inR : p ∣ R := (Nat.dvd_mul_right p p).trans square
    have ne2 : p ≠ 2 := by rintro rfl; omega
    have ne53 : p ≠ 53 := fun eq => outside53 (eq ▸ inR)
    exact ne53 ((unique p).mp ⟨hp,ne2,by simpa only [sq] using square.trans inN⟩)
  have squareWitness : ∃ x : ℕ, R ∣ x^2 + 1 := by
    refine ⟨53^(2^(k-1)*t), ?_⟩
    have double : 2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have exponent : 2^k*t = (2^(k-1)*t)*2 := by rw [double]; ring
    have esq : X^t = (53^(2^(k-1)*t))^2 := by
      dsimp only [X]
      rw [← pow_mul, ← pow_mul, exponent]
    simpa only [rep, esq] using inC
  have base_ge : 3 ≤ X := calc
    3 ≤ (53:ℕ)^1 := by decide
    _ ≤ 53^(2^k) := Nat.pow_le_pow_right (by decide) (Nat.two_pow_pos k)
  exact ⟨odd,inC,inN,squarefree,fun h => not3 (h.trans inC),fun h => not5 (h.trans inC),
    outside53,squareWitness,pos,base_ge,twice⟩

#print axioms OutsidePrimePrimary.facts
end OutsidePrimePrimary
