import RectangleArithmetic
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Fib.Basic

namespace SunA154258.HardRectangle

theorem squares_modEq (m x k : Nat) : squares m x k ≡ x ^ (2^k) [MOD m] := by
  induction k with
  | zero => simpa [squares] using Nat.mod_modEq x m
  | succ k ih =>
    change (squares m x k * squares m x k) % m ≡ x^(2^(k+1)) [MOD m]
    rw [pow_succ 2 k, pow_mul, pow_two]
    exact (Nat.mod_modEq _ m).trans (ih.mul ih)

theorem prime_of_squares {n x k : Nat} (hn : 2 ≤ n) (ho : n % 2 = 1)
    (small : n < (2^(k+1)+1)^2) (witness : squares n x k = n-1) : n.Prime := by
  have eqn := (squares_modEq n x k).add_right 1
  have hd : n ∣ x^(2^k)+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact eqn.symm.trans (by rw [witness,Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl n))
  by_contra composite
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hf := Nat.minFac_dvd n
  have odd_factor : n.minFac ≠ 2 := by
    intro h
    have two_dvd : 2 ∣ n := h ▸ hf
    have rem := Nat.mod_eq_zero_of_dvd two_dvd
    omega
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt hp odd_factor (dvd_trans hf hd)
  have hu1 : 1 ≤ u := by
    apply Classical.byContradiction
    intro no
    have h0 : u = 0 := by omega
    have hmin := hp.two_le
    simp [h0] at hu
    omega
  have lower : 2^(k+1)+1 ≤ n.minFac := by
    calc
      2^(k+1)+1 = 1 * 2^(k+1)+1 := by simp
      _ ≤ u * 2^(k+1)+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hu1) 1
      _ = n.minFac := hu.symm
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left lower 2).trans (Nat.minFac_sq_le_self (by omega) composite))) small

theorem fibPair_eq (j : Nat) : fibPair j = (Nat.fib j,Nat.fib (j+1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((fibPair j).2,(fibPair j).1+(fibPair j).2) = _
    rw [ih]
    exact Prod.ext rfl Nat.fib_add_two.symm

theorem fastFib_eq (j : Nat) : fastFib j = Nat.fib j := by
  exact congrArg Prod.fst (fibPair_eq j)

def boundedRep (n K : Nat) : Prop :=
  ∃ p s t : Nat, p.Prime ∧ p%2=1 ∧ 2≤s ∧ 2≤t ∧ s≤K ∧ t≤K ∧
    (Nat.fib s%2=1 ∨ Nat.fib t%2=1) ∧ n=p+(Nat.fib s+Nat.fib t*Nat.fib t)

theorem exclude_covered {n K : Nat} 
    (certificate : ∀ i j : Fin (K-1),
      ∃ d, covered n (i.val+2) (j.val+2) d = true) :
    ¬boundedRep n K := by
  rintro ⟨p,s,t,hp,_,hs,ht,hsK,htK,had,heq⟩
  let i : Fin (K-1) := ⟨s-2,by omega⟩
  let j : Fin (K-1) := ⟨t-2,by omega⟩
  have si : i.val+2=s := by dsimp [i]; omega
  have tj : j.val+2=t := by dsimp [j]; omega
  obtain ⟨d,hc⟩ := certificate i j
  rw [si,tj] at hc
  simp only [covered, fastFib_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, and_assoc] at hc
  rcases hc with heven | ⟨hd,hlt,hmod⟩
  · rcases had with hs'|ht' <;> omega
  · have hr : n-(Nat.fib s+Nat.fib t*Nat.fib t)=p := by omega
    rw [hr] at hlt hmod
    have hdvd := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hp).mp hdvd with eq1|eqp <;> omega

end SunA154258.HardRectangle
