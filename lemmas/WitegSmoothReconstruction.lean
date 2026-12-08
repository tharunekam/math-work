module
prelude
public import Init.ByCases
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Omega
public import Init.Classical
public import Init.RCases
public import Init.Data.AC
public import Init.TacticsExtra
@[expose] public section

namespace WitegSmoothReconstruction

/-- The elementary divisor characterization of a natural prime. -/
def PrimeDivisors (q : Nat) : Prop := 2 ≤ q ∧ ∀ d, d ∣ q → d=1 ∨ d=q

theorem prime_divisor (n : Nat) (big : 2 ≤ n) : ∃ q, PrimeDivisors q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prime : ∀ d, d ∣ n → d=1 ∨ d=n
    · exact ⟨n,⟨big,prime⟩,Nat.dvd_refl n⟩
    · apply Classical.byContradiction
      intro no
      apply prime
      intro d divides
      by_cases one : d=1
      · exact Or.inl one
      by_cases same : d=n
      · exact Or.inr same
      have positive : 0 < n := by omega
      have dle := Nat.le_of_dvd positive divides
      have dne : d ≠ 0 := fun h => by
        subst d
        have e := Nat.eq_zero_of_zero_dvd divides
        omega
      obtain ⟨q,hq,qd⟩ := ih d (by omega) (by omega)
      exact False.elim (no ⟨q,hq,Nat.dvd_trans qd divides⟩)

/-- Prime support on three permitted bases gives a product of powers. -/
theorem reconstruct {w z : Nat} (n : Nat) (positive : 0<n)
    (support : ∀ q, PrimeDivisors q → q ∣ n → q=2 ∨ q=w ∨ q=z) :
    ∃ k i j : Nat, n=2^k*w^i*z^j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n=1
    · exact ⟨0,0,0,by simp [one]⟩
    obtain ⟨q,hq,dq⟩ := prime_divisor n (by omega)
    obtain ⟨m,hm⟩ := dq
    have mq : m*q=n := (Nat.mul_comm m q).trans hm.symm
    have mp : 0<m := by
      apply Classical.byContradiction
      intro h
      have mz : m=0 := by omega
      simp [mz] at mq
      omega
    have small : m<n := by
      calc m = m*1 := (Nat.mul_one _).symm
           _ < m*q := Nat.mul_lt_mul_of_pos_left (by have hh := hq.1; omega) mp
           _ = n := mq
    have md : m ∣ n := ⟨q,mq.symm⟩
    obtain ⟨k,i,j,rec⟩ := ih m small mp (fun a ha ham => support a ha (Nat.dvd_trans ham md))
    have qd : q ∣ n := ⟨m,hm⟩
    rcases support q hq qd with eq | eq | eq
    · exact ⟨k+1,i,j,by rw [←mq,eq,rec,Nat.pow_succ]; ac_rfl⟩
    · exact ⟨k,i+1,j,by rw [←mq,eq,rec,Nat.pow_succ]; ac_rfl⟩
    · exact ⟨k,i,j+1,by rw [←mq,eq,rec,Nat.pow_succ]; ac_rfl⟩

/-- Removing one factor of two before recursion makes the binary exponent positive. -/
theorem even_reconstruct {w z p : Nat} (even : 2 ∣ p+1)
    (support : ∀ q, PrimeDivisors q → q ∣ p+1 → q=2 ∨ q=w ∨ q=z) :
    ∃ k i j : Nat, 1≤k ∧ p+1=2^k*w^i*z^j := by
  obtain ⟨m,hm⟩ := even
  have mp : 0<m := by omega
  have md : m ∣ p+1 := ⟨2,hm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨k,i,j,rec⟩ := reconstruct m mp (fun q hq hqm => support q hq (Nat.dvd_trans hqm md))
  exact ⟨k+1,i,j,by omega,by rw [hm,rec,Nat.pow_succ]; ac_rfl⟩

#print axioms prime_divisor
#print axioms reconstruct
#print axioms even_reconstruct
end WitegSmoothReconstruction
