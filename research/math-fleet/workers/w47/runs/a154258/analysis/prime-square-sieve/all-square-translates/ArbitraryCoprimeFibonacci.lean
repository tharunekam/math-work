import NonsquareFibonacciOffsets
import PrimeSquareAvoidance
import FixedMenuComposite

namespace SunA154258.CoprimeFibonacciMenu

def GoodRow (D : Finset ℕ) (B k m : ℕ) : Prop :=
  (∀ d∈D, (m-1)^2<m^2-d ∧ m^2-d<m^2 ∧ Odd (m^2-d) ∧
    (∃ i : ℕ, 1<i ∧ 1<2 ∧ Odd (Nat.fib 2) ∧
      (m^2-d)+Nat.fib i+(Nat.fib 2)^2=m^2+2) ∧
    (∀ p : ℕ, p.Prime → p≤B → ¬p∣m^2-d) ∧
    ∃ ps : Finset ℕ, ps.card=k ∧ ∀ p∈ps, p.Prime ∧ B<p ∧ p∣m^2-d ∧ p<m^2-d) ∧
  (∀ d∈D, ∀ e∈D, d≠e → (m^2-d).Coprime (m^2-e))

/-- Arbitrarily many irreducible quadratic candidates for m²+2 can be
simultaneously pairwise coprime, B-rough, and individually divisible by
k different proper primes above B. The root can be chosen arbitrarily far
out in every prescribed reduced residue class. -/
theorem arbitrarily_many_coprime_candidates (K B k M r : ℕ) (mpos : 0<M) (unit : r.Coprime M) :
    ∃ D : Finset ℕ, D.card=K ∧
      (∀ d∈D, 0<d ∧ (¬∃ x : ℕ, d=x^2) ∧ ∃ i : ℕ, 2<i ∧ d+1=Nat.fib i) ∧
      ∀ X : ℕ, ∃ m>X, m.Prime ∧ m≡r [MOD M] ∧ GoodRow D B k m := by
  classical
  let G := max M ((K+1)^2)
  obtain ⟨D,card,data,divisible⟩ := fibonacci_offsets G K
  let top := D.sup id
  let T := max (max B 2) top
  have gx : (D.card+1)^2≤G := by rw [card]; exact le_max_right _ _
  obtain ⟨Q,b,qpos,bu,mq,br,protected⟩ := PrimeSquareAvoidance.finite_sieve D G T M r mpos unit
    (le_max_left _ _) gx divisible
  refine ⟨D,card,data,?_⟩
  intro X
  obtain ⟨m,large,prime,mb,locked⟩ := FixedMenu.many_prime_divisors D (fun d h => (data d h).1)
    B k Q b (X+top+3) qpos bu
  have mz : 2<m := by omega
  have msq : m≤m^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right m (by omega)
  have bound (d : ℕ) (hd : d∈D) : d≤top := Finset.le_sup (f:=id) hd
  have rough (d : ℕ) (hd : d∈D) (p : ℕ) (pp : p.Prime) (low : p≤T) :
      ¬ p∣m^2-d := by
    intro dvd
    have cap := bound d hd
    have eq : d≡m^2 [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd
    exact protected m mb p pp low d hd eq.symm
  refine ⟨m,by omega,prime,(mb.of_dvd mq).trans br,?_,?_⟩
  · intro d hd
    obtain ⟨dp,_,i,ix,fi⟩ := data d hd
    have cap := bound d hd
    have left : (m-1)^2<m^2-d := by
      obtain ⟨u,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
      have id : m^2=(m-1)^2+(2*u+1) := by rw [eq]; simp only [Nat.succ_sub_one]; ring
      omega
    have no2 := rough d hd 2 Nat.prime_two (le_trans (le_max_right _ _) (le_max_left _ _))
    have odd : Odd (m^2-d) := Nat.odd_iff.mpr (by
      by_contra h
      exact no2 (Nat.dvd_of_mod_eq_zero (by omega)))
    have sum : (m^2-d)+Nat.fib i+(Nat.fib 2)^2=m^2+2 := by rw [←fi,Nat.fib_two]; omega
    exact ⟨left,by omega,odd,⟨i,by omega,by decide,⟨0,by decide⟩,sum⟩,
      fun p pp low => rough d hd p pp (le_trans low (le_trans (le_max_left _ _) (le_max_left _ _))),
      locked d hd⟩
  · intro d hd e he ne
    by_contra bad
    obtain ⟨p,pr,pd,pe⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have cd := bound d hd
    have ce := bound e he
    have psmall : p≤top := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · have dvd := Nat.dvd_sub pd pe
        have eq : m^2-d-(m^2-e)=e-d := by omega
        rw [eq] at dvd
        have le := Nat.le_of_dvd (show 0<e-d by omega) dvd
        omega
      · have dvd := Nat.dvd_sub pe pd
        have eq : m^2-e-(m^2-d)=d-e := by omega
        rw [eq] at dvd
        have le := Nat.le_of_dvd (show 0<d-e by omega) dvd
        omega
    exact rough d hd p pr (psmall.trans (le_max_right _ _)) pd

#print axioms arbitrarily_many_coprime_candidates
end SunA154258.CoprimeFibonacciMenu
