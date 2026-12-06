import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.ImaginaryQuadraticInert

private theorem mod_four_factor (a b : Fin 4) :
    a.val*b.val % 4 = 3 → a.val = 3 ∨ b.val = 3 := by
  revert a b
  decide

private theorem list_factor (L : List ℕ) : L.prod % 4 = 3 → ∃ p ∈ L, p % 4 = 3 := by
  induction L with
  | nil =>
    intro h
    norm_num at h
  | cons a L ih =>
    intro h
    change (a*L.prod) % 4 = 3 at h
    have cases := mod_four_factor
      ⟨a%4,Nat.mod_lt _ (by decide)⟩ ⟨L.prod%4,Nat.mod_lt _ (by decide)⟩
      ((Nat.mul_mod a L.prod 4).symm.trans h)
    rcases cases with left | right
    · exact ⟨a,List.mem_cons_self,left⟩
    · obtain ⟨p,hp,three⟩ := ih right
      exact ⟨p,List.mem_cons.mpr (Or.inr hp),three⟩

private theorem prime_factor {n : ℕ} (three : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  have nonzero : n ≠ 0 := by intro h; simp [h] at three
  obtain ⟨p,member,modulo⟩ := list_factor n.primeFactorsList (by
    rw [Nat.prod_primeFactorsList nonzero]
    exact three)
  exact ⟨p,Nat.prime_of_mem_primeFactorsList member,Nat.dvd_of_mem_primeFactorsList member,modulo⟩

/-- A prime outside an arbitrary finite set, congruent to three modulo four,
at which d has a nonzero square root. -/
theorem fresh_bounded (d : ℕ) (hd : 0 < d) (P : Finset ℕ) :
    ∃ p : ℕ, p ∉ P ∧ p ≤ 4*d*(∏ q ∈ P, max 1 q)^2 ∧ p.Prime ∧ p % 4 = 3 ∧
      ∃ r : ℤ, (p : ℤ) ∣ r^2-(d : ℤ) ∧ ¬(p : ℤ) ∣ r := by
  classical
  let s := ∏ q ∈ P, max 1 q
  have hs : 0 < s := Finset.prod_pos (fun _ _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  let N := 4*(d*s^2)-1
  have positive : 0 < d*s^2 := Nat.mul_pos hd (pow_pos hs 2)
  have three : N%4 = 3 := by dsimp [N]; omega
  have balance : N+1 = 4*(d*s^2) := by dsimp [N]; omega
  obtain ⟨p,hp,divN,threeP⟩ := prime_factor three
  have integral : (N : ℤ)+1 = 4*((d : ℤ)*(s : ℤ)^2) := by exact_mod_cast balance
  have divInt : (p : ℤ) ∣ (N : ℤ) := by exact_mod_cast divN
  let r : ℤ := 2*(d : ℤ)*(s : ℤ)
  have relation : r*(2*(s : ℤ)) = (N : ℤ)+1 := by
    rw [integral]
    dsimp [r]
    ring
  have unit : ¬ (p : ℤ) ∣ r := by
    intro bad
    have dividesNext : (p : ℤ) ∣ (N : ℤ)+1 := by
      rw [← relation]
      exact dvd_mul_of_dvd_left bad _
    have dividesOne : (p : ℤ) ∣ (1 : ℤ) := by simpa using dvd_sub dividesNext divInt
    have impossible : p ∣ 1 := by exact_mod_cast dividesOne
    exact hp.ne_one (by simpa using impossible)
  have outside : p ∉ P := by
    intro member
    have divS : p ∣ s := by
      simpa only [max_eq_right hp.one_le] using
        Finset.dvd_prod_of_mem (fun q : ℕ => max 1 q) member
    have castS : (p : ℤ) ∣ (s : ℤ) := by exact_mod_cast divS
    exact unit (dvd_mul_of_dvd_right castS (2*(d : ℤ)))
  have size : p ≤ 4*d*s^2 := calc
    p ≤ N := Nat.le_of_dvd (by omega : 0 < N) divN
    _ ≤ 4*(d*s^2) := by omega
    _ = 4*d*s^2 := by ring
  refine ⟨p,outside,size,hp,threeP,r,?_,unit⟩
  have N_eq : (N : ℤ) = 4*((d : ℤ)*(s : ℤ)^2)-1 := by omega
  have square : r^2-(d : ℤ) = (d : ℤ)*(N : ℤ) := by
    rw [N_eq]
    dsimp [r]
    ring
  rw [square]
  exact dvd_mul_of_dvd_right divInt _

/-- The qualitative avoidance form of the bounded construction. -/
theorem fresh (d : ℕ) (hd : 0 < d) (P : Finset ℕ) :
    ∃ p : ℕ, p ∉ P ∧ p.Prime ∧ p % 4 = 3 ∧
      ∃ r : ℤ, (p : ℤ) ∣ r^2-(d : ℤ) ∧ ¬(p : ℤ) ∣ r := by
  obtain ⟨p,avoid,_,prime,three,witness⟩ := fresh_bounded d hd P
  exact ⟨p,avoid,prime,three,witness⟩

/-- Arbitrarily large finite sets of primes in the required inert class with
a nonzero square root of the positive parameter d. -/
theorem inert_list (d k : ℕ) (hd : 0 < d) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p%4=3 ∧
      ∃ r : ℤ, (p : ℤ) ∣ r^2-(d : ℤ) ∧ ¬(p : ℤ) ∣ r := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨P,size,property⟩ := ih
    obtain ⟨p,freshP,hp,three,witness⟩ := fresh d hd P
    refine ⟨insert p P,?_,?_⟩
    · rw [Finset.card_insert_of_notMem freshP,size]
    · intro q hq
      rcases Finset.mem_insert.mp hq with eq | old
      · subst q
        exact ⟨hp,three,witness⟩
      · exact property q old

end Erdos132.ImaginaryQuadraticInert
#print axioms Erdos132.ImaginaryQuadraticInert.fresh_bounded
#print axioms Erdos132.ImaginaryQuadraticInert.fresh
#print axioms Erdos132.ImaginaryQuadraticInert.inert_list
