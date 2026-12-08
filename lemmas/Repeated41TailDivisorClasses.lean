import Repeated41TailOddMultiplier
import Repeated41TailAurifeuille

namespace Repeated41TailDivisorClasses

/-- Divisor formulation of primality, identical to `Nat.prime_def_lt'`. -/
def Prime (p : Nat) := 2≤p ∧ ∀ r, 2≤r → r<p → ¬ r∣p

private theorem divisor_residue {B : Nat} (pos : 0<B)
    (primeRes : ∀ q, Prime q → q∣B → q≠5 → q%3=1) :
    ∀ F, F∣B → ¬ 5∣F → F%3=1 := by
  intro F
  induction F using Nat.strongRecOn with
  | ind F ih =>
    intro hF h5
    have hpos : 0<F := Nat.pos_of_dvd_of_pos hF pos
    by_cases one : F=1
    · rw [one]
    by_cases prime : Prime F
    · exact primeRes F prime hF (by rintro rfl; exact h5 (by decide))
    have pp : ¬ ∀ r, 2≤r → r<F → ¬ r∣F := fun h => prime ⟨by omega,h⟩
    obtain ⟨r,hr,hl,hd⟩ : ∃ r, 2≤r ∧ r<F ∧ r∣F := Classical.byContradiction (by
      intro h
      exact pp (fun r h1 h2 h3 => h ⟨r,h1,h2,h3⟩))
    obtain ⟨s,es⟩ := hd
    have hd : r∣F := ⟨s,es⟩
    have hs : s∣F := es ▸ Nat.dvd_mul_left s r
    have sp : 0<s := Nat.pos_of_dvd_of_pos hs hpos
    have sl : s<F := by
      calc
        s = 1*s := by rw [Nat.one_mul]
        _ < r*s := Nat.mul_lt_mul_of_pos_right (by omega) sp
        _ = F := es.symm
    have rr := ih r hl (Nat.dvd_trans hd hF) (fun h => h5 (Nat.dvd_trans h hd))
    have sr := ih s sl (Nat.dvd_trans hs hF) (fun h => h5 (Nat.dvd_trans h hs))
    rw [es,Nat.mul_mod,rr,sr]

/-- Every divisor of the odd half of the binary exponent belongs to one or
three modulo eight, provided binary prime divisors other than five are one modulo three. -/
theorem all_divisors {u : Nat} (odd : u%2=1)
    (primeRes : ∀ q, Prime q → q∣2^(2*u)+1 → q≠5 → q%3=1)
    {d : Nat} (hd : d∣u) : d%8=1 ∨ d%8=3 := by
  have dodd : d%2=1 := by
    obtain ⟨k,e⟩ := hd
    rw [e,Nat.mul_mod] at odd
    by_cases h : d%2=0
    · simp [h] at odd
    · omega
  by_cases h : d%8=5 ∨ d%8=7
  · obtain ⟨F,hF,hr,h5⟩ := Repeated41TailAurifeuille.obstruction d h
    have divides := Repeated41TailOddMultiplier.lift hF hd odd
    have := divisor_residue (Nat.zero_lt_succ (2^(2*u))) primeRes F divides h5
    omega
  · omega

private theorem pow_period41 (k : Nat) : 2^(20*k)%41=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem binary_not_41 (a : Nat) (h : a%20≠10) : ¬41 ∣ 2^a+1 := by
  have table : ∀ i : Fin 20, i.val≠10 → (2^i.val+1)%41≠0 := by decide +kernel
  have t:=table ⟨a%20,Nat.mod_lt _ (by decide)⟩ h
  have e : a=20*(a/20)+a%20 := by omega
  intro hd
  have dv := Nat.mod_eq_zero_of_dvd hd
  have rem : 2^a%41=2^(a%20)%41 := calc
    _ = 2^(20*(a/20)+a%20)%41 := congrArg (fun z => 2^z%41) e
    _ = _ := by rw [Nat.pow_add,Nat.mul_mod,pow_period41,Nat.one_mul,Nat.mod_mod]
  apply t
  change (2^(a%20)+1)%41=0
  rw [Nat.add_mod,←rem,←Nat.add_mod]
  exact dv

/-- The unique supplier of three accounts for the residue hypothesis above. -/
theorem supplier_classes {u : Nat} (odd : u%2=1) (ha : (2*u)%20≠10)
    (supported : Nat → Prop)
    (seed : ∀ q, Prime q → q≠2 → q≠41 → q∣2^(2*u)+1 → supported q)
    (taken : ∀ q, supported q → 3∣q+1 → q=5)
    {d : Nat} (hd : d∣u) : d%8=1 ∨ d%8=3 := by
  apply all_divisors odd _ hd
  intro q prime dv ne5
  have b3 : (2^(2*u)+1)%3=2 := by
    have p (k : Nat) : 4^k%3=1 := by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
    rw [Nat.pow_mul,show 2^2=4 by decide,Nat.add_mod,p]
  have b2 : ¬2∣2^(2*u)+1 := by
    have pos : 0<2*u := by omega
    obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [ej, Nat.pow_succ]
    omega
  have s:=seed q prime (by rintro rfl; exact b2 dv)
    (by rintro rfl; exact binary_not_41 _ ha dv) dv
  have c : ¬3∣q := fun h => (by have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h dv); omega)
  have n : ¬3∣q+1 := fun h => ne5 (taken q s h)
  omega

end Repeated41TailDivisorClasses
