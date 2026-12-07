module

public import Mathlib.NumberTheory.Primorial
public import WheelChinesePhase

namespace W388GapPersistence

/-- Before a new prime is inserted it is the first nontrivial old unit.
    The reflected pair of exceptional copy indices therefore exists. -/
public theorem prime_step_data {q : Nat} (prime : q.Prime) (large : 5 ≤ q) :
    let m := primorial (q-1)
    q < m ∧ m.Coprime q ∧
    (∀ n, 2 ≤ n → n < q → ¬m.Coprime n) ∧
    ∃ R, R < q ∧ q ∣ R*m+1 := by
  dsimp only
  have fresh : ¬ q ∣ primorial (q-1) := by
    intro d
    have bound := prime.dvd_primorial_iff.mp d
    omega
  have cop := (prime.coprime_iff_not_dvd.mpr fresh).symm
  have low := lt_primorial_self (n:=q-1) (by omega)
  have room : q < primorial (q-1) := by
    by_contra h
    have eq : primorial (q-1)=q := by omega
    exact fresh (eq.symm ▸ Nat.dvd_refl q)
  refine ⟨room,cop,?_,?_⟩
  · intro n two below un
    have p := Nat.minFac_prime (by omega : n ≠ 1)
    have pd := Nat.minFac_dvd n
    have sz := Nat.le_of_dvd (by omega : 0 < n) pd
    have pm := p.dvd_primorial_iff.mpr (by omega : n.minFac ≤ q-1)
    have one := Nat.dvd_gcd pm pd
    rw [un.gcd_eq_one] at one
    exact p.not_dvd_one one
  · obtain ⟨R,r,hit⟩ := choose_middle_copy (Nat.zero_lt_of_lt room) prime.pos
       (by omega : 1 < primorial (q-1)) cop
    exact ⟨R,r,by simpa only [Nat.add_comm] using hit⟩

#print axioms prime_step_data

end W388GapPersistence
