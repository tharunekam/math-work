import lemmas.PrimitiveInertSuccessor
import lemmas.PrimitiveFermat

namespace PrimitiveSelector

/-- A prime successor with the order, valuation, and size bounds needed to build
the finite prime chains. The same prime supplies all four properties. -/
structure InertPrimeEdge (p q : Nat) : Prop where
  prime : PrimeByDivisors q
  modFour : q % 4 = 3
  growth : 2*p+1 ≤ q
  units : q.Coprime (4*25)
  order : ∀ d : Nat, 25^d % q = 1 ↔ p ∣ d
  valuation : ∃ k v : Nat, q.Coprime v ∧ 25^p = 1+q^(2*k+1)*v ∧
    q^(2*k+2) ≤ 5^(2*p)

private theorem primeCoprime {q a : Nat} (prime : PrimeByDivisors q)
    (h : ¬ q ∣ a) : q.Coprime a := by
  rcases prime.2 (q.gcd a) (Nat.gcd_dvd_left q a) with unit | eq
  · exact unit
  · exact False.elim (h (eq ▸ Nat.gcd_dvd_right q a))

theorem existsGrowingInertSuccessor {p : Nat} (hp : PrimeByDivisors p) (hp4 : p % 4 = 3) :
    ∃ q, InertPrimeEdge p q := by
  obtain ⟨q,k,v,hq,hq4,unit,id,bound,period⟩ := existsInertSuccessor hp hp4
  have hqpos := hq.1
  have noTwo : ¬ q ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have noFive : ¬ q ∣ 5 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 5) h
    have eq : q = 3 := by omega
    subst q
    exact (by decide : ¬ 3 ∣ 5) h
  have two := primeCoprime hq noTwo
  have five := primeCoprime hq noFive
  have units : q.Coprime (4*25) := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨two,two⟩, Nat.coprime_mul_iff_right.mpr ⟨five,five⟩⟩
  have no25 : ¬ q ∣ 25 := fun h => noFive (five.dvd_of_dvd_mul_left (show q ∣ 5*5 from h))
  obtain ⟨t, ht⟩ := (period (q-1)).mp (fermatPrimeByDivisors hq 25 no25)
  have twoLe : 2 ≤ t := by
    by_cases zero : t = 0
    · simp [zero] at ht
      omega
    by_cases one : t = 1
    · simp [one] at ht
      omega
    omega
  have lower := Nat.mul_le_mul_left p twoLe
  exact ⟨q, hq, hq4, by omega, units, period, k,v,unit,id,bound⟩

end PrimitiveSelector
