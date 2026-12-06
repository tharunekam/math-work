import QuadraticResidual
import Mathlib.NumberTheory.PrimeCounting

/-! Lower growth of the maximal primorial covering length as primes enter.
Two consecutive new sites have opposite parity. The existing class modulo 2
covers one, so a newly available prime can cover the other. -/

namespace Fleet687.PrimeGrowth

private theorem cover_le_Y {x y : ℕ} (cover : Green46.IsCoveredByResidues x y) :
    y ≤ Erdos687.Y x := by
  change y ≤ sSup {k : ℕ | Green46.IsCoveredByResidues x k}
  exact le_csSup (s := {k : ℕ | Green46.IsCoveredByResidues x k})
    ⟨primorial x, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ cover

private theorem monotone_Y {z x : ℕ} (zx : z ≤ x) : Erdos687.Y z ≤ Erdos687.Y x := by
  obtain ⟨a, old⟩ := Fleet687.Quadratic.attained z
  apply cover_le_Y
  refine ⟨a, fun m hm => ?_⟩
  obtain ⟨p, pz, prime, hit⟩ := old m hm
  exact ⟨p, pz.trans zx, prime, hit⟩

theorem extend_by_two {z p y : ℕ} (two : 2 ≤ z) (next : z < p) (prime : p.Prime)
    (cover : Green46.IsCoveredByResidues z y) : Green46.IsCoveredByResidues p (y + 2) := by
  obtain ⟨a, old⟩ := cover
  let spare := if (y + 1) % 2 = a 2 % 2 then y + 2 else y + 1
  let b := fun q : ℕ => if q = p then spare else a q
  have two_ne : 2 ≠ p := by omega
  refine ⟨b, fun m hm => ?_⟩
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  by_cases earlier : m ≤ y
  · obtain ⟨q, qz, qprime, hit⟩ := old m (Finset.mem_Icc.mpr ⟨lo, earlier⟩)
    have other : q ≠ p := by omega
    exact ⟨q, qz.trans next.le, qprime, by simpa only [b, if_neg other] using hit⟩
  by_cases parity : m % 2 = a 2 % 2
  · refine ⟨2, two.trans next.le, Nat.prime_two, ?_⟩
    change m % 2 = b 2 % 2
    simpa only [b, if_neg two_ne] using parity
  · have chosen : m = spare := by
      dsimp only [spare]
      split <;> omega
    refine ⟨p, le_rfl, prime, ?_⟩
    change m % p = b p % p
    simp only [b, if_pos rfl, chosen]

theorem growth_at_prime {z p : ℕ} (two : 2 ≤ z) (next : z < p) (prime : p.Prime) :
    Erdos687.Y z + 2 ≤ Erdos687.Y p :=
  cover_le_Y (extend_by_two two next prime (Fleet687.Quadratic.attained z))

private theorem count_step (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + (if (n + 1).Prime then 1 else 0) := by
  rw [← Nat.primesLE_card_eq_primeCounting (n + 1), ← Nat.primesLE_card_eq_primeCounting n,
    Nat.primesLE_succ]
  have new_point : n + 1 ∉ Nat.primesLE n := by
    intro h
    have bound := (Nat.mem_primesLE.mp h).1
    omega
  by_cases prime : (n + 1).Prime
  · simp only [if_pos prime, Finset.card_insert_of_notMem new_point]
  · simp only [if_neg prime, Nat.add_zero]

theorem growth_between {z x : ℕ} (two : 2 ≤ z) (zx : z ≤ x) :
    Erdos687.Y z + 2 * (Nat.primeCounting x - Nat.primeCounting z) ≤ Erdos687.Y x := by
  induction x, zx using Nat.le_induction with
  | base => simp
  | succ n zn ih =>
    have counts := Nat.monotone_primeCounting zn
    rw [count_step]
    by_cases prime : (n + 1).Prime
    · rw [if_pos prime]
      have step : Erdos687.Y n + 2 ≤ Erdos687.Y (n + 1) :=
        growth_at_prime (two.trans zn) (Nat.lt_succ_self n) prime
      have increment : n.primeCounting + 1 - z.primeCounting =
          (n.primeCounting - z.primeCounting) + 1 := by omega
      calc
        _ = (Erdos687.Y z + 2 * (n.primeCounting - z.primeCounting)) + 2 := by
          rw [increment, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        _ ≤ Erdos687.Y n + 2 := Nat.add_le_add_right ih 2
        _ ≤ Erdos687.Y (n + 1) := step
    · rw [if_neg prime, Nat.add_zero]
      exact ih.trans (monotone_Y (Nat.le_succ n))

/-- After orienting the parity class, an interval of even length admits one
extra covered site at one of its ends. A maximal covering length is thus odd. -/
theorem maximum_is_odd {x : ℕ} (two : 2 ≤ x) : Erdos687.Y x % 2 = 1 := by
  set y := Erdos687.Y x with hy
  obtain ⟨a, old⟩ := Fleet687.Quadratic.attained x
  change ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p] at old
  by_contra deny
  have even : y % 2 = 0 := by omega
  have extension : Green46.IsCoveredByResidues x (y + 1) := by
    by_cases odd_class : a 2 % 2 = 1
    · refine ⟨a, fun m hm => ?_⟩
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
      by_cases previous : m ≤ y
      · exact old m (Finset.mem_Icc.mpr ⟨lo, previous⟩)
      · refine ⟨2, two, Nat.prime_two, ?_⟩
        change m % 2 = a 2 % 2
        omega
    · refine ⟨fun p => a p + 1, fun m hm => ?_⟩
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
      by_cases first : m = 1
      · refine ⟨2, two, Nat.prime_two, ?_⟩
        change m % 2 = (a 2 + 1) % 2
        omega
      · obtain ⟨p, px, prime, hit⟩ := old (m - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have recover : m - 1 + 1 = m := by omega
        exact ⟨p, px, prime, by simpa only [recover] using hit.add_right 1⟩
  have bound := cover_le_Y extension
  omega

#print axioms extend_by_two
#print axioms growth_at_prime
#print axioms growth_between
#print axioms maximum_is_odd

end Fleet687.PrimeGrowth
