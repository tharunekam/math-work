module

public import DyadicWitnesses
public import PrimeSupply
public import Mathlib.Data.Nat.Fib.Basic

public section
namespace A154258.Multiplicity

theorem exact_sun_many_distinct_primes (K B : ℕ) :
    ∃ n : ℕ, 300 < n ∧ B < n ∧ ∃ ws : List (ℕ × ℕ × ℕ),
      K < ws.length ∧ (ws.map Prod.fst).Nodup ∧ ∀ w ∈ ws,
        w.1.Prime ∧ Odd w.1 ∧ 1 < w.2.1 ∧ 1 < w.2.2 ∧
        B < w.2.1 ∧ B < w.2.2 ∧ (Odd (Nat.fib w.2.1) ∨ Odd (Nat.fib w.2.2)) ∧
        w.1 + Nat.fib w.2.1 + Nat.fib w.2.2 ^ 2 = n := by
  let N := B+301+200*(K+1)+1
  let m := 9*N+2
  have hm : 2 ≤ m := by dsimp [m]; omega
  obtain ⟨ps,huniq,hpos,hprimes,hbound⟩ := odd_prime_supply m hm
  have laws : Core.FibonacciLaws Nat.fib := {
    zero := Nat.fib_zero
    one := Nat.fib_one
    recurrence := fun _ => Nat.fib_add_two
    mono := fun h => Nat.fib_mono h
    strict := fun ha hab => (Nat.fib_lt_fib ha).mpr hab
    pos := fun n => Nat.fib_pos.mpr (Nat.succ_pos _)
    lower := fun h => Nat.le_fib_self h
    double := Nat.fib_two_mul_add_one }
  obtain ⟨n,hn,ws,hK,hdiff,hw⟩ := Core.dyadic_witnesses Nat.fib laws (B+301) K N
    (by dsimp [N]; omega) (by dsimp [N]; omega) ps huniq hpos
    (fun p hp => (hprimes p hp).2.2) hbound
  refine ⟨n,by omega,by omega,ws,hK,hdiff,?_⟩
  intro w hmem
  obtain ⟨hp,hs,ht,hs1,ht1,ho,he⟩ := hw w hmem
  obtain ⟨hprime,hodd,_⟩ := hprimes _ hp
  exact ⟨hprime,hodd,hs1,ht1,by omega,by omega,Or.inl (Nat.odd_iff.mpr ho),he⟩

end A154258.Multiplicity

#print axioms A154258.Multiplicity.exact_sun_many_distinct_primes
