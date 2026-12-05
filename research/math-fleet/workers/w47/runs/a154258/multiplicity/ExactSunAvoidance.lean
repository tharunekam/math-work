module

public import QuantitativeAvoidance
public import PrimeSupply
public import Mathlib.Data.Nat.Fib.Basic

public section
namespace A154258.Multiplicity

/-- Along arbitrarily large inputs, the number of distinct large prime
summands grows at least proportionally to the binary logarithm, even when
a specified finite set of primes is forbidden and both indices must grow. -/
theorem exact_sun_log_multiplicity (K B : ℕ) (forbidden : List ℕ) :
    ∃ n : ℕ, 300 < n ∧ B < n ∧ ∃ ws : List (ℕ × ℕ × ℕ),
      K < ws.length ∧ n.log2 < 3700*ws.length ∧ (ws.map Prod.fst).Nodup ∧ ∀ w ∈ ws,
        w.1.Prime ∧ Odd w.1 ∧ B < w.1 ∧ w.1 ∉ forbidden ∧
        1 < w.2.1 ∧ 1 < w.2.2 ∧ B < w.2.1 ∧ B < w.2.2 ∧
        (Odd (Nat.fib w.2.1) ∨ Odd (Nat.fib w.2.2)) ∧
        w.1 + Nat.fib w.2.1 + Nat.fib w.2.2 ^ 2 = n := by
  have laws : Core.FibonacciLaws Nat.fib := {
    zero := Nat.fib_zero
    one := Nat.fib_one
    recurrence := fun _ => Nat.fib_add_two
    mono := fun h => Nat.fib_mono h
    strict := fun ha hab => (Nat.fib_lt_fib ha).mpr hab
    pos := fun n => Nat.fib_pos.mpr (Nat.succ_pos _)
    lower := fun h => Nat.le_fib_self h
    double := Nat.fib_two_mul_add_one }
  have supply : ∀ m : ℕ, 2 ≤ m → ∃ ps : List ℕ, ps.Nodup ∧ 0 < ps.length ∧
      (∀ p ∈ ps, (p.Prime ∧ Odd p) ∧ p ≤ 2^m) ∧ 2^m ≤ 5*m*ps.length := by
    intro m hm
    obtain ⟨ps,hu,hpos,hprops,hsize⟩ := odd_prime_supply m hm
    exact ⟨ps,hu,hpos,fun p hp => ⟨⟨(hprops p hp).1,(hprops p hp).2.1⟩,
      (hprops p hp).2.2⟩,hsize⟩
  obtain ⟨n,hn,hB,ws,hK,hlog,hu,hw⟩ :=
    Core.quantitative_avoidance Nat.fib laws (fun p => p.Prime ∧ Odd p) supply K B forbidden
  refine ⟨n,hn,hB,ws,hK,hlog,hu,?_⟩
  intro w h
  obtain ⟨⟨hp,ho⟩,hlarge,hnot,hs,ht,hs1,ht1,hodd,he⟩ := hw w h
  exact ⟨hp,ho,hlarge,hnot,hs1,ht1,hs,ht,Or.inl (Nat.odd_iff.mpr hodd),he⟩

end A154258.Multiplicity

#print axioms A154258.Multiplicity.exact_sun_log_multiplicity
