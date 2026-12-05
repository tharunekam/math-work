module

public import IsolatedPattern

public section
namespace A154258.Isolated

/-- Fix any legally indexed Fibonacci pair.  Arbitrarily far into the canonical
H2 range it gives an actual upstream witness, and no smaller shift of any kind
can leave a prime. -/
theorem recurring_h2_witness (s t B : ℕ) (hs : 1 < s) (ht : 1 < t)
    (hodd : Odd (Nat.fib s) ∨ Odd (Nat.fib t)) :
    ∃ n > max B 300,
      (∃ p u v : ℕ, p.Prime ∧ Odd p ∧ 1 < u ∧ 1 < v ∧
        (Odd (Nat.fib u) ∨ Odd (Nat.fib v)) ∧ p + Nat.fib u + Nat.fib v ^ 2 = n) ∧
      (∃ p : ℕ, p.Prime ∧ Odd p ∧ p + Nat.fib s + Nat.fib t ^ 2 = n) ∧
      ∀ q c : ℕ, q.Prime → q+c=n → Nat.fib s + Nat.fib t ^ 2 ≤ c := by
  let d := Nat.fib s + Nat.fib t ^ 2
  obtain ⟨p,hpB,hp,ho,_,unique⟩ := repeat_pattern d (max B 300)
  have add : p + Nat.fib s + Nat.fib t ^ 2 = p+d := by dsimp [d]; omega
  refine ⟨p+d,by omega,⟨p,s,t,hp,ho,hs,ht,hodd,add⟩,⟨p,hp,ho,add⟩,?_⟩
  intro q c hq heq
  change d ≤ c
  by_contra! h
  have hh := (unique d c q (by omega) (by omega) hq heq).2
  omega

end A154258.Isolated

#print axioms A154258.Isolated.recurring_h2_witness
