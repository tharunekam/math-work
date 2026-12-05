module
public import MaxResidualData
public import MultiplicityFrontier
public import LargestPrimeLucas

public section
namespace A154258.Bits.Multiplicity.Frontier

theorem bounded_by_box {n bound S T p : Nat} {divisors : List Nat}
    (stopS : n ≤ bound + f S) (stopT : n ≤ bound + f T ^ 2)
    (checked : noLarger n bound S T divisors = true) (w : ActualWitness p n) : p ≤ bound := by
  obtain ⟨hp,ho,s,t,hs,ht,_par,eq⟩ := w
  apply Nat.le_of_not_gt
  intro gt
  have ff (i : Nat) : f i = Nat.fib i := by simp only [f,Core.fibPair_eq]
  have sl : s < S := by
    apply Nat.lt_of_not_ge
    intro ge
    have hle := Nat.fib_mono ge
    rw [ff] at stopS
    omega
  have tl : t < T := by
    apply Nat.lt_of_not_ge
    intro ge
    have hle := Nat.pow_le_pow_left (Nat.fib_mono ge) 2
    rw [ff] at stopT
    omega
  have v : n - (f s + f t ^ 2) = p := by rw [ff,ff]; omega
  have row := List.all_eq_true.mp checked s (List.mem_range.mpr sl)
  have cell := List.all_eq_true.mp row t (List.mem_range.mpr tl)
  change decide (s ≤ 1 ∨ t ≤ 1 ∨ n - (f s + f t ^ 2) ≤ bound ∨
    (n - (f s + f t ^ 2)) % 2 ≠ 1 ∨ rough divisors (n - (f s + f t ^ 2)) = false) = true at cell
  rw [v] at cell
  rcases of_decide_eq_true cell with a | a | a | a | a
  · omega
  · omega
  · omega
  · exact a (Nat.odd_iff.mp ho)
  · rw [rough_of_prime divisors hp] at a
    contradiction

theorem sharpPrime : ActualWitness 99999954912911 100000004202714 ∧
    ∀ p, ActualWitness p 100000004202714 → p ≤ 99999954912911 := by
  constructor
  · exact ⟨A154258.CriticalWindow.q99999954912911,Nat.odd_iff.mpr (by decide),33,20,
      by decide,by decide,Or.inr (Nat.odd_iff.mpr (by decide)),by decide⟩
  · intro p hp
    exact bounded_by_box (S:=39) (T:=21) (by decide +kernel) (by decide +kernel) sharpBox hp

end A154258.Bits.Multiplicity.Frontier
#print axioms A154258.Bits.Multiplicity.Frontier.sharpPrime
