import FormalConjectures.ErdosProblems.«687»
import IntegerWitness61

/-! A residue assignment covers every integer from 1 through 131 at prime cutoff 61. -/

namespace Fleet687.Exact61

private theorem listed_primes : ∀ p ∈ listedPrimes, p ≤ 61 ∧ p.Prime := by decide +kernel

theorem cover_131 : Green46.IsCoveredByResidues 61 131 := by
  refine ⟨residue, ?_⟩
  intro m hm
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
  obtain ⟨p, mem, hit⟩ := integer_cover_131 m lo hi
  exact ⟨p, (listed_primes p mem).1, (listed_primes p mem).2, hit⟩

theorem Y_sixty_one_lower : 131 ≤ Erdos687.Y 61 := by
  change 131 ≤ sSup {y : ℕ | Green46.IsCoveredByResidues 61 y}
  exact le_csSup ⟨primorial 61, fun y hy =>
    (Erdos687.lt_primorial_of_isCoveredByResidues (x := 61) (y := y) hy).le⟩ cover_131

#print axioms cover_131
#print axioms Y_sixty_one_lower

end Fleet687.Exact61
