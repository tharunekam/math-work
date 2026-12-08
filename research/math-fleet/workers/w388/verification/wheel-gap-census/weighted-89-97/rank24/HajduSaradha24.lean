import FormalConjectures.ErdosProblems.«970»

/-! An explicit interval witnessing the Hajdu–Saradha rank-24 example.
Their half-cover is reproduced in the adjacent certificate and direct checker. -/
namespace HajduSaradha24

def modulus : ℕ := 33811872275083107434305694334326610
def leftUnit : ℕ := 33669069844017130612219736723151917

private theorem cardinality : modulus.primeFactors.card = 24 := by
  change (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53 * 59 * 61 * 67 * 73 * 79 * 83 * 89 * 101 : ℕ).primeFactors.card = 24
  rw [Nat.primeFactors_mul (a := 334771012624585222121838557765610) (b := 101) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 3761472051961631709234141098490) (b := 89) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 45318940385079900111254712030) (b := 83) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 573657473228859495079173570) (b := 79) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 7858321551080267055879090) (b := 73) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 117288381359406970983270) (b := 67) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 1922760350154212639070) (b := 61) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 32589158477190044730) (b := 59) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 614889782588491410) (b := 53) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 13082761331670030) (b := 47) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 304250263527210) (b := 43) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 7420738134810) (b := 41) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 200560490130) (b := 37) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 6469693230) (b := 31) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 223092870) (b := 29) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 9699690) (b := 23) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 510510) (b := 19) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 30030) (b := 17) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 2310) (b := 13) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 210) (b := 11) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 30) (b := 7) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 6) (b := 5) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a := 2) (b := 3) (by decide) (by decide)]
  simp only [(show Nat.Prime 2 by decide).primeFactors,
    (show Nat.Prime 3 by decide).primeFactors,
    (show Nat.Prime 5 by decide).primeFactors,
    (show Nat.Prime 7 by decide).primeFactors,
    (show Nat.Prime 11 by decide).primeFactors,
    (show Nat.Prime 13 by decide).primeFactors,
    (show Nat.Prime 17 by decide).primeFactors,
    (show Nat.Prime 19 by decide).primeFactors,
    (show Nat.Prime 23 by decide).primeFactors,
    (show Nat.Prime 29 by decide).primeFactors,
    (show Nat.Prime 31 by decide).primeFactors,
    (show Nat.Prime 37 by decide).primeFactors,
    (show Nat.Prime 41 by decide).primeFactors,
    (show Nat.Prime 43 by decide).primeFactors,
    (show Nat.Prime 47 by decide).primeFactors,
    (show Nat.Prime 53 by decide).primeFactors,
    (show Nat.Prime 59 by decide).primeFactors,
    (show Nat.Prime 61 by decide).primeFactors,
    (show Nat.Prime 67 by decide).primeFactors,
    (show Nat.Prime 73 by decide).primeFactors,
    (show Nat.Prime 79 by decide).primeFactors,
    (show Nat.Prime 83 by decide).primeFactors,
    (show Nat.Prime 89 by decide).primeFactors,
    (show Nat.Prime 101 by decide).primeFactors] <;> decide

private theorem interior :
    (List.range 235).all (fun i => decide (¬(leftUnit + 1 + i).Coprime modulus)) := by decide

theorem endpoints_and_interior :
    leftUnit.Coprime modulus ∧ (leftUnit + 236).Coprime modulus ∧
      ∀ i : ℕ, i < 235 → ¬(leftUnit + 1 + i).Coprime modulus := by
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp interior i (List.mem_range.mpr hi))

theorem no_short_bound (m : ℕ) (hm : m ≤ 235) : ¬Erdos970.IsJacobsthalBound 24 m := by
  intro h
  obtain ⟨i, hi, good⟩ := h modulus (by decide) cardinality.le (↑(leftUnit + 1 : ℕ) : ℤ)
  have hit : (leftUnit + 1 + i).Coprime modulus := by
    simpa only [← Int.natCast_add, Int.natAbs_natCast] using good
  exact endpoints_and_interior.2.2 i (lt_of_lt_of_le hi hm) hit

end HajduSaradha24

#print axioms HajduSaradha24.endpoints_and_interior
#print axioms HajduSaradha24.no_short_bound
