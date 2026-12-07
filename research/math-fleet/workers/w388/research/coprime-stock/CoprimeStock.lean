import FormalConjectures.ErdosProblems.«970»
import Mathlib.Data.Nat.PrimeFin

/-! Abundance of coprime integers from a genuine signed-interval Jacobsthal bound. -/
namespace W388CoprimeStock

/-- Extend a positive modulus by at most one prime factor for each listed offset. -/
theorem attach_factors (a n : ℕ) (S : Finset ℕ) (ha : 2 ≤ a) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ m.primeFactors.card ≤ n.primeFactors.card + S.card ∧
      ∀ i ∈ S, ¬ (a+i).Coprime m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨n,hn,dvd_rfl,by simp,by simp⟩
  | @insert i S out ih =>
    obtain ⟨m,hm,div,count,old⟩ := ih
    let p := (a+i).minFac
    have prime : p.Prime := Nat.minFac_prime (by omega)
    have left : m ∣ m*p := dvd_mul_right _ _
    have right : p ∣ m*p := dvd_mul_left _ _
    refine ⟨m*p,Nat.mul_pos hm prime.pos,div.trans left,?_,?_⟩
    · rw [Nat.primeFactors_mul hm.ne' prime.ne_zero, prime.primeFactors,
        Finset.card_insert_of_notMem out]
      have union := Finset.card_union_le m.primeFactors ({p}:Finset ℕ)
      simp only [Finset.card_singleton] at union
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | rest
      · exact Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p,prime,Nat.minFac_dvd _,right⟩
      · exact fun cop => old j rest (Nat.Coprime.of_dvd_right left cop)

/-- A uniform bound at k+r forces at least r+1 survivors of a k-factor modulus
in each length-J interval. -/
theorem abundant {k r J n : ℕ} (hn : 0 < n) (count : n.primeFactors.card ≤ k)
    (bound : Erdos970.IsJacobsthalBound (k+r) J) (a : ℕ) :
    r < ((Finset.range J).filter fun i => (a+i).Coprime n).card := by
  classical
  by_contra! few
  let S := (Finset.range J).filter fun i => (a+i).Coprime n
  let A := a + 2*n
  have ha : 2 ≤ A := by dsimp [A]; omega
  obtain ⟨m,hm,div,size,hit⟩ := attach_factors A n S ha hn
  have budget : m.primeFactors.card ≤ k+r := size.trans (Nat.add_le_add count few)
  obtain ⟨i,hi,cop⟩ := bound m hm budget (A : ℤ)
  have cm : (A+i).Coprime m := by
    exact cop
  have cn := Nat.Coprime.of_dvd_right div cm
  have eq : A+i = (a+i)+2*n := by dsimp [A]; omega
  rw [eq] at cn
  have orig : (a+i).Coprime n := (Nat.coprime_add_mul_right_left _ _ _).mp cn
  exact (hit i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,orig⟩)) cm

#print axioms attach_factors
#print axioms abundant

end W388CoprimeStock
