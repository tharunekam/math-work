namespace Fleet661

lemma splitPrimeProduct_sum_two_squares (P : Finset ℕ)
    (hall : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1) :
    ∃ x y : ℕ, (∏ p ∈ P, p) = x^2 + y^2 := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | @insert p S hps ih =>
    have hp := hall p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, Nat.Prime q ∧ q % 4 = 1 :=
      fun q hq => hall q (Finset.mem_insert_of_mem hq)
    letI : Fact p.Prime := ⟨hp.1⟩
    have hp4 := hp.2
    obtain ⟨u,v,huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3)
    obtain ⟨x,y,hxy⟩ := ih hS
    rw [Finset.prod_insert hps]
    exact Nat.sq_add_sq_mul huv.symm hxy

/-- Complete tile colors for a squarefree product of split rational primes. -/
theorem exists_splitPrimeProduct_plane_colors (P : Finset ℕ) (M T : ℕ) [NeZero M]
    (hM : M = ∏ p ∈ P, p) (hP : ∀ p ∈ P, Nat.Prime p ∧ p % 4 = 1) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = ((∏ p ∈ P, (2*p - 1)) - 1) * T^2 ∧ B.card = T^2 ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (2*M*T^2)).card := by
  have hrep : ∃ x y : ℕ, M = x^2 + y^2 := by
    rw [hM]
    exact splitPrimeProduct_sum_two_squares P hP
  obtain ⟨A,B,ha,hb,hd,hk⟩ := exists_unequal_normZero_plane_colors M T hrep
  rw [splitPrimeProduct_normZeroResidues_card P M hM hP] at ha
  exact ⟨A,B,ha,hb,hd,hk⟩

end Fleet661
