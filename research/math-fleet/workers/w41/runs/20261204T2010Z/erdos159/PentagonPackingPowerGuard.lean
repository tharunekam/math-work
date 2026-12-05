import C4PentagonPackingPower

open SimpleGraph Finset Erdos159Research
universe u

example {V : Type u} (G : SimpleGraph V) (P : List (Copy (cycleGraph 5) G)) (S : Finset V)
    (hp : P.Pairwise (fun f g => ∀ i j, f i ≠ g j)) (hs : ∀ f ∈ P, ∀ i, f i ∈ S) :
    5 * P.length ≤ S.card := pentagon_packing_card_le G P S hp hs

example {a n t : ℕ} (hn : 1 ≤ n) (ha : a ≤ n) (ht : t ≤ a*(Nat.sqrt (2*a-1)+2)) :
    (t : ℝ) ≤ 4*(n : ℝ)^(3/2 : ℝ) := pentagon_remainder_le_three_halves hn ha ht

example {n m : ℕ} (G : SimpleGraph (Fin m)) (hn : 1 ≤ n)
    (h4 : ¬ (cycleGraph 4).IsContained G) (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    ∃ P : List (Copy (cycleGraph 5) G), P.Pairwise (fun f g => ∀ i j, f i ≠ g j) ∧
      (m : ℝ) ≤ ((5 * P.length : ℕ) : ℝ) + 4*(n : ℝ)^(3/2 : ℝ) :=
  exists_packing_covering_order G hn h4 hi

example (h : PentagonPackingPowerBound) : Erdos159DegreeNormalization.UniformBound :=
  uniform_bound_of_pentagon_packing h

example :
    (∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧ ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      ∀ P : List (Copy (cycleGraph 5) G), P.Pairwise (fun f g => ∀ i j, f i ≠ g j) →
        ((5 * P.length : ℕ) : ℝ) ≤ A * (n : ℝ)^(2-ε)) ↔
      (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) ≤ C * (n : ℝ)^(2-c)) :=
  pentagon_packing_power_iff_root

#print axioms Erdos159Research.pentagon_packing_card_le
#print axioms Erdos159Research.pentagon_remainder_le_three_halves
#print axioms Erdos159Research.exists_packing_covering_order
#print axioms Erdos159Research.uniform_bound_of_pentagon_packing
#print axioms Erdos159Research.pentagon_packing_power_iff_root
