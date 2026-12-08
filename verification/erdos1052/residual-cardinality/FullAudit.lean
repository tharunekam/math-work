import Mathlib
set_option warningAsError true

/-! Finiteness of strict increases among Euler products with a bounded number of factors. -/
namespace ResidualEulerFiniteness

open scoped BigOperators

private theorem factor_antitone {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    ((q : ℚ)+1)/q ≤ ((p : ℚ)+1)/p := by
  have h₁ : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have h₂ : (p : ℚ) ≤ q := Nat.cast_le.mpr hpq
  apply (div_le_div_iff₀ (h₁.trans_le h₂) h₁).mpr
  nlinarith

private theorem compare_products {k : ℕ} (u v : Fin k → ℚ)
    (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    (∏ i, u i) ≤ ∏ i, v i := by
  classical
  have bounds (s : Finset (Fin k)) :
      0 ≤ s.prod u ∧ s.prod u ≤ s.prod v := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact ⟨mul_nonneg (hu i) ih.1,
        mul_le_mul (huv i) ih.2 ih.1 ((hu i).trans (huv i))⟩
  exact (bounds Finset.univ).2

/-- For a fixed tuple length, only finitely many values of a strictly
increasing sequence are products of these factors over positive integers. -/
theorem finite_tuple_products (k : ℕ) (f : ℕ → ℚ) (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      f a = ∏ i, (((v i : ℕ) : ℚ)+1)/(v i : ℚ)}.Finite := by
  classical
  let T := {a : ℕ | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
    f a = ∏ i, (((v i : ℕ) : ℚ)+1)/(v i : ℚ)}
  change T.Finite
  by_contra hinf
  have hT : T.Infinite := hinf
  let s : ℕ ↪ T := hT.natEmbedding T
  have repr (j : ℕ) : ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      f (s j).val = ∏ i, (((v i : ℕ) : ℚ)+1)/(v i : ℚ) := (s j).property
  choose v hv heq using repr
  obtain ⟨m, n, hmn, hpair⟩ := wellQuasiOrdered_le
    (fun j : ℕ => ((s j).val, v j))
  have ha : (s m).val ≤ (s n).val := hpair.1
  have hne : (s m).val ≠ (s n).val := fun h => hmn.ne (s.injective (Subtype.ext h))
  have hlt := hf (lt_of_le_of_ne ha hne)
  have hprod : f (s n).val ≤ f (s m).val := by
    rw [heq n, heq m]
    apply compare_products
    · intro i
      positivity
    · intro i
      exact factor_antitone (hv m i) (hpair.2 i)
  exact (not_lt_of_ge hprod) hlt

/-- The bounded-cardinality conclusion applies to every finite set of positive
integers. In particular, it applies to finite sets of primes. -/
theorem finite_bounded_products (M : ℕ) (f : ℕ → ℚ) (hf : StrictMono f) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ M ∧ (∀ p ∈ S, 0 < p) ∧
      f a = ∏ p ∈ S, (((p : ℚ)+1)/(p : ℚ))}.Finite := by
  classical
  let T (k : Fin (M+1)) := {a : ℕ | ∃ v : Fin k.val → ℕ, (∀ i, 0 < v i) ∧
    f a = ∏ i, (((v i : ℕ) : ℚ)+1)/(v i : ℚ)}
  have hT : (⋃ k : Fin (M+1), T k).Finite :=
    Set.finite_iUnion (fun k => finite_tuple_products k.val f hf)
  apply hT.subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let k : Fin (M+1) := ⟨S.card, by omega⟩
  let e : Fin k.val ≃ S := S.equivFin.symm
  apply Set.mem_iUnion.mpr
  refine ⟨k, fun i => (e i).val, fun i => hpos _ (e i).property, ?_⟩
  calc
    f a = ∏ p ∈ S, (((p : ℚ)+1)/(p : ℚ)) := heq
    _ = ∏ p : S, (((p.val : ℚ)+1)/(p.val : ℚ)) :=
      Finset.prod_subtype S (fun _ => Iff.rfl) (fun p : ℕ => ((p : ℚ)+1)/p)
    _ = _ := (e.prod_comp (fun p : S => ((p.val : ℚ)+1)/p.val)).symm

end ResidualEulerFiniteness


namespace ResidualCardinality

/-- The variable part of the stripped Euler product is strictly increasing. -/
theorem binaryWeight_strictMono (c : ℚ) (hc : 0 < c) :
    StrictMono (fun a : ℕ => c * ((2 : ℚ)^a / ((2 : ℚ)^a + 1))) := by
  intro a b hab
  apply mul_lt_mul_of_pos_left _ hc
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hpow : (2 : ℚ)^a < (2 : ℚ)^b := pow_lt_pow_right₀ (by norm_num) hab
  linarith only [hpow]

/-- Dividing the registered balance gives the weight, with the natural subtraction justified. -/
theorem weight_of_residual_balance (a k₀ q j : ℕ) (S : Finset ℕ)
    (hk : 1 ≤ k₀) (ha : k₀ ≤ a + 1) (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (2^a + 1) * (∏ p ∈ S, (1 + p)) =
        2^(a+1-k₀) * q^j * ∏ p ∈ S, p) :
    (∏ p ∈ S, (1 + (p : ℚ)) / (p : ℚ)) =
      ((q : ℚ)^j / (2 : ℚ)^(k₀ - 1)) * ((2 : ℚ)^a / ((2 : ℚ)^a + 1)) := by
  have hden : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
    apply ne_of_gt
    exact Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hr : ((2 : ℚ)^a + 1) * (∏ p ∈ S, (1 + (p : ℚ))) =
      (2 : ℚ)^(a+1-k₀) * (q : ℚ)^j * ∏ p ∈ S, (p : ℚ) := by
    have hh := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at hh
    exact hh
  have hexp : (a+1-k₀) + (k₀-1) = a := by omega
  have hpow : (2 : ℚ)^(a+1-k₀) * 2^(k₀-1) = 2^a := by rw [← pow_add, hexp]
  rw [Finset.prod_div_distrib]
  field_simp
  linear_combination (2 : ℚ)^(k₀-1) * hr + ((q : ℚ)^j * ∏ p ∈ S, (p : ℚ)) * hpow

end ResidualCardinality


namespace ResidualCardinality

/-- This is the exact natural-number equation in both stripped R4 branches.
The finiteness holds for arbitrary positive residual integers. -/
theorem finite_of_card_bound (q j k₀ M : ℕ) (hq : 0 < q) (hk : 1 ≤ k₀) :
    {a : ℕ | k₀ ≤ a + 1 ∧ ∃ S : Finset ℕ, S.card ≤ M ∧ (∀ p ∈ S, 0 < p) ∧
      (2^a + 1) * (∏ p ∈ S, (1 + p)) =
        2^(a+1-k₀) * q^j * ∏ p ∈ S, p}.Finite := by
  let c : ℚ := (q : ℚ)^j / (2 : ℚ)^(k₀ - 1)
  have hc : 0 < c := by dsimp [c]; positivity
  apply (ResidualEulerFiniteness.finite_bounded_products M _ (binaryWeight_strictMono c hc)).subset
  rintro a ⟨ha, S, hcard, hpos, heq⟩
  refine ⟨S, hcard, hpos, ?_⟩
  simpa only [c, add_comm (1 : ℚ)] using
    (weight_of_residual_balance a k₀ q j S hk ha hpos heq).symm

/-- In an infinite family, arbitrarily large exponents force every valid witness
at that exponent to contain more than any prescribed number of residual factors. -/
theorem infinite_forces_large_witnesses (A : Set ℕ) (R : ℕ → Finset ℕ → Prop)
    (hA : A.Infinite) (hfin : ∀ M : ℕ, {a : ℕ | ∃ S, R a S ∧ S.card ≤ M}.Finite)
    (M B : ℕ) : ∃ a ∈ A, B < a ∧ ∀ S, R a S → M < S.card := by
  have hs : ∃ a ∈ A, a ∉ ({a : ℕ | ∃ S, R a S ∧ S.card ≤ M} ∪ Set.Iic B) := by
    by_contra! hin
    exact hA (((hfin M).union (Set.finite_Iic B)).subset hin)
  obtain ⟨a, ha, hout⟩ := hs
  refine ⟨a, ha, ?_, ?_⟩
  · exact lt_of_not_ge (fun h => hout (Or.inr h))
  · intro S hS
    exact lt_of_not_ge (fun h => hout (Or.inl ⟨S, hS, h⟩))

end ResidualCardinality
#print axioms ResidualEulerFiniteness.finite_tuple_products
#print axioms ResidualEulerFiniteness.finite_bounded_products
#print axioms ResidualCardinality.binaryWeight_strictMono
#print axioms ResidualCardinality.weight_of_residual_balance
#print axioms ResidualCardinality.finite_of_card_bound
#print axioms ResidualCardinality.infinite_forces_large_witnesses
