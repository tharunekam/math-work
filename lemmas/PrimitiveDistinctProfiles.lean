import lemmas.PrimitiveEveryDepth
import lemmas.PrimitiveEveryLeast
import lemmas.PrimitiveSelectorIdentity

namespace PrimitiveSelector

theorem FailedSelectorAt.selected_exponent {k n x y b : Nat} (h : FailedSelectorAt k n x y)
    (hk : 0 < k) (range : b < selectorPeriod k) : 9^b % 25^k = n % 25^k ↔ b=0 :=
  selectorExponentZero hk (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h.2.1)
    h.2.2.2.1 range

theorem LeastSecondAt.selected_exponent {k D n x y b : Nat} (h : LeastSecondAt k D n x y)
    (hk : 0 < k) (range : b < selectorPeriod k) : 9^b % 25^k = n % 25^k ↔ b=0 :=
  selectorExponentZero hk (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h.2.1)
    h.2.2.2.1 range

theorem least_exponent_unique {k l D F n x y u v : Nat}
    (a : LeastSecondAt k D n x y) (b : LeastSecondAt l F n u v) : D=F := by
  apply Nat.le_antisymm
  · exact a.2.2.2.2.2 0 F u v b.2.2.2.2.1
  · exact b.2.2.2.2.2 0 D x y a.2.2.2.2.1

private theorem common_threshold (B : Nat) :
    ∃ K, ∀ k, K≤k → ∀ d, d≤B → ∃ n x y, LeastSecondAt k d n x y := by
  induction B with
  | zero =>
    obtain ⟨K,h⟩ := every_least_second_exponent 0
    refine ⟨K,fun k hk d hd => ?_⟩
    have eq : d=0 := by omega
    subst d
    exact h k hk
  | succ B ih =>
    obtain ⟨K,h⟩ := ih
    obtain ⟨J,f⟩ := every_least_second_exponent (B+1)
    refine ⟨K+J,fun k hk d hd => ?_⟩
    by_cases prev : d≤B
    · exact h k (by omega) d prev
    · have eq : d=B+1 := by omega
      subst d
      exact f k (by omega)

/-- For any bound B, every sufficiently high maximal depth contains at
least B+2 distinct represented inputs. One fails for every choice on the
selected branch. On the others the exact minima are 0,1,...,B. -/
theorem distinct_profiles_at_every_large_depth (B : Nat) :
    ∃ K, ∀ k, K≤k → ∃ bad x y, FailedSelectorAt k bad x y ∧
      ∃ f : Fin (B+1) → Nat,
        (∀ i, ∃ u v, LeastSecondAt k i.val (f i) u v) ∧
        (∀ i, f i ≠ bad) ∧ (∀ i j, f i=f j → i=j) := by
  obtain ⟨K,uniform⟩ := common_threshold B
  refine ⟨K+1,fun k hk => ?_⟩
  obtain ⟨bad,x,y,fail⟩ := represented_failure_every_depth k (by omega)
  have h (i : Fin (B+1)) := uniform k (by omega) i.val (by omega)
  let f (i : Fin (B+1)) := (h i).choose
  have spec (i : Fin (B+1)) : ∃ u v, LeastSecondAt k i.val (f i) u v := (h i).choose_spec
  refine ⟨bad,x,y,fail,f,spec,?_,?_⟩
  · intro i same
    obtain ⟨u,v,good⟩ := spec i
    exact fail.2.2.2.2.2 0 i.val u v (same ▸ good.2.2.2.2.1)
  · intro i j same
    obtain ⟨u,v,a⟩ := spec i
    obtain ⟨s,t,b⟩ := spec j
    exact Fin.ext (least_exponent_unique (same ▸ a) b)

#print axioms distinct_profiles_at_every_large_depth
#print axioms FailedSelectorAt.selected_exponent
#print axioms LeastSecondAt.selected_exponent
end PrimitiveSelector
