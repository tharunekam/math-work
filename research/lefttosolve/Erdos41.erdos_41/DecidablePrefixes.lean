module

public import PrefixCompactness

/-!
# A computable test for a finite cubic-deadline obstruction

Every quantifier in the test ranges over explicit finite types. The specification
is the multiset condition of the original problem, including repeated entries.
-/

@[expose] public section

namespace Erdos41.PrefixSearch

/-- Test every pair of triples of indices. Permutations of a triple are allowed. -/
def tripleTest {n : ℕ} (v : Fin n → ℕ) : Bool :=
  decide (∀ a b c d e f : Fin n, v a + v b + v c = v d + v e + v f →
    ({v a, v b, v c} : Multiset ℕ) = {v d, v e, v f})

private theorem triple_mem {n : ℕ} (v : Fin n → ℕ) (a b c : Fin n) :
    ∀ x ∈ ({v a, v b, v c} : Multiset ℕ), x ∈ Set.range v := by
  intro x hx
  simp at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨a, rfl⟩
  · exact ⟨b, rfl⟩
  · exact ⟨c, rfl⟩

theorem tripleTest_spec {n : ℕ} (v : Fin n → ℕ) :
    tripleTest v = true ↔ NtupleCondition (Set.range v) 3 := by
  rw [tripleTest, decide_eq_true_eq]
  constructor
  · intro h I J hi hj hI hJ hs
    obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hI
    obtain ⟨d, e, f, rfl⟩ := Multiset.card_eq_three.mp hJ
    obtain ⟨i, rfl⟩ := hi a (by simp)
    obtain ⟨j, rfl⟩ := hi b (by simp)
    obtain ⟨k, rfl⟩ := hi c (by simp)
    obtain ⟨l, rfl⟩ := hj d (by simp)
    obtain ⟨m, rfl⟩ := hj e (by simp)
    obtain ⟨o, rfl⟩ := hj f (by simp)
    exact h i j k l m o (by simpa [add_assoc] using hs)
  · intro h a b c d e f hs
    apply h _ _ (triple_mem v a b c) (triple_mem v d e f) (by simp) (by simp)
    simpa [add_assoc] using hs

/-- Exhaust all bounded rows. This direct test specifies feasibility and favors
a transparent proof of correctness over the speed of the pruning algorithms. -/
def prefixExists (cap : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (∃ w : (i : Fin n) → Fin (cap i + 1),
    (∀ i j : Fin n, i < j → (w i).val < (w j).val) ∧
      tripleTest (fun i => (w i).val) = true)

theorem prefixExists_spec (cap : ℕ → ℕ) (n : ℕ) :
    prefixExists cap n = true ↔ Nonempty (Prefix cap n) := by
  rw [prefixExists, decide_eq_true_eq]
  constructor
  · rintro ⟨w, hm, ht⟩
    exact ⟨⟨w, fun _ _ h => hm _ _ h, (tripleTest_spec _).mp ht⟩⟩
  · rintro ⟨⟨w, hm, hB⟩⟩
    exact ⟨w, fun _ _ h => hm h, (tripleTest_spec _).mpr hB⟩

-- The row (0,1) is admissible, while 0+0+2 and 0+1+1 exclude (0,1,2).
example : prefixExists (fun _ => 1) 2 = true := by decide
example : prefixExists (fun i => i) 3 = false := by decide

end Erdos41.PrefixSearch
