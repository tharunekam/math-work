import FormalConjectures.ErdosProblems.«161»
import Mathlib.Data.Finset.Max

/-! A product bound for the split recursion of ascending and descending
first-difference tables. This is an abstract combinatorial step. Its application
to binary strings takes the score to be the maximum homogeneous size minus one.
For the broader ordered two-column model see Yi Yu, DOI 10.5281/zenodo.24764944. -/

namespace Erdos161Delta

open Finset

/-- The lower coordinates eligible for one side of a split at the largest coordinate. -/
def eligible (table : ℕ → ℕ → Bool) (A : Finset ℕ) (j : ℕ) (b : Bool) : Finset ℕ :=
  (A.erase j).filter (fun i => table i j = b)

private theorem partition_card (table : ℕ → ℕ → Bool) (A : Finset ℕ) (j : ℕ) :
    (eligible table A j false).card + (eligible table A j true).card = (A.erase j).card := by
  have h : eligible table A j true = (A.erase j).filter (fun i => ¬table i j = false) := by
    ext i
    cases hi : table i j <;> simp [eligible, hi]
  rw [h]
  exact card_filter_add_card_filter_not ..

/-- For any two tables, monotonicity of the scores and the split lower bound
force their product to dominate the number of available coordinates. -/
theorem score_product (up down : ℕ → ℕ → Bool) (p : Bool → Finset ℕ → ℕ)
    (mono : ∀ b : Bool, ∀ {A B : Finset ℕ}, A ⊆ B → p b A ≤ p b B)
    (split : ∀ (A : Finset ℕ) (ne : A.Nonempty) (b : Bool),
      1 + p b (eligible up A (A.max' ne) b) + p b (eligible down A (A.max' ne) b) ≤ p b A)
    (A : Finset ℕ) : A.card ≤ p false A * p true A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · simp
    let j := A.max' ne
    have hj : j ∈ A := A.max'_mem ne
    have bound (table : ℕ → ℕ → Bool) (b : Bool) :
        (eligible table A j b).card ≤ p b (eligible table A j b) * p (!b) A := by
      let S := eligible table A j b
      have hs : S ⊆ A.erase j := filter_subset ..
      have hi := ih S (lt_of_le_of_lt hs (erase_ssubset hj))
      have hb : S.card ≤ p b S * p (!b) S := by
        cases b with
        | false => exact hi
        | true => exact hi.trans_eq (Nat.mul_comm ..)
      exact hb.trans (Nat.mul_le_mul_left _ (mono (!b) (hs.trans (erase_subset ..))))
    have charge (b : Bool) :
        (eligible up A j b).card + (eligible down A j b).card + p (!b) A ≤
          p b A * p (!b) A := by
      have hs := split A ne b
      calc
        _ ≤ p b (eligible up A j b) * p (!b) A +
            p b (eligible down A j b) * p (!b) A + p (!b) A :=
          Nat.add_le_add_right (Nat.add_le_add (bound up b) (bound down b)) _
        _ = (1 + p b (eligible up A j b) + p b (eligible down A j b)) * p (!b) A := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hs
    have cr : (eligible up A j false).card + (eligible down A j false).card + p true A ≤
        p false A * p true A := charge false
    have cb : (eligible up A j true).card + (eligible down A j true).card + p false A ≤
        p true A * p false A := charge true
    rw [Nat.mul_comm (p true A) (p false A)] at cb
    have hUp := partition_card up A j
    have hDown := partition_card down A j
    have he := card_erase_of_mem hj
    have posR := split A ne false
    have posB := split A ne true
    omega

end Erdos161Delta

#print axioms Erdos161Delta.score_product
