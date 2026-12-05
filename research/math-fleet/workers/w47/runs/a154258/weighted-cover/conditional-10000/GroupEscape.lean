module

public import RankLift
public import Mathlib.Algebra.Field.ZMod

public section

namespace A154258.Lifting

/-- A two-coordinate simultaneous lift with a different residue field and
separate marginal fiber caps for every prime. The cardinal budget is the
integer (denominator-cleared) version of the sum of minimum slice densities. -/
theorem group_escape {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (Q : Finset ℕ)
    (u : ∀ p : ℕ, ι → ZMod p) (v : ∀ p : ℕ, κ → ZMod p)
    (bad : ∀ p : ℕ, ZMod p) (a b : ℕ → ℕ)
    (ha : ∀ p ∈ Q, ∀ z : ZMod p, (S.filter (fun i => u p i = z)).card ≤ a p)
    (hb : ∀ p ∈ Q, ∀ z : ZMod p, (T.filter (fun j => v p j = z)).card ≤ b p)
    (hbudget : ∑ p ∈ Q, min (a p * T.card) (b p * S.card) < S.card * T.card) :
    ∃ i ∈ S, ∃ j ∈ T, ∀ p ∈ Q, u p i + v p j ≠ bad p := by
  classical
  let A (p : ℕ) := (S.product T).filter (fun z => u p z.1 + v p z.2 = bad p)
  have hsum : (∑ p ∈ Q, (A p).card) < (S.product T).card := calc
    _ ≤ ∑ p ∈ Q, min (a p * T.card) (b p * S.card) := by
      apply Finset.sum_le_sum
      intro p hp
      exact pair_fiber_card_le_min_slices S T (u p) (v p) (bad p) (a p) (b p) (ha p hp) (hb p hp)
    _ < _ := lt_of_lt_of_eq hbudget (Finset.card_product S T).symm
  obtain ⟨z,hz,hgood⟩ := simultaneous_escape (S.product T) Q A hsum
  have hm := Finset.mem_product.mp hz
  exact ⟨z.1,hm.1,z.2,hm.2,fun p hp he => hgood p hp (Finset.mem_filter.mpr ⟨hz,he⟩)⟩

/-- All previously satisfied conditions can be retained throughout the
candidate product, while restoring an entire group of new prime tests. -/
theorem group_escape_preserving {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (Q : Finset ℕ)
    (Good : ι → κ → Prop)
    (u : ∀ p : ℕ, ι → ZMod p) (v : ∀ p : ℕ, κ → ZMod p)
    (bad : ∀ p : ℕ, ZMod p) (a b : ℕ → ℕ)
    (hgood : ∀ i ∈ S, ∀ j ∈ T, Good i j)
    (ha : ∀ p ∈ Q, ∀ z : ZMod p, (S.filter (fun i => u p i = z)).card ≤ a p)
    (hb : ∀ p ∈ Q, ∀ z : ZMod p, (T.filter (fun j => v p j = z)).card ≤ b p)
    (hbudget : ∑ p ∈ Q, min (a p * T.card) (b p * S.card) < S.card * T.card) :
    ∃ i ∈ S, ∃ j ∈ T, Good i j ∧ ∀ p ∈ Q, u p i + v p j ≠ bad p := by
  obtain ⟨i,hi,j,hj,h⟩ := group_escape S T Q u v bad a b ha hb hbudget
  exact ⟨i,hi,j,hj,hgood i hi j hj,h⟩

end A154258.Lifting

#print axioms A154258.Lifting.group_escape
#print axioms A154258.Lifting.group_escape_preserving
