import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FleetHelpers.Codegree

variable {V : Type*} [DecidableEq V]

/-- Four distinct vertices supporting all four triples form a registered complete hypergraph. -/
theorem complete_of_four_triples {H : Finset (Finset V)} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (abc : ({a, b, c} : Finset V) ∈ H) (abd : ({a, b, d} : Finset V) ∈ H)
    (acd : ({a, c, d} : Finset V) ∈ H) (bcd : ({b, c, d} : Finset V) ∈ H) :
    H.ContainsCompleteHypergraph 3 4 := by
  classical
  have four : ({a, b, c, d} : Finset V).card = 4 := by
    simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  refine ⟨{a, b, c, d}, four, ?_⟩
  intro E hE
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hE
  have hfilter : E = ({a, b, c, d} : Finset V).filter (fun x => x ∈ E) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_filter.mpr ⟨hsub hx, hx⟩
    · intro hx
      exact (Finset.mem_filter.mp hx).2
  by_cases ha : a ∈ E <;> by_cases hb : b ∈ E <;>
    by_cases hc : c ∈ E <;> by_cases hd : d ∈ E
  all_goals
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hc, hd] at hfilter
    rw [hfilter] at hcard ⊢
    first
    | assumption
    | simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd] at hcard


/-- The contribution of vertex x to the codegree of the pair {a,b}. -/
def pairHit (H : Finset (Finset V)) (a b x : V) : ℕ :=
  if x ≠ a ∧ x ≠ b ∧ ({a, b, x} : Finset V) ∈ H then 1 else 0

@[simp] theorem pairHit_first (H : Finset (Finset V)) (a b : V) :
    pairHit H a b a = 0 := by simp [pairHit]

@[simp] theorem pairHit_second (H : Finset (Finset V)) (a b : V) :
    pairHit H a b b = 0 := by simp [pairHit]

theorem pairHit_le_one (H : Finset (Finset V)) (a b x : V) : pairHit H a b x ≤ 1 := by
  unfold pairHit
  split <;> decide

/-- The number of third vertices completing {a,b} to an edge. -/
def pairCodegree [Fintype V] (H : Finset (Finset V)) (a b : V) : ℕ :=
  ∑ x : V, pairHit H a b x

/-- Count the three pair links of an edge. An outside vertex contributes at most
two because all three completions would form a tetrahedron. Each of the three
edge vertices contributes at most one. -/
theorem edge_codegree_sum_add_three_le [Fintype V] (H : Finset (Finset V))
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (abc : ({a, b, c} : Finset V) ∈ H) :
    pairCodegree H a b + pairCodegree H a c + pairCodegree H b c + 3 ≤
      2 * Fintype.card V := by
  classical
  let weight (x : V) : ℕ :=
    pairHit H a b x + pairHit H a c x + pairHit H b c x +
      (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0)
  have point (x : V) : weight x ≤ 2 := by
    by_cases xa : x = a
    · subst x
      have bound := pairHit_le_one H b c a
      simp [weight, hab, hac]
      omega
    by_cases xb : x = b
    · subst x
      have bound := pairHit_le_one H a c b
      simp [weight, Ne.symm hab, hbc]
      omega
    by_cases xc : x = c
    · subst x
      have bound := pairHit_le_one H a b c
      simp [weight, Ne.symm hac, Ne.symm hbc]
      omega
    have not_all : ¬ (({a, b, x} : Finset V) ∈ H ∧
        ({a, c, x} : Finset V) ∈ H ∧ ({b, c, x} : Finset V) ∈ H) := by
      rintro ⟨abx, acx, bcx⟩
      exact hfree (complete_of_four_triples hab hac (Ne.symm xa) hbc (Ne.symm xb)
        (Ne.symm xc) abc abx acx bcx)
    by_cases abx : ({a, b, x} : Finset V) ∈ H <;>
      by_cases acx : ({a, c, x} : Finset V) ∈ H <;>
      by_cases bcx : ({b, c, x} : Finset V) ∈ H <;>
      simp_all [weight, pairHit]
  calc
    pairCodegree H a b + pairCodegree H a c + pairCodegree H b c + 3 =
        ∑ x : V, weight x := by
          simp [weight, pairCodegree, Finset.sum_add_distrib]
    _ ≤ ∑ _x : V, (2 : ℕ) := Finset.sum_le_sum (fun x _ => point x)
    _ = 2 * Fintype.card V := by simp [Nat.mul_comm]

/-- Registered-label specialization without truncated subtraction on the right. -/
theorem edge_codegree_sum_fin {n : ℕ} (H : Finset (Finset (Fin n)))
    (hfree : ¬ H.ContainsCompleteHypergraph 3 4) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (abc : ({a, b, c} : Finset (Fin n)) ∈ H) :
    pairCodegree H a b + pairCodegree H a c + pairCodegree H b c ≤ 2 * n - 3 := by
  have bound := edge_codegree_sum_add_three_le H hfree hab hac hbc abc
  simp only [Fintype.card_fin] at bound
  omega

end FleetHelpers.Codegree
