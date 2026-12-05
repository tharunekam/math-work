import W18Defect
import Mathlib

/-! At order `k * (k - 1) + 2`, the zero-codegree leave is a perfect
matching. W18's regular commutation identity makes its partner map an
automorphism of the original graph. -/

namespace W68DefectOnePartner

open SimpleGraph W18Defect

variable {V : Type*} [Fintype V]

section Matching

variable (D : SimpleGraph V) [DecidableRel D.Adj] (one : D.IsRegularOfDegree 1)

/-- The unique neighbor of a vertex in a one-regular graph. -/
noncomputable def partner (v : V) : V :=
  Classical.choose (degree_eq_one_iff_existsUnique_adj.mp (one v))

theorem partner_spec (v : V) :
    D.Adj v (partner D one v) ∧ ∀ w, D.Adj v w → w = partner D one v :=
  Classical.choose_spec (degree_eq_one_iff_existsUnique_adj.mp (one v))

theorem adj_partner_iff (v w : V) : D.Adj v w ↔ w = partner D one v := by
  refine ⟨(partner_spec D one v).2 w, ?_⟩
  rintro rfl
  exact (partner_spec D one v).1

theorem partner_involutive : Function.Involutive (partner D one) := by
  intro v
  exact ((partner_spec D one (partner D one v)).2 v (partner_spec D one v).1.symm).symm

theorem partner_ne_self (v : V) : partner D one v ≠ v :=
  (D.ne_of_adj (partner_spec D one v).1).symm

theorem neighbors_singleton (v : V) : D.neighborFinset v = {partner D one v} := by
  classical
  ext w
  simpa only [D.mem_neighborFinset, Finset.mem_singleton] using adj_partner_iff D one v w

end Matching

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The one extra vertex in the two-step count contributes one leave neighbor. -/
theorem leave_degree_one {k : ℕ} (regular : G.IsRegularOfDegree k)
    (free : ¬ (cycleGraph 4).IsContained G) (order : Fintype.card V = k * (k - 1) + 2) :
    (defectGraph G).IsRegularOfDegree 1 := by
  intro v
  have budget := regular_defect_degree_of_c4free G free regular v
  have count : (Fintype.card V : ℤ) + k - 1 - k * k = 1 := by
    rw [order]
    cases k with
    | zero => norm_num
    | succ d =>
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
      ring
  exact_mod_cast (budget.trans count)

/-- Multiplication by the matching matrix on the left switches rows, and
on the right switches columns. Commutation therefore preserves adjacency. -/
theorem adj_iff_of_commuting_matching (D : SimpleGraph V) [DecidableRel D.Adj]
    (one : D.IsRegularOfDegree 1)
    (comm : G.adjMatrix ℤ * D.adjMatrix ℤ = D.adjMatrix ℤ * G.adjMatrix ℤ)
    (i j : V) : G.Adj (partner D one i) (partner D one j) ↔ G.Adj i j := by
  have entry := congrArg (fun M : Matrix V V ℤ => M (partner D one i) j) comm
  change (G.adjMatrix ℤ * D.adjMatrix ℤ) (partner D one i) j =
    (D.adjMatrix ℤ * G.adjMatrix ℤ) (partner D one i) j at entry
  rw [D.mul_adjMatrix_apply, D.adjMatrix_mul_apply, neighbors_singleton D one j,
    neighbors_singleton D one (partner D one i), Finset.sum_singleton, Finset.sum_singleton,
    partner_involutive D one i] at entry
  by_cases a : G.Adj (partner D one i) (partner D one j)
  · refine ⟨fun _ => ?_, fun _ => a⟩
    by_contra b
    simp [SimpleGraph.adjMatrix_apply, a, b] at entry
  · refine ⟨fun h => (a h).elim, ?_⟩
    intro b
    simp [SimpleGraph.adjMatrix_apply, a, b] at entry

/-- The unique zero-codegree partner is a fixed-point-free involutory graph
automorphism. This also specifies its action without choosing orbit representatives. -/
theorem exists_partner_automorphism {k : ℕ} (regular : G.IsRegularOfDegree k)
    (free : ¬ (cycleGraph 4).IsContained G) (order : Fintype.card V = k * (k - 1) + 2) :
    ∃ T : G ≃g G, Function.Involutive T ∧ (∀ v, T v ≠ v) ∧
      ∀ v w, (defectGraph G).Adj v w ↔ w = T v := by
  let D := defectGraph G
  have one : D.IsRegularOfDegree 1 := leave_degree_one G regular free order
  have comm := regular_commute G
    (fun _ _ h => W18Counting.card_commonNeighbors_le_one G free h) regular
  let p := partner D one
  have invol : Function.Involutive p := partner_involutive D one
  let T : G ≃g G := {
    toEquiv := { toFun := p, invFun := p, left_inv := invol, right_inv := invol }
    map_rel_iff' := by
      intro i j
      exact adj_iff_of_commuting_matching G D one comm i j }
  exact ⟨T, invol, partner_ne_self D one, adj_partner_iff D one⟩

#print axioms W68DefectOnePartner.leave_degree_one
#print axioms W68DefectOnePartner.exists_partner_automorphism

end W68DefectOnePartner
