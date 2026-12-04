import Mathlib.Tactic
/-! Final signed residue computation for the unique Jacobian class modulo 24. The
certified number-field reductions, norm sign, and full candidate inclusion are
external arithmetic inputs. No claim of point uniqueness is made. -/
namespace JSP000550.OverlapClass
def rows37 : List (List Nat × Bool) := [([0, 2, 1, 1], false), ([2, 0, 1, 1], true), ([0, 2, 1, 1], false), ([2, 0, 1, 1], true)]
def rows829 : List (List Nat × Bool) := [([2, 0, 1, 2], false), ([2, 0, 1, 10], false), ([2, 0, 9, 2], false), ([2, 0, 9, 10], false), ([2, 8, 1, 2], false), ([2, 8, 1, 10], false), ([2, 8, 9, 2], false), ([2, 8, 9, 10], false), ([10, 0, 1, 2], false), ([10, 0, 1, 10], false), ([10, 0, 9, 2], false), ([10, 0, 9, 10], false), ([10, 8, 1, 2], false), ([10, 8, 1, 10], false), ([10, 8, 9, 2], false), ([10, 8, 9, 10], false), ([2, 0, 1, 6], true), ([2, 0, 1, 14], true), ([2, 0, 9, 6], true), ([2, 0, 9, 14], true), ([2, 8, 1, 6], true), ([2, 8, 1, 14], true), ([2, 8, 9, 6], true), ([2, 8, 9, 14], true), ([10, 0, 1, 6], true), ([10, 0, 1, 14], true), ([10, 0, 9, 6], true), ([10, 0, 9, 14], true), ([10, 8, 1, 6], true), ([10, 8, 1, 14], true), ([10, 8, 9, 6], true), ([10, 8, 9, 14], true)]

theorem cut37 : rows37.all (fun (v, ok) => !ok || v == [2,0,1,1]) = true := by decide
theorem cut829 : rows829.all (fun (v, ok) =>
    !ok || v.map (· % 8) == [2,0,1,6]) = true := by decide

theorem mixed_congruences (a b c d : ℤ)
    (h₈ : a % 8 = 2 ∧ b % 8 = 0 ∧ c % 8 = 1 ∧ d % 8 = 6)
    (h₃ : a % 3 = 2 ∧ b % 3 = 0 ∧ c % 3 = 1 ∧ d % 3 = 1) :
    a % 24 = 2 ∧ b % 24 = 0 ∧ c % 24 = 1 ∧ d % 24 = 22 := by
  rcases h₈ with ⟨ha,hb,hc,hd⟩
  rcases h₃ with ⟨ia,ib,ic,id⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem class_difference {A : Type*} [AddCommGroup A] (a b c d u v w z : ℤ)
    (P Q R S : A) (hm : a % 24 = u % 24 ∧ b % 24 = v % 24 ∧
      c % 24 = w % 24 ∧ d % 24 = z % 24) :
    ∃ T : A, a • P + b • Q + c • R + d • S -
      (u • P + v • Q + w • R + z • S) = (24 : ℤ) • T := by
  rcases hm with ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨((a-u)/24) • P + ((b-v)/24) • Q + ((c-w)/24) • R + ((d-z)/24) • S, ?_⟩
  have hA : 24 * ((a-u)/24) = a-u := by omega
  have hB : 24 * ((b-v)/24) = b-v := by omega
  have hC : 24 * ((c-w)/24) = c-w := by omega
  have hD : 24 * ((d-z)/24) = d-z := by omega
  simp only [smul_add, smul_smul, hA, hB, hC, hD, sub_smul]
  abel
#print axioms cut37
#print axioms cut829
#print axioms mixed_congruences
#print axioms class_difference
end JSP000550.OverlapClass
