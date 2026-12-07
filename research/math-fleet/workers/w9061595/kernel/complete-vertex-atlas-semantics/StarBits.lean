import StarBase
namespace E19Star

private theorem half_disjoint (w z : Nat) (zero : w &&& z = 0) : w/2 &&& (z/2) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit,← Nat.testBit_succ w i,← Nat.testBit_succ z i,
    ← Nat.testBit_and,zero,Nat.zero_testBit]

private theorem one_of_odd {w : Nat} (h : w &&& (w-1) = 0) (odd : w%2=1) : w = 1 := by
  have q := half_disjoint _ _ h
  have eq : (w-1)/2 = w/2 := by omega
  rw [eq,Nat.and_self] at q
  omega

theorem atMostOne_unique {w i j : Nat} (h : atMostOne w = true)
    (a : w.testBit i = true) (b : w.testBit j = true) : i = j := by
  have zero : w &&& (w-1) = 0 := eq_of_beq h
  clear h
  induction i generalizing w j with
  | zero =>
    have eq := one_of_odd zero (Nat.mod_two_eq_one_iff_testBit_zero.mpr a)
    subst w
    cases j with
    | zero => rfl
    | succ j => simp [Nat.testBit_succ] at b
  | succ i ih =>
    rw [Nat.testBit_succ] at a
    have even : w % 2 = 0 := by
      by_cases odd : w % 2 = 1
      · have eq := one_of_odd zero odd
        simp [eq] at a
      · omega
    cases j with
    | zero =>
      have odd := Nat.mod_two_eq_one_iff_testBit_zero.mpr b
      omega
    | succ j =>
      rw [Nat.testBit_succ] at b
      have half := half_disjoint _ _ zero
      have eq : (w-1)/2 = w/2 - 1 := by omega
      rw [eq] at half
      exact congrArg Nat.succ (ih a b half)

def starId (i : Nat) : Nat := E19Enum.sortedId (edge i).1 (edge i).2 10

private theorem verifiedEdges : (List.range 45).all (fun i =>
    decide ((edge i).1 < 10 ∧ (edge i).2 < 10 ∧ starId i < 165)) = true := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem edge_bounds {i : Nat} (h : i < 45) :
    (edge i).1 < 10 ∧ (edge i).2 < 10 ∧ starId i < 165 :=
  of_decide_eq_true (List.all_eq_true.mp verifiedEdges i (List.mem_range.mpr h))

end E19Star
