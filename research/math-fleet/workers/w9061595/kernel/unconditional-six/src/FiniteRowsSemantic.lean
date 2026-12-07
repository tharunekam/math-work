import KernelStep
namespace E19Enum.KernelStep

theorem at_checked_row (A B : Array State) (hint : Nat → Nat → Nat)
    (h : ((List.range A.size).all fun j => rowCheck B (A[j]?.getD []) (hint j)) = true)
    (j : Nat) (s : State) (row : A[j]? = some s) (i : Nat) (valid : allowed s i = true) :
    ∃ (p : List Nat) (t : Nat), permutationOK p = true ∧ B[t]? = some (orderedImage p (i::s)) := by
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp row
  have hb := List.all_eq_true.mp h j (List.mem_range.mpr lt)
  simp only [row,Option.getD_some] at hb
  have hv := valid
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact rowCheck_sound hb hv.1 valid

end E19Enum.KernelStep
