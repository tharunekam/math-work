import PV

namespace W40PackedValidate

theorem joined (n m i : Nat) (left : range n i = true) (right : range m (i+n) = true) :
    range (n+m) i = true := by
  induction n generalizing i with
  | zero => simpa using right
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp left
    rw [Nat.succ_add]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨h.1, ih (i+1) h.2 ?_⟩
    have hi : (i+1)+n = i+(n+1) := by omega
    simpa only [hi] using right

theorem halves {n i : Nat} (lo : range (n/2) i = true)
    (hi : range (n-n/2) (i+n/2) = true) : range n i = true := by
  have ht : n/2 + (n-n/2) = n := by omega
  simpa only [ht] using joined (n/2) (n-n/2) i lo hi

theorem splitTest : range 32 14475 = true := by
  apply halves
  all_goals decide +kernel
end W40PackedValidate
#print axioms W40PackedValidate.splitTest
