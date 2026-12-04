import Std.Sat.CNF

namespace W40CoreSelection

def keep (p : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
    if p i then x :: keep p (i+1) xs else keep p (i+1) xs

theorem mem_of_mem_keep (p : Nat → Bool) {a : α} (i : Nat) (xs : List α)
    (h : a ∈ keep p i xs) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp [keep] at h
  | cons x xs ih =>
    simp only [keep] at h
    split at h
    · rcases List.mem_cons.mp h with he | hrest
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons.mpr (.inr (ih _ hrest))
    · exact List.mem_cons.mpr (.inr (ih _ h))

def select (p : Nat → Bool) (f : Std.Sat.CNF α) : Std.Sat.CNF α :=
  ⟨(keep p 0 f.clauses.toList).toArray⟩

theorem sat_select {f : Std.Sat.CNF α} {v : α → Bool} (p : Nat → Bool)
    (h : Std.Sat.CNF.Sat v f) : Std.Sat.CNF.Sat v (select p f) := by
  have hall : f.clauses.all (Std.Sat.CNF.Clause.eval v) = true := h
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hc
  have hk : c ∈ keep p 0 f.clauses.toList := by simpa [select] using hc
  exact Array.all_eq_true_iff_forall_mem.mp hall c (Array.mem_toList_iff.mp (mem_of_mem_keep p 0 _ hk))

def bitMember (blocks : Array Nat) (i : Nat) : Bool :=
  (blocks[i/256]?.getD 0).testBit (i%256)

end W40CoreSelection

#print axioms W40CoreSelection.sat_select
