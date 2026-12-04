import W19NestFirstGeometry

/-!
The mask positions of a first-host nesting construction. Two arbitrary
physical gap words meet at a single leaf. One view can read the complete
prefix, or the complete suffix, or the initial leaf followed by all suffix
leaves. The last option measures the entire prefix as one marked gap.
-/

namespace W19NestFirstMarks

open W19GapTree W19NestFirstGeometry

variable {m n : ℕ}

theorem left_range (j : Fin (m+n+1)) :
    (∃ i : Fin (m+1), leftLeaf n i = j) ↔ j.val ≤ m := by
  constructor
  · rintro ⟨i,rfl⟩
    exact Nat.le_of_lt_succ i.isLt
  · intro h
    exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩

theorem right_range (j : Fin (m+n+1)) :
    (∃ i : Fin (n+1), rightLeaf m i = j) ↔ m ≤ j.val := by
  constructor
  · rintro ⟨i,rfl⟩
    simp
  · intro h
    have hj := j.isLt
    exact ⟨⟨j.val-m, by omega⟩, Fin.ext (by change m + (j.val-m) = j.val; omega)⟩

def hostLeaf (m n : ℕ) : Fin (n+2) ↪o Fin ((m+1)+n+1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨if i.val = 0 then 0 else m + i.val, by
    have hi := i.isLt
    split_ifs <;> omega⟩) (by
      intro i j hij
      change i.val < j.val at hij
      change (if i.val = 0 then 0 else m+i.val) < (if j.val = 0 then 0 else m+j.val)
      split_ifs <;> omega)

theorem host_zero : hostLeaf m n 0 = leftLeaf n (0 : Fin ((m+1)+1)) := by
  apply Fin.ext
  rfl

theorem host_succ (i : Fin (n+1)) : hostLeaf m n i.succ = rightLeaf (m+1) i := by
  apply Fin.ext
  change (if i.val+1 = 0 then 0 else m+(i.val+1)) = (m+1)+i.val
  simp only [Nat.add_one_ne_zero, if_false]
  omega

theorem host_range (j : Fin ((m+1)+n+1)) :
    (∃ i : Fin (n+2), hostLeaf m n i = j) ↔ j.val = 0 ∨ m+1 ≤ j.val := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun k => ?_) i
    · exact Or.inl rfl
    · rw [host_succ]
      exact Or.inr (Nat.le_add_right _ _)
  · rintro (hj|hj)
    · exact ⟨0, Fin.ext (by simpa only [host_zero, leftLeaf_val, Fin.val_zero] using hj.symm)⟩
    · obtain ⟨k,hk⟩ := (right_range j).mpr hj
      exact ⟨k.succ, (host_succ k).trans hk⟩

theorem host_adjacent (g : Fin (m+1) → ℕ) (f : Fin n → ℕ) (i : Fin (n+1)) :
    intervalMax (joinGaps g f) (hostLeaf m n i.castSucc) (hostLeaf m n i.succ) =
      Fin.cases (wholeMax g) f i := by
  refine Fin.cases ?_ (fun k => ?_) i
  · change intervalMax (joinGaps g f) (hostLeaf m n 0) (hostLeaf m n (0 : Fin (n+1)).succ) = _
    rw [host_zero, host_succ]
    exact first_host g f
  · rw [show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl, host_succ, host_succ]
    exact right_adjacent g f k

end W19NestFirstMarks
