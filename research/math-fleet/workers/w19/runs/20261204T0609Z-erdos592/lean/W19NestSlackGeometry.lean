import W19NestFirstLayouts
import W19NestFirstTrace

/-!
A distinct closing leaf after the inner word supplies an upper host height.
The first mask reads the initial leaf and every leaf strictly after the
seam; the second mask reads every leaf through the seam.
-/

namespace W19NestSlackGeometry

open W19ClockTraps W19EventModel W19GapTree W19NestFirstGeometry W19NestFirstMarks
  W19NestFirstLayouts W19NestFirstTrace

variable {m n K : ℕ}

def outer (m n : ℕ) : Fin (n+2) ↪o Fin (m+(n+1)+1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨if i.val=0 then 0 else m+i.val, by
    have hi := i.isLt
    split_ifs <;> omega⟩) (by
      intro i j h
      change i.val < j.val at h
      change (if i.val=0 then 0 else m+i.val) < (if j.val=0 then 0 else m+j.val)
      split_ifs <;> omega)

theorem outer_zero : outer m n 0 = leftLeaf (n+1) (0 : Fin (m+1)) := Fin.ext rfl

theorem outer_succ (i : Fin (n+1)) : outer m n i.succ = rightLeaf m i.succ := by
  apply Fin.ext
  change (if i.val+1 = 0 then 0 else m+(i.val+1)) = m+(i.val+1)
  simp

theorem outer_range (j : Fin (m+(n+1)+1)) :
    (∃ i, outer m n i = j) ↔ j.val = 0 ∨ m < j.val := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases (Or.inl rfl) (fun k => ?_) i
    rw [outer_succ]
    change _ ∨ m < m+(k.val+1)
    exact Or.inr (by omega)
  · rintro (hj|hj)
    · exact ⟨0, Fin.ext (by simpa only [outer_zero, leftLeaf_val, Fin.val_zero] using hj.symm)⟩
    · have h := j.isLt
      let k : Fin (n+1) := ⟨j.val-m-1, by omega⟩
      exact ⟨k.succ, by rw [outer_succ]; apply Fin.ext; change m+(j.val-m-1+1)=j.val; omega⟩

theorem outer_adjacent (g : Fin m → ℕ) (f : Fin (n+1) → ℕ) (h : wholeMax g ≤ f 0)
    (a : Fin (n+1)) :
    intervalMax (joinGaps g f) (outer m n a.castSucc) (outer m n a.succ) = f a := by
  refine Fin.cases ?_ (fun k => ?_) a
  · change intervalMax (joinGaps g f) (outer m n 0) (outer m n (0 : Fin (n+1)).succ) = _
    rw [outer_zero, outer_succ, intervalMax_cross]
    change max (wholeMax g) (intervalMax f (0 : Fin (n+1)).castSucc (0 : Fin (n+1)).succ) = f 0
    rw [adjacent_intervalMax, max_eq_right h]
  · rw [show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl, outer_succ, outer_succ]
    change intervalMax (joinGaps g f) (rightLeaf m k.succ.castSucc) (rightLeaf m k.succ.succ) = _
    exact right_adjacent g f k.succ

def slackEvent (o : Owner) (m n : ℕ) (g : Fin (m+(n+1)) → ℕ)
    (j : Fin (m+(n+1)+1)) : Event :=
  ⟨⟨o, decide (j.val=0 ∨ m < j.val), decide (j.val ≤ m)⟩, Fin.cases 0 g j⟩

def slackOwner (o : Owner) (w : List Event) (g : Fin m → ℕ) (f : Fin (n+1) → ℕ)
    (ht : ownerTrace o w = List.ofFn (slackEvent o m n (joinGaps g f)))
    (hg : ∀ a, 1 ≤ g a ∧ g a ≤ K) (hf : ∀ a, 1 ≤ f a ∧ f a ≤ K)
    (hhost : wholeMax g ≤ f 0) : OwnerCertificate K o w (n+1) m f g := by
  apply W19NestFirstIndexed.ofIndexed _ (joinGaps g f) ht rfl (fun _ => rfl)
    (bounds_join g f hg hf) (outer m n) (leftLeaf (n+1)) _ _ f g
    (outer_adjacent g f hhost) (left_adjacent g f)
  · intro j
    simp [outer_range, selected, slackEvent]
  · intro j
    simp [left_range, selected, slackEvent]

end W19NestSlackGeometry
