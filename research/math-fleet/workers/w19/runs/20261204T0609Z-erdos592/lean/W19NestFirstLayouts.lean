import W19NestFirstIndexed
import W19NestFirstMarks

/-!
Two exact owner-local layouts at a shared seam. In the split layout the
second reader takes the left word and the first reader the right word.
The host layout additionally marks the very first leaf for the first
reader, so its first measured gap is the maximum of the left word.
-/

namespace W19NestFirstLayouts

open W19ClockTraps W19EventModel W19GapTree W19NestFirstGeometry W19NestFirstMarks

variable {m n K : ℕ}

def localEvent (o : Owner) (host : Bool) (m n : ℕ) (g : Fin (m+n) → ℕ)
    (j : Fin (m+n+1)) : Event :=
  ⟨⟨o, decide (m ≤ j.val ∨ host = true ∧ j.val = 0), decide (j.val ≤ m)⟩,
    Fin.cases 0 g j⟩

theorem bounds_join (g : Fin m → ℕ) (f : Fin n → ℕ)
    (hg : ∀ a, 1 ≤ g a ∧ g a ≤ K) (hf : ∀ a, 1 ≤ f a ∧ f a ≤ K) :
    ∀ a, 1 ≤ joinGaps g f a ∧ joinGaps g f a ≤ K := by
  intro a
  exact Fin.addCases (fun i => by simpa only [joinGaps, Fin.addCases_left] using hg i)
    (fun j => by simpa only [joinGaps, Fin.addCases_right] using hf j) a

def splitOwner (o : Owner) (w : List Event) (g : Fin m → ℕ) (f : Fin n → ℕ)
    (ht : ownerTrace o w = List.ofFn (localEvent o false m n (joinGaps g f)))
    (hg : ∀ a, 1 ≤ g a ∧ g a ≤ K) (hf : ∀ a, 1 ≤ f a ∧ f a ≤ K) :
    OwnerCertificate K o w n m f g := by
  apply W19NestFirstIndexed.ofIndexed _ (joinGaps g f) ht rfl (fun _ => rfl)
    (bounds_join g f hg hf) (rightLeaf m) (leftLeaf n) _ _ f g
    (right_adjacent g f) (left_adjacent g f)
  · intro j
    simp [right_range, selected, localEvent]
  · intro j
    simp [left_range, selected, localEvent]

def hostOwner (o : Owner) (w : List Event) (g : Fin (m+1) → ℕ) (x : Fin (n+1) → ℕ)
    (ht : ownerTrace o w =
      List.ofFn (localEvent o true (m+1) n (joinGaps g (fun a => x a.succ))))
    (hg : ∀ a, 1 ≤ g a ∧ g a ≤ K) (hx : ∀ a, 1 ≤ x a ∧ x a ≤ K)
    (hhost : x 0 = wholeMax g) :
    OwnerCertificate K o w (n+1) (m+1) x g := by
  let f : Fin n → ℕ := fun a => x a.succ
  apply W19NestFirstIndexed.ofIndexed _ (joinGaps g f) ht rfl (fun _ => rfl)
    (bounds_join g f hg (fun a => hx a.succ)) (hostLeaf m n) (leftLeaf n) _ _ x g _
    (left_adjacent g f)
  · intro j
    simp [host_range, selected, localEvent, or_comm]
  · intro j
    simp [left_range, selected, localEvent]
  · intro a
    rw [host_adjacent]
    exact Fin.cases hhost.symm (fun _ => rfl) a

end W19NestFirstLayouts
