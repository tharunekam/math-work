import Std

namespace PentominoExactCover

/-- Each cell has finitely many ways to cover it. The pivot may choose
any cell. An invalid pivot can never certify a refutation. -/
structure Instance where
  cells : List Nat
  ways : Nat → List Nat
  clash : Nat → Nat → Bool
  pivot : List Nat → Nat

def available (i : Instance) (path : List Nat) (p : Nat) : List Nat :=
  (i.ways p).filter fun q => path.all fun t => !(i.clash q t)

def refuted (i : Instance) : Nat → List Nat → Bool
  | 0, _ => false
  | depth + 1, path =>
    let p := i.pivot path
    if p ∈ i.cells then (available i path p).all fun q => refuted i depth (q :: path)
    else false

/-- Soundness of rejecting a branch of a finite corner search. Neither
the pivot order nor the chosen recursion bound is assumed complete. -/
theorem refuted_sound (i : Instance) (selected : Nat → Prop)
    (cover : ∀ p ∈ i.cells, ∃ q ∈ i.ways p, selected q)
    (disjoint : ∀ q t, selected q → selected t → i.clash q t = false) :
    ∀ depth path, (∀ t ∈ path, selected t) → refuted i depth path = true → False := by
  intro depth
  induction depth with
  | zero =>
    intro path consistent h
    cases h
  | succ depth ih =>
    intro path consistent h
    change (if i.pivot path ∈ i.cells then
      (available i path (i.pivot path)).all (fun q => refuted i depth (q :: path))
      else false) = true at h
    split at h
    · rename_i hp
      obtain ⟨q, hq, chosen⟩ := cover (i.pivot path) hp
      have permitted : q ∈ available i path (i.pivot path) := by
        apply List.mem_filter.mpr
        refine ⟨hq, List.all_eq_true.mpr ?_⟩
        intro t ht
        simp [disjoint q t chosen (consistent t ht)]
      apply ih (q :: path) ?_ (List.all_eq_true.mp h q permitted)
      intro t ht
      rcases List.mem_cons.mp ht with he | he
      · exact he ▸ chosen
      · exact consistent t he
    · cases h

end PentominoExactCover

#print axioms PentominoExactCover.refuted_sound
