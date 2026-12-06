import MovingRows
import FusedRings

namespace Erdos64BoundedCycles

def trailBranch (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance idx current parent pivot neighbor order : ℕ) : Outcome × LocalWitness → Bool
  | (.ring first last walk,w) =>
      let adj := augmentedMask current parent pivot neighbor
      localWith distance order adj w || trailRing order adj first last walk
  | entry => movingBranch db masks distance idx current parent pivot neighbor order entry

theorem trailBranch_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance idx current parent pivot neighbor order : ℕ) (entry : Outcome × LocalWitness)
    (checked : trailBranch db masks distance idx current parent pivot neighbor order entry = true) :
    movingBranch db masks distance idx current parent pivot neighbor order entry = true := by
  rcases entry with ⟨action,w⟩
  cases action with
  | ring first last walk =>
    apply Bool.or_eq_true.mpr
    rcases Bool.or_eq_true.mp checked with done | ring
    · exact Or.inl done
    · exact Or.inr (trailRing_sound order _ first last walk ring)
  | previous c => exact checked
  | copy c names => exact checked

def trailRow (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness)) : Bool :=
  let row := db idx
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
  decide (row.order+(if row.order < bound then 1 else 0) ≤ entries.length) &&
  indexedAll (fun j entry =>
    if j < row.order then
      decide (j = row.pivot ∨ j ∈ row.seen) ||
        trailBranch db masks distance idx row.order (masks idx) row.pivot j row.order entry
    else if j = row.order then
      trailBranch db masks distance idx row.order (masks idx) row.pivot j (row.order+1) entry
    else true) 0 entries

private theorem indexedAll_imp {α : Type*} {p q : ℕ → α → Bool}
    (step : ∀ i x, p i x = true → q i x = true) (first : ℕ) (xs : List α)
    (checked : indexedAll p first xs = true) : indexedAll q first xs = true := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih =>
    simp only [indexedAll,Bool.and_eq_true] at checked ⊢
    exact ⟨step _ _ checked.1,ih _ checked.2⟩

theorem trailRow_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (witness : ℕ → ℕ → LocalWitness) (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness))
    (outcomes : (db idx).outcomes = entries.map Prod.fst)
    (witnesses : ∀ j, witness idx j = ((entries.map Prod.snd)[j]?).getD (.ordinary .none))
    (checked : trailRow db masks distance bound idx entries = true) :
    guardedRowValid db (fun i j k E => localOK distance k E (witness i j)) bound idx = true := by
  apply movingRow_sound db masks witness encoded distance bound idx entries outcomes witnesses
  simp only [trailRow,Bool.and_eq_true] at checked
  simp only [movingRow,Bool.and_eq_true]
  refine ⟨checked.1,indexedAll_imp ?_ 0 entries checked.2⟩
  intro j entry
  by_cases old : j < (db idx).order
  · simp only [if_pos old,Bool.or_eq_true]
    exact fun pass => pass.imp id (trailBranch_sound db masks _ _ _ _ _ _ _ entry)
  · by_cases fresh : j = (db idx).order
    · simp only [if_neg old,if_pos fresh]
      exact trailBranch_sound db masks _ _ _ _ _ _ _ entry
    · simp only [if_neg old,if_neg fresh,imp_self]

end Erdos64BoundedCycles

#print axioms Erdos64BoundedCycles.trailBranch_sound
#print axioms Erdos64BoundedCycles.trailRow_sound
