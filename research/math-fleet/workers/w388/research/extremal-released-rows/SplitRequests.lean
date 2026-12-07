prelude
import Init.Classical
import Init.Data.Function
import Init.Omega

namespace ExteriorRequests

/-- A forbidden incidence is a single requested target in each active row. -/
def Avoids {α : Type} (req : α → Option α) (f : α → α) : Prop :=
  ∀ i, req i ≠ some (f i)

def split {α : Type} [DecidableEq α] (req : α → Option α) (i b : α) (j : α) :=
  if j = i then some b else req j

def exchange {α : Type} [DecidableEq α] (a b x : α) : α :=
  if x = a then b else if x = b then a else x

private theorem inv {α : Type} [DecidableEq α] (a b x : α) :
    exchange a b (exchange a b x) = x := by
  by_cases h : x = a
  · by_cases ab : a=b <;> simp [exchange,h,ab,Ne.symm]
  · by_cases h' : x = b
    · simp [exchange,h']
    · simp [exchange,h,h']

def convert {α : Type} [DecidableEq α] (i a b : α) (f : α → α) (j : α) : α :=
  if f i = b then exchange a b (f j) else f j

/-- Move a forbidden entry (i,a) to the unused target column b.
    A permutation avoiding the old requests injects into the new avoiders. -/
theorem split_preserves {α : Type} [DecidableEq α] (req : α → Option α)
    (i a b : α) (ab : a ≠ b) (unused : ∀ j, req j ≠ some b)
    (f : α → α) (inject : ∀ j k, f j = f k → j=k) (avoids : Avoids req f) :
    Avoids (split req i b) (convert i a b f) := by
  intro j
  by_cases move : f i = b
  · by_cases same : j=i
    · subst j
      simp [split,convert,move,exchange,Ne.symm ab]
    · have off : f j ≠ b := fun h => same (inject j i (h.trans move.symm))
      by_cases hit : f j = a
      · simpa [split,same,convert,move,exchange,hit] using unused j
      · simpa [split,same,convert,move,exchange,hit,off] using avoids j
  · by_cases same : j=i
    · subst j
      simpa [split,convert,move] using (Ne.symm move)
    · simpa [split,same,convert,move] using avoids j

/-- A one-step inverse on converted old avoiders. -/
theorem recover {α : Type} [DecidableEq α] (req : α → Option α)
    (i a b : α) (ab : a ≠ b) (at_i : req i = some a) (f : α → α)
    (old : Avoids req f) (j : α) :
    (if convert i a b f i = a then exchange a b (convert i a b f j)
      else convert i a b f j) = f j := by
  have fa : f i ≠ a := fun e => old i (by rw [at_i,e])
  by_cases move : f i = b
  · have atb : exchange a b b = a := by simp [exchange,Ne.symm ab]
    simp only [convert,move,atb,if_true,inv]
  · simp [convert,move,fa]

theorem injective_on_avoiders {α : Type} [DecidableEq α] (req : α → Option α)
    (i a b : α) (ab : a ≠ b) (at_i : req i = some a) (f g : α → α)
    (hf : Avoids req f) (hg : Avoids req g)
    (same : convert i a b f = convert i a b g) : f = g := by
  funext j
  rw [← recover req i a b ab at_i f hf j, ← recover req i a b ab at_i g hg j, same]

theorem is_bijective {α : Type} [DecidableEq α] (i a b : α) (f : α → α)
    (inj : ∀ j k, f j = f k → j=k) (onto : ∀ x, ∃ j, f j=x) :
    (∀ j k, convert i a b f j = convert i a b f k → j=k) ∧
      (∀ x, ∃ j, convert i a b f j=x) := by
  by_cases move : f i=b
  · constructor
    · intro j k h
      apply inj
      have v := congrArg (exchange a b) h
      simpa only [convert,if_pos move,inv] using v
    · intro x
      obtain ⟨j,h⟩ := onto (exchange a b x)
      exact ⟨j,by simp only [convert,if_pos move,h,inv]⟩
  · simpa only [convert,if_neg move] using And.intro inj onto

end ExteriorRequests
#print axioms ExteriorRequests.split_preserves
#print axioms ExteriorRequests.recover
#print axioms ExteriorRequests.injective_on_avoiders
#print axioms ExteriorRequests.is_bijective
