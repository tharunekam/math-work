import UpperPairClasses

namespace Erdos132.SixColourFacets

private theorem count_left_fixed {α : Type} [DecidableEq α] (x a b : α) (xs : List α) :
    (xs.map (fun y => (x,y))).count (a,b) = if x=a then xs.count b else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    by_cases eq : x=a
    · subst a
      simp at ih
      by_cases hit : y=b <;> simp [ih,hit]
    · by_cases hit : y=b <;> simp [ih,eq,hit]

private theorem count_swapped {α : Type} [DecidableEq α] (a b : α) (ps : List (α × α)) :
    (ps.map Prod.swap).count (a,b) = ps.count (b,a) := by
  induction ps with
  | nil => rfl
  | cons pair ps ih =>
    obtain ⟨x,y⟩ := pair
    by_cases first : y=a <;> by_cases second : x=b <;> simp [first,second,ih]

private theorem indicator_step {α : Type} [DecidableEq α] (x a b : α) (xs : List α) (fresh : x ∉ xs) :
    ((if x=a then (if b∈xs then 1 else 0) else 0) +
     (if x=b then (if a∈xs then 1 else 0) else 0) +
     (if a∈xs ∧ b∈xs ∧ a≠b then 1 else 0) : Nat) =
     if a∈x::xs ∧ b∈x::xs ∧ a≠b then 1 else 0 := by
  by_cases xa : x=a
  · subst a
    by_cases xb : x=b
    · subst b; simp [fresh]
    · simp [fresh,xb,Ne.symm xb]
  · by_cases xb : x=b
    · subst b; simp [fresh,xa,Ne.symm xa]
    · simp [xa,Ne.symm xa,xb,Ne.symm xb]

/-- Every ordered pair of distinct sites occurs exactly once after both
orientations of the unordered edge list are included. -/
theorem upper_counts_both {α : Type} [DecidableEq α] (vs : List α) (nd : vs.Nodup) (a b : α) :
    (upperPairs vs).count (a,b) + (upperPairs vs).count (b,a) =
      if a ∈ vs ∧ b ∈ vs ∧ a ≠ b then 1 else 0 := by
  induction vs with
  | nil => simp [upperPairs]
  | cons x xs ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have tail := ih unique
    have ca := @List.Nodup.count α _ _ a xs unique
    have cb := @List.Nodup.count α _ _ b xs unique
    simp only [upperPairs,List.count_append,count_left_fixed]
    rw [ca,cb,←indicator_step x a b xs fresh,←tail]
    omega

/-- Any independently enumerated off-diagonal with no duplicates is a
permutation of the unordered edges and their reversals. -/
theorem complete_orientations {α : Type} [DecidableEq α] (vs : List α) (unique : vs.Nodup)
    (directed : List (α × α)) (nodup : directed.Nodup)
    (covers : ∀ a b, (a,b) ∈ directed ↔ a ∈ vs ∧ b ∈ vs ∧ a ≠ b) :
    ((upperPairs vs) ++ (upperPairs vs).map Prod.swap).Perm directed := by
  apply List.perm_iff_count.mpr
  rintro ⟨a,b⟩
  rw [List.count_append,count_swapped,upper_counts_both vs unique,nodup.count]
  simp only [covers]

end Erdos132.SixColourFacets
#print axioms Erdos132.SixColourFacets.upper_counts_both
#print axioms Erdos132.SixColourFacets.complete_orientations
