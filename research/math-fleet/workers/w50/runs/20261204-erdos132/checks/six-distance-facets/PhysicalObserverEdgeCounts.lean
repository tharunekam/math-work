import PhysicalObserverPlan

namespace Erdos132.ObserverPatterns

def remainingLabels (color : Observer → Observer → Nat) :
    List Observer → List Observer → List Nat
  | [], _ => []
  | a::xs, prior =>
    vertices.map (spoke a.word) ++ prior.map (color a) ++ remainingLabels color xs (a::prior)

def allLabels (M : Model) (color : Observer → Observer → Nat) (xs : List Observer) : List Nat :=
  pairs.map (pairHue M) ++ remainingLabels color xs []

theorem tally_remaining (color : Observer → Observer → Nat) (xs prior : List Observer) (cs : List Nat) :
    finalTallies color xs prior cs=(remainingLabels color xs prior).foldl bump cs := by
  induction xs generalizing prior cs with
  | nil => rfl
  | cons a as ih =>
    simp only [finalTallies,remainingLabels,List.foldl_append,List.foldl_map,addSpokes,edgeTallies,ih]

theorem tally_all (M : Model) (color : Observer → Observer → Nat) (xs : List Observer) :
    finalTallies color xs [] (initial M)=(allLabels M color xs).foldl bump (List.replicate 6 0) := by
  simp only [tally_remaining,allLabels,List.foldl_append,List.foldl_map,initial]

private theorem fold_length (xs cs : List Nat) : (xs.foldl bump cs).length=cs.length := by
  induction xs generalizing cs with
  | nil => rfl
  | cons a as ih => simpa only [List.foldl_cons,ih,bump,List.length_modify]

private theorem bump_at (cs : List Nat) (i c : Nat) (hi : i<cs.length) :
    (bump cs c).getD i 0=cs.getD i 0+(if c=i then 1 else 0) := by
  simp only [bump,List.getD_eq_getElem?_getD,List.getElem?_modify,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some]
  by_cases h:c=i <;> simp [h]

theorem tally_at (xs cs : List Nat) (i : Nat) (hi : i<cs.length) :
    (xs.foldl bump cs).getD i 0=cs.getD i 0+xs.count i := by
  induction xs generalizing cs with
  | nil => simp
  | cons a as ih =>
    have h : i<(bump cs a).length := by simpa only [bump,List.length_modify] using hi
    change (as.foldl bump (bump cs a)).getD i 0=_
    rw [ih _ h,bump_at cs i a hi]
    by_cases e : a=i
    · subst a
      simp only [if_true,List.count_cons_self]
      omega
    · simp only [if_neg e,List.count_cons_of_ne e,Nat.add_zero]

/-- The graph's six final counters are the actual frequencies of the full list
of twenty-one original edges, thirty-five spokes, and ten observer edges. -/
theorem tally_from_edge_counts (M : Model) (color : Observer → Observer → Nat) (xs : List Observer)
    (cap : Nat) (bounded : ∀ c,c<6 → (allLabels M color xs).count c≤cap) :
    fits cap (finalTallies color xs [] (initial M))=true := by
  rw [tally_all]
  let labels:=allLabels M color xs
  let zero:=List.replicate 6 0
  let counts:=labels.foldl bump zero
  have length : counts.length=6 := by simp [counts,zero,fold_length]
  apply List.all_eq_true.mpr
  intro value member
  obtain ⟨i,idx,eq⟩:=List.mem_iff_getElem.mp member
  change i<counts.length at idx
  have below : i<6 := by simpa only [length] using idx
  have zr : zero.getD i 0=0 := by simp [zero,List.getD_eq_getElem?_getD,below]
  have atI : counts.getD i 0=labels.count i := by
    rw [counts,tally_at _ _ i (by simpa [zero] using below),zr,Nat.zero_add]
  have measured : counts.getD i 0=value := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem idx,Option.getD_some] using eq
  apply decide_eq_true
  rw [←measured,atI]
  exact bounded i below

def labelsLength : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, old => 7+old+labelsLength n (old+1)

theorem remaining_length (f : Observer → Observer → Nat) (xs prior : List Observer) :
    (remainingLabels f xs prior).length=labelsLength xs.length prior.length := by
  induction xs generalizing prior with
  | nil => rfl
  | cons a as ih =>
    simp [remainingLabels,labelsLength,vertices,ih,Nat.add_assoc]

theorem exactly_sixty_six (M : Model) (f : Observer → Observer → Nat) (xs : List Observer)
    (five : xs.length=5) : (allLabels M f xs).length=66 := by
  have original : pairs.length=21 := by decide
  simp only [allLabels,List.length_append,List.length_map,original,remaining_length,five,List.length_nil]
  decide

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.tally_from_edge_counts
#print axioms Erdos132.ObserverPatterns.exactly_sixty_six
