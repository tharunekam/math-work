import RightCommon

namespace OMA.Erdos142.Omission.RightTransfer
open OMA.Erdos142P23Suffix.FourTermInterval

/-- Keep exactly the destination core on the left and pull the right board through the prescribed map. -/
def reindex (core : Nat) (map : Nat → Nat) (s : Nat → Bool) (x : Nat) : Bool :=
  if x < 45 then core.testBit x else s (map x)

def rowCheck (source core : Nat) (map witness : Nat → Nat) (key : Nat) : Bool :=
  match wordRow core key with
  | none => true
  | some target =>
    match wordRow source (witness key) with
    | none => false
    | some present => present.all (target.map map).contains

def valid (source core : Nat) (map witness : Nat → Nat) : Bool :=
  (List.range 2700).all (rowCheck source core map witness)

theorem subrow {source core : Nat} {map witness : Nat → Nat}
    (validation : valid source core map witness = true) (key : Nat) (hk : key < 2700)
    (target : List Nat) (ht : rightRow (leftSites core) key = some target) :
    ∃ present, rightRow (leftSites source) (witness key) = some present ∧
      ∀ x ∈ present, x ∈ target.map map := by
  have probe := List.all_eq_true.mp validation key (List.mem_range.mpr hk)
  have ht' : wordRow core key = some target := by rw [wordRow_eq]; exact ht
  cases hs : wordRow source (witness key) with
  | none => simp [rowCheck, ht', hs] at probe
  | some present =>
    have checked : present.all (target.map map).contains = true := by
      simpa only [rowCheck, ht', hs] using probe
    refine ⟨present, ?_, ?_⟩
    · rw [← wordRow_eq]
      exact hs
    · intro x hx
      exact List.contains_iff_mem.mp (List.all_eq_true.mp checked x hx)

theorem reindex_free {source core : Nat} {map witness : Nat → Nat} {s : Nat → Bool}
    (validation : valid source core map witness = true) (free : Free s 90)
    (held : ∀ j ∈ leftSites source, s j = true) : Free (reindex core map s) 90 := by
  intro a d positive within p0 p1 p2 p3
  let key := a + 90*(d-1)
  let points := [a, a+d, a+2*d, a+3*d]
  let target := points.filter (fun x => decide (45 ≤ x))
  have inKey : key < 2700 := by dsimp [key]; omega
  have keyA : key % 90 = a := by dsimp [key]; omega
  have keyD : key / 90 + 1 = d := by dsimp [key]; omega
  have on : ∀ j ∈ points, reindex core map s j = true := by
    intro j hj
    simp only [points, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> assumption
  have left : (points.filter (fun x => decide (x < 45))).all (leftSites core).contains = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have spec := List.mem_filter.mp hx
    have small : x < 45 := of_decide_eq_true spec.2
    apply List.contains_iff_mem.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr small, ?_⟩
    simpa only [reindex, if_pos small] using on x spec.1
  have active : (decide (a+3*d < 90) && (points.filter (fun x => decide (x < 45))).all (leftSites core).contains) = true := by
    simp [within, left]
  have ht : rightRow (leftSites core) key = some target := by
    simp only [rightRow, keyA, keyD]
    change (if decide (a+3*d < 90) && (points.filter (fun x => decide (x < 45))).all (leftSites core).contains then some target else none) = some target
    rw [if_pos active]
  obtain ⟨present, hp, contained⟩ := subrow validation key inKey target ht
  obtain ⟨x, hx, absent⟩ := rightRow_required free (leftSites source) held (witness key) present hp
  obtain ⟨j, hj, mapped⟩ := List.mem_map.mp (contained x hx)
  have here := List.mem_filter.mp hj
  have large : ¬ j < 45 := by have h := of_decide_eq_true here.2; omega
  have selected : s (map j) = true := by simpa only [reindex, if_neg large] using on j here.1
  rw [← mapped, selected] at absent
  contradiction

theorem weight_map_right (core : Nat) (map : Nat → Nat) (s : Nat → Bool)
    (xs : List Nat) (right : ∀ x ∈ xs, 45 ≤ x) :
    weight (reindex core map s) xs = weight s (xs.map map) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have h : ¬ x < 45 := by have := right x (by simp); omega
    have rest := ih (fun y hy => right y (List.mem_cons_of_mem _ hy))
    simp only [weight, List.map_cons, reindex, if_neg h] at *
    rw [rest]

theorem transfer {source core : Nat} {map witness : Nat → Nat}
    (validation : valid source core map witness = true)
    (sameWeight : ∀ s, weight s ((physicalSites 45 45).map map) = weight s (physicalSites 45 45))
    (proved : Statement core) : Statement source := by
  intro s free held
  have fixed : ∀ j ∈ leftSites core, reindex core map s j = true := by
    intro j hj
    have membership := List.mem_filter.mp hj
    have small := List.mem_range.mp membership.1
    simpa only [reindex, if_pos small] using membership.2
  have bound := proved (reindex core map s) (reindex_free validation free held) fixed
  rw [weight_map_right core map s _ (fun x hx => (physicalSites_inside 45 45 hx).1), sameWeight s] at bound
  exact bound

theorem weight_append (s : Nat → Bool) (xs ys : List Nat) :
    weight s (xs ++ ys) = weight s xs + weight s ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp only [List.cons_append, weight, ih, Nat.add_assoc]

/-- Rotate the 45 physical right sites by a single position. -/
def rotateOne (x : Nat) : Nat := 45 + ((x - 45 + 1) % 45)

theorem rotateOne_weight (s : Nat → Bool) :
    weight s ((physicalSites 45 45).map rotateOne) = weight s (physicalSites 45 45) := by
  have mapping : (physicalSites 45 45).map rotateOne = physicalSites 46 44 ++ [45] := by decide +kernel
  have first : physicalSites 45 45 = 45 :: physicalSites 46 44 := rfl
  rw [mapping, first, weight_append]
  simp only [weight]
  omega

end OMA.Erdos142.Omission.RightTransfer

#print axioms OMA.Erdos142.Omission.RightTransfer.transfer
#print axioms OMA.Erdos142.Omission.RightTransfer.rotateOne_weight
