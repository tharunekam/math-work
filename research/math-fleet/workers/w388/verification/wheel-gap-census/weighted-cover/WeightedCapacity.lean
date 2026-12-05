prelude
import Init.Omega
import Init.Data.List.Nat.Range
import Init.Data.List.Nat.Sum
import Init.Data.List.Lemmas

namespace WheelWeightedCover

abbrev Points := List (Nat × Nat)

def mass : Points → Nat
  | [] => 0
  | (_,w) :: rest => w + mass rest

def classMass (p r : Nat) : Points → Nat
  | [] => 0
  | (i,w) :: rest => (if i%p = r then w else 0) + classMass p r rest

private def selectedMass (a : Nat → Nat) (xs : Points) : List Nat → Nat
  | [] => 0
  | p :: rest => classMass p (a p % p) xs + selectedMass a xs rest

private def pointMass (a : Nat → Nat) (i w : Nat) : List Nat → Nat
  | [] => 0
  | p :: rest => (if i%p = a p%p then w else 0) + pointMass a i w rest

private theorem distribute (a : Nat → Nat) (i w : Nat) (xs : Points) (ps : List Nat) :
    selectedMass a ((i,w)::xs) ps = pointMass a i w ps + selectedMass a xs ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [selectedMass, classMass, pointMass, ih]
    omega

private theorem pointCovered (a : Nat → Nat) (i w : Nat) (ps : List Nat)
    (hit : ∃ p ∈ ps, i%p=a p%p) : w ≤ pointMass a i w ps := by
  induction ps with
  | nil => simp at hit
  | cons q ps ih =>
    obtain ⟨p,member,h⟩ := hit
    rcases List.mem_cons.mp member with eq | tail
    · subst q
      simp [pointMass,h]
    · have lower := ih ⟨p,tail,h⟩
      simp only [pointMass]
      omega

theorem covered_mass_le (xs : Points) (ps : List Nat) (a : Nat → Nat)
    (cover : ∀ z ∈ xs, ∃ p ∈ ps, z.1%p = a p%p) :
    mass xs ≤ selectedMass a xs ps := by
  induction xs with
  | nil =>
    simp only [mass]
    omega
  | cons z xs ih =>
    rcases z with ⟨i,w⟩
    have one := pointCovered a i w ps (cover (i,w) (by simp))
    have tail := ih (fun z hz => cover z (by simp [hz]))
    rw [distribute, mass]
    omega

def sumBounds : List (Nat × Nat) → Nat
  | [] => 0
  | (_,b)::rest => b + sumBounds rest

private theorem score_le (a : Nat → Nat) (xs : Points) (bounds : List (Nat × Nat))
    (sound : ∀ z ∈ bounds, classMass z.1 (a z.1 % z.1) xs ≤ z.2) :
    selectedMass a xs (bounds.map Prod.fst) ≤ sumBounds bounds := by
  induction bounds with
  | nil => exact Nat.le_refl _
  | cons z bs ih =>
    rcases z with ⟨p,b⟩
    have one : classMass p (a p % p) xs ≤ b := sound (p,b) (by simp)
    have tail := ih (fun t ht => sound t (by simp [ht]))
    simp only [List.map_cons, selectedMass, sumBounds]
    omega

def commonBound (xs : Points) (b : Nat × Nat) : Bool :=
  decide (0 < b.1) && (List.range b.1).all (fun r => decide (classMass b.1 r xs ≤ b.2))

def valid (xs : Points) (fixed bounds : List (Nat × Nat)) : Bool :=
  xs.all (fun z => decide (1 ≤ z.1 ∧ z.1 ≤ 95)) &&
  fixed.all (fun f => decide (classMass f.1 f.2 xs = 0)) &&
  bounds.all (commonBound xs) && decide (sumBounds bounds < mass xs)

private theorem fixed_zero (a : Nat → Nat) (xs : Points) (fixed : List (Nat × Nat))
    (zero : ∀ z ∈ fixed, classMass z.1 z.2 xs = 0)
    (matchClass : ∀ z ∈ fixed, a z.1 % z.1 = z.2) :
    selectedMass a xs (fixed.map Prod.fst) = 0 := by
  induction fixed with
  | nil => rfl
  | cons z fs ih =>
    have one := zero z (by simp)
    have same := matchClass z (by simp)
    have tail := ih (fun t ht => zero t (by simp [ht]))
      (fun t ht => matchClass t (by simp [ht]))
    simp [selectedMass,same,one,tail]

private theorem score_append (a : Nat → Nat) (xs : Points) (l r : List Nat) :
    selectedMass a xs (l ++ r) = selectedMass a xs l + selectedMass a xs r := by
  induction l with
  | nil => simp [selectedMass]
  | cons p l ih => simp [selectedMass, ih, Nat.add_assoc]

/-- An integer-weight certificate excludes every residue choice in its branch.
    The first list stores the fixed classes. The second list stores per-prime
    upper bounds valid uniformly over every class of each remaining prime. -/
theorem excludes (xs : Points) (fixed bounds : List (Nat × Nat)) (a : Nat → Nat)
    (check : valid xs fixed bounds)
    (classesMatch : ∀ z ∈ fixed, a z.1 % z.1 = z.2) :
    ¬ (∀ i, 1 ≤ i → i ≤ 95 →
       ∃ p ∈ (fixed.map Prod.fst ++ bounds.map Prod.fst), i%p=a p%p) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨⟨domain,empty⟩,other⟩,strict⟩ := check
  intro cover
  have low := covered_mass_le xs _ a (fun z hz =>
    cover z.1 (domain z hz).1 (domain z hz).2)
  rw [score_append, fixed_zero a xs fixed empty classesMatch, Nat.zero_add] at low
  have upper := score_le a xs bounds (by
    intro z hz
    have h := other z hz
    simp only [commonBound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.2 _ (List.mem_range.mpr (Nat.mod_lt _ h.1)))
  omega

#print axioms covered_mass_le
#print axioms excludes

end WheelWeightedCover
