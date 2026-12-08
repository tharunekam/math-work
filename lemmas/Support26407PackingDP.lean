prelude
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.List.Pairwise
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Sum
import Init.Omega

/-! Certify an upper bound on the reciprocal charges of leaves whose nonempty
sets of ordinary anchors are disjoint. The numerical DP uses natural-number masks. -/
namespace Support26407PackingDP

/-- When all the bits of the removed mask are available, XOR is subtraction. -/
theorem remove_eq_xor {m s : Nat} (sub : s &&& m = s) : m - s = m ^^^ s := by
  suffices h : (m ^^^ s) + s = m by omega
  induction m using Nat.strongRecOn generalizing s with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      have hz : s = 0 := by simpa using sub.symm
      subst s
      decide
    have bits := congrArg (fun x : Nat => x / 2) sub
    change (s &&& m) / 2 = s / 2 at bits
    rw [Nat.and_div_two] at bits
    have half := ih (m / 2) (Nat.div_lt_self (by omega) (by decide)) bits
    have high : (m ^^^ s) / 2 + s / 2 = m / 2 := by rwa [Nat.xor_div_two]
    have lowAnd := @Nat.and_mod_two_eq_one s m
    rw [sub] at lowAnd
    have lowXor := @Nat.xor_mod_two_eq_one m s
    omega

/-- An unused submask survives removal of a disjoint chosen mask. -/
theorem still_available {t s m : Nat} (selected : s &&& m = s)
    (contained : t &&& m = t) (disjoint : t &&& s = 0) :
    t &&& (m-s) = t := by
  rw [remove_eq_xor selected, Nat.and_xor_distrib_left, contained, disjoint, Nat.xor_zero]

/-- Check every possible first charge at each remaining mask up to the bound.
Mask zero is handled as a separate type of leaf by the caller. -/
def checkPotential (bound : Nat) (weight best : Nat → Nat) : Bool :=
  (List.range (bound+1)).all fun m =>
    (List.range (m+1)).all fun s =>
      decide (s ≠ 0 → s &&& m = s → weight s + best (m-s) ≤ best m)

theorem checkPotential_sound {bound : Nat} {weight best : Nat → Nat}
    (checked : checkPotential bound weight best = true) {m s : Nat}
    (bounded : m ≤ bound) (positive : s ≠ 0) (subset : s &&& m = s) :
    weight s + best (m-s) ≤ best m := by
  have sl : s ≤ m := subset ▸ (Nat.and_le_right (n := s) (m := m))
  have outer := List.all_eq_true.mp checked m (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true (List.all_eq_true.mp outer s (List.mem_range.mpr (by omega)))) positive subset

/-- Every family of positive, pairwise disjoint anchor masks contained in an
available mask has total weight at most its checked table entry. -/
theorem packing_le_of_step {bound available : Nat} {weight best : Nat → Nat}
    (step : ∀ {m s}, m ≤ bound → s ≠ 0 → s &&& m = s → weight s + best (m-s) ≤ best m) (bounded : available ≤ bound)
    (chosen : List Nat) (contained : ∀ s ∈ chosen, s ≠ 0 ∧ s &&& available = s)
    (disjoint : chosen.Pairwise (fun a b => a &&& b = 0)) :
    (chosen.map weight).sum ≤ best available := by
  induction chosen generalizing available with
  | nil => exact Nat.zero_le _
  | cons s rest ih =>
    obtain ⟨pos, subset⟩ := contained s (List.mem_cons_self ..)
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp disjoint
    have remaining (t : Nat) (ht : t ∈ rest) : t ≠ 0 ∧ t &&& (available-s) = t := by
      obtain ⟨np, inc⟩ := contained t (List.mem_cons_of_mem _ ht)
      exact ⟨np, still_available subset inc ((Nat.and_comm t s).trans (first t ht))⟩
    have restBound := ih (available := available-s) (by omega) remaining tail
    exact Nat.le_trans (Nat.add_le_add_left restBound _)
      (step bounded pos subset)

/-- Soundness of the finite table check for arbitrary disjoint leaf masks. -/
theorem packing_le {bound available : Nat} {weight best : Nat → Nat}
    (checked : checkPotential bound weight best = true) (bounded : available ≤ bound)
    (chosen : List Nat) (contained : ∀ s ∈ chosen, s ≠ 0 ∧ s &&& available = s)
    (disjoint : chosen.Pairwise (fun a b => a &&& b = 0)) :
    (chosen.map weight).sum ≤ best available :=
  packing_le_of_step (fun h p s => checkPotential_sound checked h p s) bounded chosen contained disjoint

/-- Sum prices of set bits, reading the low-order price first. -/
def chargesFrom : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | p :: ps, m, i => (if m.testBit i then p else 0) + chargesFrom ps m (i+1)

def charges (prices : List Nat) (mask : Nat) : Nat := chargesFrom prices mask 0

abbrev charge := charges

/-- The charge of an available anchor set splits exactly over a chosen
submask and the still unused anchors. Bits beyond the price list have zero charge. -/
theorem charges_split (prices : List Nat) {m s : Nat} (sub : s &&& m = s) :
    charges prices (m-s) + charges prices s = charges prices m := by
  rw [remove_eq_xor sub]
  suffices h : ∀ i, chargesFrom prices (m ^^^ s) i + chargesFrom prices s i = chargesFrom prices m i from h 0
  induction prices with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    intro i
    have bits := congrArg (fun n : Nat => n.testBit i) sub
    change (s &&& m).testBit i = s.testBit i at bits
    rw [Nat.testBit_and] at bits
    have tail := ih (i+1)
    cases hm : m.testBit i <;> cases hs : s.testBit i <;>
      simp only [chargesFrom, Nat.testBit_xor, hm, hs, Bool.false_xor, Bool.true_xor,
        Bool.not_true, Bool.not_false, Bool.and_self, Bool.and_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at * <;> omega

/-- Linear in the number of masks: it is enough to majorize the charge of
each possible nonempty leaf by the sum of its own singleton anchor prices. -/
def checkCharges (bound : Nat) (weight : Nat → Nat) (prices : List Nat) : Bool :=
  (List.range (bound+1)).all fun s => decide (s ≠ 0 → weight s ≤ charges prices s)

theorem packing_le_charge {bound available : Nat} {weight : Nat → Nat} {prices : List Nat}
    (majorizes : ∀ s, s ≤ bound → s ≠ 0 → weight s ≤ charge prices s) (bounded : available ≤ bound)
    (chosen : List Nat) (contained : ∀ s ∈ chosen, s ≠ 0 ∧ s &&& available = s)
    (disjoint : chosen.Pairwise (fun a b => a &&& b = 0)) :
    (chosen.map weight).sum ≤ charges prices available := by
  apply packing_le_of_step (best := charges prices) (bound := bound) _ bounded chosen contained disjoint
  intro m s below positive subset
  have sl : s ≤ m := subset ▸ (Nat.and_le_right (n := s) (m := m))
  have costs := majorizes s (Nat.le_trans sl below) positive
  change weight s ≤ charges prices s at costs
  have total := charges_split prices subset
  omega

theorem packing_le_charges {bound available : Nat} {weight : Nat → Nat} {prices : List Nat}
    (checked : checkCharges bound weight prices = true) (bounded : available ≤ bound)
    (chosen : List Nat) (contained : ∀ s ∈ chosen, s ≠ 0 ∧ s &&& available = s)
    (disjoint : chosen.Pairwise (fun a b => a &&& b = 0)) :
    (chosen.map weight).sum ≤ charges prices available := by
  apply packing_le_charge (bound := bound) _ bounded chosen contained disjoint
  intro s within positive
  have row := List.all_eq_true.mp checked s (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true row) positive

#print axioms remove_eq_xor
#print axioms checkPotential_sound
#print axioms packing_le
#print axioms charges_split
#print axioms packing_le_charge
#print axioms packing_le_charges
end Support26407PackingDP
