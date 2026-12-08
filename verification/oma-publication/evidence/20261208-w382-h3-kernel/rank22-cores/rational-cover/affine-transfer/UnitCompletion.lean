module
prelude
public import Lean
public section

namespace OMA.Erdos142Dense23.WeightedCover

/-- Sum nonnegative integer values at the first `n` physical positions. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => total f n + f n

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_scale (k : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => k * f i) n = k * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.mul_add]

theorem total_zero (n : Nat) : total (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total, ih]

theorem total_mono {f g : Nat → Nat} (n : Nat) (h : ∀ i < n, f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have earlierTotal := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    simp only [total]
    omega

/-- One locally valid inequality and its nonnegative integer multiplicity. -/
structure Row where
  coeff : Nat → Nat
  rhs : Nat
  multiplicity : Nat

def lhs : List Row → Nat → Nat
  | [], _ => 0
  | row :: rest, i => row.multiplicity * row.coeff i + lhs rest i

def rhs : List Row → Nat
  | [] => 0
  | row :: rest => row.multiplicity * row.rhs + rhs rest

theorem combine (rows : List Row) (choice : Nat → Nat) (n : Nat)
    (valid : ∀ row ∈ rows, total (fun i => row.coeff i * choice i) n ≤ row.rhs) :
    total (fun i => lhs rows i * choice i) n ≤ rhs rows := by
  induction rows with
  | nil => simp [lhs, rhs, total_zero]
  | cons row rest ih =>
    have head := valid row (by simp)
    have tail := ih (fun r hr => valid r (by simp [hr]))
    have scaled := Nat.mul_le_mul_left row.multiplicity head
    simp only [lhs, rhs, Nat.add_mul, Nat.mul_assoc, total_add, total_scale]
    exact Nat.add_le_add scaled tail

/-- Boolean physical selection, encoded as a nonnegative integer. -/
def occ (s : Nat → Bool) (i : Nat) : Nat := if s i then 1 else 0

def target (s : Nat → Bool) (cut i : Nat) : Nat := if i < cut then 0 else occ s i

def knownCredit (rows : List Row) (known : Nat → Bool) (cut i : Nat) : Nat :=
  if i < cut then (if known i then lhs rows i else 0) else 0

def missingWeight (rows : List Row) (available : Nat → Bool) (cut d i : Nat) : Nat :=
  if i < cut then 0 else (if available i then d - lhs rows i else 0)

/-- Unit capacity pays precisely the positive shortfall of every possible target column. -/
theorem payoff_at_site (rows : List Row) (s known available : Nat → Bool) (cut d i : Nat)
    (held : ∀ j, j < cut → known j = true → s j = true)
    (blocked : ∀ j, cut ≤ j → available j = false → s j = false) :
    d * target s cut i + knownCredit rows known cut i ≤
      lhs rows i * occ s i + missingWeight rows available cut d i := by
  by_cases left : i < cut
  · cases hk : known i with
    | false => simp [target, knownCredit, missingWeight, left, hk]
    | true =>
      have hs := held i left hk
      simp [target, knownCredit, missingWeight, occ, left, hk, hs]
  · cases ha : available i with
    | false =>
      have outside : cut ≤ i := by omega
      have hs := blocked i outside ha
      simp [target, knownCredit, missingWeight, occ, left, ha, hs]
    | true =>
      cases hs : s i with
      | false => simp [target, knownCredit, missingWeight, occ, left, ha, hs]
      | true =>
        simp [target, knownCredit, missingWeight, occ, left, ha, hs] <;> omega

/-- A single set of unconditioned affine row weights may be applied to any
compatible selection. Its known-left credit and its right-column shortfall
are recomputed for that selection before comparing integer budgets. -/
theorem transfer_with_unit_completion (rows : List Row) (s known available : Nat → Bool)
    (n cut d k : Nat)
    (valid : ∀ row ∈ rows, total (fun i => row.coeff i * occ s i) n ≤ row.rhs)
    (held : ∀ j, j < cut → known j = true → s j = true)
    (blocked : ∀ j, cut ≤ j → available j = false → s j = false)
    (budget : rhs rows + total (missingWeight rows available cut d) n <
      d * (k+1) + total (knownCredit rows known cut) n) :
    total (target s cut) n ≤ k := by
  have lower := total_mono n (fun i _ => payoff_at_site rows s known available cut d i held blocked)
  simp only [total_add, total_scale] at lower
  have upper := combine rows (occ s) n valid
  by_cases done : total (target s cut) n ≤ k
  · exact done
  · have above : k+1 ≤ total (target s cut) n := by omega
    have multiple := Nat.mul_le_mul_left d above
    omega

end OMA.Erdos142Dense23.WeightedCover

#print axioms OMA.Erdos142Dense23.WeightedCover.payoff_at_site
#print axioms OMA.Erdos142Dense23.WeightedCover.transfer_with_unit_completion
