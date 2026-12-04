import W21Rule30.LocalEnergyObstruction

/-!
An exact finite witness rules out strict descent of every nonnegative
parity-weighted one-sided block energy on all six-return-admissible rows.
The block length is arbitrary. Windows start only at nonnegative indices
and read towards increasing indices, with high-end false padding, exactly
as in LocalEnergyObstruction.

This is a limitation of a proof strategy, not a counterexample to Q01:
the displayed seed eventually fails its black-time constraint.
-/

namespace MathFleetW21Rule30.BoundaryResearch

def returnRows : Nat → List Bool → List Bool
  | 0, xs => xs
  | n+1, xs => step (step (returnRows n xs))

def sixAdmissible (xs : List Bool) : Prop :=
  ∀ j : Fin 7, (returnRows j.val xs).headD false = true

def longWitnessNat : Nat := 1040339709325262448634734442822280035

/-- The exact 120-bit seed, low bit first. -/
def longWitness : List Bool :=
  (List.range 120).map (fun j => longWitnessNat.testBit j)

def readLowFirst : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * readLowFirst bs

theorem longWitness_encoding : readLowFirst longWitness = longWitnessNat := by decide

theorem returnRows_add (a b : Nat) (xs : List Bool) :
    returnRows a (returnRows b xs) = returnRows (a+b) xs := by
  induction a with
  | zero => simp [returnRows]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    simp only [returnRows, ih]

theorem longWitness_first_ten_black :
    ∀ j : Fin 10, (returnRows j.val longWitness).headD false = true := by decide

theorem longWitness_six_windows :
    ∀ j : Fin 4, sixAdmissible (returnRows j.val longWitness) := by
  intro j k
  change (returnRows k.val (returnRows j.val longWitness)).headD false = true
  rw [returnRows_add]
  exact longWitness_first_ten_black ⟨k.val+j.val, by
    have hj := j.isLt
    have hk := k.isLt
    omega⟩

theorem longWitness_prefix_extension :
    returnRows 4 longWitness =
      [true, true, false, false, false, false, true, true] ++ longWitness := by decide

theorem longWitness_energy_nondecrease (r : Nat) (we wo : List Bool → ℝ)
    (he : ∀ v, 0 ≤ we v) (ho : ∀ v, 0 ≤ wo v) :
    energy r we wo longWitness ≤ energy r we wo (returnRows 4 longWitness) := by
  rw [longWitness_prefix_extension]
  calc
    energy r we wo longWitness ≤
        energy r we wo (true :: true :: longWitness) :=
      energy_prepend_two r we wo he ho true true longWitness
    _ ≤ energy r we wo (false :: false :: true :: true :: longWitness) :=
      energy_prepend_two r we wo he ho false false _
    _ ≤ energy r we wo
        (false :: false :: false :: false :: true :: true :: longWitness) :=
      energy_prepend_two r we wo he ho false false _
    _ ≤ energy r we wo
        (true :: true :: false :: false :: false :: false :: true :: true :: longWitness) :=
      energy_prepend_two r we wo he ho true true _

theorem no_six_admissible_strict_descent (r : Nat) (we wo : List Bool → ℝ)
    (he : ∀ v, 0 ≤ we v) (ho : ∀ v, 0 ≤ wo v) :
    ¬ ∀ xs : List Bool, sixAdmissible xs →
      energy r we wo (step (step xs)) < energy r we wo xs := by
  intro h
  have h0 : energy r we wo (returnRows 1 longWitness) < energy r we wo longWitness :=
    h longWitness (longWitness_six_windows ⟨0, by decide⟩)
  have h1 : energy r we wo (returnRows 2 longWitness) <
      energy r we wo (returnRows 1 longWitness) :=
    h (returnRows 1 longWitness) (longWitness_six_windows ⟨1, by decide⟩)
  have h2 : energy r we wo (returnRows 3 longWitness) <
      energy r we wo (returnRows 2 longWitness) :=
    h (returnRows 2 longWitness) (longWitness_six_windows ⟨2, by decide⟩)
  have h3 : energy r we wo (returnRows 4 longWitness) <
      energy r we wo (returnRows 3 longWitness) :=
    h (returnRows 3 longWitness) (longWitness_six_windows ⟨3, by decide⟩)
  have hd := lt_trans h3 (lt_trans h2 (lt_trans h1 h0))
  exact (not_lt_of_ge (longWitness_energy_nondecrease r we wo he ho)) hd

end MathFleetW21Rule30.BoundaryResearch
