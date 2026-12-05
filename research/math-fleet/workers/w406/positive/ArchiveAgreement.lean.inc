
namespace MathFleet.W406.PositiveNat
namespace Agreement

abbrev CanonicalPrices := MathFleet.W406.CanonicalNat.Prices

def importPrices (p : CanonicalPrices) : Prices :=
  ⟨p.cutoff, p.horizon, p.exponent, p.denominator, p.rateNum, p.numerators⟩

theorem exponent_eq (z : Nat) : exponentAt z = CanonicalNat.exponentAt z := by
  simp only [exponentAt, CanonicalNat.exponentAt, Bool.cond_eq_ite, Nat.ble_eq]

private theorem charges (comp : Nat → Bool) (z h m a f v : Nat) :
    chargeRun comp z h m a f v = CanonicalNat.chargeRun comp z h m a f v := by
  induction f generalizing v with
  | zero => rfl
  | succ f ih => simp only [chargeRun, CanonicalNat.chargeRun, ih]

private theorem offers (cap : Nat) (xs : List Nat) : choices cap xs = CanonicalNat.choices cap xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [choices, CanonicalNat.choices, ih]

private def convert (s : Selection) : CanonicalNat.Selection := ⟨s.product, s.charge, s.used⟩

private theorem selected (cap : Nat) (xs : List (Nat × Nat)) :
    (selections cap xs).map convert = CanonicalNat.selections cap xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨x, a⟩ := head
    simp only [selections, CanonicalNat.selections, List.map_append, ← ih, List.map_filterMap,
      List.filterMap_map]
    congr 1
    apply congrArg (fun f => (selections cap tail).filterMap f)
    funext t
    by_cases h : x*t.product ≤ cap <;> simp [convert, h]

theorem check_eq (comp : Nat → Bool) (b c d : Nat) (xs : List Nat) (p : CanonicalPrices) :
    check comp b c d xs (importPrices p) = CanonicalNat.check comp b c d xs p := by
  simp only [check, CanonicalNat.check, importPrices, exponent_eq, budget, CanonicalNat.budget,
    ← selected, List.all_map, Function.comp_def, convert, charges]
  first | rfl | congr

theorem children_eq (comp : Nat → Bool) (b c d : Nat) (xs : List Nat) (z : Nat) :
    children comp b c d xs z = CanonicalNat.children comp b c d xs z := by
  unfold children CanonicalNat.children
  rw [offers]

#print axioms check_eq
#print axioms children_eq
end Agreement
end MathFleet.W406.PositiveNat
