module
prelude
public import MixedShellCharge
public import ProperPairShadow
public import Init.Omega

@[expose] public section
namespace Erdos41.MixedShellCharge
open ListTripleBridge

/-- All three sites belong to the row, and the negative site cannot cancel either positive. -/
def Sites {σ : Type} (P : Nat → Prop) (rows : List (Record σ)) : Prop :=
  ∀ r ∈ rows, P r.old ∧ P r.high ∧ P r.neg ∧ r.neg ≠ r.old ∧ r.neg ≠ r.high

private theorem pair_roles {P : Nat → Prop} (b3 : Unique P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (sum : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  cases decEq a c with
  | isTrue ac => exact Or.inl ⟨ac, by omega⟩
  | isFalse ac =>
    cases decEq a d with
    | isTrue ad => exact Or.inr ⟨ad, by omega⟩
    | isFalse ad =>
      have bad := ProperPairShadow.signed_injective b3 hc hd hb hc ha hc ac ad
        (by omega : ((c + d : Nat) : Int) - a = ((b + c : Nat) : Int) - c)
      exact False.elim (ac bad.1)

/-- The two ordered positive roles and the negative site are recovered from the value and one bit. -/
theorem marked {P : Nat → Prop} (b3 : Unique P) {a b c d z w : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (hz : P z) (hw : P w)
    (za : z ≠ a) (zb : z ≠ b)
    (val : ((a+b : Nat) : Int)-z = ((c+d : Nat) : Int)-w)
    (side : decide (a≤b) = decide (c≤d)) : a=c ∧ b=d ∧ z=w := by
  obtain ⟨nz,sum⟩ := ProperPairShadow.signed_injective b3 ha hb hc hd hz hw za zb val
  obtain same | swap := pair_roles b3 ha hb hc hd sum
  · exact ⟨same.1,same.2,nz⟩
  · have cmp : a≤b ↔ c≤d := by
      constructor
      · intro h
        exact of_decide_eq_true (side ▸ decide_eq_true h)
      · intro h
        exact of_decide_eq_true (side.symm ▸ decide_eq_true h)
    obtain ⟨x,y⟩ := swap
    exact ⟨by omega,by omega,nz⟩

/-- The integer output determines the negative site and the unordered positive pair. -/
theorem b3_recover {σ : Type} {P : Nat → Prop} (b3 : Unique P) {rows : List (Record σ)}
    (sites : Sites P rows) : Recover rows := by
  intro r hr s hs eq
  obtain ⟨ra, rb, rz, za, zb⟩ := sites r hr
  obtain ⟨sa, sb, sz, _sa, _sb⟩ := sites s hs
  obtain ⟨sameNeg, sameSum⟩ := ProperPairShadow.signed_injective b3 ra rb sa sb rz sz za zb eq
  exact ⟨sameNeg, pair_roles b3 ra rb sa sb sameSum⟩

/-- Every proper output avoids every original site, even when the two positive sites coincide. -/
theorem avoids {σ : Type} {P : Nat → Prop} (b3 : Unique P) {rows : List (Record σ)}
    (sites : Sites P rows) {r : Record σ} (hr : r ∈ rows) {t : Nat} (ht : P t) :
    value r ≠ (t : Int) := by
  obtain ⟨ha, hb, hz, za, zb⟩ := sites r hr
  intro eq
  have e : ((r.old + r.high : Nat) : Int) - r.neg =
      ((t + r.old : Nat) : Int) - r.old := by
    change ((r.old + r.high : Nat) : Int) - r.neg = (t : Int) at eq
    omega
  exact za (ProperPairShadow.signed_injective b3 ha hb ht ha hz ha za zb e).1

/-- Two-role bound for all chosen shells sharing a finite palette. -/
theorem b3_two {σ : Type} {P : Nat → Prop} (b3 : Unique P) (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites P rows)
    (land : ∀ r ∈ rows, value r ∈ palette) (tag : EdgeTag rows) :
    rows.length ≤ 2 * palette.length :=
  two rows palette distinct land (b3_recover b3 sites) tag

/-- A common rank order of the two roles suffices for unit charge across all shells. -/
theorem b3_ordered {σ : Type} {P : Nat → Prop} (b3 : Unique P) (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites P rows)
    (land : ∀ r ∈ rows, value r ∈ palette) (tag : EdgeTag rows)
    (order : ∀ r ∈ rows, r.old ≤ r.high) : rows.length ≤ palette.length :=
  ordered rows palette distinct land (b3_recover b3 sites) tag order

/-- A disjoint high-shell partition and local role separation also give unit charge. -/
theorem b3_separated {σ : Type} {P : Nat → Prop} (b3 : Unique P) (rows : List (Record σ))
    (palette : List Int) (distinct : rows.Nodup) (sites : Sites P rows)
    (land : ∀ r ∈ rows, value r ∈ palette)
    (tag : ∀ r ∈ rows, ∀ s ∈ rows, r.neg = s.neg → r.shell = s.shell)
    (roles : ∀ r ∈ rows, ∀ s ∈ rows, r.shell = s.shell → r.old ≠ s.high) :
    rows.length ≤ palette.length :=
  separated rows palette distinct land (b3_recover b3 sites) tag roles

end Erdos41.MixedShellCharge
#print axioms Erdos41.MixedShellCharge.marked
#print axioms Erdos41.MixedShellCharge.b3_recover
#print axioms Erdos41.MixedShellCharge.avoids
#print axioms Erdos41.MixedShellCharge.b3_two
#print axioms Erdos41.MixedShellCharge.b3_ordered
#print axioms Erdos41.MixedShellCharge.b3_separated
