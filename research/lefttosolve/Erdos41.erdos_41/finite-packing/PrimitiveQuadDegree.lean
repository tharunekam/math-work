module

prelude
public import PairWindowBudget

@[expose] public section
namespace Erdos41.PrimitiveQuadDegree

/-- Remaining entries of a signed quadruple with its first coordinate fixed. -/
structure Completion where
  partner : Nat
  left : Nat
  right : Nat

def Admissible (P : Nat → Prop) (r : Completion) : Prop :=
  P r.partner ∧ P r.left ∧ P r.right ∧ r.partner≠r.left ∧ r.partner≠r.right

def side (r : Completion) : Bool := decide (r.left≤r.right)

def canonical (r : Completion) : CubicWindowPacking.Row :=
  if r.left≤r.right then ⟨r.left,r.right,r.partner⟩ else ⟨r.right,r.left,r.partner⟩

private theorem canonical_valid (P : Nat → Prop) (r : Completion) (ok : Admissible P r) :
    PairWindowBudget.Valid P (canonical r) := by
  obtain ⟨hb,hc,he,hbc,hbe⟩ := ok
  by_cases h : r.left≤r.right
  · simpa [canonical,h,PairWindowBudget.Valid] using
      (show P r.left ∧ P r.right ∧ P r.partner ∧ r.left≤r.right ∧
        r.partner≠r.left ∧ r.partner≠r.right from ⟨hc,he,hb,h,hbc,hbe⟩)
  · have hr : r.right≤r.left := by omega
    simpa [canonical,h,PairWindowBudget.Valid] using
      (show P r.right ∧ P r.left ∧ P r.partner ∧ r.right≤r.left ∧
        r.partner≠r.right ∧ r.partner≠r.left from ⟨he,hc,hb,hr,hbe,hbc⟩)

private theorem canonical_value (r : Completion) :
    (canonical r).signedValue=(r.left:Int)+r.right-r.partner := by
  by_cases h : r.left≤r.right <;>
    simp [canonical,h,CubicWindowPacking.Row.signedValue,Int.add_comm]

private theorem recover (r s : Completion) (same : canonical r=canonical s)
    (orientation : side r=side s) : r=s := by
  cases r with
  | mk b c e =>
    cases s with
    | mk b' c' e' =>
      by_cases h : c≤e <;> by_cases h' : c'≤e' <;>
        simp_all [side,canonical,h,h']

/-- There are at most two ordered completions of a primitive signed quadruple
once its first coordinate and its signed displacement are specified. Only the
partner needs to be disjoint from the two negative entries. -/
theorem two_completions (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (a : Nat) (d : Int) (rows : List Completion) (distinct : rows.Nodup)
    (valid : ∀ r∈rows, Admissible P r)
    (fixed : ∀ r∈rows, (a:Int)+r.partner-r.left-r.right=d) : rows.length≤2 := by
  have codes : (rows.map side).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro r s hr hs differ equal
    apply differ
    refine recover r s ?_ equal
    apply PairWindowBudget.injective P uniq _ _ (canonical_valid P r (valid r hr))
      (canonical_valid P s (valid s hs))
    simp only [canonical_value]
    have h₁ := fixed r hr
    have h₂ := fixed s hs
    omega
  have cover : rows.map side ⊆ [false,true] := by
    intro b _
    cases b <;> simp
  simpa only [List.length_map] using codes.length_le_of_subset cover

end Erdos41.PrimitiveQuadDegree
#print axioms Erdos41.PrimitiveQuadDegree.two_completions
