module
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace OblongPinwheel

/-- A tile with label `k` may be turned by a right angle. -/
def HasDimensions (k w h : Nat) : Prop :=
  (w = k ∧ h = k + 1) ∨ (w = k + 1 ∧ h = k)

/-- The top left, top right, bottom right, and bottom left rectangles of a
pinwheel in a square have respective dimensions
`(a,S-b)`, `(S-a,S-d)`, `(S-c,d)`, and `(c,b)`.
The strict inequalities give a central rectangular gap of size
`(a-c) × (b-d)`. Even if the gap has an arbitrary interior tiling, four
oblongs along its outer boundary must have the same label. -/
theorem four_oblong_frame (S a b c d tl tr br bl : Nat)
    (ha : a ≤ S) (hb : b ≤ S) (hc : c < a) (hd : d < b)
    (htl : HasDimensions tl a (S - b))
    (htr : HasDimensions tr (S - a) (S - d))
    (hbr : HasDimensions br (S - c) d)
    (hbl : HasDimensions bl c b) :
    a = b ∧ c = d ∧ a = c + 1 ∧ S = a + c ∧
      tl = c ∧ tr = c ∧ br = c ∧ bl = c := by
  unfold HasDimensions at htl htr hbr hbl
  omega

/-- Consequently a pinwheel frame cannot occur with four distinct labels. -/
theorem no_distinct_frame (S a b c d tl tr br bl : Nat)
    (ha : a ≤ S) (hb : b ≤ S) (hc : c < a) (hd : d < b)
    (htl : HasDimensions tl a (S - b))
    (htr : HasDimensions tr (S - a) (S - d))
    (hbr : HasDimensions br (S - c) d)
    (hbl : HasDimensions bl c b) (hne : tl ≠ tr) : False := by
  obtain ⟨_, _, _, _, h₁, h₂, _, _⟩ :=
    four_oblong_frame S a b c d tl tr br bl ha hb hc hd htl htr hbr hbl
  exact hne (h₁.trans h₂.symm)

end OblongPinwheel
