import Std

namespace W241.ForcedSigns

/-- The four triple signs of an ordered quadruple switch value at most once. -/
def Packet (p q r s : Bool) : Prop :=
  (p = q ∧ q = r) ∨ (p = q ∧ r = s) ∨ (q = r ∧ r = s)

private theorem rise {u v : Bool} (h : Packet false true u v) : v = true := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, k⟩
  · cases h
  · cases h
  · exact (h.trans k).symm

private theorem middle {u v t : Bool} (h : Packet t u v t) : v = t := by
  rcases h with ⟨h, k⟩ | ⟨_, k⟩ | ⟨_, k⟩
  · exact (h.trans k).symm
  · exact k
  · exact k

/-- With a true triple at each end and the central triple false, its
rightward extension remains false in every coloring with no true 5-chain. -/
theorem rightward {g : Nat → Nat → Nat → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
      Packet (g a b c) (g a b d) (g a c d) (g b c d))
    (no5 : ∀ a b c d e, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    {a b c d e f : Nat}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (first : g a b c = true) (central : g b c d = false) (last : g d e f = true) :
    g b c e = false := by
  cases h : g b c e with
  | false => rfl
  | true =>
    have h1 := packet b c d e hbc hcd hde
    rw [central, h] at h1
    have h2 := packet c d e f hcd hde hef
    rw [rise h1, last] at h2
    exact False.elim (no5 a b c e f hab hbc (Nat.lt_trans hcd hde) hef
      ⟨first, h, middle h2⟩)

/-- Two additional negative signs follow from four geometric units of the W241 case. -/
theorem concrete {g : Nat → Nat → Nat → Bool}
    (packet : ∀ a b c d, a < b → b < c → c < d →
      Packet (g a b c) (g a b d) (g a c d) (g b c d))
    (no5 : ∀ a b c d e, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (h679 : g 6 7 9 = true) (h789 : g 7 8 9 = false)
    (h7910 : g 7 9 10 = false) (h101112 : g 10 11 12 = true) :
    g 7 9 11 = false ∧ g 7 8 11 = false := by
  have neg : g 7 9 11 = false :=
    rightward packet no5 (by decide) (by decide) (by decide) (by decide) (by decide)
      h679 h7910 h101112
  refine ⟨neg, ?_⟩
  have q := packet 7 8 9 11 (by decide) (by decide) (by decide)
  rw [h789, neg] at q
  rcases q with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h.symm
  · exact h.symm
  · exact h

#print axioms rightward
#print axioms concrete

end W241.ForcedSigns
