module
prelude
public import Init.Omega

@[expose] public section
namespace Erdos41.PairFreePrimitiveThirdMoment

/-- Every equality of triple words has a site in common between the two sides.
    Repetitions within either word are permitted. -/
def TriplePlus (A : Nat → Prop) : Prop :=
  ∀ a b c d e f : Nat, A a → A b → A c → A d → A e → A f →
    a + b + c = d + e + f →
      a = d ∨ a = e ∨ a = f ∨ b = d ∨ b = e ∨ b = f ∨
      c = d ∨ c = e ∨ c = f

/-- The two primitive pair supports are oriented with their unique common
    vertex x on the left. The subtraction is a genuine triple equality.
    Only a=d can survive its cross-side intersection test, and this forces
    both original pair collisions to double x. -/
theorem singleton_intersection
    (A : Nat → Prop) (hA : TriplePlus A)
    {x a b c d e f : Nat}
    (ha : A a) (hb : A b) (hc : A c)
    (hd : A d) (he : A e) (hf : A f)
    (h₁ : x + a = b + c) (h₂ : x + d = e + f)
    (hab : a ≠ b) (hac : a ≠ c)
    (hed : e ≠ d) (hfd : f ≠ d)
    (hxe : x ≠ e) (hxf : x ≠ f)
    (hinter : ∀ z : Nat,
      (z = x ∨ z = a ∨ z = b ∨ z = c) →
      (z = x ∨ z = d ∨ z = e ∨ z = f) → z = x) :
    a = x ∧ d = x := by
  have heb : e ≠ b := by
    intro h
    have hz := hinter e
      (Or.inr (Or.inr (Or.inl h)))
      (Or.inr (Or.inr (Or.inl rfl)))
    exact hxe hz.symm
  have hec : e ≠ c := by
    intro h
    have hz := hinter e
      (Or.inr (Or.inr (Or.inr h)))
      (Or.inr (Or.inr (Or.inl rfl)))
    exact hxe hz.symm
  have hfb : f ≠ b := by
    intro h
    have hz := hinter f
      (Or.inr (Or.inr (Or.inl h)))
      (Or.inr (Or.inr (Or.inr rfl)))
    exact hxf hz.symm
  have hfc : f ≠ c := by
    intro h
    have hz := hinter f
      (Or.inr (Or.inr (Or.inr h)))
      (Or.inr (Or.inr (Or.inr rfl)))
    exact hxf hz.symm
  have hs : a + e + f = d + b + c := by omega
  have hdj := hA a e f d b c ha he hf hd hb hc hs
  have had : a = d := by
    simpa [hab, hac, hed, heb, hec, hfd, hfb, hfc] using hdj
  have hax := hinter a (Or.inr (Or.inl rfl)) (Or.inr (Or.inl had))
  exact ⟨hax, had.symm.trans hax⟩

/-- Over the integers in natural order, the doubled site of a primitive
    three-site support is not the minimum. -/
theorem doubled_not_minimum {x e f : Nat}
    (he : x ≠ e) (hf : x ≠ f) (h : x + x = e + f) :
    e < x ∨ f < x := by
  omega

/-- Two residual supports sharing just their doubled site supply a
    new equality of the four other sites. Their distinctness is
    provided by the singleton-intersection premise in the application. -/
theorem common_midpoint_pair {x b c e f : Nat}
    (h₁ : x + x = b + c) (h₂ : x + x = e + f) :
    b + c = e + f := by
  exact h₁.symm.trans h₂

end Erdos41.PairFreePrimitiveThirdMoment

#print axioms Erdos41.PairFreePrimitiveThirdMoment.singleton_intersection
#print axioms Erdos41.PairFreePrimitiveThirdMoment.doubled_not_minimum
#print axioms Erdos41.PairFreePrimitiveThirdMoment.common_midpoint_pair
