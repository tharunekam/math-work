import Init

namespace SignedLineMembership

universe u
variable {I : Type u}

/-- An atom can record a plane member, an exterior point, or two equivalent memberships. -/
inductive Fact (I : Type u) where
  | inside (i : I)
  | outside (i : I)
  | same (i j : I)

/-- Interpret all atoms using one underlying physical membership relation. -/
def Holds (M : I → Prop) : Fact I → Prop
  | .inside i => M i
  | .outside i => ¬ M i
  | .same i j => M i ↔ M j

/-- A proposed signed line through an established member makes its other two
members equivalent. The pivot can be promoted by an earlier derivation. -/
inductive Derives (base : Fact I → Prop) (triple : I → I → I → Prop) : Fact I → Prop where
  | initial {f} : base f → Derives base triple f
  | identical (i) : Derives base triple (.same i i)
  | reverse {i j} : Derives base triple (.same i j) → Derives base triple (.same j i)
  | chain {i j k} : Derives base triple (.same i j) → Derives base triple (.same j k) →
      Derives base triple (.same i k)
  | pencil {a b c} : triple a b c → Derives base triple (.inside a) →
      Derives base triple (.same b c)
  | positive {a b} : Derives base triple (.same a b) → Derives base triple (.inside a) →
      Derives base triple (.inside b)
  | negative {a b} : Derives base triple (.same a b) → Derives base triple (.outside a) →
      Derives base triple (.outside b)

structure Model (base : Fact I → Prop) (triple : I → I → I → Prop) where
  inside : I → Prop
  given : ∀ f, base f → Holds inside f
  closedLine : ∀ a b c, triple a b c → inside a → (inside b ↔ inside c)

theorem derivation_sound {base : Fact I → Prop} {triple : I → I → I → Prop}
    (model : Model base triple) {f} (proof : Derives base triple f) : Holds model.inside f := by
  induction proof with
  | initial h => exact model.given _ h
  | identical i => exact Iff.rfl
  | reverse _ ih => exact Iff.symm ih
  | chain _ _ ih₁ ih₂ => exact Iff.trans ih₁ ih₂
  | pencil h _ ih => exact model.closedLine _ _ _ h ih
  | positive _ _ he hp => exact Iff.mp he hp
  | negative _ _ he hn => exact fun hp => hn (Iff.mpr he hp)

/-- A conflict in derived membership classes refutes the common physical interpretation. -/
theorem conflict_excludes_model {base : Fact I → Prop} {triple : I → I → I → Prop} {a : I}
    (positive : Derives base triple (.inside a)) (negative : Derives base triple (.outside a)) :
    Model base triple → False :=
  fun M => derivation_sound M negative (derivation_sound M positive)

/-- A geometric completion satisfying a line hypothesis supplies a model.
Contradictory derived labels therefore disprove that hypothesis. -/
theorem conflict_excludes_hypothesis {base : Fact I → Prop} {triple : I → I → I → Prop}
    {H : Prop} (interpret : H → Model base triple) {a : I}
    (positive : Derives base triple (.inside a)) (negative : Derives base triple (.outside a)) :
    ¬ H :=
  fun h => conflict_excludes_model positive negative (interpret h)

end SignedLineMembership

#print axioms SignedLineMembership.derivation_sound
#print axioms SignedLineMembership.conflict_excludes_model
#print axioms SignedLineMembership.conflict_excludes_hypothesis
